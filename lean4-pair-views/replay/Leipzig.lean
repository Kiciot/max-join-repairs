import Lean
import Std.Data.HashSet
import Std.Data.HashMap

/-! Solver-free replay of the Table 5 primal and dual witnesses. All IDs
come from the original compact release. The stored summary is never read. -/
open Lean Std
namespace Leipzig

abbrev Pair := Nat × Nat
abbrev Factor := Array Nat × Array Nat
abbrev Graph := HashSet Pair
abbrev Index := HashMap Nat (Array Nat)

structure Triple where
  x : Nat
  y : Nat
  z : Nat
  deriving BEq, Hashable, Inhabited

instance : FromJson Triple where
  fromJson?
    | .arr #[x,y,z] => do return ⟨← fromJson? x, ← fromJson? y, ← fromJson? z⟩
    | _ => .error "expected a three-role path"

structure Input where
  kind : String
  left : Array Pair
  right : Array Pair
  deriving FromJson

structure Certificate where
  rule : String
  active_dblp : Array Nat
  incompatible : Array Pair
  outer_matching : Array Pair
  outer_cut : Array Pair
  full_paths : Array Triple
  full_cut : Array Pair
  low : Array Factor
  high : Array Factor
  deriving FromJson

abbrev Test := Except String
def ensure (b : Bool) (message : String) : Test Unit :=
  if b then .ok () else .error message

def toSet [BEq α] [Hashable α] (xs : Array α) : HashSet α := ({} : HashSet α).insertMany xs

def sameSet [BEq α] [Hashable α] (a b : HashSet α) : Bool :=
  a.size == b.size && a.all (fun x => b.contains x)

def indexPairs (pairs : Array Pair) : Index := Id.run do
  let mut ix : Index := {}
  for (a,b) in pairs do ix := ix.insert a ((ix.getD a #[]).push b)
  return ix

structure Instance where
  graph : Graph
  rows : HashSet Triple

def expand (labels : Array Nat) (rects : Array Factor) : Test Instance := do
  ensure (labels.size == rects.size && (toSet labels).size == labels.size) "rectangle or label count"
  let mut graph : Graph := {}
  let mut rows : HashSet Triple := {}
  for (y,(xs,zs)) in labels.zip rects do
    ensure (!xs.isEmpty && !zs.isEmpty && (toSet xs).size == xs.size && (toSet zs).size == zs.size)
      "inactive label or duplicate factor entry"
    for x in xs do
      for z in zs do
        graph := graph.insert (x,z)
        rows := rows.insert ⟨x,y,z⟩
  return ⟨graph,rows⟩

def original (input : Input) : Test (Array Nat × Instance) := do
  ensure (input.kind == "split" && (toSet input.left).size == input.left.size &&
    (toSet input.right).size == input.right.size) "expected two binary relations"
  let left := indexPairs (input.left.map Prod.swap)
  let right := indexPairs input.right
  let labels := (left.keysArray.filter right.contains).qsort (· < ·)
  let rects := labels.map fun y => (left.getD y #[], right.getD y #[])
  return (labels, ← expand labels rects)

def isPacking (paths : Array Triple) (inst : Instance) : Bool :=
  paths.all inst.rows.contains &&
  (toSet (paths.map Triple.x)).size == paths.size &&
  (toSet (paths.map Triple.y)).size == paths.size &&
  (toSet (paths.map Triple.z)).size == paths.size

def isCut (cut : Array Pair) (inst : Instance) (target : Nat) : Bool := Id.run do
  let vertices := toSet cut
  return cut.size == target && vertices.size == cut.size && cut.all (fun p => p.1 < 3) &&
    inst.rows.all (fun t =>
      vertices.contains (0,t.x) || vertices.contains (1,t.y) || vertices.contains (2,t.z))

def checkMaximum (inst : Instance) (packing : Array Triple) (cut : Array Pair) : Test Unit := do
  ensure (isPacking packing inst) "path missing or a role used twice"
  ensure (isCut cut inst packing.size) "cut misses a path or has the wrong size"

def checkIncompatible (graph : Graph) (family : Array Pair) : Test Unit := do
  ensure (family.all graph.contains) "incompatible-edge witness outside release"
  for i in [:family.size] do
    let (x,z) := family[i]!
    for j in [i+1:family.size] do
      let (a,c) := family[j]!
      ensure (!(graph.contains (x,c) && graph.contains (a,z))) "two witness edges fit in one rectangle"

def lowCover (rects : Array Factor) (labels : Array Nat) (q : Nat) : Test (Array Pair) := do
  if q == labels.size then return labels.map (fun y => (1,y))
  let some spare := rects[q]? | throw "missing padding star"
  let some star := (rects.extract 0 q).findIdx? (· == spare) | throw "no matching star"
  ensure ((rects.extract q rects.size).all (· == spare)) "unexpected low padding"
  let (xs,zs) := spare
  let outer : Pair ← if xs.size == 1 then pure (0,xs[0]!)
    else if zs.size == 1 then pure (2,zs[0]!) else throw "padding factor is not a star"
  let mut cut := #[outer]
  for i in [:q] do
    if i != star then cut := cut.push (1,labels[i]!)
  return cut

def checkOuter (g : Graph) (matching cut : Array Pair) : Test Unit := do
  let u := matching.size
  let vertices := toSet cut
  ensure (matching.all g.contains && (toSet (matching.map Prod.fst)).size == u &&
    (toSet (matching.map Prod.snd)).size == u) "invalid outer matching"
  ensure (vertices.size == u && cut.size == u && cut.all (fun p => p.1 < 2) &&
    g.all (fun (x,z) => vertices.contains (0,x) || vertices.contains (1,z))) "invalid outer vertex cover"

def highPacking (matching cut : Array Pair) (labels : Array Nat) : Test (Array Triple) := do
  let byX := indexPairs matching
  let byZ := indexPairs (matching.map Prod.swap)
  let mut paths := #[]
  for ((side,v),y) in cut.zip labels do
    if side == 0 then
      let some z := (byX.getD v #[])[0]? | throw "left cover vertex has no matched edge"
      paths := paths.push ⟨v,y,z⟩
    else
      let some x := (byZ.getD v #[])[0]? | throw "right cover vertex has no matched edge"
      paths := paths.push ⟨x,y,v⟩
  return paths

structure Plan where
  lowGroups : Array Nat
  highGroups : Array Nat
  switches : Array (Array Nat)
  deriving FromJson

/-- The component switches are untrusted proposals. Each candidate table is
expanded from scratch and compared with the original release. The explicit
packing and equally sized cut certify its exact maximum. -/
def checkInteriors (input : Input) (c : Certificate) (plan : Plan) : Test Nat := do
  let (labels, orig) ← original input
  let q := c.incompatible.size
  let u := c.outer_matching.size
  ensure (q > 0 && q ≤ u && u ≤ labels.size && c.low.size == labels.size &&
    c.high.size == labels.size && labels == c.active_dblp) "invalid endpoint data for interpolation"
  ensure (plan.lowGroups.size == q && plan.highGroups.size == u &&
    plan.switches.size == u-q+1) "missing interior certificate"
  let highRows ← highPacking c.outer_matching c.outer_cut labels
  ensure (highRows.size == u) "high witness count"
  for d in [:plan.switches.size] do
    let selected := toSet plan.switches[d]!
    let target := q+d
    let mut rects : Array Factor := #[]
    let mut edges : Array Pair := #[]
    for i in [:q] do
      if !selected.contains plan.lowGroups[i]! then
        rects := rects.push c.low[i]!
        edges := edges.push c.incompatible[i]!
    for i in [:u] do
      if selected.contains plan.highGroups[i]! then
        let row := highRows[i]!
        rects := rects.push c.high[i]!
        edges := edges.push (row.x,row.z)
    ensure (rects.size == target && edges.size == target) "interior target size differs"
    let some pivot := rects.findIdx? (fun (xs,zs) => xs.size == 1 || zs.size == 1)
      | throw "interior table has no star for spare labels"
    let (x,z) := edges[pivot]!
    let centre : Pair := if rects[pivot]!.1.size == 1 then (0,x) else (2,z)
    let mut cut := #[centre]
    for i in [:target] do
      if i != pivot then cut := cut.push (1,labels[i]!)
    let padded := rects ++ Array.replicate (labels.size-target) (#[x],#[z])
    let inst ← expand labels padded
    ensure (sameSet inst.graph orig.graph) "interior table changed outer graph"
    let paths := (edges.zip labels).map (fun ((a,b),y) => Triple.mk a y b)
    checkMaximum inst paths cut
  return plan.switches.size

structure Result where
  outerPairs : Nat
  labels : Nat
  observed : Nat
  splitMin : Nat
  splitMax : Nat
  jointMin : Nat
  deriving Repr, BEq

def verify (input : Input) (c : Certificate) : Test Result := do
  let (labels,orig) ← original input
  ensure (labels == c.active_dblp) "changed active DBLP identifiers"
  checkMaximum orig c.full_paths c.full_cut
  checkIncompatible orig.graph c.incompatible
  checkOuter orig.graph c.outer_matching c.outer_cut
  let q := c.incompatible.size
  let u := c.outer_matching.size
  ensure (0 < q && q ≤ u && u ≤ labels.size) "inconsistent endpoint order"
  let low ← expand labels c.low
  let high ← expand labels c.high
  ensure (sameSet low.graph orig.graph && sameSet high.graph orig.graph) "extremal tables changed published graph"
  let lowPaths := (c.incompatible.zip labels).map fun ((x,z),y) => Triple.mk x y z
  checkMaximum low lowPaths (← lowCover c.low labels q)
  let highPaths ← highPacking c.outer_matching c.outer_cut labels
  ensure (highPaths.size == u) "high packing has the wrong size"
  checkMaximum high highPaths (c.outer_cut.map fun (s,v) => (2*s,v))
  -- Three disjoint outer edges and two active labels force joint minimum two.
  ensure (u ≥ 3 && labels.size ≥ 2) "joint lower-bound hypotheses fail"
  return ⟨orig.graph.size,labels.size,c.full_paths.size,q,u,2⟩

def published : List (String × Result) := [
  ("bib-mapped",  ⟨4965,2161,2153,2142,2153,2⟩),
  ("bib-prefix3", ⟨5672,2200,2168,2109,2169,2⟩),
  ("bib-prefix2", ⟨11014,2248,2188,1979,2191,2⟩)]

def rejects {α : Type} (wanted : String) : Test α → Test Unit
  | .error msg => ensure (msg == wanted) ("wrong failure reason: " ++ msg)
  | .ok _ => .error ("corrupt certificate accepted: " ++ wanted)

def negativeControls (input : Input) (c : Certificate) (plan : Plan) : Test Unit := do
  ensure (c.active_dblp.size > 1 && c.incompatible.size > 1 && c.full_paths.size > 1 &&
    c.full_cut.size > 1 && c.high.size > 0 && plan.switches.size > 1) "control input too small"
  rejects "changed active DBLP identifiers" (verify input { c with active_dblp := c.active_dblp.pop })
  rejects "path missing or a role used twice" (verify input
    { c with full_paths := c.full_paths.set! 1 c.full_paths[0]! })
  rejects "cut misses a path or has the wrong size" (verify input
    { c with full_cut := c.full_cut.set! 1 c.full_cut[0]! })
  rejects "two witness edges fit in one rectangle" (verify input
    { c with incompatible := c.incompatible.set! 1 c.incompatible[0]! })
  rejects "extremal tables changed published graph" (verify input
    { c with high := c.high.set! 0 (#[1000000000],#[1000000000]) })
  rejects "interior target size differs" (checkInteriors input c
    { plan with switches := plan.switches.set! 1 #[] })

def readJson [FromJson α] (p : System.FilePath) : IO α := do
  let raw ← IO.FS.readFile p
  IO.ofExcept (Json.parse raw >>= fromJson?)

end Leipzig

def main (args : List String) : IO UInt32 := do
  let [directory] := args | throw (IO.userError "usage: Leipzig.lean DATA_DIRECTORY")
  let dir : System.FilePath := directory
  let cs : Array Leipzig.Certificate ← Leipzig.readJson (dir / "leipzig-release.json")
  if cs.size != Leipzig.published.length then throw (IO.userError "expected the three released rules")
  for (rule,expected) in Leipzig.published do
    let some c := cs.find? (·.rule == rule) | throw (IO.userError s!"missing rule {rule}")
    let input : Leipzig.Input ← Leipzig.readJson (dir / (rule ++ ".json"))
    let result ← IO.ofExcept ((Leipzig.verify input c).mapError (fun s => rule ++ ": " ++ s))
    if result != expected then throw (IO.userError s!"{rule}: Table 5 differs: {repr result}")
    let plan : Leipzig.Plan ← Leipzig.readJson (dir / (rule ++ "-plan.json"))
    let count ← IO.ofExcept ((Leipzig.checkInteriors input c plan).mapError (fun s => rule ++ ": " ++ s))
    if rule == "bib-mapped" then
      IO.ofExcept (Leipzig.negativeControls input c plan)
      IO.println "Six corrupted numerical witnesses rejected at the expected checks."
    IO.println s!"{rule}: edges={result.outerPairs} labels={result.labels} observed={result.observed} split=[{result.splitMin},{result.splitMax}] joint_min={result.jointMin} attainable_sizes={count}"
  return 0
