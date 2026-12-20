import JoinBounds
import Lean

/-! Inspect the imported, elaborated declarations. Selecting by originating
module includes private helpers and compiler-generated theorem declarations.
Fail on a new axiom or an unapproved transitive axiom dependency. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut modules : NameSet := {}
  let mut used : NameSet := {}
  for (name, info) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.allImportedModuleNames[idx]!
    unless (`JoinBounds).isPrefixOf mod do continue
    if info.isAxiom then throwError "project axiom: {name}"
    if info.isTheorem then
      modules := modules.insert mod
      checked := checked + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "unexpected axiom {ax} in {name}"
        used := used.insert ax
  unless checked > 0 do throwError "no project theorems found"
  logInfo m!"Audited {checked} theorem declarations in {modules.toList.length} proof modules."
  logInfo m!"Modules: {modules.toList}."
  logInfo m!"Transitive axiom dependencies: {used.toList}."

#print axioms JoinBounds.simultaneousWitnesses
#print axioms JoinBounds.thresholdIffFDSubset
#print axioms JoinBounds.witnessDeterminedAtSource
#print axioms JoinBounds.ForestLift.liftSupportedPaths
#print axioms JoinBounds.ForestLift.threshold_iff_sourcePacking
#print axioms JoinBounds.ForestLift.rootJoinDependency
#print axioms JoinBounds.ForestLift.thresholdDeterminedByViews
#print axioms JoinBounds.MissingScope.arbitraryGap
#print axioms JoinBounds.EqualSize.separation
#print axioms JoinBounds.Nonlocal.witnessIffTriangle
#print axioms JoinBounds.Nonlocal.reduction
#print axioms JoinBounds.Nonlocal.FigureTwo.projectedReduction
#print axioms JoinBounds.Nonlocal.FigureTwo.edgeReduction
#print axioms JoinBounds.Nonlocal.FigureTwo.printedOptimum
#print axioms JoinBounds.Relabel.restore_published_labels
#print axioms JoinBounds.Relabel.realize_intermediate
#print axioms JoinBounds.StarCover.star_cover_minimum
#print axioms JoinBounds.StarCover.realizable_iff_cover_number
#print axioms JoinBounds.StarCover.sharp_lower_cut
#print axioms JoinBounds.StarCover.sharp_lower_packing
#print axioms JoinBounds.StarCover.hidden_center_interval
#print axioms JoinBounds.PairRecovery.Subdivision.subcubicReduction
#print axioms JoinBounds.PairRecovery.Subdivision.Score.thresholdShift
#print axioms JoinBounds.PairRecovery.Subdivision.Score.alphaShift
#print axioms JoinBounds.PairRecovery.Subdivision.Score.decodeAdditiveError
#print axioms JoinBounds.PairRecovery.Subdivision.Score.subcubicSourceReduction
#print axioms JoinBounds.PairRecovery.Subdivision.PortGraph.completionPacking_iff_independent
#print axioms JoinBounds.PairRecovery.ThreeRowExample.spuriousCell
