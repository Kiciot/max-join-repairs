# Maximum Join Cardinality under Primary-Key Repairs: Complexity and Determinacy

Jingchuan Ma, Xin Wei, Yuqing Shao, Yanhua Liu, and Qiaoyun Huang

[Technical companion](companion.pdf) · [Reproduction guide](REPLAY.md) · [Data sources](sources/) · [Checksums](SHA256SUMS.txt)

Which join witnesses can coexist in one repair? This repository contains the proofs, programs and experimental evidence for the paper. A small catalog example illustrates why two queries with the same key graph can have different maxima. The Leipzig data show how withholding the link between each outer pair and its supporting DBLP identifiers changes what an auditor can certify.

## Article measurements

Use the [M5 tables](experiments-m5/TABLES.md) and [measurement guide](experiments-m5/README.md) for Section 9. The [technical companion](companion.pdf) gives the corresponding protocol and results on pages 13–14. Its earlier measurements are historical controls. The [measurement section source](companion-source/README.md) explains how to rebuild the PDF.

## Run the checks

Use **Code → Download ZIP** and extract the archive, or clone this repository. From the directory containing this README, run

```sh
python3 verify.py
```

The checker recomputes the article timing summaries from the M5 trial logs as part of the table check. It uses only the Python standard library and runs offline. We tested it with Python 3.12. It verifies the file manifest, unpacks the experiments in a temporary directory and runs 22 checks. On success the last line starts with `All 22 checks passed.` Use `python3 verify.py --verbose` for the numerical results.

For a short example, run `python3 -B checks/worked_crosswalk.py`. It enumerates repairs for the two catalog queries in Figure 1. The split query admits two witnesses together, while the joint query admits only one. Adding triple 111 raises the joint maximum to two without changing any pair projection.

For full M5 certificate replay, install NumPy and run the following with Python 3.12 from this directory.

    PYTHON=python3 bash experiments-m5/replay.sh

## Find the evidence

| Question | Where to start |
|---|---|
| Which paths lift to one repair? | [Join-tree construction](checks/local_join/join_tree_support.py) and [flow and repair code](checks/local_join/pathflow.py) |
| What can a release determine? | [Equal-size examples](checks/equal_size.py), [three-root enumeration](checks/scope_spectra.cpp) and [companion proofs](companion.pdf) |
| Which data support Tables 3–8? | [Trial summaries](experiments-m5/TABLES.md), [code and evidence](experiments-m5/) and [release statistics](checks/weekly_strata.json) |
| What drives support construction in Table 6? | [Streaming and separator reuse](experiments-m5/stress.py) and [individual observations](experiments-m5/raw/stress.jsonl) |
| How do I inspect the original programs and certificates? | [Experiment archive](inputs/experiments.zip). Extraction instructions appear below. |
| Which statements have machine-checked proofs? | [Repair and lifting proofs](lean4/README.md) and [pair views and Leipzig certificates](lean4-pair-views/README.md) |

The three Leipzig releases give guarantees of 2,142, 2,109 and 1,979 links. Across 351 weekly tagging tables, forced rows suffice in 344 weeks. Four more weeks require alternative packings. In the remaining three, the pair supports admit two distinct maxima.

## Scope of verification

The default command checks the original certificates and recomputes M5 statistics. The separate NumPy replay checks the M5 certificates. Repeating the solver runs, rebuilding the original inputs, and compiling the Lean projects are separate steps described in [REPLAY.md](REPLAY.md). Wall times depend on the machine. The timing tables distinguish end-to-end runs from separate phase measurements.

The two Lean 4.36.0 projects cover selected theorems and constructions. The split interval uses path–cut duality as a hypothesis. The general complexity classification, weighted algorithm and margin exponents rely on the written proofs. The proof guides list the assumptions behind each named result.

## Check individual examples

From this directory, extract the programs and run the worked example. These checks use the Python 3 standard library. The authors used Python 3.12.

    python3 -m zipfile -e inputs/experiments.zip replay
    python3 -I -S -B checks/worked_crosswalk.py
    python3 -I -S -B checks/equal_size.py
    python3 -I -S -B checks/fixed_population.py
    python3 -I -S -B checks/split_endpoint_controls.py
    cd replay/artifact
    python3 -I -S -B tiny_quantified_examples.py --compare-encoder
    python3 -I -S -B exchange_baseline.py
    python3 -B matching_threshold_check.py
    python3 -BS leipzig_release.py
    python3 -I -S -B summary_certificates.py verify

The historical optimization runs, solver versions and dependencies for the earlier experiments are described in `replay/artifact/README.md`.

## Reconstruct the original inputs

To also reproduce the data transformations, run these commands from `replay/artifact/` after reading the source terms. The manifests list the recorded release locations, sizes and SHA-256 digests. Census files use the archived copies recorded in the study, with the original Census URL beside each. OpenFlights files use a pinned revision. For a local copy of the raw inputs, the same commands without `--download` verify the supplied files.

    python3 -BS fetch.py ../data --manifest ../../sources/records.json --download
    python3 -BS fetch.py ../openflights --manifest ../../sources/openflights.json --download
    python3 -BS leipzig_release.py --raw ../data

## Data sources and reuse

The archive contains compact instances, derived views and certificates. The [data manifest](sources/records.json) and [route manifest](sources/openflights.json) identify the original releases. Review the applicable terms before reusing a dataset.

- [MovieLens](sources/notices/MovieLens-README.txt), [HetRec Last.fm](sources/notices/HetRec-LastFM-readme.txt) and [HetRec Delicious](sources/notices/HetRec-Delicious-readme.txt) retain the publishers’ usage and attribution conditions. The MovieLens conditions also apply to its transformations.
- This work contains information from OpenFlights and Airline Route Mapper, made available under the [Open Database License 1.0](https://opendatacommons.org/licenses/odbl/1-0/). The derived route databases use ODbL 1.0 and their individual contents use [DbCL 1.0](https://opendatacommons.org/licenses/dbcl/1-0/). See [attribution, sources and version](sources/notices/OpenFlights-sources.json).
