# Reproducing Section 9

[Article measurements](TABLES.md) · [Protocol](protocol.md) · [Environment](raw/host.json) · [Full precision](raw/results.json) · [Certificate checks](raw/verified.json)

The measurements in Section 8 of the [technical companion](../companion.pdf) and Section 9 of the article come from this directory. Both flow implementations construct the repair and cut. Comparing implementations includes differences in representation and preprocessing of resident data. The timing excludes reading files, populating database tables, compiling the shared library and checking the output.

## Check the archived run offline

From the repository root, run the following with CPython 3.12.

    python3 -I -S -B experiments-m5/article.py --check

This recomputes medians and statuses from the archived observations and matches the full-precision JSON and English tables. It uses only the standard library. The separate certificate replay needs NumPy (tested with 2.5.5).

    PYTHON=python3 bash experiments-m5/replay.sh

The replay extracts the original inputs into a temporary directory, checks the recorded repairs and cuts, and compares the results with the stored verification record. It needs no optimizer. It checks one saved full repair for each flow implementation and workload. The timing driver also checks each repetition. The complete replay covers 28 flow certificates, 18 sets of support witnesses, 49 joint proofs, 59 integer dual bounds, 72 dense projected cuts and three weekly proof packages.

## Map the article to the evidence

| Article | Inputs to the summary under `raw/` | Timing boundary |
|---|---|---|
| Table 3 and §9.1 | `release.json`, `simple.jsonl` | Generation from decoded views and checking are separate. |
| Table 4 | `simple.jsonl`, `baseline.jsonl`, `phases.json`, `cutoff_confirmation.jsonl` | Five complete trials after screening or warm-up. The three Python phases come from nine separate trials. |
| Table 5 | `real.jsonl`, `simple.jsonl`, `baseline.jsonl` | Both implementations fill every nonempty key block. The year query has 2,201 witnesses on both full and mapped inputs. Ratios divide total medians. |
| Table 6 | `stress.jsonl` | Construct supported pairs with preimages. Root flow and verification are separate. The archive includes the additional k = 4 control. |
| Table 7 and §9.3 | `bare-summary-stats.json`, three proof packages, `release.json` | Separate medians over three runs for generation, proof checks, replay process and end-to-end time. The original release statistics and request certificates are also checked by the root suite. |
| Table 8 and §9.4 | `joint.jsonl`, `dense.jsonl` | Search medians include all 20 attempts and seed time. Dense LP timings cover the solve only. |

The last available bounds in Table 4 are solver progress from separate 60-second diagnostics. The first native screens sometimes ran past the budget. The three-word RC2 screen was stopped manually and its elapsed time is an estimate from the startup log. The original screens, separate diagnostics and events remain in the archive. The first Latin-16 IPM attempt and its inconclusive result are preserved under `attempts/dense-01/`, with a machine-specific path shortened in the traceback. Unknown statuses are excluded from optimal solve times. For the largest synthetic edge LP the timeout objective exceeded the independently certified bound and is excluded from feasible results.

## Repeat the measurements

The timed driver targets macOS arm64 with Apple Clang and uses a dynamic library built locally from `fastflow.cpp`. For a fresh run on a comparable host, use CPython 3.12 with the packages in `requirements.txt`. The recorded host had 64 GiB of RAM. Run one instance at a time. The final argument must name a new directory.

    python3 -m venv .venv
    .venv/bin/python -m pip install -r experiments-m5/requirements.txt
    PYTHON="$PWD/.venv/bin/python" bash experiments-m5/run.sh "$PWD/fresh-run"

The driver writes fresh measurements outside the archive. It prints the input workspace path for inspection. Full-precision comparisons with the paper apply only to the archived trials. Timings, timeout progress and even solver status can vary. Use the archived replay command for a deterministic check of the published certificates.

The weekly, solver and input programs read [the compact archive](../inputs/experiments.zip) and the reference scripts in [checks](../checks/). The root file manifest covers all distributed files except the manifest itself. Earlier companion measurements remain available as historical controls. The generated report in Chinese under `raw/` provides additional timing breakdowns.
