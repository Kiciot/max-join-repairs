# Historical support measurements

The historical control measures the cost of constructing the local supports in §3 when the final flow network is fixed. The current article uses [the M5 measurements](../../experiments-m5/README.md) for Table 6. This directory contains the original Python control. The catalog compiler and its ARM measurements are in the adjacent `local_join/` directory.

## Read the published measurements

From this directory, run the following with Python 3.12. The programs use the standard library.

    python3 report_table.py

The report recomputes each wall-time median from five individual observations in `results.json` and checks it against `results.csv`. It prints the six archived levels. The archive records CPU times and the measurement environment as well. The historical run used a single thread on Linux x86-64, CPython 3.12.14 and an AMD EPYC 9V74.

## Run the experiment

    python3 support_stress.py --n 96 --levels 2,4,8,16,24,32 --repeats 5 --seed 20261129 --output rerun

To replay the five independent SQLite controls in the new output directory, run the following from the same location.

    cp support_stress.py validate_semantics.py rerun/
    python3 rerun/validate_semantics.py

The second command writes `rerun/validation_controls.json`. Compare its `controls` entries with the archived `validation_controls.json`. The controls remove records from the local relations and check both the projected supports and the number of full bindings against the SQLite join.

## Query and measurements

The eight relations are `R(x,y), S(y,x), T(y,z), U(z,y), E(x,y,u), F(y,u,v), G(y,v,w), H(y,w)`, each keyed by its first attribute. There are 96 values per root role and 288 supported transitions on each side of the middle role. Each supported `xy` edge has private domains of size `k` for each of `u,v,w`. This gives 288 × k³ full local bindings and 288 output pairs. The generator and seed specify all input relations.

**Stream** indexes the local relations, visits each full binding, and keeps one preimage per distinct output. **Reuse** scans the join tree from H to E and saves one extending suffix per separator tuple. Both times include index construction and exclude input generation. **Flow** covers network construction, optimization and path extraction. **Verify** scans the input, checks that the repair retains one fact per nonempty block, evaluates the eight-atom join on the repair, and checks a cut on a superset of the supported transitions. Every level gives 72 witnesses and a cut of size 72.

The driver measures wall time with `perf_counter_ns` and CPU time with `process_time_ns`. It runs garbage collection before each measurement and pauses it during the timed routine. Peak memory is measured in a separate pass with `tracemalloc`. The reported MiB count the additional Python allocations above the resident input.
