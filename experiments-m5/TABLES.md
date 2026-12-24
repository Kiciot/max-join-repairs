# Measurements for Section 9

Medians in milliseconds, except for weekly totals in seconds. TO denotes a timeout. For Leipzig timeouts, the last in-budget bounds come from separate progress logs.

## Table 3 and endpoint certificates

| Rule | Labels | Pairs | Witnesses | Optimum | Range | Build | Check | Gzip bytes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Original | 2161 | 4965 | 4965 | 2153 | [2,142, 2,153] | 32.98 | 164.81 | 60428 |
| +3 words | 2200 | 5672 | 8265 | 2168 | [2,109, 2,169] | 37.47 | 166.93 | 62343 |
| +2 words | 2248 | 11014 | 29912 | 2188 | [1,979, 2,191] | 50.03 | 199.98 | 73189 |

## Table 4

| Method | Original | +3 words | +2 words |
| --- | --- | --- | --- |
| C++17 flow and repair | 1.22 | 1.35 | 1.60 |
| Python flow and repair | 22.62 | 26.07 | 34.60 |
| edge | 13.46 | 19.58 | 41.35 |
| path | 12.49 | 23.89 | 99.21 |
| clique | 65.50 | 157.08 | 1,158.79 |
| witness | 57.67 | [2,168, 2,254] | [1,846, 2,956] |
| rc2 | 460.10 | ≤ 3,566 | ≤ 9,172 |
| ihs | [2,151, 4,399] | [2,148, 8,063] | [2,103, 29,715] |
| Python phase, build | 8.78 | 9.92 | 15.61 |
| Python phase, flow | 9.89 | 11.48 | 13.91 |
| Python phase, extract_repair | 5.25 | 6.97 | 10.11 |

The two LPs span 12.49–99.21 ms. Unreduced RC2 took 1,783.29 ms on Original.

## Table 5 and the smaller control

| Instance | Facts | Witnesses | Optimum | SQL + C++ | Python | Ratio | SQL + C++ check | Edge LP |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| year | 52063 | 2201 | 1884 | 27.04 | 309.05 | 11.43× | 356.06 | — |
| census | 797375 | 120473 | 2334 | 366.00 | 6,925.84 | 18.92× | 6,699.69 | — |
| scale-1000-8 | 32000 | 64000 | 875 | 1.61 | 13.31 | 8.25× | 0.21 | 83.28 |
| scale-10000-8 | 320000 | 640000 | 8750 | 10.64 | 303.70 | 28.53× | 1.69 | 3,083.74 |
| scale-20000-16 | 1280000 | 5120000 | 17500 | 33.39 | 1,243.70 | 37.25× | 4.89 | 28,548.98 |
| scale-50000-16 | 3200000 | 12800000 | 43750 | 84.75 | 3,430.83 | 40.48× | 11.53 | TO |
| scale-100000-16 | 6400000 | 25600000 | 87500 | 179.21 | 7,986.17 | 44.56× | 23.92 | TO |

## Table 6 and the k = 4 control

| k | Bindings | Stream | Reuse | DuckDB |
| --- | --- | --- | --- | --- |
| 2 | 2304 | 0.48 | 0.31 | 1.61 |
| 4 | 18432 | 2.30 | 0.99 | 1.85 |
| 8 | 147456 | 14.26 | 4.56 | 2.51 |
| 16 | 1179648 | 104.60 | 30.70 | 4.89 |
| 24 | 3981312 | 315.41 | 89.39 | 7.57 |
| 32 | 9437184 | 764.67 | 189.96 | 11.36 |

## Table 7 and weekly proof times

| Weeks | Forced | Exact | Exact among ambiguous | Generate (s) | Check (s) | Replay (s) | End to end (s) | Gzip bytes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 351 | 344 | 348 | 165/168 | 16.384 | 2.861 | 3.327 | 20.275 | 195267 |

## Table 8

| Method | Certified | Attempts | Time | Retry nodes |
| --- | --- | --- | --- | --- |
| rectangle | 9 | 20 | 466.41 | — |
| greedy | 16 | 20 | 31.34 | 757, 398, 429, 554 |
| mip | 18 | 20 | 182.84 | 749, 551 |

## Dense margins in Section 9.4

| Instance | Simplex | IPM maximize | IPM minimize negative | Cuts |
| --- | --- | --- | --- | --- |
| latin-16 | 941.59 | unknown | 38.94 | 0.31 |
| latin-32 | timeout | unknown | 386.39 | 1.26 |
| latin-64 | timeout | 1,938.00 | 1,940.96 | 5.76 |
| latin-128 | — | — | — | 24.92 |
| planes-32 | 42.08 | unknown | 36.33 | — |
| planes-64 | 411.27 | unknown | 327.98 | — |
