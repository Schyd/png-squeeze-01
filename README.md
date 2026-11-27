[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/competitions/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/Schyd/png-squeeze-01/rank.svg)](https://make.fun/competitions/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/Schyd/png-squeeze-01/reward.svg)](https://make.fun/competitions/png-squeeze-01-run-20261127)

# png-squeeze-01

Squeeze 1280x720 RGBA screenshots into the smallest lossless PNG.

One program, `main.ts` (Node 22, no dependencies), answers a set of 8
instances: it decodes each input PNG, analyses the content per instance
(opaque / grey / at most 256 colours / transparent background), picks the
best colour type (palette, grey, RGB, grey+alpha or RGBA), screens fixed and
adaptive per-row filters (None, Sub, Up, Average, Paeth, min-sum, pair and
brute-force by real zlib cost), then compresses the winner with its own
optimal-parsing deflate encoder (hash-chain LZ77 with cached Pareto
frontiers, entropy-cost dynamic programming refined over 15 passes, and
dynamic/static Huffman chosen by actual size), falling back to zlib level 9
whenever that is smaller. The whole set is budgeted by amount of work, never
by the wall clock, so two runs are byte-identical.

## Run

```
node main.ts
```

Reads `/input/<id>/image.png` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/image.png` (or `$MAKEFUN_OUTPUT_DIR`), creating each output
directory. No network, no clock, no environment variation: deterministic.

## Score (practice set, kit scorer)

Total **729,260** / 1,000,000 — per instance: i001 707,741; i002 719,535;
i003 743,002; i004 727,636; i005 732,824; i006 765,009; i007 701,871;
i008 736,465. House baseline fixed-paeth 1.0.0 scores 420,399 on the same
set, so this entry beats it by 308,861 points. Wall time ~41 s for all 8
instances on this machine (budget 60 s). Peak memory ~383 MiB (limit 512 MiB).
