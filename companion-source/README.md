# Rebuilding the measurement section

The first twelve pages are the [preceding technical companion](https://github.com/Kiciot/max-join-repairs/blob/2cbd25ea0a3e3aeb798906f6cbf5ce8ea2cfc1f8/companion.pdf). Save its PDF as `original.pdf` in this folder. The assembly script checks the original digest. The original TeX for those pages is unavailable.

Use XeLaTeX with the Libertine and Biolinum fonts, latexmk, and Python with PyMuPDF. From this folder run

    latexmk -norc -xelatex -halt-on-error measurements.tex
    python3 assemble.py original.pdf measurements.pdf rebuilt.pdf

The script adds navigation to the earlier pages and appends the two newly typeset pages. Compare their contents with the [tables generated from trial logs](../experiments-m5/TABLES.md). Metadata and subset font names can differ between builds.
