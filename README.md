# math

Three AI-assisted research manuscripts by Lutian Wang, with editable sources and computational companion materials. The arguments await independent review.

| Paper | Topic |
| --- | --- |
| [Sums of dilates and conditional entropy](transcendental-dilates/) | Additive combinatorics |
| [Colengths of products and Lech's inequality](lech-lattice/) | Commutative algebra |
| [Lattice points in simplices and Fano superrigidity](diagonal-simplices/) | Algebraic geometry and lattice counting |

Each folder contains a 50-word introduction, the English PDF and LaTeX source, a Chinese edition from the audit package, and the scripts and records relevant to that paper.

## Build the PDFs

Run the commands in the paper's directory, replacing `<stem>` with the corresponding file stem.

```sh
pdflatex <stem>.tex
pdflatex <stem>.tex
xelatex <stem>_zh.tex
xelatex <stem>_zh.tex
```

The English sources use AMS-LaTeX and Latin Modern. The Chinese sources use CTeX with Fandol and TeX Gyre Pagella fonts. The included Chinese PDFs were built with the audit package's vector headers. To reproduce that layout, install ReportLab and pypdf and run the command below from the repository root. The script puts rebuilt PDFs under `output/pdf/`.

```sh
python render_notes.py <stem>_zh
```

## Verification

Run the commands in each paper's README with Python assertions enabled. The finite checks test selected formulas and examples. The chamber enumeration and the coverage argument in the third paper's appendix together support the minima through dimension eight. The [cross-paper audit notes](proof-audit.zh.md) discuss proof dependencies, the scope of the checks, and how these projects arose from work on Erdős Problem 101.
