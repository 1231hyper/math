# Colengths of products and Lech's inequality

Lutian Wang · AI-assisted research draft

## Introduction

This paper derives lower bounds for the colength of primary ideals in Noetherian local rings from normalized Hilbert–Samuel multiplicity. In regular local rings, it proves a sharp product inequality with an equality characterization. It also strengthens Lech's inequality using the number of generators and handles mixed characteristic through normalized length.

## Files

- English edition [PDF](lech_lattice.pdf) · [LaTeX source](lech_lattice.tex).
- Chinese audit edition [PDF](lech_lattice_zh.pdf) · [LaTeX source](lech_lattice_zh.tex).
- [Verification script](verify_lech.py) and [recorded results](verification_lech.json).

## Reproduce the checks

Run from this directory.

Use Python 3.9 or later.

```sh
python -I -B verify_lech.py
```

The script runs eight finite checks covering rational lattice counts, monomial examples, and products of finite lower sets.

See the [repository README](../README.md#build-the-pdfs) for PDF build commands.
