# Lattice points in simplices and Fano superrigidity

Lutian Wang · AI-assisted research draft

## Introduction

This paper counts lattice points in simplices whose sloping face passes through a diagonal point. The sharp open face count gives minimal colengths at smooth points and supports applications to birational superrigidity and K-stability of Fano manifolds. For the closed face, it gives exact minima through dimension eight and asymptotics.

## Files

- English edition [PDF](diagonal_simplices.pdf) · [LaTeX source](diagonal_simplices.tex).
- Chinese audit edition [PDF](diagonal_simplices_zh.pdf) · [LaTeX source](diagonal_simplices_zh.tex).
- [Verification script](verify_simplices.py) and [recorded results](verification_simplices.json).
- [Python chamber enumeration](verify_kollar.py) and [recorded results through dimension eight](chambers_through_8.json).
- [C++ chamber replay](replay_kollar.cpp) and [recorded replay output](chambers_replay.txt).

## Reproduce the checks

Run from this directory.

Use Python 3.9 or later for the nine finite checks.

```sh
python -I -B verify_simplices.py
```

To reproduce the appendix's exact enumeration through dimension eight, use Python with NumPy or compile the separate C++14 implementation.

```sh
python -I -B -u verify_kollar.py --through 8 --verbose
g++ -std=c++14 -O3 -Wall -Wextra -o replay_kollar replay_kollar.cpp
./replay_kollar 8
```

In Windows PowerShell, use `-o replay_kollar.exe` and run `.\replay_kollar.exe 8`. The dimension-eight replay is substantially slower than the lower-dimensional cases. The expected minima in dimensions five through eight are 176, 638, 2,354, and 8,789.

See the [repository README](../README.md#build-the-pdfs) for PDF build commands.
