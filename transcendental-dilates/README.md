# Sums of dilates and conditional entropy

Lutian Wang · AI-assisted research draft

## Introduction

This paper uses conditional entropy to study sums of finite sets with their transcendental dilates. It establishes the product lower bound conjectured by Bloom, derives sharp asymptotics for the smallest dilate sumsets, and analyzes the effect of ordinary doubling. Further results address algebraically independent multipliers and growing integer coefficient tuples.

## Files

- English edition [PDF](transcendental_dilates.pdf) · [LaTeX source](transcendental_dilates.tex).
- Chinese audit edition [PDF](transcendental_dilates_zh.pdf) · [LaTeX source](transcendental_dilates_zh.tex).
- [Verification script](verify_dilates.py) and [recorded results](verification.json).
- [A short proof of Bloom's conjectured product bound](bloom-short-proof.zh.md) in Chinese.
- [Prefix-by-prefix check of the zero-marker argument](zero-marker-audit.zh.md) in Chinese.

## Reproduce the checks

Run from this directory.

Use Python 3.9 or later with NumPy and SciPy. The recorded run used NumPy 2.0.2 and SciPy 1.13.1.

```sh
python -I -B verify_dilates.py
```

The script runs 20 finite checks. Some entropy and optimization checks use floating-point arithmetic.

See the [repository README](../README.md#build-the-pdfs) for PDF build commands.
