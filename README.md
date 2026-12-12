# Covering by double disks: approximation and parameterized complexity

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25125895.svg)](https://doi.org/10.5281/zenodo.25125895)

**Yuanhongde Wang · 12 December 2026 · Two unrefereed manuscripts**

[Combined PDF, 17 pages](paper/main.pdf) · [Approximation](q1) · [Optimal support](q2) · [中文：近似算法](q1/paper/proof.zh-CN.md) · [中文：参数复杂度](q2/paper/proof.zh-CN.md) · [Verification](verification/clean.log)

This repository addresses both questions in [Sayan Bandyapadhyay, “Covering by Double Disks,” Dagstuhl Seminar 25201, §5.1, p. 75](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue05/25201/DagRep.15.5.64/DagRep.15.5.64.pdf#page=12). Each prescribed access point in the plane must use one closed disk of radius **1 or 2**. All clients must be served. Gain is the number of **distinct clients covered by at least one chosen small disk**. This is not the number of chosen small disks.

The model is deterministic bit complexity. Coordinates are rational; input size includes their binary encoding. Trying all large disks detects infeasibility. The guarantees below concern feasible instances.

## Results

| Question | Conclusion |
| --- | --- |
| [Q1. Best polynomial-time approximation](q1/paper/main.pdf) | **PTAS.** For every fixed $\epsilon>0$, the algorithm returns a feasible assignment with $\mathrm{OPT}\le(1+\epsilon)\,\mathrm{gain}$. The infimum factor is 1. Unless P=NP, neither a polynomial exact solver nor an FPTAS exists. No EPTAS lower bound is asserted. |
| [Q2. Number of small disks in an optimum](q2/paper/main.pdf) | **The answer depends on the input convention.** Without a bound supplied, exact FPT optimization would imply FPT = W[1]. Given a promised upper bound on some optimum's support, unrestricted-output optimization is FPT. Testing the promise, or requiring support at most the budget to attain full gain, is W[1]-hard. |

**Q1.** The comparison is to the global optimum for the client objective. For fixed integer $q\ge5$ the returned gain is at least $(1-4/q)\,\mathrm{OPT}$. The algorithm uses a pair of guards per directional group, two rank guesses per pair of transverse signed channels, and a path dynamic program on occupied cells. The polynomial's exponent depends on the accuracy. The integrality of the objective and the gap from Q2 exclude an FPTAS unless P=NP. The related [WADS 2025 paper](https://doi.org/10.4230/LIPIcs.WADS.2025.7) treats a more general pair of radii; our scheme is for the radii in the seminar problem.

**Q2.** Let $\kappa$ denote the minimum number of radius-1 disks in a globally optimal assignment. A single algorithm given only the instance and returning even its optimum **value** in time $f(\kappa)N^c$ for computable $f$, input bit length $N$ and constant $c$ would decide parameterized Clique in FPT time. The same implication holds with the size of any chosen optimum. The reduction controls the support on no-instances, where the optimum is unique. A one-sided deadline suffices; this is **not** a two-sided parameter-preserving many-one reduction or an unconditional separation of complexity classes. When an integer $k$ with the promise $\kappa\le k$ is part of the input, the positive algorithm can output an optimum using **more** than $k$ small disks and need not detect a false promise.

## Evidence and limits

| Part | Manuscript source | Lean 4 + Mathlib | Exact finite checks |
| --- | --- | --- | --- |
| Q1 | [TeX](q1/paper/main.tex) | [12 modules](q1/lean) + [combined check](q1/verification/Test.lean), [102 reports](q1/verification/clean.log) | [5 suites](q1/verification) covering the model, guards, ranks, path DP and discrete shifts |
| Q2 | [TeX](q2/paper/main.tex) | [14 modules](q2/lean) + [combined check](q2/verification/Test.lean), [79 reports](q2/verification/clean.log) | [3 suites](q2/verification) covering geometry, scoring, reduction instances and deadlines |

Lean checks structural results at explicit interfaces. For Q1 the paper supplies the angular classification, the routing construction, and the passage from scheduling lemmas to the algorithm. For Q2 the paper matches the coordinate families to the formal incidence and score interfaces, and gives ordinary proofs of the two supplied-bound variants. Input encoding, complexity analyses and external hardness results use mathematical arguments. These manuscripts are **not** an end-to-end machine-checked complexity theorem. The exact scripts test finite cases; their success is not used as a universal proof.

[Q1 verification guide](q1/README.md#what-is-verified) · [Q2 verification guide](q2/README.md#what-is-verified) · [Machine-readable result](RESULT.json)

## Reproduce both parts

Requirements: Python 3.10 or later without optimization, Lean 4.33.1, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Both parts use exactly the same toolchain. With Lean on `PATH` and the pinned dependencies on `LEAN_PATH`, run:

~~~sh
python3 -B verify.py
sha256sum -c SHA256SUMS
~~~

For initial setup with Elan and network access, a single Mathlib checkout suffices:

~~~sh
(cd q1/lean && lake update && lake exe cache get)
(cd q1/lean && lake env python3 -B ../../verify.py)
~~~

The wrapper cold-compiles both parts separately in temporary directories, treats warnings as errors, checks the 181 axiom reports against `propext`, `Classical.choice` and `Quot.sound`, compares eight exact suites against their JSON, and requires byte-identical outputs to the recorded logs. The verification uses only the Python standard library beyond the Lean environment.

To rebuild the combined PDF, compile [the overview](paper/overview.tex) and each part's `main.tex` with Tectonic or XeLaTeX. Then run `python3 -B paper/build.py` with the optional publishing dependency `pypdf==6.21.4`. Each part keeps its own pagination. The combined PDF bookmarks give direct access to both papers.

AI tools assisted in exploration, mathematical derivations, software and exposition. The manuscripts have not undergone external peer review. A status in a result file describes the conclusion of the paper, not external acceptance, priority or approval.
