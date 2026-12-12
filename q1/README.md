# A polynomial-time approximation scheme for covering by double disks

**Yuanhongde Wang · 12 December 2026 · Research manuscript**

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文说明](paper/proof.zh-CN.md) · [Lean sources](lean) · [Verification log](verification/clean.log)

This manuscript addresses **Question 1** in [Sayan Bandyapadhyay's problem, Dagstuhl Seminar 25201, §5.1, p. 75](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue05/25201/DagRep.15.5.64/DagRep.15.5.64.pdf#page=12). Assign each access point a closed disk of radius **1 or 2**. Serve every client. Gain counts the **distinct clients** covered by at least one radius-1 disk, not the number of such disks. The related [WADS 2025 paper](https://doi.org/10.4230/LIPIcs.WADS.2025.7) states a $2.5+\epsilon$ approximation for a more general pair of radii.

## Result

For rational planar input, the deterministic algorithm detects infeasibility or returns a feasible assignment. For every fixed integer $q\ge5$, its running time is polynomial in input bit length and its gain satisfies

$$
q\,\mathrm{gain}\;\ge\;(q-4)\,\mathrm{OPT}.
$$

Taking $q\ge4(1+\epsilon)/\epsilon$ gives factor $1+\epsilon$. The infimum polynomial-time approximation factor is 1. The separate Clique reduction for Question 2 implies that a polynomial exact solver would yield P=NP. An FPTAS would also yield such a solver, by taking $\epsilon=1/(2n+2)$ for $n$ clients. This does **not** rule out an EPTAS. No claim is made here for other pairs of radii or a practical running-time exponent.

## Why the coupling matters

Clients already within 1 of some site need no coverage constraint, but they carry the entire objective. In the three-site example on page 1 of the paper, the best assignment with two small disks earns only two clients, whereas one small disk earns three.

The proof uses an optimal assignment only to identify a good branch of a finite enumeration:

1. Inside a bounded square, protect heavy owners of client rewards, and set two tangential extremes per group to radius 2. Remaining hard contacts then point along the same unoriented axis as that group's rewards.
2. Two ranks per pair of transverse signed channels suffice to route each query to a single direction. Guessed coverage never counts as a score or satisfies a constraint.
3. Within one direction, the candidate site cells form paths. A radius-2 test cannot skip an occupied intermediate cell, since a site there would be within 1. Monotone disk-envelope witnesses allow a one-pass dynamic program with one color per site.

## What is verified

The Lean files verify the core structural lemmas and their stated combinations, **not** a fully mechanized Turing machine implementing the PTAS.

- [Guards](lean/Guards.lean) verifies the nearest-site, transverse-bin and guard inequalities on real coordinates.
- [Shift](lean/Shift.lean), [Accounting](lean/Accounting.lean) and [Protection](lean/Protection.lean) prove exact finite shift counts, the weighted loss bounds, reference-coloring feasibility after the filters, and the uncharged-owner implication. [Shift guide](verification/Shifts.md).
- [Contract](lean/Contract.lean) and [Ranks](lean/Ranks.lean) handle clamped arcs, bounded strict contraction, finite rank descriptions including equalities, and the pointwise channel choice.
- [Lattice](lean/Lattice.lean), [Envelope](lean/Envelope.lean), [Schedule](lean/Schedule.lean), [Pointer](lean/Pointer.lean) and [PathBridge](lean/PathBridge.lean) verify shifted lattice slots, the no-skip criterion, monotone winners with closed disk tests, and simultaneous scheduling. [Crosswalk](verification/Crosswalk.md).
- [Combiner](lean/Combiner.lean) proves that any feasible mode solutions give physical coverage, counts the distinct labels by mode, and composes the routing hypotheses and shift estimates into a tile bound for any independent mode optima. In particular, `KDD.Combiner.tile_output` distinguishes the local optimum's gained labels from the entire reward set.
- [Test](verification/Test.lean) composes the outer and local bounds into both approximation conventions and verifies the integer-gap implication.

The paper supplies the geometry establishing the logical interfaces: separation by outer tiles, angular choices, eligibility of each uncharged owner, and formation of a correct routing profile. It also describes how the verified scheduling lemmas yield the dynamic program and accounts for enumeration and bit cost. These are proof obligations in the manuscript, not claims hidden by sample testing.

## Exact finite tests

| Script | Scope of the recorded run |
| --- | --- |
| [Original model](verification/model_audit.py) | 1,651 small inputs, 20,803 physical assignments, 1,003,723 branch patterns, duplicate-coordinate and infeasible cases |
| [Guard geometry](verification/guard_audit.py) | 108 rational chains, 44,928 hard contacts, 4,752 contacts missed by both guards, including boundary and opposite-direction cases |
| [Rank comparisons](verification/rank_audit.py) | 226,576 comparisons, including 784 simultaneous ties; 4,617 admissible channel patterns |
| [Lattice DP](verification/path_audit.py) | 76 layouts checked against 9,712 colorings; 601,657 dynamic-program states, 164,736 winner tests |
| [Shifts and accounting](verification/audit_shifts.py) | 91,072 guard sets, 15,158,744 shift probes, 54 complete charging chains |

The scripts use exact arithmetic for the cases tested. They are independent tests of components, not an exhaustive run of the entire asymptotic algorithm.

## Reproduce

Use Python 3.10 or later, Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In an existing environment with Lean on `PATH` and the pinned dependencies on `LEAN_PATH`, run `python3 -B verify.py`. Alternatively, from this directory with Elan and network access for the initial setup:

~~~sh
(cd lean && lake update && lake exe cache get)
(cd lean && lake env python3 -B ../verify.py)
sha256sum -c SHA256SUMS
~~~

The verifier compiles 12 modules plus the combined check in a fresh temporary directory with warnings as errors. It checks 102 distinct axiom reports against the permitted standard set (`propext`, `Classical.choice`, `Quot.sound`) and compares all five exact Python runs against their recorded JSON. Run Python without optimization. The PDF can be rebuilt with Tectonic or two passes of XeLaTeX.

AI tools assisted with exploration, mathematical derivations, verification code and drafting. The manuscript is not externally peer reviewed; no independent priority claim is made.
