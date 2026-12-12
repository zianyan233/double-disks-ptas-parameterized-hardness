# When the optimum size is not given

**A parameter separation for double disks** · Yuanhongde Wang · 12 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文说明](paper/proof.zh-CN.md) · [Lean sources](lean) · [Clean verification log](verification/clean.log)

For Question 1 (the best polynomial-time approximation factor), see [the companion PTAS manuscript](../q1/paper/main.pdf). The negative statement below is a conditional implication, not an unconditional impossibility theorem.

This unrefereed research note addresses **Question 2**, not the approximation question, in [Sayan Bandyapadhyay, Dagstuhl Seminar 25201, §5.1, p. 75](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue05/25201/DagRep.15.5.64/DagRep.15.5.64.pdf#page=12):

> Is the problem FPT in the number of radius 1 disks in an optimal solution?

Each prescribed site gets radius 1 or 2. Every client must be covered. The gain is the number of **distinct clients** reached by small disks, not the number of small disks. Write $κ$ for the minimum number of small disks among globally optimal assignments. The answer depends on what is supplied to the algorithm:

| Input and required output | Result |
| --- | --- |
| Instance only; always return the optimum value or an optimal assignment in time $f(κ)$ times a fixed polynomial | **Impossible unless FPT = W[1]**. This holds even for the size of *any* chosen optimum. |
| Instance and a promised bound $k ≥ κ$; return an unrestricted optimum | **FPT in $k$**. The resulting support may exceed $k$. |
| Test the promise, or impose a hard cap $k$ and ask if full gain is attainable | **W[1]-hard**. |

The model is deterministic bit complexity with rational coordinates. These statements distinguish conventions rather than resolving an ambiguity by changing the objective. The related [WADS paper, §3](https://doi.org/10.4230/LIPIcs.WADS.2025.7) discusses the parameter for **large** disks.

## Main argument

Reduce a graph with a target clique of size $r$ to a grid of side $s=2r+2$. Distinct rational positions encode a coverage instance and a baseline gain $L$. Each private reward uses two distinct clients. A single bonus client can outweigh the baseline only if **all** tiles change state. The resulting assignments satisfy:

* If there is a clique, the optimal gain is $L+1$.
* Otherwise, the unique optimum has gain $L$ and exactly $10s^2-2s$ small disks.

Run the hypothetical exact algorithm up to its worst advertised deadline for supports at most $10s^2$. A timeout means **yes**, since every no-instance must have finished. A completed run means yes exactly when the gain exceeds $L$. This would decide parameterized Clique in FPT time. The argument does **not** bound support on yes-instances and is not a two-sided parameter-preserving many-one hardness claim.

The proof with a supplied promise uses a different mechanism: truncate the vulnerable-client constraints, assign each constraint to a site with few remaining neighbors, and enumerate feasible supersets of all small feasible supports. An unrestricted maximizing extension suffices. This method need not certify a false promise.

## What is verified

* [DiskSentinel](lean/DiskSentinel.lean) and [DiskDomains](lean/DiskDomains.lean): nonwrapping monotone grid and equivalence to Clique.
* [DiskTable](lean/DiskTable.lean), [DiskDrift](lean/DiskDrift.lean), [DiskMicro](lean/DiskMicro.lean) and [DiskHalf](lean/DiskHalf.lean): periodic coarse incidences, strict drift margins and the four exact boundary comparisons.
* [DoubleDisksScore](lean/DoubleDisksScore.lean), [Grid](lean/DoubleDisksGrid.lean), [Clients](lean/DoubleDisksClients.lean) and [Instance](lean/DoubleDisksInstance.lean): distinct reward accounting, connected phase propagation, one-unit gap, fallback uniqueness and size. [Runtime](lean/DoubleDisksRuntime.lean) and [Minimum](lean/DoubleDisksMinimum.lean) implement the one-sided deadline and the actual minimum over optimal supports.
* [DiskActivation](lean/DiskActivation.lean), [DiskTransfer](lean/DiskTransfer.lean) and [Test](verification/Test.lean): individual comparison clauses on selected labels imply the correct source answer, including `uniform` and `uniform_any`.

**Boundary of the formalization.** The local incidences, reward readout and fallback feasibility are explicit inputs to `Dbl.Force.Grid.Layout`. `UniformDisk.Activation.Realizes` identifies the tile domains and individual comparison tests on selected labels. The paper matches the coordinate families to these interfaces. The kernel checks the constituent algebra, combinatorics and deadline logic, not a single end-to-end compilation from rational points to a complexity-theoretic lower bound. Bit lengths, the external W[1]-completeness of Clique, and the two appendices use mathematical proofs. No claim is made that Lean extracted or verified the Python programs.

The three exact suites include:

* [Integer generator and tests](verification/extension_check.py): 4,558,278 dense site-client checks, 204 nonempty graph/target combinations up to four vertices, separate path and triangle instances, and every one of the 2,097,152 assignments on a 21-site example. Exactly 641 are feasible; the optimal gain is 33, uniquely attained.
* [Independent rational geometry](verification/geometry_audit.py): 37,375 periodic comparisons and 4,595,801 distances in seven layouts reconstructed with exact fractions.
* [Independent score and clock tests](verification/score_audit.py): 1,251,984 assignments on 171 small incidence networks and 72,642 deadline cases, including nonmonotone bounds.

Finite tests are cross-checks, not the universal proof.

## Reproduce

Use Python 3.10 or newer, Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Lean and Mathlib already set up, run `lake env python3 -B /absolute/path/to/verify.py` in that Mathlib checkout. Alternatively, from this part’s directory with Elan and network access for the initial dependency fetch:

~~~sh
(cd lean && lake update && lake exe cache get)
(cd lean && lake env python3 -B ../verify.py)
sha256sum -c SHA256SUMS
~~~

The verifier compiles 14 source modules plus one combined check from a fresh temporary directory, treats warnings as errors, checks 79 distinct axiom reports against the permitted set (propositional extensionality, classical choice, quotient soundness), and compares all three exact test results with the stored JSON. The same command works as `python3 -B verify.py` when Lean is on PATH and Mathlib plus dependencies are on LEAN_PATH. Run Python without optimization. To regenerate the paper with a standard TeX installation, compile [main.tex](paper/main.tex) twice with XeLaTeX or run Tectonic.

To generate an exact instance from a simple graph with 1-based vertices:

~~~sh
echo '{"n":3,"r":3,"edges":[[1,2],[2,3],[1,3]]}' | python3 -B verification/sentinel.py > triangle.json
~~~

Divide every site and client coordinate by the common denominator `D`; the integer `threshold` is the target gain. This example has 3,856 sites, 57,569 clients and threshold 7,297. The generator is a reduction, not an optimizer.

AI tools assisted with exploration, proof development, verification code and exposition. No peer review or independent priority determination is asserted.
