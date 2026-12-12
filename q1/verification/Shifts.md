# Discrete shifts and accounting

Modules Shift then Accounting. Namespace KDD.Shift. Coordinates are real;
all finite weights and gains are natural numbers and all bounds are exact.

1. `window` lifts every bad shift residue modulo J to an integer in
   (a/step, a/step+k]. The chosen integers are distinct modulo J, so injection
   into the corresponding integer interval proves cardinality at most k.
   `strip_iff` uses the next boundary to implement the deleted region
   [L-5,L) in every tile. `strip_card` gives 5 per coordinate, including
   negative locations. `boundary_iff` identifies the actual mesh shifts
   and all integer translates, testing a closed clearance band.
2. For J=100q and m=100000q, `angular_card` gives ≤2 bad indices for
   mesh π/m and gap 100/(10000qm). The modulo-π wrap is subsumed in all
   integer translates because m is integral. `lattice_card` gives ≤1 per
   coordinate for mesh 1/16 and gap 10/m. These direct bounds suffice
   without using or rounding any continuous probability measure.
   `average`, `two_axes`, `outer_shift`, `angle_shift`, `lattice_shift`
   give the weighted choices, each losing at most total weight divided by q.
3. `top_exists`, `cheap_guards`, `guard_count` prove that protecting the
   top 2qG (or all if fewer) controls any at most two further choices per
   group. This includes empty sets, duplicated choices, and G=0.
4. `outer_charge` indexes optimum reward labels by the coordinates of their
   chosen witnesses. For a tile, use `local_charge` with C the locally
   gained client labels, S the regular positive-weight sites before
   protection, and owner each client's chosen winning site. For anchor
   rewards choose the covering anchor, which is outside S. Equivalently,
   use a dummy owner outside S for guaranteed clients. The code counts
   fibers exactly, so rewards are charged only once. The protected set T
   comes before the guards D and angular index a. The lattice coordinates
   may be arbitrary functions chosen *after* a; for sites no longer
   relevant extend their coordinates arbitrarily. The sole coverage
   premise for this counting implication is that every missed reference
   reward had its owner in S and dropped by guards or a bad boundary.
   `local_choice` also gives the same bound for arbitrary natural weights.
5. `aggregate` composes the cleared-denominator inequalities for the outer
   choice, individual tiles, and the reported gain, proving
   (q-4)OPT ≤ q·reported for q≥5. `factors` gives both the (1-ε) and
   (1+ε) conventions with their respective q bounds.

These are the weight and discrete-shift implications, not a formalization
of every geometric step proving the coverage premise. In particular, the
separation of tiles, directional eligibility of surviving owners, and
feasibility checks belong to the independent geometric argument.
