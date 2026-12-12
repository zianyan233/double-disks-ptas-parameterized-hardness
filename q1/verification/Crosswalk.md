# Local envelope and scheduling checks

For §6 use distinct advance events and globally distinct query events. A query
shared by two incident cells is **one** event with two projections. Cells,
real sites, and clients retain their labels even when coordinates coincide.

* Envelope.lean: `KDD.side_winners` takes the prescribed color's rank set
  s within 1,…,m and real data in one list's frame. Horizontally
  (x−a_i)^2 ≤ r^2 suffices; all queries must lie weakly above all listed
  sites, or all weakly below. At the same abscissa an arbitrary fixed
  total order is allowed. It supplies nondecreasing ranks; at rank zero
  (absent color) Hit is false because 0 ∉ s. Hit tests active membership
  and the closed squared-distance inequality. The selected rank hits iff
  some required-color site hits. The divide-free chord identity and Monge
  inequality work at ties and endpoints, and reflection does not reverse
  horizontal order.
* Schedule.lean: `KDD.weave_forest` permits any leaf-elimination order
  (more generally a running-intersection order). Start from the raw
  enumeration of all advance and query events without duplicates, e.g.
  advances first and then a concatenation of query lists in their ordered
  form. Each cell stably sorts its projection by the clock. Shared
  projections agree because both cells see the same list and the clock
  is nondecreasing on this list. An isolate or a leaf can then be glued
  without changing any retained cell's entire order.
* Pointer.lean: `KDD.path_schedule` numbers cells by column, residue, then
  increasing occupied slot. `NoSkip` means an event touches no two cells
  with a third cell strictly between them in that order, as required in
  §5. The clock at a cell gives advance j value 2j and a query assigned
  witness k value 2k+1. A single global permutation preserves each
  nondecreasing incident list. At every query split, for **each** incident
  cell v the advances j in 1,…,m_v preceding the event are exactly j ≤ k;
  all j > k follow it. This gives the intended current pointer at both
  endpoints, including k=0 and k=m_v.

The application sets Q = Fin (length of list) and uses the frame's sorted
coordinates. Feed the resulting witnesses to the local clocks. The raw
data must contain one distinct advance per real site, no other advances,
and every remaining query once. At a shared list the radius, sign at
each endpoint, and prescribed color are constant; this is needed to
apply a single instance of side_winners there. The abstract schedule
theorem requires the resulting shared clock orders, not a geometric
assumption. For single-cell lists its preservation clause applies to
each list separately. Numeric lattice geometry, color feasibility,
evaluation of DP rewards, and machine-complexity estimates are not
assumptions hidden in these modules: those are separate paper arguments.

Order: Envelope and Schedule independent, Pointer imports Schedule.
Replay in Lean 4.33.1 with Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474. No added axioms.
