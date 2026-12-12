import DoubleDisksClients
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Interface to the physical construction.  It records *local* incidences,
the reward readout and feasibility of the all-negative-small assignment.
No consistency of label choices or optimality is part of this interface. -/
namespace Dbl.Force.Grid
open Network Finset
open scoped Classical
noncomputable section

structure Layout (k : ℕ) (L : Type) where
  allowed : Tile k → Finset L
  feasible : Finset (Site k L) → Prop
  gain : Finset (Site k L) → ℕ
  listed : ∀ S, feasible S → ∀ b q, Sum.inr (.inr (b,q)) ∈ S → q ∈ allowed b.1
  readout : ∀ S, feasible S → gain S = rewards allowed S
  paired : ∀ S, feasible S → links S
  forced : ∀ S, feasible S → forceTest allowed S
  locked : ∀ S, feasible S → locks allowed S
  backup : feasible (fallback k L)

namespace Layout
variable {k : ℕ} {L : Type} [Inhabited L] (I : Layout k L)

def state (S : Finset (Site k L)) := play I.allowed S
def base := (net I.allowed).baseline
def yes : Prop := ∃ S, I.feasible S ∧ Active (I.state S)
def optimal (S : Finset (Site k L)) :=
  I.feasible S ∧ ∀ T, I.feasible T → I.gain T ≤ I.gain S

theorem base_eq :
    I.base = 16 * ((∑ u, (I.allowed u).card) + (k+1)^2) + 4 * (2 * (k+1) * k) := by
  have tiles : Fintype.card (Tile k) = (k+1)^2 := by simp [Tile,pow_two]
  have slots : Fintype.card (Fin 4 × Bool) = 8 := by simp
  rw [base,baseline,limit,Fintype.sum_sum_type]
  -- Eight copies of each tile domain, plus two reward pairs per bridge.
  simp only [cap,net,Sum.elim_inl,Sum.elim_inr,card_singleton]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,bridge_count,slots]
  rw [← Finset.mul_sum, sum_add_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,tiles,Nat.cast_id]
  ring

variable {S : Finset (Site k L)}

theorem safe (h : I.feasible S) : (net I.allowed).Safe (I.state S) :=
  safe_play I.allowed S (I.paired S h) (I.forced S h)

theorem gain_eq (h : I.feasible S) : I.gain S = (net I.allowed).score (I.state S) :=
  (I.readout S h).trans (reward_eq I.allowed S)

theorem tie (h : I.feasible S) : I.gain S = I.base ↔ S = fallback k L := by
  rw [I.gain_eq h,base,ties (connected _) (I.safe h)]
  exact idle_iff I.allowed S (I.locked S h) (I.listed S h)

theorem backup_gain : I.gain (fallback k L) = I.base := (I.tie I.backup).mpr rfl

theorem better (h : I.feasible S) : I.base < I.gain S ↔ Active (I.state S) := by
  rw [I.gain_eq h]
  exact improves (connected _) (I.safe h)

theorem win (h : I.feasible S) (a : Active (I.state S)) : I.gain S = I.base + 1 :=
  (I.gain_eq h).trans (active_score (I.safe h) a)

theorem bound (h : I.feasible S) : I.gain S ≤ I.base + 1 := by
  rw [I.gain_eq h]
  exact upper (I.safe h)

theorem best_of_yes (h : I.feasible S) (a : Active (I.state S)) : I.optimal S := by
  refine ⟨h,fun T ht => ?_⟩
  rw [I.win h a]
  exact I.bound ht

theorem best_of_no (hn : ¬I.yes) : I.optimal (fallback k L) := by
  refine ⟨I.backup,fun T ht => ?_⟩
  rw [I.backup_gain]
  exact le_of_not_gt (fun high => hn ⟨T,ht,(I.better ht).mp high⟩)

theorem has_best : ∃ S, I.optimal S := by
  by_cases h : I.yes
  · obtain ⟨S,hS,a⟩ := h
    exact ⟨_,I.best_of_yes hS a⟩
  · exact ⟨_,I.best_of_no h⟩

theorem strict_iff (opt : I.optimal S) : I.base < I.gain S ↔ I.yes := by
  constructor
  · exact fun h => ⟨S,opt.1,(I.better opt.1).mp h⟩
  · rintro ⟨T,hT,a⟩
    exact lt_of_lt_of_le ((I.better hT).mpr a) (opt.2 _ hT)

theorem gap (opt : I.optimal S) :
    I.gain S = I.base + if I.yes then 1 else 0 := by
  have lb := opt.2 _ I.backup
  rw [I.backup_gain] at lb
  have ub := I.bound opt.1
  have eq := I.strict_iff opt
  by_cases h : I.yes
  · rw [if_pos h]
    have hi := eq.mpr h
    omega
  · rw [if_neg h]
    have hi : I.gain S ≤ I.base := le_of_not_gt (fun t => h (eq.mp t))
    omega

theorem no_unique (hn : ¬I.yes) (opt : I.optimal S) : S = fallback k L := by
  apply (I.tie opt.1).mp
  rw [I.gap opt,if_neg hn,add_zero]

theorem no_size (hn : ¬I.yes) (opt : I.optimal S) :
    S.card = 8 * (k+1)^2 + 2 * (k+1) * k := by
  rw [I.no_unique hn opt,fall_count]

#print axioms base_eq
#print axioms tie
#print axioms backup_gain
#print axioms better
#print axioms win
#print axioms bound
#print axioms has_best
#print axioms strict_iff
#print axioms gap
#print axioms no_unique
#print axioms no_size
end Layout
end
end Dbl.Force.Grid
