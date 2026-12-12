import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-! Every negative site has two positive neighbours.  Its accounting group
contains one exclusive reward pair per incident positive, its own exclusive
pair, and one private pair per label.  A bridge is represented by a fixed
dummy large label, hence has two exclusive pairs and no selectable label. -/
namespace Dbl.Force
open Finset
open scoped Classical
noncomputable section

structure Network (P N L : Type) where
  left : N → P
  right : N → P
  root : P
  domain : N → Finset L

structure State (P N L : Type) where
  pos : P → Prop
  neg : N → Prop
  active : N → Finset L

namespace Network
variable {P N L : Type}

def Active (t : State P N L) : Prop :=
  (∀ p, t.pos p) ∧ (∀ w, ¬t.neg w) ∧ ∀ w, (t.active w).card = 1

def Idle (t : State P N L) : Prop :=
  (∀ p, ¬t.pos p) ∧ (∀ w, t.neg w)

def Safe (G : Network P N L) (t : State P N L) : Prop :=
  ∀ w, t.active w ⊆ G.domain w ∧ (t.active w).Nonempty ∧
    (t.neg w → ¬t.pos (G.left w) ∧ ¬t.pos (G.right w))

def Connected (G : Network P N L) : Prop :=
  ∀ R : P → Prop, (∀ w, R (G.left w) ↔ R (G.right w)) → ∀ p, R p ↔ R G.root

def unit (a : Prop) : ℕ := if a then 1 else 0

def pairs (G : Network P N L) (t : State P N L) (w : N) : ℕ :=
  unit (t.pos (G.left w)) + unit (t.pos (G.right w)) +
    if t.neg w then (G.domain w).card + 1 else (G.domain w).card - (t.active w).card

def cap (G : Network P N L) (w : N) : ℕ := (G.domain w).card + 1

def Aligned (G : Network P N L) (t : State P N L) (w : N) : Prop :=
  (t.pos (G.left w) ↔ ¬t.neg w) ∧ (t.pos (G.right w) ↔ ¬t.neg w) ∧
    (¬t.neg w → (t.active w).card = 1)

variable {G : Network P N L} {t : State P N L}

theorem group_rule (h : G.Safe t) (w : N) :
    G.pairs t w ≤ G.cap w ∧ (G.pairs t w = G.cap w ↔ G.Aligned t w) := by
  obtain ⟨hsub,hne,hpair⟩ := h w
  have sz := card_le_card hsub
  have pos := card_pos.mpr hne
  unfold pairs cap Aligned unit
  by_cases z : t.neg w
  · obtain ⟨a,b⟩ := hpair z
    simp [z,a,b]
  · by_cases a : t.pos (G.left w) <;> by_cases b : t.pos (G.right w) <;>
      simp [a,b,z] <;> omega

theorem phases (c : G.Connected) (h : ∀ w, G.Aligned t w) :
    Active t ∨ Idle t := by
  have flat := c t.pos (fun w => (h w).1.trans (h w).2.1.symm)
  by_cases a : t.pos G.root
  · have pos := fun p => (flat p).mpr a
    have neg := fun w => (h w).1.mp (pos _)
    exact Or.inl ⟨pos,neg,fun w => (h w).2.2 (neg w)⟩
  · have pos : ∀ p, ¬t.pos p := fun p hp => a ((flat p).mp hp)
    exact Or.inr ⟨pos,fun w => by
      by_contra hn
      exact pos _ ((h w).1.mpr hn)⟩

variable [Fintype N]

def total (G : Network P N L) (t : State P N L) := ∑ w, G.pairs t w
def limit (G : Network P N L) := ∑ w, G.cap w
def score (G : Network P N L) (t : State P N L) :=
  2 * G.total t + unit (t.pos G.root)
def baseline (G : Network P N L) := 2 * G.limit

theorem total_le (h : G.Safe t) : G.total t ≤ G.limit :=
  sum_le_sum fun w _ => (group_rule h w).1

theorem total_eq (h : G.Safe t) :
    G.total t = G.limit ↔ ∀ w, G.Aligned t w := by
  rw [total,limit,sum_eq_sum_iff_of_le (fun w _ => (group_rule h w).1)]
  simp only [mem_univ,forall_const,(group_rule h _).2]

theorem active_score (h : G.Safe t) (a : Active t) :
    G.score t = G.baseline + 1 := by
  have ht : G.total t = G.limit :=
    (total_eq h).mpr fun w =>
      ⟨iff_of_true (a.1 _) (a.2.1 w),iff_of_true (a.1 _) (a.2.1 w),fun _ => a.2.2 w⟩
  simp [score,baseline,ht,unit,a.1]

theorem idle_score (h : G.Safe t) (a : Idle t) : G.score t = G.baseline := by
  have ht : G.total t = G.limit :=
    (total_eq h).mpr fun w =>
      ⟨iff_of_false (a.1 _) (not_not.mpr (a.2 w)),
       iff_of_false (a.1 _) (not_not.mpr (a.2 w)),fun hn => (hn (a.2 w)).elim⟩
  simp [score,baseline,ht,unit,a.1]

theorem upper (h : G.Safe t) : G.score t ≤ G.baseline + 1 := by
  have lim := total_le h
  unfold score baseline unit
  split <;> omega

theorem force (c : G.Connected) (h : G.Safe t) (good : G.baseline ≤ G.score t) :
    Active t ∨ Idle t := by
  apply phases c
  apply (total_eq h).mp
  have lim := total_le h
  unfold score baseline unit at good
  split at good <;> omega

theorem improves (c : G.Connected) (h : G.Safe t) :
    G.baseline < G.score t ↔ Active t := by
  constructor
  · intro high
    rcases force c h high.le with yes | no
    · exact yes
    · rw [idle_score h no] at high
      exact (lt_irrefl _ high).elim
  · intro yes
    rw [active_score h yes]
    omega

theorem ties (c : G.Connected) (h : G.Safe t) :
    G.score t = G.baseline ↔ Idle t := by
  constructor
  · intro eq
    rcases force c h eq.ge with yes | no
    · rw [active_score h yes] at eq
      omega
    · exact no
  · exact idle_score h

#print axioms group_rule
#print axioms phases
#print axioms total_eq
#print axioms active_score
#print axioms idle_score
#print axioms upper
#print axioms force
#print axioms improves
#print axioms ties
end Network
end
end Dbl.Force
