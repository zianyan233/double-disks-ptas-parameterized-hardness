import Mathlib.Data.Nat.Basic

/-! One-sided deadline for optimization with **unsupplied** parameter.
The simulation accepts on timeout.  A bound on NO instances alone suffices.
These lemmas do not posit a running-time bound on the reduction's YES cases. -/
namespace Dbl.Force.Clock

def envelope (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | i + 1 => max (envelope f i) (f (i + 1))

theorem le_envelope (f : ℕ → ℕ) {i m : ℕ} (h : i ≤ m) : f i ≤ envelope f m := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    simp [this, envelope]
  | succ m ih =>
    rw [envelope]
    by_cases hi : i ≤ m
    · exact le_trans (ih hi) (le_max_left _ _)
    · have : i = m + 1 := by omega
      rw [this]
      exact le_max_right _ _

def deadline (f : ℕ → ℕ) (bound bits c : ℕ) : ℕ :=
  envelope f bound * bits ^ c

def answer (base : ℕ) : Option ℕ → Bool
  | none => true
  | some v => decide (base < v)

/-- A probe may not halt in the allotted time; a completed run must
return the true optimum.  No padding or knowledge of the optimizer's
answer or its chosen support size is used as input to the probe. -/
theorem one_sided_probe (yes : Prop) (base bound k : ℕ) (probe : ℕ → Option ℕ)
    (f : ℕ → ℕ) (N c : ℕ)
    (accurate : ∀ t v, probe t = some v → (base < v ↔ yes))
    (finish : ∀ t, f k * N^c ≤ t → ∃ v, probe t = some v)
    (small : ¬yes → k ≤ bound) :
    answer base (probe (deadline f bound N c)) = true ↔ yes := by
  cases h : probe (deadline f bound N c) with
  | none =>
    refine iff_of_true rfl ?_
    by_contra no
    obtain ⟨v,hv⟩ := finish (deadline f bound N c)
      (Nat.mul_le_mul_right _ (le_envelope f (small no)))
    rw [h] at hv
    contradiction
  | some v =>
    simp only [answer,decide_eq_true_eq]
    exact accurate _ _ h

#print axioms one_sided_probe

def accept (baseline answer elapsed deadline : ℕ) : Prop :=
  deadline < elapsed ∨ baseline < answer

theorem one_sided {yes : Prop} {baseline answer elapsed deadline : ℕ}
    (hans : baseline < answer ↔ yes)
    (hno : ¬yes → elapsed ≤ deadline) :
    accept baseline answer elapsed deadline ↔ yes := by
  refine ⟨?_, fun h => Or.inr (hans.mpr h)⟩
  rintro (h | h)
  · by_contra hn
    exact (Nat.not_lt.mpr (hno hn)) h
  · exact hans.mp h

theorem deadline_correct {yes : Prop} {baseline answer elapsed bound bits c k : ℕ}
    (f : ℕ → ℕ)
    (answer_ok : baseline < answer ↔ yes)
    (runtime : elapsed ≤ f k * bits ^ c)
    (no_parameter : ¬yes → k ≤ bound) :
    accept baseline answer elapsed (deadline f bound bits c) ↔ yes := by
  apply one_sided answer_ok
  intro hno
  exact le_trans runtime (Nat.mul_le_mul_right _ (le_envelope f (no_parameter hno)))

theorem bounded_no {yes : Prop} {baseline answer elapsed bits c k s : ℕ}
    (f : ℕ → ℕ)
    (answer_ok : baseline < answer ↔ yes)
    (runtime : elapsed ≤ f k * bits ^ c)
    (no_support : ¬yes → k = 8 * (s * s) + 2 * (s * (s - 1))) :
    accept baseline answer elapsed (deadline f (10 * (s * s)) bits c) ↔ yes := by
  apply deadline_correct f answer_ok runtime
  intro h
  have := Nat.mul_le_mul_left s (Nat.sub_le s 1)
  rw [no_support h]
  omega

#print axioms le_envelope
#print axioms one_sided
#print axioms deadline_correct
#print axioms bounded_no
end Dbl.Force.Clock
