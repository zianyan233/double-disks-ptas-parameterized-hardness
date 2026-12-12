import Guards
import Ranks
import PathBridge
import Combiner

/-! Combination checks for the final approximation bound and its
separate integer-gap consequence. Geometry, the DP and Turing-model
costs of realizing the premises are treated separately in the paper. -/
namespace KDD
open Finset

theorem approximation {I : Type*} {q n gain : ℕ} (hq : 5 ≤ q) (tiles : Finset I)
    (W A : I → ℕ) (outer : (q-1)*n ≤ q*∑ t ∈ tiles, W t)
    (inner : ∀ t ∈ tiles, (q-3)*W t ≤ q*A t)
    (realized : ∑ t ∈ tiles, A t ≤ gain)
    {ε : ℝ} (he : 0 < ε) :
    (4 / ε ≤ (q:ℝ) → (1-ε)*n ≤ (gain:ℝ)) ∧
    (4 * (1+ε) / ε ≤ (q:ℝ) → (n:ℝ) ≤ (1+ε)*gain) :=
  Shift.factors hq (Shift.aggregate hq tiles W A outer inner realized) he

theorem integer_gap {n opt gain : ℕ} (budget : opt ≤ n)
    (legal : gain ≤ opt)
    (factor : (opt:ℝ) ≤ (1+1/(2*(n:ℝ)+2))*gain) :
    gain = opt := by
  have l : (gain:ℝ) ≤ (n:ℝ) := by exact_mod_cast legal.trans budget
  have d : (gain:ℝ)/(2*n+2) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul] at factor
  have a : (opt:ℝ) < (gain:ℝ)+1 := by linarith
  have b : opt < gain+1 := by exact_mod_cast a
  omega

#print axioms approximation
#print axioms integer_gap
end KDD
