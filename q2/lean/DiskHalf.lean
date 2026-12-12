import DiskMicro
/-! Turning real half-threshold gaps into the exact natural-number
inequalities that appear in the active-assignment clauses. -/
namespace UniformDisk.Fine
variable (f : Fine)
noncomputable section

def half (i : ℕ) : ℝ := (i:ℝ)+1/2
theorem left_half {i j : ℕ} : (i:ℝ) < half j ↔ i ≤ j := by
  unfold half
  by_cases h : i ≤ j
  · have h' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
    exact iff_of_true (by linarith) h
  · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
    exact iff_of_false (by linarith) h

theorem right_half {i j : ℕ} : half j < (i:ℝ) ↔ j < i := by
  unfold half
  by_cases h : j < i
  · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
    exact iff_of_true (by linarith) h
  · have h' : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show i ≤ j by omega)
    exact iff_of_false (by linarith) h

theorem gap {p : ℝ} (pos : 0 < p) (q j : ℕ) :
    p/2 ≤ |p*q - p*half j| := by
  rcases lt_or_ge j q with lt|ge
  · have a : (j:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast (show j+1 ≤ q by omega)
    apply le_trans _ (le_abs_self _)
    unfold half
    linarith [mul_le_mul_of_nonneg_left a pos.le]
  · have a : (q:ℝ) ≤ (j:ℝ) := by exact_mod_cast ge
    apply le_trans _ (neg_le_abs _)
    unfold half
    linarith [mul_le_mul_of_nonneg_left a pos.le]

theorem gap_pair {p : ℝ} (pos : 0 < p) {q j : ℕ} (ne : q ≠ j) :
    p ≤ |p*q-p*j| := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have a : (q:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show q+1 ≤ j by omega)
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left a pos.le]) (neg_le_abs _)
  · have a : (j:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast (show j+1 ≤ q by omega)
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left a pos.le]) (le_abs_self _)

theorem cyclic {q j : ℕ} {e cross : ℝ}
    (h : f.valid (f.h*q) e) (top : f.h*half j ≤ f.U)
    (c : |cross| ≤ |z (f.h*q) e| + f.h*half j + 3*f.U) :
    (orderD (f.h*q-f.h*half j) cross ≤ 4 ↔ q ≤ j) ∧
    (orderD (f.h*half j-f.h*q) cross ≤ 4 ↔ j < q) := by
  have pos : 0 ≤ f.h*half j := by
    have a := f.hp
    unfold half
    positivity
  have sep := gap f.hp q j
  constructor
  · rw [f.cycle h pos top sep (Or.inl rfl) c,sub_neg,mul_lt_mul_iff_right₀ f.hp,left_half]
  · rw [f.cycle h pos top sep (Or.inr rfl) c,sub_neg,mul_lt_mul_iff_right₀ f.hp,right_half]

theorem exterior {q j : ℕ} {u : ℝ}
    (h : f.valid u (f.delta*q)) (g : |f.delta*half j| ≤ f.h^2/100) :
    (linkD u (-(f.delta*q)) (-(f.delta*half j)) ≤ 4 ↔ q ≤ j) ∧
    (linkD u (f.delta*q) (f.delta*half j) ≤ 4 ↔ j < q) := by
  have v : f.valid u (-(f.delta*q)) := ⟨h.1,h.2.1,by rw [abs_neg];exact h.2.2⟩
  have s : f.delta/2 ≤ |-(f.delta*half j) - -(f.delta*q)| := by
    rw [neg_sub_neg]
    exact gap f.dp q j
  have t : f.delta/2 ≤ |f.delta*half j - f.delta*q| := by
    rw [abs_sub_comm]
    exact gap f.dp q j
  have l : |-(f.delta*half j)| ≤ f.h^2/100 := by rw [abs_neg]; exact g
  constructor
  · rw [f.link v l s,neg_lt_neg_iff,
      mul_lt_mul_iff_right₀ f.dp,left_half]
  · rw [f.link h g t,mul_lt_mul_iff_right₀ f.dp,right_half]

#print axioms gap_pair
#print axioms cyclic
#print axioms exterior
end
end UniformDisk.Fine
