import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arc winners for an ordered site cell. Heights are in a common frame for
a single list; replacing b by -b gives the reflected lower envelope. -/
namespace KDD
noncomputable section

/-- A chord of the upper semicircle is below that semicircle. No divisions. -/
theorem cap_chord {R u v z s t : ℝ}
    (hu : 0 ≤ R - u^2) (hv : 0 ≤ R - v^2) (hz : 0 ≤ R - z^2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : (s+t)*z = s*u + t*v) :
    s * Real.sqrt (R-u^2) + t * Real.sqrt (R-v^2) ≤ (s+t) * Real.sqrt (R-z^2) := by
  set a := Real.sqrt (R-u^2)
  set b := Real.sqrt (R-v^2)
  set c := Real.sqrt (R-z^2)
  have va : a^2 = R-u^2 := Real.sq_sqrt hu
  have vb : b^2 = R-v^2 := Real.sq_sqrt hv
  have vc : c^2 = R-z^2 := Real.sq_sqrt hz
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb))
    (mul_nonneg (add_nonneg hs ht) hc)).mp
  have h : 0 ≤ s*t*((a-b)^2+(u-v)^2) :=
    mul_nonneg (mul_nonneg hs ht) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith only [h, congrArg (· ^ 2) hp,
    congrArg ((s+t)^2 * ·) vc, congrArg ((s+t)*s * ·) va, congrArg ((s+t)*t * ·) vb]

theorem cap_monge {R a b x y : ℝ} (ha : a ≤ b) (hxy : x ≤ y)
    (hxa : 0 ≤ R-(x-a)^2) (hxb : 0 ≤ R-(x-b)^2)
    (hya : 0 ≤ R-(y-a)^2) (hyb : 0 ≤ R-(y-b)^2) :
    Real.sqrt (R-(x-b)^2) + Real.sqrt (R-(y-a)^2) ≤
      Real.sqrt (R-(x-a)^2) + Real.sqrt (R-(y-b)^2) := by
  rcases ha.eq_or_lt with e|lt
  · rw [e]
  have h₁ := cap_chord hxb hya hxa (sub_nonneg.mpr hxy) (sub_nonneg.mpr ha) (by ring)
  have h₂ := cap_chord hxb hya hyb (sub_nonneg.mpr ha) (sub_nonneg.mpr hxy) (by ring)
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr hxy) (sub_pos.mpr lt))
  linarith only [h₁, h₂]

/-- Earliest active maximizer; rank 0 in the empty case.  An inactive rank
does not cover a query, even when its center is close. -/
def Best (s : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) : Prop :=
  (s.Nonempty → i ∈ s ∧ ∀ j ∈ s, f j ≤ f i ∧ (f j = f i → i ≤ j)) ∧
  (¬s.Nonempty → i = 0)

theorem best_exists (s : Finset ℕ) (f : ℕ → ℝ) : ∃ i, Best s f i := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx,hf⟩ := s.exists_max_image f hs
    let t := s.filter fun j => f j = f x
    have ht : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    refine ⟨t.min' ht, fun _ => ?_, fun h => (h hs).elim⟩
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp (t.min'_mem ht)
    refine ⟨hi,fun j hj => ⟨(hf j hj).trans_eq hg.symm, fun e => ?_⟩⟩
    exact t.min'_le j (Finset.mem_filter.mpr ⟨hj,e.trans hg⟩)
  · exact ⟨0,fun h => (hs h).elim, fun _ => rfl⟩

def arc (R : ℝ) (a b : ℕ → ℝ) (x : ℝ) (i : ℕ) :=
  b i + Real.sqrt (R - (x-a i)^2)

/-- The predicate certifying actual coverage tests the active color as
well as the distance. This is an exact equivalence, including tangency. -/
def Hit (s : Finset ℕ) (R : ℝ) (a b : ℕ → ℝ) (x y : ℝ) (i : ℕ) : Prop :=
  i ∈ s ∧ (x-a i)^2 + (y-b i)^2 ≤ R

theorem best_hit {s : Finset ℕ} {R : ℝ} {a b : ℕ → ℝ} {x y : ℝ} {i : ℕ}
    (hw : Best s (arc R a b x) i) (hx : ∀ j ∈ s, 0 ≤ R - (x-a j)^2)
    (hy : ∀ j ∈ s, b j ≤ y) :
    Hit s R a b x y i ↔ ∃ j, Hit s R a b x y j := by
  refine ⟨fun h => ⟨i,h⟩, ?_⟩
  rintro ⟨j,hj,q⟩
  obtain ⟨hi,hm⟩ := hw.1 ⟨j,hj⟩
  have hj' := (Real.le_sqrt (sub_nonneg.mpr (hy j hj)) (hx j hj)).mpr
    (show (y-b j)^2 ≤ R-(x-a j)^2 by linarith)
  have hh := (hm j hj).1
  unfold arc at hh
  have hi' := (Real.le_sqrt (sub_nonneg.mpr (hy i hi)) (hx i hi)).mp
    (by linarith only [hj',hh])
  exact ⟨hi,by linarith only [hi']⟩

theorem best_order {s : Finset ℕ} {R : ℝ} {a b : ℕ → ℝ} {x y : ℝ} {i j : ℕ}
    (ha : MonotoneOn a s) (hxy : x ≤ y)
    (hx : ∀ l ∈ s, 0 ≤ R - (x-a l)^2) (hy : ∀ l ∈ s, 0 ≤ R - (y-a l)^2)
    (hi : Best s (arc R a b x) i) (hj : Best s (arc R a b y) j) : i ≤ j := by
  by_cases h : s.Nonempty
  · obtain ⟨im,ip⟩ := hi.1 h
    obtain ⟨jm,jp⟩ := hj.1 h
    by_contra! lt
    have monge := cap_monge (ha jm im lt.le) hxy (hx j jm) (hx i im) (hy j jm) (hy i im)
    have le₁ := (ip j jm).1
    have le₂ := (jp i im).1
    apply (not_le.mpr lt)
    apply (ip j jm).2
    unfold arc at *
    linarith only [le₁,le₂,monge]
  · rw [hi.2 h, hj.2 h]

/-- Each list admits a nondecreasing rank schedule, simultaneously valid
for all its clients. The order of equal abscissae is immaterial. -/
theorem ordered_winners {Q : Type*} [LinearOrder Q]
    (s : Finset ℕ) (R : ℝ) (a b : ℕ → ℝ) (x y : Q → ℝ)
    (ha : MonotoneOn a s) (hx : Monotone x)
    (hd : ∀ q, ∀ i ∈ s, 0 ≤ R - (x q-a i)^2)
    (hb : ∀ q, ∀ i ∈ s, b i ≤ y q) :
    ∃ w : Q → ℕ, Monotone w ∧ ∀ q, Best s (arc R a b (x q)) (w q) ∧
       (Hit s R a b (x q) (y q) (w q) ↔ ∃ i, Hit s R a b (x q) (y q) i) := by
  choose w hw using fun q => best_exists s (arc R a b (x q))
  refine ⟨w, fun i j hij => best_order ha (hx hij) (hd i) (hd j) (hw i) (hw j), ?_⟩
  exact fun q => ⟨hw q,best_hit (hw q) (hd q) (hb q)⟩

/-- Positive and negative sides may use different site colors and radii
on different lists. The site order itself never changes. -/
theorem side_winners {Q : Type*} [LinearOrder Q]
    (s : Finset ℕ) (r : ℝ) (a b : ℕ → ℝ) (x y : Q → ℝ)
    (ha : MonotoneOn a s) (hx : Monotone x)
    (hd : ∀ q, ∀ i ∈ s, (x q-a i)^2 ≤ r^2)
    (hb : (∀ q, ∀ i ∈ s, b i ≤ y q) ∨ (∀ q, ∀ i ∈ s, y q ≤ b i)) :
    ∃ w : Q → ℕ, Monotone w ∧ ∀ q,
      (s.Nonempty → w q ∈ s) ∧ (¬s.Nonempty → w q = 0) ∧
      (Hit s (r^2) a b (x q) (y q) (w q) ↔ ∃ i, Hit s (r^2) a b (x q) (y q) i) := by
  have hd' := fun q i hi => sub_nonneg.mpr (hd q i hi)
  rcases hb with up|down
  · obtain ⟨w,hw,hw'⟩ := ordered_winners s (r^2) a b x y ha hx hd' up
    exact ⟨w,hw,fun q => ⟨fun h => ((hw' q).1.1 h).1,(hw' q).1.2,(hw' q).2⟩⟩
  · obtain ⟨w,hw,hw'⟩ := ordered_winners s (r^2) a (fun i => -b i) x (fun q => -y q)
      ha hx hd' (fun q i hi => neg_le_neg (down q i hi))
    refine ⟨w,hw,fun q => ⟨fun h => ((hw' q).1.1 h).1,(hw' q).1.2,?_⟩⟩
    have eq : ∀ i, (-y q - -b i)^2 = (y q - b i)^2 := by intro i; ring
    simpa only [Hit,eq] using (hw' q).2

#print axioms cap_chord
#print axioms cap_monge
#print axioms best_exists
#print axioms best_hit
#print axioms best_order
#print axioms ordered_winners
#print axioms side_winners
end
end KDD
