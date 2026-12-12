import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strictly contracting signed disk envelopes on a clamped projection.
We do not require a floating-point approximation of their crossing. -/
namespace KDD.Cross
noncomputable section

def Shrinks (f : ℝ → ℝ) : Prop := ∀ x y, x ≠ y → |f x - f y| < |x-y|

def clip (a b x : ℝ) := max a (min x b)

theorem clip_range {a b : ℝ} (ab : a ≤ b) (x : ℝ) :
    a ≤ clip a b x ∧ clip a b x ≤ b := ⟨le_max_left _ _,max_le ab (min_le_right _ _)⟩

theorem clip_eq {a b x : ℝ} (h : a ≤ x) (g : x ≤ b) : clip a b x = x := by
  rw [clip,min_eq_left g,max_eq_right h]

theorem clip_order {a b x y : ℝ} (xy : x ≤ y) :
    0 ≤ clip a b y - clip a b x ∧ clip a b y - clip a b x ≤ y-x := by
  unfold clip
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min xy le_rfl))
  · have h : min y b - min x b ≤ y-x := by
      rcases le_total x b with u|u
      · rw [min_eq_left u]
        linarith [min_le_left y b]
      · rw [min_eq_right u]
        linarith [min_le_right y b]
    rcases le_total a (min y b) with l|l
    · rw [max_eq_right l]
      linarith [le_max_right a (min x b)]
    · rw [max_eq_left l]
      linarith [le_max_left a (min x b)]

theorem clip_short (a b x y : ℝ) :
    |clip a b x - clip a b y| ≤ |x-y| := by
  rcases le_total y x with h|h
  · obtain ⟨lo,hi⟩ := clip_order (a:=a) (b:=b) h
    rw [abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hi
  · rw [abs_sub_comm,abs_sub_comm x y]
    obtain ⟨lo,hi⟩ := clip_order (a:=a) (b:=b) h
    rw [abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hi

/-- Exact chord bound on the interior of the diagonal cone. -/
theorem cap_chord {R x y : ℝ} (hx : 2*x^2 < R) (hy : 2*y^2 < R)
    (xy : x ≠ y) :
    |Real.sqrt (R-x^2) - Real.sqrt (R-y^2)| < |x-y| := by
  let A := Real.sqrt (R-x^2)
  let B := Real.sqrt (R-y^2)
  have ap : 0 ≤ A := Real.sqrt_nonneg _
  have bp : 0 ≤ B := Real.sqrt_nonneg _
  have ax : A^2 = R-x^2 := Real.sq_sqrt (by nlinarith)
  have by' : B^2 = R-y^2 := Real.sq_sqrt (by nlinarith)
  have xy' : |x| < A := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  have yx' : |y| < B := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  have d : |x+y| < A+B := (abs_add_le _ _).trans_lt (add_lt_add xy' yx')
  have z : (A-B)*(A+B)=(y-x)*(x+y) := by nlinarith
  have v : |A-B| * (A+B)=|x-y| * |x+y| := by
    have u := congrArg abs z
    rwa [abs_mul,abs_mul,abs_of_nonneg (add_nonneg ap bp),abs_sub_comm y x] at u
  have k := mul_lt_mul_of_pos_left d (abs_pos.mpr (sub_ne_zero.mpr xy))
  rw [←v] at k
  exact lt_of_mul_lt_mul_right k (add_nonneg ap bp)

def arc (lo hi R a b : ℝ) (up : Bool) (x : ℝ) : ℝ :=
  let d := Real.sqrt (R-(clip lo hi x-a)^2)
  if up then b+d else b-d

theorem arc_strict {lo hi R a b : ℝ} (up : Bool) (lh : lo ≤ hi)
    (cone : ∀ x, lo ≤ x → x ≤ hi → 2*(x-a)^2 < R) :
    Shrinks (arc lo hi R a b up) := by
  intro x y xy
  by_cases same : clip lo hi x = clip lo hi y
  · simp only [arc,same,sub_self,abs_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr xy)
  obtain ⟨p,q⟩ := clip_range lh x
  obtain ⟨s,t⟩ := clip_range lh y
  have h := cap_chord (cone _ p q) (cone _ s t) (by simpa using same)
  rw [sub_sub_sub_cancel_right] at h
  have d := h.trans_le (clip_short lo hi x y)
  cases up
  · simp only [arc,Bool.false_eq_true,if_false,sub_sub_sub_cancel_left]
    rwa [abs_sub_comm]
  · simp only [arc,if_true,add_sub_add_left_eq_sub]
    exact d

theorem neg_strict {f : ℝ → ℝ} (h : Shrinks f) : Shrinks (fun x => -f x) := by
  intro x y ne
  rw [neg_sub_neg,abs_sub_comm]
  exact h _ _ ne

/-- Finite maxima: only attainment and pointwise domination are needed. -/
theorem upper {ι : Type*} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ i, Shrinks (F i)) (win : ∀ x, ∃ i, f x = F i x)
    (maximal : ∀ i x, F i x ≤ f x) : Shrinks f := by
  intro x y ne
  obtain ⟨i,hi⟩ := win x
  obtain ⟨j,hj⟩ := win y
  have a := abs_lt.mp (h i x y ne)
  have b := abs_lt.mp (h j x y ne)
  exact abs_lt.mpr ⟨by linarith [maximal j x],by linarith [maximal i y]⟩

theorem lower {ι : Type*} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ i, Shrinks (F i)) (win : ∀ x, ∃ i, f x = F i x)
    (minimal : ∀ i x, f x ≤ F i x) : Shrinks f := by
  have e : Shrinks (fun x => - f x) := by
    refine upper (F:= fun i x => -F i x) (fun i => neg_strict (h i)) ?_ ?_
    · intro x
      obtain ⟨i,hi⟩ := win x
      exact ⟨i,congrArg Neg.neg hi⟩
    · exact fun i x => neg_le_neg (minimal i x)
  simpa using neg_strict e

theorem weak {f : ℝ → ℝ} (h : Shrinks f) (x y : ℝ) : |f x-f y| ≤ |x-y| := by
  by_cases p : x=y
  · subst y; simp
  · exact (h x y p).le

theorem clamped_range {f : ℝ → ℝ} {lo hi : ℝ} (lh : lo ≤ hi)
    (h : Shrinks f) (cx : ∀ x, f (clip lo hi x) = f x) :
    ∃ a b, ∀ x, a ≤ f x ∧ f x ≤ b := by
  refine ⟨f lo-(hi-lo),f lo+(hi-lo),fun x => ?_⟩
  obtain ⟨p,q⟩ := clip_range lh x
  have b := weak h (clip lo hi x) lo
  rw [cx x,abs_of_nonneg (sub_nonneg.mpr p)] at b
  have w := abs_le.mp b
  constructor <;> linarith

theorem compose {f g : ℝ → ℝ} (hf : Shrinks f) (hg : Shrinks g) :
    Shrinks (fun x => g (f x)) := by
  exact fun x y ne => (weak hg _ _).trans_lt (hf x y ne)

/-- Supremum argument, avoiding numeric search and any uniform modulus. -/
theorem fixed {f : ℝ → ℝ} (hf : Shrinks f)
    (range : ∃ a b, ∀ x, a ≤ f x ∧ f x ≤ b) : ∃! x, f x = x := by
  obtain ⟨a,b,h⟩ := range
  let S : Set ℝ := {x | x ≤ f x}
  have ne : S.Nonempty := ⟨a,(h a).1⟩
  have bd : BddAbove S := ⟨b,fun x hx => le_trans hx (h x).2⟩
  let z := sSup S
  have le (x : ℝ) (hx : x ≤ f x) : x ≤ z := le_csSup bd hx
  have eq : f z = z := by
    apply le_antisymm
    · by_contra! bad
      let w := (f z+z)/2
      have u : z < w := by unfold w; linarith
      have t := weak hf w z
      rw [abs_of_pos (sub_pos.mpr u)] at t
      have v := abs_le.mp t
      have a : w ≤ f w := by unfold w at *; linarith
      exact u.not_ge (le w a)
    · have ub : z ≤ (z+f z)/2 := by
        refine csSup_le ne ?_
        intro x hx
        change x ≤ f x at hx
        have t := weak hf z x
        rw [abs_of_nonneg (sub_nonneg.mpr (le x hx))] at t
        have v := abs_le.mp t
        linarith
      linarith
  refine ⟨z,eq,?_⟩
  intro x hx
  by_contra ne
  have w := hf x z ne
  rw [hx,eq] at w
  exact (lt_irrefl _) w

theorem crossing {f g : ℝ → ℝ} (hf : Shrinks f) (hg : Shrinks g)
    (bounded : ∃ a b, ∀ y, a ≤ g y ∧ g y ≤ b) :
    ∃ x y, y=f x ∧ x=g y := by
  obtain ⟨a,b,h⟩ := bounded
  obtain ⟨x,e,_⟩ := fixed (compose hf hg) ⟨a,b,fun t => h (f t)⟩
  exact ⟨x,f x,rfl,e.symm⟩

#print axioms clip_short
#print axioms cap_chord
#print axioms arc_strict
#print axioms upper
#print axioms lower
#print axioms clamped_range
#print axioms fixed
#print axioms crossing
end
end KDD.Cross
