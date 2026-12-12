import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Local guard geometry. All coordinates are measured from the witness site.
The two normals are unit vectors. Determinants resolve the sign of their
tangential component independently of the eventual coordinate frame. -/
namespace KDD.Guard
noncomputable section

structure Dir where
  x : ℝ
  y : ℝ
  one : x^2 + y^2 = 1

def dot (a b : Dir) : ℝ := a.x*b.x+a.y*b.y
def det (a b : Dir) : ℝ := a.x*b.y-a.y*b.x
def sq (r : ℝ) (a : Dir) (d : ℝ) (b : Dir) :=
  (r*a.x-d*b.x)^2 + (r*a.y-d*b.y)^2

theorem sq_expand (r : ℝ) (a : Dir) (d : ℝ) (b : Dir) :
    sq r a d b = r^2 + d^2 - 2*r*d*dot a b := by
  unfold sq dot
  linear_combination r^2 * a.one + d^2 * b.one

theorem unitSplit (a b : Dir) : (dot a b)^2 + (det a b)^2 = 1 := by
  unfold dot det
  linear_combination (b.x^2+b.y^2) * a.one + b.one

theorem absDot (a b : Dir) : |dot a b| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> nlinarith [unitSplit a b, sq_nonneg (det a b)]

theorem absDet (a b : Dir) : |det a b| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> nlinarith [unitSplit a b, sq_nonneg (dot a b)]

theorem chord {a b : Dir} {h : ℝ} (hp : 0 ≤ h) (near : sq 1 a 1 b ≤ h^2)
    (e : Dir) : |dot a e-dot b e| ≤ h := by
  have q : (dot a e-dot b e)^2 + (det a e-det b e)^2 = sq 1 a 1 b := by
    unfold dot det sq
    linear_combination ((a.x-b.x)^2+(a.y-b.y)^2)*e.one
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (det a e-det b e)]

theorem nearest {a e : Dir} {r d h : ℝ} (dh : d ≤ h) (dp : 0 < d)
    (rad : 1/2 ≤ r) (best : r^2 ≤ sq r a d e) : dot a e ≤ h := by
  rw [sq_expand] at best
  have hd : 0 ≤ h := dp.le.trans dh
  have he : 2*r*dot a e ≤ d := by
    by_contra! bad
    nlinarith only [best,mul_lt_mul_of_pos_left bad dp]
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_right rad (hd.trans bad.le)]

/-- Two optimum sites with rewards assigned in the same narrow directed
bin must be separated almost tangentially. Both comparisons are relative
to the displacement from the first site to the second. -/
theorem tangent {a b e u : Dir} {r s d h : ℝ} (dh : d ≤ h) (dp : 0 < d)
    (rad : 1/2 ≤ r) (rad' : 1/2 ≤ s)
    (near : sq 1 a 1 u ≤ h^2) (near' : sq 1 b 1 u ≤ h^2)
    (best : r^2 ≤ sq r a d e) (best' : s^2 ≤ sq s b (-d) e) :
    |dot u e| ≤ 2*h := by
  have hh := dp.le.trans dh
  have left := nearest dh dp rad best
  have left' : -dot b e ≤ h := by
    let f : Dir := ⟨-e.x,-e.y,by simp [e.one]⟩
    have t : sq s b d f = sq s b (-d) e := by
      simp [sq,f]
    have w := nearest dh dp rad' (t.symm ▸ best' : s^2 ≤ sq s b d f)
    change b.x*(-e.x) + b.y*(-e.y) ≤ h at w
    unfold dot
    linarith
  have h₁ := abs_le.mp (chord hh near e)
  have h₂ := abs_le.mp (chord hh near' e)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The same two sites cannot both have the same pair of transverse bins. -/
theorem exceptional {u v e : Dir} {h : ℝ}
    (ut : |dot u e| ≤ 2*h) (vt : |dot v e| ≤ 2*h) :
    |det u v| ≤ 4*h := by
  have id : det u v = det u e * dot v e - dot u e * det v e := by
    unfold dot det
    linear_combination -(u.x*v.y-u.y*v.x)*e.one
  rw [id]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have a := mul_le_mul_of_nonneg_right (absDet u e) (abs_nonneg (dot v e))
  have b := mul_le_mul_of_nonneg_left (absDet v e) (abs_nonneg (dot u e))
  linarith

theorem radial {a e : Dir} {r d h : ℝ} (dh : d ≤ h) (dp : 0 < d)
    (nonneg : 0 ≤ r) (miss : 4 < sq r a d e) :
    2-h < r := by
  rw [sq_expand] at miss
  have w := (abs_le.mp (absDot a e)).1
  have b : 0 ≤ 2*r*d := by positivity
  have t : 4 < (r+d)^2 := by
    nlinarith only [miss,mul_le_mul_of_nonneg_left w b]
  by_contra! bad
  nlinarith

theorem guard_side {a e u : Dir} {r d h : ℝ}
    (small : h ≤ 1/8) (dh : d ≤ h) (dp : 0 < d)
    (nonneg : 0 ≤ r) (hit : r ≤ 2) (miss : 4 < sq r a d e)
    (align : |dot u e| ≤ 2*h) :
    det u a * det u e ≤ 3*h := by
  have d1 := radial dh dp nonneg miss
  have w := nearest dh dp (show 1/2 ≤ r by linarith)
    (show r^2 ≤ sq r a d e by nlinarith)
  have id : dot a e = dot u a * dot u e + det u a * det u e := by
    unfold dot det
    linear_combination -(a.x*e.x+a.y*e.y)*u.one
  have g : |dot u a * dot u e| ≤ 2*h := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (absDot u a) (abs_nonneg (dot u e))).trans
      (by simpa using align)
  linarith [(abs_le.mp g).1]

theorem transverse {u e : Dir} {h : ℝ}
    (small : h ≤ 1/8) (align : |dot u e| ≤ 2*h) :
    3/4 ≤ |det u e| := by
  have g := abs_le.mp align
  by_contra! bad
  have c := abs_lt.mp bad
  nlinarith [unitSplit u e]

/-- A test seen from an interior red site but missed by both blue
extremes has essentially the same unoriented normal as that site. -/
theorem guarded {u a left right : Dir} {r c d h : ℝ} (small : h ≤ 1/8)
    (ch : c ≤ h) (cp : 0 < c) (dh : d ≤ h) (dp : 0 < d)
    (nonneg : 0 ≤ r) (hit : r ≤ 2)
    (ltan : |dot u left| ≤ 2*h) (rtan : |dot u right| ≤ 2*h)
    (neg : det u left < 0) (pos : 0 < det u right)
    (lmiss : 4 < sq r a c left) (rmiss : 4 < sq r a d right) :
    2-h < r ∧ |det u a| ≤ 4*h := by
  refine ⟨radial dh dp nonneg rmiss,abs_le.mpr ⟨?_,?_⟩⟩
  · have lo := transverse small ltan
    rw [abs_of_neg neg] at lo
    have b := guard_side small ch cp nonneg hit lmiss ltan
    by_contra! bad
    nlinarith
  · have hi := transverse small rtan
    rw [abs_of_pos pos] at hi
    have b := guard_side small dh dp nonneg hit rmiss rtan
    by_contra! bad
    nlinarith

#print axioms sq_expand
#print axioms unitSplit
#print axioms chord
#print axioms nearest
#print axioms tangent
#print axioms exceptional
#print axioms radial
#print axioms guard_side
#print axioms transverse
#print axioms guarded
end
end KDD.Guard
