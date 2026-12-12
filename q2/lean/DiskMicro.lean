import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Microgeometry with exact squared distances. Heights are measured
along the outward normal, displacements along the oriented tangent. -/
namespace UniformDisk
noncomputable section

structure Fine where
  h : ℝ
  w : ℝ
  U : ℝ
  hp : 0 < h
  wp : 0 < w
  wu : 100*w ≤ h
  hU : h ≤ U
  Ub : U ≤ 1/1000000
  Uw : U^2 ≤ w

def pitch (N : ℝ) := 1/(1000000*(N+1)^4)

theorem pitch_pos {N : ℝ} (n : 1 ≤ N) : 0 < pitch N := by
  have : 0 < N := by linarith
  unfold pitch
  positivity

def fine {M N : ℝ} (m : 1 ≤ M) (n : M ≤ N) : Fine := by
  let h := pitch N
  let b := 100*(M+1)
  have np : 1 ≤ N := m.trans n
  have hp : 0 < h := pitch_pos np
  have bp : 0 < b := by unfold b; linarith
  have p : 0 < N+1 := by linarith
  have eq : h * (1000000*(N+1)^4) = 1 := by
    unfold h pitch
    field_simp
  have u : 1 ≤ N+1 := by linarith
  have us : 1 ≤ (N+1)^3 := one_le_pow₀ u
  have ba : b ≤ 1000000*(N+1)^2 := by
    unfold b
    nlinarith
  refine ⟨h,h/b,h*(N+1),hp,div_pos hp bp,?_,?_,?_,?_⟩
  · rw [←mul_div_assoc,div_le_iff₀ bp]
    have bh : 100 ≤ b := by unfold b; linarith
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left bh hp.le
  · exact le_mul_of_one_le_right hp.le u
  · have l := mul_le_mul_of_nonneg_left us (show 0 ≤ h*(N+1) by positivity)
    linarith
  · rw [le_div_iff₀ bp,mul_pow, mul_assoc]
    have l := mul_le_mul_of_nonneg_left ba (show 0 ≤ (N+1)^2 by positivity)
    have t := mul_le_mul_of_nonneg_left l (sq_nonneg h)
    have e := congrArg (fun x => h*x) eq
    linarith
namespace Fine
variable (f : Fine)

def delta := f.h*f.w
def z (u e : ℝ) := u^2/4+e

theorem dp : 0 < f.delta := mul_pos f.hp f.wp

theorem hw : f.h^2 ≤ f.w :=
  le_trans (by nlinarith [f.hU,f.hp] : f.h^2 ≤ f.U^2) f.Uw

theorem offsets {M N : ℝ} (m : 1 ≤ M) (n : M ≤ N)
    {a : ℝ} (ha : |a| ≤ M+1) :
    |(fine m n).delta*a| ≤ (fine m n).h^2/100 := by
  rw [abs_mul,abs_of_pos (fine m n).dp]
  have t := mul_le_mul_of_nonneg_left ha (fine m n).dp.le
  refine t.trans ?_
  change pitch N * (pitch N / (100*(M+1))) * (M+1) ≤ (pitch N)^2/100
  have : 0 < M+1 := by linarith
  field_simp
  linarith

def valid (u e : ℝ) := 0 ≤ u ∧ u ≤ f.U ∧ |e| ≤ f.h^2/100

theorem zsmall {u e : ℝ} (h : f.valid u e) :
    -f.w ≤ z u e ∧ z u e ≤ f.w := by
  obtain ⟨lo,hi,t⟩ := h
  obtain ⟨a,b⟩ := abs_le.mp t
  unfold z
  constructor <;> nlinarith [f.Uw,f.wp,f.hw]

theorem movement {u e : ℝ} (h : f.valid u e) :
    |u| ≤ 1/100000 ∧ |z u e| ≤ 1/100000 ∧
      |3*u/2| ≤ 1/100000 ∧ |z u e + u^2/8 + f.h^2/8| ≤ 1/100000 := by
  have a := f.zsmall h
  obtain ⟨lo,hi,_⟩ := h
  have b := f.Ub
  have t := f.wu
  have e := f.hU
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [f.Uw,f.hw]

def privateD (u e v a r : ℝ) :=
  (v-3*u/2)^2 + (1+z v a-z u e-u^2/8-r)^2

theorem private_eq (u e v a r : ℝ) :
    privateD u e v a r = 1 + 3*(v-u)^2/2 - 2*r + 2*(a-e) +
      (z v a-z u e-u^2/8-r)^2 := by
  unfold privateD z
  ring

theorem small_sum {u e : ℝ} (h : f.valid u e) :
    u^2 + f.h^2 ≤ 2*f.w := by
  nlinarith [f.Uw,h.1,h.2.1,f.hw]

theorem own {u e r : ℝ} (h : f.valid u e)
    (lo : f.h^2/16 ≤ r) (hi : r ≤ f.h^2/8) :
    privateD u e u e r < 1 := by
  rw [private_eq]
  have a : 0 ≤ u^2/8+r := by nlinarith
  have b : u^2/8+r ≤ f.h/8 := by linarith [f.small_sum h,f.wu,f.wp]
  have t := mul_nonneg (sub_nonneg.mpr b)
    (add_nonneg (show 0 ≤ f.h/8 by linarith [f.hp]) a)
  nlinarith [sq_pos_of_pos f.hp]

theorem other {u e v a r : ℝ} (h : f.valid u e) (g : f.valid v a)
    (sep : f.h ≤ |v-u|) (hi : r ≤ f.h^2/8) : 1 < privateD u e v a r := by
  rw [private_eq]
  have t : f.h^2 ≤ (v-u)^2 := by
    rw [←sq_abs (v-u)]
    nlinarith [f.hp]
  have l := (abs_le.mp g.2.2).1
  have b := (abs_le.mp h.2.2).2
  nlinarith [sq_pos_of_pos f.hp,sq_nonneg (z v a-z u e-u^2/8-r)]

def lockD (u e v a : ℝ) :=
  (v-2*u)^2 + (2+z v a-z u e-u^2/4-f.h^2/8)^2

theorem lock_eq (u e v a : ℝ) :
    f.lockD u e v a = 4 + 2*(v-u)^2 - f.h^2/2 + 4*(a-e) +
      (z v a-z u e-u^2/4-f.h^2/8)^2 := by
  unfold lockD z
  ring

theorem locked {u e : ℝ} (h : f.valid u e) :
    f.lockD u e u e < 4 ∧ 1 < f.lockD u e u e := by
  rw [f.lock_eq]
  have a : 0 ≤ u^2/4+f.h^2/8 := by positivity
  have b : u^2/4+f.h^2/8 ≤ f.h/4 := by nlinarith [f.small_sum h,f.wu,f.wp]
  have t := mul_nonneg (sub_nonneg.mpr b)
    (add_nonneg (show 0 ≤ f.h/4 by linarith [f.hp]) a)
  constructor <;> nlinarith [sq_pos_of_pos f.hp,f.hw,f.wu,f.Ub,f.hU]

theorem unlocked {u e v a : ℝ} (h : f.valid u e) (g : f.valid v a)
    (sep : f.h ≤ |v-u|) : 4 < f.lockD u e v a := by
  rw [f.lock_eq]
  have t : f.h^2 ≤ (v-u)^2 := by
    rw [←sq_abs (v-u)]
    nlinarith [f.hp]
  have l := (abs_le.mp g.2.2).1
  have b := (abs_le.mp h.2.2).2
  nlinarith [sq_pos_of_pos f.hp,sq_nonneg (z v a-z u e-u^2/4-f.h^2/8)]

/-- In a corner's transverse direction the *other* block is outside
the large disk of any lock client. Its label's normal shift wins even
if the tested client moves by twice its own tangential displacement. -/
theorem away {u e v a shift : ℝ} (h : f.valid u e) (g : f.valid v a)
    (c : shift ≤ 2*u) : 2 < 2 + 3*f.U + z v a - shift := by
  linarith [h.2.1,(f.zsmall g).1,f.wp,f.wu,f.hU]

theorem arc_movements {u e r : ℝ} (h : f.valid u e)
    (lo : 0 ≤ r) (hi : r ≤ f.h^2/8) :
    2*f.U < 3*f.U + z u e ∧
    2*f.U < 3*f.U + z u e + u^2/4 + f.h^2/8 ∧
    |3*f.U + z u e| ≤ 1/100000 ∧
    |3*f.U + z u e + u^2/4 + f.h^2/8| ≤ 1/100000 ∧
    |3*f.U + z u e + u^2/8 + r| ≤ 1/100000 ∧
    |2*u| ≤ 1/100000 := by
  have a := f.zsmall h
  obtain ⟨p,q,_⟩ := h
  have b := f.Ub
  have t := f.wu
  have d := f.hU
  simp only [abs_le]
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith [f.Uw,f.hw,f.wp]

def linkD (u e t : ℝ) := u^2+(2+t-z u e)^2
theorem link_eq (u e t : ℝ) :
    linkD u e t = 4 + 4*(t-e) + (t-z u e)^2 := by
  unfold linkD z
  ring

theorem link {u e t : ℝ} (h : f.valid u e) (g : |t| ≤ f.h^2/100)
    (sep : f.delta/2 ≤ |t-e|) :
    linkD u e t ≤ 4 ↔ t < e := by
  have a := f.zsmall h
  obtain ⟨l,r⟩ := abs_le.mp g
  have u₁ : -2*f.w ≤ t-z u e := by linarith [f.hw,f.wp]
  have u₂ : t-z u e ≤ 2*f.w := by linarith [f.hw,f.wp]
  have b : (t-z u e)^2 ≤ f.delta := by
    unfold delta
    nlinarith [mul_nonneg (sub_nonneg.mpr u₁) (sub_nonneg.mpr u₂),
      mul_le_mul_of_nonneg_right f.wu f.wp.le]
  rw [link_eq]
  rcases le_abs.mp sep with s|s
  · constructor <;> intro _ <;> nlinarith [f.dp,sq_nonneg (t-z u e)]
  · constructor <;> intro _ <;> linarith [f.dp]

def orderD (long cross : ℝ) := (2+long)^2+cross^2

theorem cycle {u e j : ℝ} (h : f.valid u e)
    (pos : 0 ≤ j) (top : j ≤ f.U) (sep : f.h/2 ≤ |u-j|)
    {long cross : ℝ} (d : long = u-j ∨ long = j-u)
    (c : |cross| ≤ |z u e| + j + 3*f.U) :
    orderD long cross ≤ 4 ↔ long < 0 := by
  have a : |z u e| ≤ f.w := abs_le.mpr (f.zsmall h)
  have b := c.trans (add_le_add_left (add_le_add a top) _)
  have t : |cross| ≤ 5*f.U := by linarith [f.wu,f.hU,f.wp]
  have sq : cross^2 ≤ f.h := by
    rw [←sq_abs cross]
    nlinarith [abs_nonneg cross,f.Uw,f.wu,f.wp]
  have rg : -1 ≤ long := by
    rcases d with rfl|rfl <;> linarith [f.Ub,h.1,h.2.1]
  have ab : f.h/2 ≤ |long| := by
    rcases d with rfl|rfl
    · exact sep
    · rw [abs_sub_comm];exact sep
  unfold orderD
  rcases le_abs.mp ab with s|s
  · constructor <;> intro _ <;> nlinarith [f.hp,sq_nonneg cross]
  · constructor <;> intro _ <;> nlinarith [f.hp,mul_nonpos_of_nonpos_of_nonneg
      (show long ≤ 0 by linarith [f.hp]) (show 0 ≤ long+1 by linarith)]

#print axioms fine
#print axioms offsets
#print axioms movement
#print axioms own
#print axioms other
#print axioms locked
#print axioms unlocked
#print axioms away
#print axioms arc_movements
#print axioms link
#print axioms cycle
end Fine
end
end UniformDisk
