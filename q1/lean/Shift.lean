import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact shift accounting on finite weighted point sets.  All estimates
are in natural numbers after clearing denominators. -/
namespace KDD.Shift
open Finset
noncomputable section
open scoped Classical

def residue (i J : ℕ) (z : ℤ) : ℤ := (i : ℤ) + z * (J : ℤ)

theorem residue_index {i J : ℕ} {z : ℤ} (h : i < J) :
    residue i J z % (J : ℤ) = ↑i := by
  rw [residue, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- At most k shift indices have a lattice translate in a half-open
window spanning k steps. Coordinates and lattice offsets can be negative. -/
theorem window {J k : ℕ} {step : ℝ} (hp : 0 < step) (a : ℝ) (bad : ℕ → Prop)
    (contains : ∀ i, i < J → bad i → ∃ z : ℤ,
      a < (residue i J z : ℝ) * step ∧
      (residue i J z : ℝ) * step ≤ a + k*step) :
    ((range J).filter bad).card ≤ k := by
  choose! z hz using contains
  let f := fun i => residue i J (z i)
  let T := Ioc ⌊a/step⌋ (⌊a/step⌋ + (k:ℤ))
  have card : T.card = k := by
    simp [T,Int.card_Ioc]
  rw [← card]
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := hz i (mem_range.mp hi) hb
    apply mem_Ioc.mpr
    constructor
    · exact Int.floor_lt.mpr ((div_lt_iff₀ hp).mpr hl)
    · rw [← Int.floor_add_natCast,Int.le_floor]
      apply le_of_mul_le_mul_right _ hp
      rw [add_mul,div_mul_cancel₀ _ hp.ne']
      exact hu
  · intro i hi j hj he
    have eq := congrArg (fun x => x % (J:ℤ)) he
    change residue i J (z i) % (J:ℤ) = residue j J (z j) % (J:ℤ) at eq
    rw [residue_index (mem_range.mp (mem_filter.mp hi).1),
      residue_index (mem_range.mp (mem_filter.mp hj).1)] at eq
    exact Int.ofNat_inj.mp eq

/-- The deleted interval is [shift + zL - 5, shift + zL), written
using the next tile boundary. -/
def strip (L : ℕ) (x : ℝ) (i : ℕ) : Prop :=
  ∃ z : ℤ, (residue i L z : ℝ) - 5 ≤ x ∧ x < (residue i L z : ℝ)

theorem strip_card (L : ℕ) (x : ℝ) :
    ((range L).filter (strip L x)).card ≤ 5 := by
  apply window (step := 1) (by norm_num) x
  rintro i _ ⟨z,hz,hz'⟩
  exact ⟨z,by simpa using hz',by norm_num; linarith⟩

def boundary (J : ℕ) (step gap x : ℝ) (i : ℕ) : Prop :=
  ∃ z : ℤ, |x - (residue i J z : ℝ)*step| ≤ gap

theorem boundary_card {J k : ℕ} {step gap : ℝ} (hp : 0 < step)
    (h : 2 * gap < k * step) (x : ℝ) :
    ((range J).filter (boundary J step gap x)).card ≤ k := by
  apply window hp (x + gap - k * step)
  rintro i _ ⟨z,hz⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  exact ⟨z,by linarith,by linarith⟩

def gridCount (q : ℕ) := 100 * q
def intervals (q : ℕ) := 100000 * q
def small (q : ℕ) : ℝ := 1 / (10000 * (q:ℝ) * intervals q)
def angularStep (q : ℕ) : ℝ := (Real.pi / intervals q) / gridCount q
def latticeStep (q : ℕ) : ℝ := (1/16 : ℝ) / gridCount q

def angular (q : ℕ) := boundary (gridCount q) (angularStep q) (100*small q)
def lattice (q : ℕ) := boundary (gridCount q) (latticeStep q) (10/intervals q)

theorem angular_card {q : ℕ} (hq : 0 < q) (x : ℝ) :
    ((range (gridCount q)).filter (angular q x)).card ≤ 2 := by
  have hp := Real.pi_pos
  apply boundary_card
  · unfold angularStep intervals gridCount
    positivity
  · unfold angularStep small intervals gridCount
    push_cast
    field_simp
    linarith only [Real.two_le_pi]

theorem lattice_card {q : ℕ} (hq : 0 < q) (x : ℝ) :
    ((range (gridCount q)).filter (lattice q x)).card ≤ 1 := by
  apply boundary_card
  · unfold latticeStep gridCount
    positivity
  · unfold latticeStep intervals gridCount
    push_cast
    field_simp
    norm_num

variable {I : Type*}

def loss (S : Finset I) (w : I → ℕ) (bad : I → Prop) : ℕ :=
  ∑ x ∈ S, if bad x then w x else 0

/-- The same shift works for all weights, regardless of ties. -/
theorem average (S : Finset I) (w : I → ℕ) (bad : I → ℕ → Prop)
    {J k : ℕ} (hJ : 0 < J)
    (h : ∀ x ∈ S, ((range J).filter (bad x)).card ≤ k) :
    ∃ i < J, J * loss S w (fun x => bad x i) ≤ k * ∑ x ∈ S, w x := by
  let f := fun i => loss S w (fun x => bad x i)
  obtain ⟨i,hi,best⟩ := (range J).exists_min_image f (nonempty_range_iff.mpr hJ.ne')
  refine ⟨i,mem_range.mp hi,?_⟩
  calc
    J * loss S w (fun x => bad x i)
        = ∑ _j ∈ range J, f i := by simp [f]
    _ ≤ ∑ j ∈ range J, f j := sum_le_sum best
    _ = ∑ x ∈ S, ((range J).filter (bad x)).card * w x := by
      unfold f loss
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ k * ∑ x ∈ S, w x := by
      rw [mul_sum]
      exact sum_le_sum fun x hx => Nat.mul_le_mul_right (w x) (h x hx)

theorem union_loss (S : Finset I) (w : I → ℕ) (p r : I → Prop) :
    loss S w (fun x => p x ∨ r x) ≤ loss S w p + loss S w r := by
  unfold loss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hp : p x <;> by_cases hr : r x <;> simp [hp,hr]

theorem two_axes (S : Finset I) (w : I → ℕ) (bad : ℝ → ℕ → Prop)
    (x y : I → ℝ) {J k q : ℕ} (hJ : 0 < J)
    (h : ∀ a, ((range J).filter (bad a)).card ≤ k)
    (hq : q * (k+k) ≤ J) :
    ∃ i < J, ∃ j < J,
      q * loss S w (fun t => bad (x t) i ∨ bad (y t) j) ≤ ∑ t ∈ S, w t := by
  obtain ⟨i,hi,hx⟩ := average S w (fun t => bad (x t)) hJ (fun t _ => h (x t))
  obtain ⟨j,hj,hy⟩ := average S w (fun t => bad (y t)) hJ (fun t _ => h (y t))
  refine ⟨i,hi,j,hj,Nat.le_of_mul_le_mul_left ?_ hJ⟩
  rw [mul_left_comm]
  apply le_trans (Nat.mul_le_mul_left q (Nat.mul_le_mul_left J
    (union_loss S w (fun t => bad (x t) i) (fun t => bad (y t) j))))
  rw [Nat.mul_add J]
  apply le_trans (Nat.mul_le_mul_left q (Nat.add_le_add hx hy))
  rw [← Nat.add_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hq

/-- Equivalence to deletion of the last five units in a half-open tile. -/
theorem strip_iff (L : ℕ) (x : ℝ) (i : ℕ) :
    strip L x i ↔ ∃ z : ℤ, (L:ℝ) - 5 ≤ x - (i + (z:ℝ)*L) ∧
      x - (i + (z:ℝ)*L) < (L:ℝ) := by
  unfold strip residue
  push_cast
  constructor
  · rintro ⟨z,a,b⟩
    refine ⟨z-1,?_⟩
    push_cast
    constructor <;> linarith
  · rintro ⟨z,a,b⟩
    refine ⟨z+1,?_⟩
    push_cast
    constructor <;> linarith

/-- Equivalence to shift i times the mesh divided by J, with arbitrary
integer translates of the mesh. -/
theorem boundary_iff {J : ℕ} (hJ : 0 < J) (mesh gap x : ℝ) (i : ℕ) :
    boundary J (mesh/J) gap x i ↔
      ∃ z : ℤ, |x - ((i:ℝ)*mesh/J + (z:ℝ)*mesh)| ≤ gap := by
  have eq : ∀ z : ℤ, (residue i J z : ℝ) * (mesh/J) = (i:ℝ)*mesh/J + (z:ℝ)*mesh := by
    intro z
    unfold residue
    push_cast
    field_simp
  simp only [boundary,eq]

theorem outer_shift {q : ℕ} (hq : 0 < q) (S : Finset I) (w : I → ℕ) (x y : I → ℝ) :
    ∃ i < 12*q, ∃ j < 12*q,
      q * loss S w (fun t => strip (12*q) (x t) i ∨ strip (12*q) (y t) j) ≤
        ∑ t ∈ S, w t :=
  two_axes S w (strip (12*q)) x y (by omega) (strip_card _) (by omega)

theorem angle_shift {q : ℕ} (hq : 0 < q) (S : Finset I) (w : I → ℕ) (x : I → ℝ) :
    ∃ i < gridCount q,
      q * loss S w (fun t => angular q (x t) i) ≤ ∑ t ∈ S, w t := by
  have hJ : 0 < gridCount q := by unfold gridCount; omega
  obtain ⟨i,hi,h⟩ := average S w (fun t => angular q (x t)) hJ
    (fun t _ => angular_card hq (x t))
  refine ⟨i,hi,?_⟩
  unfold gridCount at h
  rw [Nat.mul_assoc] at h
  omega

theorem lattice_shift {q : ℕ} (hq : 0 < q) (S : Finset I) (w : I → ℕ) (x y : I → ℝ) :
    ∃ i < gridCount q, ∃ j < gridCount q,
      q * loss S w (fun t => lattice q (x t) i ∨ lattice q (y t) j) ≤
        ∑ t ∈ S, w t :=
  two_axes S w (lattice q) x y (by unfold gridCount; omega)
    (lattice_card hq) (by unfold gridCount; omega)

#print axioms residue_index
#print axioms window
#print axioms strip_card
#print axioms boundary_card
#print axioms angular_card
#print axioms lattice_card
#print axioms average
#print axioms union_loss
#print axioms two_axes
#print axioms strip_iff
#print axioms boundary_iff
#print axioms outer_shift
#print axioms angle_shift
#print axioms lattice_shift
end
end KDD.Shift
