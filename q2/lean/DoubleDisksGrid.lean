import DoubleDisksScore
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-! Non-wrapping grid of side k+1. Horizontal bridges go from the
right rim to the left rim, and vertical ones from top to bottom. -/
namespace Dbl.Force.Grid
open Network Finset
open scoped Classical
noncomputable section
abbrev Tile (k : ℕ) := Fin (k+1) × Fin (k+1)
abbrev Block (k : ℕ) := Tile k × Fin 4 × Bool
abbrev Positive (k : ℕ) := Tile k × Option (Fin 4)
abbrev Link (k : ℕ) := Fin k × Fin (k+1)
abbrev Bridge (k : ℕ) := Link k ⊕ Link k
abbrev Negative (k : ℕ) := Block k ⊕ Bridge k
abbrev Site (k : ℕ) (L : Type) := Positive k ⊕ Negative k ⊕ (Block k × L)

variable {k : ℕ} {L : Type}
def hub (u : Tile k) : Positive k := (u,none)
def rim (u : Tile k) (side : Fin 4) : Positive k := (u,some side)

def first : Negative k → Positive k
  | .inl b => hub b.1
  | .inr (.inl (i,j)) => rim (i.castSucc,j) 1
  | .inr (.inr (i,j)) => rim (j,i.castSucc) 0

def second : Negative k → Positive k
  | .inl b => rim b.1 b.2.1
  | .inr (.inl (i,j)) => rim (i.succ,j) 3
  | .inr (.inr (i,j)) => rim (j,i.succ) 2

section
variable [Inhabited L]
def net (A : Tile k → Finset L) : Network (Positive k) (Negative k) L :=
  ⟨first,second,hub (0,0),Sum.elim (fun b => A b.1) (fun _ => {default})⟩

theorem walk (R : Fin (k+1) → Prop)
    (step : ∀ i : Fin k, R i.castSucc ↔ R i.succ) (j : Fin (k+1)) : R j ↔ R 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => exact (step i).symm.trans ih

theorem connected (A : Tile k → Finset L) : (net A).Connected := by
  intro R h
  have spoke (u : Tile k) (d : Fin 4) : R (hub u) ↔ R (rim u d) :=
    h (.inl (u,d,false))
  have hor (x : Fin k) (y : Fin (k+1)) :
      R (hub (x.castSucc,y)) ↔ R (hub (x.succ,y)) :=
    (spoke _ 1).trans ((h (.inr (.inl (x,y)))).trans (spoke _ 3).symm)
  have ver (y : Fin k) (x : Fin (k+1)) :
      R (hub (x,y.castSucc)) ↔ R (hub (x,y.succ)) :=
    (spoke _ 0).trans ((h (.inr (.inr (y,x)))).trans (spoke _ 2).symm)
  have reach (u : Tile k) : R (hub u) ↔ R (hub (0,0)) :=
    (walk (fun i => R (hub (i,u.2))) (fun i => hor i u.2) u.1).trans
      (walk (fun i => R (hub (0,i))) (fun i => ver i 0) u.2)
  rintro ⟨u, _ | d⟩
  · exact reach u
  · exact (spoke u d).symm.trans (reach u)

end

theorem block_count (k : ℕ) : Fintype.card (Block k) = 8 * (k+1)^2 := by
  simp [Block,Tile]
  ring

theorem bridge_count (k : ℕ) : Fintype.card (Bridge k) = 2 * (k+1) * k := by
  simp [Bridge,Link]
  ring

theorem negative_count (k : ℕ) :
    Fintype.card (Negative k) = 8 * (k+1)^2 + 2 * (k+1) * k := by
  unfold Negative
  rw [Fintype.card_sum,block_count,bridge_count]

theorem negative_le (k : ℕ) : Fintype.card (Negative k) ≤ 10 * (k+1)^2 := by
  rw [negative_count]
  have h : (k+1)*k ≤ (k+1)*(k+1) := Nat.mul_le_mul_left _ (Nat.le_succ k)
  rw [pow_two,mul_assoc 2]
  omega

def fallback (k : ℕ) (L : Type) : Finset (Site k L) :=
  Finset.univ.image (fun w : Negative k => Sum.inr (Sum.inl w))

@[simp] theorem fall_pos (p : Positive k) : Sum.inl p ∉ fallback k L := by
  simp [fallback]

@[simp] theorem fall_neg (w : Negative k) : Sum.inr (.inl w) ∈ fallback k L := by
  simp [fallback]

@[simp] theorem fall_code (b : Block k) (q : L) :
    Sum.inr (.inr (b,q)) ∉ fallback k L := by
  simp [fallback]

theorem fall_count : (fallback k L).card = 8 * (k+1)^2 + 2 * (k+1) * k := by
  rw [fallback,card_image_of_injective _ (by intro a b h; simpa using h),
    card_univ,negative_count]
theorem fall_le : (fallback k L).card ≤ 10 * (k+1)^2 := by
  rw [fall_count,←negative_count]
  exact negative_le _

#print axioms walk
#print axioms connected
#print axioms negative_count
#print axioms fall_count
#print axioms fall_le
end
end Dbl.Force.Grid
