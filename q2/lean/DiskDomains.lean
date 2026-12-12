import DiskSentinel
namespace UniformDisk.Sentinel
open Idx
variable {r n : ℕ}
abbrev Label := ℕ × ℕ

def part (n : ℕ) (u v : Idx r) (a b : ℕ) :=
  1 ≤ a ∧ a ≤ r*n ∧
    match u with
    | main i => a ≤ n ∧ (v = first → b = i.val*n + (n+1-a)) ∧
        (v = last → b = i.val*n+a)
    | aux i => a ≤ n ∧ (v = first → b = i.val*n+a) ∧
        (v = last → b = i.val*n + (n+1-a))
    | first | last => (v = first → a = 1) ∧ (v = last → a = r*n)

def pairOk (n : ℕ) (E : ℕ → ℕ → Prop) (u v : Idx r) (x : Label) :=
  part n u v x.1 x.2 ∧ part n v u x.2 x.1 ∧
    ∀ i j, u = main i → v = main j →
      (i = j → x.1 = x.2) ∧ (i ≠ j → E x.1 x.2)

theorem axis_iff {A B : Grid r} :
    Axis n A B ↔ step A ∧ ∀ u v, part n u v (A u v) (B v u) := by
  constructor
  · intro h
    refine ⟨h.localStep,fun u v => ⟨(h.range u v).1,(h.range u v).2,?_⟩⟩
    cases u with
    | first => exact ⟨by rintro rfl;exact h.corners.1,
        by rintro rfl;exact h.corners.2.2.1⟩
    | last => exact ⟨by rintro rfl;exact h.corners.2.1,
        by rintro rfl;exact h.corners.2.2.2⟩
    | main i => exact ⟨(h.row i v).2,by rintro rfl;exact h.left i,
        by rintro rfl;exact h.right i⟩
    | aux i => exact ⟨(h.companion i v).2,by rintro rfl;exact h.leftAux i,
        by rintro rfl;exact h.rightAux i⟩
  · rintro ⟨s,h⟩
    exact ⟨s,fun u v => ⟨(h u v).1,(h u v).2.1⟩,
      fun i v => ⟨(h (main i) v).1,(h (main i) v).2.2.1⟩,
      fun i v => ⟨(h (aux i) v).1,(h (aux i) v).2.2.1⟩,
      fun i => (h (main i) first).2.2.2.1 rfl,
      fun i => (h (aux i) first).2.2.2.1 rfl,
      fun i => (h (main i) last).2.2.2.2 rfl,
      fun i => (h (aux i) last).2.2.2.2 rfl,
      ⟨(h first first).2.2.1 rfl,(h last first).2.2.1 rfl,
       (h first last).2.2.2 rfl,(h last last).2.2.2 rfl⟩⟩

theorem pairs_iff {E : ℕ → ℕ → Prop} :
    tiles n r E ↔ ∃ z : Idx r → Idx r → Label,
      (∀ u v, pairOk n E u v (z u v)) ∧
      step (fun u v => (z u v).1) ∧ step (fun v u => (z u v).2) := by
  constructor
  · rintro ⟨A,B,a,b,e,h⟩
    refine ⟨fun u v => (A u v,B v u),fun u v => ⟨(axis_iff.mp a).2 u v,
      (axis_iff.mp b).2 v u,?_⟩,a.localStep,b.localStep⟩
    rintro i j rfl rfl
    exact ⟨by rintro rfl;exact e i,h i j⟩
  · rintro ⟨z,g,h,v⟩
    exact ⟨fun i j => (z i j).1,fun j i => (z i j).2,
      axis_iff.mpr ⟨h,fun i j => (g i j).1⟩,
      axis_iff.mpr ⟨v,fun j i => (g i j).2.1⟩,
      fun i => ((g (main i) (main i)).2.2 i i rfl rfl).1 rfl,
      fun i j => ((g (main i) (main j)).2.2 i j rfl rfl).2⟩

def coord (i : Idx r) : Fin (2*r+1+1) := ⟨rank i,Nat.lt_succ_of_le (bound i)⟩

theorem onto (v : Fin (2*r+1+1)) : ∃ i : Idx r, coord i = v := by
  obtain ⟨i,e⟩ := full v.val (r:=r) (Nat.le_of_lt_succ v.isLt)
  exact ⟨i,Fin.ext e⟩

noncomputable def index (v : Fin (2*r+1+1)) : Idx r := (onto v).choose

@[simp] theorem coord_index (v : Fin (2*r+1+1)) : coord (index v) = v :=
  (onto v).choose_spec

@[simp] theorem index_coord (v : Idx r) : index (coord v) = v :=
  rank_inj (congrArg Fin.val (coord_index (coord v)))

#print axioms pairs_iff
#print axioms index_coord
end UniformDisk.Sentinel
