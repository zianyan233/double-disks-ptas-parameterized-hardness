import DiskDomains
import DoubleDisksMinimum

/-! Semantic bridge: under the listed geometry, only the *individual*
cyclic and bridge test clauses remain on an active assignment. Prove,
rather than assume, the equivalence of their conjunction to Clique. -/
namespace UniformDisk.Activation
open Dbl.Force Dbl.Force.Grid Dbl.Force.Network Finset Sentinel
open scoped Classical
noncomputable section

variable {k n r : ℕ}
abbrev Carrier (k : ℕ) := Layout k Label
abbrev Profile (k : ℕ) := Block k → Label

def legal (I : Carrier k) (z : Profile k) := ∀ b, z b ∈ I.allowed b.1

def chosen (I : Carrier k) (z : Profile k) : Finset (Site k Label) :=
  (Finset.univ.image fun p => Sum.inl p) ∪ (Finset.univ.biUnion fun b : Block k =>
    ((I.allowed b.1).erase (z b)).image fun q => Sum.inr (.inr (b,q)))

@[simp] theorem pos_in (I : Carrier k) (z : Profile k) (p : Positive k) :
    Sum.inl p ∈ chosen I z := by simp [chosen]

@[simp] theorem neg_out (I : Carrier k) (z : Profile k) (w : Negative k) :
    Sum.inr (.inl w) ∉ chosen I z := by simp [chosen]

@[simp] theorem in_code (I : Carrier k) (z : Profile k) (b : Block k) (q : Label) :
    Sum.inr (.inr (b,q)) ∈ chosen I z ↔ q ≠ z b ∧ q ∈ I.allowed b.1 := by
  simp [chosen]

theorem play_label {I : Carrier k} {z : Profile k} (h : legal I z)
    (b : Block k) :
    (I.state (chosen I z)).active (.inl b) = {z b} := by
  ext q
  simp only [Layout.state,play,Sum.elim_inl,mem_filter,in_code,mem_singleton]
  constructor
  · rintro ⟨a,g⟩
    exact of_not_not (fun ne => g ⟨ne,a⟩)
  · rintro rfl
    exact ⟨h b,fun w => w.1 rfl⟩

theorem all_active {I : Carrier k} {z : Profile k} (h : legal I z) :
    Active (I.state (chosen I z)) := by
  refine ⟨pos_in I z,neg_out I z,?_⟩
  rintro (b | w)
  · rw [play_label h,card_singleton]
  · exact card_singleton _

theorem profile_iff (I : Carrier k) :
    I.yes ↔ ∃ z, legal I z ∧ I.feasible (chosen I z) := by
  constructor
  · rintro ⟨S,f,a⟩
    choose z hz using fun b : Block k => card_eq_one.mp (a.2.2 (.inl b))
    have rule (b : Block k) (q : Label) :
        q ∈ I.allowed b.1 ∧ Sum.inr (.inr (b,q)) ∉ S ↔ q = z b := by
      have e := Finset.ext_iff.mp (hz b) q
      simp only [Layout.state,play,Sum.elim_inl,mem_filter,mem_singleton] at e
      exact e
    have ok : legal I z := fun b => ((rule b (z b)).mpr rfl).1
    refine ⟨z,ok,?_⟩
    have eq : chosen I z = S := by
      ext (p| (w | ⟨b,q⟩))
      · exact iff_of_true (pos_in I z p) (a.1 p)
      · exact iff_of_false (neg_out I z w) (a.2.1 w)
      · rw [in_code]
        constructor
        · rintro ⟨ne,mem⟩
          exact of_not_not (fun no => ne ((rule b q).mp ⟨mem,no⟩))
        · intro hit
          exact ⟨fun same => ((rule b q).mpr same).2 hit,I.listed S f b q hit⟩
    exact eq.symm ▸ f
  · rintro ⟨z,h,f⟩
    exact ⟨_,f,all_active h⟩

def tag (m : ℕ) (x : Label) := (x.1-1)*m+x.2
def valid (m : ℕ) (x : Label) := 1 ≤ x.1 ∧ x.1 ≤ m ∧ 1 ≤ x.2 ∧ x.2 ≤ m

theorem tag_bound {m : ℕ} {x : Label} (h : valid m x) :
    1 ≤ tag m x ∧ tag m x ≤ m^2 := by
  unfold tag
  have e := Nat.mul_le_mul_right m h.2.1
  rw [←Nat.sub_add_cancel h.1] at e
  rw [Nat.add_mul,one_mul] at e
  rw [pow_two]
  unfold valid at h
  omega

theorem tag_lt {m : ℕ} {x y : Label} (h : valid m x) (g : valid m y)
    (lt : x.1 < y.1) : tag m x < tag m y := by
  unfold valid at h g
  have e := Nat.mul_le_mul_right m (show x.1-1+1 ≤ y.1-1 by omega)
  rw [Nat.add_mul,one_mul] at e
  unfold tag
  omega

theorem tag_inj {m : ℕ} {x y : Label} (h : valid m x) (g : valid m y)
    (eq : tag m x = tag m y) : x = y := by
  have e : x.1 = y.1 := le_antisymm
    (le_of_not_gt (fun a => (tag_lt g h a).ne eq.symm))
    (le_of_not_gt (fun a => (tag_lt h g a).ne eq))
  unfold tag at eq
  rw [e] at eq
  exact Prod.ext e (by omega)

def tests (m a b : ℕ) := ∀ j, j ≤ m → a ≤ j ∨ j < b

theorem tests_iff {m a b : ℕ} (hb : b ≤ m) :
    tests m a b ↔ a ≤ b := by
  constructor
  · intro t
    exact (t b hb).resolve_right (lt_irrefl _)
  · intro ab j _
    omega

abbrev Slot := Fin 4 × Bool
def cyc (m : ℕ) (z : Slot → Label) :=
  ∀ d : Fin 4, tests (m^2) (tag m (z (d,true))) (tag m (z (d,false))) ∧
      tests (m^2) (tag m (z (d+1,false))) (tag m (z (d,true)))

theorem freeze {m : ℕ} {z : Slot → Label} (h : ∀ b, valid m (z b))
    (c : cyc m z) (b : Slot) : z b = z (0,false) := by
  let t := fun d b => tag m (z (d,b))
  have a (d : Fin 4) :
      t d true ≤ t d false ∧ t (d+1) false ≤ t d true :=
    ⟨(tests_iff (tag_bound (h _)).2).mp (c d).1,
     (tests_iff (tag_bound (h _)).2).mp (c d).2⟩
  have h0 : t 0 true ≤ t 0 false ∧ t 1 false ≤ t 0 true := a 0
  have h1 : t 1 true ≤ t 1 false ∧ t 2 false ≤ t 1 true := a 1
  have h2 : t 2 true ≤ t 2 false ∧ t 3 false ≤ t 2 true := a 2
  have h3 : t 3 true ≤ t 3 false ∧ t 0 false ≤ t 3 true := a 3
  obtain ⟨d,b⟩ := b
  apply tag_inj (h _) (h _)
  change t d b = t 0 false
  have cases4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl <;> cases b <;> omega

#print axioms profile_iff
#print axioms tag_inj
#print axioms freeze
end
end UniformDisk.Activation
