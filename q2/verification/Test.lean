import DiskTransfer
import DiskHalf
import DiskDrift

/-! Combined checks. The premises are spelled out by Layout (local
reward expression, feasibility implications, and fallback feasibility)
and Realizes (domains and individual tests on a selected profile).
Neither assumes the conclusion of the source decision problem. -/
namespace UniformDisk.Activation
open Dbl.Force Dbl.Force.Grid Sentinel
open scoped Classical
noncomputable section

variable {r n : ℕ} {E : ℕ → ℕ → Prop}
    {I : Carrier (Width r)} {S : Finset (Site (Width r) Label)}

theorem source_gap (g : Realizes I n E) (p : 1 ≤ r) (q : 1 ≤ n) (o : I.optimal S) :
    I.gain S = I.base + if clique n r E then 1 else 0 := by
  rw [I.gap o]
  simp only [source_iff g p q]

theorem unique_and_size (g : Realizes I n E) (p : 1 ≤ r) (q : 1 ≤ n)
    (no : ¬clique n r E) (o : I.optimal S) :
    S = fallback (Width r) Label ∧
    S.card + 2 * (2*r+2) = 10 * (2*r+2)^2 := by
  have h : ¬I.yes := fun a => no ((source_iff g p q).mp a)
  refine ⟨I.no_unique h o,?_⟩
  rw [I.no_size h o]
  unfold Width
  ring

theorem uniform_any (g : Realizes I n E) (p : 1 ≤ r) (q : 1 ≤ n)
    (probe : ℕ → Option ℕ) (f : ℕ → ℕ) (N c j : ℕ) (supp : I.sizeOfBest j)
    (accurate : ∀ t v, probe t = some v → ∃ T, I.optimal T ∧ I.gain T = v)
    (finish : ∀ t, f j * N^c ≤ t → ∃ v, probe t = some v) :
    Clock.answer I.base (probe (Clock.deadline f (10 * (2*r+2)^2) N c)) = true ↔
      clique n r E :=
  Layout.unknown_size I _ (source_iff g p q) probe f N c j supp accurate finish

#print axioms source_gap
#print axioms unique_and_size
#print axioms uniform_any
end
end UniformDisk.Activation
