import DoubleDisksInstance
import DoubleDisksRuntime
import Mathlib.Data.Nat.Find

/-! The support parameter is defined by an actual minimum over all
optimal assignments.  The same one-sided clock works with the cardinality
of *any* optimum, because every NO-instance optimum is the fallback. -/
namespace Dbl.Force.Grid.Layout
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {L : Type} [Inhabited L] (I : Layout k L)

def sizeOfBest (j : ℕ) := ∃ S, I.optimal S ∧ S.card = j

theorem has_size : ∃ j, I.sizeOfBest j := by
  obtain ⟨S,opt⟩ := I.has_best
  exact ⟨S.card,S,opt,rfl⟩

def kmin := Nat.find I.has_size

theorem attained : I.sizeOfBest I.kmin := Nat.find_spec I.has_size

theorem minimal {S : Finset (Site k L)} (o : I.optimal S) : I.kmin ≤ S.card :=
  Nat.find_min' I.has_size ⟨S,o,rfl⟩

theorem no_minimum (hn : ¬I.yes) :
    I.kmin = 8 * (k+1)^2 + 2 * (k+1) * k := by
  obtain ⟨S,opt,hS⟩ := I.attained
  exact hS.symm.trans (I.no_size hn opt)

theorem unknown_size (target : Prop) (iff_yes : I.yes ↔ target)
    (probe : ℕ → Option ℕ) (f : ℕ → ℕ) (N c j : ℕ)
    (support : I.sizeOfBest j)
    (accurate : ∀ t v, probe t = some v → ∃ S, I.optimal S ∧ I.gain S = v)
    (finish : ∀ t, f j * N^c ≤ t → ∃ v, probe t = some v) :
    Clock.answer I.base (probe (Clock.deadline f (10 * (k+1)^2) N c)) = true ↔
      target := by
  apply Clock.one_sided_probe target I.base _ j probe f N c _ finish
  · intro hn
    obtain ⟨S,opt,hS⟩ := support
    rw [← hS,I.no_unique (fun h => hn (iff_yes.mp h)) opt]
    exact fall_le
  · intro t v hv
    obtain ⟨S,opt,rfl⟩ := accurate t v hv
    exact (I.strict_iff opt).trans iff_yes

theorem unknown_minimum (target : Prop) (iff_yes : I.yes ↔ target)
    (probe : ℕ → Option ℕ) (f : ℕ → ℕ) (N c : ℕ)
    (accurate : ∀ t v, probe t = some v → ∃ S, I.optimal S ∧ I.gain S = v)
    (finish : ∀ t, f I.kmin * N^c ≤ t → ∃ v, probe t = some v) :
    Clock.answer I.base (probe (Clock.deadline f (10 * (k+1)^2) N c)) = true ↔
      target :=
  I.unknown_size target iff_yes probe f N c I.kmin I.attained accurate finish

#print axioms has_size
#print axioms attained
#print axioms minimal
#print axioms no_minimum
#print axioms unknown_size
#print axioms unknown_minimum
end
end Dbl.Force.Grid.Layout
