import Lattice
import Envelope
import Pointer

/-! Direct API checks between the lattice geometry and the scheduling lemmas. -/
namespace KDD.Lattice
open KDD

theorem cell_winners {Q : Type*} [LinearOrder Q] (o : Pt) (v : Cell) (r : ℤ)
    (s : Finset ℕ) (A : ℕ → Pt) (P : Q → Pt)
    (radius : r = 1 ∨ r = 2)
    (here : ∀ i ∈ s, locate o (A i) = v)
    (same : (∀ q, v = below (locate o (P q)) r) ∨
      (∀ q, v = above (locate o (P q)) r))
    (sites : MonotoneOn (fun i => (A i).1) s)
    (queries : Monotone (fun q => (P q).1)) :
    ∃ w : Q → ℕ, Monotone w ∧ ∀ q,
      (s.Nonempty → w q ∈ s) ∧ (¬s.Nonempty → w q = 0) ∧
      (w q ∈ s ∧ distSq (P q) (A (w q)) ≤ (r:ℝ)^2 ↔
        ∃ j ∈ s, distSq (P q) (A j) ≤ (r:ℝ)^2) := by
  apply side_winners s (r:ℝ) (fun i => (A i).1) (fun i => (A i).2)
    (fun q => (P q).1) (fun q => (P q).2) sites queries
  · intro q i hi
    rcases same with h | h
    · exact (lower_side radius (p:=P q) rfl ((here i hi).trans (h q))).1
    · exact (upper_side radius (p:=P q) rfl ((here i hi).trans (h q))).1
  · rcases same with h | h
    · exact Or.inl (fun q i hi =>
        (lower_side radius (p:=P q) rfl ((here i hi).trans (h q))).2.le)
    · exact Or.inr (fun q i hi =>
        (upper_side radius (p:=P q) rfl ((here i hi).trans (h q))).2.le)

theorem no_skip_input {E : Type*} (o : Pt) (sites : Pt → Prop)
    (vs : List Cell) (touch : Cell → E → Bool)
    (valid : ∀ v ∈ vs, Occupied o sites v)
    (shared : ∀ e v w, v ≠ w → touch v e → touch w e →
      ∃ (p : Pt) (r : ℤ), (r = 1 ∨ r = 2) ∧ (r = 2 → Hard sites p) ∧
        incident (locate o p) r v ∧ incident (locate o p) r w) :
    NoSkip touch vs :=
  raw_no_skip o sites vs touch valid shared

#print axioms cell_winners
#print axioms no_skip_input
end KDD.Lattice
