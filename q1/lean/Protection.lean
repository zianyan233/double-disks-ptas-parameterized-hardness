import Accounting
/-! Feasibility and reference coloring after the geometric filters. The
geometric eligibility condition below is separate from the counting argument. -/
namespace KDD
open Finset
noncomputable section

variable {I H R : Type*}

/-- A branch starts from guessed fixed red and blue sets. A free AP is
admissible if its hard contacts are regular and its lattice position is safe.
Keep contains genuine, retained, reward incidences. -/
structure Branch (I H R : Type*) where
  hard : H → I → Prop
  near : R → I → Prop
  red : I → Prop
  blue : I → Prop
  valid : ∀ i, red i → ¬ blue i
  admissible : I → Prop
  keep : R → I → Prop
  sound : ∀ r i, keep r i → near r i

namespace Branch

variable (B : Branch I H R)

def openTest (p : H) := ¬ ∃ i, B.hard p i ∧ B.blue i

def fixed (i : I) := B.red i ∨ (¬B.blue i ∧ ¬ ∃ p, B.openTest p ∧ B.hard p i)

def free (i : I) := ¬B.blue i ∧ ¬B.fixed i ∧ B.admissible i

def forcedBlue (i : I) := ¬ B.fixed i ∧ ¬ B.free i

def residual (p : H) := ¬ ∃ i, B.hard p i ∧ B.forcedBlue i

def counted (a : I → Prop) (r : R) :=
  (∃ i, B.near r i ∧ B.fixed i) ∨ ∃ i, B.free i ∧ B.keep r i ∧ a i

def pass (a : I → Prop) := ∀ p, B.residual p → ∃ i, B.hard p i ∧ B.free i ∧ ¬a i

def color (a : I → Prop) (i : I) := B.fixed i ∨ (B.free i ∧ a i)

theorem initial (i : I) (hb : B.blue i) : B.forcedBlue i := by
  exact ⟨fun x => x.elim (fun h => B.valid i h hb) (fun h => h.1 hb),fun h => h.1 hb⟩

/-- The reference coloring of the free sites still meets every residual
test: any original blue witness is neither fixed red nor forced blue. -/
theorem reference (a : I → Prop) (placed : ∀ i, B.red i → a i)
    (ok : ∀ p, ∃ i, B.hard p i ∧ ¬a i) : B.pass a := by
  classical
  intro p hp
  obtain ⟨i,h,ha⟩ := ok p
  have ht : B.openTest p := by
    rintro ⟨j,k,hb⟩
    exact hp ⟨j,k,B.initial j hb⟩
  have hn : ¬B.fixed i := fun f =>
    f.elim (fun e => ha (placed i e)) (fun e => e.2 ⟨p,ht,h⟩)
  have hf : B.free i := by
    by_contra nv
    exact hp ⟨i,h,hn,nv⟩
  exact ⟨i,h,hf,ha⟩

theorem physical {a : I → Prop} (h : B.pass a) :
    (∀ p, ∃ i, B.hard p i ∧ ¬B.color a i) ∧
    ∀ r, B.counted a r → ∃ i, B.near r i ∧ B.color a i := by
  classical
  constructor
  · intro p
    by_cases k : B.residual p
    · obtain ⟨i,u,v,w⟩ := h p k
      exact ⟨i,u,fun b => b.elim v.2.1 (fun c => w c.2)⟩
    · obtain ⟨i,u,v,w⟩ := not_not.mp k
      exact ⟨i,u,fun b => b.elim v (fun c => w c.1)⟩
  · intro r hr
    rcases hr with ⟨i,h₁,h₂⟩|⟨i,h₁,h₂,h₃⟩
    · exact ⟨i,h₁,.inl h₂⟩
    · exact ⟨i,B.sound _ _ h₂,.inr ⟨h₁,h₃⟩⟩

/-- The guard/angle/lattice argument must supply eligibility of each
uncharged regular owner in a branch. An owner becoming fixed red needs no
thin-incidence hypothesis. -/
theorem missed (a : I → Prop) (owner : R → I) (S : Finset I)
    (bad : I → Prop) (r : R)
    (gain : B.near r (owner r) ∧ a (owner r))
    (eligible : ¬(owner r ∈ S ∧ bad (owner r)) →
      B.fixed (owner r) ∨ (¬ B.blue (owner r) ∧
        B.admissible (owner r) ∧ B.keep r (owner r)))
    (lost : ¬B.counted a r) : owner r ∈ S ∧ bad (owner r) := by
  classical
  by_contra clean
  have hf : ¬B.fixed (owner r) := fun h => lost (.inl ⟨_,gain.1,h⟩)
  obtain ⟨hn,hu,hw⟩ := (eligible clean).resolve_left hf
  exact lost (.inr ⟨_,⟨hn,hf,hu⟩,hw,gain.2⟩)

end Branch

open Shift

/-- The protection and shift choices are uniform over branch data. In
particular, the shifted frame may depend on the selected angular shift.
The conclusion concerns distinct counted reward labels, not APs. -/
theorem tile {q : ℕ} (hq : 0 < q) (G : ℕ) (C : Finset R) (S : Finset I)
    (owner : R → I) (angle : I → ℝ) :
    ∃ T ⊆ S, T.card ≤ 2*q*G ∧
      ∀ D ⊆ S, Disjoint T D → D.card ≤ 2*G →
        ∃ t < gridCount q, ∀ x y : I → ℝ,
          ∃ i < gridCount q, ∃ j < gridCount q, ∀ (B : Branch I H R)
            (a : I → Prop) (covered : Finset R),
            (∀ z, B.red z → a z) →
            (∀ p, ∃ z, B.hard p z ∧ ¬a z) →
            (∀ r ∈ C, B.near r (owner r) ∧ a (owner r)) →
            (∀ r ∈ C, ¬(owner r ∈ S ∧ dropped q D angle x y t i j (owner r)) →
              B.fixed (owner r) ∨ (¬ B.blue (owner r) ∧
                B.admissible (owner r) ∧ B.keep r (owner r))) →
            (∀ r ∈ C, B.counted a r → r ∈ covered) →
            B.pass a ∧ (q-3)*C.card ≤ q*covered.card := by
  obtain ⟨T,hT,hN,protection⟩ := local_charge hq G C S owner angle
  refine ⟨T,hT,hN,?_⟩
  intro D hD hd hn
  obtain ⟨t,ht,shift⟩ := protection D hD hd hn
  refine ⟨t,ht,?_⟩
  intro x y
  obtain ⟨i,hi,j,hj,good⟩ := shift x y
  refine ⟨i,hi,j,hj,?_⟩
  intro B a covered placed ok gain eligible counted
  exact ⟨B.reference a placed ok, good covered (fun r hr notin =>
    B.missed a owner S _ r (gain r hr) (eligible r hr)
      (fun yes => notin (counted r hr yes)))⟩

#print axioms Branch.reference
#print axioms Branch.physical
#print axioms Branch.missed
#print axioms tile
end
end KDD
