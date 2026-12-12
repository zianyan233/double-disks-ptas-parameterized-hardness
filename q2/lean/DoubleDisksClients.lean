import DoubleDisksGrid

/-! Reward incidences count each private pair once (logical disjunction),
not twice when both covering access points are small.  The vulnerable
clients used for forcing are separate and have no radius-one neighbours. -/
namespace Dbl.Force.Grid
open Network Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {L : Type}

def play [Inhabited L] (A : Tile k → Finset L) (S : Finset (Site k L)) :
    State (Positive k) (Negative k) L :=
  ⟨fun p => Sum.inl p ∈ S,fun w => Sum.inr (.inl w) ∈ S,
    Sum.elim (fun b => (A b.1).filter (fun q => Sum.inr (.inr (b,q)) ∉ S))
      (fun _ => {default})⟩

def corner (b : Block k) : Block k :=
  (b.1, if b.2.2 then b.2.1+1 else b.2.1-1, !b.2.2)

def links (S : Finset (Site k L)) : Prop :=
  ∀ w : Negative k, Sum.inr (.inl w) ∈ S →
    Sum.inl (first w) ∉ S ∧ Sum.inl (second w) ∉ S

def forceTest (A : Tile k → Finset L) (S : Finset (Site k L)) : Prop :=
  ∀ b : Block k, ∃ q ∈ A b.1, Sum.inr (.inr (b,q)) ∉ S

def locks (A : Tile k → Finset L) (S : Finset (Site k L)) : Prop :=
  ∀ b : Block k, ∀ q ∈ A b.1, Sum.inr (.inr (b,q)) ∈ S →
    Sum.inr (.inl (.inl b)) ∉ S ∨ Sum.inr (.inl (.inl (corner b))) ∉ S

def privatePairs (A : Tile k → Finset L) (S : Finset (Site k L)) (b : Block k) :=
  ((A b.1).filter fun q => Sum.inr (.inl (.inl b)) ∈ S ∨ Sum.inr (.inr (b,q)) ∈ S).card

def negativePairs (A : Tile k → Finset L) (S : Finset (Site k L)) : Negative k → ℕ
  | .inl b => privatePairs A S b + Network.unit (Sum.inr (.inl (.inl b)) ∈ S)
  | .inr g => 2 * Network.unit (Sum.inr (.inl (.inr g)) ∈ S)

def rewardPairs (A : Tile k → Finset L) (S : Finset (Site k L)) (w : Negative k) : ℕ :=
  Network.unit (Sum.inl (first w) ∈ S) + Network.unit (Sum.inl (second w) ∈ S) +
    negativePairs A S w

def rewards (A : Tile k → Finset L) (S : Finset (Site k L)) : ℕ :=
  2 * (∑ w, rewardPairs A S w) + Network.unit (Sum.inl (hub (0,0)) ∈ S)

variable [Inhabited L] (A : Tile k → Finset L) (S : Finset (Site k L))

theorem safe_play (he : links S) (hf : forceTest A S) :
    (net A).Safe (play A S) := by
  rintro (b | g)
  · obtain ⟨q,hq,h⟩ := hf b
    exact ⟨filter_subset _ _,⟨q,mem_filter.mpr ⟨hq,h⟩⟩,he _⟩
  · exact ⟨Subset.rfl,singleton_nonempty _,he _⟩

theorem negative_eq (w : Negative k) :
    negativePairs A S w = if (play A S).neg w then ((net A).domain w).card + 1
      else ((net A).domain w).card - ((play A S).active w).card := by
  cases w with
  | inr g =>
    simp only [negativePairs,Network.unit,play,net,Sum.elim_inr,card_singleton]
    split <;> rfl
  | inl b =>
    by_cases h : Sum.inr (.inl (.inl b)) ∈ S
    · simp [privatePairs,negativePairs,Network.unit,h,play,net]
    · simp only [privatePairs,negativePairs,Network.unit,h,play,net,Sum.elim_inl,
        if_false,false_or,add_zero]
      have count := card_filter_add_card_filter_not
        (s := A b.1) (fun q => Sum.inr (.inr (b,q)) ∈ S)
      omega

theorem group_eq (w : Negative k) :
    rewardPairs A S w = (net A).pairs (play A S) w := by
  rw [rewardPairs,negative_eq]
  rfl

theorem reward_eq : rewards A S = (net A).score (play A S) := by
  unfold rewards score total
  rw [sum_congr rfl (fun w _ => group_eq A S w)]
  rfl

theorem idle_iff (hlock : locks A S)
    (listed : ∀ b q, Sum.inr (.inr (b,q)) ∈ S → q ∈ A b.1) :
    Idle (play A S) ↔ S = fallback k L := by
  constructor
  · intro h
    ext (p | (w | ⟨b,q⟩))
    · exact iff_of_false (h.1 p) (fall_pos _)
    · exact iff_of_true (h.2 w) (fall_neg _)
    · refine iff_of_false (fun hs => ?_) (fall_code _ _)
      exact (hlock b q (listed b q hs) hs).elim
        (fun t => t (h.2 _)) (fun t => t (h.2 _))
  · rintro rfl
    exact ⟨fun p => fall_pos p,fun w => fall_neg w⟩

#print axioms safe_play
#print axioms negative_eq
#print axioms group_eq
#print axioms reward_eq
#print axioms idle_iff
end
end Dbl.Force.Grid
