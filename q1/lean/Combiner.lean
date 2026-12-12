import Protection
import Ranks

/-! Recombination of independently optimized modes. The reference comparisons
use the retained incidences, but the actual DP prizes use the complete set of
allowed lattice endpoints and the physical radius-one relation. No guessed
channel status is a feasibility condition on the reported coloring. -/
namespace KDD.Combiner
open Finset
open scoped Classical
noncomputable section

variable {I H R M D X Y : Type*}

/-- A rank profile used for routing, with a certificate only on the clients
whose witnesses must be preserved. A query without a mode is assigned an
arbitrary index and no allowed endpoints; it cannot be a required witness. -/
structure Routing (X : Type*) (dest : D → M) (need : D → Prop)
    (witness : D → M → Prop) where
  mode : X → M
  status : D → X → Option Bool
  hit : D → X → Prop
  sound : ∀ d, need d → ∀ c v, status d c = some v → (hit d c ↔ v = true)
  pair : ∀ d, need d → ∀ c e, mode c ≠ mode e →
    status d c ≠ none ∨ status d e ≠ none
  existsHit : ∀ d, need d → ∃ c, hit d c
  choice : ∀ d, need d → (∀ c, status d c = some false) ∨
    ∃ c, Cross.pick (status d) c ∧ mode c = dest d
  expand : ∀ d, need d → ∀ c, hit d c → witness d (mode c)

/-- It is enough to expand one genuine channel at the selected mode.
The channel supplying the hit need not be the selected channel. -/
theorem routed {dest : D → M} {need : D → Prop} {witness : D → M → Prop}
    (T : Routing X dest need witness) (d : D) (hd : need d) :
    witness d (dest d) := by
  have hit := T.existsHit d hd
  rcases Cross.decouple T.mode (T.hit d) (T.status d) (T.sound d hd) (T.pair d hd)
    with h | ⟨_,same⟩
  · exact (h.2 hit).elim
  rcases T.choice d hd with all | ⟨c,hc,eq⟩
  · obtain ⟨c,hc⟩ := hit
    exact (Bool.false_ne_true ((T.sound d hd c false (all c)).mp hc)).elim
  obtain ⟨e,he,hh⟩ := (same c hc).mp hit
  rw [←eq,←he]
  exact T.expand d hd e hh

/-- Each free site belongs to just one mode, as does each retained query.
Allowed sites include both candidate cells, not only the initiating sign. -/
structure Plan (I H R M : Type*) where
  site : I → M
  test : H → M
  reward : R → M
  hard : H → I → Prop
  soft : R → I → Prop

variable (B : Branch I H R) (P : Plan I H R M)

def secured (r : R) : Prop := ∃ i, B.near r i ∧ B.fixed i

def serve (a : I → Prop) (p : H) (m : M) : Prop :=
  ∃ i, B.free i ∧ P.site i = m ∧ P.hard p i ∧ B.hard p i ∧ ¬a i

def gain (a : I → Prop) (r : R) (m : M) : Prop :=
  ∃ i, B.free i ∧ P.site i = m ∧ P.soft r i ∧ B.near r i ∧ a i

def feasible (m : M) (a : I → Prop) : Prop :=
  ∀ p, B.residual p → P.test p = m → serve B P a p m

def localGain (C : Finset R) (m : M) (a : I → Prop) : ℕ :=
  (C.filter fun r => ¬ secured B r ∧ P.reward r = m ∧ gain B P a r m).card

def optimal (C : Finset R) (m : M) (a : I → Prop) : Prop :=
  feasible B P m a ∧ ∀ b, feasible B P m b → localGain B P C m b ≤ localGain B P C m a

def unionColor (z : M → I → Prop) (i : I) : Prop := z (P.site i) i

def certified (C : Finset R) (z : M → I → Prop) : Finset R :=
  C.filter fun r => secured B r ∨ gain B P (z (P.reward r)) r (P.reward r)

def physicalGain (C : Finset R) (a : I → Prop) : Finset R :=
  C.filter fun r => ∃ i, B.near r i ∧ B.color a i

/-- Individual feasible modes have optimum colorings. This existence
argument is independent of the algorithm for finding them. -/
theorem optimum_exists (C : Finset R) (m : M) {a : I → Prop}
    (ha : feasible B P m a) : ∃ b, optimal B P C m b := by
  let scores := (range (C.card+1)).filter fun t =>
    ∃ b, feasible B P m b ∧ localGain B P C m b = t
  have mem (b : I → Prop) (hb : feasible B P m b) : localGain B P C m b ∈ scores :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)),b,hb,rfl⟩
  obtain ⟨v,hv,hbest⟩ := exists_max_image scores id ⟨_,mem a ha⟩
  obtain ⟨b,hb,hv'⟩ := (mem_filter.mp hv).2
  refine ⟨b,hb,fun c hc => ?_⟩
  rw [hv']
  exact hbest _ (mem c hc)

variable [Fintype M]

/-- No double counting, even with overlapping physical hits. -/
theorem split (C : Finset R) (z : M → I → Prop) :
    (certified B P C z).card =
      (C.filter (secured B)).card + ∑ m, localGain B P C m (z m) := by
  let S := certified B P C z
  have fixed_eq : S.filter (secured B) = C.filter (secured B) := by
    unfold S certified
    rw [filter_filter]
    exact filter_congr (fun _ _ => ⟨And.right,fun h => ⟨Or.inl h,h⟩⟩)
  have variable_eq : (S.filter fun r => ¬secured B r).card =
      ∑ m, localGain B P C m (z m) := by
    have h := sum_card_fiberwise_eq_card_filter
      (S.filter fun r => ¬secured B r) univ P.reward
    simp only [mem_univ,filter_true] at h
    rw [←h]
    apply sum_congr rfl
    intro m _
    unfold S certified localGain
    congr 1
    rw [filter_filter,filter_filter]
    apply filter_congr
    intro r _
    constructor
    · rintro ⟨hg,hn,hr⟩
      exact ⟨hn,hr,hr ▸ hg.resolve_left hn⟩
    · rintro ⟨hn,hr,hg⟩
      exact ⟨.inr (hr.symm ▸ hg),hn,hr⟩
  rw [←fixed_eq,←variable_eq]
  exact (card_filter_add_card_filter_not (s := S) (secured B)).symm

/-- Sound for every branch and every profile, including inaccurate guesses.
The two local witness checks use actual physical predicates. -/
theorem sound (C : Finset R) (z : M → I → Prop)
    (valid : ∀ m, feasible B P m (z m)) :
    (∀ p, ∃ i, B.hard p i ∧ ¬B.color (unionColor P z) i) ∧
    (C.filter (secured B)).card + (∑ m, localGain B P C m (z m)) ≤
      (physicalGain B C (unionColor P z)).card := by
  have ok : B.pass (unionColor P z) := by
    intro p hp
    obtain ⟨i,hi,hm,_,hd,hn⟩ := valid _ p hp rfl
    exact ⟨i,hd,hi,by unfold unionColor; rw [hm]; exact hn⟩
  refine ⟨(B.physical ok).1,?_⟩
  rw [←split]
  apply card_le_card
  intro r hr
  obtain ⟨hC,hg⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨hC,?_⟩
  rcases hg with ⟨i,hi,hf⟩ | ⟨i,hf,hm,_,hi,ha⟩
  · exact ⟨i,hi,.inl hf⟩
  · exact ⟨i,hi,.inr ⟨hf,by unfold unionColor; rw [hm]; exact ha⟩⟩

/-- In a correct profile the reference coloring is independently feasible
in every mode, and any choice of mode optima recovers at least the reference
number of distinct labels. It need not recover the very same labels. -/
theorem combine (C : Finset R) (a : I → Prop) (pass : B.pass a)
    (tests : Routing X P.test
      (fun p => B.residual p ∧ ∃ i, B.hard p i ∧ B.free i ∧ ¬a i)
      (serve B P a))
    (rewards : Routing Y P.reward
      (fun r => B.counted a r ∧ ¬secured B r) (gain B P a)) :
    (∀ m, ∃ b, optimal B P C m b) ∧
    ∀ z : M → I → Prop, (∀ m, optimal B P C m (z m)) →
      (∀ p, ∃ i, B.hard p i ∧ ¬ B.color (unionColor P z) i) ∧
      (C.filter (B.counted a)).card ≤ (physicalGain B C (unionColor P z)).card := by
  have ok (m : M) : feasible B P m a := by
    rintro p hp rfl
    exact routed tests p ⟨hp,pass p hp⟩
  refine ⟨fun m => optimum_exists B P C m (ok m),?_⟩
  intro z best
  obtain ⟨yes,le⟩ := sound B P C z (fun m => (best m).1)
  refine ⟨yes,?_⟩
  have sub : C.filter (B.counted a) ⊆ certified B P C (fun _ => a) := by
    intro r hr
    obtain ⟨hc,hk⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hc,?_⟩
    by_cases hf : secured B r
    · exact Or.inl hf
    exact Or.inr (routed rewards r ⟨hk,hf⟩)
  refine (card_le_card sub).trans (le_trans ?_ le)
  rw [split]
  exact Nat.add_le_add_left (sum_le_sum (fun m _ => (best m).2 a (ok m))) _

open Shift

/-- Application of the shift and protection accounting to the mode optima.
C is the local optimum's gained labels, U is the full reward universe.
Importantly the intermediate coverage set fed to KDD.tile is the reference
set, not the possibly different set gained by the reported coloring. -/
theorem tile_output {q : ℕ} (hq : 0 < q) (G : ℕ) (C U : Finset R) (sub : C ⊆ U)
    (S : Finset I) (owner : R → I) (angle : I → ℝ) :
    ∃ T ⊆ S, T.card ≤ 2*q*G ∧
      ∀ D ⊆ S, Disjoint T D → D.card ≤ 2*G →
        ∃ t < gridCount q, ∀ x y : I → ℝ,
          ∃ i < gridCount q, ∃ j < gridCount q,
            ∀ (K : Branch I H R) (a : I → Prop) (V : Plan I H R M),
            (∀ z, K.red z → a z) →
            (∀ p, ∃ z, K.hard p z ∧ ¬a z) →
            (∀ r ∈ C, K.near r (owner r) ∧ a (owner r)) →
            (∀ r ∈ C, ¬(owner r ∈ S ∧ dropped q D angle x y t i j (owner r)) →
              K.fixed (owner r) ∨ (¬ K.blue (owner r) ∧
                K.admissible (owner r) ∧ K.keep r (owner r))) →
            Routing X V.test
              (fun p => K.residual p ∧ ∃ u, K.hard p u ∧ K.free u ∧ ¬a u)
              (serve K V a) →
            Routing Y V.reward
              (fun r => K.counted a r ∧ ¬secured K r) (gain K V a) →
            (∀ m, ∃ b, optimal K V U m b) ∧
            ∀ z : M → I → Prop, (∀ m, optimal K V U m (z m)) →
              (∀ p, ∃ u, K.hard p u ∧ ¬ K.color (unionColor V z) u) ∧
              (q-3)*C.card ≤ q*(physicalGain K U (unionColor V z)).card := by
  obtain ⟨T,hT,hn,prot⟩ := KDD.tile (H := H) hq G C S owner angle
  refine ⟨T,hT,hn,?_⟩
  intro D hD hd hd'
  obtain ⟨t,ht,ang⟩ := prot D hD hd hd'
  refine ⟨t,ht,?_⟩
  intro x y
  obtain ⟨i,hi,j,hj,acc⟩ := ang x y
  refine ⟨i,hi,j,hj,?_⟩
  intro K a V placed ok owned safe tests rewards
  obtain ⟨pass,ref⟩ := acc K a (U.filter (K.counted a)) placed ok owned safe
    (fun _ hr h => mem_filter.mpr ⟨sub hr,h⟩)
  obtain ⟨best,report⟩ := combine K V U a pass tests rewards
  refine ⟨best,?_⟩
  intro z hz
  obtain ⟨valid,cmp⟩ := report z hz
  exact ⟨valid,ref.trans (Nat.mul_le_mul_left q cmp)⟩

#print axioms routed
#print axioms optimum_exists
#print axioms split
#print axioms sound
#print axioms combine
#print axioms tile_output
end
end KDD.Combiner
