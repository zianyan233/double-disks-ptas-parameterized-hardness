import Shift

/-! Weight and multiplicative accounting. All counts refer to labels, so
each charged reward is assigned to a single winning site before dropping. -/
namespace KDD.Shift
open Finset
noncomputable section
open scoped Classical
variable {I : Type*}

/-- Protect up to k largest weights, using all sites if fewer than k.
The comparison is non-strict: ties may be broken arbitrarily. -/
theorem top_exists (S : Finset I) (w : I → ℕ) (k : ℕ) :
    ∃ T ⊆ S, T.card ≤ k ∧
      ∀ x ∈ S, x ∉ T → T.card = k ∧ ∀ y ∈ T, w x ≤ w y := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,empty_subset _,by simp⟩
    obtain ⟨a,ha,hmax⟩ := S.exists_max_image w h
    obtain ⟨U,hU,sz,best⟩ := ih (S.erase a)
    have h₁ : U ⊆ S := hU.trans (erase_subset _ _)
    have h₂ : a ∉ U := fun hx => notMem_erase a S (hU hx)
    refine ⟨insert a U,insert_subset ha h₁,?_,?_⟩
    · rw [card_insert_of_notMem h₂]
      omega
    intro x hx ht
    obtain ⟨hne,hu⟩ := not_or.mp (mt mem_insert.mpr ht)
    obtain ⟨he,hb⟩ := best x (mem_erase.mpr ⟨hne,hx⟩) hu
    refine ⟨by rw [card_insert_of_notMem h₂,he],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hmax _ hx
    · exact hb y hy

/-- Protecting 2qG sites controls the loss of *any* at most 2G other
sites, including both extremes of every residual directional group. -/
theorem cheap_guards (S : Finset I) (w : I → ℕ) (q G : ℕ) :
    ∃ T ⊆ S, T.card ≤ 2*q*G ∧
      ∀ D ⊆ S, Disjoint T D → D.card ≤ 2*G →
        q * ∑ x ∈ D, w x ≤ ∑ x ∈ S, w x := by
  obtain ⟨T,hT,sz,hheavy⟩ := top_exists S w (2*q*G)
  refine ⟨T,hT,sz,?_⟩
  intro D hD hdis hcard
  rcases D.eq_empty_or_nonempty with rfl|hne
  · simp
  have pos : 0 < 2*G := (card_pos.mpr hne).trans_le hcard
  have bound : ∀ x ∈ D, (2*G)*(q*w x) ≤ ∑ y ∈ S, w y := by
    intro x hx
    obtain ⟨hsize,hmax⟩ := hheavy x (hD hx) (fun ht => disjoint_left.mp hdis ht hx)
    calc
      (2*G)*(q*w x) = T.card * w x := by rw [hsize]; ring
      _ = ∑ _y ∈ T, w x := by simp
      _ ≤ ∑ y ∈ T, w y := sum_le_sum hmax
      _ ≤ ∑ y ∈ S, w y := sum_le_sum_of_subset_of_nonneg hT (by intros; omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    (2*G)*(q*∑ x ∈ D, w x) = ∑ x ∈ D, (2*G)*(q*w x) := by rw [mul_sum,mul_sum]
    _ ≤ ∑ _x ∈ D, ∑ y ∈ S, w y := sum_le_sum bound
    _ = D.card * ∑ y ∈ S, w y := by simp
    _ ≤ 2*G * ∑ y ∈ S, w y := Nat.mul_le_mul_right _ hcard

/-- Two extremes per directional group suffice for the cardinality budget;
coincident choices may be made once. -/
theorem guard_count {B : Type*} (groups : Finset B) (ends : B → Finset I) {G : ℕ}
    (hg : groups.card ≤ G) (he : ∀ b ∈ groups, (ends b).card ≤ 2) :
    (groups.biUnion ends).card ≤ 2 * G := by
  calc
    _ ≤ ∑ b ∈ groups, (ends b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ groups, 2 := sum_le_sum he
    _ = groups.card * 2 := by simp
    _ ≤ 2 * G := by omega

variable {R : Type*}

/-- Charge each reward to one reference site. Sites outside S may be fixed
or have their rewards guaranteed separately. -/
def weight [DecidableEq I] (C : Finset R) (owner : R → I) (i : I) : ℕ :=
  (C.filter (fun r => owner r = i)).card

theorem weight_le [DecidableEq I] (C : Finset R) (S : Finset I) (owner : R → I) :
    ∑ i ∈ S, weight C owner i ≤ C.card := by
  unfold weight
  rw [sum_card_fiberwise_eq_card_filter C S owner]
  exact card_filter_le _ _

theorem loss_clients [DecidableEq I] (C : Finset R) (S : Finset I) (owner : R → I) (bad : I → Prop) :
    loss S (weight C owner) bad =
      (C.filter (fun r => owner r ∈ S ∧ bad (owner r))).card := by
  unfold loss weight
  rw [← sum_filter, sum_card_fiberwise_eq_card_filter C _ owner]
  simp only [mem_filter]

theorem kept {q d : ℕ} {C covered : Finset R} {bad : R → Prop}
    (charges : ∀ r ∈ C, r ∉ covered → bad r)
    (bound : q * (C.filter bad).card ≤ d * C.card) :
    (q-d)*C.card ≤ q*covered.card := by
  have sub : C ⊆ covered ∪ C.filter bad := by
    intro r hr
    by_cases hc : r ∈ covered
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,charges r hr hc⟩)
  have h := Nat.mul_le_mul_left q ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.mul_add] at h
  rw [Nat.sub_mul]
  omega

theorem outer_charge {q : ℕ} (hq : 0 < q) (C : Finset R) (x y : R → ℝ) :
    ∃ i < 12*q, ∃ j < 12*q, ∀ covered : Finset R,
      (∀ r ∈ C, r ∉ covered → strip (12*q) (x r) i ∨ strip (12*q) (y r) j) →
      (q-1)*C.card ≤ q*covered.card := by
  obtain ⟨i,hi,j,hj,h⟩ := outer_shift hq C (fun _ => 1) x y
  refine ⟨i,hi,j,hj,fun covered charge => kept charge ?_⟩
  simp only [loss,sum_boole,Nat.cast_id,sum_const,smul_eq_mul,mul_one,one_mul] at h ⊢
  apply le_trans _ h
  exact Nat.mul_le_mul_left _ (card_le_card (by intro t ht; simpa only [mem_filter] using ht))

def dropped (q : ℕ) (D : Finset I) (angle x y : I → ℝ) (a i j : ℕ) (t : I) :=
  t ∈ D ∨ angular q (angle t) a ∨ lattice q (x t) i ∨ lattice q (y t) j

/-- Shifts are chosen in the order in which their coordinates become
known: the lattice frame may depend on the realized angular shift. The
guard and boundary losses may overlap. -/
theorem local_choice {q : ℕ} (hq : 0 < q) (G : ℕ) (S : Finset I)
    (w : I → ℕ) (angle : I → ℝ) :
    ∃ T ⊆ S, T.card ≤ 2*q*G ∧
      ∀ D ⊆ S, Disjoint T D → D.card ≤ 2*G →
        ∃ a < gridCount q, ∀ x y : I → ℝ,
          ∃ i < gridCount q, ∃ j < gridCount q,
            q * loss S w (dropped q D angle x y a i j) ≤ 3 * ∑ t ∈ S, w t := by
  obtain ⟨T,hT,sz,guards⟩ := cheap_guards S w q G
  refine ⟨T,hT,sz,?_⟩
  intro D hD dis count
  have hl : q * loss S w (fun t => t ∈ D) ≤ ∑ t ∈ S, w t := by
    have eq : S.filter (fun t => t ∈ D) = D := by
      ext t
      exact mem_filter.trans ⟨And.right, fun h => ⟨hD h,h⟩⟩
    apply le_trans _ (guards D hD dis count)
    apply Nat.mul_le_mul_left
    rw [← eq]
    apply le_of_eq
    unfold loss
    rw [sum_filter]
    apply sum_congr rfl
    intro t hs
    by_cases ht : t ∈ D <;> simp [ht,hs]
  obtain ⟨a,ha,ha'⟩ := angle_shift hq S w angle
  refine ⟨a,ha,?_⟩
  intro x y
  obtain ⟨i,hi,j,hj,hij⟩ := lattice_shift hq S w x y
  refine ⟨i,hi,j,hj,?_⟩
  have h₁ := union_loss S w (fun t => t ∈ D)
    (fun t => angular q (angle t) a ∨ lattice q (x t) i ∨ lattice q (y t) j)
  have h₂ := union_loss S w (fun t => angular q (angle t) a)
    (fun t => lattice q (x t) i ∨ lattice q (y t) j)
  apply le_trans (Nat.mul_le_mul_left q (h₁.trans (Nat.add_le_add_left h₂ _)))
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem local_charge {q : ℕ} (hq : 0 < q) (G : ℕ) (C : Finset R) (S : Finset I)
    (owner : R → I) (angle : I → ℝ) :
    ∃ T ⊆ S, T.card ≤ 2*q*G ∧
      ∀ D ⊆ S, Disjoint T D → D.card ≤ 2*G →
        ∃ a < gridCount q, ∀ x y : I → ℝ,
          ∃ i < gridCount q, ∃ j < gridCount q, ∀ covered : Finset R,
            (∀ r ∈ C, r ∉ covered →
              owner r ∈ S ∧ dropped q D angle x y a i j (owner r)) →
            (q-3)*C.card ≤ q*covered.card := by
  obtain ⟨T,hT,sz,h⟩ := local_choice hq G S (weight C owner) angle
  refine ⟨T,hT,sz,?_⟩
  intro D hD hd hc
  obtain ⟨a,ha,h'⟩ := h D hD hd hc
  refine ⟨a,ha,?_⟩
  intro x y
  obtain ⟨i,hi,j,hj,hh⟩ := h' x y
  rw [loss_clients] at hh
  refine ⟨i,hi,j,hj,fun _ hmiss => kept hmiss ?_⟩
  apply le_trans _ (hh.trans (Nat.mul_le_mul_left 3 (weight_le C S owner)))
  exact Nat.mul_le_mul_left _ (card_le_card (by intro t ht; simpa only [mem_filter] using ht))

/-- Add the independent tile guarantees, and compose once with the
outer shift. No product over the number of tiles occurs. -/
theorem aggregate {q opt reported : ℕ} (hq : 5 ≤ q)
    (tiles : Finset I) (W A : I → ℕ)
    (outer : (q-1)*opt ≤ q*∑ t ∈ tiles, W t)
    (inner : ∀ t ∈ tiles, (q-3)*W t ≤ q*A t)
    (actual : ∑ t ∈ tiles, A t ≤ reported) :
    (q-4)*opt ≤ q * reported := by
  have fact : q * (q-4) ≤ (q-3)*(q-1) := by
    obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le hq
    rw [e,show 5+b-4 = 1+b by omega,show 5+b-3 = 2+b by omega,show 5+b-1 = 4+b by omega]
    nlinarith
  have localSum := sum_le_sum inner
  rw [← mul_sum,← mul_sum] at localSum
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
  calc
    q * ((q-4)*opt) = q*(q-4)*opt := (Nat.mul_assoc _ _ _).symm
    _ ≤ (q-3)*(q-1)*opt := Nat.mul_le_mul_right _ fact
    _ = (q-3)*((q-1)*opt) := Nat.mul_assoc _ _ _
    _ ≤ (q-3)*(q*∑ t ∈ tiles, W t) := Nat.mul_le_mul_left _ outer
    _ = q*((q-3)*∑ t ∈ tiles, W t) := Nat.mul_left_comm _ _ _
    _ ≤ q*(q*∑ t ∈ tiles, A t) := Nat.mul_le_mul_left _ localSum
    _ ≤ q*(q*reported) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ actual)

/-- Convert the cleared-denominator statement to both standard PTAS
conventions. The two q thresholds are intentionally distinct. -/
theorem factors {q opt reported : ℕ} (hq : 5 ≤ q)
    (h : (q-4)*opt ≤ q * reported) {ε : ℝ} (he : 0 < ε) :
    (4 / ε ≤ (q:ℝ) → (1-ε)*opt ≤ (reported:ℝ)) ∧
    (4 * (1+ε) / ε ≤ (q:ℝ) → (opt:ℝ) ≤ (1+ε)*reported) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr : ((q:ℝ)-4)*opt ≤ (q:ℝ)*reported := by
    have hh : (↑(q-4:ℕ):ℝ)*opt ≤ (q:ℝ)*reported := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 4 ≤ q)] at hh
    norm_num at hh
    exact hh
  constructor
  · intro h₁
    have e := (div_le_iff₀ he).mp h₁
    apply le_of_mul_le_mul_left _ hq'
    linarith only [hr,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) opt)]
  · intro h₂
    have e := (div_le_iff₀ he).mp h₂
    apply le_of_mul_le_mul_left _ hq'
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+ε by linarith),
      mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) opt)]

#print axioms top_exists
#print axioms cheap_guards
#print axioms guard_count
#print axioms weight_le
#print axioms loss_clients
#print axioms kept
#print axioms outer_charge
#print axioms local_choice
#print axioms local_charge
#print axioms aggregate
#print axioms factors
end
end KDD.Shift
