import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

/-! Interleaving local cell clocks in a forest. Event identifiers are
globally unique; projection to the events incident with each cell must
recover its whole schedule. No enumeration of common global orderings
is required by the DP. -/
namespace KDD
variable {E V : Type*}

/-- Glue two event orders which agree on their common projection. -/
theorem weave (p q : E → Bool) (xs ys : List E)
    (hx : ∀ e ∈ xs, p e) (hy : ∀ e ∈ ys, q e)
    (agree : xs.filter q = ys.filter p) :
    ∃ w : List E, w.filter p = xs ∧ w.filter q = ys ∧
      ∀ e ∈ w, p e = true ∨ q e = true := by
  induction xs generalizing ys with
  | nil =>
    exact ⟨ys, agree.symm, List.filter_eq_self.mpr hy, fun e he => Or.inr (hy e he)⟩
  | cons x xs ih =>
    have px := hx x List.mem_cons_self
    have pxs := fun e (he : e ∈ xs) => hx e (List.mem_cons_of_mem _ he)
    by_cases qx : q x = true
    · rw [List.filter_cons_of_pos qx] at agree
      induction ys with
      | nil => simp at agree
      | cons y ys iy =>
        have qy := hy y List.mem_cons_self
        have qys := fun e (he : e ∈ ys) => hy e (List.mem_cons_of_mem _ he)
        by_cases py : p y = true
        · rw [List.filter_cons_of_pos py, List.cons.injEq] at agree
          obtain ⟨rfl,eq⟩ := agree
          obtain ⟨w,wp,wq,hw⟩ := ih ys pxs qys eq
          refine ⟨x :: w,by simp [px,wp],by simp [qx,wq],?_⟩
          simp only [List.forall_mem_cons]
          exact ⟨Or.inl px,hw⟩
        · rw [List.filter_cons_of_neg py] at agree
          obtain ⟨w,wp,wq,hw⟩ := iy qys agree
          refine ⟨y :: w,by simp [py,wp],by simp [qy,wq],?_⟩
          simp only [List.forall_mem_cons]
          exact ⟨Or.inr qy,hw⟩
    · rw [List.filter_cons_of_neg qx] at agree
      obtain ⟨w,wp,wq,hw⟩ := ih ys pxs hy agree
      refine ⟨x :: w,by simp [px,wp],by simp [qx,wq],?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl px,hw⟩

theorem weave_nodup {p q : E → Bool} {w : List E}
    (hp : (w.filter p).Nodup) (hq : (w.filter q).Nodup)
    (hw : ∀ e ∈ w, p e = true ∨ q e = true) : w.Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons e w ih =>
    obtain ⟨h,hw'⟩ := List.forall_mem_cons.mp hw
    have proj {f : E → Bool} (u : ((e :: w).filter f).Nodup) :
        (w.filter f).Nodup ∧ (f e → e ∉ w) := by
      by_cases fe : f e
      · rw [List.filter_cons_of_pos fe, List.nodup_cons] at u
        exact ⟨u.2,fun _ he => u.1 (List.mem_filter.mpr ⟨he,fe⟩)⟩
      · rw [List.filter_cons_of_neg fe] at u
        exact ⟨u,fun hf => (fe hf).elim⟩
    exact List.Nodup.cons (h.elim (proj hp).2 (proj hq).2)
      (ih (proj hp).1 (proj hq).1 hw')

def byClock (f : E → ℕ) (u v : E) : Bool := decide (f u ≤ f v)

theorem clock_trans (f : E → ℕ) (u v w : E) :
    byClock f u v → byClock f v w → byClock f u w := by
  simpa only [byClock,decide_eq_true_eq] using
    (show f u ≤ f v → f v ≤ f w → f u ≤ f w from le_trans)

theorem clock_total (f : E → ℕ) (u v : E) :
    (byClock f u v || byClock f v u) = true := by
  simpa only [Bool.or_eq_true,byClock,decide_eq_true_eq] using le_total (f u) (f v)

/-- Stable sorting a cell by its clock cannot reorder any list for
which its witness ranks were already nondecreasing. -/
theorem stable_projection (f : E → ℕ) (p : E → Bool) (xs : List E)
    (h : (xs.filter p).Pairwise (fun u v => f u ≤ f v)) :
    (xs.mergeSort (byClock f)).filter p = xs.filter p := by
  have h' : (xs.filter p).Pairwise (fun u v => byClock f u v) := by
    simpa only [byClock,decide_eq_true_eq] using h
  have hk := List.sublist_mergeSort (clock_trans f) (clock_total f) h'
    (List.filter_sublist (l := xs) (p := p))
  have hk' := hk.filter p
  rw [List.filter_eq_self.mpr
    (show ∀ e ∈ xs.filter p, p e from fun e he => (List.mem_filter.mp he).2)] at hk'
  exact (hk'.eq_of_length ((List.mergeSort_perm xs _).filter p).length_eq.symm).symm

/-- A cell sees its subsequence, sorted stably by advance/query clock. -/
def row (raw : List E) (touch : V → E → Bool) (clock : V → E → ℕ) (v : V) :=
  (raw.filter (touch v)).mergeSort (byClock (clock v))

def part (touch : V → E → Bool) (vs : List V) (e : E) :=
  vs.any fun v => touch v e

/-- Running-intersection order. In particular, a leaf of a forest can
only share events with its unique remaining neighbor. Isolates are allowed. -/
def Peels (touch : V → E → Bool) : List V → Prop
  | [] => True
  | v :: vs =>
    ((∀ e, touch v e → ¬part touch vs e) ∨
      ∃ u ∈ vs, ∀ e, touch v e → part touch vs e → touch u e) ∧ Peels touch vs

def Shared (raw : List E) (touch : V → E → Bool) (clock : V → E → ℕ) : Prop :=
  ∀ v u, v ≠ u → ((raw.filter (touch v)).filter (touch u)).Pairwise
    (fun e e' => clock v e ≤ clock v e')

theorem agree_rows {raw : List E} {touch : V → E → Bool} {clock : V → E → ℕ}
    (h : Shared raw touch clock) (v u : V) :
    (row raw touch clock v).filter (touch u) =
      (row raw touch clock u).filter (touch v) := by
  by_cases hvu : v = u
  · rw [hvu]
  unfold row
  rw [stable_projection _ _ _ (h v u hvu), stable_projection _ _ _ (h u v (Ne.symm hvu))]
  simp only [List.filter_filter]
  apply List.filter_congr
  exact fun _ _ => Bool.and_comm _ _

theorem part_mem {touch : V → E → Bool} {v : V} {vs : List V} (hv : v ∈ vs)
    {e : E} (he : touch v e) : part touch vs e :=
  List.any_eq_true.mpr ⟨v,hv,he⟩

theorem project_part {touch : V → E → Bool} {v : V} {vs : List V} (hv : v ∈ vs)
    (w : List E) : (w.filter (part touch vs)).filter (touch v) = w.filter (touch v) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases he : touch v e = true
  · simp [he,part_mem hv he]
  · simp [he]

theorem splice {raw : List E} {p q : E → Bool} {xs ys : List E}
    (h : raw.Nodup)
    (hx : xs.Perm (raw.filter p)) (hy : ys.Perm (raw.filter q))
    (agree : xs.filter q = ys.filter p) :
    ∃ w : List E, w.Perm (raw.filter fun e => p e || q e) ∧
      w.filter p = xs ∧ w.filter q = ys := by
  obtain ⟨w,wp,wq,hw⟩ := weave p q xs ys
    (fun _ he => (List.mem_filter.mp (hx.mem_iff.mp he)).2)
    (fun _ he => (List.mem_filter.mp (hy.mem_iff.mp he)).2) agree
  have hn := weave_nodup (p := p) (q := q) (w := w)
    (wp ▸ hx.symm.nodup (h.filter p)) (wq ▸ hy.symm.nodup (h.filter q)) hw
  refine ⟨w,(List.perm_ext_iff_of_nodup hn (h.filter _)).mpr ?_,wp,wq⟩
  intro e
  have hp : e ∈ w ∧ p e = true ↔ e ∈ raw ∧ p e = true := by
    simp only [← List.mem_filter,wp,hx.mem_iff]
  have hq : e ∈ w ∧ q e = true ↔ e ∈ raw ∧ q e = true := by
    simp only [← List.mem_filter,wq,hy.mem_iff]
  rw [List.mem_filter,Bool.or_eq_true]
  exact ⟨fun h' => (hw e h').elim
    (fun pe => ⟨(hp.mp ⟨h',pe⟩).1,Or.inl pe⟩) (fun qe => ⟨(hq.mp ⟨h',qe⟩).1,Or.inr qe⟩),
    fun h' => h'.2.elim
      (fun pe => (hp.mpr ⟨h'.1,pe⟩).1) (fun qe => (hq.mpr ⟨h'.1,qe⟩).1)⟩

theorem weave_forest {raw : List E} {touch : V → E → Bool} {clock : V → E → ℕ}
    (hd : raw.Nodup) (h : Shared raw touch clock) (vs : List V) (hf : Peels touch vs) :
    ∃ w : List E, w.Perm (raw.filter (part touch vs)) ∧
      ∀ v ∈ vs, w.filter (touch v) = row raw touch clock v := by
  induction vs with
  | nil => exact ⟨_,List.Perm.refl _,by simp⟩
  | cons v vs ih =>
    obtain ⟨leaf,rest⟩ := hf
    obtain ⟨ys,hy,rows⟩ := ih rest
    let xs := row raw touch clock v
    have hx : xs.Perm (raw.filter (touch v)) := List.mergeSort_perm _ _
    have xm : ∀ e ∈ xs, touch v e :=
      fun _ he => (List.mem_filter.mp (hx.mem_iff.mp he)).2
    have ym : ∀ e ∈ ys, part touch vs e :=
      fun _ he => (List.mem_filter.mp (hy.mem_iff.mp he)).2
    have agree : xs.filter (part touch vs) = ys.filter (touch v) := by
      rcases leaf with isolated|⟨u,hu,only⟩
      · rw [List.filter_eq_nil_iff.mpr (fun e he => isolated e (xm e he)),
          List.filter_eq_nil_iff.mpr (fun e he hv => isolated e hv (ym e he))]
      · have left : xs.filter (part touch vs) = xs.filter (touch u) := by
          apply List.filter_congr
          intro e he
          exact Bool.eq_iff_iff.mpr ⟨only e (xm e he),part_mem hu⟩
        have right : (ys.filter (touch u)).filter (touch v) = ys.filter (touch v) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro e he
          by_cases hv : touch v e
          · simp [hv,only e hv (ym e he)]
          · simp [hv]
        rw [left,← right,rows u hu]
        exact agree_rows h v u
    obtain ⟨w,wh,wp,wq⟩ := splice hd hx hy agree
    refine ⟨w,wh,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact wp
    · rw [← project_part hu w,wq,rows u hu]

/-- Every event occurs exactly once. Every cell sees the stable clock
order, so both endpoints of every shared query process it simultaneously. -/
theorem schedule {raw : List E} {touch : V → E → Bool} {clock : V → E → ℕ}
    (hd : raw.Nodup) (h : Shared raw touch clock) (vs : List V) (hf : Peels touch vs)
    (cover : ∀ e ∈ raw, ∃ v ∈ vs, touch v e) :
    ∃ w : List E, w.Perm raw ∧ ∀ v ∈ vs,
      (w.filter (touch v)).Pairwise (fun e e' => clock v e ≤ clock v e') ∧
      ∀ p : E → Bool, ((raw.filter (touch v)).filter p).Pairwise
        (fun e e' => clock v e ≤ clock v e') →
        (w.filter (touch v)).filter p = (raw.filter (touch v)).filter p := by
  obtain ⟨w,wh,rows⟩ := weave_forest hd h vs hf
  rw [List.filter_eq_self.mpr
    (show ∀ e ∈ raw, part touch vs e from fun e he => List.any_eq_true.mpr (cover e he))] at wh
  refine ⟨w,wh,?_⟩
  intro v hv
  rw [rows v hv,row]
  refine ⟨?_,fun p hp => stable_projection _ p _ hp⟩
  simpa only [byClock,decide_eq_true_eq] using List.pairwise_mergeSort
    (clock_trans (clock v)) (clock_total (clock v)) (raw.filter (touch v))

#print axioms weave
#print axioms weave_nodup
#print axioms clock_trans
#print axioms clock_total
#print axioms stable_projection
#print axioms agree_rows
#print axioms part_mem
#print axioms project_part
#print axioms splice
#print axioms weave_forest
#print axioms schedule
end KDD
