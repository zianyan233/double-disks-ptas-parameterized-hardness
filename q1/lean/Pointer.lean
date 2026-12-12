import Schedule

/-! Clock-to-state interpretation for a 1-based site pointer with a dummy
at rank 0. Cells can be numbered in increasing column/residue/slot order. -/
namespace KDD
variable {E V : Type*}

def NoSkip [LT V] (touch : V → E → Bool) (vs : List V) : Prop :=
  ∀ v ∈ vs, ∀ u ∈ vs, ∀ w ∈ vs, v < u → u < w → ∀ e, touch v e → ¬touch w e

/-- Shared events between consecutive cells imply the peeling property. -/
theorem consecutive_peels [LT V] {touch : V → E → Bool} {vs : List V}
    (sorted : vs.Pairwise (· < ·)) (ns : NoSkip touch vs) : Peels touch vs := by
  induction vs with
  | nil => exact True.intro
  | cons v vs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    refine ⟨?_,ih rest (fun a ha b hb c hc =>
      ns a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
        c (List.mem_cons_of_mem _ hc))⟩
    cases vs with
    | nil => exact Or.inl (by simp [part])
    | cons u us =>
      refine Or.inr ⟨u,List.mem_cons_self,?_⟩
      intro e hv hs
      obtain ⟨w,hw,ht⟩ := List.any_eq_true.mp hs
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ht
      · have h := ns v List.mem_cons_self u (by simp)
          w (by simp [hw]) (head u List.mem_cons_self)
          ((List.pairwise_cons.mp rest).1 w hw) e hv
        exact (h ht).elim

def Timed (touch : E → Bool) (clock : E → ℕ) (w : List E) :=
  (w.filter touch).Pairwise (fun e e' => clock e ≤ clock e')

theorem earlier {touch : E → Bool} {clock : E → ℕ} {xs ys : List E} {e a : E}
    (h : Timed touch clock (xs ++ e :: ys)) (he : touch e) (ha : touch a)
    (ha' : a ∈ xs) : clock a ≤ clock e := by
  unfold Timed at h
  rw [List.filter_append,List.filter_cons_of_pos he,List.pairwise_append] at h
  exact h.2.2 a (List.mem_filter.mpr ⟨ha',ha⟩) e List.mem_cons_self

theorem later {touch : E → Bool} {clock : E → ℕ} {xs ys : List E} {e a : E}
    (h : Timed touch clock (xs ++ e :: ys)) (he : touch e) (ha : touch a)
    (ha' : a ∈ ys) : clock e ≤ clock a := by
  unfold Timed at h
  rw [List.filter_append,List.filter_cons_of_pos he,List.pairwise_append] at h
  exact (List.pairwise_cons.mp h.2.1).1 a (List.mem_filter.mpr ⟨ha',ha⟩)

/-- Immediately before a query of clock 2k+1 precisely ranks 1 through k
have advanced. This applies to both projections at the same global split. -/
theorem pointer {touch : E → Bool} {clock : E → ℕ} {xs ys : List E} {e : E}
    (adv : ℕ → E) (m k : ℕ) (h : Timed touch clock (xs ++ e :: ys))
    (he : touch e) (hk : clock e = 2*k+1)
    (steps : ∀ j, 1 ≤ j → j ≤ m →
      touch (adv j) ∧ clock (adv j) = 2*j ∧ adv j ∈ xs ++ e :: ys) :
    ∀ j, 1 ≤ j → j ≤ m →
      (adv j ∈ xs ↔ j ≤ k) ∧ (adv j ∈ ys ↔ k < j) := by
  intro j hj hm
  obtain ⟨ha,hta,hm'⟩ := steps j hj hm
  have f (hmem : adv j ∈ xs) : j ≤ k := by
    have := earlier h he ha hmem
    omega
  have g (hmem : adv j ∈ ys) : k < j := by
    have := later h he ha hmem
    omega
  have hne : adv j ≠ e := by intro e'; rw [e'] at hta; omega
  simp only [List.mem_append,List.mem_cons,hne,false_or] at hm'
  exact ⟨⟨f,fun h' => hm'.resolve_right (fun h'' => (g h'').not_ge h')⟩,
    ⟨g,fun h' => hm'.resolve_left (fun h'' => h'.not_ge (f h''))⟩⟩

theorem restrict_again {p q : E → Bool} {w : List E}
    (h : ∀ e ∈ w, p e → q e) :
    (w.filter q).filter p = w.filter p := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases b : p e
  · simp [b,h e he b]
  · simp [b]

/-- For every coloring, give each site advance clock 2j and every incident
query clock 2k+1 at its local witness rank k. A single permutation processes
all events exactly once, in every incident list order, with the correct
pointer at each endpoint of each query. -/
theorem path_schedule [LT V] {raw : List E} {touch : V → E → Bool}
    {clock : V → E → ℕ} (vs : List V) (adv : V → ℕ → E) (m : V → ℕ)
    (hd : raw.Nodup) (h : Shared raw touch clock)
    (sorted : vs.Pairwise (· < ·)) (ns : NoSkip touch vs)
    (cover : ∀ e ∈ raw, ∃ v ∈ vs, touch v e)
    (steps : ∀ v ∈ vs, ∀ j, 1 ≤ j → j ≤ m v →
      touch v (adv v j) ∧ clock v (adv v j) = 2*j ∧ adv v j ∈ raw) :
    ∃ w : List E, w.Perm raw ∧ w.Nodup ∧ ∀ v ∈ vs,
      Timed (touch v) (clock v) w ∧
      (∀ p : E → Bool, (∀ e ∈ raw, p e → touch v e) →
        (raw.filter p).Pairwise (fun e e' => clock v e ≤ clock v e') →
        w.filter p = raw.filter p) ∧
      ∀ xs e ys k, w = xs ++ e :: ys → touch v e → clock v e = 2*k+1 →
        ∀ j, 1 ≤ j → j ≤ m v →
          (adv v j ∈ xs ↔ j ≤ k) ∧ (adv v j ∈ ys ↔ k < j) := by
  obtain ⟨w,wp,hw⟩ := schedule hd h vs (consecutive_peels sorted ns) cover
  refine ⟨w,wp,wp.symm.nodup hd,?_⟩
  intro v hv
  obtain ⟨ordered,keep⟩ := hw v hv
  refine ⟨ordered,?_,?_⟩
  · intro p hp hr
    have rw₁ := restrict_again (w := w) (p := p) (q := touch v)
      (fun e he => hp e (wp.mem_iff.mp he))
    have rw₂ := restrict_again hp
    rw [← rw₁,← rw₂]
    exact keep p (rw₂.symm ▸ hr)
  · intro xs e ys k e' he hk
    subst w
    apply pointer (adv v) (m v) k ordered he hk
    intro j hj hm
    obtain ⟨ha,ha',hm'⟩ := steps v hv j hj hm
    exact ⟨ha,ha',wp.mem_iff.mpr hm'⟩

#print axioms consecutive_peels
#print axioms earlier
#print axioms later
#print axioms pointer
#print axioms restrict_again
#print axioms path_schedule
end KDD
