import Contract
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! A query needs only two ranks per transverse pair of signed channels.
Equalities are genuine choices, not infinitesimal perturbations. -/
namespace KDD.Cross
open Finset
noncomputable section

inductive Side
  | before
  | atCut
  | after
  deriving DecidableEq
open Side

def cmp (a t : ℝ) : Side := if a < t then before else if t < a then after else atCut

def describes (a t : ℝ) : Side → Prop
  | before => a < t
  | atCut => a = t
  | after => t < a

theorem description (a t : ℝ) : describes a t (cmp a t) := by
  unfold cmp
  split
  · assumption
  · split
    · assumption
    · change a = t
      linarith

abbrev Cut (ι : Type*) := Option (ι × Bool)

variable {ι : Type*}

/-- None = below every datum, some (i,false) = exactly at datum i,
some (i,true) = immediately after datum i. -/
def read (z : ι → ℝ) (i : ι) : Cut ι → Side
  | none => after
  | some (j,false) => cmp (z i) (z j)
  | some (j,true) => if z i ≤ z j then before else after

theorem rank_exists [Fintype ι] (z : ι → ℝ) (t : ℝ) :
    ∃ c : Cut ι, ∀ i, read z i c = cmp (z i) t := by
  classical
  by_cases eq : ∃ i, z i = t
  · obtain ⟨i,rfl⟩ := eq
    exact ⟨some (i,false),fun _ => rfl⟩
  push Not at eq
  let S := univ.filter fun j => z j < t
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,best⟩ := exists_max_image S z h
    have jt := (mem_filter.mp hj).2
    refine ⟨some (j,true),fun i => ?_⟩
    by_cases it : z i < t
    · have le := best i (mem_filter.mpr ⟨mem_univ _,it⟩)
      simp [read,cmp,it,le]
    · have gt : t < z i := lt_of_le_of_ne (le_of_not_gt it) (eq i).symm
      have n : ¬ z i ≤ z j := not_le_of_gt (jt.trans gt)
      simp [read,cmp,it,gt,n]
  · refine ⟨none,fun i => ?_⟩
    have it : ¬ z i < t := fun a => h ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    have gt : t < z i := lt_of_le_of_ne (le_of_not_gt it) (eq i).symm
    simp [read,cmp,it,gt]

theorem higher {f : ℝ → ℝ} (h : Shrinks f) {x u y v : ℝ}
    (uv : v=f u) (gt : v < y) (dx : |x-u| ≤ y-v) : f x < y := by
  by_cases same : x=u
  · rw [same,←uv]
    exact gt
  have a := (abs_lt.mp (h x u same)).2
  linarith

theorem lower_side {f : ℝ → ℝ} (h : Shrinks f) {x u y v : ℝ}
    (uv : v=f u) (gt : y < v) (dx : |x-u| ≤ v-y) : y < f x := by
  by_cases same : x=u
  · rw [same,←uv]
    exact gt
  have a := (abs_lt.mp (h x u same)).1
  linarith

inductive Determined
  | vertical (which : Side)
  | horizontal (which : Side)

/-- The two input signs refer to x+y and x-y, respectively. -/
def assign : Side → Side → Determined
  | atCut,atCut => .vertical atCut
  | before,before => .horizontal before
  | after,after => .horizontal after
  | before,_ | atCut,after => .vertical before
  | _,_ => .vertical after

def correct (x y : ℝ) (f g : ℝ → ℝ) : Determined → Prop
  | .vertical s => describes y (f x) s
  | .horizontal s => describes x (g y) s

theorem determine {f g : ℝ → ℝ} (hf : Shrinks f) (hg : Shrinks g)
    {u v : ℝ} (fv : v=f u) (gu : u=g v) (x y : ℝ) :
    correct x y f g (assign (cmp (x+y) (u+v)) (cmp (x-y) (u-v))) := by
  have H := description (x+y) (u+v)
  have K := description (x-y) (u-v)
  generalize cmp (x+y) (u+v) = a at H ⊢
  generalize cmp (x-y) (u-v) = b at K ⊢
  cases a <;> cases b <;> simp only [describes,assign,correct] at *
  · exact lower_side hg gu (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact lower_side hf fv (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact lower_side hf fv (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact higher hf fv (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · have xeq : x = u := by linarith
    rw [xeq]; linarith
  · exact lower_side hf fv (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact higher hf fv (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact higher hf fv (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact higher hg gu (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- One of the two statuses is certified simultaneously for every query
by a pair of finite cuts; no actual fixed-point value is an algorithm input. -/
theorem rank_pair [Fintype ι] (x y : ι → ℝ)
    {f g : ℝ → ℝ} (hf : Shrinks f) (hg : Shrinks g)
    (bounded : ∃ a b, ∀ z, a ≤ g z ∧ g z ≤ b) :
    ∃ c d : Cut ι, ∀ i, correct (x i) (y i) f g
      (assign (read (fun j => x j+y j) i c) (read (fun j => x j-y j) i d)) := by
  obtain ⟨u,v,uv,vu⟩ := crossing hf hg bounded
  obtain ⟨c,a⟩ := rank_exists (fun j => x j + y j) (u+v)
  obtain ⟨d,b⟩ := rank_exists (fun j => x j - y j) (u-v)
  refine ⟨c,d,fun i => ?_⟩
  rw [a,b]
  exact determine hf hg uv vu _ _

variable {C M : Type*}

def pick (status : C → Option Bool) (c : C) : Prop :=
  status c = some true ∨ ((∀ d, status d ≠ some true) ∧ status c = none)

/-- We keep a channel with a known hit, or else any still-undetermined
channel. Unresolved channels must be in the same mode unless a hit is
already known. -/
theorem decouple (mode : C → M) (hits : C → Prop) (status : C → Option Bool)
    (sound : ∀ c v, status c = some v → (hits c ↔ v = true))
    (pair : ∀ c d, mode c ≠ mode d → status c ≠ none ∨ status d ≠ none) :
    ((∀ c, status c = some false) ∧ ¬∃ c, hits c) ∨
    ((∃ c, pick status c) ∧ ∀ c, pick status c →
      ((∃ d, hits d) ↔ ∃ d, mode d = mode c ∧ hits d)) := by
  classical
  by_cases yes : ∃ c, status c = some true
  · obtain ⟨c,h⟩ := yes
    refine Or.inr ⟨⟨c,Or.inl h⟩,?_⟩
    intro d sel
    have z := sel.resolve_right (fun e => e.1 c h)
    exact ⟨fun _ => ⟨d,rfl,(sound d true z).mpr rfl⟩,
      fun ⟨x,_,hx⟩ => ⟨x,hx⟩⟩
  push Not at yes
  have h (c : C) (p : hits c) : status c = none := by
    cases z : status c with
    | none => rfl
    | some b =>
      have t := (sound c b z).mp p
      subst b
      exact (yes c z).elim
  by_cases un : ∃ c, status c = none
  · obtain ⟨c,hc⟩ := un
    refine Or.inr ⟨⟨c,Or.inr ⟨yes,hc⟩⟩,?_⟩
    intro d sel
    have z := (sel.resolve_left (yes d)).2
    refine ⟨fun ⟨x,hx⟩ => ⟨x,?_,hx⟩,fun ⟨x,_,hx⟩ => ⟨x,hx⟩⟩
    by_contra ne
    exact (pair x d ne).elim (fun no => no (h x hx)) (fun no => no z)
  · left
    refine ⟨fun c => ?_,fun ⟨c,t⟩ => un ⟨c,h c t⟩⟩
    cases z : status c with
    | none => exact (un ⟨c,z⟩).elim
    | some b =>
      cases b with
      | true => exact (yes c z).elim
      | false => rfl

#print axioms description
#print axioms rank_exists
#print axioms determine
#print axioms rank_pair
#print axioms decouple
end
end KDD.Cross
