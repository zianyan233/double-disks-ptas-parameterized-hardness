import DiskActivation

namespace UniformDisk.Activation
open Dbl.Force Dbl.Force.Grid Dbl.Force.Network Sentinel
open scoped Classical
noncomputable section
variable {r n : ℕ} {E : ℕ → ℕ → Prop}
abbrev Width (r : ℕ) := 2*r+1
def point (u v : Idx r) : Tile (Width r) := (coord v,coord u)

/-- One cyclic pair of tests per direction, and the exterior clients
on the upper (+ transverse) of each horizontal link and the right-hand
(+ transverse) of each vertical link. No wrap links. -/
def clauses (m : ℕ) (z : Profile (Width r)) : Prop :=
  (∀ T, cyc m (fun b => z (T,b))) ∧
  (∀ a u v : Idx r, rank v = rank u + 1 →
    tests m (z (point a u, 1, false)).1 (z (point a v, 3, true)).1) ∧
  (∀ a u v : Idx r, rank v = rank u + 1 →
    tests m (z (point u a, 0, true)).2 (z (point v a, 2, false)).2)

/-- Interface to the coordinate proof. Slot selection is independent
at this point; no cyclic consistency, sentinel freezing or global
tiling condition is assumed. -/
structure Realizes (I : Carrier (Width r)) (n : ℕ) (E : ℕ → ℕ → Prop) : Prop where
  domains : ∀ u v q, q ∈ I.allowed (point u v) ↔ pairOk n E u v q
  clients : ∀ z, legal I z → (I.feasible (chosen I z) ↔ clauses (r*n) z)

variable {I : Carrier (Width r)}
theorem hits (T : Tile (Width r)) : ∃ u v, point u v = T :=
  ⟨index T.2,index T.1,by simp [point]⟩

theorem bounded (g : Realizes I n E) {z : Profile (Width r)}
    (l : legal I z) (T : Tile (Width r)) (b : Slot) :
    valid (r*n) (z (T,b)) := by
  obtain ⟨u,v,rfl⟩ := hits T
  have h := (g.domains u v _).mp (l (point u v,b))
  exact ⟨h.1.1,h.1.2.1,h.2.1.1,h.2.1.2.1⟩

theorem decode (g : Realizes I n E) : I.yes ↔ tiles n r E := by
  rw [profile_iff,pairs_iff]
  constructor
  · rintro ⟨z,h,f⟩
    obtain ⟨cy,hor,ver⟩ := (g.clients z h).mp f
    have eq (T) (b : Slot) : z (T,b) = z (T,0,false) :=
      Activation.freeze (bounded g h T) (cy T) b
    refine ⟨fun u v => z (point u v,0,false),
      fun u v => (g.domains u v _).mp (h (point u v,0,false)),?_,?_⟩
    · intro a u v step
      have t := hor a u v step
      rw [eq _ (1,false),eq _ (3,true)] at t
      exact (tests_iff (bounded g h (point a v) (0,false)).2.1).mp t
    · intro a u v step
      have t := ver a u v step
      rw [eq _ (0,true),eq _ (2,false)] at t
      exact (tests_iff (bounded g h (point v a) (0,false)).2.2.2).mp t
  · rintro ⟨f,l,hor,ver⟩
    let z : Profile (Width r) := fun b => f (index b.1.2) (index b.1.1)
    have e (u v : Idx r) (b : Slot) : z (point u v,b) = f u v := by
      simp [z,point]
    have h : legal I z := by
      rintro ⟨T,b⟩
      obtain ⟨u,v,rfl⟩ := hits T
      change z (point u v,b) ∈ I.allowed (point u v)
      rw [e]
      exact (g.domains u v _).mpr (l u v)
    refine ⟨z,h,(g.clients z h).mpr ⟨?_,?_,?_⟩⟩
    · intro T d
      have t : tests ((r*n)^2) (tag (r*n) (z (T,0,false))) (tag (r*n) (z (T,0,false))) :=
        (tests_iff (tag_bound (bounded g h T (0,false))).2).mpr le_rfl
      exact ⟨t,t⟩
    · intro a u v step
      rw [e _ _ (1,false),e _ _ (3,true)]
      exact (tests_iff (l a v).1.2.1).mpr (hor a u v step)
    · intro a u v step
      rw [e _ _ (0,true),e _ _ (2,false)]
      exact (tests_iff (l v a).2.1.2.1).mpr (ver a u v step)

theorem source_iff (g : Realizes I n E) (p : 1 ≤ r) (q : 1 ≤ n) :
    I.yes ↔ clique n r E :=
  (decode g).trans (grid_iff_clique p q)

theorem uniform (g : Realizes I n E) (p : 1 ≤ r) (q : 1 ≤ n)
    (probe : ℕ → Option ℕ) (f : ℕ → ℕ) (N c : ℕ)
    (accurate : ∀ t v, probe t = some v → ∃ S, I.optimal S ∧ I.gain S = v)
    (finish : ∀ t, f I.kmin * N^c ≤ t → ∃ v, probe t = some v) :
    Clock.answer I.base (probe (Clock.deadline f (10 * (2*r+2)^2) N c)) = true ↔
      clique n r E :=
  Layout.unknown_minimum I _ (source_iff g p q) probe f N c accurate finish

#print axioms decode
#print axioms source_iff
#print axioms uniform
end
end UniformDisk.Activation
