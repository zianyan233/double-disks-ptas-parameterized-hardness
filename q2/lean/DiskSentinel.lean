import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A parameter-r Clique instance as a non-wrapping (2r+2)-square
monotone tiling. Rows and columns share the same ordered index type.
Variables A(row,col) and B(col,row) are the two coordinates of the
selected tile. Sentinel equalities constrain a single tile only. -/
namespace UniformDisk.Sentinel
variable {r n : ℕ}

inductive Idx (r : ℕ)
  | first
  | main (i : Fin r)
  | aux (i : Fin r)
  | last
deriving DecidableEq
open Idx

def rank : Idx r → ℕ
  | first => 0
  | main i => 2*i.val+1
  | aux i => 2*i.val+2
  | last => 2*r+1

theorem bound (x : Idx r) : rank x ≤ 2*r + 1 := by
  cases x <;> simp only [rank] <;> omega

theorem rank_inj {x y : Idx r} (h : rank x = rank y) : x = y := by
  cases x <;> cases y <;> simp only [rank] at h <;> first | rfl | omega |
    (congr 1; exact Fin.ext (by omega))

theorem full (z : ℕ) (h : z ≤ 2*r+1) : ∃ x : Idx r, rank x = z := by
  by_cases p : z=0
  · exact ⟨first,p.symm⟩
  by_cases q : z=2*r+1
  · exact ⟨last,q.symm⟩
  let i : Fin r := ⟨(z-1)/2,by omega⟩
  by_cases a : z%2=1
  · exact ⟨main i,by simp only [rank,i];omega⟩
  · exact ⟨aux i,by simp only [rank,i];omega⟩

abbrev Grid (r : ℕ) := Idx r → Idx r → ℕ
def step (A : Grid r) := ∀ u p q, rank q = rank p + 1 → A u p ≤ A u q

theorem mono {A : Grid r} (h : step A) (u : Idx r) {p q : Idx r}
    (le : rank p ≤ rank q) : A u p ≤ A u q := by
  generalize eq : rank q = m at *
  induction m generalizing q with
  | zero =>
    have e : p = q := rank_inj (by omega)
    exact e ▸ le_rfl
  | succ m ih =>
    by_cases t : rank p = m+1
    · have e : p = q := rank_inj (by omega)
      exact e ▸ le_rfl
    obtain ⟨x,hx⟩ := full (r:=r) m (by have := bound q;omega)
    exact (ih (q:=x) hx (by omega)).trans (h u x q (by omega))

structure Axis (n : ℕ) (A B : Grid r) : Prop where
  localStep : step A
  range : ∀ u v, 1 ≤ A u v ∧ A u v ≤ r*n
  row : ∀ i v, 1 ≤ A (main i) v ∧ A (main i) v ≤ n
  companion : ∀ i v, 1 ≤ A (aux i) v ∧ A (aux i) v ≤ n
  left : ∀ i, B first (main i) = i.val*n + (n+1-A (main i) first)
  leftAux : ∀ i, B first (aux i) = i.val*n + A (aux i) first
  right : ∀ i, B last (main i) = i.val*n + A (main i) last
  rightAux : ∀ i, B last (aux i) = i.val*n + (n+1-A (aux i) last)
  corners : A first first = 1 ∧ A last first = 1 ∧
    A first last = r*n ∧ A last last = r*n

theorem freeze {A B : Grid r} (a : Axis n A B) (b : Axis n B A)
    (i : Fin r) (u : Idx r) : A (main i) u = A (main i) first := by
  have l := b.localStep first (main i) (aux i) (by simp only [rank])
  have r' := b.localStep last (main i) (aux i) (by simp only [rank])
  rw [a.left,a.leftAux] at l
  rw [a.right,a.rightAux] at r'
  have p := mono a.localStep (main i) (p:=first) (q:=u) (Nat.zero_le _)
  have q := mono a.localStep (main i) (p:=u) (q:=last) (bound u)
  have h := mono a.localStep (aux i) (p:=first) (q:=last) (Nat.zero_le _)
  have t := a.row i first
  have w := a.companion i last
  omega

def clique (n r : ℕ) (E : ℕ → ℕ → Prop) : Prop :=
  ∃ f : Fin r → ℕ, (∀ i, 1 ≤ f i ∧ f i ≤ n) ∧
    ∀ i j, i ≠ j → E (f i) (f j)

def tiles (n r : ℕ) (E : ℕ → ℕ → Prop) : Prop :=
  ∃ A B : Grid r, Axis n A B ∧ Axis n B A ∧
    (∀ i, A (main i) (main i) = B (main i) (main i)) ∧
    ∀ i j, i ≠ j → E (A (main i) (main j)) (B (main j) (main i))

theorem recover {E : ℕ → ℕ → Prop} (h : tiles n r E) : clique n r E := by
  obtain ⟨A,B,a,b,s,d⟩ := h
  refine ⟨fun i => A (main i) first,fun i => a.row i first,?_⟩
  intro i j ne
  have p := s j
  rw [freeze a b,freeze b a] at p
  have t := d i j ne
  rw [freeze a b,freeze b a,←p] at t
  exact t

def border (n : ℕ) (f : Fin r → ℕ) : Idx r → ℕ
  | first => 1
  | main i | aux i => i.val*n + f i
  | last => r*n

def mate (n : ℕ) (f : Fin r → ℕ) (i : Fin r) := n+1-f i

def build (n : ℕ) (f : Fin r → ℕ) : Grid r
  | first => border n (mate n f)
  | main i => fun _ => f i
  | aux i => fun _ => mate n f i
  | last => border n f

theorem group_end (i : Fin r) (n : ℕ) : i.val*n + n ≤ r*n := by
  have h := Nat.mul_le_mul_right n (show i.val+1 ≤ r by omega)
  rwa [Nat.add_mul,one_mul] at h

theorem span {f : Fin r → ℕ} (r₀ : 1 ≤ r) (n₀ : 1 ≤ n)
    (h : ∀ i, 1 ≤ f i ∧ f i ≤ n) (u : Idx r) :
    1 ≤ border n f u ∧ border n f u ≤ r*n := by
  have g := Nat.mul_le_mul r₀ n₀
  cases u with
  | first | last => simp only [border]; omega
  | main i | aux i => simp only [border]; have := h i; have := group_end i n; omega

theorem ord {f : Fin r → ℕ} (r₀ : 1 ≤ r) (n₀ : 1 ≤ n)
    (h : ∀ i, 1 ≤ f i ∧ f i ≤ n) (u v : Idx r) (t : rank v = rank u + 1) :
    border n f u ≤ border n f v := by
  have q := span r₀ n₀ h
  have a (i j : Fin r) (l : i.val < j.val) : i.val*n+f i ≤ j.val*n+f j := by
    have z := Nat.mul_le_mul_right n (show i.val+1 ≤ j.val by omega)
    rw [Nat.add_mul,one_mul] at z
    have := h i
    omega
  cases u with
  | first => exact (q v).1
  | last =>
    have qv := bound v
    change rank v = 2*r+1+1 at t
    omega
  | main i =>
    cases v with
    | first | main j | last => simp only [rank] at t; omega
    | aux j =>
      have eq : i = j := Fin.ext (by simp only [rank] at t; omega)
      subst j
      exact le_rfl
  | aux i =>
    cases v with
    | first | aux j => simp only [rank] at t; omega
    | main j => exact a i j (by simp only [rank] at t;omega)
    | last => exact (q (aux i)).2

theorem build_axis {f : Fin r → ℕ} (r₀ : 1 ≤ r) (n₀ : 1 ≤ n)
    (h : ∀ i, 1 ≤ f i ∧ f i ≤ n) :
    Axis n (build n f) (build n f) := by
  have g (i : Fin r) : 1 ≤ mate n f i ∧ mate n f i ≤ n := by
    have := h i
    unfold mate
    omega
  refine ⟨?_,?_,fun i _ => h i,fun i _ => g i,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,?_,⟨rfl,rfl,rfl,rfl⟩⟩
  · intro u v w t
    cases u with
    | first => exact ord r₀ n₀ g v w t
    | main i | aux i => exact le_rfl
    | last => exact ord r₀ n₀ h v w t
  · intro u v
    have t := one_mul n ▸ Nat.mul_le_mul_right n r₀
    cases u with
    | first => exact span r₀ n₀ g v
    | last => exact span r₀ n₀ h v
    | main i => exact ⟨(h i).1,(h i).2.trans t⟩
    | aux i => exact ⟨(g i).1,(g i).2.trans t⟩
  · intro i
    have := h i
    simp only [build,border,mate]
    omega

theorem grid_iff_clique {E : ℕ → ℕ → Prop} (r₀ : 1 ≤ r) (n₀ : 1 ≤ n) :
    tiles n r E ↔ clique n r E := by
  refine ⟨recover,?_⟩
  rintro ⟨f,h,e⟩
  exact ⟨build n f,build n f,build_axis r₀ n₀ h,build_axis r₀ n₀ h,
    fun _ => rfl,e⟩

#print axioms rank_inj
#print axioms full
#print axioms mono
#print axioms freeze
#print axioms grid_iff_clique
end UniformDisk.Sentinel
