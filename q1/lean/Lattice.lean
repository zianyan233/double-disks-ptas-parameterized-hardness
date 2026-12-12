import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shifted cell classification and the path property, in one fixed
orthonormal frame. Distances are in physical coordinates. Cell indices
are signed integers; site and query positions need not be distinct. -/
namespace KDD.Lattice
noncomputable section

abbrev Pt := ℝ × ℝ
structure Cell where
  col : ℤ
  row : ℤ
  deriving DecidableEq

def member (o x : ℝ) (i : ℤ) : Prop :=
  o + (i : ℝ)/16 ≤ x ∧ x < o + (i : ℝ)/16 + 1/16

def clear (m o x : ℝ) (i : ℤ) : Prop :=
  o + (i : ℝ)/16 + 10/m < x ∧ x + 10/m < o + (i : ℝ)/16 + 1/16

def locate (o p : Pt) : Cell :=
  ⟨⌊16*(p.1-o.1)⌋,⌊16*(p.2-o.2)⌋⟩

def Inside (o p : Pt) (c : Cell) : Prop :=
  member o.1 p.1 c.col ∧ member o.2 p.2 c.row

def Clear (m : ℝ) (o s : Pt) : Prop :=
  clear m o.1 s.1 (locate o s).col ∧ clear m o.2 s.2 (locate o s).row

def distSq (p q : Pt) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

def below (c : Cell) (r : ℤ) : Cell := ⟨c.col,c.row-16*r⟩
def above (c : Cell) (r : ℤ) : Cell := ⟨c.col,c.row+16*r⟩
def incident (c : Cell) (r : ℤ) (w : Cell) : Prop := w = below c r ∨ w = above c r

theorem member_iff {o x : ℝ} {i : ℤ} :
    member o x i ↔ ⌊16*(x-o)⌋ = i := by
  rw [Int.floor_eq_iff]
  unfold member
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem inside_iff {o p : Pt} {c : Cell} : Inside o p c ↔ locate o p = c := by
  cases c
  simp only [Inside,member_iff,locate,Cell.mk.injEq]

theorem inside_locate (o p : Pt) : Inside o p (locate o p) := inside_iff.mpr rfl

theorem transport {m o s p : ℝ} {i : ℤ}
    (hm : 0 < m) (h : clear m o s i) (t : ℤ)
    (hnear : |p - (s + (t : ℝ))| ≤ 6/m) : member o p (i + 16*t) := by
  have hgap : (6:ℝ)/m < 10/m := div_lt_div_of_pos_right (by norm_num) hm
  obtain ⟨lo,hi⟩ := h
  obtain ⟨d,e⟩ := abs_le.mp hnear
  unfold member
  push_cast
  constructor <;> linarith

theorem arrival {m : ℝ} {o s p : Pt}
    (hm : 0 < m) (h : Clear m o s) (t : ℤ)
    (hx : |p.1-s.1| ≤ 6/m) (hy : |p.2-(s.2+(t : ℝ))| ≤ 6/m) :
    locate o p = above (locate o s) t := by
  apply inside_iff.mp
  exact ⟨by simpa [above] using transport hm h.1 0 (p:=p.1) (by simpa using hx),
    transport hm h.2 t hy⟩

theorem close_pair {m : ℝ} {o s p : Pt} {r : ℤ}
    (hm : 0 < m) (h : Clear m o s) (hx : |p.1-s.1| ≤ 6/m)
    (hy : |p.2-(s.2+(r : ℝ))| ≤ 6/m ∨ |p.2-(s.2-(r : ℝ))| ≤ 6/m) :
    incident (locate o p) r (locate o s) := by
  rcases hy with top | bottom
  · rw [arrival hm h r hx top]
    left
    simp [above,below]
  · rw [arrival hm h (-r) hx (by simpa [sub_eq_add_neg] using bottom)]
    right
    simp [above]

theorem projected {m a b : ℝ} (hm : 0 < m)
    (h : a^2 + b^2 ≤ ((6:ℝ)/m)^2) : |a| ≤ 6/m ∧ |b| ≤ 6/m := by
  have pos : (0:ℝ) < 6/m := by positivity
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg a,sq_nonneg b]

theorem close_pair_sq {m : ℝ} {o s p : Pt} {r : ℤ}
    (hm : 0 < m) (h : Clear m o s)
    (close : distSq p (s.1,s.2+(r : ℝ)) ≤ ((6:ℝ)/m)^2 ∨
      distSq p (s.1,s.2-(r : ℝ)) ≤ ((6:ℝ)/m)^2) :
    incident (locate o p) r (locate o s) := by
  unfold distSq at close
  rcases close with a | a
  · exact close_pair hm h (projected hm a).1 (Or.inl (projected hm a).2)
  · exact close_pair hm h (projected hm a).1 (Or.inr (projected hm a).2)

theorem axis_sq {o a b : ℝ} {i : ℤ} (p : member o a i) (q : member o b i) :
    (a-b)^2 < (1/16:ℝ)^2 := by
  obtain ⟨ap,aq⟩ := p
  obtain ⟨bp,bq⟩ := q
  have lo : (0:ℝ) < 1/16+(a-b) := by linarith
  have hi : (0:ℝ) < 1/16-(a-b) := by linarith
  nlinarith [mul_pos lo hi]

/-- The entire lower cell lies below every query in the query cell.
In particular the arc formula is valid for every site of the correct color,
not just for the site from which the rank guess was obtained. -/
theorem lower_side {o p s : Pt} {r : ℤ} {c : Cell} (hr : r = 1 ∨ r = 2)
    (q : locate o p = c) (site : locate o s = below c r) :
    (p.1-s.1)^2 ≤ (r:ℝ)^2 ∧ s.2 < p.2 := by
  have p0 := inside_iff.mpr q
  have s0 := inside_iff.mpr site
  have x := axis_sq p0.1 s0.1
  have y := p0.2.1
  have z := s0.2.2
  simp only [below] at z
  push_cast at z
  have hr' : (1:ℝ) ≤ (r:ℝ) := by rcases hr with rfl | rfl <;> norm_num
  have rr : (1:ℝ) ≤ (r:ℝ)^2 := by nlinarith
  constructor <;> linarith

theorem upper_side {o p s : Pt} {r : ℤ} {c : Cell} (hr : r = 1 ∨ r = 2)
    (q : locate o p = c) (site : locate o s = above c r) :
    (p.1-s.1)^2 ≤ (r:ℝ)^2 ∧ p.2 < s.2 := by
  have eq : locate o p = below (above c r) r := by simp [above,below,q]
  obtain ⟨u,v⟩ := lower_side hr site eq
  exact ⟨by rwa [show (p.1-s.1)^2 = (s.1-p.1)^2 by ring],v⟩

theorem same_cell {o p s : Pt} (h : locate o p = locate o s) :
    distSq p s < 1 := by
  have a := inside_iff.mpr h
  have b := inside_locate o s
  unfold distSq
  linarith [axis_sq a.1 b.1,axis_sq a.2 b.2]

def Occupied (o : Pt) (sites : Pt → Prop) (c : Cell) : Prop :=
  ∃ s, sites s ∧ locate o s = c

def Hard (sites : Pt → Prop) (p : Pt) : Prop := ∀ s, sites s → 1 < distSq p s

theorem vacancy {o p : Pt} {sites : Pt → Prop} (h : Hard sites p) :
    ¬Occupied o sites (locate o p) := by
  rintro ⟨s,hs,e⟩
  exact (h s hs).not_ge (same_cell e.symm).le

/-- Order occupied cells by column, residue modulo 32, then row.
Only occupancy on the same residue matters when testing for a skipped cell. -/
instance : LT Cell where
  lt v w := v.col < w.col ∨ v.col = w.col ∧
    (v.row % 32 < w.row % 32 ∨ v.row % 32 = w.row % 32 ∧ v.row < w.row)

theorem before_iff (v w : Cell) : v < w ↔ v.col < w.col ∨ v.col = w.col ∧
    (v.row % 32 < w.row % 32 ∨ v.row % 32 = w.row % 32 ∧ v.row < w.row) := Iff.rfl

theorem before_irrefl (v : Cell) : ¬v < v := by rw [before_iff]; omega

theorem before_trans {u v w : Cell} (h : u < v) (g : v < w) : u < w := by
  rw [before_iff] at h g ⊢
  omega

theorem before_total (v w : Cell) : v < w ∨ v = w ∨ w < v := by
  cases v
  cases w
  simp only [before_iff,Cell.mk.injEq]
  omega

theorem endpoints {v w c : Cell} {r : ℤ} (radius : r = 1 ∨ r = 2)
    (hv : incident c r v) (hw : incident c r w) (lt : v < w) :
    v = below c r ∧ w = above c r := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact (before_irrefl _ lt).elim
  · exact ⟨rfl,rfl⟩
  · simp only [before_iff,above,below] at lt
    omega
  · exact (before_irrefl _ lt).elim

/-- A pair with the same endpoints also has the same radius and
query slot. Thus parallel lists can be merged in the common frame. -/
theorem unique_list {v w c d : Cell} {r t : ℤ}
    (hr : r = 1 ∨ r = 2) (ht : t = 1 ∨ t = 2)
    (av : incident c r v) (aw : incident c r w)
    (bv : incident d t v) (bw : incident d t w) (lt : v < w) :
    c = d ∧ r = t := by
  obtain ⟨a,b⟩ := endpoints hr av aw lt
  obtain ⟨a',b'⟩ := endpoints ht bv bw lt
  have f := a.symm.trans a'
  have g := b.symm.trans b'
  cases c
  cases d
  simp only [below,above,Cell.mk.injEq] at f g ⊢
  omega

theorem between {v u w c : Cell} {r : ℤ}
    (hr : r = 1 ∨ r = 2) (hv : incident c r v) (hw : incident c r w)
    (left : v < u) (right : u < w) : r = 2 ∧ u = c := by
  obtain ⟨rfl,rfl⟩ := endpoints hr hv hw (before_trans left right)
  cases c
  cases u
  simp only [above,below,before_iff,Cell.mk.injEq] at left right ⊢
  omega

theorem no_skip {o p : Pt} {sites : Pt → Prop} {r : ℤ} {v u w : Cell}
    (hr : r = 1 ∨ r = 2) (hard : r = 2 → Hard sites p)
    (hv : incident (locate o p) r v) (hw : incident (locate o p) r w)
    (left : v < u) (right : u < w) (occup : Occupied o sites u) : False := by
  obtain ⟨rfl,rfl⟩ := between hr hv hw left right
  exact vacancy (hard rfl) occup

/-- The conclusion is the exact NoSkip input to the local schedules.
This formulation does not depend on a particular representation of events. -/
theorem raw_no_skip {E : Type*} (o : Pt) (sites : Pt → Prop)
    (vs : List Cell) (touch : Cell → E → Bool)
    (valid : ∀ v ∈ vs, Occupied o sites v)
    (shared : ∀ e v w, v ≠ w → touch v e → touch w e →
      ∃ (p : Pt) (r : ℤ), (r = 1 ∨ r = 2) ∧ (r = 2 → Hard sites p) ∧
        incident (locate o p) r v ∧ incident (locate o p) r w) :
    ∀ v ∈ vs, ∀ u ∈ vs, ∀ w ∈ vs,
      v < u → u < w → ∀ e, touch v e → ¬touch w e := by
  intro v _ u hu w _ h g e hv hw
  have ne : v ≠ w := by
    intro he
    subst w
    exact before_irrefl _ (before_trans h g)
  obtain ⟨p,r,hr,hh,av,aw⟩ := shared e v w ne hv hw
  exact no_skip hr hh av aw h g (valid u hu)

#print axioms inside_iff
#print axioms transport
#print axioms arrival
#print axioms close_pair
#print axioms close_pair_sq
#print axioms lower_side
#print axioms upper_side
#print axioms same_cell
#print axioms vacancy
#print axioms before_trans
#print axioms before_total
#print axioms endpoints
#print axioms unique_list
#print axioms between
#print axioms no_skip
#print axioms raw_no_skip
end
end KDD.Lattice
