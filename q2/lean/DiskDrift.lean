import DiskTable
namespace UniformDisk.Macro
noncomputable section

def radius (p : Probe) : ℝ := if p.reward then 1 else 4

theorem rad_eq (p : Probe) : (limit p : ℝ) = 10000 * radius p := by
  unfold limit radius
  split <;> norm_num

theorem shift1 {u v : ℝ} (h : |u-v| ≤ 1/10) :
    1000*u^2 ≤ 1001*v^2 + 10010 := by
  have z := abs_le.mp h
  have e : (u-v)^2 ≤ 1/100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr z.1) (sub_nonneg.mpr z.2)]
  nlinarith [sq_nonneg (1000*(u-v)-v)]

def drift (p : Probe) (a : Point) (x y : ℝ) :=
  |100*x - ((p.target.1 : ℝ) - a.1)| ≤ 1/10 ∧
  |100*y - ((p.target.2 : ℝ) - a.2)| ≤ 1/10

theorem perturb {p : Probe} {a : Point} {x y : ℝ} (h : drift p a x y) :
    1000 * (10000*(x^2+y^2)) ≤ 1001 * (d2 p.target a : ℝ) + 20020 ∧
    1000 * (d2 p.target a : ℝ) ≤ 1001 * (10000*(x^2+y^2)) + 20020 := by
  obtain ⟨h₁,h₂⟩ := h
  unfold d2
  push_cast
  constructor
  · linarith [shift1 h₁, shift1 h₂]
  · rw [abs_sub_comm] at h₁ h₂
    linarith [shift1 h₁, shift1 h₂]

theorem forced {p : Probe} {a : Point} {x y : ℝ}
    (h : drift p a x y) (q : valid p a) :
    (p.reward = false → 1 < x^2+y^2) ∧
    (a ∉ p.boundary → (x^2+y^2 ≤ radius p ↔ a ∈ p.direct)) := by
  obtain ⟨lo,hi⟩ := perturb h
  unfold valid at q
  dsimp only at q
  have r : radius p ≤ 4 := by unfold radius; split <;> norm_num
  constructor
  · intro t
    have z : (10100:ℝ) ≤ d2 p.target a := by exact_mod_cast (q.1 t)
    linarith
  · intro ne
    have t := q.2
    rw [if_neg ne] at t
    by_cases ha : a ∈ p.direct
    · rw [if_pos ha] at t
      have z : (d2 p.target a : ℝ) + 100 ≤ limit p := by exact_mod_cast t
      rw [rad_eq] at z
      exact ⟨fun _ => ha,fun _ => by linarith⟩
    · rw [if_neg ha] at t
      have z : (limit p : ℝ) + 100 ≤ d2 p.target a := by exact_mod_cast t
      rw [rad_eq] at z
      exact ⟨fun hlt => False.elim (by linarith),fun hin => (ha hin).elim⟩

theorem masks {p : Probe} (hp : p ∈ probes) {a : Point} (ha : a ∈ sites)
    (i j : ℤ) {x y : ℝ} (h : drift p (shift a i j) x y) :
    (p.reward = false → 1 < x^2+y^2) ∧
    (shift a i j ∉ p.boundary →
     (x^2+y^2 ≤ radius p ↔ shift a i j ∈ p.direct)) :=
  forced h (periodic hp ha i j)

/-- One coordinate of the displacement of the client minus the AP.
Both the phase correction and site offsets are explicitly bounded. -/
def deltaPos (p a i : ℤ) (η e : ℝ) :=
  (p:ℝ)/100-(a:ℝ)/100 - (12+2*η)*(i:ℝ) + e

theorem near_move {p a i : ℤ} {η e : ℝ} (hi : -1 ≤ i ∧ i ≤ 1)
    (t : 0 ≤ η ∧ η ≤ 3/1000000) (he : |e| ≤ 1/2000) :
    |100*deltaPos p a i η e - ((p:ℝ) - ((a+1200*i : ℤ):ℝ))| ≤ 1/10 := by
  obtain ⟨l,u⟩ := abs_le.mp he
  unfold deltaPos
  rw [abs_le]
  push_cast
  have h : -1 ≤ (i:ℝ) ∧ (i:ℝ) ≤ 1 := by exact_mod_cast hi
  constructor <;> nlinarith [mul_nonneg t.1 (sub_nonneg.mpr h.2),
    mul_nonneg t.1 (sub_nonneg.mpr h.1)]

theorem outside_move {p a i : ℤ} {η e : ℝ} (hp : -600 ≤ p ∧ p ≤ 600)
    (ha : -600 ≤ a ∧ a ≤ 600) (hi : i ≤ -2 ∨ 2 ≤ i)
    (t : 0 ≤ η) (he : |e| ≤ 1/2000) :
    4 < (deltaPos p a i η e)^2 := by
  have v : -600 ≤ (p:ℝ) ∧ (p:ℝ) ≤ 600 := by exact_mod_cast hp
  have w : -600 ≤ (a:ℝ) ∧ (a:ℝ) ≤ 600 := by exact_mod_cast ha
  obtain ⟨l,u⟩ := abs_le.mp he
  rcases hi with s|s
  · have k : (i:ℝ) ≤ -2 := by exact_mod_cast s
    have z : 3 < deltaPos p a i η e := by
      unfold deltaPos
      nlinarith [mul_nonpos_of_nonneg_of_nonpos t (show (i:ℝ) ≤ 0 by linarith)]
    nlinarith
  · have k : 2 ≤ (i:ℝ) := by exact_mod_cast s
    have z : deltaPos p a i η e < -3 := by
      unfold deltaPos
      nlinarith [mul_nonneg t (show 0 ≤ (i:ℝ) by linarith)]
    nlinarith


def located (p : Point) := (-600 ≤ p.1 ∧ p.1 ≤ 600) ∧ (-600 ≤ p.2 ∧ p.2 ≤ 600)
theorem locate {p : Probe} {a : Point} (hp : p ∈ probes) (ha : a ∈ sites) :
    located p.target ∧ located a := by
  have u := List.all_eq_true.mp inventory.1 p hp
  have v := List.all_eq_true.mp inventory.2.1 a ha
  have t := (Bool.and_eq_true _ _).mp u
  have w := of_decide_eq_true (show inTile p.target = true from t.2)
  have b := of_decide_eq_true v
  exact ⟨⟨⟨w.1,w.2.1⟩,w.2.2⟩,⟨⟨b.1,b.2.1⟩,b.2.2⟩⟩

theorem nom_far {p a i : ℤ} (hp : -600 ≤ p ∧ p ≤ 600)
    (ha : -600 ≤ a ∧ a ≤ 600) (hi : i ≤ -2 ∨ 2 ≤ i) :
    40000 < (p-(a+1200*i))^2 := by
  rcases hi with t|t
  · have z : 1200 ≤ p-(a+1200*i) := by omega
    nlinarith
  · have z : p-(a+1200*i) ≤ -1200 := by omega
    nlinarith

theorem off {p : Probe} (hp : p ∈ probes) {a : Point} {x y : ℝ}
    (d : 40000 < d2 p.target a) (w : 4 < x^2+y^2) :
    (p.reward = false → 1 < x^2+y^2) ∧
    (a ∉ p.boundary → (x^2+y^2 ≤ radius p ↔ a ∈ p.direct)) := by
  have r : radius p ≤ 4 := by unfold radius; split <;> norm_num
  have n : a ∉ p.direct := fun h => d.not_ge ((table hp).2 a (List.mem_append_left _ h))
  exact ⟨fun _ => by linarith,fun _ => iff_of_false (by linarith) n⟩

/-- Genuine center stride 12+2η on the entire integer lattice, with
errors up to 1/2000 in each coordinate of the relative displacement. -/
theorem all_masks {p : Probe} (hp : p ∈ probes) {a : Point} (ha : a ∈ sites)
    (i j : ℤ) {η ex ey : ℝ} (t : 0 ≤ η ∧ η ≤ 3/1000000)
    (hx : |ex| ≤ 1/2000) (hy : |ey| ≤ 1/2000) :
    let x := deltaPos p.target.1 a.1 i η ex
    let y := deltaPos p.target.2 a.2 j η ey
    (p.reward = false → 1 < x^2+y^2) ∧
    (shift a i j ∉ p.boundary →
     (x^2+y^2 ≤ radius p ↔ shift a i j ∈ p.direct)) := by
  obtain ⟨u,v⟩ := locate hp ha
  dsimp only
  by_cases a₁ : -1 ≤ i ∧ i ≤ 1
  · by_cases a₂ : -1 ≤ j ∧ j ≤ 1
    · exact masks hp ha i j ⟨near_move a₁ t hx,near_move a₂ t hy⟩
    · have bad : j ≤ -2 ∨ 2 ≤ j := by omega
      apply off hp
      · simp only [d2,shift]
        exact lt_add_of_nonneg_of_lt (sq_nonneg _) (nom_far u.2 v.2 bad)
      · exact lt_add_of_nonneg_of_lt (sq_nonneg _) (outside_move u.2 v.2 bad t.1 hy)
  · have bad : i ≤ -2 ∨ 2 ≤ i := by omega
    apply off hp
    · simp only [d2,shift]
      exact lt_add_of_lt_of_nonneg (nom_far u.1 v.1 bad) (sq_nonneg _)
    · exact lt_add_of_lt_of_nonneg (outside_move u.1 v.1 bad t.1 hx) (sq_nonneg _)
#print axioms all_masks

#print axioms masks
#print axioms near_move
#print axioms outside_move
end
end UniformDisk.Macro
