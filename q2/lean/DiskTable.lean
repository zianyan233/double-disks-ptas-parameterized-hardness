import DiskMicro
/-! The infinite grid is checked through its nearest periodic lifts.
All nominal coordinates below use centi-units. No sampling of positions. -/
namespace UniformDisk.Macro

abbrev Point := ℤ × ℤ
structure Probe where
  target : Point
  reward : Bool
  direct : List Point
  boundary : List Point
  deriving DecidableEq

def sites : List Point :=
  [(0,0),(0,290),(-50,600),(290,0),(600,-50),(0,-290),(-290,0),(-200,320),(-200,400),(200,320),(200,400),(320,200),(400,200),(320,-200),(400,-200),(200,-320),(200,-400),(-200,-320),(-200,-400),(-320,-200),(-400,-200),(-320,200),(-400,200)]

/-- Prototype client, reward or vulnerable, guaranteed APs, and
boundary APs requiring an exact comparison from DiskMicro. -/
def probes : List Probe :=
 [⟨(0,0),true,[(0,0)],[]⟩,
  ⟨(0,290),true,[(0,290)],[]⟩,
  ⟨(0,445),false,[(0,290),(-50,600)],[]⟩,
  ⟨(-50,600),true,[(-50,600)],[]⟩,
  ⟨(200,600),false,[],[(200,400),(200,800)]⟩,
  ⟨(290,0),true,[(290,0)],[]⟩,
  ⟨(445,0),false,[(290,0),(600,-50)],[]⟩,
  ⟨(600,-50),true,[(600,-50)],[]⟩,
  ⟨(600,200),false,[],[(400,200),(800,200)]⟩,
  ⟨(0,-290),true,[(0,-290)],[]⟩,
  ⟨(0,-445),false,[(0,-290),(-50,-600)],[]⟩,
  ⟨(-290,0),true,[(-290,0)],[]⟩,
  ⟨(-445,0),false,[(-290,0),(-600,-50)],[]⟩,
  ⟨(-180,270),true,[(-200,320)],[]⟩,
  ⟨(-200,300),true,[(-200,320)],[(-200,400)]⟩,
  ⟨(-265,540),false,[(-200,400)],[]⟩,
  ⟨(-130,136),false,[(0,0),(-200,320)],[]⟩,
  ⟨(-110,170),false,[(-200,320),(0,290)],[]⟩,
  ⟨(-400,400),false,[],[(-400,200),(-200,400)]⟩,
  ⟨(180,270),true,[(200,320)],[]⟩,
  ⟨(200,300),true,[(200,320)],[(200,400)]⟩,
  ⟨(265,540),false,[(200,400)],[]⟩,
  ⟨(130,136),false,[(0,0),(200,320)],[]⟩,
  ⟨(110,170),false,[(200,320),(0,290)],[]⟩,
  ⟨(0,400),false,[(0,290)],[(-200,400),(200,400)]⟩,
  ⟨(200,200),false,[(200,320),(320,200)],[(200,400),(400,200)]⟩,
  ⟨(270,180),true,[(320,200)],[]⟩,
  ⟨(300,200),true,[(320,200)],[(400,200)]⟩,
  ⟨(540,265),false,[(400,200)],[]⟩,
  ⟨(136,130),false,[(0,0),(320,200)],[]⟩,
  ⟨(170,110),false,[(320,200),(290,0)],[]⟩,
  ⟨(400,400),false,[],[(200,400),(400,200)]⟩,
  ⟨(270,-180),true,[(320,-200)],[]⟩,
  ⟨(300,-200),true,[(320,-200)],[(400,-200)]⟩,
  ⟨(540,-265),false,[(400,-200)],[]⟩,
  ⟨(136,-130),false,[(0,0),(320,-200)],[]⟩,
  ⟨(170,-110),false,[(320,-200),(290,0)],[]⟩,
  ⟨(400,0),false,[(290,0)],[(400,200),(400,-200)]⟩,
  ⟨(200,-200),false,[(320,-200),(200,-320)],[(400,-200),(200,-400)]⟩,
  ⟨(180,-270),true,[(200,-320)],[]⟩,
  ⟨(200,-300),true,[(200,-320)],[(200,-400)]⟩,
  ⟨(265,-540),false,[(200,-400)],[]⟩,
  ⟨(130,-136),false,[(0,0),(200,-320)],[]⟩,
  ⟨(110,-170),false,[(200,-320),(0,-290)],[]⟩,
  ⟨(400,-400),false,[],[(400,-200),(200,-400)]⟩,
  ⟨(-180,-270),true,[(-200,-320)],[]⟩,
  ⟨(-200,-300),true,[(-200,-320)],[(-200,-400)]⟩,
  ⟨(-265,-540),false,[(-200,-400)],[]⟩,
  ⟨(-130,-136),false,[(0,0),(-200,-320)],[]⟩,
  ⟨(-110,-170),false,[(-200,-320),(0,-290)],[]⟩,
  ⟨(0,-400),false,[(0,-290)],[(200,-400),(-200,-400)]⟩,
  ⟨(-200,-200),false,[(-200,-320),(-320,-200)],[(-200,-400),(-400,-200)]⟩,
  ⟨(-270,-180),true,[(-320,-200)],[]⟩,
  ⟨(-300,-200),true,[(-320,-200)],[(-400,-200)]⟩,
  ⟨(-540,-265),false,[(-400,-200)],[]⟩,
  ⟨(-136,-130),false,[(0,0),(-320,-200)],[]⟩,
  ⟨(-170,-110),false,[(-320,-200),(-290,0)],[]⟩,
  ⟨(-400,-400),false,[],[(-200,-400),(-400,-200)]⟩,
  ⟨(-270,180),true,[(-320,200)],[]⟩,
  ⟨(-300,200),true,[(-320,200)],[(-400,200)]⟩,
  ⟨(-540,265),false,[(-400,200)],[]⟩,
  ⟨(-136,130),false,[(0,0),(-320,200)],[]⟩,
  ⟨(-170,110),false,[(-320,200),(-290,0)],[]⟩,
  ⟨(-400,0),false,[(-290,0)],[(-400,-200),(-400,200)]⟩,
  ⟨(-200,200),false,[(-320,200),(-200,320)],[(-400,200),(-200,400)]⟩]

def d2 (p q : Point) := (p.1-q.1)^2 + (p.2-q.2)^2
def limit (p : Probe) : ℤ := if p.reward then 10000 else 40000
def valid (p : Probe) (q : Point) : Prop :=
  let d := d2 p.target q
  (p.reward = false → 10100 ≤ d) ∧
  if q ∈ p.boundary then d = limit p
  else if q ∈ p.direct then d+100 ≤ limit p
  else limit p+100 ≤ d

instance (p : Probe) (q : Point) : Decidable (valid p q) := by
  unfold valid
  infer_instance

def rep (z : ℤ) := (z+600)%1200-600
def closest (c a : Point) : Point :=
  (c.1+rep (a.1-c.1), c.2+rep (a.2-c.2))

def test (p : Probe) :=
  sites.all (fun a => decide (valid p (closest p.target a))) &&
  (p.direct ++ p.boundary).all (fun a => decide (d2 p.target a ≤ 40000))

theorem certificate : probes.all test = true := by decide +kernel

theorem lengths : probes.length = 65 ∧ sites.length = 23 := by decide

theorem table {p : Probe} (hp : p ∈ probes) :
    (∀ a ∈ sites, valid p (closest p.target a)) ∧
    (∀ a ∈ p.direct ++ p.boundary, d2 p.target a ≤ 40000) := by
  have h := List.all_eq_true.mp certificate p hp
  rw [test,Bool.and_eq_true] at h
  exact ⟨fun a ha => of_decide_eq_true (List.all_eq_true.mp h.1 a ha),
    fun a ha => of_decide_eq_true (List.all_eq_true.mp h.2 a ha)⟩

def shift (a : Point) (i j : ℤ) : Point := (a.1+1200*i,a.2+1200*j)

theorem representative {x y i : ℤ} (h : (x-(y+1200*i))^2 < 360000) :
    x + rep (y-x) = y+1200*i := by
  have lo : -600 < x-(y+1200*i) := by
    by_contra! bad
    nlinarith
  have hi : x-(y+1200*i) < 600 := by
    by_contra! bad
    nlinarith
  unfold rep
  omega

/-- All translations of all 23 AP types against all 65 distinct probe
locations. Only the declared boundary cases can require fine geometry. -/
theorem periodic {p : Probe} (hp : p ∈ probes) {a : Point} (ha : a ∈ sites)
    (i j : ℤ) : valid p (shift a i j) := by
  obtain ⟨near,far⟩ := table hp
  by_cases h : d2 p.target (shift a i j) < 360000
  · have dx : (p.target.1-(a.1+1200*i))^2 < 360000 := by
      simp only [d2,shift] at h
      linarith [sq_nonneg (p.target.2-(a.2+1200*j))]
    have dy : (p.target.2-(a.2+1200*j))^2 < 360000 := by
      simp only [d2,shift] at h
      linarith [sq_nonneg (p.target.1-(a.1+1200*i))]
    have e : closest p.target a = shift a i j :=
      Prod.ext (representative dx) (representative dy)
    rw [←e]; exact near a ha
  · have ne : shift a i j ∉ p.direct ++ p.boundary := by
      intro mem
      linarith [far _ mem]
    rw [List.mem_append,not_or] at ne
    unfold valid
    simp only [ne.1,ne.2,if_false]
    have t : limit p ≤ 40000 := by unfold limit; split <;> decide
    constructor <;> omega


def anchored (q : Point) := sites.any fun a => decide
  ((q.1-a.1)%1200=0 ∧ (q.2-a.2)%1200=0)

def inTile (q : Point) := decide (-600 ≤ q.1 ∧ q.1 ≤ 600 ∧ -600 ≤ q.2 ∧ q.2 ≤ 600)

def clean (p : Probe) :=
  (p.direct ++ p.boundary).all anchored &&
    p.direct.all (fun q => decide (q ∉ p.boundary)) &&
    inTile p.target

def spaced (xs : List Point) :=
  xs.all fun x => xs.all fun y => decide (x = y ∨ 72 ≤ d2 x (closest x y))

theorem inventory :
    probes.all clean = true ∧ sites.all inTile = true ∧
    (probes.map Probe.target).Nodup ∧ sites.Nodup := by decide +kernel

theorem separation :
    spaced (probes.map Probe.target) = true ∧ spaced sites = true := by decide +kernel

#print axioms inventory
#print axioms separation

#print axioms certificate
#print axioms periodic
end UniformDisk.Macro
