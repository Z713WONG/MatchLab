import ManyBridges

noncomputable section
namespace PHYS437.ManyBridges

/-- Raw masses, with all protein modes at the target aggregated as bound. -/
structure Cell where
  bare : ℝ
  vac : ℝ
  bound : ℝ
  bare_pos : 0 < bare
  vac_pos : 0 < vac
  bound_nn : 0 ≤ bound

def Cell.total (X : Cell) := X.vac + X.bound
def Cell.vacancy (X : Cell) := X.vac / X.total
def Cell.occupancy (X : Cell) := X.bound / X.total

theorem Cell.total_pos (X : Cell) : 0 < X.total := add_pos_of_pos_of_nonneg X.vac_pos X.bound_nn

structure Bath where
  c : Cell
  o : Cell

def Bath.effect (j : Bath) := (j.c.total / j.o.total) / (j.c.bare / j.o.bare)
def Bath.background (j : Bath) := (j.c.vac / j.o.vac) / (j.c.bare / j.o.bare)
def Bath.occratio (j : Bath) := j.o.vacancy / j.c.vacancy
def synergy (a b : Bath) := b.effect / a.effect

theorem Bath.effect_pos (j : Bath) : 0 < j.effect :=
  div_pos (div_pos j.c.total_pos j.o.total_pos) (div_pos j.c.bare_pos j.o.bare_pos)

theorem Bath.factor (j : Bath) : j.effect = j.background * j.occratio := by
  have := j.c.vac_pos
  have := j.o.vac_pos
  have := j.c.total_pos
  have := j.o.total_pos
  have := j.c.bare_pos
  have := j.o.bare_pos
  unfold effect background occratio Cell.vacancy
  field_simp

theorem decomposition (a b : Bath) :
    synergy a b = (b.background / a.background) * (b.occratio / a.occratio) := by
  rw [synergy, a.factor, b.factor, div_mul_div_comm]

/-- The pool has M = m + 1 molecules. The function Z counts all background
    states at each remaining count, including free proteins. -/
structure Pool where
  m : ℕ
  Z : ℕ → ℝ
  w : ℝ
  L : ℝ
  C : ℝ
  O : ℝ
  hZ : 0 < Z (m+1)
  hz : 0 < Z m
  hw : 0 ≤ w
  hL : 0 ≤ L
  hC : 0 < C
  hO : 0 < O

def Pool.bath (j : Pool) : Bath :=
  ⟨⟨j.C, j.C * j.Z (j.m+1), j.C * j.w * j.L * j.Z j.m, j.hC, mul_pos j.hC j.hZ,
     mul_nonneg (mul_nonneg (mul_nonneg j.hC.le j.hw) j.hL) j.hz.le⟩,
   ⟨j.O, j.O * j.Z (j.m+1), j.O * j.w * j.Z j.m, j.hO, mul_pos j.hO j.hZ,
     mul_nonneg (mul_nonneg j.hO.le j.hw) j.hz.le⟩⟩

def Pool.p (j : Pool) := j.bath.o.occupancy

theorem Pool.open_probability (j : Pool) :
    j.p = j.w * j.Z j.m / (j.Z (j.m+1) + j.w * j.Z j.m) ∧
    0 ≤ j.p ∧ j.p < 1 := by
  refine ⟨?_, div_nonneg j.bath.o.bound_nn j.bath.o.total_pos.le, ?_⟩
  · have := j.hO
    simp only [p, bath, Cell.occupancy, Cell.total]
    rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ j.hO.ne']
  · apply (div_lt_one j.bath.o.total_pos).2
    exact lt_add_of_pos_left _ j.bath.o.vac_pos

theorem Pool.matched (j : Pool) : j.bath.background = 1 := by
  have := j.hZ
  have := j.hC
  have := j.hO
  simp only [Bath.background, bath]
  field_simp

theorem Pool.effect (j : Pool) : j.bath.effect = 1 + j.p * (j.L - 1) := by
  rw [j.open_probability.1]
  have := j.hC
  have := j.hO
  have hsum := add_pos_of_pos_of_nonneg j.hZ (mul_nonneg j.hw j.hz.le)
  simp only [Bath.effect, bath, Cell.total]
  rw [show j.O * j.Z (j.m+1) + j.O * j.w * j.Z j.m =
      j.O * (j.Z (j.m+1) + j.w * j.Z j.m) by ring]
  field_simp
  ring

theorem pool_reduction (a b : Pool) :
    synergy a.bath b.bath = (1 + b.p * (b.L - 1)) / (1 + a.p * (a.L - 1)) := by
  rw [synergy, a.effect, b.effect]

def critical (a b : Pool) := a.p * (a.L - 1) / (b.L - 1)

theorem sign_criterion (a b : Pool) :
    1 < synergy a.bath b.bath ↔ a.p * (a.L - 1) < b.p * (b.L - 1) := by
  rw [synergy, one_lt_div a.bath.effect_pos, a.effect, b.effect, add_lt_add_iff_left]

theorem neutrality (a b : Pool) :
    synergy a.bath b.bath = 1 ↔ b.p * (b.L - 1) = a.p * (a.L - 1) := by
  rw [synergy, div_eq_one_iff_eq a.bath.effect_pos.ne', a.effect, b.effect, add_right_inj]

theorem threshold (a b : Pool) (h : 1 < b.L) :
    1 < synergy a.bath b.bath ↔ critical a b < b.p := by
  rw [sign_criterion, critical, div_lt_iff₀ (sub_pos.mpr h)]

theorem threshold_reversed (a b : Pool) (h : b.L < 1) :
    1 < synergy a.bath b.bath ↔ b.p < critical a b := by
  rw [sign_criterion, critical, lt_div_iff_of_neg (sub_neg.mpr h)]

theorem threshold_flat (a b : Pool) (h : b.L = 1) :
    1 < synergy a.bath b.bath ↔ a.p * (a.L - 1) < 0 := by
  rw [sign_criterion, h, sub_self, mul_zero]

def ClampBox (L₀ Lφ : ℝ) : Prop :=
  56.6769242852 ≤ L₀ ∧ L₀ ≤ 56.6769242853 ∧
  72.13137677 ≤ Lφ ∧ Lφ ≤ 72.13137678

theorem clamp_rounding (a b : Pool) (hp : a.p = 1/5) (H1 : ClampBox a.L b.L) :
    0.1565467355 < critical a b ∧ critical a b < 0.1565467365 := by
  obtain ⟨_,_,_,_⟩ := H1
  have h : 0 < b.L - 1 := by linarith
  rw [critical, hp, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

/-- One protein, unit free weight. The empty and occupied target leave
    one and zero molecules in the pool respectively. -/
def onePool (w L : ℝ) (hw : 0 ≤ w := by norm_num) (hL : 0 ≤ L := by norm_num) : Pool :=
  ⟨0, fun _ => 1, w, L, 1, 1, by norm_num, by norm_num, hw, hL, by norm_num, by norm_num⟩

theorem finite_controls :
    let a := onePool (1/4) 2
    let b := onePool (1/9) 3
    let c := onePool (1/10) 3
    let d := onePool (1/8) 3
    a.p = 1/5 ∧ b.p = critical a b ∧ synergy a.bath b.bath = 1 ∧
      synergy a.bath c.bath < 1 ∧ 1 < synergy a.bath d.bath := by
  norm_num [onePool, Pool.p, Cell.occupancy, Pool.bath, critical, synergy, Bath.effect, Cell.total]

/-- One molecule. Bare C,L,F weights are 2,1,1. Free weight is 3.
    Spectator weights vary with eta. Both open spacings include dangling,
    and closure allows a second target mode. -/
def referenceBath : Bath :=
  ⟨⟨1, 3+1, 1+1, by norm_num, by norm_num, by norm_num⟩,
   ⟨2, 2*(3+1), 2*1, by norm_num, by norm_num, by norm_num⟩⟩

def shifted (η : ℝ) (h : -1 ≤ η ∧ η ≤ 1 := by norm_num) : Bath :=
  ⟨⟨2, 2*(3+3/2*(1+η/3)), 2*(3/2+3/2), by norm_num, by linarith [h.1], by norm_num⟩,
   ⟨2, (3+3/2*(1-2*η/3))+(3+3/2), 2*(3/2), by norm_num, by linarith [h.2], by norm_num⟩⟩

def globalOccupancy (j : Bath) := (j.c.bound + j.o.bound) / (j.c.total + j.o.total)
def freeProbability (j : Bath) := 3 * (j.c.bare + j.o.bare) / (j.c.total + j.o.total)

theorem spectator_failure :
    let a := shifted (-1)
    let b := shifted 1
    synergy referenceBath a = 35/39 ∧ synergy referenceBath b = 40/33 ∧
    a.background = 4/5 ∧ b.background = 5/4 ∧
    globalOccupancy a = 1/3 ∧ globalOccupancy b = 1/3 ∧
    freeProbability a = 4/9 ∧ freeProbability b = 4/9 := by
  norm_num [shifted, referenceBath, globalOccupancy, freeProbability, synergy, Bath.effect,
    Bath.background, Cell.total]

theorem clamp_consistent :
    let a := onePool (1/4) 56.6769242852
    let b := onePool (1/5) 72.13137677
    a.p = 1/5 ∧ ClampBox a.L b.L := by
  norm_num [ClampBox, onePool, Pool.p, Pool.bath, Cell.occupancy, Cell.total]

/-- Two slots with effective double-occupation multiplier 30/29 at M=30,
    F=120. Free-normalized spectator terms are 1+v/4, target terms b/4. -/
def jointCell (A v b : ℝ) (hA : 0 < A := by norm_num)
    (hv : 0 < v := by norm_num) (hb : 0 < b := by norm_num) : Cell :=
  ⟨A, A*(1+v/4), A*(b/4 + b*v*(30/29)*(30*29)/120^2),
   hA, by positivity, by positivity⟩

theorem matched_failure :
    let a : Bath := ⟨jointCell 1 1 1, jointCell 2 1 1⟩
    let b : Bath := ⟨jointCell 2 1 (3/2), jointCell 2 2 (3/2)⟩
    let c : Bath := ⟨jointCell 2 2 (3/2), jointCell 2 1 (3/2)⟩
    b.o.occupancy = 3/11 ∧ c.o.occupancy = 3/11 ∧
    b.c.occupancy = 3/11 ∧ c.c.occupancy = 3/11 ∧
    b.occratio = 1 ∧ c.occratio = 1 ∧ synergy a b = 5/6 ∧ synergy a c = 6/5 := by
  norm_num [jointCell, Cell.occupancy, Cell.total, Cell.vacancy, Bath.occratio,
    synergy, Bath.effect]

end PHYS437.ManyBridges
