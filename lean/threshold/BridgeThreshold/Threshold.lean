import BridgeThreshold.Thermodynamics
import BridgeThreshold.Overlap

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real
noncomputable section

def pole : Spacing := ⟨417/200, by norm_num⟩

/-- Continuity at the terminal pose, relative to the allowed domain. -/
def H3 (q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ p ∈ allowed,
    |p.1.val-417/200| < η → |p.2-1| < η →
    |factor q (triple q) p - factor q (triple q) (pole,1)| < δ

theorem physical_bounds {q u : ℝ} (hq : 1 ≤ q) (h : H2 q) (hu : 0 < u)
    {ν : Measure Spacing} (hv : admissible ν) :
    21/20 < C q (triple q) u ∧
    odds (Bzero u) Nzero ν < odds (Bphi q (triple q) u) (Nphi q (triple q)) ν ∧
    prob (Bzero u) Nzero ν < prob (Bphi q (triple q) u) (Nphi q (triple q)) ν := by
  have hp : 0 < q := by linarith
  have h1 := triple_H1 hp h
  have hr := lt_of_lt_of_le (size_margin hq) (all_law_bound hp h1 hu hv)
  have h0 := uncrowded_legal hu
  have hφ := crowded_legal hp h1 hu
  obtain ⟨a,b⟩ := avg_pos h0 hv
  have oddspos : 0 < odds (Bzero u) Nzero ν := div_pos a b
  unfold ratio at hr
  have ho := (one_lt_div oddspos).mp (lt_trans (by norm_num : (1:ℝ) < 21/20) hr)
  exact ⟨large_C hq h1 hu,ho,((same_law h0 hφ hv).1).mp ho⟩

theorem pole_factor {q : ℝ} (hq : 0 < q) (h : H2 q) :
    factor q (triple q) (pole,1) = bridgeMin q := by
  have d : distance (pole,1) = 217/200 := by
    unfold distance coreSq pole
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  simp only [factor,release,d,collinear_volume hq h,bridgeMin]
  congr 2
  ring

theorem approach_pole {η : ℝ} (hη : 0 < η) :
    ∃ s ∈ interior, |s.val-417/200| < η ∧
      ∀ x ∈ angles bridgeSet s, |x-1| < η := by
  let a := min (η/2) (1/100)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have h1 : a ≤ η/2 := min_le_left _ _
  have h2 : a ≤ 1/100 := min_le_right _ _
  let s : Spacing := ⟨417/200-a, by rw [mem_Ici]; linarith⟩
  have hs : s.val = 417/200-a := rfl
  have hlo : 2 ≤ s.val := by linarith
  refine ⟨s,?_,?_,?_⟩
  · change window s.val
    unfold window
    constructor
    · nlinarith
    · linarith
  · rw [abs_lt]
    constructor <;> linarith
  · intro x hx
    have hc : captured s.val x := hx
    have hw := hc.2.2.2
    unfold patchSq polar at hw
    have hpoly := mul_nonneg (show 0 ≤ 417-200*s.val by linarith)
      (show 0 ≤ 417-200*s.val by linarith)
    have hmul := mul_nonneg (show 0 ≤ s.val-1 by linarith) (sub_nonneg.mpr hc.2.1)
    rw [abs_lt]
    constructor
    · nlinarith
    · linarith [hc.2.1]

theorem bridge_approach {q u k : ℝ} (hq : 0 < q) (hu : 0 < u)
    (h : H2 q) (hc : H3 q) (hk : bridgeMin q < k) :
    ∃ s ∈ interior, Bphi q (triple q) u s / Bzero u s < k := by
  obtain ⟨η,hη,hclose⟩ := hc ((k-bridgeMin q)/2) (by linarith)
  obtain ⟨s,hs,ha,hb⟩ := approach_pole hη
  have := orient_prob
  let m := (bridgeMin q+k)/2
  have lim : sector bridgeSet (factor q (triple q)) s ≤ mass bridgeSet s * m := by
    rw [mass, ← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on
      (sector_integrable hq (triple_H1 hq h) bridge_measurable bridge_allowed s)
      (integrable_const _) (angles_measurable bridge_measurable s)
    intro x hx
    have hc' := (abs_lt.mp (hclose (s,x) (bridge_allowed hx) ha (hb x hx))).2
    rw [pole_factor hq h] at hc'
    unfold m
    linarith
  have hp := ((uncrowded_legal hu).1 s).2.1.mpr hs
  refine ⟨s,hs,(div_lt_iff₀ hp).mpr ?_⟩
  have hm : m < k := by unfold m; linarith
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hm hp)
  rw [Bzero, mul_comm m, mul_assoc]
  exact mul_le_mul_of_nonneg_left lim (by positivity)

end
end PHYS437.BridgeThreshold
