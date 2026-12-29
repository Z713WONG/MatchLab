import Limits
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace PHYS437.ManyBridges

/-- Scale t = sqrt X. Q and R are the *separate* Gaussian quadratic
    contributions for the full and previous subsets. S is the singleton.
    U and V are sums of hole contributions excluding the last site, with
    and without the last bridge, respectively. W is its own hole term.
    L and K are arbitrary one-site log normalization sums. -/
def SectorEstimates (Z : Four) (L K : ℝ → ℝ)
    (d e Q R S U V W A C t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t → 0 < t →
    0 < Z.all t ∧ 0 < Z.none t ∧ 0 < Z.prior t ∧ 0 < Z.last t ∧
    |Real.log (Z.all t) - (L t + K t + e - Q/t^2)| ≤ C/t^4 ∧
    |Real.log (Z.none t) - ((V+W)/t^3)| ≤ C/t^4 ∧
    |Real.log (Z.prior t) - (L t + d - R/t^2 + A*W/t^3)| ≤ C/t^4 ∧
    |Real.log (Z.last t) - (K t - S/t^2 + U/t^3)| ≤ C/t^4

theorem combine_sectors (Z : Four) (L K : ℝ → ℝ)
    (d e Q R S U V W A C t₀ : ℝ)
    (H5 : SectorEstimates Z L K d e Q R S U V W A C t₀) :
    TwoTerm (fun t => Real.log (Z.omega t)) (e-d) (R+S-Q)
      (-(A-1)*W-(U-V)) (4*C) t₀ := by
  intro t ht hp
  obtain ⟨ha,hb,hc,hd,h₁,h₂,h₃,h₄⟩ := H5 t ht hp
  simp only [Four.omega,oddsRatio,Real.log_div (mul_pos ha hb).ne' (mul_pos hc hd).ne',
    Real.log_mul ha.ne' hb.ne', Real.log_mul hc.ne' hd.ne']
  obtain ⟨h₁l,h₁r⟩ := abs_le.mp h₁
  obtain ⟨h₂l,h₂r⟩ := abs_le.mp h₂
  obtain ⟨h₃l,h₃r⟩ := abs_le.mp h₃
  obtain ⟨h₄l,h₄r⟩ := abs_le.mp h₄
  simp only [div_eq_mul_inv] at *
  apply abs_le.mpr
  constructor <;> linarith

theorem sector_example : SectorEstimates
    ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
    (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0 0 0 1 0 0 := by
  intro t _ _
  simp

/-- Even the exact order O(X^-2) does not suffice for arbitrarily
    unequal rates. Take x₁=t², x₂=t⁶ and a benefit 1/x₂. -/
theorem unequal_scale :
    TwoTerm (fun t => -(1/t^4)) 0 0 0 1 0 ∧
    ∀ t : ℝ, 1 < t → 1/t^6 - 1/t^4 < 0 := by
  constructor
  · intro t _ ht
    have h : (0 : ℝ) ≤ 1/t^4 := by positivity
    simp [abs_of_pos ht]
  · intro t ht
    have h : 0 < t := by linarith
    have h2 : t^4 < t^6 := pow_lt_pow_right₀ ht (by decide)
    exact sub_neg.mpr (one_div_lt_one_div_of_lt (by positivity) h2)

end PHYS437.ManyBridges

