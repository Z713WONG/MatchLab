import ContactSynergy.Lengths
import Mathlib.Analysis.Convex.Deriv
namespace PHYS437.ContactSynergy
open Real Set
noncomputable section

def bathOcc (p f t : ℝ) := p*exp (t*f)/(1-p+p*exp (t*f))

def logGap (M : ℝ → ℝ) (p f G t : ℝ) :=
  (2/3)*(log (M t) - log (1-p+p*exp (t*f))) - t*G/2.2

/-- M is the normalized exponential moment over capture.
m and v denote its tilted mean and variance in one-crowder units. -/
def H5 (M m v : ℝ → ℝ) (p f G : ℝ) : Prop :=
  M 0 = 1 ∧ exp 0.35 ≤ 1.42 ∧
  ∀ t ∈ Icc (0:ℝ) 0.2, 0 < M t ∧
    ((f = 1.75 ∧ G ∈ Icc 4.2044 4.2048 ∧ m t ∈ Icc 3.37 3.60) ∨
     (f = 1.375 ∧ G ∈ Icc 3.3575 3.3580 ∧ m t ∈ Icc 2.70 2.90)) ∧
    v t ∈ Icc 0 0.215 ∧
    HasDerivAt (logGap M p f G) ((2/3)*(m t-f*bathOcc p f t)-G/2.2) t ∧
    HasDerivAt (deriv (logGap M p f G)) ((2/3)*(v t-f^2*(bathOcc p f t*(1-bathOcc p f t)))) t

theorem gap_zero {M : ℝ → ℝ} {p f G : ℝ} (h : M 0 = 1) :
    logGap M p f G 0 = 0 := by
  simp [logGap, h]

theorem gap_ratio {M : ℝ → ℝ} {t p f G : ℝ}
    (hm : 0 < M t) (hp : 0 < p) (hu : p < 1) :
    exp (logGap M p f G t) =
    (M t/(1-p+p*exp (t*f))) ^ (2/3:ℝ) / lengthH t G := by
  have h := sub_pos.mpr hu
  rw [logGap, exp_sub, lengthH, Real.rpow_def_of_pos (by positivity),
    Real.log_div hm.ne' (by positivity), mul_comm (2/3:ℝ)]

theorem loading_comparison {M m v : ℝ → ℝ} {p f G : ℝ} (hp : p ∈ Icc 0.2 0.5)
    (h : H5 M m v p f G) :
    StrictConcaveOn ℝ (Icc 0 0.2) (logGap M p f G) ∧
    (p = 0.2 → StrictMonoOn (logGap M p f G) (Icc 0 0.2)) ∧
    (p = 0.5 → StrictAntiOn (logGap M p f G) (Icc 0 0.2)) := by
  obtain ⟨pl,pu⟩ := hp
  obtain ⟨_,hex,h⟩ := h
  have hc : ContinuousOn (logGap M p f G) (Icc 0 0.2) :=
    fun x hx => (h x hx).2.2.2.1.continuousAt.continuousWithinAt
  have occ : ∀ t ∈ Icc (0:ℝ) 0.2,
      p ≤ bathOcc p f t ∧ bathOcc p f t ≤ 0.8 ∧
        (p = 0.2 → bathOcc p f t ≤ 0.263) := by
    intro t ht
    have hf : f = 1.75 ∨ f = 1.375 := (h t ht).2.1.imp And.left And.left
    have tl := ht.1
    have tu := ht.2
    have he : 1 ≤ exp (t*f) := Real.one_le_exp_iff.mpr (by rcases hf with rfl|rfl <;> nlinarith)
    have hu : exp (t*f) ≤ 1.42 := le_trans (Real.exp_le_exp.mpr
      (by rcases hf with rfl|rfl <;> nlinarith)) hex
    have pp : 0 < p := by linarith
    have hd : 0 < 1-p+p*exp (t*f) := by
      have : 0 < 1-p := by linarith
      positivity
    rw [bathOcc, le_div_iff₀ hd, div_le_iff₀ hd, div_le_iff₀ hd]
    refine ⟨?_,?_,?_⟩
    · linarith [mul_nonneg (mul_nonneg pp.le (show 0 ≤ 1-p by linarith)) (sub_nonneg.mpr he)]
    · linarith [mul_le_mul pu hu (exp_pos _).le (by norm_num)]
    · intro e
      subst p
      linarith
  refine ⟨strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hc ?_, ?_, ?_⟩
  · intro t ht
    have ht' := interior_subset ht
    obtain ⟨_,hq,⟨_,hv⟩,_,h2⟩ := h t ht'
    obtain ⟨l,u,_⟩ := occ t ht'
    have var : 0.16 ≤ bathOcc p f t*(1-bathOcc p f t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (pl.trans l)) (sub_nonneg.mpr u)]
    change deriv (deriv _) t < 0
    rw [h2.deriv]
    rcases hq with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith
  · intro ep
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro t ht
    obtain ⟨_,hq,_,h1,_⟩ := h t (interior_subset ht)
    have hu := (occ t (interior_subset ht)).2.2 ep
    rw [h1.deriv, show (2.2:ℝ) = 11/5 by norm_num, div_div_eq_mul_div]
    rcases hq with ⟨rfl,⟨_,_⟩,_,_⟩|⟨rfl,⟨_,_⟩,_,_⟩ <;> linarith
  · intro ep
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro t ht
    obtain ⟨_,hq,_,h1,_⟩ := h t (interior_subset ht)
    have hl := (occ t (interior_subset ht)).1
    rw [h1.deriv, show (2.2:ℝ) = 11/5 by norm_num, div_div_eq_mul_div]
    rcases hq with ⟨rfl,⟨_,_⟩,_,_⟩|⟨rfl,⟨_,_⟩,_,_⟩ <;> linarith

theorem loading_order {M m v : ℝ → ℝ} {p f G t : ℝ} (hp : p ∈ Icc 0.2 0.5)
    (h : H5 M m v p f G) (ht : t ∈ Ioc 0 0.2) :
    (p = 0.2 → lengthH t G < (M t/(1-p+p*exp (t*f))) ^ (2/3:ℝ)) ∧
    (p = 0.5 → (M t/(1-p+p*exp (t*f))) ^ (2/3:ℝ) < lengthH t G) := by
  have ht' : t ∈ Icc 0 0.2 := ⟨ht.1.le,ht.2⟩
  have h₀ : (0:ℝ) ∈ Icc 0 0.2 := by norm_num
  have pp : 0 < p := by linarith [hp.1]
  have pu : p < 1 := by linarith [hp.2]
  have hr := gap_ratio (G:=G) (f:=f) (h.2.2 t ht').1 pp pu
  have positive : 0 < lengthH t G := exp_pos _
  obtain ⟨_,inc,dec⟩ := loading_comparison hp h
  constructor
  · intro ep
    have hx := Real.exp_lt_exp.mpr (inc ep h₀ ht' ht.1)
    rw [gap_zero h.1, exp_zero, hr, one_lt_div positive] at hx
    exact hx
  · intro ep
    have hx := Real.exp_lt_exp.mpr (dec ep h₀ ht' ht.1)
    rw [gap_zero h.1, exp_zero, hr, div_lt_one positive] at hx
    exact hx

end
end PHYS437.ContactSynergy
