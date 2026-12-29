import Bounds
open MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace
noncomputable section
namespace PHYS437.ExclusionGeometry

def gentle (D : ℝ) (p q r : Space) :=
  23/25 * D^2 ≤ ⟪q-p,r-q⟫_ℝ

theorem turn_bound {D δ : ℝ} {p q r : Space} (hd : 0 < D)
    (hδ : δ ∈ Icc 0 π) (h : ⟪q-p,r-q⟫_ℝ = D^2*Real.cos δ) :
    gentle D p q r ↔ δ ≤ 2*Real.arcsin (1/5) := by
  have e : Real.cos (2*Real.arcsin (1/5)) = 23/25 := by
    have hh := Real.sin_sq_eq_half_sub (Real.arcsin (1/5))
    rw [Real.sin_arcsin (by norm_num) (by norm_num)] at hh
    linarith
  have hc : 2*Real.arcsin (1/5) ∈ Icc 0 π :=
    ⟨by have := Real.arcsin_nonneg.mpr (show (0:ℝ) ≤ 1/5 by norm_num); linarith,
      by linarith [Real.arcsin_le_pi_div_two (1/5)]⟩
  unfold gentle
  rw [h, mul_comm (23/25), mul_le_mul_iff_right₀ (sq_pos_of_pos hd), ← e]
  exact Real.strictAntiOn_cos.le_iff_ge hc hδ

theorem near_cover {D : ℝ} (hd : 0 < D) {u v x : Space}
    (hu : ‖u‖ = D) (hv : ‖v‖ = D) (hg : ⟪u,v⟫_ℝ ≤ -(23/25)*D^2)
    (hx : ‖x-u‖ ≤ 5*D/2) (hy : ‖x-v‖ ≤ 5*D/2) : ‖x‖ ≤ 5*D/2 := by
  have w : ‖u+v‖ ≤ 2*D/5 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_add_sq_real, hu,hv]
    linarith
  have b : ⟪x,u+v⟫_ℝ ≤ ‖x‖*(2*D/5) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left w (norm_nonneg x))
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  rw [inner_add_right] at b
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, hu] at hx
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, hv] at hy
  by_contra! e
  nlinarith [mul_pos (sub_pos.mpr e) (show 0 < ‖x‖+21*D/10 by positivity)]

theorem far_cover {D : ℝ} (hd : 0 < D) {a b c x : Space}
    (ha : ‖a‖ = D) (hb : ‖b‖ = D) (hc : ‖c‖ = D)
    (ab : 23/25 * D^2 ≤ ⟪a,b⟫_ℝ) (bc : 23/25 * D^2 ≤ ⟪b,c⟫_ℝ)
    (hx : ‖x-(-a)‖ ≤ 5*D/2) (hy : ‖x-(b+c)‖ ≤ 5*D/2) : ‖x‖ ≤ 5*D/2 := by
  have w : ‖b+c-(46/25:ℝ) • a‖ ≤ 142/125 * D := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, norm_add_sq_real,
      real_inner_smul_right, inner_add_left, real_inner_comm a b, real_inner_comm a c,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<46/25), ha,hb,hc]
    have e := sq_nonneg ‖a+c-(46/25:ℝ) • b‖
    rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, inner_add_left,
      real_inner_comm b c, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<46/25),
      ha,hb,hc] at e
    linarith
  have f : ⟪x,b+c-(46/25:ℝ) • a⟫_ℝ ≤ ‖x‖*(142/125*D) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left w (norm_nonneg x))
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  rw [inner_sub_right, real_inner_smul_right] at f
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, norm_neg, ha, inner_neg_right] at hx
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, norm_add_sq_real, hb,hc] at hy
  by_contra! e
  nlinarith [mul_pos (sub_pos.mpr e) (show 0 < ‖x‖+17*D/10 by positivity)]


theorem protrusion {D : ℝ} (hd : 0 < D) {u v : Space}
    (hu : ‖u‖ = D) (hv : ‖v‖ = D) (hg : -(23/25)*D^2 < ⟪u,v⟫_ℝ) :
    ∃ x : Space, 5*D/2 < ‖x‖ ∧ ‖x-u‖ < 5*D/2 ∧ ‖x-v‖ < 5*D/2 := by
  have w : 2*D/5 < ‖u+v‖ := by
    rw [← sq_lt_sq₀ (by positivity) (norm_nonneg _), norm_add_sq_real, hu,hv]
    linarith
  have wp : 0 < ‖u+v‖ := by linarith
  let r := 5*D/2
  let f (t : ℝ) := t^2-t*‖u+v‖+D^2
  have e : f r < r^2 := by unfold f r; nlinarith
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨l,b,hb,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.continuousAt.eventually_lt continuousAt_const e)
  obtain ⟨t,ht,tb⟩ := exists_between hb.2
  have ht' : f t < r^2 := hsub ⟨hb.1.trans ht,tb⟩
  let x := (t/‖u+v‖) • (u+v)
  have tp : 0 < t := (show 0 < r by unfold r; positivity).trans ht
  have eq : ‖x‖ = t := by
    unfold x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos tp wp),
      div_mul_cancel₀ _ wp.ne']
  have sum : ⟪x,u⟫_ℝ + ⟪x,v⟫_ℝ = t*‖u+v‖ := by
    rw [← inner_add_right]
    unfold x
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have eqi : ⟪x,u⟫_ℝ = ⟪x,v⟫_ℝ := by
    unfold x
    rw [real_inner_smul_left,real_inner_smul_left,inner_add_left,inner_add_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u v,hu,hv,add_comm (D^2)]
  unfold f r at ht'
  refine ⟨x, by rw [eq]; exact ht, ?_, ?_⟩
  · rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, eq, hu]
    linarith
  · rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, eq, hv]
    linarith

theorem triple_iff {D : ℝ} (hd : 0 < D) {p q r : Space} (hp : dist p q = D)
    (hr : dist q r = D) :
    volume (lens p r (5*D/2) \ closedBall q (5*D/2)) = 0 ↔ gentle D p q r := by
  have hu : ‖p-q‖ = D := by rw [← dist_eq_norm,hp]
  have hv : ‖r-q‖ = D := by rw [← dist_eq_norm,dist_comm,hr]
  have eg : gentle D p q r ↔ ⟪p-q,r-q⟫_ℝ ≤ -(23/25)*D^2 := by
    unfold gentle
    rw [← neg_sub p q, inner_neg_left]
    constructor <;> intro h <;> linarith
  rw [eg]
  constructor
  · intro e
    by_contra! h
    obtain ⟨x,hx,h1,h2⟩ := protrusion hd hu hv h
    let U := (ball p (5*D/2) ∩ ball r (5*D/2)) \ closedBall q (5*D/2)
    have hn : U.Nonempty := by
      refine ⟨x+q,⟨?_,?_⟩,?_⟩
      · rw [mem_ball, dist_eq_norm, show x+q-p = x-(p-q) by abel]
        exact h1
      · rw [mem_ball, dist_eq_norm, show x+q-r = x-(r-q) by abel]
        exact h2
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
        exact hx.not_ge
    have hs : U ⊆ lens p r (5*D/2) \ closedBall q (5*D/2) :=
      fun _ hx => ⟨⟨ball_subset_closedBall hx.1.1,ball_subset_closedBall hx.1.2⟩,hx.2⟩
    have pos := ((isOpen_ball.inter isOpen_ball).sdiff isClosed_closedBall).measure_pos volume hn
    exact pos.ne' (measure_mono_null hs e)
  · intro hg
    have sub : lens p r (5*D/2) ⊆ closedBall q (5*D/2) := by
      rintro x ⟨a,b⟩
      rw [mem_closedBall, dist_eq_norm]
      apply near_cover hd hu hv hg
      · rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
        exact a
      · rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
        exact b
    rw [sdiff_eq_empty.mpr sub, measure_empty]


theorem outer_cover {D : ℝ} (hd : 0 < D) {p q r s : Space}
    (e : dist p q = D) (f : dist q r = D) (g : dist r s = D)
    (ab : gentle D p q r) (bc : gentle D q r s) :
    lens p s (5*D/2) ⊆ closedBall r (5*D/2) := by
  rintro x ⟨h1,h2⟩
  rw [mem_closedBall, dist_eq_norm]
  apply far_cover hd (a:=r-s) (b:=q-r) (c:=p-q)
  · rw [← dist_eq_norm,g]
  · rw [← dist_eq_norm,f]
  · rw [← dist_eq_norm,e]
  · rw [← neg_sub s r, ← neg_sub r q, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
    exact bc
  · rw [← neg_sub r q, ← neg_sub q p, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
    exact ab
  · rw [neg_sub,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact h2
  · rw [show q-r+(p-q) = p-r by abel,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact h1

theorem star_impossible {D : ℝ} (hd : 0 < D) {p q r s : Space}
    (e : dist p q = D) (f : dist q r = D) (g : dist q s = D)
    (a : gentle D p q r) (b : gentle D p q s) (c : gentle D r q s) : False := by
  have h := sq_nonneg ‖(q-p)-(r-q)-(s-q)‖
  rw [norm_sub_sq_real, inner_sub_left, norm_sub_sq_real,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm q p, dist_comm r q,
    dist_comm s q, e,f,g] at h
  unfold gentle at a b c
  rw [← neg_sub r q, inner_neg_left] at c
  nlinarith

end PHYS437.ExclusionGeometry
