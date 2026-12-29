import PoseModel
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace PHYS437.PoseCompetition

theorem neg_prod {x y : ℝ} (hx : 0 < x) : x*y < 0 ↔ y < 0 := by
  simpa using (show x*y < x*0 ↔ y < 0 from mul_lt_mul_iff_right₀ hx)

/-- Factorization plus nonzero formal slopes certifies exactly two simple zeros. -/
def Crossings (q : Poly) (i j k l : ℝ) :=
  ∃ u v : ℝ, (i < u ∧ u < j) ∧ (k < v ∧ v < l) ∧
    q.b + 2*q.d*u < 0 ∧ 0 < q.b + 2*q.d*v ∧
    (∀ a, q.atX a = q.d*(a-u)*(a-v)) ∧
    (∀ a, q.atX a = 0 ↔ a = u ∨ a = v) ∧
    (∀ a, q.atX a < 0 ↔ u < a ∧ a < v)

theorem crossings {q : Poly} {i j k l : ℝ} (h : 0 < q.d)
    (ij : i < j) (jk : j < k) (kl : k < l)
    (hi : 0 < q.atX i) (hj : q.atX j < 0) (hk : q.atX k < 0) (hl : 0 < q.atX l) :
    Crossings q i j k l := by
  have hc : Continuous q.atX := by unfold Poly.atX; fun_prop
  obtain ⟨u,⟨iu,uj⟩,hu⟩ := intermediate_value_Icc' ij.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (q.atX j) (q.atX i) from ⟨hj.le,hi.le⟩)
  obtain ⟨v,⟨kv,vl⟩,hv⟩ := intermediate_value_Icc kl.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (q.atX k) (q.atX l) from ⟨hk.le,hl.le⟩)
  have uv : u < v := lt_of_le_of_lt uj (lt_of_lt_of_le jk kv)
  have hb : q.b + q.d*(u+v) = 0 := by
    apply (mul_eq_zero.mp (show (q.b + q.d*(u+v)) * (u-v) = 0 by
      unfold Poly.atX at hu hv
      linarith)).resolve_right (sub_ne_zero.mpr uv.ne)
  have fac (a : ℝ) : q.atX a = q.d*(a-u)*(a-v) := by
    unfold Poly.atX at hu ⊢
    linear_combination hu + (a-u)*hb
  refine ⟨u,v,⟨iu.lt_of_ne ?_, uj.lt_of_ne ?_⟩, ⟨kv.lt_of_ne ?_,vl.lt_of_ne ?_⟩,
    ?_,?_,fac,?_,?_⟩
  · exact fun e => hi.ne (by rw [e,hu])
  · exact fun e => hj.ne (by rw [← e,hu])
  · exact fun e => hk.ne (by rw [e,hv])
  · exact fun e => hl.ne (by rw [← e,hv])
  · linarith [mul_lt_mul_of_pos_left uv h]
  · linarith [mul_lt_mul_of_pos_left uv h]
  · intro a
    rw [fac a]
    simp [mul_eq_zero, h.ne', sub_eq_zero]
  · intro a
    rw [fac a, mul_assoc, neg_prod h, mul_neg_iff]
    simp only [sub_pos, sub_neg]
    grind

theorem noCrossings {q : Poly} (h : 0 < q.d) (disc : q.b^2 < 4*q.c*q.d) (a : ℝ) :
    0 < q.atX a := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*q.d by positivity)
  unfold Poly.atX
  linarith [sq_nonneg (2*q.d*a+q.b)]

theorem scan {g : Angle} {m n : Bath} {i j k l : ℝ} (hm : Good m) (hn : Good n)
    (h : Crossings (selected g m n) i j k l) :
    ∃ u v : ℝ, (i < u ∧ u < j) ∧ (k < v ∧ v < l) ∧
      ∀ a : ℝ, 0 < a → (p g n a 1 = p g m a 1 ↔ a = u ∨ a = v) ∧
        (p g n a 1 < p g m a 1 ↔ u < a ∧ a < v) := by
  obtain ⟨u,v,h1,h2,_,_,_,hz,hs⟩ := h
  refine ⟨u,v,h1,h2,fun a ha => ?_⟩
  have hD := mul_pos (denom g hn ha zero_lt_one) (denom g hm ha zero_lt_one)
  rw [← sub_eq_zero, ← sub_neg, delta_one g hm hn ha, div_eq_zero_iff, or_iff_left hD.ne',
      div_lt_iff₀ hD, zero_mul, hz, hs]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem threshold {g : Angle} {m n : Bath} {a lo hi : ℝ} (hm : Good m) (hn : Good n)
    (ha : 0 < a) (hlo : 0 < lo)
    (hd : a*(1-a)*tilt g m n < 0)
    (hl : 0 < (formation m n).atX a + lo*(a*(1-a)*tilt g m n))
    (hh : (formation m n).atX a + hi*(a*(1-a)*tilt g m n) < 0) :
    ∃ r : ℝ, (lo < r ∧ r < hi) ∧ 0 < r ∧ ∀ e : ℝ, 0 < e →
      (p g n a e < p g m a e ↔ r < e) ∧ (p g n a e = p g m a e ↔ r = e) := by
  let D := a*(1-a)*tilt g m n
  let F := (formation m n).atX a
  have d : 0 < -D := neg_pos.mpr hd
  have lr : lo < F / (-D) := (lt_div_iff₀ d).mpr (by unfold D F; linarith)
  refine ⟨F/(-D), ⟨lr,(div_lt_iff₀ d).mpr (by unfold D F; linarith)⟩,
    hlo.trans lr, fun e he => ?_⟩
  have hD := mul_pos (denom g hn ha he) (denom g hm ha he)
  rw [← sub_neg, ← sub_eq_zero, (delta g hm hn ha he).1, div_lt_iff₀ hD, zero_mul,
    neg_prod he, div_eq_zero_iff, or_iff_left hD.ne', mul_eq_zero,
    or_iff_right he.ne', div_lt_iff₀ d, div_eq_iff d.ne']
  unfold F D
  constructor <;> constructor <;> intro ht <;> linarith

end PHYS437.PoseCompetition
