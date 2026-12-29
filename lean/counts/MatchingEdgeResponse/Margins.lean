import MatchingEdgeResponse.Params
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Family
open Filter Topology

def radius (a b : ℝ) := Real.sqrt (1+2*(a+b)+(b-a)^2)
def edgeLimit (a b : ℝ) := (1 - 1/radius a b - (b-a)/radius a b)/2
def meanLimit (a b : ℝ) := (1 - 1/radius a b)/2

theorem radius_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < radius a b := by
  unfold radius
  positivity

theorem radius_symm (a b : ℝ) : radius a b = radius b a := by
  unfold radius
  congr 1
  ring

theorem strict_limits {W B : ℝ} (hw : 0 < W) (hb : W < B) :
    edgeLimit W B < edgeLimit W W ∧ edgeLimit W W < edgeLimit B W ∧
    meanLimit W W < meanLimit W B ∧ meanLimit W W < meanLimit B W := by
  have hp := hw.trans hb
  have hd := sub_pos.mpr hb
  have h0 := radius_pos hw hw
  have h1 := radius_pos hw hp
  have sq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      (radius x y)^2 = 1 + 2*(x+y)+(y-x)^2 := Real.sq_sqrt (by positivity)
  have he : radius W W < radius W B := by
    by_contra! h
    have := mul_self_le_mul_self h1.le h
    nlinarith [sq W W hw hw,sq W B hw hp,sq_nonneg (B-W)]
  have hh : radius W B < (1+(B-W))*radius W W := by
    by_contra! h
    have hl := mul_self_le_mul_self (by positivity : 0 ≤ (1+(B-W))*radius W W) h
    have hg : (1+(B-W))^2*(radius W W)^2-(radius W B)^2 =
        4*W*(2*(B-W)+(B-W)^2) := by
      rw [sq W W hw hw,sq W B hw hp]
      ring
    have hk : 0 < 4*W*(2*(B-W)+(B-W)^2) := by positivity
    linarith only [hl,hg,hk]
  have hi : 1 / radius W B < 1 / radius W W := one_div_lt_one_div_of_lt h0 he
  have hj : 1 / radius W W < (1+(B-W)) / radius W B := by
    rw [div_lt_div_iff₀ h0 h1, one_mul]
    exact hh
  have hk := div_pos hd h1
  unfold edgeLimit meanLimit
  rw [radius_symm B W, sub_self, zero_div]
  rw [add_div] at hj
  rw [show W-B = -(B-W) by ring, neg_div]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem gap_limit {B q : ℝ} :
    edgeLimit B (B*q) - edgeLimit (B*q) B = J B q := by
  unfold edgeLimit
  rw [radius_symm B (B*q)]
  have he : radius (B*q) B = Real.sqrt (1 + 2*B*(1+q) + B^2*(1-q)^2) := by
    unfold radius
    congr 1
    ring
  rw [he, J]
  ring

theorem edge_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun x => edgeLimit x b) a ∧ ContinuousAt (edgeLimit b) a ∧
    ContinuousAt (fun x => meanLimit x b) a ∧ ContinuousAt (meanLimit b) a := by
  have h1 := (radius_pos ha hb).ne'
  have h2 := (radius_pos hb ha).ne'
  have h3 : ContinuousAt (fun x => radius x b) a := by unfold radius; fun_prop
  have h4 : ContinuousAt (fun x => radius b x) a := by unfold radius; fun_prop
  unfold edgeLimit meanLimit
  constructor
  · fun_prop (disch := assumption)
  constructor
  · fun_prop (disch := assumption)
  constructor <;> fun_prop (disch := assumption)

theorem choose_level {B q h : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hq' : q < 1) (hh : 0 < h) :
    ∃ a, B*q < a ∧ a < B ∧
      edgeLimit a B < edgeLimit (B*q) (B*q) ∧ edgeLimit (B*q) (B*q) < edgeLimit B a ∧
      meanLimit (B*q) (B*q) < meanLimit a B ∧ meanLimit (B*q) (B*q) < meanLimit B a ∧
      J B q - h < edgeLimit B a - edgeLimit a B := by
  have hb := zero_lt_one.trans_le hB
  have hw := mul_pos hb hq
  have hwb := mul_lt_of_lt_one_right hb hq'
  obtain ⟨h1,h2,h3,h4⟩ := strict_limits hw hwb
  obtain ⟨e1,e2,m1,m2⟩ := edge_cont hw hb
  have h5 : J B q - h < edgeLimit B (B*q) - edgeLimit (B*q) B := by
    rw [gap_limit]
    exact sub_lt_self _ hh
  have good : ∀ᶠ a in 𝓝 (B*q), a < B ∧
      edgeLimit a B < edgeLimit (B*q) (B*q) ∧ edgeLimit (B*q) (B*q) < edgeLimit B a ∧
      meanLimit (B*q) (B*q) < meanLimit a B ∧ meanLimit (B*q) (B*q) < meanLimit B a ∧
      J B q - h < edgeLimit B a - edgeLimit a B := by
    exact (eventually_lt_nhds hwb).and ((e1.tendsto.eventually_lt tendsto_const_nhds h1).and
      ((tendsto_const_nhds.eventually_lt e2.tendsto h2).and
      ((tendsto_const_nhds.eventually_lt m1.tendsto h3).and
      ((tendsto_const_nhds.eventually_lt m2.tendsto h4).and
      (tendsto_const_nhds.eventually_lt (e2.tendsto.sub e1.tendsto) h5)))))
  have above : ∀ᶠ a in 𝓝[>] (B*q), B*q < a := self_mem_nhdsWithin
  exact (above.and (good.filter_mono nhdsWithin_le_nhds)).exists

end MatchingEdgeResponse.Family
