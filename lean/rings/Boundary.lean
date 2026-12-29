import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace PHYS437.RingOptimization

open Set

def Root (B q v : ℝ) : Prop := 0 < v ∧ v < 1 ∧ B * (1 - q*v) * (1-v) = v

def numerator (u v : ℝ) := 1-(u+v)-(8+3*(u+v))*(u*v)-(u*v)^2

def E (q v : ℝ) := numerator (q*v) v / ((1+(q*v+v)+q*v*v)*(1-q*v*v))

variable {B q r v w : ℝ}

theorem root_order (hB : 1 ≤ B) (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hv : Root B q v) (hw : Root B r w) (hqr : q ≤ r) : w ≤ v := by
  obtain ⟨v0,v1,ev⟩ := hv
  obtain ⟨w0,w1,ew⟩ := hw
  by_contra! h
  have h1 : 0 ≤ 1-q*v := by nlinarith [hq.2]
  have h2 := mul_le_mul hqr h.le v0.le hr.1
  have b0 : 0 ≤ B := by linarith
  have aux := mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left h2 1) b0)
    (sub_le_sub_left h.le 1) (sub_nonneg.mpr w1.le) (mul_nonneg b0 h1)
  linarith

theorem root_unique (hB : 1 ≤ B) (hq : q ∈ Icc (0 : ℝ) 1) : ∃! v, Root B q v := by
  let f := fun x : ℝ => B * (1-q*x) * (1-x) - x
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) cf.continuousOn
    (show 0 ∈ Icc (f 1) (f 0) by simp [f]; linarith)
  dsimp [f] at h
  have rt : Root B q x := by
    refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_, sub_eq_zero.mp h⟩
    · intro e; rw [← e] at h; simp at h; linarith
    · intro e; rw [e] at h; norm_num at h
  exact ⟨x,rt,fun y hy => le_antisymm (root_order hB hq hq rt hy le_rfl)
    (root_order hB hq hq hy rt le_rfl)⟩

theorem numerator_strict (hB : 1 ≤ B) (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hv : Root B q v) (hw : Root B r w) (hqr : q < r) :
    numerator (r*w) w < numerator (q*v) v := by
  have h := root_order hB hq hr hv hw hqr.le
  obtain ⟨v0,v1,ev⟩ := hv
  obtain ⟨w0,w1,ew⟩ := hw
  have b0 : 0 < B := by linarith
  have p : 0 < B*(1-v)*(1-w) := by have := sub_pos.mpr v1; have := sub_pos.mpr w1; positivity
  have e : B*(1-v)*(1-w)*(r*w-q*v) = v-w := by
    linarith only [congrArg (fun z : ℝ => z*(1-w)) ev, congrArg (fun z : ℝ => z*(1-v)) ew]
  have hvw : w < v := h.lt_of_ne (by
    intro he; subst w
    have hpos : 0 < r*v-q*v := by nlinarith
    linarith [mul_pos p hpos])
  have hu : 0 < r*w-q*v := pos_of_mul_pos_right (by linarith : 0 < B*(1-v)*(1-w)*(r*w-q*v)) p.le
  have hlt : B*(1-v)*(1-w) < 1 := by
    have he : 1-v ≤ 1-r*w := by nlinarith [hr.2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he b0.le)
      (sub_nonneg.mpr w1.le)) (ew.trans_lt w1)
  have hs : q*v+v < r*w+w := by linarith [mul_lt_mul_of_pos_right hlt hu]
  have qv : q*v ≤ w := by nlinarith [hr.2]
  have ht : q*v*v < r*w*w := by
    nlinarith only [mul_lt_mul_of_pos_right hs w0, mul_nonneg (sub_nonneg.mpr qv)
      (sub_nonneg.mpr h)]
  have qt := mul_nonneg (mul_nonneg hq.1 v0.le) v0.le
  have qu := mul_nonneg hq.1 v0.le
  unfold numerator
  nlinarith only [hs, ht, qt, mul_le_mul (show 8+3*(q*v+v) ≤ 8+3*(r*w+w) by linarith)
    ht.le qt (show 0 ≤ 8+3*(r*w+w) by linarith)]

def upper (B u : ℝ) := B*(1-u)/(1+B*(1-u))

theorem critical_exists (hB : 1 ≤ B) :
    ∃ Q ∈ Ioo (0 : ℝ) 1, ∃ v, Root B Q v ∧ numerator (Q*v) v = 0 := by
  obtain ⟨d,⟨d0,d1,de⟩,_⟩ := root_unique hB (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  rw [one_mul] at de
  have b0 : 0 < B := by linarith
  have den (u : ℝ) (hu : u ∈ Icc (0 : ℝ) d) : 0 < 1+B*(1-u) :=
    by have hp : 0 < 1-u := (by linarith [hu.2]); positivity
  have cd : ContinuousOn (upper B) (Icc 0 d) :=
    by unfold upper; apply ContinuousOn.div (f := fun u => B*(1-u)) (g := fun u => 1+B*(1-u))
       · fun_prop
       · fun_prop
       · exact fun u hu => (den u hu).ne'
  let f := fun u => numerator u (upper B u)
  have cf : ContinuousOn f (Icc 0 d) := by unfold f numerator; fun_prop
  have ud : upper B d = d := (div_eq_iff (den d ⟨d0.le,le_rfl⟩).ne').mpr (by linarith)
  have fd : f d < 0 := by
    have hd : (1-d)*(1-d) ≤ d := by nlinarith only [de, mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg (1-d))]
    have h3 : 1/3 ≤ d := by nlinarith
    dsimp [f,numerator]
    rw [ud]
    nlinarith [sq_nonneg (d*d), mul_nonneg d0.le (mul_self_nonneg d)]
  have f0 : 0 < f 0 := by
    simp [f,numerator,upper]
    exact (div_lt_one (by linarith : 0 < 1+B)).mpr (by linarith)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' d0.le cf (show 0 ∈ Icc (f d) (f 0) from ⟨fd.le,f0.le⟩)
  have u0 : 0 < u := hu.1.lt_of_ne (by intro e; subst u; linarith)
  have ud' : u < d := hu.2.lt_of_ne (by intro e; subst u; linarith)
  let v := upper B u
  have dv : d < v := by
    apply (lt_div_iff₀ (den u hu)).mpr
    linarith only [de, mul_pos (mul_pos b0 (sub_pos.mpr ud')) (sub_pos.mpr d1)]
  have v0 := d0.trans dv
  have v1 : v < 1 := (div_lt_iff₀ (den u hu)).mpr (by linarith)
  refine ⟨u/v, ⟨div_pos u0 v0, (div_lt_one v0).mpr (ud'.trans dv)⟩, v, ?_⟩
  unfold Root
  rw [div_mul_cancel₀ _ v0.ne']
  have eq : v*(1+B*(1-u)) = B*(1-u) := div_mul_cancel₀ _ (den u hu).ne'
  exact ⟨⟨v0,v1,by linarith only [eq]⟩,he⟩


def Critical (B Q : ℝ) := Q ∈ Ioo (0 : ℝ) 1 ∧ ∃ v, Root B Q v ∧ E Q v = 0

theorem denominator_pos (hq : q ∈ Ioo (0 : ℝ) 1) (hv : Root B q v) :
    0 < (1+(q*v+v)+q*v*v)*(1-q*v*v) := by
  obtain ⟨v0,v1,_⟩ := hv
  have q0 := hq.1
  have h : q*v < 1 := by nlinarith [hq.2]
  have h' : 0 < 1-q*v*v := by nlinarith
  positivity

theorem boundary_classification {Q : ℝ} (hB : 1 ≤ B) (hQ : Critical B Q)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hv : Root B q v) :
    (0 < E q v ↔ q < Q) ∧ (E q v = 0 ↔ q = Q) ∧ (E q v < 0 ↔ Q < q) ∧
    (E q v ≤ 0 ↔ Q ≤ q) := by
  obtain ⟨hQ, w, hw, he⟩ := hQ
  have den := denominator_pos hq hv
  have hz : numerator (Q*w) w = 0 := (div_eq_zero_iff.mp he).resolve_right
    (denominator_pos hQ hw).ne'
  have cq : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
  have cQ : Q ∈ Icc (0 : ℝ) 1 := ⟨hQ.1.le,hQ.2.le⟩
  rcases lt_trichotomy q Q with h|h|h
  · have hp : 0 < E q v := div_pos (hz ▸ numerator_strict hB cq cQ hv hw h : 0 < numerator (q*v) v) den
    simp [h, hp, hp.ne', h.ne, not_lt.mpr hp.le, not_lt.mpr h.le, not_le.mpr hp, not_le.mpr h]
  · subst q
    have heq := (root_unique hB cQ).unique hv hw
    subst v
    simp [he]
  · have hn : E q v < 0 := div_neg_of_neg_of_pos
      ((numerator_strict hB cQ cq hw hv h).trans_eq hz) den
    simp [h,hn,hn.ne,h.ne',not_lt.mpr hn.le,not_lt.mpr h.le,hn.le,h.le]

theorem unique_boundary (hB : 1 ≤ B) : ∃! Q, Critical B Q := by
  obtain ⟨Q,hQ,w,hw,he⟩ := critical_exists hB
  have hc : Critical B Q := ⟨hQ,w,hw,by unfold E; rw [he, zero_div]⟩
  refine ⟨Q,hc,?_⟩
  rintro q ⟨hq,v,hv,h⟩
  exact (boundary_classification hB hc hq hv).2.1.mp h

end PHYS437.RingOptimization
