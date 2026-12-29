import Pool
import Limits

noncomputable section
open Filter Topology
namespace PHYS437.ManyBridges

/-- S,T,P are the sector means of the target, spectator and joint kernels. -/
structure Moments where
  S : ℝ
  T : ℝ
  P : ℝ
  hs : 0 < S
  ht : 0 < T
  hp : 0 ≤ P

inductive Count | one | two

open Count

def target (m : Count) (o : Moments) (l : ℝ) :=
  match m with
  | one => o.S/4
  | two => o.S/2 + l*o.P/8

def vacant (m : Count) (o : Moments) (l : ℝ) :=
  match m with
  | one => 1+l*o.T/4
  | two => 1+l*o.T/2

def total (m : Count) (o : Moments) (l : ℝ) := vacant m o l + target m o l
def pOpen (m : Count) (o : Moments) (l : ℝ) := target m o l / total m o l
def full (m : Count) (c o : Moments) (l : ℝ) := total m c l / total m o l
def rule (m : Count) (c o : Moments) (l : ℝ) :=
  1 + pOpen m o l * (c.S/o.S - 1)

theorem occupancy_bounds (m : Count) (o : Moments) {l : ℝ} (hl : 0 ≤ l) :
    0 < pOpen m o l ∧ pOpen m o l < 1 := by
  have := o.hs
  have := o.ht
  have := o.hp
  have t : 0 < target m o l := by cases m <;> simp only [target] <;> positivity
  have v : 0 < vacant m o l := by cases m <;> simp only [vacant] <;> positivity
  exact ⟨div_pos t (add_pos v t), (div_lt_one (add_pos v t)).2 (lt_add_of_pos_left _ v)⟩

theorem calibrated (o : Moments) (h : o.S = 1) : pOpen one o 0 = 1/5 := by
  norm_num [pOpen,target,total,vacant,h]

/-- Enumerate free, target-only, spectator-only, and joint occupations.
    First-contact weights divided by the free standard weight are K/4. -/
theorem canonical_weights (F : ℝ) (hF : 0 < F) (o : Moments) (l : ℝ) :
    (F + F*o.S/4 + l*F*o.T/4) / F = total one o l ∧
    (F^2/2 + F*(F*o.S/4) + F*(l*F*o.T/4) + l*F^2*o.P/16) / (F^2/2) = total two o l ∧
    (F*(F*o.S/4) + l*F^2*o.P/16) / (F^2/2) = target two o l := by
  simp only [total,vacant,target]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem rule_quotient (m : Count) (c o : Moments) {l : ℝ} (hl : 0 ≤ l) :
    rule m c o l = (vacant m o l + target m o l * (c.S/o.S)) / total m o l := by
  have := o.hs
  have := o.ht
  have := o.hp
  have z : 0 < total m o l := by cases m <;> simp only [total,vacant,target] <;> positivity
  unfold rule pOpen
  field_simp
  unfold total
  ring

theorem zero_strength (m : Count) (c o : Moments) : rule m c o 0 = full m c o 0 := by
  rw [rule_quotient _ _ _ le_rfl, full]
  congr 1
  have := o.hs
  cases m <;> simp [vacant,target,total] <;> field_simp

theorem disjoint_exact (m : Count) (c o : Moments) {l : ℝ} (hl : 0 ≤ l)
    (ht : c.T = o.T) (hc : c.P = c.S*c.T) (ho : o.P = o.S*o.T) :
    rule m c o l = full m c o l := by
  rw [rule_quotient _ _ _ hl, full]
  congr 1
  have := o.hs
  cases m <;> simp only [vacant,target,total,hc,ho,ht] <;> field_simp

theorem effective_control (c o : Moments) {l : ℝ} (hl : 0 ≤ l) :
    rule one c o l = full one { c with T := o.T, ht := o.ht } o l := by
  rw [rule_quotient _ _ _ hl, full]
  congr 1
  have := o.hs
  simp only [vacant,target,total]
  field_simp

structure Response where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  ha : 0 < a
  hb : 0 < b
  hu : 0 < u
  hv : 0 < v

def Response.eval (r : Response) (l : ℝ) := (r.a + l*r.b) / (r.u + l*r.v)
def Response.limit (r : Response) := r.b / r.v

def base (m : Count) (o : Moments) := total m o 0
def slope (m : Count) (o : Moments) :=
  match m with
  | one => o.T/4
  | two => o.T/2 + o.P/8

def affine (m : Count) (c o : Moments) : Response :=
  ⟨base m c, slope m c, base m o, slope m o,
    by have := c.hs; cases m <;> simp [base,total,vacant,target] <;> positivity,
    by have := c.ht; have := c.hp; cases m <;> simp [slope] <;> positivity,
    by have := o.hs; cases m <;> simp [base,total,vacant,target] <;> positivity,
    by have := o.ht; have := o.hp; cases m <;> simp [slope] <;> positivity⟩

def approx (m : Count) (c o : Moments) : Response :=
  { affine m c o with
    b := match m with
    | one => o.T/4
    | two => o.T/2 + o.P/8 * (c.S/o.S)
    hb := by have := o.ht; have := o.hp; have := c.hs; have := o.hs
             cases m <;> dsimp only <;> positivity }

theorem affine_full (m : Count) (c o : Moments) (l : ℝ) :
    full m c o l = (affine m c o).eval l := by
  cases m <;> simp only [full,affine,Response.eval,base,total,target,vacant,slope] <;> ring

theorem affine_rule (m : Count) (c o : Moments) {l : ℝ} (hl : 0 ≤ l) :
    rule m c o l = (approx m c o).eval l := by
  rw [rule_quotient _ _ _ hl]
  have := o.hs
  cases m <;> simp only [approx,affine,Response.eval,base,total,target,vacant,slope]
  all_goals congr 1 <;> field_simp <;> ring

def ratio (r s : Response) (l : ℝ) := s.eval l / r.eval l

def constantCoeff (r s : Response) := s.a*r.u - r.a*s.u
def linearCoeff (r s : Response) := s.a*r.v + s.b*r.u - r.a*s.v - r.b*s.u
def quadCoeff (r s : Response) := s.b*r.v - r.b*s.v

theorem quadratic_test (r s : Response) {l : ℝ} (hl : 0 ≤ l) :
    1 < ratio r s l ↔ 0 < constantCoeff r s + l*linearCoeff r s + l^2*quadCoeff r s := by
  have := r.ha
  have := r.hb
  have := r.hu
  have := r.hv
  have := s.hu
  have := s.hv
  have hr : 0 < r.u+l*r.v := by positivity
  have hs : 0 < s.u+l*s.v := by positivity
  have hz : 0 < r.eval l := by unfold Response.eval; positivity
  rw [ratio, one_lt_div hz, Response.eval, Response.eval, div_lt_div_iff₀ hr hs]
  unfold constantCoeff linearCoeff quadCoeff
  constructor <;> intro h <;> linarith

theorem all_strengths (r s : Response) (ha : 0 < constantCoeff r s)
    (hb : 0 ≤ linearCoeff r s) (hc : 0 ≤ quadCoeff r s) :
    ∀ l : ℝ, 0 ≤ l → 1 < ratio r s l := by
  intro l hl
  exact (quadratic_test r s hl).2 (by positivity)

theorem quadratic_cancel (c o e p : Moments) :
    quadCoeff (approx one c o) (approx one e p) = 0 := by
  simp only [quadCoeff,approx,affine,slope]
  ring

theorem Response.tendsto (r : Response) :
    Tendsto r.eval atTop (𝓝 r.limit) := by
  have t : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h (a b : ℝ) : Tendsto (fun l : ℝ => l⁻¹*a+b) atTop (𝓝 b) := by
    simpa using (t.mul_const a).add_const b
  apply ((h r.a r.b).div (h r.u r.v) r.hv.ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  simp only [Pi.div_apply,eval]
  rw [← mul_div_mul_left _ _ hl.ne']
  congr 1 <;> field_simp

theorem ratio_limit (r s : Response) :
    Tendsto (ratio r s) atTop (𝓝 (s.limit / r.limit)) :=
  s.tendsto.div r.tendsto (div_pos r.hb r.hv).ne'

theorem rule_limit (c o e p : Moments) :
    Tendsto (fun l => rule one e p l / rule one c o l) atTop (𝓝 1) := by
  have h := ratio_limit (approx one c o) (approx one e p)
  have k (a b : Moments) : (approx one a b).limit = 1 := by
    simp only [Response.limit,approx,affine,slope]
    exact div_self (div_pos b.ht (by norm_num : (0:ℝ)<4)).ne'
  rw [k, k, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
  rw [affine_rule _ _ _ hl, affine_rule _ _ _ hl]
  rfl

end PHYS437.ManyBridges

