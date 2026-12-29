import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Real Finset
namespace PHYS437.EnsembleIdentities
variable {ι : Type*} [Fintype ι]

def Z (w : ι → ℝ) : ℝ := ∑ i, w i

def avg (w g : ι → ℝ) : ℝ := (∑ i, w i * g i) / Z w

def cov (w f g : ι → ℝ) : ℝ := avg w (fun i => f i * g i) - avg w f * avg w g

def Score (w : ℝ → ι → ℝ) (s : ι → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun x => w x i) (w t i * s i) t

theorem partition_deriv {w : ℝ → ι → ℝ} {s : ι → ℝ} {t : ℝ} (h : Score w s t) :
    HasDerivAt (fun x => Z (w x)) (∑ i, w t i * s i) t :=
  HasDerivAt.fun_sum (A := fun i x => w x i) (fun i _ => h i)

theorem avg_deriv {w : ℝ → ι → ℝ} {s : ι → ℝ} {t : ℝ} (h : Score w s t)
    (hp : 0 < Z (w t)) (g : ι → ℝ) :
    HasDerivAt (fun x => avg (w x) g) (cov (w t) s g) t := by
  have hm : HasDerivAt (fun x => ∑ i, w x i * g i)
      (∑ i, w t i * (s i * g i)) t := by
    apply HasDerivAt.fun_sum (A := fun i x => w x i * g i)
    intro i _
    simpa only [mul_assoc] using (h i).mul_const (g i)
  unfold cov avg
  convert hm.div (partition_deriv h) hp.ne' using 1
  field_simp

structure Cell (ι : Type*) where
  mass : ι → ℝ
  count : ι → ℕ
  volume : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  support : ∃ i, 0 < mass i

def weight (a : Cell ι) (p t : ℝ) (i : ι) : ℝ :=
  a.mass i * exp (a.volume i * p + (a.count i : ℝ) * t)

def load (a : Cell ι) (i : ι) : ℝ := a.count i

theorem weight_pos (a : Cell ι) (p t : ℝ) : 0 < Z (weight a p t) := by
  obtain ⟨i, hi⟩ := a.support
  exact Finset.sum_pos' (fun j _ => mul_nonneg (a.nonneg j) (exp_pos _).le)
    ⟨i, mem_univ i, mul_pos hi (exp_pos _)⟩

omit [Fintype ι] in
theorem supply_score (a : Cell ι) (p t : ℝ) : Score (weight a p) (load a) t := by
  intro i
  have d := (((hasDerivAt_id' t).const_mul (load a i)).const_add (a.volume i * p)).exp
  simpa only [load, weight, mul_one, mul_assoc] using d.const_mul (a.mass i)

omit [Fintype ι] in
theorem volume_score (a : Cell ι) (p t : ℝ) :
    Score (fun x => weight a x t) a.volume p := by
  intro i
  have d := (((hasDerivAt_id' p).const_mul (a.volume i)).add_const (load a i * t)).exp
  simpa only [load, weight, mul_one, mul_assoc] using d.const_mul (a.mass i)

theorem logPartition_hasDerivAt (a : Cell ι) (p t : ℝ) :
    HasDerivAt (fun x => log (Z (weight a p x))) (avg (weight a p t) (load a)) t :=
  (partition_deriv (supply_score a p t)).log (weight_pos a p t).ne'

theorem logVolume_hasDerivAt (a : Cell ι) (p t : ℝ) :
    HasDerivAt (fun x => log (Z (weight a x t))) (avg (weight a p t) a.volume) p :=
  (partition_deriv (volume_score a p t)).log (weight_pos a p t).ne'

theorem maxwell (a : Cell ι) (p t : ℝ) :
    HasDerivAt (fun x => avg (weight a x t) (load a))
      (cov (weight a p t) a.volume (load a)) p ∧
    HasDerivAt (fun x => avg (weight a p x) a.volume)
      (cov (weight a p t) a.volume (load a)) t := by
  refine ⟨avg_deriv (volume_score a p t) (weight_pos a p t) _, ?_⟩
  have h := avg_deriv (supply_score a p t) (weight_pos a p t) a.volume
  unfold cov at *
  rw [mul_comm (avg _ (load a)), show (fun i => load a i * a.volume i) =
    (fun i => a.volume i * load a i) by funext i; ring] at h
  exact h

def law (a : Cell ι) (p t : ℝ) (i : ι) : ℝ := weight a p t i / Z (weight a p t)

theorem law_normalized (a : Cell ι) (p t : ℝ) :
    (∀ i, 0 ≤ law a p t i) ∧ ∑ i, law a p t i = 1 := by
  refine ⟨fun i => div_nonneg (mul_nonneg (a.nonneg i) (exp_pos _).le)
    (weight_pos a p t).le, ?_⟩
  unfold law
  rw [← Finset.sum_div]
  exact div_self (weight_pos a p t).ne'

def pgf (a : Cell ι) (p t r : ℝ) : ℝ := ∑ i, law a p t i * r ^ a.count i

theorem pgf_ratio (a : Cell ι) (p t : ℝ) {r : ℝ} (hr : 0 < r) :
    pgf a p t r = Z (weight a p (t + log r)) / Z (weight a p t) := by
  unfold pgf law Z
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  unfold weight
  rw [mul_add, ← add_assoc, Real.exp_add _ (_ * log r), Real.exp_natCast_mul _ (log r), exp_log hr]
  ring


def interaction (a b c d : ℝ) := a * d / (b * c)

theorem log_interaction {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    log (interaction a b c d) = (log a - log b) - (log c - log d) := by
  rw [interaction, log_div (by positivity) (by positivity),
    log_mul ha.ne' hd.ne', log_mul hb.ne' hc.ne']
  ring

def odds (n f : Cell ι) (p t : ℝ) := Z (weight n p t) / Z (weight f p t)

theorem odds_pos (n f : Cell ι) (p t : ℝ) : 0 < odds n f p t :=
  div_pos (weight_pos n p t) (weight_pos f p t)

theorem supply_deriv (n f : Cell ι) (p t : ℝ) {b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    HasDerivAt (fun x => log (interaction (odds n f p x) b c d))
      (avg (weight n p t) (load n) - avg (weight f p t) (load f)) t := by
  simp_rw [fun x => log_interaction (odds_pos n f p x) hb hc hd, odds,
    fun x => log_div (weight_pos n p x).ne' (weight_pos f p x).ne']
  exact (((logPartition_hasDerivAt n p t).fun_sub
    (logPartition_hasDerivAt f p t)).sub_const _).sub_const _

theorem supply_pgf (n f : Cell ι) (p t : ℝ) {b c d r : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) :
    interaction (odds n f p (t + log r)) b c d / interaction (odds n f p t) b c d =
      pgf n p t r / pgf f p t r := by
  rw [pgf_ratio _ _ _ hr, pgf_ratio _ _ _ hr]
  unfold interaction odds
  have hn1 := weight_pos n p t
  have hf1 := weight_pos f p t
  have hf11 := weight_pos f p (t + log r)
  field_simp


structure Bath where
  near : ℝ
  far : ℝ
  near0 : ℝ
  far0 : ℝ
  bare : ℝ
  hn : 0 < near0
  hf : 0 < far0
  hb : 0 < bare
  ln : near0 ≤ near
  lf : far0 ≤ far

def emptyRatio (x y : Bath) :=
  ((x.far0 / x.far) / (y.far0 / y.far)) / ((x.near0 / x.near) / (y.near0 / y.near))

def correction (x y : Bath) :=
  (x.near0 / x.far0 / x.bare) / (y.near0 / y.far0 / y.bare)

theorem empty_decomposition (x y : Bath) :
    interaction (x.near / x.far) (y.near / y.far) x.bare y.bare =
      emptyRatio x y * correction x y ∧
    (interaction (x.near / x.far) (y.near / y.far) x.bare y.bare = emptyRatio x y ↔
      correction x y = 1) ∧
    (correction x y = 1 ↔ (x.near0 / x.far0) / (y.near0 / y.far0) = x.bare / y.bare) := by
  obtain ⟨a,b,c,d,e,hc,hd,he,ha',hb'⟩ := x
  obtain ⟨f,g,i,j,k,hi,hj,hk,hf',hg'⟩ := y
  have ha := hc.trans_le ha'
  have hb := hd.trans_le hb'
  have hf := hi.trans_le hf'
  have hg := hj.trans_le hg'
  simp only [interaction, emptyRatio, correction]
  constructor
  · field_simp
  constructor <;> field_simp

theorem empty_counterexample : ∃ x y : Bath, correction x y = 1 ∧
    x.near0 / x.far0 ≠ x.bare ∧ y.near0 / y.far0 ≠ y.bare ∧ emptyRatio x y ≠ 1 := by
  refine ⟨⟨8,2,2,1,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩,
    ⟨4,2,2,1,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩, ?_⟩
  norm_num [correction, emptyRatio]


def drift (a : Cell ι) (t : ℝ → ℝ) (p : ℝ) :=
  avg (weight a p (t p)) a.volume + avg (weight a p (t p)) (load a) * deriv t p

theorem path_deriv (a : Cell ι) (t : ℝ → ℝ) {p : ℝ} (ht : DifferentiableAt ℝ t p) :
    HasDerivAt (fun x => log (Z (weight a x (t x)))) (drift a t p) p := by
  have h : Score (fun x => weight a x (t x))
      (fun i => a.volume i + load a i * deriv t p) p := by
    intro i
    have d := (((hasDerivAt_id' p).const_mul (a.volume i)).fun_add
      (ht.hasDerivAt.const_mul (load a i))).exp
    simpa only [load, weight, mul_one, mul_assoc] using d.const_mul (a.mass i)
  convert (partition_deriv h).log (weight_pos a p (t p)).ne' using 1
  simp only [drift, avg, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

def excess (n f u v : Cell ι) (t : ℝ → ℝ) (p : ℝ) :=
  (drift n t p - drift f t p) - (drift u (fun _ => 0) p - drift v (fun _ => 0) p)

theorem path_integral (n f u v : Cell ι) (t : ℝ → ℝ) (a b : ℝ)
    (ht : Differentiable ℝ t)
    (he : IntervalIntegrable (excess n f u v t) MeasureTheory.volume a b) :
    (∫ x in a..b, excess n f u v t x) =
      log (interaction (odds n f b (t b)) (odds n f a (t a)) (odds u v b 0) (odds u v a 0)) := by
  rw [log_interaction (odds_pos ..) (odds_pos ..) (odds_pos ..) (odds_pos ..),
    show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) from by intros; ring]
  unfold odds
  simp_rw [fun (m k : Cell ι) (p s : ℝ) => log_div (weight_pos m p s).ne' (weight_pos k p s).ne']
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x =>
    (log (Z (weight n x (t x))) - log (Z (weight f x (t x)))) -
    (log (Z (weight u x 0)) - log (Z (weight v x 0)))) _ he
  intro x _
  exact ((path_deriv n t (ht x)).fun_sub (path_deriv f t (ht x))).fun_sub
    ((path_deriv u (fun _ => 0) (differentiableAt_const _)).fun_sub
      (path_deriv v (fun _ => 0) (differentiableAt_const _)))


def dimer (a b c d x : ℝ) :=
  (1+a*x)*(1+d*x)/((1+b*x)*(1+c*x))

theorem dimer_sign {a b c d x : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 < x) :
    dimer a b c d x - 1 =
      x * ((a+d-b-c) + (a*d-b*c)*x) / ((1+b*x)*(1+c*x)) ∧
    (dimer a b c d x = 1 ↔ (a+d-b-c) + (a*d-b*c)*x = 0) ∧
    (1 < dimer a b c d x ↔ 0 < (a+d-b-c) + (a*d-b*c)*x) := by
  have hp : 0 < (1+b*x)*(1+c*x) := by positivity
  have e : dimer a b c d x - 1 =
      x * ((a+d-b-c) + (a*d-b*c)*x) / ((1+b*x)*(1+c*x)) := by
    unfold dimer
    field_simp
    ring
  refine ⟨e, ?_, ?_⟩
  · rw [← sub_eq_zero, e, div_eq_zero_iff, mul_eq_zero]
    simp [hx.ne', hp.ne']
  · rw [← sub_pos, e, lt_div_iff₀ hp, zero_mul, mul_pos_iff_of_pos_left hx]

theorem affine_roots (s t : ℝ) :
    (∀ x : ℝ, s + t*x = 0 ↔ (t = 0 ∧ s = 0) ∨ (t ≠ 0 ∧ x = -s/t)) ∧
    ((∃! x : ℝ, 0 < x ∧ s + t*x = 0) ↔ s*t < 0) := by
  have h : ∀ x : ℝ, s + t*x = 0 ↔ (t = 0 ∧ s = 0) ∨ (t ≠ 0 ∧ x = -s/t) := by
    intro x
    by_cases ht : t = 0
    · simp [ht]
    simp only [ht, false_and, ne_eq, not_false_eq_true, true_and, false_or, eq_div_iff ht]
    constructor <;> intro he <;> linarith
  refine ⟨h, ?_⟩
  constructor
  · rintro ⟨x, ⟨hx, he⟩, hu⟩
    have ht : t ≠ 0 := by
      intro ht
      have e := hu (x+1) ⟨by linarith, by simpa [ht] using he⟩
      linarith
    have hs : s = -(t*x) := by linarith
    rw [hs, show -(t*x)*t = -(x*t^2) by ring]
    exact neg_neg_of_pos (mul_pos hx (sq_pos_of_ne_zero ht))
  · intro he
    have ht : t ≠ 0 := fun ht => by rw [ht, mul_zero] at he; exact lt_irrefl _ he
    have hp : 0 < -s/t := by
      rw [div_pos_iff]
      rcases mul_neg_iff.mp he with h1 | h1
      · exact Or.inr ⟨neg_lt_zero.mpr h1.1, h1.2⟩
      · exact Or.inl ⟨neg_pos.mpr h1.1, h1.2⟩
    refine ⟨-s/t, ⟨hp, (h _).mpr (.inr ⟨ht,rfl⟩)⟩, ?_⟩
    intro y hy
    exact ((h y).mp hy.2).resolve_left (fun u => ht u.1) |>.2

theorem finite_local_opposite :
    let n : Bool → ℝ := fun i => if i then 9 else 1
    let f : Bool → ℝ := fun _ => 1
    let a : Bool → ℝ := fun i => if i then 1 else 0
    0 < avg n a - avg f a ∧ cov n a a - cov f a a < 0 := by
  norm_num [avg, cov, Z, Fintype.sum_bool]


def canonicalZ (s : ℝ) (n : ℕ) (q : ℝ) := s ^ n / (n.factorial : ℝ) * q

def inserted {κ : Type*} [Fintype κ] (w : ι → ℝ) (dc : κ → ℝ) (B : ι → κ → ℝ) :=
  ∑ i, ∑ j, w i * (dc j * B i j)

def acceptance {κ : Type*} [Fintype κ] (w : ι → ℝ) (dc : κ → ℝ) (B : ι → κ → ℝ) :=
  avg w (fun i => (∑ j, dc j * B i j) / Z dc)

theorem insertion {κ : Type*} [Fintype κ] (w : ι → ℝ) (dc : κ → ℝ) (B : ι → κ → ℝ)
    {s : ℝ} (n : ℕ) (hs : 0 < s) (hw : 0 < Z w) (hv : 0 < Z dc) :
    canonicalZ s (n+1) (inserted w dc B) / canonicalZ s n (Z w) =
      s * Z dc / ((n : ℝ) + 1) * acceptance w dc B := by
  have h : inserted w dc B = (∑ i, w i * ((∑ j, dc j * B i j) / Z dc)) * Z dc := by
    unfold inserted
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum, mul_assoc, div_mul_cancel₀ _ hv.ne']
  rw [h]
  unfold canonicalZ acceptance avg
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem insertion_contrast {a b c d k : ℝ} (hk : 0 < k) :
    interaction (k*a) (k*b) (k*c) (k*d) = interaction a b c d := by
  unfold interaction
  rw [show k*a*(k*d) = k^2*(a*d) by ring, show k*b*(k*c) = k^2*(b*c) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem log_steps (G : ℕ → ℝ) (n : ℕ) (hp : ∀ k ≤ n, 0 < G k) (h0 : G 0 = 1) :
    ∑ k ∈ Finset.range n, log (G (k+1) / G k) = log (G n) := by
  calc
    _ = ∑ k ∈ Finset.range n, (log (G (k+1)) - log (G k)) := by
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      exact log_div (hp (k+1) h).ne' (hp k h.le).ne'
    _ = _ := by rw [sum_range_sub (fun i => log (G i)), h0, log_one, sub_zero]

def grand (q a V : ℝ) (tail : ℝ → ℝ) (z : ℝ) := q * (1 + z * V * a) + z^2 * tail z

theorem dilute {q a V : ℝ} {tail : ℝ → ℝ} (hq : 0 < q)
    (h : DifferentiableAt ℝ tail 0) :
    HasDerivAt (fun z => log (grand q a V tail z)) (V*a) 0 := by
  have d := (((((hasDerivAt_id' (0:ℝ)).mul_const V).mul_const a).const_add 1).const_mul q).fun_add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul h.hasDerivAt)
  have he : grand q a V tail 0 ≠ 0 := by simpa [grand] using hq.ne'
  simpa [grand, hq.ne'] using d.log he


def hardLog (z : ℝ) :=
  (log ((1+z)^3 + (1+z)^9) - log ((1+z)^3)) -
  (log ((1+z)^10) - log ((1+z)^6)) - log 2

theorem hard_reversal :
    HasDerivAt hardLog (-1) 0 ∧
    interaction (((Nat.choose 3 1 : ℝ) + Nat.choose 9 1) / 2)
      (Nat.choose 3 1) (Nat.choose 10 1) (Nat.choose 6 1) = 6/5 ∧ (1:ℝ) < 6/5 := by
  refine ⟨?_, by norm_num [Nat.choose, interaction], by norm_num⟩
  have h := (hasDerivAt_id' (0:ℝ)).const_add 1
  have h1 := ((h.pow 3).fun_add (h.pow 9)).log (by norm_num)
  have h2 := (h.pow 3).log (by norm_num)
  have h3 := (h.pow 10).log (by norm_num)
  have h4 := (h.pow 6).log (by norm_num)
  convert ((h1.fun_sub h2).fun_sub (h3.fun_sub h4)).sub_const (log 2) using 1
  · rfl
  · norm_num

theorem collision_fraction :
    1 - (∫ s : ℝ in 1..2, s / 4 * ((1 - s / 2) / 2)) = 23/24 := by
  let F : ℝ → ℝ := fun x => x^2/16 - x^3/48
  have hd : ∀ x, HasDerivAt F (x / 4 * ((1 - x / 2) / 2)) x := by
    intro x
    convert (((hasDerivAt_id' x).pow 2).div_const 16).fun_sub
      (((hasDerivAt_id' x).pow 3).div_const 48) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [F]


def quad (a b c t : ℝ) := a + b*t + c*t^2

theorem quad_factor {a b c u v : ℝ} (hu : quad a b c u = 0)
    (hv : quad a b c v = 0) (hne : u ≠ v) (x : ℝ) :
    quad a b c x = c * (x-u) * (x-v) := by
  have h : (u-v)*(b+c*(u+v)) = 0 := by unfold quad at *; linarith
  have hb := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  unfold quad at *
  nlinarith only [hu, congrArg (fun t => (x-u)*t) hb]

theorem quad_class {a b c u v : ℝ} (hu : quad a b c u = 0)
    (hv : quad a b c v = 0) (hne : u ≠ v) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨
    ((∀ x, quad a b c x = 0 ↔ x = u ∨ x = v) ∧
      deriv (quad a b c) u ≠ 0 ∧ deriv (quad a b c) v ≠ 0) := by
  have h := quad_factor hu hv hne
  by_cases hc : c = 0
  · left
    have h0 := h 0
    have h1 := h 1
    simp [quad, hc] at h0 h1
    exact ⟨h0, by linarith, hc⟩
  right
  have hd (x : ℝ) : deriv (quad a b c) x = c*(x-v)+c*(x-u) := by
    rw [funext h]
    convert (((hasDerivAt_id' x).sub_const u).const_mul c |>.mul
      ((hasDerivAt_id' x).sub_const v)).deriv using 1
    ring
  constructor
  · intro x
    simp [h x, mul_eq_zero, hc, sub_eq_zero]
  rw [hd, hd]
  simp [hc, sub_eq_zero, hne, hne.symm]

theorem quad_cross {a b c : ℝ} (ha : a < 0) (h1 : 0 < a+b+c) (hc : c < 0) :
    ∃ u v, 0 < u ∧ u < 1 ∧ 1 < v ∧
      (∀ x, quad a b c x = 0 ↔ x = u ∨ x = v) ∧
      deriv (quad a b c) u ≠ 0 ∧ deriv (quad a b c) v ≠ 0 := by
  have hq : Continuous (quad a b c) := by unfold quad; fun_prop
  have h0 : quad a b c 0 < 0 := by simpa [quad] using ha
  have ho : 0 < quad a b c 1 := by simpa [quad] using h1
  obtain ⟨u, hu, e⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1)
    hq.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨h0, ho⟩)
  let m := 1+b/(-c)
  have hm : 1 < m := by
    dsimp [m]
    exact lt_add_of_pos_right _ (div_pos (by linarith) (by linarith))
  have hm' : quad a b c m < 0 := by
    have hh : b+c*m = c := by
      have hne := hc.ne
      dsimp [m]
      field_simp
      ring
    unfold quad
    nlinarith [mul_pos (sub_pos.mpr hm) (neg_pos.mpr hc), congrArg (fun t => t*m) hh]
  obtain ⟨v, hv, f⟩ := intermediate_value_Ioo' hm.le hq.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨hm', ho⟩)
  exact ⟨u,v,hu.1,hu.2,hv.1,(quad_class e f (hu.2.trans hv.1).ne).resolve_left
    (fun k => ha.ne k.1)⟩


def cap : ℝ := (1 - (2^2 + (14/10)^2 - (685/1000)^2)/(2*(14/10)*2)) / 2
def bridgeBase := exp (865/100) * cap / 4
def remote := exp (35/100)
def refOdds := (1 + (1-cap)/2 + bridgeBase + (23/24)/16) / (1+1/4)^2

theorem registered_bounds :
    10 < bridgeBase ∧ 135/100 ≤ remote ∧ remote ≤ 154/100 ∧ exp (135/100) < 7 := by
  have hu := add_one_le_exp (865/100/128)
  have hv := pow_le_pow_left₀ (by norm_num) hu 128
  rw [← Real.exp_natCast_mul, show ((128 : ℕ) : ℝ) * (865/100/128) = 865/100 by norm_num] at hv
  have hd := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 35/100) (by norm_num)
  have he := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 45/100) (by norm_num)
  have hh := pow_le_pow_left₀ (exp_pos _).le he 3
  rw [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * (45/100) = 135/100 by norm_num] at hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bridgeBase
    exact lt_of_lt_of_le (b := (865/100/128 + 1)^128 * cap / 4) (by norm_num [cap])
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by norm_num [cap])) (by norm_num))
  · unfold remote
    linarith [add_one_le_exp (35/100)]
  · unfold remote
    linarith
  · linarith

def PoseBounds (l d : ℝ) : Prop :=
  bridgeBase * remote ≤ l ∧ 0 ≤ d ∧ d ≤ (23/24) * exp (135/100) / 16

theorem ref_bounds {l d : ℝ} (h : PoseBounds l d) :
    1 < refOdds ∧ refOdds*(1+remote/4)^2 < 1+l+d ∧ d < refOdds*(remote/4)^2 := by
  obtain ⟨hl,hd,he⟩ := h
  obtain ⟨hu,hm,hM,hE⟩ := registered_bounds
  have hq : 7 < refOdds := by unfold refOdds; norm_num [cap]; linarith
  have hq' : refOdds ≤ 1 + 64/100 * bridgeBase := by unfold refOdds; norm_num [cap]; linarith
  have hle : (1+remote/4)^2 ≤ 192/100 := by nlinarith
  have hlo : 135/100 * bridgeBase ≤ l := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [mul_le_mul hq' hle (sq_nonneg _) (by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_right hq.le (sq_nonneg (remote/4))]


def scan (l d x : ℝ) :=
  (1+l*x+d*x^2)/(refOdds*(1+remote/4*x)^2)

theorem pose_nonempty : ∃ l d, PoseBounds l d := by
  exact ⟨bridgeBase*remote,0, le_rfl, le_rfl, by positivity⟩

theorem scan_cross {l d : ℝ} (h : PoseBounds l d) :
    scan l d 0 < 1 ∧ 1 < scan l d 1 ∧ d/(refOdds*(remote/4)^2) < 1 ∧
    ∃ u v, 0 < u ∧ u < 1 ∧ 1 < v ∧
      (∀ x, 0 ≤ x → (scan l d x = 1 ↔ x = u ∨ x = v)) ∧
      deriv (quad (1-refOdds) (l-refOdds*remote/2) (d-refOdds*(remote/4)^2)) u ≠ 0 ∧
      deriv (quad (1-refOdds) (l-refOdds*remote/2) (d-refOdds*(remote/4)^2)) v ≠ 0 := by
  obtain ⟨ha,hb,hc⟩ := ref_bounds h
  have hq : 0 < refOdds := by linarith
  have hm : 0 < remote := exp_pos _
  refine ⟨?_, ?_, (div_lt_one (by positivity)).mpr hc, ?_⟩
  · simpa [scan] using (div_lt_one hq).mpr ha
  · simpa [scan] using (one_lt_div (by positivity : 0 < refOdds*(1+remote/4)^2)).mpr hb
  obtain ⟨u,v,hu,hv,hw,hs,hdu,hdv⟩ :=
    quad_cross (sub_neg.mpr ha)
      (by linarith : 0 < 1-refOdds + (l-refOdds*remote/2) + (d-refOdds*(remote/4)^2))
      (sub_neg.mpr hc)
  refine ⟨u,v,hu,hv,hw,?_,hdu,hdv⟩
  intro x hx
  rw [scan, div_eq_one_iff_eq (by positivity), ← hs, quad]
  constructor <;> intro e <;> linarith


open Filter Topology

theorem scan_limit (l d : ℝ) :
    Tendsto (scan l d) atTop (𝓝 (d/(refOdds*(remote/4)^2))) := by
  have hp : 0 < refOdds := by
    obtain ⟨l',d',h⟩ := pose_nonempty
    linarith [(ref_bounds h).1]
  have hm : 0 < remote := exp_pos _
  let g := fun y : ℝ => (y^2+l*y+d)/(refOdds*(y+remote/4)^2)
  have hg : ContinuousAt g 0 := by
    unfold g
    have ha : ContinuousAt (fun y : ℝ => y^2+l*y+d) 0 := by fun_prop
    have hb : ContinuousAt (fun y : ℝ => refOdds*(y+remote/4)^2) 0 := by fun_prop
    exact ha.div hb (show refOdds*(0+remote/4)^2 ≠ 0 by positivity)
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := hg.tendsto.comp hi
  rw [show d/(refOdds*(remote/4)^2) = g 0 by simp [g]]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change (x⁻¹^2+l*x⁻¹+d)/(refOdds*(x⁻¹+remote/4)^2) = scan l d x
  unfold scan
  field_simp


def reweight (w a : ι → ℝ) : ι → ℝ := fun i => w i * a i

theorem transparent_sector (w A B : ι → ℝ) (hw : 0 < Z w)
    (ha : 0 < Z (reweight w A)) (hb : 0 < Z (reweight w B)) :
    interaction (Z (reweight (reweight w A) B)) (Z (reweight w A))
      (Z (reweight w B)) (Z w) =
        1 + cov w A B / (avg w A * avg w B) := by
  unfold interaction cov avg
  change _ = 1 + ((∑ i, w i * (A i * B i)) / Z w -
    Z (reweight w A) / Z w * (Z (reweight w B) / Z w)) /
      (Z (reweight w A) / Z w * (Z (reweight w B) / Z w))
  rw [show Z (reweight (reweight w A) B) = ∑ i, w i * (A i * B i) by simp [Z,reweight,mul_assoc]]
  field_simp
  ring


section Likelihood
variable {η : Type*} [Fintype η] [LinearOrder η]

def weighted (w g : η → ℝ) := ∑ i, w i * g i

def gapTerm (w L T : η → ℝ) (i j : η) :=
  w i * w j * (L i - L j) * (T i - T j)

omit [LinearOrder η] in
theorem pair_sum (w L T : η → ℝ) :
    ∑ i, ∑ j, gapTerm w L T i j =
      2 * (weighted (reweight w L) T * Z w - weighted w L * weighted w T) := by
  have e : ∀ i j, gapTerm w L T i j =
      (w i*L i*T i)*w j + w i*(w j*L j*T j) -
        (w i*L i)*(w j*T j) - (w i*T i)*(w j*L j) := by
    intros
    unfold gapTerm
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    weighted, reweight, Z]
  ring

theorem ratio_order (w L T : η → ℝ) (hw : ∀ i, 0 < w i)
    (h : Monotone L) (ht : StrictMono T) (hne : ∃ i j, L i ≠ L j)
    (hz : 0 < Z w) (hl : 0 < weighted w L) :
    weighted w T / Z w < weighted (reweight w L) T / weighted w L := by
  have nn (i j : η) : 0 ≤ gapTerm w L T i j := by
    unfold gapTerm
    rw [mul_assoc (w i * w j)]
    apply mul_nonneg (mul_pos (hw _) (hw _)).le
    rcases le_total i j with hi | hi
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h hi))
        (sub_nonpos.mpr (ht.monotone hi))
    · exact mul_nonneg (sub_nonneg.mpr (h hi)) (sub_nonneg.mpr (ht.monotone hi))
  obtain ⟨i,j,hij⟩ := hne
  have pos : 0 < gapTerm w L T i j := by
    refine lt_of_le_of_ne (nn i j) (Ne.symm ?_)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hw i).ne' (hw j).ne')
      (sub_ne_zero.mpr hij)) (sub_ne_zero.mpr (ht.injective.ne (ne_of_apply_ne L hij)))
  have p : 0 < ∑ k, ∑ l, gapTerm w L T k l :=
    sum_pos' (fun k _ => sum_nonneg (fun l _ => nn k l))
      ⟨i,mem_univ _,sum_pos' (fun l _ => nn i l) ⟨j,mem_univ _,pos⟩⟩
  rw [pair_sum] at p
  rw [div_lt_div_iff₀ hz hl]
  linarith

def meanKernel (p K T : η → ℝ) :=
  weighted (reweight p K) T / Z (reweight p K)

theorem likelihood (p q K T : η → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hk : ∀ i, 0 < K i)
    (np : Z p = 1) (nq : Z q = 1)
    (hl : Monotone (fun i => q i / p i)) (ht : StrictMono T) :
    (meanKernel p K T < meanKernel q K T ↔ p ≠ q) ∧
    (meanKernel p K T = meanKernel q K T ↔ p = q) := by
  let L := fun i => q i / p i
  have eq : reweight (reweight p K) L = reweight q K := by
    funext i
    dsimp [reweight,L]
    have := hp i
    field_simp
  have ex : ∃ i, 0 < p i := by
    by_contra! h
    have : Z p ≤ 0 := sum_nonpos (fun i _ => h i)
    linarith
  obtain ⟨j,_⟩ := ex
  have hz (w : η → ℝ) (hw : ∀ i, 0 < w i) : 0 < Z (reweight w K) :=
    sum_pos' (fun i _ => (mul_pos (hw i) (hk i)).le) ⟨j, mem_univ _, mul_pos (hw j) (hk j)⟩
  by_cases he : p = q
  · simp [he]
  have ne : ∃ i j, L i ≠ L j := by
    by_contra! hn
    have hc (i : η) : q i = L j * p i := (div_eq_iff (hp i).ne').mp (hn i j)
    have hs : Z q = L j * Z p := by simp [Z, hc, Finset.mul_sum]
    rw [np,nq,mul_one] at hs
    exact he (funext (fun i => by rw [hc i, ← hs, one_mul]))
  have heq : weighted (reweight p K) L = Z (reweight q K) := congrArg Z eq
  have hpos := ratio_order (reweight p K) L T (fun i => mul_pos (hp i) (hk i))
    hl ht ne (hz p hp) (heq.symm ▸ hz q hq)
  rw [eq, heq] at hpos
  exact ⟨iff_of_true hpos he, iff_of_false hpos.ne he⟩
end Likelihood


def Cubic (g : ℝ → ℝ) (a b M δ : ℝ) : Prop :=
  0 ≤ M ∧ 0 < δ ∧ ∀ x, 0 ≤ x → x ≤ δ → |g x - (a*x + b*x^2)| ≤ M*x^3

theorem cubic_sub {g h : ℝ → ℝ} {a b c d M N δ : ℝ}
    (hg : Cubic g a b M δ) (hh : Cubic h c d N δ) :
    Cubic (fun x => g x - h x) (a-c) (b-d) (M+N) δ := by
  refine ⟨add_nonneg hg.1 hh.1, hg.2.1, fun x hx hx' => ?_⟩
  have e := abs_le.mp (hg.2.2 x hx hx')
  have f := abs_le.mp (hh.2.2 x hx hx')
  apply abs_le.mpr
  constructor <;> linarith

theorem overlap_expansion {g h u : ℝ → ℝ} {a b p aa bb pp ap bp ab M δ : ℝ}
    (hg : Cubic g (a+p) ((aa+2*ap+pp)/2) M δ)
    (hh : Cubic h (b+p) ((bb+2*bp+pp)/2) M δ)
    (hu : Cubic u (a+b+p) ((aa+bb+pp+2*ap+2*bp+2*ab)/2) M δ) :
    Cubic (fun x => g x + h x - u x) p (pp/2-ab) (3*M) δ := by
  refine ⟨by linarith [hg.1], hg.2.1, fun x hx hx' => ?_⟩
  have e := abs_le.mp (hg.2.2 x hx hx')
  have f := abs_le.mp (hh.2.2 x hx hx')
  have k := abs_le.mp (hu.2.2 x hx hx')
  apply abs_le.mpr
  constructor <;> linarith

theorem local_sign {g : ℝ → ℝ} {b M δ : ℝ} (hg : Cubic g 0 b M δ) (hb : 0 < b) :
    ∃ ε > 0, ∀ x, 0 < x → x < ε → 0 < g x := by
  refine ⟨min δ (b/(M+1)), lt_min hg.2.1 (div_pos hb (by linarith [hg.1])), ?_⟩
  intro x hx hx'
  obtain ⟨hd,hb'⟩ := lt_min_iff.mp hx'
  have h := (abs_le.mp (hg.2.2 x hx.le hd.le)).1
  have hm := (lt_div_iff₀ (by linarith [hg.1] : 0 < M+1)).mp hb'
  linarith [mul_lt_mul_of_pos_right (show x*M < b by linarith) (sq_pos_of_pos hx)]


def sitePair (w a b ab d : ℝ) : ℝ :=
  ([1,w*a,w*b,w*ab,w^2*d] : List ℝ).sum

theorem pair_specializations (w f h : ℝ) :
    sitePair w (1-f) (1-f) (h*(f/2+f/2)) (23/24) =
      1 + w*(2*(1-f)+h*f) + w^2*(23/24) ∧
    sitePair w (1-f) (1-f) (h*(f+f)) 0 = 1+w*(2*(1-f)+2*h*f) ∧
    sitePair w (1-f) 0 (h*f) 0 = 1+w*(1-f+h*f) ∧
    sitePair w 1 1 0 1 = (1+w)^2 := by
  simp only [sitePair, List.sum_cons, List.sum_nil]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem pair_odds :
    sitePair (1/4) (1-cap) (1-cap) (exp (865/100)*(cap/2+cap/2)) (23/24) /
      sitePair (1/4) 1 1 0 1 = refOdds := by
  rw [(pair_specializations (1/4) cap (exp (865/100))).1,
    (pair_specializations (1/4) cap (exp (865/100))).2.2.2]
  unfold refOdds bridgeBase
  ring

theorem dilute_contrast (V a b c d : ℝ) (q : Fin 4 → ℝ) (r : Fin 4 → ℝ → ℝ)
    (hq : ∀ i, 0 < q i) (hr : ∀ i, DifferentiableAt ℝ (r i) 0) :
    HasDerivAt (fun z => (log (grand (q 0) a V (r 0) z) - log (grand (q 1) b V (r 1) z)) -
      (log (grand (q 2) c V (r 2) z) - log (grand (q 3) d V (r 3) z)) -
      log (interaction (q 0) (q 1) (q 2) (q 3))) (V*(a-b-c+d)) 0 := by
  rw [show V*(a-b-c+d) = V*a-V*b-(V*c-V*d) by ring]
  exact (((dilute (hq 0) (hr 0)).fun_sub (dilute (hq 1) (hr 1))).fun_sub
    ((dilute (hq 2) (hr 2)).fun_sub (dilute (hq 3) (hr 3)))).sub_const _

theorem transparent_both (n f A B : ι → ℝ) (hn : 0 < Z n) (hf : 0 < Z f)
    (hna : 0 < Z (reweight n A)) (hnb : 0 < Z (reweight n B))
    (hfa : 0 < Z (reweight f A)) (hfb : 0 < Z (reweight f B))
    (hfab : 0 < Z (reweight (reweight f A) B)) :
    interaction (Z (reweight (reweight n A) B) / Z (reweight (reweight f A) B))
      (Z (reweight n A) / Z (reweight f A)) (Z (reweight n B) / Z (reweight f B))
      (Z n / Z f) =
      (1 + cov n A B / (avg n A * avg n B)) / (1 + cov f A B / (avg f A * avg f B)) := by
  rw [← transparent_sector n A B hn hna hnb, ← transparent_sector f A B hf hfa hfb]
  unfold interaction
  field_simp

theorem fixed_spacing (w A : ι → ℝ) (c : ℝ) (hw : 0 < Z w) :
    cov w A (fun _ => c) = 0 := by
  unfold cov avg
  simp only [← mul_assoc, ← Finset.sum_mul]
  change (∑ i, w i * A i) * c / Z w - (∑ i, w i * A i) / Z w * (Z w * c / Z w) = 0
  field_simp
  ring

theorem reservoir_shift (absolute particle volume p t n : ℝ) (hv : 0 < volume) :
    (absolute+n*particle)/volume*p + n*t =
      absolute/volume*p + n*(t + particle/volume*p) := by
  field_simp
  ring

theorem count_degenerate {x : ℝ} (hx : 0 < x) :
    dimer 0 0 2 1 x = (1+x)/(1+2*x) ∧ dimer 0 0 2 1 x < 1 := by
  simp only [dimer, zero_mul, add_zero, one_mul]
  exact ⟨trivial,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem scan_model (s b d x : ℝ) :
    sitePair x s s (b/2+b/2) d / (refOdds * sitePair (remote/4*x) 1 1 0 1) =
      scan (2*s+b) d x := by
  rw [(pair_specializations (remote/4*x) cap 1).2.2.2]
  simp only [sitePair, List.sum_cons, List.sum_nil, scan]
  congr 1
  ring

theorem partner_cancellation {n f k : ℝ} (hk : 0 < k) :
    (n*k) / (f*k) = n/f := mul_div_mul_right _ _ hk.ne'

theorem corrected_sign {n f d q : ℝ} (hf : 0 < f)
    (hq : 0 ≤ q) :
    (n+d)/(f+q) < n/f ↔ d*f < n*q := by
  rw [div_lt_div_iff₀ (by positivity) hf]
  constructor <;> intro h <;> linarith


theorem pool_reduction (P K : ι → ℝ) (S R : ℝ) (h : Z P = 1) :
    (∑ i, P i * (1+(K i/S)*(R-1))) = 1 + avg P (fun i => K i/S) * (R-1) := by
  unfold avg
  rw [h, div_one]
  simp only [mul_add, mul_one, ← mul_assoc, sum_add_distrib, ← Finset.sum_mul]
  rw [show ∑ i, P i = 1 from h]

theorem decreasing {η : Type*} [Fintype η] [LinearOrder η]
    (p q K T : η → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hk : ∀ i, 0 < K i)
    (np : Z p = 1) (nq : Z q = 1)
    (hl : Monotone (fun i => q i / p i)) (ht : StrictAnti T) :
    (meanKernel q K T < meanKernel p K T ↔ p ≠ q) ∧
    (meanKernel p K T = meanKernel q K T ↔ p = q) := by
  have h := likelihood p q K (fun i => -T i) hp hq hk np nq hl
    (fun _ _ hij => neg_lt_neg (ht hij))
  have e (w : η → ℝ) : meanKernel w K (fun i => -T i) = -meanKernel w K T := by
    simp [meanKernel, weighted, Finset.sum_neg_distrib, neg_div]
  rw [e, e, neg_lt_neg_iff, neg_inj] at h
  exact h

end PHYS437.EnsembleIdentities



