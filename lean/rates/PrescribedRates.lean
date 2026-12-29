import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace PHYS437.PrescribedRates
open Real Filter

def bond (z : ℝ) := z / (1-z)^2
def perron (z : ℝ) := 1 / (1-z)
def transverse (z : ℝ) := -z / (1-z)

/-- T maps (λ,1) to (λ²,λ) for each root of this equation. -/
theorem path_eigen (z : ℝ) (hz : 0 < z) (h : z < 1) :
    0 < bond z ∧ 0 < perron z ∧ transverse z < 0 ∧
    perron z + bond z = perron z ^ 2 ∧
    transverse z + bond z = transverse z ^ 2 ∧
    transverse z / perron z = -z := by
  have hp : 0 < 1-z := by linarith
  unfold bond perron transverse
  refine ⟨by positivity, by positivity, div_neg_of_neg_of_pos (by linarith) hp, ?_, ?_, ?_⟩
  all_goals field_simp
  all_goals ring

def siteRoot (k : ℝ) (n : ℕ) : ℝ := exp (-k / n)

theorem cell_ratio (k : ℝ) (n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    let z := siteRoot k n
    0 < z ∧ z < 1 ∧ 0 < bond z ∧
    (transverse z / perron z)^n = (-1:ℝ)^n * exp (-k) ∧
    -log (z^n) = k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz : 0 < siteRoot k n := exp_pos _
  have hu : siteRoot k n < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hp)
  have he : siteRoot k n ^ n = exp (-k) := by
    unfold siteRoot
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hp.ne']
  have ha := path_eigen _ hz hu
  refine ⟨hz, hu, ha.1, ?_, ?_⟩
  · rw [ha.2.2.2.2.2, ← neg_one_mul (siteRoot k n), mul_pow, he]
  · rw [he, log_exp, neg_neg]

theorem ordered_spectrum (k₀ k₁ : ℝ) (h₀ : 0 < k₀) (h₁ : 0 < k₁) :
    ∃ r b γ : ℝ, 0 < b ∧ b ≤ r ∧ r < 1 ∧ 1 ≤ γ ∧
      exp (γ * log r) = b ∧
      ((-log r = k₀ ∧ -log b = k₁) ∨ (-log b = k₀ ∧ -log r = k₁)) ∧
      ∀ n : ℕ, 0 < n → ∃ z : ℝ, 0 < z ∧ z < 1 ∧ 0 < bond z ∧
        (transverse z / perron z)^n = (-1:ℝ)^n * b := by
  let a := min k₀ k₁
  let c := max k₀ k₁
  have ha : 0 < a := lt_min h₀ h₁
  have hac : a ≤ c := (min_le_left k₀ k₁).trans (le_max_left _ _)
  refine ⟨exp (-a), exp (-c), c/a, exp_pos _, exp_le_exp.mpr (by linarith),
    exp_lt_one_iff.mpr (by linarith), (le_div_iff₀ ha).mpr (by linarith), ?_, ?_, ?_⟩
  · rw [log_exp, mul_neg, div_mul_cancel₀ _ ha.ne']
  · rw [log_exp, log_exp, neg_neg, neg_neg]
    rcases le_total k₀ k₁ with h | h
    · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
    · exact Or.inr ⟨max_eq_left h, min_eq_right h⟩
  · intro n hn
    obtain ⟨hz, hu, hw, he, _⟩ := cell_ratio c n (ha.trans_le hac) hn
    exact ⟨_,hz,hu,hw,he⟩



/-- A Boolean is an occupied outgoing bond. The left boundary is fixed. -/
def valid : Bool → List Bool → Bool
  | _, [] => true
  | a, b :: bs => !(a && b) && valid b bs

def pathWeight (w : ℝ) (a : Bool) (bs : List Bool) : ℝ :=
  if valid a bs then w ^ bs.count true else 0

def words : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => words n (fun bs => f (false::bs)) + words n (fun bs => f (true::bs))

def step (w : ℝ) (f : Bool → ℝ) (a : Bool) : ℝ :=
  f false + if a then 0 else w * f true

theorem words_mul (c : ℝ) (f : List Bool → ℝ) (n : ℕ) :
    words n (fun bs => c * f bs) = c * words n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [words, mul_add]
    rw [ih (fun bs => f (false :: bs)), ih (fun bs => f (true :: bs))]

theorem matching_transfer (w : ℝ) (n : ℕ) (a : Bool) :
    words n (pathWeight w a) = (step w)^[n] (fun _ => 1) a := by
  induction n generalizing a with
  | zero => simp [words, pathWeight, valid]
  | succ n ih =>
    have h₀ : (fun bs => pathWeight w a (false::bs)) = pathWeight w false := by
      funext bs
      simp [pathWeight, valid]
    have h₁ : (fun bs => pathWeight w a (true::bs)) =
        (fun bs => (if a then 0 else w) * pathWeight w true bs) := by
      funext bs
      cases a <;> simp [pathWeight, valid, pow_succ, mul_ite, mul_comm]
    rw [words, h₀, h₁, words_mul _ (pathWeight w true), ih, ih, Function.iterate_succ_apply']
    cases a <;> simp [step]

/-- Exact signed tuning at a decorated vertex with a private leaf.
The three summands distinguish all other center choices, the
private leaf choice at H, and the direct use of v. -/
theorem private_leaf (B C w β u : ℝ) (hw : 0 < w) (hb : 0 < β)
    (hB : 1+w ≤ B) (hC : 1+β ≤ C) (hu : -(w*β)/(B*C) < u) :
    ∃ α : ℝ, 0 < α ∧ (α-w*β)/(B*C) = u ∧
      (C-β)*B + β*(B-w) + α = B*C*(1+u) := by
  have hbc : 0 < B*C := mul_pos (by linarith) (by linarith)
  have h := (div_lt_iff₀ hbc).mp hu
  refine ⟨u*(B*C)+w*β, by linarith, ?_, by ring⟩
  rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hbc.ne']

def vacancy (q : ℝ) := 1/(1+q)

theorem ceiling_dimer (Q : ℝ) (hQ : 0 < Q) (h : Q < 1) :
    1/2 < vacancy Q ∧
    (vacancy Q - 1/2) * vacancy Q ^ 2 > 0 ∧
    (vacancy Q - 1/2)^2 / (vacancy Q - 1/2)^2 = 1 := by
  have h₀ : 1/2 < vacancy Q := (lt_div_iff₀ (by linarith : 0 < 1+Q)).mpr (by linarith)
  have h₁ : 0 < vacancy Q - 1/2 := by linarith
  have h₂ : 0 < vacancy Q := by linarith
  exact ⟨h₀, by positivity, div_self (by positivity)⟩



/-- At Q and zero coupling, integer grade g = i+1.
Components denote the plus and minus wall controls, respectively. -/
abbrev Controls := ℕ → ℝ × ℝ

def lower (H : Controls) (i : ℕ) : ℝ × ℝ :=
  ∑ j ∈ Finset.range i,
    if j+1 ∣ i+1 then
      ( (H j).1, if (i+1)/(j+1) % 2 = 0 then (H j).1 else (H j).2 )
    else 0

def modal (H : Controls) (i : ℕ) : ℝ × ℝ :=
  let L := lower H i
  ((-1:ℝ)^(i+1) * ((H i).1 + L.1), (H i).2 + L.2)

theorem lower_congr (H K : Controls) (i : ℕ) (h : ∀ j < i, H j = K j) :
    lower H i = lower K i := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

/-- Simultaneous solution of the divisor equations, with no upper bound
on the requested finite depth. The output pair is ordered odd, even. -/
theorem tune_grades (n : ℕ) (target : Controls) :
    ∃ H : Controls, ∀ i < n, modal H i = target i := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    obtain ⟨H,hH⟩ := ih
    let s := (-1:ℝ)^(n+1)
    let X := (s*(target n).1 - (lower H n).1, (target n).2 - (lower H n).2)
    let K : Controls := fun j => if j = n then X else H j
    have hK (j : ℕ) (hj : j < n) : K j = H j := ite_eq_right hj.ne
    refine ⟨K, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [← hH i h]
      unfold modal
      rw [hK _ h, lower_congr K H i (fun j hj => hK _ (hj.trans h))]
    · have hs : s * s = 1 := by
        unfold s
        rw [← mul_pow]
        norm_num
      have he : K i = X := ite_eq_left rfl
      unfold modal
      rw [lower_congr K H i hK, he]
      change (s * (s * _ - _ + _), _ - _ + _) = _
      rw [sub_add_cancel, sub_add_cancel, ← mul_assoc, hs, one_mul]

/-- All six tail tests plus the mixed stretch test. -/
def TailTests (r b r' θ : ℝ) (J : ℕ) : Prop :=
  r < θ ∧ θ < 1 ∧ θ^2 < r ∧ θ^3 < r^2 ∧ r*θ^2 < r^2 ∧
  θ^(J+2) < b ∧ r^(J+1)*θ < b ∧ r^(J+1)*(θ/r)^2 < 1 ∧ θ*r' < r^2

theorem choose_tail (r b r' : ℝ) (J : ℕ) (hr : 0 < r) (hu : r < 1)
    (hp : r' < r) (hb : r^(J+2) < b) :
    ∃ θ, TailTests r b r' θ J := by
  have h₂ : r^2 < r := by nlinarith
  have h₃ : r^3 < r^2 := by nlinarith [mul_lt_mul_of_pos_left h₂ hr]
  have h₄ : r*r' < r^2 := by nlinarith
  have h₅ : r^(J+1)*(r/r)^2 < 1 := by
    rw [div_self hr.ne',one_pow,mul_one,pow_succ]
    exact (mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le hu.le)).trans_lt hu
  have hc : ContinuousAt (fun θ : ℝ => θ) r := continuousAt_id
  have ht : ∀ᶠ θ in nhds r,
      θ < 1 ∧ θ^2 < r ∧ θ^3 < r^2 ∧ r*θ^2 < r^2 ∧
      θ^(J+2) < b ∧ r^(J+1)*θ < b ∧ r^(J+1)*(θ/r)^2 < 1 ∧ θ*r' < r^2 :=
    (gt_mem_nhds hu).and <|
    ((hc.pow 2).eventually_lt continuousAt_const h₂).and <|
    ((hc.pow 3).eventually_lt continuousAt_const h₃).and <|
    ((continuousAt_const.mul (hc.pow 2)).eventually_lt continuousAt_const
      (show r*r^2 < r^2 by nlinarith)).and <|
    ((hc.pow (J+2)).eventually_lt continuousAt_const hb).and <|
    ((continuousAt_const.mul hc).eventually_lt continuousAt_const
      (show r^(J+1)*r < b by rwa [← pow_succ])).and <|
    ((continuousAt_const.mul ((hc.div_const r).pow 2)).eventually_lt continuousAt_const h₅).and <|
    (hc.mul continuousAt_const).eventually_lt continuousAt_const h₄
  have h : ∀ᶠ θ in nhdsWithin r (Set.Ioi r), r < θ := self_mem_nhdsWithin
  exact (h.and (ht.filter_mono nhdsWithin_le_nhds)).exists

theorem mixed_counterexample :
    let r : ℝ := 1/2
    let θ : ℝ := 3/5
    let r' : ℝ := 9/20
    let b : ℝ := Real.sqrt (r^5)
    TailTests r b 0 θ 4 ∧ r' < r ∧ θ*r' > r^2 := by
  have h : (1:ℝ)/8 < Real.sqrt ((1/2:ℝ)^5) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  norm_num [TailTests] at h ⊢
  constructor <;> linarith




def halfSum (r : ℝ) := (r⁻¹+r)/2
def curvature (r : ℝ) := r⁻¹+r-2

theorem curvature_pos (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    0 < curvature r ∧ 1 < halfSum r ∧ halfSum r * r < 1 := by
  have h : 0 < curvature r := by
    apply pos_of_mul_pos_left _ hr.le
    unfold curvature
    rw [sub_mul, add_mul, inv_mul_cancel₀ hr.ne']
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)]
  refine ⟨h, ?_, ?_⟩
  · unfold curvature at h
    unfold halfSum
    linarith
  · unfold halfSum
    rw [div_mul_eq_mul_div, add_mul, inv_mul_cancel₀ hr.ne']
    nlinarith

theorem two_blocks (a b : ℝ) (hb : 0 < b) (ha : b < a) :
    a*(-a)-(-b)*b ≠ 0 ∧ (a^2)*(a^2)-(b^2)*(b^2) ≠ 0 ∧
    ∀ o e u v : ℝ, ∃ y z φ ψ : ℝ,
      y*a-z*b = o ∧ y*b-z*a = e ∧ o+a^2*φ+b^2*ψ = u ∧ o+a^2*ψ+b^2*φ = v := by
  have h : b^2 < a^2 := pow_lt_pow_left₀ ha hb.le (by decide)
  have h' : (b^2)^2 < (a^2)^2 := pow_lt_pow_left₀ h (by positivity) (by decide)
  have hp : 0 < a^2-b^2 := by linarith
  have hq : 0 < a^4-b^4 := by linarith
  refine ⟨by linarith, by linarith, fun o e u v => ?_⟩
  refine ⟨(a*o-b*e)/(a^2-b^2), (b*o-a*e)/(a^2-b^2),
    (a^2*(u-o)-b^2*(v-o))/(a^4-b^4), (a^2*(v-o)-b^2*(u-o))/(a^4-b^4),
    ?_, ?_, ?_, ?_⟩
  all_goals field_simp
  all_goals ring

theorem retained_cancellation (r b X Y Z : ℝ) (hb : 0 < b) (hu : b < 1) (hz : 0 < Z) :
    (X/r - Y/r^2 + Z/b) - 2*(halfSum r*X - halfSum (r^2)*Y + Z)
      + (r*X-r^2*Y+b*Z) = curvature b*Z ∧ 0 < curvature b*Z := by
  refine ⟨?_, mul_pos (curvature_pos b hb hu).1 hz⟩
  unfold curvature halfSum
  simp only [div_eq_mul_inv]
  ring

theorem extensive_cancel (a b d r : ℝ) :
    ((a*(d-1)+b)/r - 2*(halfSum r*a*d + halfSum r*b - a*(r⁻¹-r)/2)
      + r*(a*(d+1)+b)) = 0 := by
  unfold halfSum
  simp only [div_eq_mul_inv]
  ring

theorem wall_normalization (v a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    (v * a^(m+1) * b^m) / (a^(m+1)*b^(m+1)) = v/b := by
  rw [pow_succ b]
  field_simp

def projA (z : ℝ) := 1/(z*(1-z^2))
def projB (z : ℝ) := -projA z/(1-z)^2
def projC (z : ℝ) := projA z*(1+z^2)/(1-z)^4

/-- Entries of a T³ + b (DT² + T²D) + c DTD after Perron normalization.
D fixes the vacancy at one site. The right side is the transverse projector. -/
theorem projector_entries (z : ℝ) (hz : 0 < z) (hu : z < 1) :
    let w := bond z
    let p := perron z
    let a := projA z
    let b := projB z
    let c := projC z
    (a*(1+2*w)+b*(2*(1+w))+c)/p^3 = z/(1+z) ∧
    (a*(w+w^2)+b*w)/p^3 = -w/(p*(1+z)) ∧
    (a*(1+w)+b)/p^3 = -1/(p*(1+z)) ∧
    a*w/p^3 = 1/(1+z) := by
  have hm : 0 < 1-z := by linarith
  have hs : 0 < 1-z^2 := by nlinarith
  dsimp [bond, perron, projA, projB, projC]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals field_simp
  all_goals ring

/-- Square-free multiplication kills each repeated endpoint.
The surviving double vacancy contribution includes the two cross terms. -/
theorem same_cell_contact (z : ℝ) (hz : 0 < z) (hu : z < 1) :
    let a := projA z
    let b := projB z
    let c := projC z
    let v := (1-z)/(1+z)
    let u := (1-z)^3/(1+z)
    a + 2*b*v + c*u = 0 ∧
    a^2 + 4*a*b*v + (2*a*c+2*b^2)*u = a^2*(1+z^2)/(1-z^2) ∧
    0 < a^2*(1+z^2)/(1-z^2) := by
  have hm : 0 < 1-z := by linarith
  have hs : 0 < 1-z^2 := by nlinarith
  dsimp [projA, projB, projC]
  refine ⟨?_, ?_, by positivity⟩
  all_goals field_simp
  all_goals ring




/-- Index i represents positive spacing i+1. -/
def score (G : ℕ → ℝ) (A : ℝ) (i : ℕ) := (A - G i) / ((i:ℝ)+1)
def crossing (G : ℕ → ℝ) (i : ℕ) :=
  ((i:ℝ)+2)*G i - ((i:ℝ)+1)*G (i+1)

theorem adjacent (G : ℕ → ℝ) (A : ℝ) (i : ℕ) :
    (score G A i ≤ score G A (i+1) ↔ A ≤ crossing G i) ∧
    (score G A (i+1) ≤ score G A i ↔ crossing G i ≤ A) := by
  unfold score crossing
  push_cast
  constructor
  all_goals rw [div_le_div_iff₀ (by positivity) (by positivity)]
  all_goals constructor <;> intro h <;> linarith

theorem crossing_width (G : ℕ → ℝ) (i : ℕ) :
    crossing G i - crossing G (i+1) = ((i:ℝ)+2)*(G i-2*G (i+1)+G (i+2)) := by
  unfold crossing
  push_cast
  ring

theorem pure_interval (G : ℕ → ℝ) (A : ℝ)
    (h : ∀ j, 0 ≤ G j - 2*G (j+1) + G (j+2)) (i : ℕ) :
    (∀ j, score G A j ≤ score G A (i+1)) ↔
    crossing G (i+1) ≤ A ∧ A ≤ crossing G i := by
  have hm : Antitone (crossing G) := by
    apply antitone_nat_of_succ_le
    intro j
    apply sub_nonneg.mp
    rw [crossing_width]
    exact mul_nonneg (by positivity) (h j)
  constructor
  · intro hw
    exact ⟨(adjacent G A (i+1)).2.mp (hw (i+2)),(adjacent G A i).1.mp (hw i)⟩
  rintro ⟨hl,hu⟩ j
  rcases le_total (i+1) j with hj | hj
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ((adjacent G A j).2.mpr ((hm hj).trans hl)).trans ih
  · have chain : ∀ m, j ≤ m → m ≤ i+1 → score G A j ≤ score G A m := by
      intro m h₁
      induction m, h₁ using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m _ ih =>
        intro hh
        exact (ih (by omega)).trans ((adjacent G A m).1.mpr (hu.trans (hm (by omega))))
    exact chain _ hj le_rfl

/-- Even and odd roles may be interchanged by changing the selector. -/
def amplitude (r : ℝ) (narrow : Bool) : ℝ := if narrow then halfSum r else 1

theorem paired_curvature (r b : ℝ) (hr : 0 < r) (hu : r < 1)
    (hb : 0 < b) (hb' : b ≤ r) (d : ℕ) (p : Bool) :
    let G := fun (e : ℕ) (q : Bool) => amplitude r q * r^e + b^e
    G d (!p) - 2*G (d+1) p + G (d+2) (!p) =
      (if p then 0 else 2*(halfSum r^2-1)*r^(d+1)) + curvature b*b^(d+1) ∧
    0 < G d (!p) - 2*G (d+1) p + G (d+2) (!p) := by
  have he : ∀ p : Bool,
      (amplitude r (!p)*r^d+b^d)-2*(amplitude r p*r^(d+1)+b^(d+1))+
      (amplitude r (!p)*r^(d+2)+b^(d+2)) =
      (if p then 0 else 2*(halfSum r^2-1)*r^(d+1)) + curvature b*b^(d+1) := by
    intro q
    cases q <;> simp only [amplitude, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, curvature, halfSum, pow_succ]
    all_goals field_simp
    all_goals ring
  refine ⟨he p, ?_⟩
  rw [he p]
  have hc := (curvature_pos b hb (hb'.trans_lt hu)).1
  have hp := (curvature_pos r hr hu).2.1
  have hs : 0 < halfSum r^2-1 := by nlinarith
  apply add_pos_of_nonneg_of_pos _ (by positivity)
  split <;> positivity

/-- Width in an affine wall coordinate. X is the main coefficient,
Y the faster residual. Denominator and both error series are explicit. -/
theorem width_limit (s b X Y α : ℝ) (hs : 0 < s) (hb : 0 < b) (h : b < s)
    (ha : 0 < α) (E D : ℕ → ℝ)
    (hE : Tendsto (fun d => E d / b^d) atTop (nhds 0))
    (hD : Tendsto D atTop (nhds α)) :
    Tendsto (fun d : ℕ =>
      (((d:ℝ)+1) * (X*s^d + Y*b^d + E d) / D d) / (((d:ℝ)+1)*s^d))
      atTop (nhds (X/α)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hb hs).le
    ((div_lt_one hs).mpr h)
  have H := (tendsto_const_nhds (x := X) |>.add
    (((tendsto_const_nhds (x := Y)).add hE).mul hp)).div hD ha.ne'
  simp only [add_zero,mul_zero] at H
  refine H.congr' (Eventually.of_forall fun d => ?_)
  simp only [Pi.div_apply, div_pow]
  have hd : 0 < (d:ℝ)+1 := by positivity
  by_cases hz : D d = 0
  · simp [hz]
  · field_simp
    ring




def rate (k₀ k₁ : ℝ) (p : Bool) := if p then k₁ else k₀
def selected (k₀ k₁ : ℝ) (p : Bool) :=
  decide (rate k₀ k₁ (!p) < rate k₀ k₁ p)

theorem ordered_selector (k₀ k₁ : ℝ) (p : Bool) :
    let r := exp (-min k₀ k₁)
    let b := exp (-max k₀ k₁);
    -log (if selected k₀ k₁ p then b else r) = rate k₀ k₁ p ∧
    (k₀ = k₁ → selected k₀ k₁ p = false ∧ b = r) := by
  rcases lt_trichotomy k₀ k₁ with h|h|h
  · cases p <;> simp [selected, rate, h, h.ne, h.not_gt, min_eq_left h.le, max_eq_right h.le]
  · subst k₁
    simp [selected, rate]
  · cases p <;> simp [selected, rate, h, h.ne', h.not_gt, min_eq_right h.le, max_eq_left h.le]

def leading (r b : ℝ) (p : Bool) (d : ℕ) := amplitude r p*r^d + b^d

def idealLoss (k l : ℝ) (d : ℕ) :=
  if k = l then exp (-k)^d else
  leading (exp (-min k l)) (exp (-max k l)) (decide (l < k)) d

def idealCurv (k l : ℝ) (d : ℕ) :=
  idealLoss l k d - 2 * idealLoss k l (d+1) + idealLoss l k (d+2)

/-- The center rate is k and its neighboring rate is l. -/
theorem ideal_limit (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    ∃ c : ℝ, 0 < c ∧ (∀ d, 0 < idealCurv k l d) ∧
      Tendsto (fun d => idealCurv k l d / exp (-k)^(d+1)) atTop (nhds c) := by
  have hp := exp_pos (-k)
  have hu := exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hc := curvature_pos _ hp hu
  rcases lt_trichotomy k l with h|h|h
  · have ht := exp_lt_exp.mpr (neg_lt_neg h)
    have eq (d : ℕ) := paired_curvature _ _ hp hu (exp_pos _) ht.le d false
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at eq
    have aux (d : ℕ) :
        idealCurv k l d = 2*(halfSum (exp (-k))^2-1)*exp (-k)^(d+1)
          + curvature (exp (-l))*exp (-l)^(d+1) ∧ 0 < idealCurv k l d := by
      simpa [idealCurv,idealLoss,leading,h.ne,h.ne',h,h.not_gt,min_eq_left h.le,
        max_eq_right h.le,min_eq_right h.le,max_eq_left h.le] using eq d
    have hh := hc.2.1
    refine ⟨2*(halfSum (exp (-k))^2-1), by nlinarith, fun d => (aux d).2, ?_⟩
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (exp_pos _) hp).le
      ((div_lt_one hp).mpr ht)
    have H := (tendsto_const_nhds (x := 2*(halfSum (exp (-k))^2-1))).add
      (hz.mul_const (curvature (exp (-l))*(exp (-l)/exp (-k))))
    rw [zero_mul, add_zero] at H
    refine H.congr' (Eventually.of_forall fun d => ?_)
    simp only [(aux d).1, pow_succ, div_pow]
    field_simp
  · subst l
    have aux (d : ℕ) : idealCurv k k d = curvature (exp (-k))*exp (-k)^(d+1) := by
      simp [idealCurv,idealLoss,curvature,pow_succ]
      field_simp
      ring
    refine ⟨_,hc.1,fun d => ?_, ?_⟩
    · rw [aux]
      exact mul_pos hc.1 (by positivity)
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun d => ?_)
      simp only [aux d, mul_div_cancel_right₀ _ (show exp (-k)^(d+1) ≠ 0 by positivity)]
  · have ht := exp_lt_exp.mpr (neg_lt_neg h)
    have hv := exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
    have aux (d : ℕ) : idealCurv k l d = curvature (exp (-k))*exp (-k)^(d+1) := by
      have eq := (paired_curvature _ _ (exp_pos _) hv hp ht.le d true).1
      simpa [idealCurv,idealLoss,leading,h.ne,h.ne',h,h.not_gt,min_eq_left h.le,
        max_eq_right h.le,min_eq_right h.le,max_eq_left h.le] using eq
    refine ⟨_,hc.1,fun d => ?_, ?_⟩
    · rw [aux]
      exact mul_pos hc.1 (by positivity)
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun d => ?_)
      simp only [aux d, mul_div_cancel_right₀ _ (show exp (-k)^(d+1) ≠ 0 by positivity)]

theorem ordered_curvature (k₀ k₁ : ℝ) (h₀ : 0 < k₀) (h₁ : 0 < k₁) (p : Bool) :
    let k := rate k₀ k₁ p
    let l := rate k₀ k₁ (!p)
    ∃ c : ℝ, 0 < c ∧ (∀ d, 0 < idealCurv k l d) ∧
      Tendsto (fun d => idealCurv k l d / exp (-k)^(d+1)) atTop (nhds c) := by
  cases p
  · exact ideal_limit _ _ h₀ h₁
  · exact ideal_limit _ _ h₁ h₀




def parity : ℕ → Bool
  | 0 => false
  | i+1 => !parity i

def idealTable (k₀ k₁ : ℝ) (i : ℕ) :=
  idealLoss (rate k₀ k₁ (parity (i+1))) (rate k₀ k₁ (parity i)) (i+1)

theorem ideal_spacing (k₀ k₁ A : ℝ) (h₀ : 0 < k₀) (h₁ : 0 < k₁) (i : ℕ) :
    let G := idealTable k₀ k₁
    let k := rate k₀ k₁ (parity i)
    let l := rate k₀ k₁ (!parity i)
    ((∀ j, score G A j ≤ score G A (i+1)) ↔
      crossing G (i+1) ≤ A ∧ A ≤ crossing G i) ∧
    crossing G i - crossing G (i+1) = ((i:ℝ)+2)*idealCurv k l (i+1) ∧
    crossing G (i+1) < crossing G i := by
  let G := idealTable k₀ k₁
  have he (j : ℕ) : G j - 2*G (j+1) + G (j+2) =
      idealCurv (rate k₀ k₁ (parity j)) (rate k₀ k₁ (!parity j)) (j+1) := by
    simp only [G, idealTable, idealCurv, parity, Bool.not_not]
  have hp (j : ℕ) : 0 < G j - 2*G (j+1) + G (j+2) := by
    rw [he]
    obtain ⟨_,_,h,_⟩ := ordered_curvature _ _ h₀ h₁ (parity j)
    exact h (j+1)
  refine ⟨pure_interval G A (fun j => (hp j).le) i, (crossing_width G i).trans ?_, ?_⟩
  · rw [he]
  · apply sub_pos.mp
    rw [crossing_width]
    exact mul_pos (by positivity) (hp i)

theorem rate_ratio (R : ℝ) (h : 1 ≤ R) :
    ∃ k₀ k₁ : ℝ, 0 < k₀ ∧ 0 < k₁ ∧ max k₀ k₁ / min k₀ k₁ = R := by
  refine ⟨1, R, by norm_num, by linarith, ?_⟩
  rw [max_eq_right h,min_eq_left h,div_one]

/-- The moving-endpoint comparison for affine wall gain α x.
An arbitrary common perturbation is allowed at the second-difference level. -/
theorem oriented_width (k l t α : ℝ) (hk : 0 < k) (hl : 0 < l)
    (ht : 0 < t) (ha : 0 < α) (E D : ℕ → ℝ)
    (hE : Tendsto (fun d => E d / exp (-k)^(d+1)) atTop (nhds 0))
    (hD : Tendsto D atTop (nhds α)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun d : ℕ =>
      (((d:ℝ)+1)*(t * idealCurv k l d + E d) / D d) /
        (((d:ℝ)+1)*exp (-k)^(d+1))) atTop (nhds c) := by
  obtain ⟨c,hc,_,h⟩ := ideal_limit k l hk hl
  refine ⟨t*c/α, by positivity, ?_⟩
  have H := ((h.const_mul t).add hE).div hD ha.ne'
  rw [add_zero] at H
  refine H.congr' (Eventually.of_forall fun d => ?_)
  simp only [Pi.div_apply]
  by_cases hz : D d = 0
  · simp [hz]
  · field_simp


end PHYS437.PrescribedRates
