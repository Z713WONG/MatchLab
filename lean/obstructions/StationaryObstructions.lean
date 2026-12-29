import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter Topology
noncomputable section
namespace PHYS437.StationaryObstructions

/- Direct port edge with private attachments. All finite drive tables are allowed. -/
open Polynomial

def driveDiff (I : Finset ℕ) (x : ℝ) : ℝ :=
  (1-x)^2 * (1 + 2 * ∑ i ∈ I, (-x)^i) -
  ((1+x)^2 + 2*(1-x^2) * ∑ i ∈ I, (1-x^i))

def directPoly (s : ℝ) (I : Finset ℕ) : ℝ[X] :=
  C s * (1+X) * ((1-X)^2 * (1 + 2 * ∑ i ∈ I, (-X)^i) -
    ((1+X)^2 + 2*(1-X^2) * ∑ i ∈ I, (1-X^i))) +
  C s * (1-X) * (1+X)^2 - C s ^ 2 * (1+X)^3 +
  C s * (1-X)^3 - (1-X)^2 * (1+X)

theorem directPoly_eval (s x : ℝ) (I : Finset ℕ) :
    (directPoly s I).eval x =
    s * (1+x) * driveDiff I x + s * (1-x) * (1+x)^2 - s^2 * (1+x)^3 +
    s * (1-x)^3 - (1-x)^2 * (1+x) := by
  simp [directPoly, driveDiff, Polynomial.eval_finsetSum]

theorem directPoly_ne_zero {s : ℝ} (hs : 0 < s) (I : Finset ℕ) :
    directPoly s I ≠ 0 := by
  intro h
  have he := directPoly_eval s 1 I
  rw [h, eval_zero] at he
  norm_num [driveDiff] at he
  nlinarith [sq_nonneg s]

/-- b is the direct activity, m the positive private normalization,
s the fixed sum of private absolute contrasts. -/
def DirectRows (m s b : ℝ) : Prop :=
  ∃ (I : Finset ℕ) (x c τ : ℝ), -1 < x ∧ x < 0 ∧ c = (1-x)/(1+x) ∧
    τ = 1 + b/m ∧ (τ-1)/τ * (s - τ/c) = 0 ∧
    driveDiff I x / (1-x^2) + s*(c/τ-1/c) + (τ-1)/τ*c^2 = 0

theorem direct_eliminate {m s b : ℝ} (hm : 0 < m) (hs : 0 < s) (hb : 0 < b)
    (h : DirectRows m s b) :
    ∃ I x, (directPoly s I).IsRoot x ∧ b = m * (s*((1-x)/(1+x))-1) := by
  obtain ⟨I,x,c,τ,hx,hx',hc,ht,hd,hw⟩ := h
  have ht' : 1 < τ := by rw [ht]; exact lt_add_of_pos_right _ (div_pos hb hm)
  have hc' : 0 < c := by rw [hc]; exact div_pos (by linarith) (by linarith)
  have hh : s - τ/c = 0 := (mul_eq_zero.mp hd).resolve_left
    (div_pos (by linarith) (by linarith)).ne'
  have htau : τ = s*c := ((eq_div_iff hc'.ne').mp (sub_eq_zero.mp hh)).symm
  have hb' : b = m * (s*((1-x)/(1+x))-1) := by
    rw [← hc, ← htau, ht]
    field_simp
    ring
  refine ⟨I,x,?_,hb'⟩
  change (directPoly s I).eval x = 0
  rw [directPoly_eval]
  have hf : driveDiff I x / (1-x^2) + 1 - s/c + c^2 - c/s = 0 := by
    rw [htau] at hw
    have hp : 0 < 1-x^2 := by nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
    field_simp at hw ⊢
    linarith
  rw [hc] at hf
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1+x := by linarith
  rw [show 1-x^2 = (1-x)*(1+x) by ring] at hf
  field_simp at hf
  linarith

theorem direct_log_countable {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    {z : ℝ | DirectRows m s (Real.exp z)}.Countable := by
  let g := fun x : ℝ => Real.log (m * (s*((1-x)/(1+x))-1))
  have h : (⋃ I : Finset ℕ, g '' {x | (directPoly s I).IsRoot x}).Countable :=
    Set.countable_iUnion fun I =>
      (Polynomial.finite_setOfPred_isRoot (directPoly_ne_zero hs I)).countable.image g
  refine h.mono ?_
  intro z hz
  obtain ⟨I,x,hr,hb⟩ := direct_eliminate hm hs (Real.exp_pos z) hz
  exact mem_iUnion.mpr ⟨I,x,hr,by simp [g, ← hb]⟩

theorem countable_no_interval {S : Set ℝ} (h : S.Countable) : interior S = ∅ := by
  let := h.to_subtype
  have hd : Dense (⋂ z : S, ({z.val} : Set ℝ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_singleton.isOpen_compl)
      (fun z => by
        rw [← interior_eq_empty_iff_dense_compl]
        exact interior_singleton _)
  rw [interior_eq_empty_iff_dense_compl]
  apply hd.mono
  intro x hx hxs
  exact (mem_iInter.mp hx ⟨x,hxs⟩) rfl

theorem direct_private_no_ball {E : Type} [TopologicalSpace E] (m s : E → ℝ)
    (hm : ∀ y, 0 < m y) (hs : ∀ y, 0 < s y) :
    interior {p : E × ℝ | DirectRows (m p.1) (s p.1) (Real.exp p.2)} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨y,z⟩ hz
  have hh : z ∈ interior {w | DirectRows (m y) (s y) (Real.exp w)} :=
    mem_interior_iff_mem_nhds.mpr
      ((continuous_const.prodMk continuous_id : Continuous (fun w : ℝ => (y,w))).continuousAt
        (mem_interior_iff_mem_nhds.mp hz))
  rw [countable_no_interval (direct_log_countable (hm y) (hs y))] at hh
  exact hh

section Binary
variable {K : Type} [Field K] [CharP K 2]

def doubled (u v a b d : K) : K := a^2 + (u+v)*b + u*v*d^2

/-- Quotient rule for fixed ordinary coefficients. The product uv has
Euler derivative uv + uv. The numerator has degree one. -/
def levelResponse (u v a b d D : K) : K :=
  (((u+v)*D) * doubled u v a b d -
    ((u+v)*D) * ((u+v)*b + (u*v+u*v)*d^2)) / doubled u v a b d ^ 2

theorem fixed_level_factor (u v a b d D : K) :
    levelResponse u v a b d D =
    (u+v)*D*(a^2 + u*v*d^2) / doubled u v a b d ^ 2 := by
  unfold levelResponse doubled
  rw [CharTwo.add_self_eq_zero]
  ring

theorem fixed_level_iff {u v a b d D : K} (hu : u+v ≠ 0)
    (hd : d ≠ 0) (hz : doubled u v a b d ≠ 0) :
    levelResponse u v a b d D = 0 ↔ D = 0 ∨ u*v = (a/d)^2 := by
  rw [fixed_level_factor, div_eq_zero_iff, mul_eq_zero, mul_eq_zero,
    div_pow, eq_div_iff (pow_ne_zero 2 hd)]
  have he : a^2 + u*v*d^2 = 0 ↔ u*v*d^2 = a^2 := by
    rw [add_comm, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  simp [he, hu, hz]

theorem fixed_level_center {u v a b d D : K} (hu : u+v ≠ 0)
    (hd : d ≠ 0) (hz : doubled u v a b d ≠ 0) (hD : D ≠ 0)
    (hr : levelResponse u v a b d D = 0) : u*v = (a/d)^2 :=
  ((fixed_level_iff hu hd hz).mp hr).resolve_left hD

/-- Exceptional row, even when the drive levels are nonzero and distinct. -/
theorem vanished_row_off_center {u v : K} (hn : u*v ≠ 1) :
    doubled u v 1 0 1 ≠ 0 ∧ levelResponse u v 1 0 1 0 = 0 ∧ u*v ≠ (1/1 : K)^2 := by
  simp [doubled, levelResponse, add_comm (1 : K), add_eq_zero_iff_eq_neg, CharTwo.neg_eq, hn]

/-- The two selected-vacancy arrays coincide under seam reversal.
The index permutation need not fix each individual site. -/
theorem reflection_cancel {ι : Type} [Fintype ι] (r : Equiv.Perm ι)
    (l t : ι → K) (h : ∀ i, t (r i) = l i) :
    ∑ i, l i + ∑ i, t i = 0 := by
  rw [← Equiv.sum_comp r t]
  simp_rw [h]
  exact CharTwo.add_self_eq_zero _

/-- With identical reflected marking and response arrays, both sums vanish. -/
theorem reflection_pair {ι : Type} [Fintype ι] (r : Equiv.Perm ι)
    (l t dl dt : ι → K) (h : ∀ i, t (r i) = l i)
    (h' : ∀ i, dt (r i) = dl i) :
    (∑ i, l i) + (∑ i, t i) = 0 ∧ (∑ i, dl i) + (∑ i, dt i) = 0 :=
  ⟨reflection_cancel r l t h, reflection_cancel r dl dt h'⟩

/-- Nonzero roots and seam factors of the centered two-cell example.
The linear coefficient is also the formal derivative in characteristic two. -/
theorem centered_seams {u v b c x : K} (hc : c ≠ 0) (hb : b ≠ 0)
    (h : u*v = c^2) (hne : u+v ≠ 0)
    (hx : x^2 + (u+v)*x + b^2*c^2 = 0) :
    x ≠ 0 ∧ (v+c)*(x+b*c) ≠ 0 ∧ (u+c)*(x+b*c) ≠ 0 := by
  have huv : u ≠ v := by
    intro he
    exact hne (he ▸ CharTwo.add_self_eq_zero v)
  have hu : u + c ≠ 0 := by
    rw [Ne, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
    intro e
    rw [e, sq] at h
    exact huv (e.trans (mul_left_cancel₀ hc h).symm)
  have hv : v + c ≠ 0 := by
    rw [Ne, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
    intro e
    rw [e, sq] at h
    exact huv ((mul_right_cancel₀ hc h).trans e.symm)
  have hbc := mul_ne_zero hb hc
  have hs : x+b*c ≠ 0 := by
    rw [Ne, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
    intro he
    rw [he, mul_pow, add_comm _ ((u+v)*(b*c)), add_assoc, CharTwo.add_self_eq_zero,
      add_zero] at hx
    exact mul_ne_zero hne hbc hx
  refine ⟨?_, mul_ne_zero hv hs, mul_ne_zero hu hs⟩
  intro e
  rw [e] at hx
  simp [hb,hc] at hx
end Binary

/- A score interface. Every component of z, including coordinate 0 for
the driven activity, ranges independently over all real logarithms. -/
structure Scores (m : ℕ) where
  alt : (Fin (m+1) → ℝ) → ℝ → ℝ → ℝ
  wall : (Fin (m+1) → ℝ) → ℝ → ℝ → ℝ
  periodic : (Fin (m+1) → ℝ) → ℕ → ℝ → ℝ → ℝ
  optimum : (Fin (m+1) → ℝ) → ℝ → ℝ

variable {m : ℕ}
def Threshold (S : Scores m) (z : Fin (m+1) → ℝ) (Q : ℝ) (r : ℝ → ℝ) : Prop :=
  Q ∈ Ioo (0:ℝ) 1 ∧ r Q ∈ Ioo (0:ℝ) 1 ∧
  (∀ᶠ q in 𝓝 Q, r q ∈ Icc (0:ℝ) 1 ∧ ∀ y ∈ Icc (0:ℝ) 1,
    S.alt z q y ≤ S.alt z q (r q)) ∧
  S.wall z Q (r Q) = 0 ∧
  ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun q => S.wall z q (r q)) d Q

def LocalSet (S : Scores m) : Set (Fin (m+1) → ℝ) :=
  {z | ∃ Q r, Threshold S z Q r ∧ HasDerivAt (S.alt z Q) 0 (r Q) ∧
    HasDerivAt (S.wall z Q) 0 (r Q)}

def Wins (S : Scores m) (z : Fin (m+1) → ℝ) (n : ℕ) (q : ℝ) : Prop :=
  ∃ y ∈ Icc (0:ℝ) 1, S.periodic z n q y = S.optimum z q

def widths (S : Scores m) (z : Fin (m+1) → ℝ) (V : Set ℝ) (n : ℕ) : ℝ :=
  sSup {w | ∃ a b : ℝ, a < b ∧ w = b - a ∧
    ∀ q ∈ Ioo a b, q ∈ V ∧ Wins S z n q}

/-- One fixed side, width window and branch for both parities.
The intervals near Q below carry actual interior winners. -/
def GlobalSet (S : Scores m) (M : ℝ) : Set (Fin (m+1) → ℝ) :=
  {z | ∃ Q r, Threshold S z Q r ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℝ,
    (V = Ioo Q (Q+δ) ∨ V = Ioo (Q-δ) Q) ∧ V ⊆ Ioo 0 1 ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, a < b ∧
      ∀ q ∈ Ioo a b, q ∈ V ∧ |q-Q| < ε ∧
        ∃ y ∈ Ioo (0:ℝ) 1, S.periodic z n q y = S.optimum z q) ∧
    ∃ k : Fin 2 → ℝ, (∀ p, 0 < k p) ∧
      (∀ p, Tendsto (fun j : ℕ => let n := 2*j + p.val;
        -Real.log (widths S z V n) / (n:ℝ)) atTop (𝓝 (k p))) ∧
      M < max (k 0) (k 1) / min (k 0) (k 1)}

structure Family where
  Cell : Type
  ordinary : Cell → ℕ
  score : (g : Cell) → Scores (ordinary g)

def Ball (F : Family) (g : F.Cell) (M : ℝ) : Prop :=
  (interior (GlobalSet (F.score g) M)).Nonempty

def P3 (F : Family) : Prop := ∃ g, ∀ M : ℝ, 2 < M → Ball F g M
def P2 (F : Family) : Prop := ∀ M : ℝ, 2 < M → ∃ g, Ball F g M
def P1 (F : Family) : Prop := ∃ g, ∃ M : ℝ, 2 < M ∧ Ball F g M
def L (F : Family) : Prop := ∃ g, (interior (LocalSet (F.score g))).Nonempty

theorem p3_to_p2 {F : Family} (h : P3 F) : P2 F := by
  obtain ⟨g,hg⟩ := h
  exact fun M hM => ⟨g,hg M hM⟩

theorem p2_to_p1 {F : Family} (h : P2 F) : P1 F := by
  obtain ⟨g,hg⟩ := h 3 (by norm_num)
  exact ⟨g,3,by norm_num,hg⟩

theorem threshold_crossing {S : Scores m} {z Q r} (h : Threshold S z Q r) :
    ∃ d : ℝ, d ≠ 0 ∧ ∀ᶠ q in 𝓝[≠] Q, 0 < d * (S.wall z q (r q) / (q-Q)) := by
  obtain ⟨_,_,_,h0,d,hd,hder⟩ := h
  refine ⟨d,hd,?_⟩
  have ht := (tendsto_const_nhds (x := d)).mul hder.tendsto_slope
  simpa [slope_def_field,h0] using ht.eventually (lt_mem_nhds (mul_self_pos.mpr hd))

theorem active_sandwich {f g h : ℝ → ℝ} {x d : ℝ}
    (hg : HasDerivAt g d x) (hh : HasDerivAt h 0 x)
    (h₁ : g x = f x) (h₂ : h x = f x)
    (he : ∀ᶠ y in 𝓝 x, g y ≤ f y ∧ f y ≤ h y) : HasDerivAt f 0 x := by
  have hl : IsLocalMax (fun y => g y - h y) x := by
    filter_upwards [he] with y hy
    change g y - h y ≤ g x - h x
    rw [h₁,h₂,sub_self]
    exact sub_nonpos.mpr (le_trans hy.1 hy.2)
  have hd : d = 0 := by simpa using hl.hasDerivAt_eq_zero (hg.sub hh)
  subst d
  rw [hasDerivAt_iff_tendsto_slope]
  have hmin := hg.tendsto_slope.min hh.tendsto_slope
  have hmax := hg.tendsto_slope.max hh.tendsto_slope
  rw [min_self] at hmin
  rw [max_self] at hmax
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
    simp only [slope_def_field,h₁,h₂]
    rcases le_total x y with hxy|hyx
    · exact min_le_of_left_le (div_le_div_of_nonneg_right (sub_le_sub hy.1 le_rfl) (sub_nonneg.mpr hxy))
    · exact min_le_of_right_le (div_le_div_of_nonpos_of_le (sub_nonpos.mpr hyx) (sub_le_sub hy.2 le_rfl))
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
    simp only [slope_def_field,h₁,h₂]
    rcases le_total x y with hxy|hyx
    · exact le_max_of_le_right (div_le_div_of_nonneg_right (sub_le_sub hy.2 le_rfl) (sub_nonneg.mpr hxy))
    · exact le_max_of_le_left (div_le_div_of_nonpos_of_le (sub_nonpos.mpr hyx) (sub_le_sub hy.1 le_rfl))

/-- Uniform upper convergence and lower semicontinuity at a threshold. -/
def H1 (S : Scores m) : Prop :=
  ∀ z Q r, Threshold S z Q r →
    (∀ n : ℕ, 0 < n → ∀ y ∈ Icc (0:ℝ) 1, S.periodic z n Q y ≤ S.optimum z Q) ∧
    (∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℝ, |q-Q| < δ → S.optimum z Q - e ≤ S.optimum z q ∧
        ∀ y ∈ Icc (0:ℝ) 1, S.periodic z n q y ≤ S.alt z Q (r Q) + e)

/-- Smooth active minorants, valid also across changes of sign.
Only first derivatives of the minorants are used. -/
def Supports (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ g d, HasDerivAt g d x ∧ g x = f x ∧ ∀ᶠ y in 𝓝 x, g y ≤ f y

def H2 (S : Scores m) : Prop :=
  ∀ z Q r, Threshold S z Q r →
    Supports (S.alt z Q) (r Q) ∧ Supports (S.wall z Q) (r Q)

/-- Local estimates required of the isolated-wall expansion.
The index n can depend on y. The envelope controls only the *sum*
of finite spacing error and n times the alternating loss. -/
def H3 (S : Scores m) : Prop :=
  ∀ z Q r, Threshold S z Q r →
    ∃ B, HasDerivAt B 0 (r Q) ∧ B (r Q) = 0 ∧
    ∀ᶠ y in 𝓝 (r Q), y ≠ r Q → ∃ n : ℕ, 0 < n ∧ ∃ err : ℝ,
      S.wall z Q y = n * (S.periodic z n Q y - S.alt z Q y) + err ∧
      n * (S.alt z Q (r Q) - S.alt z Q y) + |err| ≤ B y

theorem accumulating_contact {S : Scores m} {z Q r} (h : Threshold S z Q r) (hu : H1 S)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, a < b ∧
      ∀ q ∈ Ioo a b, |q-Q| < ε ∧ Wins S z n q) :
    S.optimum z Q ≤ S.alt z Q (r Q) := by
  by_contra! hh
  let e := (S.optimum z Q - S.alt z Q (r Q))/3
  obtain ⟨δ,hδ,hb⟩ := (hu z Q r h).2 e (by unfold e; linarith)
  obtain ⟨n,hn,a,b,hab,hw'⟩ := (hb.and (hw δ hδ)).exists
  obtain ⟨q,hq⟩ := nonempty_Ioo.mpr hab
  obtain ⟨hq',y,hy,he⟩ := hw' q hq
  obtain ⟨hl,hr⟩ := hn q hq'
  specialize hr y hy
  unfold e at hl hr
  linarith

theorem global_local {S : Scores m} (hu : H1 S) (hs : H2 S) (he : H3 S) (M : ℝ) :
    GlobalSet S M ⊆ LocalSet S := by
  rintro z ⟨Q,r,h,_,_,_,_,_,hw,_⟩
  have ha := accumulating_contact h hu (by
    intro ε hε
    filter_upwards [hw ε hε] with n hn
    obtain ⟨a,b,hab,hw'⟩ := hn
    refine ⟨a,b,hab,?_⟩
    intro q hq
    obtain ⟨_,hle,y,hy,hy'⟩ := hw' q hq
    exact ⟨hle,y,Ioo_subset_Icc_self hy,hy'⟩)
  obtain ⟨⟨f,d,hf,hf',hf''⟩,g,t,hg,hg',hg''⟩ := hs z Q r h
  have hy : ∀ᶠ y in 𝓝 (r Q), y ∈ Icc (0:ℝ) 1 :=
    Filter.mem_of_superset (Ioo_mem_nhds h.2.1.1 h.2.1.2) Ioo_subset_Icc_self
  refine ⟨Q,r,h,?_,?_⟩
  · apply active_sandwich hf (hasDerivAt_const _ (S.alt z Q (r Q))) hf' rfl
    filter_upwards [hf'',hy] with y hy₁ hy₂
    exact ⟨hy₁,h.2.2.1.self_of_nhds.2 y hy₂⟩
  · obtain ⟨B,hB,hB',hR⟩ := he z Q r h
    apply active_sandwich hg hB hg' (hB'.trans h.2.2.2.1.symm)
    filter_upwards [hg'',hy,hR] with y hy₁ hy₂ hy₃
    by_cases eq : y = r Q
    · exact ⟨hy₁,by rw [eq,hB',h.2.2.2.1]⟩
    obtain ⟨n,hn,err,h0,he'⟩ := hy₃ eq
    have hh := le_trans ((hu z Q r h).1 n hn y hy₂) ha
    refine ⟨hy₁,?_⟩
    linarith [le_abs_self err, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

theorem p1_to_local {F : Family}
    (hu : ∀ g, H1 (F.score g)) (hs : ∀ g, H2 (F.score g))
    (he : ∀ g, H3 (F.score g)) (h : P1 F) : L F := by
  obtain ⟨g,M,_,hball⟩ := h
  exact ⟨g,hball.mono (interior_mono (global_local (hu g) (hs g) (he g) M))⟩

/- Countably many analytic identities, with an arbitrary change of table
at every point. No regularity of a selector is assumed. -/
theorem analytic_table_exclusion {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Countable ι] (f : ι → E → ℝ)
    (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    (hn : ∀ i, ∃ x, f i x ≠ 0) :
    interior {x | ∃ i, f i x = 0} = ∅ := by
  have hd : ∀ i, Dense {x | f i x ≠ 0} := by
    intro i
    rw [dense_iff_inter_open]
    rintro U hU ⟨u,hu⟩
    by_contra hem
    have eq : f i =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hu] with y hy
      by_contra hy'
      exact hem ⟨y,hy,hy'⟩
    obtain ⟨x,hx⟩ := hn i
    exact hx ((ha i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ _) eq (mem_univ x))
  have ho : ∀ i, IsOpen {x | f i x ≠ 0} := by
    intro i
    exact (isClosed_eq (continuousOn_univ.mp (ha i).continuousOn) continuous_const).isOpen_compl
  rw [interior_eq_empty_iff_dense_compl]
  apply (dense_iInter_of_isOpen ho hd).mono
  rintro x hx ⟨i,hi⟩
  exact (mem_iInter.mp hx i) hi

/-- Pair occupation complement preserves the product comparison.
The drive activities cancel for unnormalized positive four-sector masses. -/
theorem exchange_products {u v a b c d A B C D k : ℝ}
    (h₀ : a = k*D) (h₁ : u*b = k*C) (h₂ : v*c = k*B) (h₃ : u*v*d = k*A)
    (hu : u ≠ 0) (hv : v ≠ 0) : a*d*B*C = A*D*b*c := by
  apply mul_left_cancel₀ (mul_ne_zero hu hv)
  calc
    _ = a*(u*v*d)*B*C := by ring
    _ = A*D*(u*b)*(v*c) := by rw [h₀,h₁,h₂,h₃]; ring
    _ = _ := by ring

/-- A constant tuned diagonal in two logarithmic coordinates has no interior. -/
theorem tuned_diagonal :
    interior {p : ℝ × ℝ | p.1 = p.2} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ hp
  have h : y ∈ interior ({x} : Set ℝ) := by
    apply mem_interior_iff_mem_nhds.mpr
    have he := (continuous_const.prodMk continuous_id :
      Continuous (fun w : ℝ => (x,w))).continuousAt (x := y)
      (mem_interior_iff_mem_nhds.mp hp)
    filter_upwards [he] with z hz
    exact Eq.symm hz
  rw [interior_singleton] at h
  exact h

/-- End-coefficient obstruction after specialization on a shared component. -/
theorem exceptional_end_parity {l r : ℤ} (hl : Odd l) :
    64*r + 32*(l+r) + 16*l ≠ 0 := by
  obtain ⟨k,hk⟩ := hl
  omega

theorem shared_terminal_contradiction (σ A L₀ R₀ V : ℝ)
    (ha : A = -8) (hl : L₀ = -2 - 2*σ) (hr : R₀ = 2 - 2*σ)
    (hv : V = 0) : A ≠ V-L₀+R₀ := by
  linarith

/-- Rooted path. Eq. (4.5) before eliminating t. -/
def pathRows (F μ C U V C' U' V' t : ℝ) : Prop :=
  C + μ*(U+t*V) = 0 ∧
  F*(1-F^2)*(C'+μ*(U'+t*V')) + μ*(1-t)*(-U+t*V) = 0

theorem path_fiber_unique {F μ C U V C' U' V' t w : ℝ} (hm : 0 < μ)
    (hv : V = 0 → U + F*(1-F^2)*V' - V < 0)
    (h : pathRows F μ C U V C' U' V' t)
    (k : pathRows F μ C U V C' U' V' w) : t = w := by
  by_cases he : V = 0
  · specialize hv he
    rw [he,sub_zero] at hv
    have ht := h.2
    have hw := k.2
    rw [he] at ht hw
    apply mul_left_cancel₀ (mul_ne_zero hm.ne' hv.ne)
    linarith
  · apply mul_left_cancel₀ (mul_ne_zero hm.ne' he)
    linarith [h.1,k.1]

/-- Pair of a selected even step and its subsequent selected odd step. -/
theorem path_pair_negative {F r : ℝ} (hF : 0 < F) (hu : F < 1)
    (hr : r = (1-F)/(1+F)) (i : ℕ) :
    -4*F+(1+r)*r^i*((r-1)*(1-F^2+2*i*F)+4*r*F) < 0 := by
  have hp : 0 < 1+F := by linarith
  have h : 0 < r := by rw [hr]; exact div_pos (by linarith) hp
  have h' : r < 1 := by rw [hr]; exact (div_lt_iff₀ hp).mpr (by linarith)
  have ht : (r-1)*(1-F^2+2*i*F) + 4*r*F ≤ 4*F*r^2/(1+r) := by
    have ha : (r-1)*(1-F^2)+4*r*F = 4*F*r^2/(1+r) := by
      rw [eq_div_iff (by linarith : 1+r ≠ 0),hr]
      field_simp
      ring
    rw [← ha]
    have hi : (0:ℝ) ≤ 2*i*F := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hF.le
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h'.le) hi]
  have hc : 0 < 1+r := by linarith
  have hh := mul_le_mul_of_nonneg_left ht (mul_pos hc (pow_pos h i)).le
  have hz : (1+r)*r^i*(4*F*r^2/(1+r)) = 4*F*r^(i+2) := by
    rw [pow_add]
    field_simp
  rw [hz] at hh
  have hx := pow_lt_one₀ h.le h' (show i+2 ≠ 0 by omega)
  linarith [mul_lt_mul_of_pos_left hx hF]

theorem rail_decrease {A B Z s : ℝ} (ha : 0 < A+B)
    (hz : 0 < Z) (hz' : Z < 1) (hs : 0 < s) (hs' : s < 1)
    (hp : 2*(A*B+Z) ≤ (A+B)*(1+Z)) :
    -(A+B)*(1+Z*s^2) + 2*(A*B+Z)*s < 0 := by
  have h₁ : Z*s < 1 := (mul_lt_of_lt_one_right hz hs').trans hz'
  have h₂ := mul_pos (sub_pos.mpr hs') (sub_pos.mpr h₁)
  linarith [mul_pos ha h₂, mul_le_mul_of_nonneg_right hp hs.le]

/-- Scalar consequence of the two-rail overlap lower bound. -/
theorem rail_positive {j j' C C' A : ℝ} (hj : 0 < j) (hd : 0 < j')
    (hc : 0 < C) (hk : 0 ≤ C')
    (hb : 2*(2*j*j'*C + j^2*C')/(1+j^2*C) ≤ A) : 0 < A := by
  apply lt_of_lt_of_le _ hb
  have h := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hj) hd) hc
  exact div_pos (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg j) hk)))
    (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sq_nonneg j) hc.le))

/-- A nonphysical scalar model witnessing simultaneous consistency.
The scale is arbitrary and the threshold moves with every log activity
through the scalar function q₀. -/
def testScores (q₀ : (Fin (m+1) → ℝ) → ℝ) : Scores m where
  alt := fun _ _ _ => 0
  wall := fun z q _ => q - q₀ z
  periodic := fun _ _ _ _ => 0
  optimum := fun _ _ => 0

theorem testScores_inputs (q₀ : (Fin (m+1) → ℝ) → ℝ) :
    H1 (testScores q₀) ∧ H2 (testScores q₀) ∧ H3 (testScores q₀) := by
  refine ⟨?_,?_,?_⟩
  · intro z Q r _
    refine ⟨fun _ _ _ _ => le_rfl,?_⟩
    intro e he
    refine ⟨1,by norm_num,Eventually.of_forall ?_⟩
    intro n q _
    simp [testScores,he.le]
  · intro z Q r _
    constructor
    · exact ⟨_,_,hasDerivAt_const _ 0,rfl,Eventually.of_forall fun _ => le_rfl⟩
    · exact ⟨_,_,hasDerivAt_const _ (Q-q₀ z),rfl,Eventually.of_forall fun _ => le_rfl⟩
  · intro z Q r h
    refine ⟨_,hasDerivAt_const _ 0,rfl,Eventually.of_forall ?_⟩
    intro y _
    refine ⟨1,by norm_num,0,?_,?_⟩
    · simpa [testScores] using h.2.2.2.1
    · simp [testScores]

theorem testScores_threshold (q₀ : (Fin (m+1) → ℝ) → ℝ) (z : Fin (m+1) → ℝ)
    (h : q₀ z ∈ Ioo (0:ℝ) 1) :
    Threshold (testScores q₀) z (q₀ z) (fun _ => 1/2) := by
  refine ⟨h,by norm_num,Eventually.of_forall ?_,sub_self _,1,one_ne_zero,?_⟩
  · intro q
    exact ⟨by norm_num, fun _ _ => le_rfl⟩
  · exact (hasDerivAt_id' (q₀ z)).sub_const _

section Slot
variable {K : Type} [Field K] [CharP K 2]

/-- On the slot a+bX with X²=0, coefficients (c,u,v) specify cI+uX+v∂. -/
def Kills (a b c u v : K) : Prop := c*a+v*b = 0 ∧ c*b+u*a = 0

theorem one_slot_annihilator {a b c u v : K} (hn : a ≠ 0 ∨ b ≠ 0) :
    Kills a b c u v ↔ ∃ t : K, c = t*(a*b) ∧ u = t*b^2 ∧ v = t*a^2 := by
  constructor
  · rintro ⟨h,k⟩
    rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at h k
    rcases hn with ha|hb
    · refine ⟨v/a^2,?_,?_,?_⟩
      · field_simp
        linear_combination h
      · field_simp
        linear_combination b*h-a*k
      · field_simp
    · refine ⟨u/b^2,?_,?_,?_⟩
      · field_simp
        linear_combination k
      · field_simp
      · field_simp
        linear_combination a*k-b*h
  · rintro ⟨t,rfl,rfl,rfl⟩
    constructor <;> rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] <;> ring

theorem annihilator_nonzero {a b : K} (hn : a ≠ 0 ∨ b ≠ 0) :
    Kills a b (a*b) (b^2) (a^2) ∧ (b^2 ≠ 0 ∨ a^2 ≠ 0) := by
  refine ⟨(one_slot_annihilator hn).mpr ⟨1,by simp⟩,?_⟩
  simpa only [ne_eq,sq_eq_zero_iff] using hn.symm

/-- Coefficients in the order 1, X, Y, XY. -/
def gate (w : K) (p : K × K × K × K) : K × K × K × K :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2+w*p.1)

def slotOp (z u v s t : K) (p : K × K × K × K) : K × K × K × K :=
  let (a,b,c,d) := p
  (z*a+s*b+t*c, z*b+u*a+t*d, z*c+v*a+s*d, z*d+u*c+v*b)

theorem gate_involution (w : K) (p : K × K × K × K) :
    gate w (gate w p) = p := by
  rcases p with ⟨a,b,c,d⟩
  simp [gate,add_assoc,CharTwo.add_self_eq_zero]

theorem gate_conjugation (w z u v s t : K) (p : K × K × K × K) :
    gate w (slotOp z u v s t (gate w p)) =
      slotOp z (u+w*t) (v+w*s) s t p := by
  rcases p with ⟨a,b,c,d⟩
  simp only [gate,slotOp, Prod.mk.injEq]
  refine ⟨True.intro,by ring,by ring,?_⟩
  have he := CharTwo.add_self_eq_zero (w*z*a)
  linear_combination he

def contractX (l r : K) (p : K × K × K × K) : K × K :=
  (l*p.1+r*p.2.1,l*p.2.2.1+r*p.2.2.2)

omit [CharP K 2] in
theorem contraction_transport (z u v s t l r h : K) (p : K × K × K × K)
    (hl : r*u = h*l) (hr : l*s = h*r) :
    contractX l r (slotOp z u v s t p) =
    ((z+h)*(contractX l r p).1+t*(contractX l r p).2,
     (z+h)*(contractX l r p).2+v*(contractX l r p).1) := by
  rcases p with ⟨a,b,c,d⟩
  simp only [contractX,slotOp,Prod.mk.injEq]
  constructor
  · linear_combination a*hl+b*hr
  · linear_combination c*hl+d*hr
end Slot

/-- Two nonzero reflected numerators cancel without constraining uv.
This is a residue-field example at the level of reduced observations. -/
theorem reflection_exception {K : Type} [Field K] [CharP K 2] {w : K} (hw : w ≠ 0)
    (hne : w ≠ 1) :
    (1:K) + w ≠ 0 ∧ doubled 1 w 1 0 1 ≠ 0 ∧
    levelResponse 1 w 1 0 1 0 = 0 ∧ 1*w ≠ (1/1 : K)^2 ∧
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a+a = 0 ∧ b+b = 0 := by
  obtain ⟨hz,he,hp⟩ := vanished_row_off_center (u:=1) (v:=w) (by simpa using hne)
  refine ⟨?_,hz,he,hp,1,w,one_ne_zero,hw,CharTwo.add_self_eq_zero _,CharTwo.add_self_eq_zero _⟩
  rw [Ne,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  exact Ne.symm hne

end PHYS437.StationaryObstructions

