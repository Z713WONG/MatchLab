import PoseModel
noncomputable section
namespace PHYS437.PoseCompetition
open Finset Real

/-- The normalized state law is the conditional mixed moment.
    All singletons are legal. No independence of shared variables is used. -/
theorem factor_iff {ι Y : Type*} [DecidableEq ι]
    (legal : Finset ι → Prop) (single : ∀ i, legal {i})
    (W : Finset ι → ℝ) (hW : 0 < W ∅)
    (E : (Y → ℝ) → ℝ) (z : ι → Y → ℝ)
    (mixed : ∀ M, legal M → W M / W ∅ = E (fun y => ∏ i ∈ M, z i y)) :
    (∃ w : ι → ℝ, ∀ M, legal M → W M / W ∅ = ∏ i ∈ M, w i) ↔
      ∀ M, legal M → 2 ≤ M.card →
        E (fun y => ∏ i ∈ M, z i y) = ∏ i ∈ M, E (z i) := by
  constructor
  · rintro ⟨w,hw⟩ M hM _
    have he (i : ι) : w i = E (z i) := by
      simpa using (hw {i} (single i)).symm.trans (mixed {i} (single i))
    rw [← mixed M hM, hw M hM]
    exact prod_congr rfl (fun i _ => he i)
  · intro h
    refine ⟨fun i => E (z i),fun M hM => ?_⟩
    by_cases h2 : 2 ≤ M.card
    · exact (mixed M hM).trans (h M hM h2)
    by_cases h0 : M.card = 0
    · rw [card_eq_zero.mp h0, prod_empty, div_self hW.ne']
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show M.card = 1 by omega)
    simpa using mixed {i} hM

def logBound (x y η : ℝ) := 0 < x ∧ 0 < y ∧
  -η ≤ log y - log x ∧ log y - log x ≤ η

theorem sector_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f d : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i)
    {η : ℝ} (hd : ∀ i ∈ s, |d i| ≤ η) :
    logBound (∑ i ∈ s, f i) (∑ i ∈ s, f i * exp (d i)) η := by
  have h := sum_pos hf hs
  have l : (∑ i ∈ s, f i)*exp (-η) ≤ ∑ i ∈ s, f i * exp (d i) := by
    rw [sum_mul]
    exact sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp (hd i hi)).1) (hf i hi).le)
  have u : (∑ i ∈ s, f i * exp (d i)) ≤ (∑ i ∈ s, f i)*exp η := by
    rw [sum_mul]
    exact sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp (hd i hi)).2) (hf i hi).le)
  have p := mul_pos h (exp_pos (-η))
  refine ⟨h,p.trans_le l,?_,?_⟩
  · have t := log_le_log p l
    rw [log_mul h.ne' (exp_pos _).ne', log_exp] at t
    linarith
  · have t := log_le_log (p.trans_le l) u
    rw [log_mul h.ne' (exp_pos _).ne', log_exp] at t
    linarith

def multiplier {ι : Type*} (yes no : Finset ι) (base now : ι → ℝ) :=
  ((∑ i ∈ yes, now i) / (∑ i ∈ no, now i)) /
    ((∑ i ∈ yes, base i) / (∑ i ∈ no, base i))

def protectedSign (R P η : ℝ) :=
  |log R - log P| ≤ 2*η ∧
  (2*η < |log P| → (1 < R ↔ 1 < P) ∧ (R < 1 ↔ P < 1))

/-- The gain can be a product over occupied edges. The actual initial
    weights, including their initial correlations, enter both ratios. -/
theorem protect {ι : Type*} (yes no : Finset ι) (hy : yes.Nonempty) (hn : no.Nonempty)
    (base gain d : ι → ℝ) (hb : ∀ i, 0 < base i) (hg : ∀ i, 0 < gain i)
    {η : ℝ} (hd : ∀ i, |d i| ≤ η) :
    protectedSign (multiplier yes no base (fun i => base i * gain i * exp (d i)))
      (multiplier yes no base (fun i => base i * gain i)) η := by
  let f := fun i => base i * gain i
  change protectedSign (multiplier yes no base (fun i => f i * exp (d i))) (multiplier yes no base f) η
  have hp (i : ι) : 0 < f i := mul_pos (hb i) (hg i)
  obtain ⟨py,ry,ly,uy⟩ := sector_bound yes hy f d (fun i _ => hp i) (fun i _ => hd i)
  obtain ⟨pn,rn,ln,un⟩ := sector_bound no hn f d (fun i _ => hp i) (fun i _ => hd i)
  have b := div_pos (sum_pos (fun i _ => hb i) hy) (sum_pos (fun i _ => hb i) hn)
  have r := div_pos (div_pos ry rn) b
  have p' := div_pos (div_pos py pn) b
  unfold protectedSign multiplier
  change |log _ - log _| ≤ _ ∧ _
  have h : |log (multiplier yes no base (fun i => f i * exp (d i))) -
      log (multiplier yes no base f)| ≤ 2*η := by
    unfold multiplier
    rw [log_div (div_pos ry rn).ne' b.ne', log_div (div_pos py pn).ne' b.ne',
        log_div ry.ne' rn.ne', log_div py.ne' pn.ne']
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨h,?_⟩
  change 2*η < |log ((∑ i ∈ yes, f i) / (∑ i ∈ no, f i) / _)| → _
  rw [← log_lt_log_iff zero_lt_one r, ← log_lt_log_iff zero_lt_one p',
    ← log_lt_log_iff r zero_lt_one, ← log_lt_log_iff p' zero_lt_one, log_one]
  intro ht
  unfold multiplier at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases lt_abs.mp ht with h1 | h2 <;> constructor <;> constructor <;> intro <;> linarith

end PHYS437.PoseCompetition
