import BridgeThreshold.Capture
import BridgeThreshold.Odds
import Mathlib.Tactic.FieldSimp

namespace PHYS437.BridgeThreshold
open MeasureTheory Set
noncomputable section

def legalWeights (b n : Spacing → ℝ) : Prop :=
  (∀ s, 0 ≤ b s ∧ (0 < b s ↔ s ∈ interior) ∧ 0 < n s) ∧
  ∀ ν : Measure Spacing, IsProbabilityMeasure ν → Integrable b ν ∧ Integrable n ν

def avg (ν : Measure Spacing) (f : Spacing → ℝ) := ∫ s, f s ∂ν
def odds (b n : Spacing → ℝ) (ν : Measure Spacing) := avg ν b / avg ν n
def prob (b n : Spacing → ℝ) (ν : Measure Spacing) := avg ν b / (avg ν b + avg ν n)
def ratio (b n B N : Spacing → ℝ) (ν : Measure Spacing) := odds B N ν / odds b n ν
def values (b n B N : Spacing → ℝ) : Set ℝ :=
  {r | ∃ ν : Measure Spacing, admissible ν ∧ ratio b n B N ν = r}

variable {b n B N : Spacing → ℝ} {ν : Measure Spacing}

theorem avg_pos (h : legalWeights b n) (hv : admissible ν) :
    0 < avg ν b ∧ 0 < avg ν n := by
  obtain ⟨ib,in'⟩ := h.2 ν hv.1
  have := hv.1
  constructor
  · apply (integral_pos_iff_support_of_nonneg (fun s => (h.1 s).1) ib).mpr
    exact hv.2.trans_le (measure_mono fun s hs => ((h.1 s).2.1.mpr hs).ne')
  · apply (integral_pos_iff_support_of_nonneg (fun s => (h.1 s).2.2.le) in').mpr
    have hu : 0 < ν univ := by simp
    exact hu.trans_le (measure_mono fun s _ => (h.1 s).2.2.ne')

theorem same_law (h : legalWeights b n) (H : legalWeights B N) (hv : admissible ν) :
    (odds b n ν < odds B N ν ↔ prob b n ν < prob B N ν) ∧
    ratio b n B N ν = (avg ν B / avg ν b) / (avg ν N / avg ν n) := by
  obtain ⟨hb,hn⟩ := avg_pos h hv
  obtain ⟨hB,hN⟩ := avg_pos H hv
  exact ⟨odds_probability hb.le hn hB.le hN, quotient_reweight⟩

theorem outside_zero (h : legalWeights b n) {s : Spacing} (hs : s ∉ interior) : b s = 0 :=
  le_antisymm (le_of_not_gt (mt (h.1 s).2.1.mp hs)) (h.1 s).1

theorem pair_counterexample (h : legalWeights b n) (H : legalWeights B N)
    (s : Spacing) (hs : s ∈ interior) (gap : B s / b s < N contact / n contact) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ admissible (pairLaw s ε) ∧
      odds B N (pairLaw s ε) < odds b n (pairLaw s ε) := by
  obtain ⟨ε,he,hu,_,_,_,_,hrev⟩ :=
    two_atom_reversal (h.1 contact).2.2 (H.1 contact).2.2 (h.1 s).2.2 (H.1 s).2.2
      ((h.1 s).2.1.mpr hs) ((H.1 s).2.1.mpr hs) gap
  refine ⟨ε,he,hu,pair_admissible s hs he hu,?_⟩
  simp only [odds, avg, integral_pair s he hu, outside_zero h contact_out,
    outside_zero H contact_out, mul_zero, zero_add]
  exact hrev

theorem avg_bound {f g : Spacing → ℝ} {c : ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hp : ∀ s, f s ≤ c*g s) :
    avg ν f ≤ c * avg ν g := by
  unfold avg
  rw [← integral_const_mul]
  exact integral_mono hf (hg.const_mul c) hp

theorem avg_strict {f g : Spacing → ℝ} {c : ℝ}
    (hv : admissible ν) (hf : Integrable f ν) (hg : Integrable g ν)
    (hp : ∀ s, c*g s ≤ f s) (hs : ∀ s ∈ interior, c*g s < f s) :
    c * avg ν g < avg ν f := by
  unfold avg
  rw [← integral_const_mul, ← sub_pos, ← integral_sub hf (hg.const_mul c)]
  apply (integral_pos_iff_support_of_nonneg (f := fun s => f s - c*g s)
    (fun s => sub_nonneg.mpr (hp s)) (hf.sub (hg.const_mul c))).mpr
  exact hv.2.trans_le (measure_mono fun s h => (sub_pos.mpr (hs s h)).ne')

theorem ratio_bound (h : legalWeights b n) (H : legalWeights B N) (hv : admissible ν)
    {l u : ℝ} (hl : 0 < l) (hb : ∀ s, l*b s ≤ B s) (hn : ∀ s, N s ≤ u*n s) :
    l/u ≤ ratio b n B N ν := by
  obtain ⟨ib,inn⟩ := h.2 ν hv.1
  obtain ⟨iB,iN⟩ := H.2 ν hv.1
  obtain ⟨pb,pn⟩ := avg_pos h hv
  obtain ⟨_,pN⟩ := avg_pos H hv
  rw [(same_law h H hv).2]
  refine le_trans (div_le_div_of_nonneg_left hl.le (div_pos pN pn)
    ((div_le_iff₀ pn).mpr (avg_bound iN inn hn))) (div_le_div_of_nonneg_right ?_ (div_pos pN pn).le)
  · apply (le_div_iff₀ pb).mpr
    unfold avg
    rw [← integral_const_mul]
    exact integral_mono (ib.const_mul l) iB hb


theorem ratio_strict (h : legalWeights b n) (H : legalWeights B N) (hv : admissible ν)
    {l u : ℝ} (hl : 0 < l) (hb : ∀ s ∈ interior, l*b s < B s)
    (hn : ∀ s, N s ≤ u*n s) :
    l/u < ratio b n B N ν := by
  obtain ⟨ib,inn⟩ := h.2 ν hv.1
  obtain ⟨iB,iN⟩ := H.2 ν hv.1
  obtain ⟨pb,pn⟩ := avg_pos h hv
  obtain ⟨_,pN⟩ := avg_pos H hv
  have weak (s : Spacing) : l*b s ≤ B s := by
    by_cases hs : s ∈ interior
    · exact (hb s hs).le
    · rw [outside_zero h hs, mul_zero]
      exact (H.1 s).1
  rw [(same_law h H hv).2]
  have hN := (div_le_iff₀ pn).mpr (avg_bound iN inn hn)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left hl.le (div_pos pN pn) hN)
    (div_lt_div_of_pos_right ((lt_div_iff₀ pb).mpr (avg_strict hv iB ib weak hb)) (div_pos pN pn))

end
end PHYS437.BridgeThreshold

