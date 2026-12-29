import BridgeReversal.Algebra
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace PHYS437.BridgeReversal

noncomputable def armProb (s x : ℝ) := x / ((1+s)*(1+s)+x)
noncomputable def armMean (s x : ℝ) := (x+2*s+2*s*s) / ((1+s)*(1+s)+x)
noncomputable def budgetBound (B q : ℝ) := armProb (q*B) B - armProb B B

theorem armObservables (s x : ℝ) :
    occupancy (lineWeight s x s) (1,2) outerEdges = armProb s x ∧
    mean (lineWeight s x s) ((1,2)::outerEdges) = armMean s x := by
  refine ⟨centerFormula _ _ _, ?_⟩
  have hm : matchings ((1,2)::outerEdges) =
      [[],[(2,3)],[(0,1)],[(0,1),(2,3)],[(1,2)]] := by rfl
  unfold mean Z armMean
  rw [hm]
  simp [moment, total, mass, lineWeight]
  ring

theorem meanPathRise {B s y : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hsB : s < B)
    (hy : 0 < y) (hyB : y ≤ B) : armMean s y < armMean B B := by
  have hb : 0 < B := by linarith
  have h0 : 0 < (1+s)*(1+s)+y := by positivity
  have h1 : 0 < (1+B)*(1+B)+B := by positivity
  have h2 : 0 < (1+s)*(1+s)+B := by positivity
  unfold armMean
  calc
    _ ≤ (B+2*s+2*s*s)/((1+s)*(1+s)+B) := by
      rw [div_le_div_iff₀ h0 h2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hyB)
        (mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ 1+s by positivity))]
    _ < _ := by
      rw [div_lt_div_iff₀ h2 h1]
      nlinarith only [mul_pos (sub_pos.mpr hsB)
        (show 0 < B^2+3*B*s+2*B+2*s+2 by positivity)]

theorem probApproach {B s y : ℝ} (hs : 0 < s) (hy : 0 < y) (hyB : y < B) :
    armProb s y < armProb s B ∧ armProb s B - armProb s y ≤ B-y := by
  have hb : 0 < B := by linarith
  let t := (1+s)*(1+s)
  have ht : 1 ≤ t := by unfold t; nlinarith
  have h0 : 0 < t+y := by linarith
  have h1 : 0 < t+B := by linarith
  change y/(t+y) < B/(t+B) ∧ B/(t+B)-y/(t+y) ≤ B-y
  constructor
  · rw [div_lt_div_iff₀ h0 h1]
    nlinarith [mul_pos (sub_pos.mpr hyB) (show 0 < t by linarith)]
  · rw [div_sub_div _ _ h1.ne' h0.ne', div_le_iff₀ (mul_pos h1 h0)]
    have ht' : 0 ≤ (t+B)*(t+y)-t := by
      nlinarith [show 0 ≤ B*y by positivity, show 0 ≤ t*B by positivity,
        show 0 ≤ t*y by positivity]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hyB.le) ht']

theorem budgetPath {B q δ : ℝ} (hb : 1 ≤ B) (hq : 0 < q)
    (hsmall : q ≤ 1/(B+(1+B)^2)^2) (hd : 0 < δ) :
    ∃ y : ℝ, 0 < y ∧ y < B ∧ q*B ≤ y ∧
      budgetBound B q - δ < armProb (q*B) y - armProb B B ∧
      armProb (q*B) y - armProb B B < budgetBound B q ∧
      armMean (q*B) y < armMean B B := by
  have hB : 0 < B := by linarith
  have hbig : B < (B+(1+B)^2)^2 := by
    nlinarith [show B+1 ≤ B+(1+B)^2 by nlinarith]
  have hq' : q*B < 1 := by
    rw [le_div_iff₀ (by positivity)] at hsmall
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hbig hq) hsmall
  have hs : 0 < q*B := by positivity
  have hsB : q*B < B := by linarith
  let y := max (q*B) (B-δ/2)
  have hyB : y < B := max_lt hsB (by linarith)
  have hys : q*B ≤ y := le_max_left _ _
  have hy : 0 < y := hs.trans_le hys
  have hyδ : B-δ/2 ≤ y := le_max_right _ _
  obtain ⟨hlo,hhi⟩ := probApproach hs hy hyB
  refine ⟨y,hy,hyB,hys,?_,?_,meanPathRise hs hq'.le hsB hy hyB.le⟩
  · unfold budgetBound
    linarith
  · unfold budgetBound
    linarith

/-- Sum all other weights at v after deleting f. -/
noncomputable def loadAt (w : Edge → ℝ) (v : Nat) (f : Edge) (E : List Edge) :=
  (E.map fun e => if e ≠ f ∧ (v = e.1 ∨ v = e.2) then w e else 0).sum

def within (B : ℝ) (w : Edge → ℝ) (E : List Edge) :=
  ∀ f ∈ E, loadAt w f.1 f E ≤ B ∧ loadAt w f.2 f E ≤ B

def strictTreatment (B q : ℝ) (w u : Edge → ℝ) (E : List Edge) :=
  simple E ∧ within B w E ∧ within B u E ∧
    ∀ e ∈ E, 0 < w e ∧ w e < u e ∧ q*u e ≤ w e

theorem pathWithin {s y B : ℝ} (hb : 0 ≤ B) (hs : s ≤ B) (hy : y ≤ B) :
    within B (lineWeight s y s) ((1,2)::outerEdges) := by
  intro f hf
  simp only [outerEdges, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> norm_num [loadAt,outerEdges,lineWeight] <;> grind

theorem pathBudgetWitness {B q δ : ℝ} (hb : 1 ≤ B) (hq : 0 < q)
    (hsmall : q ≤ 1/(B+(1+B)^2)^2) (hd : 0 < δ) :
    ∃ w u : Edge → ℝ, strictTreatment B q w u ((1,2)::outerEdges) ∧
      budgetBound B q - δ < occupancy w (1,2) outerEdges - occupancy u (1,2) outerEdges ∧
      occupancy w (1,2) outerEdges - occupancy u (1,2) outerEdges < budgetBound B q ∧
      mean w ((1,2)::outerEdges) < mean u ((1,2)::outerEdges) := by
  obtain ⟨y,hp,hy,hs,hlo,hhi,hm⟩ := budgetPath hb hq hsmall hd
  have hB : 0 < B := by linarith
  have hsB := hs.trans_lt hy
  have hs0 : 0 < q*B := by positivity
  refine ⟨lineWeight (q*B) y (q*B), lineWeight B B B, ?_, ?_⟩
  · refine ⟨by unfold simple outerEdges; decide, pathWithin hB.le hsB.le hy.le,
      pathWithin hB.le le_rfl le_rfl, ?_⟩
    intro e he
    simp only [outerEdges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num [lineWeight] <;> grind
  · rw [(armObservables _ _).1,(armObservables _ _).1,(armObservables _ _).2,
      (armObservables _ _).2]
    exact ⟨hlo,hhi,hm⟩

end PHYS437.BridgeReversal
