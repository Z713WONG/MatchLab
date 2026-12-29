import ContactSynergy.Size
import ContactSynergy.Chain

namespace PHYS437.ContactSynergy
noncomputable section
open Real MeasureTheory Set

/-- Volume of one diameter-q crowder. -/
def volumeQ (q : ℝ) := Real.pi*q^3/6

theorem split_cost {q : ℝ} (hq : 0 < q) (φ core overlap : ℝ) :
    exp (-φ*((core-overlap)/volumeQ q)) =
      exp (-φ*(core/volumeQ q)) * exp (φ*(overlap/volumeQ q)) ∧
    0 < volumeQ q := by
  refine ⟨?_, by unfold volumeQ; positivity⟩
  rw [← exp_add]
  congr 1
  ring

/-- Input V is the raw volume of the intersection of the bound core's exclusion
ball with the union of the two DNA exclusion balls, at separation and size 2. -/
def sector (V : ℝ → ℝ) (A : Set ℝ) :=
  ∫ m in A, exp (0.2*(V m/volumeQ 2)) / 2

def dSector (V : ℝ → ℝ) := sector V (Ico (-1) (angularEdge 2))
def bSector (V : ℝ → ℝ) := sector V (Icc (angularEdge 2) 1)

def reference (V : ℝ → ℝ) (u : ℝ) :=
  gamma (1/4) (1-angularMass 2+u*angularMass 2)
    (dSector V + u*bSector V) (exp 0.35) 1

/-- Named input for the reference clamp. The integral boxes are unverified. -/
def H2 (V : ℝ → ℝ) : Prop :=
  dSector V ∈ Icc 1.473653470 1.473653471 ∧
  bSector V ∈ Icc 0.017667784 0.017667785 ∧
  exp 0.35 ∈ Icc 1.419067548 1.419067549 ∧
  exp 8.65 ∈ Icc 5710.14673 5710.14674

theorem reference_box {V : ℝ → ℝ} (h : H2 V) :
    reference V (exp 8.65) ∈ Icc 1.617325 1.617326 ∧
    reference V 1 ∈ Icc 1.013333 1.013334 := by
  obtain ⟨⟨d₀,d₁⟩,⟨b₀,b₁⟩,⟨f₀,f₁⟩,⟨u₀,u₁⟩⟩ := h
  have lo := mul_le_mul u₀ b₀ (by norm_num) (exp_pos _).le
  have hi := mul_le_mul u₁ b₁ (by linarith) (by norm_num)
  have lf := mul_le_mul u₀ f₀ (by norm_num) (exp_pos _).le
  have uf := mul_le_mul u₁ f₁ (exp_pos _).le (by norm_num)
  unfold reference gamma
  rw [clamp_mass]
  simp only [mem_Icc, div_mul_div_comm]
  have hj : 0 < 1 - 0.0546125 / 5.6 + exp 8.65 * (0.0546125 / 5.6) := by positivity
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

end
end PHYS437.ContactSynergy
