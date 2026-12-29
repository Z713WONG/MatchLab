import Std

namespace PHYS437.BridgeThreshold
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open OrderedRing Field.IsOrdered

/-- Cosine coordinate scaled by 112000 s. -/
def polar (s μ : R) : R := 112000*s*μ

/-- The squared distance from the core to the second centre. -/
def coreSq (s μ : R) : R := 1 + s*s - 2*s*μ

/-- Squared distance from the free patch to the second centre, scaled by 40000. -/
def patchSq (s μ : R) : R := 78400 + 40000*s*s - polar s μ

def captured (s μ : R) : Prop :=
  -1 ≤ μ ∧ μ ≤ 1 ∧ 1 ≤ coreSq s μ ∧ patchSq s μ ≤ 137*137

/-- The lower end in the scaled coordinate is the patch-contact angle. -/
def cut (s : R) : R := 40000*s*s + 59631

def window (s : R) : Prop := 59631 < 16000*s*s ∧ 200*s < 417

theorem upper_test (s : R) (hs : 1 ≤ s) :
    cut s < 112000*s ↔ 200*s < 417 := by
  unfold cut
  have hp : 0 < 200*s - 143 := by grind
  have h := mul_lt_mul_iff_of_pos_left (a := 200*s) (b := 417) hp
  grind

theorem capture_window (s : R) (hs : 1 ≤ s) :
    (cut s < 56000*s*s ∧ cut s < 112000*s) ↔ window s := by
  rw [upper_test s hs]
  unfold cut window
  grind

theorem capture_iff (s μ : R) (hs : 1 ≤ s) :
    captured s μ ↔ cut s ≤ polar s μ ∧ polar s μ ≤ 56000*s*s ∧ polar s μ ≤ 112000*s := by
  have hp : 0 < 112000*s := by grind
  have h1 := mul_le_mul_iff_of_pos_left (a := μ) (b := 1) hp
  have h2 := mul_le_mul_iff_of_pos_left (a := -1) (b := μ) hp
  have h3 := mul_pos (a := s) (b := s) (by grind) (by grind)
  unfold captured cut patchSq coreSq polar
  grind

theorem upper_closed (s μ : R) (hs : 1 ≤ s) (hc : captured s μ) :
    200*s ≤ 417 := by
  have h := (capture_iff s μ hs).mp hc
  have hp : 0 < 200*s - 143 := by grind
  have h' := mul_le_mul_iff_of_pos_left (a := 200*s) (b := 417) hp
  unfold cut at h
  grind

theorem captured_core_bound (s μ : R) (hs : 1 ≤ s) (hc : captured s μ) :
    40000 * coreSq s μ ≤ 217*217 ∧
    (40000 * coreSq s μ = 217*217 ↔ 200*s = 417 ∧ μ = 1) := by
  have h := (capture_iff s μ hs).mp hc
  have h0 := upper_closed s μ hs hc
  have hp : 0 < 417 + 200*s := by grind
  have h1 := mul_le_mul_of_nonneg_left h0 (le_of_lt hp)
  have h2 := mul_lt_mul_iff_of_pos_left (a := 200*s) (b := 417) hp
  have h3 := mul_lt_mul_iff_of_pos_left (a := μ) (b := 1) (show 0 < 112000*s by grind)
  unfold cut polar at h
  unfold captured at hc
  unfold coreSq
  grind

theorem singleton_outside (s μ ν : R) (hs : 1 ≤ s) (hw : ¬window s)
    (hm : captured s μ) (hn : captured s ν) : μ = ν := by
  have h := fun ha => hw ((capture_window s hs).mp ha)
  have hm' := (capture_iff s μ hs).mp hm
  have hn' := (capture_iff s ν hs).mp hn
  have hp : 0 < 112000*s := by grind
  have h1 := mul_lt_mul_iff_of_pos_left (a := μ) (b := ν) hp
  have h2 := mul_lt_mul_iff_of_pos_left (a := ν) (b := μ) hp
  unfold polar at hm' hn'
  grind

theorem capture_nontrivial (s : R) (hs : 1 ≤ s) :
    (∃ μ ν : R, captured s μ ∧ captured s ν ∧ μ < ν) ↔ window s := by
  have hp : 0 < 112000*s := by grind
  constructor
  · intro ⟨μ, ν, hm, hn, hlt⟩
    by_cases hw : window s
    · exact hw
    · have := singleton_outside s μ ν hs hw hm hn
      grind
  · intro hw
    have hw' := (capture_window s hs).mpr hw
    letI : Decidable (56000*s*s ≤ 112000*s) := Classical.propDecidable _
    let top := if 56000*s*s ≤ 112000*s then 56000*s*s else 112000*s
    have ht : cut s < top ∧ top ≤ 56000*s*s ∧ top ≤ 112000*s := by unfold top; split <;> grind
    have hpol (x : R) : polar s (x / (112000*s)) = x := by
      unfold polar
      grind
    refine ⟨cut s / (112000*s), top / (112000*s), ?_, ?_, ?_⟩
    · rw [capture_iff s _ hs, hpol]
      grind
    · rw [capture_iff s _ hs, hpol]
      grind
    · apply (mul_lt_mul_iff_of_pos_left hp).mp
      change polar s _ < polar s _
      rw [hpol, hpol]
      exact ht.1

end PHYS437.BridgeThreshold
