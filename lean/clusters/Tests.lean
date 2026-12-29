import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace PHYS437.ShieldingAndClusters
noncomputable section

def H2 (A B : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (A 1) (Set.Icc 1.85 1.85625) ∧
  ContinuousOn (B 1) (Set.Icc 1.85 1.85625) ∧
  ContinuousOn (fun q => A q 1.8) (Set.Icc 1.1875 1.21875) ∧
  ContinuousOn (fun q => B q 1.8) (Set.Icc 1.1875 1.21875) ∧
  A 1 1.85 ∈ Set.Icc 0.31431 0.31432 ∧ A 1 1.85625 ∈ Set.Icc 0.31431 0.31432 ∧
  B 1 1.85 ∈ Set.Icc 0.31495 0.31497 ∧ B 1 1.85625 ∈ Set.Icc 0.31385 0.31387 ∧
  A 1.1875 1.8 ∈ Set.Icc 0.25659 0.25660 ∧ A 1.21875 1.8 ∈ Set.Icc 0.24799 0.24800 ∧
  B 1.1875 1.8 ∈ Set.Icc 0.25748 0.25749 ∧ B 1.21875 1.8 ∈ Set.Icc 0.24793 0.24794

private def surface (a b c d q D : ℝ) : ℝ :=
  let blend := (q-1.1875)*(q-1.21875)/((1-1.1875)*(1-1.21875))
  blend * (a + (b-a)*(D-1.85)*160) + (1-blend)*(c + (d-c)*(q-1.1875)*32)

theorem H2_consistent : ∃ A B, H2 A B := by
  refine ⟨surface 0.314313 0.314313 0.256593 0.247992,
    surface 0.314959 0.313861 0.257486 0.247937, ?_⟩
  unfold H2 surface
  refine ⟨?_,?_,?_,?_,?_⟩
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  norm_num [Set.mem_Icc]

def Crossing (f : ℝ → ℝ) (l r : ℝ) : Prop :=
  0 < f l ∧ f r < 0 ∧ ∃ z ∈ Set.Ioo l r, f z = 0

private theorem interior {f : ℝ → ℝ} {l r : ℝ} (h : l ≤ r)
    (hc : ContinuousOn f (Set.Icc l r)) (hl : 0 < f l) (hr : f r < 0) :
    Crossing f l r := by
  obtain ⟨x,⟨h1,h2⟩,hx⟩ := intermediate_value_Icc' h hc (show 0 ∈ Set.Icc (f r) (f l) from
    ⟨hr.le,hl.le⟩)
  exact ⟨hl,hr,x,⟨h1.lt_of_ne (by rintro rfl; linarith),
    h2.lt_of_ne (by rintro rfl; linarith)⟩,hx⟩

theorem crossings (A B : ℝ → ℝ → ℝ) (h : H2 A B) :
    Crossing (fun D => B 1 D - A 1 D) 1.85 1.85625 ∧
    Crossing (fun q => B q 1.8 - A q 1.8) 1.1875 1.21875 := by
  obtain ⟨ca,cb,da,db,⟨_,a⟩,⟨b,_⟩,⟨c,_⟩,⟨_,d⟩,⟨_,e⟩,⟨f,_⟩,⟨g,_⟩,⟨_,i⟩⟩ := h
  exact ⟨interior (by norm_num) (cb.sub ca) (by linarith) (by linarith),
    interior (by norm_num) (db.sub da) (by linarith) (by linarith)⟩

/-- Improvement measured against one common beaded outcome. -/
def improvement (e h : ℝ) := |e| - |e+h|

theorem register_test {s w hs hw : ℝ}
    (a : s ∈ Set.Icc 122.630 124.941) (b : w ∈ Set.Icc (-22.057) (-18.978))
    (c : -hs ∈ Set.Icc 74.7518 74.7539) (d : -hw ∈ Set.Icc 41.0498 41.0519) :
    0 < s ∧ w < 0 ∧ 0 < s+hs ∧ w+hw < 0 ∧
    improvement s hs = -hs ∧ improvement w hw = hw ∧
    0 < improvement s hs ∧ improvement w hw < 0 ∧ |hs| < 4*|hw| := by
  have h1 : 0 < s := by linarith [a.1]
  have h2 : w < 0 := by linarith [b.2]
  have h3 : 0 < s+hs := by linarith [a.1,c.2]
  have h4 : w+hw < 0 := by linarith [d.1]
  have h5 : hs < 0 := by linarith [c.1]
  have h6 : hw < 0 := by linarith [d.1]
  refine ⟨h1,h2,h3,h4,?_⟩
  unfold improvement
  rw [abs_of_pos h1, abs_of_neg h2, abs_of_pos h3, abs_of_neg h4, abs_of_neg h5, abs_of_neg h6]
  refine ⟨by ring,by ring,by linarith,by linarith,by linarith [c.2,d.1]⟩

theorem holdout_test {c a g C A G : ℝ}
    (hc : c ∈ Set.Icc 1762.78 1768.17) (ha : a ∈ Set.Icc 1349.94 1579.28)
    (hg : g ∈ Set.Icc 1653.90 1659.59) (hC : C ∈ Set.Icc (-4377.85) (-4373.08))
    (hA : A ∈ Set.Icc (-4983.25) (-4958.10)) (hG : G ∈ Set.Icc (-4508.79) (-4501.60)) :
    0 < a ∧ a < g ∧ g < c ∧ A < G ∧ G < C ∧ C < 0 ∧
    -39.66 ≤ |a-g| - |c-g| ∧ |a-g| - |c-g| ≤ 206.46 ∧
    313.59 ≤ |A-G| - |C-G| := by
  simp only [Set.mem_Icc] at *
  have p : a < g := by linarith
  have q : g < c := by linarith
  have r : A < G := by linarith
  have t : G < C := by linarith
  rw [abs_of_neg (sub_neg.mpr p), abs_of_pos (sub_pos.mpr q),
      abs_of_neg (sub_neg.mpr r), abs_of_pos (sub_pos.mpr t)]
  refine ⟨by linarith,p,q,r,t,by linarith,by linarith,by linarith,by linarith⟩

theorem refinement_check :
    (0.0191353046 : ℝ) < 0.01915491473 - 0.00000006031 ∧
    (0.3014611110 : ℝ) < 0.30159801645 - 0.00000000204 := by norm_num

end
end PHYS437.ShieldingAndClusters
