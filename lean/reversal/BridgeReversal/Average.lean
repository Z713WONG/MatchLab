import BridgeReversal.Swap

namespace PHYS437.BridgeReversal

noncomputable def gainRatio (e : Edge) (g : Edge → ℝ) (P : Pair) :=
  weight g (redPart e P) / weight g (bluePart e P)

noncomputable def coefficient (w g : Edge → ℝ) (P : Pair) :=
  weight w P.1 * weight (treatment w g) P.2

theorem splitWeight (w : Edge → ℝ) (A C : Selection) :
    weight w A = weight w (A ∩ C) * weight w (A \ C) := by
  have h : Disjoint (A ∩ C) (A \ C) := Finset.disjoint_left.mpr (by
    intro f hf hg
    exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_inter.mp hf).2)
  have he : A ∩ C ∪ (A \ C) = A := by ext; simp
  unfold weight
  rw [← Finset.prod_union h,he]

theorem exchangedWeight (w : Edge → ℝ) (A B C : Selection) :
    weight w ((A ∩ C) ∪ (B \ C)) = weight w (A ∩ C) * weight w (B \ C) := by
  exact Finset.prod_union (Finset.disjoint_left.mpr (by
    intro f hf hg
    exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_inter.mp hf).2))

theorem weightTreatment (w g : Edge → ℝ) (A : Selection) :
    weight (treatment w g) A = weight w A * weight g A := Finset.prod_mul_distrib

theorem exchangeProduct {w g : Edge → ℝ} {e : Edge} {P : Pair}
    (hg : 0 < weight g (bluePart e P)) :
    weight (treatment w g) (exchange e P).1 * weight w (exchange e P).2 =
    coefficient w g P * gainRatio e g P := by
  unfold exchange coefficient gainRatio
  unfold redPart bluePart at *
  simp only [exchangedWeight]
  rw [splitWeight w P.1 (component e (P.1 ∪ P.2)),
      splitWeight (treatment w g) P.2 (component e (P.1 ∪ P.2))]
  simp only [weightTreatment]
  field_simp

theorem coefficientPos {w g : Edge → ℝ} {e : Edge} {E : List Edge} {P : Pair}
    (hs : (e::E).Nodup) (hw : positive w (e::E)) (hg : positive g (e::E))
    (hp : P ∈ pairPool e E) : 0 < coefficient w g P ∧
      0 < weight g (bluePart e P) ∧ 0 < gainRatio e g P := by
  obtain ⟨⟨ha,_⟩,_,hb,_⟩ := (pairSpec hs P).mp hp
  have hb' : 0 < weight g (bluePart e P) :=
    Finset.prod_pos fun f hf => hg f (.tail _ (hb f (Finset.mem_inter.mp hf).1))
  refine ⟨mul_pos (Finset.prod_pos fun f hf => hw f (ha f hf)) ?_,hb',div_pos ?_ hb'⟩
  · exact Finset.prod_pos fun f hf =>
      mul_pos (hw f (.tail _ (hb f hf))) (hg f (.tail _ (hb f hf)))
  · exact Finset.prod_pos fun f hf => hg f (ha f (Finset.mem_inter.mp hf).1)

theorem averageIdentity {w g : Edge → ℝ} {e : Edge} {E : List Edge}
    (hs : (e::E).Nodup) (hw : positive w (e::E)) (hg : positive g (e::E)) :
    odds (occupancy (treatment w g) e E) / odds (occupancy w e E) =
    (∑ P ∈ pairPool e E, coefficient w g P * gainRatio e g P) /
      ∑ P ∈ pairPool e E, coefficient w g P := by
  have he := (List.nodup_cons.mp hs).1
  have hn := (List.nodup_cons.mp hs).2
  have hv : positive (treatment w g) (e::E) :=
    fun f hf => mul_pos (hw _ hf) (hg _ hf)
  have hsum :
      (∑ P ∈ pairPool e E, coefficient w g P * gainRatio e g P) =
      ∑ P ∈ pairPool e E, weight (treatment w g) P.1 * weight w P.2 :=
    Finset.sum_bij' (fun P _ => exchange e P) (fun P _ => exchange e P)
      (fun _ hp => exchangeMember hs hp) (fun _ hp => exchangeMember hs hp)
      (fun P _ => exchangeTwice e P) (fun P _ => exchangeTwice e P)
      (fun _ hp => (exchangeProduct (coefficientPos hs hw hg hp).2.1).symm)
  rw [hsum, deletionOdds he hv, deletionOdds he hw]
  unfold pairPool coefficient
  rw [Finset.sum_product,Finset.sum_product,← Finset.sum_mul_sum,← Finset.sum_mul_sum,
      redSum _ hs,blueSum _ hn,redSum _ hs,blueSum _ hn,markedDeletion _ he,markedDeletion _ he]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end PHYS437.BridgeReversal
