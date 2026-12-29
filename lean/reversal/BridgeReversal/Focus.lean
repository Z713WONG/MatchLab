import BridgeReversal.Cover

namespace PHYS437.BridgeReversal

noncomputable def focus (P : Pair) (x : ℝ) (f : Edge) : ℝ :=
  (if f ∈ P.1 ∪ P.2 then 1 else x) * ∏ i ∈ links P,
    (if f = i.1 then x⁻¹ else 1) * (if f = i.2 then x⁻¹ else 1)

noncomputable def score (P : Pair) (M : Selection) (x : ℝ) :=
  (∏ f ∈ M, if f ∈ P.1 ∪ P.2 then 1 else x) *
  ∏ i ∈ links P, if i.1 ∈ M ∨ i.2 ∈ M then 1 else x

theorem focusPositive (P : Pair) {x : ℝ} (hx : 0 < x) (f : Edge) : 0 < focus P x f := by
  unfold focus
  apply mul_pos
  · split <;> positivity
  · apply Finset.prod_pos
    intro i _
    apply mul_pos <;> split <;> positivity

theorem scoreContinuous (P : Pair) (M : Selection) : Continuous (score P M) := by
  unfold score
  apply Continuous.mul
  · apply continuous_finsetProd (f:=fun f x => if f ∈ P.1 ∪ P.2 then (1:ℝ) else x)
    intro f _
    by_cases hf : f ∈ P.1 ∪ P.2
    · simp only [ite_eq_left hf]; exact continuous_const
    · simp only [ite_eq_right hf]; exact continuous_id
  · apply continuous_finsetProd (f:=fun (i : Edge × Edge) x => if i.1 ∈ M ∨ i.2 ∈ M then (1:ℝ) else x)
    intro i _
    by_cases hi : i.1 ∈ M ∨ i.2 ∈ M
    · simp only [ite_eq_left hi]; exact continuous_const
    · simp only [ite_eq_right hi]; exact continuous_id

theorem scaleScore {P : Pair} {M : Selection} {x : ℝ} (hx : 0 < x)
    (hd : Disjoint P.1 P.2) (hm : separated M) :
    score P M x = weight (focus P x) M * x ^ (links P).card := by
  unfold score weight focus
  rw [Finset.prod_mul_distrib, mul_assoc, Finset.prod_comm (s:=M) (t:=links P),
      ← Finset.prod_const (s:=links P), ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hi
  have hn : i.1 ≠ i.2 := by
    intro h
    exact Finset.disjoint_left.mp hd ha (h.symm ▸ hb)
  have hnot : ¬(i.1 ∈ M ∧ i.2 ∈ M) :=
    fun h => Bool.false_ne_true (hf.symm.trans (hm _ h.1 _ h.2 hn))
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ _ (fun _ => x⁻¹),
    Finset.prod_ite_eq' _ _ (fun _ => x⁻¹)]
  by_cases h1 : i.1 ∈ M <;> by_cases h2 : i.2 ∈ M <;> simp_all [hx.ne']

theorem scoreOne {P : Pair} {M : Selection} (hc : covers P M) : score P M 0 = 1 := by
  unfold score
  rw [Finset.prod_eq_one (fun f hf => by simp only [ite_eq_left (hc.1 hf)]),
      Finset.prod_eq_one (fun i hi => by simp only [ite_eq_left (hc.2 i hi)]),one_mul]

theorem scoreVanish {P : Pair} {M : Selection} (hc : ¬covers P M) : score P M 0 = 0 := by
  unfold score
  by_cases h : M ⊆ P.1 ∪ P.2
  · have hn : ¬∀ i ∈ links P, i.1 ∈ M ∨ i.2 ∈ M := fun h' => hc ⟨h,h'⟩
    push Not at hn
    obtain ⟨i,hi,ha,hb⟩ := hn
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hi (by simp [ha,hb]))
  · obtain ⟨f,hf,hn⟩ := Finset.not_subset.mp h
    exact mul_eq_zero_of_left (Finset.prod_eq_zero hf (by simp [hn])) _

end PHYS437.BridgeReversal
