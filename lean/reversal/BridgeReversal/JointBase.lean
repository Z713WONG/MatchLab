import BridgeReversal.Focus
import BridgeReversal.Law

namespace PHYS437.BridgeReversal

noncomputable def countWeight (w : Edge → ℝ) (M : Selection) := (M.card:ℝ)*weight w M

theorem countSum (w : Edge → ℝ) {E : List Edge} (h : E.Nodup) :
    (∑ m ∈ pool E, countWeight w m) = moment w (matchings E) := by
  have hi : Set.InjOn List.toFinset (↑(matchings E).toFinset : Set (List Edge)) := by
    intro m hm n hn hmn
    exact sublistInj h ((matchingSpec _ _).mp (List.mem_toFinset.mp hm)).1
      ((matchingSpec _ _).mp (List.mem_toFinset.mp hn)).1 hmn
  rw [pool,Finset.sum_image hi,List.sum_toFinset _ (matchingUnique h)]
  have hw : ∀ m ∈ matchings E, m.Nodup :=
    fun m hm => ((matchingSpec _ _).mp hm).1.nodup h
  generalize matchings E = M at hw ⊢
  induction M with
  | nil => simp [moment]
  | cons m M ih =>
    have he := hw m (.head _)
    rw [List.map_cons,List.sum_cons,countWeight,List.toFinset_card_of_nodup he,weightMass w he,
      ih (fun g hg => hw g (.tail _ hg)),moment]

noncomputable def zPoly (S : Finset Selection) (F : Selection → ℝ → ℝ) (x : ℝ) :=
  ∑ M ∈ S, F M x
noncomputable def eventPoly (S : Finset Selection) (F : Selection → ℝ → ℝ) (e : Edge) (x : ℝ) :=
  ∑ M ∈ S, if e ∈ M then F M x else 0
noncomputable def meanPoly (S : Finset Selection) (F : Selection → ℝ → ℝ) (x : ℝ) :=
  ∑ M ∈ S, (M.card:ℝ) * F M x

theorem selectTwo {a b c d : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (h : a 0 < b 0) (k : c 0 < d 0) :
    ∃ x, 0 < x ∧ a x < b x ∧ c x < d x := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ((isOpen_lt ha hb).inter (isOpen_lt hc hd)) 0 ⟨h,k⟩
  refine ⟨ε/2,by linarith,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < ε/2)]
  linarith

theorem polynomialSums {S : Finset Selection} {F : Selection → ℝ → ℝ} (e : Edge)
    (hf : ∀ M, Continuous (F M)) :
    Continuous (zPoly S F) ∧ Continuous (eventPoly S F e) ∧ Continuous (meanPoly S F) := by
  refine ⟨continuous_finsetSum _ (fun M _ => hf M),?_,?_⟩
  · unfold eventPoly
    apply continuous_finsetSum (f:=fun M x => if e ∈ M then F M x else 0)
    intro M _
    by_cases h : e ∈ M
    · simp only [ite_eq_left h]; exact hf M
    · simp only [ite_eq_right h]; exact continuous_const
  · exact continuous_finsetSum _ (fun M _ => continuous_const.mul (hf M))

theorem scaledSums {e : Edge} {E : List Edge} {F : Selection → ℝ → ℝ} {x k : ℝ}
    {w : Edge → ℝ} (hs : (e::E).Nodup)
    (hf : ∀ M ∈ pool (e::E), F M x = weight w M * k) :
    let S := pool (e::E)
    zPoly S F x = Z w (e::E) * k ∧ eventPoly S F e x = forced w e E * k ∧
      meanPoly S F x = moment w (matchings (e::E)) * k := by
  intro S
  unfold zPoly eventPoly meanPoly S
  rw [← blueSum w hs, ← redSum w hs,← countSum w hs,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul, ← Finset.sum_filter]
  exact ⟨Finset.sum_congr rfl hf,
    Finset.sum_congr rfl (fun M hm => hf M (Finset.mem_filter.mp hm).1),
    Finset.sum_congr rfl (fun M hm => by rw [hf M hm,countWeight,mul_assoc])⟩

end PHYS437.BridgeReversal
