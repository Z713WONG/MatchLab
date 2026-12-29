import BridgeReversal.Focus
import BridgeReversal.Retune

namespace PHYS437.BridgeReversal

noncomputable def scaledCoeff (P : Pair) (g : Edge → ℝ) (Q : Pair) (x : ℝ) :=
  score P Q.1 x * score P Q.2 x * weight g Q.2

theorem scaledZero {e : Edge} {E : List Edge} {P Q : Pair}
    (hs : (e::E).Nodup) (hp : P ∈ chains e E) (hq : Q ∈ pairPool e E)
    (g : Edge → ℝ) (hne : Q ≠ P) : scaledCoeff P g Q 0 = 0 := by
  obtain ⟨⟨_,hr⟩,he,hb,hb'⟩ := (pairSpec hs Q).mp hq
  have hn : e ∉ Q.2 := fun h => (List.nodup_cons.mp hs).1 (hb _ h)
  unfold scaledCoeff
  by_cases h : covers P Q.1
  · have h' : ¬ covers P Q.2 := fun h' =>
      hne (Prod.ext ((uniqueCover hs hp hr h).1 he) ((uniqueCover hs hp hb' h').2 hn))
    rw [scoreVanish h',mul_zero,zero_mul]
  · rw [scoreVanish h,zero_mul,zero_mul]

theorem scaledPositive {e : Edge} {E : List Edge} {P Q : Pair} {x : ℝ}
    (hs : (e::E).Nodup) (hp : P ∈ chains e E) (hq : Q ∈ pairPool e E)
    (g : Edge → ℝ) (hx : 0 < x) :
    scaledCoeff P g Q x = (x^(links P).card)^2 * coefficient (focus P x) g Q := by
  obtain ⟨⟨_,hr⟩,_,_,hb⟩ := (pairSpec hs Q).mp hq
  rw [scaledCoeff,scaleScore hx (chainDisjoint hs hp) hr,
    scaleScore hx (chainDisjoint hs hp) hb,coefficient,weightTreatment]
  ring

theorem focusSeparation {e : Edge} {E : List Edge} {P : Pair} {g : Edge → ℝ}
    {a b : ℝ} (hs : (e::E).Nodup) (hp : P ∈ chains e E) (hg : positive g (e::E))
    (ht : a * gainRatio e g P < b) :
    ∃ w, positive w (e::E) ∧ a * response w g e E < b := by
  let A := pairPool e E
  have hpA : P ∈ A := (Finset.mem_filter.mp hp).1
  let F := fun (x : ℝ) => ∑ Q ∈ A, scaledCoeff P g Q x * (a * gainRatio e g Q - b)
  have hc : Continuous F := by
    apply continuous_finsetSum (f:=fun Q x => scaledCoeff P g Q x * (a * gainRatio e g Q - b))
    intro Q _
    exact (((scoreContinuous P Q.1).mul (scoreContinuous P Q.2)).mul
      continuous_const).mul continuous_const
  have hz : F 0 < 0 := by
    unfold F
    rw [Finset.sum_eq_single_of_mem P hpA (by
      intro Q hq hne; rw [scaledZero hs hp hq g hne, zero_mul])]
    have hgw := (coefficientPos hs hg hg hpA).2.1
    unfold bluePart at hgw
    rw [(Finset.mem_filter.mp hp).2] at hgw
    simp at hgw
    rw [scaledCoeff,scoreOne fullColors.1,scoreOne fullColors.2,one_mul,one_mul]
    exact mul_neg_of_pos_of_neg hgw (sub_neg.mpr ht)
  obtain ⟨x,hx,hf⟩ := positiveNear hc (continuous_const (y:=(0:ℝ))) hz
  change F x < 0 at hf
  let w := focus P x
  have hw : positive w (e::E) := fun f _ => focusPositive P hx f
  refine ⟨w,hw,?_⟩
  have hd : 0 < ∑ Q ∈ A, coefficient w g Q :=
    Finset.sum_pos (fun _ hq => (coefficientPos hs hw hg hq).1) ⟨P,hpA⟩
  rw [response,averageIdentity hs hw hg,← mul_div_assoc,div_lt_iff₀ hd]
  have hk : F x = (x^(links P).card)^2 *
      (a * (∑ Q ∈ A, coefficient w g Q * gainRatio e g Q) - b * ∑ Q ∈ A, coefficient w g Q) := by
    unfold F
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q hq
    rw [scaledPositive hs hp hq g hx]
    unfold w
    ring
  rw [hk] at hf
  exact sub_neg.mp (neg_of_mul_neg_right hf (by positivity))

end PHYS437.BridgeReversal
