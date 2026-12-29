import BridgeReversal.Pairs

namespace PHYS437.BridgeReversal

open Classical
noncomputable def component (e : Edge) (U : Selection) :=
  U.filter (fun f => ∀ P : Edge → Prop, P e →
    (∀ a ∈ U, ∀ b ∈ U, P a → apart a b = false → P b) → P f)

theorem componentSub (e : Edge) (U : Selection) : component e U ⊆ U :=
  fun _ hf => (Finset.mem_filter.mp hf).1

theorem componentSelf {e : Edge} {U : Selection} (he : e ∈ U) : e ∈ component e U :=
  Finset.mem_filter.mpr ⟨he,fun _ hp _ => hp⟩

theorem componentStep {e f h : Edge} {U : Selection}
    (hf : f ∈ component e U) (hh : h ∈ U) (ha : apart f h = false) :
    h ∈ component e U := by
  obtain ⟨hfu,hp⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨hh,fun P he hc => hc f hfu h hh (hp P he hc) ha⟩

noncomputable def redPart (e : Edge) (P : Pair) :=
  P.1 ∩ component e (P.1 ∪ P.2)
noncomputable def bluePart (e : Edge) (P : Pair) :=
  P.2 ∩ component e (P.1 ∪ P.2)
noncomputable def exchange (e : Edge) (P : Pair) : Pair :=
  (redPart e P ∪ (P.2 \ component e (P.1 ∪ P.2)),
   bluePart e P ∪ (P.1 \ component e (P.1 ∪ P.2)))

theorem exchangeUnion (e : Edge) (P : Pair) :
    (exchange e P).1 ∪ (exchange e P).2 = P.1 ∪ P.2 := by
  ext f
  simp [exchange,redPart,bluePart]
  tauto

theorem exchangeTwice (e : Edge) (P : Pair) : exchange e (exchange e P) = P := by
  unfold exchange redPart bluePart
  have hu := exchangeUnion e P
  unfold exchange redPart bluePart at hu
  simp only [hu]
  apply Prod.ext <;> ext f <;> simp <;> tauto

theorem separateMix {A B : Selection} (e : Edge) (ha : separated A) (hb : separated B) :
    separated ((A ∩ component e (A ∪ B)) ∪ (B \ component e (A ∪ B))) := by
  intro f hf h hh hne
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at hf hh
  rcases hf with ⟨hf,fc⟩ | ⟨hf,fc⟩ <;> rcases hh with ⟨hh,hc⟩ | ⟨hh,hc⟩
  · exact ha _ hf _ hh hne
  · cases hd : apart f h with
    | true => rfl
    | false => exact False.elim (hc (componentStep fc (Finset.mem_union_right _ hh) hd))
  · rw [apartSymm]
    cases hd : apart h f with
    | true => rfl
    | false => exact False.elim (fc (componentStep hc (Finset.mem_union_right _ hf) hd))
  · exact hb _ hf _ hh hne

theorem pairSpec {E : List Edge} {e : Edge} (hs : (e::E).Nodup) (P : Pair) :
    P ∈ pairPool e E ↔
      ((∀ f ∈ P.1, f ∈ e::E) ∧ separated P.1) ∧ e ∈ P.1 ∧
      (∀ f ∈ P.2, f ∈ E) ∧ separated P.2 := by
  rw [pairPool, Finset.mem_product, Finset.mem_filter,poolSpec hs,poolSpec (List.nodup_cons.mp hs).2]
  tauto

theorem exchangeMember {E : List Edge} {e : Edge} {P : Pair}
    (hs : (e::E).Nodup) (hp : P ∈ pairPool e E) : exchange e P ∈ pairPool e E := by
  obtain ⟨⟨ha,ha'⟩,he,hb,hb'⟩ := (pairSpec hs P).mp hp
  have hc := componentSelf (Finset.mem_union_left P.2 he)
  apply (pairSpec hs _).mpr
  refine ⟨⟨?_,separateMix e ha' hb'⟩,?_,?_,?_⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact ha _ (Finset.mem_inter.mp hf).1
    · exact .tail _ (hb _ (Finset.mem_sdiff.mp hf).1)
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he,hc⟩)
  · intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · exact hb _ (Finset.mem_inter.mp hf).1
    · obtain ⟨hf,hfc⟩ := Finset.mem_sdiff.mp hf
      rcases List.mem_cons.mp (ha _ hf) with rfl | hf
      · exact False.elim (hfc hc)
      · exact hf
  · simpa only [exchange,bluePart,Finset.union_comm P.1 P.2] using separateMix e hb' ha'

end PHYS437.BridgeReversal
