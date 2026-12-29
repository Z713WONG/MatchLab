import BridgeReversal.Average
import Mathlib.Data.Finset.Max

namespace PHYS437.BridgeReversal

open Classical

noncomputable def through (e : Edge) (P : Pair) : Pair := (redPart e P,bluePart e P)

noncomputable def chains (e : Edge) (E : List Edge) :=
  (pairPool e E).filter fun P => component e (P.1 ∪ P.2) = P.1 ∪ P.2

theorem componentIdem {U : Selection} {e : Edge} (he : e ∈ U) :
    component e (component e U) = component e U := by
  refine Finset.Subset.antisymm (componentSub _ _) ?_
  intro f hf
  have hh := (Finset.mem_filter.mp hf).2
  exact hh (fun g => g ∈ component e (component e U)) (componentSelf (componentSelf he))
    (fun a _ b hb ha hab =>
      componentStep ha (componentStep (componentSub _ _ ha) hb hab) hab)

theorem throughUnion (e : Edge) (P : Pair) :
    (through e P).1 ∪ (through e P).2 = component e (P.1 ∪ P.2) := by
  ext f
  have h := show f ∈ component e (P.1 ∪ P.2) → f ∈ P.1 ∪ P.2 from fun hf => componentSub _ _ hf
  simp [through,redPart,bluePart] at *
  tauto

theorem throughChain {e : Edge} {E : List Edge} {P : Pair}
    (hs : (e::E).Nodup) (hp : P ∈ pairPool e E) : through e P ∈ chains e E := by
  obtain ⟨⟨ha,ha'⟩,he,hb,hb'⟩ := (pairSpec hs P).mp hp
  have hm := Finset.mem_union_left P.2 he
  apply Finset.mem_filter.mpr
  refine ⟨(pairSpec hs _).mpr ?_,by rw [throughUnion,componentIdem hm]⟩
  refine ⟨⟨fun f hf => ha f (Finset.mem_inter.mp hf).1,?_⟩,
    Finset.mem_inter.mpr ⟨he,componentSelf hm⟩,fun f hf => hb f (Finset.mem_inter.mp hf).1,?_⟩
  · exact fun _ hf _ hh => ha' _ (Finset.mem_inter.mp hf).1 _ (Finset.mem_inter.mp hh).1
  · exact fun _ hf _ hh => hb' _ (Finset.mem_inter.mp hf).1 _ (Finset.mem_inter.mp hh).1

theorem chainGain {e : Edge} {E : List Edge} {P : Pair} (g : Edge → ℝ)
    (hp : P ∈ chains e E) :
    gainRatio e g P = weight g P.1 / weight g P.2 := by
  unfold gainRatio redPart bluePart
  rw [(Finset.mem_filter.mp hp).2]
  simp

theorem chainDisjoint {e : Edge} {E : List Edge} {P : Pair}
    (hs : (e::E).Nodup) (hp : P ∈ chains e E) : Disjoint P.1 P.2 := by
  obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨_,ha⟩,he,hb,hb'⟩ := (pairSpec hs P).mp hp
  refine Finset.disjoint_left.mpr ?_
  intro f hf hg
  have hfc : f ∈ component e (P.1 ∪ P.2) := by rw [hc]; exact Finset.mem_union_left _ hf
  have hn : e ≠ f := by rintro rfl; exact (List.nodup_cons.mp hs).1 (hb _ hg)
  refine ((Finset.mem_filter.mp hfc).2 (fun g => g ≠ f) hn ?_ ) rfl
  intro a ha' b _ hne hd hbf
  subst b
  rcases Finset.mem_union.mp ha' with h | h
  · exact Bool.false_ne_true (hd.symm.trans (ha _ h _ hf hne))
  · exact Bool.false_ne_true (hd.symm.trans (hb' _ h _ hg hne))

end PHYS437.BridgeReversal
