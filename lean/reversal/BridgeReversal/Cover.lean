import BridgeReversal.Range

namespace PHYS437.BridgeReversal

open Classical

def links (P : Pair) := (P.1 ×ˢ P.2).filter (fun i => apart i.1 i.2 = false)
def covers (P : Pair) (M : Selection) :=
  M ⊆ P.1 ∪ P.2 ∧ ∀ i ∈ links P, i.1 ∈ M ∨ i.2 ∈ M

theorem fullColors {P : Pair} : covers P P.1 ∧ covers P P.2 := by
  exact ⟨⟨Finset.subset_union_left,fun _ hi =>
      Or.inl (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1⟩,
    ⟨Finset.subset_union_right,fun _ hi =>
      Or.inr (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2⟩⟩

theorem uniqueCover {P : Pair} {e : Edge} {E : List Edge} {M : Selection}
    (hs : (e::E).Nodup) (hp : P ∈ chains e E) (hm : separated M) (hc : covers P M) :
    (e ∈ M → M = P.1) ∧ (e ∉ M → M = P.2) := by
  have hd := chainDisjoint hs hp
  obtain ⟨hpool,hcon⟩ := Finset.mem_filter.mp hp
  obtain ⟨⟨_,hr⟩,he,_,hb⟩ := (pairSpec hs P).mp hpool
  have hstep : ∀ a ∈ P.1, ∀ b ∈ P.2, apart a b = false → (a ∈ M ↔ b ∉ M) := by
    intro a ha b hb' hab
    have hn : a ≠ b := by rintro rfl; exact Finset.disjoint_left.mp hd ha hb'
    have hor := hc.2 (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb'⟩,hab⟩)
    exact ⟨fun hma hmb => Bool.false_ne_true (hab.symm.trans (hm a hma b hmb hn)),
      fun h => hor.resolve_right h⟩
  let good (f : Edge) := (f ∈ P.1 → (f ∈ M ↔ e ∈ M)) ∧
    (f ∈ P.2 → (f ∈ M ↔ e ∉ M))
  have hall : ∀ f ∈ P.1 ∪ P.2, good f := by
    intro f hf
    have hfc : f ∈ component e (P.1 ∪ P.2) := by rw [hcon]; exact hf
    refine (Finset.mem_filter.mp hfc).2 good
      ⟨fun _ => Iff.rfl,fun heb => False.elim (Finset.disjoint_left.mp hd he heb)⟩ ?_
    intro a ha b hb' ga hab
    by_cases h : a = b
    · rwa [← h]
    unfold good at ga ⊢
    have hn : ¬(a ∈ P.1 ∧ b ∈ P.1) := fun h' =>
      Bool.false_ne_true (hab.symm.trans (hr _ h'.1 _ h'.2 h))
    have hn' : ¬(a ∈ P.2 ∧ b ∈ P.2) := fun h' =>
      Bool.false_ne_true (hab.symm.trans (hb _ h'.1 _ h'.2 h))
    have h1 := fun (h : a ∈ P.1) (k : b ∈ P.2) => hstep a h b k hab
    have h2 := fun (h : b ∈ P.1) (k : a ∈ P.2) => hstep b h a k (by rwa [apartSymm])
    simp only [Finset.mem_union] at ha hb'
    grind
  constructor
  · intro h
    ext f
    have hm' : f ∈ M → f ∈ P.1 ∨ f ∈ P.2 := fun hf => Finset.mem_union.mp (hc.1 hf)
    have h1 : f ∈ P.1 → (f ∈ M ↔ e ∈ M) := fun hf => (hall f (Finset.mem_union_left _ hf)).1 hf
    have h2 : f ∈ P.2 → (f ∈ M ↔ e ∉ M) := fun hf => (hall f (Finset.mem_union_right _ hf)).2 hf
    tauto
  · intro h
    ext f
    have hm' : f ∈ M → f ∈ P.1 ∨ f ∈ P.2 := fun hf => Finset.mem_union.mp (hc.1 hf)
    have h1 : f ∈ P.1 → (f ∈ M ↔ e ∈ M) := fun hf => (hall f (Finset.mem_union_left _ hf)).1 hf
    have h2 : f ∈ P.2 → (f ∈ M ↔ e ∉ M) := fun hf => (hall f (Finset.mem_union_right _ hf)).2 hf
    tauto

end PHYS437.BridgeReversal
