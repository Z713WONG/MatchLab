import BridgeReversal.Vertices
import BridgeReversal.Interval

namespace PHYS437.BridgeReversal

def tips (P : Pair) := (vertices P.1 \ vertices P.2) ∪ (vertices P.2 \ vertices P.1)

/-- Connected two-coloured edge set. Each vertex touches at most one edge of each colour. -/
def alternating (e : Edge) (E : List Edge) (P : Pair) : Prop :=
  e ∈ P.1 ∧ (∀ f ∈ P.1 ∪ P.2, f ∈ e::E) ∧ Disjoint P.1 P.2 ∧
    separated P.1 ∧ separated P.2 ∧ linked e (P.1 ∪ P.2)

/-- Degree definition of a nonempty simple path: exactly two vertices of degree one,
    with all other occupied vertices of degree two. -/
def alternatingPath (e : Edge) (E : List Edge) (P : Pair) :=
  alternating e E P ∧ (tips P).card = 2

/-- All occupied vertices have degree two, with equally many red and blue edges. -/
def alternatingCycle (e : Edge) (E : List Edge) (P : Pair) :=
  alternating e E P ∧ tips P = ∅ ∧ P.1.card = P.2.card

theorem chainIff {e : Edge} {E : List Edge} {P : Pair} (hs : (e::E).Nodup) :
    P ∈ chains e E ↔ alternating e E P := by
  constructor
  · intro hp
    have hd := chainDisjoint hs hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨ha,ha'⟩,he,hb,hb'⟩ := (pairSpec hs _).mp hp
    refine ⟨he,?_,hd,ha',hb',(linkedIff (Finset.mem_union_left _ he)).mpr hc⟩
    intro f hf
    exact (Finset.mem_union.mp hf).elim (ha f) (fun h => .tail _ (hb f h))
  · rintro ⟨he,hsub,hd,ha,hb,hc⟩
    refine Finset.mem_filter.mpr ⟨(pairSpec hs _).mpr ?_,
      (linkedIff (Finset.mem_union_left _ he)).mp hc⟩
    refine ⟨⟨fun f hf => hsub _ (Finset.mem_union_left _ hf),ha⟩,he,?_,hb⟩
    intro f hf
    rcases List.mem_cons.mp (hsub _ (Finset.mem_union_right _ hf)) with rfl | h
    · exact False.elim (Finset.disjoint_left.mp hd he hf)
    · exact h

theorem tipFormula {e : Edge} {E : List Edge} {P : Pair}
    (hs : simple (e::E)) (hp : alternating e E P) :
    (tips P).card + 2*(P.1.card+P.2.card) = 2*(vertices (P.1 ∪ P.2)).card ∧
    (tips P).card ≤ 2 ∧ (tips P = ∅ → P.1.card = P.2.card) := by
  obtain ⟨he,hsub,hd,ha,hb,hc⟩ := hp
  have h1 := vertexCount ha (fun f hf => hs.2 f (hsub f (Finset.mem_union_left _ hf)))
  have h2 := vertexCount hb (fun f hf => hs.2 f (hsub f (Finset.mem_union_right _ hf)))
  have h3 := connectedCount (Finset.mem_union_left _ he) hc
  rw [Finset.card_union_of_disjoint hd,verticesUnion] at h3
  let A := vertices P.1
  let B := vertices P.2
  have ht : tips P = (A ∪ B) \ (A ∩ B) := by
    ext v
    simp [tips,A,B]
    tauto
  have hi : A ∩ B ⊆ A ∪ B :=
    fun _ hv => Finset.mem_union_left _ (Finset.mem_inter.mp hv).1
  have h4 := Finset.card_le_card hi
  have h5 := Finset.card_union_add_card_inter A B
  have h6 : (tips P).card = (A ∪ B).card - (A ∩ B).card := by rw [ht,Finset.card_sdiff_of_subset hi]
  have h7 : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
  have h8 : B.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_right
  rw [verticesUnion]
  change A.card = _ at h1
  change B.card = _ at h2
  change (A ∪ B).card ≤ _ at h3
  change (tips P).card + _ = 2 * (A ∪ B).card ∧ _
  rw [← Finset.card_eq_zero]
  omega

theorem pathOrCycle {e : Edge} {E : List Edge} {P : Pair} (hs : simple (e::E)) :
    P ∈ chains e E ↔ alternatingPath e E P ∨ alternatingCycle e E P := by
  rw [chainIff hs.1]
  constructor
  · intro hp
    obtain ⟨h1,h2,h3⟩ := tipFormula hs hp
    by_cases h : tips P = ∅
    · exact Or.inr ⟨hp,h,h3 h⟩
    · have h4 : (tips P).card ≠ 0 := mt Finset.card_eq_zero.mp h
      exact Or.inl ⟨hp,by omega⟩
  · exact fun h => h.elim And.left And.left

end PHYS437.BridgeReversal
