import BridgeReversal.Alternating

namespace PHYS437.BridgeReversal

theorem chainCut {e : Edge} {U S : Selection} (he : e ∈ U) (hc : linked e U)
    (hs : S ⊆ U) (hS : S.Nonempty) (hne : S ≠ U) :
    ∃ f ∈ S, ∃ g ∈ U, g ∉ S ∧ (endsOf f ∩ endsOf g).Nonempty := by
  by_cases h : e ∈ S
  · exact hc S hs h hne
  have hh : U \ S ≠ U := by
    obtain ⟨x,hx⟩ := hS
    intro heq
    have hm : x ∈ U \ S := heq.symm ▸ hs hx
    exact (Finset.mem_sdiff.mp hm).2 hx
  obtain ⟨f,hf,g,hg,hn,hc'⟩ :=
    hc (U \ S) Finset.sdiff_subset (Finset.mem_sdiff.mpr ⟨he,h⟩) hh
  obtain ⟨hf,hf'⟩ := Finset.mem_sdiff.mp hf
  exact ⟨g,by simpa [hg] using hn,f,hf,hf',by rwa [Finset.inter_comm]⟩

theorem extraVertex {A S : Selection} {f g : Edge}
    (ha : separated A) (hl : ∀ f ∈ A, f.1 < f.2) (hf : f ∈ S)
    (hg : g ∈ A) (hn : g ∉ S) (hfg : (endsOf f ∩ endsOf g).Nonempty) :
    2*(S ∩ A).card < (vertices S).card := by
  let B := S ∩ A
  have hb : separated B := fun _ h _ k => ha _ (Finset.mem_inter.mp h).2 _ (Finset.mem_inter.mp k).2
  rw [← vertexCount hb (fun _ h => hl _ (Finset.mem_inter.mp h).2)]
  apply Finset.card_lt_card
  constructor
  · intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨i,(Finset.mem_inter.mp hi).1,hv⟩
  · intro h
    obtain ⟨v,hv⟩ := hfg
    have hvS : v ∈ vertices S := Finset.mem_biUnion.mpr ⟨f,hf,(Finset.mem_inter.mp hv).1⟩
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp (h hvS)
    have hne : i ≠ g := by rintro rfl; exact hn (Finset.mem_inter.mp hi).1
    have hc : apart i g = false := vertexLink.mpr
      ⟨v,Finset.mem_inter.mpr ⟨hi',(Finset.mem_inter.mp hv).2⟩⟩
    exact Bool.false_ne_true (hc.symm.trans (ha _ (Finset.mem_inter.mp hi).2 _ hg hne))

theorem baseVertex {A S : Selection} (ha : separated A) (hl : ∀ f ∈ A, f.1 < f.2) :
    2*(S ∩ A).card ≤ (vertices S).card := by
  have hb : separated (S ∩ A) := fun _ h _ k => ha _ (Finset.mem_inter.mp h).2 _ (Finset.mem_inter.mp k).2
  rw [← vertexCount hb (fun _ h => hl _ (Finset.mem_inter.mp h).2)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨i,(Finset.mem_inter.mp hi).1,hv⟩

theorem properCount {e : Edge} {E : List Edge} {P : Pair} {S : Selection}
    (hs : simple (e::E)) (hp : alternating e E P) (hS : S ⊆ P.1 ∪ P.2)
    (hn : S.Nonempty) (hne : S ≠ P.1 ∪ P.2) : S.card < (vertices S).card := by
  obtain ⟨he,hsub,hd,ha,hb,hc⟩ := hp
  have hl := fun f hf => hs.2 f (hsub f (Finset.mem_union_left _ hf))
  have hr := fun f hf => hs.2 f (hsub f (Finset.mem_union_right _ hf))
  obtain ⟨f,hf,g,hg,hng,hfg⟩ := chainCut (Finset.mem_union_left _ he) hc hS hn hne
  have heq : (S ∩ P.1) ∪ (S ∩ P.2) = S := by
    ext i
    simp
    have hx : i ∈ S → i ∈ P.1 ∨ i ∈ P.2 := fun hi => Finset.mem_union.mp (hS hi)
    tauto
  have hd' : Disjoint (S ∩ P.1) (S ∩ P.2) :=
    Finset.disjoint_left.mpr (fun _ h k =>
      Finset.disjoint_left.mp hd (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp k).2)
  have eq := Finset.card_union_of_disjoint hd'
  rw [heq] at eq
  rcases Finset.mem_union.mp hg with hg | hg
  · have h1 := extraVertex ha hl hf hg hng hfg
    have h2 := baseVertex (S:=S) hb hr
    omega
  · have h1 := extraVertex hb hr hf hg hng hfg
    have h2 := baseVertex (S:=S) ha hl
    omega

theorem linkedAfterCut {e r f : Edge} {E : List Edge} {P : Pair}
    (hs : simple (e::E)) (hp : alternating e E P)
    (hf : f ∈ P.1 ∪ P.2) (_hr : r ∈ (P.1 ∪ P.2).erase f)
    (hb : (vertices ((P.1 ∪ P.2).erase f)).card ≤ (P.1 ∪ P.2).card) :
    linked r ((P.1 ∪ P.2).erase f) := by
  let U := P.1 ∪ P.2
  let A := U.erase f
  have hproper : ∀ S : Selection, S ⊆ A → S.Nonempty → S.card < (vertices S).card := by
    intro S hS hn
    exact properCount hs hp (hS.trans (Finset.erase_subset _ _)) hn (by
      intro heq
      have hf' : f ∈ S := heq.symm ▸ hf
      exact Finset.notMem_erase f U (hS hf'))
  intro S hS hsr hne
  by_contra hn
  let T := A \ S
  have ht : T.Nonempty := Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm hS h))
  have h1 := hproper S hS ⟨r,hsr⟩
  have h2 := hproper T Finset.sdiff_subset ht
  have hd : Disjoint (vertices S) (vertices T) := by
    apply Finset.disjoint_left.mpr
    intro v hvs hvt
    obtain ⟨a,ha,hav⟩ := Finset.mem_biUnion.mp hvs
    obtain ⟨b,hb',hbv⟩ := Finset.mem_biUnion.mp hvt
    obtain ⟨hba,hbs⟩ := Finset.mem_sdiff.mp hb'
    exact hn ⟨a,ha,b,hba,hbs,v,Finset.mem_inter.mpr ⟨hav,hbv⟩⟩
  have hsT : S ∪ T = A := Finset.union_sdiff_of_subset hS
  have heq := Finset.card_union_of_disjoint hd
  rw [← verticesUnion,hsT] at heq
  have heq' : T.card = A.card - S.card := Finset.card_sdiff_of_subset hS
  have heq'' : A.card = U.card - 1 := Finset.card_erase_of_mem hf
  change (vertices A).card ≤ U.card at hb
  omega

theorem erasedVertex {e f : Edge} {E : List Edge} {P : Pair}
    (hp : alternating e E P)
    (hf : f ∈ P.1) (hv : ∃ v ∈ endsOf f, v ∉ vertices P.2) :
    (vertices ((P.1 ∪ P.2).erase f)).card ≤ (P.1 ∪ P.2).card := by
  obtain ⟨v,hv,hn⟩ := hv
  have hvc : v ∈ vertices (P.1 ∪ P.2) :=
    Finset.mem_biUnion.mpr ⟨f,Finset.mem_union_left _ hf,hv⟩
  have h' : vertices ((P.1 ∪ P.2).erase f) ⊂ vertices (P.1 ∪ P.2) := by
    constructor
    · intro u hu
      obtain ⟨g,hg,hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨g,(Finset.mem_erase.mp hg).2,hu⟩
    · intro h
      obtain ⟨g,hg,hv'⟩ := Finset.mem_biUnion.mp (h hvc)
      obtain ⟨hne,hg⟩ := Finset.mem_erase.mp hg
      rcases Finset.mem_union.mp hg with hg | hg
      · have hc : apart g f = false := vertexLink.mpr ⟨v,Finset.mem_inter.mpr ⟨hv',hv⟩⟩
        exact Bool.false_ne_true (hc.symm.trans (hp.2.2.2.1 _ hg _ hf hne))
      · exact hn (Finset.mem_biUnion.mpr ⟨g,hg,hv'⟩)
  have h1 := Finset.card_lt_card h'
  have h2 := connectedCount (Finset.mem_union_left P.2 hp.1) hp.2.2.2.2.2
  omega

end PHYS437.BridgeReversal
