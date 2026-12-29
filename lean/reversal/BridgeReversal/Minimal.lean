import BridgeReversal.Remove

namespace PHYS437.BridgeReversal

def favorable (g : Edge → ℝ) (E : List Edge) := ∀ f ∈ E, 1 < g f

theorem gainsPos {g : Edge → ℝ} {E : List Edge} (hg : favorable g E) : positive g E :=
  fun _ hf => lt_trans zero_lt_one (hg _ hf)

theorem weightErase {A : Selection} {e : Edge} (he : e ∈ A) (g : Edge → ℝ) :
    weight g A = g e * weight g (A.erase e) :=
  (Finset.mul_prod_erase A g he).symm

theorem smallerChain {P : Pair} {e f : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : favorable g (e::E)) (hp : P ∈ chains e E)
    (hf : f ∈ P.1) (hne : f ≠ e)
    (hb : (vertices ((P.1 ∪ P.2).erase f)).card ≤ (P.1 ∪ P.2).card) :
    ∃ Q ∈ chains e E, gainRatio e g Q < gainRatio e g P := by
  let Q : Pair := (P.1.erase f,P.2)
  have ha := (chainIff hs.1).mp hp
  obtain ⟨he,hsub,hd,hr,hb',hc⟩ := ha
  have hfb : f ∉ P.2 := fun h => Finset.disjoint_left.mp hd hf h
  have heq : Q.1 ∪ Q.2 = (P.1 ∪ P.2).erase f := by ext; simp [Q]; grind
  have hq : Q ∈ chains e E := by
    apply (chainIff hs.1).mpr
    refine ⟨Finset.mem_erase.mpr ⟨hne.symm,he⟩,?_,?_,?_,hb',?_⟩
    · rw [heq]; exact fun i hi => hsub _ (Finset.mem_erase.mp hi).2
    · exact Finset.disjoint_left.mpr fun _ hi =>
        Finset.disjoint_left.mp hd (Finset.mem_erase.mp hi).2
    · exact fun _ hi _ hj => hr _ (Finset.mem_erase.mp hi).2 _ (Finset.mem_erase.mp hj).2
    · rw [heq]
      exact linkedAfterCut hs ((chainIff hs.1).mp hp) (Finset.mem_union_left _ hf)
        (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_union_left _ he⟩) hb
  have hf1 := hg _ (hsub _ (Finset.mem_union_left _ hf))
  have hq1 : 0 < weight g Q.1 := Finset.prod_pos fun _ hi =>
    gainsPos hg _ (hsub _ (Finset.mem_union_left _ (Finset.mem_erase.mp hi).2))
  have hq2 : 0 < weight g P.2 := Finset.prod_pos fun _ hi =>
    gainsPos hg _ (hsub _ (Finset.mem_union_right _ hi))
  refine ⟨Q,hq,?_⟩
  rw [chainGain g hq,chainGain g hp,weightErase hf g]
  exact div_lt_div_of_pos_right (lt_mul_of_one_lt_left hq1 hf1) hq2

theorem chainShape {P : Pair} {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : favorable g (e::E)) (hp : P ∈ chains e E)
    (hloss : gainRatio e g P < 1)
    (hl : ∀ Q ∈ chains e E, gainRatio e g P ≤ gainRatio e g Q) :
    P.1.card < P.2.card ∨
    (P.1.card = P.2.card ∧ ∃ v ∈ endsOf e, v ∉ vertices P.2) := by
  have ha := (chainIff hs.1).mp hp
  have he := ha.1
  have hsub := ha.2.1
  have hd := ha.2.2.1
  have hr := ha.2.2.2.1
  have hb := ha.2.2.2.2.1
  have h1 := vertexCount hr (fun f hf => hs.2 f (hsub f (Finset.mem_union_left _ hf)))
  have h2 := vertexCount hb (fun f hf => hs.2 f (hsub f (Finset.mem_union_right _ hf)))
  have h3 := connectedCount (Finset.mem_union_left _ he) ha.2.2.2.2.2
  have h4 := Finset.card_union_of_disjoint hd
  have h5 : vertices P.1 ⊆ vertices (P.1 ∪ P.2) := by rw [verticesUnion]; exact Finset.subset_union_left
  have h6 := Finset.card_le_card h5
  have h7 : ∀ f ∈ P.1, f ≠ e → ∀ v ∈ endsOf f, v ∈ vertices P.2 := by
    intro f hf hn v hv
    by_contra h
    obtain ⟨Q,hq,hlt⟩ := smallerChain hs hg hp hf hn (erasedVertex ha hf ⟨v,hv,h⟩)
    exact hlt.not_ge (hl Q hq)
  by_cases hl' : P.1.card < P.2.card
  · exact Or.inl hl'
  have h8 : ¬ vertices P.1 ⊆ vertices P.2 := by
    intro h
    have heq : vertices P.1 = vertices P.2 := by
      apply Finset.eq_of_subset_of_card_le h
      omega
    have hsmall : ∃ f ∈ P.1, f ≠ e := by
      by_contra! hh
      have hsingle : P.1 = {e} := Finset.Subset.antisymm
        (fun f hf => Finset.mem_singleton.mpr (hh _ hf)) (Finset.singleton_subset_iff.mpr he)
      have hcard : P.2.card = 1 := by
        have hc1 : P.1.card = 1 := by simp [hsingle]
        rw [← heq] at h2
        omega
      obtain ⟨b,hb'⟩ := Finset.card_eq_one.mp hcard
      have hm : b ∈ P.2 := by simp [hb']
      have hb0 := hs.2 b (hsub b (Finset.mem_union_right _ hm))
      have he0 := hs.2 e (.head _)
      have hn : b ≠ e := by rintro rfl; exact Finset.disjoint_left.mp hd he hm
      have hx : endsOf e = endsOf b := by simpa [vertices,hsingle,hb'] using heq
      have hv1 := Finset.ext_iff.mp hx e.1
      have hv2 := Finset.ext_iff.mp hx e.2
      simp [endsOf] at hv1 hv2
      exact hn (Prod.ext (by omega) (by omega))
    obtain ⟨f,hf,hn⟩ := hsmall
    have hv : vertices ((P.1 ∪ P.2).erase f) ⊆ vertices P.2 := by
      intro v hv
      obtain ⟨a,ha',hv⟩ := Finset.mem_biUnion.mp hv
      have ht : v ∈ vertices (P.1 ∪ P.2) :=
        Finset.mem_biUnion.mpr ⟨a,(Finset.mem_erase.mp ha').2,hv⟩
      rw [verticesUnion,heq,Finset.union_self] at ht
      exact ht
    have hle := Finset.card_le_card hv
    obtain ⟨Q,hq,hlt⟩ := smallerChain hs hg hp hf hn (by omega)
    exact hlt.not_ge (hl Q hq)
  obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp h8
  obtain ⟨f,hf,hv⟩ := Finset.mem_biUnion.mp hv
  have hfe : f = e := by by_contra h; exact hn (h7 f hf h v hv)
  subst f
  have hh : ({e} : Selection) ≠ P.1 ∪ P.2 := by
    intro eq
    have ht : P.2 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have hi' : i ∈ ({e} : Selection) := by rw [eq]; exact Finset.mem_union_right _ hi
      have hi'' := Finset.mem_singleton.mp hi'
      subst i
      exact Finset.disjoint_left.mp hd he hi
    rw [ht,Finset.union_empty] at eq
    rw [chainGain g hp,← eq,ht] at hloss
    simp [weight] at hloss
    exact (hg e (.head _)).not_ge hloss.le
  obtain ⟨a,ha',b,hb',hnb,hlink⟩ := ha.2.2.2.2.2 {e}
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ he)) (by simp) hh
  have heq := Finset.mem_singleton.mp ha'
  subst a
  have hbe : b ≠ e := fun hx => hnb (Finset.mem_singleton.mpr hx)
  have hb2 : b ∈ P.2 := by
    rcases Finset.mem_union.mp hb' with hb1 | hb2
    · exact False.elim (Bool.false_ne_true ((vertexLink.mpr hlink).symm.trans
        (hr e he b hb1 hbe.symm)))
    · exact hb2
  obtain ⟨z,hz⟩ := hlink
  let R := P.1.erase e
  have hR : separated R := fun _ hx _ hy => hr _ (Finset.mem_erase.mp hx).2 _
    (Finset.mem_erase.mp hy).2
  have hr1 := vertexCount hR (fun i hi => hs.2 _ (hsub _
    (Finset.mem_union_left _ (Finset.mem_erase.mp hi).2)))
  have hr2 : R.card = P.1.card-1 := Finset.card_erase_of_mem he
  have hRsub : vertices R ⊂ vertices P.2 := by
    constructor
    · intro j hj
      obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hi,hi'⟩ := Finset.mem_erase.mp hi
      exact h7 i hi' hi j hj
    · intro h
      have hz' : z ∈ vertices P.2 := Finset.mem_biUnion.mpr ⟨b,hb2,(Finset.mem_inter.mp hz).2⟩
      obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp (h hz')
      obtain ⟨hi,hi'⟩ := Finset.mem_erase.mp hi
      have hconf : apart e i = false := vertexLink.mpr
        ⟨z,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,hzi⟩⟩
      exact Bool.false_ne_true (hconf.symm.trans (hr _ he _ hi' hi.symm))
  have hh' := Finset.card_lt_card hRsub
  exact Or.inr ⟨by omega,v,hv,hn⟩

end PHYS437.BridgeReversal
