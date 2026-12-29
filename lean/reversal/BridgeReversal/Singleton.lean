import BridgeReversal.Trail

namespace PHYS437.BridgeReversal

theorem constantChains {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : positive g (e::E))
    (h : ∀ P ∈ chains e E, gainRatio e g P = g e) :
    allUnit e E g := by
  have aux : ∀ P, built e E P → ∀ f ∈ P.1 ∪ P.2, f ≠ e → g f = 1 := by
    intro P hp
    induction hp with
    | single =>
      intro f hf hne
      simp [hne] at hf
    | @add P Q i hp hq hn hstep ih =>
      intro f hf hne
      have heq : Q.1 ∪ Q.2 = insert i (P.1 ∪ P.2) := by
        rcases hstep with rfl | rfl <;> ext <;> simp
      rw [heq] at hf
      rcases Finset.mem_insert.mp hf with hi | h'
      · subst f
        have hr := builtChain hs.1 hp
        have hP := h _ hr
        have hQ := h _ hq
        have hpair (R : Pair) (hR : R ∈ chains e E) :
            0 < weight g R.1 ∧ 0 < weight g R.2 := by
          have hs' := ((chainIff hs.1).mp hR).2.1
          exact ⟨Finset.prod_pos fun _ ha => hg _ (hs' _ (Finset.mem_union_left _ ha)),
            Finset.prod_pos fun _ hb => hg _ (hs' _ (Finset.mem_union_right _ hb))⟩
        have hx := (hpair _ hr).1
        rw [chainGain g hr,div_eq_iff (hpair _ hr).2.ne'] at hP
        rw [chainGain g hq,div_eq_iff (hpair _ hq).2.ne'] at hQ
        have hnr : i ∉ P.1 := fun h => hn (Finset.mem_union_left _ h)
        have hnb : i ∉ P.2 := fun h => hn (Finset.mem_union_right _ h)
        apply (mul_left_inj' hx.ne').mp
        rcases hstep with rfl | rfl
        · change weight g (insert i P.1) = g e * weight g P.2 at hQ
          rw [weightErase (Finset.mem_insert_self _ _),Finset.erase_insert hnr,← hP] at hQ
          simpa using hQ
        · change weight g P.1 = g e * weight g (insert i P.2) at hQ
          rw [weightErase (Finset.mem_insert_self _ _),Finset.erase_insert hnb] at hQ
          rw [hP] at hQ ⊢
          linarith only [hQ]
      · exact ih f h' hne
  intro f hf hn
  obtain ⟨P,hp,hf'⟩ := componentAccessible hs.1 hf
  exact aux P hp f hf' hn

open Classical in
theorem unitChains {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (h : allUnit e E g)
    (P : Pair) (hp : P ∈ chains e E) : gainRatio e g P = g e := by
  obtain ⟨he,hsub,hd,_,_,hc⟩ := (chainIff hs.1).mp hp
  have hc' := (linkedIff (Finset.mem_union_left _ he)).mp hc
  have hu : ∀ f ∈ P.1 ∪ P.2, f ≠ e → g f = 1 := by
    intro f hf hn
    have hf' : f ∈ component e (P.1 ∪ P.2) := by rw [hc']; exact hf
    apply h f _ hn
    exact (Finset.mem_filter.mp hf').2 (· ∈ component e (e::E).toFinset)
      (componentSelf (by simp)) (fun _ _ _ hb ha hab =>
        componentStep ha (List.mem_toFinset.mpr (hsub _ hb)) hab)
  have ha : weight g (P.1.erase e) = 1 :=
    Finset.prod_eq_one fun f hf => hu f
      (Finset.mem_union_left _ (Finset.mem_erase.mp hf).2) (Finset.mem_erase.mp hf).1
  have hb : weight g P.2 = 1 :=
    Finset.prod_eq_one fun f hf => hu f (Finset.mem_union_right _ hf)
      (by rintro rfl; exact Finset.disjoint_left.mp hd he hf)
  rw [chainGain g hp,weightErase he,ha,hb,mul_one,div_one]

theorem singletonCriterion {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : positive g (e::E)) :
    let V := values e E g
    let hV : V.Nonempty := ⟨g e,singletonValue hs.1 g⟩
    V.min' hV = V.max' hV ↔ allUnit e E g := by
  intro V hV
  constructor
  · intro h
    apply constantChains hs hg
    intro P hp
    have hf : gainRatio e g P ∈ V := Finset.mem_image_of_mem _ hp
    have he : g e ∈ V := singletonValue hs.1 g
    exact le_antisymm ((Finset.le_max' _ _ hf).trans (h.symm.le.trans (Finset.min'_le _ _ he)))
      ((Finset.le_max' _ _ he).trans (h.symm.le.trans (Finset.min'_le _ _ hf)))
  · intro h
    obtain ⟨P,hp,heq⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
    obtain ⟨Q,hq,heq'⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
    rw [← heq,← heq',unitChains hs h _ hp,unitChains hs h _ hq]

end PHYS437.BridgeReversal
