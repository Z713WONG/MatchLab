import BridgeReversal.Singleton

namespace PHYS437.BridgeReversal

theorem responseConstant {e : Edge} {E : List Edge} {g : Edge → ℝ} {p : ℝ}
    (hs : simple (e::E)) (hg : positive g (e::E)) (hp : 0 < p) (hp' : p < 1) :
    ((∃ r, ∀ w, positive w (e::E) → response w g e E = r) ↔ allUnit e E g) ∧
    ((∃ r, ∀ w, positive w (e::E) → occupancy w e E = p → response w g e E = r)
      ↔ allUnit e E g) := by
  let V := values e E g
  have hV : V.Nonempty := ⟨g e,singletonValue hs.1 g⟩
  let L := V.min' hV
  let U := V.max' hV
  have hle : L ≤ U := Finset.min'_le _ _ (Finset.max'_mem V hV)
  have fixed : (∃ r, ∀ w, positive w (e::E) → occupancy w e E = p → response w g e E = r) →
      allUnit e E g := by
    rintro ⟨r,hr⟩
    apply (singletonCriterion hs hg).mp
    rcases hle.eq_or_lt with he | hlt
    · exact he
    obtain ⟨a,hla,hau⟩ := exists_between hlt
    obtain ⟨b,hab,hbu⟩ := exists_between hau
    obtain ⟨w,hw,hp0,ha⟩ := (fixedMarginalRange hs.1 hg hp hp' a).mpr (.inl ⟨hla,hau⟩)
    obtain ⟨u,hu,hp1,hb⟩ := (fixedMarginalRange hs.1 hg hp hp' b).mpr (.inl ⟨hla.trans hab,hbu⟩)
    exact False.elim (hab.ne (ha.symm.trans ((hr w hw hp0).trans ((hr u hu hp1).symm.trans hb))))
  have full : allUnit e E g → ∀ w, positive w (e::E) → response w g e E = g e := by
    intro h w hw
    have he := (singletonCriterion hs hg).mpr h
    rcases alternatingBounds hs.1 hw hg with h' | ⟨_,_,hr⟩
    · exact False.elim ((h'.1.trans h'.2).ne he)
    · exact hr
  exact ⟨⟨fun ⟨r,hr⟩ => fixed ⟨r,fun w hw _ => hr w hw⟩,
      fun h => ⟨g e,full h⟩⟩,⟨fixed,fun h => ⟨g e,fun w hw _ => full h w hw⟩⟩⟩

end PHYS437.BridgeReversal
