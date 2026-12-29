import BridgeReversal.Concentrate

namespace PHYS437.BridgeReversal

theorem attainable {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : (e::E).Nodup) (hg : positive g (e::E)) (r : ℝ) :
    let V := values e E g
    let hV : V.Nonempty := ⟨g e,singletonValue hs g⟩
    let L := V.min' hV
    let U := V.max' hV
    (∃ w, positive w (e::E) ∧ response w g e E = r) ↔
    (L < r ∧ r < U) ∨ (L = U ∧ r = g e) := by
  intro V hV L U
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases alternatingBounds hs hw hg with h | ⟨h1,h2,h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1.trans h2.symm,h3⟩
  · rintro (⟨hl,hu⟩ | ⟨he,rfl⟩)
    · have hlo : L ∈ values e E g := Finset.min'_mem V hV
      have hhi : U ∈ values e E g := Finset.max'_mem V hV
      obtain ⟨A,ha,ha'⟩ := Finset.mem_image.mp hlo
      obtain ⟨B,hb,hb'⟩ := Finset.mem_image.mp hhi
      obtain ⟨u,hu',hl'⟩ := focusSeparation (a:=1) (b:=r) hs ha hg (by rw [one_mul,ha']; exact hl)
      obtain ⟨v,hv',hh'⟩ := focusSeparation (a:=-1) (b:=-r) hs hb hg
        (by rw [neg_one_mul,hb']; exact neg_lt_neg hu)
      exact between hs hg hu' hv' (by linarith) (by linarith)
    · refine ⟨g,hg,?_⟩
      rcases alternatingBounds hs hg hg with h | ⟨_,_,h⟩
      · exact False.elim ((h.1.trans h.2).ne he)
      · exact h

theorem fixedMarginalRange {e : Edge} {E : List Edge} {g : Edge → ℝ} {p : ℝ}
    (hs : (e::E).Nodup) (hg : positive g (e::E)) (hp : 0 < p) (hp' : p < 1) (r : ℝ) :
    let V := values e E g
    let hV : V.Nonempty := ⟨g e,singletonValue hs g⟩
    let L := V.min' hV
    let U := V.max' hV
    (∃ w, positive w (e::E) ∧ occupancy w e E = p ∧ response w g e E = r) ↔
    (L < r ∧ r < U) ∨ (L = U ∧ r = g e) := by
  intro V hV L U
  refine Iff.trans ?_ (attainable hs hg r)
  constructor
  · rintro ⟨w,hw,_,hr⟩
    exact ⟨w,hw,hr⟩
  · rintro ⟨w,hw,hr⟩
    obtain ⟨u,hu,hp0,hu'⟩ := retune hs hw hg hp hp'
    exact ⟨u,hu,hp0,hu'.trans hr⟩

end PHYS437.BridgeReversal
