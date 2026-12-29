import BridgeReversal.Candidate

namespace PHYS437.BridgeReversal

noncomputable def values (e : Edge) (E : List Edge) (g : Edge → ℝ) :=
  (chains e E).image (gainRatio e g)

theorem singletonPair {e : Edge} {E : List Edge} (hs : (e::E).Nodup) :
    (({e},∅) : Pair) ∈ chains e E := by
  apply Finset.mem_filter.mpr
  constructor
  · rw [pairSpec hs]
    simp [separated]
  · simp only [Finset.union_empty]
    exact Finset.Subset.antisymm (componentSub _ _)
      (Finset.singleton_subset_iff.mpr (componentSelf (by simp)))

theorem singletonValue {e : Edge} {E : List Edge} (hs : (e::E).Nodup) (g : Edge → ℝ) :
    g e ∈ values e E g := by
  have hp := singletonPair hs
  exact Finset.mem_image.mpr ⟨_,hp,by rw [chainGain g hp]; simp [weight]⟩

theorem valuesImage {e : Edge} {E : List Edge} (hs : (e::E).Nodup) (g : Edge → ℝ) :
    values e E g = (pairPool e E).image (gainRatio e g) := by
  refine Finset.Subset.antisymm (Finset.image_mono (gainRatio e g) (show chains e E ⊆ pairPool e E from Finset.filter_subset _ _)) ?_
  intro x hx
  obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hx
  have hc := throughChain hs hp
  exact Finset.mem_image.mpr ⟨_,hc,by rw [chainGain g hc]; rfl⟩

theorem strictMean {α : Type} (A : Finset α) (c d : α → ℝ) {l u : ℝ}
    (hc : ∀ x ∈ A, 0 < c x) (h : ∀ x ∈ A, l ≤ d x ∧ d x ≤ u)
    (hl : ∃ x ∈ A, d x = l) (hu : ∃ x ∈ A, d x = u) (hlt : l < u) :
    l < (∑ x ∈ A, c x * d x)/(∑ x ∈ A, c x) ∧
    (∑ x ∈ A, c x * d x)/(∑ x ∈ A, c x) < u := by
  obtain ⟨a,ha,hla⟩ := hl
  obtain ⟨b,hb,hub⟩ := hu
  have hp := Finset.sum_pos hc ⟨a,ha⟩
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp,mul_comm l,mul_comm u,Finset.sum_mul,Finset.sum_mul]
  constructor
  · exact Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx).1 (hc x hx).le)
      ⟨b,hb,mul_lt_mul_of_pos_left (by rwa [hub]) (hc _ hb)⟩
  · exact Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx).2 (hc x hx).le)
      ⟨a,ha,mul_lt_mul_of_pos_left (by rwa [hla]) (hc _ ha)⟩

theorem alternatingBounds {e : Edge} {E : List Edge} {w g : Edge → ℝ}
    (hs : (e::E).Nodup) (hw : positive w (e::E)) (hg : positive g (e::E)) :
    let V := values e E g
    let hV : V.Nonempty := ⟨g e,singletonValue hs g⟩
    let L := V.min' hV
    let U := V.max' hV
    let r := odds (occupancy (treatment w g) e E) / odds (occupancy w e E)
    (L < r ∧ r < U) ∨ (L = g e ∧ U = g e ∧ r = g e) := by
  intro V hV L U r
  have lo : L ∈ values e E g := Finset.min'_mem V hV
  have hi : U ∈ values e E g := Finset.max'_mem V hV
  have hb : ∀ x ∈ values e E g, L ≤ x ∧ x ≤ U :=
    fun x hx => ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
  have hl := (hb L lo).2
  have hge := hb _ (singletonValue hs g)
  rw [valuesImage hs] at lo hi hb
  have hc : ∀ P ∈ pairPool e E, 0 < coefficient w g P :=
    fun P hp => (coefficientPos hs hw hg hp).1
  have hd : ∀ P ∈ pairPool e E, L ≤ gainRatio e g P ∧ gainRatio e g P ≤ U :=
    fun P hp => hb _ (Finset.mem_image_of_mem _ hp)
  unfold r
  rw [averageIdentity hs hw hg]
  rcases hl.eq_or_lt with he | ht
  · have hgl : L = g e := by linarith
    have hgu : U = g e := by linarith
    refine Or.inr ⟨hgl,hgu,?_⟩
    obtain ⟨P,hp,_⟩ := Finset.mem_image.mp lo
    rw [div_eq_iff (Finset.sum_pos hc ⟨P,hp⟩).ne', mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun P hp => congrArg (coefficient w g P * ·)
      (by have h := hd P hp; linarith))
  · exact Or.inl (strictMean _ _ _ hc hd (Finset.mem_image.mp lo) (Finset.mem_image.mp hi) ht)

end PHYS437.BridgeReversal
