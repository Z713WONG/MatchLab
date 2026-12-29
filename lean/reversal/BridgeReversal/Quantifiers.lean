import BridgeReversal.Feasibility

namespace PHYS437.BridgeReversal

def signTable {α : Type} (S : α → Prop) (p q : α → ℝ) (L U : ℝ) : Prop :=
  ((∃ w, S w ∧ q w < p w) ↔ L < 1) ∧
  ((∃ w, S w ∧ p w < q w) ↔ 1 < U) ∧
  ((∃ w, S w ∧ q w = p w) ↔ (L < 1 ∧ 1 < U) ∨ (L = U ∧ L = 1)) ∧
  ((∀ w, S w → q w < p w) ↔ (L < U ∧ U ≤ 1) ∨ (L = U ∧ L < 1)) ∧
  ((∀ w, S w → p w < q w) ↔ (L < U ∧ 1 ≤ L) ∨ (L = U ∧ 1 < L)) ∧
  ((∀ w, S w → q w = p w) ↔ L = U ∧ L = 1)

theorem signQuantifiers {α : Type} {S : α → Prop} {p q R : α → ℝ} {L U c : ℝ}
    (hc : L ≤ c) (hc' : c ≤ U)
    (hr : ∀ r, (∃ w, S w ∧ R w = r) ↔ (L < r ∧ r < U) ∨ (L = U ∧ r = c))
    (hs : ∀ w, S w → ((q w < p w ↔ R w < 1) ∧ (p w < q w ↔ 1 < R w))) :
    signTable S p q L U := by
  have bound : ∀ w, S w → L ≤ R w ∧ R w ≤ U := by
    intro w hw
    rcases (hr _).mp ⟨w,hw,rfl⟩ with h|h <;> constructor <;> linarith
  have hl : (∃ w, S w ∧ q w < p w) ↔ L < 1 := by
    constructor
    · rintro ⟨w,hw,h⟩
      exact (bound _ hw).1.trans_lt ((hs _ hw).1.mp h)
    · intro h
      rcases (hc.trans hc').eq_or_lt with he | he
      · obtain ⟨w,hw,hw'⟩ := (hr c).mpr (Or.inr ⟨he,rfl⟩)
        exact ⟨w,hw,(hs _ hw).1.mpr (by linarith)⟩
      · obtain ⟨r,hl,hu⟩ := exists_between (lt_min he h)
        obtain ⟨w,hw,hr'⟩ := (hr r).mpr (Or.inl ⟨hl,(lt_min_iff.mp hu).1⟩)
        exact ⟨w,hw,(hs _ hw).1.mpr (hr'.trans_lt (lt_min_iff.mp hu).2)⟩
  have hu : (∃ w, S w ∧ p w < q w) ↔ 1 < U := by
    constructor
    · rintro ⟨w,hw,h⟩
      exact ((hs _ hw).2.mp h).trans_le (bound _ hw).2
    · intro h
      rcases (hc.trans hc').eq_or_lt with he | he
      · obtain ⟨w,hw,hw'⟩ := (hr c).mpr (Or.inr ⟨he,rfl⟩)
        exact ⟨w,hw,(hs _ hw).2.mpr (by linarith)⟩
      · obtain ⟨r,hl,hu⟩ := exists_between (max_lt he h)
        obtain ⟨w,hw,hr'⟩ := (hr r).mpr (Or.inl ⟨(max_lt_iff.mp hl).1,hu⟩)
        exact ⟨w,hw,(hs _ hw).2.mpr (hr'.symm ▸ (max_lt_iff.mp hl).2)⟩
  have ht : (∃ w, S w ∧ q w = p w) ↔ (L < 1 ∧ 1 < U) ∨ (L = U ∧ L = 1) := by
    have he : ∀ w, S w → (q w = p w ↔ R w = 1) := by
      intro w hw
      obtain ⟨a,b⟩ := hs w hw
      grind
    constructor
    · rintro ⟨w,hw,h⟩
      rcases (hr 1).mp ⟨w,hw,(he w hw).mp h⟩ with h' | ⟨a,b⟩
      · exact .inl h'
      · exact .inr ⟨a,by linarith⟩
    · intro h
      have h' : (L < 1 ∧ 1 < U) ∨ (L = U ∧ 1 = c) := by
        rcases h with h | ⟨a,b⟩
        · exact .inl h
        · exact .inr ⟨a,by linarith⟩
      obtain ⟨w,hw,hr'⟩ := (hr 1).mpr h'
      exact ⟨w,hw,(he w hw).mpr hr'⟩
  refine ⟨hl,hu,ht,?_,?_,?_⟩
  · have ha : (∀ w, S w → q w < p w) ↔
        ¬(∃ w, S w ∧ p w < q w) ∧ ¬(∃ w, S w ∧ q w = p w) := by grind
    rw [ha,hu,ht]
    grind
  · have ha : (∀ w, S w → p w < q w) ↔
        ¬(∃ w, S w ∧ q w < p w) ∧ ¬(∃ w, S w ∧ q w = p w) := by grind
    rw [ha,hl,ht]
    grind
  · have ha : (∀ w, S w → q w = p w) ↔
        ¬(∃ w, S w ∧ p w < q w) ∧ ¬(∃ w, S w ∧ q w < p w) := by grind
    rw [ha,hu,hl]
    grind

theorem bothSigns {e : Edge} {E : List Edge} {g w : Edge → ℝ}
    (hs : (e::E).Nodup) (hg : positive g (e::E)) (hw : positive w (e::E)) :
    (occupancy (treatment w g) e E < occupancy w e E ↔ response w g e E < 1) ∧
    (occupancy w e E < occupancy (treatment w g) e E ↔ 1 < response w g e E) := by
  refine ⟨lossIffResponse hs hw hg,?_⟩
  obtain ⟨ha,hb⟩ := occupancyBounds hs hw
  have hv : positive (treatment w g) (e::E) := fun f hf => mul_pos (hw _ hf) (hg _ hf)
  have ht := (occupancyBounds hs hv).2
  rw [response,odds,odds,one_lt_div (div_pos ha (sub_pos.mpr hb)),
    div_lt_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ht)]
  constructor <;> intro h <;> linarith

theorem classifiedSigns {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : positive g (e::E)) :
    let V := values e E g
    let hV : V.Nonempty := ⟨g e,singletonValue hs.1 g⟩
    let L := V.min' hV
    let U := V.max' hV
    let p (w : Edge → ℝ) := occupancy w e E
    let q (w : Edge → ℝ) := occupancy (treatment w g) e E
    signTable (fun w => positive w (e::E)) p q L U ∧
    ∀ z : ℝ, 0 < z → z < 1 → signTable (fun w => positive w (e::E) ∧ p w = z) p q L U := by
  intro V hV L U p q
  have hc : L ≤ g e := Finset.min'_le _ _ (singletonValue hs.1 g)
  have hc' : g e ≤ U := Finset.le_max' _ _ (singletonValue hs.1 g)
  constructor
  · exact signQuantifiers (R:=fun w => response w g e E) hc hc' (attainable hs.1 hg)
      (fun _ hw => bothSigns hs.1 hg hw)
  · intro z hz hz'
    apply signQuantifiers (R:=fun w => response w g e E) hc hc'
    · intro r
      simpa only [p,and_assoc] using fixedMarginalRange hs.1 hg hz hz' r
    · exact fun _ hw => bothSigns hs.1 hg hw.1

end PHYS437.BridgeReversal
