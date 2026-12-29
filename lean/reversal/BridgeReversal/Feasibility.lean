import BridgeReversal.Even

namespace PHYS437.BridgeReversal

theorem occupancyBounds {e : Edge} {E : List Edge} {w : Edge → ℝ}
    (hs : (e::E).Nodup) (hw : positive w (e::E)) :
    0 < occupancy w e E ∧ occupancy w e E < 1 := by
  have he := (List.nodup_cons.mp hs).1
  have hwE : positive w E := fun g hg => hw g (.tail _ hg)
  have hwD : positive w (E.filter (apart e)) := fun g hg => hwE g (List.mem_filter.mp hg).1
  rw [occupancy, markedDeletion _ he]
  refine ⟨div_pos (mul_pos (hw _ (.head _)) (zPositive hwD)) (zPositive hw),?_⟩
  rw [div_lt_one (zPositive hw),partitionDeletion]
  exact lt_add_of_pos_left _ (zPositive hwE)

theorem lossIffResponse {e : Edge} {E : List Edge} {w g : Edge → ℝ}
    (hs : (e::E).Nodup) (hw : positive w (e::E)) (hg : positive g (e::E)) :
    occupancy (treatment w g) e E < occupancy w e E ↔ response w g e E < 1 := by
  obtain ⟨ha,hb⟩ := occupancyBounds hs hw
  have hv : positive (treatment w g) (e::E) := fun f hf => mul_pos (hw _ hf) (hg _ hf)
  have ht := (occupancyBounds hs hv).2
  rw [response,odds,odds, div_lt_one (div_pos ha (sub_pos.mpr hb)),
    div_lt_div_iff₀ (sub_pos.mpr ht) (sub_pos.mpr hb)]
  constructor <;> intro h <;> linarith

theorem lossImpliesLow {e : Edge} {E : List Edge} {w g : Edge → ℝ}
    (hs : (e::E).Nodup) (hw : positive w (e::E)) (hg : positive g (e::E))
    (hl : occupancy (treatment w g) e E < occupancy w e E) :
    (values e E g).min' ⟨g e,singletonValue hs g⟩ < 1 := by
  have h := (lossIffResponse hs hw hg).mp hl
  unfold response at h
  rcases alternatingBounds hs hw hg with h' | ⟨a,_,b⟩
  · exact h'.1.trans h
  · rw [a,←b]; exact h

theorem jointFeasibility {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : favorable g (e::E)) :
    (values e E g).min' ⟨g e,singletonValue hs.1 g⟩ < 1 ↔ ∃ w, joint w g e E := by
  constructor
  · intro h
    obtain ⟨P,hp,heq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (values e E g) ⟨g e,singletonValue hs.1 g⟩)
    have hl := heq.trans_lt h
    have hmin : ∀ Q ∈ chains e E, gainRatio e g P ≤ gainRatio e g Q := by
      intro Q hq
      rw [heq]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
    rcases chainShape hs hg hp hl hmin with hk | ⟨hk,hv⟩
    · exact twoColorJoint hs hg hp hl hk
    · exact evenJoint hs hg hp hl hk hv
  · rintro ⟨w,hw,hl,_⟩
    exact lossImpliesLow hs.1 hw (gainsPos hg) hl

theorem favorableEquivalence {e : Edge} {E : List Edge} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : favorable g (e::E)) :
    (∃ w, positive w (e::E) ∧ occupancy (treatment w g) e E < occupancy w e E) ↔
      ∃ w, joint w g e E := by
  constructor
  · rintro ⟨w,hw,hl⟩
    exact (jointFeasibility hs hg).mp (lossImpliesLow hs.1 hw (gainsPos hg) hl)
  · rintro ⟨w,hw,hl,_⟩
    exact ⟨w,hw,hl⟩

end PHYS437.BridgeReversal
