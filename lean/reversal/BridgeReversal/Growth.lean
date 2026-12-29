import BridgeReversal.Deletion

namespace PHYS437.BridgeReversal

theorem growthStep {t : ℝ} {w : Edge → ℝ} {E F : List Edge} {f : Edge}
    (ht : 1 < t) (hw : positive w (f::E))
    (ha : growth t w F ≤ growth t w E ∧ growth t w E < t * growth t w F)
    (hb : growth t w (E.filter (apart f)) ≤ growth t w F ∧
      growth t w F < t * growth t w (E.filter (apart f))) :
    growth t w F < growth t w (f::E) ∧ growth t w (f::E) < t * growth t w F := by
  have hw' : positive w E := fun g hg => hw g (.tail _ hg)
  have hd : positive w (E.filter (apart f)) := fun g hg => hw' g (List.mem_filter.mp hg).1
  have hf := hw f (.head _)
  have hp := zPositive hw'
  have hq := mul_pos hf (zPositive hd)
  have h0 := zPositive hw
  have hu := mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ t by linarith)
  rw [show growth t w (f::E) = Z (scale t w) (f::E) / Z w (f::E) from rfl, lt_div_iff₀ h0, div_lt_iff₀ h0, partitionDeletion, partitionDeletion]
  rw [← growthMul t hw', ← growthMul t hd, show scale t w f = t * w f from rfl]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right ha.1 hp.le, mul_lt_mul_of_pos_right hb.2 hq]
  · nlinarith only [mul_lt_mul_of_pos_right ha.2 hp, mul_le_mul_of_nonneg_right hu hq.le]

theorem growthPerm {E F : List Edge} (t : ℝ) (w : Edge → ℝ) (h : E.Perm F) :
    growth t w E = growth t w F := by
  rw [growth,growth,zPerm w h,zPerm (scale t w) h]

theorem thinBounds {t : ℝ} {w : Edge → ℝ} {E : List Edge} {p : Edge → Bool}
    (ht : 1 < t) (hw : positive w E) (hs : thin E p) :
    growth t w (E.filter p) ≤ growth t w E ∧ growth t w E < t * growth t w (E.filter p) ∧
    ((∃ f ∈ E, p f = false) → growth t w (E.filter p) < growth t w E) := by
  by_cases h : ∃ f ∈ E, p f = false
  · obtain ⟨f,hf,hp⟩ := h
    let A := E.erase f
    let F := A.filter p
    have he : E.Perm (f::A) := List.perm_cons_erase hf
    have hlen : A.length < E.length := by rw [he.length_eq]; simp
    have hlen' : F.length < E.length := lt_of_le_of_lt (List.length_filter_le p A) hlen
    have hsub : A ⊆ E := fun _ hx => he.symm.subset (.tail _ hx)
    have hw' : positive w (f::A) := fun g hg => hw g (he.symm.subset hg)
    have hwA : positive w A := fun g hg => hw g (hsub hg)
    have hwF : positive w F := fun g hg => hwA g (List.mem_filter.mp hg).1
    have hsA : thin A p := by
      intro g hg hpg
      obtain ⟨hc,v,hv⟩ := hs g (hsub hg) hpg
      exact ⟨fun k hk => hc k (hsub hk),v,fun k hk => hv k (hsub hk)⟩
    obtain ⟨hc,v,hv⟩ := hs f hf hp
    have hd : A.filter (apart f) = F.filter (avoids v) := by
      unfold F
      rw [List.filter_filter]
      apply List.filter_congr
      intro g hg
      cases hg' : p g with
      | true => simpa using hv g (hsub hg) hg'
      | false => simp [hc g (hsub hg) hg']
    obtain ⟨a,b,_⟩ := thinBounds ht hwA hsA
    obtain ⟨c,d,_⟩ := thinBounds ht hwF (starThin v F)
    rw [← hd] at c d
    have hx := growthStep ht hw' (F:=F) ⟨a,b⟩ ⟨c,d⟩
    rw [growthPerm t w he, growthPerm t w (he.filter p), List.filter_cons_of_neg (by simp [hp])]
    exact ⟨hx.1.le,hx.2,fun _ => hx.1⟩
  · have hall : E.filter p = E := List.filter_eq_self.mpr (by
      intro f hf
      cases hh : p f with
      | false => exact False.elim (h ⟨f,hf,hh⟩)
      | true => rfl)
    rw [hall]
    exact ⟨le_rfl, lt_mul_of_one_lt_left (growthPositive ht hw) ht, fun he => False.elim (h he)⟩
termination_by E.length

end PHYS437.BridgeReversal
