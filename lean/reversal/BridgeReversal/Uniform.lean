import BridgeReversal.Growth

namespace PHYS437.BridgeReversal

noncomputable def multiplier (t : ℝ) (w : Edge → ℝ) (e : Edge) (E : List Edge) :=
  odds (occupancy (scale t w) e E) / odds (occupancy w e E)

theorem uniformIdentity {t : ℝ} {w : Edge → ℝ} {e : Edge} {E : List Edge}
    (ht : 1 < t) (he : e ∉ E) (hw : positive w (e::E)) :
    multiplier t w e E = t * growth t w (E.filter (apart e)) / growth t w E ∧
    (occupancy (scale t w) e E < occupancy w e E ↔
     t * growth t w (E.filter (apart e)) < growth t w E) := by
  have hwE : positive w E := fun f hf => hw f (.tail _ hf)
  have hwD : positive w (E.filter (apart e)) := fun f hf => hwE f (List.mem_filter.mp hf).1
  have h1 := zPositive hwE
  have h2 := zPositive hwD
  have h3 := zPositive (posScale ht hwE)
  have h4 := zPositive (posScale ht hwD)
  have hx := hw e (.head _)
  have ht' : 0 < t := by linarith
  constructor
  · rw [multiplier,deletionOdds he (posScale ht hw),deletionOdds he hw,
      show scale t w e = t*w e from rfl]
    unfold growth
    field_simp
  · rw [occupancy,occupancy,markedDeletion _ he,markedDeletion _ he,
      div_lt_div_iff₀ (zPositive (posScale ht hw)) (zPositive hw),
      partitionDeletion,partitionDeletion,show scale t w e = t*w e from rfl]
    unfold growth
    rw [← mul_div_assoc, div_lt_div_iff₀ h2 h1]
    conv => rhs; rw [← mul_lt_mul_iff_right₀ hx]
    constructor <;> intro h <;> linarith

def isolated (e : Edge) (E : List Edge) := ∀ f ∈ E, apart e f = true

theorem uniformBounds {t : ℝ} {w : Edge → ℝ} {e : Edge} {E : List Edge}
    (ht : 1 < t) (he : e ∉ E) (hw : positive w (e::E)) :
    1/t < multiplier t w e E ∧ multiplier t w e E ≤ t ∧
    (multiplier t w e E = t ↔ isolated e E) := by
  have hwE : positive w E := fun f hf => hw f (.tail _ hf)
  let F := E.filter (avoids e.1)
  let D := E.filter (apart e)
  have hwF : positive w F := fun f hf => hwE f (List.mem_filter.mp hf).1
  have hd : F.filter (avoids e.2) = D := by
    unfold F D
    rw [List.filter_filter]
    apply List.filter_congr
    intro g _
    apply Bool.eq_iff_iff.mpr
    simp [avoids,apart]
    grind
  obtain ⟨a,b,c⟩ := thinBounds ht hwE (starThin e.1 E)
  obtain ⟨d,h,k⟩ := thinBounds ht hwF (starThin e.2 F)
  rw [hd] at d h k
  have ht' : 0 < t := by linarith
  have hg := growthPositive ht hwE
  rw [(uniformIdentity ht he hw).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ ht' hg]
    have hl := b.trans (mul_lt_mul_of_pos_left h ht')
    change 1 * growth t w E < t * growth t w D * t
    linarith
  · rw [div_le_iff₀ hg]
    exact mul_le_mul_of_nonneg_left (d.trans a) ht'.le
  · rw [div_eq_iff hg.ne', mul_right_inj' ht'.ne']
    constructor
    · intro eq g hge
      have h1 : avoids e.1 g = true := by
        cases hh : avoids e.1 g with
        | true => rfl
        | false => exact False.elim ((d.trans_lt (c ⟨g,hge,hh⟩)).ne eq)
      have hgf : g ∈ F := List.mem_filter.mpr ⟨hge,h1⟩
      have h2 : avoids e.2 g = true := by
        cases hh : avoids e.2 g with
        | true => rfl
        | false => exact False.elim (((k ⟨g,hgf,hh⟩).trans_le a).ne eq)
      simp [apart,avoids] at *
      grind
    · intro hi
      rw [List.filter_eq_self.mpr hi]

theorem noPathIncrease {t : ℝ} {w : Edge → ℝ} {e : Edge} {E : List Edge}
    (ht : 1 < t) (he : e ∉ E) (hw : positive w (e::E)) (hn : ¬ middle e E) :
    occupancy w e E < occupancy (scale t w) e E := by
  have hwE : positive w E := fun f hf => hw f (.tail _ hf)
  have hwD : positive w (E.filter (apart e)) := fun f hf => hwE f (List.mem_filter.mp hf).1
  have h1 := zPositive hwE
  have h2 := zPositive hwD
  have hx := hw e (.head _)
  have h := (thinBounds ht hwE (noMiddleThin hn)).2.1
  unfold growth at h
  rw [← mul_div_assoc,div_lt_div_iff₀ h1 h2] at h
  rw [occupancy, occupancy,markedDeletion _ he,markedDeletion _ he,
    div_lt_div_iff₀ (zPositive hw) (zPositive (posScale ht hw)),partitionDeletion,partitionDeletion,
    show scale t w e = t * w e from rfl]
  linarith only [mul_lt_mul_of_pos_left h hx]

end PHYS437.BridgeReversal
