import Bend
import Mathlib.Tactic.FinCases
open MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace
noncomputable section
namespace PHYS437.ExclusionGeometry

def fourSaving (P Q R S : Set Space) :=
  volume.real P + volume.real Q + volume.real R + volume.real S - volume.real (P ∪ Q ∪ R ∪ S)

theorem four_defect {P Q R S : Set Space}
    (p : IsCompact P) (q : IsCompact Q) (r : IsCompact R) (s : IsCompact S) (T : Set Space)
    (t : IsCompact T) (sub : T ⊆ P ∪ Q ∪ R) :
    fourSaving P Q R S =
    volume.real (P ∩ Q) + volume.real (Q ∩ R) + volume.real (T ∩ S) +
      volume.real ((P ∩ R) \ Q) + volume.real (((P ∪ Q ∪ R) ∩ S) \ (T ∩ S)) := by
  have e := measureReal_union_add_inter (μ:=volume) q.measurableSet p.measure_lt_top.ne q.measure_lt_top.ne
  have f := attach_exact (μ:=volume) (show Q ⊆ P ∪ Q from subset_union_right) q.measurableSet r.measurableSet
    (p.union q).measure_lt_top.ne r.measure_lt_top.ne
  have g := attach_exact (μ:=volume) sub t.measurableSet s.measurableSet
    ((p.union q).union r).measure_lt_top.ne s.measure_lt_top.ne
  have h : ((P ∪ Q) ∩ R) \ (Q ∩ R) = (P ∩ R) \ Q := by ext; simp; tauto
  rw [h] at f
  unfold fourSaving
  linarith

theorem four_iff {P Q R S : Set Space}
    (p : IsCompact P) (q : IsCompact Q) (r : IsCompact R) (s : IsCompact S) (T : Set Space)
    (t : IsCompact T) (sub : T ⊆ P ∪ Q ∪ R) :
    fourSaving P Q R S =
    volume.real (P ∩ Q) + volume.real (Q ∩ R) + volume.real (T ∩ S) ↔
      volume ((P ∩ R) \ Q) = 0 ∧ volume (((P ∪ Q ∪ R) ∩ S) \ (T ∩ S)) = 0 := by
  rw [four_defect p q r s T t sub, add_assoc, add_eq_left,
    add_eq_zero_iff_of_nonneg measureReal_nonneg measureReal_nonneg,
    measureReal_eq_zero_iff (ne_top_of_le_ne_top r.measure_lt_top.ne (measure_mono
      (show (P ∩ R) \ Q ⊆ R from fun _ h => h.1.2))),
    measureReal_eq_zero_iff (ne_top_of_le_ne_top s.measure_lt_top.ne (measure_mono
      (show ((P ∪ Q ∪ R) ∩ S) \ (T ∩ S) ⊆ S from fun _ h => h.1.2)))]

def shield (D : ℝ) (p : Space) := closedBall p (5*D/2)

theorem contact_vol {D : ℝ} (hd : 0 < D) {p q : Space} (e : dist p q = D) :
    volume.real (shield D p ∩ shield D q) = 11/8 * scale (4*D) := by
  change volume.real (lens p q (5*D/2)) = _
  rw [lens_volume _ _ (by linarith), e]
  unfold scale
  ring

theorem chain_iff {D : ℝ} (hd : 0 < D) {p q r s : Space}
    (e : dist p q = D) (f : dist q r = D) (g : dist r s = D) :
    fourSaving (shield D p) (shield D q) (shield D r) (shield D s) =
      33/8 * scale (4*D) ↔ gentle D p q r ∧ gentle D q r s := by
  have comp (x : Space) : IsCompact (shield D x) := isCompact_closedBall _ _
  have h := four_iff (comp p) (comp q) (comp r) (comp s) (shield D r) (comp r) subset_union_right
  rw [contact_vol hd e, contact_vol hd f, contact_vol hd g,
    show 11/8*scale (4*D)+11/8*scale (4*D)+11/8*scale (4*D) = 33/8*scale (4*D) by ring] at h
  rw [h, ← triple_iff hd e f, ← triple_iff hd f g]
  refine and_congr_right fun hpr => ⟨fun hu => measure_mono_null ?_ hu, fun hqs => ?_⟩
  · rintro x ⟨⟨a,b⟩,c⟩
    exact ⟨⟨.inl (.inr a),b⟩,fun z => c z.1⟩
  · have cov := outer_cover hd e f g ((triple_iff hd e f).mp hpr) ((triple_iff hd f g).mp hqs)
    apply measure_mono_null _ hqs
    rintro x ⟨⟨h1,h2⟩,h3⟩
    have nr : x ∉ shield D r := fun a => h3 ⟨a,h2⟩
    rcases h1 with ((a|b)|c)
    · exact (nr (cov ⟨a,h2⟩)).elim
    · exact ⟨⟨b,h2⟩,nr⟩
    · exact (nr c).elim

theorem star_strict {D : ℝ} (hd : 0 < D) {p q r s : Space}
    (e : dist p q = D) (f : dist q r = D) (g : dist q s = D) :
    33/8 * scale (4*D) < fourSaving (shield D p) (shield D q) (shield D r) (shield D s) := by
  have comp (x : Space) : IsCompact (shield D x) := isCompact_closedBall _ _
  have sub : shield D q ⊆ shield D p ∪ shield D q ∪ shield D r :=
    fun _ h => .inl (.inr h)
  have d := four_defect (comp p) (comp q) (comp r) (comp s) _ (comp q) sub
  have h := four_iff (comp p) (comp q) (comp r) (comp s) _ (comp q) sub
  rw [contact_vol hd e, contact_vol hd f, contact_vol hd g,
    show 11/8*scale (4*D)+11/8*scale (4*D)+11/8*scale (4*D) = 33/8*scale (4*D) by ring] at h d
  apply lt_of_le_of_ne
  · rw [d]
    exact le_trans (le_add_of_nonneg_right measureReal_nonneg) (le_add_of_nonneg_right measureReal_nonneg)
  · intro eq
    obtain ⟨u,v⟩ := h.mp eq.symm
    refine star_impossible hd e f g ((triple_iff hd e f).mp u) ((triple_iff hd e g).mp ?_)
      ((triple_iff hd (by rw [dist_comm];exact f) g).mp ?_)
    · apply measure_mono_null _ v
      rintro x ⟨⟨a,b⟩,c⟩
      exact ⟨⟨.inl (.inl a),b⟩,fun z => c z.1⟩
    · apply measure_mono_null _ v
      rintro x ⟨⟨a,b⟩,c⟩
      exact ⟨⟨.inr a,b⟩,fun z => c z.1⟩

end PHYS437.ExclusionGeometry
