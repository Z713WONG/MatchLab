import ContactSynergy.Lengths

namespace PHYS437.ContactSynergy
noncomputable section
open Real Set

/-- Separate input enclosures for the four radial integrals.
These follow the order bare dry, bare loaded, protein dry, protein loaded. -/
def H3 (a b c d cOff dOff : ℝ → ℝ) : Prop :=
  I a ∈ Icc 2.68798803 2.68798806 ∧ I b ∈ Icc 3.21363354 3.21363358 ∧
  I c ∈ Icc 6.12494245 6.12494249 ∧ I d ∈ Icc 9.58581826 9.58581830 ∧
  I cOff ∈ Icc 2.64215469 2.64215473 ∧ I dOff ∈ Icc 3.17040586 3.17040590

theorem radial_boxes {a b c d e f : ℝ → ℝ} (h : H3 a b c d e f) :
    I d * I a / (I b * I c) ∈ Icc 1.3090557 1.3090559 ∧
    I f * I a / (I b * I e) ∈ Icc 1.003662 1.003663 := by
  obtain ⟨⟨al,au⟩,⟨bl,bu⟩,⟨cl,cu⟩,⟨dl,du⟩,⟨el,eu⟩,⟨fl,fu⟩⟩ := h
  have bp : 0 < I b := by linarith
  have cp : 0 < I c := by linarith
  have ep : 0 < I e := by linarith
  simp only [mem_Icc, le_div_iff₀ (mul_pos bp cp), div_le_iff₀ (mul_pos bp cp),
    le_div_iff₀ (mul_pos bp ep), div_le_iff₀ (mul_pos bp ep)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith [mul_le_mul dl al (by norm_num) (by linarith),
      mul_le_mul bu cu cp.le (by norm_num)]
  · linarith [mul_le_mul du au (by linarith) (by norm_num),
      mul_le_mul bl cl (by norm_num) bp.le]
  · linarith [mul_le_mul fl al (by norm_num) (by linarith),
      mul_le_mul bu eu ep.le (by norm_num)]
  · linarith [mul_le_mul fu au (by linarith) (by norm_num),
      mul_le_mul bl el (by norm_num) bp.le]

/-- Weighted capture masses and remote normalizers before division. -/
def H4 (a b : Sectors) : Prop :=
  a.captured ∈ Icc 4.354246 4.354248 ∧ b.captured ∈ Icc 8.692910 8.692912 ∧
  a.remote = 1.25 ∧ b.remote ∈ Icc 1.354766 1.354769

theorem length_box (a b : Sectors) (h : H4 a b) :
    lengthB a b ∈ Icc 1.50267 1.50268 := by
  obtain ⟨⟨al,au⟩,⟨bl,bu⟩,hr,⟨rl,ru⟩⟩ := h
  have lo : 1.842025 ≤ kappa b / kappa a := by
    rw [le_div_iff₀ (kappa_pos a), kappa, kappa, hr, le_div_iff₀ b.hr]
    rw [show (1.25 : ℝ) = 5/4 by norm_num, div_div_eq_mul_div]
    linarith [mul_le_mul au ru b.hr.le (by norm_num)]
  have hi : kappa b / kappa a ≤ 1.842040 := by
    rw [div_le_iff₀ (kappa_pos a), kappa, kappa, hr, div_le_iff₀ b.hr]
    rw [show (1.25 : ℝ) = 5/4 by norm_num, div_div_eq_mul_div]
    linarith [mul_le_mul al rl (by norm_num) a.hb.le]
  have hp := div_pos (kappa_pos b) (kappa_pos a)
  have he : lengthB a b ^ 3 = (kappa b / kappa a) ^ 2 := by
    rw [lengthB, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have hb : 0 < lengthB a b := Real.rpow_pos_of_pos hp _
  constructor
  · by_contra! hh
    have hc := pow_lt_pow_left₀ hh hb.le (by decide : (3:ℕ) ≠ 0)
    rw [he] at hc
    linarith [pow_le_pow_left₀ (by norm_num) lo 2]
  · by_contra! hh
    have hc := pow_lt_pow_left₀ hh (by norm_num) (by decide : (3:ℕ) ≠ 0)
    rw [he] at hc
    linarith [pow_le_pow_left₀ hp.le hi 2]

end
end PHYS437.ContactSynergy
