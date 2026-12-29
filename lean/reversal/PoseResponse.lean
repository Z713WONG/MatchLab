import PoseBoxes
noncomputable section
namespace PHYS437.PoseCompetition

theorem growth {g : Angle} {m n : Bath} (hm : Good m) (hn : Good n)
    (hc : 0 < (formation m n).c) (hb : 0 < (total g m n).b) (hd : 0 < (total g m n).d)
    {a e : ℝ} (ha : 0 < a) (he : 0 < e) : t g m a e < t g n a e := by
  rw [← sub_pos, (delta g hm hn ha he).2]
  have h0 : 0 < (total g m n).c := hc
  unfold Poly.atX
  exact div_pos (mul_pos he (by positivity)) (mul_pos (denom g hn ha he) (denom g hm ha he))

theorem growth_sixty (m n : Bath) (h : H1 m n) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    t .sixty m a e < t .sixty n a e := by
  obtain ⟨hm,hn,A,F,J,D,U,V,W⟩ := bounds_sixty h
  exact growth hm hn (A.pos (by norm_num)) (U.pos (by norm_num)) (V.pos (by norm_num)) ha he

set_option maxHeartbeats 2000000 in
theorem critical_sixty (m n : Bath) (h : H1 m n) :
    ∃ r : ℝ, (0.7873 < r ∧ r < 0.8033) ∧ 0 < r ∧ ∀ e : ℝ, 0 < e →
      (p .sixty n (2/5) e < p .sixty m (2/5) e ↔ r < e) ∧
      (p .sixty n (2/5) e = p .sixty m (2/5) e ↔ r = e) := by
  obtain ⟨hm,hn,A,F,J,D,U,V,W⟩ := bounds_sixty h
  apply threshold hm hn (by norm_num) (by norm_num)
  · linarith only [D.2]
  · unfold Poly.atX
    linarith only [A.1,A.2,F.1,F.2,J.1,J.2,D.1,D.2]
  · unfold Poly.atX
    linarith only [A.1,A.2,F.1,F.2,J.1,J.2,D.1,D.2]

set_option maxHeartbeats 3000000 in
theorem reference_sixty (m n : Bath) (h : H1 m n) :
    B (1000000 * (p .sixty n (2/5) 1 - p .sixty m (2/5) 1)) (-2492) (-2292) ∧
    B (1000000 * (t .sixty n (2/5) 1 - t .sixty m (2/5) 1)) 18843 19116 := by
  obtain ⟨hm,hn,A,F,J,D,U,V,W⟩ := bounds_sixty h
  have ha : (0:ℝ) < 2/5 := by norm_num
  have hz := W.pos (by norm_num)
  have ac : (total .sixty m n).c = (formation m n).c := rfl
  rw [(delta .sixty hm hn ha zero_lt_one).1, (delta .sixty hm hn ha zero_lt_one).2,
    ← mul_div_assoc, ← mul_div_assoc]
  unfold B Poly.atX
  rw [ac, le_div_iff₀ hz, div_le_iff₀ hz, le_div_iff₀ hz, div_le_iff₀ hz]
  constructor
  · constructor <;> linarith only [A.1,A.2,F.1,F.2,J.1,J.2,D.1,D.2,W.1,W.2]
  · constructor <;> linarith only [A.1,A.2,U.1,U.2,V.1,V.2,W.1,W.2]

theorem growth_ninety (m n : Bath) (h : H2 m n) (a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    t .ninety m a e < t .ninety n a e := by
  obtain ⟨hm,hn,A,F,J,D,U,V,W⟩ := bounds_ninety h
  exact growth hm hn (A.pos (by norm_num)) (U.pos (by norm_num)) (V.pos (by norm_num)) ha he

set_option maxHeartbeats 2000000 in
theorem critical_ninety (m n : Bath) (h : H2 m n) :
    ∃ r : ℝ, (1.5211 < r ∧ r < 1.5446) ∧ 0 < r ∧ ∀ e : ℝ, 0 < e →
      (p .ninety n (2/5) e < p .ninety m (2/5) e ↔ r < e) ∧
      (p .ninety n (2/5) e = p .ninety m (2/5) e ↔ r = e) := by
  obtain ⟨hm,hn,A,F,J,D,U,V,W⟩ := bounds_ninety h
  apply threshold hm hn (by norm_num) (by norm_num)
  · linarith only [D.2]
  · unfold Poly.atX
    linarith only [A.1,A.2,F.1,F.2,J.1,J.2,D.1,D.2]
  · unfold Poly.atX
    linarith only [A.1,A.2,F.1,F.2,J.1,J.2,D.1,D.2]

set_option maxHeartbeats 3000000 in
theorem reference_ninety (m n : Bath) (h : H2 m n) :
    B (1000000 * (p .ninety n (2/5) 1 - p .ninety m (2/5) 1)) (5235) (5455) ∧
    B (1000000 * (t .ninety n (2/5) 1 - t .ninety m (2/5) 1)) 23343 23624 := by
  obtain ⟨hm,hn,A,F,J,D,U,V,W⟩ := bounds_ninety h
  have ha : (0:ℝ) < 2/5 := by norm_num
  have hz := W.pos (by norm_num)
  have ac : (total .ninety m n).c = (formation m n).c := rfl
  rw [(delta .ninety hm hn ha zero_lt_one).1, (delta .ninety hm hn ha zero_lt_one).2,
    ← mul_div_assoc, ← mul_div_assoc]
  unfold B Poly.atX
  rw [ac, le_div_iff₀ hz, div_le_iff₀ hz, le_div_iff₀ hz, div_le_iff₀ hz]
  constructor
  · constructor <;> linarith only [A.1,A.2,F.1,F.2,J.1,J.2,D.1,D.2,W.1,W.2]
  · constructor <;> linarith only [A.1,A.2,U.1,U.2,V.1,V.2,W.1,W.2]

set_option maxHeartbeats 3000000 in
theorem simple_sixty (m n : Bath) (h : H1 m n) :
    Crossings (selected .sixty m n) 0.22125 0.22605 0.6667 0.68325 := by
  obtain ⟨_,_,A,F,J,D,_,_,_⟩ := bounds_sixty h
  apply crossings _ (by norm_num) (by norm_num) (by norm_num)
  all_goals simp only [Poly.atX, selected]
  all_goals linarith only [A.1,A.2,F.1,F.2,J.1,J.2,D.1,D.2]

theorem scan_sixty (m n : Bath) (h : H1 m n) :
    ∃ u v : ℝ, (0.22125 < u ∧ u < 0.22605) ∧ (0.6667 < v ∧ v < 0.68325) ∧
      ∀ a : ℝ, 0 < a → (p .sixty n a 1 = p .sixty m a 1 ↔ a = u ∨ a = v) ∧
        (p .sixty n a 1 < p .sixty m a 1 ↔ u < a ∧ a < v) := by
  obtain ⟨hm,hn,_⟩ := bounds_sixty h
  exact scan hm hn (simple_sixty m n h)

theorem scan_ninety (m n : Bath) (h : H2 m n) (a : ℝ) (ha : 0 < a) :
    p .ninety m a 1 < p .ninety n a 1 := by
  obtain ⟨hm,hn,A,F,J,D,_⟩ := bounds_ninety h
  rw [← sub_pos, delta_one .ninety hm hn ha]
  refine div_pos (noCrossings ?_ ?_ a)
    (mul_pos (denom .ninety hn ha zero_lt_one) (denom .ninety hm ha zero_lt_one))
  · simp only [selected]
    linarith only [J.1,D.2]
  · have h1 : -47 ≤ (formation m n).b + tilt .ninety m n := by linarith only [F.1,D.1]
    have h2 : (formation m n).b + tilt .ninety m n ≤ 47 := by linarith only [F.2,D.2]
    have h3 : 57 ≤ (formation m n).d - tilt .ninety m n := by linarith only [J.1,D.2]
    simp only [selected]
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_le_mul A.1 h3 (by norm_num) (A.pos (by norm_num)).le]

end PHYS437.PoseCompetition
