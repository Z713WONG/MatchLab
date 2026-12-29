import PoseRoots
noncomputable section
namespace PHYS437.PoseCompetition

def B (x l h : ℝ) := l ≤ x ∧ x ≤ h

variable {x y l h r s : ℝ}

theorem B.add (a : B x l h) (b : B y r s) : B (x+y) (l+r) (h+s) :=
  ⟨add_le_add a.1 b.1, add_le_add a.2 b.2⟩

theorem B.sub (a : B x l h) (b : B y r s) : B (x-y) (l-s) (h-r) :=
  ⟨sub_le_sub a.1 b.2, sub_le_sub a.2 b.1⟩

theorem B.mul (a : B x l h) (b : B y r s) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    B (x*y) (l*r) (h*s) :=
  ⟨mul_le_mul a.1 b.1 hr (hl.trans a.1),
   mul_le_mul a.2 b.2 (hr.trans b.1) ((hl.trans a.1).trans a.2)⟩

theorem B.scale (k : ℝ) (a : B x l h) (hk : 0 ≤ k) : B (k*x) (k*l) (k*h) :=
  ⟨mul_le_mul_of_nonneg_left a.1 hk, mul_le_mul_of_nonneg_left a.2 hk⟩

theorem B.relax (a : B x l h) (hr : r ≤ l) (hs : h ≤ s) : B x r s :=
  ⟨hr.trans a.1, a.2.trans hs⟩

theorem B.pos (a : B x l h) (hl : 0 < l) : 0 < x := hl.trans_le a.1

theorem at_ref (g : Angle) (m : Bath) :
    Z g m (2/5) 1 = m.x + 2/5*slope g m + (m.l + 2/5*m.c) := by
  unfold Z P Q L slope
  ring

/-- Closed bounds on the weighted pose integrals at both loadings. -/
def H1 (m n : Bath) :=
  B m.x 13.92166 13.92168 ∧
  B m.y 3.2496 3.2499 ∧
  B m.l 1.54900 1.54902 ∧
  B m.c 0.3760 0.3769 ∧
  B n.x 33.9788 33.9791 ∧
  B n.y 12.138 12.150 ∧
  B n.l 2.4916 2.4928 ∧
  B n.c 0.910 0.953

theorem witness_sixty : ∃ m n, H1 m n := by
  refine ⟨⟨13.92166, 3.2496, 1.54900, 0.3760⟩, ⟨33.9788, 12.138, 2.4916, 0.910⟩, ?_⟩
  norm_num [H1, B]

def cert_sixty (m n : Bath) :=
  Good m ∧ Good n ∧
  B (formation m n).c (17.929) (17.948) ∧
  B (formation m n).b (10.209) (10.862) ∧
  B (formation m n).d (1.466) (1.623) ∧
  B (tilt .sixty m n) (-117.462) (-117.104) ∧
  B (total .sixty m n).b (67.468) (68.204) ∧
  B (total .sixty m n).d (3.417) (5.143) ∧
  B (Z .sixty n (2/5) 1 * Z .sixty m (2/5) 1) (2409.19) (2410.28)

set_option maxHeartbeats 3000000 in
theorem bounds_sixty {m n : Bath} (h : H1 m n) : cert_sixty m n := by
  obtain ⟨x,y,l,c,X,Y,L,C⟩ := h
  have s := y.add (B.scale (.sixty : Angle).k (x.add y) (by norm_num [Angle.k]))
  have S := Y.add (B.scale (.sixty : Angle).k (X.add Y) (by norm_num [Angle.k]))
  have z := (x.add (B.scale (2/5) s (by norm_num))).add (l.add (B.scale (2/5) c (by norm_num)))
  have Z' := (X.add (B.scale (2/5) S (by norm_num))).add (L.add (B.scale (2/5) C (by norm_num)))
  refine ⟨⟨x.pos ?_,y.pos ?_,l.pos ?_,c.pos ?_⟩,⟨X.pos ?_,Y.pos ?_,L.pos ?_,C.pos ?_⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num
  · refine B.relax ((X.mul l ?_ ?_).sub (x.mul L ?_ ?_)) ?_ ?_ <;> norm_num
  · refine B.relax (((X.mul c ?_ ?_).add (Y.mul l ?_ ?_)).sub
      ((x.mul C ?_ ?_).add (y.mul L ?_ ?_))) ?_ ?_ <;> norm_num
  · refine B.relax ((Y.mul c ?_ ?_).sub (y.mul C ?_ ?_)) ?_ ?_ <;> norm_num
  · refine B.relax (B.scale (.sixty : Angle).k ((X.mul y ?_ ?_).sub (x.mul Y ?_ ?_)) ?_)
      ?_ ?_ <;> norm_num [Angle.k]
  · refine B.relax (((X.mul c ?_ ?_).add (S.mul l ?_ ?_)).sub
      ((x.mul C ?_ ?_).add (s.mul L ?_ ?_))) ?_ ?_ <;> norm_num [Angle.k]
  · refine B.relax ((S.mul c ?_ ?_).sub (s.mul C ?_ ?_)) ?_ ?_ <;> norm_num [Angle.k]
  · rw [at_ref, at_ref]
    refine B.relax (Z'.mul z ?_ ?_) ?_ ?_ <;> norm_num [Angle.k]

/-- Closed bounds on the weighted pose integrals at both loadings. -/
def H2 (m n : Bath) :=
  B m.x 13.92166 13.92168 ∧
  B m.y 3.4804 3.48043 ∧
  B m.l 1.55196 1.55198 ∧
  B m.c 0.3820 0.3827 ∧
  B n.x 31.2584 31.2587 ∧
  B n.y 11.835 11.842 ∧
  B n.l 2.3168 2.3176 ∧
  B n.c 0.843 0.874

theorem witness_ninety : ∃ m n, H2 m n := by
  refine ⟨⟨13.92166, 3.4804, 1.55196, 0.3820⟩, ⟨31.2584, 11.835, 2.3168, 0.843⟩, ?_⟩
  norm_num [H2, B]

def cert_ninety (m n : Bath) :=
  Good m ∧ Good n ∧
  B (formation m n).c (16.246) (16.260) ∧
  B (formation m n).b (10.074) (10.542) ∧
  B (formation m n).d (1.479) (1.599) ∧
  B (tilt .ninety m n) (-56.069) (-55.969) ∧
  B (total .ninety m n).b (36.622) (37.117) ∧
  B (total .ninety m n).d (2.731) (3.427) ∧
  B (Z .ninety n (2/5) 1 * Z .ninety m (2/5) 1) (1340.04) (1340.55)

set_option maxHeartbeats 3000000 in
theorem bounds_ninety {m n : Bath} (h : H2 m n) : cert_ninety m n := by
  obtain ⟨x,y,l,c,X,Y,L,C⟩ := h
  have s := y.add (B.scale (.ninety : Angle).k (x.add y) (by norm_num [Angle.k]))
  have S := Y.add (B.scale (.ninety : Angle).k (X.add Y) (by norm_num [Angle.k]))
  have z := (x.add (B.scale (2/5) s (by norm_num))).add (l.add (B.scale (2/5) c (by norm_num)))
  have Z' := (X.add (B.scale (2/5) S (by norm_num))).add (L.add (B.scale (2/5) C (by norm_num)))
  refine ⟨⟨x.pos ?_,y.pos ?_,l.pos ?_,c.pos ?_⟩,⟨X.pos ?_,Y.pos ?_,L.pos ?_,C.pos ?_⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num
  · refine B.relax ((X.mul l ?_ ?_).sub (x.mul L ?_ ?_)) ?_ ?_ <;> norm_num
  · refine B.relax (((X.mul c ?_ ?_).add (Y.mul l ?_ ?_)).sub
      ((x.mul C ?_ ?_).add (y.mul L ?_ ?_))) ?_ ?_ <;> norm_num
  · refine B.relax ((Y.mul c ?_ ?_).sub (y.mul C ?_ ?_)) ?_ ?_ <;> norm_num
  · refine B.relax (B.scale (.ninety : Angle).k ((X.mul y ?_ ?_).sub (x.mul Y ?_ ?_)) ?_)
      ?_ ?_ <;> norm_num [Angle.k]
  · refine B.relax (((X.mul c ?_ ?_).add (S.mul l ?_ ?_)).sub
      ((x.mul C ?_ ?_).add (s.mul L ?_ ?_))) ?_ ?_ <;> norm_num [Angle.k]
  · refine B.relax ((S.mul c ?_ ?_).sub (s.mul C ?_ ?_)) ?_ ?_ <;> norm_num [Angle.k]
  · rw [at_ref, at_ref]
    refine B.relax (Z'.mul z ?_ ?_) ?_ ?_ <;> norm_num [Angle.k]

end PHYS437.PoseCompetition
