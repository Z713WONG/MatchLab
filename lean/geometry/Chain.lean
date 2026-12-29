import Bounds
open MeasureTheory Set Metric
open scoped ENNReal Real
noncomputable section
namespace PHYS437.ExclusionGeometry

theorem dist_axes (x y : ℝ) : dist (axis x) (axis y) = |x-y| := by
  have h := dist_axis_sq (axis x) y
  change dist (axis x) (axis y)^2 = (x-y)^2 + ‖(0:ℂ)‖^2 at h
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), sq_abs, h]

theorem between {a b c R : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    lens (axis a) (axis c) R ⊆ closedBall (axis b) R := by
  intro x hx
  have ha := mem_closedBall.mp hx.1
  have hc := mem_closedBall.mp hx.2
  have hr := dist_nonneg.trans ha
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_axis_sq]
  rw [← sq_le_sq₀ dist_nonneg hr, dist_axis_sq] at ha hc
  rcases le_total b x.fst with h|h
  · nlinarith
  · nlinarith

def row (a R : ℝ) (i : ℕ) := closedBall (axis (i*a)) R

theorem row_release {a R : ℝ} (ha : 0 ≤ a) (hle : a ≤ 2*R) (n : ℕ) :
    release volume (row a R) (Finset.range (n+1)) =
      n * (π*(4*R+a)*(2*R-a)^2/12) := by
  induction n with
  | zero => simp [release, cluster]
  | succ n ih =>
    let s := Finset.range (n+1)
    let S := row a R
    have hm (i : ℕ) : MeasurableSet (S i) := measurableSet_closedBall
    have hf (i : ℕ) : volume (S i) ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
    have fin : volume (cluster S s) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.sum_ne_top.mpr fun i _ => hf i) (measure_biUnion_finset_le s S)
    have eq : cluster S s ∩ S (n+1) = S n ∩ S (n+1) := by
      apply Subset.antisymm
      · rintro x ⟨h,h'⟩
        obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h
        have le : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact ⟨between (mul_le_mul_of_nonneg_right le ha)
          (show n*a ≤ ((n+1:ℕ):ℝ)*a by push_cast; linarith) ⟨hi',h'⟩, h'⟩
      · rintro x ⟨h,h'⟩
        exact ⟨mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), h⟩,h'⟩
    have step := measureReal_union_add_inter (hm (n+1)) fin (hf (n+1))
    have dst : dist (axis (n*a)) (axis (((n+1:ℕ):ℝ)*a)) = a := by
      rw [dist_axes]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    have lv := lens_volume (R:=R) _ _ (dst.le.trans hle)
    rw [dst] at lv
    rw [eq] at step
    change volume.real (S n ∩ S (n+1)) = _ at lv
    have ins : cluster S (insert (n+1) s) = cluster S s ∪ S (n+1) := by
      simp [cluster, union_comm]
    rw [Finset.range_add_one]
    change release volume S (insert (n+1) s) = _
    change release volume S s = _ at ih
    unfold release at ih ⊢
    rw [Finset.sum_insert (Finset.notMem_range_self), ins, Nat.cast_succ]
    linarith

def line (a : ℝ) {n : ℕ} (i : Fin n) := axis (i.val*a)

theorem line_release {a R : ℝ} (ha : 0 ≤ a) (hle : a ≤ 2*R) (n : ℕ) :
    release volume (fun i : Fin (n+1) => closedBall (line a i) R) Finset.univ =
      n * (π*(4*R+a)*(2*R-a)^2/12) := by
  rw [← row_release ha hle n]
  unfold release
  have sets : cluster (fun i : Fin (n+1) => closedBall (line a i) R) Finset.univ =
      cluster (row a R) (Finset.range (n+1)) := by
    ext x
    simp only [cluster, mem_iUnion, Finset.mem_univ, Finset.mem_range, exists_prop, true_and]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.val,i.isLt,hi⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i,hi⟩,h⟩
  rw [sets]
  exact congrArg (· - _) (Fin.sum_univ_eq_sum_range (fun i => volume.real (row a R i)) (n+1))

theorem line_hard {a : ℝ} (ha : 0 ≤ a) {n : ℕ} :
    Pairwise fun i j : Fin n => a ≤ dist (line a i) (line a j) := by
  intro i j h
  unfold line
  rw [dist_axes]
  have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne ne with h|h
  · have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    exact (show a ≤ -(i.val*a-j.val*a) by nlinarith).trans (neg_le_abs _)
  · have e : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    exact (show a ≤ i.val*a-j.val*a by nlinarith).trans (le_abs_self _)

theorem line_separated {a R : ℝ} (hr : 0 ≤ R) (h : 2*R ≤ a) {n : ℕ} (c : Fin n → Space) :
    Separated (fun i : Fin n => closedBall (line a i) R) (fun i => closedBall (c i) R) := by
  refine ⟨fun i => isCompact_closedBall _ _, fun i j ne => ?_, fun i => ?_⟩
  · exact lens_zero _ _ (h.trans (line_hard (by linarith : 0 ≤ a) ne))
  · rw [ball_volume _ hr, ball_volume _ hr]

theorem line_gain {D d h : ℝ} (hD : 0 < D) (hd : 0 < d) (hh : 0 ≤ h) (hl : h ≤ d)
    (n : ℕ) :
    gain (spheres (line (D+d)) D d) (spheres (line (D+h) (n:=n+1)) D d) d =
      n*edgeValue D d h := by
  have sep := line_separated (R:=(D+d)/2) (a:=D+d) (by linarith) (by linarith)
    (line (D+h) (n:=n+1))
  unfold spheres
  rw [sep.gain_eq, line_release (by linarith) (by linarith), div_eq_iff (scale_pos hd).ne']
  unfold edgeValue scale
  field_simp
  ring

theorem line_connected {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ConnectedCut (fun i j : Fin n => dist (line a i) (line a j) ≤ a) := by
  intro s sn ne
  by_contra h
  push Not at h
  have st (i j : Fin n) (e : i.val+1 = j.val) : i ∈ s ↔ j ∈ s := by
    have d : dist (line a i) (line a j) = a := by
      unfold line
      rw [dist_axes, ← e]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    constructor
    · intro hi
      by_contra hj
      exact (h i hi j hj).ne d.symm
    · intro hj
      by_contra hi
      exact (h j hj i hi).ne (by rw [dist_comm,d])
  obtain ⟨p,hp⟩ := sn
  obtain ⟨q,hq⟩ := ne
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  have hs (k : ℕ) (hk : k < n) : (⟨k,hk⟩ : Fin n) ∈ s ↔ z ∈ s := by
    induction k with
    | zero => rfl
    | succ k ih => exact (st ⟨k,by omega⟩ ⟨_,hk⟩ rfl).symm.trans (ih (by omega))
  exact hq ((hs _ q.isLt).mpr ((hs _ p.isLt).mp hp))

theorem attainment {D d h : ℝ} (hD : 0 < D) (hd : 0 < d) (hh : 0 ≤ h) (hl : h ≤ d)
    (n : ℕ) :
    ∃ c b : Fin (n+1) → Space,
      Pairwise (fun i j => D ≤ dist (c i) (c j)) ∧
      ConnectedCut (fun i j => dist (c i) (c j) ≤ D+h) ∧
      Separated (spheres b D d) (spheres c D d) ∧
      gain (spheres b D d) (spheres c D d) d = n*edgeValue D d h := by
  have ha : 0 ≤ D+h := by linarith
  exact ⟨line (D+h), line (D+d), fun _ _ ne => (le_add_of_nonneg_right hh).trans (line_hard ha ne),
    line_connected ha _, line_separated (by linarith) (by linarith) _, line_gain hD hd hh hl _⟩

theorem zero_attainment {D d h : ℝ} (hD : 0 < D) (hd : 0 < d) (hl : d ≤ h) (n : ℕ) :
    ∃ c b : Fin (n+1) → Space,
      Pairwise (fun i j => D ≤ dist (c i) (c j)) ∧
      ConnectedCut (fun i j => dist (c i) (c j) ≤ D+h) ∧
      Separated (spheres b D d) (spheres c D d) ∧
      gain (spheres b D d) (spheres c D d) d = 0 := by
  obtain ⟨c,b,hc,conn,sep,hg⟩ := attainment hD hd hd.le le_rfl n
  refine ⟨c,b,hc,?_,sep,by simpa [edgeValue,hd.ne'] using hg⟩
  intro s sn ne
  obtain ⟨i,hi,j,hj,e⟩ := conn s sn ne
  exact ⟨i,hi,j,hj,e.trans (by linarith)⟩

theorem four_overcount :
    let S := spheres (line 1 (n:=4)) 1 4
    let pairs := volume.real (S 0 ∩ S 1) + volume.real (S 0 ∩ S 2) +
      volume.real (S 0 ∩ S 3) + volume.real (S 1 ∩ S 2) +
      volume.real (S 1 ∩ S 3) + volume.real (S 2 ∩ S 3)
    pairs / scale 4 = 199/32 ∧ gain (spheres (line 5) 1 4) S 4 = 33/8 := by
  dsimp only
  have pair (i j : Fin 4) :
      volume.real (spheres (line 1) 1 4 i ∩ spheres (line 1) 1 4 j) =
      π*(10+|(i.val:ℝ)-j.val|)*(5-|(i.val:ℝ)-j.val|)^2/12 := by
    unfold spheres line
    have d : dist (axis (i.val * (1:ℝ))) (axis (j.val * 1)) ≤ 2*((1+4)/2) := by
      rw [dist_axes, abs_le]
      have hi : (i.val:ℝ) < 4 := by exact_mod_cast i.isLt
      have hj : (j.val:ℝ) < 4 := by exact_mod_cast j.isLt
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val, Nat.cast_nonneg (α:=ℝ) j.val]
    change volume.real (lens _ _ _) = _
    rw [lens_volume _ _ d, dist_axes, mul_one, mul_one]
    ring
  constructor
  · simp only [pair]
    norm_num [scale,Fin.val_zero,Fin.val_one]
    field_simp
    ring
  · have h := line_gain (D:=1) (d:=4) (h:=0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 3
    norm_num [edgeValue] at h
    exact h

end PHYS437.ExclusionGeometry
