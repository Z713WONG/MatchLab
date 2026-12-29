import Tree
import Lens
open MeasureTheory Set Metric
open scoped ENNReal Real
noncomputable section
namespace PHYS437.ExclusionGeometry

def scale (d : ℝ) := π*d^3/6

def gain {ι : Type} [Fintype ι] (I S : ι → Set Space) (d : ℝ) :=
  (volume.real (cluster I Finset.univ) - volume.real (cluster S Finset.univ))/scale d

def exclude (d : ℝ) (K : Set Space) := cthickening (d/2) K

/-- Congruent copies in particular have matching exclusion volumes. -/
structure Separated {ι : Type} (I S : ι → Set Space) : Prop where
  compact : ∀ i, IsCompact (I i)
  sep : Pairwise fun i j => AEDisjoint volume (I i) (I j)
  mass : ∀ i, volume.real (I i) = volume.real (S i)

def edgeValue (D d h : ℝ) := (1+(3*D+h)/(2*d))*(1-h/d)^2

theorem scale_pos {d : ℝ} (hd : 0 < d) : 0 < scale d := by
  unfold scale
  positivity

theorem ball_volume (x : Space) {R : ℝ} (hr : 0 ≤ R) :
    volume.real (closedBall x R) = 4*π*R^3/3 := by
  have h := lens_volume (R := R) x x (by simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr)
  simp [lens] at h
  rw [h]
  ring

theorem lens_antitone {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*R) :
    π*(4*R+b)*(2*R-b)^2/12 ≤ π*(4*R+a)*(2*R-a)^2/12 := by
  have e : 0 ≤ π*(b-a)*(12*R^2-a^2-a*b-b^2) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hab)) (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) ha, mul_nonneg
        (sub_nonneg.mpr hab) (ha.trans hab)])
  linarith

theorem lens_lower {D d h : ℝ} (hd : 0 < d) (hl : h < d)
    {x y : Space} (he : dist x y ≤ D+h) :
    edgeValue D d h * scale d ≤ volume.real (lens x y ((D+d)/2)) := by
  have el : D+h ≤ 2*((D+d)/2) := by linarith
  rw [lens_volume x y (he.trans el)]
  apply le_trans _ (lens_antitone dist_nonneg he el)
  apply le_of_eq
  unfold edgeValue scale
  field_simp
  ring

variable {ι : Type} [Fintype ι] {I S : ι → Set Space}

theorem Separated.gain_eq {d : ℝ} (hi : Separated I S) :
    gain I S d = release volume S Finset.univ / scale d := by
  unfold gain
  rw [separated_release (fun i => (hi.compact i).measurableSet)
    (fun i => (hi.compact i).measure_lt_top.ne) hi.sep hi.mass]

variable [Nonempty ι] [DecidableEq ι] {d D h : ℝ}

theorem general_lower {E : ι → ι → Prop} (hi : Separated I S) (hs : ∀ i, IsCompact (S i))
    (hd : 0 < d) (conn : ConnectedCut E) {g : ℝ}
    (edge : ∀ i j, E i j → g * scale d ≤ volume.real (S i ∩ S j)) :
    (Fintype.card ι - (1:ℝ))*g ≤ gain I S d := by
  rw [hi.gain_eq, le_div_iff₀ (scale_pos hd), mul_assoc]
  exact conn.release_bound (fun i => (hs i).measurableSet)
    (fun i => (hs i).measure_lt_top.ne) edge

def close (K : ι → Set Space) (h : ℝ) (i j : ι) :=
  ∃ x ∈ K i, ∃ y ∈ K j, dist x y ≤ h

theorem body_lower {K : ι → Set Space} (hk : ∀ i, IsCompact (K i))
    (hi : Separated I (fun i => exclude d (K i))) (hd : 0 < d) (hl : h < d)
    (conn : ConnectedCut (close K h)) :
    (Fintype.card ι - (1:ℝ)) * (1+h/(2*d))*(1-h/d)^2 ≤
      gain I (fun i => exclude d (K i)) d := by
  rw [mul_assoc]
  apply general_lower hi (fun i => (hk i).cthickening) hd conn
  intro i j e
  obtain ⟨x,hx,y,hy,he⟩ := e
  have l := lens_lower (D:=0) hd hl (x:=x) (y:=y) (by simpa using he)
  simp [edgeValue] at l
  apply l.trans
  apply measureReal_mono
  · exact fun z hz => ⟨closedBall_subset_cthickening hx _ hz.1, closedBall_subset_cthickening hy _ hz.2⟩
  · exact ne_top_of_le_ne_top ((hk i).cthickening (r:=d/2)).measure_lt_top.ne
      (measure_mono inter_subset_left)

def spheres (c : ι → Space) (D d : ℝ) (i : ι) := closedBall (c i) ((D+d)/2)

theorem sphere_exclusion {c : Space} (hD : 0 ≤ D) (hd : 0 ≤ d) :
    exclude d (closedBall c (D/2)) = closedBall c ((D+d)/2) := by
  unfold exclude
  rw [cthickening_closedBall (by linarith) (by linarith)]
  ring_nf

theorem sphere_lower {c : ι → Space} (hi : Separated I (spheres c D d))
    (hd : 0 < d) (hl : h < d)
    (conn : ConnectedCut (fun i j => dist (c i) (c j) ≤ D+h)) :
    (Fintype.card ι - (1:ℝ))*edgeValue D d h ≤ gain I (spheres c D d) d := by
  exact general_lower hi (fun i => isCompact_closedBall _ _) hd conn fun _ _ e =>
    lens_lower hd hl e

theorem contact_four {c : Fin 4 → Space} {J : Fin 4 → Set Space}
    (hi : Separated J (spheres c D (4*D))) (hD : 0 < D)
    (conn : ConnectedCut (fun i j => dist (c i) (c j) ≤ D)) :
    33/8 ≤ gain J (spheres c D (4*D)) (4*D) := by
  have l := sphere_lower (h:=0) hi (by linarith) (by linarith) (by simpa using conn)
  norm_num [edgeValue] at l
  convert l using 1
  field_simp
  ring

end PHYS437.ExclusionGeometry
