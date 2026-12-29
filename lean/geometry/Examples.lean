import Contacts
import Chain
import Threshold
open MeasureTheory Set Metric WithLp
open scoped ENNReal Real InnerProductSpace
noncomputable section
namespace PHYS437.ExclusionGeometry

/-- Compact hard bodies with interiors allowed to touch only at their boundaries. -/
structure HardFamily {ι : Type} (K : ι → Set Space) : Prop where
  compact : ∀ i, IsCompact (K i)
  hard : Pairwise fun i j => Disjoint (interior (K i)) (interior (K j))

theorem body_tree {ι : Type} [Fintype ι] [DecidableEq ι] {K B : ι → Set Space} {d h : ℝ}
    (final : HardFamily K) (initial : HardFamily B) (hd : 0 < d)
    (sep : Pairwise fun i j => AEDisjoint volume (exclude d (B i)) (exclude d (B j)))
    (mass : ∀ i, volume.real (exclude d (B i)) = volume.real (exclude d (K i)))
    (hN : 2 ≤ Fintype.card ι) (conn : ConnectedCut (close K h)) :
    ∃ t, Growth (close K h) Finset.univ t ∧
      let S := fun i => exclude d (K i)
      let T := (t.map (overlap volume S)).sum / scale d
      T ≤ gain (fun i => exclude d (B i)) S d ∧
      (gain (fun i => exclude d (B i)) S d = T ↔ ∀ e ∈ t, volume (excess S e) = 0) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let S := fun i => exclude d (K i)
  have hi : Separated (fun i => exclude d (B i)) S :=
    ⟨fun i => (initial.compact i).cthickening,sep,mass⟩
  obtain ⟨t,g⟩ := conn.growth
  have hs (i : ι) : IsCompact (S i) := (final.compact i).cthickening
  have v := g.tree_bound (fun i => (hs i).measurableSet)
    (μ:=volume) (fun i => (hs i).measure_lt_top.ne)
  refine ⟨t,g,?_⟩
  dsimp only
  rw [hi.gain_eq, div_le_div_iff_of_pos_right (scale_pos hd),
    div_left_inj₀ (scale_pos hd).ne']
  exact v

structure ContactModel (D : ℝ) (c b : Fin 4 → Space) : Prop where
  hard : Pairwise fun i j => D ≤ dist (c i) (c j)
  connected : ConnectedCut (fun i j => dist (c i) (c j) = D)
  initial : Separated (spheres b D (4*D)) (spheres c D (4*D))

def fourGain (D : ℝ) (c b : Fin 4 → Space) :=
  gain (spheres b D (4*D)) (spheres c D (4*D)) (4*D)

theorem four_threshold {D A : ℝ} (hd : 0 < D) (ha : 0 < A) {c b : Fin 4 → Space}
    (m : ContactModel D c b) :
    33/8 ≤ fourGain D c b ∧ A/fourGain D c b ≤ A/(33/8) ∧
    (A/fourGain D c b = A/(33/8) ↔ GentleOrder D c) := by
  have low : 33/8 ≤ fourGain D c b := by
    apply contact_four m.initial hd
    intro s sn ne
    obtain ⟨i,hi,j,hj,e⟩ := m.connected s sn ne
    exact ⟨i,hi,j,hj,e.le⟩
  have bound := reciprocal ha (by norm_num : (0:ℝ) < 33/8) low le_rfl
  exact ⟨low,bound.2.1,bound.2.2.1.trans (contact_characterization hd m.initial m.connected)⟩

theorem four_attains {D : ℝ} (hd : 0 < D) :
    ∃ c b, ContactModel D c b ∧ fourGain D c b = 33/8 ∧
      0.50624156485886 < reference / fourGain D c b ∧
        reference / fourGain D c b < 0.50624156485887 := by
  obtain ⟨c,b,hc,conn,hi,hg⟩ := attainment hd (show 0 < 4*D by positivity)
    (h:=0) le_rfl (by positivity) 3
  have co : ConnectedCut (fun i j => dist (c i) (c j) = D) := by
    intro s sn ne
    obtain ⟨i,hi,j,hj,e⟩ := conn s sn ne
    exact ⟨i,hi,j,hj,le_antisymm (by simpa using e) (hc (by rintro rfl; contradiction))⟩
  have h : fourGain D c b = 33/8 := by
    unfold fourGain
    rw [hg]
    norm_num [edgeValue]
    field_simp
    ring
  exact ⟨c,b,⟨hc,co,hi⟩,h,by rw [h];exact ⟨threshold_enclosure.1,threshold_enclosure.2.1⟩⟩

set_option maxHeartbeats 900000 in
theorem contact_path {c : Fin 4 → Space}
    (h : dist (c 0) (c 1) = 1) (k : dist (c 1) (c 2) = 1) (l : dist (c 2) (c 3) = 1)
    (u : 1 < dist (c 0) (c 2)) (z : 1 < dist (c 1) (c 3)) (w : 1 < dist (c 0) (c 3)) :
    (Pairwise fun i j => 1 ≤ dist (c i) (c j)) ∧
    ConnectedCut (fun i j => dist (c i) (c j) = 1) := by
  have hard : Pairwise fun i j => 1 ≤ dist (c i) (c j) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> norm_num at ne <;>
      first | exact h.ge | exact k.ge | exact l.ge | exact u.le | exact z.le | exact w.le |
        rw [dist_comm]; first | exact h.ge | exact k.ge | exact l.ge | exact u.le | exact z.le | exact w.le
  have conn : ConnectedCut (fun i j => dist (c i) (c j) = 1) := by
    intro s sn ne
    obtain ⟨i,hi,j,hj,e'⟩ := line_connected (by norm_num : (0:ℝ) ≤ 1) 4 s sn ne
    refine ⟨i,hi,j,hj,?_⟩
    change dist (c i) (c j) = 1
    have nij : i ≠ j := by rintro rfl; contradiction
    fin_cases i <;> fin_cases j <;> norm_num at nij <;> norm_num [line,dist_axes] at e' <;>
      first | exact h | exact k | exact l | rw [dist_comm];first | exact h | exact k | exact l
  exact ⟨hard,conn⟩

set_option maxHeartbeats 800000 in
theorem bent_attains :
    ∃ c b, ContactModel 1 c b ∧ fourGain 1 c b = 33/8 ∧
      ⟪c 1 - c 0, c 2 - c 1⟫_ℝ = 24/25 := by
  let a := axis 1
  let v : Space := toLp 2 ((24:ℝ)/25, (7:ℂ)/25)
  let c : Fin 4 → Space := ![0,a,a+v,a+v+a]
  let b : Fin 4 → Space := line 5
  have na : ‖a‖ = 1 := by rw [norm_axis];norm_num
  have nv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num),prod_norm_sq_eq_of_L2]
    change ‖(24:ℝ)/25‖^2+‖(7:ℂ)/25‖^2 = _
    norm_num
  have e : ⟪a,v⟫_ℝ = 24/25 := by
    have s := prod_norm_sq_eq_of_L2 (a+v)
    change ‖a+v‖^2 = ‖1+(24:ℝ)/25‖^2+‖0+(7:ℂ)/25‖^2 at s
    norm_num at s
    rw [norm_add_sq_real,na,nv] at s
    linarith
  have h : dist (c 0) (c 1) = 1 := by change dist 0 a = _;rw [dist_zero_left,na]
  have k : dist (c 1) (c 2) = 1 := by change dist a (a+v) = _;rw [dist_comm,dist_eq_norm,add_sub_cancel_left,nv]
  have l : dist (c 2) (c 3) = 1 := by change dist (a+v) (a+v+a) = _;rw [dist_comm,dist_eq_norm,add_sub_cancel_left,na]
  have d : ⟪c 1 - c 0, c 2 - c 1⟫_ℝ = 24/25 := by
    change ⟪a-0,a+v-a⟫_ℝ = _
    rw [sub_zero,add_sub_cancel_left,e]
  have g1 : gentle 1 (c 0) (c 1) (c 2) := by unfold gentle;rw [d];norm_num
  have g2 : gentle 1 (c 1) (c 2) (c 3) := by
    change _ ≤ ⟪a+v-a,a+v+a-(a+v)⟫_ℝ
    rw [add_sub_cancel_left,add_sub_cancel_left,real_inner_comm,e]
    norm_num
  obtain ⟨u,z,w⟩ := chords (by norm_num) h k l g1 g2
  obtain ⟨hard,conn⟩ := contact_path h k l u z w
  have sep : Separated (spheres b 1 (4*1)) (spheres c 1 (4*1)) :=
    line_separated (by norm_num) (by norm_num) _
  have ord : GentleOrder 1 c := ⟨0,1,2,3,by decide,h,k,l,u,z,w,g1,g2⟩
  exact ⟨c,b,⟨hard,conn,sep⟩,(contact_characterization (by norm_num) sep conn).mpr ord,d⟩

end PHYS437.ExclusionGeometry
