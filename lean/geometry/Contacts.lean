import Four
open MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace
noncomputable section
namespace PHYS437.ExclusionGeometry

theorem span_four {E : Fin 4 → Fin 4 → Prop} (h : ConnectedCut E) (sym : ∀ i j, E i j → E j i) :
    ∃ i j k l : Fin 4, ({i,j,k,l} : Finset _) = Finset.univ ∧ E i j ∧ E j k ∧ (E k l ∨ E j l) := by
  have next (s : Finset (Fin 4)) (ne : s.Nonempty) (lt : s.card < 4) :
      ∃ i ∈ s, ∃ j ∉ s, E i j := by
    apply h s ne
    by_contra! e
    rw [Finset.eq_univ_of_forall e] at lt
    simp at lt
  obtain ⟨u,hu,v,hv,edge⟩ := next {0} (by simp) (by simp)
  obtain ⟨w,hw,z,hz,e⟩ := next {u,v} (by simp) (by
    have := Finset.card_insert_le u ({v} : Finset _)
    simp only [Finset.card_singleton] at this
    omega)
  simp only [Finset.mem_singleton] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw hz
  have first : ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ E i j ∧ E j k := by
    rcases hw with hw|hw <;> subst w
    · exact ⟨v,u,z,by omega,Ne.symm hz.2,Ne.symm hz.1,sym _ _ edge,e⟩
    · exact ⟨u,v,z,by omega,Ne.symm hz.1,Ne.symm hz.2,edge,e⟩
  obtain ⟨i,j,k,ij,ik,jk,a,b⟩ := first
  obtain ⟨p,hp,l,hl,c⟩ := next {i,j,k} (by simp) (by simp [ij,ik,jk])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp hl
  have fill : ({i,j,k,l} : Finset _) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [ij,ik,jk,Ne.symm hl.1,Ne.symm hl.2.1,Ne.symm hl.2.2]
  rcases hp with hp|hp|hp <;> subst p
  · exact ⟨k,j,i,l, by simpa only [Finset.insert_comm] using fill, sym _ _ b, sym _ _ a,.inl c⟩
  · exact ⟨i,j,k,l,fill,a,b,.inr c⟩
  · exact ⟨i,j,k,l,fill,a,b,.inl c⟩

theorem chords {D : ℝ} (hd : 0 < D) {p q r s : Space}
    (e : dist p q = D) (f : dist q r = D) (g : dist r s = D)
    (ab : gentle D p q r) (bc : gentle D q r s) :
    D < dist p r ∧ D < dist q s ∧ D < dist p s := by
  have a : ‖q-p‖ = D := by rw [← dist_eq_norm,dist_comm,e]
  have b : ‖r-q‖ = D := by rw [← dist_eq_norm,dist_comm,f]
  have c : ‖s-r‖ = D := by rw [← dist_eq_norm,dist_comm,g]
  unfold gentle at ab bc
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm,dist_eq_norm,← sq_lt_sq₀ hd.le (norm_nonneg _),
      show r-p = q-p+(r-q) by abel,norm_add_sq_real,a,b]
    nlinarith
  · rw [dist_comm,dist_eq_norm,← sq_lt_sq₀ hd.le (norm_nonneg _),
      show s-q = r-q+(s-r) by abel,norm_add_sq_real,b,c]
    nlinarith
  · have d : ⟪s-p,r-q⟫_ℝ ≤ ‖s-p‖*‖r-q‖ := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    rw [show s-p = q-p+(r-q)+(s-r) by abel, inner_add_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_comm (r-q) (s-r), b,
      show q-p+(r-q)+(s-r) = s-p by abel] at d
    rw [dist_comm,dist_eq_norm]
    nlinarith

theorem saving_gain {D : ℝ} (hd : 0 < D) {c : Fin 4 → Space} {J : Fin 4 → Set Space}
    (hi : Separated J (spheres c D (4*D))) {i j k l : Fin 4}
    (fill : ({i,j,k,l} : Finset _) = Finset.univ) :
    gain J (spheres c D (4*D)) (4*D) =
    fourSaving (shield D (c i)) (shield D (c j)) (shield D (c k)) (shield D (c l)) / scale (4*D) := by
  rw [hi.gain_eq]
  have hs : spheres c D (4*D) = fun a => shield D (c a) := by
    unfold spheres shield
    rw [show D + 4*D = 5*D by ring]
  rw [hs]
  unfold release fourSaving
  have hu : cluster (fun a => shield D (c a)) Finset.univ =
      shield D (c i) ∪ shield D (c j) ∪ shield D (c k) ∪ shield D (c l) := by
    rw [← fill]
    ext x
    simp [cluster]
    tauto
  rw [hu]
  have v (a : Fin 4) : volume.real (shield D (c a)) = 4*π*(5*D/2)^3/3 :=
    ball_volume _ (by positivity)
  simp_rw [v]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def GentleOrder (D : ℝ) (c : Fin 4 → Space) :=
  ∃ i j k l : Fin 4, ({i,j,k,l} : Finset _) = Finset.univ ∧
    dist (c i) (c j) = D ∧ dist (c j) (c k) = D ∧ dist (c k) (c l) = D ∧
    D < dist (c i) (c k) ∧ D < dist (c j) (c l) ∧ D < dist (c i) (c l) ∧
    gentle D (c i) (c j) (c k) ∧ gentle D (c j) (c k) (c l)

theorem contact_characterization {D : ℝ} (hd : 0 < D) {c : Fin 4 → Space} {J : Fin 4 → Set Space}
    (hi : Separated J (spheres c D (4*D)))
    (conn : ConnectedCut (fun i j => dist (c i) (c j) = D)) :
    gain J (spheres c D (4*D)) (4*D) = 33/8 ↔ GentleOrder D c := by
  have pos := scale_pos (show 0 < 4*D by positivity)
  constructor
  · intro h
    obtain ⟨i,j,k,l,fill,e,f,g⟩ := span_four conn (fun _ _ h => (dist_comm _ _).trans h)
    rw [saving_gain hd hi fill, div_eq_iff pos.ne'] at h
    rcases g with g|g
    · obtain ⟨a,b⟩ := (chain_iff hd e f g).mp h
      obtain ⟨u,v,w⟩ := chords hd e f g a b
      exact ⟨i,j,k,l,fill,e,f,g,u,v,w,a,b⟩
    · exact ((star_strict hd e f g).ne h.symm).elim
  · rintro ⟨i,j,k,l,fill,e,f,g,_,_,_,a,b⟩
    rw [saving_gain hd hi fill, div_eq_iff pos.ne']
    exact (chain_iff hd e f g).mpr ⟨a,b⟩

end PHYS437.ExclusionGeometry
