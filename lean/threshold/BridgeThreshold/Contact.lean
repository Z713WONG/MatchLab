import BridgeThreshold.Threshold

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real
noncomputable section

/-- The substitution on the contact interval, independent of the model. -/
def H4 : Prop :=
  ∀ F : ℝ → ℝ, Measurable F →
    (∫ x in Icc (-1 : ℝ) (1/2), F x ∂orient) =
    (∫ d in Icc (1 : ℝ) 2, d*F (1-d^2/2) ∂volume)/2

def contactKernel (q x : ℝ) :=
  exp ((lens q 1 + lens q (distance (contact,x)) - triple q (contact,x))/5)

def Y (q : ℝ) := ∫ d in Icc (1 : ℝ) 2, d*contactKernel q (1-d^2/2) ∂volume
def G (q : ℝ) := 19*exp (lens q (217/200)/5) - 16 - 2*Y q

theorem contact_angles : angles dangling contact = Icc (-1 : ℝ) (1/2) := by
  ext x
  change ((-1 ≤ x ∧ x ≤ 1 ∧ 1 ≤ coreSq (1 : ℝ) x) ∧ ¬ captured (1 : ℝ) x) ↔ _
  rw [mem_Icc]
  unfold captured coreSq patchSq polar
  constructor
  · intro h
    exact ⟨h.1.1, by linarith [h.1.2.2]⟩
  · intro h
    refine ⟨⟨h.1,by linarith [h.2],by linarith [h.2]⟩,?_⟩
    intro hc
    linarith [hc.2.2.2,h.2]

theorem contact_mass : mass dangling contact = 3/4 := by
  have sub : Icc (-1 : ℝ) (1/2) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  rw [mass, contact_angles, Measure.real, orient, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc, inter_eq_self_of_subset_left sub,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem contact_Nzero : Nzero contact = 19/16 := by
  rw [Nzero,contact_mass]
  norm_num

theorem contact_distance {d : ℝ} (hd : 1 ≤ d) : distance (contact,1-d^2/2) = d := by
  rw [distance]
  change √(1+(1:ℝ)*1 - 2*1*(1-d^2/2)) = d
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
  ring

theorem contact_integrand {q d : ℝ} (hd : 1 ≤ d) :
    contactKernel q (1-d^2/2) =
    exp ((lens q 1 + lens q d - triple q (contact,1-d^2/2))/5) := by
  rw [contactKernel,contact_distance hd]

theorem contact_Nphi (q : ℝ) (hj : H4) :
    Nphi q (triple q) contact = emptyMax q * (1 + Y q/8) := by
  have he : (fun x : ℝ => factor q (triple q) (contact,x)) =
      fun x => emptyMax q * contactKernel q x := by
    funext x
    rw [factor,release,emptyMax,contactKernel,← exp_add]
    change exp ((lens q 1 + lens q 1 + _ - _)/5) = _
    congr 1
    ring
  have hm : Measurable (contactKernel q) := by
    have ht : Measurable (fun x : ℝ => triple q (contact,x)) :=
      (triple_measurable q).comp (measurable_const.prodMk measurable_id)
    have hd : Measurable (fun x : ℝ => distance (contact,x)) := by
      unfold distance coreSq
      fun_prop
    exact (((measurable_const.add ((lens_measurable q).comp hd)).sub ht).div_const 5).exp
  have hsec : sector dangling (factor q (triple q)) contact = emptyMax q * (Y q/2) := by
    rw [sector,contact_angles,he,integral_const_mul,hj _ hm,Y]
  rw [Nphi,hsec]
  change emptyMax q + _ = _
  ring

theorem contact_sign (q : ℝ) (hj : H4) :
    G q < 0 ↔ bridgeMin q < Nphi q (triple q) contact / Nzero contact := by
  have hm : 0 < emptyMax q := exp_pos _
  have he : bridgeMin q = emptyMax q * exp (lens q (217/200)/5) := by
    rw [bridgeMin, add_div, exp_add, emptyMax]
  rw [contact_Nzero,contact_Nphi q hj,he,mul_div_assoc,mul_lt_mul_iff_right₀ hm,G]
  constructor <;> intro h <;> linarith

theorem negative_G_pair {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (h : H2 q) (hc : H3 q) (hj : H4) (hg : G q < 0) :
    ∃ s ∈ interior, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ admissible (pairLaw s ε) ∧
      odds (Bphi q (triple q) u) (Nphi q (triple q)) (pairLaw s ε) <
      odds (Bzero u) Nzero (pairLaw s ε) := by
  obtain ⟨s,hs,hgap⟩ := bridge_approach hq hu h hc ((contact_sign q hj).mp hg)
  exact ⟨s,hs,pair_counterexample (uncrowded_legal hu)
    (crowded_legal hq (triple_H1 hq h) hu) s hs hgap⟩

end
end PHYS437.BridgeThreshold
