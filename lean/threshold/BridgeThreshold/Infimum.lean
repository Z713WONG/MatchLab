import BridgeThreshold.Contact

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real
noncomputable section

theorem scaled_nonbridge {b n : Spacing → ℝ} (h : legalWeights b n)
    {k : ℝ} (hk : 0 < k) : legalWeights b (fun x => k*n x) := by
  refine ⟨fun x => ⟨(h.1 x).1,(h.1 x).2.1,mul_pos hk (h.1 x).2.2⟩,?_⟩
  exact fun ν hv => ⟨(h.2 ν hv).1, (h.2 ν hv).2.const_mul k⟩

theorem pair_approx {q u k : ℝ} (hq : 0 < q) (hu : 0 < u)
    (h : H2 q) (hc : H3 q)
    (hk : bridgeMin q / (Nphi q (triple q) contact / Nzero contact) < k) :
    ∃ s ∈ interior, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ admissible (pairLaw s ε) ∧
      ratio (Bzero u) Nzero (Bphi q (triple q) u) (Nphi q (triple q)) (pairLaw s ε) < k := by
  have h0 := uncrowded_legal hu
  have h1 := crowded_legal hq (triple_H1 hq h) hu
  have hn := div_pos (h1.1 contact).2.2 (h0.1 contact).2.2
  have hp := (div_pos (show 0 < bridgeMin q from exp_pos _) hn).trans hk
  have hb := (div_lt_iff₀ hn).mp hk
  rw [← mul_div_assoc] at hb
  obtain ⟨s,hs,hs'⟩ := bridge_approach hq hu h hc hb
  obtain ⟨ε,he,he',hv,hr⟩ := pair_counterexample h0 (scaled_nonbridge h1 hp) s hs hs'
  refine ⟨s,hs,ε,he,he',hv,?_⟩
  obtain ⟨pb,pn⟩ := avg_pos h0 hv
  have po : 0 < odds (Bzero u) Nzero (pairLaw s ε) := div_pos pb pn
  rw [ratio,div_lt_iff₀ po,mul_comm]
  apply (div_lt_iff₀ hp).mp
  unfold odds avg at hr ⊢
  rw [integral_const_mul, mul_comm k, ← div_div] at hr
  exact hr

theorem contact_upper {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (h : H2 q) (hc : H3 q) :
    C q (triple q) u ≤ bridgeMin q / (Nphi q (triple q) contact / Nzero contact) := by
  by_contra! bad
  obtain ⟨s,_,ε,_,_,hv,hr⟩ := pair_approx hq hu h hc bad
  have hb : BddBelow (values (Bzero u) Nzero (Bphi q (triple q) u) (Nphi q (triple q))) := by
    refine ⟨envelope q,?_⟩
    rintro _ ⟨ν,hν,rfl⟩
    exact all_law_bound hq (triple_H1 hq h) hu hν
  exact hr.not_ge (csInf_le hb ⟨_,hv,rfl⟩)

theorem scalar_upper {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (h : H2 q) (hc : H3 q) (hj : H4) :
    C q (triple q) u ≤ 19*exp (lens q (217/200)/5) / (16+2*Y q) := by
  apply (contact_upper hq hu h hc).trans
  have hm : 0 < emptyMax q := exp_pos _
  have hN := ((crowded_legal hq (triple_H1 hq h) hu).1 contact).2.2
  rw [contact_Nphi q hj] at hN
  have y := pos_of_mul_pos_right hN hm.le
  have y' : 0 < 16+2*Y q := by linarith
  have he : bridgeMin q = emptyMax q * exp (lens q (217/200)/5) := by
    rw [bridgeMin, add_div, exp_add, emptyMax]
  rw [contact_Nzero,contact_Nphi q hj,he]
  apply le_of_eq
  rw [div_eq_div_iff (div_pos hN (by norm_num : (0:ℝ) < 19/16)).ne' y'.ne']
  ring

theorem no_uniform_at_zero {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (h : H2 q) (hc : H3 q) (hj : H4) (hg : G q = 0) {k : ℝ} (hk : 1 < k) :
    ∃ s ∈ interior, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ admissible (pairLaw s ε) ∧
      ratio (Bzero u) Nzero (Bphi q (triple q) u) (Nphi q (triple q)) (pairLaw s ε) < k := by
  have hm : 0 < emptyMax q := exp_pos _
  have he : bridgeMin q = emptyMax q * exp (lens q (217/200)/5) := by
    rw [bridgeMin, add_div, exp_add, emptyMax]
  have eq : Nphi q (triple q) contact / Nzero contact = bridgeMin q := by
    rw [contact_Nzero,contact_Nphi q hj,he,mul_div_assoc]
    congr 1
    unfold G at hg
    linarith
  apply pair_approx hq hu h hc
  rw [eq, div_self (show bridgeMin q ≠ 0 from (exp_pos _).ne')]
  exact hk

end
end PHYS437.BridgeThreshold

