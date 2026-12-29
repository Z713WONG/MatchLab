import BridgeThreshold.Continuity
import BridgeThreshold.Substitution
import BridgeThreshold.Infimum

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real

theorem contact_jacobian : H4 := fun F _ => contact_substitution F

theorem contact_Nphi_unconditional (q : ℝ) :
    Nphi q (triple q) contact = emptyMax q * (1 + Y q/8) :=
  contact_Nphi q contact_jacobian

theorem sign_unconditional (q : ℝ) :
    G q < 0 ↔ bridgeMin q < Nphi q (triple q) contact / Nzero contact :=
  contact_sign q contact_jacobian

theorem negative_G_pair_unconditional {q u : ℝ} (hq : 0 < q) (hu : 0 < u) (hg : G q < 0) :
    ∃ s ∈ interior, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ admissible (pairLaw s ε) ∧
      odds (Bphi q (triple q) u) (Nphi q (triple q)) (pairLaw s ε) <
      odds (Bzero u) Nzero (pairLaw s ε) :=
  negative_G_pair hq hu (pair_volume hq) (pole_continuity hq) contact_jacobian hg

theorem scalar_upper_unconditional {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    C q (triple q) u ≤ 19*exp (lens q (217/200)/5) / (16+2*Y q) :=
  scalar_upper hq hu (pair_volume hq) (pole_continuity hq) contact_jacobian

theorem no_uniform_at_zero_unconditional {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (hg : G q = 0) {k : ℝ} (hk : 1 < k) :
    ∃ s ∈ interior, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ admissible (pairLaw s ε) ∧
      ratio (Bzero u) Nzero (Bphi q (triple q) u) (Nphi q (triple q)) (pairLaw s ε) < k :=
  no_uniform_at_zero hq hu (pair_volume hq) (pole_continuity hq) contact_jacobian hg hk

theorem scalar_positive_large {q : ℝ} (hq : 1 ≤ q) : 0 < G q := by
  have hp : 0 < q := by linarith
  have h0 := (physical_legal hp (by norm_num : (0:ℝ) < 1)).1 contact
  have hn := h0.2.2
  rw [contact_Nphi_unconditional] at hn
  have hm : 0 < emptyMax q := exp_pos _
  have hd : 0 < 16+2*Y q := by linarith [pos_of_mul_pos_right hn hm.le]
  have hC := large_C hq (physical_H1 hp) (by norm_num : (0:ℝ) < 1)
  have hx := (lt_div_iff₀ hd).mp
    ((lt_trans (by norm_num : (1:ℝ) < 21/20) hC).trans_le
      (scalar_upper_unconditional hp (by norm_num)))
  unfold G
  linarith

end PHYS437.BridgeThreshold
