import BridgeThreshold.Threshold
import Product

namespace PHYS437.BridgeThreshold
open MeasureTheory Set Real

theorem pair_volume {q : ℝ} (hq : 0 < q) : H2 q :=
  fun _ hs => ExclusionGeometry.product_lens_q hq hs

theorem physical_H1 {q : ℝ} (hq : 0 < q) : H1 q (triple q) :=
  triple_H1 hq (pair_volume hq)

theorem physical_legal {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    legalWeights (Bphi q (triple q) u) (Nphi q (triple q)) :=
  crowded_legal hq (physical_H1 hq) hu

theorem physical_lower {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    envelope q ≤ C q (triple q) u :=
  envelope_le_C hq (physical_H1 hq) hu

theorem physical_bounds_unconditional {q u : ℝ} (hq : 1 ≤ q) (hu : 0 < u)
    {ν : Measure Spacing} (hv : admissible ν) :
    21/20 < C q (triple q) u ∧
    odds (Bzero u) Nzero ν < odds (Bphi q (triple q) u) (Nphi q (triple q)) ν ∧
    prob (Bzero u) Nzero ν < prob (Bphi q (triple q) u) (Nphi q (triple q)) ν :=
  physical_bounds hq (pair_volume (by linarith)) hu hv

theorem two_C_unconditional {u : ℝ} (hu : 0 < u) :
    23/20 < C 2 (triple 2) u :=
  two_C (physical_H1 (by norm_num)) hu

end PHYS437.BridgeThreshold
