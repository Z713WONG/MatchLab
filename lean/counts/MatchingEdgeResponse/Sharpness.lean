import MatchingEdgeResponse.Walls
import MatchingEdgeResponse.Margins
import MatchingEdgeResponse.UpperBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse
open Filter Topology

/-- Gaps on all finite simple connected supports, with all constraints imposed together. -/
def attainable (B q : ℝ) : Set ℝ :=
  {g | ∃ (V E : Type) (G : Graph V E) (w x y : E → ℝ) (e : E),
    G.Admissible B q w x y e ∧
    G.edgeProb G.edges y e - G.edgeProb G.edges x e = g}

theorem attainable_lt {B q g : ℝ} (hg : g ∈ attainable B q) : g < J B q := by
  obtain ⟨V,E,G,w,x,y,e,h,rfl⟩ := hg
  exact lt_of_le_of_lt (le_abs_self _) (Graph.strict_edge_bound h e h.target)

theorem nonattainment (B q : ℝ) : J B q ∉ attainable B q := by
  intro h
  exact lt_irrefl _ (attainable_lt h)

namespace Family

/-- H1. Limit for the fixed marked edge on the actual four-domain cycles. -/
def MarkedConvergence : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    Tendsto (fun n : ℕ => marginal n a b) atTop (𝓝 (edgeLimit a b))

/-- H2. Limit of the mean divided by the number of vertices on those cycles. -/
def DensityConvergence : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    Tendsto (fun n : ℕ => density n a b) atTop (𝓝 (meanLimit a b))

theorem eventually_admissible (H1 : MarkedConvergence) (H2 : DensityConvergence)
    {B q h : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hq' : q < 1) (hh : 0 < h) :
    ∃ a : ℝ, B*q < a ∧ a < B ∧ ∀ᶠ n : ℕ in atTop,
      (ring (Nat.succ_pos n)).Admissible B q (treatment (n+1) (B*q) (B*q))
        (treatment (n+1) a B) (treatment (n+1) B a) (10*(n+1)) ∧
      J B q - h < marginal n B a - marginal n a B := by
  obtain ⟨a,ha,ha',h1,h2,h3,h4,h5⟩ := choose_level hB hq hq' hh
  have hb := zero_lt_one.trans_le hB
  have hw := mul_pos hb hq
  have hap := hw.trans ha
  have e0 := H1 _ _ hw hw
  have ex := H1 _ _ hap hb
  have ey := H1 _ _ hb hap
  have m0 := H2 _ _ hw hw
  have mx := H2 _ _ hap hb
  have my := H2 _ _ hb hap
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [ex.eventually_lt e0 h1, e0.eventually_lt ey h2, m0.eventually_lt mx h3,
    m0.eventually_lt my h4, tendsto_const_nhds.eventually_lt (ey.sub ex) h5]
    with n l r s t g
  exact ⟨admissible_of_signs hB hq hq' ha ha' n l r s t,g⟩

end Family
open Family

theorem approximate (H1 : MarkedConvergence) (H2 : DensityConvergence)
    {B q : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hq' : q < 1) (h : ℝ) (hh : 0 < h) :
    ∃ g ∈ attainable B q, J B q - h < g := by
  obtain ⟨a,_,_,hev⟩ := eventually_admissible H1 H2 hB hq hq' hh
  obtain ⟨n,hadm,hgap⟩ := hev.exists
  refine ⟨marginal n B a - marginal n a B, ?_, hgap⟩
  exact ⟨Fin (20*(n+1)),ℕ,ring (Nat.succ_pos n),_,_,_,_,hadm,rfl⟩

theorem sharpness (H1 : MarkedConvergence) (H2 : DensityConvergence)
    {B q : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hq' : q < 1) :
    (attainable B q).Nonempty ∧ IsLUB (attainable B q) (J B q) ∧
    sSup (attainable B q) = J B q ∧ J B q ∉ attainable B q := by
  have ap := approximate H1 H2 hB hq hq'
  obtain ⟨g,hg,_⟩ := ap 1 zero_lt_one
  have ne : (attainable B q).Nonempty := ⟨g,hg⟩
  have lub : IsLUB (attainable B q) (J B q) := by
    constructor
    · exact fun _ h => (attainable_lt h).le
    · intro x hx
      by_contra! h
      obtain ⟨y,hy,he⟩ := ap (J B q - x) (sub_pos.mpr h)
      exact (not_lt_of_ge (hx hy)) (by simpa using he)
  exact ⟨ne,lub,le_antisymm (csSup_le ne lub.1) (lub.2 (fun _ hg => le_csSup ⟨_,lub.1⟩ hg)),nonattainment B q⟩

end MatchingEdgeResponse
