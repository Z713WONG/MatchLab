import MatchingEdgeResponse.Deletion
import MatchingEdgeResponse.Params

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse
open Finset
open scoped Classical

structure Bounds (P : Params) (x y : ℝ) : Prop where
  lower : 1 ≤ x
  slope : x ≤ P.S*y
  affine : x ≤ 1 + P.k*(y-1)

theorem sum_bounds {E : Type} (P : Params) (s : Finset E) (a b x y : E → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hb : ∀ i ∈ s, 0 < b i)
    (hab : ∀ i ∈ s, P.q * a i ≤ b i) (hB : ∑ i ∈ s, a i ≤ P.B)
    (hx : ∀ i ∈ s, 1 ≤ x i) (hy : ∀ i ∈ s, Bounds P (y i) (x i)) :
    Bounds P (1 + ∑ i ∈ s, a i / x i) (1 + ∑ i ∈ s, b i / y i) := by
  have hS := P.Spos
  have hq := P.qpos
  have hk := P.kpos
  have hB' := P.Bpos
  have h1 := P.Slt
  have xp (i : E) (hi : i ∈ s) := zero_lt_one.trans_le (hx i hi)
  have yp (i : E) (hi : i ∈ s) := zero_lt_one.trans_le (hy i hi).lower
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun i hi => (div_pos (ha i hi) (xp i hi)).le)
  · have bound : ∑ i ∈ s, (a i / x i - P.S * (b i / y i)) ≤ P.S-1 := by
      calc
        _ ≤ ∑ i ∈ s, a i * ((P.S-1)/P.B) := by
          refine sum_le_sum ?_
          intro i hi
          have hxi := hx i hi
          have hyi := yp i hi
          have hai := ha i hi
          have hc := P.cavity_scalar hxi
          have hd : P.q * a i / (1+P.k*(x i-1)) ≤ b i / y i :=
            div_le_div₀ (hb i hi).le (hab i hi) hyi (hy i hi).affine
          have he := mul_le_mul_of_nonneg_left hd hS.le
          have hf := mul_le_mul_of_nonneg_left hc hai.le
          simp only [div_eq_mul_inv] at he hf ⊢
          linarith only [he,hf]
        _ = (∑ i ∈ s, a i) * ((P.S-1)/P.B) := (Finset.sum_mul _ _ _).symm
        _ ≤ P.B * ((P.S-1)/P.B) :=
          mul_le_mul_of_nonneg_right hB (div_nonneg (sub_nonneg.mpr h1.le) hB'.le)
        _ = P.S-1 := by field_simp
    rw [sum_sub_distrib, ← Finset.mul_sum] at bound
    linarith only [bound]
  · rw [add_sub_cancel_left, Finset.mul_sum]
    apply add_le_add_right
    refine sum_le_sum ?_
    intro i hi
    have hxa := xp i hi
    have hya := yp i hi
    have hai := ha i hi
    have he := mul_le_mul_of_nonneg_left (hy i hi).slope hai.le
    have hf := mul_le_mul_of_nonneg_right (hab i hi) (mul_pos hS hxa).le
    unfold Params.k
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he hq.le,hf]

namespace Graph
variable {V E : Type} (G : Graph V E)

def Exposed (A : Finset E) (v : V) : Prop :=
  ∃ e ∈ G.edges, v ∈ G.ends e ∧ e ∉ A

theorem star_budget {A : Finset E} (hA : A ⊆ G.edges) (v : V) (hv : G.Exposed A v)
    {w : E → ℝ} {B : ℝ} (hw : ∀ i ∈ G.edges, 0 < w i) (hB : G.Budget B w) :
    ∑ i ∈ G.star A v, w i ≤ B := by
  obtain ⟨e,he,hve,hne⟩ := hv
  apply le_trans _ (hB v e he hve)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi,hvi⟩ := (G.mem_star _ _ _).mp hi
    exact mem_filter.mpr ⟨hA hi,hvi,fun h => hne (h ▸ hi)⟩
  · exact fun i hi _ => (hw i (mem_filter.mp hi).1).le

theorem ratio_bounds (P : Params) (x y : E → ℝ)
    (hx : ∀ i ∈ G.edges, 0 < x i) (hy : ∀ i ∈ G.edges, 0 < y i)
    (hxy : ∀ i ∈ G.edges, P.q*x i ≤ y i) (hyx : ∀ i ∈ G.edges, P.q*y i ≤ x i)
    (bx : G.Budget P.B x) (by' : G.Budget P.B y)
    (A : Finset E) (hA : A ⊆ G.edges) (v : V) (hv : G.Exposed A v) :
    Bounds P (G.ratio A x v) (G.ratio A y v) ∧ Bounds P (G.ratio A y v) (G.ratio A x v) := by
  induction A using Finset.strongInductionOn generalizing v with
  | _ A ih =>
    have inc (i : E) (hi : i ∈ G.star A v) : i ∈ G.edges :=
      hA ((G.mem_star _ _ _).mp hi).1
    have child (i : E) (hi : i ∈ G.star A v) :
        Bounds P (G.ratio (G.cut A v) x (G.partner i v)) (G.ratio (G.cut A v) y (G.partner i v)) ∧
        Bounds P (G.ratio (G.cut A v) y (G.partner i v)) (G.ratio (G.cut A v) x (G.partner i v)) := by
      obtain ⟨hiA,hiv⟩ := (G.mem_star _ _ _).mp hi
      have hn : i ∉ G.cut A v := fun hm => ((G.mem_cut _ _ _).mp hm).2 hiv
      have hcut := G.cut_subset A v
      exact ih _ ⟨hcut,fun h => hn (h hiA)⟩ (Subset.trans hcut hA) _
        ⟨i,inc i hi,by rw [G.partner_ends i (inc i hi) v hiv]; simp,hn⟩
    rw [G.ratio_eq A hA x hx, G.ratio_eq A hA y hy]
    have xp := fun i hi => hx i (inc i hi)
    have yp := fun i hi => hy i (inc i hi)
    exact ⟨sum_bounds P _ _ _ _ _ xp yp (fun i hi => hxy i (inc i hi))
      (G.star_budget hA v hv hx bx) (fun i hi => (child i hi).1.lower) (fun i hi => (child i hi).2),
      sum_bounds P _ _ _ _ _ yp xp (fun i hi => hyx i (inc i hi))
      (G.star_budget hA v hv hy by') (fun i hi => (child i hi).2.lower) (fun i hi => (child i hi).1)⟩
end Graph
end MatchingEdgeResponse
