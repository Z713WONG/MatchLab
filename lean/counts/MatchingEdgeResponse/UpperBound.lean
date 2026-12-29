import MatchingEdgeResponse.Arms

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Graph
open Finset
open scoped Classical

variable {V E : Type} {G : Graph V E} {B q : ℝ} {w x y : E → ℝ} {e : E}

theorem Admissible.neighbor (h : G.Admissible B q w x y e) {i : E} (hi : i ∈ G.edges) :
    ∃ v ∈ G.ends i, ∃ f ∈ G.edges, v ∈ G.ends f ∧ i ≠ f := by
  by_contra hn
  have all (z : V) : z ∈ G.ends i := by
    by_contra hz
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (G.pair i hi)
    have hne : (↑(G.ends i) : Set V).Nonempty := ⟨a,by simp [he]⟩
    obtain ⟨f,hf,v,hv,t,ht,hvi,hti⟩ := h.connected _ hne ⟨z,hz⟩
    exact hn ⟨v,hvi,f,hf,hv,fun k => hti (k.symm ▸ ht)⟩
  have only : G.edges = {i} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hi,?_⟩
    intro f hf
    obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (G.pair f hf)
    by_contra hfi
    exact hn ⟨a,all a,f,hf,by simp [he],Ne.symm hfi⟩
  have hs := h.sameGains
  simp [gainList,only] at hs
  have hxy : x i = y i := (div_left_inj₀ (h.pos i hi).ne').mp hs
  apply h.different
  refine ⟨Equiv.refl V, id, Set.bijOn_id _, ?_⟩
  intro f hf
  rw [only, mem_singleton] at hf
  subst f
  simp [hxy]

theorem Admissible.weight_cap (h : G.Admissible B q w x y e)
    {i : E} (hi : i ∈ G.edges) {z : E → ℝ} (hz : ∀ j ∈ G.edges, 0 < z j) (hB : G.Budget B z) :
    z i ≤ B := by
  obtain ⟨v,hv,f,hf,hvf,hd⟩ := h.neighbor hi
  apply le_trans _ (hB v f hf hvf)
  exact single_le_sum (fun j hj => (hz j (mem_filter.mp hj).1).le) (mem_filter.mpr ⟨hi,hv,hd⟩)

theorem gains_strict {i : E} (hi : i ∈ G.edges) (hq : 0 < q) (hw : 0 < w i)
    (hX : G.Gains q w x) (hY : G.Gains q w y) : q*y i < x i := by
  have hu := (div_le_div_iff₀ hw hq).mp (hY i hi).2
  have hl := (one_lt_div hw).mp (hX i hi).1
  linarith

theorem edge_directional (P : Params) (hx : ∀ i ∈ G.edges, 0 < x i)
    (hy : ∀ i ∈ G.edges, 0 < y i) (hxy : ∀ i ∈ G.edges, P.q*x i < y i)
    (hyx : ∀ i ∈ G.edges, P.q*y i < x i)
    (bx : G.Budget P.B x) (by' : G.Budget P.B y) (he : e ∈ G.edges) (hcap : y e ≤ P.B) :
    G.edgeProb G.edges y e - G.edgeProb G.edges x e < J P.B P.q := by
  obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp (G.pair e he)
  have bound := G.ratio_bounds P x y hx hy (fun i hi => (hxy i hi).le)
    (fun i hi => (hyx i hi).le) bx by'
  have ha := bound (G.edges.erase e) (erase_subset _ _) a
    ⟨e,he,by simp [heq],notMem_erase _ _⟩
  have hb := bound (G.cut G.edges a) (G.cut_subset _ _) b
    ⟨e,he,by simp [heq],by simp [heq]⟩
  rw [G.edge_formula e he a b heq y hy, G.edge_formula e he a b heq x hx]
  exact scalar_bound P (hy e he) hcap (hyx e he) ha.1 hb.1 ha.2.lower hb.2.lower

theorem strict_edge_bound (h : G.Admissible B q w x y e) (i : E) (hi : i ∈ G.edges) :
    |G.edgeProb G.edges y i - G.edgeProb G.edges x i| < J B q := by
  obtain ⟨P,rfl,rfl⟩ := Params.exists_of (zero_lt_one.trans_le h.budgetParam)
    h.gainParam.1 h.gainParam.2
  have hxy := fun f hf => gains_strict hf P.qpos (h.pos f hf) h.gainsY h.gainsX
  have hyx := fun f hf => gains_strict hf P.qpos (h.pos f hf) h.gainsX h.gainsY
  rw [abs_lt]
  exact ⟨neg_lt.mpr (by
    rw [neg_sub]
    exact edge_directional P h.ypos h.xpos hyx hxy h.yBudget h.xBudget hi
      (h.weight_cap hi h.xpos h.xBudget)),
    edge_directional P h.xpos h.ypos hxy hyx h.xBudget h.yBudget hi
      (h.weight_cap hi h.ypos h.yBudget)⟩

end MatchingEdgeResponse.Graph
