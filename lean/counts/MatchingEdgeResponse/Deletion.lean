import MatchingEdgeResponse.Admissible

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Graph
open Finset
open scoped Classical

variable {V E : Type} (G : Graph V E)

def cut (A : Finset E) (v : V) := A.filter (fun i => v ∉ G.ends i)
def star (A : Finset E) (v : V) := A.filter (fun i => v ∈ G.ends i)
def mass (A : Finset E) (w : E → ℝ) (e : E) :=
  ∑ s ∈ G.matchings A with e ∈ s, ∏ i ∈ s, w i

@[simp] theorem mem_cut (A : Finset E) (v : V) (i : E) :
    i ∈ G.cut A v ↔ i ∈ A ∧ v ∉ G.ends i := mem_filter

@[simp] theorem mem_star (A : Finset E) (v : V) (i : E) :
    i ∈ G.star A v ↔ i ∈ A ∧ v ∈ G.ends i := mem_filter

theorem cut_subset (A : Finset E) (v : V) : G.cut A v ⊆ A := filter_subset _ _

theorem exists_partner (e : E) (he : e ∈ G.edges) (v : V) (hv : v ∈ G.ends e) :
    ∃ u : V, v ≠ u ∧ G.ends e = {v,u} := by
  obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp (G.pair e he)
  rw [hab', mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b,hab,hab'⟩
  · exact ⟨a,Ne.symm hab,hab'.trans (pair_comm _ _)⟩

def partner (e : E) (v : V) : V :=
  if h : ∃ u : V, v ≠ u ∧ G.ends e = {v,u} then Classical.choose h else v

theorem partner_ends (e : E) (he : e ∈ G.edges) (v : V) (hv : v ∈ G.ends e) :
    G.ends e = {v, G.partner e v} := by
  unfold partner
  rw [dite_eq_left (G.exists_partner e he v hv)]
  exact (Classical.choose_spec (G.exists_partner e he v hv)).2

theorem mass_eq (A : Finset E) (w : E → ℝ) (e : E) (he : e ∈ A)
    {a b : V} (h : G.ends e = {a,b}) :
    G.mass A w e = w e * G.Z (G.cut (G.cut A a) b) w := by
  rw [mass, Z, mul_sum]
  symm
  have fresh (s : Finset E) (hs : s ∈ G.matchings (G.cut (G.cut A a) b)) : e ∉ s := by
    intro hm
    have ht := (G.mem_matchings _ _ |>.mp hs).1 hm
    exact (G.mem_cut _ _ _ |>.mp ht).2 (by simp [h])
  refine sum_bij (fun s _ => insert e s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsA,hsm⟩ := (G.mem_matchings _ _).mp hs
    have dis (i : E) (hi : i ∈ s) : Disjoint (G.ends e) (G.ends i) := by
      have ht := hsA hi
      simp only [mem_cut] at ht
      rw [h, disjoint_left]
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ht.1.2
      · rw [mem_singleton] at hv
        exact hv.symm ▸ ht.2
    rw [mem_filter, mem_matchings]
    refine ⟨⟨insert_subset he (Subset.trans hsA (Subset.trans (G.cut_subset _ _) (G.cut_subset _ _))),
      ?_⟩, mem_insert_self _ _⟩
    intro i hi j hj hne
    rcases mem_insert.mp hi with rfl | hsi <;> rcases mem_insert.mp hj with rfl | hsj
    · exact (hne rfl).elim
    · exact dis j hsj
    · exact (dis i hsi).symm
    · exact hsm i hsi j hsj hne
  · intro s hs t ht hst
    have heq := congrArg (fun r : Finset E => r.erase e) hst
    simpa [fresh s hs, fresh t ht] using heq
  · intro s hs
    rw [mem_filter, mem_matchings] at hs
    refine ⟨s.erase e, ?_, insert_erase hs.2⟩
    rw [mem_matchings]
    constructor
    · intro i hi
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      have hd := disjoint_left.mp (hs.1.2 e hs.2 i hi' hne.symm)
      simp only [mem_cut]
      exact ⟨⟨hs.1.1 hi',hd (by simp [h])⟩,hd (by simp [h])⟩
    · exact fun i hi j hj => hs.1.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
  · intro s hs
    exact (prod_insert (fresh s hs)).symm

theorem split_edge (A : Finset E) (w : E → ℝ) (e : E) :
    G.Z A w = G.mass A w e + G.Z (A.erase e) w := by
  have hm : G.matchings (A.erase e) = (G.matchings A).filter fun s => e ∉ s := by
    ext s
    rw [mem_filter, mem_matchings, mem_matchings]
    constructor
    · rintro ⟨ha,hm⟩
      exact ⟨⟨Subset.trans ha (erase_subset _ _),hm⟩, fun h => notMem_erase _ _ (ha h)⟩
    · rintro ⟨⟨ha,hm⟩,hne⟩
      refine ⟨?_,hm⟩
      exact fun i hi => mem_erase.mpr ⟨fun h => hne (h ▸ hi), ha hi⟩
  unfold Z mass
  rw [hm, sum_filter_add_sum_filter_not]

theorem split_vertex (A : Finset E) (w : E → ℝ) (v : V) :
    G.Z A w = G.Z (G.cut A v) w + ∑ e ∈ G.star A v, G.mass A w e := by
  let free (s : Finset E) := ∀ e ∈ G.star A v, e ∉ s
  have hm : G.matchings (G.cut A v) = (G.matchings A).filter free := by
    ext s
    rw [mem_filter, mem_matchings, mem_matchings]
    constructor
    · rintro ⟨ha,hm⟩
      refine ⟨⟨Subset.trans ha (G.cut_subset _ _),hm⟩, ?_⟩
      exact fun e he hs => ((G.mem_cut _ _ _).mp (ha hs)).2 ((G.mem_star _ _ _).mp he).2
    · rintro ⟨⟨ha,hm⟩,hn⟩
      refine ⟨?_,hm⟩
      exact fun e he => (G.mem_cut _ _ _).mpr ⟨ha he, fun hv =>
        hn e ((G.mem_star _ _ _).mpr ⟨ha he,hv⟩) he⟩
  unfold Z mass
  rw [hm]
  simp only [sum_filter]
  rw [sum_comm (s := G.star A v), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro s hs
  by_cases hf : free s
  · rw [ite_eq_left hf, sum_eq_zero, add_zero]
    intro e he
    exact ite_eq_right (hf e he)
  · rw [ite_eq_right hf, zero_add]
    unfold free at hf
    push Not at hf
    obtain ⟨e,he,hes⟩ := hf
    rw [sum_eq_single_of_mem e he, ite_eq_left hes]
    intro f hf hne
    refine ite_eq_right ?_
    intro hfs
    exact disjoint_left.mp (((G.mem_matchings _ _).mp hs).2 f hfs e hes hne)
      ((G.mem_star _ _ _).mp hf).2 ((G.mem_star _ _ _).mp he).2

def ratio (A : Finset E) (w : E → ℝ) (v : V) : ℝ := G.Z A w / G.Z (G.cut A v) w

theorem ratio_eq (A : Finset E) (hA : A ⊆ G.edges) (w : E → ℝ)
    (hw : ∀ i ∈ G.edges, 0 < w i) (v : V) :
    G.ratio A w v =
      1 + ∑ e ∈ G.star A v, w e / G.ratio (G.cut A v) w (G.partner e v) := by
  have hz := G.Z_pos (G.cut A v) w (fun i hi => hw i (hA (G.cut_subset _ _ hi)))
  rw [ratio, G.split_vertex A w v, add_div, div_self hz.ne', div_eq_mul_inv,
    Finset.sum_mul]
  congr 1
  refine sum_congr rfl ?_
  intro e he
  obtain ⟨ha,hv⟩ := (G.mem_star _ _ _).mp he
  rw [← div_eq_mul_inv, G.mass_eq A w e ha (G.partner_ends e (hA ha) v hv), ratio, div_div_eq_mul_div]

theorem ratio_pos (A : Finset E) (hA : A ⊆ G.edges) (w : E → ℝ)
    (hw : ∀ i ∈ G.edges, 0 < w i) (v : V) : 0 < G.ratio A w v :=
  div_pos (G.Z_pos A w (fun i hi => hw i (hA hi)))
    (G.Z_pos _ w (fun i hi => hw i (hA (G.cut_subset _ _ hi))))

theorem edge_formula (e : E) (he : e ∈ G.edges) (a b : V) (hab : G.ends e = {a,b})
    (w : E → ℝ) (hw : ∀ i ∈ G.edges, 0 < w i) :
    G.edgeProb G.edges w e =
      w e / (w e + G.ratio (G.edges.erase e) w a * G.ratio (G.cut G.edges a) w b) := by
  have hc : G.cut (G.edges.erase e) a = G.cut G.edges a := by
    ext i
    simp only [mem_cut, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun h' => h.2 (by rw [h', hab]; simp), h.1⟩,h.2⟩⟩
  have hA := G.cut_subset G.edges a
  have hB := Subset.trans (G.cut_subset (G.cut G.edges a) b) hA
  have za := G.Z_pos _ w (fun i hi => hw i (hA hi))
  have zb := G.Z_pos _ w (fun i hi => hw i (hB hi))
  have ze := G.Z_pos (G.edges.erase e) w (fun i hi => hw i (mem_of_mem_erase hi))
  have we := hw e he
  change G.mass _ _ _ / G.Z _ _ = _
  rw [G.split_edge G.edges w e, G.mass_eq _ _ _ he hab, ratio, ratio, hc]
  field_simp

end MatchingEdgeResponse.Graph
