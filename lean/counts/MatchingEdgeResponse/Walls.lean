import MatchingEdgeResponse.Family

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace MatchingEdgeResponse.Family
open Finset

variable {n : ℕ}

private def height (n i : ℕ) : ℕ :=
  if i ≤ 2*n then 2*n-i else if i ≤ 12*n then i-2*n else 22*n-i

private theorem height_edge (hn : 0 < n) (v z : Fin (20*n)) (i : ℕ) (hi : i < 20*n)
    (hv : v ∈ (ring hn).ends i) (hz : z ∈ (ring hn).ends i) :
    height n v.val ≤ height n z.val + 1 := by
  rw [ring, cycle_incident _ _ _ hi] at hv hz
  unfold succLabel at hv hz
  unfold height
  split_ifs at * <;> omega

private theorem tie (hn : 0 < n) (z : Fin (20*n)) {i j : ℕ}
    (hi : i < 20*n) (hj : j < 20*n) (hne : i ≠ j)
    (hzi : z ∈ (ring hn).ends i) (hzj : z ∈ (ring hn).ends j)
    (hx : ¬low n i) (hy : ¬low n j) : z.val = 2*n ∨ z.val = 14*n := by
  rw [ring, cycle_incident _ _ _ hi] at hzi
  rw [ring, cycle_incident _ _ _ hj] at hzj
  unfold succLabel at hzi hzj
  unfold low at hx hy
  split_ifs at * <;> omega

private theorem image_tie (hn : 0 < n) {a b : ℝ} (hab : a < b)
    (σ : Equiv.Perm (Fin (20*n))) (τ : ℕ → ℕ)
    (ht : Set.BijOn τ (ring hn).edges (ring hn).edges)
    (he : ∀ i ∈ (ring hn).edges, ((ring hn).ends i).map σ.toEmbedding = (ring hn).ends (τ i) ∧
      treatment n a b i = treatment n b a (τ i))
    (z : Fin (20*n)) {i j : ℕ}
    (hi : i < 20*n) (hj : j < 20*n) (hne : i ≠ j)
    (hzi : z ∈ (ring hn).ends i) (hzj : z ∈ (ring hn).ends j)
    (hx : low n i) (hy : low n j) :
    (σ z).val = 2*n ∨ (σ z).val = 14*n := by
  have none (k : ℕ) (hk : k < 20*n) (hl : low n k) : ¬low n (τ k) := by
    intro hh
    have hw := (he k (mem_range.mpr hk)).2
    rw [treatment_entry hk, treatment_entry (mem_range.mp (ht.1 (mem_range.mpr hk))),
      ite_eq_left hl, ite_eq_left hh] at hw
    exact hab.ne hw
  have ai := mem_range.mpr hi
  have aj := mem_range.mpr hj
  refine tie hn (σ z) (mem_range.mp (ht.1 ai)) (mem_range.mp (ht.1 aj))
    (fun h => hne (ht.2.1 ai aj h)) ?_ ?_ (none i hi hx) (none j hj hy)
  · rw [← (he i ai).1]
    exact mem_map.mpr ⟨z,hzi,rfl⟩
  · rw [← (he j aj).1]
    exact mem_map.mpr ⟨z,hzj,rfl⟩

theorem family_asymmetric (hn : 0 < n) {a b : ℝ} (hab : a < b) :
    ¬(ring hn).WeightedIso (treatment n a b) (treatment n b a) := by
  rintro ⟨σ,τ,ht,he⟩
  let v := vertex (show 3 ≤ 20*n by omega)
  have h0 : (σ (v 0)).val = 2*n ∨ (σ (v 0)).val = 14*n := by
    apply image_tie hn hab σ τ ht he (v 0) (i := 0) (j := 20*n-1)
    · omega
    · omega
    · omega
    · simp [v, ring, cycle]
    · simp [v, ring, cycle, vertex, show 20*n-1+1=20*n by omega]
    · unfold low
      omega
    · unfold low
      omega
  have h6 : (σ (v (6*n))).val = 2*n ∨ (σ (v (6*n))).val = 14*n := by
    apply image_tie hn hab σ τ ht he (v (6*n)) (i := 6*n) (j := 6*n-1)
    · omega
    · omega
    · omega
    · simp [v, ring, cycle]
    · simp [v, ring, cycle, show 6*n-1+1=6*n by omega]
    · unfold low
      omega
    · unfold low
      omega
  have hd : (σ (v 0)).val ≠ (σ (v (6*n))).val := by
    intro h
    have hv := σ.injective (Fin.ext h)
    have heq := congrArg Fin.val hv
    simp [v, vertex, show 6*n < 20*n by omega] at heq
    omega
  let f (i : ℕ) := height n (σ (v i)).val
  have dist (i : ℕ) (hi : i ≤ 6*n) : f i ≤ f 0 + i ∧ f 0 ≤ f i + i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hk : i ∈ (ring hn).edges := mem_range.mpr (by omega)
      have hv : σ (v i) ∈ (ring hn).ends (τ i) := by
        rw [← (he i hk).1]
        exact mem_map.mpr ⟨v i,by simp [ring,cycle,v],rfl⟩
      have hw : σ (v (i+1)) ∈ (ring hn).ends (τ i) := by
        rw [← (he i hk).1]
        exact mem_map.mpr ⟨v (i+1),by simp [ring,cycle,v],rfl⟩
      have h1 : f i ≤ f (i+1)+1 := height_edge hn _ _ _ (mem_range.mp (ht.1 hk)) hv hw
      have h2 : f (i+1) ≤ f i+1 := height_edge hn _ _ _ (mem_range.mp (ht.1 hk)) hw hv
      have := ih (by omega)
      omega
  have h := dist (6*n) le_rfl
  unfold f height at h
  split_ifs at h <;> omega


def marginal (n : ℕ) (a b : ℝ) :=
  let G := ring (Nat.succ_pos n)
  G.edgeProb G.edges (treatment (n+1) a b) (10*(n+1))

def density (n : ℕ) (a b : ℝ) :=
  let G := ring (Nat.succ_pos n)
  G.mean G.edges (treatment (n+1) a b) / (20*((n:ℝ)+1))

theorem admissible_of_signs {B q a : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (ha : B*q < a) (ha' : a < B) (n : ℕ)
    (h1 : marginal n a B < marginal n (B*q) (B*q))
    (h2 : marginal n (B*q) (B*q) < marginal n B a)
    (h3 : density n (B*q) (B*q) < density n a B)
    (h4 : density n (B*q) (B*q) < density n B a) :
    (ring (Nat.succ_pos n)).Admissible B q (treatment (n+1) (B*q) (B*q))
      (treatment (n+1) a B) (treatment (n+1) B a) (10*(n+1)) := by
  have hb := zero_lt_one.trans_le hB
  have hw := mul_pos hb hq
  have hbw := ha.trans ha'
  have hcap : B/(B*q) ≤ 1/q := by field_simp; exact le_rfl
  have hac : a/(B*q) ≤ 1/q := (div_le_div_of_nonneg_right ha'.le hw.le).trans hcap
  have hn := Nat.succ_pos n
  have base : ∀ i ∈ (ring hn).edges, 0 < treatment (n+1) (B*q) (B*q) i := by
    intro i hi
    rw [treatment_entry (mem_range.mp hi),ite_self]
    exact hw
  obtain ⟨xp,xg⟩ := family_levels hn hw ha hbw hac hcap
  obtain ⟨yp,yg⟩ := family_levels hn hw hbw ha hcap hac
  have ht : 10*(n+1) ∈ (ring hn).edges := mem_range.mpr (by omega)
  have hd : 0 < 20*((n:ℝ)+1) := by positivity
  exact ⟨inferInstance,hB,⟨hq,hq'⟩,cycle_connected _,ht,base,xp,yp,xg,yg,
    family_gainList hn _ _ _,family_budget hn hb.le hbw.le hbw.le,
    family_budget hn hb.le ha'.le le_rfl,family_budget hn hb.le le_rfl ha'.le,
    family_poly hn _ _,family_asymmetric hn ha',
    (div_lt_div_iff_of_pos_right hd).mp h3,(div_lt_div_iff_of_pos_right hd).mp h4,
    nonempty_strict _ ht base xg,nonempty_strict _ ht base yg,h1,h2⟩

end MatchingEdgeResponse.Family
