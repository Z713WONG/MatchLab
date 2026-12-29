import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
namespace PHYS437.ExclusionGeometry

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X}

/-- The previous union and the parent may overlap arbitrarily with the other particles. -/
theorem attach_exact {U P C : Set X} (hp : P ⊆ U)
    (hm : MeasurableSet P) (hc : MeasurableSet C) (fu : μ U ≠ ∞) (fc : μ C ≠ ∞) :
    μ.real U + μ.real C - μ.real (U ∪ C) =
      μ.real (P ∩ C) + μ.real ((U ∩ C) \ (P ∩ C)) := by
  rw [measureReal_sdiff (show P ∩ C ⊆ U ∩ C from fun _ hx => ⟨hp hx.1,hx.2⟩) (hm.inter hc)
    (ne_top_of_le_ne_top fc (measure_mono inter_subset_right))]
  linarith [measureReal_union_add_inter hc fu fc]

variable [DecidableEq ι]

/-- Connectivity by the nontrivial-cut criterion. -/
def ConnectedCut (E : ι → ι → Prop) : Prop :=
  ∀ s : Finset ι, s.Nonempty → (∃ i, i ∉ s) → ∃ p ∈ s, ∃ c ∉ s, E p c

abbrev Step (ι : Type) := Finset ι × ι × ι

/-- A rooted spanning tree in reverse insertion order, recording the old vertices. -/
inductive Growth (E : ι → ι → Prop) : Finset ι → List (Step ι) → Prop
  | root (r : ι) : Growth E {r} []
  | attach {s t p c} (prev : Growth E s t) (parent : p ∈ s) (fresh : c ∉ s)
      (edge : E p c) : Growth E (insert c s) ((s,p,c)::t)

theorem ConnectedCut.growth [Fintype ι] [Nonempty ι] {E : ι → ι → Prop}
    (conn : ConnectedCut E) : ∃ t, Growth E Finset.univ t := by
  classical
  let ok (s : Finset ι) := s.Nonempty ∧ ∃ t, Growth E s t
  let candidates := Finset.univ.filter ok
  obtain ⟨r⟩ := ‹Nonempty ι›
  have ne : candidates.Nonempty :=
    ⟨{r}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, [], .root r⟩⟩
  obtain ⟨s, hs, max⟩ := Finset.exists_max_image candidates Finset.card ne
  obtain ⟨hsn, t, ht⟩ : ok s := (Finset.mem_filter.mp hs).2
  by_cases h : ∃ i, i ∉ s
  · obtain ⟨p,hp,c,hc,e⟩ := conn s hsn h
    have h' := max (insert c s) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, _, .attach ht hp hc e⟩)
    rw [Finset.card_insert_of_notMem hc] at h'
    omega
  · have eq : s = Finset.univ := Finset.eq_univ_of_forall fun i => by
      by_contra hi
      exact h ⟨i,hi⟩
    exact ⟨t, eq ▸ ht⟩

def cluster (S : ι → Set X) (s : Finset ι) := ⋃ i ∈ s, S i

def release (μ : Measure X) (S : ι → Set X) (s : Finset ι) :=
  (∑ i ∈ s, μ.real (S i)) - μ.real (cluster S s)

def excess (S : ι → Set X) (e : Step ι) :=
  (cluster S e.1 ∩ S e.2.2) \ (S e.2.1 ∩ S e.2.2)

def overlap (μ : Measure X) (S : ι → Set X) (e : Step ι) :=
  μ.real (S e.2.1 ∩ S e.2.2)

variable {S : ι → Set X} {s : Finset ι} {t : List (Step ι)} {E : ι → ι → Prop}

theorem Growth.tree_exact (g : Growth E s t) (hm : ∀ i, MeasurableSet (S i))
    (hf : ∀ i, μ (S i) ≠ ∞) :
    release μ S s = (t.map (overlap μ S)).sum + (t.map fun e => μ.real (excess S e)).sum := by
  induction g with
  | root => simp [release, cluster]
  | @attach s t p c prev hp hc _ ih =>
    have fin : μ (cluster S s) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.sum_ne_top.mpr fun i _ => hf i) (measure_biUnion_finset_le s S)
    have sub : S p ⊆ cluster S s := fun _ hx => mem_iUnion₂.mpr ⟨p,hp,hx⟩
    have step := attach_exact sub (hm p) (hm c) fin (hf c)
    have ins : cluster S (insert c s) = cluster S s ∪ S c := by
      simp [cluster, union_comm]
    unfold release at ih ⊢
    rw [Finset.sum_insert hc, ins, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    unfold excess overlap at *
    dsimp only at *
    linarith

theorem Growth.weight_bound {b : ℝ} (g : Growth E s t)
    (edgeLower : ∀ p c, E p c → b ≤ μ.real (S p ∩ S c)) :
    ((s.card : ℝ) - 1) * b ≤ (t.map (overlap μ S)).sum := by
  induction g with
  | root => simp
  | @attach s t p c _ _ hc e ih =>
    rw [Finset.card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    change _ ≤ μ.real (S p ∩ S c) + _
    linarith [edgeLower p c e]

omit [DecidableEq ι] in
theorem tree_equality (hf : ∀ i, μ (S i) ≠ ∞) (t : List (Step ι)) :
    0 ≤ (t.map fun e => μ.real (excess S e)).sum ∧
    ((t.map fun e => μ.real (excess S e)).sum = 0 ↔ ∀ e ∈ t, μ (excess S e) = 0) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    have fin : μ (excess S e) ≠ ∞ := ne_top_of_le_ne_top (hf e.2.2)
      (measure_mono fun _ hx => hx.1.2)
    have nn : 0 ≤ μ.real (excess S e) := measureReal_nonneg
    rw [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg nn ih.1, ?_⟩
    rw [add_eq_zero_iff_of_nonneg nn ih.1, measureReal_eq_zero_iff fin, ih.2]
    simp

theorem Growth.tree_bound (g : Growth E s t) (hm : ∀ i, MeasurableSet (S i))
    (hf : ∀ i, μ (S i) ≠ ∞) :
    (t.map (overlap μ S)).sum ≤ release μ S s ∧
      (release μ S s = (t.map (overlap μ S)).sum ↔ ∀ e ∈ t, μ (excess S e) = 0) := by
  rw [g.tree_exact hm hf, add_eq_left]
  exact ⟨le_add_of_nonneg_right (tree_equality hf t).1, (tree_equality hf t).2⟩

theorem ConnectedCut.release_bound [Fintype ι] [Nonempty ι] {b : ℝ} (con : ConnectedCut E)
    (hm : ∀ i, MeasurableSet (S i)) (hf : ∀ i, μ (S i) ≠ ∞)
    (edgeLower : ∀ p c, E p c → b ≤ μ.real (S p ∩ S c)) :
    (Fintype.card ι - (1 : ℝ)) * b ≤ release μ S Finset.univ := by
  obtain ⟨_, g⟩ := con.growth
  exact (g.weight_bound edgeLower).trans (g.tree_bound hm hf).1


/-- Three equal positive-measure regions give three pair intersections but save only two. -/
theorem triple_overcount {A : Set X} (ha : 0 < μ.real A) :
    release μ (fun _ : Fin 3 => A) Finset.univ <
    μ.real (A ∩ A) + μ.real (A ∩ A) + μ.real (A ∩ A) := by
  have h : cluster (fun _ : Fin 3 => A) Finset.univ = A := by
    ext x
    simp [cluster]
  unfold release
  rw [h]
  simp
  linarith

omit [DecidableEq ι] in
theorem separated_release [Fintype ι] {I : ι → Set X}
    (hm : ∀ i, MeasurableSet (I i)) (hf : ∀ i, μ (I i) ≠ ∞)
    (sep : Pairwise fun i j => AEDisjoint μ (I i) (I j))
    (congr : ∀ i, μ.real (I i) = μ.real (S i)) :
    μ.real (cluster I Finset.univ) - μ.real (cluster S Finset.univ) = release μ S Finset.univ := by
  unfold release cluster
  rw [measureReal_biUnion_finset₀ (fun i _ j _ hij => sep hij)
    (fun i _ => (hm i).nullMeasurableSet) (fun i _ => hf i)]
  simp_rw [congr]

end PHYS437.ExclusionGeometry

