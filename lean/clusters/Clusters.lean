import Mathlib.Data.List.Nodup

namespace PHYS437.ShieldingAndClusters

structure Sites where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

def Legal (s : Sites) : Prop := s.a < s.b ∧ s.b < s.c ∧ s.c < s.d ∧ s.d < 16

def Occupied (s : Sites) (x : ℕ) : Prop :=
  x = s.a ∨ x = s.b ∨ x = s.c ∨ x = s.d

def Edge (s : Sites) (x y : ℕ) : Prop :=
  Occupied s x ∧ Occupied s y ∧ x ≠ y ∧ x ≤ y+3 ∧ y ≤ x+3

inductive Path (s : Sites) : ℕ → Prop
  | start : Path s s.a
  | append {x y} : Path s x → Edge s x y → Path s y

/-- Reachability from the first vertex in the undirected graph. -/
def Connected (s : Sites) : Prop := ∀ x, Occupied s x → Path s x

def shortGaps (s : Sites) : Bool :=
  decide (s.b ≤ s.a+3 ∧ s.c ≤ s.b+3 ∧ s.d ≤ s.c+3)

private theorem cut {s : Sites} {u v : ℕ}
    (h : ∀ y, Occupied s y → y ≤ u ∨ v ≤ y)
    (ha : s.a ≤ u) (hg : u+3 < v) {x} (p : Path s x) : x ≤ u := by
  induction p with
  | start => exact ha
  | @append a b _ e ih =>
    have := h b e.2.1
    have := e.2.2.2.2
    omega

theorem connected_iff {s : Sites} (hs : Legal s) : Connected s ↔ shortGaps s = true := by
  unfold Legal at hs
  simp only [shortGaps, decide_eq_true_eq]
  constructor
  · intro h
    have p := h s.d (Or.inr (Or.inr (Or.inr rfl)))
    refine ⟨?_, ?_, ?_⟩
    · by_contra hg
      have := cut (v := s.b) (u := s.a) (s := s)
        (by unfold Occupied; intros; omega) (by omega) (by omega) p
      omega
    · by_contra hg
      have := cut (v := s.c) (u := s.b) (s := s)
        (by unfold Occupied; intros; omega) (by omega) (by omega) p
      omega
    · by_contra hg
      have := cut (v := s.d) (u := s.c) (s := s)
        (by unfold Occupied; intros; omega) (by omega) (by omega) p
      omega
  · intro g x hx
    have pb : Path s s.b := Path.append .start (by unfold Edge Occupied; omega)
    have pc : Path s s.c := Path.append pb (by unfold Edge Occupied; omega)
    have pd : Path s s.d := Path.append pc (by unfold Edge Occupied; omega)
    rcases hx with rfl | rfl | rfl | rfl
    · exact .start
    · exact pb
    · exact pc
    · exact pd

def configurations : List Sites :=
  (List.range 16).flatMap fun d =>
    (List.range d).flatMap fun c =>
      (List.range c).flatMap fun b =>
        (List.range b).map fun a => ⟨a,b,c,d⟩

theorem complete (s : Sites) : s ∈ configurations ↔ Legal s := by
  cases s
  simp [configurations, Legal, and_assoc, and_comm]

private theorem byCoordinate {n : ℕ} {f : ℕ → List Sites} (π : Sites → ℕ)
    (h : ∀ i, ∀ s ∈ f i, π s = i)
    (inner : ∀ i, (f i).Nodup) : ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => inner i, List.nodup_range.pairwise_of_forall_ne ?_⟩
  intro i _ j _ hij
  exact List.disjoint_left.mpr fun {s} hi hj => hij ((h i s hi).symm.trans (h j s hj))

theorem unique_configurations : configurations.Nodup := by
  apply byCoordinate Sites.d
  · simp only [List.mem_flatMap, List.mem_map]
    rintro i s ⟨_,_,_,_,_,_,rfl⟩
    rfl
  intro d
  apply byCoordinate Sites.c
  · simp only [List.mem_flatMap, List.mem_map]
    rintro i s ⟨_,_,_,_,rfl⟩
    rfl
  intro c
  apply byCoordinate Sites.b
  · simp only [List.mem_map]
    rintro i s ⟨_,_,rfl⟩
    rfl
  intro b
  exact List.nodup_range.map (by intro x y h; exact congrArg Sites.a h)

def cluster := configurations.filter shortGaps
def splitSites := configurations.filter fun s => !shortGaps s

theorem cluster_iff (s : Sites) : s ∈ cluster ↔ Legal s ∧ Connected s := by
  rw [cluster, List.mem_filter, complete]
  exact and_congr_right fun hs => (connected_iff hs).symm

theorem split_iff (s : Sites) : s ∈ splitSites ↔ Legal s ∧ ¬Connected s := by
  rw [splitSites, List.mem_filter, complete]
  exact and_congr_right fun hs => by simp [connected_iff hs]

set_option maxHeartbeats 6000000 in
theorem exact_counts : configurations.length = 1820 ∧ cluster.length = 270 ∧
    splitSites.length = 1550 := by decide +kernel

end PHYS437.ShieldingAndClusters
