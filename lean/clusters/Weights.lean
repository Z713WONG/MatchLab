import Clusters
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PHYS437.ShieldingAndClusters
noncomputable section

def fixed (a b d : ℕ) := if d = 1 then a else if d = 2 then b else 100000000
def fixedZ (L : List Sites) (a b : ℕ) : ℕ :=
  (L.map fun s => fixed a b (s.b-s.a) * fixed a b (s.c-s.b) * fixed a b (s.d-s.c)).sum

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem fixed_sums :
    fixedZ cluster 112405393 102269858 = 315278214845349918796025689 ∧
    fixedZ cluster 112405395 102269860 = 315278227415622881865743375 ∧
    fixedZ splitSites 112405393 102269858 = 1704503000627860417700000000 ∧
    fixedZ splitSites 112405395 102269860 = 1704503040137137992500000000 ∧
    fixedZ cluster 100639318 100000000 = 271903192114044403771250616 ∧
    fixedZ cluster 100639320 100000000 = 271903198081694865416384000 ∧
    fixedZ splitSites 100639318 100000000 = 1556834660243834546000000000 ∧
    fixedZ splitSites 100639320 100000000 = 1556834681646029600000000000 := by decide +kernel

def Z (L : List Sites) (f : ℕ → ℝ) : ℝ :=
  (L.map fun s => f (s.b-s.a) * f (s.c-s.b) * f (s.d-s.c)).sum

def monoWeight (j : ℕ → ℝ) (φ : ℝ) (d : ℕ) := Real.exp (φ * j d)

theorem boltzmann (s : Sites) (j : ℕ → ℝ) (φ : ℝ) :
    Real.exp (φ * (j (s.b-s.a) + j (s.c-s.b) + j (s.d-s.c))) =
      monoWeight j φ (s.b-s.a) * monoWeight j φ (s.c-s.b) * monoWeight j φ (s.d-s.c) := by
  simp only [monoWeight, mul_add, Real.exp_add]

theorem zero_Z (L : List Sites) (j : ℕ → ℝ) :
    Z L (monoWeight j 0) = L.length := by
  induction L with
  | nil => simp [Z]
  | cons s L ih =>
    unfold Z at *
    simp [monoWeight] at *
    linarith

def prob (f : ℕ → ℝ) := Z cluster f / (Z cluster f + Z splitSites f)
def odds (f : ℕ → ℝ) := Z cluster f / Z splitSites f
def multiplier (f : ℕ → ℝ) := odds f / (270 / 1550)

theorem uncrowded (j : ℕ → ℝ) :
    prob (monoWeight j 0) = 270/1820 ∧ odds (monoWeight j 0) = 270/1550 := by
  norm_num [prob, odds, zero_Z, exact_counts.2.1, exact_counts.2.2]

private theorem monotone_Z (L : List Sites) {f g : ℕ → ℝ}
    (hf : ∀ d, 0 ≤ f d) (h : ∀ d, f d ≤ g d) : Z L f ≤ Z L g := by
  have hg (d) := (hf d).trans (h d)
  exact List.sum_le_sum fun i _ => mul_le_mul
    (mul_le_mul (h _) (h _) (hf _) (hg _)) (h _) (hf _) (mul_nonneg (hg _) (hg _))

def scaled (a b d : ℕ) := (fixed a b d : ℝ) / 100000000

theorem scaled_Z (L : List Sites) (a b : ℕ) :
    Z L (scaled a b) = (fixedZ L a b : ℝ) / 100000000^3 := by
  induction L with
  | nil => simp [Z, fixedZ]
  | cons s L ih =>
    unfold Z fixedZ at *
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, Nat.cast_mul]
    unfold scaled
    ring

def InBox (j : ℕ → ℝ) (a b c d : ℕ) : Prop :=
  ∀ i, scaled a b i ≤ monoWeight j (1/5) i ∧ monoWeight j (1/5) i ≤ scaled c d i

def H1 (S B : ℕ → ℝ) : Prop :=
  InBox S 112405393 102269858 112405395 102269860 ∧
  InBox B 100639318 100000000 100639320 100000000

private theorem partition_box (L : List Sites) {a b c d : ℕ} {j : ℕ → ℝ}
    (h : InBox j a b c d) :
    (fixedZ L a b : ℝ) / 100000000^3 ≤ Z L (monoWeight j (1/5)) ∧
    Z L (monoWeight j (1/5)) ≤ (fixedZ L c d : ℝ) / 100000000^3 := by
  rw [← scaled_Z, ← scaled_Z]
  exact ⟨monotone_Z L (by intro i; unfold scaled; positivity) (fun i => (h i).1),
    monotone_Z L (fun i => (Real.exp_pos _).le) (fun i => (h i).2)⟩

private theorem bounds (x y p q m n : ℝ)
    (hy : 0 < y) (ht : 0 < x+y)
    (a : p * (x+y) < x) (b : x < q * (x+y))
    (c : m * (270/1550) * y < x) (d : x < n * (270/1550) * y) :
    p < x / (x+y) ∧ x / (x+y) < q ∧
    m < (x/y) / (270/1550) ∧ (x/y) / (270/1550) < n := by
  rw [lt_div_iff₀ ht, div_lt_iff₀ ht, lt_div_iff₀ (by norm_num : (0:ℝ)<270/1550),
    div_lt_iff₀ (by norm_num : (0:ℝ)<270/1550), lt_div_iff₀ hy, div_lt_iff₀ hy]
  exact ⟨a,b,c,d⟩

theorem redistribution (S B : ℕ → ℝ) (h : H1 S B) :
    let f := monoWeight S (1/5)
    let g := monoWeight B (1/5)
    (0.15609522 < prob f ∧ prob f < 0.15609524 ∧
      1.06185230 < multiplier f ∧ multiplier f < 1.06185239) ∧
    (0.14868352 < prob g ∧ prob g < 0.14868353 ∧
      1.00262779 < multiplier g ∧ multiplier g < 1.00262784) := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := fixed_sums
  constructor
  · have C := partition_box cluster h.1
    have U := partition_box splitSites h.1
    rw [a,b] at C
    rw [c,d] at U
    apply bounds <;> linarith only [C.1,C.2,U.1,U.2]
  · have C := partition_box cluster h.2
    have U := partition_box splitSites h.2
    rw [e,f] at C
    rw [g,i] at U
    apply bounds <;> linarith only [C.1,C.2,U.1,U.2]

private theorem boxWitness {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≤ c) (h' : b ≤ d) :
    InBox (fun i => 5 * Real.log (scaled a b i)) a b c d := by
  intro i
  have p : 0 < scaled a b i := by
    unfold scaled fixed
    split
    · positivity
    split <;> positivity
  have m : fixed a b i ≤ fixed c d i := by unfold fixed; split_ifs <;> omega
  unfold monoWeight
  rw [← mul_assoc, show (1:ℝ)/5*5 = 1 by norm_num, one_mul, Real.exp_log p]
  refine ⟨le_rfl,?_⟩
  unfold scaled
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr m) (by norm_num)

theorem H1_consistent : ∃ S B, H1 S B :=
  ⟨_,_,boxWitness (by decide) (by decide) (by decide) (by decide),
    boxWitness (by decide) (by decide) (by decide) (by decide)⟩

end
end PHYS437.ShieldingAndClusters
