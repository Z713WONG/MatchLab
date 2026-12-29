import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace PHYS437.EarlyPhases
open Set

abbrev Word := List Bool

def weight (q : ℝ) (a : Bool) : ℝ := if a then 1 else q

def ray (q : ℝ) : Word → ℝ → ℝ
  | [], x => x
  | a :: w, x => weight q a / (1 + ray q w x)

theorem wt {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (a : Bool) :
    weight q a ∈ Icc (0:ℝ) 1 := by
  cases a
  · exact h
  · exact ⟨zero_le_one, le_rfl⟩

theorem ray_mem {q x : ℝ} (h : q ∈ Icc (0:ℝ) 1) (w : Word) (hx : x ∈ Icc (0:ℝ) 1) :
    ray q w x ∈ Icc (0:ℝ) 1 := by
  induction w with
  | nil => exact hx
  | cons a w ih =>
    rw [ray]
    have d : 0 < 1 + ray q w x := by linarith [ih.1]
    exact ⟨div_nonneg (wt h a).1 d.le,(div_le_iff₀ d).2 (by linarith [(wt h a).2,ih.1])⟩

theorem ray_exists {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (w : Word) :
    ∃ x ∈ Icc (0:ℝ) 1, ray q w x = x := by
  have hc : ContinuousOn (ray q w) (Icc 0 1) := by
    induction w with
    | nil => exact continuousOn_id
    | cons a w ih =>
      exact continuousOn_const.div (continuousOn_const.add ih)
        (fun x hx => ne_of_gt (show (0:ℝ) < 1 + ray q w x by linarith [(ray_mem h w hx).1]))
  have hp : (0:ℝ) ≤ 1 := zero_le_one
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hp (continuousOn_id.sub hc) (show
    (0:ℝ) ∈ Icc (id 0 - ray q w 0) (id 1 - ray q w 1) from
    ⟨sub_nonpos.mpr (ray_mem h w ⟨le_rfl,hp⟩).1,sub_nonneg.mpr (ray_mem h w ⟨hp,le_rfl⟩).2⟩)
  exact ⟨x,hx,(sub_eq_zero.mp he).symm⟩

theorem ray_shrinks {q x y : ℝ} (h : q ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hn : x ≠ y)
    (w : Word) : |ray q w x - ray q w y| ≤ |x-y| ∧
      (w ≠ [] → |ray q w x - ray q w y| < |x-y|) := by
  induction w with
  | nil => exact ⟨le_rfl, fun hw => (hw rfl).elim⟩
  | cons a w ih =>
    have hx' := (ray_mem h w hx).1
    have hy' := (ray_mem h w hy).1
    have hs : |ray q (a::w) x - ray q (a::w) y| < |x-y| := by
      rw [ray,ray]
      by_cases he : ray q w x = ray q w y
      · rw [he,sub_self,abs_zero]
        exact abs_pos.mpr (sub_ne_zero.mpr hn)
      have hd : 1 < (1 + ray q w x) * (1 + ray q w y) := by
        rcases lt_or_gt_of_ne he with ht|ht <;> nlinarith
      have hp : 0 < 1 + ray q w x := by linarith
      have hq : 0 < 1 + ray q w y := by linarith
      rw [show weight q a / (1 + ray q w x) - weight q a / (1 + ray q w y) =
          weight q a * (ray q w y - ray q w x) / ((1 + ray q w x) * (1 + ray q w y)) by
            field_simp
            ring, abs_div,abs_mul, abs_of_nonneg (wt h a).1,
          abs_of_pos (mul_pos hp hq),abs_sub_comm (ray q w y)]
      apply (div_lt_iff₀ (mul_pos hp hq)).2
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (wt h a).2)
        (lt_of_le_of_lt ih.1 (lt_mul_of_one_lt_right (abs_pos.mpr (sub_ne_zero.mpr hn)) hd))
    exact ⟨hs.le,fun _ => hs⟩

theorem ray_unique {q x y : ℝ} (h : q ∈ Icc (0:ℝ) 1) {w : Word} (hw : w ≠ [])
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ex : ray q w x = x) (ey : ray q w y = y) : x = y := by
  by_contra hn
  have hs := (ray_shrinks h hx hy hn w).2 hw
  rw [ex,ey] at hs
  exact lt_irrefl _ hs

def boundary (q : ℝ) (w : Word) : ℝ :=
  if h : q ∈ Icc (0:ℝ) 1 then (ray_exists h w).choose else 0

theorem boundary_spec {q : ℝ} (h : q ∈ Icc (0:ℝ) 1) (w : Word) :
    boundary q w ∈ Icc (0:ℝ) 1 ∧ ray q w (boundary q w) = boundary q w := by
  rw [boundary,dite_eq_left h]
  exact (ray_exists h w).choose_spec

def tv (x y u v : ℝ) : ℝ :=
  (|x/(1+x+y) - u/(1+u+v)| + |y/(1+x+y) - v/(1+u+v)| +
   |1/(1+x+y) - 1/(1+u+v)|) / 2

def flip (w : Word) : Word := w.map Bool.not

def total (q : ℝ) (r s : ℝ) : Word → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a :: w, x, u =>
    tv x (ray q (a::w) r) u (ray q (flip (a::w)) s) +
      total q r s w (weight q a / (1+x)) (weight q (!a) / (1+u))

def score (q : ℝ) (w : Word) : ℝ :=
  total q (boundary q w) (boundary q (flip w)) w
    (boundary q w.reverse) (boundary q (flip w).reverse) / w.length

def uniform (d : ℕ) : Word :=
  let half := (List.range d).map fun i => decide (i % 2 = 0)
  if d % 2 = 0 then half ++ flip half else half

def C (d : ℕ) (q : ℝ) : ℝ := score q (uniform d)

theorem period_eight :
    uniform 8 = [true,false,true,false,true,false,true,false,
      false,true,false,true,false,true,false,true] ∧
    (uniform 8).rotate 8 = flip (uniform 8) ∧
    (∀ k : Fin 16, k.val ≠ 0 → (uniform 8).rotate k.val ≠ uniform 8) := by decide +kernel

theorem tv_cap {x y u v : ℝ} (hx : x ∈ Icc (0:ℝ) (1/3)) (hy : y ∈ Icc (0:ℝ) (1/3))
    (hu : u ∈ Icc (0:ℝ) (1/3)) (hv : v ∈ Icc (0:ℝ) (1/3)) :
    tv x y u v ≤ 2/5 := by
  have bounds : ∀ a b : ℝ, a ∈ Icc (0:ℝ) (1/3) → b ∈ Icc (0:ℝ) (1/3) →
      0 ≤ a/(1+a+b) ∧ a/(1+a+b) ≤ 1/4 ∧
      0 ≤ b/(1+a+b) ∧ b/(1+a+b) ≤ 1/4 ∧
      3/5 ≤ 1/(1+a+b) ∧ 1/(1+a+b) ≤ 1 ∧
      a/(1+a+b) + b/(1+a+b) + 1/(1+a+b) = 1 := by
    intro a b ha hb
    obtain ⟨ha,ha'⟩ := ha
    obtain ⟨hb,hb'⟩ := hb
    have hp : 0 < 1 + a + b := by linarith
    refine ⟨div_nonneg ha hp.le,(div_le_iff₀ hp).2 (by linarith),
      div_nonneg hb hp.le,(div_le_iff₀ hp).2 (by linarith),
      (le_div_iff₀ hp).2 (by linarith),(div_le_iff₀ hp).2 (by linarith),?_⟩
    rw [← add_div,← add_div,div_eq_iff hp.ne']
    ring
  obtain ⟨a,b,c,d,e,f,g⟩ := bounds x y hx hy
  obtain ⟨i,j,k,l,m,n,o⟩ := bounds u v hu hv
  unfold tv
  rcases le_total (x/(1+x+y)) (u/(1+u+v)) with h|h <;>
    rcases le_total (y/(1+x+y)) (v/(1+u+v)) with p|p <;>
    rcases le_total (1/(1+x+y)) (1/(1+u+v)) with t|t <;>
    simp only [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr p), abs_of_nonneg (sub_nonneg.mpr p),
      abs_of_nonpos (sub_nonpos.mpr t), abs_of_nonneg (sub_nonneg.mpr t)] <;> linarith

end PHYS437.EarlyPhases
