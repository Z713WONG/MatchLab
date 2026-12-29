import Rays
noncomputable section
namespace PHYS437.EarlyPhases
open Set

/-- The transposed transfer matrix acts on a pair of column entries. -/
def transfer (q : ℝ) (a : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1+p.2, weight q a*p.1)

def product (q : ℝ) (w : Word) (p : ℝ × ℝ) := w.foldr (transfer q) p

theorem power_action (q : ℝ) (w : Word) (n : ℕ) (p : ℝ × ℝ) :
    product q (List.replicate n w).flatten p = (product q w)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,Function.iterate_succ_apply',← ih]
    exact List.foldr_append

theorem transfer_ray {q x : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (w : Word) : 0 < (product q w (1,x)).1 ∧
    (product q w (1,x)).2 / (product q w (1,x)).1 = ray q w x := by
  induction w with
  | nil => exact ⟨one_pos,div_one _⟩
  | cons a w ih =>
    let p := product q w (1,x)
    have hp : 0 < p.1 := ih.1
    have he : p.2/p.1 = ray q w x := ih.2
    have hy := (ray_mem hq w hx).1
    have hr : p.2 = ray q w x * p.1 := (div_eq_iff hp.ne').mp he
    have hd : 0 < p.1+p.2 := by rw [hr]; exact add_pos_of_pos_of_nonneg hp (mul_nonneg hy hp.le)
    refine ⟨hd,?_⟩
    change weight q a * p.1 / (p.1 + p.2) = weight q a / (1 + ray q w x)
    rw [div_eq_div_iff hd.ne' (show 1+ray q w x ≠ 0 by linarith),hr]
    ring

theorem periodic_eigenvector {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (w : Word) :
    ∃ r : ℝ, 0 < r ∧ product q w (1,boundary q w) = (r,r*boundary q w) := by
  obtain ⟨hx,he⟩ := boundary_spec hq w
  obtain ⟨hp,hr⟩ := transfer_ray hq hx w
  refine ⟨_,hp,Prod.ext rfl ?_⟩
  rw [he] at hr
  exact ((div_eq_iff hp.ne').mp hr).trans (mul_comm _ _)

theorem shifted_edge {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    (w/(1+y))/(1+x+w/(1+y)) = (w/(1+x))/(1+w/(1+x)+y) := by
  have h1 : 0 < 1+y := by linarith
  have h2 : 0 < 1+x := by linarith
  have h3 : 0 < 1+x+w/(1+y) := by linarith [div_nonneg hw h1.le]
  have h4 : 0 < 1+w/(1+x)+y := by linarith [div_nonneg hw h2.le]
  rw [div_eq_div_iff h3.ne' h4.ne']
  field_simp
  ring

end PHYS437.EarlyPhases
