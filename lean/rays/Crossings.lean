import Tests
noncomputable section
namespace PHYS437.EarlyPhases
open Set

abbrev UnitI := Icc (0:ℝ) 1
variable {X : Type} [TopologicalSpace X] {q x : X → ℝ}

theorem wt_cont (h : Continuous q) (a : Bool) : Continuous (fun t => weight (q t) a) := by
  cases a
  · exact h
  · exact continuous_const

theorem ray_cont (hq : Continuous q) (hx : Continuous x)
    (h : ∀ t, q t ∈ UnitI) (g : ∀ t, x t ∈ UnitI) (w : Word) :
    Continuous (fun t => ray (q t) w (x t)) := by
  induction w with
  | nil => exact hx
  | cons a w ih =>
    exact (wt_cont hq a).div (continuous_const.add ih)
      (fun t => ne_of_gt (show (0:ℝ) < 1 + ray (q t) w (x t) by
        linarith [(ray_mem (h t) w (g t)).1]))

theorem bd_cont (w : Word) (hw : w ≠ []) :
    Continuous (fun q : UnitI => boundary q.val w) := by
  let F : UnitI → UnitI := fun q => ⟨boundary q.val w,(boundary_spec q.property w).1⟩
  let A : UnitI × UnitI → ℝ := fun p => ray p.1.val w p.2.val
  have hc : Continuous A :=
    ray_cont (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd) (fun p => p.1.property)
      (fun p => p.2.property) w
  have he : Function.graph F = {p : UnitI × UnitI | A p = p.2.val} := by
    ext p
    change F p.1 = p.2 ↔ ray p.1.val w p.2.val = p.2.val
    constructor
    · intro h
      rw [← h]
      exact (boundary_spec p.1.property w).2
    · intro h
      apply Subtype.ext
      exact ray_unique p.1.property hw (F p.1).property p.2.property
        (boundary_spec p.1.property w).2 h
  have hf : Continuous F := by
    rw [continuous_iff_isClosed_graph, he]
    exact isClosed_eq hc (continuous_subtypeVal.comp continuous_snd)
  exact continuous_subtypeVal.comp hf

def Regular (x : UnitI → ℝ) : Prop := Continuous x ∧ ∀ t, x t ∈ UnitI

theorem reg_ray {x : UnitI → ℝ} (hx : Regular x) (w : Word) :
    Regular (fun t : UnitI => ray t.val w (x t)) :=
  ⟨ray_cont continuous_subtypeVal hx.1 (fun t => t.property) hx.2 w,
    fun t => ray_mem t.property w (hx.2 t)⟩

theorem tv_cont {x y u v : UnitI → ℝ} (hx : Regular x) (hy : Regular y)
    (hu : Regular u) (hv : Regular v) :
    Continuous (fun t => tv (x t) (y t) (u t) (v t)) := by
  have hn : ∀ a b : UnitI → ℝ, Regular a → Regular b → ∀ t, 1+a t+b t ≠ 0 := by
    intro a b ha hb t
    linarith [(ha.2 t).1,(hb.2 t).1]
  have a := (continuous_const (y := (1:ℝ))).add hx.1 |>.add hy.1
  have b := (continuous_const (y := (1:ℝ))).add hu.1 |>.add hv.1
  have d := hn x y hx hy
  have e := hn u v hu hv
  have f := ((hx.1.div a d).sub (hu.1.div b e)).abs
  have g := ((hy.1.div a d).sub (hv.1.div b e)).abs
  have j := (((continuous_const (y := (1:ℝ))).div a d).sub
    ((continuous_const (y := (1:ℝ))).div b e)).abs
  exact ((f.add g).add j).div_const 2

theorem total_cont {r s : UnitI → ℝ} (hr : Regular r) (hs : Regular s)
    (w : Word) {x u : UnitI → ℝ} (hx : Regular x) (hu : Regular u) :
    Continuous (fun t : UnitI => total t.val (r t) (s t) w (x t) (u t)) := by
  induction w generalizing x u with
  | nil => exact continuous_const
  | cons a w ih =>
    exact (tv_cont hx (reg_ray hr (a::w)) hu (reg_ray hs (flip (a::w)))).add
      (ih (reg_ray hx [a]) (reg_ray hu [!a]))

theorem score_cont (w : Word) (hw : w ≠ []) : ContinuousOn (fun q => score q w) UnitI := by
  have h : ∀ u : Word, u ≠ [] → Regular (fun t : UnitI => boundary t.val u) := by
    intro u hu
    exact ⟨bd_cont u hu,fun t => (boundary_spec t.property u).1⟩
  have hf : flip w ≠ [] := by simp [flip,hw]
  rw [continuousOn_iff_continuous_domRestrict]
  exact (total_cont (h w hw) (h (flip w) hf) w (h w.reverse (by simpa))
    (h (flip w).reverse (by simpa))).div_const _

theorem crossing {l u : ℝ} {d e : ℕ} (hd : uniform d ≠ []) (he : uniform e ≠ [])
    (hl : 0 ≤ l) (hu : u ≤ 1) (h : l ≤ u)
    (hs : C e l < C d l ∧ C d u < C e u) :
    ∃ q ∈ Ioo l u, C d q = C e q := by
  have hc : ContinuousOn (fun q => C e q - C d q) (Icc l u) :=
    ((score_cont _ he).sub (score_cont _ hd)).mono (Icc_subset_Icc hl hu)
  obtain ⟨q,hq,hz⟩ := intermediate_value_Icc h hc (show (0:ℝ) ∈ Icc
    (C e l - C d l) (C e u - C d u) from ⟨sub_nonpos.mpr hs.1.le,sub_nonneg.mpr hs.2.le⟩)
  have heq := (sub_eq_zero.mp hz).symm
  refine ⟨q,⟨lt_of_le_of_ne hq.1 ?_,lt_of_le_of_ne hq.2 ?_⟩,heq⟩
  · rintro rfl
    exact hs.1.ne heq.symm
  · rintro rfl
    exact hs.2.ne heq

theorem cross35 :
    ∃ q ∈ Ioo ((97546525900000:ℕ) / (prec:ℝ)) ((97546526000000:ℕ) / (prec:ℝ)), C 3 q = C 5 q :=
  crossing (by decide) (by decide) (by norm_num [prec]) (by norm_num [prec])
    (by norm_num [prec]) signs35

theorem cross57 :
    ∃ q ∈ Ioo ((143626099400000:ℕ) / (prec:ℝ)) ((143626099500000:ℕ) / (prec:ℝ)), C 5 q = C 7 q :=
  crossing (by decide) (by decide) (by norm_num [prec]) (by norm_num [prec])
    (by norm_num [prec]) signs57

theorem cross78 :
    ∃ q ∈ Ioo ((182586542200000:ℕ) / (prec:ℝ)) ((182586542300000:ℕ) / (prec:ℝ)), C 7 q = C 8 q :=
  crossing (by decide) (by decide) (by norm_num [prec]) (by norm_num [prec])
    (by norm_num [prec]) signs78

theorem cross89 :
    ∃ q ∈ Ioo ((182612604800000:ℕ) / (prec:ℝ)) ((182612604900000:ℕ) / (prec:ℝ)), C 8 q = C 9 q :=
  crossing (by decide) (by decide) (by norm_num [prec]) (by norm_num [prec])
    (by norm_num [prec]) signs89

theorem cross79 :
    ∃ q ∈ Ioo ((182597946100000:ℕ) / (prec:ℝ)) ((182597946200000:ℕ) / (prec:ℝ)), C 7 q = C 9 q :=
  crossing (by decide) (by decide) (by norm_num [prec]) (by norm_num [prec])
    (by norm_num [prec]) signs79

end PHYS437.EarlyPhases
