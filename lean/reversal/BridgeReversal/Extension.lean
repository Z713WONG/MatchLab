import BridgeReversal.Deletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PHYS437.BridgeReversal

theorem continuousZ (v : ℝ → Edge → ℝ) (hv : ∀ e, Continuous fun x => v x e)
    (E : List Edge) : Continuous fun x => Z (v x) E := by
  cases E with
  | nil => exact continuous_const
  | cons e es =>
    simp only [partitionDeletion]
    exact (continuousZ v hv es).add ((hv e).mul (continuousZ v hv (es.filter (apart e))))
termination_by E.length
decreasing_by all_goals simp [List.length_filter_le]

noncomputable def perturb (f h : Edge) (x : ℝ) (g : Edge) :=
  if g = f ∨ g = h then (1:ℝ) else x

theorem zZero {w : Edge → ℝ} (E : List Edge) (hw : ∀ g ∈ E, w g = 0) : Z w E = 1 := by
  induction E with
  | nil => simp [Z,matchings,total,mass]
  | cons e E ih =>
    rw [partitionDeletion,hw e (.head _),ih (fun g hg => hw g (.tail _ hg))]
    ring

theorem pathLimit {w : Edge → ℝ} {e f h : Edge} {A : List Edge} {t : ℝ}
    (hf : apart e f = false) (hh : apart e h = false) (hd : apart f h = true)
    (hwf : w f = t) (hwh : w h = t) (hw : ∀ g ∈ A, w g = 0) :
    Z w (f::h::A) = (1+t)*(1+t) ∧ Z w ((f::h::A).filter (apart e)) = 1 := by
  have hfilt (p : Edge → Bool) : ∀ g ∈ A.filter p, w g = 0 :=
    fun g hg => hw g (List.mem_filter.mp hg).1
  constructor
  · rw [partitionDeletion,partitionDeletion,List.filter_cons_of_pos hd,partitionDeletion,
      hwf,hwh,zZero A hw,zZero _ (hfilt _),zZero _ (hfilt _)]
    rw [zZero _ (fun g hg => hfilt _ g (List.mem_filter.mp hg).1)]
    ring
  · simp [hf,hh]; exact zZero _ (hfilt _)

theorem positiveNear {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (h : a 0 < b 0) :
    ∃ x, 0 < x ∧ a x < b x := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (isOpen_lt ha hb) 0 h
  refine ⟨ε/2,by linarith,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < ε/2)]
  linarith

theorem positiveExtension {e f h : Edge} {E : List Edge} {t : ℝ}
    (ht : 1 < t) (hE : E.Nodup) (hf : f ∈ E) (hh : h ∈ E)
    (hef : apart e f = false) (heh : apart e h = false) (hd : apart f h = true) :
    ∃ w : Edge → ℝ, positive w (e::E) ∧
      t * Z (scale t w) (E.filter (apart e)) * Z w E <
      Z (scale t w) E * Z w (E.filter (apart e)) := by
  have hne : h ≠ f := by rintro rfl; simp [apart] at hd
  let A := (E.erase f).erase h
  have he : E.Perm (f::h::A) :=
    (List.perm_cons_erase hf).trans (.cons f (List.perm_cons_erase ((List.mem_erase_of_ne hne).mpr hh)))
  obtain ⟨hf',hn⟩ := List.nodup_cons.mp (he.nodup hE)
  have hh' := (List.nodup_cons.mp hn).1
  let v := perturb f h
  have hz : ∀ g ∈ A, v 0 g = 0 := by
    intro g hg
    have hx : g ≠ f := by rintro rfl; exact hf' (.tail _ hg)
    have hy : g ≠ h := by rintro rfl; exact hh' hg
    simp [v,perturb,hx,hy]
  have hv : ∀ g, Continuous fun x => v x g := by
    intro g
    by_cases hx : g = f ∨ g = h
    · simp [v,perturb,hx,continuous_const]
    · simp [v,perturb,hx]; exact continuous_id
  have hu : ∀ g, Continuous fun x => scale t (v x) g := fun g => continuous_const.mul (hv g)
  let D := E.filter (apart e)
  have h0 := (continuous_const (y:=t)).mul (continuousZ _ hu D)
  have h1 := h0.mul (continuousZ _ hv E)
  have h2 := (continuousZ _ hu E).mul (continuousZ _ hv D)
  have h3 : t * Z (scale t (v 0)) D * Z (v 0) E < Z (scale t (v 0)) E * Z (v 0) D := by
    obtain ⟨a,b⟩ := pathLimit (t:=1) hef heh hd (by simp [v,perturb]) (by simp [v,perturb]) hz
    obtain ⟨c,d⟩ := pathLimit (w:=scale t (v 0)) (A:=A) (t:=t) hef heh hd
      (by simp [v,perturb,scale]) (by simp [v,perturb,scale]) (by
        intro g hg; simp [scale,hz g hg])
    unfold D
    rw [zPerm _ (he.filter (apart e)), zPerm _ he, zPerm _ he,
      zPerm _ (he.filter (apart e)),a,b,c,d]
    nlinarith [sq_pos_of_pos (show 0 < t-1 by linarith)]
  obtain ⟨x,hx,hs⟩ := positiveNear h1 h2 h3
  refine ⟨v x,?_,hs⟩
  intro g _
  unfold v perturb
  split <;> linarith

end PHYS437.BridgeReversal
