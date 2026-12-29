import Bounds

namespace PHYS437.EarlyPhases
open Set Box

def wBox (Q : Box) (a : Bool) : Box := if a then one else Q

def rayBox (Q : Box) : Word → Box → Box
  | [], x => x
  | a :: w, x => (wBox Q a).ratio (rayBox Q w x)

def start (Q : Box) (w : Word) : ℕ → Box
  | 0 => unit
  | k+1 => rayBox Q w (start Q w k)

def pairBox (x y u v : Box) : Box :=
  let a := x.add y
  let b := u.add v
  (((x.ratio a).gap (u.ratio b)).add ((y.ratio a).gap (v.ratio b))).add
    ((one.ratio a).gap (one.ratio b))

def totBox (Q r s : Box) : Word → Box → Box → Box
  | [], _, _ => Box.nil
  | a :: w, x, u =>
    (pairBox x (rayBox Q (a::w) r) u (rayBox Q (flip (a::w)) s)).add
      (totBox Q r s w ((wBox Q a).ratio x) ((wBox Q (!a)).ratio u))

def enclose (Q : Box) (w : Word) (k : ℕ) : Box :=
  totBox Q (start Q w k) (start Q (flip w) k) w
    (start Q w.reverse k) (start Q (flip w).reverse k)

variable {Q : Box} {q : ℝ}

theorem wBox_ok (h : Q.Has q) (a : Bool) : (wBox Q a).Has (weight q a) := by
  cases a
  · exact h
  · exact one_ok

theorem rayBox_ok (h : Q.Has q) {X : Box} {x : ℝ} (hx : X.Has x) (w : Word) :
    (rayBox Q w X).Has (ray q w x) := by
  induction w with
  | nil => exact hx
  | cons a w ih => exact ratio_ok (wBox_ok h a) ih

theorem start_ok (h : Q.Has q) (hq : q ∈ Icc (0:ℝ) 1) (w : Word) (k : ℕ) :
    (start Q w k).Has (boundary q w) := by
  have hb := boundary_spec hq w
  induction k with
  | zero => exact unit_ok hb.1
  | succ k ih =>
    rw [← hb.2]
    exact rayBox_ok h ih w

theorem pairBox_ok {X Y U V : Box} {x y u v : ℝ}
    (hx : X.Has x) (hy : Y.Has y) (hu : U.Has u) (hv : V.Has v) :
    (pairBox X Y U V).Has (2*tv x y u v) := by
  rw [tv,add_assoc 1 x y,add_assoc 1 u v,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact add_ok (add_ok (gap_ok (ratio_ok hx (add_ok hx hy)) (ratio_ok hu (add_ok hu hv)))
    (gap_ok (ratio_ok hy (add_ok hx hy)) (ratio_ok hv (add_ok hu hv))))
    (gap_ok (ratio_ok one_ok (add_ok hx hy)) (ratio_ok one_ok (add_ok hu hv)))

theorem totBox_ok (h : Q.Has q) {R S : Box} {r s : ℝ}
    (hr : R.Has r) (hs : S.Has s) (w : Word) {X U : Box} {x u : ℝ}
    (hx : X.Has x) (hu : U.Has u) :
    (totBox Q R S w X U).Has (2 * total q r s w x u) := by
  induction w generalizing X U x u with
  | nil =>
    rw [total,mul_zero]
    exact nil_ok
  | cons a w ih =>
    rw [total,mul_add]
    exact add_ok (pairBox_ok hx (rayBox_ok h hr _) hu (rayBox_ok h hs _))
      (ih (ratio_ok (wBox_ok h a) hx) (ratio_ok (wBox_ok h (!a)) hu))

theorem enclose_ok (h : Q.Has q) (hq : q ∈ Icc (0:ℝ) 1) (w : Word) (k : ℕ)
    (hw : 0 < w.length) :
    (enclose Q w k).Has (2 * score q w * w.length) := by
  have hp : (w.length:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [score,mul_assoc,div_mul_cancel₀ _ hp]
  exact totBox_ok h (start_ok h hq _ _) (start_ok h hq _ _) _
    (start_ok h hq _ _) (start_ok h hq _ _)

def wins (Q : Box) (d e k : ℕ) : Prop :=
  0 < (uniform d).length ∧ 0 < (uniform e).length ∧
  (enclose Q (uniform e) k).hi * (uniform d).length <
    (enclose Q (uniform d) k).lo * (uniform e).length

instance (Q : Box) (d e k : ℕ) : Decidable (wins Q d e k) := by unfold wins; infer_instance

theorem wins_ok (h : Q.Has q) (hq : q ∈ Icc (0:ℝ) 1) {d e k : ℕ}
    (hc : wins Q d e k) : C e q < C d q := by
  obtain ⟨hd,he,ht⟩ := hc
  have a := (enclose_ok h hq _ k hd).1
  have b := (enclose_ok h hq _ k he).2
  have cmp : ((enclose Q (uniform e) k).hi:ℝ) * (uniform d).length <
      ((enclose Q (uniform d) k).lo:ℝ) * (uniform e).length := by exact_mod_cast ht
  have lt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)) cmp
  have l := lt_of_lt_of_le lt (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _))
  have hp : (0:ℝ) < 2 * prec * (uniform d).length * (uniform e).length := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) prec_pos) (by exact_mod_cast hd))
      (by exact_mod_cast he)
  unfold C
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [l]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem sample : wins ⟨182597999000000,182598001000000⟩ 8 7 4 := by decide +kernel

end PHYS437.EarlyPhases
