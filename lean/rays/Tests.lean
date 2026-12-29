import Cells
namespace PHYS437.EarlyPhases
open Set Box

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem narrow {q : ℝ} (h : |q-182598/1000000| ≤ 1/1000000000) :
    C 7 q < C 8 q ∧ C 9 q < C 8 q := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have hm : q ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc : (Box.mk 182597999000000 182598001000000).Has q := by
    norm_num [Has,prec]
    constructor <;> linarith
  exact ⟨wins_ok hc hm sample, wins_ok hc hm (k:=4) (by decide +kernel)⟩

theorem center : 40785079243 / 100000000000 < C 8 (182598/1000000) ∧
    C 8 (182598/1000000) < 40785079244 / 100000000000 := by
  let Q := Box.mk 182598000000000 182598000000000
  have hc : Q.Has (182598/1000000) := by norm_num [Q,Has,prec]
  have hm : (182598/1000000:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hw : 0 < (uniform 8).length := by decide
  have a := enclose_ok hc hm _ 4 hw
  let E := enclose Q (uniform 8) 4
  have hl : 13051225357760000 < E.lo := by decide +kernel
  have hu : E.hi < 13051225358080000 := by decide +kernel
  change (E.lo:ℝ) ≤ prec * (2 * C 8 (182598/1000000) * (uniform 8).length) ∧
      (prec:ℝ) * (2 * C 8 (182598/1000000) * (uniform 8).length) ≤ E.hi at a
  rw [show (uniform 8).length = 16 by decide] at a
  have pl : (13051225357760000:ℝ) < E.lo := by exact_mod_cast hl
  have pu : (E.hi:ℝ) < 13051225358080000 := by exact_mod_cast hu
  norm_num only [prec,Nat.cast_ofNat] at a
  constructor <;> linarith only [a.1,a.2,pl,pu]

theorem endpoint {z d e k : ℕ} (h : wins ⟨z,z⟩ d e k) (hz : z ≤ prec) :
    C e ((z:ℝ)/prec) < C d ((z:ℝ)/prec) := by
  have hp := prec_pos
  have hb : (Box.mk z z).Has ((z:ℝ)/prec) := by
    unfold Has
    rw [mul_div_cancel₀ _ hp.ne']
    exact ⟨le_rfl,le_rfl⟩
  exact wins_ok hb ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_le_one hp).2
    (by exact_mod_cast hz)⟩ h

theorem signs35 :
    C 5 ((97546525900000:ℕ) / (prec:ℝ)) < C 3 ((97546525900000:ℕ) / (prec:ℝ)) ∧
    C 3 ((97546526000000:ℕ) / (prec:ℝ)) < C 5 ((97546526000000:ℕ) / (prec:ℝ)) :=
  ⟨endpoint (k:=10) (by decide +kernel) (by decide +kernel),
   endpoint (k:=10) (by decide +kernel) (by decide +kernel)⟩

theorem signs57 :
    C 7 ((143626099400000:ℕ) / (prec:ℝ)) < C 5 ((143626099400000:ℕ) / (prec:ℝ)) ∧
    C 5 ((143626099500000:ℕ) / (prec:ℝ)) < C 7 ((143626099500000:ℕ) / (prec:ℝ)) :=
  ⟨endpoint (k:=7) (by decide +kernel) (by decide +kernel),
   endpoint (k:=7) (by decide +kernel) (by decide +kernel)⟩

theorem signs78 :
    C 8 ((182586542200000:ℕ) / (prec:ℝ)) < C 7 ((182586542200000:ℕ) / (prec:ℝ)) ∧
    C 7 ((182586542300000:ℕ) / (prec:ℝ)) < C 8 ((182586542300000:ℕ) / (prec:ℝ)) :=
  ⟨endpoint (k:=5) (by decide +kernel) (by decide +kernel),
   endpoint (k:=5) (by decide +kernel) (by decide +kernel)⟩

theorem signs89 :
    C 9 ((182612604800000:ℕ) / (prec:ℝ)) < C 8 ((182612604800000:ℕ) / (prec:ℝ)) ∧
    C 8 ((182612604900000:ℕ) / (prec:ℝ)) < C 9 ((182612604900000:ℕ) / (prec:ℝ)) :=
  ⟨endpoint (k:=4) (by decide +kernel) (by decide +kernel),
   endpoint (k:=4) (by decide +kernel) (by decide +kernel)⟩

theorem signs79 :
    C 9 ((182597946100000:ℕ) / (prec:ℝ)) < C 7 ((182597946100000:ℕ) / (prec:ℝ)) ∧
    C 7 ((182597946200000:ℕ) / (prec:ℝ)) < C 9 ((182597946200000:ℕ) / (prec:ℝ)) :=
  ⟨endpoint (k:=5) (by decide +kernel) (by decide +kernel),
   endpoint (k:=5) (by decide +kernel) (by decide +kernel)⟩

end PHYS437.EarlyPhases
