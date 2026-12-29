import Rays

namespace PHYS437.EarlyPhases
open Set
def prec : ℕ := 1000000000000000

theorem prec_pos : 0 < (prec:ℝ) := by norm_num [prec]

structure Box where
  lo : ℕ
  hi : ℕ

namespace Box

def Has (X : Box) (x : ℝ) : Prop := (X.lo:ℝ) ≤ prec*x ∧ (prec:ℝ)*x ≤ X.hi
def nil : Box := ⟨0,0⟩
def one : Box := ⟨prec,prec⟩
def unit : Box := ⟨0,prec⟩
def add (X Y : Box) : Box := ⟨X.lo+Y.lo,X.hi+Y.hi⟩
def ratio (X Y : Box) : Box :=
  ⟨prec*X.lo/(prec+Y.hi),prec*X.hi/(prec+Y.lo)+1⟩
def gap (X Y : Box) : Box :=
  ⟨max (X.lo-Y.hi) (Y.lo-X.hi),max (X.hi-Y.lo) (Y.hi-X.lo)⟩

variable {X Y : Box} {x y : ℝ}

theorem nil_ok : nil.Has 0 := by simp [Has,nil]
theorem one_ok : one.Has 1 := by simp [Has,one]
theorem unit_ok (h : x ∈ Icc (0:ℝ) 1) : unit.Has x := by
  simp only [Has,unit,Nat.cast_zero]
  exact ⟨mul_nonneg prec_pos.le h.1,mul_le_of_le_one_right prec_pos.le h.2⟩

theorem nn (h : X.Has x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg _) h.1) prec_pos

theorem add_ok (hx : X.Has x) (hy : Y.Has y) : (X.add Y).Has (x+y) := by
  simp only [Has,add,Nat.cast_add,mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem ratio_ok (hx : X.Has x) (hy : Y.Has y) : (X.ratio Y).Has (x/(1+y)) := by
  have hp := prec_pos
  have hd : 0 < 1 + y := by linarith [nn hy]
  have hu : 0 < prec + Y.lo := by unfold prec; omega
  let l := prec*X.lo/(prec+Y.hi)
  let u := prec*X.hi/(prec+Y.lo)+1
  have hl : (l:ℝ)*(prec+(Y.hi:ℝ)) ≤ (prec:ℝ)*X.lo := by
    exact_mod_cast Nat.div_mul_le_self (prec*X.lo) (prec+Y.hi)
  have hh : (prec:ℝ)*X.hi < ((prec:ℝ)+Y.lo)*u := by
    exact_mod_cast Nat.lt_mul_div_succ (prec*X.hi) hu
  change (l:ℝ) ≤ (prec:ℝ)*(x/(1+y)) ∧ (prec:ℝ)*(x/(1+y)) ≤ (u:ℝ)
  rw [← mul_div_assoc, le_div_iff₀ hd,div_le_iff₀ hd]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ = (l:ℝ)*(prec+(prec:ℝ)*y) := by ring
      _ ≤ (l:ℝ)*(prec+(Y.hi:ℝ)) := by gcongr; exact hy.2
      _ ≤ (prec:ℝ)*X.lo := hl
      _ ≤ _ := mul_le_mul_of_nonneg_left hx.1 hp.le
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ (prec:ℝ)*X.hi := mul_le_mul_of_nonneg_left hx.2 hp.le
      _ ≤ ((prec:ℝ)+Y.lo)*u := hh.le
      _ ≤ ((prec:ℝ)+(prec:ℝ)*y)*u := by gcongr; exact hy.1
      _ = _ := by ring

theorem gap_ok (hx : X.Has x) (hy : Y.Has y) : (X.gap Y).Has |x-y| := by
  simp only [Has,gap,Nat.cast_max]
  rw [show (prec:ℝ)*|x-y| = |(prec:ℝ)*x-(prec:ℝ)*y| by rw [← mul_sub,abs_mul,abs_of_pos prec_pos]]
  have hl : ∀ a b : ℕ, ∀ c : ℝ, 0 ≤ c → (a:ℝ) - b ≤ c → ((a-b:ℕ):ℝ) ≤ c := by
    intro a b c hc hab
    rcases le_total b a with h|h
    · rwa [Nat.cast_sub h]
    · rwa [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  have hu : ∀ a b : ℕ, (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
    intro a b
    rcases le_total b a with h|h
    · rw [Nat.cast_sub h]
    · exact le_trans (sub_nonpos.mpr (by exact_mod_cast h)) (Nat.cast_nonneg _)
  constructor
  · apply max_le
    · exact hl _ _ _ (abs_nonneg _) (le_trans (sub_le_sub hx.1 hy.2) (le_abs_self _))
    · apply hl _ _ _ (abs_nonneg _)
      rw [abs_sub_comm]
      exact le_trans (sub_le_sub hy.1 hx.2) (le_abs_self _)
  · rw [abs_sub_le_iff]
    exact ⟨le_max_of_le_left ((sub_le_sub hx.2 hy.1).trans (hu _ _)),
           le_max_of_le_right ((sub_le_sub hy.2 hx.1).trans (hu _ _))⟩

end Box
end PHYS437.EarlyPhases
