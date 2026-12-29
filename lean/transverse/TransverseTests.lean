import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section
namespace PHYS437.TransverseTests

def R (a q : ℝ) := Real.sqrt ((1 - a * (1 - q))^2 + 4*a)
def h (a q : ℝ) := (R a q - 1 + a*(1-q))/2
def l (a q : ℝ) := (R a q - 1 - a*(1-q))/2

variable {a q : ℝ}

theorem odds (ha : 0 < a) (hq : 0 < q) :
    0 < h a q ∧ 0 < l a q ∧ R a q = 1 + h a q + l a q ∧
    h a q * (1+l a q) = a ∧ l a q * (1+h a q) = a*q := by
  have hs : (R a q)^2 = (1 - a * (1 - q))^2 + 4*a :=
    Real.sq_sqrt (by positivity)
  have hr : 0 ≤ R a q := Real.sqrt_nonneg _
  unfold h l
  refine ⟨?_, ?_, by ring, ?_, ?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 1-a*(1-q)-R a q by linarith)
      (show 0 ≤ 1-a*(1-q)+R a q by linarith)]
  · by_contra! hn
    nlinarith [mul_pos ha hq, mul_nonneg (show 0 ≤ 1+a*(1-q)-R a q by linarith)
      (show 0 ≤ 1+a*(1-q)+R a q by linarith)]
  · linear_combination hs / 4
  · linear_combination hs / 4

theorem fixedQPartials (ha : 0 < a) (hq : 0 < q) :
    HasDerivAt (fun x => h x q) (h a q * (1+h a q)/(a*R a q)) a ∧
    HasDerivAt (fun x => l x q) (l a q * (1+l a q)/(a*R a q)) a := by
  obtain ⟨hh,hl,he,_,_⟩ := odds ha hq
  have hs : (R a q)^2 = (1 - a * (1 - q))^2 + 4*a :=
    Real.sq_sqrt (by positivity)
  have hr : 0 < R a q := by rw [he]; positivity
  have hp := (hasDerivAt_id' a).mul_const (1-q)
  have hd : HasDerivAt (fun x => R x q)
      ( (2*(1-a*(1-q))*(-(1-q)) + 4)/(2*R a q)) a := by
    convert ((((hp.const_sub 1).pow 2).add ((hasDerivAt_id' a).const_mul 4)).sqrt
      (by dsimp; positivity)) using 1 <;> first | rfl | simp [R]
  constructor
  · convert (((hd.sub_const 1).add hp).div_const 2) using 1 <;> try rfl
    field_simp
    unfold h
    linear_combination hs
  · convert (((hd.sub_const 1).sub hp).div_const 2) using 1 <;> try rfl
    field_simp
    unfold l
    linear_combination hs

theorem fixedAPartials (ha : 0 < a) (hq : 0 < q) :
    HasDerivAt (h a) (-a*h a q/R a q) q ∧
    HasDerivAt (l a) (a*(1+l a q)/R a q) q ∧
    HasDerivAt (fun x => h a x*l a x) (a*h a q/R a q) q := by
  obtain ⟨hh,hl,he,_,_⟩ := odds ha hq
  have hr : 0 < R a q := by rw [he]; positivity
  have hp := ((hasDerivAt_id' q).const_sub 1).const_mul a
  have hd : HasDerivAt (R a) (2*(1-a*(1-q))*a/(2*R a q)) q := by
    convert ((((hp.const_sub 1).pow 2).add_const (4*a)).sqrt
      (by dsimp; positivity)) using 1 <;> first | rfl | simp [R]
  have dh : HasDerivAt (h a) (-a*h a q/R a q) q := by
    convert (((hd.sub_const 1).add hp).div_const 2) using 1 <;> try rfl
    field_simp
    unfold h
    ring
  have dl : HasDerivAt (l a) (a*(1+l a q)/R a q) q := by
    convert (((hd.sub_const 1).sub hp).div_const 2) using 1 <;> try rfl
    field_simp
    unfold l
    ring
  refine ⟨dh, dl, ?_⟩
  convert dh.mul dl using 1
  ring


def occ (x : ℝ) := x/(1+x)
def numerator (x y : ℝ) := 1 - (x+y) - (8+3*(x+y))*(x*y) - (x*y)^2

theorem occupancySlope {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) (hp : 0 < f x) :
    HasDerivAt (fun z => occ (f z)) (d / (1+f x)^2) x := by
  convert hf.div (hf.const_add 1) (by dsimp; positivity) using 1 <;> try rfl
  ring

theorem numeratorSlope {f g : ℝ → ℝ} {x u v : ℝ} (hf : HasDerivAt f u x)
    (hg : HasDerivAt g v x) (hf0 : 0 < f x) (hg0 : 0 < g x)
    (hs : 0 < u+v) (ht : 0 < u*g x + f x*v) :
    ∃ c < 0, HasDerivAt (fun z => numerator (f z) (g z)) c x := by
  let s := hf.add hg
  let t := hf.mul hg
  refine ⟨-((1+3*(f x*g x))*(u+v) + (8+3*(f x+g x)+2*(f x*g x))*(u*g x+f x*v)),
    neg_neg_of_pos (by positivity), ?_⟩
  convert ((s.const_sub 1).sub (((s.const_mul 3).const_add 8).mul t)).sub
    (t.pow 2) using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

theorem decreasingHigh (ha : 0 < a) (hq : 0 < q) :
    ∃ c < 0, HasDerivAt (fun z => numerator (occ (h z q)) (occ (l z q))) c a := by
  obtain ⟨hh,hl,he,_,_⟩ := odds ha hq
  have hr : 0 < R a q := by rw [he]; positivity
  obtain ⟨dh,dl⟩ := fixedQPartials ha hq
  exact numeratorSlope (occupancySlope dh hh) (occupancySlope dl hl)
    (by unfold occ; positivity) (by unfold occ; positivity)
    (by positivity) (by unfold occ; positivity)

theorem decreasingRatio (ha : 0 < a) (hq : 0 < q) (h1 : q < 1) :
    ∃ c < 0, HasDerivAt (fun z => numerator (occ (h a z)) (occ (l a z))) c q := by
  obtain ⟨hh,hl,he,eh,el⟩ := odds ha hq
  have hr : 0 < R a q := by rw [he]; positivity
  have lt : l a q < h a q := by nlinarith
  obtain ⟨dh,dl,_⟩ := fixedAPartials ha hq
  refine numeratorSlope (occupancySlope dh hh) (occupancySlope dl hl)
    (by unfold occ; positivity) (by unfold occ; positivity) ?_ ?_
  · have aux : h a q * (1+l a q) < (1+h a q)^2 := by nlinarith
    field_simp
    nlinarith
  · unfold occ
    field_simp
    simpa only [zero_mul] using mul_pos (mul_pos ha hh) (show 0 < -l a q + (1+h a q) by linarith)

theorem speedSigns (hq : 0 < q) (hb : 1/2 < h 1 q) :
    (∃ c > 0, HasDerivAt (fun x => 2*(h 1 x*l 1 x)/(1+x)) c q) ∧
    (∃ c > 0, HasDerivAt (fun x => (1+x)/(2*(1+(1+x)-h 1 x*l 1 x))) c q) := by
  obtain ⟨hh,hl,he,eh,el⟩ := odds zero_lt_one hq
  have hr : 0 < R 1 q := by rw [he]; positivity
  have hd := (fixedAPartials zero_lt_one hq).2.2
  have aux : 0 < (1+q)*(1*h 1 q/R 1 q) - h 1 q*l 1 q := by
    field_simp
    nlinarith [congrArg (fun t => t*l 1 q) eh]
  have den : 0 < 1+(1+q)-h 1 q*l 1 q := by nlinarith
  have ds := (hasDerivAt_id' q).const_add 1
  constructor
  · refine ⟨_, ?_, (hd.const_mul 2).div ds (by dsimp; positivity)⟩
    exact div_pos (by linarith) (by positivity)
  · refine ⟨_, ?_, ds.div (((ds.const_add 1).sub hd).const_mul 2)
      (by dsimp; positivity)⟩
    exact div_pos (by linarith) (by positivity)

def cubic (x : ℝ) := 4*x^3-17*x^2+11

theorem threshold :
    ∃! x : ℝ, 9/10 < x ∧ x < 91/100 ∧ cubic x = 0 ∧
      0 < 1/x-x ∧ 1/x-x < 1/4 ∧ h 1 (1/x-x) = x := by
  obtain ⟨x,⟨hx,hy⟩,hz⟩ := intermediate_value_Icc' (a:=(9/10:ℝ)) (b:=91/100)
    (by norm_num) (f:=cubic) (by unfold cubic; fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [cubic])
  have hp : 0 < x := by linarith
  have hl : 0 < 1/x-x := by field_simp; nlinarith
  have hu : 1/x-x < 1/4 := by field_simp; nlinarith
  obtain ⟨hh,_,he,eh,el⟩ := odds zero_lt_one hl
  have eq : h 1 (1/x-x) = x := by
    have a1 : h 1 (1/x-x)^2 + (1/x-x)*h 1 (1/x-x) = 1 := by
      nlinarith [congrArg (fun t => t*h 1 (1/x-x)) eh, congrArg (fun t => t*h 1 (1/x-x)) el]
    have a2 : x^2+(1/x-x)*x = 1 := by field_simp; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (h 1 (1/x-x)-x)*(h 1 (1/x-x)+x+(1/x-x))=0 by nlinarith)).resolve_right (by positivity))
  refine ⟨x, ⟨?_,?_,hz,hl,hu,eq⟩, ?_⟩
  · exact lt_of_le_of_ne hx (by intro e; rw [← e] at hz; norm_num [cubic] at hz)
  · exact lt_of_le_of_ne hy (by intro e; rw [e] at hz; norm_num [cubic] at hz)
  · rintro y ⟨h1,h2,h3,_⟩
    have h4 : 4*(y^2+x*y+x^2)-17*(x+y) < 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (y-x)*(4*(y^2+x*y+x^2)-17*(x+y)) = 0 by
      unfold cubic at hz h3; linarith)).resolve_right h4.ne)

theorem rateRatio :
    (2/3 : ℝ)^2 = 4/9 ∧ (3/8 : ℝ) < 4/9 ∧
    2 < Real.log (8/3) / Real.log (3/2) := by
  refine ⟨by norm_num, by norm_num, (lt_div_iff₀ (Real.log_pos (by norm_num))).2 ?_⟩
  have hlog := Real.strictMonoOn_log (a:=((3/2:ℝ)^2)) (b:=8/3)
    (by norm_num [Set.mem_Ioi]) (by norm_num [Set.mem_Ioi]) (by norm_num)
  simpa [Real.log_pow] using hlog


/-- The displayed values are absolute contrasts for each physical label. -/
structure Marks where
  va : ℝ
  vb : ℝ
  vc : ℝ
  vd : ℝ
  ve : ℝ
  vt : ℝ
  ac : ℝ
  bc : ℝ
  ad : ℝ
  de : ℝ
  atEdge : ℝ
  bt : ℝ
  bridge : ℝ

def siteSum (x : Marks) (incoming : ℝ) :=
  ((x.va+x.ac+x.ad+x.atEdge+incoming) + (x.vb+x.bc+x.bt+x.bridge) +
   (x.vc+x.ac+x.bc) + (x.vd+x.ad+x.de) + (x.ve+x.de) + (x.vt+x.atEdge+x.bt))/2

def edgeSum (x : Marks) :=
  (x.va+x.vb+x.vc+x.vd+x.ve+x.vt)/2 +
  x.ac+x.bc+x.ad+x.de+x.atEdge+x.bt+x.bridge

theorem cyclicTotal {ι : Type*} [Fintype ι] (prev : Equiv.Perm ι) (x : ι → Marks) :
    (∑ i, siteSum (x i) (x (prev i)).bridge) = ∑ i, edgeSum (x i) := by
  have aux (i : ι) : siteSum (x i) (x (prev i)).bridge =
      edgeSum (x i) + ((x (prev i)).bridge/2 - (x i).bridge/2) := by
    unfold siteSum edgeSum
    ring
  simp_rw [aux]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp prev (fun i => (x i).bridge/2), sub_self, add_zero]

theorem pendant (x : ℝ) :
    |2*x/3| + |(-2*x/3)/2| + (|x/3| + |-2*x/3 - (-2*x/3)/2| + |-((-2*x/3)/2)|)/2 =
      3*|x|/2 := by
  rw [show -2*x/3 - (-2*x/3)/2 = -(x/3) by ring]
  simp only [abs_neg, abs_div, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos (show (0:ℝ)<3 by norm_num)]
  ring

theorem adjacentDeficits (d A left center right : ℝ) (hd : 1 < d) :
    (d-1)*((A-center)/d-(A-left)/(d-1)) = (d*left-(d-1)*center-A)/d ∧
    (d+1)*((A-center)/d-(A-right)/(d+1)) = (A-((d+1)*center-d*right))/d := by
  have p : 0 < d-1 := by linarith
  have p' : 0 < d := by linarith
  constructor <;> field_simp <;> ring

theorem cyclicMargin {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (g : ι → ℕ) (d : ℕ) (u D : ℕ → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hu : ∀ i, 0 ≤ u i) (hd : D d = 0)
    (hp : ∀ i, g i ≠ d → 2*K*(u (g i)+u d) < D (g i))
    (hn : ∃ i, g i ≠ d) :
    (∑ i, if g i = g (next i) then 0 else K*(u (g i)+u (g (next i)))) <
      ∑ i, D (g i) := by
  let c (n : ℕ) := if n = d then 0 else K*(u n + u d)
  calc
    _ ≤ ∑ i, (c (g i) + c (g (next i))) := by
      apply Finset.sum_le_sum
      intro i _
      unfold c
      by_cases hi : g i = d
      · by_cases hj : g (next i) = d
        · simp [hi,hj]
        · simp [hi,hj,Ne.symm hj,add_comm]
      · by_cases hj : g (next i) = d
        · simp [hi,hj]
        · simp only [ite_eq_right hi,ite_eq_right hj]
          split <;> nlinarith [mul_nonneg hk (hu (g i)), mul_nonneg hk (hu (g (next i))),
            mul_nonneg hk (hu d)]
    _ = ∑ i, 2*c (g i) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp next (fun i => c (g i))]
      simp_rw [two_mul]
      rw [Finset.sum_add_distrib]
    _ < _ := by
      apply Finset.sum_lt_sum
      · intro i _
        unfold c
        split
        · rename_i eq; rw [eq,hd,mul_zero]
        · rename_i neq; linarith [hp i neq]
      · obtain ⟨i,hi⟩ := hn
        refine ⟨i,Finset.mem_univ _,?_⟩
        unfold c
        rw [ite_eq_right hi]
        linarith [hp i hi]


structure Costs where
  mm : ℝ
  mz : ℝ
  mp : ℝ
  zm : ℝ
  zz : ℝ
  zp : ℝ
  pm : ℝ
  pz : ℝ
  pp : ℝ

structure Seven where
  pair : ℝ
  forward : ℝ
  reverse : ℝ
  loops : ℝ
  left : ℝ
  right : ℝ
  short : ℝ

def tests (w : Costs) : Seven :=
  let a := w.mm - w.zz
  let b := (w.mz+w.zm)/2 - w.zz
  let c := w.pp - w.zz
  let d := (w.zp+w.pz)/2 - w.zz
  ⟨(w.mp+w.pm)/2-w.zz, (w.mz+w.zp+w.pm)/3-w.zz, (w.mp+w.pz+w.zm)/3-w.zz,
    (a+c)/2, (a+2*d)/3, (2*b+c)/3, (b+d)/2⟩

def slack (w : Costs) (z m : ℝ) : Prop :=
  m ≤ w.mm-w.zz-z ∧ m ≤ (w.mz+w.zm)/2-w.zz-z/2 ∧
  m ≤ w.pp-w.zz+z ∧ m ≤ (w.zp+w.pz)/2-w.zz+z/2 ∧
  m ≤ (w.mp+w.pm)/2-w.zz ∧ m ≤ (w.mz+w.zp+w.pm)/3-w.zz ∧
  m ≤ (w.mp+w.pz+w.zm)/3-w.zz

def clears (t : Seven) (m : ℝ) : Prop :=
  m ≤ t.pair ∧ m ≤ t.forward ∧ m ≤ t.reverse ∧ m ≤ t.loops ∧
  m ≤ t.left ∧ m ≤ t.right ∧ m ≤ t.short

theorem sevenIff (w : Costs) (m : ℝ) :
    (∃ z, slack w z m) ↔ clears (tests w) m := by
  simp only [slack, clears, tests]
  constructor
  · rintro ⟨z,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨h5,h6,h7,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    let z := max (m-w.pp+w.zz) (2*m-w.zp-w.pz+2*w.zz)
    have a : m-w.pp+w.zz ≤ z := le_max_left _ _
    have b : 2*m-w.zp-w.pz+2*w.zz ≤ z := le_max_right _ _
    have c : z ≤ w.mm-w.zz-m := max_le (by linarith) (by linarith)
    have d : z ≤ w.mz+w.zm-2*w.zz-2*m := max_le (by linarith) (by linarith)
    exact ⟨z, by linarith,by linarith,by linarith,by linarith,h1,h2,h3⟩

theorem commonScale (u k y : ℝ) (hk : 0 < k) :
    u*y-k*y^2/2 ≤ u^2/(2*k) ∧ u*(u/k)-k*(u/k)^2/2 = u^2/(2*k) := by
  constructor
  · field_simp
    nlinarith [sq_nonneg (u-k*y)]
  · field_simp
    ring

def limitA (r k : ℝ) : Costs :=
  ⟨0, r⁻¹^2-r⁻¹/k, r⁻¹^2-1, 1-r⁻¹/k, 0, 1-r/k, r^2-1, r^2-r/k, 0⟩
def limitB (r k : ℝ) : Costs :=
  ⟨r⁻¹^2,k/r,1,k/r,1,k*r,1,k*r,r^2⟩

theorem limitingTests :
    tests (limitA (2/3) (13/12)) =
      ⟨25/72,25/108,25/108,0,25/351,25/156,25/144⟩ ∧
    tests (limitB (2/3) (13/12)) =
      ⟨0,25/216,25/216,25/72,25/108,25/108,25/144⟩ := by
  norm_num [tests,limitA,limitB]


inductive Offset | minus | zero | plus
open Offset

def cost (w : Costs) : Offset → Offset → ℝ
  | minus, minus => w.mm
  | minus, zero => w.mz
  | minus, plus => w.mp
  | zero, minus => w.zm
  | zero, zero => w.zz
  | zero, plus => w.zp
  | plus, minus => w.pm
  | plus, zero => w.pz
  | plus, plus => w.pp

def tilt (z : ℝ) : Offset → ℝ
  | minus => -z
  | zero => 0
  | plus => z

def penalty (m : ℝ) : Offset → Offset → ℝ
  | zero, zero => 0
  | _, _ => m

theorem closedWalk {ι : Type*} [Fintype ι] (next : Equiv.Perm ι) (g : ι → Offset)
    (w : Costs) (z m : ℝ) (hs : slack w z m) :
    (∑ i, penalty m (g i) (g (next i))) ≤
    ∑ i, (cost w (g i) (g (next i)) - w.zz + tilt z (g i)) := by
  obtain ⟨a,b,c,d,e,f,hx⟩ := hs
  let v : Offset → ℝ
    | zero => 0
    | minus => min (w.zm-w.zz-m) (w.zp+w.pm-2*w.zz+z-2*m)
    | plus => min (w.zp-w.zz-m) (w.zm+w.mp-2*w.zz-z-2*m)
  have step (x y : Offset) :
      penalty m x y + (v y - v x) ≤ cost w x y - w.zz + tilt z x := by
    cases x <;> cases y <;> simp only [v,penalty,cost,tilt,min_def] <;>
      first | linarith | split_ifs <;> linarith
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step (g i) (g (next i)))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp next (fun i => v (g i)), sub_self, add_zero] at H
  exact H

theorem nextOrder (t : ℝ) :
    (∃ z, slack { limitB (2/3) (13/12) with mp := 1+t, pm := 1+t } z 0) ↔ 0 ≤ t := by
  rw [sevenIff]
  norm_num [clears, tests, limitB]
  intro h1
  constructor <;> linarith

theorem thresholdSlope :
    ∃ x : ℝ, 9/10 < x ∧ x < 91/100 ∧ cubic x = 0 ∧
      let Q := 1/x-x
      0 < Q ∧ Q < 1/4 ∧ numerator (occ (h 1 Q)) (occ (l 1 Q)) = 0 ∧
      ∃ c < 0, HasDerivAt (fun z => numerator (occ (h 1 z)) (occ (l 1 z))) c Q := by
  obtain ⟨x,⟨h1,h2,h3,h4,h5,h6⟩,_⟩ := threshold
  refine ⟨x,h1,h2,h3,h4,h5,?_,decreasingRatio zero_lt_one h4 (by linarith)⟩
  have hx : 0 < x := by linarith
  have eq := (odds zero_lt_one h4).2.2.2.1
  rw [h6] at eq
  have he : occ (l 1 (1/x-x)) = 1-x := by
    have hl := (odds zero_lt_one h4).2.1
    unfold occ
    apply (div_eq_iff (by positivity)).2
    linarith
  rw [h6,he]
  unfold numerator occ
  field_simp
  unfold cubic at h3
  linear_combination -x*h3

end PHYS437.TransverseTests

