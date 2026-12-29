import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/- Pairs -/
namespace PHYS437.HiddenStructure

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Experiment false uses seed a. True uses seed b. -/
def seed (b : Bool) (i : ℕ) : Bool :=
  if b then [false,false,false,false,true,false,true,true,false,false,true,true][i]? |>.getD false
  else [false,false,false,true,true,true,false,true,true,false,true,true][i]? |>.getD false

def payload (b : Bool) (i : ℕ) : Bool := xor (seed b (i / 4)) (i % 2 == 1)

/-- Two copies per half, orientation word 001011. -/
def orient (j : ℕ) : Bool :=
  xor ([false,false,true,false,true,true][j / 4]? |>.getD false) (j % 4 >= 2)

def edge (b : Bool) (n : ℕ) : Bool := xor (orient (n / 48 % 24)) (payload b (n % 48))

def word (b t : Bool) : List Bool := (List.range 1152).map fun i => xor t (edge b i)

def localKey (b : Bool) (r i : ℕ) : ℕ × Bool :=
  ((i+r)/48, xor (payload b i) (payload b ((i+r)%48)))

def outerKey (s : ℕ) (u : Bool) (j : ℕ) : Bool × Bool :=
  (xor u (orient j), xor u (orient ((j+s)%24)))

theorem seedCertificate : ∀ r : Fin 48,
    ((List.range 48).map (localKey false r)).Perm
    ((List.range 48).map (localKey true r)) := by
  decide +kernel

theorem copyCertificate : ∀ s : Fin 24, ∀ u : Bool,
    ((List.range 24).map (outerKey s u)).Perm
    ((List.range 24).map (outerKey s false)) := by
  decide +kernel

theorem periodic (b : Bool) (i : ℕ) : edge b (i+1152) = edge b i := by
  unfold edge
  rw [show (i+1152) / 48 % 24 = i / 48 % 24 by omega,
      show (i+1152) % 48 = i % 48 by omega]

theorem rangeBlocks (f : ℕ → ℤ) (k : ℕ) :
    ((List.range (k*48)).map f).sum =
    ((List.range 48).map fun i => ((List.range k).map fun j => f (j*48+i)).sum).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih]
    simp only [List.sum_range_succ, List.sum_map_add, List.map_map, Function.comp_def]

def pairSum (b : Bool) (d : ℕ) (f : Bool → Bool → ℤ) : ℤ :=
  ((List.range 1152).map fun n => f (edge b n) (edge b (n+d))).sum

def reduced (s : ℕ) (f : Bool → Bool → ℤ) (key : ℕ × Bool) : ℤ :=
  (((List.range 24).map (outerKey ((s+key.1)%24) false)).map
    fun p => f p.1 (xor p.2 key.2)).sum

theorem reducePair (b : Bool) (d : ℕ) (f : Bool → Bool → ℤ) :
    pairSum b d f = (((List.range 48).map (localKey b (d%48))).map (reduced (d/48) f)).sum := by
  unfold pairSum
  rw [rangeBlocks _ 24, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  let s : Fin 24 := ⟨(d/48+(i+d%48)/48)%24, Nat.mod_lt _ (by decide)⟩
  let g : Bool × Bool → ℤ := fun p => f p.1 (xor p.2 (localKey b (d%48) i).2)
  apply Eq.trans _ ((copyCertificate s (payload b i)).map g).sum_eq
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  simp only [Function.comp_def, g, outerKey, localKey, edge]
  rw [show (j*48+i)/48%24 = j by omega, show (j*48+i)%48 = i by omega,
    show (j*48+i+d)/48%24 = (j+s.val)%24 by dsimp [s]; omega,
    show (j*48+i+d)%48 = (i+d%48)%48 by omega]
  cases payload b i <;> cases orient j <;> cases orient ((j+s.val)%24) <;>
    cases payload b ((i+d%48)%48) <;> rfl

theorem allLags (d : ℕ) (t u : Bool) (f : Bool → Bool → ℤ) :
    pairSum false d (fun x y => f (xor t x) (xor u y)) =
    pairSum true d (fun x y => f (xor t x) (xor u y)) := by
  rw [reducePair, reducePair]
  exact ((seedCertificate ⟨d%48, Nat.mod_lt _ (by decide)⟩).map _).sum_eq

end PHYS437.HiddenStructure


/- Transfer -/
namespace PHYS437.HiddenStructure
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Entries are indexed by whether the preceding and final edge were chosen. -/
structure Block (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type} [CommRing R]

def compose (x y : Block R) : Block R :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
local infixr:70 " ◇ " => compose

def tr (x : Block R) := x.a+x.d
def det (x : Block R) := x.a*x.d-x.b*x.c

theorem assoc (x y z : Block R) : (x ◇ y) ◇ z = x ◇ y ◇ z := by
  simp only [compose, Block.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def squareForm (t d : R) (x : Block R) : Block R :=
  ⟨t*x.a-d,t*x.b,t*x.c,t*x.d-d⟩

theorem double (x : Block R) : x ◇ x = squareForm (tr x) (det x) x := by
  simp only [compose, squareForm, tr, det, Block.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def six (x y : Block R) := tr ((x ◇ x) ◇ y ◇ x ◇ (y ◇ y))

theorem swapSix (x y : Block R) (ht : tr x = tr y) (hd : det x = det y) :
    six x y = six y x := by
  have aux (t d : R) :
      tr (squareForm t d x ◇ y ◇ x ◇ squareForm t d y) =
      tr (squareForm t d y ◇ x ◇ y ◇ squareForm t d x) := by
    simp only [tr,compose,squareForm]
    ring
  unfold six
  rw [double x, double y, ht, hd]
  exact aux _ _

theorem pairSwap (x y : Block R) : six (x ◇ y) (y ◇ x) = six (y ◇ x) (x ◇ y) := by
  apply swapSix <;> simp only [tr,det,compose] <;> ring

def transfer (w : Bool → R) : List Bool → Block R
  | [] => ⟨1,0,0,1⟩
  | x::xs => ⟨1,w x,1,0⟩ ◇ transfer w xs

theorem split (w : Bool → R) (a b : List Bool) :
    transfer w (a++b) = transfer w a ◇ transfer w b := by
  induction a with
  | nil => simp [transfer,compose]
  | cons x xs ih => rw [List.cons_append,transfer,ih,transfer,assoc]

def half (b t : Bool) : List Bool := (List.range 96).map fun n => xor t (payload b (n%48))

def layout (b t : Bool) : List Bool :=
  let u := half b t ++ half b (!t)
  let v := half b (!t) ++ half b t
  (u++u)++(v++(u++(v++v)))

theorem actualLayout : ∀ b t, word b t = layout b t := by decide +kernel

theorem forWord (w : Bool → R) (b t : Bool) :
    tr (transfer w (word b t)) =
    six (transfer w (half b t) ◇ transfer w (half b (!t)))
        (transfer w (half b (!t)) ◇ transfer w (half b t)) := by
  rw [actualLayout]
  simp only [layout,split,six]

theorem traceEquality (w : Bool → R) (b : Bool) :
    tr (transfer w (word b false)) = tr (transfer w (word b true)) := by
  rw [forWord,forWord]
  exact pairSwap _ _


end PHYS437.HiddenStructure


/- Legal -/
namespace PHYS437.HiddenStructure

/-- A path mask runs from preceding bit p to final bit q. -/
def valid (p q : Bool) : List Bool → Prop
  | [] => p = q
  | x::xs => (p = false ∨ x = false) ∧ valid x q xs

def masks : ℕ → Bool → Bool → List (List Bool)
  | 0, p, q => if p = q then [[]] else []
  | n+1, p, q => (masks n false q).map (false :: ·) ++
      (if p then [] else (masks n true q).map (true :: ·))

theorem legal (s : List Bool) (n : ℕ) (p q : Bool) :
    s ∈ masks n p q ↔ s.length = n ∧ valid p q s := by
  induction n generalizing s p with
  | zero =>
    cases s <;> cases p <;> cases q <;> simp [masks,valid]
  | succ n ih =>
    cases s with
    | nil => cases p <;> simp [masks]
    | cons x xs => cases x <;> cases p <;> simp [masks, valid, ih]

theorem uniqueMasks (n : ℕ) (p q : Bool) : (masks n p q).Nodup := by
  induction n generalizing p with
  | zero => cases p <;> cases q <;> simp [masks]
  | succ n ih =>
    cases p
    · rw [masks, ite_eq_right (by decide : false ≠ true), List.nodup_append]
      refine ⟨(ih false).map (by intro a b h; exact (List.cons.inj h).2),
        (ih true).map (by intro a b h; exact (List.cons.inj h).2), ?_⟩
      simp
    · simpa only [masks, ite_true,List.append_nil] using
        (ih false).map (f := (false :: ·)) (by intro a b h; exact (List.cons.inj h).2)

theorem finalUnique (s : List Bool) (p p' q q' : Bool)
    (h : valid p q s) (g : valid p' q' s) (hn : s ≠ [] ∨ p=p') : q=q' := by
  induction s generalizing p p' with
  | nil =>
    simp only [valid] at h g
    exact h.symm.trans ((hn.resolve_left (by simp)).trans g)
  | cons x xs ih => exact ih x x h.2 g.2 (.inr rfl)

def cycles (n : ℕ) := masks n false false ++ masks n true true

theorem cycleMembership (s : List Bool) (n : ℕ) :
    s ∈ cycles n ↔ s.length = n ∧ ∃ p, valid p p s := by
  simp only [cycles,List.mem_append,legal,Bool.exists_bool]
  exact and_or_left.symm

theorem uniqueCycles (n : ℕ) (hn : n ≠ 0) : (cycles n).Nodup := by
  rw [cycles,List.nodup_append]
  refine ⟨uniqueMasks .., uniqueMasks .., ?_⟩
  intro a ha b hb e
  subst b
  obtain ⟨hl,ha⟩ := (legal ..).mp ha
  obtain ⟨_,hb⟩ := (legal ..).mp hb
  exact Bool.false_ne_true (finalUnique a _ _ _ _ ha hb (.inl (by intro e; subst a; exact hn hl.symm)))

variable {R : Type} [CommRing R]

def wt (w : Bool → R) : List Bool → List Bool → R
  | x::xs, b::bs => if b then w x * wt w xs bs else wt w xs bs
  | _, _ => 1

def sector (w : Bool → R) (l : List Bool) (p q : Bool) :=
  ((masks l.length p q).map (wt w l)).sum

theorem skip (w : Bool → R) (x : Bool) (xs : List Bool) (q : Bool) :
    sector w (x::xs) true q = sector w xs false q := by
  simp [sector,masks,List.map_map,Function.comp_def,wt]

theorem takeOrSkip (w : Bool → R) (x : Bool) (xs : List Bool) (q : Bool) :
    sector w (x::xs) false q = sector w xs false q + w x * sector w xs true q := by
  simp [sector,masks,List.map_map,Function.comp_def,wt,List.sum_map_mul_left]

theorem sectorTransfer (w : Bool → R) (l : List Bool) :
    transfer w l = ⟨sector w l false false,sector w l false true,
      sector w l true false,sector w l true true⟩ := by
  induction l with
  | nil => simp [sector,transfer,masks,wt]
  | cons x xs ih => simp [transfer,ih,compose,takeOrSkip,skip]

def ensemble (w : Bool → R) (l : List Bool) :=
  ((cycles l.length).map (wt w l)).sum

theorem closedTrace (w : Bool → R) (l : List Bool) :
    ensemble w l = tr (transfer w l) := by
  simp [ensemble,cycles,sectorTransfer,tr,sector]

theorem sameEnsemble (w : Bool → R) (b : Bool) :
    ensemble w (word b false) = ensemble w (word b true) := by
  rw [closedTrace,closedTrace,traceEquality]

end PHYS437.HiddenStructure


/- Counts -/
namespace PHYS437.HiddenStructure
open Polynomial

def price (x : Bool) : ℚ := if x then 1 else 196/1000

theorem gainsAndCaps (x : Bool) : 195/1000 < price x ∧ price x ≤ 1 := by
  cases x <;> decide +kernel

noncomputable def marked (x : Bool) : Polynomial ℚ := C (price x) * X

theorem withSize (l s : List Bool) (hs : s.length = l.length) :
    wt marked l s = C (wt price l s) * X ^ s.count true := by
  induction l generalizing s with
  | nil => cases s <;> simp_all [wt]
  | cons x xs ih =>
    cases s with
    | nil => simp at hs
    | cons y ys =>
      have h := ih ys (Nat.succ.inj hs)
      cases y <;> simp [wt,h,marked,pow_succ]
      ring

def sizeMass (l : List Bool) (k : ℕ) :=
  ((cycles l.length).map fun s => if k = s.count true then wt price l s else 0).sum

theorem coeffMass (l : List Bool) (k : ℕ) :
    (ensemble marked l).coeff k = sizeMass l k := by
  unfold ensemble sizeMass
  generalize hs : cycles l.length = a
  have h : ∀ s ∈ a, s.length = l.length := fun s h =>
    ((cycleMembership s _).mp (hs.symm ▸ h)).1
  clear hs
  induction a with
  | nil => simp
  | cons s a ih =>
    simp only [List.map_cons,List.sum_cons,coeff_add]
    rw [withSize _ _ (h s (by simp)), coeff_C_mul,coeff_X_pow,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    split <;> simp

theorem markedIdentity (b : Bool) :
    ensemble marked (word b false) = ensemble marked (word b true) :=
  sameEnsemble marked b

theorem positive (l : List Bool) : 0 < ensemble price l := by
  have aux (u : List Bool) :
      0 < sector price u false false ∧ 0 ≤ sector price u false true ∧
      0 ≤ sector price u true false ∧ 0 ≤ sector price u true true := by
    induction u with
    | nil => simp [sector,masks,wt]
    | cons x xs ih =>
      have hx : 0 ≤ price x := by cases x <;> decide +kernel
      rw [takeOrSkip,takeOrSkip,skip,skip]
      exact ⟨add_pos_of_pos_of_nonneg ih.1 (mul_nonneg hx ih.2.2.1),
        add_nonneg ih.2.1 (mul_nonneg hx ih.2.2.2), ih.1.le, ih.2.1⟩
  rw [closedTrace,sectorTransfer,tr]
  exact add_pos_of_pos_of_nonneg (aux l).1 (aux l).2.2.2

def law (l : List Bool) (k : ℕ) : ℚ := sizeMass l k / ensemble price l

theorem equalLaws (b : Bool) (k : ℕ) :
    law (word b false) k = law (word b true) k := by
  unfold law
  rw [← coeffMass,← coeffMass,markedIdentity,sameEnsemble]

theorem emptyMass (x : Bool) (xs : List Bool) : sizeMass (x::xs) 0 = 1 := by
  have aux (l : List Bool) :
      (sector marked l false false).coeff 0 = 1 ∧ (sector marked l false true).coeff 0 = 0 := by
    induction l with
    | nil => simp [sector,masks,wt]
    | cons x xs ih => simp [takeOrSkip,marked,ih.1,ih.2]
  rw [← coeffMass,closedTrace,sectorTransfer,tr]
  simp [takeOrSkip,skip,marked,(aux xs).1,(aux xs).2]

end PHYS437.HiddenStructure


/- Symmetry -/
namespace PHYS437.HiddenStructure
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def move (rev : Bool) (s i : ℕ) : ℕ :=
  (if rev then s+1152-i else s+i) % 1152

def detects (b rev : Bool) (s : ℕ) :=
  (List.range 1152).any fun i => edge b (move rev s i) == edge b i

theorem rotations : ∀ b (s : Fin 1152), detects b false s = true := by decide +kernel

theorem reflections : ∀ b (s : Fin 1152), detects b true s = true := by decide +kernel

theorem noRelabeling (b rev : Bool) (s : Fin 1152) :
    ¬∀ i : Fin 1152, edge b (move rev s i) = !(edge b i) := by
  have h : detects b rev s = true := by cases rev; exact rotations ..; exact reflections ..
  obtain ⟨i, hi, h⟩ := List.any_eq_true.mp h
  have hx := eq_of_beq h
  intro hf
  have e := hf ⟨i,List.mem_range.mp hi⟩
  exact (Bool.not_eq_self _).mp (e.symm.trans hx)

theorem balanced : ∀ b t, (word b t).count true = 576 ∧ (word b t).count false = 576 := by
  decide +kernel

end PHYS437.HiddenStructure


/- Finite -/
namespace PHYS437.HiddenStructure
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

def hiNum (base x : Bool) : ℕ := if base then 39 else if x then 1 else 49
def hiDen (base x : Bool) : ℕ := if base then 200 else if x then 1 else 250

def oneBlock : Block ℕ := ⟨1,0,0,1⟩
def stepR (z h : ℕ) (A : Block ℕ) : Block ℕ :=
  ⟨(A.a+A.b)*h,A.a*z,(A.c+A.d)*h,A.c*z⟩
def stepL (z h : ℕ) (A : Block ℕ) : Block ℕ :=
  ⟨h*A.a+z*A.c,h*A.b+z*A.d,h*A.a,h*A.b⟩

def scan (base : Bool) : List Bool → Block ℕ → Block ℕ × List ℕ
 | [], _ => (oneBlock,[])
 | x::xs, P =>
   let z := hiNum base x
   let h := hiDen base x
   let t := scan base xs (stepR z h P)
   (stepL z h t.1, (z*(P.a*t.1.c+P.c*t.1.d))::t.2)

def dist (a b : ℕ) := (a-b)+(b-a)

def localTV : List ℕ → List ℕ → ℕ
 | x::y::xs, a::b::ys =>
   dist x a + dist y b + dist (x+y) (a+b) + localTV (y::xs) (b::ys)
 | _, _ => 0

def wrap (l : List ℕ) := l ++ [l.headD 0]

def stats (b : Bool) : ℕ × ℕ :=
  let x := scan false (word b false) oneBlock
  let y := scan false (word b true) oneBlock
  (x.1.a + x.1.d, localTV (wrap x.2) (wrap y.2))

def gapCheck (x y : ℕ × ℕ) :=
  let d := (x.2*y.1-y.2*x.1)*1000000000000000
  let h := 2304*x.1*y.1
  27684702413*h ≤ d ∧ d ≤ 27684702414*h

theorem finiteDifference : gapCheck (stats false) (stats true) := by
  unfold gapCheck
  decide +kernel

end PHYS437.HiddenStructure


/- Scan -/
namespace PHYS437.HiddenStructure

def cat (x y : Block ℕ) : Block ℕ :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

def traceN (x : Block ℕ) := x.a+x.d
def start (base x : Bool) : Block ℕ := ⟨hiDen base x,hiNum base x,hiDen base x,0⟩
def chosen (base x : Bool) : Block ℕ := ⟨0,hiNum base x,0,0⟩

def matrixN (base : Bool) : List Bool → Block ℕ
  | [] => oneBlock
  | x::xs => cat (start base x) (matrixN base xs)

def markedN (base : Bool) : List Bool → ℕ → Block ℕ
  | [], _ => ⟨0,0,0,0⟩
  | x::xs, 0 => cat (chosen base x) (matrixN base xs)
  | x::xs, k+1 => cat (start base x) (markedN base xs k)

theorem scanZ (base : Bool) (l : List Bool) (P : Block ℕ) :
    (scan base l P).1 = matrixN base l := by
  induction l generalizing P with
  | nil => rfl
  | cons x xs ih => simp [scan,matrixN,ih,stepL,cat,start]

theorem markedPositions (base : Bool) (l : List Bool) (P : Block ℕ) :
    (scan base l P).2 =
    (List.range l.length).map (fun i => traceN (cat P (markedN base l i))) := by
  induction l generalizing P with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [scanZ,ih,List.cons.injEq,Function.comp_def]
    constructor
    · simp only [traceN,markedN,cat,chosen]
      ring
    · apply List.map_congr_left
      intro i _
      simp only [traceN,markedN,cat,start,stepR]
      ring

def raw (base : Bool) : List Bool → List Bool → ℕ
  | x::xs, m::ms => (if m then hiNum base x else hiDen base x) * raw base xs ms
  | _, _ => 1

def allowed (k : Option ℕ) (s : List Bool) : Bool :=
  match k with
  | none => true
  | some i => s[i]?.getD false

def rawSector (base : Bool) (k : Option ℕ) (l : List Bool) (p q : Bool) :=
  ((masks l.length p q).map fun s => if allowed k s then raw base l s else 0).sum

def sectorN (base : Bool) (k : Option ℕ) (l : List Bool) : Block ℕ :=
  ⟨rawSector base k l false false,rawSector base k l false true,
   rawSector base k l true false,rawSector base k l true true⟩

theorem fullN (b : Bool) (l : List Bool) : matrixN b l = sectorN b none l := by
  induction l with
  | nil => simp [matrixN,oneBlock,sectorN,rawSector,masks,allowed,raw]
  | cons x xs ih =>
    rw [matrixN,ih]
    simp [cat,start,sectorN,rawSector,masks,List.map_map,Function.comp_def,
      allowed,raw,List.sum_map_mul_left]

theorem occupiedN (b : Bool) (l : List Bool) (i : ℕ) :
    markedN b l i = sectorN b (some i) l := by
  induction l generalizing i with
  | nil => simp [markedN,sectorN,rawSector,masks,allowed]
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [markedN,fullN]
      simp [cat,chosen,sectorN,rawSector,masks,List.map_map,Function.comp_def,
        allowed,raw,List.sum_map_mul_left]
    | succ i =>
      rw [markedN,ih]
      simp [cat,start,sectorN,rawSector,masks,List.map_map,Function.comp_def,
        allowed,raw,- mul_ite,← mul_ite_zero,List.sum_map_mul_left]
      exact ⟨rfl,rfl,Or.inl rfl,Or.inl rfl⟩

def rawMass (base : Bool) (k : Option ℕ) (l : List Bool) :=
  ((cycles l.length).map fun s => if allowed k s then raw base l s else 0).sum

theorem identified (base : Bool) (l : List Bool) :
    let r := scan base l oneBlock
    traceN r.1 = rawMass base none l ∧
    r.2 = (List.range l.length).map (fun i => rawMass base (some i) l) := by
  simp [scanZ,fullN,markedPositions,occupiedN,traceN,rawMass,cycles,sectorN,
    rawSector,cat,oneBlock]

def factor (b : Bool) (l : List Bool) : ℕ := (l.map (hiDen b)).prod
def weight (base x : Bool) : ℚ := if base then 195/1000 else price x

theorem scaleWeight (b : Bool) (l s : List Bool) (h : l.length = s.length) :
    (raw b l s : ℚ) = factor b l * wt (weight b) l s := by
  induction l generalizing s with
  | nil => cases s <;> simp_all [factor,raw,wt]
  | cons x xs ih =>
    cases s with
    | nil => simp at h
    | cons y ys =>
      have g := ih ys (Nat.succ.inj h)
      have eq : (hiNum b x : ℚ) = hiDen b x * weight b x := by
        cases b <;> cases x <;> decide +kernel
      cases y <;> simp only [raw,wt,ite_true,Bool.false_eq_true,ite_false,
        Nat.cast_mul,g,eq,show factor b (x::xs) = hiDen b x * factor b xs by simp [factor]] <;> ring

end PHYS437.HiddenStructure


/- Strict -/
namespace PHYS437.HiddenStructure

set_option maxRecDepth 15000
set_option maxHeartbeats 15000000

def Z (b t : Bool) := traceN (scan false (word b t) oneBlock).1
def counts (b t : Bool) := (scan false (word b t) oneBlock).2
def baseZ := traceN (scan true (List.replicate 1152 false) oneBlock).1
def baseCounts := (scan true (List.replicate 1152 false) oneBlock).2

def atTwo (l : List ℕ) := l[2]?.getD 0

def increased (b t : Bool) : Prop :=
  10000 * (counts b t).sum * baseZ >
    10000 * baseCounts.sum * Z b t + 1137 * 1152 * Z b t * baseZ ∧
  Z b t * 200^1152 > baseZ * 250^576

theorem baseline : 0 < baseZ ∧
    1252*baseZ < 10000*atTwo baseCounts ∧ 10000*atTwo baseCounts < 1253*baseZ := by
  decide +kernel

theorem finiteSigns : ∀ b : Bool,
    0 < Z b false ∧ Z b false = Z b true ∧
    526 * Z b false < 10000 * atTwo (counts b false) ∧
    10000 * atTwo (counts b false) < 527 * Z b false ∧
    4455 * Z b true < 10000 * atTwo (counts b true) ∧
    10000 * atTwo (counts b true) < 4456 * Z b true ∧
    increased b false ∧ increased b true := by
  unfold increased
  decide +kernel

theorem scaleCases : ∀ b t : Bool, factor false (word b t) = 250^576 := by
  decide +kernel

theorem baselineScale : factor true (List.replicate 1152 false) = 200^1152 := by
  decide +kernel

end PHYS437.HiddenStructure


/- Score -/
namespace PHYS437.HiddenStructure

def partnerNumerator (z x y a b : ℕ) : ℕ :=
  ((x:ℤ)-a).natAbs + ((y:ℤ)-b).natAbs +
  (((z:ℤ)-x-y)-((z:ℤ)-a-b)).natAbs

theorem signedTV (z x y a b : ℕ) :
    partnerNumerator z x y a b = dist x a + dist y b + dist (x+y) (a+b) := by
  unfold partnerNumerator dist
  omega

def labeledTV (z : ℕ) : List ℕ → List ℕ → ℕ
 | x::y::xs, a::b::ys =>
   partnerNumerator z x y a b + labeledTV z (y::xs) (b::ys)
 | _, _ => 0

theorem signedTotal (z : ℕ) (l r : List ℕ) : labeledTV z l r = localTV l r := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases r with
      | nil => rfl
      | cons a as' =>
        cases as' with
        | nil => rfl
        | cons b bs => rw [labeledTV,localTV,signedTV,ih]

def massList (b t : Bool) : List ℕ :=
  (List.range 1152).map fun i => rawMass false (some i) (word b t)

theorem countMeans (b t : Bool) : counts b t = massList b t := by
  simpa only [word,List.length_map,List.length_range,counts,massList] using
    (identified false (word b t)).2

theorem commonTotal (b t : Bool) :
    rawMass false none (word b t) = Z b false := by
  rw [← (identified false (word b t)).1]
  change Z b t = _
  cases t
  · rfl
  · exact (finiteSigns b).2.1.symm

def meanTV (b : Bool) : ℚ :=
  let z := rawMass false none (word b false)
  (labeledTV z (wrap (massList b false)) (wrap (massList b true)) : ℚ) / (2304*z)

theorem fastScore (b : Bool) : meanTV b = (stats b).2 / (2304*(stats b).1 : ℚ) := by
  unfold meanTV
  simp only [signedTotal,← countMeans,commonTotal,counts,Z,stats,traceN]

theorem statsPos (b : Bool) : 0 < (stats b).1 := (finiteSigns b).1

theorem divideGap (x y : ℕ × ℕ) (hx : 0 < x.1) (hy : 0 < y.1) (h : gapCheck x y) :
    27684702413/1000000000000000 ≤ (x.2:ℚ)/(2304*x.1) - (y.2:ℚ)/(2304*y.1) ∧
    (x.2:ℚ)/(2304*x.1) - (y.2:ℚ)/(2304*y.1) ≤ 27684702414/1000000000000000 := by
  have ge : y.2*x.1 ≤ x.2*y.1 := by
    by_contra hn
    have hz := Nat.sub_eq_zero_of_le (le_of_not_ge hn)
    have hh := h.1
    rw [hz,zero_mul] at hh
    exact (not_lt_of_ge hh) (by positivity)
  have lo : (27684702413:ℚ)*(2304*x.1*y.1) ≤
      ((x.2*y.1-y.2*x.1 : ℕ):ℚ)*1000000000000000 := by exact_mod_cast h.1
  have hi : ((x.2*y.1-y.2*x.1 : ℕ):ℚ)*1000000000000000 ≤
      (27684702414:ℚ)*(2304*x.1*y.1) := by exact_mod_cast h.2
  rw [Nat.cast_sub ge] at lo hi
  push_cast at lo hi
  have hx' : (0:ℚ) < x.1 := by exact_mod_cast hx
  have hy' : (0:ℚ) < y.1 := by exact_mod_cast hy
  constructor <;> field_simp <;> linarith

theorem scoreInterval :
    27684702413/1000000000000000 ≤ meanTV false - meanTV true ∧
    meanTV false - meanTV true ≤ 27684702414/1000000000000000 := by
  rw [fastScore,fastScore]
  exact divideGap _ _ (statsPos _) (statsPos _) finiteDifference

def profile (b : Bool) (d : ℕ) (t u : Bool) (f : Bool → Bool → ℤ) :=
  pairSum b d fun x y => f (xor t x) (xor u y)

theorem obstruction : ¬∃ F : (ℕ → Bool → Bool → (Bool → Bool → ℤ) → ℤ) → ℚ,
    ∀ b, F (profile b) = meanTV b := by
  rintro ⟨F,h⟩
  have e : profile false = profile true := by
    funext d t u f
    exact allLags d t u f
  have eq := (h false).symm.trans ((congrArg F e).trans (h true))
  have hl := scoreInterval.1
  rw [eq,sub_self] at hl
  norm_num at hl

end PHYS437.HiddenStructure


/- Observation -/
namespace PHYS437.HiddenStructure

noncomputable section

/-- Three supplied occupancies at offsets 0, 1 and 2 on a chain. -/
structure Window where
  x : ℝ
  y : ℝ
  z : ℝ

def feasible (w : Window) :=
  0 ≤ w.x ∧ 0 ≤ w.y ∧ 0 ≤ w.z ∧ w.x+w.y ≤ 1 ∧ w.y+w.z ≤ 1

def coin (w : Window) := (w.x+(1-w.z))/2

def binaryTV (a b : ℝ) := (|a-b|+|(1-a)-(1-b)|)/2

theorem binaryIdentity (a b : ℝ) : binaryTV a b = |a-b| := by
  unfold binaryTV
  rw [show (1-a)-(1-b) = -(a-b) by ring, abs_neg]
  ring

def partner (a b : Window) :=
  (|a.x-b.x| + |a.y-b.y| + |(1-a.x-a.y)-(1-b.x-b.y)|)/2

def detector (θ : ℝ) (a b : Window) :=
  (1-θ)*partner a b + θ*(|a.x-b.x| + |(a.x-b.x)-(a.z-b.z)|/4)

def tagged (θ : ℝ) (a b : Window) :=
  ((1-θ)*partner a b + θ*binaryTV a.x b.x + θ/2*binaryTV (coin a) (coin b)) / (1+θ/2)

theorem taggedIdentity (θ : ℝ) (a b : Window) :
    tagged θ a b = detector θ a b / (1+θ/2) := by
  simp only [tagged,detector,binaryIdentity]
  rw [show coin a - coin b = ((a.x-b.x)-(a.z-b.z))/2 by unfold coin; ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem partnerIdentity (a b : Window) :
    partner a b = (|a.x-b.x| + |a.y-b.y| + |(a.x-b.x)+(a.y-b.y)|)/2 := by
  unfold partner
  rw [show 1-a.x-a.y-(1-b.x-b.y) = -((a.x-b.x)+(a.y-b.y)) by ring,abs_neg]

def spin (x : Bool) : ℝ := if x then 1 else -1
def leaf (a u f : ℝ) (x : Bool) := (a + u * spin x) * f / (1+4*a)

theorem leafSum (a u h : ℝ) (x : Bool) :
    (a+u*spin x)+(a-u*spin x)+(a+u*h*spin x)+(a-u*h*spin x) = 4*a := by ring

def event (parity x y : Bool) : ℝ := if xor x (xor parity y) then 1 else 0

def leafQuery (a u f : ℝ) (parity x y : Bool) :=
  (leaf a u f x + leaf a u f (!(xor parity y))) / 2

theorem complementaryPair (a u f : ℝ) (parity x y : Bool) :
    binaryTV (leafQuery a u f parity x y) (leafQuery a u f parity (!x) (!y)) =
    |2*u*f/(1+4*a)| * event parity x y := by
  rw [binaryIdentity]
  cases parity <;> cases x <;> cases y <;> norm_num [leafQuery,leaf,spin,event] <;>
    first | ring1 | congr 1; ring1 | rw [← abs_neg (2*u*f/(1+4*a))]; congr 1; ring

end
end PHYS437.HiddenStructure


/- Cells -/
namespace PHYS437.HiddenStructure
noncomputable section

/-- Local matching partition function with forbidden vertices. -/
abbrev Bond := ℕ × ℕ × ℝ

def partition : List Bond → List ℕ → ℝ
  | [], _ => 1
  | (i,j,w)::es, off =>
      partition es off + if i ∈ off ∨ j ∈ off then 0 else w * partition es (i::j::off)

/-- Terminal indices 0,1. Block the unused ends and invert by subtraction. -/
structure Ports where
  none : ℝ
  left : ℝ
  right : ℝ
  both : ℝ

def table (es : List Bond) : Ports :=
  let n := partition es [0,1]
  let a := partition es [1]
  let b := partition es [0]
  ⟨n,a-n,b-n,partition es []-a-b+n⟩

def gadget (e u : ℝ) : List Bond :=
  [(2,3,2),(3,4,1),(3,0,4*e),(4,1,2*e),(2,1,u*e)]

def shortPath (x y : ℝ) : List Bond := [(0,2,2*x),(2,3,1),(3,1,2*y)]

def column (s : ℝ) : List Bond := [(0,2,3*s),(1,2,s^2),(0,3,4),(3,4,1)]

theorem gadgetTable (e u : ℝ) :
    table (gadget e u) = ⟨4,4*e,6*e+2*u*e,4*e^2*(2+u)⟩ := by
  simp [table,partition,gadget,Ports.mk.injEq]
  repeat' first | constructor | ring1

theorem pathTable (x y : ℝ) : table (shortPath x y) = ⟨2,2*x,2*y,4*x*y⟩ := by
  simp [table,partition,shortPath,Ports.mk.injEq]
  repeat' first | constructor | ring1

theorem columnTable (s : ℝ) :
    partition (column s) [] = 6*(1+s+s^2) ∧
    partition (column s) [0] = 2*(1+s^2) ∧
    partition (column s) [1] = 6*(1+s) ∧
    partition (column s) [0,1] = 2 := by
  simp [partition,column]
  repeat' first | constructor | ring1

def reflTable (p : Ports) : Ports := ⟨p.none,p.right,p.left,p.both⟩

def parallel (p q : Ports) : Ports :=
  ⟨p.none*q.none,p.left*q.none+p.none*q.left,p.right*q.none+p.none*q.right,
    p.both*q.none + p.none*q.both + p.left*q.right + p.right*q.left⟩

def reflected (p : Ports) := parallel p (reflTable p)
def direct (w : ℝ) : Ports := ⟨1,0,0,w⟩
def reducedPorts (N U v : ℝ) : Ports := ⟨N,N*U,N*U,N*(U^2+v)⟩

theorem reflectedBond (e u w : ℝ) :
    parallel (direct w) (reflected (table (gadget e u))) =
    reducedPorts 16 (e*(5+u)/2) (w+e^2*(1+u)) := by
  rw [gadgetTable]
  simp only [parallel,reflected,direct,reflTable,reducedPorts,Ports.mk.injEq]
  repeat' first | constructor | ring1

def longBond (e y w : ℝ) :=
  parallel (parallel (direct w) (reflected (table (gadget e 1))))
    (reflected (table (shortPath (y/2) y)))

theorem extendedBond (e y w : ℝ) :
    longBond e y w = reducedPorts 64 (3*e+y/2+y) (w+2*e^2+2*(y/2)*y) := by
  rw [longBond,gadgetTable,pathTable]
  simp only [parallel,reflected,direct,reflTable,reducedPorts,Ports.mk.injEq]
  repeat' first | constructor | ring1

def loss (A J : ℝ) (C : ℕ → ℝ) (d : ℕ) := A - d*(C d - J)
def bound (A J : ℝ) (C : ℕ → ℝ) (d : ℕ) :=
  (d+1:ℝ)*loss A J C d - d*loss A J C (d+1)

theorem curvature (A J : ℝ) (C : ℕ → ℝ) (d : ℕ) :
    bound A J C d - bound A J C (d+1) =
    (d+1:ℝ)*(loss A J C d-2*loss A J C (d+1)+loss A J C (d+2)) := by
  simp only [bound,Nat.cast_add,Nat.cast_one]
  ring

theorem adjacentSign (A J : ℝ) (C : ℕ → ℝ) (d : ℕ) :
    A - bound A J C d = d*(d+1:ℝ)*(C d-C (d+1)) := by
  simp only [bound,loss,Nat.cast_add,Nat.cast_one]
  ring

end
end PHYS437.HiddenStructure

