import BridgeReversal.Graph
import BridgeReversal.Signs

namespace PHYS437.BridgeReversal
open Lean.Grind Std
open Lean.Grind.Field.IsOrdered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def positive (w : Edge → R) (E : List Edge) := ∀ e ∈ E, 0 < w e

theorem massPositive {w : Edge → R} {E : List Edge} (h : positive w E) : 0 < mass w E := by
  induction E with
  | nil => rw [mass]; grind
  | cons e E ih =>
    rw [mass]
    exact OrderedRing.mul_pos (h _ (by simp)) (ih fun f hf => h f (by simp [hf]))

theorem zPositive {w : Edge → R} {E : List Edge} (h : positive w E) : 0 < Z w E := by
  have helper : ∀ M : List (List Edge), (∀ m ∈ M, m ∈ matchings E) →
      0 ≤ total w M ∧ ([] ∈ M → 0 < total w M) := by
    intro M
    induction M with
    | nil => simp [total]
    | cons m M ih =>
      intro hm
      have hs := ((matchingSpec _ _).mp (hm m (by simp))).1
      have hp := massPositive (w:=w) (E:=m) (fun f hf => h f (hs.subset hf))
      have ht := (ih (fun f hf => hm f (by simp [hf]))).1
      rw [total]
      grind
  exact (helper _ (fun _ h' => h')).2 ((matchingSpec _ _).mpr ⟨by simp, .nil⟩)

theorem posQuot {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (inv_pos_iff.mpr hb)

theorem quotCancel {a b : R} (hb : 0 < b) : a/b*b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (by grind), Semiring.mul_one]

def odds (p : R) := p / (1 - p)

theorem oddsFrac {a b : R} (ha : 0 < a) (hb : 0 < b) : odds (a/(b+a)) = a/b := by
  have ht : 0 < b+a := by grind
  have hc := quotCancel (a:=a) ht
  have hd : 0 < 1 - a/(b+a) := by
    rw [OrderedAdd.sub_pos_iff, Field.div_eq_mul_inv, mul_inv_lt_iff_lt_mul _ _ ht]
    grind
  rw [odds, equalRatios hd hb]
  grind

theorem deletionOdds {w : Edge → R} {e : Edge} {E : List Edge}
    (he : e ∉ E) (hw : positive w (e::E)) :
    odds (occupancy w e E) = (w e * Z w (E.filter (apart e))) / Z w E := by
  have h : positive w E := fun f hf => hw f (by simp [hf])
  have hd : positive w (E.filter (apart e)) := fun f hf => h f (List.mem_filter.mp hf).1
  rw [occupancy, partitionDeletion, markedDeletion w he]
  exact oddsFrac (OrderedRing.mul_pos (hw _ (by simp)) (zPositive hd)) (zPositive h)

def treatment (w g : Edge → R) (e : Edge) := w e * g e

theorem oddsMultiplier {w g : Edge → R} {e : Edge} {E : List Edge}
    (he : e ∉ E) (hw : positive w (e::E)) (hg : positive g (e::E)) :
    odds (occupancy (treatment w g) e E) / odds (occupancy w e E) =
    (g e * Z w E * Z (treatment w g) (E.filter (apart e))) /
      (Z (treatment w g) E * Z w (E.filter (apart e))) := by
  have hv : positive (treatment w g) (e::E) :=
    fun f hf => OrderedRing.mul_pos (hw f hf) (hg f hf)
  have hp : positive w E := fun f hf => hw f (by simp [hf])
  have h0 := zPositive hp
  have h1 := zPositive (w:=treatment w g) (E:=E) (fun f hf => hv f (by simp [hf]))
  have hd := zPositive (w:=w) (E:=E.filter (apart e)) (fun f hf => hp f (List.mem_filter.mp hf).1)
  have hx := hw e (by simp)
  rw [deletionOdds he hv, deletionOdds he hw,
    equalRatios (posQuot (OrderedRing.mul_pos hx hd) h0) (OrderedRing.mul_pos h1 hd)]
  have a := quotCancel (a:=w e * Z w (E.filter (apart e))) h0
  have b := quotCancel (a:=treatment w g e * Z (treatment w g) (E.filter (apart e))) h1
  conv => lhs; rw [← Semiring.mul_assoc, b]
  rw [treatment]
  grind

def lineWeight (a x b : R) (e : Edge) : R :=
  if e.1 == 0 then a else if e.1 == 1 then x else b

def outerEdges : List Edge := [(0,1),(2,3)]

theorem centerFormula (a x b : R) :
    occupancy (lineWeight a x b) (1,2) outerEdges = x / ((1+a)*(1+b)+x) := by
  rw [occupancy, markedDeletion _ (by decide), partitionDeletion]
  have hd : outerEdges.filter (apart (1,2)) = [] := by rfl
  have hm : matchings outerEdges = [[],[(2,3)],[(0,1)],[(0,1),(2,3)]] := by rfl
  rw [hd]
  unfold Z
  rw [hm]
  simp [matchings, total, mass, lineWeight]
  grind

theorem centerLoss {a b x t : R} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (ht : 1 < t) :
    occupancy (lineWeight (t*a) (t*x) (t*b)) (1,2) outerEdges <
    occupancy (lineWeight a x b) (1,2) outerEdges ↔ 1 < t*a*b := by
  rw [centerFormula, centerFormula, pathLoss ha hb hx ht]

end PHYS437.BridgeReversal
