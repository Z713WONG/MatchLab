import BridgeReversal.Algebra

namespace PHYS437.BridgeReversal

def rivals : List Edge := [(1,2),(2,3),(0,3)]
def squareBase (e : Edge) : Rat := if e == (0,1) then 1 else 100
def squareGain (e : Edge) : Rat :=
  if e == (0,1) then 2 else if e == (2,3) then 1/2 else 3/2
def squareR := odds (occupancy (treatment squareBase squareGain) (0,1) rivals) /
  odds (occupancy squareBase (0,1) rivals)

/-- The two blue edges touch the marked edge. The opposite edge is red.
    Bits correspond to 12, 23, 03 in that order. -/
def candidate (l r u : Bool) : Rat :=
  (squareGain (0,1) * (if r then squareGain (2,3) else 1)) /
  ((if l then squareGain (1,2) else 1) * (if u then squareGain (0,3) else 1))

theorem squareSimple : simple ((0,1)::rivals) := by unfold simple rivals; decide +kernel

theorem squareObstruction :
    squareR = 350234/769317 ∧ candidate true true true = 4/9 ∧
    candidate true true true < squareR ∧ squareR < 2/3 ∧
    ∀ l r u : Bool, (l && r && u) = false → 2/3 ≤ candidate l r u := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro l r u
    cases l <;> cases r <;> cases u <;> decide +kernel

end PHYS437.BridgeReversal
