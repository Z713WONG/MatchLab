import BridgeReversal.Graph

namespace PHYS437.BridgeReversal

def pathWeights (a x b : Rat) (e : Edge) := if e.1 == 0 then a else if e.1 == 1 then x else b
def line : List Edge := [(0,1),(1,2),(2,3)]
def ends : List Edge := [(0,1),(2,3)]
def doubled : Edge → Rat := pathWeights 2 2 2
def initial : Edge → Rat := pathWeights 2 1 2
def treated (e : Edge) := initial e * pathWeights 2 100 2 e

theorem lineSimple : simple line := by
  unfold simple line
  decide +kernel

theorem lineStates : matchings line =
    [[],[(2,3)],[(1,2)],[(0,1)],[(0,1),(2,3)]] := by rfl

theorem meanCounterexample :
    occupancy initial (0,1) line.tail = 3/5 ∧
    occupancy treated (0,1) line.tail = 4/25 ∧
    nonemptyProb initial line = 9/10 ∧ nonemptyProb treated line = 124/125 ∧
    mean initial line = 13/10 ∧ mean treated line = 28/25 ∧
    mean treated line < mean initial line := by decide +kernel

theorem jointReversal :
    let w := pathWeights 1 1 1
    occupancy doubled (1,2) ends < occupancy w (1,2) ends ∧
    occupancy doubled (1,2) ends = 2/11 ∧ occupancy w (1,2) ends = 1/5 ∧
    nonemptyProb w ((1,2)::ends) < nonemptyProb doubled ((1,2)::ends) ∧
    mean w ((1,2)::ends) < mean doubled ((1,2)::ends) := by decide +kernel

theorem shareExample :
    (2:Rat)/(2+5) < 1/(1+1) ∧ (1:Rat)/(1+1+10) < 2/(2+5+10) := by decide +kernel

end PHYS437.BridgeReversal
