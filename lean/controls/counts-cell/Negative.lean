import MatchingEdgeResponse

example :
    MatchingEdgeResponse.cells (2 : Int) 3 [false] = [3,2] := by
  have witness : MatchingEdgeResponse.cells (2 : Int) 3 [false] = [2,3] := by decide
  have _excluded : ¬ (MatchingEdgeResponse.cells (2 : Int) 3 [false] = [3,2]) := by decide
  exact witness

#check Nat
