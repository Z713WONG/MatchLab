import BridgeReversal.Observable
import BridgeReversal.Uniform

namespace PHYS437.BridgeReversal

/-- A state's Boolean flag marks the designated event. -/
structure State where
  marked : Bool
  count : Nat
  weight : ℝ

noncomputable def aggregate : List State → Bath ℝ
  | [] => ⟨0,0,0,0⟩
  | s :: S =>
    let b := aggregate S
    ⟨(if s.marked then s.weight else 0) + b.x,
     (if !s.marked && s.count != 0 then s.weight else 0) + b.y,
     (if s.count = 0 then s.weight else 0) + b.n, (s.count : ℝ)*s.weight+b.d⟩

def legal (S : List State) :=
  ∀ s ∈ S, 0 ≤ s.weight ∧ (s.marked = true → 0 < s.count)

theorem aggregateSpec (S : List State) (h : legal S) :
    sumMass (aggregate S) = (S.map State.weight).sum ∧
    filled (aggregate S) = ((S.filter (fun s => s.count != 0)).map State.weight).sum ∧
    (aggregate S).x = ((S.filter State.marked).map State.weight).sum ∧
    (aggregate S).d = (S.map fun s => (s.count : ℝ)*s.weight).sum := by
  induction S with
  | nil => simp [aggregate,sumMass,filled]
  | cons s S ih =>
    obtain ⟨a,b,c,d⟩ := ih (fun f hf => h f (.tail _ hf))
    obtain ⟨_,hm⟩ := h s (.head _)
    unfold sumMass filled at a
    unfold filled at b
    cases hs : s.marked <;> by_cases hz : s.count = 0 <;>
      simp [sumMass,filled,aggregate,hs,hz,← a,← b,← c,← d] at * <;> grind

noncomputable def states (w : Edge → ℝ) (e : Edge) (M : List (List Edge)) :=
  M.map fun m => State.mk (m.contains e) m.length (mass w m)

theorem statesSpec (w : Edge → ℝ) (e : Edge) (M : List (List Edge)) :
    let b := aggregate (states w e M)
    sumMass b = total w M ∧ b.n = (M.filter (· == [])).length ∧
    b.x = total w (M.filter (fun m => m.contains e)) ∧ b.d = moment w M := by
  induction M with
  | nil => simp [aggregate,states,sumMass,filled,total,moment]
  | cons m M ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [sumMass,filled] at a
    cases m with
    | nil =>
      simp [aggregate,states,sumMass,filled,total,mass,moment] at *
      grind
    | cons f m =>
      by_cases h : e = f ∨ e ∈ m <;>
        simp [aggregate,states,sumMass,filled,total,moment,h] at * <;> grind

theorem emptyOnce (E : List Edge) :
    (matchings E).filter (· == []) = [[]] := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [matchings,List.filter_append,ih,List.filter_map]
    simp [Function.comp_def]

noncomputable def graphBath (w : Edge → ℝ) (e : Edge) (E : List Edge) :=
  aggregate (states w e (matchings (e::E)))

noncomputable def share (w : Edge → ℝ) (e : Edge) (E : List Edge) :=
  occupancy w e E / nonemptyProb w (e::E)

theorem graphObservables {w : Edge → ℝ} {e : Edge} {E : List Edge}
    (hw : positive w (e::E)) :
    let b := graphBath w e E
    sumMass b = Z w (e::E) ∧ b.n = 1 ∧ prob b = occupancy w e E ∧
    active b = nonemptyProb w (e::E) ∧ expected b = mean w (e::E) ∧
    0 < filled b ∧ share w e E = b.x / filled b := by
  let b := graphBath w e E
  obtain ⟨hz,hn,hx,hd⟩ := statesSpec w e (matchings (e::E))
  rw [emptyOnce] at hn
  change sumMass b = Z w (e::E) at hz
  change b.n = _ at hn
  norm_num at hn
  have hp : prob b = occupancy w e E := by rw [prob,hz]; exact congrArg (· / Z w (e::E)) hx
  have h0 := zPositive hw
  have ht : 1 < Z w (e::E) := by
    have he : positive w E := fun g hg => hw g (.tail _ hg)
    have hf : positive w (E.filter (apart e)) := fun g hg => he g (List.mem_filter.mp hg).1
    have hge : ∀ F, positive w F → 1 ≤ Z w F := by
      intro F
      induction F with
      | nil => simp [Z,matchings,total,mass]
      | cons g F ih =>
        intro hw'
        rw [partitionDeletion]
        have hwF : positive w F := fun k hk => hw' k (.tail _ hk)
        have hF : positive w (F.filter (apart g)) := fun k hk => hwF k (List.mem_filter.mp hk).1
        exact (ih hwF).trans (le_add_of_nonneg_right
          (mul_pos (hw' g (.head _)) (zPositive hF)).le)
    rw [partitionDeletion]
    exact (hge E he).trans_lt (lt_add_of_pos_right _ (mul_pos (hw e (.head _)) (zPositive hf)))
  have hfill : filled b = Z w (e::E) - 1 := by unfold sumMass at hz; linarith
  have ha : active b = nonemptyProb w (e::E) := by
    rw [active,hz,hfill,nonemptyProb,sub_div,div_self h0.ne']
  refine ⟨hz,hn,hp,ha,?_,by change 0 < filled b; linarith,?_⟩
  · change expected b = _
    rw [expected,hz]
    exact congrArg (· / Z w (e::E)) hd
  · change share w e E = b.x / filled b
    rw [share,← hp,← ha,active,prob,div_div_div_cancel_right₀ (by linarith : sumMass b ≠ 0)]

end PHYS437.BridgeReversal
