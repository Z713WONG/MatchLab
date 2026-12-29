import PoseResponse
import PoseResidual
noncomputable section
namespace PHYS437.PoseCompetition

/-- Both observables directly from the three enumerated sectors. -/
def observe (g : Angle) (m : Table) (a e : ℝ) : ℝ × ℝ :=
  let R := sectors g (mass m a e)
  let z := R.1 + R.2.1 + R.2.2
  (R.1/z,(R.1 + R.2.1)/z)

theorem observe_eq (g : Angle) (m : Table) (a e : ℝ) :
    observe g m a e = (p g m.bath a e, t g m.bath a e) := by
  simp only [observe, enumerate, p, t, Z, mul_add]

theorem reversal_sixty (m n : Table) (h : H1 m.bath n.bath) :
    (observe .sixty n (2/5) 1).1 < (observe .sixty m (2/5) 1).1 ∧
    (observe .sixty m (2/5) 1).2 < (observe .sixty n (2/5) 1).2 := by
  simp only [observe_eq]
  have h1 := (reference_sixty _ _ h).1.2
  exact ⟨by linarith, growth_sixty _ _ h _ _ (by norm_num) zero_lt_one⟩

theorem increase_ninety (m n : Table) (h : H2 m.bath n.bath) :
    (observe .ninety m (2/5) 1).1 < (observe .ninety n (2/5) 1).1 ∧
    (observe .ninety m (2/5) 1).2 < (observe .ninety n (2/5) 1).2 := by
  simp only [observe_eq]
  exact ⟨scan_ninety _ _ h _ (by norm_num),
    growth_ninety _ _ h _ _ (by norm_num) zero_lt_one⟩

/-- A consistency test on rational model data. -/
theorem table_witness :
    (∃ m n : Table, H1 m.bath n.bath) ∧ (∃ m n : Table, H2 m.bath n.bath) := by
  constructor
  · refine ⟨⟨1,0.245124,0.245124,0.058757,0.058757,0.013793,
       13.921669,13.921669,3.249740,3.249740⟩,
       ⟨1.314198,0.497021,0.497021,0.183916,0.183916,0.066759,
       33.978963,33.978963,12.144080,12.144080⟩,?_⟩
    norm_num [H1, Table.bath, B]
  · refine ⟨⟨1,0.245124,0.247562,0.059286,0.061212,0.014322,
       13.921669,13.921669,3.480417,3.480417⟩,
       ⟨1.222933,0.467753,0.455747,0.170785,0.170594,0.062605,
       31.258537,31.258537,11.838448,11.838448⟩,?_⟩
    norm_num [H2, Table.bath, B]

end PHYS437.PoseCompetition
