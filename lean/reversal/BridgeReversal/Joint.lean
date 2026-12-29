import BridgeReversal.JointBase
import BridgeReversal.Minimal

namespace PHYS437.BridgeReversal

def joint (w g : Edge → ℝ) (e : Edge) (E : List Edge) :=
  positive w (e::E) ∧ occupancy (treatment w g) e E < occupancy w e E ∧
  nonemptyProb w (e::E) < nonemptyProb (treatment w g) (e::E) ∧
  mean w (e::E) < mean (treatment w g) (e::E)

theorem zNondecreasing {w g : Edge → ℝ} {E : List Edge}
    (hw : positive w E) (hg : favorable g E) :
    Z w E ≤ Z (treatment w g) E ∧ (E ≠ [] → Z w E < Z (treatment w g) E) := by
  cases E with
  | nil => simp [Z,matchings,total,mass]
  | cons e E =>
    have hw' : positive w E := fun f hf => hw f (.tail _ hf)
    have hg' : favorable g E := fun f hf => hg f (.tail _ hf)
    have hd : positive w (E.filter (apart e)) := fun f hf => hw' f (List.mem_filter.mp hf).1
    have hk : favorable g (E.filter (apart e)) := fun f hf => hg' f (List.mem_filter.mp hf).1
    have hr := (zNondecreasing hw' hg').1
    have hs := (zNondecreasing hd hk).1
    have h1 := hw e (.head _)
    have h2 := hg e (.head _)
    have h3 : w e < treatment w g e := lt_mul_of_one_lt_right h1 h2
    have h4 := mul_lt_mul_of_pos_right h3 (zPositive hd)
    have h5 := mul_le_mul_of_nonneg_left hs (h1.trans h3).le
    rw [partitionDeletion,partitionDeletion]
    constructor <;> intros <;> linarith
termination_by E.length
decreasing_by
  all_goals subst_vars
  all_goals simp [List.length_filter_le]

theorem favorableNonempty {w g : Edge → ℝ} {e : Edge} {E : List Edge}
    (hw : positive w (e::E)) (hg : favorable g (e::E)) :
    nonemptyProb w (e::E) < nonemptyProb (treatment w g) (e::E) := by
  have h := (zNondecreasing hw hg).2 (by simp)
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (zPositive hw) h) _

noncomputable def afterGain (F : Selection → ℝ → ℝ) (g : Edge → ℝ)
    (M : Selection) (x : ℝ) := F M x * weight g M

theorem jointPush {e : Edge} {E : List Edge} {g : Edge → ℝ}
    {F : Selection → ℝ → ℝ} (hs : simple (e::E)) (hg : favorable g (e::E))
    (hc : ∀ M, Continuous (F M))
    (hscl : ∀ x : ℝ, 0 < x → ∃ w : Edge → ℝ, ∃ k : ℝ, positive w (e::E) ∧
      0 < k ∧ ∀ M ∈ pool (e::E), F M x = weight w M * k)
    (h1 : eventPoly (pool (e::E)) (afterGain F g) e 0 * zPoly (pool (e::E)) F 0 <
      eventPoly (pool (e::E)) F e 0 * zPoly (pool (e::E)) (afterGain F g) 0)
    (h2 : meanPoly (pool (e::E)) F 0 * zPoly (pool (e::E)) (afterGain F g) 0 <
      meanPoly (pool (e::E)) (afterGain F g) 0 * zPoly (pool (e::E)) F 0) :
    ∃ w, joint w g e E := by
  obtain ⟨a,b,c⟩ := polynomialSums (S:=pool (e::E)) e hc
  have hc' : ∀ M, Continuous (afterGain F g M) := fun M => (hc M).mul continuous_const
  obtain ⟨a',b',c'⟩ := polynomialSums (S:=pool (e::E)) e hc'
  obtain ⟨x,hx,hp,hm⟩ := selectTwo (b'.mul a) (b.mul a') (c.mul a') (c'.mul a) h1 h2
  obtain ⟨w,k,hw,hk,hscale⟩ := hscl x hx
  have hv : positive (treatment w g) (e::E) :=
    fun f hf => mul_pos (hw f hf) (gainsPos hg f hf)
  obtain ⟨hz,he,hd⟩ := scaledSums hs.1 hscale
  obtain ⟨hz',he',hd'⟩ := scaledSums (F:=afterGain F g) (x:=x) (w:=treatment w g)
    (k:=k) hs.1 (fun M hM => by rw [afterGain,hscale M hM,weightTreatment]; ring)
  change eventPoly (pool (e::E)) (afterGain F g) e x * zPoly (pool (e::E)) F x <
    eventPoly (pool (e::E)) F e x * zPoly (pool (e::E)) (afterGain F g) x at hp
  change meanPoly (pool (e::E)) F x * zPoly (pool (e::E)) (afterGain F g) x <
    meanPoly (pool (e::E)) (afterGain F g) x * zPoly (pool (e::E)) F x at hm
  rw [hz,he,hz',he'] at hp
  rw [hz,hd,hz',hd'] at hm
  refine ⟨w,hw,?_,favorableNonempty hw hg,?_⟩
  · rw [occupancy,occupancy,div_lt_div_iff₀ (zPositive hv) (zPositive hw)]
    apply (mul_lt_mul_iff_left₀ (pow_pos hk 2)).mp
    linarith only [hp]
  · rw [mean,mean,div_lt_div_iff₀ (zPositive hw) (zPositive hv)]
    apply (mul_lt_mul_iff_left₀ (pow_pos hk 2)).mp
    linarith only [hm]

end PHYS437.BridgeReversal
