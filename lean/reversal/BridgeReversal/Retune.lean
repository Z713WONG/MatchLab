import BridgeReversal.Range
import Mathlib.Topology.Order.IntermediateValue

namespace PHYS437.BridgeReversal

noncomputable def response (w g : Edge → ℝ) (e : Edge) (E : List Edge) :=
  odds (occupancy (treatment w g) e E) / odds (occupancy w e E)

theorem zAgree {w u : Edge → ℝ} {E : List Edge} (h : ∀ g ∈ E, w g = u g) : Z w E = Z u E := by
  have he : ∀ m : List Edge, m ⊆ E → mass w m = mass u m := by
    intro m
    induction m with
    | nil => intro _; rfl
    | cons f m ih =>
      intro hm
      rw [mass,mass,h f (hm (.head _)),ih (fun _ hg => hm (.tail _ hg))]
  have hh : ∀ M : List (List Edge), (∀ m ∈ M, m ⊆ E) → total w M = total u M := by
    intro M
    induction M with
    | nil => intro _; rfl
    | cons f M ih =>
      intro hm
      rw [total,total,he f (hm _ (.head _)),ih (fun m hf => hm m (.tail _ hf))]
  exact hh _ (fun m hm => ((matchingSpec m E).mp hm).1.subset)

theorem retune {w g : Edge → ℝ} {e : Edge} {E : List Edge} {p : ℝ}
    (hs : (e::E).Nodup) (hw : positive w (e::E)) (hg : positive g (e::E))
    (hp : 0 < p) (hp' : p < 1) :
    ∃ u, positive u (e::E) ∧ occupancy u e E = p ∧ response u g e E = response w g e E := by
  have he := (List.nodup_cons.mp hs).1
  let D := E.filter (apart e)
  let x := p * Z w E / ((1-p) * Z w D)
  let u (f : Edge) := if f = e then x else w f
  have hz := zPositive (E:=E) (w:=w) (fun f hf => hw f (.tail _ hf))
  have hd := zPositive (E:=D) (w:=w) (fun f hf => hw f (.tail _ (List.mem_filter.mp hf).1))
  have hx := sub_pos.mpr hp'
  have hu : positive u (e::E) := by
    intro f hf
    unfold u
    split
    · exact div_pos (mul_pos hp hz) (mul_pos hx hd)
    · exact hw _ hf
  have ha : ∀ f ∈ E, u f = w f := by
    intro f hf
    have hn : f ≠ e := by rintro rfl; exact he hf
    simp [u,hn]
  have hb : ∀ f ∈ E, treatment u g f = treatment w g f :=
    fun f hf => by rw [treatment,treatment,ha f hf]
  have hc := zAgree (w:=u) (u:=w) (E:=D) (fun f hf => ha f (List.mem_filter.mp hf).1)
  have hd' := zAgree (w:=treatment u g) (u:=treatment w g) (E:=D)
    (fun f hf => hb f (List.mem_filter.mp hf).1)
  refine ⟨u,hu,?_,?_⟩
  · rw [occupancy,div_eq_iff (zPositive hu).ne',partitionDeletion,markedDeletion _ he,
        zAgree ha,hc,show u e = x by simp [u]]
    unfold x
    field_simp
    ring
  · rw [response,response,oddsMultiplier he hu hg,oddsMultiplier he hw hg,
        zAgree ha,zAgree hb,hc,hd']


theorem between {u v g : Edge → ℝ} {e : Edge} {E : List Edge} {r : ℝ}
    (hs : (e::E).Nodup) (hg : positive g (e::E))
    (hu : positive u (e::E)) (hv : positive v (e::E))
    (hl : response u g e E ≤ r) (hh : r ≤ response v g e E) :
    ∃ w, positive w (e::E) ∧ response w g e E = r := by
  let w (x : ℝ) (f : Edge) := (1-x)*u f + x*v f
  let I := Set.Icc (0:ℝ) 1
  let D := E.filter (apart e)
  let k (x : ℝ) := treatment (w x) g
  have hw : ∀ x ∈ I, positive (w x) (e::E) := by
    intro x hx f hf
    obtain ⟨h0,h1⟩ := hx
    rcases h0.eq_or_lt with h | h
    · subst x; simpa [w] using hu f hf
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) (hu f hf).le)
        (mul_pos h (hv f hf))
  have hc : ∀ f, Continuous fun x => w x f :=
    fun f => ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hk : ∀ f, Continuous fun x => k x f := fun f => (hc f).mul continuous_const
  let z (x : ℝ) := g e * Z (w x) E * Z (k x) D / (Z (k x) E * Z (w x) D)
  have hz : ContinuousOn z I := by
    apply ContinuousOn.div₀
    · exact ((continuous_const.mul (continuousZ _ hc E)).mul (continuousZ _ hk D)).continuousOn
    · exact ((continuousZ _ hk E).mul (continuousZ _ hc D)).continuousOn
    · intro x hx
      have hE : positive (k x) E :=
        fun f hf => mul_pos (hw x hx f (.tail _ hf)) (hg f (.tail _ hf))
      have hD : positive (w x) D :=
        fun f hf => hw x hx f (.tail _ (List.mem_filter.mp hf).1)
      exact (mul_pos (zPositive hE) (zPositive hD)).ne'
  have he : ∀ x ∈ I, response (w x) g e E = z x := fun x hx =>
    oddsMultiplier (List.nodup_cons.mp hs).1 (hw x hx) hg
  have hi : r ∈ Set.Icc (z 0) (z 1) := by
    rw [← he 0 (by simp [I]),← he 1 (by simp [I]),show w 0 = u by ext; simp [w],
      show w 1 = v by ext; simp [w]]
    exact ⟨hl,hh⟩
  obtain ⟨x,hx,hr⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hz hi
  exact ⟨w x,hw x hx,(he x hx).trans hr⟩

end PHYS437.BridgeReversal
