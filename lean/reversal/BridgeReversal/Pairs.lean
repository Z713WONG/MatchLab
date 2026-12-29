import BridgeReversal.Structure
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

namespace PHYS437.BridgeReversal


abbrev Selection := Finset Edge
abbrev Pair := Selection × Selection

def separated (A : Selection) : Prop :=
  ∀ f ∈ A, ∀ h ∈ A, f ≠ h → apart f h = true

def pool (E : List Edge) := (matchings E).toFinset.image List.toFinset
def pairPool (e : Edge) (E : List Edge) : Finset Pair :=
  ((pool (e::E)).filter (e ∈ ·)) ×ˢ pool E

theorem sublistInj {E m n : List Edge} (h : E.Nodup) (hm : m.Sublist E) (hn : n.Sublist E)
    (heq : m.toFinset = n.toFinset) : m = n := by
  induction E generalizing m n with
  | nil => simp_all
  | cons e E ih =>
    obtain ⟨he,h⟩ := List.nodup_cons.mp h
    cases hm with
    | cons _ hm =>
      cases hn with
      | cons _ hn => exact ih h hm hn heq
      | cons_cons _ hn =>
        exact False.elim (he (hm.subset (List.mem_toFinset.mp (heq.symm ▸ by simp))))
    | cons_cons _ hm =>
      cases hn with
      | cons _ hn =>
        exact False.elim (he (hn.subset (List.mem_toFinset.mp (heq ▸ by simp))))
      | cons_cons _ hn =>
        congr 1
        apply ih h hm hn
        ext g
        have hx := Finset.ext_iff.mp heq g
        simp at hx ⊢
        by_cases hh : g = e
        · subst g
          exact iff_of_false (fun h' => he (hm.subset h')) (fun h' => he (hn.subset h'))
        · simpa [hh] using hx

theorem poolSpec {E : List Edge} (h : E.Nodup) (A : Selection) :
    A ∈ pool E ↔ (∀ e ∈ A, e ∈ E) ∧ separated A := by
  constructor
  · intro ha
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hs,hp⟩ := (matchingSpec m E).mp (List.mem_toFinset.mp hm)
    have : Std.Symm (fun a b => apart a b = true) :=
      ⟨fun a b hab => by rw [apartSymm]; exact hab⟩
    exact ⟨fun _ hf => hs.subset (List.mem_toFinset.mp hf),
      fun _ hf _ hg => hp.forall (List.mem_toFinset.mp hf) (List.mem_toFinset.mp hg)⟩
  · rintro ⟨hs,hp⟩
    let m := E.filter (· ∈ A)
    have sub : m.Sublist E := List.filter_sublist
    have eq : m.toFinset = A := by
      ext e
      simp [m]
      exact fun he => hs e he
    refine Finset.mem_image.mpr ⟨m,List.mem_toFinset.mpr ((matchingSpec _ _).mpr ⟨sub,?_⟩),eq⟩
    apply List.Pairwise.imp_of_mem _ (sub.nodup h)
    intro a b ha hb hab
    exact hp a (eq ▸ List.mem_toFinset.mpr ha) b (eq ▸ List.mem_toFinset.mpr hb) hab

noncomputable def weight (w : Edge → ℝ) (A : Selection) := ∏ f ∈ A, w f

theorem weightMass (w : Edge → ℝ) {m : List Edge} (h : m.Nodup) :
    weight w m.toFinset = mass w m := by
  rw [weight,List.prod_toFinset _ h]
  clear h
  induction m with
  | nil => rfl
  | cons e m ih => simp [mass,ih]

theorem poolSum (w : Edge → ℝ) {E : List Edge} (h : E.Nodup) (p : Selection → Bool) :
    (∑ m ∈ (pool E).filter (fun m => p m), weight w m) =
    total w ((matchings E).filter (fun m => p m.toFinset)) := by
  have hi : Set.InjOn List.toFinset (↑(matchings E).toFinset : Set (List Edge)) := by
    intro m hm n hn hmn
    exact sublistInj h ((matchingSpec _ _).mp (List.mem_toFinset.mp hm)).1
      ((matchingSpec _ _).mp (List.mem_toFinset.mp hn)).1 hmn
  rw [pool,Finset.sum_filter,Finset.sum_image hi]
  have hw : ∀ m ∈ matchings E, m.Nodup :=
    fun m hm => ((matchingSpec _ _).mp hm).1.nodup h
  rw [List.sum_toFinset _ (matchingUnique h)]
  generalize matchings E = M at hw ⊢
  induction M with
  | nil => simp [total]
  | cons m M ih =>
    have he := weightMass w (hw m (.head _))
    have hf := ih (fun g hg => hw g (.tail _ hg))
    cases hp : p m.toFinset <;> simp [hp,he,hf,total]

theorem redSum (w : Edge → ℝ) {e : Edge} {E : List Edge} (h : (e::E).Nodup) :
    (∑ m ∈ (pool (e::E)).filter (e ∈ ·), weight w m) = forced w e E := by
  simpa [forced] using poolSum w h (fun m => decide (e ∈ m))

theorem blueSum (w : Edge → ℝ) {E : List Edge} (h : E.Nodup) :
    (∑ m ∈ pool E, weight w m) = Z w E := by
  simpa [Z] using poolSum w h (fun _ => true)

end PHYS437.BridgeReversal
