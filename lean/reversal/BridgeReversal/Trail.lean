import BridgeReversal.Connected

namespace PHYS437.BridgeReversal

def allUnit (e : Edge) (E : List Edge) (g : Edge → ℝ) :=
  ∀ f ∈ component e (e::E).toFinset, f ≠ e → g f = 1

inductive built (e : Edge) (E : List Edge) : Pair → Prop
  | single : built e E ({e},∅)
  | add {P Q : Pair} {f : Edge} : built e E P → Q ∈ chains e E →
      f ∉ P.1 ∪ P.2 → (Q = (insert f P.1,P.2) ∨ Q = (P.1,insert f P.2)) → built e E Q

theorem builtChain {e : Edge} {E : List Edge} {P : Pair}
    (hs : (e::E).Nodup) (h : built e E P) : P ∈ chains e E := by
  cases h with
  | single => exact singletonPair hs
  | add _ h _ _ => exact h

def accessible (e : Edge) (E : List Edge) (f : Edge) :=
  ∃ P : Pair, built e E P ∧ f ∈ P.1 ∪ P.2

theorem extendBuilt {e f : Edge} {E : List Edge} {P : Pair}
    (hs : (e::E).Nodup) (hf : f ∈ e::E) (hp : built e E P)
    (hx : ∃ i ∈ P.1 ∪ P.2, apart i f = false) : accessible e E f := by
  have grow : ∀ (R : Pair), built e E R → ∀ i ∈ R.1 ∪ R.2, apart i f = false →
      (∀ j ∈ R.1 ∪ R.2, apart j f = false → j = i) → accessible e E f := by
    intro R hr i hi hif hu
    by_cases h : f ∈ R.1 ∪ R.2
    · exact ⟨R,hr,h⟩
    rcases extendColor hs (builtChain hs hr) hf h hi hif hu with h' | h'
    · exact ⟨_,.add hr h' h (Or.inl rfl),Finset.mem_union_left _ (by simp)⟩
    · exact ⟨_,.add hr h' h (Or.inr rfl),Finset.mem_union_right _ (by simp)⟩
  induction hp with
  | single =>
    obtain ⟨i,hi,hif⟩ := hx
    exact grow _ .single i hi hif (by simp at hi ⊢; grind)
  | @add P Q i hp hq hi hstep ih =>
    by_cases h : ∃ j ∈ P.1 ∪ P.2, apart j f = false
    · exact ih h
    have heq : Q.1 ∪ Q.2 = insert i (P.1 ∪ P.2) := by
      rcases hstep with rfl | rfl <;> ext <;> simp
    obtain ⟨j,hj,hjf⟩ := hx
    refine grow _ (.add hp hq hi hstep) j hj hjf ?_
    intro k hk hkf
    rw [heq,Finset.mem_insert] at hj hk
    exact (hk.resolve_right fun h' => h ⟨k,h',hkf⟩).trans
      (hj.resolve_right fun h' => h ⟨j,h',hjf⟩).symm

open Classical in
theorem componentAccessible {e f : Edge} {E : List Edge}
    (hs : (e::E).Nodup) (hf : f ∈ component e (e::E).toFinset) : accessible e E f := by
  refine (Finset.mem_filter.mp hf).2 (accessible e E) ⟨_,.single,by simp⟩ ?_
  rintro i _ j hj ⟨P,hp,hi⟩ hij
  exact extendBuilt hs (List.mem_toFinset.mp hj) hp ⟨i,hi,hij⟩

end PHYS437.BridgeReversal
