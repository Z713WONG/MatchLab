import BridgeReversal.Minimal

namespace PHYS437.BridgeReversal

def rest (e : Edge) (P : Pair) : Pair := (P.2,P.1.erase e)

theorem residualChain {e : Edge} {E : List Edge} {P : Pair}
    (hs : simple (e::E)) (hp : P ∈ chains e E) (hcard : P.1.card = P.2.card)
    (hv : ∃ v ∈ endsOf e, v ∉ vertices P.2) :
    ∃ b ∈ P.2, apart e b = false ∧
      rest e P ∈ chains b ((e::E).erase b) ∧ (b::(e::E).erase b).Nodup := by
  have ha := (chainIff hs.1).mp hp
  have he := ha.1
  have hd := ha.2.2.1
  have hn : e ∉ P.2 := Finset.disjoint_left.mp hd he
  have hq : ({e} : Selection) ≠ P.1 ∪ P.2 := by
    intro h
    have hpos : 0 < P.2.card := hcard ▸ Finset.card_pos.mpr ⟨e,he⟩
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
    have heq : b ∈ ({e} : Selection) := by rw [h]; exact Finset.mem_union_right _ hb
    rw [Finset.mem_singleton.mp heq] at hb
    exact hn hb
  obtain ⟨f,hf,b,hb,hne,hab⟩ := ha.2.2.2.2.2 {e}
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ he)) (by simp) hq
  have hfe := Finset.mem_singleton.mp hf
  subst f
  have hne' : b ≠ e := fun h => hne (Finset.mem_singleton.mpr h)
  have hab' := vertexLink.mpr hab
  have hb' : b ∈ P.2 := by
    rcases Finset.mem_union.mp hb with h | h
    · exact False.elim (Bool.false_ne_true (hab'.symm.trans (ha.2.2.2.1 _ he _ h hne'.symm)))
    · exact h
  have hperm := List.perm_cons_erase (ha.2.1 _ hb)
  have hnd := hperm.nodup hs.1
  have heq : (rest e P).1 ∪ (rest e P).2 = (P.1 ∪ P.2).erase e := by
    ext g
    simp [rest]
    grind
  refine ⟨b,hb',hab',(chainIff hnd).mpr ?_,hnd⟩
  refine ⟨hb',?_,?_,ha.2.2.2.2.1,?_,?_⟩
  · rw [heq]
    exact fun g hg => hperm.subset (ha.2.1 g (Finset.mem_erase.mp hg).2)
  · exact Finset.disjoint_left.mpr (fun _ h k => Finset.disjoint_left.mp hd
      (Finset.mem_erase.mp k).2 h)
  · exact fun _ h _ k => ha.2.2.2.1 _ (Finset.mem_erase.mp h).2 _ (Finset.mem_erase.mp k).2
  · rw [heq]
    exact linkedAfterCut hs ha (Finset.mem_union_left _ he) (Finset.mem_erase.mpr ⟨hne',hb⟩)
      (erasedVertex ha he hv)

end PHYS437.BridgeReversal
