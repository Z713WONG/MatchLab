import BridgeReversal.Feasibility

namespace PHYS437.BridgeReversal

theorem linkedInsert {e f i : Edge} {U : Selection}
    (hc : linked e U) (he : e ∈ U) (hi : i ∈ U) (hif : apart i f = false) :
    linked e (insert f U) := by
  intro S hS hs hne
  by_cases h : S ∩ U = U
  · have hh : U ⊆ S := fun g hg => (Finset.mem_inter.mp
      (show g ∈ S ∩ U by rw [h]; exact hg)).1
    have hf : f ∉ S := fun hf => hne (Finset.Subset.antisymm hS (Finset.insert_subset hf hh))
    exact ⟨i,hh hi,f,Finset.mem_insert_self _ _,hf,vertexLink.mp hif⟩
  obtain ⟨a,ha,b,hb,hnb,hlink⟩ :=
    hc (S ∩ U) Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hs,he⟩) h
  exact ⟨a,(Finset.mem_inter.mp ha).1,b,Finset.mem_insert_of_mem hb,
    fun h => hnb (Finset.mem_inter.mpr ⟨h,hb⟩),hlink⟩

theorem extendColor {e f i : Edge} {E : List Edge} {P : Pair}
    (hs : (e::E).Nodup) (hp : P ∈ chains e E)
    (hf : f ∈ e::E) (hne : f ∉ P.1 ∪ P.2)
    (hi : i ∈ P.1 ∪ P.2) (hif : apart i f = false)
    (hu : ∀ j ∈ P.1 ∪ P.2, apart j f = false → j = i) :
    (insert f P.1,P.2) ∈ chains e E ∨ (P.1,insert f P.2) ∈ chains e E := by
  obtain ⟨he,hsub,hd,ha,hb,hc⟩ := (chainIff hs).mp hp
  have hl := linkedInsert hc (Finset.mem_union_left _ he) hi hif
  have hsub' : ∀ g ∈ insert f (P.1 ∪ P.2), g ∈ e::E := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hf
    · exact hsub g hg
  have add : ∀ A : Selection, A ⊆ P.1 ∪ P.2 → separated A → i ∉ A → separated (insert f A) := by
    intro A hA ha' hn
    have hx : ∀ j ∈ A, apart j f = true := by
      intro j hj
      cases hh : apart j f with
      | true => rfl
      | false => exact False.elim (hn (hu j (hA hj) hh ▸ hj))
    intro j hj k hk h
    rcases Finset.mem_insert.mp hj with rfl | hj1 <;> rcases Finset.mem_insert.mp hk with rfl | hk1
    · exact False.elim (h rfl)
    · rw [apartSymm]; exact hx _ hk1
    · exact hx _ hj1
    · exact ha' _ hj1 _ hk1 h
  have hn1 : f ∉ P.1 := fun h => hne (Finset.mem_union_left _ h)
  have hn2 : f ∉ P.2 := fun h => hne (Finset.mem_union_right _ h)
  rcases Finset.mem_union.mp hi with hi | hi
  · right
    apply (chainIff hs).mpr
    have hu' : P.1 ∪ insert f P.2 = insert f (P.1 ∪ P.2) := by ext; simp
    refine ⟨he,?_,?_,ha,add _ Finset.subset_union_right hb (Finset.disjoint_left.mp hd hi),?_⟩
    · simpa only [hu'] using hsub'
    · exact Finset.disjoint_left.mpr fun _ h k => (Finset.mem_insert.mp k).elim
        (fun hk => hn1 (hk ▸ h)) (Finset.disjoint_left.mp hd h)
    · simpa only [hu'] using hl
  · left
    apply (chainIff hs).mpr
    have hu' : insert f P.1 ∪ P.2 = insert f (P.1 ∪ P.2) := by ext; simp
    refine ⟨Finset.mem_insert_of_mem he,?_,?_,add _ Finset.subset_union_left ha
      (Finset.disjoint_left.mp hd.symm hi),hb,?_⟩
    · simpa only [hu'] using hsub'
    · exact Finset.disjoint_left.mpr fun _ h k => (Finset.mem_insert.mp h).elim
        (fun hk => hn2 (hk ▸ k)) (fun hh => Finset.disjoint_left.mp hd hh k)
    · simpa only [hu'] using hl

end PHYS437.BridgeReversal
