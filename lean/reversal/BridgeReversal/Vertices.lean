import BridgeReversal.Candidate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

namespace PHYS437.BridgeReversal

def endsOf (e : Edge) : Finset Nat := {e.1,e.2}
def vertices (U : Selection) := U.biUnion endsOf

theorem verticesUnion (A B : Selection) :
    vertices (A ∪ B) = vertices A ∪ vertices B := by
  ext v
  simp [vertices]
  grind

theorem verticesInsert (f : Edge) (A : Selection) :
    vertices (insert f A) = endsOf f ∪ vertices A := by
  simp [vertices]

theorem vertexLink {f h : Edge} :
    apart f h = false ↔ (endsOf f ∩ endsOf h).Nonempty := by
  simp [apart,endsOf,Finset.Nonempty]
  grind

theorem vertexCount {A : Selection} (h : separated A) (hv : ∀ f ∈ A, f.1 < f.2) :
    (vertices A).card = 2 * A.card := by
  induction A using Finset.induction_on with
  | empty => simp [vertices]
  | @insert f A hf ih =>
    have hsub : separated A := fun _ ha _ hb => h _
      (Finset.mem_insert_of_mem ha) _ (Finset.mem_insert_of_mem hb)
    have hd : Disjoint (endsOf f) (vertices A) := by
      intro D hd hv' v hmem
      obtain ⟨g,hg,hvg⟩ := Finset.mem_biUnion.mp (hv' hmem)
      have h1 := (vertexLink (f:=f) (h:=g)).mpr ⟨v,Finset.mem_inter.mpr ⟨hd hmem,hvg⟩⟩
      have hne : f ≠ g := by rintro rfl; exact hf hg
      have h2 := h f (by simp) g (Finset.mem_insert_of_mem hg) hne
      exact False.elim (Bool.false_ne_true (h1.symm.trans h2))
    have he := (hv f (by simp)).ne
    rw [verticesInsert,Finset.card_union_of_disjoint hd,ih hsub (fun g hg => hv g
      (Finset.mem_insert_of_mem hg)),Finset.card_insert_of_notMem hf]
    simp [endsOf,he]
    omega


def linked (e : Edge) (U : Selection) : Prop :=
  ∀ S : Selection, S ⊆ U → e ∈ S → S ≠ U →
    ∃ f ∈ S, ∃ g ∈ U, g ∉ S ∧ (endsOf f ∩ endsOf g).Nonempty

open Classical in
theorem linkedIff {e : Edge} {U : Selection} (he : e ∈ U) :
    linked e U ↔ component e U = U := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨f,hf,g,hg,hng,hh⟩ := h _ (componentSub _ _) (componentSelf he) hn
    exact hng (componentStep hf hg (vertexLink.mpr hh))
  · intro h S hS heS hne
    by_contra hn
    apply hne
    refine Finset.Subset.antisymm hS ?_
    intro g hg
    have hc : g ∈ component e U := by rw [h]; exact hg
    exact (Finset.mem_filter.mp hc).2 (· ∈ S) heS (by
      intro a _ b hb ha hab
      by_contra hnb
      exact hn ⟨a,ha,b,hb,hnb,vertexLink.mp hab⟩)

theorem connectedCount {e : Edge} {U : Selection} (he : e ∈ U) (hc : linked e U) :
    (vertices U).card ≤ U.card + 1 := by
  have pair (g : Edge) : (endsOf g).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  let A := U.powerset.filter (fun S => e ∈ S ∧ (vertices S).card ≤ S.card+1)
  have hA : ({e} : Selection) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he),
      Finset.mem_singleton_self _,?_⟩
    simpa [vertices] using pair e
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image A Finset.card ⟨_,hA⟩
  obtain ⟨hu,hs,hbound⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hu
  by_cases h : S = U
  · rwa [h] at hbound
  obtain ⟨f,hf,g,hg,hng,v,hv⟩ := hc S hsub hs h
  obtain ⟨hvf,hvg⟩ := Finset.mem_inter.mp hv
  have hvS : v ∈ vertices S := Finset.mem_biUnion.mpr ⟨f,hf,hvf⟩
  have hv' := Finset.card_pos.mpr (show (endsOf g ∩ vertices S).Nonempty from
    ⟨v,Finset.mem_inter.mpr ⟨hvg,hvS⟩⟩)
  have hb := Finset.card_union_add_card_inter (endsOf g) (vertices S)
  have ht : insert g S ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hg hsub), Finset.mem_insert_of_mem hs,?_⟩
    rw [verticesInsert,Finset.card_insert_of_notMem hng]
    have := pair g
    omega
  have hm := hmax _ ht
  rw [Finset.card_insert_of_notMem hng] at hm
  omega

end PHYS437.BridgeReversal
