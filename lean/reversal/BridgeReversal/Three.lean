import BridgeReversal.Odd
import BridgeReversal.Residual

namespace PHYS437.BridgeReversal

theorem threeSums {e : Edge} {E : List Edge} {P : Pair} {F : Selection → ℝ → ℝ}
    (hs : (e::E).Nodup) (hp : P ∈ pairPool e E) (hk : P.1.card = P.2.card)
    (hz : ∀ M ∈ pool (e::E), M ≠ P.1 → M ≠ P.2 → M ≠ P.1.erase e → F M 0 = 0) :
    let S := pool (e::E)
    let C := P.1.erase e
    zPoly S F 0 = F P.1 0 + F P.2 0 + F C 0 ∧
    eventPoly S F e 0 = F P.1 0 ∧
    meanPoly S F 0 = (P.1.card:ℝ) * (F P.1 0 + F P.2 0 + F C 0) - F C 0 := by
  intro S C
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
  obtain ⟨hb,hne⟩ := blueMember hs hp
  have hc : C ∈ S := by
    obtain ⟨h1,h2⟩ := (poolSpec hs _).mp ha
    exact (poolSpec hs _).mpr ⟨fun _ hi => h1 _ (Finset.mem_erase.mp hi).2,
      fun _ hi _ hj => h2 _ (Finset.mem_erase.mp hi).2 _ (Finset.mem_erase.mp hj).2⟩
  have hne' : P.2 ≠ P.1 := by intro h; rw [h] at hne; exact hne he
  have hn : e ∉ C := Finset.notMem_erase _ _
  have hna : C ≠ P.1 := by intro h; rw [h] at hn; exact hn he
  have hca : C.card+1 = P.1.card := Finset.card_erase_add_one he
  have hnb : C ≠ P.2 := by intro h; rw [h] at hca; omega
  have hsum (k : Selection → ℝ) (h : ∀ M ∈ S, F M 0 = 0 → k M = 0) :
      ∑ m ∈ S, k m = k P.1 + k P.2 + k C := by
    rw [← Finset.add_sum_erase _ k ha,← Finset.add_sum_erase _ k
      (Finset.mem_erase.mpr ⟨hne',hb⟩), add_assoc]
    congr 2
    apply Finset.sum_eq_single_of_mem C (Finset.mem_erase.mpr ⟨hnb,Finset.mem_erase.mpr ⟨hna,hc⟩⟩)
    intro m hm hm'
    obtain ⟨hn1,hM⟩ := Finset.mem_erase.mp hm
    obtain ⟨hn2,hM⟩ := Finset.mem_erase.mp hM
    exact h m hM (hz m hM hn2 hn1 hm')
  refine ⟨hsum _ (fun _ _ h => h),?_,?_⟩
  · unfold eventPoly
    rw [hsum _ (by intro M _ h; simp [h])]
    simp [he,hne,hn]
  · unfold meanPoly
    rw [hsum _ (fun _ _ h => by rw [h,mul_zero])]
    have hk' : (C.card:ℝ)+1 = P.1.card := by exact_mod_cast hca
    rw [← hk,← hk']
    ring

noncomputable def accent (P : Pair) (e b : Edge) (t : ℝ) (M : Selection) (x : ℝ) :=
  score (rest e P) (M.erase e) x * if b ∈ M then t else 1

noncomputable def accentWeight (P : Pair) (e b : Edge) (t x : ℝ) (f : Edge) :=
  (if f = e then 1 else focus (rest e P) x f) * (if f = b then t else 1)

theorem accentScale {P : Pair} {e b : Edge} {M : Selection} {x t : ℝ} (hx : 0 < x)
    (hd : Disjoint P.1 P.2) (hm : separated M) :
    accent P e b t M x = weight (accentWeight P e b t x) M * x ^ (links (rest e P)).card := by
  have hd' : Disjoint (rest e P).1 (rest e P).2 :=
    Finset.disjoint_left.mpr (fun _ h k => Finset.disjoint_left.mp hd (Finset.mem_erase.mp k).2 h)
  have hm' : separated (M.erase e) := fun _ h _ k =>
    hm _ (Finset.mem_erase.mp h).2 _ (Finset.mem_erase.mp k).2
  let u (f : Edge) := if f = e then 1 else focus (rest e P) x f
  have hv : weight u M = weight (focus (rest e P) x) (M.erase e) := by
    have hi : weight u (M.erase e) = weight (focus (rest e P) x) (M.erase e) :=
      Finset.prod_congr rfl (fun f hf => by simp [u,(Finset.mem_erase.mp hf).1])
    by_cases he : e ∈ M
    · rw [weightErase he,hi]; simp [u]
    · rw [Finset.erase_eq_of_notMem he] at hi ⊢
      exact hi
  rw [accent,scaleScore hx hd' hm',← hv]
  unfold weight accentWeight
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq' _ _ (fun _ => t)]
  unfold u
  ring

end PHYS437.BridgeReversal
