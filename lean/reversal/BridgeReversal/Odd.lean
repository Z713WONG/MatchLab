import BridgeReversal.Joint

namespace PHYS437.BridgeReversal

theorem blueMember {e : Edge} {E : List Edge} {P : Pair}
    (hs : (e::E).Nodup) (hp : P ∈ pairPool e E) : P.2 ∈ pool (e::E) ∧ e ∉ P.2 := by
  obtain ⟨_,_,hb,hb'⟩ := (pairSpec hs _).mp hp
  exact ⟨(poolSpec hs _).mpr ⟨fun _ hi => .tail _ (hb _ hi),hb'⟩,
    fun h => (List.nodup_cons.mp hs).1 (hb _ h)⟩

theorem twoSums {e : Edge} {E : List Edge} {P : Pair} {F : Selection → ℝ → ℝ}
    (hs : (e::E).Nodup) (hp : P ∈ pairPool e E)
    (hz : ∀ M ∈ pool (e::E), M ≠ P.1 → M ≠ P.2 → F M 0 = 0) :
    let S := pool (e::E)
    zPoly S F 0 = F P.1 0 + F P.2 0 ∧
    eventPoly S F e 0 = F P.1 0 ∧
    meanPoly S F 0 = (P.1.card:ℝ) * F P.1 0 + (P.2.card:ℝ) * F P.2 0 := by
  intro S
  obtain ⟨ha,he⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
  obtain ⟨hb,hne⟩ := blueMember hs hp
  have hne' : P.2 ≠ P.1 := by intro h; rw [h] at hne; exact hne he
  have hsum (k : Selection → ℝ) (h : ∀ M ∈ S, F M 0 = 0 → k M = 0) :
      ∑ m ∈ S, k m = k P.1 + k P.2 := by
    rw [← Finset.add_sum_erase _ k ha]
    congr 1
    apply Finset.sum_eq_single_of_mem P.2 (Finset.mem_erase.mpr ⟨hne',hb⟩)
    intro m hm hm'
    obtain ⟨hn,hM⟩ := Finset.mem_erase.mp hm
    exact h m hM (hz m hM hn hm')
  refine ⟨hsum _ (fun _ _ h => h),?_,?_⟩
  · unfold eventPoly
    rw [hsum _ (by intro M _ h; simp [h])]
    simp [he,hne]
  · exact hsum _ (fun _ _ h => by rw [h,mul_zero])

theorem twoColorJoint {e : Edge} {E : List Edge} {P : Pair} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : favorable g (e::E)) (hp : P ∈ chains e E)
    (hl : gainRatio e g P < 1) (hk : P.1.card < P.2.card) : ∃ w, joint w g e E := by
  have hpool := (Finset.mem_filter.mp hp).1
  have hw : 0 < weight g P.2 := Finset.prod_pos (fun f hf =>
    gainsPos hg f (((poolSpec hs.1 _).mp (blueMember hs.1 hpool).1).1 f hf))
  rw [chainGain g hp,div_lt_iff₀ hw,one_mul] at hl
  have hz : ∀ M ∈ pool (e::E), M ≠ P.1 → M ≠ P.2 → score P M 0 = 0 := by
    intro M hm h1 h2
    apply scoreVanish
    intro hc
    obtain ⟨hr,hb⟩ := uniqueCover hs.1 hp ((poolSpec hs.1 _).mp hm).2 hc
    by_cases h : e ∈ M
    · exact h1 (hr h)
    · exact h2 (hb h)
  obtain ⟨a,b,c⟩ := twoSums hs.1 hpool hz
  obtain ⟨d,i,j⟩ := twoSums (F:=afterGain (score P) g) hs.1 hpool
    (fun M hm h1 h2 => by rw [afterGain,hz M hm h1 h2,zero_mul])
  simp only [afterGain, scoreOne (fullColors (P:=P)).1,scoreOne (fullColors (P:=P)).2,
    one_mul] at a b c d i j
  apply jointPush (F:=score P) hs hg (scoreContinuous P)
  · intro x hx
    exact ⟨focus P x,x^(links P).card,fun f _ => focusPositive _ hx f,by positivity,
      fun M hm => scaleScore hx (chainDisjoint hs.1 hp) ((poolSpec hs.1 M).mp hm).2⟩
  · rw [i,a,b,d]
    linarith
  · rw [c,d,j,a]
    have hc : (P.1.card:ℝ) < P.2.card := by exact_mod_cast hk
    linarith only [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hl)]

end PHYS437.BridgeReversal
