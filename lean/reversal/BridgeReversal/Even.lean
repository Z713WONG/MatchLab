import BridgeReversal.Three

namespace PHYS437.BridgeReversal

theorem evenJoint {e : Edge} {E : List Edge} {P : Pair} {g : Edge → ℝ}
    (hs : simple (e::E)) (hg : favorable g (e::E)) (hp : P ∈ chains e E)
    (hl : gainRatio e g P < 1) (hk : P.1.card = P.2.card)
    (hv : ∃ v ∈ endsOf e, v ∉ vertices P.2) : ∃ w, joint w g e E := by
  obtain ⟨b,hb,hab,hr,hnd⟩ := residualChain hs hp hk hv
  have hpool := (Finset.mem_filter.mp hp).1
  have hd := chainDisjoint hs.1 hp
  have hbr : b ∉ P.1 := fun h => Finset.disjoint_left.mp hd h hb
  have he := (pairSpec hs.1 _).mp hpool |>.2.1
  have hen := (blueMember hs.1 hpool).2
  have hne : e ≠ b := by rintro rfl; exact hen hb
  have hsub := ((chainIff hs.1).mp hp).2.1
  let C := P.1.erase e
  let X := weight g P.1
  let Y := weight g P.2
  let Z₀ := weight g C
  have hy : 0 < Y := Finset.prod_pos fun _ hi =>
    gainsPos hg _ (hsub _ (Finset.mem_union_right _ hi))
  have hz : 0 < Z₀ := Finset.prod_pos fun _ hi =>
    gainsPos hg _ (hsub _ (Finset.mem_union_left _ (Finset.mem_erase.mp hi).2))
  have hzy : Z₀ < X := by
    unfold X
    rw [weightErase he]
    exact lt_mul_of_one_lt_left hz (hg _ (.head _))
  have hxy : X < Y := by rw [chainGain g hp,div_lt_iff₀ hy,one_mul] at hl; exact hl
  have hx : 0 < X := hz.trans hzy
  let t := X / (Y-X)
  have ht : 0 < t := div_pos hx (sub_pos.mpr hxy)
  have ht' : t * (Y-X) = X := div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'
  let F := accent P e b t
  have hzero : ∀ M ∈ pool (e::E), M ≠ P.1 → M ≠ P.2 → M ≠ P.1.erase e → F M 0 = 0 := by
    intro M hm h1 h2 h3
    have hm' := ((poolSpec hs.1 _).mp hm).2
    have hm'' : separated (M.erase e) := fun _ h _ k =>
      hm' _ (Finset.mem_erase.mp h).2 _ (Finset.mem_erase.mp k).2
    have hc : ¬ covers (rest e P) (M.erase e) := by
      intro hc
      obtain ⟨ha,hb'⟩ := uniqueCover hnd hr hm'' hc
      by_cases h : b ∈ M.erase e
      · have hmB : M.erase e = P.2 := ha h
        have ht : e ∉ M := fun hem =>
          Bool.false_ne_true (hab.symm.trans (hm' _ hem _ (Finset.mem_erase.mp h).2 hne))
        rw [Finset.erase_eq_of_notMem ht] at hmB
        exact h2 hmB
      · have hmA : M.erase e = P.1.erase e := hb' h
        by_cases hem : e ∈ M
        · apply h1
          rw [← Finset.insert_erase hem, hmA,Finset.insert_erase he]
        · rw [Finset.erase_eq_of_notMem hem] at hmA
          exact h3 hmA
    unfold F accent
    rw [scoreVanish hc,zero_mul]
  have hR : score (rest e P) (P.1.erase e) 0 = 1 := scoreOne (fullColors (P:=rest e P)).2
  have hB : score (rest e P) P.2 0 = 1 := scoreOne (fullColors (P:=rest e P)).1
  have fa : F P.1 0 = 1 := by
    unfold F accent
    rw [hR]
    simp [hbr]
  have fb : F P.2 0 = t := by
    unfold F accent
    rw [Finset.erase_eq_of_notMem hen,hB]
    simp [hb]
  have fc : F (P.1.erase e) 0 = 1 := by
    unfold F accent
    rw [Finset.erase_idem,hR]
    simp [hbr]
  obtain ⟨a,d,i⟩ := threeSums hs.1 hpool hk hzero
  obtain ⟨a',d',i'⟩ := threeSums (F:=afterGain F g) hs.1 hpool hk
    (fun M hm h1 h2 h3 => by rw [afterGain,hzero M hm h1 h2 h3,zero_mul])
  simp only [afterGain,fa,fb,fc,one_mul] at a d i a' d' i'
  apply jointPush (F:=F) hs hg
  · intro M
    exact (scoreContinuous _ _).mul continuous_const
  · intro x hx'
    refine ⟨accentWeight P e b t x,x^(links (rest e P)).card,?_,by positivity,
      fun M hm => accentScale hx' hd ((poolSpec hs.1 M).mp hm).2⟩
    intro f _
    unfold accentWeight
    apply mul_pos
    · split
      · exact zero_lt_one
      · exact focusPositive _ hx' _
    · split <;> positivity
  · rw [d',a,d,a']
    change X*(1+t+1) < 1*(X+t*Y+Z₀)
    linarith only [ht',hz]
  · rw [i,a',i',a]
    have htg := mul_pos ht (sub_pos.mpr (hzy.trans hxy))
    simp only [X,Y,Z₀,C] at hzy htg
    linarith only [hzy,htg]

end PHYS437.BridgeReversal
