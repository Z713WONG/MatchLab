import BridgeReversal.Extension
import BridgeReversal.Uniform

namespace PHYS437.BridgeReversal

def joins (f : Edge) (x y : Nat) : Prop := (f.1 = x ∧ f.2 = y) ∨ (f.1 = y ∧ f.2 = x)

def fourPath (e : Edge) (E : List Edge) : Prop :=
  ∃ x y : Nat, [x,e.1,e.2,y].Nodup ∧ (∃ f ∈ E, joins f x e.1) ∧ (∃ h ∈ E, joins h e.2 y)

theorem rivalEndpoint {e f : Edge} (he : e.1 < e.2) (hf : f.1 < f.2)
    (hne : f ≠ e) (ha : apart e f = false) :
    ∃ x, x ≠ e.1 ∧ x ≠ e.2 ∧ (joins f x e.1 ∨ joins f e.2 x) := by
  simp [apart] at ha
  have h : f.1 ≠ e.1 ∨ f.2 ≠ e.2 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  by_cases hx : f.1 = e.1 ∨ f.1 = e.2
  · refine ⟨f.2,?_⟩
    unfold joins
    grind
  · refine ⟨f.1,?_⟩
    unfold joins
    grind

theorem middleIffPath {e : Edge} {E : List Edge} (hs : simple (e::E)) :
    middle e E ↔ fourPath e E := by
  have he := hs.2 e (.head _)
  have hr : ∀ f ∈ E, apart e f = false →
      ∃ x, x ≠ e.1 ∧ x ≠ e.2 ∧ (joins f x e.1 ∨ joins f e.2 x) := by
    intro f hf
    exact rivalEndpoint he (hs.2 f (.tail _ hf)) (by
      rintro rfl; exact (List.nodup_cons.mp hs.1).1 hf)
  constructor
  · rintro ⟨f,hf,h,hh,hef,heh,hd⟩
    obtain ⟨x,hx,hx',hf'⟩ := hr f hf hef
    obtain ⟨y,hy,hy',hh'⟩ := hr h hh heh
    simp [apart] at hd
    rcases hf' with hf' | hf'
    · refine ⟨x,y,?_,⟨f,hf,hf'⟩,h,hh,?_⟩
      · simp; unfold joins at *; grind
      · unfold joins at *; grind
    · refine ⟨y,x,?_,⟨h,hh,?_⟩,f,hf,hf'⟩
      · simp; unfold joins at *; grind
      · unfold joins at *; grind
  · rintro ⟨x,y,hxy,⟨f,hf,hf'⟩,h,hh,hh'⟩
    refine ⟨f,hf,h,hh,?_⟩
    simp [apart,joins] at *
    grind

theorem structuralReversal {e : Edge} {E : List Edge} {t : ℝ} (ht : 1 < t)
    (hs : simple (e::E)) :
    (∃ w : Edge → ℝ, positive w (e::E) ∧ occupancy (scale t w) e E < occupancy w e E)
      ↔ fourPath e E := by
  rw [← middleIffPath hs]
  obtain ⟨he,hE⟩ := List.nodup_cons.mp hs.1
  constructor
  · rintro ⟨w,hw,hl⟩
    by_contra hn
    exact (noPathIncrease ht he hw hn).not_ge hl.le
  · rintro ⟨f,hf,h,hh,hef,heh,hd⟩
    obtain ⟨w,hw,hw'⟩ := positiveExtension ht hE hf hh hef heh hd
    have hwE : positive w E := fun g hg => hw g (.tail _ hg)
    have hwD : positive w (E.filter (apart e)) := fun g hg => hwE g (List.mem_filter.mp hg).1
    refine ⟨w,hw, (uniformIdentity ht he hw).2.mpr ?_⟩
    unfold growth
    rw [← mul_div_assoc,div_lt_div_iff₀ (zPositive hwD) (zPositive hwE)]
    exact hw'

end PHYS437.BridgeReversal
