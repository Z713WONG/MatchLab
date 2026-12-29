import Std

namespace PHYS437.BridgeReversal
open Lean.Grind Std
open Lean.Grind.Field.IsOrdered
variable {R : Type} [Field R]

/-- Vertices are arbitrary natural labels. Each edge has the smaller endpoint first. -/
abbrev Edge := Nat × Nat

def simple (E : List Edge) : Prop := E.Nodup ∧ ∀ e ∈ E, e.1 < e.2

def apart (e f : Edge) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

/-- All subsets in deletion order, keeping only pairwise disjoint edges. -/
def matchings : List Edge → List (List Edge)
  | [] => [[]]
  | e :: es => matchings es ++ ((matchings es).filter (fun m => m.all (apart e))).map (e :: ·)

def mass (w : Edge → R) : List Edge → R
  | [] => 1
  | e :: m => w e * mass w m

def total (w : Edge → R) : List (List Edge) → R
  | [] => 0
  | m :: ms => mass w m + total w ms

def Z (w : Edge → R) (E : List Edge) := total w (matchings E)

def forced (w : Edge → R) (e : Edge) (E : List Edge) :=
  total w ((matchings (e::E)).filter (fun m => m.contains e))

def occupancy (w : Edge → R) (e : Edge) (E : List Edge) :=
  forced w e E / Z w (e::E)

def nonemptyProb (w : Edge → R) (E : List Edge) := 1 - 1 / Z w E

def moment (w : Edge → R) : List (List Edge) → R
  | [] => 0
  | m :: ms => (@Nat.cast R Semiring.natCast m.length) * mass w m + moment w ms

def mean (w : Edge → R) (E : List Edge) := moment w (matchings E) / Z w E

theorem matchingSpec (m E : List Edge) :
    m ∈ matchings E ↔ m.Sublist E ∧ m.Pairwise (fun e f => apart e f = true) := by
  induction E generalizing m with
  | nil => simp [matchings]; rintro rfl; exact .nil
  | cons e es ih =>
    simp only [matchings, List.mem_append, List.mem_map, List.mem_filter, List.all_eq_true, ih]
    constructor
    · intro h
      rcases h with ⟨hsub, hp⟩ | ⟨n, ⟨⟨hs, hp⟩, ha⟩, rfl⟩
      · exact ⟨.cons _ hsub, hp⟩
      · exact ⟨.cons_cons _ hs, List.pairwise_cons.mpr ⟨ha, hp⟩⟩
    · rintro ⟨hs, hp⟩
      cases hs with
      | cons _ h => exact .inl ⟨h,hp⟩
      | cons_cons _ h =>
        obtain ⟨ha,hp⟩ := List.pairwise_cons.mp hp
        exact .inr ⟨_, ⟨⟨h,hp⟩,ha⟩,rfl⟩

theorem matchingUnique {E : List Edge} (h : E.Nodup) : (matchings E).Nodup := by
  induction E with
  | nil => simp [matchings]
  | cons e E ih =>
    obtain ⟨he,hE⟩ := List.nodup_cons.mp h
    rw [matchings, List.nodup_append]
    refine ⟨ih hE, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map, List.pairwise_filter]
      exact (ih hE).imp (fun hn _ _ hc => hn (List.cons.inj hc).2)
    · intro m hm m' hm' heq
      subst m'
      obtain ⟨n,_,rfl⟩ := List.mem_map.mp hm'
      exact he (((matchingSpec _ _).mp hm).1.subset (by simp))

theorem avoidFilter (E : List Edge) (p : Edge → Bool) :
    (matchings E).filter (fun m => m.all p) = matchings (E.filter p) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [matchings, List.filter_append, ih, List.filter_map]
    cases he : p e with
    | false => simp [Function.comp_def, he]
    | true =>
      rw [List.filter_cons_of_pos he, matchings, ← ih]
      simp [Function.comp_def, he, List.filter_filter, Bool.and_comm]

theorem totalAppend (w : Edge → R) (M N : List (List Edge)) :
    total w (M ++ N) = total w M + total w N := by
  induction M with
  | nil => simp [total]; grind
  | cons m ms ih => rw [List.cons_append, total, ih, total]; grind

theorem totalCons (w : Edge → R) (e : Edge) (M : List (List Edge)) :
    total w (M.map (e :: ·)) = w e * total w M := by
  induction M with
  | nil => simp [total]; grind
  | cons m ms ih => rw [List.map_cons, total, mass, ih, total]; grind

theorem partitionDeletion (w : Edge → R) (e : Edge) (E : List Edge) :
    Z w (e::E) = Z w E + w e * Z w (E.filter (apart e)) := by
  unfold Z
  rw [matchings, totalAppend, totalCons, avoidFilter]

theorem markedDeletion (w : Edge → R) {e : Edge} {E : List Edge} (he : e ∉ E) :
    forced w e E = w e * Z w (E.filter (apart e)) := by
  have h : (matchings E).filter (fun m => m.contains e) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m hm ht
    exact he (((matchingSpec _ _).mp hm).1.subset (List.contains_iff_mem.mp ht))
  unfold forced Z
  rw [matchings, List.filter_append, h, List.nil_append, List.filter_eq_self.mpr,
    totalCons, avoidFilter]
  intro m hm
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hm
  simp

end PHYS437.BridgeReversal
