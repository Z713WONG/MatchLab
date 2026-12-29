import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace PHYS437.PoseCompetition

inductive Angle | sixty | ninety

def Angle.k : Angle → ℝ
  | .sixty => 2
  | .ninety => 1

/-- Unpenalized assignment integrals. For a bridge, each entry is the full
    chart integral including molecular activities, before the factor 1/2.
    Symmetry identifies other edges with AB. -/
structure Table where
  empty : ℝ
  a : ℝ
  b : ℝ
  ab : ℝ
  bc : ℝ
  abc : ℝ
  xA : ℝ
  xB : ℝ
  yA : ℝ
  yB : ℝ

structure Bath where
  x : ℝ
  y : ℝ
  l : ℝ
  c : ℝ

def Table.bath (m : Table) : Bath :=
  ⟨(m.xA + m.xB)/2, (m.yA + m.yB)/2, m.empty + m.a + m.b + m.ab,
    m.b + m.ab + m.bc + m.abc⟩

inductive Edge | AB | AC | BC

/-- No bridge and three independent singleton flags, or one bridge,
    one possible spectator and the chosen anchor. -/
inductive State
  | singles (a b c : Bool)
  | bridge (edge : Edge) (spectator anchor : Bool)

def mass (m : Table) (a e : ℝ) : State → ℝ
  | .singles false false false => m.empty
  | .singles true false false => m.a
  | .singles false true false => m.b
  | .singles false false true => a*m.b
  | .singles true true false => m.ab
  | .singles true false true => a*m.ab
  | .singles false true true => a*m.bc
  | .singles true true true => a*m.abc
  | .bridge edge s i =>
      let w := if s then (if i then m.yB else m.yA) else (if i then m.xB else m.xA)
      let pen := match edge with | .AB => if s then a else 1 | _ => a
      e * pen * w / 2

def both (f : Bool → ℝ) : ℝ := f false + f true

def sectors (g : Angle) (f : State → ℝ) : ℝ × ℝ × ℝ :=
  let edge := fun d => both fun s => both fun i => f (.bridge d s i)
  (edge .AB, edge .AC + (match g with | .sixty => edge .BC | .ninety => 0),
   both fun i => both fun j => both fun h => f (.singles i j h))

def P (m : Bath) (a : ℝ) := m.x + a*m.y
def Q (g : Angle) (m : Bath) (a : ℝ) := g.k*a*(m.x + m.y)
def L (m : Bath) (a : ℝ) := m.l + a*m.c

theorem enumerate (g : Angle) (m : Table) (a e : ℝ) :
    sectors g (mass m a e) = (e*P m.bath a, e*Q g m.bath a, L m.bath a) := by
  cases g <;> simp [sectors, both, mass, P, Q, L, Table.bath, Angle.k] <;>
    constructor <;> first | ring1 | constructor <;> ring

def Z (g : Angle) (m : Bath) (a e : ℝ) := e*(P m a + Q g m a) + L m a
def p (g : Angle) (m : Bath) (a e : ℝ) := e*P m a / Z g m a e
def t (g : Angle) (m : Bath) (a e : ℝ) := e*(P m a + Q g m a) / Z g m a e
def share (g : Angle) (m : Bath) (a : ℝ) := P m a / (P m a + Q g m a)

def Good (m : Bath) := 0 < m.x ∧ 0 < m.y ∧ 0 < m.l ∧ 0 < m.c

theorem denom (g : Angle) {m : Bath} {a e : ℝ} (h : Good m) (ha : 0 < a) (he : 0 < e) :
    0 < Z g m a e := by
  obtain ⟨hx,hy,hl,hc⟩ := h
  cases g <;> unfold Z P Q L <;> simp only [Angle.k] <;> positivity

structure Poly where
  c : ℝ
  b : ℝ
  d : ℝ

def Poly.atX (q : Poly) (a : ℝ) := q.c + q.b*a + q.d*a^2

def formation (m n : Bath) : Poly :=
  ⟨n.x*m.l - m.x*n.l, n.x*m.c + n.y*m.l - (m.x*n.c + m.y*n.l), n.y*m.c - m.y*n.c⟩

def tilt (g : Angle) (m n : Bath) := g.k * (n.x*m.y - m.x*n.y)

def selected (g : Angle) (m n : Bath) : Poly :=
  let r := formation m n
  ⟨r.c, r.b + tilt g m n, r.d - tilt g m n⟩

def slope (g : Angle) (m : Bath) := m.y + g.k * (m.x + m.y)
def total (g : Angle) (m n : Bath) : Poly :=
  ⟨n.x*m.l - m.x*n.l, n.x*m.c + slope g n*m.l - (m.x*n.c + slope g m*n.l),
    slope g n*m.c - slope g m*n.c⟩

theorem share_det (g : Angle) (m n : Bath) (a : ℝ) :
    P n a * Q g m a - P m a * Q g n a = a*(1-a)*tilt g m n := by
  unfold P Q tilt
  ring

theorem delta (g : Angle) {m n : Bath} {a e : ℝ} (hm : Good m) (hn : Good n)
    (ha : 0 < a) (he : 0 < e) :
    p g n a e - p g m a e =
      e*((formation m n).atX a + e*(a*(1-a)*tilt g m n)) / (Z g n a e * Z g m a e) ∧
    t g n a e - t g m a e = e*(total g m n).atX a / (Z g n a e * Z g m a e) := by
  have h := (denom g hm ha he).ne'
  have j := (denom g hn ha he).ne'
  constructor
  · unfold p
    rw [div_sub_div _ _ j h]
    congr 1
    unfold Z P Q L Poly.atX formation tilt
    ring
  · unfold t
    rw [div_sub_div _ _ j h]
    congr 1
    unfold Z P Q L Poly.atX total slope
    ring

theorem delta_one (g : Angle) {m n : Bath} {a : ℝ} (hm : Good m) (hn : Good n)
    (ha : 0 < a) :
    p g n a 1 - p g m a 1 = (selected g m n).atX a / (Z g n a 1 * Z g m a 1) := by
  rw [(delta g hm hn ha zero_lt_one).1]
  congr 1
  unfold Poly.atX selected
  ring

end PHYS437.PoseCompetition
