import Std.Tactic
import Amplifier.Detour
import Amplifier.Half
import Amplifier.Strict

/-!
An arithmetic certificate for the four-state upper bound in NOTES.md.
The inputs are the local edge-incidence conditions. The reduction from
graph cycles to these conditions and the lower bound are on paper.
-/

namespace Amplifier

/-- A boundary has two through channels. The z channel may be absent
with z still available or already used, or present with U or V absent. -/
inductive State
  | free | spent | offU | offV
  deriving DecidableEq

open State

def phi : State → Nat
  | free => 3
  | spent => 7
  | offU => 4
  | offV => 6

/-- No boundary crossing signifies an extreme piece of a cycle. -/
abbrev Side := Option State

def entry : Side → Nat
  | none => 3
  | some x => phi x

def exitCost : Side → Nat
  | none => 7
  | some x => phi x

def bonus : Side → Nat
  | some offU | some offV => 1
  | _ => 0

def missU : Side → Nat
  | some offU | none => 1
  | _ => 0

def missV : Side → Nat
  | some offV | none => 1
  | _ => 0

/-- Degree in the piece of its left z vertex, conditional on the state. -/
def left : Side → Nat → Prop
  | none, d | some free, d => d = 0 ∨ d = 2
  | some spent, d => d = 0
  | some offU, d | some offV, d => d = 1

/-- Degree in the piece of its right z vertex. -/
def right : Side → Nat → Prop
  | none, d => d = 0 ∨ d = 2
  | some free, d => d = 0
  | some spent, d => d = 2
  | some offU, d | some offV, d => d = 1

/-- The seven variables select edges LU, UC, CB, BV, VR, LB, CR.
Each occupied private vertex has total degree two, including any
longitudinal edges. In the offV to offU transition, LU would link
the two inputs and VR the two outputs. Both are forbidden. Where
just one boundary is crossed, a direct edge joining the crossings
must be the entire path in that piece. Other connectivity tests
are deliberately relaxed. -/
def Step (x y : Side) (w : Nat) : Prop :=
  ∃ lu uc cb bv vr lb cr : Nat,
    lu ≤ 1 ∧ uc ≤ 1 ∧ cb ≤ 1 ∧ bv ≤ 1 ∧ vr ≤ 1 ∧ lb ≤ 1 ∧ cr ≤ 1 ∧
    left x (lu + lb) ∧ right y (vr + cr) ∧
    (lu + uc = missU x + missU y ∨
      (lu + uc = 0 ∧ missU x + missU y = 2)) ∧
    (vr + bv = missV x + missV y ∨
      (vr + bv = 0 ∧ missV x + missV y = 2)) ∧
    (uc + cb + cr = 0 ∨ uc + cb + cr = 2) ∧
    (lb + cb + bv = 0 ∨ lb + cb + bv = 2) ∧
    (x = some offV → y = some offU → lu = 0 ∧ vr = 0) ∧
    (x = some offV → y = none → lu = 1 → w = 3) ∧
    (x = none → y = some offU → vr = 1 → w = 3) ∧
    w = 3 * lu + uc + 2 * cb + bv + 3 * vr

theorem step_bound {x y : Side} {w : Nat} (h : Step x y w) :
    w + entry x ≤ 4 + exitCost y := by
  obtain ⟨lu, uc, cb, bv, vr, lb, cr, h⟩ := h
  rcases x with _ | (_ | _ | _ | _) <;>
    rcases y with _ | (_ | _ | _ | _) <;>
    simp only [entry, exitCost, phi, left, right, missU, missV,
      true_implies, and_true] at h ⊢ <;> omega

/-- Concatenation with a consistent state at each boundary. -/
inductive Chain : Side → Side → Nat → Nat → Prop
  | single {x y : Side} {w : Nat} : Step x y w → Chain x y 1 w
  | extend {x z : Side} {y : State} {m w v : Nat} :
      Chain x (some y) m w → Step (some y) z v → Chain x z (m + 1) (w + v)

theorem chain_bound {x y : Side} {m w : Nat} (h : Chain x y m w) :
    w + entry x ≤ 4 * m + exitCost y := by
  induction h with
  | single h => exact step_bound h
  | extend _ hs ih =>
    have := step_bound hs
    simp only [entry, exitCost] at this ih ⊢
    omega

/-- The end edges contribute one exactly when the z channel is used. -/
theorem with_ends {x y : Side} {m w : Nat} (h : Chain x y m w) :
    w + bonus x + bonus y ≤ 4 * m + 4 := by
  have ht := chain_bound h
  have hx : bonus x + 3 ≤ entry x := by rcases x with _ | (_ | _ | _ | _) <;> decide
  have hy : exitCost y + bonus y ≤ 7 := by rcases y with _ | (_ | _ | _ | _) <;> decide
  omega

/-- A first LU/VR pair followed by LBVR and a trivial U passage. -/
theorem attained (m : Nat) : Chain (some offU) (some offV) (m + 1) (4 * m + 6) := by
  induction m with
  | zero =>
    apply Chain.single
    exact ⟨1, 0, 0, 0, 1, 0, 0, by simp [left, right, missU, missV]⟩
  | succ m ih =>
    have hs : Step (some offV) (some offV) 4 :=
      ⟨0, 0, 0, 1, 1, 1, 0, by simp [left, right, missU, missV]⟩
    rw [show 4 * (m + 1) + 6 = 4 * m + 6 + 4 by omega]
    exact Chain.extend ih hs

/-- Every rational strictly above 2/5 is beaten for some positive m. -/
theorem no_larger_ratio (a b : Nat) (hb : 0 < b) (h : 2 * b < 5 * a) :
    ∃ m : Nat, 0 < m ∧ ∀ (x y : Side) (d w : Nat), d ≤ m → Chain x y d w →
      (w + bonus x + bonus y) * b < (10 * m + 2) * a := by
  refine ⟨2 * b + 1, by omega, ?_⟩
  intro x y d w hd hc
  have hbound := with_ends hc
  have hw := Nat.mul_le_mul_right b
    (show w + bonus x + bonus y ≤ 4 * (2 * b + 1) + 4 by omega)
  have hg := Nat.mul_le_mul_left (2 * b + 1) (show 2 * b + 1 ≤ 5 * a by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc] at hw hg ⊢
  rw [Nat.mul_left_comm b 2 b, Nat.mul_left_comm b 5 a] at hg
  omega

end Amplifier
