import BistarStar.Lower

/-! A small finite consistency test for the eight residual vertices.
    Bits 0 through 7 name vertices, bits 0 through 3 in a label name symbols. -/

namespace BistarStar.Check

/-- 01, 01, 23, 23, 02, 13, 03, 12. -/
def label : ℕ → ℕ
  | 0 | 1 => 3
  | 2 | 3 => 12
  | 4 => 5
  | 5 => 10
  | 6 => 9
  | _ => 6

/-- For each symbol, the vertices whose labels contain it. -/
def holders : ℕ → ℕ
  | 0 => 83
  | 1 => 163
  | 2 => 156
  | _ => 108

def wt (a : ℕ) : ℕ :=
  (a.testBit 0).toNat + (a.testBit 1).toNat +
  (a.testBit 2).toNat + (a.testBit 3).toNat +
  (a.testBit 4).toNat + (a.testBit 5).toNat +
  (a.testBit 6).toNat + (a.testBit 7).toNat

def legal (i m : ℕ) : Bool :=
  !m.testBit i && decide (wt m ≤ 3) &&
  [0,1,2,3].all fun a => (label i).testBit a || decide (2 ≤ wt (m &&& holders a))

def choices (i : ℕ) := (List.range 256).filter (legal i)

/-- Symmetry and the at-least-two condition on nonedges. -/
def compatible (i j m n : ℕ) : Bool :=
  (m.testBit j == n.testBit i) &&
    (m.testBit j || decide (2 ≤ wt (m &&& n) + wt (label i &&& label j)))

def search : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | i+1, old => (choices i).any fun m =>
    (old.all fun p => compatible i p.1 m p.2) && search i ((i,m)::old)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_completion : search 8 [] = false := by decide +kernel

end BistarStar.Check
