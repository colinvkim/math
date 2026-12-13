import Std.Tactic

/-!
Linear arithmetic for the detour lemma and the exterior path argument.
The graph-to-profile reduction, including the existence of the prescribed
paths, is mathematical input. Lengths in this file are actual edge counts.
-/

namespace Detour

/-- At one end, h is the length assigned to this bag. a,b are the longest
paths to the two boundary vertices avoiding the other one. c,d allow both.
The middle portion starts at the first boundary vertex. -/
structure Profile where
  h : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Flexible (x : Profile) : Prop := 2 * x.h ≤ 5 * (x.a + x.b)

def Regular (x : Profile) : Prop :=
  2 * x.h ≤ 5 * (x.a + x.c) ∧ 2 * x.h ≤ 5 * (x.b + x.d) ∧
  x.a ≤ x.c ∧ x.b ≤ x.d

/-- Append the unused boundary vertex with weight n/6. The first branch
comes from deleting that new edge on a retaining cycle, the second from
a retaining cycle avoiding the edge. -/
def Appended (x : Profile) : Prop :=
  ∀ n : Nat, 0 < n →
    12 * x.h ≤ 30 * (x.a + x.b) + 3 * n ∨
    12 * x.h + 2 * n ≤ 30 * (x.b + x.d)

theorem avoidance {x : Profile} (hv : ¬ Flexible x) (h : Appended x) :
    2 * x.h ≤ 2 * x.a + 5 * x.b + 3 * x.d := by
  unfold Flexible at hv
  let n := 2 * (2 * x.h - 5 * (x.a + x.b)) - 1
  have hn : 0 < n := by unfold n; omega
  have hh := h n hn
  unfold n at hh
  omega

/-- The two ways of using disjoint matching links. At least one end of
each concatenation avoids its unused boundary vertex. -/
def Matching (x y : Profile) (D : Nat) : Prop :=
  (x.a + y.c ≤ D ∧ x.c + y.a ≤ D ∧ x.b + y.d ≤ D ∧ x.d + y.b ≤ D) ∨
  (x.a + y.d ≤ D ∧ x.c + y.b ≤ D ∧ x.b + y.c ≤ D ∧ x.d + y.a ≤ D)

theorem matching_flip {x y : Profile} {D : Nat} (h : Matching x y D) :
    Matching y x D := by
  unfold Matching at *
  omega

/-- Cases for two regular ends. In order, a zero middle length, disjoint
pairs, one shared vertex off the middle, one shared vertex on the middle
(in its three possible positions), and equal pairs in opposite order. -/
def Geometry (x y : Profile) (M D : Nat) : Prop :=
  M = 0 ∨
  x.c + x.d + y.c + y.d ≤ 2 * D ∨
  (M + x.c + y.a ≤ D ∧ M + x.a + y.c ≤ D) ∨
  (x.c + y.d ≤ D ∧ Appended y) ∨
  (x.d + y.c ≤ D ∧ Appended x) ∨
  (x.d + y.d ≤ D ∧ Appended x ∧ Appended y) ∨
  (x.b + y.c ≤ D ∧ x.d + y.a ≤ D ∧ Appended x)

private theorem mixed {x y : Profile} {M D : Nat}
    (xv : Flexible x) (yr : Regular y)
    (hm : M + x.a + y.a ≤ D) (hk : Matching x y D) :
    x.h + y.h + M ≤ 5 * D := by
  unfold Flexible at xv
  unfold Regular at yr
  unfold Matching at hk
  omega

private theorem paired {x y : Profile} {M D : Nat}
    (xv : ¬ Flexible x) (yv : ¬ Flexible y) (xr : Regular x) (yr : Regular y)
    (hm : M + x.a + y.a ≤ D) (hk : Matching x y D) (hg : Geometry x y M D) :
    x.h + y.h + M ≤ 5 * D := by
  unfold Regular at xr yr
  rcases hg with h | h | h | ⟨h,ay⟩ | ⟨h,ax⟩ | ⟨h,ax,ay⟩ | ⟨h,j,ax⟩
  · unfold Matching at hk
    omega
  · omega
  · omega
  · have := avoidance yv ay
    omega
  · have := avoidance xv ax
    omega
  · have hx := avoidance xv ax
    have hy := avoidance yv ay
    omega
  · have := avoidance xv ax
    omega

/-- The four end-type combinations in one interval of bags. The second
middle path inequality uses the complementary pair of boundary vertices.
The graph supplies the hypotheses by disjoint links and the weighted
three-path theorem. -/
theorem interval {x y : Profile} {M D : Nat}
    (hx : Flexible x ∨ Regular x) (hy : Flexible y ∨ Regular y)
    (hm : M + x.a + y.a ≤ D) (hc : x.b + y.b ≤ D)
    (hk : Matching x y D) (hg : ¬ Flexible x → ¬ Flexible y → Geometry x y M D) :
    x.h + y.h + M ≤ 5 * D := by
  by_cases xv : Flexible x
  · rcases hy with yv | yr
    · unfold Flexible at xv yv
      omega
    · exact mixed xv yr hm hk
  have xr := hx.resolve_left xv
  by_cases yv : Flexible y
  · have := mixed yv xr (M := M) (by omega) (matching_flip hk)
    omega
  exact paired xv yv xr (hy.resolve_left yv) hm hk (hg xv yv)

/-- A directed list of groups of consecutive contacts. A step includes
the internal gaps of its source group and its outgoing boundary gap.
n counts original contacts, c counts edge length and w sums each
group's source width once. -/
inductive Runs : Nat → Nat → Nat → Nat → Nat → Prop
  | empty (x : Nat) : Runs x x 0 0 0
  | step {x y z n c w r g : Nat} :
      0 < r → x + y + 20 * r ≤ 10 * g → Runs y z n c w →
      Runs x z (r + n) (g + c) (x + w)

private theorem run_sum {x y n c w : Nat} (h : Runs x y n c w) :
    2 * w + y + 20 * n ≤ 10 * c + x := by
  induction h with
  | empty => omega
  | step _ _ _ _ => omega

theorem run_cycle {x n c w : Nat} (h : Runs x x n c w) :
    w + 10 * n ≤ 5 * c := by
  have := run_sum h
  omega

def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_upper {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    have h₁ := h i (by simp)
    have h₂ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [total, List.map_cons, List.sum_cons] at h₂ ⊢
    exact Nat.add_le_add h₁ h₂

private theorem total_constant {α : Type} (xs : List α) (k : Nat) :
    total xs (fun _ => k) = k * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at ih ⊢
    omega

private theorem total_swap {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    total xs (fun i => total ys (f i)) =
    total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [total_constant, Nat.zero_mul]
  | cons i xs ih =>
    rw [show total (i :: xs) (fun i => total ys (f i)) =
      total ys (f i) + total xs (fun i => total ys (f i)) from rfl, ih]
    exact (total_add ys (f i) (fun j => total xs (fun i => f i j))).symm

/-- The abstract charging step. The rows are path vertices, the columns
are retained contacts. The graph argument supplies a lower row bound,
an upper column bound, a budget of discarded labels, and a closed run
sequence whose weight dominates the retained total. -/
theorem coverage {α β : Type} (vertices : List α) (retained : List β)
    (incidence : α → β → Nat) (loss : α → Nat) (width : β → Nat)
    {k a c x w : Nat}
    (rows : ∀ i ∈ vertices, k ≤ 4 + loss i + total retained (incidence i))
    (cols : ∀ j ∈ retained, total vertices (fun i => incidence i j) ≤ width j + 3)
    (budget : total vertices loss + retained.length ≤ a)
    (kept : total retained width ≤ w) (runs : Runs x x a c w) :
    k * vertices.length + 7 * a ≤ 5 * c + 4 * vertices.length := by
  have hr := total_upper (xs := vertices) (f := fun _ => k)
    (g := fun i => 4 + loss i + total retained (incidence i)) rows
  have hc := total_upper (xs := retained)
    (f := fun j => total vertices (fun i => incidence i j)) (g := fun j => width j + 3) cols
  rw [total_constant, total_add, total_add, total_constant, total_swap] at hr
  rw [total_add, total_constant] at hc
  have := run_cycle runs
  omega

/-- Consequence of the exterior path estimate for the largest fragment.
The statement avoids truncated subtraction by moving all losses across. -/
theorem fragment {k s a Q c : Nat}
    (hs : s < k) (ha : k ≤ a) (hc : c ≤ s * (Q + 1))
    (hp : k * Q + 7 * a ≤ 5 * c + 4 * Q) :
    k ≤ 5 * s + 3 := by
  apply Classical.byContradiction
  intro h
  have hi := Nat.mul_le_mul_right Q (show 5 * s + 4 ≤ k by omega)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hc hi
  omega

/-- Adding a single universal vertex increases the intersection by one
in the two-path case. A separate slot count supplies the quadratic bound. -/
theorem sixth {k t : Nat} (hs : k ≤ t * t)
    (hb : k ≤ 5 * t + 3 ∨ k + 1 ≤ 5 * (t + 1) + 3) :
    k ≤ 6 * t := by
  by_cases h : 7 ≤ t
  · omega
  exact Nat.le_trans hs (Nat.mul_le_mul_right t (show t ≤ 6 by omega))

/-- Fractional two-sided incidence bound for (156). A matrix cell
either spends a row allowance, a column allowance, or one of the
available resources. All entries are in integer units. Each resource
is shared by all cells and has capacity unit. -/
theorem two_sided {α β γ : Type} (rows : List α) (cols : List β) (slots : List γ)
    (left right : α → β → Nat) (useSlot : α → β → γ → Nat)
    {unit s : Nat}
    (cells : ∀ i ∈ rows, ∀ j ∈ cols,
      unit ≤ left i j + right i j + total slots (useSlot i j))
    (row : ∀ i ∈ rows, total cols (left i) ≤ s)
    (col : ∀ j ∈ cols, total rows (fun i => right i j) ≤ s)
    (resource : ∀ t ∈ slots,
      total rows (fun i => total cols (fun j => useSlot i j t)) ≤ unit) :
    unit * (rows.length * cols.length) ≤
       s * rows.length + s * cols.length + unit * slots.length := by
  have perRow (i : α) (hi : i ∈ rows) :
      unit * cols.length ≤ s + total cols (right i) +
        total slots (fun t => total cols (fun j => useSlot i j t)) := by
    have h := total_upper (xs := cols) (f := fun _ => unit)
      (g := fun j => left i j + right i j + total slots (useSlot i j)) (cells i hi)
    rw [total_constant, total_add, total_add, total_swap] at h
    have := row i hi
    omega
  have all := total_upper (xs := rows) (f := fun _ => unit * cols.length)
    (g := fun i => s + total cols (right i) +
        total slots (fun t => total cols (fun j => useSlot i j t))) perRow
  rw [total_constant, total_add, total_add, total_constant,
      total_swap rows cols right, total_swap rows slots] at all
  have hc := total_upper (xs := cols) (f := fun j => total rows (fun i => right i j))
    (g := fun _ => s) col
  have hs := total_upper (xs := slots)
    (f := fun t => total rows (fun i => total cols (fun j => useSlot i j t)))
    (g := fun _ => unit) resource
  rw [total_constant] at hc hs
  rw [Nat.mul_assoc, Nat.mul_comm cols.length rows.length] at all
  omega

end Detour
