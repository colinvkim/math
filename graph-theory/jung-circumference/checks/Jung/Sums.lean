import Jung.Options

/-! Sums over all thresholds, including the common loss at the base levels. -/
namespace Jung
open Classical
variable {ι V : Type} {k : Nat}

theorem range_add (r s : Nat) (f : Nat → Nat) :
    total (List.range (r+s)) f = total (List.range r) f +
      total (List.range s) (fun j => f (r+j)) := by
  simp [total, List.range_add, Function.comp_def]

theorem range_ind (n r a : Nat) :
    total (List.range n) (fun j => ind (r+j < a)) = min n (a-r) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := range_add n 1 (fun j => ind (r+j < a))
    change total (List.range (n+1)) _ = _ + (ind (r+(n+0) < a) + 0) at h
    rw [h, ih, Nat.add_zero n]
    by_cases e : r+n < a
    · rw [yes e]
      omega
    · rw [no e]
      omega

theorem all_levels {α : Type} (xs : List α) (f : α → Nat) (n r : Nat) :
    total (List.range n) (fun j => total xs (fun v => ind (r+j < f v))) =
      total xs (fun v => min n (f v-r)) := by
  rw [total_flip]
  simp only [range_ind]

namespace Options
variable (R : Options ι V k)

def count (j : Nat) : Nat := (R.vertices.filter (fun v => decide (j < R.height v))).length

theorem count_eq (j : Nat) :
    R.count j = total R.vertices (fun v => ind (j < R.height v)) := by
  unfold count
  generalize R.vertices = vs
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    change _ = ind (j < R.height w) + total vs _
    split
    · next h => rw [List.length_cons,ih,yes h]; omega
    · next h => rw [ih,no h]; omega

theorem decreasing {j t : Nat} (le : j ≤ t) : R.count t ≤ R.count j := by
  rw [R.count_eq,R.count_eq]
  apply total_mono
  intro w _
  by_cases h : t < R.height w
  · rw [yes h,yes (show j < R.height w by omega)]
    omega
  · rw [no h]
    omega

theorem room {p j : Nat} (cap : ∀ w, R.height w + 3 ≤ p) (hit : 0 < R.count j) :
    j + 4 ≤ p := by
  apply Classical.byContradiction
  intro bad
  have z : total R.vertices (fun w => ind (j < R.height w)) = 0 := by
    apply total_zero
    intro w _
    have := cap w
    exact no (by omega)
  rw [R.count_eq, z] at hit
  omega

/-- The threshold r separates the prefix j<r with at least r high
vertices from the tail containing at most r high vertices per level. -/
def Cut (r : Nat) : Prop :=
  (∀ j, j < r → r ≤ R.count j) ∧ R.count r ≤ r

theorem cutoff {p : Nat} (cap : ∀ w, R.height w + 3 ≤ p) :
    ∃ r ≤ p, R.Cut r := by
  have walk (fuel i : Nat) (sum : i + fuel = p) (lo : ∀ j, j < i → i ≤ R.count j) :
      ∃ r ≤ p, R.Cut r := by
    induction fuel generalizing i with
    | zero =>
      have no : R.count i ≤ i := by
        apply Classical.byContradiction
        intro bad
        have := R.room (j:=i) cap (by omega)
        omega
      exact ⟨i,by omega,lo,no⟩
    | succ fuel ih =>
      by_cases done : R.count i ≤ i
      · exact ⟨i,by omega,lo,done⟩
      · refine ih (i+1) (by omega) ?_
        intro j hj
        exact Nat.le_trans (Nat.lt_of_not_ge done) (R.decreasing (by omega))
  exact walk p 0 (by omega) (by omega)

noncomputable def fee (r : Nat) : Nat := total R.vertices (fun v => R.height v-r)

theorem fees {p r s : Nat} (cap : ∀ w, R.height w + 3 ≤ p) (sum : r+s = p) :
    total (List.range s) (fun j => R.count (r+j)) = R.fee r := by
  have eq : (fun j => R.count (r+j)) =
      (fun j => total R.vertices (fun v => ind (r+j < R.height v))) :=
    funext (fun _ => R.count_eq _)
  have e : (fun v => min s (R.height v - r)) = (fun v => R.height v - r) := by
    funext v
    have := cap v
    omega
  rw [eq, all_levels, e]
  rfl

noncomputable def gains (plan : ι → Nat × Nat) (j : Nat) : Nat :=
  total R.xs (fun i => score (plan i) j)

noncomputable def bonus (z : Nat × Nat) : Nat := z.1 + z.2 + 2 * score z 0

theorem gains_sum (plan : ι → Nat × Nat) (p : Nat) :
    total (List.range p) (R.gains plan) + 2 * R.gains plan 0 ≤
      total R.xs (fun i => bonus (plan i)) := by
  unfold gains
  rw [total_flip, ← total_mul, ← total_add]
  apply total_mono
  intro i _
  have u := range_ind p 0 (plan i).1
  have v := range_ind p 0 (plan i).2
  simp only [Nat.zero_add, Nat.sub_zero] at u v
  unfold bonus
  apply Nat.add_le_add_right
  simp only [score, total_add, u, v]
  omega


theorem prefix_gain {e r : Nat} (hk : 3 ≤ k) (contacts : R.xs.length ≤ k+e)
    (cut : R.Cut r) {plan : ι → Nat × Nat} (best : ∀ i, R.best i (plan i)) :
    r*k ≤ total (List.range r) (R.gains plan) + 2*R.gains plan 0 + 2*e := by
  by_cases z : r = 0
  · subst r
    simp
  by_cases one : r = 1
  · subst r
    have h : k ≤ 3*R.gains plan 0 + 2*e :=
      (R.layer 0).first (R.sound best 0) hk contacts (cut.1 0 (by omega))
    change 1*k ≤ R.gains plan 0 + 0 + 2*R.gains plan 0 + 2*e
    omega
  have bound (j) (hj : j < r) : r*k ≤ r*R.gains plan j + 2*e :=
    (R.layer j).base (R.sound best j) hk contacts (by omega) (cut.1 j hj)
  have h := total_mono (List.range r) (f:=fun _ => r*k)
    (g:=fun j => r*R.gains plan j + 2*e)
    (fun j mem => bound j (List.mem_range.mp mem))
  rw [total_const, total_add, total_mul, total_const, List.length_range,
    Nat.mul_comm (r*k) r, Nat.mul_comm (2*e) r, ← Nat.mul_add] at h
  have := Nat.le_of_mul_le_mul_left h (by omega)
  omega

theorem tail_gain {p r s : Nat} (hk : 3 ≤ k) (pk : k ≤ p)
    (cap : ∀ w, R.height w + 3 ≤ p) (cut : R.Cut r) (sum : r+s = p)
    {plan : ι → Nat × Nat} (best : ∀ i, R.best i (plan i)) :
    k*R.fee r ≤ (p-2)*total (List.range s) (fun j => R.gains plan (r+j)) := by
  have bound (j : Nat) : k * R.count (r+j) ≤ (p-2) * R.gains plan (r+j) := by
    by_cases zero : R.count (r+j) = 0
    · simp [zero]
    have hi := R.room (j:=r+j) cap (by omega)
    have lo := Nat.le_trans (R.decreasing (j:=r) (t:=r+j) (by omega)) cut.2
    exact (R.layer (r+j)).tail (R.sound best _) hk pk
      (show R.count (r+j) + 4 ≤ p by omega)
  have h := total_mono (List.range s) (f:=fun j => k*R.count (r+j))
    (g:=fun j => (p-2)*R.gains plan (r+j)) (fun j _ => bound j)
  rw [total_mul, total_mul, R.fees cap sum] at h
  exact h

/-- End-to-end restoration for the option system. The total contribution
of distinct weighted choices, plus two per surplus contact, replaces the
common charge r and the tail of the excess heights. -/
theorem restore {e p r : Nat} (hk : 3 ≤ k) (pk : k ≤ p)
    (cap : ∀ w, R.height w + 3 ≤ p) (contacts : R.xs.length ≤ k+e)
    (cut : R.Cut r) (rp : r ≤ p)
    {plan : ι → Nat × Nat} (best : ∀ i, R.best i (plan i)) :
    k * ((p-2)*r + R.fee r) ≤
      (p-2) * (2*e + total R.xs (fun i => bonus (plan i))) := by
  have sum : r + (p-r) = p := by omega
  have h := R.prefix_gain hk contacts cut best
  have t := R.tail_gain hk pk cap cut sum best
  have b := R.gains_sum plan p
  have c := range_add r (p-r) (R.gains plan)
  rw [sum] at c
  have paid := Nat.mul_le_mul_left (p-2)
    (show r*k + total (List.range (p-r)) (fun j => R.gains plan (r+j)) ≤
      2*e + total R.xs (fun i => bonus (plan i)) by omega)
  grind

end Options
end Jung
