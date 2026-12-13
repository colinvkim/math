import Std.Tactic

/-! Finite counts for the contact argument. All sums count multiplicities. -/

namespace Jung

open Classical

noncomputable def ind (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem yes {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
@[simp] theorem no {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> omega

def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

variable {α β : Type}

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem total_mul (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

theorem total_const (xs : List α) (a : Nat) :
    total xs (fun _ => a) = a * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

theorem total_mono (xs : List α) {f g : α → Nat} (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem total_zero (xs : List α) {f : α → Nat} (h : ∀ i ∈ xs, f i = 0) :
    total xs f = 0 := by
  have u := total_mono xs (f:=f) (g:=fun _ => 0) (fun i hi => Nat.le_of_eq (h i hi))
  simpa [total_const] using u

theorem total_flip (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    simp [total_const]
  | cons i xs ih =>
    change total ys (f i) + total xs (fun u => total ys (f u)) = total ys (fun j => f i j + total xs (fun u => f u j))
    rw [total_add, ih]

theorem single_le {xs : List α} {i : α} (h : i ∈ xs) (f : α → Nat) :
    f i ≤ total xs f := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    change _ ≤ f j + total xs f
    rcases List.mem_cons.mp h with rfl | hi
    · omega
    · have := ih hi
      omega

theorem total_unique {xs : List α} (nd : xs.Nodup) {p : α → Prop}
    (h : ∀ i ∈ xs, ∀ j ∈ xs, p i → p j → i = j) :
    total xs (fun i => ind (p i)) ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    have nd' := List.nodup_cons.mp nd
    change ind (p i) + total xs (fun j => ind (p j)) ≤ 1
    by_cases hi : p i
    · have z : total xs (fun j => ind (p j)) = 0 := by
        apply total_zero
        intro j hj
        apply no
        intro pj
        have e := h i (by simp) j (by simp [hj]) hi pj
        exact nd'.1 (e ▸ hj)
      rw [z, yes hi]
      omega
    · rw [no hi, Nat.zero_add]
      exact ih nd'.2 (fun j hj k hk => h j (by simp [hj]) k (by simp [hk]))

theorem total_indicator {xs : List α} (nd : xs.Nodup) {p : α → Prop}
    (h : ∀ i ∈ xs, ∀ j ∈ xs, p i → p j → i = j) :
    total xs (fun i => ind (p i)) = ind (∃ i ∈ xs, p i) := by
  by_cases pos : ∃ i ∈ xs, p i
  · rw [yes pos]
    obtain ⟨i, hi, pi⟩ := pos
    have := single_le hi (fun j => ind (p j))
    change ind (p i) ≤ _ at this
    rw [yes pi] at this
    exact Nat.le_antisymm (total_unique nd h) this
  · rw [no pos]
    exact total_zero xs (fun i hi => no (fun pi => pos ⟨i,hi,pi⟩))

end Jung
