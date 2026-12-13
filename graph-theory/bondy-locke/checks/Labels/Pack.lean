import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Weighted pair schedules. A legal step keeps the pair, or changes
within a set containing both labels. Weights are natural numbers.
-/

open Finset
namespace BondyLocke

structure Event (α : Type*) where
  labels : Finset α
  weight : ℕ

variable {α : Type*} [DecidableEq α]

def price (e : Event α) (x y : α) : ℕ :=
  if (x ∈ e.labels ↔ y ∈ e.labels) then 0 else e.weight

inductive Plan : α → α → List (Event α) → ℕ → Prop
  | stop (x y : α) (ne : x ≠ y) : Plan x y [] 0
  | keep {x y : α} {es : List (Event α)} {v : ℕ} (e : Event α)
      (tail : Plan x y es v) : Plan x y (e :: es) (price e x y + v)
  | change {x y u v : α} {es : List (Event α)} {c : ℕ} (e : Event α)
      (ne : x ≠ y) (hx : x ∈ e.labels) (hy : y ∈ e.labels)
      (hu : u ∈ e.labels) (hv : v ∈ e.labels)
      (tail : Plan u v es c) : Plan x y (e :: es) c

def weight : List (Event α) → ℕ
  | [] => 0
  | e :: es => e.weight + weight es

/-- Two distinct entries with sum at most twice the average. -/
theorem mean_pair {t : Finset α} (ht : 2 ≤ t.card) (f : α → ℕ) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ t.card * (f x + f y) ≤ 2 * ∑ i ∈ t, f i := by
  obtain ⟨x, hx, hm⟩ := t.exists_min_image f (card_pos.mp (by omega))
  have he := card_erase_of_mem hx
  obtain ⟨y, hy, hn⟩ := (t.erase x).exists_min_image f (card_pos.mp (by omega))
  obtain ⟨hne, hyt⟩ := mem_erase.mp hy
  refine ⟨x, hx, y, hyt, Ne.symm hne, ?_⟩
  have h : (t.erase x).card * f y ≤ ∑ i ∈ t.erase x, f i := by
    simpa using sum_le_sum hn
  rw [← sum_erase_add t f hx]
  have k : (t.erase x).card + 1 = t.card := by omega
  rw [← k]
  have hterm := Nat.mul_le_mul_left ((t.erase x).card - 1) (hm _ hyt)
  have hp : (t.erase x).card - 1 + 1 = (t.erase x).card := by omega
  have hq : ((t.erase x).card - 1) * f x + f x =
      (t.erase x).card * f x := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hp]
  have hr : ((t.erase x).card - 1) * f y + f y =
      (t.erase x).card * f y := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hp]
  linarith

variable [Fintype α]

/-- A common family of possible last large sets across all thresholds. -/
def Packed (A D : ℕ) (U : Finset (Finset α)) : Prop :=
  (∀ s ∈ U, Fintype.card α ≤ A * s.card) ∧
  ∀ s ∈ U, ∀ t ∈ U, s ≠ t → (s ∩ t).card ≤ D

theorem Packed.sub {A D : ℕ} {U V : Finset (Finset α)}
    (h : Packed A D U) (hv : V ⊆ U) : Packed A D V :=
  ⟨fun s hs => h.1 s (hv hs),
   fun s hs t ht => h.2 s (hv hs) t (hv ht)⟩

theorem packed_union {A D : ℕ} {U : Finset (Finset α)}
    (h : Packed A D U) (hU : U.card ≤ 2 * A)
    (hD : 8 * A * A * D ≤ Fintype.card α) :
    3 * Fintype.card α * U.card ≤ 4 * A * (U.biUnion id).card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert s U hs ih =>
    rw [card_insert_of_notMem hs] at hU ⊢
    rw [biUnion_insert, id_eq]
    have hsub := h.sub (subset_insert s U)
    have hnew := ih hsub (by omega)
    have hsbig := h.1 s (mem_insert_self s U)
    have hover : (s ∩ U.biUnion id).card ≤ U.card * D := by
      rw [inter_biUnion]
      refine card_biUnion_le.trans ?_
      have ht : ∀ t ∈ U, (s ∩ id t).card ≤ D := by
        intro t ht
        apply h.2 s (mem_insert_self s U) t (mem_insert_of_mem ht)
        intro e
        exact hs (e.symm ▸ ht)
      simpa using sum_le_sum ht
    have hsmall : 4 * A * (s ∩ U.biUnion id).card ≤ Fintype.card α := by
      calc
        _ ≤ 4 * A * (2 * A * D) :=
          Nat.mul_le_mul_left _ (hover.trans (Nat.mul_le_mul_right D (by omega)))
        _ = 8 * A * A * D := by ring
        _ ≤ _ := hD
    have hcard := congrArg (fun n => 4 * A * n)
      (card_union_add_card_inter s (U.biUnion id))
    dsimp at hcard
    linarith

theorem packed_card {A D : ℕ} {U : Finset (Finset α)}
    (h : Packed A D U) (hA : 0 < A) (hr : 0 < Fintype.card α)
    (hD : 8 * A * A * D ≤ Fintype.card α) : U.card ≤ 2 * A := by
  by_contra! hlt
  obtain ⟨V, hV, hv⟩ := exists_subset_card_eq (le_of_lt hlt)
  have hbound := packed_union (h.sub hV) (le_of_eq hv) hD
  rw [hv] at hbound
  have hcap := Nat.mul_le_mul_left (4 * A) (card_le_univ (V.biUnion id))
  have hpos := Nat.mul_pos hA hr
  linarith

def advance (A D : ℕ) (U : Finset (Finset α)) (t : Finset α) : Finset (Finset α) :=
  if Fintype.card α ≤ A * t.card then insert t (U.filter fun s => (s ∩ t).card < D)
  else U

theorem packed_advance {A D : ℕ} {U : Finset (Finset α)}
    (h : Packed A D U) (t : Finset α) : Packed A D (advance A D U t) := by
  unfold advance
  split
  next ht =>
    constructor
    · intro s hs
      rcases mem_insert.mp hs with rfl | hmem
      · exact ht
      · exact h.1 s (mem_filter.mp hmem).1
    · intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx'
      · have hz := mem_filter.mp ((mem_insert.mp hy).resolve_left (Ne.symm hne))
        rw [inter_comm]
        exact hz.2.le
      rcases mem_insert.mp hy with rfl | hy'
      · exact (mem_filter.mp hx').2.le
      exact h.2 x (mem_filter.mp hx').1 y (mem_filter.mp hy').1 hne
  exact h

end BondyLocke
