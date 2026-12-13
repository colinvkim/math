import Labels.Pack

/-!
A certificate for an entire suffix. On k possible starting labels
we bound twice the best continuation cost of every pair by the sum
of two label values. This derandomizes the choice at the next event.
-/

open Finset
namespace BondyLocke
variable {α : Type*} [DecidableEq α]

def Support (s : Finset α) (k : ℕ) (es : List (Event α)) (v : ℕ) : Prop :=
  ∃ t ⊆ s, t.card = k ∧ ∃ f : α → ℕ, (∑ z ∈ t, f z) ≤ v ∧
    ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ∃ c, Plan x y es c ∧ 2 * c ≤ f x + f y

theorem Support.pick {s : Finset α} {k v : ℕ} {es : List (Event α)}
    (h : Support s k es v) (hk : 2 ≤ k) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ c, Plan x y es c ∧ k * c ≤ v := by
  obtain ⟨t, ht, hsize, f, hsum, hplan⟩ := h
  obtain ⟨x, hx, y, hy, hne, hp⟩ := mean_pair (ht := hsize.symm ▸ hk) f
  obtain ⟨c, hc, hcost⟩ := hplan x hx y hy hne
  refine ⟨x, ht hx, y, ht hy, c, hc, ?_⟩
  rw [hsize] at hp
  have := Nat.mul_le_mul_left k hcost
  linarith

theorem Support.change {t s : Finset α} {k v : ℕ} {es : List (Event α)}
    (h : Support t k es v) (hk : 2 ≤ k) (e : Event α)
    (ht : t = e.labels) (hs : k ≤ (s ∩ t).card) (w : ℕ) :
    Support s k (e :: es) (w + v) := by
  subst t
  obtain ⟨u, hu, z, hz, c, hc, hcost⟩ := h.pick hk
  obtain ⟨p, hp, hsize⟩ := exists_subset_card_eq hs
  refine ⟨p, fun _ hx => (mem_inter.mp (hp hx)).1, hsize, fun _ => c, ?_, ?_⟩
  · simpa [hsize] using hcost.trans (Nat.le_add_left v w)
  intro x hx y hy hne
  refine ⟨c, Plan.change e hne (mem_inter.mp (hp hx)).2
    (mem_inter.mp (hp hy)).2 hu hz hc, ?_⟩
  change 2 * c ≤ c + c
  omega

theorem price_shift (e : Event α) (t : Finset α) (q : ℕ)
    (h : t.card ≤ q ∨ 2 * (t ∩ e.labels).card ≤ q) :
    ∃ g : α → ℕ, (∑ z ∈ t, g z) ≤ q * e.weight ∧
      ∀ x y, 2 * price e x y ≤ g x + g y := by
  rcases h with h | h
  · refine ⟨fun _ => e.weight, ?_, ?_⟩
    · simpa using Nat.mul_le_mul_right e.weight h
    intro x y
    change 2 * price e x y ≤ e.weight + e.weight
    unfold price
    split <;> omega
  refine ⟨fun z => if z ∈ e.labels then 2 * e.weight else 0, ?_, ?_⟩
  · rw [← sum_filter]
    have ht : (t.filter fun x => x ∈ e.labels) = t ∩ e.labels := by
      ext
      simp
    rw [ht, sum_const_nat (m := 2 * e.weight) (fun _ _ => rfl)]
    linarith [Nat.mul_le_mul_right e.weight h]
  intro x y
  by_cases hx : x ∈ e.labels <;> by_cases hy : y ∈ e.labels <;>
    simp [price, hx, hy]

theorem Support.keep {s : Finset α} {k v : ℕ} {es : List (Event α)}
    (h : Support s k es v) (e : Event α) (q : ℕ)
    (hcost : k ≤ q ∨ 2 * (s ∩ e.labels).card ≤ q) :
    Support s k (e :: es) (q * e.weight + v) := by
  obtain ⟨t, ht, hsize, f, hsum, hplan⟩ := h
  obtain ⟨g, hg, hshift⟩ := price_shift e t q
    (hcost.imp (fun h => hsize.le.trans h) (fun h =>
      (Nat.mul_le_mul_left 2 (card_le_card (inter_subset_inter_right ht))).trans h))
  refine ⟨t, ht, hsize, fun x => g x + f x, ?_, ?_⟩
  · rw [sum_add_distrib]
    exact Nat.add_le_add hg hsum
  intro x hx y hy hne
  obtain ⟨c, hc, hbill⟩ := hplan x hx y hy hne
  refine ⟨_, Plan.keep e hc, ?_⟩
  have := hshift x y
  dsimp
  omega

variable [Fintype α]

def toll (a k : ℕ) : ℕ := if a < k then 2 * a else 0

def charge (A B d k : ℕ) (U : Finset (Finset α)) (t : Finset α) : ℕ :=
  if Fintype.card α ≤ A * t.card then ∑ s ∈ U, toll (s ∩ t).card k
  else if Fintype.card α ≤ B * t.card then k else 2 * d

def budget (A B d D k : ℕ) (U : Finset (Finset α)) : List (Event α) → ℕ
  | [] => 0
  | e :: es => charge A B d k U e.labels * e.weight +
    budget A B d D k (advance A D U e.labels) es

/-- The support certificate for a fixed threshold and any finite event list. -/
theorem supported {A B d D k : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hd : Fintype.card α / B ≤ d) (hD : A * D ≤ Fintype.card α)
    (hk : 2 ≤ k) (hkD : k ≤ D) (U : Finset (Finset α)) (s : Finset α)
    (hsU : s ∈ U) (hs : Fintype.card α ≤ A * s.card) (es : List (Event α)) :
    Support s k es (budget A B d D k U es) := by
  induction es generalizing U s with
  | nil =>
    have hcard := hkD.trans (Nat.le_of_mul_le_mul_left (hD.trans hs) hA)
    obtain ⟨p, hp, hsize⟩ := exists_subset_card_eq hcard
    exact ⟨p, hp, hsize, fun _ => 0, by simp,
      fun x _ y _ hne => ⟨0, Plan.stop x y hne, by simp⟩⟩
  | cons e es ih =>
    rw [budget]
    by_cases ht : Fintype.card α ≤ A * e.labels.card
    · by_cases hmeet : k ≤ (s ∩ e.labels).card
      · exact (ih (advance A D U e.labels) e.labels
          (by simp [advance, ht]) ht).change hk e rfl hmeet _
      have hstay : s ∈ advance A D U e.labels := by
        have hsmall : (s ∩ e.labels).card < D := by omega
        simp [advance, ht, hsU, hsmall]
      apply (ih _ s hstay hs).keep
      right
      rw [charge, if_pos ht]
      have hsingle := single_le_sum (f := fun u : Finset α => toll (u ∩ e.labels).card k)
        (fun _ _ => Nat.zero_le _) hsU
      simpa only [toll, if_pos (not_le.mp hmeet)] using hsingle
    have hstay : s ∈ advance A D U e.labels := by simp [advance, ht, hsU]
    apply (ih _ s hstay hs).keep
    rw [charge, if_neg ht]
    split
    · exact Or.inl le_rfl
    next hsmall =>
      right
      have he : e.labels.card ≤ Fintype.card α / B := by
        rw [Nat.le_div_iff_mul_le hB, mul_comm]
        exact le_of_not_ge hsmall
      exact Nat.mul_le_mul_left 2 ((card_le_card inter_subset_right).trans (he.trans hd))

end BondyLocke
