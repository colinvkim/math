import Labels.Suffix

/-! Finite averaging over all doubling thresholds, with integer coefficients. -/

open Finset
namespace BondyLocke

def blend : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, _, _ => 0
  | n+1, d, f => 2^(n+1) * f d + blend n (2*d) f

theorem blend_linear (n d a : ℕ) (f g : ℕ → ℕ) :
    blend n d (fun k => f k * a + g k) =
      blend n d f * a + blend n d g := by
  induction n generalizing d with
  | zero => simp [blend]
  | succ n ih =>
    simp only [blend, ih]
    ring

theorem blend_sum {α : Type*} (n d : ℕ) (s : Finset α) (f : α → ℕ → ℕ) :
    blend n d (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, blend n d (f i) := by
  induction n generalizing d with
  | zero => simp [blend]
  | succ n ih => simp only [blend, ih, mul_sum, sum_add_distrib]

theorem blend_mul (n d a : ℕ) :
    blend n d (fun k => k * a) = n * (d * 2^n) * a := by
  induction n generalizing d with
  | zero => simp [blend]
  | succ n ih =>
    simp only [blend, ih, pow_succ]
    ring

theorem blend_const (n d z : ℕ) :
    blend n d (fun _ => z) ≤ 2 * z * 2^n := by
  induction n generalizing d with
  | zero => simp [blend]
  | succ n ih =>
    rw [blend, pow_succ]
    linarith [ih (2*d)]

theorem blend_toll (n d a : ℕ) :
    blend n d (toll a) ≤ 4 * min a d * 2^n := by
  induction n generalizing d with
  | zero => simp [blend]
  | succ n ih =>
    rw [blend, pow_succ]
    have ht := ih (2*d)
    by_cases h : a < d
    · rw [show toll a d = 2 * a from if_pos h, min_eq_left h.le]
      rw [min_eq_left (by omega : a ≤ 2*d)] at ht
      linarith
    · rw [show toll a d = 0 from if_neg h, min_eq_right (by omega : d ≤ a)]
      have hc := Nat.mul_le_mul_right (2^n) (Nat.mul_le_mul_left 4 (min_le_right a (2*d)))
      linarith

theorem blend_mono (n d : ℕ) (f g : ℕ → ℕ)
    (h : ∀ k, d ≤ k → k ≤ d * 2^n → f k ≤ g k) :
    blend n d f ≤ blend n d g := by
  induction n generalizing d with
  | zero => simp [blend]
  | succ n ih =>
    rw [blend, blend]
    have hu : 2 * d * 2^n = d * 2^(n+1) := by rw [pow_succ]; ring
    have hd : d ≤ d * 2^(n+1) := by
      apply Nat.le_mul_of_pos_right
      positivity
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h d le_rfl hd))
      (ih _ (fun k hk hk' => h k (by omega) (by omega)))

theorem blend_extract {n : ℕ} (hn : 0 < n) (d : ℕ) (f g : ℕ → ℕ)
    (h : blend n d f ≤ blend n d g) :
    ∃ k, d ≤ k ∧ k ≤ d * 2^n ∧ f k ≤ g k := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra! hno
    have hd : d ≤ d * 2^(n+1) := Nat.le_mul_of_pos_right _ (by positivity)
    have h0 := Nat.mul_lt_mul_of_pos_left (hno d le_rfl hd) (by positivity : 0 < 2^(n+1))
    have hu : 2 * d * 2^n = d * 2^(n+1) := by rw [pow_succ]; ring
    have h1 := blend_mono n (2 * d) g f fun k hk hk' =>
      (hno k (by omega) (by omega)).le
    rw [blend, blend] at h
    omega

variable {α : Type*} [DecidableEq α] [Fintype α]

def fringe (A B : ℕ) (t : Finset α) : ℕ :=
  if Fintype.card α ≤ A * t.card then 0
  else if Fintype.card α ≤ B * t.card then 1 else 0

def medium (A B : ℕ) : List (Event α) → ℕ
  | [] => 0
  | e :: es => fringe A B e.labels * e.weight + medium A B es

theorem charge_average {A B d D n : ℕ} {U : Finset (Finset α)} (t : Finset α)
    (hA : 0 < A) (hu : U.card ≤ 2 * A) (he : D = d * 2^n) :
    blend n d (fun k => charge A B d k U t) ≤
      8 * A * D + n * D * fringe A B t := by
  by_cases hb : Fintype.card α ≤ A * t.card
  · simp only [charge, fringe, if_pos hb, mul_zero, add_zero]
    rw [blend_sum n d U (fun s => toll (s ∩ t).card)]
    have ht : ∀ s ∈ U, blend n d (toll (s ∩ t).card) ≤ 4 * D := by
      intro s _
      have hcap := Nat.mul_le_mul_right (2^n)
        (Nat.mul_le_mul_left 4 (min_le_right (s ∩ t).card d))
      linarith [blend_toll n d (s ∩ t).card]
    have hh : (∑ s ∈ U, blend n d (toll (s ∩ t).card)) ≤ U.card * (4 * D) := by
      simpa using sum_le_sum ht
    linarith [Nat.mul_le_mul_right (4 * D) hu]
  simp only [charge, fringe, if_neg hb]
  by_cases h : Fintype.card α ≤ B * t.card
  · have hconst : blend n d (fun k => k) = n * D := by
      simpa [he] using blend_mul n d 1
    simp only [if_pos h, hconst, mul_one]
    omega
  simp only [if_neg h, mul_zero, add_zero]
  have hprod := Nat.mul_le_mul_right D (show 4 ≤ 8 * A by omega)
  linarith [blend_const n d (2 * d)]

theorem budget_average {A B d D n : ℕ} (es : List (Event α))
    (hA : 0 < A) (hr : 0 < Fintype.card α) (he : D = d * 2^n)
    (hD : 8 * A * A * D ≤ Fintype.card α)
    {U : Finset (Finset α)} (hU : Packed A D U) :
    blend n d (fun k => budget A B d D k U es) ≤
      8 * A * D * weight es + n * D * medium A B es := by
  induction es generalizing U with
  | nil =>
    have := blend_const n d 0
    simpa [budget, weight, medium] using this
  | cons e es ih =>
    have hb := charge_average (B := B) e.labels hA (packed_card hU hA hr hD) he
    have ht := ih (packed_advance hU e.labels)
    simp only [budget, weight, medium]
    rw [blend_linear n d e.weight (fun k => charge A B d k U e.labels)
      (fun k => budget A B d D k (advance A D U e.labels) es)]
    linarith [Nat.mul_le_mul_right e.weight hb]

end BondyLocke
