import Labels.Dyad

/-!
The explicit label threshold. With b a positive integer, the cost
is at most two b-ths of the total event weight, uniformly in the
length of the list.
-/

open Finset
namespace BondyLocke
variable {α : Type*} [Fintype α]

def grow (b A : ℕ) : ℕ := 16 * A * A * 2^(8 * b * A)

def scale (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => grow b (scale b j)

def threshold (b : ℕ) : ℕ := 2 * scale b b

theorem grow_ge (b A : ℕ) : A ≤ grow b A := by
  by_cases h : A = 0
  · simp [h]
  have hp : 0 < A := by omega
  unfold grow
  exact (show A ≤ 16 * A by omega).trans
    ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem scale_mono (b : ℕ) : Monotone (scale b) :=
  monotone_nat_of_le_succ fun j => grow_ge b (scale b j)

def marked (A : ℕ) : List (Event α) → ℕ
  | [] => 0
  | e :: es =>
    (if Fintype.card α ≤ A * e.labels.card then e.weight else 0) + marked A es

theorem marked_le (A : ℕ) (es : List (Event α)) : marked A es ≤ weight es := by
  induction es with
  | nil => simp [marked, weight]
  | cons e es ih =>
    rw [marked, weight]
    split <;> omega

theorem marked_diff {A B : ℕ} (h : A ≤ B) (es : List (Event α)) :
    marked A es + medium A B es = marked B es := by
  induction es with
  | nil => simp [marked, medium]
  | cons e es ih =>
    have := Nat.mul_le_mul_right e.labels.card h
    rw [marked, medium, marked, fringe]
    split_ifs <;> simp only [one_mul, zero_mul] <;> omega

theorem fringe_sum (b j : ℕ) (es : List (Event α)) :
    marked 1 es + ∑ i ∈ range j, medium (scale b i) (grow b (scale b i)) es =
      marked (scale b j) es := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    rw [sum_range_succ, ← add_assoc, ih, scale]
    exact marked_diff (grow_ge _ _) es

theorem sparse_fringe {b : ℕ} (hb : 0 < b) (es : List (Event α)) :
    ∃ j, j < b ∧ b * medium (scale b j) (grow b (scale b j)) es ≤ weight es := by
  by_contra! h
  have ht := sum_lt_sum_of_nonempty (s := range b)
    (f := fun _ => weight es)
    (g := fun j => b * medium (scale b j) (grow b (scale b j)) es)
    ⟨0, mem_range.mpr hb⟩ fun i hi => h i (mem_range.mp hi)
  rw [sum_const_nat (m := weight es) (fun _ _ => rfl), card_range, ← mul_sum] at ht
  have hq := Nat.mul_le_mul_left b (marked_le (scale b b) es)
  rw [← fringe_sum b b es, mul_add] at hq
  omega

variable [DecidableEq α]

theorem single_scale {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (hr : 2 * grow b A ≤ Fintype.card α) (es : List (Event α)) :
    ∃ x y c, Plan x y es c ∧ b * c ≤ weight es + b * medium A (grow b A) es := by
  let n := 8 * b * A
  let B := grow b A
  let d := Fintype.card α / B
  let D := d * 2^n
  let U : Finset (Finset α) := {univ}
  have hn : 0 < n := by unfold n; positivity
  have hB : 0 < B := lt_of_lt_of_le hA (grow_ge _ _)
  have hd : 2 ≤ d := (Nat.le_div_iff_mul_le hB).mpr hr
  have hD : 8 * A * A * D ≤ Fintype.card α := by
    calc
      _ ≤ 16 * A * A * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = B * d := by unfold B D grow n; ring
      _ ≤ _ := Nat.mul_div_le _ _
  have hpacked : Packed A D U := by
    constructor
    · intro s hs
      obtain rfl := mem_singleton.mp hs
      rw [card_univ]
      exact Nat.le_mul_of_pos_left _ hA
    intro s hs t ht hne
    exact (hne ((mem_singleton.mp hs).trans (mem_singleton.mp ht).symm)).elim
  have hcard : 0 < Fintype.card α := by change 2 * B ≤ _ at hr; omega
  have hbound := budget_average (B := B) (n := n) (d := d) es hA hcard rfl hD hpacked
  let f := fun k => budget A B d D k U es
  let w := weight es + b * medium A B es
  have hsum : blend n d (fun k => f k * b) ≤ blend n d (fun k => k * w) := by
    have hlin := blend_linear n d b f (fun _ => 0)
    have hzero : blend n d (fun _ => 0) = 0 := by
      have := blend_const n d 0
      simpa using this
    simp only [add_zero, hzero] at hlin
    rw [hlin, blend_mul]
    change blend n d f ≤ _ at hbound
    calc
      _ ≤ (8 * A * D * weight es + n * D * medium A B es) * b :=
        Nat.mul_le_mul_right _ hbound
      _ = _ := by dsimp [D, n, w]; ring
  obtain ⟨k, hk, hkD, hc⟩ := blend_extract hn d _ _ hsum
  have hAD : A * D ≤ Fintype.card α :=
    (Nat.mul_le_mul_right D ((show A ≤ 8*A by omega).trans
      (Nat.le_mul_of_pos_right _ hA))).trans hD
  have hin : (univ : Finset α) ∈ U := mem_singleton_self _
  have hs := supported hA hB (le_refl d) hAD (hd.trans hk) hkD U univ
    hin (hpacked.1 _ hin) es
  obtain ⟨x, _, y, _, c, hp, hcost⟩ := hs.pick (hd.trans hk)
  refine ⟨x, y, c, hp, Nat.le_of_mul_le_mul_left (c := k) ?_ (by omega)⟩
  change k * (b * c) ≤ k * w
  rw [mul_comm b c, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ hcost).trans hc

/-- The complete scheduling theorem for integer weights. -/
theorem schedule {b : ℕ} (hb : 0 < b)
    (hr : threshold b ≤ Fintype.card α) (es : List (Event α)) :
    ∃ x y c, Plan x y es c ∧ b * c ≤ 2 * weight es := by
  obtain ⟨j, hj, hcost⟩ := sparse_fringe hb es
  have hA : 0 < scale b j := scale_mono b (show 0 ≤ j by omega)
  have hB : 2 * grow b (scale b j) ≤ Fintype.card α :=
    (Nat.mul_le_mul_left 2 (scale_mono b (show j+1 ≤ b by omega))).trans hr
  obtain ⟨x, y, c, hp, hc⟩ := single_scale hA hb hB es
  exact ⟨x, y, c, hp, by omega⟩

end BondyLocke
