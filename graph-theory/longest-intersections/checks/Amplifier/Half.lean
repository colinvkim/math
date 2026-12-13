import Std.Tactic

/-!
Arithmetic for the asymptotic intersection estimate in §§16–18 of
paper.typ. The local lemmas use a common denominator 3 K, enlarged as
necessary to include rational averages. The finite account uses scores
scaled by 3 n p. The supply of paths, covers and the threshold count
are graph-theoretic inputs. All subtraction below is in the naturals.
-/

namespace Half

/-- Two disjoint target sets. O is the sum of the two open averages,
W is the sum of the two ear averages, E is the scaled error. -/
theorem two_targets {K E x O W y z : Nat}
    (cover : 2 * (x + 16 * E) ≤ 2 * O + W)
    (joined : 2 * O + y + z ≤ 6 * K)
    (separate : W + y + z ≤ 6 * K + 2 * E) :
    x + y + z ≤ 6 * K := by omega

/-- Displacement cancellation on a common target. D is the sum of mean
absolute displacements. X measures the full prescribed interval. -/
theorem same_target {K E x X O W D y : Nat}
    (full : x + 16 * E ≤ X)
    (cover : 2 * (x + 16 * E) ≤ 2 * O + W)
    (joined : O + y ≤ 3 * K + D)
    (extended : O + X + y + D ≤ 6 * K)
    (inserted : W + y ≤ 3 * K + 2 * E) :
    x + y ≤ 4 * K := by omega

/-- Joining a primary path with a concentrated exceptional ear. -/
theorem competing {K m w y M E d : Nat}
    (ear : K + 2 * M + 8 * E ≤ w)
    (primary : 2 * m + y + 2 * d ≤ 6 * K)
    (first : m + w ≤ 3 * K)
    (second : 2 * (m + w) + y ≤ 6 * K + 2 * d + 2 * E) :
    m + 2 * M ≤ 2 * K ∧ 2 * m + y + 2 * M ≤ 5 * K := by omega

/-- The primary passage obtained from a retaining cycle. The bound
on m + 2 M holds also with zero reservation if m ≤ 2 K. -/
theorem cycle_payment {K x y M m r : Nat}
    (score : x ≤ 3 * K)
    (long : 2 * x ≤ 3 * m)
    (target : 2 * x + 3 * y ≤ 9 * K)
    (limit : M = 0 ∨ m + 2 * M ≤ 2 * K)
    (reserve : (y ≤ K ∧ r = 2 * M) ∨ (K < y ∧ r = M)) :
    x + y + r ≤ 4 * K := by omega

/-- Averages on a family of already reserved targets, in the two
ranges of scores. Terms are in a common integer scale. -/
theorem family_payment {K E x m y M r : Nat}
    (cases :
      (y ≤ K ∧ r = 2 * M ∧ 2 * x ≤ 3 * m ∧ m + 2 * M ≤ 2 * K) ∨
      (r = M ∧ 2 * m + y + 2 * M ≤ 5 * K ∧
        2 * (x + 16 * E) + y ≤ 2 * m + 3 * K + E)) :
    x + y + r ≤ 4 * K := by omega

/-- Number of entries strictly above a level. -/
def count (xs : List Nat) (h : Nat) : Nat :=
  xs.countP (fun x => decide (h < x))

/-- Total remaining after subtracting the level from every entry. -/
def tail (xs : List Nat) (h : Nat) : Nat :=
  (xs.map (fun x => x - h)).sum

private theorem peel (xs : List Nat) (h : Nat) :
    tail xs h = tail xs (h + 1) + count xs h := by
  unfold tail count
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
    split <;> omega

private theorem down (xs : List Nat) (h : Nat) :
    count xs (h + 1) ≤ count xs h := by
  unfold count
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> omega

private theorem ends (xs : List Nat) (h : Nat) (hh : xs.sum ≤ h) :
    tail xs h = 0 := by
  unfold tail
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons] at hh
    simp only [List.map_cons, List.sum_cons, ih (by omega)]
    omega

/-- Discrete form of (43). For every threshold h + 1, at most twice
as many excesses reach it as deficits reach twice that threshold. -/
theorem threshold {xs ys : List Nat}
    (counts : ∀ h, count xs h ≤ 2 * count ys (2 * h + 1)) :
    xs.sum ≤ ys.sum := by
  have step (d h : Nat) (hd : xs.sum ≤ h + d) :
      tail xs h ≤ tail ys (2 * h) := by
    induction d generalizing h with
    | zero => rw [ends xs h (by omega)]; omega
    | succ d ih =>
      have hi := ih (h + 1) (by omega)
      rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega] at hi
      have := down ys (2 * h)
      have := counts h
      rw [peel xs h, peel ys (2 * h), peel ys (2 * h + 1)]
      omega
  have h := step xs.sum 0 (by omega)
  simpa [tail] using h

/-- An account has a list of all scores, two lists of still unmatched
excesses and deficits, and the unused part of the reservations. One
or two protected targets fund an ordinary source. Assigned exceptional
sources may spend available reservations. All other rows contribute
their excesses and deficits to the two lists. -/
inductive Account (K : Nat) : List Nat → List Nat → List Nat → Nat → Prop
  | nil : Account K [] [] [] 0
  | one {xs a b r x y t} :
      x + y + t ≤ 4 * K → Account K xs a b r →
      Account K (x :: y :: xs) a b (r + t)
  | two {xs a b r x y z t} :
      x + y + z + t ≤ 6 * K → Account K xs a b r →
      Account K (x :: y :: z :: xs) a b (r + t)
  | assigned {xs a b r x} :
      x ≤ 2 * K + r → Account K xs a b r →
      Account K (x :: xs) a b (r - (x - 2 * K))
  | exceptional {xs a b r x} :
      2 * K ≤ x → Account K xs a b r →
      Account K (x :: xs) ((x - 2 * K) :: a) b r
  | unused {xs a b r y} :
      y ≤ 2 * K → Account K xs a b r →
      Account K (y :: xs) a ((2 * K - y) :: b) r

private theorem account_sum {K r : Nat} {xs a b : List Nat}
    (book : Account K xs a b r) :
    xs.sum + b.sum + r ≤ 2 * K * xs.length + a.sum := by
  induction book <;>
    simp only [List.sum_nil, List.length_nil, List.sum_cons, List.length_cons,
      Nat.mul_zero, Nat.mul_succ] <;> omega

/-- The mean score is at most 2 K in units of 1 / (3 K). -/
theorem balance {K r : Nat} {xs a b : List Nat}
    (book : Account K xs a b r)
    (counts : ∀ h, count a h ≤ 2 * count b (2 * h + 1)) :
    xs.sum ≤ 2 * K * xs.length := by
  have := threshold counts
  have := account_sum book
  omega

/-- A row is (q,ℓ), its order and one plus its unusable count.
Here the score in (30) is multiplied by the common denominator 3 n p. -/
def score (n p : Nat) (r : Nat × Nat) : Nat :=
  3 * (n - 1) * (r.1 - (3 * r.2 + 2 * n + 4)) - 48 * p

private theorem overhead {n p k : Nat}
    (hn : 100 ≤ n) (root : n ^ 4 ≤ k) (large : k ≤ 2 * p) :
    3 * n * (2 * n + 5) ≤ p := by
  have sq : 100 * n ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right n hn
  have cube : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have lin : 6 * (2 * n + 5) ≤ n ^ 3 := by omega
  have prod : 2 * (3 * n * (2 * n + 5)) ≤ n ^ 4 := calc
    _ = n * (6 * (2 * n + 5)) := by grind
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_left n lin
    _ = n ^ 4 := by rw [Nat.pow_succ n 3, Nat.mul_comm]
  omega

private theorem row {n p : Nat} (r : Nat × Nat)
    (hn : 0 < n) (hq : r.1 ≤ p) (hp : 3 * n * (2 * n + 5) ≤ p) :
    3 * n * (r.1 + 1) ≤ score n p r + 52 * p + 9 * n * r.2 := by
  have h₁ : 3 * (n - 1) * (3 * r.2 + 2 * n + 4) ≤ 3 * n * (3 * r.2 + 2 * n + 4) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h₂ : 3 * n * (3 * r.2 + 2 * n + 4) + 3 * n =
      9 * n * r.2 + 3 * n * (2 * n + 5) := by grind
  have h₃ : 3 * n * (r.1 + 1) = 3 * (n - 1) * r.1 + 3 * r.1 + 3 * n := by
    cases n with
    | zero => omega
    | succ j => rw [Nat.succ_sub_one]; grind
  unfold score
  rw [Nat.mul_sub]
  omega

private theorem rows_sum {n p : Nat} (rows : List (Nat × Nat))
    (hn : 0 < n) (hq : ∀ r ∈ rows, r.1 ≤ p) (hp : 3 * n * (2 * n + 5) ≤ p) :
    3 * n * (rows.map (fun r => r.1 + 1)).sum ≤
      (rows.map (score n p)).sum + 52 * p * rows.length +
      9 * n * (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have hr := row r hn (hq r (by simp)) hp
    have htail := ih (fun r h => hq r (by simp [h]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_one] at hr
    omega

/-- Recover the circumference upper bound with integer n, using the
slot inequality and the mean score and mean unusable bounds. -/
theorem upper {k n p c s : Nat} (rows : List (Nat × Nat))
    (hn : 100 ≤ n) (root : n ^ 4 ≤ k) (large : k ≤ 2 * p)
    (positive : 0 < rows.length) (orders : ∀ r ∈ rows, r.1 ≤ p)
    (slots : c * rows.length ≤ s * (rows.map (fun r => r.1 + 1)).sum)
    (usable : 5 * n * (rows.map Prod.snd).sum ≤ k * rows.length)
    (scores : (rows.map (score n p)).sum ≤ 2 * (n * p) * rows.length) :
    3 * n * c ≤ (2 * n + 60) * s * p := by
  have summed := rows_sum rows (by omega) orders (overhead hn root large)
  have large' := Nat.mul_le_mul_right rows.length large
  have bound : 3 * n * (rows.map (fun r => r.1 + 1)).sum ≤
      (2 * n + 60) * p * rows.length := by
    rw [Nat.add_mul, Nat.add_mul]
    simp only [Nat.mul_assoc] at *
    omega
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    _ = 3 * n * (c * rows.length) := by rw [Nat.mul_assoc]
    _ ≤ 3 * n * (s * (rows.map (fun r => r.1 + 1)).sum) := Nat.mul_le_mul_left _ slots
    _ = s * (3 * n * (rows.map (fun r => r.1 + 1)).sum) := by rw [Nat.mul_left_comm]
    _ ≤ s * ((2 * n + 60) * p * rows.length) := Nat.mul_le_mul_left _ bound
    _ = _ := by grind

private theorem combine {m n k p c s : Nat}
    (hm : 0 < m) (drop : n ≤ 9 * m) (hp : 0 < p)
    (outside : (m - 5) * k * p ≤ 3 * m * c)
    (inside : 3 * n * c ≤ (2 * n + 60) * s * p) :
    n * k ≤ 2 * n * s + 60 * s + 45 * k := by
  have crossed : (m - 5) * (n * k) ≤ m * ((2 * n + 60) * s) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = n * ((m - 5) * k * p) := by grind
      _ ≤ n * (3 * m * c) := Nat.mul_le_mul_left _ outside
      _ = m * (3 * n * c) := by grind
      _ ≤ m * ((2 * n + 60) * s * p) := Nat.mul_le_mul_left _ inside
      _ = _ := by grind
  have miss : 5 * (n * k) ≤ m * (45 * k) := calc
    _ = 5 * n * k := by rw [Nat.mul_assoc]
    _ ≤ 5 * (9 * m) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ drop)
    _ = _ := by grind
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ ≤ (m - 5 + 5) * (n * k) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ m * ((2 * n + 60) * s) + m * (45 * k) := by rw [Nat.add_mul]; omega
    _ = _ := by grind

private theorem rounding {k n s t : Nat}
    (hn : 100 ≤ n) (hi : k < (n + 1) ^ 4)
    (hs : s ≤ t + 1) (minor : 2 * s ≤ k)
    (bound : n * k ≤ 2 * n * s + 60 * s + 45 * k) :
    k ≤ 2 * t + 100 * n ^ 3 := by
  have pow := Nat.pow_le_pow_left (show 100 * (n + 1) ≤ 101 * n by omega) 4
  rw [Nat.mul_pow, Nat.mul_pow] at pow
  have hi' : 7 * k ≤ 8 * n ^ 4 := by omega
  have hn' : n ≤ n ^ 4 := by
    simpa using Nat.pow_le_pow_right (show n > 0 by omega) (show 1 ≤ 4 by decide)
  have hs' := Nat.mul_le_mul_left (2 * n) hs
  rw [Nat.mul_add, Nat.mul_one] at hs'
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  calc
    _ ≤ 2 * n * t + 100 * n ^ 4 := by omega
    _ = _ := by grind

/-- Integer arithmetic endpoint for the large-connectivity argument.
The rows are in arbitrary order. A permutation puts their scores in
the order used by the account. The two circumference hypotheses are
(19) with m = floor(n/8), weakened from κ to k, and the slot bound
of (28). The usability hypothesis follows from (29). -/
theorem intersection {k n p c s t : Nat} {rows : List (Nat × Nat)}
    {xs a b : List Nat} {r : Nat}
    (hn : 100 ≤ n) (root : n ^ 4 ≤ k) (hi : k < (n + 1) ^ 4)
    (hs : s ≤ t + 1) (minor : 2 * s ≤ k) (large : k ≤ 2 * p)
    (positive : 0 < rows.length) (orders : ∀ u ∈ rows, u.1 ≤ p)
    (outside : (n / 8 - 5) * k * p ≤ 3 * (n / 8) * c)
    (slots : c * rows.length ≤ s * (rows.map (fun u => u.1 + 1)).sum)
    (usable : 5 * n * (rows.map Prod.snd).sum ≤ k * rows.length)
    (arrange : (rows.map (score n p)).Perm xs)
    (book : Account (n * p) xs a b r)
    (counts : ∀ h, count a h ≤ 2 * count b (2 * h + 1)) :
    k ≤ 2 * t + 100 * n ^ 3 := by
  have scores := balance book counts
  rw [← arrange.sum_nat, ← arrange.length_eq, List.length_map] at scores
  have inside := upper rows hn root large positive orders slots usable scores
  have pos : 0 < n ^ 4 := Nat.pow_pos (by omega)
  have common := combine (by omega) (by omega) (by omega) outside inside
  exact rounding hn hi hs minor common

/-- Recover the rational-power formulation without real arithmetic.
For n < 100 the conclusion already follows from k < (n+1)^4. -/
theorem power_bound {k n t : Nat}
    (root : n ^ 4 ≤ k) (hi : k < (n + 1) ^ 4)
    (integer : 100 ≤ n → k ≤ 2 * t + 100 * n ^ 3) :
    (k - 2 * t) ^ 4 ≤ 100 ^ 4 * k ^ 3 := by
  by_cases hn : 100 ≤ n
  · have := integer hn
    calc
      _ ≤ (100 * n ^ 3) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ = 100 ^ 4 * (n ^ 4) ^ 3 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left root _)
  · have lim := Nat.pow_le_pow_left (show n + 1 ≤ 100 by omega) 4
    calc
      _ ≤ k ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ = k * k ^ 3 := by rw [Nat.pow_succ k 3, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Mean row order needed in (159) of NOTES.md. The usable-count
allowance here is 2 p / n per row, with n independent of k.
Scores and account units agree with the earlier half theorem. -/
theorem fixed_mean {n p : Nat} {rows : List (Nat × Nat)}
    {xs a b : List Nat} {r : Nat}
    (hn : 0 < n) (hp : 3 * n * (2 * n + 5) ≤ p)
    (orders : ∀ u ∈ rows, u.1 ≤ p)
    (usable : n * (rows.map Prod.snd).sum ≤ 2 * p * rows.length)
    (arrange : (rows.map (score n p)).Perm xs)
    (book : Account (n * p) xs a b r)
    (counts : ∀ h, count a h ≤ 2 * count b (2 * h + 1)) :
    3 * n * (rows.map (fun u => u.1 + 1)).sum ≤
      (2 * n + 70) * p * rows.length := by
  have scores := balance book counts
  rw [← arrange.sum_nat, ← arrange.length_eq, List.length_map] at scores
  have summed := rows_sum rows hn orders hp
  rw [Nat.add_mul, Nat.add_mul]
  simp only [Nat.mul_assoc] at *
  omega

end Half
