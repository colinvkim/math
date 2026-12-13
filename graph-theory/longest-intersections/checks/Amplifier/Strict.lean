import Amplifier.Half
import Amplifier.Detour

/-!
Exact integer comparisons for the gain over half in NOTES.md
(140)–(162). This module treats combinatorial data supplied by
the written proof. In particular graph paths, existence of a
suitable ordering and all applications of Menger remain hypotheses.
-/

namespace Strict

/-- First-crossing estimate in the preparation for (140). T is
half the original weight, E the tolerance, X the first arm length,
y the smallest arrival coordinate, O and W the two cover bounds. -/
theorem first_crossing {T E X y O W : Nat}
    (cover : 2*X ≤ 2*E + 2*O + W)
    (route : O + y ≤ T + E) (closed : W + T ≤ X + 2*E) :
    X ≤ T + 6*E ∧ y ≤ 4*E ∧ W ≤ 8*E := by omega

/-- Gap i in a band indexed 0 through last. The first starting
level is always present with multiplicity 41. At most the next
five starting levels are omitted. Each move reaches 40 indices
on the benefit side and at most five on the cost side. -/
def benefit (i skipped : Nat) : Nat :=
  (if i < 40 then 41 else 0) + (i+1 - max (1+skipped) (i+1-40))

def cost (i last skipped : Nat) : Nat :=
  min last (i+5) - max i skipped

theorem coefficients (i last skipped : Nat) (skip : skipped ≤ 5) :
    35 ≤ benefit i skipped ∧ cost i last skipped ≤ 5 := by
  unfold benefit cost
  split <;> omega

/-- Total height, total contribution before dividing by four, and
cost in the band summation after (142). Each elementary height
difference has at least 35 benefit copies and at most five cost
copies. We use a common integer scale for all heights. -/
inductive HeightCounts : Nat → Nat → Nat → Prop
  | nil : HeightCounts 0 0 0
  | add {h b c d i last skipped : Nat} :
      skipped ≤ 5 → HeightCounts h b c →
      HeightCounts (h+d) (b+benefit i skipped*d) (c+cost i last skipped*d)

/-- The gap coefficients alone imply an aggregate surplus. -/
theorem height_surplus {h b c : Nat} (counts : HeightCounts h b c) :
    15*h + 4*c ≤ b := by
  induction counts with
  | nil => decide
  | @add h b c d i last skipped skip _ ih =>
    obtain ⟨lo,hi⟩ := coefficients i last skipped skip
    have := Nat.mul_le_mul_right d lo
    have := Nat.mul_le_mul_right d hi
    omega

/-- The positive gains in each of 53 residue classes are at most
the remaining room. This contradicts (142) under the assumed upper
bound 1/2 + 10^(-12), with total original weight 10^12 units. -/
theorem open_bound {h b c room unit : Nat} (counts : HeightCounts h b c)
    (pos : 0 < unit)
    (level : h + room = 500000000001 * unit)
    (deletions : room ≤ 13 * 13 * 204 * unit)
    (gains : b ≤ 4 * (c + 41 * 53 * room)) : False := by
  have := height_surplus counts
  omega

/-- Gap rates in (150) and (151) have a common denominator 3 D.
The strict exterior theorem uses the smaller improvement 10^(-72). -/
abbrev D : Nat := 10^100
abbrev loose : Nat := D + 3 * 10^30
abbrev tight : Nat := D - 3
abbrev exterior : Nat := D + 3 * 10^28

/-- The comparison when a sole incident cell is at an endpoint
of the other support. The side routes pay for a, the within-cell
comparison pays for b. -/
theorem endpoint {a b g : Nat}
    (side : 2*a ≤ 5*g) (cell : tight*b ≤ 3*D*g) :
    9*(a+b) ≤ 50*g := by
  simp only [tight, D, Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at *
  omega

/-- A consecutive sequence of boundary gaps. States are two
neighboring nontight contributions. Each step with neighbors x,z
has nontight weight y, tight weight t, exceptional allowance i and
length g. Both totals and the two states are recorded. -/
inductive GapWalk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | nil (x y) : GapWalk x y x y 0 0 0 0
  | step {x y z u v t i g A B I G} :
      t ≤ 3 * (x + z) + 2 * i →
      loose * y + tight * t ≤ 6 * D * g →
      GapWalk y z u v A B I G →
      GapWalk x y u v (y+A) (t+B) (i+I) (g+G)

/-- Each nontight gap can receive two neighboring charges. For
an open sequence the boundary term is the difference of two
potentials 3 times the difference of adjacent nontight weights. -/
theorem gap_sum {x y u v A B I G : Nat}
    (run : GapWalk x y u v A B I G) :
    B + 3*(y+u) ≤ 6*A + 2*I + 3*(x+v) ∧
    loose * A + tight * B ≤ 6 * D * G := by
  induction run with
  | nil => simp only [Nat.mul_zero]; omega
  | step h r _ ih =>
    obtain ⟨charge, length⟩ := ih
    simp only [Nat.mul_add]
    omega

/-- Arithmetic of (144). N stands for κp. M is the sum of the
group weights, F the number of internal gaps, G the total length
of boundary gaps. I accounts for at most 10^60 internal tight
gaps times their cell orders. The last size condition follows
from κ ≥ 10^640. -/
theorem exterior_bound {x y A B I G N M F c p : Nat}
    (run : GapWalk x y x y A B I G)
    (twice : A + B = 2 * M)
    (charge : I ≤ 10^60 * p)
    (length : 2 * F + G ≤ c)
    (cover : (D - 1) * N ≤ D * (M + F))
    (size : 10^120 * p ≤ N) :
    exterior * N ≤ 3 * D * c := by
  obtain ⟨sum, cost⟩ := gap_sum run
  simp only [exterior, loose, tight, D, Nat.reducePow, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceMul, Nat.mul_add] at *
  omega


/-- The row scale n, so that η=1/n. -/
abbrev n : Nat := 10^80
abbrev colors : Nat := 2 * (1024 * n^2) + 1
abbrev margin : Nat := 10^250 * 10^250

/-- Writing a,b for the selected counts and d for the doubled
pairs, the actual missed fraction per side is at most 2·10^(-90).
Here even 1/(100 n) is enough. -/
theorem many_pairs {s a b d : Nat}
    (ha : s ≤ n*a) (hb : s ≤ n*b)
    (density : 100 * (n*(a*b)) ≤ 100 * (n*d) + s*a + s*b) :
    s^2 ≤ n*n*(2*d) := by
  have ma : s*a ≤ n*(a*b) := calc
    _ ≤ n*b*a := Nat.mul_le_mul_right a hb
    _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm b]
  have mb : s*b ≤ n*(a*b) := calc
    _ ≤ n*a*b := Nat.mul_le_mul_right b ha
    _ = _ := by rw [Nat.mul_assoc]
  have ab : a*b ≤ 2*d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by decide)
    rw [Nat.mul_left_comm n 2]
    omega
  calc
    _ = s*s := Nat.pow_two _
    _ ≤ (n*a)*(n*b) := Nat.mul_le_mul ha hb
    _ = n*n*(a*b) := by rw [Nat.mul_mul_mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ab

/-- A separating set of size K ≤ 4(s+1)^(3/2) is negligible
relative to the lower count of doubled pairs at the threshold. -/
theorem small_separator {s K : Nat}
    (large : 128 * margin^2 ≤ s) (cap : K^2 ≤ 16 * (s+1)^3) :
    margin*K ≤ s^2 := by
  have pos : 1 ≤ s := Nat.le_trans (by decide) large
  have h := Nat.pow_le_pow_left (show s + 1 ≤ 2*s by omega) 3
  rw [Nat.mul_pow] at h
  have sq : (margin*K)^2 ≤ (s^2)^2 := calc
    _ = margin^2 * K^2 := Nat.mul_pow _ _ _
    _ ≤ margin^2 * (128 * s^3) := Nat.mul_le_mul_left _ (by omega)
    _ = 128 * margin^2 * s^3 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ s*s^3 := Nat.mul_le_mul_right _ large
    _ = (s^2)^2 := by rw [← Nat.pow_mul, Nat.mul_comm s, ← Nat.pow_succ]
  apply Classical.byContradiction
  intro lt
  have := Nat.pow_lt_pow_left (Nat.lt_of_not_le lt) (by decide : 2 ≠ 0)
  omega

/-- The orientation choice in (156) from the density and injection
bounds. The latter counts at most 2K doubled pairs per color pair. -/
theorem orientation {s a b d K : Nat}
    (large : 128 * margin^2 ≤ s) (cap : K^2 ≤ 16 * (s+1)^3)
    (density : 100 * (n*(a*b)) ≤ 100 * (n*d) + s*a + s*b)
    (charge : d ≤ colors^2 * (2*K)) :
    n*a < s ∨ n*b < s := by
  apply Classical.byContradiction
  intro contrary
  have h : s ≤ n*a ∧ s ≤ n*b := by omega
  have low := many_pairs h.1 h.2 density
  have high := small_separator large cap
  have pos : 0 < s^2 := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) large)
  simp only [colors, n, margin, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at *
  omega

/-- Final comparison with a formal closing gap. The row estimate
is an upper bound on the order vY. The oriented comparison is (162).
The exterior estimate is (161) with N = k*p. -/
theorem comparison {s p vX vY k : Nat}
    (large : n ≤ s) (pos : 0 < p)
    (outside : exterior * (k*p) ≤ 3*D*(vX+p))
    (orient : n*vX ≤ (n+1)*vY)
    (inside : 3*n*vY ≤ (2*n+70)*p*(s+1)) :
    D*k < (2*D-1)*s := by
  apply Classical.byContradiction
  intro contrary
  have h : (2*D-1)*s ≤ D*k := by omega
  have lhs := Nat.mul_le_mul_right p h
  have size := Nat.mul_le_mul_right p large
  rw [Nat.mul_assoc, Nat.mul_assoc] at lhs
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc _ p s, Nat.mul_comm p s] at inside
  simp only [exterior, n, D, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceSub, Nat.mul_add] at *
  omega

/-- Strict intersection bound for two prescribed endpoint pairs.
The cyclic charges give (161), while the account from the row
argument gives (159). Here vY is at most the row sum since one
unit is added for every slot including both end slots. -/
theorem intersection {s p vX vY k x y A B I G M F : Nat}
    {rows : List (Nat × Nat)} {xs a b : List Nat} {r : Nat}
    (large : n ≤ s) (ordersize : 3*n*(2*n+5) ≤ p)
    (size : 10^120 * p ≤ k*p)
    (run : GapWalk x y x y A B I G)
    (twice : A + B = 2*M) (charge : I ≤ 10^60*p)
    (length : 2*F+G ≤ vX+p)
    (cover : (D-1)*(k*p) ≤ D*(M+F))
    (orient : n*vX ≤ (n+1)*vY)
    (slots : rows.length = s+1)
    (orderY : vY ≤ (rows.map (fun u => u.1 + 1)).sum)
    (orders : ∀ u ∈ rows, u.1 ≤ p)
    (usable : n * (rows.map Prod.snd).sum ≤ 2 * p * rows.length)
    (arrange : (rows.map (Half.score n p)).Perm xs)
    (book : Half.Account (n*p) xs a b r)
    (counts : ∀ h, Half.count a h ≤ 2 * Half.count b (2*h+1)) :
    D*k < (2*D-1)*s := by
  have pos : 0 < p := Nat.lt_of_lt_of_le (by decide) ordersize
  have outside := exterior_bound run twice charge length cover size
  have inside := Half.fixed_mean (by decide : 0 < n) ordersize orders usable arrange book counts
  rw [slots] at inside
  exact comparison large pos outside orient (Nat.le_trans (Nat.mul_le_mul_left _ orderY) inside)


/-- In the application the resources are triples consisting of a
color pair, a side, and a separator vertex. The units can be charged
for a missed partner on either side or to a shared resource. -/
theorem table_choice {α β γ : Type} (rows : List α) (cols : List β) (slots : List γ)
    (left right : α → β → Nat) (useSlot : α → β → γ → Nat)
    {s K : Nat}
    (large : 128 * margin^2 ≤ s) (cap : K^2 ≤ 16 * (s+1)^3)
    (budget : slots.length ≤ colors^2 * (2*K))
    (cells : ∀ i ∈ rows, ∀ j ∈ cols,
      100*n ≤ left i j + right i j + Detour.total slots (useSlot i j))
    (row : ∀ i ∈ rows, Detour.total cols (left i) ≤ s)
    (col : ∀ j ∈ cols, Detour.total rows (fun i => right i j) ≤ s)
    (resource : ∀ t ∈ slots,
      Detour.total rows (fun i => Detour.total cols (fun j => useSlot i j t)) ≤ 100*n) :
    n*rows.length < s ∨ n*cols.length < s := by
  have data := Detour.two_sided rows cols slots left right useSlot cells row col resource
  rw [Nat.mul_assoc 100 n, Nat.mul_assoc 100 n] at data
  exact orientation large cap (by omega) budget

/-- The height loss (158) in the chosen orientation. L counts
one plus the number of unusable vertices summed over all s+1 slots.
The selected a slots lose at most p vertices each. -/
theorem mean_loss {s K p a L : Nat}
    (large : 128 * margin^2 ≤ s) (cap : K^2 ≤ 16 * (s+1)^3)
    (sparse : n*a < s) (size : s ≤ 4*p)
    (cost : L*s ≤ (s+1+a*p+K)*s + 10^90*(s+1)*K) :
    n*L ≤ 2*p*(s+1) := by
  have sep := small_separator large cap
  have pos : 0 < s := Nat.lt_of_lt_of_le (by decide) large
  have kprod : (s+1)*K ≤ 2*(K*s) := calc
    _ ≤ 2*s*K := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm s K]
  have estimate : L ≤ s+1+a*p + (1+2*10^90)*K := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc (10^90)] at cost
    have upper := Nat.mul_le_mul_left (10^90) kprod
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at cost upper ⊢
    omega
  have prior : 16*n ≤ s := Nat.le_trans (by decide) large
  have band := Nat.mul_le_mul_right s prior
  have selected := Nat.mul_le_mul_right p (Nat.le_of_lt sparse)
  have psize := Nat.mul_le_mul_right s size
  rw [Nat.mul_assoc, Nat.mul_comm s p] at selected
  rw [Nat.mul_assoc] at band psize
  rw [← Nat.pow_two] at band psize
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  simp only [n, margin, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at *
  omega

/-- Opening the cycle through a third selected row in (162)
loses at most (5d+18)(p+1) vertices. -/
theorem preserved_order {k p d vX vY : Nat}
    (large : 10^90 ≤ k) (pos : 0 < p) (discard : (10^85)*d ≤ k)
    (outside : k*p ≤ 4*vX) (route : vY ≤ vX + (5*d+18)*(p+1)) :
    n*vY ≤ (n+1)*vX := by
  have scale := Nat.mul_le_mul_right p large
  have budget := Nat.mul_le_mul_right p discard
  have loss := Nat.mul_le_mul_left (5*d+18) (show p+1 ≤ 2*p by omega)
  rw [Nat.mul_assoc] at budget
  rw [Nat.mul_left_comm (5*d+18) 2 p, Nat.add_mul (5*d) 18 p, Nat.mul_assoc 5 d p] at loss
  simp only [n, Nat.reducePow, Nat.reduceAdd] at *
  omega

end Strict
