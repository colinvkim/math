import Jung.Block

/-! Runs of small blocks and the chain estimate. All parameters are natural
numbers. Subtractions are truncated. -/

namespace Jung
open Classical

def overlap (M : Nat) : List Nat → Nat
  | [] => 0
  | n :: xs => (match xs with
    | [] => 0
    | m :: _ => n + m - M) + overlap M xs

/-- Shared cut vertices of consecutive small blocks can jointly contribute
at most this much above their individual bounds. -/
theorem excess {M : Nat} (xs : List Nat) (small : ∀ n ∈ xs, n < M) :
    overlap M xs ≤ xs.sum - M := by
  induction xs with
  | nil => simp [overlap]
  | cons n xs ih =>
    have le := ih (fun x hx => small x (by simp [hx]))
    cases xs with
    | nil => simp [overlap]
    | cons m xs =>
      have hm := small m (by simp)
      simp only [List.sum_cons] at le
      rw [overlap]
      change (n+m-M) + overlap M (m :: xs) ≤ (n + (m + xs.sum)) - M
      omega

/-- Local hypotheses for a run, before the small-block summation.
'outer' means the run reaches at least one end of the path. -/
structure Run (M : Nat) where
  lengths : List Nat
  small : ∀ n ∈ lengths, n < M
  paid : Nat
  outer : Prop
  cap : paid ≤ M * (lengths.sum+1) + overlap M lengths
  edge : outer → lengths.sum < M → paid ≤ lengths.sum * (lengths.sum+1)

variable {M k c D N : Nat}

theorem Run.upper (S : Run M) :
    S.paid ≤ (M+1)*S.lengths.sum + M * ind (¬S.outer) := by
  have e := excess S.lengths S.small
  have cap := S.cap
  rw [Nat.mul_succ] at cap
  rw [Nat.succ_mul]
  by_cases full : M ≤ S.lengths.sum
  · omega
  by_cases inside : ¬S.outer
  · rw [yes inside,Nat.mul_one]
    omega
  · have edge := S.edge (Classical.byContradiction inside) (by omega)
    have bound := Nat.mul_le_mul_right S.lengths.sum
      (show S.lengths.sum+1 ≤ M+1 by omega)
    rw [Nat.mul_comm S.lengths.sum _] at edge
    rw [Nat.succ_mul M S.lengths.sum] at bound
    omega

structure Large (k c M : Nat) where
  n : Nat
  paid : Nat
  big : M ≤ n
  crude : paid ≤ n*(n+1)
  witness : k ≤ n+1 → Witness k c (n+1) paid

/-- Arithmetic of (21). The one unit of slack per large block when M=D
is absorbed by the exterior path length. -/
theorem aggregate {s b u m Q : Nat} (hk : 3 ≤ k) (long : D < N)
    (low : 1 ≤ M) (high : M ≤ D) (half : 2*M ≤ N-1)
    (steps : s+b = N-1) (amount : M*m ≤ b) (none : m=0 → b=0)
    (slots : u ≤ m-1)
    (cost : Q + (D-1)*m ≤ (D+1)*b + (M+1)*s + M*u) :
    Q + k*D ≤ (k+D-1)*N := by
  have reserve : M*u + (D-1) ≤ (k-2)*(N-D) + (D-1)*m + (D-M)*s := by
    have room := Nat.mul_le_mul_right (N-D) (show 1 ≤ k-2 by omega)
    rw [Nat.one_mul] at room
    by_cases eq : M = D
    · subst M
      by_cases empty : m = 0
      · have := none empty
        have : u = 0 := by omega
        simp only [this, empty, Nat.mul_zero, Nat.add_zero]
        omega
      · have size := Nat.mul_le_mul_left D (show u+1 ≤ m by omega)
        rw [Nat.mul_succ] at size
        have len := Nat.mul_le_mul_left D (show 1+(m-1) ≤ m by omega)
        rw [Nat.mul_add,Nat.mul_one] at len
        have extra := Nat.mul_le_mul_right (m-1) (show 1 ≤ D by omega)
        rw [Nat.one_mul] at extra
        have peel : (D-1)*m + m = D*m := by
          rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
        omega
    · by_cases empty : m = 0
      · have := none empty
        have z : u = 0 := by omega
        have enough := Nat.mul_le_mul_right s (show 1 ≤ D-M by omega)
        rw [Nat.one_mul] at enough
        rw [z,Nat.mul_zero]
        omega
      · have covered := Nat.mul_le_mul (show M ≤ D-1 by omega) (show u ≤ m-1 by omega)
        have exactCover := Nat.mul_le_mul_left (D-1) (show m-1+1 ≤ m by omega)
        rw [Nat.mul_succ] at exactCover
        omega
  have split : N = s+b+1 := by omega
  have diff : D = (D-M)+M := by omega
  have tall : N = (N-D)+D := by omega
  have deg : k+D-1 = (k-2)+(D+1) := by omega
  have one : D = (D-1)+1 := by omega
  have two : k = (k-2)+2 := by omega
  have balance : ((D+1)*b + (M+1)*s + k*D) +
      ((k-2)*(N-D) + (D-1)*m + (D-M)*s) =
      (k+D-1)*N + (D-1)*m + (D-1) := by grind
  omega


/-- A decomposition of the path into large blocks and runs of small
blocks. 'positions' lists the fan sizes along the path. The disjunction
is the optimized fan bound (9) or the large first-block witness forced
when fewer than two contacts are used. -/
structure Chain (k c D M N : Nat) where
  blocks : List (Large k c M)
  runs : List (Run M)
  steps : total runs (fun r => r.lengths.sum) + total blocks Large.n = N-1
  middle : total runs (fun r => ind (¬r.outer)) ≤ blocks.length-1
  positions : List Nat
  size : positions.length = N
  shares : total positions (fun f => k+D-1-f) =
    total runs Run.paid + total blocks Large.paid
  fans : k + positions.sum ≤ c ∨ ∃ B ∈ blocks, (k+D-2)*B.n ≤ B.paid

theorem Chain.order (S : Chain k c D M N) (hk : 3 ≤ k) (hd : k-1 ≤ D)
    (long : D < N) (low : 1 ≤ M) (high : M ≤ D) (half : 2*M ≤ N-1)
    (bad : c < k*(D+1)) :
    total S.positions (fun f => k+D-1-f) + k*D ≤ (k+D-1)*N := by
  have large (B : Large k c M) : B.paid + (D-1) ≤ (D+1)*B.n :=
    large_block hk hd (Nat.le_trans low B.big) B.crude B.witness bad
  have big := total_mono S.blocks (f:=fun B => B.paid + (D-1))
    (g:=fun B => (D+1)*B.n) (fun B _ => large B)
  rw [total_add, total_const, total_mul] at big
  have small := total_mono S.runs (f:=Run.paid)
    (g:=fun r => (M+1)*r.lengths.sum + M*ind (¬r.outer)) (fun r _ => r.upper)
  rw [total_add, total_mul, total_mul] at small
  have amount := total_mono S.blocks (f:=fun _ => M) (g:=Large.n) (fun b _ => b.big)
  rw [total_const] at amount
  have none : S.blocks.length = 0 → total S.blocks Large.n = 0 := by
    intro h
    rw [List.length_eq_zero_iff.mp h]
    rfl
  rw [S.shares]
  exact aggregate hk long low high half S.steps amount none S.middle (by omega)

/-- The normal long-path case, conditional only on the explicit
structural data of the graph decomposition. -/
theorem Chain.bound (S : Chain k c D M N) (hk : 3 ≤ k) (hd : k-1 ≤ D)
    (long : D < N) (low : 1 ≤ M) (high : M ≤ D) (half : 2*M ≤ N-1) :
    k*(D+1) ≤ c := by
  apply Classical.byContradiction
  intro neg
  have bad : c < k*(D+1) := by omega
  rcases S.fans with many | ⟨B,_,few⟩
  · have sum := total_mono S.positions (f:=fun _ => k+D-1)
      (g:=fun f => (k+D-1-f) + f) (by intro f _; change k+D-1 ≤ k+D-1-f+f; omega)
    rw [total_const, S.size, total_add] at sum
    have e : total S.positions (fun x => x) = S.positions.sum := by simp [total]
    rw [e] at sum
    change (k+D-1)*N ≤ total S.positions (fun f => k+D-1-f) + S.positions.sum at sum
    have h := S.order hk hd long low high half bad
    rw [Nat.mul_succ] at bad
    omega
  · have upper := large_block hk hd (Nat.le_trans low B.big) B.crude B.witness bad
    have lower := Nat.mul_le_mul_right B.n (show D+1 ≤ k+D-2 by omega)
    omega

end Jung
