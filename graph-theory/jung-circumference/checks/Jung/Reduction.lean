import Jung.Chain

namespace Jung

variable {k δ c N n H : Nat}

/-- The two auxiliary terminals in the compression argument.
a is the contact count and d is their maximum path length. -/
theorem compressed {a d : Nat} (lower : δ+2 ≤ d+a)
    (upper : 2*d + 2*a ≤ c+4) : 2*δ ≤ c := by omega

/-- Reducing the local fan parameter to the smaller of two factors
retains the same product and normalizes the degree range. -/
theorem normalize (hk : 2 ≤ k) (hδ : k ≤ δ) :
    let t := min k (δ-k+2)
    2 ≤ t ∧ t ≤ k ∧ t-1 ≤ δ-t+1 ∧ t*(δ-t+2) = k*(δ-k+2) := by
  by_cases e : k ≤ δ-k+2
  · simp only [Nat.min_eq_left e]
    exact ⟨hk,Nat.le_refl _,by omega,True.intro⟩
  · simp only [Nat.min_eq_right (show δ-k+2 ≤ k by omega)]
    have swap : δ-(δ-k+2)+2 = k := by omega
    rw [swap,Nat.mul_comm]
    omega

/-- Short exterior paths. The fan estimate is supplied by Lemmas 3–4. -/
theorem short_path (hk : 2 ≤ k) (hδ : k ≤ δ) (size : k-1 ≤ N) (small : N ≤ δ-k+1)
    (fan : (N+1)*(δ+1-N) ≤ c) :
    k*(δ-k+2) ≤ c := by
  have width : k ≤ N+1 := by omega
  have card : δ-k+2 = (δ+1-N) + (N+1-k) := by omega
  have compare : k ≤ δ+1-N := by omega
  have step := Nat.mul_le_mul_left (N+1-k) compare
  rw [card,Nat.mul_add,Nat.mul_comm k (N+1-k)]
  have h : k*(δ+1-N) + (N+1-k)*(δ+1-N) = (N+1)*(δ+1-N) := by
    rw [← Nat.add_mul,Nat.add_sub_of_le width]
  omega

/-- The final degree and order arithmetic of the second local problem.
H is the exterior component order, N its maximum path order. The second
bound is available if H has one extra direct contact at each vertex. -/
theorem local_limit (hk : 2 ≤ k) (hδ : k ≤ δ) (inside : N ≤ H) (size : c+H ≤ n)
    (degree : n + k*(k-1) ≤ (k+1)*δ)
    (original : k ≤ N → k*(δ-k+2) ≤ c)
    (raised : k ≤ N → H+k ≤ δ → (k+1)*(δ-k+1) ≤ c) :
    N < k := by
  by_cases large : k ≤ N
  · have a := original large
    have peelK : k*(k-1) + k = k*k := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have peelD : k*(δ-k) + k*k = k*δ := by
      rw [← Nat.mul_add,Nat.sub_add_cancel hδ]
    rw [Nat.succ_mul] at degree
    rw [Nat.mul_add, Nat.mul_two] at a
    have many : H+k ≤ δ := by omega
    have b := raised large many
    rw [Nat.succ_mul, Nat.mul_succ] at b
    omega
  omega

/-- The corresponding symmetry for the minimum-degree order condition. -/
theorem symmetric_order (hk : 1 ≤ k) (hδ : k ≤ δ)
    (degree : n+k*(k-1) ≤ (k+1)*δ) :
    let t := min k (δ-k+1)
    1 ≤ t ∧ t ≤ k ∧ n+t*(t-1) ≤ (t+1)*δ := by
  by_cases small : k ≤ δ-k+1
  · simp only [Nat.min_eq_left small]
    omega
  · simp only [Nat.min_eq_right (show δ-k+1 ≤ k by omega)]
    refine ⟨by omega,by omega,?_⟩
    have peelK : k*(k-1) + k = k*k := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have split : δ = (δ-k)+k := by omega
    rw [Nat.add_sub_cancel]
    conv => rhs; rhs; rw [split]
    rw [Nat.succ_mul] at degree
    conv at degree => rhs; rw [split]
    grind

end Jung
