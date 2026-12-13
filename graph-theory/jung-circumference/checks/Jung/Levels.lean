import Jung.Runs

/-! The three numerical alternatives of Lemma 8. Denominators are cleared. -/

namespace Jung

theorem base_arithmetic {m k A F e : Nat} (hk : 3 ≤ k) (hm : 2 ≤ m)
    (inc : m * (k - 1) ≤ (m - 1) * A + (k + e))
    (run : 2 * A + 2 * m ≤ F + 2) :
    m * k ≤ m * F + 2 * e := by
  have paid := Nat.mul_le_mul_left m run
  have ma : m * A = (m-1) * A + A := by
    conv => lhs; rw [show m = (m-1)+1 by omega]
    rw [Nat.succ_mul]
  have mk : m * k = m * (k-1) + m := by
    conv => lhs; rw [show k = (k-1)+1 by omega]
    rw [Nat.mul_succ]
  have mm := Nat.mul_le_mul_left m hm
  have km := Nat.mul_le_mul_right k hm
  grind

namespace Layer
open Classical
variable {ι V : Type} {k : Nat} (R : Layer ι V k)

theorem base {F : ι → Nat} (score : R.Score F) (hk : 3 ≤ k)
    {e r : Nat} (cap : R.xs.length ≤ k+e) (hr : 2 ≤ r)
    (low : r ≤ R.vertices.length) :
    r * k ≤ r * total R.xs F + 2 * e := by
  by_cases small : R.many < k - 1
  · have m2 : 2 ≤ R.vertices.length := by omega
    have run := R.run_count score small
    have b := ind_le (∃ i w, R.Block i w)
    have pay := base_arithmetic hk m2 (R.incidence cap (by omega))
      (F:=total R.xs F) (by omega)
    by_cases done : k ≤ total R.xs F
    · exact Nat.le_trans (Nat.mul_le_mul_left r done) (Nat.le_add_right _ _)
    · have h := Nat.mul_le_mul_left (R.vertices.length-r) (show total R.xs F ≤ k by omega)
      have m : R.vertices.length = r + (R.vertices.length-r) := by omega
      rw [m, Nat.add_mul, Nat.add_mul] at pay
      omega
  have h := R.multi_count score
  exact Nat.le_trans (Nat.mul_le_mul_left r (show k ≤ total R.xs F by omega))
    (Nat.le_add_right _ _)

theorem first {F : ι → Nat} (score : R.Score F) (hk : 3 ≤ k)
    {e : Nat} (cap : R.xs.length ≤ k+e) (high : 1 ≤ R.vertices.length) :
    k ≤ 3 * total R.xs F + 2 * e := by
  obtain ⟨u,v⟩ := R.outgoing score hk cap high
  by_cases blocked : ∃ i w, R.Block i w
  · have := v blocked
    omega
  · have := u blocked
    omega

theorem tail {F : ι → Nat} (score : R.Score F) (hk : 3 ≤ k)
    {p : Nat} (pk : k ≤ p) (big : R.vertices.length + 4 ≤ p) :
    k * R.vertices.length ≤ (p-2) * total R.xs F := by
  by_cases zero : R.vertices.length = 0
  · simp [zero]
  by_cases small : R.many < k - 1
  · have run := R.run_count score small
    by_cases block : ∃ i w, R.Block i w
    · rw [yes block] at run
      have bound := (R.outgoing score hk (e:=R.xs.length) (by omega) (by omega)).2 block
      have fit : R.vertices.length ≤ total R.xs F := by omega
      have a := Nat.mul_le_mul_right R.vertices.length bound
      have b := Nat.mul_le_mul_right (total R.xs F)
        (show R.vertices.length + 2 ≤ p - 2 by omega)
      grind
    · rw [no block] at run
      have a := Nat.mul_le_mul_right R.vertices.length
        (show k ≤ (p-2)*2 by omega)
      rw [Nat.mul_assoc] at a
      exact Nat.le_trans a (Nat.mul_le_mul_left _ (by omega))
  · have h := R.multi_count score
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show k ≤ total R.xs F by omega))
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))

end Layer
end Jung
