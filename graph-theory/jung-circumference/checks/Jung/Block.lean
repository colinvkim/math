import Jung.Marks

namespace Jung
open Classical
variable {ι V : Type} {k p d c e D : Nat} {R : Options ι V k}

/-- The graph inputs from a single block. Each individual gap pays
for every distinct pair of options. The variable e counts all contacts
in excess of k before dispensable blockers were removed. -/
structure Routes (R : Options ι V k) (d c e : Nat) where
  gap : ι → Nat
  length : 2*(k+e) + total R.xs gap ≤ c
  bound : ∀ i x y, R.valid i x y →
    d + Options.bonus (R.weight i x, R.weight (R.step i) y) ≤ gap i

theorem Routes.pay (T : Routes R d c e) (hk : 3 ≤ k)
    {plan : ι → Nat × Nat} (best : ∀ i, R.best i (plan i)) :
    k*(d+2) + (2*e + total R.xs (fun i => Options.bonus (plan i))) ≤ c := by
  let strong (i) := ind ((R.layer 0).Strong i)
  have priced (i) : d * strong i + Options.bonus (plan i) ≤ T.gap i := by
    have small : d * strong i ≤ d := by
      exact Nat.le_trans (Nat.mul_le_mul_left _ (ind_le _)) (by simp)
    rcases (best i).1 with z | ⟨x,y,ok,eq⟩
    · have zero : Options.bonus (plan i) = 0 := by
        rw [z]
        simp [Options.bonus,Options.score,ind]
      rw [zero, Nat.add_zero]
      by_cases pos : (R.layer 0).Strong i
      · obtain ⟨x,y,hx,hy,ne⟩ := pos
        have h := T.bound i x y ⟨hx,hy,ne⟩
        omega
      · have none : strong i = 0 := no pos
        rw [none,Nat.mul_zero]
        omega
    · rw [eq]
      have h := T.bound i x y ok
      omega
  have sum := total_mono R.xs (f:=fun i => d*strong i + Options.bonus (plan i))
    (g:=T.gap) (fun i _ => priced i)
  rw [total_add, total_mul] at sum
  have full : d*k ≤ d*total R.xs strong :=
    Nat.mul_le_mul_left _ ((R.layer 0).enough (by omega))
  have cap := T.length
  rw [Nat.mul_add, Nat.mul_comm k d]
  omega

/-- The complete weighted block argument in Sections 4 and 5.
The assumptions isolate the marked path estimate and the individual
graph routes, not the weighted conclusion. -/
theorem block (B : Marks R p d) (T : Routes R d c e)
    (hk : 3 ≤ k) (pk : k ≤ p) (Dpos : 1 ≤ D)
    (cap : ∀ v, R.height v + 3 ≤ p) (contacts : R.xs.length ≤ k+e)
    (bad : c < k*(D+1)) :
    B.Q < (p-2)*(D-1) + 2*(p-1) := by
  obtain ⟨r,rp,cut⟩ := R.cutoff cap
  obtain ⟨plan,ok⟩ := R.choose
  have detour := B.detour (by omega) cut
  have toll := R.restore hk pk cap contacts cut rp ok
  have paid := T.pay hk ok
  have budget := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt paid bad)
    (show 0 < p-2 by omega)
  have target : (p-2)*(d+r) + R.fee r < (p-2)*(D-1) := by
    have split : D = (D-1)+1 := by omega
    have step : k * ((p-2)*(d+r) + R.fee r) < k * ((p-2)*(D-1)) := by
      rw [split] at budget
      grind
    exact Nat.lt_of_mul_lt_mul_left step
  omega

/-- The graph data for a block of order p on the path, with Q the sum
of its allocated shares. The projection domain is allowed to be larger. -/
def Witness (k c p Q : Nat) : Prop :=
  ∃ (ι V : Type) (R : Options ι V k) (d e : Nat) (B : Marks R p d),
    Nonempty (Routes R d c e) ∧ (∀ v, R.height v + 3 ≤ p) ∧
    R.xs.length ≤ k+e ∧ B.Q = Q

/-- The large-block estimate (19), using the crude estimate for blocks
of path order below k. -/
theorem large_block {n Q : Nat} (hk : 3 ≤ k) (hd : k-1 ≤ D) (hn : 1 ≤ n)
    (crude : Q ≤ n*(n+1)) (witness : k ≤ n+1 → Witness k c (n+1) Q)
    (bad : c < k*(D+1)) :
    Q + (D-1) ≤ (D+1)*n := by
  have strip (t : Nat) : (n-1)*t + t = n*t := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]
  have peeled := strip (D-1)
  have paid : (D+1)*n = n*(D-1) + 2*n := by
    conv => lhs; rw [show D+1=D-1+2 by omega, Nat.add_mul, Nat.mul_comm (D-1) n]
  by_cases wide : k ≤ n+1
  · obtain ⟨ι,V,R,d,e,B,⟨T⟩,cap,contacts,eq⟩ := witness wide
    have h := block B T hk wide (by omega) cap contacts bad
    have n1 : n+1-2 = n-1 := by omega
    rw [eq,n1,Nat.add_sub_cancel] at h
    omega
  · have b := Nat.mul_le_mul_left (n-1) (show n ≤ D-1 by omega)
    have := strip n
    rw [Nat.mul_succ] at crude
    omega

end Jung
