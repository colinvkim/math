import Jung.Sums

/-!
The prescribed-end bound, on one large block. The only hypotheses about
the graph are encoded in Marks. In particular avg is the marked-vertex
lemma in the written proof for a fixed pair of terminals. The label change,
admissibility, terminal loss and bound on the sum of shares are proved here.
-/

namespace Jung
open Classical
variable {ι V : Type} {k p d : Nat} {R : Options ι V k}

/-- p is the order of the marked path. d is the maximum terminal path
length. old records the allocated share on that path and the original
label off it. The marked and terminal lists may overlap. -/
structure Marks (R : Options ι V k) (p d : Nat) where
  adj : V → V → Prop
  mark : V → Prop
  terminal : V → Prop
  old : V → Nat
  size : total R.vertices (fun v => ind (mark v)) = p
  ends : total R.vertices (fun v => ind (terminal v)) ≤ 2
  cap : ∀ v, mark v → old v ≤ p-1
  degree : ∀ v, 2 ≤ total R.vertices (fun u => ind (adj v u))
  counted : ∀ v, R.height v + 2 < old v → old v ≤
    total R.vertices (fun u => ind (adj v u ∧ (mark u ∨ old v ≤ old u)))
  avg : ∀ q : V → Nat,
    (∀ v, ¬terminal v → q v ≤
      total R.vertices (fun u => ind (adj v u ∧ (terminal u ∨ mark u ∨ q v ≤ q u)))) →
    total R.vertices (fun v => q v * ind (mark v ∧ ¬terminal v)) ≤
      d * total R.vertices (fun v => ind (mark v ∧ ¬terminal v))

namespace Marks
variable (B : Marks R p d)

noncomputable def Q := total R.vertices (fun v => B.old v * ind (B.mark v))

/-- Only large old labels genuinely supported inside the block survive.
At marked vertices with old≤height+2 the loss is covered by that height. -/
noncomputable def fresh (r : Nat) (v : V) : Nat :=
  if (B.mark v ∧ B.old v ≤ R.height v + 2) ∨ (¬B.mark v ∧ r < R.height v)
  then 2 else max 2 (B.old v-r)

theorem minimum (r : Nat) (v : V) : 2 ≤ B.fresh r v := by
  unfold fresh
  split <;> omega

theorem eligible {r : Nat} (cut : R.Cut r) (v : V) :
    B.fresh r v ≤ total R.vertices (fun u =>
      ind (B.adj v u ∧ (B.terminal u ∨ B.mark u ∨ B.fresh r v ≤ B.fresh r u))) := by
  by_cases low : B.fresh r v ≤ 2
  · refine Nat.le_trans low (Nat.le_trans (B.degree v) ?_)
    apply total_mono
    intro u _
    by_cases ad : B.adj v u
    · have h : B.adj v u ∧ (B.terminal u ∨ B.mark u ∨ B.fresh r v ≤ B.fresh r u) :=
        ⟨ad, Or.inr (Or.inr (Nat.le_trans low (B.minimum r u)))⟩
      rw [yes h]
      exact ind_le _
    · rw [no ad]
      omega
  have high : R.height v + 2 < B.old v ∧ B.fresh r v + r = B.old v := by
    unfold fresh at low ⊢
    split <;> grind
  let good (u : V) := B.adj v u ∧ (B.terminal u ∨ B.mark u ∨ B.fresh r v ≤ B.fresh r u)
  let former (u : V) := B.adj v u ∧ (B.mark u ∨ B.old v ≤ B.old u)
  have point (u : V) : ind (former u) ≤ ind (good u) + ind (r < R.height u) := by
    by_cases h : former u
    · rw [yes h]
      by_cases dropped : r < R.height u
      · rw [yes dropped]
        omega
      have works : good u := by
        refine ⟨h.1,Or.inr ?_⟩
        by_cases mark : B.mark u
        · exact Or.inl mark
        have more := h.2.resolve_left mark
        apply Or.inr
        have eq : B.fresh r u = max 2 (B.old u-r) := by
          simp [fresh, mark, dropped]
        omega
      rw [yes works]
      omega
    · rw [no h]
      omega
  have sum := total_mono R.vertices (f:=fun u => ind (former u))
    (g:=fun u => ind (good u) + ind (r < R.height u)) (fun u _ => point u)
  rw [total_add, ← R.count_eq] at sum
  have paid : B.old v ≤ total R.vertices (fun u => ind (good u)) + R.count r :=
    Nat.le_trans (B.counted v high.1) sum
  have := cut.2
  change B.fresh r v ≤ total R.vertices (fun u => ind (good u))
  omega

theorem charge (r : Nat) (v : V) (mark : B.mark v) :
    B.old v ≤ B.fresh r v + r + (R.height v-r) := by
  unfold fresh
  split <;> grind

theorem crude : B.Q ≤ (p-1)*p := by
  have h := total_mono R.vertices (f:=fun v => B.old v * ind (B.mark v))
    (g:=fun v => (p-1)*ind (B.mark v)) (by
      intro v _
      by_cases m : B.mark v
      · exact Nat.mul_le_mul_right _ (B.cap _ m)
      · simp [no m])
  rw [total_mul, B.size] at h
  exact h

/-- Form (14) with integral d and the sum of excess heights. -/
theorem detour (hp : 3 ≤ p) {r : Nat} (cut : R.Cut r) :
    B.Q ≤ (p-2)*(d+r) + R.fee r + 2*(p-1) := by
  by_cases large : p-1 ≤ d+r
  · have a := Nat.mul_le_mul_left (p-2) large
    have c : (p-1)*p = (p-2)*(p-1) + 2*(p-1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    have := B.crude
    omega
  let kept (v : V) := ind (B.mark v ∧ ¬B.terminal v)
  let refund := (p-1) - (d+r)
  have point (v : V) :
      B.old v * ind (B.mark v) + d * kept v ≤
       (d+r)*ind (B.mark v) + refund*ind (B.terminal v) +
       B.fresh r v * kept v + (R.height v-r) := by
    by_cases m : B.mark v
    · by_cases t : B.terminal v
      · have c := B.cap v m
        have z : kept v = 0 := no (fun h => h.2 t)
        rw [z,yes m,yes t]
        unfold refund
        omega
      · have q := B.charge r v m
        simp only [kept, yes m, no t, yes (And.intro m t), Nat.mul_one, Nat.mul_zero]
        omega
    · have z : kept v = 0 := no (fun h => m h.1)
      rw [z,no m]
      omega
  have sum := total_mono R.vertices
    (f:=fun v => B.old v * ind (B.mark v) + d * kept v)
    (g:=fun v => (d+r)*ind (B.mark v) + refund*ind (B.terminal v) +
       B.fresh r v * kept v + (R.height v-r)) (fun v _ => point v)
  rw [total_add, total_mul, total_add, total_add, total_add, total_mul,
    total_mul, B.size] at sum
  have avg := B.avg (B.fresh r) (fun v _ => B.eligible cut v)
  have endLoss := Nat.mul_le_mul_left refund B.ends
  have finish : (d+r)*p + refund*2 = (p-2)*(d+r) + 2*(p-1) := by
    have one : p = (p-2)+2 := by omega
    have two : p-1 = (d+r)+refund := by unfold refund; omega
    grind
  unfold kept at sum
  unfold Q Options.fee
  omega

end Marks
end Jung
