import TreeCycle.Lower
import TreeCycle.Upper

/-!
Tree versus cycle Ramsey numbers. The lower bounds apply at every
smaller order, so the results are stated as least-number characterizations.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable [Fintype V] {T : SimpleGraph V} {m n : ℕ}

/-- R(T,C_m) = N, including both existence and minimality. -/
def IsRamseyNumber (T : SimpleGraph V) (m N : ℕ) : Prop :=
  IsLeast {k | Forces T m k} N

/-- Conjecture 1 of Huang, Zhang and Chen (arXiv 2607.17831, v1, page 2).
The displayed condition on n is equivalent to n ≥ ceil((2m-1)/3). -/
theorem huang_zhang_chen (ht : T.IsTree) (hm : 5 ≤ m) (ho : Odd m)
    (hn : 2 * m ≤ 3 * Fintype.card V + 1) :
    IsRamseyNumber T m (2 * Fintype.card V - 1) := by
  constructor
  · intro G
    exact threshold_upper ht hm hn (by rw [Fintype.card_fin]; omega) G
  · intro k hk
    exact lower_odd ht ho hk

/-- Exact formula for every odd length, down to triangles. -/
theorem odd_formula [DecidableEq V] {X : Finset V} (ht : T.IsTree)
    (hn : 2 ≤ Fintype.card V) (hs : Side T X) (hx : X.card ≤ Xᶜ.card)
    (hm : 3 ≤ m) (ho : Odd m) :
    IsRamseyNumber T m (max (2 * Fintype.card V - 1) (m + X.card - 1)) := by
  constructor
  · intro G
    exact upper ht hn hs hx hm (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) G
  · intro k hk
    have h₁ := lower_odd ht ho (show Forces T m k from hk)
    have h₂ := card_compl_add_card X
    by_cases h : X.card ≤ m
    · exact max_le h₁ (lower_long ht hn hs hx h hk)
    · omega

/-- Exact formula in the long-cycle range, with no parity hypothesis. -/
theorem long_formula [DecidableEq V] {X : Finset V} (ht : T.IsTree)
    (hn : 2 ≤ Fintype.card V) (hs : Side T X) (hx : X.card ≤ Xᶜ.card)
    (hm : 2 * Fintype.card V ≤ m + X.card) :
    IsRamseyNumber T m (m + X.card - 1) := by
  have h₂ := card_compl_add_card X
  constructor
  · intro G
    exact upper ht hn hs hx (by omega) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) G
  · intro k hk
    exact lower_long ht hn hs hx (by omega) hk

private lemma balanced_tree (hn : 2 ≤ n) :
    ∃ T : SimpleGraph (Fin n), ∃ X, T.IsTree ∧ Side T X ∧ X.card = n / 2 := by
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq (show n/2 ≤ (univ : Finset (Fin n)).card by
    rw [card_univ,Fintype.card_fin]; omega)
  have hy := card_compl_add_card X
  rw [Fintype.card_fin] at hy
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Xᶜ.card by omega)
  have hb := mem_compl.mp hb
  haveI : Nonempty (Fin n) := ⟨a⟩
  have hc : (across X).Connected := by
    constructor
    intro x y
    have step (z) : (across X).Reachable a z := by
      by_cases hz : z ∈ X
      · have hab : (across X).Adj a b := iff_of_true ha hb
        have hzb : (across X).Adj z b := iff_of_true hz hb
        exact hab.reachable.trans hzb.symm.reachable
      · exact Adj.reachable (G := across X) (iff_of_true ha hz)
    exact (step x).symm.trans (step y)
  obtain ⟨S,hS,ht⟩ := hc.exists_isTree_le
  exact ⟨S,X,ht,fun _ _ h => hS h,hx⟩

/-- Exact all-tree threshold, in both directions. A spanning tree
of a balanced complete bipartite graph witnesses sharpness. -/
theorem sharp_threshold (hn : 2 ≤ n) (hm : 5 ≤ m) (ho : Odd m) :
    (∀ T : SimpleGraph (Fin n), T.IsTree → IsRamseyNumber T m (2*n-1)) ↔
      2 * m ≤ 3 * n + 1 := by
  constructor
  · intro hall
    obtain ⟨T,X,ht,hs,hx⟩ := balanced_tree hn
    have hh := card_compl_add_card X
    rw [Fintype.card_fin] at hh
    have hf := (hall T ht).1
    change Forces T m (2*n-1) at hf
    by_contra! he
    have hl := lower_long ht (by simpa) hs (by omega) (by omega) hf
    omega
  · intro hu T ht
    simpa using huang_zhang_chen ht hm ho (by simpa)

end TreeCycle
