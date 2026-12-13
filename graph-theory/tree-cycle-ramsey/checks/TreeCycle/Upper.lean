import TreeCycle.Reduction
import TreeCycle.Bondy

/-! The full Ramsey upper bound, including even lengths. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {U : Type} [Fintype V] [Fintype U]
variable {T : SimpleGraph U} {X : Finset U} {m : ℕ}

/-- Every simple graph G (blue), when its order is at least both 2n-1
and m+a-1, has an m-cycle or contains the specified tree in red. -/
theorem upper [DecidableEq U]
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card U) (hs : Side T X) (hx : X.card ≤ Xᶜ.card)
    (hm : 3 ≤ m) (hN : 2 * Fintype.card U ≤ Fintype.card V + 1)
    (hM : m + X.card ≤ Fintype.card V + 1) (G : SimpleGraph V) :
    T.IsContained Gᶜ ∨ HasCycle G m := by
  by_cases hf : T.IsContained Gᶜ
  · exact Or.inl hf
  obtain ⟨hd,C,hc,hz,ha⟩ := few_omitted ht hn hs hx hN hf
  have ho := order_split hc.toCircuit
  exact Or.inr (hc.all_lengths hd hz hm (by omega))

/-- The upper bound of Huang, Zhang and Chen's conjecture. The threshold
n ≥ ⌈(2m-1)/3⌉ is written without division. -/
theorem threshold_upper (ht : T.IsTree) (hm : 5 ≤ m)
    (hn : 2*m ≤ 3*Fintype.card U + 1)
    (hN : 2 * Fintype.card U ≤ Fintype.card V + 1) (G : SimpleGraph V) :
    T.IsContained Gᶜ ∨ HasCycle G m := by
  obtain ⟨X,hs,hx⟩ := exists_side ht
  have := card_compl_add_card X
  exact upper ht (by omega) hs hx (by omega) hN (by omega) G

end TreeCycle
