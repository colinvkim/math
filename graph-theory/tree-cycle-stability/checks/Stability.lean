import Stability.Example

/-! # The optimal bound after deleting a bounded number of vertices

B is the blue graph, T the forbidden red tree. For fixed tree and cycle
deficit, there is a uniform bound d after O(1) vertex deletions if and
only if T can be reduced by a small independent deletion to disjoint
stars of maximum degree d+1. In that case fewer than four times the
tree order deletions always suffice. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle.Stability
open TreeCycle.Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X D : Finset U} {S Z : Finset V} {C : List V}
variable {m k r : ℕ}

open Example
variable {d K : ℕ}

/-- Necessity needs no assumption on the forbidden graph. The cycles in
the counterexamples have target length one more than the interior size. -/
theorem reducible_of_bounded (b : Bounded T k d K) : Reducible T k (d+1) := by
  by_contra hn
  let q := K + k + 2
  let r := d + 1
  let m := q * (r+1) + 1
  have len : K + k + 2 ≤ q * (r+1) := Nat.le_mul_of_pos_right q (by omega)
  let S := core q r k
  have hs : S.card + 1 = m := by rw [show S = core q r k from rfl,core_size]
  have hz : Sᶜ.card = k := by
    have := card_compl_add_card S
    rw [total] at this
    unfold m at hs
    omega
  have hk : Fintype.card (Vertices q r k) + 1 - m = k := by rw [total]; unfold m; omega
  have hf : Free T (red q r k) S Sᶜ.card := by
    intro D hi hD hp
    exact hn ⟨D,hi,by omega,(star_forest (by omega)).pull hp⟩
  have hm : 3 ≤ m := by unfold m; omega
  have h₁ : Sᶜ.card + 1 < m := by unfold m; omega
  obtain ⟨ht,hc⟩ := extension_avoids (by omega : S.card < m) h₁ hf
  obtain ⟨A,ha,hb⟩ := b _ _ hm hk ht hc
  obtain ⟨v,hv,hd⟩ := survives A (by unfold q; omega)
  exact (Nat.not_succ_le_self d) (hd.trans (hb _ hv))

/-- Sharp iff for every order N and target cycle length m with
k = max(0,N+1−m). In particular the result includes both parities,
orders below the threshold and the vacuous cycle constraint. -/
theorem degree_iff (ht : T.IsTree) (hn : 3 ≤ Fintype.card U) :
    (∃ K, Bounded T k d K) ↔ Reducible T k (d+1) := by
  exact ⟨fun ⟨_,b⟩ => reducible_of_bounded b,fun h => ⟨_,bounded_of_reducible ht hn h⟩⟩

/-- The same criterion with an explicit deletion cap. -/
theorem uniform_iff (ht : T.IsTree) (hn : 3 ≤ Fintype.card U) :
    Bounded T k d (4 * Fintype.card U - 1) ↔
      ∃ D : Finset U, T.IsIndepSet (D : Set U) ∧ D.card ≤ k ∧
        (∀ i ∈ Dᶜ, deg T Dᶜ i ≤ d+1) ∧
        ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ, T.Adj i j → deg T Dᶜ i ≤ 1 ∨ deg T Dᶜ j ≤ 1 :=
  ⟨reducible_of_bounded,bounded_of_reducible ht hn⟩

end TreeCycle.Stability
