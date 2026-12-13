import TreeCycle.Exact

/-!
Reader's specification. These two statements expand the auxiliary predicates
and give the conjecture and the general odd formula directly in Mathlib terms.
No assumption about a chosen bipartition is needed in the conjecture.
-/

open SimpleGraph

namespace TreeCycle

theorem conjecture_expanded {n m : ℕ} (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hm : 5 ≤ m) (ho : Odd m) (hn : (2*m+1) / 3 ≤ n) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ ∃ v, ∃ p : B.Walk v v, p.IsCycle ∧ p.length = m}
      (2*n-1) := by
  have h := huang_zhang_chen ht hm ho (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  exact h

theorem odd_expanded {n m : ℕ} (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hn : 2 ≤ n) (X : Finset (Fin n))
    (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (hx : 2 * X.card ≤ n) (hm : 3 ≤ m) (ho : Odd m) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ ∃ v, ∃ p : B.Walk v v, p.IsCycle ∧ p.length = m}
      (max (2*n-1) (m+X.card-1)) := by
  have he := Finset.card_compl_add_card X
  rw [Fintype.card_fin] at he
  have h := odd_formula ht (by simpa) (show Side T X from fun x y => hs x y) (by omega) hm ho
  rw [Fintype.card_fin] at h
  exact h

end TreeCycle
