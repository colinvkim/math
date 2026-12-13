import TreeCycle.Statement
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
Ramsey statements purely in terms of Mathlib's graph copies.
A second formulation of the long-cycle result also covers paths.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V} {n m : ℕ}

private lemma cyclic_step (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔
      i.val = (j.val + 1) % m ∨ j.val = (i.val + 1) % m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  simp only [cycleGraph_adj,sub_eq_iff_eq_add',Fin.ext_iff,Fin.val_add,Fin.val_one]

/-- A length-m simple closed walk and a copy of C_m are equivalent witnesses. -/
theorem cycle_iff_copy (hm : 3 ≤ m) :
    HasCycle G m ↔ Nonempty ((cycleGraph m).Copy G) := by
  constructor
  · rintro ⟨v,p,hp,rfl⟩
    obtain ⟨C,hc,hl⟩ := of_walk p hp
    rw [← hl]
    have succ (i j : Fin C.length) (e : j.val = (i.val+1) % C.length) :
        G.Adj (C.get i) (C.get j) := by
      have h := hc.step (List.getElem_mem i.isLt)
      rw [List.formPerm_apply_getElem _ hc.nd] at h
      have eq : j = ⟨(i.val+1) % C.length, Nat.mod_lt _ (by have := hc.three; omega)⟩ :=
        Fin.ext e
      rw [eq]
      exact h
    refine ⟨⟨⟨C.get, ?_⟩, List.nodup_iff_injective_get.mp hc.nd⟩⟩
    intro i j h
    exact ((cyclic_step hc.three i j).mp h).elim (fun e => (succ j i e).symm) (succ i j)
  · rintro ⟨f⟩
    have step (i j : Fin m) (e : j.val = (i.val + 1) % m) : G.Adj (f i) (f j) :=
      f.toHom.map_rel ((cyclic_step hm i j).mpr (.inr e))
    have h : Circuit G (List.ofFn f) := by
      refine ⟨List.nodup_ofFn.mpr f.injective', ?_, by simpa, ?_⟩
      · apply List.isChain_iff_getElem.mpr
        intro i hi
        rw [List.getElem_ofFn,List.getElem_ofFn]
        rw [List.length_ofFn] at hi
        exact step _ _ (Nat.mod_eq_of_lt hi).symm
      · intro x hx y hy
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_ofFn] at hx
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_ofFn] at hy
        simp only [Option.mem_def,Option.some.injEq] at hx hy
        subst x y
        apply step
        simp only [List.length_ofFn, Nat.sub_add_cancel (by omega : 1 ≤ m),Nat.mod_self]
    simpa using h.hasCycle

/-- The published conjecture stated as the existence of ordinary graph copies. -/
theorem conjecture_graph (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hm : 5 ≤ m) (ho : Odd m) (hn : (2*m+1) / 3 ≤ n) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)}
      (2*n-1) := by
  simp_rw [← cycle_iff_copy (show 3 ≤ m by omega)]
  exact conjecture_expanded T ht hm ho hn

/-- The general odd formula, using the same graph-copy convention on both sides. -/
theorem odd_graph (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hn : 2 ≤ n) (X : Finset (Fin n))
    (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (hx : 2 * X.card ≤ n) (hm : 3 ≤ m) (ho : Odd m) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)}
      (max (2*n-1) (m+X.card-1)) := by
  simp_rw [← cycle_iff_copy hm]
  exact odd_expanded T ht hn X hs hx hm ho

/-- Paths and cycles are T-good once m ≥ 2n-a, for either parity.
In particular this gives the tree case of Allen–Brightwell–Skokan,
Conjecture 34 in the accepted version of "Ramsey-goodness – and otherwise". -/
theorem long_graph (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hn : 2 ≤ n) (X : Finset (Fin n))
    (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (hx : 2 * X.card ≤ n) (hm : 2*n ≤ m + X.card) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((pathGraph m).Copy B)} (m+X.card-1) ∧
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)} (m+X.card-1) := by
  have he := Finset.card_compl_add_card X
  rw [Fintype.card_fin] at he
  have hside : Side T X := fun x y => hs x y
  have hthree : 3 ≤ m := by omega
  have hc : IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)} (m+X.card-1) := by
    simp_rw [← cycle_iff_copy hthree]
    exact long_formula ht (by simpa) hside (by omega) (by simpa)
  refine ⟨⟨?_,?_⟩,hc⟩
  · intro B
    exact (hc.1 B).imp_right (IsContained.mono_left pathGraph_le_cycleGraph)
  · intro k hk
    have hpath : (pathGraph m).Connected := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      exact pathGraph_connected l
    exact lower_connected ht (by simpa) hside (by omega) (by omega) hpath hk

end TreeCycle
