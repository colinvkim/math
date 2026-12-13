import HostDegree.Product
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

/-! A six-vertex obstruction to Luo and Peng, Conjecture 1.4. -/

open SimpleGraph Finset TreeCycle

namespace HostDegree

/-- The path 0–1–2–3–4 with leaf 5 attached to vertex 1. -/
def branch : SimpleGraph (Fin 6) where
  Adj i j := i.val + 1 = j.val ∧ j.val < 5 ∨ j.val + 1 = i.val ∧ i.val < 5 ∨
    i = 1 ∧ j = 5 ∨ j = 1 ∧ i = 5
  symm := by intro i j; tauto
  loopless := ⟨by intro i; omega⟩

instance : DecidableRel branch.Adj := fun i j => by unfold branch; dsimp; infer_instance

def threeThree : SimpleGraph (Fin 2 × Fin 3) where
  Adj x y := x.1 ≠ y.1
  symm := fun _ _ h => Ne.symm h
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel threeThree.Adj := fun i j =>
  inferInstanceAs (Decidable (i.1 ≠ j.1))

lemma branch_connected : branch.Connected := by
  have all (v : Fin 6) : branch.Reachable 1 v := by
    have a : branch.Reachable 1 2 := Adj.reachable (by decide)
    have b : branch.Reachable 1 3 := a.trans (Adj.reachable (by decide))
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact Reachable.rfl
    · exact a
    · exact b
    · exact b.trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

lemma branch_tree : branch.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨branch_connected,?_⟩
  have hs : ∑ x, branch.degree x = 10 := by decide
  rw [sum_degrees_eq_twice_card_edges,edgeFinset_card] at hs
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin]
  omega

lemma branch_max : branch.maxDegree = 3 := by
  apply le_antisymm
  · exact branch.maxDegree_le_of_forall_degree_le 3 (by decide)
  · exact le_trans (by decide) (branch.degree_le_maxDegree 1)

lemma branch_excluded : ¬branch ⊑ threeThree := by
  rintro ⟨f⟩
  let A : Finset (Fin 6) := {0,2,4,5}
  have col (x : Fin 6) (hx : x ∈ A) : (f x).1 = (f 2).1 := by
    have same (a b c : Fin 6) (h : branch.Adj a b) (g : branch.Adj c b) :
        (f a).1 = (f c).1 := by
      have ex : (f a).1 ≠ (f b).1 := f.toHom.map_adj h
      have ey : (f c).1 ≠ (f b).1 := f.toHom.map_adj g
      omega
    simp [A] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact same 0 1 2 (by decide) (by decide)
    · rfl
    · exact same 4 3 2 (by decide) (by decide)
    · exact same 5 1 2 (by decide) (by decide)
  have hc : A.card ≤ (univ : Finset (Fin 3)).card := by
    apply card_le_card_of_injOn (fun x => (f x).2) (fun _ _ => mem_univ _)
    intro i hi j hj e
    exact f.injective (Prod.ext ((col i hi).trans (col j hj).symm) e)
  exact (by decide : ¬A.card ≤ (univ : Finset (Fin 3)).card) hc

lemma three_missing (x : Fin 2 × Fin 3) : deg threeThreeᶜ univ x ≤ 2 := by
  have hd : ∀ v, threeThree.degree v = 3 := by decide
  have := missing_eq (H := threeThree) x
  rw [hd,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at this
  omega

open scoped Classical

/-- q = 6, k = 1 and L = 3. This refutes even the larger of the two
proposed degree bounds, for every clique order m ≥ 2. -/
theorem tree_counterexample (m : ℕ) (hm : 2 ≤ m) :
    branch.IsTree ∧ branch.maxDegree = 3 ∧
    ∃ H : SimpleGraph (Fin (6*(m-1))),
      6*(m-1) - 6 + max (6/2) branch.maxDegree ≤ H.minDegree ∧ ¬Arrows H branch m := by
  have hpos : 0 < 6*(m-1) := by omega
  haveI : NeZero (6*(m-1)) := ⟨hpos.ne'⟩
  obtain ⟨H,hd,hno⟩ := product_obstruction (Fin (6*(m-1))) hm
    (by rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega)
    branch_connected.preconnected branch_excluded three_missing
  refine ⟨branch_tree,branch_max,H,?_,hno⟩
  apply H.le_minDegree_of_forall_le_degree
  intro x
  have := hd x
  have h := missing_eq (H := H) x
  rw [Fintype.card_fin] at h
  rw [branch_max]
  omega

end HostDegree
