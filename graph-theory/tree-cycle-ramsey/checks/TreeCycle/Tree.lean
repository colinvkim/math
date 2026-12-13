import TreeCycle.Base
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Either class of a tree accounts for all its edges exactly once. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {X : Finset V}

/-- X is one of the two color classes. -/
def Side (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → (x ∈ X ↔ y ∉ X)

lemma Side.no_internal (hs : Side G X) {x : V} (hx : x ∈ X) : deg G X x = 0 := by
  rw [deg_zero]
  exact fun y hy hxy => (hs hxy).mp hx hy

lemma Side.zero (hs : Side G X) : mass G X = 0 :=
  sum_eq_zero fun _ hx => hs.no_internal hx

variable [Fintype V] [DecidableEq V]

lemma Side.other (hs : Side G X) : Side G Xᶜ := by
  intro x y h
  simp only [mem_compl,hs h]

lemma exists_side (h : G.IsTree) : ∃ X, Side G X ∧ X.card ≤ Xᶜ.card := by
  obtain ⟨f⟩ := h.isBipartite
  let X := univ.filter fun x => f x = 0
  have hs : Side G X := by
    intro x y hxy
    have hn := f.valid hxy
    simp only [X, mem_filter, mem_univ, true_and]
    generalize f x = a at hn ⊢
    generalize f y = b at hn ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  rcases le_total X.card Xᶜ.card with h₁ | h₁
  · exact ⟨_,hs,h₁⟩
  · exact ⟨_,hs.other,by simpa⟩

lemma Side.total (hs : Side G X) (ht : G.IsTree) :
    (∑ y ∈ Xᶜ, deg G X y) + 1 = Fintype.card V := by
  have hp := mass_partition G X
  rw [hs.zero,hs.other.zero,cross_flip,mass_univ] at hp
  have hc := ht.card_edgeFinset
  omega

lemma Side.nonisolated (hs : Side G X) (ht : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {y} (hy : y ∈ Xᶜ) : 1 ≤ deg G X y := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,he⟩ := ht.isConnected.preconnected.exists_adj_of_nontrivial y
  exact card_pos.mpr ⟨x, mem_nb.mpr ⟨(hs he.symm).mpr (mem_compl.mp hy), he⟩⟩

lemma Side.pos (hs : Side G X) (ht : G.IsTree)
    (hn : 2 ≤ Fintype.card V) : 1 ≤ X.card := by
  by_contra! hn'
  have hy : 0 < Xᶜ.card := by have := card_compl_add_card X; omega
  obtain ⟨y,hy⟩ := card_pos.mp hy
  exact (Nat.not_le.mpr hn') ((hs.nonisolated ht hn hy).trans (deg_le _ _ _))

lemma Side.excess (hs : Side G X) (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    (∑ y : ↥(Xᶜ), (deg G X y.val - 1)) + 1 = X.card := by
  have he : ∑ y : ↥(Xᶜ), ((deg G X y.val - 1) + 1) = ∑ y ∈ Xᶜ, deg G X y := by
    rw [← sum_coe_sort Xᶜ (deg G X)]
    exact sum_congr rfl fun y _ => Nat.sub_add_cancel (hs.nonisolated ht hn y.property)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_coe] at he
  have hh := hs.total ht
  have := card_compl_add_card X
  omega

end TreeCycle
