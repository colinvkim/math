import TreeCycle.Hall
import TreeCycle.External.ErdosSos

/-! A red-tree-free coloring has a dense blue graph whose longest
cycle omits strictly fewer vertices than the smaller class of the tree. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {U : Type} {T : SimpleGraph U} [Fintype V] [Fintype U]

private lemma reduction_arithmetic {N n E R : ℕ} (hn : 2 ≤ n) (hN : 2*n ≤ N + 1)
    (ht : E + R + N = N*N) (hs : R ≤ (n-2)*N) :
    (N-n+2-1)*N ≤ E ∧ N*(N+1) ≤ 2*E := by
  have h₁ : n-2+2 = n := by omega
  have h₂ : N-n+2-1+n = N+1 := by omega
  constructor
  · nlinarith only [ht,hs,congrArg (· * N) h₁,congrArg (· * N) h₂]
  · nlinarith only [ht,hs,congrArg (· * N) h₁,Nat.mul_le_mul_right N hN]

lemma dense_long (ht : T.IsTree) (hn : 2 ≤ Fintype.card U)
    (hN : 2 * Fintype.card U ≤ Fintype.card V + 1) (hf : ¬ T.IsContained Gᶜ) :
    Dense G ∧ ∃ C, Longest G C ∧ Fintype.card V - Fintype.card U + 2 ≤ C.length := by
  have hp : 0 < Fintype.card V := by omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp hp
  have hs := Erdos548.tree_free_edge_bound T ht hn Gᶜ hp hf
  have hr : mass Gᶜ univ ≤ (Fintype.card U - 2)*Fintype.card V := by
    rw [mass_univ, edgeFinset_card, ← Nat.card_eq_fintype_card]
    exact hs
  have hm := mass_compl G univ
  rw [card_univ] at hm
  obtain ⟨he,hd⟩ := reduction_arithmetic hn hN hm hr
  rw [mass_univ] at he
  obtain ⟨v,p,hp,hl⟩ := UnsolvedMath.LongCycle.long_cycle_of_edge_density
    V G (Fintype.card V - Fintype.card U + 2) (by omega) he
  obtain ⟨C,hc,hcl⟩ := of_walk p hp
  obtain ⟨D,hD,hDl⟩ := longest_exists hc
  exact ⟨hd,D,hD,by omega⟩

/-- Circumference bound. Holds without any parity condition. -/
theorem few_omitted [DecidableEq V] [DecidableEq U] {X : Finset U}
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card U)
    (hs : Side T X) (hx : X.card ≤ Xᶜ.card)
    (hN : 2 * Fintype.card U ≤ Fintype.card V + 1) (hf : ¬ T.IsContained Gᶜ) :
    Dense G ∧ ∃ C, Longest G C ∧ C.toFinsetᶜ.card < C.length ∧
      C.toFinsetᶜ.card < X.card := by
  obtain ⟨hd,C,hc,hl⟩ := dense_long ht hn hN hf
  have ho := order_split hc.toCircuit
  have hz : C.toFinsetᶜ.card ≤ C.length := by omega
  refine ⟨hd,C,hc,by omega,?_⟩
  by_contra! ha
  exact hf (hc.embed hd ht hn hs hx hN (by omega) hz ha)

end TreeCycle
