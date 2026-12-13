import Stability.Extension
import Stability.Contacts

/-! Reduction to forbidden forests all the way down to order 2n−2. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle.Stability
open TreeCycle.Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X D : Finset U} {S Z : Finset V} {C : List V}
variable {m k r : ℕ}

/-- The balanced split, possible only at the boundary and for odd m. -/
def Split (n : ℕ) (G : SimpleGraph V) (m : ℕ) : Prop :=
  Fintype.card V + 2 = 2 * n ∧ Odd m ∧
    ∃ A : Finset V, G = across A ∧ A.card = Aᶜ.card

theorem split_or_longest (ht : T.IsTree) (hn : 3 ≤ Fintype.card U)
    (hs : Side T X) (hx : X.card ≤ Xᶜ.card) (hm : 3 ≤ m)
    (hN : 2 * Fintype.card U ≤ Fintype.card V + 2)
    (hf : ¬T.IsContained Gᶜ) (hb : ¬HasCycle G m) :
    Split (Fintype.card U) G m ∨ ∃ C, Longest G C ∧ C.length < m ∧ C.toFinsetᶜ.card < X.card := by
  obtain ⟨hd,C,hC,hz,ho⟩ := boundary_omitted ht hn hs hx hN hf
  by_cases hc : m ≤ C.length
  · have tie : Fintype.card V + 2 = 2 * Fintype.card U := by
      by_contra hh
      obtain ⟨h,D,hD,hz',_⟩ := few_omitted ht (by omega) hs hx (by omega) hf
      exact hb (hD.all_lengths h hz' hm (hc.trans (hD.maximal _ hC.toCircuit)))
    exact Or.inl ⟨tie,hC.spectrum hd (by rw [Nat.even_iff]; omega) hz hm hc hb⟩
  exact Or.inr ⟨C,hC,by omega,ho⟩

/-- Every avoiding coloring, except possibly the split, loses fewer
than 3n vertices to a graph avoiding all independent deletion forests.
The budget is N+1−m with truncated subtraction. -/
theorem stability (ht : T.IsTree) (hn : 3 ≤ Fintype.card U)
    (hs : Side T X) (hx : X.card ≤ Xᶜ.card) (hm : 3 ≤ m)
    (hN : 2 * Fintype.card U ≤ Fintype.card V + 2)
    (hf : ¬T.IsContained Gᶜ) (hb : ¬HasCycle G m) :
    Split (Fintype.card U) G m ∨
    ∃ S : Finset V, Sᶜ.card < 3 * Fintype.card U ∧
      Free T Gᶜ S (Fintype.card V + 1 - m) := by
  rcases split_or_longest ht hn hs hx hm hN hf hb with h|⟨C,hC,hc,hz⟩
  · exact Or.inl h
  right
  have ho := order_split hC.toCircuit
  have ha := card_compl_add_card X
  have hp : 0 < Fintype.card V := by omega
  have hmass : mass Gᶜ univ ≤ (Fintype.card U - 2) * Fintype.card V := by
    rw [mass_univ,edgeFinset_card,← Nat.card_eq_fintype_card]
    exact Erdos548.tree_free_edge_bound T ht (by omega) Gᶜ hp hf
  let S := C.toFinset
  let I := contacts G S Sᶜ
  have hi : I.card ≤ 2 * Fintype.card U + Sᶜ.card :=
    contact_bound hC (by omega) (by omega) hmass Subset.rfl
  have sub : (S \ I)ᶜ ⊆ Sᶜ ∪ I := by
    intro v hv
    by_cases h : v ∈ I
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_compl.mpr fun e => mem_compl.mp hv (mem_sdiff.mpr ⟨e,h⟩))
  refine ⟨S \ I,(card_le_card sub).trans_lt ((card_union_le _ _).trans_lt ?_),?_⟩
  · change Sᶜ.card < X.card at hz
    omega
  apply free_of_cut hf (Z := Sᶜ) _ (by unfold S; omega)
  intro v hv w hw
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  exact (compl_adj _ _ _).mpr ⟨fun e => mem_compl.mp hw (e ▸ hv),
    fun e => hn (mem_contacts.mpr ⟨hv,w,hw,e.symm⟩)⟩

end TreeCycle.Stability
