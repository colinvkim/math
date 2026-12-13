import Unbalanced.Layout

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {M Q R W : Finset U} {A B : Finset U} {f : U → V}

namespace Optimal

variable (h : Optimal T G S X M f)
include h

variable {F : Finset V}

/-- Vertices that can be reassigned after moving R. Every retained
vertex of the original partial embedding misses F. -/
def Free (T : SimpleGraph U) (S : Finset V) (X M R : Finset U)
    (f : U → V) (F : Finset V) : Prop :=
  ∀ v ∈ F, v ∉ S ∧ ∀ i ∈ (X \ M) ∪ live T (M \ R), v ≠ f i

lemma cannot_move (sr : R ⊆ M) (nr : R.Nonempty) (free : Free T S X M R f F)
    {g : U → V} (gi : Set.InjOn g R) (go : ∀ i ∈ R, g i ∈ F)
    (ge : ∀ i ∈ R, ∀ j ∈ live T (M \ R), T.Adj i j → ¬ G.Adj (g i) (f j)) :
    False := by
  let L := M \ R
  have sl : L ⊆ X := sdiff_subset.trans h.sub
  have nr' : (X \ L).Nonempty := by
    obtain ⟨i,hi⟩ := nr
    exact ⟨i,mem_sdiff.mpr ⟨h.sub (sr hi),fun he => (mem_sdiff.mp he).2 hi⟩⟩
  let r (i) := if i ∈ R then g i else f i
  have diff (i) (hi : i ∈ R) (j) (hj : j ∈ X ∪ live T L) : g i ≠ f j := by
    obtain ⟨so,ex⟩ := free _ (go _ hi)
    rcases mem_union.mp hj with hx|hj'
    · by_cases hm : j ∈ M
      · exact fun e => so (e.symm ▸ h.inside _ hm)
      exact ex _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩))
    exact ex _ (mem_union_right _ hj')
  have ri : Set.InjOn r (↑(X ∪ live T L) : Set U) := by
    intro i hi j hj e
    unfold r at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact gi a b e
    · exact (diff _ a _ hj e).elim
    · exact (diff _ b _ hi e.symm).elim
    · exact h.inj e
  have rp (i) (hi : i ∈ X) : r i ∈ S ↔ i ∈ L := by
    simp only [r,L,mem_sdiff,h.part,hi,true_and]
    split
    · rename_i a
      simp [a,(free _ (go _ a)).1]
    · simp [‹i ∉ R›]
  have re (i) (hi : i ∈ X) (j) (hj : j ∈ live T L) (e : T.Adj i j) :
      Gᶜ.Adj (r i) (r j) := by
    have jr : j ∉ R := fun h' => (h.side e).mp hi (h.sub (sr h'))
    unfold r
    rw [if_neg jr]
    split
    · rename_i a
      exact (compl_adj _ _ _).mpr ⟨diff _ a _ (mem_union_right _ hj),ge i a j hj e⟩
    exact h.edge _ _ e
  have a := h.minimal sl nr' ri rp re
  have b := card_sdiff_add_card_eq_card sr
  have c := card_pos.mpr nr
  unfold L at a
  omega

/-- Each available position can obstruct at most one move, since a
blue contact has only one neighbor among the vertices being moved.
Thus only singleton Hall obstructions can prevent the exchange. -/
theorem blocked (sr : R ⊆ M) (nr : R.Nonempty) (free : Free T S X M R f F)
    (size : R.card ≤ F.card)
    (into : ∀ i ∈ R, ∀ j ∈ live T (M \ R), T.Adj i j → f j ∈ S)
    (one : ∀ i ∈ R, ∀ l ∈ R, ∀ j ∈ live T (M \ R), T.Adj i j → T.Adj l j → i = l) :
    ∃ i ∈ R, ∀ v ∈ F, ∃ j ∈ live T (M \ R), T.Adj i j ∧ G.Adj v (f j) := by
  by_contra! none
  let t (i : ↥R) := F.filter fun v => ∀ j ∈ live T (M \ R), T.Adj i.val j → ¬ G.Adj v (f j)
  have hall (A : Finset ↥R) : A.card ≤ (A.biUnion t).card := by
    by_cases two : 1 < A.card
    · obtain ⟨i,hi,l,hl,ne⟩ := one_lt_card.mp two
      refine le_trans ((A.card_le_univ.trans (by simpa using size)) : A.card ≤ F.card)
        (card_le_card ?_)
      intro v hv
      by_contra he
      have bad (a : ↥R) (ha : a ∈ A) : ∃ j ∈ live T (M \ R),
          T.Adj a.val j ∧ G.Adj v (f j) := by
        by_contra! good
        exact he (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hv,good⟩⟩)
      obtain ⟨j,hj,ij,e⟩ := bad i hi
      obtain ⟨k,hk,lk,e'⟩ := bad l hl
      have eq : j = k := h.inj (card_le_one.mp (h.sep.one (free _ hv).1) _
        (mem_nb.mpr ⟨into _ i.property _ hj ij,e⟩) _
        (mem_nb.mpr ⟨into _ l.property _ hk lk,e'⟩))
      subst k
      exact ne (Subtype.ext (one _ i.property _ l.property j hj ij lk))
    by_cases pos : A.Nonempty
    · obtain ⟨i,hi⟩ := pos
      obtain ⟨v,hv,good⟩ := none i.val i.property
      exact le_trans (Nat.le_of_not_gt two) (card_pos.mpr ⟨v,mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨hv,good⟩⟩⟩)
    simp [not_nonempty_iff_eq_empty.mp pos]
  obtain ⟨g,gi,gm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let r (i : U) := if a : i ∈ R then g ⟨i,a⟩ else f i
  refine h.cannot_move sr nr free (g := r) ?_ ?_ ?_
  · intro i hi j hj he
    change i ∈ R at hi
    change j ∈ R at hj
    unfold r at he
    rw [dif_pos hi,dif_pos hj] at he
    exact congrArg Subtype.val (gi he)
  · intro i hi
    rw [show r i = _ from dif_pos hi]
    exact (mem_filter.mp (gm ⟨i,hi⟩)).1
  intro i hi j hj e
  rw [show r i = _ from dif_pos hi]
  exact (mem_filter.mp (gm ⟨i,hi⟩)).2 _ hj e

end Optimal

end Unbalanced
end TreeCycle
