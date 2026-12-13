import Unbalanced.OnlyCenter

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {A : Finset U} {B : Finset V} {z : ℕ}

omit [Fintype U] [Fintype V] in
lemma hall_map (t : U → Finset V) (v : V)
    (hall : ∀ L ⊆ A, L.card ≤ (L.biUnion t).card) :
    ∃ g : U → V, Set.InjOn g A ∧ ∀ i ∈ A, g i ∈ t i := by
  let p (x : ↥A) := t x.val
  have check (K : Finset ↥A) : K.card ≤ (K.biUnion p).card := by
    have sub : K.image Subtype.val ⊆ A := by
      intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact x.property
    have n := hall _ sub
    rw [card_image_of_injective _ Subtype.val_injective] at n
    refine n.trans (card_le_card ?_)
    intro w hw
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨x,hx,e⟩
  obtain ⟨f,fi,fo⟩ := (all_card_le_biUnion_card_iff_existsInjective' p).mp check
  let g (i : U) := if h : i ∈ A then f ⟨i,h⟩ else v
  have eq (i) (hi : i ∈ A) : g i = f ⟨i,hi⟩ := dif_pos hi
  refine ⟨g,?_,fun i hi => by rw [eq i hi]; exact fo ⟨i,hi⟩⟩
  intro i hi j hj e
  rw [eq i hi,eq j hj] at e
  exact congrArg Subtype.val (fi e)

omit [Fintype U] [Fintype V] in
/-- Demands of any two jobs total at most z, and capacities of any
two slots total at least z. Only singleton and full Hall tests remain. -/
theorem assign_slots (r : U → ℕ) (t : V → ℕ) (v : V)
    (size : A.card ≤ B.card)
    (jobs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i + r j ≤ z)
    (slots : ∀ u ∈ B, ∀ w ∈ B, u ≠ w → z ≤ t u + t w)
    (first : ∀ i ∈ A, ∃ u ∈ B, r i ≤ t u)
    (last : A.card = B.card → ∀ u ∈ B, ∃ i ∈ A, r i ≤ t u) :
    ∃ g : U → V, Set.InjOn g A ∧ (∀ i ∈ A, g i ∈ B) ∧ ∀ i ∈ A, r i ≤ t (g i) := by
  let p (i) := B.filter fun u => r i ≤ t u
  have hall (L) (s : L ⊆ A) : L.card ≤ (L.biUnion p).card := by
    by_cases all : B.card ≤ L.card
    · have e := eq_of_subset_of_card_le s (size.trans all)
      subst L
      refine size.trans (card_le_card ?_)
      intro u hu
      obtain ⟨i,hi,le⟩ := last (le_antisymm size all) u hu
      exact mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨hu,le⟩⟩
    by_cases big : 1 < L.card
    · obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp big
      have b (u) (hu : u ∈ B \ L.biUnion p) (x) (hx : x ∈ L) : t u < r x := by
        exact lt_of_not_ge fun h => (mem_sdiff.mp hu).2
          (mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩⟩)
      have n : (B \ L.biUnion p).card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu w hw
        by_contra neq
        have := jobs i (s hi) j (s hj) ne
        have := slots u (mem_sdiff.mp hu).1 w (mem_sdiff.mp hw).1 neq
        have := b u hu i hi
        have := b w hw j hj
        omega
      have le : B.card ≤ (B \ L.biUnion p).card + (L.biUnion p).card :=
        card_le_card_sdiff_add_card
      omega
    by_cases n : L.Nonempty
    · obtain ⟨i,hi⟩ := n
      obtain ⟨u,hu,e⟩ := first i (s hi)
      exact le_trans (Nat.le_of_not_gt big) (card_pos.mpr
        ⟨u,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hu,e⟩⟩⟩)
    simp [not_nonempty_iff_eq_empty.mp n]
  obtain ⟨g,gi,go⟩ := hall_map p v hall
  exact ⟨g,gi,fun _ h => (mem_filter.mp (go _ h)).1,fun _ h => (mem_filter.mp (go _ h)).2⟩

/-- Two vertices in the larger class have disjoint sets of further
neighbors when reached from the same x. -/
lemma branch_costs (ht : T.IsTree) (hs : Side T X) {i j : U}
    (hi : i ∈ Xᶜ) (hj : j ∈ Xᶜ) (ne : i ≠ j) (pos : X.Nonempty) :
    deg T X i + deg T X j ≤ X.card+1 := by
  have sub : ({i,j} : Finset U) ⊆ Xᶜ := insert_subset hi (singleton_subset_iff.mpr hj)
  have h := links ht hs Subset.rfl sub pos
  rw [cross_flip,sum_insert (by simp [ne]),sum_singleton,card_pair ne] at h
  omega

lemma separate_jobs (ht : T.IsTree) (hs : Side T X) {x i j l : U}
    (hx : x ∈ X) (hi : i ∈ X.erase x) (hj : j ∈ nb T Xᶜ x) (hl : l ∈ nb T Xᶜ x)
    (a : T.Adj j i) (b : T.Adj l i) : j = l := by
  by_contra ne
  have sub : ({x,i} : Finset U) ⊆ X :=
    insert_subset hx (singleton_subset_iff.mpr (mem_erase.mp hi).2)
  have s : ({j,l} : Finset U) ⊆ Xᶜ :=
    insert_subset (mem_nb.mp hj).1 (singleton_subset_iff.mpr (mem_nb.mp hl).1)
  have eq (v) (e : T.Adj j v) (e' : T.Adj l v) : deg T {j,l} v = 2 := by
    have q : nb T {j,l} v = {j,l} := by
      refine Subset.antisymm (nb_sub _ _ _) ?_
      intro w hw
      refine mem_nb.mpr ⟨hw,?_⟩
      rcases mem_insert.mp hw with rfl|h
      · exact e.symm
      obtain rfl := mem_singleton.mp h
      exact e'.symm
    rw [deg,q,card_pair ne]
  have bound := links ht hs sub s (insert_nonempty _ _)
  have diff := (mem_erase.mp hi).1.symm
  rw [sum_insert (by simp [diff]),sum_singleton,eq _ (mem_nb.mp hj).2.symm
    (mem_nb.mp hl).2.symm,eq _ a b,card_pair ne,card_pair diff] at bound
  omega

end Unbalanced
end TreeCycle
