import Critical

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

open private TreeCycle.invariant from TreeCycle.Lower

/-- Some vertex on the other side meets both sets in any nontrivial
partition of a color class of a connected graph. -/
private lemma crossing (ht : T.IsTree) (hs : Side T X)
    {A : Finset U} (ha : A ⊆ X) (h₁ : A.Nonempty) (h₂ : (X \ A).Nonempty) :
    ∃ y ∈ Xᶜ, ∃ i ∈ A, ∃ j ∈ X \ A, T.Adj y i ∧ T.Adj y j := by
  by_contra! hn
  let P (i : U) := i ∈ A ∨ ∃ j ∈ A, T.Adj i j
  have onX (i) (hi : i ∈ X) : P i ↔ i ∈ A := by
    refine ⟨?_,Or.inl⟩
    rintro (h|⟨j,hj,e⟩)
    · exact h
    · exact ((hs e).mp hi (ha hj)).elim
  have step (i j) (e : T.Adj i j) (hi : i ∈ X) : P i ↔ P j := by
    rw [onX _ hi]
    have hj := (hs e).mp hi
    refine ⟨fun h => Or.inr ⟨i,h,e.symm⟩,?_⟩
    rintro (h|⟨k,hk,he⟩)
    · exact (hj (ha h)).elim
    · by_contra h
      exact hn j (mem_compl.mpr hj) k hk i (mem_sdiff.mpr ⟨hi,h⟩) he e.symm
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  have eq : P i ↔ P j := TreeCycle.invariant ht.isConnected P (by
    intro a b e
    by_cases h : a ∈ X
    · exact step a b e h
    · exact (step b a e.symm ((hs e.symm).mpr h)).symm) i j
  exact (mem_sdiff.mp hj).2 ((onX j (mem_sdiff.mp hj).1).mp (eq.mp (Or.inl hi)))

/-- Either a single vertex on the large side sees the whole small side,
or one branch has a junction of at most half the total degree excess. -/
theorem branch (ht : T.IsTree) (hs : Side T X) (ha : 2 ≤ X.card) :
    (∃ y ∈ Xᶜ, (∀ i ∈ X, T.Adj y i) ∧
      ∀ j ∈ Xᶜ, j ≠ y → deg T X j = 1) ∨
    ∃ x ∈ X, ∃ y ∈ Xᶜ, T.Adj y x ∧ 2 ≤ deg T X y ∧
      2 * (deg T X y - 1) < X.card ∧
      ∀ j ∈ Xᶜ, j ≠ y → T.Adj j x → deg T X j = 1 := by
  have hn : 2 ≤ Fintype.card U := ha.trans X.card_le_univ
  have e := hs.excess ht hn
  rw [sum_coe_sort Xᶜ (fun j => deg T X j - 1)] at e
  obtain ⟨p,hp,hm⟩ := Xᶜ.exists_max_image (deg T X) (card_pos.mp (hs.other.pos ht hn))
  let A := X \ nb T X p
  let Y := Xᶜ.erase p
  have ep : (∑ j ∈ Y, (deg T X j - 1)) = A.card := by
    rw [← sum_erase_add _ _ hp] at e
    have h := card_sdiff_add_card_eq_card (nb_sub T X p)
    have := hs.nonisolated ht hn hp
    change A.card + deg T X p = X.card at h
    unfold Y
    omega
  have le (j) (hj : j ∈ Y) : deg T X j - 1 ≤ A.card := by
    rw [← ep]
    exact single_le_sum (f := fun j => deg T X j - 1) (fun _ _ => Nat.zero_le _) hj
  by_cases he : A = ∅
  · left
    refine ⟨p,hp,fun i hi => (mem_nb.mp (show i ∈ nb T X p from ?_)).2,?_⟩
    · exact sdiff_eq_empty_iff_subset.mp he hi
    intro j hj hne
    have h := le j (mem_erase.mpr ⟨hne,hj⟩)
    rw [he,card_empty] at h
    have := hs.nonisolated ht hn hj
    omega
  right
  let D := Y.filter fun j => 2 ≤ deg T X j
  have hAX : A ⊆ X := sdiff_subset
  have h₂ : (X \ A).Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (hs.nonisolated ht hn hp)
    exact ⟨i,mem_sdiff.mpr ⟨(mem_nb.mp hi).1,fun h => (mem_sdiff.mp h).2 hi⟩⟩
  obtain ⟨j,hj,u,hu,v,hv,hju,hjv⟩ := crossing ht hs hAX (nonempty_iff_ne_empty.mpr he) h₂
  have inD (i) (hi : i ∈ A) (y) (hy : y ∈ Xᶜ) (hyi : T.Adj y i)
      (hdeg : 2 ≤ deg T X y) : y ∈ D := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,hy⟩,hdeg⟩
    rintro rfl
    exact (mem_sdiff.mp hi).2 (mem_nb.mpr ⟨hAX hi,hyi⟩)
  have hjD := inD u hu j hj hju (one_lt_card.mpr ⟨u,mem_nb.mpr ⟨hAX hu,hju⟩,
    v,mem_nb.mpr ⟨(mem_sdiff.mp hv).1,hjv⟩,fun h => (mem_sdiff.mp hv).2 (h ▸ hu)⟩)
  have less : (∑ y ∈ D, deg T A y) < ∑ y ∈ D, deg T X y := by
    apply sum_lt_sum (fun y _ => deg_mono T y hAX)
    refine ⟨j,hjD,card_lt_card ⟨nb_mono T j hAX,?_⟩⟩
    intro hh
    exact (mem_sdiff.mp hv).2 (mem_nb.mp (hh (mem_nb.mpr ⟨(mem_sdiff.mp hv).1,hjv⟩))).1
  have bound : (∑ y ∈ D, deg T X y) ≤ 2 * A.card := by
    have h : (∑ y ∈ D, deg T X y) ≤ ∑ y ∈ D, 2 * (deg T X y - 1) := by
      exact sum_le_sum fun y hy => by have := (mem_filter.mp hy).2; omega
    rw [← mul_sum] at h
    rw [← ep]
    exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _)))
  rw [cross_flip] at less
  have lt : (∑ i ∈ A, deg T D i) < ∑ _i ∈ A, 2 := by
    rw [sum_const,smul_eq_mul,mul_comm]
    exact less.trans_le bound
  obtain ⟨x,hx,hxd⟩ := exists_lt_of_sum_lt lt
  have hxx := hAX hx
  have hrem : (X \ {x}).Nonempty := by
    apply card_pos.mp
    have h := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hxx)
    rw [card_singleton] at h
    omega
  obtain ⟨y,hy,i,hi,w,hw,hyi,hyw⟩ :=
    crossing ht hs (singleton_subset_iff.mpr hxx) (singleton_nonempty x) hrem
  obtain rfl := mem_singleton.mp hi
  have hd : 2 ≤ deg T X y := one_lt_card.mpr ⟨_,mem_nb.mpr ⟨hxx,hyi⟩,w,
    mem_nb.mpr ⟨(mem_sdiff.mp hw).1,hyw⟩,fun h => (mem_sdiff.mp hw).2 (mem_singleton.mpr h.symm)⟩
  have hyD := inD _ hx y hy hyi hd
  refine ⟨_,hxx,y,hy,hyi,hd,?_,?_⟩
  · have h := le y (mem_filter.mp hyD).1
    have h' := hm y hy
    have eq := card_sdiff_add_card_eq_card (nb_sub T X p)
    change A.card + deg T X p = X.card at eq
    omega
  intro k hk hky had
  have pos := hs.nonisolated ht hn hk
  by_contra hne
  exact (not_le.mpr hxd) (one_lt_card.mpr ⟨k,
    mem_nb.mpr ⟨inD _ hx k hk had (by omega),had.symm⟩,
    y,mem_nb.mpr ⟨hyD,hyi.symm⟩,hky⟩)

end Unbalanced
end TreeCycle
