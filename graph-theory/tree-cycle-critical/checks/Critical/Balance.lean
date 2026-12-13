import Critical.Cut

/-! A balanced tree without a perfect matching has an edge whose
folded class is strictly smaller. The edge weights have sum one at every
vertex, so nonnegative integer weights would exhibit a perfect matching. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {U : Type} {T : SimpleGraph U} [Fintype U] [DecidableEq U]
variable {X : Finset U} {x y v : U}

private def mark (A : Finset U) (v : U) : ℤ := if v ∈ A then 1 else 0

private lemma sum_mark (A : Finset U) : (∑ v, mark A v) = (A.card : ℤ) := by
  simp [mark]

private def baseClass (X : Finset U) (x : U) := if x ∈ X then X else Xᶜ

private lemma mem_base : v ∈ baseClass X x ↔ (v ∈ X ↔ x ∈ X) := by
  by_cases h : x ∈ X <;> simp [baseClass,h]

private lemma branch_mark (ht : T.IsTree) (X : Finset U) (x v : U) :
    (∑ y ∈ nb T univ x, (mark (folded T X x y) v - mark (baseClass X x) v)) =
      1 - 2*mark (baseClass X x) v + mark {x} v := by
  by_cases he : v = x
  · subst v
    have h (y : U) : mark (folded T X x y) x = 1 := if_pos (folded_left _ _ _ _)
    have hx : mark (baseClass X x) x = 1 := if_pos (mem_base.mpr Iff.rfl)
    simp [h,hx,show mark {x} x = 1 from if_pos (mem_singleton_self _)]
  obtain ⟨y,hy,hu⟩ := unique_branch ht he
  rw [sum_eq_single_of_mem y (mem_nb.mpr ⟨mem_univ _,hy.1⟩)]
  · simp only [mark,mem_folded,mem_base,mem_singleton,he,hy.2]
    by_cases hx : v ∈ X ↔ x ∈ X <;> simp [hx]
  · intro z hz hne
    have h : near T x z v := by
      by_contra hf
      exact hne (hu z ⟨(mem_nb.mp hz).2,hf⟩)
    simp [mark,mem_folded,mem_base,h]

def cutWeight (T : SimpleGraph U) (X : Finset U) (x y : U) : ℤ :=
  ((folded T X x y).card : ℤ) - X.card

lemma weight_sum (ht : T.IsTree) (he : X.card = Xᶜ.card) (x : U) :
    ∑ y ∈ nb T univ x, cutWeight T X x y = 1 := by
  have hb : (baseClass X x).card = X.card := by unfold baseClass; split <;> omega
  have h := sum_congr (s₁ := univ) rfl (fun v _ => branch_mark ht X x v)
  rw [sum_comm] at h
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_mark,sum_const,card_univ,
    card_singleton,nsmul_eq_mul,mul_one,Int.ofNat_one,hb] at h
  have hc := card_compl_add_card X
  unfold cutWeight
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  omega

lemma smaller_fold (ht : T.IsTree) (hs : Side T X) (he : X.card = Xᶜ.card)
    (hm : ¬ ∃ M : T.Subgraph, M.IsPerfectMatching) :
    ∃ x y, T.Adj x y ∧ (folded T X x y).card < X.card := by
  by_contra! h
  have nn (x y) (ha : T.Adj x y) : 0 ≤ cutWeight T X x y := by
    unfold cutWeight
    have := h x y ha
    omega
  let M : T.Subgraph :=
    { verts := Set.univ
      Adj := fun x y => T.Adj x y ∧ 0 < cutWeight T X x y
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := by
        intro x y hh
        have hw : cutWeight T X y x = cutWeight T X x y := by
          unfold cutWeight
          rw [folded_swap ht hs hh.1]
        exact ⟨hh.1.symm, hw.symm ▸ hh.2⟩ }
  apply hm
  refine ⟨M,Subgraph.isPerfectMatching_iff.mpr fun x => ?_⟩
  have ht₁ := weight_sum ht he x
  have ex : ∃ y ∈ nb T univ x, 0 < cutWeight T X x y := by
    by_contra! hf
    have hle := sum_nonpos hf
    omega
  obtain ⟨y,hy,hp⟩ := ex
  refine ⟨y,⟨(mem_nb.mp hy).2,hp⟩,?_⟩
  intro z hz
  change T.Adj x z ∧ 0 < cutWeight T X x z at hz
  by_contra hne
  have sub : ({z,y} : Finset U) ⊆ nb T univ x := by
    simp [insert_subset_iff,hz.1, (mem_nb.mp hy).2]
  have hle := sum_le_sum_of_subset_of_nonneg sub
    (f := cutWeight T X x) (fun i hi _ => nn x i (mem_nb.mp hi).2)
  rw [sum_pair hne] at hle
  omega

end TreeCycle
