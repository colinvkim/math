import Unbalanced.Branch

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

open private TreeCycle.place TreeCycle.combine from TreeCycle.Hall

omit [Fintype U] [Fintype V] in
/-- Map a distinguished subset of X to a prescribed set of permitted
positions, extending the assignment to all of X. -/
lemma place_with {L : Finset U} {A W : Finset V} (hl : L ⊆ X) (hw : W ⊆ A)
    (he : X.card = A.card) (hle : L.card ≤ W.card) (hv : V) :
    ∃ f : U → V, (∀ i ∈ X, f i ∈ A) ∧ Set.InjOn f X ∧ ∀ i ∈ L, f i ∈ W := by
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hle
  have ba := hB.trans hw
  have ex : (X \ L).card = (A \ B).card := by
    have := card_sdiff_add_card_eq_card hl
    have := card_sdiff_add_card_eq_card ba
    omega
  let p : ↥L ≃ ↥B := Fintype.equivOfCardEq (by simpa using hb.symm)
  let q : ↥(X \ L) ≃ ↥(A \ B) := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using ex)
  let f (i : U) := if h : i ∈ L then (p ⟨i,h⟩).val else
    if k : i ∈ X \ L then (q ⟨i,k⟩).val else hv
  have l (i) (h : i ∈ L) : f i ∈ B := by
    unfold f
    rw [dif_pos h]
    exact (p ⟨i,h⟩).property
  have r (i) (h : i ∈ X \ L) : f i ∈ A \ B := by
    unfold f
    rw [dif_neg (mem_sdiff.mp h).2,dif_pos h]
    exact (q ⟨i,h⟩).property
  refine ⟨f,?_,?_,fun i hi => hB (l i hi)⟩
  · intro i hi
    by_cases h : i ∈ L
    · exact ba (l i h)
    exact (mem_sdiff.mp (r i (mem_sdiff.mpr ⟨hi,h⟩))).1
  intro i hi j hj eq
  by_cases a : i ∈ L
  · by_cases b : j ∈ L
    · have h : p ⟨i,a⟩ = p ⟨j,b⟩ := by
        apply Subtype.ext
        simpa only [f,dif_pos a,dif_pos b] using eq
      exact congrArg Subtype.val (p.injective h)
    exact ((mem_sdiff.mp (r j (mem_sdiff.mpr ⟨hj,b⟩))).2 (eq ▸ l i a)).elim
  have h₁ : i ∈ X \ L := mem_sdiff.mpr ⟨hi,a⟩
  by_cases b : j ∈ L
  · exact ((mem_sdiff.mp (r i h₁)).2 (eq.symm ▸ l j b)).elim
  have h₂ : j ∈ X \ L := mem_sdiff.mpr ⟨hj,b⟩
  have h : q ⟨i,h₁⟩ = q ⟨j,h₂⟩ := by
    apply Subtype.ext
    simpa only [f,dif_neg a,dif_neg b,dif_pos h₁,dif_pos h₂] using eq
  exact congrArg Subtype.val (q.injective h)

def options (R : SimpleGraph V) (F : Finset V) (f : U → V) (D : Finset U) :=
  F.filter fun v => ∀ i ∈ D, R.Adj v (f i)

omit [Fintype V] [DecidableEq V] in
lemma mem_options {R : SimpleGraph V} {F : Finset V} {f : U → V} {D : Finset U} {v : V} :
    v ∈ options R F f D ↔ v ∈ F ∧ ∀ i ∈ D, R.Adj v (f i) := mem_filter

/-- Hall after the smaller side and one vertex on the other side
have been placed. F contains the locations still available. -/
lemma finish (ht : T.IsTree) (hs : Side T X)
    {A F : Finset V} {y : U} {w : V} {f : U → V}
    (hy : y ∈ Xᶜ) (hd : 2 ≤ deg T X y) (hw : w ∉ A)
    (hf : ∀ i ∈ X, f i ∈ A) (hi : Set.InjOn f X)
    (hwf : ∀ i ∈ nb T X y, Gᶜ.Adj w (f i))
    (hF : ∀ v ∈ F, v ≠ w ∧ v ∉ A)
    (leaf : ∀ i ∈ X, Xᶜ.card ≤ deg Gᶜ F (f i) + 1)
    (inner : ∀ j ∈ Xᶜ, j ≠ y → 2 ≤ deg T X j →
      X.card - 1 ≤ ((options Gᶜ F f (nb T X j)).card + 1) * (deg T X j - 1)) :
    T.IsContained Gᶜ := by
  have hn := (hd.trans (deg_le T X y)).trans X.card_le_univ
  let Y := Xᶜ.erase y
  let t (j : ↥Y) := options Gᶜ F f (nb T X j.val)
  let d (j : ↥Y) := deg T X j.val
  have sum : (∑ j : ↥Y, (d j - 1)) + 1 ≤ X.card - 1 := by
    have hh := hs.excess ht hn
    rw [sum_coe_sort Xᶜ (fun j => deg T X j - 1),← sum_erase_add _ _ hy] at hh
    unfold d
    rw [sum_coe_sort Y (fun j => deg T X j - 1)]
    unfold Y
    omega
  have small (j : ↥Y) (hj : d j = 1) : Fintype.card ↥Y ≤ (t j).card := by
    obtain ⟨i,he⟩ := card_eq_one.mp (show (nb T X j.val).card = 1 from hj)
    have hl := leaf i (mem_nb.mp (show i ∈ nb T X j.val by simp [he])).1
    have ne : t j = nb Gᶜ F (f i) := by
      ext v
      unfold t
      rw [he,mem_options,mem_nb]
      simp only [mem_singleton,forall_eq,adj_comm (G := Gᶜ) v (f i)]
    rw [ne,Fintype.card_coe,show Y.card = Xᶜ.card - 1 from card_erase_of_mem hy]
    exact Nat.sub_le_iff_le_add.mpr hl
  obtain ⟨g,hg,hm⟩ := assign_le t d (X.card-1)
    (fun j => hs.nonisolated ht hn (mem_erase.mp j.property).2) sum small
    (fun j => inner j.val (mem_erase.mp j.property).2 (mem_erase.mp j.property).1)
  let r (j : ↥(Xᶜ)) := if h : j.val ∈ Y then g ⟨j.val,h⟩ else w
  have out (j : ↥Y) := hF (g j) (mem_options.mp (hm j)).1
  have hit (j : ↥(Xᶜ)) (hj : j.val ∉ Y) : j.val = y := by
    by_contra hh
    exact hj (mem_erase.mpr ⟨hh,j.property⟩)
  have inj : Function.Injective r := by
    intro i j eq
    unfold r at eq
    split at eq <;> rename_i h₁ <;> split at eq <;> rename_i h₂
    · exact Subtype.ext (congrArg (fun a : ↥Y => a.val) (hg eq))
    · exact ((out ⟨_,h₁⟩).1 eq).elim
    · exact ((out ⟨_,h₂⟩).1 eq.symm).elim
    · exact Subtype.ext ((hit _ h₁).trans (hit _ h₂).symm)
  refine TreeCycle.combine hs hf hi inj ?_ ?_
  · intro j
    apply mem_compl.mpr
    unfold r
    split
    · rename_i h
      exact (out ⟨_,h⟩).2
    · exact hw
  intro j i ha
  unfold r
  split
  · rename_i h
    exact (mem_options.mp (hm ⟨_,h⟩)).2 i ha
  · rename_i h
    exact hwf i (hit j h ▸ ha)

end Unbalanced
end TreeCycle
