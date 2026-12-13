import Unbalanced.Spoke

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {f : U → V} {D A B : Finset U} {v : V}

/-- The small part expands strictly when all its degrees are ≥ 2. -/
lemma expands (ht : T.IsTree) (hs : Side T X) (d : ∀ i ∈ X, 2 ≤ deg T Xᶜ i)
    (a : A ⊆ X) (b : B ⊆ Xᶜ) (p : A.Nonempty) (closed : ∀ i ∈ A, ∀ j, T.Adj i j → j ∈ B) :
    A.card < B.card := by
  have sum : ∑ _i ∈ A, 2 ≤ ∑ i ∈ A, deg T B i := by
    apply sum_le_sum
    intro i hi
    refine (d _ (a hi)).trans (card_le_card ?_)
    intro j hj
    exact mem_nb.mpr ⟨closed _ hi _ (mem_nb.mp hj).2,(mem_nb.mp hj).2⟩
  have := links ht hs a b p
  rw [sum_const,smul_eq_mul] at sum
  omega

/-- In a star interior, if the small part has no leaf, a copy must
place exactly one member of X inside, at the prescribed center. -/
theorem only_center (ht : T.IsTree) (hs : Side T X) (d : ∀ i ∈ X, 2 ≤ deg T Xᶜ i)
    (ha : X.card = Sᶜ.card + 1)
    (star : ∀ a ∈ S, ∀ b ∈ S, Gᶜ.Adj a b → a = v ∨ b = v)
    (fi : Function.Injective f) (fe : ∀ i j, T.Adj i j → Gᶜ.Adj (f i) (f j)) :
    ∃ x ∈ X, f x = v ∧ f x ∈ S ∧ ∀ i ∈ X.erase x, f i ∉ S := by
  let D := univ.filter fun i => f i ∉ S
  let M := X \ D
  let Q := D \ X
  have hd (i) : i ∈ D ↔ f i ∉ S := by simp [D]
  have ins (i) (h : i ∉ D) : f i ∈ S := not_not.mp (mt (hd _).mpr h)
  have n : D.card ≤ Sᶜ.card := card_le_card_of_injOn f
    (fun _ h => mem_compl.mpr ((hd _).mp h)) fi.injOn
  have small : Q.card < M.card := by
    have e := card_sdiff_add_card D X
    rw [union_comm,← card_sdiff_add_card] at e
    unfold M Q
    omega
  have mx : M ⊆ X := sdiff_subset
  have qy : Q ⊆ Xᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have p := card_pos.mp (show 0 < M.card by omega)
  let B := Xᶜ.filter fun j => f j = v
  have b : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact fi ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have ex : ∃ x ∈ M, f x = v := by
    by_contra! no
    have sub : Q ∪ B ⊆ Xᶜ := union_subset qy (filter_subset _ _)
    have bigger : M.card < (Q ∪ B).card := by
      apply expands ht hs d mx sub p
      intro i hi j e
      have jx := (hs e).mp (mx hi)
      by_cases h : j ∈ D
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,jx⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr jx,
        (star _ (ins i (mem_sdiff.mp hi).2) _ (ins j h) (fe _ _ e)).resolve_left (no _ hi)⟩)
    have := card_union_le Q B
    omega
  obtain ⟨x,hx,eq⟩ := ex
  refine ⟨x,mx hx,eq,ins _ (mem_sdiff.mp hx).2,?_⟩
  intro r hr hsr
  have rm : r ∈ M := mem_sdiff.mpr ⟨(mem_erase.mp hr).2,fun e => (hd r).mp e hsr⟩
  have big : (M.erase x).card < Q.card := by
    apply expands ht hs d ((erase_subset x M).trans mx) qy
      ⟨r,mem_erase.mpr ⟨(mem_erase.mp hr).1,rm⟩⟩
    intro i hi j e
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have jx := (hs e).mp (mx hi)
    apply mem_sdiff.mpr
    refine ⟨?_,jx⟩
    by_contra jd
    rcases star _ (ins i (mem_sdiff.mp hi).2) _ (ins j jd) (fe _ _ e) with h|h
    · exact ne (fi (h.trans eq.symm))
    exact jx ((fi (h.trans eq.symm)).symm ▸ mx hx)
  rw [card_erase_of_mem hx] at big
  omega

end Unbalanced
end TreeCycle
