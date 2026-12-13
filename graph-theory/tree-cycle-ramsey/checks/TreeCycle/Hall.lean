import TreeCycle.Tree
import TreeCycle.Outside
import Mathlib.Combinatorics.Hall.Finite

/-! A degree-weighted sufficient condition for Hall's inequalities. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}

lemma assign {Y : Type} [Fintype Y] [DecidableEq V]
    (t : Y → Finset V) (d : Y → ℕ) (a : ℕ)
    (hp : ∀ y, 1 ≤ d y)
    (hs : (∑ y, (d y - 1)) + 1 = a)
    (hl : ∀ y, d y = 1 → Fintype.card Y ≤ (t y).card)
    (hm : ∀ y, 2 ≤ d y → a ≤ ((t y).card + 1) * (d y - 1)) :
    ∃ g : Y → V, Function.Injective g ∧ ∀ y, g y ∈ t y := by
  apply (all_card_le_biUnion_card_iff_existsInjective' t).mp
  intro S
  by_cases he : S = ∅
  · simp [he]
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image d (nonempty_iff_ne_empty.mpr he)
  apply le_trans _ (card_le_card (subset_biUnion_of_mem t hy))
  by_cases h1 : d y = 1
  · exact S.card_le_univ.trans (hl y h1)
  have hy' := hp y
  have hb := hm y (by omega)
  have hu : S.card * (d y - 1) ≤ ∑ z, (d z - 1) := by
    calc
      _ = ∑ _z ∈ S, (d y - 1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ z ∈ S, (d z - 1) := sum_le_sum fun z hz => Nat.sub_le_sub_right (hmin z hz) _
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hh : S.card * (d y - 1) < ((t y).card + 1) * (d y - 1) := by omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hh)

variable {U : Type} {T : SimpleGraph U} [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] {X : Finset U} {A : Finset V} {C : List V}

omit [Fintype U] [Fintype V] [DecidableEq V] in
private lemma place (he : A.card = X.card) (hx : 1 ≤ X.card) :
    ∃ f : U → V, (∀ x ∈ X, f x ∈ A) ∧ Set.InjOn f X := by
  let e : ↥X ≃ ↥A := Fintype.equivOfCardEq (by simpa using he.symm)
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < A.card by omega)
  let f (x : U) := if h : x ∈ X then (e ⟨x,h⟩).val else z
  refine ⟨f, ?_, ?_⟩
  · intro x h
    simp [f,h]
  · intro x hx y hy h
    change x ∈ X at hx
    change y ∈ X at hy
    have hh : e ⟨x,hx⟩ = e ⟨y,hy⟩ := by
      apply Subtype.ext
      simpa [f,hx,hy] using h
    exact congrArg Subtype.val (e.injective hh)

private lemma combine (hs : Side T X) {f : U → V}
    (hf : ∀ x ∈ X, f x ∈ A) (hi : Set.InjOn f X)
    {g : ↥(Xᶜ) → V} (hg : Function.Injective g)
    (hm : ∀ y, g y ∈ Aᶜ)
    (had : ∀ y : ↥(Xᶜ), ∀ x ∈ nb T X y.val, Gᶜ.Adj (g y) (f x)) :
    T.IsContained Gᶜ := by
  let F (x : U) := if h : x ∈ X then f x else g ⟨x,mem_compl.mpr h⟩
  have left (x) (h : x ∈ X) : F x = f x := dif_pos h
  have right (x) (h : x ∉ X) : F x = g ⟨x,mem_compl.mpr h⟩ := dif_neg h
  have outside (x) (h : x ∉ X) : F x ∉ A := by
    rw [right _ h]
    exact mem_compl.mp (hm _)
  have inj : Function.Injective F := by
    intro x y he
    by_cases hx : x ∈ X
    · rw [left _ hx] at he
      by_cases hy : y ∈ X
      · rw [left _ hy] at he
        exact hi hx hy he
      · exact (outside y hy (he ▸ hf x hx)).elim
    · by_cases hy : y ∈ X
      · rw [left _ hy] at he
        exact (outside x hx (he.symm ▸ hf y hy)).elim
      · rw [right _ hx,right _ hy] at he
        exact congrArg Subtype.val (hg he)
  have edge (x y) (h : T.Adj x y) (hx : x ∈ X) : Gᶜ.Adj (F x) (F y) := by
    have hy := (hs h).mp hx
    rw [left _ hx,right _ hy]
    exact (had ⟨y,mem_compl.mpr hy⟩ x (mem_nb.mpr ⟨hx,h.symm⟩)).symm
  refine ⟨⟨⟨F,?_⟩,inj⟩⟩
  intro x y h
  by_cases hx : x ∈ X
  · exact edge _ _ h hx
  · exact (edge _ _ h.symm ((hs h.symm).mpr hx)).symm

/-- A longest cycle leaving a whole smaller class outside it forces the
tree in the complement. This is the embedding step of the proof. -/
theorem Longest.embed (h : Longest G C) (hb : Dense G)
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card U)
    (hs : Side T X) (hx : X.card ≤ Xᶜ.card)
    (hnv : 2 * Fintype.card U ≤ Fintype.card V + 1)
    (hc : Fintype.card U + 1 ≤ C.length) (hz : C.toFinsetᶜ.card ≤ C.length)
    (ha : X.card ≤ C.toFinsetᶜ.card) : T.IsContained Gᶜ := by
  have hsize := card_compl_add_card X
  obtain ⟨A,hA,he,hd⟩ := h.choose_outside (a := X.card) (b := Xᶜ.card)
    (by omega) (by omega) ha
  obtain ⟨f,hf,hi⟩ := place he (hs.pos ht hn)
  let d (y : ↥(Xᶜ)) := deg T X y.val
  let D (y : ↥(Xᶜ)) := (nb T X y.val).image f
  let t (y : ↥(Xᶜ)) := Aᶜ.filter fun v => ∀ w ∈ D y, Gᶜ.Adj v w
  have hD (y) : D y ⊆ A := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact hf _ (mem_nb.mp hx).1
  have hcard (y) : (D y).card = d y := by
    apply card_image_iff.mpr
    exact hi.mono (show (↑(nb T X y.val) : Set U) ⊆ X from fun _ h => (mem_nb.mp h).1)
  have hl (y) (hy : d y = 1) : Fintype.card ↥(Xᶜ) ≤ (t y).card := by
    obtain ⟨w,hw⟩ := card_eq_one.mp ((hcard y).trans hy)
    have hwA := hD y (show w ∈ D y by simp [hw])
    rw [Fintype.card_coe]
    apply le_trans (hd w hwA)
    apply card_le_card
    intro v hv
    obtain ⟨hv,had⟩ := mem_nb.mp hv
    exact mem_filter.mpr ⟨hv,by simpa [hw] using had.symm⟩
  have hm (y) (hy : 2 ≤ d y) : X.card ≤ ((t y).card + 1) * (d y - 1) := by
    have sub : D y ⊆ C.toFinsetᶜ := (hD y).trans hA
    have hb' := h.common hb ha (by omega) hz sub (by rw [hcard]; exact hy)
    rw [hcard] at hb'
    have hs' : clearSet G C.toFinset (D y) ⊆ t y := by
      intro v hv
      obtain ⟨hv,hclear⟩ := mem_clear.mp hv
      refine mem_filter.mpr ⟨mem_compl.mpr fun e => mem_compl.mp (hA e) hv, ?_⟩
      intro w hw
      rw [compl_adj]
      exact ⟨fun e => mem_compl.mp (sub hw) (e ▸ hv),hclear w hw⟩
    exact hb'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_card hs') 1))
  obtain ⟨g,hg,hg'⟩ := assign t d X.card
    (fun y => hs.nonisolated ht hn y.property) (hs.excess ht hn) hl hm
  refine combine hs hf hi hg (fun y => (mem_filter.mp (hg' y)).1) ?_
  intro y x hxy
  exact (mem_filter.mp (hg' y)).2 _ (mem_image_of_mem f hxy)

end TreeCycle
