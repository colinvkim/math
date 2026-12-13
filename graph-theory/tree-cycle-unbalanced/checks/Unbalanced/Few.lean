import Unbalanced.Anchor

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

open private TreeCycle.successor_red from Critical.Stem

variable {b : ℕ}

omit [Fintype V] in
lemma on_cycle_add (G : SimpleGraph V) {u : V} (hu : u ∈ S) :
    deg G S u + deg Gᶜ S u + 1 = S.card := by
  rw [deg_compl, card_erase_add_one hu]

lemma cross_add (G : SimpleGraph V) {u : V} (hu : u ∈ S) :
    deg G Sᶜ u + deg Gᶜ Sᶜ u = Sᶜ.card := by
  rw [deg_compl, erase_eq_of_notMem (notMem_compl.mpr hu)]

/-- An obstruction to the branch placement. -/
def Blocked (G : SimpleGraph V) (C : List V) (b : ℕ) : Prop :=
  ∀ v ∈ C.toFinset, b ≤ deg Gᶜ C.toFinset v →
    ∀ w ∈ C.toFinset, Gᶜ.Adj w v → (spare G C v w C.toFinsetᶜ).Nonempty →
      C.toFinsetᶜ.card < 2 * deg G C.toFinsetᶜ w

private lemma three (h : Longest G C) (hc : 2*b+1 ≤ C.length)
    (st : Blocked G C b) {u : V} (hu : u ∈ C.toFinsetᶜ)
    {I : Finset V} (hI : I ⊆ nb G C.toFinset u)
    (sp : ∀ p ∈ I, ∀ q ∈ I,
      (spare G C (C.formPerm p) (C.formPerm q) C.toFinsetᶜ).Nonempty) :
    I.card ≤ 2 := by
  by_contra! many
  have hp (i) (hi : i ∈ I) := mem_nb.mp (hI hi)
  have pos (i) (hi : i ∈ I) : i ∈ C := List.mem_toFinset.mp (hp i hi).1
  have step (i) (hi : i ∈ I) : C.formPerm i ∈ C.toFinset :=
    List.mem_toFinset.mpr (step_mem (pos i hi))
  have ho : u ∉ C := by simpa using hu
  have high : ∃ p ∈ I, b ≤ deg Gᶜ C.toFinset (C.formPerm p) := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < I.card by omega)
    have a := h.successor_sum ho (pos i hi) (pos j hj) ne (hp i hi).2 (hp j hj).2
    have d := on_cycle_add G (step i hi)
    have e := on_cycle_add G (step j hj)
    rw [h.toCircuit.card] at d e
    by_contra! ng
    have := ng i hi
    have := ng j hj
    omega
  obtain ⟨p,hp',hv⟩ := high
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (I.erase p).card by
    rw [card_erase_of_mem hp']; omega)
  have big (q) (hq : q ∈ I.erase p) :
      C.toFinsetᶜ.card < 2 * deg G C.toFinsetᶜ (C.formPerm q) := by
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    exact st _ (step p hp') hv _ (step q hq)
      (TreeCycle.successor_red h hu (hI hq) (hI hp') ne).1 (sp p hp' q hq)
  have high₁ := big i hi
  have high₂ := big j hj
  have hi' := (mem_erase.mp hi).2
  have hj' := (mem_erase.mp hj).2
  have dis : deg G C.toFinsetᶜ (C.formPerm i) +
      deg G C.toFinsetᶜ (C.formPerm j) ≤ C.toFinsetᶜ.card := by
    apply disjoint_deg
    intro x hx hi hj
    exact ne (h.unique_pair ho (by simpa using hx : x ∉ C) (pos i hi') (pos j hj')
      (hp i hi').2 (hp j hj').2 hi.symm hj.symm)
  omega

private lemma free (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+4 ≤ C.length) :
    (clearSet G C.toFinset C.toFinsetᶜ).Nonempty := by
  apply card_pos.mp
  by_contra! hf
  by_cases hh : 2 ≤ C.toFinsetᶜ.card
  · have he := h.boundary_common hb (le_refl _) (by omega) (by omega) (Subset.rfl) hh
    rw [Nat.eq_zero_of_le_zero hf, zero_add, one_mul] at he
    omega
  have he := h.covered (D := C.toFinsetᶜ) (fun z hz => by simpa using hz)
  have hsq := Nat.mul_le_mul (show C.toFinsetᶜ.card ≤ 1 by omega) (show C.toFinsetᶜ.card ≤ 1 by omega)
  omega

/-- Three contacts per exterior vertex leave enough free positions
to repeat the successor argument without fixing a spare in advance. -/
theorem few (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+4 ≤ C.length) (hc' : 2*b+1 ≤ C.length)
    (st : Blocked G C b) :
    (∀ u ∈ C.toFinsetᶜ, deg G C.toFinset u ≤ 2) ∧
    ∀ v w, (spare G C v w C.toFinsetᶜ).Nonempty := by
  obtain ⟨r,hr⟩ := free h hb hc
  have cap (u) (hu : u ∈ C.toFinsetᶜ) : deg G C.toFinset u ≤ 3 := by
    let I := nb G C.toFinset u
    let s := C.formPerm.symm r
    have small : (I.erase s).card ≤ 2 := by
      apply three h hc' st hu (erase_subset _ _)
      intro p hp q hq
      refine ⟨r,mem_spare.mpr ⟨?_,?_,mem_clear.mp hr⟩⟩
      · exact fun e => (mem_erase.mp hq).1 (C.formPerm.eq_symm_apply.mpr e.symm)
      · exact fun e => (mem_erase.mp hp).1 (C.formPerm.eq_symm_apply.mpr e.symm)
    change I.card ≤ 3
    by_cases hs : s ∈ I
    · have := card_erase_add_one hs; omega
    · rw [erase_eq_of_notMem hs] at small; omega
  have spare₀ (v w) : (spare G C v w C.toFinsetᶜ).Nonempty := by
    have h₁ := sum_le_card_nsmul _ _ _ cap
    rw [cross_flip, smul_eq_mul] at h₁
    have h₂ : ∑ _v ∈ C.toFinset, 1 ≤
        ∑ v ∈ C.toFinset, (deg G C.toFinsetᶜ v + miss G C.toFinsetᶜ v) := by
      apply sum_le_sum
      intro v _
      unfold miss
      split <;> omega
    rw [sum_const, smul_eq_mul, mul_one, h.toCircuit.card, sum_add_distrib, miss_sum] at h₂
    have := two_erased (clearSet G C.toFinset C.toFinsetᶜ) v w
    apply card_pos.mp
    unfold spare
    omega
  exact ⟨fun _ hu => three h hc' st hu (Subset.rfl) (fun _ _ _ _ => spare₀ _ _),spare₀⟩

theorem branch_bound (h : Longest G C) (hb : Quarter G) (ht : T.IsTree)
    (hs : Side T X) (ha : X.card = C.toFinsetᶜ.card + 1)
    (hab : X.card < Xᶜ.card) (hc : 2*Xᶜ.card+C.toFinsetᶜ.card ≤ C.length)
    (hf : ¬ T.IsContained Gᶜ)
    {x y : U} (hx : x ∈ X) (hy : y ∈ Xᶜ) (he : T.Adj y x) (hd : 2 ≤ deg T X y)
    (half : 2 * (deg T X y - 1) < X.card)
    (hbr : ∀ j ∈ Xᶜ, j ≠ y → T.Adj j x → deg T X j = 1) :
    ∀ v ∈ C.toFinset, deg Gᶜ C.toFinset v < Xᶜ.card := by
  have st : Blocked G C Xᶜ.card := by
    intro v hv hvd w hw he' sp
    by_contra! low
    have := cross_add G hw
    exact hf (anchor h hb ht hs ha hab hc hx hy he hd hbr hv hw he' hvd (by omega) (Or.inl sp))
  obtain ⟨cap,sp⟩ := few h hb (by omega) (by omega) st
  intro v hv
  by_contra! hvd
  let B := nb Gᶜ C.toFinset v
  have c₁ := sum_le_card_nsmul _ _ _ cap
  rw [cross_flip,smul_eq_mul] at c₁
  have c₂ : B.card * (C.toFinsetᶜ.card + 1) ≤
      2 * ∑ u ∈ C.toFinset, deg G C.toFinsetᶜ u := by
    rw [mul_sum]
    have sub := sum_le_sum_of_subset (f := fun u => 2 * deg G C.toFinsetᶜ u) (nb_sub Gᶜ C.toFinset v)
    refine le_trans ?_ sub
    rw [← smul_eq_mul]
    apply card_nsmul_le_sum
    intro w hw
    exact st v hv hvd w (mem_nb.mp hw).1 (mem_nb.mp hw).2.symm (sp v w)
  have d := Nat.mul_le_mul_right (C.toFinsetᶜ.card + 1) (show 4 ≤ B.card from
    le_trans (by omega : 4 ≤ Xᶜ.card) hvd)
  omega

end Unbalanced
end TreeCycle
