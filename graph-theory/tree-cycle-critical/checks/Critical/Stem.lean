import Critical.Reserve

/-! A nonclique longest cycle contains a red edge which can be joined
in red to the exterior while preserving a common red neighbor. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V} {C : List V} {u w x : V}
variable [Fintype V] [DecidableEq V]

private lemma many_clear (h : Longest G C)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length) (hz : 1 ≤ C.toFinsetᶜ.card)
    (hle : ∀ x ∈ C.toFinsetᶜ, deg G C.toFinset x ≤ 2) :
    (spare G C u w C.toFinsetᶜ).Nonempty := by
  have hc₁ := sum_le_card_nsmul _ _ _ hle
  rw [cross_flip,smul_eq_mul] at hc₁
  have hc₂ : ∑ _v ∈ C.toFinset, 1 ≤
      ∑ v ∈ C.toFinset, (deg G C.toFinsetᶜ v + miss G C.toFinsetᶜ v) := by
    apply sum_le_sum
    intro v _
    unfold miss
    split <;> omega
  rw [sum_const,smul_eq_mul,mul_one,h.toCircuit.card,sum_add_distrib,miss_sum] at hc₂
  have := two_erased (clearSet G C.toFinset C.toFinsetᶜ) u w
  apply card_pos.mp
  unfold spare
  omega

private lemma successor_red (h : Longest G C) (hx : x ∈ C.toFinsetᶜ)
    (hu : u ∈ nb G C.toFinset x) (hw : w ∈ nb G C.toFinset x) (hne : u ≠ w) :
    Gᶜ.Adj (C.formPerm u) (C.formPerm w) ∧ Gᶜ.Adj (C.formPerm u) x := by
  obtain ⟨hu,ha⟩ := mem_nb.mp hu
  obtain ⟨hw,hb⟩ := mem_nb.mp hw
  have hu' := List.mem_toFinset.mp hu
  have hw' := List.mem_toFinset.mp hw
  have ho : x ∉ C := by simpa using hx
  constructor
  · refine (compl_adj _ _ _).mpr ⟨C.formPerm.injective.ne hne,?_⟩
    intro had
    obtain ⟨p,hp,hr⟩ := h.reconnect hu' hw' hne ha hb
    have hn := hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨ho,h.nd⟩)
    have hl := hp.length_eq
    rw [List.length_cons] at hl
    have ht := h.three
    have := h.maximal _ (hr.circuit hn (by omega) had.symm)
    omega
  · exact ((compl_adj G x (C.formPerm u)).mpr ⟨fun e => ho (e.symm ▸ step_mem hu'),
      h.separated hu' ho ha⟩).symm

/-- The edge wu and the edge ux are red. -/
lemma Longest.stem (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length) (hz : 1 ≤ C.toFinsetᶜ.card)
    (hn : ¬G.IsClique (C.toFinset : Set V)) :
    ∃ u ∈ C.toFinset, ∃ w ∈ C.toFinset, ∃ x ∈ C.toFinsetᶜ,
      Gᶜ.Adj u w ∧ Gᶜ.Adj u x ∧ (spare G C u w C.toFinsetᶜ).Nonempty := by
  have succmem (x u : V) (hu : u ∈ nb G C.toFinset x) : C.formPerm u ∈ C.toFinset :=
    List.mem_toFinset.mpr (step_mem (List.mem_toFinset.mp (mem_nb.mp hu).1))
  by_cases hlow : ∀ x ∈ C.toFinsetᶜ, deg G C.toFinset x ≤ 2
  · by_cases ht : ∃ x ∈ C.toFinsetᶜ, 1 < deg G C.toFinset x
    · obtain ⟨x,hx,ht⟩ := ht
      obtain ⟨u,hu,w,hw,he⟩ := one_lt_card.mp ht
      obtain ⟨ha,hb⟩ := successor_red h hx hu hw he
      exact ⟨_,succmem _ _ hu,_,succmem _ _ hw,x,hx,ha,hb,many_clear h hc hz hlow⟩
    obtain ⟨x,hx⟩ := card_pos.mp hz
    change ¬ (∀ ⦃u⦄, u ∈ C.toFinset → ∀ ⦃w⦄, w ∈ C.toFinset → u ≠ w → G.Adj u w) at hn
    push Not at hn
    obtain ⟨u,hu,w,hw,he,ha⟩ := hn
    have hr := (compl_adj _ _ _).mpr ⟨he,ha⟩
    by_cases hxu : G.Adj x u
    · have hnw : ¬G.Adj x w := by
        intro hxw
        exact ht ⟨x,hx,one_lt_card.mpr ⟨u,mem_nb.mpr ⟨hu,hxu⟩,w,mem_nb.mpr ⟨hw,hxw⟩,he⟩⟩
      have hrw := (compl_adj G x w).mpr ⟨fun e => mem_compl.mp hx (e.symm ▸ hw),hnw⟩
      exact ⟨w,hw,u,hu,x,hx,hr.symm,hrw.symm,many_clear h hc hz hlow⟩
    · have hru := (compl_adj G x u).mpr ⟨fun e => mem_compl.mp hx (e.symm ▸ hu),hxu⟩
      exact ⟨u,hu,w,hw,x,hx,hr,hru.symm,many_clear h hc hz hlow⟩
  push Not at hlow
  obtain ⟨x,hx,hx₁⟩ := hlow
  have pos : (clearSet G C.toFinset C.toFinsetᶜ).Nonempty := by
    apply card_pos.mp
    by_contra! hf
    by_cases hz₂ : C.toFinsetᶜ.card = 1
    · have := h.covered (D := C.toFinsetᶜ) (fun z hz => by simpa using hz)
      rw [hz₂] at this
      omega
    have hz₂ : 2 ≤ C.toFinsetᶜ.card := by omega
    have := h.boundary_common hb (le_refl C.toFinsetᶜ.card) (by omega) (by omega)
      (Subset.rfl) hz₂
    rw [Nat.eq_zero_of_le_zero hf,zero_add,one_mul] at this
    omega
  obtain ⟨v,hv⟩ := pos
  let S := nb G C.toFinset x
  have hs : 1 < (S.erase (C.formPerm.symm v)).card := by
    change 2 < S.card at hx₁
    by_cases he : C.formPerm.symm v ∈ S
    · rw [card_erase_of_mem he]; omega
    · rw [erase_eq_of_notMem he]; omega
  obtain ⟨u,hu,w,hw,he⟩ := one_lt_card.mp hs
  obtain ⟨hue,hu⟩ := mem_erase.mp hu
  obtain ⟨hwe,hw⟩ := mem_erase.mp hw
  obtain ⟨ha,hb⟩ := successor_red h hx hu hw he
  refine ⟨_,succmem _ _ hu,_,succmem _ _ hw,x,hx,ha,hb,v,mem_spare.mpr ⟨?_,?_,mem_clear.mp hv⟩⟩
  · exact fun e => hwe (C.formPerm.eq_symm_apply.mpr e.symm)
  · exact fun e => hue (C.formPerm.eq_symm_apply.mpr e.symm)

end TreeCycle
