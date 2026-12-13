import Critical.Balance

/-! A balanced tree has a leaf in each class. If a red edge on the
cycle has an endpoint red to all of the exterior, we can start there,
regardless of the degree of the neighbor of the leaf. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.successor_red from Critical.Stem

noncomputable section
namespace TreeCycle

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {C : List V} {u w x : V}

private lemma class_leaf (ht : T.IsTree) (hn : 4 ≤ Fintype.card U)
    (hs : Side T X) (he : X.card = Xᶜ.card) :
    ∃ l ∈ X, ∃ t ∈ Xᶜ, nb T univ l = {t} ∧ 2 ≤ deg T X t := by
  have hd := hs.other.total ht
  rw [compl_compl] at hd
  have hc := card_compl_add_card X
  have hlt : ∑ x ∈ X, deg T Xᶜ x < ∑ _x ∈ X, 2 := by
    rw [sum_const,smul_eq_mul]
    omega
  obtain ⟨l,hl,hd₁⟩ := exists_lt_of_sum_lt hlt
  have hp := deg_partition T X l
  rw [hs.no_internal hl] at hp
  haveI : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t,htl⟩ := ht.isConnected.preconnected.exists_adj_of_nontrivial l
  have heq : nb T univ l = {t} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_nb.mpr ⟨mem_univ _,htl⟩))
    rw [card_singleton]
    change deg T univ l ≤ 1
    omega
  obtain ⟨r,hr,hrl⟩ := other_of_leaf ht hn htl heq
  have hty := (hs htl).mp hl
  refine ⟨l,hl,t,mem_compl.mpr hty,heq,?_⟩
  exact one_lt_card.mpr ⟨r,mem_nb.mpr ⟨(hs hr.symm).mpr hty,hr⟩,l,
    mem_nb.mpr ⟨hl,htl.symm⟩,hrl⟩

lemma Longest.plain_leaf (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (ht : T.IsTree) (hn : 4 ≤ Fintype.card U) (hs : Side T X)
    (he : X.card = Xᶜ.card) (hz : X.card = C.toFinsetᶜ.card+1)
    (hu : u ∈ clearSet G C.toFinset C.toFinsetᶜ) (hw : w ∈ C.toFinset)
    (huw : Gᶜ.Adj u w) (hp : (spare G C u w C.toFinsetᶜ).Nonempty) :
    T.IsContained Gᶜ := by
  obtain ⟨l,hl,t,hty,hnb,hd⟩ := class_leaf ht hn hs he
  have hsize := card_compl_add_card X
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (X.erase l).card by rw [card_erase_of_mem hl]; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.toFinsetᶜ.card by omega)
  obtain ⟨hu,ha⟩ := mem_clear.mp hu
  have hall (i) (hi : i ∈ C.toFinsetᶜ) : Gᶜ.Adj u i :=
    (compl_adj G u i).mpr ⟨fun e => mem_compl.mp hi (e ▸ hu),ha _ hi⟩
  exact h.peel hb hc ht hn hs he hz hl hty hr hnb hd (Or.inr hall)
    hu hw hx huw (hall x hx) hp

/-- At most z-1 successors of attachments of a given x can have
a blue neighbor outside the cycle. -/
lemma Longest.clear_successors (h : Longest G C) (hx : x ∈ C.toFinsetᶜ)
    (hd : C.toFinsetᶜ.card < deg G C.toFinset x) :
    ∃ u ∈ nb G C.toFinset x, ∃ v ∈ nb G C.toFinset x, u ≠ v ∧
      C.formPerm u ∈ clearSet G C.toFinset C.toFinsetᶜ ∧
      C.formPerm v ∈ clearSet G C.toFinset C.toFinsetᶜ := by
  let I := nb G C.toFinset x
  let Z := C.toFinsetᶜ
  let Q := clearSet G C.toFinset Z
  let H := I.filter fun u => C.formPerm u ∉ Q
  have ho (y) (hy : y ∈ Z) : y ∉ C := by simpa [Z] using hy
  have ex (u) (hu : u ∈ H) : ∃ y ∈ Z.erase x, G.Adj y (C.formPerm u) := by
    obtain ⟨hu,hq⟩ := mem_filter.mp hu
    obtain ⟨hu,ha⟩ := mem_nb.mp hu
    have hu' := List.mem_toFinset.mp hu
    by_contra! hf
    apply hq
    refine mem_clear.mpr ⟨List.mem_toFinset.mpr (step_mem hu'),?_⟩
    intro y hy had
    by_cases e : y = x
    · subst y
      exact h.separated hu' (ho x hx) ha had.symm
    exact hf y (mem_erase.mpr ⟨e,hy⟩) had.symm
  have hle : H.card ≤ (Z.erase x).card := by
    let f : ↥H → ↥(Z.erase x) := fun u =>
      ⟨(ex u u.property).choose,(ex u u.property).choose_spec.1⟩
    have had (u : ↥H) : G.Adj (f u).val (C.formPerm u.val) := (ex u u.property).choose_spec.2
    have hinj : Function.Injective f := by
      intro u v e
      have hva := had v
      rw [← e] at hva
      obtain ⟨hu,hau⟩ := mem_nb.mp (mem_filter.mp u.property).1
      obtain ⟨hv,hav⟩ := mem_nb.mp (mem_filter.mp v.property).1
      exact Subtype.ext (h.unique_pair (ho _ hx) (ho _ (mem_erase.mp (f u).property).2)
        (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hau hav (had u) hva)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have Hcard := card_filter_add_card_filter_not (s := I) (fun v => C.formPerm v ∈ Q)
  have hq : 1 < (I.filter fun u => C.formPerm u ∈ Q).card := by
    rw [card_erase_of_mem (show x ∈ Z from hx)] at hle
    change Z.card < I.card at hd
    change _ + H.card = I.card at Hcard
    have hpos : 0 < Z.card := card_pos.mpr ⟨x,hx⟩
    omega
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hq
  exact ⟨u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,hne,
    (mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

lemma Longest.few_attachments (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (ht : T.IsTree) (hn : 4 ≤ Fintype.card U) (hs : Side T X)
    (he : X.card = Xᶜ.card) (hz : X.card = C.toFinsetᶜ.card+1)
    (hf : ¬T.IsContained Gᶜ) (hz₂ : 2 ≤ C.toFinsetᶜ.card)
    (hx : x ∈ C.toFinsetᶜ) : deg G C.toFinset x ≤ C.toFinsetᶜ.card := by
  by_contra! hd
  obtain ⟨u,hu,v,hv,hne,hcu,hcv⟩ := h.clear_successors hx hd
  let I := nb G C.toFinset x
  have hcard := two_erased I u v
  change C.toFinsetᶜ.card < I.card at hd
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((I.erase u).erase v).card by omega)
  obtain ⟨hwv,hw⟩ := mem_erase.mp hw
  obtain ⟨hwu,hw⟩ := mem_erase.mp hw
  have hs' := TreeCycle.successor_red h hx hu hw hwu.symm
  have hmem := List.mem_toFinset.mpr (step_mem (List.mem_toFinset.mp (mem_nb.mp hw).1))
  apply hf
  exact h.plain_leaf hb hc ht hn hs he hz hcu hmem hs'.1
    ⟨C.formPerm v,mem_spare.mpr ⟨C.formPerm.injective.ne hwv.symm,
      C.formPerm.injective.ne hne.symm,mem_clear.mp hcv⟩⟩

end TreeCycle
