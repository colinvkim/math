import Unbalanced

/-! A linear bound for the external neighborhood on a longest cycle. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle.Stability
open TreeCycle.Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X D : Finset U} {S Z : Finset V} {C : List V}
variable {m k r : ℕ}

private lemma cycle_mass (h : Longest G C) (hn : 2 ≤ k) (hc : k ≤ C.length)
    (hm : mass Gᶜ univ ≤ (k-2) * Fintype.card V) :
    mass Gᶜ C.toFinset ≤ (k-2) * C.length := by
  have hcross : ∑ _ ∈ C.toFinsetᶜ, (k-2) ≤
      ∑ x ∈ C.toFinsetᶜ, 2 * deg Gᶜ C.toFinset x := by
    apply sum_le_sum
    intro x hx
    have h₁ := h.half (x := x) (by simpa using hx)
    have h₂ := deg_compl G C.toFinset x
    rw [erase_eq_of_notMem (mem_compl.mp hx),h.toCircuit.card] at h₂
    omega
  rw [sum_const,smul_eq_mul,← mul_sum,cross_flip] at hcross
  have he := mass_partition Gᶜ C.toFinset
  have ho := order_split h.toCircuit
  nlinarith only [hm,he,hcross,congrArg ((k-2) * ·) ho,
    Nat.zero_le (mass Gᶜ C.toFinsetᶜ)]

/-- At most twice the tree order many vertices have at most half
the cycle as internal blue neighbors. -/
theorem few_low (h : Longest G C) (hn : 2 ≤ k) (hc : k ≤ C.length)
    (hm : mass Gᶜ univ ≤ (k-2) * Fintype.card V) :
    (C.toFinset.filter fun v => 2 * deg G C.toFinset v ≤ C.length).card ≤ 2*k := by
  let L := C.toFinset.filter fun v => 2 * deg G C.toFinset v ≤ C.length
  have hb : ∑ _ ∈ L, (C.length - 2) ≤ ∑ x ∈ L, 2 * deg Gᶜ C.toFinset x := by
    apply sum_le_sum
    intro v hv
    obtain ⟨hv,hd⟩ := mem_filter.mp hv
    have h₂ := deg_compl G C.toFinset v
    rw [card_erase_of_mem hv,h.toCircuit.card] at h₂
    omega
  rw [sum_const,smul_eq_mul,← mul_sum] at hb
  have ha : ∑ x ∈ L, deg Gᶜ C.toFinset x ≤ mass Gᶜ C.toFinset :=
    sum_le_sum_of_subset (filter_subset _ _)
  have ht := h.three
  refine le_of_mul_le_mul_right (hb.trans ?_) (show 0 < C.length - 2 by omega)
  have e₁ : k-2+2 = k := by omega
  have e₂ : C.length-2+2 = C.length := by omega
  nlinarith only [ha,cycle_mass h hn hc hm,hc,congrArg (· * C.length) e₁,
    congrArg (k * ·) e₂]

/-- Each omitted vertex has at most one contact whose successor is
above half. The other contacts share a common pool of size at most 2k. -/
theorem contact_bound (h : Longest G C) (hn : 2 ≤ k) (hc : k ≤ C.length)
    (hm : mass Gᶜ univ ≤ (k-2) * Fintype.card V) (hz : Z ⊆ C.toFinsetᶜ) :
    (contacts G C.toFinset Z).card ≤ 2*k + Z.card := by
  let L := C.toFinset.filter fun v => 2 * deg G C.toFinset v ≤ C.length
  let F (x : V) := (nb G C.toFinset x).filter fun u => C.formPerm u ∉ L
  have small (x : V) (hx : x ∈ Z) : (F x).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,hn₁⟩ := mem_filter.mp hu
    obtain ⟨hv,hn₂⟩ := mem_filter.mp hv
    obtain ⟨hu,hu'⟩ := mem_nb.mp hu
    obtain ⟨hv,hv'⟩ := mem_nb.mp hv
    have hu := List.mem_toFinset.mp hu
    have hv := List.mem_toFinset.mp hv
    have ha := mt (fun e => mem_filter.mpr ⟨List.mem_toFinset.mpr (step_mem hu),e⟩) hn₁
    have hb := mt (fun e => mem_filter.mpr ⟨List.mem_toFinset.mpr (step_mem hv),e⟩) hn₂
    by_contra ne
    have := h.successor_sum (x := x) (by simpa using hz hx) hu hv ne hu' hv'
    omega
  have sub : contacts G C.toFinset Z ⊆ L.image C.formPerm.symm ∪ Z.biUnion F := by
    intro u hu
    obtain ⟨hu,x,hx,he⟩ := mem_contacts.mp hu
    by_cases h : C.formPerm u ∈ L
    · exact mem_union_left _ (mem_image.mpr ⟨_,h,C.formPerm.symm_apply_apply _⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_nb.mpr ⟨hu,he⟩,h⟩⟩)
  have e := sum_le_card_nsmul Z (fun x => (F x).card) 1 small
  rw [smul_eq_mul,mul_one] at e
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (few_low h hn hc hm)) (card_biUnion_le.trans e)))

end TreeCycle.Stability
