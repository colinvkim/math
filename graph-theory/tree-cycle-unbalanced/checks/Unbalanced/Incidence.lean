import Unbalanced.Center

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {F : Finset (Finset V)} {K : Finset V} {b : ℕ}

lemma Pieces.pair_high (hp : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hc : 2*b+C.toFinsetᶜ.card ≤ C.length) (hk : K ∈ F)
    {u v} (hu : u ∈ succs G C K) (hv : v ∈ succs G C K) (ne : u ≠ v) :
    u ∈ high G C.toFinset b ∨ v ∈ high G C.toFinset b := by
  have := (hp.detour h hk hu hv ne).2.1
  rw [mem_high,mem_high]
  have hu' := succs_sub hu
  have hv' := succs_sub hv
  by_cases l : 2*b+C.toFinsetᶜ.card ≤ 2*deg Gᶜ C.toFinset u+2
  · exact Or.inl ⟨hu',l⟩
  · exact Or.inr ⟨hv',by omega⟩

lemma Pieces.most_high (hp : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hc : 2*b+C.toFinsetᶜ.card ≤ C.length) (hk : K ∈ F) :
    (succs G C K \ high G C.toFinset b).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  by_contra ne
  exact (hp.pair_high h hc hk hu hv ne).elim hu' hv'

lemma Pieces.all_high (hp : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hc : 2*b+C.toFinsetᶜ.card ≤ C.length) :
    (contacts G C.toFinset C.toFinsetᶜ).card ≤ (high G C.toFinset b).card + F.card := by
  let W := succs G C C.toFinsetᶜ
  let D := high G C.toFinset b
  let f (K) := succs G C K \ D
  have sub : W \ D ⊆ F.biUnion f := by
    intro u hu
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [← hp.all_contacts,mem_biUnion] at hv
    obtain ⟨K,hk,hv⟩ := hv
    exact mem_biUnion.mpr ⟨K,hk,mem_sdiff.mpr ⟨mem_image_of_mem _ hv,hu'⟩⟩
  have le := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul F (fun K => (f K).card) 1 (fun _ hk => hp.most_high h hc hk)))
  rw [smul_eq_mul,mul_one] at le
  have eq : W.card = _ := succs_card G C C.toFinsetᶜ
  have := card_le_card_sdiff_add_card (s := W) (t := D)
  change _ ≤ D.card + _
  omega

/-- Apart from at most one exception, every successor is a contact
of a different component. Such components cannot repeat. -/
lemma Pieces.cap (hp : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hc : 2*b+C.toFinsetᶜ.card ≤ C.length) (st : Confined G C.toFinset b)
    (hk : K ∈ F) :
    (contacts G C.toFinset K).card ≤ F.card := by
  let W := succs G C K
  let I := contacts G C.toFinset
  let A := I C.toFinsetᶜ
  have pos := (card_pos.mpr (hp.pos K hk)).trans_le (card_le_card (hp.sub hk))
  have miss : (W \ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hu
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    by_contra ne
    have e := (hp.detour h hk hu hv ne).1
    rcases hp.pair_high h hc hk hu hv ne with hi|hi
    · obtain ⟨hu₁,hu₂⟩ := mem_high.mp hi
      exact hv' (st u hu₁ (by omega) (mem_nb.mpr ⟨succs_sub hv,e⟩))
    · obtain ⟨hv₁,hv₂⟩ := mem_high.mp hi
      exact hu' (st v hv₁ (by omega) (mem_nb.mpr ⟨succs_sub hu,e.symm⟩))
  have sub : W ∩ A ⊆ (F.erase K).biUnion (fun L => W ∩ I L) := by
    intro u hu
    obtain ⟨hu,ha⟩ := mem_inter.mp hu
    change u ∈ contacts G C.toFinset C.toFinsetᶜ at ha
    rw [← hp.all_contacts,mem_biUnion] at ha
    obtain ⟨L,hL,hl⟩ := ha
    have ne : L ≠ K := by rintro rfl; exact hp.no_return h hk hu hl
    exact mem_biUnion.mpr ⟨L,mem_erase.mpr ⟨ne,hL⟩,mem_inter.mpr ⟨hu,hl⟩⟩
  have once (L) (hl : L ∈ F.erase K) : (W ∩ I L).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,hu'⟩ := mem_inter.mp hu
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    by_contra ne
    exact (hp.detour h hk hu hv ne).2.2 L (mem_erase.mp hl).2 hu' hv'
  have count := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ once))
  rw [smul_eq_mul,mul_one] at count
  have := card_erase_add_one hk
  have := card_sdiff_add_card_inter W A
  rw [← succs_card]
  change W.card ≤ _
  omega

/-- The detour obstruction already gives the component rule from a
bound on the internal red degrees. -/
theorem Pieces.unique_contact (hp : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hc : 2*b+C.toFinsetᶜ.card ≤ C.length)
    (small : ∀ v ∈ C.toFinset, deg Gᶜ C.toFinset v < b) (hk : K ∈ F) :
    (contacts G C.toFinset K).card ≤ 1 := by
  by_cases hz : C.toFinsetᶜ.card = 0
  · have := (card_pos.mpr (hp.pos K hk)).trans_le (card_le_card (hp.sub hk))
    omega
  rw [← succs_card]
  apply card_le_one.mpr
  intro u hu v hv
  by_contra ne
  have := (hp.detour h hk hu hv ne).2.1
  have := small u (succs_sub hu)
  have := small v (succs_sub hv)
  omega

end Unbalanced
end TreeCycle
