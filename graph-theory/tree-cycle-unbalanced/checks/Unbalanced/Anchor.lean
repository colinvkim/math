import Unbalanced.Placement

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {x y : U} {v w : V}

omit [Fintype V] in
lemma loss (G : SimpleGraph V) (S D : Finset V) (u : V) :
    deg G S u ≤ deg G (S \ D) u + D.card := by
  have e : nb G (S \ D) u = nb G S u \ D := by
    ext v
    simp only [mem_nb,mem_sdiff]
    tauto
  unfold deg
  rw [e]
  exact card_le_card_sdiff_add_card

omit [Fintype V] in
lemma one_loss (G : SimpleGraph V) (S : Finset V) (u w : V) :
    deg G S u ≤ deg G (S.erase w) u + 1 := by
  simpa only [sdiff_singleton_eq_erase,card_singleton] using loss G S {w} u

omit [Fintype V] in
lemma self_erase (G : SimpleGraph V) (S : Finset V) (u : V) :
    deg G (S.erase u) u = deg G S u := by
  have e : nb G (S.erase u) u = nb G S u := by
    ext v
    rw [mem_nb,mem_nb,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  exact congrArg Finset.card e

lemma exterior_degree (h : Longest G C) (hu : v ∈ C.toFinsetᶜ) :
    C.length ≤ 2 * deg Gᶜ C.toFinset v := by
  have he := deg_compl G C.toFinset v
  rw [erase_eq_of_notMem (mem_compl.mp hu),h.toCircuit.card] at he
  have hx := h.half (x := v) (by simpa using hu)
  omega

/-- Place x at v, its only nonleaf neighbor y at w, and all remaining
vertices of the small side outside C. -/
theorem anchor (h : Longest G C) (hb : Quarter G)
    (ht : T.IsTree) (hs : Side T X) (ha : X.card = C.toFinsetᶜ.card + 1)
    (hab : X.card < Xᶜ.card) (hc : 2 * Xᶜ.card + C.toFinsetᶜ.card ≤ C.length)
    (hx : x ∈ X) (hy : y ∈ Xᶜ) (he : T.Adj y x) (hd : 2 ≤ deg T X y)
    (hbr : ∀ j ∈ Xᶜ, j ≠ y → T.Adj j x → deg T X j = 1)
    (hv : v ∈ C.toFinset) (hw : w ∈ C.toFinset) (he' : Gᶜ.Adj w v)
    (hvdeg : Xᶜ.card ≤ deg Gᶜ C.toFinset v)
    (hwdeg : deg T X y ≤ deg Gᶜ C.toFinsetᶜ w + 1)
    (hp : (spare G C v w C.toFinsetᶜ).Nonempty ∨
      ∀ j ∈ Xᶜ, j ≠ y → deg T X j = 1) :
    T.IsContained Gᶜ := by
  have hsz := hd.trans (deg_le T X y)
  have hsub : (nb T X y).erase x ⊆ X.erase x := erase_subset_erase _ (nb_sub T X y)
  have hh : ((nb T X y).erase x).card ≤ (nb Gᶜ C.toFinsetᶜ w).card := by
    rw [card_erase_of_mem (mem_nb.mpr ⟨hx,he⟩)]
    unfold deg at hwdeg
    omega
  obtain ⟨g,hg,hi,hg'⟩ := place_with hsub (nb_sub Gᶜ C.toFinsetᶜ w)
    (by rw [card_erase_of_mem hx]; omega) hh v
  let f (i : U) := if i = x then v else g i
  let A := insert v C.toFinsetᶜ
  let F := (C.toFinset.erase v).erase w
  have fx : f x = v := by simp [f]
  have fo (i) (hix : i ∈ X) (hne : i ≠ x) : f i ∈ C.toFinsetᶜ := by
    simpa [f,hne] using hg i (mem_erase.mpr ⟨hne,hix⟩)
  have fi : Set.InjOn f X := by
    intro i hix j hjx hh
    by_cases h₁ : i = x
    · subst i
      by_contra hn
      exact mem_compl.mp (fo j hjx (Ne.symm hn)) (hh ▸ fx.symm ▸ hv)
    by_cases h₂ : j = x
    · subst j
      exact (mem_compl.mp (fo i hix h₁) (hh.symm ▸ fx.symm ▸ hv)).elim
    apply hi (mem_erase.mpr ⟨h₁,hix⟩) (mem_erase.mpr ⟨h₂,hjx⟩)
    simpa [f,h₁,h₂] using hh
  apply finish (G := G) (A := A) (F := F) ht hs hy hd _ _ fi
    (w := w)
  · intro i hi'
    by_cases hi : i = x
    · rwa [hi,fx]
    have hg₁ := (mem_nb.mp (hg' i (mem_erase.mpr ⟨hi,hi'⟩))).2
    simpa [f,hi] using hg₁
  · intro u hu
    obtain ⟨hu₁,hu₂,hu₃⟩ : u ≠ w ∧ u ≠ v ∧ u ∈ C.toFinset := by simpa [F] using hu
    exact ⟨hu₁,fun e => (mem_insert.mp e).elim hu₂ (fun hc => mem_compl.mp hc hu₃)⟩
  · intro i hi'
    by_cases hi : i = x
    · rw [hi,fx]
      have hh := one_loss Gᶜ (C.toFinset.erase v) v w
      rw [self_erase] at hh
      exact hvdeg.trans hh
    have h₁ := exterior_degree h (fo i hi' hi)
    have h₂ := one_loss Gᶜ C.toFinset (f i) v
    have h₃ := one_loss Gᶜ (C.toFinset.erase v) (f i) w
    unfold F
    omega
  · intro j hj hjy hjd
    have hsp := hp.resolve_right (fun e => by have := e j hj hjy; omega)
    let D := (nb T X j).image f
    have hD : D ⊆ C.toFinsetᶜ := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨hi,hi'⟩ := mem_nb.mp hi
      apply fo i hi
      rintro rfl
      have := hbr j hj hjy hi'
      omega
    have eq : D.card = deg T X j := card_image_iff.mpr
      (fi.mono (show (↑(nb T X j) : Set U) ⊆ X from fun _ h => (mem_nb.mp h).1))
    have est := h.spare_common hb (by omega) hsp hD (by omega)
    rw [eq] at est
    rw [ha,Nat.add_sub_cancel]
    refine est.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_card ?_) 1))
    intro u hu
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_spare.mp hu
    refine mem_options.mpr ⟨mem_erase.mpr ⟨h₁,mem_erase.mpr ⟨h₂,h₃⟩⟩,?_⟩
    intro i hi'
    have hf : f i ∈ D := mem_image_of_mem f hi'
    exact (compl_adj _ _ _).mpr ⟨fun e => mem_compl.mp (hD hf) (e ▸ h₃),h₄ _ hf⟩
  · exact fun e => (mem_insert.mp e).elim he'.ne (fun h => mem_compl.mp h hw)
  · intro i hi'
    by_cases hi : i = x
    · rw [hi,fx]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (fo i hi' hi)

end Unbalanced
end TreeCycle
