import Critical.PlainLeaf

/-! Embedding a vertex cover whose only internal edge is prescribed. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [DecidableEq U] [DecidableEq V]

private lemma two_places {A : Finset U} {Z : Finset V}
    {x y : U} {u v : V} (hs : A.card ≤ Z.card)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hu : u ∈ Z) (hv : v ∈ Z) (huv : u ≠ v) :
    ∃ f : U → V, f x = u ∧ f y = v ∧ (∀ i ∈ A, f i ∈ Z) ∧ Set.InjOn f A := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card ↥Z by simpa using hs)
  let q := p.trans (Equiv.swap (p ⟨x,hx⟩) (⟨u,hu⟩ : ↥Z)).toEmbedding
  have eq : q ⟨x,hx⟩ = ⟨u,hu⟩ := by simp [q]
  let r := q.trans (Equiv.swap (q ⟨y,hy⟩) (⟨v,hv⟩ : ↥Z)).toEmbedding
  let f (i) := if h : i ∈ A then (r ⟨i,h⟩).val else u
  have hxu : r ⟨x,hx⟩ = ⟨u,hu⟩ := by
    change Equiv.swap _ _ _ = _
    rw [Equiv.swap_apply_of_ne_of_ne _ _,eq]
    · exact q.injective.ne (fun h => hne (congrArg Subtype.val h))
    · rw [eq]
      exact fun h => huv (congrArg Subtype.val h)
  refine ⟨f,by simp [f,hx,hxu],by simp [f,hy,r],?_,?_⟩
  · intro i hi
    unfold f
    rw [dif_pos hi]
    exact (r ⟨i,hi⟩).property
  · intro i hi j hj hij
    have eq' : r ⟨i,hi⟩ = r ⟨j,hj⟩ := by
      apply Subtype.ext
      change i ∈ A at hi
      change j ∈ A at hj
      unfold f at hij
      rwa [dif_pos hi,dif_pos hj] at hij
    exact congrArg Subtype.val (r.injective eq')

private lemma cover_join [Fintype U] [Fintype V] {X : Finset U} {A : Finset V}
    {f : U → V} (hs : ∀ ⦃x y⦄, T.Adj x y → x ∉ X → y ∈ X)
    (hc : ∀ ⦃x y⦄, T.Adj x y → x ∈ X → y ∈ X → Gᶜ.Adj (f x) (f y))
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
    by_cases hy : y ∈ X
    · rw [left _ hx,left _ hy]
      exact hc h hx hy
    rw [left _ hx,right _ hy]
    exact (had ⟨y,mem_compl.mpr hy⟩ x (mem_nb.mpr ⟨hx,h.symm⟩)).symm
  refine ⟨⟨⟨F,?_⟩,inj⟩⟩
  intro x y h
  by_cases hx : x ∈ X
  · exact edge _ _ h hx
  · exact (edge _ _ h.symm (hs h hx)).symm

variable [Fintype U] [Fintype V] {A : Finset U} {C : List V}

private lemma cover_cost (ht : T.IsTree) (hn : 2 ≤ Fintype.card U)
    (hs : ∀ ⦃x y⦄, T.Adj x y → x ∉ A → y ∈ A) :
    (∀ y : ↥(Aᶜ), 1 ≤ deg T A y.val) ∧
      (∑ y : ↥(Aᶜ), (deg T A y.val - 1)) + 1 ≤ A.card := by
  haveI : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp hn
  have pos (y : ↥(Aᶜ)) : 1 ≤ deg T A y.val := by
    obtain ⟨x,hx⟩ := ht.isConnected.preconnected.exists_adj_of_nontrivial y.val
    exact card_pos.mpr ⟨x,mem_nb.mpr ⟨hs hx (mem_compl.mp y.property),hx⟩⟩
  refine ⟨pos,?_⟩
  have he : (∑ y : ↥(Aᶜ), (deg T A y.val - 1 + 1)) = ∑ y ∈ Aᶜ, deg T A y := by
    rw [← sum_coe_sort Aᶜ (deg T A)]
    exact sum_congr rfl fun y _ => Nat.sub_add_cancel (pos y)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_coe] at he
  have hpart := mass_partition T A
  rw [cross_flip,mass_univ] at hpart
  have := card_compl_add_card A
  have := ht.card_edgeFinset
  omega

/-- A cover of size at most z with only one internal edge maps into Z
whenever there is a red edge in Z and enough red contacts on C. -/
lemma Longest.cover_edge (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (ht : T.IsTree) (hn : 4 ≤ Fintype.card U)
    {x y : U} {u v : V}
    (ha : A.card ≤ C.toFinsetᶜ.card) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hs : ∀ ⦃i j⦄, T.Adj i j → s(i,j) ≠ s(x,y) → (i ∈ A ↔ j ∉ A))
    (hu : u ∈ C.toFinsetᶜ) (hv : v ∈ C.toFinsetᶜ) (hr : Gᶜ.Adj u v)
    (hgood : ∀ w ∈ C.toFinsetᶜ, Aᶜ.card ≤ deg Gᶜ C.toFinset w) :
    T.IsContained Gᶜ := by
  obtain ⟨f,fx,fy,hf,hi⟩ := two_places ha hx hy hne hu hv hr.ne
  have hcov : ∀ ⦃i j⦄, T.Adj i j → i ∉ A → j ∈ A := by
    intro i j hij hout
    by_cases he : s(i,j) = s(x,y)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    by_contra h
    exact hout ((hs hij he).mpr h)
  have hinside : ∀ ⦃i j⦄, T.Adj i j → i ∈ A → j ∈ A → Gᶜ.Adj (f i) (f j) := by
    intro i j hij ha hb
    have he : s(i,j) = s(x,y) := by
      by_contra hne
      exact (hs hij hne).mp ha hb
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rwa [fx,fy]
    · rw [fx,fy]
      exact hr.symm
  let d (y : ↥(Aᶜ)) := deg T A y.val
  let D (y : ↥(Aᶜ)) := (nb T A y.val).image f
  let t (y : ↥(Aᶜ)) := C.toFinset.filter fun v => ∀ w ∈ D y, Gᶜ.Adj v w
  have hD (y) : D y ⊆ C.toFinsetᶜ := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact hf _ (mem_nb.mp hx).1
  have hcard (y) : (D y).card = d y := by
    apply card_image_iff.mpr
    exact hi.mono (show (↑(nb T A y.val) : Set U) ⊆ A from fun _ h => (mem_nb.mp h).1)
  have hl (y) (hy : d y = 1) : Fintype.card ↥(Aᶜ) ≤ (t y).card := by
    obtain ⟨w,hw⟩ := card_eq_one.mp ((hcard y).trans hy)
    have hwA := hD y (show w ∈ D y by simp [hw])
    rw [Fintype.card_coe]
    apply le_trans (hgood w hwA)
    apply card_le_card
    intro v hv
    obtain ⟨hv,had⟩ := mem_nb.mp hv
    exact mem_filter.mpr ⟨hv,by simpa [hw] using had.symm⟩
  have hm (y) (hy : 2 ≤ d y) : C.toFinsetᶜ.card ≤ ((t y).card + 1) * (d y - 1) := by
    have sub : D y ⊆ C.toFinsetᶜ := hD y
    have hb' := h.boundary_common hb (le_refl _) (by omega) (by omega) sub (by rw [hcard]; exact hy)
    rw [hcard] at hb'
    have hs' : clearSet G C.toFinset (D y) ⊆ t y := by
      intro v hv
      obtain ⟨hv,hclear⟩ := mem_clear.mp hv
      refine mem_filter.mpr ⟨hv, ?_⟩
      intro w hw
      rw [compl_adj]
      exact ⟨fun e => mem_compl.mp (sub hw) (e ▸ hv),hclear w hw⟩
    exact hb'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_card hs') 1))
  obtain ⟨hpos,hex⟩ := cover_cost ht (by omega) hcov
  obtain ⟨g,hg,hg'⟩ := assign_le t d C.toFinsetᶜ.card hpos (hex.trans ha) hl hm
  refine cover_join (A := C.toFinsetᶜ) hcov hinside hf hi hg ?_ ?_
  · intro y
    rw [compl_compl]
    exact (mem_filter.mp (hg' y)).1
  · intro y i hiy
    exact (mem_filter.mp (hg' y)).2 _ (mem_image_of_mem f hiy)

lemma Longest.clique_outside {X : Finset U} (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (ht : T.IsTree) (hn : 4 ≤ Fintype.card U) (hs : Side T X)
    (he : X.card = Xᶜ.card) (hz : X.card = C.toFinsetᶜ.card+1)
    (hf : ¬T.IsContained Gᶜ) (hm : ¬ ∃ M : T.Subgraph, M.IsPerfectMatching) :
    G.IsClique (C.toFinsetᶜ : Finset V) := by
  obtain ⟨x,y,hxy,hl⟩ := smaller_fold ht hs he hm
  let A := folded T X x y
  have hx : x ∈ A := folded_left _ _ _ _
  have hy : y ∈ A := by rw [show A = _ from folded_swap ht hs hxy]; exact folded_left _ _ _ _
  intro u hu v hv hne
  change u ∈ C.toFinsetᶜ at hu
  change v ∈ C.toFinsetᶜ at hv
  by_contra hno
  have hz₂ : 2 ≤ C.toFinsetᶜ.card := one_lt_card.mpr ⟨u,hu,v,hv,hne⟩
  apply hf
  apply h.cover_edge hb hc ht hn (show A.card ≤ C.toFinsetᶜ.card from by unfold A; omega)
    hx hy hxy.ne (fun _ _ h e => folded_edge hs h e) hu hv ((compl_adj G u v).mpr ⟨hne,hno⟩)
  intro w hw
  have hlow := h.few_attachments hb hc ht hn hs he hz hf hz₂ hw
  have hred := deg_compl G C.toFinset w
  rw [erase_eq_of_notMem (mem_compl.mp hw),h.toCircuit.card] at hred
  have := card_compl_add_card X
  have := card_compl_add_card A
  omega

end TreeCycle
