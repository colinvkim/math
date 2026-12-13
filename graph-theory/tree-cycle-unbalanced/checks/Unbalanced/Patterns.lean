import Unbalanced.Separation

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

/-- Nonisolated vertices of the forest remaining after D is removed. -/
def support (T : SimpleGraph U) (D : Finset U) : Finset U :=
  Dᶜ.filter fun i => ∃ j ∈ Dᶜ, T.Adj i j

lemma mem_support {D : Finset U} {i : U} :
    i ∈ support T D ↔ i ∉ D ∧ ∃ j ∉ D, T.Adj i j := by
  simp only [support,mem_filter,mem_compl]

/-- The exterior and its contact labels determine a forbidden list
of proper forests on the large side. The maps need only be injective
on the indicated sets. Edges to D specify exclusions of labels. -/
def Pattern (T : SimpleGraph U) (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ D : Finset U, D.Nonempty ∧
    ∃ f : U → V, Set.InjOn f D ∧ (∀ i ∈ D, f i ∉ S) ∧
      (∀ i ∈ D, ∀ j ∈ D, T.Adj i j → Gᶜ.Adj (f i) (f j)) ∧
    ∃ g : U → V, Set.InjOn g (support T D) ∧ (∀ i ∈ support T D, g i ∈ S) ∧
      (∀ i ∈ support T D, ∀ j ∈ D, T.Adj i j → ¬ G.Adj (g i) (f j)) ∧
      ∀ i ∈ support T D, ∀ j ∈ support T D, T.Adj i j → Gᶜ.Adj (g i) (g j)

omit [Fintype V] [DecidableEq V] in
private lemma pattern_of_map {f : U → V} (hi : Function.Injective f)
    (hf : ∀ i j, T.Adj i j → Gᶜ.Adj (f i) (f j)) (hz : ∃ i, f i ∉ S) :
    Pattern T G S := by
  let D := univ.filter fun i => f i ∉ S
  obtain ⟨k,hk⟩ := hz
  have out (i) (h : i ∈ D) : f i ∉ S := (mem_filter.mp h).2
  have inside (i) (h : i ∈ support T D) : f i ∈ S := by
    by_contra h'
    exact (mem_support.mp h).1 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  exact ⟨D,⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩,f,hi.injOn,out,fun i _ j _ => hf i j,
    f,hi.injOn,inside,fun i _ j _ he => (compl_adj _ _ _ |>.mp (hf i j he)).2,
    fun i _ j _ => hf i j⟩

/-- A copy already meeting the exterior supplies a pattern immediately.
Otherwise move the vertex at one exterior contact to the exterior,
choosing any vertex of the copy when the contact is unused. -/
theorem touching_copy (h : Separated G S) (hz : Sᶜ.Nonempty) (hu : Nonempty U)
    (hc : T.IsContained Gᶜ) :
    ∃ f : U → V, Function.Injective f ∧ (∀ i j, T.Adj i j → Gᶜ.Adj (f i) (f j)) ∧
      ∃ i, f i ∉ S := by
  obtain ⟨f⟩ := hc
  have fi := f.injective'
  have edge (i j) (e : T.Adj i j) : Gᶜ.Adj (f i) (f j) := f.toHom.map_rel e
  by_cases out : ∃ i, f i ∉ S
  · exact ⟨f,fi,edge,out⟩
  push Not at out
  obtain ⟨z,hz⟩ := hz
  have hs := mem_compl.mp hz
  have pick : ∃ i : U, ∀ j, j ≠ i → Gᶜ.Adj z (f j) := by
    have need (j) : z ≠ f j := fun e => hs (e.symm ▸ out j)
    by_cases adj : ∃ i, G.Adj z (f i)
    · obtain ⟨i,hi⟩ := adj
      refine ⟨i,fun j hj => (compl_adj _ _ _).mpr ⟨need j,fun e => hj (fi ?_)⟩⟩
      exact card_le_one.mp (h.one hs) _ (mem_nb.mpr ⟨out j,e⟩) _ (mem_nb.mpr ⟨out i,hi⟩)
    obtain ⟨i⟩ := hu
    exact ⟨i,fun j _ => (compl_adj _ _ _).mpr ⟨need j,fun e => adj ⟨j,e⟩⟩⟩
  obtain ⟨i,hi⟩ := pick
  let g (j) := if j = i then z else f j
  have gi : Function.Injective g := by
    intro j k eq
    unfold g at eq
    split at eq <;> rename_i a <;> split at eq <;> rename_i b
    · exact a.trans b.symm
    · exact ((hi k b).ne eq).elim
    · exact ((hi j a).ne eq.symm).elim
    · exact fi eq
  refine ⟨g,gi,?_,i,by simpa [g]⟩
  intro j k e
  unfold g
  split <;> rename_i a <;> split <;> rename_i b
  · exact (e.ne (a.trans b.symm)).elim
  · exact hi k b
  · exact (hi j a).symm
  · exact edge j k e

theorem pattern_of_copy (h : Separated G S) (hz : Sᶜ.Nonempty) (hu : Nonempty U)
    (hc : T.IsContained Gᶜ) : Pattern T G S := by
  obtain ⟨_,fi,fe,hz⟩ := touching_copy h hz hu hc
  exact pattern_of_map fi fe hz

/-- Complete the isolated vertices at unmarked positions. -/
theorem extend_pattern (h : Separated G S) (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (d : U) {D : Finset U} {f g : U → V}
    (fi : Set.InjOn f D) (fo : ∀ i ∈ D, f i ∉ S)
    (fe : ∀ i ∈ D, ∀ j ∈ D, T.Adj i j → Gᶜ.Adj (f i) (f j))
    (gi : Set.InjOn g (support T D)) (go : ∀ i ∈ support T D, g i ∈ S)
    (ge : ∀ i ∈ support T D, ∀ j ∈ D, T.Adj i j → ¬ G.Adj (g i) (f j))
    (gg : ∀ i ∈ support T D, ∀ j ∈ support T D, T.Adj i j → Gᶜ.Adj (g i) (g j)) :
    T.IsContained Gᶜ := by
  let J := support T D
  let L := Dᶜ \ J
  let W := clearSet G S Sᶜ \ J.image g
  have n : L.card ≤ W.card := by
    have hs : J ⊆ Dᶜ := filter_subset _ _
    have a : L.card+J.card = Dᶜ.card := card_sdiff_add_card_eq_card hs
    have b : (clearSet G S Sᶜ).card ≤ W.card + (J.image g).card := card_le_card_sdiff_add_card
    have c := h.clear
    have d : (J.image g).card ≤ J.card := card_image_le
    have := Dᶜ.card_le_univ
    omega
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq n
  obtain ⟨p,po,pi,_⟩ := place_with (L := L) (X := L) (W := A) (A := A)
    (Subset.rfl) (Subset.rfl) sz.symm sz.ge (f d)
  let q (i) := if i ∈ J then g i else p i
  have into (i) (hi : i ∉ D) (hj : i ∉ J) : p i ∈ W :=
    sub (po _ (mem_sdiff.mpr ⟨mem_compl.mpr hi,hj⟩))
  have qs (i) (hi : i ∉ D) : q i ∈ S := by
    unfold q
    split
    · exact go i ‹_›
    · rename_i hj
      exact (mem_clear.mp (mem_sdiff.mp (into i hi hj)).1).1
  have qi (i j) (hi : i ∉ D) (hj : j ∉ D) (e : q i = q j) : i = j := by
    unfold q at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact gi a b e
    · exact ((mem_sdiff.mp (into j hj b)).2 (mem_image.mpr ⟨i,a,e⟩)).elim
    · exact ((mem_sdiff.mp (into i hi a)).2 (mem_image.mpr ⟨j,b,e.symm⟩)).elim
    · exact pi (mem_sdiff.mpr ⟨mem_compl.mpr hi,a⟩) (mem_sdiff.mpr ⟨mem_compl.mpr hj,b⟩) e
  have cross (i j) (hi : i ∉ D) (hj : j ∈ D) (he : T.Adj i j) :
      Gᶜ.Adj (q i) (f j) := by
    refine (compl_adj _ _ _).mpr ⟨fun e => fo j hj (e ▸ qs i hi),?_⟩
    unfold q
    split
    · exact ge i ‹_› j hj he
    · rename_i a
      exact (mem_clear.mp (mem_sdiff.mp (into i hi a)).1).2 _ (mem_compl.mpr (fo j hj))
  let r (i) := if i ∈ D then f i else q i
  have ri : Function.Injective r := by
    intro i j e
    unfold r at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact fi a b e
    · exact (fo i a (e.symm ▸ qs j b)).elim
    · exact (fo j b (e ▸ qs i a)).elim
    · exact qi _ _ a b e
  refine ⟨⟨⟨r,?_⟩,ri⟩⟩
  intro i j he
  unfold r
  split <;> rename_i a <;> split <;> rename_i b
  · exact fe i a j b he
  · exact (cross j i b a he.symm).symm
  · exact cross i j a b he
  · have ai : i ∈ J := mem_support.mpr ⟨a,j,b,he⟩
    have aj : j ∈ J := mem_support.mpr ⟨b,i,a,he.symm⟩
    rw [show q i = g i from if_pos ai,show q j = g j from if_pos aj]
    exact gg i ai j aj he

theorem copy_of_pattern (h : Separated G S) (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (hp : Pattern T G S) : T.IsContained Gᶜ := by
  obtain ⟨_,⟨d,_⟩,_,fi,fo,fe,_,gi,go,ge,gg⟩ := hp
  exact extend_pattern h hn d fi fo fe gi go ge gg

end Unbalanced
end TreeCycle
