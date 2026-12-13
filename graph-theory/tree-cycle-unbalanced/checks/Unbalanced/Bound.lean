import Unbalanced.Packing

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {k b : ℕ} {A : Finset V}

omit [Fintype V] in
private lemma cover_size (hd : ∀ v ∈ S, deg G S v < b) (sub : A ⊆ S) :
    (A.biUnion (closed G S)).card ≤ A.card*b := by
  have e := sum_le_card_nsmul A (fun v => (closed G S v).card) b (by
    intro v hv
    dsimp
    rw [closed_card]
    exact hd _ (sub hv))
  rw [smul_eq_mul] at e
  exact card_biUnion_le.trans e

/-- Pack centers until every remaining closed neighborhood touches
a mark or a previous neighborhood. -/
private lemma maximal_centers (sep : Separated G S)
    (hd : ∀ v ∈ S, deg Gᶜ S v < b) (sub : A ⊆ S) :
    ∃ P : Finset V, P ⊆ A ∧
      (∀ v ∈ P, closed Gᶜ S v ⊆ clearSet G S Sᶜ) ∧
      (∀ v ∈ P, ∀ w ∈ P, v ≠ w → Disjoint (closed Gᶜ S v) (closed Gᶜ S w)) ∧
      A.card ≤ (P.card*b+Sᶜ.card)*b := by
  let N := closed Gᶜ S
  let good (P : Finset V) := (∀ v ∈ P, N v ⊆ clearSet G S Sᶜ) ∧
    (∀ v ∈ P, ∀ w ∈ P, v ≠ w → Disjoint (N v) (N w))
  let L := A.powerset.filter good
  have lp : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [good]⟩⟩
  obtain ⟨P,hp,maximal⟩ := L.exists_max_image Finset.card lp
  obtain ⟨ha,cl,di⟩ := mem_filter.mp hp
  have pa := mem_powerset.mp ha
  have ps := pa.trans sub
  let W := P.biUnion N ∪ contacts G S Sᶜ
  have ws : W ⊆ S := by
    intro w hw
    rcases mem_union.mp hw with inP|inC
    · obtain ⟨v,hv,he⟩ := mem_biUnion.mp inP
      exact closed_sub (ps hv) he
    exact (mem_contacts.mp inC).1
  have cv : A ⊆ W.biUnion N := by
    intro v hv
    by_contra no
    have dis : Disjoint (N v) W := by
      refine disjoint_left.mpr ?_
      intro w hw h
      exact no (mem_biUnion.mpr ⟨_,h,closed_symm (sub hv) hw⟩)
    have clean : N v ⊆ clearSet G S Sᶜ := by
      intro w hw
      have sw := closed_sub (sub hv) hw
      exact mem_clear.mpr ⟨sw,fun z hz e => disjoint_left.mp dis hw
        (mem_union_right _ (mem_contacts.mpr ⟨sw,z,hz,e.symm⟩))⟩
    have far (w) (hw : w ∈ P) : Disjoint (N v) (N w) :=
      dis.mono_right ((subset_biUnion_of_mem N hw).trans subset_union_left)
    have fresh : v ∉ P := fun h => disjoint_left.mp (far v h)
      (mem_insert_self _ _) (mem_insert_self _ _)
    have h : insert v P ∈ L := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hv pa),?_,?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl|p
        · exact clean
        exact cl _ p
      intro w hw u hu ne
      rcases mem_insert.mp hw with rfl|p <;> rcases mem_insert.mp hu with rfl|q
      · exact (ne rfl).elim
      · exact far _ q
      · exact (far _ p).symm
      exact di _ p _ q ne
    have := maximal _ h
    rw [card_insert_of_notMem fresh] at this
    omega
  have card : W.card ≤ P.card*b+Sᶜ.card :=
    (card_union_le _ _).trans (Nat.add_le_add (cover_size hd ps) sep.contacts)
  exact ⟨P,pa,cl,di,(card_le_card cv).trans
    ((cover_size hd ws).trans (Nat.mul_le_mul_right b card))⟩

/-- If the exterior supports a deletion to maximum degree k, every
avoiding interior has only boundedly many vertices of degree ≥ k.
The bound is independent of the cycle length. -/
theorem exceptional_bound (ht : T.IsTree) (hs : Side T X)
    (ha : X.card = Sᶜ.card + 1) (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (sep : Separated G S) (hd : ∀ v ∈ S, deg Gᶜ S v < b)
    (hf : ¬ T.IsContained Gᶜ) (r : Reduces T G Sᶜ k) :
    (S.filter (fun v => k ≤ deg Gᶜ S v)).card ≤ (Sᶜ.card*b+Sᶜ.card)*b := by
  obtain ⟨P,sub,cl,di,le⟩ :=
    maximal_centers sep hd (filter_subset (fun v => k ≤ deg Gᶜ S v) S)
  obtain ⟨E,fit,left,right⟩ := r.stars ht hs ha
  have small : P.card ≤ Sᶜ.card := by
    by_contra! big
    obtain ⟨x⟩ := ht.isConnected.nonempty
    exact hf (pack_stars hs sep hn fit x left right
      ((card_le_card (sdiff_subset (t := E))).trans (by omega : X.card ≤ P.card))
      (fun _ h => (mem_filter.mp (sub h)).2) cl di)
  exact le.trans (Nat.mul_le_mul_right b (Nat.add_le_add
    (Nat.mul_le_mul_right b small) le_rfl))

end Unbalanced
end TreeCycle
