import Unbalanced.Subdivision

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {v w u : V} {x y : U}

/-- Match the end of a two-edge path to a nonleaf of the suppressed
tree, and the other end to a leaf. -/
private lemma bend_branch (d : Subdiv T X) (hs : Side T X) (h : Separated G S)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (ha : X.card = Sᶜ.card + 1)
    (hx : x ∈ X) (hy : y ∈ Xᶜ) (e : T.Adj y x)
    (leaf : ∀ j ∈ Xᶜ, j ≠ y → T.Adj j x → deg T X j = 1)
    (hv : v ∈ S) (hw : w ∈ S) (hu : u ∈ S) (a : Gᶜ.Adj v w) (b : Gᶜ.Adj w u)
    (ne : v ≠ u) (n : deg T X y ≤ deg Gᶜ Sᶜ v + 1) :
    T.IsContained Gᶜ := by
  have sub : (nb T X y).erase x ⊆ X.erase x := erase_subset_erase _ (nb_sub T X y)
  have sz : ((nb T X y).erase x).card ≤ (nb Gᶜ Sᶜ v).card := by
    rw [card_erase_of_mem (mem_nb.mpr ⟨hx,e⟩)]
    unfold deg at n
    omega
  obtain ⟨f,fo,fi,fr⟩ := place_with sub (nb_sub Gᶜ Sᶜ v)
    (by rw [card_erase_of_mem hx]; omega) sz v
  let g (i) := if i = y then v else u
  obtain ⟨j,_,_,_,uniq⟩ := d.others hx hy e
  refine spoke hs h hn hx hw fi (fun i hi => mem_compl.mp (fo i hi)) (g := g) ?_ ?_ ?_
  · intro i hi l hl eq
    obtain ⟨hi,ei⟩ := mem_nb.mp hi
    obtain ⟨hl,el⟩ := mem_nb.mp hl
    unfold g at eq
    split at eq <;> rename_i r <;> split at eq <;> rename_i s
    · exact r.trans s.symm
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    exact (uniq _ hi r ei.symm).trans (uniq _ hl s el.symm).symm
  · intro i _
    unfold g
    split
    · exact mem_nb.mpr ⟨hv,a.symm⟩
    · exact mem_nb.mpr ⟨hu,b⟩
  intro j hj i hi he
  obtain ⟨hj,ej⟩ := mem_nb.mp hj
  obtain ⟨ni,ix⟩ := mem_erase.mp hi
  unfold g
  split
  · rename_i eq
    subst j
    exact (compl_adj _ _ _ |>.mp (mem_nb.mp
      (fr i (mem_erase.mpr ⟨ni,mem_nb.mpr ⟨ix,he⟩⟩))).2).2
  rename_i ne
  exact (ni (leaf_unique ej.symm hx (leaf j hj ne ej.symm) ix he)).elim

omit [Fintype U] [DecidableEq U] in
lemma separated_ends (h : Separated G S) (hv : v ∈ S) (hu : u ∈ S) (ne : v ≠ u) :
    Sᶜ.card ≤ deg Gᶜ Sᶜ v + deg Gᶜ Sᶜ u := by
  have sub : Sᶜ ⊆ nb Gᶜ Sᶜ v ∪ nb Gᶜ Sᶜ u := by
    intro z hz
    have n := mem_compl.mp hz
    by_cases a : ¬ G.Adj z v
    · exact mem_union_left _ (mem_nb.mpr ⟨hz,((compl_adj G z v).mpr
        ⟨fun e => n (e.symm ▸ hv),a⟩).symm⟩)
    replace a := not_not.mp a
    apply mem_union_right
    refine mem_nb.mpr ⟨hz,((compl_adj G z u).mpr ⟨fun e => n (e.symm ▸ hu),?_⟩).symm⟩
    exact fun b => ne (card_le_one.mp (h.one n) _ (mem_nb.mpr ⟨hv,a⟩) _ (mem_nb.mpr ⟨hu,b⟩))
  exact (card_le_card sub).trans (card_union_le _ _)

theorem Subdiv.of_bent (d : Subdiv T X) (ht : T.IsTree) (hs : Side T X)
    (h : Separated G S) (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (ha : X.card = Sᶜ.card + 1) (a : 2 ≤ X.card)
    (bent : Bent G S (fun v => Hub T X → v ∈ clearSet G S Sᶜ)) : T.IsContained Gᶜ := by
  obtain ⟨v,hv,ok,w,hw,e,u,hu,e',ne⟩ := bent
  rcases branch ht hs a with ⟨y,hy,all,leaf⟩|⟨x,hx,y,hy,ey,dd,le,leaf⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
    have cl := (mem_clear.mp (ok ⟨y,hy,all,leaf⟩)).2
    have sub : Sᶜ ⊆ nb Gᶜ Sᶜ v := by
      intro z hz
      exact mem_nb.mpr ⟨hz,(compl_adj _ _ _).mpr
        ⟨fun eq => mem_compl.mp hz (eq ▸ hv),cl _ hz⟩⟩
    have := card_le_card sub
    have := deg_le T X y
    exact bend_branch d hs h hn ha hx hy (all _ hx) (fun j hj n _ => leaf j hj n)
      hv hw hu e e' ne (by unfold deg at *; omega)
  have := separated_ends h hv hu ne
  by_cases b : deg T X y ≤ deg Gᶜ Sᶜ v + 1
  · exact bend_branch d hs h hn ha hx hy ey leaf hv hw hu e e' ne b
  exact bend_branch d hs h hn ha hx hy ey leaf hu hw hv e'.symm e.symm ne.symm (by omega)

end Unbalanced
end TreeCycle
