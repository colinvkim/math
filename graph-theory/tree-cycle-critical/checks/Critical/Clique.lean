import Critical.Cover

/-! If the exterior of a longest cycle is a blue clique, all successors
of contact points are clear. Any two such successors form a red edge. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.successor_red from Critical.Stem

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
variable {C : List V} {u w x y : V}

private lemma succ_clear (h : Longest G C) (hk : G.IsClique (C.toFinsetᶜ : Finset V))
    (hu : u ∈ C.toFinset) (hx : x ∈ C.toFinsetᶜ) (ha : G.Adj x u) :
    C.formPerm u ∈ clearSet G C.toFinset C.toFinsetᶜ := by
  have hu' := List.mem_toFinset.mp hu
  refine mem_clear.mpr ⟨List.mem_toFinset.mpr (step_mem hu'),?_⟩
  intro y hy had
  have hr := h.opposite hu' (by simpa using hx) (by simpa using hy) ha had.symm
  exact ((compl_adj _ _ _).mp hr).2 (hk hx hy hr.ne)

lemma Longest.clear_half (h : Longest G C) (hk : G.IsClique (C.toFinsetᶜ : Finset V)) :
    C.length ≤ 2 * (clearSet G C.toFinset C.toFinsetᶜ).card := by
  let Q := clearSet G C.toFinset C.toFinsetᶜ
  have hmap : Set.MapsTo C.formPerm (C.toFinset \ Q : Finset V) Q := by
    intro u hu
    change u ∈ C.toFinset \ Q at hu
    obtain ⟨hu,hno⟩ := mem_sdiff.mp hu
    have hev : ∃ x ∈ C.toFinsetᶜ, G.Adj x u := by
      by_contra! hf
      exact hno (mem_clear.mpr ⟨hu,fun x hx ha => hf x hx ha.symm⟩)
    obtain ⟨x,hx,ha⟩ := hev
    exact succ_clear h hk hu hx ha
  have hle := card_le_card_of_injOn _ hmap C.formPerm.injective.injOn
  have sub : Q ⊆ C.toFinset := fun _ hv => (mem_clear.mp hv).1
  have he := card_sdiff_add_card_eq_card sub
  rw [h.toCircuit.card] at he
  change C.length ≤ 2*Q.card
  omega

private lemma pair_red (h : Longest G C) (hk : G.IsClique (C.toFinsetᶜ : Finset V))
    (hu : u ∈ C.toFinset) (hw : w ∈ C.toFinset) (hne : u ≠ w)
    (hx : x ∈ C.toFinsetᶜ) (hy : y ∈ C.toFinsetᶜ)
    (ha : G.Adj x u) (hb : G.Adj y w) :
    Gᶜ.Adj (C.formPerm u) (C.formPerm w) := by
  by_cases hxy : x = y
  · subst y
    exact (TreeCycle.successor_red h hx (mem_nb.mpr ⟨hu,ha⟩) (mem_nb.mpr ⟨hw,hb⟩) hne).1
  refine (compl_adj _ _ _).mpr ⟨C.formPerm.injective.ne hne,?_⟩
  intro hed
  obtain ⟨L,R,hr,_,hL,hR⟩ := h.toCircuit.cut (List.mem_toFinset.mp hu)
    (List.mem_toFinset.mp hw) hne
  let P := L ++ y :: x :: R.reverse
  have hp : P.Perm (y :: x :: C) :=
    List.perm_middle.trans (List.Perm.cons y (List.perm_middle.trans
      (List.Perm.cons x (((List.reverse_perm R).append_left L).trans hr.perm.symm))))
  have ho : x ∉ C := by simpa using hx
  have ho' : y ∉ C := by simpa using hy
  have hn := hp.nodup_iff.mpr (List.nodup_cons.mpr
    ⟨by simp [(Ne.symm hxy),ho'],List.nodup_cons.mpr ⟨ho,h.nd⟩⟩)
  have rt : Route G P (C.formPerm u) (C.formPerm w) :=
    hL.join ((single G y).join ((single G x).join hR.rev ha) (hk hy hx (Ne.symm hxy))) hb.symm
  have he := hp.length_eq
  simp only [List.length_cons] at he
  have h₃ := h.three
  have := h.maximal P (rt.circuit hn (by omega) hed.symm)
  omega

variable {U : Type} [Fintype U] [DecidableEq U] {T : SimpleGraph U} {X : Finset U}

lemma Longest.clique_inside (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (ht : T.IsTree) (hn : 4 ≤ Fintype.card U) (hs : Side T X)
    (he : X.card = Xᶜ.card) (hz : X.card = C.toFinsetᶜ.card+1)
    (hf : ¬T.IsContained Gᶜ) (hk : G.IsClique (C.toFinsetᶜ : Finset V)) :
    G.IsClique (C.toFinset : Set V) := by
  let Q := clearSet G C.toFinset C.toFinsetᶜ
  have hq : 3 ≤ Q.card := by
    have hhalf : C.length ≤ 2*Q.card := h.clear_half hk
    have := card_compl_add_card X
    omega
  have no (u w : V) (hu : u ∈ Q) (hw : w ∈ C.toFinset) (hr : Gᶜ.Adj u w) : False := by
    have := two_erased Q u w
    have hsp : (spare G C u w C.toFinsetᶜ).Nonempty :=
      card_pos.mp (show 0 < ((Q.erase u).erase w).card from by omega)
    exact hf (h.plain_leaf hb hc ht hn hs he hz hu hw hr hsp)
  have contact (u w : V) (hu : u ∈ C.toFinset) (hw : w ∈ C.toFinset)
      (hr : Gᶜ.Adj u w) : ∃ x ∈ C.toFinsetᶜ, G.Adj x u := by
    by_contra! hn
    exact no _ _ (mem_clear.mpr ⟨hu,fun x hx ha => hn x hx ha.symm⟩) hw hr
  intro u hu w hw hne
  by_contra hno
  have hr := (compl_adj _ _ _).mpr ⟨hne,hno⟩
  obtain ⟨x,hx,ha⟩ := contact u w hu hw hr
  obtain ⟨y,hy,hb⟩ := contact w u hw hu hr.symm
  exact no _ _ (succ_clear h hk hu hx ha) (mem_clear.mp (succ_clear h hk hw hy hb)).1
    (pair_red h hk hu hw hne hx hy ha hb)

end TreeCycle
