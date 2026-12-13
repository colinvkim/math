import TreeCycle.Attachment

/-! Replacing either arc by a path through exterior vertices. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable [DecidableEq V] {C p l s t : List V} {x y u v : V}

omit [DecidableEq V] in
private lemma replace_arc (h : Longest G C) (hp : Route G p x y)
    (hn : p.Nodup) (ho : ∀ z ∈ p, z ∉ C)
    (hx : G.Adj x u) (hy : G.Adj y v)
    (hr : C.Perm ((u :: s) ++ (v :: t))) (hc : Circuit G ((u :: s) ++ (v :: t))) :
    p.length ≤ s.length := by
  have hd : Circuit G (((v :: t) ++ [u]) ++ s) := by simpa using hc.swap
  let D := (v :: t) ++ [u]
  have hd' : Route G D v u := ⟨(List.isChain_append.mp hd.chain).1, rfl, by
    exact List.getLast?_eq_some_iff.mpr ⟨v :: t,rfl⟩⟩
  have di : List.Disjoint p D := by
    intro z hz hz'
    exact ho z hz (hr.mem_iff.mpr (by simp [D] at hz'; simp; tauto))
  by_contra! hs
  have he := hr.length_eq
  simp only [List.length_append, List.length_cons] at he
  have hl : (p ++ D).length = p.length + t.length + 2 := by simp [D]; omega
  have h3 := h.three
  have hh := h.maximal _ ((hp.join hd' hy).circuit
    (hn.append hd.nd.of_append_left di) (by omega) hx.symm)
  omega

/-- In an ordering of the cycle that starts at v, the position of every
other u adjacent to the opposite endpoint has room for p on both sides. -/
lemma Longest.gap (h : Longest G C) (hp : Route G p x y)
    (hn : p.Nodup) (ho : ∀ z ∈ p, z ∉ C)
    (hx : G.Adj x u) (hy : G.Adj y v) (hu : u ∈ C) (hne : u ≠ v)
    (hr : List.IsRotated C (v :: l)) (hc : Circuit G (v :: l)) :
    p.length + 1 ≤ (v :: l).idxOf u ∧ (v :: l).idxOf u + p.length < C.length := by
  have hul : u ∈ l := by simpa [hne] using hr.perm.mem_iff.mp hu
  obtain ⟨s,t,rfl,hnot⟩ := List.eq_append_cons_of_mem hul
  have he : v :: (s ++ u :: t) = (v :: s) ++ (u :: t) := by simp
  have he' := hr.perm
  rw [he] at he' hc
  have hs := replace_arc h hp.rev (by simpa) (by simpa) hy hx he' hc
  rw [List.length_reverse] at hs
  have ht := replace_arc h hp hn ho hx hy (he'.trans List.perm_append_comm) hc.swap
  have hl := he'.length_eq
  simp only [List.length_append, List.length_cons] at hl
  rw [List.idxOf_cons_ne _ (Ne.symm hne), List.idxOf_append_of_notMem hnot,
      List.idxOf_cons_self]
  omega

lemma step_index {i : ℕ} (hn : C.Nodup)
    (hi : C.idxOf u = i) (hb : i + 1 < C.length) :
    C.idxOf (C.formPerm u) = i + 1 := by
  subst i
  have ha := List.formPerm_apply_lt_getElem C hn (C.idxOf u) hb
  rw [List.getElem_idxOf] at ha
  rw [ha, hn.idxOf_getElem]

/-- When at least two attachments exist, the other endpoint of an exterior
path excludes a block of positions at each end of the opened cycle. -/
lemma Longest.attachment_bound (h : Longest G C) (hp : Route G p x y)
    (hn : p.Nodup) (ho : ∀ z ∈ p, z ∉ C)
    (hx : 2 ≤ deg G C.toFinset x) (hy : 1 ≤ deg G C.toFinset y) :
    2 * deg G C.toFinset x + 2 * p.length ≤ C.length + 2 := by
  obtain ⟨v,hv⟩ := card_pos.mp hy
  obtain ⟨hv,hyv⟩ := mem_nb.mp hv
  obtain ⟨l,hr,hc⟩ := h.toCircuit.start (List.mem_toFinset.mp hv)
  let A := (nb G C.toFinset x).erase v
  let S := A ∪ A.image C.formPerm
  let I := Finset.Ico (p.length+1) (C.length+1-p.length)
  let f (u : V) := (v :: l).idxOf u
  have hm (u) (hu : u ∈ A) : u ∈ C ∧ G.Adj x u ∧ u ≠ v := by
    simpa [A,and_assoc,and_comm,and_left_comm] using hu
  have hg (u) (hu : u ∈ A) : p.length + 1 ≤ f u ∧ f u + p.length < C.length :=
    h.gap hp hn ho (hm u hu).2.1 hyv (hm u hu).1 (hm u hu).2.2 hr hc
  have hd : Disjoint A (A.image C.formPerm) := by
    rw [Finset.disjoint_left]
    intro u hu ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact h.separated (hm w hw).1 (ho x hp.left) (hm w hw).2.1 (hm _ hu).2.1
  have hs : S.card = A.card + A.card := by
    unfold S
    rw [card_union_of_disjoint hd, card_image_of_injective _ C.formPerm.injective]
  have hs' (u) (hu : u ∈ S) : u ∈ v :: l := by
    apply hr.perm.mem_iff.mp
    rcases mem_union.mp hu with h₁ | h₂
    · exact (hm _ h₁).1
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h₂
      exact List.formPerm_apply_mem_of_mem (hm _ hw).1
  have hI : S.card ≤ I.card := by
    apply card_le_card_of_injOn f
    · intro u hu
      change u ∈ S at hu
      rw [mem_coe, Finset.mem_Ico]
      rcases mem_union.mp hu with h₁ | h₂
      · have := hg u h₁
        omega
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp h₂
        have hh := hg w hw
        have hl := hr.perm.length_eq
        have hpos := List.length_pos_iff.mpr hp.ne
        have he : f (C.formPerm w) = f w + 1 := by
          rw [List.formPerm_eq_of_isRotated h.nd hr]
          exact step_index hc.nd (show (v :: l).idxOf w = f w from rfl) (by omega)
        omega
    · intro a ha b _ he
      exact (List.idxOf_inj (hs' a ha)).mp he
  have hsize : deg G C.toFinset x ≤ A.card + 1 := by
    by_cases hvx : v ∈ nb G C.toFinset x
    · exact (card_erase_add_one hvx).symm.le
    · simp [A, erase_eq_of_notMem hvx, deg]
  rw [show I.card = _ from Nat.card_Ico _ _] at hI
  omega

end TreeCycle
