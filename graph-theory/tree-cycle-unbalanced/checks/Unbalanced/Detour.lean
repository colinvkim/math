import Unbalanced.Pieces

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {F : Finset (Finset V)} {K L : Finset V}
variable {p q l r : List V} {x y u v : V}

omit [Fintype V] in
private lemma exit_step (hn : (l ++ p).Nodup) (hx : p.head? = some x) (hu : u ∈ l) :
    (l ++ p).formPerm u ∈ l ∨ (l ++ p).formPerm u = x := by
  obtain ⟨s,t,rfl,_⟩ := List.eq_append_cons_of_mem hu
  let A := s ++ [u]
  let B := t ++ p
  have he : (s ++ u :: t) ++ p = A ++ B := by simp [A,B]
  rw [he] at hn ⊢
  have ne : B ≠ [] := by
    intro hz
    have h₀ := (List.append_eq_nil_iff.mp hz).2
    simp [h₀] at hx
  have eq : B.head? = some ((A ++ B).formPerm u) := by
    rw [List.formPerm_eq_of_isRotated hn List.isRotated_append]
    rw [← List.head?_append_of_ne_nil (l₂ := A) _ ne]
    apply head_at_last
    simp [A]
  by_cases ht : t = []
  · right
    have hm : B.head? = some x := by simpa [B,ht] using hx
    exact Option.some.inj (eq.symm.trans hm)
  left
  unfold B at eq
  rw [List.head?_append_of_ne_nil _ ht] at eq
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_head? eq))

omit [Fintype V] in
private lemma step_once (hn : (l ++ p ++ r).Nodup)
    (hx : p.head? = some x) (hu : u ∈ l ++ r) :
    (l ++ p ++ r).formPerm u ∈ l ++ r ∨ (l ++ p ++ r).formPerm u = x := by
  have ht : List.IsRotated (l ++ p ++ r) (r ++ l ++ p) := by
    rw [List.append_assoc r]
    exact List.isRotated_append
  rw [List.formPerm_eq_of_isRotated hn ht]
  exact (exit_step (ht.perm.nodup_iff.mp hn) hx (List.perm_append_comm.mem_iff.mp hu)).imp
    List.perm_append_comm.mem_iff.mp id

omit [Fintype V] in
/-- The inserted path is a single interval. A rotation from a cycle
vertex has only one possible image outside the original cycle. -/
private lemma detour_degree (h : Longest G C)
    (rp : Route G p u v) (hn : p.Nodup) (hl : C.length < p.length)
    (hu : u ∈ C.toFinset) (sub : C.toFinset ⊆ p.toFinset)
    (step : ∀ t ∈ C.toFinset, p.formPerm t ∈ C.toFinset ∨ p.formPerm t = x) :
    deg G C.toFinset u + deg G C.toFinset v ≤ C.length := by
  let A := nb G C.toFinset u
  let B := (nb G C.toFinset v).image p.formPerm
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t ht hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨ham,haw⟩ := mem_nb.mp ha
    obtain ⟨q,hq,hr⟩ := rp.pivot hn (List.mem_toFinset.mp (sub ham)) (mem_nb.mp ht).2
    have he := hq.length_eq
    have := h.three
    have := h.maximal _ (hr.circuit (hq.nodup_iff.mpr hn) (by omega) haw)
    omega
  have use : A ∪ B ⊆ insert x (C.toFinset.erase u) := by
    intro t ht
    rcases mem_union.mp ht with ha|hb
    · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_nb.mp ha).2.ne.symm,(mem_nb.mp ha).1⟩)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    rcases step a (mem_nb.mp ha).1 with hm|hm
    · exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => (mem_nb.mp ha).2.ne (p.formPerm.injective (rp.wrap.trans e.symm)),hm⟩)
    · exact mem_insert.mpr (Or.inl hm)
  have le := (card_le_card use).trans (card_insert_le _ _)
  rw [card_union_of_disjoint hd,show B.card = _ from
    card_image_of_injective (nb G C.toFinset v) p.formPerm.injective,
    card_erase_add_one hu,h.toCircuit.card] at le
  exact le

def succs (G : SimpleGraph V) (C : List V) (K : Finset V) :=
  (contacts G C.toFinset K).image C.formPerm

omit [Fintype V] in
lemma succs_card (G : SimpleGraph V) (C : List V) (K : Finset V) :
    (succs G C K).card = (contacts G C.toFinset K).card :=
  card_image_of_injective _ C.formPerm.injective

omit [Fintype V] in
lemma succs_sub : succs G C K ⊆ C.toFinset := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact List.mem_toFinset.mpr (step_mem (List.mem_toFinset.mp (mem_contacts.mp hi).1))

lemma Pieces.no_return (hf : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hk : K ∈ F) {v : V} (hv : v ∈ succs G C K) :
    v ∉ contacts G C.toFinset K := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨hi,x,hx,ha⟩ := mem_contacts.mp hi
  intro hz
  obtain ⟨_,y,hy,hb⟩ := mem_contacts.mp hz
  obtain ⟨p,hp,nd,sub⟩ := hf.path K hk x hx y hy
  exact h.no_insert (List.mem_toFinset.mp hi) hp nd
    (fun a ha => by simpa using hf.sub hk (sub a ha)) ha hb

/-- Two contacts from K force an incompatible pair of successors.
The final condition prevents any other exterior component from
meeting both of them. -/
lemma Pieces.detour (hf : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hk : K ∈ F) (hu : u ∈ succs G C K) (hv : v ∈ succs G C K) (hne : u ≠ v) :
    Gᶜ.Adj u v ∧ C.length ≤ deg Gᶜ C.toFinset u + deg Gᶜ C.toFinset v + 2 ∧
      ∀ L ∈ F, u ∈ contacts G C.toFinset L → v ∉ contacts G C.toFinset L := by
  have um := succs_sub hu
  have vm := succs_sub hv
  have hnK := hf.no_return h hk hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨hi,x,hx,ha⟩ := mem_contacts.mp hi
  obtain ⟨hj,y,hy,hb⟩ := mem_contacts.mp hj
  obtain ⟨l,r,rot,_,hl,hr⟩ := h.toCircuit.cut (List.mem_toFinset.mp hi)
    (List.mem_toFinset.mp hj) (fun e => hne (congrArg _ e))
  obtain ⟨p,hp,nd,sub⟩ := hf.path K hk y hy x hx
  let P := l ++ p ++ r.reverse
  have rt : Route G P (C.formPerm i) (C.formPerm j) := (hl.join hp hb.symm).join hr.rev ha
  have perm : (l ++ r.reverse).Perm C :=
    ((List.reverse_perm r).append_left l).trans rot.perm.symm
  have pp : P.Perm (p ++ C) :=
    (List.perm_append_comm.append_right r.reverse).trans
      (by rw [List.append_assoc]; exact perm.append_left p)
  have pn : P.Nodup := pp.nodup_iff.mpr (nd.append h.nd (fun _ ha hb =>
    mem_compl.mp (hf.sub hk (sub _ ha)) (List.mem_toFinset.mpr hb)))
  have ht : C.length < P.length := by
    have := List.length_pos_iff.mpr hp.ne
    rw [pp.length_eq,List.length_append]
    omega
  have hc := h.three
  refine ⟨(compl_adj _ _ _).mpr ⟨hne,fun he => ?_⟩,?_,?_⟩
  · exact (not_le.mpr ht) (h.maximal P (rt.circuit pn (by omega) he.symm))
  · have inside : C.toFinset ⊆ P.toFinset := by rw [same_set pp]; simp
    have step (t) (ht : t ∈ C.toFinset) :
        P.formPerm t ∈ C.toFinset ∨ P.formPerm t = y := by
      have hh := step_once pn hp.first (perm.mem_iff.mpr (List.mem_toFinset.mp ht))
      exact hh.imp (fun e => List.mem_toFinset.mpr (perm.mem_iff.mp e)) id
    have sum := detour_degree h rt pn ht um inside step
    have d := on_cycle_add G um
    have e := on_cycle_add G vm
    rw [h.toCircuit.card] at d e
    omega
  intro L hL hiL hjL
  have ne : K ≠ L := fun e => hnK (e.symm ▸ hiL)
  obtain ⟨_,a,ha,ha'⟩ := mem_contacts.mp hiL
  obtain ⟨_,b,hb,hb'⟩ := mem_contacts.mp hjL
  obtain ⟨q,hq,nd',sub'⟩ := hf.path L hL b hb a ha
  have dis : List.Disjoint P q := by
    intro t ht ht'
    rcases List.mem_append.mp (pp.mem_iff.mp ht) with hm|hm
    · exact Finset.disjoint_left.mp (show Disjoint K L from hf.disjoint hk hL ne)
        (sub _ hm) (sub' _ ht')
    · exact mem_compl.mp (hf.sub hL (sub' _ ht')) (List.mem_toFinset.mpr hm)
  have len : C.length < (P ++ q).length := by rw [List.length_append]; omega
  exact (not_le.mpr len)
    (h.maximal _ ((rt.join hq hb'.symm).circuit (pn.append nd' dis) (by omega) ha'))

end Unbalanced
end TreeCycle
