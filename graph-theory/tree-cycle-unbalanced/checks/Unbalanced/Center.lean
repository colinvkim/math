import Unbalanced.Detour

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {F : Finset (Finset V)} {K : Finset V} {b : ℕ} {y : U}

/-- A high vertex has enough red neighbors to avoid a small set of
reserved positions when placing the final leaves. -/
def high (G : SimpleGraph V) (S : Finset V) (b : ℕ) :=
  S.filter fun v => 2*b + Sᶜ.card ≤ 2 * deg Gᶜ S v + 2

lemma mem_high {v : V} :
    v ∈ high G S b ↔ v ∈ S ∧ 2*b + Sᶜ.card ≤ 2 * deg Gᶜ S v + 2 :=
  mem_filter

def Confined (G : SimpleGraph V) (S : Finset V) (b : ℕ) : Prop :=
  ∀ v ∈ S, b ≤ deg Gᶜ S v → nb Gᶜ S v ⊆ contacts G S Sᶜ

/-- Placing the central vertex on the cycle forces every red neighbor
of a vertex of degree at least b to be a blue contact. -/
lemma center_on (h : Longest G C) (hb : Quarter G) (ht : T.IsTree) (hs : Side T X)
    (ha : X.card = C.toFinsetᶜ.card + 1) (ha₂ : 2 ≤ X.card)
    (hab : X.card < Xᶜ.card) (hc : 2*Xᶜ.card+C.toFinsetᶜ.card ≤ C.length)
    (hf : ¬ T.IsContained Gᶜ) (hy : y ∈ Xᶜ) (all : ∀ i ∈ X, T.Adj y i)
    (one : ∀ j ∈ Xᶜ, j ≠ y → deg T X j = 1) :
    Confined G C.toFinset Xᶜ.card := by
  intro v hv hvd w hw
  obtain ⟨hw,he⟩ := mem_nb.mp hw
  by_contra bad
  have hw' : deg G C.toFinsetᶜ w = 0 := deg_zero.mpr (fun i hi e =>
    bad (mem_contacts.mpr ⟨hw,i,hi,e.symm⟩))
  have sum := cross_add G hw
  have d : deg T X y = X.card :=
    congrArg Finset.card (Finset.Subset.antisymm (nb_sub T X y)
      (fun i hi => mem_nb.mpr ⟨hi,all i hi⟩))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  exact hf (anchor h hb ht hs ha hab hc hx hy (all x hx) (by omega)
    (fun j hj hjy _ => one j hj hjy) hv hw he.symm hvd (by omega) (Or.inr one))

omit [Fintype V] in
private lemma save_self (G : SimpleGraph V) {A : Finset V} {v : V} (hv : v ∈ A) :
    deg G S v + 1 ≤ deg G (S \ A) v + A.card := by
  have he : deg G (S \ A.erase v) v = deg G (S \ A) v := by
    rw [← self_erase G (S \ A.erase v) v,← self_erase G (S \ A) v]
    congr 1
    ext u
    simp only [mem_erase,mem_sdiff]
    tauto
  have le := loss G S (A.erase v) v
  rw [he] at le
  have he := card_erase_add_one hv
  omega

open private TreeCycle.place from TreeCycle.Hall

/-- Place the central vertex in the component K, and put the small
side on all other components and a set of |K|+1 high vertices. -/
lemma center_off (h : Longest G C) (ht : T.IsTree) (hs : Side T X)
    (ha : X.card = C.toFinsetᶜ.card + 1) (ha₂ : 2 ≤ X.card)
    (hc : 2*Xᶜ.card+C.toFinsetᶜ.card ≤ C.length)
    (hf : ¬ T.IsContained Gᶜ) (hy : y ∈ Xᶜ) (all : ∀ i ∈ X, T.Adj y i)
    (one : ∀ j ∈ Xᶜ, j ≠ y → deg T X j = 1)
    (hp : Pieces G C.toFinsetᶜ F) (hk : K ∈ F)
    (small : 2 * K.card ≤ C.toFinsetᶜ.card + 1) :
    (high G C.toFinset Xᶜ.card \ contacts G C.toFinset K).card ≤ K.card := by
  by_contra! many
  obtain ⟨w,hw⟩ := hp.pos _ hk
  have hw' := hp.sub hk hw
  obtain ⟨E,he,ec⟩ := exists_subset_card_eq (Nat.succ_le_iff.mpr many)
  have sub : E ⊆ C.toFinset := fun _ hv => (mem_high.mp (mem_sdiff.mp (he hv)).1).1
  let A := (C.toFinsetᶜ \ K) ∪ E
  have sz : A.card = X.card := by
    have di : Disjoint (C.toFinsetᶜ \ K) E :=
      Finset.disjoint_left.mpr fun _ hu hv => mem_compl.mp (mem_sdiff.mp hu).1 (sub hv)
    have := card_sdiff_add_card_eq_card (hp.sub hk)
    rw [card_union_of_disjoint di,ec]
    omega
  obtain ⟨f,hf',inj⟩ := TreeCycle.place sz (by omega)
  have d : deg T X y = X.card :=
    congrArg Finset.card (Finset.Subset.antisymm (nb_sub T X y)
      (fun i hi => mem_nb.mpr ⟨hi,all i hi⟩))
  have wa : w ∉ A := fun ha => (mem_union.mp ha).elim
    (fun hm => (mem_sdiff.mp hm).2 hw) (fun hm => mem_compl.mp hw' (sub hm))
  apply hf
  apply finish (F := C.toFinset \ E) ht hs hy (by omega) wa hf' inj
  · intro i hi
    have hi' := hf' i (mem_nb.mp hi).1
    refine (compl_adj _ _ _).mpr ⟨fun e => wa (e.symm ▸ hi'),?_⟩
    intro had
    rcases mem_union.mp hi' with hm|hm
    · exact (mem_sdiff.mp hm).2 (hp.closed K hk w hw _ (mem_sdiff.mp hm).1 had)
    · exact (mem_sdiff.mp (he hm)).2 (mem_contacts.mpr ⟨sub hm,w,hw,had⟩)
  · intro u hu
    obtain ⟨hu,he⟩ := mem_sdiff.mp hu
    exact ⟨fun e => mem_compl.mp hw' (e ▸ hu),fun ha => (mem_union.mp ha).elim
      (fun v => mem_compl.mp (mem_sdiff.mp v).1 hu) he⟩
  · intro i hi
    rcases mem_union.mp (hf' i hi) with hu|hu
    · have := exterior_degree h (mem_sdiff.mp hu).1
      have := loss Gᶜ C.toFinset E (f i)
      omega
    · have := (mem_high.mp (mem_sdiff.mp (he hu)).1).2
      have := save_self Gᶜ (S := C.toFinset) hu
      omega
  · intro j hj hjy hd
    have := one j hj hjy
    omega

end Unbalanced
end TreeCycle
