import Unbalanced.Few

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

/-- An elementary finite representation of the components induced on Z. -/
structure Pieces (G : SimpleGraph V) (Z : Finset V) (F : Finset (Finset V)) : Prop where
  cover : F.biUnion id = Z
  disjoint : (↑F : Set (Finset V)).PairwiseDisjoint id
  pos : ∀ K ∈ F, K.Nonempty
  closed : ∀ K ∈ F, ∀ u ∈ K, ∀ v ∈ Z, G.Adj u v → v ∈ K
  path : ∀ K ∈ F, ∀ u ∈ K, ∀ v ∈ K, ∃ p : List V,
    Route G p u v ∧ p.Nodup ∧ ∀ w ∈ p, w ∈ K

variable {F : Finset (Finset V)} {K L : Finset V}

omit [Fintype V] in
lemma Pieces.sub (h : Pieces G Z F) (hk : K ∈ F) : K ⊆ Z := by
  rw [← h.cover]
  exact subset_biUnion_of_mem id hk

omit [Fintype V] in
lemma Pieces.total (h : Pieces G Z F) : ∑ K ∈ F, K.card = Z.card :=
  (card_biUnion h.disjoint).symm.trans (congrArg Finset.card h.cover)

omit [Fintype V] in
lemma Pieces.count (h : Pieces G Z F) : F.card ≤ Z.card := by
  have e := card_nsmul_le_sum F Finset.card 1 (fun K hk => card_pos.mpr (h.pos K hk))
  simpa [h.total] using e

omit [Fintype V] in
lemma Pieces.budget (h : Pieces G Z F) (hk : K ∈ F) :
    F.card + K.card ≤ Z.card + 1 := by
  have e := card_nsmul_le_sum (F.erase K) Finset.card 1
    (fun L hl => card_pos.mpr (h.pos L (mem_erase.mp hl).2))
  rw [smul_eq_mul,mul_one] at e
  have he := h.total
  rw [← sum_erase_add _ _ hk] at he
  linarith only [card_erase_add_one hk, e, he]

omit [Fintype V] in
lemma pieces (G : SimpleGraph V) (Z : Finset V) : ∃ F, Pieces G Z F := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases hZ : Z = ∅
    · subst Z
      exact ⟨∅,by constructor <;> simp⟩
    let closed (K : Finset V) := ∀ u ∈ K, ∀ v ∈ Z, G.Adj u v → v ∈ K
    let D := Z.powerset.filter fun K => K.Nonempty ∧ closed K
    have dz : Z ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),
      nonempty_iff_ne_empty.mpr hZ,fun _ _ _ hv _ => hv⟩
    obtain ⟨K,hk,hmin⟩ := D.exists_min_image Finset.card ⟨Z,dz⟩
    obtain ⟨hkp,hne,cl⟩ := mem_filter.mp hk
    have ks := mem_powerset.mp hkp
    have paths (u) (hu : u ∈ K) (v) (hv : v ∈ K) : ∃ p : List V,
        Route G p u v ∧ p.Nodup ∧ ∀ w ∈ p, w ∈ K := by
      let P (x : V) := ∃ p : List V, Route G p u x ∧ p.Nodup ∧ ∀ w ∈ p, w ∈ K
      let R := K.filter P
      have sub : R ⊆ K := filter_subset _ _
      have rd : R ∈ D := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (sub.trans ks),⟨u,mem_filter.mpr
          ⟨hu,[u],single G u,by simp,by simpa⟩⟩,?_⟩
        intro x hx y hy edge
        have hyk := cl x (sub hx) y hy edge
        by_contra hny
        obtain ⟨p,hp,hpn,hm⟩ := (mem_filter.mp hx).2
        have out : y ∉ p := by
          intro hyp
          obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem hyp
          let t := l ++ [y]
          have eq : l ++ y :: r = t ++ r := by simp [t]
          rw [eq] at hp hpn hm
          have htn : t ≠ [] := by simp [t]
          exact hny (mem_filter.mpr ⟨hyk,t,
            ⟨(List.isChain_append.mp hp.chain).1,by simpa only [List.head?_append_of_ne_nil _ htn] using hp.first,by simp [t]⟩,
            hpn.of_append_left,fun w hw => hm w (List.mem_append_left _ hw)⟩)
        apply hny
        refine mem_filter.mpr ⟨hyk,p ++ [y],hp.join (single G y) edge,
          hpn.append (by simp) (by simpa using out),?_⟩
        intro w hw
        rcases List.mem_append.mp hw with hw|hw
        · exact hm w hw
        · rwa [List.mem_singleton.mp hw]
      have eq := eq_of_subset_of_card_le sub (hmin R rd)
      exact (mem_filter.mp (show v ∈ R from eq.symm ▸ hv)).2
    obtain ⟨F,hF⟩ := ih _ (sdiff_ssubset ks hne)
    refine ⟨insert K F,?_⟩
    constructor
    · rw [biUnion_insert,hF.cover,id_eq,union_comm,sdiff_union_of_subset ks]
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hF.disjoint,fun _ hl _ => disjoint_sdiff.mono_right (hF.sub hl)⟩
    · intro L hl
      rcases mem_insert.mp hl with rfl|hl
      · exact hne
      · exact hF.pos L hl
    · intro L hl u hu v hv he
      rcases mem_insert.mp hl with rfl|hl
      · exact cl u hu v hv he
      · have hv' : v ∉ K := fun hvk => (mem_sdiff.mp (hF.sub hl hu)).2
          (cl v hvk u (mem_sdiff.mp (hF.sub hl hu)).1 he.symm)
        exact hF.closed L hl u hu v (mem_sdiff.mpr ⟨hv,hv'⟩) he
    · intro L hl
      rcases mem_insert.mp hl with rfl|hl
      · exact paths
      · exact hF.path L hl

def contacts (G : SimpleGraph V) (S K : Finset V) : Finset V :=
  S.filter fun u => ∃ x ∈ K, G.Adj x u

omit [Fintype V] [DecidableEq V] in
lemma mem_contacts {u : V} : u ∈ contacts G S K ↔ u ∈ S ∧ ∃ x ∈ K, G.Adj x u :=
  mem_filter

omit [Fintype V] in
lemma Pieces.all_contacts (h : Pieces G Z F) (S : Finset V) :
    F.biUnion (contacts G S) = contacts G S Z := by
  ext u
  rw [mem_biUnion,mem_contacts]
  constructor
  · rintro ⟨L,hl,hu⟩
    obtain ⟨hu,x,hx,he⟩ := mem_contacts.mp hu
    exact ⟨hu,x,h.sub hl hx,he⟩
  rintro ⟨hu,x,hx,he⟩
  rw [← h.cover,mem_biUnion] at hx
  obtain ⟨L,hl,hxl⟩ := hx
  exact ⟨L,hl,mem_contacts.mpr ⟨hu,x,hxl,he⟩⟩

end Unbalanced
end TreeCycle
