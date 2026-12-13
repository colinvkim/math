import Critical.Uniqueness
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! The expansion of a leaf of the contracted matching can be found
by averaging the degrees at the ends of matched edges. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.invariant from TreeCycle.Lower

noncomputable section
namespace TreeCycle

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V} {M : T.Subgraph}

lemma partner_perm (hm : M.IsPerfectMatching) :
    ∃ f : Equiv.Perm U, ∀ x, T.Adj x (f x) := by
  have he := Subgraph.isPerfectMatching_iff.mp hm
  let p (x) := (he x).choose
  have hp (x) : M.Adj x (p x) := (he x).choose_spec.1
  have inv (x) : p (p x) = x := hm.1.eq_of_adj_left (hp _) (hp x).symm
  exact ⟨⟨p,p,inv,inv⟩,fun x => M.adj_sub (hp x)⟩

variable [Fintype U] [DecidableEq U]

lemma Side.equal_of_matched {X : Finset U} (hs : Side T X) (hm : M.IsPerfectMatching) :
    X.card = Xᶜ.card := by
  obtain ⟨f,hf⟩ := partner_perm hm
  apply le_antisymm
  · exact card_le_card_of_injOn f (fun x hx => mem_compl.mpr ((hs (hf x)).mp hx))
      f.injective.injOn
  · exact card_le_card_of_injOn f (fun x hx => (hs (hf x).symm).mpr (mem_compl.mp hx))
      f.injective.injOn

omit [DecidableEq U] in
lemma matched_no_copy [Fintype V] [DecidableEq V] {S : Finset V} (hm : M.IsPerfectMatching)
    (hs : G.IsClique (S : Set V)) (hc : 2*Sᶜ.card < Fintype.card U) :
    ¬ T.IsContained Gᶜ := by
  classical
  obtain ⟨p,hp⟩ := partner_perm hm
  rintro ⟨f⟩
  let A := univ.filter fun u => f u ∈ S
  have hmap : Set.MapsTo p A (↑Aᶜ : Set U) := by
    intro u hu
    refine mem_compl.mpr fun h => ?_
    have had := (compl_adj _ _ _).mp (f.toHom.map_rel (hp u))
    exact had.2 (hs (mem_filter.mp hu).2 (mem_filter.mp h).2 had.1)
  have ht : A.card ≤ Aᶜ.card := card_le_card_of_injOn p hmap p.injective.injOn
  have hb : Aᶜ.card ≤ Sᶜ.card := by
    apply card_le_card_of_injOn f _ (show Function.Injective f from f.injective').injOn
    exact fun u hu => mem_compl.mpr fun he => mem_compl.mp hu (mem_filter.mpr ⟨mem_univ _,he⟩)
  have := card_compl_add_card A
  omega

omit [DecidableEq U] in
private lemma pendant_pair (ht : T.IsTree) (hm : M.IsPerfectMatching) :
    ∃ l t, T.Adj l t ∧ nb T univ l = {t} ∧ deg T univ t ≤ 2 := by
  obtain ⟨p,hp⟩ := partner_perm hm
  have he : ∑ x, (deg T univ x + deg T univ (p x)) < ∑ _x : U, 4 := by
    rw [sum_add_distrib,Equiv.sum_comp p (deg T univ),sum_const,card_univ,smul_eq_mul]
    have h := mass_univ T
    unfold mass at h
    have := ht.card_edgeFinset
    omega
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt he
  have single (x y : U) (h : T.Adj x y) (hl : deg T univ x ≤ 1) : nb T univ x = {y} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_nb.mpr ⟨mem_univ _,h⟩))
      (by rw [card_singleton]; exact hl)
  have pos (x : U) : 0 < deg T univ x :=
    card_pos.mpr ⟨_,mem_nb.mpr ⟨mem_univ _,hp x⟩⟩
  have h1 := pos x
  have h2 := pos (p x)
  by_cases hl : deg T univ x ≤ 1
  · exact ⟨x,p x,hp x,single _ _ (hp x) hl,by omega⟩
  · exact ⟨p x,x,(hp x).symm,single _ _ (hp x).symm (by omega),by omega⟩

lemma other_of_leaf {l t : U} (ht : T.IsTree) (hn : 4 ≤ Fintype.card U)
    (he : T.Adj l t) (hl : nb T univ l = {t}) : ∃ r, T.Adj t r ∧ r ≠ l := by
  by_contra! hf
  have hclose (x y : U) (hxy : T.Adj x y) (hx : x ∈ ({l,t} : Finset U)) :
      y ∈ ({l,t} : Finset U) := by
    simp only [mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl
    · exact Or.inr (mem_singleton.mp (hl ▸ (mem_nb.mpr ⟨mem_univ _,hxy⟩ :
        y ∈ nb T univ _)))
    · exact Or.inl (hf y hxy)
  have sub : univ ⊆ ({l,t} : Finset U) := by
    intro y _
    apply (TreeCycle.invariant ht.isConnected (fun x => x ∈ ({l,t} : Finset U))
      (fun x y h => ⟨hclose x y h,hclose y x h.symm⟩) l y).mp
    simp
  have hle := card_le_card sub
  rw [card_univ,card_insert_of_notMem (by simpa using he.ne),card_singleton] at hle
  omega

/-- A leaf l, its neighbor t of degree two and the other neighbor r of t,
with the side X chosen to contain l. -/
lemma matched_pendant (ht : T.IsTree) (hn : 4 ≤ Fintype.card U) (hm : M.IsPerfectMatching) :
    ∃ X : Finset U, Side T X ∧ X.card = Xᶜ.card ∧
      ∃ l ∈ X, ∃ t ∈ Xᶜ, ∃ r ∈ X.erase l, nb T univ l = {t} ∧ nb T X t = {l,r} := by
  obtain ⟨l,t,he,hl,hd⟩ := pendant_pair ht hm
  have htwo := other_of_leaf ht hn he hl
  obtain ⟨r,hr,hrl⟩ := htwo
  obtain ⟨Y,hY,_⟩ := exists_side ht
  obtain ⟨X,hs,hx⟩ : ∃ X, Side T X ∧ l ∈ X := by
    by_cases h : l ∈ Y
    · exact ⟨Y,hY,h⟩
    · exact ⟨Yᶜ,hY.other,mem_compl.mpr h⟩
  have hout := (hs he).mp hx
  have hin := (hs hr.symm).mpr hout
  refine ⟨X,hs,hs.equal_of_matched hm,l,hx,t,mem_compl.mpr hout,r,
    mem_erase.mpr ⟨hrl,hin⟩,hl,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff,hx,hin,he.symm,hr]
  · rw [card_insert_of_notMem (by simpa using hrl.symm),card_singleton]
    exact (deg_mono T t (subset_univ X)).trans hd

end TreeCycle
