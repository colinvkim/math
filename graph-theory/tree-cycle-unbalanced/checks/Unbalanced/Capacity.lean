import Unbalanced.Assignment
import Unbalanced.Bend

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {x : U} {v : V}

def Capacity (T : SimpleGraph U) (G : SimpleGraph V) (X : Finset U)
    (S : Finset V) (x : U) (v : V) :=
  deg T Xᶜ x ≤ deg Gᶜ S v ∧
  (∀ j ∈ nb T Xᶜ x, ∃ w ∈ nb Gᶜ S v, deg T X j ≤ deg Gᶜ Sᶜ w + 1) ∧
  (deg T Xᶜ x = deg Gᶜ S v →
    ∀ w ∈ nb Gᶜ S v, ∃ j ∈ nb T Xᶜ x, deg T X j ≤ deg Gᶜ Sᶜ w + 1)

theorem Capacity.copy (c : Capacity T G X S x v)
    (ht : T.IsTree) (hs : Side T X) (h : Separated G S)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (ha : X.card = Sᶜ.card+1) (hx : x ∈ X) (hv : v ∈ S) : T.IsContained Gᶜ := by
  let N := nb T Xᶜ x
  let W := nb Gᶜ S v
  let r (j) := deg T X j - 1
  let t (w) := deg Gᶜ Sᶜ w
  obtain ⟨sz,lo,hi⟩ := c
  have jobs (i) (hi : i ∈ N) (j) (hj : j ∈ N) (ne : i ≠ j) :
      r i + r j ≤ Sᶜ.card := by
    have := branch_costs ht hs (mem_nb.mp hi).1 (mem_nb.mp hj).1 ne ⟨x,hx⟩
    have p : 1 ≤ deg T X i := card_pos.mpr ⟨x,mem_nb.mpr ⟨hx,(mem_nb.mp hi).2.symm⟩⟩
    have q : 1 ≤ deg T X j := card_pos.mpr ⟨x,mem_nb.mpr ⟨hx,(mem_nb.mp hj).2.symm⟩⟩
    unfold r
    omega
  have slots (u) (hu : u ∈ W) (w) (hw : w ∈ W) (ne : u ≠ w) :
      Sᶜ.card ≤ t u + t w := separated_ends h (mem_nb.mp hu).1 (mem_nb.mp hw).1 ne
  have first (j) (hj : j ∈ N) : ∃ w ∈ W, r j ≤ t w := by
    obtain ⟨w,hw,e⟩ := lo _ hj
    exact ⟨_,hw,Nat.sub_le_iff_le_add.mpr e⟩
  have last (eq : N.card = W.card) (w) (hw : w ∈ W) : ∃ j ∈ N, r j ≤ t w := by
    obtain ⟨j,hj,e⟩ := hi eq _ hw
    exact ⟨_,hj,Nat.sub_le_iff_le_add.mpr e⟩
  obtain ⟨g,gi,go,gr⟩ := assign_slots r t v sz jobs slots first last
  let p (i : U) := Sᶜ.filter fun z => ∀ j ∈ N, T.Adj j i → ¬ G.Adj (g j) z
  have hall (L) (sub : L ⊆ X.erase x) : L.card ≤ (L.biUnion p).card := by
    by_cases all : Sᶜ ⊆ L.biUnion p
    · have n := card_le_card sub
      rw [card_erase_of_mem hx] at n
      exact le_trans (by omega : L.card ≤ Sᶜ.card) (card_le_card all)
    obtain ⟨z,hz,out⟩ := not_subset.mp all
    have bad (i) (hi : i ∈ L) : ∃ j ∈ N, T.Adj j i ∧ G.Adj (g j) z := by
      by_contra! ne
      exact out (mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨hz,ne⟩⟩)
    by_cases pos : L.Nonempty
    · obtain ⟨i,hi⟩ := pos
      obtain ⟨j,hj,ij,adj⟩ := bad _ hi
      have common (l) (hl : l ∈ L) : T.Adj j l := by
        obtain ⟨k,hk,e,a⟩ := bad l hl
        have eq := gi hk hj (card_le_one.mp (h.one (mem_compl.mp hz)) _
          (mem_nb.mpr ⟨(mem_nb.mp (go _ hk)).1,a.symm⟩)
          _ (mem_nb.mpr ⟨(mem_nb.mp (go _ hj)).1,adj.symm⟩))
        exact eq ▸ e
      have small : L ⊆ (nb T X j).erase x := by
        intro l hl
        obtain ⟨ne,lx⟩ := mem_erase.mp (sub hl)
        exact mem_erase.mpr ⟨ne,mem_nb.mpr ⟨lx,common l hl⟩⟩
      have enough := card_le_card small
      rw [card_erase_of_mem (mem_nb.mpr ⟨hx,(mem_nb.mp hj).2.symm⟩)] at enough
      refine le_trans (enough.trans (gr _ hj)) (card_le_card ?_)
      intro u hu
      obtain ⟨hu,e⟩ := mem_nb.mp hu
      refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hu,?_⟩⟩
      intro k hk a
      rw [separate_jobs ht hs hx (sub hi) hk hj a ij]
      exact (compl_adj _ _ _ |>.mp e).2
    simp [not_nonempty_iff_eq_empty.mp pos]
  obtain ⟨f,fi,fo⟩ := hall_map p v hall
  exact spoke hs h hn hx hv fi (fun i hi => mem_compl.mp (mem_filter.mp (fo i hi)).1)
    gi go (fun j hj i hi e => (mem_filter.mp (fo i hi)).2 j hj e)

/-- Exact criterion for any star interior with no leaf in X. -/
theorem star_iff_capacity (ht : T.IsTree) (hs : Side T X)
    (d : ∀ i ∈ X, 2 ≤ deg T Xᶜ i) (h : Separated G S)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (ha : X.card = Sᶜ.card+1) (hv : v ∈ S)
    (star : ∀ a ∈ S, ∀ b ∈ S, Gᶜ.Adj a b → a = v ∨ b = v) :
    T.IsContained Gᶜ ↔ ∃ x ∈ X, Capacity T G X S x v := by
  refine ⟨?_,?_⟩
  · rintro ⟨f⟩
    have fi : Function.Injective (⇑f) := f.injective'
    have fe (i j) (e : T.Adj i j) : Gᶜ.Adj (f i) (f j) := f.toHom.map_rel e
    obtain ⟨x,hx,eq,_,out⟩ := only_center ht hs d ha star fi fe
    subst v
    have sub : (X.erase x).image f ⊆ Sᶜ := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_compl.mpr (out i hi)
    have all := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ fi,card_erase_of_mem hx]; omega)
    let N := nb T Xᶜ x
    let W := nb Gᶜ S (f x)
    have into (j) (hj : j ∈ N) : f j ∈ W := by
      obtain ⟨jy,e⟩ := mem_nb.mp hj
      apply mem_nb.mpr
      refine ⟨?_,fe _ _ e⟩
      by_contra ne
      have a := mem_compl.mpr ne
      rw [← all] at a
      obtain ⟨l,hl,eq⟩ := mem_image.mp a
      exact mem_compl.mp jy (fi eq ▸ (mem_erase.mp hl).2)
    have force (j) (hj : j ∈ N) : deg T X j ≤ deg Gᶜ Sᶜ (f j) + 1 := by
      have n : ((nb T X j).erase x).card ≤ deg Gᶜ Sᶜ (f j) := by
        apply card_le_card_of_injOn f _ fi.injOn
        intro i hi
        obtain ⟨ne,hi⟩ := mem_erase.mp hi
        obtain ⟨ix,e⟩ := mem_nb.mp hi
        exact mem_nb.mpr ⟨mem_compl.mpr (out i (mem_erase.mpr ⟨ne,ix⟩)),fe _ _ e⟩
      rw [card_erase_of_mem (mem_nb.mpr ⟨hx,(mem_nb.mp hj).2.symm⟩)] at n
      exact Nat.sub_le_iff_le_add.mp n
    have img : N.image f ⊆ W := image_subset_iff.mpr into
    have n := card_le_card img
    rw [card_image_of_injective _ fi] at n
    refine ⟨x,hx,n,fun j hj => ⟨_,into j hj,force j hj⟩,?_⟩
    intro eq w hw
    have e := eq_of_subset_of_card_le img (by rw [card_image_of_injective _ fi]; exact eq.ge)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show w ∈ N.image f from e.symm ▸ hw)
    exact ⟨j,hj,force _ hj⟩
  rintro ⟨x,hx,c⟩
  exact c.copy ht hs h hn ha hx hv

end Unbalanced
end TreeCycle
