import Unbalanced.Spoke

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {x y j : U} {v w : V}

/-- A tree in which all vertices of X subdivide edges. -/
def Subdiv (T : SimpleGraph U) (X : Finset U) := ∀ x ∈ X, deg T Xᶜ x = 2

def Hub (T : SimpleGraph U) (X : Finset U) :=
  ∃ y ∈ Xᶜ, (∀ i ∈ X, T.Adj y i) ∧ ∀ j ∈ Xᶜ, j ≠ y → deg T X j = 1

def TwoEdges (R : SimpleGraph V) (S : Finset V) :=
  ∃ v ∈ S, ∃ w ∈ S, R.Adj v w ∧ ∃ a ∈ S, ∃ b ∈ S, R.Adj a b ∧
    v ≠ a ∧ v ≠ b ∧ w ≠ a ∧ w ≠ b

/-- A red path of length two, with a condition on its first endpoint. -/
def Bent (G : SimpleGraph V) (S : Finset V) (P : V → Prop) :=
  ∃ v ∈ S, P v ∧ ∃ w ∈ S, Gᶜ.Adj v w ∧ ∃ u ∈ S, Gᶜ.Adj w u ∧ v ≠ u

theorem Subdiv.order (h : Subdiv T X) (ht : T.IsTree) (hs : Side T X) :
    Xᶜ.card = X.card+1 := by
  have upper := hs.other.total ht
  rw [compl_compl] at upper
  rw [sum_congr rfl (fun i hi => h i hi),sum_const,smul_eq_mul] at upper
  have := card_compl_add_card X
  omega

theorem subdiv_of_no_leaf (ht : T.IsTree) (hs : Side T X)
    (order : Xᶜ.card = X.card+1) (d : ∀ i ∈ X, 2 ≤ deg T Xᶜ i) : Subdiv T X := by
  have sum := hs.other.total ht
  rw [compl_compl] at sum
  intro i hi
  by_contra ne
  have big := sum_lt_sum d ⟨i,hi,lt_of_le_of_ne (d _ hi) (Ne.symm ne)⟩
  rw [sum_const,smul_eq_mul] at big
  have := card_compl_add_card X
  omega

omit [Fintype U] [DecidableEq U] in
lemma leaf_unique (e : T.Adj y x) (hx : x ∈ X) (hl : deg T X y = 1)
    (hj : j ∈ X) (a : T.Adj y j) : j = x :=
  card_le_one.mp hl.le _ (mem_nb.mpr ⟨hj,a⟩) _ (mem_nb.mpr ⟨hx,e⟩)

lemma Subdiv.others (d : Subdiv T X) (hx : x ∈ X) (hy : y ∈ Xᶜ) (e : T.Adj y x) :
    ∃ i ∈ Xᶜ, i ≠ y ∧ T.Adj i x ∧ ∀ j ∈ Xᶜ, j ≠ y → T.Adj j x → j = i := by
  have m : y ∈ nb T Xᶜ x := mem_nb.mpr ⟨hy,e.symm⟩
  have n : ((nb T Xᶜ x).erase y).card = 1 := by
    rw [card_erase_of_mem m]
    have h := d _ hx
    unfold deg at h
    omega
  obtain ⟨i,he⟩ := card_eq_one.mp n
  have a : i ∈ (nb T Xᶜ x).erase y := by simp [he]
  obtain ⟨ne,hm⟩ := mem_erase.mp a
  refine ⟨_,(mem_nb.mp hm).1,ne,(mem_nb.mp hm).2.symm,?_⟩
  intro j hj jy e'
  exact mem_singleton.mp (he ▸ mem_erase.mpr ⟨jy,mem_nb.mpr ⟨hj,e'.symm⟩⟩ :
    j ∈ ({i} : Finset U))

open private TreeCycle.Unbalanced.crossing from Unbalanced.Branch

/-- At least two distinct pendant edges in the suppressed tree. -/
theorem Subdiv.twigs (d : Subdiv T X) (ht : T.IsTree) (hs : Side T X) (ha : 2 ≤ X.card) :
    ∃ y ∈ Xᶜ, ∃ w ∈ Xᶜ, y ≠ w ∧ deg T X y = 1 ∧ deg T X w = 1 ∧
      ∃ i ∈ X, ∃ j ∈ X, i ≠ j ∧ T.Adj y i ∧ T.Adj w j := by
  have n := ha.trans X.card_le_univ
  let A := Xᶜ.filter fun y => deg T X y = 1
  have le : (Xᶜ \ A).card ≤ X.card-1 := by
    have e := hs.excess ht n
    rw [sum_coe_sort Xᶜ (fun j => deg T X j - 1)] at e
    have l : ∑ _j ∈ Xᶜ \ A, 1 ≤ ∑ j ∈ Xᶜ, (deg T X j - 1) := by
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (sdiff_subset (s := Xᶜ) (t := A)))
      intro j hj
      obtain ⟨m,nm⟩ := mem_sdiff.mp hj
      have ne : deg T X j ≠ 1 := fun h => nm (mem_filter.mpr ⟨m,h⟩)
      have := hs.nonisolated ht n m
      omega
    rw [sum_const,smul_eq_mul,mul_one] at l
    omega
  have big : 1 < A.card := by
    have := card_sdiff_add_card_eq_card (show A ⊆ Xᶜ from filter_subset _ _)
    have := d.order ht hs
    omega
  obtain ⟨y,hy,w,hw,ne⟩ := one_lt_card.mp big
  obtain ⟨hy,ly⟩ := mem_filter.mp hy
  obtain ⟨hw,lw⟩ := mem_filter.mp hw
  obtain ⟨i,hi⟩ := card_pos.mp (hs.nonisolated ht n hy)
  obtain ⟨j,hj⟩ := card_pos.mp (hs.nonisolated ht n hw)
  obtain ⟨hi,ei⟩ := mem_nb.mp hi
  obtain ⟨hj,ej⟩ := mem_nb.mp hj
  refine ⟨y,hy,w,hw,ne,ly,lw,i,hi,j,hj,?_,ei,ej⟩
  rintro rfl
  have rem : (X \ {i}).Nonempty := by
    have e := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hi)
    rw [card_singleton] at e
    exact card_pos.mp (by omega)
  obtain ⟨v,hv,q,hq,r,hr,eq,er⟩ := TreeCycle.Unbalanced.crossing ht hs
    (singleton_subset_iff.mpr hi) (singleton_nonempty i) rem
  obtain rfl := mem_singleton.mp hq
  obtain ⟨k,_,_,_,uniq⟩ := d.others hi hy ei
  have vy : v ≠ y := by
    rintro rfl
    exact (mem_sdiff.mp hr).2 (mem_singleton.mpr
      (leaf_unique (X := X) ei (by assumption) ly (mem_sdiff.mp hr).1 er))
  have eq' : v = w := (uniq v hv vy eq).trans (uniq w hw ne.symm ej).symm
  subst w
  exact (mem_sdiff.mp hr).2 (mem_singleton.mpr (leaf_unique (X := X) ej (by assumption) lw (mem_sdiff.mp hr).1 er))

end Unbalanced
end TreeCycle
