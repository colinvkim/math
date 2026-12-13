import BistarStar.Base

/-! Two-step walks and the case of equality at a vertex of degree four. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} {v : V}

abbrev side (G : SimpleGraph V) (v : V) := nb G univ v
abbrev rest (G : SimpleGraph V) (v : V) := nb Gᶜ univ v

lemma mem_side {x : V} : x ∈ side G v ↔ G.Adj v x := by simp [side]

lemma mem_rest {x : V} : x ∈ rest G v ↔ v ≠ x ∧ ¬G.Adj v x := by simp [rest]

lemma side_rest (G : SimpleGraph V) (v : V) :
    (rest G v).card + (side G v).card + 1 = Fintype.card V := by
  have h := deg_compl G univ v
  rw [card_erase_of_mem (mem_univ v),card_univ] at h
  change deg Gᶜ univ v + deg G univ v + 1 = _
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro v)
  omega

lemma three_parts (G : SimpleGraph V) (v x : V) :
    deg G (rest G v) x + deg G (side G v) x + (if G.Adj v x then 1 else 0) =
    deg G univ x := by
  have d : Disjoint (rest G v) (side G v) := by
    exact disjoint_left.mpr fun y hy h => (mem_rest.mp hy).2 (mem_side.mp h)
  have union : insert v (rest G v ∪ side G v) = univ := by
    ext y
    simp only [mem_insert,mem_union,mem_side,compl_adj,mem_univ,iff_true]
    by_cases e : v = y
    · exact Or.inl e.symm
    tauto
  have sub : v ∉ rest G v ∪ side G v := by simp [side,rest]
  simp_rw [deg_sum]
  rw [← sum_union d, ← union, sum_insert sub, G.adj_comm x v]
  omega

structure Tight (G : SimpleGraph V) (n : ℕ) (v : V) : Prop extends Avoid G n where
  order : Fintype.card V = 2*n+1
  four : (side G v).card = 4
  across : ∀ ⦃i⦄, i ∈ side G v → deg G (rest G v) i = n-2
  two : ∀ ⦃x⦄, x ∈ rest G v → deg G (side G v) x = 2

lemma Avoid.walks (h : Avoid G n) (order : Fintype.card V = 2*n+1) (hn : 4 ≤ n) (v : V) :
    4 ≤ deg G univ v ∧ (deg G univ v = 4 → Tight G n v) := by
  have size := side_rest G v
  rw [order] at size
  have lo : ∀ x ∈ rest G v, 2 ≤ deg G (side G v) x := by
    intro x hx
    obtain ⟨ne,na⟩ := mem_rest.mp hx
    have l := h.meet ne na
    rw [order] at l
    change 2 ≤ cc G v x
    omega
  have hi : ∀ i ∈ side G v, deg G (rest G v) i ≤ n-2 := by
    intro i hi
    have c := h.cap i
    have a := three_parts G v i
    rw [if_pos (mem_side.mp hi)] at a
    omega
  have a := sum_le_sum lo
  have b := sum_le_sum hi
  have eq := cross_flip G (rest G v) (side G v)
  rw [sum_const,smul_eq_mul] at a b
  change 4 ≤ (side G v).card ∧ ((side G v).card = 4 → Tight G n v)
  constructor
  · by_contra! c
    have := Nat.mul_le_mul_right (n-2) (show (side G v).card ≤ 3 by omega)
    omega
  intro four
  rw [four] at b
  refine ⟨h,order,four,?_,?_⟩
  · apply (sum_eq_sum_iff_of_le hi).mp
    rw [sum_const,smul_eq_mul,four]; omega
  · have l := (sum_eq_sum_iff_of_le lo).mp
      (by rw [sum_const,smul_eq_mul]; omega)
    exact fun i hi => (l i hi).symm

lemma Avoid.tight (h : Avoid G n) (order : Fintype.card V = 2*n+1)
    (hn : 4 ≤ n) (hu : n ≤ 6) : ∃ v, Tight G n v := by
  by_contra! bad
  have high (v : V) : deg G univ v = 5 := by
    obtain ⟨lo,l⟩ := h.walks order hn v
    have cap := h.cap v
    have no : deg G univ v ≠ 4 := fun e => bad v (l e)
    omega
  have sm := mass_univ G
  unfold mass at sm
  simp_rw [high] at sm
  rw [sum_const,card_univ,smul_eq_mul] at sm
  omega

lemma Tight.indep (h : Tight G n v) {i j : V}
    (hi : i ∈ side G v) (hj : j ∈ side G v) : ¬G.Adj i j := by
  intro a
  have d := three_parts G v i
  rw [if_pos (mem_side.mp hi),h.across hi] at d
  have cap := h.cap i
  have pos : 0 < deg G (side G v) i :=
    card_pos.mpr ⟨j,mem_nb.mpr ⟨hj,a⟩⟩
  omega

lemma Tight.pair (h : Tight G n v) {i j : V}
    (hi : i ∈ side G v) (hj : j ∈ side G v) (ne : i ≠ j) :
    ∃ x ∈ rest G v, nb G (side G v) x = {i,j} := by
  have c := h.meet ne (h.indep hi hj)
  rw [h.order] at c
  have two : 2 ≤ cc G i j := by omega
  obtain ⟨x,hx,hxv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({v} : Finset V).card < (nb G (nb G univ i) j).card by
      rw [card_singleton]; exact two)
  obtain ⟨ix,jx⟩ := mem_common.mp hx
  have r : x ∈ rest G v := mem_rest.mpr
    ⟨fun a => hxv (mem_singleton.mpr a.symm), fun b => h.indep hi (mem_side.mpr b) ix⟩
  refine ⟨x,r,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_nb.mpr ⟨hi,ix.symm⟩,mem_nb.mpr ⟨hj,jx.symm⟩⟩
  · rw [card_pair ne]; exact (h.two r).le

lemma Tight.five (h : Tight G n v) : 5 ≤ n := by
  have a := h.four
  have b := h.cap v
  change (side G v).card ≤ n-1 at b
  omega

lemma Tight.internal (h : Tight G n v) {x : V}
    (hx : x ∈ rest G v) : deg G (rest G v) x ≤ n-3 := by
  have b := h.cap x
  have a := three_parts G v x
  rw [h.two hx, if_neg (mem_rest.mp hx).2] at a
  omega

lemma Tight.missed (h : Tight G n v) {x i : V}
    (hx : x ∈ rest G v) (hi : i ∈ side G v) (miss : ¬G.Adj x i) :
    2 ≤ deg G (nb G (rest G v) x) i := by
  have ne : x ≠ i := fun e => (mem_rest.mp hx).2 (e.symm ▸ mem_side.mp hi)
  have c := h.meet ne miss
  rw [h.order] at c
  have sub : nb G (nb G univ x) i ⊆ nb G (nb G (rest G v) x) i := by
    intro z hz
    obtain ⟨a,b⟩ := mem_common.mp hz
    have vz : v ≠ z := fun e => (mem_rest.mp hx).2 (e.symm ▸ a.symm)
    have nz : ¬G.Adj v z := fun g => h.indep hi (mem_side.mpr g) b
    exact mem_nb.mpr ⟨mem_nb.mpr ⟨mem_rest.mpr ⟨vz,nz⟩,a⟩,b⟩
  apply le_trans (b := cc G x i) (by omega)
  exact card_le_card sub

end BistarStar
