import BistarStar.Counts

/-! Each residual two-set and its complement occur equally often. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} {v x : V}
variable {L : Finset V}

abbrev tagOf (G : SimpleGraph V) (v x : V) := nb G (side G v) x
abbrev fiber (G : SimpleGraph V) (v : V) (L : Finset V) :=
  (rest G v).filter (fun x => tagOf G v x = L)

lemma Tight.rest_size (h : Tight G n v) :
    (rest G v).card = 2*n-4 := by
  have s := side_rest G v
  rw [h.order,h.four] at s
  omega

lemma tag_card (h : Tight G n v) (hx : x ∈ rest G v) :
    (tagOf G v x).card = 2 := h.two hx

lemma tag_restrict (sub : L ⊆ side G v) (x : V) :
    nb G L x = tagOf G v x ∩ L := by
  ext y
  simp only [tagOf,mem_nb,mem_inter]
  exact ⟨fun ⟨ys,yx⟩ => ⟨⟨mem_nb.mp (sub ys),yx⟩,ys⟩,fun ⟨⟨_,yx⟩,ys⟩ => ⟨ys,yx⟩⟩

lemma Tight.complement_size (h : Tight G n v) (sub : L ⊆ side G v)
    (two : L.card = 2) : (side G v \ L).card = 2 := by
  rw [card_sdiff_of_subset sub,h.four,two]

lemma Tight.pair_set (h : Tight G n v) (sub : L ⊆ side G v) (two : L.card = 2) :
    ∃ x ∈ rest G v, tagOf G v x = L := by
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp two
  exact h.pair (sub (by simp)) (sub (by simp)) ne

lemma Tight.balance (h : Tight G n v) (sub : L ⊆ side G v) (two : L.card = 2) :
    (fiber G v L).card = (fiber G v (side G v \ L)).card := by
  let K := side G v \ L
  have k2 : K.card = 2 := h.complement_size sub two
  have eq (x) (hx : x ∈ rest G v) :
      deg G L x + (if tagOf G v x = K then 1 else 0) =
      1 + (if tagOf G v x = L then 1 else 0) := by
    have x2 := tag_card h hx
    by_cases a : tagOf G v x = K
    · have dis : K ∩ L = ∅ := by ext; simp [K]
      have ne : K ≠ L := by
        intro e
        rw [e,inter_self] at dis
        rw [dis] at two
        simp at two
      simp [deg,tag_restrict sub,a,ne,dis]
    by_cases b : tagOf G v x = L
    · rw [if_neg a,if_pos b,deg,tag_restrict sub,b,inter_self,two]
    have pos : 0 < deg G L x := by
      by_contra! fail
      have z := (deg_zero (G := G) (S := L) (x := x)).mp (by omega)
      apply a
      apply eq_of_subset_of_card_le _ (x2.symm ▸ k2.le)
      intro y hy
      obtain ⟨mem,adj⟩ := mem_nb.mp hy
      exact mem_sdiff.mpr ⟨mem,fun m => z y m adj⟩
    have small : deg G L x < 2 := by
      by_contra! fail
      have e : nb G L x = L := eq_of_subset_of_card_le (nb_sub _ _ _) (two.symm ▸ fail)
      exact b (eq_of_subset_of_card_le
        (show L ⊆ tagOf G v x from e ▸ nb_mono G x sub) (by omega)).symm
    rw [if_neg a,if_neg b]
    omega
  have all := sum_congr (rfl : rest G v = rest G v) eq
  simp only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one, cross_flip G (rest G v) L] at all
  have su : ∑ i ∈ L, deg G (rest G v) i = 2*n-4 := by
    rw [sum_congr rfl (g := fun _ => n-2) (fun i hi => h.across (sub hi)),sum_const,
      smul_eq_mul,two]
    omega
  rw [su,h.rest_size] at all
  exact (Nat.add_left_cancel all).symm

lemma Tight.duplicate (h : Tight G n v) (hu : n ≤ 6) :
    ∃ L ⊆ side G v, L.card = 2 ∧ 2 ≤ (fiber G v L).card := by
  have hl := h.five
  have size := h.rest_size
  by_cases six : n = 6
  · have lt : ((side G v).powersetCard 2).card < (rest G v).card := by
      rw [card_powersetCard,h.four,size,six]
      decide
    obtain ⟨x,hx,y,hy,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (f := tagOf G v) lt (fun z hz => mem_powersetCard.mpr ⟨nb_sub _ _ _,tag_card h hz⟩)
    refine ⟨tagOf G v x,nb_sub _ _ _,tag_card h hx,?_⟩
    rw [← card_pair ne]
    apply card_le_card
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hy,he.symm⟩⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (rest G v).card by omega)
  let L := side G v \ tagOf G v x
  have l2 : L.card = 2 := h.complement_size (nb_sub _ _ _) (tag_card h hx)
  have sub : L ⊆ side G v := sdiff_subset
  refine ⟨L,sub,l2,?_⟩
  let X := nb G (rest G v) x
  have all (i : V) (hi : i ∈ L) : 2 ≤ deg G X i := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact h.missed hx a fun e => b (mem_nb.mpr ⟨a,e⟩)
  have low : 2 ≤ X.card := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
    exact (all i hi).trans (deg_le _ _ _)
  have upper := h.internal hx
  change X.card ≤ n-3 at upper
  apply low.trans
  apply card_le_card
  intro y hy
  have yr : y ∈ rest G v := (mem_nb.mp hy).1
  refine mem_filter.mpr ⟨yr,(eq_of_subset_of_card_le ?_ (by rw [tag_card h yr,l2])).symm⟩
  intro i hi
  have a := all i hi
  have e : nb G X i = X := eq_of_subset_of_card_le (nb_sub _ _ _)
    (show X.card ≤ deg G X i by omega)
  exact mem_nb.mpr ⟨sub hi,(mem_nb.mp (e.symm ▸ hy : y ∈ nb G X i)).2.symm⟩

end BistarStar
