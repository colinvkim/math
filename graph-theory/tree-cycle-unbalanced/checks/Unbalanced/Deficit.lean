import Unbalanced.Threshold

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {A B D : Finset U} {k : ℕ}

open private TreeCycle.invariant from TreeCycle.Lower

/-- The induced forest inequality, proved by extending across the cut
until the full tree is reached. -/
theorem links (ht : T.IsTree) (hs : Side T X) (a : A ⊆ X) (b : B ⊆ Xᶜ)
    (na : A.Nonempty) : ∑ x ∈ A, deg T B x + 1 ≤ A.card + B.card := by
  generalize eq : Aᶜ.card + Bᶜ.card = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
  by_cases all : ∀ i, i ∈ A ∪ B
  · have ex : A = X := Subset.antisymm a fun i hi =>
      (mem_union.mp (all i)).resolve_right (fun h => mem_compl.mp (b h) hi)
    have ey : B = Xᶜ := Subset.antisymm b fun i hi =>
      (mem_union.mp (all i)).resolve_left (fun h => mem_compl.mp hi (a h))
    have total := hs.other.total ht
    rw [compl_compl] at total
    rw [ex,ey,total,add_comm,card_compl_add_card]
  have cross : ∃ u ∈ A ∪ B, ∃ v ∉ A ∪ B, T.Adj u v := by
    by_contra! no
    apply all
    obtain ⟨i,hi⟩ := na
    intro j
    refine (TreeCycle.invariant ht.isConnected (fun r => r ∈ A ∪ B) ?_ i j).mp (mem_union_left _ hi)
    intro u v e
    exact ⟨fun hu => by_contra (fun hv => no u hu v hv e),
      fun hv => by_contra (fun hu => no v hv u hu e.symm)⟩
  obtain ⟨u,hu,v,hv,e⟩ := cross
  have va : v ∉ A := fun h => hv (mem_union_left _ h)
  have vb : v ∉ B := fun h => hv (mem_union_right _ h)
  have less (C : Finset U) (h : v ∉ C) : (insert v C)ᶜ.card < Cᶜ.card := by
    have x := card_compl_add_card (insert v C)
    rw [card_insert_of_notMem h] at x
    have := card_compl_add_card C
    omega
  rcases mem_union.mp hu with ha|hb
  · have vx := (hs e).mp (a ha)
    have h := ih _ (show Aᶜ.card+(insert v B)ᶜ.card < n by have := less _ vb; omega)
      a (insert_subset (mem_compl.mpr vx) b) na rfl
    have d : 1 ≤ deg T A v := card_pos.mpr ⟨u,mem_nb.mpr ⟨ha,e.symm⟩⟩
    rw [cross_flip,sum_insert vb,card_insert_of_notMem vb] at h
    rw [cross_flip]
    omega
  have vx := (hs e.symm).mpr (mem_compl.mp (b hb))
  have h := ih _ (show (insert v A)ᶜ.card+Bᶜ.card < n by have := less _ va; omega)
    (insert_subset vx a) b (insert_nonempty _ _) rfl
  have d : 1 ≤ deg T B v := card_pos.mpr ⟨u,mem_nb.mpr ⟨hb,e.symm⟩⟩
  rw [sum_insert va,card_insert_of_notMem va] at h
  omega

/-- With fewer than |X| vertices deleted, some surviving member of
X loses at most one neighbor. -/
theorem low_loss (ht : T.IsTree) (hs : Side T X) (hd : D.card < X.card) :
    ∃ x ∈ X, x ∉ D ∧ deg T D x ≤ 1 := by
  let M := X \ D
  let Q := D \ X
  have hq : Q.card < M.card := by
    have e := card_sdiff_add_card D X
    rw [union_comm,← card_sdiff_add_card] at e
    unfold M Q
    omega
  have q : Q ⊆ Xᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have e := links ht hs (show M ⊆ X from sdiff_subset) q (card_pos.mp (by omega))
  have le : ∑ i ∈ M, deg T Q i < ∑ _i ∈ M, 2 := by
    rw [sum_const,smul_eq_mul]
    omega
  obtain ⟨x,hx,lt⟩ := exists_lt_of_sum_lt le
  obtain ⟨hx,xd⟩ := mem_sdiff.mp hx
  refine ⟨x,hx,xd,le_trans (card_le_card ?_) (Nat.le_of_lt_succ lt)⟩
  intro y hy
  obtain ⟨hy,e⟩ := mem_nb.mp hy
  exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hy,(hs e).mp hx⟩,e⟩

omit [Fintype V] [DecidableEq V] in
theorem Reduces.min_degree (r : Reduces T G Z k) (ht : T.IsTree) (hs : Side T X)
    (ha : Z.card < X.card) : ∃ x ∈ X, deg T Xᶜ x ≤ k+1 := by
  obtain ⟨D,hf,b⟩ := r
  obtain ⟨x,hx,xd,lo⟩ := low_loss ht hs (hf.card.trans_lt ha)
  have e := deg_partition T D x
  have := deg_mono T x (subset_univ Xᶜ)
  have := b x xd
  exact ⟨_,hx,by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem reduction_at (hs : Side T X) (ha : X.card = Z.card+1)
    (G : SimpleGraph V) (v : V) {x : U} (hx : x ∈ X) :
    Reduces T G Z (deg T Xᶜ x) := by
  let D := X.erase x
  have ind : T.IsIndepSet (D : Set U) :=
    fun i hi j hj _ e => (hs e).mp (mem_erase.mp hi).2 (mem_erase.mp hj).2
  have n : D.card ≤ Z.card := by
    unfold D
    rw [card_erase_of_mem hx]
    omega
  refine ⟨D,fits_of_independent G ind n v,?_⟩
  intro i hi
  by_cases ix : i ∈ X
  · have h : i = x := by_contra fun e => hi (mem_erase.mpr ⟨e,ix⟩)
    subst i
    exact card_le_card fun j hj => mem_nb.mpr
      ⟨mem_compl.mpr ((hs (mem_nb.mp hj).2).mp hx),(mem_nb.mp hj).2⟩
  by_cases he : T.Adj i x
  · have n : 1 ≤ deg T Xᶜ x := card_pos.mpr ⟨_,mem_nb.mpr ⟨mem_compl.mpr ix,he.symm⟩⟩
    refine le_trans ?_ n
    have sub : nb T Dᶜ i ⊆ {x} := by
      intro j hj
      obtain ⟨hj,e⟩ := mem_nb.mp hj
      exact mem_singleton.mpr (by_contra fun ne =>
        mem_compl.mp hj (mem_erase.mpr ⟨ne,(hs e.symm).mpr ix⟩))
    exact (card_le_card sub).trans (by simp)
  have ne : deg T Dᶜ i = 0 := by
    rw [deg_zero]
    intro j hj e
    exact mem_compl.mp hj (mem_erase.mpr ⟨fun eq => he (eq ▸ e),(hs e.symm).mpr ix⟩)
  exact ne.le.trans (Nat.zero_le _)

/-- A surviving forest after any deletion of fewer than a vertices
has at least two edges when X has no leaf. -/
theorem residual_size (ht : T.IsTree) (hs : Side T X) (hd : D.card < X.card)
    (mind : ∀ x ∈ X, k+2 ≤ deg T Xᶜ x) :
    k * (X \ D).card + 2 ≤ ∑ x ∈ X \ D, deg T Dᶜ x := by
  let M := X \ D
  let Q := D \ X
  have small : Q.card < M.card := by
    have e := card_sdiff_add_card D X
    rw [union_comm,← card_sdiff_add_card] at e
    unfold M Q
    omega
  have q : Q ⊆ Xᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have e := links ht hs (show M ⊆ X from sdiff_subset) q (card_pos.mp (by omega))
  have sum : ∑ _x ∈ M, (k+2) ≤ ∑ x ∈ M, (deg T Dᶜ x + deg T Q x) := by
    apply sum_le_sum
    intro x hx
    have h := (mem_sdiff.mp hx).1
    have m := (mind _ h).trans (deg_mono T x (subset_univ Xᶜ))
    have u : deg T D x ≤ deg T Q x :=
      card_le_card fun i hi => mem_nb.mpr
        ⟨mem_sdiff.mpr ⟨(mem_nb.mp hi).1,(hs (mem_nb.mp hi).2).mp h⟩,(mem_nb.mp hi).2⟩
    have := deg_partition T D x
    omega
  rw [sum_const,smul_eq_mul,mul_add,mul_comm _ k,sum_add_distrib] at sum
  change k*M.card+2 ≤ ∑ x ∈ M, deg T Dᶜ x
  omega

end Unbalanced
end TreeCycle
