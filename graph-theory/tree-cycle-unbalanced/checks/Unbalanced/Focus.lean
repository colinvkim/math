import Unbalanced.Cuts

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {M Q R W : Finset U} {A B : Finset U} {f : U → V}
variable {y : U}

private lemma pay_branch (ht : T.IsTree) {P : Finset (Finset U)}
    (p : Pieces T {y}ᶜ P) (my : y ∉ M) (qy : y ∉ Q)
    (sub : Q ⊆ live T M) (small : Q.card < M.card) (br : 2 ≤ deg T M y) :
    ∃ B ∈ P, (M ∩ B).Nonempty ∧ (M ∩ B).card + (Q \ B).card < M.card := by
  have off (B) (hb : B ∈ P) : y ∉ B :=
    fun he => mem_compl.mp (p.sub hb he) (mem_singleton_self y)
  have sum (D : Finset U) (hd : y ∉ D) : ∑ B ∈ P, (D ∩ B).card = D.card := by
    have s : D ⊆ {y}ᶜ := fun _ hu => mem_compl.mpr fun e => hd (mem_singleton.mp e ▸ hu)
    have di : (↑P : Set (Finset U)).PairwiseDisjoint (fun B => D ∩ B) :=
      p.disjoint.mono_on (fun _ _ => inter_subset_right)
    rw [← card_biUnion di,← show D ∩ P.biUnion id = P.biUnion (fun B => D ∩ B)
      from inter_biUnion D P id,p.cover,inter_eq_left.mpr s]
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp br
  obtain ⟨im,ei⟩ := mem_nb.mp hi
  obtain ⟨jm,ej⟩ := mem_nb.mp hj
  have cover (x) (hx : x ∈ M) : ∃ K ∈ P, x ∈ K := by
    have a : x ∈ {y}ᶜ := mem_compl.mpr fun e => my (mem_singleton.mp e ▸ hx)
    rw [← p.cover,mem_biUnion] at a
    exact a
  obtain ⟨A,ha,ai⟩ := cover i im
  obtain ⟨B,hb,bj⟩ := cover j jm
  have ne : A ≠ B := by
    rintro rfl
    exact ij (card_le_one.mp (piece_outside ht p ha (off _ ha))
      _ (mem_nb.mpr ⟨ai,ei⟩) _ (mem_nb.mpr ⟨bj,ej⟩))
  let d := M.card-Q.card
  by_contra! fail
  have bound (K) (hk : K ∈ P) :
      (Q ∩ K).card + (if K = A then d else 0) + (if K = B then d else 0) ≤
        (M ∩ K).card := by
    have h : (M ∩ K).Nonempty → (Q ∩ K).card + d ≤ (M ∩ K).card := by
      intro h
      have e := fail K hk h
      have := card_inter_add_card_sdiff Q K
      unfold d
      omega
    by_cases pos : (M ∩ K).Nonempty
    · have := h pos
      split <;> split <;> first | omega | grind
    have eq : Q ∩ K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨xq,xk⟩ := mem_inter.mp hx
      obtain ⟨r,hr,e⟩ := mem_live.mp (sub xq)
      have hr' : r ∈ {y}ᶜ := mem_compl.mpr fun a => my (mem_singleton.mp a ▸ hr)
      exact pos ⟨r,mem_inter.mpr ⟨hr,p.closed K hk x xk r hr' e.symm⟩⟩
    have n₁ : K ≠ A := fun e => pos ⟨i,mem_inter.mpr ⟨im,e.symm ▸ ai⟩⟩
    have n₂ : K ≠ B := fun e => pos ⟨j,mem_inter.mpr ⟨jm,e.symm ▸ bj⟩⟩
    simp [eq,n₁,n₂]
  have h := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos ha,if_pos hb,
    sum M my,sum Q qy] at h
  unfold d at h
  omega

namespace Optimal

variable (h : Optimal T G S X M f)
include h

/-- Delete y from the tree. Some branch contains small-side vertices
that can be moved, except for the possible edge to y. -/
theorem branch_cut (ht : T.IsTree) (hy : f y ∈ S) (br : 2 ≤ deg T M y) :
    ∃ R F, Cut T S X M f y R F := by
  let Q := (live T M).filter fun j => f j ∉ S
  have sub : Q ⊆ live T M := filter_subset _ _
  have small : Q.card < M.card := by
    have di : Disjoint (X \ M) Q :=
      disjoint_left.mpr fun _ hi hj => h.right _ (sub hj) (mem_sdiff.mp hi).1
    have sz : ((X \ M) ∪ Q).card ≤ Sᶜ.card := by
      apply card_le_card_of_injOn f _ h.inj.injOn
      intro i hi
      apply mem_compl.mpr
      rcases mem_union.mp hi with x|x
      · exact h.outside _ (mem_sdiff.mp x).1 (mem_sdiff.mp x).2
      exact (mem_filter.mp x).2
    rw [card_union_of_disjoint di] at sz
    have := card_sdiff_add_card_eq_card h.sub
    have := h.size
    omega
  have my : y ∉ M := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < deg T M y by omega)
    exact fun he => (h.side (mem_nb.mp hi).2).mp (h.sub he) (h.sub (mem_nb.mp hi).1)
  have qy : y ∉ Q := fun e => (mem_filter.mp e).2 hy
  obtain ⟨P,p⟩ := pieces T {y}ᶜ
  obtain ⟨B,hb,ne,sz⟩ := pay_branch ht p my qy sub small br
  let R := M ∩ B
  let A := (X \ M) ∪ (Q \ B)
  let F := Sᶜ \ A.image f
  have left (j) (hj : j ∈ live T (M \ R)) : j ∉ B := by
    intro jb
    obtain ⟨i,hi,e⟩ := mem_live.mp hj
    obtain ⟨im,ir⟩ := mem_sdiff.mp hi
    have ix : i ∈ {y}ᶜ := mem_compl.mpr fun a => my (mem_singleton.mp a ▸ im)
    exact ir (mem_inter.mpr ⟨im,p.closed B hb j jb i ix e.symm⟩)
  refine ⟨R,F,inter_subset_left,ne,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨vo,vf⟩ := mem_sdiff.mp hv
    refine ⟨mem_compl.mp vo,?_⟩
    intro i hi eq
    apply vf
    refine mem_image.mpr ⟨i,?_,eq.symm⟩
    rcases mem_union.mp hi with x|x
    · exact mem_union_left _ x
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨live_mono T sdiff_subset x,eq ▸ mem_compl.mp vo⟩,left _ x⟩)
  · have a := card_union_le (X \ M) (Q \ B)
    have b := card_sdiff_add_card_eq_card h.sub
    have c : Sᶜ.card ≤ F.card + (A.image f).card := card_le_card_sdiff_add_card
    have d : (A.image f).card ≤ A.card := card_image_le
    have := h.size
    unfold A at c d
    unfold R
    omega
  · intro i hi j hj e
    by_contra ne
    exact left _ hj (p.closed B hb i (mem_inter.mp hi).2 j
      (mem_compl.mpr fun a => ne (mem_singleton.mp a)) e)
  intro i hi l hl e e'
  have yo : y ∉ B := fun e => mem_compl.mp (p.sub hb e) (mem_singleton_self y)
  exact card_le_one.mp (piece_outside ht p hb yo) _
    (mem_nb.mpr ⟨(mem_inter.mp hi).2,e.symm⟩) _ (mem_nb.mpr ⟨(mem_inter.mp hl).2,e'.symm⟩)

end Optimal

end Unbalanced
end TreeCycle
