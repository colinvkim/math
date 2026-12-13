import Unbalanced.Focus

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {M Q R W : Finset U} {A B : Finset U} {f : U → V}

/-- The surviving small-side vertices are connected by their common
neighbors. Equivalently, M together with all its neighbors is connected. -/
def Linked (T : SimpleGraph U) (M : Finset U) : Prop :=
  ∀ A ⊆ M, A.Nonempty → (M \ A).Nonempty →
    ∃ i ∈ A, ∃ j ∈ M \ A, ∃ y, T.Adj i y ∧ T.Adj j y

namespace Optimal
variable (h : Optimal T G S X M f)
include h

/-- A branch with no shared neighbor must have positive surplus
large enough to prevent its removal. -/
private lemma essential (s : A ⊆ M) (p : A.Nonempty)
    (no : Disjoint (live T A) (live T (M \ A))) :
    M.card ≤ A.card + ((live T (M \ A)).filter fun i => f i ∉ S).card := by
  let Q := (live T (M \ A)).filter fun i => f i ∉ S
  let B := X \ M ∪ Q
  let F := Sᶜ \ B.image f
  have free : Free T S X M A f F := by
    intro v hv
    obtain ⟨vo,vf⟩ := mem_sdiff.mp hv
    refine ⟨mem_compl.mp vo,?_⟩
    intro i hi eq
    apply vf
    refine mem_image.mpr ⟨i,?_,eq.symm⟩
    rcases mem_union.mp hi with x|x
    · exact mem_union_left _ x
    exact mem_union_right _ (mem_filter.mpr ⟨x,eq ▸ mem_compl.mp vo⟩)
  by_contra! lt
  have n : A.card ≤ F.card := by
    have a := card_union_le (X \ M) Q
    have b : (B.image f).card ≤ (X \ M).card + Q.card := card_image_le.trans a
    have c : Sᶜ.card ≤ F.card + (B.image f).card := card_le_card_sdiff_add_card
    have := card_sdiff_add_card_eq_card h.sub
    have := h.size
    change A.card + Q.card < M.card at lt
    omega
  obtain ⟨L,sl,eq⟩ := exists_subset_card_eq n
  let x := p.choose
  obtain ⟨g,go,gi,_⟩ := place_with (L := A) (X := A) (A := L) (W := L)
    Subset.rfl Subset.rfl eq.symm eq.ge (f x)
  exact h.cannot_move s p free gi (fun _ hi => sl (go _ hi))
    (fun i hi j hj e => (disjoint_left.mp no (mem_live.mpr ⟨i,hi,e⟩) hj).elim)

theorem linked : Linked T M := by
  intro A s p q
  by_contra! bad
  have dis : Disjoint (live T A) (live T (M \ A)) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨i,hi,e⟩ := mem_live.mp hy
    obtain ⟨j,hj,e'⟩ := mem_live.mp hy'
    exact bad i hi j hj y e e'
  have a := h.essential s p dis
  have e : M \ (M \ A) = A := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => by_contra fun no => h.2 ⟨h.1,no⟩,fun h => ⟨s h,fun k => k.2 h⟩⟩
  have b := h.essential (sdiff_subset (t := A)) q (by rw [e]; exact dis.symm)
  rw [e] at b
  let Q (R : Finset U) := (live T R).filter fun i => f i ∉ S
  have di : Disjoint (Q A) (Q (M \ A)) := dis.mono (filter_subset _ _) (filter_subset _ _)
  have sub : Q A ∪ Q (M \ A) ⊆ Q M := by
    have lift (R) (sr : R ⊆ M) : Q R ⊆ Q M := filter_subset_filter _ (live_mono T sr)
    exact union_subset (lift A s) (lift _ sdiff_subset)
  have dx : Disjoint (X \ M) (Q M) :=
    disjoint_left.mpr fun _ hx hy => h.right _ (mem_filter.mp hy).1 (mem_sdiff.mp hx).1
  have sz : ((X \ M) ∪ Q M).card ≤ Sᶜ.card := by
    apply card_le_card_of_injOn f _ h.inj.injOn
    intro i hi
    apply mem_compl.mpr
    rcases mem_union.mp hi with x|x
    · exact h.outside _ (mem_sdiff.mp x).1 (mem_sdiff.mp x).2
    exact (mem_filter.mp x).2
  have k := card_le_card sub
  rw [card_union_of_disjoint di] at k
  rw [card_union_of_disjoint dx] at sz
  change M.card ≤ A.card + (Q (M \ A)).card at a
  change M.card ≤ (M \ A).card + (Q A).card at b
  have := card_sdiff_add_card_eq_card s
  have := card_sdiff_add_card_eq_card h.sub
  have := h.size
  omega

end Optimal

/-- In a tree, a vertex outside M and its neighbors has at most one
neighbor in this connected set. -/
theorem Linked.outside (link : Linked T M) (ht : T.IsTree) {x : U}
    (hm : x ∉ M) (ho : x ∉ live T M) :
    deg T (live T M) x ≤ 1 := by
  obtain ⟨P,p⟩ := pieces T (M ∪ live T M)
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,ei⟩ := mem_nb.mp hi
  obtain ⟨hj,ej⟩ := mem_nb.mp hj
  have iv : i ∈ M ∪ live T M := mem_union_right _ hi
  rw [← p.cover,mem_biUnion] at iv
  obtain ⟨K,hk,im⟩ := iv
  change i ∈ K at im
  obtain ⟨r,hr,er⟩ := mem_live.mp hi
  have rk := p.closed K hk i im r (mem_union_left _ hr) er.symm
  have sub : M ⊆ K := by
    intro t ht'
    by_contra tk
    obtain ⟨a,ha,b,hb,y,ay,by'⟩ := link (M ∩ K) inter_subset_left
      ⟨r,mem_inter.mpr ⟨hr,rk⟩⟩
      ⟨t,mem_sdiff.mpr ⟨ht',fun e => tk (mem_inter.mp e).2⟩⟩
    have ym := mem_live.mpr ⟨a,(mem_inter.mp ha).1,ay⟩
    have yk := p.closed K hk a (mem_inter.mp ha).2 y (mem_union_right _ ym) ay
    exact (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,
      p.closed K hk y yk b (mem_union_left _ (mem_sdiff.mp hb).1) by'.symm⟩)
  obtain ⟨l,hl,el⟩ := mem_live.mp hj
  have jk := p.closed K hk l (sub hl) j (mem_union_right _ hj) el
  have xo : x ∉ K := fun h => (mem_union.mp (p.sub hk h)).elim hm ho
  exact card_le_one.mp (piece_outside ht p hk xo)
    _ (mem_nb.mpr ⟨im,ei⟩) _ (mem_nb.mpr ⟨jk,ej⟩)

end Unbalanced
end TreeCycle
