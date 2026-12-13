import Unbalanced.Connected

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {M Q R W : Finset U} {A B : Finset U} {f : U → V}

/-- Vertices of the larger class that branch after D is removed. -/
def forks (T : SimpleGraph U) (X D : Finset U) :=
  (Dᶜ \ X).filter fun j => 2 ≤ deg T Dᶜ j

lemma mem_forks {D : Finset U} {j : U} :
    j ∈ forks T X D ↔ j ∉ D ∧ j ∉ X ∧ 2 ≤ deg T Dᶜ j := by
  simp only [forks,mem_filter,mem_sdiff,mem_compl,and_assoc]

lemma forks_support {D : Finset U} : forks T X D ⊆ support T D := by
  intro j hj
  obtain ⟨hd,_,n⟩ := mem_forks.mp hj
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < deg T Dᶜ j by omega)
  exact mem_support.mpr ⟨hd,i,mem_compl.mp (mem_nb.mp hi).1,(mem_nb.mp hi).2⟩

/-- A smaller forbidden list. All components are stars centered in
X, except possibly the component of one marked vertex on the other
side. In that component all vertices have distance at most two
from the marked vertex. The exterior pattern is a star forest
centered in the larger class. -/
def Focused (T : SimpleGraph U) (G : SimpleGraph V) (S : Finset V) (X : Finset U) : Prop :=
  ∃ D : Finset U, D.Nonempty ∧ Linked T (X \ D) ∧ (D \ X ⊆ live T (X \ D)) ∧
    (∀ x ∈ X, x ∈ D → deg T D x ≤ 1) ∧ (forks T X D).card ≤ 1 ∧
    ∃ f : U → V, Set.InjOn f D ∧ (∀ i ∈ D, f i ∉ S) ∧
      (∀ i ∈ D, ∀ j ∈ D, T.Adj i j → Gᶜ.Adj (f i) (f j)) ∧
    ∃ g : U → V, Set.InjOn g (support T D) ∧ (∀ i ∈ support T D, g i ∈ S) ∧
      (∀ j ∈ forks T X D, ∃ v ∉ S, G.Adj v (g j)) ∧
      (∀ i ∈ support T D, ∀ j ∈ D, T.Adj i j → ¬ G.Adj (g i) (f j)) ∧
      ∀ i ∈ support T D, ∀ j ∈ support T D, T.Adj i j → Gᶜ.Adj (g i) (g j)

omit [Fintype V] [DecidableEq V] in
lemma Focused.pattern (h : Focused T G S X) : Pattern T G S := by
  obtain ⟨D,d,_,_,_,_,f,fi,fo,fe,g,gi,go,_,ge,gg⟩ := h
  exact ⟨D,d,f,fi,fo,fe,g,gi,go,ge,gg⟩

/-- A red copy can be chosen with at most one branching vertex of
the larger class left inside S. If present it uses a contact label. -/
theorem focused_of_copy (ht : T.IsTree) (hs : Side T X) (h : Separated G S)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (ha : X.card = Sᶜ.card+1)
    (hz : Sᶜ.Nonempty) (copy : T.IsContained Gᶜ) : Focused T G S X := by
  obtain ⟨M,f,p⟩ := optimum h hs hn ha hz copy
  let D := (X ∪ live T M).filter fun i => f i ∉ S
  have out (i) (hi : i ∈ D) := (mem_filter.mp hi).2
  have inside (i) (hi : i ∈ X ∪ live T M) (id : i ∉ D) : f i ∈ S :=
    by_contra fun e => id (mem_filter.mpr ⟨hi,e⟩)
  have eq : X \ D = M := by
    ext i
    rw [p.part,mem_sdiff]
    exact ⟨fun a => ⟨a.1,inside i (mem_union_left _ a.1) a.2⟩,
      fun a => ⟨a.1,fun b => out i b a.2⟩⟩
  have liveD : D \ X ⊆ live T M := by
    intro j hj
    obtain ⟨jd,jx⟩ := mem_sdiff.mp hj
    exact (mem_union.mp (mem_filter.mp jd).1).resolve_left jx
  have used (j) (hj : j ∈ support T D) : f j ∈ S := by
    obtain ⟨jd,i,id,e⟩ := mem_support.mp hj
    apply inside _ _ jd
    by_cases x : j ∈ X
    · exact mem_union_left _ x
    exact mem_union_right _ (mem_live.mpr ⟨i,eq ▸ (show i ∈ X \ D from
      mem_sdiff.mpr ⟨(hs e.symm).mpr x,id⟩),e.symm⟩)
  have proper : D.Nonempty := by
    obtain ⟨j,hj⟩ := p.out
    by_cases a : j ∈ X
    · exact ⟨j,mem_filter.mpr ⟨mem_union_left _ a,hj⟩⟩
    have hn' : 2 ≤ Fintype.card U := by
      have := X.card_le_univ
      have := card_pos.mpr hz
      omega
    obtain ⟨i,hi⟩ := card_pos.mp (hs.nonisolated ht hn' (mem_compl.mpr a))
    obtain ⟨ix,e⟩ := mem_nb.mp hi
    by_cases id : i ∈ D
    · exact ⟨i,id⟩
    have im : i ∈ M := by rw [← eq]; exact mem_sdiff.mpr ⟨ix,id⟩
    exact ⟨j,mem_filter.mpr ⟨mem_union_right _ (mem_live.mpr ⟨i,im,e.symm⟩),hj⟩⟩
  have cut (j) (hj : j ∈ forks T X D) : ∃ R F, Cut T S X M f j R F := by
    have sj := used _ (forks_support hj)
    obtain ⟨jd,jx,n⟩ := mem_forks.mp hj
    apply p.branch_cut ht sj
    refine n.trans (card_le_card ?_)
    intro i hi
    obtain ⟨id,e⟩ := mem_nb.mp hi
    rw [← eq]
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨(hs e.symm).mpr jx,mem_compl.mp id⟩,e⟩
  refine ⟨D,proper,eq.symm ▸ p.linked,(by rw [eq]; exact liveD),?_,?_,
    f,p.inj.injOn,out,fun i _ j _ => p.edge i j,f,p.inj.injOn,used,
    ?_,fun i _ j _ e => (compl_adj _ _ _ |>.mp (p.edge i j e)).2,fun i _ j _ => p.edge i j⟩
  · intro x hx xd
    have xm : x ∉ M := fun e => out x xd (p.inside _ e)
    have xo : x ∉ live T M := fun e => p.right _ e hx
    refine le_trans (card_le_card ?_) (p.linked.outside ht xm xo)
    intro j hj
    obtain ⟨jd,e⟩ := mem_nb.mp hj
    exact mem_nb.mpr ⟨liveD (mem_sdiff.mpr ⟨jd,(hs e).mp hx⟩),e⟩
  · apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨_,_,c⟩ := cut j hj
    obtain ⟨_,_,d⟩ := cut k hk
    exact p.unique_cut c (used _ (forks_support hj)) d (used _ (forks_support hk))
  intro j hj
  obtain ⟨_,_,c⟩ := cut j hj
  obtain ⟨v,hv⟩ := c.ne
  exact ⟨v,(c.free _ hv).1,p.trapped c (used _ (forks_support hj)) _ hv⟩

theorem pattern_iff_focused (ht : T.IsTree) (hs : Side T X) (h : Separated G S)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (ha : X.card = Sᶜ.card+1) :
    Pattern T G S ↔ Focused T G S X := by
  refine ⟨fun hp => ?_,Focused.pattern⟩
  have hz : Sᶜ.Nonempty := by
    obtain ⟨D,⟨i,hi⟩,f,_,fo,_⟩ := hp
    exact ⟨f i,mem_compl.mpr (fo i hi)⟩
  exact focused_of_copy ht hs h hn ha hz (copy_of_pattern h hn hp)

theorem large_iff (ht : T.IsTree) (hs : Side T X)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (ha : X.card = Sᶜ.card+1) :
    Large T G S Xᶜ.card ↔
      (∀ v ∈ S, deg Gᶜ S v < Xᶜ.card) ∧ Separated G S ∧ ¬ Focused T G S X := by
  refine ⟨fun ⟨hd,sep,hp⟩ => ⟨hd,sep,fun e => hp e.pattern⟩,?_⟩
  exact fun ⟨hd,sep,hp⟩ => ⟨hd,sep,fun e => hp ((pattern_iff_focused ht hs sep hn ha).mp e)⟩

end Unbalanced
end TreeCycle
