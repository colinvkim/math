import Critical.Matched

/-! Cutting an edge of a tree gives a side with just one internal edge.
For each vertex, the branches at its neighbors partition the other vertices. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.invariant from TreeCycle.Lower

noncomputable section
namespace TreeCycle

variable {U : Type} {T : SimpleGraph U} {X : Finset U} {x y u v : U}

/-- The component of x after cutting xy. -/
def near (T : SimpleGraph U) (x y v : U) : Prop :=
  (T.deleteEdges {s(x,y)}).Reachable x v

lemma near_self (T : SimpleGraph U) (x y : U) : near T x y x := Reachable.rfl

lemma near_other (ht : T.IsTree) (h : T.Adj x y) : ¬near T x y y :=
  (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.IsAcyclic h)).2

lemma near_step (hu : T.Adj u v) (he : s(u,v) ≠ s(x,y)) :
    near T x y u ↔ near T x y v := by
  have hh : (T.deleteEdges {s(x,y)}).Adj u v :=
    deleteEdges_adj.mpr ⟨hu,fun h => he (Set.mem_singleton_iff.mp h)⟩
  exact ⟨fun h => Reachable.trans h hh.reachable,fun h => Reachable.trans h hh.symm.reachable⟩

lemma near_flip (ht : T.IsTree) (h : T.Adj x y) (v : U) :
    near T x y v ↔ ¬near T y x v := by
  let P (v) := near T x y v ↔ ¬near T y x v
  have hx : P x := iff_of_true (near_self _ _ _) (near_other ht h.symm)
  have hy : P y := iff_of_false (near_other ht h) (not_not.mpr (near_self _ _ _))
  refine (TreeCycle.invariant ht.isConnected P ?_ x v).mp hx
  intro a b hab
  by_cases he : s(a,b) = s(x,y)
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iff_of_true hx hy
    · exact iff_of_true hy hx
  exact iff_congr (near_step hab he) (not_congr (near_step hab (by rwa [Sym2.eq_swap (a := y)])))

lemma near_sibling (h : T.Adj x y) {w : U} (hne : w ≠ y) : near T x w y :=
  (near_step (x := x) (y := w) h (by simp [Ne.symm hne,h.symm.ne])).mp (near_self _ _ _)

lemma unique_branch (ht : T.IsTree) (hx : v ≠ x) :
    ∃! y, T.Adj x y ∧ ¬near T x y v := by
  let P (v) := v = x ∨ ∃! y, T.Adj x y ∧ ¬near T x y v
  have at_neighbor (w) (hw : T.Adj x w) : P w := by
    refine Or.inr ⟨w,⟨hw,near_other ht hw⟩,?_⟩
    intro y hy
    by_contra hne
    exact hy.2 (near_sibling hw hne)
  have base : P x := Or.inl rfl
  have H : P v := by
    refine (TreeCycle.invariant ht.isConnected P ?_ x v).mp base
    intro a b hab
    by_cases ha : a = x
    · subst a
      exact iff_of_true base (at_neighbor b hab)
    by_cases hb : b = x
    · subst b
      exact iff_of_true (at_neighbor a hab.symm) base
    have eq (y) : near T x y a ↔ near T x y b :=
      near_step hab (by simp [ha,hb])
    simp only [P,ha,hb,eq]
  exact H.resolve_left hx

variable [Fintype U]

/-- Keep the class of x on its component and the class of y on the other. -/
def folded (T : SimpleGraph U) (X : Finset U) (x y : U) : Finset U :=
  univ.filter fun v => ((v ∈ X ↔ x ∈ X) ↔ near T x y v)

lemma mem_folded :
    v ∈ folded T X x y ↔ ((v ∈ X ↔ x ∈ X) ↔ near T x y v) := by
  simp [folded]

lemma folded_left (T : SimpleGraph U) (X : Finset U) (x y : U) : x ∈ folded T X x y :=
  mem_folded.mpr (iff_of_true Iff.rfl (near_self _ _ _))

lemma folded_swap (ht : T.IsTree) (hs : Side T X) (h : T.Adj x y) :
    folded T X x y = folded T X y x := by
  ext v
  rw [mem_folded,mem_folded,near_flip ht h,hs h]
  tauto

lemma folded_edge (hs : Side T X) (h : T.Adj u v) (he : s(u,v) ≠ s(x,y)) :
    u ∈ folded T X x y ↔ v ∉ folded T X x y := by
  rw [mem_folded,mem_folded,near_step h he,hs h]
  tauto

end TreeCycle
