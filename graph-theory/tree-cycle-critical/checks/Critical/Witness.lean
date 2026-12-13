import Critical.Rigidity

/-! Two critical colorings in the long regime. A single blue bridge
gives a second witness. For a star we use a single red edge instead. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.no_tree_across TreeCycle.no_long_within TreeCycle.same_side from TreeCycle.Lower

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m k : ℕ}

variable {U : Type} {T : SimpleGraph U}

/-- Red is the complement of the displayed graph. -/
def Avoids (T : SimpleGraph U) (m : ℕ) (B : SimpleGraph V) : Prop :=
  ¬Nonempty (T.Copy Bᶜ) ∧ ¬Nonempty ((cycleGraph m).Copy B)

def UniqueOn (T : SimpleGraph U) (m N : ℕ) : Prop :=
  ∀ B D : SimpleGraph (Fin N), Avoids T m B → Avoids T m D → Nonempty (B ≃g D)

private lemma distinct_of_lt [Fintype V] {B D : SimpleGraph V} (hl : B < D) :
    ¬ Nonempty (B ≃g D) := by
  rintro ⟨f⟩
  have he := eq_of_subset_of_card_le (edgeFinset_mono hl.le) f.card_edgeFinset_eq.ge
  exact hl.ne (edgeFinset_inj.mp he)

private lemma same_of_walk {A : Finset V} (p : (across A)ᶜ.Walk x y) :
    x ∈ A ↔ y ∈ A := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (TreeCycle.same_side h).trans ih

private lemma bridge_cycle {A : Finset V} (hx : x ∈ A) (hy : y ∉ A)
    (hf : ¬HasCycle (across A)ᶜ m) : ¬HasCycle ((across A)ᶜ ⊔ edge x y) m := by
  let B := (across A)ᶜ ⊔ edge x y
  have hn : x ≠ y := fun h => hy (h ▸ hx)
  have hbr : B.IsBridge s(x,y) := by
    rw [isBridge_iff]
    refine ⟨Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hn⟩),?_⟩
    intro hr
    have hs : B \ fromEdgeSet {s(x,y)} ≤ (across A)ᶜ := by
      intro a b hab
      have h := (sdiff_adj _ _ _ _).mp hab
      exact Or.resolve_right h.1 h.2
    obtain ⟨p⟩ := hr.mono hs
    exact hy ((same_of_walk p).mp hx)
  rintro ⟨v,p,hp,hl⟩
  have hnone := (isBridge_iff_adj_and_forall_cycle_notMem.mp hbr).2 p hp
  have sub (e) (he : e ∈ p.edges) : e ∈ (across A)ᶜ.edgeSet := by
    have ha := p.edges_subset_edgeSet he
    rw [edgeSet_sup] at ha
    rcases ha with ha|ha
    · exact ha
    · rw [edge,edgeSet_fromEdgeSet] at ha
      exact (hnone ((Set.mem_singleton_iff.mp ha.1) ▸ he)).elim
  exact hf ⟨v,p.transfer _ sub,hp.transfer sub,(p.length_transfer sub).trans hl⟩

private lemma no_cycle_bigger [Fintype V] (h : Fintype.card V < m) :
    ¬ HasCycle G m := by
  rintro ⟨v,p,hp,hl⟩
  obtain ⟨C,hc,he⟩ := of_walk p hp
  have := C.toFinset.card_le_univ
  rw [hc.card] at this
  omega

private lemma no_tree_small [Fintype U] [Fintype G.edgeSet] (ht : T.IsTree)
    (hn : 3 ≤ Fintype.card U) (h : G.edgeFinset.card ≤ 1) : ¬ T.IsContained G := by
  rintro ⟨f⟩
  have hh := Fintype.card_le_of_embedding f.mapEdgeSet
  have h₁ := ht.card_edgeFinset
  rw [edgeFinset_card] at h h₁
  omega

/-- In the long regime the critical graph is not unique for any tree
with at least three vertices. -/
theorem two_witnesses [Fintype U] [DecidableEq U] {X : Finset U} {N : ℕ}
    (ht : T.IsTree) (hn : 3 ≤ Fintype.card U) (hs : Side T X)
    (hx : X.card ≤ Xᶜ.card) (hm : 3 ≤ m) (htie : 2 * Fintype.card U ≤ m + X.card)
    (hN : N + 2 = m + X.card) : ¬ UniqueOn T m N := by
  intro hu
  have hp := hs.pos ht (by omega)
  have hc := card_compl_add_card X
  by_cases ha : X.card = 1
  · have hsize : Fintype.card (Fin N) < m := by simp; omega
    have huN : 1 < (univ : Finset (Fin N)).card := by simp; omega
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (univ : Finset (Fin N)).card by omega)
    obtain ⟨y,_,hne⟩ := exists_mem_ne huN x
    have he : (edge x y).edgeFinset.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ga b gb
      simp only [mem_edgeFinset,edge,edgeSet_fromEdgeSet]
        at ga gb
      exact (Set.mem_singleton_iff.mp ga.1).trans (Set.mem_singleton_iff.mp gb.1).symm
    have hlt : (edge x y)ᶜ < ⊤ := by
      apply lt_of_le_of_ne le_top
      intro eq
      have adj : (edge x y)ᶜ.Adj x y := by rw [eq]; exact hne.symm
      exact ((compl_adj _ _ _).mp adj).2 ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne.symm⟩)
    apply distinct_of_lt hlt
    apply hu
    · unfold Avoids
      rw [compl_compl,← cycle_iff_copy hm]
      exact ⟨no_tree_small ht hn he,no_cycle_bigger hsize⟩
    · unfold Avoids
      rw [compl_top,← cycle_iff_copy hm]
      exact ⟨no_tree_small ht hn (by apply card_le_one.mpr; simp),no_cycle_bigger hsize⟩
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin N))) (n := X.card-1) (by simp; omega)
  have he := card_compl_add_card A
  rw [Fintype.card_fin] at he
  obtain ⟨x,hxu⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hyu⟩ := card_pos.mp (show 0 < Aᶜ.card by omega)
  have hy := mem_compl.mp hyu
  have hr := TreeCycle.no_tree_across ht hs (A := A) (by omega) (by omega)
  have hb := TreeCycle.no_long_within (m := m) (A := A) (by omega) (by omega)
  have hlt : (across A)ᶜ < (across A)ᶜ ⊔ edge x y := by
    apply lt_of_le_of_ne le_sup_left
    intro heq
    have hn : x ≠ y := fun h => hy (h ▸ hxu)
    have adj : (across A)ᶜ.Adj x y := by
      rw [heq]
      exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hn⟩)
    exact hy ((TreeCycle.same_side adj).mp hxu)
  apply distinct_of_lt hlt
  apply hu
  · unfold Avoids
    rw [compl_compl,← cycle_iff_copy hm]
    exact ⟨hr,hb⟩
  · unfold Avoids
    rw [← cycle_iff_copy hm]
    refine ⟨fun h => hr (IsContained.mono_right h ?_),bridge_cycle hxu hy hb⟩
    have hh := compl_le_compl hlt.le
    rwa [compl_compl] at hh

end TreeCycle
