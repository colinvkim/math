import Unbalanced.Exchange

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {M Q R W : Finset U} {A B : Finset U} {f : U → V}
variable {F H : Finset V} {i j y w : U}

/-- A nonempty set R of small-side vertices with enough exterior
positions. At most one edge to a surviving live vertex needs attention.
If present, its endpoint on the other side is y. -/
structure Cut (T : SimpleGraph U) (S : Finset V) (X M : Finset U) (f : U → V)
    (y : U) (R : Finset U) (F : Finset V) : Prop where
  sub : R ⊆ M
  pos : R.Nonempty
  free : Optimal.Free T S X M R f F
  size : R.card ≤ F.card
  focus : ∀ i ∈ R, ∀ j ∈ live T (M \ R), T.Adj i j → j = y
  single : ∀ i ∈ R, ∀ l ∈ R, T.Adj i y → T.Adj l y → i = l

omit [Fintype V] [DecidableEq V] in
lemma Cut.ne (c : Cut T S X M f y R F) : F.Nonempty :=
  card_pos.mp ((card_pos.mpr c.pos).trans_le c.size)

omit [Fintype V] [DecidableEq V] in
lemma Cut.widen {L : Finset U} (c : Cut T S X M f y R F) (s : R ⊆ L) :
    Optimal.Free T S X M L f F := by
  intro v hv
  obtain ⟨a,b⟩ := c.free v hv
  exact ⟨a,fun i hi => b i (union_subset_union Subset.rfl
    (live_mono T (sdiff_subset_sdiff Subset.rfl s)) hi)⟩

namespace Optimal

variable (h : Optimal T G S X M f)
include h

theorem trapped (c : Cut T S X M f y R F) (hy : f y ∈ S) :
    ∀ v ∈ F, G.Adj v (f y) := by
  obtain ⟨i,hi,bad⟩ := h.blocked c.sub c.pos c.free c.size
    (fun i hi j hj e => (c.focus _ hi _ hj e).symm ▸ hy) (by
      intro i hi l hl j hj e e'
      obtain rfl := c.focus i hi j hj e
      exact c.single i hi l hl e e')
  intro v hv
  obtain ⟨j,hj,e,edge⟩ := bad v hv
  exact c.focus _ hi _ hj e ▸ edge

/-- A simultaneous exchange defeats two different obstructions.
The removed branches may overlap. -/
theorem unique_cut (c : Cut T S X M f y R F) (hy : f y ∈ S)
    (d : Cut T S X M f w W H) (hw : f w ∈ S) : y = w := by
  by_contra ne
  have a := h.trapped c hy
  have b := h.trapped d hw
  have diff (v) (hv : v ∉ S) (e : G.Adj v (f y)) (e' : G.Adj v (f w)) : False :=
    ne (h.inj (card_le_one.mp (h.sep.one hv) _ (mem_nb.mpr ⟨hy,e⟩) _
      (mem_nb.mpr ⟨hw,e'⟩)))
  have dis : Disjoint F H := disjoint_left.mpr fun v hv hv' =>
    diff v (c.free v hv).1 (a v hv) (b v hv')
  have size : (R ∪ W).card ≤ (F ∪ H).card := by
    rw [card_union_of_disjoint dis]
    exact (card_union_le _ _).trans (Nat.add_le_add c.size d.size)
  have free : Free T S X M (R ∪ W) f (F ∪ H) := by
    intro v hv
    rcases mem_union.mp hv with e|e
    · exact c.widen subset_union_left v e
    · exact d.widen subset_union_right v e
  have first (i) (hi : i ∈ R) (j) (hj : j ∈ live T (M \ (R ∪ W)))
      (e : T.Adj i j) : j = y :=
    c.focus _ hi _ (live_mono T (sdiff_subset_sdiff Subset.rfl subset_union_left) hj) e
  have second (i) (hi : i ∈ W) (j) (hj : j ∈ live T (M \ (R ∪ W)))
      (e : T.Adj i j) : j = w :=
    d.focus _ hi _ (live_mono T (sdiff_subset_sdiff Subset.rfl subset_union_right) hj) e
  have into (i) (hi : i ∈ R ∪ W) (j) (hj : j ∈ live T (M \ (R ∪ W))) (e : T.Adj i j) :
      f j ∈ S := by
    rcases mem_union.mp hi with x|x
    · rwa [first i x j hj e]
    rwa [second i x j hj e]
  have one (i) (hi : i ∈ R ∪ W) (l) (hl : l ∈ R ∪ W) (j)
      (hj : j ∈ live T (M \ (R ∪ W))) (e : T.Adj i j) (e' : T.Adj l j) : i = l := by
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hl with v|v
    · obtain rfl := first i u j hj e
      exact c.single _ u _ v e e'
    · exact (ne ((first i u j hj e).symm.trans (second l v j hj e'))).elim
    · exact (ne ((first l v j hj e').symm.trans (second i u j hj e))).elim
    obtain rfl := second i u j hj e
    exact d.single _ u _ v e e'
  obtain ⟨i,hi,bad⟩ := h.blocked (union_subset c.sub d.sub)
    (c.pos.mono subset_union_left) free size into one
  rcases mem_union.mp hi with u|u
  · obtain ⟨v,hv⟩ := d.ne
    obtain ⟨j,hj,e,he⟩ := bad v (mem_union_right _ hv)
    exact diff _ (d.free v hv).1 (first i u j hj e ▸ he) (b v hv)
  obtain ⟨v,hv⟩ := c.ne
  obtain ⟨j,hj,e,he⟩ := bad v (mem_union_left _ hv)
  exact diff _ (c.free v hv).1 (a v hv) (second i u j hj e ▸ he)

end Optimal

end Unbalanced
end TreeCycle
