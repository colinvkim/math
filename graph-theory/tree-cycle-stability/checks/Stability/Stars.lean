import Stability.Extension

/-! A star forest embeds whenever small deletions always leave a large star. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle.Stability
open TreeCycle.Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X D : Finset U} {S Z : Finset V} {C : List V}
variable {m k r : ℕ}

open private TreeCycle.Unbalanced.one_star from Unbalanced.Packing

/-- A disjoint union of stars of degree at most r, with isolates allowed.
An edge cannot have two ends of degree at least two. -/
def Stars (R : SimpleGraph U) (W : Finset U) (r : ℕ) : Prop :=
  (∀ i ∈ W, deg R W i ≤ r) ∧
    ∀ i ∈ W, ∀ j ∈ W, R.Adj i j → deg R W i ≤ 1 ∨ deg R W j ≤ 1

/-- The property that some independent deletion of size at most k
leaves such a forest. -/
def Reducible (T : SimpleGraph U) (k r : ℕ) : Prop :=
  ∃ D : Finset U, T.IsIndepSet (D : Set U) ∧ D.card ≤ k ∧ Stars T Dᶜ r

/-- Every deletion of fewer than t vertices leaves a star of size r+1. -/
def Robust (R : SimpleGraph V) (S : Finset V) (r t : ℕ) : Prop :=
  ∀ A ⊆ S, A.card < t → ∃ v ∈ S \ A, r ≤ deg R (S \ A) v

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem Stars.pull (host : Stars G S r) (map : Places T G D S) : Stars T D r := by
  obtain ⟨f,fi,fo,fe⟩ := map
  have hd (i) (hi : i ∈ D) : deg T D i ≤ deg G S (f i) := by
    refine card_le_card_of_injOn f ?_ (fi.mono (show (nb T D i : Set U) ⊆ D from nb_sub T D i))
    intro j hj
    obtain ⟨hj,e⟩ := mem_nb.mp hj
    exact mem_nb.mpr ⟨fo j hj,fe _ hi _ hj e⟩
  exact ⟨fun i hi => (hd i hi).trans (host.1 _ (fo i hi)),fun i hi j hj e =>
    (host.2 _ (fo i hi) _ (fo j hj) (fe _ hi _ hj e)).imp
      (hd i hi).trans (hd j hj).trans⟩

omit [Fintype V] in
theorem Robust.remove {t : ℕ} (h : Robust G S r t) (hz : Z ⊆ S) :
    Robust G (S \ Z) r (t - Z.card) := by
  intro A ha hc
  have sub : A ∪ Z ⊆ S := union_subset (ha.trans sdiff_subset) hz
  have bound := card_union_le A Z
  obtain ⟨v,hv,hd⟩ := h _ sub (by omega)
  have eq : S \ (A ∪ Z) = (S \ Z) \ A := by ext; simp; tauto
  rw [eq] at hv hd
  exact ⟨v,hv,hd⟩

omit [Fintype U] [DecidableEq U] in
theorem Stars.shrink {E : Finset U} (h : Stars T D r) (sub : E ⊆ D) : Stars T E r := by
  exact ⟨fun i hi => (deg_mono T i sub).trans (h.1 _ (sub hi)),fun i hi j hj e =>
    (h.2 _ (sub hi) _ (sub hj) e).imp (deg_mono T i sub).trans (deg_mono T j sub).trans⟩

omit [Fintype U] in
private lemma component (h : Stars T D r) (ne : D.Nonempty) :
    ∃ x ∈ D, ∀ i ∈ closed T D x, ∀ j ∈ D, T.Adj i j → i = x ∨ j = x := by
  obtain ⟨x,hx,hd⟩ := exists_max_image D (deg T D) ne
  refine ⟨x,hx,?_⟩
  intro i hi j hj e
  rcases mem_closed.mp hi with he|⟨hi,he⟩
  · exact Or.inl he
  have hl : deg T D i ≤ 1 := (h.2 _ hx _ hi he).elim ((hd _ hi).trans) id
  exact Or.inr (card_le_one.mp hl _ (mem_nb.mpr ⟨hj,e⟩) _ (mem_nb.mpr ⟨hx,he.symm⟩))

omit [Fintype U] [Fintype V] in
/-- This embedding uses only the exact number of vertices in the forest. -/
theorem Stars.place (h : Stars T D r) (b : Robust G S r D.card) (v₀ : V) :
    Places T G D S := by
  induction D using Finset.strongInductionOn generalizing S with
  | _ D ih =>
    by_cases ne : D.Nonempty
    · obtain ⟨x,hx,conn⟩ := component h ne
      have hb := b ∅ (empty_subset S) (by simpa using card_pos.mpr ne)
      rw [sdiff_empty] at hb
      obtain ⟨v,hv,hd⟩ := hb
      obtain ⟨f,fi,fo,fe⟩ := TreeCycle.Unbalanced.one_star ((h.1 x hx).trans hd)
      let L := closed T D x
      have hxL : x ∈ L := mem_insert_self _ _
      have sub : L ⊆ D := closed_sub hx
      have edge (i) (hi : i ∈ L) (j) (hj : j ∈ D) (e : T.Adj i j) :
          j ∈ L ∧ G.Adj (f i) (f j) := by
        rcases conn i hi j hj e with rfl|rfl
        · exact ⟨mem_closed.mpr (Or.inr ⟨hj,e⟩),fe _ (mem_nb.mpr ⟨hj,e⟩)⟩
        exact ⟨hxL,(fe _ (mem_nb.mpr ⟨sub hi,e.symm⟩)).symm⟩
      let B := L.image f
      have mem (i) (hi : i ∈ L) : f i ∈ B := mem_image_of_mem _ hi
      have sb : B ⊆ S := by
        intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact closed_sub hv (fo i hi)
      have hr : Robust G (S \ B) r (D \ L).card := by
        rw [card_sdiff_of_subset sub,← show B.card = L.card from card_image_of_injOn fi]
        exact b.remove sb
      have less : D \ L ⊂ D := ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh hx)).2 hxL⟩
      obtain ⟨g,gi,go,ge⟩ := ih _ less (h.shrink sdiff_subset) hr
      let p (i : U) := if i ∈ L then f i else g i
      have other (i) (hi : i ∈ D) (hn : i ∉ L) := mem_sdiff.mp (go i (mem_sdiff.mpr ⟨hi,hn⟩))
      refine ⟨p,?_,?_,?_⟩
      · intro i hi j hj eq
        by_cases a : i ∈ L <;> by_cases c : j ∈ L <;> simp only [p,a,c,if_pos,ite_false] at eq
        · exact fi a c eq
        · exact ((other j hj c).2 (eq ▸ mem _ a)).elim
        · exact ((other i hi a).2 (eq.symm ▸ mem _ c)).elim
        exact gi (mem_sdiff.mpr ⟨hi,a⟩) (mem_sdiff.mpr ⟨hj,c⟩) eq
      · intro i hi
        by_cases a : i ∈ L
        · exact (show p i = f i from if_pos a).symm ▸ sb (mem i a)
        exact (show p i = g i from if_neg a).symm ▸ (other i hi a).1
      intro i hi j hj e
      by_cases a : i ∈ L
      · obtain ⟨c,hc⟩ := edge i a j hj e
        simpa only [p,a,c,if_pos] using hc
      have c : j ∉ L := fun hj' => a (edge j hj' i hi e.symm).1
      simp only [p,if_neg a,if_neg c]
      exact ge _ (mem_sdiff.mpr ⟨hi,a⟩) _ (mem_sdiff.mpr ⟨hj,c⟩) e
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun _ => v₀,by simp,by simp,by simp⟩

end TreeCycle.Stability
