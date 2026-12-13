import Labels.Sides

/-!
Vertex Menger by induction on the number of edges. Deleting an essential
edge exposes a separator with fewer than k vertices. Each side links to
this separator together with its own end of that edge.
-/

open Finset
namespace BondyLocke.Link
variable {α : Type*} [DecidableEq α]
variable {V A B L R W Z : Finset α} {E G : Finset (α × α)} {u v : α} {k : ℕ}

theorem Route.join (hW : Route E A {u} W) (hZ : Route E B {v} Z)
    (hsub : E ⊆ G) (link : u = v ∨ Adj G u v) : Route G A B (W ∪ Z) := by
  intro L R hcov hw
  have hstop : Wall E A B L R :=
    ⟨hw.separate, hw.left, hw.right, fun x hx y hy hxy =>
      hw.stop x hx y hy (Or.imp (fun h => hsub h) (fun h => hsub h) hxy)⟩
  have hl : u ∈ L := by
    by_contra hu
    exact hW L R (subset_union_left.trans hcov)
      ⟨hw.separate, hw.left, by simpa, hstop.stop⟩
  have hr : v ∈ R := by
    by_contra hv
    exact hZ.symm L R (subset_union_right.trans hcov)
      ⟨hw.separate, by simpa, hw.right, hstop.stop⟩
  exact link.elim (fun he => hw.separate u hl (he.symm ▸ hr)) (hw.stop u hl v hr)

theorem splice (h : Wall E A B L R) (hu : u ∈ L) (hv : v ∈ R)
    (hsub : E ⊆ G) (hedge : Adj G u v) (hgap : (V \ (L ∪ R)).card < k)
    (p : Packing V E A (boundary V L R u) k)
    (q : Packing V E B (boundary V R L v) k) : Packing V G A B k := by
  obtain ⟨hk, P, hp⟩ := project_side h hu p hgap
  obtain ⟨_, Q, hq⟩ := project_side h.symm hv q (by rwa [union_comm])
  let I := boundary V L R u
  let J := boundary V R L v
  let f := fun i => if i = u then v else i
  have left : ∀ i ∈ I, i ∉ R := boundary_away h hu
  have right : ∀ i ∈ J, i ∉ L := boundary_away h.symm hv
  have hf : ∀ i ∈ I, f i ∈ J := by
    intro i hi
    by_cases hiu : i = u
    · simp [f, hiu, J, boundary]
    have hi' := (mem_insert.mp hi).resolve_left hiu
    rw [union_comm] at hi'
    exact (show f i = i from if_neg hiu).symm ▸ (mem_insert_of_mem hi')
  have hinj : ∀ i ∈ I, ∀ j ∈ I, f i = f j → i = j := by
    intro i hi j hj he
    have hvi : i ≠ v := fun h' => left i hi (h'.symm ▸ hv)
    have hvj : j ≠ v := fun h' => left j hj (h'.symm ▸ hv)
    unfold f at he
    split_ifs at he <;> grind
  have cross : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ P i, x ∈ Q (f j) → i = j := by
    intro i hi j hj x hx hz
    rcases hp.ends i hi x hx with hl | hi'
    · rcases hq.ends _ (hf j hj) x hz with hr | hj'
      · exact (h.separate _ hl hr).elim
      · exact (right _ (hf j hj) (hj' ▸ hl)).elim
    rcases hq.ends _ (hf j hj) x hz with hr | hj'
    · exact (left i hi (hi' ▸ hr)).elim
    have hju : j ≠ u := by
      intro hj0
      have he : i = v := hi'.symm.trans (hj'.trans (if_pos hj0))
      exact left i hi (he.symm ▸ hv)
    exact hi'.symm.trans (hj'.trans (if_neg hju))
  refine ⟨I, fun i => P i ∪ Q (f i), hk, ?_, ?_⟩
  · intro i hi j hj x hx hx'
    rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hx' with h2 | h2
    · exact hp.apart i hi j hj x h1 h2
    · exact cross i hi j hj x h1 h2
    · exact (cross j hj i hi x h2 h1).symm
    exact hinj i hi j hj (hq.apart _ (hf i hi) _ (hf j hj) x h1 h2)
  intro i hi
  refine ⟨union_subset (hp.inside i hi) (hq.inside _ (hf i hi)),
    (hp.paths i hi).join (hq.paths _ (hf i hi)) hsub ?_⟩
  by_cases h0 : i = u
  · exact Or.inr (by simpa [f, h0] using hedge)
  exact Or.inl (by simp [f, h0])

theorem Packing.empty (h : Required V ∅ A B k) : Packing V ∅ A B k := by
  let L := V \ B
  let R := (V ∩ B) \ A
  have hw : Wall ∅ A B L R := by
    constructor
    · intro z hz hr
      exact (mem_sdiff.mp hz).2 (mem_inter.mp (mem_sdiff.mp hr).1).2
    · exact fun z hz hr => (mem_sdiff.mp hr).2 hz
    · exact fun z hz hl => (mem_sdiff.mp hl).2 hz
    · simp [Adj]
  obtain ⟨I, hsub, hk⟩ := exists_subset_card_eq
    (h _ _ sdiff_subset (sdiff_subset.trans inter_subset_left) hw)
  refine ⟨I, fun i => {i}, hk, ?_, ?_⟩
  · intro i hi j hj x hx hx'
    exact (mem_singleton.mp hx).symm.trans (mem_singleton.mp hx')
  intro i hi
  obtain ⟨hm, ho⟩ := mem_sdiff.mp (hsub hi)
  have hb : i ∈ B := by
    by_contra h'
    exact ho (mem_union_left _ (mem_sdiff.mpr ⟨hm, h'⟩))
  have ha : i ∈ A := by
    by_contra h'
    exact ho (mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hm, hb⟩, h'⟩))
  refine ⟨singleton_subset_iff.mpr hm, ?_⟩
  intro C D hcov hwall
  exact (mem_union.mp (singleton_subset_iff.mp hcov)).elim
    (hwall.right i hb) (hwall.left i ha)

/-- Directed edge records are used symmetrically, orientation is immaterial. -/
theorem menger_cut (h : Required V E A B k) : Packing V E A B k := by
  induction E using Finset.induction_on generalizing A B with
  | empty => exact Packing.empty h
  | @insert e E _ ih =>
    by_cases h' : Required V E A B k
    · exact (ih h').mono (subset_insert _ _)
    unfold Required at h'
    push Not at h'
    obtain ⟨L, R, hL, hR, hw, hgap⟩ := h'
    have ex : ∃ u ∈ L, ∃ v ∈ R, Adj (insert e E) u v := by
      by_contra! hn
      exact hgap.not_ge (h L R hL hR ⟨hw.separate, hw.left, hw.right, hn⟩)
    obtain ⟨u, hu, v, hv, hed⟩ := ex
    have absent := hw.stop u hu v hv
    have orient : (u, v) = e ∨ (v, u) = e := by
      unfold Adj at hed absent
      simp only [mem_insert] at hed
      grind
    have hremove : ∀ a b, Adj (insert e E) a b → Adj E a b ∨
        (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      intro a b hab
      unfold Adj at hab ⊢
      rcases orient with h1 | h1 <;> rw [← h1] at hab <;>
        simp only [mem_insert, Prod.mk.injEq] at hab <;> grind
    have hl : Required V E A (boundary V L R u) k := by
      apply project_required hw hR h
      intro x hx hne y hy
      rcases hremove x y hy with ht | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ht
      · exact (hne rfl).elim
      · exact (hw.separate _ hx hv).elim
    have hr : Required V E B (boundary V R L v) k := by
      apply project_required hw.symm hL h.symm
      intro x hx hne y hy
      rcases hremove x y hy with ht | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ht
      · exact (hw.separate _ hu hx).elim
      · exact (hne rfl).elim
    exact splice hw hu hv (subset_insert _ _) hed hgap (ih hl) (ih hr)

end BondyLocke.Link
