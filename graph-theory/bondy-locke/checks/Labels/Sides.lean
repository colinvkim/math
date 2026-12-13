import Labels.Walls

/-! Auxiliary cuts and trimmed linkages on one side of an essential edge. -/

open Finset
namespace BondyLocke.Link
variable {α : Type*} [DecidableEq α]
variable {V A B L R C D W : Finset α} {E G : Finset (α × α)} {u : α} {k : ℕ}

def boundary (V L R : Finset α) (u : α) : Finset α := insert u (V \ (L ∪ R))

theorem boundary_away (h : Wall E A B L R) (hu : u ∈ L) :
    ∀ x ∈ boundary V L R u, x ∉ R := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hm
  · exact h.separate _ hu
  exact fun hr => (mem_sdiff.mp hm).2 (mem_union_right _ hr)

theorem project_cover
    (hc : Wall E A (boundary V L R u) C D)
    (hs : W ⊆ V) (hcover : W \ R ⊆ C ∪ D) :
    W ⊆ (C ∩ L) ∪ (D ∪ R) := by
  intro x hx
  by_cases hr : x ∈ R
  · exact mem_union_right _ (mem_union_right _ hr)
  rcases mem_union.mp (hcover (mem_sdiff.mpr ⟨hx, hr⟩)) with h1 | h1
  · have hl : x ∈ L := by
      by_contra h0
      have hmiss : x ∉ L ∪ R := by simp [h0, hr]
      exact hc.right x (mem_insert_of_mem (mem_sdiff.mpr ⟨hs hx, hmiss⟩)) h1
    exact mem_union_left _ (mem_inter.mpr ⟨h1, hl⟩)
  exact mem_union_right _ (mem_union_left _ h1)

theorem project_wall (h : Wall E A B L R)
    (hc : Wall E A (boundary V L R u) C D) :
    Wall E A (boundary V L R u) (C ∩ L) (D ∪ R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hy
    rcases mem_inter.mp hx with ⟨hC, hL⟩
    exact (mem_union.mp hy).elim (hc.separate x hC) (h.separate x hL)
  · intro x hx hy
    exact (mem_union.mp hy).elim (hc.left x hx) (h.left x hx)
  · intro x hx hz
    exact hc.right x hx (mem_inter.mp hz).1
  intro x hx y hy hxy
  rcases mem_inter.mp hx with ⟨hC, hL⟩
  exact (mem_union.mp hy).elim (fun hd => hc.stop x hC y hd hxy)
    (fun hr => h.stop x hL y hr hxy)

/-- An original cut lower bound survives on the first side of the edge.
The only edges of G missing from E that touch L must touch it at u. -/
theorem project_required (h : Wall E A B L R) (hR : R ⊆ V)
    (hreq : Required V G A B k)
    (safe : ∀ x ∈ L, x ≠ u → ∀ y, Adj G x y → Adj E x y) :
    Required V E A (boundary V L R u) k := by
  intro C D hc hd hw
  have hp := project_wall h hw
  have hwall : Wall G A B (C ∩ L) (D ∪ R) := by
    refine ⟨hp.separate, hp.left, fun x hx hz => h.right _ hx (mem_inter.mp hz).2, ?_⟩
    intro x hx y hy hxy
    have hne : x ≠ u := by
      rintro rfl
      exact hw.right _ (mem_insert_self _ _) (mem_inter.mp hx).1
    exact hp.stop x hx y hy (safe x (mem_inter.mp hx).2 hne y hxy)
  have hcap := hreq _ _ (inter_subset_left.trans hc) (union_subset hd hR) hwall
  apply hcap.trans
  apply card_le_card
  intro x hx
  obtain ⟨hv, hm⟩ := mem_sdiff.mp hx
  apply mem_sdiff.mpr
  refine ⟨hv, ?_⟩
  intro hx'
  have hsub : ({x} : Finset α) ⊆ V := singleton_subset_iff.mpr hv
  have hcov : ({x} : Finset α) \ R ⊆ C ∪ D :=
    sdiff_subset.trans (singleton_subset_iff.mpr hx')
  exact hm (project_cover hw hsub hcov (mem_singleton_self x))

theorem project_route (h : Wall E A B L R) (hs : W ⊆ V)
    (hp : Route E A (boundary V L R u) W) :
    Route E A (boundary V L R u) (W \ R) := by
  intro C D hco hw
  exact hp _ _ (project_cover hw hs hco) (project_wall h hw)

structure Side (V : Finset α) (E : Finset (α × α)) (A L I : Finset α)
    (P : α → Finset α) : Prop where
  apart : Separated I P
  inside : ∀ i ∈ I, P i ⊆ V
  paths : ∀ i ∈ I, Route E A {i} (P i)
  ends : ∀ i ∈ I, ∀ x ∈ P i, x ∈ L ∨ x = i

theorem project_side (h : Wall E A B L R) (hu : u ∈ L)
    (hp : Packing V E A (boundary V L R u) k) (hgap : (V \ (L ∪ R)).card < k) :
    (boundary V L R u).card = k ∧ ∃ P, Side V E A L (boundary V L R u) P := by
  letI : Nonempty α := ⟨u⟩
  have hbound : (boundary V L R u).card ≤ k := by
    have hout : u ∉ V \ (L ∪ R) := by simp [hu]
    rw [boundary, card_insert_of_notMem hout]
    omega
  have hp'' : Packing (V \ R) E A (boundary V L R u) k := by
    obtain ⟨I, F, hi, hf, hroute⟩ := hp
    refine ⟨I, fun i => F i \ R, hi, ?_, ?_⟩
    · intro i hi j hj x hx hx'
      exact hf i hi j hj x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx').1
    intro i hi
    exact ⟨fun _ hx => mem_sdiff.mpr
        ⟨(hroute i hi).1 (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩,
      project_route h (hroute i hi).1 (hroute i hi).2⟩
  obtain ⟨hk, P, hsep, hP⟩ := hp''.indexed hbound
  refine ⟨hk, P, hsep, fun i hi => (hP i hi).1.trans sdiff_subset,
    fun i hi => (hP i hi).2.1, ?_⟩
  intro i hi x hx
  by_cases hl : x ∈ L
  · exact Or.inl hl
  right
  apply (hP i hi).2.2 x hx
  obtain ⟨hv, hr⟩ := mem_sdiff.mp ((hP i hi).1 hx)
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨hv, by simp [hl, hr]⟩)

end BondyLocke.Link
