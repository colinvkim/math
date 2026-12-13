import Unbalanced.Threshold

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {k : ℕ} {D : Finset U} {A : Finset V}

def closed (G : SimpleGraph V) (S : Finset V) (v : V) := insert v (nb G S v)

omit [Fintype V] in
lemma mem_closed {v w : V} : w ∈ closed G S v ↔ w = v ∨ w ∈ S ∧ G.Adj v w := by
  simp only [closed,mem_insert,mem_nb]

omit [Fintype V] in
lemma closed_sub {v : V} (hv : v ∈ S) : closed G S v ⊆ S :=
  insert_subset hv (nb_sub _ _ _)

omit [Fintype V] in
lemma closed_symm {v w : V} (hv : v ∈ S) (hw : w ∈ closed G S v) :
    v ∈ closed G S w := by
  rw [mem_closed] at hw ⊢
  exact hw.imp Eq.symm (fun e => ⟨hv,e.2.symm⟩)

omit [Fintype V] in
lemma closed_card (G : SimpleGraph V) (S : Finset V) (v : V) :
    (closed G S v).card = deg G S v + 1 :=
  card_insert_of_notMem (fun h => (mem_nb.mp h).2.ne rfl)

omit [Fintype U] [Fintype V] in
/-- Map one star into a prescribed closed neighborhood. -/
private lemma one_star {x : U} {v : V} (hd : deg T D x ≤ deg G S v) :
    ∃ p : U → V, Set.InjOn p (closed T D x) ∧
      (∀ i ∈ closed T D x, p i ∈ closed G S v) ∧
      ∀ j ∈ nb T D x, G.Adj (p x) (p j) := by
  let L := closed T D x
  obtain ⟨B,b,eq⟩ := exists_subset_card_eq hd
  have eq' : L.card = (insert v B).card := by
    unfold L
    rw [closed_card,card_insert_of_notMem (fun h => (mem_nb.mp (b h)).2.ne rfl),eq]
  obtain ⟨p,po,pi,ps⟩ := place_with (X := L) (L := {x}) (W := {v}) (A := insert v B)
    (singleton_subset_iff.mpr (mem_insert_self _ _))
    (singleton_subset_iff.mpr (mem_insert_self _ _)) eq' (by simp) v
  have atx : p x = v := mem_singleton.mp (ps x (mem_singleton_self _))
  refine ⟨p,pi,fun i hi => insert_subset_insert v b (po _ hi),?_⟩
  intro j hj
  have jl : j ∈ L := mem_insert_of_mem hj
  have ne : p j ≠ v := fun e => (mem_nb.mp hj).2.ne (pi (mem_insert_self _ _) jl
    (atx.trans e.symm))
  rw [atx]
  exact (mem_nb.mp (b ((mem_insert.mp (po _ jl)).resolve_left ne))).2

/-- Pack a prescribed star forest at pairwise disjoint neighborhoods
of unmarked vertices, then place all isolates. -/
theorem pack_stars (hs : Side T X) (sep : Separated G S)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (hf : Fits T G D Sᶜ) (x₀ : U)
    (hx : ∀ x ∈ X, x ∉ D → deg T Dᶜ x ≤ k) (hy : ∀ y ∉ X, y ∉ D → deg T Dᶜ y ≤ 1)
    (sz : (X \ D).card ≤ A.card)
    (hd : ∀ v ∈ A, k ≤ deg Gᶜ S v)
    (cl : ∀ v ∈ A, closed Gᶜ S v ⊆ clearSet G S Sᶜ)
    (di : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → Disjoint (closed Gᶜ S v) (closed Gᶜ S w)) :
    T.IsContained Gᶜ := by
  obtain ⟨f,fi,fo,fe⟩ := hf
  let M := X \ D
  obtain ⟨B,sb,eq⟩ := exists_subset_card_eq sz
  obtain ⟨u,uo,ui,_⟩ := place_with (L := M) (X := M) (W := B) (A := B)
    Subset.rfl Subset.rfl eq.symm eq.ge (f x₀)
  have ua (x) (h : x ∈ M) := sb (uo x h)
  have choose_star (x : ↥M) := one_star ((hx x.val (mem_sdiff.mp x.property).1
    (mem_sdiff.mp x.property).2).trans (hd _ (ua _ x.property)))
  choose p pi po pe using choose_star
  let J := support T D
  have cover (j : ↥J) : ∃ x : ↥M, j.val ∈ closed T Dᶜ x.val := by
    obtain ⟨jd,i,id,e⟩ := mem_support.mp j.property
    by_cases h : j.val ∈ X
    · exact ⟨⟨_,mem_sdiff.mpr ⟨h,jd⟩⟩,mem_insert_self _ _⟩
    exact ⟨⟨i,mem_sdiff.mpr ⟨(hs e.symm).mpr h,id⟩⟩,
      mem_closed.mpr (Or.inr ⟨mem_compl.mpr jd,e.symm⟩)⟩
  choose a ha using cover
  have uniq (j : ↥J) (x : ↥M) (h : j.val ∈ closed T Dᶜ x.val) : a j = x := by
    have hx (r : ↥M) := (mem_sdiff.mp r.property).1
    have hn (r : ↥M) : r.val ∈ Dᶜ := mem_compl.mpr (mem_sdiff.mp r.property).2
    apply Subtype.ext
    rcases mem_closed.mp (ha j) with e|⟨_,e⟩ <;> rcases mem_closed.mp h with d|⟨_,d⟩
    · exact e.symm.trans d
    · exact ((hs d).mp (hx x) (e.symm ▸ hx _)).elim
    · exact ((hs e).mp (hx _) (d.symm ▸ hx x)).elim
    exact card_le_one.mp (hy _ ((hs e).mp (hx _)) (mem_support.mp j.property).1) _
      (mem_nb.mpr ⟨hn _,e.symm⟩) _ (mem_nb.mpr ⟨hn _,d.symm⟩)
  let g (i : U) := if h : i ∈ J then p (a ⟨i,h⟩) i else f x₀
  have gp (j : ↥J) : g j.val = p (a j) j.val := dif_pos j.property
  have loc (j : ↥J) : g j.val ∈ closed Gᶜ S (u (a j).val) := by
    rw [gp]
    exact po _ _ (ha j)
  have good (i) (hi : i ∈ J) := mem_clear.mp (cl _ (ua _ (a ⟨i,hi⟩).property) (loc ⟨i,hi⟩))
  have gi (i j : ↥J) (e : g i.val = g j.val) : i.val = j.val := by
    have eq : a i = a j := by
      by_contra he
      have n : u (a i).val ≠ u (a j).val :=
        fun c => he (Subtype.ext (ui (a i).property (a j).property c))
      exact disjoint_left.mp (di _ (ua _ (a i).property) _ (ua _ (a j).property) n)
        (loc i) (e.symm ▸ loc j)
    rw [gp,gp,eq] at e
    exact pi (a j) (eq ▸ ha i) (ha j) e
  have edge (i j : ↥J) (ix : i.val ∈ X) (e : T.Adj i.val j.val) :
      Gᶜ.Adj (g i.val) (g j.val) := by
    let x : ↥M := ⟨_,mem_sdiff.mpr ⟨ix,(mem_support.mp i.property).1⟩⟩
    have nbj : j.val ∈ nb T Dᶜ x.val := mem_nb.mpr
      ⟨mem_compl.mpr (mem_support.mp j.property).1,e⟩
    rw [gp,gp,uniq i x (mem_insert_self _ _),uniq j x (mem_insert_of_mem nbj)]
    exact pe x j.val nbj
  refine extend_pattern sep hn x₀ fi (fun _ h => mem_compl.mp (fo _ h)) fe
    (g := g) (fun i hi j hj => gi ⟨i,hi⟩ ⟨j,hj⟩) (fun i hi => (good i hi).1)
    (fun i hi j hj _ => (good i hi).2 _ (fo _ hj)) ?_
  intro i hi j hj e
  by_cases h : i ∈ X
  · exact edge ⟨i,hi⟩ ⟨j,hj⟩ h e
  exact (edge ⟨j,hj⟩ ⟨i,hi⟩ ((hs e.symm).mpr h) e.symm).symm

end Unbalanced
end TreeCycle
