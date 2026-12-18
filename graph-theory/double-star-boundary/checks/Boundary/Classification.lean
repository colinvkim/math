import Boundary.Lines

/-! Equality as an isomorphism with the balanced independent blowup of
KG(7,2). The last step includes every label and every vertex in its fiber. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : ℕ}
variable {x y z : V} {A B : Finset V}

def Exact.label (h : Exact G q) (x : V) : Label :=
  ⟨(pencil G q x).map (Fintype.equivFinOfCardEq h.seven).toEmbedding,
    mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,h.pencil_card]⟩⟩

lemma Exact.rule (h : Exact G q) (x y : V) :
    kneser.Adj (h.label x) (h.label y) ↔ G.Adj x y := by
  rw [h.adjacency]
  exact disjoint_map _

lemma Exact.fiber_le (h : Exact G q) (e : Label) :
    (univ.filter (fun x => h.label x = e)).card ≤ q := by
  let F := univ.filter (fun x => h.label x = e)
  by_cases emp : F = ∅
  · change F.card ≤ q
    simp [emp]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
  apply le_trans _ (h.cell_card x).le
  apply card_le_card
  intro y hy
  have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  apply mem_cell.mpr
  ext z
  rw [mem_nb,mem_nb,← h.rule,← h.rule,eq]

lemma Exact.fiber_card (h : Exact G q) (e : Label) :
    (univ.filter (fun x => h.label x = e)).card = q := by
  apply le_antisymm (h.fiber_le e)
  by_contra! bad
  have lt := sum_lt_sum (s := univ) (fun i _ => h.fiber_le i) ⟨e,mem_univ _,bad⟩
  rw [sum_card_fiberwise_eq_card_filter,sum_const,card_univ,labels,smul_eq_mul] at lt
  simp [h.size] at lt

theorem Exact.isomorphic (h : Exact G q) : Nonempty (G ≃g balanced q) := by
  let f (e : Label) := (equivFinOfCardEq (h.fiber_card e)).symm
  let g (p : Label × Fin q) : V := (f p.1 p.2).val
  have lab (e i) : h.label (g (e,i)) = e := (mem_filter.mp (f e i).property).2
  have inj : Function.Injective g := by
    rintro ⟨e,i⟩ ⟨d,j⟩ he
    have same : e = d := (lab e i).symm.trans ((congrArg h.label he).trans (lab d j))
    subst d
    have : i = j := (f e).injective (Subtype.ext he)
    rw [this]
  let bij := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,(order q).trans h.size.symm⟩)
  have iso : balanced q ≃g G :=
    ⟨bij,by
      rintro ⟨e,i⟩ ⟨d,j⟩
      change G.Adj (g (e,i)) (g (d,j)) ↔ kneser.Adj e d
      rw [← h.rule,lab,lab]⟩
  exact ⟨iso.symm⟩

theorem recognition (cert : SharpTest) (b : Bounds G) (a : V) :
    ∃ q, 0 < q ∧ Nonempty (G ≃g balanced q) := by
  obtain ⟨q,h⟩ := cert.exact b a
  exact ⟨q,h.pos,h.isomorphic⟩

lemma balanced_bounds (q : ℕ) : Bounds (balanced q) := by
  constructor
  · intro x
    rw [balanced_deg,order]
    omega
  intro x y e
  rw [order]
  have := balanced_meet q x y e
  omega

lemma Bounds.of_iso {W : Type} [Fintype W] {H : SimpleGraph W}
    (b : Bounds H) (f : G ≃g H) : Bounds G := by
  have size := Fintype.card_congr f.toEquiv
  constructor
  · intro x
    have eq : deg G univ x = deg H univ (f x) := by
      apply card_bij (fun y _ => f y)
      · exact fun _ hy => mem_nb.mpr ⟨mem_univ _,f.map_adj_iff.mpr (mem_nb.mp hy).2⟩
      · exact fun _ _ _ _ e => f.injective e
      intro z hz
      obtain ⟨y,rfl⟩ := f.surjective z
      exact ⟨y,mem_nb.mpr ⟨mem_univ _,f.map_adj_iff.mp (mem_nb.mp hz).2⟩,rfl⟩
    rw [eq,size]
    exact b.cap _
  intro x y e
  have eq : cc G x y = cc H (f x) (f y) := by
    apply card_bij (fun z _ => f z)
    · intro z hz
      exact mem_common.mpr ⟨f.map_adj_iff.mpr (mem_common.mp hz).1,
        f.map_adj_iff.mpr (mem_common.mp hz).2⟩
    · exact fun _ _ _ _ he => f.injective he
    intro z hz
    obtain ⟨w,rfl⟩ := f.surjective z
    exact ⟨w,mem_common.mpr ⟨f.map_adj_iff.mp (mem_common.mp hz).1,
      f.map_adj_iff.mp (mem_common.mp hz).2⟩,rfl⟩
  rw [eq,size]
  exact b.meet _ _ (mt f.map_adj_iff.mp e)

theorem classification (cert : SharpTest) (G : SimpleGraph V) (a : V) :
    Bounds G ↔ ∃ q, 0 < q ∧ Nonempty (G ≃g balanced q) := by
  refine ⟨fun b => recognition cert b a,?_⟩
  rintro ⟨q,_,⟨f⟩⟩
  exact (balanced_bounds q).of_iso f

lemma bounds_iff_conditions (size : Fintype.card V = 21*q) (pos : 0 < q) :
    Bounds G ↔ Conditions G (10*q) (5*q-1) := by
  refine ⟨fun b => ⟨?_,?_⟩,fun c => c.bounds (by omega) (by omega)⟩
  · intro x
    have := b.cap x
    omega
  intro x y e
  have := b.meet x y e
  omega

/-- Uniqueness up to color and isomorphism at all critical orders on
the exact ray in the range of the two-color reduction. -/
theorem critical_ray (cert : SharpTest) (G : SimpleGraph V)
    (size : Fintype.card V = 21*q) (big : 2 ≤ q) :
    Free G (10*q) (5*q-1) ↔
      Nonempty (G ≃g balanced q) ∨ Nonempty (Gᶜ ≃g balanced q) := by
  have a := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have iff (H : SimpleGraph V) : Conditions H (10*q) (5*q-1) ↔
      Nonempty (H ≃g balanced q) := by
    rw [← bounds_iff_conditions size (by omega),classification cert H a.some]
    refine ⟨?_,fun iso => ⟨q,by omega,iso⟩⟩
    rintro ⟨r,_,⟨f⟩⟩
    have eq := (Fintype.card_congr f.toEquiv).trans (order r)
    have : r = q := by omega
    subst r
    exact ⟨f⟩
  rw [reduction G (by omega) (by omega),iff,iff]

end Boundary
