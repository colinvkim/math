import Boundary.Classification
import Boundary.Mass

/-! Positive weights over any linearly ordered commutative ring, including
the real numbers. Use a finite integral model, then count copies. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : ℕ}
variable {x y z : V} {A B : Finset V}

abbrev Copies (z : V → ℕ) := Σ x, Fin (z x)

def replicate (G : SimpleGraph V) (z : V → ℕ) : SimpleGraph (Copies z) :=
  G.comap Sigma.fst

lemma copies_order (z : V → ℕ) : Fintype.card (Copies z) = ∑ x, z x := by
  simp only [Copies,Fintype.card_sigma,Fintype.card_fin]

lemma count_copies (z : V → ℕ) (P : V → Prop) [DecidablePred P] :
    (univ.filter (fun x : Copies z => P x.1)).card = ∑ x ∈ univ.filter P, z x := by
  rw [card_filter,Fintype.sum_sigma,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

lemma copies_deg (G : SimpleGraph V) (z : V → ℕ) (a : Copies z) :
    deg (replicate G z) univ a = ∑ x ∈ nb G univ a.1, z x := by
  have eq : nb (replicate G z) univ a =
      univ.filter (fun x : Copies z => G.Adj a.1 x.1) := by
    ext
    simp [replicate]
  rw [deg,eq]
  exact count_copies z (G.Adj a.1)

lemma copies_cc (G : SimpleGraph V) (z : V → ℕ) (a b : Copies z) :
    cc (replicate G z) a b = ∑ x ∈ nb G (nb G univ a.1) b.1, z x := by
  have eq : nb (replicate G z) (nb (replicate G z) univ a) b =
      univ.filter (fun x : Copies z => G.Adj a.1 x.1 ∧ G.Adj b.1 x.1) := by
    ext
    simp [replicate]
  have right : nb G (nb G univ a.1) b.1 =
      univ.filter (fun x => G.Adj a.1 x ∧ G.Adj b.1 x) := by
    ext
    simp
  rw [cc,deg,eq,right]
  exact count_copies z (fun x => G.Adj a.1 x ∧ G.Adj b.1 x)

lemma Exact.label_twins (h : Exact G q) (e : y ∈ cell G x) :
    h.label y = h.label x := by
  have eq : univ.filter (fun u => h.label u = h.label x) = cell G x := by
    apply eq_of_subset_of_card_le
    · intro u hu
      apply mem_cell.mpr
      ext v
      rw [mem_nb,mem_nb,← h.rule,← h.rule,(mem_filter.mp hu).2]
    rw [h.fiber_card,h.cell_card]
  rw [← eq] at e
  exact (mem_filter.mp e).2

lemma lift_label {z : V → ℕ} (pos : ∀ x, 0 < z x)
    (h : Exact (replicate G z) q) :
    ∃ c : V → Label, (∀ x y, G.Adj x y ↔ kneser.Adj (c x) (c y)) ∧
      ∀ e, (∑ x ∈ univ.filter (fun x => c x = e), z x) = q := by
  let r (x : V) : Copies z := ⟨x,0,pos x⟩
  let c (x : V) := h.label (r x)
  refine ⟨c,fun x y => (h.rule (r x) (r y)).symm,?_⟩
  intro e
  have same (x : Copies z) : h.label x = c x.1 := by
    apply h.label_twins (x := r x.1)
    apply mem_cell.mpr
    ext
    simp [replicate,r]
  have eq : univ.filter (fun x : Copies z => c x.1 = e) =
      univ.filter (fun x => h.label x = e) := by ext x; simp only [mem_filter,same]
  rw [← count_copies z (fun x => c x = e),eq,h.fiber_card]

variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {w : V → R}

structure WeightedBounds (G : SimpleGraph V) (w : V → R) : Prop where
  cap : ∀ x, 21 * (∑ u ∈ nb G univ x, w u) ≤ 10 * ∑ u, w u
  meet : ∀ x y, ¬G.Adj x y → 6 * (∑ u, w u) ≤ 21 * ∑ u ∈ nb G (nb G univ x) y, w u

def WeightedKneser (G : SimpleGraph V) (w : V → R) : Prop :=
  ∃ c : V → Label, (∀ x y, G.Adj x y ↔ kneser.Adj (c x) (c y)) ∧
    ∀ e, 21 * (∑ x ∈ univ.filter (fun x => c x = e), w x) = ∑ x, w x

omit [IsStrictOrderedRing R] in
lemma replicate_bounds (h : WeightedBounds G w) {z : V → ℕ} (m : Model 21 w z) :
    Bounds (replicate G z) := by
  constructor
  · intro x
    rw [copies_deg,copies_order,← m.compare 21 10 (by decide) (by decide)]
    simpa using h.cap x.1
  intro x y e
  rw [copies_cc,copies_order,← m.compare 6 21 (by decide) (by decide)]
  simpa using h.meet x.1 y.1 e

theorem weighted_recognition (cert : SharpTest) (p : ∀ x, 0 < w x) (a : V)
    (h : WeightedBounds G w) : WeightedKneser G w := by
  obtain ⟨z,m⟩ := mass_model 21 (by decide) w p
  obtain ⟨r,t⟩ := cert.exact (replicate_bounds h m) ⟨a,0,m.positive a⟩
  obtain ⟨c,rule,fiber⟩ := lift_label m.positive t
  refine ⟨c,rule,fun e => ?_⟩
  have size := t.size
  rw [copies_order] at size
  have eq := m.equal 21 1 (by decide) (by decide) (univ.filter (fun x => c x = e)) univ
  simpa only [Nat.cast_ofNat,Nat.cast_one,one_mul] using
    (eq.mpr (by rw [fiber,one_mul,size]))

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma weight_of_labels (c : V → Label) (w : V → R)
    (fiber : ∀ e, 21 * (∑ x ∈ univ.filter (fun x => c x = e), w x) = ∑ x, w x)
    (U : Finset Label) :
    21 * (∑ x ∈ univ.filter (fun x => c x ∈ U), w x) =
      (U.card : R) * ∑ x, w x := by
  have sub : ∀ x ∈ univ.filter (fun x => c x ∈ U), c x ∈ U := fun _ hx => (mem_filter.mp hx).2
  rw [← sum_fiberwise_of_maps_to sub w,mul_sum]
  have eq (e) (he : e ∈ U) :
      (univ.filter (fun x => c x ∈ U)).filter (fun x => c x = e) =
        univ.filter (fun x => c x = e) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (by intro hx; rw [hx]; exact he)
  calc
    _ = ∑ _e ∈ U, ∑ x, w x := sum_congr rfl fun e he => by rw [eq e he,fiber]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem WeightedKneser.bounds (h : WeightedKneser G w) (p : ∀ x, 0 < w x) :
    WeightedBounds G w := by
  obtain ⟨c,rule,fiber⟩ := h
  let U (s : Finset (Fin 7)) := univ.filter (fun a : Label => Disjoint s a.val)
  constructor
  · intro x
    have eq : nb G univ x = univ.filter (fun y => c y ∈ U (c x).val) := by
      ext y
      simp [U,rule,kneser]
    rw [eq,weight_of_labels c w fiber]
    have number : (U (c x).val).card = 10 := by
      unfold U
      rw [avoid_count,label_size]
      decide
    rw [number,Nat.cast_ofNat]
  intro x y miss
  have eq : nb G (nb G univ x) y =
      univ.filter (fun u => c u ∈ U ((c x).val ∪ (c y).val)) := by
    ext u
    simp [U,rule,kneser,disjoint_union_left]
  rw [eq,weight_of_labels c w fiber]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun i _ => (p i).le))
  obtain ⟨i,ix,iy⟩ := not_disjoint_iff.mp
    (show ¬Disjoint (c x).val (c y).val from mt (rule x y).mpr miss)
  have pos : 0 < ((c x).val ∩ (c y).val).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨ix,iy⟩⟩
  have size := card_union_add_card_inter (c x).val (c y).val
  rw [label_size,label_size] at size
  have le : 6 ≤ (U ((c x).val ∪ (c y).val)).card := by
    unfold U
    rw [avoid_count]
    exact Nat.choose_le_choose 2 (show 4 ≤ 7 - ((c x).val ∪ (c y).val).card by omega)
  exact_mod_cast le

theorem weighted_classification (cert : SharpTest) (G : SimpleGraph V)
    (p : ∀ x, 0 < w x) (a : V) :
    WeightedBounds G w ↔ WeightedKneser G w :=
  ⟨weighted_recognition cert p a,fun h => h.bounds p⟩

/-- With at least two vertices, repeated endpoints add no hypothesis. -/
lemma WeightedBounds.from_distinct [Nontrivial V] (p : ∀ x, 0 < w x)
    (cap : ∀ x, 21 * (∑ u ∈ nb G univ x, w u) ≤ 10 * ∑ u, w u)
    (meet : ∀ x y, x ≠ y → ¬G.Adj x y →
      6 * (∑ u, w u) ≤ 21 * ∑ u ∈ nb G (nb G univ x) y, w u) : WeightedBounds G w := by
  refine ⟨cap,?_⟩
  intro x y miss
  by_cases xy : x = y
  · subst y
    have other : ∃ z, x ≠ z ∧ ¬G.Adj x z := by
      by_contra! every
      obtain ⟨v,vx⟩ := exists_ne x
      have all : nb G univ x = univ.erase x := by
        ext u
        simp only [mem_nb,mem_univ,true_and,mem_erase,and_true]
        exact ⟨fun e => e.ne.symm,fun ne => every u ne.symm⟩
      have l := cap x
      rw [all] at l
      have k := cap v
      have sub : {x} ⊆ nb G univ v :=
        singleton_subset_iff.mpr (mem_nb.mpr ⟨mem_univ _,(every _ vx.symm).symm⟩)
      have bound := sum_le_sum_of_subset_of_nonneg (f := w) sub
        (fun i _ _ => (p i).le)
      rw [sum_singleton] at bound
      have split := add_sum_erase univ w (mem_univ x)
      have pos : 0 < ∑ i, w i := sum_pos (fun i _ => p i) univ_nonempty
      linarith
    obtain ⟨z,xz,e⟩ := other
    have diag : nb G (nb G univ x) x = nb G univ x := by ext; simp
    rw [diag]
    exact (meet x z xz e).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (nb_sub _ _ _) (fun i _ _ => (p i).le)) (by positivity))
  exact meet x y xy miss

end Boundary
