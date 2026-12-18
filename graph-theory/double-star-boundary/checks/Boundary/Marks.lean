import Boundary.Copies

/-! Integer moments. An ordered pair can be marked even if its sampled
vertices coincide. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

abbrev Gr (n : ℕ) := SimpleGraph (Fin n)
abbrev Tuple (n : ℕ) (V : Type) := Fin n → V

variable {V : Type} {t : ℕ} [Fintype V] {G : SimpleGraph V}

structure Bounds (G : SimpleGraph V) : Prop where
  cap : ∀ x, 21 * deg G univ x ≤ 10 * Fintype.card V
  meet : ∀ x y, ¬ G.Adj x y → 6 * Fintype.card V ≤ 21 * cc G x y

/-- On edges the weaker floor follows by taking a common nonneighbor. -/
lemma Bounds.pair_floor (h : Bounds G) (x y : V) :
    2 * Fintype.card V ≤ 21 * cc G x y := by
  have miss : ∃ z, ¬G.Adj x z ∧ ¬G.Adj y z := by
    by_contra! no
    have sub : univ ⊆ nb G univ x ∪ nb G univ y := by
      intro z _
      simp only [mem_union,mem_nb,mem_univ,true_and]
      exact or_iff_not_imp_left.mpr (no z)
    have l := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ] at l
    have := h.cap x
    have := h.cap y
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
    unfold deg at *
    omega
  obtain ⟨z,xz,yz⟩ := miss
  let a := nb G (nb G univ x) z
  let b := nb G (nb G univ y) z
  have le : (a ∪ b).card ≤ deg G univ z := by
    apply card_le_card
    exact union_subset (fun _ ha => mem_nb.mpr ⟨mem_univ _,(mem_nb.mp ha).2⟩)
      (fun _ hb => mem_nb.mpr ⟨mem_univ _,(mem_nb.mp hb).2⟩)
  have inside : (a ∩ b).card ≤ cc G x y := by
    apply card_le_card
    intro v hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact mem_common.mpr ⟨(mem_common.mp ha).1,(mem_common.mp hb).1⟩
  have count : (a ∪ b).card + (a ∩ b).card = cc G x z + cc G y z :=
    card_union_add_card_inter _ _
  have := h.cap z
  have := h.meet x z xz
  have := h.meet y z yz
  omega

inductive Mark (t : ℕ) where
  | degree (i : Fin t)
  | pair (i j : Fin t)

def Mark.score (m : Mark t) (H : Gr t) (b : Fin t → Prop) : ℤ :=
  match m with
  | .degree i => 10 - 21 * (if b i then 1 else 0)
  | .pair i j => 21 * (if b i ∧ b j then 1 else 0) - (if H.Adj i j then 2 else 6)

def moment (G : SimpleGraph V) (m : Mark t) (r : Tuple t V) : ℤ :=
  ∑ z : V, m.score (G.comap r) (fun i => G.Adj (r i) z)

lemma indicator_sum (P : V → Prop) [DecidablePred P] :
    ∑ z : V, (if P z then (1 : ℤ) else 0) = ((univ.filter P).card : ℤ) := by
  rw [← sum_filter]
  simp

lemma degree_moment (G : SimpleGraph V) (i : Fin t) (r : Tuple t V) :
    moment G (.degree i) r = 10 * (Fintype.card V : ℤ) - 21 * deg G univ (r i) := by
  simp only [moment,Mark.score,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,card_univ,indicator_sum,deg,nb]
  ring

lemma pair_moment (G : SimpleGraph V) (i j : Fin t) (r : Tuple t V) :
    moment G (.pair i j) r = 21 * (cc G (r i) (r j) : ℤ) -
      (Fintype.card V : ℤ) * (if G.Adj (r i) (r j) then 2 else 6) := by
  have eq : nb G (nb G univ (r i)) (r j) =
      univ.filter (fun z => G.Adj (r i) z ∧ G.Adj (r j) z) := by
    ext z
    simp
  simp only [moment,Mark.score,comap_adj,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,card_univ,indicator_sum,cc,deg,eq]

lemma Bounds.nonneg (h : Bounds G) (m : Mark t) (r : Tuple t V) :
    0 ≤ moment G m r := by
  cases m with
  | degree i =>
    rw [degree_moment]
    have := h.cap (r i)
    omega
  | pair i j =>
    rw [pair_moment]
    split
    next => have := h.pair_floor (r i) (r j); omega
    next e => have := h.meet _ _ e; omega

end Boundary
