import Boundary.Certificate
import Boundary.Symmetry
import Boundary.Kneser

/-! The finite-inequality version of Norin–Sun–Zhao Question 5.1. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} [Fintype V] {G : SimpleGraph V} {n m : ℕ}

lemma different_pair (b : Bounds G) (pos : 0 < Fintype.card V) :
    ∃ x y, ¬G.Adj x y ∧ nb G univ x ≠ nb G univ y := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  have le := b.meet x x (G.loopless.irrefl x)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nb G (nb G univ x) x).card from
    (by change 0 < cc G x x; omega))
  by_contra! no
  have cover : univ ⊆ nb G univ x ∪ nb G univ y := by
    intro z _
    by_cases e : G.Adj x z
    · exact mem_union_left _ (mem_nb.mpr ⟨mem_univ _,e⟩)
    have zy : y ∈ nb G univ z := by
      rw [← no x z e]
      exact (mem_nb.mp hy).1
    exact mem_union_right _ (mem_nb.mpr ⟨mem_univ _,(mem_nb.mp zy).2.symm⟩)
  have := b.cap x
  have := b.cap y
  have l := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at l
  unfold deg at *
  omega

lemma Conditions.bounds (h : Conditions G n m)
    (cap : 21*n ≤ 10 * Fintype.card V) (meet : 7*(n+m+1) ≤ 5 * Fintype.card V) :
    Bounds G := by
  refine ⟨fun x => (Nat.mul_le_mul_left 21 (h.cap x)).trans cap,?_⟩
  intro x y e
  have := h.meet x y e
  omega

theorem Conditions.equality (cert : EightTest) (h : Conditions G n m)
    (pos : 0 < Fintype.card V)
    (cap : 21*n ≤ 10 * Fintype.card V) (meet : 7*(n+m+1) ≤ 5 * Fintype.card V) :
    21*n = 10 * Fintype.card V ∧ 7*(n+m+1) = 5 * Fintype.card V := by
  have b := h.bounds cap meet
  obtain ⟨x,y,xy,diff⟩ := different_pair b pos
  have := degree_eq cert b x
  have := h.cap x
  have := common_eq cert b xy diff
  have := h.meet x y xy
  omega

theorem upper_general (cert : EightTest) {p : ℕ} (size : n+2*m+2 ≤ p)
    (twice : 2*n+2 ≤ p) (cap : 21*n ≤ 10*p) (meet : 7*(n+m+1) ≤ 5*p)
    (strict : 21*n < 10*p ∨ 7*(n+m+1) < 5*p) : Forces p n m := by
  intro W _ hw H
  subst p
  by_contra bad
  rcases (reduction H size twice).mp bad with h|h <;>
    have := h.equality cert (by omega) cap meet <;> omega

/-- Natural-number division. The order is the ceiling of (21m+7)/5. -/
theorem upper (cert : EightTest) (m : ℕ) : Forces ((21*m+11)/5) (2*m) m := by
  apply upper_general cert <;> omega

/-- The actual least forcing order lies in an interval of bounded length.
The construction and the inequality at the left do not require EightTest. -/
theorem question51 (cert : EightTest) (m : ℕ) :
    ∃ R, IsLeast {p | Forces p (2*m) m} R ∧
      21*(m/5) + 1 ≤ R ∧ R ≤ (21*m+11)/5 := by
  have h : ∃ p, Forces p (2*m) m := ⟨_,upper cert m⟩
  have spec := Nat.find_spec h
  refine ⟨Nat.find h,⟨spec,fun p hp => Nat.find_min' h hp⟩,?_,Nat.find_min' h (upper cert m)⟩
  by_contra! l
  exact lower m (spec.mono (by omega))

/-- The entire integer ray through the equality point, including q = 1. -/
theorem exact_ray (cert : EightTest) (q : ℕ) (hq : 0 < q) :
    IsLeast {p | Forces p (10*q) (5*q-1)} (21*q+1) := by
  constructor
  · apply upper_general cert <;> omega
  intro p hp
  change Forces p (10*q) (5*q-1) at hp
  by_contra! small
  have no := construction q (10*q) (5*q-1) (by omega) (by omega)
  exact no (hp.mono (by omega : p ≤ 21*q) _ (order q) (balanced q))

/-- A uniform additive error, in integers. -/
theorem bounded_error (cert : EightTest) (m : ℕ) :
    ∃ R, IsLeast {p | Forces p (2*m) m} R ∧
      21*m ≤ 5*R + 79 ∧ 5*R ≤ 21*m + 11 := by
  obtain ⟨R,r,a,b⟩ := question51 cert m
  exact ⟨R,r,by omega,by omega⟩

end Boundary
