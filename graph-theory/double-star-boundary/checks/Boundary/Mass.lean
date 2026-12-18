import Boundary.Elimination

/-! Finite subset mass comparisons with bounded integer coefficients. -/

open Finset
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} [Fintype V] {R : Type} [CommRing R]

def form (a b : ℕ) (S T : Finset V) (i : V) : ℤ :=
  (if i ∈ T then (b : ℤ) else 0) - (if i ∈ S then (a : ℤ) else 0)

lemma form_eval (w : V → R) (a b : ℕ) (S T : Finset V) :
    Signs.val univ (form a b S T) w =
      (b : R)*(∑ i ∈ T, w i) - (a : R)*(∑ i ∈ S, w i) := by
  simp only [Signs.val,form,Int.cast_sub,apply_ite Int.cast,Int.cast_natCast,Int.cast_zero,
    sub_mul,ite_mul,zero_mul,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]

variable [LinearOrder R] [IsStrictOrderedRing R]

structure Model (N : ℕ) (w : V → R) (z : V → ℕ) : Prop where
  positive : ∀ x, 0 < z x
  compare : ∀ a b : ℕ, a ≤ N → b ≤ N → ∀ S T : Finset V,
    (a : R)*(∑ i ∈ S, w i) ≤ (b : R)*(∑ i ∈ T, w i) ↔
    a*(∑ i ∈ S, z i) ≤ b*(∑ i ∈ T, z i)

theorem mass_model (N : ℕ) (hn : 0 < N) (w : V → R) (hp : ∀ x, 0 < w x) :
    ∃ z : V → ℕ, Model N w z := by
  let sets : Finset (Finset V) := univ
  let coeff := range (N+1)
  let C := ((coeff ×ˢ coeff) ×ˢ (sets ×ˢ sets)).image
    (fun x => form x.1.1 x.1.2 x.2.1 x.2.2)
  obtain ⟨v,signs⟩ := Signs.same_signs univ w C
  have mem (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) (S T : Finset V) :
      form a b S T ∈ C := by
    refine mem_image.mpr ⟨((a,b),S,T),?_,rfl⟩
    simp [coeff,sets,ha,hb]
  have pos (i : V) : 0 < v i := by
    have l := (signs _ (mem 0 1 (by omega) hn ∅ {i})).2
    simpa [form_eval] using (l.mp (by simpa [form_eval] using hp i))
  refine ⟨fun i => (v i).toNat,fun i => by have := pos i; omega,?_⟩
  intro a b ha hb S T
  have l := (signs _ (mem a b ha hb S T)).1
  rw [form_eval,form_eval,sub_nonneg,sub_nonneg] at l
  rw [l]
  have eq (s : Finset V) : (↑(∑ i ∈ s, (v i).toNat) : ℤ) = ∑ i ∈ s, v i := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (pos i).le
  rw [← eq S,← eq T]
  exact_mod_cast Iff.rfl

omit [Fintype V] [IsStrictOrderedRing R] in
lemma Model.equal {N : ℕ} {w : V → R} {z : V → ℕ} (m : Model N w z)
    (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) (S T : Finset V) :
    (a : R)*(∑ i ∈ S, w i) = (b : R)*(∑ i ∈ T, w i) ↔
    a*(∑ i ∈ S, z i) = b*(∑ i ∈ T, z i) := by
  rw [le_antisymm_iff,m.compare a b ha hb,m.compare b a hb ha,le_antisymm_iff.symm]

end Boundary
