import TreeCycle

/-! The common neighbor estimate at the lower density 4e ≥ N².
The changes from TreeCycle.Common are the d = 3 endpoint and the
strict gap (z-2)(c-z) in the count. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}

private lemma count_arithmetic {c z d q a i e t m : ℕ}
    (hd : 2 ≤ d) (ha : a ≤ z) (hc : 2*a ≤ c) (hz : z < c)
    (cov : c+d ≤ d*d+2*q)
    (inside : 2*i ≤ c*c+c*(d+q))
    (outside : 2*e+t+z ≤ c+z*z+2*z*q)
    (part : i+t+2*e = m) (dense : (c+z)*(c+z) ≤ 2*m) :
    a ≤ (q+1)*(d-1) := by
  by_contra! hf
  have hc₁ : d+(d-1)*q ≤ a := by
    rw [add_mul,one_mul,mul_comm q] at hf
    omega
  have h₁ : 1*q ≤ (d-1)*q := Nat.mul_le_mul_right _ (by omega)
  have hdq : 3 ≤ d ∧ d + 3*q ≤ a := by
    by_cases h : 4 ≤ d
    · have h₃ : 3*q ≤ (d-1)*q := Nat.mul_le_mul_right _ (by omega)
      omega
    interval_cases d <;> omega
  have hza : d+3*q ≤ z := by omega
  have hca : 2*(d+3*q) ≤ c := by omega
  have he : c*(d+q)+4*z*q ≤ c*z := by
    rcases le_total (2*z) c with h | h
    · nlinarith only [Nat.mul_le_mul_left c hza, Nat.mul_le_mul_right q h]
    · nlinarith only [Nat.mul_le_mul_left z hca, Nat.mul_le_mul_right (d+q) h]
  have hg : c*c + 2*c + 2*z*z + c*z < (c+z)*(c+z) + 2*z := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show z+1 ≤ c by omega)
    have h1 : 3 ≤ z := by omega
    subst c
    nlinarith only [h1, Nat.mul_le_mul_right k h1]
  linarith only [he, hg, inside, outside, part, dense]

variable [Fintype V]

def Quarter (G : SimpleGraph V) : Prop :=
  Fintype.card V * Fintype.card V ≤ 2 * mass G univ

variable [DecidableEq V] {C : List V} {D : Finset V} {a : ℕ}

/-- If the longest cycle omits at least a vertices, any d ≥ 2 chosen
outside vertices have q common red neighbors on it with (q+1)(d-1) ≥ a. -/
lemma Longest.boundary_common (h : Longest G C) (hb : Quarter G)
    (ha : a ≤ C.toFinsetᶜ.card) (hc : 2*a ≤ C.length)
    (hz : C.toFinsetᶜ.card < C.length) (hs : D ⊆ C.toFinsetᶜ) (hd : 2 ≤ D.card) :
    a ≤ ((clearSet G C.toFinset D).card + 1) * (D.card - 1) := by
  have ho (x) (hx : x ∈ C.toFinsetᶜ) : x ∉ C := by simpa using hx
  have hd' (x) (hx : x ∈ D) := ho x (hs hx)
  apply count_arithmetic hd ha hc hz (h.covered hd') (h.internal hd')
    (h.exterior ho hs) (mass_partition G C.toFinset)
  rw [order_split h.toCircuit]
  exact hb

end TreeCycle
