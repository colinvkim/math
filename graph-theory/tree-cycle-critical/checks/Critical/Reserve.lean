import Critical.Partner

/-! Quantitative Hall bounds after reserving two vertices of a longest
cycle. The surviving common red neighbor handles sets of size one. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V} {C : List V} {Z D : Finset V} {u w : V}

private lemma reserve_arith {c z d q i e t m r : ℕ}
    (hd : 2 ≤ d) (hc : 3*z+2 ≤ c) (hr : 1 ≤ r) (hqr : q ≤ r+2)
    (cov : c+d ≤ d*d+2*q)
    (inside : 2*i ≤ c*c+c*(d+q))
    (outside : 2*e+t+z ≤ c+z*z+2*z*q)
    (part : i+t+2*e = m) (dense : (c+z)*(c+z) ≤ 2*m) :
    z ≤ (r+1)*(d-1) := by
  by_contra! hf
  have h₁ : 2*(d-1) ≤ (r+1)*(d-1) := Nat.mul_le_mul_right _ (by omega)
  have h₂ : 2*d ≤ z+1 := by omega
  by_cases h : d ≤ 3
  · interval_cases d <;> omega
  have h₃ : (r+1)*3 ≤ (r+1)*(d-1) := Nat.mul_le_mul_left _ (by omega)
  have h₄ : 3*q ≤ z+2 := by omega
  by_cases hz : z ≤ 7
  · have : d = 4 := by omega
    subst d
    omega
  have gap : 47*z+38 < 7*z*z := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ z by omega)
    nlinarith only [Nat.zero_le k, Nat.zero_le (k*k)]
  have h₅ := Nat.mul_le_mul_left c h₂
  have h₆ := Nat.mul_le_mul_left (c+4*z) h₄
  have h₇ := Nat.mul_le_mul_left (7*z-19) hc
  have eq : 7*z-19+19 = 7*z := by omega
  nlinarith only [inside,outside,part,dense,h₅,h₆,h₇,gap,congrArg (· * c) eq,
    congrArg (· * (3*z+2)) eq]

variable [DecidableEq V]

def spare (G : SimpleGraph V) (C : List V) (u w : V) (D : Finset V) : Finset V :=
  ((clearSet G C.toFinset D).erase u).erase w

lemma mem_spare {v : V} :
    v ∈ spare G C u w D ↔ v ≠ w ∧ v ≠ u ∧ v ∈ C.toFinset ∧ ∀ x ∈ D, ¬G.Adj v x := by
  simp only [spare,mem_erase,mem_clear]

lemma two_erased (s : Finset V) (u w : V) : s.card ≤ ((s.erase u).erase w).card + 2 := by
  have h (s : Finset V) (x : V) : s.card ≤ (s.erase x).card + 1 := by
    by_cases hx : x ∈ s
    · exact (card_erase_add_one hx).ge
    · rw [erase_eq_of_notMem hx]; omega
  have := h s u
  have := h (s.erase u) w
  omega

lemma Longest.spare_leaf [Fintype V] (h : Longest G C)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (hs : D ⊆ C.toFinsetᶜ) (hd : D.card = 1) :
    C.toFinsetᶜ.card ≤ (spare G C u w D).card := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp hd
  have hx : x ∈ C.toFinsetᶜ := singleton_subset_iff.mp hs
  have ho := mem_compl.mp hx
  have half := h.half (x := x) (by simpa using ho)
  have he := deg_compl G C.toFinset x
  rw [erase_eq_of_notMem ho,h.toCircuit.card] at he
  have sub : nb Gᶜ C.toFinset x ⊆ clearSet G C.toFinset {x} := by
    intro v hv
    obtain ⟨hv,ha⟩ := mem_nb.mp hv
    refine mem_clear.mpr ⟨hv,?_⟩
    intro y hy
    rw [mem_singleton.mp hy]
    exact ((compl_adj _ _ _).mp ha.symm).2
  have hle : deg Gᶜ C.toFinset x ≤ (spare G C u w {x}).card + 2 :=
    (card_le_card sub).trans (two_erased _ u w)
  have hz := card_pos.mpr ⟨x,hx⟩
  omega

lemma Longest.spare_common [Fintype V] (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (hp : (spare G C u w C.toFinsetᶜ).Nonempty)
    (hs : D ⊆ C.toFinsetᶜ) (hd : 2 ≤ D.card) :
    C.toFinsetᶜ.card ≤ ((spare G C u w D).card+1)*(D.card-1) := by
  obtain ⟨v,hv⟩ := hp
  obtain ⟨hvw,hvu,hvc,hve⟩ := mem_spare.mp hv
  have pos := card_pos.mpr (show (spare G C u w D).Nonempty from
    ⟨v,mem_spare.mpr ⟨hvw,hvu,hvc,fun x hx => hve x (hs hx)⟩⟩)
  have ho (x) (hx : x ∈ C.toFinsetᶜ) : x ∉ C := by simpa using hx
  have hd' (x) (hx : x ∈ D) := ho x (hs hx)
  apply reserve_arith hd hc pos (two_erased _ u w) (h.covered hd') (h.internal hd')
    (h.exterior ho hs) (mass_partition G C.toFinset)
  rw [order_split h.toCircuit]
  exact hb

end TreeCycle
