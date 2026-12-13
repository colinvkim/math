import Critical.Witness

/-! A criterion for uniqueness up to a vertex permutation, including
existence at one less than the least Ramsey order. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m k : ℕ}

private lemma iso_split [Fintype V] [DecidableEq V] (A D : Finset V) (he : A.card = D.card) :
    Nonempty (across A ≃g across D) := by
  have hsize : Fintype.card {v // v ∈ A} = Fintype.card {v // v ∈ D} := by simpa
  let f := Fintype.equivOfCardEq hsize
  let g : {v // v ∉ A} ≃ {v // v ∉ D} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hsize])
  let e := Equiv.subtypeCongr f g
  have h (v : V) : e v ∈ D ↔ v ∈ A := by
    by_cases hv : v ∈ A
    · simp only [e,Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hv]
      exact iff_of_true (f ⟨v,hv⟩).property hv
    · simp only [e,Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hv]
      exact iff_of_false (g ⟨v,hv⟩).property hv
  refine ⟨⟨e,?_⟩⟩
  intro u v
  change (e u ∈ D ↔ e v ∉ D) ↔ (u ∈ A ↔ v ∉ A)
  rw [h u,h v]

private lemma two_top {T : SimpleGraph (Fin 2)} (h : Avoids T m G) : G = ⊤ := by
  apply top_unique
  intro u v huv
  have hne := (top_adj u v).mp huv
  by_contra ha
  have he : Gᶜ.Adj u v := (compl_adj _ _ _).mpr ⟨hne,ha⟩
  let f (i : Fin 2) := if i = 0 then u else v
  have hi : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,hne,hne.symm]
  apply h.1
  refine ⟨⟨⟨f,?_⟩,hi⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact he | exact he.symm | exact (hij.ne rfl).elim

variable {n N : ℕ}

/-- The Ramsey order is stated as an explicit least-order property.
At the preceding order an avoiding coloring exists, and all such
colorings are isomorphic exactly in the specified range. -/
theorem unique_critical (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hn : 2 ≤ n) (X : Finset (Fin n))
    (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (hx : 2 * X.card ≤ n) (hm : 3 ≤ m) (ho : Odd m)
    (hr : IsLeast {r : ℕ | ∀ B : SimpleGraph (Fin r),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)} (N+1)) :
    (∃ B : SimpleGraph (Fin N), ¬ Nonempty (T.Copy Bᶜ) ∧ ¬ Nonempty ((cycleGraph m).Copy B)) ∧
    ((∀ B D : SimpleGraph (Fin N),
        (¬ Nonempty (T.Copy Bᶜ) ∧ ¬ Nonempty ((cycleGraph m).Copy B)) →
        (¬ Nonempty (T.Copy Dᶜ) ∧ ¬ Nonempty ((cycleGraph m).Copy D)) →
        Nonempty (B ≃g D)) ↔ n = 2 ∨ m + X.card < 2*n) := by
  constructor
  · by_contra hf
    have hle : N+1 ≤ N := by
      apply hr.2
      intro B
      by_contra h
      exact hf ⟨B,not_or.mp h⟩
    omega
  change UniqueOn T m N ↔ _
  have hv := hr.unique (odd_graph T ht hn X hs hx hm ho)
  have hs' : Side T X := fun x y => hs x y
  have he := card_compl_add_card X
  rw [Fintype.card_fin] at he
  constructor
  · intro h
    by_contra! hf
    exact two_witnesses ht (by rw [Fintype.card_fin]; omega) hs' (by omega)
      hm (by rw [Fintype.card_fin]; omega) (by omega) h
  · rintro (rfl|hl)
    · intro B D hB hD
      rw [two_top hB,two_top hD]
      exact ⟨SimpleGraph.Iso.refl⟩
    have hpos := hs'.pos ht (by simpa)
    have hn3 : 3 ≤ n := by omega
    have hN : N = 2*n-2 := by omega
    subst N
    intro B D hB hD
    obtain ⟨_,A,ha,h₁⟩ := (critical_iff T ht hn3 X hs hx hm hl B).mp hB
    obtain ⟨_,E,he,h₂⟩ := (critical_iff T ht hn3 X hs hx hm hl D).mp hD
    have ea : B = across A := SimpleGraph.ext (funext fun u => funext fun v => propext (h₁ u v))
    have eb : D = across E := SimpleGraph.ext (funext fun u => funext fun v => propext (h₂ u v))
    rw [ea,eb]
    exact iso_split A E (ha.trans he.symm)

end TreeCycle
