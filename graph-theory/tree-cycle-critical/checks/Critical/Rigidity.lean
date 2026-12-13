import Critical.Spectrum

/-! Rigidity at the critical order and one further exact even cycle length. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.no_connected_within from TreeCycle.Lower

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m k : ℕ}

variable {n : ℕ}

/-- The only possible obstruction at order 2n-2 below the tie is the
balanced complete bipartite blue graph. Even lengths have no obstruction. -/
theorem critical_iff (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hn : 3 ≤ n) (X : Finset (Fin n))
    (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (hx : 2 * X.card ≤ n) (hm : 3 ≤ m) (hlo : m + X.card < 2*n)
    (B : SimpleGraph (Fin (2*n-2))) :
    (¬ Nonempty (T.Copy Bᶜ) ∧ ¬ Nonempty ((cycleGraph m).Copy B)) ↔
    Odd m ∧ ∃ A : Finset (Fin (2*n-2)), A.card = n-1 ∧
      ∀ u v, B.Adj u v ↔ (u ∈ A ↔ v ∉ A) := by
  rw [← cycle_iff_copy hm]
  have ht' : Side T X := fun x y => hs x y
  have he := card_compl_add_card X
  rw [Fintype.card_fin] at he
  constructor
  · rintro ⟨hf,hb⟩
    obtain ⟨hd,C,hc,hz,ha⟩ := boundary_omitted ht (by simpa) ht' (by omega)
      (by simp; omega) hf
    have ho := order_split hc.toCircuit
    rw [Fintype.card_fin] at ho
    obtain ⟨hod,A,hA,hsz⟩ := hc.spectrum hd
      (by rw [Fintype.card_fin,Nat.even_iff]; omega) hz hm (by omega) hb
    have hs' := card_compl_add_card A
    rw [Fintype.card_fin] at hs'
    refine ⟨hod,A,by omega,?_⟩
    rw [hA]
    exact fun _ _ => Iff.rfl
  · rintro ⟨hod,A,hA,hb⟩
    have eq : B = across A := SimpleGraph.ext (funext fun u => funext fun v => propext (hb u v))
    rw [eq]
    have hs' := card_compl_add_card A
    rw [Fintype.card_fin] at hs'
    refine ⟨?_,no_odd_across A hod⟩
    exact TreeCycle.no_connected_within ht.isConnected
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)

/-- At m = 2n-a-1 even the lower construction is exact, for paths as well as cycles. -/
theorem even_boundary (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hn : 3 ≤ n) (X : Finset (Fin n))
    (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (hx : 2 * X.card ≤ n) (hm : 4 ≤ m) (he : Even m) (hl : m + X.card + 1 = 2*n) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((pathGraph m).Copy B)} (2*n-2) ∧
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)} (2*n-2) := by
  have hs' : Side T X := fun x y => hs x y
  have hsize := card_compl_add_card X
  rw [Fintype.card_fin] at hsize
  have hc : ∀ B : SimpleGraph (Fin (2*n-2)),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B) := by
    intro B
    by_contra hf
    have hh := (critical_iff T ht hn X hs hx (m := m) (by omega) (by omega) B).mp
    exact Nat.not_even_iff_odd.mpr (hh (not_or.mp hf)).1 he
  have hp : (pathGraph m).Connected := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    exact pathGraph_connected l
  have lower (k) (hk : ∀ B : SimpleGraph (Fin k),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((pathGraph m).Copy B)) : 2*n-2 ≤ k := by
    have := lower_connected ht (by simpa using (show 2 ≤ n by omega)) hs'
      (by omega) (by omega) hp hk
    omega
  refine ⟨⟨?_,fun k hk => lower k hk⟩,hc,?_⟩
  · exact fun B => (hc B).imp_right (IsContained.mono_left pathGraph_le_cycleGraph)
  · intro k hk
    exact lower k fun B => (hk B).imp_right (IsContained.mono_left pathGraph_le_cycleGraph)

end TreeCycle
