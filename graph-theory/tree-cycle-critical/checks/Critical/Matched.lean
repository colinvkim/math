import Critical.Ears

/-! Exact critical order and all avoiding colorings for a tree admitting
a perfect matching against a cycle of either parity and length m ≥ 3a. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {a m : ℕ}

/-- The long-cycle classification. The first alternative gives a clique
with no open ear. The second is the balanced split at an odd tie. -/
theorem matched_critical (T : SimpleGraph (Fin (2*a))) (ht : T.IsTree)
    (M : T.Subgraph) (hM : M.IsPerfectMatching) (ha : 2 ≤ a) (hm : 3*a ≤ m) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)} (m+a-1) ∧
    ∀ B : SimpleGraph (Fin (m+a-2)),
    (¬ Nonempty (T.Copy Bᶜ) ∧ ¬ Nonempty ((cycleGraph m).Copy B)) ↔
      (∃ S : Finset (Fin (m+a-2)), S.card = m-1 ∧ B.IsClique (S : Set (Fin (m+a-2))) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ p : List (Fin (m+a-2)), p ≠ [] → (∀ w ∈ p, w ∉ S) →
          ((x :: p) ++ [y]).Nodup → ¬ ((x :: p) ++ [y]).IsChain B.Adj) ∨
      (m = 3*a ∧ Odd m ∧ ∃ A : Finset (Fin (m+a-2)), A.card = 2*a-1 ∧
        ∀ u v, B.Adj u v ↔ (u ∈ A ↔ v ∉ A)) := by
  constructor
  · obtain ⟨X,hs,_⟩ := exists_side ht
    have he := hs.equal_of_matched hM
    have hh := card_compl_add_card X
    rw [Fintype.card_fin] at hh
    have hh' := (long_graph T ht (by omega) X (fun _ _ h => hs h) (by omega)
      (m := m) (by omega)).2
    rwa [show X.card = a by omega] at hh'
  intro B
  have h₃ : 3 ≤ m := by omega
  have ext_size (S : Finset (Fin (m+a-2))) (hs : S.card = m-1) : Sᶜ.card+2 < m := by
    have := card_compl_add_card S
    rw [Fintype.card_fin] at this
    omega
  constructor
  · rintro ⟨hf,hb⟩
    rcases (matched_core T ht M hM ha hm B hb).mp hf with ⟨S,hs,hK⟩|he
    · rw [← cycle_iff_copy h₃] at hb
      exact Or.inl ⟨S,hs,hK,(absence_iff_no_ear hK hs (ext_size S hs)).mp hb⟩
    · exact Or.inr he
  · rintro (⟨S,hs,hK,hno⟩|⟨htie,ho,A,hs,hB⟩)
    · have hb : ¬Nonempty ((cycleGraph m).Copy B) := by
        rw [← cycle_iff_copy h₃]
        exact (absence_iff_no_ear hK hs (ext_size S hs)).mpr hno
      exact ⟨(matched_core T ht M hM ha hm B hb).mpr (Or.inl ⟨S,hs,hK⟩),hb⟩
    · have hb : ¬Nonempty ((cycleGraph m).Copy B) := by
        have eq : B = across A :=
          SimpleGraph.ext (funext fun u => funext fun v => propext (hB u v))
        rw [eq,← cycle_iff_copy h₃]
        exact no_odd_across _ ho
      exact ⟨(matched_core T ht M hM ha hm B hb).mpr (Or.inr ⟨htie,ho,A,hs,hB⟩),hb⟩

end TreeCycle
