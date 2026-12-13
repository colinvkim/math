import Critical.Clique

/-! Long-cycle critical colorings for every balanced tree.
A perfect matching allows arbitrary exterior components. In its
absence there must be a single exterior clique. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.no_connected_within TreeCycle.no_tree_across from TreeCycle.Lower

noncomputable section
namespace TreeCycle

variable {a m : ℕ}

private lemma red_bipartite {U V : Type} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {T : SimpleGraph U} {B : SimpleGraph V}
    {X : Finset U} {S : Finset V} (ht : T.IsTree) (hX : Side T X)
    (hk : B.IsClique (S : Set V)) (ho : B.IsClique (Sᶜ : Finset V))
    (h₁ : Sᶜ.card < X.card) (h₂ : Sᶜ.card < Xᶜ.card) :
    ¬T.IsContained Bᶜ := by
  have sub : Bᶜ ≤ across Sᶜ := by
    intro x y h
    obtain ⟨hne,hno⟩ := (compl_adj _ _ _).mp h
    change x ∈ Sᶜ ↔ y ∉ Sᶜ
    constructor
    · exact fun hx hy => hno (ho hx hy hne)
    · intro hy
      apply mem_compl.mpr
      intro hx
      exact hno (hk hx (by simpa using hy) hne)
  exact fun hf => TreeCycle.no_tree_across ht hX h₁ h₂ (hf.mono_right sub)

/-- Exact Ramsey number and classification in library terms.
The forbidden list in the first alternative is a simple path between
distinct clique vertices with a nonempty interior outside the clique. -/
theorem balanced_critical (T : SimpleGraph (Fin (2*a))) (ht : T.IsTree)
    (X : Finset (Fin (2*a))) (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (he : X.card = a) (ha : 2 ≤ a) (hm : 3*a ≤ m) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)} (m+a-1) ∧
    ∀ B : SimpleGraph (Fin (m+a-2)),
    (¬ Nonempty (T.Copy Bᶜ) ∧ ¬ Nonempty ((cycleGraph m).Copy B)) ↔
      (∃ S : Finset (Fin (m+a-2)), S.card = m-1 ∧ B.IsClique (S : Set (Fin (m+a-2))) ∧
        ((∃ M : T.Subgraph, M.IsPerfectMatching) ∨
          B.IsClique ((Sᶜ : Finset (Fin (m+a-2))) : Set (Fin (m+a-2)))) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ p : List (Fin (m+a-2)), p ≠ [] → (∀ w ∈ p, w ∉ S) →
          ((x :: p) ++ [y]).Nodup → ¬ ((x :: p) ++ [y]).IsChain B.Adj) ∨
      (m = 3*a ∧ Odd m ∧ ∃ A : Finset (Fin (m+a-2)), A.card = 2*a-1 ∧
        ∀ u v, B.Adj u v ↔ (u ∈ A ↔ v ∉ A)) := by
  have hX : Side T X := fun x y => hs x y
  have heq := card_compl_add_card X
  rw [Fintype.card_fin] at heq
  constructor
  · have h := (long_graph T ht (by omega) X hs (by omega) (m := m) (by omega)).2
    rwa [he] at h
  intro B
  have h₃ : 3 ≤ m := by omega
  have ext_size (S : Finset (Fin (m+a-2))) (hS : S.card = m-1) : Sᶜ.card+2 < m := by
    have := card_compl_add_card S
    rw [Fintype.card_fin] at this
    omega
  constructor
  · rintro ⟨hf,hb⟩
    by_cases hmatch : ∃ M : T.Subgraph, M.IsPerfectMatching
    · obtain ⟨M,hM⟩ := hmatch
      rcases ((matched_critical T ht M hM ha hm).2 B).mp ⟨hf,hb⟩ with ⟨S,hS,hK,hno⟩|htie
      · exact Or.inl ⟨S,hS,hK,Or.inl ⟨M,hM⟩,hno⟩
      · exact Or.inr htie
    rw [← cycle_iff_copy h₃] at hb
    have hn : 4 ≤ Fintype.card (Fin (2*a)) := by rw [Fintype.card_fin]; omega
    have hU := Fintype.card_fin (2*a)
    have hv := Fintype.card_fin (m+a-2)
    obtain ⟨hd,C,hC,hz,ho⟩ := boundary_omitted ht (by omega) hX (by omega) (by omega) hf
    have hc := order_split hC.toCircuit
    by_cases hl : m ≤ C.length
    · right
      have tie : m = 3*a := by
        by_contra hne
        obtain ⟨hd',D,hD,hz',_⟩ := few_omitted ht (by omega) hX (by omega) (by omega) hf
        exact hb (hD.all_lengths hd' hz' h₃ (hl.trans (hD.maximal _ hC.toCircuit)))
      obtain ⟨hod,A,hA,hbal⟩ := hC.spectrum hd (by rw [Nat.even_iff]; omega) hz h₃ hl hb
      have := card_compl_add_card A
      refine ⟨tie,hod,A,by omega,?_⟩
      rw [hA]
      exact fun _ _ => Iff.rfl
    have hsize : C.toFinset.card = m-1 := by rw [hC.toCircuit.card]; omega
    have hZ := hC.clique_outside hd (by omega) ht hn hX (by omega) (by omega) hf hmatch
    have hK := hC.clique_inside hd (by omega) ht hn hX (by omega) (by omega) hf hZ
    exact Or.inl ⟨C.toFinset,hsize,hK,Or.inr hZ,
      (absence_iff_no_ear hK hsize (ext_size _ hsize)).mp hb⟩
  · rintro (⟨S,hS,hK,hZ,hno⟩|⟨htie,hod,A,hA,hB⟩)
    · have hz := card_compl_add_card S
      rw [Fintype.card_fin] at hz
      constructor
      · rcases hZ with ⟨M,hM⟩|hZ
        · exact matched_no_copy hM hK (by rw [Fintype.card_fin]; omega)
        · exact red_bipartite ht hX hK hZ (by omega) (by omega)
      · rw [← cycle_iff_copy h₃]
        exact (absence_iff_no_ear hK hS (ext_size _ hS)).mpr hno
    · have eq : B = across A :=
        SimpleGraph.ext (funext fun u => funext fun v => propext (hB u v))
      have := card_compl_add_card A
      rw [Fintype.card_fin] at this
      rw [eq,← cycle_iff_copy h₃]
      exact ⟨TreeCycle.no_connected_within ht.isConnected (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; omega),no_odd_across A hod⟩

end TreeCycle
