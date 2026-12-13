import Critical.Peel

/-! A matched tree forces a precise description in the long-cycle
regime. The exceptional bipartite coloring requires an odd tie. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.no_connected_within from TreeCycle.Lower

noncomputable section
namespace TreeCycle

variable {U V : Type} {T : SimpleGraph U} {B : SimpleGraph V} {M : T.Subgraph}
variable {a m : ℕ}

private lemma clique_or_split [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (ht : T.IsTree) (hM : M.IsPerfectMatching)
    (ha : 2 ≤ a) (hn : Fintype.card U = 2*a)
    (hm : 3*a ≤ m) (hv : Fintype.card V = m+a-2)
    (hf : ¬ T.IsContained Bᶜ) (hb : ¬ HasCycle B m) :
    (∃ S : Finset V, S.card = m-1 ∧ B.IsClique (S : Set V)) ∨
    (m = 3*a ∧ Odd m ∧ ∃ A : Finset V, A.card = 2*a-1 ∧ B = across A) := by
  obtain ⟨X,hs,he,l,hl,t,hty,r,hr,hlf,hp⟩ := matched_pendant ht (by omega) hM
  have hsize := card_compl_add_card X
  obtain ⟨hd,C,hC,hz,ho⟩ := boundary_omitted ht (by omega) hs he.le (by omega) hf
  have hv' := order_split hC.toCircuit
  by_cases hc : m ≤ C.length
  · right
    have tie : m = 3*a := by
      by_contra heq
      obtain ⟨hd,D,hD,hz',_⟩ := few_omitted ht (by omega) hs he.le (by omega) hf
      -- The two cycles have the same length by maximality.
      exact hb (hD.all_lengths hd hz' (by omega) (hc.trans (hD.maximal _ hC.toCircuit)))
    obtain ⟨hod,A,hA,hbal⟩ := hC.spectrum hd (by rw [Nat.even_iff]; omega)
      hz (by omega) hc hb
    have := card_compl_add_card A
    exact ⟨tie,hod,A,by omega,hA⟩
  left
  refine ⟨C.toFinset,by rw [hC.toCircuit.card]; omega,?_⟩
  by_contra hnc
  have hnC : 3*C.toFinsetᶜ.card+2 ≤ C.length := by omega
  obtain ⟨u,hu,w,hw,x,hx,huw,hux,hsp⟩ := hC.stem hd hnC (by omega) hnc
  have hdeg : 2 ≤ deg T X t := by
    rw [deg,hp,card_insert_of_notMem (by simpa using (mem_erase.mp hr).1.symm),card_singleton]
  exact hf (hC.peel hd hnC ht (by omega) hs he (by omega) hl hty hr hlf hdeg (Or.inl hp)
    hu hw hx huw hux hsp)

/-- Among blue C_m-free graphs at the critical order, with m ≥ 3a,
the red complement avoids a tree on 2a vertices with a perfect
matching exactly in the two displayed cases. No parity restriction. -/
theorem matched_core (T : SimpleGraph (Fin (2*a))) (ht : T.IsTree)
    (M : T.Subgraph) (hM : M.IsPerfectMatching)
    (ha : 2 ≤ a) (hm : 3*a ≤ m)
    (B : SimpleGraph (Fin (m+a-2))) (hb : ¬ Nonempty ((cycleGraph m).Copy B)) :
    ¬ Nonempty (T.Copy Bᶜ) ↔
      (∃ S : Finset (Fin (m+a-2)), S.card = m-1 ∧ B.IsClique (S : Set (Fin (m+a-2)))) ∨
      (m = 3*a ∧ Odd m ∧ ∃ A : Finset (Fin (m+a-2)), A.card = 2*a-1 ∧
        ∀ u v, B.Adj u v ↔ (u ∈ A ↔ v ∉ A)) := by
  constructor
  · intro hf
    rw [← cycle_iff_copy (by omega : 3 ≤ m)] at hb
    rcases clique_or_split ht hM ha (Fintype.card_fin _) hm (Fintype.card_fin _) hf hb with
      h|⟨he,ho,A,hs,hB⟩
    · exact Or.inl h
    · right
      refine ⟨he,ho,A,hs,?_⟩
      rw [hB]
      exact fun _ _ => Iff.rfl
  · rintro (⟨S,hs,hS⟩|⟨he,_,A,hs,hB⟩)
    · have hcard := card_compl_add_card S
      rw [Fintype.card_fin] at hcard
      exact matched_no_copy hM hS (by rw [Fintype.card_fin]; omega)
    · have eq : B = across A := SimpleGraph.ext (funext fun u => funext fun v => propext (hB u v))
      have hcard := card_compl_add_card A
      rw [Fintype.card_fin] at hcard
      rw [eq]
      exact TreeCycle.no_connected_within ht.isConnected
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)

end TreeCycle
