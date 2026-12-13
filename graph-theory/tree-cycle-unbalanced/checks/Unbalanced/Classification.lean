import Unbalanced.Patterns

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {m : ℕ}

def Large (T : SimpleGraph U) (G : SimpleGraph V) (S : Finset V) (b : ℕ) : Prop :=
  (∀ v ∈ S, deg Gᶜ S v < b) ∧ Separated G S ∧ ¬Pattern T G S

/-- All constructive conditions on S together are sufficient. The
degree bound handles stars even though they have no exterior. -/
theorem avoids_of_large (ht : T.IsTree) (hs : Side T X)
    (ha : X.card = Sᶜ.card + 1) (hab : X.card < Xᶜ.card)
    (hc : S.card = m-1) (hm : X.card + 2*Xᶜ.card ≤ m)
    (cl : Large T G S Xᶜ.card) :
    ¬ T.IsContained Gᶜ ∧ ¬ HasCycle G m := by
  obtain ⟨hd,sep,forbid⟩ := cl
  refine ⟨?_,sep.no_cycle (by omega) (by omega)⟩
  intro e
  have hn := card_compl_add_card X
  by_cases hz : Sᶜ.Nonempty
  · exact forbid (pattern_of_copy sep hz (Fintype.card_pos_iff.mp (by omega)) e)
  have zero := not_nonempty_iff_eq_empty.mp hz
  rw [zero,card_empty] at ha
  obtain ⟨i,hx⟩ := card_eq_one.mp ha
  obtain ⟨f⟩ := e
  have all (j) : f j ∈ S := by
    by_contra he
    exact hz ⟨f j,mem_compl.mpr he⟩
  have hn' : 2 ≤ Fintype.card U := by omega
  have sub : Xᶜ.image f ⊆ nb Gᶜ S (f i) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨k,hk⟩ := card_pos.mp (hs.nonisolated ht hn' hj)
    obtain ⟨hk,he⟩ := mem_nb.mp hk
    have eq : k = i := mem_singleton.mp (hx ▸ hk)
    subst k
    exact mem_nb.mpr ⟨all j,f.toHom.map_rel he.symm⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective (⇑f) from f.injective')] at le
  exact (not_le.mpr (hd _ (all i))) le

/-- At the stipulated order the only alternative to a blue block of
size m-1 is the complete bipartite graph at an odd tie. -/
theorem classify (ht : T.IsTree) (hs : Side T X)
    (ha : 1 ≤ X.card) (hab : X.card < Xᶜ.card)
    (hm : X.card + 2*Xᶜ.card ≤ m)
    (hv : Fintype.card V = m+X.card-2) (G : SimpleGraph V) :
    (¬ T.IsContained Gᶜ ∧ ¬ HasCycle G m) →
      (∃ S : Finset V, S.card = m-1 ∧ Large T G S Xᶜ.card) ∨
      (m = X.card + 2*Xᶜ.card ∧ Odd m ∧
        ∃ A : Finset V, A.card = Fintype.card U-1 ∧ G = across A) := by
  rintro ⟨hf,hb⟩
  have sz := card_compl_add_card X
  have hn : 3 ≤ Fintype.card U := by omega
  obtain ⟨hd,C,hC,hz,ho⟩ := boundary_omitted ht hn hs hab.le (by omega) hf
  have hc := order_split hC.toCircuit
  by_cases long : m ≤ C.length
  · right
    have tie : m = X.card + 2*Xᶜ.card := by
      by_contra ne
      obtain ⟨hd',D,hD,hz',_⟩ := few_omitted ht (by omega) hs hab.le (by omega) hf
      exact hb (hD.all_lengths hd' hz' (by omega) (long.trans (hD.maximal _ hC.toCircuit)))
    obtain ⟨od,A,hA,he⟩ :=
      hC.spectrum hd (by rw [Nat.even_iff]; omega) hz (by omega) long hb
    have := card_compl_add_card A
    exact ⟨tie,od,A,by omega,hA⟩
  have hsize := hC.toCircuit.card
  have cap : 2*Xᶜ.card+C.toFinsetᶜ.card ≤ C.length := by omega
  have hdeg := degree_bound hC hd ht hs (by omega) hab cap hf
  obtain ⟨F,hp⟩ := pieces G C.toFinsetᶜ
  have sep := separated_of_pieces hp (fun _ hk => hp.unique_contact hC cap hdeg hk)
  exact Or.inl ⟨C.toFinset,by omega,hdeg,sep,fun p => hf (copy_of_pattern sep (by omega) p)⟩

end Unbalanced
open Unbalanced
open private TreeCycle.no_connected_within from TreeCycle.Lower

/-- Complete classification for trees with unequal sides, including
both parities, the crossing point, and the star. The small forests
on the right come from deleting the nonempty set D and then omitting
isolated vertices. The adjacency exclusions encode the contact labels. -/
theorem unbalanced_critical {a b m : ℕ}
    (T : SimpleGraph (Fin (a+b))) (ht : T.IsTree)
    (X : Finset (Fin (a+b))) (hs : ∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X))
    (he : X.card = a) (ha : 1 ≤ a) (hab : a < b) (hm : a+2*b ≤ m) :
    IsLeast {N : ℕ | ∀ B : SimpleGraph (Fin N),
      Nonempty (T.Copy Bᶜ) ∨ Nonempty ((cycleGraph m).Copy B)} (m+a-1) ∧
    ∀ B : SimpleGraph (Fin (m+a-2)),
      (¬ Nonempty (T.Copy Bᶜ) ∧ ¬ Nonempty ((cycleGraph m).Copy B)) ↔
      (∃ S : Finset (Fin (m+a-2)), S.card = m-1 ∧
        (∀ v ∈ S, (S.filter (Bᶜ.Adj v)).card < b) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ p : List (Fin (m+a-2)), p ≠ [] → (∀ w ∈ p, w ∉ S) →
          ((x :: p) ++ [y]).Nodup → ¬ ((x :: p) ++ [y]).IsChain B.Adj) ∧
        ¬ ∃ D : Finset (Fin (a+b)), D.Nonempty ∧
          ∃ f : Fin (a+b) → Fin (m+a-2), Set.InjOn f D ∧ (∀ i ∈ D, f i ∉ S) ∧
            (∀ i ∈ D, ∀ j ∈ D, T.Adj i j → Bᶜ.Adj (f i) (f j)) ∧
          (let J := Dᶜ.filter fun i => ∃ j ∈ Dᶜ, T.Adj i j
           ∃ g : Fin (a+b) → Fin (m+a-2), Set.InjOn g J ∧ (∀ i ∈ J, g i ∈ S) ∧
             (∀ i ∈ J, ∀ j ∈ D, T.Adj i j → ¬ B.Adj (g i) (f j)) ∧
             ∀ i ∈ J, ∀ j ∈ J, T.Adj i j → Bᶜ.Adj (g i) (g j))) ∨
      (m = a+2*b ∧ Odd m ∧ ∃ A : Finset (Fin (m+a-2)), A.card = a+b-1 ∧
         ∀ u v, B.Adj u v ↔ (u ∈ A ↔ v ∉ A)) := by
  have hX : Side T X := fun _ _ h => hs _ _ h
  have sz := card_compl_add_card X
  rw [Fintype.card_fin] at sz
  have hY : Xᶜ.card = b := by omega
  constructor
  · have h := (long_graph T ht (by omega) X hs (by omega) (m := m) (by omega)).2
    rwa [he] at h
  intro B
  have eqf (S : Finset (Fin (m+a-2))) (v) :
      S.filter (Bᶜ.Adj v) = nb Bᶜ S v := by
    ext
    rw [mem_filter,mem_nb]
  have eqd (D : Finset (Fin (a+b))) :
      (Dᶜ.filter fun i => ∃ j ∈ Dᶜ, T.Adj i j) = Unbalanced.support T D := by
    ext
    simp only [mem_filter,Unbalanced.mem_support,mem_compl]
  simp_rw [eqf,eqd]
  rw [← cycle_iff_copy (by omega : 3 ≤ m)]
  constructor
  · intro h
    have res := classify (m := m) ht hX (by omega) (by omega) (by omega)
      (by rw [Fintype.card_fin]; omega) B h
    rw [he,hY,Fintype.card_fin] at res
    rcases res with ⟨S,hS,hd,sep,forbid⟩|⟨tie,od,A,hA,hB⟩
    · exact Or.inl ⟨S,hS,hd,sep,forbid⟩
    · refine Or.inr ⟨tie,od,A,hA,?_⟩
      rw [hB]
      exact fun _ _ => Iff.rfl
  rintro (⟨S,hS,hd,sep,forbid⟩|⟨tie,od,A,hA,hB⟩)
  · have := card_compl_add_card S
    rw [Fintype.card_fin] at this
    exact avoids_of_large ht hX (by omega) (by omega) hS (by omega)
      (by rw [hY]; exact ⟨hd,sep,forbid⟩)
  · have eq : B = across A :=
      SimpleGraph.ext (funext fun u => funext fun v => propext (hB u v))
    have := card_compl_add_card A
    rw [Fintype.card_fin] at this
    rw [eq]
    exact ⟨TreeCycle.no_connected_within ht.isConnected
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega),no_odd_across A od⟩

end TreeCycle
