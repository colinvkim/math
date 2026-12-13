import Stability.Stars
import Stability.Bridge

/-! The minimum achievable degree bound after deleting O(n) vertices. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle.Stability
open TreeCycle.Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X D : Finset U} {S Z : Finset V} {C : List V}
variable {m k r : ℕ}

/-- A bound after at most K deletions in every avoiding coloring
whose exterior budget is k. The subtraction truncates at zero.
Small orders are included as well. -/
def Bounded (T : SimpleGraph U) (k d K : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) (l : ℕ),
    3 ≤ l → Fintype.card W + 1 - l = k → ¬T.IsContained Bᶜ → ¬HasCycle B l →
    ∃ A : Finset W, A.card ≤ K ∧ ∀ v ∈ Aᶜ, deg Bᶜ Aᶜ v ≤ d

variable {d : ℕ}

omit [Fintype V] in
/-- Removing fewer vertices than the order of the residual forest suffices. -/
theorem Free.drop (hf : Free T G S k) (hr : Reducible T k (d+1)) (v₀ : V) :
    ∃ A ⊆ S, A.card ≤ Fintype.card U ∧ ∀ v ∈ S \ A, deg G (S \ A) v ≤ d := by
  obtain ⟨D,hi,hk,hs⟩ := hr
  have h : ¬Robust G S (d+1) Dᶜ.card := fun b => hf D hi hk (hs.place b v₀)
  unfold Robust at h
  push Not at h
  obtain ⟨A,ha,hc,h⟩ := h
  exact ⟨A,ha,hc.le.trans Dᶜ.card_le_univ,fun v hv => Nat.le_of_lt_succ (h v hv)⟩

/-- The positive direction uses the same deletion cap for every budget,
tree, and target length at the specified order of the tree. -/
theorem bounded_of_reducible (ht : T.IsTree) (hn : 3 ≤ Fintype.card U)
    (hr : Reducible T k (d+1)) : Bounded T k d (4 * Fintype.card U - 1) := by
  intro W _ _ B l hl hk hf hb
  by_cases small : Fintype.card W < 4 * Fintype.card U
  · exact ⟨univ,by rw [card_univ]; omega,by simp⟩
  obtain ⟨X,hs,hx⟩ := exists_side ht
  rcases stability ht hn hs hx hl (by omega) hf hb with h|⟨S,hS,h⟩
  · have he := h.1
    omega
  rw [hk] at h
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
  obtain ⟨A,_,ha,hd⟩ := h.drop hr w
  refine ⟨Sᶜ ∪ A,(card_union_le _ _).trans (by omega),?_⟩
  rw [show (Sᶜ ∪ A)ᶜ = S \ A by ext; simp]
  exact hd

end TreeCycle.Stability
