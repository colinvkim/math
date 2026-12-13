import BistarStar.Lower
import BistarStar.Copies
import BistarStar.Index

/-! Exactly when the balanced bistar versus star formula holds. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

/-- The least order forcing the bistar in red or the star in blue.
    Theorem specification proves this interpretation for every positive n. -/
def ramsey (n : ℕ) : ℕ := sInf {p | Forces p n}

lemma crude_upper (n : ℕ) (hn : 1 ≤ n) : Forces (3*n-1) n := by
  intro V _ size G
  by_contra bad
  have h : Avoid G n := (avoid_iff hn (by omega)).mpr bad
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have cap := h.cap x
  change (side G x).card ≤ n-1 at cap
  have ord := side_rest G x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (rest G x).card by omega)
  obtain ⟨ne,na⟩ := mem_rest.mp hy
  have ccmin := h.meet ne na
  have small : cc G x y ≤ (side G x).card := deg_le _ _ _
  omega

theorem least (n : ℕ) (hn : 1 ≤ n) : IsLeast {p | Forces p n} (ramsey n) :=
  ⟨Nat.sInf_mem ⟨3*n-1,crude_upper n hn⟩,fun _ hp => Nat.sInf_le hp⟩

theorem specification (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {p | ∀ (V : Type) [Fintype V], Fintype.card V = p →
      ∀ G : SimpleGraph V, starGraph n ⊑ G ∨ bistarGraph n ⊑ Gᶜ} (ramsey n) := by
  simp_rw [← star_iff, ← bistar_iff]
  exact least n hn

theorem lower (n : ℕ) (hn : 5 ≤ n) : 5*(n-1)/2+1 ≤ ramsey n := by
  have f : Forces (ramsey n) n := (least n (by omega)).1
  exact Nat.lt_of_not_ge fun h => cycle_lower n hn (f.mono h)

theorem exact_small (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 6) : ramsey n = 2*n+1 := by
  have a := least n (by omega)
  have b : ramsey n ≤ 2*n+1 := a.2 (small_upper n hn hu)
  by_cases four : n = 4
  · subst n
    have f : Forces (ramsey 4) 4 := a.1
    have : ¬ramsey 4 ≤ 8 := fun h => eight_lower (f.mono h)
    omega
  have := lower n (by omega)
  omega

/-- Alm, Hommowun and Schneider, conjecture after Corollary 4.
    For the prescribed range n≥4 the formula holds precisely at 4, 5 and 6. -/
theorem classification (n : ℕ) (hn : 4 ≤ n) :
    ramsey n = 2*n+1 ↔ n = 4 ∨ n = 5 ∨ n = 6 := by
  constructor
  · intro e
    by_contra! h
    have := lower n (by omega)
    omega
  exact fun h => exact_small n hn (by omega)

end BistarStar
