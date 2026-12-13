import Labels.Scales
import Labels.Ends

/-!
The integer event estimate used in §5, the two vertex-linkage applications
from §7, and arithmetic from §§7, 13 and 14. The transformation between
graph paths and events and the analytical linkage argument are written proofs.
-/

namespace BondyLocke

/-- Use ε = 1/m, with at most B groups per maximal arch. -/
theorem event_bound {α : Type*} [Fintype α] [DecidableEq α]
    {m B w : ℕ} (hm : 0 < m) (hB : 0 < B)
    (hr : threshold (4 * m * B) ≤ Fintype.card α)
    (es : List (Event α)) (hw : weight es ≤ B * w) :
    ∃ x y c, Plan x y es c ∧ 2 * m * c ≤ w := by
  obtain ⟨x, y, c, hp, hc⟩ := schedule (by positivity) hr es
  refine ⟨x, y, c, hp, Nat.le_of_mul_le_mul_left (c := 2 * B) ?_ (by positivity)⟩
  linarith

namespace Link

variable {α : Type*} [DecidableEq α] {V X Y : Finset α} {E : Finset (α × α)}
  {a b : α} {k : ℕ}

/-- Both invocations of Menger in the strict overlap theorem. -/
theorem both_linkages (h : Connected V E k) (ha : a ∈ V) (hb : b ∈ V)
    (hne : a ≠ b) (hk : 10^8 + 2 ≤ k) :
    Internal V E a b k ∧
      ∀ X Y, X ⊆ V \ {a, b} → Y ⊆ V \ {a, b} →
        10^8 ≤ X.card → 10^8 ≤ Y.card → Linkage (V \ {a, b}) E X Y (10^8) := by
  refine ⟨LinkedEndpoints h ha hb hne (by omega), ?_⟩
  intro X Y hx hy hX hY
  have hcard : ({a, b} : Finset α).card ≤ 2 := by
    simpa using Finset.card_insert_le a ({b} : Finset α)
  exact h.link hx hy (by omega) hX hY

end Link

/-- After deleting at most 2·10^8 unit edge weights from an arm, enough
weight remains. The assumptions use the total and the *other* two arms. -/
theorem arm_weight {u v w n : ℕ} (hn : 10^50 ≤ n)
    (ht : (10^30 - 1) * n ≤ 10^30 * (u + v + w))
    (hp : 3 * 10^30 * (v + w) ≤ (2 * 10^30 + 3) * n) :
    (10^30 - 9) * n ≤ 3 * 10^30 * (u - 2 * 10^8) := by omega

/-- Scale weights by 3·10^30. Then d = (10^30 - 9)n. If the cycle has
scaled weight at most 3·10^30 times its overlap, that overlap suffices. -/
theorem gain {d n c y : ℕ} (hd : d = (10^30 - 9) * n)
    (hy : (2 * 10^20 + 1) * d < 10^20 * y) (hc : y ≤ 3 * 10^30 * c) :
    (2 * 10^30 + 3) * n < 3 * 10^30 * c := by omega

/-- Clear a common denominator in the two instances of (9) and one test
of (12). The rest of the measure argument is in the paper. -/
theorem cut_cost {k d u v : ℕ} (hd : 0 < d) (hk : 10^16 * k ≤ d)
    (hp : (4096 - 64) * u ≤ 4 * (64 * d + 4096 * 10^5 * k))
    (hm : (4096 - 64) * v ≤ 4 * (64 * d + 4096 * 10^5 * k)) :
    100 * (k + u + v) < 13 * d ∧
    4 * (d - 44 * k - 5 * (k + u + v)) > d ∧ 4 * 198 * k < d := by omega

end BondyLocke
