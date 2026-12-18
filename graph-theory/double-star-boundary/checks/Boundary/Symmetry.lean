import Boundary.Copies

/-! The color reduction of Norin, Sun and Zhao, Lemma 2.3 and Theorem 2.4. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} {G : SimpleGraph V} {n m : ℕ} {x y : V}

def vote (G : SimpleGraph V) (x y z : V) : ℕ :=
  if G.Adj x y then
    if Gᶜ.Adj x z ∧ Gᶜ.Adj y z then 1 else 0
  else
    if G.Adj x z ∧ G.Adj y z then 1 else 0

lemma vote_flip (G : SimpleGraph V) (x y z : V) : vote G x y z = vote G y x z := by
  simp only [vote,G.adj_comm x y,and_comm]

def bit (G : SimpleGraph V) (v u : V) : ℕ := if G.Adj v u then 1 else 0

lemma opposite (G : SimpleGraph V) (v u w : V) :
    vote G u v w + vote G w v u + 2 * bit G v u * bit G v w ≤
      bit G v u + bit G v w := by
  simp only [vote,bit,compl_adj,G.adj_comm u v,G.adj_comm w v,G.adj_comm w u]
  by_cases vu : G.Adj v u <;> by_cases vw : G.Adj v w <;> by_cases uw : G.Adj u w <;>
    simp [vu,vw,uw] <;> grind

lemma part (G : SimpleGraph V) (v : V) (S : Finset V) :
    4 * ∑ u ∈ S, ∑ w ∈ S, vote G u v w ≤ S.card ^ 2 := by
  have le := sum_le_sum (s := S) (fun u _ =>
    sum_le_sum (s := S) (fun w _ => opposite G v u w))
  have swap : ∑ u ∈ S, ∑ w ∈ S, vote G w v u =
      ∑ u ∈ S, ∑ w ∈ S, vote G u v w := sum_comm
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, swap, ← sum_mul] at le
  zify at le ⊢
  nlinarith [sq_nonneg ((S.card : ℤ) - 2 * (∑ u ∈ S, (bit G v u : ℤ)))]

variable [Fintype V]

lemma common_sum (G : SimpleGraph V) (x y : V) :
    ∑ z : V, (if G.Adj x z ∧ G.Adj y z then 1 else 0) = cc G x y := by
  have eq : nb G (nb G univ x) y = univ.filter (fun z => G.Adj x z ∧ G.Adj y z) := by
    ext z
    simp
  rw [cc,deg,eq,card_filter]

lemma Free.cross (h : Free G n m) (size : n + 2*m + 2 ≤ Fintype.card V)
    (dx : n < deg G univ x) (dy : n < deg Gᶜ univ y) (xy : x ≠ y) :
    Fintype.card V - (n + m + 1) ≤ ∑ z : V, vote G x y z := by
  by_cases e : G.Adj x y
  · have t := h.flip.inter size (x := x) (y := y) (by simpa) (by simpa)
    simp only [vote,if_pos e]
    refine le_trans (b := cc Gᶜ x y) ?_ ?_
    · omega
    rw [← common_sum]
    exact le_of_eq (sum_congr rfl fun z _ => by split_ifs <;> rfl)
  have t := h.inter size ((G.compl_adj x y).mpr ⟨xy,e⟩).symm dy
  simp only [vote,if_neg e,common_sum]
  rw [cc_flip] at t
  omega

lemma split_votes (G : SimpleGraph V) (S : Finset V) :
    4 * ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ w : V, vote G u v w ≤
      Fintype.card V * (S.card * Sᶜ.card) := by
  have left : 4 * ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ w ∈ S, vote G u v w ≤
      Sᶜ.card * S.card ^ 2 := by
    rw [sum_comm,mul_sum]
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := Sᶜ) (fun v _ => part G v S))
  have right : 4 * ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ w ∈ Sᶜ, vote G u v w ≤
      S.card * Sᶜ.card ^ 2 := by
    rw [mul_sum]
    apply le_trans (b := ∑ _u ∈ S, Sᶜ.card ^ 2)
    · apply sum_le_sum
      intro u _
      simp_rw [vote_flip G u]
      exact part G u Sᶜ
    simp
  have pair (u v : V) : ∑ w : V, vote G u v w =
      (∑ w ∈ Sᶜ, vote G u v w) + ∑ w ∈ S, vote G u v w :=
    (sum_sdiff (f := vote G u v) (subset_univ S)).symm
  simp_rw [pair,sum_add_distrib]
  have sz : Sᶜ.card + S.card = Fintype.card V := by
    simpa only [card_univ] using card_sdiff_add_card_eq_card (subset_univ S)
  rw [← sz,mul_add]
  exact (add_le_add right left).trans_eq (by ring)

lemma Free.no_split (h : Free G n m) (size : n + 2*m + 2 ≤ Fintype.card V)
    (twice : 2*n + 2 ≤ Fintype.card V)
    (S : Finset V) (a : S.Nonempty) (b : Sᶜ.Nonempty)
    (blue : ∀ u ∈ S, n < deg G univ u) (red : ∀ v ∈ Sᶜ, n < deg Gᶜ univ v) :
    False := by
  have low := sum_le_sum (s := S) fun u hu => sum_le_sum (s := Sᶜ) fun v hv =>
    h.cross size (blue u hu) (red v hv) (by
      rintro rfl
      exact mem_compl.mp hv hu)
  simp only [sum_const, smul_eq_mul] at low
  have prod := Nat.mul_pos (card_pos.mpr a) (card_pos.mpr b)
  have gap : Fintype.card V < 4 * (Fintype.card V - (n+m+1)) := by omega
  have high := (Nat.mul_le_mul_left 4 low).trans (split_votes G S)
  apply (Nat.mul_lt_mul_of_pos_right gap prod).not_ge
  exact high.trans' (le_of_eq (by ring))

/-- At sufficiently large orders at least one color has maximum degree at most n. -/
theorem Free.symmetry (h : Free G n m) (size : n + 2*m + 2 ≤ Fintype.card V)
    (twice : 2*n + 2 ≤ Fintype.card V) :
    (∀ x, deg G univ x ≤ n) ∨ ∀ x, deg Gᶜ univ x ≤ n := by
  by_contra! no
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := no
  let S := univ.filter fun x => n < deg G univ x
  have mem (x) : x ∈ S ↔ n < deg G univ x := by simp [S]
  by_cases b : Sᶜ.Nonempty
  · apply h.no_split size twice S ⟨u,(mem u).mpr hu⟩ b (fun x hx => (mem x).mp hx)
    intro x hx
    have bad := mt (mem x).mpr (mem_compl.mp hx)
    have := total G x
    omega
  have all (x) : n < deg G univ x := (mem x).mp (by
    by_contra hx
    exact b ⟨x,mem_compl.mpr hx⟩)
  have pos : 0 < (univ.erase v).card := by
    rw [card_erase_of_mem (mem_univ v),card_univ]
    omega
  apply h.no_split size twice _ (card_pos.mp pos) ⟨v,by simp⟩ (fun x _ => all x)
  intro x hx
  have : x = v := by simpa using hx
  exact this.symm ▸ hv

/-- Avoidance as one degree cap and a floor for intersections on nonedges.
Repetitions are included in the second condition. -/
theorem reduction (G : SimpleGraph V) (size : n + 2*m + 2 ≤ Fintype.card V)
    (twice : 2*n + 2 ≤ Fintype.card V) :
    Free G n m ↔ Conditions G n m ∨ Conditions Gᶜ n m := by
  constructor
  · intro h
    exact (h.symmetry size twice).imp (h.conditions size twice) (h.flip.conditions size twice)
  · rintro (h|h)
    · exact h.excludes
    · simpa using h.excludes.flip

end Boundary
