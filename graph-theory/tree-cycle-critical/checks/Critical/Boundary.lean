import Critical.Outside

/-! The critical order 2n-2 still forces a cycle missing fewer than a
vertices. The original Hall construction applies with the new estimates. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.place TreeCycle.combine from TreeCycle.Hall

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {U : Type} {T : SimpleGraph U} [Fintype U] [Fintype V]

section
variable [DecidableEq U] [DecidableEq V] {X : Finset U} {C : List V}

theorem Longest.boundary_embed (h : Longest G C) (hb : Quarter G)
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card U)
    (hs : Side T X) (hx : X.card ≤ Xᶜ.card)
    (hnv : 2 * Fintype.card U ≤ Fintype.card V + 2)
    (hc : Fintype.card U ≤ C.length) (hz : C.toFinsetᶜ.card < C.length)
    (ha : X.card ≤ C.toFinsetᶜ.card) : T.IsContained Gᶜ := by
  have hsize := card_compl_add_card X
  obtain ⟨A,hA,he,hd⟩ := h.boundary_outside (a := X.card) (b := Xᶜ.card)
    (by omega) (by omega) ha
  obtain ⟨f,hf,hi⟩ := TreeCycle.place he (hs.pos ht hn)
  let d (y : ↥(Xᶜ)) := deg T X y.val
  let D (y : ↥(Xᶜ)) := (nb T X y.val).image f
  let t (y : ↥(Xᶜ)) := Aᶜ.filter fun v => ∀ w ∈ D y, Gᶜ.Adj v w
  have hD (y) : D y ⊆ A := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact hf _ (mem_nb.mp hx).1
  have hcard (y) : (D y).card = d y := by
    apply card_image_iff.mpr
    exact hi.mono (show (↑(nb T X y.val) : Set U) ⊆ X from fun _ h => (mem_nb.mp h).1)
  have hl (y) (hy : d y = 1) : Fintype.card ↥(Xᶜ) ≤ (t y).card := by
    obtain ⟨w,hw⟩ := card_eq_one.mp ((hcard y).trans hy)
    have hwA := hD y (show w ∈ D y by simp [hw])
    rw [Fintype.card_coe]
    apply le_trans (hd w hwA)
    apply card_le_card
    intro v hv
    obtain ⟨hv,had⟩ := mem_nb.mp hv
    exact mem_filter.mpr ⟨hv,by simpa [hw] using had.symm⟩
  have hm (y) (hy : 2 ≤ d y) : X.card ≤ ((t y).card + 1) * (d y - 1) := by
    have sub : D y ⊆ C.toFinsetᶜ := (hD y).trans hA
    have hb' := h.boundary_common hb ha (by omega) hz sub (by rw [hcard]; exact hy)
    rw [hcard] at hb'
    have hs' : clearSet G C.toFinset (D y) ⊆ t y := by
      intro v hv
      obtain ⟨hv,hclear⟩ := mem_clear.mp hv
      refine mem_filter.mpr ⟨mem_compl.mpr fun e => mem_compl.mp (hA e) hv, ?_⟩
      intro w hw
      rw [compl_adj]
      exact ⟨fun e => mem_compl.mp (sub hw) (e ▸ hv),hclear w hw⟩
    exact hb'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_card hs') 1))
  obtain ⟨g,hg,hg'⟩ := assign t d X.card
    (fun y => hs.nonisolated ht hn y.property) (hs.excess ht hn) hl hm
  refine TreeCycle.combine hs hf hi hg (fun y => (mem_filter.mp (hg' y)).1) ?_
  intro y x hxy
  exact (mem_filter.mp (hg' y)).2 _ (mem_image_of_mem f hxy)

end

private lemma boundary_arithmetic {N n E R : ℕ} (hn : 3 ≤ n) (hN : 2*n ≤ N + 2)
    (ht : E + R + N = N*N) (hs : R ≤ (n-2)*N) :
    (N-n+2-1)*N ≤ E ∧ N*N ≤ 2*E := by
  have h₁ : n-2+2 = n := by omega
  have h₂ : N-n+2-1+n = N+1 := by omega
  constructor
  · nlinarith only [ht,hs,congrArg (· * N) h₁,congrArg (· * N) h₂]
  · nlinarith only [ht,hs,congrArg (· * N) h₁,Nat.mul_le_mul_right N hN]

lemma boundary_long (ht : T.IsTree) (hn : 3 ≤ Fintype.card U)
    (hN : 2 * Fintype.card U ≤ Fintype.card V + 2) (hf : ¬ T.IsContained Gᶜ) :
    Quarter G ∧ ∃ C, Longest G C ∧ Fintype.card V - Fintype.card U + 2 ≤ C.length := by
  have hp : 0 < Fintype.card V := by omega
  haveI : Nonempty V := Fintype.card_pos_iff.mp hp
  have hs := Erdos548.tree_free_edge_bound T ht (by omega) Gᶜ hp hf
  have hr : mass Gᶜ univ ≤ (Fintype.card U - 2)*Fintype.card V := by
    rw [mass_univ, edgeFinset_card, ← Nat.card_eq_fintype_card]
    exact hs
  have hm := mass_compl G univ
  rw [card_univ] at hm
  obtain ⟨he,hd⟩ := boundary_arithmetic hn hN hm hr
  rw [mass_univ] at he
  obtain ⟨v,p,hp,hl⟩ := UnsolvedMath.LongCycle.long_cycle_of_edge_density
    V G (Fintype.card V - Fintype.card U + 2) (by omega) he
  obtain ⟨C,hc,hcl⟩ := of_walk p hp
  obtain ⟨D,hD,hDl⟩ := longest_exists hc
  exact ⟨hd,D,hD,by omega⟩

/-- Circumference bound. Holds without any parity condition. -/
theorem boundary_omitted [DecidableEq V] [DecidableEq U] {X : Finset U}
    (ht : T.IsTree) (hn : 3 ≤ Fintype.card U)
    (hs : Side T X) (hx : X.card ≤ Xᶜ.card)
    (hN : 2 * Fintype.card U ≤ Fintype.card V + 2) (hf : ¬ T.IsContained Gᶜ) :
    Quarter G ∧ ∃ C, Longest G C ∧ C.toFinsetᶜ.card < C.length ∧
      C.toFinsetᶜ.card < X.card := by
  obtain ⟨hd,C,hc,hl⟩ := boundary_long ht hn hN hf
  have ho := order_split hc.toCircuit
  have hz : C.toFinsetᶜ.card < C.length := by omega
  refine ⟨hd,C,hc,by omega,?_⟩
  by_contra! ha
  exact hf (hc.boundary_embed hd ht (by omega) hs hx hN (by omega) hz ha)

end TreeCycle
