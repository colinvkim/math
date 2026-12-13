import Critical.Common

/-! Finding the images of the smaller class with enough available red
neighbors. As in the rest of the argument, G is blue. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable [Fintype V] [DecidableEq V] {C : List V} {a b n : ℕ}

private lemma total_degree (G : SimpleGraph V) (x : V) :
    deg G univ x + deg Gᶜ univ x + 1 = Fintype.card V := by
  rw [deg_compl, card_erase_add_one (mem_univ _),card_univ]

/-- At most half of the omitted vertices can have red degree below n-1. -/
lemma Longest.boundary_bad (h : Longest G C) (hn : 2*n ≤ Fintype.card V + 2)
    (hc : n ≤ C.length) :
    2 * (C.toFinsetᶜ.filter fun x => deg Gᶜ univ x + 1 < n).card ≤ C.toFinsetᶜ.card := by
  let Z := C.toFinsetᶜ
  let H := Z.filter fun x => deg Gᶜ univ x + 1 < n
  change 2 * H.card ≤ Z.card
  by_contra! hf
  have hsize : C.length + Z.card = Fintype.card V := order_split h.toCircuit
  have hs : H ⊆ Z := filter_subset _ _
  have ho (x) (hx : x ∈ Z) : x ∉ C := by simpa [Z] using hx
  have hb (x) (hx : x ∈ H) :
      Z.card < 2 * deg G Z x ∧ C.length + Z.card + 2 ≤ deg G C.toFinset x + Z.card + n
        ∧ 2 ≤ deg G C.toFinset x := by
    have h₀ := (mem_filter.mp hx).2
    have h₁ := total_degree G x
    have h₂ := h.half (ho x (hs hx))
    have h₃ := deg_lt G (hs hx)
    have h₄ : deg G Z x + deg G C.toFinset x = deg G univ x :=
      deg_partition G C.toFinset x
    have hx2 : 2 ≤ deg G C.toFinset x := by omega
    refine ⟨?_,by omega,hx2⟩
    by_contra! hnz
    -- At equality the cycle neighbors alternate. No exterior neighbor
    -- can touch the cycle, so all exterior neighbors are good.
    have hsub : nb G Z x ⊆ Z \ H := by
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_nb.mp hy
      refine mem_sdiff.mpr ⟨hy, ?_⟩
      intro hyh
      have hy₀ := (mem_filter.mp hyh).2
      have hy₁ := total_degree G y
      have hy₂ := deg_lt G hy
      have hy₃ : deg G Z y + deg G C.toFinset y = deg G univ y :=
        deg_partition G C.toFinset y
      have hp := (single G x).join (single G y) hxy
      have hl := h.attachment_bound hp (by simp [hxy.ne])
        (by simp [ho x (hs hx),ho y hy]) hx2 (by omega)
      simp at hl
      omega
    have hle := card_le_card hsub
    have he := card_sdiff_add_card_eq_card hs
    change deg G Z x ≤ _ at hle
    omega
  obtain ⟨x,hx,y,hy,p,hp,hnp,sub,hl⟩ := cover_high G hs (card_pos.mp (by omega))
    (fun v hv => (hb v hv).1)
  have he (v) (hv : v ∈ p) := ho v (sub (List.mem_toFinset.mpr hv))
  have hx' := hb x hx
  have hy' := hb y hy
  have hh := h.attachment_bound hp hnp he hx'.2.2 (by omega)
  omega

lemma Longest.boundary_outside (h : Longest G C)
    (hn : 2*(a+b) ≤ Fintype.card V + 2) (hc : a+b ≤ C.length)
    (ha : a ≤ C.toFinsetᶜ.card) :
    ∃ A ⊆ C.toFinsetᶜ, A.card = a ∧ ∀ x ∈ A, b ≤ deg Gᶜ Aᶜ x := by
  have hsize := order_split h.toCircuit
  by_cases hz : C.toFinsetᶜ.card < 2*a
  · obtain ⟨A,hs,hh⟩ := exists_subset_card_eq ha
    refine ⟨A,hs,hh,?_⟩
    intro x hx
    have ho := mem_compl.mp (hs hx)
    have ht := h.half (x := x) (by simpa using ho)
    have he := deg_compl G C.toFinset x
    rw [erase_eq_of_notMem ho, h.toCircuit.card] at he
    have hsub : C.toFinset ⊆ Aᶜ :=
      fun v hv => mem_compl.mpr fun ht => mem_compl.mp (hs ht) hv
    exact (show b ≤ deg Gᶜ C.toFinset x by omega).trans (deg_mono _ _ hsub)
  · have hh := h.boundary_bad hn hc
    let H (x : V) := deg Gᶜ univ x + 1 < a + b
    have he := card_filter_add_card_filter_not (s := C.toFinsetᶜ) H
    have hgood : a ≤ (C.toFinsetᶜ.filter (fun x => ¬H x)).card := by
      unfold H at *
      omega
    obtain ⟨A,hs,hA⟩ := exists_subset_card_eq hgood
    refine ⟨A,hs.trans (filter_subset _ _),hA,?_⟩
    intro x hx
    have hg : ¬deg Gᶜ univ x + 1 < a + b := (mem_filter.mp (hs hx)).2
    have hi := deg_lt Gᶜ hx
    have hp := deg_partition Gᶜ A x
    omega

end TreeCycle
