import Critical.Boundary

/-! At quarter density, every *nonspanning* longest cycle spans
strictly more than a quarter of its squared order in edges. -/

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace TreeCycle
variable {V : Type} {G : SimpleGraph V}
variable [DecidableEq V] {C : List V}

private lemma boundary_incident (h : Longest G C) (hc : 4 ≤ C.length)
    (Z : Finset V) (ho : ∀ z ∈ Z, z ∉ C) (hpos : 0 < Z.card)
    (hz : Z.card < C.length) :
    2 * mass G Z + 4 * (∑ x ∈ Z, deg G C.toFinset x) <
      Z.card * (2 * C.length + Z.card) := by
  have hn := card_pos.mp hpos
  by_cases hs : Z.card ≤ 2
  · have hsum : ∑ x ∈ Z, (2 * deg G Z x + 4 * deg G C.toFinset x) <
        ∑ _x ∈ Z, (2*C.length + Z.card) := by
      apply sum_lt_sum
      · intro x hx
        have := h.half (ho x hx)
        have := deg_lt G hx
        omega
      by_contra! hf
      obtain ⟨x,hx⟩ := hn
      have hb := hf x hx
      have ht := h.half (ho x hx)
      have hl := deg_lt G hx
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < deg G Z x by omega)
      obtain ⟨hy,hxy⟩ := mem_nb.mp hy
      have hyb := hf y hy
      have hyl := deg_lt G hy
      have hp := (single G x).join (single G y) hxy
      have hgap := h.attachment_bound hp (by simp [hxy.ne])
        (by simp [ho x hx,ho y hy]) (by omega) (by omega)
      simp at hgap
      omega
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,smul_eq_mul] at hsum
    exact hsum
  let heavy (x : V) := C.length < 4 * deg G C.toFinset x
  let H := Z.filter heavy
  have hu (v) (hv : v ∈ Z) : deg G H v ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ha⟩ := mem_nb.mp hx
    obtain ⟨hy,hb⟩ := mem_nb.mp hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    by_contra hne
    have hp : Route G [x,v,y] x y := ((single G x).join (single G v) ha.symm).join
      (single G y) hb
    have hn : [x,v,y].Nodup := by simp [hne, ha.symm.ne, hb.ne]
    have hs := h.pack hc hp hn (by simp [ho _ hx,ho _ hv,ho _ hy]) rfl
    unfold heavy at hx' hy'
    omega
  have hh : ∑ x ∈ H, deg G Z x ≤ Z.card := by
    rw [cross_flip]
    simpa using sum_le_card_nsmul Z (deg G H) 1 hu
  have hsum : ∑ x ∈ Z, (2 * deg G Z x + 4 * deg G C.toFinset x + 2) <
      ∑ x ∈ Z, (2*C.length + Z.card + 2 * (if heavy x then deg G Z x else 0)) := by
    apply sum_lt_sum_of_nonempty hn
    intro x hx
    have ht := h.half (ho _ hx)
    have hl := deg_lt G hx
    split
    · omega
    · rename_i he
      unfold heavy at he
      omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul,
    sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← sum_filter] at hsum
  unfold mass
  have ht := hsum.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hh) _)
  rw [mul_comm Z.card 2] at ht
  exact Nat.lt_of_add_lt_add_right ht

lemma Longest.boundary_inside [Fintype V] (h : Longest G C) (hb : Quarter G)
    (hc : 4 ≤ C.length) (hp : 0 < C.toFinsetᶜ.card) (hz : C.toFinsetᶜ.card < C.length) :
    C.length * C.length < 2 * mass G C.toFinset := by
  have hi := boundary_incident h hc C.toFinsetᶜ (fun z hz => by simpa using hz) hp hz
  rw [cross_flip] at hi
  have hpart := mass_partition G C.toFinset
  unfold Quarter at hb
  rw [← order_split h.toCircuit] at hb
  nlinarith only [hi,hpart,hb]

end TreeCycle
