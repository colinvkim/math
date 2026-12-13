import TreeCycle.Attachment

/-! Double counting the ordered pairs across directed cycle edges. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {D Z : Finset V} {x v : V}

lemma mass_compl (G : SimpleGraph V) (D : Finset V) :
    mass G D + mass Gᶜ D + D.card = D.card * D.card := by
  classical
  have eq (x) (hx : x ∈ D) : deg G D x + deg Gᶜ D x + 1 = D.card := by
    rw [deg_compl]
    exact card_erase_add_one hx
  have h := sum_const_nat eq
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, mass] using h

/-- Positions with no blue neighbor in D. -/
def clearSet (G : SimpleGraph V) (S D : Finset V) : Finset V :=
  S.filter fun v => deg G D v = 0

lemma mem_clear {S : Finset V} :
    v ∈ clearSet G S D ↔ v ∈ S ∧ ∀ x ∈ D, ¬G.Adj v x := by
  simp only [clearSet, mem_filter, deg_zero]

def miss (G : SimpleGraph V) (D : Finset V) (v : V) : ℕ :=
  if deg G D v = 0 then 1 else 0

lemma miss_sum (G : SimpleGraph V) (S D : Finset V) :
    ∑ v ∈ S, miss G D v = (clearSet G S D).card := (card_filter _ _).symm

variable [DecidableEq V] {C : List V}

def pairCount (G : SimpleGraph V) (C : List V) (D : Finset V) : ℕ :=
  ∑ v ∈ C.toFinset, deg G D v * deg G D (C.formPerm v)

lemma pairCount_eq (G : SimpleGraph V) (C : List V) (D : Finset V) :
    pairCount G C D = ∑ x ∈ D, ∑ y ∈ D,
      (C.toFinset.filter fun v => G.Adj x v ∧ G.Adj y (C.formPerm v)).card := by
  unfold pairCount
  simp_rw [deg_sum, sum_mul, mul_sum, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro v _
  rw [adj_comm (G := G) v x, adj_comm (G := G) (C.formPerm v) y]
  split_ifs <;> simp_all

lemma Longest.pair_bound (h : Longest G C) (ho : ∀ x ∈ D, x ∉ C) :
    pairCount G C D + mass G D + D.card ≤ D.card * D.card := by
  suffices he : pairCount G C D ≤ mass Gᶜ D by
    have := mass_compl G D
    omega
  rw [pairCount_eq,mass]
  apply sum_le_sum
  intro x hx
  rw [deg_sum]
  apply sum_le_sum
  intro y hy
  split
  · apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu, ha, hc⟩ := mem_filter.mp hu
    obtain ⟨hv, hb, hd⟩ := mem_filter.mp hv
    exact h.unique_pair (ho x hx) (ho y hy) (List.mem_toFinset.mp hu)
      (List.mem_toFinset.mp hv) ha hb hc hd
  · rename_i hn
    apply Nat.le_zero.mpr
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hv, ha, hb⟩ := mem_filter.mp hv
    exact hn (h.opposite (List.mem_toFinset.mp hv) (ho x hx) (ho y hy) ha hb)

/-- A cycle edge with neither endpoint clear produces at least one pair. -/
lemma Longest.covered (h : Longest G C) (ho : ∀ x ∈ D, x ∉ C) :
    C.length + D.card ≤ D.card * D.card + 2 * (clearSet G C.toFinset D).card := by
  have hb : ∑ _v ∈ C.toFinset, 1 ≤ ∑ v ∈ C.toFinset,
      (deg G D v * deg G D (C.formPerm v) + miss G D v + miss G D (C.formPerm v)) := by
    apply sum_le_sum
    intro v _
    unfold miss
    split_ifs <;> first | omega | exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ‹_› ‹_›)
  rw [sum_const, smul_eq_mul, mul_one, h.toCircuit.card, sum_add_distrib, sum_add_distrib,
    sum_step, miss_sum] at hb
  have hp := h.pair_bound ho
  unfold pairCount at hp
  omega

/-- Only the clear positions and at most one position per parent can
precede an internal vertex of degree greater than half the cycle order. -/
lemma Longest.internal (h : Longest G C) (ho : ∀ x ∈ D, x ∉ C) :
    2 * mass G C.toFinset ≤ C.length * C.length +
      C.length * (D.card + (clearSet G C.toFinset D).card) := by
  let c := C.length
  let F (v : V) := deg G C.toFinset (C.formPerm v)
  let H := C.toFinset.filter fun v => c < 2 * F v
  let A (x : V) := H.filter (G.Adj x)
  have hA (x) (hx : x ∈ D) : (A x).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu, ha⟩ := mem_filter.mp hu
    obtain ⟨hv, hb⟩ := mem_filter.mp hv
    obtain ⟨hu, hu'⟩ := mem_filter.mp hu
    obtain ⟨hv, hv'⟩ := mem_filter.mp hv
    by_contra hne
    have hs := h.successor_sum (ho x hx) (List.mem_toFinset.mp hu)
      (List.mem_toFinset.mp hv) hne ha hb
    change F u + F v ≤ c at hs
    omega
  have sub : H ⊆ D.biUnion A ∪ clearSet G C.toFinset D := by
    intro v hv
    by_cases hc : v ∈ clearSet G C.toFinset D
    · exact mem_union_right _ hc
    have hm := (mem_filter.mp hv).1
    rw [mem_clear, not_and] at hc
    have ha := hc hm
    push Not at ha
    obtain ⟨x,hx,hxv⟩ := ha
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hv,hxv.symm⟩⟩)
  have hH : H.card ≤ D.card + (clearSet G C.toFinset D).card := by
    have ha := sum_le_card_nsmul D (fun x => (A x).card) 1 hA
    rw [smul_eq_mul,mul_one] at ha
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_biUnion_le.trans ha) _))
  have hS : ∑ v ∈ C.toFinset, 2 * deg G C.toFinset (C.formPerm v) ≤
      ∑ v ∈ C.toFinset, (c + c * (if c < 2 * F v then 1 else 0)) := by
    apply sum_le_sum
    intro v _
    have hb : F v ≤ c := (deg_le _ _ _).trans h.toCircuit.card.le
    change 2 * F v ≤ _
    split <;> omega
  rw [← mul_sum, sum_step C (deg G C.toFinset), sum_add_distrib, sum_const, smul_eq_mul,
    h.toCircuit.card, ← mul_sum, ← card_filter] at hS
  exact hS.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c hH) _)

private lemma local_cost {s t z a b : ℕ} (hs : s ≤ z) (ht : t ≤ z)
    (ha : a ≤ s) (hb : b ≤ t) :
    s + t ≤ 1 + s * t + z * (if a = 0 then 1 else 0) + z * (if b = 0 then 1 else 0) := by
  by_cases h1 : s = 0
  · have h0 : a = 0 := by omega
    simp only [h0,if_true,mul_one]
    omega
  by_cases h2 : t = 0
  · have h0 : b = 0 := by omega
    simp only [h0,if_true,mul_one]
    omega
  have he : s + t ≤ 1 + s * t := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    simp only [Nat.succ_eq_add_one]
    nlinarith [Nat.zero_le (u * v)]
  omega

lemma Longest.exterior (h : Longest G C) (ho : ∀ x ∈ Z, x ∉ C) (hs : D ⊆ Z) :
    2 * (∑ v ∈ C.toFinset, deg G Z v) + mass G Z + Z.card ≤
      C.length + Z.card * Z.card + 2 * Z.card * (clearSet G C.toFinset D).card := by
  have hb : ∑ v ∈ C.toFinset, (deg G Z v + deg G Z (C.formPerm v)) ≤
      ∑ v ∈ C.toFinset, (1 + deg G Z v * deg G Z (C.formPerm v) +
        Z.card * miss G D v + Z.card * miss G D (C.formPerm v)) :=
    sum_le_sum fun v _ => local_cost (deg_le _ _ _) (deg_le _ _ _)
      (deg_mono _ _ hs) (deg_mono _ _ hs)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h.toCircuit.card,
    ← mul_sum] at hb
  rw [sum_step C (deg G Z), sum_step C (miss G D), miss_sum] at hb
  have hp := h.pair_bound ho
  unfold pairCount at hp
  rw [mul_assoc 2]
  omega

end TreeCycle
