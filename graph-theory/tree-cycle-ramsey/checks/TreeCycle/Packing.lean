import TreeCycle.Arcs
import TreeCycle.Common

/-!
A density transfer to a longest cycle. Heavy exterior vertices have
disjoint open exterior neighborhoods. This follows by shifting their
attachments by zero, one, two and three places along the cycle.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable [DecidableEq V] {C p : List V} {x y u : V}

lemma step_mem (hu : u ∈ C) : C.formPerm u ∈ C :=
  List.formPerm_apply_mem_of_mem hu

lemma Longest.avoid_jump (h : Longest G C) (hp : Route G p x y) (hn : p.Nodup)
    (ho : ∀ z ∈ p, z ∉ C) (hu : u ∈ C) (hx : G.Adj x u)
    (j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p.length) (hjc : j < C.length) :
    ¬G.Adj y ((C.formPerm ^ j) u) := by
  intro hy
  obtain ⟨l, hr, hc⟩ := h.toCircuit.start hu
  let w := (C.formPerm ^ j) u
  have hidx : (u :: l).idxOf w = j := by
    unfold w
    rw [List.formPerm_eq_of_isRotated h.nd hr, List.formPerm_pow_apply_head u l hc.nd,
      hc.nd.idxOf_getElem, Nat.mod_eq_of_lt (by rw [← hr.perm.length_eq]; exact hjc)]
  have hw : w ∈ C := by
    apply hr.perm.mem_iff.mpr
    rw [← List.idxOf_lt_length_iff, hidx, ← hr.perm.length_eq]
    exact hjc
  have hne : w ≠ u := by
    intro he
    rw [he,List.idxOf_cons_self] at hidx
    omega
  have hh := (h.gap hp.rev (by simpa) (by simpa) hy hx hw hne hr hc).1
  rw [List.length_reverse,hidx] at hh
  omega

/-- If two outside vertices have a common outside neighbor, the four
shifted attachment sets pack into the positions of the cycle. -/
lemma Longest.pack (h : Longest G C) (hc : 4 ≤ C.length)
    (hp : Route G p x y) (hn : p.Nodup) (ho : ∀ z ∈ p, z ∉ C) (hl : p.length = 3) :
    2 * deg G C.toFinset x + 2 * deg G C.toFinset y ≤ C.length := by
  let f (a v : V) : ℕ := if G.Adj a v then 1 else 0
  let s := C.formPerm
  have h2 (v) (hv : v ∈ C) (hx : G.Adj x v) : ¬G.Adj y (s (s v)) := by
    simpa [s,sq] using h.avoid_jump hp hn ho hv hx 2 (by decide) (by omega) (by omega)
  have h3 (v) (hv : v ∈ C) (hx : G.Adj x v) : ¬G.Adj y (s (s (s v))) := by
    simpa [s,pow_succ',sq] using h.avoid_jump hp hn ho hv hx 3 (by decide) (by omega) (by omega)
  have h1 (v) (hv : v ∈ C) (hx : G.Adj x v) : ¬G.Adj y (s v) := by
    simpa [s] using h.avoid_jump hp hn ho hv hx 1 (by decide) (by omega) (by omega)
  have hb : ∑ v ∈ C.toFinset, (f x v + f x (s v) + f y (s (s v)) + f y (s (s (s v)))) ≤
      ∑ _v ∈ C.toFinset, 1 := by
    apply sum_le_sum
    intro v hv
    have hv := List.mem_toFinset.mp hv
    have hs : s v ∈ C := step_mem hv
    by_cases ha : G.Adj x v
    · have he : ¬G.Adj x (s v) := h.separated hv (ho _ hp.left) ha
      simp [f,ha,he,h2 v hv ha,h3 v hv ha]
    by_cases ha' : G.Adj x (s v)
    · simp [f,ha,ha',h1 _ hs ha',h2 _ hs ha']
    by_cases he : G.Adj y (s (s v))
    · have hf : ¬G.Adj y (s (s (s v))) := h.separated (step_mem hs) (ho _ hp.right) he
      simp [f,ha,ha',he,hf]
    simp [f,ha,ha',he]
    split <;> omega
  have shift (g : V → ℕ) : ∑ v ∈ C.toFinset, g (s v) = ∑ v ∈ C.toFinset, g v := sum_step C g
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h.toCircuit.card] at hb
  rw [shift (f x), shift (fun v => f y (s (s v))), shift (fun v => f y (s v)),
    shift (f y)] at hb
  rw [two_mul,two_mul,deg_sum,deg_sum,← add_assoc]
  exact hb

private lemma incident_sum (h : Longest G C) (hc : 4 ≤ C.length)
    (Z : Finset V) (ho : ∀ z ∈ Z, z ∉ C) (hz : Z.card ≤ C.length) :
    2 * mass G Z + 4 * (∑ x ∈ Z, deg G C.toFinset x) ≤
      Z.card * (2 * C.length + Z.card) + 2 * Z.card := by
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
  have hsum : ∑ x ∈ Z, (2 * deg G Z x + 4 * deg G C.toFinset x) ≤
      ∑ x ∈ Z, (2*C.length + Z.card + 2 * (if heavy x then deg G Z x else 0)) := by
    apply sum_le_sum
    intro x hx
    have ht := h.half (ho _ hx)
    have hl := deg_le G Z x
    split
    · omega
    · rename_i he
      unfold heavy at he
      omega
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,
    ← mul_sum, ← sum_filter] at hsum
  exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hh) _)

/-- Strictly more than a quarter of c² edges already lie on the c cycle vertices. -/
lemma Longest.dense_inside [Fintype V] (h : Longest G C) (hb : Dense G)
    (hc : 4 ≤ C.length) (hz : C.toFinsetᶜ.card < C.length) :
    C.length * C.length < 2 * mass G C.toFinset := by
  have hi := incident_sum h hc C.toFinsetᶜ (fun z hz => by simpa using hz) hz.le
  rw [cross_flip] at hi
  have hp := mass_partition G C.toFinset
  unfold Dense at hb
  rw [← order_split h.toCircuit] at hb
  nlinarith only [hi,hp,hb,hz]

end TreeCycle
