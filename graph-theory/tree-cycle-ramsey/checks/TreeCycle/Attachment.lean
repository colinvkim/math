import TreeCycle.Rotation

/-! Restrictions obtained by inserting paths into a longest cycle, and by
cutting the cycle after two neighbors of one outside vertex. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable [DecidableEq V] {C p : List V} {x y u v : V}

lemma Longest.no_insert (h : Longest G C) (hu : u ∈ C)
    (hp : Route G p x y) (hn : p.Nodup) (ho : ∀ z ∈ p, z ∉ C)
    (hx : G.Adj x u) (hy : G.Adj y (C.formPerm u)) : False := by
  obtain ⟨D,hr,hd,ht⟩ := h.toCircuit.after hu
  have di : List.Disjoint p D := fun z hz hz' => ho z hz (hr.perm.mem_iff.mpr hz')
  have he := hr.perm.length_eq
  have h3 := h.three
  have h1 := List.length_pos_iff.mpr hp.ne
  have hl : (p ++ D).length = p.length + D.length := by simp
  have hh := h.maximal _ ((hp.join ht hy).circuit (hn.append hd di) (by omega) hx.symm)
  omega

lemma Longest.separated (h : Longest G C) (hu : u ∈ C) (hx : x ∉ C)
    (ha : G.Adj x u) : ¬G.Adj x (C.formPerm u) := by
  exact h.no_insert hu (single G x) (by simp) (by simpa using hx) ha

lemma Longest.opposite (h : Longest G C) (hu : u ∈ C) (hx : x ∉ C) (hy : y ∉ C)
    (ha : G.Adj x u) (hb : G.Adj y (C.formPerm u)) : Gᶜ.Adj x y := by
  have ne : x ≠ y := by rintro rfl; exact h.separated hu hx ha hb
  rw [compl_adj]
  refine ⟨ne,fun he => ?_⟩
  exact h.no_insert hu ((single G x).join (single G y) he)
    (by simp [ne]) (by simp [hx,hy]) ha hb

lemma Longest.half (h : Longest G C) (hx : x ∉ C) :
    2 * deg G C.toFinset x ≤ C.length := by
  let f (v : V) : ℕ := if G.Adj x v then 1 else 0
  have hb : ∑ v ∈ C.toFinset, (f v + f (C.formPerm v)) ≤
      ∑ _v ∈ C.toFinset, 1 := by
    apply sum_le_sum
    intro v hv
    by_cases ha : G.Adj x v
    · simp [f, ha, h.separated (List.mem_toFinset.mp hv) hx ha]
    · simp [f,ha]; split <;> omega
  rw [sum_add_distrib, sum_step, sum_const, smul_eq_mul, mul_one, h.toCircuit.card] at hb
  rw [two_mul,deg_sum]
  exact hb

/-- Reversing one arc after cutting at u and v produces a longer path. -/
lemma Longest.reconnect (h : Longest G C)
    (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) (ha : G.Adj x u) (hb : G.Adj x v) :
    ∃ p, p.Perm (x :: C) ∧ Route G p (C.formPerm u) (C.formPerm v) := by
  obtain ⟨L,R,hr,_,hL,hR⟩ := h.toCircuit.cut hu hv hne
  have hp : (L ++ x :: R.reverse).Perm (x :: C) :=
    List.perm_middle.trans
      (List.Perm.cons x (((List.reverse_perm R).append_left L).trans hr.perm.symm))
  refine ⟨_,hp,?_⟩
  exact hL.join ((single G x).join hR.rev ha) hb.symm

lemma Longest.successor_sum (h : Longest G C) (hx : x ∉ C)
    (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) (ha : G.Adj x u) (hb : G.Adj x v) :
    deg G C.toFinset (C.formPerm u) + deg G C.toFinset (C.formPerm v) ≤ C.length := by
  obtain ⟨p,hp,hr⟩ := h.reconnect hu hv hne ha hb
  have hn := hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx,h.nd⟩)
  have he := hp.length_eq
  rw [List.length_cons] at he
  have hs : C.toFinset ⊆ p.toFinset := by rw [same_set hp]; simp
  have hh := h.end_sum hr hn (by omega)
  have hle := Nat.add_le_add (deg_mono G (C.formPerm u) hs) (deg_mono G (C.formPerm v) hs)
  omega

lemma Longest.unique_pair (h : Longest G C) (hx : x ∉ C) (hy : y ∉ C)
    (hu : u ∈ C) (hv : v ∈ C) (ha : G.Adj x u) (hb : G.Adj x v)
    (hc : G.Adj y (C.formPerm u)) (hd : G.Adj y (C.formPerm v)) : u = v := by
  by_contra hne
  have xy := (h.opposite hu hx hy ha hc).ne
  obtain ⟨p,hp,hr⟩ := h.reconnect hu hv hne ha hb
  have hn := hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx,h.nd⟩)
  have nt : (y :: p).Nodup := List.nodup_cons.mpr
    ⟨fun hy' => by simpa [Ne.symm xy,hy] using hp.mem_iff.mp hy', hn⟩
  have he := hp.length_eq
  rw [List.length_cons] at he
  have h3 := h.three
  have hl := h.maximal _ (((single G y).join hr hc).circuit nt
    (by simp; omega) hd.symm)
  simp at hl
  omega

end TreeCycle
