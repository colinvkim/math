import Critical.Pairing

/-! Two short constructions with chords. Two crossed chords close the
chosen segments of the cycle. A distance-two chord at every position
allows a zigzag through any consecutive set of at least three vertices. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m k : ℕ}

variable {a b : ℕ}

private lemma arc (h : Circuit G C) (hle : a ≤ b) (hb : b < C.length) :
    Route G ((C.take (b+1)).drop a) C[a] C[b] := by
  have hl : (C.take (b+1)).length = b+1 := by simp [Nat.min_eq_left hb]
  refine ⟨(h.chain.take _).drop _,?_,?_⟩
  · rw [List.head?_drop, List.getElem?_eq_getElem (by omega), List.getElem_take]
  · rw [List.getLast?_drop,if_neg (by omega),List.getLast?_take,if_neg (by omega)]
    simp [List.getElem?_eq_getElem hb]

private lemma chords (h : Circuit G C)
    (ha : a < k) (hk : k ≤ b) (hb : b < C.length)
    (hx : G.Adj C[0] C[k]) (hy : G.Adj C[a] C[b])
    (hl : 3 ≤ b - k + a + 2) :
    HasCycle G (b - k + a + 2) := by
  let L := C.take (a+1)
  let R := (C.take (b+1)).drop k
  have hr : Route G R C[k] C[b] := arc h hk hb
  have hp : Route G L C[0] C[a] := by simpa [L] using arc h (Nat.zero_le a) (by omega)
  have hs : L.Sublist ((C.take (b+1)).take k) := by
    simpa [L,List.take_take,Nat.min_eq_left ha,Nat.min_eq_left (show k ≤ b+1 by omega)]
      using List.take_sublist (a+1) ((C.take (b+1)).take k)
  have ht : (L ++ R).Sublist C := by
    have hh := hs.append (List.Sublist.refl R)
    rw [show (C.take (b+1)).take k ++ R = C.take (b+1) from List.take_append_drop _ _] at hh
    exact hh.trans (List.take_sublist _ _)
  have hn := ((List.reverse_perm R).append_left L).nodup_iff.mpr (ht.nodup h.nd)
  have he : (L ++ R.reverse).length = b - k + a + 2 := by
    simp only [L,R,List.length_append,List.length_take,List.length_reverse,List.length_drop,
      Nat.min_eq_left hb, Nat.min_eq_left (show a+1 ≤ C.length by omega)]
    omega
  rw [← he] at hl ⊢
  exact ((hp.join hr.rev hy).circuit hn hl hx.symm).hasCycle

private lemma zigzag (h : Circuit G C)
    (step : ∀ i (hi : i + 2 < C.length), G.Adj C[i] C[i+2]) (hk : k+1 < C.length) :
    ∃ p, p.Perm (C.take (k+2)) ∧ Route G p C[k] C[k+1] := by
  induction k with
  | zero =>
    refine ⟨_,List.Perm.refl _,?_⟩
    simpa using arc h (Nat.zero_le 1) hk
  | succ k ih =>
    obtain ⟨p,hp,hr⟩ := ih (by omega)
    refine ⟨p.reverse ++ [C[k+2]],?_,hr.rev.join (single G _) (step k hk)⟩
    rw [List.take_succ_eq_append_getElem hk]
    exact ((List.reverse_perm _).trans hp).append_right _

lemma Circuit.square_cycle (h : Circuit G C)
    (step : ∀ i (hi : i + 2 < C.length), G.Adj C[i] C[i+2])
    (h3 : 3 ≤ m) (hm : m ≤ C.length) : HasCycle G m := by
  have hk : m-2+1 < C.length := by omega
  obtain ⟨p,hp,hr⟩ := zigzag h step hk
  have hl : p.length = m := by
    rw [hp.length_eq, List.length_take, Nat.min_eq_left (by omega)]
    omega
  have hn := hp.nodup_iff.mpr h.nd.take
  rw [← hl]
  exact (hr.circuit hn (by omega) (h.chain.getElem _ hk).symm).hasCycle

variable [DecidableEq V]

lemma Circuit.number (h : Circuit G C) (hx : x ∈ C) :
    ∃ L, Circuit G L ∧ L.length = C.length ∧
    ∀ i (hi : i < L.length), L[i] = (C.formPerm ^ i) x := by
  obtain ⟨l,hr,hc⟩ := h.start hx
  refine ⟨_,hc,hr.perm.length_eq.symm,?_⟩
  intro i hi
  rw [List.formPerm_eq_of_isRotated h.nd hr, List.formPerm_pow_apply_head x l hc.nd]
  simp only [Nat.mod_eq_of_lt hi]

lemma Circuit.crossed (h : Circuit G C) (hx : x ∈ C)
    (ha : a < k) (hk : k ≤ b) (hb : b < C.length)
    (h1 : Jump G C x k)
    (h2 : G.Adj ((C.formPerm ^ a) x) ((C.formPerm ^ b) x))
    (hl : 3 ≤ b - k + a + 2) :
    HasCycle G (b - k + a + 2) := by
  obtain ⟨L,hh,he,hs⟩ := h.number hx
  refine chords hh ha hk (by omega) ?_ ?_ hl
  · rw [hs,hs,pow_zero,Equiv.Perm.one_apply]
    exact h1
  · rw [hs,hs]
    exact h2

end TreeCycle
