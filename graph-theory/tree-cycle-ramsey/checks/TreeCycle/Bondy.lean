import TreeCycle.Packing

/-! An elementary pancyclicity criterion for a Hamiltonian graph. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m : ℕ}

private lemma short_segment (hc : (x :: (p ++ [y])).IsChain G.Adj)
    (hn : (x :: (p ++ [y])).Nodup) (he : G.Adj y x)
    (hi : i < p.length) (hj : j < p.length) (hij : i ≤ j)
    (hx : G.Adj x p[i]) (hy : G.Adj y p[j]) :
    HasCycle G (j-i+3) := by
  let L := (p.take (j+1)).drop i
  have hp := (List.isChain_append.mp hc.of_cons).1
  have hl : (p.take (j+1)).length = j+1 := by simp [Nat.min_eq_left hj]
  have ht : Route G L p[i] p[j] := by
    refine ⟨(hp.take _).drop _,?_,?_⟩
    · unfold L
      rw [List.head?_drop,List.getElem?_eq_getElem (by omega),List.getElem_take]
    · unfold L
      rw [List.getLast?_drop,if_neg (by omega),List.getLast?_take,if_neg (by omega)]
      simp [List.getElem?_eq_getElem hj]
  have hs : L.Sublist p := (List.drop_sublist _ _).trans (List.take_sublist _ _)
  have hnd : (x :: (L ++ [y])).Nodup :=
    ((hs.append (List.Sublist.refl [y])).cons₂ x).nodup hn
  have hlen : (x :: (L ++ [y])).length = j-i+3 := by
    simp [L, Nat.min_eq_left hj]
    omega
  rw [← hlen]
  exact ((single G x).join (ht.join (single G y) hy.symm) hx |>.circuit hnd
    (by change 3 ≤ (x :: (L ++ [y])).length; omega) he).hasCycle

private lemma wrap_segment (hc : (x :: (p ++ [y])).IsChain G.Adj)
    (hn : (x :: (p ++ [y])).Nodup)
    (hi : i < p.length) (hj : j < p.length) (hij : j < i)
    (hx : G.Adj x p[i]) (hy : G.Adj y p[j]) :
    HasCycle G (p.length-i+j+3) := by
  let L := x :: p.take (j+1)
  let R := p.drop i ++ [y]
  have hL : Route G L x p[j] := by
    have ha : ((x :: p) ++ [y]).IsChain G.Adj := hc
    have hb := (List.isChain_append.mp ha).1.take (j+1+1)
    refine ⟨hb,rfl,?_⟩
    have he : L = (x :: p).take (j+1+1) := rfl
    rw [he,List.getLast?_take,if_neg (by omega)]
    simp [List.getElem?_eq_getElem hj]
  have hR : Route G R p[i] y := by
    have ha := hc.of_cons.drop i
    rw [List.drop_append_of_le_length hi.le] at ha
    refine ⟨ha,?_,List.getLast?_eq_some_iff.mpr ⟨p.drop i,rfl⟩⟩
    have hd : p.drop i ≠ [] := by simp [hi.not_ge]
    unfold R
    rw [List.head?_append_of_ne_nil _ hd,List.head?_drop,List.getElem?_eq_getElem hi]
  have hs : (p.take (j+1)).Sublist (p.take i) := by
    have ht := List.take_sublist (j+1) (p.take i)
    simpa [List.take_take,Nat.min_eq_left hij] using ht
  have ht : (p.take (j+1) ++ p.drop i).Sublist p := by
    simpa using hs.append (List.Sublist.refl (p.drop i))
  have hn' : (L ++ R).Nodup := by
    simpa [L,R] using ((ht.append (List.Sublist.refl [y])).cons₂ x).nodup hn
  have hnd := ((List.reverse_perm R).append_left L).nodup_iff.mpr hn'
  have he : (L ++ R.reverse).length = p.length-i+j+3 := by
    simp [L,R,Nat.min_eq_left hj]
    omega
  rw [← he]
  exact ((hL.join hR.rev hy.symm).circuit hnd (by omega) hx.symm).hasCycle

variable [DecidableEq V]

private lemma shifted_chords (hn : p.Nodup) (k : ℕ)
    (hd : p.length < deg G p.toFinset x + deg G p.toFinset y) :
    ∃ i, ∃ hi : i < p.length, ∃ j, ∃ hj : j < p.length,
      j = (i + k) % p.length ∧ G.Adj x p[i] ∧ G.Adj y p[j] := by
  let A := nb G p.toFinset x
  let B := nb G p.toFinset y
  let s := p.formPerm ^ k
  have hh : ¬Disjoint (A.image s) B := by
    intro he
    have sub : A.image s ∪ B ⊆ p.toFinset := by
      apply union_subset _ (nb_sub _ _ _)
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      have hb' := List.mem_toFinset.mp (mem_nb.mp hb).1
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hb'
      unfold s
      rw [List.formPerm_pow_apply_getElem p hn]
      simp
    have hb := card_le_card sub
    rw [card_union_of_disjoint he,card_image_of_injective _ s.injective,
      List.toFinset_card_of_nodup hn] at hb
    exact hd.not_ge hb
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hh
  obtain ⟨b,hba,rfl⟩ := mem_image.mp ha
  obtain ⟨hm,hx⟩ := mem_nb.mp hba
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
  have hy := (mem_nb.mp hb).2
  unfold s at hy
  rw [List.formPerm_pow_apply_getElem p hn] at hy
  exact ⟨i,hi,_,_,rfl,hx,hy⟩

private lemma two_ends (hc : (x :: (p ++ [y])).IsChain G.Adj)
    (hn : (x :: (p ++ [y])).Nodup) (he : G.Adj y x)
    (hd : p.length + 2 < deg G (x :: (p ++ [y])).toFinset x +
      deg G (x :: (p ++ [y])).toFinset y) (h₃ : 3 ≤ m) (hm : m < p.length + 2) :
    HasCycle G m := by
  have h₁ : nb G (x :: (p ++ [y])).toFinset x ⊆ insert y (nb G p.toFinset x) := by
    intro z hz
    obtain ⟨hz,ha⟩ := mem_nb.mp hz
    simp [ha.symm.ne] at hz
    simp [ha]
    tauto
  have h₂ : nb G (x :: (p ++ [y])).toFinset y ⊆ insert x (nb G p.toFinset y) := by
    intro z hz
    obtain ⟨hz,ha⟩ := mem_nb.mp hz
    simpa [ha,ha.symm.ne] using (show z = x ∨ z ∈ p from by simpa [ha.symm.ne] using hz)
  have hdx := (card_le_card h₁).trans (card_insert_le _ _)
  have hdy := (card_le_card h₂).trans (card_insert_le _ _)
  have hl : p.length < deg G p.toFinset x + deg G p.toFinset y := by
    unfold deg at hd ⊢
    omega
  obtain ⟨i,hi,j,hj,eq,hx,hy⟩ :=
    shifted_chords hn.of_cons.of_append_left (m-3) hl
  by_cases h : i + (m-3) < p.length
  · rw [Nat.mod_eq_of_lt h] at eq
    have hh := short_segment hc hn he hi hj (by omega) hx hy
    rwa [show j-i+3 = m by omega] at hh
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega)] at eq
    have hh := wrap_segment hc hn hi hj (by omega) hx hy
    rwa [show p.length-i+j+3 = m by omega] at hh

/-- Sufficient density on the cycle vertices gives consecutive high-sum
vertices. For each target m, pair the two endpoints' possible interior
neighbors by a cyclic shift of m-3 positions. -/
lemma Circuit.shorter (h : Circuit G C) (hd : C.length * C.length < 2 * mass G C.toFinset)
    (h₃ : 3 ≤ m) (hm : m < C.length) : HasCycle G m := by
  have exists_edge : ∃ y ∈ C, C.length <
      deg G C.toFinset (C.formPerm y) + deg G C.toFinset y := by
    by_contra! hf
    have hh := sum_le_card_nsmul C.toFinset
      (fun y => deg G C.toFinset (C.formPerm y) + deg G C.toFinset y)
      C.length (fun y hy => hf y (List.mem_toFinset.mp hy))
    rw [sum_add_distrib,sum_step C (deg G C.toFinset),h.card,smul_eq_mul] at hh
    unfold mass at hd
    omega
  obtain ⟨y,hy,he⟩ := exists_edge
  obtain ⟨D,hr,hn,hd'⟩ := h.after hy
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hd'.first
  have hl := hr.perm.length_eq
  have hne : l ≠ [] := by
    intro e
    rw [e] at hl
    simp at hl
    omega
  have hh := hd'.last
  have eh : (C.formPerm y :: l).getLast? = l.getLast? := by
    cases l with
    | nil => contradiction
    | cons => exact List.getLast?_cons_cons
  rw [eh] at hh
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp hh
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  rw [same_set hr.perm, hl] at he
  exact two_ends hd'.chain hn (h.step hy) he h₃ (by omega)

lemma Longest.all_lengths [Fintype V] (h : Longest G C) (hb : Dense G)
    (hz : C.toFinsetᶜ.card < C.length) (h₃ : 3 ≤ m) (hm : m ≤ C.length) :
    HasCycle G m := by
  rcases hm.eq_or_lt with he|hl
  · exact he.symm ▸ h.toCircuit.hasCycle
  · exact h.toCircuit.shorter (h.dense_inside hb (by omega) hz) h₃ hl

end TreeCycle
