import Critical.Segments

/-! The missing length forces every even chord to be absent. A shortest
even chord of length k ≥ 4 combines with a forced odd chord. For k = 2
the equality propagates to every position. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m k : ℕ}

variable [DecidableEq V]

lemma pow_mem_step (hx : x ∈ C) (a : ℕ) : (C.formPerm ^ a) x ∈ C := by
  induction a with
  | zero => simpa
  | succ a ih => simpa only [pow_succ',Equiv.Perm.mul_apply] using step_mem ih

lemma pow_full_step (h : Circuit G C) (hx : x ∈ C) : (C.formPerm ^ C.length) x = x := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  rw [List.formPerm_pow_apply_getElem C h.nd]
  exact h.nd.getElem_inj_iff.mpr (by simp [Nat.mod_eq_of_lt hi])

lemma Jump.flip (h : Circuit G C) (hx : x ∈ C) (hk : k ≤ C.length)
    (hj : Jump G C x k) :
    Jump G C ((C.formPerm ^ k) x) (C.length-k) := by
  unfold Jump
  rw [← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel hk,pow_full_step h hx]
  exact hj.symm

private lemma Circuit.no_two (h : Circuit G C)
    (hd : C.length * C.length ≤ 2 * mass G C.toFinset)
    (h₃ : 3 ≤ m) (hm : m < C.length) (hf : ¬HasCycle G m) (hx : x ∈ C) :
    ¬ Jump G C x 2 := by
  intro h2
  apply hf
  obtain ⟨L,hl,he,hpow⟩ := h.number hx
  have all (i : ℕ) : Jump G C ((C.formPerm ^ i) x) 2 := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have ha := pow_mem_step hx i
      rw [pow_succ',Equiv.Perm.mul_apply]
      apply (h.pairing hd h₃ hm hf ha (k := 2) (d := m) (by omega) (by omega) ?_).mpr
      · intro hh
        have he := h.crossed ha (a := 0) (b := m) (by omega) (by omega)
          hm ih (by simpa only [pow_zero,Equiv.Perm.one_apply] using hh) (by omega)
        exact hf ((show m-2+0+2 = m by omega) ▸ he)
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
  apply hl.square_cycle _ h₃ (by omega)
  intro i hi
  rw [hpow,hpow,add_comm i 2,pow_add,Equiv.Perm.mul_apply]
  exact all i

/-- In the absence of an m-cycle, no positive even chord length can occur. -/
lemma Circuit.no_even_jump (h : Circuit G C)
    (hd : C.length * C.length ≤ 2 * mass G C.toFinset) (hc : Even C.length)
    (h₃ : 3 ≤ m) (hm : m < C.length) (hf : ¬HasCycle G m)
    (hx : x ∈ C) (hk : k < C.length) (he : k % 2 = 0) :
    ¬ Jump G C x k := by
  rw [Nat.even_iff] at hc
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    intro jump
    by_cases h0 : k = 0
    · subst k
      simp [Jump] at jump
    by_cases h2 : k = 2
    · subst k
      exact h.no_two hd h₃ hm hf hx jump
    have h4 : 4 ≤ k := by omega
    by_cases hh : C.length < 2*k
    · exact ih (C.length-k) (by omega) (pow_mem_step hx k)
        (by omega) (by omega) (jump.flip h hx hk.le)
    have hs (u) (hu : u ∈ C) : ¬ Jump G C u (k-2) :=
      ih (k-2) (by omega) hu (by omega) (by omega)
    by_cases hmk : m ≤ k
    · -- Use the two chords (0,k) and (1,k+m-3).
      have hp := h.pairing hd h₃ hm hf (step_mem hx) (k := k-2) (d := k+m-4)
        (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hj : Jump G C (C.formPerm x) (k+m-4) := by
        by_contra hne
        exact hs _ (step_mem (step_mem hx)) (hp.mpr hne)
      have hh' : G.Adj ((C.formPerm ^ 1) x) ((C.formPerm ^ (k+m-3)) x) := by
        rw [pow_one, show k+m-3 = (k+m-4)+1 by omega,pow_succ,Equiv.Perm.mul_apply]
        exact hj
      have hh'' := h.crossed hx (by omega) (by omega) (by omega) jump hh' (by omega)
      exact hf ((show k+m-3-k+1+2 = m by omega) ▸ hh'')
    · -- Use the two chords (0,k) and (k-2,m).
      have hu := pow_mem_step hx (k-2)
      have hp := h.pairing hd h₃ hm hf hu (k := C.length-k+2) (d := m-k+2)
        (by omega) (by omega) (by
          rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
          omega)
      have hj : Jump G C ((C.formPerm ^ (k-2)) x) (m-k+2) := by
        by_contra hne
        have ht := hp.mpr hne
        have ha := ht.flip h (step_mem hu) (by omega)
        rw [show C.length - (C.length-k+2) = k-2 by omega] at ha
        exact hs _ (pow_mem_step (step_mem hu) _) ha
      unfold Jump at hj
      rw [← Equiv.Perm.mul_apply,← pow_add,show m-k+2+(k-2)=m by omega] at hj
      have hh' := h.crossed hx (by omega) (by omega) hm jump hj (by omega)
      exact hf ((show m-k+(k-2)+2 = m by omega) ▸ hh')

end TreeCycle
