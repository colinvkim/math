import Critical.Parity

/-! A quarter-density graph of even order with a long cycle has the
full cycle spectrum up to its circumference, except in the balanced
complete bipartite case. For this application we only need c > N/2. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m k : ℕ}

variable [Fintype V] [DecidableEq V]

lemma across_size (A : Finset V) : mass (across A) univ = 2 * A.card * Aᶜ.card := by
  have ha (x) (hx : x ∈ A) : nb (across A) univ x = Aᶜ := by
    ext y
    simp [across,hx]
  have hb (x) (hx : x ∈ Aᶜ) : nb (across A) univ x = A := by
    ext y
    simp [across,mem_compl.mp hx]
  rw [mass,← sum_add_sum_compl A]
  rw [sum_congr rfl (show ∀ x ∈ A, deg (across A) univ x = Aᶜ.card from
    fun x hx => congrArg card (ha x hx))]
  rw [sum_congr rfl (show ∀ x ∈ Aᶜ, deg (across A) univ x = A.card from
    fun x hx => congrArg card (hb x hx))]
  simp only [sum_const,smul_eq_mul]
  ring

private lemma tight_split (A : Finset V) (hq : Quarter G) (hle : G ≤ across A) :
    G = across A ∧ A.card = Aᶜ.card := by
  have he := edgeFinset_mono hle
  have hl := card_le_card he
  have hs := across_size A
  rw [mass_univ] at hs
  unfold Quarter at hq
  rw [mass_univ,← card_compl_add_card A] at hq
  have eq : A.card = Aᶜ.card := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show A.card+1 ≤ Aᶜ.card from h)
      rw [hk] at hq hs
      nlinarith
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show Aᶜ.card+1 ≤ A.card from h)
      rw [hk] at hq hs
      nlinarith
  refine ⟨edgeFinset_inj.mp (eq_of_subset_of_card_le he ?_),eq⟩
  rw [eq] at hq hs
  nlinarith

private lemma Circuit.split_of_missing (h : Circuit G C) (hq : Quarter G)
    (hc : Even C.length) (hu : C.toFinset = univ)
    (h₃ : 3 ≤ m) (hm : m < C.length) (hf : ¬ HasCycle G m) :
    Odd m ∧ ∃ A : Finset V, G = across A ∧ A.card = Aᶜ.card := by
  have hd : C.length * C.length ≤ 2 * mass G C.toFinset := by
    rw [← h.card,hu,card_univ]
    exact hq
  have hn (i) (hi : i < C.length) := List.getElem_mem hi
  have hev {x : V} {k : ℕ} (hx : x ∈ C) (hk : k < C.length) (he : k % 2 = 0) :=
    h.no_even_jump hd hc h₃ hm hf hx hk he
  constructor
  · rw [Nat.odd_iff]
    by_contra! hno
    have hmem := hn 0 (by omega)
    have hp := h.pairing hd h₃ hm hf hmem (k := 2) (d := m)
      (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    exact hev (step_mem hmem) (k := 2) (by omega) (by omega)
      (hp.mpr (hev hmem hm (by omega)))
  let A := univ.filter fun u => C.idxOf u % 2 = 0
  refine ⟨A,tight_split A hq ?_⟩
  have f (i j) (hi : i < C.length) (hj : j < C.length) (hij : i ≤ j)
      (had : G.Adj C[i] C[j]) : (across A).Adj C[i] C[j] := by
    have hz : Jump G C C[i] (j-i) := by
      unfold Jump
      rw [List.formPerm_pow_apply_getElem C h.nd]
      have hh : (i+(j-i)) % C.length = j := by
        rw [Nat.add_sub_of_le hij,Nat.mod_eq_of_lt hj]
      rwa [h.nd.getElem_inj_iff.mpr hh]
    have he : (j-i) % 2 ≠ 0 := fun he => hev (hn _ hi) (k := j-i) (by omega) he hz
    change C[i] ∈ A ↔ C[j] ∉ A
    simp only [A,mem_filter,mem_univ,true_and,h.nd.idxOf_getElem]
    omega
  intro u v huv
  have hall (w : V) : w ∈ C := List.mem_toFinset.mp (hu.symm ▸ mem_univ w)
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (hall u)
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem (hall v)
  rcases le_total i j with he|he
  · exact f i j hi hj he huv
  · exact (f j i hj hi he huv.symm).symm

theorem Longest.spectrum (h : Longest G C) (hq : Quarter G)
    (hc : Even (Fintype.card V)) (hz : C.toFinsetᶜ.card < C.length)
    (h₃ : 3 ≤ m) (hm : m ≤ C.length) (hf : ¬HasCycle G m) :
    Odd m ∧ ∃ A : Finset V, G = across A ∧ A.card = Aᶜ.card := by
  rcases hm.eq_or_lt with he|hl
  · exact (hf (he.symm ▸ h.toCircuit.hasCycle)).elim
  by_cases hp : 0 < C.toFinsetᶜ.card
  · exact (hf (h.toCircuit.shorter (h.boundary_inside hq (by omega) hp hz) h₃ hl)).elim
  have hu : C.toFinset = univ := by
    have he := order_split h.toCircuit
    exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,h.toCircuit.card]; omega)
  have he := h.toCircuit.card
  rw [hu,card_univ] at he
  exact h.toCircuit.split_of_missing hq (he ▸ hc) hu h₃ hl hf

end TreeCycle
