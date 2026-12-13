import Critical.Packing

/-! Bondy's equality argument. If a length is missing, the degree sum
for every consecutive pair is tight. Thus the chord pairing used for
the strict case gives an equivalence, in both directions. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.short_segment TreeCycle.wrap_segment TreeCycle.two_ends from TreeCycle.Bondy

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {C p : List V} {x y : V} {i j m k : ℕ}

variable [DecidableEq V]

private lemma exact_pair (hc : (x :: (p ++ [y])).IsChain G.Adj)
    (hn : (x :: (p ++ [y])).Nodup) (he : G.Adj y x)
    (hd : p.length + 2 ≤ deg G (x :: (p ++ [y])).toFinset x +
      deg G (x :: (p ++ [y])).toFinset y) (h₃ : 3 ≤ m) (hm : m < p.length + 2)
    (hf : ¬HasCycle G m)
    (hi : i < p.length) (hj : j < p.length) (hij : j = (i+(m-3)) % p.length) :
    G.Adj x p[i] ↔ ¬G.Adj y p[j] := by
  have avoid (a) (ha : a < p.length) (b) (hb : b < p.length)
      (eq : b = (a+(m-3)) % p.length) (hx : G.Adj x p[a]) (hy : G.Adj y p[b]) :
      False := by
    apply hf
    by_cases h : a + (m-3) < p.length
    · rw [Nat.mod_eq_of_lt h] at eq
      have hh := TreeCycle.short_segment hc hn he ha hb (by omega) hx hy
      rwa [show b-a+3 = m by omega] at hh
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega)] at eq
      have hh := TreeCycle.wrap_segment hc hn ha hb (by omega) hx hy
      rwa [show p.length-a+b+3 = m by omega] at hh
  refine ⟨avoid i hi j hj hij, ?_⟩
  intro hne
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
  let A := nb G p.toFinset x
  let B := nb G p.toFinset y
  let s := p.formPerm ^ (m-3)
  have hp := hn.of_cons.of_append_left
  have hstep (a) (ha : a < p.length) : s p[a] = p[(a+(m-3)) % p.length]'(Nat.mod_lt _ (by omega)) := by
    unfold s
    exact List.formPerm_pow_apply_getElem p hp _ _ _
  have hs : A.image s ⊆ p.toFinset := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_nb.mp hv).1)
    rw [hstep _ ha]
    simp
  have hdis : Disjoint (A.image s) B := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨v,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_nb.mp hw).1)
    rw [hstep _ ha] at hv
    exact avoid _ ha _ _ rfl (mem_nb.mp hw).2 (mem_nb.mp hv).2
  have hfull : A.image s ∪ B = p.toFinset := by
    apply eq_of_subset_of_card_le (union_subset hs (nb_sub _ _ _))
    rw [card_union_of_disjoint hdis,card_image_of_injective _ s.injective,
      List.toFinset_card_of_nodup hp]
    unfold deg at hd
    unfold A B
    omega
  have hmj : s p[i] = p[j] := by rw [hstep _ hi]; exact (hp.getElem_inj_iff).mpr hij.symm
  have hmem : s p[i] ∈ A.image s ∪ B := by rw [hfull,hmj]; simp
  rcases mem_union.mp hmem with ha|hb
  · obtain ⟨w,hw,heq⟩ := mem_image.mp ha
    rw [s.injective heq] at hw
    exact (mem_nb.mp hw).2
  · rw [hmj] at hb
    exact (hne (mem_nb.mp hb).2).elim

private lemma Circuit.tight (h : Circuit G C)
    (hd : C.length * C.length ≤ 2 * mass G C.toFinset)
    (h₃ : 3 ≤ m) (hm : m < C.length) (hf : ¬HasCycle G m) :
    ∀ y ∈ C, deg G C.toFinset (C.formPerm y) + deg G C.toFinset y = C.length := by
  have hle (y) (hy : y ∈ C.toFinset) :
      deg G C.toFinset (C.formPerm y) + deg G C.toFinset y ≤ C.length := by
    by_contra! he
    have hy := List.mem_toFinset.mp hy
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
    exact hf (TreeCycle.two_ends hd'.chain hn (h.step hy) he h₃ (by omega))
  have hs := sum_le_sum hle
  have he : ∑ y ∈ C.toFinset, (deg G C.toFinset (C.formPerm y) + deg G C.toFinset y) =
      ∑ _y ∈ C.toFinset, C.length := by
    apply hs.antisymm
    rw [sum_add_distrib,sum_step C (deg G C.toFinset), sum_const, smul_eq_mul,h.card]
    unfold mass at hd
    omega
  exact fun y hy => (sum_eq_sum_iff_of_le hle).mp he y (List.mem_toFinset.mpr hy)

def Jump (G : SimpleGraph V) (C : List V) (x : V) (k : ℕ) : Prop :=
  G.Adj x ((C.formPerm ^ k) x)

lemma Circuit.pairing (h : Circuit G C)
    (hd : C.length * C.length ≤ 2 * mass G C.toFinset)
    (h₃ : 3 ≤ m) (hm : m < C.length) (hf : ¬HasCycle G m) (hy : y ∈ C)
    {d : ℕ} (hk : 1 ≤ k) (hkc : k+2 ≤ C.length)
    (hkd : d = 2 + (k-1+(m-3)) % (C.length-2)) :
    Jump G C (C.formPerm y) k ↔ ¬ Jump G C y d := by
  have he := h.tight hd h₃ hm hf y hy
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
  have hl' : C.length = p.length+2 := by omega
  rw [same_set hr.perm,hl'] at he
  have hlt := Nat.mod_lt (k-1+(m-3)) (show 0 < C.length-2 by omega)
  have hk' : k-1 < p.length := by omega
  have hd'₁ : d-2 < p.length := by omega
  have hs (a : ℕ) (ha : a < p.length) :
      (C.formPerm ^ (a+1)) (C.formPerm y) = p[a] := by
    let z := C.formPerm y
    have hstart := List.formPerm_pow_apply_head z (p ++ [y]) hn (a+1)
    have hlz : a+1 < (z :: (p ++ [y])).length := by simp; omega
    simp only [Nat.mod_eq_of_lt hlz,List.getElem_cons_succ,List.getElem_append_left ha] at hstart
    rw (occs := .pos [1]) [List.formPerm_eq_of_isRotated h.nd hr]
    exact hstart
  have hx := hs _ hk'
  rw [show k-1+1=k by omega] at hx
  have hv := hs _ hd'₁
  rw [← Equiv.Perm.mul_apply, ← pow_succ, show d-2+1+1=d by omega] at hv
  unfold Jump
  rw [hx,hv]
  apply exact_pair hd'.chain hn (h.step hy) he.ge h₃ (by omega) hf hk' hd'₁
  rw [show p.length=C.length-2 by omega]
  omega

end TreeCycle
