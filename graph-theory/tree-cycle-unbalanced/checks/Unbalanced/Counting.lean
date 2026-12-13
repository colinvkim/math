import Unbalanced.Incidence

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {F : Finset (Finset V)} {K : Finset V} {b : ℕ}

/-- A tuple of sizes forced by a high vertex would require more
incidences than are available. Here d counts contacts outside P. -/
private lemma impossible_count {z h a p d : ℕ}
    (h₂ : 2 ≤ h) (hz : h ≤ z) (pa : a ≤ p+h)
    (pa' : a ≤ p+d) (hp : 1 ≤ p) (big : z+2 ≤ a)
    (eq : a ≤ z+2 → d = a) (le : h*p+d ≤ 2*z+h) : False := by
  have mult : h*a + (p+h) ≤ h*(p+h)+a := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ h by omega)
    nlinarith only [Nat.mul_le_mul_left k pa]
  have sq : 2*z+h*h ≤ h*(z+2) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h₂
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hz
    rw [hs,hr]
    nlinarith only [Nat.zero_le (r*s)]
  have cap : h*a ≤ h*(z+2) := by nlinarith only [le,pa',mult,sq]
  have ae : a ≤ z+2 := Nat.le_of_mul_le_mul_left cap (by omega)
  have dq := eq ae
  nlinarith only [hp,le,mult,sq,dq,Nat.mul_le_mul_left h big]

/-- The component sizes account for both the union and the multiplicities
of the attachment sets. -/
theorem no_high (hp : Pieces G C.toFinsetᶜ F) (h : Longest G C)
    (hc : 2*b+C.toFinsetᶜ.card ≤ C.length)
    (hb : C.toFinsetᶜ.card + 2 ≤ b) (hz : 1 ≤ C.toFinsetᶜ.card)
    (st : Confined G C.toFinset b)
    (small : ∀ K ∈ F, 2*K.card ≤ C.toFinsetᶜ.card + 1 →
      (high G C.toFinset b \ contacts G C.toFinset K).card ≤ K.card) :
    high G C.toFinset b = ∅ := by
  let P := high G C.toFinset b
  let I := contacts G C.toFinset
  let A := I C.toFinsetᶜ
  let z := C.toFinsetᶜ.card
  have post (K) (hk : K ∈ F) : (I K).card ≤ K.card + 1 := by
    by_cases sz : 2*K.card ≤ C.toFinsetᶜ.card + 1
    · have he := hp.most_high h hc hk
      have sub : succs G C K ∩ P ⊆ P \ I K := by
        intro u hu
        obtain ⟨hu,hu'⟩ := mem_inter.mp hu
        exact mem_sdiff.mpr ⟨hu',hp.no_return h hk hu⟩
      have e := (card_le_card sub).trans (small K hk sz)
      have eq := card_sdiff_add_card_inter (succs G C K) P
      rw [succs_card] at eq
      change (succs G C K \ P).card ≤ 1 at he
      unfold I
      omega
    have he := hp.cap h hc st hk
    have := hp.budget hk
    exact he.trans (by omega)
  have cap : (∑ K ∈ F, (I K).card) ≤ z + F.card := by
    have e := sum_le_sum post
    simpa only [sum_add_distrib,hp.total,sum_const,smul_eq_mul,mul_one] using e
  have cover : F.biUnion I = A := hp.all_contacts _
  have size : A.card ≤ z + F.card := by rw [← cover]; exact card_biUnion_le.trans cap
  have count := hp.count
  change F.card ≤ z at count
  change z+2 ≤ b at hb
  change 1 ≤ z at hz
  by_contra hne
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hne
  have hd (w) (hw : w ∈ P) : b ≤ deg Gᶜ C.toFinset w := by
    have := (mem_high.mp hw).2
    change 2*b+z ≤ _ at this
    omega
  have high_le (w) (hw : w ∈ P) : nb Gᶜ C.toFinset w ⊆ A :=
    st w (mem_high.mp hw).1 (hd w hw)
  have hm := (mem_high.mp hv).2
  change 2*b+z ≤ _ at hm
  have hdeg : deg Gᶜ C.toFinset v ≤ A.card := card_le_card (high_le v hv)
  have all (K) (hk : K ∈ F) : (P \ I K).card ≤ K.card := by
    have he := hp.budget hk
    change F.card+K.card ≤ z+1 at he
    apply small K hk
    change 2*K.card ≤ z+1
    omega
  have BIG : z+2 ≤ A.card := hb.trans ((hd v hv).trans hdeg)
  have pa : A.card ≤ P.card + F.card := hp.all_high h hc
  have eq : A.card ≤ z+2 → (A \ P).card = A.card := by
    intro ha
    have out : Disjoint A P := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      have e : nb Gᶜ C.toFinset w ⊆ A.erase w :=
        fun i hi => mem_erase.mpr ⟨(mem_nb.mp hi).2.ne.symm,high_le w hw' hi⟩
      have le := (hd w hw').trans (card_le_card e)
      have := card_erase_add_one hw
      omega
    exact congrArg Finset.card (sdiff_eq_self_of_disjoint out)
  have sub : A \ P ⊆ F.biUnion (fun K => I K \ P) := by
    intro u hu
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
    rw [← cover,mem_biUnion] at hu
    obtain ⟨K,hk,hu⟩ := hu
    exact mem_biUnion.mpr ⟨K,hk,mem_sdiff.mpr ⟨hu,ho⟩⟩
  have count₁ : (A \ P).card ≤ ∑ K ∈ F, (I K \ P).card :=
    (card_le_card sub).trans card_biUnion_le
  have count₂ : ∑ K ∈ F, (P.card + (I K \ P).card) ≤
      ∑ K ∈ F, (K.card + (I K).card) := by
    apply sum_le_sum
    intro K hk
    have e₁ := card_sdiff_add_card P (I K)
    have e₂ := card_sdiff_add_card (I K) P
    rw [union_comm] at e₂
    have := all K hk
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,hp.total] at count₂
  change _ ≤ z + _ at count₂
  have pa' := card_le_card_sdiff_add_card (s := A) (t := P)
  exact impossible_count (by omega) count pa (by omega) (card_pos.mpr ⟨v,hv⟩) BIG eq
    (by omega)

open private TreeCycle.place TreeCycle.combine from TreeCycle.Hall

/-- The internal red degree bound at a longest cycle. -/
theorem degree_bound (h : Longest G C) (hb : Quarter G) (ht : T.IsTree)
    (hs : Side T X) (ha : X.card = C.toFinsetᶜ.card + 1)
    (hab : X.card < Xᶜ.card) (hc : 2*Xᶜ.card+C.toFinsetᶜ.card ≤ C.length)
    (hf : ¬ T.IsContained Gᶜ) :
    ∀ v ∈ C.toFinset, deg Gᶜ C.toFinset v < Xᶜ.card := by
  by_cases ha₂ : 2 ≤ X.card
  · rcases branch ht hs ha₂ with ⟨y,hy,all,one⟩|⟨x,hx,y,hy,he,hd,half,hbr⟩
    · obtain ⟨F,hp⟩ := pieces G C.toFinsetᶜ
      have st := center_on h hb ht hs ha ha₂ hab hc hf hy all one
      have he := no_high hp h hc (by omega) (by omega) st
        (fun _ hk => center_off h ht hs ha ha₂ hc hf hy all one hp hk)
      have e := hp.all_high h hc
      rw [he,card_empty] at e
      intro v hv
      by_contra! hvd
      have le : deg Gᶜ C.toFinset v ≤ (contacts G C.toFinset C.toFinsetᶜ).card :=
        card_le_card (st v hv hvd)
      have := hp.count
      omega
    · exact branch_bound h hb ht hs ha hab hc hf hx hy he hd half hbr
  -- The smaller side of a star is a singleton.
  have hx : X.card = 1 := by omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hx
  intro v hv
  by_contra! hvd
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq hvd
  obtain ⟨f,hf',hi⟩ := TreeCycle.place sz (by omega)
  let g (j : ↥(Xᶜ)) := f j.val
  have hinj : Function.Injective g := by
    intro i j h
    exact Subtype.ext (hi i.property j.property h)
  have inj : Set.InjOn (fun _ : U => v) X := by
    intro i hix j hjx _
    have := mem_singleton.mp (show i ∈ ({x} : Finset U) from hx ▸ hix)
    have := mem_singleton.mp (show j ∈ ({x} : Finset U) from hx ▸ hjx)
    exact ‹i = x›.trans ‹j = x›.symm
  apply hf
  refine TreeCycle.combine (A := {v}) hs (fun _ _ => mem_singleton_self v) inj hinj ?_ ?_
  · intro j
    exact mem_compl.mpr (fun h => (mem_nb.mp (sub (hf' _ j.property))).2.ne
      (mem_singleton.mp h).symm)
  exact fun j _ _ => (mem_nb.mp (sub (hf' _ j.property))).2.symm

end Unbalanced
end TreeCycle
