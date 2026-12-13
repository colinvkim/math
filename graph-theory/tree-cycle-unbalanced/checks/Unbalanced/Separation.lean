import Unbalanced.Counting

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

open private TreeCycle.Circuit.ear from Critical.Ears

/-- No simple blue path has distinct ends in S and a nonempty
interior in the complement of S. -/
def Separated (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ p : List V, p ≠ [] → (∀ w ∈ p, w ∉ S) →
    ((x :: p) ++ [y]).Nodup → ¬ ((x :: p) ++ [y]).IsChain G.Adj

theorem separated_of_pieces {F : Finset (Finset V)} (hp : Pieces G Sᶜ F)
    (hi : ∀ K ∈ F, (contacts G S K).card ≤ 1) : Separated G S := by
  intro x hx y hy p hn ho hd hc
  have hy' : x ≠ y := by
    intro he
    subst y
    exact (List.nodup_append.mp hd).2.2 _ List.mem_cons_self _ (by simp) rfl
  obtain ⟨ch,_,last⟩ := List.isChain_append.mp hc
  obtain ⟨first,chain⟩ := List.isChain_cons.mp ch
  have ext (w) (hw : w ∈ p) : w ∈ Sᶜ := mem_compl.mpr (ho w hw)
  have start := ext _ (List.head_mem hn)
  rw [← hp.cover,mem_biUnion] at start
  obtain ⟨K,hk,hxk⟩ := start
  change p.head hn ∈ K at hxk
  have all : ∀ w ∈ p, w ∈ K := by
    apply UnsolvedMath.LongCycle.all_of_chain_imp
    · rw [List.isChain_iff_getElem] at chain ⊢
      intro i hI huv
      exact hp.closed K hk _ huv _ (ext _ (List.getElem_mem _)) (chain i hI)
    intro w hw
    rw [List.head?_eq_some_head hn] at hw
    exact (show p.head hn = w by simpa using hw) ▸ hxk
  have ha := first _ (List.head?_eq_some_head hn)
  have hb := last (p.getLast hn) (by
    change p.getLast hn ∈ ([x] ++ p).getLast?
    rw [List.getLast?_append_of_ne_nil _ hn,List.getLast?_eq_some_getLast hn]; rfl) y rfl
  exact hy' (card_le_one.mp (hi K hk) x
    (mem_contacts.mpr ⟨hx,p.head hn,hxk,ha.symm⟩) y
    (mem_contacts.mpr ⟨hy,p.getLast hn,all _ (List.getLast_mem hn),hb⟩))

theorem Separated.no_cycle (h : Separated G S) {m : ℕ}
    (hc : S.card < m) (hz : Sᶜ.card+1 < m) : ¬HasCycle G m := by
  rintro ⟨v,path,hp,he⟩
  obtain ⟨C,cc,hl⟩ := of_walk path hp
  obtain ⟨x,hx,y,hy,p,hp,ho,hn,hch⟩ := TreeCycle.Circuit.ear cc (S := S) (by omega) (by omega)
  exact h x hx y hy p hp ho hn hch

omit [Fintype V] in
lemma Separated.one (h : Separated G S) {v : V} (hv : v ∉ S) :
    deg G S v ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hvx⟩ := mem_nb.mp hx
  obtain ⟨hy,hvy⟩ := mem_nb.mp hy
  by_contra ne
  exact h x hx y hy [v] (by simp) (by simpa)
    (by simp [hvx.ne.symm,ne,hvy.ne]) (by simp [hvx.symm,hvy])

lemma Separated.contacts (h : Separated G S) :
    (Unbalanced.contacts G S Sᶜ).card ≤ Sᶜ.card := by
  have sub : Unbalanced.contacts G S Sᶜ ⊆ Sᶜ.biUnion (nb G S) := by
    intro u hu
    obtain ⟨hu,x,hx,he⟩ := mem_contacts.mp hu
    exact mem_biUnion.mpr ⟨x,hx,mem_nb.mpr ⟨hu,he⟩⟩
  have e := sum_le_card_nsmul Sᶜ (fun v => (nb G S v).card) 1
    (fun _ hv => h.one (mem_compl.mp hv))
  rw [smul_eq_mul,mul_one] at e
  exact (card_le_card sub).trans (card_biUnion_le.trans e)

lemma Separated.clear (h : Separated G S) :
    S.card ≤ (clearSet G S Sᶜ).card + Sᶜ.card := by
  have sub : S ⊆ clearSet G S Sᶜ ∪ Unbalanced.contacts G S Sᶜ := by
    intro v hv
    by_cases hm : ∃ x ∈ Sᶜ, G.Adj x v
    · exact mem_union_right _ (mem_contacts.mpr ⟨hv,hm⟩)
    exact mem_union_left _ (mem_clear.mpr ⟨hv,fun x hx he => hm ⟨x,hx,he.symm⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left h.contacts _))

/-- S is recovered from the coloring by a degree test. -/
theorem recover (h : Separated G S) {b : ℕ} (hb : 1 ≤ b)
    (hc : 2*b+Sᶜ.card ≤ S.card) (hd : ∀ v ∈ S, deg Gᶜ S v < b) (v : V) :
    v ∈ S ↔ Sᶜ.card < deg G univ v := by
  have hp := deg_partition G S v
  constructor
  · intro hv
    have := on_cycle_add G hv
    have := hd v hv
    omega
  intro h'
  by_contra hv
  have := h.one hv
  have := deg_lt G (mem_compl.mpr hv)
  omega

end Unbalanced
end TreeCycle
