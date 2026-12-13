import TreeCycle.Circuit

/-! A single path rotation serves both the endpoint degree bound and the
outside path containing all high-degree vertices. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable [DecidableEq V] {p q C : List V} {x y u w : V}

lemma Route.wrap (h : Route G p x y) : p.formPerm y = x := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp h.first
  have he := h.last
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at he
  rw [← he, List.formPerm_apply_getLast]

lemma Route.pivot (h : Route G p x y) (hn : p.Nodup) (hu : u ∈ p)
    (ha : G.Adj x (p.formPerm u)) :
    ∃ q, q.Perm p ∧ Route G q u y := by
  have une : u ≠ y := by
    rintro rfl
    exact ha.ne h.wrap.symm
  obtain ⟨s,t,rfl,_⟩ := List.eq_append_cons_of_mem hu
  let L := s ++ [u]
  have e : s ++ u :: t = L ++ t := by simp [L]
  rw [e] at hn h ha ⊢
  have tn : t ≠ [] := by
    intro te
    have he := h.last
    simp [te,L] at he
    exact une he
  have ln : L ≠ [] := by simp [L]
  have hl : L.head? = some x := by
    simpa only [List.head?_append_of_ne_nil _ ln] using h.first
  have ht : t.getLast? = some y := by
    simpa only [List.getLast?_append_of_ne_nil _ tn] using h.last
  have hs : t.head? = some ((L ++ t).formPerm u) := by
    rw [List.formPerm_eq_of_isRotated hn List.isRotated_append]
    have hz : (t ++ L).getLast? = some u := by simp [L]
    rw [← List.head?_append_of_ne_nil (l₂ := L) _ tn]
    exact head_at_last hz
  have hb := List.isChain_append.mp h.chain
  have hL : Route G L x u := ⟨hb.1, hl, by simp [L]⟩
  have hT : Route G t ((L ++ t).formPerm u) y := ⟨hb.2.1, hs, ht⟩
  exact ⟨_, (List.reverse_perm L).append_right t, hL.rev.join hT ha⟩

lemma Route.blocked (h : Route G p x y) (hn : p.Nodup) (w : V)
    (hno : ∀ q, q.Perm p → ∀ u, Route G q u y → ¬ G.Adj w u) :
    deg G p.toFinset x + deg G p.toFinset w ≤ p.length ∧
      (w = y → deg G p.toFinset x + deg G p.toFinset w < p.length) := by
  let A := nb G p.toFinset x
  let B := (nb G p.toFinset w).image p.formPerm
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro t ht hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨ham, haw⟩ := mem_nb.mp ha
    obtain ⟨q, hq, hr⟩ := h.pivot hn (List.mem_toFinset.mp ham) (mem_nb.mp ht).2
    exact hno q hq a hr haw
  have hc : (A ∪ B).card = deg G p.toFinset x + deg G p.toFinset w := by
    rw [card_union_of_disjoint hd, show B.card = _ from
      card_image_of_injective (nb G p.toFinset w) p.formPerm.injective]
    rfl
  have sub : A ∪ B ⊆ p.toFinset := by
    apply union_subset (nb_sub _ _ _)
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    exact List.mem_toFinset.mpr
      (List.formPerm_apply_mem_of_mem (List.mem_toFinset.mp (mem_nb.mp ha).1))
  rw [← hc, ← List.toFinset_card_of_nodup hn]
  refine ⟨card_le_card sub, ?_⟩
  rintro rfl
  apply card_lt_card
  refine ⟨sub, ?_⟩
  intro hh
  rcases mem_union.mp (hh (List.mem_toFinset.mpr h.left)) with ha | hb
  · exact (mem_nb.mp ha).2.ne rfl
  obtain ⟨a, ha, he⟩ := mem_image.mp hb
  exact (mem_nb.mp ha).2.ne (p.formPerm.injective (h.wrap.trans he.symm))

lemma Longest.end_sum (hc : Longest G C) (h : Route G p x y) (hn : p.Nodup)
    (hp : C.length < p.length) :
    deg G p.toFinset x + deg G p.toFinset y < p.length := by
  suffices no : ∀ q, q.Perm p → ∀ u, Route G q u y → ¬G.Adj y u from
    (h.blocked hn y no).2 rfl
  intro q hq u hr he
  have hl := hq.length_eq
  have h3 := hc.three
  have hm := hc.maximal _ (hr.circuit (hq.nodup_iff.mpr hn) (by omega) he)
  omega

lemma disjoint_deg {S : Finset V} (h : ∀ a ∈ S, G.Adj x a → ¬G.Adj y a) :
    deg G S x + deg G S y ≤ S.card := by
  have hd : Disjoint (nb G S x) (nb G S y) := by
    rw [Finset.disjoint_left]
    exact fun a ha hb => h a (mem_nb.mp ha).1 (mem_nb.mp ha).2 (mem_nb.mp hb).2
  unfold deg
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (nb_sub _ _ _) (nb_sub _ _ _))

/-- The high restricted degree condition is imposed only on H. -/
lemma cover_high (G : SimpleGraph V) {H Z : Finset V} (hs : H ⊆ Z)
    (hne : H.Nonempty) (hdeg : ∀ x ∈ H, Z.card < 2 * deg G Z x) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ p, Route G p x y ∧ p.Nodup ∧ p.toFinset ⊆ Z ∧
      H.card ≤ p.length := by
  let P (k : ℕ) := ∃ x ∈ H, ∃ y ∈ H, ∃ p, Route G p x y ∧ p.Nodup ∧
    p.toFinset ⊆ Z ∧ p.length = k
  have hb : ∀ k, P k → k ≤ Z.card := by
    rintro _ ⟨x,_,y,_,p,_,hn,hp,rfl⟩
    rw [← List.toFinset_card_of_nodup hn]
    exact card_le_card hp
  obtain ⟨a,ha⟩ := hne
  have h1 : P 1 := ⟨a,ha,a,ha,[a],single G a,by simp,by simpa using hs ha,rfl⟩
  obtain ⟨x,hx,y,hy,p,h,hn,hp,he⟩ := Nat.findGreatest_spec (P := P) (hb 1 h1) h1
  have hmax (k) (hk : P k) : k ≤ p.length := by
    rw [he]
    exact Nat.le_findGreatest (P := P) (hb k hk) hk
  refine ⟨x,hx,y,hy,p,h,hn,hp,?_⟩
  rw [← List.toFinset_card_of_nodup hn]
  apply card_le_card
  intro w hw
  by_contra hw'
  have hwz := hs hw
  have out : w ∉ p := by simpa using hw'
  have hno : ∀ q, q.Perm p → ∀ u, Route G q u y → ¬G.Adj w u := by
    intro q hq u hr hwu
    have hwq : w ∉ q := fun e => out (hq.mem_iff.mp e)
    have hqz : q.toFinset ⊆ Z := by rw [same_set hq]; exact hp
    have nt : (w :: q).Nodup := List.nodup_cons.mpr ⟨hwq,hq.nodup_iff.mpr hn⟩
    have sub : (w :: q).toFinset ⊆ Z := by simpa [insert_subset_iff] using And.intro hwz hqz
    have hl := hmax _ ⟨w,hw,y,hy,w :: q,(single G w).join hr hwu,nt,sub,rfl⟩
    simp [hq.length_eq] at hl
  have hon := (h.blocked hn w hno).1
  have hoff : deg G (Z \ p.toFinset) x + deg G (Z \ p.toFinset) w ≤
      (Z \ p.toFinset).card := by
    apply disjoint_deg
    intro b hbi hxb hwb
    obtain ⟨hbz,hbp⟩ := mem_sdiff.mp hbi
    have nt : (w :: b :: p).Nodup := by
      simp [hwb.ne, out, hn, show b ∉ p by simpa using hbp]
    have sub : (w :: b :: p).toFinset ⊆ Z := by
      simpa [insert_subset_iff] using And.intro hwz (And.intro hbz hp)
    have hl := hmax _ ⟨w,hw,y,hy,w :: b :: p,
      ((single G w).join (single G b) hwb).join h hxb.symm,nt,sub,rfl⟩
    simp at hl
  have hc := card_sdiff_add_card_eq_card hp
  rw [List.toFinset_card_of_nodup hn] at hc
  have hdx := hdeg x hx
  have hdw := hdeg w hw
  have hsx := deg_split G x hp
  have hsw := deg_split G w hp
  omega

end TreeCycle
