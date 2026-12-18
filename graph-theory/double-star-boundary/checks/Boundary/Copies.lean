import BistarStar.Copies

/-! Double stars, with the two parameters counting leaves. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

def tree (n m : ℕ) : SimpleGraph (Option (Fin n) ⊕ Option (Fin m)) where
  Adj
    | .inl x, .inl y => (starGraph n).Adj x y
    | .inr x, .inr y => (starGraph m).Adj x y
    | .inl x, .inr y => x = none ∧ y = none
    | .inr y, .inl x => y = none ∧ x = none
  symm := by
    intro i j h
    cases i <;> cases j <;> first | exact Adj.symm h | exact And.symm h
  loopless := ⟨by
    intro i
    cases i
    · exact (starGraph n).loopless.irrefl _
    · exact (starGraph m).loopless.irrefl _⟩

variable {V : Type} {G : SimpleGraph V} {x y : V} {n m : ℕ}

def CopyAt (G : SimpleGraph V) (n m : ℕ) : Prop :=
  ∃ x y : V, G.Adj x y ∧ ∃ S T : Finset V,
    S.card = n ∧ T.card = m ∧ Disjoint S T ∧
    (∀ z ∈ S, z ≠ y ∧ G.Adj x z) ∧ (∀ z ∈ T, z ≠ x ∧ G.Adj y z)

theorem copy_iff : CopyAt G n m ↔ tree n m ⊑ G := by
  constructor
  · rintro ⟨v,w,e,L,R,hl,hr,d,left,right⟩
    have l (x) (h : x ∈ L) := (left x h).2
    have r (x) (h : x ∈ R) := (right x h).2
    have apart (i j) : branchMap v hl i ≠ branchMap w hr j := by
      cases i with
      | none =>
        cases j with
        | none => exact e.ne
        | some y => exact Ne.symm (right _ (branch_member w hr y)).1
      | some x =>
        cases j with
        | none => exact (left _ (branch_member v hl x)).1
        | some y =>
          intro z
          exact disjoint_left.mp d (branch_member v hl x) (z.symm ▸ branch_member w hr y)
    refine ⟨⟨⟨Sum.elim (branchMap v hl) (branchMap w hr),?_⟩,?_⟩⟩
    · rintro (i|i) (j|j) h
      · exact branch_adj hl l h
      · obtain ⟨rfl,rfl⟩ := (show i = none ∧ j = none from h); exact e
      · obtain ⟨rfl,rfl⟩ := (show i = none ∧ j = none from h); exact e.symm
      · exact branch_adj hr r h
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (branch_inj hl l h)
      · exact (apart i j h).elim
      · exact (apart j i h.symm).elim
      · exact congrArg Sum.inr (branch_inj hr r h)
  rintro ⟨f⟩
  let g : Fin n ↪ V :=
    ⟨fun i => f (.inl (some i)),fun _ _ h => Option.some.inj (Sum.inl.inj (f.injective h))⟩
  let k : Fin m ↪ V :=
    ⟨fun i => f (.inr (some i)),fun _ _ h => Option.some.inj (Sum.inr.inj (f.injective h))⟩
  refine ⟨f (.inl none),f (.inr none),f.toHom.map_adj ⟨rfl,rfl⟩,
    univ.map g,univ.map k,by simp,by simp,disjoint_left.mpr ?_,?_,?_⟩
  · intro y hy hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    obtain ⟨j,_,he⟩ := mem_map.mp hz
    cases f.injective he
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact ⟨f.injective.ne (by simp),f.toHom.map_adj
      (show (tree n m).Adj (.inl none) (.inl (some i)) from Or.inl ⟨rfl,by simp⟩)⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact ⟨f.injective.ne (by simp),f.toHom.map_adj
      (show (tree n m).Adj (.inr none) (.inr (some i)) from Or.inl ⟨rfl,by simp⟩)⟩

def Free (G : SimpleGraph V) (n m : ℕ) : Prop :=
  ¬ (tree n m ⊑ G ∨ tree n m ⊑ Gᶜ)

lemma Free.flip (h : Free G n m) : Free Gᶜ n m := by
  simpa only [Free, compl_compl, or_comm] using h

variable [Fintype V]

lemma total (G : SimpleGraph V) (x : V) :
    deg G univ x + deg Gᶜ univ x + 1 = Fintype.card V := by
  have d := deg_compl G univ x
  rw [card_erase_of_mem (mem_univ _), card_univ] at d
  have := deg_lt G (mem_univ x)
  rw [card_univ] at this
  omega

lemma av (e : Gᶜ.Adj x y) :
    (available G x y).card + 1 = deg Gᶜ univ x := by
  have a := mem_nb.mpr ⟨mem_univ _,e⟩
  rw [available, card_erase_of_mem a, deg, Nat.sub_add_cancel (card_pos.mpr ⟨_,a⟩)]

lemma place (e : Gᶜ.Adj x y) (dx : n < deg Gᶜ univ x)
    (dy : m < deg Gᶜ univ y)
    (cover : n + m ≤ (available G x y ∪ available G y x).card) :
    tree n m ⊑ Gᶜ := by
  obtain ⟨S,T,hs,ht,st,ns,nt⟩ := leaves _ _ _ _ (by have := av e; omega)
    (by have := av e.symm; omega) cover
  exact copy_iff.mp ⟨x,y,e,S,T,hs,ht,st,fun _ hz => mem_available.mp (ns hz),
    fun _ hz => mem_available.mp (nt hz)⟩

lemma Free.huge (h : Free G n m) (dx : n + m < deg G univ x)
    (e : G.Adj x y) : deg G univ y ≤ m := by
  by_contra! dy
  have r := h.flip
  have b : Gᶜᶜ.Adj x y := by simpa
  have big : n + m < deg Gᶜᶜ univ x := by simpa
  have other : m < deg Gᶜᶜ univ y := by simpa
  apply r
  right
  apply place b (by omega) other
  have := av b
  exact (show n+m ≤ (available Gᶜ x y).card by omega).trans
    (card_le_card subset_union_left)

/-- Grossman–Harary–Klawe, Lemma 3.4. -/
lemma Free.bound (h : Free G n m) (size : n + 2*m + 2 ≤ Fintype.card V)
    (x : V) : deg G univ x ≤ n + m := by
  by_contra! dx
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nb G univ x).card from
    (by change 0 < deg G univ x; omega))
  have small (z) (hz : z ∈ nb G univ x) := h.huge dx (mem_nb.mp hz).2
  have big (z) (hz : z ∈ nb G univ x) : n + m < deg Gᶜ univ z := by
    have := small z hz
    have := total G z
    omega
  have du := small u hu
  have d := mem_nb.mpr ⟨mem_univ x,(mem_nb.mp hu).2.symm⟩
  have : 0 < deg G univ u := card_pos.mpr ⟨x,d⟩
  have sub : (nb G univ x).erase u ⊆ (nb G univ u).erase x := by
    intro v hv
    obtain ⟨vu,vx⟩ := mem_erase.mp hv
    have ex := (mem_nb.mp vx).2
    refine mem_erase.mpr ⟨ex.ne.symm,mem_nb.mpr ⟨mem_univ _,?_⟩⟩
    by_contra bad
    have := h.flip.huge (big u hu) ((G.compl_adj u v).mpr ⟨vu.symm,bad⟩)
    have := big v vx
    omega
  have l := card_le_card sub
  rw [card_erase_of_mem hu,card_erase_of_mem d] at l
  unfold deg at *
  omega

/-- Every potential bridge with a large end has a small neighborhood union. -/
lemma Free.inter (h : Free G n m) (size : n + 2*m + 2 ≤ Fintype.card V)
    (e : Gᶜ.Adj x y) (dx : n < deg Gᶜ univ x) :
    Fintype.card V ≤ n + m + 1 + cc G x y := by
  have := h.bound size y
  have := total G y
  have := union_count (G := G) e.ne
  by_contra! le
  exact h (Or.inr (place e dx (by omega) (by omega)))

structure Conditions (G : SimpleGraph V) (n m : ℕ) : Prop where
  cap : ∀ x, deg G univ x ≤ n
  meet : ∀ x y, ¬ G.Adj x y → Fintype.card V ≤ n + m + 1 + cc G x y

lemma Free.conditions (h : Free G n m) (size : n + 2*m + 2 ≤ Fintype.card V)
    (twice : 2*n + 2 ≤ Fintype.card V) (cap : ∀ x, deg G univ x ≤ n) :
    Conditions G n m := by
  refine ⟨cap, fun x y miss => ?_⟩
  have := total G x
  by_cases xy : x = y
  · subst y
    have diag : cc G x x = deg G univ x := by
      rw [cc,deg,deg]
      congr 1
      ext
      simp
    have := h.flip.bound size x
    omega
  have := cap x
  exact h.inter size ((G.compl_adj x y).mpr ⟨xy,miss⟩) (by omega)

theorem Conditions.excludes (h : Conditions G n m) : Free G n m := by
  rintro (blue|red)
  · obtain ⟨x,y,e,S,T,hs,_,_,l,_⟩ := copy_iff.mpr blue
    have sub : insert y S ⊆ nb G univ x := by
      intro z hz
      refine mem_nb.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact e
      · exact (l z hz).2
    have le := card_le_card sub
    rw [card_insert_of_notMem (fun hy => (l _ hy).1 rfl),hs] at le
    have := h.cap x
    unfold deg at this
    omega
  obtain ⟨x,y,e,S,T,hs,ht,d,l,r⟩ := copy_iff.mpr red
  have sub : S ∪ T ⊆ available G x y ∪ available G y x :=
    union_subset_union (fun _ hx => mem_available.mpr (l _ hx))
      (fun _ hy => mem_available.mpr (r _ hy))
  have le := card_le_card sub
  rw [card_union_of_disjoint d,hs,ht] at le
  have := h.meet x y ((G.compl_adj _ _).mp e).2
  have := union_count (G := G) e.ne
  omega

end Boundary
