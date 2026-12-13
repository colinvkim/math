import BistarStar.Labels
import BistarStar.Pairs

/-! Canonical indexing of the symbols and the eight rows. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

open Check

variable {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ} {v : V}

lemma two_sites {L : Finset V} (h : 2 ≤ (fiber G v L).card) :
    ∃ x y, x ≠ y ∧ x ∈ rest G v ∧ y ∈ rest G v ∧
      tagOf G v x = L ∧ tagOf G v y = L := by
  obtain ⟨T,sub,ht⟩ := exists_subset_card_eq h
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ht
  rw [insert_subset_iff,singleton_subset_iff] at sub
  obtain ⟨hx,ex⟩ := mem_filter.mp sub.1
  obtain ⟨hy,ey⟩ := mem_filter.mp sub.2
  exact ⟨x,y,ne,hx,hy,ex,ey⟩

lemma index_four {L : Finset V} (h : Tight G n v)
    (sub : L ⊆ side G v) (two : L.card = 2) :
    ∃ a : Fin 4 ↪ V, univ.map a = side G v ∧
      (bits 4 3).map a = L ∧ (bits 4 12).map a = side G v \ L := by
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp two
  obtain ⟨k,l,kl,f⟩ := card_eq_two.mp (h.complement_size sub two)
  have no : Disjoint ({i,j} : Finset V) ({k,l} : Finset V) := by
    rw [← e,← f]
    exact disjoint_left.mpr fun _ hz hy => (mem_sdiff.mp hy).2 hz
  simp at no
  let g (z : Fin 4) := if z = 0 then i else if z = 1 then j else if z = 2 then k else l
  have gi : Function.Injective g := by
    intro u w
    fin_cases u <;> fin_cases w <;> simp [g] <;> grind
  let a : Fin 4 ↪ V := ⟨g,gi⟩
  have one : (bits 4 3).map a = L := by
    rw [show bits 4 3 = {0,1} by decide,e,map_insert,map_singleton]
    rfl
  have two' : (bits 4 12).map a = side G v \ L := by
    rw [show bits 4 12 = {2,3} by decide,f,map_insert,map_singleton]
    rfl
  refine ⟨a,?_,one,two'⟩
  rw [show (univ : Finset (Fin 4)) = bits 4 3 ∪ bits 4 12 by decide,
    map_union,one,two',union_sdiff_of_subset sub]

theorem Tight.impossible (h : Tight G n v) (hu : n ≤ 6) : False := by
  obtain ⟨L,sub,two,dup⟩ := h.duplicate hu
  obtain ⟨x,y,xy,hx,hy,lx,ly⟩ := two_sites dup
  obtain ⟨z,w,zw,hz,hw,lz,lw⟩ := two_sites ((h.balance sub two) ▸ dup :
    2 ≤ (fiber G v (side G v \ L)).card)
  obtain ⟨a,aa,first,last⟩ := index_four h sub two
  have tagged (i : Fin 8) : ∃ p ∈ rest G v, tagOf G v p = (bits 4 (label i)).map a := by
    refine h.pair_set ?_ ?_
    · rw [← aa]; exact map_subset_map.mpr (subset_univ _)
    · rw [card_map]
      exact (by decide : ∀ j : Fin 8, (bits 4 (label j)).card = 2) i
  choose q hq lq using tagged
  let r (i : Fin 8) := if i = 0 then x else if i = 1 then y else
    if i = 2 then z else if i = 3 then w else q i
  have rr (i) : r i ∈ rest G v := by
    unfold r; split_ifs <;> first | exact hx | exact hy | exact hz | exact hw | exact hq _
  have lab (i : Fin 8) : tagOf G v (r i) = (bits 4 (label i)).map a := by
    unfold r; split_ifs with m m m m
    · subst i; exact lx.trans first.symm
    · subst i; exact ly.trans first.symm
    · subst i; exact lz.trans last.symm
    · subst i; exact lw.trans last.symm
    exact lq _
  have ri : Function.Injective r := by
    intro i j same
    have eq := (lab i).symm.trans ((congrArg (tagOf G v) same).trans (lab j))
    have distinct : ∀ b c : Fin 8, bits 4 (label b) = bits 4 (label c) →
        b = c ∨ b = 0 ∧ c = 1 ∨ b = 1 ∧ c = 0 ∨
        b = 2 ∧ c = 3 ∨ b = 3 ∧ c = 2 := by decide
    rcases distinct i j (map_inj.mp eq) with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact (xy same).elim
    · exact (xy same.symm).elim
    · exact (zw same).elim
    · exact (zw same.symm).elim
  let u : Fin 8 ↪ V := ⟨r,ri⟩
  have inside : univ.map u ⊆ rest G v := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact rr i
  have le := card_le_card inside
  rw [h.rest_size,card_map,card_univ,Fintype.card_fin] at le
  have eq : n = 6 := by omega
  subst n
  have uu := eq_of_subset_of_card_le inside (by
    rw [h.rest_size,card_map,card_univ,Fintype.card_fin])
  exact h.no_labels a u aa uu lab

theorem small_upper (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 6) : Forces (2*n+1) n := by
  intro V _ card G
  by_contra bad
  obtain ⟨v,h⟩ := ((avoid_iff (by omega : 1 ≤ n) (by omega)).mpr bad).tight card hn hu
  exact h.impossible hu

end BistarStar
