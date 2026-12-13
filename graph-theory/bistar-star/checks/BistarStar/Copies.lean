import BistarStar.Base

/-! Ordinary subgraph copies using Mathlib's containment relation. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

/-- The vertex none is the center. -/
def starGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := (x = none ∧ y ≠ none) ∨ (y = none ∧ x ≠ none)
  symm := fun _ _ h => h.symm
  loopless := ⟨by intro i; tauto⟩

/-- Two disjoint stars with n−1 leaves, and the edge joining their centers. -/
def bistarGraph (n : ℕ) :
    SimpleGraph (Option (Fin (n-1)) ⊕ Option (Fin (n-1))) where
  Adj
    | .inl x, .inl y | .inr x, .inr y => (starGraph (n-1)).Adj x y
    | .inl x, .inr y | .inr x, .inl y => x = none ∧ y = none
  symm := by
    intro i j h
    cases i <;> cases j <;> first | exact Adj.symm h | exact And.symm h
  loopless := ⟨by intro i; cases i <;> exact (starGraph (n-1)).loopless.irrefl _⟩

variable {V : Type} {G : SimpleGraph V} {n : ℕ} {S : Finset V} {x : V}

def branchMap (x : V) {S : Finset V} (hs : S.card = n) (i : Option (Fin n)) : V :=
  i.elim x (fun j => ((equivFinOfCardEq hs).symm j).val)

lemma branch_member (x : V) (hs : S.card = n) (i : Fin n) :
    branchMap x hs (some i) ∈ S := ((equivFinOfCardEq hs).symm i).property

lemma branch_adj (hs : S.card = n) (adj : ∀ y ∈ S, G.Adj x y)
    {i j} (e : (starGraph n).Adj i j) :
    G.Adj (branchMap x hs i) (branchMap x hs j) := by
  rcases e with ⟨rfl,h⟩|⟨rfl,h⟩
  · cases j with
    | none => contradiction
    | some u => exact adj _ (branch_member x hs u)
  · cases i with
    | none => contradiction
    | some u => exact (adj _ (branch_member x hs u)).symm

lemma branch_inj (hs : S.card = n) (adj : ∀ y ∈ S, G.Adj x y) :
    Function.Injective (branchMap x hs) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact ((adj _ (branch_member x hs j)).ne he).elim
  · exact ((adj _ (branch_member x hs i)).ne he.symm).elim
  · exact congrArg some ((equivFinOfCardEq hs).symm.injective (Subtype.ext he))

theorem star_iff : Star G n ↔ starGraph n ⊑ G := by
  constructor
  · rintro ⟨v,T,ht,adj⟩
    exact ⟨⟨⟨branchMap v ht,fun e => branch_adj ht adj e⟩,branch_inj ht adj⟩⟩
  rintro ⟨f⟩
  let g : Fin n ↪ V := ⟨fun i => f (some i),fun _ _ h => Option.some.inj (f.injective h)⟩
  refine ⟨f none,univ.map g,by simp,?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hy
  exact f.toHom.map_adj (show (starGraph n).Adj none (some i) from Or.inl ⟨rfl,by simp⟩)

theorem bistar_iff : Bistar G n ↔ bistarGraph n ⊑ G := by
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
  let g : Fin (n-1) ↪ V :=
    ⟨fun i => f (.inl (some i)),fun _ _ h => Option.some.inj (Sum.inl.inj (f.injective h))⟩
  let k : Fin (n-1) ↪ V :=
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
      (show (bistarGraph n).Adj (.inl none) (.inl (some i)) from Or.inl ⟨rfl,by simp⟩)⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact ⟨f.injective.ne (by simp),f.toHom.map_adj
      (show (bistarGraph n).Adj (.inr none) (.inr (some i)) from Or.inl ⟨rfl,by simp⟩)⟩

end BistarStar
