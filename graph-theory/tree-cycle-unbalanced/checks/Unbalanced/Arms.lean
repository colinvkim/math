import Unbalanced.Bend

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {x y j l : U} {v w u : V} {D : Finset U}

omit [Fintype V] in
private lemma place_arm (d : Subdiv T X) (h : Separated G S) (hx : x ∈ X) (hy : y ∈ Xᶜ)
    (e : T.Adj y x) (s : D ⊆ Xᶜ) (no : y ∉ D) {f : U → V} (fo : ∀ i ∈ D, f i ∉ S)
    (hv : v ∈ S) (hw : w ∈ S) (edge : Gᶜ.Adj v w) :
    ∃ p : U → V, Set.InjOn p (↑({x,y} : Finset U) : Set U) ∧
      (∀ i ∈ ({x,y} : Finset U), p i ∈ ({v,w} : Finset V)) ∧
      Gᶜ.Adj (p y) (p x) ∧ ∀ k ∈ D, T.Adj x k → ¬ G.Adj (p x) (f k) := by
  obtain ⟨r,_,_,_,uniq⟩ := d.others hx hy e
  have good : ∃ a ∈ ({v,w} : Finset V), ∃ b ∈ ({v,w} : Finset V), Gᶜ.Adj b a ∧
      ∀ k ∈ D, T.Adj x k → ¬ G.Adj a (f k) := by
    by_cases test : ∀ k ∈ D, T.Adj x k → ¬ G.Adj v (f k)
    · exact ⟨v,by simp,w,by simp,edge.symm,test⟩
    push Not at test
    obtain ⟨k,hk,ek,adj⟩ := test
    have eq (i) (hi : i ∈ D) (ei : T.Adj x i) : i = r :=
      uniq _ (s hi) (fun e => no (e ▸ hi)) ei.symm
    refine ⟨w,by simp,v,by simp,edge,?_⟩
    intro i hi ei he
    have eq' := (eq i hi ei).trans (eq k hk ek).symm
    subst i
    exact edge.ne (card_le_one.mp (h.one (fo k hk)) _
      (mem_nb.mpr ⟨hv,adj.symm⟩) _ (mem_nb.mpr ⟨hw,he.symm⟩))
  obtain ⟨a,ha,b,hb,ba,ok⟩ := good
  let p (i : U) := if i = x then a else b
  have px : p x = a := if_pos rfl
  have py : p y = b := if_neg e.ne
  refine ⟨p,?_,?_,by rwa [py,px],by rwa [px]⟩
  · intro i hi j hj
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp only [px,py,ba.ne,ba.ne.symm,false_implies,implies_true]
  intro i _
  unfold p
  split <;> assumption

/-- Two disjoint internal edges host the terminal arms of any
once-subdivided tree with at least two original edges. -/
theorem Subdiv.of_two (d : Subdiv T X) (ht : T.IsTree) (hs : Side T X)
    (h : Separated G S) (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (ha : X.card = Sᶜ.card + 1) (a : 2 ≤ X.card) (two : TwoEdges Gᶜ S) :
    T.IsContained Gᶜ := by
  obtain ⟨v,hv,w,hw,e,u,hu,r,hr,e',vu,vr,wu,wr⟩ := two
  obtain ⟨y,hy,l,hl,yl,dy,dl,x,hx,j,hj,xj,ey,el⟩ := d.twigs ht hs a
  let D := (Xᶜ.erase y).erase l
  have sub : D ⊆ Xᶜ := (erase_subset _ _).trans (erase_subset _ _)
  have ny : y ∉ D := fun m => (mem_erase.mp (mem_erase.mp m).2).1 rfl
  have nl : l ∉ D := fun m => (mem_erase.mp m).1 rfl
  have n : D.card = Sᶜ.card := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨yl.symm,hl⟩), card_erase_of_mem hy,d.order ht hs]
    omega
  obtain ⟨f,ff,fi,_⟩ := place_with (L := D) (X := D) (A := Sᶜ) (W := Sᶜ)
    Subset.rfl Subset.rfl n n.le v
  have fo (i) (hi : i ∈ D) := mem_compl.mp (ff i hi)
  obtain ⟨p,pi,po,pe,ok⟩ := place_arm d h hx hy ey sub ny fo hv hw e
  obtain ⟨q,qi,qo,qe,ok'⟩ := place_arm d h hj hl el sub nl fo hu hr e'
  let A := ({x,y} : Finset U)
  let B := ({j,l} : Finset U)
  let g (i) := if i ∈ A then p i else q i
  have xl : x ≠ l := fun e => mem_compl.mp hl (e ▸ hx)
  have jy : j ≠ y := fun e => mem_compl.mp hy (e ▸ hj)
  have gp (i) (hi : i ∈ A) : g i = p i := if_pos hi
  have gq (i) (hi : i ∈ B) : g i = q i := by
    apply if_neg
    simp only [A,B,mem_insert,mem_singleton] at hi ⊢
    grind
  have lr (i) (hi : i ∈ support T D) (ix : i ∉ X) : i = y ∨ i = l := by
    by_contra! he
    exact (mem_support.mp hi).1 (mem_erase.mpr ⟨he.2,mem_erase.mpr
      ⟨he.1,mem_compl.mpr ix⟩⟩)
  have which (i) (hi : i ∈ support T D) (ix : i ∈ X) : i = x ∨ i = j := by
    obtain ⟨id,k,kd,ik⟩ := mem_support.mp hi
    rcases lr k (mem_support.mpr ⟨kd,i,id,ik.symm⟩) ((hs ik).mp ix) with rfl|rfl
    · exact Or.inl (leaf_unique ey hx dy ix ik.symm)
    exact Or.inr (leaf_unique el hj dl ix ik.symm)
  have cover (i) (hi : i ∈ support T D) : i ∈ A ∨ i ∈ B := by
    by_cases ix : i ∈ X
    · exact (which i hi ix).imp (fun e => mem_insert.mpr (.inl e))
        (fun e => mem_insert.mpr (.inl e))
    simpa [A,B,show i ≠ x from fun e => ix (e.symm ▸ hx),
      show i ≠ j from fun e => ix (e.symm ▸ hj)] using lr _ hi ix
  have sep (i) (hi : i ∈ A) (k) (hk : k ∈ B) : g i ≠ g k := by
    rw [gp i hi,gq k hk]
    have a := po _ hi
    have b := qo _ hk
    simp only [mem_insert,mem_singleton] at a b
    grind
  have inner (i) (hi : i ∈ support T D) (iy : i ∉ X) (k) (ik : T.Adj i k) :
      Gᶜ.Adj (g i) (g k) := by
    have kx := (hs ik.symm).mpr iy
    rcases lr i hi iy with eq|eq
    · subst i
      have := leaf_unique ey hx dy kx ik
      subst k
      rw [gp _ (by simp [A]),gp _ (by simp [A])]
      exact pe
    subst i
    have := leaf_unique el hj dl kx ik
    subst k
    rw [gq _ (by simp [B]),gq _ (by simp [B])]
    exact qe
  refine extend_pattern h hn x fi fo (fun i hi k hk e =>
    ((hs e.symm).mpr (mem_compl.mp (sub hi)) |> mem_compl.mp (sub hk) |>.elim))
    (g := g) ?_ ?_ ?_ ?_
  · intro i hi k hk eq
    rcases cover i hi with i₁|i₂ <;> rcases cover k hk with k₁|k₂
    · rw [gp _ i₁,gp _ k₁] at eq
      exact pi i₁ k₁ eq
    · exact (sep i i₁ k k₂ eq).elim
    · exact (sep k k₁ i i₂ eq.symm).elim
    rw [gq _ i₂,gq _ k₂] at eq
    exact qi i₂ k₂ eq
  · intro i hi
    rcases cover i hi with a|b
    · rw [gp i a]
      exact (mem_insert.mp (po _ a)).elim (fun e => e.symm ▸ hv)
        (fun e => (mem_singleton.mp e).symm ▸ hw)
    rw [gq i b]
    exact (mem_insert.mp (qo _ b)).elim (fun e => e.symm ▸ hu)
      (fun e => (mem_singleton.mp e).symm ▸ hr)
  · intro i hi k hk ik
    rcases which i hi ((hs ik).mpr (mem_compl.mp (sub hk))) with eq|eq
    · subst i
      rw [gp _ (by simp [A])]
      exact ok _ hk ik
    subst i
    rw [gq _ (by simp [B])]
    exact ok' _ hk ik
  intro i hi k hk ik
  by_cases ix : i ∈ X
  · exact (inner k hk ((hs ik).mp ix) i ik.symm).symm
  exact inner i hi ix k ik

end Unbalanced
end TreeCycle
