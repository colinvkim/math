import Unbalanced.Arms

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {f : U → V} {D : Finset U}

private lemma interior_pair (ht : T.IsTree) (hs : Side T X) (d : Subdiv T X)
    (hd : D.card < X.card) :
    ∃ i ∈ X \ D, ∃ j ∈ Xᶜ \ D, T.Adj i j ∧
    ∃ k ∈ X \ D, ∃ l ∈ Xᶜ \ D, T.Adj k l ∧ (i ≠ k ∨ j ≠ l) := by
  let P := (X \ D).sigma (nb T Dᶜ)
  have n : 1 < P.card := by
    unfold P
    rw [card_sigma]
    simpa [deg] using residual_size (k := 0) ht hs hd (fun i hi => (d i hi).ge)
  obtain ⟨⟨i,j⟩,hj,⟨k,l⟩,hl,ne⟩ := one_lt_card.mp n
  obtain ⟨hi,hj⟩ := mem_sigma.mp hj
  obtain ⟨hk,hl⟩ := mem_sigma.mp hl
  obtain ⟨jd,ij⟩ := mem_nb.mp hj
  obtain ⟨ld,kl⟩ := mem_nb.mp hl
  change T.Adj i j at ij
  change T.Adj k l at kl
  refine ⟨_,hi,j,mem_sdiff.mpr ⟨mem_compl.mpr ((hs ij).mp (mem_sdiff.mp hi).1),
    mem_compl.mp jd⟩,ij,_,hk,l,mem_sdiff.mpr
    ⟨mem_compl.mpr ((hs kl).mp (mem_sdiff.mp hk).1),mem_compl.mp ld⟩,kl,?_⟩
  by_contra! he
  obtain ⟨rfl,rfl⟩ := he
  exact ne rfl

/-- One edge never hosts the remaining forest of a once-subdivided
tree. Two touching edges give a path of length two. -/
private lemma has_pair (ht : T.IsTree) (hs : Side T X) (d : Subdiv T X)
    (ha : X.card = Sᶜ.card+1) (fi : Function.Injective f)
    (fe : ∀ i j, T.Adj i j → Gᶜ.Adj (f i) (f j)) (no : ¬TwoEdges Gᶜ S) :
    ∃ i ∈ X, ∃ j ∈ Xᶜ, T.Adj i j ∧ f i ∈ S ∧ f j ∈ S ∧
    ∃ k ∈ X, ∃ l ∈ Xᶜ, T.Adj k l ∧ f k ∈ S ∧ f l ∈ S ∧
      ((i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k)) := by
  let D := univ.filter fun v => f v ∉ S
  have ho (i) : i ∈ D ↔ f i ∉ S := by simp [D]
  have hd : D.card ≤ Sᶜ.card := card_le_card_of_injOn f
    (fun _ h => mem_compl.mpr ((ho _).mp h)) fi.injOn
  have ins (i) (h : i ∉ D) : f i ∈ S := not_not.mp (mt (ho i).mpr h)
  obtain ⟨i,hi,j,hj,e,k,hk,l,hl,e',ne⟩ := interior_pair ht hs d (by omega : D.card < X.card)
  obtain ⟨ix,id⟩ := mem_sdiff.mp hi
  obtain ⟨jx,jd⟩ := mem_sdiff.mp hj
  obtain ⟨kx,kd⟩ := mem_sdiff.mp hk
  obtain ⟨lx,ld⟩ := mem_sdiff.mp hl
  refine ⟨i,ix,j,jx,e,ins _ id,ins _ jd,k,kx,l,lx,e',ins _ kd,ins _ ld,?_⟩
  by_cases a : i = k
  · exact Or.inl ⟨a,ne.resolve_left (not_not.mpr a)⟩
  by_cases b : j = l
  · exact Or.inr ⟨b,a⟩
  exact (no ⟨_,ins _ id,_,ins _ jd,fe _ _ e,_,ins _ kd,_,ins _ ld,fe _ _ e',
    fi.ne a, fi.ne (fun e => mem_compl.mp lx (e ▸ ix)),
    fi.ne (fun e => mem_compl.mp jx (e.symm ▸ kx)), fi.ne b⟩).elim

/-- With a common hub and no two disjoint internal edges, one arm
must lie entirely inside and all other arms start outside. -/
private lemma at_hub (d : Subdiv T X) (ha : X.card = Sᶜ.card+1)
    (fi : Function.Injective f) (fe : ∀ i j, T.Adj i j → Gᶜ.Adj (f i) (f j))
    (no : ¬TwoEdges Gᶜ S) {y : U} (hy : y ∈ Xᶜ) (hub : ∀ i ∈ X, T.Adj y i)
    (leaf : ∀ j ∈ Xᶜ, j ≠ y → deg T X j = 1) (sy : f y ∈ S) :
    Bent G S (fun v => Hub T X → v ∈ clearSet G S Sᶜ) := by
  have pair (i : ↥X) : ∃ j ∈ Xᶜ, j ≠ y ∧ T.Adj j i.val := by
    obtain ⟨j,hj,ne,e,_⟩ := d.others i.property hy (hub i.val i.property)
    exact ⟨j,hj,ne,e⟩
  choose l ly ln le using pair
  have arm : ∃ i : ↥X, f i.val ∈ S ∧ f (l i) ∈ S := by
    by_contra! bad
    let u (i : ↥X) := if f i.val ∈ S then l i else i.val
    have ui : Function.Injective u := by
      intro i j eq
      unfold u at eq
      split at eq <;> split at eq
      · apply Subtype.ext
        exact leaf_unique (le j) j.property (leaf _ (ly j) (ln j)) i.property (eq ▸ le i)
      · exact (mem_compl.mp (ly i) (eq.symm ▸ j.property)).elim
      · exact (mem_compl.mp (ly j) (eq ▸ i.property)).elim
      exact Subtype.ext eq
    have h : (univ : Finset ↥X).card ≤ Sᶜ.card := by
      apply card_le_card_of_injOn (f ∘ u) _ (fi.comp ui).injOn
      intro i _
      apply mem_compl.mpr
      simp only [Function.comp_apply,u]
      split
      · exact bad _ ‹_›
      · assumption
    rw [card_univ,Fintype.card_coe] at h
    omega
  obtain ⟨i,si,sl⟩ := arm
  have sub : (X.erase i.val).image f ⊆ Sᶜ := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    obtain ⟨ne,kx⟩ := mem_erase.mp hk
    apply mem_compl.mpr
    intro sk
    exact no ⟨_,sl,_,si,fe _ _ (le i),_,sy,_,sk,fe _ _ (hub _ kx),
      fi.ne (ln i),fi.ne (fun e => mem_compl.mp (ly i) (e.symm ▸ kx)),
      fi.ne (hub _ i.property).ne.symm,fi.ne ne.symm⟩
  have eq : (X.erase i.val).image f = Sᶜ := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ fi,card_erase_of_mem i.property]
    omega)
  refine ⟨_,sy,fun _ => mem_clear.mpr ⟨sy,?_⟩,_,si,fe _ _ (hub _ i.property),
    _,sl,fe _ _ (le i).symm,fi.ne (ln i).symm⟩
  intro v hv
  rw [← eq] at hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  exact (compl_adj _ _ _ |>.mp (fe _ _ (hub _ (mem_erase.mp hk).2))).2

/-- The internal red graph in a separated template for a subdivision
is tested by a pair of independent edges and one length-two path test. -/
theorem subdivision_iff (d : Subdiv T X) (ht : T.IsTree) (hs : Side T X)
    (h : Separated G S) (hn : Fintype.card U + Sᶜ.card ≤ S.card)
    (ha : X.card = Sᶜ.card + 1) (a : 2 ≤ X.card) :
    T.IsContained Gᶜ ↔ TwoEdges Gᶜ S ∨
      Bent G S (fun v => Hub T X → v ∈ clearSet G S Sᶜ) := by
  refine ⟨?_,fun e => e.elim (d.of_two ht hs h hn ha a) (d.of_bent ht hs h hn ha a)⟩
  rintro ⟨f⟩
  by_cases two : TwoEdges Gᶜ S
  · exact Or.inl two
  right
  have fi := f.injective'
  have fe (i j) (e : T.Adj i j) : Gᶜ.Adj (f i) (f j) := f.toHom.map_rel e
  obtain ⟨i,hi,j,hj,ij,si,sj,k,hk,l,hl,kl,sk,sl,eq⟩ := has_pair ht hs d ha fi fe two
  by_cases hub : Hub T X
  · obtain ⟨y,hy,all,leaf⟩ := hub
    apply at_hub d ha fi fe two hy all leaf
    by_contra out
    have jy : j ≠ y := fun e => out (e ▸ sj)
    have ly : l ≠ y := fun e => out (e ▸ sl)
    rcases eq with ⟨rfl,ne⟩|⟨rfl,ne⟩
    · obtain ⟨p,_,_,_,uniq⟩ := d.others hi hy (all _ hi)
      exact ne ((uniq j hj jy ij.symm).trans (uniq l hl ly kl.symm).symm)
    exact ne (leaf_unique kl.symm hk (leaf _ hj jy) hi ij.symm)
  rcases eq with ⟨rfl,ne⟩|⟨rfl,ne⟩
  · exact ⟨_,sj,fun e => (hub e).elim,_,si,fe _ _ ij.symm,_,sl,fe _ _ kl,fi.ne ne⟩
  exact ⟨_,si,fun e => (hub e).elim,_,sj,fe _ _ ij,_,sk,fe _ _ kl.symm,fi.ne ne⟩

end Unbalanced
end TreeCycle
