import Unbalanced.Classification

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {D M Q K : Finset U} {k : ℕ}

omit [Fintype U] in
lemma piece_outside {F : Finset (Finset U)} (ht : T.IsTree)
    (hp : Pieces T M F) (hk : K ∈ F) {y : U} (hy : y ∉ K) :
    deg T K y ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_nb.mp hi
  obtain ⟨hj,hj'⟩ := mem_nb.mp hj
  by_contra ne
  obtain ⟨p,path,nd,sub⟩ := hp.path K hk i hi j hj
  have h₁ := List.length_pos_iff.mpr path.ne
  have h₂ : p.length ≠ 1 := by
    intro he
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp he
    exact ne ((List.mem_singleton.mp path.left).trans (List.mem_singleton.mp path.right).symm)
  have hn : ([y] ++ p).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hy (sub y h),nd⟩
  have hc := ((single T y).join path hi').circuit hn (by simp; omega) hj'.symm
  obtain ⟨_,walk,cycle,_⟩ := hc.hasCycle
  exact ht.2 walk cycle

omit [Fintype U] in
private lemma positive_piece (T : SimpleGraph U) (M Q : Finset U) (h : Q.card < M.card) :
    ∃ F, Pieces T (M ∪ Q) F ∧ ∃ K ∈ F, (K ∩ Q).card < (K ∩ M).card := by
  obtain ⟨F,p⟩ := pieces T (M ∪ Q)
  have sum (B : Finset U) (sub : B ⊆ M ∪ Q) :
      (∑ K ∈ F, (K ∩ B).card) = B.card := by
    have di : (↑F : Set (Finset U)).PairwiseDisjoint (fun K => K ∩ B) :=
      p.disjoint.mono_on (fun _ _ => inter_subset_left)
    rw [← card_biUnion di,← show F.biUnion id ∩ B = F.biUnion (fun K => K ∩ B) from biUnion_inter F id B,
      p.cover,inter_eq_right.mpr sub]
  have eq₁ := sum Q subset_union_right
  have eq₂ := sum M subset_union_left
  rw [← eq₁,← eq₂] at h
  exact ⟨F,p,exists_lt_of_sum_lt h⟩

/-- Prune to a union of stars. All edges within the new deletion
set were already present within the old one. -/
theorem prune (ht : T.IsTree) (hs : Side T X)
    (hd : D.card < X.card) (hb : ∀ x ∉ D, deg T Dᶜ x ≤ k) :
    ∃ E : Finset U, (∀ x ∈ E, ∀ y ∈ E, T.Adj x y → x ∈ D ∧ y ∈ D) ∧
      E.card < X.card ∧
      (∀ x ∈ X, x ∉ E → deg T Eᶜ x ≤ k) ∧
      (∀ y ∉ X, y ∉ E → deg T Eᶜ y ≤ 1) := by
  let M := X \ D
  let Q := D \ X
  have hq : Q.card < M.card := by
    have e := card_sdiff_add_card D X
    rw [union_comm,← card_sdiff_add_card] at e
    unfold M Q
    omega
  obtain ⟨F,p,K,hK,big⟩ := positive_piece T M Q hq
  let E := (X \ (K ∩ M)) ∪ (K ∩ Q)
  have hM : K ∩ M ⊆ X := fun _ hx => (mem_sdiff.mp (mem_inter.mp hx).2).1
  have hQ (y) (hy : y ∈ K ∩ Q) : y ∈ D ∧ y ∉ X :=
    mem_sdiff.mp (mem_inter.mp hy).2
  have small : E.card < X.card := by
    have := card_sdiff_add_card_eq_card hM
    unfold E
    exact lt_of_le_of_lt (card_union_le _ _) (by omega)
  have left (x) (hx : x ∈ X) : x ∉ E ↔ x ∈ K ∩ M := by
    simp only [E,mem_union,mem_sdiff,mem_inter,M,Q]
    tauto
  have right (y) (hy : y ∉ X) : y ∈ E ↔ y ∈ K ∩ Q := by
    simp [E,hy]
  have edge (x y) (hx : x ∈ X) (e : T.Adj x y) (he : y ∈ E)
      (xe : x ∈ E) : x ∈ D ∧ y ∈ D := by
    have hy := (right y ((hs e).mp hx)).mp he
    refine ⟨?_,(hQ y hy).1⟩
    by_contra hxd
    have xm : x ∈ M := mem_sdiff.mpr ⟨hx,hxd⟩
    exact (left _ hx).mpr (mem_inter.mpr
      ⟨p.closed K hK y (mem_inter.mp hy).1 x (mem_union_left _ xm) e.symm,xm⟩) xe
  refine ⟨E,?_,small,?_,?_⟩
  · intro i hi j hj he
    by_cases h : i ∈ X
    · exact edge i j h he hj hi
    exact (edge j i ((hs he.symm).mpr h) he.symm hi hj).symm
  · intro x hx hxe
    obtain ⟨xk,xm⟩ := mem_inter.mp ((left x hx).mp hxe)
    refine le_trans (card_le_card ?_) (hb x (mem_sdiff.mp xm).2)
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_nb.mp hy
    have yx := (hs hxy).mp hx
    apply mem_nb.mpr
    refine ⟨mem_compl.mpr (fun yd => ?_),hxy⟩
    have yq : y ∈ Q := mem_sdiff.mpr ⟨yd,yx⟩
    have yk := p.closed K hK x xk y (mem_union_right _ yq) hxy
    exact mem_compl.mp hy ((right y yx).mpr (mem_inter.mpr ⟨yk,yq⟩))
  intro y hy hye
  have yk : y ∉ K := by
    intro yk
    rcases mem_union.mp (p.sub hK yk) with ym|yq
    · exact hy (mem_sdiff.mp ym).1
    exact hye ((right y hy).mpr (mem_inter.mpr ⟨yk,yq⟩))
  refine le_trans (card_le_card ?_) (piece_outside ht p hK yk)
  intro x hx
  obtain ⟨hxe,hxy⟩ := mem_nb.mp hx
  have hxm := (left x ((hs hxy.symm).mpr hy)).mp (mem_compl.mp hxe)
  exact mem_nb.mpr ⟨(mem_inter.mp hxm).1,hxy⟩

theorem star_reduction (ht : T.IsTree) (hs : Side T X)
    (hi : T.IsIndepSet (D : Set U)) (hd : D.card < X.card)
    (hb : ∀ x ∉ D, deg T Dᶜ x ≤ k) :
    ∃ E : Finset U, T.IsIndepSet (E : Set U) ∧ E.card < X.card ∧
      (∀ x ∈ X, x ∉ E → deg T Eᶜ x ≤ k) ∧
      (∀ y ∉ X, y ∉ E → deg T Eᶜ y ≤ 1) := by
  obtain ⟨E,p,s,b,y⟩ := prune ht hs hd hb
  refine ⟨E,?_,s,b,y⟩
  intro i hi' j hj hne he
  exact hi (p i hi' j hj he).1 (p i hi' j hj he).2 hne he

/-- A possible choice of the vertices sent to the exterior.
There is no condition on the large side or on cross edges. -/
def Fits (T : SimpleGraph U) (G : SimpleGraph V) (D : Finset U) (Z : Finset V) : Prop :=
  ∃ f : U → V, Set.InjOn f D ∧ (∀ i ∈ D, f i ∈ Z) ∧
    ∀ i ∈ D, ∀ j ∈ D, T.Adj i j → Gᶜ.Adj (f i) (f j)

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
lemma Fits.card (hf : Fits T G D Z) : D.card ≤ Z.card := by
  obtain ⟨f,fi,fo,_⟩ := hf
  exact card_le_card_of_injOn f (fun _ => fo _) fi

omit [Fintype U] [Fintype V] [DecidableEq V] in
lemma Fits.relocate {E : Finset U} (hf : Fits T G D Z)
    (hd : E.card ≤ Z.card)
    (hp : ∀ x ∈ E, ∀ y ∈ E, T.Adj x y → x ∈ D ∧ y ∈ D) : Fits T G E Z := by
  obtain ⟨f,fi,fo,fe⟩ := hf
  let A := E ∩ D
  have s : A ⊆ E := inter_subset_left
  have t : A ⊆ D := inter_subset_right
  have sub : A.image f ⊆ Z := image_subset_iff.mpr (fun i h => fo i (t h))
  have le : (E \ A).card ≤ (Z \ A.image f).card := by
    have n := card_sdiff_add_card_eq_card sub
    rw [card_image_of_injOn (fi.mono (show (↑A : Set U) ⊆ D from t))] at n
    have := card_sdiff_add_card_eq_card s
    omega
  obtain ⟨R,hr,eq⟩ := exists_subset_card_eq le
  by_cases h : Nonempty U
  · obtain ⟨i⟩ := h
    obtain ⟨g,go,gi,_⟩ := place_with (L := E \ A) (X := E \ A) (W := R) (A := R)
      Subset.rfl Subset.rfl eq.symm eq.ge (f i)
    have new (x) (hx : x ∈ E) (ha : x ∉ A) := mem_sdiff.mp (hr (go x (mem_sdiff.mpr ⟨hx,ha⟩)))
    refine ⟨fun x => if x ∈ A then f x else g x,?_,?_,?_⟩
    · intro x hx y hy e
      dsimp at e
      split at e <;> rename_i a <;> split at e <;> rename_i b
      · exact fi (t a) (t b) e
      · exact ((new y hy b).2 (mem_image.mpr ⟨_,a,e⟩)).elim
      · exact ((new x hx a).2 (mem_image.mpr ⟨_,b,e.symm⟩)).elim
      · exact gi (mem_sdiff.mpr ⟨hx,a⟩) (mem_sdiff.mpr ⟨hy,b⟩) e
    · intro x hx
      dsimp
      split
      · exact fo x (t ‹_›)
      · exact (new x hx ‹_›).1
    intro x hx y hy he
    obtain ⟨xd,yd⟩ := hp x hx y hy he
    dsimp
    rw [if_pos (show x ∈ A from mem_inter.mpr ⟨hx,xd⟩),
      if_pos (show y ∈ A from mem_inter.mpr ⟨hy,yd⟩)]
    exact fe x xd y yd he
  exact ⟨f,fun x => (h ⟨x⟩).elim,fun x => (h ⟨x⟩).elim,fun x => (h ⟨x⟩).elim⟩

end Unbalanced
end TreeCycle
