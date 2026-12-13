import Unbalanced.Deficit

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {x y : U} {v w : V}

/-- It suffices to place one member x of X and the neighbors of x
inside S. All other members of X are placed outside. -/
theorem spoke (hs : Side T X) (h : Separated G S)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (hx : x ∈ X) (hv : v ∈ S)
    {f g : U → V} (fi : Set.InjOn f (X.erase x)) (fo : ∀ i ∈ X.erase x, f i ∉ S)
    (gi : Set.InjOn g (nb T Xᶜ x)) (go : ∀ j ∈ nb T Xᶜ x, g j ∈ nb Gᶜ S v)
    (ge : ∀ j ∈ nb T Xᶜ x, ∀ i ∈ X.erase x, T.Adj j i → ¬ G.Adj (g j) (f i)) :
    T.IsContained Gᶜ := by
  let D := X.erase x
  let p (i) := if i = x then v else g i
  have sub : support T D ⊆ insert x (nb T Xᶜ x) := by
    intro i hi
    obtain ⟨id,j,jd,e⟩ := mem_support.mp hi
    apply mem_insert.mpr
    by_cases ix : i ∈ X
    · exact Or.inl (by_contra fun ne => id (mem_erase.mpr ⟨ne,ix⟩))
    have eq : j = x := by_contra fun ne => jd (mem_erase.mpr ⟨ne,(hs e.symm).mpr ix⟩)
    exact Or.inr (mem_nb.mpr ⟨mem_compl.mpr ix,eq ▸ e.symm⟩)
  have nb' (j) (hj : j ∈ support T D) (n : j ≠ x) :=
    (mem_insert.mp (sub hj)).resolve_left n
  have px : p x = v := if_pos rfl
  have side (i) (hi : i ∈ D) := (mem_erase.mp hi).2
  refine extend_pattern h hn x fi fo (fun i hi j hj e =>
    ((hs e).mp (side i hi) (side j hj)).elim) (g := p) ?_ ?_ ?_ ?_
  · intro i hi j hj e
    unfold p at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact a.trans b.symm
    · exact ((mem_nb.mp (go _ (nb' j hj b))).2.ne e).elim
    · exact ((mem_nb.mp (go _ (nb' i hi a))).2.ne e.symm).elim
    exact gi (nb' i hi a) (nb' j hj b) e
  · intro i hi
    unfold p
    split
    · exact hv
    · exact (mem_nb.mp (go _ (nb' i hi ‹_›))).1
  · intro j hj i hi e
    have n : j ≠ x := fun eq => (hs e).mp (eq.symm ▸ hx) (side i hi)
    rw [show p j = g j from if_neg n]
    exact ge j (nb' _ hj n) i hi e
  intro i hi j hj e
  by_cases ix : i ∈ X
  · have eq : i = x := by_contra fun ne => (mem_support.mp hi).1 (mem_erase.mpr ⟨ne,ix⟩)
    subst i
    have n := e.ne.symm
    rw [px,show p j = g j from if_neg n]
    exact (mem_nb.mp (go _ (nb' _ hj n))).2
  have eq : j = x := by_contra fun ne =>
    (mem_support.mp hj).1 (mem_erase.mpr ⟨ne,(hs e.symm).mpr ix⟩)
  subst j
  rw [px,show p i = g i from if_neg e.ne]
  exact (mem_nb.mp (go _ (nb' _ hi e.ne))).2.symm

theorem clear_bound (hs : Side T X) (h : Separated G S) (ha : X.card = Sᶜ.card+1)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (hf : ¬ T.IsContained Gᶜ)
    (hx : x ∈ X) (hv : v ∈ S) :
    deg Gᶜ (clearSet G S Sᶜ) v < deg T Xᶜ x := by
  by_contra! he
  obtain ⟨B,s,eq⟩ := exists_subset_card_eq he
  obtain ⟨g,go,gi,_⟩ := place_with (X := nb T Xᶜ x) (L := nb T Xᶜ x) (W := B) (A := B)
    Subset.rfl Subset.rfl eq.symm eq.ge v
  have n : (X.erase x).card = Sᶜ.card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨f,fo,fi,_⟩ := place_with (X := X.erase x) (L := X.erase x) (W := Sᶜ) (A := Sᶜ)
    Subset.rfl Subset.rfl n n.le v
  have good (j) (hj : j ∈ nb T Xᶜ x) := mem_nb.mp (s (go _ hj))
  exact hf (spoke hs h hn hx hv fi (fun i hi => mem_compl.mp (fo i hi)) gi
    (fun j hj => mem_nb.mpr ⟨(mem_clear.mp (good j hj).1).1,(good j hj).2⟩)
    (fun j hj i hi _ => (mem_clear.mp (good j hj).1).2 _ (fo i hi)))

/-- A leaf of the smaller part forces every red edge of S
to have both endpoints marked. -/
theorem marked_endpoints (hs : Side T X) (h : Separated G S) (ha : X.card = Sᶜ.card+1)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (hf : ¬ T.IsContained Gᶜ)
    (hx : x ∈ X) (hl : deg T Xᶜ x = 1) (hv : v ∈ S) (hw : w ∈ S) (e : Gᶜ.Adj v w) :
    w ∈ contacts G S Sᶜ := by
  have hd := clear_bound hs h ha hn hf hx hv
  rw [hl] at hd
  by_contra bad
  have cl : w ∈ clearSet G S Sᶜ := mem_clear.mpr ⟨hw,fun z hz he =>
    bad (mem_contacts.mpr ⟨hw,z,hz,he.symm⟩)⟩
  exact (deg_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd)) w cl e)

end Unbalanced
end TreeCycle
