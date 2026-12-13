import Unbalanced.Prune

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {k : ℕ} {D E : Finset U}

/-- The exterior supports a deletion reducing maximum degree to k. -/
def Reduces (T : SimpleGraph U) (G : SimpleGraph V) (Z : Finset V) (k : ℕ) : Prop :=
  ∃ D : Finset U, Fits T G D Z ∧ ∀ x ∉ D, deg T Dᶜ x ≤ k

/-- Any copy witnesses a feasible deletion at the internal degree bound. -/
theorem reduces_of_copy (hd : ∀ v ∈ S, deg Gᶜ S v ≤ k)
    (copy : T.IsContained Gᶜ) : Reduces T G Sᶜ k := by
  obtain ⟨f⟩ := copy
  let D := univ.filter fun i => f i ∉ S
  have out (i) : i ∈ D ↔ f i ∉ S := by simp [D]
  have inside (i) (hi : i ∉ D) : f i ∈ S := not_not.mp (mt (out _).mpr hi)
  refine ⟨D,⟨f,f.injective'.injOn,fun i hi => mem_compl.mpr ((out _).mp hi),
    fun _ _ _ _ e => f.toHom.map_rel e⟩,?_⟩
  intro i hi
  refine le_trans ?_ (hd _ (inside _ hi))
  apply card_le_card_of_injOn f _ f.injective'.injOn
  intro j hj
  obtain ⟨hd,e⟩ := mem_nb.mp hj
  exact mem_nb.mpr ⟨inside _ (mem_compl.mp hd),f.toHom.map_rel e⟩

theorem Reduces.stars (r : Reduces T G Sᶜ k) (ht : T.IsTree) (hs : Side T X)
    (ha : X.card = Sᶜ.card + 1) :
    ∃ E, Fits T G E Sᶜ ∧ (∀ x ∈ X, x ∉ E → deg T Eᶜ x ≤ k) ∧
      (∀ y ∉ X, y ∉ E → deg T Eᶜ y ≤ 1) := by
  obtain ⟨D,hf,hb⟩ := r
  have := hf.card
  obtain ⟨E,p,n,a,b⟩ := prune ht hs (by omega : D.card < X.card) hb
  exact ⟨E,hf.relocate (by omega) p,a,b⟩

/-- An exterior supporting a vertex cover admits no completion. -/
theorem Reduces.zero (r : Reduces T G Sᶜ 0) (ht : T.IsTree)
    (h : Separated G S) (hn : Fintype.card U + Sᶜ.card ≤ S.card) :
    T.IsContained Gᶜ := by
  obtain ⟨D,⟨f,fi,fo,fe⟩,hb⟩ := r
  have no (i) (hi : i ∈ support T D) : False := by
    obtain ⟨id,j,jd,e⟩ := mem_support.mp hi
    exact deg_zero.mp (Nat.eq_zero_of_le_zero (hb i id)) _ (mem_compl.mpr jd) e
  obtain ⟨i⟩ := ht.isConnected.nonempty
  exact extend_pattern h hn i fi (fun j hj => mem_compl.mp (fo j hj)) fe
    (g := f) (fun i hi => (no i hi).elim) (fun i hi => (no i hi).elim)
    (fun i hi => (no i hi).elim) (fun i hi => (no i hi).elim)

/-- Every internal degree bound strictly below the threshold works. -/
theorem below_threshold {m : ℕ} (r : ¬ Reduces T G Sᶜ k) (h : Separated G S)
    (hd : ∀ v ∈ S, deg Gᶜ S v ≤ k) (hc : S.card < m) (hz : Sᶜ.card + 1 < m) :
    ¬ T.IsContained Gᶜ ∧ ¬ HasCycle G m :=
  ⟨fun e => r (reduces_of_copy hd e),h.no_cycle hc hz⟩

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
lemma Fits.independent (hf : Fits T G D Z) (blue : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → G.Adj i j) :
    T.IsIndepSet (D : Set U) := by
  obtain ⟨f,fi,fo,fe⟩ := hf
  intro x hx y hy ne e
  exact (compl_adj _ _ _ |>.mp (fe x hx y hy e)).2
    (blue _ (fo x hx) _ (fo y hy) (fun h => ne (fi hx hy h)))

omit [Fintype U] [Fintype V] [DecidableEq V] in
lemma fits_of_independent (G : SimpleGraph V) (hi : T.IsIndepSet (D : Set U))
    (hd : D.card ≤ Z.card) (v : V) : Fits T G D Z := by
  obtain ⟨A,s,e⟩ := exists_subset_card_eq hd
  obtain ⟨f,fo,fi,_⟩ := place_with (L := D) (X := D) (W := A) (A := A)
    Subset.rfl Subset.rfl e.symm e.ge v
  exact ⟨f,fi,fun i h => s (fo i h),fun _ hx _ hy e => (hi hx hy e.ne e).elim⟩

end Unbalanced
end TreeCycle
