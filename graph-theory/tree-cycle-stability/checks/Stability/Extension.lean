import Unbalanced

/-! Extending the graph that remains after an independent deletion. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle.Stability
open TreeCycle.Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X D : Finset U} {S Z : Finset V} {C : List V}
variable {m k r : ℕ}

/-- A (non-induced) copy of the restriction of T to D in R[S].
The images of isolated vertices must also be reserved. -/
def Places (T : SimpleGraph U) (R : SimpleGraph V) (D : Finset U) (S : Finset V) : Prop :=
  ∃ f : U → V, Set.InjOn f D ∧ (∀ i ∈ D, f i ∈ S) ∧
    ∀ i ∈ D, ∀ j ∈ D, T.Adj i j → R.Adj (f i) (f j)

/-- The forbidden list for a deletion budget k. R is red. -/
def Free (T : SimpleGraph U) (R : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ D : Finset U, T.IsIndepSet (D : Set U) → D.card ≤ k → ¬Places T R Dᶜ S

omit [Fintype V] [DecidableEq V] in
/-- A red cut to at least k vertices forbids every residual forest. -/
theorem free_of_cut (hf : ¬ T.IsContained Gᶜ)
    (cut : ∀ v ∈ S, ∀ w ∈ Z, Gᶜ.Adj v w) (hz : k ≤ Z.card) :
    Free T Gᶜ S k := by
  rintro D hd hn ⟨g,gi,go,ge⟩
  by_cases hu : Nonempty U
  · obtain ⟨i₀⟩ := hu
    obtain ⟨f,fi,fo,_⟩ := fits_of_independent G hd (hn.trans hz) (g i₀)
    let p (i : U) := if i ∈ D then f i else g i
    have cross (i) (hi : i ∉ D) (j) (hj : j ∈ D) : Gᶜ.Adj (g i) (f j) :=
      cut _ (go _ (mem_compl.mpr hi)) _ (fo _ hj)
    have pinj : Function.Injective p := by
      intro i j h
      by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp only [p,hi,hj,if_pos] at h
      · exact fi hi hj h
      · exact ((cross j hj i hi).ne h.symm).elim
      · exact ((cross i hi j hj).ne h).elim
      · exact gi (mem_compl.mpr hi) (mem_compl.mpr hj) h
    apply hf
    refine ⟨⟨⟨p,?_⟩,pinj⟩⟩
    intro i j e
    by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> simp only [p,hi,hj,if_pos]
    · exact (hd hi hj e.ne e).elim
    · exact (cross j hj i hi).symm
    · exact cross i hi j hj
    · exact ge _ (mem_compl.mpr hi) _ (mem_compl.mpr hj) e
  exact hf ⟨⟨⟨g,fun {i} => (hu ⟨i⟩).elim⟩,fun {i} => (hu ⟨i⟩).elim⟩⟩

/-- The blue graph obtained from R[S] by joining in red to a blue clique. -/
def extend (R : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := (u ∈ S ∧ v ∈ S ∧ Rᶜ.Adj u v) ∨ (u ∉ S ∧ v ∉ S ∧ u ≠ v)
  symm := by
    rintro _ _ (⟨a,b,c⟩|⟨a,b,c⟩)
    · exact Or.inl ⟨b,a,c.symm⟩
    exact Or.inr ⟨b,a,Ne.symm c⟩
  loopless := ⟨by rintro x (⟨_,_,h⟩|⟨_,_,h⟩); exact h.ne rfl; exact h rfl⟩

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem inside {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    (extend G S)ᶜ.Adj x y ↔ G.Adj x y := by
  rw [compl_adj]
  change x ≠ y ∧ ¬ ((x ∈ S ∧ y ∈ S ∧ Gᶜ.Adj x y) ∨ _) ↔ _
  simp only [hx,hy,compl_adj,not_true_eq_false,false_and,or_false,true_and]
  exact ⟨fun h => by_contra fun e => h.2 ⟨h.1,e⟩,fun h => ⟨h.ne,fun e => e.2 h⟩⟩

theorem extension_iff :
    (¬ T.IsContained (extend G S)ᶜ) ↔ Free T G S Sᶜ.card := by
  constructor
  · intro ht D hd hk
    rintro ⟨f,fi,fo,fe⟩
    have cut (v) (hv : v ∈ S) (w) (hw : w ∈ Sᶜ) : (extend G S)ᶜ.Adj v w := by
      refine (compl_adj _ _ _).mpr ⟨fun e => mem_compl.mp hw (e ▸ hv),?_⟩
      rintro (⟨_,h,_⟩|⟨h,_,_⟩)
      · exact mem_compl.mp hw h
      exact h hv
    exact free_of_cut ht cut (le_refl _) D hd hk
      ⟨f,fi,fo,fun i hi j hj e => (inside (fo _ hi) (fo _ hj)).mpr (fe i hi j hj e)⟩
  rintro hf ⟨f⟩
  let D := univ.filter fun i => f i ∉ S
  have out (i) : i ∈ D ↔ f i ∉ S := by simp [D]
  have within (i) (hi : i ∈ Dᶜ) : f i ∈ S := not_not.mp (mt (out _).mpr (mem_compl.mp hi))
  have fit : Fits T (extend G S) D Sᶜ := ⟨f,f.injective'.injOn,
    fun i hi => mem_compl.mpr ((out _).mp hi),fun _ _ _ _ e => f.toHom.map_rel e⟩
  have ind := fit.independent (fun _ a _ b c => Or.inr ⟨mem_compl.mp a,mem_compl.mp b,c⟩)
  exact hf D ind fit.card ⟨f,f.injective'.injOn,within,fun i hi j hj e =>
    (inside (within _ hi) (within _ hj)).mp (f.toHom.map_rel e)⟩

/-- Every graph avoiding the list is realized by the split construction. -/
theorem extension_avoids (hs : S.card < m) (hz : Sᶜ.card+1 < m)
    (hf : Free T G S Sᶜ.card) :
    ¬ T.IsContained (extend G S)ᶜ ∧ ¬ HasCycle (extend G S) m := by
  refine ⟨extension_iff.mpr hf,Separated.no_cycle ?_ hs hz⟩
  intro x hx _ _ p hn ho _ hc
  have h := (List.isChain_cons.mp (List.isChain_append.mp hc).1).1 _ (List.head?_eq_some_head hn)
  rcases h with ⟨_,h,_⟩ | ⟨h,_,_⟩
  · exact ho _ (List.head_mem hn) h
  exact h hx

end TreeCycle.Stability
