import HostDegree.Host

/-! A general lower bound from a single graph on q vertices. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {W : Type} {H R B : SimpleGraph V} {P : SimpleGraph W}
variable {n m N q h k L w : ℕ}

variable {U ι : Type} {J : SimpleGraph U}

/-- A vertex labeling constant on edges is constant on a connected graph. -/
lemma same_label (h : P.Preconnected) {f : W → ι}
    (he : ∀ x y, P.Adj x y → f x = f y) (x y : W) : f x = f y := by
  have hs := (reachable_iff_reflTransGen x y).mp (h x y)
  induction hs with
  | refl => rfl
  | tail _ e ih => exact ih.trans (he _ _ e)

/-- Embed the host into a union of blocks, with a copy of J inside each. -/
def repeatRed (a : V ↪ ι × U) (J : SimpleGraph U) : SimpleGraph V where
  Adj x y := (a x).1 = (a y).1 ∧ J.Adj (a x).2 (a y).2
  symm := fun _ _ e => ⟨e.1.symm,e.2.symm⟩
  loopless := ⟨fun _ e => e.2.ne rfl⟩

def repeatBlue (a : V ↪ ι × U) : SimpleGraph V where
  Adj x y := (a x).1 ≠ (a y).1
  symm := fun _ _ e => Ne.symm e
  loopless := ⟨fun _ e => e rfl⟩

lemma repeat_disjoint (a : V ↪ ι × U) (J : SimpleGraph U) :
    Disjoint (repeatRed a J) (repeatBlue a) :=
  SimpleGraph.disjoint_left.mpr (fun _ _ e h => h e.1)

lemma repeat_no_red (a : V ↪ ι × U) (hp : P.Preconnected) (hj : ¬P ⊑ J) :
    ¬P ⊑ repeatRed a J := by
  rintro ⟨f⟩
  have lab : ∀ x y, (a (f x)).1 = (a (f y)).1 :=
    same_label hp (f := fun x => (a (f x)).1) (fun _ _ e => (f.toHom.map_adj e).1)
  apply hj
  refine ⟨⟨⟨fun x => (a (f x)).2,?_⟩,?_⟩⟩
  · intro i j h
    exact (f.toHom.map_adj h).2
  · intro i j e
    exact f.injective (a.injective (Prod.ext (lab i j) e))

lemma repeat_no_blue [Fintype ι] (a : V ↪ ι × U) (hm : Fintype.card ι < m) :
    ¬completeGraph (Fin m) ⊑ repeatBlue a := by
  rintro ⟨f⟩
  have inj : Function.Injective (fun x => (a (f x)).1) := by
    intro i j e
    by_contra no
    have ed : (completeGraph (Fin m)).Adj i j := (top_adj _ _).mpr no
    exact f.toHom.map_adj ed e
  have := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at this
  omega

lemma repeat_missing [Fintype V] [Fintype U] (a : V ↪ ι × U) (J : SimpleGraph U) (x : V) :
    deg (repeatRed a J ⊔ repeatBlue a)ᶜ univ x ≤ deg Jᶜ univ (a x).2 := by
  let H := repeatRed a J ⊔ repeatBlue a
  have miss (y) (hy : y ∈ nb Hᶜ univ x) :
      (a x).1 = (a y).1 ∧ (a y).2 ∈ nb Jᶜ univ (a x).2 := by
    obtain ⟨ne,no⟩ := (H.compl_adj _ _).mp (mem_nb.mp hy).2
    have fst : (a x).1 = (a y).1 := by
      by_contra bad
      exact no (Or.inr bad)
    have snd : (a x).2 ≠ (a y).2 := fun e => ne (a.injective (Prod.ext fst e))
    exact ⟨fst,mem_nb.mpr ⟨mem_univ _,(J.compl_adj _ _).mpr
      ⟨snd,fun e => no (Or.inl ⟨fst,e⟩)⟩⟩⟩
  apply card_le_card_of_injOn (fun y => (a y).2) (fun y hy => (miss y hy).2)
  intro u hu v hv e
  exact a.injective (Prod.ext ((miss u hu).1.symm.trans (miss v hv).1) e)

theorem product_obstruction (V : Type) [Fintype V]
    [Fintype U] (hm : 2 ≤ m) (size : Fintype.card V ≤ (m-1) * Fintype.card U)
    (hp : P.Preconnected) (hj : ¬P ⊑ J) (hd : ∀ x, deg Jᶜ univ x ≤ M) :
    ∃ H : SimpleGraph V, (∀ x, deg Hᶜ univ x ≤ M) ∧ ¬Arrows H P m := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin (m-1) × U) by simpa)
  refine ⟨repeatRed a J ⊔ repeatBlue a,fun x => (repeat_missing a J x).trans (hd _),?_⟩
  intro arr
  rcases arr _ _ (repeat_disjoint a J) rfl with hr|hb
  · exact repeat_no_red a hp hj hr
  exact repeat_no_blue a (by rw [Fintype.card_fin]; omega) hb

lemma degree_lower [Fintype V] [Nonempty V] {d : ℕ} (hd : d ∈ sufficient V P m)
    (hh : ∀ x, deg Hᶜ univ x ≤ M) (hno : ¬Arrows H P m) :
    Fintype.card V ≤ M + d := by
  by_contra! gt
  apply hno
  apply hd H
  apply H.le_minDegree_of_forall_le_degree
  intro x
  have := hh x
  have := missing_eq (H := H) x
  omega

/-- Any single-block obstruction lifts to all clique orders and all
host sizes in the corresponding interval. -/
theorem block_lower [Fintype V] [Nonempty V] [Fintype U] {d : ℕ}
    (hm : 2 ≤ m) (size : Fintype.card V ≤ (m-1) * Fintype.card U)
    (hsize : Fintype.card U ≤ Fintype.card V) (hp : P.Preconnected) (hj : ¬P ⊑ J)
    (hw : w ≤ Fintype.card U) (hdeg : ∀ x, w ≤ (ball J univ x).card)
    (hd : d ∈ sufficient V P m) : Fintype.card V - Fintype.card U + w ≤ d := by
  have miss : ∀ x, deg Jᶜ univ x ≤ Fintype.card U - w := by
    intro x
    have hh := hdeg x
    rw [card_ball J (mem_univ _),deg_univ] at hh
    have := missing_eq (H := J) x
    omega
  obtain ⟨H,hh,hno⟩ := product_obstruction V hm size hp hj miss
  have := degree_lower hd hh hno
  omega

end HostDegree
