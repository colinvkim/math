import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

/-!
Finite undirected graphs carried on a vertex set V.
An ordered pair in E supplies the edge in both directions.
A route within W is initially specified by its cut condition.
Below we produce ordinary simple paths with disjoint vertex lists.
-/

open Finset
namespace BondyLocke.Link

variable {α : Type*} [DecidableEq α]

def Adj (E : Finset (α × α)) (x y : α) : Prop :=
  (x, y) ∈ E ∨ (y, x) ∈ E

omit [DecidableEq α] in
theorem Adj.symm {E : Finset (α × α)} {x y : α} (h : Adj E x y) : Adj E y x :=
  Or.symm h

structure Wall (E : Finset (α × α)) (A B L R : Finset α) : Prop where
  separate : ∀ x ∈ L, x ∉ R
  left : ∀ x ∈ A, x ∉ R
  right : ∀ x ∈ B, x ∉ L
  stop : ∀ x ∈ L, ∀ y ∈ R, ¬ Adj E x y

def Required (V : Finset α) (E : Finset (α × α)) (A B : Finset α) (k : ℕ) : Prop :=
  ∀ L R, L ⊆ V → R ⊆ V → Wall E A B L R → k ≤ (V \ (L ∪ R)).card

def Route (E : Finset (α × α)) (A B W : Finset α) : Prop :=
  ∀ L R, W ⊆ L ∪ R → Wall E A B L R → False

def Separated (I : Finset α) (P : α → Finset α) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ P i, x ∈ P j → i = j

def Packing (V : Finset α) (E : Finset (α × α)) (A B : Finset α) (k : ℕ) : Prop :=
  ∃ (I : Finset α) (P : α → Finset α), I.card = k ∧ Separated I P ∧
    ∀ i ∈ I, P i ⊆ V ∧ Route E A B (P i)

variable {V A B W L R : Finset α} {E : Finset (α × α)} {k : ℕ}

omit [DecidableEq α] in
theorem Wall.symm (h : Wall E A B L R) : Wall E B A R L :=
  ⟨fun x hx hx' => h.separate x hx' hx, h.right, h.left,
    fun x hx y hy hxy => h.stop y hy x hx hxy.symm⟩

theorem Required.symm (h : Required V E A B k) : Required V E B A k := by
  intro L R hL hR hw
  rw [union_comm]
  exact h R L hR hL hw.symm

theorem Route.symm (h : Route E A B W) : Route E B A W := by
  intro L R hcover hw
  rw [union_comm] at hcover
  exact h R L hcover hw.symm

theorem Route.finish (h : Route E A B W) : ∃ x ∈ W, x ∈ B := by
  by_contra! hf
  apply h W ∅ (by simp)
  exact ⟨by simp, by simp, fun x hx hx' => hf x hx' hx, by simp⟩

theorem Route.at_end {x : α} (h : Route E A B W)
    (one : ∀ y ∈ B, y ∈ W → y = x) : Route E A {x} W := by
  intro L R hcov hw
  apply h (L ∩ W) R
  · intro z hz
    exact mem_union.mpr ((mem_union.mp (hcov hz)).imp
      (fun hl => mem_inter.mpr ⟨hl, hz⟩) id)
  exact ⟨fun z hz => hw.separate z (mem_inter.mp hz).1, hw.left,
    fun y hy hz => hw.right y (mem_singleton.mpr (one y hy (mem_inter.mp hz).2))
      (mem_inter.mp hz).1,
    fun y hy => hw.stop y (mem_inter.mp hy).1⟩

theorem Packing.mono {F : Finset (α × α)} (h : Packing V E A B k)
    (he : E ⊆ F) : Packing V F A B k := by
  obtain ⟨I, P, hi, hp, hm⟩ := h
  refine ⟨I, P, hi, hp, fun i h' => ⟨(hm i h').1, ?_⟩⟩
  intro L R hcov hw
  exact (hm i h').2 L R hcov
    ⟨hw.separate, hw.left, hw.right,
      fun x hx y hy hxy => hw.stop x hx y hy (Or.imp (fun h => he h) (fun h => he h) hxy)⟩

/-- If all possible ends are needed, each is used by exactly one route. -/
theorem Packing.indexed [Nonempty α] (h : Packing V E A B k) (hb : B.card ≤ k) :
    B.card = k ∧ ∃ P, Separated B P ∧
      ∀ y ∈ B, P y ⊆ V ∧ Route E A {y} (P y) ∧
        ∀ z ∈ P y, z ∈ B → z = y := by
  obtain ⟨I, F, hI, hF, hroute⟩ := h
  have has : ∀ i ∈ I, ∃ x ∈ F i, x ∈ B := fun i hi => (hroute i hi).2.finish
  choose! g hg hgB using has
  have hinj : Set.InjOn g ↑I := by
    intro i hi j hj he
    exact hF i hi j hj (g i) (hg i hi) (he.symm ▸ hg j hj)
  have hc : (I.image g).card = k := (card_image_of_injOn hinj).trans hI
  have him : I.image g = B := by
    apply eq_of_subset_of_card_le _ (hb.trans hc.ge)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hgB i hi
  have hex : ∀ y ∈ B, ∃ i ∈ I, g i = y := by
    intro y hy
    exact mem_image.mp (him.symm ▸ hy)
  choose! j hj he using hex
  have hmem : ∀ y ∈ B, y ∈ F (j y) := by
    intro y hy
    have hgy := hg _ (hj y hy)
    rwa [he y hy] at hgy
  have hsep : Separated B (fun y => F (j y)) := by
    intro x hx y hy z hz hz'
    have hxy := hF _ (hj x hx) _ (hj y hy) z hz hz'
    exact (he x hx).symm.trans ((congrArg g hxy).trans (he y hy))
  refine ⟨him ▸ hc, fun y => F (j y), hsep, ?_⟩
  intro y hy
  have one : ∀ z ∈ F (j y), z ∈ B → z = y :=
    fun z hz hz' => hsep z hz' y hy z (hmem z hz') hz
  exact ⟨(hroute _ (hj y hy)).1,
    (hroute _ (hj y hy)).2.at_end (fun z hz h' => one z h' hz), one⟩

end BondyLocke.Link
