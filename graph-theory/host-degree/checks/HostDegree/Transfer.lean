import HostDegree.Product

/-! Transfer an ordinary minimum-degree embedding threshold to Ramsey hosts. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {W : Type} {H R B : SimpleGraph V} {P : SimpleGraph W}
variable {n m N q h k L w : ℕ}

/-- Minimum degree w forces P on q vertices, and some graph at degree
at least w−1 avoids P. Use closed neighborhoods for the latter bound. -/
structure OneBlock (P : SimpleGraph W) (q w : ℕ) : Prop where
  forces : ∀ {U : Type} [Fintype U], Fintype.card U = q → ∀ J : SimpleGraph U,
    (∀ x, w ≤ deg J univ x) → P ⊑ J
  witness : ∃ J : SimpleGraph (Fin q), ¬P ⊑ J ∧ ∀ x, w ≤ (ball J univ x).card

/-- One extra high degree, with no order restriction. -/
def Hub (P : SimpleGraph W) (h w : ℕ) : Prop :=
  ∀ {U : Type} [Fintype U] (J : SimpleGraph U),
    (∀ x, w ≤ deg J univ x) → (∃ x, h ≤ deg J univ x) → P ⊑ J

lemma lift_degrees (G : SimpleGraph V) (S : Finset V) (x : S) :
    deg G S x.val ≤ deg (G.induce (S : Set V)) univ x := by
  let f (y : V) : S := if hy : y ∈ S then ⟨y,hy⟩ else x
  have eq (y) (hy : y ∈ S) : (f y).val = y := by simp [f,hy]
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨hys,e⟩ := mem_nb.mp hy
    exact mem_nb.mpr ⟨mem_univ _,show G.Adj x.val (f y).val by rw [eq y hys]; exact e⟩
  · intro u hu v hv he
    exact (eq u (mem_nb.mp hu).1).symm.trans
      ((congrArg Subtype.val he).trans (eq v (mem_nb.mp hv).1))

lemma lift_copy (G : SimpleGraph V) (S : Finset V) :
    G.induce (S : Set V) ⊑ G := ⟨⟨⟨Subtype.val,fun e => e⟩,Subtype.val_injective⟩⟩

lemma OneBlock.cap (p : OneBlock P (M+1) w) (hw : w ≤ M)
    (eq : R ⊔ B = H) (hn : ¬P ⊑ R) (hd : ∀ x ∈ S, deg Hᶜ S x ≤ M-w) :
    CliqueCap Bᶜ S M := by
  intro C hc hf
  by_contra! big
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq (show M+1 ≤ C.card by omega)
  have hs := Subset.trans ha hc
  apply hn
  refine IsContained.trans ?_ (lift_copy R A)
  apply p.forces (by simpa)
  intro x
  refine le_trans ?_ (lift_degrees R A x)
  have all : A ⊆ ball Bᶜ A x.val :=
    fun y hy => mem_ball.mpr ⟨hy,hf _ (ha x.property) _ (ha hy)⟩
  have full := card_le_card all
  rw [card_ball _ x.property] at full
  have := (deg_mono Hᶜ x.val hs).trans (hd x.val (hs x.property))
  have := nonblue_bound eq A x.val
  omega

lemma Hub.bound (p : Hub P h w) (hn : ¬P ⊑ R)
    (hd : ∀ x ∈ S, w ≤ deg R S x) (hx : x ∈ S) : deg R S x < h := by
  by_contra! big
  apply hn
  refine IsContained.trans ?_ (lift_copy R S)
  apply p
  · exact fun y => (hd y y.property).trans (lift_degrees R S y)
  · exact ⟨⟨x,hx⟩,big.trans (lift_degrees R S ⟨x,hx⟩)⟩

theorem host_of_hub [Fintype V] [DecidableRel H.Adj]
    (p : OneBlock P (M+1) w) (hub : Hub P h w)
    (hw : w ≤ h) (hm : h ≤ M) (hc : 5*(h-w) ≤ M+1)
    (hn : M * (m-1) < Fintype.card V)
    (hh : Fintype.card V - (M+1) + w ≤ H.minDegree) : Arrows H P m := by
  intro R B _ eq
  by_cases hr : P ⊑ R
  · exact Or.inl hr
  right
  apply blue_clique (S := univ) (M := M) _ (by simpa)
  apply quota_of_core
  intro S _ _ he
  have hd (x) (_ : x ∈ S) := missing_bound hh S x
  have hred := red_core eq he hd (hw.trans hm)
  apply independence hc (p.cap (hw.trans hm) eq hr hd)
  intro x hx
  rw [card_ball _ hx]
  have := hub.bound hr hred hx
  have := nonblue_bound eq S x
  have := hd x hx
  omega

/-- Combining the one-block lower construction, the degree condition,
and the independence estimate. Works for arbitrary connected targets. -/
theorem transfer (V : Type) [Fintype V] (hp : P.Preconnected)
    (r : Range h M k L) (hm : 2 ≤ m)
    (lo : M*(m-1) < Fintype.card V) (up : Fintype.card V ≤ (m-1)*(M+1))
    (p : OneBlock P (M+1) w) (hub : Hub P h w)
    (hw : L ≤ w) (wh : w ≤ h) (ha : k ≥ 2 ∨ 5*(h-w) ≤ M+1) :
    IsLeast (sufficient V P m) (Fintype.card V - (M+1) + w) := by
  have hc : 5*(h-w) ≤ M+1 := by
    rcases ha with k2|hs
    · have := r.later k2
      omega
    exact hs
  refine ⟨fun _ _ h => host_of_hub p hub wh r.hM hc lo h,?_⟩
  intro d hd
  haveI := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨J,hn,hdeg⟩ := p.witness
  have hq : M+1 ≤ Fintype.card V := by nlinarith
  have le : w ≤ M+1 := by have := r.hM; omega
  have b := block_lower hm (by rw [Fintype.card_fin]; exact up :
      Fintype.card V ≤ (m-1) * Fintype.card (Fin (M+1)))
    (by rw [Fintype.card_fin]; exact hq) hp hn
    (by rw [Fintype.card_fin]; exact le : w ≤ Fintype.card (Fin (M+1))) hdeg hd
  rw [Fintype.card_fin] at b
  exact b

end HostDegree
