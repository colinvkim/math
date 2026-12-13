import Mathlib.Algebra.Order.Floor.Div
import HostDegree.Paths

/-! A graph of the prescribed minimum degree, with its edges partitioned into two colors. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {W : Type} {H R B : SimpleGraph V} {P : SimpleGraph W}
variable {n m N q h k L w : ℕ}

/-- Ordinary subgraph Ramsey property for this host. -/
def Arrows (H : SimpleGraph V) (P : SimpleGraph W) (m : ℕ) : Prop :=
  ∀ R B : SimpleGraph V, Disjoint R B → R ⊔ B = H →
    P ⊑ R ∨ completeGraph (Fin m) ⊑ B

/-- The set of sufficient degree thresholds on a fixed vertex set. -/
def sufficient (V : Type) [Fintype V] (P : SimpleGraph W) (m : ℕ) : Set ℕ :=
  {d | ∀ (H : SimpleGraph V) [DecidableRel H.Adj], d ≤ H.minDegree → Arrows H P m}

lemma clique_of_free (hf : Free Bᶜ I) (hi : m ≤ I.card) :
    completeGraph (Fin m) ⊑ B := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card I by simpa)
  refine ⟨⟨⟨fun i => (f i).val,?_⟩,?_⟩⟩
  · intro i j e
    have ne : i ≠ j := (top_adj _ _).mp e
    by_contra no
    exact hf _ (f i).property _ (f j).property ((B.compl_adj _ _).mpr
      ⟨fun he => ne (f.injective (Subtype.ext he)),no⟩)
  · intro i j e
    exact f.injective (Subtype.ext e)

lemma blue_clique (hq : Quota Bᶜ S M) (hs : M * (m-1) < S.card) :
    completeGraph (Fin m) ⊑ B := by
  obtain ⟨I,_,hf,hc⟩ := hq
  apply clique_of_free hf
  by_contra! no
  have := Nat.mul_le_mul_left M (show I.card ≤ m-1 by omega)
  omega

lemma nonblue_bound (eq : R ⊔ B = H) (S : Finset V) (x : V) :
    deg Bᶜ S x ≤ deg R S x + deg Hᶜ S x := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨hys,he⟩ := mem_nb.mp hy
  obtain ⟨ne,no⟩ := (B.compl_adj _ _).mp he
  by_cases ed : R.Adj x y
  · exact mem_union_left _ (mem_nb.mpr ⟨hys,ed⟩)
  refine mem_union_right _ (mem_nb.mpr ⟨hys,(H.compl_adj _ _).mpr ⟨ne,?_⟩⟩)
  rw [← eq]
  exact fun e => no (e.resolve_left ed)

lemma across_bound (eq : R ⊔ B = H) {b : V → V}
    (hr : Pieces R S h b) (hx : x ∈ S) :
    deg (across Bᶜ b) S x ≤ deg Hᶜ S x := by
  apply card_le_card
  intro y hy
  obtain ⟨hys,e⟩ := mem_nb.mp hy
  obtain ⟨hne,hnb⟩ := (B.compl_adj x y).mp e.1
  refine mem_nb.mpr ⟨hys,(H.compl_adj x y).mpr ⟨hne,?_⟩⟩
  rw [← eq]
  intro he
  exact e.2 (hr.internal x hx y hys (he.resolve_right hnb))

lemma red_core (eq : R ⊔ B = H) (he : Expands Bᶜ S M)
    (hd : ∀ x ∈ S, deg Hᶜ S x ≤ M-w) (hw : w ≤ M) :
    ∀ x ∈ S, w ≤ deg R S x := by
  intro x hx
  have h1 := he.single hx
  rw [card_ball _ hx] at h1
  have := hd x hx
  have := nonblue_bound eq S x
  omega

section Finite
variable [Fintype V] [DecidableRel H.Adj]

lemma missing_eq (x : V) : H.degree x + deg Hᶜ univ x + 1 = Fintype.card V := by
  rw [← deg_univ,deg_compl,card_erase_add_one (mem_univ _),card_univ]

lemma missing_bound (hh : Fintype.card V - (M+1) + w ≤ H.minDegree)
    (S : Finset V) (x : V) : deg Hᶜ S x ≤ M-w := by
  refine le_trans (deg_mono Hᶜ x (subset_univ S)) ?_
  have := hh.trans (H.minDegree_le_degree x)
  have := missing_eq (H := H) x
  omega

/-- Sufficient red-component criterion, for any target graph P. -/
theorem host_of_pieces (r : Range h M k L) (hn : M * (m-1) < Fintype.card V)
    (hw : L ≤ w) (hm : w ≤ M)
    (hp : ∀ R : SimpleGraph V, ¬P ⊑ R → ∀ S : Finset V, S.Nonempty →
      (∀ x ∈ S, w ≤ deg R S x) → ∃ b, Pieces R S h b)
    (hh : Fintype.card V - (M+1) + w ≤ H.minDegree) : Arrows H P m := by
  intro R B _ eq
  by_cases hr : P ⊑ R
  · exact Or.inl hr
  right
  apply blue_clique (S := univ) (M := M) _ (by simpa)
  apply quota_of_core
  intro S _ hne he
  have hd (x) (_ : x ∈ S) := missing_bound hh S x
  obtain ⟨b,hb⟩ := hp R hr S hne (red_core eq he hd hm)
  have hc : ∀ x ∈ S, deg (across Bᶜ b) S x ≤ M-L := by
    intro x hx
    exact (across_bound eq hb hx).trans ((hd x hx).trans (Nat.sub_le_sub_left hw _))
  obtain ⟨I,hi,hf,hm⟩ := block_bound r hb.small hc
  exact ⟨I,hi,hf.free,hm⟩

theorem path_upper (r : Range h M k L) (hn : M * (m-1) < Fintype.card V)
    (hh : Fintype.card V - (M+1) + L ≤ H.minDegree) :
    Arrows H (pathGraph (h+1)) m :=
  host_of_pieces r hn le_rfl (r.Lh.trans r.hM)
    (fun _ hr _ _ => path_partition hr r.half) hh

end Finite

lemma ceil_scale (k q : ℕ) : (k*q) ⌈/⌉ (k+1) = q - q/(k+1) := by
  have hl := Nat.mul_div_le q (k+1)
  have hu := Nat.lt_mul_div_succ q (show 0 < k+1 by omega)
  have hq : q/(k+1) ≤ q := Nat.div_le_self _ _
  have eq := Nat.sub_add_cancel hq
  apply eq_of_forall_ge_iff
  intro c
  rw [ceilDiv_le_iff_le_mul (by omega)]
  constructor
  · intro h
    by_contra! he
    have := Nat.mul_le_mul_left (k+1) (show c+1+q/(k+1) ≤ q by omega)
    nlinarith
  · intro h
    have := Nat.mul_le_mul_left (k+1) (show q ≤ c+q/(k+1) by omega)
    nlinarith

lemma quota_range (hm : 2 ≤ m) (hn : 2 ≤ n)
    (lo : (m-1)*(n-1)*k < N) (up : N ≤ (m-1)*(n-1)*(k+1)) (hk : 1 ≤ k)
    (eq : q = N ⌈/⌉ (m-1)) :
    Range (n-1) (q-1) k (q/(k+1)) ∧ (q-1)*(m-1) < N ∧ N ≤ (m-1)*q ∧ q ≤ N := by
  have hp : 0 < m-1 := by omega
  have qlo : k*(n-1) < q := by
    by_contra! low
    rw [eq,ceilDiv_le_iff_le_mul hp] at low
    exact lo.not_ge (by nlinarith)
  have qhi : q ≤ (k+1)*(n-1) := by
    rw [eq,ceilDiv_le_iff_le_mul hp]
    nlinarith
  have l : (q-1)*(m-1) < N := by
    by_contra! e
    rw [mul_comm,← ceilDiv_le_iff_le_mul hp,← eq] at e
    omega
  have u : N ≤ (m-1)*q := by
    rw [← ceilDiv_le_iff_le_mul hp,← eq]
  have b : q ≤ N := by
    rw [eq,ceilDiv_le_iff_le_mul hp]
    nlinarith
  have e : q-1+1 = q := by omega
  exact ⟨⟨by omega,hk,by omega,by omega,by rw [e]; exact Nat.mul_div_le _ _,
    by rw [e]; exact Nat.lt_mul_div_succ _ (by omega)⟩,l,u,b⟩

/-- Aragão, Marciano and Mendonça, Conjecture 1.3. The tree is red
and the clique blue. Both ceilings are natural number ceiling divisions. -/
theorem path_conjecture [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 2 ≤ m) (lo : (m-1)*(n-1)*k < Fintype.card V)
    (up : Fintype.card V ≤ (m-1)*(n-1)*(k+1))
    (hd : Fintype.card V - ((k * (Fintype.card V ⌈/⌉ (m-1))) ⌈/⌉ (k+1)) ≤ H.minDegree) :
    Arrows H (pathGraph n) m := by
  have hv : 0 < Fintype.card V := by omega
  have hn : 2 ≤ n := by
    by_contra! he
    rw [show n-1 = 0 by omega,mul_zero,zero_mul] at up
    omega
  by_cases hk : k = 0
  · subst k
    haveI := Fintype.card_pos_iff.mp hv
    have := H.minDegree_lt_card
    simp at hd
    omega
  let q := Fintype.card V ⌈/⌉ (m-1)
  obtain ⟨r,hlo,_,qb⟩ := quota_range hm hn lo up (show 1 ≤ k by omega) (q := q) rfl
  have := r.hM
  have := r.Lh
  have e : n-1+1 = n := by omega
  rw [ceil_scale] at hd
  have deg : Fintype.card V - (q-1+1) + q/(k+1) ≤ H.minDegree := by
    change Fintype.card V - (q - q/(k+1)) ≤ H.minDegree at hd
    omega
  have result := path_upper r hlo deg
  rw [e] at result
  exact result

end HostDegree
