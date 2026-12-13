import HostDegree.Private

/-! From a cap on block order and outside degrees to a sharp partial transversal. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {ι : Type} {b : V → ι} {h k L : ℕ}

/-- Here h = n−1, M = q−1 and k = ⌊M/h⌋. -/
structure Range (h M k L : ℕ) : Prop where
  hp : 0 < h
  kp : 0 < k
  lower : k*h ≤ M
  upper : M+1 ≤ (k+1)*h
  low : (k+1)*L ≤ M+1
  high : M+1 < (k+1)*(L+1)

lemma range_floor (hh : 0 < h) (hm : h ≤ M) :
    Range h M (M/h) ((M+1)/(M/h+1)) := by
  have hk : 0 < M/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa)
  exact ⟨hh,hk,Nat.div_mul_le_self _ _,by
      have := Nat.lt_mul_div_succ M hh
      rw [mul_comm] at this
      omega,
    Nat.mul_div_le _ _,Nat.lt_mul_div_succ _ (by omega)⟩

lemma Range.hM (r : Range h M k L) : h ≤ M := by
  have := r.lower
  have := r.kp
  nlinarith

lemma Range.Lh (r : Range h M k L) : L ≤ h := by
  exact Nat.le_of_mul_le_mul_left (r.low.trans r.upper) (by omega)

lemma Range.pos (r : Range h M k L) : 0 < L := by
  have := r.lower
  have := r.high
  have := r.hp
  by_contra! hl
  have he : L = 0 := by omega
  subst L
  nlinarith

lemma Range.half (r : Range h M k L) : h ≤ 2*L := by
  have := r.lower
  have := r.high
  have := r.kp
  by_cases hh : L+1 ≤ h
  · nlinarith
  omega

lemma Range.first (r : Range h M k L) (hk : k = 1) : 2*(M-L) ≤ M := by
  have := r.high
  subst k
  omega

lemma Range.later (r : Range h M k L) (hk : 2 ≤ k) : 5*(h-L) ≤ M+1 := by
  have := r.lower
  have := r.high
  by_cases hh : L+1 ≤ h
  · have h1 : 2*h ≤ M := by nlinarith
    have h2 : 2*h ≤ 3*L+1 := by nlinarith
    omega
  omega

def fill (G : SimpleGraph V) (b : V → ι) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ b x = b y)
  symm := by
    rintro _ _ (e|⟨n,e⟩)
    · exact Or.inl e.symm
    exact Or.inr ⟨Ne.symm n,e.symm⟩
  loopless := ⟨by rintro _ (e|⟨n,_⟩); exact e.ne rfl; exact n rfl⟩

lemma filled_free (hf : Free (fill G b) I) : Picks G b I := by
  refine ⟨fun x hx y hy e => hf x hx y hy (Or.inl e),?_⟩
  intro x hx y hy e
  by_contra n
  exact hf x hx y hy (Or.inr ⟨n,e⟩)

lemma filled_ball (G : SimpleGraph V) (b : V → ι) (S : Finset V) (x : V) :
    (ball (fill G b) S x).card ≤ (part b S x).card + deg (across G b) S x := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨hys,e⟩ := mem_ball.mp hy
  by_cases he : b x = b y
  · exact mem_union_left _ (mem_part.mpr ⟨hys,he.symm⟩)
  refine mem_union_right _ (mem_nb.mpr ⟨hys,?_,he⟩)
  exact (e.edge (fun h => he (congrArg b h))).resolve_right (fun h => he h.2)

lemma fibers (b : V → ι) (A : Finset V) :
    A.card = ∑ j ∈ A.image b, (A.filter (fun x => b x = j)).card :=
  card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem b hx)

lemma block_clique_cap (r : Range h M k L)
    (hp : ∀ x ∈ S, (part b S x).card ≤ h)
    (hd : ∀ x ∈ S, deg (across G b) S x ≤ M-L) : CliqueCap (fill G b) S M := by
  intro C hc cf
  by_contra! gt
  obtain ⟨A,ha,ea⟩ := exists_subset_card_eq (show M+1 ≤ C.card by omega)
  have hs := Subset.trans ha hc
  have many : k+1 ≤ (A.image b).card := by
    have hb : A.card ≤ (A.image b).card * h := by
      rw [fibers b A]
      simp only [← smul_eq_mul]
      apply sum_le_card_nsmul
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact (card_le_card (filter_subset_filter _ hs)).trans (hp x (hs hx))
    by_contra! no
    have ht := Nat.mul_le_mul_right h (show (A.image b).card ≤ k by omega)
    have := r.lower
    omega
  have low (j) (hj : j ∈ A.image b) : L+1 ≤ (A.filter (fun x => b x = j)).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have inb : A ⊆ ball (fill G b) A x :=
      fun y hy => mem_ball.mpr ⟨hy,cf x (ha hx) y (ha hy)⟩
    have hc' := (card_le_card inb).trans (filled_ball G b A x)
    have bd := (deg_mono (across G b) x hs).trans (hd x (hs hx))
    have := r.Lh
    have := r.hM
    change L+1 ≤ (part b A x).card
    omega
  have hl : (k+1)*(L+1) ≤ A.card := calc
    _ ≤ (A.image b).card * (L+1) := Nat.mul_le_mul_right _ many
    _ = ∑ _j ∈ A.image b, (L+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ j ∈ A.image b, (A.filter (fun x => b x = j)).card := sum_le_sum low
    _ = A.card := (fibers b A).symm
  have := r.high
  omega

/-- At every quotient, meeting each block at most once costs at most M
vertices per retained representative. -/
theorem block_bound (r : Range h M k L)
    (hp : ∀ x ∈ S, (part b S x).card ≤ h)
    (hd : ∀ x ∈ S, deg (across G b) S x ≤ M-L) :
    ∃ I, I ⊆ S ∧ Picks G b I ∧ S.card ≤ M * I.card := by
  by_cases hk : k = 1
  · obtain ⟨I,hi,hf,hc⟩ := partial_transversal
      (b := b) (fun x hx => (hp x hx).trans r.hM) hd (r.first hk)
    exact ⟨I,hi,hf.restore,hc⟩
  have kp := r.kp
  have hi : Quota (fill G b) S M := by
    apply independence (r.later (by omega)) (block_clique_cap r hp hd)
    intro x hx
    refine le_trans (filled_ball G b S x) ?_
    have := r.Lh
    have := r.hM
    have := hp x hx
    have := hd x hx
    omega
  obtain ⟨I,hs,hf,hc⟩ := hi
  exact ⟨I,hs,filled_free hf,hc⟩

end HostDegree
