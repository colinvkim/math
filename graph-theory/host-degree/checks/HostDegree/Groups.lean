import HostDegree.Coverage

/-! Large disjoint cliques and the cost of avoiding a vertex. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {b : V → V}

/-- Partition of T into large cliques. Only the labels on T matter. -/
structure Groups (G : SimpleGraph V) (S : Finset V) (M s : ℕ) (b : V → V)
    (T : Finset V) : Prop where
  sub : T ⊆ S
  clique : ∀ x ∈ T, ∀ y ∈ T, b x = b y → Close G x y
  large : ∀ x ∈ T, M < (part b T x).card + s

def Clear (G : SimpleGraph V) (b : V → V) (T : Finset V) (z : V) : Prop :=
  ∀ x ∈ T, ∃ y ∈ T, b y = b x ∧ ¬Close G z y

lemma Clear.out (hz : Clear G b T z) (h : Groups G S M s b T) : z ∉ T := by
  intro hzt
  obtain ⟨y,hy,he,hn⟩ := hz z hzt
  exact hn (h.clique z hzt y hy he.symm)

lemma Groups.restrict (h : Groups G S M s b T) (hu : U ⊆ T)
    (he : ∀ x ∈ U, ∀ y ∈ T, b y = b x → y ∈ U) : Groups G S M s b U := by
  refine ⟨Subset.trans hu h.sub, fun x hx y hy => h.clique x (hu hx) y (hu hy),?_⟩
  intro x hx
  have eq : part b U x = part b T x := by
    ext y
    rw [mem_part,mem_part]
    exact ⟨fun e => ⟨hu e.1,e.2⟩,fun e => ⟨he x hx y e.1 e.2,e.2⟩⟩
  rw [eq]
  exact h.large x (hu hx)

lemma Clear.restrict (h : Clear G b T z) (hu : U ⊆ T)
    (he : ∀ x ∈ U, ∀ y ∈ T, b y = b x → y ∈ U) : Clear G b U z := by
  intro x hx
  obtain ⟨y,hy,ey,hn⟩ := h x (hu hx)
  exact ⟨y,he x hx y hy ey,ey,hn⟩

lemma image_rep (hi : I ⊆ T) (b : V → V) :
    (represented b T I).image b = I.image b := by
  apply Subset.antisymm _ (image_mono b (rep_self b hi))
  intro j hj
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  exact mem_image.mpr (mem_represented.mp hv).2

lemma IT.card (h : IT G b T I) : I.card = (T.image b).card := by
  rw [← card_image_iff.mpr h.inj]
  congr 1
  apply Subset.antisymm (image_mono b h.sub)
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact mem_image.mpr (h.covers x hx)

lemma full_rep (b : V → V) (T I : Finset V) :
    ∀ x ∈ represented b T I, ∀ y ∈ T, b y = b x → y ∈ represented b T I := by
  intro x hx y hy he
  obtain ⟨_,v,hv,ev⟩ := mem_represented.mp hx
  exact mem_represented.mpr ⟨hy,v,hv,ev.trans he.symm⟩

lemma group_card (h : Groups G S M s b T) (c : Budget G S M s)
    (hi : I ⊆ T) (hp : Picks G b I) : 4*s * I.card ≤ (represented b T I).card := by
  have eq : represented b T I = I.biUnion (part b T) := by
    ext v
    rw [mem_biUnion,mem_represented]
    constructor
    · rintro ⟨hvt,w,hw,he⟩
      exact ⟨w,hw,mem_part.mpr ⟨hvt,he.symm⟩⟩
    · rintro ⟨w,hw,hv⟩
      obtain ⟨hvt,he⟩ := mem_part.mp hv
      exact ⟨hvt,w,hw,he.symm⟩
  have hd : Set.PairwiseDisjoint (I : Set V) (part b T) := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact ne (hp.inj hx hy ((mem_part.mp hv).2.symm.trans (mem_part.mp hw).2))
  rw [eq,card_biUnion hd]
  calc
    4*s * I.card = ∑ _x ∈ I, 4*s := by simp only [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun x hx => c.large (h.large x (hi hx))

lemma internal_external (h : Groups G S M s b T) (hu : U ⊆ T) (hx : x ∈ T) :
    (part b U x).card + deg (across G b) U x ≤ (ball G U x).card := by
  have hd : Disjoint (part b U x) (nb (across G b) U x) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    exact (mem_nb.mp hz).2.2 (mem_part.mp hy).2.symm
  rw [deg,← card_union_of_disjoint hd]
  apply card_le_card
  intro y hy
  rcases mem_union.mp hy with hp|he
  · obtain ⟨hyu,ey⟩ := mem_part.mp hp
    exact mem_ball.mpr ⟨hyu,h.clique x hx y (hu hyu) ey.symm⟩
  obtain ⟨hyu,ey⟩ := mem_nb.mp he
  exact mem_ball.mpr ⟨hyu,Or.inr ey.1⟩

lemma Groups.outside (h : Groups G S M s b T) (c : Budget G S M s)
    (hx : x ∈ T) (hu : U ⊆ T) (he : ∀ y ∈ U, b x ≠ b y) :
    (ball G U x).card < 2*s := by
  have hd : Disjoint (part b T x) (ball G U x) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    exact he y (mem_ball.mp hz).1 (mem_part.mp hy).2.symm
  have hs : part b T x ∪ ball G U x ⊆ ball G S x := by
    intro y hy
    rcases mem_union.mp hy with hp|hb
    · obtain ⟨hyt,ey⟩ := mem_part.mp hp
      exact mem_ball.mpr ⟨h.sub hyt,h.clique x hx y hyt ey.symm⟩
    · exact ball_mono G x (Subset.trans hu h.sub) hb
  have := (card_le_card hs).trans (c.bound x (h.sub hx))
  rw [card_union_of_disjoint hd] at this
  have := h.large x hx
  omega

lemma Groups.cross (h : Groups G S M s b T) (c : Budget G S M s)
    (hx : x ∈ T) (hu : U ⊆ T) : deg (across G b) U x < 2*s := by
  have lo := internal_external h (Subset.refl T) hx
  have hi := (card_le_card (ball_mono G x h.sub)).trans (c.bound x (h.sub hx))
  have := h.large x hx
  have := deg_mono (across G b) x hu
  omega

/-- The first contact with each site in U has already been charged
to the representative of the site's own group. -/
lemma contact_cost (h : Groups G S M s b T) (c : Budget G S M s)
    (hi : I ⊆ T) (hf : Free G I) (hz : z ∈ S) (ha : ∀ y ∈ I, ¬Close G z y)
    (hu : U ⊆ T) (hc : ∀ v ∈ U, ∃ y ∈ I, b y = b v) :
    (ball G U z).card + ∑ y ∈ I, deg (across G b) U y < s*(I.card + 1) := by
  have hne : z ∉ I := fun hzi => ha z hzi (Close.refl _ _)
  have e := c.repeat_lt (insert_subset hz (Subset.trans hi h.sub))
    (hf.insert (fun v hv he => ha v hv (Or.inr he)))
    (insert_nonempty _ _) (Subset.trans hu h.sub)
  rw [sum_insert hne,card_insert_of_notMem hne] at e
  have eq : U.card ≤ ∑ y ∈ I, (part b U y).card := by
    apply size_cover
    intro v hv
    obtain ⟨y,hy,he⟩ := hc v hv
    exact ⟨y,hy,mem_part.mpr ⟨hv,he.symm⟩⟩
  have low : ∑ y ∈ I, (part b U y).card + ∑ y ∈ I, deg (across G b) U y ≤
      ∑ y ∈ I, (ball G U y).card := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun y hy => internal_external h hu (hi hy)
  omega

end HostDegree
