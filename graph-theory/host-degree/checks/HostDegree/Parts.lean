import HostDegree.King

/-! A partial independent transversal bound with a common cap on part size. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V ι : Type} {G : SimpleGraph V} {b : V → ι} {x y z : V}
variable {A I S T : Finset V} {M D : ℕ}

/-- Delete the edges internal to the parts. -/
def across (G : SimpleGraph V) (b : V → ι) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ b x ≠ b y
  symm := fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

@[simp] lemma across_adj : (across G b).Adj x y ↔ G.Adj x y ∧ b x ≠ b y := Iff.rfl

lemma Picks.restore (h : Picks (across G b) b I) : Picks G b I := by
  refine ⟨?_,h.inj⟩
  intro x hx y hy e
  exact h.free x hx y hy ⟨e,fun he => e.ne (h.inj hx hy he)⟩

def part (b : V → ι) (S : Finset V) (x : V) : Finset V :=
  S.filter fun y => b y = b x

@[simp] lemma mem_part : y ∈ part b S x ↔ y ∈ S ∧ b y = b x := mem_filter

lemma rep_self (b : V → ι) (hs : I ⊆ S) : I ⊆ represented b S I :=
  fun x hx => mem_represented.mpr ⟨hs hx,x,hx,rfl⟩

lemma rep_sub (b : V → ι) (S I : Finset V) : represented b S I ⊆ S := filter_subset _ _

lemma size_cover {f : V → Finset V} (h : ∀ y ∈ T, ∃ x ∈ I, y ∈ f x) :
    T.card ≤ ∑ x ∈ I, (f x).card := by
  exact le_trans (card_le_card (show T ⊆ I.biUnion f from
    fun y hy => mem_biUnion.mpr (h y hy))) card_biUnion_le

lemma size_cover_le {f : V → Finset V} (h : ∀ y ∈ T, ∃ x ∈ I, y ∈ f x)
    (hf : ∀ x ∈ I, (f x).card ≤ M) : T.card ≤ M * I.card := by
  have hc := sum_le_card_nsmul I (fun x => (f x).card) M hf
  simpa only [smul_eq_mul, mul_comm] using (size_cover h).trans hc

lemma bound_parts (hs : I ⊆ S) (hp : ∀ x ∈ S, (part b S x).card ≤ M)
    (hc : ∀ y ∈ T, y ∈ S ∧ ∃ x ∈ I, b x = b y) : T.card ≤ M * I.card := by
  apply size_cover_le (f := part b S) _ (fun x hx => hp x (hs hx))
  intro y hy
  obtain ⟨hys,x,hx,he⟩ := hc y hy
  exact ⟨x,hx,mem_part.mpr ⟨hys,he.symm⟩⟩

lemma bound_dom (hs : I ⊆ S) (ht : T ⊆ S) (hd : ∀ x ∈ S, deg G S x ≤ D)
    (hc : ∀ v ∈ T, ∃ w ∈ I, G.Adj w v) : T.card ≤ D * I.card := by
  apply size_cover_le (f := nb G S) _ (fun x hx => hd x (hs hx))
  intro v hv
  obtain ⟨w,hw,e⟩ := hc v hv
  exact ⟨w,hw,mem_nb.mpr ⟨ht hv,e⟩⟩

/-- A maximal-size partial transversal cannot be enlarged by changing its
representatives and then adding a vertex in a missed part. -/
lemma no_augment (hi : Picks G b I) (hs : I ⊆ S)
    (hmax : ∀ R, R ⊆ S → Picks G b R → R.card ≤ I.card) :
    Blocked G b (represented b S I) (S \ represented b S I) := by
  intro R hr z hz
  obtain ⟨hzs,hza⟩ := mem_sdiff.mp hz
  have hrS := Subset.trans hr.sub (rep_sub b S I)
  have hb : ∀ y ∈ R, b z ≠ b y := by
    intro y hy e
    obtain ⟨_,x,hx,he⟩ := mem_represented.mp (hr.sub hy)
    exact hza (mem_represented.mpr ⟨hzs,x,hx,he.trans e.symm⟩)
  by_contra! h0
  have hle := hmax _ (insert_subset hzs hrS) (hr.toPicks.insert h0 hb)
  rw [card_insert_of_notMem (fun h => hza (hr.sub h))] at hle
  have hc : I.card ≤ R.card := by
    rw [← card_image_iff.mpr hi.inj, ← card_image_iff.mpr hr.inj]
    apply card_le_card
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr (hr.covers x (rep_self b hs hx))
  omega

/-- All missed parts become one extra part. King bounds the total number
of vertices in those parts and a subfamily of the represented parts. -/
theorem partial_transversal (hp : ∀ x ∈ S, (part b S x).card ≤ M)
    (hd : ∀ x ∈ S, deg G S x ≤ D) (hD : 2*D ≤ M) :
    ∃ I, I ⊆ S ∧ Picks G b I ∧ S.card ≤ M * I.card := by
  let F := S.powerset.filter (Picks G b)
  obtain ⟨I,hI,hm⟩ := F.exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),picks_empty G b⟩⟩
  obtain ⟨hsub,hi⟩ := mem_filter.mp hI
  have hs := mem_powerset.mp hsub
  refine ⟨I,hs,hi,?_⟩
  let A := represented b S I
  let Z := S \ A
  have ha : A ⊆ S := rep_sub _ _ _
  by_cases hz : Z.Nonempty
  swap
  · apply bound_parts hs hp
    intro y hy
    have hya : y ∈ A := by
      by_contra no
      exact hz ⟨y,mem_sdiff.mpr ⟨hy,no⟩⟩
    exact mem_represented.mp hya
  have bad : Blocked G b A Z := no_augment hi hs fun R hR hp =>
    hm R (mem_filter.mpr ⟨mem_powerset.mpr hR,hp⟩)
  have ht : IT G b A I :=
    ⟨hi,rep_self b hs,fun _ hv => (mem_represented.mp hv).2⟩
  obtain ⟨X,Y,h⟩ := king ht hz bad
  let U := Z ∪ represented b A Y
  have hu : U ⊆ S := union_subset sdiff_subset (Subset.trans (rep_sub _ _ _) ha)
  have hxy : X ∪ Y ⊆ S :=
    union_subset (Subset.trans h.inside hu) (Subset.trans h.sub ha)
  have huC : U.card ≤ M * Y.card := calc
    U.card ≤ D * (X ∪ Y).card := bound_dom hxy hu hd h.dom
    _ ≤ D * (X.card + Y.card) := Nat.mul_le_mul_left _ (card_union_le _ _)
    _ ≤ D * (Y.card + Y.card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right h.counts _)
    _ = 2*D * Y.card := by ring
    _ ≤ M * Y.card := Nat.mul_le_mul_right _ hD
  let B := represented b I Y
  have hb : B ⊆ I := rep_sub _ _ _
  have hbC : Y.card ≤ B.card := by
    rw [← card_image_iff.mpr h.picks.inj]
    refine le_trans (card_le_card (show Y.image b ⊆ B.image b from ?_)) card_image_le
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨i,hi,he⟩ := ht.covers y (h.sub hy)
    exact mem_image.mpr ⟨i,mem_represented.mpr ⟨hi,y,hy,he.symm⟩,he⟩
  have hrest : (S \ U).card ≤ M * (I \ B).card := by
    apply bound_parts (Subset.trans sdiff_subset hs) hp
    intro y hy
    obtain ⟨hys,hyu⟩ := mem_sdiff.mp hy
    have hya : y ∈ A := by
      by_contra no
      exact hyu (mem_union_left _ (mem_sdiff.mpr ⟨hys,no⟩))
    obtain ⟨i,hii,he⟩ := ht.covers y hya
    refine ⟨hys,i,mem_sdiff.mpr ⟨hii,?_⟩,he⟩
    intro hiB
    obtain ⟨_,z,hz,hz'⟩ := mem_represented.mp hiB
    exact hyu (mem_union_right _ (mem_represented.mpr ⟨hya,z,hz,hz'.trans he⟩))
  rw [← card_sdiff_add_card_eq_card hu, ← card_sdiff_add_card_eq_card hb, mul_add]
  exact Nat.add_le_add hrest (huC.trans (Nat.mul_le_mul_left _ hbC))

end HostDegree
