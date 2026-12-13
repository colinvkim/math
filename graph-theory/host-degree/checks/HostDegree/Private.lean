import HostDegree.Trap

/-! The private-neighborhood argument for a maximal stable set. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {b : V → V} {v : V}

/-- Vertices which are not joined to every member of any part. -/
def rest (G : SimpleGraph V) (S : Finset V) (b : V → V) (T : Finset V) : Finset V :=
  S.filter (Clear G b T)

@[simp] lemma mem_rest :
    x ∈ rest G S b T ↔ x ∈ S ∧ Clear G b T x := mem_filter

lemma rest_sub (G : SimpleGraph V) (S : Finset V) (b : V → V) (T : Finset V) :
    rest G S b T ⊆ S := filter_subset _ _

lemma rest_size (h : Groups G S M s b T) (c : Budget G S M s) :
    S.card ≤ (rest G S b T).card + M * (T.image b).card := by
  let f (a : V) := roof G S (T.filter fun x => b x = a)
  have up : (S \ rest G S b T).card ≤ M * (T.image b).card := by
    apply size_cover_le (f := f)
    · intro v hv
      obtain ⟨hvs,no⟩ := mem_sdiff.mp hv
      have fail : ¬Clear G b T v := fun hc => no (mem_rest.mpr ⟨hvs,hc⟩)
      unfold Clear at fail
      push Not at fail
      obtain ⟨x,hx,he⟩ := fail
      refine ⟨b x,mem_image_of_mem b hx,mem_roof.mpr ⟨hvs,?_⟩⟩
      intro y hy
      exact he y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact c.roof_bound (Subset.trans (filter_subset _ _) h.sub) (h.large x hx)
  have := card_sdiff_add_card_eq_card (rest_sub G S b T)
  omega

def priv (G : SimpleGraph V) (U I : Finset V) (i : V) : Finset V :=
  U.filter fun x => ball G I x = {i}

@[simp] lemma mem_priv : x ∈ priv G U I v ↔ x ∈ U ∧ ball G I x = {v} := mem_filter

lemma priv_avoid (hx : x ∈ priv G U I v) (hy : y ∈ I.erase v) : ¬Close G x y := by
  intro he
  obtain ⟨hne,hyi⟩ := mem_erase.mp hy
  have hm := mem_ball.mpr ⟨hyi,he⟩
  rw [(mem_priv.mp hx).2] at hm
  exact hne (mem_singleton.mp hm)

/-- Almost all sites covered by I have a unique representative.
Hence one representative has many private sites. -/
lemma large_private (c : Budget G S M s)
    (hi : I ⊆ S) (hf : Free G I) (hu : U ⊆ S)
    (hsize : M * I.card < U.card) (hc : ∀ x ∈ U, (ball G I x).Nonempty) :
    ∃ i ∈ I, M < (priv G U I i).card + s := by
  have hin : I.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨i,hi⟩ := hc x hx
    exact ⟨i,(mem_ball.mp hi).1⟩
  have he := c.repeat_lt hi hf hin hu
  rw [ball_flip] at he
  let P := U.filter fun x => (ball G I x).card = 1
  have bound : 2 * U.card ≤ ∑ x ∈ U, (ball G I x).card + P.card := by
    rw [show P.card = _ from card_filter (fun x => (ball G I x).card = 1) U,
      ← sum_add_distrib]
    have hl : 2*U.card = ∑ _x ∈ U, (2 : ℕ) := by simp [mul_comm]
    rw [hl]
    apply sum_le_sum
    intro x hx
    have := card_pos.mpr (hc x hx)
    split <;> omega
  have hp : P.card ≤ ∑ i ∈ I, (priv G U I i).card := by
    apply size_cover
    intro x hx
    obtain ⟨hxu,hb⟩ := mem_filter.mp hx
    obtain ⟨i,heq⟩ := card_eq_one.mp hb
    have hm : i ∈ ball G I x := by rw [heq]; simp
    exact ⟨i,(mem_ball.mp hm).1,mem_priv.mpr ⟨hxu,heq⟩⟩
  by_contra! no
  have ht := sum_le_card_nsmul I (fun i => (priv G U I i).card + s) M no
  rw [sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,mul_comm I.card s,
    mul_comm I.card M] at ht
  omega

/-- Fixed vertices and a family of replaceable groups add up to a
maximum stable set. Labels of groups belong to their union T. -/
structure Frame (G : SimpleGraph V) (S : Finset V) (M s : ℕ) (b : V → V)
    (T I : Finset V) : Prop extends Groups G S M s b T where
  labels : ∀ x ∈ T, b x ∈ T
  fixed : I ⊆ S
  free : Free G I
  split : ∀ i ∈ I, ∀ x ∈ T, ¬Close G i x
  best : ∀ J, J ⊆ S → Free G J → J.card ≤ I.card + (T.image b).card

lemma Frame.compare (h : Frame G S M s b T I)
    (ha : A ⊆ S) (hf : Free G A) (ht : IT G b T Y)
    (hd : ∀ i ∈ A, ∀ y ∈ Y, ¬Close G i y) : A.card ≤ I.card := by
  have hs := union_subset ha (Subset.trans ht.sub h.sub)
  have dis : Disjoint A Y := Finset.disjoint_left.mpr fun i hi hy =>
    hd _ hi _ hy (Close.refl _ _)
  have u := h.best _ hs (hf.union ht.free (fun i hi y hy e => hd i hi y hy (Or.inr e)))
  rw [card_union_of_disjoint dis,ht.card] at u
  omega

lemma Frame.cover (h : Frame G S M s b T I) (c : Budget G S M s)
    (x : V) (hx : x ∈ rest G S b T) : (ball G I x).Nonempty := by
  obtain ⟨hxs,hxc⟩ := mem_rest.mp hx
  obtain ⟨Y,hy,ha⟩ := avoid_one h.toGroups c hxs hxc
  by_contra no
  have hne : x ∉ I := fun hm => no ⟨x,self_ball G hm⟩
  have hf := h.free.insert (x := x) (fun y hy e => no ⟨y,mem_ball.mpr ⟨hy,Or.inr e⟩⟩)
  have le := h.compare (insert_subset hxs h.fixed) hf hy (by
    intro i hi y hym
    rcases mem_insert.mp hi with rfl|hi'
    · exact ha y hym
    exact h.split i hi' y (hy.sub hym))
  rw [card_insert_of_notMem hne] at le
  omega

lemma Frame.private_clique (h : Frame G S M s b T I) (c : Budget G S M s)
    (hv : v ∈ I) : Complete G (priv G (rest G S b T) I v) := by
  intro x hx y hy
  by_contra no
  obtain ⟨hxs,hxc⟩ := mem_rest.mp (mem_priv.mp hx).1
  obtain ⟨hys,hyc⟩ := mem_rest.mp (mem_priv.mp hy).1
  obtain ⟨Y,⟨ht,ax⟩,ay⟩ := avoid_two h.toGroups c hxs hxc hys hyc
  have hye : y ∉ I.erase v := fun hm => priv_avoid hy hm (Close.refl _ _)
  have hxe : x ∉ insert y (I.erase v) := by
    intro hm
    rcases mem_insert.mp hm with eq|hm'
    · exact no (Or.inl eq)
    exact priv_avoid hx hm' (Close.refl _ _)
  have freeY := (h.free.subset (erase_subset v I)).insert (x := y)
    (fun w hw e => priv_avoid hy hw (Or.inr e))
  have freeX := freeY.insert (x := x) (by
    intro w hw e
    rcases mem_insert.mp hw with rfl|hw'
    · exact no (Or.inr e)
    exact priv_avoid hx hw' (Or.inr e))
  have hs := insert_subset hxs (insert_subset hys (Subset.trans (erase_subset v I) h.fixed))
  have le := h.compare hs freeX ht (by
    intro i hi w hw
    rcases mem_insert.mp hi with rfl|hi'
    · exact ax w hw
    rcases mem_insert.mp hi' with rfl|hi''
    · exact ay w hw
    exact h.split i (mem_erase.mp hi'').2 w (ht.sub hw))
  rw [card_insert_of_notMem hxe,card_insert_of_notMem hye,card_erase_add_one hv] at le
  omega

/-- Promote a private clique to a new group and free its old representative. -/
lemma Frame.promote (h : Frame G S M s b T I) (c : Budget G S M s)
    (hv : v ∈ I) (hq : A = priv G (rest G S b T) I v) (hl : M < A.card + s) :
    ∃ T' b', Frame G S M s b' T' (I.erase v) ∧
      (T'.image b').card = (T.image b).card + 1 := by
  have hs : A ⊆ S := by
    rw [hq]
    exact Subset.trans (filter_subset _ _) (rest_sub _ _ _ _)
  have out (x) (hx : x ∈ A) : x ∉ T := by
    rw [hq] at hx
    exact (mem_rest.mp (mem_priv.mp hx).1).2.out h.toGroups
  have ha := h.private_clique c hv
  rw [← hq] at ha
  have hna : A.Nonempty := card_pos.mp (by
    have := c.large hl
    have := c.pos
    omega)
  obtain ⟨a,ham⟩ := hna
  let b' (x : V) := if x ∈ A then a else b x
  have eqA (x) (hx : x ∈ A) : b' x = a := if_pos hx
  have eqT (x) (hx : x ∈ T) : b' x = b x := if_neg (fun h' => out x h' hx)
  have ne (x) (hx : x ∈ T) : b x ≠ a := by
    intro e
    exact out a ham (e ▸ h.labels x hx)
  have lab : (T ∪ A).image b' = insert a (T.image b) := by
    ext j
    rw [mem_image,mem_insert,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases mem_union.mp hx with ht|ha'
      · exact Or.inr ⟨x,ht,(eqT x ht).symm⟩
      exact Or.inl (eqA x ha')
    · rintro (he|⟨x,hx,rfl⟩)
      · exact ⟨a,mem_union_right _ ham,(eqA a ham).trans he.symm⟩
      exact ⟨x,mem_union_left _ hx,eqT x hx⟩
  have haim : a ∉ T.image b := by
    intro he
    obtain ⟨x,hx,ex⟩ := mem_image.mp he
    exact ne x hx ex
  refine ⟨T ∪ A,b',⟨⟨union_subset h.sub hs,?_,?_⟩,?_,
    Subset.trans (erase_subset _ _) h.fixed,h.free.subset (erase_subset _ _),?_,?_⟩,
    by rw [lab,card_insert_of_notMem haim]⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with hxt|hxa <;> rcases mem_union.mp hy with hyt|hya
    · rw [eqT _ hxt, eqT _ hyt] at e
      exact h.clique x hxt y hyt e
    · rw [eqT _ hxt, eqA _ hya] at e
      exact (ne x hxt e).elim
    · rw [eqA _ hxa, eqT _ hyt] at e
      exact (ne y hyt e.symm).elim
    exact ha x hxa y hya
  · intro x hx
    rcases mem_union.mp hx with ht|hax
    · have sub : part b T x ⊆ part b' (T ∪ A) x := by
        intro y hy
        obtain ⟨hyt,ey⟩ := mem_part.mp hy
        exact mem_part.mpr ⟨mem_union_left _ hyt, by rw [eqT _ hyt,eqT _ ht,ey]⟩
      exact lt_of_lt_of_le (h.large x ht) (Nat.add_le_add_right (card_le_card sub) _)
    have sub : A ⊆ part b' (T ∪ A) x := by
      intro y hy
      exact mem_part.mpr ⟨mem_union_right _ hy,by rw [eqA _ hy,eqA _ hax]⟩
    exact lt_of_lt_of_le hl (Nat.add_le_add_right (card_le_card sub) _)
  · intro x hx
    rcases mem_union.mp hx with ht|hax
    · rw [eqT _ ht]
      exact mem_union_left _ (h.labels x ht)
    rw [eqA _ hax]
    exact mem_union_right _ ham
  · intro i hi x hx
    rcases mem_union.mp hx with ht|hax
    · exact h.split i (mem_erase.mp hi).2 x ht
    rw [hq] at hax
    exact fun e => priv_avoid hax hi e.symm
  · intro J hj hf
    rw [lab,card_insert_of_notMem haim]
    have := h.best J hj hf
    have := card_erase_add_one hv
    omega

lemma Frame.bound (c : Budget G S M s) (h : Frame G S M s b T I) :
    S.card ≤ M * (I.card + (T.image b).card) := by
  induction I using Finset.strongInductionOn generalizing T b with
  | _ I ih =>
    by_contra size
    have big : M * I.card < (rest G S b T).card := by
      have := rest_size h.toGroups c
      rw [mul_add] at size
      omega
    obtain ⟨v,hv,hl⟩ := large_private c h.fixed h.free (rest_sub _ _ _ _) big (h.cover c)
    obtain ⟨T',b',h',cnt⟩ := h.promote c hv rfl hl
    have small := ih _ (erase_ssubset hv) h'
    have eq : (I.erase v).card + (T'.image b').card = I.card + (T.image b).card := by
      have := card_erase_add_one hv
      omega
    exact size (eq ▸ small)

lemma Budget.quota (c : Budget G S M s) : Quota G S M := by
  let F := S.powerset.filter (Free G)
  obtain ⟨I,hI,hm⟩ := F.exists_max_image card ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),free_empty G⟩⟩
  obtain ⟨hi,hf⟩ := mem_filter.mp hI
  have hs := mem_powerset.mp hi
  have frame : Frame G S M s id ∅ I := by
    refine ⟨⟨empty_subset _,by simp,by simp⟩,by simp,hs,hf,by simp,?_⟩
    intro J hj hfj
    simpa using hm J (mem_filter.mpr ⟨mem_powerset.mpr hj,hfj⟩)
  exact ⟨I,hs,hf,by simpa using frame.bound c⟩

/-- Integer form of Hou and Wang's independence estimate
(arXiv:2611.27126v1, Theorem 4), including M = 5s − 1. -/
theorem independence (hscale : 5*s ≤ M+1) (hc : CliqueCap G S M)
    (hd : ∀ x ∈ S, (ball G S x).card ≤ M+s) : Quota G S M := by
  by_cases h0 : s = 0
  · exact quota_greedy (by simpa [h0] using hd)
  apply quota_of_core
  intro T ht _ he
  exact Budget.quota (s := s) ⟨hscale,Nat.pos_of_ne_zero h0,hc.subset ht,
    fun x hx => (card_le_card (ball_mono G x ht)).trans (hd x (ht hx)),he⟩

end HostDegree
