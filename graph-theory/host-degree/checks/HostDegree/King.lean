import TreeCycle.Base

/-!
An obstruction to extending independent transversals, following King,
"Hitting all maximum cliques with a stable set using lopsided
independent transversals", Lemma 8 (arXiv:0911.1741v4). We maintain one
inclusion-minimal contact set instead of a sequence of choices.
-/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V ι : Type} {G : SimpleGraph V} {b : V → ι} {x y z : V}
variable {A Z I R X Y : Finset V}

/-- Stability inside the specified finite set. -/
def Free (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

lemma Free.subset (h : Free G I) (hR : R ⊆ I) : Free G R :=
  fun x hx y hy => h x (hR hx) y (hR hy)

lemma Free.insert (h : Free G I) (hx : ∀ y ∈ I, ¬G.Adj x y) :
    Free G (insert x I) := by
  intro a ha c hc e
  rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hc with rfl | hc₁
  · exact e.ne rfl
  · exact hx c hc₁ e
  · exact hx a ha₁ e.symm
  · exact h a ha₁ c hc₁ e

lemma Free.union (h : Free G I) (hr : Free G R)
    (hcross : ∀ x ∈ I, ∀ y ∈ R, ¬G.Adj x y) : Free G (I ∪ R) := by
  intro x hx y hy e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact h _ hx _ hy e
  · exact hcross _ hx _ hy e
  · exact hcross _ hy _ hx e.symm
  · exact hr _ hx _ hy e

lemma free_empty (G : SimpleGraph V) : Free G ∅ := by simp [Free]

/-- A partial independent transversal. -/
structure Picks (G : SimpleGraph V) (b : V → ι) (I : Finset V) : Prop where
  free : Free G I
  inj : Set.InjOn b (I : Set V)

lemma picks_empty (G : SimpleGraph V) (b : V → ι) : Picks G b ∅ :=
  ⟨free_empty G, by simp⟩

lemma Picks.subset (h : Picks G b I) (hR : R ⊆ I) : Picks G b R :=
  ⟨h.free.subset hR, fun _ hx _ hy => h.inj (hR hx) (hR hy)⟩

lemma Picks.insert (h : Picks G b I) (hx : ∀ y ∈ I, ¬G.Adj x y)
    (hb : ∀ y ∈ I, b x ≠ b y) : Picks G b (insert x I) := by
  refine ⟨h.free.insert hx, ?_⟩
  intro a ha c hc he
  rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hc with rfl | hc₁
  · rfl
  · exact (hb c hc₁ he).elim
  · exact (hb a ha₁ he.symm).elim
  · exact h.inj ha₁ hc₁ he

/-- An independent transversal meeting every part present in A. -/
structure IT (G : SimpleGraph V) (b : V → ι) (A I : Finset V) : Prop
    extends Picks G b I where
  sub : I ⊆ A
  covers : ∀ x ∈ A, ∃ y ∈ I, b y = b x

lemma IT.exchange (h : IT G b A R) (hx : x ∈ A) (hy : y ∈ R) (e : b y = b x)
    (havoid : ∀ v ∈ R, ¬G.Adj x v) : IT G b A (insert x (R.erase y)) := by
  refine ⟨(h.toPicks.subset (erase_subset _ _)).insert
    (fun v hv => havoid v (mem_erase.mp hv).2) ?_, ?_, ?_⟩
  · intro v hv he
    obtain ⟨hvne,hvm⟩ := mem_erase.mp hv
    exact hvne (h.inj hvm hy (e.trans he).symm)
  · exact insert_subset hx (Subset.trans (erase_subset _ _) h.sub)
  · intro v hv
    obtain ⟨u,hu,eu⟩ := h.covers v hv
    by_cases uy : u = y
    · subst u
      exact ⟨x,mem_insert_self _ _,e.symm.trans eu⟩
    · exact ⟨u,mem_insert_of_mem (mem_erase.mpr ⟨uy,hu⟩),eu⟩

def represented (b : V → ι) (A I : Finset V) : Finset V :=
  A.filter fun v => ∃ y ∈ I, b y = b v

@[simp] lemma mem_represented :
    x ∈ represented b A I ↔ x ∈ A ∧ ∃ y ∈ I, b y = b x := mem_filter

lemma rep_mono (b : V → ι) (A : Finset V) (h : I ⊆ Y) :
    represented b A I ⊆ represented b A Y := by
  intro v hv
  obtain ⟨ha,y,hy,he⟩ := mem_represented.mp hv
  exact mem_represented.mpr ⟨ha,y,h hy,he⟩

def contacts (G : SimpleGraph V) (X R : Finset V) : Finset V :=
  R.filter fun v => ∃ w ∈ X, G.Adj w v

@[simp] lemma mem_contacts :
    y ∈ contacts G X R ↔ y ∈ R ∧ ∃ w ∈ X, G.Adj w y := mem_filter

lemma contacts_insert (G : SimpleGraph V) (x : V) (X R : Finset V) :
    contacts G (insert x X) R = contacts G X R ∪ nb G R x := by
  ext y
  simp only [mem_contacts, mem_union, mem_nb, exists_mem_insert]
  rw [and_or_left, or_comm]

/-- The maintained partial obstruction. -/
structure Frozen (G : SimpleGraph V) (b : V → ι) (A Z X Y : Finset V) : Prop where
  feasible : ∃ R, IT G b A R ∧ contacts G X R = Y
  minimal : ∀ R, IT G b A R → contacts G X R ⊆ Y → contacts G X R = Y
  inside : X ⊆ Z ∪ represented b A Y
  counts : X.card ≤ Y.card
  start : X = ∅ ∨ ∃ z ∈ Z, z ∈ X

lemma frozen_empty (Z : Finset V) (h : IT G b A I) : Frozen G b A Z ∅ ∅ := by
  refine ⟨⟨I,h,by simp [contacts]⟩, ?_, empty_subset _, le_rfl, Or.inl rfl⟩
  intro R _ _
  simp [contacts]

lemma Frozen.pick (h : Frozen G b A Z X Y) : Picks G b Y ∧ Y ⊆ A := by
  obtain ⟨R,hr,rfl⟩ := h.feasible
  have sub : contacts G X R ⊆ R := filter_subset _ _
  exact ⟨hr.toPicks.subset sub, Subset.trans sub hr.sub⟩

/-- Every transversal hits the neighborhood of every extra vertex. -/
def Blocked (G : SimpleGraph V) (b : V → ι) (A Z : Finset V) : Prop :=
  ∀ R, IT G b A R → ∀ z ∈ Z, ∃ y ∈ R, G.Adj z y

lemma Frozen.nonempty_hit (h : Frozen G b A Z X Y) (hbad : Blocked G b A Z)
    (hx : x ∈ Z ∪ represented b A Y) (hmiss : ∀ w ∈ X, ¬G.Adj w x)
    (hr : IT G b A R) (he : contacts G X R = Y) :
    (nb G R x).Nonempty := by
  by_contra h0
  have ha : ∀ v ∈ R, ¬G.Adj x v := fun v hv e =>
    h0 ⟨v,mem_nb.mpr ⟨hv,e⟩⟩
  rcases mem_union.mp hx with hz|hm
  · obtain ⟨v,hv,e⟩ := hbad R hr x hz
    exact ha v hv e
  obtain ⟨hxA,y,hy,ey⟩ := mem_represented.mp hm
  have hcy : y ∈ contacts G X R := he.symm ▸ hy
  obtain ⟨hyr,w,hw,ew⟩ := mem_contacts.mp hcy
  have hnew := hr.exchange hxA hyr ey ha
  have contain : contacts G X (insert x (R.erase y)) ⊆ Y := by
    intro v hv
    obtain ⟨hi,u,hu,eu⟩ := mem_contacts.mp hv
    rcases mem_insert.mp hi with rfl|hm'
    · exact (hmiss u hu eu).elim
    rw [← he]
    exact mem_contacts.mpr ⟨(mem_erase.mp hm').2,u,hu,eu⟩
  have hy' := hy
  rw [← h.minimal _ hnew contain] at hy'
  rcases mem_insert.mp (mem_contacts.mp hy').1 with rfl|hm'
  · exact hmiss w hw ew
  exact (mem_erase.mp hm').1 rfl

lemma Frozen.step (h : Frozen G b A Z X Y) (hbad : Blocked G b A Z)
    (hx : x ∈ Z ∪ represented b A Y) (hmiss : ∀ w ∈ X ∪ Y, ¬G.Adj w x) :
    ∃ T, Frozen G b A Z (insert x X) T ∧ Y.card < T.card := by
  let F := A.powerset.filter fun R => IT G b A R ∧ contacts G X R = Y
  have ok : F.Nonempty := by
    obtain ⟨R,hr,he⟩ := h.feasible
    exact ⟨R,mem_filter.mpr ⟨mem_powerset.mpr hr.sub,hr,he⟩⟩
  obtain ⟨R,hR,hmin⟩ := F.exists_min_image (fun R => (nb G R x).card) ok
  obtain ⟨hr,he⟩ := (mem_filter.mp hR).2
  have hX : ∀ w ∈ X, ¬G.Adj w x := fun w hw => hmiss w (mem_union_left _ hw)
  have hY : ∀ w ∈ Y, ¬G.Adj x w := fun w hw e => hmiss w (mem_union_right _ hw) e.symm
  let P := nb G R x
  have hp : P.Nonempty := h.nonempty_hit hbad hx hX hr he
  have grow : Y.card < (Y ∪ P).card := by
    obtain ⟨u,hu⟩ := hp
    exact card_lt_card ⟨subset_union_left, fun hh =>
      hY u (hh (mem_union_right _ hu)) (mem_nb.mp hu).2⟩
  refine ⟨Y ∪ P, ⟨⟨R,hr,by rw [contacts_insert, he]⟩,?_,?_,?_,?_⟩,grow⟩
  · intro T ht hs
    rw [contacts_insert] at hs ⊢
    have htY : contacts G X T = Y := by
      apply h.minimal T ht
      intro v hv
      rcases mem_union.mp (hs (mem_union_left _ hv)) with hy|hpv
      · exact hy
      · obtain ⟨_,w,hw,e⟩ := mem_contacts.mp hv
        have hvr : v ∈ Y := he ▸ mem_contacts.mpr ⟨(mem_nb.mp hpv).1,w,hw,e⟩
        exact hvr
    have htP : nb G T x = P := by
      apply eq_of_subset_of_card_le _ (hmin T (mem_filter.mpr
        ⟨mem_powerset.mpr ht.sub,ht,htY⟩))
      intro v hv
      rcases mem_union.mp (hs (mem_union_right _ hv)) with hy|hpv
      · exact (hY v hy (mem_nb.mp hv).2).elim
      exact hpv
    rw [htY, htP]
  · have sub : Z ∪ represented b A Y ⊆ Z ∪ represented b A (Y ∪ P) :=
      union_subset_union (Subset.refl _) (rep_mono b A subset_union_left)
    exact insert_subset (sub hx) (Subset.trans h.inside sub)
  · have := h.counts
    have := card_insert_le x X
    omega
  · right
    rcases h.start with h0|⟨z,hz,hzx⟩
    · have hy0 : Y = ∅ := by rw [← he,h0]; simp [contacts]
      exact ⟨x,by simpa [hy0,represented] using hx,mem_insert_self _ _⟩
    · exact ⟨z,hz,mem_insert_of_mem hzx⟩

/-- Small certificate when the family cannot be augmented from Z. -/
structure Trap (G : SimpleGraph V) (b : V → ι) (A Z X Y : Finset V) : Prop where
  picks : Picks G b Y
  sub : Y ⊆ A
  inside : X ⊆ Z ∪ represented b A Y
  counts : X.card ≤ Y.card
  start : ∃ z ∈ Z, z ∈ X
  dom : ∀ v ∈ Z ∪ represented b A Y, ∃ w ∈ X ∪ Y, G.Adj w v

lemma Trap.pos (h : Trap G b A Z X Y) : 0 < Y.card := by
  obtain ⟨z,_,hz⟩ := h.start
  exact lt_of_lt_of_le (card_pos.mpr ⟨z,hz⟩) h.counts

theorem king (h : IT G b A I) (hz : Z.Nonempty) (hbad : Blocked G b A Z) :
    ∃ X Y, Trap G b A Z X Y := by
  let F := ((Z ∪ A).powerset ×ˢ A.powerset).filter fun p => Frozen G b A Z p.1 p.2
  have mem (X Y) (f : Frozen G b A Z X Y) : (X,Y) ∈ F := by
    have sub : X ⊆ Z ∪ A := Subset.trans f.inside
      (union_subset_union (Subset.refl _) (filter_subset _ _))
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr sub,mem_powerset.mpr f.pick.2⟩,f⟩
  obtain ⟨⟨X,Y⟩,hm,hmax⟩ := F.exists_max_image (fun p => p.2.card)
    ⟨_,mem _ _ (frozen_empty Z h)⟩
  have f : Frozen G b A Z X Y := (mem_filter.mp hm).2
  have hd : ∀ v ∈ Z ∪ represented b A Y, ∃ w ∈ X ∪ Y, G.Adj w v := by
    intro v hv
    by_contra! no
    obtain ⟨T,ft,gt⟩ := f.step hbad hv no
    exact gt.not_ge (hmax _ (mem _ _ ft))
  refine ⟨X,Y,f.pick.1,f.pick.2,f.inside,f.counts,?_,hd⟩
  rcases f.start with h0|h1
  · obtain ⟨z,hz⟩ := hz
    obtain ⟨w,hw,_⟩ := hd z (mem_union_left _ hz)
    obtain ⟨R,_,he⟩ := f.feasible
    simp [← he,h0,contacts] at hw
  exact h1

end HostDegree
