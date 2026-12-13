import HostDegree.Parts

/-! Repeated coverage in a smallest counterexample to the independence bound. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}

/-- Closed adjacency, including equality. -/
def Close (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

lemma Close.symm (h : Close G x y) : Close G y x :=
  h.imp Eq.symm Adj.symm

lemma Close.refl (G : SimpleGraph V) (x : V) : Close G x x := Or.inl rfl

lemma Close.edge (h : Close G x y) (e : x ≠ y) : G.Adj x y := h.resolve_left e

def ball (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (Close G x)

@[simp] lemma mem_ball : y ∈ ball G S x ↔ y ∈ S ∧ Close G x y := mem_filter

lemma ball_sub (G : SimpleGraph V) (S : Finset V) (x : V) : ball G S x ⊆ S :=
  filter_subset _ _

lemma ball_mono (G : SimpleGraph V) (x : V) (h : T ⊆ S) :
    ball G T x ⊆ ball G S x := filter_subset_filter _ h

lemma self_ball (G : SimpleGraph V) (h : x ∈ S) : x ∈ ball G S x :=
  mem_ball.mpr ⟨h,Close.refl _ _⟩

lemma card_ball (G : SimpleGraph V) (h : x ∈ S) :
    (ball G S x).card = deg G S x + 1 := by
  have e : ball G S x = insert x (nb G S x) := by
    ext y
    by_cases he : x = y
    · subst y
      simp [h,Close]
    simp [Close,he,Ne.symm he]
  rw [e,card_insert_of_notMem (by simp),deg]

lemma ball_split (G : SimpleGraph V) (x : V) (h : U ⊆ S) :
    (ball G (S \ U) x).card + (ball G U x).card = (ball G S x).card := by
  have e : ball G (S \ U) x = ball G S x \ ball G U x := by
    ext v
    simp only [mem_ball,mem_sdiff]
    tauto
  rw [e,card_sdiff_add_card_eq_card (ball_mono G x h)]

lemma ball_flip (G : SimpleGraph V) (S I : Finset V) :
    ∑ x ∈ I, (ball G S x).card = ∑ v ∈ S, (ball G I v).card := by
  unfold ball
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro x _
  simp only [show Close G x v ↔ Close G v x from ⟨Close.symm,Close.symm⟩]

def zone (G : SimpleGraph V) (S I : Finset V) : Finset V :=
  I.biUnion (ball G S)

@[simp] lemma mem_zone : y ∈ zone G S I ↔ y ∈ S ∧ ∃ x ∈ I, Close G x y := by
  simp only [zone,mem_biUnion,mem_ball]
  constructor
  · rintro ⟨x,hx,hy,e⟩
    exact ⟨hy,x,hx,e⟩
  · rintro ⟨hy,x,hx,e⟩
    exact ⟨x,hx,hy,e⟩

lemma zone_sub (G : SimpleGraph V) (S I : Finset V) : zone G S I ⊆ S :=
  fun _ hy => (mem_zone.mp hy).1

lemma self_zone (G : SimpleGraph V) (h : I ⊆ S) : I ⊆ zone G S I :=
  fun x hx => mem_zone.mpr ⟨h hx,x,hx,Close.refl _ _⟩

/-- The inequality |S| ≤ M α(G[S]), without naming the maximum. -/
def Quota (G : SimpleGraph V) (S : Finset V) (M : ℕ) : Prop :=
  ∃ I, I ⊆ S ∧ Free G I ∧ S.card ≤ M * I.card

lemma quota_empty (G : SimpleGraph V) (M : ℕ) : Quota G ∅ M :=
  ⟨∅,empty_subset _,free_empty G,by simp⟩

lemma quota_lift (hi : I ⊆ S) (hf : Free G I) (hc : (zone G S I).card ≤ M * I.card)
    (hr : Quota G (S \ zone G S I) M) : Quota G S M := by
  obtain ⟨R,hR,fr,h⟩ := hr
  have hn : ∀ x ∈ I, ∀ y ∈ R, ¬Close G x y := by
    intro x hx y hy e
    obtain ⟨hys,hyz⟩ := mem_sdiff.mp (hR hy)
    exact hyz (mem_zone.mpr ⟨hys,x,hx,e⟩)
  have dis : Disjoint I R := disjoint_left.mpr fun x hx hx' =>
    hn x hx x hx' (Close.refl _ _)
  refine ⟨I ∪ R, union_subset hi (Subset.trans hR sdiff_subset),
    hf.union fr (fun x hx y hy e => hn x hx y hy (Or.inr e)),?_⟩
  rw [card_union_of_disjoint dis,mul_add]
  have := card_sdiff_add_card_eq_card (zone_sub G S I)
  omega

/-- Work only in sets where every nonempty stable set deletes more than
the budget per vertex. This includes the greedy singleton step. -/
def Expands (G : SimpleGraph V) (S : Finset V) (M : ℕ) : Prop :=
  ∀ I, I ⊆ S → Free G I → I.Nonempty → M * I.card < (zone G S I).card

lemma Expands.single (h : Expands G S M) (hx : x ∈ S) : M < (ball G S x).card := by
  have hh := h {x} (singleton_subset_iff.mpr hx)
    (by simp [Free]) (singleton_nonempty _)
  simpa [zone] using hh

theorem quota_of_core (h : ∀ T, T ⊆ S → T.Nonempty → Expands G T M → Quota G T M) :
    Quota G S M := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hS]
      exact quota_empty _ _
    by_cases he : Expands G S M
    · exact h S (Subset.refl _) hS he
    unfold Expands at he
    push Not at he
    obtain ⟨I,hi,hf,hne,hc⟩ := he
    have ss : S \ zone G S I ⊂ S := by
      obtain ⟨x,hx⟩ := hne
      exact ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hi hx))).2 (self_zone G hi hx)⟩
    exact quota_lift hi hf hc (ih _ ss fun T ht => h T (Subset.trans ht ss.1))

lemma quota_greedy (hc : ∀ x ∈ S, (ball G S x).card ≤ M) : Quota G S M := by
  apply quota_of_core
  rintro T ht ⟨x,hx⟩ he
  exact ((he.single hx).not_ge
    ((card_le_card (ball_mono G x ht)).trans (hc x (ht hx)))).elim

lemma excess (he : Expands G S M) (hd : ∀ x ∈ S, (ball G S x).card ≤ M+s)
    (hi : I ⊆ S) (hf : Free G I) (hne : I.Nonempty) (hu : U ⊆ S) :
    ∑ x ∈ I, (ball G U x).card < U.card + s * I.card := by
  have hz : zone G S I ⊆ U ∪ zone G (S \ U) I := by
    intro v hv
    obtain ⟨hvs,x,hx,e⟩ := mem_zone.mp hv
    by_cases h : v ∈ U
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_zone.mpr ⟨mem_sdiff.mpr ⟨hvs,h⟩,x,hx,e⟩)
  have hg : M * I.card < U.card + ∑ x ∈ I, (ball G (S \ U) x).card := by
    exact lt_of_lt_of_le (he _ hi hf hne) ((card_le_card hz).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  have hcap : ∑ x ∈ I, (ball G S x).card ≤ M * I.card + s * I.card := by
    rw [← add_mul, mul_comm]
    simpa only [smul_eq_mul] using sum_le_card_nsmul I (fun x => (ball G S x).card)
      (M+s) (fun x hx => hd x (hi hx))
  have eq : ∑ x ∈ I, (ball G (S \ U) x).card + ∑ x ∈ I, (ball G U x).card =
      ∑ x ∈ I, (ball G S x).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => ball_split G x hu
  omega

def Complete (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, Close G u v

def CliqueCap (G : SimpleGraph V) (S : Finset V) (M : ℕ) : Prop :=
  ∀ A, A ⊆ S → Complete G A → A.card ≤ M

lemma CliqueCap.subset (h : CliqueCap G S M) (ht : T ⊆ S) : CliqueCap G T M :=
  fun A ha => h A (Subset.trans ha ht)

/-- Constraints in a hypothetical minimal counterexample to the integer
version of the Hou–Wang bound. -/
structure Budget (G : SimpleGraph V) (S : Finset V) (M s : ℕ) : Prop where
  scale : 5*s ≤ M+1
  pos : 0 < s
  cap : CliqueCap G S M
  bound : ∀ x ∈ S, (ball G S x).card ≤ M+s
  expands : Expands G S M

lemma Budget.repeat_lt (h : Budget G S M s) (hi : I ⊆ S) (hf : Free G I)
    (hne : I.Nonempty) (hu : U ⊆ S) :
    ∑ x ∈ I, (ball G U x).card < U.card + s * I.card :=
  excess h.expands h.bound hi hf hne hu

lemma Budget.common (h : Budget G S M s) (hx : x ∈ S) (hy : y ∈ S)
    (hne : ¬Close G x y) (hu : U ⊆ S) (hc : ∀ v ∈ U, Close G x v ∧ Close G y v) :
    U.card < 2*s := by
  have ne : x ≠ y := fun e => hne (Or.inl e)
  have nx : x ∉ ({y} : Finset V) := by simpa
  have fr : Free G {x,y} :=
    Free.insert (I := {y}) (by simp [Free]) (by simpa using fun e => hne (Or.inr e))
  have hh := h.repeat_lt (insert_subset hx (singleton_subset_iff.mpr hy))
    fr (insert_nonempty _ _) hu
  have bx : ball G U x = U := filter_true_of_mem (fun v hv => (hc v hv).1)
  have by' : ball G U y = U := filter_true_of_mem (fun v hv => (hc v hv).2)
  rw [sum_insert nx,sum_singleton,bx,by',card_insert_of_notMem nx,card_singleton] at hh
  omega

def roof (G : SimpleGraph V) (S A : Finset V) : Finset V :=
  S.filter fun v => ∀ x ∈ A, Close G v x

@[simp] lemma mem_roof : y ∈ roof G S A ↔ y ∈ S ∧ ∀ x ∈ A, Close G y x := mem_filter

lemma Budget.large (h : Budget G S M s) (ha : M < A.card + s) : 4*s ≤ A.card := by
  have := h.scale
  omega

lemma Budget.roof_bound (h : Budget G S M s) (ha : A ⊆ S) (hl : M < A.card + s) :
    (roof G S A).card ≤ M := by
  apply h.cap _ (filter_subset _ _)
  intro u hu v hv
  obtain ⟨hus,eu⟩ := mem_roof.mp hu
  obtain ⟨hvs,ev⟩ := mem_roof.mp hv
  by_contra no
  have := h.common hus hvs no ha (fun w hw => ⟨eu w hw,ev w hw⟩)
  have := h.large hl
  omega

end HostDegree
