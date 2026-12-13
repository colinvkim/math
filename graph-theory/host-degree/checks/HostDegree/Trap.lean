import HostDegree.Groups

/-! Counting every vertex in a blocked subfamily of reduced parts. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {b : V → V} {v : V}

/-- Remove internal edges in T but keep every edge incident to an outside vertex. -/
def trim (G : SimpleGraph V) (b : V → V) (T : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ T → y ∈ T → b x ≠ b y)
  symm := fun _ _ h => ⟨h.1.symm,fun hy hx => Ne.symm (h.2 hx hy)⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma trim_across (hx : x ∈ T) (hy : y ∈ T) (h : (trim G b T).Adj x y) :
    (across G b).Adj x y := ⟨h.1,h.2 hx hy⟩

lemma Picks.untrim (h : Picks (trim G b T) b I) : Picks G b I := by
  refine ⟨?_,h.inj⟩
  intro x hx y hy e
  exact h.free x hx y hy ⟨e,fun _ _ he => e.ne (h.inj hx hy he)⟩

def safe (G : SimpleGraph V) (T : Finset V) (z : V) : Finset V :=
  T.filter fun x => ¬Close G z x

@[simp] lemma mem_safe : x ∈ safe G T z ↔ x ∈ T ∧ ¬Close G z x := mem_filter

lemma safe_sub (G : SimpleGraph V) (T : Finset V) (z : V) : safe G T z ⊆ T :=
  filter_subset _ _

def Avoid (G : SimpleGraph V) (b : V → V) (T : Finset V) (z : V) (I : Finset V) : Prop :=
  IT G b T I ∧ ∀ x ∈ I, ¬Close G z x

lemma Avoid.reduce (h : Avoid G b T z I) : IT (trim G b T) b (safe G T z) I := by
  obtain ⟨ht,hn⟩ := h
  exact ⟨⟨fun x hx y hy e => ht.free x hx y hy e.1,ht.inj⟩,
    fun x hx => mem_safe.mpr ⟨ht.sub hx,hn x hx⟩,
    fun x hx => ht.covers x (mem_safe.mp hx).1⟩

lemma restore_safe (hz : Clear G b T z) (hi : IT (trim G b T) b (safe G T z) I) :
    Avoid G b T z I := by
  refine ⟨⟨hi.toPicks.untrim,Subset.trans hi.sub (safe_sub _ _ _),?_⟩,
    fun x hx => (mem_safe.mp (hi.sub hx)).2⟩
  intro x hx
  obtain ⟨u,hu,eu,hn⟩ := hz x hx
  obtain ⟨w,hw,ew⟩ := hi.covers u (mem_safe.mpr ⟨hu,hn⟩)
  exact ⟨w,hw,ew.trans eu⟩

def fan (G : SimpleGraph V) (U I : Finset V) : Finset V := I.biUnion (nb G U)

lemma fan_size (G : SimpleGraph V) (U I : Finset V) :
    (fan G U I).card ≤ ∑ x ∈ I, deg G U x := card_biUnion_le

lemma Trap.rest (h : Trap (trim G b T) b (safe G T z) {v} X Y) : X.erase v ⊆ T := by
  intro x hx
  obtain ⟨ne,hx'⟩ := mem_erase.mp hx
  rcases mem_union.mp (h.inside hx') with he|he
  · exact (ne (mem_singleton.mp he)).elim
  exact (mem_safe.mp (mem_represented.mp he).1).1

/-- The two external ball terms and the two sets of cross edges cover U. -/
lemma Trap.cover (h : Trap (trim G b T) b (safe G T z) {v} X Y)
    (hu : U = represented b T Y) :
    U.card ≤ (ball G U z).card + (∑ y ∈ Y, deg (across G b) U y) +
      (ball G U v).card + ∑ x ∈ X.erase v, deg (across G b) U x := by
  let H := across G b
  let W := X.erase v
  have sub : U ⊆ ball G U z ∪ fan H U Y ∪ ball G U v ∪ fan H U W := by
    intro u huu
    have ht := huu
    rw [hu] at ht
    obtain ⟨hut,hy⟩ := mem_represented.mp ht
    by_cases ez : Close G z u
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_ball.mpr ⟨huu,ez⟩)))
    have hsafe := mem_safe.mpr ⟨hut,ez⟩
    obtain ⟨w,hw,e⟩ := h.dom u (mem_union_right _ (mem_represented.mpr ⟨hsafe,hy⟩))
    rcases mem_union.mp hw with hwX|hwY
    · by_cases eq : w = v
      · subst w
        exact mem_union_left _ (mem_union_right _ (mem_ball.mpr ⟨huu,Or.inr e.1⟩))
      have hwW := mem_erase.mpr ⟨eq,hwX⟩
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨w,hwW,mem_nb.mpr ⟨huu,trim_across (h.rest hwW) hut e⟩⟩)
    · have hwt := (mem_safe.mp (h.sub hwY)).1
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨w,hwY,mem_nb.mpr ⟨huu,trim_across hwt hut e⟩⟩)))
  have cub (A B C D : Finset V) :
      (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    have := card_union_le (A ∪ B ∪ C) D
    omega
  exact (card_le_card sub).trans ((cub _ _ _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (fan_size H U Y) _) _)
      (fan_size H U W)))

/-- This is the only bound on the extra vertex needed for augmentation. -/
def Cheap (G : SimpleGraph V) (b : V → V) (T : Finset V) (s : ℕ) (v : V) : Prop :=
  ∀ Y, Y ⊆ T → Picks G b Y → 0 < Y.card →
    (ball G (represented b T Y) v).card ≤ s * (Y.card+1)

lemma no_trap (h : Groups G S M s b T) (c : Budget G S M s)
    (hz : z ∈ S) (hv : Cheap G b T s v)
    (a : Trap (trim G b T) b (safe G T z) {v} X Y) : False := by
  let U := represented b T Y
  have hut : U ⊆ T := rep_sub _ _ _
  have hyt : Y ⊆ T := Subset.trans a.sub (safe_sub _ _ _)
  have hp := a.picks.untrim
  have lo : 4*s * Y.card ≤ U.card := group_card h c hyt hp
  have zc := contact_cost h c hyt hp.free hz
    (fun y hy => (mem_safe.mp (a.sub hy)).2) hut (fun w hw => (mem_represented.mp hw).2)
  have vc : (ball G U v).card ≤ s*(Y.card + 1) := hv Y hyt hp a.pos
  have cv := a.cover (U := U) rfl
  have xc : ∑ x ∈ X.erase v, deg (across G b) U x ≤ 2*s * (X.erase v).card := by
    rw [mul_comm]
    simpa only [smul_eq_mul] using sum_le_card_nsmul (X.erase v) (deg (across G b) U)
      (2*s) (fun x hx => (h.cross c (a.rest hx) hut).le)
  obtain ⟨w,hw,hx⟩ := a.start
  have hvx : v ∈ X := mem_singleton.mp hw ▸ hx
  have cnt : (X.erase v).card+1 ≤ Y.card := by
    rw [card_erase_add_one hvx]
    exact a.counts
  have ss := Nat.mul_le_mul_left (2*s) cnt
  have ar : s * (Y.card + 1) + s * (Y.card + 1) + 2*s * (X.erase v).card ≤
      4*s * Y.card := by linarith
  omega

lemma augment (h : Groups G S M s b T) (c : Budget G S M s)
    (hz : z ∈ S) (hclear : Clear G b T z) (hi : Avoid G b T z I)
    (hv : Cheap G b T s v) (out : v ∉ T) :
    ∃ R, Avoid G b T z R ∧ ∀ y ∈ R, ¬Close G v y := by
  by_contra! bad
  have hb : Blocked (trim G b T) b (safe G T z) {v} := by
    intro R hr w hw
    obtain rfl := mem_singleton.mp hw
    have a := restore_safe hclear hr
    obtain ⟨y,hy,he⟩ := bad R a
    exact ⟨y,hy,he.edge (by intro e; exact out (e.symm ▸ a.1.sub hy)),
      fun hw _ => (out hw).elim⟩
  obtain ⟨X,Y,t⟩ := king hi.reduce (singleton_nonempty _) hb
  exact no_trap h c hz hv t

/-- Extension over successive parts, avoiding one vertex. -/
theorem avoid_one (h : Groups G S M s b T) (c : Budget G S M s)
    (hz : z ∈ S) (ha : Clear G b T z) : ∃ I, Avoid G b T z I := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,⟨picks_empty G b,Subset.refl _,by simp⟩,by simp⟩
    obtain ⟨u,hu⟩ := hn
    obtain ⟨v,hv,_,ev⟩ := ha u hu
    let W := T.filter fun x => b x ≠ b v
    have hw : W ⊆ T := filter_subset _ _
    have out : v ∉ W := by simp [W]
    have full : ∀ x ∈ W, ∀ y ∈ T, b y = b x → y ∈ W := by
      intro x hx y hy e
      exact mem_filter.mpr ⟨hy,fun e' => (mem_filter.mp hx).2 (e.symm.trans e')⟩
    have gw := h.restrict hw full
    have aw := ha.restrict hw full
    obtain ⟨I,hi⟩ := ih W ⟨hw,fun hs => out (hs hv)⟩ gw aw
    have cheap : Cheap G b W s v := by
      intro Y _ _ hy
      have ht := Subset.trans (rep_sub b W Y) hw
      have bound := h.outside c hv ht (fun y he =>
        Ne.symm (mem_filter.mp ((rep_sub b W Y) he)).2)
      exact bound.le.trans (by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega))
    obtain ⟨R,⟨hr,hrz⟩,hrv⟩ := augment gw c hz aw hi cheap out
    have pr := hr.toPicks.insert (x := v) (fun y hy e => hrv y hy (Or.inr e))
      (fun y hy => Ne.symm (mem_filter.mp (hr.sub hy)).2)
    refine ⟨insert v R, ⟨pr,insert_subset hv (Subset.trans hr.sub hw),?_⟩,?_⟩
    · intro x hx
      by_cases e : b x = b v
      · exact ⟨v,mem_insert_self _ _,e.symm⟩
      obtain ⟨y,hy,he⟩ := hr.covers x (mem_filter.mpr ⟨hx,e⟩)
      exact ⟨y,mem_insert_of_mem hy,he⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx'
      · exact ev
      exact hrz x hx'

/-- A separate transversal, not necessarily the same one as in the trap,
bounds the second outside vertex's contacts. -/
lemma clear_cheap (h : Groups G S M s b T) (c : Budget G S M s)
    (hv : v ∈ S) (ha : Clear G b T v) : Cheap G b T s v := by
  intro Y hy hp _
  let U := represented b T Y
  have hu : U ⊆ T := rep_sub _ _ _
  have gu := h.restrict hu (full_rep b T Y)
  obtain ⟨R,hr,he⟩ := avoid_one gu c hv (ha.restrict hu (full_rep b T Y))
  have eq : R.card = Y.card := by rw [hr.card,image_rep hy,card_image_iff.mpr hp.inj]
  have ec := contact_cost gu c hr.sub hr.free hv he (Subset.refl U) hr.covers
  rw [eq] at ec
  exact le_trans (Nat.le_add_right _ _) ec.le

theorem avoid_two (h : Groups G S M s b T) (c : Budget G S M s)
    (hz : z ∈ S) (az : Clear G b T z) (hv : v ∈ S) (av : Clear G b T v) :
    ∃ R, Avoid G b T z R ∧ ∀ y ∈ R, ¬Close G v y := by
  obtain ⟨I,hi⟩ := avoid_one h c hz az
  exact augment h c hz az hi (clear_cheap h c hv av) (av.out h)

end HostDegree
