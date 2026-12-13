import Labels.Menger

/-! From a cut formulation of Menger to actual lists of distinct vertices. -/

open Finset
namespace BondyLocke.Link
variable {α : Type*} [DecidableEq α]

/-- A simple path listed from x to y. Singletons are allowed. -/
inductive Path (E : Finset (α × α)) : α → α → List α → Prop
  | single (x : α) : Path E x x [x]
  | step {x y : α} {p : List α} (z : α)
      (tail : Path E x y p) (edge : Adj E z x) (fresh : z ∉ p) :
      Path E z y (z :: p)

variable {E : Finset (α × α)} {V W A B L R : Finset α} {x y : α}
  {p : List α} {k : ℕ}

omit [DecidableEq α] in
theorem Path.first (h : Path E x y p) : x ∈ p := by cases h <;> simp

omit [DecidableEq α] in
theorem Path.last (h : Path E x y p) : y ∈ p := by
  induction h with
  | single => simp
  | step _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

omit [DecidableEq α] in
theorem Path.simple (h : Path E x y p) : p.Nodup := by
  induction h with
  | single => simp
  | step _ _ _ hnew ih => exact List.nodup_cons.mpr ⟨hnew, ih⟩

omit [DecidableEq α] in
theorem Path.tail_from (h : Path E x y p) {z : α} (hz : z ∈ p) :
    ∃ q, Path E z y q ∧ ∀ u ∈ q, u ∈ p := by
  induction h with
  | single i =>
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨[z], Path.single z, fun _ hu => hu⟩
  | step i htail hedge hnew ih =>
    rcases List.mem_cons.mp hz with rfl | h'
    · exact ⟨_, Path.step _ htail hedge hnew, fun _ hu => hu⟩
    obtain ⟨q, hq, hm⟩ := ih h'
    exact ⟨q, hq, fun u hu => List.mem_cons_of_mem _ (hm u hu)⟩

def Reaches (E : Finset (α × α)) (W B : Finset α) (x : α) : Prop :=
  ∃ y ∈ B, ∃ p, Path E x y p ∧ ∀ z ∈ p, z ∈ W

omit [DecidableEq α] in
theorem Reaches.extend (h : Reaches E W B y) (hx : x ∈ W) (he : Adj E x y) :
    Reaches E W B x := by
  classical
  obtain ⟨z, hz, p, hp, hw⟩ := h
  by_cases hm : x ∈ p
  · obtain ⟨q, hq, hs⟩ := hp.tail_from hm
    exact ⟨z, hz, q, hq, fun u hu => hw _ (hs u hu)⟩
  refine ⟨z, hz, _, Path.step x hp he hm, ?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hx
  exact hw _ hu

theorem Route.simple (h : Route E A B W) :
    ∃ p, (∃ x ∈ A, ∃ y ∈ B, Path E x y p) ∧ ∀ z ∈ p, z ∈ W := by
  classical
  let R := W.filter (Reaches E W B)
  have ht : ∃ x ∈ A, x ∈ R := by
    by_contra! hn
    apply h (W \ R) R
    · intro z hz
      by_cases hz' : z ∈ R
      · exact mem_union_right _ hz'
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz, hz'⟩)
    refine ⟨fun _ hm => (mem_sdiff.mp hm).2, hn, ?_, ?_⟩
    · intro z hz hm
      obtain ⟨hw, hno⟩ := mem_sdiff.mp hm
      exact hno (mem_filter.mpr ⟨hw, z, hz, [z], Path.single z, by simpa⟩)
    intro z hz t ht he
    obtain ⟨hw, hno⟩ := mem_sdiff.mp hz
    exact hno (mem_filter.mpr ⟨hw, ((mem_filter.mp ht).2).extend hw he⟩)
  obtain ⟨x, hx, hr⟩ := ht
  obtain ⟨y, hy, p, hp, hw⟩ := (mem_filter.mp hr).2
  exact ⟨p, ⟨x, hx, y, hy, hp⟩, hw⟩

/-- A collection of k vertex-disjoint paths in V, joining A to B. -/
def Linkage (V : Finset α) (E : Finset (α × α)) (A B : Finset α) (k : ℕ) : Prop :=
  ∃ (I : Finset α) (P : α → List α), I.card = k ∧
    (∀ i ∈ I, (∃ x ∈ A, ∃ y ∈ B, Path E x y (P i)) ∧
      (P i).Nodup ∧ ∀ z ∈ P i, z ∈ V) ∧
    ∀ i ∈ I, ∀ j ∈ I, ∀ z ∈ P i, z ∈ P j → i = j

theorem menger (h : Required V E A B k) : Linkage V E A B k := by
  obtain ⟨I, T, hi, ht, hw⟩ := menger_cut h
  have hp := fun i (h' : i ∈ I) => (hw i h').2.simple
  choose! P hP hmem using hp
  refine ⟨I, P, hi, ?_, ?_⟩
  · intro i h'
    refine ⟨hP i h', ?_, fun z hz => (hw i h').1 (hmem i h' z hz)⟩
    obtain ⟨_, _, _, _, hpath⟩ := hP i h'
    exact hpath.simple
  intro i ih j jh z hz hz'
  exact ht i ih j jh z (hmem i ih z hz) (hmem j jh z hz')

/-- Ordinary vertex connectivity, using paths after deletion of vertices. -/
def Connected (V : Finset α) (E : Finset (α × α)) (k : ℕ) : Prop :=
  k < V.card ∧ ∀ Z ⊆ V, Z.card < k → ∀ x ∈ V \ Z, ∀ y ∈ V \ Z,
    ∃ p, Path E x y p ∧ ∀ z ∈ p, z ∈ V \ Z

theorem Path.cross (h : Path E x y p) (hw : Wall E A B L R)
    (hx : x ∈ L) (hy : y ∈ R) (hc : ∀ z ∈ p, z ∈ L ∪ R) : False := by
  induction h with
  | single x => exact hw.separate _ hx hy
  | step z htail edge _ ih =>
    have hco := fun t (ht : t ∈ _) => hc t (List.mem_cons_of_mem z ht)
    rcases mem_union.mp (hco _ htail.first) with hl | hr
    · exact ih hl hy hco
    exact hw.stop z hx _ hr edge

theorem Connected.bound (h : Connected V E k) (hL : L ⊆ V) (hR : R ⊆ V)
    (h1 : L.Nonempty) (h2 : R.Nonempty) (hw : Wall E A B L R) :
    k ≤ (V \ (L ∪ R)).card := by
  by_contra! hsmall
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  have ha : x ∈ V \ (V \ (L ∪ R)) :=
    mem_sdiff.mpr ⟨hL hx, fun hm => (mem_sdiff.mp hm).2 (mem_union_left _ hx)⟩
  have hb : y ∈ V \ (V \ (L ∪ R)) :=
    mem_sdiff.mpr ⟨hR hy, fun hm => (mem_sdiff.mp hm).2 (mem_union_right _ hy)⟩
  obtain ⟨p, hp, hmem⟩ := h.2 _ sdiff_subset hsmall x ha y hb
  apply hp.cross hw hx hy
  intro z hz
  obtain ⟨hv, hm⟩ := mem_sdiff.mp (hmem z hz)
  by_contra hs
  exact hm (mem_sdiff.mpr ⟨hv, hs⟩)

/-- In a k-connected graph, q disjoint links between two sets of size
at least q remain after deleting at most k-q vertices outside those sets. -/
theorem Connected.link {q : ℕ} {Z : Finset α} (h : Connected V E k)
    (ha : A ⊆ V \ Z) (hb : B ⊆ V \ Z) (hs : q + Z.card ≤ k)
    (hA : q ≤ A.card) (hB : q ≤ B.card) : Linkage (V \ Z) E A B q := by
  apply menger
  intro L R hl hr hw
  by_cases l : L.Nonempty
  · by_cases r : R.Nonempty
    · have hm := h.bound (hl.trans sdiff_subset) (hr.trans sdiff_subset) l r hw
      have hs' : V \ (L ∪ R) ⊆ Z ∪ ((V \ Z) \ (L ∪ R)) := by
        intro z hz
        obtain ⟨hv, hno⟩ := mem_sdiff.mp hz
        by_cases hz' : z ∈ Z
        · exact mem_union_left _ hz'
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv, hz'⟩, hno⟩)
      have := hm.trans ((card_le_card hs').trans (card_union_le _ _))
      omega
    apply hB.trans
    apply card_le_card
    intro z hz
    exact mem_sdiff.mpr ⟨hb hz, fun h' =>
      (mem_union.mp h').elim (hw.right z hz) (fun hr' => r ⟨z, hr'⟩)⟩
  apply hA.trans
  apply card_le_card
  intro z hz
  exact mem_sdiff.mpr ⟨ha hz, fun h' =>
    (mem_union.mp h').elim (fun hl' => l ⟨z, hl'⟩) (hw.left z hz)⟩

end BondyLocke.Link
