import Labels.Paths

/-!
Local connectivity between prescribed endpoints. The direct edge,
when present, is used only once. Each remaining path has at least
one interior vertex.
-/

open Finset
namespace BondyLocke.Link
variable {α : Type*} [DecidableEq α]
variable {V U L R : Finset α} {E : Finset (α × α)} {a b x y : α} {k q : ℕ}

omit [DecidableEq α] in
theorem Path.append {p : List α} (h : Path E x y p) (hb : Adj E y b) (hf : b ∉ p) :
    Path E x b (p ++ [b]) := by
  induction h with
  | single x =>
    exact Path.step x (Path.single b) hb (by simpa [ne_comm] using hf)
  | step z htail edge fresh ih =>
    rw [List.cons_append]
    refine Path.step z (ih hb (fun hm => hf (List.mem_cons_of_mem _ hm))) edge ?_
    simp only [List.mem_append, List.mem_singleton]
    exact fun h' => h'.elim fresh (fun he => hf (by simp [he]))

def contacts (U : Finset α) (E : Finset (α × α)) (x : α) : Finset α :=
  U.filter fun z => (x, z) ∈ E ∨ (z, x) ∈ E

theorem mem_contacts {z : α} : z ∈ contacts U E x ↔ z ∈ U ∧ Adj E x z :=
  mem_filter

theorem add_right (hl : L ⊆ V \ {a, b})
    (hw : Wall E (contacts (V \ {a, b}) E a) (contacts (V \ {a, b}) E b) L R) :
    Wall E ∅ ∅ L (insert b R) := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · intro x hx hr
    rcases mem_insert.mp hr with rfl | h'
    · exact (mem_sdiff.mp (hl hx)).2 (by simp)
    exact hw.separate _ hx h'
  intro x hx y hy he
  rcases mem_insert.mp hy with rfl | h'
  · exact hw.right x (mem_contacts.mpr ⟨hl hx, he.symm⟩) hx
  exact hw.stop _ hx _ h' he

theorem add_both (hne : a ≠ b) (hn : ¬ Adj E a b)
    (hl : L ⊆ V \ {a, b}) (hr : R ⊆ V \ {a, b})
    (hw : Wall E (contacts (V \ {a, b}) E a) (contacts (V \ {a, b}) E b) L R) :
    Wall E ∅ ∅ (insert a L) (insert b R) := by
  have ht := add_right hl hw
  refine ⟨?_, by simp, by simp, ?_⟩
  · intro z hz hx
    rcases mem_insert.mp hz with rfl | h'
    · have hm := (mem_insert.mp hx).resolve_left hne
      exact (mem_sdiff.mp (hr hm)).2 (by simp)
    exact ht.separate z h' hx
  intro z hz y hy he
  rcases mem_insert.mp hz with rfl | h'
  · rcases mem_insert.mp hy with rfl | h''
    · exact hn he
    exact hw.left y (mem_contacts.mpr ⟨hr h'', he⟩) h''
  exact ht.stop _ h' _ hy he

theorem smaller_gap (h : Connected V E k) (hb : b ∈ V)
    (hl : L ⊆ V \ {a, b}) (hr : R ⊆ V \ {a, b}) (hne : L.Nonempty)
    (hw : Wall E (contacts (V \ {a, b}) E a) (contacts (V \ {a, b}) E b) L R) :
    k ≤ ((V \ {a, b}) \ (L ∪ R)).card + 1 := by
  have hh := h.bound (hl.trans sdiff_subset)
    (insert_subset hb (hr.trans sdiff_subset)) hne (insert_nonempty b R)
    (add_right hl hw)
  have hsub : V \ (L ∪ insert b R) ⊆ insert a ((V \ {a, b}) \ (L ∪ R)) := by
    intro z hz
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hz ⊢
    grind
  exact hh.trans ((card_le_card hsub).trans (card_insert_le _ _))

theorem Connected.inside (h : Connected V E k) (ha : a ∈ V) (hb : b ∈ V)
    (hne : a ≠ b) (hq : q ≤ k) (hadj : Adj E a b → q + 1 ≤ k) :
    Linkage (V \ {a, b}) E (contacts (V \ {a, b}) E a)
      (contacts (V \ {a, b}) E b) q := by
  apply menger
  intro L R hl hr hw
  by_cases he : Adj E a b
  · have hq' := hadj he
    by_cases hL : L.Nonempty
    · have := smaller_gap h hb hl hr hL hw
      omega
    by_cases hR : R.Nonempty
    · have hi := smaller_gap h ha (a := b) (L := R) (R := L)
        (by rwa [pair_comm]) (by rwa [pair_comm]) hR (by rw [pair_comm]; exact hw.symm)
      rw [pair_comm b a, union_comm] at hi
      omega
    have hlarge := h.1
    have hsize : ({a, b} : Finset α).card ≤ 2 := by
      simpa using card_insert_le a ({b} : Finset α)
    have hsub : ({a, b} : Finset α) ⊆ V := insert_subset ha (singleton_subset_iff.mpr hb)
    have hc := card_sdiff_add_card_eq_card hsub
    rw [not_nonempty_iff_eq_empty.mp hL, not_nonempty_iff_eq_empty.mp hR,
      union_empty, sdiff_empty]
    omega
  have ht := h.bound (insert_subset ha (hl.trans sdiff_subset))
    (insert_subset hb (hr.trans sdiff_subset)) (insert_nonempty a L)
    (insert_nonempty b R) (add_both hne he hl hr hw)
  apply hq.trans
  apply ht.trans
  apply card_le_card
  intro z hz
  simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hz ⊢
  grind

def Internal (V : Finset α) (E : Finset (α × α)) (a b : α) (k : ℕ) : Prop :=
  ∃ (I : Finset α) (P : α → List α), I.card = k ∧
    (∀ i ∈ I, Path E a b (a :: (P i ++ [b])) ∧ ∀ z ∈ P i, z ∈ V \ {a, b}) ∧
    (∀ i ∈ I, ∀ j ∈ I, ∀ z ∈ P i, z ∈ P j → i = j) ∧
    ∀ i ∈ I, ∀ j ∈ I, P i = P j → i = j

theorem LinkedEndpoints (h : Connected V E k) (ha : a ∈ V) (hb : b ∈ V)
    (hne : a ≠ b) (hk : 0 < k) : Internal V E a b k := by
  classical
  let q := if Adj E a b then k - 1 else k
  have hq : q ≤ k := by unfold q; split <;> omega
  have he : Adj E a b → q + 1 ≤ k := fun he => by simp [q, he]; omega
  obtain ⟨I, P, hI, hp, hs⟩ := h.inside ha hb hne hq he
  have hn : ∀ i ∈ I, ∃ z, z ∈ P i := by
    intro i hi
    obtain ⟨x, _, _, _, hpath⟩ := (hp i hi).1
    exact ⟨x, hpath.first⟩
  have ok : ∀ i ∈ I, Path E a b (a :: (P i ++ [b])) ∧ ∀ z ∈ P i, z ∈ V \ {a, b} := by
    intro i hi
    obtain ⟨⟨x, hx, y, hy, hpath⟩, _, hm⟩ := hp i hi
    have ha' : a ∉ P i := fun h' => (mem_sdiff.mp (hm _ h')).2 (by simp)
    have hb' : b ∉ P i := fun h' => (mem_sdiff.mp (hm _ h')).2 (by simp)
    exact ⟨Path.step a (hpath.append (mem_contacts.mp hy).2.symm hb')
      (mem_contacts.mp hx).2 (by simp [ha', hne]), hm⟩
  have hd : ∀ i ∈ I, ∀ j ∈ I, P i = P j → i = j := by
    intro i hi j hj h'
    obtain ⟨z, hz⟩ := hn i hi
    exact hs i hi j hj z hz (h' ▸ hz)
  by_cases edge : Adj E a b
  · have hex : ∃ c ∈ V, c ∉ I := by
      by_contra! hc
      have hv := card_le_card (show V ⊆ I from fun {x} hx => hc x hx)
      have := h.1
      omega
    obtain ⟨c, _, hc⟩ := hex
    let F := fun i => if i = c then [] else P i
    have cf : ∀ i ∈ I, F i = P i := fun i hi => if_neg (fun (e : i = c) => hc (e ▸ hi))
    have hfc : F c = [] := by simp [F]
    refine ⟨insert c I, F, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hc, hI]
      simp [q, edge]
      omega
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [hfc]
        exact ⟨Path.step a (Path.single b) edge (by simpa), by simp⟩
      rw [cf i hi]
      exact ok i hi
    · intro i hi j hj z hz hz'
      rcases mem_insert.mp hi with rfl | hi
      · simp [hfc] at hz
      rcases mem_insert.mp hj with rfl | hj
      · simp [hfc] at hz'
      rw [cf i hi] at hz
      rw [cf j hj] at hz'
      exact hs i hi j hj z hz hz'
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hmi <;> rcases mem_insert.mp hj with rfl | hmj
    · rfl
    · obtain ⟨z, hz⟩ := hn _ hmj
      rw [hfc, cf _ hmj] at hij
      simp [← hij] at hz
    · obtain ⟨z, hz⟩ := hn _ hmi
      rw [hfc, cf _ hmi] at hij
      simp [hij] at hz
    rw [cf _ hmi, cf _ hmj] at hij
    exact hd _ hmi _ hmj hij
  exact ⟨I, P, by simpa [q, edge] using hI, ok, hs, hd⟩

end BondyLocke.Link
