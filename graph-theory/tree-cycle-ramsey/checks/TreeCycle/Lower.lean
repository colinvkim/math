import TreeCycle.Tree
import TreeCycle.Circuit

/-! Two extremal colorings. All images are injective, adjacency-preserving
copies, with no condition on nonedges. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {U : Type} {T : SimpleGraph U} {m k : ℕ}

/-- Kₖ forces a red T or a blue m-cycle in every coloring, with G blue. -/
def Forces (T : SimpleGraph U) (m k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin k), T.IsContained Gᶜ ∨ HasCycle G m

/-- The complete bipartite graph between A and its complement. -/
def across (A : Finset V) : SimpleGraph V where
  Adj x y := x ∈ A ↔ y ∉ A
  symm := by intro x y h; tauto
  loopless := ⟨by intro x; tauto⟩

private lemma same_side {A : Finset V} {x y : V} (h : (across A)ᶜ.Adj x y) :
    x ∈ A ↔ y ∈ A := by
  have hn := ((across A).compl_adj _ _).mp h |>.2
  change ¬(x ∈ A ↔ y ∉ A) at hn
  tauto

private lemma even_across (A : Finset V) {x y : V} (p : (across A).Walk x y) :
    Even p.length ↔ (x ∈ A ↔ y ∈ A) := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    change x ∈ A ↔ y ∉ A at h
    rw [Walk.length_cons,Nat.even_add_one,ih]
    tauto

lemma no_odd_across (A : Finset V) (ho : Odd m) : ¬HasCycle (across A) m := by
  rintro ⟨x,p,_,rfl⟩
  exact Nat.not_even_iff_odd.mpr ho ((even_across A p).mpr Iff.rfl)

private lemma invariant (ht : T.Connected) (P : U → Prop)
    (he : ∀ ⦃x y⦄, T.Adj x y → (P x ↔ P y)) (x y) : P x ↔ P y := by
  apply (ht.preconnected x y).elim
  intro p
  induction p with
  | nil => rfl
  | cons h _ ih => exact (he h).trans ih

variable [Fintype V] [DecidableEq V] {A : Finset V}

private lemma no_long_within (ha : A.card < m) (hb : Aᶜ.card < m) :
    ¬HasCycle (across A)ᶜ m := by
  rintro ⟨v,p,hp,rfl⟩
  obtain ⟨C,hc,hl⟩ := of_walk p hp
  have hne : C ≠ [] := by intro he; have := hc.three; simp [he] at this
  let x := C.head hne
  let P (u : V) := x ∈ A ↔ u ∈ A
  have hall : ∀ u ∈ C, P u := by
    apply UnsolvedMath.LongCycle.all_of_chain_imp
    · exact hc.chain.imp fun _ _ h h₁ => h₁.trans (same_side h)
    · intro u hu
      rw [List.head?_eq_some_head hne] at hu
      have eq : x = u := by simpa [x] using hu
      exact eq ▸ (show P x from Iff.rfl)
  have he := hc.card.trans hl
  by_cases hx : x ∈ A
  · have sub : C.toFinset ⊆ A :=
      fun u hu => (hall u (List.mem_toFinset.mp hu)).mp hx
    have := card_le_card sub
    omega
  · have sub : C.toFinset ⊆ Aᶜ :=
      fun u hu => mem_compl.mpr fun h => hx ((hall u (List.mem_toFinset.mp hu)).mpr h)
    have := card_le_card sub
    omega

variable [Fintype U]

private lemma no_connected_within (ht : T.Connected) (ha : A.card < Fintype.card U)
    (hb : Aᶜ.card < Fintype.card U) : ¬T.IsContained (across A)ᶜ := by
  rintro ⟨f⟩
  obtain ⟨x⟩ := ht.nonempty
  have hall := invariant ht (fun x => f x ∈ A)
    (fun _ _ h => same_side (f.toHom.map_rel h)) x
  by_cases hx : f x ∈ A
  · have sub : univ.image f ⊆ A := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact (hall u).mp hx
    have hh := card_le_card sub
    rw [card_image_of_injective _ (show Function.Injective f from f.injective'),card_univ] at hh
    omega
  · have sub : univ.image f ⊆ Aᶜ := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact mem_compl.mpr fun e => hx ((hall u).mpr e)
    have hh := card_le_card sub
    rw [card_image_of_injective _ (show Function.Injective f from f.injective'),card_univ] at hh
    omega

omit [Fintype V] in
private lemma no_tree_across [DecidableEq U] {X : Finset U} (ht : T.IsTree)
    (hs : Side T X) (ha : A.card < X.card) (hb : A.card < Xᶜ.card) :
    ¬T.IsContained (across A) := by
  rintro ⟨f⟩
  obtain ⟨x⟩ := ht.isConnected.nonempty
  have hall : ∀ y, (x ∈ X ↔ f x ∈ A) ↔ (y ∈ X ↔ f y ∈ A) := by
    apply invariant ht.isConnected (fun y => y ∈ X ↔ f y ∈ A)
    intro u v h
    have h₁ := hs h
    have h₂ : f u ∈ A ↔ f v ∉ A := f.toHom.map_rel h
    tauto
  by_cases hx : x ∈ X ↔ f x ∈ A
  · have sub : X.image f ⊆ A := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact ((hall u).mp hx).mp hu
    have hh := card_le_card sub
    rw [card_image_of_injective _ (show Function.Injective f from f.injective')] at hh
    omega
  · have sub : Xᶜ.image f ⊆ A := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      have hn := mem_compl.mp hu
      have hh := (hall u).not.mp hx
      tauto
    have hh := card_le_card sub
    rw [card_image_of_injective _ (show Function.Injective f from f.injective')] at hh
    omega

private lemma split_order {s t : ℕ} (h : k ≤ s + t) :
    ∃ A : Finset (Fin k), A.card ≤ s ∧ Aᶜ.card ≤ t := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show min k s ≤ (univ : Finset (Fin k)).card by simp)
  have hc := card_compl_add_card A
  rw [Fintype.card_fin] at hc
  exact ⟨A,by omega,by omega⟩

/-- Two red cliques with every edge between them blue. -/
lemma lower_odd (ht : T.IsTree) (ho : Odd m) (hf : Forces T m k) :
    2 * Fintype.card U - 1 ≤ k := by
  by_contra! hh
  obtain ⟨A,ha,hb⟩ := split_order (k := k) (s := Fintype.card U-1)
    (t := Fintype.card U-1) (by omega)
  exact (hf (across A)).elim
    (no_connected_within ht.isConnected (by omega) (by omega)) (no_odd_across A ho)

/-- Two blue cliques of order less than m. An empty small clique is permitted. -/
private lemma two_blue_cliques [DecidableEq U] {X : Finset U}
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card U) (hs : Side T X)
    (hx : X.card ≤ Xᶜ.card) (hm : X.card ≤ m)
    (P : SimpleGraph (Fin k) → Prop)
    (avoid : ∀ A : Finset (Fin k), A.card < m → Aᶜ.card < m → ¬P (across A)ᶜ)
    (hf : ∀ G, T.IsContained Gᶜ ∨ P G) :
    m + X.card - 1 ≤ k := by
  by_contra! hh
  have hp := hs.pos ht hn
  obtain ⟨A,ha,hb⟩ := split_order (k := k) (s := X.card-1) (t := m-1) (by omega)
  have h := hf (across A)ᶜ
  rw [compl_compl] at h
  exact h.elim (no_tree_across ht hs (by omega) (by omega)) (avoid A (by omega) (by omega))

lemma lower_long [DecidableEq U] {X : Finset U}
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card U) (hs : Side T X)
    (hx : X.card ≤ Xᶜ.card) (hm : X.card ≤ m) (hf : Forces T m k) :
    m + X.card - 1 ≤ k :=
  two_blue_cliques ht hn hs hx hm (fun G => HasCycle G m) (fun _ => no_long_within) hf

/-- Burr's lower bound for any connected m-vertex graph against a tree. -/
lemma lower_connected [DecidableEq U] {X : Finset U} {H : SimpleGraph (Fin m)}
    (ht : T.IsTree) (hn : 2 ≤ Fintype.card U) (hs : Side T X)
    (hx : X.card ≤ Xᶜ.card) (hm : X.card ≤ m) (hc : H.Connected)
    (hf : ∀ G : SimpleGraph (Fin k), T.IsContained Gᶜ ∨ H.IsContained G) :
    m + X.card - 1 ≤ k := by
  refine two_blue_cliques ht hn hs hx hm (fun G => H.IsContained G) ?_ hf
  intro A ha hb
  exact no_connected_within hc (by simpa) (by simpa)

end TreeCycle
