import TreeCycle.Base

/-! The two leaf sets and the complement criterion. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

variable {V : Type} {G : SimpleGraph V} {x y : V} {n p : ℕ}

/-- A center with n distinct leaves, allowing extra edges. -/
def Star (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ x : V, ∃ S : Finset V, S.card = n ∧ ∀ y ∈ S, G.Adj x y

/-- Two adjacent centers of degree n in the chosen subgraph. -/
def Bistar (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ x y : V, G.Adj x y ∧ ∃ S T : Finset V,
    S.card = n-1 ∧ T.card = n-1 ∧ Disjoint S T ∧
    (∀ z ∈ S, z ≠ y ∧ G.Adj x z) ∧ (∀ z ∈ T, z ≠ x ∧ G.Adj y z)

/-- G is blue and its complement red. -/
def Forces (p n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = p →
    ∀ G : SimpleGraph V, Star G n ∨ Bistar Gᶜ n

theorem Forces.mono {q : ℕ} (h : Forces p n) (le : p ≤ q) : Forces q n := by
  intro W _ hw H
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin p) (β := W) (by rw [Fintype.card_fin, hw]; exact le)
  rcases h (Fin p) (Fintype.card_fin p) (H.comap f) with
    ⟨v,S,hs,ns⟩ | ⟨v,w,e,S,T,hs,ht,st,ns,nt⟩
  · left
    refine ⟨f v,S.map f,by rw [card_map,hs],?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact ns z hz
  · have lift {a b : Fin p} (ab : (H.comap f)ᶜ.Adj a b) : Hᶜ.Adj (f a) (f b) :=
      (H.compl_adj _ _).mpr ⟨f.injective.ne ab.ne, ((H.comap f).compl_adj _ _).mp ab |>.2⟩
    right
    refine ⟨f v,f w,lift e,S.map f,T.map f,by rw [card_map,hs],
      by rw [card_map,ht],(disjoint_map f).mpr st,?_,?_⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact ⟨f.injective.ne (ns z hz).1,lift (ns z hz).2⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact ⟨f.injective.ne (nt z hz).1,lift (nt z hz).2⟩

lemma leaves (P Q : Finset V) (a b : ℕ) (hp : a ≤ P.card) (hq : b ≤ Q.card)
    (hpq : a + b ≤ (P ∪ Q).card) :
    ∃ S T : Finset V, S.card = a ∧ T.card = b ∧ Disjoint S T ∧ S ⊆ P ∧ T ⊆ Q := by
  by_cases enough : a ≤ (P \ Q).card
  · obtain ⟨S,hS,hs⟩ := exists_subset_card_eq enough
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hq
    refine ⟨S,T,hs,ht,disjoint_left.mpr ?_,hS.trans sdiff_subset,hT⟩
    exact fun _ hx hy => (mem_sdiff.mp (hS hx)).2 (hT hy)
  obtain ⟨S,hS,hpS,hs⟩ := exists_subsuperset_card_eq
    (sdiff_subset : P \ Q ⊆ P) (le_of_not_ge enough) hp
  have eq : Q ∪ S = P ∪ Q := by
    ext z
    simp only [mem_union]
    have h1 : z ∈ S → z ∈ P := fun h => hpS h
    have h2 : z ∈ P → z ∉ Q → z ∈ S := fun h hn => hS (mem_sdiff.mpr ⟨h,hn⟩)
    tauto
  have he := card_sdiff_add_card Q S
  rw [eq,hs] at he
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (by omega : b ≤ (Q \ S).card)
  refine ⟨S,T,hs,ht,disjoint_left.mpr ?_,hpS,hT.trans sdiff_subset⟩
  exact fun _ hx hy => (mem_sdiff.mp (hT hy)).2 hx

variable [Fintype V]

/-- The open common neighborhood count. -/
def cc (G : SimpleGraph V) (x y : V) : ℕ := deg G (nb G univ x) y

lemma mem_common {z : V} :
    z ∈ nb G (nb G univ x) y ↔ G.Adj x z ∧ G.Adj y z := by simp

lemma cc_flip (G : SimpleGraph V) (x y : V) : cc G x y = cc G y x := by
  unfold cc deg
  congr 1
  ext
  rw [mem_common,mem_common,and_comm]

structure Avoid (G : SimpleGraph V) (n : ℕ) : Prop where
  cap : ∀ x, deg G univ x ≤ n-1
  meet : ∀ ⦃x y⦄, x ≠ y → ¬G.Adj x y → Fintype.card V + 1 ≤ cc G x y + 2*n

def available (G : SimpleGraph V) (x y : V) := (nb Gᶜ univ x).erase y

@[simp] lemma mem_available {z : V} :
    z ∈ available G x y ↔ z ≠ y ∧ Gᶜ.Adj x z := by simp [available]

lemma union_count (h : x ≠ y) :
    (available G x y ∪ available G y x).card + cc G x y + 2 = Fintype.card V := by
  let C := nb G (nb G univ x) y
  have hx : x ∉ C := fun a => (mem_common.mp a).1.ne rfl
  have hy : y ∉ C := fun a => (mem_common.mp a).2.ne rfl
  have eq : available G x y ∪ available G y x = univ \ insert x (insert y C) := by
    ext z
    simp only [mem_union,mem_available,compl_adj,mem_sdiff,mem_univ,mem_insert,C,mem_common]
    by_cases xz : x = z
    · subst z; simp
    by_cases yz : y = z
    · subst z; simp
    simp [xz,yz,Ne.symm xz,Ne.symm yz]
    tauto
  rw [eq]
  have a := card_sdiff_add_card_eq_card (subset_univ (insert x (insert y C)))
  rw [card_univ,card_insert_of_notMem (by simp [h,hx]),card_insert_of_notMem hy] at a
  change _ + C.card + 2 = _
  omega

lemma no_site {G : SimpleGraph V} (hn : 1 ≤ n) :
    ¬Star G n ↔ ∀ x, deg G univ x ≤ n-1 := by
  constructor
  · intro h x
    by_contra! b
    obtain ⟨S,sub,hs⟩ := exists_subset_card_eq
      (show n ≤ (nb G univ x).card from (by change n ≤ deg G univ x; omega))
    exact h ⟨x,S,hs,fun _ hz => (mem_nb.mp (sub hz)).2⟩
  · rintro h ⟨x,S,hs,adj⟩
    have sub : S ⊆ nb G univ x := fun _ hm => mem_nb.mpr ⟨mem_univ _,adj _ hm⟩
    have : S.card ≤ deg G univ x := card_le_card sub
    have := h x
    omega

theorem Avoid.excludes (h : Avoid G n) (hn : 1 ≤ n) : ¬(Star G n ∨ Bistar Gᶜ n) := by
  rintro (a|⟨u,v,e,S,T,hs,ht,d,ns,nt⟩)
  · exact (no_site hn).mpr h.cap a
  have sub : S ∪ T ⊆ available G u v ∪ available G v u :=
    union_subset_union (fun _ hx => mem_available.mpr (ns _ hx))
      (fun _ hx => mem_available.mpr (nt _ hx))
  have le := card_le_card sub
  rw [card_union_of_disjoint d,hs,ht] at le
  have := h.meet e.ne ((G.compl_adj _ _).mp e).2
  have := union_count (G := G) e.ne
  omega

theorem avoid_iff (hn : 1 ≤ n) (hc : 2*n ≤ Fintype.card V) :
    Avoid G n ↔ ¬(Star G n ∨ Bistar Gᶜ n) := by
  refine ⟨fun h => h.excludes hn,fun h => ?_⟩
  have cap := (no_site hn).mp (fun a => h (Or.inl a) : ¬Star G n)
  have av {u v : V} (e : Gᶜ.Adj u v) : n-1 ≤ (available G u v).card := by
    rw [available,card_erase_of_mem (mem_nb.mpr ⟨mem_univ _,e⟩)]
    have l := deg_compl G univ u
    rw [card_erase_of_mem (mem_univ _),card_univ] at l
    change n-1 ≤ deg Gᶜ univ u - 1
    have := cap u
    omega
  refine ⟨cap,?_⟩
  intro u v uv ne
  by_contra! bad
  have e := (G.compl_adj u v).mpr ⟨uv,ne⟩
  have := union_count (G := G) uv
  obtain ⟨S,T,hs,ht,st,ns,nt⟩ :=
    leaves _ _ _ _ (av e) (av e.symm) (by omega)
  exact h (Or.inr ⟨u,v,e,S,T,hs,ht,st,fun _ hz => mem_available.mp (ns hz),
    fun _ hz => mem_available.mp (nt hz)⟩)

end BistarStar
