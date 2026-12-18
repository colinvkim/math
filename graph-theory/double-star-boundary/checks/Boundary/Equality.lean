import Boundary.Ramsey

/-! The support part of the same eight-position computation. For recognition
we only need to forbid a closed walk of length five missing one vertex. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

def SharpTest : Prop :=
  ∃ f : Gr 8 → ℤ, Positive f ∧ (∀ H, orbitSum (score f) H ≤ 0) ∧
    ∀ H, orbitSum (score f) H = 0 → ∃ c : Fin 8 → Label, H = kneser.comap c

theorem SharpTest.sign (cert : SharpTest) : EightTest := by
  obtain ⟨f,p,s,_⟩ := cert
  exact ⟨f,p,s⟩

variable {V : Type} {G : SimpleGraph V}

def NoFive (G : SimpleGraph V) : Prop :=
  ∀ x a b c d e, ¬ G.Adj x a → ¬ G.Adj x b → ¬ G.Adj x c →
    ¬ G.Adj x d → ¬ G.Adj x e →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False

theorem kneser_five : NoFive kneser := by
  intro x a b c d e xa xb xc xd xe ab bc cd de ea
  obtain ⟨i,j,_,h⟩ := card_eq_two.mp (label_size x)
  have pick (y : Label) (hy : ¬kneser.Adj x y) : i ∈ y.val ∨ j ∈ y.val := by
    obtain ⟨u,hx,hu⟩ := not_disjoint_iff.mp (show ¬Disjoint x.val y.val from hy)
    rw [h,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Or.inl hu
    · exact Or.inr hu
  have step (s t : Label) (st : kneser.Adj s t) (l : Fin 7) (hl : l ∈ s.val) :
      l ∉ t.val := disjoint_left.mp st hl
  rcases pick a xa with ai|aj
  · have bj := (pick b xb).resolve_left (step _ _ ab i ai)
    have ci := (pick c xc).resolve_right (step _ _ bc j bj)
    have dj := (pick d xd).resolve_left (step _ _ cd i ci)
    have ei := (pick e xe).resolve_right (step _ _ de j dj)
    exact step _ _ ea i ei ai
  have bi := (pick b xb).resolve_right (step _ _ ab j aj)
  have cj := (pick c xc).resolve_left (step _ _ bc i bi)
  have di := (pick d xd).resolve_right (step _ _ cd j cj)
  have ej := (pick e xe).resolve_left (step _ _ de i di)
  exact step _ _ ea j ej aj

lemma NoFive.triangle (h : NoFive G) {x a b c : V}
    (xa : ¬G.Adj x a) (xb : ¬G.Adj x b) (xc : ¬G.Adj x c)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False :=
  h x a b a b c xa xb xa xb xc ab ab.symm ab bc ca

variable [Fintype V]

theorem SharpTest.noFive (cert : SharpTest) (g : Bounds G) : NoFive G := by
  obtain ⟨f,p,s,support⟩ := cert
  intro x a b c d e xa xb xc xd xe ab bc cd de ea
  let r : Tuple 8 V := fun i => match i.val with
    | 0 => x
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => d
    | _ => e
  obtain ⟨l,hl⟩ := support _ (vanishing_orbits p s g r)
  have iff (i j : Fin 8) : kneser.Adj (l i) (l j) ↔ G.Adj (r i) (r j) := by
    change (kneser.comap l).Adj i j ↔ (G.comap r).Adj i j
    rw [hl]
  exact kneser_five (l 0) (l 1) (l 2) (l 3) (l 4) (l 5)
    (mt (iff 0 1).mp xa) (mt (iff 0 2).mp xb) (mt (iff 0 3).mp xc)
    (mt (iff 0 4).mp xd) (mt (iff 0 5).mp xe)
    ((iff 1 2).mpr ab) ((iff 2 3).mpr bc) ((iff 3 4).mpr cd)
    ((iff 4 5).mpr de) ((iff 5 1).mpr ea)

/-- Conditions for purely graph-theoretic recognition. -/
structure Exact (G : SimpleGraph V) (q : ℕ) : Prop where
  pos : 0 < q
  size : Fintype.card V = 21*q
  regular : ∀ x, deg G univ x = 10*q
  meet : ∀ x y, ¬ G.Adj x y → nb G univ x ≠ nb G univ y → cc G x y = 6*q
  forbid : NoFive G

theorem SharpTest.exact (cert : SharpTest) (g : Bounds G) (a : V) :
    ∃ q, Exact G q := by
  have eq := degree_eq cert.sign g a
  have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  let q := Fintype.card V / 21
  have size : Fintype.card V = 21*q := by unfold q; omega
  refine ⟨q,by omega,size,?_,?_,cert.noFive g⟩
  · intro x
    have := degree_eq cert.sign g x
    omega
  intro x y e d
  have := common_eq cert.sign g e d
  omega

end Boundary
