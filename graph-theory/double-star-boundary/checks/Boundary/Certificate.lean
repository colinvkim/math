import Boundary.Sampling

/-!
Finite interface for the computation. All functions in a row have domain
a space of graphs of order at most eight. No row mentions a host graph.
-/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

/-- The cone in the certificate. A matrix with integer entries contributes
one square for each of its rows. A root-mask test is included in the flag
function, so it occurs twice, with the same truth value. -/
inductive Positive : (Gr 8 → ℤ) → Prop where
  | zero : Positive (fun _ => 0)
  | plain (f : Gr 6 → ℤ) : Positive (square 4 2 f)
  | marked (m : Mark 5) (f : Gr 6 → ℤ) : Positive (tiltedSquare 5 1 m f)
  | scalar (m : Mark 7) (c : Gr 7 → ℕ) :
      Positive (tilt m id (fun H => (c H : ℤ)))
  | scale (d : ℕ) {f} : Positive f → Positive (fun H => (d : ℤ) * f H)
  | add {f g} : Positive f → Positive g → Positive (fun H => f H + g H)

/-- One scalar unit on the edgeless prefix. -/
def isolated (H : Gr 7) : ℕ := if H = ⊥ then 1 else 0

/-- One scalar unit on the prefix with the single edge 01. -/
def oneEdge (H : Gr 7) : ℕ :=
  if ∀ i j, H.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

def testDegree := tilt (.degree (0 : Fin 7)) id (fun H => (isolated H : ℤ))
def testPair := tilt (.pair (0 : Fin 7) 2) id (fun H => (oneEdge H : ℤ))

def score (f : Gr 8 → ℤ) (H : Gr 8) : ℤ := f H + testDegree H + testPair H

def orbitSum (f : Gr 8 → ℤ) (H : Gr 8) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 8), f (H.comap σ)

/-- The only external premise for the upper bound. Remove one unit
from each of two specified positive scalars to get the remainder f. -/
def EightTest : Prop :=
  ∃ f : Gr 8 → ℤ, Positive f ∧ ∀ H : Gr 8, orbitSum (score f) H ≤ 0

variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : Gr 8 → ℤ}

lemma Positive.nonneg (h : Positive f) (b : Bounds G) : 0 ≤ totalScore G f := by
  induction h with
  | zero => simp [totalScore]
  | plain g =>
    rw [square_total]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  | marked m g =>
    rw [tiltedSquare_total]
    exact sum_nonneg (fun r _ => mul_nonneg (sq_nonneg _) (b.nonneg m r))
  | scalar m c =>
    rw [tilt_total]
    exact sum_nonneg (fun _ _ => mul_nonneg (Int.natCast_nonneg _) (b.nonneg _ _))
  | scale d _ ih =>
    unfold totalScore
    rw [← mul_sum]
    exact mul_nonneg (Int.natCast_nonneg _) ih
  | add _ _ ih ig =>
    unfold totalScore
    rw [sum_add_distrib]
    exact add_nonneg ih ig

lemma totals (G : SimpleGraph V) (f : Gr 8 → ℤ) :
    totalScore G (score f) = totalScore G f + totalScore G testDegree +
      totalScore G testPair := by
  simp only [score,totalScore,sum_add_distrib]

lemma sign_forces_zero (p : Positive f) (sign : ∀ H, orbitSum (score f) H ≤ 0)
    (b : Bounds G) :
    totalScore G (score f) = 0 ∧ totalScore G testDegree = 0 ∧
      totalScore G testPair = 0 := by
  have bound := sum_nonpos (s := univ) fun a _ => sign (G.comap a)
  unfold orbitSum at bound
  rw [averaged] at bound
  have pos : 0 < (Fintype.card (Equiv.Perm (Fin 8)) : ℤ) := by
    exact_mod_cast Fintype.card_pos
  have all : totalScore G (score f) ≤ 0 := by
    by_contra! bad
    exact (mul_pos pos bad).not_ge bound
  have x := p.nonneg b
  have y := (Positive.scalar (.degree 0) isolated).nonneg b
  have z := (Positive.scalar (.pair 0 2) oneEdge).nonneg b
  change 0 ≤ totalScore G testDegree at y
  change 0 ≤ totalScore G testPair at z
  rw [totals] at all ⊢
  omega

lemma vanishing_orbits (p : Positive f) (sign : ∀ H, orbitSum (score f) H ≤ 0)
    (b : Bounds G) (a : Tuple 8 V) : orbitSum (score f) (G.comap a) = 0 := by
  have h : ∑ v : Tuple 8 V, orbitSum (score f) (G.comap v) = 0 := by
    unfold orbitSum
    rw [averaged,(sign_forces_zero p sign b).1,mul_zero]
  exact (sum_eq_zero_iff_of_nonpos (fun v _ => sign (G.comap v))).mp h a (mem_univ _)

lemma vanishing_scalar (b : Bounds G) (m : Mark 7) (c : Gr 7 → ℕ)
    (zero : totalScore G (tilt m id fun H => (c H : ℤ)) = 0)
    (r : Tuple 7 V) (unit : c (G.comap r) = 1) : moment G m r = 0 := by
  rw [tilt_total] at zero
  have z := (sum_eq_zero_iff_of_nonneg (fun v _ =>
    mul_nonneg (Int.natCast_nonneg (c (G.comap v))) (b.nonneg m (v ∘ id)))).mp
    zero r (mem_univ _)
  simpa [unit] using z

/-- The distinguished degree row alone forces equality at every vertex. -/
theorem degree_eq (cert : EightTest) (b : Bounds G) (x : V) :
    21 * deg G univ x = 10 * Fintype.card V := by
  obtain ⟨g,p,sign⟩ := cert
  have emp : G.comap (fun _ : Fin 7 => x) = ⊥ := by
    ext
    simp
  have z := vanishing_scalar b (.degree 0) isolated (sign_forces_zero p sign b).2.1
    (fun _ => x) (by simp [isolated,emp])
  rw [degree_moment] at z
  omega

lemma distinguish (cert : EightTest) (b : Bounds G) {x y z : V}
    (xy : ¬G.Adj x y) (xz : G.Adj x z) (yz : ¬G.Adj y z) :
    21 * cc G x y = 6 * Fintype.card V := by
  obtain ⟨g,p,sign⟩ := cert
  let r : Tuple 7 V := fun i => if i = 0 then x else if i = 1 then z else y
  have unit : oneEdge (G.comap r) = 1 := by
    unfold oneEdge
    apply if_pos
    intro i j
    have yx : ¬G.Adj y x := fun e => xy e.symm
    have zy : ¬G.Adj z y := fun e => yz e.symm
    simp only [r,comap_adj]
    split_ifs <;> simp_all [xz.symm]
  have h := vanishing_scalar b (.pair 0 2) oneEdge (sign_forces_zero p sign b).2.2 r unit
  rw [pair_moment,show r 0 = x by rfl, show r 2 = y by rfl,if_neg xy] at h
  omega

theorem common_eq (cert : EightTest) (b : Bounds G) {x y : V}
    (xy : ¬G.Adj x y) (different : nb G univ x ≠ nb G univ y) :
    21 * cc G x y = 6 * Fintype.card V := by
  by_contra bad
  apply different
  ext z
  simp only [mem_nb,mem_univ,true_and]
  constructor
  · intro xz
    by_contra yz
    exact bad (distinguish cert b xy xz yz)
  intro yz
  by_contra xz
  apply bad
  rw [cc_flip]
  exact distinguish cert b (fun e => xy e.symm) yz xz

end Boundary
