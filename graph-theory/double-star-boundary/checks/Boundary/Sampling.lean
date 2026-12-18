import Boundary.Marks
import Mathlib.Data.Fintype.Perm

/-! Sampling with replacement, expressed as sums over all functions. The
lists can have any lengths. There are no disjointness assumptions. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {t u k : ℕ} {V : Type}

def cat (t u : ℕ) (V : Type) : Tuple t V × Tuple u V ≃ Tuple (t+u) V where
  toFun h := Fin.append h.1 h.2
  invFun f := (fun i => f (Fin.castAdd u i), fun i => f (Fin.natAdd t i))
  left_inv := by
    intro x
    simp only [Fin.append_left,Fin.append_right]
  right_inv _ := Fin.append_castAdd_natAdd

def last (r : Tuple t V) (z : V) : Tuple (t+1) V := Fin.snoc (α := fun _ => V) r z

section
variable [Fintype V]

lemma sum_cat (f : Tuple (t+u) V → ℤ) :
    ∑ a, f a = ∑ r : Tuple t V, ∑ s : Tuple u V, f (Fin.append r s) := by
  rw [← (cat t u V).sum_comp f,Fintype.sum_prod_type]
  rfl

lemma sum_last (f : Tuple (t+1) V → ℤ) :
    ∑ a, f a = ∑ r : Tuple t V, ∑ z : V, f (last r z) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (t+1) => V)).sum_comp f,
    Fintype.sum_prod_type,sum_comm]
  rfl

def totalScore (G : SimpleGraph V) (f : Gr k → ℤ) : ℤ :=
  ∑ a : Tuple k V, f (G.comap a)

lemma ordered (G : SimpleGraph V) (f : Gr k → ℤ) (σ : Equiv.Perm (Fin k)) :
    (∑ a : Tuple k V, f ((G.comap a).comap σ)) = totalScore G f := by
  exact Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl V)) _ _ fun a => rfl

lemma averaged (G : SimpleGraph V) (f : Gr k → ℤ) :
    ∑ a : Tuple k V, ∑ σ : Equiv.Perm (Fin k), f ((G.comap a).comap σ) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℤ) * totalScore G f := by
  rw [sum_comm]
  simp_rw [ordered]
  rw [sum_const,nsmul_eq_mul,card_univ]

end

/-- Keep the designated roots, and either the first or the second free list. -/
def firstList (t u : ℕ) : Fin (t+u) → Fin (t+(u+u)) :=
  Fin.append (Fin.castAdd (u+u)) (fun i => Fin.natAdd t (Fin.castAdd u i))

def secondList (t u : ℕ) : Fin (t+u) → Fin (t+(u+u)) :=
  Fin.append (Fin.castAdd (u+u)) (fun i => Fin.natAdd t (Fin.natAdd u i))

lemma restrict_first (r : Tuple t V) (x y : Tuple u V) :
    (Fin.append r (Fin.append x y)) ∘ firstList t u = Fin.append r x := by
  funext i
  induction i using Fin.addCases <;>
    simp only [firstList,Function.comp_apply,Fin.append_left,Fin.append_right]

lemma restrict_second (r : Tuple t V) (x y : Tuple u V) :
    (Fin.append r (Fin.append x y)) ∘ secondList t u = Fin.append r y := by
  funext i
  induction i using Fin.addCases <;>
    simp only [secondList,Function.comp_apply,Fin.append_left,Fin.append_right]

def square (t u : ℕ) (f : Gr (t+u) → ℤ) (H : Gr (t+(u+u))) : ℤ :=
  f (H.comap (firstList t u)) * f (H.comap (secondList t u))

lemma square_apply (G : SimpleGraph V) (r : Tuple t V) (x y : Tuple u V)
    (f : Gr (t+u) → ℤ) :
    square t u f (G.comap (Fin.append r (Fin.append x y))) =
      f (G.comap (Fin.append r x)) * f (G.comap (Fin.append r y)) := by
  rw [square,comap_comap,comap_comap,restrict_first,restrict_second]

variable [Fintype V]

theorem square_total (G : SimpleGraph V) (t u : ℕ) (f : Gr (t+u) → ℤ) :
    totalScore G (square t u f) =
      ∑ r : Tuple t V, (∑ x : Tuple u V, f (G.comap (Fin.append r x))) ^ 2 := by
  unfold totalScore
  rw [sum_cat]
  apply sum_congr rfl
  intro r _
  rw [sum_cat]
  simp only [square_apply,pow_two,sum_mul,mul_sum]
  exact sum_comm

/-- Multiply a score on k positions by a mark on t roots tested against
one more position. -/
def tilt (m : Mark t) (a : Fin t → Fin k) (f : Gr k → ℤ) (H : Gr (k+1)) : ℤ :=
  f (H.comap Fin.castSucc) * m.score (H.comap (Fin.castSucc ∘ a))
    (fun i => H.Adj (a i).castSucc (Fin.last k))

omit [Fintype V] in
lemma tilt_last (G : SimpleGraph V) (m : Mark t) (a : Fin t → Fin k)
    (f : Gr k → ℤ) (r : Tuple k V) (z : V) :
    tilt m a f (G.comap (last r z)) =
      f (G.comap r) * m.score (G.comap (r ∘ a)) (fun i => G.Adj (r (a i)) z) := by
  have eq : last r z ∘ Fin.castSucc = r := by
    funext
    simp only [last,Function.comp_apply,Fin.snoc_castSucc]
  simp only [tilt,comap_comap,← Function.comp_assoc,eq,comap_adj]
  simp only [last,Fin.snoc_last,Fin.snoc_castSucc]

theorem tilt_total (G : SimpleGraph V) (m : Mark t) (a : Fin t → Fin k) (f : Gr k → ℤ) :
    totalScore G (tilt m a f) =
      ∑ r : Tuple k V, f (G.comap r) * moment G m (r ∘ a) := by
  unfold totalScore
  rw [sum_last]
  simp only [tilt_last,moment,mul_sum,Function.comp_apply]

def tiltedSquare (t u : ℕ) (m : Mark t) (f : Gr (t+u) → ℤ) : Gr (t+(u+u)+1) → ℤ :=
  tilt m (Fin.castAdd (u+u)) (square t u f)

theorem tiltedSquare_total (G : SimpleGraph V) (t u : ℕ) (m : Mark t) (f : Gr (t+u) → ℤ) :
    totalScore G (tiltedSquare t u m f) =
      ∑ r : Tuple t V, (∑ x : Tuple u V, f (G.comap (Fin.append r x))) ^ 2 *
        moment G m r := by
  rw [tiltedSquare,tilt_total,sum_cat]
  apply sum_congr rfl
  intro r _
  have eq (b : Tuple (u+u) V) : (Fin.append r b) ∘ Fin.castAdd (u+u) = r := by
    funext
    simp only [Function.comp_apply,Fin.append_left]
  simp only [eq,← sum_mul]
  rw [sum_cat,pow_two]
  simp only [square_apply,← mul_sum,← sum_mul]

end Boundary
