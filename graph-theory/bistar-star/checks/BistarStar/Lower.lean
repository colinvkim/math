import BistarStar.Base
import Mathlib.Tactic.FinCases

/-! Finite lower bounds. -/

open SimpleGraph Finset TreeCycle

namespace BistarStar

def cycle5 : SimpleGraph (Fin 5) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    i = 0 ∧ j = 4 ∨ j = 0 ∧ i = 4
  symm := by intro i j; tauto
  loopless := ⟨by intro i; omega⟩

instance : DecidableRel cycle5.Adj := fun _ _ => by unfold cycle5; dsimp; infer_instance

/-- An eight-cycle with all four diameters. -/
def eight : SimpleGraph (Fin 8) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    i = 0 ∧ j = 7 ∨ j = 0 ∧ i = 7 ∨
    i.val + 4 = j.val ∨ j.val + 4 = i.val
  symm := by intro i j; tauto
  loopless := ⟨by intro i; omega⟩

instance : DecidableRel eight.Adj := fun _ _ => by unfold eight; dsimp; infer_instance

lemma eight_lower : ¬Forces 8 4 := by
  have h : Avoid eight 4 := by
    constructor
    · have hd : ∀ x, eight.degree x = 3 := by decide
      intro x
      rw [deg_univ,hd]
    · have hw : ∀ i j, ¬eight.Adj i j → ∃ z, eight.Adj i z ∧ eight.Adj j z := by decide
      intro i j _ ne
      obtain ⟨z,hz⟩ := hw i j ne
      have pos : 0 < cc eight i j :=
        card_pos.mpr ⟨z,mem_common.mpr hz⟩
      rw [Fintype.card_fin]
      omega
  exact fun bad => h.excludes (by decide) (bad _ (Fintype.card_fin 8) eight)

def width (t e : ℕ) (i : Fin 5) := if i.val < 2 then t + e else t

abbrev Site (t e : ℕ) := Σ i : Fin 5, Fin (width t e i)

def blow (t e : ℕ) : SimpleGraph (Site t e) := cycle5.comap Sigma.fst

variable {t e : ℕ}

lemma all_five : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide

theorem site_count (t e : ℕ) : Fintype.card (Site t e) = 5*t + 2*e := by
  simp [Site,Fintype.card_sigma,all_five,width]
  omega

open scoped Classical

lemma blow_cap (x : Site t e) : deg (blow t e) univ x ≤ 2*t+e := by
  have hd : deg (blow t e) univ x =
      ∑ i : Fin 5, if cycle5.Adj x.1 i then width t e i else 0 := by
    rw [deg_sum, ← univ_sigma_univ, sum_sigma]
    refine sum_congr rfl ?_
    intro i _
    by_cases a : cycle5.Adj x.1 i <;> simp [blow,a]
  rw [hd]
  generalize x.1 = a
  fin_cases a <;> simp [all_five,cycle5,width] <;> omega

lemma blow_common {x y : Site t e} (h : ¬(blow t e).Adj x y) : t ≤ cc (blow t e) x y := by
  have hw : ∀ i j : Fin 5, ¬cycle5.Adj i j → ∃ z, cycle5.Adj i z ∧ cycle5.Adj j z :=
    by decide
  obtain ⟨z,a,b⟩ := hw x.1 y.1 h
  let L := nb (blow t e) (nb (blow t e) univ x) y
  let f : Fin (width t e z) → ↥L := fun i => ⟨⟨z,i⟩, mem_common.mpr ⟨a,b⟩⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : (Sigma.mk z i : Site t e) = ⟨z,j⟩ := congrArg Subtype.val h
    simpa using eq
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at le
  exact le_trans (show t ≤ width t e z by unfold width; split <;> omega) le

theorem cycle_lower (n : ℕ) (hn : 5 ≤ n) : ¬Forces (5*(n-1)/2) n := by
  let t := (n-1)/2
  let e := (n-1)%2
  have ord : Fintype.card (Site t e) = 5*(n-1)/2 := by
    rw [site_count]; unfold t e; omega
  have h : Avoid (blow t e) n := by
    constructor
    · intro x
      exact le_trans (blow_cap x) (by unfold t e; omega)
    · intro x y _ ne
      have : (n-1)/2 ≤ cc (blow t e) x y := blow_common ne
      omega
  exact fun bad => h.excludes (by omega) (bad _ ord (blow t e))

end BistarStar
