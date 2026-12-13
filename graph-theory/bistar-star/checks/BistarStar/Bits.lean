import BistarStar.Finite

/-! Translating neighborhoods to the integer test and proving its completeness. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

namespace Check

def bits (d m : ℕ) := (univ : Finset (Fin d)).filter fun i : Fin d => m.testBit i.val

lemma bit_iff {d m : ℕ} {i : Fin d} : i ∈ bits d m ↔ m.testBit i := by simp [bits]

lemma bit_inter (d m n : ℕ) :
    bits d (m &&& n) = bits d m ∩ bits d n := by
  ext i
  simp only [bit_iff,mem_inter,Nat.testBit_and,Bool.and_eq_true]

lemma can_encode (S : Finset (Fin 8)) : ∃ m : Fin 256, bits 8 m = S := by
  let f : Fin 256 → Finset (Fin 8) := fun m => bits 8 m
  have he : Fintype.card (Fin 256) = Fintype.card (Finset (Fin 8)) := by
    rw [Fintype.card_fin,Fintype.card_finset,Fintype.card_fin]; decide
  have inj : Function.Injective f := by
    intro m n same
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have h := Finset.ext_iff.mp same ⟨i,hi⟩
      simp only [f,bit_iff] at h
      exact Bool.eq_iff_iff.mpr h
    · have l : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (m.isLt.trans_le l), Nat.testBit_lt_two_pow (n.isLt.trans_le l)]
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,he⟩).2 S

lemma bit_wt (m : ℕ) : (bits 8 m).card = wt m := by
  have all8 : (univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
  have h (b : Bool) : (if b then 1 else 0 : ℕ) = b.toNat := by cases b <;> rfl
  rw [bits,card_filter,all8]
  simp [wt,h,add_assoc]

lemma label_wt (i j : Fin 8) :
    ((bits 4 (label i)) ∩ (bits 4 (label j))).card = wt (label i &&& label j) := by
  have all : ∀ a b : Fin 8,
      ((bits 4 (label a)) ∩ (bits 4 (label b))).card = wt (label a &&& label b) := by
    decide
  exact all i j

lemma label_holders (i : Fin 8) (a : Fin 4) :
    (label i).testBit a = (holders a).testBit i := by
  have all : ∀ x : Fin 8, ∀ y : Fin 4, (label x).testBit y = (holders y).testBit x := by
    decide
  exact all i a

theorem accept (r : Fin 8 → Fin 256)
    (row : ∀ i : Fin 8, legal i (r i))
    (pair : ∀ i j : Fin 8, i ≠ j → compatible i j (r i) (r j)) :
    search 8 [] := by
  have h (k : ℕ) (old : List (ℕ × ℕ)) (h8 : k ≤ 8)
      (used : ∀ p ∈ old, ∃ j : Fin 8, k ≤ j.val ∧ p = (j.val,(r j).val)) :
      search k old := by
    induction k generalizing old with
    | zero => rfl
    | succ k ih =>
      let i : Fin 8 := ⟨k,h8⟩
      rw [search,List.any_eq_true]
      refine ⟨(r i).val,List.mem_filter.mpr ⟨List.mem_range.mpr (r i).isLt,row i⟩,?_⟩
      rw [Bool.and_eq_true]
      refine ⟨List.all_eq_true.mpr ?_,ih _ (by omega) ?_⟩
      · intro p hp
        obtain ⟨j,hj,rfl⟩ := used p hp
        exact pair i j (ne_of_lt (show i < j from hj))
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|h
        · exact ⟨i,le_rfl,rfl⟩
        obtain ⟨j,hj,e⟩ := used p h
        exact ⟨j,by omega,e⟩
  exact h 8 [] le_rfl (by simp)

end Check
end BistarStar
