import Unbalanced.Prune

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle
namespace Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X : Finset U} {S Z : Finset V} {C : List V}

variable {M Q R W : Finset U} {A B : Finset U} {f : U → V}

/-- Neighbors of M, including every vertex that would require
a new cross edge if M were moved. -/
def live (T : SimpleGraph U) (M : Finset U) :=
  univ.filter fun j => ∃ i ∈ M, T.Adj i j

omit [DecidableEq U] in
lemma mem_live {j : U} : j ∈ live T M ↔ ∃ i ∈ M, T.Adj i j := by simp [live]

omit [DecidableEq U] in
lemma live_mono (T : SimpleGraph U) (h : A ⊆ B) : live T A ⊆ live T B := by
  intro j hj
  obtain ⟨i,hi,e⟩ := mem_live.mp hj
  exact mem_live.mpr ⟨i,h hi,e⟩

structure Layout (T : SimpleGraph U) (G : SimpleGraph V)
    (S : Finset V) (X M : Finset U) (f : U → V) : Prop where
  inj : Function.Injective f
  edge : ∀ i j, T.Adj i j → Gᶜ.Adj (f i) (f j)
  out : ∃ i, f i ∉ S
  part : ∀ i, i ∈ M ↔ i ∈ X ∧ f i ∈ S

structure Optimal (T : SimpleGraph U) (G : SimpleGraph V)
    (S : Finset V) (X M : Finset U) (f : U → V) : Prop extends Layout T G S X M f where
  side : Side T X
  small : ∀ L g, Layout T G S X L g → M.card ≤ L.card
  sep : Separated G S
  room : Fintype.card U + Sᶜ.card ≤ S.card
  size : X.card = Sᶜ.card+1

theorem optimum (h : Separated G S) (hs : Side T X)
    (hn : Fintype.card U + Sᶜ.card ≤ S.card) (ha : X.card = Sᶜ.card+1)
    (hz : Sᶜ.Nonempty) (copy : T.IsContained Gᶜ) :
    ∃ M f, Optimal T G S X M f := by
  have := X.card_le_univ
  obtain ⟨f,hi,he,ho⟩ := touching_copy h hz (Fintype.card_pos_iff.mp (by omega)) copy
  let L := X.filter fun i => f i ∈ S
  have l : Layout T G S X L f := ⟨hi,he,ho,fun _ => mem_filter⟩
  let P := X.powerset.filter fun M => ∃ g, Layout T G S X M g
  obtain ⟨M,hm,small⟩ := P.exists_min_image Finset.card
    ⟨L,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),f,l⟩⟩
  obtain ⟨g,hg⟩ := (mem_filter.mp hm).2
  refine ⟨M,g,hg,hs,?_,h,hn,ha⟩
  intro B k hk
  exact small _ (mem_filter.mpr ⟨mem_powerset.mpr fun i hi => ((hk.part i).mp hi).1,k,hk⟩)

namespace Optimal

variable (h : Optimal T G S X M f)
include h

omit [DecidableEq U] in
lemma sub : M ⊆ X := fun i hi => ((h.part i).mp hi).1

omit [DecidableEq U] in
lemma inside (i) (hi : i ∈ M) : f i ∈ S := ((h.part i).mp hi).2

omit [DecidableEq U] in
lemma outside (i) (hi : i ∈ X) (hm : i ∉ M) : f i ∉ S :=
  fun he => hm ((h.part i).mpr ⟨hi,he⟩)

omit [DecidableEq U] in
lemma right (i) (hi : i ∈ live T M) : i ∉ X := by
  obtain ⟨j,hj,e⟩ := mem_live.mp hi
  exact (h.side e).mp (h.sub hj)

/-- If the images on X and its still active neighbors are known, the
other vertices can be assigned freely. -/
lemma minimal {L : Finset U} (hl : L ⊆ X) (ne : (X \ L).Nonempty)
    {g : U → V} (hi : Set.InjOn g (↑(X ∪ live T L) : Set U))
    (hp : ∀ i ∈ X, g i ∈ S ↔ i ∈ L)
    (he : ∀ i ∈ X, ∀ j ∈ live T L, T.Adj i j → Gᶜ.Adj (g i) (g j)) :
    M.card ≤ L.card := by
  let A := X ∪ live T L
  let F := clearSet G S Sᶜ \ A.image g
  have n : Aᶜ.card ≤ F.card := by
    have a := card_compl_add_card A
    have b : (clearSet G S Sᶜ).card ≤ F.card + (A.image g).card := card_le_card_sdiff_add_card
    have c := h.sep.clear
    have d : (A.image g).card ≤ A.card := card_image_le
    have e := h.room
    omega
  obtain ⟨i,hx⟩ := ne
  obtain ⟨B,sb,eq⟩ := exists_subset_card_eq n
  obtain ⟨r,ro,ri,_⟩ := place_with (L := Aᶜ) (X := Aᶜ) (A := B) (W := B)
    Subset.rfl Subset.rfl eq.symm eq.ge (g i)
  let p (x) := if x ∈ A then g x else r x
  have onX (x) (hx : x ∈ X) : p x = g x := if_pos (mem_union_left _ hx)
  have new (x) (hx : x ∉ A) := mem_sdiff.mp (sb (ro x (mem_compl.mpr hx)))
  have good (x y) (hx : x ∈ X) (e : T.Adj x y) : Gᶜ.Adj (p x) (p y) := by
    rw [onX _ hx]
    by_cases hy : y ∈ A
    · rw [show p y = g y from if_pos hy]
      exact he _ hx _ ((mem_union.mp hy).resolve_left ((h.side e).mp hx)) e
    rw [show p y = r y from if_neg hy]
    have no : g x ∉ S := fun hs => hy (mem_union_right _
      (mem_live.mpr ⟨x,(hp _ hx).mp hs,e⟩))
    obtain ⟨hs,cl⟩ := mem_clear.mp (new y hy).1
    exact ((compl_adj G (r y) (g x)).mpr ⟨fun eq => no (eq ▸ hs),cl _ (mem_compl.mpr no)⟩).symm
  refine h.small L p ⟨?_,?_,⟨i,?_⟩,?_⟩
  · intro x y e
    unfold p at e
    split at e <;> rename_i a <;> split at e <;> rename_i b
    · exact hi a b e
    · exact ((new y b).2 (mem_image.mpr ⟨_,a,e⟩)).elim
    · exact ((new x a).2 (mem_image.mpr ⟨_,b,e.symm⟩)).elim
    · exact ri (mem_compl.mpr a) (mem_compl.mpr b) e
  · intro x y e
    by_cases a : x ∈ X
    · exact good _ _ a e
    exact (good _ _ ((h.side e.symm).mpr a) e.symm).symm
  · rw [onX _ (mem_sdiff.mp hx).1,hp i (mem_sdiff.mp hx).1]
    exact (mem_sdiff.mp hx).2
  intro x
  by_cases a : x ∈ X
  · rw [onX _ a,hp _ a,and_iff_right a]
  exact iff_of_false (fun c => a (hl c)) (fun c => a c.1)

end Optimal

end Unbalanced
end TreeCycle
