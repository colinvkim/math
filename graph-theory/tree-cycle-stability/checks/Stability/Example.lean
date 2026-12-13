import Stability.Bound

/-! A sharp family for every budget, including zero. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle.Stability
open TreeCycle.Unbalanced

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {X D : Finset U} {S Z : Finset V} {C : List V}
variable {m k r : ℕ}

namespace Example

variable {q d : ℕ}

abbrev Vertices (q r k : ℕ) := (Fin q × Option (Fin r)) ⊕ Fin k
def core (q r k : ℕ) : Finset (Vertices q r k) := univ.image Sum.inl
def hub (i : Fin q) : Vertices q r k := Sum.inl (i,none)
def leaf (i : Fin q) (j : Fin r) : Vertices q r k := Sum.inl (i,some j)

-- q stars of degree r. The vertices in the second summand are isolated.
def red (q r k : ℕ) : SimpleGraph (Vertices q r k) where
  Adj u v := ∃ i : Fin q, ∃ j : Fin r,
    (u = hub i ∧ v = leaf i j) ∨ (v = hub i ∧ u = leaf i j)
  symm := by rintro _ _ ⟨i,j,h⟩; exact ⟨i,j,h.symm⟩
  loopless := ⟨by simp [hub,leaf]⟩

theorem core_size : (core q r k).card = q * (r+1) := by
  rw [core,card_image_of_injective _ Sum.inl_injective,card_univ]
  simp

theorem total : Fintype.card (Vertices q r k) = q * (r+1) + k := by
  simp [Vertices]

private lemma leaf_deg (i : Fin q) (j : Fin r) :
    deg (red q r k) (core q r k) (leaf i j) ≤ 1 := by
  apply card_le_one.mpr
  have h (x) (hx : x ∈ nb (red q r k) (core q r k) (leaf i j)) : x = hub i := by
    obtain ⟨a,b,ha⟩ := (mem_nb.mp hx).2
    simp [leaf,hub] at ha
    exact ha.1.trans (by rw [ha.2.1]; rfl)
  exact fun x hx y hy => (h x hx).trans (h y hy).symm

private lemma hub_deg (i : Fin q) :
    deg (red q r k) (core q r k) (hub i) ≤ r := by
  have h : nb (red q r k) (core q r k) (hub i) ⊆ univ.image (leaf (k := k) i) := by
    intro y hy
    obtain ⟨a,b,ha⟩ := (mem_nb.mp hy).2
    simp [leaf,hub] at ha
    exact mem_image.mpr ⟨b,mem_univ _,by rw [ha.1]; exact ha.2.symm⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

theorem star_forest (hr : 0 < r) : Stars (red q r k) (core q r k) r := by
  constructor
  · intro x hx
    obtain ⟨⟨i,_|j⟩,_,rfl⟩ := mem_image.mp hx
    · exact hub_deg i
    exact (leaf_deg i j).trans hr
  rintro _ _ _ _ ⟨i,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact Or.inr (leaf_deg i j)
  exact Or.inl (leaf_deg i j)

def block : Vertices q r k → Option (Fin q)
  | .inl (i,_) => some i
  | .inr _ => none

/-- Any deletion smaller than the number of blocks leaves an intact star. -/
theorem survives (A : Finset (Vertices q r k)) (ha : A.card < q) :
    ∃ v ∈ Aᶜ, r ≤ deg (extend (red q r k) (core q r k))ᶜ Aᶜ v := by
  have small := (card_image_le (f := block) (s := A)).trans_lt ha
  have miss : ∃ i : Fin q, some i ∉ A.image block := by
    by_contra! h
    have le : univ.image some ⊆ A.image block := image_subset_iff.mpr (fun i _ => h i)
    have := card_le_card le
    rw [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨i,hi⟩ := miss
  have h₀ : hub (r := r) (k := k) i ∈ Aᶜ :=
    mem_compl.mpr fun e => hi (mem_image.mpr ⟨_,e,rfl⟩)
  refine ⟨_,h₀,?_⟩
  have h₁ : univ.image (leaf (r := r) (k := k) i) ⊆
      nb (extend (red q r k) (core q r k))ᶜ Aᶜ (hub i) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_nb.mpr ⟨mem_compl.mpr fun e => hi (mem_image.mpr ⟨_,e,rfl⟩),?_⟩
    exact (inside (by simp [core,hub]) (by simp [core,leaf])).mpr ⟨i,j,Or.inl ⟨rfl,rfl⟩⟩
  have hinj : Function.Injective (leaf (r := r) (k := k) i) := by
    intro a b e
    simpa [leaf] using e
  have h₂ := card_le_card h₁
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at h₂
  exact h₂

end Example

end TreeCycle.Stability
