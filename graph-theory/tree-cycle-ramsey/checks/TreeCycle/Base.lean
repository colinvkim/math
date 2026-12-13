import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Restricted degrees and oriented edge counts. All counts are natural numbers. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {S T : Finset V} {x y : V}

def nb (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

def deg (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := (nb G S x).card

/-- Each internal edge is counted twice. -/
def mass (G : SimpleGraph V) (S : Finset V) : ℕ := ∑ x ∈ S, deg G S x

@[simp] lemma mem_nb : y ∈ nb G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

lemma nb_sub (G : SimpleGraph V) (S : Finset V) (x : V) : nb G S x ⊆ S :=
  filter_subset _ _

lemma nb_mono (G : SimpleGraph V) (x : V) (h : S ⊆ T) : nb G S x ⊆ nb G T x :=
  filter_subset_filter _ h

lemma deg_mono (G : SimpleGraph V) (x : V) (h : S ⊆ T) : deg G S x ≤ deg G T x :=
  card_le_card (nb_mono G x h)

lemma deg_le (G : SimpleGraph V) (S : Finset V) (x : V) : deg G S x ≤ S.card :=
  card_le_card (nb_sub G S x)

lemma deg_lt (G : SimpleGraph V) (hx : x ∈ S) : deg G S x < S.card := by
  apply card_lt_card
  refine ⟨nb_sub G S x, ?_⟩
  intro h
  exact (mem_nb.mp (h hx)).2.ne rfl

lemma deg_zero : deg G S x = 0 ↔ ∀ y ∈ S, ¬G.Adj x y := by
  simp [deg, card_eq_zero, eq_empty_iff_forall_notMem]

lemma deg_sum (G : SimpleGraph V) (S : Finset V) (x : V) :
    deg G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := card_filter _ _

lemma cross_flip (G : SimpleGraph V) (S T : Finset V) :
    ∑ x ∈ S, deg G T x = ∑ y ∈ T, deg G S y := by
  simp_rw [deg_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]

section
variable [DecidableEq V]

lemma deg_count (G : SimpleGraph V) (x : V) {p : List V} (hn : p.Nodup) :
    deg G p.toFinset x = p.countP (fun y => decide (G.Adj x y)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _),
    List.toFinset_filter]
  simp [deg, nb]

lemma deg_split (G : SimpleGraph V) (x : V) (h : S ⊆ T) :
    deg G (T \ S) x + deg G S x = deg G T x := by
  simp_rw [deg_sum]
  exact sum_sdiff h

lemma deg_compl (G : SimpleGraph V) (S : Finset V) (x : V) :
    deg G S x + deg Gᶜ S x = (S.erase x).card := by
  have h : nb G S x ∪ nb Gᶜ S x = S.erase x := by
    ext y
    simp only [mem_union, mem_nb, compl_adj, mem_erase]
    by_cases xy : x = y
    · subst y
      simp
    · simp [xy, Ne.symm xy]
      tauto
  have hd : Disjoint (nb G S x) (nb Gᶜ S x) := by
    rw [Finset.disjoint_left]
    exact fun y h₁ h₂ => (G.compl_adj x y).mp (mem_nb.mp h₂).2 |>.2 (mem_nb.mp h₁).2
  rw [← h, card_union_of_disjoint hd]
  rfl

variable [Fintype V]

lemma deg_partition (G : SimpleGraph V) (S : Finset V) (x : V) :
    deg G Sᶜ x + deg G S x = deg G univ x := deg_split G x (subset_univ _)

lemma mass_partition (G : SimpleGraph V) (S : Finset V) :
    mass G S + mass G Sᶜ + 2 * (∑ x ∈ S, deg G Sᶜ x) = mass G univ := by
  have h := sum_sdiff (f := deg G univ) (subset_univ S)
  change ∑ x ∈ Sᶜ, deg G univ x + ∑ x ∈ S, deg G univ x = mass G univ at h
  simp_rw [← deg_partition G S] at h
  rw [sum_add_distrib, sum_add_distrib, cross_flip G Sᶜ S] at h
  unfold mass at *
  omega

end

variable [Fintype V]

lemma deg_univ (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    deg G univ x = G.degree x := by
  have h : nb G univ x = G.neighborFinset x := by ext; simp
  rw [deg, h, card_neighborFinset_eq_degree]

lemma mass_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G univ = 2 * G.edgeFinset.card := by
  unfold mass
  simp_rw [deg_univ]
  exact G.sum_degrees_eq_twice_card_edges

end TreeCycle
