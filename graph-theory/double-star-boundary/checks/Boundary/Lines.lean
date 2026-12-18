import Boundary.Partners

/-! The points of the underlying seven-element set are the maximum
independent sets. The two sets containing a vertex give its label. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : ℕ}
variable {x y z : V} {A B : Finset V}

def lines (G : SimpleGraph V) (q : ℕ) : Finset (Finset V) :=
  univ.filter (fun S => Stable G S ∧ 6*q ≤ S.card)

@[simp] lemma mem_lines {S : Finset V} :
    S ∈ lines G q ↔ Stable G S ∧ 6*q ≤ S.card := by simp [lines]

def pencil (G : SimpleGraph V) (q : ℕ) (x : V) : Finset ↥(lines G q) :=
  univ.filter (fun S => x ∈ S.val)

@[simp] lemma mem_pencil {S : ↥(lines G q)} :
    S ∈ pencil G q x ↔ x ∈ S.val := by simp [pencil]

lemma Sides.line_size (s : Sides G x A B) (h : Exact G q) :
    (cell G x ∪ A).card = 6*q := by
  rw [card_union_of_disjoint ((cell_disjoint G x).mono_right s.sub),s.card h,h.cell_card]
  omega

lemma Sides.line (s : Sides G x A B) (h : Exact G q) :
    cell G x ∪ A ∈ lines G q := by
  refine mem_lines.mpr ⟨?_,le_of_eq (s.line_size h).symm⟩
  intro a ha b hb e
  rcases mem_union.mp ha with ca | la <;> rcases mem_union.mp hb with cb | lb
  · exact cell_miss cb ((Boundary.transfer ca).mpr e)
  · exact (mem_shell.mp (s.sub lb)).1 ((Boundary.transfer ca).mpr e)
  · exact (mem_shell.mp (s.sub la)).1 ((Boundary.transfer cb).mpr e.symm)
  · exact s.left _ la _ lb e

lemma Sides.distinct (s : Sides G x A B) (h : Exact G q) :
    cell G x ∪ A ≠ cell G x ∪ B := by
  have := s.card h
  have := h.pos
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  intro eq
  have mem : u ∈ cell G x ∪ B := eq ▸ mem_union_right _ hu
  rcases mem_union.mp mem with cu|bu
  · exact disjoint_left.mp (cell_disjoint G x) cu (s.sub hu)
  exact disjoint_left.mp s.sep hu bu

lemma Sides.cap_inter (s : Sides G x A B) (h : Exact G q) {S : Finset V}
    (stable : Stable G S) (b : (S ∩ B).Nonempty) : (S ∩ A).card ≤ q := by
  obtain ⟨y,hy⟩ := b
  obtain ⟨ys,yb⟩ := mem_inter.mp hy
  have sub : S ∩ A ⊆ A \ nb G A y := by
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_inter.mp hu).2,
      fun edge => stable y ys u (mem_inter.mp hu).1 (mem_nb.mp edge).2⟩
  have le := card_le_card sub
  have d := s.flip.cross h yb
  unfold deg at d
  rw [card_sdiff_of_subset (nb_sub G A y),d,s.card h] at le
  omega

lemma Sides.exhaust (s : Sides G x A B) (h : Exact G q) {S : Finset V}
    (line : S ∈ lines G q) (hx : x ∈ S) :
    S = cell G x ∪ A ∨ S = cell G x ∪ B := by
  obtain ⟨stable,sz⟩ := mem_lines.mp line
  have sub : S ⊆ cell G x ∪ (S ∩ A ∪ S ∩ B) := by
    intro u hu
    have out : u ∈ (nb G univ x)ᶜ :=
      mem_compl.mpr (fun e => stable x hx u hu (mem_nb.mp e).2)
    rw [← cell_split,← s.cover,mem_union,mem_union] at out
    simp only [mem_union,mem_inter,hu,true_and]
    exact out
  by_cases a : (S ∩ A).Nonempty
  · by_cases b : (S ∩ B).Nonempty
    · have le := (card_le_card sub).trans (card_union_le _ _)
      have := s.cap_inter h stable b
      have := s.flip.cap_inter h stable a
      have := card_union_le (S ∩ A) (S ∩ B)
      rw [h.cell_card] at le
      have := h.pos
      omega
    rw [not_nonempty_iff_eq_empty.mp b,union_empty] at sub
    exact Or.inl (eq_of_subset_of_card_le
      (sub.trans (union_subset_union (Subset.rfl) inter_subset_right)) ((s.line_size h).trans_le sz))
  rw [not_nonempty_iff_eq_empty.mp a,empty_union] at sub
  exact Or.inr (eq_of_subset_of_card_le
    (sub.trans (union_subset_union (Subset.rfl) inter_subset_right)) ((s.flip.line_size h).trans_le sz))

lemma Exact.pencil_card (h : Exact G q) (x : V) : (pencil G q x).card = 2 := by
  obtain ⟨A,B,s⟩ := h.sides x
  let a : ↥(lines G q) := ⟨cell G x ∪ A,s.line h⟩
  let b : ↥(lines G q) := ⟨cell G x ∪ B,s.flip.line h⟩
  apply card_eq_two.mpr
  refine ⟨a,b,fun eq => s.distinct h (congrArg Subtype.val eq),?_⟩
  ext u
  rw [mem_insert,mem_singleton,mem_pencil]
  constructor
  · intro hx
    exact (s.exhaust h u.property hx).imp Subtype.ext Subtype.ext
  rintro (rfl|rfl) <;> exact mem_union_left _ (cell_self G x)

lemma Exact.line_card (h : Exact G q) (S : ↥(lines G q)) : S.val.card = 6*q := by
  have le := (mem_lines.mp S.property).2
  have := h.pos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.val.card by omega)
  obtain ⟨A,B,s⟩ := h.sides x
  rcases s.exhaust h S.property hx with e|e
  · rw [e,s.line_size h]
  rw [e,s.flip.line_size h]

/-- Count incident pairs of a vertex and a line. -/
theorem Exact.seven (h : Exact G q) : Fintype.card ↥(lines G q) = 7 := by
  have col (S : ↥(lines G q)) : (∑ x : V, if x ∈ S.val then 1 else 0) = 6*q := by
    rw [← card_filter]
    have eq : (univ.filter fun x => x ∈ S.val) = S.val := by ext; simp
    rw [eq,h.line_card]
  have all : (∑ x : V, (pencil G q x).card) = Fintype.card V * 2 := by
    simp only [h.pencil_card,sum_const,card_univ,smul_eq_mul]
  simp only [pencil, card_filter] at all
  rw [sum_comm] at all
  simp only [col,sum_const,smul_eq_mul,card_univ,h.size] at all
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (show 0 < 6 by decide) h.pos)
  rw [all]
  ring

theorem Exact.adjacency (h : Exact G q) (x y : V) :
    G.Adj x y ↔ Disjoint (pencil G q x) (pencil G q y) := by
  rw [Finset.disjoint_left]
  constructor
  · intro e S hx hy
    exact (mem_lines.mp S.property).1 _ (mem_pencil.mp hx) _ (mem_pencil.mp hy) e
  intro apart
  by_contra miss
  obtain ⟨A,B,s⟩ := h.sides x
  have out : y ∈ (nb G univ x)ᶜ := mem_compl.mpr (fun e => miss (mem_nb.mp e).2)
  rw [← cell_split,← s.cover,← union_assoc,mem_union] at out
  rcases out with left|right
  · exact apart (a := ⟨_,s.line h⟩) (mem_pencil.mpr (mem_union_left _ (cell_self _ _)))
      (mem_pencil.mpr left)
  exact apart (a := ⟨_,s.flip.line h⟩) (mem_pencil.mpr (mem_union_left _ (cell_self _ _)))
    (mem_pencil.mpr (mem_union_right _ right))

end Boundary
