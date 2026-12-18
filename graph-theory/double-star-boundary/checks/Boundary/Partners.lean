import Boundary.Shell

/-! Missing pairs between the two sides pair up whole twin classes.
That identity at two different roots fixes every class size. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : ℕ}
variable {x y z : V} {A B : Finset V}

/-- Two opposite nonneighbors have exactly the same neighbors among
the neighbors of x. -/
lemma Sides.opposite_rows (s : Sides G x A B) (h : Exact G q) (hy : y ∈ A)
    (hz : z ∈ B) (miss : ¬G.Adj y z) :
    nb G (nb G univ x) y = nb G (nb G univ x) z := by
  let S := nb G (nb G univ y) z
  have common : S.card = 6*q := h.meet y z miss (s.separate h hy hz)
  have sub : S ⊆ nb G univ x := by
    intro w hw
    obtain ⟨yw,zw⟩ := mem_common.mp hw
    by_contra ne
    have bad := mem_compl.mpr ne
    rw [← cell_split,mem_union,← s.cover,mem_union] at bad
    rcases bad with hw|hw|hw
    · exact (mem_shell.mp (s.sub hy)).1 ((Boundary.transfer hw).mpr yw.symm)
    · exact s.left _ hy _ hw yw
    · exact s.right _ hz _ hw zw
  have l : S = nb G (nb G univ x) y := by
    apply eq_of_subset_of_card_le
    · exact fun _ hw => mem_nb.mpr ⟨sub hw,(mem_common.mp hw).1⟩
    exact le_of_eq ((h.into_center (s.sub hy)).trans common.symm)
  have r : S = nb G (nb G univ x) z := by
    apply eq_of_subset_of_card_le
    · exact fun _ hw => mem_nb.mpr ⟨sub hw,(mem_common.mp hw).2⟩
    exact le_of_eq ((h.into_center (s.flip.sub hz)).trans common.symm)
  exact l.symm.trans r

/-- On the same side, those rows distinguish twin classes. -/
lemma Sides.same_rows (s : Sides G x A B) (h : Exact G q) (hy : y ∈ A) (hz : z ∈ A)
    (eq : nb G (nb G univ x) y = nb G (nb G univ x) z) :
    nb G univ y = nb G univ z := by
  by_contra diff
  have size := h.meet y z (s.left _ hy _ hz) diff
  have sub : nb G (nb G univ x) y ⊆ nb G (nb G univ y) z := by
    intro w hw
    exact mem_common.mpr ⟨(mem_common.mp hw).2,(mem_common.mp (eq ▸ hw)).2⟩
  have same := eq_of_subset_of_card_le sub
    (le_of_eq (size.trans (h.into_center (s.sub hy)).symm))
  obtain ⟨w,wb,yw,zw⟩ := s.common h hy hz
  have hw : w ∈ nb G (nb G univ y) z := mem_common.mpr ⟨yw,zw⟩
  rw [← same] at hw
  exact (mem_shell.mp (s.flip.sub wb)).1 (mem_common.mp hw).1

lemma Sides.partner (s : Sides G x A B) (h : Exact G q) (hy : y ∈ A) (hz : z ∈ B)
    (miss : ¬G.Adj y z) :
    A \ nb G A z = cell G y := by
  ext w
  constructor
  · intro hw
    obtain ⟨wa,ne⟩ := mem_sdiff.mp hw
    have m : ¬G.Adj w z := fun e => ne (mem_nb.mpr ⟨wa,e.symm⟩)
    exact mem_cell.mpr (s.same_rows h hy wa
      ((s.opposite_rows h hy hz miss).trans (s.opposite_rows h wa hz m).symm))
  intro hw
  exact mem_sdiff.mpr ⟨s.whole h hy hw,
    fun e => miss ((Boundary.transfer hw).mpr (mem_nb.mp e).2.symm)⟩

lemma Sides.small_root (s : Sides G x A B) (h : Exact G q)
    (small : (cell G x).card < 3*q) (hy : y ∈ A) :
    (cell G x).card + 2*(cell G y).card = 3*q := by
  have sz := s.size h
  have balance := s.balance h
  have lt : (nb G B y).card < B.card := by
    change deg G B y < B.card
    rw [s.cross h hy]
    omega
  obtain ⟨z,hz⟩ := sdiff_nonempty_of_card_lt_card lt
  obtain ⟨zb,ne⟩ := mem_sdiff.mp hz
  have yz : ¬G.Adj y z := fun e => ne (mem_nb.mpr ⟨zb,e⟩)
  rw [← s.partner h hy zb yz,card_sdiff_of_subset (nb_sub G A z)]
  have le := s.flip.cross h zb
  unfold deg at le
  omega

lemma Exact.small_root (h : Exact G q) (small : (cell G x).card < 3*q)
    (hy : y ∈ shell G x) :
    (cell G x).card + 2*(cell G y).card = 3*q := by
  obtain ⟨A,B,s⟩ := h.sides x
  rw [← s.cover,mem_union] at hy
  exact hy.elim (s.small_root h small) (s.flip.small_root h small)

lemma Exact.strict (h : Exact G q) (x : V) : (cell G x).card < 3*q := by
  have pos := h.pos
  obtain ⟨A,B,s⟩ := h.sides x
  have big := s.large h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  have cy := h.cap y
  obtain ⟨z,hz⟩ := sdiff_nonempty_of_card_lt_card
    (show (cell G y).card < A.card by omega)
  obtain ⟨za,diff⟩ := mem_sdiff.mp hz
  have sep : Disjoint (cell G y) (cell G z) := by
    refine disjoint_left.mpr ?_
    intro w wy wz
    exact diff (mem_cell.mpr ((mem_cell.mp wy).trans (mem_cell.mp wz).symm))
  have le := card_le_card (union_subset (s.whole h hy) (s.whole h za))
  rw [card_union_of_disjoint sep] at le
  have := s.size h
  have small : (cell G y).card < 3*q ∨ (cell G z).card < 3*q := by omega
  rcases small with u|u
  · have := h.small_root u (shell_symm (s.sub hy))
    omega
  have := h.small_root u (shell_symm (s.sub za))
  omega

theorem Exact.cell_card (h : Exact G q) (x : V) : (cell G x).card = q := by
  obtain ⟨y,hy⟩ := h.has_shell x
  have := h.small_root (h.strict x) hy
  have := h.small_root (h.strict y) (shell_symm hy)
  omega

theorem Sides.card (s : Sides G x A B) (h : Exact G q) : A.card = 5*q := by
  have := s.size h
  have := h.cell_card x
  omega

end Boundary
