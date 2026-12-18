import Boundary.Equality

/-! Work before collapsing twins. The shell of x consists of all vertices
that miss x but have a different open neighborhood. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : ℕ}
variable {x y z : V} {A B : Finset V}

def cell (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter (fun y => nb G univ x = nb G univ y)

def shell (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter (fun y => ¬G.Adj x y ∧ nb G univ x ≠ nb G univ y)

@[simp] lemma mem_cell : y ∈ cell G x ↔ nb G univ x = nb G univ y := by
  simp [cell]

@[simp] lemma mem_shell :
    y ∈ shell G x ↔ ¬G.Adj x y ∧ nb G univ x ≠ nb G univ y := by
  simp [shell]

lemma shell_symm (hy : y ∈ shell G x) : x ∈ shell G y := by
  obtain ⟨ne,d⟩ := mem_shell.mp hy
  exact mem_shell.mpr ⟨fun e => ne e.symm,d.symm⟩

lemma transfer (hy : y ∈ cell G x) : G.Adj x z ↔ G.Adj y z := by
  have iff : z ∈ nb G univ x ↔ z ∈ nb G univ y := by rw [mem_cell.mp hy]
  simpa using iff

lemma cell_miss (hy : y ∈ cell G x) : ¬G.Adj x y :=
  fun e => (transfer hy |>.mp e).ne rfl

lemma cell_shell (hy : y ∈ shell G x) (hz : z ∈ cell G y) : z ∈ shell G x := by
  obtain ⟨ne,d⟩ := mem_shell.mp hy
  exact mem_shell.mpr ⟨fun e => ne ((transfer hz).mpr e.symm).symm,
    fun h => d (h.trans (mem_cell.mp hz).symm)⟩

lemma cell_self (G : SimpleGraph V) (x : V) : x ∈ cell G x := mem_cell.mpr rfl

lemma cell_disjoint (G : SimpleGraph V) (x : V) : Disjoint (cell G x) (shell G x) :=
  disjoint_left.mpr fun _ h k => (mem_shell.mp k).2 (mem_cell.mp h)

lemma cell_split (G : SimpleGraph V) (x : V) :
    cell G x ∪ shell G x = (nb G univ x)ᶜ := by
  ext y
  simp only [mem_union,mem_cell,mem_shell,mem_compl,mem_nb,mem_univ,true_and]
  have : nb G univ x = nb G univ y → ¬G.Adj x y :=
    fun e => cell_miss (mem_cell.mpr e)
  tauto

lemma twin_rows (hy : y ∈ cell G x) (S : Finset V) : nb G S x = nb G S y := by
  ext z
  rw [mem_nb,mem_nb,transfer hy]

lemma Exact.shell_size (h : Exact G q) (x : V) :
    (cell G x).card + (shell G x).card = 11*q := by
  have a := h.regular x
  unfold deg at a
  rw [← card_union_of_disjoint (cell_disjoint G x),cell_split,card_compl,h.size,a]
  omega

lemma Exact.cell_small (h : Exact G q) (x : V) : (cell G x).card ≤ 10*q := by
  have pos := h.pos
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nb G univ x).card from
    (by change 0 < deg G univ x; rw [h.regular]; omega))
  rw [← h.regular u]
  apply card_le_card
  intro y hy
  exact mem_nb.mpr ⟨mem_univ _,((transfer hy).mp (mem_nb.mp hu).2).symm⟩

lemma Exact.has_shell (h : Exact G q) (x : V) : (shell G x).Nonempty := by
  apply card_pos.mp
  have := h.pos
  have := h.shell_size x
  have := h.cell_small x
  omega

lemma Exact.into_center (h : Exact G q) (hy : y ∈ shell G x) :
    deg G (nb G univ x) y = 6*q :=
  h.meet x y (mem_shell.mp hy).1 (mem_shell.mp hy).2

lemma Exact.shell_deg (h : Exact G q) (hy : y ∈ shell G x) :
    deg G (shell G x) y = 4*q := by
  have same : nb G (nb G univ x)ᶜ y = nb G (shell G x) y := by
    rw [← cell_split]
    ext z
    simp only [mem_nb,mem_union]
    have miss : z ∈ cell G x → ¬G.Adj y z :=
      fun hz e => (mem_shell.mp hy).1 ((transfer hz).mpr e.symm)
    tauto
  have a := deg_partition G (nb G univ x) y
  rw [h.into_center hy,h.regular] at a
  unfold deg at *
  rw [same] at a
  omega

def Stable (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b

structure Sides (G : SimpleGraph V) (x : V) (A B : Finset V) : Prop where
  cover : A ∪ B = shell G x
  sep : Disjoint A B
  left : Stable G A
  right : Stable G B

lemma Sides.flip (s : Sides G x A B) : Sides G x B A :=
  ⟨by rw [union_comm,s.cover],s.sep.symm,s.right,s.left⟩

lemma Sides.sub (s : Sides G x A B) : A ⊆ shell G x :=
  s.cover ▸ subset_union_left

lemma Sides.transfer (s : Sides G x A B) (hy : y ∈ A) :
    nb G (shell G x) y = nb G B y := by
  rw [← s.cover]
  ext z
  simp only [mem_nb,mem_union]
  have := s.left y hy z
  tauto

lemma Sides.cross (s : Sides G x A B) (h : Exact G q) (hy : y ∈ A) :
    deg G B y = 4*q := by
  rw [← h.shell_deg (s.sub hy)]
  exact congrArg card (s.transfer hy).symm

lemma Sides.balance (s : Sides G x A B) (h : Exact G q) :
    A.card = B.card := by
  have a := sum_congr (s₁ := A) (f := deg G B) rfl (fun _ hu => s.cross h hu)
  have b := sum_congr (s₁ := B) (f := deg G A) rfl (fun _ hu => s.flip.cross h hu)
  rw [cross_flip, b, sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by decide) h.pos) a.symm

lemma Sides.size (s : Sides G x A B) (h : Exact G q) :
    (cell G x).card + 2*A.card = 11*q := by
  have a := h.shell_size x
  rw [← s.cover,card_union_of_disjoint s.sep,← s.balance h] at a
  omega

lemma Sides.large (s : Sides G x A B) (h : Exact G q) :
    4*q ≤ A.card := by
  obtain ⟨y,hy⟩ := h.has_shell x
  rw [← s.cover,mem_union] at hy
  rcases hy with hy|hy
  · rw [s.balance h,← s.cross h hy]
    exact deg_le _ _ _
  rw [← s.flip.cross h hy]
  exact deg_le _ _ _

lemma Exact.cell_cap (h : Exact G q) (s : Sides G x A B) :
    (cell G x).card ≤ 3*q := by
  have := s.large h
  have := s.size h
  omega

/-- No shortest-cycle argument is needed. Fix a. The vertices sharing a
neighbor with a inside the shell form one side. The others all have
four units of neighbors outside the four units seen by a. -/
theorem Exact.sides (h : Exact G q) (x : V) : ∃ A B, Sides G x A B := by
  let S := shell G x
  obtain ⟨a,ha⟩ := h.has_shell x
  let share := fun y => ∃ w ∈ S, G.Adj a w ∧ G.Adj y w
  let A := S.filter share
  let B := S.filter (fun y => ¬share y)
  have miss {z} (hz : z ∈ S) := (mem_shell.mp hz).1
  refine ⟨A,B,filter_union_filter_not_eq _ _,disjoint_filter_filter_not _ _ _,?_,?_⟩
  · intro u hu v hv uv
    obtain ⟨us,z,zs,az,uz⟩ := mem_filter.mp hu
    obtain ⟨vs,w,ws,aw,vw⟩ := mem_filter.mp hv
    exact h.forbid x a z u v w (miss ha) (miss zs) (miss us) (miss vs) (miss ws)
      az uz.symm uv vw aw.symm
  intro u hu v hv uv
  have avoid (y) (hy : y ∈ B) : nb G S y ⊆ S \ nb G S a := by
    intro z hz
    obtain ⟨zs,yz⟩ := mem_nb.mp hz
    exact mem_sdiff.mpr ⟨zs,fun bad =>
      (mem_filter.mp hy).2 ⟨z,zs,(mem_nb.mp bad).2,yz⟩⟩
  have us := (mem_filter.mp hu).1
  have vs := (mem_filter.mp hv).1
  have d : Disjoint (nb G S u) (nb G S v) := by
    refine disjoint_left.mpr ?_
    intro w uw vw
    exact h.forbid.triangle (miss us) (miss vs) (miss (mem_nb.mp uw).1) uv
      (mem_nb.mp vw).2 (mem_nb.mp uw).2.symm
  have le := card_le_card (union_subset (avoid u hu) (avoid v hv))
  rw [card_union_of_disjoint d,card_sdiff_of_subset (nb_sub G S a)] at le
  have du := h.shell_deg us
  have dv := h.shell_deg vs
  have da := h.shell_deg ha
  have := h.shell_size x
  have := h.pos
  unfold deg at *
  dsimp only [S] at *
  omega

lemma Exact.cap (h : Exact G q) (x : V) : (cell G x).card ≤ 3*q := by
  obtain ⟨_,_,s⟩ := h.sides x
  exact h.cell_cap s

lemma Sides.common (s : Sides G x A B) (h : Exact G q) (hy : y ∈ A) (hz : z ∈ A) :
    ∃ w ∈ B, G.Adj y w ∧ G.Adj z w := by
  have a := s.cross h hy
  have b := s.cross h hz
  have c := s.flip.size h
  have mass := card_union_add_card_inter (nb G B y) (nb G B z)
  have le := card_le_card (union_subset (nb_sub G B y) (nb_sub G B z))
  have := h.pos
  unfold deg at a b
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (nb G B y ∩ nb G B z).card by omega)
  obtain ⟨l,r⟩ := mem_inter.mp hw
  exact ⟨w,(mem_nb.mp l).1,(mem_nb.mp l).2,(mem_nb.mp r).2⟩

lemma Sides.separate (s : Sides G x A B) (h : Exact G q) (hy : y ∈ A) (hz : z ∈ B) :
    nb G univ y ≠ nb G univ z := by
  intro eq
  obtain ⟨w,hw,yw,_⟩ := s.common h hy hy
  exact s.right z hz w hw ((Boundary.transfer (mem_cell.mpr eq)).mp yw)

lemma Sides.whole (s : Sides G x A B) (h : Exact G q) (hy : y ∈ A) :
    cell G y ⊆ A := by
  intro z hz
  have sub := cell_shell (s.sub hy) hz
  rw [← s.cover,mem_union] at sub
  exact sub.resolve_right (fun hzb => s.separate h hy hzb (mem_cell.mp hz))

end Boundary
