import TreeCycle.Base
import TreeCycle.External.ErdosGallai
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Rotate

/-!
A cycle is recorded without repeating the starting vertex.
We move back and forth between this representation and Mathlib's Walk.IsCycle.
Route only records endpoints and adjacency. Simplicity is kept as a separate
hypothesis so concatenation requires just the joining edge.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V}
variable {p q C D : List V} {x y z w : V}

structure Route (G : SimpleGraph V) (p : List V) (x y : V) : Prop where
  chain : p.IsChain G.Adj
  first : p.head? = some x
  last : p.getLast? = some y

structure Circuit (G : SimpleGraph V) (C : List V) : Prop where
  nd : C.Nodup
  chain : C.IsChain G.Adj
  three : 3 ≤ C.length
  close : ∀ a ∈ C.getLast?, ∀ b ∈ C.head?, G.Adj a b

structure Longest (G : SimpleGraph V) (C : List V) : Prop extends Circuit G C where
  maximal : ∀ D, Circuit G D → D.length ≤ C.length

def HasCycle (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = m

lemma Route.ne (h : Route G p x y) : p ≠ [] := by
  intro e
  simpa [e] using h.first

lemma Route.left (h : Route G p x y) : x ∈ p := List.mem_of_mem_head? h.first
lemma Route.right (h : Route G p x y) : y ∈ p := List.mem_of_mem_getLast? h.last

lemma single (G : SimpleGraph V) (x : V) : Route G [x] x x :=
  ⟨by simp, rfl, rfl⟩

lemma Route.rev (h : Route G p x y) : Route G p.reverse y x :=
  ⟨UnsolvedMath.LongCycle.chain_reverse h.chain, by simpa using h.last, by simpa using h.first⟩

lemma Route.join (hp : Route G p x y) (hq : Route G q z w) (he : G.Adj y z) :
    Route G (p ++ q) x w :=
  ⟨UnsolvedMath.LongCycle.chain_append hp.chain hq.chain hp.last hq.first he,
    by rw [List.head?_append_of_ne_nil _ hp.ne, hp.first],
    by rw [List.getLast?_append_of_ne_nil _ hq.ne, hq.last]⟩

lemma Route.circuit (h : Route G p x y) (hn : p.Nodup) (ht : 3 ≤ p.length)
    (he : G.Adj y x) : Circuit G p := by
  refine ⟨hn, h.chain, ht, ?_⟩
  intro a ha b hb
  rw [h.last] at ha
  rw [h.first] at hb
  exact (by simpa using ha : y = a) ▸ (by simpa using hb : x = b) ▸ he

lemma Circuit.hasCycle (h : Circuit G C) : HasCycle G C.length :=
  UnsolvedMath.LongCycle.cycle_of_list h.nd h.chain h.three h.close

lemma support_chain {a b : V} (p : G.Walk a b) : p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    rw [Walk.support_cons]
    apply ih.cons
    intro t ht
    rw [List.head?_eq_some_head p.support_ne_nil, p.head_support] at ht
    exact (by simpa using ht : y = t) ▸ h

lemma of_walk {a : V} (p : G.Walk a a) (h : p.IsCycle) :
    ∃ C, Circuit G C ∧ C.length = p.length := by
  obtain ⟨ht, hl⟩ := Walk.isCycle_iff_isPath_tail_and_le_length.mp h
  cases p with
  | nil => simp at hl
  | @cons x y z he p =>
    have hpath : p.IsPath := by simpa using ht
    have hlen : p.support.length = (Walk.cons he p).length := p.length_support
    refine ⟨p.support, ⟨hpath.support_nodup, support_chain p, hlen.symm ▸ hl, ?_⟩, hlen⟩
    intro a ha b hb
    rw [List.head?_eq_some_head p.support_ne_nil, p.head_support] at hb
    rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support] at ha
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    subst a b
    exact he

lemma Circuit.swap (h : Circuit G (p ++ q)) : Circuit G (q ++ p) := by
  by_cases hp : p = []
  · simpa [hp] using h
  by_cases hq : q = []
  · simpa [hq] using h
  obtain ⟨h₁, h₂, hj⟩ := List.isChain_append.mp h.chain
  have hc := h.close
  rw [List.getLast?_append_of_ne_nil _ hq, List.head?_append_of_ne_nil _ hp] at hc
  refine ⟨List.nodup_append_comm.mp h.nd, List.isChain_append.mpr ⟨h₂,h₁,hc⟩,
    by simpa [add_comm] using h.three, ?_⟩
  rw [List.head?_append_of_ne_nil _ hq, List.getLast?_append_of_ne_nil _ hp]
  exact hj

lemma Circuit.start (h : Circuit G C) (hx : x ∈ C) :
    ∃ l, List.IsRotated C (x :: l) ∧ Circuit G (x :: l) := by
  obtain ⟨p, q, rfl, _⟩ := List.eq_append_cons_of_mem hx
  exact ⟨q ++ p, List.isRotated_append (l := p) (l' := x :: q), h.swap⟩

lemma Circuit.finish (h : Circuit G C) (hx : x ∈ C) :
    ∃ l, List.IsRotated C (l ++ [x]) ∧ Circuit G (l ++ [x]) := by
  obtain ⟨l, hr, hd⟩ := h.start hx
  exact ⟨l, hr.trans (List.isRotated_append (l := [x]) (l' := l)),
    Circuit.swap (p := [x]) (q := l) hd⟩

variable [DecidableEq V]

lemma same_set (h : List.Perm p q) : p.toFinset = q.toFinset := by
  ext a
  simpa using h.mem_iff (a := a)

lemma Circuit.card (h : Circuit G C) : C.toFinset.card = C.length :=
  List.toFinset_card_of_nodup h.nd

lemma head_at_last (hl : D.getLast? = some x) :
    D.head? = some (D.formPerm x) := by
  cases D with
  | nil => simp at hl
  | cons a l =>
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hl
    rw [← hl, List.formPerm_apply_getLast]
    rfl

lemma Circuit.fromLast (h : Circuit G C) (hr : List.IsRotated C D)
    (hl : D.getLast? = some x) : D.head? = some (C.formPerm x) := by
  rw [List.formPerm_eq_of_isRotated h.nd hr]
  exact head_at_last hl

lemma Circuit.after (h : Circuit G C) (hx : x ∈ C) :
    ∃ D, List.IsRotated C D ∧ D.Nodup ∧ Route G D (C.formPerm x) x := by
  obtain ⟨l,hr,hd⟩ := h.finish hx
  have he : (l ++ [x]).getLast? = some x := by simp
  exact ⟨_, hr, hd.nd, hd.chain, h.fromLast hr he, he⟩

lemma Circuit.step (h : Circuit G C) (hx : x ∈ C) : G.Adj x (C.formPerm x) := by
  obtain ⟨l,hr,hd⟩ := h.finish hx
  have he : (l ++ [x]).getLast? = some x := by simp
  exact hd.close _ he _ (h.fromLast hr he)

lemma Circuit.cut (h : Circuit G C) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    ∃ p q, List.IsRotated C (p ++ q) ∧ (p ++ q).Nodup ∧
      Route G p (C.formPerm x) y ∧ Route G q (C.formPerm y) x := by
  obtain ⟨l,hr,hd⟩ := h.finish hx
  have hym := hr.perm.mem_iff.mp hy
  have hy' : y ∈ l := by simpa [Ne.symm hne] using hym
  obtain ⟨s,t,rfl,_⟩ := List.eq_append_cons_of_mem hy'
  let p := s ++ [y]
  let q := t ++ [x]
  have e : (s ++ y :: t) ++ [x] = p ++ q := by simp [p,q]
  rw [e] at hd hr
  have hp : p.getLast? = some y := by simp [p]
  have hq : q.getLast? = some x := by simp [q]
  have pn : p ≠ [] := by simp [p]
  have qn : q ≠ [] := by simp [q]
  have hp' := h.fromLast hr (x := x) (by rw [List.getLast?_append_of_ne_nil _ qn, hq])
  have hq' := h.fromLast (hr.trans List.isRotated_append) (x := y)
    (by rw [List.getLast?_append_of_ne_nil _ pn, hp])
  rw [List.head?_append_of_ne_nil _ pn] at hp'
  rw [List.head?_append_of_ne_nil _ qn] at hq'
  have hh := List.isChain_append.mp hd.chain
  exact ⟨p,q,hr,hd.nd,⟨hh.1,hp',hp⟩,⟨hh.2.1,hq',hq⟩⟩

lemma sum_step (C : List V) (f : V → ℕ) :
    ∑ x ∈ C.toFinset, f (C.formPerm x) = ∑ x ∈ C.toFinset, f x := by
  apply sum_bij' (fun x _ => C.formPerm x) (fun y _ => C.formPerm.symm y)
  · intro x hx
    exact List.mem_toFinset.mpr (List.formPerm_apply_mem_of_mem (List.mem_toFinset.mp hx))
  · intro y hy
    apply List.mem_toFinset.mpr
    apply List.mem_of_formPerm_apply_mem
    simp [List.mem_toFinset.mp hy]
  · intros; simp
  · intros; simp
  · intros; rfl

lemma longest_exists [Fintype V] (h : Circuit G C) :
    ∃ D, Longest G D ∧ C.length ≤ D.length := by
  let P (k : ℕ) := ∃ l, Circuit G l ∧ l.length = k
  have hbound : ∀ {l}, Circuit G l → l.length ≤ Fintype.card V :=
    fun {l} hl => hl.card ▸ l.toFinset.card_le_univ
  have hc : P C.length := ⟨C,h,rfl⟩
  obtain ⟨D,hd,he⟩ := Nat.findGreatest_spec (P := P) (hbound h) hc
  refine ⟨D,⟨hd,?_⟩,?_⟩
  · intro l hl
    rw [he]
    exact Nat.le_findGreatest (P := P) (hbound hl) ⟨l,hl,rfl⟩
  · rw [he]
    exact Nat.le_findGreatest (P := P) (hbound h) hc

end TreeCycle
