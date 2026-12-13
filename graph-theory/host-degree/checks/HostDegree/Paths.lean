import TreeCycle.Rotation
import Mathlib.Combinatorics.SimpleGraph.Hasse
import HostDegree.Blocks

/-! Longest paths, endpoint rotation, and the partition into small red components. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {p q : List V} {h n L : ℕ}

/-- Ordinary subgraph containment, with the standard path on Fin n. -/
lemma has_path (hc : p.IsChain G.Adj) (hn : p.Nodup) (hl : n ≤ p.length) :
    pathGraph n ⊑ G := by
  let f : Fin n → V := fun i => p.get ⟨i.val,lt_of_lt_of_le i.isLt hl⟩
  have step (i j : Fin n) (e : i.val+1 = j.val) : G.Adj (f i) (f j) := by
    have ok := lt_of_lt_of_le j.isLt hl
    have h := hc.getElem i.val (show i.val+1 < p.length by omega)
    simpa only [f,List.get_eq_getElem,e] using h
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro i j e
    rcases pathGraph_adj.mp e with he|he
    · exact step i j he
    exact (step j i he).symm
  · intro i j he
    have eq := List.nodup_iff_injective_get.mp hn (show f i = f j from he)
    exact Fin.ext (congrArg (fun a : Fin p.length => a.val) eq)

/-- A longest simple path in the graph induced by S. -/
structure LongPath (G : SimpleGraph V) (S : Finset V) (p : List V) : Prop where
  nd : p.Nodup
  chain : p.IsChain G.Adj
  sub : p.toFinset ⊆ S
  longest : ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.toFinset ⊆ S → q.length ≤ p.length

lemma longest_path (G : SimpleGraph V) (hs : S.Nonempty) :
    ∃ p x y, LongPath G S p ∧ Route G p x y := by
  let P (k : ℕ) := ∃ p : List V, p.Nodup ∧ p.IsChain G.Adj ∧ p.toFinset ⊆ S ∧ p.length = k
  have hb (k) (h : P k) : k ≤ S.card := by
    obtain ⟨p,hn,_,hs,rfl⟩ := h
    rw [← List.toFinset_card_of_nodup hn]
    exact card_le_card hs
  obtain ⟨a,ha⟩ := hs
  have h1 : P 1 := ⟨[a],by simp,by simp,by simpa,rfl⟩
  obtain ⟨p,hn,hc,hp,he⟩ := Nat.findGreatest_spec (P := P) (hb 1 h1) h1
  have mx : LongPath G S p := by
    refine ⟨hn,hc,hp,?_⟩
    intro q hn' hc' hq'
    have hh : P q.length := ⟨q,hn',hc',hq',rfl⟩
    rw [he]
    exact Nat.le_findGreatest (P := P) (hb _ hh) hh
  have ne : p ≠ [] := by
    have := mx.longest [a] (by simp) (by simp) (by simpa)
    rintro rfl
    simp at this
  exact ⟨p,p.head ne,p.getLast ne,mx,hc,List.head?_eq_some_head ne,
    List.getLast?_eq_some_getLast ne⟩

lemma LongPath.perm (h : LongPath G S p) (hp : q.Perm p) (hc : q.IsChain G.Adj) :
    LongPath G S q := by
  refine ⟨hp.nodup_iff.mpr h.nd,hc,by rw [same_set hp]; exact h.sub,?_⟩
  rw [hp.length_eq]
  exact h.longest

lemma LongPath.head_closed (h : LongPath G S p) (hx : p.head? = some x)
    (hy : y ∈ S) (e : G.Adj x y) : y ∈ p.toFinset := by
  by_contra no
  have nd : (y :: p).Nodup := List.nodup_cons.mpr ⟨by simpa using no,h.nd⟩
  have chain : (y :: p).IsChain G.Adj := by
    apply h.chain.cons
    intro v hv
    rw [hx] at hv
    obtain rfl : x = v := by simpa using hv
    exact e.symm
  have sub : (y :: p).toFinset ⊆ S := by
    rw [List.toFinset_cons]
    exact insert_subset hy h.sub
  have := h.longest _ nd chain sub
  simp at this

lemma LongPath.head_degree (h : LongPath G S p) (hx : p.head? = some x)
    (hd : ∀ w ∈ S, L ≤ deg G S w) : L ≤ deg G p.toFinset x := by
  have hm : x ∈ p := List.mem_of_mem_head? hx
  refine le_trans (hd x (h.sub (List.mem_toFinset.mpr hm))) (card_le_card ?_)
  intro y hy
  obtain ⟨hys,e⟩ := mem_nb.mp hy
  exact mem_nb.mpr ⟨h.head_closed hx hys e,e⟩

lemma LongPath.close (h : LongPath G S p) (hr : Route G p x y)
    (hd : ∀ w ∈ S, L ≤ deg G S w) (hl : p.length ≤ 2*L) (ht : 3 ≤ p.length) :
    ∃ q, q.Perm p ∧ Circuit G q := by
  have dx := h.head_degree hr.first hd
  have dy := (h.perm (List.reverse_perm p) hr.rev.chain).head_degree hr.rev.first hd
  rw [same_set (List.reverse_perm p)] at dy
  by_contra! no
  have hn : ∀ q, q.Perm p → ∀ u, Route G q u y → ¬G.Adj y u := by
    intro q hp u hr' he
    exact no q hp (hr'.circuit (hp.nodup_iff.mpr h.nd) (by rw [hp.length_eq]; exact ht) he)
  have := (hr.blocked h.nd y hn).2 rfl
  omega

lemma two_ends (hr : Route G p x y) (hl : p.length < 3) {v : V} (hv : v ∈ p) :
    v = x ∨ v = y := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hr.first
  have he := hr.last
  cases l with
  | nil => simp_all
  | cons a r =>
    have : r = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
    subst r
    simpa [show a = y by simpa using he] using hv

/-- When its order is at most twice the minimum degree, every longest
path fills a whole component. -/
lemma LongPath.closed (h : LongPath G S p) (hr : Route G p x y)
    (hd : ∀ w ∈ S, L ≤ deg G S w) (hl : p.length ≤ 2*L) :
    ∀ v ∈ p.toFinset, ∀ u ∈ S, G.Adj v u → u ∈ p.toFinset := by
  intro v hv u hu e
  have hvp := List.mem_toFinset.mp hv
  by_cases ht : 3 ≤ p.length
  · obtain ⟨q,hq,hc⟩ := h.close hr hd hl ht
    obtain ⟨l,hr',hc'⟩ := hc.start (hq.mem_iff.mpr hvp)
    have hp := hr'.perm.symm.trans hq
    rw [← same_set hp]
    exact (h.perm hp hc'.chain).head_closed rfl hu e
  rcases two_ends hr (by omega) hvp with rfl|rfl
  · exact h.head_closed hr.first hu e
  rw [← same_set (List.reverse_perm p)]
  exact (h.perm (List.reverse_perm p) hr.rev.chain).head_closed hr.rev.first hu e

structure Pieces (G : SimpleGraph V) (S : Finset V) (h : ℕ) (b : V → V) : Prop where
  labels : ∀ x ∈ S, b x ∈ S
  small : ∀ x ∈ S, (part b S x).card ≤ h
  internal : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → b x = b y

lemma close_piece (hs : A ⊆ S) (hm : x ∈ A) (ha : A.card ≤ h)
    (hc : ∀ v ∈ A, ∀ u ∈ S, G.Adj v u → u ∈ A)
    (hr : ∃ b, Pieces G (S \ A) h b) : ∃ b, Pieces G S h b := by
  obtain ⟨b,hb⟩ := hr
  let f (v : V) := if v ∈ A then x else b v
  have fst (v) (hv : v ∈ A) : f v = x := if_pos hv
  have snd (v) (hv : v ∉ A) : f v = b v := if_neg hv
  have ne (v) (hv : v ∈ S) (no : v ∉ A) : b v ≠ x := by
    intro e
    have := (mem_sdiff.mp (hb.labels v (mem_sdiff.mpr ⟨hv,no⟩))).2
    exact this (e.symm ▸ hm)
  refine ⟨f,?_,?_,?_⟩
  · intro v hv
    by_cases h : v ∈ A
    · rw [fst v h]
      exact hs hm
    rw [snd v h]
    exact (mem_sdiff.mp (hb.labels v (mem_sdiff.mpr ⟨hv,h⟩))).1
  · intro v hv
    by_cases h : v ∈ A
    · refine le_trans (card_le_card ?_) ha
      intro u hu
      obtain ⟨hus,eu⟩ := mem_part.mp hu
      by_contra no
      rw [snd u no,fst v h] at eu
      exact ne u hus no eu
    refine le_trans (card_le_card ?_) (hb.small v (mem_sdiff.mpr ⟨hv,h⟩))
    intro u hu
    obtain ⟨hus,eu⟩ := mem_part.mp hu
    have no : u ∉ A := by
      intro hh
      rw [fst u hh,snd v h] at eu
      exact ne v hv h eu.symm
    rw [snd u no,snd v h] at eu
    exact mem_part.mpr ⟨mem_sdiff.mpr ⟨hus,no⟩,eu⟩
  · intro v hv u hu e
    by_cases h : v ∈ A
    · rw [fst v h,fst u (hc v h u hu e)]
    have no : u ∉ A := fun g => h (hc u g v hv e.symm)
    rw [snd v h,snd u no]
    exact hb.internal v (mem_sdiff.mpr ⟨hv,h⟩) u (mem_sdiff.mpr ⟨hu,no⟩) e

lemma retain_degree (hd : ∀ v ∈ S, L ≤ deg G S v)
    (hc : ∀ v ∈ A, ∀ u ∈ S, G.Adj v u → u ∈ A) :
    ∀ v ∈ S \ A, L ≤ deg G (S \ A) v := by
  intro v hv
  obtain ⟨hvs,hva⟩ := mem_sdiff.mp hv
  refine le_trans (hd v hvs) (card_le_card ?_)
  intro u hu
  obtain ⟨hus,e⟩ := mem_nb.mp hu
  exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨hus,fun hm => hva (hc u hm v hvs e.symm)⟩,e⟩

/-- A path-free graph with the required internal degree splits into parts
of order at most h, with no edge between distinct parts. -/
theorem path_partition (hn : ¬pathGraph (h+1) ⊑ G)
    (hl : h ≤ 2*L) (hd : ∀ x ∈ S, L ≤ deg G S x) :
    ∃ b, Pieces G S h b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨id,by simp,by simp,by simp⟩
    obtain ⟨p,x,y,hp,hr⟩ := longest_path G hs
    have small : p.length ≤ h := by
      by_contra! gt
      exact hn (has_path hp.chain hp.nd gt)
    have hc := hp.closed hr hd (small.trans hl)
    have hx := List.mem_toFinset.mpr hr.left
    have ss : S \ p.toFinset ⊂ S :=
      ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hp.sub hx))).2 hx⟩
    exact close_piece hp.sub hx (by rw [List.toFinset_card_of_nodup hp.nd]; exact small)
      hc (ih _ ss (retain_degree hd hc))

end HostDegree
