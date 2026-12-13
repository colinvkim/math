import Critical.Core

/-! A path with endpoints in a clique and a nonempty interior outside
the clique is an open ear. Absence of such paths says precisely that
each component of the exterior has at most one contact in the clique. -/

open SimpleGraph Finset
open scoped Classical

noncomputable section
namespace TreeCycle

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {m : ℕ}
variable {x y : V} {p C : List V}

private lemma first_hit (S : Finset V) (l : List V) (h : ∃ x ∈ l, x ∈ S) :
    ∃ p x q, l = p ++ x :: q ∧ x ∈ S ∧ ∀ w ∈ p, w ∉ S := by
  induction l with
  | nil => simp at h
  | cons u l ih =>
    by_cases hu : u ∈ S
    · exact ⟨[],u,l,rfl,hu,by simp⟩
    obtain ⟨v,hv,hvs⟩ := h
    obtain ⟨p,x,q,he,hx,hp⟩ :=
      ih ⟨v,(List.mem_cons.mp hv).resolve_left (fun he => hu (he ▸ hvs)),hvs⟩
    exact ⟨u :: p,x,q,by simp [he],hx,by simpa using And.intro hu hp⟩

private lemma last_hit (S : Finset V) (l : List V) (h : ∃ x ∈ l, x ∈ S) :
    ∃ p x q, l = p ++ x :: q ∧ x ∈ S ∧ ∀ w ∈ q, w ∉ S := by
  obtain ⟨p,x,q,he,hx,hp⟩ := first_hit S l.reverse (by simpa using h)
  refine ⟨q.reverse,x,p.reverse,?_,hx,by simpa using hp⟩
  simpa using congrArg List.reverse he

variable [Fintype V] [DecidableEq V]

private lemma Circuit.ear (h : Circuit G C) (h₁ : S.card < C.length)
    (h₂ : Sᶜ.card + 1 < C.length) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ p : List V, p ≠ [] ∧ (∀ w ∈ p, w ∉ S) ∧
      ((x :: p) ++ [y]).Nodup ∧ ((x :: p) ++ [y]).IsChain G.Adj := by
  have h₀ : ∃ w ∈ C, w ∉ S := by
    by_contra! hf
    have sub : C.toFinset ⊆ S := fun v hv => hf v (List.mem_toFinset.mp hv)
    exact (not_le.mpr h₁) (h.card ▸ card_le_card sub)
  obtain ⟨v,hv,hvs⟩ := h₀
  obtain ⟨l,hr,hl⟩ := h.start hv
  have he := hr.perm.length_eq
  have two (x : V) : ∃ w ∈ l, w ∈ S ∧ w ≠ x := by
    by_contra! hf
    have sub : (v :: l).toFinset ⊆ insert x Sᶜ := by
      intro u hu
      rcases List.mem_cons.mp (List.mem_toFinset.mp hu) with rfl|hu
      · exact mem_insert_of_mem (mem_compl.mpr hvs)
      by_cases hh : u ∈ S
      · exact mem_insert.mpr (Or.inl (hf u hu hh))
      · exact mem_insert_of_mem (mem_compl.mpr hh)
    have := (card_le_card sub).trans (card_insert_le x Sᶜ)
    rw [hl.card] at this
    omega
  obtain ⟨w,hw,hws,_⟩ := two v
  obtain ⟨p,y,q,eq,hy,hp⟩ := first_hit S l ⟨w,hw,hws⟩
  subst l
  have second : ∃ w ∈ q, w ∈ S := by
    obtain ⟨z,hz,hzs,hzy⟩ := two y
    have := (List.mem_append.mp hz).resolve_left (fun hz => hp z hz hzs)
    exact ⟨z,(List.mem_cons.mp this).resolve_left hzy,hzs⟩
  obtain ⟨r,x,t,eq,hx,ht⟩ := last_hit S q second
  subst q
  let P := t ++ v :: p
  have hr' : Circuit G (((v :: p) ++ y :: r) ++ x :: t) := by simpa using hl
  have hrot : Circuit G (((x :: P) ++ [y]) ++ r) := by simpa [P] using hr'.swap
  refine ⟨x,hx,y,hy,P,by simp [P],?_,hrot.nd.of_append_left,
    (List.isChain_append.mp hrot.chain).1⟩
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · exact ht z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact hvs
  exact hp z hz

private lemma close_ear (hK : G.IsClique (S : Set V)) (hs : S.card = m-1)
    (hz : Sᶜ.card+2 < m) (hx : x ∈ S) (hy : y ∈ S)
    (hp : p ≠ []) (ho : ∀ v ∈ p, v ∉ S)
    (hn : ((x :: p) ++ [y]).Nodup) (hc : ((x :: p) ++ [y]).IsChain G.Adj) :
    HasCycle G m := by
  let R := (x :: p) ++ [y]
  have hlen : p.length ≤ Sᶜ.card := by
    have hsub : p.toFinset ⊆ Sᶜ :=
      fun v hv => mem_compl.mpr (ho v (List.mem_toFinset.mp hv))
    have := card_le_card hsub
    rwa [List.toFinset_card_of_nodup (List.nodup_cons.mp hn.of_append_left).2] at this
  have hl : R.length = p.length + 2 := by simp [R]
  have hpos := List.length_pos_iff.mpr hp
  have hsize := two_erased S x y
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq
    (show m-R.length ≤ ((S.erase x).erase y).card by omega)
  let Q := A.toList
  have hQ : Q ≠ [] := by
    have hh : Q.length = m-R.length := (length_toList A).trans ha
    exact List.length_pos_iff.mp (by omega)
  have sub (v) (hv : v ∈ Q) : v ≠ y ∧ v ≠ x ∧ v ∈ S := by
    simpa using hA (mem_toList.mp hv)
  have hdis : R.Disjoint Q := by
    intro v hv hvq
    obtain ⟨hvy,hvx,hvs⟩ := sub v hvq
    rcases List.mem_append.mp hv with h|h
    · exact ho v ((List.mem_cons.mp h).resolve_left hvx) hvs
    exact hvy (by simpa using h)
  have ht : (R ++ Q).length = m := by
    rw [List.length_append,length_toList,ha]; omega
  have hchain : Q.IsChain G.Adj :=
    (List.Pairwise.imp_of_mem (fun {a b} ha hb hab => hK (sub a ha).2.2 (sub b hb).2.2 hab)
      (nodup_toList A)).isChain
  suffices H : Circuit G (R ++ Q) from ht ▸ H.hasCycle
  refine ⟨hn.append (nodup_toList _) hdis,List.isChain_append.mpr ⟨hc,hchain,?_⟩,
    by omega,?_⟩
  · intro a ha b hb
    have eq : y = a := by
      unfold R at ha
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at ha
      simpa using ha
    subst a
    have hb' := sub b (List.mem_of_mem_head? hb)
    exact hK hy hb'.2.2 hb'.1.symm
  · intro a ha b hb
    rw [List.getLast?_append_of_ne_nil _ hQ] at ha
    rw [List.head?_append_of_ne_nil _ (show R ≠ [] by simp [R])] at hb
    have eq : x = b := by simpa [R] using hb
    subst b
    have ha' := sub a (List.mem_of_mem_getLast? ha)
    exact hK ha'.2.2 hx ha'.2.1

lemma absence_iff_no_ear (hK : G.IsClique (S : Set V)) (hs : S.card = m-1)
    (hz : Sᶜ.card+2 < m) :
    ¬ HasCycle G m ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ p : List V, p ≠ [] → (∀ w ∈ p, w ∉ S) →
      ((x :: p) ++ [y]).Nodup → ¬ ((x :: p) ++ [y]).IsChain G.Adj := by
  constructor
  · exact fun h _ hx _ hy _ hp ho hn hc => h (close_ear hK hs hz hx hy hp ho hn hc)
  · rintro h ⟨v,path,hp,he⟩
    obtain ⟨C,hc,hl⟩ := of_walk path hp
    obtain ⟨x,hx,y,hy,p,hp,ho,hn,hch⟩ := hc.ear (S := S) (by omega) (by omega)
    exact h x hx y hy p hp ho hn hch

end TreeCycle
