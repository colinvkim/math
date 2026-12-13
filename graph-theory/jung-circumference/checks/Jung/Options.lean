import Jung.Levels

/-!
Positive weights are constant at a fixed projection. A lexicographic
maximum of the sorted pair of weights then maximizes the number of high
ends simultaneously for every threshold.
-/

namespace Jung
open Classical

variable {ι V : Type} {k : Nat}

/-- A retained cyclic list of contacts with a list of all projections.
'height' is the excess above two of the branch height in the proof. -/
structure Options (ι V : Type) (k : Nat) extends Tour ι where
  vertices : List V
  complete : ∀ v, v ∈ vertices
  unique : vertices.Nodup
  offer : ι → V → Prop
  height : V → Nat
  weight : ι → V → Nat
  pos : ∀ {i v}, 0 < weight i v → offer i v ∧ weight i v = height v
  repeats : ∀ v, 0 < height v → total xs (fun i => ind (0 < weight i v)) = k - 1
  pick : ι → V
  available : ∀ i, offer i (pick i)
  chosen : ι → Prop
  size : total xs (fun i => ind (chosen i)) = k
  injective : ∀ {i j}, chosen i → chosen j → pick i = pick j → i = j
  essential : ∀ {i v}, 0 < height v → weight i v = 0 →
    (∀ x, offer i x → x = v) → chosen i ∧ ∀ j, 0 < weight j v → chosen j

namespace Options

variable (R : Options ι V k)

/-- Layer j tests weights at least j+1. -/
noncomputable def layer (j : Nat) : Layer ι V k where
  toTour := R.toTour
  vertices := R.vertices.filter (fun v => decide (j < R.height v))
  unique := List.Nodup.sublist List.filter_sublist R.unique
  offer := R.offer
  high i w := j < R.weight i w
  valid := by
    intro i w h
    obtain ⟨live,e⟩ := R.pos (i:=i) (v:=w) (by omega)
    exact ⟨live,List.mem_filter.mpr ⟨R.complete w, decide_eq_true (e ▸ h)⟩⟩
  repeats := by
    intro w hw
    have h := of_decide_eq_true (List.mem_filter.mp hw).2
    have same : (fun i => ind (j < R.weight i w)) = (fun i => ind (0 < R.weight i w)) := by
      funext i
      by_cases pos : 0 < R.weight i w
      · have e := (R.pos pos).2
        rw [yes (show j < R.weight i w by omega), yes pos]
      · rw [no pos, no (show ¬j < R.weight i w by omega)]
    rw [same]
    exact R.repeats _ (by omega)
  pick := R.pick
  available := R.available
  chosen := R.chosen
  size := R.size
  injective := R.injective
  essential := by
    intro i w hw low only
    have h := of_decide_eq_true (List.mem_filter.mp hw).2
    have zero : R.weight i w = 0 := by
      by_cases pos : 0 < R.weight i w
      · have e := (R.pos pos).2
        omega
      omega
    obtain ⟨c,rest⟩ := R.essential (by omega) zero only
    exact ⟨c,fun i hi => rest i (by omega)⟩

def valid (i : ι) (x y : V) : Prop := R.offer i x ∧ R.offer (R.step i) y ∧ x ≠ y

noncomputable def score (z : Nat × Nat) (j : Nat) : Nat :=
  ind (j < z.1) + ind (j < z.2)

/-- The recorded weights are actual weights of distinct choices or both
zero, and every threshold count dominates every feasible alternative. -/
def best (i : ι) (z : Nat × Nat) : Prop :=
  (z = (0,0) ∨ ∃ x y, R.valid i x y ∧ z = (R.weight i x, R.weight (R.step i) y)) ∧
  ∀ x y, R.valid i x y → ∀ j, score (R.weight i x, R.weight (R.step i) y) j ≤ score z j

/-- A pair maximal first in the larger weight and then in the smaller
attains both maxima coordinatewise, in sorted order. -/
theorem simultaneous (i : ι) (x y : V) (ok : R.valid i x y)
    (lex : ∀ u v, R.valid i u v →
      max (R.weight i u) (R.weight (R.step i) v) ≤ max (R.weight i x) (R.weight (R.step i) y) ∧
      (max (R.weight i u) (R.weight (R.step i) v) = max (R.weight i x) (R.weight (R.step i) y) →
       min (R.weight i u) (R.weight (R.step i) v) ≤ min (R.weight i x) (R.weight (R.step i) y))) :
    R.best i (R.weight i x, R.weight (R.step i) y) := by
  refine ⟨Or.inr ⟨x,y,ok,rfl⟩,?_⟩
  intro u v valid j
  obtain ⟨bigger, second⟩ := lex u v valid
  have smaller : min (R.weight i u) (R.weight (R.step i) v) ≤
      min (R.weight i x) (R.weight (R.step i) y) := by
    apply Classical.byContradiction
    intro lost
    by_cases side : R.weight (R.step i) y ≤ R.weight i x
    · by_cases eq : x = v
      · subst v
        have e := (R.pos (v:=x) (i:=i) (by omega)).2
        have e' := (R.pos (v:=x) (i:=R.step i) (by omega)).2
        omega
      obtain ⟨a,b⟩ := lex x v ⟨ok.1,valid.2.1,eq⟩
      omega
    · by_cases eq : u = y
      · subst u
        have e := (R.pos (v:=y) (i:=i) (by omega)).2
        have e' := (R.pos (v:=y) (i:=R.step i) (by omega)).2
        omega
      obtain ⟨a,b⟩ := lex u y ⟨valid.1,ok.2.1,eq⟩
      omega
  simp only [score, ind]
  split <;> split <;> split <;> split <;> omega


theorem attain {α : Type} (xs : List α) (P : α → Prop) (f : α → Nat)
    (exists_good : ∃ x ∈ xs, P x) :
    ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → f y ≤ f x := by
  induction xs with
  | nil => simp at exists_good
  | cons a xs ih =>
    by_cases ht : ∃ x ∈ xs, P x
    · obtain ⟨x,mem,hx,mx⟩ := ih ht
      by_cases win : P a ∧ f x ≤ f a
      · refine ⟨a,by simp,win.1,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | h
        · exact Nat.le_refl _
        · exact Nat.le_trans (mx y h py) win.2
      · refine ⟨x,by simp [mem],hx,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | h
        · exact Nat.le_of_not_ge (fun g => win ⟨py,g⟩)
        · exact mx y h py
    obtain ⟨x,mem,hx⟩ := exists_good
    rcases List.mem_cons.mp mem with rfl | h
    · refine ⟨x,by simp,hx,?_⟩
      intro y hy py
      rcases List.mem_cons.mp hy with rfl | hm
      · exact Nat.le_refl _
      · exact False.elim (ht ⟨y,hm,py⟩)
    · exact False.elim (ht ⟨x,h,hx⟩)

/-- Simultaneous choices exist for every contact, with zero at a gap
that does not admit distinct options. -/
theorem choose : ∃ plan : ι → Nat × Nat, ∀ i, R.best i (plan i) := by
  apply Classical.axiomOfChoice
  intro i
  by_cases active : ∃ x y, R.valid i x y
  · let a := R.vertices.flatMap (fun u => R.vertices.map (fun v => (u,v)))
    let p (z : V × V) := R.valid i z.1 z.2
    let f (z : V × V) := max (R.weight i z.1) (R.weight (R.step i) z.2)
    let g (z : V × V) := min (R.weight i z.1) (R.weight (R.step i) z.2)
    have full (u v : V) : (u,v) ∈ a :=
      List.mem_flatMap.mpr ⟨u,R.complete _,List.mem_map.mpr ⟨v,R.complete _,rfl⟩⟩
    obtain ⟨u,v,h⟩ := active
    obtain ⟨z,hz,pz,mz⟩ := attain a p f ⟨(u,v),full _ _,h⟩
    obtain ⟨w,_,⟨pw,eq⟩,mw⟩ := attain a (fun w => p w ∧ f w = f z) g ⟨z,hz,pz,rfl⟩
    refine ⟨_, R.simultaneous i w.1 w.2 pw ?_⟩
    intro x y xy
    have b : f (x,y) ≤ f w := eq.symm ▸ mz (x,y) (full x y) xy
    exact ⟨b,fun e => mw (x,y) (full _ _) ⟨xy,Eq.trans e eq⟩⟩
  · exact ⟨(0,0),Or.inl rfl,fun x y h => False.elim (active ⟨x,y,h⟩)⟩

theorem sound {plan : ι → Nat × Nat} (ok : ∀ i, R.best i (plan i)) (j : Nat) :
    (R.layer j).Score (fun i => score (plan i) j) := by
  intro i x y ox oy distinct
  exact (ok i).2 x y ⟨ox,oy,distinct⟩ j

end Options
end Jung
