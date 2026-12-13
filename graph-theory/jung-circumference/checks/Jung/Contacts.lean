import Jung.Counting

/-!
A single threshold on the retained contacts of Section 5. The selected
contacts give a transversal of size k. The field essential records the
consequence of removing dispensable blockers. At every remaining blocker
the fixed transversal uses it and all k−1 positive occurrences of its
only option. No adjacency assumptions from the underlying graph are used.
-/

namespace Jung
open Classical

/-- A finite nonempty list in successor order, traversed once. -/
structure Tour (ι : Type) where
  xs : List ι
  covers : ∀ i, i ∈ xs
  distinct : xs.Nodup
  step : ι → ι
  rotation : ∃ x ys, xs = x :: ys ∧ xs.map step = ys ++ [x]

variable {ι V : Type}

theorem Tour.shift (R : Tour ι) (f : ι → Nat) :
    total R.xs (fun i => f (R.step i)) = total R.xs f := by
  obtain ⟨x, ys, eq, rot⟩ := R.rotation
  unfold total
  change (R.xs.map (f ∘ R.step)).sum = _
  rw [← List.map_map, rot]
  simp [eq, Nat.add_comm]

theorem Tour.cross (R : Tour ι) (P : ι → Prop)
    (one : ∃ i, P i) (other : ∃ i, ¬ P i) :
    ∃ i, P i ∧ ¬ P (R.step i) := by
  apply Classical.byContradiction
  intro bad
  have closed (i) (hi : P i) : P (R.step i) :=
    Classical.byContradiction (fun h => bad ⟨i, hi, h⟩)
  obtain ⟨x, ys, eq, rot⟩ := R.rotation
  rw [eq] at rot
  have chain (l : List ι) (a : ι) (cycle : (a :: l).map R.step = l ++ [x]) :
      (P a → ∀ b ∈ a :: l, P b) ∧ ((∃ b ∈ a :: l, P b) → P x) := by
    induction l generalizing a with
    | nil =>
      have e : R.step a = x := by simpa using cycle
      simp only [List.mem_singleton, forall_eq, exists_eq_left]
      exact ⟨id, fun h => e ▸ closed a h⟩
    | cons b l ih =>
      have e : R.step a = b ∧ (b :: l).map R.step = l ++ [x] :=
        List.cons.inj cycle
      obtain ⟨allF, endF⟩ := ih b e.2
      constructor
      · intro ha c hc
        rcases List.mem_cons.mp hc with rfl | mem
        · exact ha
        · exact allF (e.1 ▸ closed a ha) c mem
      · rintro ⟨c, hc, pc⟩
        apply endF
        rcases List.mem_cons.mp hc with rfl | mem
        · exact ⟨b, by simp, e.1 ▸ closed c pc⟩
        · exact ⟨c,mem,pc⟩
  obtain ⟨h1,h2⟩ := chain ys x rot
  obtain ⟨i,hi⟩ := one
  obtain ⟨j,hj⟩ := other
  exact hj (h1 (h2 ⟨i, eq ▸ R.covers i, hi⟩) j (eq ▸ R.covers j))

/-- High options all have multiplicity k−1 at this level. -/
structure Layer (ι V : Type) (k : Nat) extends Tour ι where
  vertices : List V
  unique : vertices.Nodup
  offer : ι → V → Prop
  high : ι → V → Prop
  valid : ∀ {i w}, high i w → offer i w ∧ w ∈ vertices
  repeats : ∀ w ∈ vertices, total xs (fun i => ind (high i w)) = k - 1
  pick : ι → V
  available : ∀ i, offer i (pick i)
  chosen : ι → Prop
  size : total xs (fun i => ind (chosen i)) = k
  injective : ∀ {i j}, chosen i → chosen j → pick i = pick j → i = j
  essential : ∀ {i w}, w ∈ vertices → ¬high i w →
    (∀ v, offer i v → v = w) → chosen i ∧ ∀ j, high j w → chosen j

namespace Layer

variable {k : Nat} (R : Layer ι V k)

def Strong (i : ι) : Prop := ∃ x y, R.offer i x ∧ R.offer (R.step i) y ∧ x ≠ y
def Block (i : ι) (w : V) : Prop :=
  w ∈ R.vertices ∧ ¬R.high i w ∧ ∀ v, R.offer i v → v = w

def Multi (i : ι) : Prop := ∃ x y, R.high i x ∧ R.high i y ∧ x ≠ y
def Only (i : ι) (w : V) : Prop := R.high i w ∧ ¬R.Multi i

/-- A score dominates every feasible choice with distinct options. -/
def Score (F : ι → Nat) : Prop :=
  ∀ i x y, R.offer i x → R.offer (R.step i) y → x ≠ y →
    ind (R.high i x) + ind (R.high (R.step i) y) ≤ F i

theorem enough (hk : 2 ≤ k) :
    k ≤ total R.xs (fun i => ind (R.Strong i)) := by
  let f (i j : ι) := ind (R.chosen i ∧ R.pick j = R.pick i ∧ R.pick (R.step j) ≠ R.pick i)
  have left (i : ι) : ind (R.chosen i) ≤ total R.xs (f i) := by
    by_cases hi : R.chosen i
    · have other : ∃ j, R.pick j ≠ R.pick i := by
        apply Classical.byContradiction
        intro h
        have few : total R.xs (fun j => ind (R.chosen j)) ≤ 1 := by
          apply total_unique R.distinct
          intro a _ b _ ha hb
          have ea : R.pick a = R.pick i := Classical.byContradiction (fun e => h ⟨a,e⟩)
          have eb : R.pick b = R.pick i := Classical.byContradiction (fun e => h ⟨b,e⟩)
          exact R.injective ha hb (ea.trans eb.symm)
        rw [R.size] at few
        omega
      obtain ⟨j, hj, hn⟩ := R.toTour.cross (fun u => R.pick u = R.pick i) ⟨i, rfl⟩ other
      have hit : f i j = 1 := yes ⟨hi,hj,hn⟩
      rw [yes hi, ← hit]
      exact single_le (R.covers j) _
    · rw [no hi]
      omega
  have right (j : ι) : total R.xs (fun i => f i j) ≤ ind (R.Strong j) := by
    by_cases hj : R.Strong j
    · rw [yes hj]
      apply total_unique R.distinct
      intro a _ b _ ha hb
      exact R.injective ha.1 hb.1 (ha.2.1.symm.trans hb.2.1)
    · rw [no hj]
      apply Nat.le_of_eq
      apply total_zero
      intro i _
      apply no
      rintro ⟨_, hj', hn⟩
      exact hj ⟨R.pick j,R.pick (R.step j),R.available j,R.available _,fun e => hn (e.symm.trans hj')⟩
  have h := total_mono R.xs (f:=fun i => ind (R.chosen i)) (g:=fun i => total R.xs (f i))
    (fun i _ => left i)
  rw [R.size, total_flip] at h
  exact Nat.le_trans h (total_mono _ (fun j _ => right j))


theorem block_unique {i j : ι} {u w : V} (bi : R.Block i u) (bj : R.Block j w) :
    i = j ∧ u = w := by
  by_cases same : i = j
  · subst j
    exact ⟨rfl,(bi.2.2 _ (R.available i)).symm.trans (bj.2.2 _ (R.available i))⟩
  obtain ⟨ci,inc⟩ := R.essential bi.1 bi.2.1 bi.2.2
  have cj := (R.essential bj.1 bj.2.1 bj.2.2).1
  have point (t : ι) :
      ind (R.high t u) + (ind (t = i) + ind (t = j)) ≤ ind (R.chosen t) := by
    by_cases a : t = i
    · subst t
      rw [no bi.2.1, yes rfl, no same, yes ci]
      omega
    by_cases b : t = j
    · subst t
      have hn : ¬ R.high j u := by
        intro hu
        have e := bj.2.2 u (R.valid hu).1
        exact bj.2.1 (e ▸ hu)
      rw [no hn, no a, yes rfl, yes cj]
      omega
    rw [no a, no b]
    by_cases hu : R.high t u
    · rw [yes hu, yes (inc t hu)]
      omega
    · rw [no hu]
      omega
  have paid := total_mono R.xs (f:=fun t => ind (R.high t u) + (ind (t = i) + ind (t = j)))
    (g:=fun t => ind (R.chosen t)) (fun t _ => point t)
  rw [total_add, total_add, R.repeats u bi.1, R.size] at paid
  have atLeast (x : ι) : 1 ≤ total R.xs (fun t => ind (t = x)) := by
    have h := single_le (R.covers x) (fun t => ind (t = x))
    simpa using h
  have := atLeast i
  have := atLeast j
  omega

theorem clockwise {F : ι → Nat} (score : R.Score F) {i : ι} {w : V}
    (high : R.high i w) (strong : R.Strong i) (good : ¬R.Block (R.step i) w) :
    1 ≤ F i := by
  by_cases alternate : ∃ y, R.offer (R.step i) y ∧ w ≠ y
  · obtain ⟨y,hy,ne⟩ := alternate
    have h := score i w y (R.valid high).1 hy ne
    rw [yes high] at h
    omega
  have alone (y) (hy : R.offer (R.step i) y) : y = w :=
    Classical.byContradiction (fun ne => alternate ⟨y,hy,Ne.symm ne⟩)
  have hh : R.high (R.step i) w :=
    Classical.byContradiction (fun hn => good ⟨(R.valid high).2,hn,alone⟩)
  obtain ⟨x,y,hx,hy,ne⟩ := strong
  have hit : R.high (R.step i) y := (alone y hy).symm ▸ hh
  have h := score i x y hx hy ne
  rw [yes hit] at h
  omega

/-- The two alternatives of (18). -/
theorem outgoing {F : ι → Nat} (score : R.Score F) (hk : 3 ≤ k)
    {e : Nat} (cap : R.xs.length ≤ k + e) (someHigh : 1 ≤ R.vertices.length) :
    (¬(∃ i w, R.Block i w) → k ≤ total R.xs F + e + 1) ∧
    ((∃ i w, R.Block i w) → k ≤ total R.xs F + 2) := by
  constructor
  · intro clean
    obtain ⟨w,hw⟩ : ∃ w, w ∈ R.vertices := by
      cases h : R.vertices with
      | nil => simp [h] at someHigh
      | cons w _ => exact ⟨w, by simp⟩
    have point (i : ι) :
        ind (R.high i w) + ind (R.Strong i) ≤ F i + 1 := by
      by_cases h : R.high i w
      · rw [yes h]
        by_cases s : R.Strong i
        · rw [yes s]
          have := R.clockwise score h s (fun b => clean ⟨_,_,b⟩)
          omega
        rw [no s]
        omega
      rw [no h]
      have := ind_le (R.Strong i)
      omega
    have sum := total_mono R.xs (f:=fun i => ind (R.high i w) + ind (R.Strong i))
      (g:=fun i => F i + 1) (fun i _ => point i)
    rw [total_add, total_add, R.repeats w hw, total_const, Nat.one_mul] at sum
    have := R.enough (by omega)
    omega
  · rintro ⟨b,w,hb⟩
    obtain ⟨cb,allc⟩ := R.essential hb.1 hb.2.1 hb.2.2
    have pw := hb.2.2 _ (R.available b)
    have point (i : ι) : ind (R.high i w) ≤ F i + ind (R.step i = b) := by
      by_cases hi : R.high i w
      · rw [yes hi]
        by_cases ends : R.step i = b
        · rw [yes ends]; omega
        have alt : R.pick i ≠ w := by
          intro eq
          have e := R.injective (allc i hi) cb (eq.trans pw.symm)
          exact hb.2.1 (e ▸ hi)
        have strong : R.Strong i := by
          by_cases hit : R.pick (R.step i) = w
          · exact ⟨R.pick i,_,R.available i,R.available _,fun e => alt (e.trans hit)⟩
          · exact ⟨w,_,(R.valid hi).1,R.available _,Ne.symm hit⟩
        have := R.clockwise score hi strong (fun h => ends (R.block_unique h hb).1)
        omega
      rw [no hi]
      omega
    have sum := total_mono R.xs (f:=fun i => ind (R.high i w))
      (g:=fun i => F i + ind (R.step i = b)) (fun i _ => point i)
    rw [R.repeats w hb.1, total_add, R.toTour.shift (fun i => ind (i = b))] at sum
    have one : total R.xs (fun i => ind (i = b)) ≤ 1 :=
      total_unique R.distinct (fun _ _ _ _ hi hj => hi.trans hj.symm)
    omega

end Layer
end Jung
