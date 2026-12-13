import Jung.Contacts

/-! Counting incidences at the two ends of strong gaps. -/
namespace Jung
namespace Layer
open Classical

variable {ι V : Type} {k : Nat} (R : Layer ι V k)

def Border (i j : ι) (w : V) : Prop :=
  R.Only i w ∧ ¬ R.Only j w ∧ ¬ R.Block j w

def Claim (i j : ι) : Prop := R.Multi i ∨ ∃ w, R.Border i j w

theorem contribution {i j : ι} (hi : R.Claim i j) :
    ∃ u v, R.high i u ∧ R.offer j v ∧ u ≠ v := by
  rcases hi with ⟨u,v,hu,hv,ne⟩ | ⟨w,hw,edge,clean⟩
  · by_cases e : u = R.pick j
    · exact ⟨v,_,hv,R.available j,fun eq => ne (e.trans eq.symm)⟩
    · exact ⟨u,_,hu,R.available j,e⟩
  · by_cases alt : ∃ v, R.offer j v ∧ w ≠ v
    · obtain ⟨v,hv,ne⟩ := alt
      exact ⟨w,v,hw.1,hv,ne⟩
    have only (v : V) (hv : R.offer j v) : v = w :=
      Classical.byContradiction (fun h => alt ⟨v,hv,Ne.symm h⟩)
    have h : R.high j w :=
      Classical.byContradiction (fun low => clean ⟨(R.valid hw.1).2,low,only⟩)
    apply False.elim
    apply edge
    refine ⟨h,?_⟩
    rintro ⟨u,v,hu,hv,ne⟩
    exact ne ((only u (R.valid hu).1).trans (only v (R.valid hv).1).symm)

theorem compatible {i j : ι} (hi : R.Claim i j) (hj : R.Claim j i) :
    ∃ u v, R.high i u ∧ R.high j v ∧ u ≠ v := by
  obtain ⟨x,_,hx,_,_⟩ := R.contribution hi
  obtain ⟨y,_,hy,_,_⟩ := R.contribution hj
  rcases hi with ⟨u,v,hu,hv,ne⟩ | ⟨w,hw,_,_⟩
  · by_cases e : u = y
    · exact ⟨v,y,hv,hy,fun eq => ne (e.trans eq.symm)⟩
    · exact ⟨u,y,hu,hy,e⟩
  rcases hj with ⟨u,v,hu,hv,ne⟩ | ⟨z,hz,edge,_⟩
  · by_cases e : u = x
    · exact ⟨x,v,hx,hv,fun eq => ne (e.trans eq)⟩
    · exact ⟨x,u,hx,hu,Ne.symm e⟩
  exact ⟨w,z,hw.1,hz.1,fun eq => edge (eq ▸ hw)⟩

theorem pay {F : ι → Nat} (score : R.Score F) (i : ι) :
    ind (R.Claim i (R.step i)) + ind (R.Claim (R.step i) i) ≤ F i := by
  by_cases a : R.Claim i (R.step i)
  · rw [yes a]
    by_cases b : R.Claim (R.step i) i
    · obtain ⟨u,v,hu,hv,ne⟩ := R.compatible a b
      have h := score i u v (R.valid hu).1 (R.valid hv).1 ne
      rw [yes hu, yes hv] at h
      rw [yes b]
      exact h
    · obtain ⟨u,v,hu,hv,ne⟩ := R.contribution a
      have h := score i u v (R.valid hu).1 hv ne
      rw [yes hu] at h
      rw [no b]
      omega
  · rw [no a]
    by_cases b : R.Claim (R.step i) i
    · obtain ⟨v,u,hv,hu,ne⟩ := R.contribution b
      have h := score i u v hu (R.valid hv).1 (Ne.symm ne)
      rw [yes hv] at h
      rw [yes b]
      omega
    · rw [no b]
      omega

theorem claim_total (i j : ι) :
    ind (R.Claim i j) =
      ind (R.Multi i) + total R.vertices (fun w => ind (R.Border i j w)) := by
  by_cases m : R.Multi i
  · have z : total R.vertices (fun w => ind (R.Border i j w)) = 0 :=
      total_zero R.vertices (fun w _ => no (fun h => h.1.2 m))
    have h : R.Claim i j := Or.inl m
    rw [yes h, yes m, z]
  have unique : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
      R.Border i j u → R.Border i j v → u = v := by
    intro u _ v _ hu hv
    exact Classical.byContradiction (fun ne => m ⟨u,v,hu.1.1,hv.1.1,ne⟩)
  rw [no m, Nat.zero_add, total_indicator R.unique unique]
  have eq : R.Claim i j ↔ ∃ w ∈ R.vertices, R.Border i j w := by
    constructor
    · intro claim
      obtain ⟨w,hw⟩ := claim.resolve_left m
      exact ⟨w,(R.valid hw.1.1).2,hw⟩
    · rintro ⟨w,_,hw⟩
      exact Or.inr ⟨w,hw⟩
  rw [eq]

noncomputable def many : Nat := total R.xs (fun i => ind (R.Multi i))

theorem incidence {e : Nat} (cap : R.xs.length ≤ k + e)
    (m : 1 ≤ R.vertices.length) :
    R.vertices.length * (k-1) ≤ (R.vertices.length-1) * R.many + (k+e) := by
  let f (i : ι) (w : V) := ind (R.high i w)
  have bound (i : ι) : total R.vertices (f i) ≤
      (R.vertices.length-1) * ind (R.Multi i) + 1 := by
    by_cases hi : R.Multi i
    · rw [yes hi, Nat.mul_one, Nat.sub_add_cancel m]
      have sum := total_mono R.vertices (f:=f i) (g:=fun _ => 1)
        (fun w _ => ind_le (R.high i w))
      simpa [total_const] using sum
    · rw [no hi, Nat.mul_zero, Nat.zero_add]
      apply total_unique R.unique
      intro u _ v _ hu hv
      exact Classical.byContradiction (fun ne => hi ⟨u,v,hu,hv,ne⟩)
  have s := total_mono R.xs (f:=fun i => total R.vertices (f i))
    (g:=fun i => (R.vertices.length-1) * ind (R.Multi i) + 1) (fun i _ => bound i)
  rw [total_flip, total_add, total_const, total_mul, Nat.one_mul] at s
  have t := total_mono R.vertices (f:=fun _ => k-1)
    (g:=fun w => total R.xs (fun i => f i w))
    (fun w hw => Nat.le_of_eq (R.repeats w hw).symm)
  rw [total_const, Nat.mul_comm] at t
  unfold many
  exact Nat.le_trans t (Nat.le_trans s (Nat.add_le_add_left cap _))


/-- Each high vertex contributes a border in each direction unless
it is the unique blocked vertex. -/
theorem borders {w : V} (hw : w ∈ R.vertices) (small : R.many < k - 1) :
    2 ≤ total R.xs (fun i => ind (R.Border i (R.step i) w) +
      ind (R.Border (R.step i) i w)) + 2 * ind (∃ i, R.Block i w) := by
  by_cases block : ∃ i, R.Block i w
  · rw [yes block]
    omega
  rw [no block, Nat.mul_zero, Nat.add_zero, total_add]
  have some : ∃ i, R.Only i w := by
    apply Classical.byContradiction
    intro none
    have bound (i : ι) : ind (R.high i w) ≤ ind (R.Multi i) := by
      by_cases hi : R.high i w
      · have yesM : R.Multi i := Classical.byContradiction (fun noM => none ⟨i,hi,noM⟩)
        rw [yes yesM]
        exact ind_le _
      · rw [no hi]
        omega
    have t := total_mono R.xs (f:=fun i => ind (R.high i w))
      (g:=fun i => ind (R.Multi i)) (fun i _ => bound i)
    rw [R.repeats w hw] at t
    unfold many at small
    omega
  have other : ∃ i, ¬R.Only i w := by
    apply Classical.byContradiction
    intro all
    have bound (i : ι) : ind (R.chosen i) ≤ ind (R.high i w) := by
      have h : R.Only i w := Classical.byContradiction (fun n => all ⟨i,n⟩)
      rw [yes h.1]
      exact ind_le _
    have t := total_mono R.xs (f:=fun i => ind (R.chosen i))
      (g:=fun i => ind (R.high i w)) (fun i _ => bound i)
    rw [R.size, R.repeats w hw] at t
    omega
  obtain ⟨i,hi,ni⟩ := R.toTour.cross (fun u => R.Only u w) some other
  obtain ⟨j,hj,nj⟩ := R.toTour.cross (fun u => ¬R.Only u w) other
    (by obtain ⟨v,hv⟩ := some; exact ⟨v,fun no => no hv⟩)
  have bi : R.Border i (R.step i) w := ⟨hi,ni,fun b => block ⟨_,b⟩⟩
  have bj : R.Border (R.step j) j w :=
    ⟨Classical.byContradiction nj,hj,fun b => block ⟨_,b⟩⟩
  have first := single_le (R.covers i) (fun u => ind (R.Border u (R.step u) w))
  have last := single_le (R.covers j) (fun u => ind (R.Border (R.step u) u w))
  rw [yes bi] at first
  rw [yes bj] at last
  omega

/-- The complete run count (17), with the loss depending on whether a
blocker for a high vertex is actually present. -/
theorem run_count {F : ι → Nat} (score : R.Score F) (small : R.many < k - 1) :
    2 * R.many + 2 * R.vertices.length ≤ total R.xs F +
      2 * ind (∃ i w, R.Block i w) := by
  let endCount (i : ι) (w : V) :=
    ind (R.Border i (R.step i) w) + ind (R.Border (R.step i) i w)
  let credit (i : ι) := ind (R.Multi i)
  let blocked (w : V) := ind (∃ i, R.Block i w)
  have point (i : ι) : (credit i + credit (R.step i)) + total R.vertices (endCount i) ≤ F i := by
    have s := R.pay score i
    rw [R.claim_total, R.claim_total] at s
    unfold endCount credit
    rw [total_add]
    omega
  have a := total_mono R.xs (g:=F)
    (f:=fun i => (credit i + credit (R.step i)) + total R.vertices (endCount i))
    (fun i _ => point i)
  rw [total_add, total_add, R.toTour.shift credit, total_flip] at a
  have b := total_mono R.vertices (f:=fun _ => 2)
    (g:=fun w => total R.xs (fun i => endCount i w) + 2 * blocked w)
    (fun _ hw => R.borders hw small)
  rw [total_const, total_add, total_mul] at b
  have c : total R.vertices blocked ≤ ind (∃ i w, R.Block i w) := by
    by_cases any : ∃ i w, R.Block i w
    · rw [yes any]
      apply total_unique R.unique
      rintro u _ w _ ⟨i,hi⟩ ⟨j,hj⟩
      exact (R.block_unique hi hj).2
    · rw [no any]
      apply Nat.le_of_eq
      apply total_zero
      intro w _
      apply no
      rintro ⟨i,hi⟩
      exact any ⟨i,w,hi⟩
  change 2 * total R.xs credit + _ ≤ _
  omega

theorem multi_count {F : ι → Nat} (score : R.Score F) :
    2 * R.many ≤ total R.xs F := by
  let a (i : ι) := ind (R.Multi i)
  have pay (i : ι) : a i + a (R.step i) ≤ F i := by
    have t := R.pay score i
    rw [R.claim_total, R.claim_total] at t
    unfold a
    omega
  have h := total_mono R.xs (f:=fun i => a i + a (R.step i)) (g:=F)
    (fun i _ => pay i)
  rw [total_add, R.toTour.shift a] at h
  change 2 * total R.xs a ≤ _
  omega

end Layer
end Jung
