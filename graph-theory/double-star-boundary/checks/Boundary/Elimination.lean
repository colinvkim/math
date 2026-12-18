import TreeCycle.Base

/-! An integral model for a prescribed finite set of linear signs.
Fourier–Motzkin elimination, including strict inequalities, over an arbitrary
linearly ordered commutative ring. No density or completeness is used. -/

open Finset
open scoped Classical

noncomputable section
namespace Boundary
namespace Signs

variable {I : Type} {R : Type} [CommRing R]

def val (S : Finset I) (c : I → ℤ) (w : I → R) : R := ∑ i ∈ S, (c i : R) * w i

def cancel (i : I) (c d : I → ℤ) : I → ℤ := fun j => c i * d j - d i * c j

lemma cancel_val (S : Finset I) (i : I) (c d : I → ℤ) (w : I → R) :
    val S (cancel i c d) w = (c i : R)*val S d w - (d i : R)*val S c w := by
  simp only [val,cancel,Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]

lemma next_val {S : Finset I} {i : I} (hi : i ∉ S) (c : I → ℤ) (w : I → R) :
    val (insert i S) c w = (c i : R)*w i + val S c w := by
  rw [val,sum_insert hi]
  rfl

lemma cancel_at {S : Finset I} {i : I} (hi : i ∉ S) (c d : I → ℤ) (w : I → R) :
    val S (cancel i c d) w =
      (c i : R)*val (insert i S) d w - (d i : R)*val (insert i S) c w := by
  rw [cancel_val,next_val hi,next_val hi]
  ring

lemma scale_val {S : Finset I} {i : I} (hi : i ∉ S) (c r : I → ℤ) (K y : ℤ) :
    val (insert i S) c (Function.update (fun j => K*r j) i y) =
      c i*y + K*val S c r := by
  rw [next_val hi,Function.update_self,Int.cast_id]
  congr 1
  rw [val,val,mul_sum]
  apply sum_congr rfl
  intro j hj
  have ji : j ≠ i := by rintro rfl; contradiction
  rw [Function.update_of_ne ji]
  ring

lemma multiple (C : Finset (I → ℤ)) (i : I) :
    ∃ K : ℤ, 0 < K ∧ ∀ c ∈ C, c i ≠ 0 → c i ∣ K := by
  induction C using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨K,k,dvd⟩ := ih
    by_cases e : a i = 0
    · refine ⟨K,k,?_⟩
      intro c hc h
      exact dvd _ ((mem_insert.mp hc).resolve_left (by rintro rfl; contradiction)) h
    refine ⟨K*|a i|,mul_pos k (abs_pos.mpr e),?_⟩
    intro c hc h
    rcases mem_insert.mp hc with rfl|t
    · exact dvd_mul_of_dvd_right ((dvd_abs _ _).mpr (dvd_refl _)) _
    exact dvd_mul_of_dvd_left (dvd _ t h) _

/-- After scaling, each nonconstant row vanishes at an integral threshold. -/
lemma thresholds (C : Finset (I → ℤ)) (i : I) (S : Finset I) (r : I → ℤ) :
    ∃ K : ℤ, ∃ b : (I → ℤ) → ℤ, 0 < K ∧
      ∀ c ∈ C, c i ≠ 0 → c i * b c + K*val S c r = 0 := by
  obtain ⟨K,k,dvd⟩ := multiple C i
  have all (c : I → ℤ) : ∃ z : ℤ, c ∈ C → c i ≠ 0 → c i*z + K*val S c r = 0 := by
    by_cases h : c ∈ C ∧ c i ≠ 0
    · obtain ⟨u,hu⟩ := dvd c h.1 h.2
      exact ⟨-u*val S c r,fun _ _ => by rw [hu]; ring⟩
    exact ⟨0,fun hc hc' => (h ⟨hc,hc'⟩).elim⟩
  choose b hb using all
  exact ⟨K,b,k,hb⟩

lemma between {α : Type} (L U : Finset α) (l u : α → ℤ)
    (h : ∀ c ∈ L, ∀ d ∈ U, l c ≤ u d) :
    ∃ y, (∀ c ∈ L, l c ≤ y) ∧ ∀ d ∈ U, y ≤ u d := by
  by_cases a : L.Nonempty
  · obtain ⟨c,hc,big⟩ := exists_max_image L l a
    exact ⟨l c,big,h c hc⟩
  by_cases b : U.Nonempty
  · obtain ⟨d,_,small⟩ := exists_min_image U u b
    exact ⟨u d,fun c hc => (a ⟨c,hc⟩).elim,small⟩
  exact ⟨0,fun c hc => (a ⟨c,hc⟩).elim,fun d hd => (b ⟨d,hd⟩).elim⟩

variable [LinearOrder R] [IsStrictOrderedRing R]

def Keeps (a : R) (b : ℤ) : Prop := 0 ≤ a → 0 ≤ b ∧ (0 < a → 0 < b)

lemma combine {a b : R} {c d : ℤ} (ca : 0 < c) (db : d < 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (c : R)*b - (d : R)*a ∧ (0 < a ∨ 0 < b → 0 < (c : R)*b - (d : R)*a) := by
  have cp : 0 < (c : R) := Int.cast_pos.mpr ca
  have dp : 0 < -(d : R) := by exact_mod_cast (neg_pos.mpr db)
  rw [sub_eq_add_neg,← neg_mul]
  refine ⟨add_nonneg (mul_nonneg cp.le hb) (mul_nonneg dp.le ha),?_⟩
  rintro (h|h)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg cp.le hb) (mul_pos dp h)
  exact add_pos_of_pos_of_nonneg (mul_pos cp h) (mul_nonneg dp.le ha)

def strict (x : R) : ℤ := if 0 < x then 1 else 0

/-- Doubling the common scale leaves room for both strict endpoints. -/
lemma gap {a b : R} {c d K C D u v : ℤ} (cp : 0 < c) (dn : d < 0) (kp : 0 < K)
    (ca : c*C + K*u = 0) (db : d*D + K*v = 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (test : Keeps ((c : R)*b - (d : R)*a) (c*v-d*u)) :
    2*C + strict a ≤ 2*D - strict b := by
  obtain ⟨n,p⟩ := combine cp dn ha hb
  obtain ⟨weak,strong⟩ := test n
  have eq : K*(c*v-d*u) = (c*(-d))*(D-C) := by
    calc
      _ = c*(d*D+K*v) - d*(c*C+K*u) + (c*(-d))*(D-C) := by ring
      _ = _ := by rw [ca,db]; ring
  have co := mul_pos cp (neg_pos.mpr dn)
  have le := nonneg_of_mul_nonneg_right (eq ▸ mul_nonneg kp.le weak :
    0 ≤ (c*(-d))*(D-C)) co
  have lt (e : 0 < a ∨ 0 < b) : 0 < D-C :=
    pos_of_mul_pos_right (eq ▸ mul_pos kp (strong (p e))) co.le
  by_cases a' : 0 < a
  · have := lt (Or.inl a')
    unfold strict
    split_ifs <;> omega
  by_cases b' : 0 < b
  · have := lt (Or.inr b')
    simp only [strict,if_neg a',if_pos b']
    omega
  simp only [strict,if_neg a',if_neg b']
  omega

omit [IsStrictOrderedRing R] in
lemma left {a : R} {c K C u y : ℤ} (cp : 0 < c) (ca : c*C + K*u = 0)
    (le : 2*C + strict a ≤ y) : Keeps a (c*y+2*K*u) := by
  have eq : c*y+2*K*u = c*(y-2*C) := by linarith
  rw [eq]
  have ge : 0 ≤ strict a := by unfold strict; split <;> decide
  intro _
  refine ⟨mul_nonneg cp.le (by omega),fun e => mul_pos cp ?_⟩
  rw [strict,if_pos e] at le
  omega

omit [IsStrictOrderedRing R] in
lemma right {a : R} {c K C u y : ℤ} (cn : c < 0) (ca : c*C + K*u = 0)
    (le : y ≤ 2*C - strict a) : Keeps a (c*y+2*K*u) := by
  have eq : c*y+2*K*u = (-c)*(2*C-y) := by linarith
  rw [eq]
  have ge : 0 ≤ strict a := by unfold strict; split <;> decide
  intro _
  refine ⟨mul_nonneg (neg_pos.mpr cn).le (by omega),fun e => mul_pos (neg_pos.mpr cn) ?_⟩
  rw [strict,if_pos e] at le
  omega

lemma extend {i : I} {S : Finset I} (hi : i ∉ S) (C : Finset (I → ℤ))
    (w : I → R) (r : I → ℤ) (old : ∀ c ∈ C, Keeps (val S c w) (val S c r))
    (tests : ∀ c ∈ C, ∀ d ∈ C, Keeps (val S (cancel i c d) w) (val S (cancel i c d) r)) :
    ∃ v : I → ℤ, ∀ c ∈ C, Keeps (val (insert i S) c w) (val (insert i S) c v) := by
  obtain ⟨K,b,k,eq⟩ := thresholds C i S r
  let a := fun c => val (insert i S) c w
  let L := C.filter (fun c => 0 ≤ a c ∧ 0 < c i)
  let U := C.filter (fun c => 0 ≤ a c ∧ c i < 0)
  have feasible : ∃ y : ℤ, (∀ c ∈ L, 2*b c + strict (a c) ≤ y) ∧
      ∀ d ∈ U, y ≤ 2*b d - strict (a d) := by
    apply between
    intro c hc d hd
    obtain ⟨cm,ca,cp⟩ := mem_filter.mp hc
    obtain ⟨dm,da,dn⟩ := mem_filter.mp hd
    apply gap cp dn k (eq c cm cp.ne') (eq d dm dn.ne) ca da
    have both := tests c cm d dm
    rw [cancel_at hi,cancel_val,Int.cast_id,Int.cast_id] at both
    exact both
  obtain ⟨y,lower,upper⟩ := feasible
  refine ⟨Function.update (fun j => 2*K*r j) i y,?_⟩
  intro c hc
  rw [scale_val hi]
  change Keeps (a c) _
  rcases lt_trichotomy (c i) 0 with neg|zero|pos
  · intro ok
    exact right neg (eq c hc neg.ne) (upper c (mem_filter.mpr ⟨hc,ok,neg⟩)) ok
  · have same : a c = val S c w := by
      unfold a
      rw [next_val hi,zero,Int.cast_zero,zero_mul,zero_add]
    rw [same,zero,zero_mul,zero_add]
    intro ok
    obtain ⟨n,p⟩ := old c hc ok
    have t : 0 < 2*K := by omega
    exact ⟨mul_nonneg t.le n,fun e => mul_pos t (p e)⟩
  intro ok
  exact left pos (eq c hc pos.ne') (lower c (mem_filter.mpr ⟨hc,ok,pos⟩)) ok

theorem integer_model (S : Finset I) (w : I → R) (C : Finset (I → ℤ)) :
    ∃ v : I → ℤ, ∀ c ∈ C, Keeps (val S c w) (val S c v) := by
  induction S using Finset.induction_on generalizing C with
  | empty => exact ⟨fun _ => 0,by simp [Keeps,val]⟩
  | @insert i S hi ih =>
    let D := (C ×ˢ C).image (fun p => cancel i p.1 p.2)
    obtain ⟨r,hr⟩ := ih (C ∪ D)
    apply extend hi C w r (fun c hc => hr c (mem_union_left _ hc))
    intro c hc d hd
    exact hr _ (mem_union_right _ (mem_image.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,rfl⟩))

/-- One integer vector preserves the signs of every specified form,
including all zero values. -/
theorem same_signs (S : Finset I) (w : I → R) (C : Finset (I → ℤ)) :
    ∃ v : I → ℤ, ∀ c ∈ C,
      (0 ≤ val S c w ↔ 0 ≤ val S c v) ∧ (0 < val S c w ↔ 0 < val S c v) := by
  let neg := fun c : I → ℤ => fun j => -c j
  obtain ⟨v,hv⟩ := integer_model S w (C ∪ C.image neg)
  refine ⟨v,fun c hc => ?_⟩
  have p := hv c (mem_union_left _ hc)
  have n := hv (neg c) (mem_union_right _ (mem_image_of_mem neg hc))
  have eq {A : Type} [CommRing A] (x : I → A) : val S (neg c) x = -val S c x := by
    simp only [val,neg,Int.cast_neg,neg_mul,sum_neg_distrib]
  rw [eq,eq] at n
  refine ⟨⟨fun e => (p e).1,?_⟩,⟨fun e => (p e.le).2 e,?_⟩⟩
  · intro e
    by_contra! bad
    exact (neg_pos.mp ((n (neg_nonneg.mpr bad.le)).2 (neg_pos.mpr bad))).not_ge e
  intro e
  by_contra! bad
  exact e.not_ge (neg_nonneg.mp (n (neg_nonneg.mpr bad)).1)

end Signs

end Boundary
