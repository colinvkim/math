import HostDegree.Product

/-! The sharp example for paths from Aragão, Marciano and Mendonça, §2. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace HostDegree

variable {V : Type} {G : SimpleGraph V} {x y z : V}
variable {A I S T U X Y : Finset V} {M s : ℕ}
variable {W : Type} {H R B : SimpleGraph V} {P : SimpleGraph W}
variable {n m N q h k L w : ℕ}

/-- Partition q vertices by residue, allowing empty parts. -/
def residue (q k : ℕ) : SimpleGraph (Fin q) where
  Adj x y := x ≠ y ∧ x.val % (k+1) = y.val % (k+1)
  symm := fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

lemma residue_excludes [Fintype W] (hp : P.Preconnected)
    (ht : h < Fintype.card W) (hu : q ≤ (k+1)*h) : ¬P ⊑ residue q k := by
  rintro ⟨f⟩
  have eq : ∀ x y, (f x).val % (k+1) = (f y).val % (k+1) :=
    same_label hp (f := fun x => (f x).val % (k+1))
      (fun i j e => (f.toHom.map_adj e).2)
  have le (x : W) : (f x).val / (k+1) < h := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [mul_comm]
    exact lt_of_lt_of_le (f x).isLt hu
  let g : W → Fin h := fun x => ⟨_,le x⟩
  have inj : Function.Injective g := by
    intro x y he
    apply f.injective
    apply Fin.ext
    have ev : (f x).val / (k+1) = (f y).val / (k+1) := congrArg Fin.val he
    have hl := Nat.div_add_mod (f x).val (k+1)
    have hr := Nat.div_add_mod (f y).val (k+1)
    rw [ev,eq x y] at hl
    exact hl.symm.trans hr
  have := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin] at this
  omega

lemma residue_degree (hl : (k+1)*L ≤ q) (x : Fin q) :
    L ≤ (ball (residue q k) univ x).card := by
  let r := x.val % (k+1)
  have hr : r < k+1 := Nat.mod_lt _ (by omega)
  have ok (j : Fin L) : r + (k+1)*j.val < q := by
    have := Nat.mul_le_mul_left (k+1) (show j.val+1 ≤ L from j.isLt)
    nlinarith
  let f : Fin L → Fin q := fun i => ⟨_,ok i⟩
  have inj : Function.Injective f := by
    intro i j he
    have e : r + (k+1)*i.val = r + (k+1)*j.val := congrArg Fin.val he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e))
  have hb (i) (_ : i ∈ (univ : Finset (Fin L))) : f i ∈ ball (residue q k) univ x := by
    refine mem_ball.mpr ⟨mem_univ _,?_⟩
    by_cases e : x = f i
    · exact Or.inl e
    refine Or.inr ⟨e,?_⟩
    change r = (r + (k+1)*i.val) % (k+1)
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have := card_le_card_of_injOn (s := univ) (t := ball (residue q k) univ x) f
    (fun i hi => hb i hi) inj.injOn
  simpa using this

/-- Both directions, including arbitrary finite host types. The number
k is uniquely specified by the interval. -/
theorem path_exact (V : Type) [Fintype V] (hm : 2 ≤ m) (hk : 1 ≤ k)
    (lo : (m-1)*(n-1)*k < Fintype.card V)
    (up : Fintype.card V ≤ (m-1)*(n-1)*(k+1)) :
    IsLeast (sufficient V (pathGraph n) m)
      (Fintype.card V - ((k * (Fintype.card V ⌈/⌉ (m-1))) ⌈/⌉ (k+1))) := by
  have hv : 0 < Fintype.card V := by omega
  haveI := Fintype.card_pos_iff.mp hv
  have hn : 2 ≤ n := by
    by_contra! he
    rw [show n-1 = 0 by omega,mul_zero,zero_mul] at up
    omega
  refine ⟨fun H _ hd => path_conjecture H hm lo up hd,?_⟩
  intro d hd
  let q := Fintype.card V ⌈/⌉ (m-1)
  obtain ⟨r,_,hsize,hq⟩ := quota_range hm hn lo up hk (q := q) rfl
  have hp := r.hM
  have hL := r.Lh
  have e : q-1+1 = q := by omega
  have hu := r.upper
  have hl := r.low
  rw [e] at hu hl
  have hj := residue_excludes (pathGraph_preconnected n)
    (by rw [Fintype.card_fin]; omega : n-1 < Fintype.card (Fin n)) hu
  have res := block_lower hm (by rw [Fintype.card_fin]; exact hsize :
      Fintype.card V ≤ (m-1) * Fintype.card (Fin q))
    (by rw [Fintype.card_fin]; exact hq) (pathGraph_preconnected n) hj
    (by rw [Fintype.card_fin]; omega : q/(k+1) ≤ Fintype.card (Fin q)) (residue_degree hl) hd
  rw [Fintype.card_fin] at res
  rw [ceil_scale]
  change Fintype.card V - (q-q/(k+1)) ≤ d
  omega

/-- The exact threshold stated without interval or quotient parameters. -/
theorem path_threshold (n m N : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hN : (n-1)*(m-1) < N) :
    let q := N ⌈/⌉ (m-1)
    let k := (q-1)/(n-1)
    IsLeast (sufficient (Fin N) (pathGraph n) m) (N - q + q/(k+1)) := by
  intro q k
  have hp : 0 < m-1 := by omega
  have hq : n-1 < q := by
    by_contra! he
    have := (ceilDiv_le_iff_le_mul hp).mp he
    rw [mul_comm] at this
    omega
  have nq : q ≤ N := (ceilDiv_le_iff_le_mul hp).mpr (by nlinarith)
  have hg : n-1 ≤ q-1 := by omega
  have r := range_floor (by omega : 0 < n-1) hg
  have sl : (n-1)*k < q := by
    rw [mul_comm]
    have : k*(n-1) ≤ q-1 := r.lower
    omega
  have su : q ≤ (n-1)*(k+1) := by
    rw [mul_comm]
    have : q-1+1 ≤ (k+1)*(n-1) := r.upper
    omega
  have lo : (m-1)*(n-1)*k < Fintype.card (Fin N) := by
    rw [Fintype.card_fin,mul_assoc]
    exact lt_of_not_ge (fun h => sl.not_ge ((ceilDiv_le_iff_le_mul hp).mpr h))
  have up : Fintype.card (Fin N) ≤ (m-1)*(n-1)*(k+1) := by
    rw [Fintype.card_fin,mul_assoc]
    exact (ceilDiv_le_iff_le_mul hp).mp su
  have ans := path_exact (Fin N) hm r.kp lo up
  rw [Fintype.card_fin,ceil_scale] at ans
  have e : N - (q-q/(k+1)) = N - q + q/(k+1) := by
    generalize he : q/(k+1) = l
    have le : l ≤ q := he ▸ Nat.div_le_self _ _
    omega
  rw [← e]
  exact ans

end HostDegree
