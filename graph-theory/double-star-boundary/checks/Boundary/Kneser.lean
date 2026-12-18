import Boundary.Copies

/-! The balanced Kneser construction. The cardinality calculations use
binomial coefficients and do not enumerate labelings. -/

open SimpleGraph Finset TreeCycle BistarStar
open scoped Classical

noncomputable section
namespace Boundary

abbrev Label := ↥(powersetCard 2 (univ : Finset (Fin 7)))

lemma label_size (x : Label) : x.val.card = 2 := (mem_powersetCard.mp x.property).2

lemma labels : Fintype.card Label = 21 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  decide

def kneser : SimpleGraph Label where
  Adj x y := Disjoint x.val y.val
  symm := fun _ _ h => h.symm
  loopless := ⟨by
    intro x h
    have : x.val = ∅ := disjoint_self.mp h
    have := label_size x
    simp_all⟩

def balanced (q : ℕ) : SimpleGraph (Label × Fin q) := kneser.comap Prod.fst

lemma order (q : ℕ) : Fintype.card (Label × Fin q) = 21*q := by
  rw [Fintype.card_prod,labels,Fintype.card_fin]

lemma avoid_count (s : Finset (Fin 7)) :
    (univ.filter (fun x : Label => Disjoint s x.val)).card =
      (7-s.card).choose 2 := by
  have eq : (univ.filter (fun x : Label => Disjoint s x.val)).card =
      (powersetCard 2 sᶜ).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx
      exact mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_right.mpr
        (mem_filter.mp hx).2.symm,label_size x⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    intro a ha
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
    exact ⟨⟨a,mem_powersetCard.mpr ⟨subset_univ a,sz⟩⟩,
      mem_filter.mpr ⟨mem_univ _,(subset_compl_iff_disjoint_right.mp sub).symm⟩,rfl⟩
  rw [eq,card_powersetCard,card_compl,Fintype.card_fin]

lemma avoid_copies (s : Finset (Fin 7)) (q : ℕ) :
    (univ.filter (fun x : Label × Fin q => Disjoint s x.1.val)).card =
      (7-s.card).choose 2 * q := by
  rw [← univ_product_univ,filter_product_left (fun x : Label => Disjoint s x.val),
    card_product,avoid_count,card_univ,Fintype.card_fin]

lemma balanced_deg (q : ℕ) (x : Label × Fin q) :
    deg (balanced q) univ x = 10*q := by
  have h := avoid_copies x.1.val q
  rw [label_size] at h
  have eq : nb (balanced q) univ x =
      univ.filter (fun y : Label × Fin q => Disjoint x.1.val y.1.val) := by
    ext
    simp only [mem_nb,balanced,comap_adj,kneser,mem_filter]
  rw [deg,eq,h,show Nat.choose (7-2) 2 = 10 by decide]

lemma balanced_meet (q : ℕ) (x y : Label × Fin q) (e : ¬(balanced q).Adj x y) :
    6*q ≤ cc (balanced q) x y := by
  have eq : nb (balanced q) (nb (balanced q) univ x) y =
      univ.filter (fun z : Label × Fin q => Disjoint (x.1.val ∪ y.1.val) z.1.val) := by
    ext
    simp only [mem_common,balanced,comap_adj,kneser,mem_filter,mem_univ,true_and,
      disjoint_union_left]
  obtain ⟨a,ax,ay⟩ := not_disjoint_iff.mp
    (show ¬Disjoint x.1.val y.1.val from e)
  have inter : 0 < (x.1.val ∩ y.1.val).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨ax,ay⟩⟩
  have sz := card_union_add_card_inter x.1.val y.1.val
  rw [label_size,label_size] at sz
  rw [cc,deg,eq,avoid_copies]
  exact Nat.mul_le_mul_right q (Nat.choose_le_choose 2
    (show 4 ≤ 7 - (x.1.val ∪ y.1.val).card by omega))

theorem construction (q n m : ℕ) (cap : 10*q ≤ n) (space : 15*q ≤ n+m+1) :
    Free (balanced q) n m := by
  apply Conditions.excludes
  refine ⟨fun x => by rw [balanced_deg]; exact cap,?_⟩
  intro x y e
  have := balanced_meet q x y e
  rw [order]
  omega

def Forces (p n m : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V = p →
    ∀ G : SimpleGraph V, tree n m ⊑ G ∨ tree n m ⊑ Gᶜ

theorem Forces.mono {p q n m : ℕ} (h : Forces p n m) (pq : p ≤ q) : Forces q n m := by
  intro V _ size G
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin p) (β := V) (by rw [Fintype.card_fin,size]; exact pq)
  rcases h (Fin p) (Fintype.card_fin p) (G.comap f) with blue | red
  · exact Or.inl (blue.trans ⟨⟨⟨f,fun e => e⟩,f.injective⟩⟩)
  right
  refine red.trans ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  intro x y e
  exact (G.compl_adj _ _).mpr ⟨f.injective.ne e.ne,((G.comap f).compl_adj _ _).mp e |>.2⟩

theorem lower (m : ℕ) : ¬Forces (21*(m/5)) (2*m) m := by
  intro h
  exact construction (m/5) (2*m) m (by omega) (by omega)
    (h _ (order _) (balanced _))

end Boundary
