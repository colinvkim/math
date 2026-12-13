import BistarStar.Counts
import BistarStar.Bits

/-! The integer test covers every labeled residual graph. -/

open SimpleGraph Finset TreeCycle
open scoped Classical

noncomputable section
namespace BistarStar

open Check

variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V}

lemma common_upper {x y : V} (hx : x ∈ rest G v) :
    cc G x y ≤ (nb G (rest G v) x ∩ nb G (rest G v) y).card +
      (nb G (side G v) x ∩ nb G (side G v) y).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_common.mp hz
  by_cases h : G.Adj v z
  · have s := mem_side.mpr h
    exact mem_union_right _ (mem_inter.mpr ⟨mem_nb.mpr ⟨s,a⟩,mem_nb.mpr ⟨s,b⟩⟩)
  have ne : v ≠ z := fun e => (mem_rest.mp hx).2 (e.symm ▸ a.symm)
  have s := mem_rest.mpr ⟨ne,h⟩
  exact mem_union_left _ (mem_inter.mpr ⟨mem_nb.mpr ⟨s,a⟩,mem_nb.mpr ⟨s,b⟩⟩)

omit [Fintype V] in
lemma map_member {d : ℕ} (u : Fin d ↪ V) (T : Finset (Fin d)) (j : Fin d) :
    u j ∈ T.map u ↔ j ∈ T := by simp

theorem Tight.no_labels (h : Tight G 6 v) (a : Fin 4 ↪ V) (u : Fin 8 ↪ V)
    (aa : univ.map a = side G v) (uu : univ.map u = rest G v)
    (lab : ∀ i : Fin 8, nb G (side G v) (u i) = (bits 4 (label i)).map a) : False := by
  have sa (j) : a j ∈ side G v := by rw [← aa]; simp
  have ru (j) : u j ∈ rest G v := by rw [← uu]; simp
  have profile (i : Fin 8) (j : Fin 4) : G.Adj (u i) (a j) ↔ (label i).testBit j := by
    rw [← bit_iff,← map_member a,← lab,mem_nb,and_iff_right (sa j)]
  have represented (i : Fin 8) : ∃ m : Fin 256,
      nb G (rest G v) (u i) = (bits 8 m).map u := by
    rw [← uu,nb,filter_map]
    obtain ⟨m,eq⟩ := can_encode (univ.filter (G.Adj (u i) ∘ u))
    exact ⟨m,by rw [eq]⟩
  choose r hr using represented
  have get (i j : Fin 8) : G.Adj (u i) (u j) ↔ (r i).val.testBit j := by
    rw [← bit_iff,← map_member u,← hr,mem_nb,and_iff_right (ru j)]
  have occ (j : Fin 4) :
      nb G (rest G v) (a j) = (bits 8 (holders j)).map u := by
    rw [← uu,nb,filter_map,map_inj]
    ext i
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply,bit_iff,
      G.adj_comm (a j),profile,label_holders]
  have row (i : Fin 8) : legal i (r i) := by
    have bound := h.internal (ru i)
    rw [deg,hr,card_map,bit_wt] at bound
    rw [legal,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true]
    refine ⟨⟨?_,decide_eq_true bound⟩,?_⟩
    · simpa only [Bool.not_eq_true',← Bool.not_eq_true,← get] using
        (G.loopless.irrefl (u i))
    intro j hj
    have hj4 : j < 4 := by simp at hj; omega
    let b : Fin 4 := ⟨j,hj4⟩
    rw [Bool.or_eq_true]
    by_cases e : G.Adj (u i) (a b)
    · exact Or.inl ((profile i b).mp e)
    have le := h.missed (ru i) (sa b) e
    have eq : nb G (nb G (rest G v) (u i)) (a b) =
        nb G (rest G v) (u i) ∩ nb G (rest G v) (a b) := by
      ext; simp only [mem_nb,mem_inter]; tauto
    rw [deg,eq,hr,occ,← map_inter,card_map,← bit_inter,bit_wt] at le
    exact Or.inr (decide_eq_true le)
  have pair (i j : Fin 8) (ne : i ≠ j) : compatible i j (r i) (r j) := by
    rw [compatible,Bool.and_eq_true,Bool.or_eq_true]
    constructor
    · apply beq_iff_eq.mpr
      apply Bool.eq_iff_iff.mpr
      rw [← get,← get,G.adj_comm]
    by_cases e : G.Adj (u i) (u j)
    · exact Or.inl ((get i j).mp e)
    have lo := h.meet (u.injective.ne ne) e
    rw [h.order] at lo
    have le := common_upper (y := u j) (ru i)
    rw [hr,hr,lab,lab,← map_inter,← map_inter,card_map,card_map,← bit_inter,bit_wt,
      label_wt] at le
    right; apply decide_eq_true; omega
  have e := accept r row pair
  rw [no_completion] at e
  contradiction

end BistarStar
