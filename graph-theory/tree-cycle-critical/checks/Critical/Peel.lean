import Critical.Stem

/-! Place a leaf and its neighbor on a red edge in the cycle.
All other vertices of its class go outside. The remaining vertices
admit distinct representatives among the unreserved cycle positions. -/

open SimpleGraph Finset
open scoped Classical
open private TreeCycle.combine from TreeCycle.Hall

noncomputable section
namespace TreeCycle

variable {U V : Type} {T : SimpleGraph U} {G : SimpleGraph V}
variable [DecidableEq U] [DecidableEq V]
variable {X : Finset U} {Z : Finset V} {C : List V} {l t r : U} {u w x : V}

private lemma place_stem (hr : r ∈ X.erase l) (hx : x ∈ Z)
    (hw : w ∉ Z) (he : (X.erase l).card = Z.card) :
    ∃ f : U → V, f l = w ∧ f r = x ∧
      (∀ y ∈ X.erase l, f y ∈ Z) ∧ Set.InjOn f X := by
  let p : ↥(X.erase l) ≃ ↥Z := Fintype.equivOfCardEq (by simpa using he)
  let q := p.trans (Equiv.swap (p ⟨r,hr⟩) (⟨x,hx⟩ : ↥Z))
  let f (y) := if h : y ∈ X.erase l then (q ⟨y,h⟩).val else w
  have hout (y) (hy : y ∈ X.erase l) : f y ∈ Z := by
    unfold f
    rw [dif_pos hy]
    exact (q ⟨y,hy⟩).property
  have hf : f l = w := by simp [f]
  refine ⟨f,hf,by unfold f; rw [dif_pos hr]; simp [q],hout,?_⟩
  intro a ha b hb hab
  by_cases hal : a = l
  · subst a
    by_contra hne
    have h := hout b (mem_erase.mpr ⟨Ne.symm hne,hb⟩)
    exact hw (hf ▸ hab.symm ▸ h)
  have ha' : a ∈ X.erase l := mem_erase.mpr ⟨hal,ha⟩
  by_cases hbl : b = l
  · subst b
    exact (hw (hf ▸ hab ▸ hout a ha')).elim
  have hb' : b ∈ X.erase l := mem_erase.mpr ⟨hbl,hb⟩
  have e : q ⟨a,ha'⟩ = q ⟨b,hb'⟩ := by
    apply Subtype.ext
    unfold f at hab
    rwa [dif_pos ha',dif_pos hb'] at hab
  exact congrArg Subtype.val (q.injective e)

variable [Fintype U] [Fintype V]

omit [Fintype V] in
lemma assign_le {Y : Type} [Fintype Y] (t : Y → Finset V) (d : Y → ℕ) (a : ℕ)
    (hp : ∀ y, 1 ≤ d y) (hs : (∑ y, (d y - 1)) + 1 ≤ a)
    (hl : ∀ y, d y = 1 → Fintype.card Y ≤ (t y).card)
    (hm : ∀ y, 2 ≤ d y → a ≤ ((t y).card+1)*(d y-1)) :
    ∃ g : Y → V, Function.Injective g ∧ ∀ y, g y ∈ t y :=
  assign t d _ hp rfl hl (fun y hy => hs.trans (hm y hy))

lemma Longest.peel (h : Longest G C) (hb : Quarter G)
    (hc : 3*C.toFinsetᶜ.card+2 ≤ C.length)
    (ht : T.IsTree) (hn : 4 ≤ Fintype.card U) (hs : Side T X)
    (he : X.card = Xᶜ.card) (hz : X.card = C.toFinsetᶜ.card+1)
    (hl : l ∈ X) (hty : t ∈ Xᶜ) (hr : r ∈ X.erase l)
    (hleaf : nb T univ l = {t}) (hdeg : 2 ≤ deg T X t)
    (hpair : nb T X t = {l,r} ∨ ∀ i ∈ C.toFinsetᶜ, Gᶜ.Adj u i)
    (hu : u ∈ C.toFinset) (hw : w ∈ C.toFinset) (hx : x ∈ C.toFinsetᶜ)
    (huw : Gᶜ.Adj u w) (hux : Gᶜ.Adj u x)
    (hp : (spare G C u w C.toFinsetᶜ).Nonempty) : T.IsContained Gᶜ := by
  obtain ⟨f,fl,fr,fo,fi⟩ := place_stem hr hx (w := w)
    (fun hv => mem_compl.mp hv hw) (by rw [card_erase_of_mem hl]; omega)
  let Y := Xᶜ.erase t
  let d (y : ↥Y) := deg T X y.val
  let D (y : ↥Y) := (nb T X y.val).image f
  let S (y : ↥Y) := spare G C u w (D y)
  have hD (y) : D y ⊆ C.toFinsetᶜ := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,hiy⟩ := mem_nb.mp hi
    apply fo
    refine mem_erase.mpr ⟨?_,hi⟩
    rintro rfl
    have hem : y.val ∈ nb T univ i := mem_nb.mpr ⟨mem_univ _,hiy.symm⟩
    exact (mem_erase.mp y.property).1 (mem_singleton.mp (hleaf ▸ hem))
  have hcard (y) : (D y).card = d y :=
    card_image_iff.mpr (fi.mono (show (↑(nb T X y.val) : Set U) ⊆ X from
      fun _ hv => (mem_nb.mp hv).1))
  have hy : Fintype.card ↥Y = C.toFinsetᶜ.card := by
    rw [Fintype.card_coe,card_erase_of_mem hty]
    omega
  have htotal : (∑ y : ↥Y, (d y - 1)) + 1 ≤ C.toFinsetᶜ.card := by
    have hh := hs.excess ht (by omega)
    rw [sum_coe_sort Xᶜ (fun y => deg T X y - 1)] at hh
    rw [← sum_erase_add _ _ hty] at hh
    unfold d
    rw [sum_coe_sort Y (fun y => deg T X y - 1)]
    unfold Y
    omega
  obtain ⟨g,hg,hmem⟩ := assign_le S d C.toFinsetᶜ.card
    (fun y => hs.nonisolated ht (by omega) (mem_erase.mp y.property).2) htotal
    (fun y hdy => hy.le.trans (h.spare_leaf hc (hD y) ((hcard y).trans hdy)))
    (fun y hdy => by
      have := h.spare_common hb hc hp (hD y) (by rwa [hcard])
      rwa [hcard] at this)
  let A := insert w C.toFinsetᶜ
  let F (y : ↥(Xᶜ)) := if h : y.val ∈ Y then g ⟨y.val,h⟩ else u
  have him (i) (hi : i ∈ X) : f i ∈ A := by
    by_cases h : i = l
    · rw [h,fl]; exact mem_insert_self _ _
    exact mem_insert_of_mem (fo i (mem_erase.mpr ⟨h,hi⟩))
  have uv (y : ↥Y) : g y ≠ u := (mem_spare.mp (hmem y)).2.1
  have hit (y : ↥(Xᶜ)) (hy : y.val ∉ Y) : y.val = t := by
    by_contra hn
    exact hy (mem_erase.mpr ⟨hn,y.property⟩)
  have hinj : Function.Injective F := by
    intro a b h
    unfold F at h
    split at h <;> rename_i ha <;> split at h <;> rename_i hb
    · exact Subtype.ext (congrArg (fun z : ↥Y => z.val) (hg h))
    · exact (uv _ h).elim
    · exact (uv _ h.symm).elim
    · exact Subtype.ext ((hit _ ha).trans (hit _ hb).symm)
  refine TreeCycle.combine hs him fi hinj ?_ ?_
  · intro y
    apply mem_compl.mpr
    unfold F
    split
    · rename_i hy
      obtain ⟨hw',_,hc',_⟩ := mem_spare.mp (hmem ⟨_,hy⟩)
      exact fun he => (mem_insert.mp he).elim hw' (fun hv => mem_compl.mp hv hc')
    · exact fun he => (mem_insert.mp he).elim huw.ne (fun hv => mem_compl.mp hv hu)
  · intro y i hi
    unfold F
    split
    · rename_i hy
      let a : ↥Y := ⟨y.val,hy⟩
      have hf : f i ∈ D a := mem_image_of_mem _ hi
      obtain ⟨_,_,hc',had⟩ := mem_spare.mp (hmem a)
      exact (compl_adj G (g a) (f i)).mpr
        ⟨fun e => mem_compl.mp (hD a hf) (e ▸ hc'),had _ hf⟩
    · rename_i hy
      rw [hit y hy] at hi
      rcases hpair with hpair|hall
      · rw [hpair,mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · rwa [fl]
        · rwa [fr]
      · by_cases hil : i = l
        · rwa [hil,fl]
        exact hall _ (fo i (mem_erase.mpr ⟨hil,(mem_nb.mp hi).1⟩))

end TreeCycle
