/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Fronts

/-!
# The minimal bad array lemma

We prove the minimal bad array lemma of Nash-Williams and Laver: given a partial ranking
`lt'` of a relation `r` (a well-founded strict relation compatible with `r`), every bad array
on a block lies above a bad array that is minimal with respect to the induced order on
arrays (`PaperLib.Order.BQO.laver_minimal_bad`, Laver's version on blocks, following
Fraïssé's proof). We then derive Simpson's pointwise version for locally constant maps on
`PaperLib.Order.BQO.InfSeq` (`PaperLib.Order.BQO.exists_minimal_bad`), which is the form used
to prove that well-founded labelled trees are bqo.

PaperLib already has a minimal bad array lemma, `Descriptive.exists_minimal_isBadArrayOn`
(`PaperLib.SetTheory.Descriptive.MinimalBadArray`), for arrays with values in a *countable*
type `Q`. The versions here remove the countability assumption, which is needed because the
labels used in Laver's proof (well-founded trees over a bqo, codes of labelled orders) range
over uncountable types.

## Main declarations

- `PaperLib.Order.BQO.PartialRanking`: partial rankings.
- `PaperLib.Order.BQO.BlockLe`, `PaperLib.Order.BQO.ArrLe`, `PaperLib.Order.BQO.ArrLt`: the
  orders on blocks and arrays.
- `PaperLib.Order.BQO.laver_minimal_bad`: the minimal bad array lemma on blocks.
- `PaperLib.Order.BQO.exists_minimal_bad`: the minimal bad locally constant map.

## References

- C. St. J. A. Nash-Williams, *On well-quasi-ordering infinite trees*, Proc. Cambridge
  Philos. Soc. 61 (1965), 697–720.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- S. G. Simpson, *Bqo-theory and Fraïssé's conjecture*, Chapter 9 of R. Mansfield and
  G. Weitkamp, *Recursive Aspects of Descriptive Set Theory*, Oxford University Press, 1985.
-/

public section

namespace PaperLib.Order.BQO

variable {α : Type*} {r lt' : α → α → Prop}

/-- A partial ranking of the relation `r`: a well-founded transitive relation `lt'` contained
in `r` and compatible with it on the right. -/
structure PartialRanking (r : α → α → Prop) (lt' : α → α → Prop) : Prop where
  /-- `r` is reflexive. -/
  refl : ∀ a, r a a
  /-- `lt'` is well-founded. -/
  wf : WellFounded lt'
  /-- `lt'` is transitive. -/
  trans : ∀ a b c, lt' a b → lt' b c → lt' a c
  /-- `r` followed by `lt'` is `r`. -/
  compat : ∀ p q s, r p q → lt' q s → r p s
  /-- `lt'` is contained in `r`. -/
  le_of_lt : ∀ q s, lt' q s → r q s

/-- The order `B ⋖⁻ C` on blocks: the base of `B` is contained in that of `C`, and every
member of `B` extends a member of `C`. -/
@[expose] def BlockLe (B C : Set (Finset ℕ)) : Prop :=
  base B ⊆ base C ∧ ∀ t ∈ B, ∃ s ∈ C, IsInit s ↑t

/-- The order `f ⋖⁻' g` on arrays `f : B → α`, `g : C → α`: `B ⋖⁻ C`, the arrays agree on
`B ∩ C`, and `f t` is `lt'`-below `g s` whenever `s ∈ C` is a proper initial segment of
`t ∈ B`. -/
@[expose] def ArrLe (lt' : α → α → Prop) (B : Set (Finset ℕ)) (f : Finset ℕ → α)
    (C : Set (Finset ℕ)) (g : Finset ℕ → α) : Prop :=
  BlockLe B C ∧ (∀ s ∈ B ∩ C, f s = g s) ∧
    ∀ s ∈ C, ∀ t ∈ B, IsProperInit s t → lt' (f t) (g s)

/-- The strict order `f ⋖' g` on arrays: `f ⋖⁻' g` and `B ⊄ C`. -/
@[expose] def ArrLt (lt' : α → α → Prop) (B : Set (Finset ℕ)) (f : Finset ℕ → α)
    (C : Set (Finset ℕ)) (g : Finset ℕ → α) : Prop :=
  ArrLe lt' B f C g ∧ ¬ B ⊆ C

/-- The members of `B` below `n` that leave the base of `C`. -/
private def E (C B : Set (Finset ℕ)) (n : ℕ) : Set (Finset ℕ) :=
  {t ∈ B | (↑t : Set ℕ) ⊆ Set.Iic n ∪ base C ∧ ¬ (↑t : Set ℕ) ⊆ base C}

/-- The maxima of members of `B` inside the base of `C` but not in `C`. -/
private def Mset (C B : Set (Finset ℕ)) : Set ℕ :=
  {k | ∃ t ∈ B, (↑t : Set ℕ) ⊆ base C ∧ t ∉ C ∧ ∃ h : t.Nonempty, t.max' h = k}


/-! ### Initial segments and blocks: basic API -/

section API

private theorem mem_base {B : Set (Finset ℕ)} {x : ℕ} : x ∈ base B ↔ ∃ s ∈ B, x ∈ s := by
  simp [base]

private theorem subset_base {B : Set (Finset ℕ)} {t : Finset ℕ} (ht : t ∈ B) :
    (↑t : Set ℕ) ⊆ base B :=
  fun _ hx ↦ mem_base.2 ⟨t, ht, hx⟩

private theorem base_mono {B C : Set (Finset ℕ)} (h : B ⊆ C) : base B ⊆ base C := fun x hx ↦ by
  obtain ⟨s, hs, hx⟩ := mem_base.1 hx
  exact mem_base.2 ⟨s, h hs, hx⟩

private theorem base_union (B C : Set (Finset ℕ)) : base (B ∪ C) = base B ∪ base C := by
  ext x
  simp only [mem_base, Set.mem_union]
  constructor
  · rintro ⟨s, hs | hs, hx⟩
    · exact Or.inl ⟨s, hs, hx⟩
    · exact Or.inr ⟨s, hs, hx⟩
  · rintro (⟨s, hs, hx⟩ | ⟨s, hs, hx⟩)
    · exact ⟨s, Or.inl hs, hx⟩
    · exact ⟨s, Or.inr hs, hx⟩

private theorem isInit_refl (s : Finset ℕ) : IsInit s ↑s := ⟨subset_rfl, fun _ hx _ _ _ ↦ hx⟩

private theorem IsInit.trans {s t : Finset ℕ} {X : Set ℕ} (h1 : IsInit s ↑t) (h2 : IsInit t X) :
    IsInit s X :=
  ⟨h1.1.trans h2.1, fun x hx y hy hxy ↦ h1.2 x (h2.2 x hx y (h1.1 hy) hxy) y hy hxy⟩

private theorem IsInit.antisymm {s t : Finset ℕ} (h1 : IsInit s ↑t) (h2 : IsInit t ↑s) : s = t :=
  Finset.coe_injective (Set.Subset.antisymm h1.1 h2.1)

private theorem IsInit.mono {s : Finset ℕ} {X Y : Set ℕ} (h : IsInit s X) (hs : (↑s : Set ℕ) ⊆ Y)
    (hYX : Y ⊆ X) : IsInit s Y :=
  ⟨hs, fun x hx y hy hxy ↦ h.2 x (hYX hx) y hy hxy⟩

private theorem IsInit.total {s t : Finset ℕ} {X : Set ℕ} (hs : IsInit s X) (ht : IsInit t X) :
    IsInit s ↑t ∨ IsInit t ↑s := by
  by_cases hst : (↑s : Set ℕ) ⊆ ↑t
  · left
    exact ⟨hst, fun x hx y hy hxy ↦ hs.2 x (ht.1 hx) y hy hxy⟩
  · right
    obtain ⟨y, hys, hyt⟩ := Set.not_subset.mp hst
    have hts : (↑t : Set ℕ) ⊆ ↑s := by
      intro z hz
      rcases lt_or_ge z y with hzy | hyz
      · exact hs.2 z (ht.1 hz) y hys hzy
      · rcases hyz.lt_or_eq with hyz | rfl
        · exact absurd (ht.2 y (hs.1 hys) z hz hyz) hyt
        · exact absurd hz hyt
    exact ⟨hts, fun x hx y hy hxy ↦ ht.2 x (hs.1 hx) y hy hxy⟩

private theorem IsInit.mem_of_le_max' {s : Finset ℕ} {X : Set ℕ} (hs : IsInit s X)
    (hne : s.Nonempty)
    {x : ℕ} (hx : x ∈ X) (hle : x ≤ s.max' hne) : x ∈ s := by
  rcases hle.lt_or_eq with h | h
  · exact hs.2 x hx _ (s.max'_mem hne) h
  · rw [h]; exact s.max'_mem hne

/-- `t` followed by the part of `base B` above `t`. -/
private def extSet (B : Set (Finset ℕ)) (t : Finset ℕ) : Set ℕ := ↑t ∪ {x ∈ base B | t.sup id < x}

private theorem extSet_infinite {B : Set (Finset ℕ)} (hB : (base B).Infinite) (t : Finset ℕ) :
    (extSet B t).Infinite := by
  apply Set.Infinite.mono Set.subset_union_right
  have : {x ∈ base B | t.sup id < x} = base B \ Set.Iic (t.sup id) := by
    ext x; simp [not_le]
  rw [this]
  exact hB.sdiff (Set.finite_Iic _)

private theorem extSet_subset {B : Set (Finset ℕ)} {t : Finset ℕ} (ht : (↑t : Set ℕ) ⊆ base B) :
    extSet B t ⊆ base B :=
  Set.union_subset ht (fun _ hx ↦ hx.1)

private theorem isInit_extSet (B : Set (Finset ℕ)) (t : Finset ℕ) : IsInit t (extSet B t) := by
  refine ⟨Set.subset_union_left, ?_⟩
  rintro x (hx | hx) y hy hxy
  · exact hx
  · have := Finset.le_sup (f := id) hy
    exact absurd hxy (not_lt.mpr (this.trans hx.2.le))

variable {B C : Set (Finset ℕ)}

private theorem IsBlock.eq_of_isInit (hB : IsBlock B) {s t : Finset ℕ} (hs : s ∈ B) (ht : t ∈ B)
    (h : IsInit s ↑t) : s = t :=
  (hB.exists_unique (extSet B t) (extSet_subset (subset_base ht))
    (extSet_infinite hB.infinite t)).unique ⟨hs, h.trans (isInit_extSet B t)⟩
    ⟨ht, isInit_extSet B t⟩

private theorem IsBlock.eq_of_isInit_same (hB : IsBlock B) {s t : Finset ℕ} {X : Set ℕ} (hs : s ∈ B)
    (ht : t ∈ B) (hsX : IsInit s X) (htX : IsInit t X) : s = t :=
  (hsX.total htX).elim (fun h ↦ hB.eq_of_isInit hs ht h) (fun h ↦ (hB.eq_of_isInit ht hs h).symm)

private theorem IsBlock.nonempty_of_mem (hB : IsBlock B) {s : Finset ℕ} (hs : s ∈ B) :
    s.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  rintro rfl
  obtain ⟨x, hx⟩ := hB.infinite.nonempty
  obtain ⟨u, hu, hxu⟩ := mem_base.1 hx
  have := hB.eq_of_isInit hs hu ⟨by simp, by simp⟩
  subst this
  simp at hxu

private theorem IsBlock.exists_comparable (hB : IsBlock B) {t : Finset ℕ}
    (ht : (↑t : Set ℕ) ⊆ base B) :
    ∃ u ∈ B, IsInit t ↑u ∨ IsInit u ↑t := by
  obtain ⟨u, ⟨hu, huX⟩, -⟩ :=
    hB.exists_unique (extSet B t) (extSet_subset ht) (extSet_infinite hB.infinite t)
  exact ⟨u, hu, (isInit_extSet B t).total huX⟩

private theorem Mset_nonempty (hB : IsBlock B) (hC : IsBlock C) (hCB : BlockLe C B)
    (hne : ¬ C ⊆ B) :
    (Mset C B).Nonempty := by
  obtain ⟨t, htC, htB⟩ := Set.not_subset.mp hne
  obtain ⟨s, hsB, hst⟩ := hCB.2 t htC
  have hsne := hB.nonempty_of_mem hsB
  refine ⟨_, s, hsB, hst.1.trans (subset_base htC), fun hsC ↦ ?_, hsne, rfl⟩
  rw [hC.eq_of_isInit hsC htC hst] at hsB
  exact htB hsB

end API

/-- Gluing `C` with an initial part of `B` gives a block between them. -/
private theorem block_extension {B C : Set (Finset ℕ)} (hB : IsBlock B) (hC : IsBlock C)
    (hCB : BlockLe C B) (hne : ¬ C ⊆ B)
    (n : ℕ) (hn : ∀ k ∈ Mset C B, n ≤ k) :
    IsBlock (C ∪ E C B n) ∧ BlockLe C (C ∪ E C B n) ∧ BlockLe (C ∪ E C B n) B ∧
      ¬ (C ∪ E C B n) ⊆ B ∧ sInf (Mset (C ∪ E C B n) B) = sInf (Mset C B) := by
  set D := C ∪ E C B n with hD
  have hEB : E C B n ⊆ B := fun t ht ↦ ht.1
  have hbaseE : base (E C B n) ⊆ Set.Iic n ∪ base C := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_base.1 hx
    exact ht.2.1 hxt
  have hbaseD : base D ⊆ Set.Iic n ∪ base C := by
    rw [base_union]; exact Set.union_subset Set.subset_union_right hbaseE
  have hbaseDB : base D ⊆ base B := by
    rw [base_union]; exact Set.union_subset hCB.1 (base_mono hEB)
  have hanti : ∀ s ∈ D, ∀ t ∈ D, IsInit s ↑t → s = t := by
    rintro s (hs | hs) t (ht | ht) hst
    · exact hC.eq_of_isInit hs ht hst
    · obtain ⟨u, hu, hus⟩ := hCB.2 s hs
      have := hB.eq_of_isInit hu (hEB ht) (hus.trans hst)
      rw [this] at hus
      exact hst.antisymm hus
    · exact absurd (hst.1.trans (subset_base ht)) hs.2.2
    · exact hB.eq_of_isInit (hEB hs) (hEB ht) hst
  have hDblock : IsBlock D := by
    refine ⟨hC.infinite.mono (base_mono Set.subset_union_left), ?_⟩
    intro X hX hXinf
    obtain ⟨t, ⟨htB, htX⟩, -⟩ := hB.exists_unique X (hX.trans hbaseDB) hXinf
    have hex : ∃ s ∈ D, IsInit s X := by
      by_cases htC : (↑t : Set ℕ) ⊆ base C
      · by_cases htC' : t ∈ C
        · exact ⟨t, Or.inl htC', htX⟩
        · have htne : t.Nonempty := hB.nonempty_of_mem htB
          have hnt : n ≤ t.max' htne := hn _ ⟨t, htB, htC, htC', htne, rfl⟩
          have hXC : X ⊆ base C := by
            intro x hx
            by_cases hxt : x ≤ t.max' htne
            · exact htC (htX.mem_of_le_max' htne hx hxt)
            · rcases hbaseD (hX hx) with h | h
              · exact absurd (le_trans (Set.mem_Iic.1 h) hnt) hxt
              · exact h
          obtain ⟨s, ⟨hs, hsX⟩, -⟩ := hC.exists_unique X hXC hXinf
          exact ⟨s, Or.inl hs, hsX⟩
      · exact ⟨t, Or.inr ⟨htB, htX.1.trans (hX.trans hbaseD), htC⟩, htX⟩
    obtain ⟨s, hs, hsX⟩ := hex
    refine ⟨s, ⟨hs, hsX⟩, fun s' hs' ↦ ?_⟩
    rcases hsX.total hs'.2 with h | h
    · exact (hanti s hs s' hs'.1 h).symm
    · exact hanti s' hs'.1 s hs h
  have hM : Mset D B = Mset C B := by
    ext k
    constructor
    · rintro ⟨t, htB, htD, htD', hne', rfl⟩
      have htC : (↑t : Set ℕ) ⊆ base C := by
        by_contra h
        exact htD' (Or.inr ⟨htB, htD.trans hbaseD, h⟩)
      exact ⟨t, htB, htC, fun h ↦ htD' (Or.inl h), hne', rfl⟩
    · rintro ⟨t, htB, htC, htC', hne', rfl⟩
      refine ⟨t, htB, htC.trans (base_mono Set.subset_union_left), ?_, hne', rfl⟩
      rintro (h | h)
      · exact htC' h
      · exact h.2.2 htC
  refine ⟨hDblock, ⟨base_mono Set.subset_union_left, fun t ht ↦ ⟨t, Or.inl ht, isInit_refl t⟩⟩,
    ⟨hbaseDB, ?_⟩, fun h ↦ hne (Set.subset_union_left.trans h), by rw [hM]⟩
  rintro t (ht | ht)
  · exact hCB.2 t ht
  · exact ⟨t, hEB ht, isInit_refl t⟩

/-! ### Arrays: transitivity and the extension step -/

section Arrays

variable {B C D : Set (Finset ℕ)} {f g h : Finset ℕ → α}

private theorem BlockLe.trans (h1 : BlockLe B C) (h2 : BlockLe C D) : BlockLe B D :=
  ⟨h1.1.trans h2.1, fun t ht ↦ by
    obtain ⟨s, hs, hst⟩ := h1.2 t ht
    obtain ⟨u, hu, hus⟩ := h2.2 s hs
    exact ⟨u, hu, hus.trans hst⟩⟩

private theorem ArrLe.refl (hB : IsBlock B) (f : Finset ℕ → α) : ArrLe lt' B f B f :=
  ⟨⟨subset_rfl, fun t ht ↦ ⟨t, ht, isInit_refl t⟩⟩, fun _ _ ↦ rfl,
    fun _ hs _ ht hst ↦ absurd (hB.eq_of_isInit hs ht hst.1) hst.2⟩

private theorem ArrLe.trans (h1 : ArrLe lt' B f C g) (htr : ∀ a b c, lt' a b → lt' b c → lt' a c)
    (hD : IsBlock D) (h2 : ArrLe lt' C g D h) : ArrLe lt' B f D h := by
  refine ⟨h1.1.trans h2.1, ?_, ?_⟩
  · rintro t ⟨htB, htD⟩
    obtain ⟨s, hs, hst⟩ := h1.1.2 t htB
    obtain ⟨u, hu, hus⟩ := h2.1.2 s hs
    have hut := hD.eq_of_isInit hu htD (hus.trans hst)
    rw [hut] at hus
    have hst' := hst.antisymm hus
    rw [hst'] at hs
    rw [h1.2.1 t ⟨htB, hs⟩, h2.2.1 t ⟨hs, htD⟩]
  · intro s hsD t htB hst
    obtain ⟨c, hc, hct⟩ := h1.1.2 t htB
    obtain ⟨d, hd, hdc⟩ := h2.1.2 c hc
    have hds : d = s := hD.eq_of_isInit_same hd hsD (hdc.trans hct) hst.1
    rw [hds] at hdc
    by_cases hct' : c = t
    · subst hct'
      rw [h1.2.1 c ⟨htB, hc⟩]
      exact h2.2.2 s hsD c hc ⟨hdc, hst.2⟩
    · have h1' := h1.2.2 c hc t htB ⟨hct, hct'⟩
      by_cases hsc : s = c
      · subst hsc
        rw [← h2.2.1 s ⟨hc, hsD⟩]
        exact h1'
      · exact htr _ _ _ h1' (h2.2.2 s hsD c hc ⟨hdc, hsc⟩)

private theorem not_subset_of_blockLe (hD : IsBlock D) (h1 : BlockLe B C) (hne : ¬ B ⊆ C)
    (h2 : BlockLe C D) : ¬ B ⊆ D := by
  intro hBD
  obtain ⟨t, htB, htC⟩ := Set.not_subset.mp hne
  obtain ⟨c, hc, hct⟩ := h1.2 t htB
  obtain ⟨d, hd, hdc⟩ := h2.2 c hc
  have hdt := hD.eq_of_isInit hd (hBD htB) (hdc.trans hct)
  rw [hdt] at hdc
  rw [hct.antisymm hdc] at hc
  exact htC hc

private theorem ArrLt.trans_le (h1 : ArrLt lt' B f C g) (htr : ∀ a b c, lt' a b → lt' b c → lt' a c)
    (hD : IsBlock D) (h2 : ArrLe lt' C g D h) : ArrLt lt' B f D h :=
  ⟨h1.1.trans htr hD h2, not_subset_of_blockLe hD h1.1.1 h1.2 h2.1⟩

/-- The extension step in the proof of the minimal bad array lemma: `f_{i+1}` from `f` and `f_i`. -/
private theorem ext_spec (hR : PartialRanking r lt') (hB : IsBlock B) (hf : ArrBad r B f)
    (hC : IsBlock C) (hg : ArrBad r C g) (hlt : ArrLt lt' C g B f) {m : ℕ}
    (hm : sInf (Mset C B) = m) (h : Finset ℕ → α) (hhC : ∀ t ∈ C, h t = g t)
    (hhE : ∀ t, t ∉ C → h t = f t) :
    IsBlock (C ∪ E C B m) ∧ ArrBad r (C ∪ E C B m) h ∧ ArrLt lt' (C ∪ E C B m) h B f ∧
      sInf (Mset (C ∪ E C B m) B) = m ∧ ∀ n ∈ base B, n ≤ m → n ∈ base (C ∪ E C B m) := by
  have hmM : ∀ k ∈ Mset C B, m ≤ k := fun k hk ↦ hm ▸ Nat.sInf_le hk
  obtain ⟨hD, -, hDB, hDne, hMeq⟩ := block_extension hB hC hlt.1.1 hlt.2 m hmM
  have memE : ∀ t ∈ C ∪ E C B m, t ∉ C → t ∈ E C B m := fun t ht htC ↦ ht.resolve_left htC
  refine ⟨hD, ?_, ⟨⟨hDB, ?_, ?_⟩, hDne⟩, hMeq.trans hm, ?_⟩
  · intro s hs t ht hst hr
    by_cases hsC : s ∈ C <;> by_cases htC : t ∈ C
    · rw [hhC s hsC, hhC t htC] at hr
      exact hg s hsC t htC hst hr
    · have htE := memE t ht htC
      rw [hhC s hsC, hhE t htC] at hr
      by_cases hsB : s ∈ B
      · rw [hlt.1.2.1 s ⟨hsC, hsB⟩] at hr
        exact hf s hsB t htE.1 hst hr
      · obtain ⟨s', hs'B, hs's⟩ := hlt.1.1.2 s hsC
        have hs'ne := hB.nonempty_of_mem hs'B
        have hsne := hC.nonempty_of_mem hsC
        have hs'C : s' ∉ C := by
          intro hs'C
          rw [hC.eq_of_isInit hs'C hsC hs's] at hs'B
          exact hsB hs'B
        have hm' : m ≤ s'.max' hs'ne :=
          hmM _ ⟨s', hs'B, hs's.1.trans (subset_base hsC), hs'C, hs'ne, rfl⟩
        have hs's' : s'.max' hs'ne ≤ s.max' hsne :=
          Finset.max'_le _ _ _ (fun y hy ↦ Finset.le_max' _ _ (hs's.1 hy))
        obtain ⟨X, -, hsX, htX⟩ := hst
        apply htE.2.2
        intro x hx
        have hxX : x ∈ X := Set.sdiff_subset (htX.1 hx)
        by_cases hxs : x ≤ s.max' hsne
        · exact subset_base hsC (hsX.mem_of_le_max' hsne hxX hxs)
        · rcases htE.2.1 hx with h' | h'
          · exact absurd ((Set.mem_Iic.1 h').trans (hm'.trans hs's')) hxs
          · exact h'
    · have hsE := memE s hs hsC
      rw [hhE s hsC, hhC t htC] at hr
      obtain ⟨t', ht'B, ht't⟩ := hlt.1.1.2 t htC
      obtain ⟨X, hXinf, hsX, htX⟩ := hst
      have hst' : Lhd s t' := ⟨X, hXinf, hsX, ht't.trans htX⟩
      by_cases htt : t' = t
      · rw [htt] at ht'B hst'
        rw [hlt.1.2.1 t ⟨htC, ht'B⟩] at hr
        exact hf s hsE.1 t ht'B hst' hr
      · exact hf s hsE.1 t' ht'B hst'
          (hR.compat _ _ _ hr (hlt.1.2.2 t' ht'B t htC ⟨ht't, htt⟩))
    · rw [hhE s hsC, hhE t htC] at hr
      exact hf s (memE s hs hsC).1 t (memE t ht htC).1 hst hr
  · rintro t ⟨-, htB⟩
    by_cases htC : t ∈ C
    · rw [hhC t htC]; exact hlt.1.2.1 t ⟨htC, htB⟩
    · exact hhE t htC
  · intro s hs t ht hst
    by_cases htC : t ∈ C
    · rw [hhC t htC]; exact hlt.1.2.2 s hs t htC hst
    · exact absurd (hB.eq_of_isInit hs (memE t ht htC).1 hst.1) hst.2
  · intro n hnB hnm
    by_cases hnC : n ∈ base C
    · exact base_mono Set.subset_union_left hnC
    · have hXB : insert n (base C \ Set.Iic n) ⊆ base B :=
        Set.insert_subset hnB (Set.sdiff_subset.trans hlt.1.1.1)
      have hXinf : (insert n (base C \ Set.Iic n)).Infinite :=
        (hC.infinite.sdiff (Set.finite_Iic n)).mono (Set.subset_insert _ _)
      obtain ⟨t, ⟨htB, htX⟩, -⟩ := hB.exists_unique _ hXB hXinf
      obtain ⟨y, hy⟩ := hB.nonempty_of_mem htB
      have hnt : n ∈ t := by
        rcases htX.1 hy with h' | h'
        · rw [← h']; exact hy
        · exact htX.2 n (Set.mem_insert _ _) y hy (not_le.mp (show ¬ y ≤ n from h'.2))
      have htE : t ∈ E C B m := by
        refine ⟨htB, ?_, fun h' ↦ hnC (h' hnt)⟩
        intro x hx
        rcases htX.1 hx with h' | h'
        · left; rw [h']; exact hnm
        · right; exact h'.1
      exact subset_base (Or.inr htE) hnt

end Arrays

section Step

variable (r lt')

/-- Bad arrays strictly below `f` (in the sense of `ArrLt`). -/
private def Cand (B : Set (Finset ℕ)) (f : Finset ℕ → α) : Set (Set (Finset ℕ) × (Finset ℕ → α)) :=
  {p | IsBlock p.1 ∧ ArrBad r p.1 p.2 ∧ ArrLt lt' p.1 p.2 B f}

/-- The least value of `m(C, B)` over the candidates. -/
private noncomputable def mval (B : Set (Finset ℕ)) (f : Finset ℕ → α) : ℕ :=
  sInf ((fun p : Set (Finset ℕ) × (Finset ℕ → α) ↦ sInf (Mset p.1 B)) '' Cand r lt' B f)

open Classical in
/-- One step of the construction in the minimal bad array lemma. -/
private noncomputable def step (p : Set (Finset ℕ) × (Finset ℕ → α)) :
    Set (Finset ℕ) × (Finset ℕ → α) :=
  if h : ∃ q ∈ Cand r lt' p.1 p.2, sInf (Mset q.1 p.1) = mval r lt' p.1 p.2 then
    (h.choose.1 ∪ E h.choose.1 p.1 (mval r lt' p.1 p.2),
      fun t ↦ if t ∈ h.choose.1 then h.choose.2 t else p.2 t)
  else p

private theorem mval_le {B : Set (Finset ℕ)} {f : Finset ℕ → α} {C : Set (Finset ℕ)}
    {g : Finset ℕ → α} (h : (C, g) ∈ Cand r lt' B f) : mval r lt' B f ≤ sInf (Mset C B) :=
  Nat.sInf_le ⟨(C, g), h, rfl⟩

private theorem step_spec (hR : PartialRanking r lt') (p : Set (Finset ℕ) × (Finset ℕ → α))
    (hB : IsBlock p.1) (hf : ArrBad r p.1 p.2) (hne : (Cand r lt' p.1 p.2).Nonempty) :
    IsBlock (step r lt' p).1 ∧ ArrBad r (step r lt' p).1 (step r lt' p).2 ∧
      ArrLt lt' (step r lt' p).1 (step r lt' p).2 p.1 p.2 ∧
      sInf (Mset (step r lt' p).1 p.1) = mval r lt' p.1 p.2 ∧
      ∀ n ∈ base p.1, n ≤ mval r lt' p.1 p.2 → n ∈ base (step r lt' p).1 := by
  have hex : ∃ q ∈ Cand r lt' p.1 p.2, sInf (Mset q.1 p.1) = mval r lt' p.1 p.2 := by
    obtain ⟨q, hq, hqeq⟩ := Nat.sInf_mem
      (hne.image (fun q : Set (Finset ℕ) × (Finset ℕ → α) ↦ sInf (Mset q.1 p.1)))
    exact ⟨q, hq, hqeq⟩
  obtain ⟨hq, hqm⟩ := hex.choose_spec
  unfold step
  rw [dite_eq_left hex]
  exact ext_spec hR hB hf hq.1 hq.2.1 hq.2.2 hqm _ (fun t ht ↦ ite_eq_left ht)
    (fun t ht ↦ ite_eq_right ht)

end Step

/-- The fusion (limit) part of the minimal bad array lemma. -/
private theorem limit_lemma (hR : PartialRanking r lt') (Bs : ℕ → Set (Finset ℕ))
    (Fs : ℕ → Finset ℕ → α) (hB : ∀ i, IsBlock (Bs i)) (hF : ∀ i, ArrBad r (Bs i) (Fs i))
    (hlt : ∀ i, ArrLt lt' (Bs (i + 1)) (Fs (i + 1)) (Bs i) (Fs i))
    (hi : ∀ i, ∀ n ∈ base (Bs i), n ≤ sInf (Mset (Bs (i + 1)) (Bs i)) → n ∈ base (Bs (i + 1)))
    (hii : ∀ i C g, IsBlock C → ArrBad r C g → ArrLt lt' C g (Bs i) (Fs i) →
      sInf (Mset (Bs (i + 1)) (Bs i)) ≤ sInf (Mset C (Bs i))) :
    ∃ C g, IsBlock C ∧ ArrBad r C g ∧ (∀ i, ArrLe lt' C g (Bs i) (Fs i)) ∧
      ∀ D h, IsBlock D → ArrBad r D h → ¬ ArrLt lt' D h C g := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ i, p i = sInf (Mset (Bs (i + 1)) (Bs i)) := ⟨_, fun _ ↦ rfl⟩
  simp only [← hp] at hi hii
  have hle : ∀ i j, i ≤ j → ArrLe lt' (Bs j) (Fs j) (Bs i) (Fs i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ArrLe.refl (hB i) _
    | succ j hij ih => exact (hlt j).1.trans hR.trans (hB i) ih
  have hlt' : ∀ i j, i < j → ArrLt lt' (Bs j) (Fs j) (Bs i) (Fs i) := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (hlt k).trans_le hR.trans (hB i) (hle i k (by omega))
  have hMne : ∀ i, (Mset (Bs (i + 1)) (Bs i)).Nonempty :=
    fun i ↦ Mset_nonempty (hB i) (hB (i + 1)) (hlt i).1.1 (hlt i).2
  have hw : ∀ i, ∃ t, t ∈ Bs i ∧ (↑t : Set ℕ) ⊆ base (Bs (i + 1)) ∧ t ∉ Bs (i + 1) ∧
      ∃ h : t.Nonempty, t.max' h = p i := fun i ↦ by rw [hp]; exact Nat.sInf_mem (hMne i)
  choose wt hwB hwsub hwnot hwne hwmax using hw
  -- `p` is monotone
  have hmono1 : ∀ i, p i ≤ p (i + 1) := by
    intro i
    obtain ⟨t, htB, hts⟩ := (hlt i).1.1.2 (wt (i + 1)) (hwB (i + 1))
    rw [← hwmax (i + 1)]
    by_cases hts' : t = wt (i + 1)
    · rw [hts'] at htB
      have h1 := hii i _ _ (hB (i + 1 + 1)) (hF (i + 1 + 1)) (hlt' i (i + 1 + 1) (by omega))
      have h2 : sInf (Mset (Bs (i + 1 + 1)) (Bs i)) ≤ (wt (i + 1)).max' (hwne (i + 1)) :=
        Nat.sInf_le ⟨_, htB, hwsub (i + 1), hwnot (i + 1), hwne (i + 1), rfl⟩
      exact h1.trans h2
    · have htne := (hB i).nonempty_of_mem htB
      have htnot : t ∉ Bs (i + 1) := fun h ↦ hts' ((hB (i + 1)).eq_of_isInit h (hwB (i + 1)) hts)
      have h2 : p i ≤ t.max' htne := by
        rw [hp]
        exact Nat.sInf_le ⟨t, htB, hts.1.trans (subset_base (hwB (i + 1))), htnot, htne, rfl⟩
      exact h2.trans (Finset.max'_le _ _ _ (fun y hy ↦ Finset.le_max' _ _ (hts.1 hy)))
  have hmono : Monotone p := monotone_nat_of_le_succ hmono1
  -- the witnesses are pairwise distinct
  have hinj : ∀ i j, i < j → wt i ≠ wt j := by
    intro i j hij heq
    obtain ⟨u, hu, hcmp⟩ := (hB (i + 1)).exists_comparable (hwsub i)
    rcases hcmp with h | h
    · have hwj : wt i ∈ Bs j := heq ▸ hwB j
      obtain ⟨s', hs', hs't⟩ := (hle (i + 1) j (by omega)).1.2 (wt i) hwj
      have := (hB (i + 1)).eq_of_isInit hs' hu (hs't.trans h)
      rw [this] at hs't
      exact hwnot i (h.antisymm hs't ▸ hu)
    · obtain ⟨v, hv, hvu⟩ := (hlt i).1.1.2 u hu
      have := (hB i).eq_of_isInit hv (hwB i) (hvu.trans h)
      rw [this] at hvu
      exact hwnot i (hvu.antisymm h ▸ hu)
  have hfib : ∀ n, {i | p i = n}.Finite := by
    intro n
    apply Set.Finite.of_finite_image (f := wt)
    · apply (Finset.range (n + 1)).powerset.finite_toSet.subset
      rintro _ ⟨i, hi', rfl⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro y hy
      rw [Finset.mem_range, Nat.lt_succ_iff, ← show p i = n from hi', ← hwmax i]
      exact Finset.le_max' _ _ hy
    · intro i _ j _ hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hinj i j h)
      · exact h
      · exact absurd hij.symm (hinj j i h)
  have hHinf : (Set.range p).Infinite := by
    intro hfin
    apply Set.infinite_univ (α := ℕ)
    have : (Set.univ : Set ℕ) = ⋃ n ∈ Set.range p, {i | p i = n} := by
      ext i; simp
    rw [this]
    exact hfin.biUnion (fun n _ ↦ hfib n)
  have hunb : ∀ k, ∃ i, k < p i := by
    intro k
    obtain ⟨_, ⟨i, rfl⟩, hi'⟩ := hHinf.exists_gt k
    exact ⟨i, hi'⟩
  have hpb : ∀ j, p j ∈ base (Bs j) := fun j ↦
    subset_base (hwB j) (by rw [← hwmax j]; exact Finset.max'_mem _ _)
  have hHB : ∀ i, Set.range p ⊆ base (Bs i) := by
    rintro i _ ⟨j, rfl⟩
    rcases le_or_gt j i with hji | hij
    · induction i, hji using Nat.le_induction with
      | base => exact hpb j
      | succ i hji ih => exact hi i _ ih (hmono hji)
    · exact (hle i j hij.le).1.1 (hpb j)
  -- stabilization of initial segments
  have hstab : ∀ X ⊆ Set.range p, X.Infinite → ∃ t k, ∀ j, k ≤ j → t ∈ Bs j ∧ IsInit t X := by
    intro X hX hXinf
    have hs : ∀ i, ∃ s, s ∈ Bs i ∧ IsInit s X :=
      fun i ↦ ((hB i).exists_unique X (hX.trans (hHB i)) hXinf).exists
    choose s hsB hsX using hs
    have hsucc : ∀ i, IsInit (s i) ↑(s (i + 1)) := by
      intro i
      obtain ⟨u, hu, hus⟩ := (hlt i).1.1.2 (s (i + 1)) (hsB (i + 1))
      rw [← (hB i).eq_of_isInit_same hu (hsB i) (hus.trans (hsX (i + 1))) (hsX i)]
      exact hus
    obtain ⟨_, ⟨k, rfl⟩, hmin⟩ :=
      hR.wf.has_min (Set.range fun i ↦ Fs i (s i)) ⟨_, 0, rfl⟩
    have hconst : ∀ j, k ≤ j → Fs j (s j) = Fs k (s k) ∧ s j = s k := by
      intro j hkj
      induction j, hkj using Nat.le_induction with
      | base => exact ⟨rfl, rfl⟩
      | succ j hkj ih =>
        by_cases he : s j = s (j + 1)
        · refine ⟨?_, he.symm.trans ih.2⟩
          rw [← ih.1, ← he]
          exact (hlt j).1.2.1 (s j) ⟨by rw [he]; exact hsB (j + 1), hsB j⟩
        · have hlt2 := (hlt j).1.2.2 (s j) (hsB j) (s (j + 1)) (hsB (j + 1)) ⟨hsucc j, he⟩
          rw [ih.1] at hlt2
          exact absurd hlt2 (hmin _ ⟨j + 1, rfl⟩)
    refine ⟨s k, k, fun j hj ↦ ?_⟩
    rw [← (hconst j hj).2]
    exact ⟨hsB j, hsX j⟩
  -- the limit block
  set C : Set (Finset ℕ) := {t | (↑t : Set ℕ) ⊆ Set.range p ∧ ∃ i, ∀ j, i ≤ j → t ∈ Bs j}
    with hCdef
  have hCuniq : ∀ s ∈ C, ∀ t ∈ C, ∀ X : Set ℕ, IsInit s X → IsInit t X → s = t := by
    rintro s ⟨-, i, hi'⟩ t ⟨-, i', hi''⟩ X hsX htX
    exact (hB (max i i')).eq_of_isInit_same (hi' _ (le_max_left _ _)) (hi'' _ (le_max_right _ _))
      hsX htX
  have hbaseC : base C = Set.range p := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_base.1 hx
      exact ht.1 hxt
    · intro x hx
      have hXinf : {y ∈ Set.range p | x ≤ y}.Infinite := by
        have : {y ∈ Set.range p | x ≤ y} = Set.range p \ Set.Iio x := by
          ext y; simp [not_lt]
        rw [this]
        exact hHinf.sdiff (Set.finite_Iio x)
      obtain ⟨t, k, ht⟩ := hstab {y ∈ Set.range p | x ≤ y} (fun y hy ↦ hy.1) hXinf
      obtain ⟨htB, htX⟩ := ht k le_rfl
      obtain ⟨y, hy⟩ := (hB k).nonempty_of_mem htB
      have hxt : x ∈ t := by
        have hyX := htX.1 hy
        rcases hyX.2.lt_or_eq with h | h
        · exact htX.2 x ⟨hx, le_rfl⟩ y hy h
        · rw [h]; exact hy
      exact mem_base.2 ⟨t, ⟨htX.1.trans (fun y hy ↦ hy.1), k, fun j hj ↦ (ht j hj).1⟩, hxt⟩
  have hCblock : IsBlock C := by
    refine ⟨by rw [hbaseC]; exact hHinf, fun X hX hXinf ↦ ?_⟩
    rw [hbaseC] at hX
    obtain ⟨t, k, ht⟩ := hstab X hX hXinf
    have htC : t ∈ C := ⟨(ht k le_rfl).2.1.trans hX, k, fun j hj ↦ (ht j hj).1⟩
    exact ⟨t, ⟨htC, (ht k le_rfl).2⟩, fun s hs ↦ hCuniq s hs.1 t htC X hs.2 (ht k le_rfl).2⟩
  -- the limit array
  have hstable : ∀ t i, (∀ j, i ≤ j → t ∈ Bs j) → ∀ j, i ≤ j → Fs j t = Fs i t :=
    fun t i ht j hij ↦ (hle i j hij).2.1 t ⟨ht j hij, ht i le_rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Finset ℕ → α,
      ∀ t i, (∀ j, i ≤ j → t ∈ Bs j) → ∀ j, i ≤ j → g t = Fs j t := by
    classical
    refine ⟨fun t ↦ if h : ∃ i, ∀ j, i ≤ j → t ∈ Bs j then Fs h.choose t else Fs 0 t, ?_⟩
    intro t i ht j hij
    have hex : ∃ i, ∀ j, i ≤ j → t ∈ Bs j := ⟨i, ht⟩
    dsimp only
    rw [dite_eq_left hex,
      ← hstable t hex.choose hex.choose_spec (max hex.choose j) (le_max_left _ _),
      hstable t i ht (max hex.choose j) (le_max_of_le_right hij), hstable t i ht j hij]
  have hgbad : ArrBad r C g := by
    rintro s ⟨-, i, hi'⟩ t ⟨-, i', hi''⟩ hst hr
    rw [hg s i hi' (max i i') (le_max_left _ _), hg t i' hi'' (max i i') (le_max_right _ _)] at hr
    exact hF _ s (hi' _ (le_max_left _ _)) t (hi'' _ (le_max_right _ _)) hst hr
  have hgle : ∀ i, ArrLe lt' C g (Bs i) (Fs i) := by
    intro i
    refine ⟨⟨by rw [hbaseC]; exact hHB i, ?_⟩, ?_, ?_⟩
    · rintro t ⟨-, k, hk⟩
      exact (hle i (max i k) (le_max_left _ _)).1.2 t (hk _ (le_max_right _ _))
    · rintro t ⟨⟨-, k, hk⟩, htB⟩
      rw [hg t k hk (max i k) (le_max_right _ _)]
      exact (hle i (max i k) (le_max_left _ _)).2.1 t ⟨hk _ (le_max_right _ _), htB⟩
    · rintro s hs t ⟨-, k, hk⟩ hst
      rw [hg t k hk (max i k) (le_max_right _ _)]
      exact (hle i (max i k) (le_max_left _ _)).2.2 s hs t (hk _ (le_max_right _ _)) hst
  refine ⟨C, g, hCblock, hgbad, hgle, ?_⟩
  intro D h hD hh hDC
  obtain ⟨_, t, htC, htD, htD', htne, -⟩ := Mset_nonempty hCblock hD hDC.1.1 hDC.2
  obtain ⟨-, k, hk⟩ := htC
  obtain ⟨i, hi'⟩ := hunb (t.max' htne)
  have hj := hii (max k i) D h hD hh (hDC.trans_le hR.trans (hB _) (hgle _))
  have h2 : sInf (Mset D (Bs (max k i))) ≤ t.max' htne :=
    Nat.sInf_le ⟨t, hk _ (le_max_left _ _), htD, htD', htne, rfl⟩
  have h3 : p i ≤ p (max k i) := hmono (le_max_right _ _)
  omega

/-- Laver's minimal bad array lemma on blocks: every bad array lies above a minimal bad
array. -/
theorem laver_minimal_bad {B₀ : Set (Finset ℕ)} {f₀ : Finset ℕ → α}
    (hR : PartialRanking r lt') (hB₀ : IsBlock B₀) (hf₀ : ArrBad r B₀ f₀) :
    ∃ B f, IsBlock B ∧ ArrBad r B f ∧ ArrLe lt' B f B₀ f₀ ∧
      ∀ C g, IsBlock C → ArrBad r C g → ¬ ArrLt lt' C g B f := by
  by_contra hcon
  have H : ∀ p : Set (Finset ℕ) × (Finset ℕ → α), IsBlock p.1 → ArrBad r p.1 p.2 →
      ArrLe lt' p.1 p.2 B₀ f₀ → (Cand r lt' p.1 p.2).Nonempty := by
    intro p hB hf hle
    by_contra hemp
    exact hcon ⟨p.1, p.2, hB, hf, hle, fun C g hC hg hlt ↦ hemp ⟨(C, g), hC, hg, hlt⟩⟩
  set sq : ℕ → Set (Finset ℕ) × (Finset ℕ → α) := fun i ↦ (step r lt')^[i] (B₀, f₀) with hsq
  have hsucc : ∀ i, sq (i + 1) = step r lt' (sq i) := fun i ↦ Function.iterate_succ_apply' _ _ _
  have hinv : ∀ i, IsBlock (sq i).1 ∧ ArrBad r (sq i).1 (sq i).2 ∧
      ArrLe lt' (sq i).1 (sq i).2 B₀ f₀ := by
    intro i
    induction i with
    | zero => exact ⟨hB₀, hf₀, ArrLe.refl hB₀ f₀⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3, -⟩ := step_spec r lt' hR (sq i) ih.1 ih.2.1 (H _ ih.1 ih.2.1 ih.2.2)
      rw [hsucc]
      exact ⟨h1, h2, h3.1.trans hR.trans hB₀ ih.2.2⟩
  have hspec : ∀ i, IsBlock (sq (i + 1)).1 ∧ ArrBad r (sq (i + 1)).1 (sq (i + 1)).2 ∧
      ArrLt lt' (sq (i + 1)).1 (sq (i + 1)).2 (sq i).1 (sq i).2 ∧
      sInf (Mset (sq (i + 1)).1 (sq i).1) = mval r lt' (sq i).1 (sq i).2 ∧
      ∀ n ∈ base (sq i).1, n ≤ mval r lt' (sq i).1 (sq i).2 → n ∈ base (sq (i + 1)).1 := by
    intro i
    rw [hsucc]
    exact step_spec r lt' hR (sq i) (hinv i).1 (hinv i).2.1
      (H _ (hinv i).1 (hinv i).2.1 (hinv i).2.2)
  obtain ⟨C, g, hC, hg, hle, hmin⟩ := limit_lemma hR (fun i ↦ (sq i).1) (fun i ↦ (sq i).2)
    (fun i ↦ (hinv i).1) (fun i ↦ (hinv i).2.1) (fun i ↦ (hspec i).2.2.1)
    (fun i n hn hle ↦ (hspec i).2.2.2.2 n hn (by rw [← (hspec i).2.2.2.1]; exact hle))
    (fun i C g hC hg hlt ↦ by
      rw [(hspec i).2.2.2.1]; exact mval_le r lt' ⟨hC, hg, hlt⟩)
  exact hcon ⟨C, g, hC, hg, hle 0, hmin⟩

/-! ### Transport of blocks along an `InfSeq` (for Prop. 3.2) -/

section Transport

/-- The first `n` elements of `Z`. -/
private def pre (Z : InfSeq) (n : ℕ) : Finset ℕ := (Finset.range n).map Z.toEmbedding

private theorem card_pre (Z : InfSeq) (n : ℕ) : (pre Z n).card = n := by simp [pre]

private theorem mem_pre {Z : InfSeq} {n x : ℕ} : x ∈ pre Z n ↔ ∃ i < n, Z i = x := by simp [pre]

private theorem isInit_pre (Z : InfSeq) (n : ℕ) : IsInit (pre Z n) (Set.range Z) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_pre.1 hx
    exact ⟨i, rfl⟩
  · rintro _ ⟨j, rfl⟩ y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_pre.1 hy
    exact mem_pre.2 ⟨j, lt_trans (Z.lt_iff_lt.1 hxy) hi, rfl⟩

private theorem pre_congr {Z Z' : InfSeq} {n : ℕ} (h : ∀ i < n, Z' i = Z i) :
    pre Z' n = pre Z n := by
  ext x
  simp only [mem_pre]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (h i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, h i hi⟩

variable (φ : InfSeq)

/-- Image of a finite set under `φ`. -/
private def finMap (s : Finset ℕ) : Finset ℕ := s.map φ.toEmbedding

private theorem finMap_injective : Function.Injective (finMap φ) := Finset.map_injective _

private theorem mem_finMap {s : Finset ℕ} {x : ℕ} : x ∈ finMap φ s ↔ ∃ y ∈ s, φ y = x := by
  simp [finMap]

private theorem isInit_finMap_iff {s : Finset ℕ} {X : Set ℕ} :
    IsInit (finMap φ s) (φ '' X) ↔ IsInit s X := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · obtain ⟨x', hx', hxx⟩ := h1 ((mem_finMap φ).2 ⟨x, hx, rfl⟩)
      rw [φ.injective hxx] at hx'
      exact hx'
    · have := h2 (φ x) ⟨x, hx, rfl⟩ (φ y) ((mem_finMap φ).2 ⟨y, hy, rfl⟩) (φ.lt_iff_lt.2 hxy)
      obtain ⟨x', hx', hxx⟩ := (mem_finMap φ).1 this
      rw [← φ.injective hxx]
      exact hx'
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨x', hx', rfl⟩ := (mem_finMap φ).1 hx
      exact ⟨x', h1 hx', rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ hy hxy
      obtain ⟨y, hy', rfl⟩ := (mem_finMap φ).1 hy
      exact (mem_finMap φ).2 ⟨x, h2 x hx y hy' (φ.lt_iff_lt.1 hxy), rfl⟩

private theorem sInf_image_eq (X : Set ℕ) (hX : X.Nonempty) : sInf (φ '' X) = φ (sInf X) := by
  apply le_antisymm (Nat.sInf_le (Set.mem_image_of_mem φ (Nat.sInf_mem hX)))
  apply le_csInf (hX.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact φ.le_iff_le.2 (Nat.sInf_le hx)

private theorem drop_image (X : Set ℕ) (hX : X.Nonempty) : drop (φ '' X) = φ '' drop X := by
  unfold drop
  rw [sInf_image_eq φ X hX, Set.image_sdiff φ.injective, Set.image_singleton]

private theorem range_trans_eq (Z : InfSeq) : Set.range (Z.trans φ) = φ '' Set.range Z := by
  rw [← Set.range_comp]
  rfl

private theorem lhd_within {s t : Finset ℕ} (hst : Lhd s t) (hs : s.Nonempty) {S : Set ℕ}
    (hS : S.Infinite) (hsS : (↑s : Set ℕ) ⊆ S) (htS : (↑t : Set ℕ) ⊆ S) :
    ∃ X ⊆ S, X.Infinite ∧ IsInit s X ∧ IsInit t (drop X) := by
  obtain ⟨X₀, -, hsX₀, htX₀⟩ := hst
  have hle : ∀ y ∈ s ∪ t, y ≤ (s ∪ t).sup id := fun y hy ↦ Finset.le_sup (f := id) hy
  have huX₀ : ∀ x ∈ s ∪ t, x ∈ X₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hsX₀.1 hx
    · exact Set.sdiff_subset (htX₀.1 hx)
  have hamem : s.min' hs ∈ s := s.min'_mem hs
  have haX₀ : ∀ x ∈ X₀, s.min' hs ≤ x := fun x hx ↦ by
    by_contra h
    rw [not_le] at h
    exact absurd (Finset.min'_le s x (hsX₀.2 x hx _ hamem h)) (not_le.2 h)
  let X : Set ℕ := {x | x ∈ s ∪ t} ∪ {x ∈ S | (s ∪ t).sup id < x}
  have haX : ∀ x ∈ X, s.min' hs ≤ x := by
    rintro x (hx | hx)
    · exact haX₀ x (huX₀ x hx)
    · exact le_trans (hle _ (Finset.mem_union_left _ hamem)) hx.2.le
  have haXm : s.min' hs ∈ X := Or.inl (Finset.mem_union_left _ hamem)
  have hInfX₀ : sInf X₀ = s.min' hs :=
    le_antisymm (Nat.sInf_le (hsX₀.1 hamem)) (le_csInf ⟨_, hsX₀.1 hamem⟩ haX₀)
  have hInfX : sInf X = s.min' hs := le_antisymm (Nat.sInf_le haXm) (le_csInf ⟨_, haXm⟩ haX)
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hsS hx
      · exact htS hx
    · exact hx.1
  · apply Set.Infinite.mono Set.subset_union_right
    have : {x ∈ S | (s ∪ t).sup id < x} = S \ Set.Iic ((s ∪ t).sup id) := by
      ext x; simp [not_le]
    rw [this]
    exact hS.sdiff (Set.finite_Iic _)
  · refine ⟨fun x hx ↦ Or.inl (Finset.mem_union_left _ hx), ?_⟩
    rintro x (hx | hx) y hy hxy
    · exact hsX₀.2 x (huX₀ x hx) y hy hxy
    · exact absurd (lt_of_lt_of_le hxy (hle y (Finset.mem_union_left _ hy))) (not_lt.2 hx.2.le)
  · have hdrop₀ : drop X₀ = X₀ \ {s.min' hs} := by unfold drop; rw [hInfX₀]
    have hdrop : drop X = X \ {s.min' hs} := by unfold drop; rw [hInfX]
    rw [hdrop₀] at htX₀
    rw [hdrop]
    refine ⟨fun x hx ↦ ⟨Or.inl (Finset.mem_union_right _ hx), (htX₀.1 hx).2⟩, ?_⟩
    rintro x ⟨hx | hx, hxa⟩ y hy hxy
    · exact htX₀.2 x ⟨huX₀ x hx, hxa⟩ y hy hxy
    · exact absurd (lt_of_lt_of_le hxy (hle y (Finset.mem_union_right _ hy))) (not_lt.2 hx.2.le)

private theorem isBlock_finMap {C : Set (Finset ℕ)} (hC : IsBlock C) (hbase : base C = Set.univ) :
    IsBlock (finMap φ '' C) ∧ base (finMap φ '' C) = Set.range φ := by
  have hb : base (finMap φ '' C) = Set.range φ := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨s, hs, rfl⟩, hx⟩ := mem_base.1 hx
      obtain ⟨y, -, rfl⟩ := (mem_finMap φ).1 hx
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      have : y ∈ base C := hbase ▸ Set.mem_univ y
      obtain ⟨s, hs, hy⟩ := mem_base.1 this
      exact mem_base.2 ⟨_, ⟨s, hs, rfl⟩, (mem_finMap φ).2 ⟨y, hy, rfl⟩⟩
  refine ⟨⟨by rw [hb]; exact Set.infinite_range_of_injective φ.injective, ?_⟩, hb⟩
  intro X hX hXinf
  rw [hb] at hX
  have hXeq : φ '' (φ ⁻¹' X) = X := Set.image_preimage_eq_of_subset hX
  have hpinf : (φ ⁻¹' X).Infinite := by
    intro hfin
    exact hXinf (hXeq ▸ hfin.image φ)
  obtain ⟨s, ⟨hs, hsX⟩, huniq⟩ :=
    hC.exists_unique (φ ⁻¹' X) (by rw [hbase]; exact Set.subset_univ _) hpinf
  refine ⟨finMap φ s, ⟨⟨s, hs, rfl⟩, ?_⟩, ?_⟩
  · rw [← hXeq]
    exact (isInit_finMap_iff φ).2 hsX
  · rintro _ ⟨⟨s', hs', rfl⟩, hs'X⟩
    rw [← hXeq, isInit_finMap_iff] at hs'X
    rw [huniq s' ⟨hs', hs'X⟩]

private theorem arrBad_finMap {C : Set (Finset ℕ)} (hC : IsBlock C) {c : Finset ℕ → α}
    (hc : ArrBad r C c) :
    ArrBad r (finMap φ '' C) (fun t ↦ c (Function.invFun (finMap φ) t)) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst hr
  simp only [Function.leftInverse_invFun (finMap_injective φ) s,
    Function.leftInverse_invFun (finMap_injective φ) t] at hr
  have hsub : ∀ u : Finset ℕ, (↑(finMap φ u) : Set ℕ) ⊆ Set.range φ := by
    intro u x hx
    obtain ⟨y, -, rfl⟩ := (mem_finMap φ).1 hx
    exact ⟨y, rfl⟩
  have hsne : (finMap φ s).Nonempty := (hC.nonempty_of_mem hs).map
  obtain ⟨X, hXS, hXinf, hsX, htX⟩ :=
    lhd_within hst hsne (Set.infinite_range_of_injective φ.injective) (hsub s) (hsub t)
  have hXeq : φ '' (φ ⁻¹' X) = X := Set.image_preimage_eq_of_subset hXS
  have hsX' : IsInit s (φ ⁻¹' X) := by
    rw [← isInit_finMap_iff φ, hXeq]
    exact hsX
  refine hc s hs t ht ⟨φ ⁻¹' X, ?_, hsX', ?_⟩ hr
  · intro hfin
    exact hXinf (hXeq ▸ hfin.image φ)
  · have hne : (φ ⁻¹' X).Nonempty := by
      obtain ⟨y, hy⟩ := hC.nonempty_of_mem hs
      exact ⟨y, hsX'.1 hy⟩
    rw [← isInit_finMap_iff φ, ← drop_image φ _ hne, hXeq]
    exact htX

end Transport

/-- Simpson's pointwise version of the minimal bad array lemma, for locally constant maps on
`InfSeq`. Unlike `Descriptive.exists_minimal_isBadArrayOn`, no countability of `α` is
assumed. -/
theorem exists_minimal_bad (hR : PartialRanking r lt') (f : InfSeq → α) (hf : LocConst f)
    (hbad : IsBad r f) :
    ∃ g : InfSeq → α, LocConst g ∧ IsBad r g ∧
      ∀ (w : InfSeq) (h : InfSeq → α), LocConst h → (∀ X, lt' (h X) (g (X.trans w))) →
        ¬ IsBad r h := by
  obtain ⟨B₀, f₀, hB₀, hbase₀, hfg₀⟩ := exists_block_of_locConst f hf
  have hf₀ := arrBad_of_isBad hbad hfg₀
  obtain ⟨B, F, hB, hF, -, hmin⟩ := laver_minimal_bad hR hB₀ hf₀
  obtain ⟨v, hv⟩ := exists_infSeq_range (base B) hB.infinite
  refine ⟨fun X ↦ F (hB.seg (X.trans v) (range_trans_subset hv X)),
    locConst_of_block hB v hv F, isBad_of_arrBad hB hv hF, ?_⟩
  intro w h hh hlt hbadh
  have hφB : ∀ Z : InfSeq, Set.range (Z.trans (w.trans v)) ⊆ base B :=
    fun Z ↦ range_trans_subset hv (Z.trans w)
  -- the `B`-segment along `w.trans v`
  obtain ⟨sB, hsBdef⟩ : ∃ sB : InfSeq → Finset ℕ,
      sB = fun Z ↦ hB.seg (Z.trans (w.trans v)) (hφB Z) := ⟨_, rfl⟩
  have hsB : ∀ Z, sB Z ∈ B ∧ IsInit (sB Z) (Set.range (Z.trans (w.trans v))) := by
    intro Z; rw [hsBdef]; exact hB.seg_spec _ _
  have hsBlc : LocConst sB := by
    rw [hsBdef]
    exact (locConst_of_block hB v hv id).restrict w
  -- an auxiliary locally constant map, recording `h` and a segment longer than `sB`
  obtain ⟨K, hKdef⟩ : ∃ K : InfSeq → α × Finset ℕ,
      K = fun Z ↦ (h Z, pre Z ((sB Z).card + 1)) := ⟨_, rfl⟩
  have hKlc : LocConst K := by
    intro Z
    obtain ⟨n, hn⟩ := hsBlc Z
    obtain ⟨m, hm⟩ := hh Z
    refine ⟨max (max n m) ((sB Z).card + 1), fun Z' hZ' ↦ ?_⟩
    have h1 : sB Z' = sB Z := hn Z' (fun i hi ↦ hZ' i (by omega))
    have h2 : h Z' = h Z := hm Z' (fun i hi ↦ hZ' i (by omega))
    rw [hKdef]
    dsimp only
    rw [h1, h2, pre_congr (fun i hi ↦ hZ' i (by omega))]
  obtain ⟨C₂, k, hC₂, hbase₂, hk⟩ := exists_block_of_locConst K hKlc
  have hck : ArrBad r C₂ (fun s ↦ (k s).1) := by
    refine arrBad_of_isBad hbadh (fun X s hs hsX ↦ ?_)
    rw [← hk X s hs hsX, hKdef]
  -- the members of `C₂` are long
  have hlong : ∀ Z : InfSeq, ∀ s ∈ C₂, IsInit s (Set.range Z) → pre Z ((sB Z).card + 1) ⊆ s := by
    intro Z s hs hsZ
    by_contra hsub
    have hu := isInit_pre Z ((sB Z).card + 1)
    rcases hsZ.total hu with h1 | h1
    · obtain ⟨y, hyu, hys⟩ := Finset.not_subset.1 hsub
      have hinf : ((↑s : Set ℕ) ∪ Set.Ioi y).Infinite :=
        (Set.Ioi_infinite y).mono Set.subset_union_right
      obtain ⟨Z', hZ'⟩ := exists_infSeq_range _ hinf
      have hsZ' : IsInit s (Set.range Z') := by
        rw [hZ']
        refine ⟨Set.subset_union_left, ?_⟩
        rintro x (hx | hx) z hz hxz
        · exact hx
        · exact absurd (hsZ.2 y (hu.1 hyu) z hz (lt_trans hx hxz)) hys
      have hKeq : K Z' = K Z := by rw [hk Z' s hs hsZ', hk Z s hs hsZ]
      rw [hKdef] at hKeq
      have hpre : pre Z' ((sB Z').card + 1) = pre Z ((sB Z).card + 1) := congrArg Prod.snd hKeq
      rw [← hpre] at hyu
      have hyZ' : y ∈ Set.range Z' := (isInit_pre Z' _).1 hyu
      rw [hZ'] at hyZ'
      rcases hyZ' with h2 | h2
      · exact hys h2
      · exact lt_irrefl y h2
    · exact hsub (Finset.coe_subset.1 h1.1)
  have hZ : ∀ s ∈ C₂, ∃ Z : InfSeq, IsInit s (Set.range Z) := fun s _ ↦ by
    obtain ⟨Z, hZ⟩ := exists_infSeq_range _ (extSet_infinite hC₂.infinite s)
    exact ⟨Z, hZ ▸ isInit_extSet C₂ s⟩
  have hkey : ∀ s ∈ C₂, ∀ Z : InfSeq, IsInit s (Set.range Z) →
      IsInit (finMap (w.trans v) s) (Set.range (Z.trans (w.trans v))) ∧
        IsInit (sB Z) ↑(finMap (w.trans v) s) ∧ sB Z ≠ finMap (w.trans v) s := by
    intro s hs Z hsZ
    have h1 : IsInit (finMap (w.trans v) s) (Set.range (Z.trans (w.trans v))) := by
      rw [range_trans_eq]
      exact (isInit_finMap_iff _).2 hsZ
    have hcard : (sB Z).card < (finMap (w.trans v) s).card := by
      have := Finset.card_le_card (hlong Z s hs hsZ)
      rw [card_pre] at this
      simp only [finMap, Finset.card_map]
      omega
    rcases (hsB Z).2.total h1 with h2 | h2
    · exact ⟨h1, h2, fun he ↦ by rw [he] at hcard; exact lt_irrefl _ hcard⟩
    · exact absurd (Finset.card_le_card (Finset.coe_subset.1 h2.1)) (not_le.2 hcard)
  have hdisj : ∀ s ∈ C₂, finMap (w.trans v) s ∉ B := by
    intro s hs hsB'
    obtain ⟨Z, hsZ⟩ := hZ s hs
    obtain ⟨-, h2, h3⟩ := hkey s hs Z hsZ
    exact h3 (hB.eq_of_isInit (hsB Z).1 hsB' h2)
  obtain ⟨hD, hbaseD⟩ := isBlock_finMap (w.trans v) hC₂ hbase₂
  refine hmin _ _ hD (arrBad_finMap (w.trans v) hC₂ hck) ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [hbaseD, ← hv]
    rintro _ ⟨n, rfl⟩
    exact ⟨w n, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨Z, hsZ⟩ := hZ s hs
    exact ⟨sB Z, (hsB Z).1, (hkey s hs Z hsZ).2.1⟩
  · rintro _ ⟨⟨s, hs, rfl⟩, hsB'⟩
    exact absurd hsB' (hdisj s hs)
  · rintro s₀ hs₀ _ ⟨s, hs, rfl⟩ hst
    obtain ⟨Z, hsZ⟩ := hZ s hs
    obtain ⟨h1, -, -⟩ := hkey s hs Z hsZ
    have he : s₀ = sB Z := hB.eq_of_isInit_same hs₀ (hsB Z).1 (hst.1.trans h1) (hsB Z).2
    change lt' (k (Function.invFun (finMap (w.trans v)) (finMap (w.trans v) s))).1 (F s₀)
    rw [Function.leftInverse_invFun (finMap_injective _) s, he, ← hk Z s hs hsZ, hKdef, hsBdef]
    exact hlt Z
  · intro hsub
    obtain ⟨s, hs, -⟩ := mem_base.1 (hbase₂ ▸ Set.mem_univ 0 : (0 : ℕ) ∈ base C₂)
    exact hdisj s hs (hsub ⟨s, hs, rfl⟩)

end PaperLib.Order.BQO
