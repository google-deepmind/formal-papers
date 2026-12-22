/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Baire.SigmaProduct
public import PaperLib.Topology.Order.SorgenfreyLine

/-!
# Hereditarily Baire Property of the Sorgenfrey Line

This module proves that the Sorgenfrey line `TopologicalSpace.SorgenfreyLine` is a hereditarily
Baire space (`TopologicalSpace.SorgenfreyLine.instIsHereditarilyBaireSpace`), and establishes
basic Baire-category properties of the embedded rationals inside `TopologicalSpace.SorgenfreyLine`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `TopologicalSpace.SorgenfreyLine.ratCastRange`: the image of `ℚ` in
  `TopologicalSpace.SorgenfreyLine` under `SorgenfreyLine.ofReal ∘ ((↑) : ℚ → ℝ)`.

## Main results

- `TopologicalSpace.SorgenfreyLine.instIsHereditarilyBaireSpace`: every closed subspace of
  `TopologicalSpace.SorgenfreyLine` is a `BaireSpace`.
- `TopologicalSpace.SorgenfreyLine.countable_ratCastRange`: the embedded rationals are countable.
- `TopologicalSpace.SorgenfreyLine.dense_ratCastRange`: the embedded rationals are dense.
- `TopologicalSpace.SorgenfreyLine.isNowhereDense_singleton`: every singleton in the Sorgenfrey
  line is nowhere dense.
- `TopologicalSpace.SorgenfreyLine.isMeagre_ratCastRange`: the embedded rationals are meagre.
- `TopologicalSpace.SorgenfreyLine.dense_compl_ratCastRange`: the embedded irrationals are dense.
- `PaperLib.not_isGδ_of_dense_of_isMeagre`: no dense meagre subset of a nonempty Baire space is
  a $G_\delta$ set.
- `TopologicalSpace.SorgenfreyLine.not_isGδ_ratCastRange`: the embedded rationals are not a
  $G_\delta$ subset of `TopologicalSpace.SorgenfreyLine`.

## References

- R. H. Sorgenfrey, *On the topological product of paracompact spaces*, Bull. Amer. Math. Soc.
  **53** (1947), no. 6, 631–632, DOI `10.1090/s0002-9904-1947-08858-3`.
- R. W. Heath and E. A. Michael, *A property of the Sorgenfrey line*, Compositio Math. **23**
  (1971), 185–188.
- D. Lutzer, *Another property of the Sorgenfrey line*, Compositio Math. **24** (1972), 359–363.
- E. K. van Douwen and W. F. Pfeffer, *Some properties of the Sorgenfrey line and related spaces*,
  Pacific J. Math. **81** (1979), no. 2, 371–377, DOI `10.2140/pjm.1979.81.371`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`, MR1039321, Zbl `0684.54001`.
- S. Willard, *General Topology*, Dover Publications, Mineola, NY, 2004 (reprint of the 1970
  original), ISBN `0-486-43479-6`, Zbl `1052.54001`.
* Marek Balcerzak, Ľubica Holá, Olena Karlova, Piotr Szuca, *Borel 1 type mappings and the
  respective equi-families*, arXiv:2512.15912 (2025) (source licensed under CC BY 4.0).

## Tags

Sorgenfrey line, lower limit topology, hereditarily Baire space, Baire category, meagre set,
G-delta set
-/

public section

open Filter Set TopologicalSpace Topology

namespace PaperLib

/-- In a nonempty Baire space, no dense meagre subset is a $G_\delta$ set. -/
theorem not_isGδ_of_dense_of_isMeagre {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] {s : Set X} (hd : Dense s) (hm : IsMeagre s) : ¬ IsGδ s := by
  intro hGδ
  obtain ⟨U, hUo, hGδ_eq⟩ := isGδ_iff_eq_iInter_nat.mp hGδ
  have hres : s ∈ residual X := by
    rw [hGδ_eq]
    exact countable_iInter_mem.mpr fun n ↦
      residual_of_dense_open (hUo n) (hd.mono (hGδ_eq ▸ iInter_subset U n))
  have hboth : s ∩ sᶜ ∈ residual X := inter_mem hres hm
  rw [inter_compl_self] at hboth
  exact (dense_of_mem_residual hboth).nonempty.ne_empty rfl

end PaperLib

namespace TopologicalSpace.SorgenfreyLine

/-- Between any two distinct points of `SorgenfreyLine` lies their midpoint. -/
private lemma exists_between_sorgenfrey {a b : SorgenfreyLine} (hab : a < b) :
    ∃ m : SorgenfreyLine, a < m ∧ m < b := by
  refine ⟨ofReal ((a.toReal + b.toReal) / 2), ?_, ?_⟩
  · rw [← toReal_lt_toReal, toReal_ofReal]
    have hlt : a.toReal < b.toReal := hab
    linarith
  · rw [← toReal_lt_toReal, toReal_ofReal]
    have hlt : a.toReal < b.toReal := hab
    linarith

/-- Single shrinking step for the nested-interval proof that every closed subspace of
`SorgenfreyLine` is a Baire space: given `a < b` with `a ∈ F` and an open set `U` whose trace
on `F` is dense in `F`, construct a strictly smaller half-open subinterval `[a', b') ⊆ U` of
length at most `1 / (n + 2)` with `a' ∈ F` such that either `b' ∈ F` or `[a', b') ∩ F = {a'}`. -/
private lemma exists_sorgenfrey_baire_step {F U : Set SorgenfreyLine} (hUo : IsOpen U)
    (hUd : Dense ((Subtype.val : F → SorgenfreyLine) ⁻¹' U)) (n : ℕ)
    {a b : SorgenfreyLine} (haF : a ∈ F) (hab : a < b) :
    ∃ a' b' : SorgenfreyLine, a' ∈ F ∧ a ≤ a' ∧ a' < b' ∧ b' < b ∧
      b'.toReal - a'.toReal ≤ 1 / ((n : ℝ) + 2) ∧ Set.Ico a' b' ⊆ U ∧
      (b' ∈ F ∨ Set.Ico a' b' ∩ F = {a'}) := by
  have hIco_ne : ((Subtype.val : F → SorgenfreyLine) ⁻¹' Set.Ico a b).Nonempty :=
    ⟨⟨a, haF⟩, Set.left_mem_Ico.mpr hab⟩
  obtain ⟨⟨y, hyF⟩, hyIco, hyU⟩ :=
    hUd.inter_open_nonempty _ ((isOpen_Ico a b).preimage continuous_subtypeVal) hIco_ne
  obtain ⟨b₁, hyb₁, hsubU⟩ :=
    isOpen_iff_forall_exists_Ico.mp (hUo.inter (isOpen_Ico a b)) y ⟨hyU, hyIco⟩
  obtain ⟨mid_b, hymid_b, hmid_b_lt⟩ := exists_between_sorgenfrey (Set.mem_Ico.mp hyIco).2
  let b₂ : SorgenfreyLine := min b₁ (min mid_b (y + ofReal (1 / ((n : ℝ) + 2))))
  have hyb₂ : y < b₂ := by
    refine lt_min hyb₁ (lt_min hymid_b ?_)
    rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hb₂_lt_b : b₂ < b :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt hmid_b_lt)
  have hb₂_diff : b₂.toReal - y.toReal ≤ 1 / ((n : ℝ) + 2) := by
    have hle : b₂.toReal ≤ (y + ofReal (1 / ((n : ℝ) + 2))).toReal :=
      toReal_le_toReal.mpr ((min_le_right _ _).trans (min_le_right _ _))
    rw [toReal_add, toReal_ofReal] at hle
    linarith
  have hsub_b₂ : Set.Ico y b₂ ⊆ U := fun z hz ↦
    (hsubU ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).1
  by_cases hex : ∃ c ∈ F, y < c ∧ c < b₂
  · obtain ⟨c, hcF, hyc, hcb₂⟩ := hex
    refine ⟨y, c, hyF, (Set.mem_Ico.mp hyIco).1, hyc, hcb₂.trans hb₂_lt_b, ?_, ?_, Or.inl hcF⟩
    · have hle : c.toReal ≤ b₂.toReal := hcb₂.le
      linarith
    · exact fun z hz ↦ hsub_b₂ ⟨hz.1, hz.2.trans hcb₂⟩
  · obtain ⟨b', hyb', hb'b₂⟩ := exists_between_sorgenfrey hyb₂
    refine ⟨y, b', hyF, (Set.mem_Ico.mp hyIco).1, hyb', hb'b₂.trans hb₂_lt_b, ?_, ?_, Or.inr ?_⟩
    · have hle : b'.toReal ≤ b₂.toReal := hb'b₂.le
      linarith
    · exact fun z hz ↦ hsub_b₂ ⟨hz.1, hz.2.trans hb'b₂⟩
    · ext z
      simp only [mem_inter_iff, mem_Ico, mem_singleton_iff]
      refine ⟨fun ⟨⟨hyz, hzb'⟩, hzF⟩ ↦ ?_,
        fun h ↦ by subst h; exact ⟨⟨le_rfl, hyb'⟩, hyF⟩⟩
      by_contra hne
      exact hex ⟨z, hzF, lt_of_le_of_ne hyz (Ne.symm hne), hzb'.trans hb'b₂⟩

/-- The Sorgenfrey line `TopologicalSpace.SorgenfreyLine` is hereditarily Baire: every closed
subspace `F : Set SorgenfreyLine` is a `BaireSpace`. -/
instance instIsHereditarilyBaireSpace : IsHereditarilyBaireSpace SorgenfreyLine := by
  refine ⟨fun F hFc ↦ BaireSpace.mk fun G hGo hGd ↦ ?_⟩
  rw [dense_iff_inter_open]
  intro W hWo hWne
  -- Step 1: Lift `W` and each `G n` from `F` to ambient open sets in `SorgenfreyLine`.
  obtain ⟨W₀, hW₀o, hW₀eq⟩ := isOpen_induced_iff.mp hWo
  choose U₀ hU₀o hU₀eq using fun n : ℕ ↦ isOpen_induced_iff.mp (hGo n)
  have hU₀d (n : ℕ) : Dense ((Subtype.val : F → SorgenfreyLine) ⁻¹' U₀ n) := by
    rw [hU₀eq n]
    exact hGd n
  obtain ⟨⟨x₀, hx₀F⟩, hx₀W⟩ := hWne
  have hx₀W₀ : x₀ ∈ W₀ := (Set.ext_iff.mp hW₀eq ⟨x₀, hx₀F⟩).mpr hx₀W
  obtain ⟨b_init, hx₀b, hb_sub_W₀⟩ := isOpen_iff_forall_exists_Ico.mp hW₀o x₀ hx₀W₀
  -- Step 2: Recursively construct nested half-open intervals `[a n, b n) ⊆ U₀ n` inside
  -- `[x₀, b_init)` with vanishing length and right-endpoint dichotomy.
  let Step := {p : SorgenfreyLine × SorgenfreyLine // p.1 ∈ F ∧ p.1 < p.2}
  have h0_ex := exists_sorgenfrey_baire_step (hU₀o 0) (hU₀d 0) 0 hx₀F hx₀b
  let st0 : Step := ⟨(h0_ex.choose, h0_ex.choose_spec.choose),
    h0_ex.choose_spec.choose_spec.1, h0_ex.choose_spec.choose_spec.2.2.1⟩
  have hst0_spec : x₀ ≤ st0.val.1 ∧ st0.val.2 < b_init ∧
      st0.val.2.toReal - st0.val.1.toReal ≤ 1 / (((0 : ℕ) : ℝ) + 2) ∧
      Set.Ico st0.val.1 st0.val.2 ⊆ U₀ 0 ∧
      (st0.val.2 ∈ F ∨ Set.Ico st0.val.1 st0.val.2 ∩ F = {st0.val.1}) := by
    rcases h0_ex.choose_spec.choose_spec with ⟨_, h1, _, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  let seq : ℕ → Step := Nat.rec st0 fun n prev ↦
    let h := exists_sorgenfrey_baire_step (hU₀o (n + 1)) (hU₀d (n + 1)) (n +
        1) prev.property.1 prev.property.2
    ⟨(h.choose, h.choose_spec.choose),
      h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2.1⟩
  let a : ℕ → SorgenfreyLine := fun n ↦ (seq n).val.1
  let b : ℕ → SorgenfreyLine := fun n ↦ (seq n).val.2
  have haF (n : ℕ) : a n ∈ F := (seq n).property.1
  have hab (n : ℕ) : a n < b n := (seq n).property.2
  have hsucc_spec (n : ℕ) : a n ≤ a (n + 1) ∧ b (n + 1) < b n ∧
      (b (n + 1)).toReal - (a (n + 1)).toReal ≤ 1 / (((n + 1 : ℕ) : ℝ) + 2) ∧
      Set.Ico (a (n + 1)) (b (n + 1)) ⊆ U₀ (n + 1) ∧
      (b (n + 1) ∈ F ∨ Set.Ico (a (n + 1)) (b (n + 1)) ∩ F = {a (n + 1)}) := by
    have h := (exists_sorgenfrey_baire_step (hU₀o (n + 1)) (hU₀d (n + 1)) (n + 1)
      (haF n) (hab n)).choose_spec.choose_spec
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hIco_U₀ (n : ℕ) : Set.Ico (a n) (b n) ⊆ U₀ n := by
    cases n with
    | zero => exact hst0_spec.2.2.2.1
    | succ m => exact (hsucc_spec m).2.2.2.1
  have hdiff_bound (n : ℕ) : (b n).toReal - (a n).toReal ≤ 1 / ((n : ℝ) + 2) := by
    cases n with
    | zero => exact hst0_spec.2.2.1
    | succ m => exact (hsucc_spec m).2.2.1
  have hb_dich (n : ℕ) : b n ∈ F ∨ Set.Ico (a n) (b n) ∩ F = {a n} := by
    cases n with
    | zero => exact hst0_spec.2.2.2.2
    | succ m => exact (hsucc_spec m).2.2.2.2
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ (hsucc_spec n).1
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun n ↦ (hsucc_spec n).2.1.le
  have hb_strict_anti : StrictAnti b := strictAnti_nat_of_succ_lt fun n ↦ (hsucc_spec n).2.1
  -- Step 3: Show `x = ⨆ n, a n` lies in `F` and in every `[a n, b n)`.
  have hbdd : BddAbove (Set.range fun n ↦ (a n).toReal) := by
    refine ⟨(b 0).toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ((hab n).trans_le (hb_anti (Nat.zero_le n))).le
  let x : SorgenfreyLine := ofReal (⨆ n : ℕ, (a n).toReal)
  have hax (n : ℕ) : a n ≤ x := by
    rw [← toReal_le_toReal, toReal_ofReal]
    exact le_ciSup hbdd n
  have hxb (n : ℕ) : x ≤ b n := by
    rw [← toReal_le_toReal, toReal_ofReal]
    refine ciSup_le fun k ↦ ?_
    have hk_le : a k ≤ a (max k n) := ha_mono (le_max_left k n)
    have hn_le : b (max k n) ≤ b n := hb_anti (le_max_right k n)
    exact (hk_le.trans_lt ((hab (max k n)).trans_le hn_le)).le
  have ⟨hxF, hxIco⟩ : x ∈ F ∧ ∀ n, x ∈ Set.Ico (a n) (b n) := by
    by_cases hconst : ∃ n₀ : ℕ, Set.Ico (a n₀) (b n₀) ∩ F = {a n₀}
    · obtain ⟨n₀, hn₀⟩ := hconst
      have ha_eq (k : ℕ) (hk : n₀ ≤ k) : a k = a n₀ := by
        have hmem : a k ∈ Set.Ico (a n₀) (b n₀) ∩ F :=
          ⟨⟨ha_mono hk, (hab k).trans_le (hb_anti hk)⟩, haF k⟩
        rw [hn₀, mem_singleton_iff] at hmem
        exact hmem
      have hxa_eq : x = a n₀ := by
        apply le_antisymm
        · rw [← toReal_le_toReal, toReal_ofReal]
          refine ciSup_le fun k ↦ ?_
          rcases le_total k n₀ with hkn | hnk
          · exact ha_mono hkn
          · rw [ha_eq k hnk]
        · exact hax n₀
      refine ⟨hxa_eq ▸ haF n₀, fun n ↦ ?_⟩
      rw [hxa_eq]
      rcases le_total n n₀ with hnn₀ | hn₀n
      · exact ⟨ha_mono hnn₀, (hab n₀).trans_le (hb_anti hnn₀)⟩
      · rw [← ha_eq n hn₀n]
        exact Set.left_mem_Ico.mpr (hab n)
    · push Not at hconst
      have hbF (n : ℕ) : b n ∈ F := (hb_dich n).resolve_right (hconst n)
      have hxb_lt (n : ℕ) : x < b n := (hxb (n + 1)).trans_lt (hb_strict_anti (Nat.lt_succ_self n))
      refine ⟨?_, fun n ↦ ⟨hax n, hxb_lt n⟩⟩
      rw [← hFc.closure_eq, mem_closure_iff_nhds_basis (hasBasis_nhds_Ico x)]
      intro c hxc
      have hpos : (0 : ℝ) < c.toReal - x.toReal := sub_pos.mpr hxc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨b n, hbF n, (hxb_lt n).le, ?_⟩
      rw [← toReal_lt_toReal]
      have h1 : (b n).toReal ≤ (a n).toReal + 1 / ((n : ℝ) + 2) := by
        linarith [hdiff_bound n]
      have h2 : (a n).toReal ≤ x.toReal := hax n
      have h3 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
  have hxW₀ : x ∈ W₀ :=
    hb_sub_W₀ ⟨hst0_spec.1.trans (hxIco 0).1, (hxIco 0).2.trans hst0_spec.2.1⟩
  have hxW : (⟨x, hxF⟩ : F) ∈ W := (Set.ext_iff.mp hW₀eq ⟨x, hxF⟩).mp hxW₀
  refine ⟨⟨x, hxF⟩, ⟨hxW, mem_iInter.mpr fun n ↦ ?_⟩⟩
  exact (Set.ext_iff.mp (hU₀eq n) ⟨x, hxF⟩).mp (hIco_U₀ n (hxIco n))

/-- The embedded rational numbers inside `TopologicalSpace.SorgenfreyLine`. -/
@[expose]
def ratCastRange : Set SorgenfreyLine :=
  {x | x.toReal ∈ Set.range ((↑) : ℚ → ℝ)}

/-- Definitional formula for `TopologicalSpace.SorgenfreyLine.ratCastRange`. -/
lemma ratCastRange_def :
    ratCastRange = {x | x.toReal ∈ Set.range ((↑) : ℚ → ℝ)} := rfl

/-- Membership characterization for `TopologicalSpace.SorgenfreyLine.ratCastRange`. -/
@[simp, grind =]
lemma mem_ratCastRange_iff {x : SorgenfreyLine} :
    x ∈ ratCastRange ↔ x.toReal ∈ Set.range ((↑) : ℚ → ℝ) := Iff.rfl

/-- The embedded rational subset of `TopologicalSpace.SorgenfreyLine` is countable. -/
theorem countable_ratCastRange : ratCastRange.Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).preimage toReal_injective

/-- The embedded rational subset of `TopologicalSpace.SorgenfreyLine` is dense. -/
theorem dense_ratCastRange : Dense ratCastRange := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hxU⟩
  obtain ⟨b, hxb, hsub⟩ := isOpen_iff_forall_exists_Ico.mp hUo x hxU
  obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn (toReal_lt_toReal.mpr hxb)
  refine ⟨ofReal (q : ℝ), hsub ⟨?_, ?_⟩, ⟨q, rfl⟩⟩
  · exact ofReal_le_ofReal.mpr hxq.le
  · exact toReal_lt_toReal.mp hqb

/-- Every singleton in `TopologicalSpace.SorgenfreyLine` is nowhere dense. -/
theorem isNowhereDense_singleton (x : SorgenfreyLine) :
    IsNowhereDense ({x} : Set SorgenfreyLine) := by
  rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := mem_singleton_iff.mp (interior_subset hy)
  subst hyx
  obtain ⟨b, hyb, hsub⟩ := isOpen_iff_forall_exists_Ico.mp isOpen_interior y hy
  obtain ⟨mid, hymid, hmidb⟩ := exists_between_sorgenfrey hyb
  have hmid_eq : mid = y := mem_singleton_iff.mp (interior_subset (hsub ⟨hymid.le, hmidb⟩))
  exact hymid.ne' hmid_eq

/-- The embedded rational subset of `TopologicalSpace.SorgenfreyLine` is meagre. -/
theorem isMeagre_ratCastRange : IsMeagre ratCastRange := by
  have heq : ratCastRange = ⋃ q : ℚ, ({ofReal (q : ℝ)} : Set SorgenfreyLine) := by
    ext x
    simp only [mem_ratCastRange_iff, mem_range, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, toReal_injective (by rw [toReal_ofReal, hq])⟩,
      fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq, toReal_ofReal]⟩⟩
  rw [heq]
  exact isMeagre_iUnion fun q ↦ (isNowhereDense_singleton (ofReal (q : ℝ))).isMeagre

/-- The complement of the embedded rationals in `TopologicalSpace.SorgenfreyLine` is dense. -/
theorem dense_compl_ratCastRange : Dense ratCastRangeᶜ :=
  dense_of_mem_residual isMeagre_ratCastRange

/-- The embedded rational numbers form a dense, meagre, non-$G_\delta$ subset of the Sorgenfrey
line. -/
theorem not_isGδ_ratCastRange : ¬ IsGδ ratCastRange :=
  PaperLib.not_isGδ_of_dense_of_isMeagre dense_ratCastRange isMeagre_ratCastRange

end TopologicalSpace.SorgenfreyLine
