/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.Semifinite
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

import Mathlib.MeasureTheory.Group.Measure

/-!
# Product Measures, Carathéodory Product Measure, and Completely Locally Determined Product Measure

This module develops Fremlin's general framework for product measures on arbitrary pairs of
measurable spaces $(X, \mathcal{A}, \mu)$ and $(Y, \mathcal{B}, \nu)$ without assuming
$\sigma$-finiteness, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

A measure $\varpi$ on the product $\sigma$-algebra $\mathcal{A} \otimes \mathcal{B}$ is a
product measure (`MeasureTheory.IsProductMeasure`) if $\varpi(A \times B) = \mu(A)\,\nu(B)$ for
every measurable rectangle $A \times B$. In addition to Mathlib's `Measure.prod` (which requires
s-finiteness of the second factor), we construct:

1. The **Carathéodory outer product measure** `MeasureTheory.Measure.caratheodoryProductOuter` and
   **Carathéodory product measure** `MeasureTheory.Measure.caratheodoryProduct`, obtained by
   extending the rectangle content $(A \times B) \mapsto \mu(A)\,\nu(B)$ on the semiring of
   measurable rectangles. It is always a product measure without any finiteness hypotheses.
2. The **completely locally determined (c.l.d.) product measure**
   `MeasureTheory.Measure.cldProduct`, defined on measurable sets $E \in \mathcal{A} \otimes
   \mathcal{B}$ by
   \[
     (\mu \times_{\mathrm{cld}} \nu)(E)
       = \sup\bigl\{ (\mu \times_{\mathrm{Car}} \nu)(E \cap (A \times B))
           : A \in \mathcal{A},\; B \in \mathcal{B},\; \mu(A) < \infty,\; \nu(B) < \infty \bigr\}.
   \]
   We prove that $\mu \times_{\mathrm{cld}} \nu$ is always a semifinite measure bounded above by
   $\mu \times_{\mathrm{Car}} \nu$, and that it is a product measure whenever both $\mu$ and $\nu$
   are semifinite (`MeasureTheory.IsSemifinite`). When both factors are $\sigma$-finite, all
   product measures agree with `Measure.prod`.

## Main definitions

* `MeasureTheory.IsProductMeasure`: typeclass asserting that a measure on $X \times Y$ assigns
  $\mu(A)\,\nu(B)$ to every measurable rectangle $A \times B$.
* `MeasureTheory.measurableRectangles`, `MeasureTheory.rectAddContent`: the family of measurable
  rectangles and the rectangle content $(A \times B) \mapsto \mu(A)\,\nu(B)$.
* `MeasureTheory.Measure.caratheodoryProductOuter`, `MeasureTheory.Measure.caratheodoryProduct`:
  the Carathéodory outer and restricted product measures.
* `MeasureTheory.Measure.cldProduct`: Fremlin's completely locally determined (c.l.d.) product
  measure.

## Main results

* `MeasureTheory.isProductMeasure_iff`, `MeasureTheory.isProductMeasure_prod`,
  `MeasureTheory.IsProductMeasure.eq_prod`, `MeasureTheory.IsProductMeasure.vertical_shift_eq`:
  rectangle characterization, compatibility with `Measure.prod`, uniqueness under
  `[SigmaFinite μ] [SigmaFinite ν]`, and vertical shift invariance.
* `MeasureTheory.isSetSemiring_measurableRectangles`,
  `MeasureTheory.isSigmaSubadditive_rectAddContent`,
  `MeasureTheory.isProductMeasure_caratheodoryProduct`,
  `MeasureTheory.Measure.caratheodoryProduct_eq_prod`: semiring structure, $\sigma$-subadditivity
  of the rectangle content, unconditional product property of `Measure.caratheodoryProduct`, and
  agreement with `Measure.prod` under $\sigma$-finiteness.
* `MeasureTheory.instIsSemifiniteCldProduct`, `MeasureTheory.isProductMeasure_cldProduct`,
  `MeasureTheory.Measure.cldProduct_eq_prod`: semifiniteness of `Measure.cldProduct`, product
  property under `[IsSemifinite μ] [IsSemifinite ν]`, and agreement with `Measure.prod`.
* `MeasureTheory.Measure.cldProduct_top_eq_zero`,
  `MeasureTheory.not_isProductMeasure_cldProduct_top`: sharpness of semifiniteness for the purely
  infinite top measure $\top$.

## References

* D. H. Fremlin, *Measure Theory*, Vol. 2, Chapter 25 (§251), Torres Fremlin, Colchester, 2001,
  ISBN `0-9538129-2-8`.
* P. R. Halmos, *Measure Theory*, Springer-Verlag, New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`.
* V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`.
* Nicha Khenkhok, *The translation invariant product measure problem in non-sigma finite case*,
  arXiv:2309.17247 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Function MeasurableSpace
open scoped ENNReal NNReal

namespace MeasureTheory

universe u v

/-! ### 1. General Product Measures and Uniqueness -/

section IsProductMeasure

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measure $\varpi$ on the product measurable space $X \times Y$ is a product measure of
$\mu$ and $\nu$ if it assigns $\mu(A)\,\nu(B)$ to every measurable rectangle $A \times B$. -/
class IsProductMeasure (μ : Measure X) (ν : Measure Y) (ϖ : Measure (X × Y)) : Prop where
  /-- Every measurable rectangle has $\varpi$-measure equal to $\mu(A)\,\nu(B)$. -/
  prod_eq : ∀ ⦃A : Set X⦄ ⦃B : Set Y⦄,
    MeasurableSet A → MeasurableSet B → ϖ (A ×ˢ B) = μ A * ν B

/-- Characterization of `MeasureTheory.IsProductMeasure` by its action on measurable rectangles. -/
@[simp, grind =]
theorem isProductMeasure_iff {μ : Measure X} {ν : Measure Y} {ϖ : Measure (X × Y)} :
    IsProductMeasure μ ν ϖ ↔
      ∀ ⦃A : Set X⦄ ⦃B : Set Y⦄,
        MeasurableSet A → MeasurableSet B → ϖ (A ×ˢ B) = μ A * ν B :=
  ⟨fun h ↦ h.prod_eq, fun h ↦ ⟨h⟩⟩

/-- Evaluate a product measure on a measurable rectangle. -/
theorem IsProductMeasure.measure_prod {μ : Measure X} {ν : Measure Y} {ϖ : Measure (X × Y)}
    (hϖ : IsProductMeasure μ ν ϖ) {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ϖ (A ×ˢ B) = μ A * ν B :=
  hϖ.prod_eq hA hB

/-- Mathlib's `Measure.prod` is a product measure whenever the second factor is `SFinite`. -/
instance isProductMeasure_prod (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    IsProductMeasure μ ν (μ.prod ν) where
  prod_eq A B _ _ := Measure.prod_prod A B

/-- Under `SigmaFinite` assumptions on both factors, every product measure coincides with
`Measure.prod`. -/
theorem IsProductMeasure.eq_prod {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {ϖ : Measure (X × Y)} (hϖ : IsProductMeasure μ ν ϖ) :
    ϖ = μ.prod ν :=
  (Measure.prod_eq fun _ _ hA hB ↦ hϖ.prod_eq hA hB).symm

/-- When both factors are $\sigma$-finite and the second factor is right-translation-invariant,
every product measure is invariant under shifts along the second coordinate. -/
theorem IsProductMeasure.vertical_shift_eq {μ : Measure X} [SigmaFinite μ]
    {G : Type v} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {ν : Measure G} [SigmaFinite ν] [ν.IsAddRightInvariant]
    {ϖ : Measure (X × G)} (hϖ : IsProductMeasure μ ν ϖ) (c : G) (B : Set (X × G)) :
    ϖ ((fun p : X × G ↦ (p.1, p.2 + c)) '' B) = ϖ B := by
  have hmp : MeasurePreserving (Prod.map id (· + (-c))) ϖ ϖ := by
    rw [hϖ.eq_prod]
    exact (MeasurePreserving.id μ).prod (measurePreserving_add_right ν (-c))
  have himg : (fun p : X × G ↦ (p.1, p.2 + c)) '' B = Prod.map id (· + (-c)) ⁻¹' B := by
    ext ⟨x, y⟩
    simp only [mem_image, Prod.mk.injEq, Prod.exists, mem_preimage, Prod.map_apply, id_eq]
    constructor
    · rintro ⟨x', y', hB, rfl, rfl⟩
      simpa using hB
    · intro hB
      exact ⟨x, y + (-c), hB, rfl, by simp⟩
  let e : (X × G) ≃ᵐ (X × G) :=
    (MeasurableEquiv.refl X).prodCongr (MeasurableEquiv.addRight (-c))
  have he : (e : X × G → X × G) = Prod.map id (· + (-c)) := rfl
  rw [himg, ← he]
  calc
    ϖ (e ⁻¹' B) = (Measure.map e ϖ) B := (e.map_apply B).symm
    _ = ϖ B := by rw [he, hmp.map_eq]

end IsProductMeasure

/-! ### 2. Measurable Rectangles and Carathéodory Product Measure -/

section CaratheodoryProduct

/-- The family of measurable rectangles $A \times B$ in $X \times Y$. -/
@[expose] def measurableRectangles (X : Type u) (Y : Type v) [MeasurableSpace X]
    [MeasurableSpace Y] : Set (Set (X × Y)) :=
  image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

/-- Definitional unfolding of `MeasureTheory.measurableRectangles`. -/
lemma measurableRectangles_def :
    measurableRectangles X Y =
      image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B} :=
  rfl

/-- Membership characterization for `MeasureTheory.measurableRectangles`. -/
@[simp, grind =]
lemma mem_measurableRectangles_iff {S : Set (X × Y)} :
    S ∈ measurableRectangles X Y ↔
      ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ A ×ˢ B = S := by
  simp [measurableRectangles]

/-- The measurable rectangles generate the product $\sigma$-algebra on $X \times Y$. -/
theorem generateFrom_measurableRectangles :
    MeasurableSpace.generateFrom (measurableRectangles X Y) = Prod.instMeasurableSpace := by
  rw [measurableRectangles_def, generateFrom_prod]

private lemma measurableSet_fst_image_of_mem_rectangles {S : Set (X × Y)}
    (hS : S ∈ measurableRectangles X Y) : MeasurableSet (Prod.fst '' S) := by
  rcases mem_measurableRectangles_iff.mp hS with ⟨A, B, hA, _, rfl⟩
  classical
  by_cases hBe : B.Nonempty
  · rw [fst_image_prod A hBe]
    exact hA
  · rw [not_nonempty_iff_eq_empty.mp hBe, prod_empty, image_empty]
    exact MeasurableSet.empty

private lemma measurableSet_snd_image_of_mem_rectangles {S : Set (X × Y)}
    (hS : S ∈ measurableRectangles X Y) : MeasurableSet (Prod.snd '' S) := by
  rcases mem_measurableRectangles_iff.mp hS with ⟨A, B, _, hB, rfl⟩
  classical
  by_cases hAe : A.Nonempty
  · rw [snd_image_prod hAe B]
    exact hB
  · rw [not_nonempty_iff_eq_empty.mp hAe, empty_prod, image_empty]
    exact MeasurableSet.empty

private lemma fst_prod_snd_eq_of_mem_rectangles {S : Set (X × Y)}
    (hS : S ∈ measurableRectangles X Y) :
    (Prod.fst '' S) ×ˢ (Prod.snd '' S) = S := by
  rcases mem_measurableRectangles_iff.mp hS with ⟨A, B, _, _, rfl⟩
  classical
  by_cases hAe : A.Nonempty <;> by_cases hBe : B.Nonempty
  · rw [fst_image_prod A hBe, snd_image_prod hAe B]
  · simp [not_nonempty_iff_eq_empty.mp hBe]
  · simp [not_nonempty_iff_eq_empty.mp hAe]
  · simp [not_nonempty_iff_eq_empty.mp hAe]

/-- The measurable rectangles in $X \times Y$ form a semiring of sets. -/
theorem isSetSemiring_measurableRectangles :
    IsSetSemiring (measurableRectangles X Y) where
  empty_mem := ⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, empty_prod⟩
  inter_mem := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, (prod_inter_prod).symm⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    let R₁ : Set (X × Y) := (A₁ \ A₂) ×ˢ B₁
    let R₂ : Set (X × Y) := (A₁ ∩ A₂) ×ˢ (B₁ \ B₂)
    have hR₁ : R₁ ∈ measurableRectangles X Y := ⟨A₁ \ A₂, hA₁.diff hA₂, B₁, hB₁, rfl⟩
    have hR₂ : R₂ ∈ measurableRectangles X Y := ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ \ B₂, hB₁.diff hB₂, rfl⟩
    have hdisj : Disjoint R₁ R₂ := by
      rw [disjoint_left]
      rintro ⟨x, y⟩ ⟨⟨_, hx2⟩, _⟩ ⟨⟨_, hx2'⟩, _⟩
      exact hx2 hx2'
    have hdiff : (A₁ ×ˢ B₁) \ (A₂ ×ˢ B₂) = R₁ ∪ R₂ := by
      ext ⟨x, y⟩
      simp only [mem_sdiff, mem_prod, mem_union, mem_inter_iff, R₁, R₂]
      tauto
    refine ⟨{R₁, R₂}, ?_, ?_, ?_⟩
    · intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl <;> assumption
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (huv rfl).elim
    · simp [hdiff]

private noncomputable def rectFun (μ : Measure X) (ν : Measure Y) (S : Set (X × Y)) : ℝ≥0∞ := by
  classical
  exact if S = ∅ then 0 else μ (Prod.fst '' S) * ν (Prod.snd '' S)

private lemma rectFun_prod (μ : Measure X) (ν : Measure Y) (A : Set X) (B : Set Y) :
    rectFun μ ν (A ×ˢ B) = μ A * ν B := by
  classical
  simp only [rectFun]
  split_ifs with h
  · rcases prod_eq_empty_iff.mp h with rfl | rfl <;> simp
  · have hne : (A ×ˢ B).Nonempty := ne_empty_iff_nonempty.mp h
    rw [fst_image_prod A hne.snd, snd_image_prod hne.fst B]

private lemma rectFun_eq_image (μ : Measure X) (ν : Measure Y) {S : Set (X × Y)}
    (hS : S ∈ measurableRectangles X Y) :
    rectFun μ ν S = μ (Prod.fst '' S) * ν (Prod.snd '' S) := by
  conv_lhs => rw [← fst_prod_snd_eq_of_mem_rectangles hS]
  exact rectFun_prod μ ν _ _

private lemma rectFun_sUnion (μ : Measure X) (ν : Measure Y)
    (I : Finset (Set (X × Y))) (hI : ↑I ⊆ measurableRectangles X Y)
    (hdisj : PairwiseDisjoint (I : Set (Set (X × Y))) id)
    (hU : ⋃₀ ↑I ∈ measurableRectangles X Y) :
    rectFun μ ν (⋃₀ I) = ∑ u ∈ I, rectFun μ ν u := by
  classical
  rcases mem_measurableRectangles_iff.mp hU with ⟨A, B, hA, _, hAB⟩
  have hU_eq : rectFun μ ν (⋃₀ I) = μ A * ν B := by
    rw [← hAB, rectFun_prod]
  have hfib : ∀ x : X,
      A.indicator (fun _ ↦ ν B) x =
        ∑ u ∈ I, (Prod.fst '' u).indicator (fun _ ↦ ν (Prod.snd '' u)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hB_eq : B = ⋃ u ∈ I, if x ∈ Prod.fst '' u then Prod.snd '' u else ∅ := by
        ext y
        simp only [mem_iUnion]
        constructor
        · intro hy
          have hxy : (x, y) ∈ ⋃₀ (I : Set (Set (X × Y))) := by
            rw [← hAB]
            exact ⟨hx, hy⟩
          rcases mem_sUnion.mp hxy with ⟨u, huI, hxyu⟩
          refine ⟨u, huI, ?_⟩
          have hfx : x ∈ Prod.fst '' u := ⟨(x, y), hxyu, rfl⟩
          simp only [hfx, ↓reduceIte]
          exact ⟨(x, y), hxyu, rfl⟩
        · rintro ⟨u, huI, hyu⟩
          split_ifs at hyu with hfx
          · rcases hyu with ⟨⟨x', y'⟩, hxy', rfl⟩
            have hu_rect := fst_prod_snd_eq_of_mem_rectangles (hI huI)
            have hmem : (x, y') ∈ u := by
              rw [← hu_rect]
              exact ⟨hfx, ⟨(x', y'), hxy', rfl⟩⟩
            have hsub : (x, y') ∈ A ×ˢ B := by
              rw [hAB]
              exact subset_sUnion_of_mem huI hmem
            exact hsub.2
          · simp at hyu
      have hdisj_fib : PairwiseDisjoint (I : Set (Set (X × Y)))
          (fun u ↦ if x ∈ Prod.fst '' u then Prod.snd '' u else ∅) := by
        intro u hu v hv huv
        rw [Function.onFun, disjoint_left]
        intro y hyu hyv
        split_ifs at hyu with hxu
        · split_ifs at hyv with hxv
          · have hrectu := fst_prod_snd_eq_of_mem_rectangles (hI hu)
            have hrectv := fst_prod_snd_eq_of_mem_rectangles (hI hv)
            have h1 : (x, y) ∈ u := by rw [← hrectu]; exact ⟨hxu, hyu⟩
            have h2 : (x, y) ∈ v := by rw [← hrectv]; exact ⟨hxv, hyv⟩
            exact (hdisj hu hv huv).le_bot ⟨h1, h2⟩
          · simp at hyv
        · simp at hyu
      rw [hB_eq, measure_biUnion_finset hdisj_fib]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hxu : x ∈ Prod.fst '' u <;> simp [hxu]
      · intro u hu
        split_ifs
        · exact measurableSet_snd_image_of_mem_rectangles (hI hu)
        · exact MeasurableSet.empty
    · rw [indicator_of_notMem hx]
      symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hxu : x ∉ Prod.fst '' u := by
        rintro ⟨⟨x', y'⟩, hxy', rfl⟩
        have hsub : (x', y') ∈ A ×ˢ B := by
          rw [hAB]
          exact subset_sUnion_of_mem hu hxy'
        exact hx hsub.1
      rw [indicator_of_notMem hxu]
  have hint := congrArg (fun f : X → ℝ≥0∞ ↦ ∫⁻ x, f x ∂μ) (funext hfib)
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm] at hint
  rw [lintegral_finsetSum] at hint
  · rw [hU_eq, hint]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [lintegral_indicator (measurableSet_fst_image_of_mem_rectangles (hI hu)),
      lintegral_const, Measure.restrict_apply_univ, mul_comm,
      rectFun_eq_image μ ν (hI hu)]
  · intro u hu
    exact measurable_const.indicator (measurableSet_fst_image_of_mem_rectangles (hI hu))

/-- The finitely additive content on measurable rectangles given by $(A \times B) \mapsto
\mu(A)\,\nu(B)$. -/
noncomputable def rectAddContent (μ : Measure X) (ν : Measure Y) :
    AddContent ℝ≥0∞ (measurableRectangles X Y) where
  toFun := rectFun μ ν
  empty' := by simp [rectFun]
  sUnion' I hI hdisj hU := rectFun_sUnion μ ν I hI hdisj hU

/-- Value of `MeasureTheory.rectAddContent` on a measurable rectangle $A \times B$. -/
@[simp, grind =]
theorem rectAddContent_prod (μ : Measure X) (ν : Measure Y) (A : Set X) (B : Set Y) :
    rectAddContent μ ν (A ×ˢ B) = μ A * ν B :=
  rectFun_prod μ ν A B

/-- The rectangle content `MeasureTheory.rectAddContent` is $\sigma$-subadditive on measurable
rectangles for arbitrary measures $\mu$ and $\nu$. -/
theorem isSigmaSubadditive_rectAddContent (μ : Measure X) (ν : Measure Y) :
    (rectAddContent μ ν).IsSigmaSubadditive := by
  classical
  intro f hf hfU
  rcases mem_measurableRectangles_iff.mp hfU with ⟨A, B, hA, _, hAB⟩
  have hU_eq : rectAddContent μ ν (⋃ n, f n) = μ A * ν B := by
    rw [← hAB, rectAddContent_prod]
  have hfib : ∀ x : X,
      A.indicator (fun _ ↦ ν B) x ≤
        ∑' n, (Prod.fst '' f n).indicator (fun _ ↦ ν (Prod.snd '' f n)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hB_sub : B ⊆ ⋃ n, if x ∈ Prod.fst '' f n then Prod.snd '' f n else ∅ := by
        intro y hy
        have hxy : (x, y) ∈ ⋃ n, f n := by
          rw [← hAB]
          exact ⟨hx, hy⟩
        rcases mem_iUnion.mp hxy with ⟨n, hmem⟩
        refine mem_iUnion.mpr ⟨n, ?_⟩
        have hfx : x ∈ Prod.fst '' f n := ⟨(x, y), hmem, rfl⟩
        simp only [hfx, ↓reduceIte]
        exact ⟨(x, y), hmem, rfl⟩
      refine (measure_mono hB_sub).trans
        ((measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_))
      by_cases hxn : x ∈ Prod.fst '' f n <;> simp [hxn]
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hint := lintegral_mono (μ := μ) hfib
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, mul_comm] at hint
  rw [lintegral_tsum (fun n ↦
    (measurable_const.indicator
      (measurableSet_fst_image_of_mem_rectangles (hf n))).aemeasurable)] at hint
  rw [hU_eq]
  refine hint.trans_eq (tsum_congr fun n ↦ ?_)
  rw [lintegral_indicator (measurableSet_fst_image_of_mem_rectangles (hf n)), lintegral_const,
    Measure.restrict_apply_univ, mul_comm]
  exact (rectFun_eq_image μ ν (hf n)).symm

/-- The Carathéodory product outer measure on $X \times Y$ induced by the rectangle content
$(A \times B) \mapsto \mu(A)\,\nu(B)$. -/
noncomputable def Measure.caratheodoryProductOuter (μ : Measure X) (ν : Measure Y) :
    OuterMeasure (X × Y) :=
  inducedOuterMeasure (fun x _ ↦ rectAddContent μ ν x)
    (isSetSemiring_measurableRectangles.empty_mem) addContent_empty

/-- Explicit covering infimum formula for `MeasureTheory.Measure.caratheodoryProductOuter`. -/
theorem Measure.caratheodoryProductOuter_apply (μ : Measure X) (ν : Measure Y)
    (E : Set (X × Y)) :
    μ.caratheodoryProductOuter ν E =
      ⨅ (A : ℕ → Set X) (B : ℕ → Set Y)
        (_ : ∀ n, MeasurableSet (A n)) (_ : ∀ n, MeasurableSet (B n))
        (_ : E ⊆ ⋃ n, A n ×ˢ B n), ∑' n, μ (A n) * ν (B n) := by
  have hsem := isSetSemiring_measurableRectangles (X := X) (Y := Y)
  have hext : μ.caratheodoryProductOuter ν E =
      ⨅ (t : ℕ → Set (X × Y)) (_ : ∀ n, t n ∈ measurableRectangles X Y) (_ : E ⊆ ⋃ n, t n),
        ∑' n, rectAddContent μ ν (t n) := by
    have h0 : μ.caratheodoryProductOuter ν =
        OuterMeasure.ofFunction ((rectAddContent μ ν).extend hsem)
          (by rw [AddContent.extend_eq hsem _ hsem.empty_mem, addContent_empty]) := rfl
    rw [h0, OuterMeasure.ofFunction_eq_iInf_mem _ _ (fun _ ↦ AddContent.extend_eq_top hsem _)]
    exact iInf_congr fun t ↦ iInf_congr fun ht ↦ iInf_congr fun _ ↦
      tsum_congr fun n ↦ AddContent.extend_eq hsem _ (ht n)
  rw [hext]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun A ↦ le_iInf fun B ↦ le_iInf fun hA ↦ le_iInf fun hB ↦ le_iInf fun hE ↦ ?_
    refine iInf_le_of_le (fun n ↦ A n ×ˢ B n) <|
      iInf_le_of_le (fun n ↦ ⟨A n, hA n, B n, hB n, rfl⟩) <| iInf_le_of_le hE ?_
    exact le_of_eq (tsum_congr fun n ↦ rectAddContent_prod μ ν (A n) (B n))
  · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hE ↦ ?_
    refine iInf_le_of_le (fun n ↦ Prod.fst '' t n) <|
      iInf_le_of_le (fun n ↦ Prod.snd '' t n) <|
      iInf_le_of_le (fun n ↦ measurableSet_fst_image_of_mem_rectangles (ht n)) <|
      iInf_le_of_le (fun n ↦ measurableSet_snd_image_of_mem_rectangles (ht n)) <|
      iInf_le_of_le ?_ ?_
    · refine hE.trans (iUnion_mono fun n ↦ ?_)
      rw [fst_prod_snd_eq_of_mem_rectangles (ht n)]
    · refine le_of_eq (tsum_congr fun n ↦ ?_)
      exact (rectFun_eq_image μ ν (ht n)).symm

/-- The Carathéodory product measure on $(X \times Y, \mathcal{A} \otimes \mathcal{B})$ obtained
by extending the rectangle content $(A \times B) \mapsto \mu(A)\,\nu(B)$. -/
@[expose] noncomputable def Measure.caratheodoryProduct (μ : Measure X) (ν : Measure Y) :
    Measure (X × Y) :=
  (rectAddContent μ ν).measure isSetSemiring_measurableRectangles
    (generateFrom_measurableRectangles (X := X) (Y := Y)).symm.le
    (isSigmaSubadditive_rectAddContent μ ν)

/-- Definitional unfolding of `MeasureTheory.Measure.caratheodoryProduct`. -/
theorem Measure.caratheodoryProduct_def (μ : Measure X) (ν : Measure Y) :
    μ.caratheodoryProduct ν =
      (rectAddContent μ ν).measure isSetSemiring_measurableRectangles
        (generateFrom_measurableRectangles (X := X) (Y := Y)).symm.le
        (isSigmaSubadditive_rectAddContent μ ν) :=
  rfl

/-- On every measurable subset of $X \times Y$, `MeasureTheory.Measure.caratheodoryProduct` agrees
with `MeasureTheory.Measure.caratheodoryProductOuter`. -/
theorem Measure.caratheodoryProduct_apply (μ : Measure X) (ν : Measure Y)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    μ.caratheodoryProduct ν E = μ.caratheodoryProductOuter ν E := by
  have hm : (Prod.instMeasurableSpace : MeasurableSpace (X × Y)) ≤
      (inducedOuterMeasure (fun x _ ↦ rectAddContent μ ν x)
        isSetSemiring_measurableRectangles.empty_mem addContent_empty).caratheodory :=
    fun s hs ↦ AddContent.isCaratheodory_inducedOuterMeasure isSetSemiring_measurableRectangles
      (rectAddContent μ ν) s ((generateFrom_measurableRectangles (X := X) (Y := Y)).symm.le s hs)
  have htrim := trim_measurableSet_eq
    (μ := (rectAddContent μ ν).measureCaratheodory isSetSemiring_measurableRectangles
      (isSigmaSubadditive_rectAddContent μ ν))
    hm hE
  rw [AddContent.measureCaratheodory_eq_inducedOuterMeasure] at htrim
  exact htrim

/-- Explicit covering infimum formula for `MeasureTheory.Measure.caratheodoryProduct` on
measurable sets. -/
theorem Measure.caratheodoryProduct_apply_iInf (μ : Measure X) (ν : Measure Y)
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    μ.caratheodoryProduct ν E =
      ⨅ (A : ℕ → Set X) (B : ℕ → Set Y)
        (_ : ∀ n, MeasurableSet (A n)) (_ : ∀ n, MeasurableSet (B n))
        (_ : E ⊆ ⋃ n, A n ×ˢ B n), ∑' n, μ (A n) * ν (B n) := by
  rw [Measure.caratheodoryProduct_apply μ ν hE, Measure.caratheodoryProductOuter_apply]

/-- `MeasureTheory.Measure.caratheodoryProduct` is always a product measure without any finiteness
assumptions on $\mu$ or $\nu$. -/
instance isProductMeasure_caratheodoryProduct (μ : Measure X) (ν : Measure Y) :
    IsProductMeasure μ ν (μ.caratheodoryProduct ν) where
  prod_eq A B hA hB := by
    rw [Measure.caratheodoryProduct_def]
    refine (AddContent.measure_eq (rectAddContent μ ν) isSetSemiring_measurableRectangles
      (generateFrom_measurableRectangles (X := X) (Y := Y)).symm
      (isSigmaSubadditive_rectAddContent μ ν) ⟨A, hA, B, hB, rfl⟩).trans ?_
    exact rectAddContent_prod μ ν A B

/-- When both $\mu$ and $\nu$ are $\sigma$-finite, `Measure.caratheodoryProduct` equals
`Measure.prod`. -/
theorem Measure.caratheodoryProduct_eq_prod (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] :
    μ.caratheodoryProduct ν = μ.prod ν :=
  (isProductMeasure_caratheodoryProduct μ ν).eq_prod

end CaratheodoryProduct

/-! ### 3. Completely Locally Determined Product Measure -/

section CldProduct

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

private noncomputable def cldSetFun (μ : Measure X) (ν : Measure Y) (E : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ (A : Set X) (B : Set Y) (_ : MeasurableSet A) (_ : MeasurableSet B)
    (_ : μ A < ∞) (_ : ν B < ∞), μ.caratheodoryProduct ν (E ∩ (A ×ˢ B))

private lemma cldSetFun_empty (μ : Measure X) (ν : Measure Y) :
    cldSetFun μ ν ∅ = 0 := by
  simp [cldSetFun]

private lemma le_cldSetFun {μ : Measure X} {ν : Measure Y} {E : Set (X × Y)}
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A < ∞) (hνB : ν B < ∞) :
    μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)) ≤ cldSetFun μ ν E :=
  le_iSup_of_le A <| le_iSup_of_le B <| le_iSup_of_le hA <| le_iSup_of_le hB <|
    le_iSup_of_le hμA <| le_iSup_of_le hνB le_rfl

private lemma cldSetFun_mono {μ : Measure X} {ν : Measure Y} {E₁ E₂ : Set (X × Y)}
    (h : E₁ ⊆ E₂) : cldSetFun μ ν E₁ ≤ cldSetFun μ ν E₂ :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
    iSup_le fun hμA ↦ iSup_le fun hνB ↦
      (measure_mono (inter_subset_inter_left _ h)).trans (le_cldSetFun hA hB hμA hνB)

private lemma lt_cldSetFun_iff {μ : Measure X} {ν : Measure Y} {E : Set (X × Y)} {x : ℝ≥0∞} :
    x < cldSetFun μ ν E ↔
      ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧ μ A < ∞ ∧ ν B < ∞ ∧
        x < μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)) := by
  simp only [cldSetFun, lt_iSup_iff, exists_prop]

private lemma cldSetFun_eq_iSup_subtype (μ : Measure X) (ν : Measure Y) (E : Set (X × Y)) :
    cldSetFun μ ν E =
      ⨆ (A : { A : Set X // MeasurableSet A ∧ μ A < ∞ })
        (B : { B : Set Y // MeasurableSet B ∧ ν B < ∞ }),
        μ.caratheodoryProduct ν (E ∩ (A.val ×ˢ B.val)) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
      iSup_le fun hμA ↦ iSup_le fun hνB ↦ ?_
    exact le_iSup_of_le ⟨A, hA, hμA⟩ (le_iSup_of_le ⟨B, hB, hνB⟩ le_rfl)
  · refine iSup_le fun A ↦ iSup_le fun B ↦ ?_
    exact le_cldSetFun A.property.1 B.property.1 A.property.2 B.property.2

private lemma cldSetFun_disjoint_union (μ : Measure X) (ν : Measure Y)
    {E₁ E₂ : Set (X × Y)} (hE₂ : MeasurableSet E₂)
    (hd : Disjoint E₁ E₂) :
    cldSetFun μ ν (E₁ ∪ E₂) = cldSetFun μ ν E₁ + cldSetFun μ ν E₂ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
      iSup_le fun hμA ↦ iSup_le fun hνB ↦ ?_
    rw [union_inter_distrib_right,
      measure_union (hd.mono inter_subset_left inter_subset_left) (hE₂.inter (hA.prod hB))]
    exact add_le_add (le_cldSetFun hA hB hμA hνB) (le_cldSetFun hA hB hμA hνB)
  · have hsub_pair :
        ∀ (A₁ A₂ : { A : Set X // MeasurableSet A ∧ μ A < ∞ })
          (B₁ B₂ : { B : Set Y // MeasurableSet B ∧ ν B < ∞ }),
          μ.caratheodoryProduct ν (E₁ ∩ (A₁.val ×ˢ B₁.val)) +
              μ.caratheodoryProduct ν (E₂ ∩ (A₂.val ×ˢ B₂.val)) ≤
            cldSetFun μ ν (E₁ ∪ E₂) := by
      intro A₁ A₂ B₁ B₂
      have hA : MeasurableSet (A₁.val ∪ A₂.val) := A₁.property.1.union A₂.property.1
      have hB : MeasurableSet (B₁.val ∪ B₂.val) := B₁.property.1.union B₂.property.1
      have hμA : μ (A₁.val ∪ A₂.val) < ∞ := measure_union_lt_top A₁.property.2 A₂.property.2
      have hνB : ν (B₁.val ∪ B₂.val) < ∞ := measure_union_lt_top B₁.property.2 B₂.property.2
      have h1 : E₁ ∩ (A₁.val ×ˢ B₁.val) ⊆ E₁ ∩ ((A₁.val ∪ A₂.val) ×ˢ (B₁.val ∪ B₂.val)) :=
        inter_subset_inter_right _ (prod_mono subset_union_left subset_union_left)
      have h2 : E₂ ∩ (A₂.val ×ˢ B₂.val) ⊆ E₂ ∩ ((A₁.val ∪ A₂.val) ×ˢ (B₁.val ∪ B₂.val)) :=
        inter_subset_inter_right _ (prod_mono subset_union_right subset_union_right)
      calc
        μ.caratheodoryProduct ν (E₁ ∩ (A₁.val ×ˢ B₁.val)) +
            μ.caratheodoryProduct ν (E₂ ∩ (A₂.val ×ˢ B₂.val))
          ≤ μ.caratheodoryProduct ν (E₁ ∩ ((A₁.val ∪ A₂.val) ×ˢ (B₁.val ∪ B₂.val))) +
              μ.caratheodoryProduct ν (E₂ ∩ ((A₁.val ∪ A₂.val) ×ˢ (B₁.val ∪ B₂.val))) :=
            add_le_add (measure_mono h1) (measure_mono h2)
        _ = μ.caratheodoryProduct ν ((E₁ ∪ E₂) ∩ ((A₁.val ∪ A₂.val) ×ˢ (B₁.val ∪ B₂.val))) := by
            rw [union_inter_distrib_right,
              measure_union (hd.mono inter_subset_left inter_subset_left) (hE₂.inter (hA.prod hB))]
        _ ≤ cldSetFun μ ν (E₁ ∪ E₂) := le_cldSetFun hA hB hμA hνB
    have : Nonempty { A : Set X // MeasurableSet A ∧ μ A < ∞ } :=
      ⟨⟨∅, MeasurableSet.empty, by simp⟩⟩
    have : Nonempty { B : Set Y // MeasurableSet B ∧ ν B < ∞ } :=
      ⟨⟨∅, MeasurableSet.empty, by simp⟩⟩
    rw [cldSetFun_eq_iSup_subtype, cldSetFun_eq_iSup_subtype]
    rw [ENNReal.iSup_add]
    refine iSup_le fun A₁ ↦ ?_
    rw [ENNReal.iSup_add]
    refine iSup_le fun B₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun A₂ ↦ ?_
    rw [ENNReal.add_iSup]
    exact iSup_le fun B₂ ↦ hsub_pair A₁ A₂ B₁ B₂

private lemma cldSetFun_finset_biUnion (μ : Measure X) (ν : Measure Y) {f : ℕ → Set (X × Y)}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    cldSetFun μ ν (⋃ i ∈ s, f i) = ∑ i ∈ s, cldSetFun μ ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cldSetFun_empty]
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has, ← ih]
    refine cldSetFun_disjoint_union μ ν (s.measurableSet_biUnion fun i _ ↦ hf i) ?_
    exact disjoint_iUnion₂_right.mpr fun i hi ↦ hd (by rintro rfl; exact has hi)

private lemma cldSetFun_iUnion (μ : Measure X) (ν : Measure Y) ⦃f : ℕ → Set (X × Y)⦄
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    cldSetFun μ ν (⋃ i, f i) = ∑' i, cldSetFun μ ν (f i) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
      iSup_le fun hμA ↦ iSup_le fun hνB ↦ ?_
    have hsplit : (⋃ i, f i) ∩ (A ×ˢ B) = ⋃ i, f i ∩ (A ×ˢ B) := iUnion_inter _ _
    have hdisj : Pairwise (Disjoint on fun i ↦ f i ∩ (A ×ˢ B)) :=
      fun _ _ hij ↦ (hd hij).mono inter_subset_left inter_subset_left
    rw [hsplit, measure_iUnion hdisj fun i ↦ (hf i).inter (hA.prod hB)]
    exact tsum_le_tsum fun i ↦ le_cldSetFun hA hB hμA hνB
  · rw [tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ (cldSetFun_finset_biUnion μ ν hf hd s).symm.trans_le <|
      cldSetFun_mono (iUnion₂_subset fun i _ ↦ subset_iUnion f i)

/-- The completely locally determined (c.l.d.) product measure of $\mu$ and $\nu$ on
$(X \times Y, \mathcal{A} \otimes \mathcal{B})$, obtained as the supremum of
`Measure.caratheodoryProduct` on intersections with finite-measure measurable rectangles. -/
@[expose] noncomputable def Measure.cldProduct (μ : Measure X) (ν : Measure Y) :
    Measure (X × Y) :=
  Measure.ofMeasurable
    (fun E _ ↦ ⨆ (A : Set X) (B : Set Y) (_ : MeasurableSet A) (_ : MeasurableSet B)
      (_ : μ A < ∞) (_ : ν B < ∞), μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)))
    (by exact cldSetFun_empty μ ν)
    (by exact cldSetFun_iUnion μ ν)

/-- Definitional unfolding of `MeasureTheory.Measure.cldProduct`. -/
theorem Measure.cldProduct_def (μ : Measure X) (ν : Measure Y) :
    μ.cldProduct ν = Measure.ofMeasurable
      (fun E _ ↦ ⨆ (A : Set X) (B : Set Y) (_ : MeasurableSet A) (_ : MeasurableSet B)
        (_ : μ A < ∞) (_ : ν B < ∞), μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)))
      (by exact cldSetFun_empty μ ν)
      (by exact cldSetFun_iUnion μ ν) :=
  rfl

/-- Evaluation of `MeasureTheory.Measure.cldProduct` on a measurable set $E$. -/
theorem Measure.cldProduct_apply (μ : Measure X) (ν : Measure Y) {E : Set (X × Y)}
    (hE : MeasurableSet E) :
    μ.cldProduct ν E =
      ⨆ (A : Set X) (B : Set Y) (_ : MeasurableSet A) (_ : MeasurableSet B)
        (_ : μ A < ∞) (_ : ν B < ∞), μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)) :=
  Measure.ofMeasurable_apply E hE

/-- Lower bound for `MeasureTheory.Measure.cldProduct` from any finite-measure measurable
rectangle $A \times B$. -/
theorem Measure.le_cldProduct_apply (μ : Measure X) (ν : Measure Y) {E : Set (X × Y)}
    {A : Set X} {B : Set Y} (hE : MeasurableSet E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A < ∞) (hνB : ν B < ∞) :
    μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)) ≤ μ.cldProduct ν E := by
  rw [Measure.cldProduct_apply μ ν hE]
  exact le_cldSetFun hA hB hμA hνB

/-- The completely locally determined product measure is bounded above by the Carathéodory
product measure. -/
theorem Measure.cldProduct_le_caratheodoryProduct (μ : Measure X) (ν : Measure Y) :
    μ.cldProduct ν ≤ μ.caratheodoryProduct ν := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.cldProduct_apply μ ν hE]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    iSup_le fun _ ↦ iSup_le fun _ ↦ measure_mono inter_subset_left

/-- On any measurable set $E$ contained in a measurable rectangle $A \times B$ with
$\mu(A) < \infty$ and $\nu(B) < \infty$, `Measure.cldProduct` agrees with
`Measure.caratheodoryProduct`. -/
theorem Measure.cldProduct_apply_eq_caratheodoryProduct_of_subset (μ : Measure X) (ν : Measure Y)
    {E : Set (X × Y)} {A : Set X} {B : Set Y} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hμA : μ A < ∞) (hνB : ν B < ∞) (hsub : E ⊆ A ×ˢ B) :
    μ.cldProduct ν E = μ.caratheodoryProduct ν E := by
  refine le_antisymm (Measure.cldProduct_le_caratheodoryProduct μ ν E) ?_
  calc
    μ.caratheodoryProduct ν E = μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)) := by
      rw [inter_eq_left.mpr hsub]
    _ ≤ μ.cldProduct ν E := Measure.le_cldProduct_apply μ ν hE hA hB hμA hνB

/-- The completely locally determined product measure is always semifinite. -/
instance instIsSemifiniteCldProduct (μ : Measure X) (ν : Measure Y) :
    IsSemifinite (μ.cldProduct ν) where
  exists_pos_lt_top E hE hpos := by
    rw [Measure.cldProduct_apply μ ν hE] at hpos
    obtain ⟨A, B, hA, hB, hμA, hνB, hpos'⟩ := lt_cldSetFun_iff.mp hpos
    refine ⟨E ∩ (A ×ˢ B), hE.inter (hA.prod hB), inter_subset_left, ?_, ?_⟩
    · rw [Measure.cldProduct_apply_eq_caratheodoryProduct_of_subset μ ν
        (hE.inter (hA.prod hB)) hA hB hμA hνB inter_subset_right]
      exact hpos'
    · calc
        μ.cldProduct ν (E ∩ (A ×ˢ B)) ≤ μ.caratheodoryProduct ν (E ∩ (A ×ˢ B)) :=
          Measure.cldProduct_le_caratheodoryProduct μ ν _
        _ ≤ μ.caratheodoryProduct ν (A ×ˢ B) := measure_mono inter_subset_right
        _ = μ A * ν B := (isProductMeasure_caratheodoryProduct μ ν).prod_eq hA hB
        _ < ∞ := ENNReal.mul_lt_top hμA hνB

private lemma mul_le_cldProduct_of_subset {μ : Measure X} {ν : Measure Y}
    {A A' : Set X} {B B' : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA' : MeasurableSet A') (hB' : MeasurableSet B') (hA'A : A' ⊆ A) (hB'B : B' ⊆ B)
    (hA'fin : μ A' < ∞) (hB'fin : ν B' < ∞) :
    μ A' * ν B' ≤ μ.cldProduct ν (A ×ˢ B) := by
  calc
    μ A' * ν B' = μ.caratheodoryProduct ν (A' ×ˢ B') :=
      ((isProductMeasure_caratheodoryProduct μ ν).prod_eq hA' hB').symm
    _ = μ.caratheodoryProduct ν ((A ×ˢ B) ∩ (A' ×ˢ B')) := by
      rw [prod_inter_prod, inter_eq_right.mpr hA'A, inter_eq_right.mpr hB'B]
    _ ≤ μ.cldProduct ν (A ×ˢ B) :=
      Measure.le_cldProduct_apply μ ν (hA.prod hB) hA' hB' hA'fin hB'fin

/-- Whenever both factor measures $\mu$ and $\nu$ are semifinite, `Measure.cldProduct` is a
product measure. -/
instance isProductMeasure_cldProduct (μ : Measure X) (ν : Measure Y)
    [IsSemifinite μ] [IsSemifinite ν] :
    IsProductMeasure μ ν (μ.cldProduct ν) where
  prod_eq A B hA hB := by
    have hle : μ.cldProduct ν (A ×ˢ B) ≤ μ A * ν B :=
      (Measure.cldProduct_le_caratheodoryProduct μ ν _).trans_eq
        ((isProductMeasure_caratheodoryProduct μ ν).prod_eq hA hB)
    refine le_antisymm hle ?_
    rcases eq_or_ne (μ A) 0 with hμ0 | hμ0
    · simp [hμ0]
    rcases eq_or_ne (ν B) 0 with hν0 | hν0
    · simp [hν0]
    have hμ_pos : 0 < μ A := pos_iff_ne_zero.mpr hμ0
    have hν_pos : 0 < ν B := pos_iff_ne_zero.mpr hν0
    rcases eq_or_lt_of_le (le_top : μ A ≤ ∞) with hμtop | hμfin
    · obtain ⟨B', hB', hB'B, hB'pos, hB'fin⟩ := IsSemifinite.exists_pos_lt_top hB hν_pos
      rw [hμtop, ENNReal.top_mul hν0]
      refine le_of_forall_lt fun K hK ↦ ?_
      obtain ⟨A', hA', hA'A, hMA', hA'fin⟩ :=
        IsSemifinite.exists_lt_measure_lt_top hA hμtop (ENNReal.div_lt_top hK.ne hB'pos.ne')
      have hK_lt : K < μ A' * ν B' := by
        calc
          K = ν B' * (K / ν B') := (ENNReal.mul_div_cancel hB'pos.ne' hB'fin.ne).symm
          _ < ν B' * μ A' := ENNReal.mul_lt_mul_right hB'pos.ne' hB'fin.ne hMA'
          _ = μ A' * ν B' := mul_comm _ _
      exact hK_lt.trans_le (mul_le_cldProduct_of_subset hA hB hA' hB' hA'A hB'B hA'fin hB'fin)
    · rcases eq_or_lt_of_le (le_top : ν B ≤ ∞) with hνtop | hνfin
      · obtain ⟨A', hA', hA'A, hA'pos, hA'fin⟩ := IsSemifinite.exists_pos_lt_top hA hμ_pos
        rw [hνtop, ENNReal.mul_top hμ0]
        refine le_of_forall_lt fun K hK ↦ ?_
        obtain ⟨B', hB', hB'B, hMB', hB'fin⟩ :=
          IsSemifinite.exists_lt_measure_lt_top hB hνtop (ENNReal.div_lt_top hK.ne hA'pos.ne')
        have hK_lt : K < μ A' * ν B' := by
          calc
            K = (K / μ A') * μ A' := (ENNReal.div_mul_cancel hA'pos.ne' hA'fin.ne).symm
            _ < ν B' * μ A' := ENNReal.mul_lt_mul_left hA'pos.ne' hA'fin.ne hMB'
            _ = μ A' * ν B' := mul_comm _ _
        exact hK_lt.trans_le (mul_le_cldProduct_of_subset hA hB hA' hB' hA'A hB'B hA'fin hB'fin)
      · rw [Measure.cldProduct_apply_eq_caratheodoryProduct_of_subset μ ν (hA.prod hB) hA hB
          hμfin hνfin Subset.rfl]
        exact ((isProductMeasure_caratheodoryProduct μ ν).prod_eq hA hB).symm.le

/-- When both $\mu$ and $\nu$ are $\sigma$-finite, `Measure.cldProduct` equals `Measure.prod`. -/
theorem Measure.cldProduct_eq_prod (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] :
    μ.cldProduct ν = μ.prod ν :=
  (isProductMeasure_cldProduct μ ν).eq_prod

end CldProduct

/-! ### 4. Finite-Measure Base Case and Semifiniteness Sharpness -/

section BaseAndSharpness

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]

/-- For finite measures $\mu$ and $\nu$, `Measure.cldProduct` agrees with
`Measure.caratheodoryProduct`. -/
theorem Measure.cldProduct_eq_caratheodoryProduct_of_isFiniteMeasure
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.cldProduct ν = μ.caratheodoryProduct ν := by
  ext E hE
  exact Measure.cldProduct_apply_eq_caratheodoryProduct_of_subset μ ν hE
    MeasurableSet.univ MeasurableSet.univ (measure_lt_top μ univ) (measure_lt_top ν univ)
    (by rw [univ_prod_univ]; exact subset_univ E)

/-- For finite measures $\mu$ and $\nu$, `Measure.cldProduct` agrees with `Measure.prod`. -/
theorem Measure.cldProduct_eq_prod_of_isFiniteMeasure
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.cldProduct ν = μ.prod ν :=
  Measure.cldProduct_eq_prod μ ν

/-- When one factor is the purely infinite top measure $\top$, its c.l.d. product with any
measure $\nu$ vanishes identically. -/
theorem Measure.cldProduct_top_eq_zero (μ : Measure X) (ν : Measure Y) (hμ : μ = ⊤) :
    μ.cldProduct ν = 0 := by
  subst hμ
  ext E hE
  rw [Measure.cldProduct_apply _ _ hE, FunLike.coe_zero, Pi.zero_apply]
  refine le_antisymm (iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    iSup_le fun hμA ↦ iSup_le fun _ ↦ ?_) zero_le
  have hA0 : A = ∅ := by
    by_contra hAne
    have hne : A.Nonempty := ne_empty_iff_nonempty.mp hAne
    exact absurd (OuterMeasure.top_apply hne) hμA.ne
  simp [hA0]

/-- Sharpness of semifiniteness: when `X` is nonempty and $\nu$ has a measurable set of
positive measure, `(⊤ : Measure X).cldProduct ν` is not a product measure. -/
theorem not_isProductMeasure_cldProduct_top [Nonempty X] (ν : Measure Y)
    (hν : ∃ B, MeasurableSet B ∧ 0 < ν B) :
    ¬ IsProductMeasure (⊤ : Measure X) ν ((⊤ : Measure X).cldProduct ν) := by
  intro hprod
  rcases hν with ⟨B, hB, hνB⟩
  have hval := hprod.prod_eq MeasurableSet.univ hB
  rw [Measure.cldProduct_top_eq_zero (⊤ : Measure X) ν rfl, FunLike.coe_zero,
    Pi.zero_apply] at hval
  have huniv : (⊤ : Measure X) univ = ∞ := OuterMeasure.top_apply univ_nonempty
  rw [huniv, ENNReal.top_mul hνB.ne'] at hval
  exact ENNReal.zero_ne_top hval

end BaseAndSharpness

end MeasureTheory
