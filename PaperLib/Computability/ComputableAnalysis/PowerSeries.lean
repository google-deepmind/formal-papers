/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Computability.ComputableAnalysis.BanachMazur

import Mathlib.Analysis.Analytic.RadiusLiminf

/-!
# Computable Complex Representation and Effective Power Series Convergence

This module develops Type-Two Effectivity over the complex numbers `ℂ`, complex power series
convergence and Cauchy--Hadamard radius bridges, and the effective uniform convergence criterion
for complex power series on closed disks and compact subsets, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Complex Cauchy representation**: `PaperLib.Computability.cauchyRepComplex` via `evenSubseq`
  and `oddSubseq` into `cauchyRepReal`, computability of real/imaginary parts, pairing, real
  embedding, rationals, imaginary unit `Complex.I`, negation, addition, subtraction,
  multiplication, and rational-approximation characterizations of single and double computable
  complex sequences.
- **Power series convergence and Cauchy--Hadamard radius bridges**:
  `PaperLib.Computability.powerSeriesPartialSum`, `PaperLib.Computability.PowerSeriesConvergesAt`,
  Cauchy-sequence and summability bridges, term-vanishing necessity, and convergence/divergence
  inside/outside `(FormalMultilinearSeries.ofScalars ℂ a).radius`.
- **Effective convergence and effective power series convergence criterion**:
  `PaperLib.Computability.EffectivelyConvergesTo`,
  `PaperLib.Computability.EffectivelyUniformlyConvergesOn`, computable-limit preservation under
  `cauchyRepReal` and `cauchyRepComplex`, and the Pour-El & Richards / Weihrauch effective
  convergence criterion on closed disks and compact subsets of the disk of radius `R`.

## Main definitions

- `PaperLib.Computability.cauchyRepComplex`: standard Cauchy representation of `ℂ` via
  interleaved rapid rational Cauchy names for real and imaginary parts.
- `PaperLib.Computability.powerSeriesPartialSum`, `PaperLib.Computability.PowerSeriesConvergesAt`:
  partial sums and pointwise convergence of complex power series.
- `PaperLib.Computability.EffectivelyConvergesTo`,
  `PaperLib.Computability.EffectivelyUniformlyConvergesOn`: effective dyadic convergence for
  sequences and function sequences on pseudo-metric spaces.

## Main results

- `PaperLib.Computability.isComputableMap_cauchyRepComplex_iff`,
  `PaperLib.Computability.isComputablePoint_cauchyRepComplex_iff`,
  `PaperLib.Computability.isComputableMap_nat_cauchyRepComplex_iff`,
  `PaperLib.Computability.isComputableMap_nat_prod_cauchyRepComplex_iff`: coordinatewise and
  rational-approximation characterizations of computable maps and sequences into `ℂ`.
- `PaperLib.Computability.isComputableMap_complexRe`,
  `PaperLib.Computability.isComputableMap_complexIm`,
  `PaperLib.Computability.isComputableMap_complexMk`,
  `PaperLib.Computability.isComputableMap_complexOfReal`,
  `PaperLib.Computability.isComputablePoint_cauchyRepComplex_rat`,
  `PaperLib.Computability.isComputablePoint_cauchyRepComplex_I`,
  `PaperLib.Computability.isComputablePoint_cauchyRepComplex_rat_add_mul_I`,
  `PaperLib.Computability.exists_not_isComputablePoint_cauchyRepComplex`,
  `PaperLib.Computability.isComputableMap_complexNeg`,
  `PaperLib.Computability.isComputableMap_complexAdd`,
  `PaperLib.Computability.isComputableMap_complexSub`,
  `PaperLib.Computability.isComputableMap_complexMul`: computability of complex field operations
  and non-computable complex witness.
- `PaperLib.Computability.powerSeriesConvergesAt_iff_cauchySeq`,
  `PaperLib.Computability.PowerSeriesConvergesAt.of_summable`,
  `PaperLib.Computability.PowerSeriesConvergesAt.tendsto_term_zero`,
  `PaperLib.Computability.PowerSeriesConvergesAt.le_radius`,
  `PaperLib.Computability.powerSeriesConvergesAt_of_lt_radius`,
  `PaperLib.Computability.not_powerSeriesConvergesAt_of_radius_lt`: Cauchy--Hadamard radius
  bridges for complex power series.
- `PaperLib.Computability.EffectivelyConvergesTo.isComputablePoint_cauchyRepReal`,
  `PaperLib.Computability.EffectivelyConvergesTo.isComputablePoint_cauchyRepComplex`,
  `PaperLib.Computability.EffectivelyUniformlyConvergesOn.tendstoUniformlyOn`,
  `PaperLib.Computability.effective_powerSeries_uniformConvergence_closedBall`,
  `PaperLib.Computability.effective_powerSeries_uniformConvergence_of_isCompact`: effective limit
  preservation and the effective uniform convergence criterion on closed disks and compact subsets.

## References

- M. B. Pour-El and J. I. Richards, *Computability in Analysis and Physics*, Perspectives in
  Mathematical Logic, Springer-Verlag, Berlin, 1989, Theorem 2.3.4,
  doi:10.1007/978-3-662-21717-7.
- K. Weihrauch, *Computable Analysis: An Introduction*, Springer-Verlag, Berlin, 2000, Section 6.2,
  ISBN 978-3-540-66817-6.
* Antonio Joaquim Fernandes, *Equivalence of Halting Problem to Convergence of Power Series*,
  arXiv:2509.16270 (2025) (source licensed under CC BY 4.0).

## Tags

computable analysis, Type-Two Effectivity, Cauchy representation, complex power series,
Cauchy-Hadamard radius, effective uniform convergence
-/

public section

open scoped Topology NNReal ENNReal

open Computability Weihrauch

namespace PaperLib.Computability

/-! ### Complex Cauchy representation and computable field operations -/

section ComplexRepresentation

/-- The standard Cauchy representation $\rho_{\mathbb{C}}$ of $\mathbb{C}$, encoding real and
imaginary parts along `evenSubseq` and `oddSubseq` via `cauchyRepReal`. -/
noncomputable def cauchyRepComplex : Representation ℂ where
  toPFun w :=
    ⟨evenSubseq w ∈ cauchyRepReal.dom ∧ oddSubseq w ∈ cauchyRepReal.dom,
      fun h ↦ ⟨cauchyRepReal.eval (evenSubseq w) h.1, cauchyRepReal.eval (oddSubseq w) h.2⟩⟩
  surjective z := by
    obtain ⟨u, hu⟩ := cauchyRepReal.exists_isName z.re
    obtain ⟨v, hv⟩ := cauchyRepReal.exists_isName z.im
    have hu' : cauchyRepReal.IsName (evenSubseq (interleaveSeq u v)) z.re := by
      rwa [evenSubseq_interleaveSeq]
    have hv' : cauchyRepReal.IsName (oddSubseq (interleaveSeq u v)) z.im := by
      rwa [oddSubseq_interleaveSeq]
    exact ⟨interleaveSeq u v, ⟨hu'.mem_dom, hv'.mem_dom⟩,
      Complex.ext (hu'.eval_eq _) (hv'.eval_eq _)⟩

/-- Domain characterization for `cauchyRepComplex`. -/
@[grind =]
theorem dom_cauchyRepComplex_iff {w : ℕ → ℕ} :
    (cauchyRepComplex w).Dom ↔
      evenSubseq w ∈ cauchyRepReal.dom ∧ oddSubseq w ∈ cauchyRepReal.dom :=
  Iff.rfl

/-- A stream `w : ℕ → ℕ` is a `cauchyRepComplex`-name of `z : ℂ` iff `evenSubseq w` is a
`cauchyRepReal`-name of `z.re` and `oddSubseq w` is a `cauchyRepReal`-name of `z.im`. -/
@[grind =]
theorem mem_cauchyRepComplex_iff {w : ℕ → ℕ} {z : ℂ} :
    z ∈ cauchyRepComplex w ↔
      z.re ∈ cauchyRepReal (evenSubseq w) ∧ z.im ∈ cauchyRepReal (oddSubseq w) := by
  change (∃ h : evenSubseq w ∈ cauchyRepReal.dom ∧ oddSubseq w ∈ cauchyRepReal.dom,
    (⟨cauchyRepReal.eval (evenSubseq w) h.1, cauchyRepReal.eval (oddSubseq w) h.2⟩ : ℂ) = z) ↔
    cauchyRepReal.IsName (evenSubseq w) z.re ∧ cauchyRepReal.IsName (oddSubseq w) z.im
  refine ⟨fun ⟨h, hz⟩ ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · rw [← hz]
    exact ⟨cauchyRepReal.isName_eval h.1, cauchyRepReal.isName_eval h.2⟩
  · exact ⟨⟨hre.mem_dom, him.mem_dom⟩, Complex.ext (hre.eval_eq _) (him.eval_eq _)⟩

/-- The real-part projection `Complex.re : ℂ → ℝ` is `(cauchyRepComplex, cauchyRepReal)`-computable.
-/
theorem isComputableMap_complexRe :
    IsComputableMap cauchyRepComplex cauchyRepReal ((Complex.re : ℂ → ℝ) : ℂ →. ℝ) := by
  have heven : Computable (fun n : ℕ ↦ 2 * n) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  refine isComputableMap_iff.mpr ⟨fun w ↦ Part.some (evenSubseq w),
    isType2Computable_precomp heven, isRealizer_lift_iff.mpr fun w z hzw ↦ ?_⟩
  exact ⟨evenSubseq w, Part.mem_some _, (mem_cauchyRepComplex_iff.mp hzw).1⟩

/-- The imaginary-part projection `Complex.im : ℂ → ℝ` is
`(cauchyRepComplex, cauchyRepReal)`-computable. -/
theorem isComputableMap_complexIm :
    IsComputableMap cauchyRepComplex cauchyRepReal ((Complex.im : ℂ → ℝ) : ℂ →. ℝ) := by
  have hodd : Computable (fun n : ℕ ↦ 2 * n + 1) :=
    Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
  refine isComputableMap_iff.mpr ⟨fun w ↦ Part.some (oddSubseq w),
    isType2Computable_precomp hodd, isRealizer_lift_iff.mpr fun w z hzw ↦ ?_⟩
  exact ⟨oddSubseq w, Part.mem_some _, (mem_cauchyRepComplex_iff.mp hzw).2⟩

/-- Pairing real and imaginary parts `(x, y) ↦ ⟨x, y⟩` is
`(cauchyRepReal.prod cauchyRepReal, cauchyRepComplex)`-computable. -/
theorem isComputableMap_complexMk :
    IsComputableMap (cauchyRepReal.prod cauchyRepReal) cauchyRepComplex
      (((fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) : ℝ × ℝ → ℂ) : ℝ × ℝ →. ℂ) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w p hpw ↦ ⟨w, Part.mem_some w, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Representation.mem_prod_iff.mp hpw
  exact mem_cauchyRepComplex_iff.mpr ⟨h1, h2⟩

/-- Universal property of `cauchyRepComplex` for computable total maps: `f : Z → ℂ` is
`(δZ, cauchyRepComplex)`-computable iff both `z ↦ (f z).re` and `z ↦ (f z).im` are
`(δZ, cauchyRepReal)`-computable. -/
theorem isComputableMap_cauchyRepComplex_iff {Z : Type*} {δZ : Representation Z} {f : Z → ℂ} :
    IsComputableMap δZ cauchyRepComplex (f : Z →. ℂ) ↔
      IsComputableMap δZ cauchyRepReal (((fun z : Z ↦ (f z).re) : Z → ℝ) : Z →. ℝ) ∧
        IsComputableMap δZ cauchyRepReal (((fun z : Z ↦ (f z).im) : Z → ℝ) : Z →. ℝ) := by
  refine ⟨fun hf ↦ ⟨isComputableMap_complexRe.comp_total hf,
      isComputableMap_complexIm.comp_total hf⟩,
    fun ⟨hre, him⟩ ↦ ?_⟩
  have hcomp := isComputableMap_complexMk.comp_total (hre.prodMk_total him)
  have heq : ((fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ∘ fun z : Z ↦ ((f z).re, (f z).im)) = f :=
    funext fun z ↦ Complex.ext rfl rfl
  rwa [heq] at hcomp

/-- A complex number `z : ℂ` is `cauchyRepComplex`-computable iff both `z.re` and `z.im` are
`cauchyRepReal`-computable. -/
theorem isComputablePoint_cauchyRepComplex_iff {z : ℂ} :
    cauchyRepComplex.IsComputablePoint z ↔
      cauchyRepReal.IsComputablePoint z.re ∧ cauchyRepReal.IsComputablePoint z.im := by
  refine ⟨fun hz ↦ ⟨isComputableMap_complexRe.isComputablePoint_apply hz,
      isComputableMap_complexIm.isComputablePoint_apply hz⟩,
    fun ⟨hre, him⟩ ↦ ?_⟩
  have hconst : IsComputableMap Representation.natRep cauchyRepComplex
      (((fun _ : ℕ ↦ z) : ℕ → ℂ) : ℕ →. ℂ) :=
    isComputableMap_cauchyRepComplex_iff.mpr
      ⟨IsComputableMap.const Representation.natRep hre,
        IsComputableMap.const Representation.natRep him⟩
  exact hconst.isComputablePoint_apply (Representation.isComputablePoint_natRep 0)

private lemma isComputablePoint_cauchyRepReal_zero :
    cauchyRepReal.IsComputablePoint (0 : ℝ) := by
  have h := isComputablePoint_cauchyRepReal_rat 0
  rwa [Rat.cast_zero] at h

private lemma isComputablePoint_cauchyRepReal_one :
    cauchyRepReal.IsComputablePoint (1 : ℝ) := by
  have h := isComputablePoint_cauchyRepReal_rat 1
  rwa [Rat.cast_one] at h

/-- The canonical real-to-complex embedding `Complex.ofReal : ℝ → ℂ` is
`(cauchyRepReal, cauchyRepComplex)`-computable. -/
theorem isComputableMap_complexOfReal :
    IsComputableMap cauchyRepReal cauchyRepComplex ((Complex.ofReal : ℝ → ℂ) : ℝ →. ℂ) :=
  isComputableMap_cauchyRepComplex_iff.mpr
    ⟨IsComputableMap.id cauchyRepReal,
      IsComputableMap.const cauchyRepReal isComputablePoint_cauchyRepReal_zero⟩

/-- Every rational number `(q : ℂ)` is a `cauchyRepComplex`-computable point. -/
theorem isComputablePoint_cauchyRepComplex_rat (q : ℚ) :
    cauchyRepComplex.IsComputablePoint (q : ℂ) := by
  rw [isComputablePoint_cauchyRepComplex_iff, Complex.ratCast_re, Complex.ratCast_im]
  exact ⟨isComputablePoint_cauchyRepReal_rat q, isComputablePoint_cauchyRepReal_zero⟩

/-- The imaginary unit `Complex.I` is a `cauchyRepComplex`-computable point. -/
theorem isComputablePoint_cauchyRepComplex_I :
    cauchyRepComplex.IsComputablePoint Complex.I := by
  rw [isComputablePoint_cauchyRepComplex_iff, Complex.I_re, Complex.I_im]
  exact ⟨isComputablePoint_cauchyRepReal_zero, isComputablePoint_cauchyRepReal_one⟩

/-- Every rational-coordinate complex number `(q₁ : ℂ) + (q₂ : ℂ) * Complex.I` is
`cauchyRepComplex`-computable. -/
theorem isComputablePoint_cauchyRepComplex_rat_add_mul_I (q₁ q₂ : ℚ) :
    cauchyRepComplex.IsComputablePoint ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) := by
  rw [isComputablePoint_cauchyRepComplex_iff]
  have hre : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I).re = (q₁ : ℝ) := by simp
  have him : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I).im = (q₂ : ℝ) := by simp
  rw [hre, him]
  exact ⟨isComputablePoint_cauchyRepReal_rat q₁, isComputablePoint_cauchyRepReal_rat q₂⟩

private theorem exists_isComputablePoint_cauchyRepComplex :
    ∃ z : ℂ, cauchyRepComplex.IsComputablePoint z := by
  refine ⟨0, ?_⟩
  have h := isComputablePoint_cauchyRepComplex_rat 0
  rwa [Rat.cast_zero] at h

/-- Negative non-tautology witness: there exists a complex number that is not
`cauchyRepComplex`-computable. -/
theorem exists_not_isComputablePoint_cauchyRepComplex :
    ∃ z : ℂ, ¬ cauchyRepComplex.IsComputablePoint z := by
  obtain ⟨x, hx⟩ := exists_not_isComputablePoint_cauchyRepReal
  exact ⟨(x : ℂ), fun h ↦ hx (isComputablePoint_cauchyRepComplex_iff.mp h).1⟩

/-- Complex negation `z ↦ -z` is `(cauchyRepComplex, cauchyRepComplex)`-computable. -/
theorem isComputableMap_complexNeg :
    IsComputableMap cauchyRepComplex cauchyRepComplex (((- ·) : ℂ → ℂ) : ℂ →. ℂ) :=
  isComputableMap_cauchyRepComplex_iff.mpr
    ⟨isComputableMap_realNeg.comp_total isComputableMap_complexRe,
      isComputableMap_realNeg.comp_total isComputableMap_complexIm⟩

/-- Complex addition `(z, w) ↦ z + w` is
`(cauchyRepComplex.prod cauchyRepComplex, cauchyRepComplex)`-computable. -/
theorem isComputableMap_complexAdd :
    IsComputableMap (cauchyRepComplex.prod cauchyRepComplex) cauchyRepComplex
      (((fun zw : ℂ × ℂ ↦ zw.1 + zw.2) : ℂ × ℂ → ℂ) : ℂ × ℂ →. ℂ) := by
  have h1 := isComputableMap_fst cauchyRepComplex cauchyRepComplex
  have h2 := isComputableMap_snd cauchyRepComplex cauchyRepComplex
  exact isComputableMap_cauchyRepComplex_iff.mpr
    ⟨isComputableMap_realAdd.comp_total
        ((isComputableMap_complexRe.comp_total h1).prodMk_total
          (isComputableMap_complexRe.comp_total h2)),
      isComputableMap_realAdd.comp_total
        ((isComputableMap_complexIm.comp_total h1).prodMk_total
          (isComputableMap_complexIm.comp_total h2))⟩

/-- Complex subtraction `(z, w) ↦ z - w` is
`(cauchyRepComplex.prod cauchyRepComplex, cauchyRepComplex)`-computable. -/
theorem isComputableMap_complexSub :
    IsComputableMap (cauchyRepComplex.prod cauchyRepComplex) cauchyRepComplex
      (((fun zw : ℂ × ℂ ↦ zw.1 - zw.2) : ℂ × ℂ → ℂ) : ℂ × ℂ →. ℂ) := by
  have h1 := isComputableMap_fst cauchyRepComplex cauchyRepComplex
  have h2 := isComputableMap_snd cauchyRepComplex cauchyRepComplex
  exact isComputableMap_cauchyRepComplex_iff.mpr
    ⟨isComputableMap_realSub.comp_total
        ((isComputableMap_complexRe.comp_total h1).prodMk_total
          (isComputableMap_complexRe.comp_total h2)),
      isComputableMap_realSub.comp_total
        ((isComputableMap_complexIm.comp_total h1).prodMk_total
          (isComputableMap_complexIm.comp_total h2))⟩

/-- Complex multiplication `(z, w) ↦ z * w` is
`(cauchyRepComplex.prod cauchyRepComplex, cauchyRepComplex)`-computable. -/
theorem isComputableMap_complexMul :
    IsComputableMap (cauchyRepComplex.prod cauchyRepComplex) cauchyRepComplex
      (((fun zw : ℂ × ℂ ↦ zw.1 * zw.2) : ℂ × ℂ → ℂ) : ℂ × ℂ →. ℂ) := by
  have h1 := isComputableMap_fst cauchyRepComplex cauchyRepComplex
  have h2 := isComputableMap_snd cauchyRepComplex cauchyRepComplex
  have hre1 := isComputableMap_complexRe.comp_total h1
  have him1 := isComputableMap_complexIm.comp_total h1
  have hre2 := isComputableMap_complexRe.comp_total h2
  have him2 := isComputableMap_complexIm.comp_total h2
  refine isComputableMap_cauchyRepComplex_iff.mpr ⟨?_, ?_⟩
  · have h := isComputableMap_realSub.comp_total
      ((isComputableMap_realMul.comp_total (hre1.prodMk_total hre2)).prodMk_total
        (isComputableMap_realMul.comp_total (him1.prodMk_total him2)))
    have heq : (((fun p : ℝ × ℝ ↦ p.1 - p.2) ∘
        fun zw : ℂ × ℂ ↦
          (((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘
              fun zw : ℂ × ℂ ↦ ((Complex.re ∘ Prod.fst) zw, (Complex.re ∘ Prod.snd) zw)) zw,
            ((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘
              fun zw : ℂ × ℂ ↦ ((Complex.im ∘ Prod.fst) zw, (Complex.im ∘ Prod.snd) zw)) zw)) :
        ℂ × ℂ → ℝ) = fun zw : ℂ × ℂ ↦ (zw.1 * zw.2).re :=
      funext fun zw ↦ (Complex.mul_re zw.1 zw.2).symm
    rwa [heq] at h
  · have h := isComputableMap_realAdd.comp_total
      ((isComputableMap_realMul.comp_total (hre1.prodMk_total him2)).prodMk_total
        (isComputableMap_realMul.comp_total (him1.prodMk_total hre2)))
    have heq : (((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        fun zw : ℂ × ℂ ↦
          (((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘
              fun zw : ℂ × ℂ ↦ ((Complex.re ∘ Prod.fst) zw, (Complex.im ∘ Prod.snd) zw)) zw,
            ((fun p : ℝ × ℝ ↦ p.1 * p.2) ∘
              fun zw : ℂ × ℂ ↦ ((Complex.im ∘ Prod.fst) zw, (Complex.re ∘ Prod.snd) zw)) zw)) :
        ℂ × ℂ → ℝ) = fun zw : ℂ × ℂ ↦ (zw.1 * zw.2).im :=
      funext fun zw ↦ (Complex.mul_im zw.1 zw.2).symm
    rwa [heq] at h

/-- Characterization of `(Representation.natRep, cauchyRepComplex)`-computable complex sequences
`a : ℕ → ℂ` via computable rational real and imaginary approximation families
`μRe μIm : ℕ → ℕ → ℚ` satisfying `‖a n - (μRe n ℓ + μIm n ℓ * Complex.I)‖ ≤ 2 ^ (-(ℓ : ℤ))`. -/
theorem isComputableMap_nat_cauchyRepComplex_iff {a : ℕ → ℂ} :
    IsComputableMap Representation.natRep cauchyRepComplex (a : ℕ →. ℂ) ↔
      ∃ μRe μIm : ℕ → ℕ → ℚ, Computable₂ μRe ∧ Computable₂ μIm ∧
        ∀ n ℓ : ℕ, ‖a n - ((μRe n ℓ : ℂ) + (μIm n ℓ : ℂ) * Complex.I)‖ ≤
          (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rw [isComputableMap_cauchyRepComplex_iff, isComputableMap_nat_cauchyRepReal_iff,
    isComputableMap_nat_cauchyRepReal_iff]
  refine ⟨fun ⟨⟨νRe, hνRe, hbRe⟩, ⟨νIm, hνIm, hbIm⟩⟩ ↦ ?_,
    fun ⟨μRe, μIm, hμRe, hμIm, hbnd⟩ ↦ ⟨⟨μRe, hμRe, fun n ℓ ↦ ?_⟩, ⟨μIm, hμIm, fun n ℓ ↦ ?_⟩⟩⟩
  · let μRe : ℕ → ℕ → ℚ := fun n ℓ ↦ νRe n (ℓ + 1)
    let μIm : ℕ → ℕ → ℚ := fun n ℓ ↦ νIm n (ℓ + 1)
    have hμRe : Computable₂ μRe :=
      (hνRe.comp Computable.fst (Computable.succ.comp Computable.snd)).to₂
    have hμIm : Computable₂ μIm :=
      (hνIm.comp Computable.fst (Computable.succ.comp Computable.snd)).to₂
    refine ⟨μRe, μIm, hμRe, hμIm, fun n ℓ ↦ ?_⟩
    have hdecomp : a n - ((μRe n ℓ : ℂ) + (μIm n ℓ : ℂ) * Complex.I) =
        (((a n).re - (μRe n ℓ : ℝ) : ℝ) : ℂ) +
          (((a n).im - (μIm n ℓ : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have htri : ‖a n - ((μRe n ℓ : ℂ) + (μIm n ℓ : ℂ) * Complex.I)‖ ≤
        |(a n).re - (μRe n ℓ : ℝ)| + |(a n).im - (μIm n ℓ : ℝ)| := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans_eq ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      rfl
    have h1 := hbRe n (ℓ + 1)
    have h2 := hbIm n (ℓ + 1)
    have hsum : (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [show -((ℓ + 1 : ℕ) : ℤ) = -(ℓ : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    exact htri.trans ((add_le_add h1 h2).trans_eq hsum)
  · have hre_eq : (a n).re - (μRe n ℓ : ℝ) =
        (a n - ((μRe n ℓ : ℂ) + (μIm n ℓ : ℂ) * Complex.I)).re := by
      simp
    rw [hre_eq]
    exact (Complex.abs_re_le_norm _).trans (hbnd n ℓ)
  · have him_eq : (a n).im - (μIm n ℓ : ℝ) =
        (a n - ((μRe n ℓ : ℂ) + (μIm n ℓ : ℂ) * Complex.I)).im := by
      simp
    rw [him_eq]
    exact (Complex.abs_im_le_norm _).trans (hbnd n ℓ)

/-- Characterization of `(Representation.natRep.prod Representation.natRep, cauchyRepComplex)`-
computable double complex sequences `a : ℕ → ℕ → ℂ` via computable rational approximation families
`μRe μIm : ℕ → ℕ → ℕ → ℚ`. -/
theorem isComputableMap_nat_prod_cauchyRepComplex_iff {a : ℕ → ℕ → ℂ} :
    IsComputableMap (Representation.natRep.prod Representation.natRep) cauchyRepComplex
      ((Function.uncurry a : ℕ × ℕ → ℂ) : ℕ × ℕ →. ℂ) ↔
      ∃ μRe μIm : ℕ → ℕ → ℕ → ℚ,
        Computable (fun p : ℕ × ℕ × ℕ ↦ μRe p.1 p.2.1 p.2.2) ∧
        Computable (fun p : ℕ × ℕ × ℕ ↦ μIm p.1 p.2.1 p.2.2) ∧
        ∀ e n ℓ : ℕ, ‖a e n - ((μRe e n ℓ : ℂ) + (μIm e n ℓ : ℂ) * Complex.I)‖ ≤
          (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  refine ⟨fun ha ↦ ?_, fun ⟨μRe, μIm, hμRe, hμIm, hbnd⟩ ↦ ?_⟩
  · obtain ⟨νRe, νIm, hνRe, hνIm, hbnd₀⟩ :=
      isComputableMap_nat_cauchyRepComplex_iff.mp (ha.comp_total isComputableMap_natUnpair)
    refine ⟨fun e n ℓ ↦ νRe (Nat.pair e n) ℓ, fun e n ℓ ↦ νIm (Nat.pair e n) ℓ,
      hνRe.comp (Primrec₂.natPair.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd),
      hνIm.comp (Primrec₂.natPair.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd),
      fun e n ℓ ↦ ?_⟩
    simpa [Function.comp_apply, Function.uncurry] using hbnd₀ (Nat.pair e n) ℓ
  · have hμRe₀ : Computable₂ (fun s ℓ : ℕ ↦ μRe s.unpair.1 s.unpair.2 ℓ) :=
      (hμRe.comp ((Computable.fst.comp (Computable.unpair.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.unpair.comp Computable.fst)).pair Computable.snd))).to₂
    have hμIm₀ : Computable₂ (fun s ℓ : ℕ ↦ μIm s.unpair.1 s.unpair.2 ℓ) :=
      (hμIm.comp ((Computable.fst.comp (Computable.unpair.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.unpair.comp Computable.fst)).pair Computable.snd))).to₂
    have hseq1 : IsComputableMap Representation.natRep cauchyRepComplex
        (((fun s : ℕ ↦ a s.unpair.1 s.unpair.2) : ℕ → ℂ) : ℕ →. ℂ) :=
      isComputableMap_nat_cauchyRepComplex_iff.mpr
        ⟨fun s ℓ ↦ μRe s.unpair.1 s.unpair.2 ℓ, fun s ℓ ↦ μIm s.unpair.1 s.unpair.2 ℓ,
          hμRe₀, hμIm₀, fun s ℓ ↦ hbnd s.unpair.1 s.unpair.2 ℓ⟩
    have hcomp := hseq1.comp_total isComputableMap_natPair
    have heq : ((fun s : ℕ ↦ a s.unpair.1 s.unpair.2) ∘ fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) =
        Function.uncurry a := by
      ext ⟨e, n⟩
      simp
    rwa [heq] at hcomp

end ComplexRepresentation

/-! ### Complex power series convergence and effective uniform convergence -/

section PowerSeriesConvergence

/-- The `N`-th partial sum `S_N(z) = ∑_{n=0}^N a_n z^n` of a complex power series with coefficient
sequence `a : ℕ → ℂ`. -/
@[expose]
def powerSeriesPartialSum (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), a n * z ^ n

/-- At truncation index `N = 0`, `powerSeriesPartialSum a 0 z = a 0`. -/
@[simp, grind =]
theorem powerSeriesPartialSum_zero_index (a : ℕ → ℂ) (z : ℂ) :
    powerSeriesPartialSum a 0 z = a 0 := by
  simp [powerSeriesPartialSum]

/-- Recurrence for `powerSeriesPartialSum` at `N + 1`. -/
@[simp, grind =]
theorem powerSeriesPartialSum_succ (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    powerSeriesPartialSum a (N + 1) z =
      powerSeriesPartialSum a N z + a (N + 1) * z ^ (N + 1) := by
  simp [powerSeriesPartialSum, Finset.sum_range_succ]

/-- At `z = 0`, every partial sum `powerSeriesPartialSum a N 0` equals `a 0`. -/
@[simp, grind =]
theorem powerSeriesPartialSum_at_zero (a : ℕ → ℂ) (N : ℕ) :
    powerSeriesPartialSum a N 0 = a 0 := by
  induction N with
  | zero => simp
  | succ N ih => simp [ih]

/-- A complex power series with coefficients `a : ℕ → ℂ` converges at `z : ℂ` if its sequence of
partial sums `N ↦ powerSeriesPartialSum a N z` converges in `ℂ` as `N → ∞`. -/
@[expose]
def PowerSeriesConvergesAt (a : ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto (fun N : ℕ ↦ powerSeriesPartialSum a N z) Filter.atTop (𝓝 L)

/-- Characterization of `PowerSeriesConvergesAt` via convergence of partial sums. -/
@[grind =]
theorem powerSeriesConvergesAt_iff_tendsto_partialSums {a : ℕ → ℂ} {z : ℂ} :
    PowerSeriesConvergesAt a z ↔
      ∃ L : ℂ, Filter.Tendsto (fun N : ℕ ↦ powerSeriesPartialSum a N z) Filter.atTop (𝓝 L) :=
  Iff.rfl

/-- By completeness of `ℂ`, `PowerSeriesConvergesAt a z` holds if and only if the partial sums
`N ↦ powerSeriesPartialSum a N z` form a Cauchy sequence. -/
theorem powerSeriesConvergesAt_iff_cauchySeq {a : ℕ → ℂ} {z : ℂ} :
    PowerSeriesConvergesAt a z ↔ CauchySeq (fun N : ℕ ↦ powerSeriesPartialSum a N z) :=
  ⟨fun ⟨_, hL⟩ ↦ hL.cauchySeq, fun hc ↦ cauchySeq_tendsto_of_complete hc⟩

/-- Every complex power series converges at the origin `z = 0` (to `a 0`). -/
@[simp]
theorem powerSeriesConvergesAt_zero (a : ℕ → ℂ) : PowerSeriesConvergesAt a 0 :=
  ⟨a 0, by simp⟩

/-- If `n ↦ a n * z ^ n` is `Summable`, then the partial sums `powerSeriesPartialSum a N z`
converge to `∑' n : ℕ, a n * z ^ n`. -/
theorem tendsto_powerSeriesPartialSum_of_summable {a : ℕ → ℂ} {z : ℂ}
    (hs : Summable (fun n : ℕ ↦ a n * z ^ n)) :
    Filter.Tendsto (fun N : ℕ ↦ powerSeriesPartialSum a N z) Filter.atTop
      (𝓝 (∑' n : ℕ, a n * z ^ n)) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n * z ^ n) Filter.atTop
      (𝓝 (∑' n : ℕ, a n * z ^ n)) := hs.hasSum.tendsto_sum_nat
  exact h0.comp (Filter.tendsto_add_atTop_nat 1)

/-- Summability of `n ↦ a n * z ^ n` implies `PowerSeriesConvergesAt a z`. -/
theorem PowerSeriesConvergesAt.of_summable {a : ℕ → ℂ} {z : ℂ}
    (hs : Summable (fun n : ℕ ↦ a n * z ^ n)) : PowerSeriesConvergesAt a z :=
  ⟨∑' n : ℕ, a n * z ^ n, tendsto_powerSeriesPartialSum_of_summable hs⟩

/-- If a complex power series converges at `z`, then its terms `a n * z ^ n` tend to `0` as
`n → ∞`. -/
theorem PowerSeriesConvergesAt.tendsto_term_zero {a : ℕ → ℂ} {z : ℂ}
    (h : PowerSeriesConvergesAt a z) :
    Filter.Tendsto (fun n : ℕ ↦ a n * z ^ n) Filter.atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := h
  have hshift : Filter.Tendsto (fun N : ℕ ↦ powerSeriesPartialSum a (N + 1) z) Filter.atTop
      (𝓝 L) := hL.comp (Filter.tendsto_add_atTop_nat 1)
  have hsub := hshift.sub hL
  rw [sub_self] at hsub
  have heq : (fun N : ℕ ↦ powerSeriesPartialSum a (N + 1) z - powerSeriesPartialSum a N z) =
      fun N : ℕ ↦ a (N + 1) * z ^ (N + 1) := by
    ext N
    rw [powerSeriesPartialSum_succ, add_sub_cancel_left]
  rw [heq] at hsub
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsub

/-- If `PowerSeriesConvergesAt a z` holds, then `‖z‖₊` is at most the Cauchy--Hadamard radius of
convergence `(FormalMultilinearSeries.ofScalars ℂ a).radius`. -/
theorem PowerSeriesConvergesAt.le_radius {a : ℕ → ℂ} {z : ℂ}
    (h : PowerSeriesConvergesAt a z) :
    (‖z‖₊ : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  have hnorm : Filter.Tendsto (fun n : ℕ ↦ ‖a n * z ^ n‖) Filter.atTop (𝓝 0) := by
    simpa using h.tendsto_term_zero.norm
  have hbigO :
      (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a n‖ * (‖z‖₊ : ℝ) ^ n) =O[Filter.atTop]
        (1 : ℕ → ℝ) := by
    have heq : (fun n : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a n‖ * (‖z‖₊ : ℝ) ^ n) =
        fun n : ℕ ↦ ‖a n * z ^ n‖ := by
      ext n
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, coe_nnNorm]
    rw [heq]
    exact hnorm.isBigO_one ℝ
  exact (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_isBigO hbigO

/-- Inside the Cauchy--Hadamard radius of convergence, the series converges absolutely and
therefore `PowerSeriesConvergesAt a z` holds. -/
theorem powerSeriesConvergesAt_of_lt_radius {a : ℕ → ℂ} {z : ℂ}
    (hz : (‖z‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    PowerSeriesConvergesAt a z := by
  have hsum : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
    have h0 := (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hz
    refine h0.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, coe_nnNorm]
  exact PowerSeriesConvergesAt.of_summable hsum.of_norm

/-- Outside the Cauchy--Hadamard radius of convergence, the power series diverges. -/
theorem not_powerSeriesConvergesAt_of_radius_lt {a : ℕ → ℂ} {z : ℂ}
    (hz : (FormalMultilinearSeries.ofScalars ℂ a).radius < (‖z‖₊ : ℝ≥0∞)) :
    ¬ PowerSeriesConvergesAt a z :=
  fun h ↦ hz.not_ge h.le_radius

/-- A sequence `s : ℕ → α` in a pseudo-metric space converges effectively to `L : α` if there
exists a computable modulus `e : ℕ → ℕ` such that `dist (s k) L < 2^{-n}` for all `k ≥ e n`. -/
@[expose]
def EffectivelyConvergesTo {α : Type*} [PseudoMetricSpace α] (s : ℕ → α) (L : α) : Prop :=
  ∃ e : ℕ → ℕ, Computable e ∧ ∀ n k : ℕ, e n ≤ k → dist (s k) L < (2 : ℝ) ^ (-(n : ℤ))

/-- Characterization of `EffectivelyConvergesTo`. -/
@[grind =]
theorem effectivelyConvergesTo_iff {α : Type*} [PseudoMetricSpace α] {s : ℕ → α} {L : α} :
    EffectivelyConvergesTo s L ↔
      ∃ e : ℕ → ℕ, Computable e ∧ ∀ n k : ℕ, e n ≤ k → dist (s k) L < (2 : ℝ) ^ (-(n : ℤ)) :=
  Iff.rfl

/-- Construct `EffectivelyConvergesTo s L` from an explicit computable modulus `e : ℕ → ℕ`. -/
theorem EffectivelyConvergesTo.mk {α : Type*} [PseudoMetricSpace α] {s : ℕ → α} {L : α}
    {e : ℕ → ℕ} (he : Computable e)
    (h : ∀ n k : ℕ, e n ≤ k → dist (s k) L < (2 : ℝ) ^ (-(n : ℤ))) :
    EffectivelyConvergesTo s L :=
  ⟨e, he, h⟩

/-- Every constant sequence converges effectively to its value. -/
@[simp]
theorem effectivelyConvergesTo_const {α : Type*} [PseudoMetricSpace α] (L : α) :
    EffectivelyConvergesTo (fun _ : ℕ ↦ L) L :=
  ⟨fun _ ↦ 0, Computable.const 0, fun _ _ _ ↦ by rw [dist_self]; positivity⟩

/-- Effective convergence implies topological convergence `Filter.Tendsto s Filter.atTop (𝓝 L)`. -/
theorem EffectivelyConvergesTo.tendsto {α : Type*} [PseudoMetricSpace α] {s : ℕ → α} {L : α}
    (h : EffectivelyConvergesTo s L) : Filter.Tendsto s Filter.atTop (𝓝 L) := by
  obtain ⟨e, _, he⟩ := h
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((2⁻¹ : ℝ)) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨e n, fun k hk ↦ (he n k hk).trans ?_⟩
  simpa [zpow_neg, zpow_natCast, inv_pow] using hn

/-- If a computable sequence of real numbers converges effectively to `L : ℝ`, then `L` is a
`cauchyRepReal`-computable real number. -/
theorem EffectivelyConvergesTo.isComputablePoint_cauchyRepReal {s : ℕ → ℝ} {L : ℝ}
    (hs : IsComputableMap Representation.natRep cauchyRepReal (s : ℕ →. ℝ))
    (heff : EffectivelyConvergesTo s L) :
    cauchyRepReal.IsComputablePoint L := by
  obtain ⟨e, he, hlim⟩ := heff
  exact isComputablePoint_cauchyRepReal_of_effective_limit_lt hs he fun n k hnk ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact hlim n k hnk

/-- If a computable sequence of complex numbers converges effectively to `L : ℂ`, then `L` is a
`cauchyRepComplex`-computable complex number. -/
theorem EffectivelyConvergesTo.isComputablePoint_cauchyRepComplex {s : ℕ → ℂ} {L : ℂ}
    (hs : IsComputableMap Representation.natRep cauchyRepComplex (s : ℕ →. ℂ))
    (heff : EffectivelyConvergesTo s L) :
    cauchyRepComplex.IsComputablePoint L := by
  obtain ⟨e, he, hlim⟩ := heff
  obtain ⟨hsRe, hsIm⟩ := isComputableMap_cauchyRepComplex_iff.mp hs
  rw [isComputablePoint_cauchyRepComplex_iff]
  refine ⟨isComputablePoint_cauchyRepReal_of_effective_limit_lt hsRe he fun n k hnk ↦ ?_,
    isComputablePoint_cauchyRepReal_of_effective_limit_lt hsIm he fun n k hnk ↦ ?_⟩
  · have hle : |L.re - (s k).re| ≤ dist (s k) L := by
      rw [dist_comm, dist_eq_norm]
      simpa using Complex.abs_re_le_norm (L - s k)
    exact hle.trans_lt (hlim n k hnk)
  · have hle : |L.im - (s k).im| ≤ dist (s k) L := by
      rw [dist_comm, dist_eq_norm]
      simpa using Complex.abs_im_le_norm (L - s k)
    exact hle.trans_lt (hlim n k hnk)

/-- A sequence of functions `f : ℕ → β → α` converges effectively uniformly to `g : β → α` on a
domain `D : Set β` if there exists a computable modulus `e : ℕ → ℕ` such that
`dist (f k z) (g z) < 2^{-n}` for all `n : ℕ`, `k ≥ e n`, and `z ∈ D`. -/
@[expose]
def EffectivelyUniformlyConvergesOn {α β : Type*} [PseudoMetricSpace α]
    (f : ℕ → β → α) (g : β → α) (D : Set β) : Prop :=
  ∃ e : ℕ → ℕ, Computable e ∧
    ∀ n k : ℕ, e n ≤ k → ∀ z ∈ D, dist (f k z) (g z) < (2 : ℝ) ^ (-(n : ℤ))

/-- Characterization of `EffectivelyUniformlyConvergesOn`. -/
@[grind =]
theorem effectivelyUniformlyConvergesOn_iff {α β : Type*} [PseudoMetricSpace α]
    {f : ℕ → β → α} {g : β → α} {D : Set β} :
    EffectivelyUniformlyConvergesOn f g D ↔
      ∃ e : ℕ → ℕ, Computable e ∧
        ∀ n k : ℕ, e n ≤ k → ∀ z ∈ D, dist (f k z) (g z) < (2 : ℝ) ^ (-(n : ℤ)) :=
  Iff.rfl

/-- Construct `EffectivelyUniformlyConvergesOn f g D` from an explicit computable modulus
`e : ℕ → ℕ`. -/
theorem EffectivelyUniformlyConvergesOn.mk {α β : Type*} [PseudoMetricSpace α]
    {f : ℕ → β → α} {g : β → α} {D : Set β} {e : ℕ → ℕ} (he : Computable e)
    (h : ∀ n k : ℕ, e n ≤ k → ∀ z ∈ D, dist (f k z) (g z) < (2 : ℝ) ^ (-(n : ℤ))) :
    EffectivelyUniformlyConvergesOn f g D :=
  ⟨e, he, h⟩

/-- Effective uniform convergence is monotone under domain restriction `D₁ ⊆ D₂`. -/
theorem EffectivelyUniformlyConvergesOn.mono {α β : Type*} [PseudoMetricSpace α]
    {f : ℕ → β → α} {g : β → α} {D₁ D₂ : Set β}
    (h : EffectivelyUniformlyConvergesOn f g D₂) (hsub : D₁ ⊆ D₂) :
    EffectivelyUniformlyConvergesOn f g D₁ := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun n k hnk z hz ↦ hb n k hnk z (hsub hz)⟩

/-- Effective uniform convergence on `D` implies pointwise effective convergence at every `z ∈ D`.
-/
theorem EffectivelyUniformlyConvergesOn.effectivelyConvergesTo {α β : Type*} [PseudoMetricSpace α]
    {f : ℕ → β → α} {g : β → α} {D : Set β}
    (h : EffectivelyUniformlyConvergesOn f g D) {z : β} (hz : z ∈ D) :
    EffectivelyConvergesTo (fun k : ℕ ↦ f k z) (g z) := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun n k hnk ↦ hb n k hnk z hz⟩

/-- Effective uniform convergence on `D` implies topological uniform convergence
`TendstoUniformlyOn f g Filter.atTop D`. -/
theorem EffectivelyUniformlyConvergesOn.tendstoUniformlyOn {α β : Type*} [PseudoMetricSpace α]
    {f : ℕ → β → α} {g : β → α} {D : Set β}
    (h : EffectivelyUniformlyConvergesOn f g D) :
    TendstoUniformlyOn f g Filter.atTop D := by
  obtain ⟨e, _, hb⟩ := h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((2⁻¹ : ℝ)) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine Filter.eventually_atTop.mpr ⟨e n, fun k hk z hz ↦ ?_⟩
  rw [dist_comm]
  exact (hb n k hk z hz).trans (by simpa [zpow_neg, zpow_natCast, inv_pow] using hn)

private lemma exists_geometric_modulus_params {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ d m₀ : ℕ, 1 ≤ d ∧
      ∀ m k : ℕ, d * (m + (m₀ + 1)) ≤ k + 1 →
        ρ ^ (k + 1) / (1 - ρ) < (2 : ℝ) ^ (-(m : ℤ)) := by
  have hδ : 0 < 1 / ρ - 1 := by
    rw [sub_pos, one_lt_div hρ0]
    exact hρ1
  obtain ⟨B, hB⟩ := exists_nat_one_div_lt hδ
  let d : ℕ := B + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le B)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hle : 1 + 1 / (d : ℝ) ≤ 1 / ρ := by
    have hd_eq : (d : ℝ) = (B : ℝ) + 1 := by dsimp [d]; push_cast; rfl
    rw [hd_eq]
    linarith
  have hρd_le : (1 + 1 / (d : ℝ)) * ρ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hle hρ0.le
    rwa [one_div_mul_cancel hρ0.ne'] at hmul
  have htwo_le : (2 : ℝ) ≤ (1 + 1 / (d : ℝ)) ^ d := by
    have hbern := one_add_mul_le_pow
      (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))) d
    rw [mul_one_div_cancel hd_pos.ne'] at hbern
    linarith
  have hρ_pow_d : ρ ^ d ≤ 2⁻¹ := by
    have h1 : 2 * ρ ^ d ≤ (1 + 1 / (d : ℝ)) ^ d * ρ ^ d :=
      mul_le_mul_of_nonneg_right htwo_le (pow_nonneg hρ0.le d)
    have h2 : (1 + 1 / (d : ℝ)) ^ d * ρ ^ d ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) hρd_le
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (1 - ρ))
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hm₀_pow : 1 / (1 - ρ) < (2 : ℝ) ^ m₀ := by
    refine hm₀.trans_le ?_
    exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨d, m₀, hd1, fun m k hmk ↦ ?_⟩
  have hpow_le : ρ ^ (k + 1) ≤ ρ ^ (d * (m + (m₀ + 1))) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le hmk
  have hpow_d : ρ ^ (d * (m + (m₀ + 1))) ≤ (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hρ0.le d) hρ_pow_d (m + (m₀ + 1))
  have hdiv : ρ ^ (k + 1) / (1 - ρ) ≤ (1 / (1 - ρ)) * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) := by
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (hpow_le.trans hpow_d) (inv_nonneg.mpr h1ρ_pos.le)
  have hlt : (1 / (1 - ρ)) * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) <
      (2 : ℝ) ^ m₀ * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) :=
    mul_lt_mul_of_pos_right hm₀_pow (by positivity)
  have hsimp : (2 : ℝ) ^ m₀ * (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) = (2⁻¹ : ℝ) ^ (m + 1) := by
    have hsplit : (2⁻¹ : ℝ) ^ (m + (m₀ + 1)) = (2⁻¹ : ℝ) ^ m₀ * (2⁻¹ : ℝ) ^ (m + 1) := by
      rw [show m + (m₀ + 1) = m₀ + (m + 1) by omega, pow_add]
    rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow,
      one_mul]
  have hlt2 : (2⁻¹ : ℝ) ^ (m + 1) < (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ]
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ m := by positivity
    linarith
  exact (hdiv.trans_lt hlt).trans (hsimp.trans_lt hlt2)

/-- **Effective Convergence Criterion on closed disks** (Pour-El & Richards, Theorem 2.3.4;
Weihrauch, Section 6.2): if the coefficients `a : ℕ → ℂ` satisfy the effective root bound
`‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + 2^{-k}` for all `n ≥ M k` (`n ≥ 1`), then on every closed disk
`Metric.closedBall (0 : ℂ) r` with `0 ≤ r < R`, the partial sums `powerSeriesPartialSum a`
converge effectively uniformly to `fun z ↦ ∑' n : ℕ, a n * z ^ n`. -/
theorem effective_powerSeries_uniformConvergence_closedBall {a : ℕ → ℂ} {R r : ℝ} {M : ℕ → ℕ}
    (hr0 : 0 ≤ r) (hrR : r < R)
    (hM : ∀ k n : ℕ, M k ≤ n → 1 ≤ n →
      ‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + (2 : ℝ) ^ (-(k : ℤ))) :
    EffectivelyUniformlyConvergesOn (powerSeriesPartialSum a)
      (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n) (Metric.closedBall (0 : ℂ) r) := by
  have hR0 : 0 < R := hr0.trans_lt hrR
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine ⟨fun _ ↦ 0, Computable.const 0, fun m k _ z hz ↦ ?_⟩
    have hz0 : z = 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    subst hz0
    have htsum : (∑' n : ℕ, a n * (0 : ℂ) ^ n) = a 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [zero_pow hn]
    dsimp only
    rw [powerSeriesPartialSum_at_zero, htsum, dist_self]
    positivity
  · -- Step 1: Choose a contraction ratio `ρ = r * (1 / R + 2^{-k₀}) < 1` and geometric modulus.
    have hgap : 0 < (1 / r - 1 / R) / 2 := by
      have : 1 / R < 1 / r := one_div_lt_one_div_of_lt hr_pos hrR
      linarith
    have htend : Filter.Tendsto (fun k : ℕ ↦ ((2⁻¹ : ℝ)) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k₀, hk₀⟩ := (htend.eventually (gt_mem_nhds hgap)).exists
    have hk₀_zpow : (2 : ℝ) ^ (-(k₀ : ℤ)) < (1 / r - 1 / R) / 2 := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using hk₀
    let ρ : ℝ := r * (1 / R + (2 : ℝ) ^ (-(k₀ : ℤ)))
    have hρ0 : 0 < ρ := by
      dsimp [ρ]
      positivity
    have hρ1 : ρ < 1 := by
      have h1 : 1 / R + (2 : ℝ) ^ (-(k₀ : ℤ)) < (1 / r + 1 / R) / 2 := by linarith
      have h2 : (1 / r + 1 / R) / 2 < 1 / r := by
        have : 1 / R < 1 / r := one_div_lt_one_div_of_lt hr_pos hrR
        linarith
      have h3 : r * (1 / R + (2 : ℝ) ^ (-(k₀ : ℤ))) < r * (1 / r) :=
        mul_lt_mul_of_pos_left (h1.trans h2) hr_pos
      rwa [mul_one_div_cancel hr_pos.ne'] at h3
    obtain ⟨d, m₀, _, hmod⟩ := exists_geometric_modulus_params hρ0 hρ1
    -- Step 2: Bound each tail term `‖a n * z ^ n‖ ≤ ρ ^ n` for `n ≥ N₀` and `‖z‖ ≤ r`.
    let N₀ : ℕ := max (M k₀) 1
    let e : ℕ → ℕ := fun m ↦ N₀ + d * (m + (m₀ + 1))
    have he : Computable e :=
      Primrec.nat_add.to_comp.comp (Computable.const N₀)
        (Primrec.nat_mul.to_comp.comp (Computable.const d)
          (Primrec.nat_add.to_comp.comp Computable.id (Computable.const (m₀ + 1))))
    have hterm_le : ∀ n : ℕ, N₀ ≤ n → ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        ‖a n * z ^ n‖ ≤ ρ ^ n := by
      intro n hn z hz
      have hMn : M k₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hroot := (hM k₀ n hMn hn1).le
      have han_eq : (‖a n‖ ^ (1 / (n : ℝ))) ^ n = ‖a n‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (a n)),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      have han_le : ‖a n‖ ≤ (1 / R + (2 : ℝ) ^ (-(k₀ : ℤ))) ^ n := by
        rw [← han_eq]
        exact pow_le_pow_left₀ (by positivity) hroot n
      have hzn : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      calc
        ‖a n * z ^ n‖ = ‖a n‖ * ‖z‖ ^ n := by rw [norm_mul, norm_pow]
        _ ≤ (1 / R + (2 : ℝ) ^ (-(k₀ : ℤ))) ^ n * r ^ n :=
          mul_le_mul han_le (pow_le_pow_left₀ (norm_nonneg z) hzn n)
            (pow_nonneg (norm_nonneg z) n) (by positivity)
        _ = ρ ^ n := by
          dsimp [ρ]
          rw [← mul_pow, mul_comm]
    -- Step 3: Compare the truncation error against the geometric tail `ρ ^ (k + 1) / (1 - ρ)`.
    refine ⟨e, he, fun m k hmk z hz ↦ ?_⟩
    have hkN₀ : N₀ ≤ k := le_trans (Nat.le_add_right N₀ _) hmk
    have hgeom : Summable (fun n : ℕ ↦ ρ ^ n) :=
      summable_geometric_of_lt_one hρ0.le hρ1
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
      rw [← summable_nat_add_iff N₀]
      refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _)
        (fun i ↦ hterm_le (i + N₀) (Nat.le_add_left N₀ i) z hz)
        ((summable_nat_add_iff N₀).mpr hgeom)
    have hsum : Summable (fun n : ℕ ↦ a n * z ^ n) := hnorm_sum.of_norm
    have htail_eq : dist (powerSeriesPartialSum a k z) (∑' n : ℕ, a n * z ^ n) =
        ‖∑' i : ℕ, a (i + (k + 1)) * z ^ (i + (k + 1))‖ := by
      rw [dist_comm, dist_eq_norm, powerSeriesPartialSum]
      have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
      have hsub : (∑' n : ℕ, a n * z ^ n) - ∑ n ∈ Finset.range (k + 1), a n * z ^ n =
          ∑' i : ℕ, a (i + (k + 1)) * z ^ (i + (k + 1)) := by
        rw [← hsplit, add_sub_cancel_left]
      rw [hsub]
    have htail_le : ‖∑' i : ℕ, a (i + (k + 1)) * z ^ (i + (k + 1))‖ ≤
        ∑' i : ℕ, ρ ^ (i + (k + 1)) := by
      have hs1 : Summable (fun i : ℕ ↦ ‖a (i + (k + 1)) * z ^ (i + (k + 1))‖) :=
        (summable_nat_add_iff (k + 1)).mpr hnorm_sum
      have hs2 : Summable (fun i : ℕ ↦ ρ ^ (i + (k + 1))) :=
        (summable_nat_add_iff (k + 1)).mpr hgeom
      refine (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum (fun i ↦ ?_) hs2)
      exact hterm_le (i + (k + 1)) (by omega) z hz
    have hgeom_tail : (∑' i : ℕ, ρ ^ (i + (k + 1))) = ρ ^ (k + 1) / (1 - ρ) := by
      have hrewrite : (fun i : ℕ ↦ ρ ^ (i + (k + 1))) = fun i : ℕ ↦ ρ ^ (k + 1) * ρ ^ i := by
        ext i
        rw [add_comm, pow_add]
      rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1, div_eq_mul_inv]
    rw [htail_eq]
    refine (htail_le.trans_eq hgeom_tail).trans_lt (hmod m k ?_)
    dsimp [e] at hmk
    omega

/-- **Effective Convergence Criterion on compact subsets** (Pour-El & Richards, Theorem 2.3.4;
Weihrauch, Section 6.2): under the effective root bound
`‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + 2^{-k}` for all `n ≥ M k` (`n ≥ 1`), the partial sums
`powerSeriesPartialSum a` converge effectively uniformly on every compact subset
`K ⊆ Metric.ball (0 : ℂ) R`. -/
theorem effective_powerSeries_uniformConvergence_of_isCompact {a : ℕ → ℂ} {R : ℝ} {M : ℕ → ℕ}
    {K : Set ℂ} (hR : 0 < R) (hK : IsCompact K) (hKB : K ⊆ Metric.ball (0 : ℂ) R)
    (hM : ∀ k n : ℕ, M k ≤ n → 1 ≤ n →
      ‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + (2 : ℝ) ^ (-(k : ℤ))) :
    EffectivelyUniformlyConvergesOn (powerSeriesPartialSum a)
      (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact (effective_powerSeries_uniformConvergence_closedBall le_rfl hR hM).mono
      (Set.empty_subset _)
  · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hr0 : 0 ≤ ‖z₀‖ := norm_nonneg z₀
    have hrR : ‖z₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hKB hz₀K
    refine (effective_powerSeries_uniformConvergence_closedBall hr0 hrR hM).mono fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz₀max hz

end PowerSeriesConvergence

end PaperLib.Computability

end
