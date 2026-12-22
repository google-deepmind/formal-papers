/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CauchyIsomorphism
public import TauCeti.Analysis.Holder.Inclusion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.PDE.Parabolic.Holder.Translation

/-!
# Parabolic Hölder Space Casts and Spatial Differentiation

Global Hölder exponent downgrade on `ParabolicC2HolderSpace` (`parabolicC2Cast`), bounded-Lipschitz,
bi-Lipschitz slab, and compact-support $C^3$ embeddings into `HolderSpace` and `CkHolderSpace`,
spatial difference-quotient convergence in `HolderSpace` and `CkHolderSpace`, and spatial
differentiation of classical $C^{2+\alpha, 1+\alpha/2}$ solutions to forward and backward
variable-coefficient parabolic Cauchy problems in `ParabolicC2HolderSpace` for any
$0 < \beta < \alpha \le 1$. All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Analysis.ParabolicCauchyRegularity.holderSpaceOfBoundedLipschitz`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.holderSpaceOfBoundedSlab`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.ckHolderSpaceOfCompactSupport`: constructors
  embedding bounded Lipschitz maps, bounded bi-Lipschitz slab functions, and compactly supported
  $C^3$ maps into `HolderSpace` and `CkHolderSpace 2`.
- `PaperLib.Analysis.ParabolicCauchyRegularity.parabolicC2Cast`: global Hölder exponent downgrade
  on `ParabolicC2HolderSpace` via `TauCeti.HolderSpace.inclusionL`.
- `PaperLib.Analysis.ParabolicCauchyRegularity.tendsto_holderSpaceTranslate_cast`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.tendsto_holderSpace_diffQuot_cast`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.tendsto_ckHolderSpace_diffQuot_of_compactSupport`:
  lower-exponent convergence of spatial translations and spatial difference quotients.
- `PaperLib.Analysis.ParabolicCauchyRegularity.parabolicSpatialPartialHolder`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.parabolicSpatialSecondPartialHolder`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.exists_spatialPartial_forward`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.exists_spatialPartial_backward`: coordinate partial
  derivatives in `HolderSpace` and spatial differentiation of classical $C^{2+\alpha, 1+\alpha/2}$
  solutions to forward and backward parabolic Cauchy problems into $C^{2+\beta, 1+\beta/2}$ for
  any $0 < \beta < \alpha \le 1$.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics, vol. 12, American Mathematical Society, 1996. DOI: `10.1090/gsm/012`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001. DOI: `10.1007/978-3-642-61798-0`.
- A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser /
  Springer, 1995. DOI: `10.1007/978-3-0348-0557-5`.
- L. Simon, *Schauder estimates by scaling*, Calculus of Variations and Partial Differential
  Equations **5** (1997), no. 5, 391–407. DOI: `10.1007/s005260050072`.
- S. D. Eidelman and N. V. Zhitarashu, *Parabolic Boundary Value Problems*, Birkhäuser, 1998.
  DOI: `10.1007/978-3-0348-8767-0`.
-/

public section
noncomputable section

namespace PaperLib.Analysis.ParabolicCauchyRegularity

open Filter Metric Set Topology
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

/-! ### 1. Hölder space embeddings, exponent casts, and translations -/

section HolderHelpers

private theorem memHolder_of_bounded_lipschitz {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {α : ℝ≥0} (hα : α ≤ 1)
    (f : X → Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M) {K : ℝ≥0} (hK : LipschitzWith K f) :
    MemHolder α (BoundedContinuousFunction.ofNormedAddCommGroup f hK.continuous M hM) := by
  let D : ℝ≥0 := ⟨2 * M, mul_nonneg zero_le_two hM0⟩
  have hH : HolderOnWith (K * (1 : ℝ≥0) ^ (1 - (α : ℝ)) +
      D * (1 : ℝ≥0) ^ (-(α : ℝ))) α f univ :=
    HolderOnWith.of_le_of_dist_le (s := univ) (β := 1) (δ := 1) (K := K) (D := D)
      (fun x _ y _ _ ↦ by
        simpa using hK.dist_le_mul x y)
      (fun x _ y _ ↦ by
        change dist (f x) (f y) ≤ 2 * M
        linarith [dist_le_norm_add_norm (f x) (f y), hM x, hM y])
      hα one_pos
  exact (holderOnWith_univ.mp hH).memHolder

/-- Build a `HolderSpace α` element from a bounded globally Lipschitz map for any `α ≤ 1`. -/
def holderSpaceOfBoundedLipschitz {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} (hα : α ≤ 1)
    (f : X → Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M)
    {K : ℝ≥0} (hK : LipschitzWith K f) : HolderSpace α X Y :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f hK.continuous M hM)
    (memHolder_of_bounded_lipschitz hα f hM0 hM hK)

/-- Pointwise evaluation of `holderSpaceOfBoundedLipschitz` recovers the underlying function `f`. -/
@[simp]
theorem holderSpaceOfBoundedLipschitz_apply {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0} (hα : α ≤ 1)
    (f : X → Y) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖f x‖ ≤ M)
    {K : ℝ≥0} (hK : LipschitzWith K f) (x : X) :
    holderSpaceOfBoundedLipschitz hα f hM0 hM hK x = f x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

private theorem continuous_of_bounded_slab {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] {t₀ t₁ : ℝ}
    (f : slab (E := E) t₀ t₁ → Y) {Lx Lt : ℝ} (hLx0 : 0 ≤ Lx) (hLt0 : 0 ≤ Lt)
    (hx : ∀ (t : Icc t₀ t₁) (x y : E), ‖f (slabMk x t) - f (slabMk y t)‖ ≤ Lx * ‖x - y‖)
    (ht : ∀ (x : E) (t s : Icc t₀ t₁), ‖f (slabMk x t) - f (slabMk x s)‖ ≤ Lt * |(t : ℝ) - s|) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (Lx + Lt + 1)), lt_min one_pos (div_pos hε (by linarith)), fun q hq ↦ ?_⟩
  have hq1 : dist q p ≤ 1 := (lt_of_lt_of_le hq (min_le_left _ _)).le
  have hq2 : dist q p < ε / (Lx + Lt + 1) := lt_of_lt_of_le hq (min_le_right _ _)
  have hsp : ‖(q : ParabolicSpaceTime E).space - (p : ParabolicSpaceTime E).space‖ ≤
      dist q p := by
    rw [← dist_eq_norm]
    exact dist_space_le (q : ParabolicSpaceTime E) p
  have htm : |((slabTime q : Icc t₀ t₁) : ℝ) - (slabTime p : Icc t₀ t₁)| ≤ dist q p := by
    have hsq : |((slabTime q : Icc t₀ t₁) : ℝ) - (slabTime p : Icc t₀ t₁)| ≤ dist q p ^ 2 := by
      simpa [coe_slabTime, Subtype.dist_eq] using
        abs_time_sub_le_dist_sq (q : ParabolicSpaceTime E) p
    exact hsq.trans (by nlinarith [dist_nonneg (x := q) (y := p), hq1])
  have hdiff : dist (f q) (f p) ≤ (Lx + Lt) * dist q p := by
    rw [dist_eq_norm]
    calc ‖f q - f p‖
        = ‖(f (slabMk (q : ParabolicSpaceTime E).space (slabTime q)) -
            f (slabMk (p : ParabolicSpaceTime E).space (slabTime q))) +
          (f (slabMk (p : ParabolicSpaceTime E).space (slabTime q)) -
            f (slabMk (p : ParabolicSpaceTime E).space (slabTime p)))‖ := by
          simp only [slabMk_space_slabTime, sub_add_sub_cancel]
      _ ≤ ‖f (slabMk (q : ParabolicSpaceTime E).space (slabTime q)) -
            f (slabMk (p : ParabolicSpaceTime E).space (slabTime q))‖ +
          ‖f (slabMk (p : ParabolicSpaceTime E).space (slabTime q)) -
            f (slabMk (p : ParabolicSpaceTime E).space (slabTime p))‖ := norm_add_le _ _
      _ ≤ Lx * ‖(q : ParabolicSpaceTime E).space - (p : ParabolicSpaceTime E).space‖ +
          Lt * |((slabTime q : Icc t₀ t₁) : ℝ) - (slabTime p : Icc t₀ t₁)| :=
          add_le_add (hx _ _ _) (ht _ _ _)
      _ ≤ (Lx + Lt) * dist q p := by
          nlinarith [mul_le_mul_of_nonneg_left hsp hLx0, mul_le_mul_of_nonneg_left htm hLt0]
  have hpos : 0 < Lx + Lt + 1 := by linarith
  calc dist (f q) (f p) ≤ (Lx + Lt) * dist q p := hdiff
    _ ≤ (Lx + Lt + 1) * dist q p := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (Lx + Lt + 1) * (ε / (Lx + Lt + 1)) := mul_lt_mul_of_pos_left hq2 hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

private theorem memHolder_of_bounded_slab {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (f : slab (E := E) t₀ t₁ → Y) {M Lx Lt : ℝ} (hM0 : 0 ≤ M) (hLx0 : 0 ≤ Lx) (hLt0 : 0 ≤ Lt)
    (hM : ∀ p, ‖f p‖ ≤ M)
    (hx : ∀ (t : Icc t₀ t₁) (x y : E), ‖f (slabMk x t) - f (slabMk y t)‖ ≤ Lx * ‖x - y‖)
    (ht : ∀ (x : E) (t s : Icc t₀ t₁), ‖f (slabMk x t) - f (slabMk x s)‖ ≤ Lt * |(t : ℝ) - s|) :
    MemHolder α (BoundedContinuousFunction.ofNormedAddCommGroup f
      (continuous_of_bounded_slab f hLx0 hLt0 hx ht) M hM) := by
  let K : ℝ≥0 := ⟨Lx + Lt, add_nonneg hLx0 hLt0⟩
  let D : ℝ≥0 := ⟨2 * M, mul_nonneg zero_le_two hM0⟩
  have hH : HolderOnWith (K * (1 : ℝ≥0) ^ (1 - (α : ℝ)) +
      D * (1 : ℝ≥0) ^ (-(α : ℝ))) α f univ :=
    HolderOnWith.of_le_of_dist_le (s := univ) (β := 1) (δ := 1) (K := K) (D := D)
      (fun p _ q _ hpq ↦ by
        have hpq1 : dist p q ≤ 1 := by exact_mod_cast hpq.le
        have hsp : ‖(p : ParabolicSpaceTime E).space - (q : ParabolicSpaceTime E).space‖ ≤
            dist p q := by
          rw [← dist_eq_norm]
          exact dist_space_le (p : ParabolicSpaceTime E) q
        have htm : |((slabTime p : Icc t₀ t₁) : ℝ) - (slabTime q : Icc t₀ t₁)| ≤ dist p q := by
          have hsq : |((slabTime p : Icc t₀ t₁) : ℝ) - (slabTime q : Icc t₀ t₁)| ≤
              dist p q ^ 2 := by
            simpa [coe_slabTime, Subtype.dist_eq] using
              abs_time_sub_le_dist_sq (p : ParabolicSpaceTime E) q
          exact hsq.trans (by nlinarith [dist_nonneg (x := p) (y := q), hpq1])
        have h1 : ‖f p - f q‖ ≤ (Lx + Lt) * dist p q := by
          calc ‖f p - f q‖
              = ‖(f (slabMk (p : ParabolicSpaceTime E).space (slabTime p)) -
                  f (slabMk (q : ParabolicSpaceTime E).space (slabTime p))) +
                (f (slabMk (q : ParabolicSpaceTime E).space (slabTime p)) -
                  f (slabMk (q : ParabolicSpaceTime E).space (slabTime q)))‖ := by
                simp only [slabMk_space_slabTime, sub_add_sub_cancel]
            _ ≤ ‖f (slabMk (p : ParabolicSpaceTime E).space (slabTime p)) -
                  f (slabMk (q : ParabolicSpaceTime E).space (slabTime p))‖ +
                ‖f (slabMk (q : ParabolicSpaceTime E).space (slabTime p)) -
                  f (slabMk (q : ParabolicSpaceTime E).space (slabTime q))‖ := norm_add_le _ _
            _ ≤ Lx * ‖(p : ParabolicSpaceTime E).space - (q : ParabolicSpaceTime E).space‖ +
                Lt * |((slabTime p : Icc t₀ t₁) : ℝ) - (slabTime q : Icc t₀ t₁)| :=
                add_le_add (hx _ _ _) (ht _ _ _)
            _ ≤ Lx * dist p q + Lt * dist p q :=
                add_le_add (mul_le_mul_of_nonneg_left hsp hLx0)
                  (mul_le_mul_of_nonneg_left htm hLt0)
            _ = (Lx + Lt) * dist p q := by ring
        rw [dist_eq_norm, NNReal.coe_one, Real.rpow_one]
        exact h1)
      (fun p _ q _ ↦ by
        change dist (f p) (f q) ≤ 2 * M
        linarith [dist_le_norm_add_norm (f p) (f q), hM p, hM q])
      hα one_pos
  exact (holderOnWith_univ.mp hH).memHolder

/-- Build a `HolderSpace α` element on a parabolic slab from a bounded function that is uniformly
Lipschitz in space and uniformly Lipschitz in time, for any `α ≤ 1`. -/
def holderSpaceOfBoundedSlab {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (f : slab (E := E) t₀ t₁ → Y) {M Lx Lt : ℝ} (hM0 : 0 ≤ M) (hLx0 : 0 ≤ Lx) (hLt0 : 0 ≤ Lt)
    (hM : ∀ p, ‖f p‖ ≤ M)
    (hx : ∀ (t : Icc t₀ t₁) (x y : E), ‖f (slabMk x t) - f (slabMk y t)‖ ≤ Lx * ‖x - y‖)
    (ht : ∀ (x : E) (t s : Icc t₀ t₁), ‖f (slabMk x t) - f (slabMk x s)‖ ≤ Lt * |(t : ℝ) - s|) :
    HolderSpace α (slab (E := E) t₀ t₁) Y :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f
      (continuous_of_bounded_slab f hLx0 hLt0 hx ht) M hM)
    (memHolder_of_bounded_slab hα f hM0 hLx0 hLt0 hM hx ht)

/-- Pointwise evaluation of `holderSpaceOfBoundedSlab` recovers the underlying slab function `f`. -/
@[simp]
theorem holderSpaceOfBoundedSlab_apply {E Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {t₀ t₁ : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (f : slab (E := E) t₀ t₁ → Y) {M Lx Lt : ℝ} (hM0 : 0 ≤ M) (hLx0 : 0 ≤ Lx) (hLt0 : 0 ≤ Lt)
    (hM : ∀ p, ‖f p‖ ≤ M)
    (hx : ∀ (t : Icc t₀ t₁) (x y : E), ‖f (slabMk x t) - f (slabMk y t)‖ ≤ Lx * ‖x - y‖)
    (ht : ∀ (x : E) (t s : Icc t₀ t₁), ‖f (slabMk x t) - f (slabMk x s)‖ ≤ Lt * |(t : ℝ) - s|)
    (p : slab (E := E) t₀ t₁) :
    holderSpaceOfBoundedSlab hα f hM0 hLx0 hLt0 hM hx ht p = f p :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ p

/-- Exponent downgrade on `ParabolicC2HolderSpace` for `β ≤ α`. -/
def parabolicC2Cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβα : β ≤ α)
    (u : ParabolicC2HolderSpace α E F ht) : ParabolicC2HolderSpace β E F ht :=
  ParabolicC2HolderSpace.mk (valueL u) (spatialFDerivL u)
    (HolderSpace.inclusionL hβα (spatialSecondFDerivL u))
    (HolderSpace.inclusionL hβα (timeDerivL u))
    u.hasSpatialFDerivAt
    (fun t x ↦ by simpa only [HolderSpace.inclusionL_apply] using u.hasSpatialSecondFDerivAt t x)
    (fun x t ↦ by simpa only [HolderSpace.inclusionL_apply] using u.hasTimeDerivWithinAt x t)

/-- Pointwise evaluation of `parabolicC2Cast` leaves solution values unchanged. -/
@[simp]
theorem parabolicC2Cast_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht)
    (p : slab (E := E) t₀ t₁) :
    parabolicC2Cast hβα u p = u p := by
  simp [parabolicC2Cast]

/-- Spatial first Fréchet derivative of `parabolicC2Cast` agrees pointwise with that of `u`. -/
@[simp]
theorem spatialFDerivL_parabolicC2Cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht)
    (p : slab (E := E) t₀ t₁) :
    spatialFDerivL (parabolicC2Cast hβα u) p = spatialFDerivL u p := by
  simp [parabolicC2Cast]

/-- Spatial second Fréchet derivative of `parabolicC2Cast` agrees pointwise with that of `u`. -/
@[simp]
theorem spatialSecondFDerivL_parabolicC2Cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht)
    (p : slab (E := E) t₀ t₁) :
    spatialSecondFDerivL (parabolicC2Cast hβα u) p = spatialSecondFDerivL u p := by
  simp [parabolicC2Cast]

/-- Time derivative of `parabolicC2Cast` agrees pointwise with that of `u`. -/
@[simp]
theorem timeDerivL_parabolicC2Cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβα : β ≤ α) (u : ParabolicC2HolderSpace α E F ht)
    (p : slab (E := E) t₀ t₁) :
    timeDerivL (parabolicC2Cast hβα u) p = timeDerivL u p := by
  simp [parabolicC2Cast]

/-- Build a `CkHolderSpace 2 α E F` from a compactly supported `C^3` function for `α ≤ 1`. -/
def ckHolderSpaceOfCompactSupport {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    {g : E → F} (hg : ContDiff ℝ 3 g) (hsupp : HasCompactSupport g) :
    CkHolderSpace 2 α E F :=
  CkHolderSpace.ofContDiff g (hg.of_le (by norm_num))
    (fun i hi ↦ (hsupp.iteratedFDeriv i).exists_bound_of_continuous
      (hg.continuous_iteratedFDeriv (by
        have hle : i ≤ 3 := le_trans hi (by decide)
        exact_mod_cast hle)))
    (by
      obtain ⟨M₂, hM₂⟩ := (hsupp.iteratedFDeriv 2).exists_bound_of_continuous
        (hg.continuous_iteratedFDeriv (by norm_num))
      obtain ⟨M₃, hM₃⟩ := (hsupp.iteratedFDeriv 3).exists_bound_of_continuous
        (hg.continuous_iteratedFDeriv (by norm_num))
      have hdiff : Differentiable ℝ (iteratedFDeriv ℝ 2 g) :=
        hg.differentiable_iteratedFDeriv (m := 2) (by norm_num)
      have hderiv : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ 2 g) x‖ ≤ M₃.toNNReal := fun x ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        exact (hM₃ x).trans (Real.le_coe_toNNReal _)
      exact (TauCeti.holderWith_of_norm_le_of_norm_fderiv_le hα hdiff
        (fun x ↦ (hM₂ x).trans (Real.le_coe_toNNReal _)) hderiv).memHolder)

/-- Pointwise evaluation of `ckHolderSpaceOfCompactSupport` recovers the underlying function `g`. -/
@[simp]
theorem ckHolderSpaceOfCompactSupport_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα : α ≤ 1)
    {g : E → F} (hg : ContDiff ℝ 3 g) (hsupp : HasCompactSupport g) (x : E) :
    ckHolderSpaceOfCompactSupport hα hg hsupp x = g x := by
  simp [ckHolderSpaceOfCompactSupport]

private theorem slabSpaceMap_eq_slabMk {E : Type*} {t₀ t₁ : ℝ}
    (φ : E → E) (p : slab (E := E) t₀ t₁) :
    slabSpaceMap (a := t₀) (b := t₁) φ p =
      slabMk (φ (p : ParabolicSpaceTime E).space) (slabTime p) := by
  conv_lhs => rw [← slabMk_space_slabTime p]
  exact slabSpaceMap_slabMk φ _ _

private theorem dist_slabMk {E : Type*} [PseudoMetricSpace E] {t₀ t₁ : ℝ}
    (x y : E) (t s : Icc t₀ t₁) :
    dist (slabMk x t) (slabMk y s) = dist x y + √|(t : ℝ) - s| := by
  rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, space_slabMk, space_slabMk, time_slabMk,
    time_slabMk]

/-- Spatial translations converge in `HolderSpace β` for any `β < α` as the shift tends to `0`. -/
theorem tendsto_holderSpaceTranslate_cast {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {t₀ t₁ : ℝ} {α β : ℝ≥0} (hβα : β < α)
    (e : E) (f : HolderSpace α (slab (E := E) t₀ t₁) Y) :
    Tendsto (fun h : ℝ ↦ HolderSpace.inclusionL hβα.le
      (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • e)) f))
      (𝓝[≠] (0 : ℝ)) (𝓝 (HolderSpace.inclusionL hβα.le f)) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast pos_of_gt hβα
  refine HolderSpace.tendsto_inclusionL_of_tendsto_toBoundedContinuousFunction hβα (K := ‖f‖)
    (Eventually.of_forall fun h ↦ by simp) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun h : ℝ ↦ ‖f‖ * (|h| * ‖e‖) ^ (α : ℝ))
    (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) ?_
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
    have hd := f.holderWith_nnnorm.dist_le
      (slabMk ((p : ParabolicSpaceTime E).space + h • e) (slabTime p)) p
    have hdist : dist (slabMk ((p : ParabolicSpaceTime E).space + h • e) (slabTime p)) p =
        |h| * ‖e‖ := by
      have : p = slabMk (p : ParabolicSpaceTime E).space (slabTime p) :=
        (slabMk_space_slabTime p).symm
      conv_lhs => rhs; rw [this]
      rw [dist_slabMk, sub_self, abs_zero, Real.sqrt_zero, add_zero, dist_eq_norm,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [hdist, dist_eq_norm] at hd
    simpa [HolderSpace.slabSpaceIsometryEquivLIE_apply, slabSpaceMap_eq_slabMk] using hd
  · have h1 : Tendsto (fun h : ℝ ↦ |h| * ‖e‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h| * ‖e‖) (𝓝 (0 : ℝ)) (𝓝 (|0| * ‖e‖)) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun h : ℝ ↦ (|h| * ‖e‖) ^ (α : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hα_pos.ne'] using
        ((Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hα_pos.le)).tendsto).comp h1
    simpa using h2.const_mul ‖f‖

/-- Spatial difference quotients of a slab `HolderSpace α` function whose directional derivative
belongs to `HolderSpace α` converge in `HolderSpace β` (`β < α`) to the directional derivative. -/
theorem tendsto_holderSpace_diffQuot_cast {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {t₀ t₁ : ℝ} {α β : ℝ≥0} (hβα : β < α) (e : E)
    (f df : HolderSpace α (slab (E := E) t₀ t₁) Y)
    (hdf : ∀ (t : Icc t₀ t₁) (x : E),
      HasDerivAt (fun r : ℝ ↦ f (slabMk (x + r • e) t)) (df (slabMk x t)) 0) :
    Tendsto (fun h : ℝ ↦ HolderSpace.inclusionL hβα.le
      (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • e)) f - f)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (HolderSpace.inclusionL hβα.le df)) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast pos_of_gt hβα
  have hderiv_at : ∀ (t : Icc t₀ t₁) (x : E) (r : ℝ),
      HasDerivAt (fun s : ℝ ↦ f (slabMk (x + s • e) t)) (df (slabMk (x + r • e) t)) r := by
    intro t x r
    have h0 : HasDerivAt (fun s : ℝ ↦ s - r) 1 r := (hasDerivAt_id r).sub_const r
    have hg0 : HasDerivAt (fun u : ℝ ↦ f (slabMk (x + r • e + u • e) t))
        (df (slabMk (x + r • e) t)) ((fun s : ℝ ↦ s - r) r) := by
      simpa [sub_self] using hdf t (x + r • e)
    have h := HasDerivAt.scomp (g₁ := fun u : ℝ ↦ f (slabMk (x + r • e + u • e) t))
      (h := fun s : ℝ ↦ s - r) r hg0 h0
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp)
    simp only [Function.comp_def, sub_smul]
    congr 2; abel
  refine HolderSpace.tendsto_inclusionL_of_tendsto_toBoundedContinuousFunction hβα (K := 2 * ‖df‖)
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hsup : ∀ p : slab (E := E) t₀ t₁,
        ‖(h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
          (IsometryEquiv.addRight (h • e)) f - f)) p‖ ≤ ‖df‖ := by
      intro p
      set x := (p : ParabolicSpaceTime E).space
      set t := slabTime p
      have hmv : ‖f (slabMk (x + h • e) t) - f (slabMk x t)‖ ≤ ‖df‖ * |h| := by
        have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (f := fun s : ℝ ↦ f (slabMk (x + s • e) t))
          (fun s _ ↦ (hderiv_at t x s).differentiableAt)
          (fun s _ ↦ by
            rw [(hderiv_at t x s).deriv]
            exact df.norm_apply_le _)
          convex_univ (mem_univ (0 : ℝ)) (mem_univ h)
        simpa [Real.norm_eq_abs] using this
      have h1 : ‖(h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
          (IsometryEquiv.addRight (h • e)) f - f)) p‖ =
          |h|⁻¹ * ‖f (slabMk (x + h • e) t) - f (slabMk x t)‖ := by
        rw [HolderSpace.smul_apply, HolderSpace.sub_apply,
          HolderSpace.slabSpaceIsometryEquivLIE_apply, slabSpaceMap_eq_slabMk,
          IsometryEquiv.addRight_apply, norm_smul, Real.norm_eq_abs, abs_inv]
        simp [x, t, slabMk_space_slabTime]
      rw [h1]
      have habs : 0 < |h| := abs_pos.mpr hh
      calc |h|⁻¹ * ‖f (slabMk (x + h • e) t) - f (slabMk x t)‖
          ≤ |h|⁻¹ * (‖df‖ * |h|) := by gcongr
        _ = ‖df‖ := by field_simp
    have hhol : HolderWith ‖df‖₊ α (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
        (IsometryEquiv.addRight (h • e)) f - f)) := by
      refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
      set x := (p : ParabolicSpaceTime E).space
      set y := (q : ParabolicSpaceTime E).space
      set t := slabTime p
      set s := slabTime q
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (f := fun r : ℝ ↦ f (slabMk (x + r • e) t) - f (slabMk (y + r • e) s))
        (fun r _ ↦ ((hderiv_at t x r).sub (hderiv_at s y r)).differentiableAt)
        (fun r _ ↦ by
          have hd_sub : HasDerivAt
              (fun r : ℝ ↦ f (slabMk (x + r • e) t) - f (slabMk (y + r • e) s))
              (df (slabMk (x + r • e) t) - df (slabMk (y + r • e) s)) r :=
            (hderiv_at t x r).sub (hderiv_at s y r)
          rw [hd_sub.deriv]
          have hd := df.holderWith_nnnorm.dist_le
            (slabMk (x + r • e) t) (slabMk (y + r • e) s)
          have hdeq : dist (slabMk (x + r • e) t) (slabMk (y + r • e) s) = dist p q := by
            rw [dist_slabMk, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm,
              Subtype.dist_eq, ParabolicSpaceTime.dist_eq]
            simp [x, y, t, s, coe_slabTime]
          rw [hdeq, dist_eq_norm] at hd
          exact hd)
        convex_univ (mem_univ (0 : ℝ)) (mem_univ h)
      simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmv
      have hrew : dist ((h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
            (IsometryEquiv.addRight (h • e)) f - f)) p)
          ((h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
            (IsometryEquiv.addRight (h • e)) f - f)) q) =
          |h|⁻¹ * ‖(f (slabMk (x + h • e) t) - f (slabMk (y + h • e) s)) -
            (f (slabMk x t) - f (slabMk y s))‖ := by
        rw [dist_eq_norm]
        have hsubeq : (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
              (IsometryEquiv.addRight (h • e)) f - f)) p -
            (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
              (IsometryEquiv.addRight (h • e)) f - f)) q =
            h⁻¹ • ((f (slabMk (x + h • e) t) - f (slabMk (y + h • e) s)) -
              (f (slabMk x t) - f (slabMk y s))) := by
          simp only [HolderSpace.smul_apply, HolderSpace.sub_apply,
            HolderSpace.slabSpaceIsometryEquivLIE_apply, slabSpaceMap_eq_slabMk,
            IsometryEquiv.addRight_apply, x, y, t, s, slabMk_space_slabTime, smul_sub]
          abel
        rw [hsubeq, norm_smul, Real.norm_eq_abs, abs_inv]
      rw [hrew]
      have habs : 0 < |h| := abs_pos.mpr hh
      calc |h|⁻¹ * ‖(f (slabMk (x + h • e) t) - f (slabMk (y + h • e) s)) -
            (f (slabMk x t) - f (slabMk y s))‖
          ≤ |h|⁻¹ * (↑‖df‖₊ * dist p q ^ (α : ℝ) * |h|) :=
            mul_le_mul_of_nonneg_left hmv (by positivity)
        _ = ↑‖df‖₊ * dist p q ^ (α : ℝ) := by field_simp
    calc ‖h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
          (IsometryEquiv.addRight (h • e)) f - f)‖
        ≤ ‖df‖ + (‖df‖₊ : ℝ) :=
          HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg df) hsup hhol
      _ = 2 * ‖df‖ := by simp [two_mul]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun h : ℝ ↦ ‖df‖ * (|h| * ‖e‖) ^ (α : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
      set x := (p : ParabolicSpaceTime E).space
      set t := slabTime p
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (f := fun r : ℝ ↦ f (slabMk (x + r • e) t) - r • df p)
        (s := Set.uIcc 0 h)
        (fun r _ ↦ ((hderiv_at t x r).sub ((hasDerivAt_id r).smul_const (df p))).differentiableAt)
        (fun r hr ↦ by
          have hd_sub : HasDerivAt (fun r : ℝ ↦ f (slabMk (x + r • e) t) - r • df p)
              (df (slabMk (x + r • e) t) - (1 : ℝ) • df p) r :=
            (hderiv_at t x r).sub ((hasDerivAt_id r).smul_const (df p))
          rw [hd_sub.deriv, one_smul]
          have hd := df.holderWith_nnnorm.dist_le (slabMk (x + r • e) t) p
          have hdist : dist (slabMk (x + r • e) t) p = |r| * ‖e‖ := by
            have : p = slabMk x t := (slabMk_space_slabTime p).symm
            conv_lhs => rhs; rw [this]
            rw [dist_slabMk, sub_self, abs_zero, Real.sqrt_zero, add_zero, dist_eq_norm,
              add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          rw [hdist, dist_eq_norm] at hd
          have hr_le : |r| ≤ |h| := by
            rcases le_total 0 h with h0 | h0
            · rw [Set.uIcc_of_le h0] at hr
              rw [abs_of_nonneg hr.1, abs_of_nonneg h0]; exact hr.2
            · rw [Set.uIcc_of_ge h0] at hr
              rw [abs_of_nonpos hr.2, abs_of_nonpos h0]; linarith [hr.1]
          calc ‖df (slabMk (x + r • e) t) - df p‖
              ≤ ‖df‖ * (|r| * ‖e‖) ^ (α : ℝ) := by simpa using hd
            _ ≤ ‖df‖ * (|h| * ‖e‖) ^ (α : ℝ) := by gcongr)
        (convex_uIcc 0 h) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
      simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmv
      have hrew : ‖(h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
          (IsometryEquiv.addRight (h • e)) f - f) - df) p‖ =
          |h|⁻¹ * ‖(f (slabMk (x + h • e) t) - h • df p) - f (slabMk x t)‖ := by
        have heq : (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
              (IsometryEquiv.addRight (h • e)) f - f) - df) p =
            h⁻¹ • ((f (slabMk (x + h • e) t) - h • df p) - f (slabMk x t)) := by
          simp only [HolderSpace.sub_apply, HolderSpace.smul_apply,
            HolderSpace.slabSpaceIsometryEquivLIE_apply, slabSpaceMap_eq_slabMk,
            IsometryEquiv.addRight_apply, x, t, slabMk_space_slabTime, smul_sub, smul_smul,
            inv_mul_cancel₀ hh, one_smul]
          abel
        rw [heq, norm_smul, Real.norm_eq_abs, abs_inv]
      rw [_root_.sub_apply, HolderSpace.toBoundedContinuousFunction_apply,
        HolderSpace.toBoundedContinuousFunction_apply, ← HolderSpace.sub_apply, hrew]
      have habs : 0 < |h| := abs_pos.mpr hh
      calc |h|⁻¹ * ‖(f (slabMk (x + h • e) t) - h • df p) - f (slabMk x t)‖
          ≤ |h|⁻¹ * (‖df‖ * (|h| * ‖e‖) ^ (α : ℝ) * |h|) :=
            mul_le_mul_of_nonneg_left hmv (by positivity)
        _ = ‖df‖ * (|h| * ‖e‖) ^ (α : ℝ) := by field_simp
    · have h1 : Tendsto (fun h : ℝ ↦ |h| * ‖e‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun h : ℝ ↦ |h| * ‖e‖) (𝓝 (0 : ℝ)) (𝓝 (|0| * ‖e‖)) :=
          (continuous_abs.mul continuous_const).tendsto 0
        simpa using h0.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun h : ℝ ↦ (|h| * ‖e‖) ^ (α : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hα_pos.ne'] using
          ((Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hα_pos.le)).tendsto).comp h1
      simpa using h2.const_mul ‖df‖

private theorem diffQuot_secondFDeriv_bound {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : E)
    (F : E → Y) (hF : ContDiff ℝ 2 F) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B) {h : ℝ} (hh : h ≠ 0) (x : E) :
    ‖h⁻¹ • (F (x + h • e) - F x) - fderiv ℝ F x e‖ ≤ B * ‖e‖ ^ 2 * |h| := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ F (x + s • e) - s • fderiv ℝ F x e)
      (fderiv ℝ F (x + r • e) e - fderiv ℝ F x e) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • e) e r := by
      simpa using ((hasDerivAt_id r).smul_const e).const_add x
    have h2 := ((hF.differentiable two_ne_zero (x + r • e)).hasFDerivAt.comp_hasDerivAt r h1)
    have h3 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F x e) (fderiv ℝ F x e) r := by
      simpa using (hasDerivAt_id r).smul_const (fderiv ℝ F x e)
    exact h2.sub h3
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := fun s : ℝ ↦ F (x + s • e) - s • fderiv ℝ F x e) (s := Set.uIcc 0 h)
    (fun r _ ↦ (hderiv r).differentiableAt)
    (fun r hr ↦ by
      rw [(hderiv r).deriv]
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := fderiv ℝ F)
        (fun z _ ↦ ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z))
        (fun z _ ↦ by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          exact hB z)
        convex_univ (mem_univ x) (mem_univ (x + r • e))
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
      have hr_le : |r| ≤ |h| := by
        rcases le_total 0 h with h0 | h0
        · rw [Set.uIcc_of_le h0] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg h0]; exact hr.2
        · rw [Set.uIcc_of_ge h0] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos h0]; linarith [hr.1]
      calc ‖fderiv ℝ F (x + r • e) e - fderiv ℝ F x e‖
          = ‖(fderiv ℝ F (x + r • e) - fderiv ℝ F x) e‖ := rfl
        _ ≤ ‖fderiv ℝ F (x + r • e) - fderiv ℝ F x‖ * ‖e‖ :=
            ContinuousLinearMap.le_opNorm _ e
        _ ≤ (B * (|r| * ‖e‖)) * ‖e‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg e)
        _ ≤ (B * (|h| * ‖e‖)) * ‖e‖ := by gcongr
        _ = B * ‖e‖ ^ 2 * |h| := by ring)
    (convex_uIcc 0 h) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmv
  have hrew : h⁻¹ • (F (x + h • e) - F x) - fderiv ℝ F x e =
      h⁻¹ • ((F (x + h • e) - h • fderiv ℝ F x e) - F x) := by
    rw [smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]
    abel
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv]
  have habs : 0 < |h| := abs_pos.mpr hh
  calc |h|⁻¹ * ‖F (x + h • e) - h • fderiv ℝ F x e - F x‖
      ≤ |h|⁻¹ * (B * ‖e‖ ^ 2 * |h| * |h|) := by gcongr
    _ = B * ‖e‖ ^ 2 * |h| := by field_simp

/-- Spatial difference quotients of a compactly supported `C^5` function converge in
`CkHolderSpace 2 β E F` to its directional derivative. -/
theorem tendsto_ckHolderSpace_diffQuot_of_compactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : ℝ≥0} (hβ : β ≤ 1) (e : E)
    {g : E → F} (hg : ContDiff ℝ 5 g) (hsupp : HasCompactSupport g) :
    Tendsto
      (fun h : ℝ ↦
        ckHolderSpaceOfCompactSupport hβ
          ((((hg.comp (contDiff_id.add contDiff_const)).sub hg).const_smul h⁻¹).of_le
            (by norm_num))
          (HasCompactSupport.smul_left (f := fun _ : E ↦ h⁻¹)
            ((hsupp.comp_homeomorph (Homeomorph.addRight (h • e))).sub hsupp)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (ckHolderSpaceOfCompactSupport hβ
        ((hg.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const)
        ((hsupp.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] F ↦ L e) rfl))) := by
  let dg : E → F := fun x ↦ fderiv ℝ g x e
  have hdg : ContDiff ℝ 4 dg := (hg.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const
  have hdg3 : ContDiff ℝ 3 dg := hdg.of_le (by norm_num)
  have hdg_supp : HasCompactSupport dg :=
    (hsupp.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] F ↦ L e) rfl
  let g_h : ℝ → E → F := fun h x ↦ h⁻¹ • (g (x + h • e) - g x)
  have hgh_cd : ∀ h, ContDiff ℝ 5 (g_h h) := fun h ↦
    ((hg.comp (contDiff_id.add contDiff_const)).sub hg).const_smul h⁻¹
  have hgh_supp : ∀ h, HasCompactSupport (g_h h) := fun h ↦
    HasCompactSupport.smul_left (f := fun _ : E ↦ h⁻¹)
      ((hsupp.comp_homeomorph (Homeomorph.addRight (h • e))).sub hsupp)
  have hiter_diff : ∀ {k : ℕ}, k ≤ 3 → ∀ (h : ℝ) (x : E),
      iteratedFDeriv ℝ k (g_h h) x =
        h⁻¹ • (iteratedFDeriv ℝ k g (x + h • e) - iteratedFDeriv ℝ k g x) := by
    intro k hk h x
    have htr_cd : ContDiff ℝ 5 (fun y ↦ g (y + h • e)) :=
      hg.comp (contDiff_id.add contDiff_const)
    have hsub_cd : ContDiff ℝ 5 ((fun y ↦ g (y + h • e)) - g) := htr_cd.sub hg
    have htrans : iteratedFDeriv ℝ k (fun y ↦ g (y + h • e)) x =
        iteratedFDeriv ℝ k g (x + h • e) := by
      simpa using iteratedFDeriv_comp_add_right (f := g) k (h • e) x
    have hk5 : (k : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hk.trans (by decide)
    have h1 : (g_h h) = h⁻¹ • ((fun y ↦ g (y + h • e)) - g) := rfl
    rw [h1, iteratedFDeriv_const_smul_apply (hsub_cd.contDiffAt.of_le hk5),
      iteratedFDeriv_sub_apply (htr_cd.contDiffAt.of_le hk5) (hg.contDiffAt.of_le hk5), htrans]
  have hiter_dg : ∀ {k : ℕ}, k ≤ 3 → ∀ (x : E),
      iteratedFDeriv ℝ k dg x = fderiv ℝ (iteratedFDeriv ℝ k g) x e := by
    intro k hk x
    induction k generalizing x with
    | zero =>
      ext v
      have h0 : fderiv ℝ (iteratedFDeriv ℝ 0 g) x e v = fderiv ℝ g x e := by
        let curry0CLM := (continuousMultilinearCurryFin0 ℝ E F).symm
          |>.toContinuousLinearEquiv.toContinuousLinearMap
        have hcomp : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 0 g y)
            (curry0CLM.comp (fderiv ℝ g x)) x :=
          curry0CLM.hasFDerivAt.comp x (hg.differentiable (by norm_num) x).hasFDerivAt
        rw [hcomp.fderiv]
        simp [curry0CLM]
      simpa [dg, iteratedFDeriv_zero_apply] using h0.symm
    | succ k ih =>
      have hk3 : k ≤ 3 := Nat.le_of_succ_le hk
      have hk5 : (2 + (k : WithTop ℕ∞)) ≤ 5 := by norm_cast; omega
      have hfun : iteratedFDeriv ℝ k dg = fun y ↦ fderiv ℝ (iteratedFDeriv ℝ k g) y e :=
        funext (ih hk3)
      ext v
      rw [iteratedFDeriv_succ_apply_left, hfun]
      have hL : HasFDerivAt (fun y ↦ fderiv ℝ (iteratedFDeriv ℝ k g) y e)
          ((ContinuousLinearMap.apply ℝ _ e).comp
            (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k g)) x)) x := by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.apply ℝ (E [×k]→L[ℝ] F) e).hasFDerivAt.comp x
            (((hg.iteratedFDeriv_right (i := k) (m := 2) hk5).fderiv_right (m := 1)
              (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      rw [hL.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      have hsymm := (hg.contDiffAt (x := x).iteratedFDeriv_right (i := k) (m := 2)
        hk5).isSymmSndFDerivAt (by simp) (v 0) e
      rw [hsymm]
      let curCLM := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap
      have hcur : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ (k + 1) g y)
          (curCLM.comp (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ k g)) x)) x := by
        have heq : iteratedFDeriv ℝ (k + 1) g =
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm ∘
              fderiv ℝ (iteratedFDeriv ℝ k g) := by
          ext y m
          simp [iteratedFDeriv_succ_eq_comp_left]
        rw [heq]
        exact curCLM.hasFDerivAt.comp x
          (((hg.iteratedFDeriv_right (i := k) (m := 2) hk5).fderiv_right (m := 1)
            (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      rw [hcur.fderiv]
      simp only [ContinuousLinearMap.comp_apply, curCLM]
      rfl
  -- Now bound `‖g_h h - dg‖` in `CkHolderSpace 2 β E F` by `C * |h|`.
  obtain ⟨M₂, hM₂⟩ := (hsupp.iteratedFDeriv 2).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (by norm_num))
  obtain ⟨M₃, hM₃⟩ := (hsupp.iteratedFDeriv 3).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (by norm_num))
  obtain ⟨M₄, hM₄⟩ := (hsupp.iteratedFDeriv 4).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (by norm_num))
  obtain ⟨M₅, hM₅⟩ := (hsupp.iteratedFDeriv 5).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (by norm_num))
  have hM20 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hM30 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0)
  have hM40 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ 0)
  have hM50 : 0 ≤ M₅ := (norm_nonneg _).trans (hM₅ 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C_tot : ℝ := (M₂ + M₃ + 3 * M₄ + M₅) * ‖e‖ ^ 2 + 1
  have hC_pos : 0 < C_tot := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hC_pos)),
    self_mem_nhdsWithin] with h hh_ball (hh : h ≠ 0)
  have habs_lt : |h| < ε / C_tot := by simpa [Real.dist_eq] using hh_ball
  rw [dist_eq_norm]
  set u := ckHolderSpaceOfCompactSupport hβ ((hgh_cd h).of_le (by norm_num)) (hgh_supp h) -
    ckHolderSpaceOfCompactSupport hβ hdg3 hdg_supp
  have hcoe : (u : E → F) = g_h h - dg := by
    ext y; simp [u, CkHolderSpace.coe_sub, g_h, dg]
  have hu_iter : ∀ {i : ℕ}, i ≤ 3 → ∀ (x : E),
      iteratedFDeriv ℝ i u x =
        h⁻¹ • (iteratedFDeriv ℝ i g (x + h • e) - iteratedFDeriv ℝ i g x) -
          fderiv ℝ (iteratedFDeriv ℝ i g) x e := by
    intro i hi x
    have hi4 : (i : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hi.trans (by decide)
    rw [hcoe, iteratedFDeriv_sub_apply ((hgh_cd h).contDiffAt.of_le (hi4.trans (by norm_num)))
      (hdg.contDiffAt.of_le hi4), hiter_diff hi h x, hiter_dg hi x]
  have hb0 : ∀ x, ‖iteratedFDeriv ℝ 0 u x‖ ≤ M₂ * ‖e‖ ^ 2 * |h| := fun x ↦ by
    rw [hu_iter (by decide) x]
    exact diffQuot_secondFDeriv_bound e (iteratedFDeriv ℝ 0 g)
      (hg.iteratedFDeriv_right (by norm_num)) hM20
      (fun z ↦ by rw [norm_iteratedFDeriv_iteratedFDeriv]; exact hM₂ z) hh x
  have hb1 : ∀ x, ‖iteratedFDeriv ℝ 1 u x‖ ≤ M₃ * ‖e‖ ^ 2 * |h| := fun x ↦ by
    rw [hu_iter (by decide) x]
    exact diffQuot_secondFDeriv_bound e (iteratedFDeriv ℝ 1 g)
      (hg.iteratedFDeriv_right (by norm_num)) hM30
      (fun z ↦ by rw [norm_iteratedFDeriv_iteratedFDeriv]; exact hM₃ z) hh x
  have hb2 : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₄ * ‖e‖ ^ 2 * |h| := fun x ↦ by
    rw [hu_iter (by decide) x]
    exact diffQuot_secondFDeriv_bound e (iteratedFDeriv ℝ 2 g)
      (hg.iteratedFDeriv_right (by norm_num)) hM40
      (fun z ↦ by rw [norm_iteratedFDeriv_iteratedFDeriv]; exact hM₄ z) hh x
  have hb3 : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ 2 u) x‖ ≤ M₅ * ‖e‖ ^ 2 * |h| := fun x ↦ by
    rw [norm_fderiv_iteratedFDeriv, hu_iter (by decide) x]
    exact diffQuot_secondFDeriv_bound e (iteratedFDeriv ℝ 3 g)
      (hg.iteratedFDeriv_right (by norm_num)) hM50
      (fun z ↦ by rw [norm_iteratedFDeriv_iteratedFDeriv]; exact hM₅ z) hh x
  have hhol2 : (nnHolderNorm β (iteratedFDeriv ℝ 2 u) : ℝ) ≤
      (M₅ + 2 * M₄) * ‖e‖ ^ 2 * |h| := by
    have hdiff2 : Differentiable ℝ (iteratedFDeriv ℝ 2 u) := by
      rw [hcoe]
      exact (((hgh_cd h).of_le (by norm_num)).sub hdg).differentiable_iteratedFDeriv
        (m := 2) (by norm_num)
    have hH := TauCeti.holderWith_of_norm_le_of_norm_fderiv_le (α := β) hβ hdiff2
      (N₀ := (M₄ * ‖e‖ ^ 2 * |h|).toNNReal)
      (N₁ := (M₅ * ‖e‖ ^ 2 * |h|).toNNReal)
      (fun x ↦ (hb2 x).trans (Real.le_coe_toNNReal _))
      (fun x ↦ (hb3 x).trans (Real.le_coe_toNNReal _))
    have hle : (nnHolderNorm β (iteratedFDeriv ℝ 2 u) : ℝ) ≤
        ((M₅ * ‖e‖ ^ 2 * |h|).toNNReal : ℝ) + 2 * ((M₄ * ‖e‖ ^ 2 * |h|).toNNReal : ℝ) := by
      exact_mod_cast hH.nnholderNorm_le
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)] at hle
    linarith
  have hnorm_u : ‖u‖ ≤ C_tot * |h| := by
    rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
    have h0 : ‖u.iteratedFDeriv 0‖ ≤ M₂ * ‖e‖ ^ 2 * |h| :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ by
        rw [← CkHolderSpace.iteratedFDeriv_eq u 0]; exact hb0 x
    have h1 : ‖u.iteratedFDeriv 1‖ ≤ M₃ * ‖e‖ ^ 2 * |h| :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ by
        rw [← CkHolderSpace.iteratedFDeriv_eq u 1]; exact hb1 x
    have h2 : ‖u.iteratedFDeriv 2‖ ≤ M₄ * ‖e‖ ^ 2 * |h| :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ by
        rw [← CkHolderSpace.iteratedFDeriv_eq u 2]; exact hb2 x
    have habs0 : 0 ≤ |h| := abs_nonneg h
    nlinarith [h0, h1, h2, hhol2]
  calc ‖u‖ ≤ C_tot * |h| := hnorm_u
    _ < C_tot * (ε / C_tot) := mul_lt_mul_of_pos_left habs_lt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end HolderHelpers

/-! ### 2. Spatial differentiation in `ParabolicC2HolderSpace` -/

section SpatialDifferentiation

/-- Helper: `ParabolicC2HolderSpace` spatial first partial derivative in `HolderSpace α`. -/
def parabolicSpatialPartialHolder {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁} {α : ℝ≥0} (hα : α ≤ 1)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) (i : Fin d) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ :=
  HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1))
    (spatialFDerivHolderL hα u)

/-- Pointwise evaluation of `parabolicSpatialPartialHolder` equals the directional spatial
derivative along the `i`-th coordinate basis vector. -/
@[simp]
theorem parabolicSpatialPartialHolder_apply {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁} {α : ℝ≥0}
    (hα : α ≤ 1) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) (i : Fin d)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    parabolicSpatialPartialHolder hα u i p =
      spatialFDerivL u p (EuclideanSpace.single i 1) := by
  simp [parabolicSpatialPartialHolder]

/-- Helper: `ParabolicC2HolderSpace` spatial second partial derivative in `HolderSpace α`. -/
def parabolicSpatialSecondPartialHolder {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁} {α : ℝ≥0}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) (i j : Fin d) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ :=
  HolderSpace.compLeftL
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)))
    (spatialSecondFDerivL u)

/-- Pointwise evaluation of `parabolicSpatialSecondPartialHolder` equals the mixed second spatial
derivative along the `i`-th and `j`-th coordinate basis vectors. -/
@[simp]
theorem parabolicSpatialSecondPartialHolder_apply {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁} {α : ℝ≥0}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht) (i j : Fin d)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    parabolicSpatialSecondPartialHolder u i j p =
      spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [parabolicSpatialSecondPartialHolder]

private theorem tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem diffQuot_parabolicOperator_eq {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβα : β < α) (hα : α ≤ 1)
    (a : Fin d → Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (ek : EuclideanSpace ℝ (Fin d))
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (hv_pde : euclideanParabolicOperatorL hα a b c v = 0) (h : ℝ) :
    euclideanParabolicOperatorL (hβα.le.trans hα)
      (fun i j ↦ HolderSpace.inclusionL hβα.le (a i j))
      (fun i ↦ HolderSpace.inclusionL hβα.le (b i))
      (HolderSpace.inclusionL hβα.le c)
      (h⁻¹ • (parabolicC2Cast hβα.le (translateLIE α ℝ ht (h • ek) v) -
        parabolicC2Cast hβα.le v)) =
      ∑ i, ∑ j, HolderSpace.inclusionL hβα.le
            (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
              (IsometryEquiv.addRight (h • ek)) (a i j) - a i j)) *
          HolderSpace.inclusionL hβα.le
            (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • ek))
              (parabolicSpatialSecondPartialHolder v i j)) +
        ∑ i, HolderSpace.inclusionL hβα.le
            (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
              (IsometryEquiv.addRight (h • ek)) (b i) - b i)) *
          HolderSpace.inclusionL hβα.le
            (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • ek))
              (parabolicSpatialPartialHolder hα v i)) +
        HolderSpace.inclusionL hβα.le
            (h⁻¹ • (HolderSpace.slabSpaceIsometryEquivLIE
              (IsometryEquiv.addRight (h • ek)) c - c)) *
          HolderSpace.inclusionL hβα.le
            (HolderSpace.slabSpaceIsometryEquivLIE (IsometryEquiv.addRight (h • ek))
              (valueHolderL hα v)) := by
  ext p
  have hv0 := congrArg (fun f : HolderSpace α _ ℝ ↦ f p) hv_pde
  have hv1 := congrArg (fun f : HolderSpace α _ ℝ ↦
    f (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))) hv_pde
  simp only [euclideanParabolicOperatorL_apply, HolderSpace.zero_apply] at hv0 hv1
  simp only [map_smul, map_sub, HolderSpace.smul_apply, HolderSpace.sub_apply,
    euclideanParabolicOperatorL_apply, timeDerivL_parabolicC2Cast,
    spatialSecondFDerivL_parabolicC2Cast, spatialFDerivL_parabolicC2Cast,
    parabolicC2Cast_apply, timeDerivL_translateLIE,
    spatialSecondFDerivL_translateLIE, spatialFDerivL_translateLIE,
    translateLIE_apply, HolderSpace.add_apply, HolderSpace.sum_apply,
    HolderSpace.mul_apply, HolderSpace.inclusionL_apply,
    HolderSpace.slabSpaceIsometryEquivLIE_apply, slabSpaceMap_eq_slabMk,
    IsometryEquiv.addRight_apply, parabolicSpatialSecondPartialHolder_apply,
    parabolicSpatialPartialHolder_apply, valueHolderL_apply, smul_eq_mul]
  have hdiff_eq :
      (timeDerivL v (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) -
        (∑ i, ∑ j, a i j p *
            spatialSecondFDerivL v
              (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i p *
            spatialFDerivL v
              (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
              (EuclideanSpace.single i 1) +
          c p * v (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)))) -
      (timeDerivL v p -
        (∑ i, ∑ j, a i j p * spatialSecondFDerivL v p (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) +
          ∑ i, b i p * spatialFDerivL v p (EuclideanSpace.single i 1) +
          c p * v p)) =
      ∑ i, ∑ j, (a i j (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) -
            a i j p) *
          spatialSecondFDerivL v
            (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, (b i (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) - b i p) *
          spatialFDerivL v (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1) +
        (c (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) - c p) *
          v (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) := by
    have hsum2 : ∑ i, ∑ j,
          (a i j (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) - a i j p) *
          spatialSecondFDerivL v
            (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (∑ i, ∑ j, a i j (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) *
          spatialSecondFDerivL v
            (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        (∑ i, ∑ j, a i j p *
          spatialSecondFDerivL v
            (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    have hsum1 : ∑ i,
          (b i (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) - b i p) *
          spatialFDerivL v (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1) =
        (∑ i, b i (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p)) *
          spatialFDerivL v (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1)) -
        (∑ i, b i p *
          spatialFDerivL v (slabMk ((p : ParabolicSpaceTime _).space + h • ek) (slabTime p))
            (EuclideanSpace.single i 1)) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hsum2, hsum1]
    linarith
  rw [hdiff_eq]
  simp only [mul_add, Finset.mul_sum, mul_assoc]

/-- **Spatial differentiation for forward parabolic Cauchy problems.** If
`v ∈ C^{2+α, 1+α/2}` solves `P v = 0` with compactly supported `C^5` initial datum `g`, and the
coefficients `a, b, c` have spatial `e_k`-derivatives `da, db, dc ∈ HolderSpace α`, then for any
`0 < β < α ≤ 1`, `∂_k v` belongs to `ParabolicC2HolderSpace β` and solves the differentiated
equation `P (∂_k v) = ∑ i j, da i j * ∂_i ∂_j v + ∑ i, db i * ∂_i v + dc * v` with initial
datum `∂_k g`. -/
theorem exists_spatialPartial_forward {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β < α) (hα : α ≤ 1)
    (a : Fin d → Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (c : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (k : Fin d)
    (da : Fin d → Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (dc : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (hda : ∀ i j (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ ↦ a i j (slabMk (x + r • EuclideanSpace.single k 1) t))
        (da i j (slabMk x t)) 0)
    (hdb : ∀ i (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ ↦ b i (slabMk (x + r • EuclideanSpace.single k 1) t))
        (db i (slabMk x t)) 0)
    (hdc : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ ↦ c (slabMk (x + r • EuclideanSpace.single k 1) t))
        (dc (slabMk x t)) 0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 5 g) (hsupp : HasCompactSupport g)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (hv_pde : euclideanParabolicOperatorL hα a b c v = 0)
    (hv_init : ∀ x, v (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = g x) :
    ∃ w : ParabolicC2HolderSpace β (EuclideanSpace ℝ (Fin d)) ℝ ht,
      (∀ p, w p = spatialFDerivL v p (EuclideanSpace.single k 1)) ∧
      (∀ p, euclideanParabolicOperatorL (hβα.le.trans hα)
          (fun i j ↦ HolderSpace.inclusionL hβα.le (a i j))
          (fun i ↦ HolderSpace.inclusionL hβα.le (b i))
          (HolderSpace.inclusionL hβα.le c) w p =
        ∑ i, ∑ j, da i j p *
            spatialSecondFDerivL v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, db i p * spatialFDerivL v p (EuclideanSpace.single i 1) +
          dc p * v p) ∧
      (∀ x, w (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) =
        fderiv ℝ g x (EuclideanSpace.single k 1)) := by
  have hβ_lt_one : β < 1 := lt_of_lt_of_le hβα hα
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  let a' := fun i j ↦ HolderSpace.inclusionL hβα.le (a i j)
  let b' := fun i ↦ HolderSpace.inclusionL hβα.le (b i)
  let c' := HolderSpace.inclusionL hβα.le c
  have ha' : ∀ (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ := fun p ξ ↦ by
    simpa [a'] using ha p ξ
  let e_fwd := euclideanCauchyDataCLE ht hβ hβ_lt_one a' b' c' hlam ha'
  let rhs : HolderSpace β (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ :=
    ∑ i, ∑ j, HolderSpace.inclusionL hβα.le (da i j) *
        HolderSpace.inclusionL hβα.le (parabolicSpatialSecondPartialHolder v i j) +
      ∑ i, HolderSpace.inclusionL hβα.le (db i) *
        HolderSpace.inclusionL hβα.le (parabolicSpatialPartialHolder hα v i) +
      HolderSpace.inclusionL hβα.le dc *
        HolderSpace.inclusionL hβα.le (valueHolderL hα v)
  let dg_ck : CkHolderSpace 2 β (EuclideanSpace ℝ (Fin d)) ℝ :=
    ckHolderSpaceOfCompactSupport (hβα.le.trans hα)
      ((hg.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const)
      ((hsupp.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L ek) rfl)
  obtain ⟨w, hw_def⟩ : ∃ w, w = e_fwd.symm (rhs, dg_ck) := ⟨_, rfl⟩
  let Dh : ℝ → ParabolicC2HolderSpace β (EuclideanSpace ℝ (Fin d)) ℝ ht := fun h ↦
    h⁻¹ • (parabolicC2Cast hβα.le (translateLIE α ℝ ht (h • ek) v) -
      parabolicC2Cast hβα.le v)
  have hT_Dh : ∀ h : ℝ, spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ (Dh h) =
      ckHolderSpaceOfCompactSupport (hβα.le.trans hα)
        ((((hg.comp (contDiff_id.add contDiff_const)).sub hg).const_smul h⁻¹).of_le
          (by norm_num))
        (HasCompactSupport.smul_left (f := fun _ ↦ h⁻¹)
          ((hsupp.comp_homeomorph (Homeomorph.addRight (h • ek))).sub hsupp)) := by
    intro h
    ext x
    simp only [Dh, map_smul, map_sub]
    rw [CkHolderSpace.coe_smul, CkHolderSpace.coe_sub]
    simp only [Pi.smul_apply, Pi.sub_apply, spatialTraceL_apply, smul_eq_mul,
      ckHolderSpaceOfCompactSupport_apply, Function.comp_apply, id_eq]
    rw [valueL_apply, valueL_apply, parabolicC2Cast_apply, parabolicC2Cast_apply]
    change h⁻¹ * (valueL (translateLIE α ℝ ht (h • ek) v)
      (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) - v (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩)) = _
    rw [translateLIE_apply, slabSpaceMap_slabMk, IsometryEquiv.addRight_apply, valueL_apply,
      hv_init, hv_init]
    rfl
  have hP_tend : Tendsto (fun h ↦ euclideanParabolicOperatorL (hβα.le.trans hα) a' b' c' (Dh h))
      (𝓝[≠] (0 : ℝ)) (𝓝 rhs) := by
    refine Tendsto.congr
      (fun h ↦ (diffQuot_parabolicOperator_eq hβα hα a b c ek v hv_pde h).symm) ?_
    refine ((tendsto_finset_sum' _ fun i _ ↦ tendsto_finset_sum' _ fun j _ ↦
      (tendsto_holderSpace_diffQuot_cast hβα ek (a i j) (da i j) (hda i j)).mul
        (tendsto_holderSpaceTranslate_cast hβα ek
          (parabolicSpatialSecondPartialHolder v i j))).add
      (tendsto_finset_sum' _ fun i _ ↦
        (tendsto_holderSpace_diffQuot_cast hβα ek (b i) (db i) (hdb i)).mul
          (tendsto_holderSpaceTranslate_cast hβα ek
            (parabolicSpatialPartialHolder hα v i)))).add
      ((tendsto_holderSpace_diffQuot_cast hβα ek c dc hdc).mul
        (tendsto_holderSpaceTranslate_cast hβα ek (valueHolderL hα v)))
  have hT_tend : Tendsto (fun h ↦ spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ (Dh h))
      (𝓝[≠] (0 : ℝ)) (𝓝 dg_ck) := by
    simp_rw [hT_Dh]
    exact tendsto_ckHolderSpace_diffQuot_of_compactSupport (hβα.le.trans hα) ek hg hsupp
  have hDh_tend : Tendsto Dh (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
    rw [hw_def]
    have hcomp := (e_fwd.symm.continuous.tendsto (rhs, dg_ck)).comp (hP_tend.prodMk_nhds hT_tend)
    refine hcomp.congr fun h ↦ ?_
    simp only [Function.comp_def]
    rw [← euclideanCauchyDataL_apply,
      ← euclideanCauchyDataCLE_apply ht hβ hβ_lt_one a' b' c' hlam ha' (Dh h)]
    exact e_fwd.symm_apply_apply (Dh h)
  have hw_eq : euclideanParabolicOperatorL (hβα.le.trans hα) a' b' c' w = rhs ∧
      spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ w = dg_ck :=
    (euclideanCauchyDataCLE_symm_eq_iff (ht := ht) (hα := hβ) (hα1 := hβ_lt_one)
      a' b' c' hlam ha' rhs dg_ck w).mp hw_def.symm
  refine ⟨w, fun p ↦ ?_, fun p ↦ ?_, fun x ↦ ?_⟩
  · have heval : Continuous
        (fun u : ParabolicC2HolderSpace β (EuclideanSpace ℝ (Fin d)) ℝ ht ↦ u p) :=
      (BoundedContinuousFunction.evalCLM ℝ p).continuous.comp valueL.continuous
    have h1 : Tendsto (fun h ↦ Dh h p) (𝓝[≠] (0 : ℝ)) (𝓝 (w p)) :=
      (heval.tendsto w).comp hDh_tend
    have h2 : Tendsto (fun h ↦ Dh h p) (𝓝[≠] (0 : ℝ))
        (𝓝 (spatialFDerivL v p ek)) := by
      have hd : HasDerivAt (fun r : ℝ ↦
          v (slabMk ((p : ParabolicSpaceTime _).space + r • ek) (slabTime p)))
          (spatialFDerivL v p ek) 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ (p : ParabolicSpaceTime _).space + r • ek) ek 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add (p : ParabolicSpaceTime _).space
        have hsp0 : HasFDerivAt (fun y ↦ v (slabMk y (slabTime p)))
            (spatialFDerivL v p) ((p : ParabolicSpaceTime _).space + (0 : ℝ) • ek) := by
          simpa [slabMk_space_slabTime] using
            v.hasSpatialFDerivAt (slabTime p) (p : ParabolicSpaceTime _).space
        exact hsp0.comp_hasDerivAt (0 : ℝ) hlin
      have hslope := hd.tendsto_slope_zero
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp only [Dh, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, smul_eq_mul,
        zero_add, zero_smul, add_zero]
      rw [valueL_apply, valueL_apply, parabolicC2Cast_apply, parabolicC2Cast_apply]
      change _ = h⁻¹ * (valueL (translateLIE α ℝ ht (h • ek) v) p - v p)
      rw [translateLIE_apply, slabSpaceMap_eq_slabMk, IsometryEquiv.addRight_apply,
        slabMk_space_slabTime]
    exact tendsto_nhds_unique h1 h2
  · have hp := congrArg (fun f : HolderSpace β _ ℝ ↦ f p) hw_eq.1
    rw [hp]
    dsimp only [rhs]
    simp only [HolderSpace.add_apply, HolderSpace.sum_apply, HolderSpace.mul_apply,
      HolderSpace.inclusionL_apply, parabolicSpatialSecondPartialHolder_apply,
      parabolicSpatialPartialHolder_apply, valueHolderL_apply]
  · have hx := congrArg (fun f : CkHolderSpace 2 β _ ℝ ↦ f x) hw_eq.2
    simpa [dg_ck, ek, spatialTraceL_apply] using hx

/-- **Spatial differentiation for backward parabolic terminal-value problems.** If
`v ∈ C^{2+α, 1+α/2}` solves `P_back v = 0` with compactly supported `C^5` terminal datum `F`,
and `a, b, c` have spatial `e_k`-derivatives `da, db, dc ∈ HolderSpace α`, then for any
`0 < β < α ≤ 1`, `∂_k v` belongs to `ParabolicC2HolderSpace β` and solves the differentiated
backward PDE with terminal datum `∂_k F`. -/
theorem exists_spatialPartial_backward {d : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β < α) (hα : α ≤ 1)
    (a : Fin d → Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (b : Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (c : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) (ξ : EuclideanSpace ℝ (Fin d)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (k : Fin d)
    (da : Fin d → Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (db : Fin d → HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (dc : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ)
    (hda : ∀ i j (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ ↦ a i j (slabMk (x + r • EuclideanSpace.single k 1) t))
        (da i j (slabMk x t)) 0)
    (hdb : ∀ i (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ ↦ b i (slabMk (x + r • EuclideanSpace.single k 1) t))
        (db i (slabMk x t)) 0)
    (hdc : ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ ↦ c (slabMk (x + r • EuclideanSpace.single k 1) t))
        (dc (slabMk x t)) 0)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 5 F) (hsupp : HasCompactSupport F)
    (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin d)) ℝ ht)
    (hv_pde : euclideanBackwardParabolicOperatorL hα a b c v = 0)
    (hv_term : ∀ x, v (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) = F x) :
    ∃ w : ParabolicC2HolderSpace β (EuclideanSpace ℝ (Fin d)) ℝ ht,
      (∀ p, w p = spatialFDerivL v p (EuclideanSpace.single k 1)) ∧
      (∀ p, euclideanBackwardParabolicOperatorL (hβα.le.trans hα)
          (fun i j ↦ HolderSpace.inclusionL hβα.le (a i j))
          (fun i ↦ HolderSpace.inclusionL hβα.le (b i))
          (HolderSpace.inclusionL hβα.le c) w p +
        (∑ i, ∑ j, da i j p *
            spatialSecondFDerivL v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, db i p * spatialFDerivL v p (EuclideanSpace.single i 1) +
          dc p * v p) = 0) ∧
      (∀ x, w (slabMk x ⟨t₁, right_mem_Icc.2 ht.le⟩) =
        fderiv ℝ F x (EuclideanSpace.single k 1)) := by
  -- Reverse time about `t₀ + t₁` and apply `exists_spatialPartial_forward`.
  have ha_eq : t₀ = t₀ + t₁ - t₁ := by ring
  have hb_eq : t₁ = t₀ + t₁ - t₀ := by ring
  let R := slabTimeReverse (E := EuclideanSpace ℝ (Fin d)) (t₀ + t₁) ha_eq hb_eq
  let revH := HolderSpace.compLipschitzL (α := α) (Y := ℝ) _ R.isometry.lipschitzWith
  let vR := timeReverseLIE (t₀ + t₁) ha_eq hb_eq v
  have hvR_pde : euclideanParabolicOperatorL hα
      (fun i j ↦ revH (a i j)) (fun i ↦ revH (b i)) (revH c) vR = 0 := by
    ext p
    have h1 := congrArg (fun f : HolderSpace _ _ ℝ ↦ f (R p)) hv_pde
    simp only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply] at h1
    simp only [euclideanParabolicOperatorL_apply, HolderSpace.zero_apply, vR,
      timeDerivL_timeReverseLIE, spatialSecondFDerivL_timeReverseLIE,
      spatialFDerivL_timeReverseLIE, timeReverseLIE_apply, revH, HolderSpace.compLipschitzL_apply]
    linarith
  have hvR_init : ∀ x, vR (slabMk x ⟨t₀, left_mem_Icc.2 ht.le⟩) = F x := fun x ↦ by
    rw [timeReverseLIE_apply, slabTimeReverse_slabMk, iccTimeReverse_apply, ← hv_term x]
    exact congrArg (fun t ↦ v (slabMk x t)) (Subtype.ext (by ring))
  have hrev_deriv : ∀ (f df : HolderSpace α
      (slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) ℝ),
      (∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun r : ℝ ↦ f (slabMk (x + r • EuclideanSpace.single k 1) t))
          (df (slabMk x t)) 0) →
      ∀ (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun r : ℝ ↦ (revH f) (slabMk (x + r • EuclideanSpace.single k 1) t))
          ((revH df) (slabMk x t)) 0 := fun f df h t x ↦ by
    simpa [revH, HolderSpace.compLipschitzL_apply, R, slabTimeReverse_slabMk] using
      h (iccTimeReverse (t₀ + t₁) ha_eq hb_eq t) x
  obtain ⟨wR, hwR_eq, hwR_pde, hwR_init⟩ := exists_spatialPartial_forward hβ hβα hα
    (fun i j ↦ revH (a i j)) (fun i ↦ revH (b i)) (revH c) hlam
    (fun p ξ ↦ by simpa [revH, HolderSpace.compLipschitzL_apply] using ha (R p) ξ) k
    (fun i j ↦ revH (da i j)) (fun i ↦ revH (db i)) (revH dc)
    (fun i j ↦ hrev_deriv (a i j) (da i j) (hda i j))
    (fun i ↦ hrev_deriv (b i) (db i) (hdb i))
    (hrev_deriv c dc hdc) hF hsupp vR hvR_pde hvR_init
  let w := timeReverseLIE (t₀ + t₁) ha_eq hb_eq wR
  have hRR : ∀ p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁,
      slabTimeReverse (E := EuclideanSpace ℝ (Fin d)) (t₀ + t₁) ha_eq hb_eq
        (slabTimeReverse (E := EuclideanSpace ℝ (Fin d)) (t₀ + t₁) ha_eq hb_eq p) = p := fun p ↦ by
    apply Subtype.ext
    apply ParabolicSpaceTime.ext
    · simp
    · simp
  refine ⟨w, fun p ↦ ?_, fun p ↦ ?_, fun x ↦ ?_⟩
  · rw [timeReverseLIE_apply, hwR_eq, spatialFDerivL_timeReverseLIE, hRR]
  · have hp := hwR_pde (R p)
    simp only [euclideanParabolicOperatorL_apply, HolderSpace.inclusionL_apply, revH,
      HolderSpace.compLipschitzL_apply, vR, spatialSecondFDerivL_timeReverseLIE,
      spatialFDerivL_timeReverseLIE, timeReverseLIE_apply, R, hRR] at hp
    simp only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.inclusionL_apply, w,
      timeDerivL_timeReverseLIE, spatialSecondFDerivL_timeReverseLIE,
      spatialFDerivL_timeReverseLIE, timeReverseLIE_apply]
    linarith
  · rw [timeReverseLIE_apply, slabTimeReverse_slabMk, iccTimeReverse_apply, ← hwR_init x]
    exact congrArg (fun t ↦ wR (slabMk x t)) (Subtype.ext (by ring))

end SpatialDifferentiation

end PaperLib.Analysis.ParabolicCauchyRegularity
