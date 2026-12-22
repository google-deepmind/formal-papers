/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryFlattening
public import TauCeti.Analysis.Fourier.HessianMultiplier
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension

/-!
# Half-Space Extension Operators and $L^p$ Multiplier Extensions

This module provides the foundational $L^p$-bounded linear operators on the split half-space
$H = \{(y_0, y') \in \mathbb{R} \times \mathbb{R}^2 : y_0 > 0\}$ used to construct the explicit
half-space Stokes solution operator:

1. Orthonormal bases on `Euclid2` and `Half3`, together with the half-space restriction,
   zero-extension, and odd-reflection operators `restrictH`, `extZeroH`, and `extOddH` on
   $L^p$ ($1 \le p \le \infty$).
2. Ball-and-height truncation `truncBall` and the $L^2 \to L^p$ extension operator
   `extendL2ToLp` (delegated to `LinearMap.strongTypeExtension`), with cross-exponent
   consistency on $L^{p_1} \cap L^{p_2}$.
3. The $L^p$-extended whole-space Hessian multipliers `hessianMultLp` ($1 < p < \infty$)
   on any nontrivial finite-dimensional real inner product space.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace TauCeti.PDE

/-! ### Section 1: Half-Space Geometry, Bases, and Reflection Operators -/

section HalfSpaceGeometry

/-- The open upper half-space $H = \{y \in \mathbb{R} \times \mathbb{R}^2 : y_0 > 0\}$
inside `Half3`. -/
def halfSpaceSet : Set Half3 :=
  (normalHalfSpace (E := Euclid2) 0 : Set Half3)

@[simp]
theorem mem_halfSpaceSet (y : Half3) : y ∈ halfSpaceSet ↔ 0 < y.fst := by
  rw [halfSpaceSet, SetLike.mem_coe, mem_normalHalfSpace]

theorem isOpen_halfSpaceSet : IsOpen halfSpaceSet :=
  (normalHalfSpace (E := Euclid2) 0).isOpen

theorem measurableSet_halfSpaceSet : MeasurableSet halfSpaceSet :=
  isOpen_halfSpaceSet.measurableSet

/-- Standard orthonormal basis of the tangential plane $\mathbb{R}^2$. -/
def euclid2Basis : OrthonormalBasis (Fin 2) ℝ Euclid2 :=
  EuclideanSpace.basisFun (Fin 2) ℝ

@[simp]
theorem euclid2Basis_apply (i : Fin 2) :
    euclid2Basis i = EuclideanSpace.single i 1 := by
  simp [euclid2Basis]

/-- Standard orthonormal basis of `Euclid3`. -/
def euclid3Basis : OrthonormalBasis (Fin 3) ℝ Euclid3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

@[simp]
theorem euclid3Basis_apply (a : Fin 3) :
    euclid3Basis a = EuclideanSpace.single a 1 := by
  simp [euclid3Basis]

theorem inner_euclid3Basis (x : Euclid3) (a : Fin 3) :
    ⟪x, euclid3Basis a⟫_ℝ = x a := by
  rw [euclid3Basis_apply, EuclideanSpace.inner_single_right]
  simp

/-- Linear isometry equivalence sending $x \in \mathbb{R}^3$ to
$(x_0, (x_1, x_2)) \in \mathrm{Half3}$, so coordinate $0$ is normal and $1, 2$ are tangential. -/
def half3Perm : Euclid3 ≃ₗᵢ[ℝ] Half3 where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])
  invFun y := WithLp.toLp 2 ![y.fst, y.snd 0, y.snd 1]
  left_inv x := by
    ext i; fin_cases i <;> rfl
  right_inv y := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])‖ = ‖x‖
    have h1 : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])‖ ^ 2 =
        ‖x 0‖ ^ 2 + (‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
    have h2 : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three]
    have hsq : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])‖ ^ 2 = ‖x‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])), norm_nonneg x]

/-- Orthonormal basis of `Half3` with index $0$ normal and indices $1, 2$ tangential. -/
def half3Basis : OrthonormalBasis (Fin 3) ℝ Half3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map half3Perm

@[simp]
theorem half3Basis_zero : half3Basis 0 = WithLp.toLp 2 (1, (0 : Euclid2)) := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [half3Basis, half3Perm]
  · ext i; fin_cases i <;> simp [half3Basis, half3Perm]

@[simp]
theorem half3Basis_one : half3Basis 1 = WithLp.toLp 2 (0, euclid2Basis 0) := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [half3Basis, half3Perm]
  · ext i; fin_cases i <;> simp [half3Basis, half3Perm, euclid2Basis]

@[simp]
theorem half3Basis_two : half3Basis 2 = WithLp.toLp 2 (0, euclid2Basis 1) := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [half3Basis, half3Perm]
  · ext i; fin_cases i <;> simp [half3Basis, half3Perm, euclid2Basis]

theorem inner_half3Basis_zero (y : Half3) : ⟪y, half3Basis 0⟫_ℝ = y.fst := by
  rw [half3Basis_zero, WithLp.prod_inner_apply]
  simp

theorem inner_half3Basis_one (y : Half3) : ⟪y, half3Basis 1⟫_ℝ = y.snd 0 := by
  rw [half3Basis_one, WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_right]

theorem inner_half3Basis_two (y : Half3) : ⟪y, half3Basis 2⟫_ℝ = y.snd 1 := by
  rw [half3Basis_two, WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_right]

theorem norm_half3Basis (a : Fin 3) : ‖half3Basis a‖ = 1 :=
  half3Basis.orthonormal.1 a

/-- Restriction from $L^p(\mathrm{Half3}; \mathbb{C})$ to $L^p(H; \mathbb{C})$. -/
def restrictH (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure Half3) →L[ℂ] Lp ℂ p (volume.restrict halfSpaceSet) :=
  LpToLpRestrictCLM Half3 ℂ ℂ (volume : Measure Half3) p halfSpaceSet

theorem coeFn_restrictH {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure Half3)) :
    (restrictH p f : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (f : Half3 → ℂ) :=
  LpToLpRestrictCLM_coeFn ℂ halfSpaceSet f

theorem norm_restrictH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖restrictH p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictH f)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Extension by zero from $L^p(H; \mathbb{C})$ to $L^p(\mathrm{Half3}; \mathbb{C})$. -/
def extZeroH (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume.restrict halfSpaceSet) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
  (TauCeti.extendByZeroRestrict ℂ (volume : Measure Half3)
    measurableSet_halfSpaceSet.nullMeasurableSet).toContinuousLinearMap

theorem coeFn_extZeroH {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict halfSpaceSet)) :
    (extZeroH p f : Half3 → ℂ) =ᵐ[volume] halfSpaceSet.indicator (f : Half3 → ℂ) :=
  TauCeti.coeFn_extendByZeroRestrict ℂ measurableSet_halfSpaceSet.nullMeasurableSet f

theorem norm_extZeroH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖extZeroH p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, extZeroH]
    exact ((TauCeti.extendByZeroRestrict ℂ (volume : Measure Half3)
      measurableSet_halfSpaceSet.nullMeasurableSet).norm_map f).le

/-- Odd reflection extension from $L^p(H; \mathbb{C})$ to $L^p(\mathrm{Half3}; \mathbb{C})$ across
the hyperplane $\{y_0 = 0\}$. -/
def extOddH (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume.restrict halfSpaceSet) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
  (ContinuousLinearMap.id ℂ _ -
    (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0)).toContinuousLinearMap).comp
    (extZeroH p)

theorem coeFn_extOddH {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict halfSpaceSet)) :
    (extOddH p f : Half3 → ℂ) =ᵐ[volume] fun y ↦
      halfSpaceSet.indicator (f : Half3 → ℂ) y -
        halfSpaceSet.indicator (f : Half3 → ℂ) (normalReflection Euclid2 0 y) := by
  let g := extZeroH p f
  have hsub := Lp.coeFn_sub g
    (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0) g)
  have hcomp :
      (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
        (measurePreserving_normalReflection (E := Euclid2) 0) g : Half3 → ℂ) =ᵐ[volume]
        (g : Half3 → ℂ) ∘ (normalReflection Euclid2 0) :=
    Lp.coeFn_compMeasurePreserving g (measurePreserving_normalReflection (E := Euclid2) 0)
  have hg := coeFn_extZeroH f
  have hgρ :=
    (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hsub, hcomp, hg, hgρ] with y h1 h2 h3 h4
  change (g - Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
    (measurePreserving_normalReflection (E := Euclid2) 0) g) y = _
  rw [h1, Pi.sub_apply, h2, Function.comp_apply, h3]
  simp only [Function.comp_apply] at h4
  rw [h4]

theorem norm_extOddH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖extOddH p‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let g := extZeroH p f
  let R : Lp ℂ p (volume : Measure Half3) →ₗᵢ[ℂ] Lp ℂ p (volume : Measure Half3) :=
    Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0)
  have h1 : ‖g - R g‖ ≤ ‖g‖ + ‖R g‖ := norm_sub_le _ _
  have h2 : ‖R g‖ = ‖g‖ := R.norm_map g
  have h3 : ‖g‖ ≤ ‖f‖ :=
    ((extZeroH p).le_opNorm f).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_extZeroH_le p) (norm_nonneg f))
  change ‖g - R g‖ ≤ 2 * ‖f‖
  linarith

end HalfSpaceGeometry

/-! ### Section 2: General $L^2 \to L^p$ Extension via Ball-and-Height Truncation -/

section ExtendL2ToLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- Truncate $f : E \to \mathbb{C}$ to the closed ball $\overline{B(0, n)}$ and height
$\|f(x)\| \le n$. -/
def truncBall (n : ℕ) (f : E → ℂ) (x : E) : ℂ :=
  (closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}).indicator f x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncBall_apply (n : ℕ) (f : E → ℂ) (x : E) :
    truncBall n f x =
      (closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}).indicator f x := by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] in
theorem aestronglyMeasurable_truncBall {f : E → ℂ} (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    AEStronglyMeasurable (truncBall n f) μ := by
  let g : E → ℂ := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hmeas_set : MeasurableSet (closedBall (0 : E) (n : ℝ) ∩ {x | ‖g x‖ ≤ (n : ℝ)}) :=
    isClosed_closedBall.measurableSet.inter (measurableSet_le hg.norm.measurable measurable_const)
  have hg_trunc : StronglyMeasurable (truncBall n g) := hg.indicator hmeas_set
  refine hg_trunc.aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  have hgx : g x = f x := hx.symm
  have hmem : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖g y‖ ≤ (n : ℝ)} ↔
      x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)} := by
    simp [hgx]
  by_cases h : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}
  · rw [truncBall, truncBall, Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h, hgx]
  · rw [truncBall, truncBall, Set.indicator_of_notMem (mt hmem.1 h), Set.indicator_of_notMem h]

theorem memLp_truncBall {f : E → ℂ} (hf : AEStronglyMeasurable f μ) (n : ℕ)
    (r : ℝ≥0∞) : MemLp (truncBall n f) r μ := by
  have hfin : μ (closedBall (0 : E) (n : ℝ)) ≠ ∞ :=
    (isCompact_closedBall (0 : E) (n : ℝ)).measure_lt_top.ne
  have hmeas_ball : MeasurableSet (closedBall (0 : E) (n : ℝ)) :=
    isClosed_closedBall.measurableSet
  have hbound : MemLp ((closedBall (0 : E) (n : ℝ)).indicator (fun _ : E ↦ (n : ℝ))) r μ :=
    memLp_indicator_const r hmeas_ball.nullMeasurableSet (n : ℝ) (Or.inr hfin)
  refine hbound.mono (aestronglyMeasurable_truncBall hf n) (ae_of_all _ fun x ↦ ?_)
  by_cases h : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}
  · simp only [truncBall, Set.indicator_of_mem h, Set.indicator_of_mem h.1,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact h.2
  · by_cases hx : x ∈ closedBall (0 : E) (n : ℝ)
    · simp [truncBall, h, hx]
    · simp [truncBall, h, hx]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] in
theorem tendsto_eLpNorm_truncBall {p : ℝ≥0∞} (hpt : p ≠ ∞) {f : E → ℂ}
    (hf : MemLp f p μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (truncBall n f - f) p μ) atTop (𝓝 0) := by
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt
    (Eventually.of_forall fun n ↦ aestronglyMeasurable_truncBall hf.aestronglyMeasurable n)
    hf (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · rw [ENNReal.coe_one, one_mul]
    by_cases h : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}
    · simp [truncBall, h]
    · simp [truncBall, h]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max ‖x‖ ‖f x‖))] with n hn
    have hnx : ‖x‖ ≤ (n : ℝ) := (le_max_left _ _).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast hn))
    have hnf : ‖f x‖ ≤ (n : ℝ) := (le_max_right _ _).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast hn))
    have hmem : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)} :=
      ⟨by simpa [mem_closedBall_zero_iff] using hnx, hnf⟩
    simp [truncBall, hmem]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts μ] in
/-- Extension of an $L^2(\mu)$ bounded operator $T_2$ satisfying an $L^p$ bound
$\|T_2 g\|_p \le C \|g\|_p$ ($1 \le p < \infty$) to a bounded linear operator on $L^p(\mu)$. -/
def extendL2ToLp (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (_hpt : p ≠ ∞) {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.strongTypeExtension T₂.toLinearMap C fun g _ ↦ hbd g

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts μ] in
theorem norm_extendL2ToLp_le (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ∞) {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ) :
    ‖extendL2ToLp T₂ hpt hbd‖ ≤ C :=
  LinearMap.norm_strongTypeExtension_le T₂.toLinearMap C fun g _ ↦ hbd g

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts μ] in
theorem extendL2ToLp_coeFn_of_memLp_two (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ∞) {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ)
    (g : Lp ℂ 2 μ) (hgp : MemLp (g : E → ℂ) p μ) :
    (extendL2ToLp T₂ hpt hbd (hgp.toLp g) : E → ℂ) =ᵐ[μ] (T₂ g : E → ℂ) :=
  LinearMap.strongTypeExtension_apply_of_memLp T₂.toLinearMap C (fun u _ ↦ hbd u) hpt g hgp

theorem extendL2ToLp_consistent (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁t : p₁ ≠ ∞) (hp₂t : p₂ ≠ ∞) {C₁ C₂ : ℝ≥0}
    (hbd₁ : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p₁ μ ≤ C₁ * eLpNorm g p₁ μ)
    (hbd₂ : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p₂ μ ≤ C₂ * eLpNorm g p₂ μ)
    {f : E → ℂ} (hf₁ : MemLp f p₁ μ) (hf₂ : MemLp f p₂ μ) :
    (extendL2ToLp T₂ hp₁t hbd₁ (hf₁.toLp f) : E → ℂ) =ᵐ[μ]
      (extendL2ToLp T₂ hp₂t hbd₂ (hf₂.toLp f) : E → ℂ) := by
  let g : ℕ → Lp ℂ 2 μ := fun n ↦
    (memLp_truncBall hf₁.aestronglyMeasurable n 2).toLp (truncBall n f)
  have hg_ae : ∀ n, (g n : E → ℂ) =ᵐ[μ] truncBall n f := fun n ↦
    (memLp_truncBall hf₁.aestronglyMeasurable n 2).coeFn_toLp
  have htim : ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {C : ℝ≥0}
      (hbd : ∀ u : Lp ℂ 2 μ, eLpNorm (T₂ u) p μ ≤ C * eLpNorm u p μ) (hf : MemLp f p μ),
      TendstoInMeasure μ (fun n ↦ (T₂ (g n) : E → ℂ)) atTop
        (extendL2ToLp T₂ hpt hbd (hf.toLp f) : E → ℂ) := by
    intro p _ hpt C hbd hf
    have hgp : ∀ n, MemLp (g n : E → ℂ) p μ := fun n ↦
      (memLp_truncBall hf₁.aestronglyMeasurable n p).ae_eq (hg_ae n).symm
    let u : ℕ → Lp ℂ p μ := fun n ↦ (hgp n).toLp (g n)
    have hu : Tendsto u atTop (𝓝 (hf.toLp f)) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u (hf.toLp f)).2 ?_
      refine (tendsto_eLpNorm_truncBall hpt hf).congr fun n ↦ ?_
      exact eLpNorm_congr_ae (((hgp n).coeFn_toLp.trans (hg_ae n)).symm.sub hf.coeFn_toLp.symm)
    have hTu : Tendsto (fun n ↦ extendL2ToLp T₂ hpt hbd (u n)) atTop
        (𝓝 (extendL2ToLp T₂ hpt hbd (hf.toLp f))) :=
      ((extendL2ToLp T₂ hpt hbd).continuous.tendsto (hf.toLp f)).comp hu
    exact (tendstoInMeasure_of_tendsto_Lp hTu).congr
      (fun n ↦ extendL2ToLp_coeFn_of_memLp_two T₂ hpt hbd (g n) (hgp n)) EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique (htim hp₁t hbd₁ hf₁) (htim hp₂t hbd₂ hf₂)

end ExtendL2ToLp

/-! ### Section 3: Whole-Space Hessian Multipliers on $L^p(E; \mathbb{C})$ -/

section HessianMultiplierLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The $L^2$ Hessian Fourier multiplier $T_{m_{v,w}} = \partial_v \partial_w \Delta^{-1}$
on $E$. -/
def hessianMultL2 (v w : E) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w)

omit [Nontrivial E] in
theorem hessianMultL2_eq (v w : E) :
    hessianMultL2 v w = Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) := by rfl

/-- Mihlin–Hörmander $L^p$ bound for the Hessian multiplier ($1 < p < \infty$), obtained by
factoring $T_{m_{v,w}} = -R_v R_w$ into two Riesz transforms. -/
theorem exists_eLpNorm_hessianMultL2_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (v w : E) (f : Lp ℂ 2 (volume : Measure E)),
      eLpNorm (hessianMultL2 v w f) p volume ≤
        C * ‖v‖₊ * ‖w‖₊ * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp hpt
  refine ⟨C * C, fun v w f ↦ ?_⟩
  have hfac : hessianMultL2 v w f = -rieszTransform ℂ v (rieszTransform ℂ w f) := by
    rw [rieszTransform_rieszTransform_apply, neg_neg, hessianMultL2]
  have hae : (hessianMultL2 v w f : E → ℂ) =ᵐ[volume]
      -⇑(rieszTransform ℂ v (rieszTransform ℂ w f)) := by
    rw [hfac]; exact Lp.coeFn_neg _
  rw [eLpNorm_congr_ae hae, eLpNorm_neg]
  calc eLpNorm (rieszTransform ℂ v (rieszTransform ℂ w f)) p volume
      ≤ C * ‖v‖₊ * eLpNorm (rieszTransform ℂ w f) p volume :=
        hC v (rieszTransform ℂ w f)
    _ ≤ C * ‖v‖₊ * (C * ‖w‖₊ * eLpNorm f p volume) := by gcongr; exact hC w f
    _ = ↑(C * C) * ↑‖v‖₊ * ↑‖w‖₊ * eLpNorm f p volume := by push_cast; ring

/-- The $L^p$-extended Hessian multiplier $T_{m_{v,w}}$ ($1 < p < \infty$) on $E$. -/
def hessianMultLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞) (v w : E) :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ p (volume : Measure E) :=
  extendL2ToLp (hessianMultL2 v w) hpt
    (C := (exists_eLpNorm_hessianMultL2_le (E := E) hp hpt).choose * ‖v‖₊ * ‖w‖₊)
    (fun f ↦ by
      have h := (exists_eLpNorm_hessianMultL2_le (E := E) hp hpt).choose_spec v w f
      simpa only [ENNReal.coe_mul] using h)

theorem hessianMultLp_coeFn_of_memLp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ∞) (v w : E) (g : Lp ℂ 2 (volume : Measure E))
    (hgp : MemLp (g : E → ℂ) p volume) :
    (hessianMultLp hp hpt v w (hgp.toLp g) : E → ℂ) =ᵐ[volume]
      (hessianMultL2 v w g : E → ℂ) :=
  extendL2ToLp_coeFn_of_memLp_two _ _ _ g hgp

theorem hessianMultLp_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    (v w : E) {f : E → ℂ} (hf₁ : MemLp f p₁ volume) (hf₂ : MemLp f p₂ volume) :
    (hessianMultLp hp₁ hp₁t v w (hf₁.toLp f) : E → ℂ) =ᵐ[volume]
      (hessianMultLp hp₂ hp₂t v w (hf₂.toLp f) : E → ℂ) :=
  extendL2ToLp_consistent (hessianMultL2 v w) hp₁t hp₂t _ _ hf₁ hf₂

theorem hessianMultLp_two (v w : E) (u : Lp ℂ 2 (volume : Measure E)) :
    hessianMultLp (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top v w u =
      hessianMultL2 v w u := by
  have heq : u = (Lp.memLp u).toLp u := Lp.ext (Lp.memLp u).coeFn_toLp.symm
  conv_lhs => rw [heq]
  exact Lp.ext (hessianMultLp_coeFn_of_memLp_two
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top v w u (Lp.memLp u))

end HessianMultiplierLp

end TauCeti.PDE
