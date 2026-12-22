/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Fredholm.Basic

import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Lp
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous

/-!
# Rellich Compactness of Decaying Potentials and Fredholm Invertibility

This file establishes Rellich compactness of multiplication by continuous potentials vanishing at
infinity `V ∈ C₀(E, ℝ)` as operators `TauCeti.LaplacianH2Space E →L[ℝ] L²(E)`, and deduces
Fredholmness of index `0` and the invertibility dichotomy for the whole-space Schrödinger operator
`-Δ + δ + V` for `δ > 0`.

First, we prove that real Schwartz functions `𝓢(E, ℝ)` are uniformly dense in `C₀(E, ℝ)` via the
real Stone–Weierstrass theorem on the one-point compactification `OnePoint E`, using translated
real Gaussians to separate points. Next, bounded continuous functions `V : E →ᵇ ℝ` act on `L²(E)`
via `TauCeti.mulBoundedContLpCLM` with operator norm at most `‖V‖`, restricting to
`TauCeti.LaplacianH2Space.mulC0CLM` on `H²(E)` for `V ∈ C₀(E, ℝ)`.

For Schwartz potentials `φ : 𝓢(E, ℝ)`, compactness of `mulC0CLM φ.toZeroAtInfty` follows by
factoring through the Bessel-potential embedding `TauCeti.LaplacianH2Space.toBesselH2CLM` and
applying `BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM`. Passing to uniform
limits via `isCompactOperator_of_tendsto` gives compactness for arbitrary `V ∈ C₀(E, ℝ)`.
Combined with the shifted-Laplacian isomorphism `TauCeti.LaplacianH2Space.negLaplacianAddConstCLE`,
this proves that `-Δ + δ + V` is Fredholm of index `0` for `δ > 0`, hence a continuous linear
equivalence whenever injective, with zero-potential base case and `δ = 0` sharpness witness via
dilated Gaussians.

## Main declarations

* `SchwartzMap.denseRange_toZeroAtInfty`: `𝓢(E, ℝ)` is uniformly dense in `C₀(E, ℝ)`.
* `TauCeti.mulBoundedContLpCLM`, `TauCeti.mulBoundedContLpCLM_ae`,
  `TauCeti.opNorm_mulBoundedContLpCLM_le`: bounded multiplication by `V : E →ᵇ ℝ` on `L²(E)`.
* `TauCeti.LaplacianH2Space.mulC0CLM`: multiplication by `V ∈ C₀(E, ℝ)` from `H²(E)` to `L²(E)`,
  with `_def`, `_ae`, `opNorm_mulC0CLM_le`, and linearity lemmas.
* `TauCeti.LaplacianH2Space.isCompactOperator_mulC0CLM_schwartz`,
  `TauCeti.LaplacianH2Space.isCompactOperator_mulC0CLM`: Rellich compactness of `mulC0CLM V`.
* `TauCeti.LaplacianH2Space.realSchrodingerOp`: the operator `-Δ + δ + V : H²(E) →L[ℝ] L²(E)`.
* `TauCeti.LaplacianH2Space.isFredholm_realSchrodingerOp`: for `δ > 0`, `realSchrodingerOp δ V`
  is Fredholm of index `0`.
* `TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective`: an injective Schrödinger operator
  with `δ > 0` and `V ∈ C₀(E, ℝ)` is a continuous linear equivalence.
* `TauCeti.LaplacianH2Space.realSchrodingerZeroCLE`,
  `TauCeti.LaplacianH2Space.injective_realSchrodingerOp_zero`: zero-potential base case.
* `TauCeti.LaplacianH2Space.not_exists_coercive_realSchrodingerOp_zero`,
  `TauCeti.LaplacianH2Space.not_exists_coercive_realSchrodingerOp_zero_of_subsingleton`:
  sharpness of `δ > 0` witnessed by dilated Gaussians at `δ = 0, V = 0` (and vanishing `-Δ`
  in dimension `0`).

## References

* Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations in
  dimensions two and three*, arXiv:2412.16831 (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace SchwartzMap

open Filter MeasureTheory OnePoint Topology ZeroAtInfty
open scoped BoundedContinuousFunction SchwartzMap ZeroAtInfty

section DenseC0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Density of Schwartz functions in `C₀(E, ℝ)`.** Real Schwartz functions form a uniformly
dense subspace of continuous real functions vanishing at infinity on any finite-dimensional real
inner product space `E`. -/
theorem denseRange_toZeroAtInfty :
    DenseRange (SchwartzMap.toZeroAtInfty (E := E) (F := ℝ)) := by
  let A : Subalgebra ℝ C(OnePoint E, ℝ) :=
    { carrier := { g | ∃ (φ : 𝓢(E, ℝ)) (c : ℝ),
        g = φ.toZeroAtInfty.toOnePoint + ContinuousMap.const (OnePoint E) c }
      one_mem' := ⟨0, 1, by ext z; induction z using OnePoint.rec <;> simp⟩
      zero_mem' := ⟨0, 0, by ext z; induction z using OnePoint.rec <;> simp⟩
      mul_mem' := by
        rintro _ _ ⟨φ₁, c₁, rfl⟩ ⟨φ₂, c₂, rfl⟩
        refine ⟨SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) φ₁ φ₂ +
          c₂ • φ₁ + c₁ • φ₂, c₁ * c₂, ?_⟩
        ext z
        induction z using OnePoint.rec with
        | infty => simp
        | coe x =>
          simp only [FunLike.coe_mul, FunLike.coe_add, Pi.mul_apply, Pi.add_apply,
            ZeroAtInftyContinuousMap.toOnePoint_coe, ContinuousMap.const_apply,
            toZeroAtInfty_apply, add_apply, smul_apply, smul_eq_mul, pairing_apply_apply,
            ContinuousLinearMap.mul_apply']
          ring
      add_mem' := by
        rintro _ _ ⟨φ₁, c₁, rfl⟩ ⟨φ₂, c₂, rfl⟩
        refine ⟨φ₁ + φ₂, c₁ + c₂, ?_⟩
        ext z
        induction z using OnePoint.rec with
        | infty => simp
        | coe x =>
          simp only [ZeroAtInftyContinuousMap.toOnePoint_coe, ContinuousMap.const_apply,
            toZeroAtInfty_apply, add_apply]
          ring
      algebraMap_mem' := fun r => by
        refine ⟨0, r, ?_⟩
        ext z
        induction z using OnePoint.rec with
        | infty => simp
        | coe x =>
          simp [Algebra.algebraMap_eq_smul_one] }
  have hsep : A.SeparatesPoints := by
    intro z₁ z₂ hz
    let g₀ : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
    let g_real : 𝓢(E, ℝ) := g₀.postcompCLM Complex.reCLM
    have hgauss (x : E) :
        (SchwartzMap.compSubConstCLM ℝ x g_real).toZeroAtInfty.toOnePoint ∈ A :=
      ⟨SchwartzMap.compSubConstCLM ℝ x g_real, 0, by simp⟩
    have heval (x y : E) :
        (SchwartzMap.compSubConstCLM ℝ x g_real).toZeroAtInfty.toOnePoint y =
          Real.exp (-‖y - x‖ ^ 2) := by
      simp [g_real, g₀, toZeroAtInfty_apply, SchwartzMap.compSubConstCLM_apply,
        SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, ← Complex.ofReal_pow,
        ← Complex.ofReal_neg, Complex.exp_ofReal_re]
    induction z₁ using OnePoint.rec with
    | infty =>
      induction z₂ using OnePoint.rec with
      | infty => exact (hz rfl).elim
      | coe y =>
        refine ⟨_, ⟨_, hgauss y, rfl⟩, ?_⟩
        dsimp only
        rw [ZeroAtInftyContinuousMap.toOnePoint_infty, heval y y, sub_self, norm_zero,
          sq, mul_zero, neg_zero, Real.exp_zero]
        exact zero_ne_one
    | coe x =>
      induction z₂ using OnePoint.rec with
      | infty =>
        refine ⟨_, ⟨_, hgauss x, rfl⟩, ?_⟩
        dsimp only
        rw [ZeroAtInftyContinuousMap.toOnePoint_infty, heval x x, sub_self, norm_zero,
          sq, mul_zero, neg_zero, Real.exp_zero]
        exact one_ne_zero
      | coe y =>
        refine ⟨_, ⟨_, hgauss x, rfl⟩, ?_⟩
        dsimp only
        rw [heval x x, heval x y, sub_self, norm_zero, sq, mul_zero, neg_zero, Real.exp_zero]
        have hne : y - x ≠ 0 :=
          sub_ne_zero.mpr (fun h => hz (congrArg OnePoint.some h.symm))
        have hlt : Real.exp (-‖y - x‖ ^ 2) < 1 := by
          rw [Real.exp_lt_one_iff, neg_lt_zero]
          positivity
        exact hlt.ne'
  rw [Metric.denseRange_iff]
  intro V ε hε
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hcl : V.toOnePoint ∈ closure (A : Set C(OnePoint E, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  rcases hgA with ⟨φ, c, rfl⟩
  refine ⟨φ, ?_⟩
  rw [dist_comm] at hdist
  have hc : |c| ≤
      dist (φ.toZeroAtInfty.toOnePoint + ContinuousMap.const (OnePoint E) c) V.toOnePoint := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm
        (φ.toZeroAtInfty.toOnePoint + ContinuousMap.const (OnePoint E) c - V.toOnePoint) ∞
  have hnorm : ‖(φ.toZeroAtInfty - V).toBCF‖ ≤
      dist (φ.toZeroAtInfty.toOnePoint + ContinuousMap.const (OnePoint E) c) V.toOnePoint +
        |c| := by
    rw [BoundedContinuousFunction.norm_le (add_nonneg dist_nonneg (abs_nonneg c))]
    intro x
    have hx := ContinuousMap.norm_coe_le_norm
      (φ.toZeroAtInfty.toOnePoint + ContinuousMap.const (OnePoint E) c - V.toOnePoint)
      (x : OnePoint E)
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
      ZeroAtInftyContinuousMap.toOnePoint_coe, ContinuousMap.const_apply, ← dist_eq_norm,
      Real.dist_eq] at hx
    change |φ.toZeroAtInfty x - V x| ≤ _
    calc |φ.toZeroAtInfty x - V x|
        = |(φ.toZeroAtInfty x + c - V x) - c| := by ring_nf
      _ ≤ |φ.toZeroAtInfty x + c - V x| + |c| := abs_sub _ _
      _ ≤ dist (φ.toZeroAtInfty.toOnePoint + ContinuousMap.const (OnePoint E) c) V.toOnePoint +
            |c| := by gcongr
  rw [dist_comm, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact hnorm.trans_lt (by linarith)

end DenseC0

end SchwartzMap

namespace TauCeti

open Filter InnerProductSpace Laplacian MeasureTheory Module TopologicalSpace
open scoped BesselPotentialSpace BoundedContinuousFunction ENNReal Real RealInnerProductSpace
  SchwartzMap Topology ZeroAtInfty

private theorem volume_restrict_top (E : Type*) [MeasurableSpace E] [TopologicalSpace E]
    (μ : Measure E) :
    μ.restrict ((⊤ : Opens E) : Set E) = μ := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem aeEq_of_aeEq_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → F} (h : f =ᵐ[μ.restrict (⊤ : Opens E)] g) : f =ᵐ[μ] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

section BoundedMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise multiplication by a bounded continuous function `V : E →ᵇ ℝ` as a continuous
real-linear operator on whole-space `Lp ℝ 2 (volume : Measure E)`. -/
def mulBoundedContLpCLM (V : E →ᵇ ℝ) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL
    (volume : Measure E) ∞ 2 2
    (BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ V)

/-- Applying `TauCeti.mulBoundedContLpCLM V` multiplies `f ∈ L²(E)` pointwise by `V` almost
everywhere. -/
theorem mulBoundedContLpCLM_ae (V : E →ᵇ ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    (mulBoundedContLpCLM V f : E → ℝ) =ᵐ[volume] fun x => V x * f x := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := 2)
    (BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ V) f
  have h2 := BoundedContinuousFunction.coeFn_toLpTop (volume : Measure E) (𝕜 := ℝ) V
  filter_upwards [h1, h2] with x hx1 hx2
  change ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL (volume : Measure E) ∞ 2 2
    (BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ V) f : E → ℝ) x = V x * f x
  rw [ContinuousLinearMap.holderL_apply_apply, hx1]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [hx2]

/-- Pointwise `L²` norm bound `‖mulBoundedContLpCLM V f‖ ≤ ‖V‖ * ‖f‖`. -/
theorem norm_mulBoundedContLpCLM_apply_le (V : E →ᵇ ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    ‖mulBoundedContLpCLM V f‖ ≤ ‖V‖ * ‖f‖ := by
  have h1 : ‖mulBoundedContLpCLM V f‖ ≤
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
        ‖BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ V‖ * ‖f‖ := by
    change ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL
      (volume : Measure E) ∞ 2 2
      (BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ V) f‖ ≤ _
    rw [ContinuousLinearMap.holderL_apply_apply]
    exact ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have hV : ‖BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ V‖ ≤ ‖V‖ :=
    BoundedContinuousFunction.norm_toLpTop_le (volume : Measure E) V
  calc ‖mulBoundedContLpCLM V f‖
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
          ‖BoundedContinuousFunction.toLpTop (volume : Measure E) ℝ V‖ * ‖f‖ := h1
    _ ≤ 1 * ‖V‖ * ‖f‖ := by gcongr
    _ = ‖V‖ * ‖f‖ := by rw [one_mul]

/-- The operator norm of `TauCeti.mulBoundedContLpCLM V` is at most `‖V‖`. -/
theorem opNorm_mulBoundedContLpCLM_le (V : E →ᵇ ℝ) :
    ‖mulBoundedContLpCLM (E := E) V‖ ≤ ‖V‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V) (norm_mulBoundedContLpCLM_apply_le V)

/-- Multiplication by the zero bounded continuous function is `0`. -/
@[simp]
theorem mulBoundedContLpCLM_zero :
    mulBoundedContLpCLM (E := E) (0 : E →ᵇ ℝ) = 0 := by
  simp only [mulBoundedContLpCLM, map_zero]

/-- Multiplication by a constant function `c` acts as scalar multiplication by `c`. -/
@[simp]
theorem mulBoundedContLpCLM_const (c : ℝ) :
    mulBoundedContLpCLM (E := E) (BoundedContinuousFunction.const E c) =
      c • ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure E)) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [mulBoundedContLpCLM_ae (BoundedContinuousFunction.const E c) f,
    Lp.coeFn_smul c f] with x h1 h2
  simpa only [BoundedContinuousFunction.const_apply, smul_apply,
    ContinuousLinearMap.id_apply, h2, Pi.smul_apply, smul_eq_mul] using h1

/-- Multiplication by bounded continuous functions is additive in the symbol. -/
@[simp]
theorem mulBoundedContLpCLM_add (V W : E →ᵇ ℝ) :
    mulBoundedContLpCLM (E := E) (V + W) =
      mulBoundedContLpCLM V + mulBoundedContLpCLM W := by
  simp only [mulBoundedContLpCLM, map_add]

/-- Multiplication by bounded continuous functions preserves negation in the symbol. -/
@[simp]
theorem mulBoundedContLpCLM_neg (V : E →ᵇ ℝ) :
    mulBoundedContLpCLM (E := E) (-V) = -mulBoundedContLpCLM V := by
  simp only [mulBoundedContLpCLM, map_neg]

/-- Multiplication by bounded continuous functions preserves subtraction in the symbol. -/
@[simp]
theorem mulBoundedContLpCLM_sub (V W : E →ᵇ ℝ) :
    mulBoundedContLpCLM (E := E) (V - W) =
      mulBoundedContLpCLM V - mulBoundedContLpCLM W := by
  simp only [mulBoundedContLpCLM, map_sub]

/-- Multiplication by bounded continuous functions is homogeneous in the symbol. -/
@[simp]
theorem mulBoundedContLpCLM_smul (c : ℝ) (V : E →ᵇ ℝ) :
    mulBoundedContLpCLM (E := E) (c • V) = c • mulBoundedContLpCLM V := by
  simp only [mulBoundedContLpCLM, map_smul]

/-- Symmetry of `TauCeti.mulBoundedContLpCLM V` in `L²(E)`. -/
theorem inner_mulBoundedContLpCLM (V : E →ᵇ ℝ) (f g : Lp ℝ 2 (volume : Measure E)) :
    ⟪mulBoundedContLpCLM V f, g⟫_ℝ = ⟪f, mulBoundedContLpCLM V g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulBoundedContLpCLM_ae V f, mulBoundedContLpCLM_ae V g] with x h1 h2
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h1, h2]
  ring

/-- Quadratic-form formula `⟪mulBoundedContLpCLM V f, f⟫_ℝ = ∫ x, V x * |f x| ^ 2`. -/
theorem inner_mulBoundedContLpCLM_self (V : E →ᵇ ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪mulBoundedContLpCLM V f, f⟫_ℝ = ∫ x, V x * |f x| ^ 2 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulBoundedContLpCLM_ae V f] with x h1
  rw [RCLike.inner_apply, conj_trivial, h1, sq_abs]
  ring

/-- Nonnegativity of the quadratic form `⟪mulBoundedContLpCLM V f, f⟫_ℝ` for `0 ≤ V`. -/
theorem inner_mulBoundedContLpCLM_self_nonneg {V : E →ᵇ ℝ} (hV : ∀ x, 0 ≤ V x)
    (f : Lp ℝ 2 (volume : Measure E)) :
    0 ≤ ⟪mulBoundedContLpCLM V f, f⟫_ℝ := by
  rw [inner_mulBoundedContLpCLM_self]
  exact integral_nonneg fun x => mul_nonneg (hV x) (sq_nonneg _)

end BoundedMul

namespace LaplacianH2Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Multiplication by a continuous potential `V : C₀(E, ℝ)` vanishing at infinity, viewed as a
continuous real-linear operator `TauCeti.LaplacianH2Space E →L[ℝ] L²(E)`. -/
def mulC0CLM (V : C₀(E, ℝ)) :
    LaplacianH2Space E →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  (castLpₗᵢ (𝕜 := ℝ)
      (volume_restrict_top E volume).symm).toLinearIsometry.toContinuousLinearMap.comp
    ((mulBoundedContLpCLM V.toBCF).comp
      ((castLpₗᵢ (𝕜 := ℝ)
        (volume_restrict_top E volume)).toLinearIsometry.toContinuousLinearMap.comp toL2CLM))

/-- Defining factorization of `TauCeti.LaplacianH2Space.mulC0CLM` through `mulBoundedContLpCLM`
and `toL2CLM`. -/
theorem mulC0CLM_def (V : C₀(E, ℝ)) :
    mulC0CLM (E := E) V =
      (castLpₗᵢ (𝕜 := ℝ)
          (by rw [Opens.coe_top, Measure.restrict_univ] :
            volume = (volume : Measure E).restrict
              ((⊤ : Opens E) : Set E))).toLinearIsometry.toContinuousLinearMap.comp
        ((mulBoundedContLpCLM V.toBCF).comp
          ((castLpₗᵢ (𝕜 := ℝ)
            (by rw [Opens.coe_top, Measure.restrict_univ] :
              (volume : Measure E).restrict ((⊤ : Opens E) : Set E) =
                volume)).toLinearIsometry.toContinuousLinearMap.comp toL2CLM)) := (rfl)

/-- Applying `TauCeti.LaplacianH2Space.mulC0CLM V` evaluates `mulBoundedContLpCLM V.toBCF` on
`toL2CLM u`. -/
theorem mulC0CLM_apply (V : C₀(E, ℝ)) (u : LaplacianH2Space E) :
    mulC0CLM V u =
      castLpₗᵢ (𝕜 := ℝ)
          (by rw [Opens.coe_top, Measure.restrict_univ] :
            volume = (volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        (mulBoundedContLpCLM V.toBCF
          (castLpₗᵢ (𝕜 := ℝ)
            (by rw [Opens.coe_top, Measure.restrict_univ] :
              (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume)
            (toL2CLM u))) := (rfl)

/-- Almost everywhere on `E`, `mulC0CLM V u` equals `x ↦ V x * toL2CLM u x`. -/
theorem mulC0CLM_ae (V : C₀(E, ℝ)) (u : LaplacianH2Space E) :
    (mulC0CLM V u : E → ℝ) =ᵐ[volume] fun x => V x * toL2CLM u x := by
  rw [mulC0CLM_apply]
  filter_upwards [mulBoundedContLpCLM_ae V.toBCF
    (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u))] with x hx
  rw [coeFn_castLpₗᵢ, hx, coeFn_castLpₗᵢ, ZeroAtInftyContinuousMap.toBCF_apply]

/-- The operator norm of `TauCeti.LaplacianH2Space.mulC0CLM V` is at most `‖V‖`. -/
theorem opNorm_mulC0CLM_le (V : C₀(E, ℝ)) : ‖mulC0CLM (E := E) V‖ ≤ ‖V‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V) fun u => ?_
  rw [mulC0CLM_apply]
  change ‖(castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc ‖mulBoundedContLpCLM V.toBCF
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u))‖
      ≤ ‖V.toBCF‖ * ‖castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)‖ :=
        norm_mulBoundedContLpCLM_apply_le V.toBCF _
    _ = ‖V‖ * ‖toL2CLM u‖ := by
        rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, LinearIsometryEquiv.norm_map]
    _ ≤ ‖V‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_toL2CLM_le u) (norm_nonneg V)

/-- `mulC0CLM` is additive in the potential `V`. -/
@[simp]
theorem mulC0CLM_add (V W : C₀(E, ℝ)) :
    mulC0CLM (E := E) (V + W) = mulC0CLM V + mulC0CLM W := by
  ext1 u
  simp only [mulC0CLM_apply, add_apply]
  change _ = (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) _ +
    (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) _
  rw [← map_add]
  congr 1
  change mulBoundedContLpCLM (V.toBCF + W.toBCF) _ = _
  rw [mulBoundedContLpCLM_add, add_apply]

/-- `mulC0CLM` preserves subtraction in the potential. -/
@[simp]
theorem mulC0CLM_sub (V W : C₀(E, ℝ)) :
    mulC0CLM (E := E) (V - W) = mulC0CLM V - mulC0CLM W := by
  ext1 u
  simp only [mulC0CLM_apply, sub_apply]
  change _ = (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) _ -
    (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) _
  rw [← map_sub]
  congr 1
  change mulBoundedContLpCLM (V.toBCF - W.toBCF) _ = _
  rw [mulBoundedContLpCLM_sub, sub_apply]

/-- `mulC0CLM` is homogeneous in the potential. -/
@[simp]
theorem mulC0CLM_smul (c : ℝ) (V : C₀(E, ℝ)) :
    mulC0CLM (E := E) (c • V) = c • mulC0CLM V := by
  ext1 u
  simp only [mulC0CLM_apply, smul_apply]
  change _ = c • (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm) _
  rw [← map_smul]
  congr 1
  change mulBoundedContLpCLM (c • V.toBCF) _ = _
  rw [mulBoundedContLpCLM_smul, smul_apply]

/-- Multiplication by the zero potential is `0`. -/
@[simp]
theorem mulC0CLM_zero : mulC0CLM (E := E) (0 : C₀(E, ℝ)) = 0 := by
  ext1 u
  rw [mulC0CLM_apply, zero_apply]
  change (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm)
    (mulBoundedContLpCLM (0 : E →ᵇ ℝ) _) = 0
  rw [mulBoundedContLpCLM_zero, zero_apply, map_zero]

/-! ### Rellich compactness for `C₀(E, ℝ)` potentials -/

/-- For a real Schwartz potential `φ : 𝓢(E, ℝ)`, the multiplication operator
`mulC0CLM φ.toZeroAtInfty : LaplacianH2Space E →L[ℝ] L²(E)` is compact. -/
theorem isCompactOperator_mulC0CLM_schwartz (φ : 𝓢(E, ℝ)) :
    IsCompactOperator (mulC0CLM (E := E) φ.toZeroAtInfty :
      LaplacianH2Space E → Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) := by
  let φℂ : 𝓢(E, ℂ) := φ.postcompCLM Complex.ofRealCLM
  let K : H^{2}(E, ℂ) →L[ℂ] H^{0}(E, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) ∘L
      BesselPotentialSpace.smulLeftCLM (E := E) (F := ℂ) 2 φℂ
  have hK : IsCompactOperator (K : H^{2}(E, ℂ) → H^{0}(E, ℂ)) :=
    BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM φℂ (by norm_num : (0 : ℝ) < 2)
  let E₀ : H^{0}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv.toContinuousLinearMap
  let R : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    Complex.reCLM.compLpL 2 (volume : Measure E)
  let C : Lp ℝ 2 (volume : Measure E) →L[ℝ]
      Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
    (castLpₗᵢ (𝕜 := ℝ)
      (volume_restrict_top E volume).symm).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : IsCompactOperator (fun u : LaplacianH2Space E => C (R (E₀ (K (toBesselH2CLM u))))) :=
    (((hK.comp_clm (toBesselH2CLM (E := E))).clm_comp E₀).clm_comp R).clm_comp C
  have heq : (fun u : LaplacianH2Space E => C (R (E₀ (K (toBesselH2CLM u))))) =
      mulC0CLM (E := E) φ.toZeroAtInfty := by
    funext u
    let w : Lp ℝ 2 (volume : Measure E) :=
      castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (mulC0CLM φ.toZeroAtInfty u)
    have hE₀ : E₀ (K (toBesselH2CLM u)) = Complex.ofRealCLM.compLp w := by
      refine LinearMap.ker_eq_bot.mp
        (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
      change ((E₀ (K (toBesselH2CLM u)) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
        (Complex.ofRealCLM.compLp w : 𝓢'(E, ℂ))
      have h0 : ((E₀ (K (toBesselH2CLM u)) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) =
          (K (toBesselH2CLM u)).toDistr := by
        have hLp : (E₀ (K (toBesselH2CLM u)) : Lp ℂ 2 volume) = (K (toBesselH2CLM u)).toLp := by
          simp only [E₀, ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]
        rw [hLp, ← (K (toBesselH2CLM u)).bessel_toDistr_eq_toLp,
          TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]
      rw [h0]
      have hK_distr : (K (toBesselH2CLM u)).toDistr =
          TemperedDistribution.smulLeftCLM ℂ (φℂ : E → ℂ)
            (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp
              (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)))) := by
        simp only [K, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
          BesselPotentialSpace.toDistr_smulLeftCLM, toDistr_toBesselH2CLM]
      rw [hK_distr]
      ext ψ
      rw [Lp.smulLeftCLM_toTemperedDistribution_apply φℂ.hasTemperateGrowth,
        Lp.toTemperedDistribution_ofRealCLM_compLp_apply]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp
          (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u)),
        mulC0CLM_ae φ.toZeroAtInfty u] with x hx hmul
      have hwx : w x = mulC0CLM φ.toZeroAtInfty u x := coeFn_castLpₗᵢ _ _ x
      have hux : castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (toL2CLM u) x = toL2CLM u x :=
        coeFn_castLpₗᵢ _ _ x
      simp only [φℂ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul] at hx ⊢
      rw [hx, hux, hwx, hmul, SchwartzMap.toZeroAtInfty_apply]
      push_cast
      ring
    have hR : R (E₀ (K (toBesselH2CLM u))) = w := by
      rw [hE₀]
      apply Lp.ext
      filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume)
          (Complex.ofRealCLM.compLp w),
        Complex.ofRealCLM.coeFn_compLp w] with x hx1 hx2
      change (Complex.reCLM.compLpL 2 volume (Complex.ofRealCLM.compLp w) : E → ℝ) x = w x
      rw [hx1, hx2, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
    rw [hR]
    change (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume).symm)
        (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume) (mulC0CLM φ.toZeroAtInfty u)) =
      mulC0CLM φ.toZeroAtInfty u
    rw [← castLpₗᵢ_symm (𝕜 := ℝ) (volume_restrict_top E volume)]
    exact (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)).symm_apply_apply _
  simpa only [heq] using hcomp

/-- **Rellich compactness of decaying-potential multiplication.** For every `V ∈ C₀(E, ℝ)`,
the multiplication operator `mulC0CLM V : LaplacianH2Space E →L[ℝ] L²(E)` is compact. -/
theorem isCompactOperator_mulC0CLM (V : C₀(E, ℝ)) :
    IsCompactOperator (mulC0CLM (E := E) V :
      LaplacianH2Space E → Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) := by
  have happrox : ∀ n : ℕ, ∃ φ : 𝓢(E, ℝ), dist φ.toZeroAtInfty V < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp (SchwartzMap.denseRange_toZeroAtInfty (E := E))
      V (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by simpa only [dist_comm] using hφ⟩
  choose φ hφ using happrox
  have htend : Tendsto (fun n : ℕ => mulC0CLM (E := E) (φ n).toZeroAtInfty) atTop
      (𝓝 (mulC0CLM (E := E) V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← mulC0CLM_sub]
    exact (opNorm_mulC0CLM_le ((φ n).toZeroAtInfty - V)).trans (by
      rw [← dist_eq_norm]
      exact (hφ n).le)
  exact isCompactOperator_of_tendsto htend
    (Eventually.of_forall fun n => isCompactOperator_mulC0CLM_schwartz (φ n))

/-! ### Whole-space Schrödinger operator `-Δ + δ + V` and Fredholm invertibility -/

/-- The whole-space real Schrödinger operator `-Δ + δ + V : LaplacianH2Space E →L[ℝ] L²(E)`
for a shift parameter `δ : ℝ` and decaying potential `V ∈ C₀(E, ℝ)`. -/
def realSchrodingerOp (δ : ℝ) (V : C₀(E, ℝ)) :
    LaplacianH2Space E →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  negLaplacianAddConstCLM δ + mulC0CLM V

/-- Defining formula for `TauCeti.LaplacianH2Space.realSchrodingerOp`. -/
theorem realSchrodingerOp_def (δ : ℝ) (V : C₀(E, ℝ)) :
    realSchrodingerOp (E := E) δ V = negLaplacianAddConstCLM δ + mulC0CLM V := (rfl)

/-- Applying `TauCeti.LaplacianH2Space.realSchrodingerOp δ V` evaluates `-Δu + δu + Vu`. -/
theorem realSchrodingerOp_apply (δ : ℝ) (V : C₀(E, ℝ)) (u : LaplacianH2Space E) :
    realSchrodingerOp δ V u = negLaplacianAddConstCLM δ u + mulC0CLM V u := (rfl)

/-- With zero potential, `realSchrodingerOp δ 0` reduces to `negLaplacianAddConstCLM δ`. -/
@[simp]
theorem realSchrodingerOp_zero (δ : ℝ) :
    realSchrodingerOp (E := E) δ (0 : C₀(E, ℝ)) = negLaplacianAddConstCLM δ := by
  rw [realSchrodingerOp_def, mulC0CLM_zero, add_zero]

/-- **Fredholmness and index zero for `-Δ + δ + V`.** For every `δ > 0` and `V ∈ C₀(E, ℝ)`,
the Schrödinger operator `realSchrodingerOp δ V : LaplacianH2Space E →L[ℝ] L²(E)` is Fredholm
of index `0`. -/
theorem isFredholm_realSchrodingerOp {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ)) :
    (realSchrodingerOp (E := E) δ V).IsFredholm ∧
      (realSchrodingerOp (E := E) δ V).index = 0 := by
  have hbij : Function.Bijective (negLaplacianAddConstCLM (E := E) δ) := by
    rw [← coe_negLaplacianAddConstCLE hδ]
    exact (negLaplacianAddConstCLE hδ).bijective
  have hfred0 : (negLaplacianAddConstCLM (E := E) δ).IsFredholm :=
    ContinuousLinearMap.IsFredholm.of_bijective hbij
  have hidx0 : (negLaplacianAddConstCLM (E := E) δ).index = 0 :=
    (negLaplacianAddConstCLM (E := E) δ).index_eq_zero_of_bijective hbij
  have hK : IsCompactOperator (mulC0CLM (E := E) V :
      LaplacianH2Space E → Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :=
    isCompactOperator_mulC0CLM V
  refine ⟨?_, ?_⟩
  · rw [realSchrodingerOp_def]
    exact hfred0.add_of_isCompactOperator hK
  · rw [realSchrodingerOp_def, ContinuousLinearMap.index_add_of_isCompactOperator hfred0 hK, hidx0]

private theorem realSchrodingerOp_ker_eq_bot {δ : ℝ} {V : C₀(E, ℝ)}
    (hinj : Function.Injective (realSchrodingerOp (E := E) δ V)) :
    LinearMap.ker (realSchrodingerOp (E := E) δ V).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr hinj

private theorem realSchrodingerOp_range_eq_top {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hinj : Function.Injective (realSchrodingerOp (E := E) δ V)) :
    LinearMap.range (realSchrodingerOp (E := E) δ V).toLinearMap = ⊤ := by
  have hfi := isFredholm_realSchrodingerOp (E := E) hδ V
  have := hfi.1.finite_coker
  exact LinearMap.range_eq_top.mpr
    ((realSchrodingerOp (E := E) δ V).bijective_of_injective_of_index_eq_zero hinj hfi.2).2

/-- **Fredholm invertibility dichotomy.** An injective whole-space Schrödinger operator
`realSchrodingerOp δ V` with `δ > 0` and `V ∈ C₀(E, ℝ)` is a continuous linear equivalence
`LaplacianH2Space E ≃L[ℝ] L²(E)`. -/
def realSchrodingerCLEOfInjective {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hinj : Function.Injective (realSchrodingerOp (E := E) δ V)) :
    LaplacianH2Space E ≃L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  ContinuousLinearEquiv.ofBijective (realSchrodingerOp δ V)
    (realSchrodingerOp_ker_eq_bot hinj) (realSchrodingerOp_range_eq_top hδ V hinj)

/-- Coercing `realSchrodingerCLEOfInjective` to a continuous linear map recovers
`realSchrodingerOp δ V`. -/
theorem coe_realSchrodingerCLEOfInjective {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hinj : Function.Injective (realSchrodingerOp (E := E) δ V)) :
    (realSchrodingerCLEOfInjective (E := E) hδ V hinj : LaplacianH2Space E →L[ℝ] _) =
      realSchrodingerOp δ V :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

/-- Applying `realSchrodingerCLEOfInjective` evaluates `realSchrodingerOp δ V`. -/
theorem realSchrodingerCLEOfInjective_apply {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hinj : Function.Injective (realSchrodingerOp (E := E) δ V)) (u : LaplacianH2Space E) :
    realSchrodingerCLEOfInjective hδ V hinj u = realSchrodingerOp δ V u :=
  congrFun (ContinuousLinearEquiv.coeFn_ofBijective _ _ _) u

/-- Applying the inverse of `realSchrodingerCLEOfInjective` after `realSchrodingerOp δ V`
recovers `u`. -/
theorem realSchrodingerCLEOfInjective_symm_apply_apply {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hinj : Function.Injective (realSchrodingerOp (E := E) δ V)) (u : LaplacianH2Space E) :
    (realSchrodingerCLEOfInjective hδ V hinj).symm (realSchrodingerOp δ V u) = u :=
  ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ u

/-- Applying `realSchrodingerOp δ V` after the inverse of `realSchrodingerCLEOfInjective`
recovers `f`. -/
theorem realSchrodingerCLEOfInjective_apply_symm_apply {δ : ℝ} (hδ : 0 < δ) (V : C₀(E, ℝ))
    (hinj : Function.Injective (realSchrodingerOp (E := E) δ V))
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    realSchrodingerOp δ V ((realSchrodingerCLEOfInjective hδ V hinj).symm f) = f :=
  ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ f

/-! ### Base case (`V = 0`) and sharpness of `δ > 0` -/

/-- For `δ > 0`, the zero-potential Schrödinger operator `-Δ + δ` is injective. -/
theorem injective_realSchrodingerOp_zero {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (realSchrodingerOp (E := E) δ (0 : C₀(E, ℝ))) := by
  rw [realSchrodingerOp_zero, ← coe_negLaplacianAddConstCLE hδ]
  exact (negLaplacianAddConstCLE hδ).injective

/-- For `δ > 0`, the zero-potential Schrödinger operator `-Δ + δ` is a continuous linear
equivalence `LaplacianH2Space E ≃L[ℝ] L²(E)`. -/
def realSchrodingerZeroCLE {δ : ℝ} (hδ : 0 < δ) :
    LaplacianH2Space E ≃L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
  realSchrodingerCLEOfInjective hδ 0 (injective_realSchrodingerOp_zero hδ)

/-- Coercing `realSchrodingerZeroCLE` to a continuous linear map recovers
`realSchrodingerOp δ 0`. -/
theorem coe_realSchrodingerZeroCLE {δ : ℝ} (hδ : 0 < δ) :
    (realSchrodingerZeroCLE (E := E) hδ : LaplacianH2Space E →L[ℝ] _) =
      realSchrodingerOp δ 0 :=
  coe_realSchrodingerCLEOfInjective hδ 0 (injective_realSchrodingerOp_zero hδ)

/-- Applying `realSchrodingerZeroCLE` evaluates `realSchrodingerOp δ 0`. -/
theorem realSchrodingerZeroCLE_apply {δ : ℝ} (hδ : 0 < δ) (u : LaplacianH2Space E) :
    realSchrodingerZeroCLE hδ u = realSchrodingerOp δ 0 u :=
  realSchrodingerCLEOfInjective_apply hδ 0 (injective_realSchrodingerOp_zero hδ) u

private theorem exists_dilated_gaussian {t : ℝ} (ht : 0 < t) :
    ∃ u : LaplacianH2Space E,
      (toL2CLM u : E → ℝ) =ᵐ[volume] (fun x : E => Real.exp (-t * ‖x‖ ^ 2)) ∧
      (laplacianCLM u : E → ℝ) =ᵐ[volume] Δ (fun x : E => Real.exp (-t * ‖x‖ ^ 2)) := by
  let ψ : 𝓢(E, ℝ) :=
    (SchwartzMap.gaussian (V := E) (b := (t : ℂ)) (by simpa using ht)).postcompCLM Complex.reCLM
  have hψ_coe : (ψ : E → ℝ) = fun x : E => Real.exp (-t * ‖x‖ ^ 2) := by
    ext x
    simp [ψ, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
  have hΔψ : ((Δ ψ : 𝓢(E, ℝ)) : E → ℝ) = Δ (fun x : E => Real.exp (-t * ‖x‖ ^ 2)) := by
    ext x
    rw [SchwartzMap.laplacian_apply, hψ_coe]
  exact exists_of_contDiff_memLp (hψ_coe ▸ ψ.smooth 2)
    (hψ_coe ▸ ψ.memLp 2 (by norm_num) volume)
    (hΔψ ▸ (Δ ψ).memLp 2 (by norm_num) volume)

private theorem norm_toL2CLM_gaussianH2_pos :
    0 < ‖toL2CLM (gaussianH2 (E := E))‖ :=
  norm_pos_iff.mpr fun h =>
    gaussianH2_ne_zero (toL2CLM_injective (h.trans (map_zero (toL2CLM (E := E))).symm))

private theorem norm_laplacianCLM_gaussianH2_pos [Nontrivial E] :
    0 < ‖laplacianCLM (gaussianH2 (E := E))‖ := by
  refine norm_pos_iff.mpr fun h0 => ?_
  have hz : (laplacianCLM (gaussianH2 (E := E)) : E → ℝ) =ᵐ[volume] 0 := by
    rw [h0]
    exact aeEq_of_aeEq_restrict_top (Lp.coeFn_zero ℝ 2 _)
  let g : E → ℝ := fun x => Real.exp (-‖x‖ ^ 2)
  have hρ : ContDiff ℝ 2 (fun r : ℝ => Real.exp (-r)) := contDiff_id.neg.exp
  have hΔg_eq : ∀ x : E,
      Δ g x = (4 * ‖x‖ ^ 2 - 2 * (finrank ℝ E : ℝ)) * Real.exp (-‖x‖ ^ 2) := by
    intro x
    change Δ (fun y : E => Real.exp (-‖y‖ ^ 2)) x = _
    rw [hρ.contDiffAt.laplacian_comp_norm_sq]
    have hd1 : deriv (fun r : ℝ => Real.exp (-r)) = fun r => -Real.exp (-r) := by
      ext r
      simpa using (((hasDerivAt_id r).neg).exp).deriv
    have hd2 : deriv (deriv (fun r : ℝ => Real.exp (-r))) = fun r => Real.exp (-r) := by
      rw [hd1]
      ext r
      simpa using ((((hasDerivAt_id r).neg).exp).neg).deriv
    rw [hd2, hd1]
    ring
  have hcont : Continuous (Δ g) := by
    rw [show Δ g = fun x : E => (4 * ‖x‖ ^ 2 - 2 * (finrank ℝ E : ℝ)) * Real.exp (-‖x‖ ^ 2) from
      funext hΔg_eq]
    fun_prop
  have hae : Δ g =ᵐ[volume] 0 := (laplacianCLM_gaussianH2_ae (E := E)).symm.trans hz
  have hzero := (hcont.ae_eq_iff_eq (volume : Measure E) continuous_zero).mp hae
  have h0_eval := congrFun hzero 0
  rw [hΔg_eq 0, norm_zero, sq, mul_zero, mul_zero, zero_sub, neg_zero, Real.exp_zero, mul_one,
    Pi.zero_apply] at h0_eval
  have hpos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  linarith

private theorem norm_lp_restrict_top_eq_eLpNorm
    {f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))} {g : E → ℝ}
    (h : (f : E → ℝ) =ᵐ[volume] g) :
    ‖f‖ = (eLpNorm g 2 (volume : Measure E)).toReal := by
  rw [← LinearIsometryEquiv.norm_map (castLpₗᵢ (𝕜 := ℝ) (volume_restrict_top E volume)),
    Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [h] with x hx
  rw [coeFn_castLpₗᵢ, hx]

/-- **Sharpness of `δ > 0`.** On any nontrivial finite-dimensional inner product space `E`,
`-Δ` at `δ = 0, V = 0` is not bounded below on `TauCeti.LaplacianH2Space E` (witnessed by dilated
Gaussians `x ↦ exp (-t ‖x‖²)` as `t → 0⁺`), and hence admits no bounded inverse. -/
theorem not_exists_coercive_realSchrodingerOp_zero [Nontrivial E] :
    ¬ ∃ c > 0, ∀ u : LaplacianH2Space E, c * ‖u‖ ≤ ‖realSchrodingerOp (E := E) 0 0 u‖ := by
  rintro ⟨c, hc, hbound⟩
  have hg_pos : 0 < ‖toL2CLM (gaussianH2 (E := E))‖ := norm_toL2CLM_gaussianH2_pos
  have hΔ_pos : 0 < ‖laplacianCLM (gaussianH2 (E := E))‖ := norm_laplacianCLM_gaussianH2_pos
  let t : ℝ := c * ‖toL2CLM (gaussianH2 (E := E))‖ / (2 * ‖laplacianCLM (gaussianH2 (E := E))‖)
  have ht : 0 < t := by positivity
  let s : ℝ := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hssq : s ^ 2 = t := Real.sq_sqrt ht.le
  obtain ⟨u, hu_val, hu_lap⟩ := exists_dilated_gaussian (E := E) ht
  let g : E → ℝ := fun x => Real.exp (-‖x‖ ^ 2)
  have hft_eq : (fun x : E => Real.exp (-t * ‖x‖ ^ 2)) = fun x => g ((s⁻¹)⁻¹ • x) := by
    ext x
    simp only [g, inv_inv, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, hssq, neg_mul]
  have hu_val_norm :
      ‖toL2CLM u‖ = s⁻¹ ^ ((finrank ℝ E : ℝ) / 2) * ‖toL2CLM (gaussianH2 (E := E))‖ := by
    have he1 := norm_lp_restrict_top_eq_eLpNorm (hu_val.trans (.of_forall (congrFun hft_eq)))
    have he2 := norm_lp_restrict_top_eq_eLpNorm (toL2CLM_gaussianH2_ae (E := E))
    rw [he1, he2, Measure.eLpNorm_comp_inv_smul volume g (inv_ne_zero hs.ne') 2,
      abs_of_pos (inv_pos.mpr hs), ENNReal.toReal_ofNat, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hu_lap_norm :
      ‖laplacianCLM u‖ =
        t * s⁻¹ ^ ((finrank ℝ E : ℝ) / 2) * ‖laplacianCLM (gaussianH2 (E := E))‖ := by
    have hΔt : Δ (fun x : E => Real.exp (-t * ‖x‖ ^ 2)) =
        fun x => t • (Δ g) ((s⁻¹)⁻¹ • x) := by
      have h1 : (fun x : E => Real.exp (-t * ‖x‖ ^ 2)) = fun x => g (s • x) := by
        simpa only [inv_inv] using hft_eq
      rw [h1, laplacian_comp_smul_right s g]
      ext x
      simp only [hssq, inv_inv, smul_eq_mul]
    have he1 : ‖laplacianCLM u‖ =
        (eLpNorm (t • fun x : E => (Δ g) ((s⁻¹)⁻¹ • x)) 2 (volume : Measure E)).toReal :=
      norm_lp_restrict_top_eq_eLpNorm (hu_lap.trans (.of_forall fun x => by
        rw [congrFun hΔt x, Pi.smul_apply]))
    have he2 := norm_lp_restrict_top_eq_eLpNorm (laplacianCLM_gaussianH2_ae (E := E))
    have hcs :
        eLpNorm (t • fun x : E => (Δ g) ((s⁻¹)⁻¹ • x)) 2 (volume : Measure E) =
          ‖t‖ₑ * eLpNorm (fun x : E => (Δ g) ((s⁻¹)⁻¹ • x)) 2 (volume : Measure E) :=
      eLpNorm_const_smul t _ 2 (volume : Measure E)
    rw [he1, he2, hcs,
      Measure.eLpNorm_comp_inv_smul volume (Δ g) (inv_ne_zero hs.ne') 2,
      ← ofReal_norm, Real.norm_of_nonneg ht.le, abs_of_pos (inv_pos.mpr hs), ENNReal.toReal_ofNat,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
      ENNReal.toReal_ofReal (by positivity), mul_assoc]
  have hrop : ‖realSchrodingerOp (E := E) 0 0 u‖ = ‖laplacianCLM u‖ := by
    rw [realSchrodingerOp_zero, negLaplacianAddConstCLM_apply, zero_smul, add_zero, norm_neg]
  have hineq := hbound u
  rw [hrop, hu_lap_norm] at hineq
  have hle : c * ‖toL2CLM u‖ ≤ c * ‖u‖ :=
    mul_le_mul_of_nonneg_left (norm_toL2CLM_le u) hc.le
  have hcomb := hle.trans hineq
  rw [hu_val_norm] at hcomb
  have hscale_pos : 0 < s⁻¹ ^ ((finrank ℝ E : ℝ) / 2) := by positivity
  have hcancel : c * ‖toL2CLM (gaussianH2 (E := E))‖ ≤
      t * ‖laplacianCLM (gaussianH2 (E := E))‖ := by
    nlinarith
  have ht_eval : t * ‖laplacianCLM (gaussianH2 (E := E))‖ =
      c * ‖toL2CLM (gaussianH2 (E := E))‖ / 2 := by
    dsimp only [t]
    field_simp
  have hpos : 0 < c * ‖toL2CLM (gaussianH2 (E := E))‖ := mul_pos hc hg_pos
  linarith

/-- **Zero-dimensional sharpness of `δ > 0`.** When `E` is zero-dimensional (`Subsingleton E`),
`-Δ = 0` on `TauCeti.LaplacianH2Space E` while `gaussianH2 ≠ 0`, so `realSchrodingerOp 0 0` is
not bounded below. -/
theorem not_exists_coercive_realSchrodingerOp_zero_of_subsingleton [Subsingleton E] :
    ¬ ∃ c > 0, ∀ u : LaplacianH2Space E, c * ‖u‖ ≤ ‖realSchrodingerOp (E := E) 0 0 u‖ := by
  rintro ⟨c, hc, hbound⟩
  have hlap0 : laplacianCLM (gaussianH2 (E := E)) = 0 := by
    apply Lp.ext
    have hae : (laplacianCLM (gaussianH2 (E := E)) : E → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [Wkp.laplacianL2_ae (gaussianH2 (E := E)).toWkp] with x hx
      rw [laplacianCLM_apply, hx, Subsingleton.elim (Wkp.iteratedGradient 1 _ x) 0,
        ContinuousLinearMap.toLinearMap_zero, map_zero, Pi.zero_apply]
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae hae) (Lp.coeFn_zero ℝ 2 _).symm
  have h0 := hbound (gaussianH2 (E := E))
  rw [realSchrodingerOp_zero, negLaplacianAddConstCLM_apply, zero_smul, add_zero, norm_neg,
    hlap0, norm_zero] at h0
  have hpos : 0 < c * ‖gaussianH2 (E := E)‖ := mul_pos hc norm_gaussianH2_pos
  linarith

end LaplacianH2Space

end TauCeti
