/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import TauCeti.Analysis.Sobolev.Trace.Extension

import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nitsche Half-Space Reflection and Exact Half-Space Korn Inequality

Foundations (under standard Lean axioms) for higher-order Navier--Lamé boundary regularity:

1. **Finite-regularity compactly supported `C^k` multiplication in `W^{k,p}`**:
   `TauCeti.PDE.wkp_exists_value_ae_eq_mul_of_hasCompactSupport`.
2. **Exact Half-Space Korn Inequality via 2-Term Nitsche Reflection**:
   `TauCeti.PDE.korn_first_inequality_top`, `TauCeti.PDE.nitscheExtendL`,
   `TauCeti.PDE.euclideanUpperHalfSpaceOpens`, and `TauCeti.PDE.korn_first_inequality_halfSpace`
   (`‖∇v‖² ≤ 288 ‖ε(v)‖²` on `ℝ^d_+`, with zero lower-order `L²` term).
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal

namespace TauCeti.PDE

/-! ### Section 1: Finite-Regularity `C^k` Multiplication in `W^{k,p}` -/

section FiniteContDiffMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Compactly supported `C^k` multiplication in `W^{k,p}`.** If `ψ : E → ℝ` is `C^k` with
compact support and `u ∈ W^{k,p}(Ω)`, then `ψ u` belongs to `W^{k,p}(Ω)`. -/
theorem wkp_exists_value_ae_eq_mul_of_hasCompactSupport (k : ℕ) {psi : E → ℝ}
    (hpsi : ContDiff ℝ k psi) (hcpt : HasCompactSupport psi) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (Wkp.value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * Wkp.value k u x :=
  Wkp.exists_value_ae_eq_mul_of_bddDerivOn (hcpt.bddDerivOn hpsi Omega) u

end FiniteContDiffMul

/-! ### Section 2: Whole-Space Korn, Nitsche Reflection, and Exact Half-Space Korn Inequality -/

section NitscheHalfSpaceKorn

private theorem ae_of_ae_restrict_top {F : Type*} [MeasurableSpace F] [TopologicalSpace F]
    {μ : Measure F} {p : F → Prop}
    (h : ∀ᵐ x ∂μ.restrict ((⊤ : Opens F) : Set F), p x) : ∀ᵐ x ∂μ, p x :=
  h.filter_mono (le_of_eq (by simp))

private theorem integral_restrict_top {F : Type*} [MeasurableSpace F] [TopologicalSpace F]
    {μ : Measure F} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : F → G) :
    ∫ x, f x ∂μ.restrict ((⊤ : Opens F) : Set F) = ∫ x, f x ∂μ := by
  simp

private theorem eLpNorm_restrict_top {F : Type*} [MeasurableSpace F] [TopologicalSpace F]
    {μ : Measure F} {G : Type*} [NormedAddCommGroup G] (f : F → G) (p : ℝ≥0∞) :
    eLpNorm f p (μ.restrict ((⊤ : Opens F) : Set F)) = eLpNorm f p μ := by
  simp

private theorem w1pPartialDerivL_ofTestFunctionₗ_top_ae {d : ℕ} (j : Fin d)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∀ᵐ x ∂volume,
      w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x =
        (∂_{EuclideanSpace.single j (1 : ℝ)} φ :
          𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have h1 := ae_of_ae_restrict_top
    (w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
  have h2 := ae_of_ae_restrict_top (gradientTestFunctionLp_apply_ae (mu := volume)
    (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) 2 φ)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2]
  have hgrad : ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ej⟫_ℝ =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ej := by
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L ej)
      (toDual_gradient (f := (φ : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad, ← TestFunction.lineDerivOp_apply_eq_fderiv]

private theorem integral_lineDerivOp_mul_testFunction_top {d : ℕ}
    (α β : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (∂_{v} α : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x * β x =
      -∫ x, α x * (∂_{v} β : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x := by
  have hweak := (hasWeakFDerivOn_testFunction (μ := volume) β).hasWeakLineDerivOn v
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul α
  have h1 : ∀ x, lineDeriv ℝ (α : EuclideanSpace ℝ (Fin d) → ℝ) x v • β x =
      (∂_{v} α : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x * β x := fun x ↦ by
    rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
  have h2 : ∀ x, α x • innerSL ℝ (∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x) v =
      α x * (∂_{v} β : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x := fun x ↦ by
    rw [smul_eq_mul, TestFunction.lineDerivOp_apply_eq_fderiv, innerSL_apply_apply]
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L v)
      (toDual_gradient (f := (β : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    have hgrad : ⟪∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ =
        fderiv ℝ (β : EuclideanSpace ℝ (Fin d) → ℝ) x v := by
      simpa only [InnerProductSpace.toDual_apply_apply] using h
    rw [hgrad]
  simpa only [h1, h2] using hibp

private theorem inner_w1pPartialDerivL_swap_top {d : ℕ} (i j : Fin d)
    (w₁ w₂ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    ⟪w1pPartialDerivL j w₁, w1pPartialDerivL i w₂⟫_ℝ =
      ⟪w1pPartialDerivL i w₁, w1pPartialDerivL j w₂⟫_ℝ := by
  have htest (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
      ⟪w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
          w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
          w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ := by
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hinner (a b : Fin d) :
        ⟪w1pPartialDerivL a (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
            w1pPartialDerivL b (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
          ∫ x, (∂_{EuclideanSpace.single a (1 : ℝ)} φ :
              𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x *
            (∂_{EuclideanSpace.single b (1 : ℝ)} ψ :
              𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x := by
      rw [L2.inner_def, integral_restrict_top]
      refine integral_congr_ae ?_
      filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_top_ae a φ,
        w1pPartialDerivL_ofTestFunctionₗ_top_ae b ψ] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner j i, hinner i j]
    calc ∫ x, (∂_{ej} φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x *
            (∂_{ei} ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x
        = -∫ x, φ x * (∂_{ej} (∂_{ei} ψ) :
            𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x :=
          integral_lineDerivOp_mul_testFunction_top φ (∂_{ei} ψ) ej
      _ = -∫ x, φ x * (∂_{ei} (∂_{ej} ψ) :
            𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x := by
          rw [TestFunction.lineDerivOp_comm ψ ej ei]
      _ = ∫ x, (∂_{ei} φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x *
            (∂_{ej} ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) x :=
          (integral_lineDerivOp_mul_testFunction_top φ (∂_{ej} ψ) ei).symm
  have hstep1 (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
      ⟪w1pPartialDerivL j w₁,
          w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i w₁,
          w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ := by
    have hcl : IsClosed {u₁ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 |
        ⟪w1pPartialDerivL j u₁,
            w1pPartialDerivL i (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i u₁,
            w1pPartialDerivL j (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)⟫_ℝ} :=
      isClosed_eq
        (Continuous.inner (w1pPartialDerivL j).continuous continuous_const)
        (Continuous.inner (w1pPartialDerivL i).continuous continuous_const)
    exact w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ htest φ ψ)
      (W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top w₁)
  have hcl2 : IsClosed {u₂ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 |
      ⟪w1pPartialDerivL j w₁, w1pPartialDerivL i u₂⟫_ℝ =
      ⟪w1pPartialDerivL i w₁, w1pPartialDerivL j u₂⟫_ℝ} :=
    isClosed_eq
      (Continuous.inner continuous_const (w1pPartialDerivL i).continuous)
      (Continuous.inner continuous_const (w1pPartialDerivL j).continuous)
  exact w1p0Submodule_subset_of_isClosed hcl2 hstep1
    (W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top w₂)

private theorem two_mul_norm_half_add_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    2 * ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real]
  ring

private theorem korn_top_sum_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (g : Fin d → Fin d → H)
    (hswap : ∀ i j, ⟪g i j, g j i⟫_ℝ = ⟪g i i, g j j⟫_ℝ) :
    2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (g i j + g j i)‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖g i j‖ ^ 2) + ‖∑ i : Fin d, g i i‖ ^ 2 := by
  rw [Finset.mul_sum]
  have h1 : (∑ i : Fin d, 2 * ∑ j : Fin d, ‖(1 / 2 : ℝ) • (g i j + g j i)‖ ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) * ‖g i j‖ ^ 2 + ⟪g i j, g j i⟫_ℝ +
          (1 / 2 : ℝ) * ‖g j i‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ two_mul_norm_half_add_sq _ _
  rw [h1]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap_norm :
      (∑ i : Fin d, ∑ j : Fin d, ‖g j i‖ ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, ‖g i j‖ ^ 2 :=
    Finset.sum_comm
  have hdiv :
      (∑ i : Fin d, ∑ j : Fin d, ⟪g i j, g j i⟫_ℝ) = ‖∑ i : Fin d, g i i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hswap i j
  rw [hswap_norm, hdiv]
  ring

private theorem norm_sobolevSymmStrainL_sq_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : SobolevH1Vec Ω) :
    ‖sobolevSymmStrainL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ‖(1 / 2 : ℝ) • (w1pPartialDerivL j (v i) + w1pPartialDerivL i (v j))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (fun x ↦ ‖x‖ ^ 2) (sobolevSymmStrainL_apply v i j)

private theorem norm_sobolevGradL_sq_eq_sum {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : SobolevH1Vec Ω) :
    ‖sobolevGradL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialDerivL j (v i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (fun x ↦ ‖x‖ ^ 2) (sobolevGradL_apply v i j)

/-- **Whole-space Korn's first inequality (`Ω = ⊤`)**: for every `v ∈ H¹(ℝ^d; ℝ^d)`,
`‖∇v‖² ≤ 2 ‖ε(v)‖²`. -/
theorem korn_first_inequality_top {d : ℕ}
    (v : SobolevH1Vec (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) :
    ‖sobolevGradL v‖ ^ 2 ≤ 2 * ‖sobolevSymmStrainL v‖ ^ 2 := by
  have hD : ‖sobolevDivL v‖ ^ 2 = ‖∑ i : Fin d, w1pPartialDerivL i (v i)‖ ^ 2 :=
    congrArg (fun x ↦ ‖x‖ ^ 2) (sobolevDivL_apply v)
  have h2symm : 2 * ‖sobolevSymmStrainL v‖ ^ 2 =
      ‖sobolevGradL v‖ ^ 2 + ‖sobolevDivL v‖ ^ 2 := by
    calc 2 * ‖sobolevSymmStrainL v‖ ^ 2
        = 2 * ∑ i : Fin d, ∑ j : Fin d,
            ‖(1 / 2 : ℝ) • (w1pPartialDerivL j (v i) + w1pPartialDerivL i (v j))‖ ^ 2 :=
          congrArg (2 * ·) (norm_sobolevSymmStrainL_sq_eq v)
      _ = (∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialDerivL j (v i)‖ ^ 2) +
            ‖∑ i : Fin d, w1pPartialDerivL i (v i)‖ ^ 2 :=
          korn_top_sum_aux (fun i j ↦ w1pPartialDerivL j (v i))
            (fun i j ↦ inner_w1pPartialDerivL_swap_top i j (v i) (v j))
      _ = ‖sobolevGradL v‖ ^ 2 + ‖sobolevDivL v‖ ^ 2 :=
          congrArg₂ (· + ·) (norm_sobolevGradL_sq_eq_sum v).symm hD.symm
  linarith [sq_nonneg ‖sobolevDivL v‖]

/-- The open upper half-space `ℝ^d_+ = {x | 0 < x_{d-1}}` bundled as an `Opens`. -/
def euclideanUpperHalfSpaceOpens (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨euclideanUpperHalfSpace d, isOpen_euclideanUpperHalfSpace d⟩

@[simp]
theorem coe_euclideanUpperHalfSpaceOpens (d : ℕ) :
    (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))) =
      euclideanUpperHalfSpace d := by rfl

section SplitNitsche

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal dilation `(t, y') ↦ (2t, y')` on `WithLp 2 (ℝ × E)`. -/
private def normalDilation2 : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) where
  toFun z := WithLp.toLp 2 (2 * z.fst, z.snd)
  invFun z := WithLp.toLp 2 ((1 / 2 : ℝ) * z.fst, z.snd)
  left_inv z := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    change (1 / 2 : ℝ) * (2 * z.fst) = z.fst; ring
  right_inv z := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    change 2 * ((1 / 2 : ℝ) * z.fst) = z.fst; ring
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    change 2 * (x.fst + y.fst) = 2 * x.fst + 2 * y.fst; ring
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    change 2 * (c * x.fst) = c * (2 * x.fst); ring
  continuous_toFun := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
    ((continuous_const.mul (continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous)).prodMk
      (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous))
  continuous_invFun := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
    ((continuous_const.mul (continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous)).prodMk
      (continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous))

private theorem normalDilation2_fst (z : WithLp 2 (ℝ × E)) :
    (normalDilation2 z).fst = 2 * z.fst := rfl

private theorem normalDilation2_snd (z : WithLp 2 (ℝ × E)) :
    (normalDilation2 z).snd = z.snd := rfl

private theorem norm_normalDilation2_le :
    ‖(normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖2 * z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 ≤ 2 ^ 2 * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_pow]
  nlinarith [sq_nonneg ‖z.fst‖, sq_nonneg ‖z.snd‖]

private theorem fderiv_normalDilation2 (x : WithLp 2 (ℝ × E)) :
    fderiv ℝ (fun z : WithLp 2 (ℝ × E) ↦ normalDilation2 z) x =
      (normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :=
  (normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).fderiv

variable [FiniteDimensional ℝ E]

private theorem adjoint_normalDilation2 :
    (normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).adjoint =
      (normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [WithLp.prod_inner_apply]
  change ⟪x.fst, 2 * y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ =
    ⟪2 * x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ
  simp only [RCLike.inner_apply, conj_trivial]; ring

private theorem det_normalDilation2 :
    LinearMap.det ((normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
      WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) = 2 := by
  let q : WithLp 2 (ℝ × E) ≃ₗ[ℝ] ℝ × E := WithLp.linearEquiv 2 ℝ (ℝ × E)
  let P : (ℝ × E) →ₗ[ℝ] (ℝ × E) :=
    LinearMap.prodMap ((2 : ℝ) • LinearMap.id) LinearMap.id
  have hconj : ((normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
        WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      q.symm.toLinearMap.comp (P.comp q.symm.symm.toLinearMap) := by
    ext z; simp [q, P, normalDilation2]
  simp only [hconj, LinearMap.det_conj P q.symm, P, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

variable [MeasurableSpace E] [BorelSpace E]

/-- Precomposition with `normalDilation2` on `W^{1,2}(normalHalfSpace 0)`. -/
private def compNormalDilation2L :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 :=
  W1p.compL (normalDilation2 (E := E)) (L := 2) (c := 2) ENNReal.ofNat_ne_top
    (normalDilation2 (E := E) :
      WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).differentiable.differentiableOn
    (normalDilation2 (E := E)).injective.injOn
    (fun z hz ↦ by
      rw [SetLike.mem_coe, mem_normalHalfSpace] at hz ⊢
      have hz' : 0 < z.fst := hz
      change 0 < 2 * z.fst; linarith)
    (fun x _ ↦ by
      rw [fderiv_normalDilation2]
      exact norm_normalDilation2_le)
    (by positivity)
    (fun x _ ↦ by
      rw [fderiv_normalDilation2]
      change 2 ≤ |LinearMap.det ((normalDilation2 (E := E) :
        WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))|
      rw [det_normalDilation2, abs_of_pos (by positivity)])

private theorem value_compNormalDilation2L_ae
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.value (compNormalDilation2L u) =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
      fun z ↦ W1p.value u (normalDilation2 z) :=
  W1p.value_compL_ae _ _ _ _ _ _ _ _ u

private theorem gradient_compNormalDilation2L_ae
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.gradient (compNormalDilation2L u) =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
      fun z ↦ normalDilation2 (W1p.gradient u (normalDilation2 z)) := by
  refine (W1p.gradient_compL_ae _ _ _ _ _ _ _ _ u).trans ?_
  filter_upwards with z
  rw [fderiv_normalDilation2, adjoint_normalDilation2]
  rfl

private theorem halfSpaceTrace_compNormalDilation2L
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (compNormalDilation2L u) =
      W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 u := by
  let S : Set (W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :=
    {v | W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (compNormalDilation2L v) =
         W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v}
  have hS_closed : IsClosed S :=
    isClosed_eq
      ((W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous.comp
        compNormalDilation2L.continuous)
      (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous
  have htest : ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ) ∈ S := fun φ ↦ by
    let uφ := W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have huφ_ae : W1p.value uφ =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
        (φ : WithLp 2 (ℝ × E) → ℝ) := by
      filter_upwards [W1p.value_restrictL_ae le_top (W1p.ofTestFunctionₗ volume ⊤ 2 φ),
        ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (p := 2) φ)] with z h1 h2
      rw [h1, h2]
    have hD2_ae : W1p.value (compNormalDilation2L uφ) =ᵐ[
        volume.restrict (normalHalfSpace (E := E) 0)] fun z ↦ φ (normalDilation2 z) := by
      have hmap := map_restrict_le_smul_restrict_of_differentiableOn
        (volume : Measure (WithLp 2 (ℝ × E)))
        (normalHalfSpace (E := E) 0).isOpen
        (normalDilation2 (E := E) :
          WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).differentiable.differentiableOn
        (normalDilation2 (E := E)).injective.injOn
        (fun z hz ↦ by
          have hz' : 0 < z.ofLp.1 := (mem_normalHalfSpace (E := E) 0 z).1 hz
          refine (mem_normalHalfSpace (E := E) 0 (normalDilation2 z)).2 ?_
          change 0 < 2 * z.ofLp.1; linarith)
        (by positivity : (0 : ℝ) < 2)
        (fun x _ ↦ by
          rw [(normalDilation2 (E := E) :
            WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).fderiv]
          change 2 ≤ |LinearMap.det ((normalDilation2 (E := E) :
            WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
              WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))|
          rw [det_normalDilation2, abs_of_pos (by positivity)])
      have hcomp := ae_comp_of_map_absolutelyContinuous
        (normalDilation2 (E := E)).continuous.aemeasurable
        (Measure.absolutelyContinuous_of_le_smul hmap) huφ_ae
      filter_upwards [value_compNormalDilation2L_ae uφ, hcomp] with z h1 h2
      rw [h1, h2]
    apply Lp.ext
    filter_upwards [
      W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top 0
        (φ.continuous.comp (normalDilation2 (E := E)).continuous).continuousOn hD2_ae,
      W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top 0
        φ.continuous.continuousOn huφ_ae] with y h1 h2
    rw [h1, h2]
    dsimp only [Function.comp_apply]
    congr 1
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    change 2 * (0 : ℝ) = 0; ring
  have hpre : IsClosed ((W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)) ⁻¹' S) :=
    hS_closed.preimage (W1p.restrictL le_top).continuous
  have hw_mem : W1p.extendByReflectionL 0 u ∈
      (W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)) ⁻¹' S :=
    w1p0Submodule_subset_of_isClosed hpre htest
      (W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top (W1p.extendByReflectionL 0 u))
  rw [Set.mem_preimage, W1p.restrictL_extendByReflectionL] at hw_mem
  exact hw_mem

/-- Zero extension of `compNormalDilation2L u - u` to `W^{1,2}(ℝ × E)`, valid because `u ∘ D_2`
and `u` share the exact same boundary trace on `{0} × E`. -/
private def dilDiffZeroExtL :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
  ContinuousLinearMap.codRestrict
    (((Sobolev1JetLp.extendByZeroₗᵢ
        (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)).toContinuousLinearMap.comp
      (w1pSubmodule (volume : Measure (WithLp 2 (ℝ × E)))
        (normalHalfSpace (E := E) 0) 2).toSubmodule.subtypeL).comp
      (compNormalDilation2L - ContinuousLinearMap.id ℝ _))
    (w1pSubmodule (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2).toSubmodule
    (fun u ↦ by
      change Sobolev1JetLp.extendByZeroₗᵢ le_top
        ((compNormalDilation2L u - u :
          W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
          Sobolev1JetLp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) ∈
        w1pSubmodule volume ⊤ 2
      rw [W1p.extendByZeroₗᵢ_mem_w1pSubmodule_iff_halfSpaceTrace_eq_zero (p := 2)
        ENNReal.ofNat_ne_top 0, map_sub, halfSpaceTrace_compNormalDilation2L, sub_self])

/-- **Two-term Nitsche reflection operator** `N_{a,b} : W^{1,2}(ℝ_+ × E) → W^{1,2}(ℝ × E)`
for `a + b = 1`: equals `u(t, y')` for `t > 0` and `a u(-t, y') + b u(-2t, y')` for `t < 0`. -/
def nitscheExtendL (a b : ℝ) (_hab : a + b = 1) :
    W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
  W1p.extendByReflectionL 0 +
    b • (W1p.compAffineIsometryEquivL (normalReflection E 0) (by simp)).comp dilDiffZeroExtL

omit [MeasurableSpace E] [BorelSpace E] in
private theorem normalReflection_zero_apply (z : WithLp 2 (ℝ × E)) :
    normalReflection E 0 z = normalLinearReflection E z := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [normalReflection_apply, normalLinearReflection_apply]

private theorem coe_dilDiffZeroExtL
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    (dilDiffZeroExtL u : Sobolev1JetLp (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) =
      Sobolev1JetLp.extendByZeroₗᵢ (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
        ((compNormalDilation2L u - u :
          W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
          Sobolev1JetLp (volume : Measure (WithLp 2 (ℝ × E)))
            (normalHalfSpace (E := E) 0) 2) := by
  simp only [dilDiffZeroExtL, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, Submodule.subtypeL_apply]

private theorem gradient_dilDiffZeroExtL_ind_ae
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.gradient (dilDiffZeroExtL u) =ᵐ[volume]
      fun z ↦ normalDilation2 ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient u) (normalDilation2 z)) -
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) z := by
  have hH : MeasurableSet (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hZ_grad : W1p.gradient (dilDiffZeroExtL u) =ᵐ[volume]
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
        (W1p.gradient (compNormalDilation2L u - u)) := by
    rw [W1p.gradient_coe, coe_dilDiffZeroExtL, Sobolev1JetLp.gradient_extendByZeroₗᵢ,
      ← W1p.gradient_coe]
    exact ae_of_ae_restrict_top (coeFn_extendByZeroLpₗᵢ ℝ hH.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr le_top) (W1p.gradient (compNormalDilation2L u - u)))
  have hdiff_H : W1p.gradient (compNormalDilation2L u - u) =ᵐ[
      volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun z ↦ normalDilation2 (W1p.gradient u (normalDilation2 z)) - W1p.gradient u z := by
    filter_upwards [W1p.gradient_sub_ae (compNormalDilation2L u) u,
      gradient_compNormalDilation2L_ae u] with z h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hdiff_ind := (ae_eq_restrict_iff_indicator_ae_eq hH).1 hdiff_H
  filter_upwards [hZ_grad, hdiff_ind] with z h1 h2
  rw [h1, h2]
  by_cases hz : z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  · have hz2 : normalDilation2 z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      have hz' : 0 < z.fst := (mem_normalHalfSpace (E := E) 0 z).1 hz
      refine (mem_normalHalfSpace (E := E) 0 (normalDilation2 z)).2 ?_
      change 0 < 2 * z.fst; linarith
    rw [indicator_of_mem hz, indicator_of_mem hz2, indicator_of_mem hz]
  · have hz2 : normalDilation2 z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
      fun h ↦ hz (by
        have hlt : 0 < 2 * z.fst := (mem_normalHalfSpace (E := E) 0 (normalDilation2 z)).1 h
        exact (mem_normalHalfSpace (E := E) 0 z).2 (by linarith))
    rw [indicator_of_notMem hz, indicator_of_notMem hz2, indicator_of_notMem hz, map_zero, sub_zero]

private theorem gradient_add_smul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {U : Opens X} (u₁ u₂ : W1p μ U 2) (b : ℝ) :
    W1p.gradient (u₁ + b • u₂) = W1p.gradient u₁ + b • W1p.gradient u₂ := by
  simp only [map_add, map_smul]

private theorem ae_coeFn_of_eq_add_smul {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    {f g₁ g₂ : Lp F p μ} {b : ℝ} (h : f = g₁ + b • g₂) :
    (f : α → F) =ᵐ[μ] fun x ↦ g₁ x + b • g₂ x := by
  subst h
  filter_upwards [Lp.coeFn_add g₁ (b • g₂), Lp.coeFn_smul b g₂] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply]

private theorem gradient_nitscheExtendL_eq (a b : ℝ) (hab : a + b = 1)
    (hTop : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      normalReflection E 0 ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))))
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.gradient (nitscheExtendL a b hab u) =
      W1p.gradient (W1p.extendByReflectionL 0 u) +
        b • W1p.gradient (W1p.compAffineIsometryEquivL (normalReflection E 0) hTop
          (dilDiffZeroExtL u)) :=
  gradient_add_smul (W1p.extendByReflectionL 0 u)
    (W1p.compAffineIsometryEquivL (normalReflection E 0) hTop (dilDiffZeroExtL u)) b

private theorem gradient_nitscheExtendL_ae (a b : ℝ) (hab : a + b = 1)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    W1p.gradient (nitscheExtendL a b hab u) =ᵐ[volume] fun x ↦
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) x +
        a • normalLinearReflection E
          ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u)
            (normalReflection E 0 x)) +
        b • normalLinearReflection E (normalDilation2
          ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u)
            (normalDilation2 (normalReflection E 0 x)))) := by
  let H : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  have hTop : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      normalReflection E 0 ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by
    simp
  have hlin_symm : (normalReflection E 0).linearIsometryEquiv.symm = normalLinearReflection E := by
    have hlin : (normalReflection E 0).linearIsometryEquiv = normalLinearReflection E :=
      LinearIsometryEquiv.ext fun y ↦ by
        have h0 : normalReflection E 0 0 = 0 := by
          rw [normalReflection_zero_apply]; exact map_zero _
        have hy : (normalReflection E 0).linearIsometryEquiv y = normalReflection E 0 y := by
          have h := (normalReflection E 0).map_vadd 0 y
          simpa [h0] using h.symm
        rw [hy, normalReflection_zero_apply]
    rw [hlin]
    refine LinearIsometryEquiv.ext fun x ↦ ?_
    apply (normalLinearReflection E).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    ext <;> simp [normalLinearReflection_apply]
  let g1 := W1p.gradient (W1p.extendByReflectionL 0 u)
  let g2 := W1p.gradient (W1p.compAffineIsometryEquivL (normalReflection E 0) hTop
    (dilDiffZeroExtL u))
  have hZ_refl : g2 =ᵐ[volume]
      fun x ↦ normalLinearReflection E (normalDilation2
          (H.indicator (W1p.gradient u) (normalDilation2 (normalReflection E 0 x)))) -
        normalLinearReflection E (H.indicator (W1p.gradient u) (normalReflection E 0 x)) := by
    have h1 := ae_of_ae_restrict_top
      (W1p.gradient_compAffineIsometryEquivL_ae (normalReflection E 0) hTop (dilDiffZeroExtL u))
    have h2 := (measurePreserving_normalReflection (E := E) 0).quasiMeasurePreserving.ae_eq_comp
      (gradient_dilDiffZeroExtL_ind_ae u)
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hlin_symm, map_sub]
  have hadd : W1p.gradient (nitscheExtendL a b hab u) =ᵐ[volume]
      fun x ↦ g1 x + b • g2 x :=
    ae_of_ae_restrict_top (ae_coeFn_of_eq_add_smul (gradient_nitscheExtendL_eq a b hab hTop u))
  filter_upwards [hadd, W1p.gradient_extendByReflectionL_ae 0 u, hZ_refl] with x h1 h2 h3
  rw [h1, h2, h3]
  have ha : (1 : ℝ) - b = a := by linarith
  rw [smul_sub, ← ha, sub_smul, one_smul]
  abel

end SplitNitsche

section HalfSpaceKorn

private theorem halfSpaceSplit_preimage {d : ℕ} (hd : 0 < d) :
    (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).symm.toAffineIsometryEquiv ⁻¹'
        (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))) := by
  ext z
  rw [mem_preimage, coe_euclideanUpperHalfSpaceOpens, SetLike.mem_coe, mem_normalHalfSpace,
    mem_euclideanUpperHalfSpace, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    euclideanSplitEquiv_symm_apply hd, verticalCoord_euclideanSplitJoin hd]

private def halfSpaceRefl1 {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e := euclideanSplitEquiv hd
  e.toContinuousLinearEquiv.trans
    ((normalLinearReflection (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearEquiv.trans
      e.symm.toContinuousLinearEquiv)

private def halfSpaceRefl2 {d : ℕ} (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e := euclideanSplitEquiv hd
  e.toContinuousLinearEquiv.trans
    (((normalLinearReflection (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearEquiv.trans
      (normalDilation2 (E := EuclideanSpace ℝ (Fin (d - 1))))).trans
      e.symm.toContinuousLinearEquiv)

private theorem halfSpaceRefl1_apply {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    halfSpaceRefl1 hd x =
      (euclideanSplitEquiv hd).symm
        (normalReflection (EuclideanSpace ℝ (Fin (d - 1))) 0 (euclideanSplitEquiv hd x)) := by
  change (euclideanSplitEquiv hd).symm
    (normalLinearReflection (EuclideanSpace ℝ (Fin (d - 1))) (euclideanSplitEquiv hd x)) = _
  rw [normalReflection_zero_apply]

private theorem halfSpaceRefl2_apply {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    halfSpaceRefl2 hd x =
      (euclideanSplitEquiv hd).symm (normalDilation2
        (normalReflection (EuclideanSpace ℝ (Fin (d - 1))) 0 (euclideanSplitEquiv hd x))) := by
  change (euclideanSplitEquiv hd).symm (normalDilation2
    (normalLinearReflection (EuclideanSpace ℝ (Fin (d - 1))) (euclideanSplitEquiv hd x))) = _
  rw [normalReflection_zero_apply]

private theorem abs_det_halfSpaceRefl1 {d : ℕ} (hd : 0 < d) :
    |LinearMap.det (halfSpaceRefl1 hd :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = 1 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e := euclideanSplitEquiv hd
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.trans ((normalLinearReflection E).trans e.symm)
  have hQ : (halfSpaceRefl1 hd :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = Q.toLinearEquiv := by
    ext x; rfl
  rw [hQ]
  have hsq : Q.toLinearEquiv.toLinearMap.comp Q.toLinearEquiv.toLinearMap = LinearMap.id := by
    ext x i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, Q, LinearIsometryEquiv.trans_apply,
      LinearMap.id_apply, e.apply_symm_apply]
    have hinv : normalLinearReflection E (normalLinearReflection E (e x)) = e x := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [normalLinearReflection_apply]
    rw [hinv, e.symm_apply_apply]
  have hmul : LinearMap.det (Q.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hsq, LinearMap.det_id]
  have habs : |LinearMap.det (Q.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d))| ^ 2 = 1 := by
    rw [sq_abs]; exact hmul
  nlinarith [abs_nonneg (LinearMap.det (Q.toLinearEquiv :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))]

private theorem abs_det_halfSpaceRefl2 {d : ℕ} (hd : 0 < d) :
    |LinearMap.det (halfSpaceRefl2 hd :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = 2 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e := euclideanSplitEquiv hd
  let D2e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.toContinuousLinearEquiv.trans (normalDilation2.trans e.symm.toContinuousLinearEquiv)
  have hcomp : (halfSpaceRefl2 hd :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (D2e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
      (halfSpaceRefl1 hd : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine LinearMap.ext fun x ↦ ?_
    change halfSpaceRefl2 hd x = D2e (halfSpaceRefl1 hd x)
    simp only [halfSpaceRefl2, D2e, halfSpaceRefl1, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    dsimp only [e]
    rw [(euclideanSplitEquiv hd).apply_symm_apply]
  have hD2_det : LinearMap.det (D2e :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 2 := by
    have hc : (D2e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        e.symm.toLinearEquiv.toLinearMap.comp
          (((normalDilation2 (E := E) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
            WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)).comp
            e.symm.toLinearEquiv.symm.toLinearMap) := by
      ext x; rfl
    rw [hc, LinearMap.det_conj _ e.symm.toLinearEquiv, det_normalDilation2]
  rw [hcomp, LinearMap.det_comp, abs_mul, hD2_det, abs_of_pos (by positivity),
    abs_det_halfSpaceRefl1 hd, mul_one]

private theorem qmp_normalDilation2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    QuasiMeasurePreserving (normalDilation2 (E := E)) volume volume := by
  refine ⟨(normalDilation2 (E := E)).continuous.measurable.aemeasurable, ?_⟩
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn
    (volume : Measure (WithLp 2 (ℝ × E))) isOpen_univ
    (normalDilation2 (E := E) :
      WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).differentiable.differentiableOn
    (normalDilation2 (E := E)).injective.injOn (mapsTo_univ _ _)
    (by positivity : (0 : ℝ) < 2) (fun x _ ↦ by
      rw [(normalDilation2 (E := E) :
        WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).fderiv]
      change 2 ≤ |LinearMap.det ((normalDilation2 (E := E) :
        WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
          WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))|
      rw [det_normalDilation2, abs_of_pos (by positivity)])
  rw [Measure.restrict_univ] at hmap
  exact Measure.absolutelyContinuous_of_le_smul hmap

private theorem qmp_halfSpaceRefl1 {d : ℕ} (hd : 0 < d) :
    QuasiMeasurePreserving (halfSpaceRefl1 hd) volume volume := by
  refine ⟨(halfSpaceRefl1 hd).continuous.measurable.aemeasurable, ?_⟩
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn
    (volume : Measure (EuclideanSpace ℝ (Fin d))) isOpen_univ
    (halfSpaceRefl1 hd : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)).differentiable.differentiableOn
    (halfSpaceRefl1 hd).injective.injOn (mapsTo_univ _ _) (by positivity : (0 : ℝ) < 1)
    (fun x _ ↦ by
      rw [(halfSpaceRefl1 hd :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).fderiv]
      change 1 ≤ |LinearMap.det (halfSpaceRefl1 hd :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
      rw [abs_det_halfSpaceRefl1 hd])
  rw [Measure.restrict_univ] at hmap
  exact Measure.absolutelyContinuous_of_le_smul hmap

private theorem qmp_halfSpaceRefl2 {d : ℕ} (hd : 0 < d) :
    QuasiMeasurePreserving (halfSpaceRefl2 hd) volume volume := by
  refine ⟨(halfSpaceRefl2 hd).continuous.measurable.aemeasurable, ?_⟩
  have hmap := map_restrict_le_smul_restrict_of_differentiableOn
    (volume : Measure (EuclideanSpace ℝ (Fin d))) isOpen_univ
    (halfSpaceRefl2 hd : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)).differentiable.differentiableOn
    (halfSpaceRefl2 hd).injective.injOn (mapsTo_univ _ _) (by positivity : (0 : ℝ) < 2)
    (fun x _ ↦ by
      rw [(halfSpaceRefl2 hd :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).fderiv]
      change 2 ≤ |LinearMap.det (halfSpaceRefl2 hd :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
      rw [abs_det_halfSpaceRefl2 hd])
  rw [Measure.restrict_univ] at hmap
  exact Measure.absolutelyContinuous_of_le_smul hmap

private theorem splitEquiv_single_last {d : ℕ} (hd : 0 < d) :
    euclideanSplitEquiv hd
      (EuclideanSpace.single (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d) (1 : ℝ)) =
      WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change (euclideanSplitEquiv hd
      (EuclideanSpace.single (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d) (1 : ℝ))).fst = 1
    rw [fst_euclideanSplitEquiv hd, verticalCoord_apply_of_pos hd]
    simp
  · ext k
    change (euclideanSplitEquiv hd
      (EuclideanSpace.single (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d) (1 : ℝ))).snd k = 0
    rw [snd_euclideanSplitEquiv hd, tangentialCoord_apply]
    have hk : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le d 1)⟩ : Fin d) ≠
        ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      intro h0; have := congrArg Fin.val h0; simp at this; omega
    simp [hk]

private theorem splitEquiv_single_tan {d : ℕ} (hd : 0 < d) (j : Fin d)
    (hj : j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    (euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))).ofLp.1 = 0 := by
  change (euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))).fst = 0
  rw [fst_euclideanSplitEquiv hd, verticalCoord_apply_of_pos hd]
  have hne : (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d) ≠ j := hj.symm
  simp [hne]

private theorem inner_normalLinearReflection_split {d : ℕ} (hd : 0 < d)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (j : Fin d) :
    ⟪normalLinearReflection (EuclideanSpace ℝ (Fin (d - 1))) w,
        euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then -1 else 1) *
        ⟪w, euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
  by_cases hj : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  · subst hj
    simp only [ite_true]
    rw [splitEquiv_single_last hd, normalLinearReflection_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪-w.ofLp.1, (1 : ℝ)⟫_ℝ +
        ⟪w.ofLp.2, (0 : EuclideanSpace ℝ (Fin (d - 1)))⟫_ℝ =
      -1 * (⟪w.ofLp.1, (1 : ℝ)⟫_ℝ +
        ⟪w.ofLp.2, (0 : EuclideanSpace ℝ (Fin (d - 1)))⟫_ℝ)
    rw [inner_zero_right, add_zero, add_zero, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial]
    ring
  · simp only [hj, ite_false, one_mul]
    rw [normalLinearReflection_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    let ej := euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))
    change ⟪-w.ofLp.1, ej.ofLp.1⟫_ℝ + ⟪w.ofLp.2, ej.ofLp.2⟫_ℝ =
      ⟪w.ofLp.1, ej.ofLp.1⟫_ℝ + ⟪w.ofLp.2, ej.ofLp.2⟫_ℝ
    have h0 : ej.ofLp.1 = 0 := splitEquiv_single_tan hd j hj
    rw [h0, inner_zero_right, inner_zero_right]

private theorem inner_normalDilation2_split {d : ℕ} (hd : 0 < d)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (j : Fin d) :
    ⟪normalDilation2 w, euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then 2 else 1) *
        ⟪w, euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
  by_cases hj : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  · subst hj
    simp only [ite_true]
    rw [splitEquiv_single_last hd, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪2 * w.ofLp.1, (1 : ℝ)⟫_ℝ +
        ⟪w.ofLp.2, (0 : EuclideanSpace ℝ (Fin (d - 1)))⟫_ℝ =
      2 * (⟪w.ofLp.1, (1 : ℝ)⟫_ℝ +
        ⟪w.ofLp.2, (0 : EuclideanSpace ℝ (Fin (d - 1)))⟫_ℝ)
    rw [inner_zero_right, add_zero, add_zero, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial]
    ring
  · simp only [hj, ite_false, one_mul]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    let ej := euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))
    change ⟪2 * w.ofLp.1, ej.ofLp.1⟫_ℝ + ⟪w.ofLp.2, ej.ofLp.2⟫_ℝ =
      ⟪w.ofLp.1, ej.ofLp.1⟫_ℝ + ⟪w.ofLp.2, ej.ofLp.2⟫_ℝ
    have h0 : ej.ofLp.1 = 0 := splitEquiv_single_tan hd j hj
    rw [h0, inner_zero_right, inner_zero_right]

private def halfSpaceNitscheComp {d : ℕ} (hd : 0 < d) (a b : ℝ) (hab : a + b = 1) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) (euclideanUpperHalfSpaceOpens d) 2 →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 :=
  (W1p.compAffineIsometryEquivL (euclideanSplitEquiv hd).toAffineIsometryEquiv
    (by simp : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))).comp
    ((nitscheExtendL a b hab).comp
      (W1p.compAffineIsometryEquivL (euclideanSplitEquiv hd).symm.toAffineIsometryEquiv
        (halfSpaceSplit_preimage hd)))

private theorem splitGradient_ind_ae {d : ℕ} (hd : 0 < d)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) (euclideanUpperHalfSpaceOpens d) 2)
    (j : Fin d) :
    ∀ᵐ z ∂volume,
      ⟪(normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).indicator
          (W1p.gradient (W1p.compAffineIsometryEquivL (p := 2)
            (euclideanSplitEquiv hd).symm.toAffineIsometryEquiv (halfSpaceSplit_preimage hd) u)) z,
        euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator
          (w1pPartialDerivL j u) ((euclideanSplitEquiv hd).symm z) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e := euclideanSplitEquiv hd
  let H := euclideanUpperHalfSpaceOpens d
  let Hsplit := normalHalfSpace (E := E) 0
  have hto_grad : ∀ᵐ z ∂volume.restrict (Hsplit : Set (WithLp 2 (ℝ × E))),
      ⟪W1p.gradient (W1p.compAffineIsometryEquivL (p := 2) e.symm.toAffineIsometryEquiv
          (halfSpaceSplit_preimage hd) u) z, e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        w1pPartialDerivL j u (e.symm z) := by
    have hmp : MeasurePreserving e.symm (volume.restrict (Hsplit : Set (WithLp 2 (ℝ × E))))
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) := by
      have h := e.symm.measurePreserving.restrict_preimage H.isOpen.measurableSet
      have hpre' : (Hsplit : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' H := by
        simpa only [Hsplit, H, e, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using
          halfSpaceSplit_preimage hd
      rwa [← hpre'] at h
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv
        (halfSpaceSplit_preimage hd) u,
      hmp.quasiMeasurePreserving.ae (w1pPartialDerivL_apply_ae j u)] with z h1 h2
    rw [h1, h2]
    change ⟪e (W1p.gradient u (e.symm z)), e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ = _
    exact e.inner_map_map _ _
  have h := (ae_eq_restrict_iff_indicator_ae_eq Hsplit.isOpen.measurableSet).1 hto_grad
  filter_upwards [h] with z hz
  change ⟪(Hsplit : Set (WithLp 2 (ℝ × E))).indicator _ z,
      e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
    (H : Set (EuclideanSpace ℝ (Fin d))).indicator (w1pPartialDerivL j u) (e.symm z)
  by_cases hmem : z ∈ (Hsplit : Set (WithLp 2 (ℝ × E)))
  · have hmem' : e.symm z ∈ (H : Set (EuclideanSpace ℝ (Fin d))) := by
      rwa [halfSpaceSplit_preimage hd] at hmem
    rw [Set.mem_ofPred_eq, indicator_of_mem hmem, indicator_of_mem hmem] at hz
    rw [indicator_of_mem hmem, indicator_of_mem hmem']
    exact hz
  · have hmem' : e.symm z ∉ (H : Set (EuclideanSpace ℝ (Fin d))) := by
      rwa [halfSpaceSplit_preimage hd] at hmem
    rw [indicator_of_notMem hmem, indicator_of_notMem hmem', inner_zero_left]

private theorem w1pPartialDerivL_compSplit_ae {d : ℕ} (hd : 0 < d)
    (htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
    (w : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) ⊤ 2)
    (j : Fin d) :
    ∀ᵐ x ∂volume,
      w1pPartialDerivL j (W1p.compAffineIsometryEquivL (p := 2)
          (euclideanSplitEquiv hd).toAffineIsometryEquiv htop_pre w) x =
        ⟪W1p.gradient w (euclideanSplitEquiv hd x),
          euclideanSplitEquiv hd (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
  let e := euclideanSplitEquiv hd
  have h1 := ae_of_ae_restrict_top
    (w1pPartialDerivL_apply_ae j (W1p.compAffineIsometryEquivL (p := 2)
      e.toAffineIsometryEquiv htop_pre w))
  have h2 := ae_of_ae_restrict_top
    (W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv htop_pre w)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  change ⟪e.symm (W1p.gradient w (e x)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
  have h := (e.inner_map_map (e.symm (W1p.gradient w (e x)))
    (EuclideanSpace.single j (1 : ℝ))).symm
  rwa [e.apply_symm_apply] at h

private theorem ae_nitsche_deriv_combine {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] [InnerProductSpace ℝ β] {μ : Measure α}
    {f p : α → ℝ} {G g : β → β} {e r₁ r₂ : α → β} {ρ₁ ρ₂ : α → α}
    {v : β} {L₁ L₂ : β → β} {a b s₁ s₂ : ℝ}
    (hL₁ : ∀ w : β, ⟪L₁ w, v⟫_ℝ = s₁ * ⟪w, v⟫_ℝ)
    (hL₂ : ∀ w : β, ⟪L₂ w, v⟫_ℝ = s₁ * (s₂ * ⟪w, v⟫_ℝ))
    (h12 : ∀ᵐ x ∂μ, f x = ⟪G (e x), v⟫_ℝ)
    (h3 : ∀ᵐ x ∂μ, G (e x) = g (e x) + a • L₁ (g (r₁ x)) + b • L₂ (g (r₂ x)))
    (h4 : ∀ᵐ x ∂μ, ⟪g (e x), v⟫_ℝ = p x)
    (h5 : ∀ᵐ x ∂μ, ⟪g (r₁ x), v⟫_ℝ = p (ρ₁ x))
    (h6 : ∀ᵐ x ∂μ, ⟪g (r₂ x), v⟫_ℝ = p (ρ₂ x)) :
    ∀ᵐ x ∂μ, f x = p x + (a * s₁) * p (ρ₁ x) + (b * (s₁ * s₂)) * p (ρ₂ x) := by
  filter_upwards [h12, h3, h4, h5, h6] with x hx12 hx3 hx4 hx5 hx6
  rw [hx12, hx3, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    conj_trivial, conj_trivial, hL₁, hL₂, hx4, hx5, hx6]
  ring

private theorem halfSpaceNitscheComp_apply {d : ℕ} (hd : 0 < d) (a b : ℝ) (hab : a + b = 1)
    (htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) (euclideanUpperHalfSpaceOpens d) 2) :
    halfSpaceNitscheComp hd a b hab u =
      W1p.compAffineIsometryEquivL (p := 2) (euclideanSplitEquiv hd).toAffineIsometryEquiv htop_pre
        (nitscheExtendL a b hab (W1p.compAffineIsometryEquivL (p := 2)
          (euclideanSplitEquiv hd).symm.toAffineIsometryEquiv (halfSpaceSplit_preimage hd) u)) :=
  rfl

private theorem partialDeriv_halfSpaceNitscheComp_ae {d : ℕ} (hd : 0 < d) (a b : ℝ)
    (hab : a + b = 1)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) (euclideanUpperHalfSpaceOpens d) 2)
    (j : Fin d) :
    ∀ᵐ x ∂volume,
      w1pPartialDerivL j (halfSpaceNitscheComp hd a b hab u) x =
        (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator
          (w1pPartialDerivL j u) x +
          (a * (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then -1 else 1)) *
            (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator
              (w1pPartialDerivL j u) (halfSpaceRefl1 hd x) +
          (b * (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then -2 else 1)) *
            (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator
              (w1pPartialDerivL j u) (halfSpaceRefl2 hd x) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let e := euclideanSplitEquiv hd
  let H := euclideanUpperHalfSpaceOpens d
  have htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      e.toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  let uSplit := W1p.compAffineIsometryEquivL (p := 2) e.symm.toAffineIsometryEquiv
    (halfSpaceSplit_preimage hd) u
  let uExt := nitscheExtendL a b hab uSplit
  have hto_ind := splitGradient_ind_ae hd u j
  have h12 : ∀ᵐ x ∂volume, w1pPartialDerivL j (halfSpaceNitscheComp hd a b hab u) x =
      ⟪W1p.gradient uExt (e x), e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ :=
    (halfSpaceNitscheComp_apply hd a b hab htop_pre u).symm ▸
      w1pPartialDerivL_compSplit_ae hd htop_pre uExt j
  have h3 := e.measurePreserving.quasiMeasurePreserving.ae
    (gradient_nitscheExtendL_ae a b hab uSplit)
  have h4 : ∀ᵐ x ∂volume,
      ⟪(normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient uSplit) (e x), e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        (H : Set (EuclideanSpace ℝ (Fin d))).indicator (w1pPartialDerivL j u) x :=
    (e.measurePreserving.quasiMeasurePreserving.ae hto_ind).mono fun x hx ↦ by
      rwa [e.symm_apply_apply] at hx
  have h5 : ∀ᵐ x ∂volume,
      ⟪(normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient uSplit) (normalReflection E 0 (e x)),
          e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        (H : Set (EuclideanSpace ℝ (Fin d))).indicator
          (w1pPartialDerivL j u) (halfSpaceRefl1 hd x) :=
    (((measurePreserving_normalReflection (E := E) 0).comp
      e.measurePreserving).quasiMeasurePreserving.ae hto_ind).mono fun x hx ↦ by
      change ⟪(normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient uSplit) (normalReflection E 0 (e x)),
          e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        (H : Set (EuclideanSpace ℝ (Fin d))).indicator (w1pPartialDerivL j u)
          (e.symm (normalReflection E 0 (e x))) at hx
      rwa [← halfSpaceRefl1_apply hd] at hx
  have h6 : ∀ᵐ x ∂volume,
      ⟪(normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient uSplit) (normalDilation2 (normalReflection E 0 (e x))),
          e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        (H : Set (EuclideanSpace ℝ (Fin d))).indicator
          (w1pPartialDerivL j u) (halfSpaceRefl2 hd x) :=
    ((qmp_normalDilation2.comp ((measurePreserving_normalReflection (E := E) 0).comp
      e.measurePreserving).quasiMeasurePreserving).ae hto_ind).mono fun x hx ↦ by
      change ⟪(normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient uSplit) (normalDilation2 (normalReflection E 0 (e x))),
          e (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        (H : Set (EuclideanSpace ℝ (Fin d))).indicator (w1pPartialDerivL j u)
          (e.symm (normalDilation2 (normalReflection E 0 (e x)))) at hx
      rwa [← halfSpaceRefl2_apply hd] at hx
  have hprod : (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then (-1 : ℝ) else 1) *
      (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then (2 : ℝ) else 1) =
      if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then (-2 : ℝ) else 1 := by
    split_ifs <;> norm_num
  rw [← hprod]
  exact ae_nitsche_deriv_combine
    (L₁ := fun w ↦ normalLinearReflection E w)
    (L₂ := fun w ↦ normalLinearReflection E (normalDilation2 w))
    (fun w ↦ inner_normalLinearReflection_split hd w j)
    (fun w ↦ by
      rw [inner_normalLinearReflection_split hd _ j, inner_normalDilation2_split hd w j])
    h12 h3 h4 h5 h6

private def halfSpaceNitscheExt {d : ℕ} (hd : 0 < d)
    (v : SobolevH1Vec (euclideanUpperHalfSpaceOpens d)) :
    SobolevH1Vec (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then
      halfSpaceNitscheComp hd (-3) 4 (by norm_num) (v i)
    else
      halfSpaceNitscheComp hd 3 (-2) (by norm_num) (v i)

private def nitscheC1 {d : ℕ} (hd : 0 < d) (i j : Fin d) : ℝ :=
  (if i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then (-3 : ℝ) else 3) *
    (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then -1 else 1)

private def nitscheC2 {d : ℕ} (hd : 0 < d) (i j : Fin d) : ℝ :=
  (if i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then (4 : ℝ) else -2) *
    (if j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ then -2 else 1)

private theorem nitscheC1_symm {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    nitscheC1 hd j i = nitscheC1 hd i j := by
  dsimp only [nitscheC1]
  by_cases hi : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;>
    by_cases hj : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;> simp [hi, hj]

private theorem nitscheC2_symm {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    nitscheC2 hd j i = nitscheC2 hd i j := by
  dsimp only [nitscheC2]
  by_cases hi : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;>
    by_cases hj : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;> norm_num [hi, hj]

private theorem abs_nitscheC1_le {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    |nitscheC1 hd i j| ≤ 3 := by
  dsimp only [nitscheC1]
  by_cases hi : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;>
    by_cases hj : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;> norm_num [hi, hj]

private theorem abs_nitscheC2_le {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    |nitscheC2 hd i j| ≤ 8 := by
  dsimp only [nitscheC2]
  by_cases hi : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;>
    by_cases hj : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ <;> norm_num [hi, hj]

private theorem partialDeriv_halfSpaceNitscheExt_ae {d : ℕ} (hd : 0 < d)
    (v : SobolevH1Vec (euclideanUpperHalfSpaceOpens d)) (i j : Fin d) :
    ∀ᵐ x ∂volume, w1pPartialDerivL j (halfSpaceNitscheExt hd v i) x =
      (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator
          (w1pPartialDerivL j (v i)) x +
        nitscheC1 hd i j *
          (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator
            (w1pPartialDerivL j (v i)) (halfSpaceRefl1 hd x) +
        nitscheC2 hd i j *
          (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator
            (w1pPartialDerivL j (v i)) (halfSpaceRefl2 hd x) := by
  by_cases hi : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  · simpa only [halfSpaceNitscheExt, nitscheC1, nitscheC2, WithLp.ofLp_toLp, hi, ite_true] using
      partialDeriv_halfSpaceNitscheComp_ae hd (-3) 4 (by norm_num) (v i) j
  · simpa only [halfSpaceNitscheExt, nitscheC1, nitscheC2, WithLp.ofLp_toLp, hi, ite_false] using
      partialDeriv_halfSpaceNitscheComp_ae hd 3 (-2) (by norm_num) (v i) j

private theorem coeFn_sobolevSymmStrainL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH1Vec Ω) (i j : Fin d) :
    sobolevSymmStrainL v i j =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (1 / 2 : ℝ) * (w1pPartialDerivL j (v i) x + w1pPartialDerivL i (v j) x) := by
  have hdef := sobolevSymmStrainL_apply v i j
  have h1 := Lp.coeFn_smul (1 / 2 : ℝ) (w1pPartialDerivL j (v i) + w1pPartialDerivL i (v j))
  have h2 := Lp.coeFn_add (w1pPartialDerivL j (v i)) (w1pPartialDerivL i (v j))
  filter_upwards [hdef ▸ h1, h2] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, Pi.add_apply, smul_eq_mul]

private theorem norm_lp_restrict_le_top {d : ℕ} {H : Opens (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))))
    (F : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d)))))
    (hrestr : F =ᵐ[volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))] f) :
    ‖f‖ ≤ ‖F‖ := by
  have hF_ne_top : eLpNorm F 2 volume ≠ ⊤ := by
    rw [← eLpNorm_restrict_top]
    exact Lp.eLpNorm_ne_top F
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_restrict_top]
  refine ENNReal.toReal_mono hF_ne_top ?_
  calc eLpNorm f 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))))
      = eLpNorm F 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
        eLpNorm_congr_ae hrestr.symm
    _ ≤ eLpNorm F 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self

private theorem norm_grad_le_halfSpaceNitscheExt {d : ℕ} (hd : 0 < d)
    (v : SobolevH1Vec (euclideanUpperHalfSpaceOpens d)) :
    ‖sobolevGradL v‖ ^ 2 ≤ ‖sobolevGradL (halfSpaceNitscheExt hd v)‖ ^ 2 := by
  let H := euclideanUpperHalfSpaceOpens d
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hrestr : w1pPartialDerivL j (halfSpaceNitscheExt hd v i) =ᵐ[
      volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))] w1pPartialDerivL j (v i) := by
    filter_upwards [ae_restrict_of_ae (partialDeriv_halfSpaceNitscheExt_ae hd v i j),
      ae_restrict_mem H.isOpen.measurableSet] with x hx hxH
    have hxpos : 0 < verticalCoord x := by
      rwa [coe_euclideanUpperHalfSpaceOpens, mem_euclideanUpperHalfSpace] at hxH
    have hρ₁_not : halfSpaceRefl1 hd x ∉ (H : Set (EuclideanSpace ℝ (Fin d))) := by
      dsimp only [H]
      rw [halfSpaceRefl1_apply hd, coe_euclideanUpperHalfSpaceOpens,
        mem_euclideanUpperHalfSpace, euclideanSplitEquiv_symm_apply hd,
        verticalCoord_euclideanSplitJoin hd, normalReflection_zero_apply,
        normalLinearReflection_apply]
      change ¬ (0 < -(euclideanSplitEquiv hd x).fst)
      rw [fst_euclideanSplitEquiv hd]; linarith
    have hρ₂_not : halfSpaceRefl2 hd x ∉ (H : Set (EuclideanSpace ℝ (Fin d))) := by
      dsimp only [H]
      rw [halfSpaceRefl2_apply hd, coe_euclideanUpperHalfSpaceOpens,
        mem_euclideanUpperHalfSpace, euclideanSplitEquiv_symm_apply hd,
        verticalCoord_euclideanSplitJoin hd, normalReflection_zero_apply,
        normalLinearReflection_apply]
      change ¬ (0 < 2 * -(euclideanSplitEquiv hd x).fst)
      rw [fst_euclideanSplitEquiv hd]; linarith
    rw [hx, indicator_of_mem hxH, indicator_of_notMem hρ₁_not, indicator_of_notMem hρ₂_not]
    ring
  have hnorm_le := norm_lp_restrict_le_top (w1pPartialDerivL j (v i))
    (w1pPartialDerivL j (halfSpaceNitscheExt hd v i)) hrestr
  rw [sobolevGradL_apply, sobolevGradL_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

private theorem norm_lp_le_twelve_of_ae_refl {d : ℕ} (hd : 0 < d) {c₁ c₂ : ℝ}
    (hc₁ : |c₁| ≤ 3) (hc₂ : |c₂| ≤ 8)
    (f : Lp ℝ 2 (volume.restrict
      (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d)))))
    (F : Lp ℝ 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d)))))
    (hF : F =ᵐ[volume] fun x ↦
      (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator f x +
        c₁ * (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator f
          (halfSpaceRefl1 hd x) +
        c₂ * (euclideanUpperHalfSpaceOpens d : Set (EuclideanSpace ℝ (Fin d))).indicator f
          (halfSpaceRefl2 hd x)) :
    ‖F‖ ≤ 12 * ‖f‖ := by
  let H := euclideanUpperHalfSpaceOpens d
  let g : EuclideanSpace ℝ (Fin d) → ℝ := (H : Set (EuclideanSpace ℝ (Fin d))).indicator f
  have heLp_g : eLpNorm g 2 volume =
      eLpNorm f 2 (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d)))) :=
    eLpNorm_indicator_eq_eLpNorm_restrict H.isOpen.measurableSet.nullMeasurableSet
  have heLp_ρ₁ : eLpNorm (fun x ↦ g (halfSpaceRefl1 hd x)) 2 volume = eLpNorm g 2 volume := by
    have h := Measure.eLpNorm_comp_continuousLinearEquiv volume g (halfSpaceRefl1 hd) 2
    rw [abs_inv, abs_det_halfSpaceRefl1 hd, inv_one, ENNReal.ofReal_one, ENNReal.one_rpow,
      one_mul] at h
    exact h
  have heLp_ρ₂ :
      eLpNorm (fun x ↦ g (halfSpaceRefl2 hd x)) 2 volume ≤ eLpNorm g 2 volume := by
    have h := Measure.eLpNorm_comp_continuousLinearEquiv volume g (halfSpaceRefl2 hd) 2
    rw [abs_inv, abs_det_halfSpaceRefl2 hd] at h
    change eLpNorm (g ∘ ⇑(halfSpaceRefl2 hd)) 2 volume ≤ _
    rw [h]
    refine mul_le_of_le_one_left zero_le ?_
    refine ENNReal.rpow_le_one ?_ ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_le_one]; norm_num
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_restrict_top]
  have h12 : (12 : ℝ) * (eLpNorm f 2
        (volume.restrict (H : Set (EuclideanSpace ℝ (Fin d))))).toReal =
      (ENNReal.ofReal 12 * eLpNorm g 2 volume).toReal := by
    rw [heLp_g, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [h12]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (heLp_g ▸ Lp.eLpNorm_ne_top _)) ?_
  calc eLpNorm F 2 volume
      = eLpNorm (fun x ↦ (g x + c₁ • g (halfSpaceRefl1 hd x)) +
          c₂ • g (halfSpaceRefl2 hd x)) 2 volume :=
        eLpNorm_congr_ae (hF.mono fun x hx ↦ by simp only [g, H, smul_eq_mul]; exact hx)
    _ ≤ eLpNorm (fun x ↦ g x + c₁ • g (halfSpaceRefl1 hd x)) 2 volume +
        eLpNorm (fun x ↦ c₂ • g (halfSpaceRefl2 hd x)) 2 volume :=
        eLpNorm_add_le one_le_two
    _ ≤ (eLpNorm g 2 volume + eLpNorm (fun x ↦ c₁ • g (halfSpaceRefl1 hd x)) 2 volume) +
        eLpNorm (fun x ↦ c₂ • g (halfSpaceRefl2 hd x)) 2 volume :=
        add_le_add (eLpNorm_add_le one_le_two) le_rfl
    _ = (eLpNorm g 2 volume + ENNReal.ofReal |c₁| *
          eLpNorm (fun x ↦ g (halfSpaceRefl1 hd x)) 2 volume) +
        ENNReal.ofReal |c₂| * eLpNorm (fun x ↦ g (halfSpaceRefl2 hd x)) 2 volume := by
        rw [show (fun x ↦ c₁ • g (halfSpaceRefl1 hd x)) =
              c₁ • (fun x ↦ g (halfSpaceRefl1 hd x)) from rfl,
          show (fun x ↦ c₂ • g (halfSpaceRefl2 hd x)) =
              c₂ • (fun x ↦ g (halfSpaceRefl2 hd x)) from rfl,
          eLpNorm_const_smul, eLpNorm_const_smul,
          Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    _ ≤ (eLpNorm g 2 volume + ENNReal.ofReal 3 * eLpNorm g 2 volume) +
        ENNReal.ofReal 8 * eLpNorm g 2 volume := by
        rw [heLp_ρ₁]
        gcongr
    _ = ENNReal.ofReal 12 * eLpNorm g 2 volume := by
        rw [← one_add_mul, ← add_mul]
        congr 1
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num

private theorem ae_strain_refl_combine {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ₁ ρ₂ : α → α} {c₁ c₂ : ℝ} {F g A B a b : α → ℝ}
    (hF : ∀ᵐ x ∂μ, F x = (1 / 2 : ℝ) * (A x + B x))
    (hA : ∀ᵐ x ∂μ, A x = a x + c₁ * a (ρ₁ x) + c₂ * a (ρ₂ x))
    (hB : ∀ᵐ x ∂μ, B x = b x + c₁ * b (ρ₁ x) + c₂ * b (ρ₂ x))
    (hg0 : ∀ᵐ x ∂μ, g x = (1 / 2 : ℝ) * (a x + b x))
    (hg1 : ∀ᵐ x ∂μ, g (ρ₁ x) = (1 / 2 : ℝ) * (a (ρ₁ x) + b (ρ₁ x)))
    (hg2 : ∀ᵐ x ∂μ, g (ρ₂ x) = (1 / 2 : ℝ) * (a (ρ₂ x) + b (ρ₂ x))) :
    ∀ᵐ x ∂μ, F x = g x + c₁ * g (ρ₁ x) + c₂ * g (ρ₂ x) := by
  filter_upwards [hF, hA, hB, hg0, hg1, hg2] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  ring

private theorem norm_strain_entry_halfSpaceNitscheExt_le {d : ℕ} (hd : 0 < d)
    (v : SobolevH1Vec (euclideanUpperHalfSpaceOpens d)) (i j : Fin d) :
    ‖sobolevSymmStrainL (halfSpaceNitscheExt hd v) i j‖ ≤
      12 * ‖sobolevSymmStrainL v i j‖ := by
  let H := euclideanUpperHalfSpaceOpens d
  have hVij := partialDeriv_halfSpaceNitscheExt_ae hd v i j
  have hVji := partialDeriv_halfSpaceNitscheExt_ae hd v j i
  rw [nitscheC1_symm hd i j, nitscheC2_symm hd i j] at hVji
  have hstrain_v_ae : ∀ᵐ x ∂volume,
      (H : Set (EuclideanSpace ℝ (Fin d))).indicator (sobolevSymmStrainL v i j) x =
        (1 / 2 : ℝ) *
          ((H : Set (EuclideanSpace ℝ (Fin d))).indicator (w1pPartialDerivL j (v i)) x +
           (H : Set (EuclideanSpace ℝ (Fin d))).indicator (w1pPartialDerivL i (v j)) x) := by
    have hind :=
      (ae_eq_restrict_iff_indicator_ae_eq H.isOpen.measurableSet).1 (coeFn_sobolevSymmStrainL v i j)
    filter_upwards [hind] with x hx
    rw [hx]
    by_cases hxH : x ∈ (H : Set (EuclideanSpace ℝ (Fin d)))
    · simp [indicator_of_mem hxH]
    · simp [indicator_of_notMem hxH]
  refine norm_lp_le_twelve_of_ae_refl hd (abs_nitscheC1_le hd i j) (abs_nitscheC2_le hd i j)
    (sobolevSymmStrainL v i j) (sobolevSymmStrainL (halfSpaceNitscheExt hd v) i j) ?_
  exact ae_strain_refl_combine
    (ae_of_ae_restrict_top (coeFn_sobolevSymmStrainL (halfSpaceNitscheExt hd v) i j))
    hVij hVji hstrain_v_ae
    ((qmp_halfSpaceRefl1 hd).ae hstrain_v_ae)
    ((qmp_halfSpaceRefl2 hd).ae hstrain_v_ae)

/-- **Exact Half-Space Korn Inequality (standard Lean axioms, zero lower-order `L²` term)**:
for every `d > 0` and every `v ∈ H¹(ℝ^d_+; ℝ^d)`, `‖∇v‖² ≤ 288 ‖ε(v)‖²`. -/
theorem korn_first_inequality_halfSpace {d : ℕ} (hd : 0 < d)
    (v : SobolevH1Vec (euclideanUpperHalfSpaceOpens d)) :
    ‖sobolevGradL v‖ ^ 2 ≤ 288 * ‖sobolevSymmStrainL v‖ ^ 2 := by
  have hstrain : ‖sobolevSymmStrainL (halfSpaceNitscheExt hd v)‖ ^ 2 ≤
      144 * ‖sobolevSymmStrainL v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_strain_entry_halfSpaceNitscheExt_le hd v i j) 2
    rw [mul_pow, show (12 : ℝ) ^ 2 = 144 by norm_num] at hsq
    exact hsq
  calc ‖sobolevGradL v‖ ^ 2
      ≤ ‖sobolevGradL (halfSpaceNitscheExt hd v)‖ ^ 2 := norm_grad_le_halfSpaceNitscheExt hd v
    _ ≤ 2 * ‖sobolevSymmStrainL (halfSpaceNitscheExt hd v)‖ ^ 2 :=
        korn_first_inequality_top (halfSpaceNitscheExt hd v)
    _ ≤ 2 * (144 * ‖sobolevSymmStrainL v‖ ^ 2) := by linarith
    _ = 288 * ‖sobolevSymmStrainL v‖ ^ 2 := by ring

end HalfSpaceKorn

end NitscheHalfSpaceKorn

end TauCeti.PDE
