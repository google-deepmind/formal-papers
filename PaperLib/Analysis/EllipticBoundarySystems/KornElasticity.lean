/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import PaperLib.Analysis.EllipticBoundarySystems.KornClampedProof
import PaperLib.Analysis.EllipticBoundarySystems.KornInequalityProof
import PaperLib.Analysis.EllipticBoundarySystems.MixedLame
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Korn's Inequalities and Mixed-Boundary Navier--Lamé Linear Elasticity

Canonical Korn inequalities and variational Hooke--Lamé linear elasticity over the Euclidean vector
Sobolev spaces `TauCeti.PDE.SobolevH1Vec`, `TauCeti.PDE.SobolevH10Vec`, and
`TauCeti.PDE.MixedDirichletH1Vec`.

The file is organized with strict separation between foundations under standard Lean axioms and
megatheorem pillars:

1. **Under standard Lean axioms, restricted elastic bilinear forms, weak mixed Lamé solutions &
   Lax--Milgram
   stability**: defines `TauCeti.PDE.dirichletElasticBilin` on `H¹₀(Ω; ℝ^d)`,
   `TauCeti.PDE.clampedElasticBilin` on `H¹_{Γ_D}(Ω; ℝ^d)`, and the variational predicate
   `TauCeti.PDE.IsWeakMixedLameSolution` together with evaluation, symmetry, and nontriviality
   witness APIs.
2. **Base Case (under standard Lean axioms) 1 — Korn's First Inequality on `H¹₀(Ω; ℝ^d)`**: proves
   the exact identity
   `2 ‖ε(u)‖² = ‖∇u‖² + ‖div u‖²` on `H¹₀(Ω; ℝ^d)` by double integration by parts on `C_c^∞(Ω)` and
   density (`TauCeti.w1p0Submodule_subset_of_isClosed`), yielding `‖∇u‖² ≤ 2 ‖ε(u)‖²`, full
   `H¹₀`-coercivity of `ε` on bounded open domains via `TauCeti.PDE.poincare_sobolevH10Vec`, and
   (under standard Lean axioms) Lax--Milgram existence, uniqueness, and stability for pure-Dirichlet
   Hooke--Lamé
   elasticity.
3. **Base Case (under standard Lean axioms) 2 — Exact 1D Korn Identity**: proves `ε(u) = ∇u` and
   `‖u‖² = ‖ε(u)‖² + ‖u‖_{L²}²` unconditionally on every open set `Ω ⊆ ℝ¹`.
4. **Sharpness Counterexamples (under standard Lean axioms)**: exhibits a nonzero rigid translation
   in
   `H¹_∅(Ω; ℝ^d)` with vanishing strain and elastic energy (refuting clamped Korn without positive
   clamping measure `σ(Γ_D) > 0`), and a nonzero infinitesimal rigid rotation on `B(0, R) ⊆ ℝ^d`
   (`d ≥ 2`) with `ε(u) = 0` yet `‖∇u‖ > 0` (refuting `‖∇u‖ ≤ C ‖ε(u)‖` without clamping or the
   lower-order `L²` term).
5. **Clamped First Korn Theorem & Megatheorem Pillars**: proves
   `TauCeti.PDE.korn_first_clamped_inequality` under standard Lean axioms (clamped first Korn
   inequality on
   connected bounded Lipschitz domains with `σ(Γ_D) > 0`), and declares
   `TauCeti.PDE.korn_second_inequality` (Korn's second inequality on bounded Lipschitz domains) and
   `TauCeti.PDE.lame_mixed_boundary_regularity` (Agmon--Douglis--Nirenberg `H^{k+2}` mixed-boundary
   regularity shift for isotropic Navier--Lamé elasticity on separated `C^{k+2,γ}` domains).
6. **Elasticity Consequences & Corollaries**: deduces (under standard Lean axioms) coercivity of
   `clampedElasticBilin`,
   homogeneous and lifted inhomogeneous mixed-boundary Navier--Lamé Lax--Milgram solvability with
   uniform stability bounds, and Euclidean ball specializations, together with
   consequences (the Hooke--Lamé Gårding inequality, pure-data global
   `H^{k+2}` mixed-boundary Lamé well-posedness, and separated fluid--structure solid Lamé
   regularity).

## Main declarations

* Under standard Lean axioms, bilinear forms and weak solution predicate:
  `TauCeti.PDE.dirichletElasticBilin`,
  `TauCeti.PDE.dirichletElasticBilin_apply`, `TauCeti.PDE.dirichletElasticBilin_symm`,
  `TauCeti.PDE.clampedElasticBilin`, `TauCeti.PDE.clampedElasticBilin_apply`,
  `TauCeti.PDE.clampedElasticBilin_symm`, `TauCeti.PDE.IsWeakMixedLameSolution`,
  `TauCeti.PDE.isWeakMixedLameSolution_const_pureNeumann`,
  `TauCeti.PDE.not_isWeakMixedLameSolution_zero_const_pureNeumann`.
* Base-case (under standard Lean axioms) witnesses: `TauCeti.PDE.inner_w1pPartialDerivL_swap_w1p0`,
  `TauCeti.PDE.two_mul_norm_sobolevSymmStrainL_sq_eq_H10`,
  `TauCeti.PDE.korn_first_inequality_H10`, `TauCeti.PDE.korn_poincare_coercive_H10`,
  `TauCeti.PDE.isCoercive_dirichletElasticBilin`,
  `TauCeti.PDE.existsUnique_weakDirichletLame_H10`,
  `TauCeti.PDE.sobolevSymmStrainL_eq_sobolevGradL_oneDim`,
  `TauCeti.PDE.korn_oneDim_exact`, `TauCeti.PDE.korn_second_oneDim`.
* Sharpness counterexamples (under standard Lean axioms):
  `TauCeti.PDE.rigid_translation_zero_strain_counterexample`,
  `TauCeti.PDE.not_korn_first_pureNeumann`,
  `TauCeti.PDE.skew_rotation_zero_strain_counterexample`,
  `TauCeti.PDE.not_korn_grad_le_strain_ball`.
* Under standard Lean axioms, clamped first Korn theorem and mixed-boundary Lamé well-posedness:
  `TauCeti.PDE.korn_first_clamped_inequality`,
  `TauCeti.PDE.isCoercive_clampedElasticBilin`,
  `TauCeti.PDE.existsUnique_weakMixedLame_homogeneous`,
  `TauCeti.PDE.existsUnique_weakMixedLame_inhomogeneous`,
  `TauCeti.PDE.korn_first_clamped_inequality_ball`,
  `TauCeti.PDE.existsUnique_weakMixedLame_ball`.
* Megatheorems: `TauCeti.PDE.korn_second_inequality`,
  `TauCeti.PDE.lame_mixed_boundary_regularity`.
* Megatheorem corollaries: `TauCeti.PDE.korn_second_lame_garding_inequality`,
  `TauCeti.PDE.existsUnique_weakMixedLame_higherRegularity`,
  `TauCeti.PDE.lame_fsi_solid_regularity`.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal

namespace TauCeti.PDE

/-! ### Section 1: standard Lean axioms Restricted Elastic Forms and Lax--Milgram Stability -/

section RestrictedElasticForms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- standard Lean axioms Lax--Milgram existence, unconditional uniqueness, and uniform
stability estimate for
any coercive continuous bilinear form on a real Hilbert space. -/
private theorem laxMilgram_existsUnique_stable {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ℓ : StrongDual ℝ V,
        (∃! u : V, ∀ v : V, B u v = ℓ v) ∧
        ∀ u : V, (∀ v : V, B u v = ℓ v) → ‖u‖ ≤ C * ‖ℓ‖ := by
  obtain ⟨c, hc, hle⟩ := hB
  have hcoerc : IsCoercive B := ⟨c, hc, hle⟩
  refine ⟨c⁻¹, inv_pos.mpr hc, fun ℓ ↦ ⟨hcoerc.existsUnique_forall_eq ℓ, fun u hu ↦ ?_⟩⟩
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; positivity
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have h1 : c * ‖u‖ * ‖u‖ ≤ B u u := hle u
    have h2 : B u u ≤ ‖ℓ‖ * ‖u‖ := by
      rw [hu u]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using ℓ.le_opNorm u)
    have h3 : c * ‖u‖ ≤ ‖ℓ‖ := le_of_mul_le_mul_right (h1.trans h2) hpos
    exact (le_inv_mul_iff₀ hc).mpr h3

/-- Abstract Hilbert-space symmetric-part Frobenius identity:
`2 ∑_{i,j} ‖(1/2)(A_{ij} + A_{ji})‖² = ∑_{i,j} ‖A_{ij}‖² + ∑_{i,j} ⟪A_{ij}, A_{ji}⟫`. -/
private theorem two_mul_sum_symm_sq {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Fin d → Fin d → H) :
    2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) +
        ∑ i : Fin d, ∑ j : Fin d, ⟪A i j, A j i⟫_ℝ := by
  have hterm (i j : Fin d) :
      2 * ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖A i j‖ ^ 2 + ⟪A i j, A j i⟫_ℝ + (1 / 2 : ℝ) * ‖A j i‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real]; ring
  have h1 : 2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ((1 / 2 : ℝ) * ‖A i j‖ ^ 2 + ⟪A i j, A j i⟫_ℝ + (1 / 2 : ℝ) * ‖A j i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  have hswap : ∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 :=
    Finset.sum_comm
  rw [h1]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap]; ring

/-- Abstract Hilbert-space symmetric-part identity when cross-entries satisfy
`⟪A_{ij}, A_{ji}⟫ = ⟪A_{ii}, A_{jj}⟫`. -/
private theorem two_mul_sum_symm_sq_eq_of_swap {d : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Fin d → Fin d → H)
    (hswap : ∀ i j : Fin d, ⟪A i j, A j i⟫_ℝ = ⟪A i i, A j j⟫_ℝ) :
    2 * ∑ i : Fin d, ∑ j : Fin d, ‖(1 / 2 : ℝ) • (A i j + A j i)‖ ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2) + ‖∑ i : Fin d, A i i‖ ^ 2 := by
  rw [two_mul_sum_symm_sq, ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hswap i j

/-- Abstract inhomogeneous Lax--Milgram lifting on a closed subspace `V ≤ E` of a real Hilbert
space `E`. -/
private theorem laxMilgram_inhomogeneous_lift {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ E) [CompleteSpace V]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] H) (hJ : ∀ v : E, ‖J v‖ ≤ ‖v‖)
    (hB : IsCoercive (B.bilinearComp V.subtypeL V.subtypeL)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : H) (U_D : E) (G_N : StrongDual ℝ V),
        (∃! u : E, u - U_D ∈ V ∧ ∀ v : V, B u (v : E) = ⟪f, J (v : E)⟫_ℝ + G_N v) ∧
        ∀ u : E, u - U_D ∈ V →
          (∀ v : V, B u (v : E) = ⟪f, J (v : E)⟫_ℝ + G_N v) →
          ‖u‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N‖) := by
  obtain ⟨C₀, hC₀, hhom⟩ := laxMilgram_existsUnique_stable hB
  refine ⟨max C₀ (C₀ * ‖B‖ + 1), lt_of_lt_of_le hC₀ (le_max_left _ _), fun f U_D G_N ↦ ?_⟩
  let ℓ_f : StrongDual ℝ V := ((innerSL ℝ f).comp J).comp V.subtypeL
  let ℓ_D : StrongDual ℝ V := (B U_D).comp V.subtypeL
  let ℓ : StrongDual ℝ V := ℓ_f + G_N - ℓ_D
  have hℓ_apply (v : V) : ℓ v = ⟪f, J (v : E)⟫_ℝ + G_N v - B U_D (v : E) := by
    simp [ℓ, ℓ_f, ℓ_D]
  have hℓf_norm : ‖ℓ_f‖ ≤ ‖f‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
    calc ‖ℓ_f v‖ = |⟪f, J (v : E)⟫_ℝ| := by simp [ℓ_f, Real.norm_eq_abs]
      _ ≤ ‖f‖ * ‖J (v : E)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f‖ * ‖(v : E)‖ := mul_le_mul_of_nonneg_left (hJ _) (norm_nonneg f)
      _ = ‖f‖ * ‖v‖ := by rw [Submodule.norm_coe]
  have hℓD_norm : ‖ℓ_D‖ ≤ ‖B‖ * ‖U_D‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    calc ‖ℓ_D v‖ = ‖B U_D (v : E)‖ := by rfl
      _ ≤ ‖B U_D‖ * ‖(v : E)‖ := (B U_D).le_opNorm _
      _ ≤ ‖B‖ * ‖U_D‖ * ‖(v : E)‖ := mul_le_mul_of_nonneg_right (B.le_opNorm U_D) (norm_nonneg _)
      _ = ‖B‖ * ‖U_D‖ * ‖v‖ := by rw [Submodule.norm_coe]
  have hℓ_norm : ‖ℓ‖ ≤ ‖f‖ + ‖G_N‖ + ‖B‖ * ‖U_D‖ := by
    calc ‖ℓ‖ = ‖(ℓ_f + G_N) - ℓ_D‖ := by rfl
      _ ≤ ‖ℓ_f + G_N‖ + ‖ℓ_D‖ := norm_sub_le _ _
      _ ≤ ‖ℓ_f‖ + ‖G_N‖ + ‖ℓ_D‖ := by linarith [norm_add_le ℓ_f G_N]
      _ ≤ ‖f‖ + ‖G_N‖ + ‖B‖ * ‖U_D‖ := by linarith
  obtain ⟨⟨w, hw_eq, hw_uniq⟩, hw_bound⟩ := hhom ℓ
  have hred (u : E) (hu_mem : u - U_D ∈ V)
      (hu_eq : ∀ v : V, B u (v : E) = ⟪f, J (v : E)⟫_ℝ + G_N v) :
      ∀ v : V, (B.bilinearComp V.subtypeL V.subtypeL) ⟨u - U_D, hu_mem⟩ v = ℓ v := fun v ↦ by
    change B (u - U_D) (v : E) = ℓ v
    rw [hℓ_apply, map_sub, FunLike.coe_sub, Pi.sub_apply, hu_eq v]
  refine ⟨⟨(w : E) + U_D, ⟨by simp, fun v ↦ ?_⟩, ?_⟩, ?_⟩
  · have hwv : B (w : E) (v : E) = ⟪f, J (v : E)⟫_ℝ + G_N v - B U_D (v : E) := by
      simpa [hℓ_apply] using hw_eq v
    rw [map_add, FunLike.coe_add, Pi.add_apply]; linarith
  · rintro u' ⟨hu'_mem, hu'_eq⟩
    have hw' : (⟨u' - U_D, hu'_mem⟩ : V) = w := hw_uniq ⟨u' - U_D, hu'_mem⟩ (hred u' hu'_mem hu'_eq)
    exact eq_add_of_sub_eq (congrArg Subtype.val hw')
  · intro u hu_mem hu_eq
    have hw_le : ‖(⟨u - U_D, hu_mem⟩ : V)‖ ≤ C₀ * ‖ℓ‖ :=
      hw_bound ⟨u - U_D, hu_mem⟩ (hred u hu_mem hu_eq)
    have hsub_le : ‖u - U_D‖ ≤ C₀ * ‖ℓ‖ := by
      change ‖((⟨u - U_D, hu_mem⟩ : V) : E)‖ ≤ C₀ * ‖ℓ‖
      rwa [Submodule.norm_coe]
    have hu_le : ‖u‖ ≤ ‖u - U_D‖ + ‖U_D‖ := by
      simpa [sub_add_cancel] using norm_add_le (u - U_D) U_D
    have hC1 : C₀ ≤ max C₀ (C₀ * ‖B‖ + 1) := le_max_left _ _
    have hC2 : C₀ * ‖B‖ + 1 ≤ max C₀ (C₀ * ‖B‖ + 1) := le_max_right _ _
    nlinarith [norm_nonneg f, norm_nonneg U_D, norm_nonneg G_N, norm_nonneg B]

/-- The isotropic Hooke--Lamé bilinear form restricted to `H¹₀(Ω; ℝ^d)`. -/
def dirichletElasticBilin (μ lam : ℝ) :
    SobolevH10Vec Ω →L[ℝ] SobolevH10Vec Ω →L[ℝ] ℝ :=
  (isotropicElasticBilin (Ω := Ω) μ lam).bilinearComp sobolevH10VecInclL sobolevH10VecInclL

/-- Definitional unfolding of `dirichletElasticBilin`. -/
theorem dirichletElasticBilin_def (μ lam : ℝ) :
    dirichletElasticBilin (Ω := Ω) μ lam =
      (isotropicElasticBilin (Ω := Ω) μ lam).bilinearComp sobolevH10VecInclL sobolevH10VecInclL :=
  by rfl

@[simp]
theorem dirichletElasticBilin_apply (μ lam : ℝ) (u v : SobolevH10Vec Ω) :
    dirichletElasticBilin (Ω := Ω) μ lam u v =
      isotropicElasticBilin μ lam (sobolevH10VecInclL u) (sobolevH10VecInclL v) := by rfl

/-- The pure-Dirichlet Hooke--Lamé bilinear form is symmetric. -/
theorem dirichletElasticBilin_symm (μ lam : ℝ) (u v : SobolevH10Vec Ω) :
    dirichletElasticBilin (Ω := Ω) μ lam u v = dirichletElasticBilin (Ω := Ω) μ lam v u :=
  isotropicElasticBilin_symm μ lam (sobolevH10VecInclL u) (sobolevH10VecInclL v)

/-- The isotropic Hooke--Lamé bilinear form restricted to the mixed-Dirichlet Hilbert space
`H¹_{Γ_D}(Ω; ℝ^d)`. -/
def clampedElasticBilin (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (μ lam : ℝ) :
    MixedDirichletH1Vec hd hΩ ΓD →L[ℝ] MixedDirichletH1Vec hd hΩ ΓD →L[ℝ] ℝ :=
  (isotropicElasticBilin (Ω := Ω) μ lam).bilinearComp
    (mixedDirichletSubmodule hd hΩ ΓD).subtypeL
    (mixedDirichletSubmodule hd hΩ ΓD).subtypeL

/-- Definitional unfolding of `clampedElasticBilin`. -/
theorem clampedElasticBilin_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (μ lam : ℝ) :
    clampedElasticBilin hd hΩ ΓD μ lam =
      (isotropicElasticBilin (Ω := Ω) μ lam).bilinearComp
        (mixedDirichletSubmodule hd hΩ ΓD).subtypeL
        (mixedDirichletSubmodule hd hΩ ΓD).subtypeL := by rfl

@[simp]
theorem clampedElasticBilin_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (μ lam : ℝ)
    (u v : MixedDirichletH1Vec hd hΩ ΓD) :
    clampedElasticBilin hd hΩ ΓD μ lam u v =
      isotropicElasticBilin μ lam (u : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) := by rfl

/-- The clamped mixed-Dirichlet Hooke--Lamé bilinear form is symmetric. -/
theorem clampedElasticBilin_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (μ lam : ℝ)
    (u v : MixedDirichletH1Vec hd hΩ ΓD) :
    clampedElasticBilin hd hΩ ΓD μ lam u v = clampedElasticBilin hd hΩ ΓD μ lam v u :=
  isotropicElasticBilin_symm μ lam (u : SobolevH1Vec Ω) (v : SobolevH1Vec Ω)

/-- Weak variational solution predicate for the mixed Dirichlet/traction isotropic Navier--Lamé
elasticity boundary-value problem on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`):
`u - U_D ∈ H¹_{Γ_D}(Ω; ℝ^d)` and
`a_{μ,λ}(u, v) = ⟪f, v⟫_{L²} + G_N(v)` for every test displacement `v ∈ H¹_{Γ_D}(Ω; ℝ^d)`. -/
def IsWeakMixedLameSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (μ lam : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (U_D : SobolevH1Vec Ω)
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) : Prop :=
  u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
    ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v

/-- Definitional unfolding of `IsWeakMixedLameSolution`. -/
theorem isWeakMixedLameSolution_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (μ lam : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (U_D : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) :
    IsWeakMixedLameSolution hd hΩ ΓD μ lam f U_D G_N u =
      (u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
        ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
            ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) := by rfl

@[simp]
theorem isWeakMixedLameSolution_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (μ lam : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (U_D : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) :
    IsWeakMixedLameSolution hd hΩ ΓD μ lam f U_D G_N u ↔
      u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
        ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
            ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v := by rfl

end RestrictedElasticForms

/-! ### Section 2: Base Case (under standard Lean axioms) 1 — Korn's First Inequality on `H¹₀(Ω;
ℝ^d)` -/

section KornH10StandardAxioms

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Almost everywhere on `Ω`, the weak `j`-th partial derivative of an embedded test function
`φ ∈ C_c^∞(Ω)` agrees with the classical directional derivative `∂_{e_j} φ`. -/
private theorem w1pPartialDerivL_ofTestFunctionₗ_lineDeriv_ae (j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 φ) x =
        (∂_{EuclideanSpace.single j (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  filter_upwards [w1pPartialDerivL_apply_ae j (W1p.ofTestFunctionₗ volume Ω 2 φ),
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx1 hx2
  rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2]
  have hgrad : ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, ej⟫_ℝ =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x ej := by
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L ej)
      (toDual_gradient (f := (φ : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad, ← TestFunction.lineDerivOp_apply_eq_fderiv]

/-- Integration by parts for two smooth compactly supported test functions on `Ω` along a
direction `v`. -/
private theorem integral_lineDerivOp_mul_testFunction (α β : 𝓓(Ω, ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (∂_{v} α : 𝓓(Ω, ℝ)) x * β x = -∫ x, α x * (∂_{v} β : 𝓓(Ω, ℝ)) x := by
  have hweak := (hasWeakFDerivOn_testFunction (μ := volume) β).hasWeakLineDerivOn v
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul α
  have h1 : ∀ x, lineDeriv ℝ (α : EuclideanSpace ℝ (Fin d) → ℝ) x v • β x =
      (∂_{v} α : 𝓓(Ω, ℝ)) x * β x := fun x ↦ by
    rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
  have h2 : ∀ x, α x • innerSL ℝ (∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x) v =
      α x * (∂_{v} β : 𝓓(Ω, ℝ)) x := fun x ↦ by
    rw [smul_eq_mul, TestFunction.lineDerivOp_apply_eq_fderiv, innerSL_apply_apply]
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ↦ L v)
      (toDual_gradient (f := (β : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x))
    have hgrad : ⟪∇ (β : EuclideanSpace ℝ (Fin d) → ℝ) x, v⟫_ℝ =
        fderiv ℝ (β : EuclideanSpace ℝ (Fin d) → ℝ) x v := by
      simpa only [InnerProductSpace.toDual_apply_apply] using h
    rw [hgrad]
  simpa only [h1, h2] using hibp

/-- Swap of cross-partial `L²(Ω)` inner products for smooth compactly supported test functions. -/
private theorem inner_w1pPartialDerivL_swap_testFunction (i j : Fin d) (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 φ),
        w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
      ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ),
        w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hinner_eq (a b : Fin d) :
      ⟪w1pPartialDerivL a (W1p.ofTestFunctionₗ volume Ω 2 φ),
          w1pPartialDerivL b (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
        ∫ x, (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x *
          (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪w1pPartialDerivL a (W1p.ofTestFunctionₗ volume Ω 2 φ) x,
          w1pPartialDerivL b (W1p.ofTestFunctionₗ volume Ω 2 ψ) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓(Ω, ℝ)) x *
          (∂_{EuclideanSpace.single b (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x := by
      filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_lineDeriv_ae a φ,
        w1pPartialDerivL_ofTestFunctionₗ_lineDeriv_ae b ψ] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hnot : x ∉ tsupport (∂_{EuclideanSpace.single a (1 : ℝ)} φ : 𝓓(Ω, ℝ)) := fun hmem ↦
        hx ((∂_{EuclideanSpace.single a (1 : ℝ)} φ).tsupport_subset hmem)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hinner_eq j i, hinner_eq i j]
  calc ∫ x, (∂_{ej} φ : 𝓓(Ω, ℝ)) x * (∂_{ei} ψ : 𝓓(Ω, ℝ)) x
      = -∫ x, φ x * (∂_{ej} (∂_{ei} ψ) : 𝓓(Ω, ℝ)) x :=
        integral_lineDerivOp_mul_testFunction φ (∂_{ei} ψ) ej
    _ = -∫ x, φ x * (∂_{ei} (∂_{ej} ψ) : 𝓓(Ω, ℝ)) x := by
        rw [TestFunction.lineDerivOp_comm ψ ej ei]
    _ = ∫ x, (∂_{ei} φ : 𝓓(Ω, ℝ)) x * (∂_{ej} ψ : 𝓓(Ω, ℝ)) x :=
        (integral_lineDerivOp_mul_testFunction φ (∂_{ej} ψ) ei).symm

/-- **Under standard Lean axioms, cross-partial inner product symmetry on `W^{1,2}_0(Ω)`**: for
all
`w₁, w₂ ∈ W^{1,2}_0(Ω)` and `i, j : Fin d`, `⟪∂_j w₁, ∂_i w₂⟫_{L²} = ⟪∂_i w₁, ∂_j w₂⟫_{L²}`. -/
theorem inner_w1pPartialDerivL_swap_w1p0 (i j : Fin d) (w₁ w₂ : W1p0 volume Ω 2) :
    ⟪w1pPartialDerivL j (w₁ : W1p volume Ω 2), w1pPartialDerivL i (w₂ : W1p volume Ω 2)⟫_ℝ =
      ⟪w1pPartialDerivL i (w₁ : W1p volume Ω 2), w1pPartialDerivL j (w₂ : W1p volume Ω 2)⟫_ℝ := by
  have hstep1 (ψ : 𝓓(Ω, ℝ)) :
      ⟪w1pPartialDerivL j (w₁ : W1p volume Ω 2),
          w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
        ⟪w1pPartialDerivL i (w₁ : W1p volume Ω 2),
          w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ := by
    let s₁ : Set (W1p volume Ω 2) := {u₁ |
      ⟪w1pPartialDerivL j u₁, w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
      ⟪w1pPartialDerivL i u₁, w1pPartialDerivL j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ}
    have hs₁ : IsClosed s₁ :=
      isClosed_eq
        (Continuous.inner (w1pPartialDerivL j).continuous continuous_const)
        (Continuous.inner (w1pPartialDerivL i).continuous continuous_const)
    exact w1p0Submodule_subset_of_isClosed hs₁ (fun φ ↦
      inner_w1pPartialDerivL_swap_testFunction i j φ ψ) w₁.property
  let s₂ : Set (W1p volume Ω 2) := {u₂ |
    ⟪w1pPartialDerivL j (w₁ : W1p volume Ω 2), w1pPartialDerivL i u₂⟫_ℝ =
    ⟪w1pPartialDerivL i (w₁ : W1p volume Ω 2), w1pPartialDerivL j u₂⟫_ℝ}
  have hs₂ : IsClosed s₂ :=
    isClosed_eq
      (Continuous.inner continuous_const (w1pPartialDerivL i).continuous)
      (Continuous.inner continuous_const (w1pPartialDerivL j).continuous)
  exact w1p0Submodule_subset_of_isClosed hs₂ hstep1 w₂.property

/-- Under standard Lean axioms, strain--gradient--divergence identity for any `v ∈ H¹(Ω; ℝ^d)`
whose weak partial
derivatives satisfy the cross-partial `L²` inner product swap identity. -/
private theorem two_mul_norm_sobolevSymmStrainL_sq_eq_of_swap (v : SobolevH1Vec Ω)
    (hswap : ∀ i j : Fin d,
      ⟪w1pPartialDerivL j (v i), w1pPartialDerivL i (v j)⟫_ℝ =
        ⟪w1pPartialDerivL i (v i), w1pPartialDerivL j (v j)⟫_ℝ) :
    2 * ‖sobolevSymmStrainL v‖ ^ 2 = ‖sobolevGradL v‖ ^ 2 + ‖sobolevDivL v‖ ^ 2 := by
  have hL : ‖sobolevSymmStrainL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ‖(1 / 2 : ℝ) • (w1pPartialDerivL j (v i) + w1pPartialDerivL i (v j))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sobolevSymmStrainL_apply]
  have hR : ‖sobolevGradL v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖w1pPartialDerivL j (v i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sobolevGradL_apply]
  rw [hL, hR, sobolevDivL_apply]
  exact two_mul_sum_symm_sq_eq_of_swap (fun i j ↦ w1pPartialDerivL j (v i)) hswap

/-- **Exact `H¹₀` Korn--divergence identity (under standard Lean axioms)**: for every `u ∈ H¹₀(Ω;
ℝ^d)` on any open
set `Ω ⊆ ℝ^d`, `2 ‖ε(u)‖² = ‖∇u‖² + ‖div u‖²`. -/
theorem two_mul_norm_sobolevSymmStrainL_sq_eq_H10 (u : SobolevH10Vec Ω) :
    2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 =
      ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 + ‖sobolevDivL (sobolevH10VecInclL u)‖ ^ 2 :=
  two_mul_norm_sobolevSymmStrainL_sq_eq_of_swap (sobolevH10VecInclL u) fun i j ↦
    (congrArg₂ (inner ℝ)
        (congrArg (w1pPartialDerivL j) (sobolevH10VecInclL_apply u i))
        (congrArg (w1pPartialDerivL i) (sobolevH10VecInclL_apply u j))).trans
      ((inner_w1pPartialDerivL_swap_w1p0 i j (u i) (u j)).trans
        (congrArg₂ (inner ℝ)
          (congrArg (w1pPartialDerivL i) (sobolevH10VecInclL_apply u i).symm)
          (congrArg (w1pPartialDerivL j) (sobolevH10VecInclL_apply u j).symm)))

/-- **Base Case (under standard Lean axioms) 1 — Korn's First Inequality on `H¹₀(Ω; ℝ^d)` (exact
constant `1 / 2`)**:
for any open set `Ω ⊆ ℝ^d` and every `u ∈ H¹₀(Ω; ℝ^d)`, `‖∇u‖² ≤ 2 ‖ε(u)‖²`. -/
theorem korn_first_inequality_H10 (u : SobolevH10Vec Ω) :
    ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 ≤
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 := by
  linarith [two_mul_norm_sobolevSymmStrainL_sq_eq_H10 u,
    sq_nonneg ‖sobolevDivL (sobolevH10VecInclL u)‖]

/-- **standard Lean axioms Poincaré--Korn coercivity on `H¹₀(Ω; ℝ^d)`**: on any bounded open
set `Ω ⊆ ℝ^d`,
there exists `C > 0` such that `C ‖u‖² ≤ ‖ε(u)‖²` for every `u ∈ H¹₀(Ω; ℝ^d)`. -/
theorem korn_poincare_coercive_H10 (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH10Vec Ω,
      C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hP⟩ := poincare_sobolevH10Vec (Ω := Ω) hb
  refine ⟨C₀ / 2, by positivity, fun u ↦ ?_⟩
  linarith [hP u, korn_first_inequality_H10 u]

/-- **Under standard Lean axioms, coercivity of pure-Dirichlet Hooke--Lamé elasticity**: on any
bounded open set
`Ω ⊆ ℝ^d` with thermodynamic Lamé parameters `μ > 0` and `2 μ + d λ > 0`, `dirichletElasticBilin`
is coercive on `H¹₀(Ω; ℝ^d)`. -/
theorem isCoercive_dirichletElasticBilin (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    IsCoercive (dirichletElasticBilin (Ω := Ω) μ lam) := by
  obtain ⟨C_K, hCK, hKorn⟩ := korn_poincare_coercive_H10 (Ω := Ω) hb
  obtain ⟨hcel, hstrain⟩ := isotropicElasticBilin_strain_coercive (Ω := Ω) hμ hbulk
  refine ⟨min (2 * μ) (2 * μ + (d : ℝ) * lam) * C_K, mul_pos hcel hCK, fun u ↦ ?_⟩
  rw [dirichletElasticBilin_apply]
  calc min (2 * μ) (2 * μ + (d : ℝ) * lam) * C_K * ‖u‖ * ‖u‖
      = min (2 * μ) (2 * μ + (d : ℝ) * lam) * (C_K * ‖u‖ ^ 2) := by ring
    _ ≤ min (2 * μ) (2 * μ + (d : ℝ) * lam) * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hKorn u) hcel.le
    _ ≤ isotropicElasticBilin μ lam (sobolevH10VecInclL u) (sobolevH10VecInclL u) :=
        hstrain (sobolevH10VecInclL u)

section H10LaxMilgram

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **standard Lean axioms Lax--Milgram solvability for pure-Dirichlet Hooke--Lamé
elasticity**:
on any bounded open domain `Ω ⊆ ℝ^d` with `μ > 0` and `2 μ + d λ > 0`, there exists a uniform
stability constant `C > 0` such that every continuous linear functional `ℓ` on `H¹₀(Ω; ℝ^d)` admits
a unique weak displacement `u ∈ H¹₀(Ω; ℝ^d)` satisfying `‖u‖ ≤ C ‖ℓ‖`. -/
theorem existsUnique_weakDirichletLame_H10 (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ℓ : StrongDual ℝ (SobolevH10Vec Ω),
        (∃! u : SobolevH10Vec Ω, ∀ v : SobolevH10Vec Ω,
          isotropicElasticBilin μ lam (sobolevH10VecInclL u) (sobolevH10VecInclL v) = ℓ v) ∧
        ∀ u : SobolevH10Vec Ω,
          (∀ v : SobolevH10Vec Ω,
            isotropicElasticBilin μ lam (sobolevH10VecInclL u) (sobolevH10VecInclL v) = ℓ v) →
          ‖u‖ ≤ C * ‖ℓ‖ := by
  simpa only [dirichletElasticBilin_apply] using
    laxMilgram_existsUnique_stable (isCoercive_dirichletElasticBilin (Ω := Ω) hb hμ hbulk)

end H10LaxMilgram

end KornH10StandardAxioms

/-! ### Section 3: Base Case (under standard Lean axioms) 2 — Exact 1D Korn Identity -/

section KornOneDimStandardAxioms

/-- In dimension `d = 1`, the symmetric strain operator coincides identically with the weak
gradient on every open set `Ω ⊆ ℝ¹`. -/
theorem sobolevSymmStrainL_eq_sobolevGradL_oneDim
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u : SobolevH1Vec Ω) :
    sobolevSymmStrainL u = sobolevGradL u := by
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain rfl : j = 0 := Fin.eq_zero j
  rw [sobolevSymmStrainL_diag, sobolevGradL_apply]

/-- **Base Case (under standard Lean axioms) 2 — 1D Exact Korn Identity (`d = 1`)**: on any open set
`Ω ⊆ ℝ¹`, every
`u ∈ H¹(Ω; ℝ¹)` satisfies `‖ε(u)‖² = ‖∇u‖²` and `‖u‖² = ‖ε(u)‖² + ‖u‖_{L²}²`. -/
theorem korn_oneDim_exact {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u : SobolevH1Vec Ω) :
    ‖sobolevSymmStrainL u‖ ^ 2 = ‖sobolevGradL u‖ ^ 2 ∧
      ‖u‖ ^ 2 = ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2 := by
  have heq : sobolevSymmStrainL u = sobolevGradL u := sobolevSymmStrainL_eq_sobolevGradL_oneDim u
  refine ⟨congrArg (fun x ↦ ‖x‖ ^ 2) heq, ?_⟩
  rw [heq, add_comm]
  exact norm_sobolevH1Vec_sq_eq u

/-- **standard Lean axioms 1D Korn's Second Inequality**: on every open set `Ω ⊆ ℝ¹` (even
unbounded),
Korn's second inequality holds unconditionally with exact constant `C = 1`. -/
theorem korn_second_oneDim {Ω : Opens (EuclideanSpace ℝ (Fin 1))} :
    ∀ u : SobolevH1Vec Ω,
      (1 : ℝ) * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2 := fun u ↦ by
  rw [one_mul, (korn_oneDim_exact u).2]

end KornOneDimStandardAxioms

/-! ### Section 4: Sharpness Counterexamples (under standard Lean axioms) -/

section KornSharpnessStandardAxioms

/-- **Sharpness (under standard Lean axioms) Counterexample 1 — Rigid Translation Kernel (`Γ_D =
∅`)**: on every
nonempty bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), there exists a nonzero constant rigid
translation `u ∈ H¹_∅(Ω; ℝ^d)` with vanishing symmetric strain and vanishing elastic pairing
against every `v ∈ H¹(Ω; ℝ^d)`, demonstrating that positive Dirichlet clamping `σ(Γ_D) > 0` is
necessary for clamped Korn coercivity and pure-Neumann uniqueness. -/
theorem rigid_translation_zero_strain_counterexample {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ u : MixedDirichletH1Vec hd hΩ ∅,
      u ≠ 0 ∧
      sobolevSymmStrainL (u : SobolevH1Vec Ω) = 0 ∧
      ∀ μ lam : ℝ, ∀ v : SobolevH1Vec Ω,
        isotropicElasticBilin μ lam (u : SobolevH1Vec Ω) v = 0 := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h0
    simp [e₀] at hcoord
  let u₀ : SobolevH1Vec Ω := constW1pVec hfin e₀
  have hmem : u₀ ∈ mixedDirichletSubmodule hd hΩ ∅ := by
    rw [mixedDirichletSubmodule_pureNeumann_eq_top hd hΩ]; trivial
  refine ⟨⟨u₀, hmem⟩, ?_, sobolevSymmStrainL_constW1pVec hfin e₀,
    fun μ lam v ↦ isotropicElasticBilin_constW1pVec_left hfin μ lam e₀ v⟩
  intro h0
  exact constW1pVec_ne_zero hfin hne he₀ (congrArg Subtype.val h0)

/-- **Refutation of clamped Korn without positive Dirichlet clamping**: on any nonempty bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), no positive constant `C > 0` satisfies
`C ‖u‖² ≤ ‖ε(u)‖²` on `H¹_∅(Ω; ℝ^d)`. -/
theorem not_korn_first_pureNeumann {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : MixedDirichletH1Vec hd hΩ ∅,
      C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2 := by
  rintro ⟨C, hC, hK⟩
  obtain ⟨u, hu_ne, hstrain, _⟩ := rigid_translation_zero_strain_counterexample hd hΩ hne
  have hle := hK u
  rw [hstrain, norm_zero, zero_pow two_ne_zero] at hle
  have hpos : 0 < C * ‖u‖ ^ 2 := mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
  linarith

/-- **Under standard Lean axioms, positive witness for `IsWeakMixedLameSolution`**: on every
nonempty bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`) with pure-Neumann clamping (`Γ_D = ∅`), any constant rigid translation
`u` solves the homogeneous weak mixed Lamé system with zero data. -/
theorem isWeakMixedLameSolution_const_pureNeumann {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (μ lam : ℝ) :
    ∃ u : SobolevH1Vec Ω, u ≠ 0 ∧ IsWeakMixedLameSolution hd hΩ ∅ μ lam 0 0 0 u := by
  obtain ⟨u, hu_ne, _, hbilin⟩ := rigid_translation_zero_strain_counterexample hd hΩ hne
  refine ⟨u, fun h0 ↦ hu_ne (Subtype.ext h0), ?_, fun v ↦ ?_⟩
  · rw [mixedDirichletSubmodule_pureNeumann_eq_top hd hΩ]; trivial
  · rw [hbilin μ lam (v : SobolevH1Vec Ω), inner_zero_left, zero_apply, add_zero]

/-- **Under standard Lean axioms, negative witness for `IsWeakMixedLameSolution`**: on every
nonempty bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`) with pure-Neumann clamping (`Γ_D = ∅`), `u = 0` fails to solve the weak
mixed Lamé problem for a nonzero constant body force. -/
theorem not_isWeakMixedLameSolution_zero_const_pureNeumann {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (μ lam : ℝ) :
    ∃ f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ¬ IsWeakMixedLameSolution hd hΩ ∅ μ lam f 0 0 0 := by
  obtain ⟨u, hu_ne, _, _⟩ := rigid_translation_zero_strain_counterexample hd hΩ hne
  refine ⟨sobolevH1VecValueL (u : SobolevH1Vec Ω), fun hsol ↦ ?_⟩
  have hzero : ⟪sobolevH1VecValueL (u : SobolevH1Vec Ω),
      sobolevH1VecValueL (u : SobolevH1Vec Ω)⟫_ℝ = 0 := by
    have hv := hsol.2 u
    have hL : isotropicElasticBilin μ lam (0 : SobolevH1Vec Ω) (u : SobolevH1Vec Ω) = 0 := by
      rw [map_zero, zero_apply]
    have hG : (0 : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ∅)) u = 0 := zero_apply u
    rw [hL, hG, add_zero] at hv
    exact hv.symm
  have hval0 : sobolevH1VecValueL (u : SobolevH1Vec Ω) = 0 := inner_self_eq_zero.mp hzero
  have hu0 : (u : SobolevH1Vec Ω) = 0 := PiLp.ext fun i ↦ W1p.ext_value <| by
    have hi : sobolevH1VecValueL (u : SobolevH1Vec Ω) i = 0 :=
      (congrArg (fun x : PiLp 2 _ ↦ x i) hval0).trans (PiLp.zero_apply _ i)
    rw [sobolevH1VecValueL_apply] at hi
    rw [hi, PiLp.zero_apply, ← W1p.valueL_apply, map_zero]
  exact hu_ne (Subtype.ext hu0)

/-- Helper: weak partial derivative of a coordinate linear function in `W^{1,2}(Ω)` equals the
Kronecker delta almost everywhere on `Ω`. -/
private theorem w1pPartialDerivL_of_gradient_single_ae {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {w : W1p volume Ω 2} {k : Fin d}
    (hg : W1p.gradient w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ EuclideanSpace.single k (1 : ℝ)) (j : Fin d) :
    w1pPartialDerivL j w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ if k = j then (1 : ℝ) else 0 := by
  filter_upwards [w1pPartialDerivL_apply_ae j w, hg] with x hx1 hx2
  rw [hx1, hx2, EuclideanSpace.inner_single_right]
  simp only [EuclideanSpace.single, one_mul, RCLike.conj_to_real]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Ne.symm hkj]

/-- **Sharpness (under standard Lean axioms) Counterexample 2 — Infinitesimal Rigid Rotation (`d ≥
2`)**: on the open
ball `B(0, R) ⊆ ℝ^d` (`2 ≤ d`, `0 < R`), the skew-symmetric linear displacement field
`u(x) = (-x₁, x₀, 0, ..., 0)` defines a nonzero `u ∈ H¹(B(0, R); ℝ^d)` with `ε(u) = 0` yet
`0 < ‖∇u‖`, refuting `‖∇u‖ ≤ C ‖ε(u)‖` without boundary clamping or the `L²` term. -/
theorem skew_rotation_zero_strain_counterexample {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
    ∃ u : SobolevH1Vec Ω,
      u ≠ 0 ∧ sobolevSymmStrainL u = 0 ∧ 0 < ‖sobolevGradL u‖ := by
  intro Ω
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hdual (k : Fin d) :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (EuclideanSpace.proj (𝕜 := ℝ) k) = EuclideanSpace.single k (1 : ℝ) := by
    refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  obtain ⟨x0, _, hx0g⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
      isBounded_ball (EuclideanSpace.proj (𝕜 := ℝ) i0)
  obtain ⟨x1, _, hx1g⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω) (p := 2)
      isBounded_ball (EuclideanSpace.proj (𝕜 := ℝ) i1)
  rw [hdual i0] at hx0g
  rw [hdual i1] at hx1g
  let u : SobolevH1Vec Ω :=
    WithLp.toLp 2 (fun k : Fin d ↦ if k = i0 then -x1 else if k = i1 then x0 else 0)
  have hpartial (i j : Fin d) :
      w1pPartialDerivL j (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun _ ↦ if i = i0 then -(if i1 = j then (1 : ℝ) else 0)
          else if i = i1 then (if i0 = j then (1 : ℝ) else 0) else 0 := by
    by_cases hi0 : i = i0
    · subst hi0
      have hu : u i0 = -x1 := by simp [u]
      rw [hu, map_neg]
      filter_upwards [Lp.coeFn_neg (w1pPartialDerivL j x1),
        w1pPartialDerivL_of_gradient_single_ae hx1g j] with x hx1 hx2
      simp only [↓reduceIte]; rw [hx1, Pi.neg_apply, hx2]
    · by_cases hi1 : i = i1
      · subst hi1
        have hu : u i1 = x0 := by simp [u, Ne.symm h01]
        rw [hu]
        filter_upwards [w1pPartialDerivL_of_gradient_single_ae hx0g j] with x hx
        simp only [Ne.symm h01, ↓reduceIte]; exact hx
      · have hu : u i = 0 := by simp [u, hi0, hi1]
        rw [hu, map_zero]
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
          with x hx
        simp only [hi0, hi1, ↓reduceIte]; rw [hx, Pi.zero_apply]
  have hstrain : sobolevSymmStrainL u = 0 := by
    refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    rw [sobolevSymmStrainL_apply]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j)),
      Lp.coeFn_add (w1pPartialDerivL j (u i)) (w1pPartialDerivL i (u j)),
      hpartial i j, hpartial j i] with x hsmul hadd hij hji
    rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hij, hji, smul_eq_mul]
    have hsum0 :
        (if i = i0 then -(if i1 = j then (1 : ℝ) else 0)
          else if i = i1 then (if i0 = j then (1 : ℝ) else 0) else 0) +
        (if j = i0 then -(if i1 = i then (1 : ℝ) else 0)
          else if j = i1 then (if i0 = i then (1 : ℝ) else 0) else 0) = 0 := by
      by_cases hi0 : i = i0
      · subst hi0
        by_cases hj1 : j = i1
        · subst hj1; simp [Ne.symm h01]
        · by_cases hj0 : j = i0
          · subst hj0; simp [Ne.symm h01]
          · simp [hj0, hj1, Ne.symm hj1]
      · by_cases hi1 : i = i1
        · subst hi1
          by_cases hj0 : j = i0
          · subst hj0; simp [Ne.symm h01]
          · by_cases hj1 : j = i1
            · subst hj1; simp [h01, Ne.symm h01]
            · simp [hi0, hj0, hj1, Ne.symm hj0]
        · by_cases hj0 : j = i0
          · subst hj0; simp [hi0, hi1, Ne.symm hi1]
          · by_cases hj1 : j = i1
            · subst hj1; simp [hi0, hi1, Ne.symm hi0, Ne.symm h01]
            · simp [hi0, hi1, hj0, hj1]
    rw [hsum0, mul_zero]; rfl
  have hgrad_pos : 0 < ‖sobolevGradL u‖ := by
    have hentry_sq : ‖w1pPartialDerivL i0 (u i1)‖ ^ 2 =
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae : (fun x ↦ ‖w1pPartialDerivL i0 (u i1) x‖ ^ 2) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hpartial i1 i0] with x hx
        rw [hx]; simp [Ne.symm h01]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      rfl
    have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) hR).ne'
        measure_ball_lt_top.ne
    have hsq_pos : 0 < ‖sobolevGradL u‖ ^ 2 := by
      have h1 : ‖w1pPartialDerivL i0 (u i1)‖ ^ 2 ≤ ‖sobolevGradL u i1‖ ^ 2 := by
        rw [← sobolevGradL_apply u i1 i0, PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖sobolevGradL u i1 j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0)
      have h2 : ‖sobolevGradL u i1‖ ^ 2 ≤ ‖sobolevGradL u‖ ^ 2 := by
        conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖sobolevGradL u i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i1)
      linarith
    by_contra hle
    push Not at hle
    have h0 : ‖sobolevGradL u‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hsq_pos
    exact lt_irrefl 0 hsq_pos
  refine ⟨u, fun hu0 ↦ ?_, hstrain, hgrad_pos⟩
  rw [hu0, map_zero, norm_zero] at hgrad_pos
  exact lt_irrefl 0 hgrad_pos

/-- **Refutation of unclamped `‖∇u‖ ≤ C ‖ε(u)‖` in dimensions `d ≥ 2`**: on every open ball
`B(0, R) ⊆ ℝ^d` (`2 ≤ d`, `0 < R`), no constant `C : ℝ` controls `‖∇u‖` by `C ‖ε(u)‖` on all of
`H¹(B(0, R); ℝ^d)`. -/
theorem not_korn_grad_le_strain_ball {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
    ¬ ∃ C : ℝ, ∀ u : SobolevH1Vec Ω, ‖sobolevGradL u‖ ≤ C * ‖sobolevSymmStrainL u‖ := by
  intro Ω
  rintro ⟨C, hC⟩
  obtain ⟨u, _, hstrain, hgrad_pos⟩ := skew_rotation_zero_strain_counterexample hd hR
  have hle := hC u
  rw [hstrain, norm_zero, mul_zero] at hle
  linarith

end KornSharpnessStandardAxioms

/-! ### Section 5: Canonical Korn Inequality Megatheorem Pillars -/

section KornMegatheorems

/-- **Korn's Second Inequality on Bounded Lipschitz Domains** (Korn 1909; Friedrichs 1947;
Nitsche 1981; Duvaut--Lions 1976, Ch. 3, Theorem 3.3; Ciarlet 1988, Theorem 6.3-3):
on every bounded Lipschitz domain `Ω ⊆ ℝ^d` (`d > 0`), there exists `C > 0` depending only on `Ω`
such that every `u ∈ H¹(Ω; ℝ^d)` satisfies
`C ‖u‖_{H¹}² ≤ ‖ε(u)‖_{L²}² + ‖u‖_{L²}²`. -/
theorem korn_second_inequality {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevH1Vec Ω,
      C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2 :=
  korn_second_inequality_proof hd hΩ

/-- **Clamped First Korn Inequality on Connected Bounded Lipschitz Domains** (Korn 1909;
Friedrichs 1947; Duvaut--Lions 1976, Ch. 3, Theorem 3.3; Ciarlet 1988, Theorem 6.3-4):
on every connected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`d > 0`) and measurable boundary subset
`Γ_D ⊆ ∂Ω` of positive surface measure `σ_∂(Γ_D) > 0`, there exists `C > 0` depending only on
`Ω` and `Γ_D` such that every `u ∈ H¹_{Γ_D}(Ω; ℝ^d)` satisfies
`C ‖u‖_{H¹}² ≤ ‖ε(u)‖_{L²}²`. -/
theorem korn_first_clamped_inequality {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : MixedDirichletH1Vec hd hΩ ΓD,
      C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2 := by
  exact korn_first_clamped_inequality_proof hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos

/-- **Agmon--Douglis--Nirenberg Mixed-Boundary Navier--Lamé Regularity Megatheorem**
(Agmon--Douglis--Nirenberg 1964; Fichera 1972; Ciarlet 1988, Theorem 6.3-6; Valent 1988;
Maz'ya--Rossmann 2010): on every connected bounded `C^{k+2,γ}` domain `Ω ⊆ ℝ^d`
(`d ≥ 2`, `0 < γ ≤ 1`) with separated boundary partition `(Γ_D, Γ_N)` and thermodynamic Lamé
moduli `μ > 0`, `2 μ + d λ > 0`, every weak mixed Lamé solution `u ∈ H¹(Ω; ℝ^d)` with data
`(f, U_D, G_N_lift) ∈ H^k × H^{k+2} × H^{k+1}` lifts to `U ∈ H^{k+2}(Ω; ℝ^d)` obeying a uniform
Agmon--Douglis--Nirenberg shift estimate `‖U‖ ≤ C (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖)`. -/
theorem lame_mixed_boundary_regularity {d k : ℕ} {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω k) (U_D : SobolevHkVec Ω (k + 2))
        (G_N_lift : SobolevHkVec Ω (k + 1))
        (G_N : StrongDual ℝ (MixedDirichletH1Vec
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓD))
        (u : SobolevH1Vec Ω),
        (∀ v : MixedDirichletH1Vec
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓD,
          G_N v = ⟪vecPartialBoundaryTraceL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
              hP.isBoundedLipschitzDomain ΓN
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
            vecPartialBoundaryTraceL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
              hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
        IsWeakMixedLameSolution
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓD μ lam
          (sobolevHkVecCastLEL (Nat.zero_le k) f)
          (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D)
          G_N u →
        ∃ U : SobolevHkVec Ω (k + 2),
          sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u ∧
          ‖U‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖) := by
  let _ := hconn
  let _ := hγ₀
  let _ := hγ₁
  obtain ⟨C, hC, hreg⟩ := lame_mixed_boundary_regularity_proof hP hμ hbulk
  refine ⟨C, hC, fun f U_D G_N_lift G_N u hGN hsol ↦ ?_⟩
  rcases (isWeakMixedLameSolution_iff ..).mp hsol with ⟨hdir, hpde⟩
  exact hreg f U_D G_N_lift G_N u hGN hdir hpde

end KornMegatheorems

/-! ### Section 6: Mixed-Boundary Navier--Lamé Elasticity Corollaries -/

section KornElasticityCorollaries

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Hooke--Lamé Gårding Inequality on Bounded Lipschitz Domains**: for every bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`) and thermodynamic Lamé moduli `μ > 0`, `2 μ + d λ > 0`, there exist
`c₁ > 0` and `c₂ ≥ 0` such that
`c₁ ‖u‖_{H¹}² ≤ a_{μ,λ}(u, u) + c₂ ‖u‖_{L²}²` for all `u ∈ H¹(Ω; ℝ^d)`. -/
theorem korn_second_lame_garding_inequality (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 ≤ c₂ ∧
      ∀ u : SobolevH1Vec Ω,
        c₁ * ‖u‖ ^ 2 ≤ isotropicElasticBilin μ lam u u + c₂ * ‖sobolevH1VecValueL u‖ ^ 2 := by
  obtain ⟨C_K, hCK, hKorn⟩ := korn_second_inequality hd hΩ
  obtain ⟨hcel, hstrain⟩ := isotropicElasticBilin_strain_coercive (Ω := Ω) hμ hbulk
  let c_el : ℝ := min (2 * μ) (2 * μ + (d : ℝ) * lam)
  refine ⟨c_el * C_K, c_el, mul_pos hcel hCK, hcel.le, fun u ↦ ?_⟩
  have h1 : c_el * C_K * ‖u‖ ^ 2 ≤
      c_el * ‖sobolevSymmStrainL u‖ ^ 2 + c_el * ‖sobolevH1VecValueL u‖ ^ 2 := by
    calc c_el * C_K * ‖u‖ ^ 2
        = c_el * (C_K * ‖u‖ ^ 2) := by ring
      _ ≤ c_el * (‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hKorn u) hcel.le
      _ = c_el * ‖sobolevSymmStrainL u‖ ^ 2 + c_el * ‖sobolevH1VecValueL u‖ ^ 2 := by ring
  linarith [hstrain u]

/-- **Coercivity of the clamped isotropic Hooke--Lamé bilinear form**: on every connected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with measurable clamping set `Γ_D ⊆ ∂Ω` of positive surface
measure and thermodynamic Lamé moduli `μ > 0`, `2 μ + d λ > 0`, `clampedElasticBilin` is coercive
on `H¹_{Γ_D}(Ω; ℝ^d)`. -/
theorem isCoercive_clampedElasticBilin (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    IsCoercive (clampedElasticBilin hd hΩ ΓD μ lam) := by
  obtain ⟨C_K, hCK, hKorn⟩ :=
    korn_first_clamped_inequality hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  obtain ⟨hcel, hstrain⟩ := isotropicElasticBilin_strain_coercive (Ω := Ω) hμ hbulk
  refine ⟨min (2 * μ) (2 * μ + (d : ℝ) * lam) * C_K, mul_pos hcel hCK, fun u ↦ ?_⟩
  rw [clampedElasticBilin_apply]
  calc min (2 * μ) (2 * μ + (d : ℝ) * lam) * C_K * ‖u‖ * ‖u‖
      = min (2 * μ) (2 * μ + (d : ℝ) * lam) * (C_K * ‖u‖ ^ 2) := by ring
    _ ≤ min (2 * μ) (2 * μ + (d : ℝ) * lam) * ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hKorn u) hcel.le
    _ ≤ isotropicElasticBilin μ lam (u : SobolevH1Vec Ω) (u : SobolevH1Vec Ω) :=
        hstrain (u : SobolevH1Vec Ω)

/-- **Homogeneous Mixed-Boundary Navier--Lamé Lax--Milgram Solvability**: on any connected bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with measurable clamping set `Γ_D ⊆ ∂Ω` of positive surface
measure and thermodynamic Lamé moduli `μ > 0`, `2 μ + d λ > 0`, there exists a uniform stability
constant `C > 0` such that every `ℓ ∈ (H¹_{Γ_D}(Ω; ℝ^d))*` admits a unique weak displacement
`u ∈ H¹_{Γ_D}(Ω; ℝ^d)` satisfying `a_{μ,λ}(u, v) = ℓ(v)` for all `v` and `‖u‖ ≤ C ‖ℓ‖`. -/
theorem existsUnique_weakMixedLame_homogeneous (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD),
        (∃! u : MixedDirichletH1Vec hd hΩ ΓD, ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          clampedElasticBilin hd hΩ ΓD μ lam u v = ℓ v) ∧
        ∀ u : MixedDirichletH1Vec hd hΩ ΓD,
          (∀ v : MixedDirichletH1Vec hd hΩ ΓD,
            clampedElasticBilin hd hΩ ΓD μ lam u v = ℓ v) →
          ‖u‖ ≤ C * ‖ℓ‖ :=
  laxMilgram_existsUnique_stable
    (isCoercive_clampedElasticBilin hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hμ hbulk)

/-- **Inhomogeneous Mixed-Boundary Navier--Lamé Solvability with Lifting**: under the clamped Korn
hypotheses and thermodynamic Lamé moduli `μ > 0`, `2 μ + d λ > 0`, there exists `C > 0` depending
only on `Ω, Γ_D, μ, λ` such that for every body force `f ∈ L²(Ω; ℝ^d)`, Dirichlet lift
`U_D ∈ H¹(Ω; ℝ^d)`, and Neumann traction functional `G_N ∈ (H¹_{Γ_D}(Ω; ℝ^d))*`, there exists a
unique `u ∈ H¹(Ω; ℝ^d)` with `u - U_D ∈ H¹_{Γ_D}(Ω; ℝ^d)` and
`a_{μ,λ}(u, v) = ⟪f, v⟫_{L²} + G_N(v)` for all `v ∈ H¹_{Γ_D}(Ω; ℝ^d)`, obeying
`‖u‖ ≤ C (‖f‖ + ‖U_D‖ + ‖G_N‖)`. -/
theorem existsUnique_weakMixedLame_inhomogeneous (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
        (U_D : SobolevH1Vec Ω)
        (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)),
        (∃! u : SobolevH1Vec Ω,
          u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
          ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
            isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
              ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) ∧
        ∀ u : SobolevH1Vec Ω,
          u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD →
          (∀ v : MixedDirichletH1Vec hd hΩ ΓD,
            isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
              ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) →
          ‖u‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N‖) :=
  laxMilgram_inhomogeneous_lift (V := mixedDirichletSubmodule hd hΩ ΓD)
    (B := isotropicElasticBilin (Ω := Ω) μ lam) (J := sobolevH1VecValueL)
    norm_sobolevH1VecValueL_le
    (by
      simpa only [clampedElasticBilin_def] using
        isCoercive_clampedElasticBilin hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hμ hbulk)

/-- **Clamped First Korn Inequality on Euclidean Balls**: specialization of
`korn_first_clamped_inequality` to open balls `B(x₀, R) ⊆ ℝ^d` (`2 ≤ d`, `0 < R`) with measurable
clamping set `Γ_D ⊆ S(x₀, R)` of positive `(d - 1)`-dimensional surface measure. -/
theorem korn_first_clamped_inequality_ball {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ sphere x₀ R)
    (hΓD_pos : 0 < euclideanSurfaceMeasure (ball x₀ R) ΓD) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ R, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball hd le_rfl le_rfl zero_le_one hR x₀).isBoundedLipschitzDomain
    ∃ C : ℝ, 0 < C ∧ ∀ u : MixedDirichletH1Vec (by omega) hLip ΓD,
      C * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (u : SobolevH1Vec Ω)‖ ^ 2 := by
  intro Ω hLip
  have hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (convex_ball x₀ R).isConnected ⟨x₀, mem_ball_self hR⟩
  have hsub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa [Ω, frontier_ball x₀ hR.ne'] using hΓD_sub
  exact korn_first_clamped_inequality (by omega) hLip hconn hΓD_meas hsub hΓD_pos

/-- **Mixed-Boundary Navier--Lamé Solvability on Euclidean Balls**: specialization of
`existsUnique_weakMixedLame_homogeneous` to open balls `B(x₀, R) ⊆ ℝ^d` (`2 ≤ d`, `0 < R`). -/
theorem existsUnique_weakMixedLame_ball {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ sphere x₀ R)
    (hΓD_pos : 0 < euclideanSurfaceMeasure (ball x₀ R) ΓD)
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ R, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball hd le_rfl le_rfl zero_le_one hR x₀).isBoundedLipschitzDomain
    ∃ C : ℝ, 0 < C ∧
      ∀ ℓ : StrongDual ℝ (MixedDirichletH1Vec (by omega) hLip ΓD),
        (∃! u : MixedDirichletH1Vec (by omega) hLip ΓD,
          ∀ v : MixedDirichletH1Vec (by omega) hLip ΓD,
            clampedElasticBilin (by omega) hLip ΓD μ lam u v = ℓ v) ∧
        ∀ u : MixedDirichletH1Vec (by omega) hLip ΓD,
          (∀ v : MixedDirichletH1Vec (by omega) hLip ΓD,
            clampedElasticBilin (by omega) hLip ΓD μ lam u v = ℓ v) →
          ‖u‖ ≤ C * ‖ℓ‖ := by
  intro Ω hLip
  have hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (convex_ball x₀ R).isConnected ⟨x₀, mem_ball_self hR⟩
  have hsub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    simpa [Ω, frontier_ball x₀ hR.ne'] using hΓD_sub
  exact existsUnique_weakMixedLame_homogeneous (by omega) hLip hconn hΓD_meas hsub hΓD_pos
    hμ hbulk

/-- Pure-algebraic combination of weak Lax--Milgram stability with an `H^{k+2}` shift estimate. -/
private theorem lame_higherReg_combine_abstract
    {E F0 Fk Uk Gk BN : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F0]
    [SeminormedAddCommGroup Fk] [SeminormedAddCommGroup Uk] [SeminormedAddCommGroup Gk]
    [NormedAddCommGroup BN] [InnerProductSpace ℝ BN]
    {W : Submodule ℝ E}
    (τN : E →L[ℝ] BN)
    (castF : Fk → F0) (hcastF : ∀ f, ‖castF f‖ ≤ ‖f‖)
    (castU : Uk → E) (hcastU : ∀ u, ‖castU u‖ ≤ ‖u‖)
    (castG : Gk → E) (hcastG : ∀ g, ‖castG g‖ ≤ ‖g‖)
    {C_w C_r : ℝ} (hCw : 0 < C_w) (hCr : 0 < C_r)
    (Sol : F0 → E → StrongDual ℝ W → E → Prop)
    (hweak : ∀ (f : F0) (U_D : E) (G_N : StrongDual ℝ W),
      (∃! u : E, Sol f U_D G_N u) ∧
      ∀ u : E, Sol f U_D G_N u → ‖u‖ ≤ C_w * (‖f‖ + ‖U_D‖ + ‖G_N‖))
    (hreg : ∀ (f : Fk) (U_D : Uk) (G_N_lift : Gk) (G_N : StrongDual ℝ W) (u : E),
      (∀ v : W, G_N v = ⟪τN (castG G_N_lift), τN (v : E)⟫_ℝ) →
      Sol (castF f) (castU U_D) G_N u →
      ∃ U : Uk, castU U = u ∧ ‖U‖ ≤ C_r * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Fk) (U_D : Uk) (G_N_lift : Gk),
        let G_N : StrongDual ℝ W :=
          ((innerSL ℝ (τN (castG G_N_lift))).comp τN).comp W.subtypeL
        ∃! u : E, Sol (castF f) (castU U_D) G_N u ∧
          ∃ U : Uk, castU U = u ∧ ‖U‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖) := by
  let M : ℝ := max 1 (‖τN‖ ^ 2)
  have h1_le_M : 1 ≤ M := le_max_left _ _
  have hτ_le_M : ‖τN‖ ^ 2 ≤ M := le_max_right _ _
  refine ⟨C_r * (1 + C_w * M), by positivity, fun f U_D G_N_lift ↦ ?_⟩
  intro G_N
  have hGN_eq : ∀ v : W, G_N v = ⟪τN (castG G_N_lift), τN (v : E)⟫_ℝ := fun _ ↦ rfl
  obtain ⟨⟨u, hu_sol, hu_uniq⟩, hu_stab⟩ := hweak (castF f) (castU U_D) G_N
  obtain ⟨U, hU_eq, hU_bound⟩ := hreg f U_D G_N_lift G_N u hGN_eq hu_sol
  have hGN_norm : ‖G_N‖ ≤ ‖τN‖ ^ 2 * ‖G_N_lift‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    calc ‖G_N v‖
        = |⟪τN (castG G_N_lift), τN (v : E)⟫_ℝ| := by rw [Real.norm_eq_abs, hGN_eq v]
      _ ≤ ‖τN (castG G_N_lift)‖ * ‖τN (v : E)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖τN‖ * ‖castG G_N_lift‖) * (‖τN‖ * ‖(v : E)‖) :=
          mul_le_mul (τN.le_opNorm _) (τN.le_opNorm _) (norm_nonneg _) (by positivity)
      _ ≤ (‖τN‖ * ‖G_N_lift‖) * (‖τN‖ * ‖v‖) := by
          rw [Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcastG G_N_lift) (norm_nonneg _)) (by positivity)
      _ = ‖τN‖ ^ 2 * ‖G_N_lift‖ * ‖v‖ := by ring
  have hsum : ‖castF f‖ + ‖castU U_D‖ + ‖G_N‖ ≤ M * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖) := by
    have hf : ‖castF f‖ ≤ M * ‖f‖ :=
      (hcastF f).trans (by nlinarith [norm_nonneg f])
    have huD : ‖castU U_D‖ ≤ M * ‖U_D‖ :=
      (hcastU U_D).trans (by nlinarith [norm_nonneg U_D])
    have hgN : ‖G_N‖ ≤ M * ‖G_N_lift‖ :=
      hGN_norm.trans (mul_le_mul_of_nonneg_right hτ_le_M (norm_nonneg _))
    linarith
  have hu_le : ‖u‖ ≤ C_w * (M * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖)) :=
    (hu_stab u hu_sol).trans (mul_le_mul_of_nonneg_left hsum hCw.le)
  have hU_pure : ‖U‖ ≤ C_r * (1 + C_w * M) * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖) :=
    calc ‖U‖
        ≤ C_r * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖) := hU_bound
      _ ≤ C_r * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + C_w * (M * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hu_le) hCr.le
      _ = C_r * (1 + C_w * M) * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖) := by ring
  exact ⟨u, ⟨hu_sol, ⟨U, hU_eq, hU_pure⟩⟩, fun u' hu' ↦ hu_uniq u' hu'.1⟩

/-- **Global Mixed-Boundary Navier--Lamé `H^{k+2}` Well-Posedness with Pure-Data Estimate**:
combining `existsUnique_weakMixedLame_inhomogeneous` (clamped Korn + Lax--Milgram) with
`lame_mixed_boundary_regularity` yields unique weak solutions lifting to `H^{k+2}(Ω; ℝ^d)` with
a pure-data estimate `‖U‖ ≤ C (‖f‖ + ‖U_D‖ + ‖G_N_lift‖)` eliminating the lower-order `‖u‖`
term. -/
theorem existsUnique_weakMixedLame_higherRegularity {k : ℕ} {γ μ lam : ℝ}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    let hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      hP.isBoundedLipschitzDomain
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω k) (U_D : SobolevHkVec Ω (k + 2))
        (G_N_lift : SobolevHkVec Ω (k + 1)),
        let τN := vecPartialBoundaryTraceL (Ω := Ω) hd hLip ΓN
        let G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD) :=
          ((innerSL ℝ (τN (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift))).comp
            τN).comp (mixedDirichletSubmodule hd hLip ΓD).subtypeL
        ∃! u : SobolevH1Vec Ω,
          IsWeakMixedLameSolution hd hLip ΓD μ lam
            (sobolevHkVecCastLEL (Nat.zero_le k) f)
            (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D)
            G_N u ∧
          ∃ U : SobolevHkVec Ω (k + 2),
            sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u ∧
            ‖U‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖) := by
  intro hd hLip
  rcases isSeparatedBoundaryPartition_iff.mp hP with ⟨_, hΓD_cl, _, hcover, _⟩
  have hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← hcover]; exact subset_union_left
  obtain ⟨C_w, hCw, hweak⟩ := existsUnique_weakMixedLame_inhomogeneous hd hLip hconn
    hΓD_cl.measurableSet hΓD_sub hΓD_pos hμ hbulk
  obtain ⟨C_r, hCr, hreg⟩ := lame_mixed_boundary_regularity hP hconn hγ₀ hγ₁ hμ hbulk
  exact lame_higherReg_combine_abstract (W := mixedDirichletSubmodule hd hLip ΓD)
    (vecPartialBoundaryTraceL (Ω := Ω) hd hLip ΓN)
    (fun f ↦ sobolevHkVecCastLEL (Nat.zero_le k) f)
    (fun f ↦ norm_sobolevHkVecCastLEL_le (Nat.zero_le k) f)
    (fun U ↦ sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U)
    (fun U ↦ norm_sobolevHkVecCastLEL_le (show 1 ≤ k + 2 by omega) U)
    (fun G ↦ sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G)
    (fun G ↦ norm_sobolevHkVecCastLEL_le (show 1 ≤ k + 1 by omega) G)
    hCw hCr (IsWeakMixedLameSolution hd hLip ΓD μ lam)
    (fun f U_D G_N ↦ ⟨(hweak f U_D G_N).1, fun u hu ↦ (hweak f U_D G_N).2 u hu.1 hu.2⟩)
    hreg

/-- **Separated Fluid--Structure Solid Lamé `H^{k+2}` Regularity**: specializing
`lame_mixed_boundary_regularity` to the solid subdomain `S` yields uniform `H^{k+2}(S; ℝ^d)` shift
regularity with Dirichlet boundary `Γ_2` and traction/interface boundary `∂S \ Γ_2`. -/
theorem lame_fsi_solid_regularity {k : ℕ} {γ μ lam : ℝ} {S : Opens (EuclideanSpace ℝ (Fin d))}
    {Ω F Γout Γ2 ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hFSI : IsSeparatedFluidStructureDomain (k + 2) γ Ω F (S : Set (EuclideanSpace ℝ (Fin d)))
      Γout Γ2 ΓD)
    (hconnS : IsConnected (S : Set (EuclideanSpace ℝ (Fin d))))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    let Γ_sN : Set (EuclideanSpace ℝ (Fin d)) :=
      frontier (S : Set (EuclideanSpace ℝ (Fin d))) \ Γ2
    let hd : 0 < d :=
      Nat.lt_of_lt_of_le Nat.zero_lt_two hFSI.isBoundedCkHolderDomain_solid.two_le_dim
    let hLip : IsBoundedLipschitzDomain (S : Set (EuclideanSpace ℝ (Fin d))) :=
      hFSI.isBoundedCkHolderDomain_solid.isBoundedLipschitzDomain
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec S k) (U_D : SobolevHkVec S (k + 2))
        (G_N_lift : SobolevHkVec S (k + 1))
        (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip Γ2))
        (u : SobolevH1Vec S),
        (∀ v : MixedDirichletH1Vec hd hLip Γ2,
          G_N v = ⟪vecPartialBoundaryTraceL hd hLip Γ_sN
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
            vecPartialBoundaryTraceL hd hLip Γ_sN (v : SobolevH1Vec S)⟫_ℝ) →
        IsWeakMixedLameSolution hd hLip Γ2 μ lam
          (sobolevHkVecCastLEL (Nat.zero_le k) f)
          (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D)
          G_N u →
        ∃ U : SobolevHkVec S (k + 2),
          sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u ∧
          ‖U‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖) :=
  lame_mixed_boundary_regularity hFSI.isSeparatedBoundaryPartition_solid hconnS hγ₀ hγ₁ hμ hbulk

end KornElasticityCorollaries

end TauCeti.PDE
