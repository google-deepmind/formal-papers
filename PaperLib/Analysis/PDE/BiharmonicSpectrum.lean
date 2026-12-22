module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.Spectral.VariationalInertia
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Second-Order Sobolev Biharmonic Forms, Variational Eigenvalues, and Provenzano's Conjecture

This module develops domain-agnostic second-order Sobolev infrastructure on
`TauCeti.Wkp volume Ω 2 2` ($W^{2,2}(\Omega)$) and its closed zero-boundary subspace
`TauCeti.wkp0Submodule volume Ω 2 2` ($W^{2,2}_0(\Omega)$) for the fourth-order biharmonic operator
$\Delta^2$ on open subsets $\Omega \subseteq \mathbb{R}^d$:

* **Weak second partial derivatives and biharmonic forms**: coordinate Hessian entry functionals
  `hessianEntryCLM`, weak second partial derivative operators `partialDeriv2L` and `partialDeriv2`,
  distributional Schwarz symmetry `partialDeriv2_comm`, the symmetric Hessian bilinear form
  `biharmonicBilin` and quadratic form `biharmonicForm`, and the strictly positive definite
  $L^2(\Omega)$ mass form `biharmonicL2Bilin`.
* **Coordinate-Hessian Hilbert structures**: complete real Hilbert spaces `H2Hilbert Ω` and
  `H20Hilbert Ω` equipped with the Frobenius-Hessian inner product, together with explicit
  two-sided norm bounds (`1` and `√(1 + d²)`) and the continuous linear equivalence `toWkpCLE` to
  `TauCeti.Wkp volume Ω 2 2`.
* **Global $C^2(\mathbb{R}^d)$ Sobolev embedding on bounded open domains**: canonical embedding
  `ofContDiff` identifying weak second partial derivatives and weak Hessian traces almost everywhere
  with classical second partial derivatives and the classical Laplacian.
* **Variational Courant–Fischer biharmonic eigenvalues and benchmark modes**: $0$-indexed Dirichlet
  and Neumann variational eigenvalue sequences `dirichletBiharmonicEigenvalue` and
  `neumannBiharmonicEigenvalue`, non-negativity, finite-dimensional Rayleigh comparison bounds,
  ground-state Neumann vanishing `neumannBiharmonicEigenvalue_zero_eq_zero`, and the strictly
  positive quadratic test-mode benchmark `biharmonicForm_quadRadialMode_pos`.
* **Provenzano's conjecture**: canonical open-conjecture predicate
  `ProvenzanoBiharmonicConjecture` comparing Neumann and Dirichlet biharmonic eigenvalues on
  bounded connected Lipschitz domains in dimensions $d \ge 2$ (Provenzano, *Proc. Amer. Math. Soc.*
  **147** (2019), 4813–4821), together with `_def`/`_iff` unfolding lemmas and the conditional
  specialization theorem `neumannBiharmonicEigenvalue_add_dim_succ_le_of_provenzano`.

## Main declarations

* Weak second partials & forms: `TauCeti.PDE.Biharmonic.hessianEntryCLM`,
  `TauCeti.PDE.Biharmonic.partialDeriv2L`, `TauCeti.PDE.Biharmonic.partialDeriv2`,
  `TauCeti.PDE.Biharmonic.partialDeriv2_comm`, `TauCeti.PDE.Biharmonic.biharmonicBilin`,
  `TauCeti.PDE.Biharmonic.biharmonicForm`, `TauCeti.PDE.Biharmonic.biharmonicForm_add`,
  `TauCeti.PDE.Biharmonic.biharmonicL2Bilin`,
  `TauCeti.PDE.Biharmonic.biharmonicL2Bilin_isPosDefOn_top`.
* Hilbert structures: `TauCeti.PDE.Biharmonic.H2Hilbert`,
  `TauCeti.PDE.Biharmonic.H2Hilbert.toWkpLinearEquiv`,
  `TauCeti.PDE.Biharmonic.H2Hilbert.toWkpCLE`, `TauCeti.PDE.Biharmonic.h20Submodule`,
  `TauCeti.PDE.Biharmonic.H20Hilbert`.
* Classical $C^2(\mathbb{R}^d)$ embedding:
  `TauCeti.PDE.Biharmonic.inner_iteratedGradientChain_one_eq_partialDeriv`,
  `TauCeti.PDE.Biharmonic.exists_ofContDiff`, `TauCeti.PDE.Biharmonic.existsUnique_ofContDiff`,
  `TauCeti.PDE.Biharmonic.ofContDiff`, `TauCeti.PDE.Biharmonic.eq_ofContDiff_of_value_ae`,
  `TauCeti.PDE.Biharmonic.value_ofContDiff_ae`,
  `TauCeti.PDE.Biharmonic.iteratedGradient_ofContDiff_ae`,
  `TauCeti.PDE.Biharmonic.partialDeriv2_ofContDiff_ae`,
  `TauCeti.PDE.Biharmonic.trace_iteratedGradient_ofContDiff_ae`,
  `TauCeti.PDE.Biharmonic.trace_iteratedGradient_ofContDiff_ae_laplacian`.
* Variational eigenvalues & benchmarks:
  `TauCeti.PDE.Biharmonic.dirichletBiharmonicEigenvalue`,
  `TauCeti.PDE.Biharmonic.neumannBiharmonicEigenvalue`,
  `TauCeti.PDE.Biharmonic.dirichletBiharmonicEigenvalue_nonneg`,
  `TauCeti.PDE.Biharmonic.neumannBiharmonicEigenvalue_nonneg`,
  `TauCeti.PDE.Biharmonic.neumannBiharmonicEigenvalue_le_of_finrank`,
  `TauCeti.PDE.Biharmonic.dirichletBiharmonicEigenvalue_le_of_finrank`,
  `TauCeti.PDE.Biharmonic.constMode`, `TauCeti.PDE.Biharmonic.constMode_ne_zero`,
  `TauCeti.PDE.Biharmonic.biharmonicForm_constMode`,
  `TauCeti.PDE.Biharmonic.neumannBiharmonicEigenvalue_zero_eq_zero`,
  `TauCeti.PDE.Biharmonic.quadRadialFun`, `TauCeti.PDE.Biharmonic.quadRadialMode`,
  `TauCeti.PDE.Biharmonic.biharmonicForm_quadRadialMode`,
  `TauCeti.PDE.Biharmonic.biharmonicForm_quadRadialMode_pos`.
* Provenzano's conjecture: `TauCeti.PDE.Biharmonic.ProvenzanoBiharmonicConjecture`,
  `TauCeti.PDE.Biharmonic.provenzanoBiharmonicConjecture_def`,
  `TauCeti.PDE.Biharmonic.provenzanoBiharmonicConjecture_iff`,
  `TauCeti.PDE.Biharmonic.neumannBiharmonicEigenvalue_add_dim_succ_le_of_provenzano`.

## References

* Vladimir Lotoreichik, *Improved inequalities between Dirichlet and Neumann eigenvalues of the
  biharmonic operator*, arXiv:2305.18075 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE.Biharmonic

open Bornology Filter InnerProductSpace Laplacian MeasureTheory PaperLib.Analysis.PDE Set
  TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### Weak Second Partial Derivatives $\partial_{ij} u \in L^2(\Omega)$ -/

section PartialDeriv2

variable {d : ℕ}

/-- Coordinate matrix entry `T ↦ ⟪T e_i, e_j⟫_ℝ` of a continuous linear endomorphism of
`EuclideanSpace ℝ (Fin d)`. -/
def hessianEntryCLM (i j : Fin d) :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i (1 : ℝ)))

theorem hessianEntryCLM_def (i j : Fin d) :
    hessianEntryCLM i j =
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace.single i (1 : ℝ))) := rfl

@[simp, grind =]
theorem hessianEntryCLM_apply (i j : Fin d)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    hessianEntryCLM i j T =
      ⟪T (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  simp only [hessianEntryCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, real_inner_comm]

private theorem norm_hessianEntryCLM_apply_le (i j : Fin d)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖hessianEntryCLM i j T‖ ≤ ‖T‖ := by
  rw [hessianEntryCLM_apply]
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have h2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  calc
    ‖⟪T (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ‖
      ≤ ‖T (EuclideanSpace.single i (1 : ℝ))‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) * ‖EuclideanSpace.single j (1 : ℝ)‖ := by
        gcongr; exact T.le_opNorm _
    _ = ‖T‖ := by rw [h1, h2]; ring

/-- Continuous linear map extracting the weak second partial derivative
`∂_i ∂_j u ∈ L²(Ω)` from `u ∈ W^{2,2}(Ω)`. -/
def partialDeriv2L (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    Wkp volume Ω 2 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((hessianEntryCLM i j).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
    (Wkp.iteratedGradientL 1)

theorem partialDeriv2L_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    partialDeriv2L Ω i j =
      ((hessianEntryCLM i j).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
        (Wkp.iteratedGradientL 1) := rfl

/-- The weak second partial derivative `∂_i ∂_j u ∈ L²(Ω)` of `u ∈ W^{2,2}(Ω)`. -/
def partialDeriv2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u : Wkp volume Ω 2 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  partialDeriv2L Ω i j u

theorem partialDeriv2_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u : Wkp volume Ω 2 2) :
    partialDeriv2 Ω i j u = partialDeriv2L Ω i j u := rfl

-- `TauCeti.Wkp` is `@[reducible]`, so `DFunLike`/algebraic LHS heads over `Wkp` fail `simpNF`.
@[grind =]
theorem partialDeriv2L_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u : Wkp volume Ω 2 2) :
    partialDeriv2L Ω i j u = partialDeriv2 Ω i j u := rfl

/-- Almost everywhere on `Ω`, `partialDeriv2 Ω i j u` equals the `(i, j)` matrix entry of the
weak Hessian `Wkp.iteratedGradient 1 u`. -/
theorem partialDeriv2_ae_eq (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u : Wkp volume Ω 2 2) :
    (partialDeriv2 Ω i j u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  have h := (hessianEntryCLM i j).coeFn_compLpL (Wkp.iteratedGradient 1 u)
  filter_upwards [h] with x hx
  rw [partialDeriv2_def, partialDeriv2L_def, ContinuousLinearMap.comp_apply,
    Wkp.iteratedGradientL_apply]
  simpa only [hessianEntryCLM_apply] using hx

@[simp, grind =]
theorem partialDeriv2_zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    partialDeriv2 Ω i j 0 = 0 :=
  map_zero (partialDeriv2L Ω i j)

/-- Linearity of `partialDeriv2` over addition. -/
@[grind =]
theorem partialDeriv2_add (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u v : Wkp volume Ω 2 2) :
    partialDeriv2 Ω i j (u + v) = partialDeriv2 Ω i j u + partialDeriv2 Ω i j v :=
  map_add (partialDeriv2L Ω i j) u v

/-- Compatibility of `partialDeriv2` with negation. -/
@[grind =]
theorem partialDeriv2_neg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u : Wkp volume Ω 2 2) :
    partialDeriv2 Ω i j (-u) = -partialDeriv2 Ω i j u :=
  map_neg (partialDeriv2L Ω i j) u

/-- Linearity of `partialDeriv2` over subtraction. -/
@[grind =]
theorem partialDeriv2_sub (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u v : Wkp volume Ω 2 2) :
    partialDeriv2 Ω i j (u - v) = partialDeriv2 Ω i j u - partialDeriv2 Ω i j v :=
  map_sub (partialDeriv2L Ω i j) u v

/-- Linearity of `partialDeriv2` over real scalar multiplication. -/
@[grind =]
theorem partialDeriv2_smul (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (c : ℝ) (u : Wkp volume Ω 2 2) :
    partialDeriv2 Ω i j (c • u) = c • partialDeriv2 Ω i j u :=
  map_smul (partialDeriv2L Ω i j) c u

/-- Symmetry of weak second partial derivatives: `∂_i ∂_j u = ∂_j ∂_i u` in `L²(Ω)`. -/
theorem partialDeriv2_comm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d)
    (u : Wkp volume Ω 2 2) :
    partialDeriv2 Ω i j u = partialDeriv2 Ω j i u := by
  apply Lp.ext
  filter_upwards [partialDeriv2_ae_eq Ω i j u, partialDeriv2_ae_eq Ω j i u,
    Wkp.inner_iteratedGradient_one_apply_ae_eq u
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))] with x hij hji hsymm
  exact hij.trans (hsymm.trans hji.symm)

end PartialDeriv2

/-! ### Biharmonic Bilinear and Quadratic Forms -/

section BiharmonicForms

variable {d : ℕ}

/-- The biharmonic Hessian bilinear form
`b(u, v) = ∑_{i,j} ⟪∂_{ij} u, ∂_{ij} v⟫_{L²(Ω)}` on `W^{2,2}(Ω)`. -/
def biharmonicBilin (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    LinearMap.BilinForm ℝ (Wkp volume Ω 2 2) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ i : Fin d, ∑ j : Fin d, ⟪partialDeriv2 Ω i j u, partialDeriv2 Ω i j v⟫_ℝ)
    (fun u₁ u₂ v ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv2_add, inner_add_left])
    (fun c u v ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv2_smul, inner_smul_left, RCLike.conj_to_real])
    (fun u v₁ v₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv2_add, inner_add_right])
    (fun c u v ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv2_smul, inner_smul_right])

theorem biharmonicBilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : Wkp volume Ω 2 2) :
    biharmonicBilin Ω u v =
      ∑ i : Fin d, ∑ j : Fin d, ⟪partialDeriv2 Ω i j u, partialDeriv2 Ω i j v⟫_ℝ := rfl

@[grind =]
theorem biharmonicBilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : Wkp volume Ω 2 2) :
    biharmonicBilin Ω u v =
      ∑ i : Fin d, ∑ j : Fin d, ⟪partialDeriv2 Ω i j u, partialDeriv2 Ω i j v⟫_ℝ := rfl

/-- Symmetry of the biharmonic bilinear form on `W^{2,2}(Ω)`. -/
theorem biharmonicBilin_symm (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (biharmonicBilin Ω).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [biharmonicBilin_apply, biharmonicBilin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _

/-- Symmetry in explicit argument form: `biharmonicBilin Ω u v = biharmonicBilin Ω v u`. -/
theorem biharmonicBilin_comm (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : Wkp volume Ω 2 2) :
    biharmonicBilin Ω u v = biharmonicBilin Ω v u :=
  (biharmonicBilin_symm Ω).eq u v

/-- The biharmonic quadratic form `h[u] = ∑_{i,j} ‖∂_{ij} u‖²_{L²(Ω)}` on `W^{2,2}(Ω)`. -/
def biharmonicForm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : Wkp volume Ω 2 2) : ℝ :=
  biharmonicBilin Ω u u

theorem biharmonicForm_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : Wkp volume Ω 2 2) :
    biharmonicForm Ω u = biharmonicBilin Ω u u := rfl

/-- Expression of the biharmonic quadratic form as the sum of squared `L²(Ω)` norms of weak second
partial derivatives. -/
theorem biharmonicForm_eq_sum_norm_sq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : Wkp volume Ω 2 2) :
    biharmonicForm Ω u = ∑ i : Fin d, ∑ j : Fin d, ‖partialDeriv2 Ω i j u‖ ^ 2 := by
  rw [biharmonicForm_def, biharmonicBilin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    real_inner_self_eq_norm_sq _

/-- Non-negativity of the biharmonic quadratic form. -/
theorem biharmonicForm_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : Wkp volume Ω 2 2) :
    0 ≤ biharmonicForm Ω u := by
  rw [biharmonicForm_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem biharmonicForm_zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    biharmonicForm Ω 0 = 0 := by
  simp [biharmonicForm_def]

/-- Quadratic homogeneity of `biharmonicForm` under real scalar multiplication. -/
@[grind =]
theorem biharmonicForm_smul (Ω : Opens (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (u : Wkp volume Ω 2 2) :
    biharmonicForm Ω (c • u) = c ^ 2 * biharmonicForm Ω u := by
  simp only [biharmonicForm_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Quadratic polarization expansion of the biharmonic form on a sum `u + v`. -/
theorem biharmonicForm_add (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : Wkp volume Ω 2 2) :
    biharmonicForm Ω (u + v) =
      biharmonicForm Ω u + 2 * biharmonicBilin Ω u v + biharmonicForm Ω v := by
  simp only [biharmonicForm_def, map_add, LinearMap.add_apply, biharmonicBilin_comm Ω v u]
  ring

/-- The `L²(Ω)` inner-product mass bilinear form on `W^{2,2}(Ω)`. -/
def biharmonicL2Bilin (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    LinearMap.BilinForm ℝ (Wkp volume Ω 2 2) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ⟪Wkp.value 2 u, Wkp.value 2 v⟫_ℝ)
    (fun u₁ u₂ v ↦ by rw [Wkp.value_add, inner_add_left])
    (fun c u v ↦ by rw [Wkp.value_smul, inner_smul_left, RCLike.conj_to_real, smul_eq_mul])
    (fun u v₁ v₂ ↦ by rw [Wkp.value_add, inner_add_right])
    (fun c u v ↦ by rw [Wkp.value_smul, inner_smul_right, smul_eq_mul])

theorem biharmonicL2Bilin_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : Wkp volume Ω 2 2) :
    biharmonicL2Bilin Ω u v = ⟪Wkp.value 2 u, Wkp.value 2 v⟫_ℝ := rfl

@[grind =]
theorem biharmonicL2Bilin_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : Wkp volume Ω 2 2) :
    biharmonicL2Bilin Ω u v = ⟪Wkp.value 2 u, Wkp.value 2 v⟫_ℝ := rfl

/-- Diagonal evaluation of the `L²(Ω)` mass bilinear form as a squared `L²(Ω)` norm. -/
@[grind =]
theorem biharmonicL2Bilin_self (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : Wkp volume Ω 2 2) :
    biharmonicL2Bilin Ω u u = ‖Wkp.value 2 u‖ ^ 2 := by
  rw [biharmonicL2Bilin_apply, real_inner_self_eq_norm_sq]

/-- Symmetry of the `L²(Ω)` mass bilinear form on `W^{2,2}(Ω)`. -/
theorem biharmonicL2Bilin_symm (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (biharmonicL2Bilin Ω).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [biharmonicL2Bilin_apply, biharmonicL2Bilin_apply, real_inner_comm]

/-- The `L²(Ω)` mass bilinear form is strictly positive definite on all of `W^{2,2}(Ω)`. -/
theorem biharmonicL2Bilin_isPosDefOn_top (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (biharmonicL2Bilin Ω).IsPosDefOn ⊤ := by
  intro u _ hu
  rw [biharmonicL2Bilin_self]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun hval ↦ hu ?_)
  apply Wkp.ext 2
  simpa only [← Wkp.valueL_apply, map_zero] using hval

end BiharmonicForms

/-! ### Complete Coordinate-Hessian Hilbert Structures `H2Hilbert` and `H20Hilbert` -/

section HilbertStructure

variable {d : ℕ}

/-- Wrapper around `Wkp volume Ω 2 2` equipped with the coordinate-Hessian Hilbert inner product
`⟪u, v⟫ = ⟪u, v⟫_{L²} + ⟪∇u, ∇v⟫_{L²} + ∑_{i,j} ⟪∂_{ij} u, ∂_{ij} v⟫_{L²}`. -/
@[ext]
structure H2Hilbert (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type where
  /-- Underlying element of `Wkp volume Ω 2 2`. -/
  toWkp : Wkp volume Ω 2 2

namespace H2Hilbert

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Canonical map from `Wkp volume Ω 2 2` into `H2Hilbert Ω`. -/
def ofWkp (u : Wkp volume Ω 2 2) : H2Hilbert Ω := ⟨u⟩

theorem ofWkp_def (u : Wkp volume Ω 2 2) : ofWkp u = ⟨u⟩ := rfl

@[simp, grind =]
theorem toWkp_ofWkp (u : Wkp volume Ω 2 2) : (ofWkp u).toWkp = u := rfl

@[simp, grind =]
theorem ofWkp_toWkp (u : H2Hilbert Ω) : ofWkp u.toWkp = u := rfl

/-- Injectivity of the underlying Sobolev projection `H2Hilbert.toWkp`. -/
theorem toWkp_injective : Function.Injective (toWkp (Ω := Ω)) :=
  fun _ _ h ↦ H2Hilbert.ext h

/-- Zero element of `H2Hilbert Ω`. -/
instance instZero : Zero (H2Hilbert Ω) := ⟨⟨0⟩⟩

/-- Pointwise addition on `H2Hilbert Ω`. -/
instance instAdd : Add (H2Hilbert Ω) := ⟨fun u v ↦ ⟨u.toWkp + v.toWkp⟩⟩

/-- Negation on `H2Hilbert Ω`. -/
instance instNeg : Neg (H2Hilbert Ω) := ⟨fun u ↦ ⟨-u.toWkp⟩⟩

/-- Subtraction on `H2Hilbert Ω`. -/
instance instSub : Sub (H2Hilbert Ω) := ⟨fun u v ↦ ⟨u.toWkp - v.toWkp⟩⟩

/-- Natural-number scalar multiplication on `H2Hilbert Ω`. -/
instance instSMulNat : SMul ℕ (H2Hilbert Ω) := ⟨fun n u ↦ ⟨n • u.toWkp⟩⟩

/-- Integer scalar multiplication on `H2Hilbert Ω`. -/
instance instSMulInt : SMul ℤ (H2Hilbert Ω) := ⟨fun n u ↦ ⟨n • u.toWkp⟩⟩

/-- Real scalar multiplication on `H2Hilbert Ω`. -/
instance instSMulReal : SMul ℝ (H2Hilbert Ω) := ⟨fun c u ↦ ⟨c • u.toWkp⟩⟩

@[simp, grind =]
theorem toWkp_zero : (0 : H2Hilbert Ω).toWkp = 0 := rfl

@[simp, grind =]
theorem toWkp_add (u v : H2Hilbert Ω) : (u + v).toWkp = u.toWkp + v.toWkp := rfl

@[simp, grind =]
theorem toWkp_neg (u : H2Hilbert Ω) : (-u).toWkp = -u.toWkp := rfl

@[simp, grind =]
theorem toWkp_sub (u v : H2Hilbert Ω) : (u - v).toWkp = u.toWkp - v.toWkp := rfl

@[simp, grind =]
theorem toWkp_smul (c : ℝ) (u : H2Hilbert Ω) : (c • u).toWkp = c • u.toWkp := rfl

/-- Additive commutative group structure on `H2Hilbert Ω` inherited from `Wkp volume Ω 2 2`. -/
instance instAddCommGroup : AddCommGroup (H2Hilbert Ω) :=
  fast_instance% toWkp_injective.addCommGroup _ toWkp_zero toWkp_add toWkp_neg toWkp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `H2Hilbert Ω` inherited from `Wkp volume Ω 2 2`. -/
instance instModuleReal : Module ℝ (H2Hilbert Ω) :=
  fast_instance% toWkp_injective.module ℝ
    { toFun := toWkp, map_zero' := toWkp_zero, map_add' := toWkp_add } toWkp_smul

private theorem wkp_firstOrder_add (u v : Wkp volume Ω 2 2) :
    Wkp.firstOrder 1 (u + v) = Wkp.firstOrder 1 u + Wkp.firstOrder 1 v := by
  rw [← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, map_add]

private theorem wkp_firstOrder_smul (r : ℝ) (u : Wkp volume Ω 2 2) :
    Wkp.firstOrder 1 (r • u) = r • Wkp.firstOrder 1 u := by
  rw [← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply, map_smul]

private theorem w1p_gradient_smul (r : ℝ) (u : W1p volume Ω 2) :
    W1p.gradient (r • u) = r • W1p.gradient u :=
  map_smul W1p.gradient r u

private theorem grad_lowerOrder_add (u v : Wkp volume Ω 2 2) :
    W1p.gradient (Wkp.lowerOrder 1 (u + v)) =
      W1p.gradient (Wkp.lowerOrder 1 u) + W1p.gradient (Wkp.lowerOrder 1 v) := by
  rw [← Wkp.firstOrder_one (u + v), ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v,
    wkp_firstOrder_add, map_add]

private theorem grad_lowerOrder_smul (r : ℝ) (u : Wkp volume Ω 2 2) :
    W1p.gradient (Wkp.lowerOrder 1 (r • u)) = r • W1p.gradient (Wkp.lowerOrder 1 u) := by
  rw [← Wkp.firstOrder_one (r • u), ← Wkp.firstOrder_one u,
    wkp_firstOrder_smul, w1p_gradient_smul]

/-- The Hilbert inner-product core on `H2Hilbert Ω`. -/
abbrev innerCore (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace.Core ℝ (H2Hilbert Ω) where
  inner u v :=
    ⟪Wkp.value 2 u.toWkp, Wkp.value 2 v.toWkp⟫_ℝ +
      ⟪W1p.gradient (Wkp.lowerOrder 1 u.toWkp), W1p.gradient (Wkp.lowerOrder 1 v.toWkp)⟫_ℝ +
      biharmonicBilin Ω u.toWkp v.toWkp
  conj_inner_symm u v := by
    rw [conj_trivial, real_inner_comm (Wkp.value 2 v.toWkp),
      real_inner_comm (W1p.gradient (Wkp.lowerOrder 1 v.toWkp)),
      biharmonicBilin_comm Ω v.toWkp u.toWkp]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
      (biharmonicForm_nonneg Ω u.toWkp)
  definite u hu := by
    have hv0 : ⟪Wkp.value 2 u.toWkp, Wkp.value 2 u.toWkp⟫_ℝ = 0 :=
      ((add_eq_zero_iff_of_nonneg real_inner_self_nonneg real_inner_self_nonneg).mp
        ((add_eq_zero_iff_of_nonneg
          (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
          (biharmonicForm_nonneg Ω u.toWkp)).mp hu).1).1
    have hval : Wkp.value 2 u.toWkp = 0 := inner_self_eq_zero.mp hv0
    apply H2Hilbert.ext
    rw [toWkp_zero]
    apply Wkp.ext 2
    rw [hval, ← Wkp.valueL_apply, map_zero]
  add_left u v w := by
    rw [toWkp_add, Wkp.value_add, grad_lowerOrder_add, map_add, LinearMap.add_apply,
      inner_add_left, inner_add_left]
    ring
  smul_left u v r := by
    rw [toWkp_smul, Wkp.value_smul, grad_lowerOrder_smul, map_smul, LinearMap.smul_apply,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring

/-- Normed additive commutative group structure on `H2Hilbert Ω` induced by `innerCore`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (H2Hilbert Ω) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore Ω)

/-- Real inner product space structure on `H2Hilbert Ω`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (H2Hilbert Ω) :=
  fast_instance% InnerProductSpace.ofCore (innerCore Ω).toCore

/-- Explicit formula for the inner product on `H2Hilbert Ω`. -/
theorem inner_def (u v : H2Hilbert Ω) :
    ⟪u, v⟫_ℝ =
      ⟪Wkp.value 2 u.toWkp, Wkp.value 2 v.toWkp⟫_ℝ +
        ⟪W1p.gradient (Wkp.lowerOrder 1 u.toWkp),
          W1p.gradient (Wkp.lowerOrder 1 v.toWkp)⟫_ℝ +
        biharmonicBilin Ω u.toWkp v.toWkp := rfl

/-- Squared norm decomposition on `H2Hilbert Ω`:
`‖u‖² = ‖u‖²_{L²} + ‖∇u‖²_{L²} + ∑_{i,j} ‖∂_{ij} u‖²_{L²}`. -/
theorem norm_sq_eq (u : H2Hilbert Ω) :
    ‖u‖ ^ 2 =
      ‖Wkp.value 2 u.toWkp‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp)‖ ^ 2 +
        biharmonicForm Ω u.toWkp := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, biharmonicForm_def]

private theorem opNorm_sq_le_sum_hessianEntry_sq
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖T‖ ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  suffices h : ‖T‖ ≤ √(∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2) by
    calc ‖T‖ ^ 2 ≤ (√(∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2 := Real.sq_sqrt hsum_nonneg
  refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖T x‖ ^ 2 ≤ (∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq (T x), EuclideanSpace.real_norm_sq_eq x]
    have hx_decomp : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    have hcoord : ∀ j : Fin d, (T x) j = ∑ i : Fin d, x i * hessianEntryCLM i j T := fun j ↦ by
      have hj : (T x) j = ⟪T x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [hj]
      nth_rw 1 [hx_decomp]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_smul_left, RCLike.conj_to_real, hessianEntryCLM_apply]
    calc
      ∑ j : Fin d, (T x j) ^ 2
        = ∑ j : Fin d, (∑ i : Fin d, x i * hessianEntryCLM i j T) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
      _ ≤ ∑ j : Fin d, (∑ i : Fin d, (x i) ^ 2) * ∑ i : Fin d, (hessianEntryCLM i j T) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ j : Fin d, ∑ i : Fin d, ‖hessianEntryCLM i j T‖ ^ 2) * ∑ i : Fin d, (x i) ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
      _ = (∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2) * ∑ i : Fin d, (x i) ^ 2 := by
          rw [Finset.sum_comm]
  calc
    ‖T x‖ = √(‖T x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2) * ‖x‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = √(∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j T‖ ^ 2) * ‖x‖ := by
        rw [Real.sqrt_mul hsum_nonneg, Real.sqrt_sq (norm_nonneg _)]

private theorem norm_iteratedGradient_sq_le_biharmonicForm
    (u : Wkp volume Ω 2 2) :
    ‖Wkp.iteratedGradient 1 u‖ ^ 2 ≤ biharmonicForm Ω u := by
  rw [biharmonicForm_eq_sum_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hint : ∀ i j : Fin d,
      Integrable (fun x ↦ ‖partialDeriv2 Ω i j u x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦
    (Lp.memLp (partialDeriv2 Ω i j u)).integrable_norm_rpow (by norm_num) (by norm_num)
      |>.congr (ae_of_all _ fun _ ↦ by simp)
  have hsum_int : ∀ i : Fin d,
      ∑ j : Fin d, ‖partialDeriv2 Ω i j u‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ j : Fin d, ‖partialDeriv2 Ω i j u x‖ ^ 2 := fun i ↦ by
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  simp_rw [hsum_int]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine integral_mono_ae
    ((Lp.memLp (Wkp.iteratedGradient 1 u)).integrable_norm_rpow (by norm_num) (by norm_num)
      |>.congr (ae_of_all _ fun _ ↦ by simp))
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j) ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ partialDeriv2_ae_eq Ω i j u]
    with x hx
  have hpt : ∑ i : Fin d, ∑ j : Fin d, ‖partialDeriv2 Ω i j u x‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖hessianEntryCLM i j (Wkp.iteratedGradient 1 u x)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hx i j, hessianEntryCLM_apply]
  rw [hpt]
  exact opNorm_sq_le_sum_hessianEntry_sq (Wkp.iteratedGradient 1 u x)

private theorem biharmonicForm_le_mul_norm_iteratedGradient_sq
    (u : Wkp volume Ω 2 2) :
    biharmonicForm Ω u ≤ (d ^ 2 : ℝ) * ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
  rw [biharmonicForm_eq_sum_norm_sq]
  have hle : ∀ i j : Fin d, ‖partialDeriv2 Ω i j u‖ ^ 2 ≤ ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
    intro i j
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_mono_ae
      ((Lp.memLp (partialDeriv2 Ω i j u)).integrable_norm_rpow (by norm_num) (by norm_num)
        |>.congr (ae_of_all _ fun _ ↦ by simp))
      ((Lp.memLp (Wkp.iteratedGradient 1 u)).integrable_norm_rpow (by norm_num) (by norm_num)
        |>.congr (ae_of_all _ fun _ ↦ by simp)) ?_
    filter_upwards [partialDeriv2_ae_eq Ω i j u] with x hx
    have h1 : ‖partialDeriv2 Ω i j u x‖ ≤ ‖Wkp.iteratedGradient 1 u x‖ := by
      rw [hx, ← hessianEntryCLM_apply]
      exact norm_hessianEntryCLM_apply_le i j _
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc
    ∑ i : Fin d, ∑ j : Fin d, ‖partialDeriv2 Ω i j u‖ ^ 2
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖Wkp.iteratedGradient 1 u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
    _ = (d ^ 2 : ℝ) * ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
        simp [sq, mul_assoc]

private theorem wkp_norm_sq_eq (u : Wkp volume Ω 2 2) :
    ‖u‖ ^ 2 =
      ‖Wkp.value 2 u‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 +
        ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
  rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 u),
    Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, Wkp.value_lowerOrder_one]

/-- The `W^{2,2}` norm is dominated by the `H2Hilbert` norm: `‖u.toWkp‖ ≤ ‖u‖`. -/
theorem norm_toWkp_le (u : H2Hilbert Ω) : ‖u.toWkp‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [wkp_norm_sq_eq, norm_sq_eq]
  linarith [norm_iteratedGradient_sq_le_biharmonicForm u.toWkp]

/-- The `H2Hilbert` norm is dominated by `√(1 + d²)` times the `W^{2,2}` norm. -/
theorem norm_ofWkp_le (u : Wkp volume Ω 2 2) :
    ‖ofWkp u‖ ≤ √(1 + (d ^ 2 : ℝ)) * ‖u‖ := by
  have hC : 0 ≤ 1 + (d ^ 2 : ℝ) := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hC, norm_sq_eq, toWkp_ofWkp, wkp_norm_sq_eq]
  have hform := biharmonicForm_le_mul_norm_iteratedGradient_sq u
  have hv : 0 ≤ ‖Wkp.value 2 u‖ ^ 2 := sq_nonneg _
  have hg : 0 ≤ ‖W1p.gradient (Wkp.lowerOrder 1 u)‖ ^ 2 := sq_nonneg _
  have hd2 : (0 : ℝ) ≤ d ^ 2 := by positivity
  nlinarith

/-- Linear equivalence between `H2Hilbert Ω` and `Wkp volume Ω 2 2`. -/
def toWkpLinearEquiv (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H2Hilbert Ω ≃ₗ[ℝ] Wkp volume Ω 2 2 where
  toFun := toWkp
  invFun := ofWkp
  map_add' := toWkp_add
  map_smul' := toWkp_smul
  left_inv := ofWkp_toWkp
  right_inv := toWkp_ofWkp

-- `TauCeti.Wkp` is `@[reducible]`, so `DFunLike`/`LinearEquiv.symm` heads over `Wkp` fail `simpNF`.
@[grind =]
theorem toWkpLinearEquiv_apply (u : H2Hilbert Ω) : toWkpLinearEquiv Ω u = u.toWkp := rfl

@[grind =]
theorem toWkpLinearEquiv_symm_apply (u : Wkp volume Ω 2 2) :
    (toWkpLinearEquiv Ω).symm u = ofWkp u := rfl

/-- Continuous linear equivalence between the Hilbert space `H2Hilbert Ω` and the Banach Sobolev
space `Wkp volume Ω 2 2`. -/
def toWkpCLE (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H2Hilbert Ω ≃L[ℝ] Wkp volume Ω 2 2 :=
  (toWkpLinearEquiv Ω).toContinuousLinearEquivOfBounds
    1 (√(1 + (d ^ 2 : ℝ)))
    (fun u ↦ by rw [one_mul]; exact norm_toWkp_le u)
    (fun u ↦ norm_ofWkp_le u)

@[grind =]
theorem toWkpCLE_apply (u : H2Hilbert Ω) : toWkpCLE Ω u = u.toWkp := rfl

@[grind =]
theorem toWkpCLE_symm_apply (u : Wkp volume Ω 2 2) : (toWkpCLE Ω).symm u = ofWkp u := rfl

/-- `H2Hilbert Ω` is complete (a real Hilbert space), transferred from `Wkp volume Ω 2 2` via
`toWkpCLE`. -/
instance instCompleteSpace : CompleteSpace (H2Hilbert Ω) := by
  have he : IsUniformEmbedding (toWkpCLE Ω).toLinearEquiv.toEquiv :=
    (toWkpCLE Ω).toLinearEquiv.toEquiv.isUniformEmbedding
      (toWkpCLE Ω).toContinuousLinearMap.uniformContinuous
      (toWkpCLE Ω).symm.toContinuousLinearMap.uniformContinuous
  exact (completeSpace_congr he).mpr inferInstance

end H2Hilbert

/-- The closed zero-boundary Hilbert subspace `H²₀(Ω)` inside `H2Hilbert Ω`. -/
def h20Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ClosedSubmodule ℝ (H2Hilbert Ω) :=
  (wkp0Submodule volume Ω 2 2).comap (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap

theorem h20Submodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    h20Submodule Ω =
      (wkp0Submodule volume Ω 2 2).comap (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap := rfl

@[simp, grind =]
theorem mem_h20Submodule_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : H2Hilbert Ω) :
    u ∈ h20Submodule Ω ↔ u.toWkp ∈ wkp0Submodule volume Ω 2 2 := Iff.rfl

/-- The Hilbert space `H²₀(Ω)` as the subtype of `h20Submodule Ω`. -/
abbrev H20Hilbert (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type :=
  (h20Submodule Ω).toSubmodule

/-- `H20Hilbert Ω` is complete as a closed subspace of `H2Hilbert Ω`. -/
instance instCompleteSpaceH20Hilbert (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (H20Hilbert Ω) :=
  (h20Submodule Ω).isClosed.completeSpace_coe

/-- Real inner product space structure on `H20Hilbert Ω`. -/
instance instInnerProductSpaceH20Hilbert (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    InnerProductSpace ℝ (H20Hilbert Ω) :=
  inferInstance

end HilbertStructure

/-! ### Classical $C^2(\mathbb{R}^d)$ Embedding on Bounded Open Domains -/

section ClassicalEmbedding

variable {d : ℕ}

/-- Coordinate matrix entries of the classical Hessian endomorphism `iteratedGradientChain f 1` of
a `C²` function `f : ℝ^d → ℝ` equal the classical second partial derivatives `∂_i ∂_j f`. -/
theorem inner_iteratedGradientChain_one_eq_partialDeriv {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪iteratedGradientChain f 1 x (EuclideanSpace.single i (1 : ℝ)),
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f) x := by
  have hgrad_diff : DifferentiableAt ℝ (gradient f) x := by
    have h0 : ContDiffAt ℝ 1 (iteratedGradientChain f 0) x :=
      contDiffAt_iteratedGradientChain (hf.contDiffAt (x := x)) 0 (m := 1) (by norm_num)
    simpa only [iteratedGradientChain_zero] using h0.differentiableAt (by norm_num)
  have hcoord : (fun y ↦ ⟪gradient f y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =
      PaperLib.Analysis.PDE.partialDeriv j f := by
    funext y
    rw [inner_gradient_left, PaperLib.Analysis.PDE.partialDeriv_apply]
  have hcomp : HasFDerivAt (fun y ↦ ⟪gradient f y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
      ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp (fderiv ℝ (gradient f) x)) x := by
    have hL : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦
        ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) (gradient f x) := by
      have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =
          fun v ↦ (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) v := by
        funext v; simp [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt
    exact hL.comp x hgrad_diff.hasFDerivAt
  rw [iteratedGradientChain_succ, iteratedGradientChain_zero,
    PaperLib.Analysis.PDE.partialDeriv_apply,
    ← hcoord, hcomp.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]

/-- Existence of a `W^{2,2}(Ω)` representative for any global `C²` function on a bounded open
domain `Ω`. -/
theorem exists_ofContDiff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ u : Wkp volume Ω 2 2,
      (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact 2 isOpen_univ hf.contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)

/-- Existence and uniqueness of a `W^{2,2}(Ω)` representative for any global `C²` function on a
bounded open domain `Ω`. -/
theorem existsUnique_ofContDiff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃! u : Wkp volume Ω 2 2,
      (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  obtain ⟨u, hu⟩ := exists_ofContDiff hb hf
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  apply Wkp.ext 2
  exact Lp.ext (hv.trans hu.symm)

/-- Canonical embedding of a global `C²` function `f : ℝ^d → ℝ` into `W^{2,2}(Ω)` on a bounded
open set `Ω`. -/
def ofContDiff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) : Wkp volume Ω 2 2 :=
  (exists_ofContDiff hb hf).choose

theorem ofContDiff_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    ofContDiff hb hf = (exists_ofContDiff hb hf).choose := rfl

/-- The `L²(Ω)` value of `ofContDiff hb hf` agrees almost everywhere on `Ω` with `f`. -/
theorem value_ofContDiff_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    (Wkp.value 2 (ofContDiff hb hf) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f :=
  (exists_ofContDiff hb hf).choose_spec

/-- Uniqueness characterization of `ofContDiff`: any `u ∈ W^{2,2}(Ω)` whose `L²(Ω)` value agrees
almost everywhere on `Ω` with `f` equals `ofContDiff hb hf`. -/
theorem eq_ofContDiff_of_value_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    {u : Wkp volume Ω 2 2}
    (hu : (Wkp.value 2 u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    u = ofContDiff hb hf := by
  apply Wkp.ext 2
  exact Lp.ext (hu.trans (value_ofContDiff_ae hb hf).symm)

/-- The weak Hessian of `ofContDiff hb hf` agrees almost everywhere on `Ω` with the classical
Hessian endomorphism `iteratedGradientChain f 1`. -/
theorem iteratedGradient_ofContDiff_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    (Wkp.iteratedGradient 1 (ofContDiff hb hf) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] iteratedGradientChain f 1 :=
  Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (ofContDiff hb hf) hf.contDiffOn
    (value_ofContDiff_ae hb hf)

/-- The weak second partial derivatives of `ofContDiff hb hf` agree almost everywhere on `Ω` with
the classical second partial derivatives `∂_i ∂_j f`. -/
theorem partialDeriv2_ofContDiff_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) :
    (partialDeriv2 Ω i j (ofContDiff hb hf) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j f) x := by
  filter_upwards [partialDeriv2_ae_eq Ω i j (ofContDiff hb hf),
    iteratedGradient_ofContDiff_ae hb hf] with x hx1 hx2
  rw [hx1, hx2, inner_iteratedGradientChain_one_eq_partialDeriv hf i j x]

/-- The trace of the weak Hessian of `ofContDiff hb hf` agrees almost everywhere on `Ω` with
`∑ i, ∂_i ∂_i f`. -/
theorem trace_iteratedGradient_ofContDiff_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (Wkp.iteratedGradient 1 (ofContDiff hb hf) x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d,
        PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i f) x := by
  filter_upwards [iteratedGradient_ofContDiff_ae hb hf] with x hx
  rw [hx, ← laplacian_eq_trace_iteratedGradientChain_one,
    PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt]

/-- The trace of the weak Hessian of `ofContDiff hb hf` agrees almost everywhere on `Ω` with
the classical Laplacian `Δ f`. -/
theorem trace_iteratedGradient_ofContDiff_ae_laplacian {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (Wkp.iteratedGradient 1 (ofContDiff hb hf) x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] Δ f := by
  filter_upwards [iteratedGradient_ofContDiff_ae hb hf] with x hx
  rw [hx, ← laplacian_eq_trace_iteratedGradientChain_one]

end ClassicalEmbedding

/-! ### Variational Courant–Fischer Biharmonic Eigenvalues and Benchmark Modes -/

section VariationalEigenvalues

variable {d : ℕ}

/-- The `k`-th `0`-indexed variational Dirichlet biharmonic eigenvalue (`k = 0` is the principal
eigenvalue), defined by the Courant–Fischer min-max formula on `W^{2,2}_0(Ω)`. -/
def dirichletBiharmonicEigenvalue (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  (biharmonicBilin Ω).courantFischer (biharmonicL2Bilin Ω)
    (wkp0Submodule volume Ω 2 2).toSubmodule k

/-- The `k`-th `0`-indexed variational Neumann biharmonic eigenvalue (`k = 0` is the principal
eigenvalue), defined by the Courant–Fischer min-max formula on `W^{2,2}(Ω)`. -/
def neumannBiharmonicEigenvalue (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  (biharmonicBilin Ω).courantFischer (biharmonicL2Bilin Ω) ⊤ k

theorem dirichletBiharmonicEigenvalue_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    dirichletBiharmonicEigenvalue Ω k =
      (biharmonicBilin Ω).courantFischer (biharmonicL2Bilin Ω)
        (wkp0Submodule volume Ω 2 2).toSubmodule k :=
  rfl

theorem neumannBiharmonicEigenvalue_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    neumannBiharmonicEigenvalue Ω k =
      (biharmonicBilin Ω).courantFischer (biharmonicL2Bilin Ω) ⊤ k :=
  rfl

private theorem courantFischer_biharmonic_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (V : Submodule ℝ (Wkp volume Ω 2 2)) (k : ℕ) :
    0 ≤ (biharmonicBilin Ω).courantFischer (biharmonicL2Bilin Ω) V k := by
  rw [LinearMap.BilinForm.courantFischer_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨W, _, _, _, rfl⟩
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine Real.sSup_nonneg ?_
  rintro q ⟨u, _, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_def, ← biharmonicForm_def, biharmonicL2Bilin_self]
  exact div_nonneg (biharmonicForm_nonneg Ω u) (sq_nonneg _)

/-- Every variational Dirichlet biharmonic eigenvalue is non-negative. -/
theorem dirichletBiharmonicEigenvalue_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    0 ≤ dirichletBiharmonicEigenvalue Ω k := by
  rw [dirichletBiharmonicEigenvalue_def]
  exact courantFischer_biharmonic_nonneg Ω _ k

/-- Every variational Neumann biharmonic eigenvalue is non-negative. -/
theorem neumannBiharmonicEigenvalue_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    0 ≤ neumannBiharmonicEigenvalue Ω k := by
  rw [neumannBiharmonicEigenvalue_def]
  exact courantFischer_biharmonic_nonneg Ω ⊤ k

private theorem courantFischer_biharmonic_le_of_finrank
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V W : Submodule ℝ (Wkp volume Ω 2 2)}
    [Module.Finite ℝ W] (hsub : W ≤ V) {k : ℕ} (hdim : Module.finrank ℝ W = k + 1) {C : ℝ}
    (hW : ∀ u ∈ W, biharmonicForm Ω u ≤ C * ‖Wkp.value 2 u‖ ^ 2) :
    (biharmonicBilin Ω).courantFischer (biharmonicL2Bilin Ω) V k ≤ C := by
  rw [LinearMap.BilinForm.courantFischer_def]
  have hbdd :
      BddBelow ((biharmonicBilin Ω).courantFischerSet (biharmonicL2Bilin Ω) V k) := by
    refine ⟨0, ?_⟩
    rintro r ⟨U, _, _, _, rfl⟩
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    refine Real.sSup_nonneg ?_
    rintro q ⟨u, _, rfl⟩
    rw [LinearMap.BilinForm.rayleighQuotient_def, ← biharmonicForm_def, biharmonicL2Bilin_self]
    exact div_nonneg (biharmonicForm_nonneg Ω u) (sq_nonneg _)
  have hmem : (biharmonicBilin Ω).subspaceRayleighSup (biharmonicL2Bilin Ω) W ∈
      (biharmonicBilin Ω).courantFischerSet (biharmonicL2Bilin Ω) V k :=
    ⟨W, ⟨hsub, inferInstance, hdim⟩, rfl⟩
  refine (csInf_le hbdd hmem).trans ?_
  obtain ⟨u₀, hu₀W, hu₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine csSup_le ⟨_, u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩ ?_
  rintro r ⟨u, ⟨huW, hune⟩, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_le_iff
      (biharmonicL2Bilin_isPosDefOn_top Ω u trivial hune),
    ← biharmonicForm_def, biharmonicL2Bilin_self]
  exact hW u huW

/-- Subspace upper bound for Neumann biharmonic eigenvalues: if `W ≤ W^{2,2}(Ω)` has dimension
`k + 1` and `biharmonicForm Ω u ≤ C * ‖u‖²_{L²(Ω)}` on `W`, then
`neumannBiharmonicEigenvalue Ω k ≤ C`. -/
theorem neumannBiharmonicEigenvalue_le_of_finrank {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Submodule ℝ (Wkp volume Ω 2 2)} [Module.Finite ℝ W] {k : ℕ}
    (hdim : Module.finrank ℝ W = k + 1) {C : ℝ}
    (hW : ∀ u ∈ W, biharmonicForm Ω u ≤ C * ‖Wkp.value 2 u‖ ^ 2) :
    neumannBiharmonicEigenvalue Ω k ≤ C := by
  rw [neumannBiharmonicEigenvalue_def]
  exact courantFischer_biharmonic_le_of_finrank le_top hdim hW

/-- Subspace upper bound for Dirichlet biharmonic eigenvalues: if `W ≤ W^{2,2}_0(Ω)` has dimension
`k + 1` and `biharmonicForm Ω u ≤ C * ‖u‖²_{L²(Ω)}` on `W`, then
`dirichletBiharmonicEigenvalue Ω k ≤ C`. -/
theorem dirichletBiharmonicEigenvalue_le_of_finrank {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {W : Submodule ℝ (Wkp volume Ω 2 2)} [Module.Finite ℝ W]
    (hsub : W ≤ (wkp0Submodule volume Ω 2 2).toSubmodule) {k : ℕ}
    (hdim : Module.finrank ℝ W = k + 1) {C : ℝ}
    (hW : ∀ u ∈ W, biharmonicForm Ω u ≤ C * ‖Wkp.value 2 u‖ ^ 2) :
    dirichletBiharmonicEigenvalue Ω k ≤ C := by
  rw [dirichletBiharmonicEigenvalue_def]
  exact courantFischer_biharmonic_le_of_finrank hsub hdim hW

/-- Constant mode `x ↦ 1` in `W^{2,2}(Ω)` on a bounded open set `Ω ⊆ ℝ^d`. -/
def constMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) : Wkp volume Ω 2 2 :=
  ofContDiff hb (contDiff_const : ContDiff ℝ 2 fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))

theorem constMode_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    constMode hb =
      ofContDiff hb (contDiff_const : ContDiff ℝ 2 fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  rfl

/-- Almost everywhere on `Ω`, `Wkp.value 2 (constMode hb)` equals the constant function `1`. -/
theorem value_constMode_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (Wkp.value 2 (constMode hb) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) :=
  value_ofContDiff_ae hb
    (contDiff_const : ContDiff ℝ 2 fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))

/-- On any nonempty bounded open set `Ω ⊆ ℝ^d`, the constant mode `constMode hb` is nonzero in
`W^{2,2}(Ω)`. -/
theorem constMode_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    constMode hb ≠ 0 := by
  intro h0
  have hval0 : (Wkp.value 2 (constMode hb) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set _)] 0 := by
    have hw : Wkp.value 2 (constMode hb) = 0 := by rw [h0, ← Wkp.valueL_apply, map_zero]
    rw [hw]; exact Lp.coeFn_zero ℝ 2 _
  have h1_ae : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =ᵐ[
      volume.restrict (Ω : Set _)] 0 :=
    (value_constMode_ae hb).symm.trans hval0
  obtain ⟨x₀, hx₀⟩ := hne
  have hon := Measure.eqOn_open_of_ae_eq h1_ae Ω.isOpen continuousOn_const continuousOn_const hx₀
  exact one_ne_zero hon

/-- The biharmonic quadratic form vanishes on `constMode hb`. -/
theorem biharmonicForm_constMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    biharmonicForm Ω (constMode hb) = 0 := by
  rw [biharmonicForm_eq_sum_norm_sq]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : partialDeriv2 Ω i j (constMode hb) = 0 := by
    apply Lp.ext
    rw [constMode_def]
    refine (partialDeriv2_ofContDiff_ae hb
      (contDiff_const : ContDiff ℝ 2 fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) i j).trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    rw [hx, Pi.zero_apply]
    have hconst :
        PaperLib.Analysis.PDE.partialDeriv j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 :=
      funext fun y ↦ PaperLib.Analysis.PDE.partialDeriv_const j 1 y
    change PaperLib.Analysis.PDE.partialDeriv i
      (PaperLib.Analysis.PDE.partialDeriv j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) x = 0
    rw [hconst, PaperLib.Analysis.PDE.partialDeriv_zero]
  rw [h0, norm_zero, sq, mul_zero]

/-- On any nonempty bounded open set `Ω ⊆ ℝ^d`, the ground-state Neumann biharmonic eigenvalue
vanishes (`neumannBiharmonicEigenvalue Ω 0 = 0`), witnessed by `constMode hb`. -/
theorem neumannBiharmonicEigenvalue_zero_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    neumannBiharmonicEigenvalue Ω 0 = 0 := by
  refine le_antisymm ?_ (neumannBiharmonicEigenvalue_nonneg Ω 0)
  let W : Submodule ℝ (Wkp volume Ω 2 2) := Submodule.span ℝ {constMode hb}
  have hdim : Module.finrank ℝ W = 0 + 1 := finrank_span_singleton (constMode_ne_zero hne hb)
  refine neumannBiharmonicEigenvalue_le_of_finrank hdim fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [biharmonicForm_smul, biharmonicForm_constMode hb, mul_zero, zero_mul]

/-- Quadratic radial function `q(x) = (1 / 2) * ∑ m, (x m) ^ 2` on `ℝ^d`. -/
def quadRadialFun (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin d, (x m) ^ 2

theorem quadRadialFun_def (x : EuclideanSpace ℝ (Fin d)) :
    quadRadialFun x = (1 / 2 : ℝ) * ∑ m : Fin d, (x m) ^ 2 := rfl

@[simp, grind =]
theorem quadRadialFun_apply (x : EuclideanSpace ℝ (Fin d)) :
    quadRadialFun x = (1 / 2 : ℝ) * ∑ m : Fin d, (x m) ^ 2 := rfl

/-- Smoothness (`C^∞`) of `quadRadialFun`. -/
theorem contDiff_quadRadialFun : ContDiff ℝ (⊤ : ℕ∞) (quadRadialFun (d := d)) :=
  contDiff_const.mul (ContDiff.sum fun m _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff).pow 2)

private theorem partialDeriv_quadRadialFun (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv j quadRadialFun x = x j := by
  have hdiff : ∀ m ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y m) ^ 2) x := fun m _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt).pow 2
  have hfun : (quadRadialFun : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun y ↦ (1 / 2 : ℝ) • ∑ m : Fin d, (y m) ^ 2 := by
    funext y; simp
  rw [hfun, PaperLib.Analysis.PDE.partialDeriv_const_smul j (1 / 2 : ℝ)
    (DifferentiableAt.fun_sum hdiff), smul_eq_mul,
    PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ j hdiff]
  have hterm : ∀ m : Fin d,
      PaperLib.Analysis.PDE.partialDeriv j (fun y : EuclideanSpace ℝ (Fin d) ↦ (y m) ^ 2) x =
        if m = j then 2 * x j else 0 := fun m ↦ by
    have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y m) ^ 2) =
        fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) m y) * (EuclideanSpace.proj (𝕜 := ℝ) m y) := by
      funext y; simp [sq]
    rw [hsq, PaperLib.Analysis.PDE.partialDeriv_fun_mul j
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt,
      PaperLib.Analysis.PDE.partialDeriv_clm]
    by_cases hmj : m = j
    · subst hmj; simp; ring
    · simp [hmj]
  simp_rw [hterm]
  rw [Finset.sum_eq_single j (fun m _ hmj ↦ by simp [hmj])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
  simp

private theorem partialDeriv2_quadRadialFun (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv j quadRadialFun) x =
      if i = j then 1 else 0 := by
  have h1 : PaperLib.Analysis.PDE.partialDeriv j (quadRadialFun (d := d)) =
      EuclideanSpace.proj (𝕜 := ℝ) j := funext (partialDeriv_quadRadialFun j)
  rw [h1, PaperLib.Analysis.PDE.partialDeriv_clm]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Canonical `W^{2,2}(Ω)` embedding of `quadRadialFun` on a bounded open set `Ω ⊆ ℝ^d`. -/
def quadRadialMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) : Wkp volume Ω 2 2 :=
  ofContDiff hb (contDiff_quadRadialFun.of_le (by simp))

theorem quadRadialMode_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    quadRadialMode hb = ofContDiff hb (contDiff_quadRadialFun.of_le (by simp)) := rfl

/-- On any bounded open set `Ω ⊆ ℝ^d`, the biharmonic quadratic form on `quadRadialMode hb` equals
`d * volume.real Ω`. -/
theorem biharmonicForm_quadRadialMode {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    biharmonicForm Ω (quadRadialMode hb) =
      (d : ℝ) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [biharmonicForm_eq_sum_norm_sq]
  have hp2 : ∀ i j : Fin d,
      ‖partialDeriv2 Ω i j (quadRadialMode hb)‖ ^ 2 =
        if i = j then volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) else 0 := fun i j ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae := partialDeriv2_ofContDiff_ae hb (contDiff_quadRadialFun.of_le (by simp)) i j
    rw [← quadRadialMode_def] at hae
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖partialDeriv2 Ω i i (quadRadialMode hb) x‖ ^ 2 =
          ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 : ℝ) := by
        refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
        dsimp only
        rw [partialDeriv2_quadRadialFun, ite_eq_left rfl, norm_one, one_pow]
      rw [h1, setIntegral_const, smul_eq_mul, mul_one]
    · rw [ite_eq_right hij]
      have h0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖partialDeriv2 Ω i j (quadRadialMode hb) x‖ ^ 2 =
          ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (0 : ℝ) := by
        refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
        dsimp only
        rw [partialDeriv2_quadRadialFun, ite_eq_right hij, norm_zero, sq, mul_zero]
      rw [h0, integral_zero]
  simp_rw [hp2]
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, if i = j then volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) else 0) =
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp
  simp [hrow]

/-- Positive benchmark check: on any nonempty bounded open set `Ω ⊆ ℝ^d` with `1 ≤ d`,
`0 < biharmonicForm Ω (quadRadialMode hb)`. -/
theorem biharmonicForm_quadRadialMode_pos (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < biharmonicForm Ω (quadRadialMode hb) := by
  rw [biharmonicForm_quadRadialMode hb]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hb.measure_lt_top.ne
  exact mul_pos hd_pos hvol_pos

end VariationalEigenvalues

/-! ### Provenzano's Conjecture for Biharmonic Eigenvalues -/

/-- **Provenzano's conjecture** for the biharmonic operator (L. Provenzano, *Inequalities between
Dirichlet and Neumann eigenvalues of the polyharmonic operators*, *Proc. Amer. Math. Soc.* **147**
(2019), 4813–4821): for every dimension `d ≥ 2`, every nonempty bounded connected Lipschitz domain
`Ω ⊂ ℝ^d`, and every `0`-indexed eigenvalue index `k : ℕ`,
`neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k`
(corresponding to `μ_{k+d+1} ≤ λ_k` in `1`-indexed notation). -/
def ProvenzanoBiharmonicConjecture : Prop :=
  ∀ ⦃d : ℕ⦄, 2 ≤ d →
    ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
      (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) →
      ∀ k : ℕ, neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k

theorem provenzanoBiharmonicConjecture_def :
    ProvenzanoBiharmonicConjecture =
      (∀ ⦃d : ℕ⦄, 2 ≤ d →
        ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
          (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
          IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
          IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
          (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
            (EuclideanSpace ℝ (Fin (d - 1))) →
          ∀ k : ℕ,
            neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k) :=
  rfl

@[simp, grind =]
theorem provenzanoBiharmonicConjecture_iff :
    ProvenzanoBiharmonicConjecture ↔
      ∀ ⦃d : ℕ⦄, 2 ≤ d →
        ∀ (Ω : Opens (EuclideanSpace ℝ (Fin d))),
          (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty →
          IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
          IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) →
          (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
            (EuclideanSpace ℝ (Fin (d - 1))) →
          ∀ k : ℕ,
            neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k :=
  Iff.rfl

/-- Conditional specialization under `ProvenzanoBiharmonicConjecture`: on any nonempty bounded
connected Lipschitz domain `Ω ⊂ ℝ^d` (`2 ≤ d`), assuming `ProvenzanoBiharmonicConjecture` yields
`neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k` for all `k : ℕ`. -/
theorem neumannBiharmonicEigenvalue_add_dim_succ_le_of_provenzano
    (h : ProvenzanoBiharmonicConjecture) {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1))))
    (k : ℕ) :
    neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k :=
  h hd Ω hne hb hconn hLip k

end TauCeti.PDE.Biharmonic

end
