/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.CovariantDalembertian

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Indefinite Bach Tensor on Pseudo-Riemannian Manifolds

This module defines the Riemann--Ricci contraction, squared Ricci norm, and fourth-order Bach
curvature tensor `ContMDiffNondegenerateMetric.bachTensor` on smooth pseudo-Riemannian manifolds,
proves symmetry, four-dimensional metric trace-freeness, and vanishing on four-dimensional Einstein
manifolds, and constructs the four-dimensional Minkowski metric witness in `PseudoRiemannian`.

## Main declarations

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.riemannRicciContract`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciNormSq`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.metricTrace_riemannRicciContract`:
  Riemann--Ricci contraction, squared Ricci norm, and trace identity.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.bachTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.bachTensor_comm`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.bachTensor_of_parallel_ricci`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.metricTrace_bachTensor_eq_zero`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.bachTensor_eq_zero_of_ricciTensor_eq_smul`:
  indefinite Bach tensor, symmetry, parallel-Ricci simplification, four-dimensional trace-freeness,
  and Einstein vanishing.
* `PseudoRiemannian.minkowskiBilin4`, `PseudoRiemannian.minkowskiMetric4`,
  `PseudoRiemannian.isLorentzianMetric_minkowskiMetric4`,
  `PseudoRiemannian.exists_minkowski4_bachTensor_eq_zero`: four-dimensional Minkowski metric of
  Lorentzian signature `(3, 1)` and Bach-flat witness.

## References

* Sjors Heefer, Lorens F. Niehof, Andrea Fuster, *New class of non-Einstein pp-wave solutions to
  quadratic gravity*, arXiv:2406.19147 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold Metric Module
  TauCeti TopologicalSpace VectorField
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

/-! ### 1. Indefinite Riemann--Ricci Contraction, Ricci Norm Squared, and Bach Tensor -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section Bach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Contraction `R_{u ρ v σ} R^{ρ σ}` of the Riemann curvature tensor with the contravariant Ricci
tensor at `x : M`: `∑ i, g(R(u, d i)(ricciOp (b i)), v)`. -/
def riemannRicciContract (x : M) (u v : TangentSpace I x) : ℝ :=
  ∑ i : Fin (finrank ℝ (TangentSpace I x)),
    g x (cov.curvatureTensor x u
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) (finBasis ℝ (TangentSpace I x)) i)
      (g.ricciOp cov x (finBasis ℝ (TangentSpace I x) i))) v

/-- Defining formula for `ContMDiffNondegenerateMetric.riemannRicciContract`. -/
theorem riemannRicciContract_def (x : M) (u v : TangentSpace I x) :
    g.riemannRicciContract cov x u v =
      ∑ i : Fin (finrank ℝ (TangentSpace I x)),
        g x (cov.curvatureTensor x u
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) (finBasis ℝ (TangentSpace I x)) i)
          (g.ricciOp cov x (finBasis ℝ (TangentSpace I x) i))) v := by rfl

/-- Symmetry of the Riemann--Ricci contraction `R_{u ρ v σ} R^{ρ σ}` for any Levi-Civita
connection. -/
theorem riemannRicciContract_comm (hcov : g.IsLeviCivitaConnection cov) (x : M)
    (u v : TangentSpace I x) :
    g.riemannRicciContract cov x u v = g.riemannRicciContract cov x v u := by
  let b := finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [riemannRicciContract_def, riemannRicciContract_def]
  have expand : ∀ a c : TangentSpace I x,
      (∑ i, g x (cov.curvatureTensor x a (d i) (g.ricciOp cov x (b i))) c) =
        ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) *
          g x (cov.curvatureTensor x a (d i) (d j)) c := by
    intro a c
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq : g.ricciOp cov x (b i) =
        ∑ j, cov.ricciTensor x (b i) (b j) • d j := by
      have h1 := LinearMap.BilinForm.sum_apply_smul_dualBasis (g.nondegenerate x) b
        (g.ricciOp cov x (b i))
      conv_lhs => rw [← h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      change g x (g.ricciOp cov x (b i)) (b j) = cov.ricciTensor x (b i) (b j)
      rw [apply_ricciOp_apply, hcov.ricciTensor_comm x]
    rw [hq, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [expand u v, expand v u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcov.ricciTensor_comm x (b j) (b i)]
  congr 1
  have h1 : cov.curvatureTensor x u (d j) = -cov.curvatureTensor x (d j) u :=
    cov.curvatureTensor_antisymm x u (d j)
  have h2 : cov.curvatureTensor x (d i) v = -cov.curvatureTensor x v (d i) :=
    cov.curvatureTensor_antisymm x (d i) v
  calc g x (cov.curvatureTensor x u (d j) (d i)) v
      = -g x (cov.curvatureTensor x (d j) u (d i)) v := by
        simp [h1]
    _ = -g x (cov.curvatureTensor x (d i) v (d j)) u := by
        rw [hcov.apply_curvatureTensor_swap_pairs x (d j) u (d i) v]
    _ = g x (cov.curvatureTensor x v (d i) (d j)) u := by
        simp [h2]

/-- Full metric contraction `R_{ρ σ} R^{ρ σ} = tr(ricciOp ∘ ricciOp)` of the Ricci tensor with
itself at `x : M`. -/
def ricciNormSq (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) ((g.ricciOp cov x).comp (g.ricciOp cov x))

/-- Defining formula for `ContMDiffNondegenerateMetric.ricciNormSq`. -/
theorem ricciNormSq_def (x : M) :
    g.ricciNormSq cov x =
      LinearMap.trace ℝ (TangentSpace I x) ((g.ricciOp cov x).comp (g.ricciOp cov x)) := by rfl

/-- Metric trace of `riemannRicciContract` equals `ricciNormSq`:
`g^{μν} R_{μ ρ ν σ} R^{ρ σ} = R_{ρ σ} R^{ρ σ}`. -/
theorem metricTrace_riemannRicciContract (hcov : g.IsLeviCivitaConnection cov) (x : M) :
    (∑ j : Fin (finrank ℝ (TangentSpace I x)),
      g.riemannRicciContract cov x (finBasis ℝ (TangentSpace I x) j)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) (finBasis ℝ (TangentSpace I x)) j)) =
      g.ricciNormSq cov x := by
  let b := finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [ricciNormSq_def, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [riemannRicciContract_def, Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hskew_tr : ∀ T : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      (∀ u v, g x (T u) v = -g x u (T v)) →
      (∑ j, g x (T (b j)) (d j)) = 0 := by
    intro T hT
    have hneg : (∑ j, g x (T (b j)) (d j)) = -(∑ j, g x (T (b j)) (d j)) := by
      calc (∑ j, g x (T (b j)) (d j))
          = ∑ j, g x (T (b j)) (∑ k, b.repr (d j) k • b k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [b.sum_repr (d j)]
        _ = ∑ j, ∑ k, g x (d k) (d j) * g x (T (b j)) (b k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [map_sum, map_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [repr_apply_eq_apply_dualBasis (g.nondegenerate x) b]
            rfl
        _ = ∑ k, ∑ j, g x (d k) (d j) * g x (T (b j)) (b k) := Finset.sum_comm
        _ = ∑ k, ∑ j, -(g x (d j) (d k) * g x (T (b k)) (b j)) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [g.apply_comm x (d k) (d j), hT (b j) (b k), g.apply_comm x (b j) (T (b k))]
            ring
        _ = -(∑ k, g x (T (b k)) (d k)) := by
            simp only [Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc (∑ j, g x (d j) (d k) * g x (T (b k)) (b j))
                = ∑ j, b.repr (d k) j * g x (T (b k)) (b j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [repr_apply_eq_apply_dualBasis (g.nondegenerate x) b]
                  rfl
              _ = g x (T (b k)) (∑ j, b.repr (d k) j • b j) := by
                  simp only [map_sum, map_smul, smul_eq_mul]
              _ = g x (T (b k)) (d k) := by rw [b.sum_repr (d k)]
    linarith
  have hsum : (∑ j, g x (cov.curvatureTensor x (b j) (d i) (g.ricciOp cov x (b i))) (d j)) =
      cov.ricciTensor x (g.ricciOp cov x (b i)) (d i) := by
    set q := g.ricciOp cov x (b i)
    have hsplit : ∀ j,
        g x (cov.curvatureTensor x (b j) (d i) q) (d j) =
          g x (cov.curvatureTensor x (b j) q (d i)) (d j) -
            g x (cov.curvatureTensor x (d i) q (b j)) (d j) := by
      intro j
      have hbi := cov.curvatureTensor_cyclic_eq_zero hcov.torsion x (b j) (d i) q
      have hanti : cov.curvatureTensor x q (b j) (d i) = -cov.curvatureTensor x (b j) q (d i) := by
        have h := cov.curvatureTensor_antisymm x q (b j)
        exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ L (d i)) h
      have heq : cov.curvatureTensor x (b j) (d i) q =
          cov.curvatureTensor x (b j) q (d i) - cov.curvatureTensor x (d i) q (b j) := by
        calc cov.curvatureTensor x (b j) (d i) q
            = (cov.curvatureTensor x (b j) (d i) q + cov.curvatureTensor x (d i) q (b j) +
                cov.curvatureTensor x q (b j) (d i)) -
                cov.curvatureTensor x q (b j) (d i) -
                cov.curvatureTensor x (d i) q (b j) := by abel
          _ = cov.curvatureTensor x (b j) q (d i) - cov.curvatureTensor x (d i) q (b j) := by
              rw [hbi, hanti]; abel
      rw [heq, map_sub, _root_.sub_apply]
    simp only [hsplit, Finset.sum_sub_distrib]
    have h1 : (∑ j, g x (cov.curvatureTensor x (b j) q (d i)) (d j)) =
        cov.ricciTensor x q (d i) := by
      rw [ricciTensor_eq_metricTrace g cov x q (d i),
        metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
      rfl
    have h2 : (∑ j, g x (cov.curvatureTensor x (d i) q (b j)) (d j)) = 0 :=
      hskew_tr (cov.curvatureTensor x (d i) q)
        (fun u v ↦ hcov.apply_curvatureTensor_eq_neg x (d i) q u v)
    rw [h1, h2, sub_zero]
  have hrep : (b.repr ((g.ricciOp cov x) ((g.ricciOp cov x) (b i)))) i =
      g x (d i) ((g.ricciOp cov x) ((g.ricciOp cov x) (b i))) :=
    repr_apply_eq_apply_dualBasis (g.nondegenerate x) b _ i
  rw [hsum, hrep, g.apply_comm x (d i), apply_ricciOp_apply, hcov.ricciTensor_comm x]

/-- The **indefinite Bach tensor** `B_{μν}` on a four-dimensional smooth pseudo-Riemannian
manifold `(M, g)` with Levi-Civita connection `cov`:
`B_{μν} = (1/2) □ R_{μν} - (1/6)(∇_μ ∇_ν R + (1/2) g_{μν} □ R) - (1/3) R R_{μν}
+ R_{μ ρ ν σ} R^{ρ σ} + (1/4)((1/3) R² - R_{ρ σ} R^{ρ σ}) g_{μν}`. -/
def bachTensor (x : M) (u v : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * g.dalembertianBilin cov cov.ricciContinuousBilin x u v -
    (1 / 6 : ℝ) * (cov.hessianBilin (g.scalarCurvature cov) x u v +
      (1 / 2 : ℝ) * g x u v * g.dalembertianScalar cov (g.scalarCurvature cov) x) -
    (1 / 3 : ℝ) * g.scalarCurvature cov x * cov.ricciTensor x u v +
    g.riemannRicciContract cov x u v +
    (1 / 4 : ℝ) * ((1 / 3 : ℝ) * g.scalarCurvature cov x ^ 2 - g.ricciNormSq cov x) * g x u v

/-- Defining formula for `ContMDiffNondegenerateMetric.bachTensor`. -/
theorem bachTensor_def (x : M) (u v : TangentSpace I x) :
    g.bachTensor cov x u v =
      (1 / 2 : ℝ) * g.dalembertianBilin cov cov.ricciContinuousBilin x u v -
        (1 / 6 : ℝ) * (cov.hessianBilin (g.scalarCurvature cov) x u v +
          (1 / 2 : ℝ) * g x u v * g.dalembertianScalar cov (g.scalarCurvature cov) x) -
        (1 / 3 : ℝ) * g.scalarCurvature cov x * cov.ricciTensor x u v +
        g.riemannRicciContract cov x u v +
        (1 / 4 : ℝ) * ((1 / 3 : ℝ) * g.scalarCurvature cov x ^ 2 - g.ricciNormSq cov x) *
          g x u v := by rfl

/-- Symmetry `B_{μν} = B_{νμ}` of the indefinite Bach tensor for every Levi-Civita connection. -/
theorem bachTensor_comm (hcov : g.IsLeviCivitaConnection cov) (x : M) (u v : TangentSpace I x) :
    g.bachTensor cov x u v = g.bachTensor cov x v u := by
  have hdal_comm : g.dalembertianBilin cov cov.ricciContinuousBilin x u v =
      g.dalembertianBilin cov cov.ricciContinuousBilin x v u := by
    refine g.dalembertianBilin_comm cov (fun y a c ↦ ?_) x u v
    rw [ricciContinuousBilin_apply, ricciContinuousBilin_apply, hcov.ricciTensor_comm y a c]
  have hhes_comm : cov.hessianBilin (g.scalarCurvature cov) x u v =
      cov.hessianBilin (g.scalarCurvature cov) x v u :=
    cov.hessianBilin_comm hcov.torsion
      (ContMDiff.of_le (fun y ↦ g.contMDiffAt_scalarCurvature cov y) (by norm_num)) x u v
  rw [bachTensor_def, bachTensor_def, hdal_comm, hhes_comm, g.apply_comm x u v,
    hcov.ricciTensor_comm x u v, g.riemannRicciContract_comm cov hcov x u v]

/-- When the Ricci tensor is covariantly constant (`∇ Ric = 0`), the Bach tensor reduces to its
algebraic quadratic curvature expression
`B_{μν} = -(1/3) R R_{μν} + R_{μ ρ ν σ} R^{ρ σ} + (1/4)((1/3) R² - R_{ρ σ} R^{ρ σ}) g_{μν}`. -/
theorem bachTensor_of_parallel_ricci (x : M)
    (hNablaRic : ∀ y a c d, cov.derivBilinearTensor cov.ricciContinuousBilin y a c d = 0)
    (hNablaR : ∀ y a, mvfderiv I (g.scalarCurvature cov) y a = 0) (u v : TangentSpace I x) :
    g.bachTensor cov x u v =
      -(1 / 3 : ℝ) * g.scalarCurvature cov x * cov.ricciTensor x u v +
        g.riemannRicciContract cov x u v +
        (1 / 4 : ℝ) * ((1 / 3 : ℝ) * g.scalarCurvature cov x ^ 2 - g.ricciNormSq cov x) *
          g x u v := by
  have hdalR : g.dalembertianScalar cov (g.scalarCurvature cov) x = 0 := by
    simp only [dalembertianScalar_def, CovariantDerivative.hessianBilin_def, hNablaR,
      mvfderiv_const, _root_.zero_apply, sub_self, Finset.sum_const_zero]
  have hhesR : cov.hessianBilin (g.scalarCurvature cov) x u v = 0 := by
    simp only [CovariantDerivative.hessianBilin_def, hNablaR, mvfderiv_const,
      _root_.zero_apply, sub_self]
  have hdalRic : g.dalembertianBilin cov cov.ricciContinuousBilin x u v = 0 := by
    simp only [dalembertianBilin_def, CovariantDerivative.secondCovariantBilin_def, hNablaRic,
      mvfderiv_const, _root_.zero_apply, sub_self, Finset.sum_const_zero]
  rw [bachTensor_def, hdalRic, hhesR, hdalR]
  ring

/-- Four-dimensional metric trace-freeness of the Bach tensor: `g^{μν} B_{μν} = 0` for every
Levi-Civita connection `cov`. -/
theorem metricTrace_bachTensor_eq_zero
    (hcov : g.IsLeviCivitaConnection cov) (x : M) (h4 : finrank ℝ (TangentSpace I x) = 4) :
    (∑ i : Fin (finrank ℝ (TangentSpace I x)),
      g.bachTensor cov x (finBasis ℝ (TangentSpace I x) i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x)
          (finBasis ℝ (TangentSpace I x)) i)) = 0 := by
  let b := finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have htr_g : (∑ i, g x (b i) (d i)) = 4 := by
    have h1 := metricTrace_self (g x).toBilinForm (g.nondegenerate x)
    rw [metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b] at h1
    change (∑ i, g x (b i) (d i)) = (finrank ℝ (TangentSpace I x) : ℝ) at h1
    rw [h1, h4]; norm_num
  have htr_ric : (∑ i, cov.ricciTensor x (b i) (d i)) = g.scalarCurvature cov x := by
    have h1 := g.scalarCurvature_def cov x
    rw [metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b] at h1
    exact h1.symm
  have htr_dal : (∑ i, g.dalembertianBilin cov cov.ricciContinuousBilin x (b i) (d i)) =
      g.dalembertianScalar cov (g.scalarCurvature cov) x :=
    g.metricTrace_dalembertianBilin_ricci_eq_dalembertianScalar cov hcov x
  have htr_rr : (∑ i, g.riemannRicciContract cov x (b i) (d i)) = g.ricciNormSq cov x :=
    g.metricTrace_riemannRicciContract cov hcov x
  simp only [bachTensor_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change (1 / 2 : ℝ) * (∑ i, g.dalembertianBilin cov cov.ricciContinuousBilin x (b i) (d i)) -
      (1 / 6 : ℝ) * ((∑ i, cov.hessianBilin (g.scalarCurvature cov) x (b i) (d i)) +
        (1 / 2 : ℝ) * (∑ i, g x (b i) (d i)) * g.dalembertianScalar cov (g.scalarCurvature cov) x) -
      (1 / 3 : ℝ) * g.scalarCurvature cov x * (∑ i, cov.ricciTensor x (b i) (d i)) +
      (∑ i, g.riemannRicciContract cov x (b i) (d i)) +
      (1 / 4 : ℝ) * ((1 / 3 : ℝ) * g.scalarCurvature cov x ^ 2 - g.ricciNormSq cov x) *
        (∑ i, g x (b i) (d i)) = 0
  rw [htr_dal, htr_ric, htr_rr, htr_g, ← dalembertianScalar_def]
  ring

/-- Vanishing of the Bach tensor on any four-dimensional Einstein manifold `Ric = c • g`. -/
theorem bachTensor_eq_zero_of_ricciTensor_eq_smul
    {x : M} (hcov : g.IsLeviCivitaConnection cov)
    (h4 : finrank ℝ (TangentSpace I x) = 4) (c : ℝ)
    (hRic : ∀ (y : M) (a c' : TangentSpace I y), cov.ricciTensor y a c' = c * g y a c')
    (u v : TangentSpace I x) :
    g.bachTensor cov x u v = 0 := by
  have hNablaRic : ∀ y a b' d, cov.derivBilinearTensor cov.ricciContinuousBilin y a b' d = 0 := by
    intro y a b' d
    obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
    obtain ⟨B', hB', rfl⟩ := exists_contMDiff_section_eq I E ∞ b'
    have hmd_ric : ∀ ⦃σ τ : Π q : M, TangentSpace I q⦄,
        MDiffAt (T% σ) y → MDiffAt (T% τ) y →
        MDiffAt (fun q ↦ cov.ricciContinuousBilin q (σ q) (τ q)) y := by
      intro σ τ hσ hτ
      have h1 := CovariantDerivative.mdifferentiableAt_ricciTensor_apply cov hσ hτ
      simpa only [ricciContinuousBilin_apply] using h1
    have h_eq : (fun q ↦ cov.ricciContinuousBilin q (A q) (B' q)) =
        c • fun q ↦ g q (A q) (B' q) := by
      ext q; simp [hRic q (A q) (B' q), smul_eq_mul]
    rw [cov.derivBilinearTensor_apply hmd_ric
      ((hA y).mdifferentiableAt (by simp)) ((hB' y).mdifferentiableAt (by simp)) d,
      h_eq, TauCeti.mvfderiv_const_smul_field]
    have hcompat := hcov.isMetricCompatible.mvfderiv_eq ((hA y).mdifferentiableAt (by simp))
      ((hB' y).mdifferentiableAt (by simp)) d
    simp only [ricciContinuousBilin_apply, hRic, smul_apply, smul_eq_mul]
    rw [hcompat]; ring
  have hR_all : ∀ y : M, g.scalarCurvature cov y = 4 * c := fun y ↦ by
    have hdim : finrank ℝ (TangentSpace I y) = 4 := h4
    have hric_eq : cov.ricciTensor y = c • (g y).toBilinForm := by
      ext a b'; simp [hRic y a b']
    rw [scalarCurvature_def, hric_eq, metricTrace_smul, metricTrace_self, hdim]
    ring
  have hR_fn : g.scalarCurvature cov = fun _ ↦ 4 * c := funext hR_all
  have hNablaR : ∀ y a, mvfderiv I (g.scalarCurvature cov) y a = 0 := fun y a ↦ by
    rw [hR_fn, mvfderiv_const]; rfl
  have hricOp : ∀ a, g.ricciOp cov x a = c • a := fun a ↦ by
    apply sub_eq_zero.mp
    apply (g.nondegenerate x).1
    intro w
    change g x (g.ricciOp cov x a - c • a) w = 0
    rw [map_sub, _root_.sub_apply, apply_ricciOp_apply, hRic x a w,
      map_smul, smul_apply, smul_eq_mul, sub_self]
  have hrr : g.riemannRicciContract cov x u v = c ^ 2 * g x u v := by
    let b := finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    rw [riemannRicciContract_def]
    calc (∑ i, g x (cov.curvatureTensor x u (d i) (g.ricciOp cov x (b i))) v)
        = ∑ i, c * g x (cov.curvatureTensor x u (d i) (b i)) v :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hricOp (b i), map_smul, (g x).map_smul c _, _root_.smul_apply, smul_eq_mul]
      _ = c * ∑ i, g x (cov.curvatureTensor x (d i) u v) (b i) := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cov.curvatureTensor_antisymm x u (d i), LinearMap.neg_apply, map_neg,
            _root_.neg_apply, hcov.apply_curvatureTensor_eq_neg x (d i) u (b i) v,
            g.apply_comm x (b i)]
          ring
      _ = c * cov.ricciTensor x u v := by
          rw [ricciTensor_eq_metricTrace g cov x u v,
            metricTrace_eq_sum_dualBasis (g x).toBilinForm (g.nondegenerate x) _ b]
          rfl
      _ = c ^ 2 * g x u v := by rw [hRic x u v]; ring
  have hnsq : g.ricciNormSq cov x = 4 * c ^ 2 := by
    let b := finBasis ℝ (TangentSpace I x)
    rw [ricciNormSq_def, LinearMap.trace_eq_matrix_trace ℝ b]
    have hcomp : ∀ i, b.repr ((g.ricciOp cov x) ((g.ricciOp cov x) (b i))) i = c ^ 2 := fun i ↦ by
      rw [hricOp, hricOp, smul_smul, map_smul, FunLike.coe_smul, Pi.smul_apply,
        b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, ← sq]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      hcomp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h4, nsmul_eq_mul]
    ring
  rw [g.bachTensor_of_parallel_ricci cov x hNablaRic hNablaR u v, hR_all x, hRic x u v, hrr, hnsq]
  ring

end Bach

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 2. Four-Dimensional Minkowski Metric and Bach-Flat Witness -/

namespace PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

/-- The constant Minkowski bilinear form `-u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on `Fin 4 → ℝ`. -/
def minkowskiBilin4 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
          map_add' := fun v₁ v₂ ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring }
      map_add' := fun u₁ u₂ ↦ by ext v; simp; ring
      map_smul' := fun c u ↦ by ext v; simp; ring }

/-- Defining formula for `PseudoRiemannian.minkowskiBilin4`. -/
theorem minkowskiBilin4_def (u v : Fin 4 → ℝ) :
    minkowskiBilin4 u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by rfl

@[simp]
theorem minkowskiBilin4_apply (u v : Fin 4 → ℝ) :
    minkowskiBilin4 u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by rfl

/-- Standard four-dimensional Minkowski metric `ds² = -dt² + dx² + dy² + dz²` on `Fin 4 → ℝ`
with signature `(3, 1)` and convention `(-, +, +, +)`. -/
private def minkowskiMetric4 :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) where
  toContMDiffSection :=
    ⟨fun x : Fin 4 → ℝ ↦
        (minkowskiBilin4 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ),
      fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := minkowskiBilin4)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
              (fun y : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ]
                TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ) x₀)
              ⟨x, (minkowskiBilin4 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ]
                TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ)⟩).2 = minkowskiBilin4
            rw [hom_trivializationAt_apply]
            ext u v
            simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
              TangentBundle.symmL_model_space]
            let L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ := minkowskiBilin4 u
            change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] ℝ)
                (fun y : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ)
                x₀).continuousLinearMapAt ℝ x L) v = _
            have hx₂ : x ∈ (trivializationAt ((Fin 4 → ℝ) →L[ℝ] ℝ)
                (fun y : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ) x₀).baseSet := by
              simp [hom_trivializationAt_baseSet]
            rw [Trivialization.continuousLinearMapAt_apply,
              Trivialization.coe_linearMapAt_of_mem _ hx₂]
            dsimp only; rw [hom_trivializationAt_apply]
            simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
              TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
              Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
            rfl⟩
  symm _ := ⟨fun v w ↦ by
    let v' : Fin 4 → ℝ := v
    let w' : Fin 4 → ℝ := w
    change minkowskiBilin4 v' w' = minkowskiBilin4 w' v'
    simp only [minkowskiBilin4_apply]; ring⟩
  nondegenerate x := by
    have hsingle : ∀ (v : Fin 4 → ℝ) (j : Fin 4),
        minkowskiBilin4 v (Pi.single j 1) = if j = 0 then -v 0 else v j := fun v j ↦ by
      fin_cases j <;> simp [minkowskiBilin4_apply]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩ <;>
      refine funext fun i ↦ ?_
    · let v' : Fin 4 → ℝ := v
      have hi : minkowskiBilin4 v' (Pi.single i 1) = 0 :=
        hv (Pi.single i 1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
      rw [hsingle] at hi
      change v' i = (0 : Fin 4 → ℝ) i
      rw [Pi.zero_apply]
      split_ifs at hi with h0
      · subst h0; linarith
      · exact hi
    · let v' : Fin 4 → ℝ := v
      have hi : minkowskiBilin4 (Pi.single i 1) v' = 0 :=
        hv (Pi.single i 1 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
      have hcomm : minkowskiBilin4 (Pi.single i 1) v' = minkowskiBilin4 v' (Pi.single i 1) := by
        simp only [minkowskiBilin4_apply]; ring
      rw [hcomm, hsingle] at hi
      change v' i = (0 : Fin 4 → ℝ) i
      rw [Pi.zero_apply]
      split_ifs at hi with h0
      · subst h0; linarith
      · exact hi

@[local simp]
private theorem minkowskiMetric4_apply (x : Fin 4 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    minkowskiMetric4 x u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by rfl

/-- Four-dimensional Minkowski metric `minkowskiMetric4` has Lorentzian signature `(3, 1)`. -/
private theorem isLorentzianMetric_minkowskiMetric4 :
    IsLorentzianMetric 3 minkowskiMetric4 := by
  rw [isLorentzianMetric_iff]
  intro x
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ((QuadraticMap.sq (R := ℝ)).prod (QuadraticMap.sq (R := ℝ))).prod
      ((QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ))))
  let e₀ : (minkowskiMetric4 x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv :=
        { toFun := fun v ↦ (((v : Fin 4 → ℝ) 1, (v : Fin 4 → ℝ) 2),
            ((v : Fin 4 → ℝ) 3, (v : Fin 4 → ℝ) 0))
          invFun := fun p ↦ ![p.2.2, p.1.1, p.1.2, p.2.1]
          left_inv := fun v ↦ by
            refine funext fun i ↦ ?_
            fin_cases i <;> rfl
          right_inv := fun p ↦ by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
          map_add' := fun u v ↦ rfl
          map_smul' := fun c v ↦ rfl }
      map_app' := fun v ↦ by
        simp only [Q₀, QuadraticMap.prod_apply, _root_.neg_apply, QuadraticMap.sq_apply,
          ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinMap.toQuadraticMap_apply,
          minkowskiMetric4_apply]
        ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e₀⟩, QuadraticForm.sigPos_prod,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e₀⟩, QuadraticForm.sigNeg_prod,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]

/-- Non-vacuity witness for `bachTensor_eq_zero_of_ricciTensor_eq_smul`: on four-dimensional
Minkowski space `(Fin 4 → ℝ, minkowskiMetric4)`, its Levi-Civita connection has vanishing Ricci
tensor and vanishing Bach tensor everywhere. -/
private theorem exists_minkowski4_bachTensor_eq_zero :
    ∃ (cov : CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) → Type _))
      (_ : ContMDiffCovariantDerivative cov ∞),
      minkowskiMetric4.IsLeviCivitaConnection cov ∧
      (∀ x (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x), cov.ricciTensor x u v = 0) ∧
      (∀ x (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x), minkowskiMetric4.bachTensor cov x u v = 0) := by
  have : IsManifold 𝓘(ℝ, Fin 4 → ℝ) (minSmoothness ℝ 2) (Fin 4 → ℝ) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by norm_num)
  let cov : CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
      (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : (Fin 4 → ℝ) → Type _) :=
    minkowskiMetric4.leviCivitaConnection
  have hcov : minkowskiMetric4.IsLeviCivitaConnection cov :=
    minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection
  have hcov_sm : ContMDiffCovariantDerivative cov ∞ :=
    hcov.contMDiffCovariantDerivative le_rfl
  let Vconst : ∀ _ : Fin 4 → ℝ, Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y :=
    fun a _ ↦ a
  have hconst : ∀ a : Fin 4 → ℝ,
      ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞
        (fun y : Fin 4 → ℝ ↦ TotalSpace.mk' (Fin 4 → ℝ) y (Vconst a y)) :=
    fun a ↦ contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hcov_const : ∀ (v y u : Fin 4 → ℝ), cov (Vconst v) y (Vconst u y) = 0 := by
    intro v y u
    apply (minkowskiMetric4.nondegenerate y).1
    intro w
    let w' : Fin 4 → ℝ := w
    change minkowskiMetric4 y (cov (Vconst v) y (Vconst u y)) (Vconst w' y) = 0
    have htwo := minkowskiMetric4.two_apply_leviCivitaConnection_eq_koszul
      ((hconst u y).mdifferentiableAt (by simp))
      ((hconst v y).mdifferentiableAt (by simp))
      ((hconst w' y).mdifferentiableAt (by simp))
    have hlie : ∀ a b : Fin 4 → ℝ,
        mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (Vconst a) (Vconst b) y = 0 :=
      fun a b ↦ VectorField.mlieBracket_const_model_space a b y
    have hmc (a b : Fin 4 → ℝ) :
        (fun y ↦ minkowskiMetric4 y (Vconst a y) (Vconst b y)) = fun _ ↦ minkowskiBilin4 a b := rfl
    have hkos : minkowskiMetric4.koszul (Vconst u) (Vconst v) (Vconst w') y = 0 := by
      rw [minkowskiMetric4.koszul_apply, hmc v w', hmc w' u, hmc u v]
      simp only [mvfderiv_const, _root_.zero_apply, hlie, map_zero, sub_zero, add_zero]
    rw [hkos] at htwo
    linarith
  have hcurv : ∀ x : Fin 4 → ℝ, cov.curvatureTensor x = 0 := fun x ↦ by
    ext u v w
    let u' : Fin 4 → ℝ := u
    let v' : Fin 4 → ℝ := v
    let w' : Fin 4 → ℝ := w
    change cov.curvatureTensor x (Vconst u' x) (Vconst v' x) (Vconst w' x) = 0
    rw [cov.curvatureTensor_apply x (hconst u') (hconst v') (hconst w')]
    have h1 : (fun y ↦ cov (Vconst w') y (Vconst v' y)) = 0 :=
      funext fun y ↦ hcov_const w' y v'
    have h2 : (fun y ↦ cov (Vconst w') y (Vconst u' y)) = 0 :=
      funext fun y ↦ hcov_const w' y u'
    have hlie : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (Vconst u') (Vconst v') x = 0 :=
      VectorField.mlieBracket_const_model_space u' v' x
    rw [CovariantDerivative.curvatureOperator_apply, h1, h2, hlie, map_zero]
    simp
  have hric : ∀ x (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x), cov.ricciTensor x u v = 0 :=
    fun x u v ↦ by rw [cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x (hcurv x)]; rfl
  refine ⟨cov, hcov_sm, hcov, hric, fun x u v ↦ ?_⟩
  exact minkowskiMetric4.bachTensor_eq_zero_of_ricciTensor_eq_smul cov hcov
    (Module.finrank_fin_fun ℝ) 0 (fun y a c ↦ by simp [hric y a c]) u v

end PseudoRiemannian
