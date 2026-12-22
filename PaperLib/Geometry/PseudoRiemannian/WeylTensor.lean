/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic

import PaperLib.Geometry.PseudoRiemannian.Conformal.LanczosIdentity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Indefinite Weyl Tensor, Schouten Tensor, Dimension-Three Vanishing, and Petrov Type N

This module develops the conformal curvature decomposition (`Rm = W + P ⊙ g`), algebraic
symmetries, basis-free metric trace vanishing, three-dimensional Weyl vanishing, and
four-dimensional Lorentzian Petrov Type N geometry for smooth nondegenerate symmetric metrics
`g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature, without
`[RiemannianBundle]`.

## Main declarations

- `LinearMap.BilinForm.exists_pseudoOrthonormalBasis`,
  `LinearMap.eq_zero_of_sum_weighted_eq_zero_of_card_eq_three`,
  `LinearMap.BilinForm.metricTrace_kulkarniNomizu`: pseudo-orthonormal diagonalization, weighted
  3D trace-free curvature vanishing, and metric trace of a Kulkarni–Nomizu product.
- `PseudoRiemannian.riemannTensor`, `riemannTensor_def`, `riemannTensor_apply`,
  `riemannTensor_antisymm_first`, `riemannTensor_antisymm_last`, `riemannTensor_cyclic_eq_zero`,
  `riemannTensor_swap_pairs`, `ricciTensor_eq_metricTrace_riemannTensor`,
  `ricciTensor_eq_sum_pseudoOrthonormal_riemannTensor`.
- `PseudoRiemannian.schoutenTensor`, `schoutenTensor_def`, `schoutenTensor_apply`,
  `metricTrace_schoutenTensor`, `ricciTensor_eq_smul_schoutenTensor_add`, `schoutenTensor_isSymm`,
  `schoutenTensor_eq_zero_of_curvatureTensor_eq_zero`,
  `schoutenTensor_eq_of_curvatureTensor_eq_smul`.
- `PseudoRiemannian.weylTensor`, `weylTensor_def`, `weylTensor_apply`, `weylTensor_antisymm_first`,
  `weylTensor_antisymm_last`, `weylTensor_cyclic_eq_zero`, `weylTensor_swap_pairs`,
  `metricTrace_weylTensor_eq_zero`, `sum_pseudoOrthonormal_weylTensor_eq_zero`,
  `weylTensor_eq_zero_of_curvatureTensor_eq_zero`,
  `curvatureTensor_eq_zero_iff_weylTensor_eq_zero_and_schoutenTensor_eq_zero`,
  `weylTensor_eq_zero_of_finrank_le_one`, `weylTensor_eq_zero_of_curvatureTensor_eq_smul`,
  `weylTensor_eq_zero_of_finrank_eq_three`, `riemannTensor_eq_kulkarniNomizu_of_finrank_eq_three`,
  `weylTensor_eq_zero_of_nonnull_annihilator`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPetrovTypeNAt`, `IsPetrovTypeN`,
  `IsPetrovTypeNAt.weylTensor_ne_zero`, `IsPetrovTypeNAt.exists_smul_eq_of_isLorentzian`.
- `PseudoRiemannian.weylTensor_minkowskiMetric3_eq_zero`, `minkowskiMetric4`,
  `weylTensor_minkowskiMetric4_eq_zero`, `not_isPetrovTypeNAt_minkowskiMetric4`,
  `brinkmannMetric`, `isLorentzianMetric_brinkmannMetric`, `ricciTensor_brinkmannMetric_eq_zero`,
  `weylTensor_brinkmannMetric_apply`, `isPetrovTypeN_brinkmannMetric`.

## References

* Konstantin Osetrin, Altair Filippov, Evgeny Osetrin, *Exact models of pure radiation in R^2
  gravity for spatially homogeneous Shapovalov spacetimes type II*, arXiv:2012.08470 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Pseudo-Orthonormal Bases, Weighted 3D Vanishing, and Kulkarni–Nomizu Trace -/

namespace LinearMap

section WeightedDimThree

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

private theorem eq_zero_of_sum_weighted_fin3 (h2 : IsLeftRegular (2 : R))
    (e : Module.Basis (Fin 3) R M) (s : Fin 3 → R)
    (hs2 : ∀ i, s i * s i = 1) {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M →ₗ[R] R}
    (h₁ : ∀ x y z w, T x y z w = -T y x z w) (h₂ : ∀ x y z w, T x y z w = -T x y w z)
    (he : ∀ y z,
      s 0 * T (e 0) y z (e 0) + s 1 * T (e 1) y z (e 1) + s 2 * T (e 2) y z (e 2) = 0) :
    T = 0 := by
  replace h2 : ∀ a : R, a + a = 0 → a = 0 := fun a ha ↦
    h2 <| by simpa only [mul_zero, two_mul] using ha
  have hd₁ : ∀ x z w, T x x z w = 0 := fun x z w ↦ h2 _ (by linear_combination h₁ x x z w)
  have hd₂ : ∀ x y z, T x y z z = 0 := fun x y z ↦ h2 _ (by linear_combination h₂ x y z z)
  have hs : ∀ x y, T x y y x = T y x x y := fun x y ↦ by
    linear_combination h₁ x y y x - h₂ y x y x
  have r₀ := he (e 0) (e 0)
  have r₁ := he (e 1) (e 1)
  have r₂ := he (e 2) (e 2)
  simp only [hd₁, mul_zero, zero_add, add_zero] at r₀ r₁ r₂
  have h01_mul : 2 * (s 0 * s 1) * T (e 0) (e 1) (e 1) (e 0) = 0 := by
    linear_combination s 0 * r₀ + s 1 * r₁ - s 2 * r₂ +
      (s 0 * s 1) * hs (e 0) (e 1) + (s 0 * s 2) * hs (e 0) (e 2) +
      (s 1 * s 2) * hs (e 1) (e 2)
  have s₀₁ : T (e 0) (e 1) (e 1) (e 0) = 0 := h2 _ <| by
    linear_combination (s 0 * s 1) * h01_mul - 2 * T (e 0) (e 1) (e 1) (e 0) *
      (s 1 * s 1 * hs2 0 + hs2 1)
  have h02_mul : 2 * (s 0 * s 2) * T (e 0) (e 2) (e 2) (e 0) = 0 := by
    linear_combination s 0 * r₀ + s 2 * r₂ - s 1 * r₁ +
      (s 0 * s 1) * hs (e 0) (e 1) + (s 0 * s 2) * hs (e 0) (e 2) -
      (s 1 * s 2) * hs (e 1) (e 2)
  have s₀₂ : T (e 0) (e 2) (e 2) (e 0) = 0 := h2 _ <| by
    linear_combination (s 0 * s 2) * h02_mul - 2 * T (e 0) (e 2) (e 2) (e 0) *
      (s 2 * s 2 * hs2 0 + hs2 2)
  have s₁₂ : T (e 1) (e 2) (e 2) (e 1) = 0 := by
    have hmul : s 1 * T (e 1) (e 2) (e 2) (e 1) = 0 := by linear_combination r₂ - s 0 * s₀₂
    linear_combination s 1 * hmul - T (e 1) (e 2) (e 2) (e 1) * hs2 1
  have m₀₁ : T (e 2) (e 0) (e 1) (e 2) = 0 := by
    have hm := he (e 0) (e 1); simp only [hd₁, hd₂, mul_zero, zero_add] at hm
    linear_combination s 2 * hm - T (e 2) (e 0) (e 1) (e 2) * hs2 2
  have m₁₀ : T (e 2) (e 1) (e 0) (e 2) = 0 := by
    have hm := he (e 1) (e 0); simp only [hd₁, hd₂, mul_zero, zero_add] at hm
    linear_combination s 2 * hm - T (e 2) (e 1) (e 0) (e 2) * hs2 2
  have m₀₂ : T (e 1) (e 0) (e 2) (e 1) = 0 := by
    have hm := he (e 0) (e 2); simp only [hd₁, hd₂, mul_zero, zero_add, add_zero] at hm
    linear_combination s 1 * hm - T (e 1) (e 0) (e 2) (e 1) * hs2 1
  have m₂₀ : T (e 1) (e 2) (e 0) (e 1) = 0 := by
    have hm := he (e 2) (e 0); simp only [hd₁, hd₂, mul_zero, zero_add, add_zero] at hm
    linear_combination s 1 * hm - T (e 1) (e 2) (e 0) (e 1) * hs2 1
  have m₁₂ : T (e 0) (e 1) (e 2) (e 0) = 0 := by
    have hm := he (e 1) (e 2); simp only [hd₁, hd₂, mul_zero, add_zero] at hm
    linear_combination s 0 * hm - T (e 0) (e 1) (e 2) (e 0) * hs2 0
  have m₂₁ : T (e 0) (e 2) (e 1) (e 0) = 0 := by
    have hm := he (e 2) (e 1); simp only [hd₁, hd₂, mul_zero, add_zero] at hm
    linear_combination s 0 * hm - T (e 0) (e 2) (e 1) (e 0) * hs2 0
  clear he r₀ r₁ r₂ h01_mul h02_mul hs hs2
  refine e.ext fun i ↦ e.ext fun j ↦ e.ext fun k ↦ e.ext fun l ↦ ?_
  simp only [LinearMap.zero_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact hd₁ _ _ _
    | exact hd₂ _ _ _
    | assumption
    | rwa [h₁, neg_eq_zero]
    | rwa [h₂, neg_eq_zero]
    | rwa [h₁, h₂, neg_neg]

/-- A quadrilinear form `T` on a module with a basis `(bᵢ)` of three elements, antisymmetric in
its first and last pairs of arguments, whose `ε`-weighted contraction
`∑ i, ε i * T (b i) y z (b i)` vanishes for sign weights satisfying `ε i ^ 2 = 1`, is zero
whenever `2` is left regular on `R`. -/
theorem eq_zero_of_sum_weighted_eq_zero_of_card_eq_three (h2 : IsLeftRegular (2 : R))
    (b : Module.Basis ι R M) (hι : Fintype.card ι = 3) (ε : ι → R) (hε : ∀ i, ε i ^ 2 = 1)
    {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M →ₗ[R] R}
    (h₁ : ∀ x y z w, T x y z w = -T y x z w) (h₂ : ∀ x y z w, T x y z w = -T x y w z)
    (hT : ∀ y z, ∑ i, ε i * T (b i) y z (b i) = 0) : T = 0 := by
  let σ := Fintype.equivFinOfCardEq hι
  refine eq_zero_of_sum_weighted_fin3 h2 (b.reindex σ) (fun i ↦ ε (σ.symm i))
    (fun i ↦ by simpa only [sq] using hε (σ.symm i)) h₁ h₂ fun y z ↦ ?_
  rw [← Fin.sum_univ_three (fun i ↦ ε (σ.symm i) * T ((b.reindex σ) i) y z ((b.reindex σ) i)),
    ← hT y z]
  simp only [Module.Basis.reindex_apply]
  exact σ.symm.sum_comp (fun i ↦ ε i * T (b i) y z (b i))

end WeightedDimThree

namespace BilinForm

/-- **Pseudo-orthonormal basis existence**: every symmetric nondegenerate bilinear form `g` on a
finite-dimensional real vector space admits a basis `(bᵢ)` and sign vector `(εᵢ)` with
`ε i ^ 2 = 1` such that `g (b i) (b j) = if i = j then ε i else 0`. -/
theorem exists_pseudoOrthonormalBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (ε : Fin (Module.finrank ℝ V) → ℝ),
      (∀ i, ε i ^ 2 = 1) ∧ ∀ i j, g (b i) (b j) = if i = j then ε i else 0 :=
  exists_pseudoOrthonormal_basis hg hnd

/-- **Metric trace of a Kulkarni–Nomizu product**: contracting the first and fourth arguments of
`kulkarniNomizu P g` against a symmetric nondegenerate `g` yields
`(finrank - 2) * P u v + tr_g(P) * g u v`. -/
theorem metricTrace_kulkarniNomizu {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {g : LinearMap.BilinForm K V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) (P : LinearMap.BilinForm K V) (u v : V) :
    g.metricTrace hnd (((kulkarniNomizu P g).flip u).flip v) =
      ((Module.finrank K V : K) - 2) * P u v + g.metricTrace hnd P * g u v := by
  have _ := hg
  rw [metricTrace_eq_sum_dualBasis _ hnd _ (Module.finBasis K V)]
  exact sum_kulkarniNomizu_dualBasis g hnd P (Module.finBasis K V) u v

end BilinForm

end LinearMap

/-! ### 2. Indefinite Riemann, Schouten, and Weyl Curvature Tensors -/

namespace PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

section WeylCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The `(0, 4)` **Riemann curvature tensor** of `(g, cov)` at `x`, following Lee's convention
`Rm(u, v, w, z) = g(R(u, v)w, z)`. -/
@[expose] def riemannTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  ContMDiffNondegenerateMetric.riemannTensor g cov x

theorem riemannTensor_def (x : M) :
    riemannTensor g cov x =
      LinearMap.mk₂ ℝ
        (fun u v ↦ (g x).toBilinForm.compLeft (cov.curvatureTensor x u v))
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) :=
  ContMDiffNondegenerateMetric.riemannTensor_def g cov x

@[simp, grind =]
theorem riemannTensor_apply (x : M) (u v w z : TangentSpace I x) :
    riemannTensor g cov x u v w z = g x (cov.curvatureTensor x u v w) z :=
  ContMDiffNondegenerateMetric.riemannTensor_apply g cov x u v w z

/-- The lowered Riemann tensor is antisymmetric in its first pair of arguments. -/
theorem riemannTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    riemannTensor g cov x u v w z = -riemannTensor g cov x v u w z :=
  ContMDiffNondegenerateMetric.riemannTensor_antisymm_first g cov x u v w z

/-- For a torsion-free connection, the cyclic sum of the first three arguments of `riemannTensor`
vanishes (first Bianchi identity). -/
theorem riemannTensor_cyclic_eq_zero (ht : cov.torsion = 0)
    (x : M) (u v w z : TangentSpace I x) :
    riemannTensor g cov x u v w z + riemannTensor g cov x v w u z +
      riemannTensor g cov x w u v z = 0 :=
  ContMDiffNondegenerateMetric.riemannTensor_cyclic_eq_zero g cov ht x u v w z

/-- Basis-free Ricci contraction in terms of the `(0, 4)` Riemann tensor:
`Ric(u, v) = tr_g((w, z) ↦ Rm(w, u, v, z))`. -/
theorem ricciTensor_eq_metricTrace_riemannTensor (x : M) (u v : TangentSpace I x) :
    cov.ricciTensor x u v =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (((riemannTensor g cov x).flip u).flip v) := by
  have hflip : (((riemannTensor g cov x).flip u).flip v) =
      (g x).toBilinForm.compLeft (((cov.curvatureTensor x).flip u).flip v) := by
    ext a b
    exact g.riemannTensor_apply cov x a u v b
  rw [hflip]
  exact ricciTensor_eq_metricTrace g cov x u v

/-- Pseudo-orthonormal Ricci contraction in terms of `riemannTensor`:
`Ric(u, v) = ∑ i, ε i * Rm(b i, u, v, b i)`. -/
theorem ricciTensor_eq_sum_pseudoOrthonormal_riemannTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (u v : TangentSpace I x) :
    cov.ricciTensor x u v = ∑ i, ε i * riemannTensor g cov x (b i) u v (b i) := by
  simp_rw [riemannTensor_apply]
  exact ricciTensor_eq_sum_pseudoOrthonormal g cov x b ε hε hb u v

/-- The **Schouten tensor** `P = (n - 2)⁻¹ (Ric - (Scal / (2 (n - 1))) g)` of `(g, cov)` at `x`,
where `n = finrank ℝ (TangentSpace I x)`. -/
@[expose] def schoutenTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  ContMDiffNondegenerateMetric.schoutenTensor g cov x

theorem schoutenTensor_def (x : M) :
    schoutenTensor g cov x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
        (cov.ricciTensor x - (g.scalarCurvature cov x /
          (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) • (g x).toBilinForm) :=
  ContMDiffNondegenerateMetric.schoutenTensor_def g cov x

@[simp, grind =]
theorem schoutenTensor_apply (x : M) (u v : TangentSpace I x) :
    schoutenTensor g cov x u v =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
        (cov.ricciTensor x u v - g.scalarCurvature cov x /
          (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) * g x u v) :=
  ContMDiffNondegenerateMetric.schoutenTensor_apply g cov x u v

/-- Away from dimension `2`, the metric trace of the Schouten tensor equals `Scal / (2 (n - 1))`. -/
theorem metricTrace_schoutenTensor (x : M) (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (schoutenTensor g cov x) =
      g.scalarCurvature cov x / (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) :=
  ContMDiffNondegenerateMetric.metricTrace_schoutenTensor g cov x hn

/-- Away from dimension `2`, `Ric = (n - 2) P + tr_g(P) g`. -/
theorem ricciTensor_eq_smul_schoutenTensor_add (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    cov.ricciTensor x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) • schoutenTensor g cov x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (schoutenTensor g cov x) •
          (g x).toBilinForm :=
  ContMDiffNondegenerateMetric.ricciTensor_eq_smul_schoutenTensor_add g cov x hn

/-- A point with zero curvature tensor has zero Schouten tensor. -/
theorem schoutenTensor_eq_zero_of_curvatureTensor_eq_zero (x : M) (h : cov.curvatureTensor x = 0) :
    schoutenTensor g cov x = 0 :=
  ContMDiffNondegenerateMetric.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero g cov x h

/-- In dimension at least `3`, constant-curvature form `R(w, u)v = κ (g(u, v) w - g(w, v) u)`
gives Schouten tensor `P = (κ / 2) g`. -/
theorem schoutenTensor_eq_of_curvatureTensor_eq_smul (x : M) (κ : ℝ)
    (hn : 3 ≤ Module.finrank ℝ (TangentSpace I x))
    (h : ∀ w u v, cov.curvatureTensor x w u v = κ • (g x u v • w - g x w v • u)) :
    schoutenTensor g cov x = (κ / 2) • (g x).toBilinForm := by
  have hric : cov.ricciTensor x =
      (((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) * κ) • (g x).toBilinForm := by
    rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_sub x (κ • (g x).toBilinForm)
      (fun w u v ↦ by
        rw [h w u v]
        simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
          smul_sub, smul_smul]),
      smul_smul]
  have hscal : g.scalarCurvature cov x =
      (Module.finrank ℝ (TangentSpace I x) : ℝ) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) * κ := by
    rw [scalarCurvature_def, hric, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self]
    ring
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ (TangentSpace I x) := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 := by linarith
  ext u v
  simp only [schoutenTensor_apply, hric, hscal, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  field_simp; ring

/-- The **Weyl conformal curvature tensor** `W = Rm - P ⊙ g` of `(g, cov)` at `x`. -/
@[expose] def weylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  ContMDiffNondegenerateMetric.weylTensor g cov x

theorem weylTensor_def (x : M) :
    weylTensor g cov x =
      LinearMap.mk₂ ℝ
        (fun u v ↦ riemannTensor g cov x u v -
          LinearMap.BilinForm.kulkarniNomizu (schoutenTensor g cov x) (g x).toBilinForm u v)
        (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply]; ring)
        (fun _ _ _ ↦ by
          ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply]; ring)
        (fun _ _ _ ↦ by
          ext; simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
          ring) := by
  ext u v w z
  exact g.weylTensor_apply cov x u v w z

@[simp, grind =]
theorem weylTensor_apply (x : M) (u v w z : TangentSpace I x) :
    weylTensor g cov x u v w z =
      riemannTensor g cov x u v w z -
        LinearMap.BilinForm.kulkarniNomizu (schoutenTensor g cov x) (g x).toBilinForm u v w z :=
  ContMDiffNondegenerateMetric.weylTensor_apply g cov x u v w z

/-- The Weyl tensor is antisymmetric in its first pair of arguments. -/
theorem weylTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    weylTensor g cov x u v w z = -weylTensor g cov x v u w z :=
  ContMDiffNondegenerateMetric.weylTensor_antisymm_first g cov x u v w z

/-- Away from dimension `2`, the Weyl tensor is basis-freely trace-free:
`tr_g((w, z) ↦ W(w, u, v, z)) = 0`. -/
theorem metricTrace_weylTensor_eq_zero (x : M) (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2)
    (u v : TangentSpace I x) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (((weylTensor g cov x).flip u).flip v) = 0 :=
  ContMDiffNondegenerateMetric.metricTrace_weylTensor_eq_zero g cov x hn u v

/-- Away from dimension `2`, the Weyl tensor is trace-free in any pseudo-orthonormal basis:
`∑ i, ε i * W(b i, u, v, b i) = 0`. -/
theorem sum_pseudoOrthonormal_weylTensor_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (u v : TangentSpace I x) :
    ∑ i, ε i * weylTensor g cov x (b i) u v (b i) = 0 := by
  have h := ContMDiffNondegenerateMetric.metricTrace_weylTensor_eq_zero g cov x hn u v
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)] at h
  exact h

/-- A point with zero curvature tensor has zero Weyl tensor, in every dimension. -/
theorem weylTensor_eq_zero_of_curvatureTensor_eq_zero (x : M) (h : cov.curvatureTensor x = 0) :
    weylTensor g cov x = 0 :=
  ContMDiffNondegenerateMetric.weylTensor_eq_zero_of_curvatureTensor_eq_zero g cov x h

/-- The curvature tensor vanishes at `x` iff both the Weyl and Schouten tensors vanish at `x`,
using nondegeneracy of `g x`. -/
theorem curvatureTensor_eq_zero_iff_weylTensor_eq_zero_and_schoutenTensor_eq_zero (x : M) :
    cov.curvatureTensor x = 0 ↔ weylTensor g cov x = 0 ∧ schoutenTensor g cov x = 0 :=
  g.curvatureTensor_eq_zero_iff_weylTensor_eq_zero_and_schoutenTensor_eq_zero cov x

/-- On a manifold of tangent dimension at most `1`, the Weyl tensor of every smooth connection
vanishes. -/
theorem weylTensor_eq_zero_of_finrank_le_one (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) ≤ 1) : weylTensor g cov x = 0 :=
  weylTensor_eq_zero_of_curvatureTensor_eq_zero g cov x
    (cov.curvatureTensor_eq_zero_of_finrank_le_one x hdim)

/-- Away from dimension `2`, a point of constant sectional curvature
`R(w, u)v = κ (g(u, v) w - g(w, v) u)` has vanishing Weyl tensor. -/
theorem weylTensor_eq_zero_of_curvatureTensor_eq_smul (x : M) (κ : ℝ)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2)
    (h : ∀ w u v, cov.curvatureTensor x w u v = κ • (g x u v • w - g x w v • u)) :
    weylTensor g cov x = 0 := by
  rcases le_or_gt (Module.finrank ℝ (TangentSpace I x)) 1 with h1 | h3
  · exact weylTensor_eq_zero_of_finrank_le_one g cov x h1
  ext u v w z
  rw [weylTensor_apply, schoutenTensor_eq_of_curvatureTensor_eq_smul g cov x κ (by omega) h,
    riemannTensor_apply, h]
  simp only [LinearMap.BilinForm.kulkarniNomizu_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, map_smul, map_sub,
    smul_apply, sub_apply, LinearMap.zero_apply]
  ring

end WeylCore

section MetricCompatWeyl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- For a metric-compatible connection, `riemannTensor` is antisymmetric in its last pair of
arguments. -/
theorem riemannTensor_antisymm_last (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    riemannTensor g cov x u v w z = -riemannTensor g cov x u v z w :=
  hcov.riemannTensor_antisymm_last x u v w z

/-- For a metric-compatible torsion-free connection, `riemannTensor` is invariant under
interchanging the two pairs of arguments. -/
theorem riemannTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    riemannTensor g cov x u v w z = riemannTensor g cov x w z u v :=
  hcov.riemannTensor_swap_pairs ht x u v w z

/-- For a metric-compatible torsion-free connection, the Schouten tensor is symmetric. -/
theorem schoutenTensor_isSymm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) : (schoutenTensor g cov x).IsSymm :=
  hcov.schoutenTensor_isSymm ht x

/-- For a metric-compatible connection, the Weyl tensor is antisymmetric in its last pair of
arguments. -/
theorem weylTensor_antisymm_last (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    weylTensor g cov x u v w z = -weylTensor g cov x u v z w :=
  hcov.weylTensor_antisymm_last x u v w z

/-- For a metric-compatible torsion-free connection, the cyclic sum of the first three arguments of
the Weyl tensor vanishes. -/
theorem weylTensor_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    weylTensor g cov x u v w z + weylTensor g cov x v w u z +
      weylTensor g cov x w u v z = 0 :=
  hcov.weylTensor_cyclic_eq_zero ht x u v w z

/-- For a metric-compatible torsion-free connection, the Weyl tensor is invariant under
interchanging its two pairs of arguments. -/
theorem weylTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    weylTensor g cov x u v w z = weylTensor g cov x w z u v :=
  hcov.weylTensor_swap_pairs ht x u v w z

/-- **Three-dimensional Weyl vanishing (indefinite signature)**: in dimension `3`, the Weyl tensor
of any metric-compatible connection vanishes identically. -/
theorem weylTensor_eq_zero_of_finrank_eq_three
    (hcov : g.IsMetricCompatible cov) (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) = 3) :
    weylTensor g cov x = 0 := by
  obtain ⟨b, ε, hε, hb⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormalBasis (g.symm x) (g.nondegenerate x)
  exact LinearMap.eq_zero_of_sum_weighted_eq_zero_of_card_eq_three
    (two_ne_zero (α := ℝ)).isUnit.isRegular.left b (by simpa using hn) ε hε
    (weylTensor_antisymm_first g cov x) (weylTensor_antisymm_last hcov x)
    (sum_pseudoOrthonormal_weylTensor_eq_zero g cov x (by omega) b ε hε
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j))

/-- In dimension `3`, the `(0, 4)` Riemann tensor of any metric-compatible connection equals
`P ⊙ g`. -/
theorem riemannTensor_eq_kulkarniNomizu_of_finrank_eq_three
    (hcov : g.IsMetricCompatible cov) (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) = 3) (u v w z : TangentSpace I x) :
    riemannTensor g cov x u v w z =
      LinearMap.BilinForm.kulkarniNomizu (schoutenTensor g cov x) (g x).toBilinForm u v w z := by
  have h := weylTensor_eq_zero_of_finrank_eq_three hcov x hn
  rw [← sub_eq_zero, ← weylTensor_apply, h]
  simp only [LinearMap.zero_apply]

/-- **Four-dimensional non-null annihilator vanishing**: in dimension `4`, if a metric-compatible
torsion-free connection has a non-null vector `v` (`g x v v ≠ 0`) with `W(v, ·, ·, ·) = 0`, then
the Weyl tensor vanishes at `x`. -/
theorem weylTensor_eq_zero_of_nonnull_annihilator
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) = 4)
    {v : TangentSpace I x} (hv : g x v v ≠ 0)
    (hW : ∀ u w z, weylTensor g cov x v u w z = 0) :
    weylTensor g cov x = 0 := by
  let B := (g x).toBilinForm
  let K : Submodule ℝ (TangentSpace I x) := (Submodule.span ℝ {v}).orthogonalBilin B
  have hcompl : IsCompl (Submodule.span ℝ {v}) K :=
    LinearMap.BilinForm.isCompl_span_singleton_orthogonal hv
  have hfin_K : Module.finrank ℝ K = 3 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [finrank_span_singleton (fun hv0 ↦ hv (by simp [hv0])), hn] at hadd; omega
  let gK : LinearMap.BilinForm ℝ K := B.domRestrict₁₂ K K
  have hgK_nd : gK.Nondegenerate := by
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun ⟨k, hk⟩ hperp ↦ Subtype.ext ?_
    refine (g.nondegenerate x).1 k fun z ↦ ?_
    have hz_mem : z ∈ Submodule.span ℝ {v} ⊔ K := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨s, hs, t, htK, rfl⟩ := Submodule.mem_sup.mp hz_mem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have hkv : B k v = 0 := (g.symm x).eq v k ▸ hk v (Submodule.mem_span_singleton_self v)
    have hkt : B k t = 0 := hperp ⟨t, htK⟩
    simp only [map_add, map_smul, smul_eq_mul]; rw [hkv, hkt]; ring
  obtain ⟨bK, εK, hεK, hbK⟩ :=
    LinearMap.BilinForm.exists_pseudoOrthonormalBasis ⟨fun a b ↦ (g.symm x).eq a.val b.val⟩ hgK_nd
  let σK : Fin (Module.finrank ℝ K) ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by simp [hfin_K])
  let bK' : Module.Basis (Fin 3) ℝ K := bK.reindex σK
  let εK' : Fin 3 → ℝ := fun j ↦ εK (σK.symm j)
  have hεK' (j : Fin 3) : εK' j ^ 2 = 1 := hεK _
  have hbK' (i j : Fin 3) : gK (bK' i) (bK' j) = if i = j then εK' i else 0 := by
    simp only [bK', εK', Module.Basis.reindex_apply, hbK]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (σK.symm.injective h1))
    · exact False.elim (h1 (congrArg σK.symm h2))
    · rfl
  let w0 : ℝ := (Real.sqrt |g x v v|)⁻¹
  let e0 : TangentSpace I x := w0 • v
  let ε0 : ℝ := g x e0 e0
  have hε0 : ε0 ^ 2 = 1 := by
    have hsq : ε0 = g x v v / |g x v v| := by
      simp only [ε0, e0, w0, map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (abs_nonneg _), inv_mul_eq_div]
    rw [hsq]
    rcases hv.lt_or_gt with hlt | hgt
    · rw [abs_of_neg hlt, div_neg, div_self hv]; norm_num
    · rw [abs_of_pos hgt, div_self hv]; norm_num
  let u4 : Fin 4 → TangentSpace I x := Fin.cons e0 (fun j ↦ (bK' j : TangentSpace I x))
  have hortho_u4 : ∀ i j : Fin 4,
      g x (u4 i) (u4 j) = if i = j then (Fin.cons ε0 εK' : Fin 4 → ℝ) i else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [u4, ε0]
    · simp only [u4, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte, e0,
        map_smul]
      have hp : B v (bK' j') = 0 := (bK' j').property v (Submodule.mem_span_singleton_self v)
      change w0 * B v (bK' j') = 0; rw [hp, mul_zero]
    · simp only [u4, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte, e0, map_smul,
        smul_eq_mul]
      have hp : B (bK' i') v = 0 :=
        (g.symm x).eq v _ ▸ (bK' i').property v (Submodule.mem_span_singleton_self v)
      change w0 * B (bK' i') v = 0; rw [hp, mul_zero]
    · simp only [u4, Fin.cons_succ, Fin.succ_inj]
      exact hbK' i' j'
  have hli_u4 : LinearIndependent ℝ u4 := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hpair : g x (∑ j, c j • u4 j) (u4 i) = 0 := by simp [hc]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hortho_u4, mul_ite,
      mul_zero, Finset.sum_ite_eq'] at hpair
    have hne : (Fin.cons ε0 εK' : Fin 4 → ℝ) i ≠ 0 := by
      intro h0
      refine Fin.cases (fun h ↦ by simp only [Fin.cons_zero] at h; simp [h] at hε0)
        (fun j h ↦ by have hj := hεK' j; rw [Fin.cons_succ] at h; simp [h] at hj) i h0
    have hpair' : c i * (Fin.cons ε0 εK' : Fin 4 → ℝ) i = 0 := by simpa using hpair
    exact (mul_eq_zero.mp hpair').resolve_right hne
  let b4 : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli_u4 (by simp [hn])
  have hb4 (i : Fin 4) : b4 i = u4 i := by simp [b4]
  let WK : K →ₗ[ℝ] K →ₗ[ℝ] K →ₗ[ℝ] K →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun a b' ↦ LinearMap.mk₂ ℝ (fun c d ↦ weylTensor g cov x a b' c d)
      (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add])
      (fun _ _ _ ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul]))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  have hWK_sum (y z : K) : ∑ j : Fin 3, εK' j * WK (bK' j) y z (bK' j) = 0 := by
    have h4 := sum_pseudoOrthonormal_weylTensor_eq_zero g cov x (by omega) b4
      (Fin.cons ε0 εK' : Fin 4 → ℝ) (fun i ↦ Fin.cases hε0 hεK' i)
      (fun i j ↦ by rw [hb4 i, hb4 j]; exact hortho_u4 i j) y z
    rw [Fin.sum_univ_succ] at h4
    have h0 : weylTensor g cov x (b4 0) y z (b4 0) = 0 := by
      rw [hb4 0]
      change weylTensor g cov x e0 y z e0 = 0
      simp only [e0, map_smul, LinearMap.smul_apply, smul_eq_mul, hW, mul_zero]
    rw [h0, mul_zero, zero_add] at h4
    simpa only [hb4, u4, Fin.cons_succ, WK, LinearMap.mk₂_apply] using h4
  have hWK_zero : WK = 0 :=
    LinearMap.eq_zero_of_sum_weighted_eq_zero_of_card_eq_three
      (two_ne_zero (α := ℝ)).isUnit.isRegular.left bK' (by simp) εK' hεK'
      (fun a b' c d ↦ weylTensor_antisymm_first g cov x a b' c d)
      (fun a b' c d ↦ weylTensor_antisymm_last hcov x a b' c d) hWK_sum
  have hK_zero (a b' c d : TangentSpace I x) (ha : a ∈ K) (hb' : b' ∈ K)
      (hc : c ∈ K) (hd : d ∈ K) : weylTensor g cov x a b' c d = 0 := by
    simpa [WK] using congrArg (fun T ↦ T ⟨a, ha⟩ ⟨b', hb'⟩ ⟨c, hc⟩ ⟨d, hd⟩) hWK_zero
  have hW_v_left (a b' c d : TangentSpace I x) (ha : a ∈ Submodule.span ℝ {v}) :
      weylTensor g cov x a b' c d = 0 := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha; simp [hW]
  have hW_v_second (a b' c d : TangentSpace I x) (hb' : b' ∈ Submodule.span ℝ {v}) :
      weylTensor g cov x a b' c d = 0 := by
    rw [weylTensor_antisymm_first g cov x a b' c d, hW_v_left b' a c d hb', neg_zero]
  have hW_v_third (a b' c d : TangentSpace I x) (hc : c ∈ Submodule.span ℝ {v}) :
      weylTensor g cov x a b' c d = 0 := by
    rw [weylTensor_swap_pairs hcov ht x a b' c d, hW_v_left c d a b' hc]
  have hW_v_fourth (a b' c d : TangentSpace I x) (hd : d ∈ Submodule.span ℝ {v}) :
      weylTensor g cov x a b' c d = 0 := by
    rw [weylTensor_antisymm_last hcov x a b' c d, hW_v_third a b' d c hd, neg_zero]
  ext u₁ u₂ u₃ u₄'
  have decomp (z : TangentSpace I x) :
      ∃ z₁ ∈ Submodule.span ℝ {v}, ∃ z₂ ∈ K, z = z₁ + z₂ := by
    have hz : z ∈ Submodule.span ℝ {v} ⊔ K := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨z₁, hz₁, z₂, hz₂, hzeq⟩ := Submodule.mem_sup.mp hz
    exact ⟨z₁, hz₁, z₂, hz₂, hzeq.symm⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := decomp u₁
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := decomp u₂
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := decomp u₃
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := decomp u₄'
  simp only [map_add, LinearMap.add_apply, LinearMap.zero_apply]
  rw [hW_v_fourth a₂ b₂ c₂ d₁ hd₁, hK_zero a₂ b₂ c₂ d₂ ha₂ hb₂ hc₂ hd₂]
  simp [hW_v_left a₁ _ _ _ ha₁, hW_v_second a₂ b₁ _ _ hb₁, hW_v_third a₂ b₂ c₁ _ hc₁]

end MetricCompatWeyl

end PseudoRiemannian

/-! ### 3. Petrov Type N and Lorentzian Null Annihilator Uniqueness -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section PetrovTypeN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- `(g, cov)` is **Petrov Type N at `x`** if the Weyl tensor at `x` is nonzero and admits a
nonzero null vector `k` (a quadruple principal null direction) annihilating `W(k, ·, ·, ·)`. -/
def IsPetrovTypeNAt (x : M) : Prop :=
  g.weylTensor cov x ≠ 0 ∧
    ∃ k : TangentSpace I x, k ≠ 0 ∧ g x k k = 0 ∧ ∀ u v w, g.weylTensor cov x k u v w = 0

theorem isPetrovTypeNAt_def (x : M) :
    g.IsPetrovTypeNAt cov x ↔ g.weylTensor cov x ≠ 0 ∧
      ∃ k : TangentSpace I x, k ≠ 0 ∧ g x k k = 0 ∧
        ∀ u v w, g.weylTensor cov x k u v w = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPetrovTypeNAt_iff (x : M) :
    g.IsPetrovTypeNAt cov x ↔ g.weylTensor cov x ≠ 0 ∧
      ∃ k : TangentSpace I x, k ≠ 0 ∧ g x k k = 0 ∧
        ∀ u v w, g.weylTensor cov x k u v w = 0 :=
  Iff.rfl

/-- `(g, cov)` is everywhere **Petrov Type N** on `M` if it is Petrov Type N at every `x : M`. -/
def IsPetrovTypeN : Prop := ∀ x : M, g.IsPetrovTypeNAt cov x

theorem isPetrovTypeN_def : g.IsPetrovTypeN cov ↔ ∀ x : M, g.IsPetrovTypeNAt cov x := Iff.rfl

@[simp, grind =]
theorem isPetrovTypeN_iff : g.IsPetrovTypeN cov ↔ ∀ x : M, g.IsPetrovTypeNAt cov x := Iff.rfl

variable {g cov}

theorem IsPetrovTypeNAt.weylTensor_ne_zero {x : M} (h : g.IsPetrovTypeNAt cov x) :
    g.weylTensor cov x ≠ 0 := h.1

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
private theorem pos_of_ortho_timelike_at {n : ℕ} {x : M}
    (hsig : g.signature x = (n, 1)) {T u : TangentSpace I x}
    (hT : g x T T < 0) (hu : g x T u = 0) (hu0 : u ≠ 0) : 0 < g x u u := by
  have hsig1 : sigNeg (g x).toBilinForm.toQuadraticMap = 1 := by
    rw [← ContMDiffNondegenerateMetric.signature_snd g x, hsig]
  have hnonneg : ∀ w : TangentSpace I x, g x T w = 0 → 0 ≤ g x w w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    have hortho : (g x).toBilinForm.iIsOrtho (![T, w] : Fin 2 → TangentSpace I x) := by
      rw [LinearMap.BilinForm.iIsOrtho_def]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hw
      · rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]; exact hw
      · exact (hij rfl).elim
    have hneg : ∀ i : Fin 2, (g x).toBilinForm (![T, w] i) (![T, w] i) < 0 := by
      intro i; fin_cases i <;> assumption
    have hcard := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      (g x).toBilinForm hortho hneg
    rw [Fintype.card_fin, hsig1] at hcard
    omega
  refine lt_of_le_of_ne (hnonneg u hu) fun hzero ↦ ?_
  have huu : g x u u = 0 := hzero.symm
  have hortho_perp : ∀ w : TangentSpace I x, g x T w = 0 → g x u w = 0 := by
    intro w hw; by_contra huw
    set t : ℝ := -(g x w w + 1) / (2 * g x u w)
    have hperp : g x T (t • u + w) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero]
    have hval := hnonneg (t • u + w) hperp
    have hexpand : g x (t • u + w) (t • u + w) = 2 * t * g x u w + g x w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, huu, g.apply_comm x w u]
      ring
    rw [hexpand] at hval
    have hcalc : 2 * t * g x u w + g x w w = -1 := by dsimp only [t]; field_simp [huw]; ring
    linarith
  have hall : ∀ v : TangentSpace I x, (g x).toBilinForm u v = 0 := by
    intro v
    set α : ℝ := g x T v / g x T T
    set w : TangentSpace I x := v - α • T
    have hw : g x T w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul, α, div_mul_cancel₀ _ hT.ne, sub_self]
    have hv : v = α • T + w := by simp [w]
    rw [ContinuousLinearMap.toBilinForm_apply, hv, map_add, map_smul, smul_eq_mul,
      g.apply_comm x u T, hu, hortho_perp w hw, mul_zero, add_zero]
  exact hu0 ((g.nondegenerate x).1 u hall)

/-- **Uniqueness of the principal null direction in Petrov Type N**: at a four-dimensional
Lorentzian point (`g.signature x = (n, 1)`) where `(g, cov)` is Petrov Type N (with `cov`
metric-compatible and torsion-free), any two nonzero null annihilators of `W` are nonzero scalar
multiples of each other. -/
theorem IsPetrovTypeNAt.exists_smul_eq_of_isLorentzian
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) {x : M}
    (hN : g.IsPetrovTypeNAt cov x) {n : ℕ} (hsig : g.signature x = (n, 1))
    (hdim : Module.finrank ℝ (TangentSpace I x) = 4)
    {k₁ k₂ : TangentSpace I x} (hk₁0 : k₁ ≠ 0) (hk₁ : g x k₁ k₁ = 0)
    (hW₁ : ∀ u v w, g.weylTensor cov x k₁ u v w = 0)
    (hk₂0 : k₂ ≠ 0) (hk₂ : g x k₂ k₂ = 0)
    (hW₂ : ∀ u v w, g.weylTensor cov x k₂ u v w = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ k₂ = c • k₁ := by
  by_cases hpair : g x k₁ k₂ = 0
  · have hsig1 : sigNeg (g x).toBilinForm.toQuadraticMap = 1 := by
      rw [← ContMDiffNondegenerateMetric.signature_snd g x, hsig]
    have htimelike : ∃ T : TangentSpace I x, g x T T < 0 := by
      by_contra hnone
      push Not at hnone
      have hzero : sigNeg (g x).toBilinForm.toQuadraticMap = 0 :=
        (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 hnone
      omega
    obtain ⟨T, hT⟩ := htimelike
    have hTk₁ : g x T k₁ ≠ 0 := fun hzero ↦ by
      have hpos := pos_of_ortho_timelike_at hsig hT hzero hk₁0; linarith
    have hTk₂ : g x T k₂ ≠ 0 := fun hzero ↦ by
      have hpos := pos_of_ortho_timelike_at hsig hT hzero hk₂0; linarith
    let w : TangentSpace I x := g x T k₂ • k₁ - g x T k₁ • k₂
    have hw_perp : g x T w = 0 := by simp only [w, map_sub, map_smul, smul_eq_mul]; ring
    have hw_null : g x w w = 0 := by
      simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hk₁, hk₂, hpair,
        g.apply_comm x k₂ k₁]
      ring
    have hw0 : w = 0 := by
      by_contra hne
      have hpos := pos_of_ortho_timelike_at hsig hT hw_perp hne; linarith
    have heq : g x T k₂ • k₁ = g x T k₁ • k₂ := sub_eq_zero.mp hw0
    refine ⟨g x T k₂ / g x T k₁, div_ne_zero hTk₂ hTk₁, ?_⟩
    rw [div_eq_inv_mul, mul_smul, heq, inv_smul_smul₀ hTk₁]
  · exfalso
    have hnonnull : g x (k₁ + k₂) (k₁ + k₂) ≠ 0 := by
      have hexp : g x (k₁ + k₂) (k₁ + k₂) = 2 * g x k₁ k₂ := by
        simp only [map_add, add_apply, hk₁, hk₂, g.apply_comm x k₂ k₁]; ring
      rw [hexp]; exact mul_ne_zero two_ne_zero hpair
    have hW_sum : ∀ u v w, PseudoRiemannian.weylTensor g cov x (k₁ + k₂) u v w = 0 :=
      fun u v w ↦ by
        simp only [PseudoRiemannian.weylTensor, map_add, LinearMap.add_apply, hW₁ u v w,
          hW₂ u v w, add_zero]
    exact hN.weylTensor_ne_zero
      (PseudoRiemannian.weylTensor_eq_zero_of_nonnull_annihilator hcov ht x hdim hnonnull hW_sum)

end PetrovTypeN

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 4. Genuine Non-Vacuity and Separation Witnesses -/

namespace PseudoRiemannian

open TauCeti TauCeti.Manifold

section FlatWitnesses

/-- In `3` dimensions, the Weyl tensor of `minkowskiMetric3` vanishes identically for its
Levi-Civita connection. -/
theorem weylTensor_minkowskiMetric3_eq_zero (x : EuclideanSpace ℝ (Fin 3)) :
    weylTensor minkowskiMetric3 minkowskiMetric3.leviCivitaConnection x = 0 :=
  weylTensor_eq_zero_of_finrank_eq_three
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible x
    finrank_euclideanSpace_fin

/-- The continuous Minkowski bilinear form `-u₀ v₀ + u₁ v₁ + u₂ v₂ + u₃ v₃` on
`EuclideanSpace ℝ (Fin 4)` (signature `(3, 1)`). -/
def minkowskiBilin4CLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -(EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
    (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) +
    (EuclideanSpace.proj 3).smulRight (EuclideanSpace.proj 3)

@[simp, grind =]
theorem minkowskiBilin4CLM_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    minkowskiBilin4CLM u v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [minkowskiBilin4CLM, add_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.proj]
  rfl

theorem minkowskiBilin4_isSymm : minkowskiBilin4CLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiBilin4CLM_apply]; ring⟩

theorem minkowskiBilin4_nondegenerate : minkowskiBilin4CLM.toBilinForm.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v, minkowskiBilin4CLM.toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i; have hi := hu (b i)
    fin_cases i
    · have h0 : -(u 0) = 0 := by simpa [b, minkowskiBilin4CLM_apply] using hi
      exact by simpa using (neg_eq_zero.mp h0)
    all_goals simpa [b, minkowskiBilin4CLM_apply] using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [minkowskiBilin4_isSymm.eq]; exact hv u⟩

/-- Flat four-dimensional Minkowski metric on `EuclideanSpace ℝ (Fin 4)` via
`constNondegenerateMetric` (signature `(3, 1)`). -/
def minkowskiMetric4 :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) :=
  constNondegenerateMetric minkowskiBilin4CLM minkowskiBilin4_isSymm minkowskiBilin4_nondegenerate

/-- Smoothness instance for the Levi-Civita connection of `minkowskiMetric4`. -/
instance instContMDiffCovariantDerivativeMinkowskiMetric4 :
    ContMDiffCovariantDerivative minkowskiMetric4.leviCivitaConnection ∞ :=
  minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

@[simp, grind =]
theorem minkowskiMetric4_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4 x u v =
      minkowskiBilin4CLM (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x u)
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x v) := by rfl

/-- `minkowskiMetric4` has Lorentzian signature `(3, 1)` everywhere. -/
theorem isLorentzianMetric_minkowskiMetric4 : IsLorentzianMetric 3 minkowskiMetric4 := by
  rw [isLorentzianMetric_iff]
  intro x
  let Φ₀ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 3 ⊕ Fin 1 → ℝ) :=
    { toFun := fun v ↦ Sum.elim (fun j : Fin 3 ↦ v j.succ) (fun _ ↦ v 0)
      invFun := fun p ↦ (WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (Fin.cons (p (Sum.inr 0)) (fun j : Fin 3 ↦ p (Sum.inl j)))
      left_inv := fun v ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun p ↦ by ext s; rcases s with j | j <;> [skip; fin_cases j] <;> simp
      map_add' := fun u v ↦ by ext s; rcases s with j | j <;> simp
      map_smul' := fun c v ↦ by ext s; rcases s with j | j <;> simp }
  let e : (minkowskiMetric4 x).toBilinForm.toQuadraticMap.IsometryEquiv
      (QuadraticForm.realSignatureForm 3 1) :=
    { toLinearEquiv :=
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).toLinearEquiv.trans Φ₀
      map_app' := fun v ↦ by
        dsimp only [Φ₀, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply, QuadraticForm.realSignatureForm_apply]
        rw [minkowskiMetric4_apply, minkowskiBilin4CLM_apply]
        simp [Fin.sum_univ_three]
        ring }
  have hnd : (minkowskiMetric4 x).toBilinForm.toQuadraticMap.Nondegenerate :=
    (minkowskiMetric4.nondegenerate x).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (minkowskiMetric4.symm x))
  have hsig :=
    (QuadraticForm.equivalent_realSignatureForm_iff_sigPos_eq_and_sigNeg_eq hnd 3 1).1 ⟨e⟩
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hsig.1
  · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hsig.2

/-- Every constant nondegenerate metric on a finite-dimensional real inner-product space has
vanishing Weyl tensor. -/
theorem weylTensor_constNondegenerateMetric_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    (x : E) :
    weylTensor (constNondegenerateMetric B hsymm hnd)
      (constNondegenerateMetric B hsymm hnd).leviCivitaConnection x = 0 := by
  let g := constNondegenerateMetric B hsymm hnd
  have hcurv : g.leviCivitaConnection.curvatureTensor x = 0 := by
    have hcongr := CovariantDerivative.curvatureTensor_congr
      (cov := g.leviCivitaConnection)
      (cov' := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E)
      (fun σ hσ y ↦ ContinuousLinearMap.ext
        (leviCivitaConnection_constNondegenerateMetric_apply B hsymm hnd
          (hσ.mdifferentiable (by simp) y))) x
    rw [hcongr, curvatureTensor_leviCivitaConnection_model_space]
  exact weylTensor_eq_zero_of_curvatureTensor_eq_zero g g.leviCivitaConnection x hcurv

/-- Every constant nondegenerate metric fails `IsPetrovTypeNAt` at every point. -/
theorem not_isPetrovTypeNAt_constNondegenerateMetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    (x : E) :
    ¬ (constNondegenerateMetric B hsymm hnd).IsPetrovTypeNAt
      (constNondegenerateMetric B hsymm hnd).leviCivitaConnection x := fun hN ↦
  hN.weylTensor_ne_zero (weylTensor_constNondegenerateMetric_eq_zero B hsymm hnd x)

/-- Flat 4D Minkowski space has vanishing Weyl tensor and is not Petrov Type N. -/
theorem weylTensor_minkowskiMetric4_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    weylTensor minkowskiMetric4 minkowskiMetric4.leviCivitaConnection x = 0 :=
  weylTensor_constNondegenerateMetric_eq_zero minkowskiBilin4CLM minkowskiBilin4_isSymm
    minkowskiBilin4_nondegenerate x

/-- Flat 4D Minkowski space is not Petrov Type N at any point. -/
theorem not_isPetrovTypeNAt_minkowskiMetric4 (x : EuclideanSpace ℝ (Fin 4)) :
    ¬ minkowskiMetric4.IsPetrovTypeNAt minkowskiMetric4.leviCivitaConnection x :=
  not_isPetrovTypeNAt_constNondegenerateMetric minkowskiBilin4CLM minkowskiBilin4_isSymm
    minkowskiBilin4_nondegenerate x

end FlatWitnesses

section BrinkmannWitness

/-- Coordinate projection on `Fin 4 → ℝ`. -/
@[expose] def projF4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

@[simp]
private theorem projF4_apply (i : Fin 4) (v : Fin 4 → ℝ) : projF4 i v = v i := rfl

/-- The Brinkmann pp-wave bilinear form on `Fin 4 → ℝ` at `x`:
`g_x(u, v) = ((x 2)^2 - (x 3)^2) u₀ v₀ + u₀ v₁ + u₁ v₀ + u₂ v₂ + u₃ v₃`. -/
def brinkmannBilin (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ((x 2) ^ 2 - (x 3) ^ 2) • (projF4 0).smulRight (projF4 0) +
    ((projF4 0).smulRight (projF4 1) + (projF4 1).smulRight (projF4 0) +
      (projF4 2).smulRight (projF4 2) + (projF4 3).smulRight (projF4 3))

@[simp, grind =]
theorem brinkmannBilin_apply (x u v : Fin 4 → ℝ) :
    brinkmannBilin x u v =
      ((x 2) ^ 2 - (x 3) ^ 2) * (u 0 * v 0) + u 0 * v 1 + u 1 * v 0 + u 2 * v 2 + u 3 * v 3 := by
  simp only [brinkmannBilin, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, projF4_apply]
  ring

theorem contDiff_brinkmannBilin : ContDiff ℝ ∞ brinkmannBilin := by
  have h2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2
  have h3 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 3) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3
  exact (((h2.pow 2).sub (h3.pow 2)).smul contDiff_const).add contDiff_const

theorem brinkmannBilin_isSymm (x : Fin 4 → ℝ) :
    (brinkmannBilin x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, brinkmannBilin_apply]; ring⟩

theorem brinkmannBilin_nondegenerate (x : Fin 4 → ℝ) :
    (brinkmannBilin x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : Fin 4 → ℝ, (∀ v, (brinkmannBilin x).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    have h1 : u 0 = 0 := by simpa [brinkmannBilin_apply] using hu (Pi.single 1 1)
    have h2 : u 2 = 0 := by simpa [brinkmannBilin_apply] using hu (Pi.single 2 1)
    have h3 : u 3 = 0 := by simpa [brinkmannBilin_apply] using hu (Pi.single 3 1)
    have h0 : u 1 = 0 := by
      have hp := hu (Pi.single 0 1)
      simp only [ContinuousLinearMap.toBilinForm_apply, brinkmannBilin_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), mul_one, mul_zero, add_zero, h1] at hp
      linarith
    ext i; fin_cases i <;> assumption
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(brinkmannBilin_isSymm x).eq]; exact hv u⟩

/-- The **4D Brinkmann pp-wave metric** on `Fin 4 → ℝ` with profile `H(x) = (x 2)² - (x 3)²`,
packaged as a smooth symmetric nondegenerate metric. -/
def brinkmannMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) where
  toContMDiffSection :=
    ⟨fun x ↦ brinkmannBilin x, by
      intro x₀
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id, contDiff_brinkmannBilin.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)⟩
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ := brinkmannBilin x u
      change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] ℝ)
        (fun y ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ) x₀).continuousLinearMapAt
        ℝ x L) v = brinkmannBilin x u v
      rw [Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ (by simp)]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm := brinkmannBilin_isSymm
  nondegenerate := brinkmannBilin_nondegenerate

/-- Smoothness instance for the Levi-Civita connection of `brinkmannMetric`. -/
instance instContMDiffCovariantDerivativeBrinkmannMetric :
    ContMDiffCovariantDerivative brinkmannMetric.leviCivitaConnection ∞ :=
  brinkmannMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

@[simp, grind =]
theorem brinkmannMetric_apply (x : Fin 4 → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    brinkmannMetric x u v =
      let u' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x u
      let v' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v
      ((x 2) ^ 2 - (x 3) ^ 2) * (u' 0 * v' 0) +
        u' 0 * v' 1 + u' 1 * v' 0 + u' 2 * v' 2 + u' 3 * v' 3 :=
  brinkmannBilin_apply x (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x u)
    (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v)

/-- `brinkmannMetric` has Lorentzian signature `(3, 1)` everywhere on `Fin 4 → ℝ`. -/
theorem isLorentzianMetric_brinkmannMetric : IsLorentzianMetric 3 brinkmannMetric := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : Fin 4 → ℝ)) ?_
  let Φ₀ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 3 ⊕ Fin 1 → ℝ) :=
    { toFun := fun v ↦ Sum.elim (![(v 0 + 2 * v 1) / 2, v 2, v 3]) (fun _ ↦ (v 0 - 2 * v 1) / 2)
      invFun := fun p ↦
        ![p (Sum.inl 0) + p (Sum.inr 0), (p (Sum.inl 0) - p (Sum.inr 0)) / 2,
          p (Sum.inl 1), p (Sum.inl 2)]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p ↦ by
        ext s; rcases s with j | j
        · fin_cases j <;> simp; ring
        · fin_cases j; simp; ring
      map_add' := fun u v ↦ by
        ext s; rcases s with j | j
        · fin_cases j <;> simp; ring
        · fin_cases j; simp; ring
      map_smul' := fun c v ↦ by
        ext s; rcases s with j | j
        · fin_cases j <;> simp; ring
        · fin_cases j; simp; ring }
  let e : (brinkmannMetric (0 : Fin 4 → ℝ)).toBilinForm.toQuadraticMap.IsometryEquiv
      (QuadraticForm.realSignatureForm 3 1) :=
    { toLinearEquiv := (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) 0).toLinearEquiv.trans Φ₀
      map_app' := fun v ↦ by
        dsimp only [Φ₀, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply, QuadraticForm.realSignatureForm_apply]
        rw [brinkmannMetric_apply]
        simp [Fin.sum_univ_three]
        ring }
  have hnd : (brinkmannMetric (0 : Fin 4 → ℝ)).toBilinForm.toQuadraticMap.Nondegenerate :=
    (brinkmannMetric.nondegenerate 0).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (brinkmannMetric.symm 0))
  have hsig :=
    (QuadraticForm.equivalent_realSignatureForm_iff_sigPos_eq_and_sigNeg_eq hnd 3 1).1 ⟨e⟩
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hsig.1
  · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hsig.2

/-- Coordinate Christoffel symbols `Γ_x(u, v)` of the 4D Brinkmann pp-wave metric. -/
@[expose] def brinkmannGamma (x u v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, (x 2 * u 2 - x 3 * u 3) * v 0 + (x 2 * v 2 - x 3 * v 3) * u 0,
    -(x 2 * u 0 * v 0), x 3 * u 0 * v 0]

@[simp] private theorem brinkmannGamma_zero (x u v : Fin 4 → ℝ) :
    brinkmannGamma x u v 0 = 0 := rfl

@[simp] private theorem brinkmannGamma_one (x u v : Fin 4 → ℝ) :
    brinkmannGamma x u v 1 = (x 2 * u 2 - x 3 * u 3) * v 0 + (x 2 * v 2 - x 3 * v 3) * u 0 := rfl

@[simp] private theorem brinkmannGamma_two (x u v : Fin 4 → ℝ) :
    brinkmannGamma x u v 2 = -(x 2 * u 0 * v 0) := rfl

@[simp] private theorem brinkmannGamma_three (x u v : Fin 4 → ℝ) :
    brinkmannGamma x u v 3 = x 3 * u 0 * v 0 := rfl

private theorem hasFDerivAt_brinkmannBilin_apply (x v w : Fin 4 → ℝ) :
    HasFDerivAt (fun y ↦ brinkmannBilin y v w)
      ((2 * x 2 * v 0 * w 0) • projF4 2 - (2 * x 3 * v 0 * w 0) • projF4 3) x := by
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2) (projF4 2) x := (projF4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 3) (projF4 3) x := (projF4 3).hasFDerivAt
  have h2sq := (hasDerivAt_pow 2 (x 2)).comp_hasFDerivAt x h2
  have h3sq := (hasDerivAt_pow 2 (x 3)).comp_hasFDerivAt x h3
  have hd := ((h2sq.sub h3sq).mul_const (v 0 * w 0)).add_const
    (v 0 * w 1 + v 1 * w 0 + v 2 * w 2 + v 3 * w 3)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_) |>.congr_fderiv ?_
  · simp only [Function.comp_def, Pi.sub_apply, brinkmannBilin_apply]; ring
  · ext z; simp only [sub_apply, smul_apply, smul_eq_mul, projF4_apply]; ring

private theorem mvfderiv_brinkmannMetric_apply
    {Y : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y} {x : Fin 4 → ℝ}
    (hfY : DifferentiableAt ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y (Y y)) x)
    (u a : Fin 4 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
        (fun y ↦ brinkmannMetric y (Y y) ((tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y).symm a))
        x ((tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm u) =
      (2 * x 2 * u 2 - 2 * x 3 * u 3) *
          (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x (Y x) 0) * a 0 +
        brinkmannBilin x
          (fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y (Y y)) x u) a := by
  let W : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y (Y y)
  have hB : HasFDerivAt brinkmannBilin (fderiv ℝ brinkmannBilin x) x :=
    (contDiff_brinkmannBilin.differentiable (by simp) x).hasFDerivAt
  have hBa := (hB.clm_apply hfY.hasFDerivAt).clm_apply (hasFDerivAt_const a x)
  have hBx : HasFDerivAt (fun y ↦ brinkmannBilin y (W x) a)
      (((fderiv ℝ brinkmannBilin x).flip (W x)).flip a) x := by
    simpa using ((hB.clm_apply (hasFDerivAt_const (W x) x)).clm_apply (hasFDerivAt_const a x))
  have hfB := (hasFDerivAt_brinkmannBilin_apply x (W x) a).fderiv
  have hveq : (fderiv ℝ brinkmannBilin x u) (W x) a =
      (2 * x 2 * W x 0 * a 0) * u 2 - (2 * x 3 * W x 0 * a 0) * u 3 := by
    have h := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L u) (hBx.fderiv.symm.trans hfB)
    simpa [projF4_apply] using h
  have hfun :
      (fun y ↦ brinkmannMetric y (Y y) ((tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y).symm a)) =
        fun y ↦ brinkmannBilin y (W y) a :=
    funext fun y ↦ by rw [brinkmannMetric_apply, brinkmannBilin_apply]; simp [W]
  rw [hfun, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun y ↦ brinkmannBilin y (W y) a) x u = _
  rw [hBa.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero]
  rw [hveq]
  ring

/-- Explicit formula for the Levi-Civita connection of `brinkmannMetric` on differentiable vector
fields: `(∇_u Y)(x) = DY_x(u) + brinkmannGamma x u (Y x)`. -/
theorem leviCivitaConnection_brinkmannMetric_apply
    {Y : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x} {x : Fin 4 → ℝ}
    (hY : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℝ) y (Y y)) x)
    (u : Fin 4 → ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x
        (brinkmannMetric.leviCivitaConnection Y x
          ((tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm u)) =
      fderiv ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y (Y y)) x u +
        brinkmannGamma x u (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x (Y x)) := by
  let g := brinkmannMetric
  let e (y : Fin 4 → ℝ) := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y
  let W : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y ↦ e y (Y y)
  let C (a : Fin 4 → ℝ) : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y :=
    fun y ↦ (e y).symm a
  have hC (a : Fin 4 → ℝ) : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℝ) y (C a y)) x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiable (by simp) x
  have hfY : DifferentiableAt ℝ W x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  rw [← sub_eq_zero]
  refine brinkmannBilin_nondegenerate x |>.1 _ fun z ↦ ?_
  have hkos := g.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul (hC u) hY (hC z)
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hkos
  have hbr1 : e x (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (C u) Y x) = fderiv ℝ W x u :=
    VectorField.mlieBracket_const_left_model_space u Y x
  have hbr2 : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (C u) (C z) x = 0 :=
    VectorField.mlieBracket_const_model_space u z x
  have hbr3 : e x (mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y (C z) x) = -(fderiv ℝ W x z) :=
    VectorField.mlieBracket_const_right_model_space Y z x
  have hmv1 := mvfderiv_brinkmannMetric_apply hfY u z
  have hmv3 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ g y (C u y) (Y y)) x (C z x) =
      (2 * x 2 * z 2 - 2 * x 3 * z 3) * W x 0 * u 0 +
        brinkmannBilin x (fderiv ℝ W x z) u := by
    have hfun : (fun y ↦ g y (C u y) (Y y)) =
        fun y ↦ brinkmannMetric y (Y y) ((e y).symm u) :=
      funext fun y ↦ g.apply_comm y (C u y) (Y y)
    rw [hfun]; exact mvfderiv_brinkmannMetric_apply hfY z u
  have hmv2 : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ g y (C z y) (C u y)) x (Y x) =
      (2 * x 2 * W x 2 - 2 * x 3 * W x 3) * z 0 * u 0 := by
    have hfun : (fun y ↦ g y (C z y) (C u y)) = fun y ↦ brinkmannBilin y z u :=
      funext fun y ↦ by rw [brinkmannMetric_apply]; simp [C, e]
    rw [hfun, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun y ↦ brinkmannBilin y z u) x (W x) = _
    rw [(hasFDerivAt_brinkmannBilin_apply x z u).fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, projF4_apply]; ring
  have hg_brink (a b : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
      g x a b = brinkmannBilin x (e x a) (e x b) := by
    rw [brinkmannMetric_apply]; simp [e]
  rw [hmv1, hmv2, hmv3, hg_brink, hg_brink, hg_brink, hg_brink, hbr1, hbr2, map_zero,
    ContinuousLinearEquiv.apply_symm_apply, hbr3] at hkos
  dsimp only [C, e] at hkos
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hkos
  have hGamma : brinkmannBilin x (brinkmannGamma x u (W x)) z =
      (x 2 * u 2 - x 3 * u 3) * W x 0 * z 0 + (x 2 * W x 2 - x 3 * W x 3) * u 0 * z 0 -
        (x 2 * z 2 - x 3 * z 3) * u 0 * W x 0 := by
    simp only [brinkmannBilin_apply, brinkmannGamma_zero, brinkmannGamma_one,
      brinkmannGamma_two, brinkmannGamma_three]
    ring
  have hneg : brinkmannBilin x (-fderiv ℝ W x z) u = -brinkmannBilin x (fderiv ℝ W x z) u := by
    rw [map_neg, neg_apply]
  have hbz : brinkmannBilin x 0 (W x) = 0 := by simp
  rw [hneg, hbz] at hkos
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, map_add, add_apply, hGamma]
  change brinkmannBilin x (e x (g.leviCivitaConnection Y x ((e x).symm u))) z - _ = 0
  linarith

private theorem hasFDerivAt_brinkmannGamma (x v w : Fin 4 → ℝ) :
    HasFDerivAt (fun y ↦ brinkmannGamma y v w)
      (ContinuousLinearMap.pi
        ![0,
          (v 2 * w 0 + w 2 * v 0) • projF4 2 - (v 3 * w 0 + w 3 * v 0) • projF4 3,
          -(v 0 * w 0) • projF4 2,
          (v 0 * w 0) • projF4 3]) x := by
  rw [hasFDerivAt_pi]
  intro i
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2) (projF4 2) x := (projF4 2).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 3) (projF4 3) x := (projF4 3).hasFDerivAt
  fin_cases i
  · simpa using hasFDerivAt_const (0 : ℝ) x
  · convert ((h2.const_mul (v 2 * w 0 + w 2 * v 0)).sub
      (h3.const_mul (v 3 * w 0 + w 3 * v 0))) using 1
    · funext y; simp [brinkmannGamma_one]; ring
    · ext z; simp [projF4_apply]
  · convert (h2.const_mul (-(v 0 * w 0))) using 1
    · funext y; simp [brinkmannGamma_two]; ring
    · ext z; simp [projF4_apply]
  · convert (h3.const_mul (v 0 * w 0)) using 1
    · funext y; simp [brinkmannGamma_three]; ring
    · ext z; simp [projF4_apply]

/-- Exact `(1, 3)` curvature tensor of the 4D Brinkmann pp-wave metric on `Fin 4 → ℝ`. -/
theorem curvatureTensor_brinkmannMetric_apply (x : Fin 4 → ℝ)
    (u v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x
        (brinkmannMetric.leviCivitaConnection.curvatureTensor x u v w) =
      let u' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x u
      let v' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v
      let w' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w
      ![0,
        (u' 2 * v' 0 - v' 2 * u' 0) * w' 2 - (u' 3 * v' 0 - v' 3 * u' 0) * w' 3,
        -(u' 2 * v' 0 - v' 2 * u' 0) * w' 0,
        (u' 3 * v' 0 - v' 3 * u' 0) * w' 0] := by
  let cov := brinkmannMetric.leviCivitaConnection
  let e (y : Fin 4 → ℝ) := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y
  let u' := e x u; let v' := e x v; let w' := e x w
  let C (a : Fin 4 → ℝ) : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y :=
    fun y ↦ (e y).symm a
  have hC (a : Fin 4 → ℝ) : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent ∞
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℝ) y (C a y)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hbr : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (C u') (C v') x = 0 :=
    VectorField.mlieBracket_const_model_space u' v' x
  have hcov_const (a b y : Fin 4 → ℝ) :
      e y (cov (C a) y ((e y).symm b)) = brinkmannGamma y b a := by
    have hm := (hC a).mdifferentiable (by simp) y
    have hlc := leviCivitaConnection_brinkmannMetric_apply hm b
    have heq : (fun z : Fin 4 → ℝ ↦ tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) z (C a z)) =
        fun _ ↦ a := funext fun z ↦ (e z).apply_symm_apply a
    rw [heq, fderiv_const_apply, zero_apply, zero_add] at hlc
    simpa only [C, e, ContinuousLinearEquiv.apply_symm_apply] using hlc
  let S (a : Fin 4 → ℝ) : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y :=
    fun y ↦ (e y).symm (brinkmannGamma y a w')
  have hsec (a : Fin 4 → ℝ) : (fun y ↦ cov (C w') y (C a y)) = S a := by
    funext y; apply (e y).injective
    simpa [S, ContinuousLinearEquiv.apply_symm_apply] using hcov_const w' a y
  have hdiff (a : Fin 4 → ℝ) : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
      (fun y ↦ TotalSpace.mk' (Fin 4 → ℝ) y (S a y)) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2
      (hasFDerivAt_brinkmannGamma x a w').differentiableAt
  have hu : u = C u' x := ((e x).symm_apply_apply u).symm
  have hv : v = C v' x := ((e x).symm_apply_apply v).symm
  have hw : w = C w' x := ((e x).symm_apply_apply w).symm
  rw [hu, hv, hw, cov.curvatureTensor_apply x (hC u') (hC v') (hC w'), curvatureOperator_apply,
    hbr, map_zero, sub_zero, hsec v', hsec u', map_sub]
  change e x (cov (S v') x ((e x).symm u')) - e x (cov (S u') x ((e x).symm v')) = _
  rw [leviCivitaConnection_brinkmannMetric_apply (hdiff v') u',
    leviCivitaConnection_brinkmannMetric_apply (hdiff u') v']
  dsimp only [e, C, S]
  have hSf (a : Fin 4 → ℝ) :
      (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y
        ((tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y).symm (brinkmannGamma y a w'))) =
      fun y ↦ brinkmannGamma y a w' :=
    funext fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) y).apply_symm_apply _
  rw [hSf v', hSf u', (hasFDerivAt_brinkmannGamma x v' w').fderiv,
    (hasFDerivAt_brinkmannGamma x u' w').fderiv]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The 4D Brinkmann pp-wave metric is Ricci-flat: `Ric = 0` everywhere. -/
theorem ricciTensor_brinkmannMetric_eq_zero (x : Fin 4 → ℝ) :
    brinkmannMetric.leviCivitaConnection.ricciTensor x = 0 := by
  ext u v
  let e := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x
  let b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
    (Pi.basisFun ℝ (Fin 4)).map e.symm.toLinearEquiv
  rw [brinkmannMetric.leviCivitaConnection.ricciTensor_eq_sum x b u v, Fin.sum_univ_four]
  have hrepr (i : Fin 4) (z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) : b.repr z i = e z i := by
    simp [b]
  have hbi (i : Fin 4) : e (b i) = Pi.single i 1 := by simp [b]
  simp only [hrepr]
  dsimp only [e]
  rw [curvatureTensor_brinkmannMetric_apply, curvatureTensor_brinkmannMetric_apply,
    curvatureTensor_brinkmannMetric_apply, curvatureTensor_brinkmannMetric_apply]
  dsimp only
  rw [hbi 0, hbi 1, hbi 2, hbi 3]
  simp only [Pi.single_apply, Fin.isValue]
  norm_num

private theorem scalarCurvature_brinkmannMetric_eq_zero (x : Fin 4 → ℝ) :
    brinkmannMetric.scalarCurvature brinkmannMetric.leviCivitaConnection x = 0 := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def, ricciTensor_brinkmannMetric_eq_zero x,
    LinearMap.BilinForm.metricTrace_zero]

private theorem schoutenTensor_brinkmannMetric_eq_zero (x : Fin 4 → ℝ) :
    schoutenTensor brinkmannMetric brinkmannMetric.leviCivitaConnection x = 0 := by
  ext u v
  simp [ricciTensor_brinkmannMetric_eq_zero x, scalarCurvature_brinkmannMetric_eq_zero x]

/-- Exact Weyl tensor formula for the 4D Brinkmann pp-wave metric:
`W(u, v, w, z) = (u₀ v₂ - u₂ v₀)(w₀ z₂ - w₂ z₀) - (u₀ v₃ - u₃ v₀)(w₀ z₃ - w₃ z₀)`. -/
theorem weylTensor_brinkmannMetric_apply (x : Fin 4 → ℝ)
    (u v w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    weylTensor brinkmannMetric brinkmannMetric.leviCivitaConnection x u v w z =
      let u' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x u
      let v' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x v
      let w' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x w
      let z' := tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x z
      (u' 0 * v' 2 - u' 2 * v' 0) * (w' 0 * z' 2 - w' 2 * z' 0) -
        (u' 0 * v' 3 - u' 3 * v' 0) * (w' 0 * z' 3 - w' 3 * z' 0) := by
  rw [weylTensor_apply, schoutenTensor_brinkmannMetric_eq_zero x, map_zero]
  simp only [LinearMap.zero_apply, sub_zero, riemannTensor_apply,
    brinkmannMetric_apply, curvatureTensor_brinkmannMetric_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Nonvanishing Weyl component witness: `W(e₀, e₂, e₂, e₀) = -1 ≠ 0` at every point `x`. -/
private theorem weylTensor_brinkmannMetric_basis_witness (x : Fin 4 → ℝ) :
    let e (i : Fin 4) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm (Pi.single i 1)
    weylTensor brinkmannMetric brinkmannMetric.leviCivitaConnection x
        (e 0) (e 2) (e 2) (e 0) = -1 ∧
      weylTensor brinkmannMetric brinkmannMetric.leviCivitaConnection x
        (e 0) (e 2) (e 2) (e 0) ≠ 0 := by
  intro e
  have hval : weylTensor brinkmannMetric brinkmannMetric.leviCivitaConnection x
      (e 0) (e 2) (e 2) (e 0) = -1 := by
    rw [weylTensor_brinkmannMetric_apply]
    simp [e]
  exact ⟨hval, by rw [hval]; norm_num⟩

private theorem weylTensor_brinkmannMetric_ne_zero (x : Fin 4 → ℝ) :
    weylTensor brinkmannMetric brinkmannMetric.leviCivitaConnection x ≠ 0 := by
  let e (i : Fin 4) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm (Pi.single i 1)
  intro h0
  have h := congrArg (fun T ↦ T (e 0) (e 2) (e 2) (e 0)) h0
  simp only [LinearMap.zero_apply] at h
  exact (weylTensor_brinkmannMetric_basis_witness x).2 h

private theorem brinkmannMetric_principalNull_witness (x : Fin 4 → ℝ) :
    let k : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
      (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm (Pi.single 1 1)
    k ≠ 0 ∧ brinkmannMetric x k k = 0 ∧
      ∀ u v w, weylTensor brinkmannMetric brinkmannMetric.leviCivitaConnection x k u v w = 0 := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    have h1 := congrArg (fun z ↦ tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x z 1) hk
    simp [k] at h1
  · simp [k, brinkmannMetric_apply]
  · intro u v w
    rw [weylTensor_brinkmannMetric_apply]
    simp [k]

/-- **Petrov Type N witness**: the 4D Brinkmann pp-wave spacetime `(Fin 4 → ℝ, brinkmannMetric)`
is everywhere Petrov Type N with quadruple principal null vector field `fun _ ↦ Pi.single 1 1`. -/
theorem isPetrovTypeN_brinkmannMetric :
    brinkmannMetric.IsPetrovTypeN brinkmannMetric.leviCivitaConnection := by
  intro x
  exact ⟨weylTensor_brinkmannMetric_ne_zero x,
    (tangentSpaceCastModel 𝓘(ℝ, Fin 4 → ℝ) x).symm (Pi.single 1 1),
    brinkmannMetric_principalNull_witness x⟩

end BrinkmannWitness

end PseudoRiemannian

end
