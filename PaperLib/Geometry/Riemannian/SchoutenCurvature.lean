/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Schouten
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Spectral Schouten Endomorphism and $\sigma_k$-Curvature

Under standard Lean axioms, this module develops the pointwise spectral theory of the Schouten
tensor $P$ on smooth Riemannian manifolds:

1. **Self-adjoint Schouten endomorphism**: `CovariantDerivative.schoutenEnd` representing
   `cov.schoutenTensor x` via the Riemannian metric, symmetry under metric compatibility and zero
   torsion, trace formula away from dimension `2`, and vanishing at flat points.
2. **Schouten eigenvalues and $\sigma_k$-curvature**: `TauCeti.Manifold.schoutenEigenvalues`,
   `TauCeti.Manifold.schoutenEigenbasis`, and the $k$-th elementary symmetric curvature
   `TauCeti.Manifold.kthSchoutenCurvature` ($\sigma_k(P) = \mathrm{esymm}\ k\ \lambda(P)$),
   including its evaluation at $k = 0, 1$, vanishing at flat points for $k \ge 1$, evaluation on
   constant-curvature points (and round spheres), and Euclidean/sphere witnesses.

## Main definitions

* `CovariantDerivative.schoutenEnd`: the Schouten endomorphism $P^\sharp_x$ defined by Riesz
  duality `⟪cov.schoutenEnd x u, v⟫_ℝ = cov.schoutenTensor x u v`.
* `TauCeti.Manifold.schoutenEigenvalues`: the nondecreasing eigenvalues of the Levi-Civita
  Schouten endomorphism at `x`.
* `TauCeti.Manifold.schoutenEigenbasis`: an orthonormal eigenbasis of `TangentSpace I x`
  corresponding to `schoutenEigenvalues`.
* `TauCeti.Manifold.kthSchoutenCurvature`: the $k$-th elementary symmetric function $\sigma_k(P)$
  of the Schouten eigenvalues at `x`.

## Main results

* `CovariantDerivative.inner_schoutenEnd_left`, `CovariantDerivative.trace_schoutenEnd`,
  `CovariantDerivative.IsMetricCompatible.schoutenEnd_isSymmetric`,
  `CovariantDerivative.IsMetricCompatible.inner_schoutenEnd_right`: metric duality, trace, and
  self-adjointness of the Schouten endomorphism.
* `TauCeti.Manifold.isSymmetric_schoutenEnd`, `TauCeti.Manifold.monotone_schoutenEigenvalues`,
  `TauCeti.Manifold.schoutenEnd_schoutenEigenbasis`,
  `TauCeti.Manifold.schoutenTensor_schoutenEigenbasis_self`: spectral properties of the Levi-Civita
  Schouten endomorphism.
* `TauCeti.Manifold.kthSchoutenCurvature_eq_sum_powersetCard`,
  `TauCeti.Manifold.kthSchoutenCurvature_zero`,
  `TauCeti.Manifold.kthSchoutenCurvature_one_eq_bilinFormTrace`,
  `TauCeti.Manifold.kthSchoutenCurvature_one`,
  `TauCeti.Manifold.kthSchoutenCurvature_eq_zero_of_curvatureTensor_eq_zero`,
  `TauCeti.Manifold.kthSchoutenCurvature_of_curvatureTensor_eq_smul_inner_sub`: elementary formulas
  and flat / constant-curvature evaluations of $\sigma_k(P)$.

## References

* J. A. Viaclovsky, *Conformal geometry, contact geometry, and the calculus of variations*,
  Duke Math. J. **101** (2000), no. 2, 283–316.
* A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) **10**,
  Springer-Verlag, Berlin, 1987, ISBN 3-540-15279-2.
* Shun Maeta, *Classification of gradient Einstein-type Kähler manifolds with $α=0$*,
  arXiv:2503.19596 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Module
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace CovariantDerivative

section SchoutenEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **Schouten endomorphism** `P^♯_x` satisfying
`⟪cov.schoutenEnd x u, v⟫_ℝ = cov.schoutenTensor x u v`. -/
@[expose] def schoutenEnd (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  { toFun := fun u ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (LinearMap.toContinuousLinearMap (cov.schoutenTensor x u))
    map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp }

/-- Definitional unfolding lemma for `CovariantDerivative.schoutenEnd`. -/
theorem schoutenEnd_def (x : M) (u : TangentSpace I x) : cov.schoutenEnd x u =
    (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (LinearMap.toContinuousLinearMap (cov.schoutenTensor x u)) := rfl

/-- Left-slot inner product identity defining the Schouten endomorphism `cov.schoutenEnd x`. -/
@[simp, grind =]
theorem inner_schoutenEnd_left (x : M) (u v : TangentSpace I x) :
    ⟪cov.schoutenEnd x u, v⟫_ℝ = cov.schoutenTensor x u v := by
  rw [schoutenEnd_def, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearMap.coe_toContinuousLinearMap']

/-- The trace of `cov.schoutenEnd x` equals
`LinearMap.BilinMap.metricTrace (cov.schoutenTensor x)`. -/
@[simp, grind =]
theorem trace_schoutenEnd (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (cov.schoutenEnd x) =
      LinearMap.BilinMap.metricTrace (cov.schoutenTensor x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.BilinMap.metricTrace_eq_sum _ b]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm, inner_schoutenEnd_left]

/-- For a metric-compatible torsion-free connection, `cov.schoutenEnd x` is self-adjoint. -/
theorem IsMetricCompatible.schoutenEnd_isSymmetric
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) : (cov.schoutenEnd x).IsSymmetric := fun u v ↦ by
  have hsym : ∀ a b : TangentSpace I x,
      cov.schoutenTensor x a b = cov.schoutenTensor x b a := fun a b ↦ by
    simpa using (IsMetricCompatible.schoutenTensor_isSymm cov hcov ht x).eq a b
  rw [inner_schoutenEnd_left, real_inner_comm (cov.schoutenEnd x v) u, inner_schoutenEnd_left,
    hsym v u]

/-- Right-slot pairing identity for `cov.schoutenEnd x` under metric compatibility and zero torsion.
-/
theorem IsMetricCompatible.inner_schoutenEnd_right
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    ⟪u, cov.schoutenEnd x v⟫_ℝ = cov.schoutenTensor x u v := by
  rw [← (IsMetricCompatible.schoutenEnd_isSymmetric cov hcov ht x) u v, inner_schoutenEnd_left]

end SchoutenEnd

end CovariantDerivative

namespace TauCeti.Manifold

section SchoutenCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Levi-Civita Schouten endomorphism at `x : M` is self-adjoint. -/
theorem isSymmetric_schoutenEnd (x : M) :
    ((leviCivitaConnection I M).schoutenEnd x).IsSymmetric := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  exact IsMetricCompatible.schoutenEnd_isSymmetric (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x

/-- The real eigenvalues of `(leviCivitaConnection I M).schoutenEnd x` in nondecreasing order. -/
@[expose] def schoutenEigenvalues (x : M) : Fin (Module.finrank ℝ E) → ℝ :=
  fun i ↦ (isSymmetric_schoutenEnd I x).eigenvalues (TauCeti.finrank_tangentSpace x) i.rev

/-- Definitional unfolding lemma for `TauCeti.Manifold.schoutenEigenvalues`. -/
theorem schoutenEigenvalues_def (x : M) (i : Fin (Module.finrank ℝ E)) :
    schoutenEigenvalues I x i =
      (isSymmetric_schoutenEnd I x).eigenvalues (TauCeti.finrank_tangentSpace x) i.rev := rfl

/-- `schoutenEigenvalues I x` is monotone (nondecreasing). -/
theorem monotone_schoutenEigenvalues (x : M) : Monotone (schoutenEigenvalues I x) :=
  fun _ _ hij ↦ by
    rw [schoutenEigenvalues_def, schoutenEigenvalues_def]
    exact (isSymmetric_schoutenEnd I x).eigenvalues_antitone _ (Fin.rev_le_rev.mpr hij)

/-- An orthonormal eigenbasis of `TangentSpace I x` ordered with `schoutenEigenvalues I x`. -/
@[expose] def schoutenEigenbasis (x : M) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  ((isSymmetric_schoutenEnd I x).eigenvectorBasis (TauCeti.finrank_tangentSpace x)).reindex
    Fin.revPerm

/-- Definitional unfolding lemma for `TauCeti.Manifold.schoutenEigenbasis`. -/
theorem schoutenEigenbasis_def (x : M) :
    schoutenEigenbasis I x = ((isSymmetric_schoutenEnd I x).eigenvectorBasis
      (TauCeti.finrank_tangentSpace x)).reindex Fin.revPerm := rfl

/-- Each basis vector `schoutenEigenbasis I x i` is an eigenvector of `schoutenEnd x` with
eigenvalue `schoutenEigenvalues I x i`. -/
@[simp, grind =]
theorem schoutenEnd_schoutenEigenbasis (x : M) (i : Fin (Module.finrank ℝ E)) :
    (leviCivitaConnection I M).schoutenEnd x (schoutenEigenbasis I x i) =
      schoutenEigenvalues I x i • schoutenEigenbasis I x i := by
  rw [schoutenEigenbasis_def, schoutenEigenvalues_def, OrthonormalBasis.reindex_apply,
    Fin.revPerm_symm, Fin.revPerm_apply,
    (isSymmetric_schoutenEnd I x).apply_eigenvectorBasis _ i.rev]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Diagonal Schouten tensor evaluation on `schoutenEigenbasis I x` equals
`schoutenEigenvalues I x i`. -/
@[grind =]
theorem schoutenTensor_schoutenEigenbasis_self (x : M) (i : Fin (Module.finrank ℝ E)) :
    (leviCivitaConnection I M).schoutenTensor x
        (schoutenEigenbasis I x i) (schoutenEigenbasis I x i) =
      schoutenEigenvalues I x i := by
  rw [← inner_schoutenEnd_left, schoutenEnd_schoutenEigenbasis, real_inner_smul_left,
    real_inner_self_eq_norm_sq, (schoutenEigenbasis I x).orthonormal.1 i, one_pow, mul_one]

/-- The **`k`-th $\sigma_k$-curvature** of a Riemannian manifold: the $k$-th elementary symmetric
polynomial `Multiset.esymm` of the eigenvalues of the Schouten tensor at `x`. -/
@[expose] def kthSchoutenCurvature (k : ℕ) (x : M) : ℝ :=
  Multiset.esymm (Finset.univ.val.map (schoutenEigenvalues I x)) k

/-- Definitional unfolding lemma for `TauCeti.Manifold.kthSchoutenCurvature`. -/
theorem kthSchoutenCurvature_def (k : ℕ) (x : M) :
    kthSchoutenCurvature I k x =
      Multiset.esymm (Finset.univ.val.map (schoutenEigenvalues I x)) k := rfl

/-- Expansion of `kthSchoutenCurvature I k x` as a sum over `k`-element subsets of indices. -/
theorem kthSchoutenCurvature_eq_sum_powersetCard (k : ℕ) (x : M) :
    kthSchoutenCurvature I k x =
      ∑ s ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powersetCard k,
        ∏ i ∈ s, schoutenEigenvalues I x i :=
  Finset.esymm_map_val (schoutenEigenvalues I x) Finset.univ k

/-- For `k = 0`, `kthSchoutenCurvature I 0 x = 1`. -/
@[simp, grind =]
theorem kthSchoutenCurvature_zero (x : M) : kthSchoutenCurvature I 0 x = 1 := by
  simp [kthSchoutenCurvature_def]

/-- For `k = 1`, `kthSchoutenCurvature` equals the metric trace of the Schouten tensor. -/
theorem kthSchoutenCurvature_one_eq_bilinFormTrace (x : M) :
    kthSchoutenCurvature I 1 x =
      LinearMap.BilinMap.metricTrace ((leviCivitaConnection I M).schoutenTensor x) := by
  rw [kthSchoutenCurvature_eq_sum_powersetCard, Finset.powersetCard_one, Finset.sum_map,
    LinearMap.BilinMap.metricTrace_eq_sum _ (schoutenEigenbasis I x)]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  exact Finset.sum_congr rfl fun i _ ↦ (schoutenTensor_schoutenEigenbasis_self I x i).symm

/-- Away from dimension `2`, `kthSchoutenCurvature I 1 x = R(x) / (2 (n - 1))`. -/
theorem kthSchoutenCurvature_one (x : M) (hn : Module.finrank ℝ E ≠ 2) :
    kthSchoutenCurvature I 1 x =
      (leviCivitaConnection I M).scalarCurvature x / (2 * ((Module.finrank ℝ E : ℝ) - 1)) := by
  rw [kthSchoutenCurvature_one_eq_bilinFormTrace,
    (leviCivitaConnection I M).metricTrace_schoutenTensor x
      (by simpa [TauCeti.finrank_tangentSpace] using hn),
    TauCeti.finrank_tangentSpace]

/-- At a flat point (`curvatureTensor x = 0`), every Schouten eigenvalue vanishes. -/
theorem schoutenEigenvalues_eq_zero_of_curvatureTensor_eq_zero {x : M}
    (h : (leviCivitaConnection I M).curvatureTensor x = 0) (i : Fin (Module.finrank ℝ E)) :
    schoutenEigenvalues I x i = 0 := by
  rw [← schoutenTensor_schoutenEigenbasis_self I x i,
    (leviCivitaConnection I M).schoutenTensor_eq_zero_of_curvatureTensor_eq_zero x h]
  simp

/-- At a flat point (`curvatureTensor x = 0`), `kthSchoutenCurvature I k x = 0` for all `k ≥ 1`. -/
theorem kthSchoutenCurvature_eq_zero_of_curvatureTensor_eq_zero {k : ℕ} (hk : 1 ≤ k) {x : M}
    (h : (leviCivitaConnection I M).curvatureTensor x = 0) :
    kthSchoutenCurvature I k x = 0 := by
  rw [kthSchoutenCurvature_eq_sum_powersetCard]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hne : s.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hk (Finset.mem_powersetCard.mp hs).2.ge)
  obtain ⟨i, hi⟩ := hne
  exact Finset.prod_eq_zero hi (schoutenEigenvalues_eq_zero_of_curvatureTensor_eq_zero I h i)

/-- At a point of constant curvature `R(w, u) v = κ (⟨u, v⟩ w - ⟨w, v⟩ u)` in dimension at least
`3`, all Schouten eigenvalues equal `κ / 2`, so `σ_k(P) = C(n, k) (κ / 2)^k`. -/
theorem kthSchoutenCurvature_of_curvatureTensor_eq_smul_inner_sub (k : ℕ) {x : M} (κ : ℝ)
    (hn : 3 ≤ Module.finrank ℝ E)
    (h : ∀ w u v : TangentSpace I x, (leviCivitaConnection I M).curvatureTensor x w u v =
      κ • (inner ℝ u v • w - inner ℝ w v • u)) :
    kthSchoutenCurvature I k x = (Nat.choose (Module.finrank ℝ E) k : ℝ) * (κ / 2) ^ k := by
  have hev (i : Fin (Module.finrank ℝ E)) : schoutenEigenvalues I x i = κ / 2 := by
    rw [← schoutenTensor_schoutenEigenbasis_self I x i,
      (leviCivitaConnection I M).schoutenTensor_eq_of_curvatureTensor_eq_smul_inner_sub x κ
        (by simpa [TauCeti.finrank_tangentSpace] using hn) h]
    simp [(schoutenEigenbasis I x).orthonormal.1 i]
  rw [kthSchoutenCurvature_eq_sum_powersetCard]
  have hsum : ∑ s ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powersetCard k,
      ∏ i ∈ s, schoutenEigenvalues I x i =
      ∑ _s ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))).powersetCard k, (κ / 2) ^ k :=
    Finset.sum_congr rfl fun s hs ↦ by
      simp [hev, (Finset.mem_powersetCard.mp hs).2, div_pow]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]

end SchoutenCurvature

section Witnesses

/-- Concrete positive witness: on the round unit 3-sphere `S³`, `σ₂(P) = 3 / 4`. -/
theorem kthSchoutenCurvature_sphere_three_witness
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    kthSchoutenCurvature (𝓡 3) 2 p = (3 / 4 : ℝ) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcurv : ∀ w u v : TangentSpace (𝓡 3) p,
      (leviCivitaConnection (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).curvatureTensor
        p w u v = (1 : ℝ) • (inner ℝ u v • w - inner ℝ w v • u) := by
    intro w u v
    rw [one_smul]
    exact TauCeti.curvatureTensor_sphere p w u v
  rw [kthSchoutenCurvature_of_curvatureTensor_eq_smul_inner_sub (𝓡 3) 2 (1 : ℝ)
    (by simp) hcurv]
  simp only [finrank_euclideanSpace_fin]
  norm_num

/-- Concrete flat witness: on `EuclideanSpace ℝ (Fin 4)`, `kthSchoutenCurvature` vanishes for all
`k ≥ 1`. -/
theorem kthSchoutenCurvature_euclidean_four_witness {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kthSchoutenCurvature (𝓡 4) k x = 0 :=
  kthSchoutenCurvature_eq_zero_of_curvatureTensor_eq_zero (𝓡 4) hk
    (curvatureTensor_leviCivitaConnection_model_space x)

end Witnesses

end TauCeti.Manifold

end
