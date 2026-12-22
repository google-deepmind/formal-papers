module

public import PaperLib.Geometry.Riemannian.GaussEquation
public import PaperLib.Geometry.Riemannian.NonMetricConnection
public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection

import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Semi-Symmetric Non-Metric Connections and Symmetrized Sectional Curvature

This module extends `PaperLib.Geometry.Riemannian.NonMetricConnection` with the dimensional
torsion-vanishing threshold for Agashe–Chafle semi-symmetric non-metric connections, Mihai–Mihai
symmetrized sectional curvature for general smooth affine connections on Riemannian manifolds, and
the Agashe–Chafle submanifold Gauss decomposition and Gauss curvature equation along isometric
immersions into finite-dimensional real inner product spaces.

Given a Riemannian manifold `(M, g)` and a vector field `P`, the Agashe–Chafle semi-symmetric
non-metric connection `∇̃ = CovariantDerivative.semiSymmetricNonMetricConnection I M P` is not
metric-compatible when `P ≠ 0`, so the classical curvature numerator `⟪R̃(u, v) v, u⟫` fails to be
invariant under changes of orthonormal basis of `span {u, v}`; symmetrizing over `(u, v)` and
`(v, u)` restores full `GL₂(ℝ)` two-plane invariance for every smooth connection on `(M, g)`.

## Main declarations

* `CovariantDerivative.isTorsionFree_semiSymmetricNonMetricConnection_of_finrank_le_one`,
  `CovariantDerivative.torsion_semiSymmetricNonMetricConnection_eq_zero_iff`,
  `CovariantDerivative.isTorsionFree_semiSymmetricNonMetricConnection_iff`.
* `CovariantDerivative.inner_curvatureTensor_semiSymmetricNonMetricConnection_of_orthonormal` and
`CovariantDerivative.inner_curvatureTensor_semiSymmetricNonMetricConnection_section_of_orthonormal`.
* `CovariantDerivative.symmSectionalCurvature`,
  `CovariantDerivative.symmSectionalCurvature_comm`,
  `CovariantDerivative.symmSectionalCurvature_eq_of_orthonormal`,
  `CovariantDerivative.symmSectionalCurvature_eq_sectionalCurvature`,
  `CovariantDerivative.symmSectionalCurvature_linear_comb`,
  `CovariantDerivative.symmSectionalCurvature_eq_of_span_eq`,
  `CovariantDerivative.symmPlaneSectionalCurvature`,
  `CovariantDerivative.symmPlaneSectionalCurvature_eq_symmSectionalCurvature`,
  `CovariantDerivative.symmPlaneSectionalCurvature_span_pair`,
  `CovariantDerivative.symmPlaneSectionalCurvature_eq_of_orthonormal`,
  `CovariantDerivative.symmSectionalCurvature_semiSymmetricNonMetricConnection_of_orthonormal`.
* `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_inner_zero_one`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_inner_one_zero`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_unsymm_ne`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_plane_zero_one`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_plane_one_two`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid1_torsionFree_not_metric`.
* `CovariantDerivative.tangentialPart`, `CovariantDerivative.tangentialPart_def`,
  `CovariantDerivative.inner_tangentialPart`, `CovariantDerivative.inner_tangentialPart_right`,
  `CovariantDerivative.contMDiff_tangentialPart`, `CovariantDerivative.mvfderiv_tangentialPart`,
  `CovariantDerivative.snm_gauss_formula`,
  `CovariantDerivative.secondFundamentalForm_eq_sub_semiSymmetricNonMetric`,
  `CovariantDerivative.inner_leviCivitaConnection_tangentialPart`,
  `CovariantDerivative.inner_curvatureTensor_semiSymmetricNonMetricConnection_immersion`,
  `CovariantDerivative.inner_curvatureTensor_semiSymmetricNonMetricConnection_codim_one`.

## References

* N. S. Agashe and M. R. Chafle, *A semi-symmetric non-metric connection on a Riemannian manifold*,
  Indian J. Pure Appl. Math. 23 (1992), 399–409.
* N. S. Agashe and M. R. Chafle, *On submanifolds of a Riemannian manifold with a semi-symmetric
  non-metric connection*, Tensor (N.S.) 55 (1994), 120–130.
* A. Mihai and I. Mihai, *Submanifolds in Euclidean spaces endowed with a canonical semi-symmetric
  non-metric connection*, Mathematics 11 (2023), 1805.
* Muhittin Evren Aydin, Rafael López, Adela Mihai, *Constant sectional curvature surfaces with a
  semi-symmetric non-metric connection*, arXiv:2405.12831 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Bundle FiberBundle Manifold Module
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace CovariantDerivative

/-! ### Section 1: Torsion vanishing threshold -/

section TorsionThreshold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- In dimension at most one, every semi-symmetric non-metric connection is automatically
torsion-free, regardless of the generator field `P`. -/
theorem isTorsionFree_semiSymmetricNonMetricConnection_of_finrank_le_one
    (hdim : Module.finrank ℝ E ≤ 1) (P : Π x : M, TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).IsTorsionFree := by
  rw [isTorsionFree_iff_torsion_eq_zero]
  ext x u v
  rw [semiSymmetricNonMetricConnection_torsion]
  simp only [Pi.zero_apply, zero_apply]
  have hdim' : Module.finrank ℝ (TangentSpace I x) ≤ 1 := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim' with h0 | h1
  · have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp h0
    exact Subsingleton.elim _ _
  · let e : TangentSpace I x := b ⟨0, by omega⟩
    have hrepr (w : TangentSpace I x) : w = ⟪e, w⟫_ℝ • e := by
      have hs := (b.sum_repr' w).symm
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (Module.finrank ℝ (TangentSpace I x)))] at hs
      · exact hs
      · intro i _ hi
        have hi' := i.isLt
        exact False.elim (hi (Fin.ext (by omega)))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    conv_lhs => rw [hrepr u, hrepr v]
    simp only [real_inner_smul_left, smul_smul, ← sub_smul]
    have hcoeff : ⟪e, v⟫_ℝ * ⟪e, P x⟫_ℝ * ⟪e, u⟫_ℝ - ⟪e, u⟫_ℝ * ⟪e, P x⟫_ℝ * ⟪e, v⟫_ℝ = 0 := by
      ring
    rw [hcoeff, zero_smul]

/-- **Torsion vanishing threshold**: on a Riemannian manifold of dimension at least two, the
torsion of `semiSymmetricNonMetricConnection I M P` vanishes if and only if `P = 0`. -/
theorem torsion_semiSymmetricNonMetricConnection_eq_zero_iff
    (hdim : 2 ≤ Module.finrank ℝ E) (P : Π x : M, TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).torsion = 0 ↔ P = 0 := by
  constructor
  · intro ht
    funext x
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hdim' : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
      simpa only [TauCeti.finrank_tangentSpace] using hdim
    rw [← b.sum_repr' (P x)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨j, hj⟩ : ∃ j : Fin (Module.finrank ℝ (TangentSpace I x)), j ≠ i := by
      by_cases hi : i.val = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have h' : (1 : ℕ) = i.val := congrArg Fin.val h
        omega
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩
    have hT := congrArg (fun T ↦ T x (b j) (b i)) ht
    rw [semiSymmetricNonMetricConnection_torsion] at hT
    simp only [Pi.zero_apply, zero_apply] at hT
    have hinner := congrArg (fun w ↦ ⟪b j, w⟫_ℝ) hT
    simp only [inner_sub_right, real_inner_smul_right, inner_zero_right,
      orthonormal_iff_ite.mp b.orthonormal, ↓reduceIte, hj, mul_one, mul_zero,
      sub_zero] at hinner
    rw [hinner, zero_smul]
  · rintro rfl
    rw [semiSymmetricNonMetricConnection_zero, torsion_leviCivitaConnection_eq_zero]

/-- On a Riemannian manifold of dimension at least two, `semiSymmetricNonMetricConnection I M P` is
torsion-free if and only if `P = 0`. -/
theorem isTorsionFree_semiSymmetricNonMetricConnection_iff
    (hdim : 2 ≤ Module.finrank ℝ E) (P : Π x : M, TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).IsTorsionFree ↔ P = 0 := by
  rw [isTorsionFree_iff_torsion_eq_zero, torsion_semiSymmetricNonMetricConnection_eq_zero_iff hdim]

end TorsionThreshold

/-! ### Section 2: Orthonormal curvature specializations -/

section CurvatureFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For an orthonormal pair `(e₁, e₂)` at `x`, the curvature pairing `⟪R̃(e₁, e₂) e₂, e₁⟫` of
`semiSymmetricNonMetricConnection I M P` equals `⟪R(e₁, e₂) e₂, e₁⟫ - ⟪∇_{e₂} P, e₂⟫ + ⟪P x, e₂⟫²`.
-/
theorem inner_curvatureTensor_semiSymmetricNonMetricConnection_of_orthonormal
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) {e₁ e₂ : TangentSpace I x} (he : Orthonormal ℝ ![e₁, e₂]) :
    ⟪(semiSymmetricNonMetricConnection I M P).curvatureTensor x e₁ e₂ e₂, e₁⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor x e₁ e₂ e₂, e₁⟫_ℝ -
        ⟪leviCivitaConnection I M P x e₂, e₂⟫_ℝ + ⟪P x, e₂⟫_ℝ ^ 2 := by
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by
    simpa using orthonormal_iff_ite.mp he (0 : Fin 2) (0 : Fin 2)
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by
    simpa using orthonormal_iff_ite.mp he (1 : Fin 2) (0 : Fin 2)
  rw [curvatureTensor_semiSymmetricNonMetricConnection hP x e₁ e₂ e₂,
    semiSymmetricNonMetricAlpha_def, semiSymmetricNonMetricAlpha_def]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, he₁₁, he₂₁, mul_zero, mul_one,
    add_zero, real_inner_comm e₂ (leviCivitaConnection I M P x e₂), real_inner_comm e₂ (P x)]
  ring

/-- Smooth-section form of the orthonormal curvature pairing: for a vector field `E₂`
differentiable at `x` with `E₂ x = e₂` and `Orthonormal ℝ ![e₁, e₂]`,
`⟪R̃(e₁, e₂) e₂, e₁⟫ = ⟪R(e₁, e₂) e₂, e₁⟫ - e₂(⟪P, E₂⟫) + ⟪P x, ∇_{e₂} E₂⟫ + ⟪P x, e₂⟫²`. -/
theorem inner_curvatureTensor_semiSymmetricNonMetricConnection_section_of_orthonormal
    {P E₂ : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    {x : M} (hE₂ : MDiffAt (T% E₂) x) {e₁ e₂ : TangentSpace I x}
    (he : Orthonormal ℝ ![e₁, e₂]) (hE₂x : E₂ x = e₂) :
    ⟪(semiSymmetricNonMetricConnection I M P).curvatureTensor x e₁ e₂ e₂, e₁⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor x e₁ e₂ e₂, e₁⟫_ℝ -
        mvfderiv I (fun y ↦ ⟪P y, E₂ y⟫_ℝ) x e₂ +
        ⟪P x, leviCivitaConnection I M E₂ x e₂⟫_ℝ + ⟪P x, e₂⟫_ℝ ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmetric := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq E₂
    (hP.mdifferentiableAt (by simp) (x := x)) hE₂
  dsimp only at hmetric
  rw [hE₂x] at hmetric
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection_of_orthonormal hP x he]
  linarith

end CurvatureFormulas

/-! ### Section 4: Mihai–Mihai symmetrized sectional curvature and two-plane invariance -/

section SymmSectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **Mihai–Mihai symmetrized sectional curvature** of an arbitrary smooth connection `cov` on
`(M, g)`, evaluated on tangent vectors `u, v`:
`(⟪R(u, v) v, u⟫ + ⟪R(v, u) u, v⟫) / (2 * det(Gram(u, v)))`. -/
def symmSectionalCurvature (x : M) (u v : TangentSpace I x) : ℝ :=
  (⟪cov.curvatureTensor x u v v, u⟫_ℝ + ⟪cov.curvatureTensor x v u u, v⟫_ℝ) /
    (2 * (Matrix.gram ℝ ![u, v]).det)

/-- Unfolding identity for `symmSectionalCurvature`. -/
theorem symmSectionalCurvature_def (x : M) (u v : TangentSpace I x) :
    cov.symmSectionalCurvature x u v =
      (⟪cov.curvatureTensor x u v v, u⟫_ℝ + ⟪cov.curvatureTensor x v u u, v⟫_ℝ) /
        (2 * (Matrix.gram ℝ ![u, v]).det) := by rfl

/-- Pointwise evaluation of `symmSectionalCurvature`. -/
@[simp]
theorem symmSectionalCurvature_apply (x : M) (u v : TangentSpace I x) :
    cov.symmSectionalCurvature x u v =
      (⟪cov.curvatureTensor x u v v, u⟫_ℝ + ⟪cov.curvatureTensor x v u u, v⟫_ℝ) /
        (2 * (Matrix.gram ℝ ![u, v]).det) := by rfl

/-- Symmetrized sectional curvature is symmetric in its two spanning vectors for every smooth
connection. -/
theorem symmSectionalCurvature_comm (x : M) (u v : TangentSpace I x) :
    cov.symmSectionalCurvature x u v = cov.symmSectionalCurvature x v u := by
  rw [symmSectionalCurvature_apply, symmSectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    Matrix.real_det_gram_fin_two, real_inner_comm v u]
  ring

/-- On an orthonormal pair, `symmSectionalCurvature` reduces to the average
`(⟪R(u, v) v, u⟫ + ⟪R(v, u) u, v⟫) / 2`. -/
theorem symmSectionalCurvature_eq_of_orthonormal (x : M) {u v : TangentSpace I x}
    (h : Orthonormal ℝ ![u, v]) :
    cov.symmSectionalCurvature x u v =
      (⟪cov.curvatureTensor x u v v, u⟫_ℝ + ⟪cov.curvatureTensor x v u u, v⟫_ℝ) / 2 := by
  rw [symmSectionalCurvature_apply, Matrix.gram_eq_one_iff_orthonormal.mpr h, Matrix.det_one,
    mul_one]

/-- When `cov` is metric-compatible, `symmSectionalCurvature` coincides with the standard
sectional curvature `cov.sectionalCurvature`. -/
theorem symmSectionalCurvature_eq_sectionalCurvature
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (u v : TangentSpace I x) :
    cov.symmSectionalCurvature x u v = cov.sectionalCurvature hcov x u v := by
  rw [symmSectionalCurvature_apply, sectionalCurvature_apply, cov.curvatureTensor_antisymm x v u]
  simp only [LinearMap.neg_apply, inner_neg_left]
  rw [hcov.inner_curvatureTensor_eq_neg x u v u v,
    real_inner_comm u (cov.curvatureTensor x u v v)]
  ring

private theorem symmNumerator_linear_comb (x : M) (u v : TangentSpace I x) (a b c d : ℝ) :
    ⟪cov.curvatureTensor x (a • u + b • v) (c • u + d • v) (c • u + d • v),
        a • u + b • v⟫_ℝ +
      ⟪cov.curvatureTensor x (c • u + d • v) (a • u + b • v) (a • u + b • v),
        c • u + d • v⟫_ℝ =
    (a * d - b * c) ^ 2 *
      (⟪cov.curvatureTensor x u v v, u⟫_ℝ + ⟪cov.curvatureTensor x v u u, v⟫_ℝ) := by
  have hR (p q r s : ℝ) :
      cov.curvatureTensor x (p • u + q • v) (r • u + s • v) =
        (p * s - q * r) • cov.curvatureTensor x u v := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cov.curvatureTensor_self, smul_zero, zero_add, add_zero,
      cov.curvatureTensor_antisymm x v u]
    module
  rw [hR a b c d, hR c d a b, cov.curvatureTensor_antisymm x v u]
  simp only [LinearMap.smul_apply, LinearMap.neg_apply, map_add, map_smul,
    inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **`GL₂(ℝ)` invariance of `symmSectionalCurvature`**: for every smooth connection `cov` on
`(M, g)` and any `a, b, c, d : ℝ` with `a * d - b * c ≠ 0`, replacing `(u, v)` by
`(a • u + b • v, c • u + d • v)` preserves `symmSectionalCurvature`. -/
theorem symmSectionalCurvature_linear_comb (x : M) (u v : TangentSpace I x) {a b c d : ℝ}
    (hdet : a * d - b * c ≠ 0) :
    cov.symmSectionalCurvature x (a • u + b • v) (c • u + d • v) =
      cov.symmSectionalCurvature x u v := by
  have hG : (Matrix.gram ℝ ![a • u + b • v, c • u + d • v]).det =
      (a * d - b * c) ^ 2 * (Matrix.gram ℝ ![u, v]).det := by
    rw [Matrix.real_det_gram_fin_two, Matrix.real_det_gram_fin_two]
    simp only [real_inner_self_eq_norm_sq]
    exact TauCeti.sq_sub_inner_sq_smul_add_smul a b c d u v
  rw [symmSectionalCurvature_apply, symmSectionalCurvature_apply,
    symmNumerator_linear_comb cov x u v a b c d, hG,
    show 2 * ((a * d - b * c) ^ 2 * (Matrix.gram ℝ ![u, v]).det) =
      (a * d - b * c) ^ 2 * (2 * (Matrix.gram ℝ ![u, v]).det) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hdet)]

/-- The **symmetrized plane sectional curvature** of a smooth connection `cov` on a subspace
`p ⊆ TangentSpace I x`, equal to `cov.symmSectionalCurvature` evaluated on an orthonormal basis of
`p` when `finrank ℝ p = 2`, and `0` otherwise. -/
def symmPlaneSectionalCurvature (x : M) (p : Submodule ℝ (TangentSpace I x)) : ℝ :=
  if h : Module.finrank ℝ p = 2 then
    let b := stdOrthonormalBasis ℝ p
    cov.symmSectionalCurvature x (b ⟨0, by omega⟩ : TangentSpace I x)
      (b ⟨1, by omega⟩ : TangentSpace I x)
  else 0

/-- Unfolding identity for `symmPlaneSectionalCurvature`. -/
theorem symmPlaneSectionalCurvature_def (x : M) (p : Submodule ℝ (TangentSpace I x)) :
    cov.symmPlaneSectionalCurvature x p =
      if h : Module.finrank ℝ p = 2 then
        let b := stdOrthonormalBasis ℝ p
        cov.symmSectionalCurvature x (b ⟨0, by omega⟩ : TangentSpace I x)
          (b ⟨1, by omega⟩ : TangentSpace I x)
      else 0 := by rfl

/-- On any `2`-dimensional tangent plane `p`, `symmPlaneSectionalCurvature` agrees with
`symmSectionalCurvature` evaluated on every linearly independent pair in `p`. -/
theorem symmPlaneSectionalCurvature_eq_symmSectionalCurvature (x : M)
    {p : Submodule ℝ (TangentSpace I x)} (hp : Module.finrank ℝ p = 2)
    {u v : TangentSpace I x} (hu : u ∈ p) (hv : v ∈ p) (hli : LinearIndependent ℝ ![u, v]) :
    cov.symmPlaneSectionalCurvature x p = cov.symmSectionalCurvature x u v := by
  rw [symmPlaneSectionalCurvature_def]
  simp only [hp, ↓reduceDIte]
  let b := stdOrthonormalBasis ℝ p
  let e₀ : p := b ⟨0, by omega⟩
  let e₁ : p := b ⟨1, by omega⟩
  let ev : Fin 2 ≃ Fin (Module.finrank ℝ p) := finCongr hp.symm
  have hrepr (w : p) : (w : TangentSpace I x) =
      ⟪(e₀ : TangentSpace I x), (w : TangentSpace I x)⟫_ℝ • (e₀ : TangentSpace I x) +
        ⟪(e₁ : TangentSpace I x), (w : TangentSpace I x)⟫_ℝ • (e₁ : TangentSpace I x) := by
    have hs := (b.sum_repr' w).symm
    rw [← ev.sum_comp, Fin.sum_univ_two] at hs
    exact congrArg Subtype.val hs
  have hu_eq := hrepr ⟨u, hu⟩
  have hv_eq := hrepr ⟨v, hv⟩
  dsimp only at hu_eq hv_eq
  let a : ℝ := ⟪(e₀ : TangentSpace I x), u⟫_ℝ
  let b₁ : ℝ := ⟪(e₁ : TangentSpace I x), u⟫_ℝ
  let c : ℝ := ⟪(e₀ : TangentSpace I x), v⟫_ℝ
  let d : ℝ := ⟪(e₁ : TangentSpace I x), v⟫_ℝ
  have hG_ne : (Matrix.gram ℝ ![u, v]).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  have hG_eq : (Matrix.gram ℝ ![u, v]).det =
      (a * d - b₁ * c) ^ 2 *
        (Matrix.gram ℝ ![(e₀ : TangentSpace I x), (e₁ : TangentSpace I x)]).det := by
    conv_lhs => rw [hu_eq, hv_eq]
    rw [Matrix.real_det_gram_fin_two, Matrix.real_det_gram_fin_two]
    simp only [real_inner_self_eq_norm_sq]
    exact TauCeti.sq_sub_inner_sq_smul_add_smul a b₁ c d
      (e₀ : TangentSpace I x) (e₁ : TangentSpace I x)
  have hdet : a * d - b₁ * c ≠ 0 := fun h0 ↦ hG_ne (by rw [hG_eq, h0]; simp)
  rw [hu_eq, hv_eq]
  exact (cov.symmSectionalCurvature_linear_comb x
    (e₀ : TangentSpace I x) (e₁ : TangentSpace I x) hdet).symm

/-- For any linearly independent pair `(u, v)`, `symmPlaneSectionalCurvature` on `span ℝ {u, v}`
equals `symmSectionalCurvature x u v`. -/
theorem symmPlaneSectionalCurvature_span_pair (x : M) {u v : TangentSpace I x}
    (hli : LinearIndependent ℝ ![u, v]) :
    cov.symmPlaneSectionalCurvature x (Submodule.span ℝ {u, v}) =
      cov.symmSectionalCurvature x u v := by
  have hrange : Set.range ![u, v] = ({u, v} : Set (TangentSpace I x)) := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hdim : Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact cov.symmPlaneSectionalCurvature_eq_symmSectionalCurvature x hdim
    (Submodule.subset_span (Set.mem_insert u {v}))
    (Submodule.subset_span (Set.mem_insert_of_mem u rfl)) hli

/-- **Two-plane basis independence**: any two linearly independent tangent pairs spanning the same
`2`-plane yield the same `symmSectionalCurvature`. -/
theorem symmSectionalCurvature_eq_of_span_eq (x : M) {u v u' v' : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) (huv' : LinearIndependent ℝ ![u', v'])
    (hspan : Submodule.span ℝ {u, v} = Submodule.span ℝ {u', v'}) :
    cov.symmSectionalCurvature x u v = cov.symmSectionalCurvature x u' v' := by
  rw [← cov.symmPlaneSectionalCurvature_span_pair x huv, hspan,
    cov.symmPlaneSectionalCurvature_span_pair x huv']

/-- On any `2`-dimensional plane `p` containing an orthonormal pair `(e₁, e₂)`,
`symmPlaneSectionalCurvature` equals `(⟪R(e₁, e₂) e₂, e₁⟫ + ⟪R(e₂, e₁) e₁, e₂⟫) / 2`. -/
theorem symmPlaneSectionalCurvature_eq_of_orthonormal (x : M)
    {p : Submodule ℝ (TangentSpace I x)} (hp : Module.finrank ℝ p = 2)
    {e₁ e₂ : TangentSpace I x} (he₁ : e₁ ∈ p) (he₂ : e₂ ∈ p) (he : Orthonormal ℝ ![e₁, e₂]) :
    cov.symmPlaneSectionalCurvature x p =
      (⟪cov.curvatureTensor x e₁ e₂ e₂, e₁⟫_ℝ + ⟪cov.curvatureTensor x e₂ e₁ e₁, e₂⟫_ℝ) / 2 := by
  rw [cov.symmPlaneSectionalCurvature_eq_symmSectionalCurvature x hp he₁ he₂ he.linearIndependent,
    cov.symmSectionalCurvature_eq_of_orthonormal x he]

end SymmSectionalCurvature

section SnmSymmSectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Explicit orthonormal-pair formula for the Mihai–Mihai symmetrized sectional curvature of
`semiSymmetricNonMetricConnection I M P`:
`K̃(e₁, e₂) = K(e₁, e₂) - (⟪∇_{e₁} P, e₁⟫ + ⟪∇_{e₂} P, e₂⟫) / 2 + (⟪P x, e₁⟫² + ⟪P x, e₂⟫²) / 2`.
-/
theorem symmSectionalCurvature_semiSymmetricNonMetricConnection_of_orthonormal
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) {e₁ e₂ : TangentSpace I x} (he : Orthonormal ℝ ![e₁, e₂]) :
    (semiSymmetricNonMetricConnection I M P).symmSectionalCurvature x e₁ e₂ =
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          x e₁ e₂ -
        (⟪leviCivitaConnection I M P x e₁, e₁⟫_ℝ + ⟪leviCivitaConnection I M P x e₂, e₂⟫_ℝ) / 2 +
        (⟪P x, e₁⟫_ℝ ^ 2 + ⟪P x, e₂⟫_ℝ ^ 2) / 2 := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have he_swap : Orthonormal ℝ ![e₂, e₁] := by
    rw [orthonormal_iff_ite] at he ⊢
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using he 1 1
    · simpa using he 1 0
    · simpa using he 0 1
    · simpa using he 0 0
  have hLC : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y)
      (leviCivitaConnection I M) := isMetricCompatible_leviCivitaConnection I
  rw [(semiSymmetricNonMetricConnection I M P).symmSectionalCurvature_eq_of_orthonormal x he,
    inner_curvatureTensor_semiSymmetricNonMetricConnection_of_orthonormal hP x he,
    inner_curvatureTensor_semiSymmetricNonMetricConnection_of_orthonormal hP x he_swap,
    ← (leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal hLC x e₁ e₂ he,
    ← (leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal hLC x e₂ e₁ he_swap,
    hLC.sectionalCurvature_comm x e₂ e₁]
  ring

end SnmSymmSectionalCurvature

/-! ### Section 5: Concrete Euclidean witnesses -/

section EuclideanWitnesses

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "e3Vec" =>
  fun (x : E3) (i : Fin 3) ↦ @id (TangentSpace 𝓘(ℝ, E3) x) (EuclideanSpace.single i (1 : ℝ))
local notation "e3Unit0" => fun (x : E3) ↦ e3Vec x 0

private theorem inner_e3Vec' (x : E3) (i j : Fin 3) :
    ⟪e3Vec x i, e3Vec x j⟫_ℝ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]

private theorem orthonormal_e3Vec_pair (x : E3) {i j : Fin 3} (hij : i ≠ j) :
    Orthonormal ℝ ![e3Vec x i, e3Vec x j] := by
  rw [orthonormal_iff_ite]
  intro a b
  fin_cases a <;> fin_cases b
  · change ⟪e3Vec x i, e3Vec x i⟫_ℝ = _
    rw [inner_e3Vec']; simp
  · change ⟪e3Vec x i, e3Vec x j⟫_ℝ = _
    rw [inner_e3Vec']; simp [hij]
  · change ⟪e3Vec x j, e3Vec x i⟫_ℝ = _
    rw [inner_e3Vec']; simp [hij.symm]
  · change ⟪e3Vec x j, e3Vec x j⟫_ℝ = _
    rw [inner_e3Vec']; simp

private theorem contMDiff_e3Unit0' : CMDiff ∞ (T% e3Unit0) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private theorem leviCivita_e3Unit0' (x : E3) :
    leviCivitaConnection 𝓘(ℝ, E3) E3 e3Unit0 x = 0 :=
  TauCeti.Manifold.leviCivitaConnection_const_model_space (EuclideanSpace.single (0 : Fin 3) 1) x

/-- On `EuclideanSpace ℝ (Fin 3)` with constant unit generator `e₀`, the curvature pairing on
`(e₀, e₁)` vanishes: `⟪R̃(e₀, e₁) e₁, e₀⟫ = 0`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_inner_zero_one (x : E3) :
    ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).curvatureTensor x
        (e3Vec x 0) (e3Vec x 1) (e3Vec x 1),
      e3Vec x 0⟫_ℝ = 0 := by
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection_of_orthonormal
      contMDiff_e3Unit0' x (orthonormal_e3Vec_pair x (by decide)),
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space,
    leviCivita_e3Unit0', inner_e3Vec']
  simp

/-- On `EuclideanSpace ℝ (Fin 3)` with constant unit generator `e₀`, the curvature pairing on the
swapped orthonormal pair `(e₁, e₀)` equals `1`: `⟪R̃(e₁, e₀) e₀, e₁⟫ = 1`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_inner_one_zero (x : E3) :
    ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).curvatureTensor x
        (e3Vec x 1) (e3Vec x 0) (e3Vec x 0),
      e3Vec x 1⟫_ℝ = 1 := by
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection_of_orthonormal
      contMDiff_e3Unit0' x (orthonormal_e3Vec_pair x (by decide)),
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space,
    leviCivita_e3Unit0', inner_e3Vec']
  simp

/-- **Basis-dependence witness**: on `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the orthonormal
bases `(e₀, e₁)` and `(e₁, e₀)` of `span {e₀, e₁}` give distinct unsymmetrized curvature pairings
`⟪R̃(e₀, e₁) e₁, e₀⟫ ≠ ⟪R̃(e₁, e₀) e₀, e₁⟫`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_unsymm_ne (x : E3) :
    ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).curvatureTensor x
        (e3Vec x 0) (e3Vec x 1) (e3Vec x 1),
      e3Vec x 0⟫_ℝ ≠
    ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).curvatureTensor x
        (e3Vec x 1) (e3Vec x 0) (e3Vec x 0),
      e3Vec x 1⟫_ℝ := by
  rw [semiSymmetricNonMetricConnection_const_euclid3_inner_zero_one,
    semiSymmetricNonMetricConnection_const_euclid3_inner_one_zero]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the symmetrized plane sectional curvature on
`span {e₀, e₁}` equals `1 / 2`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_plane_zero_one (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).symmPlaneSectionalCurvature x
      (Submodule.span ℝ {e3Vec x 0, e3Vec x 1}) = 1 / 2 := by
  have horth := orthonormal_e3Vec_pair x (i := 0) (j := 1) (by decide)
  rw [symmPlaneSectionalCurvature_span_pair _ x horth.linearIndependent,
    symmSectionalCurvature_eq_of_orthonormal _ x horth,
    semiSymmetricNonMetricConnection_const_euclid3_inner_zero_one,
    semiSymmetricNonMetricConnection_const_euclid3_inner_one_zero]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the symmetrized plane sectional curvature on
`span {e₁, e₂}` (orthogonal to `e₀`) equals `0`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_plane_one_two (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 e3Unit0).symmPlaneSectionalCurvature x
      (Submodule.span ℝ {e3Vec x 1, e3Vec x 2}) = 0 := by
  have horth := orthonormal_e3Vec_pair x (i := 1) (j := 2) (by decide)
  rw [symmPlaneSectionalCurvature_span_pair _ x horth.linearIndependent,
    symmSectionalCurvature_semiSymmetricNonMetricConnection_of_orthonormal
      contMDiff_e3Unit0' x horth,
    (leviCivitaConnection 𝓘(ℝ, E3) E3).sectionalCurvature_eq_of_orthonormal _ x _ _ horth,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space,
    leviCivita_e3Unit0', inner_e3Vec', inner_e3Vec']
  simp

/-- **Dimension-one contrast**: on `EuclideanSpace ℝ (Fin 1)`, the constant unit field `e₀` is
nonzero and generates a torsion-free semi-symmetric non-metric connection that is nevertheless not
metric-compatible. -/
theorem semiSymmetricNonMetricConnection_const_euclid1_torsionFree_not_metric :
    constUnitFieldEuclid1 ≠ 0 ∧
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E1) E1 constUnitFieldEuclid1).IsTorsionFree ∧
      ¬ CovariantDerivative.IsMetricCompatible (V := fun x : E1 ↦ TangentSpace 𝓘(ℝ, E1) x)
        (semiSymmetricNonMetricConnection 𝓘(ℝ, E1) E1 constUnitFieldEuclid1) := by
  have hne : constUnitFieldEuclid1 ≠ 0 :=
    semiSymmetricMetricConnection_const_euclid1_isTorsionFree.1
  refine ⟨hne, isTorsionFree_semiSymmetricNonMetricConnection_of_finrank_le_one (by simp) _, ?_⟩
  rw [isMetricCompatible_semiSymmetricNonMetricConnection_iff (by simp)]
  exact hne

end EuclideanWitnesses

/-! ### Section 6: Agashe–Chafle submanifold Gauss formula and Gauss curvature equation -/

section Submanifold

open TauCeti TauCeti.Manifold

section TangentialPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **tangential part** `P^⊤` on `M` of an ambient vector field `P` on `F` along `f : M → F`,
defined at `x : M` via Riesz representation of `w ↦ ⟪P₀(f x), df_x w⟫`. -/
def tangentialPart (f : M → F) (P : Π y : F, TangentSpace 𝓘(ℝ, F) y) (x : M) :
    TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x
    ((innerSL ℝ (tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)))).comp (mvfderiv I f x))

/-- Unfolding identity for `tangentialPart`. -/
theorem tangentialPart_def (f : M → F) (P : Π y : F, TangentSpace 𝓘(ℝ, F) y) (x : M) :
    tangentialPart I f P x =
      Riemannian.Tensor.rieszDual (I := I) x
        ((innerSL ℝ (tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)))).comp
          (mvfderiv I f x)) := by rfl

/-- Defining Riesz inner-product property of `tangentialPart`:
`⟪tangentialPart I f P x, w⟫ = ⟪P₀(f x), df_x w⟫`. -/
@[simp, grind =]
theorem inner_tangentialPart (f : M → F) (P : Π y : F, TangentSpace 𝓘(ℝ, F) y) (x : M)
    (w : TangentSpace I x) :
    ⟪tangentialPart I f P x, w⟫_ℝ =
      ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)), mvfderiv I f x w⟫_ℝ := by
  simp [tangentialPart]

/-- Symmetric inner-product evaluation of `tangentialPart`:
`⟪w, tangentialPart I f P x⟫ = ⟪df_x w, P₀(f x)⟫`. -/
@[simp, grind =]
theorem inner_tangentialPart_right (f : M → F) (P : Π y : F, TangentSpace 𝓘(ℝ, F) y) (x : M)
    (w : TangentSpace I x) :
    ⟪w, tangentialPart I f P x⟫_ℝ =
      ⟪mvfderiv I f x w, tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))⟫_ℝ := by
  rw [real_inner_comm, inner_tangentialPart, real_inner_comm]

variable {I} in
/-- Along a `C¹` isometric immersion `f : M → F`, `df_x (tangentialPart I f P x)` is the orthogonal
projection of `P₀(f x)` onto `range (df_x)`. -/
theorem mvfderiv_tangentialPart
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) 1 f)
    (P : Π y : F, TangentSpace 𝓘(ℝ, F) y) (x : M) :
    mvfderiv I f x (tangentialPart I f P x) =
      (LinearMap.range (mvfderiv I f x).toLinearMap).starProjection
        (tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))) := by
  let K := LinearMap.range (mvfderiv I f x).toLinearMap
  let p₀ : F := tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))
  let u₁ : F := mvfderiv I f x (tangentialPart I f P x)
  let u₂ : F := K.starProjection p₀
  have hmem : u₁ - u₂ ∈ K :=
    K.sub_mem (LinearMap.mem_range_self _ _) (Submodule.starProjection_apply_mem K p₀)
  have hzero_inner : ∀ k ∈ K, ⟪k, u₁ - u₂⟫_ℝ = 0 := by
    rintro _ ⟨w, rfl⟩
    change ⟪mvfderiv I f x w, u₁ - u₂⟫_ℝ = 0
    have hk_proj : K.starProjection (mvfderiv I f x w) = mvfderiv I f x w :=
      Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)
    have hu₂ : ⟪mvfderiv I f x w, u₂⟫_ℝ = ⟪mvfderiv I f x w, p₀⟫_ℝ := by
      dsimp only [u₂]
      rw [← Submodule.inner_starProjection_left_eq_right, hk_proj]
    have hu₁ : ⟪mvfderiv I f x w, u₁⟫_ℝ = ⟪mvfderiv I f x w, p₀⟫_ℝ := by
      change ⟪mvfderiv I f x w, mvfderiv I f x (tangentialPart I f P x)⟫_ℝ = _
      rw [← Manifold.inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv, inner_tangentialPart_right]
    rw [inner_sub_right, hu₁, hu₂, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hzero_inner (u₁ - u₂) hmem))

end TangentialPart

section TangentialPartSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- When `f : M → F` and the ambient vector field `P` on `F` are smooth, `tangentialPart I f P` is
a smooth vector field on `M`. -/
theorem contMDiff_tangentialPart {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {P : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hP : CMDiff ∞ (T% P)) :
    CMDiff ∞ (T% (tangentialPart I f P)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hP_cd : ContDiff ℝ ∞ (fun y : F ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (P y)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hP
  have hPf : ContMDiff I 𝓘(ℝ, F) ∞ (fun y : M ↦ tangentSpaceCastModel 𝓘(ℝ, F) (f y) (P (f y))) :=
    hP_cd.contMDiff.comp hf
  intro x
  have hopen : IsOpen (chartAt H x).source := (chartAt H x).open_source
  refine Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x) fun j ↦ ?_
  have hframe := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j
  rw [TangentBundle.trivializationAt_baseSet] at hframe
  have hdf : ContMDiffAt I 𝓘(ℝ, F) ∞
      (fun y ↦ mvfderiv I f y (Riemannian.Tensor.chartLocalFrame (I := I) x j y)) x :=
    ((hf.contMDiffOn (s := (chartAt H x).source)).contMDiffOn_mvfderiv_apply hopen hframe
      (by simp)).contMDiffAt (hopen.mem_nhds (mem_chart_source H x))
  have hpair : ContMDiffAt I 𝓘(ℝ, F × F) ∞
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) (f y) (P (f y)),
        mvfderiv I f y (Riemannian.Tensor.chartLocalFrame (I := I) x j y))) x :=
    (hPf x).prodMk_space hdf
  exact (contDiff_fst.inner ℝ contDiff_snd).contMDiff.contMDiffAt.comp x hpair

end TangentialPartSmooth

section SubmanifoldGauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Agashe–Chafle submanifold Gauss decomposition**: along a `C²` isometric immersion
`f : M → F`, the ambient semi-symmetric non-metric directional derivative of `df(V)` decomposes
into the pushforward of the intrinsic `P^⊤`-generated semi-symmetric non-metric connection on `M`
plus the Levi-Civita second fundamental form `II_f` (`h = h^0`). -/
theorem snm_gauss_formula [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) 2 f)
    (P : Π y : F, TangentSpace 𝓘(ℝ, F) y) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u +
        ⟪mvfderiv I f x (V x), tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))⟫_ℝ •
          mvfderiv I f x u =
      mvfderiv I f x (semiSymmetricNonMetricConnection I M (tangentialPart I f P) V x u) +
        secondFundamentalForm I f x u (V x) := by
  have hLC := secondFundamentalForm_eq_sub_leviCivita I hf hV u
  rw [semiSymmetricNonMetricConnection_apply, map_add, map_smul, inner_tangentialPart_right]
  calc
    mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u +
        ⟪mvfderiv I f x (V x), tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))⟫_ℝ •
          mvfderiv I f x u
      = mvfderiv I f x (leviCivitaConnection I M V x u) +
          (mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u -
            mvfderiv I f x (leviCivitaConnection I M V x u)) +
          ⟪mvfderiv I f x (V x), tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))⟫_ℝ •
            mvfderiv I f x u := by abel
    _ = mvfderiv I f x (leviCivitaConnection I M V x u) +
          ⟪mvfderiv I f x (V x), tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))⟫_ℝ •
            mvfderiv I f x u +
          secondFundamentalForm I f x u (V x) := by rw [← hLC]; abel

/-- Subtracting the intrinsic semi-symmetric non-metric covariant derivative from the ambient
semi-symmetric non-metric derivative yields the Levi-Civita second fundamental form (`h = h^0`). -/
theorem secondFundamentalForm_eq_sub_semiSymmetricNonMetric [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) 2 f)
    (P : Π y : F, TangentSpace 𝓘(ℝ, F) y) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    secondFundamentalForm I f x u (V x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u +
        ⟪mvfderiv I f x (V x), tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x))⟫_ℝ •
          mvfderiv I f x u -
        mvfderiv I f x (semiSymmetricNonMetricConnection I M (tangentialPart I f P) V x u) := by
  rw [snm_gauss_formula I hf P hV u, add_sub_cancel_left]

end SubmanifoldGauss

section GaussCurvatureEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Tangential-derivative Weingarten relation**: along a smooth isometric immersion `f : M → F`,
`⟪w, ∇_u P^⊤⟫ = ⟪df_x w, ∇⁰_{df_x u} P⟫ + ⟪P₀(f x), II_f(u, w)⟫`. -/
theorem inner_leviCivitaConnection_tangentialPart
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) ∞ f)
    {P : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hP : CMDiff ∞ (T% P))
    (x : M) (u w : TangentSpace I x) :
    ⟪w, leviCivitaConnection I M (tangentialPart I f P) x u⟫_ℝ =
      ⟪(tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x w),
          leviCivitaConnection 𝓘(ℝ, F) F P (f x)
            ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x u))⟫_ℝ +
        ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)), secondFundamentalForm I f x u w⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf2 : IsIsometricImmersion I 𝓘(ℝ, F) 2 f := hf.of_le (by simp)
  let P₀ : F → F := fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (P y)
  have hP_cd : ContDiff ℝ ∞ P := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hP
  have hP₀_diff : DifferentiableAt ℝ P₀ (f x) := (hP_cd.differentiable (by simp)) (f x)
  have hP_diff : DifferentiableAt ℝ P (f x) := (hP_cd.differentiable (by simp)) (f x)
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hPtop : CMDiff ∞ (T% (tangentialPart I f P)) := contMDiff_tangentialPart hf.contMDiff hP
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hPtopd : MDiffAt (T% (tangentialPart I f P)) x := hPtop.mdifferentiableAt (by simp)
  have hwayA :=
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq U hPtopd hWd
  dsimp only at hwayA
  have hfun : (fun y ↦ ⟪tangentialPart I f P y, W y⟫_ℝ) =
      fun y ↦ ⟪P₀ (f y), mvfderiv I f y (W y)⟫_ℝ :=
    funext fun y ↦ inner_tangentialPart I f P y (W y)
  have hmd_Pf : MDiffAt (P₀ ∘ f) x :=
    hP₀_diff.mdifferentiableAt.comp x (hf.mdifferentiableAt (by simp) x)
  have hmd_dfW : MDiffAt (fun y ↦ mvfderiv I f y (W y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply (hf2.contMDiff x) le_rfl hWd
  have hwayB := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hmd_Pf hmd_dfW (U x)
  rw [hfun] at hwayA
  have hcomp : mvfderiv I (P₀ ∘ f) x (U x) =
      tangentSpaceCastModel 𝓘(ℝ, F) (f x)
        (leviCivitaConnection 𝓘(ℝ, F) F P (f x)
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x (U x)))) := by
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hP₀_diff
        (hf.mdifferentiableAt (by simp) x) (U x),
      leviCivitaConnection_eq_fderiv_model_space hP_diff (mvfderiv I f x (U x))]
    rfl
  have hII := secondFundamentalForm_eq_sub_leviCivita I hf2 hWd (U x)
  have hcast_inner :
      ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x)
          (leviCivitaConnection 𝓘(ℝ, F) F P (f x)
            ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x (U x)))),
        mvfderiv I f x (W x)⟫_ℝ =
      ⟪(tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x (W x)),
        leviCivitaConnection 𝓘(ℝ, F) F P (f x)
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x (U x)))⟫_ℝ := by
    rw [real_inner_comm]
    rfl
  have hLCW : ⟪tangentialPart I f P x, leviCivitaConnection I M W x (U x)⟫_ℝ =
      ⟪P₀ (f x), mvfderiv I f x (leviCivitaConnection I M W x (U x))⟫_ℝ :=
    inner_tangentialPart I f P x _
  change mvfderiv I (fun y ↦ ⟪(P₀ ∘ f) y, mvfderiv I f y (W y)⟫_ℝ) x (U x) = _ at hwayA
  rw [hwayB, hcomp, hcast_inner,
    show mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (U x) =
      secondFundamentalForm I f x (U x) (W x) +
        mvfderiv I f x (leviCivitaConnection I M W x (U x)) by
      rw [hII, sub_add_cancel],
    inner_add_right, hLCW,
    real_inner_comm (W x) (leviCivitaConnection I M (tangentialPart I f P) x (U x))] at hwayA
  dsimp only [Function.comp_apply] at hwayA
  linarith

/-- **Agashe–Chafle Gauss curvature equation**: for a smooth isometric immersion `f : M → F` into a
finite-dimensional real inner product space `F` endowed with the semi-symmetric non-metric
connection generated by a smooth vector field `P`, the curvature tensor of the induced intrinsic
semi-symmetric non-metric connection on `M` satisfies
`⟪R̂(u, v) w, z⟫ = ⟪R̃(df u, df v) df w, df z⟫ - ⟪II(u, w), II(v, z)⟫ + ⟪II(u, z), II(v, w)⟫`
`  + ⟪P₀(f x), II(u, w)⟫ ⟪v, z⟫ - ⟪P₀(f x), II(v, w)⟫ ⟪u, z⟫`. -/
theorem inner_curvatureTensor_semiSymmetricNonMetricConnection_immersion
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) ∞ f)
    {P : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I M (tangentialPart I f P)) ∞]
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, F) F P) ∞]
    (x : M) (u v w z : TangentSpace I x) :
    ⟪(semiSymmetricNonMetricConnection I M (tangentialPart I f P)).curvatureTensor x u v w, z⟫_ℝ =
      ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, F) F P).curvatureTensor (f x)
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x u))
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x v))
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x w)),
        (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x z)⟫_ℝ -
        ⟪secondFundamentalForm I f x u w, secondFundamentalForm I f x v z⟫_ℝ +
        ⟪secondFundamentalForm I f x u z, secondFundamentalForm I f x v w⟫_ℝ +
        ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)),
          secondFundamentalForm I f x u w⟫_ℝ * ⟪v, z⟫_ℝ -
        ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)),
          secondFundamentalForm I f x v w⟫_ℝ * ⟪u, z⟫_ℝ := by
  have hf3 : IsIsometricImmersion I 𝓘(ℝ, F) 3 f := hf.of_le (by simp)
  have hPtop : CMDiff ∞ (T% (tangentialPart I f P)) := contMDiff_tangentialPart hf.contMDiff hP
  have hiso (a b : TangentSpace I x) :
      ⟪(tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x a),
        (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x b)⟫_ℝ = ⟪a, b⟫_ℝ := by
    change ⟪mvfderiv I f x a, mvfderiv I f x b⟫_ℝ = ⟪a, b⟫_ℝ
    rw [← Manifold.inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  have hPinner (a : TangentSpace I x) :
      ⟪(tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x a), P (f x)⟫_ℝ =
        ⟪a, tangentialPart I f P x⟫_ℝ := by
    rw [inner_tangentialPart_right]
    rfl
  rw [curvatureTensor_semiSymmetricNonMetricConnection hPtop x u v w,
    curvatureTensor_semiSymmetricNonMetricConnection hP (f x),
    semiSymmetricNonMetricAlpha_def, semiSymmetricNonMetricAlpha_def,
    semiSymmetricNonMetricAlpha_def, semiSymmetricNonMetricAlpha_def,
    curvatureTensor_leviCivitaConnection_model_space]
  simp only [LinearMap.zero_apply, inner_zero_left, inner_add_left, inner_sub_left,
    real_inner_smul_left, hiso, hPinner]
  rw [inner_curvatureTensor_eq_secondFundamentalForm I hf3 x u v w z,
    inner_leviCivitaConnection_tangentialPart I hf hP x u w,
    inner_leviCivitaConnection_tangentialPart I hf hP x v w,
    real_inner_comm (secondFundamentalForm I f x v w) (secondFundamentalForm I f x u z)]
  ring

/-- **Codimension-one Agashe–Chafle Gauss equation**: when `finrank ℝ F = finrank ℝ E + 1` and
`ν ∈ (range df_x)ᗮ` is a unit normal (`‖ν‖ = 1`), the normal projections in the Gauss curvature
equation factor through `ν` as `⟪P₀(f x), ν⟫ * ⟪II(u, w), ν⟫`. -/
theorem inner_curvatureTensor_semiSymmetricNonMetricConnection_codim_one
    (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {f : M → F} (hf : IsIsometricImmersion I 𝓘(ℝ, F) ∞ f)
    {P : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I M (tangentialPart I f P)) ∞]
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, F) F P) ∞]
    (x : M) {ν : F} (hν_orth : ν ∈ (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (u v w z : TangentSpace I x) :
    ⟪(semiSymmetricNonMetricConnection I M (tangentialPart I f P)).curvatureTensor x u v w, z⟫_ℝ =
      ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, F) F P).curvatureTensor (f x)
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x u))
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x v))
          ((tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x w)),
        (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).symm (mvfderiv I f x z)⟫_ℝ -
        ⟪secondFundamentalForm I f x u w, secondFundamentalForm I f x v z⟫_ℝ +
        ⟪secondFundamentalForm I f x u z, secondFundamentalForm I f x v w⟫_ℝ +
        ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)), ν⟫_ℝ *
          ⟪secondFundamentalForm I f x u w, ν⟫_ℝ * ⟪v, z⟫_ℝ -
        ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)), ν⟫_ℝ *
          ⟪secondFundamentalForm I f x v w, ν⟫_ℝ * ⟪u, z⟫_ℝ := by
  let K := LinearMap.range (mvfderiv I f x).toLinearMap
  have hKorth_dim : Module.finrank ℝ Kᗮ = 1 := by
    have hK_dim : Module.finrank ℝ K = Module.finrank ℝ E := by
      have hinj : Function.Injective (mvfderiv I f x).toLinearMap := fun a b hab ↦ by
        have hab' : mvfderiv I f x a = mvfderiv I f x b := hab
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hab'
        exact hf.mfderiv_injective x ((NormedSpace.fromTangentSpace (f x)).injective hab')
      rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace]
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    omega
  have hν_ne : (⟨ν, hν_orth⟩ : Kᗮ) ≠ 0 := fun h0 ↦ by
    have hv0 : ν = 0 := congrArg Subtype.val h0
    rw [hv0, norm_zero] at hν_norm
    norm_num at hν_norm
  have hν_inner : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  have horth_eq (q : F) (hq : q ∈ Kᗮ) : q = ⟪q, ν⟫_ℝ • ν := by
    have htop : (ℝ ∙ (⟨ν, hν_orth⟩ : Kᗮ)) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton hν_ne, hKorth_dim]
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (show (⟨q, hq⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
    have hqc : c • ν = q := congrArg Subtype.val hc
    rw [← hqc, real_inner_smul_left, hν_inner, mul_one]
  have hII_factor (a b : TangentSpace I x) :
      ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)), secondFundamentalForm I f x a b⟫_ℝ =
        ⟪tangentSpaceCastModel 𝓘(ℝ, F) (f x) (P (f x)), ν⟫_ℝ *
          ⟪secondFundamentalForm I f x a b, ν⟫_ℝ := by
    conv_lhs =>
      rw [horth_eq _ (secondFundamentalForm_mem_orthogonal_range I f x a b),
        real_inner_smul_right, mul_comm]
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection_immersion I hf hP x u v w z,
    hII_factor u w, hII_factor v w]

end GaussCurvatureEquation

end Submanifold

end CovariantDerivative
