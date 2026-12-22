module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm

import PaperLib.Analysis.Convex.Majorization
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MoorePenrose
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef

/-!
# Unitarily Invariant Matrix Norms, Majorization, and Strict Convexity

Develops reusable theory for unitarily invariant matrix norms, spectral bounds for pseudoinverses
and matrix square roots, multiplicative weak majorization, and Ziętak's characterization of
essential strict convexity in terms of the representing symmetric gauge:

1. **Symmetric gauge uniqueness, faithfulness, and matrix seminorm packaging**:
   `TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm`, `eq_zero_iff_gauge`,
   `forall_eq_zero_of_ne_zero`, `gauge_eq_of_forall_map_eq`, and
   `Seminorm.IsSymmetricGauge.pos_single_zero`.
2. **Smallest nonzero singular value and spectral pseudoinverse / contraction bounds**:
   `Matrix.minNonzeroSingularValue`, `l2_opNorm_pinv_eq_inv_minNonzeroSingularValue`,
   `PosSemidef.singularValues_cfc_sqrt`, `PosDef.singularValues_inv_cfc_sqrt`,
   `PosDef.l2_opNorm_inv_cfc_sqrt`, `PosDef.minNonzeroSingularValue_inv_cfc_sqrt`,
   `l2_opNorm_le_one_iff_mul_transpose_le_one`, `l2_opNorm_le_one_iff_transpose_mul_le_one`,
   and `posSemidef_fromBlocks_one_iff_mul_transpose_le_one`.
3. **Multiplicative weak majorization and Horn's triple product inequality**:
   `TauCeti.IsWeaklyMajorizedBy.mul_right_of_antitone` / `mul_left_of_antitone`,
   `LinearMap.isWeaklyMajorizedBy_singularValues_comp` / `_comp_comp`, and
   `Seminorm.IsSymmetricGauge.apply_singularValues_comp_comp_le` / `_mul_mul_le`.
4. **Essential strict convexity (Ziętak 1988)**:
   `TauCeti.UnitarilyInvariantSeminorm.sameRay_add_iff_gauge` and
   `strictConvex_matrixClosedBall_iff_gauge`.
5. **Non-vacuity and sharpness witnesses (`Fin 2`)**:
   strict convexity of the Frobenius unit ball, non-strict convexity of the spectral and nuclear
   unit balls, and strict inequality in Horn's triple product bound.

## References

* Amir Shakouri, Henk J. van Waarde, M. Kanat Camlibel, *Chebyshev centers and radii for sets
  induced by quadratic matrix inequalities*, arXiv:2403.05315 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Module InnerProductSpace
open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Symmetric Gauge Uniqueness, Norm Faithfulness, and Matrix Seminorm Packaging -/

namespace Seminorm.IsSymmetricGauge

/-- A symmetric gauge takes the same value on every standard basis vector `Pi.single i 1`. -/
theorem apply_piSingle_eq {n : ℕ} {g : Seminorm ℝ (Fin n → ℝ)} (hg : g.IsSymmetricGauge)
    (i j : Fin n) : g (Pi.single i 1) = g (Pi.single j 1) := by
  rw [← show (Pi.single i (1 : ℝ)) ∘ Equiv.swap i j = Pi.single j (1 : ℝ) from by
      ext k; rcases eq_or_ne k j with rfl | hkj <;> rcases eq_or_ne k i with rfl | hki <;>
        simp [Equiv.swap_apply_of_ne_of_ne, Pi.single_eq_of_ne, *],
    hg.map_comp_perm (Equiv.swap i j)]

/-- Every symmetric gauge on `Fin n → ℝ` (`0 < n`) is bounded above by `(∑ i, |x i|) * g e₀`. -/
theorem apply_le_sum_abs_mul_single_zero {n : ℕ} [NeZero n] {g : Seminorm ℝ (Fin n → ℝ)}
    (hg : g.IsSymmetricGauge) (x : Fin n → ℝ) :
    g x ≤ (∑ i : Fin n, |x i|) * g (Pi.single 0 1) := by
  calc g x = g (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) :=
        congrArg g (by ext j; simp [Finset.sum_apply, Pi.single_apply])
    _ ≤ ∑ i : Fin n, g (x i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive g (map_zero g).le (map_add_le_add g) _ _
    _ = ∑ i : Fin n, |x i| * g (Pi.single 0 1) := Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul_eq_mul, Real.norm_eq_abs, hg.apply_piSingle_eq i 0]
    _ = (∑ i : Fin n, |x i|) * g (Pi.single 0 1) := (Finset.sum_mul _ _ _).symm

/-- Each scaled coordinate `|x i| * g e₀` is bounded above by `g x` for a symmetric gauge. -/
theorem abs_mul_single_zero_le {n : ℕ} [NeZero n] {g : Seminorm ℝ (Fin n → ℝ)}
    (hg : g.IsSymmetricGauge) (x : Fin n → ℝ) (i : Fin n) :
    |x i| * g (Pi.single 0 1) ≤ g x := by
  calc |x i| * g (Pi.single 0 1) = |x i| * g (Pi.single i 1) := by rw [hg.apply_piSingle_eq i 0]
    _ = g (x i • Pi.single i (1 : ℝ)) := by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ g x := hg.apply_le_of_abs_le fun j ↦ by
        rcases eq_or_ne j i with rfl | hji <;> simp [Pi.single_eq_of_ne, *]

/-- If a symmetric gauge on `Fin n → ℝ` (`0 < n`) is not identically zero, then `0 < g e₀`. -/
theorem pos_single_zero_of_ne_zero {n : ℕ} [NeZero n] {g : Seminorm ℝ (Fin n → ℝ)}
    (hg : g.IsSymmetricGauge) (hne : ∃ x : Fin n → ℝ, g x ≠ 0) : 0 < g (Pi.single 0 1) := by
  obtain ⟨x, hx⟩ := hne; refine lt_of_le_of_ne (apply_nonneg g _) fun h0 ↦ hx ?_
  have hle := hg.apply_le_sum_abs_mul_single_zero x; rw [← h0, mul_zero] at hle
  exact le_antisymm hle (apply_nonneg g x)

/-- If `0 < n` and a symmetric gauge on `Fin n → ℝ` is definite, then `0 < g (Pi.single 0 1)`. -/
theorem pos_single_zero {n : ℕ} [NeZero n] {g : Seminorm ℝ (Fin n → ℝ)}
    (hg : g.IsSymmetricGauge) (h0 : ∀ x : Fin n → ℝ, g x = 0 → x = 0) : 0 < g (Pi.single 0 1) :=
  hg.pos_single_zero_of_ne_zero ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun (h0 _ h) 0⟩
end Seminorm.IsSymmetricGauge

namespace TauCeti.UnitarilyInvariantSeminorm
/-- Packages a unitarily invariant seminorm on
`EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)` as a
`Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ)`. -/
def toMatrixSeminorm {m n : ℕ}
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :
    Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ) :=
  N.toSeminorm.comp (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).toLinearMap

/-- Definitional expansion of `TauCeti.UnitarilyInvariantSeminorm.toMatrixSeminorm`. -/
theorem toMatrixSeminorm_def {m n : ℕ}
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :
    N.toMatrixSeminorm =
      N.toSeminorm.comp
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).toLinearMap := rfl

@[simp, grind =]
theorem toMatrixSeminorm_apply {m n : ℕ}
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) : N.toMatrixSeminorm A = N A.toEuclideanLin := rfl

theorem toMatrixSeminorm_unitary_mul_unitary {m n : ℕ}
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (U : Matrix.unitaryGroup (Fin m) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    N.toMatrixSeminorm ((U : Matrix (Fin m) (Fin m) ℝ) * A * (V : Matrix (Fin n) (Fin n) ℝ)) =
      N.toMatrixSeminorm A := by
  simp only [toMatrixSeminorm_apply]; refine N.map_eq_of_singularValues_eq ?_
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul]

section GaugeUniqueness
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Faithfulness of a unitarily invariant seminorm is equivalent to faithfulness of its
representing symmetric gauge. -/
theorem eq_zero_iff_gauge (N : UnitarilyInvariantSeminorm 𝕜 E F) :
    (∀ A : E →ₗ[𝕜] F, N A = 0 → A = 0) ↔
      (∀ x : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ, N.gauge x = 0 → x = 0) := by
  set p := min (finrank 𝕜 E) (finrank 𝕜 F)
  let v : Fin p → E := stdOrthonormalBasis 𝕜 E ∘ Fin.castLE (min_le_left _ _)
  let w : Fin p → F := stdOrthonormalBasis 𝕜 F ∘ Fin.castLE (min_le_right _ _)
  have hv : Orthonormal 𝕜 v := (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ (Fin.castLE_injective _)
  have hw : Orthonormal 𝕜 w := (stdOrthonormalBasis 𝕜 F).orthonormal.comp _ (Fin.castLE_injective _)
  refine ⟨fun hN x hx ↦ ?_, fun hg A hA ↦ ?_⟩
  · have hD0 : ∑ i : Fin p, (x i : 𝕜) • (rankOne 𝕜 (w i) (v i)).toLinearMap = 0 :=
      hN _ (by rw [← N.gauge_apply hv hw x]; exact hx)
    ext i; have happly := LinearMap.congr_fun hD0 (v i)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply, LinearMap.zero_apply] at happly
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      simp [orthonormal_iff_ite.mp hv j i, hj]) (by simp), orthonormal_iff_ite.mp hv i i]
      at happly
    simp only [↓reduceIte, one_smul] at happly
    exact_mod_cast (smul_eq_zero.mp happly).resolve_right fun h0 ↦ by simpa [h0] using hw.1 i
  · rw [N.map_eq_gauge_singularValues] at hA; have hsing := hg _ hA
    have hall : ∀ k : ℕ, A.singularValues k = 0 := fun k ↦ by
      rcases lt_or_ge k p with hk | hk
      · exact congrFun hsing ⟨k, hk⟩
      · rcases le_total (finrank 𝕜 E) (finrank 𝕜 F) with hEF | hFE
        · exact A.singularValues_of_finrank_le (by simpa [p, min_eq_left hEF] using hk)
        · exact A.singularValues_of_finrank_le_right (by simpa [p, min_eq_right hFE] using hk)
    ext x; simp [A.apply_eq_sum_singularValues_smul x, hall]

/-- Any nonzero unitarily invariant seminorm on finite-dimensional inner product spaces is
automatically a norm (faithful). -/
theorem forall_eq_zero_of_ne_zero (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (hne : ∃ B : E →ₗ[𝕜] F, N B ≠ 0) : ∀ A : E →ₗ[𝕜] F, N A = 0 → A = 0 := by
  rw [N.eq_zero_iff_gauge]; obtain ⟨B, hB⟩ := hne; set p := min (finrank 𝕜 E) (finrank 𝕜 F)
  have hp : 0 < p := by
    by_contra hp0
    have hsub : Subsingleton (E →ₗ[𝕜] F) := by
      rcases Nat.min_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hp0) with hE | hF
      · have : Subsingleton E := finrank_zero_iff.mp hE; infer_instance
      · have : Subsingleton F := finrank_zero_iff.mp hF; infer_instance
    exact hB (by rw [Subsingleton.elim B 0, map_zero])
  have : NeZero p := ⟨hp.ne'⟩
  have hpos := N.isSymmetricGauge_gauge.pos_single_zero_of_ne_zero
    ⟨fun i ↦ B.singularValues i, by rwa [← N.map_eq_gauge_singularValues]⟩
  intro x hx; ext i; have hle := N.isSymmetricGauge_gauge.abs_mul_single_zero_le x i; rw [hx] at hle
  exact abs_nonpos_iff.mp (le_of_mul_le_mul_right (by simpa using hle) hpos)

/-- Uniqueness of the symmetric gauge representing a unitarily invariant seminorm. -/
theorem gauge_eq_of_forall_map_eq (N : UnitarilyInvariantSeminorm 𝕜 E F)
    {g : Seminorm ℝ (Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ)} (hg : g.IsSymmetricGauge)
    (h : ∀ A : E →ₗ[𝕜] F, N A = g fun i ↦ A.singularValues i) : N.gauge = g := by
  have hN : N = ofIsSymmetricGauge g hg := ext fun A ↦ by rw [h A, ofIsSymmetricGauge_apply]
  rw [hN, gauge_ofIsSymmetricGauge]
end GaugeUniqueness
end TauCeti.UnitarilyInvariantSeminorm

/-! ### 2. Smallest Nonzero Singular Value, Pseudoinverse Norm, Square Roots, and Contractions -/

namespace Matrix
/-- The smallest nonzero singular value of a real `m × n` matrix, or `0` when the matrix is zero
(i.e. has rank `0`). -/
def minNonzeroSingularValue {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if M.rank = 0 then 0 else M.toEuclideanLin.singularValues (M.rank - 1)

theorem minNonzeroSingularValue_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.minNonzeroSingularValue =
      if M.rank = 0 then 0 else M.toEuclideanLin.singularValues (M.rank - 1) := rfl

@[simp, grind =]
theorem minNonzeroSingularValue_zero {m n : ℕ} :
    (0 : Matrix (Fin m) (Fin n) ℝ).minNonzeroSingularValue = 0 := by
  simp [minNonzeroSingularValue_def]

theorem minNonzeroSingularValue_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ M.minNonzeroSingularValue := by
  rw [minNonzeroSingularValue_def]
  split_ifs <;> [exact le_rfl; exact M.toEuclideanLin.singularValues_nonneg _]

private lemma rank_eq_zero_iff_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    M.rank = 0 ↔ M = 0 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot,
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).map_eq_zero_iff]

theorem minNonzeroSingularValue_pos_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    0 < M.minNonzeroSingularValue ↔ M ≠ 0 := by
  rw [minNonzeroSingularValue_def]; by_cases hr : M.rank = 0
  · simp [(rank_eq_zero_iff_eq_zero M).mp hr]
  · have hM : M ≠ 0 := fun h ↦ hr ((rank_eq_zero_iff_eq_zero M).mpr h)
    simp only [hr, ↓reduceIte, hM, ne_eq, not_false_eq_true, iff_true]
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]; omega

theorem minNonzeroSingularValue_le_singularValues {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {i : ℕ} (hi : i < M.rank) :
    M.minNonzeroSingularValue ≤ M.toEuclideanLin.singularValues i := by
  have hr : M.rank ≠ 0 := by omega
  simp only [minNonzeroSingularValue_def, hr, ↓reduceIte]
  exact M.toEuclideanLin.singularValues_antitone (by omega)

@[simp, grind =]
theorem minNonzeroSingularValue_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Mᵀ.minNonzeroSingularValue = M.minNonzeroSingularValue := by
  have hsing : Mᵀ.toEuclideanLin.singularValues = M.toEuclideanLin.singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  simp [minNonzeroSingularValue_def, Matrix.rank_transpose, hsing]

/-- When `M ≠ 0`, there exist unit singular vectors `u` and `v` attaining
`M *ᵥ v = σ_*(M) • u` and `Mᵀ *ᵥ u = σ_*(M) • v`. -/
theorem exists_singularVectors_minNonzeroSingularValue {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M ≠ 0) :
    ∃ (u : Fin m → ℝ) (v : Fin n → ℝ),
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
        M *ᵥ v = M.minNonzeroSingularValue • u ∧
        Mᵀ *ᵥ u = M.minNonzeroSingularValue • v := by
  have hr_pos : 0 < M.rank := Nat.pos_of_ne_zero ((rank_eq_zero_iff_eq_zero M).not.mpr hM)
  have hr_le : M.rank ≤ n := by simpa using M.rank_le_card_width
  let T := M.toEuclideanLin
  let k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨M.rank - 1, by rw [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
  have hmin_eq : T.singularValues k = M.minNonzeroSingularValue := by
    simp [minNonzeroSingularValue_def, hr_pos.ne', T, k]
  have hsk_ne : T.singularValues k ≠ 0 := by
    rw [hmin_eq]; exact (minNonzeroSingularValue_pos_iff.mpr hM).ne'
  let vE : EuclideanSpace ℝ (Fin n) := T.rightSingularBasis k
  let uE : EuclideanSpace ℝ (Fin m) := T.leftSingularVector k
  have hdot {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (hx : ‖x‖ = 1) : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
  refine ⟨uE.ofLp, vE.ofLp,
    hdot uE (T.norm_leftSingularVector hsk_ne),
    hdot vE (T.rightSingularBasis.orthonormal.1 k), ?_, ?_⟩
  · have h1 := T.apply_rightSingularBasis k
    rw [RCLike.ofReal_real_eq_id, id_eq, hmin_eq] at h1
    simpa [T, vE, uE, Matrix.toLpLin_apply] using congrArg WithLp.ofLp h1
  · have h2 := T.adjoint_leftSingularVector k
    rw [RCLike.ofReal_real_eq_id, id_eq, hmin_eq] at h2
    have hadj : LinearMap.adjoint T = Mᵀ.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hadj] at h2
    simpa [vE, uE, Matrix.toLpLin_apply] using congrArg WithLp.ofLp h2

open scoped Matrix.Norms.L2Operator in
/-- **Euclidean operator norm of the Moore–Penrose pseudoinverse**:
`‖M.pinv‖ = (minNonzeroSingularValue M)⁻¹` (with `0⁻¹ = 0` when `M = 0`). -/
theorem l2_opNorm_pinv_eq_inv_minNonzeroSingularValue {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) : ‖M.pinv‖ = M.minNonzeroSingularValue⁻¹ := by
  by_cases hM : M = 0; · subst hM; simp
  have hr_pos : 0 < M.rank := Nat.pos_of_ne_zero ((rank_eq_zero_iff_eq_zero M).not.mpr hM)
  have hr_le : M.rank ≤ n := by simpa using M.rank_le_card_width
  have hmin_pos : 0 < M.minNonzeroSingularValue := minNonzeroSingularValue_pos_iff.mpr hM
  let T := M.toEuclideanLin
  have hpinv : M.pinv = M.moorePenroseInverse :=
    Matrix.eq_moorePenroseInverse_of_penrose M.mul_pinv_mul_self M.pinv_mul_self_mul_pinv
      M.isHermitian_mul_pinv M.isHermitian_pinv_mul
  have hTpinv : M.pinv.toEuclideanLin = T.moorePenroseInverse := by
    rw [hpinv, Matrix.toEuclideanLin_moorePenroseInverse]
  let b := T.rightSingularBasis
  have hbi (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      ⟪b i, T.rightSingularBasis j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  have hcoeff (y : EuclideanSpace ℝ (Fin m)) (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      ⟪b i, T.moorePenroseInverse y⟫_ℝ =
        (T.singularValues i)⁻¹ * ⟪T.leftSingularVector i, y⟫_ℝ := by
    rw [LinearMap.moorePenroseInverse_apply, inner_sum]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        simp [inner_smul_right, hbi i j, Ne.symm hj])
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    simp only [inner_smul_right, hbi i i, ↓reduceIte, mul_one, RCLike.ofReal_real_eq_id, id_eq,
      T.apply_rightSingularBasis i, inner_smul_left, conj_trivial]
    by_cases h0 : T.singularValues i = 0
    · simp [h0]
    · field_simp [h0]
  have hbound (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      (T.singularValues i)⁻¹ ≤ M.minNonzeroSingularValue⁻¹ := by
    by_cases hi : (i : ℕ) < M.rank
    · exact inv_anti₀ hmin_pos (minNonzeroSingularValue_le_singularValues M hi)
    · have hi0 : T.singularValues i = 0 := by
        by_contra hne
        have hlt : 0 < T.singularValues i :=
          lt_of_le_of_ne (T.singularValues_nonneg i) (Ne.symm hne)
        rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
          ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hlt
        exact hi hlt
      rw [hi0]; simp [hmin_pos.le]
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hmin_pos.le) fun y ↦
      (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hmin_pos.le) (norm_nonneg _))).mp ?_
    change ‖M.pinv.toEuclideanLin y‖ ^ 2 ≤ (M.minNonzeroSingularValue⁻¹ * ‖y‖) ^ 2
    rw [hTpinv, mul_pow, ← b.sum_sq_norm_inner_right (T.moorePenroseInverse y)]
    calc ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))), ‖⟪b i, T.moorePenroseInverse y⟫_ℝ‖ ^ 2
        = ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
            (T.singularValues i)⁻¹ ^ 2 * ‖⟪T.leftSingularVector i, y⟫_ℝ‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [hcoeff y i, norm_mul, mul_pow,
                Real.norm_of_nonneg (inv_nonneg.mpr (T.singularValues_nonneg i))]
      _ ≤ ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))),
            M.minNonzeroSingularValue⁻¹ ^ 2 * ‖⟪T.leftSingularVector i, y⟫_ℝ‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (inv_nonneg.mpr (T.singularValues_nonneg i)) (hbound i) 2)
              (sq_nonneg _)
      _ = M.minNonzeroSingularValue⁻¹ ^ 2 *
            ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))), ‖⟪T.leftSingularVector i, y⟫_ℝ‖ ^ 2 :=
          by rw [← Finset.mul_sum]
      _ ≤ M.minNonzeroSingularValue⁻¹ ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (T.sum_norm_inner_leftSingularVector_sq_le y) (sq_nonneg _)
  · let k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨M.rank - 1, by rw [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
    have hmin_eq : T.singularValues k = M.minNonzeroSingularValue := by
      simp [minNonzeroSingularValue_def, hr_pos.ne', T, k]
    have hsk_ne : T.singularValues k ≠ 0 := by rw [hmin_eq]; exact hmin_pos.ne'
    let u := T.leftSingularVector k
    have hkk : ⟪T.leftSingularVector k, u⟫_ℝ = 1 := by
      dsimp only [u]
      rw [T.inner_leftSingularVector k k]
      simp [hsk_ne]
    have hval : T.moorePenroseInverse u = M.minNonzeroSingularValue⁻¹ • b k := by
      rw [LinearMap.moorePenroseInverse_apply]
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by
          simp [T.apply_rightSingularBasis i, inner_smul_left, u,
            T.inner_leftSingularVector i k, hi])
        (fun hk ↦ absurd (Finset.mem_univ _) hk)]
      simp only [RCLike.ofReal_real_eq_id, id_eq, T.apply_rightSingularBasis k, inner_smul_left,
        conj_trivial, hkk, mul_one, smul_smul, b]
      congr 1; rw [hmin_eq]; field_simp [hmin_pos.ne']
    have hle := M.pinv.l2_opNorm_mulVec u
    change ‖M.pinv.toEuclideanLin u‖ ≤ ‖M.pinv‖ * ‖u‖ at hle
    rw [hTpinv, hval, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmin_pos.le),
      b.orthonormal.1 k, T.norm_leftSingularVector hsk_ne, mul_one, mul_one] at hle
    exact hle

/-- For a positive-semidefinite matrix `A`, `(CFC.sqrt A).toEuclideanLin.singularValues i =
Real.sqrt (A.toEuclideanLin.singularValues i)`. -/
theorem PosSemidef.singularValues_cfc_sqrt {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) (i : ℕ) :
    (CFC.sqrt A).toEuclideanLin.singularValues i =
      Real.sqrt (A.toEuclideanLin.singularValues i) := by
  rcases lt_or_ge i (Fintype.card m) with hi | hi
  · let k : Fin (Fintype.card m) := ⟨i, hi⟩
    have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    have hsqrt_eig (j : Fin (Fintype.card m)) : (CFC.sqrt A).toEuclideanLin (b j) =
        (Real.sqrt (hA.isHermitian.eigenvalues₀ j) : 𝕜) • b j := by
      rw [cfc_sqrt_eq_cfc_real_sqrt hA]
      exact hA.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt
        (hT.apply_eigenvectorBasis finrank_euclideanSpace j)
    have heig := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
      (isSymmetric_toEuclideanLin_iff.mpr hsqrt_psd.isHermitian) finrank_euclideanSpace b.toBasis
      (fun _ _ h ↦ Real.sqrt_le_sqrt (hA.isHermitian.eigenvalues₀_antitone h))
      (fun j ↦ by simpa using hsqrt_eig j)
    simpa [k, singularValues_toEuclideanLin_of_posSemidef hA k] using
      (singularValues_toEuclideanLin_of_posSemidef hsqrt_psd k).trans (congrFun heig k)
  · rw [LinearMap.singularValues_of_finrank_le _ (by rwa [finrank_euclideanSpace]),
      LinearMap.singularValues_of_finrank_le _ (by rwa [finrank_euclideanSpace]), Real.sqrt_zero]

/-- For a real positive-semidefinite matrix `A`, `(CFC.sqrt A).minNonzeroSingularValue =
Real.sqrt A.minNonzeroSingularValue`. -/
theorem PosSemidef.minNonzeroSingularValue_cfc_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    (CFC.sqrt A).minNonzeroSingularValue = Real.sqrt A.minNonzeroSingularValue := by
  rw [minNonzeroSingularValue_def, minNonzeroSingularValue_def, hA.rank_sqrt]
  split_ifs <;> [exact Real.sqrt_zero.symm; exact hA.singularValues_cfc_sqrt (A.rank - 1)]

section
local instance instNonUnitalCFCMatrixLocal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m 𝕜) IsSelfAdjoint := by
  classical
  infer_instance

/-- The square root `CFC.sqrt A` of a positive-definite matrix is positive definite. -/
theorem PosDef.cfc_sqrt {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A : Matrix m m 𝕜} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
    (hA.isStrictlyPositive.isUnit_cfcSqrt A)
end

/-- Singular values of `(CFC.sqrt A)⁻¹` for a positive-definite matrix `A`:
`((CFC.sqrt A)⁻¹).toEuclideanLin.singularValues i =`
`(Real.sqrt (hA.isHermitian.eigenvaluesInc i))⁻¹`. -/
theorem PosDef.singularValues_inv_cfc_sqrt {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.PosDef) (i : Fin (Fintype.card m)) :
    (CFC.sqrt A)⁻¹.toEuclideanLin.singularValues i =
      (Real.sqrt (hA.isHermitian.eigenvaluesInc i))⁻¹ := by
  have hsqrt : (CFC.sqrt A).PosDef := hA.cfc_sqrt
  rw [singularValues_toEuclideanLin_of_posSemidef hsqrt.inv.posSemidef i,
    hsqrt.eigenvalues₀_inv i, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    ← singularValues_toEuclideanLin_of_posSemidef hsqrt.posSemidef i.rev,
    hA.posSemidef.singularValues_cfc_sqrt,
    singularValues_toEuclideanLin_of_posSemidef hA.posSemidef]

open scoped Matrix.Norms.L2Operator in
/-- For a positive-definite matrix `A` on a nonempty finite index type,
`‖(CFC.sqrt A)⁻¹‖ = (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹`. -/
theorem PosDef.l2_opNorm_inv_cfc_sqrt {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m 𝕜} (hA : A.PosDef) :
    ‖(CFC.sqrt A)⁻¹‖ = (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ := by
  have hsqrt : (CFC.sqrt A).PosDef := hA.cfc_sqrt
  rw [hsqrt.inv.posSemidef.l2_opNorm_eq_maxEigenvalue, IsHermitian.maxEigenvalue_def,
    ← singularValues_toEuclideanLin_of_posSemidef hsqrt.inv.posSemidef ⟨0, Fintype.card_pos⟩,
    hA.singularValues_inv_cfc_sqrt ⟨0, Fintype.card_pos⟩, IsHermitian.minEigenvalue_def]

/-- For a positive-definite real matrix `A : Matrix (Fin n) (Fin n) ℝ` with `[NeZero n]`,
`(CFC.sqrt A)⁻¹.minNonzeroSingularValue = (Real.sqrt hA.isHermitian.maxEigenvalue)⁻¹`. -/
theorem PosDef.minNonzeroSingularValue_inv_cfc_sqrt {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹.minNonzeroSingularValue = (Real.sqrt hA.isHermitian.maxEigenvalue)⁻¹ := by
  have hsqrt : (CFC.sqrt A).PosDef := hA.cfc_sqrt
  have hdet : IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).mp hsqrt.isUnit
  have hrank : (CFC.sqrt A)⁻¹.rank = n := le_antisymm
    (by simpa using (CFC.sqrt A)⁻¹.rank_le_card_height) (by
      have h1 := Matrix.rank_mul_le_left (CFC.sqrt A)⁻¹ (CFC.sqrt A)
      rwa [Matrix.nonsing_inv_mul _ hdet, Matrix.rank_one, Fintype.card_fin] at h1)
  have hn_pos : 0 < n := NeZero.pos n
  simp only [minNonzeroSingularValue_def, hrank, hn_pos.ne', ↓reduceIte]
  let last : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn_pos Nat.one_pos⟩
  simpa [last, IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last] using
    hA.singularValues_inv_cfc_sqrt last

/-! ### Euclidean Contractions and Block Positive Semidefiniteness -/

section OpNormEquiv
open scoped Matrix.Norms.L2Operator

/-- A matrix `S : Matrix m n ℝ` is a Euclidean contraction (`‖S‖ ≤ 1`) iff `Sᵀ * S ≤ 1`. -/
theorem l2_opNorm_le_one_iff_transpose_mul_le_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (S : Matrix m n ℝ) : ‖S‖ ≤ 1 ↔ Sᵀ * S ≤ 1 := by
  have hsq : ‖S‖ ≤ 1 ↔ ‖S‖ ^ 2 ≤ 1 := by simp
  rw [hsq, Matrix.l2_opNorm_sq_le_iff_posSemidef zero_le_one, one_smul,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.le_iff]

/-- A matrix `S : Matrix m n ℝ` is a Euclidean contraction (`‖S‖ ≤ 1`) iff `S * Sᵀ ≤ 1`. -/
theorem l2_opNorm_le_one_iff_mul_transpose_le_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (S : Matrix m n ℝ) :
    ‖S‖ ≤ 1 ↔ S * Sᵀ ≤ 1 := by
  rw [← show ‖Sᵀ‖ = ‖S‖ from by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose],
    l2_opNorm_le_one_iff_transpose_mul_le_one Sᵀ, Matrix.transpose_transpose]

/-- Block positive semidefiniteness `(fromBlocks 1 S Sᵀ 1).PosSemidef` is equivalent to
`‖S‖ ≤ 1`. -/
theorem posSemidef_fromBlocks_one_iff_l2_opNorm_le_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (S : Matrix m n ℝ) :
    (fromBlocks (1 : Matrix m m ℝ) S Sᵀ (1 : Matrix n n ℝ)).PosSemidef ↔ ‖S‖ ≤ 1 := by
  have h := Matrix.posSemidef_fromBlocks_iff_of_mul_eq (A := (1 : Matrix m m ℝ)) (B := S)
    (D := (1 : Matrix n n ℝ)) (U := S) (Matrix.one_mul S)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, PosDef.one.posSemidef, true_and,
    ← Matrix.le_iff, ← l2_opNorm_le_one_iff_transpose_mul_le_one] at h
  exact h

/-- Block positive semidefiniteness `(fromBlocks 1 S Sᵀ 1).PosSemidef` is equivalent to
`S * Sᵀ ≤ 1`. -/
theorem posSemidef_fromBlocks_one_iff_mul_transpose_le_one {m n : Type*}
    [Finite m] [Fintype n] [DecidableEq m] [DecidableEq n] (S : Matrix m n ℝ) :
    (fromBlocks (1 : Matrix m m ℝ) S Sᵀ (1 : Matrix n n ℝ)).PosSemidef ↔ S * Sᵀ ≤ 1 := by
  let _ := Fintype.ofFinite m
  rw [posSemidef_fromBlocks_one_iff_l2_opNorm_le_one, l2_opNorm_le_one_iff_mul_transpose_le_one]

end OpNormEquiv

end Matrix

/-! ### 3. Multiplicative Weak Majorization and Horn's Triple Product Inequality -/

namespace TauCeti.IsWeaklyMajorizedBy

/-- Right-multiplication by an antitone nonnegative tuple preserves weak majorization. -/
theorem mul_right_of_antitone {n : ℕ} {x y z : Fin n → ℝ}
    (hxy : IsWeaklyMajorizedBy x y) (hz_anti : Antitone z) (hz0 : 0 ≤ z) :
    IsWeaklyMajorizedBy (x * z) (y * z) := by
  refine ⟨fun i j hij ↦ mul_le_mul (hxy.antitone_left hij) (hz_anti hij) (hz0 j)
      (hxy.nonneg_left i),
    fun i j hij ↦ mul_le_mul (hxy.antitone_right hij) (hz_anti hij) (hz0 j)
      (hxy.nonneg_right i),
    fun i ↦ mul_nonneg (hxy.nonneg_left i) (hz0 i),
    fun i ↦ mul_nonneg (hxy.nonneg_right i) (hz0 i),
    fun k ↦ ?_⟩
  rw [← prefixSum_min k, ← prefixSum_min k (y * z)]
  let f : ℕ → ℝ := fun i ↦ if hi : i < n then x ⟨i, hi⟩ else 0
  let g : ℕ → ℝ := fun i ↦ if hi : i < n then y ⟨i, hi⟩ else 0
  let w : ℕ → ℝ := fun i ↦ if hi : i < n then z ⟨i, hi⟩ else 0
  have hfg : ∀ m ≤ min k n, ∑ i ∈ Finset.range m, f i ≤ ∑ i ∈ Finset.range m, g i := fun m hm ↦ by
    have hmn : m ≤ n := hm.trans (min_le_right k n)
    rw [show ∑ i ∈ Finset.range m, f i = prefixSum m x from by
        rw [show x = fun i : Fin n ↦ f i from by ext i; simp [f], prefixSum_eq_sum_range,
          min_eq_left hmn],
      show ∑ i ∈ Finset.range m, g i = prefixSum m y from by
        rw [show y = fun i : Fin n ↦ g i from by ext i; simp [g], prefixSum_eq_sum_range,
          min_eq_left hmn]]
    exact hxy.prefixSum_le m
  have hw : ∀ i, i + 1 < min k n → w (i + 1) ≤ w i := fun i hi ↦ by
    have hi1 : i + 1 < n := hi.trans_le (min_le_right k n)
    simp only [w, hi1, Nat.lt_of_succ_lt hi1, ↓reduceDIte]
    exact hz_anti (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hsum := TauCeti.sum_range_smul_le_sum_range_smul (M := ℝ) (R := ℝ) hfg hw
    (by dsimp only [w]; split_ifs <;> [exact hz0 _; exact le_rfl])
  simp only [smul_eq_mul] at hsum
  let pf : ℕ → ℝ := fun i ↦ w i * f i; let pg : ℕ → ℝ := fun i ↦ w i * g i
  rw [show ∑ i ∈ Finset.range (min k n), w i * f i = prefixSum (min k n) (x * z) from by
      rw [show x * z = fun i : Fin n ↦ pf i from by
          ext i; simp only [pf, f, w, Pi.mul_apply, i.isLt, ↓reduceDIte]; ring,
        prefixSum_eq_sum_range, min_eq_left (min_le_right k n)],
    show ∑ i ∈ Finset.range (min k n), w i * g i = prefixSum (min k n) (y * z) from by
      rw [show y * z = fun i : Fin n ↦ pg i from by
          ext i; simp only [pg, g, w, Pi.mul_apply, i.isLt, ↓reduceDIte]; ring,
        prefixSum_eq_sum_range, min_eq_left (min_le_right k n)]] at hsum
  exact hsum

/-- Left-multiplication by an antitone nonnegative tuple preserves weak majorization. -/
theorem mul_left_of_antitone {n : ℕ} {x y z : Fin n → ℝ}
    (hxy : IsWeaklyMajorizedBy x y) (hz_anti : Antitone z) (hz0 : 0 ≤ z) :
    IsWeaklyMajorizedBy (z * x) (z * y) := by
  simpa only [mul_comm z x, mul_comm z y] using hxy.mul_right_of_antitone hz_anti hz0

end TauCeti.IsWeaklyMajorizedBy

namespace LinearMap

section CompositionMajorization

variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

/-- **Horn's additive weak majorization for compositions**:
`σ(S ∘ₗ T) ≺w σ(S) * σ(T)` on `Fin k`. -/
theorem isWeaklyMajorizedBy_singularValues_comp (S : F →ₗ[𝕜] G) (T : E →ₗ[𝕜] F) (k : ℕ) :
    TauCeti.IsWeaklyMajorizedBy (fun i : Fin k ↦ (S ∘ₗ T).singularValues i)
      (fun i : Fin k ↦ S.singularValues i * T.singularValues i) := by
  refine ⟨fun _ _ hij ↦ (S ∘ₗ T).singularValues_antitone hij,
    fun _ _ hij ↦ mul_le_mul (S.singularValues_antitone hij) (T.singularValues_antitone hij)
      (T.singularValues_nonneg _) (S.singularValues_nonneg _),
    fun i ↦ (S ∘ₗ T).singularValues_nonneg i,
    fun i ↦ mul_nonneg (S.singularValues_nonneg i) (T.singularValues_nonneg i),
    fun m ↦ ?_⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rw [TauCeti.prefixSum_eq_sum_range (f := fun i ↦ (S ∘ₗ T).singularValues i),
    TauCeti.prefixSum_eq_sum_range (f := fun i ↦ S.singularValues i * T.singularValues i)]
  have hcomp : ((LinearMap.toContinuousLinearMap S ∘L LinearMap.toContinuousLinearMap T :
      E →L[𝕜] G) : E →ₗ[𝕜] G) = S ∘ₗ T := by ext v; simp
  simpa only [Real.rpow_one, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    hcomp, ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap] using
    ContinuousLinearMap.sum_singularValue_comp_rpow_le (LinearMap.toContinuousLinearMap S)
      (LinearMap.toContinuousLinearMap T) (r := 1) one_pos (min m k)

/-- **Horn's triple-product weak majorization**:
`σ(L ∘ₗ S ∘ₗ R) ≺w σ(L) * σ(S) * σ(R)` on `Fin k`. -/
theorem isWeaklyMajorizedBy_singularValues_comp_comp (L : G →ₗ[𝕜] H) (S : F →ₗ[𝕜] G)
    (R : E →ₗ[𝕜] F) (k : ℕ) :
    TauCeti.IsWeaklyMajorizedBy (fun i : Fin k ↦ (L ∘ₗ S ∘ₗ R).singularValues i)
      (fun i : Fin k ↦ L.singularValues i * S.singularValues i * R.singularValues i) := by
  exact (isWeaklyMajorizedBy_singularValues_comp (L ∘ₗ S) R k).trans
    ((isWeaklyMajorizedBy_singularValues_comp L S k).mul_right_of_antitone
      (z := fun i : Fin k ↦ R.singularValues i)
      (fun _ _ hij ↦ R.singularValues_antitone hij) (fun i ↦ R.singularValues_nonneg i))

end CompositionMajorization

end LinearMap

namespace Seminorm.IsSymmetricGauge

/-- **Horn's triple-product inequality for linear maps and symmetric gauges**. -/
theorem apply_singularValues_comp_comp_le {𝕜 E F G H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
    {k : ℕ} {g : Seminorm ℝ (Fin k → ℝ)} (hg : g.IsSymmetricGauge)
    (L : G →ₗ[𝕜] H) (S : F →ₗ[𝕜] G) (R : E →ₗ[𝕜] F) :
    g (fun i : Fin k ↦ (L ∘ₗ S ∘ₗ R).singularValues i) ≤
      g (fun i : Fin k ↦ L.singularValues i * S.singularValues i * R.singularValues i) :=
  (LinearMap.isWeaklyMajorizedBy_singularValues_comp_comp L S R k).apply_le hg

/-- **Horn's triple-product inequality for matrices and symmetric gauges**. -/
theorem apply_singularValues_mul_mul_le {l p q r k : ℕ}
    {g : Seminorm ℝ (Fin k → ℝ)} (hg : g.IsSymmetricGauge)
    (L : Matrix (Fin l) (Fin p) ℝ) (S : Matrix (Fin p) (Fin q) ℝ)
    (R : Matrix (Fin q) (Fin r) ℝ) :
    g (fun i : Fin k ↦ (L * S * R).toEuclideanLin.singularValues i) ≤
      g (fun i : Fin k ↦
        L.toEuclideanLin.singularValues i * S.toEuclideanLin.singularValues i *
          R.toEuclideanLin.singularValues i) := by
  rw [show (L * S * R).toEuclideanLin = L.toEuclideanLin ∘ₗ S.toEuclideanLin ∘ₗ R.toEuclideanLin
    from by ext x; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]]
  exact hg.apply_singularValues_comp_comp_le L.toEuclideanLin S.toEuclideanLin R.toEuclideanLin

end Seminorm.IsSymmetricGauge

/-! ### 4. Essential Strict Convexity of Unitarily Invariant Norms (Ziętak 1988) -/

namespace Seminorm.IsSymmetricGauge

/-- A definite symmetric gauge satisfying the ray condition `g(x + y) = g x + g y → SameRay ℝ x y`
is strictly monotone on nonnegative tuples. -/
theorem lt_of_le_of_ne_of_nonneg {p : ℕ} {g : Seminorm ℝ (Fin p → ℝ)} (hg : g.IsSymmetricGauge)
    (hray : ∀ x y : Fin p → ℝ, g (x + y) = g x + g y → SameRay ℝ x y)
    {x y : Fin p → ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hne : x ≠ y) : g x < g y := by
  have hle : g x ≤ g y := hg.apply_le_of_abs_le fun i ↦ by
    rw [Pi.abs_apply, Pi.abs_apply, abs_of_nonneg (hx0 i),
      abs_of_nonneg ((hx0 i).trans (hxy i))]; exact hxy i
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k : Fin p, x k < y k := by by_contra! hge; exact hne (le_antisymm hxy hge)
  have hxk0 : 0 ≤ x k := hx0 k; have hyk_pos : 0 < y k := lt_of_le_of_lt hxk0 hk
  let t : ℝ := (y k + x k) / (2 * y k)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have h1t : 0 < 1 - t := sub_pos.mpr (by rw [div_lt_one (by linarith)]; linarith)
  let y' : Fin p → ℝ := Function.update y k (-y k); let z : Fin p → ℝ := Function.update y k (x k)
  have hz_combo : t • y + (1 - t) • y' = z := by
    ext j; rcases eq_or_ne j k with rfl | hjk
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y', z, Function.update_self, t]
      field_simp; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y', z, Function.update_of_ne hjk]; ring
  have hgz : g z = g y := le_antisymm (hg.apply_le_of_abs_le fun j ↦ by
      rcases eq_or_ne j k with rfl | hjk
      · simp [z, abs_of_nonneg hxk0, abs_of_nonneg hyk_pos.le, hk.le]
      · simp [z, Function.update_of_ne hjk])
    (heq ▸ hg.apply_le_of_abs_le fun j ↦ by
      rcases eq_or_ne j k with rfl | hjk
      · simp [z, abs_of_nonneg hxk0]
      · simp [z, Function.update_of_ne hjk, abs_of_nonneg (hx0 j),
          abs_of_nonneg ((hx0 j).trans (hxy j)), hxy j])
  have hgy' : g y' = g y := hg.map_update_neg y k
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hyk_pos
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := (hray _ _ (by
      rw [hz_combo, hgz, map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ht0.le,
        Real.norm_of_nonneg h1t.le, hgy']; ring)).exists_pos
    (smul_ne_zero ht0.ne' hy_ne)
    (smul_ne_zero h1t.ne' fun h ↦ by have := congrFun h k; simp [y'] at this; linarith)
  have hgy_pos : 0 < g y := lt_of_le_of_ne (apply_nonneg g y) fun h0 ↦ hy_ne <| by
    rcases hray y (-y) (by simp [map_neg_eq_map, ← h0]) with h | h | ⟨s₁, s₂, hs₁, hs₂, hs⟩
    · exact h
    · exact neg_eq_zero.mp h
    · exact (smul_eq_zero.mp (by rw [add_smul, hs, smul_neg, neg_add_cancel] :
        (s₁ + s₂) • y = 0)).resolve_left (add_pos hs₁ hs₂).ne'
  have hr' : (r₁ * t) • y = (r₂ * (1 - t)) • y' := by simpa only [mul_smul] using hr
  have hgr : (r₁ * t) * g y = (r₂ * (1 - t)) * g y := by
    have := congrArg g hr'
    rwa [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (mul_pos hr₁ ht0).le,
      Real.norm_of_nonneg (mul_pos hr₂ h1t).le, hgy'] at this
  rw [mul_right_cancel₀ hgy_pos.ne' hgr] at hr'
  have hkk := congrFun (smul_right_injective (Fin p → ℝ) (mul_pos hr₂ h1t).ne' hr') k
  simp only [y', Function.update_self] at hkk; linarith

end Seminorm.IsSymmetricGauge

namespace TauCeti.UnitarilyInvariantSeminorm

private lemma sameRay_of_unit_add_eq_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : Seminorm ℝ V) (hM : ∀ v : V, M v = 0 → v = 0)
    (hunit : ∀ u v : V, M u = 1 → M v = 1 → M (u + v) = 2 → u = v)
    {u v : V} (hadd : M (u + v) = M u + M v) : SameRay ℝ u v := by
  rcases eq_or_ne u 0 with rfl | hu; · exact SameRay.zero_left v
  rcases eq_or_ne v 0 with rfl | hv; · exact SameRay.zero_right u
  have hMu : 0 < M u := lt_of_le_of_ne (apply_nonneg M u) (fun h ↦ hu (hM u h.symm))
  have hMv : 0 < M v := lt_of_le_of_ne (apply_nonneg M v) (fun h ↦ hv (hM v h.symm))
  suffices h : ∀ a b : V, 0 < M a → M a ≤ M b → M (a + b) = M a + M b → SameRay ℝ a b by
    rcases le_total (M u) (M v) with huv | hvu
    · exact h u v hMu huv hadd
    · exact (h v u hMv hvu (by rw [add_comm, hadd, add_comm])).symm
  intro a b hMa hle hab; have hMb : 0 < M b := hMa.trans_le hle
  let a' := (M a)⁻¹ • a; let b' := (M b)⁻¹ • b
  have ha' : M a' = 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hMa.le), inv_mul_cancel₀ hMa.ne']
  have hb' : M b' = 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hMb.le), inv_mul_cancel₀ hMb.ne']
  have htri : M (a + b) ≤ M a * M (a' + b') + (M b - M a) * M b' := by
    rw [show a + b = M a • (a' + b') + (M b - M a) • b' by
      simp only [a', b', smul_add, smul_smul, mul_inv_cancel₀ hMa.ne', one_smul]
      rw [add_assoc, ← add_smul, show M a * (M b)⁻¹ + (M b - M a) * (M b)⁻¹ = 1 by
        field_simp [hMb.ne']; ring, one_smul]]
    refine (map_add_le_add M _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hMa.le,
      Real.norm_of_nonneg (sub_nonneg.mpr hle)]
  rw [hab, hb', mul_one] at htri
  exact Or.inr (Or.inr ⟨(M a)⁻¹, (M b)⁻¹, inv_pos.mpr hMa, inv_pos.mpr hMb,
    hunit a' b' ha' hb' (le_antisymm ((map_add_le_add M a' b').trans (by rw [ha', hb']; norm_num))
      (by nlinarith))⟩)

private lemma eq_of_majorizedBy_antitone_eq {p : ℕ} {g : Seminorm ℝ (Fin p → ℝ)}
    (hg : g.IsSymmetricGauge) (hray : ∀ x y : Fin p → ℝ, g (x + y) = g x + g y → SameRay ℝ x y)
    {x y : Fin p → ℝ} (hx : Antitone x) (hy : Antitone y) (hy0 : 0 ≤ y)
    (hmaj : TauCeti.MajorizedBy x y) (hpos : 0 < g y) (hgeq : g x = g y) : x = y := by
  by_contra hne
  obtain ⟨m, u, _, _, hu0, hulast, huanti, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy hx hy hmaj
  obtain ⟨k, hk⟩ : ∃ k : Fin m, u k.castSucc ≠ u k.succ := by
    by_contra! hall
    have hconst : ∀ r : ℕ, (hr : r ≤ m) → u ⟨r, Nat.lt_succ_of_le hr⟩ = u 0 := fun r hr ↦ by
      induction r with
      | zero => rfl
      | succ r ih => have hr' : r < m := hr; exact ((hall ⟨r, hr'⟩).symm).trans (ih hr'.le)
    have hlast := hconst m le_rfl; change u (Fin.last m) = u 0 at hlast
    rw [hulast, hu0] at hlast; exact hne hlast
  have hfwd : ∀ r : ℕ, (hr : r ≤ m) →
      TauCeti.MajorizedBy (u ⟨r, Nat.lt_succ_of_le hr⟩) y := fun r hr ↦ by
    induction r with
    | zero => simp [hu0]
    | succ r ih => have hr' : r < m := hr; exact (hustep ⟨r, hr'⟩).majorizedBy.trans (ih hr'.le)
  have hmono : ∀ r : Fin m, g (u r.succ) ≤ g (u r.castSucc) := fun r ↦
    (⟨huanti r.succ, huanti r.castSucc,
      fun i ↦ (hfwd r.succ.val (Nat.lt_succ_iff.mp r.succ.isLt)).mem_of_convex (convex_Ici 0)
        (fun j ↦ hy0 j) i,
      fun i ↦ (hfwd r.castSucc.val (Nat.lt_succ_iff.mp r.castSucc.isLt)).mem_of_convex
          (convex_Ici 0)
        (fun j ↦ hy0 j) i,
      fun l ↦ by
        have h1 := TauCeti.weaklySubmajorizedBy_def.mp (hustep r).majorizedBy.weaklySubmajorizedBy l
        simpa [TauCeti.decSort_eq_self_of_antitone (huanti r.succ),
          TauCeti.decSort_eq_self_of_antitone (huanti r.castSucc)] using h1⟩ :
      TauCeti.IsWeaklyMajorizedBy (u r.succ) (u r.castSucc)).apply_le hg
  have hchain : ∀ (a b : ℕ) (hb : b ≤ m) (hab : a ≤ b),
      g (u ⟨b, Nat.lt_succ_of_le hb⟩) ≤ g (u ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩) := by
    intro a b hb hab; induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_of_eq (congrArg (fun t ↦ g (u t)) (Fin.ext rfl))
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_of_eq (congrArg (fun t ↦ g (u t)) (Fin.ext rfl))
      · exact (hmono ⟨b, hb⟩).trans (ih (Nat.le_of_lt hb) (Nat.lt_succ_iff.mp hlt))
  have hgv_eq : g (u k.castSucc) = g y := by
    have h1 := hchain 0 k.val k.isLt.le (Nat.zero_le _); have h2 := hchain k.val m le_rfl k.isLt.le
    change g (u k.castSucc) ≤ g (u 0) at h1; change g (u (Fin.last m)) ≤ g (u k.castSucc) at h2
    rw [hu0] at h1; rw [hulast, hgeq] at h2; exact le_antisymm h1 h2
  have hgv'_eq : g (u k.succ) = g (u k.castSucc) := le_antisymm (hmono k) (by
    have h2 := hchain k.succ.val m le_rfl (Nat.lt_succ_iff.mp k.succ.isLt)
    change g (u (Fin.last m)) ≤ g (u k.succ) at h2; rw [hulast, hgeq] at h2; linarith)
  obtain ⟨i, j, t, ht, hcomb⟩ := (hustep k).exists_convex_swap
  have ht_ne1 : t ≠ 1 := by rintro rfl; exact hk (by simpa using hcomb.symm)
  have hswap_ne : u k.castSucc ≠ u k.castSucc ∘ Equiv.swap i j := fun hsw ↦ hk <| by
    calc u k.castSucc = t • u k.castSucc + (1 - t) • (u k.castSucc ∘ Equiv.swap i j) := by
          rw [← hsw, ← add_smul, add_sub_cancel, one_smul]
      _ = u k.succ := hcomb.symm
  have ht_ne0 : t ≠ 0 := by
    rintro rfl; have hsw : u k.succ = u k.castSucc ∘ Equiv.swap i j := by simpa using hcomb
    have hij_eq : u k.castSucc i = u k.castSucc j := by
      rcases le_total i j with hij | hij
      · have h1 := huanti k.castSucc hij; have h2 := huanti k.succ hij
        simp only [hsw, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
        exact le_antisymm h2 h1
      · have h1 := huanti k.castSucc hij; have h2 := huanti k.succ hij
        simp only [hsw, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
        exact le_antisymm h1 h2
    apply hswap_ne; ext r; rcases eq_or_ne r i with rfl | hri <;>
      rcases eq_or_ne r j with rfl | hrj <;> simp [Equiv.swap_apply_of_ne_of_ne, *]
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_ne0)
  have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht_ne1)
  have hperm_eq : g (u k.castSucc ∘ Equiv.swap i j) = g (u k.castSucc) := hg.map_comp_perm _ _
  have hadd_eq : g (t • u k.castSucc + (1 - t) • (u k.castSucc ∘ Equiv.swap i j)) =
      g (t • u k.castSucc) + g ((1 - t) • (u k.castSucc ∘ Equiv.swap i j)) := by
    rw [← hcomb, hgv'_eq, map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg h1t.le, hperm_eq]; ring
  have hv_pos : 0 < g (u k.castSucc) := hgv_eq ▸ hpos
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := (hray _ _ hadd_eq).exists_pos
    (smul_ne_zero ht0.ne' fun h ↦ by simp [h] at hv_pos)
    (smul_ne_zero h1t.ne' fun h ↦ by have := hperm_eq; rw [h, map_zero] at this; linarith)
  have hr' : (r₁ * t) • u k.castSucc = (r₂ * (1 - t)) • (u k.castSucc ∘ Equiv.swap i j) := by
    simpa only [mul_smul] using hr
  have hgr : (r₁ * t) * g (u k.castSucc) = (r₂ * (1 - t)) * g (u k.castSucc) := by
    have := congrArg g hr'
    rwa [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (mul_pos hr₁ ht0).le,
      Real.norm_of_nonneg (mul_pos hr₂ h1t).le, hperm_eq] at this
  rw [mul_right_cancel₀ hv_pos.ne' hgr] at hr'
  exact hswap_ne (smul_right_injective (Fin p → ℝ) (mul_pos hr₂ h1t).ne' hr')

private lemma weaklySubmajorizedBy_abs_re_inner {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {p : ℕ} {v : Fin p → E} {w : Fin p → F} (hv : Orthonormal 𝕜 v)
    (hw : Orthonormal 𝕜 w) :
    TauCeti.WeaklySubmajorizedBy (fun i : Fin p ↦ |RCLike.re ⟪w i, T (v i)⟫_𝕜|)
      (fun i : Fin p ↦ T.singularValues i) := by
  let x : Fin p → ℝ := fun i ↦ |RCLike.re ⟪w i, T (v i)⟫_𝕜|
  rw [TauCeti.weaklySubmajorizedBy_def]; intro k
  let m := min k p; let σ := Tuple.sortDesc x; have hm : m ≤ p := min_le_right k p
  let v' : Fin m → E := fun j ↦ v (σ (Fin.castLE hm j))
  let sgn : Fin p → ℝ := fun i ↦ if 0 ≤ RCLike.re ⟪w i, T (v i)⟫_𝕜 then 1 else -1
  let w' : Fin m → F := fun j ↦ (sgn (σ (Fin.castLE hm j)) : 𝕜) • w (σ (Fin.castLE hm j))
  have hv' : Orthonormal 𝕜 v' := hv.comp _ (σ.injective.comp (Fin.castLE_injective hm))
  have hw' : Orthonormal 𝕜 w' := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    simp only [w', inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    rcases eq_or_ne j₁ j₂ with rfl | hne
    · simp only [↓reduceIte, orthonormal_iff_ite.mp hw _ _, mul_one, sgn]
      split_ifs <;> simp
    · simp [orthonormal_iff_ite.mp hw _ _, hne]
  have hterm (j : Fin m) : RCLike.re ⟪w' j, T (v' j)⟫_𝕜 = x (σ (Fin.castLE hm j)) := by
    let r := σ (Fin.castLE hm j)
    simp only [w', v', inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    by_cases h0 : 0 ≤ RCLike.re ⟪w r, T (v r)⟫_𝕜
    · simp only [x, sgn, r, h0, ↓reduceIte, one_mul, abs_of_nonneg h0]
    · simp only [x, sgn, r, h0, ↓reduceIte, neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
  have hky := T.sum_re_inner_apply_le_kyFanSum w' v' hw' hv'; simp only [Fintype.card_fin] at hky
  have hlhs : TauCeti.prefixSum k (TauCeti.decSort x) =
      ∑ j : Fin m, RCLike.re ⟪w' j, T (v' j)⟫_𝕜 := by
    rw [← TauCeti.prefixSum_min k, TauCeti.prefixSum_eq_sum_castLE hm,
      TauCeti.decSort_eq_comp_sortDesc]
    exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
  have hrhs : TauCeti.prefixSum k (TauCeti.decSort (fun i : Fin p ↦ T.singularValues i)) =
      T.kyFanSum m := by
    rw [TauCeti.decSort_eq_self_of_antitone (fun _ _ h ↦ T.singularValues_antitone h),
      TauCeti.prefixSum_eq_sum_range (f := fun i ↦ T.singularValues i), LinearMap.kyFanSum_def]
  rw [← hlhs, ← hrhs] at hky; exact hky

private lemma eq_of_re_inner_sq_sum_eq {𝕜 E F ιE ιF : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [Fintype ιE] [Fintype ιF] (bE : OrthonormalBasis ιE 𝕜 E) (bF : OrthonormalBasis ιF 𝕜 F)
    {p : ℕ} (gE : Fin p ↪ ιE) (gF : Fin p ↪ ιF) (T : E →ₗ[𝕜] F) (a : Fin p → ℝ)
    (ha : ∀ i : Fin p, a i = RCLike.re ⟪bF (gF i), T (bE (gE i))⟫_𝕜)
    (hsum : ∑ i : Fin p, a i ^ 2 = ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2) :
    (∀ i : Fin p, ⟪bF (gF i), T (bE (gE i))⟫_𝕜 = (a i : 𝕜)) ∧
      (∀ (e : ιE) (f : ιF), (∀ i : Fin p, (e, f) ≠ (gE i, gF i)) →
        ⟪bF f, T (bE e)⟫_𝕜 = 0) := by
  classical
  have hfrob : ∑ e : ιE, ∑ f : ιF, ‖⟪bF f, T (bE e)⟫_𝕜‖ ^ 2 = ∑ i : Fin p, a i ^ 2 := by
    rw [← sq_frobenius_apply_eq_sum_norm_inner_sq bE bF T,
      T.sq_frobenius_apply_eq_sum_sq_singularValues, hsum]
  let g : Fin p ↪ ιE × ιF := ⟨fun i ↦ (gE i, gF i), fun i j h ↦ gE.injective (congrArg Prod.fst h)⟩
  let S : Finset (ιE × ιF) := Finset.univ.map g
  have hsplit : ∑ e : ιE, ∑ f : ιF, ‖⟪bF f, T (bE e)⟫_𝕜‖ ^ 2 =
      (∑ q ∈ S, ‖⟪bF q.2, T (bE q.1)⟫_𝕜‖ ^ 2) + (∑ q ∈ Sᶜ, ‖⟪bF q.2, T (bE q.1)⟫_𝕜‖ ^ 2) := by
    rw [← Fintype.sum_prod_type', Finset.sum_add_sum_compl S]
  have hS : ∑ q ∈ S, ‖⟪bF q.2, T (bE q.1)⟫_𝕜‖ ^ 2 =
      ∑ i : Fin p, ‖⟪bF (gF i), T (bE (gE i))⟫_𝕜‖ ^ 2 := by rw [Finset.sum_map]; rfl
  have hge : ∑ i : Fin p, a i ^ 2 ≤ ∑ i : Fin p, ‖⟪bF (gF i), T (bE (gE i))⟫_𝕜‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [ha i, RCLike.norm_sq_eq_def, ← sq, ← sq]
      linarith [sq_nonneg (RCLike.im ⟪bF (gF i), T (bE (gE i))⟫_𝕜)]
  have hcomp0 : ∑ q ∈ Sᶜ, ‖⟪bF q.2, T (bE q.1)⟫_𝕜‖ ^ 2 = 0 := by
    have := Finset.sum_nonneg (s := Sᶜ) fun q _ ↦ sq_nonneg ‖⟪bF q.2, T (bE q.1)⟫_𝕜‖; linarith
  have hdiag0 : ∑ i : Fin p, (‖⟪bF (gF i), T (bE (gE i))⟫_𝕜‖ ^ 2 - a i ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  refine ⟨fun i ↦ ?_, fun e f hef ↦ ?_⟩
  · have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        rw [ha j, RCLike.norm_sq_eq_def, ← sq, ← sq]
        linarith [sq_nonneg (RCLike.im ⟪bF (gF j), T (bE (gE j))⟫_𝕜)]).mp
      hdiag0 i (Finset.mem_univ i)
    rw [ha i, RCLike.norm_sq_eq_def, ← sq, ← sq] at hterm0
    exact RCLike.ext (by simp [ha i]) (by simp [show RCLike.im ⟪bF (gF i), T (bE (gE i))⟫_𝕜 = 0
      from by nlinarith])
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp hcomp0 (e, f) (by
        simp only [Finset.mem_compl, S, Finset.mem_map, Finset.mem_univ, true_and, g]
        exact fun ⟨i, hi⟩ ↦ hef i hi.symm)))

private lemma gauge_apply_le_of_weaklySubmajorizedBy {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F) (T : E →ₗ[𝕜] F)
    {x : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ} (hx0 : 0 ≤ x)
    (hx : TauCeti.WeaklySubmajorizedBy x (fun i ↦ T.singularValues i)) : N.gauge x ≤ N T := by
  have hanti : Antitone (fun i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) ↦ T.singularValues i) :=
    fun _ _ h ↦ T.singularValues_antitone h
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  have h1 := (⟨TauCeti.decSort_antitone x, hanti,
    fun i ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; exact hx0 (Tuple.sortDesc x i),
    fun i ↦ T.singularValues_nonneg i, fun k ↦ by
      simpa [TauCeti.decSort_eq_self_of_antitone hanti] using
        TauCeti.weaklySubmajorizedBy_def.mp hx k⟩ :
    TauCeti.IsWeaklyMajorizedBy (TauCeti.decSort x) (fun i ↦ T.singularValues i)).apply_le
      N.isSymmetricGauge_gauge
  rwa [hσ, N.isSymmetricGauge_gauge.map_comp_perm, ← N.map_eq_gauge_singularValues T] at h1

private lemma eq_decSort_singularValues_of_weaklySub {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (hray : ∀ x y : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ,
      N.gauge (x + y) = N.gauge x + N.gauge y → SameRay ℝ x y)
    {T : E →ₗ[𝕜] F} (hT : N T = 1)
    {a : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ} (ha0 : 0 ≤ a)
    (hsub : TauCeti.WeaklySubmajorizedBy a (fun i ↦ T.singularValues i)) (hga : N.gauge a = 1) :
    TauCeti.decSort a = fun i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) ↦ T.singularValues i := by
  obtain ⟨u, hau, humaj⟩ := hsub.exists_le_majorizedBy
  have hgu_le : N.gauge u ≤ 1 := hT ▸ gauge_apply_le_of_weaklySubmajorizedBy N T
    (fun i ↦ humaj.mem_of_convex (convex_Ici 0) (fun j ↦ T.singularValues_nonneg j) i)
    humaj.weaklySubmajorizedBy
  have hgu_ge : 1 ≤ N.gauge u := hga ▸ N.isSymmetricGauge_gauge.apply_le_of_abs_le fun i ↦ by
    simp only [Pi.abs_apply, abs_of_nonneg (ha0 i), abs_of_nonneg ((ha0 i).trans (hau i))]
    exact hau i
  have hau_eq : a = u := by
    by_contra hne; have hlt := N.isSymmetricGauge_gauge.lt_of_le_of_ne_of_nonneg hray ha0 hau hne
    linarith
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort a
  exact eq_of_majorizedBy_antitone_eq N.isSymmetricGauge_gauge hray
    (TauCeti.decSort_antitone a) (fun _ _ h ↦ T.singularValues_antitone h)
    (fun i ↦ T.singularValues_nonneg i)
    (by rw [← hau_eq] at humaj; rw [hσ]; exact humaj.comp_perm_left σ)
    (by rw [← N.map_eq_gauge_singularValues T, hT]; exact zero_lt_one)
    (by rw [hσ, N.isSymmetricGauge_gauge.map_comp_perm, hga, ← N.map_eq_gauge_singularValues T, hT])

private lemma eq_of_unit_add_eq_two_of_gauge_sameRay {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (hray : ∀ x y : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ,
      N.gauge (x + y) = N.gauge x + N.gauge y → SameRay ℝ x y)
    {A B : E →ₗ[𝕜] F} (hA : N A = 1) (hB : N B = 1) (hAB : N (A + B) = 2) :
    A = B := by
  classical
  set p := min (finrank 𝕜 E) (finrank 𝕜 F); let C := A + B
  obtain ⟨v, w, hv, hw, hC⟩ := C.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let a : Fin p → ℝ := fun i ↦ RCLike.re ⟪w i, A (v i)⟫_𝕜
  let b : Fin p → ℝ := fun i ↦ RCLike.re ⟪w i, B (v i)⟫_𝕜
  let c : Fin p → ℝ := fun i ↦ C.singularValues i
  have hCv (i : Fin p) : C (v i) = (c i : 𝕜) • w i := by
    have h1 := LinearMap.congr_fun hC (v i)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply] at h1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [orthonormal_iff_ite.mp hv j i, hj])
      (by simp), orthonormal_iff_ite.mp hv i i] at h1
    simpa only [↓reduceIte, one_smul] using h1
  have hab_c : a + b = c := by
    ext i; have hci : RCLike.re ⟪w i, C (v i)⟫_𝕜 = c i := by
      rw [hCv i, inner_smul_right, orthonormal_iff_ite.mp hw i i]; simp
    change RCLike.re ⟪w i, A (v i)⟫_𝕜 + RCLike.re ⟪w i, B (v i)⟫_𝕜 = c i
    rw [← RCLike.re.map_add, ← inner_add_right, ← LinearMap.add_apply]; exact hci
  have hga_le : N.gauge |a| ≤ 1 := hA ▸ gauge_apply_le_of_weaklySubmajorizedBy N A
    (fun _ ↦ abs_nonneg _) (weaklySubmajorizedBy_abs_re_inner A hv hw)
  have hgb_le : N.gauge |b| ≤ 1 := hB ▸ gauge_apply_le_of_weaklySubmajorizedBy N B
    (fun _ ↦ abs_nonneg _) (weaklySubmajorizedBy_abs_re_inner B hv hw)
  have hle_ab : c ≤ |a| + |b| := fun i ↦ by
    have h1 := congrFun hab_c i; change a i + b i = c i at h1
    change c i ≤ |a i| + |b i|; rw [← h1]; exact add_le_add (le_abs_self _) (le_abs_self _)
  have hgc_le : N.gauge c ≤ N.gauge (|a| + |b|) :=
    N.isSymmetricGauge_gauge.apply_le_of_abs_le fun i ↦ by
      change |c i| ≤ |(|a i| + |b i|)|
      rw [abs_of_nonneg (C.singularValues_nonneg i),
        abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]; exact hle_ab i
  have hgc_eq : N.gauge c = 2 := by rw [← N.map_eq_gauge_singularValues C]; exact hAB
  have hgsum_le : N.gauge (|a| + |b|) ≤ N.gauge |a| + N.gauge |b| := map_add_le_add N.gauge _ _
  have hga_eq : N.gauge |a| = 1 := by linarith
  have hgb_eq : N.gauge |b| = 1 := by linarith
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := (hray |a| |b| (by linarith)).exists_pos
    (fun h ↦ by simp [h] at hga_eq) (fun h ↦ by simp [h] at hgb_eq)
  have hgr : r₁ * N.gauge |a| = r₂ * N.gauge |b| := by
    have := congrArg N.gauge hr
    rwa [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hr₁.le,
      Real.norm_of_nonneg hr₂.le] at this
  rw [hga_eq, hgb_eq, mul_one, mul_one] at hgr; rw [hgr] at hr
  have habs_eq : |a| = |b| := smul_right_injective (Fin p → ℝ) hr₂.ne' hr
  have hc_eq_sum : c = |a| + |b| := by
    by_contra hne
    linarith [N.isSymmetricGauge_gauge.lt_of_le_of_ne_of_nonneg hray
      (fun i ↦ C.singularValues_nonneg i) hle_ab hne]
  have hnonneg : 0 ≤ a ∧ 0 ≤ b := ⟨fun i ↦ by
    have h1 := congrFun hab_c i; have h2 := congrFun hc_eq_sum i
    change a i + b i = c i at h1; change c i = |a i| + |b i| at h2
    have ha0 : a i = |a i| := by linarith [le_abs_self (a i), le_abs_self (b i)]
    change (0 : ℝ) ≤ a i; rw [ha0]; exact abs_nonneg _, fun i ↦ by
    have h1 := congrFun hab_c i; have h2 := congrFun hc_eq_sum i
    change a i + b i = c i at h1; change c i = |a i| + |b i| at h2
    have hb0 : b i = |b i| := by linarith [le_abs_self (a i), le_abs_self (b i)]
    change (0 : ℝ) ≤ b i; rw [hb0]; exact abs_nonneg _⟩
  have hab_eq : a = b := by
    ext i; simpa [abs_of_nonneg (hnonneg.1 i), abs_of_nonneg (hnonneg.2 i)] using congrFun habs_eq i
  have ha_abs : |a| = a := by ext i; exact abs_of_nonneg (hnonneg.1 i)
  have hb_abs : |b| = b := by ext i; exact abs_of_nonneg (hnonneg.2 i)
  have hsortA := eq_decSort_singularValues_of_weaklySub N hray hA hnonneg.1
    (ha_abs ▸ weaklySubmajorizedBy_abs_re_inner A hv hw) (ha_abs ▸ hga_eq)
  have hsortB := eq_decSort_singularValues_of_weaklySub N hray hB hnonneg.2
    (hb_abs ▸ weaklySubmajorizedBy_abs_re_inner B hv hw) (hb_abs ▸ hgb_eq)
  have hsum_sv (T : E →ₗ[𝕜] F) (x : Fin p → ℝ)
      (hsort : TauCeti.decSort x = (fun i : Fin p ↦ T.singularValues i)) :
      ∑ i : Fin p, x i ^ 2 = ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 := by
    have hsub_sum : ∑ i : Fin p, T.singularValues i ^ 2 =
        ∑ i : Fin (finrank 𝕜 E), T.singularValues i ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ 2),
        Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ 2)]
      refine Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left _ _)) fun j hjE hjp ↦ ?_
      simp only [Finset.mem_range, not_lt] at hjE hjp
      rcases le_total (finrank 𝕜 E) (finrank 𝕜 F) with hEF | hFE
      · exact absurd (by simpa [p, min_eq_left hEF] using hjp) (not_le_of_gt hjE)
      · rw [T.singularValues_of_finrank_le_right (by simpa [p, min_eq_right hFE] using hjp),
          sq, mul_zero]
    rw [← hsub_sum, show ∑ i : Fin p, T.singularValues i ^ 2 =
      ∑ i : Fin p, (TauCeti.decSort x i) ^ 2 from Finset.sum_congr rfl fun i _ ↦ by
        rw [congrFun hsort i], TauCeti.decSort_eq_comp_sortDesc]
    exact (Equiv.sum_comp (Tuple.sortDesc x) (fun i ↦ x i ^ 2)).symm
  obtain ⟨ιE, bE, htE, hbE⟩ := ((orthonormal_subtype_range
    hv.linearIndependent.injective).mpr hv).exists_orthonormalBasis_extension
  obtain ⟨ιF, bF, htF, hbF⟩ := ((orthonormal_subtype_range
    hw.linearIndependent.injective).mpr hw).exists_orthonormalBasis_extension
  let gE : Fin p ↪ ιE := ⟨fun i ↦ ⟨v i, htE ⟨i, rfl⟩⟩,
    fun _ _ h ↦ hv.linearIndependent.injective (congrArg Subtype.val h)⟩
  let gF : Fin p ↪ ιF := ⟨fun i ↦ ⟨w i, htF ⟨i, rfl⟩⟩,
    fun _ _ h ↦ hw.linearIndependent.injective (congrArg Subtype.val h)⟩
  obtain ⟨hAdiag, hAoff⟩ := eq_of_re_inner_sq_sum_eq bE bF gE gF A a
    (fun i ↦ by rw [hbE, hbF]; rfl) (hsum_sv A a hsortA)
  obtain ⟨hBdiag, hBoff⟩ := eq_of_re_inner_sq_sum_eq bE bF gE gF B b
    (fun i ↦ by rw [hbE, hbF]; rfl) (hsum_sv B b hsortB)
  refine bE.toBasis.ext fun e ↦ ext_inner_left 𝕜 fun f ↦ ?_
  rw [← bF.sum_repr' f]; simp only [sum_inner, inner_smul_left, OrthonormalBasis.coe_toBasis]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  by_cases hpair : ∃ i : Fin p, (e, j) = (gE i, gF i)
  · obtain ⟨i, hi⟩ := hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi; rw [hAdiag i, hBdiag i, hab_eq]
  · push Not at hpair; rw [hAoff e j hpair, hBoff e j hpair]

private lemma gauge_eq_zero_of_forall_eq_zero {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F) (h0 : ∀ A, N A = 0)
    (x : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ) : N.gauge x = 0 := by
  let p := min (finrank 𝕜 E) (finrank 𝕜 F)
  let v : Fin p → E := stdOrthonormalBasis 𝕜 E ∘ Fin.castLE (min_le_left _ _)
  let w : Fin p → F := stdOrthonormalBasis 𝕜 F ∘ Fin.castLE (min_le_right _ _)
  have hv : Orthonormal 𝕜 v := (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ (Fin.castLE_injective _)
  have hw : Orthonormal 𝕜 w := (stdOrthonormalBasis 𝕜 F).orthonormal.comp _ (Fin.castLE_injective _)
  rw [N.gauge_apply hv hw x, h0]

/-- **Ziętak's essential strict convexity characterization (1988)**: a faithful unitarily
invariant norm on `E →ₗ[𝕜] F` is strictly convex (`N (A + B) = N A + N B → SameRay ℝ A B`)
if and only if its representing symmetric gauge `N.gauge` is strictly convex on `ℝ^p`
(`p = min (dim E) (dim F)`). -/
theorem sameRay_add_iff_gauge {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (N : UnitarilyInvariantSeminorm 𝕜 E F) (hN : ∀ A : E →ₗ[𝕜] F, N A = 0 → A = 0) :
    (∀ A B : E →ₗ[𝕜] F, N (A + B) = N A + N B → SameRay ℝ A B) ↔
      (∀ x y : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ,
        N.gauge (x + y) = N.gauge x + N.gauge y → SameRay ℝ x y) := by
  set p := min (finrank 𝕜 E) (finrank 𝕜 F)
  let v : Fin p → E := stdOrthonormalBasis 𝕜 E ∘ Fin.castLE (min_le_left _ _)
  let w : Fin p → F := stdOrthonormalBasis 𝕜 F ∘ Fin.castLE (min_le_right _ _)
  have hv : Orthonormal 𝕜 v := (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ (Fin.castLE_injective _)
  have hw : Orthonormal 𝕜 w := (stdOrthonormalBasis 𝕜 F).orthonormal.comp _ (Fin.castLE_injective _)
  let D : (Fin p → ℝ) →ₗ[ℝ] (E →ₗ[𝕜] F) :=
    { toFun := fun x ↦ ∑ i : Fin p, (x i : 𝕜) • (rankOne 𝕜 (w i) (v i)).toLinearMap
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, RCLike.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, RCLike.ofReal_mul,
          LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply]
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c]; simp only [smul_smul, mul_assoc] }
  have hD_norm : ∀ x : Fin p → ℝ, N (D x) = N.gauge x := fun x ↦ (N.gauge_apply hv hw x).symm
  have hD_inj : Function.Injective D := fun x y hxy ↦
    sub_eq_zero.mp ((N.eq_zero_iff_gauge.mp hN) (x - y)
      (by rw [← hD_norm, map_sub, hxy, sub_self, map_zero]))
  refine ⟨fun h A B hadd ↦ ?_, fun hray A B hadd ↦ ?_⟩
  · rcases h (D A) (D B) (by rw [← map_add, hD_norm, hD_norm, hD_norm, hadd]) with
      h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
    · exact Or.inl (hD_inj (h0.trans (map_zero D).symm))
    · exact Or.inr (Or.inl (hD_inj (h0.trans (map_zero D).symm)))
    · exact Or.inr (Or.inr ⟨r₁, r₂, hr₁, hr₂, hD_inj (by simpa only [map_smul] using hr)⟩)
  · have hsmul : ∀ (r : ℝ) (M : E →ₗ[𝕜] F), N (r • M) = |r| * N M := fun r M ↦ by
      have hr : r • M = (r : 𝕜) • M := by ext z; exact RCLike.real_smul_eq_coe_smul r (M z)
      rw [hr, map_smul_eq_mul, RCLike.norm_ofReal]
    let N_real : Seminorm ℝ (E →ₗ[𝕜] F) :=
      { toFun := N, map_zero' := map_zero N, add_le' := map_add_le_add N,
        neg' := map_neg_eq_map N, smul' := fun r M ↦ by rw [Real.norm_eq_abs]; exact hsmul r M }
    exact sameRay_of_unit_add_eq_two N_real hN
      (fun u v hu hv' huv ↦ eq_of_unit_add_eq_two_of_gauge_sameRay N hray hu hv' huv) hadd

private lemma tendsto_finset_sum_zero {V ι : Type*} [TopologicalSpace V] (s : Finset ι)
    (f : ι → V → ℝ) (x : V) (hf : ∀ i ∈ s, Filter.Tendsto (f i) (nhds x) (nhds 0)) :
    Filter.Tendsto (fun v ↦ ∑ i ∈ s, f i v) (nhds x) (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simpa [Finset.sum_insert has] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_seminorm_of_bound {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] (M : Seminorm ℝ V) (hbound : ∃ f : V → V → ℝ, (∀ x y, M (y - x) ≤ f x y) ∧
      ∀ x, Filter.Tendsto (f x) (nhds x) (nhds 0)) : Continuous M := by
  obtain ⟨f, hfb, hft⟩ := hbound; refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) (hft x); rw [Real.norm_eq_abs, abs_le]
  have h1 := map_add_le_add M (y - x) x; have h2 := map_add_le_add M (x - y) y
  rw [sub_add_cancel] at h1
  rw [sub_add_cancel, show x - y = -(y - x) by abel, map_neg_eq_map] at h2
  exact ⟨by linarith [hfb x y], by linarith [hfb x y]⟩

private lemma continuous_seminorm_fin {p : ℕ} (M : Seminorm ℝ (Fin p → ℝ)) : Continuous M :=
  continuous_seminorm_of_bound M
    ⟨fun x y ↦ ∑ i : Fin p, |y i - x i| * M (Pi.single i 1), fun x y ↦ by
      calc M (y - x) = M (∑ i : Fin p, (y i - x i) • Pi.single i (1 : ℝ)) :=
            congrArg M (by ext j; simp [Finset.sum_apply, Pi.single_apply])
        _ ≤ ∑ i : Fin p, M ((y i - x i) • Pi.single i (1 : ℝ)) :=
            Finset.le_sum_of_subadditive M (map_zero M).le (map_add_le_add M) _ _
        _ = ∑ i : Fin p, |y i - x i| * M (Pi.single i 1) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs],
      fun x ↦ tendsto_finset_sum_zero Finset.univ _ x fun i _ ↦ by
        simpa using (((continuous_apply i).tendsto x).sub
          (tendsto_const_nhds (x := x i))).abs.mul_const (M (Pi.single i 1))⟩

private lemma continuous_seminorm_matrix {m n : ℕ} (M : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ)) :
    Continuous M :=
  continuous_seminorm_of_bound M
    ⟨fun A B ↦ ∑ i : Fin m, ∑ j : Fin n, |B i j - A i j| * M (Matrix.single i j 1), fun A B ↦ by
      have hsum : B - A =
          ∑ i : Fin m, ∑ j : Fin n, (B i j - A i j) • Matrix.single i j (1 : ℝ) := by
        ext r c; simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.single_apply]
        rw [Finset.sum_eq_single r (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
          (by simp), Finset.sum_eq_single c (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
      calc M (B - A) = M (∑ i : Fin m, ∑ j : Fin n, (B i j - A i j) • Matrix.single i j (1 : ℝ)) :=
            congrArg M hsum
        _ ≤ ∑ i : Fin m, M (∑ j : Fin n, (B i j - A i j) • Matrix.single i j (1 : ℝ)) :=
            Finset.le_sum_of_subadditive M (map_zero M).le (map_add_le_add M) _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, M ((B i j - A i j) • Matrix.single i j (1 : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦
              Finset.le_sum_of_subadditive M (map_zero M).le (map_add_le_add M) _ _
        _ = ∑ i : Fin m, ∑ j : Fin n, |B i j - A i j| * M (Matrix.single i j 1) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [map_smul_eq_mul, Real.norm_eq_abs],
      fun A ↦ tendsto_finset_sum_zero Finset.univ _ A fun i _ ↦
        tendsto_finset_sum_zero Finset.univ _ A fun j _ ↦ by
          have hcont : Continuous fun B : Matrix (Fin m) (Fin n) ℝ ↦ B i j :=
            (continuous_apply j).comp (continuous_apply i)
          simpa using (hcont.tendsto A |>.sub (tendsto_const_nhds (x := A i j))).abs.mul_const
            (M (Matrix.single i j 1))⟩

private lemma interior_seminormClosedBall {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [ContinuousSMul ℝ V] (M : Seminorm ℝ V) (hMcont : Continuous M) :
    interior {v : V | M v ≤ 1} = {v : V | M v < 1} := by
  refine le_antisymm ?_ (interior_maximal (fun _ (h : M _ < 1) ↦ le_of_lt h)
    (isOpen_lt hMcont continuous_const))
  intro v hv
  have hnhds : (fun t : ℝ ↦ t • v) ⁻¹' interior {u : V | M u ≤ 1} ∈ nhds (1 : ℝ) :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using hv))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : (1 + δ / 2) • v ∈ {u : V | M u ≤ 1} := interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith))
  simp only [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ / 2)]
    at hmem
  rw [Set.mem_ofPred_eq]; by_cases hv0 : M v = 0
  · rw [hv0]; norm_num
  · have : 0 < M v := lt_of_le_of_ne (apply_nonneg M v) (Ne.symm hv0); nlinarith

private lemma strictConvex_seminormClosedBall_iff_sameRay {V : Type*} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] [ContinuousSMul ℝ V] (M : Seminorm ℝ V)
    (hMcont : Continuous M) (hM0 : ∀ v : V, M v = 0 → v = 0) :
    StrictConvex ℝ {v : V | M v ≤ 1} ↔ ∀ u v : V, M (u + v) = M u + M v → SameRay ℝ u v := by
  have hint := interior_seminormClosedBall M hMcont
  refine ⟨fun hs u v hadd ↦ sameRay_of_unit_add_eq_two M hM0 (fun a b ha hb hab ↦ ?_) hadd,
    fun hray x hx y hy hne a b ha hb hab ↦ ?_⟩
  · by_contra hne
    have hmem := hs (by simpa using ha.le) (by simpa using hb.le) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hint, Set.mem_ofPred_eq, ← smul_add, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num),
      hab] at hmem; norm_num at hmem
  · rw [hint, Set.mem_ofPred_eq]; refine lt_of_le_of_ne ?_ fun heq ↦ hne ?_
    · calc M (a • x + b • y) ≤ M (a • x) + M (b • y) := map_add_le_add M _ _
        _ = a * M x + b * M y := by
            rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha.le,
              Real.norm_of_nonneg hb.le]
        _ ≤ 1 := by nlinarith [show M x ≤ 1 from hx, show M y ≤ 1 from hy]
    · have htri : 1 ≤ a * M x + b * M y := by
        have h1 := map_add_le_add M (a • x) (b • y)
        rwa [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hb.le, heq] at h1
      have hmx : M x = 1 := by nlinarith [show M x ≤ 1 from hx, show M y ≤ 1 from hy]
      have hmy : M y = 1 := by nlinarith [show M x ≤ 1 from hx, show M y ≤ 1 from hy]
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := (hray _ _ (by
          rw [heq, map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha.le,
            Real.norm_of_nonneg hb.le, hmx, hmy, mul_one, mul_one, hab])).exists_pos
        (smul_ne_zero ha.ne' fun h ↦ by simp [h] at hmx)
        (smul_ne_zero hb.ne' fun h ↦ by simp [h] at hmy)
      have hr' : (r₁ * a) • x = (r₂ * b) • y := by simpa only [mul_smul] using hr
      have hgr : (r₁ * a) * M x = (r₂ * b) * M y := by
        have := congrArg M hr'
        rwa [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (mul_pos hr₁ ha).le,
          Real.norm_of_nonneg (mul_pos hr₂ hb).le] at this
      rw [hmx, hmy, mul_one, mul_one] at hgr; rw [hgr] at hr'
      exact smul_right_injective V (mul_pos hr₂ hb).ne' hr'

private lemma sameRay_linearEquiv_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (x y : V) :
    SameRay ℝ (e x) (e y) ↔ SameRay ℝ x y :=
  ⟨by rintro (h | h | ⟨r₁, r₂, hr₁, hr₂, hr⟩)
      · exact Or.inl (e.injective (h.trans (map_zero e).symm))
      · exact Or.inr (Or.inl (e.injective (h.trans (map_zero e).symm)))
      · exact Or.inr (Or.inr ⟨r₁, r₂, hr₁, hr₂, e.injective (by simpa only [map_smul] using hr)⟩),
    fun h ↦ h.map e.toLinearMap⟩

/-- Geometric unit-ball characterization of essential strict convexity for unitarily invariant
matrix seminorms on `Matrix (Fin m) (Fin n) ℝ` (in the canonical product topology). -/
theorem strictConvex_matrixClosedBall_iff_gauge {m n : ℕ}
    (N : UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) :
    StrictConvex ℝ {A : Matrix (Fin m) (Fin n) ℝ | N A.toEuclideanLin ≤ 1} ↔
      StrictConvex ℝ
        {x : Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin n)))
          (finrank ℝ (EuclideanSpace ℝ (Fin m)))) → ℝ | N.gauge x ≤ 1} := by
  by_cases hzero : ∀ A, N A = 0
  · rw [show {A : Matrix (Fin m) (Fin n) ℝ | N A.toEuclideanLin ≤ 1} = Set.univ from by
        ext A; simp [hzero A.toEuclideanLin],
      show {x : Fin (min (finrank ℝ (EuclideanSpace ℝ (Fin n)))
          (finrank ℝ (EuclideanSpace ℝ (Fin m)))) → ℝ | N.gauge x ≤ 1} = Set.univ from by
        ext x; simp [gauge_eq_zero_of_forall_eq_zero N hzero x]]
    exact ⟨fun _ ↦ strictConvex_univ, fun _ ↦ strictConvex_univ⟩
  · push Not at hzero; have hN := N.forall_eq_zero_of_ne_zero hzero
    change StrictConvex ℝ {A : Matrix (Fin m) (Fin n) ℝ | N.toMatrixSeminorm A ≤ 1} ↔ _
    rw [strictConvex_seminormClosedBall_iff_sameRay N.toMatrixSeminorm
        (continuous_seminorm_matrix _) (fun A hA ↦
          (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).injective
            (by rw [map_zero]; exact hN A.toEuclideanLin hA)),
      strictConvex_seminormClosedBall_iff_sameRay N.gauge (continuous_seminorm_fin _)
        ((N.eq_zero_iff_gauge).mp hN)]
    let e := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)
    refine Iff.trans ⟨fun h A B hAB ↦ ?_, fun h A B hAB ↦ ?_⟩ (sameRay_add_iff_gauge N hN)
    · simpa [e] using (sameRay_linearEquiv_iff e _ _).mpr
        (h (e.symm A) (e.symm B) (by simp [e, hAB]))
    · exact (sameRay_linearEquiv_iff e _ _).mp (h (e A) (e B) (by simpa [e, map_add] using hAB))

end TauCeti.UnitarilyInvariantSeminorm

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`Fin 2`) -/

namespace Matrix

open TauCeti.UnitarilyInvariantSeminorm in
private lemma not_strictConvex_matrixBall_of_midpoint
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : N A.toEuclideanLin ≤ 1) (hB : N B.toEuclideanLin ≤ 1)
    (hne : A ≠ B) (hmid_ge : 1 ≤ N ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B).toEuclideanLin) :
    ¬ StrictConvex ℝ {M : Matrix (Fin 2) (Fin 2) ℝ | N M.toEuclideanLin ≤ 1} := fun hs ↦ by
  have hmid := hs hA hB hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show {M : Matrix (Fin 2) (Fin 2) ℝ | N M.toEuclideanLin ≤ 1} =
    {M | N.toMatrixSeminorm M ≤ 1} from rfl,
    interior_seminormClosedBall N.toMatrixSeminorm (continuous_seminorm_matrix _),
    Set.mem_ofPred_eq, toMatrixSeminorm_apply] at hmid
  linarith

open TauCeti.UnitarilyInvariantSeminorm in
/-- The Frobenius norm on `Matrix (Fin 2) (Fin 2) ℝ` has a strictly convex closed unit ball. -/
theorem strictConvex_frobenius_matrixClosedBall_fin_two :
    StrictConvex ℝ {A : Matrix (Fin 2) (Fin 2) ℝ |
      (frobenius ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) A.toEuclideanLin ≤ 1} := by
  let N := frobenius ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  rw [strictConvex_matrixClosedBall_iff_gauge N]
  have hN : ∀ A, N A = 0 → A = 0 := fun A hA ↦ by
    dsimp only [N] at hA; rwa [← schatten_two, schatten_apply_eq_zero_iff] at hA
  rw [strictConvex_seminormClosedBall_iff_sameRay N.gauge (continuous_seminorm_fin _)
    ((N.eq_zero_iff_gauge).mp hN)]
  let p := min (finrank ℝ (EuclideanSpace ℝ (Fin 2))) (finrank ℝ (EuclideanSpace ℝ (Fin 2)))
  let v : Fin p → EuclideanSpace ℝ (Fin 2) :=
    stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) ∘ Fin.castLE (min_le_left _ _)
  let w : Fin p → EuclideanSpace ℝ (Fin 2) :=
    stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) ∘ Fin.castLE (min_le_right _ _)
  have hv : Orthonormal ℝ v := (stdOrthonormalBasis ℝ _).orthonormal.comp _ (Fin.castLE_injective _)
  have hw : Orthonormal ℝ w := (stdOrthonormalBasis ℝ _).orthonormal.comp _ (Fin.castLE_injective _)
  have hgauge_eq : ∀ x : Fin p → ℝ, N.gauge x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p))‖ :=
    fun x ↦ by
      let b := OrthonormalBasis.mk hv
        (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [p])).ge
      dsimp only [N]; rw [gauge_apply _ hv hw x, frobenius_apply b, PiLp.norm_eq_of_L2]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [b, OrthonormalBasis.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, rankOne_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [orthonormal_iff_ite.mp hv j i, hj])
        (by simp)]
      simp [hv.1 i, norm_smul, hw.1 i]
  intro x y hadd; simp only [hgauge_eq] at hadd
  have hadd_e : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p)) +
      (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin p))‖ =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p))‖ +
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin p))‖ := by simpa using hadd
  exact (sameRay_linearEquiv_iff (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm _ _).mp
    ((sameRay_iff_norm_add).mpr hadd_e)

open scoped Matrix.Norms.L2Operator in
open TauCeti.UnitarilyInvariantSeminorm in
/-- The spectral norm on `Matrix (Fin 2) (Fin 2) ℝ` does not have a strictly convex closed unit
ball. -/
theorem not_strictConvex_opNorm_matrixClosedBall_fin_two :
    ¬ StrictConvex ℝ {A : Matrix (Fin 2) (Fin 2) ℝ |
      (opNorm ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) A.toEuclideanLin ≤ 1} := by
  let N := opNorm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine @not_strictConvex_matrixBall_of_midpoint N A B ?_ ?_
    (fun h ↦ by simpa [A, B] using congrFun (congrFun h 1) 1) ?_
  · rw [opNorm_apply]; change ‖A‖ ≤ 1; rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
  · rw [opNorm_apply]; change ‖B‖ ≤ 1; rw [Matrix.l2_opNorm_one]
  · rw [opNorm_apply]; change (1 : ℝ) ≤ ‖(1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B‖
    rw [show (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Matrix.diagonal ![1, 1 / 2] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; norm_num, Matrix.l2_opNorm_diagonal]
    simpa using norm_le_pi_norm (![1, 1 / 2] : Fin 2 → ℝ) 0

open TauCeti.UnitarilyInvariantSeminorm in
/-- The nuclear norm on `Matrix (Fin 2) (Fin 2) ℝ` does not have a strictly convex closed unit
ball. -/
theorem not_strictConvex_nuclear_matrixClosedBall_fin_two :
    ¬ StrictConvex ℝ {A : Matrix (Fin 2) (Fin 2) ℝ |
      (nuclear ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))) A.toEuclideanLin ≤ 1} := by
  let N := nuclear ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hdiag (d : Fin 2 → ℝ) (π : Equiv.Perm (Fin 2)) (hanti : Antitone (fun k ↦ ‖d (π k)‖)) :
      N (Matrix.diagonal d).toEuclideanLin = ∑ k : Fin 2, ‖d (π k)‖ := by
    have hsum := (Matrix.diagonal d).toEuclideanLin.sum_fin_singularValues id rfl
    dsimp only [id] at hsum; rw [nuclear_apply, ← hsum]
    refine Finset.sum_equiv (finCongr finrank_euclideanSpace) (by simp) fun i _ ↦ ?_
    have hsv := Matrix.singularValues_toLin_diagonal e d π hanti (finCongr finrank_euclideanSpace i)
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hsv
    exact hsv.trans (congrArg (fun k ↦ ‖d (π k)‖) (Fin.ext rfl))
  refine @not_strictConvex_matrixBall_of_midpoint N A B ?_ ?_
    (fun h ↦ by simpa [A, B] using congrFun (congrFun h 0) 0) ?_
  · rw [hdiag ![1, 0] (Equiv.refl _) (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
    simp [Fin.sum_univ_two]
  · rw [hdiag ![0, 1] (Equiv.swap 0 1) (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
    simp [Fin.sum_univ_two]
  · rw [show (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Matrix.diagonal ![1 / 2, 1 / 2] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, B],
      hdiag ![1 / 2, 1 / 2] (Equiv.refl _)
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)]
    simp [Fin.sum_univ_two]; norm_num

end Matrix

namespace Seminorm.IsSymmetricGauge

open scoped Matrix.Norms.L2Operator in
/-- Strict inequality witness for Horn's triple-product symmetric-gauge bound on `2 × 2`
matrices. -/
theorem exists_strict_apply_singularValues_mul_mul_fin_two :
    ∃ (g : Seminorm ℝ (Fin 2 → ℝ)), g.IsSymmetricGauge ∧
      ∃ (L S R : Matrix (Fin 2) (Fin 2) ℝ),
        g (fun i ↦ (L * S * R).toEuclideanLin.singularValues i) <
          g (fun i ↦ L.toEuclideanLin.singularValues i * S.toEuclideanLin.singularValues i *
            R.toEuclideanLin.singularValues i) := by
  let g := normSeminorm ℝ (Fin 2 → ℝ); let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1; let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have hL0 : L.toEuclideanLin.singularValues 0 = 1 := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    change ‖L‖ = 1; rw [Matrix.l2_opNorm_diagonal]; exact le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  have hR0 : R.toEuclideanLin.singularValues 0 = 1 := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    change ‖R‖ = 1; rw [Matrix.l2_opNorm_diagonal]; exact le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1)
  have hS0 : S.toEuclideanLin.singularValues 0 = 1 := by
    rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]; exact Matrix.l2_opNorm_one
  refine ⟨g, isSymmetricGauge_normSeminorm, L, S, R, ?_⟩
  rw [show L * S * R = 0 from by ext i j; fin_cases i <;> fin_cases j <;> simp [L, S, R],
    map_zero, LinearMap.singularValues_zero]
  simp only [Pi.zero_apply, FunLike.coe_zero]
  rw [show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl, map_zero]
  linarith [show (1 : ℝ) ≤ g (fun i : Fin 2 ↦ L.toEuclideanLin.singularValues i *
      S.toEuclideanLin.singularValues i * R.toEuclideanLin.singularValues i) from by
    simpa [g, show L.toEuclideanLin.singularValues 0 * S.toEuclideanLin.singularValues 0 *
      R.toEuclideanLin.singularValues 0 = 1 by rw [hL0, hS0, hR0]; norm_num] using
      norm_le_pi_norm (fun i : Fin 2 ↦ L.toEuclideanLin.singularValues i *
        S.toEuclideanLin.singularValues i * R.toEuclideanLin.singularValues i) 0]

end Seminorm.IsSymmetricGauge
