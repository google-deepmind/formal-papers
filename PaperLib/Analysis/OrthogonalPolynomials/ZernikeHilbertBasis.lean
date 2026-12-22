module

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Zernike `L²` Hilbert Basis and Completeness on the Unit Disk

Defines `Polynomial.validZernikeIndex`, `Polynomial.ValidZernikeIndex`, and the normalized unit-disk
probability measure `Polynomial.zernikeDiskMeasure` on `EuclideanSpace ℝ (Fin 2)`, factored onto
`Complex.zernikeValidIndex` and `Complex.zernikeDiskMeasure 0` from
`PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality` via
`Complex.euclideanSpaceMeasurableEquiv`. Embeds `Polynomial.zernikeDisk` into
`MeasureTheory.Lp 𝕜 2 Polynomial.zernikeDiskMeasure` over any `[RCLike 𝕜]`, proves
orthonormality, deduces `L²` completeness directly from `Complex.zernikeHilbertBasis` /
`Complex.ae_eq_zero_of_forall_integral_zernikePoly_mul_conj_eq_zero`, constructs
`Polynomial.zernikeDiskHilbertBasis`, and derives Parseval identities, unit-disk completeness, and a
plane-wave Fourier Parseval identity.

## Main declarations

* **Valid indices and disk measure**: `Polynomial.validZernikeIndex`,
  `Polynomial.validZernikeIndex_def`, `Polynomial.validZernikeIndex_iff`,
  `Polynomial.ValidZernikeIndex`, `Polynomial.zernikeDiskMeasure`,
  `Polynomial.zernikeDiskMeasure_def`, `Polynomial.zernikeDiskMeasure_univ`,
  `Polynomial.instIsProbabilityMeasureZernikeDiskMeasure`,
  `Polynomial.zernikeDiskMeasure_eq_closedBall`, `Polynomial.zernikeDiskMeasure_compl_closedBall`,
  `Polynomial.ae_zernikeDiskMeasure_iff`, `Polynomial.memLp_zernikeDiskMeasure_iff`,
  `Polynomial.integral_zernikeDiskMeasure_smul`, `Polynomial.integral_zernikeDiskMeasure`,
  `Polynomial.integral_zernikeDiskMeasure_rclike`.
* **Zernike `L²` modes and Hilbert basis**: `Polynomial.memLp_zernikeDisk`,
  `Polynomial.zernikeDiskLp`, `Polynomial.coeFn_zernikeDiskLp`,
  `Polynomial.orthonormal_zernikeDiskLp`, `Polynomial.zernikeDisk_span_orthogonal_eq_bot`,
  `Polynomial.zernikeDiskHilbertBasis`, `Polynomial.coe_zernikeDiskHilbertBasis`,
  `Polynomial.coeFn_zernikeDiskHilbertBasis`.
* **Completeness, Parseval, and witnesses**:
  `Polynomial.ae_eq_zero_zernikeDiskMeasure_of_forall_integral_mul_eq_zero`,
  `Polynomial.ae_eq_zero_of_forall_integral_zernikeDisk_mul_eq_zero`,
  `Polynomial.hasSum_repr_zernikeDisk`, `Polynomial.hasSum_sq_repr_zernikeDisk`,
  `Polynomial.tsum_sq_repr_zernikeDisk`, `Polynomial.tsum_normSq_fourier_zernikeDisk_eq_one`,
  `Polynomial.not_validZernikeIndex_two_one`, `Polynomial.not_validZernikeIndex_one_two`.

## References

* Netzer Moriya, *A Hybrid Zernike-Lyapunov Framework for Aberration-Based Statistical Wavefront
  Reconstruction of Chaotic Optical Surfaces*, arXiv:2506.16847 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real ENNReal

namespace Polynomial

section MeasureAndIndex

/-- Valid Zernike mode index condition on `(n, m) : ℕ × ℤ`: `|m| ≤ n` and `2 ∣ (n - |m|)`.
-/
def validZernikeIndex (n : ℕ) (m : ℤ) : Prop := Complex.zernikeValidIndex n m

/-- Definitional formula for `Polynomial.validZernikeIndex`. -/
theorem validZernikeIndex_def (n : ℕ) (m : ℤ) :
    validZernikeIndex n m = (m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0) := by rfl

/-- Characterization of `Polynomial.validZernikeIndex`. -/
@[simp, grind =] theorem validZernikeIndex_iff (n : ℕ) (m : ℤ) :
    validZernikeIndex n m ↔ m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 := Iff.rfl

/-- Canonical subtype of valid Zernike mode indices `(n, m) : ℕ × ℤ`. -/
abbrev ValidZernikeIndex : Type := { p : ℕ × ℤ // validZernikeIndex p.1 p.2 }

/-- Normalized Lebesgue area measure `π⁻¹ • volume.restrict (Metric.ball 0 1)` on the unit
disk in `EuclideanSpace ℝ (Fin 2)`, factored onto `Complex.zernikeDiskMeasure 0`. -/
def zernikeDiskMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal Real.pi)⁻¹ •
    Measure.map Complex.euclideanSpaceMeasurableEquiv (Complex.zernikeDiskMeasure 0)

/-- Definitional formula for `Polynomial.zernikeDiskMeasure`. -/
theorem zernikeDiskMeasure_def :
    zernikeDiskMeasure = (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Metric.ball 0 1) := by
  rw [zernikeDiskMeasure, Complex.map_euclideanSpaceMeasurableEquiv_zernikeDiskMeasure_zero]

/-- Total mass `zernikeDiskMeasure Set.univ = 1`. -/
theorem zernikeDiskMeasure_univ : zernikeDiskMeasure Set.univ = 1 := by
  rw [zernikeDiskMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top]

/-- `Polynomial.zernikeDiskMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureZernikeDiskMeasure : IsProbabilityMeasure zernikeDiskMeasure :=
  ⟨zernikeDiskMeasure_univ⟩

/-- Closed-ball representation of `zernikeDiskMeasure`, using that the unit sphere has Haar
measure zero. -/
theorem zernikeDiskMeasure_eq_closedBall :
    zernikeDiskMeasure =
      (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Metric.closedBall 0 1) := by
  rw [zernikeDiskMeasure_def]; congr 1
  refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  · rw [Metric.closedBall_sdiff_ball, Measure.addHaar_sphere volume 0 1]

/-- The complement of `Metric.closedBall 0 1` has `zernikeDiskMeasure` zero. -/
theorem zernikeDiskMeasure_compl_closedBall :
    zernikeDiskMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 := by
  rw [zernikeDiskMeasure_eq_closedBall, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self,
    measure_empty, mul_zero]

/-- Almost-everywhere equivalence between `zernikeDiskMeasure` and
`volume.restrict (Metric.ball 0 1)`. -/
theorem ae_zernikeDiskMeasure_iff {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂zernikeDiskMeasure, p x) ↔
      ∀ᵐ x ∂(volume.restrict (Metric.ball 0 1)), p x := by
  rw [zernikeDiskMeasure_def]
  exact Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

/-- Equivalence of `MemLp` with respect to `zernikeDiskMeasure` and
`volume.restrict (Metric.ball 0 1)`. -/
theorem memLp_zernikeDiskMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {p : ℝ≥0∞} :
    MemLp f p zernikeDiskMeasure ↔ MemLp f p (volume.restrict (Metric.ball 0 1)) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hvol : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        ENNReal.ofReal Real.pi • zernikeDiskMeasure := by
      rw [zernikeDiskMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top,
        one_smul]
    exact hvol ▸ hf.smul_measure ENNReal.ofReal_ne_top
  · rw [zernikeDiskMeasure_def]
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')

/-- Integration with respect to `zernikeDiskMeasure` for maps into a normed real vector space. -/
theorem integral_zernikeDiskMeasure_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x, f x ∂zernikeDiskMeasure = (1 / Real.pi) • ∫ x in Metric.ball 0 1, f x := by
  rw [zernikeDiskMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le, one_div]

/-- Integration with respect to `zernikeDiskMeasure` for real-valued functions. -/
theorem integral_zernikeDiskMeasure (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂zernikeDiskMeasure = (1 / Real.pi) * ∫ x in Metric.ball 0 1, f x := by
  simpa only [smul_eq_mul] using integral_zernikeDiskMeasure_smul f

/-- Integration with respect to `zernikeDiskMeasure` for `[RCLike 𝕜]`-valued functions. -/
theorem integral_zernikeDiskMeasure_rclike {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin 2) → 𝕜) :
    ∫ x, f x ∂zernikeDiskMeasure =
      (algebraMap ℝ 𝕜 (1 / Real.pi)) * ∫ x in Metric.ball 0 1, f x := by
  rw [integral_zernikeDiskMeasure_smul, Algebra.smul_def]

end MeasureAndIndex

section LpModes

/-- Every real Cartesian Zernike mode `zernikeDisk n m` belongs to `ℒ²(zernikeDiskMeasure)` over
any `[RCLike 𝕜]`. -/
theorem memLp_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (m : ℤ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (algebraMap ℝ 𝕜) (zernikeDisk n m x))
      2 zernikeDiskMeasure := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (algebraMap ℝ 𝕜) (zernikeDisk n m x) := by
    simp_rw [RCLike.algebraMap_eq_ofReal]
    exact RCLike.continuous_ofReal.comp (continuous_zernikeDisk n m)
  refine MemLp.of_bound hcont.aestronglyMeasurable (zernikeNormConst n m) ?_
  filter_upwards [compl_mem_ae_iff.mpr zernikeDiskMeasure_compl_closedBall] with x hx
  simpa only [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs] using
    abs_zernikeDisk_le n m (Set.notMem_compl_iff.mp hx)

/-- The `Lp 𝕜 2 zernikeDiskMeasure` class of the Cartesian Zernike mode `zernikeDisk n m`. -/
@[expose] def zernikeDiskLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (m : ℤ) :
    Lp 𝕜 2 zernikeDiskMeasure :=
  (memLp_zernikeDisk 𝕜 n m).toLp _

/-- Almost-everywhere evaluation of `Polynomial.zernikeDiskLp` under `zernikeDiskMeasure`. -/
theorem coeFn_zernikeDiskLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (m : ℤ) :
    ⇑(zernikeDiskLp 𝕜 n m) =ᵐ[zernikeDiskMeasure]
      fun x ↦ (algebraMap ℝ 𝕜) (zernikeDisk n m x) := (memLp_zernikeDisk 𝕜 n m).coeFn_toLp

/-- The family `{ zernikeDiskLp 𝕜 k.1.1 k.1.2 | k : ValidZernikeIndex }` is orthonormal in
`Lp 𝕜 2 zernikeDiskMeasure` for any `[RCLike 𝕜]`. -/
theorem orthonormal_zernikeDiskLp (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 (fun k : ValidZernikeIndex ↦ zernikeDiskLp 𝕜 k.val.1 k.val.2) := by
  rw [orthonormal_iff_ite]; intro i j; rw [MeasureTheory.L2.inner_def]
  have hcongr : ∫ x,
      inner 𝕜 (zernikeDiskLp 𝕜 i.val.1 i.val.2 x) (zernikeDiskLp 𝕜 j.val.1 j.val.2 x)
      ∂zernikeDiskMeasure =
      ∫ x, ((zernikeDisk i.val.1 i.val.2 x * zernikeDisk j.val.1 j.val.2 x : ℝ) : 𝕜)
        ∂zernikeDiskMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_zernikeDiskLp 𝕜 i.val.1 i.val.2, coeFn_zernikeDiskLp 𝕜 j.val.1 j.val.2]
      with x hix hjx
    rw [hix, hjx]; simp only [RCLike.algebraMap_eq_ofReal]
    rw [RCLike.inner_apply, RCLike.conj_ofReal, RCLike.ofReal_mul, mul_comm]
  rw [hcongr, integral_ofReal, integral_zernikeDiskMeasure,
    integral_zernikeDisk_mul i.property.1 i.property.2 j.property.1 j.property.2]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    simp [hij, hval]

end LpModes

section CompletenessAndHilbertBasis

private lemma zernikePoly_zero_eq_of_le {m n : ℕ} (hmn : m ≤ n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Complex.zernikePoly 0 m n (Complex.euclideanSpaceEquiv.symm x) =
      if m = n then
        ((Real.sqrt (Complex.zernikeNormSq 0 m n) / Real.sqrt Real.pi : ℝ) : ℂ) *
          (zernikeDisk (m + n) 0 x : ℂ)
      else
        ((Real.sqrt (Complex.zernikeNormSq 0 m n) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          ((zernikeDisk (m + n) (n - m : ℕ) x : ℂ) +
            Complex.I * (zernikeDisk (m + n) (-(n - m : ℕ) : ℤ) x : ℂ)) := by
  set z : ℂ := Complex.euclideanSpaceEquiv.symm x
  have hz_xy : z = (⟨x 0, x 1⟩ : ℂ) := Complex.euclideanSpaceEquiv_symm_apply x
  have hnormSq : ‖(⟨x 0, x 1⟩ : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set N := m + n
  have hk_le : n - m ≤ N := by omega
  have hk_ev : (N - (n - m)) % 2 = 0 := by omega
  have hk_half : (N - (n - m)) / 2 = m := by omega
  have hpoly_base : Complex.zernikePoly 0 m n z =
      ((Real.sqrt (Complex.zernikeNormSq 0 m n) : ℝ) : ℂ) *
        Complex.orthonormalZernike 0 (m, n) z := by
    rw [Complex.orthonormalZernike_def]
    dsimp only
    have hsq : (Real.sqrt (Complex.zernikeNormSq 0 m n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Complex.zernikeNormSq_pos (by norm_num : (-1 : ℝ) < 0) m n)).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  rw [hpoly_base, Complex.orthonormalZernike_zero_eq_of_le hmn z, hz_xy, hnormSq]
  have hjac : ((-1 : ℝ) ^ m *
        (jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval (1 - 2 * (x 0 ^ 2 + x 1 ^ 2))) =
      (jacobiPoly ℝ 0 ((n - m : ℕ) : ℝ) m).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) := by
    rw [show (1 - 2 * (x 0 ^ 2 + x 1 ^ 2) : ℝ) = -(2 * (x 0 ^ 2 + x 1 ^ 2) - 1) by ring,
      jacobiPoly_eval_neg ℝ ((n - m : ℕ) : ℝ) 0 m]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← sq, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
    linear_combination
      ((jacobiPoly ℝ 0 ((n - m : ℕ) : ℝ) m).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1)) * hsign
  have hN_cast : ((m : ℝ) + (n : ℝ) + 1) = (N : ℝ) + 1 := by
    dsimp [N]; push_cast; ring
  split_ifs with hmeq
  · have hk0 : n - m = 0 := by omega
    have hdisk := zernikeDisk_eq_complex (n := N) (m := 0) (by simp) (by omega) x
    simp only [Int.natAbs_zero, Nat.cast_zero, Nat.sub_zero, zernikeNormConst_zero, le_refl,
      ↓reduceIte, pow_zero, Complex.one_re, mul_one,
      show N / 2 = m by omega] at hdisk
    have hpi : Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) =
        Real.sqrt ((N : ℝ) + 1) / Real.sqrt Real.pi := by
      rw [hN_cast, Real.sqrt_div (by positivity)]
    have hjac_c : (-1 : ℂ) ^ m *
          (((jacobiPoly ℝ ((0 : ℕ) : ℝ) 0 m).eval
            (1 - 2 * (x 0 ^ 2 + x 1 ^ 2)) : ℝ) : ℂ) =
        (((jacobiPoly ℝ 0 (0 : ℝ) m).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) : ℝ) : ℂ) := by
      have hjac0 := hjac
      rw [hk0, Nat.cast_zero] at hjac0
      exact_mod_cast hjac0
    rw [mul_assoc ((Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) ((-1 : ℂ) ^ m)
      ((⟨x 0, x 1⟩ : ℂ) ^ (n - m)), hk0, pow_zero, mul_one,
      mul_assoc ((Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) ((-1 : ℂ) ^ m),
      hjac_c, hpi, hdisk]
    push_cast; ring
  · have hkpos : 0 < n - m := by omega
    have h1 := zernikeDisk_eq_complex (n := N) (m := ((n - m : ℕ) : ℤ))
      (by simpa using hk_le) (by simpa using hk_ev) x
    have h2 := zernikeDisk_eq_complex (n := N) (m := -((n - m : ℕ) : ℤ))
      (by simpa using hk_le) (by simpa using hk_ev) x
    simp only [Int.natAbs_natCast, Int.natAbs_neg, hk_half,
      show (0 : ℤ) ≤ ((n - m : ℕ) : ℤ) from Int.natCast_nonneg (n - m),
      show ¬((0 : ℤ) ≤ -((n - m : ℕ) : ℤ)) by omega, ↓reduceIte,
      zernikeNormConst_of_ne_zero N (Int.natCast_ne_zero.mpr hkpos.ne'),
      zernikeNormConst_of_ne_zero N (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hkpos.ne'))]
      at h1 h2
    have hpi : Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) =
        Real.sqrt (2 * ((N : ℝ) + 1)) / Real.sqrt (2 * Real.pi) := by
      have hdiv : ((N : ℝ) + 1) / Real.pi = (2 * ((N : ℝ) + 1)) / (2 * Real.pi) := by
        field_simp
      rw [hN_cast, hdiv, Real.sqrt_div (by positivity)]
    have hjac_c : (-1 : ℂ) ^ m *
          (((jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval
            (1 - 2 * (x 0 ^ 2 + x 1 ^ 2)) : ℝ) : ℂ) =
        (((jacobiPoly ℝ 0 ((n - m : ℕ) : ℝ) m).eval
          (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) : ℝ) : ℂ) := by
      exact_mod_cast hjac
    have hreim : (⟨x 0, x 1⟩ : ℂ) ^ (n - m) =
        ((((⟨x 0, x 1⟩ : ℂ) ^ (n - m)).re : ℝ) : ℂ) +
          Complex.I * ((((⟨x 0, x 1⟩ : ℂ) ^ (n - m)).im : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im ((⟨x 0, x 1⟩ : ℂ) ^ (n - m))]
      ring
    have hmul_eq : ((Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          (-1 : ℂ) ^ m * (⟨x 0, x 1⟩ : ℂ) ^ (n - m) *
          (((jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval
            (1 - 2 * (x 0 ^ 2 + x 1 ^ 2)) : ℝ) : ℂ) =
        ((Real.sqrt (((m : ℝ) + (n : ℝ) + 1) / Real.pi) : ℝ) : ℂ) *
          ((⟨x 0, x 1⟩ : ℂ) ^ (n - m) * ((-1 : ℂ) ^ m *
            (((jacobiPoly ℝ ((n - m : ℕ) : ℝ) 0 m).eval
              (1 - 2 * (x 0 ^ 2 + x 1 ^ 2)) : ℝ) : ℂ))) := by ring
    rw [hmul_eq, hjac_c, hreim, h1, h2, hpi]
    push_cast; ring

private lemma exists_star_zernikePoly_eq_zernikeDisk (m n : ℕ) :
    ∃ (c₁ c₂ : ℂ) (idx₁ idx₂ : ValidZernikeIndex), ∀ x : EuclideanSpace ℝ (Fin 2),
      starRingEnd ℂ (Complex.zernikePoly 0 m n (Complex.euclideanSpaceEquiv.symm x)) =
        c₁ * (zernikeDisk idx₁.val.1 idx₁.val.2 x : ℂ) +
          c₂ * (zernikeDisk idx₂.val.1 idx₂.val.2 x : ℂ) := by
  by_cases hmn : m ≤ n
  · set N := m + n
    set k := n - m
    have hk_le : k ≤ N := by omega
    have hk_ev : (N - k) % 2 = 0 := by omega
    by_cases hmeq : m = n
    · have hk0 : k = 0 := by omega
      have hv0' : validZernikeIndex N 0 := by
        rw [validZernikeIndex_iff]; exact ⟨Nat.zero_le _, by simpa [hk0] using hk_ev⟩
      refine ⟨((Real.sqrt (Complex.zernikeNormSq 0 m n) / Real.sqrt Real.pi : ℝ) : ℂ), 0,
        ⟨(N, 0), hv0'⟩, ⟨(N, 0), hv0'⟩, fun x ↦ ?_⟩
      have hp := congrArg (starRingEnd ℂ) (zernikePoly_zero_eq_of_le hmn x)
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmeq hc] at hp
      simpa using hp
    · have hv1 : validZernikeIndex N (k : ℤ) := by
        rw [validZernikeIndex_iff]; simpa using ⟨hk_le, hk_ev⟩
      have hv2 : validZernikeIndex N (-(k : ℤ)) := by
        rw [validZernikeIndex_iff]; simpa using ⟨hk_le, hk_ev⟩
      set c : ℂ :=
        ((Real.sqrt (Complex.zernikeNormSq 0 m n) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
      refine ⟨c, -c * Complex.I,
        ⟨(N, (k : ℤ)), hv1⟩, ⟨(N, -(k : ℤ)), hv2⟩, fun x ↦ ?_⟩
      have hp := congrArg (starRingEnd ℂ) (zernikePoly_zero_eq_of_le hmn x)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hmeq] at hp
      rw [hp]
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      change c * ((zernikeDisk N (k : ℤ) x : ℂ) +
          -Complex.I * (zernikeDisk N (-(k : ℤ)) x : ℂ)) =
        c * (zernikeDisk N (k : ℤ) x : ℂ) +
          (-c * Complex.I) * (zernikeDisk N (-(k : ℤ)) x : ℂ)
      ring
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    set N := n + m
    set k := m - n
    have hk_le : k ≤ N := by omega
    have hk_ev : (N - k) % 2 = 0 := by omega
    have hv1 : validZernikeIndex N (k : ℤ) := by
      rw [validZernikeIndex_iff]; simpa using ⟨hk_le, hk_ev⟩
    have hv2 : validZernikeIndex N (-(k : ℤ)) := by
      rw [validZernikeIndex_iff]; simpa using ⟨hk_le, hk_ev⟩
    set c : ℂ := ((Real.sqrt (Complex.zernikeNormSq 0 n m) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
    refine ⟨c, c * Complex.I,
      ⟨(N, (k : ℤ)), hv1⟩, ⟨(N, -(k : ℤ)), hv2⟩, fun x ↦ ?_⟩
    rw [Complex.conj_zernikePoly, zernikePoly_zero_eq_of_le hnm x,
      ite_eq_right_iff.mpr fun hc ↦ False.elim (hmn (le_of_eq hc.symm))]
    change c * ((zernikeDisk N (k : ℤ) x : ℂ) +
        Complex.I * (zernikeDisk N (-(k : ℤ)) x : ℂ)) =
      c * (zernikeDisk N (k : ℤ) x : ℂ) + c * Complex.I * (zernikeDisk N (-(k : ℤ)) x : ℂ)
    ring

private lemma ae_eq_zero_ball_complex_of_forall_integral_zernikeDisk_mul_eq_zero
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : MemLp g 2 (volume.restrict (Metric.ball 0 1)))
    (hzero : ∀ k : ValidZernikeIndex,
      ∫ x in Metric.ball 0 1, (zernikeDisk k.val.1 k.val.2 x : ℂ) * g x = 0) :
    g =ᵐ[volume.restrict (Metric.ball 0 1)] 0 := by
  let e := Complex.euclideanSpaceMeasurableEquiv
  have hemp := Complex.measurePreserving_euclideanSpaceMeasurableEquiv_ball
  have hg_c : MemLp (fun z : ℂ ↦ g (e z)) 2 (Complex.zernikeDiskMeasure 0) := by
    rw [Complex.zernikeDiskMeasure_zero]
    exact hg.comp_measurePreserving hemp
  have hzero_c : ∀ m n : ℕ,
      ∫ z, g (e z) * starRingEnd ℂ (Complex.zernikePoly 0 m n z)
        ∂Complex.zernikeDiskMeasure 0 = 0 := fun m n ↦ by
    obtain ⟨c₁, c₂, idx₁, idx₂, hpoly⟩ := exists_star_zernikePoly_eq_zernikeDisk m n
    have hi₁ : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (zernikeDisk idx₁.val.1 idx₁.val.2 x : ℂ) * g x) (volume.restrict (Metric.ball 0 1)) :=
      (memLp_zernikeDiskMeasure_iff.mp
        (memLp_zernikeDisk ℂ idx₁.val.1 idx₁.val.2)).integrable_mul hg
    have hi₂ : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (zernikeDisk idx₂.val.1 idx₂.val.2 x : ℂ) * g x) (volume.restrict (Metric.ball 0 1)) :=
      (memLp_zernikeDiskMeasure_iff.mp
        (memLp_zernikeDisk ℂ idx₂.val.1 idx₂.val.2)).integrable_mul hg
    have heq_ee : ∀ z : ℂ, e z = Complex.euclideanSpaceEquiv (z) := fun z ↦ by
      rw [Complex.euclideanSpaceMeasurableEquiv_apply, Complex.euclideanSpaceEquiv_apply]
    have hcomp : ∀ z : ℂ, Complex.euclideanSpaceEquiv.symm (e z) = z := fun z ↦ by
      rw [heq_ee, Complex.euclideanSpaceEquiv.symm_apply_apply]
    have hint_eq : ∫ z, g (e z) * starRingEnd ℂ (Complex.zernikePoly 0 m n z)
          ∂Complex.zernikeDiskMeasure 0 =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          g x * starRingEnd ℂ
            (Complex.zernikePoly 0 m n (Complex.euclideanSpaceEquiv.symm x)) := by
      rw [Complex.zernikeDiskMeasure_zero]
      have hcongr : (fun z : ℂ ↦ g (e z) * starRingEnd ℂ (Complex.zernikePoly 0 m n z)) =
          fun z ↦ g (e z) * starRingEnd ℂ
            (Complex.zernikePoly 0 m n (Complex.euclideanSpaceEquiv.symm (e z))) := by
        ext z; rw [hcomp z]
      rw [hcongr]
      exact hemp.integral_comp' (g := fun x ↦
        g x * starRingEnd ℂ (Complex.zernikePoly 0 m n (Complex.euclideanSpaceEquiv.symm x)))
    rw [hint_eq]
    have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          g x * starRingEnd ℂ (Complex.zernikePoly 0 m n (Complex.euclideanSpaceEquiv.symm x))) =
        fun x ↦ c₁ * ((zernikeDisk idx₁.val.1 idx₁.val.2 x : ℂ) * g x) +
          c₂ * ((zernikeDisk idx₂.val.1 idx₂.val.2 x : ℂ) * g x) := by
      ext x; rw [hpoly x]; ring
    rw [hsplit, integral_add (hi₁.const_mul c₁) (hi₂.const_mul c₂),
      integral_const_mul, integral_const_mul, hzero idx₁, hzero idx₂,
      mul_zero, mul_zero, add_zero]
  have hae_c : (fun z : ℂ ↦ g (e z)) =ᵐ[Complex.zernikeDiskMeasure 0] 0 :=
    Complex.ae_eq_zero_of_forall_integral_zernikePoly_mul_conj_eq_zero
      (by norm_num : (-1 : ℝ) < 0) hg_c hzero_c
  rw [Complex.zernikeDiskMeasure_zero] at hae_c
  have hemp_symm : MeasurePreserving e.symm
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    ⟨e.symm.measurable, by
      rw [← hemp.map_eq, Measure.map_map e.symm.measurable e.measurable]; simp⟩
  have hback := hemp_symm.quasiMeasurePreserving.ae_eq_comp hae_c
  filter_upwards [hback] with x hx
  simpa using hx

/-- **Unit-disk `L²` completeness under `zernikeDiskMeasure`**: if
`f ∈ ℒ²(zernikeDiskMeasure)` is orthogonal to every valid Zernike mode
`zernikeDisk k.1.1 k.1.2`, then `f =ᵐ[zernikeDiskMeasure] 0`. -/
theorem ae_eq_zero_zernikeDiskMeasure_of_forall_integral_mul_eq_zero
    {𝕜 : Type*} [RCLike 𝕜] {f : EuclideanSpace ℝ (Fin 2) → 𝕜}
    (hf : MemLp f 2 zernikeDiskMeasure)
    (hzero : ∀ k : ValidZernikeIndex,
      ∫ x, (algebraMap ℝ 𝕜 (zernikeDisk k.val.1 k.val.2 x)) * f x ∂zernikeDiskMeasure = 0) :
    f =ᵐ[zernikeDiskMeasure] 0 := by
  have hf_ball : MemLp f 2 (volume.restrict (Metric.ball 0 1)) :=
    memLp_zernikeDiskMeasure_iff.mp hf
  have hzero_ball : ∀ k : ValidZernikeIndex,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (algebraMap ℝ 𝕜 (zernikeDisk k.val.1 k.val.2 x)) * f x = 0 := fun k ↦ by
    have hk := hzero k
    rw [integral_zernikeDiskMeasure_rclike] at hk
    have hpi : algebraMap ℝ 𝕜 (1 / Real.pi) ≠ 0 := by
      simp only [RCLike.algebraMap_eq_ofReal, ne_eq, RCLike.ofReal_eq_zero]
      exact one_div_ne_zero Real.pi_ne_zero
    exact (mul_eq_zero.mp hk).resolve_left hpi
  let g_re : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (RCLike.re (f x) : ℂ)
  let g_im : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (RCLike.im (f x) : ℂ)
  have hg_re_lp : MemLp g_re 2 (volume.restrict (Metric.ball 0 1)) :=
    hf_ball.mono
      ((Complex.continuous_ofReal.comp RCLike.continuous_re).comp_aestronglyMeasurable
        hf_ball.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp [g_re]; rw [Complex.norm_real]; exact RCLike.norm_re_le_norm (f x))
  have hg_im_lp : MemLp g_im 2 (volume.restrict (Metric.ball 0 1)) :=
    hf_ball.mono
      ((Complex.continuous_ofReal.comp RCLike.continuous_im).comp_aestronglyMeasurable
        hf_ball.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp [g_im]; rw [Complex.norm_real]; exact RCLike.norm_im_le_norm (f x))
  have hzero_parts : ∀ k : ValidZernikeIndex,
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk k.val.1 k.val.2 x : ℂ) * g_re x = 0) ∧
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk k.val.1 k.val.2 x : ℂ) * g_im x = 0) := fun k ↦ by
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (algebraMap ℝ 𝕜 (zernikeDisk k.val.1 k.val.2 x)) * f x)
        (volume.restrict (Metric.ball 0 1)) :=
      (memLp_zernikeDiskMeasure_iff.mp (memLp_zernikeDisk 𝕜 k.val.1 k.val.2)).integrable_mul hf_ball
    have hre_comm := RCLike.reCLM.integral_comp_comm hi
    have him_comm := RCLike.imCLM.integral_comp_comm hi
    rw [hzero_ball k, map_zero] at hre_comm him_comm
    simp only [RCLike.reCLM_apply, RCLike.imCLM_apply] at hre_comm him_comm
    have hre_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        RCLike.re ((algebraMap ℝ 𝕜 (zernikeDisk k.val.1 k.val.2 x)) * f x)) =
        fun x ↦ zernikeDisk k.val.1 k.val.2 x * RCLike.re (f x) := by
      ext x
      rw [RCLike.algebraMap_eq_ofReal, RCLike.re_ofReal_mul]
    have him_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        RCLike.im ((algebraMap ℝ 𝕜 (zernikeDisk k.val.1 k.val.2 x)) * f x)) =
        fun x ↦ zernikeDisk k.val.1 k.val.2 x * RCLike.im (f x) := by
      ext x
      rw [RCLike.algebraMap_eq_ofReal, RCLike.im_ofReal_mul]
    rw [hre_eq] at hre_comm
    rw [him_eq] at him_comm
    constructor
    · simp_rw [g_re, ← Complex.ofReal_mul]
      simpa [hre_comm] using
        (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Metric.ball 0 1))
          (f := fun x ↦ zernikeDisk k.val.1 k.val.2 x * RCLike.re (f x)))
    · simp_rw [g_im, ← Complex.ofReal_mul]
      simpa [him_comm] using
        (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Metric.ball 0 1))
          (f := fun x ↦ zernikeDisk k.val.1 k.val.2 x * RCLike.im (f x)))
  have hae_re : g_re =ᵐ[volume.restrict (Metric.ball 0 1)] 0 :=
    ae_eq_zero_ball_complex_of_forall_integral_zernikeDisk_mul_eq_zero hg_re_lp
      fun k ↦ (hzero_parts k).1
  have hae_im : g_im =ᵐ[volume.restrict (Metric.ball 0 1)] 0 :=
    ae_eq_zero_ball_complex_of_forall_integral_zernikeDisk_mul_eq_zero hg_im_lp
      fun k ↦ (hzero_parts k).2
  refine ae_zernikeDiskMeasure_iff.mpr ?_
  filter_upwards [hae_re, hae_im] with x hrx hix
  have hr0 : RCLike.re (f x) = 0 := by simpa [g_re] using hrx
  have hi0 : RCLike.im (f x) = 0 := by simpa [g_im] using hix
  rw [← RCLike.re_add_im (f x), hr0, hi0]
  simp

/-- **Unit-disk `L²` completeness on `Metric.ball 0 1`**: if
`f ∈ ℒ²(volume.restrict (Metric.ball 0 1))` has vanishing integral against every valid Zernike
mode `zernikeDisk k.1.1 k.1.2` over `Metric.ball 0 1`, then `f = 0` Lebesgue-almost everywhere on
`Metric.ball 0 1`. -/
theorem ae_eq_zero_of_forall_integral_zernikeDisk_mul_eq_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Metric.ball 0 1)))
    (hzero : ∀ k : ValidZernikeIndex,
      ∫ x in Metric.ball 0 1, f x * zernikeDisk k.val.1 k.val.2 x = 0) :
    f =ᵐ[volume.restrict (Metric.ball 0 1)] 0 := by
  refine ae_zernikeDiskMeasure_iff.mp
    (ae_eq_zero_zernikeDiskMeasure_of_forall_integral_mul_eq_zero
      (memLp_zernikeDiskMeasure_iff.mpr hf) fun k ↦ ?_)
  rw [integral_zernikeDiskMeasure]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show (fun x ↦ zernikeDisk k.val.1 k.val.2 x * f x) =
      fun x ↦ f x * zernikeDisk k.val.1 k.val.2 x by ext x; ring, hzero k, mul_zero]

/-- **Orthogonal-complement triviality (`L²` completeness)** of the valid Cartesian Zernike
modes on the unit disk over any `[RCLike 𝕜]`. -/
theorem zernikeDisk_span_orthogonal_eq_bot (𝕜 : Type*) [RCLike 𝕜] :
    (Submodule.span 𝕜 (Set.range fun k : ValidZernikeIndex ↦
      zernikeDiskLp 𝕜 k.val.1 k.val.2))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hzero : ∀ k : ValidZernikeIndex,
      ∫ x, (algebraMap ℝ 𝕜 (zernikeDisk k.val.1 k.val.2 x)) * (g x)
        ∂zernikeDiskMeasure = 0 := by
    intro k
    have hinn : inner 𝕜 (zernikeDiskLp 𝕜 k.val.1 k.val.2) g = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at hinn
    rw [← hinn]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_zernikeDiskLp 𝕜 k.val.1 k.val.2] with x hx
    rw [hx, RCLike.inner_apply, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, mul_comm]
  exact Lp.eq_zero_iff_ae_eq_zero.mpr
    (ae_eq_zero_zernikeDiskMeasure_of_forall_integral_mul_eq_zero (Lp.memLp g) hzero)

/-- **The orthonormal Zernike modes form a complete Hilbert basis of
`Lp 𝕜 2 zernikeDiskMeasure`** for any `[RCLike 𝕜]`. -/
@[expose] def zernikeDiskHilbertBasis (𝕜 : Type*) [RCLike 𝕜] :
    HilbertBasis ValidZernikeIndex 𝕜 (Lp 𝕜 2 zernikeDiskMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_zernikeDiskLp 𝕜)
    (zernikeDisk_span_orthogonal_eq_bot 𝕜)

/-- Coercion of `Polynomial.zernikeDiskHilbertBasis` to the indexed family of `L²` Zernike
modes. -/
@[simp] theorem coe_zernikeDiskHilbertBasis (𝕜 : Type*) [RCLike 𝕜] :
    ⇑(zernikeDiskHilbertBasis 𝕜) =
      fun k : ValidZernikeIndex ↦ zernikeDiskLp 𝕜 k.val.1 k.val.2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_zernikeDiskLp 𝕜)
    (zernikeDisk_span_orthogonal_eq_bot 𝕜)

/-- Almost-everywhere evaluation of the `k`-th Hilbert basis vector
`Polynomial.zernikeDiskHilbertBasis 𝕜 k`. -/
theorem coeFn_zernikeDiskHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (k : ValidZernikeIndex) :
    ⇑(zernikeDiskHilbertBasis 𝕜 k) =ᵐ[zernikeDiskMeasure]
      fun x ↦ (algebraMap ℝ 𝕜) (zernikeDisk k.val.1 k.val.2 x) := by
  simpa only [coe_zernikeDiskHilbertBasis] using coeFn_zernikeDiskLp 𝕜 k.val.1 k.val.2

end CompletenessAndHilbertBasis

section ParsevalAndWitnesses

/-- **Unconditional Zernike `L²` series expansion**: every `f : Lp 𝕜 2 zernikeDiskMeasure`
equals the unconditional `L²` sum
`∑' k, ⟪zernikeDiskHilbertBasis 𝕜 k, f⟫ • zernikeDiskHilbertBasis 𝕜 k`. -/
theorem hasSum_repr_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 zernikeDiskMeasure) :
    HasSum (fun k : ValidZernikeIndex ↦
      inner 𝕜 (zernikeDiskHilbertBasis 𝕜 k) f • zernikeDiskHilbertBasis 𝕜 k) f := by
  simpa only [(zernikeDiskHilbertBasis 𝕜).repr_apply_apply] using
    (zernikeDiskHilbertBasis 𝕜).hasSum_repr f

/-- **Parseval's identity (`HasSum` form)** for the Zernike Hilbert basis over any `[RCLike 𝕜]`.
-/
theorem hasSum_sq_repr_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 zernikeDiskMeasure) :
    HasSum (fun k : ValidZernikeIndex ↦ ‖inner 𝕜 (zernikeDiskHilbertBasis 𝕜 k) f‖ ^ 2)
      (‖f‖ ^ 2) := by
  have hs := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    ((zernikeDiskHilbertBasis 𝕜).repr f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (zernikeDiskHilbertBasis 𝕜).repr.norm_map f,
    (zernikeDiskHilbertBasis 𝕜).repr_apply_apply] using hs

/-- **Parseval's identity** for the Zernike Hilbert basis:
`∑' k : ValidZernikeIndex, ‖⟪zernikeDiskHilbertBasis 𝕜 k, f⟫‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem tsum_sq_repr_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 zernikeDiskMeasure) :
    ∑' k : ValidZernikeIndex,
      ‖inner 𝕜 (zernikeDiskHilbertBasis 𝕜 k) f‖ ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_sq_repr_zernikeDisk 𝕜 f).tsum_eq

/-- **Fourier plane-wave Parseval identity** on the unit disk: for every frequency
`ξ : EuclideanSpace ℝ (Fin 2)`, the squared moduli of the normalized unit-disk Fourier
coefficients of the Zernike modes sum to `1`. -/
theorem tsum_normSq_fourier_zernikeDisk_eq_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∑' k : ValidZernikeIndex, ‖(Real.pi : ℂ)⁻¹ *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk k.val.1 k.val.2 x : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ ^ 2 = 1 := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)
  have hψ_cont : Continuous ψ :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id))).mul continuous_const)
  have hψ_norm : ∀ x, ‖ψ x‖ = 1 := fun x ↦ by
    dsimp [ψ]
    rw [show -2 * (Real.pi : ℂ) * (inner ℝ ξ x : ℂ) * Complex.I =
        (((-2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hψ_mem : MemLp ψ 2 zernikeDiskMeasure :=
    MemLp.of_bound hψ_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦
      (hψ_norm x).le)
  let F : Lp ℂ 2 zernikeDiskMeasure := hψ_mem.toLp ψ
  have hF_norm : ‖F‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) F]
    have hinner : inner ℂ F F = (1 : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : ∫ x, inner ℂ (F x) (F x) ∂zernikeDiskMeasure =
          ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℂ) ∂zernikeDiskMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ_norm x,
          one_pow, Complex.ofReal_one]
      rw [hcongr, integral_const, measureReal_def, zernikeDiskMeasure_univ, ENNReal.toReal_one,
        one_smul]
    rw [hinner, RCLike.one_re]
  have hcoeff : ∀ k : ValidZernikeIndex, inner ℂ (zernikeDiskHilbertBasis ℂ k) F =
      (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk k.val.1 k.val.2 x : ℂ) * ψ x := fun k ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ x, inner ℂ (zernikeDiskHilbertBasis ℂ k x) (F x) ∂zernikeDiskMeasure =
        ∫ x, (zernikeDisk k.val.1 k.val.2 x : ℂ) * ψ x ∂zernikeDiskMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_zernikeDiskHilbertBasis ℂ k, hψ_mem.coeFn_toLp] with x hbk hx
      rw [hbk, hx, RCLike.inner_apply, Complex.coe_algebraMap, Complex.conj_ofReal, mul_comm]
    rw [hcongr, integral_zernikeDiskMeasure_rclike, Complex.coe_algebraMap]
    simp [one_div]
  simpa only [hcoeff, hF_norm] using tsum_sq_repr_zernikeDisk ℂ F

/-- **Concrete Parseval and non-piston vanishing witness**: for the constant unit-disk piston
function `f₁ = zernikeDiskLp ℝ 0 0` (which equals `1` almost everywhere under
`zernikeDiskMeasure`), its piston coefficient is `1`, every non-piston Zernike inner product
vanishes, `‖f₁‖ ^ 2 = 1`, and the Parseval sum equals `1`. -/
example :
    let k₀ : ValidZernikeIndex :=
      ⟨(0, 0), validZernikeIndex_iff 0 0 |>.mpr ⟨by decide, by decide⟩⟩
    let f₁ : Lp ℝ 2 zernikeDiskMeasure := zernikeDiskLp ℝ 0 0
    (∀ᵐ x ∂zernikeDiskMeasure, f₁ x = 1) ∧
      inner ℝ (zernikeDiskHilbertBasis ℝ k₀) f₁ = 1 ∧
      (∀ k : ValidZernikeIndex, k ≠ k₀ →
        inner ℝ (zernikeDiskHilbertBasis ℝ k) f₁ = 0) ∧
      ‖f₁‖ ^ 2 = 1 ∧
      ∑' k : ValidZernikeIndex, ‖inner ℝ (zernikeDiskHilbertBasis ℝ k) f₁‖ ^ 2 = 1 := by
  dsimp only
  set k₀ : ValidZernikeIndex :=
    ⟨(0, 0), validZernikeIndex_iff 0 0 |>.mpr ⟨by decide, by decide⟩⟩
  set f₁ : Lp ℝ 2 zernikeDiskMeasure := zernikeDiskLp ℝ 0 0
  have hf₁_ae : ∀ᵐ x ∂zernikeDiskMeasure, f₁ x = 1 := by
    filter_upwards [coeFn_zernikeDiskLp ℝ 0 0] with x hx
    simpa [f₁, zernikeDisk_zero_zero] using hx
  have horth := orthonormal_iff_ite.mp (orthonormal_zernikeDiskLp ℝ)
  have hk0 : inner ℝ (zernikeDiskHilbertBasis ℝ k₀) f₁ = 1 := by
    simpa [k₀, f₁, coe_zernikeDiskHilbertBasis] using horth k₀ k₀
  have hkne : ∀ k : ValidZernikeIndex, k ≠ k₀ →
      inner ℝ (zernikeDiskHilbertBasis ℝ k) f₁ = 0 :=
    fun k hk ↦ by simpa [k₀, f₁, coe_zernikeDiskHilbertBasis, hk] using horth k k₀
  have hnorm : ‖f₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; simpa [k₀, f₁, coe_zernikeDiskHilbertBasis] using hk0
  exact ⟨hf₁_ae, hk0, hkne, hnorm, by rw [tsum_sq_repr_zernikeDisk ℝ f₁, hnorm]⟩

/-- **Invalid Zernike parity witness**: `(2, 1)` fails `validZernikeIndex` because
`(2 - 1) % 2 = 1 ≠ 0`. -/
theorem not_validZernikeIndex_two_one : ¬ validZernikeIndex 2 1 := by simp [validZernikeIndex_iff]

/-- **Invalid Zernike degree-bound witness**: `(1, 2)` fails `validZernikeIndex` because
`2 ≤ 1` is false. -/
theorem not_validZernikeIndex_one_two : ¬ validZernikeIndex 1 2 := by simp [validZernikeIndex_iff]

end ParsevalAndWitnesses

end Polynomial
end
