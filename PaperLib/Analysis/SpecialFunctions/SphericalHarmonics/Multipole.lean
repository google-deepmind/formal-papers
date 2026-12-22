module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Approximation.LegendreProjection

/-!
# Spherical Coordinates, Semi-Normalized Harmonics, and 3D Laplace Multipole Expansions

Develops 3D spherical coordinates `SphericalHarmonic.sphericalVec` and explicit angle extraction
`SphericalHarmonic.sphericalAngles` on `EuclideanSpace ℝ (Fin 3)`, Greengard–Rokhlin
semi-normalized complex (`SphericalHarmonic.semiNormHarmonic`) and real
(`SphericalHarmonic.realSemiNormHarmonic`) spherical harmonics with their $(2n + 1)$-term Legendre
addition factorizations, single-source and multi-source 3D Laplace multipole series
(`SphericalHarmonic.multipoleMoment`, `SphericalHarmonic.realMultipoleMoment`,
`SphericalHarmonic.multipole_potential_hasSum`), exact $O((a / r)^{p + 1})$ truncation error
bounds (`SphericalHarmonic.multipole_truncation_bound`,
`SphericalHarmonic.realMultipole_truncation_bound`), shifted-center `closedBall` corollaries, and
non-vacuity dipole witnesses.

## Main declarations

* `SphericalHarmonic.sphericalVec`, `SphericalHarmonic.norm_sphericalVec`,
  `SphericalHarmonic.inner_sphericalVec`, `SphericalHarmonic.dist_sq_sphericalVec`,
  `SphericalHarmonic.dist_sphericalVec_eq_sqrt`, `SphericalHarmonic.exists_sphericalVec_eq`,
  `SphericalHarmonic.sphericalAngles`, `SphericalHarmonic.sphericalAngles_spec`.
* `SphericalHarmonic.semiNormHarmonic`, `SphericalHarmonic.star_semiNormHarmonic_neg`,
  `SphericalHarmonic.legendre_sphericalCos_eq_sum_semiNormHarmonic`,
  `SphericalHarmonic.realSemiNormHarmonic`,
  `SphericalHarmonic.legendre_sphericalCos_eq_sum_realSemiNormHarmonic`.
* `SphericalHarmonic.inv_dist_sphericalVec_eq_tsum`,
  `SphericalHarmonic.singleSource_truncation_bound`,
  `SphericalHarmonic.multipoleMoment`, `SphericalHarmonic.realMultipoleMoment`,
  `SphericalHarmonic.multipole_potential_hasSum`,
  `SphericalHarmonic.realMultipole_potential_hasSum`,
  `SphericalHarmonic.multipole_truncation_bound`,
  `SphericalHarmonic.realMultipole_truncation_bound`,
  `SphericalHarmonic.multipole_truncation_bound_closedBall`,
  `SphericalHarmonic.realMultipole_truncation_bound_closedBall`,
  `SphericalHarmonic.multipole_error_bound_eq`.

## References

* V A Kandappan, Vaishnavi Gujjula, Sivaram Ambikasaran, *HODLR3D: Hierarchical matrices for
  $N$-body problems in three dimensions*, arXiv:2307.16303 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped Real Topology InnerProductSpace

namespace SphericalHarmonic

-- ## 3D spherical coordinates on EuclideanSpace ℝ (Fin 3)

/-- 3D vector in `EuclideanSpace ℝ (Fin 3)` with radial distance `r`, azimuth `θ`, and
colatitude `φ`: $(r \sin\phi \cos\theta, r \sin\phi \sin\theta, r \cos\phi)$. -/
@[expose]
def sphericalVec (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarPoint3D r φ θ

lemma sphericalVec_def (r θ φ : ℝ) :
    sphericalVec r θ φ =
      WithLp.toLp 2 ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ] :=
  polarPoint3D_def r φ θ

@[simp, grind =] theorem sphericalVec_apply_zero (r θ φ : ℝ) :
    sphericalVec r θ φ 0 = r * Real.sin φ * Real.cos θ := polarPoint3D_zero r φ θ

@[simp, grind =] theorem sphericalVec_apply_one (r θ φ : ℝ) :
    sphericalVec r θ φ 1 = r * Real.sin φ * Real.sin θ := polarPoint3D_one r φ θ

@[simp, grind =] theorem sphericalVec_apply_two (r θ φ : ℝ) :
    sphericalVec r θ φ 2 = r * Real.cos φ := polarPoint3D_two r φ θ

@[simp, grind =] theorem sphericalVec_zero_left (θ φ : ℝ) : sphericalVec 0 θ φ = 0 := by
  ext i; fin_cases i <;> simp

/-- Scaling of `SphericalHarmonic.sphericalVec` multiplies the radial coordinate. -/
theorem smul_sphericalVec (c r θ φ : ℝ) : c • sphericalVec r θ φ = sphericalVec (c * r) θ φ := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Euclidean norm of `SphericalHarmonic.sphericalVec r θ φ` equals `|r|`. -/
@[simp, grind =] theorem norm_sphericalVec (r θ φ : ℝ) : ‖sphericalVec r θ φ‖ = |r| := by
  have hsq : ‖sphericalVec r θ φ‖ ^ 2 = |r| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [sphericalVec_apply_zero, sphericalVec_apply_one, sphericalVec_apply_two, sq_abs]
    linear_combination (r * Real.sin φ) ^ 2 * Real.cos_sq_add_sin_sq θ +
      r ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (abs_nonneg r)]

/-- Euclidean norm of `SphericalHarmonic.sphericalVec r θ φ` equals `r` when `0 ≤ r`. -/
theorem norm_sphericalVec_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖sphericalVec r θ φ‖ = r := by
  rw [norm_sphericalVec, abs_of_nonneg hr]

/-- Euclidean inner product of two spherical vectors via `SphericalHarmonic.sphericalCos`. -/
theorem inner_sphericalVec (r θ φ ρ α β : ℝ) :
    ⟪sphericalVec r θ φ, sphericalVec ρ α β⟫_ℝ = r * ρ * sphericalCos θ φ α β := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, sphericalVec_apply_zero, sphericalVec_apply_one,
    sphericalVec_apply_two, sphericalCos_def, Real.cos_sub]
  ring

/-- Squared Euclidean distance between two spherical vectors. -/
theorem dist_sq_sphericalVec (r θ φ ρ α β : ℝ) :
    ‖sphericalVec r θ φ - sphericalVec ρ α β‖ ^ 2 =
      r ^ 2 - 2 * r * ρ * sphericalCos θ φ α β + ρ ^ 2 := by
  rw [norm_sub_sq_real, norm_sphericalVec, norm_sphericalVec, sq_abs, sq_abs, inner_sphericalVec]
  ring

/-- Euclidean distance between two spherical vectors factored out by `r > 0`. -/
theorem dist_sphericalVec_eq_sqrt {r : ℝ} (hr : 0 < r) (θ φ ρ α β : ℝ) :
    ‖sphericalVec r θ φ - sphericalVec ρ α β‖ =
      r * Real.sqrt (1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2) := by
  have hrad : 0 ≤ 1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2 := by
    have hsq : 0 ≤ r ^ 2 * (1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2) := by
      rw [show r ^ 2 * (1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2) =
          r ^ 2 - 2 * r * ρ * sphericalCos θ φ α β + ρ ^ 2 by field_simp [hr.ne'],
        ← dist_sq_sphericalVec]
      positivity
    exact nonneg_of_mul_nonneg_right hsq (sq_pos_of_pos hr)
  have hsq : ‖sphericalVec r θ φ - sphericalVec ρ α β‖ ^ 2 =
      (r * Real.sqrt (1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2)) ^ 2 := by
    rw [dist_sq_sphericalVec, mul_pow, Real.sq_sqrt hrad]
    field_simp [hr.ne']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_sq (mul_nonneg hr.le (Real.sqrt_nonneg _))]

private lemma dist_sphericalVec_pos {r ρ : ℝ} (habs : |ρ| < r) (θ φ α β : ℝ) :
    0 < ‖sphericalVec r θ φ - sphericalVec ρ α β‖ := by
  have hr : 0 < r := (abs_nonneg ρ).trans_lt habs
  have h1 : r - |ρ| ≤ |‖sphericalVec r θ φ‖ - ‖sphericalVec ρ α β‖| := by
    rw [norm_sphericalVec, norm_sphericalVec, abs_of_pos hr]
    exact le_abs_self _
  exact lt_of_lt_of_le (sub_pos.mpr habs) (h1.trans (abs_norm_sub_norm_le _ _))

/-- Every vector `x : EuclideanSpace ℝ (Fin 3)` admits spherical coordinates `(‖x‖, θ, φ)` with
colatitude `φ ∈ [0, π]`. -/
theorem exists_sphericalVec_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ θ : ℝ, ∃ φ ∈ Set.Icc (0 : ℝ) π, x = sphericalVec ‖x‖ θ φ := by
  by_cases hx : x = 0
  · subst hx; refine ⟨0, 0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩; simp
  · let ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
    obtain ⟨φ, hφ, θ, _, hω⟩ := exists_colatSpherePoint_eq ω
    refine ⟨θ, φ, hφ, ?_⟩
    rw [sphericalVec, polarPoint3D_eq_smul_colatSpherePoint, hω]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm

/-- Canonical spherical angles `(θ, φ)` for `x : EuclideanSpace ℝ (Fin 3)` with `φ ∈ [0, π]`
and `sphericalVec ‖x‖ θ φ = x`. -/
@[expose]
def sphericalAngles (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  let h := exists_sphericalVec_eq x
  (h.choose, h.choose_spec.choose)

/-- Specification of `SphericalHarmonic.sphericalAngles`: `(sphericalAngles x).2 ∈ [0, π]` and
`sphericalVec ‖x‖ (sphericalAngles x).1 (sphericalAngles x).2 = x`. -/
theorem sphericalAngles_spec (x : EuclideanSpace ℝ (Fin 3)) :
    (sphericalAngles x).2 ∈ Set.Icc (0 : ℝ) π ∧
      sphericalVec ‖x‖ (sphericalAngles x).1 (sphericalAngles x).2 = x := by
  have h := exists_sphericalVec_eq x
  exact ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.symm⟩

/-- The colatitude `(sphericalAngles x).2` always lies in `[0, π]`. -/
theorem sphericalAngles_snd_mem_Icc (x : EuclideanSpace ℝ (Fin 3)) :
    (sphericalAngles x).2 ∈ Set.Icc (0 : ℝ) π :=
  (sphericalAngles_spec x).1

/-- Reconstruction of `x : EuclideanSpace ℝ (Fin 3)` from `SphericalHarmonic.sphericalAngles`. -/
@[simp, grind =] theorem sphericalVec_sphericalAngles (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalVec ‖x‖ (sphericalAngles x).1 (sphericalAngles x).2 = x :=
  (sphericalAngles_spec x).2

-- ## Semi-normalized (Greengard–Rokhlin) complex and real spherical harmonics

/-- Semi-normalized (Greengard–Rokhlin) complex spherical harmonic
$\widehat{Y}_n^m(\theta, \phi) = \sqrt{\frac{4\pi}{2n + 1}} \tilde{Y}_n^m(\theta, \phi)$. -/
@[expose]
def semiNormHarmonic (n : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  ((Real.sqrt (4 * π / (2 * (n : ℝ) + 1)) : ℝ) : ℂ) * sphericalHarmonicUnsigned n m θ φ

lemma semiNormHarmonic_def (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    semiNormHarmonic n m θ φ =
      ((Real.sqrt (4 * π / (2 * (n : ℝ) + 1)) : ℝ) : ℂ) * sphericalHarmonicUnsigned n m θ φ :=
  rfl

@[simp, grind =] theorem semiNormHarmonic_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (θ φ : ℝ) : semiNormHarmonic n m θ φ = 0 := by
  simp [semiNormHarmonic_def, hm]

@[simp, grind =] theorem semiNormHarmonic_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (θ φ : ℝ) : semiNormHarmonic n m θ φ = 0 := by
  simp [semiNormHarmonic_def, hm]

@[simp, grind =] theorem semiNormHarmonic_zero_right (n : ℕ) (θ φ : ℝ) :
    semiNormHarmonic n 0 θ φ = (((Polynomial.legendre n).eval (Real.cos φ) : ℝ) : ℂ) := by
  rw [semiNormHarmonic_def, sphericalHarmonicUnsigned_def]
  simp only [normFactor_zero_right, Real.assocLegendreUnsigned_zero_right, Int.cast_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * π / (2 * (n : ℝ) + 1))]
  have h1 : (4 * π / (2 * (n : ℝ) + 1)) * ((2 * (n : ℝ) + 1) / (4 * π)) = 1 := by
    field_simp [(by positivity : (2 * (n : ℝ) + 1) ≠ 0), Real.pi_ne_zero]
  rw [h1, Real.sqrt_one, one_mul]

/-- Exact self-conjugacy of `SphericalHarmonic.semiNormHarmonic`:
$\overline{\widehat{Y}_n^{-m}(\theta, \phi)} = \widehat{Y}_n^m(\theta, \phi)$. -/
theorem star_semiNormHarmonic_neg (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    star (semiNormHarmonic n (-m) θ φ) = semiNormHarmonic n m θ φ := by
  rw [semiNormHarmonic_def, semiNormHarmonic_def, star_mul', Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, star_sphericalHarmonicUnsigned_neg, mul_comm]

/-- Negative-order conjugation of `SphericalHarmonic.semiNormHarmonic`:
$\widehat{Y}_n^{-m}(\theta, \phi) = \overline{\widehat{Y}_n^m(\theta, \phi)}$. -/
theorem semiNormHarmonic_neg (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    semiNormHarmonic n (-m) θ φ = star (semiNormHarmonic n m θ φ) := by
  have h := congr_arg star (star_semiNormHarmonic_neg n m θ φ)
  rwa [star_star] at h

/-- Cancellation of Condon–Shortley phases in
$Y_n^m(\theta, \phi) \overline{Y_n^m(\alpha, \beta)}$. -/
theorem sphericalHarmonic_mul_star_eq_unsigned (n : ℕ) (m : ℤ) (θ φ α β : ℝ) :
    sphericalHarmonic n m θ φ * star (sphericalHarmonic n m α β) =
      sphericalHarmonicUnsigned n m θ φ * sphericalHarmonicUnsigned n (-m) α β := by
  rcases le_or_gt 0 m with hm | hm
  · rw [sphericalHarmonic_eq_neg_one_pow_mul_unsigned n hm,
      sphericalHarmonic_eq_neg_one_pow_mul_unsigned n hm, star_mul', star_pow, star_neg, star_one,
      ← star_sphericalHarmonicUnsigned_neg n (-m) α β, neg_neg]
    have hsign : (-1 : ℂ) ^ m.toNat * (-1 : ℂ) ^ m.toNat = 1 := by rw [← mul_pow]; norm_num
    linear_combination (sphericalHarmonicUnsigned n m θ φ *
      star (sphericalHarmonicUnsigned n m α β)) * hsign
  · rw [sphericalHarmonic_eq_unsigned_of_nonpos n hm.le,
      sphericalHarmonic_eq_unsigned_of_nonpos n hm.le,
      ← star_sphericalHarmonicUnsigned_neg n (-m) α β, neg_neg]

/-- Addition theorem in semi-normalized Greengard–Rokhlin harmonics for
$\phi, \beta \in [0, \pi]$:
$P_n(\cos\gamma) = \sum_{m=-n}^n \widehat{Y}_n^m(\theta, \phi) \widehat{Y}_n^{-m}(\alpha, \beta)$.
-/
theorem legendre_sphericalCos_eq_sum_semiNormHarmonic (n : ℕ) (θ α : ℝ)
    {φ β : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) π) (hβ : β ∈ Set.Icc (0 : ℝ) π) :
    (((Polynomial.legendre n).eval (sphericalCos θ φ α β) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        semiNormHarmonic n m θ φ * semiNormHarmonic n (-m) α β := by
  rw [legendre_sphericalCos n θ α hφ hβ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [semiNormHarmonic_def, semiNormHarmonic_def, sphericalHarmonic_mul_star_eq_unsigned]
  have hsq : ((Real.sqrt (4 * π / (2 * (n : ℝ) + 1)) : ℝ) : ℂ) *
      ((Real.sqrt (4 * π / (2 * (n : ℝ) + 1)) : ℝ) : ℂ) =
      ((4 * π / (2 * (n : ℝ) + 1) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 4 * π / (2 * (n : ℝ) + 1))
  linear_combination (sphericalHarmonicUnsigned n m θ φ *
    sphericalHarmonicUnsigned n (-m) α β) * hsq.symm

/-- Unit-sphere sum of squared moduli of `SphericalHarmonic.semiNormHarmonic`:
$\sum_{m=-n}^n \|\widehat{Y}_n^m(\theta, \phi)\|^2 = 1$ for $\phi \in [0, \pi]$. -/
theorem sum_norm_sq_semiNormHarmonic (n : ℕ) (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) π) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, ‖semiNormHarmonic n m θ φ‖ ^ 2 = 1 := by
  have h := legendre_sphericalCos_eq_sum_semiNormHarmonic n θ θ hφ hφ
  simp only [sphericalCos_self, Polynomial.legendre_eval_one, Complex.ofReal_one] at h
  have hre := congr_arg Complex.re h.symm
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [semiNormHarmonic_neg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Uniform bound $\|\widehat{Y}_n^m(\theta, \phi)\| \le 1$ for $\phi \in [0, \pi]$. -/
theorem norm_semiNormHarmonic_le_one (n : ℕ) (m : ℤ) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) π) : ‖semiNormHarmonic n m θ φ‖ ≤ 1 := by
  by_cases hm : m ∈ Finset.Icc (-(n : ℤ)) n
  · have hsq : ‖semiNormHarmonic n m θ φ‖ ^ 2 ≤ 1 ^ 2 := by
      have hle := Finset.single_le_sum (f := fun k ↦ ‖semiNormHarmonic n k θ φ‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hm
      rw [sum_norm_sq_semiNormHarmonic n θ hφ] at hle
      simpa using hle
    exact le_of_sq_le_sq hsq zero_le_one
  · rw [Finset.mem_Icc] at hm
    rcases lt_or_ge m (-(n : ℤ)) with hlt | hge
    · simp [semiNormHarmonic_eq_zero_of_lt hlt]
    · simp [semiNormHarmonic_eq_zero_of_gt (show (n : ℤ) < m by omega)]

/-- Real semi-normalized spherical harmonic $R_n^m(\theta, \phi)$ giving a real $(2n + 1)$-term
factorization of $P_n(\cos\gamma)$:
$\mathrm{Re}\,\widehat{Y}_n^0$ for $m = 0$, $\sqrt{2}\,\mathrm{Re}\,\widehat{Y}_n^m$ for
$m \ge 1$, and $\sqrt{2}\,\mathrm{Im}\,\widehat{Y}_n^{-m}$ for $m < 0$. -/
@[expose]
def realSemiNormHarmonic (n : ℕ) (m : ℤ) (θ φ : ℝ) : ℝ :=
  if m < 0 then Real.sqrt 2 * (semiNormHarmonic n (-m) θ φ).im
  else if m = 0 then (semiNormHarmonic n 0 θ φ).re
  else Real.sqrt 2 * (semiNormHarmonic n m θ φ).re

lemma realSemiNormHarmonic_def (n : ℕ) (m : ℤ) (θ φ : ℝ) :
    realSemiNormHarmonic n m θ φ =
      if m < 0 then Real.sqrt 2 * (semiNormHarmonic n (-m) θ φ).im
      else if m = 0 then (semiNormHarmonic n 0 θ φ).re
      else Real.sqrt 2 * (semiNormHarmonic n m θ φ).re := rfl

theorem realSemiNormHarmonic_of_neg (n : ℕ) {m : ℤ} (hm : m < 0) (θ φ : ℝ) :
    realSemiNormHarmonic n m θ φ = Real.sqrt 2 * (semiNormHarmonic n (-m) θ φ).im := by
  simp [realSemiNormHarmonic_def, hm]

theorem realSemiNormHarmonic_of_pos (n : ℕ) {m : ℤ} (hm : 0 < m) (θ φ : ℝ) :
    realSemiNormHarmonic n m θ φ = Real.sqrt 2 * (semiNormHarmonic n m θ φ).re := by
  simp [realSemiNormHarmonic_def, not_lt.mpr hm.le, hm.ne']

@[simp, grind =] theorem realSemiNormHarmonic_zero_right (n : ℕ) (θ φ : ℝ) :
    realSemiNormHarmonic n 0 θ φ = (Polynomial.legendre n).eval (Real.cos φ) := by
  simp [realSemiNormHarmonic_def]

@[simp, grind =] theorem realSemiNormHarmonic_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (θ φ : ℝ) : realSemiNormHarmonic n m θ φ = 0 := by
  rw [realSemiNormHarmonic_of_neg n (by omega), semiNormHarmonic_eq_zero_of_gt (by omega)]
  simp

@[simp, grind =] theorem realSemiNormHarmonic_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (θ φ : ℝ) : realSemiNormHarmonic n m θ φ = 0 := by
  rw [realSemiNormHarmonic_of_pos n (by omega), semiNormHarmonic_eq_zero_of_gt hm]
  simp

private lemma sum_Icc_neg_self_eq (n : ℕ) (f : ℤ → ℝ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, f m =
      f 0 + ∑ k ∈ Finset.Icc (1 : ℤ) n, (f k + f (-k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hhi : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hlo : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hhi, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      ih, hlo, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring

/-- Real spherical harmonic addition theorem for $\phi, \beta \in [0, \pi]$:
$P_n(\cos\gamma) = \sum_{m=-n}^n R_n^m(\theta, \phi) R_n^m(\alpha, \beta)$. -/
theorem legendre_sphericalCos_eq_sum_realSemiNormHarmonic (n : ℕ) (θ α : ℝ)
    {φ β : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) π) (hβ : β ∈ Set.Icc (0 : ℝ) π) :
    (Polynomial.legendre n).eval (sphericalCos θ φ α β) =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        realSemiNormHarmonic n m θ φ * realSemiNormHarmonic n m α β := by
  have hC := congr_arg Complex.re (legendre_sphericalCos_eq_sum_semiNormHarmonic n θ α hφ hβ)
  simp only [Complex.ofReal_re, Complex.re_sum] at hC
  rw [hC, sum_Icc_neg_self_eq, sum_Icc_neg_self_eq]
  congr 1
  · simp [semiNormHarmonic_zero_right, realSemiNormHarmonic_zero_right]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [realSemiNormHarmonic_of_pos n hk0, realSemiNormHarmonic_of_pos n hk0,
      realSemiNormHarmonic_of_neg n (by omega), realSemiNormHarmonic_of_neg n (by omega), neg_neg,
      semiNormHarmonic_neg n k α β, semiNormHarmonic_neg n k θ φ]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination -((semiNormHarmonic n k θ φ).re * (semiNormHarmonic n k α β).re +
      (semiNormHarmonic n k θ φ).im * (semiNormHarmonic n k α β).im) *
      (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Unit-sphere sum of squares of `SphericalHarmonic.realSemiNormHarmonic`:
$\sum_{m=-n}^n R_n^m(\theta, \phi)^2 = 1$ for $\phi \in [0, \pi]$. -/
theorem sum_sq_realSemiNormHarmonic (n : ℕ) (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) π) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, realSemiNormHarmonic n m θ φ ^ 2 = 1 := by
  have h := legendre_sphericalCos_eq_sum_realSemiNormHarmonic n θ θ hφ hφ
  simp only [sphericalCos_self, Polynomial.legendre_eval_one] at h
  simp_rw [sq]; exact h.symm

/-- Uniform bound $|R_n^m(\theta, \phi)| \le 1$ for $\phi \in [0, \pi]$. -/
theorem abs_realSemiNormHarmonic_le_one (n : ℕ) (m : ℤ) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) π) : |realSemiNormHarmonic n m θ φ| ≤ 1 := by
  by_cases hm : m ∈ Finset.Icc (-(n : ℤ)) n
  · have hsq : |realSemiNormHarmonic n m θ φ| ^ 2 ≤ 1 ^ 2 := by
      rw [sq_abs]
      have hle := Finset.single_le_sum (f := fun k ↦ realSemiNormHarmonic n k θ φ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hm
      rw [sum_sq_realSemiNormHarmonic n θ hφ] at hle
      simpa using hle
    exact le_of_sq_le_sq hsq zero_le_one
  · rw [Finset.mem_Icc] at hm
    rcases lt_or_ge m (-(n : ℤ)) with hlt | hge
    · simp [realSemiNormHarmonic_eq_zero_of_lt hlt]
    · simp [realSemiNormHarmonic_eq_zero_of_gt (show (n : ℤ) < m by omega)]

-- ## 3D Laplace multipole expansion and truncation error bounds

/-- Summability of the single-source Legendre multipole series for $0 \le \rho < r$. -/
theorem summable_inv_dist_sphericalVec {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r) (θ φ α β : ℝ) :
    Summable fun n : ℕ ↦
      (ρ ^ n / r ^ (n + 1)) * (Polynomial.legendre n).eval (sphericalCos θ φ α β) := by
  have hr : 0 < r := hρ0.trans_lt hρr
  have hu : |ρ / r| < 1 := by
    rw [abs_of_nonneg (div_nonneg hρ0 hr.le), div_lt_one hr]; exact hρr
  refine ((Polynomial.summable_pow_mul_legendre hu (sphericalCos_mem_Icc θ φ α β)).mul_left r⁻¹
    ).congr fun n ↦ ?_
  rw [div_pow, pow_succ]; ring

/-- Single-source 3D Laplace potential expansion in Legendre polynomials:
`HasSum` version for $0 \le \rho < r$. -/
theorem hasSum_inv_dist_sphericalVec {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r) (θ φ α β : ℝ) :
    HasSum (fun n : ℕ ↦
        (ρ ^ n / r ^ (n + 1)) * (Polynomial.legendre n).eval (sphericalCos θ φ α β))
      ‖sphericalVec r θ φ - sphericalVec ρ α β‖⁻¹ := by
  have hr : 0 < r := hρ0.trans_lt hρr
  have hu : |ρ / r| < 1 := by
    rw [abs_of_nonneg (div_nonneg hρ0 hr.le), div_lt_one hr]; exact hρr
  have hgen := Polynomial.tsum_pow_mul_legendre hu (sphericalCos_mem_Icc θ φ α β)
  have hsum : HasSum (fun n : ℕ ↦
        (ρ ^ n / r ^ (n + 1)) * (Polynomial.legendre n).eval (sphericalCos θ φ α β))
      (r⁻¹ * (Real.sqrt (1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2))⁻¹) := by
    rw [← hgen]
    exact ((Polynomial.summable_pow_mul_legendre hu (sphericalCos_mem_Icc θ φ α β)
      ).hasSum.mul_left r⁻¹).congr_fun fun n ↦ by rw [div_pow, pow_succ]; ring
  rwa [show r⁻¹ * (Real.sqrt (1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2))⁻¹ =
      (r * Real.sqrt (1 - 2 * (ρ / r) * sphericalCos θ φ α β + (ρ / r) ^ 2))⁻¹ by
        rw [mul_inv],
    ← dist_sphericalVec_eq_sqrt hr] at hsum

/-- Single-source 3D Laplace potential expansion as an infinite series for $0 \le \rho < r$. -/
theorem inv_dist_sphericalVec_eq_tsum {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r) (θ φ α β : ℝ) :
    ‖sphericalVec r θ φ - sphericalVec ρ α β‖⁻¹ =
      ∑' n : ℕ, (ρ ^ n / r ^ (n + 1)) * (Polynomial.legendre n).eval (sphericalCos θ φ α β) :=
  (hasSum_inv_dist_sphericalVec hρ0 hρr θ φ α β).tsum_eq.symm

/-- Single-source degree-$p$ Legendre truncation error bound for $0 \le \rho \le a < r$. -/
theorem singleSource_truncation_bound {r a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ a) (har : a < r)
    (θ φ α β : ℝ) (p : ℕ) :
    |‖sphericalVec r θ φ - sphericalVec ρ α β‖⁻¹ -
        ∑ n ∈ Finset.range (p + 1),
          (ρ ^ n / r ^ (n + 1)) * (Polynomial.legendre n).eval (sphericalCos θ φ α β)| ≤
      (1 / (r - a)) * (a / r) ^ (p + 1) := by
  have ha0 : 0 ≤ a := hρ0.trans hρa
  have hρr : ρ < r := hρa.trans_lt har
  have hr : 0 < r := ha0.trans_lt har
  let g : ℕ → ℝ := fun n ↦
    (ρ ^ n / r ^ (n + 1)) * (Polynomial.legendre n).eval (sphericalCos θ φ α β)
  have hsum := hasSum_inv_dist_sphericalVec hρ0 hρr θ φ α β
  have hsplit := (summable_inv_dist_sphericalVec hρ0 hρr θ φ α β).sum_add_tsum_nat_add (p + 1)
  rw [hsum.tsum_eq] at hsplit
  have hdiff : ‖sphericalVec r θ φ - sphericalVec ρ α β‖⁻¹ - ∑ n ∈ Finset.range (p + 1), g n =
      ∑' k : ℕ, g (k + (p + 1)) := by linarith
  let u : ℕ → ℝ := fun k ↦ (ρ / r) ^ (p + 1) * r⁻¹ * (ρ / r) ^ k
  have hu_lt : ρ / r < 1 := (div_lt_one hr).mpr hρr
  have hu_nn : 0 ≤ ρ / r := div_nonneg hρ0 hr.le
  have hu_sum : Summable u := (summable_geometric_of_lt_one hu_nn hu_lt).mul_left _
  have hbd : ∀ k : ℕ, ‖g (k + (p + 1))‖ ≤ u k := fun k ↦ by
    dsimp only [g, u]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg hρ0 _) (pow_nonneg hr.le _))]
    have hP : |(Polynomial.legendre (k + (p + 1))).eval (sphericalCos θ φ α β)| ≤ 1 :=
      Polynomial.abs_legendre_eval_le_one (k + (p + 1)) (sphericalCos_mem_Icc θ φ α β)
    have hrew : ρ ^ (k + (p + 1)) / r ^ (k + (p + 1) + 1) =
        (ρ / r) ^ (p + 1) * r⁻¹ * (ρ / r) ^ k := by
      rw [pow_add, pow_add, pow_add, pow_one, div_pow, div_pow]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (mul_one _)
  have hg_norm_sum : Summable fun k : ℕ ↦ ‖g (k + (p + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hu_sum
  have htsum_le : |∑' k : ℕ, g (k + (p + 1))| ≤ ∑' k : ℕ, u k := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hg_norm_sum).trans (hg_norm_sum.tsum_le_tsum hbd hu_sum)
  have hu_eq : ∑' k : ℕ, u k = (1 / (r - ρ)) * (ρ / r) ^ (p + 1) := by
    dsimp only [u]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hu_nn hu_lt]
    have hrρ : r - ρ ≠ 0 := sub_ne_zero.mpr hρr.ne'
    field_simp [hr.ne', hrρ]
  have hmono : (1 / (r - ρ)) * (ρ / r) ^ (p + 1) ≤ (1 / (r - a)) * (a / r) ^ (p + 1) :=
    mul_le_mul (one_div_le_one_div_of_le (sub_pos.mpr har) (by linarith))
      (pow_le_pow_left₀ hu_nn (div_le_div_of_nonneg_right hρa hr.le) (p + 1))
      (by positivity) (by positivity)
  rw [hdiff]
  exact htsum_le.trans (hu_eq.le.trans hmono)

/-- Complex multipole moment
$M_n^m = \sum_{i \in s} q_i \rho_i^n \widehat{Y}_n^{-m}(\alpha_i, \beta_i)$
associated with charges $q_i$ at spherical coordinates $(\rho_i, \alpha_i, \beta_i)$. -/
@[expose]
def multipoleMoment {ι : Type*} (s : Finset ι) (q : ι → ℝ) (ρ α β : ι → ℝ)
    (n : ℕ) (m : ℤ) : ℂ :=
  ∑ i ∈ s, (q i : ℂ) * ((ρ i ^ n : ℝ) : ℂ) * semiNormHarmonic n (-m) (α i) (β i)

lemma multipoleMoment_def {ι : Type*} (s : Finset ι) (q : ι → ℝ) (ρ α β : ι → ℝ)
    (n : ℕ) (m : ℤ) :
    multipoleMoment s q ρ α β n m =
      ∑ i ∈ s, (q i : ℂ) * ((ρ i ^ n : ℝ) : ℂ) * semiNormHarmonic n (-m) (α i) (β i) := rfl

@[simp, grind =] theorem multipoleMoment_empty {ι : Type*} (q : ι → ℝ) (ρ α β : ι → ℝ)
    (n : ℕ) (m : ℤ) : multipoleMoment ∅ q ρ α β n m = 0 := rfl

/-- Conjugation symmetry of complex multipole moments: $\overline{M_n^{-m}} = M_n^m$. -/
theorem star_multipoleMoment_neg {ι : Type*} (s : Finset ι) (q : ι → ℝ) (ρ α β : ι → ℝ)
    (n : ℕ) (m : ℤ) : star (multipoleMoment s q ρ α β n (-m)) = multipoleMoment s q ρ α β n m := by
  rw [multipoleMoment_def, multipoleMoment_def, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, neg_neg,
    ← Complex.star_def, ← semiNormHarmonic_neg]

/-- Real multipole moment
$M_{n, \mathbb{R}}^m = \sum_{i \in s} q_i \rho_i^n R_n^m(\alpha_i, \beta_i)$. -/
@[expose]
def realMultipoleMoment {ι : Type*} (s : Finset ι) (q : ι → ℝ) (ρ α β : ι → ℝ)
    (n : ℕ) (m : ℤ) : ℝ :=
  ∑ i ∈ s, q i * (ρ i ^ n) * realSemiNormHarmonic n m (α i) (β i)

lemma realMultipoleMoment_def {ι : Type*} (s : Finset ι) (q : ι → ℝ) (ρ α β : ι → ℝ)
    (n : ℕ) (m : ℤ) :
    realMultipoleMoment s q ρ α β n m =
      ∑ i ∈ s, q i * (ρ i ^ n) * realSemiNormHarmonic n m (α i) (β i) := rfl

@[simp, grind =] theorem realMultipoleMoment_empty {ι : Type*} (q : ι → ℝ) (ρ α β : ι → ℝ)
    (n : ℕ) (m : ℤ) : realMultipoleMoment ∅ q ρ α β n m = 0 := rfl

private lemma sum_multipoleMoment_mul_semiNormHarmonic {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (ρ α β : ι → ℝ) (r θ φ : ℝ) {n : ℕ} (hφ : φ ∈ Set.Icc (0 : ℝ) π)
    (hβ : ∀ i ∈ s, β i ∈ Set.Icc (0 : ℝ) π) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (multipoleMoment s q ρ α β n m / (r ^ (n + 1) : ℂ)) * semiNormHarmonic n m θ φ =
      ((∑ i ∈ s, q i * (ρ i ^ n / r ^ (n + 1)) *
        (Polynomial.legendre n).eval (sphericalCos θ φ (α i) (β i)) : ℝ) : ℂ) := by
  simp only [multipoleMoment_def, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [legendre_sphericalCos_eq_sum_semiNormHarmonic n θ (α i) hφ (hβ i hi), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma sum_realMultipoleMoment_mul_realSemiNormHarmonic {ι : Type*} (s : Finset ι)
    (q : ι → ℝ) (ρ α β : ι → ℝ) (r θ φ : ℝ) {n : ℕ} (hφ : φ ∈ Set.Icc (0 : ℝ) π)
    (hβ : ∀ i ∈ s, β i ∈ Set.Icc (0 : ℝ) π) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (realMultipoleMoment s q ρ α β n m / r ^ (n + 1)) * realSemiNormHarmonic n m θ φ =
      ∑ i ∈ s, q i * (ρ i ^ n / r ^ (n + 1)) *
        (Polynomial.legendre n).eval (sphericalCos θ φ (α i) (β i)) := by
  simp only [realMultipoleMoment_def, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [legendre_sphericalCos_eq_sum_realSemiNormHarmonic n θ (α i) hφ (hβ i hi), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Multi-source complex 3D Laplace multipole expansion in spherical coordinates for
$0 \le \rho_i < r$ and $\phi, \beta_i \in [0, \pi]$. -/
theorem multipole_potential_hasSum_spherical {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (ρ α β : ι → ℝ) (r θ φ : ℝ) (hφ : φ ∈ Set.Icc (0 : ℝ) π)
    (hρ0 : ∀ i ∈ s, 0 ≤ ρ i) (hρr : ∀ i ∈ s, ρ i < r)
    (hβ : ∀ i ∈ s, β i ∈ Set.Icc (0 : ℝ) π) :
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (multipoleMoment s q ρ α β n m / (r ^ (n + 1) : ℂ)) * semiNormHarmonic n m θ φ)
      (∑ i ∈ s, (q i : ℂ) *
        (‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹ : ℂ)) := by
  have hterm : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (multipoleMoment s q ρ α β n m / (r ^ (n + 1) : ℂ)) * semiNormHarmonic n m θ φ) =
      fun n ↦ ∑ i ∈ s, ((q i * (ρ i ^ n / r ^ (n + 1)) *
        (Polynomial.legendre n).eval (sphericalCos θ φ (α i) (β i)) : ℝ) : ℂ) := by
    ext n; rw [sum_multipoleMoment_mul_semiNormHarmonic s q ρ α β r θ φ hφ hβ]; push_cast; rfl
  rw [hterm]
  have hsum_i : ∀ i ∈ s, HasSum (fun n : ℕ ↦
        ((q i * (ρ i ^ n / r ^ (n + 1)) *
          (Polynomial.legendre n).eval (sphericalCos θ φ (α i) (β i)) : ℝ) : ℂ))
      ((q i : ℂ) * (‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹ : ℂ)) := fun i hi ↦ by
    have hR := (hasSum_inv_dist_sphericalVec (hρ0 i hi) (hρr i hi) θ φ (α i) (β i)).mul_left (q i)
    simpa [mul_assoc, Complex.ofReal_mul] using Complex.ofRealCLM.hasSum hR
  exact hasSum_sum hsum_i

/-- Multi-source real 3D Laplace multipole expansion in spherical coordinates for
$0 \le \rho_i < r$ and $\phi, \beta_i \in [0, \pi]$. -/
theorem realMultipole_potential_hasSum_spherical {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (ρ α β : ι → ℝ) (r θ φ : ℝ) (hφ : φ ∈ Set.Icc (0 : ℝ) π)
    (hρ0 : ∀ i ∈ s, 0 ≤ ρ i) (hρr : ∀ i ∈ s, ρ i < r)
    (hβ : ∀ i ∈ s, β i ∈ Set.Icc (0 : ℝ) π) :
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (realMultipoleMoment s q ρ α β n m / r ^ (n + 1)) * realSemiNormHarmonic n m θ φ)
      (∑ i ∈ s, q i * ‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹) := by
  have hterm : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (realMultipoleMoment s q ρ α β n m / r ^ (n + 1)) * realSemiNormHarmonic n m θ φ) =
      fun n ↦ ∑ i ∈ s, q i * (ρ i ^ n / r ^ (n + 1)) *
        (Polynomial.legendre n).eval (sphericalCos θ φ (α i) (β i)) := by
    ext n; exact sum_realMultipoleMoment_mul_realSemiNormHarmonic s q ρ α β r θ φ hφ hβ
  rw [hterm]
  exact hasSum_sum fun i hi ↦ by
    simpa [mul_assoc] using
      (hasSum_inv_dist_sphericalVec (hρ0 i hi) (hρr i hi) θ φ (α i) (β i)).mul_left (q i)

/-- Multi-source complex 3D Laplace multipole expansion for `z : ι → EuclideanSpace ℝ (Fin 3)`
inside the open ball of radius `‖P‖` (automatically forcing `0 < ‖P‖` when `s.Nonempty`). -/
theorem multipole_potential_hasSum {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 3)) (P : EuclideanSpace ℝ (Fin 3))
    (hz : ∀ i ∈ s, ‖z i‖ < ‖P‖) :
    let angP := sphericalAngles P
    let angZ := fun i ↦ sphericalAngles (z i)
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (multipoleMoment s q (fun i ↦ ‖z i‖) (fun i ↦ (angZ i).1)
          (fun i ↦ (angZ i).2) n m / (‖P‖ ^ (n + 1) : ℂ)) *
          semiNormHarmonic n m angP.1 angP.2)
      (∑ i ∈ s, (q i : ℂ) * (‖P - z i‖⁻¹ : ℂ)) := by
  intro angP angZ
  have hmain := multipole_potential_hasSum_spherical s q (fun i ↦ ‖z i‖)
    (fun i ↦ (angZ i).1) (fun i ↦ (angZ i).2) ‖P‖ angP.1 angP.2
    (sphericalAngles_snd_mem_Icc P) (fun i _ ↦ norm_nonneg (z i)) hz
    (fun i _ ↦ sphericalAngles_snd_mem_Icc (z i))
  simpa [angP, angZ, sphericalVec_sphericalAngles] using hmain

/-- Multi-source real 3D Laplace multipole expansion for `z : ι → EuclideanSpace ℝ (Fin 3)`
inside the open ball of radius `‖P‖` (automatically forcing `0 < ‖P‖` when `s.Nonempty`). -/
theorem realMultipole_potential_hasSum {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 3)) (P : EuclideanSpace ℝ (Fin 3))
    (hz : ∀ i ∈ s, ‖z i‖ < ‖P‖) :
    let angP := sphericalAngles P
    let angZ := fun i ↦ sphericalAngles (z i)
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (realMultipoleMoment s q (fun i ↦ ‖z i‖) (fun i ↦ (angZ i).1)
          (fun i ↦ (angZ i).2) n m / ‖P‖ ^ (n + 1)) *
          realSemiNormHarmonic n m angP.1 angP.2)
      (∑ i ∈ s, q i * ‖P - z i‖⁻¹) := by
  intro angP angZ
  have hmain := realMultipole_potential_hasSum_spherical s q (fun i ↦ ‖z i‖)
    (fun i ↦ (angZ i).1) (fun i ↦ (angZ i).2) ‖P‖ angP.1 angP.2
    (sphericalAngles_snd_mem_Icc P) (fun i _ ↦ norm_nonneg (z i)) hz
    (fun i _ ↦ sphericalAngles_snd_mem_Icc (z i))
  simpa [angP, angZ, sphericalVec_sphericalAngles] using hmain

/-- Real multipole truncation bound in spherical coordinates for $0 \le \rho_i \le a < r$. -/
theorem realMultipole_truncation_bound_spherical {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (ρ α β : ι → ℝ) (r a θ φ : ℝ) (har : a < r) (hφ : φ ∈ Set.Icc (0 : ℝ) π)
    (hρ0 : ∀ i ∈ s, 0 ≤ ρ i) (hρa : ∀ i ∈ s, ρ i ≤ a)
    (hβ : ∀ i ∈ s, β i ∈ Set.Icc (0 : ℝ) π) (p : ℕ) :
    |(∑ i ∈ s, q i * ‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹) -
        ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          (realMultipoleMoment s q ρ α β n m / r ^ (n + 1)) * realSemiNormHarmonic n m θ φ| ≤
      ((∑ i ∈ s, |q i|) / (r - a)) * (a / r) ^ (p + 1) := by
  have hrew : ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (realMultipoleMoment s q ρ α β n m / r ^ (n + 1)) * realSemiNormHarmonic n m θ φ =
      ∑ i ∈ s, ∑ n ∈ Finset.range (p + 1),
        q i * ((ρ i ^ n / r ^ (n + 1)) *
          (Polynomial.legendre n).eval (sphericalCos θ φ (α i) (β i))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sum_realMultipoleMoment_mul_realSemiNormHarmonic s q ρ α β r θ φ hφ hβ]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ s).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.mul_sum, ← mul_sub, abs_mul]
  have h1 := singleSource_truncation_bound (hρ0 i hi) (hρa i hi) har θ φ (α i) (β i) p
  calc |q i| * |‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹ -
        ∑ n ∈ Finset.range (p + 1), (ρ i ^ n / r ^ (n + 1)) *
          (Polynomial.legendre n).eval (sphericalCos θ φ (α i) (β i))|
      ≤ |q i| * ((1 / (r - a)) * (a / r) ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |q i| / (r - a) * (a / r) ^ (p + 1) := by ring

/-- Complex multipole truncation bound in spherical coordinates for $0 \le \rho_i \le a < r$. -/
theorem multipole_truncation_bound_spherical {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (ρ α β : ι → ℝ) (r a θ φ : ℝ) (har : a < r) (hφ : φ ∈ Set.Icc (0 : ℝ) π)
    (hρ0 : ∀ i ∈ s, 0 ≤ ρ i) (hρa : ∀ i ∈ s, ρ i ≤ a)
    (hβ : ∀ i ∈ s, β i ∈ Set.Icc (0 : ℝ) π) (p : ℕ) :
    ‖(∑ i ∈ s, (q i : ℂ) *
        (‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹ : ℂ)) -
        ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          (multipoleMoment s q ρ α β n m / (r ^ (n + 1) : ℂ)) * semiNormHarmonic n m θ φ‖ ≤
      ((∑ i ∈ s, |q i|) / (r - a)) * (a / r) ^ (p + 1) := by
  have hrew : ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (multipoleMoment s q ρ α β n m / (r ^ (n + 1) : ℂ)) * semiNormHarmonic n m θ φ =
      ((∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (realMultipoleMoment s q ρ α β n m / r ^ (n + 1)) *
          realSemiNormHarmonic n m θ φ : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 := sum_multipoleMoment_mul_semiNormHarmonic s q ρ α β r θ φ hφ hβ (n := n)
    have h2 := sum_realMultipoleMoment_mul_realSemiNormHarmonic s q ρ α β r θ φ hφ hβ (n := n)
    rw [h1, ← h2]
    push_cast
    rfl
  rw [hrew, show (∑ i ∈ s, (q i : ℂ) *
        (‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹ : ℂ)) =
      ((∑ i ∈ s, q i * ‖sphericalVec r θ φ - sphericalVec (ρ i) (α i) (β i)‖⁻¹ : ℝ) : ℂ) by
        push_cast; rfl,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact realMultipole_truncation_bound_spherical s q ρ α β r a θ φ har hφ hρ0 hρa hβ p

/-- **3D Laplace Multipole Truncation Bound (Complex)**: for charges `q i` at `z i` with
`‖z i‖ ≤ a` and `a < ‖P‖` (in particular `0 ≤ a < ‖P‖` when `s.Nonempty`), the degree-`p`
complex multipole expansion approximates `∑ i ∈ s, q i * ‖P - z i‖⁻¹` within
`((∑ i ∈ s, |q i|) / (‖P‖ - a)) * (a / ‖P‖) ^ (p + 1)`. -/
theorem multipole_truncation_bound {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 3)) (P : EuclideanSpace ℝ (Fin 3))
    {a : ℝ} (haP : a < ‖P‖) (hz : ∀ i ∈ s, ‖z i‖ ≤ a) (p : ℕ) :
    let angP := sphericalAngles P
    let angZ := fun i ↦ sphericalAngles (z i)
    ‖(∑ i ∈ s, (q i : ℂ) * (‖P - z i‖⁻¹ : ℂ)) -
        ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          (multipoleMoment s q (fun i ↦ ‖z i‖) (fun i ↦ (angZ i).1)
            (fun i ↦ (angZ i).2) n m / (‖P‖ ^ (n + 1) : ℂ)) *
            semiNormHarmonic n m angP.1 angP.2‖ ≤
      ((∑ i ∈ s, |q i|) / (‖P‖ - a)) * (a / ‖P‖) ^ (p + 1) := by
  intro angP angZ
  have hmain := multipole_truncation_bound_spherical s q (fun i ↦ ‖z i‖)
    (fun i ↦ (angZ i).1) (fun i ↦ (angZ i).2) ‖P‖ a angP.1 angP.2 haP
    (sphericalAngles_snd_mem_Icc P) (fun i _ ↦ norm_nonneg (z i)) hz
    (fun i _ ↦ sphericalAngles_snd_mem_Icc (z i)) p
  simpa [angP, angZ, sphericalVec_sphericalAngles] using hmain

/-- **3D Laplace Multipole Truncation Bound (Real)**: purely real $(p + 1)^2$-term multipole
approximation with exact error bound `((∑ i ∈ s, |q i|) / (‖P‖ - a)) * (a / ‖P‖) ^ (p + 1)`. -/
theorem realMultipole_truncation_bound {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 3)) (P : EuclideanSpace ℝ (Fin 3))
    {a : ℝ} (haP : a < ‖P‖) (hz : ∀ i ∈ s, ‖z i‖ ≤ a) (p : ℕ) :
    let angP := sphericalAngles P
    let angZ := fun i ↦ sphericalAngles (z i)
    |(∑ i ∈ s, q i * ‖P - z i‖⁻¹) -
        ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          (realMultipoleMoment s q (fun i ↦ ‖z i‖) (fun i ↦ (angZ i).1)
            (fun i ↦ (angZ i).2) n m / ‖P‖ ^ (n + 1)) *
            realSemiNormHarmonic n m angP.1 angP.2| ≤
      ((∑ i ∈ s, |q i|) / (‖P‖ - a)) * (a / ‖P‖) ^ (p + 1) := by
  intro angP angZ
  have hmain := realMultipole_truncation_bound_spherical s q (fun i ↦ ‖z i‖)
    (fun i ↦ (angZ i).1) (fun i ↦ (angZ i).2) ‖P‖ a angP.1 angP.2 haP
    (sphericalAngles_snd_mem_Icc P) (fun i _ ↦ norm_nonneg (z i)) hz
    (fun i _ ↦ sphericalAngles_snd_mem_Icc (z i)) p
  simpa [angP, angZ, sphericalVec_sphericalAngles] using hmain

/-- Dimensionless separation-ratio form of the multipole truncation error bound for `0 < a < r`
with `c = r / a`:
`(Q / (r - a)) * (a / r) ^ (p + 1) = (Q / a) * (1 / (c - 1)) * (1 / c) ^ (p + 1)`. -/
theorem multipole_error_bound_eq (Q : ℝ) {a r : ℝ} (ha : 0 < a) (har : a < r) (p : ℕ) :
    let c := r / a
    (Q / (r - a)) * (a / r) ^ (p + 1) = (Q / a) * (1 / (c - 1)) * (1 / c) ^ (p + 1) := by
  intro c
  have hr : r ≠ 0 := (ha.trans har).ne'
  have hra : r - a ≠ 0 := sub_ne_zero.mpr har.ne'
  have hc1 : r / a - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_div ha |>.mpr har).ne'
  dsimp only [c]
  field_simp [ha.ne', hr, hra, hc1]

/-- Shifted-center complex multipole truncation bound for charges inside
`Metric.closedBall center a` and target `P` outside (`a < dist P center`). -/
theorem multipole_truncation_bound_closedBall {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 3)) (center P : EuclideanSpace ℝ (Fin 3))
    {a : ℝ} (haP : a < dist P center)
    (hz : ∀ i ∈ s, z i ∈ Metric.closedBall center a) (p : ℕ) :
    let angP := sphericalAngles (P - center)
    let angZ := fun i ↦ sphericalAngles (z i - center)
    ‖(∑ i ∈ s, (q i : ℂ) * (‖P - z i‖⁻¹ : ℂ)) -
        ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          (multipoleMoment s q (fun i ↦ dist (z i) center) (fun i ↦ (angZ i).1)
            (fun i ↦ (angZ i).2) n m / (dist P center ^ (n + 1) : ℂ)) *
            semiNormHarmonic n m angP.1 angP.2‖ ≤
      ((∑ i ∈ s, |q i|) / (dist P center - a)) * (a / dist P center) ^ (p + 1) := by
  intro angP angZ
  have hbd := multipole_truncation_bound s q (fun i ↦ z i - center) (P - center)
    (by rwa [← dist_eq_norm])
    (fun i hi ↦ by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (hz i hi)) p
  have hshift : ∀ i, ‖(P - center) - (z i - center)‖ = ‖P - z i‖ := fun i ↦ by
    congr 1; abel
  simpa only [angP, angZ, dist_eq_norm, hshift] using hbd

/-- Shifted-center real multipole truncation bound for charges inside `Metric.closedBall center a`
and target `P` outside (`a < dist P center`). -/
theorem realMultipole_truncation_bound_closedBall {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 3)) (center P : EuclideanSpace ℝ (Fin 3))
    {a : ℝ} (haP : a < dist P center)
    (hz : ∀ i ∈ s, z i ∈ Metric.closedBall center a) (p : ℕ) :
    let angP := sphericalAngles (P - center)
    let angZ := fun i ↦ sphericalAngles (z i - center)
    |(∑ i ∈ s, q i * ‖P - z i‖⁻¹) -
        ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          (realMultipoleMoment s q (fun i ↦ dist (z i) center) (fun i ↦ (angZ i).1)
            (fun i ↦ (angZ i).2) n m / dist P center ^ (n + 1)) *
            realSemiNormHarmonic n m angP.1 angP.2| ≤
      ((∑ i ∈ s, |q i|) / (dist P center - a)) * (a / dist P center) ^ (p + 1) := by
  intro angP angZ
  have hbd := realMultipole_truncation_bound s q (fun i ↦ z i - center) (P - center)
    (by rwa [← dist_eq_norm])
    (fun i hi ↦ by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (hz i hi)) p
  have hshift : ∀ i, ‖(P - center) - (z i - center)‖ = ‖P - z i‖ := fun i ↦ by
    congr 1; abel
  simpa only [angP, angZ, dist_eq_norm, hshift] using hbd

-- ## Non-vacuity witnesses

/-- Concrete witness: `realSemiNormHarmonic 0 0 θ φ = 1`. -/
theorem realSemiNormHarmonic_zero_zero (θ φ : ℝ) : realSemiNormHarmonic 0 0 θ φ = 1 := by
  simp

/-- Concrete dipole witness: for unit opposite charges at `(±1, 0, 0)` (`a = 1`) and target
`(3, 0, 0)` (`r = 3`), the exact potential is `1 / 4`, the `p = 1` multipole approximation equals
`2 / 9` (zero monopole and nonzero `n = 1` dipole moment), and the truncation error `1 / 36`
strictly satisfies the bound `(2 / (3 - 1)) * (1 / 3) ^ 2 = 1 / 9`. -/
example :
    let s : Finset (Fin 2) := Finset.univ
    let q : Fin 2 → ℝ := ![1, -1]
    let ρ : Fin 2 → ℝ := fun _ ↦ 1
    let α : Fin 2 → ℝ := ![0, π]
    let β : Fin 2 → ℝ := fun _ ↦ π / 2
    (∑ i ∈ s, q i * ‖sphericalVec 3 0 (π / 2) - sphericalVec (ρ i) (α i) (β i)‖⁻¹) = 1 / 4 ∧
      (∑ n ∈ Finset.range 2, ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (realMultipoleMoment s q ρ α β n m / (3 : ℝ) ^ (n + 1)) *
          realSemiNormHarmonic n m 0 (π / 2)) = 2 / 9 ∧
      |(∑ i ∈ s, q i * ‖sphericalVec 3 0 (π / 2) - sphericalVec (ρ i) (α i) (β i)‖⁻¹) -
        ∑ n ∈ Finset.range 2, ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          (realMultipoleMoment s q ρ α β n m / (3 : ℝ) ^ (n + 1)) *
            realSemiNormHarmonic n m 0 (π / 2)| ≤
        ((∑ i ∈ s, |q i|) / ((3 : ℝ) - 1)) * ((1 : ℝ) / 3) ^ 2 := by
  intro s q ρ α β
  have hpi2 : (π / 2 : ℝ) ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hbd := realMultipole_truncation_bound_spherical s q ρ α β 3 1 0 (π / 2) (by norm_num) hpi2
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) (fun _ _ ↦ hpi2) 1
  have hpot : ∑ i ∈ s, q i * ‖sphericalVec 3 0 (π / 2) - sphericalVec (ρ i) (α i) (β i)‖⁻¹ =
      1 / 4 := by
    have h0 : ‖sphericalVec 3 0 (π / 2) - sphericalVec 1 0 (π / 2)‖ = 2 := by
      have hsq : ‖sphericalVec 3 0 (π / 2) - sphericalVec 1 0 (π / 2)‖ ^ 2 = 2 ^ 2 := by
        rw [dist_sq_sphericalVec, sphericalCos_self]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
    have h1 : ‖sphericalVec 3 0 (π / 2) - sphericalVec 1 π (π / 2)‖ = 4 := by
      have hsq : ‖sphericalVec 3 0 (π / 2) - sphericalVec 1 π (π / 2)‖ ^ 2 = 4 ^ 2 := by
        rw [dist_sq_sphericalVec, sphericalCos_def]
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub, Real.cos_neg, Real.cos_pi]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by norm_num)]
    rw [Fin.sum_univ_two]; dsimp only [q, ρ, α, β]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    norm_num
  have happ : ∑ n ∈ Finset.range 2, ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      (realMultipoleMoment s q ρ α β n m / (3 : ℝ) ^ (n + 1)) *
        realSemiNormHarmonic n m 0 (π / 2) = 2 / 9 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∑ m ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ),
        (realMultipoleMoment s q ρ α β 0 m / (3 : ℝ) ^ (0 + 1)) *
          realSemiNormHarmonic 0 m 0 (π / 2) = 0 := by
      rw [sum_realMultipoleMoment_mul_realSemiNormHarmonic s q ρ α β 3 0 (π / 2) hpi2
        (fun _ _ ↦ hpi2)]
      rw [Fin.sum_univ_two]; simp [q, ρ, α, β]
    have h1 : ∑ m ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
        (realMultipoleMoment s q ρ α β 1 m / (3 : ℝ) ^ (1 + 1)) *
          realSemiNormHarmonic 1 m 0 (π / 2) = 2 / 9 := by
      rw [sum_realMultipoleMoment_mul_realSemiNormHarmonic s q ρ α β 3 0 (π / 2) hpi2
        (fun _ _ ↦ hpi2)]
      rw [Fin.sum_univ_two]; dsimp only [q, ρ, α, β]
      simp [sphericalCos_def]
      norm_num
    rw [h0, h1, zero_add]
  exact ⟨hpot, happ, by simpa using hbd⟩

end SphericalHarmonic
