/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereSobolev.GjmsOperator
public import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderEmbedding

import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.Manifold.ContMDiff.RPow
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Spectral GJMS Elliptic Regularity and Higher-Order Spherical Sobolev Embedding

Building on `PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrder`,
`PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderEmbedding`, and
`PaperLib.Geometry.Riemannian.SphereSobolev.GjmsOperator`, we develop the spectral elliptic
regularity theory of the `2m`-th order spherical GJMS operator `P_{2m}` on the unit round sphere
`Sⁿ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`:

1. **Spectral action on smooth functions**: `sphereHarmonicCoeff_gjmsOperator` shows that `P_{2m}`
   acts diagonally on Fourier–Laplace coefficients by `gjmsSpectralWeight m n d`, identifying the
   spectral bilinear form `gjmsSpectralForm` and quadratic energy `gjmsSpectralEnergy` with the
   classical integrals `∫ u (P_{2m} v) dσ_n` and `∫ v (P_{2m} v) dσ_n` on `C^∞(Sⁿ)`.
2. **Shifted GJMS elliptic bounds**: in odd dimension `n`, uniform lower bounds on
   `|μ_{m,n}(d) - ε μ_{m,n}(0)|` for `0 ≤ ε ≤ ε* < 1` yield the spectral elliptic gain
   `H^k(Sⁿ) ↦ H^{k + 2m}(Sⁿ)` (`exists_sphereSobolevH_add_two_mul_of_spectral_eq`), uniform
   `C⁰(Sⁿ)` a priori bounds (`exists_norm_le_of_gjms_shifted_eq`,
   `exists_abs_le_of_gjms_shifted_eq_of_abs_le`), and the sharp mean-free `L²(Sⁿ)` contraction
   bound with constant `(1 - ε*)⁻¹` (`l2_sub_mean_le_of_gjms_shifted_eq`).
3. **Higher-order Sobolev embedding `H^s(Sⁿ) ↪ C^k(Sⁿ)`**: differentiating harmonic polynomials
   preserves harmonicity (`pderiv_mem_harmonicSubmodule`), satisfies the spherical gradient energy
   bound `‖∂_i p‖_{L²(Sⁿ)}² ≤ d (2d + n - 1) ‖p‖_{L²(Sⁿ)}²`
   (`integral_pderiv_sq_le_of_mem_harmonicSubmodule`), and yields uniform bounds on all ambient
   derivatives of harmonic polynomials on the closed unit ball. Composing with a compactly
   supported smooth radial retraction onto `Sⁿ` gives `contMDiff_toContinuous_of_sphereSobolevH`
   (`H^s(Sⁿ) ↪ C^k(Sⁿ)` whenever `2k + n < 2s` and `2 ≤ n`) and
   `contMDiff_infty_toContinuous_of_forall_sphereSobolevH` (`⋂_s H^s(Sⁿ) ↪ C^∞(Sⁿ)`).
4. **Nonlinear elliptic bootstrap**: iterating the `H^k ↦ H^{k + 2m}` spectral lift and the
   `H^s ↪ C^k` embedding proves `contMDiff_infty_and_gjmsEq_of_spectral_power_eq`: every positive
   weak spectral solution `u ∈ H^m(Sⁿ)` of `P_{2m} v - ε ((n - 2m) / 2) Q_{2m} v = S v^{-α}` in
   supercritical odd dimension `3 ≤ n < 2m` with `0 ≤ ε < 1` is `C^∞(Sⁿ)` and satisfies the PDE
   pointwise everywhere on `Sⁿ`.

All declarations live in `namespace ConformalGeometry` and rely strictly on standard Lean axioms.

## References

* Ali Hyder, Quôc Anh Ngô, *On the Hang-Yang conjecture for GJMS equations on $\mathbb S^n$*,
  arXiv:2307.05401 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace ConformalGeometry

local instance instFactFinrankEuclideanSphereReg (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact n

/-! ### Section 1: Spectral action of `gjmsOperator` on smooth functions -/

/-- `gjmsSpectralWeight` and `gjmsPolyEigenvalue` agree identically for all `m, n, d`. -/
theorem gjmsSpectralWeight_eq_gjmsPolyEigenvalue (m n d : ℕ) :
    gjmsSpectralWeight m n d = gjmsPolyEigenvalue m n d := by
  rw [gjmsSpectralWeight_def, gjmsPolyEigenvalue_def]

/-- In odd dimension `n`, the zero-mode spectral weight equals `((n - 2m) / 2) * gjmsQCurvature`. -/
theorem gjmsSpectralWeight_zero_eq_half_sub_mul_gjmsQCurvature (m : ℕ) {n : ℕ} (hodd : Odd n) :
    gjmsSpectralWeight m n 0 = (((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n := by
  have hne : n ≠ 2 * m := by rcases hodd with ⟨q, rfl⟩; omega
  rw [gjmsSpectralWeight_eq_gjmsEigenvalue m hodd 0, TauCeti.Sobolev.gjmsEigenvalue_def,
    half_sub_mul_gjmsQCurvature hne]
  simp only [Nat.cast_zero, zero_add]

/-- Multiplicativity of `sphereSobolevWeight` in the regularity order `s`. -/
theorem sphereSobolevWeight_add_left (s₁ s₂ n d : ℕ) :
    sphereSobolevWeight (s₁ + s₂) n d =
      sphereSobolevWeight s₁ n d * sphereSobolevWeight s₂ n d := by
  rw [sphereSobolevWeight_def, sphereSobolevWeight_def, sphereSobolevWeight_def, pow_add]

/-- The `L²(Sⁿ)` class of the continuous representative `toContinuous hn hnm u` equals `u.toLp`. -/
theorem toLp_toContinuous_eq {m n : ℕ} (hn : 2 ≤ n) (hnm : n < 2 * m) (u : SphereSobolevH m n) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (toContinuous hn hnm u) = u.toLp := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  exact Lp.ext (((toContinuous hn hnm u).coeFn_toLp (p := 2) (𝕜 := ℝ) σ_n).trans
    (toContinuous_ae_eq hn hnm u))

private lemma inner_toLp_eq_integral (n : ℕ)
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ g⟫ =
      ∫ x, f x * g x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℝ) σ_n,
    g.coeFn_toLp (p := 2) (𝕜 := ℝ) σ_n] with x hx₁ hx₂
  change RCLike.re ⟪(ContinuousMap.toLp 2 σ_n ℝ f) x,
    (ContinuousMap.toLp 2 σ_n ℝ g) x⟫ = f x * g x
  rw [hx₁, hx₂]; simp [mul_comm]

private lemma norm_toLp_sq_eq_integral_toSphere (n : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
    ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f‖ ^ 2 =
      ∫ x, (f x) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (sq (f x)).symm)

/-- Spectral action of `gjmsOperator m n` on `C^{2m}` functions on `Sⁿ`: each spherical harmonic
coefficient at degree `d` is multiplied by `gjmsSpectralWeight m n d`. -/
theorem sphereHarmonicCoeff_gjmsOperator_of_contMDiff (m n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ) v) (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n
        (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
          ⟨gjmsOperator m n v,
            (contMDiff_gjmsOperator (k := 0) (by simpa using hv)).continuous⟩) idx =
      gjmsSpectralWeight m n idx.1 *
        sphereHarmonicCoeff n
          (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
            ⟨v, hv.continuous⟩) idx := by
  rcases MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx with
    ⟨Y, hY, hYeq⟩
  have hcoeff (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) :
      sphereHarmonicCoeff n
          (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f)
          idx =
        ∫ x, Y x * f x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
    rw [sphereHarmonicCoeff_eq_inner, ← hYeq]; exact inner_toLp_eq_integral n Y f
  rw [hcoeff, hcoeff]
  have hY2m : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * m : ℕ)
      (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :=
    (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hsym := integral_mul_gjmsOperator_eq hY2m hv
  rw [TauCeti.riemannianVolume_sphere_eq_toSphere] at hsym
  change ∫ x, Y x * gjmsOperator m n v x ∂_ = _
  rw [hsym]
  have heig : (fun x ↦ gjmsOperator m n (Y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) x *
        v x) = fun x ↦ gjmsSpectralWeight m n idx.1 * (Y x * v x) := by
    ext x
    rw [gjmsOperator_of_mem_sphericalHarmonicSubmodule m n idx.1 hY x,
      gjmsSpectralWeight_eq_gjmsPolyEigenvalue]
    ring
  rw [heig, integral_const_mul]; rfl

/-- Spectral action of `gjmsOperator m n` on smooth (`C^∞`) functions on `Sⁿ`. -/
theorem sphereHarmonicCoeff_gjmsOperator (m n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (idx : SphereHarmonicIdx n) :
    sphereHarmonicCoeff n
        (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
          ⟨gjmsOperator m n v, (contMDiff_infty_gjmsOperator hv).continuous⟩) idx =
      gjmsSpectralWeight m n idx.1 *
        sphereHarmonicCoeff n
          (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
            ⟨v, hv.continuous⟩) idx :=
  sphereHarmonicCoeff_gjmsOperator_of_contMDiff m n
    (hv.of_le (WithTop.coe_le_coe.mpr le_top)) idx

/-- Agreement of the spectral bilinear form `gjmsSpectralForm` with the integral
`∫ u (P_{2m} v) dσ_n` for smooth functions `u, v : Sⁿ → ℝ`. -/
theorem gjmsSpectralForm_ofSmooth_eq_integral (m n : ℕ)
    {u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) :
    gjmsSpectralForm m n (ofSmooth m n hu) (ofSmooth m n hv) =
      ∫ x, u x * gjmsOperator m n v x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let fu : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := ⟨u, hu.continuous⟩
  let fPv : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    ⟨gjmsOperator m n v, (contMDiff_infty_gjmsOperator hv).continuous⟩
  change gjmsSpectralForm m n (ofSmooth m n hu) (ofSmooth m n hv) =
    ∫ x, fu x * fPv x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  rw [← inner_toLp_eq_integral n fu fPv, inner_eq_tsum_sphereHarmonicCoeff, gjmsSpectralForm_def]
  refine tsum_congr fun idx ↦ ?_
  rw [toLp_ofSmooth, toLp_ofSmooth]
  have hPv := sphereHarmonicCoeff_gjmsOperator m n hv idx
  dsimp only [fu, fPv] at hPv ⊢
  rw [hPv]; ring

/-- Agreement of the spectral quadratic energy `gjmsSpectralEnergy` with the integral
`∫ v (P_{2m} v) dσ_n` for smooth functions `v : Sⁿ → ℝ`. -/
theorem gjmsSpectralEnergy_ofSmooth_eq_integral (m n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) :
    gjmsSpectralEnergy m n (ofSmooth m n hv) =
      ∫ x, v x * gjmsOperator m n v x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [gjmsSpectralEnergy_def]
  exact gjmsSpectralForm_ofSmooth_eq_integral m n hv hv

/-! ### Section 2: Shifted GJMS eigenvalue bounds and a priori spectral estimates -/

private lemma abs_gjmsSpectralWeight_zero_le {m n : ℕ} (hodd : Odd n) (d : ℕ) :
    |gjmsSpectralWeight m n 0| ≤ |gjmsSpectralWeight m n d| := by
  rcases m with _ | m
  · simp
  · rw [gjmsSpectralWeight_eq_gjmsPolyEigenvalue, gjmsSpectralWeight_eq_gjmsPolyEigenvalue]
    exact (strictMono_nat_of_lt_succ fun k ↦
      abs_gjmsPolyEigenvalue_strictMono hodd (Nat.succ_pos m) k).monotone (Nat.zero_le d)

/-- Uniform spectral gap for the shifted GJMS multiplier in odd dimension `n`:
for `0 ≤ ε ≤ εStar`, `(1 - εStar) * |μ_{m,n}(d)| ≤ |μ_{m,n}(d) - ε μ_{m,n}(0)|` for all `d`. -/
theorem abs_gjmsSpectralWeight_sub_ge {m n : ℕ} (hodd : Odd n)
    {εStar ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ εStar) (d : ℕ) :
    (1 - εStar) * |gjmsSpectralWeight m n d| ≤
      |gjmsSpectralWeight m n d - ε * gjmsSpectralWeight m n 0| := by
  have hrev := abs_sub_abs_le_abs_sub (gjmsSpectralWeight m n d) (ε * gjmsSpectralWeight m n 0)
  rw [abs_mul, abs_of_nonneg hε0] at hrev
  have h1 : ε * |gjmsSpectralWeight m n 0| ≤ εStar * |gjmsSpectralWeight m n d| :=
    mul_le_mul hε (abs_gjmsSpectralWeight_zero_le hodd d) (abs_nonneg _) (hε0.trans hε)
  linarith

/-- In odd dimension `n`, `sphereSobolevWeight (2 * m) n d` is bounded by a constant multiple of
`(gjmsSpectralWeight m n d) ^ 2` uniformly over all degrees `d : ℕ`. -/
theorem exists_sphereSobolevWeight_le_mul_gjmsSpectralWeight_sq (m : ℕ) {n : ℕ} (hodd : Odd n) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      sphereSobolevWeight (2 * m) n d ≤ C * (gjmsSpectralWeight m n d) ^ 2 := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_upper_bound_inv_abs_gjmsPolyEigenvalue m hodd
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀, fun d ↦ ?_⟩
  have hd := hbound d
  rw [← gjmsSpectralWeight_eq_gjmsPolyEigenvalue] at hd
  have hsq := pow_le_pow_left₀
    (by rw [← sphereSobolevWeight_def]; exact (sphereSobolevWeight_pos m n d).le) hd 2
  rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2] at hsq
  simpa only [sphereSobolevWeight_def] using hsq

/-- **Spectral elliptic regularity lift**: in odd dimension `n` with `0 ≤ ε < 1`, if `u` and
`f ∈ H^k(Sⁿ)` satisfy `(μ_{m,n}(d) - ε μ_{m,n}(0)) û(d, j) = S f̂(d, j)` for all `(d, j)`,
then `u` belongs to `H^{k + 2m}(Sⁿ)`. -/
theorem exists_sphereSobolevH_add_two_mul_of_spectral_eq {m n s k : ℕ} (hodd : Odd n)
    {ε S : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u : SphereSobolevH s n) (f : SphereSobolevH k n)
    (hspec : ∀ idx : SphereHarmonicIdx n,
      (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n u.toLp idx = S * sphereHarmonicCoeff n f.toLp idx) :
    ∃ u' : SphereSobolevH (k + 2 * m) n, u'.toLp = u.toLp := by
  obtain ⟨C, hC, hCbound⟩ := exists_sphereSobolevWeight_le_mul_gjmsSpectralWeight_sq m hodd
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  refine ⟨⟨u.toLp, Summable.of_nonneg_of_le
    (fun idx ↦ mul_nonneg (sphereSobolevWeight_pos (k + 2 * m) n idx.1).le (sq_nonneg _))
    (fun idx ↦ ?_) (f.summable_weight.mul_left (C * S ^ 2 / (1 - ε) ^ 2))⟩, rfl⟩
  have hgap_sq : (1 - ε) ^ 2 * (gjmsSpectralWeight m n idx.1) ^ 2 ≤
      (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg h1ε.le (abs_nonneg _))
      (abs_gjmsSpectralWeight_sub_ge (m := m) hodd hε0 le_rfl idx.1) 2
    simpa only [mul_pow, sq_abs] using hsq
  have hw_le : sphereSobolevWeight (2 * m) n idx.1 ≤
      (C / (1 - ε) ^ 2) * (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) ^ 2 := by
    calc sphereSobolevWeight (2 * m) n idx.1
      _ ≤ C * (gjmsSpectralWeight m n idx.1) ^ 2 := hCbound idx.1
      _ = (C / (1 - ε) ^ 2) * ((1 - ε) ^ 2 * (gjmsSpectralWeight m n idx.1) ^ 2) := by
            field_simp [h1ε.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap_sq (by positivity)
  rw [sphereSobolevWeight_add_left]
  have hwk : 0 ≤ sphereSobolevWeight k n idx.1 := (sphereSobolevWeight_pos k n idx.1).le
  have h1 : sphereSobolevWeight k n idx.1 * sphereSobolevWeight (2 * m) n idx.1 *
      (sphereHarmonicCoeff n u.toLp idx) ^ 2 ≤
      (C / (1 - ε) ^ 2) * sphereSobolevWeight k n idx.1 *
        ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
          sphereHarmonicCoeff n u.toLp idx) ^ 2 := by
    calc sphereSobolevWeight k n idx.1 * sphereSobolevWeight (2 * m) n idx.1 *
          (sphereHarmonicCoeff n u.toLp idx) ^ 2
      _ ≤ sphereSobolevWeight k n idx.1 * ((C / (1 - ε) ^ 2) *
            (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) ^ 2) *
            (sphereHarmonicCoeff n u.toLp idx) ^ 2 := by gcongr
      _ = _ := by ring
  rw [hspec idx] at h1
  exact h1.trans_eq (by ring)

private lemma sphereHarmonicCoeff_gjms_shifted {m n : ℕ} (hodd : Odd n) (ε : ℝ)
    {v f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hf : Continuous f)
    (heq : ∀ x, gjmsOperator m n v x -
      ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * v x = f x)
    (idx : SphereHarmonicIdx n) :
    (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n
          (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
            ⟨v, hv.continuous⟩) idx =
      sphereHarmonicCoeff n
        (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
          ⟨f, hf⟩) idx := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  let fv : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := ⟨v, hv.continuous⟩
  let fPv : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    ⟨gjmsOperator m n v, (contMDiff_infty_gjmsOperator hv).continuous⟩
  let ff : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := ⟨f, hf⟩
  have hcf : ff = fPv - (ε * gjmsSpectralWeight m n 0) • fv := by
    ext x
    simp only [ff, fPv, fv, ContinuousMap.coe_mk, sub_apply,
      smul_apply, smul_eq_mul,
      gjmsSpectralWeight_zero_eq_half_sub_mul_gjmsQCurvature m hodd]
    linarith [heq x]
  change (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
      sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv) idx =
    sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ff) idx
  rw [hcf, map_sub, map_smul, sphereHarmonicCoeff_sub, sphereHarmonicCoeff_smul,
    sphereHarmonicCoeff_gjmsOperator m n hv idx]
  ring

/-- **Uniform `C⁰(Sⁿ)` a priori estimate by the `L²(Sⁿ)` norm** for the shifted GJMS equation
`P_{2m} v - ε ((n - 2m) / 2) Q_{2m} v = f` in supercritical odd dimension `2 ≤ n < 2m` and
uniformly over `0 ≤ ε ≤ εStar < 1`. -/
theorem exists_norm_le_of_gjms_shifted_eq {m n : ℕ} (hodd : Odd n) (hn : 2 ≤ n)
    (hnm : n < 2 * m) {εStar : ℝ} (hεStar : εStar < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ εStar →
        ∀ (v f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ),
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → Continuous f →
          (∀ x, gjmsOperator m n v x -
            ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * v x = f x) →
          ∀ x, |v x| ≤ C *
            (∫ y, (f y) ^ 2
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hC₀bound⟩ := exists_sphereSobolevWeight_le_mul_gjmsSpectralWeight_sq m hodd
  have h1ε : 0 < 1 - εStar := sub_pos.mpr hεStar
  let K : ℝ := (‖toContinuous (m := m) hn hnm‖ + 1) * (Real.sqrt C₀ / (1 - εStar))
  refine ⟨K, mul_pos (by positivity) (div_pos (Real.sqrt_pos.mpr hC₀) h1ε),
    fun ε hε0 hε v f hv hf heq x ↦ ?_⟩
  let u : SphereSobolevH m n := ofSmooth m n hv
  let ff : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := ⟨f, hf⟩
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hu_sq : ‖u‖ ^ 2 ≤ (C₀ / (1 - εStar) ^ 2) * ‖ContinuousMap.toLp 2 σ_n ℝ ff‖ ^ 2 := by
    rw [norm_sq_eq, ← tsum_sq_sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ff),
      ← tsum_mul_left]
    refine u.summable_weight.tsum_le_tsum (fun idx ↦ ?_)
      ((summable_sq_sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ff)).mul_left _)
    have hgap_sq : (1 - εStar) ^ 2 * (gjmsSpectralWeight m n idx.1) ^ 2 ≤
        (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg h1ε.le (abs_nonneg _))
        (abs_gjmsSpectralWeight_sub_ge (m := m) hodd hε0 hε idx.1) 2
      simpa only [mul_pow, sq_abs] using hsq
    have hwm := sphereSobolevWeight_mono_left (by omega : m ≤ 2 * m) n idx.1
    have hspec := sphereHarmonicCoeff_gjms_shifted hodd ε hv hf heq idx
    rw [show u.toLp = ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩ from toLp_ofSmooth m n hv]
    have hstep : sphereSobolevWeight m n idx.1 *
        (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩) idx) ^ 2 ≤
        (C₀ / (1 - εStar) ^ 2) *
          ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
            sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩) idx) ^ 2 := by
      calc sphereSobolevWeight m n idx.1 *
            (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩) idx) ^ 2
        _ ≤ (C₀ * (gjmsSpectralWeight m n idx.1) ^ 2) *
              (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩) idx) ^ 2 :=
              mul_le_mul_of_nonneg_right (hwm.trans (hC₀bound idx.1)) (sq_nonneg _)
        _ = (C₀ / (1 - εStar) ^ 2) * ((1 - εStar) ^ 2 * (gjmsSpectralWeight m n idx.1) ^ 2) *
              (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩) idx) ^ 2 := by
              field_simp [h1ε.ne']
        _ ≤ (C₀ / (1 - εStar) ^ 2) *
              (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) ^ 2 *
              (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ ⟨v, hv.continuous⟩) idx) ^ 2 := by
              gcongr
        _ = _ := by ring
    exact hstep.trans_eq (by rw [hspec])
  have hu_norm : ‖u‖ ≤ (Real.sqrt C₀ / (1 - εStar)) * ‖ContinuousMap.toLp 2 σ_n ℝ ff‖ := by
    have hsq_eq : ((Real.sqrt C₀ / (1 - εStar)) * ‖ContinuousMap.toLp 2 σ_n ℝ ff‖) ^ 2 =
        (C₀ / (1 - εStar) ^ 2) * ‖ContinuousMap.toLp 2 σ_n ℝ ff‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hC₀.le]
    nlinarith [norm_nonneg u,
      show 0 ≤ (Real.sqrt C₀ / (1 - εStar)) * ‖ContinuousMap.toLp 2 σ_n ℝ ff‖ by positivity]
  have hnorm_rpow : ‖ContinuousMap.toLp 2 σ_n ℝ ff‖ = (∫ y, (f y) ^ 2 ∂σ_n) ^ (1 / 2 : ℝ) := by
    have hsq := norm_toLp_sq_eq_integral_toSphere n ff
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq)
  have hvx : |v x| ≤ ‖toContinuous hn hnm u‖ := by
    rw [← toContinuous_ofSmooth hn hnm hv x]
    exact ContinuousMap.norm_coe_le_norm (toContinuous hn hnm u) x
  calc |v x|
    _ ≤ ‖toContinuous (m := m) hn hnm‖ * ‖u‖ := hvx.trans ((toContinuous hn hnm).le_opNorm u)
    _ ≤ (‖toContinuous (m := m) hn hnm‖ + 1) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
    _ ≤ (‖toContinuous (m := m) hn hnm‖ + 1) *
          ((Real.sqrt C₀ / (1 - εStar)) * ‖ContinuousMap.toLp 2 σ_n ℝ ff‖) :=
          mul_le_mul_of_nonneg_left hu_norm (by positivity)
    _ = K * (∫ y, (f y) ^ 2 ∂σ_n) ^ (1 / 2 : ℝ) := by rw [hnorm_rpow]; dsimp [K]; ring

/-- **Uniform `C⁰(Sⁿ)` a priori estimate by the `C⁰(Sⁿ)` norm** of the right-hand side for the
shifted GJMS equation in supercritical odd dimension `2 ≤ n < 2m` and `0 ≤ ε ≤ εStar < 1`. -/
theorem exists_abs_le_of_gjms_shifted_eq_of_abs_le {m n : ℕ} (hodd : Odd n) (hn : 2 ≤ n)
    (hnm : n < 2 * m) {εStar : ℝ} (hεStar : εStar < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ εStar →
        ∀ (v f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ),
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → Continuous f →
          (∀ x, gjmsOperator m n v x -
            ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * v x = f x) →
          ∀ M : ℝ, (∀ y, |f y| ≤ M) → ∀ x, |v x| ≤ C * M := by
  obtain ⟨C₁, hC₁, hbound⟩ := exists_norm_le_of_gjms_shifted_eq (m := m) hodd hn hnm hεStar
  have hvol_pos := TauCeti.roundSphereVolume_pos n
  refine ⟨C₁ * Real.sqrt (TauCeti.roundSphereVolume n),
    mul_pos hC₁ (Real.sqrt_pos.mpr hvol_pos), fun ε hε0 hε v f hv hf heq M hM x ↦ ?_⟩
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans (hM x)
  have hint_le : ∫ y, (f y) ^ 2 ∂σ_n ≤ M ^ 2 * TauCeti.roundSphereVolume n := by
    have hmono : ∫ y, (f y) ^ 2 ∂σ_n ≤ ∫ _y, M ^ 2 ∂σ_n :=
      integral_mono ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_const _) fun y ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM y) 2
    dsimp only [σ_n] at hmono ⊢
    simpa only [integral_const, smul_eq_mul, MvPolynomial.toSphere_volume_fin_succ_real_univ,
      mul_comm] using hmono
  have hl2_le : (∫ y, (f y) ^ 2 ∂σ_n) ^ (1 / 2 : ℝ) ≤
      Real.sqrt (TauCeti.roundSphereVolume n) * M := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hint_le).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0, mul_comm])
  calc |v x|
    _ ≤ C₁ * (∫ y, (f y) ^ 2 ∂σ_n) ^ (1 / 2 : ℝ) := hbound ε hε0 hε v f hv hf heq x
    _ ≤ C₁ * (Real.sqrt (TauCeti.roundSphereVolume n) * M) :=
          mul_le_mul_of_nonneg_left hl2_le hC₁.le
    _ = C₁ * Real.sqrt (TauCeti.roundSphereVolume n) * M := by ring

private lemma sphereHarmonicCoeff_sub_mean_zero (n : ℕ)
    (v : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ))
    {idx : SphereHarmonicIdx n} (h0 : idx.1 = 0) :
    let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
    let vbar : ℝ := (∫ y, v y ∂σ_n) / TauCeti.roundSphereVolume n
    sphereHarmonicCoeff n
        (ContinuousMap.toLp 2 σ_n ℝ (v - ContinuousMap.const _ vbar)) idx = 0 := by
  intro σ_n vbar
  rcases MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx with
    ⟨Y, hY, hYeq⟩
  rw [h0] at hY
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hpeq⟩
  have hp0 : p.IsHomogeneous 0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
  have hYconst : ∀ x, Y x = p.coeff 0 := fun x ↦ by
    conv_lhs => rw [← hpeq, MvPolynomial.sphereEval_apply, hp0, MvPolynomial.eval_C]
  let vc : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := ContinuousMap.const _ vbar
  have hinner : sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ (v - vc)) idx =
      ∫ x, Y x * (v - vc) x ∂σ_n := by
    rw [sphereHarmonicCoeff_eq_inner, ← hYeq]; exact inner_toLp_eq_integral n Y _
  change sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ (v - vc)) idx = 0
  rw [hinner]
  have hint_eq : (fun x ↦ Y x * (v - vc) x) = fun x ↦ p.coeff 0 * (v x - vbar) := by
    ext x; simp [vc, hYconst x]
  rw [hint_eq, integral_const_mul,
    integral_sub (v.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _)]
  dsimp only [vbar, σ_n]
  simp only [integral_const, smul_eq_mul, MvPolynomial.toSphere_volume_fin_succ_real_univ]
  rw [mul_div_cancel₀ _ (TauCeti.roundSphereVolume_pos n).ne', sub_self, mul_zero]

/-- **Sharp mean-free `L²(Sⁿ)` contraction bound** for the shifted GJMS equation
`P_{2m} v - ε μ_{m,n}(0) v = μ_{m,n}(0) g` in odd dimension `n` with `0 ≤ ε ≤ εStar < 1`:
the variance of `v` is bounded by `(1 - εStar)⁻²` times `∫ (g - c_g)² dσ_n` for any `c_g : ℝ`. -/
theorem l2_sub_mean_le_of_gjms_shifted_eq {m n : ℕ} (hodd : Odd n)
    {εStar ε : ℝ} (hεStar : εStar < 1) (hε0 : 0 ≤ ε) (hε : ε ≤ εStar)
    {v g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hg : Continuous g)
    (heq : ∀ x, gjmsOperator m n v x -
      ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * v x =
      ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * g x)
    (c_g : ℝ) :
    (∫ x, (v x - (∫ y, v y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) /
        TauCeti.roundSphereVolume n) ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
    (1 / (1 - εStar)) ^ 2 *
      ∫ x, (g x - c_g) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  let vbar : ℝ := (∫ y, v y ∂σ_n) / TauCeti.roundSphereVolume n
  let fv : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := ⟨v, hv.continuous⟩
  let fg : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := ⟨g, hg⟩
  let fv0 : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := fv - ContinuousMap.const _ vbar
  let fg0 : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) := fg - ContinuousMap.const _ c_g
  change ∫ x, (fv0 x) ^ 2 ∂σ_n ≤ (1 / (1 - εStar)) ^ 2 * ∫ x, (fg0 x) ^ 2 ∂σ_n
  rw [← norm_toLp_sq_eq_integral_toSphere n fv0, ← norm_toLp_sq_eq_integral_toSphere n fg0,
    ← tsum_sq_sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv0),
    ← tsum_sq_sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg0), ← tsum_mul_left]
  refine (summable_sq_sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv0)).tsum_le_tsum
    (fun idx ↦ ?_)
    ((summable_sq_sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg0)).mul_left _)
  by_cases h0 : idx.1 = 0
  · have hzero : sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv0) idx = 0 :=
      sphereHarmonicCoeff_sub_mean_zero n fv h0
    rw [hzero, zero_pow two_ne_zero]; positivity
  · have hv0_coeff : sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv0) idx =
        sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv) idx := by
      dsimp only [fv0]
      rw [map_sub, sphereHarmonicCoeff_sub,
        show ContinuousMap.toLp 2 σ_n ℝ (ContinuousMap.const _ vbar) = (ofConst 0 n vbar).toLp
          from (toLp_ofConst 0 n vbar).symm,
        sphereHarmonicCoeff_ofConst_of_ne_zero 0 n vbar h0, sub_zero]
    have hg0_coeff : sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg0) idx =
        sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg) idx := by
      dsimp only [fg0]
      rw [map_sub, sphereHarmonicCoeff_sub,
        show ContinuousMap.toLp 2 σ_n ℝ (ContinuousMap.const _ c_g) = (ofConst 0 n c_g).toLp
          from (toLp_ofConst 0 n c_g).symm,
        sphereHarmonicCoeff_ofConst_of_ne_zero 0 n c_g h0, sub_zero]
    rw [hv0_coeff, hg0_coeff]
    have hcg : Continuous (fun x ↦
        ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * g x) := continuous_const.mul hg
    have hspec := sphereHarmonicCoeff_gjms_shifted hodd ε hv hcg heq idx
    have hrhs_eq :
        sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ
          ⟨fun x ↦ ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * g x, hcg⟩) idx =
        gjmsSpectralWeight m n 0 * sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg) idx := by
      have hsmul : (⟨fun x ↦ ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * g x,
          hcg⟩ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) =
          gjmsSpectralWeight m n 0 • fg := by
        ext x
        simp only [fg, ContinuousMap.coe_mk, smul_apply, smul_eq_mul,
          gjmsSpectralWeight_zero_eq_half_sub_mul_gjmsQCurvature m hodd]
      rw [hsmul, map_smul, sphereHarmonicCoeff_smul]
    dsimp only [σ_n] at hrhs_eq
    rw [hrhs_eq] at hspec
    have h1ε : 0 < 1 - εStar := sub_pos.mpr hεStar
    have hμ0_ne : gjmsSpectralWeight m n 0 ≠ 0 := by
      rw [gjmsSpectralWeight_eq_gjmsPolyEigenvalue]
      exact gjmsPolyEigenvalue_ne_zero m hodd 0
    have hgap_sq : (1 - εStar) ^ 2 * (gjmsSpectralWeight m n 0) ^ 2 ≤
        (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) ^ 2 := by
      have hgap := (mul_le_mul_of_nonneg_left (abs_gjmsSpectralWeight_zero_le hodd idx.1)
        h1ε.le).trans (abs_gjmsSpectralWeight_sub_ge (m := m) hodd hε0 hε idx.1)
      have hsq := pow_le_pow_left₀ (mul_nonneg h1ε.le (abs_nonneg _)) hgap 2
      simpa only [mul_pow, sq_abs] using hsq
    have hmul_le : ((1 - εStar) ^ 2 * (gjmsSpectralWeight m n 0) ^ 2) *
          (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv) idx) ^ 2 ≤
        (gjmsSpectralWeight m n 0) ^ 2 *
          (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg) idx) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hgap_sq
        (sq_nonneg (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv) idx))
      have h2 : (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) ^ 2 *
            (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv) idx) ^ 2 =
          ((gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
            sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fv) idx) ^ 2 := by ring
      rw [h2, hspec] at h1
      exact h1.trans_eq (by ring)
    have hden_pos : 0 < (1 - εStar) ^ 2 * (gjmsSpectralWeight m n 0) ^ 2 :=
      mul_pos (sq_pos_of_pos h1ε) (sq_pos_of_ne_zero hμ0_ne)
    rw [show (1 / (1 - εStar)) ^ 2 *
          (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg) idx) ^ 2 =
        ((gjmsSpectralWeight m n 0) ^ 2 *
          (sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fg) idx) ^ 2) /
          ((1 - εStar) ^ 2 * (gjmsSpectralWeight m n 0) ^ 2) by
      field_simp [h1ε.ne', hμ0_ne]]
    exact (le_div_iff₀' hden_pos).mpr hmul_le

/-- Existential form of the uniform mean-free `L²(Sⁿ)` a priori contraction bound for the shifted
GJMS equation in odd dimension `n` with `0 ≤ ε ≤ εStar < 1`. -/
theorem exists_l2_sub_mean_le_of_gjms_shifted_eq {m n : ℕ} (hodd : Odd n)
    {εStar : ℝ} (hεStar : εStar < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ εStar →
        ∀ (v g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ),
          ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → Continuous g →
          (∀ x, gjmsOperator m n v x -
            ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * v x =
            ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) * g x) →
          ∀ c_g : ℝ,
            (∫ x, (v x - (∫ y, v y
                ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) /
                TauCeti.roundSphereVolume n) ^ 2
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) ≤
            C ^ 2 * ∫ x, (g x - c_g) ^ 2
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  ⟨1 / (1 - εStar), div_pos one_pos (sub_pos.mpr hεStar),
    fun _ hε0 hε _ _ hv hg heq c_g ↦
      l2_sub_mean_le_of_gjms_shifted_eq hodd hεStar hε0 hε hv hg heq c_g⟩

/-! ### Section 3: Harmonic polynomial derivative bounds and `H^s(Sⁿ) ↪ C^k(Sⁿ)` -/

/-- Every coordinate partial derivative of a degree-`d` homogeneous harmonic polynomial is a
homogeneous harmonic polynomial of degree `d - 1`. -/
theorem pderiv_mem_harmonicSubmodule {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) (i : Fin (n + 1)) :
    MvPolynomial.pderiv i p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d - 1) := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp ⊢
  refine ⟨hp.1.pderiv, ?_⟩
  rw [MvPolynomial.laplacian_apply]
  have hcomm : ∑ j : Fin (n + 1),
      MvPolynomial.pderiv j (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) =
      MvPolynomial.pderiv i (MvPolynomial.laplacian p) := by
    rw [MvPolynomial.laplacian_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_comm j i, MvPolynomial.pderiv_comm j i]
  rw [hcomm, hp.2, map_zero]

private lemma norm_mgradient_sphereEval_sq {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p.IsHomogeneous d) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖TauCeti.Manifold.mgradient (𝓡 n)
        (MvPolynomial.sphereEval p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) x‖ ^ 2 +
      (d : ℝ) ^ 2 * (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j) p) ^ 2 =
      ∑ j : Fin (n + 1),
        (MvPolynomial.eval (fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) k)
          (MvPolynomial.pderiv j p)) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let F : E → ℝ := fun y ↦ MvPolynomial.eval (fun j ↦ y j) p
  have hF_diff : DifferentiableAt ℝ F (x : E) :=
    (((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap p).contDiff
      (n := 1)).differentiable one_ne_zero) (x : E)
  let g : E := WithLp.toLp 2 fun j : Fin (n + 1) ↦ MvPolynomial.eval (fun k ↦ (x : E) k)
    (MvPolynomial.pderiv j p)
  have hfderiv (v : E) : fderiv ℝ F (x : E) v = ⟪g, v⟫ := by
    rw [MvPolynomial.fderiv_eval_euclidean_apply p (x : E) v, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g, mul_comm]
  have hgx : ⟪g, (x : E)⟫ = (d : ℝ) * F (x : E) := by
    rw [← hfderiv (x : E), ← nsmul_eq_mul]
    exact hF_diff.hasFDerivAt.apply_self_eq_nsmul_of_homogeneous fun t y ↦
      hp.eval_smul t (fun j ↦ y j)
  have hx1 : ⟪(x : E), (x : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have ht : g - ⟪g, (x : E)⟫ • (x : E) ∈ (ℝ ∙ (x : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, hx1, real_inner_comm]
    ring
  let u : TangentSpace (𝓡 n) x := (TauCeti.sphereTangentEquiv x).symm ⟨_, ht⟩
  have hu : mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x u = g - ⟪g, (x : E)⟫ • (x : E) := by
    rw [TauCeti.mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv,
      LinearIsometryEquiv.apply_symm_apply]
  have hcomp : (MvPolynomial.sphereEval p : sphere (0 : E) 1 → ℝ) = F ∘ Subtype.val := by
    ext q; exact MvPolynomial.sphereEval_apply p q
  have hgrad : TauCeti.Manifold.mgradient (𝓡 n)
      (MvPolynomial.sphereEval p : sphere (0 : E) 1 → ℝ) x = u := by
    refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
    rw [TauCeti.inner_tangentSpace_sphere, hu, hcomp,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hF_diff
        ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero),
      hfderiv, inner_sub_left, real_inner_smul_left,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]
  have hgrad_sq : ‖TauCeti.Manifold.mgradient (𝓡 n)
      (MvPolynomial.sphereEval p : sphere (0 : E) 1 → ℝ) x‖ ^ 2 = ‖g‖ ^ 2 - ⟪g, (x : E)⟫ ^ 2 := by
    rw [hgrad, TauCeti.norm_tangentSpace_sphere, hu, norm_sub_sq_real, norm_smul,
      norm_eq_of_mem_sphere x, real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hg_sq : ‖g‖ ^ 2 = ∑ j : Fin (n + 1),
      (MvPolynomial.eval (fun k ↦ (x : E) k) (MvPolynomial.pderiv j p)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g, Real.norm_eq_abs, sq_abs]
  rw [hgrad_sq, hgx, hg_sq]; ring

/-- **Spherical `L²` gradient estimate for harmonic polynomials**: for every homogeneous harmonic
polynomial `p` of degree `d` in `n + 1` variables and every coordinate `i`,
`∫_{Sⁿ} (∂_i p)² dσ_n ≤ d (2d + n - 1) ∫_{Sⁿ} p² dσ_n`. -/
theorem integral_pderiv_sq_le_of_mem_harmonicSubmodule {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) (i : Fin (n + 1)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j)
          (MvPolynomial.pderiv i p)) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ≤
      ((d : ℝ) * (2 * (d : ℝ) + (n : ℝ) - 1)) *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j) p) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hphom : p.IsHomogeneous d := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  have hP2 : ContMDiff (𝓡 n) 𝓘(ℝ) 2
      (MvPolynomial.sphereEval p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :=
    (MvPolynomial.contMDiff_sphereEval p).of_le (by simp)
  have hgrad_int :=
    TauCeti.Manifold.integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
      hP2 (.of_compactSpace _) fun x ↦
        MvPolynomial.laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule hp x
  rw [TauCeti.riemannianVolume_sphere_eq_toSphere] at hgrad_int
  have hpt :
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        ∑ j : Fin (n + 1),
          (MvPolynomial.eval (fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) k)
            (MvPolynomial.pderiv j p)) ^ 2) =
      fun x ↦
        ‖TauCeti.Manifold.mgradient (𝓡 n)
          (MvPolynomial.sphereEval p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) x‖ ^ 2 +
        (d : ℝ) ^ 2 *
          (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j) p) ^ 2 :=
    funext fun x ↦ (norm_mgradient_sphereEval_sq hphom x).symm
  have hcont_grad : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      ‖TauCeti.Manifold.mgradient (𝓡 n)
        (MvPolynomial.sphereEval p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) x‖ ^ 2 := by
    have h1 := TauCeti.Manifold.continuous_inner_mgradient (hP2.of_le (by norm_num))
      (hP2.of_le (by norm_num))
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hcont_p : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (d : ℝ) ^ 2 *
        (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j) p) ^ 2 := by
    have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (d : ℝ) ^ 2 * (MvPolynomial.sphereEval p x) ^ 2 :=
      continuous_const.mul ((MvPolynomial.sphereEval p).continuous.pow 2)
    simpa only [MvPolynomial.sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply] using h1
  have hgrad_intble := hcont_grad.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := σ_n)
  have hp_intble := hcont_p.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := σ_n)
  have hsum_int :
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (∑ j : Fin (n + 1),
          (MvPolynomial.eval (fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) k)
            (MvPolynomial.pderiv j p)) ^ 2) ∂σ_n =
      ((d : ℝ) * (2 * (d : ℝ) + (n : ℝ) - 1)) *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j) p) ^ 2 ∂σ_n := by
    rw [hpt, integral_add hgrad_intble hp_intble, integral_const_mul, hgrad_int]
    have hcoe : (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (MvPolynomial.sphereEval p x) ^ 2) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j) p) ^ 2 :=
      funext fun x ↦ by
        simp only [MvPolynomial.sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hcoe]; ring
  have hcont_i : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      (MvPolynomial.eval (fun j ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) j)
        (MvPolynomial.pderiv i p)) ^ 2 := by
    have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (MvPolynomial.sphereEval (MvPolynomial.pderiv i p) x) ^ 2 :=
      (MvPolynomial.sphereEval (MvPolynomial.pderiv i p)).continuous.pow 2
    simpa only [MvPolynomial.sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply] using h1
  rw [← hsum_int]
  refine integral_mono (hcont_i.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hpt.symm ▸ hgrad_intble.add hp_intble) fun x ↦ ?_
  exact Finset.single_le_sum
    (f := fun j ↦ (MvPolynomial.eval (fun k ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) k)
      (MvPolynomial.pderiv j p)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private def multiPderiv {n : ℕ} : ∀ {j : ℕ}, (Fin j → Fin (n + 1)) →
    MvPolynomial (Fin (n + 1)) ℝ → MvPolynomial (Fin (n + 1)) ℝ
  | 0, _, p => p
  | _ + 1, α, p => MvPolynomial.pderiv (α 0) (multiPderiv (Fin.tail α) p)

private lemma multiPderiv_mem_harmonicSubmodule {n d j : ℕ} (α : Fin j → Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) :
    multiPderiv α p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d - j) := by
  induction j generalizing d with
  | zero => simpa [multiPderiv] using hp
  | succ j ih =>
    simpa [multiPderiv, Nat.sub_sub, add_comm] using
      pderiv_mem_harmonicSubmodule (ih (Fin.tail α) hp) (α 0)

private lemma integral_multiPderiv_sq_le {n d j : ℕ} (α : Fin j → Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r)
          (multiPderiv α p)) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ≤
      (((n : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) ^ j *
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  induction j with
  | zero => simp [multiPderiv]
  | succ j ih =>
    have hstep := integral_pderiv_sq_le_of_mem_harmonicSubmodule
      (multiPderiv_mem_harmonicSubmodule (Fin.tail α) hp) (α 0)
    have hcoef : ((d - j : ℕ) : ℝ) * (2 * ((d - j : ℕ) : ℝ) + (n : ℝ) - 1) ≤
        ((n : ℝ) + 2) * ((d : ℝ) + 1) ^ 2 := by
      by_cases h0 : d - j = 0
      · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
      · have hd'_le : ((d - j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d j
        have hpos : (1 : ℝ) ≤ ((d - j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        have h2 : 2 * ((d - j : ℕ) : ℝ) + (n : ℝ) - 1 ≤ 2 * (d : ℝ) + (n : ℝ) := by linarith
        have hmul := mul_le_mul hd'_le h2 (by linarith) (Nat.cast_nonneg (α := ℝ) d)
        have hnd2 : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) ^ 2 := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) d, hn0, hnd2]
    have hint_nn : 0 ≤ ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r)
          (multiPderiv (Fin.tail α) p)) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := hstep.trans (mul_le_mul_of_nonneg_right hcoef hint_nn)
    have h2 := mul_le_mul_of_nonneg_left (ih (Fin.tail α))
      (show 0 ≤ ((n : ℝ) + 2) * ((d : ℝ) + 1) ^ 2 by positivity)
    exact (h1.trans h2).trans_eq (by rw [pow_succ']; ring)

private lemma contDiff_eval_euclidean {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ MvPolynomial.eval (fun r ↦ y r) p) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap p).contDiff

private lemma iteratedFDeriv_eval_euclidean {n j : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) (v : Fin j → EuclideanSpace ℝ (Fin (n + 1))) :
    iteratedFDeriv ℝ j
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ MvPolynomial.eval (fun r ↦ y r) p) x v =
      ∑ α : Fin j → Fin (n + 1),
        (∏ r : Fin j, v r (α r)) * MvPolynomial.eval (fun r ↦ x r) (multiPderiv α p) := by
  induction j generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    have huniq : (∑ α : Fin 0 → Fin (n + 1),
        (∏ r : Fin 0, v r (α r)) * MvPolynomial.eval (fun r ↦ x r) (multiPderiv α p)) =
        (∏ r : Fin 0, v r (Fin.elim0 r)) *
          MvPolynomial.eval (fun r ↦ x r) (multiPderiv Fin.elim0 p) :=
      Finset.sum_eq_single Fin.elim0 (fun α _ hne ↦ absurd (Subsingleton.elim α Fin.elim0) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [huniq]; simp [multiPderiv]
  | succ j ih =>
    have hdiff : DifferentiableAt ℝ
        (iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          MvPolynomial.eval (fun r ↦ y r) p)) x :=
      ((contDiff_eval_euclidean p).differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))) x
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hfun : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
          MvPolynomial.eval (fun r ↦ z r) p) y (Fin.tail v)) =
        fun y ↦ ∑ β : Fin j → Fin (n + 1),
          (∏ r : Fin j, v r.succ (β r)) * MvPolynomial.eval (fun r ↦ y r) (multiPderiv β p) :=
      funext fun y ↦ ih y (Fin.tail v)
    rw [hfun, fderiv_fun_sum fun β _ ↦
        ((contDiff_eval_euclidean (multiPderiv β p)).differentiable (by simp) x).const_mul _]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hterm (β : Fin j → Fin (n + 1)) :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (∏ r : Fin j, v r.succ (β r)) *
            MvPolynomial.eval (fun r ↦ y r) (multiPderiv β p)) x (v 0) =
        ∑ i : Fin (n + 1),
          (∏ r : Fin (j + 1), v r (Fin.cons (α := fun _ ↦ Fin (n + 1)) i β r)) *
            MvPolynomial.eval (fun r ↦ x r)
              (multiPderiv (Fin.cons (α := fun _ ↦ Fin (n + 1)) i β) p) := by
      rw [fderiv_const_mul ((contDiff_eval_euclidean (multiPderiv β p)).differentiable (by simp) x),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.fderiv_eval_euclidean_apply (multiPderiv β p) x (v 0), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, multiPderiv, Fin.tail_cons]
      ring
    simp_rw [hterm]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      (Equiv.prodComm (Fin j → Fin (n + 1)) (Fin (n + 1)) |>.trans
        (Fin.consEquiv fun _ : Fin (j + 1) ↦ Fin (n + 1))) _ _ fun ⟨β, i⟩ ↦ by
      simp [Fin.consEquiv]

private lemma abs_eval_le_norm_sphereEval_of_mem_closedBall {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℝ} (hp : p.IsHomogeneous d)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    |MvPolynomial.eval (fun r ↦ y r) p| ≤ ‖MvPolynomial.sphereEval p‖ := by
  have hy_norm : ‖y‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hy
  rcases eq_or_ne y 0 with rfl | hne
  · rcases d with _ | d
    · rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
      let u₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      have h0 : MvPolynomial.eval (fun r ↦ (0 : EuclideanSpace ℝ (Fin (n + 1))) r) p =
          MvPolynomial.sphereEval p u₀ := by
        rw [MvPolynomial.sphereEval_apply, hp, MvPolynomial.eval_C, MvPolynomial.eval_C]
      rw [h0]
      exact ContinuousMap.norm_coe_le_norm (MvPolynomial.sphereEval p) u₀
    · have hzero : MvPolynomial.eval (fun r ↦ (0 : EuclideanSpace ℝ (Fin (n + 1))) r) p = 0 := by
        simpa [zero_pow (Nat.succ_ne_zero d)] using hp.eval_smul 0 (fun _ : Fin (n + 1) ↦ (0 : ℝ))
      rw [hzero, abs_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hne
    let u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩
    have hy_eq : (fun r ↦ y r) = ‖y‖ • (fun r ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) r) := by
      ext r; simp [u, mul_inv_cancel_left₀ hpos.ne']
    rw [hy_eq, hp.eval_smul, abs_mul, abs_pow, abs_of_pos hpos]
    have hu_le : |MvPolynomial.eval (fun r ↦ (u : EuclideanSpace ℝ (Fin (n + 1))) r) p| ≤
        ‖MvPolynomial.sphereEval p‖ := by
      simpa only [Real.norm_eq_abs, MvPolynomial.sphereEval_apply, Algebra.algebraMap_self,
        RingHom.id_apply] using
        ContinuousMap.norm_coe_le_norm (MvPolynomial.sphereEval p) u
    exact (mul_le_mul (pow_le_one₀ hpos.le hy_norm) hu_le (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)

private lemma norm_sphereEval_le_of_mem_harmonicSubmodule {n d : ℕ}
    {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) :
    ‖MvPolynomial.sphereEval p‖ ≤
      Real.sqrt ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d) : ℝ) /
        TauCeti.roundSphereVolume n) *
        Real.sqrt (∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d :=
    ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp⟩
  have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp d Y
  have hvol_pos := TauCeti.roundSphereVolume_pos n
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  let ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))
  have hnu_sq : ‖ContinuousMap.toLp 2 ν ℝ (MvPolynomial.sphereEval p)‖ ^ 2 =
      (∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2 ∂σ_n) /
        TauCeti.roundSphereVolume n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint_nu : ∫ x, ⟪(ContinuousMap.toLp 2 ν ℝ (MvPolynomial.sphereEval p)) x,
        (ContinuousMap.toLp 2 ν ℝ (MvPolynomial.sphereEval p)) x⟫ ∂ν =
        ∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [(MvPolynomial.sphereEval p).coeFn_toLp (p := 2) (𝕜 := ℝ) ν] with x hx
      rw [hx]; simp [MvPolynomial.sphereEval_apply, sq]
    rw [hint_nu]
    have hsmul : ∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2
        ∂σ_n = TauCeti.roundSphereVolume n *
          ∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2 ∂ν := by
      dsimp only [σ_n]
      rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure n,
        integral_smul_measure, ENNReal.toReal_ofReal hvol_pos.le, smul_eq_mul]
    rw [hsmul, mul_div_cancel_left₀ _ hvol_pos.ne']
  have hnu_eq : ‖ContinuousMap.toLp 2 ν ℝ (MvPolynomial.sphereEval p)‖ =
      Real.sqrt ((∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2
        ∂σ_n) / TauCeti.roundSphereVolume n) := by
    rw [← hnu_sq, Real.sqrt_sq (norm_nonneg _)]
  change ‖MvPolynomial.sphereEval p‖ ≤ _ at hnik
  rw [hnu_eq, Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _)] at hnik
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  exact hnik.trans_eq (by ring)

/-- **Uniform ambient derivative bound for homogeneous harmonic polynomials on the closed unit
ball**: for `2 ≤ n` and `k : ℕ`, there exists `C > 0` such that for every degree `d`, every
`p ∈ harmonicSubmodule (Fin (n + 1)) ℝ d`, every `j ≤ k`, and every `y ∈ closedBall 0 1`,
`‖iteratedFDeriv ℝ j (eval · p) y‖ ≤ C * √((d + 1)^{2k + n - 1}) * ‖sphereEval p‖_{L²(Sⁿ)}`. -/
theorem exists_norm_iteratedFDeriv_eval_le_of_mem_harmonicSubmodule {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) {p : MvPolynomial (Fin (n + 1)) ℝ},
      p ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d →
      ∀ j ≤ k, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖iteratedFDeriv ℝ j
            (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ MvPolynomial.eval (fun r ↦ z r) p) y‖ ≤
          C * Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
            ‖ContinuousMap.toLp 2
              (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
              (MvPolynomial.sphereEval p)‖ := by
  obtain ⟨Cdim, hCdim, hdim⟩ := finrank_harmonicSubmodule_le hn
  have hvol_pos := TauCeti.roundSphereVolume_pos n
  let C : ℝ := ((n : ℝ) + 1) ^ k *
    Real.sqrt (Cdim * ((n : ℝ) + 2) ^ k / TauCeti.roundSphereVolume n)
  refine ⟨C, by positivity, fun d p hp j hj y hy ↦ ?_⟩
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hl2_eq : Real.sqrt (∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2 ∂σ_n) =
      ‖ContinuousMap.toLp 2 σ_n ℝ (MvPolynomial.sphereEval p)‖ := by
    have h1 := norm_toLp_sq_eq_integral_toSphere n (MvPolynomial.sphereEval p)
    have h2 : (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        (MvPolynomial.sphereEval p x) ^ 2) =
        fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2 :=
      funext fun x ↦ by
        simp only [MvPolynomial.sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← h2, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have hterm_le (α : Fin j → Fin (n + 1)) :
      ‖MvPolynomial.sphereEval (multiPderiv α p)‖ ≤
        Real.sqrt (Cdim * ((n : ℝ) + 2) ^ k / TauCeti.roundSphereVolume n) *
          Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
          ‖ContinuousMap.toLp 2 σ_n ℝ (MvPolynomial.sphereEval p)‖ := by
    have hmem := multiPderiv_mem_harmonicSubmodule α hp
    have h1 := norm_sphereEval_le_of_mem_harmonicSubmodule hmem
    have h2 := integral_multiPderiv_sq_le α hp
    have hdim_le : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d - j)) : ℝ) ≤
        Cdim * ((d : ℝ) + 1) ^ (n - 1) := by
      refine (hdim (d - j)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ (n - 1)) hCdim.le)
      have hsub : ((d - j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d j
      linarith
    have hfac_le : (((n : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) ^ j ≤
        ((n : ℝ) + 2) ^ k * ((d : ℝ) + 1) ^ (2 * k) := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hj)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by omega : 2 * j ≤ 2 * k))
        (by positivity) (by positivity)
    have hpow_eq : ((d : ℝ) + 1) ^ (n - 1) * ((d : ℝ) + 1) ^ (2 * k) =
        ((d : ℝ) + 1) ^ (2 * k + n - 1) := by
      rw [← pow_add, show n - 1 + 2 * k = 2 * k + n - 1 by omega]
    have hint_nn : 0 ≤ ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2 ∂σ_n :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hprod_le :
        ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d - j)) : ℝ) /
          TauCeti.roundSphereVolume n) *
          (∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r)
              (multiPderiv α p)) ^ 2 ∂σ_n) ≤
        (Cdim * ((n : ℝ) + 2) ^ k / TauCeti.roundSphereVolume n) *
          (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
          (∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2
            ∂σ_n) := by
      have ha := mul_le_mul (div_le_div_of_nonneg_right hdim_le hvol_pos.le) h2
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      have hb : (Cdim * ((d : ℝ) + 1) ^ (n - 1) / TauCeti.roundSphereVolume n) *
          ((((n : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) ^ j *
            ∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2 ∂σ_n) ≤
          (Cdim * ((d : ℝ) + 1) ^ (n - 1) / TauCeti.roundSphereVolume n) *
          (((n : ℝ) + 2) ^ k * ((d : ℝ) + 1) ^ (2 * k) *
            ∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r) p) ^ 2
              ∂σ_n) := by gcongr
      exact (ha.trans hb).trans_eq (by rw [← hpow_eq]; ring)
    have hcomb : ‖MvPolynomial.sphereEval (multiPderiv α p)‖ ≤
        Real.sqrt (((Module.finrank ℝ
            (MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ (d - j)) : ℝ) /
          TauCeti.roundSphereVolume n) *
          ∫ x, (MvPolynomial.eval (fun r ↦ (x : EuclideanSpace ℝ (Fin (n + 1))) r)
            (multiPderiv α p)) ^ 2 ∂σ_n) := by
      rw [Real.sqrt_mul (by positivity)]; exact h1
    exact (hcomb.trans (Real.sqrt_le_sqrt hprod_le)).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hl2_eq])
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [iteratedFDeriv_eval_euclidean, Real.norm_eq_abs]
  have hsum1 : |∑ α : Fin j → Fin (n + 1),
        (∏ r : Fin j, v r (α r)) * MvPolynomial.eval (fun r ↦ y r) (multiPderiv α p)| ≤
      ∑ α : Fin j → Fin (n + 1),
        (∏ r : Fin j, ‖v r‖) * ‖MvPolynomial.sphereEval (multiPderiv α p)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (α r))
      (abs_eval_le_norm_sphereEval_of_mem_closedBall
        (MvPolynomial.mem_harmonicSubmodule_iff.mp (multiPderiv_mem_harmonicSubmodule α hp)).1 hy)
      (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hsum2 : ∑ α : Fin j → Fin (n + 1),
        (∏ r : Fin j, ‖v r‖) * ‖MvPolynomial.sphereEval (multiPderiv α p)‖ ≤
      ((n : ℝ) + 1) ^ j *
        (Real.sqrt (Cdim * ((n : ℝ) + 2) ^ k / TauCeti.roundSphereVolume n) *
          Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
          ‖ContinuousMap.toLp 2 σ_n ℝ (MvPolynomial.sphereEval p)‖) *
        ∏ r : Fin j, ‖v r‖ := by
    refine (Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left (hterm_le α)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    ring
  have hpow_le : ((n : ℝ) + 1) ^ j ≤ ((n : ℝ) + 1) ^ k :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hj
  have hrest_nn : 0 ≤ Real.sqrt (Cdim * ((n : ℝ) + 2) ^ k / TauCeti.roundSphereVolume n) *
      Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
      ‖ContinuousMap.toLp 2 σ_n ℝ (MvPolynomial.sphereEval p)‖ := by positivity
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hrest_nn)
    (Finset.prod_nonneg fun r (_ : r ∈ Finset.univ) ↦ norm_nonneg (v r))
  exact (hsum1.trans hsum2).trans (by dsimp only [C]; linarith)

private def sphereCutoffBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def sphereRadialCutoff (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (sphereCutoffBump (‖x‖ ^ 2) / Real.sqrt (‖x‖ ^ 2)) • x

private lemma contDiff_sphereRadialCutoff (n : ℕ) :
    ContDiff ℝ ∞ (sphereRadialCutoff n) := by
  have hφ : ContDiff ℝ ∞ (fun t : ℝ ↦ sphereCutoffBump t / Real.sqrt t) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < 1 / 2
    · have hev : (fun s : ℝ ↦ sphereCutoffBump s / Real.sqrt s) =ᶠ[𝓝 t] 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        have hs' : s < 1 / 2 := mem_Iio.mp hs
        have hdist : sphereCutoffBump.rOut ≤ dist s 1 := by
          change (1 / 2 : ℝ) ≤ |s - 1|
          rw [abs_of_neg (by linarith)]; linarith
        simp [sphereCutoffBump.zero_of_le_dist hdist]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at ht
      exact sphereCutoffBump.contDiffAt.div
        (Real.contDiffAt_sqrt (by linarith)) (Real.sqrt_ne_zero'.mpr (by linarith))
  exact (hφ.comp (contDiff_norm_sq ℝ)).smul contDiff_id

private lemma sphereRadialCutoff_of_mem_sphere (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereRadialCutoff n (x : EuclideanSpace ℝ (Fin (n + 1))) = x := by
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere x
  have hb1 : sphereCutoffBump (1 : ℝ) = 1 :=
    sphereCutoffBump.one_of_mem_closedBall (by simp [sphereCutoffBump])
  simp [sphereRadialCutoff, hx1, hb1]

private lemma sphereRadialCutoff_mem_closedBall (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereRadialCutoff n x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_closedBall_zero_iff, sphereRadialCutoff, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    rw [Real.sqrt_sq hpos.le, abs_div, abs_of_nonneg sphereCutoffBump.nonneg, abs_of_pos hpos,
      div_mul_cancel₀ _ hpos.ne']
    exact sphereCutoffBump.le_one

private lemma iteratedFDeriv_eq_zero_of_eventuallyEq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : f =ᶠ[𝓝 x] 0) (j : ℕ) :
    iteratedFDeriv ℝ j f x = 0 := by
  suffices h : ∀ k : ℕ, iteratedFDeriv ℝ k f =ᶠ[𝓝 x] 0 from (h j).self_of_nhds
  intro k
  induction k with
  | zero => filter_upwards [hf] with y hy; ext v; simp [hy]
  | succ k ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    ext v
    rw [iteratedFDeriv_succ_apply_left, Filter.EventuallyEq.fderiv_eq hy]
    simp

private lemma exists_bound_iteratedFDeriv_sphereRadialCutoff (n k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ k, ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ‖iteratedFDeriv ℝ j (sphereRadialCutoff n) x‖ ≤ D ^ j := by
  have hex (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ‖iteratedFDeriv ℝ j (sphereRadialCutoff n) x‖ ≤ M := by
    have hcont : Continuous (iteratedFDeriv ℝ j (sphereRadialCutoff n)) :=
      (contDiff_sphereRadialCutoff n).continuous_iteratedFDeriv (by simp)
    obtain ⟨M, hM⟩ := (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin (n + 1))) 2).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ 2
    · exact (hM x (by simpa [mem_closedBall_zero_iff] using hx)).trans (le_max_left _ _)
    · push Not at hx
      have hev : sphereRadialCutoff n =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | 2 < ‖y‖} :=
          isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hx] with y (hy : 2 < ‖y‖)
        have hdist : sphereCutoffBump.rOut ≤ dist (‖y‖ ^ 2) 1 := by
          change (1 / 2 : ℝ) ≤ |‖y‖ ^ 2 - 1|
          have hsq : (4 : ℝ) < ‖y‖ ^ 2 := by nlinarith
          rw [abs_of_pos (by linarith)]; linarith
        simp [sphereRadialCutoff, sphereCutoffBump.zero_of_le_dist hdist]
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev j, norm_zero]
      exact le_max_right _ _
  choose M hM0 hM using hex
  let D : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), M j
  have hD1 : 1 ≤ D := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j := Finset.sum_nonneg fun j _ ↦ hM0 j
    dsimp [D]; linarith
  refine ⟨D, hD1, fun j hj x ↦ ?_⟩
  rcases j with _ | j
  · have hmem := sphereRadialCutoff_mem_closedBall n x
    rw [mem_closedBall_zero_iff] at hmem
    simpa [norm_iteratedFDeriv_zero] using hmem
  · have hMj : M (j + 1) ≤ D := by
      have hsingle := Finset.single_le_sum (f := M) (fun i _ ↦ hM0 i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      dsimp [D]; linarith
    have hDpow : D ≤ D ^ (j + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hD1 (Nat.succ_pos j)
    exact (hM (j + 1) x).trans (hMj.trans hDpow)

private lemma norm_sum_orthonormal_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (hv : Orthonormal ℝ v) (c : ι → ℝ) :
    ‖∑ j : ι, c j • v j‖ ^ 2 = ∑ j : ι, (c j) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  have hterm (k : ι) : ⟪c j • v j, c k • v k⟫ = if j = k then (c j) ^ 2 else 0 := by
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hjk : j = k
    · subst hjk; rw [real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one, ← sq]; simp
    · rw [hv.2 hjk, mul_zero, mul_zero]; simp [hjk]
  simp_rw [hterm]; simp

private def degBasisHarm (n : ℕ) (idx : SphereHarmonicIdx n) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) idx.1 :=
  ⟨(MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx).choose,
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx).choose_spec.1⟩

private lemma toLp_degBasisHarm (n : ℕ) (idx : SphereHarmonicIdx n) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (degBasisHarm n idx).val =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1)) idx :=
  (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (n + 1)) idx).choose_spec.2

private def degProjHarm (n d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 1)) d :=
  ∑ j : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
    sphereHarmonicCoeff n f ⟨d, j⟩ • degBasisHarm n ⟨d, j⟩

private lemma toLp_degProjHarm (n d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (degProjHarm n d f).val =
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        sphereHarmonicCoeff n f ⟨d, j⟩ •
          MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1)) ⟨d, j⟩ := by
  simp only [degProjHarm, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
    toLp_degBasisHarm]

private lemma norm_toLp_degProjHarm_sq (n d : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
        (degProjHarm n d f).val‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
        (sphereHarmonicCoeff n f ⟨d, j⟩) ^ 2 := by
  rw [toLp_degProjHarm]
  exact norm_sum_orthonormal_sq
    (fun j ↦ MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1)) ⟨d, j⟩)
    ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))).orthonormal.comp
      (fun j ↦ ⟨d, j⟩) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    (fun j ↦ sphereHarmonicCoeff n f ⟨d, j⟩)

/-- **Higher-order spherical Sobolev embedding `H^s(Sⁿ) ↪ C^k(Sⁿ)`**: for `2 ≤ n` and
`2 * k + n < 2 * s`, the continuous representative `toContinuous` of any `u ∈ SphereSobolevH s n`
is `k`-times continuously differentiable on the round sphere `Sⁿ`. -/
theorem contMDiff_toContinuous_of_sphereSobolevH {n k s : ℕ} (hn : 2 ≤ n)
    (hks : 2 * k + n < 2 * s) (u : SphereSobolevH s n) :
    ContMDiff (𝓡 n) 𝓘(ℝ) k (toContinuous hn (by omega : n < 2 * s) u) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let σ_n := (volume : Measure E).toSphere
  let poly : ℕ → MvPolynomial (Fin (n + 1)) ℝ := fun d ↦
    (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (degProjHarm n d u.toLp).property).choose
  have hpoly_mem (d : ℕ) : poly d ∈ MvPolynomial.harmonicSubmodule (Fin (n + 1)) ℝ d :=
    (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (degProjHarm n d u.toLp).property).choose_spec.1
  have hpoly_eval (d : ℕ) : MvPolynomial.sphereEval (poly d) = (degProjHarm n d u.toLp).val :=
    (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (degProjHarm n d u.toLp).property).choose_spec.2
  let f : ℕ → E → ℝ := fun d x ↦ MvPolynomial.eval (fun r ↦ sphereRadialCutoff n x r) (poly d)
  obtain ⟨C, hC, hpoly_bound⟩ := exists_norm_iteratedFDeriv_eval_le_of_mem_harmonicSubmodule hn k
  obtain ⟨D, hD1, hD⟩ := exists_bound_iteratedFDeriv_sphereRadialCutoff n k
  let K : ℝ := (Nat.factorial k : ℝ) * C * D ^ k
  have hK_nn : 0 ≤ K := by positivity
  let bound : ℕ → ℝ := fun d ↦
    K * ((((d : ℝ) + 1) ^ (2 * k + n - 1) / sphereSobolevWeight s n d) +
      sphereSobolevWeight s n d *
        ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖ ^ 2)
  have hbound_summ : Summable bound := by
    have h1 : Summable (fun d : ℕ ↦ ((d : ℝ) + 1) ^ (2 * k + n - 1) /
        sphereSobolevWeight s n d) := by
      have hbase : Summable (fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) + 1) ^ 2) :=
        ((summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).congr
          fun d ↦ by push_cast; rfl
      refine Summable.of_nonneg_of_le (fun d ↦ div_nonneg (by positivity)
        (sphereSobolevWeight_pos s n d).le) (fun d ↦ ?_) (hbase.mul_left ((2 : ℝ) ^ s))
      have hw := pow_le_two_pow_mul_sphereSobolevWeight (by omega : 1 ≤ n) s d
      have hpow_ge : ((d : ℝ) + 1) ^ (2 * k + n + 1) ≤ ((d : ℝ) + 1) ^ (2 * s) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by omega)
      have hden_pos : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
      have hsplit : ((d : ℝ) + 1) ^ (2 * k + n - 1) * ((d : ℝ) + 1) ^ 2 =
          ((d : ℝ) + 1) ^ (2 * k + n + 1) := by
        rw [← pow_add, show 2 * k + n - 1 + 2 = 2 * k + n + 1 by omega]
      rw [div_le_iff₀ (sphereSobolevWeight_pos s n d)]
      calc ((d : ℝ) + 1) ^ (2 * k + n - 1)
        _ = (1 / ((d : ℝ) + 1) ^ 2) * ((d : ℝ) + 1) ^ (2 * k + n + 1) := by
              rw [← hsplit]; field_simp [hden_pos.ne']
        _ ≤ (1 / ((d : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ s * sphereSobolevWeight s n d) :=
              mul_le_mul_of_nonneg_left (hpow_ge.trans hw) (by positivity)
        _ = (2 : ℝ) ^ s * (1 / ((d : ℝ) + 1) ^ 2) * sphereSobolevWeight s n d := by ring
    have h2 : Summable (fun d : ℕ ↦ sphereSobolevWeight s n d *
        ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖ ^ 2) :=
      (u.summable_weight.sigma' fun _ ↦ (hasSum_fintype _).summable).congr fun d ↦ by
        rw [tsum_fintype]; dsimp only
        rw [← Finset.mul_sum, norm_toLp_degProjHarm_sq]
    exact (h1.add h2).mul_left K
  have hcomp_bound (j : ℕ) (d : ℕ) (x : E) (hj : (j : ℕ∞) ≤ (k : ℕ∞)) :
      ‖iteratedFDeriv ℝ j (f d) x‖ ≤ bound d := by
    have hjk : j ≤ k := WithTop.coe_le_coe.mp hj
    let g : E → ℝ := fun y ↦ MvPolynomial.eval (fun r ↦ y r) (poly d)
    let C_d : ℝ := C * Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
      ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖
    have hg_bound : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (sphereRadialCutoff n x)‖ ≤ C_d := fun i hi ↦ by
      simpa only [g, C_d, hpoly_eval d] using
        hpoly_bound d (hpoly_mem d) i (hi.trans hjk) (sphereRadialCutoff n x)
          (sphereRadialCutoff_mem_closedBall n x)
    have hcomp := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
      ((contDiff_eval_euclidean (poly d)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_sphereRadialCutoff n).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      hg_bound (fun i _ hi ↦ hD i (hi.trans hjk) x)
    have hstep1 : (Nat.factorial j : ℝ) * C_d * D ^ j ≤ K *
        (Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
          ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖) := by
      have h1 := mul_le_mul
        (mul_le_mul_of_nonneg_right
          (show (Nat.factorial j : ℝ) ≤ (Nat.factorial k : ℝ) by
            exact_mod_cast Nat.factorial_le hjk)
          (by positivity : 0 ≤ C_d))
        (pow_le_pow_right₀ hD1 hjk) (by positivity) (by positivity)
      exact h1.trans_eq (by dsimp [K, C_d]; ring)
    have hamgm : Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
          ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖ ≤
        (((d : ℝ) + 1) ^ (2 * k + n - 1) / sphereSobolevWeight s n d) +
          sphereSobolevWeight s n d *
            ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖ ^ 2 := by
      set a : ℝ := Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1) / sphereSobolevWeight s n d)
      set b : ℝ := Real.sqrt (sphereSobolevWeight s n d) *
        ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖
      have hw_pos := sphereSobolevWeight_pos s n d
      have hab : Real.sqrt (((d : ℝ) + 1) ^ (2 * k + n - 1)) *
          ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖ = a * b := by
        dsimp only [a, b]
        rw [Real.sqrt_div (by positivity), ← mul_assoc,
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr hw_pos).ne']
      have ha_sq : a ^ 2 = ((d : ℝ) + 1) ^ (2 * k + n - 1) / sphereSobolevWeight s n d :=
        Real.sq_sqrt (div_nonneg (by positivity) hw_pos.le)
      have hb_sq : b ^ 2 = sphereSobolevWeight s n d *
          ‖ContinuousMap.toLp 2 σ_n ℝ (degProjHarm n d u.toLp).val‖ ^ 2 := by
        dsimp only [b]; rw [mul_pow, Real.sq_sqrt hw_pos.le]
      rw [hab, ← ha_sq, ← hb_sq]
      nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    exact hcomp.trans (hstep1.trans (mul_le_mul_of_nonneg_left hamgm hK_nn))
  have hF_smooth : ContDiff ℝ (k : ℕ∞) (fun x : E ↦ ∑' d : ℕ, f d x) :=
    contDiff_tsum
      (fun d ↦ ((contDiff_eval_euclidean (poly d)).comp
        (contDiff_sphereRadialCutoff n)).of_le (by simp))
      (fun _ _ ↦ hbound_summ) hcomp_bound
  let gCont : C(sphere (0 : E) 1, ℝ) := ⟨fun x ↦ ∑' d : ℕ, f d (x : E),
    hF_smooth.continuous.comp continuous_subtypeVal⟩
  have hnorm_le (d : ℕ) : ‖(degProjHarm n d u.toLp).val‖ ≤ bound d := by
    refine ContinuousMap.norm_le _ ((norm_nonneg _).trans (hcomp_bound 0 d 0 (by simp))) |>.mpr
      fun x ↦ ?_
    have h0 := hcomp_bound 0 d (x : E) (by simp)
    rw [norm_iteratedFDeriv_zero] at h0
    have hfx : f d (x : E) = (degProjHarm n d u.toLp).val x := by
      dsimp only [f]
      rw [sphereRadialCutoff_of_mem_sphere, ← hpoly_eval d, MvPolynomial.sphereEval_apply]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    simpa [hfx] using h0
  have hsumm_C : Summable (fun d : ℕ ↦ (degProjHarm n d u.toLp).val) :=
    Summable.of_norm_bounded hbound_summ hnorm_le
  have hgCont_eq : gCont = ∑' d : ℕ, (degProjHarm n d u.toLp).val := by
    ext x
    have heval : HasSum (fun d : ℕ ↦ (degProjHarm n d u.toLp).val x)
        ((∑' d : ℕ, (degProjHarm n d u.toLp).val) x) :=
      hsumm_C.hasSum.map (ContinuousMap.evalCLM ℝ x) (ContinuousMap.evalCLM ℝ x).continuous
    rw [← heval.tsum_eq]
    refine tsum_congr fun d ↦ ?_
    dsimp only [gCont, f]
    rw [sphereRadialCutoff_of_mem_sphere, ← hpoly_eval d, MvPolynomial.sphereEval_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have htoLp_eq : ContinuousMap.toLp 2 σ_n ℝ gCont = u.toLp := by
    let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (n + 1))
    have h1 : HasSum (fun d : ℕ ↦
        ∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
          sphereHarmonicCoeff n u.toLp ⟨d, j⟩ • b ⟨d, j⟩)
        (ContinuousMap.toLp 2 σ_n ℝ gCont) := by
      rw [hgCont_eq]
      exact (hsumm_C.hasSum.map (ContinuousMap.toLp 2 σ_n ℝ)
        (ContinuousMap.toLp 2 σ_n ℝ).continuous).congr_fun
        fun d ↦ (toLp_degProjHarm n d u.toLp).symm
    have h2 : HasSum (fun d : ℕ ↦
        ∑ j : Fin (Module.finrank ℝ
            (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (n + 1)) d)),
          sphereHarmonicCoeff n u.toLp ⟨d, j⟩ • b ⟨d, j⟩) u.toLp := by
      simpa only [sphereHarmonicCoeff_def] using
        (b.hasSum_repr u.toLp).sigma fun _ ↦ hasSum_fintype _
    exact h1.unique h2
  have hcont_eq : toContinuous hn (by omega : n < 2 * s) u = gCont :=
    toContinuous_eq_of_toLp_eq hn (by omega : n < 2 * s) htoLp_eq.symm
  rw [hcont_eq]
  change ContMDiff (𝓡 n) 𝓘(ℝ) (k : ℕ) ((fun x : E ↦ ∑' d : ℕ, f d x) ∘ Subtype.val)
  exact hF_smooth.contMDiff.comp contMDiff_coe_sphere

/-- **Smooth Sobolev embedding `⋂_s H^s(Sⁿ) ↪ C^∞(Sⁿ)`**: for `2 ≤ n`, any continuous function
`f : C(Sⁿ, ℝ)` belonging to `SphereSobolevH s n` for all `s : ℕ` is `C^∞(Sⁿ)`. -/
theorem contMDiff_infty_toContinuous_of_forall_sphereSobolevH {n : ℕ} (hn : 2 ≤ n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ))
    (hf : ∀ s : ℕ, ∃ u : SphereSobolevH s n,
      u.toLp = ContinuousMap.toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ f) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f := by
  rw [contMDiff_infty]
  intro k
  obtain ⟨u, hu⟩ := hf (k + n + 1)
  have hcont := contMDiff_toContinuous_of_sphereSobolevH hn
    (by omega : 2 * k + n < 2 * (k + n + 1)) u
  have heq := toContinuous_eq_of_toLp_eq hn (by omega : n < 2 * (k + n + 1)) hu
  simpa [heq] using hcont

/-! ### Section 4: Nonlinear `C^∞` elliptic bootstrap for shifted GJMS power equations -/

/-- **Nonlinear elliptic bootstrap on `Sⁿ`**: in supercritical odd dimension `3 ≤ n < 2m` with
`0 ≤ ε < 1`, any `u ∈ SphereSobolevH m n` whose continuous representative `v = toContinuous u` is
strictly positive and satisfies the spectral equation
`(μ_{m,n}(d) - ε μ_{m,n}(0)) û(d, j) = S (v^{-α})^̂(d, j)` for all `(d, j)` is smooth
(`ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v`) and solves the pointwise PDE
`P_{2m} v - ε ((n - 2m) / 2) Q_{2m} v = S v^{-α}` everywhere on `Sⁿ`. -/
theorem contMDiff_infty_and_gjmsEq_of_spectral_power_eq {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {ε α S : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u : SphereSobolevH m n)
    (hv_pos : ∀ x, 0 < toContinuous (by omega : 2 ≤ n) hnm u x)
    (hspec : ∀ idx : SphereHarmonicIdx n,
      (gjmsSpectralWeight m n idx.1 - ε * gjmsSpectralWeight m n 0) *
        sphereHarmonicCoeff n u.toLp idx =
      S * sphereHarmonicCoeff n
        (ContinuousMap.toLp 2
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere ℝ
          ⟨fun x ↦ (toContinuous (by omega : 2 ≤ n) hnm u x) ^ (-α),
            (toContinuous (by omega : 2 ≤ n) hnm u).continuous.rpow_const
              fun x ↦ Or.inl (hv_pos x).ne'⟩) idx) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x ↦ toContinuous (by omega : 2 ≤ n) hnm u x) ∧
      ∀ x, gjmsOperator m n (toContinuous (by omega : 2 ≤ n) hnm u) x -
        ε * ((((n : ℝ) - 2 * (m : ℝ)) / 2) * gjmsQCurvature m n) *
          toContinuous (by omega : 2 ≤ n) hnm u x =
        S * (toContinuous (by omega : 2 ≤ n) hnm u x) ^ (-α) := by
  let σ_n := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  let v : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    toContinuous (by omega : 2 ≤ n) hnm u
  let fCont : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    ⟨fun x ↦ (v x) ^ (-α), v.continuous.rpow_const fun x ↦ Or.inl (hv_pos x).ne'⟩
  have hv_toLp : ContinuousMap.toLp 2 σ_n ℝ v = u.toLp :=
    toLp_toContinuous_eq (by omega : 2 ≤ n) hnm u
  have hboot : ∀ k : ℕ, ∃ u_k : SphereSobolevH (2 * k + 2 * m) n, u_k.toLp = u.toLp := by
    intro k
    induction k with
    | zero =>
      let f₀ : SphereSobolevH 0 n :=
        ⟨ContinuousMap.toLp 2 σ_n ℝ fCont,
          by simpa only [sphereSobolevWeight_zero_left, one_mul] using
            summable_sq_sphereHarmonicCoeff n (ContinuousMap.toLp 2 σ_n ℝ fCont)⟩
      simpa only [Nat.mul_zero, zero_add] using
        exists_sphereSobolevH_add_two_mul_of_spectral_eq hodd hε0 hε1 u f₀ hspec
    | succ k ih =>
      rcases ih with ⟨u_k, hu_k⟩
      have hks : 2 * (2 * (k + 1)) + n < 2 * (2 * k + 2 * m) := by omega
      have hv_eq := toContinuous_eq_of_toLp_eq (by omega : 2 ≤ n)
        (by omega : n < 2 * (2 * k + 2 * m)) (hu_k.trans hv_toLp.symm)
      have hv_reg : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * (k + 1) : ℕ) (fun x ↦ v x) := by
        simpa [hv_eq] using contMDiff_toContinuous_of_sphereSobolevH (by omega : 2 ≤ n) hks u_k
      have hf_reg : ContMDiff (𝓡 n) 𝓘(ℝ) (2 * (k + 1) : ℕ) (fun x ↦ (v x) ^ (-α)) :=
        hv_reg.rpow_const_of_ne (fun x ↦ (hv_pos x).ne') (-α)
      let f_next : SphereSobolevH (2 * (k + 1)) n := ofContMDiff (k + 1) n hf_reg
      have hf_toLp : f_next.toLp = ContinuousMap.toLp 2 σ_n ℝ fCont := by
        dsimp only [f_next, fCont]; rw [toLp_ofContMDiff]
      exact exists_sphereSobolevH_add_two_mul_of_spectral_eq hodd hε0 hε1 u f_next
        (fun idx ↦ by rw [hf_toLp]; exact hspec idx)
  have hv_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun x ↦ v x) := by
    refine contMDiff_infty_toContinuous_of_forall_sphereSobolevH (by omega : 2 ≤ n) v fun s ↦ ?_
    obtain ⟨u_s, hu_s⟩ := hboot s
    exact ⟨inclOfLe (by omega : s ≤ 2 * s + 2 * m) u_s, by rw [toLp_inclOfLe, hu_s, hv_toLp]⟩
  refine ⟨hv_smooth, fun x ↦ ?_⟩
  let fPv : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    ⟨gjmsOperator m n v, (contMDiff_infty_gjmsOperator hv_smooth).continuous⟩
  let w : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    fPv - (ε * gjmsSpectralWeight m n 0) • v - S • fCont
  have hw_lp : ContinuousMap.toLp 2 σ_n ℝ w = 0 := by
    refine ext_sphereHarmonicCoeff fun idx ↦ ?_
    rw [sphereHarmonicCoeff_zero]
    dsimp only [w]
    rw [map_sub, map_sub, map_smul, map_smul, sphereHarmonicCoeff_sub, sphereHarmonicCoeff_sub,
      sphereHarmonicCoeff_smul, sphereHarmonicCoeff_smul,
      sphereHarmonicCoeff_gjmsOperator m n hv_smooth idx]
    have hv_lp' : ContinuousMap.toLp 2 σ_n ℝ ⟨fun x ↦ v x, hv_smooth.continuous⟩ = u.toLp :=
      hv_toLp
    rw [hv_lp', hv_toLp]
    have hsp := hspec idx
    dsimp only [v, fCont] at hsp ⊢
    linarith
  have hw_zero : w = 0 := by
    open MvPolynomial in
    exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) σ_n (hw_lp.trans (map_zero _).symm)
  have hwx := congrArg (fun f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) ↦ f x) hw_zero
  simp only [w, fPv, fCont, sub_apply, smul_apply, ContinuousMap.coe_mk,
    zero_apply, smul_eq_mul,
    gjmsSpectralWeight_zero_eq_half_sub_mul_gjmsQCurvature m hodd] at hwx
  dsimp only [v] at hwx
  linarith

end ConformalGeometry
