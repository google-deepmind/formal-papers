module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.HarmonicFormula

import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Laplace's Integral, Mehler–Heine Asymptotics, and the `S²` Small-Distance Limit

In ambient dimension `d = 3`, the normalized ultraspherical polynomial
`MvPolynomial.sphericalLegendrePoly 3 k` coincides with the classical Legendre polynomial
`Polynomial.jacobiPoly ℝ 0 0 k`. Applying the spherical slice Funk–Hecke formula on `S² ⊂ ℝ³` to the
real part of `(X 2 + i X 0) ^ k` yields Laplace's integral representation, from which we derive the
quantitative and uniform Mehler–Heine convergence `P_k(cos(w / k)) → J_0(w)` (`Real.besselJ 0 w`),
the alternating-series bound `Real.besselJ 0 4 < -1 / 3` and global infimum
`PaperLib.Real.besselJZeroOrderInf = sInf (Real.besselJ 0 '' Set.Ici 0) < -1 / 3`, Bernstein's
small-angle decay `|P_k(cos θ)| ≤ (k θ)^(-1 / 2)` on `(0, π / 2]`, the three-dimensional
small-distance ultraspherical limit `lim_{t ↑ 1} m_3(t) = PaperLib.Real.besselJZeroOrderInf`, and
de Oliveira Filho's strict small-distance jump `lim_{t ↑ 1} ϑ_μ(G(S², t)) > ϑ_μ(G(S², -1 / 3))` on
`S²`.

## Main declarations

* `PaperLib.MvPolynomial.sphericalLegendrePoly_three_eq_jacobiPoly`,
  `PaperLib.MvPolynomial.eval_sphericalLegendrePoly_three_eq_laplace`,
  `PaperLib.MvPolynomial.eval_cos_sphericalLegendrePoly_three_eq_laplace_two_pi`,
  `PaperLib.MvPolynomial.eval_cos_sphericalLegendrePoly_three_eq_laplace`: identification with
  `Polynomial.jacobiPoly ℝ 0 0` and Laplace's integral representations on `[0, 2π]` and `[0, π]`.
* `PaperLib.Real.besselJ_zero_eq_integral_cos_mul_cos`,
  `PaperLib.Real.besselJ_zero_eq_integral_cos_mul_cos_pi`:
  cosine-phase integral representations of `Real.besselJ 0`.
* `PaperLib.MvPolynomial.abs_eval_cos_div_sphericalLegendrePoly_three_sub_besselJ_le`,
  `PaperLib.MvPolynomial.tendstoUniformlyOn_sphericalLegendrePoly_three_cos_div`,
  `PaperLib.MvPolynomial.tendsto_sup_abs_sphericalLegendrePoly_three_sub_besselJ`: quantitative
  `O(w^2 / k)` error bound and Mehler–Heine uniform convergence to `Real.besselJ 0` on compact
  intervals.
* `PaperLib.Real.besselJZeroOrderInf`, `PaperLib.Real.bddBelow_image_besselJ_zero_Ici`,
  `PaperLib.Real.neg_one_le_besselJZeroOrderInf`, `PaperLib.Real.besselJZeroOrderInf_le`,
  `PaperLib.Real.besselJ_zero_four_lt_neg_one_third`,
  `PaperLib.Real.besselJZeroOrderInf_lt_neg_one_third`, `PaperLib.Real.besselJZeroOrderInf_neg`,
  `PaperLib.Real.one_fourth_lt_neg_besselJZeroOrderInf_div`: global infimum of `J_0` on `[0, ∞)` and
  strict separation below `-1 / 3`.
* `PaperLib.MvPolynomial.abs_eval_cos_sphericalLegendrePoly_three_le`,
  `PaperLib.MvPolynomial.tendsto_iInf_sphericalLegendrePoly_three_nhdsLT_one`,
  `PaperLib.MvPolynomial.tendsto_sphericalLegendreInf_three_nhdsLT_one`,
  `PaperLib.MvPolynomial.tendsto_neg_iInf_sphericalLegendrePoly_three_div_nhdsLT_one`: Bernstein's
  `(k θ)` tail estimate on `(0, π / 2]` and `t ↑ 1` limit of
  `PaperLib.MvPolynomial.sphericalLegendreInf 3`.
* Exact small-distance limits and strict inequality
  `ϑ_μ(G(S², -1 / 3)) < lim_{t ↑ 1} ϑ_μ(G(S², t))` in dimension `3`:
`PaperLib.SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_three_uniformSphereMeasure`,
  `PaperLib.SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_three_smul`,
  `PaperLib.SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_three_toSphere`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_three_neg_one_third_lt_lim`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_three_smul_neg_one_third_lt_lim`,
  and
`PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_three_toSphere_neg_one_third_lt_lim`
  (for `volume.toSphere`).

## References

* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ. **23**, Amer. Math. Soc.,
  Providence, RI, 1939, `doi:10.1090/coll/023`.
* C. Bachoc, G. Nebe, F. M. de Oliveira Filho, and F. Vallentin, *Lower bounds for measurable
  chromatic numbers*, Geom. Funct. Anal. **19** (2009), no. 3, 645–661,
  `doi:10.1007/s00039-009-0013-7`.
* F. M. de Oliveira Filho and F. Vallentin, *Fourier analysis, linear programming, and densities
  of distance avoiding sets in `ℝⁿ`*, J. Eur. Math. Soc. (JEMS) **12** (2010), no. 6, 1417–1428,
  `doi:10.4171/jems/236`.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer
  Monogr. Math., Springer, New York, 2013, `doi:10.1007/978-1-4614-6660-4`.
* K. Castillo, *A proof of the Szegő conjecture on Jacobi extrema*, arXiv:2608.01404 (2026)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat Topology


private lemma integral_zero_two_pi_comp_cos {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ϕ in (0 : ℝ)..(2 * Real.pi), f (Real.cos ϕ) =
      2 * ∫ ϕ in (0 : ℝ)..Real.pi, f (Real.cos ϕ) := by
  let g : ℝ → ℝ := fun ϕ ↦ f (Real.cos ϕ)
  have hg : Continuous g := hf.comp Real.continuous_cos
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  have hsym : ∫ ϕ in Real.pi..(2 * Real.pi), g ϕ = ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ := by
    have hsub := intervalIntegral.integral_comp_sub_left g (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    refine (intervalIntegral.integral_congr fun ϕ _ ↦ ?_).trans hsub
    dsimp only [g]
    rw [show 2 * Real.pi - ϕ = -ϕ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
  change ∫ ϕ in (0 : ℝ)..(2 * Real.pi), g ϕ = 2 * ∫ ϕ in (0 : ℝ)..Real.pi, g ϕ
  rw [hsplit, hsym, two_mul]

namespace PaperLib

namespace MvPolynomial

open _root_.MvPolynomial

section LaplaceAndLegendre

/-- In ambient dimension `3`, the normalized ultraspherical polynomial `sphericalLegendrePoly 3 k`
equals the classical Legendre polynomial `Polynomial.jacobiPoly ℝ 0 0 k`. -/
theorem sphericalLegendrePoly_three_eq_jacobiPoly (k : ℕ) :
    sphericalLegendrePoly 3 k = Polynomial.jacobiPoly ℝ 0 0 k := by
  have hhalf : ((3 : ℝ) - 2) / 2 = (1 / 2 : ℝ) := by norm_num
  have hjac := Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly (lam := 1 / 2) (by norm_num) k
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    show (k : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (k : ℝ) by ring,
    show (k : ℝ) + 1 / 2 - 1 / 2 = (k : ℝ) by ring,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, div_one, map_one, one_mul] at hjac
  rw [sphericalLegendrePoly_def, Nat.cast_ofNat, hhalf, hjac, Polynomial.eval_one_jacobiPoly,
    zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, inv_one, map_one, one_mul]

private def laplaceHarmonicPair : ℕ → MvPolynomial (Fin 3) ℝ × MvPolynomial (Fin 3) ℝ
  | 0 => (1, 0)
  | k + 1 =>
      let pq := laplaceHarmonicPair k
      (X 2 * pq.1 - X 0 * pq.2, X 2 * pq.2 + X 0 * pq.1)

private lemma laplaceHarmonicPair_eval (k : ℕ) (x : Fin 3 → ℝ) :
    _root_.MvPolynomial.eval x (laplaceHarmonicPair k).1 =
        (((x 2 : ℂ) + Complex.I * (x 0 : ℂ)) ^ k).re ∧
      _root_.MvPolynomial.eval x (laplaceHarmonicPair k).2 =
        (((x 2 : ℂ) + Complex.I * (x 0 : ℂ)) ^ k).im := by
  induction k with
  | zero => simp [laplaceHarmonicPair]
  | succ k ih =>
    simp only [laplaceHarmonicPair, map_sub, map_add, map_mul, eval_X, ih.1, ih.2, pow_succ',
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> ring

private lemma laplaceHarmonicPair_isHomogeneous (k : ℕ) :
    (laplaceHarmonicPair k).1.IsHomogeneous k ∧ (laplaceHarmonicPair k).2.IsHomogeneous k := by
  induction k with
  | zero =>
    exact ⟨isHomogeneous_one (Fin 3) ℝ, isHomogeneous_zero (Fin 3) ℝ 0⟩
  | succ k ih =>
    simp only [laplaceHarmonicPair]
    rw [show k + 1 = 1 + k by omega]
    exact ⟨((isHomogeneous_X ℝ (2 : Fin 3)).mul ih.1).sub
        ((isHomogeneous_X ℝ (0 : Fin 3)).mul ih.2),
      ((isHomogeneous_X ℝ (2 : Fin 3)).mul ih.2).add
        ((isHomogeneous_X ℝ (0 : Fin 3)).mul ih.1)⟩

private lemma laplaceHarmonicPair_cauchyRiemann (k : ℕ) :
    pderiv (1 : Fin 3) (laplaceHarmonicPair k).1 = 0 ∧
      pderiv (1 : Fin 3) (laplaceHarmonicPair k).2 = 0 ∧
      pderiv (2 : Fin 3) (laplaceHarmonicPair k).1 =
        pderiv (0 : Fin 3) (laplaceHarmonicPair k).2 ∧
      pderiv (0 : Fin 3) (laplaceHarmonicPair k).1 =
        -pderiv (2 : Fin 3) (laplaceHarmonicPair k).2 := by
  induction k with
  | zero => simp [laplaceHarmonicPair]
  | succ k ih =>
    obtain ⟨h1p, h1q, hcr1, hcr2⟩ := ih
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp only [laplaceHarmonicPair, map_sub, map_add, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne h20, pderiv_X_of_ne h02, pderiv_X_of_ne h21, pderiv_X_of_ne h01,
      h1p, h1q, hcr1, hcr2]
    refine ⟨by ring, by ring, by ring, by ring⟩

private lemma laplaceHarmonic_mem (k : ℕ) :
    (laplaceHarmonicPair k).1 ∈ harmonicSubmodule (Fin 3) ℝ k := by
  obtain ⟨h1p, _, hcr1, hcr2⟩ := laplaceHarmonicPair_cauchyRiemann k
  refine mem_harmonicSubmodule_iff.mpr ⟨(laplaceHarmonicPair_isHomogeneous k).1, ?_⟩
  rw [laplacian_apply, Fin.sum_univ_three, h1p, map_zero, add_zero, hcr1, hcr2, map_neg,
    pderiv_comm (0 : Fin 3) (2 : Fin 3)]
  abel

/-- **Laplace's integral representation on `[-1, 1]`**: for every `k : ℕ` and
`t ∈ Set.Icc (-1 : ℝ) 1`, `(sphericalLegendrePoly 3 k).eval t` equals the normalized circular mean
of `Re((t + i √(1 - t^2) cos ϕ)^k)` over `[0, 2π]`. -/
theorem eval_sphericalLegendrePoly_three_eq_laplace (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (sphericalLegendrePoly 3 k).eval t = (2 * Real.pi)⁻¹ *
      ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
        (((t : ℂ) + Complex.I * (Real.sqrt (1 - t ^ 2) * Real.cos ϕ)) ^ k).re := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let H : sphericalHarmonicSubmodule (Fin 3) k :=
    ⟨sphereEval (laplaceHarmonicPair k).1,
      sphereEval_mem_sphericalHarmonicSubmodule (laplaceHarmonic_mem k)⟩
  have hfh := integral_sphericalSliceSphere_harmonic (by decide : 3 ≤ 3) k H (sphereNorthPole 3) ht
  have hnorth : (H : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) (sphereNorthPole 3) = 1 := by
    change sphereEval (laplaceHarmonicPair k).1 (sphereNorthPole 3) = 1
    rw [sphereEval_apply, (laplaceHarmonicPair_eval k _).1]
    simp [coe_sphereNorthPole]
  rw [hnorth, mul_one] at hfh
  rw [← hfh, ← map_circleSphereHomeomorph_haarAddCircle]
  have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (H : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
        (sphericalSliceSphere (sphereNorthPole 3) ht u)) :=
    H.val.continuous.comp (continuous_sphericalSliceSphere (sphereNorthPole 3) ht)
  rw [integral_map circleSphereHomeomorph.measurable.aemeasurable hcont.aestronglyMeasurable,
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
    zero_add, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun ϕ _ ↦ ?_
  change sphereEval (laplaceHarmonicPair k).1
    (sphericalSliceSphere (sphereNorthPole 3) ht (circleSphereHomeomorph (ϕ : AddCircle _))) = _
  rw [sphereEval_apply, (laplaceHarmonicPair_eval k _).1]
  have hslice := coe_sphericalSliceSphere (sphereNorthPole 3) ht
    (circleSphereHomeomorph (ϕ : AddCircle (2 * Real.pi)))
  rw [sphereHouseholder_self, LinearIsometryEquiv.coe_refl, id_eq] at hslice
  have hc2 : (sphericalSliceSphere (sphereNorthPole 3) ht
      (circleSphereHomeomorph (ϕ : AddCircle (2 * Real.pi))) : EuclideanSpace ℝ (Fin 3)) 2 = t := by
    have hlast : (sphereEquatorialEmb 3
        (circleSphereHomeomorph (ϕ : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2))) 2 = 0 :=
      sphereEquatorialEmb_apply_last 3 _
    rw [hslice, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hlast, smul_zero, add_zero,
      coe_sphereNorthPole]
    simp [show (2 : Fin 3) = ⟨3 - 1, by omega⟩ from rfl]
  have hc0 : (sphericalSliceSphere (sphereNorthPole 3) ht
      (circleSphereHomeomorph (ϕ : AddCircle (2 * Real.pi))) : EuclideanSpace ℝ (Fin 3)) 0 =
      Real.sqrt (1 - t ^ 2) * Real.cos ϕ := by
    have hemb : (sphereEquatorialEmb 3
        (circleSphereHomeomorph (ϕ : AddCircle (2 * Real.pi)) :
          EuclideanSpace ℝ (Fin 2))) 0 = Real.cos ϕ := by
      rw [show (0 : Fin 3) = Fin.castLE (by omega) (0 : Fin 2) from rfl,
        sphereEquatorialEmb_apply_castLE, circleSphereHomeomorph_coe]
      rfl
    rw [hslice, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hemb, coe_sphereNorthPole]
    simp
  change ((((sphericalSliceSphere (sphereNorthPole 3) ht
      (circleSphereHomeomorph (ϕ : AddCircle (2 * Real.pi))) :
        EuclideanSpace ℝ (Fin 3)) 2 : ℂ) + Complex.I *
    (((sphericalSliceSphere (sphereNorthPole 3) ht
      (circleSphereHomeomorph (ϕ : AddCircle (2 * Real.pi))) :
        EuclideanSpace ℝ (Fin 3)) 0 : ℝ) : ℂ)) ^ k).re = _
  rw [hc2, hc0]
  push_cast
  rfl

/-- **Laplace's integral representation on `[0, 2π]`**: for every `k : ℕ` and `θ : ℝ`,
`(sphericalLegendrePoly 3 k).eval (Real.cos θ)` equals
`(2 * π)⁻¹ * ∫ ϕ in 0..(2 * π), Re((cos θ + i sin θ cos ϕ)^k)`. -/
theorem eval_cos_sphericalLegendrePoly_three_eq_laplace_two_pi (k : ℕ) (θ : ℝ) :
    (sphericalLegendrePoly 3 k).eval (Real.cos θ) = (2 * Real.pi)⁻¹ *
      ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
        (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos ϕ)) ^ k).re := by
  have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  rw [eval_sphericalLegendrePoly_three_eq_laplace k hcos_mem,
    show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    Real.sqrt_sq_eq_abs]
  congr 1
  refine intervalIntegral.integral_congr fun ϕ _ ↦ ?_
  rcases le_total 0 (Real.sin θ) with hsin | hsin
  · rw [abs_of_nonneg hsin]
  · rw [abs_of_nonpos hsin]
    have hconj : ((Real.cos θ : ℂ) + Complex.I * ((-Real.sin θ : ℝ) * Real.cos ϕ)) =
        starRingEnd ℂ ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos ϕ)) := by
      simp only [map_add, map_mul, Complex.ofReal_neg, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, ← map_pow, Complex.conj_re]

/-- **Laplace's integral representation on `[0, π]`**: for every `k : ℕ` and `θ : ℝ`,
`(sphericalLegendrePoly 3 k).eval (Real.cos θ)` equals
`π⁻¹ * ∫ ϕ in 0..π, Re((cos θ + i sin θ cos ϕ)^k)`. -/
theorem eval_cos_sphericalLegendrePoly_three_eq_laplace (k : ℕ) (θ : ℝ) :
    (sphericalLegendrePoly 3 k).eval (Real.cos θ) = Real.pi⁻¹ *
      ∫ ϕ in (0 : ℝ)..Real.pi,
        (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos ϕ)) ^ k).re := by
  rw [eval_cos_sphericalLegendrePoly_three_eq_laplace_two_pi]
  have hcont : Continuous (fun c : ℝ ↦
      (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * (c : ℂ))) ^ k).re) := by fun_prop
  have htwo := integral_zero_two_pi_comp_cos hcont
  push_cast at htwo ⊢
  rw [htwo]
  field_simp [Real.pi_ne_zero]

end LaplaceAndLegendre

end MvPolynomial

namespace Real

open _root_.Real
open scoped _root_.Real

section BesselIntegralAndInfimum

/-- **Zero-order Bessel cosine integral on `[0, 2π]`**:
`J_0(w) = (2 * π)⁻¹ * ∫ ϕ in 0..(2 * π), cos (w * cos ϕ)` for every `w : ℝ`. -/
theorem besselJ_zero_eq_integral_cos_mul_cos (w : ℝ) :
    besselJ 0 w = (2 * π)⁻¹ * ∫ ϕ in (0 : ℝ)..(2 * π), cos (w * cos ϕ) := by
  have hc := congrArg Complex.re (integral_exp_I_mul_cos_sub w 0)
  have hrhs : (2 * (π : ℂ) * (besselJ 0 w : ℂ)).re = 2 * π * besselJ 0 w := by
    have : (2 * (π : ℂ) * (besselJ 0 w : ℂ)) = ((2 * π * besselJ 0 w : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hlhs : (∫ ϕ in (0 : ℝ)..(2 * π),
      Complex.exp (Complex.I * (w : ℂ) * (cos (ϕ - 0) : ℂ))).re =
      ∫ ϕ in (0 : ℝ)..(2 * π), cos (w * cos ϕ) := by
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re
      ((by fun_prop : Continuous fun ϕ : ℝ ↦
        Complex.exp (Complex.I * (w : ℂ) * (cos (ϕ - 0) : ℂ))).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun ϕ _ ↦ ?_
    rw [sub_zero, RCLike.re_to_complex,
      show Complex.I * (w : ℂ) * (cos ϕ : ℂ) = ((w * cos ϕ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hrhs, hlhs] at hc
  field_simp [pi_ne_zero]
  linarith

/-- **Zero-order Bessel cosine integral on `[0, π]`**:
`J_0(w) = π⁻¹ * ∫ ϕ in 0..π, cos (w * cos ϕ)` for every `w : ℝ`. -/
theorem besselJ_zero_eq_integral_cos_mul_cos_pi (w : ℝ) :
    besselJ 0 w = π⁻¹ * ∫ ϕ in (0 : ℝ)..π, cos (w * cos ϕ) := by
  rw [besselJ_zero_eq_integral_cos_mul_cos,
    integral_zero_two_pi_comp_cos (f := fun c ↦ cos (w * c)) (by fun_prop)]
  field_simp [pi_ne_zero]

/-- The **global infimum of `Real.besselJ 0` on `[0, ∞)`**, defined as
`sInf (Real.besselJ 0 '' Set.Ici 0)`. -/
def besselJZeroOrderInf : ℝ :=
  sInf (besselJ 0 '' Set.Ici 0)

/-- Definitional unfolding of `PaperLib.Real.besselJZeroOrderInf`. -/
theorem besselJZeroOrderInf_def : besselJZeroOrderInf = sInf (besselJ 0 '' Set.Ici 0) := by
  rfl

/-- The image `Real.besselJ 0 '' Set.Ici 0` is bounded below (by `-1`). -/
theorem bddBelow_image_besselJ_zero_Ici : BddBelow (besselJ 0 '' Set.Ici 0) :=
  ⟨-1, by rintro _ ⟨z, _, rfl⟩; simpa using (abs_le.mp (abs_besselJ_natCast_le_one 0 z)).1⟩

/-- Lower bound `-1 ≤ PaperLib.Real.besselJZeroOrderInf`. -/
theorem neg_one_le_besselJZeroOrderInf : -1 ≤ besselJZeroOrderInf :=
  le_csInf ((Set.nonempty_Ici (a := (0 : ℝ))).image (besselJ 0))
    (by rintro _ ⟨z, _, rfl⟩; simpa using (abs_le.mp (abs_besselJ_natCast_le_one 0 z)).1)

/-- For every `0 ≤ z`, `PaperLib.Real.besselJZeroOrderInf ≤ Real.besselJ 0 z`. -/
theorem besselJZeroOrderInf_le {z : ℝ} (hz : 0 ≤ z) : besselJZeroOrderInf ≤ besselJ 0 z :=
  csInf_le bddBelow_image_besselJ_zero_Ici ⟨z, hz, rfl⟩

/-- Explicit negative bound `J_0(4) < -1 / 3` via alternating-series truncation at `m = 6`. -/
theorem besselJ_zero_four_lt_neg_one_third : besselJ 0 4 < -1 / 3 := by
  let a : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m / ((m ! : ℝ) ^ 2)
  have hsum : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * a m) (besselJ 0 4) := by
    refine (by simpa using hasSum_besselJ_natCast 0 4 : HasSum _ (besselJ 0 4)).congr_fun fun m ↦ ?_
    dsimp only [a]
    rw [show (4 : ℝ) / 2 = 2 by norm_num, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, sq]
    ring
  have htail := (hasSum_nat_add_iff' 7).mpr hsum
  have hinit : ∑ m ∈ Finset.range 7, (-1 : ℝ) ^ m * a m = -803 / 2025 := by
    norm_num [Finset.sum_range_succ, a, Nat.factorial]
  rw [hinit] at htail
  have ha_pos (m : ℕ) : 0 < a m := by
    dsimp only [a]; positivity
  have ha_dec {m : ℕ} (hm : 2 ≤ m) : a (m + 1) < a m := by
    have hm1 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hfac : a (m + 1) = a m * (4 / ((m : ℝ) + 1) ^ 2) := by
      dsimp only [a]
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hmf, hm1_ne]
    rw [hfac]
    exact mul_lt_of_lt_one_right (ha_pos m) ((div_lt_one (by positivity)).mpr (by nlinarith))
  let S : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range (2 * N), (-1 : ℝ) ^ (i + 7) * a (i + 7)
  have hS_step (N : ℕ) : S (N + 1) = S N + (-a (2 * N + 7) + a (2 * N + 8)) := by
    dsimp only [S]
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (-1 : ℝ) ^ (2 * N + 7) = -1 := by
      rw [show 2 * N + 7 = 2 * (N + 3) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    have heven : (-1 : ℝ) ^ (2 * N + 1 + 7) = 1 := by
      rw [show 2 * N + 1 + 7 = 2 * (N + 4) by omega, pow_mul, neg_one_sq, one_pow]
    rw [hodd, heven, show 2 * N + 1 + 7 = 2 * N + 8 by omega]; ring
  have hS_le_S1 : ∀ d : ℕ, S (d + 1) ≤ S 1 := by
    intro d; induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [hS_step (d + 1)]
      linarith [ha_dec (show 2 ≤ 2 * (d + 1) + 7 by omega)]
  have hS1_neg : S 1 < 0 := by
    rw [hS_step 0, show S 0 = 0 by simp [S]]
    linarith [ha_dec (show 2 ≤ 7 by omega)]
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ h ↦ by omega
  have hS_tend : Tendsto S atTop (𝓝 (besselJ 0 4 - -803 / 2025)) :=
    htail.tendsto_sum_nat.comp h2N
  have hlim_le : besselJ 0 4 - -803 / 2025 ≤ S 1 :=
    le_of_tendsto hS_tend (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN; exact hS_le_S1 d⟩)
  linarith [hS1_neg, hlim_le]

/-- Strict inequality `PaperLib.Real.besselJZeroOrderInf < -1 / 3`. -/
theorem besselJZeroOrderInf_lt_neg_one_third : besselJZeroOrderInf < -1 / 3 :=
  (besselJZeroOrderInf_le (by norm_num : (0 : ℝ) ≤ 4)).trans_lt besselJ_zero_four_lt_neg_one_third

/-- Strict negativity `PaperLib.Real.besselJZeroOrderInf < 0`. -/
theorem besselJZeroOrderInf_neg : besselJZeroOrderInf < 0 :=
  besselJZeroOrderInf_lt_neg_one_third.trans (by norm_num)

/-- Strict Lovász-theta ratio separation
`1 / 4 < -PaperLib.Real.besselJZeroOrderInf / (1 - PaperLib.Real.besselJZeroOrderInf)`. -/
theorem one_fourth_lt_neg_besselJZeroOrderInf_div :
    (1 / 4 : ℝ) < -besselJZeroOrderInf / (1 - besselJZeroOrderInf) := by
  have hlt := besselJZeroOrderInf_lt_neg_one_third
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

end BesselIntegralAndInfimum

end Real

namespace MvPolynomial

open _root_.MvPolynomial

section MehlerHeineAndSmallDistance

private lemma abs_sin_sub_self_le_half_sq (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 / 2 := by
  rcases le_or_gt |x| 3 with hx | hx
  · calc |Real.sin x - x| = |x - Real.sin x| := abs_sub_comm _ _
      _ ≤ |x| ^ 3 / 6 := Real.abs_sub_sin_le x
      _ ≤ 3 * |x| ^ 2 / 6 := by
          have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
          rw [this]; gcongr
      _ = x ^ 2 / 2 := by rw [sq_abs]; ring
  · calc |Real.sin x - x| ≤ |Real.sin x| + |x| := by
          simpa [sub_eq_add_neg] using abs_add_le (Real.sin x) (-x)
      _ ≤ 1 + |x| := by linarith [Real.abs_sin_le_one x]
      _ ≤ x ^ 2 / 2 := by rw [← sq_abs]; nlinarith

private lemma norm_pow_sub_pow_le_of_norm_le_one {z ζ : ℂ} (hz : ‖z‖ ≤ 1) (hζ : ‖ζ‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - ζ ^ k‖ ≤ (k : ℝ) * ‖z - ζ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : z ^ (k + 1) - ζ ^ (k + 1) = (z - ζ) * z ^ k + ζ * (z ^ k - ζ ^ k) := by ring
    calc ‖z ^ (k + 1) - ζ ^ (k + 1)‖
        ≤ ‖(z - ζ) * z ^ k‖ + ‖ζ * (z ^ k - ζ ^ k)‖ := hsplit ▸ norm_add_le _ _
      _ = ‖z - ζ‖ * ‖z‖ ^ k + ‖ζ‖ * ‖z ^ k - ζ ^ k‖ := by rw [norm_mul, norm_pow, norm_mul]
      _ ≤ ‖z - ζ‖ * 1 + 1 * ((k : ℝ) * ‖z - ζ‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _))
            (mul_le_mul hζ ih (norm_nonneg _) zero_le_one)
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - ζ‖ := by push_cast; ring

/-- **Quantitative Mehler–Heine error bound**: for every `1 ≤ k` and `w : ℝ`,
`|(sphericalLegendrePoly 3 k).eval (Real.cos (w / k)) - Real.besselJ 0 w| ≤ 2 * w ^ 2 / k`. -/
theorem abs_eval_cos_div_sphericalLegendrePoly_three_sub_besselJ_le {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    |(sphericalLegendrePoly 3 k).eval (Real.cos (w / (k : ℝ))) - Real.besselJ 0 w| ≤
      2 * w ^ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := w / (k : ℝ)
  let f : ℝ → ℝ := fun ϕ ↦
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos ϕ)) ^ k).re -
      Real.cos (w * Real.cos ϕ)
  have hf_bound (ϕ : ℝ) : |f ϕ| ≤ 2 * w ^ 2 / (k : ℝ) := by
    set c : ℝ := Real.cos ϕ
    have hc_le : |c| ≤ 1 := Real.abs_cos_le_one ϕ
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc_le]
    let z : ℂ := (Real.cos θ : ℂ) + Complex.I * ((Real.sin θ * c : ℝ) : ℂ)
    let ζ : ℂ := Complex.exp (((θ * c : ℝ) : ℂ) * Complex.I)
    have hzre : z.re = Real.cos θ := by
      dsimp only [z]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hzim : z.im = Real.sin θ * c := by
      dsimp only [z]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hz_norm : ‖z‖ ≤ 1 := by
      have hsq : ‖z‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ), hc_sq]
      nlinarith [norm_nonneg z]
    have hζ_norm : ‖ζ‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I (θ * c)).le
    have hζ_pow_re : (ζ ^ k).re = Real.cos (w * c) := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul, show (k : ℂ) * (((θ * c : ℝ) : ℂ) * Complex.I) =
          ((w * c : ℝ) : ℂ) * Complex.I by
        dsimp only [θ]; push_cast; field_simp [hkC], Complex.exp_ofReal_mul_I_re]
    have hre_diff : |z.re - ζ.re| ≤ θ ^ 2 := by
      have hζre : ζ.re = Real.cos (θ * c) := Complex.exp_ofReal_mul_I_re (θ * c)
      have h1 : 0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 :=
        ⟨sub_nonneg.mpr (Real.cos_le_one θ), by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]⟩
      have h2 : 0 ≤ 1 - Real.cos (θ * c) ∧ 1 - Real.cos (θ * c) ≤ (θ * c) ^ 2 / 2 :=
        ⟨sub_nonneg.mpr (Real.cos_le_one _),
          by linarith [Real.one_sub_sq_div_two_le_cos (x := θ * c)]⟩
      have htc : (θ * c) ^ 2 ≤ θ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg θ, hc_sq]
      rw [hzre, hζre]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him_diff : |z.im - ζ.im| ≤ θ ^ 2 := by
      have hζim : ζ.im = Real.sin (θ * c) := Complex.exp_ofReal_mul_I_im (θ * c)
      have hsplit : Real.sin θ * c - Real.sin (θ * c) =
          (Real.sin θ - θ) * c - (Real.sin (θ * c) - θ * c) := by ring
      have h1 : |(Real.sin θ - θ) * c| ≤ θ ^ 2 / 2 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_sin_sub_self_le_half_sq θ) hc_le (abs_nonneg _)
          (by positivity)).trans_eq (mul_one _)
      have h2 : |Real.sin (θ * c) - θ * c| ≤ θ ^ 2 / 2 :=
        (abs_sin_sub_self_le_half_sq (θ * c)).trans
          (by rw [mul_pow]; nlinarith [sq_nonneg θ, hc_sq])
      rw [hzim, hζim, hsplit]
      exact (abs_sub _ _).trans (by linarith)
    have hdiff_norm : ‖z - ζ‖ ≤ 2 * θ ^ 2 := by
      calc ‖z - ζ‖ ≤ |(z - ζ).re| + |(z - ζ).im| := Complex.norm_le_abs_re_add_abs_im (z - ζ)
        _ = |z.re - ζ.re| + |z.im - ζ.im| := by simp
        _ ≤ θ ^ 2 + θ ^ 2 := add_le_add hre_diff him_diff
        _ = 2 * θ ^ 2 := by ring
    have hf_eq : f ϕ = (z ^ k - ζ ^ k).re := by
      dsimp only [f, z, c]; push_cast; rw [Complex.sub_re, hζ_pow_re]
    calc |f ϕ| = |(z ^ k - ζ ^ k).re| := by rw [hf_eq]
      _ ≤ ‖z ^ k - ζ ^ k‖ := Complex.abs_re_le_norm _
      _ ≤ (k : ℝ) * ‖z - ζ‖ := norm_pow_sub_pow_le_of_norm_le_one hz_norm hζ_norm k
      _ ≤ (k : ℝ) * (2 * θ ^ 2) := mul_le_mul_of_nonneg_left hdiff_norm hk_pos.le
      _ = 2 * w ^ 2 / (k : ℝ) := by dsimp only [θ]; field_simp [hk_pos.ne']
  rw [eval_cos_sphericalLegendrePoly_three_eq_laplace_two_pi,
    Real.besselJ_zero_eq_integral_cos_mul_cos, ← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun ϕ : ℝ ↦
        (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos ϕ)) ^ k).re).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun ϕ : ℝ ↦ Real.cos (w * Real.cos ϕ)).intervalIntegrable _ _),
    abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hint : |∫ ϕ in (0 : ℝ)..(2 * Real.pi), f ϕ| ≤
      (2 * w ^ 2 / (k : ℝ)) * (2 * Real.pi) := by
    calc |∫ ϕ in (0 : ℝ)..(2 * Real.pi), f ϕ|
        ≤ ∫ ϕ in (0 : ℝ)..(2 * Real.pi), |f ϕ| :=
          intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * w ^ 2 / (k : ℝ)) :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            ((by fun_prop : Continuous f).abs.intervalIntegrable _ _)
            intervalIntegrable_const (fun ϕ _ ↦ hf_bound ϕ)
      _ = (2 * w ^ 2 / (k : ℝ)) * (2 * Real.pi) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  calc (2 * Real.pi)⁻¹ * |∫ ϕ in (0 : ℝ)..(2 * Real.pi), f ϕ|
      ≤ (2 * Real.pi)⁻¹ * ((2 * w ^ 2 / (k : ℝ)) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = 2 * w ^ 2 / (k : ℝ) := by field_simp [Real.pi_ne_zero]

/-- **Mehler–Heine's theorem** (uniform convergence on `[0, M]`): as `k → ∞`,
`w ↦ (sphericalLegendrePoly 3 k).eval (Real.cos (w / k))` converges uniformly on `Set.Icc 0 M` to
`Real.besselJ 0`. -/
theorem tendstoUniformlyOn_sphericalLegendrePoly_three_cos_div (M : ℝ) :
    TendstoUniformlyOn
      (fun (k : ℕ) (w : ℝ) ↦ (sphericalLegendrePoly 3 k).eval (Real.cos (w / (k : ℝ))))
      (Real.besselJ 0) atTop (Set.Icc 0 M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun k : ℕ ↦ 2 * max M 0 ^ 2 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, h0.eventually (gt_mem_nhds hε)] with k hk hkε w hw
  rw [Real.dist_eq, abs_sub_comm]
  have hw2 : w ^ 2 ≤ max M 0 ^ 2 :=
    pow_le_pow_left₀ hw.1 (hw.2.trans (le_max_left M 0)) 2
  exact (abs_eval_cos_div_sphericalLegendrePoly_three_sub_besselJ_le hk w).trans_lt
    ((div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k)).trans_lt hkε)

/-- **Mehler–Heine's theorem (`sSup` form)**: for `0 ≤ M`,
`sup_{w ∈ [0, M]} |(sphericalLegendrePoly 3 k).eval (cos (w / k)) - J_0(w)| → 0` as `k → ∞`. -/
theorem tendsto_sup_abs_sphericalLegendrePoly_three_sub_besselJ {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun k : ℕ ↦ sSup ((fun w : ℝ ↦
      |(sphericalLegendrePoly 3 k).eval (Real.cos (w / (k : ℝ))) - Real.besselJ 0 w|) ''
        Set.Icc 0 M)) atTop (𝓝 0) := by
  have hne : (Set.Icc (0 : ℝ) M).Nonempty := ⟨0, le_rfl, hM⟩
  have hJ0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have h0 : Tendsto (fun k : ℕ ↦ 2 * M ^ 2 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) ?_ h0
  · have hcont : Continuous (fun w : ℝ ↦
        |(sphericalLegendrePoly 3 k).eval (Real.cos (w / (k : ℝ))) - Real.besselJ 0 w|) := by
      fun_prop
    exact le_trans (abs_nonneg _)
      (le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn) ⟨0, ⟨le_rfl, hM⟩, rfl⟩)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw2 : w ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hw.1 hw.2 2
    exact (abs_eval_cos_div_sphericalLegendrePoly_three_sub_besselJ_le hk w).trans
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k))

/-- **Bernstein's small-angle bound for `sphericalLegendrePoly 3`**: for `1 ≤ k` and
`θ ∈ Set.Ioc 0 (π / 2)`,
`|(sphericalLegendrePoly 3 k).eval (Real.cos θ)| ≤ (k * θ) ^ (-(1 / 2))`. -/
theorem abs_eval_cos_sphericalLegendrePoly_three_le {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    |(sphericalLegendrePoly 3 k).eval (Real.cos θ)| ≤ ((k : ℝ) * θ) ^ (-(1 / 2 : ℝ)) := by
  rw [sphericalLegendrePoly_three_eq_jacobiPoly]
  have hθ_Icc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.trans (half_le_self Real.pi_pos.le)⟩
  have hbern := Polynomial.sin_rpow_half_mul_abs_legendre_le_bernstein hk hθ_Icc
  have hjord : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ.1.le hθ.2
  have hc_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  have hsin_lb : Real.sqrt (2 / Real.pi) * θ ^ (1 / 2 : ℝ) ≤ Real.sin θ ^ (1 / 2 : ℝ) := by
    calc Real.sqrt (2 / Real.pi) * θ ^ (1 / 2 : ℝ)
        = (2 / Real.pi * θ) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (div_pos two_pos Real.pi_pos).le hθ.1.le, Real.sqrt_eq_rpow]
      _ ≤ Real.sin θ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg (div_pos two_pos Real.pi_pos).le hθ.1.le) hjord
            (by norm_num)
  have hmul : Real.sqrt (2 / Real.pi) *
      (θ ^ (1 / 2 : ℝ) * |(Polynomial.jacobiPoly ℝ 0 0 k).eval (Real.cos θ)|) ≤
      Real.sqrt (2 / Real.pi) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsin_lb (abs_nonneg _)).trans hbern
  have hcancel := le_of_mul_le_mul_left hmul hc_pos
  have hθ_inv_pos : 0 < θ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hθ.1 _
  have hprod := mul_le_mul_of_nonneg_left hcancel hθ_inv_pos.le
  have hlhs : θ ^ (-(1 / 2 : ℝ)) *
      (θ ^ (1 / 2 : ℝ) * |(Polynomial.jacobiPoly ℝ 0 0 k).eval (Real.cos θ)|) =
      |(Polynomial.jacobiPoly ℝ 0 0 k).eval (Real.cos θ)| := by
    rw [← mul_assoc, ← Real.rpow_add hθ.1, neg_add_cancel, Real.rpow_zero, one_mul]
  have hrhs : θ ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-1 / 2 : ℝ) = ((k : ℝ) * θ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, mul_comm,
      ← Real.mul_rpow (Nat.cast_nonneg k) hθ.1.le]
  rwa [hlhs, hrhs] at hprod

private lemma tendsto_arccos_nhdsLT_one : Tendsto Real.arccos (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.arccos
    (by simpa using (Real.continuous_arccos.tendsto 1).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (ht : _ < 1) ↦ Real.arccos_pos.mpr ht)

private lemma tendsto_eval_cos_floor_div_nhdsGT_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun θ : ℝ ↦ (sphericalLegendrePoly 3 ⌊z / θ⌋₊).eval (Real.cos θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.besselJ 0 z)) := by
  let w : ℝ → ℝ := fun θ ↦ (⌊z / θ⌋₊ : ℝ) * θ
  have hw_tend : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hz hε)] with θ hθ
    have hθ_pos : 0 < θ := hθ.1
    have hle : w θ ≤ z := by
      dsimp only [w]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos hz hθ_pos).le) hθ_pos.le).trans_eq
        (div_mul_cancel₀ z hθ_pos.ne')
    have hgt : z - θ < w θ := by
      have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (z / θ)) hθ_pos
      rw [div_mul_cancel₀ z hθ_pos.ne', add_mul, one_mul] at hlt
      dsimp only [w]; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hθ.2.trans_le (min_le_right z ε)],
      by linarith [hθ_pos, hθ.2.trans_le (min_le_right z ε)]⟩
  have hJ0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hJ_tend : Tendsto (fun θ : ℝ ↦ Real.besselJ 0 (w θ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.besselJ 0 z)) :=
    (hJ0.tendsto z).comp hw_tend
  have herr_tend : Tendsto (fun θ : ℝ ↦
      (sphericalLegendrePoly 3 ⌊z / θ⌋₊).eval (Real.cos θ) - Real.besselJ 0 (w θ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlin : Tendsto (fun θ : ℝ ↦ 2 * z * θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id'.mpr nhdsWithin_le_nhds :
        Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul (2 * z))
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioo_mem_nhdsGT hz] with θ hθ
    have hk1 : 1 ≤ ⌊z / θ⌋₊ := Nat.floor_pos.mpr ((one_lt_div hθ.1).mpr hθ.2).le
    have hk_ne : (⌊z / θ⌋₊ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
    have hθ_eq : θ = w θ / (⌊z / θ⌋₊ : ℝ) := by dsimp only [w]; field_simp [hk_ne]
    have hw_le : w θ ≤ z :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos hz hθ.1).le) hθ.1.le).trans_eq
        (div_mul_cancel₀ z hθ.1.ne')
    rw [Real.norm_eq_abs]
    calc |(sphericalLegendrePoly 3 ⌊z / θ⌋₊).eval (Real.cos θ) - Real.besselJ 0 (w θ)|
        = |(sphericalLegendrePoly 3 ⌊z / θ⌋₊).eval (Real.cos (w θ / (⌊z / θ⌋₊ : ℝ))) -
            Real.besselJ 0 (w θ)| := by rw [← hθ_eq]
      _ ≤ 2 * (w θ) ^ 2 / (⌊z / θ⌋₊ : ℝ) :=
          abs_eval_cos_div_sphericalLegendrePoly_three_sub_besselJ_le hk1 (w θ)
      _ = 2 * w θ * θ := by dsimp only [w]; field_simp [hk_ne]
      _ ≤ 2 * z * θ := by nlinarith [hθ.1]
  simpa using herr_tend.add hJ_tend

/-- **Three-dimensional small-distance ultraspherical limit**: as `t ↑ 1` (`𝓝[<] 1`),
`⨅ k : ℕ, (sphericalLegendrePoly 3 (k + 1)).eval t` converges to
`Real.besselJZeroOrderInf = sInf (Real.besselJ 0 '' Set.Ici 0)`. -/
theorem tendsto_iInf_sphericalLegendrePoly_three_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ ⨅ k : ℕ, (sphericalLegendrePoly 3 (k + 1)).eval t)
      (𝓝[<] (1 : ℝ)) (𝓝 Real.besselJZeroOrderInf) := by
  set β : ℝ := Real.besselJZeroOrderInf
  have hβ_neg : β < 0 := Real.besselJZeroOrderInf_neg
  have hnegβ : 0 < -β := neg_pos.mpr hβ_neg
  have hbdd_t {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      BddBelow (Set.range fun k : ℕ ↦ (sphericalLegendrePoly 3 (k + 1)).eval t) :=
    ⟨-1, by rintro _ ⟨k, rfl⟩; exact
      (abs_le.mp (abs_eval_sphericalLegendrePoly_le_one (by decide : 3 ≤ 3) (k + 1) ht)).1⟩
  refine tendsto_order.mpr ⟨fun b' hb' ↦ ?_, fun b' hb' ↦ ?_⟩
  · let ε : ℝ := min ((β - b') / 2) (-β / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hp : 0 < 2 / (-β) := div_pos two_pos hnegβ
    let M : ℝ := (2 / (-β)) ^ 2
    have hM_pos : 0 < M := sq_pos_of_pos hp
    have hM_rpow : M ^ (-(1 / 2 : ℝ)) = -β / 2 := by
      dsimp only [M]
      rw [← Real.rpow_natCast (2 / (-β)) 2, ← Real.rpow_mul hp.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_div]
    let K₀ : ℕ := ⌈2 * M ^ 2 / ε⌉₊ + 1
    have hK₀_pos : 1 ≤ K₀ := Nat.le_add_left 1 _
    have hK₀_err : 2 * M ^ 2 / (K₀ : ℝ) ≤ ε := by
      have hK_ge : 2 * M ^ 2 / ε ≤ (K₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      exact (div_le_iff₀ (Nat.cast_pos.mpr hK₀_pos)).mpr
        ((div_le_iff₀ hε_pos).mp hK_ge |>.trans_eq (mul_comm _ _))
    have hfin_pos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.Ico 1 K₀,
        0 ≤ (sphericalLegendrePoly 3 k).eval (Real.cos θ) := by
      rw [Finset.eventually_all]
      intro k _
      have hcont : Continuous (fun θ : ℝ ↦ (sphericalLegendrePoly 3 k).eval (Real.cos θ)) :=
        (sphericalLegendrePoly 3 k).continuous.comp Real.continuous_cos
      have h0 : (sphericalLegendrePoly 3 k).eval (Real.cos 0) = 1 := by
        rw [Real.cos_zero, eval_sphericalLegendrePoly_one (by decide : 3 ≤ 3) k]
      filter_upwards [(hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        |>.eventually (h0 ▸ Ioi_mem_nhds zero_lt_one)] with θ hθ using le_of_lt hθ
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
      tendsto_arccos_nhdsLT_one.eventually (Ioc_mem_nhdsGT Real.pi_div_two_pos),
      tendsto_arccos_nhdsLT_one.eventually hfin_pos] with t ht hθ_mem hθ_fin
    set θ : ℝ := Real.arccos t
    have hcosθ : Real.cos θ = t := Real.cos_arccos ht.1.le ht.2.le
    have hlb : β - ε ≤ ⨅ k : ℕ, (sphericalLegendrePoly 3 (k + 1)).eval t := by
      refine le_ciInf fun k ↦ ?_
      rw [← hcosθ]
      set n : ℕ := k + 1
      have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
      by_cases htail : M ≤ (n : ℝ) * θ
      · have hbern := (abs_eval_cos_sphericalLegendrePoly_three_le hn1 hθ_mem).trans
          ((Real.rpow_le_rpow_of_nonpos hM_pos htail (by norm_num)).trans_eq hM_rpow)
        linarith [(abs_le.mp hbern).1]
      · push Not at htail
        by_cases hlarge : K₀ ≤ n
        · set w : ℝ := (n : ℝ) * θ
          have hw_nn : 0 ≤ w := mul_nonneg (Nat.cast_nonneg n) hθ_mem.1.le
          have hθ_div : θ = w / (n : ℝ) := by
            dsimp only [w]; field_simp [(Nat.cast_pos.mpr hn1).ne']
          have hw2 : w ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ hw_nn htail.le 2
          have herr : |(sphericalLegendrePoly 3 n).eval (Real.cos θ) - Real.besselJ 0 w| ≤ ε := by
            rw [hθ_div]
            exact (abs_eval_cos_div_sphericalLegendrePoly_three_sub_besselJ_le hn1 w).trans
              ((div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hK₀_pos)
                (Nat.cast_le.mpr hlarge)).trans
                ((div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg K₀)).trans hK₀_err))
          have hJ_lb : β ≤ Real.besselJ 0 w := Real.besselJZeroOrderInf_le hw_nn
          linarith [(abs_le.mp herr).1]
        · push Not at hlarge
          have hnn := hθ_fin n (Finset.mem_Ico.mpr ⟨hn1, hlarge⟩)
          linarith
    have hε_le : ε ≤ (β - b') / 2 := min_le_left _ _
    linarith
  · have hex_pos : ∃ z > 0, Real.besselJ 0 z < b' := by
      obtain ⟨y, ⟨z₀, hz₀, rfl⟩, hy_lt⟩ :=
        (csInf_lt_iff Real.bddBelow_image_besselJ_zero_Ici
          ((Set.nonempty_Ici (a := (0 : ℝ))).image (Real.besselJ 0))).mp hb'
      rcases eq_or_lt_of_le (show 0 ≤ z₀ from hz₀) with rfl | hz_pos
      · rw [Real.besselJ_zero_zero] at hy_lt
        exact ⟨4, by norm_num, Real.besselJ_zero_four_lt_neg_one_third.trans (by linarith)⟩
      · exact ⟨z₀, hz_pos, hy_lt⟩
    obtain ⟨z, hz_pos, hz_lt⟩ := hex_pos
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
      tendsto_arccos_nhdsLT_one.eventually (Ioo_mem_nhdsGT hz_pos),
      tendsto_arccos_nhdsLT_one.eventually
        ((tendsto_eval_cos_floor_div_nhdsGT_zero hz_pos).eventually (Iio_mem_nhds hz_lt))]
      with t ht hθ_mem hP_lt
    set θ : ℝ := Real.arccos t
    have hcosθ : Real.cos θ = t := Real.cos_arccos ht.1.le ht.2.le
    have hk1 : 1 ≤ ⌊z / θ⌋₊ := Nat.floor_pos.mpr ((one_lt_div hθ_mem.1).mpr hθ_mem.2).le
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk1
    calc (⨅ k : ℕ, (sphericalLegendrePoly 3 (k + 1)).eval t)
        ≤ (sphericalLegendrePoly 3 (m + 1)).eval t := ciInf_le (hbdd_t ⟨ht.1.le, ht.2.le⟩) m
      _ = (sphericalLegendrePoly 3 ⌊z / θ⌋₊).eval (Real.cos θ) := by rw [← hm, hcosθ]
      _ < b' := hP_lt

/-- Small-distance limit `lim_{t ↑ 1} sphericalLegendreInf 3 t = Real.besselJZeroOrderInf` on
`S²`. -/
theorem tendsto_sphericalLegendreInf_three_nhdsLT_one :
    Tendsto (sphericalLegendreInf 3) (𝓝[<] (1 : ℝ)) (𝓝 Real.besselJZeroOrderInf) := by
  rw [show sphericalLegendreInf 3 = fun t ↦ ⨅ k : ℕ, (sphericalLegendrePoly 3 (k + 1)).eval t from
    funext (sphericalLegendreInf_def 3)]
  exact tendsto_iInf_sphericalLegendrePoly_three_nhdsLT_one

/-- Small-distance limit of the Lovász-theta rational transform `-m_3(t) / (1 - m_3(t))` as
`t ↑ 1` in dimension `3`. -/
theorem tendsto_neg_iInf_sphericalLegendrePoly_three_div_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ -(⨅ k : ℕ, (sphericalLegendrePoly 3 (k + 1)).eval t) /
        (1 - ⨅ k : ℕ, (sphericalLegendrePoly 3 (k + 1)).eval t))
      (𝓝[<] (1 : ℝ))
      (𝓝 (-Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf))) := by
  have hne : 1 - Real.besselJZeroOrderInf ≠ 0 := by linarith [Real.besselJZeroOrderInf_neg]
  exact tendsto_iInf_sphericalLegendrePoly_three_nhdsLT_one.neg.div
    (tendsto_const_nhds.sub tendsto_iInf_sphericalLegendrePoly_three_nhdsLT_one) hne

end MehlerHeineAndSmallDistance

end MvPolynomial

namespace SimpleGraph

section ThreeDimSmallDistanceJump


/-- **Small-distance limit of `compactLovaszTheta` on `S²`** for `uniformSphereMeasure`:
`lim_{t ↑ 1} ϑ_σ(G(S², t)) = -inf_{z ≥ 0} J_0(z) / (1 - inf_{z ≥ 0} J_0(z))`. -/
theorem tendsto_compactLovaszTheta_sphericalDistanceGraph_three_uniformSphereMeasure :
    Tendsto
      (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
      (𝓝[<] (1 : ℝ))
      (𝓝 (-Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf))) := by
  refine MvPolynomial.tendsto_neg_iInf_sphericalLegendrePoly_three_div_nhdsLT_one.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  rw [compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure (by decide : 3 ≤ 3)
    ⟨ht.1.le, ht.2⟩, MvPolynomial.sphericalLegendreInf_def]

/-- **Small-distance limit of `compactLovaszTheta` on `S²`** for positive scalar multiples
`μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`). -/
theorem tendsto_compactLovaszTheta_sphericalDistanceGraph_three_smul {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Set.univ *
        (-Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf)))) := by
  refine (tendsto_compactLovaszTheta_sphericalDistanceGraph_three_uniformSphereMeasure.const_mul
    ((ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Set.univ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  rw [compactLovaszTheta_sphericalDistanceGraph_smul (by decide : 3 ≤ 3) ⟨ht.1.le, ht.2⟩ hc,
    compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure (by decide : 3 ≤ 3)
      ⟨ht.1.le, ht.2⟩]

/-- **Small-distance limit of `compactLovaszTheta` on `S²`** for polar surface measure
`volume.toSphere`. -/
theorem tendsto_compactLovaszTheta_sphericalDistanceGraph_three_toSphere :
    Tendsto
      (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3)))))
      (𝓝[<] (1 : ℝ))
      (𝓝 (MvPolynomial.sphereSurfaceArea 3 *
        (-Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf)))) := by
  refine (tendsto_compactLovaszTheta_sphericalDistanceGraph_three_uniformSphereMeasure.const_mul
    (MvPolynomial.sphereSurfaceArea 3)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  rw [compactLovaszTheta_sphericalDistanceGraph_toSphere (by decide : 3 ≤ 3) ⟨ht.1.le, ht.2⟩,
    compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure (by decide : 3 ≤ 3)
      ⟨ht.1.le, ht.2⟩]

/-- **De Oliveira Filho's strict three-dimensional jump** on `S²` (`uniformSphereMeasure`):
`ϑ_σ(G(S², -1 / 3)) = 1 / 4 < lim_{t ↑ 1} ϑ_σ(G(S², t))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_three_neg_one_third_lt_lim :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = 1 / 4 ∧
      limUnder (𝓝[<] (1 : ℝ))
        (fun t : ℝ ↦
          compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
        -Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf) ∧
      compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3))
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) <
        limUnder (𝓝[<] (1 : ℝ))
          (fun t : ℝ ↦
            compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
              (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) := by
  have hval :
      compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) = 1 / 4 := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using
      compactLovaszTheta_sphericalDistanceGraph_neg_inv_dim (d := 3) (by decide)
  have hlim : limUnder (𝓝[<] (1 : ℝ))
      (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
      -Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf) :=
    tendsto_compactLovaszTheta_sphericalDistanceGraph_three_uniformSphereMeasure.limUnder_eq
  exact ⟨hval, hlim, by rw [hval, hlim]; exact Real.one_fourth_lt_neg_besselJZeroOrderInf_div⟩

/-- **De Oliveira Filho's strict three-dimensional jump** on `S²` for any positive scalar multiple
`μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`):
`ϑ_μ(G(S², -1 / 3)) = μ.real Set.univ / 4 < lim_{t ↑ 1} ϑ_μ(G(S², t))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_three_smul_neg_one_third_lt_lim {c : ℝ}
    (hc : 0 < c) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3))
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Set.univ / 4 ∧
      limUnder (𝓝[<] (1 : ℝ))
        (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
          (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) =
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Set.univ *
          (-Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf)) ∧
      compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3))
          (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) <
        limUnder (𝓝[<] (1 : ℝ))
          (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
            (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) := by
  set μ := ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hμ_pos : 0 < μ.real Set.univ := by
    dsimp only [μ]
    rw [measureReal_ennreal_smul_apply, probReal_univ, mul_one]
    exact ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  have hval :
      compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3)) μ =
        μ.real Set.univ / 4 := by
    simpa [μ, show (3 : ℝ) + 1 = 4 by norm_num] using
      compactLovaszTheta_sphericalDistanceGraph_neg_inv_dim_smul (d := 3) (by decide) hc
  have hlim : limUnder (𝓝[<] (1 : ℝ))
      (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t) μ) =
      μ.real Set.univ * (-Real.besselJZeroOrderInf / (1 - Real.besselJZeroOrderInf)) :=
    (tendsto_compactLovaszTheta_sphericalDistanceGraph_three_smul hc).limUnder_eq
  refine ⟨hval, hlim, ?_⟩
  rw [hval, hlim, div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left Real.one_fourth_lt_neg_besselJZeroOrderInf_div hμ_pos

/-- **De Oliveira Filho's strict three-dimensional jump** on `S²` for polar surface measure
`volume.toSphere`:
`ϑ_{volume.toSphere}(G(S², -1 / 3)) < lim_{t ↑ 1} ϑ_{volume.toSphere}(G(S², t))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_three_toSphere_neg_one_third_lt_lim :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) (-1 / 3))
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3)))) <
      limUnder (𝓝[<] (1 : ℝ))
        (fun t : ℝ ↦ compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin 3)) t)
          (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3))))) := by
  rw [_root_.MvPolynomial.toSphere_eq_smul_uniformSphereMeasure (by decide : 1 ≤ 3)]
  exact (compactLovaszTheta_sphericalDistanceGraph_three_smul_neg_one_third_lt_lim
    (_root_.MvPolynomial.sphereSurfaceArea_pos (by decide : 1 ≤ 3))).2.2

end ThreeDimSmallDistanceJump

end SimpleGraph

end PaperLib
