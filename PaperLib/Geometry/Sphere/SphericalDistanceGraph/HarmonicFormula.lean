module

public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.Basic
public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.SliceFunkHecke

import Mathlib.MeasureTheory.Integral.Prod

/-!
# De Oliveira Filho's Harmonic Formula and Classical Spherical Configurations

Combining the compact Lovász theta framework with the spherical Poisson approximate identity and
the slice Funk–Hecke formula on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`3 ≤ d`), this
module establishes de Oliveira Filho's ultraspherical harmonic formula for the compact Lovász theta
number of spherical distance graphs together with its classical geometric specializations:

1. **Ultraspherical infimum (`PaperLib.MvPolynomial.sphericalLegendreInf`)**: for `3 ≤ d` and
   `t ∈ [-1, 1)`, the infimum `m_d(t) = ⨅ k : ℕ, (sphericalLegendrePoly d (k + 1)).eval t` over
   positive harmonic degrees satisfies `-1 ≤ m_d(t) < 0`.
2. **De Oliveira Filho's harmonic formula**: for `3 ≤ d` and `t ∈ [-1, 1)`,
   `PaperLib.SimpleGraph.compactLovaszTheta` applied to
   `PaperLib.SimpleGraph.sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t` and
   `σ = uniformSphereMeasure` equals `-m_d(t) / (1 - m_d(t))`, with rescaled forms for positive
   multiples `ENNReal.ofReal c • σ`, `c • σ`, and polar surface measure `volume.toSphere`.
3. **Classical spherical configurations**: exact evaluations at the antipodal inner product
   `t = -1` (`ϑ_σ = 1 / 2`), the orthogonality inner product `t = 0` (`ϑ_σ = 1 / d`, yielding
   Witsenhausen's measurable independence bound `σ.real I ≤ 1 / d`), and the regular `d`-simplex
   inner product `t = -1 / d` (`ϑ_σ = 1 / (d + 1)`).

## Main declarations

* `PaperLib.MvPolynomial.sphericalLegendreInf`,
  `PaperLib.MvPolynomial.sphericalLegendreInf_eq_sInf_Ici`,
  `PaperLib.MvPolynomial.bddBelow_range_sphericalLegendrePoly_succ`,
  `PaperLib.MvPolynomial.sphericalLegendreInf_le`,
  `PaperLib.MvPolynomial.le_sphericalLegendreInf`,
  `PaperLib.MvPolynomial.neg_one_le_sphericalLegendreInf`,
  `PaperLib.MvPolynomial.sphericalLegendreInf_neg`.
* `PaperLib.MvPolynomial.eval_sphericalLegendrePoly_neg_one`,
  `PaperLib.MvPolynomial.sphericalLegendreInf_neg_one`,
  `PaperLib.MvPolynomial.sphericalLegendreInf_zero`,
  `PaperLib.MvPolynomial.sphericalLegendreInf_neg_inv_dim`.
* `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_ennreal_smul`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_smul`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_smul_eq_mul`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_toSphere`.
* `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_neg_one`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_neg_one_smul`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_zero`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_zero_smul`,
  `PaperLib.SimpleGraph.uniformSphereMeasure_real_le_inv_dim_of_isIndepSet_zero`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_neg_inv_dim`,
  `PaperLib.SimpleGraph.compactLovaszTheta_sphericalDistanceGraph_neg_inv_dim_smul`.

## References

* C. Bachoc, G. Nebe, F. M. de Oliveira Filho, and F. Vallentin, *Lower bounds for measurable
  chromatic numbers*, Geom. Funct. Anal. **19** (2009), no. 3, 645–661,
  `doi:10.1007/s00039-009-0013-7`.
* F. M. de Oliveira Filho and F. Vallentin, *Fourier analysis, linear programming, and densities
  of distance avoiding sets in `ℝⁿ`*, J. Eur. Math. Soc. (JEMS) **12** (2010), no. 6, 1417–1428,
  `doi:10.4171/jems/236`.
* K. Castillo, *A proof of the Szegő conjecture on Jacobi extrema*, arXiv:2608.01404 (2026)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Nat Topology

namespace PaperLib

open _root_.MvPolynomial

namespace MvPolynomial


/-! ### Ultraspherical infimum over positive degrees -/

section UltrasphericalInfimum

/-- The **ultraspherical infimum** `m_d(t) = inf_{k ≥ 1} P_k^(d)(t)` of the normalized spherical
Legendre polynomials of positive degree `k + 1` at `t : ℝ`. -/
def sphericalLegendreInf (d : ℕ) (t : ℝ) : ℝ :=
  ⨅ k : ℕ, (sphericalLegendrePoly d (k + 1)).eval t

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalLegendreInf`. -/
theorem sphericalLegendreInf_def (d : ℕ) (t : ℝ) :
    sphericalLegendreInf d t = ⨅ k : ℕ, (sphericalLegendrePoly d (k + 1)).eval t :=
  (rfl)

/-- `PaperLib.MvPolynomial.sphericalLegendreInf d t` agrees with the `sInf` of
`k ↦ (sphericalLegendrePoly d k).eval t` over `Set.Ici 1`. -/
theorem sphericalLegendreInf_eq_sInf_Ici (d : ℕ) (t : ℝ) :
    sphericalLegendreInf d t =
      sInf ((fun k : ℕ ↦ (sphericalLegendrePoly d k).eval t) '' Set.Ici 1) := by
  rw [sphericalLegendreInf_def, iInf]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, Set.mem_Ici]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.le_add_left 1 k, hk⟩,
    fun ⟨k, hk, hy⟩ ↦ ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩⟩

/-- For `3 ≤ d` and `t ∈ [-1, 1]`, the range `k ↦ (sphericalLegendrePoly d (k + 1)).eval t` is
bounded below. -/
theorem bddBelow_range_sphericalLegendrePoly_succ {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    BddBelow (Set.range fun k : ℕ ↦ (sphericalLegendrePoly d (k + 1)).eval t) :=
  ⟨-1, by
    rintro _ ⟨k, rfl⟩
    exact (abs_le.mp (abs_eval_sphericalLegendrePoly_le_one hd (k + 1) ht)).1⟩

/-- For `3 ≤ d`, `t ∈ [-1, 1]`, and `1 ≤ k`,
`sphericalLegendreInf d t ≤ (sphericalLegendrePoly d k).eval t`. -/
theorem sphericalLegendreInf_le {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    sphericalLegendreInf d t ≤ (sphericalLegendrePoly d k).eval t := by
  rw [sphericalLegendreInf_def, show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm]
  exact ciInf_le (bddBelow_range_sphericalLegendrePoly_succ hd ht) (k - 1)

/-- Greatest-lower-bound property of `sphericalLegendreInf`: if `c` bounds
`(sphericalLegendrePoly d k).eval t` from below for every `k ≥ 1`, then
`c ≤ sphericalLegendreInf d t`. -/
theorem le_sphericalLegendreInf (d : ℕ) (t : ℝ) {c : ℝ}
    (hc : ∀ k ≥ 1, c ≤ (sphericalLegendrePoly d k).eval t) :
    c ≤ sphericalLegendreInf d t := by
  rw [sphericalLegendreInf_def]
  exact le_ciInf fun k ↦ hc (k + 1) (Nat.le_add_left 1 k)

/-- For `3 ≤ d` and `t ∈ [-1, 1]`, `-1 ≤ sphericalLegendreInf d t`. -/
theorem neg_one_le_sphericalLegendreInf {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    -1 ≤ sphericalLegendreInf d t :=
  le_sphericalLegendreInf d t fun k _ ↦
    (abs_le.mp (abs_eval_sphericalLegendrePoly_le_one hd k ht)).1

/-- Strict negativity of the ultraspherical infimum: for `3 ≤ d` and `t ∈ [-1, 1)`,
`sphericalLegendreInf d t < 0`. -/
theorem sphericalLegendreInf_neg {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    sphericalLegendreInf d t < 0 := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero (d - 1) := ⟨by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  set x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := sphereNorthPole d
  set y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    sphericalSliceSphere x htIcc (sphereNorthPole (d - 1))
  have hxy : ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = t :=
    inner_sphericalSliceSphere x htIcc (sphereNorthPole (d - 1))
  by_contra! hnonneg
  have hge1 : ∀ r ∈ Set.Ico (0 : ℝ) 1, 1 ≤ spherePoissonKernel d r x y := by
    intro r hr
    have hsum := hasSum_spherePoissonKernel hd hr x y
    have hnonneg_term : ∀ l : ℕ, 0 ≤ r ^ l * zonalHarmonicKernel d l (x, y) := by
      intro l
      rcases l with _ | k
      · simp [zonalHarmonicKernel_apply, zonalHarmonic_zero]
      · have hz := congrArg (fun K : C(_, ℝ) ↦ K (x, y))
          (zonalHarmonicKernel_eq_finrank_smul_sphericalLegendreKernel hd (k + 1))
        simp only [smul_apply, smul_eq_mul, sphericalLegendreKernel_apply, hxy] at hz
        rw [hz]
        have hpk : 0 ≤ (sphericalLegendrePoly d (k + 1)).eval t :=
          hnonneg.trans (sphericalLegendreInf_le hd htIcc (Nat.le_add_left 1 k))
        exact mul_nonneg (pow_nonneg hr.1 _) (mul_nonneg (Nat.cast_nonneg _) hpk)
    have hle := le_hasSum hsum 0 fun l _ ↦ hnonneg_term l
    simpa [zonalHarmonicKernel_apply, zonalHarmonic_zero] using hle
  have hden_pos : 0 < (1 - 2 * (1 : ℝ) * t + (1 : ℝ) ^ 2) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by linarith [ht.2]) _
  have htend : Tendsto (fun r : ℝ ↦ spherePoissonKernel d r x y) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simp_rw [spherePoissonKernel_def, hxy]
    have hcont : ContinuousAt
        (fun r : ℝ ↦ (1 - r ^ 2) / (1 - 2 * r * t + r ^ 2) ^ ((d : ℝ) / 2)) 1 :=
      ContinuousAt.div (by fun_prop)
        (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith [ht.2]))) hden_pos.ne'
    have hval :
        (1 - (1 : ℝ) ^ 2) / (1 - 2 * (1 : ℝ) * t + (1 : ℝ) ^ 2) ^ ((d : ℝ) / 2) = 0 := by simp
    exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), spherePoissonKernel d r x y < 1 :=
    (tendsto_order.mp htend).2 1 zero_lt_one
  obtain ⟨r, hrlt, hrIoo⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  linarith [hge1 r ⟨hrIoo.1.le, hrIoo.2⟩]

end UltrasphericalInfimum

/-! ### Classical evaluations of `sphericalLegendreInf` -/

section ClassicalInfima

/-- Value of `sphericalLegendrePoly d k` at `-1` (`3 ≤ d`): `P_k^(d)(-1) = (-1)^k`. -/
@[simp, grind =]
theorem eval_sphericalLegendrePoly_neg_one {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    (sphericalLegendrePoly d k).eval (-1) = (-1 : ℝ) ^ k := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos := Polynomial.eval_one_gegenbauerPoly_pos (by linarith : 0 < ((d : ℝ) - 2) / 2) k
  rw [eval_sphericalLegendrePoly_eq_div, Polynomial.gegenbauerPoly_eval_neg,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Antipodal ultraspherical infimum (`3 ≤ d`): `sphericalLegendreInf d (-1) = -1`. -/
@[simp]
theorem sphericalLegendreInf_neg_one {d : ℕ} (hd : 3 ≤ d) :
    sphericalLegendreInf d (-1) = -1 := by
  have ht : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  refine le_antisymm ?_ (neg_one_le_sphericalLegendreInf hd ht)
  simpa [sphericalLegendrePoly_one hd] using sphericalLegendreInf_le hd ht (le_refl 1)

private lemma eval_sphericalLegendrePoly_add_two_zero {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    (sphericalLegendrePoly d (k + 2)).eval 0 =
      -(((k : ℝ) + 1) / ((k : ℝ) + (d : ℝ) - 1)) * (sphericalLegendrePoly d k).eval 0 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let lam : ℝ := ((d : ℝ) - 2) / 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hrec0 := Polynomial.eval_gegenbauerPoly_recurrence ℝ lam k 0
  have hc0 : (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 0 =
      -(((k : ℝ) + 2 * lam) / ((k : ℝ) + 2)) * (Polynomial.gegenbauerPoly ℝ lam k).eval 0 := by
    field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]
    linarith
  have hstep1 (n : ℕ) : (Polynomial.gegenbauerPoly ℝ lam (n + 1)).eval 1 =
      (((n : ℝ) + 2 * lam) / ((n : ℝ) + 1)) * (Polynomial.gegenbauerPoly ℝ lam n).eval 1 := by
    rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam (n + 1),
      Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam n, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one,
      show (n : ℝ) + 1 + 2 * lam = ((n : ℝ) + 2 * lam) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      (by positivity : (n : ℝ) + 1 ≠ 0),
      (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * lam)).ne']
  have hc1 : (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 1 =
      (((k : ℝ) + 1 + 2 * lam) / ((k : ℝ) + 2)) * (((k : ℝ) + 2 * lam) / ((k : ℝ) + 1)) *
        (Polynomial.gegenbauerPoly ℝ lam k).eval 1 := by
    rw [hstep1 (k + 1), hstep1 k]
    push_cast
    ring
  have hpos := (Polynomial.eval_one_gegenbauerPoly_pos hlam k).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hkl : (k : ℝ) + 2 * lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkd : (k : ℝ) + (d : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [eval_sphericalLegendrePoly_eq_div, eval_sphericalLegendrePoly_eq_div]
  change (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 0 /
      (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 1 =
    -(((k : ℝ) + 1) / ((k : ℝ) + (d : ℝ) - 1)) *
      ((Polynomial.gegenbauerPoly ℝ lam k).eval 0 /
        (Polynomial.gegenbauerPoly ℝ lam k).eval 1)
  rw [hc0, hc1, show (k : ℝ) + 1 + 2 * lam = (k : ℝ) + (d : ℝ) - 1 by dsimp [lam]; ring]
  field_simp [hpos, hk1, hk2, hkl, hkd]

/-- Orthogonality ultraspherical infimum (`3 ≤ d`):
`sphericalLegendreInf d 0 = -1 / ((d : ℝ) - 1)`. -/
theorem sphericalLegendreInf_zero {d : ℕ} (hd : 3 ≤ d) :
    sphericalLegendreInf d 0 = -1 / ((d : ℝ) - 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hp2 : (sphericalLegendrePoly d 2).eval 0 = -1 / ((d : ℝ) - 1) := by
    simpa [neg_div, one_div] using eval_sphericalLegendrePoly_add_two_zero hd 0
  have habs_le : ∀ k : ℕ, 1 ≤ k → |(sphericalLegendrePoly d k).eval 0| ≤ 1 / ((d : ℝ) - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      match k with
      | 0 => omega
      | 1 =>
        rw [sphericalLegendrePoly_one hd, Polynomial.eval_X, abs_zero]
        positivity
      | 2 =>
        rw [hp2, neg_div, abs_neg, abs_of_pos (div_pos one_pos hd1_pos)]
      | m + 3 =>
        rw [show m + 3 = (m + 1) + 2 by omega, eval_sphericalLegendrePoly_add_two_zero hd (m + 1),
          abs_mul, abs_neg]
        have hnum_pos : 0 < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) + (d : ℝ) - 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
        rw [abs_of_pos (div_pos hnum_pos hden_pos)]
        have hfrac_le : (((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + (d : ℝ) - 1) ≤ 1 :=
          (div_le_one hden_pos).mpr (by linarith)
        exact (mul_le_mul hfrac_le (ih (m + 1) (by omega) (by omega)) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
  refine le_antisymm ?_ ?_
  · exact (sphericalLegendreInf_le hd (by norm_num) (by omega : 1 ≤ 2)).trans_eq hp2
  · refine le_sphericalLegendreInf d 0 fun k hk ↦ ?_
    rw [neg_div]
    exact (abs_le.mp (habs_le k hk)).1

private lemma exists_regularSimplex_sphere {d : ℕ} (hd : 3 ≤ d) :
    ∃ v : Fin (d + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ i j : Fin (d + 1), ⟪(v i : EuclideanSpace ℝ (Fin d)), (v j : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        if i = j then 1 else -1 / (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
  let ones : EuclideanSpace ℝ (Fin (d + 1)) := ∑ j : Fin (d + 1), EuclideanSpace.single j (1 : ℝ)
  have hones_apply (i : Fin (d + 1)) : ones i = 1 := by simp [ones, Pi.single_apply]
  have hones_ne : ones ≠ 0 := fun h ↦
    one_ne_zero ((hones_apply 0).symm.trans (congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
      z 0) h))
  have hsingle_ones (i : Fin (d + 1)) : ⟪EuclideanSpace.single i (1 : ℝ), ones⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left, hones_apply, starRingEnd_apply, star_trivial, mul_one]
  have hones_ones : ⟪ones, ones⟫_ℝ = (d : ℝ) + 1 := by
    simp only [ones, sum_inner, hsingle_ones, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := (ℝ ∙ ones)ᗮ
  have hfin : Module.finrank ℝ H = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace_fin] at hsum
    dsimp [H]
    omega
  let Φ : H ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d)) :=
    ((stdOrthonormalBasis ℝ H).reindex (finCongr hfin)).repr
  let c : ℝ := Real.sqrt (((d : ℝ) + 1) / (d : ℝ))
  have hc_sq : c ^ 2 = ((d : ℝ) + 1) / (d : ℝ) := Real.sq_sqrt (by positivity)
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦
    c • (EuclideanSpace.single i (1 : ℝ) - ((d : ℝ) + 1)⁻¹ • ones)
  have hw_mem (i : Fin (d + 1)) : w i ∈ H := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp only [w, inner_smul_left, inner_sub_left, hsingle_ones, hones_ones, starRingEnd_apply,
      star_trivial, inv_mul_cancel₀ hd1_pos.ne', sub_self, mul_zero]
  have hw_inner (i j : Fin (d + 1)) :
      ⟪w i, w j⟫_ℝ = if i = j then 1 else -1 / (d : ℝ) := by
    have hsingle_ij : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        if i = j then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hones_single : ⟪ones, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 1 := by
      rw [real_inner_comm, hsingle_ones]
    simp only [w, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hsingle_ij, hsingle_ones, hones_single, hones_ones, starRingEnd_apply, star_trivial,
      inv_mul_cancel₀ hd1_pos.ne', sub_self, mul_zero, sub_zero, mul_one]
    have hsq_mul : ∀ x : ℝ, c * (c * x) = (((d : ℝ) + 1) / (d : ℝ)) * x := fun x ↦ by
      rw [← mul_assoc, ← sq, hc_sq]
    split_ifs with hij <;> · rw [hsq_mul]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
  have hw_norm (i : Fin (d + 1)) : ‖Φ ⟨w i, hw_mem i⟩‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    change ‖w i‖ = 1
    have hsq : ‖w i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hw_inner]; simp only [↓reduceIte]
    nlinarith [norm_nonneg (w i)]
  refine ⟨fun i ↦ ⟨Φ ⟨w i, hw_mem i⟩, mem_sphere_zero_iff_norm.mpr (hw_norm i)⟩, fun i j ↦ ?_⟩
  rw [Φ.inner_map_map, Submodule.coe_inner, hw_inner]

/-- Regular `d`-simplex ultraspherical infimum (`3 ≤ d`):
`sphericalLegendreInf d (-1 / (d : ℝ)) = -1 / (d : ℝ)`. -/
theorem sphericalLegendreInf_neg_inv_dim {d : ℕ} (hd : 3 ≤ d) :
    sphericalLegendreInf d (-1 / (d : ℝ)) = -1 / (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have ht : -1 / (d : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by rw [neg_div, neg_le_neg_iff]; exact div_le_one_of_le₀ (by linarith) hd_pos.le,
     by rw [neg_div]; linarith [div_pos one_pos hd_pos]⟩
  refine le_antisymm ?_ ?_
  · simpa [sphericalLegendrePoly_one hd] using sphericalLegendreInf_le hd ht (le_refl 1)
  · obtain ⟨v, hv⟩ := exists_regularSimplex_sphere hd
    refine le_sphericalLegendreInf d (-1 / (d : ℝ)) fun k _ ↦ ?_
    have hquad := (isPosSemidefKernel_sphericalLegendreKernel hd k).sum_nonneg v (fun _ ↦ 1)
    have hrow : ∀ i : Fin (d + 1),
        (∑ j : Fin (d + 1), (1 : ℝ) * 1 * sphericalLegendreKernel d k (v i, v j)) =
          1 + (d : ℝ) * (sphericalLegendrePoly d k).eval (-1 / (d : ℝ)) := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : (1 : ℝ) * 1 * sphericalLegendreKernel d k (v i, v i) = 1 := by
        simp [sphericalLegendreKernel_apply, eval_sphericalLegendrePoly_one hd k]
      have hoff : ∀ j ∈ Finset.univ.erase i,
          (1 : ℝ) * 1 * sphericalLegendreKernel d k (v i, v j) =
            (sphericalLegendrePoly d k).eval (-1 / (d : ℝ)) := fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [sphericalLegendreKernel_apply, hv i j, hij]
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hquad
    have hrow_nonneg : 0 ≤ 1 + (d : ℝ) * (sphericalLegendrePoly d k).eval (-1 / (d : ℝ)) :=
      nonneg_of_mul_nonneg_right hquad (by linarith)
    exact (div_le_iff₀ hd_pos).mpr (by linarith)

end ClassicalInfima

end MvPolynomial

namespace SimpleGraph


/-! ### De Oliveira Filho's harmonic formula -/

section HarmonicFormula

private lemma integrable_sphere_of_continuous {d : ℕ} {f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  → ℝ} (hf : Continuous f) :
    Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_sum_range {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ l, Continuous (f l)) : ∀ N : ℕ, Continuous (fun x : X ↦ ∑ l ∈ Finset.range N, f l x)
  | 0 => by simpa using continuous_const
  | N + 1 => by
      rw [show (fun x : X ↦ ∑ l ∈ Finset.range (N + 1), f l x) =
        fun x ↦ (∑ l ∈ Finset.range N, f l x) + f N x from funext fun _ ↦ Finset.sum_range_succ _ _]
      exact (continuous_sum_range hf N).add (hf N)

private def weightedZonalKernelSum (d : ℕ) (r : ℝ) (c : ℕ →
  ℝ) (p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
  ℝ :=
  ∑' l : ℕ, r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l p

private lemma summable_zonal_finrank {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun l : ℕ ↦
      r ^ l * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact (MvPolynomial.hasSum_spherePoissonKernel hd hr (MvPolynomial.sphereNorthPole d)
    (MvPolynomial.sphereNorthPole d)).summable.congr fun l ↦ by
      rw [MvPolynomial.zonalHarmonicKernel_apply, MvPolynomial.zonalHarmonic_apply_self]

private lemma continuous_and_hasSum_weightedZonalKernelSum {d : ℕ} (hd : 3 ≤ d) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {c : ℕ → ℝ} (hc : ∀ l : ℕ, |c l| ≤ 1)
    (K : C((sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ℝ)) :
    Continuous (weightedZonalKernelSum d r c) ∧
      HasSum (fun l : ℕ ↦ r ^ l * c l *
          ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, K (x, ξ) *
            MvPolynomial.zonalHarmonicKernel d l (x, ξ)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ∂uniformSphereMeasure (EuclideanSpace
              ℝ (Fin d)))
        (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r c (x, ξ) *
          K (x, ξ)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ∂uniformSphereMeasure (EuclideanSpace ℝ
            (Fin d))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hmaj := summable_zonal_finrank hd hr
  have hterm_le : ∀ (l : ℕ) (p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
    EuclideanSpace ℝ (Fin d)) 1)),
      ‖r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l p‖ ≤
        r ^ l * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) : ℝ) := fun l p ↦ by
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.1 l),
      MvPolynomial.zonalHarmonicKernel_apply]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (hc l)
      (MvPolynomial.abs_zonalHarmonic_apply_le l p.1 p.2) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) (pow_nonneg hr.1 l)
  have hunif : TendstoUniformly
      (fun (N : ℕ) (p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ
        (Fin d)) 1)) ↦
        ∑ l ∈ Finset.range N, r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l p)
      (weightedZonalKernelSum d r c) atTop := tendstoUniformly_tsum_nat hmaj hterm_le
  have hpart_cont : ∀ N : ℕ,
    Continuous (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ
    (Fin d)) 1) ↦
      ∑ l ∈ Finset.range N, r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l p) :=
    continuous_sum_range fun l ↦
      continuous_const.mul (MvPolynomial.zonalHarmonicKernel d l).continuous
  have hQ_cont : Continuous (weightedZonalKernelSum d r c) :=
    hunif.continuous (Eventually.of_forall hpart_cont).frequently
  refine ⟨hQ_cont, ?_⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn K.continuous.continuousOn
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hK_bound : ∀ p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ
    (Fin d)) 1), |K p| ≤ M := fun p ↦ by
    have := Real.norm_eq_abs (K p) ▸ hM₀ p (Set.mem_univ p); linarith [le_max_left M₀ 0]
  let term : ℕ → ℝ := fun l ↦ r ^ l * c l *
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      K (x, ξ) * MvPolynomial.zonalHarmonicKernel d l (x, ξ) ∂σ ∂σ
  have hsummable : Summable term := by
    refine Summable.of_norm_bounded (hmaj.mul_right M) fun l ↦ ?_
    rw [Real.norm_eq_abs]; dsimp only [term]; rw [abs_mul]
    let B : ℝ := M * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) : ℝ)
    have hprod_cont : Continuous (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
      EuclideanSpace ℝ (Fin d)) 1) ↦
        K p * MvPolynomial.zonalHarmonicKernel d l p) :=
      K.continuous.mul (MvPolynomial.zonalHarmonicKernel d l).continuous
    have hint_prod : Integrable (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
      EuclideanSpace ℝ (Fin d)) 1) ↦
        K p * MvPolynomial.zonalHarmonicKernel d l p) (σ.prod σ) :=
      hprod_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hinner_le : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, K (x, ξ) *
          MvPolynomial.zonalHarmonicKernel d l (x, ξ) ∂σ‖ ≤ B := fun x ↦ by
      have hslice : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          K (x, ξ) * MvPolynomial.zonalHarmonicKernel d l (x, ξ)) σ :=
        integrable_sphere_of_continuous (hprod_cont.comp (continuous_const.prodMk continuous_id))
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono hslice.norm (integrable_const B) fun ξ ↦ ?_).trans_eq (by simp [σ, B])
      rw [Real.norm_eq_abs, abs_mul, MvPolynomial.zonalHarmonicKernel_apply]
      exact mul_le_mul (hK_bound (x, ξ)) (MvPolynomial.abs_zonalHarmonic_apply_le l x ξ)
        (abs_nonneg _) hM_pos.le
    have houter_le : |∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        K (x, ξ) * MvPolynomial.zonalHarmonicKernel d l (x, ξ) ∂σ ∂σ| ≤ B := by
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
      exact (integral_mono hint_prod.integral_prod_left.norm (integrable_const B)
        hinner_le).trans_eq (by simp [σ, B])
    have hrc : |r ^ l * c l| ≤ r ^ l := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 l)]
      exact (mul_le_mul_of_nonneg_left (hc l) (pow_nonneg hr.1 l)).trans_eq (mul_one _)
    exact (mul_le_mul hrc houter_le (abs_nonneg _) (pow_nonneg hr.1 l)).trans_eq
      (by dsimp [B]; ring)
  have htend : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, term l) atTop
      (𝓝 (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r c (x, ξ) *
        K (x, ξ) ∂σ) ∂σ)) := by
    have hpart : ∀ N : ℕ, (∑ l ∈ Finset.range N, term l) =
        ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∑ l ∈ Finset.range N, r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l (x, ξ)) *
            K (x, ξ) ∂σ) ∂σ := fun N ↦ by
      have hinter : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∑ l ∈ Finset.range N, r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l (x, ξ)) *
              K (x, ξ) ∂σ) =
          ∑ l ∈ Finset.range N, (r ^ l * c l) *
            ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, K (x, ξ) *
              MvPolynomial.zonalHarmonicKernel d l (x, ξ) ∂σ := fun x ↦ by
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum (Finset.range N)
          (f := fun l (ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
            r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l (x, ξ) * K (x, ξ))
          fun l _ ↦ integrable_sphere_of_continuous
            ((continuous_const.mul ((MvPolynomial.zonalHarmonicKernel d l).continuous.comp
              (continuous_const.prodMk continuous_id))).mul
              (K.continuous.comp (continuous_const.prodMk continuous_id)))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
      simp_rw [hinter]
      rw [integral_finsetSum (Finset.range N)
        (f := fun l (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ (r ^ l * c l) *
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, K (x, ξ) *
            MvPolynomial.zonalHarmonicKernel d l (x, ξ) ∂σ)
        fun l _ ↦ by
          have hp : Integrable (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
            EuclideanSpace ℝ (Fin d)) 1) ↦
              (r ^ l * c l) * (K p * MvPolynomial.zonalHarmonicKernel d l p)) (σ.prod σ) :=
            (continuous_const.mul (K.continuous.mul
              (MvPolynomial.zonalHarmonicKernel d l).continuous)).integrable_of_hasCompactSupport
              (.of_compactSpace _)
          simpa [integral_const_mul] using hp.integral_prod_left]
      exact Finset.sum_congr rfl fun l _ ↦ (integral_const_mul (r ^ l * c l) _).symm
    simp_rw [hpart]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hQK_cont : Continuous (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
      EuclideanSpace ℝ (Fin d)) 1) ↦
        weightedZonalKernelSum d r c p * K p) := hQ_cont.mul K.continuous
    have hQK_left : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r c (x, ξ) *
          K (x, ξ) ∂σ) σ :=
      (hQK_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).integral_prod_left
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / (2 * M))
      (div_pos hε (by positivity))] with N hN
    let SN : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      → ℝ := fun p ↦
      (∑ l ∈ Finset.range N, r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l p) * K p
    have hSN_cont : Continuous SN := (hpart_cont N).mul K.continuous
    have hSN_left : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, SN (x, ξ) ∂σ) σ :=
      (hSN_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).integral_prod_left
    rw [Real.dist_eq, ← integral_sub hSN_left hQK_left, ← Real.norm_eq_abs]
    have hinner : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖(∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, SN (x, ξ) ∂σ) -
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r c (x, ξ) *
            K (x, ξ) ∂σ‖ ≤ ε / 2 := fun x ↦ by
      have h1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ SN (x, ξ)) σ :=
        integrable_sphere_of_continuous (hSN_cont.comp (continuous_const.prodMk continuous_id))
      have h2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          weightedZonalKernelSum d r c (x, ξ) * K (x, ξ)) σ :=
        integrable_sphere_of_continuous (hQK_cont.comp (continuous_const.prodMk continuous_id))
      rw [← integral_sub h1 h2]; refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (h1.sub h2).norm (integrable_const (ε / 2)) fun ξ ↦ ?_).trans_eq
        (by simp [σ])
      rw [Real.norm_eq_abs]
      change |SN (x, ξ) - weightedZonalKernelSum d r c (x, ξ) * K (x, ξ)| ≤ ε / 2
      dsimp only [SN]; rw [← sub_mul, abs_mul]
      have hd_lt :
          |(∑ l ∈ Finset.range N, r ^ l * c l * MvPolynomial.zonalHarmonicKernel d l (x, ξ)) -
            weightedZonalKernelSum d r c (x, ξ)| < ε / (2 * M) := by
        simpa [Real.dist_eq, abs_sub_comm] using hN (x, ξ)
      exact (mul_le_mul_of_nonneg_left (hK_bound (x, ξ)) (abs_nonneg _)).trans
        ((mul_lt_mul_of_pos_right hd_lt hM_pos).le.trans_eq (by field_simp [hM_pos.ne']))
    exact ((norm_integral_le_integral_norm _).trans
      (integral_mono (hSN_left.sub hQK_left).norm (integrable_const (ε / 2)) hinner)).trans_lt
      (by simpa [σ] using half_lt_self hε)
  exact (tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat htend) ▸ hsummable.hasSum

private lemma integral_weightedZonalKernelSum_slice {d : ℕ} [NeZero d] (hd : 3 ≤ d) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (htIcc : t ∈ Set.Icc (-1 : ℝ) 1)
    (K : C((sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ℝ)) (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r
        (fun l ↦ (MvPolynomial.sphericalLegendrePoly d l).eval t) (x, ξ) * K (x, ξ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, MvPolynomial.spherePoissonKernel d r
        (MvPolynomial.sphericalSliceSphere x htIcc u) ξ *
          K (x, ξ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) := by
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) := inferInstance
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d)); set σ' :=
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))
  have hPt_slice : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r
      (fun l ↦ (MvPolynomial.sphericalLegendrePoly d l).eval t) (x, ξ) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, MvPolynomial.spherePoissonKernel d r
        (MvPolynomial.sphericalSliceSphere x htIcc u) ξ ∂σ' := fun ξ ↦ by
    have hunif_P := Metric.tendstoUniformly_iff.mp
      (MvPolynomial.tendstoUniformly_spherePoissonKernel hd hr)
    have htend_u : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N,
        r ^ l * (MvPolynomial.sphericalLegendrePoly d l).eval t *
          MvPolynomial.zonalHarmonicKernel d l (x, ξ)) atTop
        (𝓝 (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          MvPolynomial.spherePoissonKernel d r
          (MvPolynomial.sphericalSliceSphere x htIcc u) ξ ∂σ')) := by
      have hpart_u : ∀ N : ℕ, (∑ l ∈ Finset.range N,
          r ^ l * (MvPolynomial.sphericalLegendrePoly d l).eval t *
            MvPolynomial.zonalHarmonicKernel d l (x, ξ)) =
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, (∑ l ∈ Finset.range N, r ^ l *
            MvPolynomial.zonalHarmonicKernel d l
            (MvPolynomial.sphericalSliceSphere x htIcc u, ξ)) ∂σ' := fun N ↦ by
        rw [integral_finsetSum (Finset.range N) (f :=
          fun l (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) ↦
          r ^ l * MvPolynomial.zonalHarmonicKernel d l
            (MvPolynomial.sphericalSliceSphere x htIcc u, ξ)) fun l _ ↦
          (continuous_const.mul ((MvPolynomial.zonalHarmonicKernel d l).continuous.comp
            ((MvPolynomial.continuous_sphericalSliceSphere x htIcc).prodMk
              continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_const_mul,
          MvPolynomial.integral_sphericalSliceSphere_zonalHarmonic hd l x ξ htIcc, mul_assoc]
      simp_rw [hpart_u]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      filter_upwards [hunif_P (ε / 2) (half_pos hε)] with N hN
      have h1_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
        ∑ l ∈ Finset.range N,
          r ^ l * MvPolynomial.zonalHarmonicKernel d l
            (MvPolynomial.sphericalSliceSphere x htIcc u, ξ)) :=
        continuous_sum_range (fun l ↦ continuous_const.mul
          ((MvPolynomial.zonalHarmonicKernel d l).continuous.comp
            ((MvPolynomial.continuous_sphericalSliceSphere x htIcc).prodMk continuous_const))) N
      have h1 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
        ∑ l ∈ Finset.range N, r ^ l *
          MvPolynomial.zonalHarmonicKernel d l (MvPolynomial.sphericalSliceSphere x htIcc u, ξ))
          σ' := h1_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
      have h2 : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
        MvPolynomial.spherePoissonKernel d r
          (MvPolynomial.sphericalSliceSphere x htIcc u) ξ) σ' :=
        ((MvPolynomial.continuous_spherePoissonKernel d
          (by rw [abs_of_nonneg hr.1]; exact hr.2)).comp
          ((MvPolynomial.continuous_sphericalSliceSphere x htIcc).prodMk
            continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [Real.dist_eq, ← integral_sub h1 h2, ← Real.norm_eq_abs]
      refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (half_lt_self hε)
      refine (integral_mono (h1.sub h2).norm (integrable_const (ε / 2)) fun u ↦ ?_).trans_eq
        (by simp [σ'])
      simpa [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using
        (hN (MvPolynomial.sphericalSliceSphere x htIcc u, ξ)).le
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hsum_xξ : Summable (fun l : ℕ ↦ r ^ l * (MvPolynomial.sphericalLegendrePoly d l).eval t *
        MvPolynomial.zonalHarmonicKernel d l (x, ξ)) :=
      Summable.of_norm_bounded (summable_zonal_finrank hd hr) fun l ↦ by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.1 l),
          MvPolynomial.zonalHarmonicKernel_apply]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul
          (MvPolynomial.abs_eval_sphericalLegendrePoly_le_one hd l htIcc)
          (MvPolynomial.abs_zonalHarmonic_apply_le l x ξ) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)) (pow_nonneg hr.1 l)
    exact tendsto_nhds_unique hsum_xξ.hasSum.tendsto_sum_nat htend_u
  simp_rw [hPt_slice]
  have hcont_prod : Continuous (fun q : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
    EuclideanSpace ℝ (Fin (d - 1))) 1) ↦
      MvPolynomial.spherePoissonKernel d r
        (MvPolynomial.sphericalSliceSphere x htIcc q.2) q.1 * K (x, q.1)) :=
    ((MvPolynomial.continuous_spherePoissonKernel d
      (by rw [abs_of_nonneg hr.1]; exact hr.2)).comp
      (((MvPolynomial.continuous_sphericalSliceSphere x htIcc).comp continuous_snd).prodMk
        continuous_fst)).mul (K.continuous.comp (continuous_const.prodMk continuous_fst))
  have hint_prod : Integrable (fun q : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
    EuclideanSpace ℝ (Fin (d - 1))) 1) ↦
      MvPolynomial.spherePoissonKernel d r
        (MvPolynomial.sphericalSliceSphere x htIcc q.2) q.1 * K (x, q.1)) (σ.prod σ') :=
    hcont_prod.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmul_in : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, MvPolynomial.spherePoissonKernel d r
        (MvPolynomial.sphericalSliceSphere x htIcc u) ξ ∂σ') * K (x, ξ) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1, MvPolynomial.spherePoissonKernel d r
        (MvPolynomial.sphericalSliceSphere x htIcc u) ξ * K (x, ξ) ∂σ' :=
    fun ξ ↦ (integral_mul_const _ _).symm
  simp_rw [hmul_in]; exact integral_integral_swap hint_prod

private lemma compactLovaszTheta_sphericalDistanceGraph_ge {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    -MvPolynomial.sphericalLegendreInf d t / (1 - MvPolynomial.sphericalLegendreInf d t) ≤
      compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d)); set G :=
    sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t
  set m := MvPolynomial.sphericalLegendreInf d t; set θ := compactLovaszTheta G σ
  have hθ_nonneg : 0 ≤ θ := compactLovaszTheta_nonneg G σ
  have hm_neg : m < 0 := MvPolynomial.sphericalLegendreInf_neg hd ht
  have hstep_neg : ∀ k ≥ 1, (MvPolynomial.sphericalLegendrePoly d k).eval t < 0 →
      -(MvPolynomial.sphericalLegendrePoly d k).eval t /
          (1 - (MvPolynomial.sphericalLegendrePoly d k).eval t) ≤ θ := by
    intro k hk hp_neg
    let p := (MvPolynomial.sphericalLegendrePoly d k).eval t
    have hp0 : p < 0 := hp_neg; have h1p : 0 < 1 - p := by linarith
    let Kk : C((sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d))
      1), ℝ) := ContinuousMap.const ((sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
      EuclideanSpace ℝ (Fin d)) 1)) (-p / (1 - p)) +
      (1 / (1 - p)) • MvPolynomial.sphericalLegendreKernel d k
    have hKk_mem : Kk ∈ compactLovaszThetaSet G σ := by
      rw [mem_compactLovaszThetaSet_iff]
      refine ⟨(ContinuousMap.isPosSemidefKernel_const (div_pos (neg_pos.mpr hp0) h1p).le).add
        ((MvPolynomial.isPosSemidefKernel_sphericalLegendreKernel hd k).smul
          (div_pos one_pos h1p).le), ?_, ?_⟩
      · have hdiag_one : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Kk (η, η) = 1 := fun η ↦ by
          have hself : ⟪(η : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere η, one_pow]
          simp only [Kk, add_apply, ContinuousMap.const_apply,
            smul_apply, smul_eq_mul, MvPolynomial.sphericalLegendreKernel_apply,
            hself, MvPolynomial.eval_sphericalLegendrePoly_one hd k]
          field_simp [h1p.ne']; ring
        simp_rw [hdiag_one]; simp [σ]
      · intro η ξ hadj
        have hinner : ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ = t :=
          ((sphericalDistanceGraph_adj η ξ).mp hadj).2
        simp only [Kk, add_apply, ContinuousMap.const_apply,
          smul_apply, smul_eq_mul, MvPolynomial.sphericalLegendreKernel_apply, hinner]
        change -p / (1 - p) + 1 / (1 - p) * p = 0
        field_simp [h1p.ne']; ring
    have hKk_int : (∫ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Kk (η, ξ) ∂σ ∂σ) = -p / (1 - p) := by
      have hinner : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Kk (η, ξ) ∂σ) = -p / (1 - p) := fun η ↦ by
        have hfun : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ Kk (η, ξ)) =
            fun ξ ↦ (-p / (1 - p)) + (1 / (1 - p)) *
              MvPolynomial.sphericalLegendreKernel d k (η, ξ) := rfl
        have hint2 : Integrable
            (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              (1 / (1 - p)) * MvPolynomial.sphericalLegendreKernel d k (η, ξ)) σ :=
          integrable_sphere_of_continuous (continuous_const.mul
            ((MvPolynomial.sphericalLegendreKernel d k).continuous.comp
              (continuous_const.prodMk continuous_id)))
        rw [hfun, integral_add (integrable_const _) hint2, integral_const, probReal_univ,
          one_smul, integral_const_mul, MvPolynomial.integral_sphericalLegendreKernel_right hd k η,
          ite_eq_right (by omega : ¬ k = 0), mul_zero, add_zero]
      simp_rw [hinner]; simp [σ]
    exact hKk_int ▸ le_compactLovaszTheta_of_mem hKk_mem
  have h1m : 0 < 1 - m := by linarith
  rcases le_or_gt 1 θ with hθ1 | hθ1
  · exact ((div_le_one h1m).mpr (by linarith)).trans hθ1
  · have h1θ : 0 < 1 - θ := by linarith
    have hlb : -θ / (1 - θ) ≤ m := by
      refine MvPolynomial.le_sphericalLegendreInf d t fun k hk ↦ ?_
      let p := (MvPolynomial.sphericalLegendrePoly d k).eval t
      change -θ / (1 - θ) ≤ p
      rcases lt_or_ge p 0 with hp | hp
      · have hle : -p ≤ θ * (1 - p) :=
          (div_le_iff₀ (by linarith : 0 < 1 - p)).mp (hstep_neg k hk hp)
        exact (div_le_iff₀ h1θ).mpr (by linarith [show p * (1 - θ) = p - θ * p by ring,
          show θ * (1 - p) = θ - θ * p by ring])
      · exact (div_le_iff₀ h1θ).mpr (by linarith [mul_nonneg hp h1θ.le])
    have hm_rel : -θ ≤ m * (1 - θ) := (div_le_iff₀ h1θ).mp hlb
    exact (div_le_iff₀ h1m).mpr (by linarith [show m * (1 - θ) = m - θ * m by ring,
      show θ * (1 - m) = θ - θ * m by ring])

private lemma compactLovaszTheta_sphericalDistanceGraph_le {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ≤
      -MvPolynomial.sphericalLegendreInf d t / (1 - MvPolynomial.sphericalLegendreInf d t) := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have : Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) := inferInstance
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set σ' := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))
  set G := sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t
  set m := MvPolynomial.sphericalLegendreInf d t
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hm_neg : m < 0 := MvPolynomial.sphericalLegendreInf_neg hd ht
  have h1m : 0 < 1 - m := by linarith
  refine compactLovaszTheta_le_of_forall_le (div_nonneg (by linarith) h1m.le) fun K hK ↦ ?_
  rcases mem_compactLovaszThetaSet_iff.mp hK with ⟨hK_psd, hK_diag, hK_adj⟩
  let a : ℕ → ℝ := fun l ↦
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      K (x, ξ) * MvPolynomial.zonalHarmonicKernel d l (x, ξ) ∂σ ∂σ
  have ha_nonneg : ∀ l : ℕ, 0 ≤ a l := fun l ↦
    (hK_psd.mul (MvPolynomial.isPosSemidefKernel_zonalHarmonicKernel d l)).double_integral_nonneg σ
  have ha0 : a 0 =
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    K (x, ξ) ∂σ ∂σ := by
    simp [a, MvPolynomial.zonalHarmonicKernel_apply, MvPolynomial.zonalHarmonic_zero]
  have hhasSum_a : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      HasSum (fun l : ℕ ↦ r ^ l * a l)
        (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.spherePoissonKernel d r x ξ * K (x, ξ) ∂σ) ∂σ) := by
    intro r hr
    obtain ⟨_, hsum1⟩ := continuous_and_hasSum_weightedZonalKernelSum hd hr (c := fun _ ↦ 1)
      (fun _ ↦ by norm_num) K
    have hQ1 : ∀ x ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        weightedZonalKernelSum d r (fun _ ↦ 1) (x, ξ) =
          MvPolynomial.spherePoissonKernel d r x ξ := fun x ξ ↦ by
      simpa [weightedZonalKernelSum] using
        (MvPolynomial.hasSum_spherePoissonKernel hd hr x ξ).tsum_eq
    simp_rw [hQ1] at hsum1
    exact hsum1.congr_fun fun l ↦ by dsimp [a, σ]; ring
  let ct : ℕ → ℝ := fun l ↦ (MvPolynomial.sphericalLegendrePoly d l).eval t
  have hQt_props : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      Continuous (weightedZonalKernelSum d r ct) ∧
        HasSum (fun l : ℕ ↦ r ^ l * ct l * a l)
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r ct (x, ξ) *
            K (x, ξ) ∂σ) ∂σ) :=
    fun r hr ↦ continuous_and_hasSum_weightedZonalKernelSum hd hr
      (fun l ↦ MvPolynomial.abs_eval_sphericalLegendrePoly_le_one hd l htIcc) K
  have hunif_approx := Metric.tendstoUniformly_iff.mp
    (MvPolynomial.tendstoUniformly_integral_spherePoissonKernel_mul hd K)
  have htend_a : Tendsto (fun r : ℝ ↦ ∑' l : ℕ, r ^ l * a l) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hunif_approx (ε / 2) (half_pos hε)] with r hrIoo hr
    have hrIco : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hrIoo.1.le, hrIoo.2⟩
    rw [(hhasSum_a r hrIco).tsum_eq]
    suffices hdist :
        dist (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.spherePoissonKernel d r x ξ * K (x, ξ) ∂σ) ∂σ)
          (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, K (x, x) ∂σ) < ε by
      rwa [hK_diag] at hdist
    have h1 : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.spherePoissonKernel d r x ξ * K (x, ξ) ∂σ) σ := by
      have hp : Integrable (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
        EuclideanSpace ℝ (Fin d)) 1) ↦
          MvPolynomial.spherePoissonKernel d r p.1 p.2 * K p) (σ.prod σ) :=
        ((MvPolynomial.continuous_spherePoissonKernel d
          (by rw [abs_of_nonneg hrIco.1]; exact hrIco.2)).mul
          K.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      exact hp.integral_prod_left
    have h2 : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ K (x, x)) σ :=
      integrable_sphere_of_continuous (K.continuous.comp (continuous_id.prodMk continuous_id))
    rw [Real.dist_eq, ← integral_sub h1 h2, ← Real.norm_eq_abs]
    refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (half_lt_self hε)
    refine (integral_mono (h1.sub h2).norm (integrable_const (ε / 2)) fun x ↦ ?_).trans_eq
      (by simp [σ])
    simpa [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using (hr (x, x)).le
  have htend_pa : Tendsto (fun r : ℝ ↦ ∑' l : ℕ, r ^ l * ct l * a l) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hunif_approx (ε / 2) (half_pos hε)] with r hrIoo hr
    have hrIco : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hrIoo.1.le, hrIoo.2⟩
    obtain ⟨hQt_cont, hQt_sum⟩ := hQt_props r hrIco
    rw [hQt_sum.tsum_eq, Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    have hQt_int : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, weightedZonalKernelSum d r ct (x, ξ) *
          K (x, ξ) ∂σ) σ :=
      ((hQt_cont.mul K.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)).integral_prod_left
    refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (half_lt_self hε)
    refine (integral_mono hQt_int.norm (integrable_const (ε / 2)) fun x ↦ ?_).trans_eq
      (by simp [σ])
    rw [integral_weightedZonalKernelSum_slice hd hrIco htIcc K x]
    have hprod_cont : Continuous (fun q : (sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) × (sphere
      (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
        MvPolynomial.spherePoissonKernel d r
          (MvPolynomial.sphericalSliceSphere x htIcc q.1) q.2 * K (x, q.2)) :=
      ((MvPolynomial.continuous_spherePoissonKernel d
        (by rw [abs_of_nonneg hrIco.1]; exact hrIco.2)).comp
        (((MvPolynomial.continuous_sphericalSliceSphere x htIcc).comp continuous_fst).prodMk
          continuous_snd)).mul (K.continuous.comp (continuous_const.prodMk continuous_snd))
    have hu_int : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, MvPolynomial.spherePoissonKernel d r
          (MvPolynomial.sphericalSliceSphere x htIcc u) ξ * K (x, ξ) ∂σ) σ' :=
      (hprod_cont.integrable_of_hasCompactSupport (.of_compactSpace _)).integral_prod_left
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hu_int.norm (integrable_const (ε / 2)) fun u ↦ ?_).trans_eq
      (by simp [σ'])
    have hadj_u : G.Adj x (MvPolynomial.sphericalSliceSphere x htIcc u) :=
      (sphericalDistanceGraph_adj_iff_of_lt_one ht.2 x _).mpr
        (MvPolynomial.inner_sphericalSliceSphere x htIcc u)
    have hK0 : K (x, MvPolynomial.sphericalSliceSphere x htIcc u) = 0 := hK_adj _ _ hadj_u
    have hru := hr (x, MvPolynomial.sphericalSliceSphere x htIcc u)
    rw [hK0, Real.dist_eq, zero_sub, abs_neg] at hru
    simpa [Real.norm_eq_abs] using hru.le
  have hineq_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (1 - m) * a 0 + m * (∑' l : ℕ, r ^ l * a l) ≤ ∑' l : ℕ, r ^ l * ct l * a l := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hrIoo
    have hrIco : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hrIoo.1.le, hrIoo.2⟩
    have hsa := (hhasSum_a r hrIco).summable.hasSum
    have hspa := (hQt_props r hrIco).2.summable.hasSum
    have hlow : HasSum
        (fun l : ℕ ↦ (if l = 0 then (1 - m) * a 0 else 0) + m * (r ^ l * a l))
        ((1 - m) * a 0 + m * (∑' l : ℕ, r ^ l * a l)) :=
      (hasSum_ite_eq 0 ((1 - m) * a 0)).add (hsa.mul_left m)
    refine hasSum_le (fun l ↦ ?_) hlow hspa
    rcases l with _ | k
    · simp only [ct, ↓reduceIte, pow_zero, one_mul, MvPolynomial.sphericalLegendrePoly_zero,
        Polynomial.eval_one]
      ring_nf
      exact le_rfl
    · simp only [ct, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have hm_le := MvPolynomial.sphericalLegendreInf_le hd htIcc (Nat.le_add_left 1 k)
      have hra_nonneg : 0 ≤ r ^ (k + 1) * a (k + 1) :=
        mul_nonneg (pow_nonneg hrIco.1 (k + 1)) (ha_nonneg (k + 1))
      nlinarith
  have hlim_le : (1 - m) * a 0 + m * 1 ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.add (htend_a.const_mul m)) htend_pa hineq_ev
  rw [← ha0]
  exact (le_div_iff₀ h1m).mpr (by linarith)

/-- **De Oliveira Filho's harmonic formula** on `uniformSphereMeasure` (`3 ≤ d`, `t ∈ [-1, 1)`):
`ϑ_σ(G(S^{d-1}, t)) = -m_d(t) / (1 - m_d(t))`, where `m_d(t) = sphericalLegendreInf d t`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure {d : ℕ} (hd : 3 ≤ d)
    {t : ℝ} (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      -MvPolynomial.sphericalLegendreInf d t / (1 - MvPolynomial.sphericalLegendreInf d t) :=
  le_antisymm (compactLovaszTheta_sphericalDistanceGraph_le hd ht)
    (compactLovaszTheta_sphericalDistanceGraph_ge hd ht)

/-- **De Oliveira Filho's harmonic formula** for finite positive `ℝ≥0∞`-multiples of
`uniformSphereMeasure` (`3 ≤ d`, `t ∈ [-1, 1)`, `c ≠ 0`, `c ≠ ⊤`):
`ϑ_{c • σ}(G(S^{d-1}, t)) = (c • σ).real Set.univ * (-m_d(t) / (1 - m_d(t)))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_ennreal_smul {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t)
        (c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ *
        (-MvPolynomial.sphericalLegendreInf d t /
          (1 - MvPolynomial.sphericalLegendreInf d t)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rw [compactLovaszTheta_ennreal_smul_measure _ _ hc₀ hc_top,
    compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd ht,
    measureReal_ennreal_smul_apply, probReal_univ, mul_one]

/-- **De Oliveira Filho's harmonic formula** for positive real scalar multiples
`μ = ENNReal.ofReal c • uniformSphereMeasure` (`3 ≤ d`, `t ∈ [-1, 1)`, `0 < c`):
`ϑ_μ(G(S^{d-1}, t)) = μ.real Set.univ * (-m_d(t) / (1 - m_d(t)))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_smul {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t)
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ *
        (-MvPolynomial.sphericalLegendreInf d t / (1 - MvPolynomial.sphericalLegendreInf d t)) :=
  compactLovaszTheta_sphericalDistanceGraph_ennreal_smul hd ht
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top

/-- Explicit scalar form of `compactLovaszTheta_sphericalDistanceGraph_smul` (`3 ≤ d`,
`t ∈ [-1, 1)`, `0 < c`):
`ϑ_{ENNReal.ofReal c • σ}(G(S^{d-1}, t)) = c * (-m_d(t) / (1 - m_d(t)))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_smul_eq_mul {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t)
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      c * (-MvPolynomial.sphericalLegendreInf d t /
        (1 - MvPolynomial.sphericalLegendreInf d t)) := by
  rw [compactLovaszTheta_smul_measure _ _ hc,
    compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd ht]

/-- **De Oliveira Filho's harmonic formula** for polar surface measure `volume.toSphere` (`3 ≤ d`,
`t ∈ [-1, 1)`):
`ϑ_{volume.toSphere}(G(S^{d-1}, t)) = sphereSurfaceArea d * (-m_d(t) / (1 - m_d(t)))`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_toSphere {d : ℕ} (hd : 3 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t)
        (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      MvPolynomial.sphereSurfaceArea d *
        (-MvPolynomial.sphericalLegendreInf d t /
          (1 - MvPolynomial.sphericalLegendreInf d t)) := by
  have hd1 : 1 ≤ d := by omega
  rw [MvPolynomial.toSphere_eq_smul_uniformSphereMeasure hd1,
    compactLovaszTheta_sphericalDistanceGraph_smul_eq_mul hd ht
      (MvPolynomial.sphereSurfaceArea_pos hd1)]

end HarmonicFormula

/-! ### Classical spherical configurations and Witsenhausen's bound -/

section ClassicalConfigurations

/-- **Antipodal spherical distance graph** (`t = -1`, `3 ≤ d`) on `uniformSphereMeasure`:
`ϑ_σ(G(S^{d-1}, -1)) = 1 / 2`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_neg_one {d : ℕ} (hd : 3 ≤ d) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) (-1))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      1 / 2 := by
  rw [compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd (by norm_num),
    MvPolynomial.sphericalLegendreInf_neg_one hd]; norm_num

/-- **Antipodal spherical distance graph** (`t = -1`, `3 ≤ d`) on positive multiples
`μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`): `ϑ_μ(G(S^{d-1}, -1)) = μ.real univ / 2`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_neg_one_smul {d : ℕ} (hd : 3 ≤ d) {c : ℝ}
    (hc : 0 < c) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) (-1))
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ / 2 := by
  rw [compactLovaszTheta_sphericalDistanceGraph_smul hd (by norm_num) hc,
    MvPolynomial.sphericalLegendreInf_neg_one hd]; ring

/-- **Orthogonality spherical distance graph** (`t = 0`, `3 ≤ d`) on `uniformSphereMeasure`:
`ϑ_σ(G(S^{d-1}, 0)) = 1 / d`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_zero {d : ℕ} (hd : 3 ≤ d) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) 0)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      1 / (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd ⟨by norm_num, zero_lt_one⟩,
    MvPolynomial.sphericalLegendreInf_zero hd]
  field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, show (d : ℝ) ≠ 0 by linarith]; ring

/-- **Orthogonality spherical distance graph** (`t = 0`, `3 ≤ d`) on positive multiples
`μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`): `ϑ_μ(G(S^{d-1}, 0)) = μ.real univ / d`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_zero_smul {d : ℕ} (hd : 3 ≤ d) {c : ℝ}
    (hc : 0 < c) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) 0)
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ / (d : ℝ)
        := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [compactLovaszTheta_sphericalDistanceGraph_smul hd ⟨by norm_num, zero_lt_one⟩ hc,
    MvPolynomial.sphericalLegendreInf_zero hd]
  field_simp [show (d : ℝ) - 1 ≠ 0 by linarith, show (d : ℝ) ≠ 0 by linarith]; ring

/-- **Witsenhausen's bound** (`3 ≤ d`): every Borel-measurable orthogonality-free subset
`I ⊆ S^{d-1}` satisfies `(uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real I ≤ 1 / d`. -/
theorem uniformSphereMeasure_real_le_inv_dim_of_isIndepSet_zero {d : ℕ} (hd : 3 ≤ d)
    {I : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hI_meas : MeasurableSet I)
    (hI_indep : (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) 0).IsIndepSet I) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real I ≤ 1 / (d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  exact (measureReal_le_compactLovaszTheta_of_isIndepSet
    (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) 0)
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) (isClosed_edgeSet_sphericalDistanceGraph
      zero_lt_one)
    hI_meas hI_indep).trans_eq (compactLovaszTheta_sphericalDistanceGraph_zero hd)

private lemma neg_inv_dim_mem_Ico {d : ℕ} (hd : 3 ≤ d) : -1 / (d : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  exact ⟨by rw [neg_div, neg_le_neg_iff]; exact div_le_one_of_le₀ (by linarith) hd_pos.le,
    by rw [neg_div]; linarith [div_pos one_pos hd_pos]⟩

/-- **Regular `d`-simplex spherical distance graph** (`t = -1 / d`, `3 ≤ d`) on
`uniformSphereMeasure`: `ϑ_σ(G(S^{d-1}, -1 / d)) = 1 / (d + 1)`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_neg_inv_dim {d : ℕ} (hd : 3 ≤ d) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) (-1 / (d : ℝ)))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      1 / ((d : ℝ) + 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd (neg_inv_dim_mem_Ico hd),
    MvPolynomial.sphericalLegendreInf_neg_inv_dim hd]
  field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 1 ≠ 0 by linarith]; ring

/-- **Regular `d`-simplex spherical distance graph** (`t = -1 / d`, `3 ≤ d`) on positive scalar
multiples `μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`):
`ϑ_μ(G(S^{d-1}, -1 / d)) = μ.real Set.univ / (d + 1)`. -/
theorem compactLovaszTheta_sphericalDistanceGraph_neg_inv_dim_smul {d : ℕ} (hd : 3 ≤ d) {c : ℝ}
    (hc : 0 < c) :
    compactLovaszTheta (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) (-1 / (d : ℝ)))
        (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ / ((d : ℝ)
        + 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [compactLovaszTheta_sphericalDistanceGraph_smul hd (neg_inv_dim_mem_Ico hd) hc,
    MvPolynomial.sphericalLegendreInf_neg_inv_dim hd]
  field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 1 ≠ 0 by linarith]; ring

end ClassicalConfigurations

end SimpleGraph

end PaperLib
