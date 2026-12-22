module

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# General-Dimensional Funk–Hecke Formula on $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ ($n \ge 2$)

Establishes the general-dimensional **Funk–Hecke theorem** for spherical harmonics of any degree
$l \in \mathbb{N}$ on the unit sphere $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ ($n \ge 2$):
for every zonal kernel profile $K : \mathbb{R} \to \mathbb{R}$ such that
$t \mapsto K(t)(1 - t^2)^{(n-2)/2}$ is interval-integrable on $[-1, 1]$, every degree-$l$
spherical harmonic $Y \in \mathcal{Y}_l(\mathbb{S}^n)$, and every pole $\xi \in \mathbb{S}^n$,
$$\int_{\mathbb{S}^n} K(\langle \xi, \eta \rangle)\,Y(\eta)\,d\sigma(\eta)
  = \lambda_{n,l}(K)\,Y(\xi),$$
where the Funk–Hecke eigenvalue is given by the Gamma–Gegenbauer integral
$$\lambda_{n,l}(K)
  = (4\pi)^{(n-1)/2} \frac{l!\,\Gamma((n-1)/2)}{\Gamma(l + n - 1)}
    \int_{-1}^1 K(t)\,C_l^{(n-1)/2}(t)\,(1 - t^2)^{(n-2)/2}\,dt
  = \frac{\omega_{n-1}}{C_l^{(n-1)/2}(1)}
    \int_{-1}^1 K(t)\,C_l^{(n-1)/2}(t)\,(1 - t^2)^{(n-2)/2}\,dt.$$

## Main declarations

* `MvPolynomial.funkHeckeEigenvalueGeneral`, `MvPolynomial.funkHeckeEigenvalueGeneral_def`,
  `MvPolynomial.funkHeckeEigenvalueGeneral_zero_right`,
  `MvPolynomial.funkHeckeEigenvalueGeneral_const_mul`,
  `MvPolynomial.funkHeckeEigenvalueGeneral_neg`, `MvPolynomial.funkHeckeEigenvalueGeneral_add`,
  `MvPolynomial.funkHeckeEigenvalueGeneral_eq_roundSphereVolume_mul`.
* `MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic_general`,
  `MvPolynomial.integral_toSphere_funkHecke_of_two_le`,
  `MvPolynomial.integral_toSphere_funkHecke_of_continuousOn`.
* Witness: `MvPolynomial.funkHeckeEigenvalueGeneral_two_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace MvPolynomial

/-! ### Section 1: General-dimensional Funk–Hecke eigenvalue and algebraic API -/

section Eigenvalue

/-- The degree-`l` Funk–Hecke eigenvalue on $\mathbb{S}^n \subset \mathbb{R}^{n+1}$ ($n \ge 2$)
of a zonal kernel profile `K : ℝ → ℝ`:
$$\lambda_{n,l}(K) = (4\pi)^{(n-1)/2}\,\frac{l!\,\Gamma((n-1)/2)}{\Gamma(l + n - 1)}
  \int_{-1}^1 K(t)\,C_l^{(n-1)/2}(t)\,(1 - t^2)^{(n-2)/2}\,dt.$$ -/
def funkHeckeEigenvalueGeneral (n l : ℕ) (K : ℝ → ℝ) : ℝ :=
  (4 * Real.pi) ^ (((n : ℝ) - 1) / 2) *
    ((Nat.factorial l : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2) /
      Real.Gamma ((l : ℝ) + (n : ℝ) - 1)) *
    ∫ t in (-1 : ℝ)..1, K t *
      (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t *
      (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)

/-- Definitional unfolding of `MvPolynomial.funkHeckeEigenvalueGeneral`. -/
theorem funkHeckeEigenvalueGeneral_def (n l : ℕ) (K : ℝ → ℝ) :
    funkHeckeEigenvalueGeneral n l K =
      (4 * Real.pi) ^ (((n : ℝ) - 1) / 2) *
        ((Nat.factorial l : ℝ) * Real.Gamma (((n : ℝ) - 1) / 2) /
          Real.Gamma ((l : ℝ) + (n : ℝ) - 1)) *
        ∫ t in (-1 : ℝ)..1, K t *
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t *
          (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) := rfl

@[simp, grind =]
theorem funkHeckeEigenvalueGeneral_zero_right (n l : ℕ) :
    funkHeckeEigenvalueGeneral n l (fun _ ↦ 0) = 0 := by
  simp [funkHeckeEigenvalueGeneral_def]

/-- Scaling linearity of `MvPolynomial.funkHeckeEigenvalueGeneral`. -/
theorem funkHeckeEigenvalueGeneral_const_mul (n l : ℕ) (c : ℝ) (K : ℝ → ℝ) :
    funkHeckeEigenvalueGeneral n l (fun t ↦ c * K t) = c * funkHeckeEigenvalueGeneral n l K := by
  rw [funkHeckeEigenvalueGeneral_def, funkHeckeEigenvalueGeneral_def,
    show (fun t : ℝ ↦ c * K t * (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t *
        (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) =
      fun t ↦ c * (K t * (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t *
        (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) by ext t; ring,
    intervalIntegral.integral_const_mul]; ring

/-- Negation linearity of `MvPolynomial.funkHeckeEigenvalueGeneral`. -/
theorem funkHeckeEigenvalueGeneral_neg (n l : ℕ) (K : ℝ → ℝ) :
    funkHeckeEigenvalueGeneral n l (fun t ↦ -K t) = -funkHeckeEigenvalueGeneral n l K := by
  simpa using funkHeckeEigenvalueGeneral_const_mul n l (-1) K

/-- Additivity of `MvPolynomial.funkHeckeEigenvalueGeneral` on weighted interval-integrable
profiles. -/
theorem funkHeckeEigenvalueGeneral_add (n l : ℕ) {K₁ K₂ : ℝ → ℝ}
    (hK₁ : IntervalIntegrable (fun t : ℝ ↦ K₁ t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1)
    (hK₂ : IntervalIntegrable (fun t : ℝ ↦ K₂ t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1) :
    funkHeckeEigenvalueGeneral n l (fun t ↦ K₁ t + K₂ t) =
      funkHeckeEigenvalueGeneral n l K₁ + funkHeckeEigenvalueGeneral n l K₂ := by
  have hC : ContinuousOn
      (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t)
      (uIcc (-1 : ℝ) 1) :=
    (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).continuous.continuousOn
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ K₁ t * (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t *
        (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) volume (-1) 1 := by
    simpa [mul_assoc, mul_left_comm] using hK₁.continuousOn_mul hC
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ K₂ t * (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t *
        (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) volume (-1) 1 := by
    simpa [mul_assoc, mul_left_comm] using hK₂.continuousOn_mul hC
  simp only [funkHeckeEigenvalueGeneral_def, add_mul]
  rw [intervalIntegral.integral_add hi1 hi2, mul_add]

/-- Equivalence between the Gamma–Gegenbauer prefactor of `funkHeckeEigenvalueGeneral` and the
sphere-area normalization $\omega_{n-1} / C_l^{(n-1)/2}(1)$, proved via Legendre duplication. -/
theorem funkHeckeEigenvalueGeneral_eq_roundSphereVolume_mul {n : ℕ} (hn : 2 ≤ n) (l : ℕ)
    (K : ℝ → ℝ) :
    funkHeckeEigenvalueGeneral n l K =
      (TauCeti.roundSphereVolume (n - 1) /
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval 1) *
      ∫ t in (-1 : ℝ)..1, K t *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 1) / 2) l).eval t *
        (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) := by
  rw [funkHeckeEigenvalueGeneral_def]
  congr 1
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let lam : ℝ := ((n : ℝ) - 1) / 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hsub : (((n - 1 : ℕ) : ℝ) + 1) / 2 = lam + 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; dsimp only [lam]; ring
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hsub,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam l,
    show 2 * lam = (n : ℝ) - 1 by dsimp only [lam]; ring,
    show (l : ℝ) + ((n : ℝ) - 1) = (l : ℝ) + (n : ℝ) - 1 by ring]
  have hdup := Real.Gamma_mul_Gamma_add_half lam
  rw [show 2 * lam = (n : ℝ) - 1 by dsimp only [lam]; ring] at hdup
  have h4pi : (4 * Real.pi) ^ lam = (2 : ℝ) ^ (2 * lam) * Real.pi ^ lam := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
  have hpi : Real.pi ^ (lam + 1 / 2) = Real.pi ^ lam * Real.sqrt Real.pi := by
    rw [Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow]
  have h2pow : (2 : ℝ) ^ (2 * lam) * (2 : ℝ) ^ (1 - ((n : ℝ) - 1)) = 2 := by
    rw [← Real.rpow_add two_pos, show 2 * lam + (1 - ((n : ℝ) - 1)) = 1 by dsimp only [lam]; ring,
      Real.rpow_one]
  have hG1 : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma ((l : ℝ) + (n : ℝ) - 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
  have hfac : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  change (4 * Real.pi) ^ lam * ((Nat.factorial l : ℝ) * Real.Gamma lam /
      Real.Gamma ((l : ℝ) + (n : ℝ) - 1)) = _
  rw [h4pi, hpi]
  field_simp [hG1, hG2, hG3, hfac]
  rw [show (2 * lam + 1) / 2 = lam + 1 / 2 by ring, mul_assoc, hdup]
  calc (2 : ℝ) ^ (2 * lam) *
        (Real.Gamma ((n : ℝ) - 1) * (2 : ℝ) ^ (1 - ((n : ℝ) - 1)) * Real.sqrt Real.pi)
      = ((2 : ℝ) ^ (2 * lam) * (2 : ℝ) ^ (1 - ((n : ℝ) - 1))) *
          Real.sqrt Real.pi * Real.Gamma ((n : ℝ) - 1) := by ring
    _ = 2 * Real.sqrt Real.pi * Real.Gamma ((n : ℝ) - 1) := by rw [h2pow]

end Eigenvalue

/-! ### Section 2: General-dimensional Funk–Hecke theorem -/

section FunkHeckeTheorem

/-- Every product $\eta \mapsto K(\langle \xi, \eta \rangle)\,Y(\eta)$ of a weighted
interval-integrable zonal profile and a continuous spherical harmonic is integrable on
$\mathbb{S}^n$ ($n \ge 1$). -/
theorem integrable_toSphere_comp_inner_mul_harmonic_general {n l : ℕ} (hn : 1 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {K : ℝ → ℝ}
    (hK : IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1)
    (Y : sphericalHarmonicSubmodule (Fin (n + 1)) l) :
    Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        K ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫ *
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) η)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have hKS := integrable_toSphere_comp_inner hn ξ hK
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn Y.val.continuous.continuousOn
  refine (hKS.norm.mul_const C).mono'
    (hKS.aestronglyMeasurable.mul Y.val.continuous.aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC η (mem_univ η)) (norm_nonneg _)

private lemma exists_polynomial_weighted_L1_near {n : ℕ} (hn : 2 ≤ n) {K : ℝ → ℝ}
    (hK : IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ,
      ∫ t in Icc (-1 : ℝ) 1, |K t - P.eval t| * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) ≤ ε := by
  let w : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp_nn : 0 ≤ ((n : ℝ) - 2) / 2 := by linarith
  have hw_nn : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ w t := fun t ht ↦
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  have hw_le_one : ∀ t ∈ Icc (-1 : ℝ) 1, w t ≤ 1 := fun t ht ↦
    Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) hexp_nn
  have hw_cont : ContinuousOn w (Icc (-1 : ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hexp_nn
  have hKw_Icc : IntegrableOn (fun t ↦ K t * w t) (Icc (-1 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hK)
  let I_m (m : ℕ) : Set ℝ := Icc (-1 + 1 / ((m : ℝ) + 2)) (1 - 1 / ((m : ℝ) + 2))
  let K_m (m : ℕ) : ℝ → ℝ := (I_m m).indicator K
  have hK_meas_Icc : AEStronglyMeasurable K (volume.restrict (Icc (-1 : ℝ) 1)) := by
    have hIoo : AEStronglyMeasurable K (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      have hsub := hKw_Icc.mono_set Ioo_subset_Icc_self
      have hmul := hsub.aestronglyMeasurable.mul
        ((by fun_prop : Measurable fun t : ℝ ↦ (1 - t ^ 2) ^ (-(((n : ℝ) - 2) / 2)))
          |>.aestronglyMeasurable)
      refine hmul.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      dsimp only [Pi.mul_apply, w]
      rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hIoo
  have htend : Tendsto
      (fun m : ℕ ↦ ∫ t in Icc (-1 : ℝ) 1, |K t - K_m m t| * w t) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _t in Icc (-1 : ℝ) 1, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ |K t * w t|)
      (fun m ↦ ((hK_meas_Icc.sub (hK_meas_Icc.indicator measurableSet_Icc)).norm).mul
        (hw_cont.aestronglyMeasurable measurableSet_Icc))
      hKw_Icc.norm (fun m ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hw_nn t ht), abs_mul,
        abs_of_nonneg (hw_nn t ht)]
      by_cases htm : t ∈ I_m m
      · simp [K_m, htm, mul_nonneg (abs_nonneg _) (hw_nn t ht)]
      · simp [K_m, htm]
    · have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)), t ∈ Ioo (-1 : ℝ) 1 := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hIoo_ae] with t ht
      have hmin : 0 < min (1 + t) (1 - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hmin
      refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
      have hstep : 1 / ((m : ℝ) + 2) < min (1 + t) (1 - t) := by
        calc 1 / ((m : ℝ) + 2) ≤ 1 / ((M : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast (by omega : M + 1 ≤ m + 2))
          _ < min (1 + t) (1 - t) := hM
      have htm : t ∈ I_m m := ⟨by linarith [lt_min_iff.mp hstep], by linarith [lt_min_iff.mp hstep]⟩
      simp [K_m, htm]
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend (ε / 3) (by positivity)
  have htail : ∫ t in Icc (-1 : ℝ) 1, |K t - K_m m t| * w t ≤ ε / 3 := by
    have hnn : 0 ≤ ∫ t in Icc (-1 : ℝ) 1, |K t - K_m m t| * w t :=
      setIntegral_nonneg measurableSet_Icc fun t ht ↦ mul_nonneg (abs_nonneg _) (hw_nn t ht)
    have hdist := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact hdist.le
  let δ : ℝ := 1 / ((m : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let c₀ : ℝ := (1 - (1 - δ) ^ 2) ^ (((n : ℝ) - 2) / 2)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by nlinarith) _
  have hKm_int : IntegrableOn (K_m m) (Icc (-1 : ℝ) 1) volume := by
    refine (hKw_Icc.norm.const_mul c₀⁻¹).mono'
      (hK_meas_Icc.indicator measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases htm : t ∈ I_m m
    · have ht_abs : |t| ≤ 1 - δ := abs_le.mpr ⟨by linarith [htm.1], htm.2⟩
      have h1t : 1 - (1 - δ) ^ 2 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      have hw_ge : c₀ ≤ w t := Real.rpow_le_rpow (by nlinarith) h1t hexp_nn
      simp only [K_m, indicator_of_mem htm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn t ht)]
      rw [← div_eq_inv_mul, le_div_iff₀ hc₀_pos]
      exact mul_le_mul_of_nonneg_left hw_ge (abs_nonneg _)
    · simp only [K_m, indicator_of_notMem htm, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hc₀_pos.le) (norm_nonneg _)
  obtain ⟨g, _, hKm_g, hg_cont, hg_int⟩ :=
    hKm_int.exists_hasCompactSupport_integral_sub_le (ε := ε / 3) (by positivity)
  obtain ⟨P, hPg⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg_cont.continuousOn
    (ε / 6) (by positivity)
  have hP_int : IntegrableOn (fun t ↦ P.eval t) (Icc (-1 : ℝ) 1) volume :=
    P.continuous.continuousOn.integrableOn_Icc
  have hKm_g_w : ∫ t in Icc (-1 : ℝ) 1, |K_m m t - g t| * w t ≤ ε / 3 := by
    refine (integral_mono_of_nonneg ?_ (hKm_int.sub hg_int).norm ?_).trans hKm_g
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (abs_nonneg _) (hw_nn t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs] using mul_le_of_le_one_right (abs_nonneg _) (hw_le_one t ht)
  have hg_P_w : ∫ t in Icc (-1 : ℝ) 1, |g t - P.eval t| * w t ≤ ε / 3 := by
    refine (integral_mono_of_nonneg ?_ (integrableOn_const (C := ε / 6) (by simp)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (abs_nonneg _) (hw_nn t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      calc |g t - P.eval t| * w t ≤ |g t - P.eval t| :=
            mul_le_of_le_one_right (abs_nonneg _) (hw_le_one t ht)
        _ ≤ ε / 6 := by rw [abs_sub_comm]; exact (hPg t ht).le
    · rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; ring
  have hint_tail : IntegrableOn (fun t ↦ |K t - K_m m t| * w t) (Icc (-1 : ℝ) 1) volume := by
    refine hKw_Icc.norm.mono'
      (((hK_meas_Icc.sub (hK_meas_Icc.indicator measurableSet_Icc)).norm).mul
        (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hw_nn t ht), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hw_nn t ht)]
    by_cases htm : t ∈ I_m m
    · simp [K_m, htm, mul_nonneg (abs_nonneg _) (hw_nn t ht)]
    · simp [K_m, htm]
  have hint_mid : IntegrableOn (fun t ↦ |K_m m t - g t| * w t) (Icc (-1 : ℝ) 1) volume := by
    refine (hKm_int.sub hg_int).norm.mono'
      (((hKm_int.sub hg_int).norm.aestronglyMeasurable).mul
        (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hw_nn t ht)]
    simpa [Real.norm_eq_abs] using mul_le_of_le_one_right (abs_nonneg _) (hw_le_one t ht)
  have hint_end : IntegrableOn (fun t ↦ |g t - P.eval t| * w t) (Icc (-1 : ℝ) 1) volume := by
    refine (hg_int.sub hP_int).norm.mono'
      (((hg_int.sub hP_int).norm.aestronglyMeasurable).mul
        (hw_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hw_nn t ht)]
    simpa [Real.norm_eq_abs] using mul_le_of_le_one_right (abs_nonneg _) (hw_le_one t ht)
  have hint_12 : IntegrableOn (fun t ↦ |K t - K_m m t| * w t + |K_m m t - g t| * w t)
      (Icc (-1 : ℝ) 1) volume := hint_tail.add hint_mid
  refine ⟨P, ?_⟩
  calc ∫ t in Icc (-1 : ℝ) 1, |K t - P.eval t| * w t
      ≤ ∫ t in Icc (-1 : ℝ) 1,
          ((|K t - K_m m t| * w t + |K_m m t - g t| * w t) + |g t - P.eval t| * w t) := by
        refine integral_mono_of_nonneg ?_ (hint_12.add hint_end) ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact mul_nonneg (abs_nonneg _) (hw_nn t ht)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have htri : |K t - P.eval t| ≤ |K t - K_m m t| + |K_m m t - g t| + |g t - P.eval t| := by
            linarith [abs_sub_le (K t) (K_m m t) (P.eval t),
              abs_sub_le (K_m m t) (g t) (P.eval t)]
          linarith [mul_le_mul_of_nonneg_right htri (hw_nn t ht)]
    _ = (∫ t in Icc (-1 : ℝ) 1, |K t - K_m m t| * w t) +
        (∫ t in Icc (-1 : ℝ) 1, |K_m m t - g t| * w t) +
        (∫ t in Icc (-1 : ℝ) 1, |g t - P.eval t| * w t) := by
        rw [integral_add hint_12 hint_end, integral_add hint_tail hint_mid]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add htail hKm_g_w) hg_P_w
    _ = ε := by ring

/-- **General-dimensional Funk–Hecke formula on $\mathbb{S}^n \subset \mathbb{R}^{n+1}$**
for $n \ge 2$: for every `K : ℝ → ℝ` such that `t ↦ K t * (1 - t ^ 2) ^ ((n - 2) / 2)` is
interval-integrable on `[-1, 1]`, every degree-`l` spherical harmonic
`Y ∈ sphericalHarmonicSubmodule (Fin (n + 1)) l`, and every pole `ξ ∈ Sⁿ`,
$$\int_{\mathbb{S}^n} K(\langle \xi, \eta \rangle)\,Y(\eta)\,d\sigma(\eta)
  = \lambda_{n,l}(K)\,Y(\xi).$$ -/
theorem integral_toSphere_funkHecke_of_two_le {n l : ℕ} (hn : 2 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {K : ℝ → ℝ}
    (hK : IntervalIntegrable (fun t : ℝ ↦ K t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2))
      volume (-1) 1)
    (Y : sphericalHarmonicSubmodule (Fin (n + 1)) l) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫ *
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      funkHeckeEigenvalueGeneral n l K *
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) ξ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := sphere (0 : E) 1
  let lam : ℝ := ((n : ℝ) - 1) / 2
  let w : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hlam_sub : lam - 1 / 2 = ((n : ℝ) - 2) / 2 := by dsimp only [lam]; ring
  have hw_cont : ContinuousOn w (uIcc (-1 : ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)
  have hgeg (k : ℕ) :
      ∫ η : S, (Polynomial.gegenbauerPoly ℝ lam k).eval ⟪(ξ : E), (η : E)⟫ * Y.val η
          ∂(volume : Measure E).toSphere =
        funkHeckeEigenvalueGeneral n l (fun t ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t) *
          Y.val ξ := by
    have hZ (η : S) : (Polynomial.gegenbauerPoly ℝ lam k).eval ⟪(ξ : E), (η : E)⟫ =
        (((n : ℝ) - 1) / (2 * (k : ℝ) + (n : ℝ) - 1)) * (zonalHarmonic k ξ : C(S, ℝ)) η := by
      rw [zonalHarmonic_fin_succ_apply hn k ξ η]
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : 2 * (k : ℝ) + (n : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp [h1, h2]; rfl
    simp_rw [hZ, mul_assoc]
    rw [integral_const_mul, toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos n).le,
      smul_eq_mul, funkHeckeEigenvalueGeneral_def]
    by_cases hkl : k = l
    · subst hkl
      rw [integral_zonalHarmonic_mul]
      have hsq : ∫ t in (-1 : ℝ)..1,
          (Polynomial.gegenbauerPoly ℝ lam k).eval t * (Polynomial.gegenbauerPoly ℝ lam k).eval t *
            (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) =
          Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((k : ℝ) + 2 * lam) /
            ((Nat.factorial k : ℝ) * ((k : ℝ) + lam) * (Real.Gamma lam) ^ 2) := by
        rw [show (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t *
              (Polynomial.gegenbauerPoly ℝ lam k).eval t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) =
            fun t : ℝ ↦ (1 - t ^ 2) ^ (lam - 1 / 2) *
              ((Polynomial.gegenbauerPoly ℝ lam k).eval t) ^ 2 by
              ext t; rw [hlam_sub, sq]; ring]
        exact Polynomial.integral_gegenbauerPoly_sq hlam k
      change (((n : ℝ) - 1) / (2 * (k : ℝ) + (n : ℝ) - 1)) *
          (TauCeti.roundSphereVolume n * Y.val ξ) =
        ((4 * Real.pi) ^ lam *
          ((Nat.factorial k : ℝ) * Real.Gamma lam / Real.Gamma ((k : ℝ) + (n : ℝ) - 1)) *
          ∫ t in (-1 : ℝ)..1, (Polynomial.gegenbauerPoly ℝ lam k).eval t *
            (Polynomial.gegenbauerPoly ℝ lam k).eval t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) *
          Y.val ξ
      rw [hsq, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
        show ((n : ℝ) + 1) / 2 = lam + 1 by dsimp only [lam]; ring,
        Real.Gamma_add_one hlam.ne',
        show (k : ℝ) + 2 * lam = (k : ℝ) + (n : ℝ) - 1 by dsimp only [lam]; ring]
      have h4pi : (4 * Real.pi) ^ lam = (2 : ℝ) ^ (2 * lam) * Real.pi ^ lam := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      have hpi : Real.pi ^ (lam + 1) = Real.pi ^ lam * Real.pi := by
        rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
      have h2pow : (2 : ℝ) ^ (2 * lam) * (2 : ℝ) ^ (1 - 2 * lam) = 2 := by
        rw [← Real.rpow_add two_pos, show 2 * lam + (1 - 2 * lam) = 1 by ring, Real.rpow_one]
      have hG1 : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
      have hG2 : Real.Gamma ((k : ℝ) + (n : ℝ) - 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hkl1 : (k : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [h4pi, hpi, show (n : ℝ) - 1 = 2 * lam by dsimp only [lam]; ring,
        show 2 * (k : ℝ) + (n : ℝ) - 1 = 2 * ((k : ℝ) + lam) by dsimp only [lam]; ring]
      field_simp [hG1, hG2, hfac, hlam.ne', hkl1]
      rw [mul_assoc, h2pow, mul_comm]
    · have horth_g : ∫ t in (-1 : ℝ)..1,
          (Polynomial.gegenbauerPoly ℝ lam k).eval t * (Polynomial.gegenbauerPoly ℝ lam l).eval t *
            (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2) = 0 := by
        rw [show (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t *
              (Polynomial.gegenbauerPoly ℝ lam l).eval t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) =
            fun t : ℝ ↦ (1 - t ^ 2) ^ (lam - 1 / 2) *
              (Polynomial.gegenbauerPoly ℝ lam k).eval t *
              (Polynomial.gegenbauerPoly ℝ lam l).eval t by ext t; rw [hlam_sub]; ring]
        exact Polynomial.integral_gegenbauerPoly_mul_eq_zero hlam hkl
      rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic k ξ).property with ⟨p, hp, hpeq⟩
      rcases mem_sphericalHarmonicSubmodule_iff.mp Y.property with ⟨q, hq, hqeq⟩
      change (((n : ℝ) - 1) / (2 * (k : ℝ) + (n : ℝ) - 1)) *
          (TauCeti.roundSphereVolume n *
            ∫ η : S, (zonalHarmonic k ξ : C(S, ℝ)) η * Y.val η ∂uniformSphereMeasure E) =
        ((4 * Real.pi) ^ lam *
          ((Nat.factorial l : ℝ) * Real.Gamma lam / Real.Gamma ((l : ℝ) + (n : ℝ) - 1)) *
          ∫ t in (-1 : ℝ)..1, (Polynomial.gegenbauerPoly ℝ lam k).eval t *
            (Polynomial.gegenbauerPoly ℝ lam l).eval t * (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) *
          Y.val ξ
      rw [← hpeq, ← hqeq, integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp hq hkl,
        horth_g, mul_zero, mul_zero, mul_zero, zero_mul]
  have hpoly (P : Polynomial ℝ) :
      ∫ η : S, P.eval ⟪(ξ : E), (η : E)⟫ * Y.val η ∂(volume : Measure E).toSphere =
        funkHeckeEigenvalueGeneral n l (fun t ↦ P.eval t) * Y.val ξ := by
    obtain ⟨c, hP⟩ := exists_gegenbauerPoly_expansion hlam P.natDegree P le_rfl
    have hev (t : ℝ) : P.eval t =
        ∑ k ∈ Finset.range (P.natDegree + 1), c k * (Polynomial.gegenbauerPoly ℝ lam k).eval t := by
      conv_lhs => rw [hP]
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C]
    simp_rw [hev, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum (f := fun k (η : S) ↦
          c k * ((Polynomial.gegenbauerPoly ℝ lam k).eval ⟪(ξ : E), (η : E)⟫ * Y.val η)) _
        fun k _ ↦ ((integrable_toSphere_comp_inner_mul_harmonic_general (by omega : 1 ≤ n) ξ
          (((Polynomial.gegenbauerPoly ℝ lam k).continuous.continuousOn.mul hw_cont)
            |>.intervalIntegrable) Y).const_mul (c k)),
      funkHeckeEigenvalueGeneral_def]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum (f := fun k t ↦
          c k * ((Polynomial.gegenbauerPoly ℝ lam k).eval t *
            ((Polynomial.gegenbauerPoly ℝ lam l).eval t * w t)))
        fun k _ ↦ (continuousOn_const.mul
          ((Polynomial.gegenbauerPoly ℝ lam k).continuous.continuousOn.mul
            ((Polynomial.gegenbauerPoly ℝ lam l).continuous.continuousOn.mul
              hw_cont))).intervalIntegrable]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, intervalIntegral.integral_const_mul, hgeg k,
      funkHeckeEigenvalueGeneral_def]
    simp_rw [mul_assoc]; ring
  obtain ⟨CY, hCY⟩ := isCompact_univ.exists_bound_of_continuousOn Y.val.continuous.continuousOn
  set C1 : ℝ := max CY 0
  set ω : ℝ := TauCeti.roundSphereVolume (n - 1)
  have hω_pos : 0 < ω := TauCeti.roundSphereVolume_pos (n - 1)
  set M : ℝ := ω * (C1 + |Y.val ξ|)
  let I (g : ℝ → ℝ) : ℝ := ∫ η : S, g ⟪(ξ : E), (η : E)⟫ * Y.val η ∂(volume : Measure E).toSphere
  let Δ (g : ℝ → ℝ) : ℝ := I g - funkHeckeEigenvalueGeneral n l g * Y.val ξ
  have hIcc_of {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-1) 1) :
      IntegrableOn h (Icc (-1 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hh)
  have hw_nn : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ w t := fun t ht ↦
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  have hdiff (g : ℝ → ℝ)
      (hg : IntervalIntegrable (fun t : ℝ ↦ g t * w t) volume (-1) 1) :
      |Δ K - Δ g| ≤ M * ∫ t in Icc (-1 : ℝ) 1, |K t - g t| * w t := by
    have hKg_abs : IntervalIntegrable (fun t : ℝ ↦ |K t - g t| * w t) volume (-1) 1 := by
      refine ((hK.sub hg).norm).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hw_nn t ⟨ht.1.le, ht.2⟩)]
    have h1 : |I K - I g| ≤ ω * C1 * ∫ t in Icc (-1 : ℝ) 1, |K t - g t| * w t := by
      dsimp only [I]
      rw [← integral_sub
        (integrable_toSphere_comp_inner_mul_harmonic_general (by omega : 1 ≤ n) ξ hK Y)
        (integrable_toSphere_comp_inner_mul_harmonic_general (by omega : 1 ≤ n) ξ hg Y)]
      refine abs_integral_le_integral_abs.trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((integrable_toSphere_comp_inner (by omega : 1 ≤ n) ξ hKg_abs).mul_const C1)
          (ae_of_all _ fun η ↦ ?_)).trans_eq ?_)
      · dsimp only; rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((hCY η (mem_univ η)).trans (le_max_left _ _)) (abs_nonneg _)
      · rw [integral_mul_const, integral_toSphere_comp_inner (by omega : 1 ≤ n) ξ hKg_abs,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          Measure.restrict_congr_set Ioc_ae_eq_Icc]; ring
    have h2 : |funkHeckeEigenvalueGeneral n l K * Y.val ξ -
          funkHeckeEigenvalueGeneral n l g * Y.val ξ| ≤
        ω * |Y.val ξ| * ∫ t in Icc (-1 : ℝ) 1, |K t - g t| * w t := by
      have hC_cont : ContinuousOn (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam l).eval t)
          (uIcc (-1 : ℝ) 1) := (Polynomial.gegenbauerPoly ℝ lam l).continuous.continuousOn
      have hC1_pos : 0 < (Polynomial.gegenbauerPoly ℝ lam l).eval 1 :=
        Polynomial.eval_one_gegenbauerPoly_pos hlam l
      have hK_C : IntervalIntegrable
          (fun t : ℝ ↦ K t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t) volume (-1) 1 := by
        simpa [mul_assoc, mul_left_comm] using hK.continuousOn_mul hC_cont
      have hg_C : IntervalIntegrable
          (fun t : ℝ ↦ g t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t) volume (-1) 1 := by
        simpa [mul_assoc, mul_left_comm] using hg.continuousOn_mul hC_cont
      rw [← sub_mul, abs_mul, funkHeckeEigenvalueGeneral_eq_roundSphereVolume_mul hn l K,
        funkHeckeEigenvalueGeneral_eq_roundSphereVolume_mul hn l g, ← mul_sub,
        ← intervalIntegral.integral_sub hK_C hg_C, abs_mul,
        abs_of_pos (div_pos hω_pos hC1_pos),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hstep : |∫ t in Icc (-1 : ℝ) 1,
            (K t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t -
              g t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t)| ≤
          (Polynomial.gegenbauerPoly ℝ lam l).eval 1 *
            ∫ t in Icc (-1 : ℝ) 1, |K t - g t| * w t := by
        refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((hIcc_of hKg_abs).const_mul ((Polynomial.gegenbauerPoly ℝ lam l).eval 1)) ?_).trans_eq
          (integral_const_mul _ _))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [show K t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t -
            g t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t =
          (Polynomial.gegenbauerPoly ℝ lam l).eval t * ((K t - g t) * w t) by ring,
          abs_mul, abs_mul, abs_of_nonneg (hw_nn t ht)]
        exact mul_le_mul_of_nonneg_right
          (Polynomial.abs_gegenbauerPoly_eval_le_eval_one hlam l ht)
          (mul_nonneg (abs_nonneg _) (hw_nn t ht))
      calc ω / (Polynomial.gegenbauerPoly ℝ lam l).eval 1 *
            |∫ t in Icc (-1 : ℝ) 1,
              (K t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t -
                g t * (Polynomial.gegenbauerPoly ℝ lam l).eval t * w t)| * |Y.val ξ|
          ≤ ω / (Polynomial.gegenbauerPoly ℝ lam l).eval 1 *
              ((Polynomial.gegenbauerPoly ℝ lam l).eval 1 *
                ∫ t in Icc (-1 : ℝ) 1, |K t - g t| * w t) * |Y.val ξ| := by gcongr
        _ = ω * |Y.val ξ| * ∫ t in Icc (-1 : ℝ) 1, |K t - g t| * w t := by
            field_simp [hC1_pos.ne']
    have htri := abs_sub (I K - I g)
      (funkHeckeEigenvalueGeneral n l K * Y.val ξ - funkHeckeEigenvalueGeneral n l g * Y.val ξ)
    have heq : Δ K - Δ g = (I K - I g) -
        (funkHeckeEigenvalueGeneral n l K * Y.val ξ -
            funkHeckeEigenvalueGeneral n l g * Y.val ξ) := by
      dsimp only [Δ]; ring
    rw [heq]; dsimp only [M] at *; linarith
  have hΔ_le : ∀ ε > 0, |Δ K| ≤ ε := fun ε hε ↦ by
    have hM0 : 0 ≤ M := by positivity
    have hM1 : 0 < M + 1 := by linarith
    obtain ⟨P, hP⟩ := exists_polynomial_weighted_L1_near hn hK (ε := ε / (M + 1)) (by positivity)
    have hd := hdiff (fun t ↦ P.eval t)
      ((P.continuous.continuousOn.mul hw_cont).intervalIntegrable)
    rw [show Δ (fun t ↦ P.eval t) = 0 from sub_eq_zero.mpr (hpoly P), sub_zero] at hd
    calc |Δ K| ≤ M * ∫ t in Icc (-1 : ℝ) 1, |K t - P.eval t| * w t := hd
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hP hM0
      _ ≤ (M + 1) * (ε / (M + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hM1.ne'
  exact sub_eq_zero.mp (by
    by_contra hne; have hpos : 0 < |Δ K| := abs_pos.mpr hne
    linarith [hΔ_le (|Δ K| / 2) (by positivity)])

/-- Corollary of `integral_toSphere_funkHecke_of_two_le` for any zonal profile `K` continuous on
`[-1, 1]`. -/
theorem integral_toSphere_funkHecke_of_continuousOn {n l : ℕ} (hn : 2 ≤ n)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {K : ℝ → ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1))
    (Y : sphericalHarmonicSubmodule (Fin (n + 1)) l) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        K ⟪(ξ : EuclideanSpace ℝ (Fin (n + 1))), (η : EuclideanSpace ℝ (Fin (n + 1)))⟫ *
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere =
      funkHeckeEigenvalueGeneral n l K *
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) ξ := by
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hK' : ContinuousOn K (uIcc (-1 : ℝ) 1) := by
    rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hw : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 2) / 2)) (uIcc (-1 : ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)
  exact integral_toSphere_funkHecke_of_two_le hn ξ (hK'.mul hw).intervalIntegrable Y

end FunkHeckeTheorem

/-! ### Section 3: Dimension `n = 2` witness recovering the 3D Funk–Hecke eigenvalue -/

section Witness

private lemma gegenbauerPoly_half_eq_legendre (l : ℕ) :
    Polynomial.gegenbauerPoly ℝ (1 / 2) l = Polynomial.legendre l := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hgeg := Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly hhalf l
  rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    show (l : ℝ) + 2 * (1 / 2 : ℝ) - 1 = (l : ℝ) by ring,
    show (l : ℝ) + (1 / 2 : ℝ) - 1 / 2 = (l : ℝ) by ring,
    div_self (by
      rw [Ring.choose_natCast, Nat.choose_self]; norm_num),
    map_one, one_mul] at hgeg
  have hreg : ∀ k < l, (k : ℝ) + (l : ℝ) + 0 + 0 + 1 ≠ 0 := fun k _ ↦ by positivity
  have hode : (1 - Polynomial.X ^ 2) * (Polynomial.legendre l).derivative.derivative +
      (Polynomial.C (0 - 0 : ℝ) - Polynomial.C (0 + 0 + 2 : ℝ) * Polynomial.X) *
        (Polynomial.legendre l).derivative +
      Polynomial.C ((l : ℝ) * ((l : ℝ) + 0 + 0 + 1)) * Polynomial.legendre l = 0 := by
    have hL := Polynomial.legendre_ode l
    rw [Function.iterate_succ_apply', Function.iterate_one] at hL
    simp only [sub_self, map_zero, zero_sub, zero_add, add_zero]
    linear_combination hL
  have huniq := Polynomial.eq_C_mul_jacobiPoly_of_ode (K := ℝ) 0 0 l hreg
    (Polynomial.natDegree_legendre l).le hode
  have hev := congrArg (Polynomial.eval (1 : ℝ)) huniq
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.legendre_eval_one,
    Polynomial.eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one] at hev
  rw [hgeg, huniq, ← hev, map_one, one_mul]

/-- Consistency witness at `n = 2` ($\mathbb{S}^2 \subset \mathbb{R}^3$):
`funkHeckeEigenvalueGeneral 2 l K` agrees identically with the 3D Legendre eigenvalue
`funkHeckeEigenvalue l K`. -/
theorem funkHeckeEigenvalueGeneral_two_eq (l : ℕ) (K : ℝ → ℝ) :
    funkHeckeEigenvalueGeneral 2 l K = funkHeckeEigenvalue l K := by
  rw [funkHeckeEigenvalueGeneral_def, funkHeckeEigenvalue_def]
  have h1 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have h2 : (((2 : ℕ) : ℝ) - 2) / 2 = 0 := by norm_num
  have h3 : (l : ℝ) + ((2 : ℕ) : ℝ) - 1 = (l : ℝ) + 1 := by push_cast; ring
  have h4pi : (4 * Real.pi) ^ (1 / 2 : ℝ) = 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hfac : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [h1, h2, h3, h4pi, Real.Gamma_one_half_eq, Real.Gamma_nat_eq_factorial,
    gegenbauerPoly_half_eq_legendre]
  simp only [Real.rpow_zero, mul_one]
  rw [show (fun t : ℝ ↦ K t * (Polynomial.legendre l).eval t) =
      fun t : ℝ ↦ (Polynomial.legendre l).eval t * K t by ext t; ring]
  congr 1
  field_simp [hfac]
  rw [Real.sq_sqrt Real.pi_pos.le]

end Witness

end MvPolynomial
