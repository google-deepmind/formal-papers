module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Three-Dimensional Funk–Hecke Formula, Zonal Legendre Identification, and Chord Integrals

On the unit sphere $S^2 \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) equipped with
`volume.toSphere` and `uniformSphereMeasure`, we establish:
1. Exact 3D surface area `4 * π`, the scaling bridge to `uniformSphereMeasure`, and Archimedes'
   hat-box pushforward `(volume.toSphere).map (⟪x, ·⟫) = (2 * π) • volume|_{[-1, 1]}`.
2. The 3D harmonic dimension `finrank ℝ (harmonicSubmodule (Fin 3) ℝ n) = 2 * n + 1` and the
   identification `zonalHarmonic n x y = (2 * n + 1) * (Polynomial.legendre n).eval ⟪x, y⟫`.
3. The 3D **Funk–Hecke formula** for every `IntervalIntegrable f volume (-1) 1` and degree-`n`
   spherical harmonic `Y ∈ sphericalHarmonicSubmodule (Fin 3) n`.
4. Exact chord identities and weakly singular `‖x - y‖⁻¹` Bochner/Lebesgue integrals over
   caps `{y | ‖x - y‖ ≤ δ}` (`2 * π * min δ 2`) and `S²` (`4 * π`), plus witnesses.

## Main declarations

* `MvPolynomial.toSphere_volume_fin_three_univ`, `MvPolynomial.toSphere_volume_fin_three_real_univ`,
  `MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure`,
  `MvPolynomial.map_inner_toSphere_fin_three`,
  `MvPolynomial.integrable_toSphere_comp_inner_fin_three_iff`,
  `MvPolynomial.integrable_toSphere_comp_inner_fin_three`,
  `MvPolynomial.integral_toSphere_comp_inner_fin_three`,
  `MvPolynomial.lintegral_toSphere_comp_inner_fin_three`.
* `MvPolynomial.finrank_harmonicSubmodule_fin_three`, `MvPolynomial.zonalHarmonic_fin_three_apply`.
* `MvPolynomial.funkHeckeEigenvalue`, `MvPolynomial.funkHeckeEigenvalue_def`,
  `MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic`,
  `MvPolynomial.integral_toSphere_funkHecke_fin_three`.
* `MvPolynomial.one_sub_inner_eq_half_norm_sub_sq`,
  `MvPolynomial.norm_sub_eq_sqrt_two_mul_one_sub_inner`,
  `MvPolynomial.integrable_toSphere_inv_norm_sub`, `MvPolynomial.integral_toSphere_inv_norm_sub`,
  `MvPolynomial.lintegral_toSphere_inv_norm_sub`, `MvPolynomial.integral_toSphere_inv_norm_sub_cap`,
  `MvPolynomial.lintegral_toSphere_inv_norm_sub_cap`,
  `MvPolynomial.lintegral_toSphere_indicator_inv_norm_sub_cap`.
* Witnesses: `MvPolynomial.funkHeckeEigenvalue_{zero,one,two}_const_one`,
  `MvPolynomial.funkHeckeEigenvalue_inv_sqrt_two_sub_{zero,one,two}`,
  `MvPolynomial.zonalHarmonic_fin_three_two_apply`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace MvPolynomial

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Section 1: 3D unit sphere surface area and zonal pushforward -/

section SurfaceAreaAndZonalPushforward

/-- Total polar surface measure of the unit sphere $S^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem toSphere_volume_fin_three_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]; congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hP : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hG, hP]; field_simp [hs]; ring

/-- Real-valued surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem toSphere_volume_fin_three_real_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * Real.pi := by
  rw [Measure.real, toSphere_volume_fin_three_univ, ENNReal.toReal_ofReal (by positivity)]

/-- Polar surface measure on $S^2 \subset \mathbb{R}^3$ equals $4\pi$ times the uniform probability
measure `uniformSphereMeasure`. -/
theorem toSphere_volume_fin_three_eq_smul_uniformSphereMeasure :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (4 * Real.pi) • uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  rw [uniformSphereMeasure_def, toSphere_volume_fin_three_univ, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- **Archimedes' hat-box pushforward on $S^2$**: for any pole $x \in S^2$, pushing
`volume.toSphere` forward along $y \mapsto \langle x, y \rangle$ yields $2\pi$ times Lebesgue
measure on $[-1, 1]$. -/
theorem map_inner_toSphere_fin_three (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Icc (-1 : ℝ) 1) := by
  have hmeas : Measurable (fun y : S² ↦ ⟪(x : ℝ³), (y : ℝ³)⟫) := by fun_prop
  have hmap := map_inner_uniformSphereMeasure (E := ℝ³)
    (by rw [finrank_euclideanSpace_fin]; norm_num) (x : ℝ³)
  rw [finrank_euclideanSpace_fin, norm_eq_of_mem_sphere x,
    show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, betaMeasure_one_one,
    show (fun t : ℝ ↦ 1 * (-1 + 2 * t)) = fun t ↦ -1 + (1 - (-1 : ℝ)) * t by ext t; ring,
    map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1), uniformMeasure_eq_smul] at hmap
  rw [toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
    Measure.map_smul _ hmeas.aemeasurable, hmap, smul_smul, show (1 - (-1 : ℝ)) = 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by positivity),
    show 4 * Real.pi * (2 : ℝ)⁻¹ = 2 * Real.pi by ring,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma aemeasurable_inner_toSphere (x : S²) :
    AEMeasurable (fun y : S² ↦ ⟪(x : ℝ³), (y : ℝ³)⟫)
      (volume : Measure ℝ³).toSphere :=
  (Continuous.measurable (by fun_prop)).aemeasurable

/-- A measurable zonal profile $y \mapsto f(\langle x, y \rangle)$ is integrable on $S^2$ if and
only if $f$ is interval-integrable on $[-1, 1]$. -/
theorem integrable_toSphere_comp_inner_fin_three_iff
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (-1 : ℝ) 1))) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ↔
      IntervalIntegrable f volume (-1) 1 := by
  have hf_map : AEStronglyMeasurable f ((volume : Measure ℝ³).toSphere.map
      (fun y : S² ↦ ⟪(x : ℝ³), (y : ℝ³)⟫)) := by
    rw [map_inner_toSphere_fin_three x]; exact hf.smul_measure _
  change Integrable (f ∘ fun y : S² ↦ ⟪(x : ℝ³), (y : ℝ³)⟫) _ ↔ _
  rw [← integrable_map_measure hf_map (aemeasurable_inner_toSphere x),
    map_inner_toSphere_fin_three x,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    ← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Every `IntervalIntegrable f volume (-1) 1` pulls back to an integrable zonal function on
$S^2$. -/
theorem integrable_toSphere_comp_inner_fin_three
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  (integrable_toSphere_comp_inner_fin_three_iff x
    ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume) (f := f)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : (-1 : ℝ) ≤ 1)).mp hf)).aestronglyMeasurable).mpr hf

/-- **Zonal Bochner integral on $S^2$**: for any `IntervalIntegrable f volume (-1) 1` and pole
$x \in S^2$, $\int_{S^2} f(\langle x, y \rangle)\,d\sigma(y) = 2\pi \int_{-1}^1 f(t)\,dt$. -/
theorem integral_toSphere_comp_inner_fin_three
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, f t := by
  have hIcc : IntegrableOn f (Icc (-1 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume) (f := f)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hf)
  have hf_map : AEStronglyMeasurable f ((volume : Measure ℝ³).toSphere.map
      (fun y : S² ↦ ⟪(x : ℝ³), (y : ℝ³)⟫)) := by
    rw [map_inner_toSphere_fin_three x]; exact hIcc.aestronglyMeasurable.smul_measure _
  rw [← integral_map (aemeasurable_inner_toSphere x) hf_map, map_inner_toSphere_fin_three x,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- **Zonal Lebesgue integral on $S^2$**: for any a.e.-measurable
$g : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$ on $[-1, 1]$ and pole $x \in S^2$,
$\int^-_{S^2} g(\langle x, y \rangle)\,d\sigma(y) = (2\pi) \int^-_{[-1, 1]} g(t)\,dt$. -/
theorem lintegral_toSphere_comp_inner_fin_three
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Icc (-1 : ℝ) 1))) :
    ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Icc (-1 : ℝ) 1, g t := by
  have hg_map : AEMeasurable g ((volume : Measure ℝ³).toSphere.map
      (fun y : S² ↦ ⟪(x : ℝ³), (y : ℝ³)⟫)) := by
    rw [map_inner_toSphere_fin_three x]; exact hg.smul_measure _
  rw [← lintegral_map' hg_map (aemeasurable_inner_toSphere x), map_inner_toSphere_fin_three x,
    lintegral_smul_measure, smul_eq_mul]

end SurfaceAreaAndZonalPushforward

/-! ### Section 2: Dimension and zonal Legendre identification on $S^2$ -/

section ZonalLegendre

/-- In three variables (`Fin 3`), the space of degree-`n` harmonic homogeneous polynomials has
dimension `2 * n + 1`. -/
theorem finrank_harmonicSubmodule_fin_three (n : ℕ) :
    Module.finrank ℝ (harmonicSubmodule (Fin 3) ℝ n) = 2 * n + 1 := by
  have hmult (k : ℕ) : Nat.multichoose 3 k = (k + 2) * (k + 1) / 2 := by
    rw [Nat.multichoose_eq, show 3 + k - 1 = k + 2 by omega, Nat.choose_symm_add]
    simpa [Nat.add_comm] using show (k + 2).choose 2 = (k + 2) * (k + 1) / 2 by
      rw [Nat.choose_two_right]; simp
  rcases n with _ | _ | e
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin, hmult 0]
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin, hmult 1]
  · rw [finrank_harmonicSubmodule_add_two, Fintype.card_fin, hmult (e + 2), hmult e]
    have h1 : (e + 2 + 2) * (e + 2 + 1) = (e + 2) * (e + 1) + 2 * (2 * (e + 2) + 1) := by ring
    have heven : 2 ∣ (e + 2) * (e + 1) := by
      rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
    omega

private def northPole3 : S² := ⟨EuclideanSpace.single 2 1, by simp⟩

private lemma inner_northPole3_eq_two (v : ℝ³) : ⟪(northPole3 : ℝ³), v⟫ = v 2 := by
  simp [northPole3, EuclideanSpace.inner_single_left]

private def rotToNorthPole3 (x : S²) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  (ℝ ∙ ((x : ℝ³) - (northPole3 : ℝ³)))ᗮ.reflection

private lemma rotToNorthPole3_apply (x : S²) :
    (rotToNorthPole3 x).unitSphereEquiv x = northPole3 :=
  Subtype.ext <| by
    simpa [rotToNorthPole3] using Submodule.reflection_sub
      ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere northPole3).symm)

private def axisRot3 (θ : ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
  invFun v := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.cos θ * v 0 + Real.sin θ * v 1, -Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  right_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
        (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 + v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma axisRot3_add (θ₁ θ₂ : ℝ) (v : ℝ³) :
    axisRot3 θ₁ (axisRot3 θ₂ v) = axisRot3 (θ₁ + θ₂) v := by
  ext i; fin_cases i <;> simp [axisRot3, Real.cos_add, Real.sin_add] <;> ring

private lemma axisRot3_northPole3 (θ : ℝ) :
    (axisRot3 θ).unitSphereEquiv northPole3 = northPole3 := by
  ext i; fin_cases i <;> simp [axisRot3, northPole3]

private lemma exists_axisRot3_eq_radial (x : ℝ³) :
    ∃ θ : ℝ, axisRot3 θ x = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.sqrt (x 0 ^ 2 + x 1 ^ 2), 0, x 2] := by
  set r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  rcases eq_or_ne r 0 with hr | hr
  · have hsum : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have hsq := congrArg (· ^ 2) hr
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at hsq
    exact ⟨0, by ext i; fin_cases i <;> simp [axisRot3,
      show x 0 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
      show x 1 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], hr]⟩
  · let z : ℂ := ⟨x 0, -x 1⟩
    have hnormz : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk, mul_neg, neg_mul, neg_neg, ← sq, ← sq]
    have hcos : Real.cos (Complex.arg z) = x 0 / r := by
      rw [Complex.cos_arg (by intro h; rw [h, norm_zero] at hnormz; exact hr hnormz.symm), hnormz]
    have hsin : Real.sin (Complex.arg z) = -x 1 / r := by rw [Complex.sin_arg, hnormz]
    refine ⟨Complex.arg z, ?_⟩; ext i; fin_cases i
    · change Real.cos (Complex.arg z) * x 0 - Real.sin (Complex.arg z) * x 1 = r
      rw [hcos, hsin]; field_simp [hr]
      linear_combination (Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)).symm
    · change Real.sin (Complex.arg z) * x 0 + Real.cos (Complex.arg z) * x 1 = 0
      rw [hcos, hsin]; field_simp [hr]; ring
    · rfl

private lemma integral_legendre_mul_legendre (k j : ℕ) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre k).eval t * (Polynomial.legendre j).eval t =
      if j = k then 2 / (2 * (k : ℝ) + 1) else 0 := by
  simp_rw [show ∀ m t, (Polynomial.legendre m).eval t = Real.assocLegendre m 0 t from
    fun m t ↦ by simp [Real.assocLegendre_zero_right]]
  by_cases hjk : j = k
  · subst hjk
    have hself := SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self
      (n := j) (m := 0) (by simp)
    simp only [add_zero, sub_zero, Int.toNat_natCast,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j.factorial : ℝ) ≠ 0),
      mul_one] at hself
    simp only [↓reduceIte, hself]
  · rw [ite_eq_right hjk,
      SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 (Ne.symm hjk)]

private lemma exists_legendre_expansion : ∀ (n : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ n →
    ∃ c : ℕ → ℝ,
      Q = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.legendre k
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      rw [Finset.range_one, Finset.sum_singleton, Polynomial.legendre_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | n + 1, Q, hQ => by
    have hlc : (Polynomial.legendre (n + 1)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
        have := Polynomial.natDegree_legendre (n + 1); rw [h, Polynomial.natDegree_zero] at this
        omega
    let a : ℝ := Q.coeff (n + 1) / (Polynomial.legendre (n + 1)).leadingCoeff
    let R : Polynomial ℝ := Q - Polynomial.C a * Polynomial.legendre (n + 1)
    have hRdeg : R.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hlt
      · rw [show (Polynomial.legendre (n + 1)).coeff (n + 1) =
            (Polynomial.legendre (n + 1)).leadingCoeff by
            rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre],
          div_mul_cancel₀ _ hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_legendre]; omega),
          mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_legendre_expansion n R hRdeg
    refine ⟨fun k ↦ if k = n + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [show ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (if k = n + 1 then a else c k) * Polynomial.legendre k = R from by
      rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]]
    dsimp only [R]; ring

private lemma integral_legendre_mul_toSphere_eq_zero_of_lt {n k : ℕ}
    {p : MvPolynomial (Fin 3) ℝ} (hp : p ∈ harmonicSubmodule (Fin 3) ℝ n) (hk : k < n) :
    ∫ u : S², (Polynomial.legendre k).eval ((u : ℝ³) 2) * sphereEval p u
        ∂(volume : Measure ℝ³).toSphere = 0 := by
  let S : Submodule ℝ C(S², ℝ) :=
    { carrier := {f | ∫ u : S², f u * sphereEval p u ∂(volume : Measure ℝ³).toSphere = 0}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        change ∫ u : S², (f u + g u) * sphereEval p u ∂_ = 0
        have hi (h : C(S², ℝ)) :
            Integrable (fun u : S² ↦ h u * sphereEval p u) (volume : Measure ℝ³).toSphere :=
          (h.continuous.mul (sphereEval p).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp_rw [add_mul]; rw [integral_add (hi f) (hi g), hf, hg, add_zero]
      smul_mem' := fun c {f} hf ↦ by
        change ∫ u : S², (c * f u) * sphereEval p u ∂_ = 0
        simp_rw [mul_assoc]; rw [integral_const_mul, hf, mul_zero] }
  have hle : ⨆ (d : ℕ) (_ : d ≤ k), sphericalHarmonicSubmodule (Fin 3) d ≤ S :=
    iSup_le fun d ↦ iSup_le fun hdk f hf ↦ by
      rcases mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨r, hr, rfl⟩
      exact integral_sphereEval_mul_toSphere_eq_zero_of_ne hr hp (by omega)
  let q : MvPolynomial (Fin 3) ℝ :=
    ∑ j ∈ Finset.range (k + 1), C ((Polynomial.legendre k).coeff j) * X 2 ^ j
  have hq_eval (u : S²) : sphereEval q u = (Polynomial.legendre k).eval ((u : ℝ³) 2) := by
    rw [map_sum, Polynomial.eval_eq_sum_range' (n := k + 1)
      (by rw [Polynomial.natDegree_legendre]; omega)]
    simp [sphereEval_apply]
  have hq_mem :
      sphereEval q ∈ ⨆ (d : ℕ) (_ : d ≤ k), sphericalHarmonicSubmodule (Fin 3) d := by
    rw [map_sum]; refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    have hdeg : (C ((Polynomial.legendre k).coeff j) *
        (X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ^ j).totalDegree ≤ k :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega))
    exact sphereEval_mem_biSup_sphericalHarmonicSubmodule hdeg
  have hres : ∫ u : S², sphereEval q u * sphereEval p u
      ∂(volume : Measure ℝ³).toSphere = 0 := hle hq_mem
  simpa only [hq_eval] using hres

private lemma sphereEval_eq_mul_legendre_of_axisRot3_inv {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ harmonicSubmodule (Fin 3) ℝ n)
    (hinv : ∀ θ : ℝ, ∀ u : S²,
      sphereEval p ((axisRot3 θ).unitSphereEquiv u) = sphereEval p u) :
    ∀ u : S²,
      sphereEval p u = sphereEval p northPole3 * (Polynomial.legendre n).eval ((u : ℝ³) 2) := by
  have hhom : p.IsHomogeneous n := (mem_harmonicSubmodule_iff.mp hp).1
  let Q : Polynomial ℝ := ∑ d ∈ p.support,
    if d 1 = 0 ∧ d 0 % 2 = 0 then
      Polynomial.C (p.coeff d) * (1 - Polynomial.X ^ 2) ^ (d 0 / 2) * Polynomial.X ^ (d 2)
    else 0
  have hQ_deg : Q.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    dsimp only [Function.comp_apply]; split_ifs with h
    · have hsum : d 0 + d 1 + d 2 = n := by
        have := hhom (mem_support_iff.mp hd); rw [Finsupp.weight_eq_sum, Fin.sum_univ_three] at this
        simpa using this
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d) *
        (1 - Polynomial.X ^ 2) ^ (d 0 / 2)) (q := (Polynomial.X ^ (d 2) : Polynomial ℝ))
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d))
        (q := ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d 0 / 2)))
      have h3' :
          ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d 0 / 2)).natDegree ≤ (d 0 / 2) * 2 :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _
          ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
      rw [Polynomial.natDegree_X_pow] at h1; rw [Polynomial.natDegree_C, zero_add] at h2; omega
    · simp
  have hQ_eval (u : S²) : sphereEval p u = Q.eval ((u : ℝ³) 2) := by
    obtain ⟨θ, hθ⟩ := exists_axisRot3_eq_radial (u : ℝ³)
    set r := Real.sqrt ((u : ℝ³) 0 ^ 2 + (u : ℝ³) 1 ^ 2); set z := (u : ℝ³) 2
    have hr2 : r ^ 2 = 1 - z ^ 2 := by
      have hsq := congrArg (· ^ 2) (norm_eq_of_mem_sphere u)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq; rw [Real.sq_sqrt (by positivity)]; linarith
    have hrot_pos : sphereEval p u = eval ![r, 0, z] p := by
      rw [← hinv θ u, sphereEval_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply, hθ]; rfl
    have hrot_neg : sphereEval p u = eval ![-r, 0, z] p := by
      rw [← hinv (Real.pi + θ) u, sphereEval_apply,
        LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← axisRot3_add, hθ]
      exact congrArg (eval · p)
        (by ext i; fin_cases i <;> simp [axisRot3, Real.cos_pi, Real.sin_pi])
    rw [show sphereEval p u = (eval ![r, 0, z] p + eval ![-r, 0, z] p) / 2 by linarith,
      eval_eq', eval_eq', ← Finset.sum_add_distrib, Finset.sum_div, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one]
      rcases Nat.even_or_odd (d 0) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : d 0 % 2 = 0 := by omega
        have hdiv : d 0 / 2 = m := by omega
        simp only [hmod, and_self, ↓reduceIte, hdiv, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, ← hr2]
        rw [show (-r) ^ (d 0) = r ^ (d 0) by rw [hm, ← two_mul, pow_mul, neg_sq, ← pow_mul],
          show r ^ (d 0) = (r ^ 2) ^ m by rw [hm, ← two_mul, pow_mul]]; ring
      · rw [ite_eq_right (fun h ↦ (by omega : d 0 % 2 ≠ 0) h.2), Polynomial.eval_zero,
          show (-r) ^ (d 0) = -(r ^ (d 0)) by rw [hm, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring]
        ring
    · rw [ite_eq_right (fun h ↦ hd1 h.1), Polynomial.eval_zero, zero_pow hd1]; ring
  obtain ⟨c, hQ_exp⟩ := exists_legendre_expansion n Q hQ_deg
  have hc_zero : ∀ k < n, c k = 0 := fun k hk ↦ by
    have horth := integral_legendre_mul_toSphere_eq_zero_of_lt hp hk
    rw [show (fun u : S² ↦ (Polynomial.legendre k).eval ((u : ℝ³) 2) * sphereEval p u) =
          fun u : S² ↦ (fun t : ℝ ↦ (Polynomial.legendre k).eval t * Q.eval t)
            ⟪(northPole3 : ℝ³), (u : ℝ³)⟫ from
        funext fun u ↦ by dsimp only; rw [hQ_eval, inner_northPole3_eq_two],
      integral_toSphere_comp_inner_fin_three northPole3
        (f := fun t ↦ (Polynomial.legendre k).eval t * Q.eval t)
        (((Polynomial.legendre k).continuous.mul Q.continuous).intervalIntegrable _ _)] at horth
    have hI0 : ∫ t in (-1 : ℝ)..1, (Polynomial.legendre k).eval t * Q.eval t = 0 :=
      (mul_eq_zero.mp horth).resolve_left (by positivity)
    rw [show (fun t : ℝ ↦ (Polynomial.legendre k).eval t * Q.eval t) = fun t ↦
          ∑ j ∈ Finset.range (n + 1),
            c j * ((Polynomial.legendre k).eval t * (Polynomial.legendre j).eval t) from
        funext fun t ↦ by
          rw [hQ_exp, Polynomial.eval_finsetSum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring,
      intervalIntegral.integral_finsetSum (f := fun j t ↦
        c j * ((Polynomial.legendre k).eval t * (Polynomial.legendre j).eval t)) (fun j _ ↦
        (continuous_const.mul ((Polynomial.legendre k).continuous.mul
          (Polynomial.legendre j).continuous)).intervalIntegrable _ _)] at hI0
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre, mul_ite,
      mul_zero] at hI0
    rw [Finset.sum_ite_eq'] at hI0
    simp only [Finset.mem_range, show k < n + 1 by omega, ↓reduceIte] at hI0
    exact (mul_eq_zero.mp hI0).resolve_right (by positivity)
  have hQ_eq : Q = Polynomial.C (c n) * Polynomial.legendre n := by
    rw [hQ_exp, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul], zero_add]
  have hcn : c n = sphereEval p northPole3 := by
    rw [hQ_eval northPole3, hQ_eq, Polynomial.eval_mul, Polynomial.eval_C,
      show (northPole3 : ℝ³) 2 = 1 by simp [northPole3], Polynomial.legendre_eval_one, mul_one]
  intro u; rw [hQ_eval u, hQ_eq, hcn, Polynomial.eval_mul, Polynomial.eval_C]

/-- **Zonal harmonic identification on $S^2$**: the degree-`n` Riesz zonal reproducing kernel at
pole `x ∈ S²` is explicitly $(2n + 1)\,P_n(\langle x, y \rangle)$. -/
theorem zonalHarmonic_fin_three_apply (n : ℕ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (zonalHarmonic n x : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y =
      (2 * (n : ℝ) + 1) *
        (Polynomial.legendre n).eval
          ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ := by
  suffices hnorth : ∀ u : S², (zonalHarmonic n northPole3 : C(S², ℝ)) u =
      (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ((u : ℝ³) 2) by
    let U := rotToNorthPole3 x
    rw [← zonalHarmonic_map_linearIsometryEquiv n U x y, rotToNorthPole3_apply x,
      hnorth (U.unitSphereEquiv y)]
    congr 2; rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    have hU : U (x : ℝ³) = (northPole3 : ℝ³) := by
      simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
        congrArg Subtype.val (rotToNorthPole3_apply x)
    rw [← U.inner_map_map, hU, inner_northPole3_eq_two]
  rcases mem_sphericalHarmonicSubmodule_iff.mp
      (zonalHarmonic n northPole3).property with ⟨p, hp, hpeq⟩
  have hinv : ∀ θ : ℝ, ∀ u : S²,
      sphereEval p ((axisRot3 θ).unitSphereEquiv u) = sphereEval p u := fun θ u ↦ by
    rw [hpeq]; have h := zonalHarmonic_map_linearIsometryEquiv n (axisRot3 θ) northPole3 u
    rwa [axisRot3_northPole3 θ] at h
  have hdiag : sphereEval p northPole3 = (2 * (n : ℝ) + 1) := by
    rw [hpeq, zonalHarmonic_apply_self, finrank_harmonicSubmodule_fin_three]; push_cast; ring
  intro u; rw [← hpeq, sphereEval_eq_mul_legendre_of_axisRot3_inv hp hinv u, hdiag]

end ZonalLegendre

/-! ### Section 3: The 3D Funk–Hecke formula -/

section FunkHecke

/-- The degree-`n` 3D Funk–Hecke eigenvalue of a zonal kernel profile `f : ℝ → ℝ`:
$\lambda_n(f) = 2\pi \int_{-1}^1 P_n(t)\,f(t)\,dt$. -/
def funkHeckeEigenvalue (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * f t

/-- Definitional unfolding of `MvPolynomial.funkHeckeEigenvalue`. -/
lemma funkHeckeEigenvalue_def (n : ℕ) (f : ℝ → ℝ) :
    funkHeckeEigenvalue n f =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * f t := rfl

@[simp, grind =]
theorem funkHeckeEigenvalue_zero_right (n : ℕ) : funkHeckeEigenvalue n (fun _ ↦ 0) = 0 := by
  simp [funkHeckeEigenvalue_def]

/-- Scaling linearity of `MvPolynomial.funkHeckeEigenvalue`. -/
theorem funkHeckeEigenvalue_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    funkHeckeEigenvalue n (fun t ↦ c * f t) = c * funkHeckeEigenvalue n f := by
  rw [funkHeckeEigenvalue_def, funkHeckeEigenvalue_def,
    show (fun t : ℝ ↦ (Polynomial.legendre n).eval t * (c * f t)) =
      fun t ↦ c * ((Polynomial.legendre n).eval t * f t) by ext t; ring,
    intervalIntegral.integral_const_mul]; ring

/-- Negation linearity of `MvPolynomial.funkHeckeEigenvalue`. -/
theorem funkHeckeEigenvalue_neg (n : ℕ) (f : ℝ → ℝ) :
    funkHeckeEigenvalue n (fun t ↦ -f t) = -funkHeckeEigenvalue n f := by
  simpa using funkHeckeEigenvalue_const_mul n (-1) f

/-- Additivity of `MvPolynomial.funkHeckeEigenvalue` on `IntervalIntegrable` profiles. -/
theorem funkHeckeEigenvalue_add (n : ℕ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (hg : IntervalIntegrable g volume (-1) 1) :
    funkHeckeEigenvalue n (fun t ↦ f t + g t) =
      funkHeckeEigenvalue n f + funkHeckeEigenvalue n g := by
  have hP : ContinuousOn (fun t : ℝ ↦ (Polynomial.legendre n).eval t) (uIcc (-1 : ℝ) 1) :=
    (Polynomial.legendre n).continuous.continuousOn
  simp only [funkHeckeEigenvalue_def, mul_add]
  rw [intervalIntegral.integral_add (hf.continuousOn_mul hP) (hg.continuousOn_mul hP), mul_add]

/-- Every product `y ↦ f ⟪x, y⟫ * Y y` of an `IntervalIntegrable` zonal profile and a
continuous spherical harmonic is integrable on $S^2$. -/
theorem integrable_toSphere_comp_inner_mul_harmonic {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (Y : sphericalHarmonicSubmodule (Fin 3) n) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ *
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have hfS := integrable_toSphere_comp_inner_fin_three x hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn Y.val.continuous.continuousOn
  refine (hfS.norm.mul_const C).mono'
    (hfS.aestronglyMeasurable.mul Y.val.continuous.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y (mem_univ y)) (norm_nonneg _)

/-- **3D Funk–Hecke formula**: for every `IntervalIntegrable f volume (-1) 1`, every degree-`n`
spherical harmonic `Y ∈ sphericalHarmonicSubmodule (Fin 3) n`, and every pole `x ∈ S²`,
$$\int_{S^2} f(\langle x, y \rangle)\,Y(y)\,d\sigma(y) =
  \Bigl(2\pi \int_{-1}^1 P_n(t)\,f(t)\,dt\Bigr)\,Y(x).$$ -/
theorem integral_toSphere_funkHecke_fin_three {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (Y : sphericalHarmonicSubmodule (Fin 3) n) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ *
          (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      funkHeckeEigenvalue n f * (Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) x := by
  have hleg (k : ℕ) :
      ∫ y : S², (Polynomial.legendre k).eval ⟪(x : ℝ³), (y : ℝ³)⟫ * Y.val y
          ∂(volume : Measure ℝ³).toSphere =
        funkHeckeEigenvalue n (fun t ↦ (Polynomial.legendre k).eval t) * Y.val x := by
    rw [funkHeckeEigenvalue_def, integral_legendre_mul_legendre]
    have hZ (y : S²) : (Polynomial.legendre k).eval ⟪(x : ℝ³), (y : ℝ³)⟫ =
        (2 * (k : ℝ) + 1)⁻¹ * (zonalHarmonic k x : C(S², ℝ)) y := by
      rw [zonalHarmonic_fin_three_apply, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    simp_rw [hZ, mul_assoc]
    rw [integral_const_mul, toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn; simp only [↓reduceIte, integral_zonalHarmonic_mul]; field_simp; ring
    · simp only [ite_eq_right hkn, mul_zero, zero_mul]
      rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic k x).property with ⟨p, hp, hpeq⟩
      rcases mem_sphericalHarmonicSubmodule_iff.mp Y.property with ⟨q, hq, hqeq⟩
      rw [← hpeq, ← hqeq,
        integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp hq hkn, mul_zero, mul_zero]
  have hpoly (P : Polynomial ℝ) :
      ∫ y : S², P.eval ⟪(x : ℝ³), (y : ℝ³)⟫ * Y.val y
          ∂(volume : Measure ℝ³).toSphere =
        funkHeckeEigenvalue n (fun t ↦ P.eval t) * Y.val x := by
    obtain ⟨c, hP⟩ := exists_legendre_expansion P.natDegree P le_rfl
    have hev (t : ℝ) : P.eval t =
        ∑ k ∈ Finset.range (P.natDegree + 1), c k * (Polynomial.legendre k).eval t := by
      conv_lhs => rw [hP]
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C]
    simp_rw [hev, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum (f := fun k (y : S²) ↦
          c k * ((Polynomial.legendre k).eval ⟪(x : ℝ³), (y : ℝ³)⟫ * Y.val y)) _ fun k _ ↦
        ((integrable_toSphere_comp_inner_mul_harmonic x
          ((Polynomial.legendre k).continuous.intervalIntegrable _ _) Y).const_mul (c k)),
      funkHeckeEigenvalue_def]
    simp_rw [Finset.mul_sum, mul_left_comm ((Polynomial.legendre n).eval _)]
    rw [intervalIntegral.integral_finsetSum (f := fun k t ↦
        c k * ((Polynomial.legendre n).eval t * (Polynomial.legendre k).eval t)) fun k _ ↦
        (continuous_const.mul ((Polynomial.legendre n).continuous.mul
          (Polynomial.legendre k).continuous)).intervalIntegrable _ _,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, intervalIntegral.integral_const_mul, hleg k, funkHeckeEigenvalue_def]
    ring
  obtain ⟨CY, hCY⟩ := isCompact_univ.exists_bound_of_continuousOn Y.val.continuous.continuousOn
  obtain ⟨CP, hCP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.legendre n).continuous.continuousOn
  set C1 : ℝ := max CY 0
  set C2 : ℝ := max CP 0
  set M : ℝ := 2 * Real.pi * (C1 + C2 * |Y.val x|)
  let I (g : ℝ → ℝ) : ℝ :=
    ∫ y : S², g ⟪(x : ℝ³), (y : ℝ³)⟫ * Y.val y ∂(volume : Measure ℝ³).toSphere
  let Δ (g : ℝ → ℝ) : ℝ := I g - funkHeckeEigenvalue n g * Y.val x
  have hIcc_of {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-1) 1) :
      IntegrableOn h (Icc (-1 : ℝ) 1) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hh)
  have hdiff (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-1) 1) :
      |Δ f - Δ g| ≤ M * ∫ t in Icc (-1 : ℝ) 1, |f t - g t| := by
    have hfg_abs : IntervalIntegrable (fun t ↦ |f t - g t|) volume (-1) 1 := (hf.sub hg).norm
    have h1 : |I f - I g| ≤ 2 * Real.pi * C1 * ∫ t in Icc (-1 : ℝ) 1, |f t - g t| := by
      dsimp only [I]
      rw [← integral_sub (integrable_toSphere_comp_inner_mul_harmonic x hf Y)
        (integrable_toSphere_comp_inner_mul_harmonic x hg Y)]
      have hm := abs_integral_le_integral_abs
        (f := fun y : S² ↦
          f ⟪(x : ℝ³), (y : ℝ³)⟫ * Y.val y - g ⟪(x : ℝ³), (y : ℝ³)⟫ * Y.val y)
        (μ := (volume : Measure ℝ³).toSphere)
      refine hm.trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_toSphere_comp_inner_fin_three x hfg_abs).mul_const C1)
        (ae_of_all _ fun y ↦ ?_)).trans_eq ?_)
      · dsimp only; rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((hCY y (mem_univ y)).trans (le_max_left _ _)) (abs_nonneg _)
      · rw [integral_mul_const, integral_toSphere_comp_inner_fin_three x hfg_abs,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          Measure.restrict_congr_set Ioc_ae_eq_Icc]; ring
    have h2 : |funkHeckeEigenvalue n f * Y.val x - funkHeckeEigenvalue n g * Y.val x| ≤
        2 * Real.pi * (C2 * |Y.val x|) * ∫ t in Icc (-1 : ℝ) 1, |f t - g t| := by
      have hPc : ContinuousOn (fun t : ℝ ↦ (Polynomial.legendre n).eval t)
          (uIcc (-1 : ℝ) 1) := (Polynomial.legendre n).continuous.continuousOn
      rw [← sub_mul, abs_mul, funkHeckeEigenvalue_def, funkHeckeEigenvalue_def, ← mul_sub,
        ← intervalIntegral.integral_sub (hf.continuousOn_mul hPc) (hg.continuousOn_mul hPc),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hstep : |∫ t in Icc (-1 : ℝ) 1,
            ((Polynomial.legendre n).eval t * f t - (Polynomial.legendre n).eval t * g t)| ≤
          C2 * ∫ t in Icc (-1 : ℝ) 1, |f t - g t| := by
        refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ abs_nonneg _) ((hIcc_of hfg_abs).const_mul C2) ?_).trans_eq
          (integral_const_mul _ _))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hCP t ht).trans (le_max_left _ _)) (abs_nonneg _)
      calc 2 * Real.pi * |∫ t in Icc (-1 : ℝ) 1,
            ((Polynomial.legendre n).eval t * f t - (Polynomial.legendre n).eval t * g t)| *
              |Y.val x|
          ≤ 2 * Real.pi * (C2 * ∫ t in Icc (-1 : ℝ) 1, |f t - g t|) * |Y.val x| := by gcongr
        _ = 2 * Real.pi * (C2 * |Y.val x|) * ∫ t in Icc (-1 : ℝ) 1, |f t - g t| := by ring
    have htri := abs_sub (I f - I g)
      (funkHeckeEigenvalue n f * Y.val x - funkHeckeEigenvalue n g * Y.val x)
    have heq : Δ f - Δ g =
        (I f - I g) - (funkHeckeEigenvalue n f * Y.val x - funkHeckeEigenvalue n g * Y.val x) := by
      dsimp only [Δ]; ring
    rw [heq]; dsimp only [M] at *; linarith
  have hΔ_le : ∀ ε > 0, |Δ f| ≤ ε := fun ε hε ↦ by
    have hM0 : 0 ≤ M := by positivity
    have hM1 : 0 < M + 1 := by linarith
    obtain ⟨g, _, hfg_le, hg_cont, hg_int⟩ :=
      (hIcc_of hf).exists_hasCompactSupport_integral_sub_le
        (ε := ε / (2 * (M + 1))) (by positivity)
    obtain ⟨P, hPg⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg_cont.continuousOn
      (ε / (4 * (M + 1))) (by positivity)
    have hP_int := hIcc_of (P.continuous.intervalIntegrable (-1) 1)
    have hgP_le : ∫ t in Icc (-1 : ℝ) 1, |g t - P.eval t| ≤ ε / (2 * (M + 1)) := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrableOn_const (C := ε / (4 * (M + 1))) (by simp)) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [abs_sub_comm]; exact (hPg t ht).le
      · rw [setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        field_simp [hM1.ne']; ring
    have hfP_le : ∫ t in Icc (-1 : ℝ) 1, |f t - P.eval t| ≤ ε / (M + 1) := by
      calc ∫ t in Icc (-1 : ℝ) 1, |f t - P.eval t|
          ≤ ∫ t in Icc (-1 : ℝ) 1, (|f t - g t| + |g t - P.eval t|) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (((hIcc_of hf).sub hg_int).norm.add (hg_int.sub hP_int).norm)
              (ae_of_all _ fun t ↦ abs_sub_le (f t) (g t) (P.eval t))
        _ = (∫ t in Icc (-1 : ℝ) 1, |f t - g t|) +
            ∫ t in Icc (-1 : ℝ) 1, |g t - P.eval t| :=
            integral_add ((hIcc_of hf).sub hg_int).norm (hg_int.sub hP_int).norm
        _ ≤ ε / (2 * (M + 1)) + ε / (2 * (M + 1)) := add_le_add hfg_le hgP_le
        _ = ε / (M + 1) := by field_simp [hM1.ne']; ring
    have hd := hdiff (fun t ↦ P.eval t) (P.continuous.intervalIntegrable _ _)
    rw [show Δ (fun t ↦ P.eval t) = 0 from sub_eq_zero.mpr (hpoly P), sub_zero] at hd
    calc |Δ f| ≤ M * ∫ t in Icc (-1 : ℝ) 1, |f t - P.eval t| := hd
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hfP_le hM0
      _ ≤ (M + 1) * (ε / (M + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hM1.ne'
  exact sub_eq_zero.mp (by
    by_contra hne; have hpos : 0 < |Δ f| := abs_pos.mpr hne
    linarith [hΔ_le (|Δ f| / 2) (by positivity)])

end FunkHecke

/-! ### Section 4: Weakly singular chord and spherical-cap integrals on $S^2$ -/

section WeaklySingularChord

/-- Chord-inner-product identity on the unit sphere of any real inner product space:
$1 - \langle x, y \rangle = \tfrac{1}{2} \|x - y\|^2$. -/
theorem one_sub_inner_eq_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : sphere (0 : E) 1) :
    1 - ⟪(x : E), (y : E)⟫ = (1 / 2 : ℝ) * ‖(x : E) - (y : E)‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; ring

/-- Chord length in terms of the inner product on the unit sphere:
$\|x - y\| = \sqrt{2(1 - \langle x, y \rangle)}$. -/
theorem norm_sub_eq_sqrt_two_mul_one_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ = Real.sqrt (2 * (1 - ⟪(x : E), (y : E)⟫)) := by
  rw [one_sub_inner_eq_half_norm_sub_sq, show 2 * ((1 / 2 : ℝ) * ‖(x : E) - (y : E)‖ ^ 2) =
      ‖(x : E) - (y : E)‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]

private lemma intervalIntegrable_inv_sqrt_two_mul_one_sub (a : ℝ) (ha : a ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (2 * (1 - t)))⁻¹) volume a 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)))
      volume 0 (1 - a) :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) volume a 1 := by
    have hcomp := (h1.comp_sub_left 1).symm; rwa [sub_sub_cancel, sub_zero] at hcomp
  refine h2.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le ha] at ht
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [ht.2]),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ht.2)]

private lemma integral_one_sub_pow_mul_inv_sqrt_Icc (k : ℕ) {a : ℝ} (ha : a ≤ 1) :
    ∫ t in a..1, (1 - t) ^ k * (Real.sqrt (2 * (1 - t)))⁻¹ =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((1 - a) ^ ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1 / 2)) := by
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ ((k : ℝ) - 1 / 2)) fun t ht ↦ by
      dsimp only; rw [uIcc_of_le ha] at ht
      rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h0 | hpos
      · rw [← h0]; rcases k with _ | k
        · simp [Real.zero_rpow (by norm_num : (-2⁻¹ : ℝ) ≠ 0)]
        · simp [Real.zero_rpow
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : ((k : ℝ) + 1 - 2⁻¹) ≠ 0)]
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le, ← Real.rpow_natCast (1 - t) k,
          mul_left_comm, ← Real.rpow_add hpos,
          show (k : ℝ) + -(1 / 2 : ℝ) = (k : ℝ) - 1 / 2 by ring],
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ ((k : ℝ) - 1 / 2)) 1, sub_self,
    integral_rpow (Or.inl
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ) - 1 / 2)),
    show (k : ℝ) - 1 / 2 + 1 = (k : ℝ) + 1 / 2 by ring,
    Real.zero_rpow (by positivity), sub_zero]

private lemma integral_inv_sqrt_two_mul_one_sub {a : ℝ} (ha : a ≤ 1) :
    ∫ t in a..1, (Real.sqrt (2 * (1 - t)))⁻¹ = Real.sqrt (2 * (1 - a)) := by
  have h := integral_one_sub_pow_mul_inv_sqrt_Icc 0 ha
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h
  rw [h, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ha),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hne]; linear_combination (1 - a) ^ (1 / 2 : ℝ) * hsq.symm

/-- The weakly singular kernel $y \mapsto \|x - y\|^{-1}$ is integrable on $S^2$ with respect to
`volume.toSphere`. -/
theorem integrable_toSphere_inv_norm_sub (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖⁻¹)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  simp_rw [norm_sub_eq_sqrt_two_mul_one_sub_inner x]
  exact integrable_toSphere_comp_inner_fin_three x
    (intervalIntegrable_inv_sqrt_two_mul_one_sub (-1) (by norm_num))

/-- Exact whole-sphere weakly singular chord integral on $S^2$:
$\int_{S^2} \|x - y\|^{-1}\,d\sigma(y) = 4\pi$. -/
theorem integral_toSphere_inv_norm_sub (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 4 * Real.pi := by
  simp_rw [norm_sub_eq_sqrt_two_mul_one_sub_inner x]
  rw [integral_toSphere_comp_inner_fin_three x
      (intervalIntegrable_inv_sqrt_two_mul_one_sub (-1) (by norm_num)),
    integral_inv_sqrt_two_mul_one_sub (by norm_num : (-1 : ℝ) ≤ 1),
    show (2 * (1 - (-1 : ℝ))) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Exact whole-sphere weakly singular chord Lebesgue integral on $S^2$:
$\int^-_{S^2} \mathrm{ofReal}(\|x - y\|^{-1})\,d\sigma(y) = \mathrm{ofReal}(4\pi)$. -/
theorem lintegral_toSphere_inv_norm_sub (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENNReal.ofReal
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_toSphere_inv_norm_sub x)
      (ae_of_all _ fun y ↦ inv_nonneg.mpr (norm_nonneg _)),
    integral_toSphere_inv_norm_sub x]

private lemma measurableSet_cap (x : S²) (δ : ℝ) :
    MeasurableSet {y : S² | ‖(x : ℝ³) - (y : ℝ³)‖ ≤ δ} :=
  (isClosed_le (continuous_const.sub continuous_subtypeVal).norm continuous_const).measurableSet

/-- Exact spherical-cap weakly singular chord Bochner integral on $S^2$: for `0 ≤ δ` and
`x ∈ S²`, $\int_{\{y \in S^2 : \|x - y\| \le \delta\}} \|x - y\|^{-1}\,d\sigma(y)
= 2\pi \min(\delta, 2)$. -/
theorem integral_toSphere_inv_norm_sub_cap (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ y in {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≤ δ},
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      2 * Real.pi * min δ 2 := by
  set a : ℝ := max (-1 : ℝ) (1 - δ ^ 2 / 2)
  have ha_ge : -1 ≤ a := le_max_left _ _
  have ha_le : a ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg δ])
  let f_cap : ℝ → ℝ := (Ici a).indicator (fun t ↦ (Real.sqrt (2 * (1 - t)))⁻¹)
  have hpoint (y : S²) :
      {y : S² | ‖(x : ℝ³) - (y : ℝ³)‖ ≤ δ}.indicator
          (fun y ↦ ‖(x : ℝ³) - (y : ℝ³)‖⁻¹) y =
        f_cap ⟪(x : ℝ³), (y : ℝ³)⟫ := by
    have hinner_ge : -1 ≤ ⟪(x : ℝ³), (y : ℝ³)⟫ := by
      have hcs := abs_real_inner_le_norm (x : ℝ³) (y : ℝ³)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at hcs
      exact (abs_le.mp hcs).1
    have hiff :
        ‖(x : ℝ³) - (y : ℝ³)‖ ≤ δ ↔ a ≤ ⟪(x : ℝ³), (y : ℝ³)⟫ := by
      rw [max_le_iff, and_iff_right hinner_ge]
      have hsq := one_sub_inner_eq_half_norm_sub_sq x y
      exact ⟨fun h ↦ by linarith [sq_le_sq' (by linarith [norm_nonneg (x.val - y.val)]) h],
        fun h ↦ by nlinarith [norm_nonneg (x.val - y.val)]⟩
    dsimp only [f_cap]
    by_cases hy : ‖(x : ℝ³) - (y : ℝ³)‖ ≤ δ
    · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy),
        norm_sub_eq_sqrt_two_mul_one_sub_inner]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mpr hy)]
  have hf_cap_int : IntervalIntegrable f_cap volume (-1) 1 := by
    have h0 := intervalIntegrable_inv_sqrt_two_mul_one_sub (-1) (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h0 ⊢
    exact h0.indicator measurableSet_Ici
  rw [← integral_indicator (measurableSet_cap x δ)]
  simp_rw [hpoint]
  rw [integral_toSphere_comp_inner_fin_three x hf_cap_int]; congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cap_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨ha_ge, ha_le⟩))))
      (hf_cap_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨ha_ge, ha_le⟩)))),
    show ∫ t in (-1 : ℝ)..a, f_cap t = 0 from by
      rw [intervalIntegral.integral_of_le ha_ge, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        indicator_of_notMem (not_le.mpr ht.2) _,
    zero_add,
    intervalIntegral.integral_congr (g := fun t ↦ (Real.sqrt (2 * (1 - t)))⁻¹) fun t ht ↦ by
      rw [uIcc_of_le ha_le] at ht; exact indicator_of_mem ht.1 _,
    integral_inv_sqrt_two_mul_one_sub ha_le]
  rcases le_total δ 2 with hle | hge
  · rw [min_eq_left hle, show a = 1 - δ ^ 2 / 2 from max_eq_right (by nlinarith),
      show 2 * (1 - (1 - δ ^ 2 / 2)) = δ ^ 2 by ring, Real.sqrt_sq hδ]
  · rw [min_eq_right hge, show a = -1 from max_eq_left (by nlinarith),
      show 2 * (1 - (-1 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact spherical-cap weakly singular chord Lebesgue integral on $S^2$: for `0 ≤ δ` and
`x ∈ S²`, integrating `ENNReal.ofReal ‖x - y‖⁻¹` over `{y | ‖x - y‖ ≤ δ}` yields
`ENNReal.ofReal (2 * Real.pi * min δ 2)`. -/
theorem lintegral_toSphere_inv_norm_sub_cap (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫⁻ y in {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≤ δ},
        ENNReal.ofReal
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖⁻¹
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (2 * Real.pi * min δ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_toSphere_inv_norm_sub x).integrableOn
      (ae_of_all _ fun y ↦ inv_nonneg.mpr (norm_nonneg _)),
    integral_toSphere_inv_norm_sub_cap x hδ]

/-- Indicator form of the spherical-cap weakly singular chord Lebesgue integral on $S^2$. -/
theorem lintegral_toSphere_indicator_inv_norm_sub_cap
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ({y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            ‖(x : EuclideanSpace ℝ (Fin 3)) -
              (y : EuclideanSpace ℝ (Fin 3))‖ ≤ δ}.indicator
          (fun y ↦ ENNReal.ofReal
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖⁻¹) y)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ENNReal.ofReal (2 * Real.pi * min δ 2) := by
  rw [lintegral_indicator (measurableSet_cap x δ), lintegral_toSphere_inv_norm_sub_cap x hδ]

end WeaklySingularChord

/-! ### Section 5: Non-vacuity and explicit low-degree witnesses -/

section Witnesses

/-- Degree-`0` Funk–Hecke eigenvalue of the constant kernel `1` is `4 * π`. -/
theorem funkHeckeEigenvalue_zero_const_one : funkHeckeEigenvalue 0 (fun _ ↦ 1) = 4 * Real.pi := by
  rw [funkHeckeEigenvalue_def]; simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one,
    intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Degree-`1` Funk–Hecke eigenvalue of the constant kernel `1` is `0`. -/
theorem funkHeckeEigenvalue_one_const_one : funkHeckeEigenvalue 1 (fun _ ↦ 1) = 0 := by
  rw [funkHeckeEigenvalue_def]; simp [Polynomial.legendre_one]

/-- Degree-`2` Funk–Hecke eigenvalue of the constant kernel `1` is `0`. -/
theorem funkHeckeEigenvalue_two_const_one : funkHeckeEigenvalue 2 (fun _ ↦ 1) = 0 := by
  rw [funkHeckeEigenvalue_def,
    show (fun t : ℝ ↦ (Polynomial.legendre 2).eval t * (1 : ℝ)) =
      fun t ↦ (Polynomial.legendre 2).eval t * (Polynomial.legendre 0).eval t by simp,
    integral_legendre_mul_legendre]; simp

/-- Explicit degree-`2` zonal harmonic on $S^2$:
$Z_2(y, x) = 5 (3 \langle x, y \rangle^2 - 1) / 2$. -/
theorem zonalHarmonic_fin_three_two_apply (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (zonalHarmonic 2 x : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) y =
      5 * ((3 * ⟪(x : EuclideanSpace ℝ (Fin 3)),
        (y : EuclideanSpace ℝ (Fin 3))⟫ ^ 2 - 1) / 2) := by
  rw [zonalHarmonic_fin_three_apply 2 x y, Polynomial.legendre_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]; ring

private lemma integral_one_sub_pow_mul_inv_sqrt (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t) ^ k * (Real.sqrt (2 * (1 - t)))⁻¹ =
      (2 : ℝ) ^ (k + 1) / (2 * (k : ℝ) + 1) := by
  rw [integral_one_sub_pow_mul_inv_sqrt_Icc k (by norm_num : (-1 : ℝ) ≤ 1),
    show (1 - (-1 : ℝ)) = 2 by norm_num, mul_div_assoc',
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show -(1 / 2 : ℝ) + ((k : ℝ) + 1 / 2) = (k : ℝ) by ring, Real.rpow_natCast,
    show (k : ℝ) + 1 / 2 = (2 * (k : ℝ) + 1) / 2 by ring, div_div_eq_mul_div, pow_succ]

/-- Degree-`0` Funk–Hecke eigenvalue of the Coulomb/chord kernel $(2(1 - t))^{-1/2}$ is $4\pi$. -/
theorem funkHeckeEigenvalue_inv_sqrt_two_sub_zero :
    funkHeckeEigenvalue 0 (fun t ↦ (Real.sqrt (2 * (1 - t)))⁻¹) = 4 * Real.pi := by
  rw [funkHeckeEigenvalue_def]
  have h0 := integral_one_sub_pow_mul_inv_sqrt 0
  simp only [pow_zero, one_mul, Polynomial.legendre_zero, Polynomial.eval_one] at h0 ⊢
  rw [h0]; norm_num; ring

/-- Degree-`1` Funk–Hecke eigenvalue of the Coulomb/chord kernel $(2(1 - t))^{-1/2}$ is
$\frac{4\pi}{3}$. -/
theorem funkHeckeEigenvalue_inv_sqrt_two_sub_one :
    funkHeckeEigenvalue 1 (fun t ↦ (Real.sqrt (2 * (1 - t)))⁻¹) = 4 * Real.pi / 3 := by
  rw [funkHeckeEigenvalue_def]; simp only [Polynomial.legendre_one, Polynomial.eval_X]
  have h0 := intervalIntegrable_inv_sqrt_two_mul_one_sub (-1) (by norm_num)
  have hi (k : ℕ) :=
    h0.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k).continuousOn
  rw [show (fun t : ℝ ↦ t * (Real.sqrt (2 * (1 - t)))⁻¹) = fun t ↦
      (1 - t) ^ 0 * (Real.sqrt (2 * (1 - t)))⁻¹ - (1 - t) ^ 1 * (Real.sqrt (2 * (1 - t)))⁻¹ by
      ext t; ring, intervalIntegral.integral_sub (hi 0) (hi 1),
    integral_one_sub_pow_mul_inv_sqrt 0, integral_one_sub_pow_mul_inv_sqrt 1]; norm_num; ring

/-- Degree-`2` Funk–Hecke eigenvalue of the Coulomb/chord kernel $(2(1 - t))^{-1/2}$ is
$\frac{4\pi}{5}$. -/
theorem funkHeckeEigenvalue_inv_sqrt_two_sub_two :
    funkHeckeEigenvalue 2 (fun t ↦ (Real.sqrt (2 * (1 - t)))⁻¹) = 4 * Real.pi / 5 := by
  rw [funkHeckeEigenvalue_def]
  have h0 := intervalIntegrable_inv_sqrt_two_mul_one_sub (-1) (by norm_num)
  have hi (k : ℕ) :=
    h0.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k).continuousOn
  rw [show (fun t : ℝ ↦ (Polynomial.legendre 2).eval t * (Real.sqrt (2 * (1 - t)))⁻¹) =
      fun t ↦ ((1 - t) ^ 0 * (Real.sqrt (2 * (1 - t)))⁻¹ -
        3 * ((1 - t) ^ 1 * (Real.sqrt (2 * (1 - t)))⁻¹)) +
        (3 / 2 : ℝ) * ((1 - t) ^ 2 * (Real.sqrt (2 * (1 - t)))⁻¹) by
      ext t; rw [Polynomial.legendre_two]; simp; ring,
    intervalIntegral.integral_add ((hi 0).sub ((hi 1).const_mul 3)) ((hi 2).const_mul (3 / 2)),
    intervalIntegral.integral_sub (hi 0) ((hi 1).const_mul 3), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_sub_pow_mul_inv_sqrt 0,
    integral_one_sub_pow_mul_inv_sqrt 1, integral_one_sub_pow_mul_inv_sqrt 2]; norm_num; ring

end Witnesses

end MvPolynomial
