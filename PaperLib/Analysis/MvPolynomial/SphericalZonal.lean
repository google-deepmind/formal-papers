module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# General-Dimension Zonal Harmonics, Funk–Hecke Formula, and Spherical Zonal Operators

On $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) with
polar surface measure `volume.toSphere` and uniform probability law `uniformSphereMeasure`, we prove
for $n \ge 3$ (and surface-area / polar-zonal identities for $n \ge 1, 2$):
1. **Surface area and polar-zonal bridge** (`sphereSurfaceArea`, `toSphere_volume_real_univ`,
   `toSphere_eq_smul_uniformSphereMeasure`, `sphereZonalNormConst_eq_div_sphereSurfaceArea`,
   `integral_zonal_toSphere`, `integrable_toSphere_of_lp`).
2. **Normalized spherical Legendre polynomials** $P_j^n(t) = C_j^{(n-2)/2}(t) / C_j^{(n-2)/2}(1)$,
   `(P_j^n)'(1)`, endpoint limit `(1 - P_j^n(t)) / (1 - P_1^n(t)) → j(j+n-2)/(n-1)` as `t → 1⁻`,
   and `finrank_harmonicSubmodule_fin`.
3. **Zonal harmonic Gegenbauer identification and Funk–Hecke formula**: `zonalHarmonic_fin_apply`
   and `integral_toSphere_funkHecke` for continuous profiles on `[-1, 1]`.
4. **$L^p(\mathbb{S}^{n-1})$ zonal convolutions, projections $Y_j$, and subspaces $\Pi_d^n$**
   ($1 \le p \le \infty$, $n \ge 3$): `zonalConvLp`, `opNorm_zonalConvLp_le`, `zonalProjectionLp`,
   `zonalProjectionLp_zonalProjectionLp`, `zonalProjectionLp_zonalConvLp`,
   `eq_zero_of_forall_zonalProjectionLp_eq_zero`, `sphericalHarmonicLpSubmoduleP`,
   `spherePolyLpSubmodule`, `sphereConstLpSubmodule`, and `firstCoordHarmonic`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Surface area and polar-zonal bridge for `volume.toSphere` -/

section SurfaceAreaAndPolar

/-- Surface area $\omega_{n-1} = 2 \pi^{n/2} / \Gamma(n/2)$ of $\mathbb{S}^{n-1}$. -/
def sphereSurfaceArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

/-- Definitional unfolding of `MvPolynomial.sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (n : ℕ) :
    sphereSurfaceArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := rfl

/-- Strict positivity of `sphereSurfaceArea n` for every `1 ≤ n`. -/
theorem sphereSurfaceArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereSurfaceArea n :=
  div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) two_pos))

/-- Concrete witness: `sphereSurfaceArea 1 = 2`. -/
@[simp] theorem sphereSurfaceArea_one : sphereSurfaceArea 1 = 2 := by
  rw [sphereSurfaceArea_def, Nat.cast_one, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Concrete witness: `sphereSurfaceArea 2 = 2 * π`. -/
@[simp] theorem sphereSurfaceArea_two : sphereSurfaceArea 2 = 2 * Real.pi := by
  rw [sphereSurfaceArea_def]; norm_num [Real.Gamma_one]

/-- Real-valued total surface measure of $\mathbb{S}^{n-1}$ equals `sphereSurfaceArea n`. -/
theorem toSphere_volume_real_univ {n : ℕ} (hn : 1 ≤ n) :
    (σₛ n).real Set.univ = sphereSurfaceArea n := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ← sphereSurfaceArea_def, ENNReal.toReal_ofReal (sphereSurfaceArea_pos hn).le]

/-- Polar surface measure on $\mathbb{S}^{n-1}$ equals `sphereSurfaceArea n` times
`uniformSphereMeasure` (`1 ≤ n`). -/
theorem toSphere_eq_smul_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n) :
    σₛ n = ENNReal.ofReal (sphereSurfaceArea n) • uniformSphereMeasure (𝔼 n) := by
  rw [uniformSphereMeasure_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ← sphereSurfaceArea_def, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sphereSurfaceArea_pos hn)).ne'
      ENNReal.ofReal_ne_top, one_smul]

/-- Ratio identity `sphereZonalNormConst n = sphereSurfaceArea (n - 1) / sphereSurfaceArea n`
(`2 ≤ n`). -/
theorem sphereZonalNormConst_eq_div_sphereSurfaceArea {n : ℕ} (hn : 2 ≤ n) :
    sphereZonalNormConst n = sphereSurfaceArea (n - 1) / sphereSurfaceArea n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
  rw [sphereZonalNormConst_def, sphereSurfaceArea_def, sphereSurfaceArea_def, hcast,
    show Real.pi ^ ((n : ℝ) / 2) = Real.pi ^ (((n : ℝ) - 1) / 2) * Real.sqrt Real.pi by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring]
  have hG1 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp1 : Real.pi ^ (((n : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hG1, hG2, hp1, hsq]

private lemma inner_mem_Icc_sphere {n : ℕ} (x y : 𝕊 n) :
    ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : 𝔼 n) (y : 𝔼 n)
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h; exact abs_le.mp h

/-- Every `ContinuousOn g (Icc (-1) 1)` is a.e. strongly measurable for the inner-product
pushforward of `uniformSphereMeasure`. -/
theorem aestronglyMeasurable_map_inner_of_continuousOn {n : ℕ} (ξ : 𝕊 n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    AEStronglyMeasurable g
      ((uniformSphereMeasure (𝔼 n)).map (fun η : 𝕊 n ↦ ⟪(ξ : 𝔼 n), (η : 𝔼 n)⟫)) := by
  set μ := (uniformSphereMeasure (𝔼 n)).map (fun η : 𝕊 n ↦ ⟪(ξ : 𝔼 n), (η : 𝔼 n)⟫)
  have hf : Measurable (fun η : 𝕊 n ↦ ⟪(ξ : 𝔼 n), (η : 𝔼 n)⟫) := by fun_prop
  have hmem : ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 :=
    (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr
      (ae_of_all _ fun η ↦ inner_mem_Icc_sphere ξ η)
  rw [← Measure.restrict_eq_self_of_ae_mem hmem]
  exact hg.aestronglyMeasurable measurableSet_Icc

/-- Polar zonal integration formula on $\mathbb{S}^{n-1}$ against `volume.toSphere` (`2 ≤ n`). -/
theorem integral_zonal_toSphere {n : ℕ} (hn : 2 ≤ n) (ξ : 𝕊 n) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g
      ((uniformSphereMeasure (𝔼 n)).map (fun η : 𝕊 n ↦ ⟪(ξ : 𝔼 n), (η : 𝔼 n)⟫))) :
    ∫ η : 𝕊 n, g ⟪(ξ : 𝔼 n), (η : 𝔼 n)⟫ ∂(σₛ n) =
      sphereSurfaceArea (n - 1) *
        ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
  have hn1 : 1 ≤ n := by omega
  rw [toSphere_eq_smul_uniformSphereMeasure hn1, integral_smul_measure,
    ENNReal.toReal_ofReal (sphereSurfaceArea_pos hn1).le, smul_eq_mul,
    integral_zonal_uniformSphereMeasure hn ξ hg, sphereZonalNormConst_eq_div_sphereSurfaceArea hn,
    ← mul_assoc, mul_div_cancel₀ _ (sphereSurfaceArea_pos hn1).ne']

/-- Every `f : Lp ℝ p volume.toSphere` (`1 ≤ p ≤ ∞`) is integrable on `volume.toSphere`. -/
theorem integrable_toSphere_of_lp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (σₛ n)) : Integrable f (σₛ n) :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent Fact.out)

private lemma ae_uniformSphere_of_ae_toSphere {n : ℕ} (hn : 1 ≤ n) {P : (𝕊 n) → Prop}
    (h : ∀ᵐ x ∂(σₛ n), P x) : ∀ᵐ x ∂uniformSphereMeasure (𝔼 n), P x := by
  rw [toSphere_eq_smul_uniformSphereMeasure hn] at h
  exact (Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr (sphereSurfaceArea_pos hn)).ne').mp h

private lemma integrable_uniformSphere_of_toSphere {n : ℕ} (hn : 1 ≤ n) {f : (𝕊 n) → ℝ}
    (hf : Integrable f (σₛ n)) : Integrable f (uniformSphereMeasure (𝔼 n)) := by
  rw [toSphere_eq_smul_uniformSphereMeasure hn] at hf
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (sphereSurfaceArea_pos hn)).ne'
    ENNReal.ofReal_ne_top).mp hf

private lemma integral_toSphere_eq_smul_uniformSphere {n : ℕ} (hn : 1 ≤ n) (f : (𝕊 n) → ℝ) :
    ∫ x : 𝕊 n, f x ∂(σₛ n) = sphereSurfaceArea n * ∫ x : 𝕊 n, f x ∂uniformSphereMeasure (𝔼 n) := by
  rw [toSphere_eq_smul_uniformSphereMeasure hn, integral_smul_measure,
    ENNReal.toReal_ofReal (sphereSurfaceArea_pos hn).le, smul_eq_mul]

private lemma integrable_continuous_mul_integrable {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} {h f : α → ℝ}
    (hh : Continuous h) (hf : Integrable f μ) : Integrable (fun x ↦ h x * f x) μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  refine (hf.norm.const_mul (max M 0)).mono' (hh.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM x (mem_univ x)).trans (le_max_left _ _)) (norm_nonneg _)

private lemma integrable_prod_continuous_mul_snd {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [TopologicalSpace β] [CompactSpace β] [SecondCountableTopology β]
    [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ]
    {K : α × β → ℝ} {f : β → ℝ} (hK : Continuous K) (hf : Integrable f ν) :
    Integrable (fun q : α × β ↦ K q * f q.2) (μ.prod ν) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hbd : Integrable (fun q : α × β ↦ max M 0 * ‖f q.2‖) (μ.prod ν) :=
    ((integrable_const (1 : ℝ)).mul_prod hf.norm).const_mul (max M 0) |>.congr
      (ae_of_all _ fun q ↦ by simp)
  refine hbd.mono' (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    (ae_of_all _ fun q ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM q (mem_univ q)).trans (le_max_left _ _)) (norm_nonneg _)

end SurfaceAreaAndPolar

/-! ### Section 2: Normalized spherical Legendre polynomials and endpoint limit -/

section SphericalLegendre

/-- Normalized spherical Legendre polynomial $P_j^n(t) = C_j^{(n-2)/2}(t) / C_j^{(n-2)/2}(1)$. -/
def sphericalLegendrePoly (n j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1)⁻¹ *
    Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j

/-- Definitional unfolding of `MvPolynomial.sphericalLegendrePoly`. -/
theorem sphericalLegendrePoly_def (n j : ℕ) :
    sphericalLegendrePoly n j =
      Polynomial.C ((Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1)⁻¹ *
        Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j := rfl

/-- Evaluation of `sphericalLegendrePoly n j` as $C_j^{(n-2)/2}(t) / C_j^{(n-2)/2}(1)$. -/
theorem eval_sphericalLegendrePoly_eq_div (n j : ℕ) (t : ℝ) :
    (sphericalLegendrePoly n j).eval t =
      (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval t /
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1 := by
  rw [sphericalLegendrePoly_def, Polynomial.eval_mul, Polynomial.eval_C, div_eq_inv_mul]; ring

/-- Degree-`0` normalized spherical Legendre polynomial is identically `1`. -/
@[simp, grind =] theorem sphericalLegendrePoly_zero (n : ℕ) : sphericalLegendrePoly n 0 = 1 := by
  simp [sphericalLegendrePoly_def]

private lemma half_sub_two_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Degree-`1` normalized spherical Legendre polynomial is `X` for `3 ≤ n`. -/
@[simp, grind =] theorem sphericalLegendrePoly_one {n : ℕ} (hn : 3 ≤ n) :
    sphericalLegendrePoly n 1 = Polynomial.X := by
  have hnc : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sphericalLegendrePoly_def, Polynomial.gegenbauerPoly_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (by linarith : 2 * (((n : ℝ) - 2) / 2) ≠ 0), map_one, one_mul]

/-- Endpoint normalization $P_j^n(1) = 1$ for every `3 ≤ n` and `j : ℕ`. -/
@[simp, grind =] theorem eval_sphericalLegendrePoly_one {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (sphericalLegendrePoly n j).eval 1 = 1 := by
  rw [eval_sphericalLegendrePoly_eq_div,
    div_self (Polynomial.eval_one_gegenbauerPoly_pos (half_sub_two_pos hn) j).ne']

/-- Uniform bound $|P_j^n(t)| \le 1$ on $[-1, 1]$ for `3 ≤ n`. -/
theorem abs_eval_sphericalLegendrePoly_le_one {n : ℕ} (hn : 3 ≤ n) (j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |(sphericalLegendrePoly n j).eval t| ≤ 1 := by
  have hpos := Polynomial.eval_one_gegenbauerPoly_pos (half_sub_two_pos hn) j
  rw [eval_sphericalLegendrePoly_eq_div, abs_div, abs_of_pos hpos, div_le_one hpos]
  exact Polynomial.abs_gegenbauerPoly_eval_le_eval_one (half_sub_two_pos hn) j ht

/-- Exact derivative $(P_j^n)'(1) = j(j + n - 2) / (n - 1)$ for `3 ≤ n`. -/
theorem eval_one_derivative_sphericalLegendrePoly {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (Polynomial.derivative (sphericalLegendrePoly n j)).eval 1 =
      (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 1) := by
  have hnc : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hode := congrArg (Polynomial.eval (1 : ℝ)) (Polynomial.gegenbauerPoly_ode ℝ lam j)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, sub_self, zero_mul,
    zero_sub, mul_one, Polynomial.eval_zero] at hode
  have hpos : (Polynomial.gegenbauerPoly ℝ lam j).eval 1 ≠ 0 :=
    (Polynomial.eval_one_gegenbauerPoly_pos (half_sub_two_pos hn) j).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [show 2 * lam + 1 = (n : ℝ) - 1 by dsimp only [lam]; ring,
    show 2 * lam = (n : ℝ) - 2 by dsimp only [lam]; ring] at hode
  rw [sphericalLegendrePoly_def, Polynomial.derivative_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  have hder : (Polynomial.gegenbauerPoly ℝ lam j).derivative.eval 1 =
      ((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 1)) *
        (Polynomial.gegenbauerPoly ℝ lam j).eval 1 := by field_simp [hn1]; linarith
  change ((Polynomial.gegenbauerPoly ℝ lam j).eval 1)⁻¹ *
    (Polynomial.gegenbauerPoly ℝ lam j).derivative.eval 1 = _
  rw [hder]; field_simp [hpos, hn1]

/-- **Endpoint ratio limit**: for `3 ≤ n` and every `j : ℕ`,
$\lim_{t \to 1^-} (1 - P_j^n(t)) / (1 - P_1^n(t)) = j(j + n - 2) / (n - 1)$. -/
theorem tendsto_one_sub_sphericalLegendrePoly_div {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    Filter.Tendsto
      (fun t : ℝ ↦ (1 - (sphericalLegendrePoly n j).eval t) /
        (1 - (sphericalLegendrePoly n 1).eval t))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 1))) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (sphericalLegendrePoly n j).eval t)
      ((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 1)) 1 := by
    rw [← eval_one_derivative_sphericalLegendrePoly hn j]
    exact Polynomial.hasDerivAt (sphericalLegendrePoly n j) 1
  have hsub : Set.Iio (1 : ℝ) ⊆ ({(1 : ℝ)} : Set ℝ)ᶜ := fun t ht ↦ ne_of_lt ht
  refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 1 hsub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
  rw [slope_def_field, eval_sphericalLegendrePoly_one hn j, sphericalLegendrePoly_one hn,
    Polynomial.eval_X]
  field_simp [sub_ne_zero.mpr ht.ne, sub_ne_zero.mpr ht.ne']; ring

/-- Exact dimension formula for `harmonicSubmodule (Fin n) ℝ j` (`3 ≤ n`):
$\dim \mathcal{H}_j(\mathbb{R}^n) = \frac{2j + n - 2}{n - 2} C_j^{(n-2)/2}(1)$. -/
theorem finrank_harmonicSubmodule_fin {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (Module.finrank ℝ (harmonicSubmodule (Fin n) ℝ j) : ℝ) =
      ((2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnc : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hG2 (x : ℝ) (hx : 0 < x) : Real.Gamma (x + 2) = (x + 1) * x * Real.Gamma x := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hx.ne']; ring
  have hmult (k : ℕ) : (n.multichoose k : ℝ) =
      Real.Gamma ((k : ℝ) + (n : ℝ)) / ((k ! : ℝ) * Real.Gamma (n : ℝ)) := by
    rw [Nat.multichoose_eq, Nat.cast_choose ℝ (show k ≤ n + k - 1 by omega),
      show ((n + k - 1)! : ℝ) = Real.Gamma ((n : ℝ) + (k : ℝ)) by
        rw [← Real.Gamma_nat_eq_factorial]; congr 1
        exact_mod_cast (show n + k - 1 + 1 = n + k by omega),
      show (((n + k - 1 - k)! : ℕ) : ℝ) = Real.Gamma (n : ℝ) by
        rw [← Real.Gamma_nat_eq_factorial]; congr 1
        exact_mod_cast (show n + k - 1 - k + 1 = n by omega), add_comm (n : ℝ) (k : ℝ)]
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma (half_sub_two_pos hn),
    show 2 * (((n : ℝ) - 2) / 2) = (n : ℝ) - 2 by ring]
  have hGpos : Real.Gamma ((n : ℝ) - 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rcases j with _ | _ | e
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_zero_right]; norm_num; field_simp [hn2, hGpos]
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_one_right, Nat.factorial_one]; push_cast
    rw [one_mul, show (1 : ℝ) + ((n : ℝ) - 2) = ((n : ℝ) - 2) + 1 by ring,
      Real.Gamma_add_one (by linarith)]; field_simp [hn2, hGpos]; ring
  · rw [finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have hmono (b : ℕ) : n.multichoose b ≤ n.multichoose (b + 1) := by
      rcases n with _ | m; · omega
      rw [Nat.multichoose_succ_succ]; omega
    have hGn : Real.Gamma (n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) * Real.Gamma ((n : ℝ) - 2) := by
      simpa [show (n : ℝ) - 2 + 2 = (n : ℝ) by ring, show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring]
        using hG2 ((n : ℝ) - 2) (by linarith)
    have hGe : Real.Gamma ((e : ℝ) + (n : ℝ)) =
        ((e : ℝ) + (n : ℝ) - 1) * ((e : ℝ) + (n : ℝ) - 2) * Real.Gamma ((e : ℝ) + (n : ℝ) - 2) := by
      simpa [show (e : ℝ) + (n : ℝ) - 2 + 2 = (e : ℝ) + (n : ℝ) by ring,
        show (e : ℝ) + (n : ℝ) - 2 + 1 = (e : ℝ) + (n : ℝ) - 1 by ring]
        using hG2 ((e : ℝ) + (n : ℝ) - 2) (by linarith [Nat.cast_nonneg (α := ℝ) e])
    have hGe2 := hG2 ((e : ℝ) + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) e])
    rw [Nat.cast_sub ((hmono e).trans (hmono (e + 1))), hmult (e + 2), hmult e, hGn,
      show (((e + 2 : ℕ) : ℝ) + (n : ℝ)) = (e : ℝ) + (n : ℝ) + 2 by push_cast; ring,
      show (((e + 2 : ℕ) : ℝ) + ((n : ℝ) - 2)) = (e : ℝ) + (n : ℝ) by push_cast; ring,
      hGe2, hGe, Nat.factorial_succ, Nat.factorial_succ]; push_cast
    have hef : (e ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.factorial_ne_zero
    have he1 : (e : ℝ) + 1 ≠ 0 := by positivity
    have he2 : (e : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hef, he1, he2, (by linarith : (n : ℝ) - 1 ≠ 0), hn2, hGpos]; ring

end SphericalLegendre

/-! ### Section 3: General-dimension zonal harmonic identification and Funk–Hecke formula -/

section ZonalGegenbauerAndFunkHecke

private def northPole {n : ℕ} (hn : 3 ≤ n) : 𝕊 n :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩

private lemma inner_northPole_eq {n : ℕ} (hn : 3 ≤ n) (v : 𝔼 n) :
    ⟪(northPole hn : 𝔼 n), v⟫ = v ⟨0, by omega⟩ := by
  simp [northPole, EuclideanSpace.inner_single_left]

private lemma exists_isometry_fixing_northPole_to_two_coord {n : ℕ} (hn : 3 ≤ n) (u : 𝕊 n) :
    ∃ U₁ U₂ : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n),
      U₁.unitSphereEquiv (northPole hn) = northPole hn ∧
      U₂.unitSphereEquiv (northPole hn) = northPole hn ∧
      U₁ (u : 𝔼 n) = (u : 𝔼 n) ⟨0, by omega⟩ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
        Real.sqrt (1 - ((u : 𝔼 n) ⟨0, by omega⟩) ^ 2) •
          EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) ∧
      U₂ (u : 𝔼 n) = (u : 𝔼 n) ⟨0, by omega⟩ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) -
        Real.sqrt (1 - ((u : 𝔼 n) ⟨0, by omega⟩) ^ 2) •
          EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  let e0 : 𝔼 n := EuclideanSpace.single i0 1; let e1 : 𝔼 n := EuclideanSpace.single i1 1
  set z : ℝ := (u : 𝔼 n) i0; set r : ℝ := Real.sqrt (1 - z ^ 2)
  let uPerp : 𝔼 n := (u : 𝔼 n) - z • e0
  have hu_eq : (u : 𝔼 n) = z • e0 + uPerp := by dsimp only [uPerp]; abel
  have he0e1 : ⟪e0, e1⟫ = 0 := by
    change ⟪EuclideanSpace.single i0 (1 : ℝ), EuclideanSpace.single i1 (1 : ℝ)⟫ = 0
    rw [EuclideanSpace.inner_single_left]; simp [h01]
  have huPerp_orth : ⟪e0, uPerp⟫ = 0 := by
    change ⟪EuclideanSpace.single i0 (1 : ℝ), (u : 𝔼 n) - z • EuclideanSpace.single i0 (1 : ℝ)⟫ = 0
    rw [inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]; simp [z]
  have hnorm_uPerp : ‖uPerp‖ = r := by
    have hsq : ‖(u : 𝔼 n)‖ ^ 2 = z ^ 2 + ‖uPerp‖ ^ 2 := by
      conv_lhs => rw [hu_eq]
      rw [norm_add_sq_real, inner_smul_left, huPerp_orth, mul_zero, mul_zero, add_zero,
        norm_smul, show ‖e0‖ = 1 by change ‖EuclideanSpace.single i0 (1 : ℝ)‖ = 1; simp,
        mul_one, Real.norm_eq_abs, sq_abs]
    rw [norm_eq_of_mem_sphere u, one_pow] at hsq
    rw [← Real.sqrt_sq (norm_nonneg uPerp), show ‖uPerp‖ ^ 2 = 1 - z ^ 2 by linarith]
  have hnorm_re1 : ‖r • e1‖ = r := by
    rw [norm_smul, show ‖e1‖ = 1 by change ‖EuclideanSpace.single i1 (1 : ℝ)‖ = 1; simp,
      mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  let U₁ : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := (ℝ ∙ (uPerp - r • e1))ᗮ.reflection
  have hU1_e0 : U₁ e0 = e0 := Submodule.reflection_mem_subspace_eq_self <| by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, inner_smul_right,
      huPerp_orth, he0e1]; ring
  have hU1_u : U₁ (u : 𝔼 n) = z • e0 + r • e1 := by
    rw [hu_eq, map_add, map_smul, hU1_e0,
      Submodule.reflection_sub (hnorm_uPerp.trans hnorm_re1.symm)]
  let R1 : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := (ℝ ∙ e1)ᗮ.reflection
  have hR1_e0 : R1 e0 = e0 := Submodule.reflection_mem_subspace_eq_self <| by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, he0e1]
  refine ⟨U₁, U₁.trans R1,
    Subtype.ext (by rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; exact hU1_e0),
    Subtype.ext (by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; exact (congrArg R1 hU1_e0).trans hR1_e0),
    hU1_u, ?_⟩
  change R1 (U₁ (u : 𝔼 n)) = z • e0 - r • e1
  rw [hU1_u, map_add, map_smul, hR1_e0, map_smul,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg, sub_eq_add_neg]

private lemma exists_gegenbauer_expansion {lam : ℝ} (hlam : 0 < lam) :
    ∀ (d : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ d →
      ∃ c : ℕ → ℝ,
        Q = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.gegenbauerPoly ℝ lam k
  | 0, Q, hQ => ⟨fun _ ↦ Q.coeff 0, by
      rw [Finset.range_one, Finset.sum_singleton, Polynomial.gegenbauerPoly_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | d + 1, Q, hQ => by
    have hdeg := Polynomial.natDegree_gegenbauerPoly hlam (d + 1)
    have hlc : (Polynomial.gegenbauerPoly ℝ lam (d + 1)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
        rw [h, Polynomial.natDegree_zero] at hdeg; omega
    let a : ℝ := Q.coeff (d + 1) / (Polynomial.gegenbauerPoly ℝ lam (d + 1)).leadingCoeff
    let R : Polynomial ℝ := Q - Polynomial.C a * Polynomial.gegenbauerPoly ℝ lam (d + 1)
    have hRdeg : R.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hlt
      · rw [show (Polynomial.gegenbauerPoly ℝ lam (d + 1)).coeff (d + 1) =
              (Polynomial.gegenbauerPoly ℝ lam (d + 1)).leadingCoeff by
            rw [Polynomial.leadingCoeff, hdeg], div_mul_cancel₀ _ hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_gegenbauer_expansion hlam d R hRdeg
    refine ⟨fun k ↦ if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [show ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (if k = d + 1 then a else c k) * Polynomial.gegenbauerPoly ℝ lam k = R by
        rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by
          rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]]
    dsimp only [R]; ring

private lemma integral_gegenbauer_mul_toSphere_eq_zero_of_lt {n j k : ℕ} (hn : 3 ≤ n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ harmonicSubmodule (Fin n) ℝ j) (hk : k < j) :
    ∫ u : 𝕊 n, (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval
        ((u : 𝔼 n) ⟨0, by omega⟩) * sphereEval p u ∂(σₛ n) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let lam : ℝ := ((n : ℝ) - 2) / 2
  let S : Submodule ℝ C(𝕊 n, ℝ) :=
    { carrier := {f | ∫ u : 𝕊 n, f u * sphereEval p u ∂(σₛ n) = 0}
      zero_mem' := by change ∫ u : 𝕊 n, (0 : ℝ) * sphereEval p u ∂(σₛ n) = 0; simp
      add_mem' := fun {f g} hf hg ↦ by
        change ∫ u : 𝕊 n, (f u + g u) * sphereEval p u ∂(σₛ n) = 0
        have hi (h : C(𝕊 n, ℝ)) : Integrable (fun u : 𝕊 n ↦ h u * sphereEval p u) (σₛ n) :=
          (h.continuous.mul (sphereEval p).continuous).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        simp_rw [add_mul]; rw [integral_add (hi f) (hi g), hf, hg, add_zero]
      smul_mem' := fun c {f} hf ↦ by
        change ∫ u : 𝕊 n, (c * f u) * sphereEval p u ∂(σₛ n) = 0
        simp_rw [mul_assoc]; rw [integral_const_mul, hf, mul_zero] }
  have hle : ⨆ (d : ℕ) (_ : d ≤ k), sphericalHarmonicSubmodule (Fin n) d ≤ S :=
    iSup_le fun d ↦ iSup_le fun hdk f hf ↦ by
      rcases mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨r, hr, rfl⟩
      exact integral_sphereEval_mul_toSphere_eq_zero_of_ne hr hp (by omega)
  let q : MvPolynomial (Fin n) ℝ := ∑ m ∈ Finset.range (k + 1),
    C ((Polynomial.gegenbauerPoly ℝ lam k).coeff m) * X ⟨0, by omega⟩ ^ m
  have hq_eval (u : 𝕊 n) :
      sphereEval q u = (Polynomial.gegenbauerPoly ℝ lam k).eval ((u : 𝔼 n) ⟨0, by omega⟩) := by
    rw [map_sum, Polynomial.eval_eq_sum_range' (n := k + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_gegenbauerPoly_le ℝ lam k))]
    simp [sphereEval_apply]
  have hq_mem : sphereEval q ∈ ⨆ (d : ℕ) (_ : d ≤ k), sphericalHarmonicSubmodule (Fin n) d := by
    rw [map_sum]; refine Submodule.sum_mem _ fun m hm ↦ ?_
    have := Finset.mem_range.mp hm
    exact sphereEval_mem_biSup_sphericalHarmonicSubmodule <| (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]; exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; omega)
  simpa only [hq_eval] using show ∫ u : 𝕊 n, sphereEval q u * sphereEval p u ∂(σₛ n) = 0 from
    hle hq_mem

private lemma sphereEval_eq_poly_of_northPole_inv {n j : ℕ} (hn : 3 ≤ n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous j)
    (hinv : ∀ U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n), U.unitSphereEquiv (northPole hn) = northPole hn →
      ∀ u : 𝕊 n, sphereEval p (U.unitSphereEquiv u) = sphereEval p u) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ j ∧
      ∀ u : 𝕊 n, sphereEval p u = Q.eval ((u : 𝔼 n) ⟨0, by omega⟩) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  classical
  let Q : Polynomial ℝ := ∑ d ∈ p.support,
    if (∀ i : Fin n, i ≠ i0 → i ≠ i1 → d i = 0) ∧ d i1 % 2 = 0 then
      Polynomial.C (p.coeff d) * (1 - Polynomial.X ^ 2) ^ (d i1 / 2) * Polynomial.X ^ (d i0)
    else 0
  refine ⟨Q, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_), fun u ↦ ?_⟩
  · dsimp only [Function.comp_apply]; split_ifs with h
    · have hsum : d i0 + d i1 ≤ j := by
        have htot : ∑ i : Fin n, d i = j := by
          have := hp (mem_support_iff.mp hd); rw [Finsupp.weight_eq_sum] at this; simpa using this
        rw [← Finset.sum_pair h01, ← htot]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d) *
        (1 - Polynomial.X ^ 2) ^ (d i1 / 2)) (q := (Polynomial.X ^ (d i0) : Polynomial ℝ))
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (p.coeff d))
        (q := ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d i1 / 2)))
      have h3 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (d i1 / 2)).natDegree ≤ (d i1 / 2) * 2 :=
        Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
          ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
      rw [Polynomial.natDegree_X_pow] at h1; rw [Polynomial.natDegree_C, zero_add] at h2; omega
    · simp
  · obtain ⟨U₁, U₂, hU1_fix, hU2_fix, hU1_u, hU2_u⟩ :=
      exists_isometry_fixing_northPole_to_two_coord hn u
    set z : ℝ := (u : 𝔼 n) i0; set r : ℝ := Real.sqrt (1 - z ^ 2)
    have hr2 : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt <| by
      have h := inner_mem_Icc_sphere (northPole hn) u; rw [inner_northPole_eq] at h
      nlinarith [h.1, h.2]
    let v (s : ℝ) : Fin n → ℝ := fun i ↦ if i = i0 then z else if i = i1 then s else 0
    have hcoord (U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n)) (s : ℝ)
        (hU : U (u : 𝔼 n) = z • EuclideanSpace.single i0 1 + s • EuclideanSpace.single i1 1) :
        (fun i ↦ (U (u : 𝔼 n)) i) = v s := by
      ext i; rw [hU]; dsimp only [v]
      split_ifs with hi0 hi1
      · subst hi0; simp [h01]
      · subst hi1; simp [h01.symm]
      · simp [hi0, hi1]
    have hpos : sphereEval p u = eval (v r) p := by
      rw [← hinv U₁ hU1_fix u, sphereEval_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      simp_rw [Algebra.algebraMap_self, RingHom.id_apply]
      rw [hcoord U₁ r hU1_u]
    have hneg : sphereEval p u = eval (v (-r)) p := by
      rw [← hinv U₂ hU2_fix u, sphereEval_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      simp_rw [Algebra.algebraMap_self, RingHom.id_apply]
      rw [hcoord U₂ (-r) (by rw [hU2_u, neg_smul, sub_eq_add_neg])]
    rw [show sphereEval p u = (eval (v r) p + eval (v (-r)) p) / 2 by linarith,
      eval_eq', eval_eq', ← Finset.sum_add_distrib, Finset.sum_div, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hprod (s : ℝ) : ∏ i : Fin n, v s i ^ d i =
        if ∀ i : Fin n, i ≠ i0 → i ≠ i1 → d i = 0 then z ^ d i0 * s ^ d i1 else 0 := by
      split_ifs with hall
      · have hsub : (Finset.univ : Finset (Fin n)) = {i0, i1} ∪ (Finset.univ \ {i0, i1}) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and,
            true_iff]; exact em _
        rw [hsub, Finset.prod_union disjoint_sdiff_self_right, Finset.prod_pair h01,
          Finset.prod_eq_one fun i hi ↦ ?_, mul_one]
        · simp [v, h01.symm]
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hi; rw [hall i hi.1 hi.2, pow_zero]
      · push Not at hall; obtain ⟨k, hk0, hk1, hdk⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [v, hk0, hk1, zero_pow hdk])
    rw [hprod r, hprod (-r)]; split_ifs with h1 h2
    · rcases Nat.even_or_odd (d i1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [show d i1 / 2 = m by omega]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, ← hr2]
        rw [show (-r) ^ d i1 = r ^ d i1 by rw [hm, ← two_mul, pow_mul, neg_sq, ← pow_mul],
          show r ^ d i1 = (r ^ 2) ^ m by rw [hm, ← two_mul, pow_mul]]; ring
      · exact absurd h2.2 (by omega)
    · rcases Nat.even_or_odd (d i1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact absurd ⟨h1, by omega⟩ h2
      · rw [Polynomial.eval_zero, show (-r) ^ d i1 = -(r ^ d i1) by
          rw [hm, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring]; ring
    · tauto
    · simp

private lemma sphereEval_eq_mul_gegenbauer_of_northPole_inv {n j : ℕ} (hn : 3 ≤ n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ harmonicSubmodule (Fin n) ℝ j)
    (hinv : ∀ U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n), U.unitSphereEquiv (northPole hn) = northPole hn →
      ∀ u : 𝕊 n, sphereEval p (U.unitSphereEquiv u) = sphereEval p u) :
    ∀ u : 𝕊 n, sphereEval p u =
      (sphereEval p (northPole hn) / (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval ((u : 𝔼 n) ⟨0, by omega⟩) := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  have h2lam : 2 * lam = ((n - 2 : ℕ) : ℝ) := by
    dsimp only [lam]; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  obtain ⟨Q, hQ_deg, hQ_eval⟩ :=
    sphereEval_eq_poly_of_northPole_inv hn (mem_harmonicSubmodule_iff.mp hp).1 hinv
  obtain ⟨c, hQ_exp⟩ := exists_gegenbauer_expansion hlam j Q hQ_deg
  have hc_zero : ∀ k < j, c k = 0 := fun k hk ↦ by
    have horth := integral_gegenbauer_mul_toSphere_eq_zero_of_lt hn hp hk
    have hfun : (fun u : 𝕊 n ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval ((u : 𝔼 n) ⟨0, by omega⟩) *
        sphereEval p u) = fun u : 𝕊 n ↦ (fun t ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t *
          Q.eval t) ⟪(northPole hn : 𝔼 n), (u : 𝔼 n)⟫ :=
      funext fun u ↦ by dsimp only; rw [hQ_eval, inner_northPole_eq]
    have hcont_kQ : ContinuousOn
        (fun t : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam k).eval t * Q.eval t) (Set.Icc (-1 : ℝ) 1) :=
      ((Polynomial.gegenbauerPoly ℝ lam k).continuous.mul Q.continuous).continuousOn
    rw [hfun, integral_zonal_toSphere (by omega) (northPole hn)
      (aestronglyMeasurable_map_inner_of_continuousOn _ hcont_kQ)] at horth
    have hI0 := (mul_eq_zero.mp horth).resolve_left (sphereSurfaceArea_pos (by omega)).ne'
    have hexp : (fun θ : ℝ ↦ ((Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
        Q.eval (Real.cos θ)) * (Real.sin θ) ^ (n - 2)) = fun θ ↦ ∑ m ∈ Finset.range (j + 1),
        c m * ((Real.sin θ) ^ (2 * lam) * (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
          (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos θ)) := funext fun θ ↦ by
      rw [hQ_exp, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C]; rw [h2lam, Real.rpow_natCast]; ring
    rw [hexp, intervalIntegral.integral_finsetSum fun m _ ↦ by
        simpa only [h2lam, Real.rpow_natCast] using (by fun_prop : Continuous fun θ : ℝ ↦
          c m * ((Real.sin θ) ^ (n - 2) * (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
            (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos θ))).intervalIntegrable 0 Real.pi,
      Finset.sum_congr rfl fun m _ ↦ show ∫ θ in (0 : ℝ)..Real.pi,
          c m * ((Real.sin θ) ^ (2 * lam) * (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
            (Polynomial.gegenbauerPoly ℝ lam m).eval (Real.cos θ)) =
          if m = k then c k * ∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ) ^ (2 * lam) * ((Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ)) ^ 2
          else 0 by
        rw [intervalIntegral.integral_const_mul]
        by_cases hmk : m = k
        · subst hmk; simp only [↓reduceIte, sq, mul_assoc]
        · rw [ite_eq_right fun h ↦ absurd h hmk,
            Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero hlam (Ne.symm hmk),
            mul_zero],
      Finset.sum_ite_eq'] at hI0
    simp only [Finset.mem_range, show k < j + 1 by omega, ↓reduceIte] at hI0
    rw [Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_sq hlam k] at hI0
    have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < (k : ℝ) + 2 * lam)
    have := Real.Gamma_pos_of_pos hlam
    have : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have : (0 : ℝ) < (k : ℝ) + lam := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (mul_eq_zero.mp hI0).resolve_right (by positivity : (0 : ℝ) < _).ne'
  have hQ_eq : Q = Polynomial.C (c j) * Polynomial.gegenbauerPoly ℝ lam j := by
    rw [hQ_exp, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul], zero_add]
  have hcj : c j = sphereEval p (northPole hn) / (Polynomial.gegenbauerPoly ℝ lam j).eval 1 := by
    have hnp := hQ_eval (northPole hn)
    rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_C,
      show (northPole hn : 𝔼 n) ⟨0, by omega⟩ = 1 by simp [northPole]] at hnp
    exact (eq_div_iff (Polynomial.eval_one_gegenbauerPoly_pos hlam j).ne').mpr hnp.symm
  intro u; rw [hQ_eval u, hQ_eq, hcj, Polynomial.eval_mul, Polynomial.eval_C]

/-- **General-dimension zonal harmonic Gegenbauer identification** ($n \ge 3$):
$Z_j(x, y) = \frac{2j + n - 2}{n - 2} C_j^{(n-2)/2}(\langle x, y \rangle)$. -/
theorem zonalHarmonic_fin_apply {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (x y : 𝕊 n) :
    (zonalHarmonic j x : C(𝕊 n, ℝ)) y =
      ((2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  suffices hnorth : ∀ u : 𝕊 n, (zonalHarmonic j (northPole hn) : C(𝕊 n, ℝ)) u =
      ((2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
        (Polynomial.gegenbauerPoly ℝ lam j).eval ((u : 𝔼 n) ⟨0, by omega⟩) by
    let U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n) := (ℝ ∙ ((x : 𝔼 n) - (northPole hn : 𝔼 n)))ᗮ.reflection
    have hUx : U.unitSphereEquiv x = northPole hn := Subtype.ext <| by
      simpa [U] using Submodule.reflection_sub
        ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere (northPole hn)).symm)
    rw [← zonalHarmonic_map_linearIsometryEquiv j U x y, hUx, hnorth (U.unitSphereEquiv y)]
    congr 2; rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    have hU : U (x : 𝔼 n) = (northPole hn : 𝔼 n) := by
      simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using congrArg Subtype.val hUx
    rw [← U.inner_map_map, hU, inner_northPole_eq]
  rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic j
      (northPole hn)).property with ⟨p, hp, hpeq⟩
  have hinv : ∀ U : (𝔼 n) ≃ₗᵢ[ℝ] (𝔼 n), U.unitSphereEquiv (northPole hn) = northPole hn →
      ∀ u : 𝕊 n, sphereEval p (U.unitSphereEquiv u) = sphereEval p u := fun U hU u ↦ by
    rw [hpeq]; have h := zonalHarmonic_map_linearIsometryEquiv j U (northPole hn) u; rwa [hU] at h
  have hdiag : sphereEval p (northPole hn) / (Polynomial.gegenbauerPoly ℝ lam j).eval 1 =
      (2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) := by
    rw [hpeq, zonalHarmonic_apply_self, finrank_harmonicSubmodule_fin hn j]
    exact mul_div_cancel_right₀ _ (Polynomial.eval_one_gegenbauerPoly_pos hlam j).ne'
  intro u; rw [← hpeq, sphereEval_eq_mul_gegenbauer_of_northPole_inv hn hp hinv u, hdiag]

private lemma integral_toSphere_funkHecke_gegenbauer {n j k : ℕ} (hn : 3 ≤ n) (x : 𝕊 n)
    (Y : sphericalHarmonicSubmodule (Fin n) j) :
    ∫ y : 𝕊 n, (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ *
        (Y : C(𝕊 n, ℝ)) y ∂(σₛ n) =
      (sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval (Real.cos θ) *
          (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) *
        (Y : C(𝕊 n, ℝ)) x := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hnc : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < lam := half_sub_two_pos hn
  have h2lam : 2 * lam = ((n - 2 : ℕ) : ℝ) := by
    dsimp only [lam]; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hcoeff_pos : 0 < (2 * (k : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) :=
    div_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  have hZ (y : 𝕊 n) : (Polynomial.gegenbauerPoly ℝ lam k).eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ =
      ((2 * (k : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2))⁻¹ * (zonalHarmonic k x : C(𝕊 n, ℝ)) y := by
    rw [zonalHarmonic_fin_apply hn k x y, ← mul_assoc, inv_mul_cancel₀ hcoeff_pos.ne', one_mul]
  simp_rw [hZ, mul_assoc]
  rw [integral_const_mul, integral_toSphere_eq_smul_uniformSphere (by omega),
    show ∫ θ in (0 : ℝ)..Real.pi,
          (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
            ((sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) =
        ((Polynomial.gegenbauerPoly ℝ lam j).eval 1)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) ^ (2 * lam) * (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
            (Polynomial.gegenbauerPoly ℝ lam j).eval (Real.cos θ) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [eval_sphericalLegendrePoly_eq_div, h2lam, Real.rpow_natCast, div_eq_inv_mul]; ring]
  by_cases hkj : k = j
  · subst hkj
    rw [integral_zonalHarmonic_mul,
      show (fun θ : ℝ ↦ (Real.sin θ) ^ (2 * lam) *
          (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
          (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ)) =
        fun θ ↦ (Real.sin θ) ^ (2 * lam) *
          ((Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ)) ^ 2 by ext θ; ring,
      Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_sq hlam k,
      Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam]
    have hdup := Real.Gamma_mul_Gamma_add_half lam
    have hG_n : Real.Gamma ((n : ℝ) / 2) = lam * Real.Gamma lam := by
      simpa [show lam + 1 = (n : ℝ) / 2 by dsimp only [lam]; ring] using Real.Gamma_add_one hlam.ne'
    have hpi_rel : Real.pi ^ ((n : ℝ) / 2) = Real.pi ^ (lam + 1 / 2) * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; dsimp only [lam]; ring
    rw [sphereSurfaceArea_def, sphereSurfaceArea_def, hG_n, hpi_rel,
      show (((n - 1 : ℕ) : ℝ)) / 2 = lam + 1 / 2 by
        dsimp only [lam]; rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
      show 2 * (k : ℝ) + (n : ℝ) - 2 = 2 * ((k : ℝ) + lam) by dsimp only [lam]; ring,
      show (n : ℝ) - 2 = 2 * lam by dsimp only [lam]; ring]
    have hG1 : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hG2 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG4 : Real.Gamma ((k : ℝ) + 2 * lam) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hkl : (k : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_sq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
      (Real.mul_self_sqrt Real.pi_pos.le).symm
    have hscalar :
        (2 * ((k : ℝ) + lam) / (2 * lam))⁻¹ *
          (2 * (Real.pi ^ (lam + 1 / 2) * Real.sqrt Real.pi) / (lam * Real.Gamma lam)) =
        2 * Real.pi ^ (lam + 1 / 2) / Real.Gamma (lam + 1 / 2) *
          ((Real.Gamma ((k : ℝ) + 2 * lam) / ((k ! : ℝ) * Real.Gamma (2 * lam)))⁻¹ *
            (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((k : ℝ) + 2 * lam) /
              ((k ! : ℝ) * ((k : ℝ) + lam) * Real.Gamma lam ^ 2))) := by
      field_simp [hG1, hG2, hG3, hG4, hkf, hkl, hlam.ne', hsq]
      rw [show (2 * lam + 1) / 2 = lam + 1 / 2 by ring]
      linear_combination
        Real.sqrt Real.pi * hdup - Real.Gamma (2 * lam) * (2 : ℝ) ^ (1 - 2 * lam) * hpi_sq
    rw [← mul_assoc, hscalar]; ring
  · rw [Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero hlam hkj,
      mul_zero, zero_mul, mul_zero]
    rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic k x).property with ⟨p, hp, hpeq⟩
    rcases mem_sphericalHarmonicSubmodule_iff.mp Y.property with ⟨q, hq, hqeq⟩
    rw [← hpeq, ← hqeq,
      integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp hq hkj, mul_zero, mul_zero]

/-- **General-dimension Funk–Hecke formula** ($n \ge 3$): for any continuous zonal profile
`g` on `[-1, 1]` and degree-`j` spherical harmonic `Y`,
$\int_{\mathbb{S}^{n-1}} g(\langle x, y \rangle) Y(y)\,d\sigma(y) =
  \omega_{n-2}(\int_0^\pi g(\cos \theta)P_j^n(\cos \theta)(\sin \theta)^{n-2}\,d\theta) Y(x)$. -/
theorem integral_toSphere_funkHecke {n j : ℕ} (hn : 3 ≤ n) (x : 𝕊 n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (Y : sphericalHarmonicSubmodule (Fin n) j) :
    ∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * (Y : C(𝕊 n, ℝ)) y ∂(σₛ n) =
      (sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) *
        (Y : C(𝕊 n, ℝ)) x := by
  have hlam : (0 : ℝ) < ((n : ℝ) - 2) / 2 := half_sub_two_pos hn
  let ev (f : ℝ → ℝ) : ℝ := sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
    f (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)
  have hpoly (P : Polynomial ℝ) :
      ∫ y : 𝕊 n, P.eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n) =
          ev (fun t ↦ P.eval t) * Y.val x := by
    obtain ⟨c, hP⟩ := exists_gegenbauer_expansion hlam P.natDegree P le_rfl
    have hev (t : ℝ) : P.eval t = ∑ k ∈ Finset.range (P.natDegree + 1),
        c k * (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval t := by
      conv_lhs => rw [hP]
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C]
    simp_rw [hev, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun k _ ↦
        (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)),
      show ev (fun t ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
            c k * (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval t) =
          ∑ k ∈ Finset.range (P.natDegree + 1),
            c k * ev (fun t ↦ (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval t) by
        dsimp only [ev]; simp_rw [Finset.sum_mul, mul_assoc]
        rw [intervalIntegral.integral_finsetSum fun k _ ↦
            (by fun_prop : Continuous fun θ : ℝ ↦ c k * _).intervalIntegrable 0 Real.pi,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]; ring,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, integral_toSphere_funkHecke_gegenbauer hn x Y]; ring
  have hcont_g : Continuous (fun y : 𝕊 n ↦ g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫) :=
    hg.comp_continuous (by fun_prop) fun y ↦ inner_mem_Icc_sphere x y
  obtain ⟨CY, hCY⟩ := isCompact_univ.exists_bound_of_continuousOn Y.val.continuous.continuousOn
  set C1 : ℝ := max CY 0
  set M : ℝ := sphereSurfaceArea n * C1 + sphereSurfaceArea (n - 1) * Real.pi * |Y.val x|
  have hM0 : 0 ≤ M := by
    have := sphereSurfaceArea_pos (n := n) (by omega)
    have := sphereSurfaceArea_pos (n := n - 1) (by omega); positivity
  let Δ (f : ℝ → ℝ) : ℝ := (∫ y : 𝕊 n, f ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n)) - ev f * Y.val x
  suffices hΔ : ∀ ε > 0, |Δ g| ≤ ε from sub_eq_zero.mp <| by
    by_contra hne; have : 0 < |Δ g| := abs_pos.mpr hne; linarith [hΔ (|Δ g| / 2) (by positivity)]
  intro ε hε
  obtain ⟨P, hPg⟩ :=
    exists_polynomial_near_of_continuousOn (-1) 1 g hg (ε / (M + 1)) (by positivity)
  have h1 : |(∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n)) -
      (∫ y : 𝕊 n, P.eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n))| ≤
      sphereSurfaceArea n * C1 * (ε / (M + 1)) := by
    have hi1 : Integrable (fun y : 𝕊 n ↦ g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y) (σₛ n) :=
      (hcont_g.mul Y.val.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable (fun y : 𝕊 n ↦ P.eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y) (σₛ n) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (integrable_const (C1 * (ε / (M + 1)))) (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
    · dsimp only; rw [← sub_mul, abs_mul, mul_comm C1]
      exact mul_le_mul (by rw [abs_sub_comm]; exact (hPg _ (inner_mem_Icc_sphere x y)).le)
        ((hCY y (mem_univ y)).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
    · rw [integral_const, toSphere_volume_real_univ (by omega), smul_eq_mul]; ring
  have h2 : |ev g * Y.val x - ev (fun t ↦ P.eval t) * Y.val x| ≤
      sphereSurfaceArea (n - 1) * Real.pi * |Y.val x| * (ε / (M + 1)) := by
    have hc1 : ContinuousOn (fun θ : ℝ ↦
        g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2))
        (Set.uIcc 0 Real.pi) :=
      ((hg.comp Real.continuous_cos.continuousOn fun θ _ ↦
          ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
        ((sphericalLegendrePoly n j).continuous.comp Real.continuous_cos).continuousOn).mul
        (Real.continuous_sin.pow (n - 2)).continuousOn
    have hc2 : Continuous (fun θ : ℝ ↦ P.eval (Real.cos θ) *
        (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) := by fun_prop
    dsimp only [ev]
    rw [← sub_mul, abs_mul, ← mul_sub,
      ← intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.intervalIntegrable 0 Real.pi),
      abs_mul, abs_of_pos (sphereSurfaceArea_pos (by omega))]
    have hstep : |∫ θ in (0 : ℝ)..Real.pi,
        (g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) -
          P.eval (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) *
            (Real.sin θ) ^ (n - 2))| ≤ Real.pi * (ε / (M + 1)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans <|
        (intervalIntegral.integral_mono_on Real.pi_pos.le
          (hc1.sub hc2.continuousOn).abs.intervalIntegrable
          (intervalIntegrable_const (c := ε / (M + 1))) fun θ _ ↦ ?_).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
      rw [Pi.sub_apply, ← sub_mul, ← sub_mul, abs_mul, abs_mul]
      have hsin : |(Real.sin θ) ^ (n - 2)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      have hP1 := abs_eval_sphericalLegendrePoly_le_one hn j
        ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hgp : |g (Real.cos θ) - P.eval (Real.cos θ)| ≤ ε / (M + 1) := by
        rw [abs_sub_comm]; exact (hPg _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).le
      exact (by gcongr : _ ≤ |g (Real.cos θ) - P.eval (Real.cos θ)| * 1 * 1).trans (by linarith)
    have := sphereSurfaceArea_pos (n := n - 1) (by omega)
    exact (by gcongr : _ ≤
        sphereSurfaceArea (n - 1) * (Real.pi * (ε / (M + 1))) * |Y.val x|).trans_eq
      (by ring)
  have htri : |Δ g| ≤ M * (ε / (M + 1)) := by
    rw [← sub_zero (Δ g), ← sub_eq_zero.mpr (hpoly P),
      show Δ g - Δ (fun t ↦ P.eval t) =
          ((∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n)) -
            (∫ y : 𝕊 n, P.eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n))) -
          (ev g * Y.val x - ev (fun t ↦ P.eval t) * Y.val x) by dsimp only [Δ]; ring]
    linarith [abs_sub ((∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n)) -
        (∫ y : 𝕊 n, P.eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y.val y ∂(σₛ n)))
      (ev g * Y.val x - ev (fun t ↦ P.eval t) * Y.val x)]
  exact htri.trans <| (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
    (mul_div_cancel₀ ε (by linarith))

end ZonalGegenbauerAndFunkHecke

/-! ### Section 4: $L^p(\mathbb{S}^{n-1})$ zonal convolutions, projections, and subspaces -/

section ZonalOperatorsLp

/-- Pointwise spherical zonal convolution: `(zonalConvFun n g f) x = ∫ y, g ⟪x, y⟫ * f y ∂σ`. -/
def zonalConvFun (n : ℕ) (g : ℝ → ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) : ℝ :=
  ∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * f y ∂(σₛ n)

/-- Definitional unfolding of `MvPolynomial.zonalConvFun`. -/
theorem zonalConvFun_def (n : ℕ) (g : ℝ → ℝ) (f : (𝕊 n) → ℝ) (x : 𝕊 n) :
    zonalConvFun n g f x = ∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * f y ∂(σₛ n) := rfl

private lemma zonalConvFun_bound_const_nonneg {n : ℕ} (hn : 2 ≤ n) (g : ℝ → ℝ) :
    0 ≤ sphereSurfaceArea (n - 1) *
      ∫ θ in (0 : ℝ)..Real.pi, |g (Real.cos θ)| * (Real.sin θ) ^ (n - 2) :=
  mul_nonneg (sphereSurfaceArea_pos (by omega)).le <|
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦
      mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _)

/-- Continuity of `zonalConvFun n g f` for integrable `f` and continuous `g` on `[-1, 1]`. -/
theorem continuous_zonalConvFun {n : ℕ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    {f : (𝕊 n) → ℝ} (hf : Integrable f (σₛ n)) : Continuous (zonalConvFun n g f) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine continuous_of_dominated (bound := fun y : 𝕊 n ↦ max M 0 * ‖f y‖)
    (fun x ↦ (hg.comp_continuous (by fun_prop) fun y ↦
      inner_mem_Icc_sphere x y).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM _ (inner_mem_Icc_sphere x y)).trans (le_max_left _ _))
        (norm_nonneg _))
    (hf.norm.const_mul (max M 0))
    (ae_of_all _ fun y ↦
      (hg.comp_continuous (by fun_prop) fun x ↦ inner_mem_Icc_sphere x y).mul continuous_const)

/-- Schur $L^p$-seminorm estimate for `zonalConvFun` ($1 \le p \le \infty$, `2 ≤ n`). -/
theorem eLpNorm_zonalConvFun_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) {f : (𝕊 n) → ℝ} (hf : MemLp f p (σₛ n)) :
    eLpNorm (zonalConvFun n g f) p (σₛ n) ≤
      ENNReal.ofReal (sphereSurfaceArea (n - 1) *
          ∫ θ in (0 : ℝ)..Real.pi, |g (Real.cos θ)| * (Real.sin θ) ^ (n - 2)) *
        eLpNorm f p (σₛ n) := by
  set C : ℝ := sphereSurfaceArea (n - 1) *
    ∫ θ in (0 : ℝ)..Real.pi, |g (Real.cos θ)| * (Real.sin θ) ^ (n - 2)
  let k : (𝕊 n) → (𝕊 n) → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal |g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫|
  have hk_meas : AEMeasurable (Function.uncurry k) ((σₛ n).prod (σₛ n)) :=
    (ENNReal.continuous_ofReal.comp (hg.abs.comp_continuous (by fun_prop)
      fun q : (𝕊 n) × (𝕊 n) ↦ inner_mem_Icc_sphere q.1 q.2)).measurable.aemeasurable
  have hrow : ∀ x : 𝕊 n, ∫⁻ y, k x y ∂(σₛ n) ≤ ENNReal.ofReal C := fun x ↦ by
    have hint_x : Integrable (fun y : 𝕊 n ↦ |g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫|) (σₛ n) :=
      (hg.abs.comp_continuous (by fun_prop) fun y ↦
        inner_mem_Icc_sphere x y).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ ↦ abs_nonneg _),
      integral_zonal_toSphere hn x (aestronglyMeasurable_map_inner_of_continuousOn x hg.abs)]
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := σₛ n) (ν := σₛ n) (k := k) hk_meas
    hf.aestronglyMeasurable.eNorm hp (ae_of_all _ hrow) (ae_of_all _ fun y ↦ by
      rw [show (fun x ↦ k x y) = fun x ↦ k y x from funext fun x ↦ by
        dsimp only [k]; rw [real_inner_comm]]; exact hrow y)
  have h0 : 0 ≤ 1 - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hptop; · simp
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hptop hp))
  rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one,
    eLpNorm_eNorm f hf.aestronglyMeasurable] at hschur
  have hconv_m : AEStronglyMeasurable (zonalConvFun n g f) (σₛ n) :=
    (continuous_zonalConvFun hg
      (memLp_one_iff_integrable.mp (hf.mono_exponent hp))).aestronglyMeasurable
  refine (eLpNorm_mono_eNorm hconv_m fun x ↦ ?_).trans hschur
  rw [eNorm_eq_self]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq <|
    lintegral_congr fun y ↦ by rw [eNorm_mul, ← ofReal_norm, Real.norm_eq_abs]

/-- `MemLp` preservation under `zonalConvFun` ($1 \le p \le \infty$, `2 ≤ n`). -/
theorem memLp_zonalConvFun {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) {f : (𝕊 n) → ℝ}
    (hf : MemLp f p (σₛ n)) : MemLp (zonalConvFun n g f) p (σₛ n) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <|
    (eLpNorm_zonalConvFun_le hn hp hg hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Bounded linear zonal convolution operator on $L^p(\mathbb{S}^{n-1}, \sigma)$
($1 \le p \le \infty$, `2 ≤ n`) induced by a continuous profile `g` on `[-1, 1]`. -/
def zonalConvLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 2 ≤ n) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) : Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_zonalConvFun hn Fact.out hg (Lp.memLp f)).toLp (zonalConvFun n g f)
      map_add' := fun f₁ f₂ ↦ by
        have hpt : zonalConvFun n g (f₁ + f₂ : Lp ℝ p (σₛ n)) =ᵐ[σₛ n]
            (zonalConvFun n g f₁ + zonalConvFun n g f₂) := ae_of_all _ fun x ↦ by
          dsimp only [zonalConvFun, Pi.add_apply]
          have hgx : Continuous (fun y : 𝕊 n ↦ g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫) :=
            hg.comp_continuous (by fun_prop) fun y ↦ inner_mem_Icc_sphere x y
          have hc : ∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * (f₁ + f₂ : Lp ℝ p (σₛ n)) y ∂(σₛ n) =
              ∫ y : 𝕊 n, (g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * f₁ y +
                g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * f₂ y) ∂(σₛ n) :=
            integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun y hy ↦ by
              dsimp only; rw [hy, Pi.add_apply, mul_add])
          rw [hc,
            integral_add (integrable_continuous_mul_integrable hgx (integrable_toSphere_of_lp f₁))
              (integrable_continuous_mul_integrable hgx (integrable_toSphere_of_lp f₂))]
        exact Lp.ext ((MemLp.coeFn_toLp _).trans <| hpt.trans ((Lp.coeFn_add _ _).trans
          ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm)
      map_smul' := fun c f ↦ by
        have hpt : zonalConvFun n g (c • f : Lp ℝ p (σₛ n)) =ᵐ[σₛ n]
            c • zonalConvFun n g f := ae_of_all _ fun x ↦ by
          dsimp only [zonalConvFun, Pi.smul_apply, smul_eq_mul]
          have hc : ∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * (c • f : Lp ℝ p (σₛ n)) y ∂(σₛ n) =
              ∫ y : 𝕊 n, c * (g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * f y) ∂(σₛ n) :=
            integral_congr_ae ((Lp.coeFn_smul c f).mono fun y hy ↦ by
              dsimp only; rw [hy, Pi.smul_apply, smul_eq_mul]; ring)
          rw [hc, integral_const_mul]
        exact Lp.ext ((MemLp.coeFn_toLp _).trans <| hpt.trans ((Lp.coeFn_smul c _).trans
          ((MemLp.coeFn_toLp _).const_smul c)).symm) }
    (sphereSurfaceArea (n - 1) *
      ∫ θ in (0 : ℝ)..Real.pi, |g (Real.cos θ)| * (Real.sin θ) ^ (n - 2))
    fun f ↦ by
      change ‖(memLp_zonalConvFun hn Fact.out hg (Lp.memLp f)).toLp (zonalConvFun n g f)‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_zonalConvFun hn Fact.out hg (Lp.memLp f)))]
      refine (ENNReal.toReal_mono
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)).ne
        (eLpNorm_zonalConvFun_le hn Fact.out hg (Lp.memLp f))).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zonalConvFun_bound_const_nonneg hn g)]

/-- Almost-everywhere pointwise formula for `zonalConvLp`. -/
theorem coeFn_zonalConvLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) (f : Lp ℝ p (σₛ n)) :
    (zonalConvLp n p hn g hg f : (𝕊 n) → ℝ) =ᵐ[σₛ n] zonalConvFun n g f :=
  MemLp.coeFn_toLp (memLp_zonalConvFun hn Fact.out hg (Lp.memLp f))

/-- Continuous representative of `zonalConvLp n p hn g hg f`. -/
theorem zonalConvLp_eq_toLp_continuous {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) (f : Lp ℝ p (σₛ n)) :
    zonalConvLp n p hn g hg f = ContinuousMap.toLp p (σₛ n) ℝ
      ⟨zonalConvFun n g f, continuous_zonalConvFun hg (integrable_toSphere_of_lp f)⟩ :=
  let F : C(𝕊 n, ℝ) :=
    ⟨zonalConvFun n g f, continuous_zonalConvFun hg (integrable_toSphere_of_lp f)⟩
  Lp.ext ((coeFn_zonalConvLp hn hg f).trans
    (ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) F).symm)

/-- **Schur $L^p$ operator norm bound** for `zonalConvLp` ($1 \le p \le \infty$, `2 ≤ n`). -/
theorem opNorm_zonalConvLp_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ‖zonalConvLp n p hn g hg‖ ≤
      sphereSurfaceArea (n - 1) *
        ∫ θ in (0 : ℝ)..Real.pi, |g (Real.cos θ)| * (Real.sin θ) ^ (n - 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (zonalConvFun_bound_const_nonneg hn g) fun f ↦ by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_zonalConvLp hn hg f)]
    refine (ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)).ne
      (eLpNorm_zonalConvFun_le hn Fact.out hg (Lp.memLp f))).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zonalConvFun_bound_const_nonneg hn g)]

/-- Action of `zonalConvLp` on a degree-`j` spherical harmonic via the Funk–Hecke formula. -/
theorem zonalConvLp_toLp_of_mem {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) {Y : C(𝕊 n, ℝ)}
    (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) j) :
    zonalConvLp n p (by omega) g hg (ContinuousMap.toLp p (σₛ n) ℝ Y) =
      (sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
          g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) •
        ContinuousMap.toLp p (σₛ n) ℝ Y := by
  set μ_j : ℝ := sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
    g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)
  have hpt : zonalConvFun n g (ContinuousMap.toLp p (σₛ n) ℝ Y) =ᵐ[σₛ n] μ_j • (Y : (𝕊 n) → ℝ) :=
    ae_of_all _ fun x ↦ by
      dsimp only [zonalConvFun, Pi.smul_apply, smul_eq_mul]
      have hcongr : ∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * (ContinuousMap.toLp p (σₛ n) ℝ Y) y
            ∂(σₛ n) = ∫ y : 𝕊 n, g ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ * Y y ∂(σₛ n) :=
        integral_congr_ae ((ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) Y).mono
          fun y hy ↦ by dsimp only; rw [hy])
      rw [hcongr]; exact integral_toSphere_funkHecke hn x hg ⟨Y, hY⟩
  exact Lp.ext ((coeFn_zonalConvLp (by omega) hg _).trans <| hpt.trans
    ((Lp.coeFn_smul μ_j _).trans
      ((ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) Y).const_smul μ_j)).symm)

/-- Degree-`j` spherical harmonic projection $Y_j$ on $L^p(\mathbb{S}^{n-1}, \sigma)$
($1 \le p \le \infty$, `3 ≤ n`). -/
def zonalProjectionLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (j : ℕ) :
    Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) :=
  ((Real.Gamma (((n : ℝ) - 2) / 2) * ((j : ℝ) + ((n : ℝ) - 2) / 2)) /
      (2 * Real.pi ^ ((n : ℝ) / 2))) •
    zonalConvLp n p (by omega)
      (fun t ↦ (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval t)
      (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).continuous.continuousOn

/-- Definitional unfolding of `MvPolynomial.zonalProjectionLp`. -/
theorem zonalProjectionLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (j : ℕ) :
    zonalProjectionLp n p hn j =
      ((Real.Gamma (((n : ℝ) - 2) / 2) * ((j : ℝ) + ((n : ℝ) - 2) / 2)) /
          (2 * Real.pi ^ ((n : ℝ) / 2))) •
        zonalConvLp n p (by omega)
          (fun t ↦ (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval t)
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).continuous.continuousOn := rfl

private lemma zonalProjection_const_mul_gegenbauer {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (x y : 𝕊 n) :
    ((Real.Gamma (((n : ℝ) - 2) / 2) * ((j : ℝ) + ((n : ℝ) - 2) / 2)) /
        (2 * Real.pi ^ ((n : ℝ) / 2))) *
      (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ =
      (sphereSurfaceArea n)⁻¹ * (zonalHarmonic j x : C(𝕊 n, ℝ)) y := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  have hG_n : Real.Gamma ((n : ℝ) / 2) = lam * Real.Gamma lam := by
    simpa [show lam + 1 = (n : ℝ) / 2 by dsimp only [lam]; ring] using Real.Gamma_add_one hlam.ne'
  rw [zonalHarmonic_fin_apply hn j x y, sphereSurfaceArea_def, hG_n,
    show 2 * (j : ℝ) + (n : ℝ) - 2 = 2 * ((j : ℝ) + lam) by dsimp only [lam]; ring,
    show (n : ℝ) - 2 = 2 * lam by dsimp only [lam]; ring]
  have hpi : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hGlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  field_simp [hpi, hGlam, hlam.ne']

/-- Pointwise a.e. formula for `zonalProjectionLp` in terms of `zonalHarmonic`. -/
theorem coeFn_zonalProjectionLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (j : ℕ)
    (f : Lp ℝ p (σₛ n)) :
    (zonalProjectionLp n p hn j f : (𝕊 n) → ℝ) =ᵐ[σₛ n]
      fun x ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y ∂uniformSphereMeasure (𝔼 n) := by
  rw [zonalProjectionLp_def]
  refine (Lp.coeFn_smul _ _).trans <| ((coeFn_zonalConvLp (by omega) _ f).const_smul _).trans <|
    ae_of_all _ fun x ↦ ?_
  dsimp only [Pi.smul_apply, smul_eq_mul, zonalConvFun]
  rw [← integral_const_mul,
    show (fun y : 𝕊 n ↦ Real.Gamma (((n : ℝ) - 2) / 2) * ((j : ℝ) + ((n : ℝ) - 2) / 2) /
        (2 * Real.pi ^ ((n : ℝ) / 2)) *
        ((Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval ⟪(x : 𝔼 n), (y : 𝔼 n)⟫ *
          f y)) = fun y ↦ (sphereSurfaceArea n)⁻¹ * ((zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y) from
      funext fun y ↦ by rw [← mul_assoc, zonalProjection_const_mul_gegenbauer hn j x y, mul_assoc],
    integral_const_mul, integral_toSphere_eq_smul_uniformSphere (by omega),
    ← mul_assoc, inv_mul_cancel₀ (sphereSurfaceArea_pos (by omega)).ne', one_mul]

/-- The image of any `f ∈ L^p(S^{n-1})` under `zonalProjectionLp` is a degree-`j` spherical
harmonic embedded via `ContinuousMap.toLp`. -/
theorem zonalProjectionLp_mem_map_sphericalHarmonicSubmodule {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (j : ℕ) (f : Lp ℝ p (σₛ n)) :
    ∃ Y ∈ sphericalHarmonicSubmodule (Fin n) j,
      ContinuousMap.toLp p (σₛ n) ℝ Y = zonalProjectionLp n p hn j f := by
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin n) j)
  let Yb (i) : C(𝕊 n, ℝ) := (sphericalHarmonicEquivLp j).symm (b i)
  let Y : C(𝕊 n, ℝ) := ∑ i, (∫ y : 𝕊 n, Yb i y * f y ∂uniformSphereMeasure (𝔼 n)) • Yb i
  have hY_mem : Y ∈ sphericalHarmonicSubmodule (Fin n) j :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ ((sphericalHarmonicEquivLp j).symm (b i)).property
  have hf_unif := integrable_uniformSphere_of_toSphere (by omega) (integrable_toSphere_of_lp f)
  have hpt : (Y : (𝕊 n) → ℝ) =ᵐ[σₛ n]
      fun x ↦ ∫ y : 𝕊 n, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y ∂uniformSphereMeasure (𝔼 n) :=
    ae_of_all _ fun x ↦ by
      have hZ (y : 𝕊 n) : (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y =
          ∑ i, (Yb i x * (Yb i y * f y)) := by
        rw [zonalHarmonic_apply_eq_sum_orthonormalBasis j b x y, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [Yb]; ring
      simp_rw [hZ]
      rw [integral_finsetSum _ fun i _ ↦
        (integrable_continuous_mul_integrable (Yb i).continuous hf_unif).const_mul (Yb i x)]
      simp only [Y, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, mul_comm]
  exact ⟨Y, hY_mem, Lp.ext ((ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) Y).trans <|
    hpt.trans (coeFn_zonalProjectionLp hn j f).symm)⟩

/-- `zonalProjectionLp n p hn j` reproduces degree-`j` spherical harmonics and annihilates
degree-`k` harmonics for `k ≠ j`. -/
theorem zonalProjectionLp_toLp_of_mem {n j k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {Y : C(𝕊 n, ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin n) k) :
    zonalProjectionLp n p hn j (ContinuousMap.toLp p (σₛ n) ℝ Y) =
      if j = k then ContinuousMap.toLp p (σₛ n) ℝ Y else 0 := by
  have hpt (x : 𝕊 n) :
      ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * (ContinuousMap.toLp p (σₛ n) ℝ Y) y
          ∂uniformSphereMeasure (𝔼 n) = if j = k then Y x else 0 := by
    have hcongr : ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * (ContinuousMap.toLp p (σₛ n) ℝ Y) y
          ∂uniformSphereMeasure (𝔼 n) =
        ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * Y y ∂uniformSphereMeasure (𝔼 n) :=
      integral_congr_ae ((ae_uniformSphere_of_ae_toSphere (by omega)
        (ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) Y)).mono fun y hy ↦ by
          dsimp only; rw [hy])
    rw [hcongr]; split_ifs with hjk
    · subst hjk; exact integral_zonalHarmonic_mul j x ⟨Y, hY⟩
    · rcases mem_sphericalHarmonicSubmodule_iff.mp
        (zonalHarmonic j x).property with ⟨p₁, hp₁, hp₁eq⟩
      rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p₂, hp₂, hp₂eq⟩
      rw [← hp₁eq, ← hp₂eq]
      exact integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp₁ hp₂ hjk
  refine Lp.ext ((coeFn_zonalProjectionLp hn j _).trans ?_)
  split_ifs with hjk
  · have h1 : (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y *
        (ContinuousMap.toLp p (σₛ n) ℝ Y) y ∂uniformSphereMeasure (𝔼 n)) =ᵐ[σₛ n] Y :=
      ae_of_all _ fun x ↦ by simpa [hjk] using hpt x
    exact h1.trans (ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) Y).symm
  · have h0 : (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y *
        (ContinuousMap.toLp p (σₛ n) ℝ Y) y ∂uniformSphereMeasure (𝔼 n)) =ᵐ[σₛ n] 0 :=
      ae_of_all _ fun x ↦ by simpa [hjk] using hpt x
    exact h0.trans (Lp.coeFn_zero ℝ p (σₛ n)).symm

/-- **Projection orthogonality and idempotence**:
`Y_j (Y_k f) = if j = k then Y_j f else 0` for all `f ∈ L^p(S^{n-1})`. -/
theorem zonalProjectionLp_zonalProjectionLp {n j k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (zonalProjectionLp n p hn k f) =
      if j = k then zonalProjectionLp n p hn j f else 0 := by
  obtain ⟨Y, hY, hYeq⟩ := zonalProjectionLp_mem_map_sphericalHarmonicSubmodule hn k f
  rw [← hYeq, zonalProjectionLp_toLp_of_mem hn hY]
  split_ifs with hjk
  · subst hjk; exact hYeq
  · rfl

/-- **Spectral diagonalization of zonal convolutions**:
`Y_j (zonalConvLp ... g f) = (ω_{n-2} ∫_0^π g(cos θ) P_j^n(cos θ) (sin θ)^{n-2} dθ) • Y_j f`. -/
theorem zonalProjectionLp_zonalConvLp {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) (f : Lp ℝ p (σₛ n)) :
    zonalProjectionLp n p hn j (zonalConvLp n p (by omega) g hg f) =
      (sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
          g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)) •
        zonalProjectionLp n p hn j f := by
  set μ_j : ℝ := sphereSurfaceArea (n - 1) * ∫ θ in (0 : ℝ)..Real.pi,
    g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2)
  have hf_int : Integrable f (σₛ n) := integrable_toSphere_of_lp f
  have hpt : (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y *
        (zonalConvLp n p (by omega) g hg f) y ∂uniformSphereMeasure (𝔼 n)) =ᵐ[σₛ n]
      μ_j • (fun x : 𝕊 n ↦ ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y
        ∂uniformSphereMeasure (𝔼 n)) := ae_of_all _ fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have hcongr : ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * (zonalConvLp n p (by omega) g hg f) y
          ∂uniformSphereMeasure (𝔼 n) =
        ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * zonalConvFun n g f y
          ∂uniformSphereMeasure (𝔼 n) :=
      integral_congr_ae ((ae_uniformSphere_of_ae_toSphere (by omega)
        (coeFn_zonalConvLp (by omega) hg f)).mono fun y hy ↦ by dsimp only; rw [hy])
    have hjoint : Integrable (Function.uncurry fun y z : 𝕊 n ↦
        (zonalHarmonic j x : C(𝕊 n, ℝ)) y * (g ⟪(y : 𝔼 n), (z : 𝔼 n)⟫ * f z))
        ((uniformSphereMeasure (𝔼 n)).prod (σₛ n)) :=
      (integrable_prod_continuous_mul_snd
        (K := fun q : (𝕊 n) × (𝕊 n) ↦
          (zonalHarmonic j x : C(𝕊 n, ℝ)) q.1 * g ⟪(q.1 : 𝔼 n), (q.2 : 𝔼 n)⟫)
        (((zonalHarmonic j x : C(𝕊 n, ℝ)).continuous.comp continuous_fst).mul
          (hg.comp_continuous (by fun_prop) fun q : (𝕊 n) × (𝕊 n) ↦
            inner_mem_Icc_sphere q.1 q.2)) hf_int).congr
        (ae_of_all _ fun q ↦ by dsimp only [Function.uncurry]; ring)
    have hswap : ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * zonalConvFun n g f y
          ∂uniformSphereMeasure (𝔼 n) =
        ∫ z, (∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * (g ⟪(y : 𝔼 n), (z : 𝔼 n)⟫ * f z)
          ∂uniformSphereMeasure (𝔼 n)) ∂(σₛ n) := by
      dsimp only [zonalConvFun]; simp_rw [← integral_const_mul]; exact integral_integral_swap hjoint
    rw [hcongr, hswap]
    have hpos := (sphereSurfaceArea_pos (n := n) (by omega)).ne'
    have hinner (z : 𝕊 n) :
        ∫ y, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * (g ⟪(y : 𝔼 n), (z : 𝔼 n)⟫ * f z)
            ∂uniformSphereMeasure (𝔼 n) =
          (sphereSurfaceArea n)⁻¹ * (μ_j * ((zonalHarmonic j x : C(𝕊 n, ℝ)) z * f z)) := by
      rw [show (fun y : 𝕊 n ↦
            (zonalHarmonic j x : C(𝕊 n, ℝ)) y * (g ⟪(y : 𝔼 n), (z : 𝔼 n)⟫ * f z)) =
            fun y : 𝕊 n ↦ (g ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ * (zonalHarmonic j x : C(𝕊 n, ℝ)) y) * f z
          from funext fun y ↦ by rw [real_inner_comm (y : 𝔼 n) (z : 𝔼 n)]; ring, integral_mul_const]
      have hfh := integral_toSphere_funkHecke hn z hg (zonalHarmonic j x)
      rw [integral_toSphere_eq_smul_uniformSphere (by omega)] at hfh
      rw [mul_left_cancel₀ hpos (show sphereSurfaceArea n *
            ∫ y, g ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ * (zonalHarmonic j x : C(𝕊 n, ℝ)) y
              ∂uniformSphereMeasure (𝔼 n) =
            sphereSurfaceArea n *
              ((sphereSurfaceArea n)⁻¹ * (μ_j * (zonalHarmonic j x : C(𝕊 n, ℝ)) z)) by
          rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]; exact hfh)]; ring
    simp_rw [hinner]
    rw [integral_const_mul, integral_const_mul, integral_toSphere_eq_smul_uniformSphere (by omega)]
    field_simp [hpos]
  exact Lp.ext ((coeFn_zonalProjectionLp hn j _).trans <| hpt.trans
    ((Lp.coeFn_smul μ_j _).trans ((coeFn_zonalProjectionLp hn j f).const_smul μ_j)).symm)

private lemma ae_eq_zero_of_forall_integral_continuous_mul_eq_zero {α : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ)
    (h0 : ∀ g : C(α, ℝ), ∫ x, g x * f x ∂μ = 0) : f =ᵐ[μ] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let g (k : ℕ) : C(α, ℝ) :=
    ⟨fun x ↦ max 0 (1 - ((k : ℝ) + 1) * Metric.infDist x s),
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt s)))⟩
  have hbd (k : ℕ) : ∀ᵐ x ∂μ, ‖g k x * f x‖ ≤ ‖f x‖ := ae_of_all _ fun x ↦ by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) <| max_le zero_le_one (by
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        (Metric.infDist_nonneg (x := x) (s := s)); linarith)
  have htend : ∀ᵐ x ∂μ, Filter.Tendsto (fun k : ℕ ↦ g k x * f x) Filter.atTop
      (𝓝 (s.indicator f x)) := ae_of_all _ fun x ↦ by
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, show (fun k : ℕ ↦ g k x * f x) = fun _ ↦ f x from
        funext fun k ↦ by simp [g, Metric.infDist_zero_of_mem hxs]]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem hxs]
      have hdpos : 0 < Metric.infDist x s := (hs.notMem_iff_infDist_pos hne).mp hxs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / Metric.infDist x s))] with k hk
      have := (div_le_iff₀ hdpos).mp ((Nat.le_ceil _).trans (by exact_mod_cast hk : _ ≤ (k : ℝ)))
      change 0 = max 0 (1 - ((k : ℝ) + 1) * Metric.infDist x s) * f x
      rw [max_eq_left (by nlinarith : 1 - ((k : ℝ) + 1) * Metric.infDist x s ≤ 0), zero_mul]
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun k ↦ (g k).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) hf.norm hbd htend
  have hlim0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 (∫ x, s.indicator f x ∂μ)) := by
    convert hlim using 1; ext k; exact (h0 (g k)).symm
  rw [← integral_indicator hs.measurableSet]
  exact tendsto_nhds_unique hlim0 tendsto_const_nhds

/-- **$L^p$ completeness of spherical harmonic projections** ($1 \le p \le \infty$, `3 ≤ n`):
if `Y_j f = 0` for every `j : ℕ`, then `f = 0` in $L^p(\mathbb{S}^{n-1}, \sigma)$. -/
theorem eq_zero_of_forall_zonalProjectionLp_eq_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {f : Lp ℝ p (σₛ n)} (hf : ∀ j : ℕ, zonalProjectionLp n p hn j f = 0) : f = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hf_int : Integrable f (σₛ n) := integrable_toSphere_of_lp f
  have hf_unif : Integrable f (uniformSphereMeasure (𝔼 n)) :=
    integrable_uniformSphere_of_toSphere (by omega) hf_int
  have hY_zero : ∀ j : ℕ, ∀ Y ∈ sphericalHarmonicSubmodule (Fin n) j,
      ∫ y : 𝕊 n, Y y * f y ∂(σₛ n) = 0 := fun j Y hY ↦ by
    have h0 : ∫ x : 𝕊 n, Y x *
        (∫ y : 𝕊 n, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y ∂uniformSphereMeasure (𝔼 n))
        ∂uniformSphereMeasure (𝔼 n) = 0 := by
      have hproj_ae : (fun x : 𝕊 n ↦ ∫ y : 𝕊 n, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y
          ∂uniformSphereMeasure (𝔼 n)) =ᵐ[uniformSphereMeasure (𝔼 n)] 0 :=
        ae_uniformSphere_of_ae_toSphere (by omega)
          ((coeFn_zonalProjectionLp hn j f).symm.trans (by rw [hf j]; exact Lp.coeFn_zero ℝ p _))
      have hc : (fun x : 𝕊 n ↦ Y x * ∫ y : 𝕊 n, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y
          ∂uniformSphereMeasure (𝔼 n)) =ᵐ[uniformSphereMeasure (𝔼 n)] fun _ ↦ (0 : ℝ) :=
        hproj_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hc, integral_zero]
    have hZ_cont : Continuous (fun q : (𝕊 n) × (𝕊 n) ↦ (zonalHarmonic j q.1 : C(𝕊 n, ℝ)) q.2) := by
      rw [show (fun q : (𝕊 n) × (𝕊 n) ↦ (zonalHarmonic j q.1 : C(𝕊 n, ℝ)) q.2) = fun q ↦
          ((2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval ⟪(q.1 : 𝔼 n), (q.2 : 𝔼 n)⟫
        from funext fun q ↦ zonalHarmonic_fin_apply hn j q.1 q.2]; fun_prop
    have hjoint : Integrable (Function.uncurry fun x y : 𝕊 n ↦
        Y x * ((zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y))
        ((uniformSphereMeasure (𝔼 n)).prod (uniformSphereMeasure (𝔼 n))) :=
      (integrable_prod_continuous_mul_snd
        (K := fun q : (𝕊 n) × (𝕊 n) ↦ Y q.1 * (zonalHarmonic j q.1 : C(𝕊 n, ℝ)) q.2)
        ((Y.continuous.comp continuous_fst).mul hZ_cont) hf_unif).congr
        (ae_of_all _ fun q ↦ by dsimp only [Function.uncurry]; ring)
    have hswap : ∫ x : 𝕊 n, Y x *
          (∫ y : 𝕊 n, (zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y ∂uniformSphereMeasure (𝔼 n))
          ∂uniformSphereMeasure (𝔼 n) =
        ∫ y : 𝕊 n, (∫ x : 𝕊 n, Y x * ((zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y)
          ∂uniformSphereMeasure (𝔼 n)) ∂uniformSphereMeasure (𝔼 n) := by
      simp_rw [← integral_const_mul]; exact integral_integral_swap hjoint
    have hinner (y : 𝕊 n) :
        ∫ x : 𝕊 n, Y x * ((zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y) ∂uniformSphereMeasure (𝔼 n) =
          Y y * f y := by
      rw [show (fun x : 𝕊 n ↦ Y x * ((zonalHarmonic j x : C(𝕊 n, ℝ)) y * f y)) =
          fun x ↦ ((zonalHarmonic j y : C(𝕊 n, ℝ)) x * Y x) * f y from
        funext fun x ↦ by rw [zonalHarmonic_symm j x y]; ring,
        integral_mul_const, integral_zonalHarmonic_mul j y ⟨Y, hY⟩]
    rw [hswap] at h0; simp_rw [hinner] at h0
    rw [integral_toSphere_eq_smul_uniformSphere (by omega), h0, mul_zero]
  have hall_cont : ∀ g : C(𝕊 n, ℝ), ∫ y : 𝕊 n, g y * f y ∂(σₛ n) = 0 := fun g ↦ by
    let S : Submodule ℝ C(𝕊 n, ℝ) :=
      { carrier := {h | ∫ y : 𝕊 n, h y * f y ∂(σₛ n) = 0}
        zero_mem' := by change ∫ y : 𝕊 n, (0 : ℝ) * f y ∂(σₛ n) = 0; simp
        add_mem' := fun {h₁ h₂} hh₁ hh₂ ↦ by
          change ∫ y : 𝕊 n, (h₁ y + h₂ y) * f y ∂(σₛ n) = 0; simp_rw [add_mul]
          rw [integral_add (integrable_continuous_mul_integrable h₁.continuous hf_int)
            (integrable_continuous_mul_integrable h₂.continuous hf_int), hh₁, hh₂, add_zero]
        smul_mem' := fun c {h} hh ↦ by
          change ∫ y : 𝕊 n, (c * h y) * f y ∂(σₛ n) = 0
          simp_rw [mul_assoc]; rw [integral_const_mul, hh, mul_zero] }
    have hg_cl : g ∈ closure
        ((⨆ j : ℕ, sphericalHarmonicSubmodule (Fin n) j : Submodule ℝ C(𝕊 n, ℝ)) : Set _) := by
      rw [← Submodule.topologicalClosure_coe, topologicalClosure_iSup_sphericalHarmonicSubmodule]
      trivial
    set L : ℝ := ∫ y : 𝕊 n, ‖f y‖ ∂(σₛ n)
    have hL0 : 0 ≤ L := integral_nonneg fun _ ↦ norm_nonneg _
    suffices hε : ∀ ε > 0, |∫ y : 𝕊 n, g y * f y ∂(σₛ n)| ≤ ε by
      by_contra hne
      have hpos : 0 < |∫ y : 𝕊 n, g y * f y ∂(σₛ n)| := abs_pos.mpr hne
      linarith [hε (|∫ y : 𝕊 n, g y * f y ∂(σₛ n)| / 2) (by positivity)]
    intro ε hε
    obtain ⟨h, hh, hgh⟩ := Metric.mem_closure_iff.mp hg_cl (ε / (L + 1)) (by positivity)
    rw [← sub_zero (∫ y : 𝕊 n, g y * f y ∂(σₛ n)), ← show ∫ y : 𝕊 n, h y * f y ∂(σₛ n) = 0 from
        (iSup_le hY_zero : ⨆ j : ℕ, sphericalHarmonicSubmodule (Fin n) j ≤ S) hh,
      ← integral_sub (integrable_continuous_mul_integrable g.continuous hf_int)
        (integrable_continuous_mul_integrable h.continuous hf_int)]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hf_int.norm.const_mul (ε / (L + 1))) (ae_of_all _ fun y ↦ ?_)).trans ?_
    · dsimp only; rw [← sub_mul, abs_mul]
      have h1 : ‖(g - h) y‖ ≤ ‖g - h‖ := ContinuousMap.norm_coe_le_norm (g - h) y
      rw [sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact mul_le_mul_of_nonneg_right (h1.trans hgh.le) (abs_nonneg _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (by linarith : L ≤ L + 1) (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by linarith))
  exact Lp.ext ((ae_eq_zero_of_forall_integral_continuous_mul_eq_zero hf_int hall_cont).trans
    (Lp.coeFn_zero ℝ p (σₛ n)).symm)

/-- Degree-`j` spherical harmonic subspace embedded in $L^p(\mathbb{S}^{n-1}, \sigma)$. -/
def sphericalHarmonicLpSubmoduleP (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) :
    Submodule ℝ (Lp ℝ p (σₛ n)) :=
  (sphericalHarmonicSubmodule (Fin n) j).map (ContinuousMap.toLp p (σₛ n) ℝ).toLinearMap

/-- Definitional unfolding of `MvPolynomial.sphericalHarmonicLpSubmoduleP`. -/
theorem sphericalHarmonicLpSubmoduleP_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) :
    sphericalHarmonicLpSubmoduleP n p j =
      (sphericalHarmonicSubmodule (Fin n) j).map (ContinuousMap.toLp p (σₛ n) ℝ).toLinearMap :=
  rfl

/-- Membership in `sphericalHarmonicLpSubmoduleP n p j`. -/
@[grind =] theorem mem_sphericalHarmonicLpSubmoduleP_iff {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp ℝ p (σₛ n)} :
    f ∈ sphericalHarmonicLpSubmoduleP n p j ↔
      ∃ Y ∈ sphericalHarmonicSubmodule (Fin n) j, ContinuousMap.toLp p (σₛ n) ℝ Y = f := Iff.rfl

/-- The range of `zonalProjectionLp n p hn j` is `sphericalHarmonicLpSubmoduleP n p j`. -/
theorem range_zonalProjectionLp_eq {n j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) :
    LinearMap.range (zonalProjectionLp n p hn j).toLinearMap =
      sphericalHarmonicLpSubmoduleP n p j := by
  ext f; constructor
  · rintro ⟨g, rfl⟩
    exact mem_sphericalHarmonicLpSubmoduleP_iff.mpr
      (zonalProjectionLp_mem_map_sphericalHarmonicSubmodule hn j g)
  · intro hf; rcases mem_sphericalHarmonicLpSubmoduleP_iff.mp hf with ⟨Y, hY, rfl⟩
    exact ⟨ContinuousMap.toLp p (σₛ n) ℝ Y, by
      simpa using zonalProjectionLp_toLp_of_mem hn (j := j) hY⟩

/-- Subspace $\Pi_d^n \subset L^p(\mathbb{S}^{n-1}, \sigma)$ of spherical polynomials of degree
at most `d` ($1 \le p \le \infty$). -/
def spherePolyLpSubmodule (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) :
    Submodule ℝ (Lp ℝ p (σₛ n)) :=
  ⨆ (j : ℕ) (_ : j ≤ d), sphericalHarmonicLpSubmoduleP n p j

/-- Definitional unfolding of `MvPolynomial.spherePolyLpSubmodule`. -/
theorem spherePolyLpSubmodule_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) :
    spherePolyLpSubmodule n p d =
      ⨆ (j : ℕ) (_ : j ≤ d), sphericalHarmonicLpSubmoduleP n p j := rfl

/-- Constant-function subspace of $L^p(\mathbb{S}^{n-1}, \sigma)$, equal to
`sphericalHarmonicLpSubmoduleP n p 0`. -/
def sphereConstLpSubmodule (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (Lp ℝ p (σₛ n)) :=
  sphericalHarmonicLpSubmoduleP n p 0

/-- Definitional unfolding of `MvPolynomial.sphereConstLpSubmodule`. -/
theorem sphereConstLpSubmodule_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sphereConstLpSubmodule n p = sphericalHarmonicLpSubmoduleP n p 0 := rfl

/-- `spherePolyLpSubmodule n p 0` coincides with `sphereConstLpSubmodule n p`. -/
@[simp] theorem spherePolyLpSubmodule_zero (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    spherePolyLpSubmodule n p 0 = sphereConstLpSubmodule n p := by
  rw [spherePolyLpSubmodule_def, sphereConstLpSubmodule_def]
  exact le_antisymm (iSup_le fun j ↦ iSup_le fun hj ↦ by rw [Nat.le_zero.mp hj])
    (le_iSup_of_le 0 (le_iSup_of_le le_rfl le_rfl))

/-- Spectral characterization of $\Pi_d^n$: for `3 ≤ n` and `1 ≤ p ≤ ∞`,
`f ∈ spherePolyLpSubmodule n p d` iff `Y_j f = 0` for all `j > d`. -/
theorem mem_spherePolyLpSubmodule_iff {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {f : Lp ℝ p (σₛ n)} :
    f ∈ spherePolyLpSubmodule n p d ↔ ∀ j : ℕ, d < j → zonalProjectionLp n p hn j f = 0 := by
  constructor
  · intro hf j hj
    exact (iSup_le fun k ↦ iSup_le fun hkd _ hf' ↦ by
      rcases mem_sphericalHarmonicLpSubmoduleP_iff.mp hf' with ⟨Y, hY, rfl⟩
      change zonalProjectionLp n p hn j _ = 0
      rw [zonalProjectionLp_toLp_of_mem hn hY, ite_eq_right (by omega)] :
        spherePolyLpSubmodule n p d ≤ LinearMap.ker (zonalProjectionLp n p hn j).toLinearMap) hf
  · intro hvan
    have hfg : f = ∑ k ∈ Finset.range (d + 1), zonalProjectionLp n p hn k f :=
      sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ by
        rw [map_sub, map_sum, Finset.sum_congr rfl fun k _ ↦ show zonalProjectionLp n p hn j
              (zonalProjectionLp n p hn k f) = if k = j then zonalProjectionLp n p hn j f else 0
            by rw [zonalProjectionLp_zonalProjectionLp]; simp only [eq_comm],
          Finset.sum_ite_eq']
        by_cases hjd : j ≤ d
        · simp [Finset.mem_range, show j < d + 1 by omega]
        · simp [Finset.mem_range, show ¬(j < d + 1) by omega, hvan j (by omega)]
    rw [hfg]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.mem_iSup_of_mem k
      (Submodule.mem_iSup_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ?_)
    rw [← range_zonalProjectionLp_eq hn]; exact ⟨f, rfl⟩

/-- Zonal convolution with a profile agreeing on `[-1, 1]` with a polynomial of degree `≤ d`
maps every `f ∈ L^p(S^{n-1})` into $\Pi_d^n$. -/
theorem zonalConvLp_mem_spherePolyLpSubmodule {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    {P : Polynomial ℝ} (hPdeg : P.natDegree ≤ d)
    (hPg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g t = P.eval t) (f : Lp ℝ p (σₛ n)) :
    zonalConvLp n p (by omega) g hg f ∈ spherePolyLpSubmodule n p d := by
  rw [mem_spherePolyLpSubmodule_iff hn]; intro j hj; rw [zonalProjectionLp_zonalConvLp hn hg f]
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  have h2lam : 2 * lam = ((n - 2 : ℕ) : ℝ) := by
    dsimp only [lam]; rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  obtain ⟨c, hc⟩ := exists_gegenbauer_expansion hlam d P hPdeg
  have hint0 : ∫ θ in (0 : ℝ)..Real.pi,
      g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) =
      0 := by
    have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        g (Real.cos θ) * (sphericalLegendrePoly n j).eval (Real.cos θ) * (Real.sin θ) ^ (n - 2) =
        ((Polynomial.gegenbauerPoly ℝ lam j).eval 1)⁻¹ * ∑ k ∈ Finset.range (d + 1),
          c k * ((Real.sin θ) ^ (2 * lam) *
            (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
            (Polynomial.gegenbauerPoly ℝ lam j).eval (Real.cos θ)) := fun θ _ ↦ by
      rw [hPg _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, hc, Polynomial.eval_finsetSum,
        eval_sphericalLegendrePoly_eq_div, h2lam, Real.rpow_natCast, div_eq_inv_mul,
        Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun k _ ↦ by
        simpa only [h2lam, Real.rpow_natCast] using (by fun_prop : Continuous fun θ : ℝ ↦
          c k * ((Real.sin θ) ^ (n - 2) * (Polynomial.gegenbauerPoly ℝ lam k).eval (Real.cos θ) *
            (Polynomial.gegenbauerPoly ℝ lam j).eval (Real.cos θ))).intervalIntegrable 0 Real.pi,
      Finset.sum_eq_zero fun k hk ↦ by
        rw [intervalIntegral.integral_const_mul,
          Polynomial.integral_sin_rpow_mul_gegenbauerPoly_cos_mul_eq_zero hlam
            (by have := Finset.mem_range.mp hk; omega), mul_zero], mul_zero]
  rw [hint0, mul_zero, zero_smul]

/-- Degree-`1` spherical harmonic witness `x ↦ x 0` on $\mathbb{S}^{n-1}$ (`1 ≤ n`). -/
def firstCoordHarmonic (n : ℕ) (hn : 1 ≤ n) : C(𝕊 n, ℝ) :=
  sphereEval (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) ℝ)

/-- Definitional unfolding of `MvPolynomial.firstCoordHarmonic`. -/
theorem firstCoordHarmonic_def (n : ℕ) (hn : 1 ≤ n) :
    firstCoordHarmonic n hn =
      sphereEval (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) ℝ) := rfl

/-- Pointwise evaluation of `firstCoordHarmonic`. -/
@[simp, grind =] theorem firstCoordHarmonic_apply (n : ℕ) (hn : 1 ≤ n) (x : 𝕊 n) :
    firstCoordHarmonic n hn x = (x : 𝔼 n) ⟨0, by omega⟩ := by
  simp [firstCoordHarmonic_def, sphereEval_apply]

/-- `firstCoordHarmonic n hn` belongs to `sphericalHarmonicSubmodule (Fin n) 1`. -/
theorem firstCoordHarmonic_mem_sphericalHarmonicSubmodule {n : ℕ} (hn : 1 ≤ n) :
    firstCoordHarmonic n hn ∈ sphericalHarmonicSubmodule (Fin n) 1 :=
  sphereEval_mem_sphericalHarmonicSubmodule
    (mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ _, laplacian_X _⟩)

/-- `firstCoordHarmonic n hn` is nonzero (evaluates to `1` at `e_0`). -/
theorem firstCoordHarmonic_ne_zero {n : ℕ} (hn : 1 ≤ n) : firstCoordHarmonic n hn ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : C(𝕊 n, ℝ) ↦ f ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩) h
  simp at h1

/-- Non-vacuity witness: `firstCoordHarmonic` gives a nonzero degree-`1` harmonic in $L^p$
that does not lie in `sphereConstLpSubmodule n p`. -/
theorem firstCoordHarmonic_notMem_sphereConstLpSubmodule {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) :
    ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega)) ∉
      sphereConstLpSubmodule n p := by
  intro hmem
  have hproj0 : zonalProjectionLp n p hn 0
      (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega))) = 0 := by
    rw [zonalProjectionLp_toLp_of_mem hn (firstCoordHarmonic_mem_sphericalHarmonicSubmodule _)]
    simp
  rcases mem_sphericalHarmonicLpSubmoduleP_iff.mp hmem with ⟨Y, hY, hYeq⟩
  have hproj0' : zonalProjectionLp n p hn 0
      (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega))) =
      ContinuousMap.toLp p (σₛ n) ℝ Y := by
    rw [← hYeq, zonalProjectionLp_toLp_of_mem hn hY]; simp
  have hY0 : Y = 0 := ContinuousMap.toLp_injective (σₛ n) (by rw [← hproj0', hproj0, map_zero])
  exact firstCoordHarmonic_ne_zero (by omega)
    (ContinuousMap.toLp_injective (σₛ n) (by rw [← hYeq, hY0, map_zero]))

end ZonalOperatorsLp

end MvPolynomial
