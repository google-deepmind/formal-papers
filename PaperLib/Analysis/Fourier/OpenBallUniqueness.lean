module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.RadonTransform.AttenuatedSlice
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Ewald Sphere Differences and Paley–Wiener Open-Ball Fourier Uniqueness

This module establishes the geometry of the scaled Ewald sphere-difference set
$\{\kappa (\widehat{x} - d) \mid \widehat{x}, d \in \mathbb{S}^{d-1}\}$ in $\mathbb{R}^d$ and the
compact-support Paley–Wiener unique continuation principle for Euclidean Fourier integrals vanishing
on an open frequency ball or along Born scattering directions.

In spatial dimension $d \ge 2$, the scaled difference of two unit spheres of radius $1$ covers the
entire closed ball $\overline{B(0, 2\kappa)}$ (and fails to do so in dimension $d = 1$, where
$\mathbb{S}^0 = \{\pm 1\}$ produces only the three points $\{-2\kappa, 0, 2\kappa\}$). For any
bounded domain $\Omega \subseteq \mathbb{R}^d$ and $q \in L^1(\Omega; \mathbb{C})$, restricting the
Fourier integral of $q$ to any affine complex line $z \mapsto \xi_0 + z \xi$ yields an entire
holomorphic function on $\mathbb{C}$. By the one-variable identity principle for analytic functions
and global Bochner $L^1(\mathbb{R}^d)$ Fourier injectivity
(`MeasureTheory.ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero`), vanishing of the
Fourier integral on any nonempty open ball $B(\xi_0, \rho)$ ($\rho > 0$) forces $q = 0$ almost
everywhere on $\Omega$. Combining both results yields uniqueness of the inverse Born scattering
kernel on $L^1(\Omega; \mathbb{C})$ and $L^2(\Omega; \mathbb{C})$ for $d \ge 2$ and wave number
$\kappa > 0$.

## Main declarations

- `EuclideanSpace.image_smul_sphere_sub_sphere_subset_closedBall`,
  `EuclideanSpace.image_smul_sphere_sub_sphere`,
  `EuclideanSpace.ball_subset_image_smul_sphere_sub_sphere`: in dimension $d \ge 2$ and for
  $\kappa \ge 0$, the scaled unit-sphere difference locus equals $\overline{B(0, 2\kappa)}$ and
  contains $B(0, 2\kappa)$.
- `EuclideanSpace.image_smul_sphere_sub_sphere_dim_one_ne_closedBall`: sharpness counterexample in
  dimension $d = 1$ for $\kappa > 0$.
- `MeasureTheory.hasDerivAt_fourierSlice_of_isBounded`,
  `MeasureTheory.differentiable_fourierSlice_of_isBounded`: complex holomorphy and differentiation
  under the integral sign for compactly supported Euclidean Fourier slices.
- `MeasureTheory.fourier_eq_zero_of_fourier_eq_zero_on_ball`,
  `MeasureTheory.ae_eq_zero_on_of_fourier_eq_zero_on_ball`: all-frequency analytic continuation and
  almost-everywhere vanishing from Fourier vanishing on an open ball $B(\xi_0, \rho)$ ($\rho > 0$).
- `MeasureTheory.ae_eq_zero_on_of_bornKernel_eq_zero`,
  `MeasureTheory.eq_zero_of_bornKernel_eq_zero_lp`: injectivity of the Born far-field Fourier kernel
  for $d \ge 2$ and $\kappa > 0$ on $L^1(\Omega; \mathbb{C})$ and $L^2(\Omega; \mathbb{C})$.
- `MeasureTheory.bornKernel_unitBall_const_one_eq`,
  `MeasureTheory.bornKernel_unitBall_const_one_ne_zero`,
  `MeasureTheory.exists_lp_unitBall_two_bornKernel_ne_zero`: forward-scattering evaluation and
  concrete planar $L^2(B(0, 1); \mathbb{C})$ non-vacuity witnesses.

## References

* Nuutti Hyvönen, Lisa Schätzle, *Direct reconstruction for acoustic inverse Born scattering*,
  arXiv:2606.05977 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanSpace

section EwaldSphereDifference

open InnerProductSpace

private lemma exists_unit_orthogonal_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  by_cases h0 : ⟪u, e₀⟫_ℝ = 0
  · exact ⟨e₀, by simp [e₀], h0⟩
  · let w₀ : EuclideanSpace ℝ (Fin d) := ⟪u, e₁⟫_ℝ • e₀ - ⟪u, e₀⟫_ℝ • e₁
    have hw₀_ne : w₀ ≠ 0 := fun hzero ↦ by
      have h1 : w₀ i₁ = 0 := by rw [hzero]; rfl
      have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
      simp [w₀, e₀, e₁, hi.symm, h0] at h1
    refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
    · rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]; ring

private lemma norm_comb_eq_one_of_orth {d : ℕ} {u w : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • u + b • w‖ = 1 := by
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, huw]
  have hsq : ‖a • u + b • w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, huw, hwu, real_inner_self_eq_norm_sq, hu, hw]
    linear_combination hab
  nlinarith [norm_nonneg (a • u + b • w)]

/-- In every dimension $d \in \mathbb{N}$ and for every $\kappa \ge 0$, the scaled difference of two
points on the unit sphere $\mathbb{S}^{d-1} \subseteq \mathbb{R}^d$ lies in the closed ball
$\overline{B(0, 2\kappa)}$. -/
theorem image_smul_sphere_sub_sphere_subset_closedBall {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    {ξ : EuclideanSpace ℝ (Fin d) |
      ∃ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ dir ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ξ = κ • (xhat - dir)} ⊆
    Metric.closedBall 0 (2 * κ) := by
  rintro ξ ⟨xhat, hxhat, dir, hdir, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right] at hxhat hdir
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ]
  have htri : ‖xhat - dir‖ ≤ 2 := by
    calc
      ‖xhat - dir‖ ≤ ‖xhat‖ + ‖dir‖ := norm_sub_le xhat dir
      _ = 2 := by rw [hxhat, hdir]; norm_num
  nlinarith

/-- Ewald sphere-difference identity: for spatial dimension $d \ge 2$ and wave number
$\kappa \ge 0$, the scaled unit-sphere difference locus $\{\kappa (\widehat{x} - d) \mid
\widehat{x}, d \in \mathbb{S}^{d-1}\}$ coincides with the closed ball $\overline{B(0, 2\kappa)}$ in
$\mathbb{R}^d$. -/
theorem image_smul_sphere_sub_sphere {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    {ξ : EuclideanSpace ℝ (Fin d) |
      ∃ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ dir ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ξ = κ • (xhat - dir)} =
    Metric.closedBall 0 (2 * κ) := by
  refine Set.Subset.antisymm (image_smul_sphere_sub_sphere_subset_closedBall hκ) fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp [e₀]
  by_cases hξ0 : ξ = 0
  · exact ⟨e₀, he₀, e₀, he₀, by simp [hξ0]⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hκ_pos : 0 < κ := by linarith
  let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hξ_pos.ne']
  obtain ⟨w, hw_norm, huw⟩ := exists_unit_orthogonal_of_two_le hd u
  let t : ℝ := ‖ξ‖ / (2 * κ)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_le_one : t ≤ 1 := (div_le_one (by positivity)).mpr hξ
  have ht_sq_le : t ^ 2 ≤ 1 := by nlinarith
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have hts : t ^ 2 + s ^ 2 = 1 := by
    have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    linarith
  refine ⟨t • u + s • w, ?_, (-t) • u + s • w, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    exact norm_comb_eq_one_of_orth hu_norm hw_norm huw hts
  · rw [Metric.mem_sphere, dist_zero_right]
    exact norm_comb_eq_one_of_orth hu_norm hw_norm huw (by linear_combination hts)
  · have hsub : (t • u + s • w) - ((-t) • u + s • w) = (2 * t) • u := by
      rw [add_sub_add_right_eq_sub, ← sub_smul]
      congr 1; ring
    rw [hsub, smul_smul]
    dsimp only [t, u]
    rw [smul_smul]
    have hcoeff : κ * (2 * (‖ξ‖ / (2 * κ))) * ‖ξ‖⁻¹ = 1 := by
      field_simp [hκ_pos.ne', hξ_pos.ne']
    rw [hcoeff, one_smul]

/-- For $d \ge 2$ and $\kappa \ge 0$, the open ball $B(0, 2\kappa)$ in $\mathbb{R}^d$ is contained
in the scaled Ewald sphere-difference locus
$\{\kappa (\widehat{x} - d) \mid \widehat{x}, d \in \mathbb{S}^{d-1}\}$. -/
theorem ball_subset_image_smul_sphere_sub_sphere {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (2 * κ) ⊆
      {ξ | ∃ xhat ∈ Metric.sphere 0 1, ∃ dir ∈ Metric.sphere 0 1, ξ = κ • (xhat - dir)} := by
  rw [image_smul_sphere_sub_sphere hd hκ]
  exact Metric.ball_subset_closedBall

/-- Hypothesis-sharpness counterexample in dimension $d = 1$: for every $\kappa > 0$, the scaled
unit-sphere difference set $\{\kappa (\widehat{x} - d) \mid \widehat{x}, d \in \mathbb{S}^0\}$ in
$\mathbb{R}^1$ does not equal $\overline{B(0, 2\kappa)}$ (for instance, the interior point $\kappa
e_0$ is omitted because $\mathbb{S}^0 = \{\pm e_0\}$ generates only $\{0, \pm 2\kappa e_0\}$). -/
theorem image_smul_sphere_sub_sphere_dim_one_ne_closedBall {κ : ℝ} (hκ : 0 < κ) :
    {ξ : EuclideanSpace ℝ (Fin 1) |
      ∃ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ∃ dir ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ξ = κ • (xhat - dir)} ≠
    Metric.closedBall 0 (2 * κ) := by
  intro heq
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 κ
  have hmem_ball : ξ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * κ) := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hnorm : Real.sqrt (∑ i : Fin 1, ‖ξ₀ i‖ ^ 2) = κ := by
      simp [ξ₀, sq_abs, Real.sqrt_sq hκ.le]
    linarith
  rw [← heq] at hmem_ball
  rcases hmem_ball with ⟨xhat, hxhat, dir, hdir, hξ₀⟩
  have hnorm_one : ∀ v : EuclideanSpace ℝ (Fin 1),
      v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → v 0 = 1 ∨ v 0 = -1 := fun v hv ↦ by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hv
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hv
    have hsq : (v 0) ^ 2 = 1 := by
      have h1 := congr_arg (· ^ 2) hv
      rw [Real.sq_sqrt (sq_nonneg _)] at h1
      simpa using h1
    exact sq_eq_one_iff.mp hsq
  have hx0 := hnorm_one xhat hxhat
  have hd0 := hnorm_one dir hdir
  have heval : ξ₀ 0 = κ * (xhat 0 - dir 0) := by
    simpa [ξ₀] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hξ₀
  have hξ₀_apply : ξ₀ 0 = κ := by simp [ξ₀]
  rw [hξ₀_apply] at heval
  have hdiff : xhat 0 - dir 0 = 1 := by
    apply mul_left_cancel₀ hκ.ne'
    linarith
  rcases hx0 with hx | hx <;> rcases hd0 with hd | hd <;> linarith

end EwaldSphereDifference

end EuclideanSpace

namespace MeasureTheory

section PaleyWienerOpenBall

open Filter InnerProductSpace
open scoped Topology ENNReal

private lemma ae_restrict_norm_le_of_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ y ∂(volume.restrict Ω), ‖y‖ ≤ R := by
  obtain ⟨R, hR_pos, hΩ_sub⟩ := hΩ_bdd.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨R, hR_pos.le, ?_⟩
  have hcompl_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hempty : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ∩ Ω = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx hΩ ↦ hx (hΩ_sub hΩ)
  have hnull : (volume.restrict Ω) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0 := by
    rw [Measure.restrict_apply hcompl_meas, hempty, measure_empty]
  have hae : ∀ᵐ y ∂(volume.restrict Ω), y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    ae_iff.mpr hnull
  filter_upwards [hae] with y hy
  simpa [Metric.mem_closedBall, dist_zero_right] using hy

private lemma norm_exp_fourierSlice_le {d : ℕ} {R : ℝ}
    (ξ₀ ξ y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ ≤ R) {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) :
    ‖Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ)))‖ ≤
      Real.exp ((‖z₀‖ + 1) * (‖ξ‖ * R)) := by
  have hsplit : -Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ)) =
      ((-⟪ξ₀, y⟫_ℝ : ℝ) * Complex.I) + (-Complex.I * z * (⟪ξ, y⟫_ℝ : ℂ)) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    calc
      ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + 1 := by linarith
  have hinner_le : |⟪ξ, y⟫_ℝ| ≤ ‖ξ‖ * R :=
    (abs_real_inner_le_norm ξ y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg ξ))
  exact mul_le_mul hz_le hinner_le (abs_nonneg _) (by positivity)

/-- For a bounded set $\Omega \subseteq \mathbb{R}^d$, $q \in L^1(\Omega; \mathbb{C})$, and
$\xi_0, \xi \in \mathbb{R}^d$, the complex Fourier slice
$z \mapsto \int_\Omega q(y)\,e^{-i(\langle \xi_0, y \rangle + z \langle \xi, y \rangle)}\,dy$ has
complex derivative $\int_\Omega q(y)\,(-i \langle \xi, y \rangle)
e^{-i(\langle \xi_0, y \rangle + z_0 \langle \xi, y \rangle)}\,dy$ at every $z_0 \in \mathbb{C}$. -/
theorem hasDerivAt_fourierSlice_of_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    {q : EuclideanSpace ℝ (Fin d) → ℂ} (hq : IntegrableOn q Ω volume)
    (ξ₀ ξ : EuclideanSpace ℝ (Fin d)) (z₀ : ℂ) :
    HasDerivAt
      (fun z : ℂ ↦
        ∫ y in Ω, q y * Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ))))
      (∫ y in Ω, q y * ((-Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) *
        Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z₀ * (⟪ξ, y⟫_ℝ : ℂ)))))
      z₀ := by
  obtain ⟨R, hR, hae_norm⟩ := ae_restrict_norm_le_of_isBounded hΩ_bdd
  let μ := volume.restrict Ω
  let F : ℂ → EuclideanSpace ℝ (Fin d) → ℂ := fun z y ↦
    q y * Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ)))
  let F' : ℂ → EuclideanSpace ℝ (Fin d) → ℂ := fun z y ↦
    q y * ((-Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) *
      Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ))))
  let M : ℝ := Real.exp ((‖z₀‖ + 1) * (‖ξ‖ * R))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ((‖ξ‖ * R) * M) * ‖q y‖
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦ by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ)))) := by fun_prop
    exact hq.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ := by
    refine (hq.norm.const_mul M).mono' (hF_meas z₀) ?_
    filter_upwards [hae_norm] with y hy
    dsimp only [F]
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (norm_exp_fourierSlice_le ξ₀ ξ y hy (Metric.mem_ball_self zero_lt_one)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        (-Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) *
          Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z₀ * (⟪ξ, y⟫_ℝ : ℂ)))) := by fun_prop
    exact hq.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z y‖ ≤ bound y := by
    filter_upwards [hae_norm] with y hy z hz
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hinner : |⟪ξ, y⟫_ℝ| ≤ ‖ξ‖ * R :=
      (abs_real_inner_le_norm ξ y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg ξ))
    have hexp := norm_exp_fourierSlice_le ξ₀ ξ y hy hz
    have hprod : |⟪ξ, y⟫_ℝ| *
        ‖Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ)))‖ ≤
        (‖ξ‖ * R) * M :=
      mul_le_mul hinner hexp (norm_nonneg _) (by positivity)
    calc
      ‖q y‖ * (|⟪ξ, y⟫_ℝ| *
          ‖Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ)))‖)
        ≤ ‖q y‖ * ((‖ξ‖ * R) * M) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = (‖ξ‖ * R * M) * ‖q y‖ := by ring
  have hbound_int : Integrable bound μ := hq.norm.const_mul ((‖ξ‖ * R) * M)
  have h_diff : ∀ᵐ y ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · y) (F' z y) z := by
    refine Filter.Eventually.of_forall fun y z _ ↦ ?_
    dsimp only [F, F']
    have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + w * (⟪ξ, y⟫_ℝ : ℂ)))
        (-Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (⟪ξ₀, y⟫_ℝ : ℂ) + w * (⟪ξ, y⟫_ℝ : ℂ))
          (⟪ξ, y⟫_ℝ : ℂ) z := by
        simpa using ((hasDerivAt_id z).mul_const (⟪ξ, y⟫_ℝ : ℂ)).const_add (⟪ξ₀, y⟫_ℝ : ℂ)
      simpa using h1.const_mul (-Complex.I)
    have hexp : HasDerivAt
        (fun w : ℂ ↦ Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + w * (⟪ξ, y⟫_ℝ : ℂ))))
        (Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ))) *
          (-Complex.I * (⟪ξ, y⟫_ℝ : ℂ))) z := hlin.cexp
    convert hexp.const_mul (q y) using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2

/-- Paley–Wiener entire slice analyticity: for any bounded set $\Omega \subseteq \mathbb{R}^d$,
$q \in L^1(\Omega; \mathbb{C})$, and $\xi_0, \xi \in \mathbb{R}^d$, the affine complex Fourier slice
$z \mapsto \int_\Omega q(y)\,e^{-i(\langle \xi_0, y \rangle + z \langle \xi, y \rangle)}\,dy$ is
holomorphic on the entire complex plane $\mathbb{C}$. -/
theorem differentiable_fourierSlice_of_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    {q : EuclideanSpace ℝ (Fin d) → ℂ} (hq : IntegrableOn q Ω volume)
    (ξ₀ ξ : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℂ (fun z : ℂ ↦
      ∫ y in Ω, q y * Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪ξ, y⟫_ℝ : ℂ)))) :=
  fun z₀ ↦ (hasDerivAt_fourierSlice_of_isBounded hΩ_bdd hq ξ₀ ξ z₀).differentiableAt

/-- If $\Omega \subseteq \mathbb{R}^d$ is bounded, $q \in L^1(\Omega; \mathbb{C})$, and the Fourier
integral $\int_\Omega q(y)\,e^{-i \langle \xi, y \rangle}\,dy$ vanishes for every $\xi$ in an open
ball $B(\xi_0, \rho)$ of positive radius $\rho > 0$, then it vanishes at every frequency
$\zeta \in \mathbb{R}^d$. -/
theorem fourier_eq_zero_of_fourier_eq_zero_on_ball {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    {q : EuclideanSpace ℝ (Fin d) → ℂ} (hq : IntegrableOn q Ω volume)
    {ξ₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ ξ ∈ Metric.ball ξ₀ ρ,
      ∫ y in Ω, q y * Complex.exp (-Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) = 0)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ∫ y in Ω, q y * Complex.exp (-Complex.I * (⟪ζ, y⟫_ℝ : ℂ)) = 0 := by
  let δ : EuclideanSpace ℝ (Fin d) := ζ - ξ₀
  let G : ℂ → ℂ := fun z ↦
    ∫ y in Ω, q y * Complex.exp (-Complex.I * ((⟪ξ₀, y⟫_ℝ : ℂ) + z * (⟪δ, y⟫_ℝ : ℂ)))
  have hG_diff : Differentiable ℂ G := differentiable_fourierSlice_of_isBounded hΩ_bdd hq ξ₀ δ
  have hG_ana : AnalyticOnNhd ℂ G Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hG_diff
  let r : ℝ := ρ / (‖δ‖ + 1)
  have hr_pos : 0 < r := div_pos hρ (by positivity)
  let u : ℕ → ℂ := fun n ↦ ((r / (n + 2 : ℝ) : ℝ) : ℂ)
  have hu_pos : ∀ n : ℕ, 0 < r / (n + 2 : ℝ) := fun n ↦ div_pos hr_pos (by positivity)
  have hu_lt : ∀ n : ℕ, r / (n + 2 : ℝ) < r := fun n ↦
    div_lt_self hr_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2)
  have hu_tendsto_real : Tendsto (fun n : ℕ ↦ r / (n + 2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.div_atTop h1
  have hu_tendsto : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · exact (Complex.continuous_ofReal.tendsto 0).comp hu_tendsto_real
    · exact Complex.ofReal_ne_zero.mpr (hu_pos n).ne'
  have hG_u : ∀ n : ℕ, G (u n) = 0 := fun n ↦ by
    let t : ℝ := r / (n + 2 : ℝ)
    have ht_ball : ξ₀ + t • δ ∈ Metric.ball ξ₀ ρ := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hu_pos n)]
      have hle : t * ‖δ‖ ≤ t * (‖δ‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (hu_pos n).le
      have hlt : t * (‖δ‖ + 1) < ρ := by
        calc
          t * (‖δ‖ + 1) < r * (‖δ‖ + 1) :=
            mul_lt_mul_of_pos_right (hu_lt n) (by positivity)
          _ = ρ := div_mul_cancel₀ ρ (by positivity)
      exact hle.trans_lt hlt
    have heq : G (u n) = ∫ y in Ω,
        q y * Complex.exp (-Complex.I * (⟪ξ₀ + t • δ, y⟫_ℝ : ℂ)) := by
      dsimp only [G, u, t]
      congr 1 with y
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      push_cast; rfl
    rw [heq]
    exact hzero (ξ₀ + t • δ) ht_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 :=
    hu_tendsto.frequently ((Filter.Eventually.of_forall hG_u).frequently)
  have hG_one : G 1 = 0 :=
    hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ (1 : ℂ))
  have hG_one_eq : G 1 = ∫ y in Ω, q y * Complex.exp (-Complex.I * (⟪ζ, y⟫_ℝ : ℂ)) := by
    dsimp only [G, δ]
    congr 1 with y
    rw [one_mul, inner_sub_left]
    push_cast; ring_nf
  rwa [hG_one_eq] at hG_one

/-- Open-ball Paley–Wiener Fourier uniqueness: if $\Omega \subseteq \mathbb{R}^d$ is measurable and
bounded, $q \in L^1(\Omega; \mathbb{C})$, and the Fourier integral
$\int_\Omega q(y)\,e^{-i \langle \xi, y \rangle}\,dy$ vanishes for every $\xi$ in an open ball
$B(\xi_0, \rho)$ ($\rho > 0$), then $q = 0$ almost everywhere on $\Omega$. -/
theorem ae_eq_zero_on_of_fourier_eq_zero_on_ball {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {q : EuclideanSpace ℝ (Fin d) → ℂ}
    (hq : IntegrableOn q Ω volume) {ξ₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hzero : ∀ ξ ∈ Metric.ball ξ₀ ρ,
      ∫ y in Ω, q y * Complex.exp (-Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) = 0) :
    q =ᵐ[volume.restrict Ω] 0 := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator q
  have hf_int : Integrable f volume := hq.integrable_indicator hΩ_meas
  have hf_fourier : ∀ ζ : EuclideanSpace ℝ (Fin d), angularFourierEuclidean f ζ = 0 := fun ζ ↦ by
    rw [angularFourierEuclidean_apply]
    have hind : (fun y : EuclideanSpace ℝ (Fin d) ↦
          f y * Complex.exp (-Complex.I * (⟪y, ζ⟫_ℝ : ℂ))) =
        Ω.indicator (fun y ↦ q y * Complex.exp (-Complex.I * (⟪ζ, y⟫_ℝ : ℂ))) := by
      ext y
      by_cases hy : y ∈ Ω
      · simp [f, Set.indicator_of_mem hy, real_inner_comm]
      · simp [f, Set.indicator_of_notMem hy]
    rw [hind, integral_indicator hΩ_meas]
    exact fourier_eq_zero_of_fourier_eq_zero_on_ball hΩ_bdd hq hρ hzero ζ
  have hf_ae : f =ᵐ[volume] 0 :=
    ae_eq_zero_of_integrable_of_angularFourierEuclidean_eq_zero hf_int hf_fourier
  filter_upwards [ae_restrict_of_ae hf_ae, ae_restrict_mem hΩ_meas] with y hy0 hyΩ
  simpa [f, Set.indicator_of_mem hyΩ] using hy0

/-- Born scattering kernel uniqueness on $L^1(\Omega; \mathbb{C})$: in dimension $d \ge 2$, if
$\Omega \subseteq \mathbb{R}^d$ is measurable and bounded, $q \in L^1(\Omega; \mathbb{C})$,
$\kappa > 0$, and $\int_\Omega q(y)\,e^{-i \kappa \langle \widehat{x} - d, y \rangle}\,dy = 0$ for
all observation and illumination directions $\widehat{x}, d \in \mathbb{S}^{d-1}$, then $q = 0$
almost everywhere on $\Omega$. -/
theorem ae_eq_zero_on_of_bornKernel_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {q : EuclideanSpace ℝ (Fin d) → ℂ}
    (hq : IntegrableOn q Ω volume) {κ : ℝ} (hκ : 0 < κ)
    (hzero : ∀ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ dir ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫ y in Ω, q y * Complex.exp (-Complex.I * (κ : ℂ) * (⟪xhat - dir, y⟫_ℝ : ℂ)) = 0) :
    q =ᵐ[volume.restrict Ω] 0 := by
  refine ae_eq_zero_on_of_fourier_eq_zero_on_ball hΩ_meas hΩ_bdd hq
    (ξ₀ := (0 : EuclideanSpace ℝ (Fin d))) (ρ := 2 * κ) (by positivity) fun ξ hξ ↦ ?_
  obtain ⟨xhat, hxhat, dir, hdir, rfl⟩ :=
    EuclideanSpace.ball_subset_image_smul_sphere_sub_sphere hd hκ.le hξ
  have heq : (∫ y in Ω, q y * Complex.exp (-Complex.I * (⟪κ • (xhat - dir), y⟫_ℝ : ℂ))) =
      ∫ y in Ω, q y * Complex.exp (-Complex.I * (κ : ℂ) * (⟪xhat - dir, y⟫_ℝ : ℂ)) := by
    congr 1 with y
    rw [inner_smul_left, RCLike.conj_to_real]
    push_cast; ring_nf
  rw [heq]
  exact hzero xhat hxhat dir hdir

/-- Born scattering kernel uniqueness on $L^2(\Omega; \mathbb{C})$: in dimension $d \ge 2$, if
$\Omega \subseteq \mathbb{R}^d$ is measurable and bounded, $q \in L^2(\Omega; \mathbb{C})$,
$\kappa > 0$, and $\int_\Omega q(y)\,e^{-i \kappa \langle \widehat{x} - d, y \rangle}\,dy = 0$ for
all $\widehat{x}, d \in \mathbb{S}^{d-1}$, then $q = 0$ in $L^2(\Omega; \mathbb{C})$. -/
theorem eq_zero_of_bornKernel_eq_zero_lp {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (q : Lp ℂ 2 (volume.restrict Ω)) {κ : ℝ} (hκ : 0 < κ)
    (hzero : ∀ xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ dir ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫ y, q y * Complex.exp (-Complex.I * (κ : ℂ) * (⟪xhat - dir, y⟫_ℝ : ℂ))
        ∂(volume.restrict Ω) = 0) :
    q = 0 := by
  have hfin : Fact (volume Ω < ∞) := ⟨hΩ_bdd.measure_lt_top⟩
  have hq_int : IntegrableOn (q : EuclideanSpace ℝ (Fin d) → ℂ) Ω volume :=
    (Lp.memLp q).integrable one_le_two
  have hq_ae : (q : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω] 0 :=
    ae_eq_zero_on_of_bornKernel_eq_zero hd hΩ_meas hΩ_bdd hq_int hκ hzero
  exact Lp.ext (hq_ae.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm)

/-- Forward-scattering evaluation on the open unit ball $B(0, 1) \subseteq \mathbb{R}^d$: at
coincident directions $\widehat{x} = \mathrm{dir}$, the Born Fourier integral of the unit constant
contrast equals the Lebesgue measure $|B(0, 1)|$. -/
theorem bornKernel_unitBall_const_one_eq {d : ℕ} (κ : ℝ) (dir : EuclideanSpace ℝ (Fin d)) :
    (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (⟪dir - dir, y⟫_ℝ : ℂ))) =
      ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal : ℂ) := by
  simp [Measure.real_def]

/-- Forward-scattering nonvanishing witness on $B(0, 1) \subseteq \mathbb{R}^d$: at coincident
directions $\widehat{x} = \mathrm{dir}$, the Born Fourier integral of the unit constant contrast on
$B(0, 1)$ is strictly nonzero. -/
theorem bornKernel_unitBall_const_one_ne_zero {d : ℕ} (κ : ℝ) (dir : EuclideanSpace ℝ (Fin d)) :
    (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (1 : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (⟪dir - dir, y⟫_ℝ : ℂ))) ≠ 0 := by
  rw [bornKernel_unitBall_const_one_eq]
  have hpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Concrete planar non-vacuity witness: on the open unit disk $\Omega = B(0, 1) \subseteq
\mathbb{R}^2$, for every wave number $\kappa \in \mathbb{R}$ there exist a nonzero square-integrable
contrast $q \in L^2(\Omega; \mathbb{C})$ and unit directions $\widehat{x}, d \in \mathbb{S}^1$ for
which the Born scattering integral is nonzero. -/
theorem exists_lp_unitBall_two_bornKernel_ne_zero (κ : ℝ) :
    ∃ (q : Lp ℂ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)))
      (xhat : EuclideanSpace ℝ (Fin 2)) (dir : EuclideanSpace ℝ (Fin 2)),
      q ≠ 0 ∧
      xhat ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      dir ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      ∫ y, q y * Complex.exp (-Complex.I * (κ : ℂ) * (⟪xhat - dir, y⟫_ℝ : ℂ))
        ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≠ 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hfin : Fact (volume Ω < ∞) := ⟨Metric.isBounded_ball.measure_lt_top⟩
  have hmem : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℂ)) 2 (volume.restrict Ω) :=
    memLp_const (1 : ℂ)
  let q : Lp ℂ 2 (volume.restrict Ω) := hmem.toLp (fun _ ↦ (1 : ℂ))
  let dir : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hdir : dir ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [dir]
  have hint_eq : (∫ y, q y * Complex.exp (-Complex.I * (κ : ℂ) * (⟪dir - dir, y⟫_ℝ : ℂ))
        ∂(volume.restrict Ω)) =
      ∫ y in Ω, (1 : ℂ) * Complex.exp (-Complex.I * (κ : ℂ) * (⟪dir - dir, y⟫_ℝ : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy]
  have hint_ne : (∫ y, q y * Complex.exp (-Complex.I * (κ : ℂ) * (⟪dir - dir, y⟫_ℝ : ℂ))
        ∂(volume.restrict Ω)) ≠ 0 := by
    rw [hint_eq]
    exact bornKernel_unitBall_const_one_ne_zero κ dir
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0] at hint_ne
    apply hint_ne
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with y hy
    rw [hy, Pi.zero_apply, zero_mul]
  exact ⟨q, dir, dir, hq_ne, hdir, hdir, hint_ne⟩

end PaleyWienerOpenBall

end MeasureTheory
