/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pure-State Fubini–Study Angle, Quantum Speed Limits, and Rabi Geodesics

This module develops the projective Fubini–Study angle between pure quantum states in an arbitrary
complex inner product space $H$, the bounded-operator observable uncertainty functional, the
covariant-derivative Anandan–Aharonov and Mandelstam–Tamm quantum speed limits under standard Lean
axioms, the sharp $\pi / (2 g)$ minimum orthogonalization time, two-level Rabi geodesic saturation,
and concrete separating witnesses on $\mathbb{C}^2$:
1. The pure-state Fubini–Study angle
   $\theta_{\mathrm{FS}}(\psi, \varphi) =
   \arccos(\min(1, \|\langle \psi, \varphi \rangle_{\mathbb{C}}\|))$, its unit-norm reduction,
   symmetry, $[0, \pi / 2]$ range, unit-phase invariance, ray-coincidence characterization, and
   triangle inequality on the unit sphere.
2. The observable uncertainty
   $\Delta_\psi A = \|A\psi - \langle \psi, A\psi \rangle_{\mathbb{C}}\,\psi\|$ of a continuous
   $\mathbb{C}$-linear operator $A : H \to L[\mathbb{C}]\,H$, its Pythagorean norm-square identity,
   symmetric second-moment square-root formula, and operator-norm bound $\Delta_\psi A \le \|A\|$.
3. Singularity-free regularization proofs of the general covariant-derivative speed limit
   $\theta_{\mathrm{FS}}(\psi(a), \psi(b)) \le v (b - a)$ for differentiable unit curves with
   projective tangent speed bounded by $v$, the uniform and integral Mandelstam–Tamm bounds under
   time-dependent Schrödinger evolution, and the minimum orthogonalization time bound
   $\pi / (2 g) \le \tau$ when $\|A(t)\| \le \hbar g$.
4. Explicit two-level Rabi geodesics $\gamma_{u, v, g}(t) = \cos(g t)\,u - i \sin(g t)\,v$
   achieving linear Fubini–Study growth $\theta_{\mathrm{FS}}(\gamma(t), \gamma(t + \delta t)) =
   g\,\delta t$ up to orthogonalization at $\tau = \pi / (2 g)$, together with $\mathbb{C}^2$
   witnesses separating $\theta_{\mathrm{FS}}$ from the half-squared chordal overlap deficit.

## Main definitions

- `QuantumInformation.fubiniStudyAngle`: pure-state Fubini–Study angle between vectors in `H`.
- `QuantumInformation.observableUncertainty`: bounded-operator observable uncertainty at a state.
- `QuantumInformation.rabiGeodesic`: two-level Rabi geodesic curve in `H`.

## Main results

- `QuantumInformation.fubiniStudyAngle_of_norm_eq_one`,
  `QuantumInformation.fubiniStudyAngle_eq_zero_iff_of_norm_eq_one`,
  `QuantumInformation.fubiniStudyAngle_smul_of_norm_eq_one`,
  `QuantumInformation.fubiniStudyAngle_triangle`: projective ray properties and triangle inequality
  for `fubiniStudyAngle` on unit vectors.
- `QuantumInformation.observableUncertainty_sq_of_norm_eq_one`,
  `QuantumInformation.observableUncertainty_eq_sqrt_sub_sq`,
  `QuantumInformation.observableUncertainty_le_norm`: variance decomposition, symmetric moment
  formula, and operator-norm bound for `observableUncertainty`.
- `QuantumInformation.fubiniStudyAngle_le_mul_of_hasDerivAt_unit`,
  `QuantumInformation.fubiniStudyAngle_le_mul_of_hasDerivAt`,
  `QuantumInformation.fubiniStudyAngle_le_integral_of_hasDerivAt`,
  `QuantumInformation.orthogonal_time_ge_pi_div_two`: covariant-derivative speed limit, uniform and
  integral Mandelstam–Tamm quantum speed limits, and minimum orthogonalization time.
- `QuantumInformation.inner_rabiGeodesic`, `QuantumInformation.norm_rabiGeodesic`,
  `QuantumInformation.fubiniStudyAngle_rabiGeodesic_add`,
  `QuantumInformation.hasDerivWithinAt_fubiniStudyAngle_rabiGeodesic`,
  `QuantumInformation.rabiGeodesic_at_pi_div_two_mul`,
  `QuantumInformation.inner_rabiGeodesic_zero_pi_div_two_mul`: two-level Rabi geodesic saturation
  and orthogonalization at $\pi / (2 g)$.
- `QuantumInformation.exists_fubiniStudyAngle_pos_lt_pi_div_two`,
  `QuantumInformation.exists_chordalHalfSq_not_triangle`: concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## References

- L. Mandelstam and Ig. Tamm, "The Uncertainty Relation Between Energy and Time in
  Non-relativistic Quantum Mechanics", *Selected Papers*, Springer Berlin Heidelberg, 1991,
  pp. 115–123, doi:10.1007/978-3-642-74626-0_8.
- J. Anandan and Y. Aharonov, "Geometry of quantum evolution", *Physical Review Letters* **65**
  (1990), no. 14, 1697–1700, doi:10.1103/PhysRevLett.65.1697.
- S. Deffner and S. Campbell, "Quantum speed limits: from Heisenberg's uncertainty principle to
  optimal quantum control", *Journal of Physics A: Mathematical and Theoretical* **50** (2017),
  no. 45, 453001, doi:10.1088/1751-8121/aa86c6.
* Mohit Lal Bera, Sergi Julià-Farré, Maciej Lewenstein, Manabendra Nath Bera, *Quantum Heat
  Engines with Carnot Efficiency at Maximum Power*, arXiv:2106.01193 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### 1. Pure-state Fubini–Study angle and projective metric structure -/

private lemma re_inner_self_eq_norm_sq (y : H) : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y

private lemma inner_self_eq_one_of_norm_eq_one {ψ : H} (hψ : ‖ψ‖ = 1) : ⟪ψ, ψ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num

private lemma inner_sub_inner_smul_eq_zero {ψ : H} (hψ : ‖ψ‖ = 1) (x : H) :
    ⟪ψ, x - ⟪ψ, x⟫_ℂ • ψ⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_one_of_norm_eq_one hψ, mul_one, sub_self]

private lemma norm_sub_inner_smul_sq {ψ : H} (hψ : ‖ψ‖ = 1) (x : H) :
    ‖x - ⟪ψ, x⟫_ℂ • ψ‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪ψ, x⟫_ℂ‖ ^ 2 := by
  set c : ℂ := ⟪ψ, x⟫_ℂ
  set w : H := x - c • ψ
  have hcw : ⟪c • ψ, w⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_inner_smul_eq_zero hψ x, mul_zero]
  have hwc : ⟪w, c • ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, hcw, map_zero]
  have hx : x = c • ψ + w := (add_sub_cancel (c • ψ) x).symm
  have hsq : ‖x‖ ^ 2 = ‖c • ψ‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [← re_inner_self_eq_norm_sq x, hx, inner_add_left, inner_add_right, inner_add_right,
      hcw, hwc, add_zero, zero_add, Complex.add_re, re_inner_self_eq_norm_sq,
      re_inner_self_eq_norm_sq]
  rw [norm_smul, hψ, mul_one] at hsq
  linarith

private lemma exists_unit_mul_eq_norm (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    refine ⟨starRingEnd ℂ z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_of_nonneg hpos.le, div_self hpos.ne']
    · rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hne]

/-- The pure-state Fubini–Study angle
$\theta_{\mathrm{FS}}(\psi, \varphi) =
\arccos(\min(1, \|\langle \psi, \varphi \rangle_{\mathbb{C}}\|))$ between two vectors in a complex
inner product space. -/
noncomputable def fubiniStudyAngle (ψ φ : H) : ℝ :=
  Real.arccos (min 1 ‖⟪ψ, φ⟫_ℂ‖)

/-- Definitional unfolding of `QuantumInformation.fubiniStudyAngle`. -/
theorem fubiniStudyAngle_def (ψ φ : H) :
    fubiniStudyAngle ψ φ = Real.arccos (min 1 ‖⟪ψ, φ⟫_ℂ‖) := by
  rfl

/-- For unit vectors $\psi, \varphi \in H$, the clamping in `fubiniStudyAngle` is inactive:
$\theta_{\mathrm{FS}}(\psi, \varphi) = \arccos\|\langle \psi, \varphi \rangle_{\mathbb{C}}\|$. -/
theorem fubiniStudyAngle_of_norm_eq_one {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    fubiniStudyAngle ψ φ = Real.arccos ‖⟪ψ, φ⟫_ℂ‖ := by
  rw [fubiniStudyAngle_def, min_eq_right]
  simpa [hψ, hφ] using norm_inner_le_norm ψ φ

/-- Every unit vector has zero Fubini–Study angle with itself. -/
@[simp, grind =]
theorem fubiniStudyAngle_self_of_norm_eq_one {ψ : H} (hψ : ‖ψ‖ = 1) :
    fubiniStudyAngle ψ ψ = 0 := by
  rw [fubiniStudyAngle_of_norm_eq_one hψ hψ, inner_self_eq_one_of_norm_eq_one hψ, norm_one,
    Real.arccos_one]

/-- Symmetry of the pure-state Fubini–Study angle:
$\theta_{\mathrm{FS}}(\psi, \varphi) = \theta_{\mathrm{FS}}(\varphi, \psi)$. -/
theorem fubiniStudyAngle_comm (ψ φ : H) : fubiniStudyAngle ψ φ = fubiniStudyAngle φ ψ := by
  rw [fubiniStudyAngle_def, fubiniStudyAngle_def, norm_inner_symm]

/-- Nonnegativity of the pure-state Fubini–Study angle:
$0 \le \theta_{\mathrm{FS}}(\psi, \varphi)$. -/
theorem fubiniStudyAngle_nonneg (ψ φ : H) : 0 ≤ fubiniStudyAngle ψ φ :=
  Real.arccos_nonneg _

/-- Upper bound $\theta_{\mathrm{FS}}(\psi, \varphi) \le \pi / 2$ on the pure-state Fubini–Study
angle. -/
theorem fubiniStudyAngle_le_pi_div_two (ψ φ : H) : fubiniStudyAngle ψ φ ≤ Real.pi / 2 := by
  rw [fubiniStudyAngle_def, ← Real.arccos_zero]
  exact Real.arccos_le_arccos (le_min zero_le_one (norm_nonneg _))

/-- Orthogonal vectors sit at maximal Fubini–Study separation $\pi / 2$. -/
theorem fubiniStudyAngle_eq_pi_div_two_of_inner_eq_zero {ψ φ : H} (h : ⟪ψ, φ⟫_ℂ = 0) :
    fubiniStudyAngle ψ φ = Real.pi / 2 := by
  rw [fubiniStudyAngle_def, h, norm_zero, min_eq_right zero_le_one, Real.arccos_zero]

/-- Invariance of `fubiniStudyAngle` under independent unit-modulus complex phase factors. -/
theorem fubiniStudyAngle_smul_of_norm_eq_one {ψ φ : H} {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    fubiniStudyAngle (u • ψ) (v • φ) = fubiniStudyAngle ψ φ := by
  rw [fubiniStudyAngle_def, fubiniStudyAngle_def, inner_smul_left, inner_smul_right, norm_mul,
    norm_mul, RCLike.norm_conj, hu, hv, one_mul, one_mul]

/-- Projective faithfulness of `fubiniStudyAngle` on the unit sphere: two unit vectors have zero
Fubini–Study angle if and only if they differ by a unit complex phase. -/
theorem fubiniStudyAngle_eq_zero_iff_of_norm_eq_one {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    fubiniStudyAngle ψ φ = 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  rw [fubiniStudyAngle_of_norm_eq_one hψ hφ]
  have hle : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by simpa [hψ, hφ] using norm_inner_le_norm ψ φ
  constructor
  · intro h0
    have hcos : ‖⟪ψ, φ⟫_ℂ‖ = 1 := by
      have hc := congrArg Real.cos h0
      rwa [Real.cos_arccos (by linarith [norm_nonneg ⟪ψ, φ⟫_ℂ]) hle, Real.cos_zero] at hc
    refine ⟨⟪ψ, φ⟫_ℂ, hcos, ?_⟩
    have hdiff : ‖φ - ⟪ψ, φ⟫_ℂ • ψ‖ ^ 2 = 0 := by
      rw [norm_sub_inner_smul_sq hψ φ, hφ, hcos]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · rintro ⟨c, hc, rfl⟩
    rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one hψ, mul_one, hc, Real.arccos_one]

/-- Triangle inequality for the Fubini–Study angle on unit vectors:
$\theta_{\mathrm{FS}}(\psi, \chi) \le \theta_{\mathrm{FS}}(\psi, \varphi) +
\theta_{\mathrm{FS}}(\varphi, \chi)$. -/
theorem fubiniStudyAngle_triangle {ψ φ χ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hχ : ‖χ‖ = 1) :
    fubiniStudyAngle ψ χ ≤ fubiniStudyAngle ψ φ + fubiniStudyAngle φ χ := by
  set θ₁ : ℝ := fubiniStudyAngle ψ φ
  set θ₂ : ℝ := fubiniStudyAngle φ χ
  have hθ₁_nn : 0 ≤ θ₁ := fubiniStudyAngle_nonneg ψ φ
  have hθ₁_le : θ₁ ≤ Real.pi / 2 := fubiniStudyAngle_le_pi_div_two ψ φ
  have hθ₂_nn : 0 ≤ θ₂ := fubiniStudyAngle_nonneg φ χ
  have hθ₂_le : θ₂ ≤ Real.pi / 2 := fubiniStudyAngle_le_pi_div_two φ χ
  have hle₁ : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by simpa [hψ, hφ] using norm_inner_le_norm ψ φ
  have hle₂ : ‖⟪φ, χ⟫_ℂ‖ ≤ 1 := by simpa [hφ, hχ] using norm_inner_le_norm φ χ
  have hcos₁ : Real.cos θ₁ = ‖⟪ψ, φ⟫_ℂ‖ := by
    rw [show θ₁ = Real.arccos ‖⟪ψ, φ⟫_ℂ‖ from fubiniStudyAngle_of_norm_eq_one hψ hφ]
    exact Real.cos_arccos (by linarith [norm_nonneg ⟪ψ, φ⟫_ℂ]) hle₁
  have hcos₂ : Real.cos θ₂ = ‖⟪φ, χ⟫_ℂ‖ := by
    rw [show θ₂ = Real.arccos ‖⟪φ, χ⟫_ℂ‖ from fubiniStudyAngle_of_norm_eq_one hφ hχ]
    exact Real.cos_arccos (by linarith [norm_nonneg ⟪φ, χ⟫_ℂ]) hle₂
  obtain ⟨u₀, hu₀_norm, hu₀_eq⟩ := exists_unit_mul_eq_norm ⟪ψ, φ⟫_ℂ
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_mul_eq_norm ⟪φ, χ⟫_ℂ
  set u : ℂ := starRingEnd ℂ u₀
  have hu_norm : ‖u‖ = 1 := by simpa [u] using hu₀_norm
  set ψ₁ : H := u • ψ
  set χ₁ : H := v • χ
  have hψ₁_norm : ‖ψ₁‖ = 1 := by rw [norm_smul, hu_norm, hψ, mul_one]
  have hχ₁_norm : ‖χ₁‖ = 1 := by rw [norm_smul, hv_norm, hχ, mul_one]
  have hφψ₁ : ⟪φ, ψ₁⟫_ℂ = (Real.cos θ₁ : ℂ) := by
    have h₁ : ⟪ψ₁, φ⟫_ℂ = (Real.cos θ₁ : ℂ) := by
      rw [inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply, hu₀_eq, hcos₁]
    rw [← inner_conj_symm, h₁, Complex.conj_ofReal]
  have hφχ₁ : ⟪φ, χ₁⟫_ℂ = (Real.cos θ₂ : ℂ) := by rw [inner_smul_right, hv_eq, hcos₂]
  set w₁ : H := ψ₁ - ⟪φ, ψ₁⟫_ℂ • φ
  set w₂ : H := χ₁ - ⟪φ, χ₁⟫_ℂ • φ
  have hw₁_orth : ⟪w₁, φ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_sub_inner_smul_eq_zero hφ ψ₁, map_zero]
  have hw₂_orth : ⟪φ, w₂⟫_ℂ = 0 := inner_sub_inner_smul_eq_zero hφ χ₁
  have hw₁_norm : ‖w₁‖ = Real.sin θ₁ := by
    have hsq : ‖w₁‖ ^ 2 = Real.sin θ₁ ^ 2 := by
      rw [norm_sub_inner_smul_sq hφ ψ₁, hψ₁_norm, hφψ₁, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, one_pow, Real.sin_sq]
    nlinarith [norm_nonneg w₁, Real.sin_nonneg_of_mem_Icc ⟨hθ₁_nn, by linarith⟩]
  have hw₂_norm : ‖w₂‖ = Real.sin θ₂ := by
    have hsq : ‖w₂‖ ^ 2 = Real.sin θ₂ ^ 2 := by
      rw [norm_sub_inner_smul_sq hφ χ₁, hχ₁_norm, hφχ₁, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, one_pow, Real.sin_sq]
    nlinarith [norm_nonneg w₂, Real.sin_nonneg_of_mem_Icc ⟨hθ₂_nn, by linarith⟩]
  have hexpand : ⟪ψ₁, χ₁⟫_ℂ = ((Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ) + ⟪w₁, w₂⟫_ℂ := by
    have h₁ : ψ₁ = (Real.cos θ₁ : ℂ) • φ + w₁ := by simp [w₁, hφψ₁]
    have h₂ : χ₁ = (Real.cos θ₂ : ℂ) • φ + w₂ := by simp [w₂, hφχ₁]
    rw [h₁, h₂, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, hw₁_orth, hw₂_orth,
      inner_self_eq_one_of_norm_eq_one hφ, Complex.conj_ofReal]
    simp [Complex.ofReal_mul]
  have hre_w : -(Real.sin θ₁ * Real.sin θ₂) ≤ (⟪w₁, w₂⟫_ℂ).re := by
    have hcs : |(⟪w₁, w₂⟫_ℂ).re| ≤ Real.sin θ₁ * Real.sin θ₂ :=
      (Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm w₁ w₂).trans_eq (by rw [hw₁_norm, hw₂_norm]))
    linarith [neg_abs_le (⟪w₁, w₂⟫_ℂ).re]
  have hcos_le : Real.cos (θ₁ + θ₂) ≤ ‖⟪ψ, χ⟫_ℂ‖ := by
    have hnorm_eq : ‖⟪ψ₁, χ₁⟫_ℂ‖ = ‖⟪ψ, χ⟫_ℂ‖ := by
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, hu_norm, hv_norm,
        one_mul, one_mul]
    calc
      Real.cos (θ₁ + θ₂) = Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ :=
        Real.cos_add θ₁ θ₂
      _ ≤ Real.cos θ₁ * Real.cos θ₂ + (⟪w₁, w₂⟫_ℂ).re := by linarith
      _ = (⟪ψ₁, χ₁⟫_ℂ).re := by rw [hexpand, Complex.add_re, Complex.ofReal_re]
      _ ≤ ‖⟪ψ₁, χ₁⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪ψ, χ⟫_ℂ‖ := hnorm_eq
  rw [fubiniStudyAngle_of_norm_eq_one hψ hχ,
    ← Real.arccos_cos (by linarith : 0 ≤ θ₁ + θ₂) (by linarith : θ₁ + θ₂ ≤ Real.pi)]
  exact Real.arccos_le_arccos hcos_le

/-! ### 2. Observable uncertainty and operator-norm control -/

/-- The observable uncertainty
$\Delta_\psi A = \|A\psi - \langle \psi, A\psi \rangle_{\mathbb{C}}\,\psi\|$ of a continuous
$\mathbb{C}$-linear operator $A$ at a state vector $\psi \in H$. -/
noncomputable def observableUncertainty (A : H →L[ℂ] H) (ψ : H) : ℝ :=
  ‖A ψ - ⟪ψ, A ψ⟫_ℂ • ψ‖

/-- Definitional unfolding of `QuantumInformation.observableUncertainty`. -/
theorem observableUncertainty_def (A : H →L[ℂ] H) (ψ : H) :
    observableUncertainty A ψ = ‖A ψ - ⟪ψ, A ψ⟫_ℂ • ψ‖ := by
  rfl

/-- Nonnegativity of `observableUncertainty`. -/
theorem observableUncertainty_nonneg (A : H →L[ℂ] H) (ψ : H) :
    0 ≤ observableUncertainty A ψ :=
  norm_nonneg _

/-- Pythagorean variance identity $(\Delta_\psi A)^2 = \|A\psi\|^2 - \|\langle \psi, A\psi
\rangle_{\mathbb{C}}\|^2$ at any unit vector $\psi$. -/
theorem observableUncertainty_sq_of_norm_eq_one (A : H →L[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    observableUncertainty A ψ ^ 2 = ‖A ψ‖ ^ 2 - ‖⟪ψ, A ψ⟫_ℂ‖ ^ 2 :=
  norm_sub_inner_smul_sq hψ (A ψ)

/-- For a symmetric continuous linear operator $A$ and a unit vector $\psi$, the observable
uncertainty equals $\sqrt{\mathrm{Re}\langle \psi, A(A\psi)\rangle_{\mathbb{C}} -
(\mathrm{Re}\langle \psi, A\psi\rangle_{\mathbb{C}})^2}$. -/
theorem observableUncertainty_eq_sqrt_sub_sq {A : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) {ψ : H} (hψ : ‖ψ‖ = 1) :
    observableUncertainty A ψ =
      Real.sqrt ((⟪ψ, A (A ψ)⟫_ℂ).re - (⟪ψ, A ψ⟫_ℂ).re ^ 2) := by
  have hsym_sq : (⟪ψ, A (A ψ)⟫_ℂ).re = ‖A ψ‖ ^ 2 := by
    have h1 : ⟪A ψ, A ψ⟫_ℂ = ⟪ψ, A (A ψ)⟫_ℂ := hA ψ (A ψ)
    rw [← h1, re_inner_self_eq_norm_sq]
  have him : (⟪ψ, A ψ⟫_ℂ).im = 0 := by
    have h1 : ⟪A ψ, ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := hA ψ ψ
    rw [← inner_conj_symm] at h1
    exact Complex.conj_eq_iff_im.mp h1
  have hnorm_exp : ‖⟪ψ, A ψ⟫_ℂ‖ ^ 2 = (⟪ψ, A ψ⟫_ℂ).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
  rw [hsym_sq, ← hnorm_exp, ← observableUncertainty_sq_of_norm_eq_one A hψ,
    Real.sqrt_sq (observableUncertainty_nonneg A ψ)]

/-- Operator-norm upper bound $\Delta_\psi A \le \|A\|$ at any unit vector $\psi$. -/
theorem observableUncertainty_le_norm (A : H →L[ℂ] H) {ψ : H} (hψ : ‖ψ‖ = 1) :
    observableUncertainty A ψ ≤ ‖A‖ := by
  have hsq : observableUncertainty A ψ ^ 2 ≤ ‖A ψ‖ ^ 2 := by
    rw [observableUncertainty_sq_of_norm_eq_one A hψ]; linarith [sq_nonneg ‖⟪ψ, A ψ⟫_ℂ‖]
  have hle_apply : observableUncertainty A ψ ≤ ‖A ψ‖ := by
    nlinarith [observableUncertainty_nonneg A ψ, norm_nonneg (A ψ)]
  exact hle_apply.trans ((A.le_opNorm ψ).trans_eq (by rw [hψ, mul_one]))

/-! ### 3. Anandan–Aharonov and Mandelstam–Tamm quantum speed limits -/

private lemma re_inner_deriv_eq_zero_of_unit_Icc {ψ ψ' : ℝ → H} {a b t : ℝ}
    (hunit : ∀ s ∈ Set.Icc a b, ‖ψ s‖ = 1)
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ (ψ' s) s) (ht : t ∈ Set.Ioo a b) :
    (⟪ψ t, ψ' t⟫_ℂ).re = 0 := by
  have ht_icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
  have h1 : HasDerivAt (fun s ↦ (⟪ψ s, ψ s⟫_ℂ).re)
      ((⟪ψ t, ψ' t⟫_ℂ + ⟪ψ' t, ψ t⟫_ℂ).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hderiv t ht_icc).inner ℂ (hderiv t ht_icc))
  have hev : (fun s ↦ (⟪ψ s, ψ s⟫_ℂ).re) =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [re_inner_self_eq_norm_sq, hunit s hs, one_pow]
  have heq : (⟪ψ t, ψ' t⟫_ℂ + ⟪ψ' t, ψ t⟫_ℂ).re = 0 :=
    h1.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev)
  have hre_symm : (⟪ψ' t, ψ t⟫_ℂ).re = (⟪ψ t, ψ' t⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [Complex.add_re, hre_symm] at heq
  linarith

private lemma hasDerivAt_sq_norm_inner_left {ψ ψ' : ℝ → H} {a b s : ℝ} (ψ₀ : H)
    (hderiv : ∀ r ∈ Set.Icc a b, HasDerivAt ψ (ψ' r) r) (hs : s ∈ Set.Icc a b) :
    HasDerivAt (fun r ↦ ‖⟪ψ₀, ψ r⟫_ℂ‖ ^ 2)
      (2 * (starRingEnd ℂ ⟪ψ₀, ψ s⟫_ℂ * ⟪ψ₀, ψ' s⟫_ℂ).re) s := by
  set z : ℝ → ℂ := fun r ↦ ⟪ψ₀, ψ r⟫_ℂ
  have hz : HasDerivAt z ⟪ψ₀, ψ' s⟫_ℂ s := by
    simpa using (hasDerivAt_const s ψ₀).inner ℂ (hderiv s hs)
  have hre : HasDerivAt (fun r ↦ (z r).re) (⟪ψ₀, ψ' s⟫_ℂ).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hz
  have him : HasDerivAt (fun r ↦ (z r).im) (⟪ψ₀, ψ' s⟫_ℂ).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hz
  have hsum : HasDerivAt (fun r ↦ (z r).re ^ 2 + (z r).im ^ 2)
      (2 * (z s).re * (⟪ψ₀, ψ' s⟫_ℂ).re + 2 * (z s).im * (⟪ψ₀, ψ' s⟫_ℂ).im) s := by
    convert (hre.pow 2).add (him.pow 2) using 1; ring
  have hu_eq : (fun r ↦ ‖z r‖ ^ 2) = fun r ↦ (z r).re ^ 2 + (z r).im ^ 2 := by
    ext r
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hu_eq]
  convert hsum using 1
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  change 2 * ((z s).re * (⟪ψ₀, ψ' s⟫_ℂ).re - -(z s).im * (⟪ψ₀, ψ' s⟫_ℂ).im) =
    2 * (z s).re * (⟪ψ₀, ψ' s⟫_ℂ).re + 2 * (z s).im * (⟪ψ₀, ψ' s⟫_ℂ).im
  ring

private lemma abs_deriv_sq_norm_inner_le {ψ ψ' : ℝ → H} {a b t c : ℝ}
    (hunit : ∀ s ∈ Set.Icc a b, ‖ψ s‖ = 1)
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt ψ (ψ' s) s)
    (hab_lt : a < b) (ht : t ∈ Set.Ioo a b)
    (hspeed : ‖ψ' t - ⟪ψ t, ψ' t⟫_ℂ • ψ t‖ ≤ c) :
    |2 * (starRingEnd ℂ ⟪ψ a, ψ t⟫_ℂ * ⟪ψ a, ψ' t⟫_ℂ).re| ≤
      2 * Real.sqrt (‖⟪ψ a, ψ t⟫_ℂ‖ ^ 2 * (1 - ‖⟪ψ a, ψ t⟫_ℂ‖ ^ 2)) * c := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab_lt.le⟩
  have ht_icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
  have hψa : ‖ψ a‖ = 1 := hunit a ha_mem
  have hψt : ‖ψ t‖ = 1 := hunit t ht_icc
  have hre_zero : (⟪ψ t, ψ' t⟫_ℂ).re = 0 := re_inner_deriv_eq_zero_of_unit_Icc hunit hderiv ht
  set zt : ℂ := ⟪ψ a, ψ t⟫_ℂ
  set ut : ℝ := ‖zt‖ ^ 2
  set w : H := ψ a - ⟪ψ t, ψ a⟫_ℂ • ψ t
  set ψp : H := ψ' t - ⟪ψ t, ψ' t⟫_ℂ • ψ t
  have hw_orth : ⟪w, ψ t⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_sub_inner_smul_eq_zero hψt (ψ a), map_zero]
  have hψp_orth : ⟪ψ t, ψp⟫_ℂ = 0 := inner_sub_inner_smul_eq_zero hψt (ψ' t)
  have hta : ⟪ψ t, ψ a⟫_ℂ = starRingEnd ℂ zt := by simp [zt, inner_conj_symm]
  have hexp : ⟪ψ a, ψ' t⟫_ℂ = zt * ⟪ψ t, ψ' t⟫_ℂ + ⟪w, ψp⟫_ℂ := by
    have h₁ : ψ a = starRingEnd ℂ zt • ψ t + w := by simp [w, hta]
    have h₂ : ψ' t = ⟪ψ t, ψ' t⟫_ℂ • ψ t + ψp :=
      (add_sub_cancel (⟪ψ t, ψ' t⟫_ℂ • ψ t) (ψ' t)).symm
    conv_lhs => rw [h₁, h₂]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, hψp_orth, inner_smul_right, hw_orth,
      inner_self_eq_one_of_norm_eq_one hψt]
    simp
  have hre_eq : (starRingEnd ℂ zt * ⟪ψ a, ψ' t⟫_ℂ).re = (starRingEnd ℂ zt * ⟪w, ψp⟫_ℂ).re := by
    rw [hexp, mul_add, ← mul_assoc, Complex.conj_mul', Complex.add_re]
    have hpure : (((‖zt‖ : ℂ) ^ 2 * ⟪ψ t, ψ' t⟫_ℂ)).re = 0 := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre_zero]
      ring
    rw [hpure, zero_add]
  have hw_norm : ‖w‖ = Real.sqrt (1 - ut) := by
    have hw_sq : ‖w‖ ^ 2 = 1 - ut := by
      rw [norm_sub_inner_smul_sq hψt (ψ a), hψa, hta, RCLike.norm_conj, one_pow]
    rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  have hz_norm : ‖zt‖ = Real.sqrt ut := (Real.sqrt_sq (norm_nonneg zt)).symm
  have hprod_re : |(starRingEnd ℂ zt * ⟪w, ψp⟫_ℂ).re| ≤ Real.sqrt (ut * (1 - ut)) * c := by
    calc
      |(starRingEnd ℂ zt * ⟪w, ψp⟫_ℂ).re|
          ≤ ‖starRingEnd ℂ zt * ⟪w, ψp⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = ‖zt‖ * ‖⟪w, ψp⟫_ℂ‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ ‖zt‖ * (‖w‖ * ‖ψp‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm w ψp) (norm_nonneg _)
      _ = Real.sqrt (ut * (1 - ut)) * ‖ψp‖ := by
        rw [← mul_assoc, hz_norm, hw_norm, ← Real.sqrt_mul (sq_nonneg _)]
      _ ≤ Real.sqrt (ut * (1 - ut)) * c :=
        mul_le_mul_of_nonneg_left hspeed (Real.sqrt_nonneg _)
  calc
    |2 * (starRingEnd ℂ zt * ⟪ψ a, ψ' t⟫_ℂ).re|
        = 2 * |(starRingEnd ℂ zt * ⟪w, ψp⟫_ℂ).re| := by
      rw [hre_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * Real.sqrt (ut * (1 - ut)) * c := by linarith

private lemma reg_fubiniStudyAngle_sub_le {u u' V V' : ℝ → ℝ} {a b ε : ℝ}
    (hab_lt : a < b) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt u (u' s) s)
    (hu_bounds : ∀ s ∈ Set.Icc a b, 0 ≤ u s ∧ u s ≤ 1)
    (hu'_bound : ∀ t ∈ Set.Ioo a b, |u' t| ≤ 2 * Real.sqrt (u t * (1 - u t)) * V' t)
    (hV_cont : ContinuousOn V (Set.Icc a b))
    (hV_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt V (V' t) t)
    (hV'_nn : ∀ t ∈ Set.Ioo a b, 0 ≤ V' t) :
    (1 / 2 : ℝ) * Real.arccos ((1 - 2 * ε) * (2 * u b - 1)) -
      (1 / 2 : ℝ) * Real.arccos ((1 - 2 * ε) * (2 * u a - 1)) ≤ V b - V a := by
  set xε : ℝ → ℝ := fun s ↦ (1 - 2 * ε) * (2 * u s - 1)
  set θε : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.arccos (xε s)
  have h1m2ε : 0 < 1 - 2 * ε := by linarith
  have hxε_ident : ∀ s, 1 - xε s ^ 2 =
      4 * ε * (1 - ε) + 4 * (1 - 2 * ε) ^ 2 * (u s * (1 - u s)) := fun s ↦ by dsimp [xε]; ring
  have hxε_pos : ∀ s ∈ Set.Icc a b, 0 < 1 - xε s ^ 2 := by
    intro s hs
    have hu_nn : 0 ≤ u s * (1 - u s) :=
      mul_nonneg (hu_bounds s hs).1 (sub_nonneg.mpr (hu_bounds s hs).2)
    rw [hxε_ident s]
    nlinarith [sq_nonneg (1 - 2 * ε)]
  have hxε_ne : ∀ s ∈ Set.Icc a b, xε s ≠ -1 ∧ xε s ≠ 1 := by
    intro s hs
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ <;>
      { have hp := hxε_pos s hs; rw [hc] at hp; norm_num at hp }
  have hθε_cont : ContinuousOn θε (Set.Icc a b) :=
    (Real.continuous_arccos.comp_continuousOn
      ((hu_cont.const_mul 2 |>.sub continuousOn_const).const_mul _)).const_mul _
  have hg_deriv : ∀ t ∈ Set.Ioo a b,
      ∃ d : ℝ, HasDerivAt (fun s ↦ θε s - V s) d t ∧ d ≤ 0 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
    have hx_d : HasDerivAt xε ((1 - 2 * ε) * (2 * u' t)) t :=
      (((hu_deriv t ht_icc).const_mul 2).sub_const 1).const_mul (1 - 2 * ε)
    have hθ_d := ((Real.hasDerivAt_arccos (hxε_ne t ht_icc).1
      (hxε_ne t ht_icc).2).comp t hx_d).const_mul (1 / 2 : ℝ)
    refine ⟨_, hθ_d.sub (hV_deriv t ht), ?_⟩
    have hsqrt_pos : 0 < Real.sqrt (1 - xε t ^ 2) := Real.sqrt_pos.mpr (hxε_pos t ht_icc)
    have hsqrt_dom : 2 * (1 - 2 * ε) * Real.sqrt (u t * (1 - u t)) ≤
        Real.sqrt (1 - xε t ^ 2) := by
      have hle_rad : (2 * (1 - 2 * ε)) ^ 2 * (u t * (1 - u t)) ≤ 1 - xε t ^ 2 := by
        rw [hxε_ident t]; nlinarith
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (1 - 2 * ε)), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hle_rad
    have hnum_le : -(1 - 2 * ε) * u' t ≤ V' t * Real.sqrt (1 - xε t ^ 2) := by
      calc
        -(1 - 2 * ε) * u' t ≤ (1 - 2 * ε) * |u' t| := by nlinarith [neg_abs_le (u' t)]
        _ ≤ (1 - 2 * ε) * (2 * Real.sqrt (u t * (1 - u t)) * V' t) :=
          mul_le_mul_of_nonneg_left (hu'_bound t ht) h1m2ε.le
        _ = V' t * (2 * (1 - 2 * ε) * Real.sqrt (u t * (1 - u t))) := by ring
        _ ≤ V' t * Real.sqrt (1 - xε t ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_dom (hV'_nn t ht)
    have hrew : (1 / 2 : ℝ) *
        (-(1 / Real.sqrt (1 - xε t ^ 2)) * ((1 - 2 * ε) * (2 * u' t))) =
        (-(1 - 2 * ε) * u' t) / Real.sqrt (1 - xε t ^ 2) := by ring
    linarith [(div_le_iff₀ hsqrt_pos).mpr hnum_le]
  have hg_diff : DifferentiableOn ℝ (fun s ↦ θε s - V s) (interior (Set.Icc a b)) := by
    rw [interior_Icc]; intro t ht
    obtain ⟨d, hd, _⟩ := hg_deriv t ht
    exact hd.differentiableAt.differentiableWithinAt
  have hg_le : ∀ t ∈ interior (Set.Icc a b), deriv (fun s ↦ θε s - V s) t ≤ 0 := by
    rw [interior_Icc]; intro t ht
    obtain ⟨d, hd, hd_le⟩ := hg_deriv t ht
    rwa [hd.deriv]
  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b)
    (hθε_cont.sub hV_cont) hg_diff hg_le a ⟨le_rfl, hab_lt.le⟩ b ⟨hab_lt.le, le_rfl⟩ hab_lt.le
  dsimp [θε, xε] at hmvt
  linarith

private lemma fubiniStudyAngle_le_sub_of_hasDerivAt_majorant {ψ ψ' : ℝ → H} {V V' : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hunit : ∀ t ∈ Set.Icc a b, ‖ψ t‖ = 1)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt ψ (ψ' t) t)
    (hV_cont : ContinuousOn V (Set.Icc a b))
    (hV_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt V (V' t) t)
    (hV'_nn : ∀ t ∈ Set.Ioo a b, 0 ≤ V' t)
    (hspeed : ∀ t ∈ Set.Ioo a b, ‖ψ' t - ⟪ψ t, ψ' t⟫_ℂ • ψ t‖ ≤ V' t) :
    fubiniStudyAngle (ψ a) (ψ b) ≤ V b - V a := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [fubiniStudyAngle_self_of_norm_eq_one (hunit a ⟨le_rfl, le_rfl⟩), sub_self]
  -- Step 1: Set up the squared overlap u(s) = ‖⟪ψ a, ψ s⟫_ℂ‖ ^ 2, its derivative, and bounds.
  set z : ℝ → ℂ := fun s ↦ ⟪ψ a, ψ s⟫_ℂ
  set u : ℝ → ℝ := fun s ↦ ‖z s‖ ^ 2
  set u' : ℝ → ℝ := fun s ↦ 2 * (starRingEnd ℂ (z s) * ⟪ψ a, ψ' s⟫_ℂ).re
  have hψa : ‖ψ a‖ = 1 := hunit a ⟨le_rfl, hab_lt.le⟩
  have hψb : ‖ψ b‖ = 1 := hunit b ⟨hab_lt.le, le_rfl⟩
  have hu_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt u (u' s) s :=
    fun s hs ↦ hasDerivAt_sq_norm_inner_left (ψ a) hderiv hs
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt
  have hu_bounds : ∀ s ∈ Set.Icc a b, 0 ≤ u s ∧ u s ≤ 1 := by
    intro s hs
    have hle : ‖z s‖ ≤ 1 := by simpa [z, hψa, hunit s hs] using norm_inner_le_norm (ψ a) (ψ s)
    exact ⟨sq_nonneg _, by nlinarith [norm_nonneg (z s)]⟩
  have hua : u a = 1 := by
    change ‖⟪ψ a, ψ a⟫_ℂ‖ ^ 2 = 1
    rw [inner_self_eq_one_of_norm_eq_one hψa, norm_one, one_pow]
  -- Step 2: Bound |u'(t)| via orthogonal decomposition relative to ψ(t).
  have hu'_bound : ∀ t ∈ Set.Ioo a b, |u' t| ≤ 2 * Real.sqrt (u t * (1 - u t)) * V' t :=
    fun t ht ↦ abs_deriv_sq_norm_inner_le hunit hderiv hab_lt ht (hspeed t ht)
  -- Step 3: Apply the regularized MVT comparison for ε ∈ (0, 1 / 2).
  have hreg : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (1 / 2 : ℝ) * Real.arccos ((1 - 2 * ε) * (2 * u b - 1)) -
        (1 / 2 : ℝ) * Real.arccos ((1 - 2 * ε) * (2 * u a - 1)) ≤ V b - V a :=
    fun ε hε_pos hε_lt ↦ reg_fubiniStudyAngle_sub_le hab_lt hε_pos hε_lt hu_cont hu_deriv
      hu_bounds hu'_bound hV_cont hV_deriv hV'_nn
  -- Step 4: Pass to the limit ε → 0⁺ and identify F(0) = θ_FS(ψ a, ψ b).
  set F : ℝ → ℝ := fun ε ↦
    (1 / 2 : ℝ) * Real.arccos ((1 - 2 * ε) * (2 * u b - 1)) -
      (1 / 2 : ℝ) * Real.arccos ((1 - 2 * ε) * (2 * u a - 1))
  have hF_cont : Continuous F := by fun_prop
  set εseq : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1))
  have hseq_tendsto : Filter.Tendsto εseq Filter.atTop (nhds 0) := by
    simpa [εseq] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 3 : ℝ)
  have hF_seq : ∀ n : ℕ, F (εseq n) ≤ V b - V a := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    exact hreg (εseq n) (by positivity) (by dsimp [εseq]; linarith)
  have hF0_le : F 0 ≤ V b - V a :=
    le_of_tendsto (hF_cont.continuousAt.tendsto.comp hseq_tendsto)
      (Filter.Eventually.of_forall hF_seq)
  have hF0_eq : F 0 = fubiniStudyAngle (ψ a) (ψ b) := by
    dsimp [F]
    rw [hua]
    have h1 : (1 - 2 * (0 : ℝ)) * (2 * (1 : ℝ) - 1) = 1 := by norm_num
    have h2 : (1 - 2 * (0 : ℝ)) * (2 * u b - 1) = 2 * u b - 1 := by ring
    rw [h1, h2, Real.arccos_one, mul_zero, sub_zero]
    set α : ℝ := fubiniStudyAngle (ψ a) (ψ b)
    have hα_nn : 0 ≤ α := fubiniStudyAngle_nonneg (ψ a) (ψ b)
    have hα_le : α ≤ Real.pi / 2 := fubiniStudyAngle_le_pi_div_two (ψ a) (ψ b)
    have hzb_le : ‖z b‖ ≤ 1 := by simpa [z, hψa, hψb] using norm_inner_le_norm (ψ a) (ψ b)
    have hcos_α : Real.cos α = ‖z b‖ := by
      rw [show α = Real.arccos ‖z b‖ from fubiniStudyAngle_of_norm_eq_one hψa hψb]
      exact Real.cos_arccos (by linarith [norm_nonneg (z b)]) hzb_le
    rw [show 2 * u b - 1 = Real.cos (2 * α) by rw [Real.cos_two_mul, hcos_α],
      Real.arccos_cos (by linarith) (by linarith)]
    ring
  rwa [← hF0_eq]

/-- **Covariant-derivative Fubini–Study speed limit** (Anandan–Aharonov geometric bound): along any
differentiable curve $\psi : \mathbb{R} \to H$ of unit vectors on $[a, b]$ whose projective tangent
velocity $\|\psi'(t) - \langle \psi(t), \psi'(t) \rangle_{\mathbb{C}}\,\psi(t)\|$ is bounded by
$v \ge 0$, the Fubini–Study angle satisfies
$\theta_{\mathrm{FS}}(\psi(a), \psi(b)) \le v (b - a)$. -/
theorem fubiniStudyAngle_le_mul_of_hasDerivAt_unit {ψ ψ' : ℝ → H} {a b v : ℝ}
    (hab : a ≤ b) (hv : 0 ≤ v)
    (hunit : ∀ t ∈ Set.Icc a b, ‖ψ t‖ = 1)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt ψ (ψ' t) t)
    (hspeed : ∀ t ∈ Set.Icc a b, ‖ψ' t - ⟪ψ t, ψ' t⟫_ℂ • ψ t‖ ≤ v) :
    fubiniStudyAngle (ψ a) (ψ b) ≤ v * (b - a) := by
  have h := fubiniStudyAngle_le_sub_of_hasDerivAt_majorant (V := fun s ↦ v * s) (V' := fun _ ↦ v)
    hab hunit hderiv (continuous_const.mul continuous_id).continuousOn
    (fun t _ ↦ by simpa using (hasDerivAt_id t).const_mul v)
    (fun _ _ ↦ hv) (fun t ht ↦ hspeed t (Set.Ioo_subset_Icc_self ht))
  linarith

private lemma schrodinger_tangent_speed (A : H →L[ℂ] H) (ψ : H) {ħ : ℝ} (hħ : 0 < ħ) :
    ‖((-Complex.I / ħ : ℂ) • A ψ) - ⟪ψ, (-Complex.I / ħ : ℂ) • A ψ⟫_ℂ • ψ‖ =
      observableUncertainty A ψ / ħ := by
  set c : ℂ := -Complex.I / ħ
  have hfactor : c • A ψ - ⟪ψ, c • A ψ⟫_ℂ • ψ = c • (A ψ - ⟪ψ, A ψ⟫_ℂ • ψ) := by
    rw [inner_smul_right, smul_sub, mul_smul]
  have hc_norm : ‖c‖ = 1 / ħ := by simp [c, abs_of_pos hħ]
  rw [hfactor, norm_smul, hc_norm, observableUncertainty_def, one_div_mul_eq_div]

/-- **Uniform Mandelstam–Tamm quantum speed limit**: for any unit-norm solution of the
time-dependent Schrödinger equation $\psi'(t) = (-i / \hbar) A(t)\psi(t)$ on $[a, b]$ with
observable uncertainty $\Delta_{\psi(t)} A(t) \le E_{\max}$, one has
$\theta_{\mathrm{FS}}(\psi(a), \psi(b)) \le (E_{\max} / \hbar)(b - a)$. -/
theorem fubiniStudyAngle_le_mul_of_hasDerivAt {ψ : ℝ → H} {A : ℝ → H →L[ℂ] H}
    {a b ħ Emax : ℝ} (hab : a ≤ b) (hħ : 0 < ħ) (hE : 0 ≤ Emax)
    (hunit : ∀ t ∈ Set.Icc a b, ‖ψ t‖ = 1)
    (hschrod : ∀ t ∈ Set.Icc a b, HasDerivAt ψ (((-Complex.I / ħ) : ℂ) • A t (ψ t)) t)
    (hunc : ∀ t ∈ Set.Icc a b, observableUncertainty (A t) (ψ t) ≤ Emax) :
    fubiniStudyAngle (ψ a) (ψ b) ≤ (Emax / ħ) * (b - a) := by
  refine fubiniStudyAngle_le_mul_of_hasDerivAt_unit hab (div_nonneg hE hħ.le) hunit hschrod ?_
  intro t ht
  rw [schrodinger_tangent_speed (A t) (ψ t) hħ]
  exact div_le_div_of_nonneg_right (hunc t ht) hħ.le

/-- **Integral Mandelstam–Tamm quantum speed limit**: for any unit-norm solution of the
time-dependent Schrödinger equation $\psi'(t) = (-i / \hbar) A(t)\psi(t)$ on $[a, b]$ whose
instantaneous uncertainty $t \mapsto \Delta_{\psi(t)} A(t)$ is continuous on $[a, b]$, one has
$\theta_{\mathrm{FS}}(\psi(a), \psi(b)) \le
\int_a^b (\Delta_{\psi(t)} A(t) / \hbar)\,\mathrm{d}t$. -/
theorem fubiniStudyAngle_le_integral_of_hasDerivAt {ψ : ℝ → H} {A : ℝ → H →L[ℂ] H}
    {a b ħ : ℝ} (hab : a ≤ b) (hħ : 0 < ħ)
    (hunit : ∀ t ∈ Set.Icc a b, ‖ψ t‖ = 1)
    (hschrod : ∀ t ∈ Set.Icc a b, HasDerivAt ψ (((-Complex.I / ħ) : ℂ) • A t (ψ t)) t)
    (hcont : ContinuousOn (fun t ↦ observableUncertainty (A t) (ψ t)) (Set.Icc a b)) :
    fubiniStudyAngle (ψ a) (ψ b) ≤ ∫ t in a..b, observableUncertainty (A t) (ψ t) / ħ := by
  set f : ℝ → ℝ := fun t ↦ observableUncertainty (A t) (ψ t) / ħ
  have hf_cont : ContinuousOn f (Set.Icc a b) := hcont.div_const ħ
  set V : ℝ → ℝ := fun t ↦ ∫ s in a..t, f s
  have hV_cont : ContinuousOn V (Set.Icc a b) := by
    rw [← Set.uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hf_cont.intervalIntegrable_of_Icc hab) Set.left_mem_uIcc
  have hV_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt V (f t) t := by
    intro t ht
    have hint_at : IntervalIntegrable f MeasureTheory.volume a t :=
      (hf_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hcont_at : ContinuousAt f t :=
      (hf_cont t (Set.Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_hasDerivAt_right hint_at
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hf_cont.mono Set.Ioo_subset_Icc_self) t ht) hcont_at
  have hbound := fubiniStudyAngle_le_sub_of_hasDerivAt_majorant hab hunit hschrod hV_cont hV_deriv
    (fun t _ ↦ div_nonneg (observableUncertainty_nonneg (A t) (ψ t)) hħ.le)
    (fun t _ ↦ le_of_eq (schrodinger_tangent_speed (A t) (ψ t) hħ))
  simpa [V, intervalIntegral.integral_same] using hbound

/-- **Minimum orthogonalization time**: if $\psi$ evolves on $[0, \tau]$ under bounded operators
$A(t)$ satisfying $\|A(t)\| \le \hbar g$ ($\hbar > 0$, $g > 0$) and reaches an orthogonal state
$\langle \psi(0), \psi(\tau) \rangle_{\mathbb{C}} = 0$, then $\pi / (2 g) \le \tau$. -/
theorem orthogonal_time_ge_pi_div_two {ψ : ℝ → H} {A : ℝ → H →L[ℂ] H} {τ ħ g : ℝ}
    (hτ : 0 ≤ τ) (hħ : 0 < ħ) (hg : 0 < g)
    (hunit : ∀ t ∈ Set.Icc 0 τ, ‖ψ t‖ = 1)
    (hschrod : ∀ t ∈ Set.Icc 0 τ, HasDerivAt ψ (((-Complex.I / ħ) : ℂ) • A t (ψ t)) t)
    (hnorm : ∀ t ∈ Set.Icc 0 τ, ‖A t‖ ≤ ħ * g)
    (horth : ⟪ψ 0, ψ τ⟫_ℂ = 0) :
    Real.pi / (2 * g) ≤ τ := by
  have hunc : ∀ t ∈ Set.Icc 0 τ, observableUncertainty (A t) (ψ t) ≤ ħ * g :=
    fun t ht ↦ (observableUncertainty_le_norm (A t) (hunit t ht)).trans (hnorm t ht)
  have hqsl := fubiniStudyAngle_le_mul_of_hasDerivAt hτ hħ (by positivity) hunit hschrod hunc
  rw [fubiniStudyAngle_eq_pi_div_two_of_inner_eq_zero horth, sub_zero,
    mul_div_cancel_left₀ g hħ.ne'] at hqsl
  rw [div_le_iff₀ (by positivity : 0 < 2 * g)]
  linarith

/-! ### 4. Two-level Rabi geodesic saturation and separating witnesses -/

/-- The two-level Rabi geodesic $\gamma_{u, v, g}(t) = \cos(g t)\,u - i \sin(g t)\,v$ spanned by
vectors $u, v \in H$ at angular speed $g \in \mathbb{R}$. -/
noncomputable def rabiGeodesic (u v : H) (g t : ℝ) : H :=
  (Real.cos (g * t) : ℂ) • u - (Complex.I * Real.sin (g * t)) • v

/-- Definitional unfolding of `QuantumInformation.rabiGeodesic`. -/
theorem rabiGeodesic_def (u v : H) (g t : ℝ) :
    rabiGeodesic u v g t = (Real.cos (g * t) : ℂ) • u - (Complex.I * Real.sin (g * t)) • v := by
  rfl

/-- Evaluating `rabiGeodesic` at time $t = 0$ recovers the initial vector $u$. -/
@[simp, grind =]
theorem rabiGeodesic_zero_right (u v : H) (g : ℝ) : rabiGeodesic u v g 0 = u := by
  simp [rabiGeodesic_def]

/-- Evaluating `rabiGeodesic` at zero angular rate $g = 0$ recovers the initial vector $u$. -/
@[simp, grind =]
theorem rabiGeodesic_zero_left (u v : H) (t : ℝ) : rabiGeodesic u v 0 t = u := by
  simp [rabiGeodesic_def]

/-- Two-time inner product $\langle \gamma_{u, v, g}(t), \gamma_{u, v, g}(s) \rangle_{\mathbb{C}} =
\cos(g(s - t))$ along an orthonormal two-level Rabi geodesic. -/
theorem inner_rabiGeodesic {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    (g t s : ℝ) :
    ⟪rabiGeodesic u v g t, rabiGeodesic u v g s⟫_ℂ = (Real.cos (g * (s - t)) : ℂ) := by
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  rw [rabiGeodesic_def, rabiGeodesic_def, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hu, inner_self_eq_one_of_norm_eq_one hv, huv, hvu]
  simp only [mul_zero, mul_one, sub_zero, zero_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, neg_neg]
  have hI : Complex.I * (Real.sin (g * t) : ℂ) * (Complex.I * (Real.sin (g * s) : ℂ)) =
      -((Real.sin (g * t) : ℂ) * (Real.sin (g * s) : ℂ)) := by
    calc
      Complex.I * (Real.sin (g * t) : ℂ) * (Complex.I * (Real.sin (g * s) : ℂ))
          = Complex.I ^ 2 * ((Real.sin (g * t) : ℂ) * (Real.sin (g * s) : ℂ)) := by ring
      _ = -((Real.sin (g * t) : ℂ) * (Real.sin (g * s) : ℂ)) := by simp [Complex.I_sq]
  have htrig : Real.cos (g * (s - t)) =
      Real.cos (g * t) * Real.cos (g * s) + Real.sin (g * t) * Real.sin (g * s) := by
    rw [mul_sub, Real.cos_sub]; ring
  rw [hI, sub_neg_eq_add, htrig, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]

/-- Unit-norm preservation $\|\gamma_{u, v, g}(t)\| = 1$ along an orthonormal two-level Rabi
geodesic. -/
theorem norm_rabiGeodesic {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0)
    (g t : ℝ) :
    ‖rabiGeodesic u v g t‖ = 1 := by
  have hsq : ‖rabiGeodesic u v g t‖ ^ 2 = 1 := by
    rw [← re_inner_self_eq_norm_sq, inner_rabiGeodesic hu hv huv g t t, sub_self, mul_zero,
      Real.cos_zero, Complex.ofReal_one, Complex.one_re]
  nlinarith [norm_nonneg (rabiGeodesic u v g t)]

/-- Exact linear Fubini–Study growth $\theta_{\mathrm{FS}}(\gamma(t), \gamma(t + \delta t)) =
g\,\delta t$ along a Rabi geodesic up to angle $\pi / 2$. -/
theorem fubiniStudyAngle_rabiGeodesic_add {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0) {g δt : ℝ} (hg : 0 ≤ g) (hδt : 0 ≤ δt)
    (hle : g * δt ≤ Real.pi / 2) (t : ℝ) :
    fubiniStudyAngle (rabiGeodesic u v g t) (rabiGeodesic u v g (t + δt)) = g * δt := by
  rw [fubiniStudyAngle_of_norm_eq_one (norm_rabiGeodesic hu hv huv g t)
    (norm_rabiGeodesic hu hv huv g (t + δt)), inner_rabiGeodesic hu hv huv g t (t + δt),
    add_sub_cancel_left]
  have hcos_nn : 0 ≤ Real.cos (g * δt) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg hg hδt], hle⟩
  rw [Complex.norm_of_nonneg hcos_nn,
    Real.arccos_cos (mul_nonneg hg hδt) (by linarith [Real.pi_pos])]

/-- Instantaneous right-hand Fubini–Study speed $g$ along a Rabi geodesic for $g > 0$. -/
theorem hasDerivWithinAt_fubiniStudyAngle_rabiGeodesic {u v : H} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) {g : ℝ} (hg : 0 < g) (t : ℝ) :
    HasDerivWithinAt
      (fun s ↦ fubiniStudyAngle (rabiGeodesic u v g t) (rabiGeodesic u v g s))
      g (Set.Ici t) t := by
  have hlin : HasDerivWithinAt (fun s ↦ g * (s - t)) g (Set.Ici t) t := by
    simpa using (((hasDerivAt_id t).sub_const t).const_mul g).hasDerivWithinAt
  have hpos : 0 < Real.pi / (2 * g) := div_pos Real.pi_pos (by positivity)
  have hev : (fun s ↦ fubiniStudyAngle (rabiGeodesic u v g t) (rabiGeodesic u v g s)) =ᶠ[
      nhdsWithin t (Set.Ici t)] fun s ↦ g * (s - t) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t hpos))] with s hs_ge hs_lt
    have hδ_le : g * (s - t) ≤ Real.pi / 2 := by
      have hlt : s - t < Real.pi / (2 * g) := by linarith [Set.mem_Iio.mp hs_lt]
      have hmul : g * (s - t) < g * (Real.pi / (2 * g)) := mul_lt_mul_of_pos_left hlt hg
      have heq : g * (Real.pi / (2 * g)) = Real.pi / 2 := by field_simp [hg.ne']
      linarith
    simpa [add_sub_cancel] using
      fubiniStudyAngle_rabiGeodesic_add hu hv huv hg.le (sub_nonneg.mpr hs_ge) hδ_le t
  refine hlin.congr_of_eventuallyEq hev ?_
  simp [fubiniStudyAngle_self_of_norm_eq_one (norm_rabiGeodesic hu hv huv g t)]

/-- At the critical orthogonalization time $\tau = \pi / (2 g)$ ($g \ne 0$), the Rabi geodesic
reaches $(-i) v$. -/
theorem rabiGeodesic_at_pi_div_two_mul (u v : H) {g : ℝ} (hg : g ≠ 0) :
    rabiGeodesic u v g (Real.pi / (2 * g)) = (-Complex.I) • v := by
  have harg : g * (Real.pi / (2 * g)) = Real.pi / 2 := by field_simp [hg]
  rw [rabiGeodesic_def, harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [neg_smul]

/-- Exact orthogonalization
$\langle \gamma_{u, v, g}(0), \gamma_{u, v, g}(\pi / (2 g)) \rangle_{\mathbb{C}} = 0$ at
$\tau = \pi / (2 g)$ ($g \ne 0$) when $\langle u, v \rangle_{\mathbb{C}} = 0$. -/
theorem inner_rabiGeodesic_zero_pi_div_two_mul {u v : H} (huv : ⟪u, v⟫_ℂ = 0) {g : ℝ}
    (hg : g ≠ 0) :
    ⟪rabiGeodesic u v g 0, rabiGeodesic u v g (Real.pi / (2 * g))⟫_ℂ = 0 := by
  rw [rabiGeodesic_zero_right, rabiGeodesic_at_pi_div_two_mul u v hg, inner_smul_right, huv,
    mul_zero]

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` of two unit vectors with strictly intermediate
Fubini–Study angle $0 < \theta_{\mathrm{FS}}(\psi, \varphi) < \pi / 2$. -/
theorem exists_fubiniStudyAngle_pos_lt_pi_div_two :
    ∃ ψ φ : EuclideanSpace ℂ (Fin 2),
      ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧
        0 < fubiniStudyAngle ψ φ ∧ fubiniStudyAngle ψ φ < Real.pi / 2 := by
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  set e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := hon.1 0
  have he₁ : ‖e₁‖ = 1 := hon.1 1
  have horth : ⟪e₀, e₁⟫_ℂ = 0 := hon.2 (by decide)
  refine ⟨rabiGeodesic e₀ e₁ 1 0, rabiGeodesic e₀ e₁ 1 (Real.pi / 4),
    norm_rabiGeodesic he₀ he₁ horth 1 0, norm_rabiGeodesic he₀ he₁ horth 1 (Real.pi / 4), ?_⟩
  have hang : fubiniStudyAngle (rabiGeodesic e₀ e₁ 1 0) (rabiGeodesic e₀ e₁ 1 (Real.pi / 4)) =
      Real.pi / 4 := by
    simpa using fubiniStudyAngle_rabiGeodesic_add he₀ he₁ horth zero_le_one
      (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos]) 0
  rw [hang]
  exact ⟨by positivity, by linarith [Real.pi_pos]⟩

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` showing that the half-squared chordal overlap
deficit $\frac{1}{2}(1 - \|\langle \psi, \chi \rangle_{\mathbb{C}}\|^2)$ violates the triangle
inequality on unit vectors, whereas `fubiniStudyAngle` satisfies it. -/
theorem exists_chordalHalfSq_not_triangle :
    ∃ ψ φ χ : EuclideanSpace ℂ (Fin 2),
      ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖χ‖ = 1 ∧
        fubiniStudyAngle ψ χ ≤ fubiniStudyAngle ψ φ + fubiniStudyAngle φ χ ∧
        ¬ ((1 / 2 : ℝ) * (1 - ‖⟪ψ, χ⟫_ℂ‖ ^ 2) ≤
            (1 / 2 : ℝ) * (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) +
              (1 / 2 : ℝ) * (1 - ‖⟪φ, χ⟫_ℂ‖ ^ 2)) := by
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  set e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := hon.1 0
  have he₁ : ‖e₁‖ = 1 := hon.1 1
  have horth : ⟪e₀, e₁⟫_ℂ = 0 := hon.2 (by decide)
  set ψ : EuclideanSpace ℂ (Fin 2) := rabiGeodesic e₀ e₁ 1 0
  set φ : EuclideanSpace ℂ (Fin 2) := rabiGeodesic e₀ e₁ 1 (Real.pi / 6)
  set χ : EuclideanSpace ℂ (Fin 2) := rabiGeodesic e₀ e₁ 1 (Real.pi / 3)
  have hψ : ‖ψ‖ = 1 := norm_rabiGeodesic he₀ he₁ horth 1 0
  have hφ : ‖φ‖ = 1 := norm_rabiGeodesic he₀ he₁ horth 1 (Real.pi / 6)
  have hχ : ‖χ‖ = 1 := norm_rabiGeodesic he₀ he₁ horth 1 (Real.pi / 3)
  refine ⟨ψ, φ, χ, hψ, hφ, hχ, fubiniStudyAngle_triangle hψ hφ hχ, ?_⟩
  have h12 : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = 3 / 4 := by
    rw [inner_rabiGeodesic he₀ he₁ horth 1 0 (Real.pi / 6),
      show (1 : ℝ) * (Real.pi / 6 - 0) = Real.pi / 6 by ring, Real.cos_pi_div_six,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h23 : ‖⟪φ, χ⟫_ℂ‖ ^ 2 = 3 / 4 := by
    rw [inner_rabiGeodesic he₀ he₁ horth 1 (Real.pi / 6) (Real.pi / 3),
      show (1 : ℝ) * (Real.pi / 3 - Real.pi / 6) = Real.pi / 6 by ring, Real.cos_pi_div_six,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h13 : ‖⟪ψ, χ⟫_ℂ‖ ^ 2 = 1 / 4 := by
    rw [inner_rabiGeodesic he₀ he₁ horth 1 0 (Real.pi / 3),
      show (1 : ℝ) * (Real.pi / 3 - 0) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  rw [h12, h23, h13]
  norm_num

end QuantumInformation
