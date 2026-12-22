/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Planar Transverse Gauge, Magnetic Flux, and Angular Spectral Decomposition

Planar geometric, analytic, and spectral infrastructure for magnetic vector potentials in the
transverse (multipolar / Poincaré) gauge on `EuclideanSpace ℝ (Fin 2)`:
planar rotation `rotVec` and polar coordinates (`polarPoint`, `polarAngle`); total flux `totalFlux`,
lattice distance `fluxDist`, transverse potential `transversePotential`, polar profiles
(`polarAlpha`, `polarAlphaInf`, `discFlux`), self-similar rescaling `rescaledPotential`, and
Aharonov–Bohm limit `aharonovBohmPotential` (with ray-FTC faithfulness, polar flux recovery,
uniform Hardy bound, eventual equality off `0`, and uniform continuity in `s`); the 1D periodic
magnetic Poincaré inequality `periodic_magnetic_poincare` and complete orthonormal angular basis
`angularHilbertBasis` of `L²(0, 2π)`; and explicit radial tent witnesses (`radialTentField`,
`scaledRadialTentField`).

## Main declarations

* `MagneticSchrodinger.rotVec`, `MagneticSchrodinger.polarPoint`, `MagneticSchrodinger.polarAngle`:
  planar quarter-turn rotation and polar coordinate maps on `EuclideanSpace ℝ (Fin 2)`.
* `MagneticSchrodinger.totalFlux`, `MagneticSchrodinger.fluxDist`: total magnetic flux and its
  distance to `ℤ`.
* `MagneticSchrodinger.transversePotential`, `MagneticSchrodinger.polarAlpha`,
  `MagneticSchrodinger.polarAlphaInf`, `MagneticSchrodinger.discFlux`,
  `MagneticSchrodinger.rescaledPotential`, `MagneticSchrodinger.aharonovBohmPotential`:
  transverse-gauge potential, polar flux profiles, rescaled family, and Aharonov–Bohm limit.
* `MagneticSchrodinger.eq_zero_of_transversePotential_eq_zero`,
  `MagneticSchrodinger.average_polarAlphaInf_eq_totalFlux`,
  `MagneticSchrodinger.exists_rescaledPotential_hardy_bound`,
  `MagneticSchrodinger.rescaledPotential_eventually_eq_aharonovBohm`,
  `MagneticSchrodinger.rescaledPotential_uniformContinuous_in_time`.
* `MagneticSchrodinger.periodic_magnetic_poincare`, `MagneticSchrodinger.angularEigenfun`,
  `MagneticSchrodinger.angularEigenfunLp`, `MagneticSchrodinger.angularHilbertBasis`.
* `MagneticSchrodinger.radialTentField`, `MagneticSchrodinger.scaledRadialTentField`,
  `MagneticSchrodinger.exists_compactSupport_fluxDist_witnesses`.

## References

* Jean-Pierre Gazeau, Tomoi Koide, Romain Murenzi, Aidan Zlotak, *A purely geometrical
  Aharonov-Bohm effect*, arXiv:2412.13919 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Real InnerProductSpace ComplexConjugate ENNReal

namespace MagneticSchrodinger

/-! ### Planar geometry and polar coordinates -/

/-- Counterclockwise quarter-turn rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `ℝ²`. -/
def rotVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 1), x 0]

theorem rotVec_def (x : EuclideanSpace ℝ (Fin 2)) : rotVec x = WithLp.toLp 2 ![-(x 1), x 0] := rfl

@[simp] theorem rotVec_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rotVec x 0 = -x 1 := rfl

@[simp] theorem rotVec_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rotVec x 1 = x 0 := rfl

@[simp] theorem rotVec_zero : rotVec 0 = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem rotVec_neg (x : EuclideanSpace ℝ (Fin 2)) : rotVec (-x) = -rotVec x := by
  ext i; fin_cases i <;> simp

@[simp] theorem rotVec_add (x y : EuclideanSpace ℝ (Fin 2)) :
    rotVec (x + y) = rotVec x + rotVec y := by
  ext i; fin_cases i <;> simp [neg_add_rev, add_comm]

@[simp] theorem rotVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotVec (c • x) = c • rotVec x := by ext i; fin_cases i <;> simp

@[simp] theorem rotVec_rotVec (x : EuclideanSpace ℝ (Fin 2)) : rotVec (rotVec x) = -x := by
  ext i; fin_cases i <;> simp

@[simp] theorem inner_self_rotVec (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rotVec x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp] theorem inner_rotVec_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪rotVec x, x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_rotVec]

@[simp] theorem norm_rotVec (x : EuclideanSpace ℝ (Fin 2)) : ‖rotVec x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_comm]

@[simp] theorem rotVec_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) : rotVec x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_rotVec, norm_eq_zero]

/-- `rotVec` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_rotVec : Continuous rotVec := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
  · exact (EuclideanSpace.proj (0 : Fin 2)).continuous

/-- Polar-to-Cartesian map `(r, θ) ↦ (r cos θ, r sin θ)` on `ℝ²`. -/
def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

theorem polarPoint_def (r θ : ℝ) :
    polarPoint r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := rfl

@[simp] theorem polarPoint_apply_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := rfl

@[simp] theorem polarPoint_apply_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := rfl

@[simp] theorem polarPoint_zero_left (θ : ℝ) : polarPoint 0 θ = 0 := by ext i; fin_cases i <;> simp

theorem smul_polarPoint (c r θ : ℝ) : c • polarPoint r θ = polarPoint (c * r) θ := by
  ext i; fin_cases i <;> simp [mul_assoc]

theorem norm_polarPoint_abs (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [polarPoint_apply_zero, polarPoint_apply_one, Real.norm_eq_abs, sq_abs]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
    nlinarith [Real.cos_sq_add_sin_sq θ], Real.sqrt_sq_eq_abs]

/-- Norm of `polarPoint r θ` for `r ≥ 0`. -/
theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  rw [norm_polarPoint_abs, abs_of_nonneg hr]

/-- Quarter-turn rotation of `polarPoint r θ` shifts the angle by `π / 2`. -/
theorem rotVec_polarPoint (r θ : ℝ) : rotVec (polarPoint r θ) = polarPoint r (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- `polarPoint r` is `2π`-periodic in the angle `θ`. -/
theorem polarPoint_add_two_pi (r θ : ℝ) : polarPoint r (θ + 2 * Real.pi) = polarPoint r θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Joint continuity of `(r, θ) ↦ polarPoint r θ`. -/
theorem continuous_polarPoint : Continuous (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
  · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)

/-- Canonical polar angle in `(-π, π]` via `Complex.arg`. -/
def polarAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)

theorem polarAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle x = Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) := rfl

/-- Polar reconstruction `polarPoint ‖x‖ (polarAngle x) = x` for every `x ∈ ℝ²`. -/
theorem polarPoint_norm_polarAngle (x : EuclideanSpace ℝ (Fin 2)) :
    polarPoint ‖x‖ (polarAngle x) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · let z : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
    have hz_norm : ‖z‖ = ‖x‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [z, sq]
    have hz_ne : z ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (by rw [← hz_norm, h0, norm_zero]))
    ext i; fin_cases i
    · simp only [Fin.zero_eta, polarPoint_apply_zero, polarAngle_def, ← hz_norm]
      change ‖z‖ * Real.cos z.arg = x 0
      rw [Complex.cos_arg hz_ne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]; simp [z]
    · simp only [Fin.mk_one, polarPoint_apply_one, polarAngle_def, ← hz_norm]
      change ‖z‖ * Real.sin z.arg = x 1
      rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]; simp [z]

/-- Positive radial scaling preserves `polarAngle`. -/
theorem polarAngle_smul_pos {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle (c • x) = polarAngle x := by
  rw [polarAngle_def, polarAngle_def]
  have h : ((c • x) 0 : ℂ) + ((c • x) 1 : ℂ) * Complex.I =
      ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) * (c : ℂ) := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  rw [h, Complex.arg_mul_ofReal _ hc]

/-! ### Magnetic flux and distance to the flux-quantum lattice -/

/-- Total magnetic flux `Φ_B = (2π)⁻¹ ∫_{ℝ²} B(x) dx`. -/
def totalFlux (B : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ x, B x

theorem totalFlux_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalFlux B = (2 * Real.pi)⁻¹ * ∫ x, B x := rfl

@[simp] theorem totalFlux_zero : totalFlux 0 = 0 := by simp [totalFlux_def]

/-- Linearity of `totalFlux` under scalar multiplication. -/
theorem totalFlux_smul (c : ℝ) (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalFlux (c • B) = c * totalFlux B := by
  rw [totalFlux_def, totalFlux_def,
    show (∫ x, (c • B) x) = c * ∫ x, B x by
      simpa [Pi.smul_apply, smul_eq_mul] using MeasureTheory.integral_const_mul c B]
  ring

/-- Distance `β = dist(Φ_B, ℤ)` from the total magnetic flux to the integer flux-quantum lattice. -/
def fluxDist (B : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Metric.infDist (totalFlux B) (Set.range (Int.cast : ℤ → ℝ))

theorem fluxDist_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fluxDist B = Metric.infDist (totalFlux B) (Set.range (Int.cast : ℤ → ℝ)) := rfl

private theorem infDist_range_intCast_eq (x : ℝ) :
    Metric.infDist x (Set.range (Int.cast : ℤ → ℝ)) = |x - (round x : ℝ)| := by
  have hne : (Set.range (Int.cast : ℤ → ℝ)).Nonempty := ⟨0, 0, by simp⟩
  have hmem : ((round x : ℤ) : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨round x, rfl⟩
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hmem).trans_eq (Real.dist_eq _ _)) ?_
  rw [Metric.le_infDist hne]
  rintro _ ⟨n, rfl⟩
  rw [Real.dist_eq]
  by_cases hn : n = round x
  · subst hn; exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (n : ℝ)| := by
      have habs : (1 : ℤ) ≤ |round x - n| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hn))
      simpa [Int.cast_abs, Int.cast_sub] using (by exact_mod_cast habs : ((1 : ℤ) : ℝ) ≤ _)
    have htri : |(round x : ℝ) - (n : ℝ)| ≤ |x - (round x : ℝ)| + |x - (n : ℝ)| := by
      simpa [abs_sub_comm (round x : ℝ) x] using abs_sub_le (round x : ℝ) x (n : ℝ)
    linarith [abs_sub_round x]

private theorem infDist_range_intCast_le_abs_add_int (x : ℝ) (m : ℤ) :
    Metric.infDist x (Set.range (Int.cast : ℤ → ℝ)) ≤ |(m : ℝ) + x| := by
  have hmem : ((-m : ℤ) : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨-m, rfl⟩
  have h := Metric.infDist_le_dist_of_mem (x := x) hmem
  rwa [Real.dist_eq, Int.cast_neg, sub_neg_eq_add, add_comm] at h

/-- `fluxDist B` equals `|totalFlux B - round (totalFlux B)|`. -/
theorem fluxDist_eq_abs_sub_round (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fluxDist B = |totalFlux B - (round (totalFlux B) : ℝ)| :=
  infDist_range_intCast_eq (totalFlux B)

/-- `fluxDist B` is nonnegative. -/
theorem fluxDist_nonneg (B : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ fluxDist B :=
  Metric.infDist_nonneg

/-- `fluxDist B` never exceeds `1 / 2`. -/
theorem fluxDist_le_half (B : EuclideanSpace ℝ (Fin 2) → ℝ) : fluxDist B ≤ 1 / 2 := by
  rw [fluxDist_eq_abs_sub_round]; exact abs_sub_round (totalFlux B)

/-- Every shifted flux magnitude `|m + totalFlux B|` (`m ∈ ℤ`) bounds `fluxDist B` above. -/
theorem fluxDist_le_abs_add_int (B : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℤ) :
    fluxDist B ≤ |(m : ℝ) + totalFlux B| :=
  infDist_range_intCast_le_abs_add_int (totalFlux B) m

/-- `fluxDist B = 0` iff `totalFlux B` is an integer. -/
theorem fluxDist_eq_zero_iff (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fluxDist B = 0 ↔ ∃ n : ℤ, totalFlux B = n := by
  rw [fluxDist_eq_abs_sub_round, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ ⟨round (totalFlux B), h⟩, fun ⟨n, hn⟩ ↦ by rw [hn, round_intCast]⟩

/-- `0 < fluxDist B` iff `totalFlux B` avoids all integer flux quanta. -/
theorem fluxDist_pos_iff (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 < fluxDist B ↔ ∀ n : ℤ, totalFlux B ≠ n := by
  rw [lt_iff_le_and_ne, and_iff_right (fluxDist_nonneg B), ne_comm,
    ne_eq, fluxDist_eq_zero_iff, not_exists]

@[simp] theorem fluxDist_zero : fluxDist 0 = 0 := (fluxDist_eq_zero_iff 0).mpr ⟨0, by simp⟩

/-! ### Transverse gauge potential, polar flux profile, rescaling, and Aharonov–Bohm limit -/

/-- Transverse (multipolar) gauge magnetic potential
`A(x) = (∫₀¹ B(τ x) τ dτ) (-x₁, x₀)`. -/
def transversePotential (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (∫ τ in (0 : ℝ)..1, B (τ • x) * τ) • rotVec x

theorem transversePotential_def (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    transversePotential B x = (∫ τ in (0 : ℝ)..1, B (τ • x) * τ) • rotVec x := rfl

/-- Radial-angular magnetic flux profile `α(r, θ) = ∫₀ʳ B(τ cos θ, τ sin θ) τ dτ`. -/
def polarAlpha (B : EuclideanSpace ℝ (Fin 2) → ℝ) (r θ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..r, B (polarPoint τ θ) * τ

theorem polarAlpha_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) (r θ : ℝ) :
    polarAlpha B r θ = ∫ τ in (0 : ℝ)..r, B (polarPoint τ θ) * τ := rfl

/-- Asymptotic angular flux profile `α_∞(θ) = ∫₀^∞ B(τ cos θ, τ sin θ) τ dτ`. -/
def polarAlphaInf (B : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), B (polarPoint τ θ) * τ

theorem polarAlphaInf_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    polarAlphaInf B θ = ∫ τ in Set.Ioi (0 : ℝ), B (polarPoint τ θ) * τ := rfl

/-- Magnetic flux through the disc of radius `r`:
`Φ(r) = (2π)⁻¹ ∫₀^{2π} α(r, θ) dθ`. -/
def discFlux (B : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAlpha B r θ

theorem discFlux_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    discFlux B r = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAlpha B r θ := rfl

/-- Self-similarly rescaled transverse potential `A_s(y) = e^{s/2} A(e^{s/2} y)`. -/
def rescaledPotential (B : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (s / 2) • transversePotential B (Real.exp (s / 2) • y)

theorem rescaledPotential_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    rescaledPotential B s y =
      Real.exp (s / 2) • transversePotential B (Real.exp (s / 2) • y) := rfl

/-- Singular Aharonov–Bohm limit potential in the transverse gauge:
`A_∞(y) = (α_∞(θ) / ‖y‖²) (-y₁, y₀)` for `y ≠ 0`, and `0` at `y = 0`. -/
def aharonovBohmPotential (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if y = 0 then 0 else (polarAlphaInf B (polarAngle y) / ‖y‖ ^ 2) • rotVec y

theorem aharonovBohmPotential_def (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    aharonovBohmPotential B y =
      if y = 0 then 0 else (polarAlphaInf B (polarAngle y) / ‖y‖ ^ 2) • rotVec y := rfl

@[simp] theorem transversePotential_zero (x : EuclideanSpace ℝ (Fin 2)) :
    transversePotential 0 x = 0 := by simp [transversePotential_def]

@[simp] theorem transversePotential_at_zero (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    transversePotential B 0 = 0 := by simp [transversePotential_def]

@[simp] theorem polarAlpha_zero (r θ : ℝ) : polarAlpha 0 r θ = 0 := by simp [polarAlpha_def]

@[simp] theorem polarAlpha_zero_radius (B : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : ℝ) :
    polarAlpha B 0 θ = 0 := by simp [polarAlpha_def]

@[simp] theorem polarAlphaInf_zero (θ : ℝ) : polarAlphaInf 0 θ = 0 := by simp [polarAlphaInf_def]

@[simp] theorem discFlux_zero (r : ℝ) : discFlux 0 r = 0 := by simp [discFlux_def]

@[simp] theorem rescaledPotential_zero (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rescaledPotential 0 s y = 0 := by simp [rescaledPotential_def]

@[simp] theorem rescaledPotential_at_zero (B : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) :
    rescaledPotential B s 0 = 0 := by simp [rescaledPotential_def]

@[simp] theorem aharonovBohmPotential_zero (y : EuclideanSpace ℝ (Fin 2)) :
    aharonovBohmPotential 0 y = 0 := by simp [aharonovBohmPotential_def]

@[simp] theorem aharonovBohmPotential_at_zero (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    aharonovBohmPotential B 0 = 0 := by simp [aharonovBohmPotential_def]

@[simp] theorem inner_self_transversePotential (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, transversePotential B x⟫_ℝ = 0 := by
  rw [transversePotential_def, real_inner_smul_right, inner_self_rotVec, mul_zero]

@[simp] theorem inner_self_rescaledPotential (B : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ⟪y, rescaledPotential B s y⟫_ℝ = 0 := by
  rw [rescaledPotential_def, transversePotential_def, rotVec_smul, smul_smul, smul_smul,
    real_inner_smul_right, inner_self_rotVec, mul_zero]

@[simp] theorem inner_self_aharonovBohmPotential (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ⟪y, aharonovBohmPotential B y⟫_ℝ = 0 := by
  rw [aharonovBohmPotential_def]; split_ifs <;> simp [real_inner_smul_right]

/-- `polarAlpha B r` is `2π`-periodic in the angle `θ`. -/
theorem polarAlpha_periodic (B : EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ) :
    Function.Periodic (polarAlpha B r) (2 * Real.pi) :=
  fun θ ↦ by simp only [polarAlpha_def, polarPoint_add_two_pi]

/-- `polarAlphaInf B` is `2π`-periodic in the angle `θ`. -/
theorem polarAlphaInf_periodic (B : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Function.Periodic (polarAlphaInf B) (2 * Real.pi) :=
  fun θ ↦ by simp only [polarAlphaInf_def, polarPoint_add_two_pi]

private theorem ray_integral_scale (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    r ^ 2 * ∫ τ in (0 : ℝ)..1, B ((τ * r) • x) * τ = ∫ u in (0 : ℝ)..r, B (u • x) * u := by
  by_cases hr : r = 0
  · subst hr; simp
  · have h1 : (∫ u in (0 : ℝ)..r, B (u • x) * u) =
        r • ∫ τ in (0 : ℝ)..1, B ((τ * r) • x) * (τ * r) := by
      simpa [zero_mul, one_mul] using (intervalIntegral.smul_integral_comp_mul_right
        (fun u ↦ B (u • x) * u) r (a := (0 : ℝ)) (b := 1)).symm
    rw [h1, smul_eq_mul, show (fun τ : ℝ ↦ B ((τ * r) • x) * (τ * r)) =
      fun τ ↦ r * (B ((τ * r) • x) * τ) by ext τ; ring, intervalIntegral.integral_const_mul]
    ring

/-- Faithfulness of the transverse gauge: a continuous magnetic field with vanishing transverse
potential vanishes identically. -/
theorem eq_zero_of_transversePotential_eq_zero {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hA : transversePotential B = 0) : B = 0 := by
  have hne : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → B x = 0 := fun x hx ↦ by
    let F : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, B (u • x) * u
    have hF_zero : ∀ r : ℝ, 0 < r → F r = 0 := fun r hr ↦ by
      have hAr := congrFun hA (r • x)
      rw [Pi.zero_apply, transversePotential_def, smul_eq_zero] at hAr
      have hint := hAr.resolve_right (mt (rotVec_eq_zero_iff _).mp (smul_ne_zero hr.ne' hx))
      simp only [smul_smul] at hint
      change ∫ u in (0 : ℝ)..r, B (u • x) * u = 0
      rw [← ray_integral_scale B x r, hint, mul_zero]
    have hcont : Continuous (fun u : ℝ ↦ B (u • x) * u) :=
      (hB.comp (continuous_id.smul continuous_const)).mul continuous_id
    have hderiv : HasDerivAt F (B ((1 : ℝ) • x) * 1) 1 :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 1)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 1)) hcont.continuousAt
    have hzero_deriv : HasDerivAt F 0 1 :=
      (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr using hF_zero r hr
    simpa using hderiv.unique hzero_deriv
  ext x
  by_cases hx : x = 0
  · subst hx
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont_r : Continuous fun r : ℝ ↦ polarPoint r 0 :=
      continuous_polarPoint.comp (continuous_id.prodMk continuous_const)
    have hlim : Tendsto (fun n : ℕ ↦ polarPoint (((n : ℝ) + 1)⁻¹) 0) atTop (𝓝 0) := by
      simpa only [Function.comp_def, polarPoint_zero_left] using (hcont_r.tendsto 0).comp hinv
    have hB_lim : Tendsto (fun n : ℕ ↦ B (polarPoint (((n : ℝ) + 1)⁻¹) 0)) atTop (𝓝 (B 0)) :=
      (hB.tendsto 0).comp hlim
    rw [show (fun n : ℕ ↦ B (polarPoint (((n : ℝ) + 1)⁻¹) 0)) = fun _ ↦ 0 by
      ext n; apply hne; rw [← norm_ne_zero_iff, norm_polarPoint (by positivity)]; positivity]
      at hB_lim
    exact tendsto_nhds_unique hB_lim tendsto_const_nhds
  · exact hne x hx

/-- Polar-coordinate expression of `transversePotential B` at any nonzero `x ∈ ℝ²`. -/
theorem transversePotential_eq_polar (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    transversePotential B x = (polarAlpha B ‖x‖ (polarAngle x) / ‖x‖ ^ 2) • rotVec x := by
  rw [transversePotential_def, polarAlpha_def]; congr 1
  have hsc := ray_integral_scale B (polarPoint 1 (polarAngle x)) ‖x‖
  have hx_eq : ‖x‖ • polarPoint 1 (polarAngle x) = x := by
    rw [smul_polarPoint, mul_one, polarPoint_norm_polarAngle]
  have h1 : (∫ τ in (0 : ℝ)..1, B ((τ * ‖x‖) • polarPoint 1 (polarAngle x)) * τ) =
      ∫ τ in (0 : ℝ)..1, B (τ • x) * τ := by congr 1; ext τ; rw [mul_smul, hx_eq]
  have h2 : (∫ u in (0 : ℝ)..‖x‖, B (u • polarPoint 1 (polarAngle x)) * u) =
      ∫ u in (0 : ℝ)..‖x‖, B (polarPoint u (polarAngle x)) * u := by
    congr 1; ext u; rw [smul_polarPoint, mul_one]
  rw [h1, h2] at hsc
  exact (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).mpr (by linarith)

/-- Polar-coordinate formula for `transversePotential B` at `polarPoint r θ` (`r > 0`). -/
theorem transversePotential_polarPoint (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    transversePotential B (polarPoint r θ) =
      (polarAlpha B r θ / r) • rotVec (polarPoint 1 θ) := by
  rw [transversePotential_def, polarAlpha_def]
  have hsc := ray_integral_scale B (polarPoint 1 θ) r
  have h1 : (∫ τ in (0 : ℝ)..1, B ((τ * r) • polarPoint 1 θ) * τ) =
      ∫ τ in (0 : ℝ)..1, B (τ • polarPoint r θ) * τ := by
    congr 1; ext τ; rw [smul_polarPoint, smul_polarPoint, mul_one]
  have h2 : (∫ u in (0 : ℝ)..r, B (u • polarPoint 1 θ) * u) =
      ∫ u in (0 : ℝ)..r, B (polarPoint u θ) * u := by
    congr 1; ext u; rw [smul_polarPoint, mul_one]
  rw [h1, h2] at hsc
  rw [show rotVec (polarPoint r θ) = r • rotVec (polarPoint 1 θ) by
    rw [← rotVec_smul, smul_polarPoint, mul_one], smul_smul]
  congr 1
  rw [(eq_div_iff (pow_ne_zero 2 hr.ne')).mpr (by linarith :
    (∫ τ in (0 : ℝ)..1, B (τ • polarPoint r θ) * τ) * r ^ 2 =
      ∫ u in (0 : ℝ)..r, B (polarPoint u θ) * u)]
  field_simp [hr.ne']

/-- Polar-coordinate expression of `rescaledPotential B s y` for `y ≠ 0`. -/
theorem rescaledPotential_eq_polar (B : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    rescaledPotential B s y =
      (polarAlpha B (Real.exp (s / 2) * ‖y‖) (polarAngle y) / ‖y‖ ^ 2) • rotVec y := by
  have hexp : 0 < Real.exp (s / 2) := Real.exp_pos (s / 2)
  rw [rescaledPotential_def, transversePotential_eq_polar B (smul_ne_zero hexp.ne' hy),
    norm_smul, Real.norm_of_nonneg hexp.le, polarAngle_smul_pos hexp y,
    rotVec_smul, smul_smul, smul_smul]
  congr 1; field_simp [hexp.ne', norm_ne_zero_iff.mpr hy]

/-- Continuity of `transversePotential B` for continuous `B`. -/
theorem continuous_transversePotential {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) : Continuous (transversePotential B) := by
  have hfun : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ B (p.2 • p.1) * p.2 :=
    (hB.comp (continuous_snd.smul continuous_fst)).mul continuous_snd
  have hint : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ τ in (0 : ℝ)..1, B (τ • x) * τ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfun 0 1
  exact hint.smul continuous_rotVec

/-- Joint continuity of `(r, θ) ↦ polarAlpha B r θ` for continuous `B`. -/
theorem continuous_polarAlpha {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) : Continuous (fun p : ℝ × ℝ ↦ polarAlpha B p.1 p.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    ((hB.comp (continuous_polarPoint.comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).mul continuous_snd)
    continuous_fst

/-- Compact-support cutoff radius: `B x = 0` whenever `R ≤ ‖x‖`. -/
theorem exists_support_radius {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hsupp : HasCompactSupport B) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → B x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max R₀ 0 + 1, by positivity, fun x hx ↦ by_contra fun hBx ↦ ?_⟩
  have hle : ‖x‖ ≤ R₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ (subset_tsupport B hBx)
  linarith [le_max_left R₀ 0]

/-- Beyond a support cutoff radius `R > 0`, `polarAlpha B r θ` stabilizes to `polarAlphaInf B θ`. -/
theorem polarAlpha_eq_polarAlphaInf_of_support_radius {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : ℝ} (hR : 0 < R) (hvan : ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → B x = 0)
    {r : ℝ} (hr : R ≤ r) (θ : ℝ) : polarAlpha B r θ = polarAlphaInf B θ := by
  rw [polarAlpha_def, polarAlphaInf_def, intervalIntegral.integral_of_le (by linarith)]
  refine (MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_Ioi.nullMeasurableSet Set.Ioc_subset_Ioi_self ?_).symm
  filter_upwards with τ hτ
  have hlt : r < τ := not_le.mp fun hle ↦ hτ.2 ⟨hτ.1, hle⟩
  rw [hvan _ (by rw [norm_polarPoint (by linarith)]; linarith), zero_mul]

/-- Continuity of `polarAlphaInf B` for continuous compactly supported `B`. -/
theorem continuous_polarAlphaInf {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) : Continuous (polarAlphaInf B) := by
  obtain ⟨R, hR, hvan⟩ := exists_support_radius hsupp
  rw [show polarAlphaInf B = fun θ ↦ polarAlpha B R θ from
    funext fun θ ↦ (polarAlpha_eq_polarAlphaInf_of_support_radius hR hvan le_rfl θ).symm]
  exact (continuous_polarAlpha hB).comp (continuous_const.prodMk continuous_id)

/-- The angular average of `polarAlphaInf B` equals `totalFlux B`. -/
theorem average_polarAlphaInf_eq_totalFlux {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAlphaInf B θ = totalFlux B := by
  rw [totalFlux_def]; congr 1
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let f : ℝ × ℝ → ℝ := fun p ↦ B (WithLp.toLp 2 ![p.1, p.2])
  have hf_comp : f ∘ e = B := by
    ext x; simp only [Function.comp_apply, f, e]; congr 1; ext i; fin_cases i <;> rfl
  have hplane : ∫ x, B x = ∫ p : ℝ × ℝ, f p :=
    hf_comp ▸ he_mp.integral_comp e.measurableEmbedding f
  have hpolar : ∫ p : ℝ × ℝ, f p = ∫ p in polarCoord.target, B (polarPoint p.1 p.2) * p.1 := by
    rw [← integral_comp_polarCoord_symm]
    refine MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ ↦ ?_
    simp only [smul_eq_mul, f, polarCoord_symm_apply, polarPoint_def, mul_comm]
  obtain ⟨R, _, hvan⟩ := exists_support_radius hsupp
  let g : ℝ × ℝ → ℝ := fun p ↦ B (polarPoint p.1 p.2) * p.1
  have hcont_g : Continuous g := (hB.comp continuous_polarPoint).mul continuous_fst
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hint_prod : IntegrableOn g S volume := by
    rw [← MeasureTheory.integrable_indicator_iff hS_meas]
    have hbox : IntegrableOn g (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-Real.pi) Real.pi) volume :=
      hcont_g.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine ((MeasureTheory.integrable_indicator_iff
      (measurableSet_Icc.prod measurableSet_Icc)).mpr hbox).mono
      (hcont_g.aestronglyMeasurable.indicator hS_meas) (ae_of_all _ fun p ↦ ?_)
    by_cases hpS : p ∈ S
    · rw [Set.indicator_of_mem hpS]
      by_cases hpR : p.1 ≤ R
      · have hpK : p ∈ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-Real.pi) Real.pi :=
          ⟨⟨hpS.1.le, hpR⟩, Set.Ioo_subset_Icc_self hpS.2⟩
        rw [Set.indicator_of_mem hpK]
      · have hnorm : R ≤ ‖polarPoint p.1 p.2‖ := by
          rw [norm_polarPoint hpS.1.le]; linarith [not_le.mp hpR]
        simp [g, hvan _ hnorm]
    · simp [Set.indicator_of_notMem hpS]
  have hfub : ∫ p in polarCoord.target, g p =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, polarAlphaInf B θ := by
    change ∫ p in S, g p = _
    rw [Measure.volume_eq_prod, ← MeasureTheory.setIntegral_prod_swap]
    have hswap : IntegrableOn (fun z : ℝ × ℝ ↦ g z.swap)
        (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hint_prod.swap
    rw [MeasureTheory.setIntegral_prod (fun z : ℝ × ℝ ↦ g z.swap) hswap]; rfl
  have hper_int : ∫ θ in Set.Ioo (-Real.pi) Real.pi, polarAlphaInf B θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), polarAlphaInf B θ := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      (polarAlphaInf_periodic B).intervalIntegral_add_eq (-Real.pi) 0
  rw [hplane, hpolar, ← hper_int, ← hfub]

/-- For `r ≥ R` (where `B` vanishes outside radius `R > 0`), `discFlux B r = totalFlux B`. -/
theorem discFlux_eq_totalFlux_of_support_radius {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) {R : ℝ} (hR : 0 < R)
    (hvan : ∀ x : EuclideanSpace ℝ (Fin 2), R ≤ ‖x‖ → B x = 0) {r : ℝ} (hr : R ≤ r) :
    discFlux B r = totalFlux B := by
  rw [discFlux_def, ← average_polarAlphaInf_eq_totalFlux hB hsupp]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦
    polarAlpha_eq_polarAlphaInf_of_support_radius hR hvan hr θ

/-- Eventually in `r`, `discFlux B r = totalFlux B`. -/
theorem exists_discFlux_eq_totalFlux {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → discFlux B r = totalFlux B := by
  obtain ⟨R, hR, hvan⟩ := exists_support_radius hsupp
  exact ⟨R, hR, fun r hr ↦ discFlux_eq_totalFlux_of_support_radius hB hsupp hR hvan hr⟩

/-! ### Uniform bounds, rescaled Hardy estimate, and Aharonov–Bohm convergence -/

/-- A continuous compactly supported magnetic field is uniformly bounded on `ℝ²`. -/
theorem exists_abs_le_of_compactSupport {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin 2), |B x| ≤ M := by
  obtain ⟨R, _, hvan⟩ := exists_support_radius hsupp
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).bddAbove_image
    hB.norm.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hC ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩).trans
      (le_max_left C 0)
  · rw [hvan x (not_le.mp hx).le, abs_zero]; exact le_max_right C 0

private theorem polarAlpha_neg_radius (B : EuclideanSpace ℝ (Fin 2) → ℝ) (r θ : ℝ) :
    polarAlpha B (-r) θ = polarAlpha B r (θ + Real.pi) := by
  rw [polarAlpha_def, polarAlpha_def]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun τ ↦ B (polarPoint τ θ) * τ) (a := (0 : ℝ)) (b := r)
  simp only [neg_zero] at hcomp
  rw [intervalIntegral.integral_symm (-r) 0, ← hcomp, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show polarPoint (-u) θ = polarPoint u (θ + Real.pi) by
    ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]]; ring

/-- Quadratic radial bound `|polarAlpha B r θ| ≤ (r ^ 2 / 2) * M` from `|B| ≤ M`. -/
theorem abs_polarAlpha_le {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {M : ℝ} (hbound : ∀ x : EuclideanSpace ℝ (Fin 2), |B x| ≤ M) (r θ : ℝ) :
    |polarAlpha B r θ| ≤ r ^ 2 / 2 * M := by
  have haux : ∀ ρ θ' : ℝ, 0 ≤ ρ → |polarAlpha B ρ θ'| ≤ ρ ^ 2 / 2 * M := fun ρ θ' hρ ↦ by
    rw [polarAlpha_def, ← Real.norm_eq_abs]
    have hgi : IntervalIntegrable (fun τ : ℝ ↦ M * τ) volume 0 ρ :=
      ((continuous_const.mul continuous_id) : Continuous fun τ : ℝ ↦ M * τ).intervalIntegrable 0 ρ
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ B (polarPoint τ θ') * τ) (g := fun τ ↦ M * τ) hρ
      (ae_of_all _ fun τ hτ ↦ ?_) hgi).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_id]; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ.1.le]
    exact mul_le_mul_of_nonneg_right (hbound _) hτ.1.le
  by_cases hr : 0 ≤ r
  · exact haux r θ hr
  · rw [show polarAlpha B r θ = polarAlpha B (-r) (θ + Real.pi) by
      simpa using polarAlpha_neg_radius B (-r) θ]
    simpa [neg_sq] using haux (-r) (θ + Real.pi) (by linarith [not_le.mp hr])

/-- Uniform boundedness of `polarAlpha B` and `polarAlphaInf B` for `B ∈ C_c(ℝ²)`. -/
theorem exists_polarAlpha_bound {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ r θ : ℝ, |polarAlpha B r θ| ≤ C) ∧
      (∀ θ : ℝ, |polarAlphaInf B θ| ≤ C) := by
  obtain ⟨R, hR, hvan⟩ := exists_support_radius hsupp
  obtain ⟨M, hM, hBM⟩ := exists_abs_le_of_compactSupport hB hsupp
  refine ⟨R ^ 2 / 2 * M, by positivity, fun r θ ↦ ?_, fun θ ↦ ?_⟩
  · have hsymm : |polarAlpha B r θ| = |polarAlpha B |r| (if 0 ≤ r then θ else θ + Real.pi)| := by
      by_cases hr : 0 ≤ r
      · simp [hr, abs_of_nonneg hr]
      · simp only [hr, ↓reduceIte, abs_of_neg (not_le.mp hr)]
        congr 1; simpa using polarAlpha_neg_radius B (-r) θ
    rw [hsymm]; set θ' := if 0 ≤ r then θ else θ + Real.pi
    by_cases hle : |r| ≤ R
    · exact (abs_polarAlpha_le hBM |r| θ').trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) hle 2) (by positivity)) hM)
    · rw [polarAlpha_eq_polarAlphaInf_of_support_radius hR hvan (not_le.mp hle).le θ',
        ← polarAlpha_eq_polarAlphaInf_of_support_radius hR hvan le_rfl θ']
      exact abs_polarAlpha_le hBM R θ'
  · rw [← polarAlpha_eq_polarAlphaInf_of_support_radius hR hvan le_rfl θ]
    exact abs_polarAlpha_le hBM R θ

/-- `transversePotential B` is globally bounded and vanishes at infinity when `B ∈ C_c(ℝ²)`. -/
theorem transversePotential_bounded_and_tendsto_zero {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ‖transversePotential B x‖ ≤ C) ∧
      Tendsto (transversePotential B) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  obtain ⟨M, hM, hBM⟩ := exists_abs_le_of_compactSupport hB hsupp
  obtain ⟨Cα, hCα, hα, _⟩ := exists_polarAlpha_bound hB hsupp
  have hnorm_polar : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      ‖transversePotential B x‖ = |polarAlpha B ‖x‖ (polarAngle x)| / ‖x‖ := fun x hx ↦ by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [transversePotential_eq_polar B hx, norm_smul, norm_rotVec, Real.norm_eq_abs,
      abs_div, abs_of_pos (pow_pos hpos 2)]; field_simp [hpos.ne']
  have hsmall : ∀ x : EuclideanSpace ℝ (Fin 2), ‖transversePotential B x‖ ≤ M / 2 * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact (hnorm_polar x hx).trans_le
        ((div_le_div_of_nonneg_right (abs_polarAlpha_le hBM ‖x‖ (polarAngle x)) hpos.le).trans_eq
          (by field_simp [hpos.ne']))
  have hlarge : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ‖transversePotential B x‖ ≤ Cα / ‖x‖ :=
    fun x hx ↦ hnorm_polar x hx ▸ div_le_div_of_nonneg_right (hα ‖x‖ (polarAngle x)) (norm_nonneg x)
  refine ⟨⟨max (M / 2) Cα, by positivity, fun x ↦ ?_⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  · by_cases hx1 : ‖x‖ ≤ 1
    · exact (hsmall x).trans ((by nlinarith : M / 2 * ‖x‖ ≤ M / 2).trans (le_max_left _ _))
    · push Not at hx1
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; linarith
      exact (hlarge x hx0).trans
        (((div_le_div_of_nonneg_left hCα zero_lt_one hx1.le).trans_eq (div_one Cα)).trans
          (le_max_right _ _))
  · rw [Filter.Eventually, mem_cocompact]
    refine ⟨Metric.closedBall 0 (max 1 (Cα / ε + 1)), isCompact_closedBall 0 _, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hx1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left 1 _) hx
    have hxC : Cα / ε + 1 < ‖x‖ := lt_of_le_of_lt (le_max_right 1 _) hx
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; linarith
    change dist (transversePotential B x) 0 < ε
    rw [dist_zero_right]
    exact (hlarge x hx0).trans_lt ((div_lt_iff₀ (by positivity)).mpr
      (by nlinarith [div_mul_cancel₀ Cα hε.ne']))

/-- Uniform Hardy-type bound on the self-similarly rescaled transverse potential:
`‖rescaledPotential B s y‖ ^ 2 ≤ C / (Real.exp (-s) + ‖y‖ ^ 2)` for all `s ∈ ℝ` and `y ∈ ℝ²`. -/
theorem exists_rescaledPotential_hardy_bound {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      ‖rescaledPotential B s y‖ ^ 2 ≤ C / (Real.exp (-s) + ‖y‖ ^ 2) := by
  obtain ⟨M, hM, hBM⟩ := exists_abs_le_of_compactSupport hB hsupp
  obtain ⟨Cα, hCα, hα, _⟩ := exists_polarAlpha_bound hB hsupp
  let C : ℝ := 2 * max ((M / 2) ^ 2) (Cα ^ 2)
  refine ⟨C, by positivity, fun s y ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; rw [rescaledPotential_at_zero, norm_zero, sq, mul_zero]; positivity
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let ρ : ℝ := Real.exp (s / 2) * ‖y‖
    have hρ_pos : 0 < ρ := mul_pos (Real.exp_pos _) hy_pos
    have hnorm_sq : ‖rescaledPotential B s y‖ ^ 2 =
        (polarAlpha B ρ (polarAngle y)) ^ 2 / ‖y‖ ^ 2 := by
      rw [rescaledPotential_eq_polar B s hy, norm_smul, norm_rotVec, Real.norm_eq_abs,
        mul_pow, sq_abs]
      change (polarAlpha B ρ (polarAngle y) / ‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2 = _
      field_simp [hy_pos.ne']
    have hexp_ident : Real.exp (-s) * ρ ^ 2 = ‖y‖ ^ 2 := by
      dsimp [ρ]; rw [mul_pow, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add,
        show -s + (2 : ℕ) * (s / 2) = 0 by push_cast; ring, Real.exp_zero, one_mul]
    have hden_eq : (Real.exp (-s) + ‖y‖ ^ 2) / ‖y‖ ^ 2 = (1 + ρ ^ 2) / ρ ^ 2 := by
      rw [← hexp_ident]; field_simp [hρ_pos.ne', (Real.exp_pos (-s)).ne']
    have hprod_bound : (1 + ρ ^ 2) / ρ ^ 2 * (polarAlpha B ρ (polarAngle y)) ^ 2 ≤ C := by
      by_cases hρ1 : ρ ≤ 1
      · have hα_sm : (polarAlpha B ρ (polarAngle y)) ^ 2 ≤ (M / 2) ^ 2 * ρ ^ 4 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_polarAlpha_le hBM ρ (polarAngle y)) 2
          rw [sq_abs] at hsq; exact hsq.trans_eq (by ring)
        have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
        calc (1 + ρ ^ 2) / ρ ^ 2 * (polarAlpha B ρ (polarAngle y)) ^ 2
            ≤ (1 + ρ ^ 2) / ρ ^ 2 * ((M / 2) ^ 2 * ρ ^ 4) :=
              mul_le_mul_of_nonneg_left hα_sm (by positivity)
          _ = (1 + ρ ^ 2) * ρ ^ 2 * (M / 2) ^ 2 := by field_simp [hρ_pos.ne']
          _ ≤ C := mul_le_mul (by nlinarith) (le_max_left _ _) (sq_nonneg _) (by positivity)
      · push Not at hρ1
        have hα_lg : (polarAlpha B ρ (polarAngle y)) ^ 2 ≤ Cα ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hα ρ (polarAngle y)) 2
        have hrat : (1 + ρ ^ 2) / ρ ^ 2 ≤ 2 := by rw [div_le_iff₀ (pow_pos hρ_pos 2)]; nlinarith
        exact (mul_le_mul hrat hα_lg (sq_nonneg _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    rw [hnorm_sq, le_div_iff₀ (by positivity)]
    calc (polarAlpha B ρ (polarAngle y)) ^ 2 / ‖y‖ ^ 2 * (Real.exp (-s) + ‖y‖ ^ 2)
        = (Real.exp (-s) + ‖y‖ ^ 2) / ‖y‖ ^ 2 * (polarAlpha B ρ (polarAngle y)) ^ 2 := by ring
      _ = (1 + ρ ^ 2) / ρ ^ 2 * (polarAlpha B ρ (polarAngle y)) ^ 2 := by rw [hden_eq]
      _ ≤ C := hprod_bound

/-- Exact eventual equality off the origin: for every `r₀ > 0`, there exists `S₀` such that for
all `s ≥ S₀` and `‖y‖ ≥ r₀`, `rescaledPotential B s y = aharonovBohmPotential B y`. -/
theorem rescaledPotential_eventually_eq_aharonovBohm {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport B) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ S₀ : ℝ, ∀ s ≥ S₀, ∀ y : EuclideanSpace ℝ (Fin 2), r₀ ≤ ‖y‖ →
      rescaledPotential B s y = aharonovBohmPotential B y := by
  obtain ⟨R, hR, hvan⟩ := exists_support_radius hsupp
  refine ⟨2 * Real.log (R / r₀), fun s hs y hy ↦ ?_⟩
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy; linarith
  rw [rescaledPotential_eq_polar B s hy_ne, aharonovBohmPotential_def]
  simp only [hy_ne, ↓reduceIte]; congr 2
  apply polarAlpha_eq_polarAlphaInf_of_support_radius hR hvan
  have hexp_le : R / r₀ ≤ Real.exp (s / 2) := by
    rw [← Real.exp_log (div_pos hR hr₀)]; exact Real.exp_le_exp.mpr (by linarith)
  exact (div_mul_cancel₀ R hr₀.ne').symm.trans_le (mul_le_mul hexp_le hy hr₀.le (Real.exp_pos _).le)

/-- Uniform continuity of `s ↦ rescaledPotential B s y` uniformly over all `y ∈ ℝ²`. -/
theorem rescaledPotential_uniformContinuous_in_time {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - s₀| < δ → ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖rescaledPotential B s y - rescaledPotential B s₀ y‖ ≤ ε := by
  obtain ⟨R, hR, hvan⟩ := exists_support_radius hsupp
  let e₀ : ℝ := Real.exp (s₀ / 2)
  let R_y : ℝ := R * Real.exp (1 / 2) / e₀
  let K : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Metric.closedBall 0 R_y
  have hexp : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (p.1 / 2) :=
    Real.continuous_exp.comp (continuous_fst.div_const 2)
  have huc : UniformContinuousOn (fun p : ℝ × _ ↦ rescaledPotential B p.1 p.2) K :=
    (isCompact_Icc.prod (isCompact_closedBall 0 R_y)).uniformContinuousOn_of_continuous
      (hexp.smul ((continuous_transversePotential hB).comp
        (hexp.smul continuous_snd))).continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun s hs y ↦ ?_⟩
  have hs1 : |s - s₀| < 1 := lt_of_lt_of_le hs (min_le_left 1 δ₁)
  have hsδ₁ : |s - s₀| < δ₁ := lt_of_lt_of_le hs (min_le_right 1 δ₁)
  by_cases hy : ‖y‖ ≤ R_y
  · have hyK : y ∈ Metric.closedBall 0 R_y := by simpa [Metric.mem_closedBall] using hy
    have hlt := hδ₁ (s, y) ⟨⟨by linarith [(abs_lt.mp hs1).1], by linarith [(abs_lt.mp hs1).2]⟩, hyK⟩
      (s₀, y) ⟨⟨by linarith, by linarith⟩, hyK⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hsδ₁)
    rw [dist_eq_norm] at hlt; exact hlt.le
  · push Not at hy
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hy; linarith [show 0 < R_y by positivity]
    have hmul_hy : R * Real.exp (1 / 2) < ‖y‖ * e₀ := (div_lt_iff₀ (Real.exp_pos _)).mp hy
    have hR0 : R ≤ Real.exp (s₀ / 2) * ‖y‖ := by
      have := le_mul_of_one_le_right hR.le (Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / 2))
      change R ≤ e₀ * ‖y‖; linarith
    have hRs : R ≤ Real.exp (s / 2) * ‖y‖ := by
      have hexp_low : e₀ / Real.exp (1 / 2) ≤ Real.exp (s / 2) := by
        rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hs1).1])
      have h1 : R ≤ e₀ / Real.exp (1 / 2) * ‖y‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hexp_low (norm_nonneg y))
    have heq_ab : ∀ t, R ≤ Real.exp (t / 2) * ‖y‖ →
        rescaledPotential B t y = aharonovBohmPotential B y := fun t ht ↦ by
      rw [rescaledPotential_eq_polar B t hy_ne, aharonovBohmPotential_def]
      simp only [hy_ne, ↓reduceIte, polarAlpha_eq_polarAlphaInf_of_support_radius hR hvan ht]
    rw [heq_ab s hRs, heq_ab s₀ hR0, sub_self, norm_zero]; exact hε.le

/-! ### 1D periodic magnetic Poincaré–Wirtinger inequality and angular Hilbert basis -/

private theorem periodic_zero_mean_primitive {α : ℝ → ℝ} (hα_cont : Continuous α)
    (hα_per : Function.Periodic α (2 * Real.pi)) :
    let Φ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), α θ
    Function.Periodic (fun θ ↦ ∫ τ in (0 : ℝ)..θ, (Φ - α τ)) (2 * Real.pi) := by
  intro Φ θ
  dsimp only
  have hcont : Continuous fun τ : ℝ ↦ Φ - α τ := continuous_const.sub hα_cont
  have hper : Function.Periodic (fun τ : ℝ ↦ Φ - α τ) (2 * Real.pi) := fun τ ↦ by simp [hα_per τ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (2 * Real.pi))
    (hcont.intervalIntegrable (2 * Real.pi) (θ + 2 * Real.pi))]
  have hshift : ∫ τ in (2 * Real.pi)..(θ + 2 * Real.pi), (Φ - α τ) = ∫ τ in (0 : ℝ)..θ, (Φ - α τ) :=
    by simpa only [zero_add, hper _] using
      (intervalIntegral.integral_comp_add_right (fun τ ↦ Φ - α τ) (2 * Real.pi)
        (a := 0) (b := θ)).symm
  have hmean : ∫ τ in (0 : ℝ)..(2 * Real.pi), (Φ - α τ) = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
      (hα_cont.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
    dsimp [Φ]; field_simp [show 2 * Real.pi ≠ 0 by positivity]; ring
  rw [hshift, hmean, zero_add]

/-- **1D Periodic Magnetic Poincaré–Wirtinger Inequality**:
For any continuous `2π`-periodic real potential `α : ℝ → ℝ` with mean
`Φ = (2π)⁻¹ ∫₀^{2π} α(θ) dθ` and distance `β = dist(Φ, ℤ)` to the integers, and any `C¹`
`2π`-periodic complex function `f : ℝ → ℂ`,
`β² ∫₀^{2π} ‖f θ‖² dθ ≤ ∫₀^{2π} ‖f'(θ) - i α(θ) f(θ)‖² dθ`. -/
theorem periodic_magnetic_poincare {α : ℝ → ℝ} (hα_cont : Continuous α)
    (hα_per : Function.Periodic α (2 * Real.pi))
    {f : ℝ → ℂ} (hf_diff : ContDiff ℝ 1 f) (hf_per : Function.Periodic f (2 * Real.pi)) :
    let Φ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), α θ
    let β := Metric.infDist Φ (Set.range (Int.cast : ℤ → ℝ))
    β ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv f θ - Complex.I * (α θ : ℂ) * f θ‖ ^ 2 := by
  intro Φ β
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let ψ : ℝ → ℝ := fun θ ↦ ∫ τ in (0 : ℝ)..θ, (Φ - α τ)
  have hcont_sub : Continuous fun τ : ℝ ↦ Φ - α τ := continuous_const.sub hα_cont
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ (Φ - α θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_sub.intervalIntegrable 0 θ)
      (hcont_sub.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont_sub.continuousAt
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := periodic_zero_mean_primitive hα_cont hα_per
  have hexp_cont : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (ψ θ : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_iff_continuousAt.mpr fun θ ↦ (hψ_deriv θ).continuousAt)))
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (ψ θ : ℂ)) * f θ
  let g' : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * (ψ θ : ℂ)) * (deriv f θ + Complex.I * ((Φ - α θ : ℝ) : ℂ) * f θ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by simp only [g, hψ_per θ, hf_per θ]
  have hg_hasDeriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := fun θ ↦ by
    convert (((hψ_deriv θ).ofReal_comp).const_mul Complex.I).cexp.mul
      ((hf_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt) using 1
    dsimp [g']; ring
  have hg_cont : Continuous g := hexp_cont.mul hf_diff.continuous
  have hg'_cont : Continuous g' := hexp_cont.mul ((hf_diff.continuous_deriv le_rfl).add
    ((continuous_const.mul (Complex.continuous_ofReal.comp hcont_sub)).mul hf_diff.continuous))
  have hnorm_g : ∀ θ : ℝ, ‖g θ‖ = ‖f θ‖ := fun θ ↦ by
    simp only [g, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  let h : ℝ → ℂ := fun θ ↦ g' θ - Complex.I * (Φ : ℂ) * g θ
  have hh_cont : Continuous h := hg'_cont.sub ((continuous_const.mul continuous_const).mul hg_cont)
  have hnorm_h : ∀ θ : ℝ, ‖h θ‖ = ‖deriv f θ - Complex.I * (α θ : ℂ) * f θ‖ := fun θ ↦ by
    rw [show h θ = Complex.exp (Complex.I * (ψ θ : ℂ)) *
      (deriv f θ - Complex.I * (α θ : ℂ) * f θ) by dsimp [h, g', g]; push_cast; ring,
      norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hc_rel : ∀ n : ℤ, AddCircle.fourierCoeffOn h2pi h n =
      Complex.I * (((n : ℝ) - Φ : ℝ) : ℂ) * AddCircle.fourierCoeffOn h2pi g n := fun n ↦ by
    have hfc_cont : ∀ u : ℝ → ℂ, Continuous u → IntervalIntegrable
        (fun θ : ℝ ↦ AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi -
          0)) * u θ) volume 0 (2 * Real.pi) :=
      fun u hu ↦ (((map_continuous (AddCircle.fourier (-n))).comp (AddCircle.continuous_mk' _)).mul
        hu).intervalIntegrable _ _
    have hsub_fc : AddCircle.fourierCoeffOn h2pi h n =
        AddCircle.fourierCoeffOn h2pi g' n -
          Complex.I * (Φ : ℂ) * AddCircle.fourierCoeffOn h2pi g n := by
      simp only [AddCircle.fourierCoeffOn_eq_integral _ n h2pi, sub_zero, one_div, smul_eq_mul,
        Complex.real_smul]
      rw [show (fun θ : ℝ ↦ AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) * h θ) =
        fun θ : ℝ ↦ AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) * g' θ -
          Complex.I * (Φ : ℂ) * (AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) * g θ) by
        ext θ; dsimp [h]; ring,
        intervalIntegral.integral_sub (hfc_cont g' hg'_cont) ((hfc_cont g hg_cont).const_mul _),
        intervalIntegral.integral_const_mul]
      ring
    rw [hsub_fc]
    have hg_per0 : g (2 * Real.pi) = g 0 := by simpa using hg_per 0
    by_cases hn : n = 0
    · subst hn
      rw [AddCircle.fourierCoeffOn_eq_integral g' 0 h2pi,
        show (fun x : ℝ ↦ AddCircle.fourier (-0) (x : AddCircle (2 * Real.pi - 0)) • g' x) = g' by
          ext x; simp,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg_hasDeriv x)
          (hg'_cont.intervalIntegrable _ _), hg_per0, sub_self, smul_zero]
      push_cast; ring
    · have hibp := AddCircle.fourierCoeffOn_of_hasDerivAt h2pi hn
        (fun x _ ↦ hg_hasDeriv x) (hg'_cont.intervalIntegrable 0 (2 * Real.pi))
      simp only [hg_per0, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hibp
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hmul : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * AddCircle.fourierCoeffOn h2pi g n =
          -(2 * (Real.pi : ℂ)) * AddCircle.fourierCoeffOn h2pi g' n := by
        rw [hibp]; push_cast; field_simp [hpi_ne, hn_ne, Complex.I_ne_zero]
      have hg'_eq : AddCircle.fourierCoeffOn h2pi g' n =
        Complex.I * (n : ℂ) * AddCircle.fourierCoeffOn h2pi g n :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi_ne) (by linear_combination hmul)
      rw [hg'_eq]; push_cast; ring
  have hmemLp : ∀ u : ℝ → ℂ, Continuous u →
      MemLp u 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun u hu ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hu.norm.continuousOn
    refine MemLp.of_bound hu.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩
  have hg_sum := AddCircle.hasSum_sq_fourierCoeffOn h2pi (hmemLp g hg_cont)
  have hh_sum := AddCircle.hasSum_sq_fourierCoeffOn h2pi (hmemLp h hh_cont)
  have hterm_le : ∀ n : ℤ,
      β ^ 2 * ‖AddCircle.fourierCoeffOn h2pi g n‖ ^ 2 ≤ ‖AddCircle.fourierCoeffOn h2pi h n‖ ^ 2 :=
        fun n ↦ by
    rw [hc_rel n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hβ_le : β ≤ |(n : ℝ) - Φ| := by
      have h1 : β ≤ |((-n : ℤ) : ℝ) + Φ| := infDist_range_intCast_le_abs_add_int Φ (-n)
      rwa [Int.cast_neg, show -(n : ℝ) + Φ = -((n : ℝ) - Φ) by ring, abs_neg] at h1
    exact mul_le_mul_of_nonneg_right
      (by simpa [sq_abs] using pow_le_pow_left₀ Metric.infDist_nonneg hβ_le 2) (sq_nonneg _)
  have htsum_le : β ^ 2 * ∑' n : ℤ, ‖AddCircle.fourierCoeffOn h2pi g n‖ ^ 2 ≤
      ∑' n : ℤ, ‖AddCircle.fourierCoeffOn h2pi h n‖ ^ 2 := by
    rw [← hg_sum.summable.tsum_mul_left]
    exact (hg_sum.summable.const_smul (β ^ 2)).tsum_le_tsum hterm_le hh_sum.summable
  have hint_g_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖g x‖ ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hnorm_g x]
  have hint_h_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖h x‖ ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x - Complex.I * (α x : ℂ) * f x‖ ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hnorm_h x]
  rw [hg_sum.tsum_eq, hh_sum.tsum_eq, sub_zero, smul_eq_mul, smul_eq_mul,
    hint_g_eq, hint_h_eq] at htsum_le
  have hmul := mul_le_mul_of_nonneg_left htsum_le h2pi.le
  calc β ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2
      = 2 * Real.pi * (β ^ 2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2)) := by field_simp [h2pi.ne']
    _ ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv f θ - Complex.I * (α θ : ℂ) * f θ‖ ^ 2) := hmul
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv f θ - Complex.I * (α θ : ℂ) * f θ‖ ^ 2 := by
          field_simp [h2pi.ne']

/-- Normalized angular eigenfunctions of the 1D Aharonov–Bohm operator `i ∂_θ + α_∞(θ)` on
`L²(0, 2π)`:
`φ_m(θ) = (2π)^{-1/2} exp(-i ((m + Φ_B) θ - ∫₀^θ α_∞(τ) dτ))`. -/
def angularEigenfun (B : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℤ) (θ : ℝ) : ℂ :=
  (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I *
      ((((m : ℝ) + totalFlux B) * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ))

theorem angularEigenfun_def (B : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℤ) (θ : ℝ) :
    angularEigenfun B m θ =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((m : ℝ) + totalFlux B) * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ)) := rfl

private theorem conj_angularEigenfun (B : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℤ) (θ : ℝ) :
    conj (angularEigenfun B m θ) =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((((m : ℝ) + totalFlux B) * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ)) := by
  rw [angularEigenfun_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Pointwise norm `‖angularEigenfun B m θ‖ = (2π)^{-1/2}`. -/
theorem norm_angularEigenfun (B : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℤ) (θ : ℝ) :
    ‖angularEigenfun B m θ‖ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
  rw [angularEigenfun_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    show -Complex.I *
      ((((m : ℝ) + totalFlux B) * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ) =
      Complex.I *
        ((-(((m : ℝ) + totalFlux B) * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ) : ℝ) : ℂ)
      by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Squared norm `‖angularEigenfun B m θ‖ ^ 2 = (2π)⁻¹`. -/
theorem norm_angularEigenfun_sq (B : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℤ) (θ : ℝ) :
    ‖angularEigenfun B m θ‖ ^ 2 = (2 * Real.pi)⁻¹ := by
  rw [norm_angularEigenfun, sq, ← Real.rpow_add (by positivity),
    show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]

/-- `angularEigenfun B m` is `2π`-periodic when `B ∈ C_c(ℝ²)`. -/
theorem angularEigenfun_periodic {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) :
    Function.Periodic (angularEigenfun B m) (2 * Real.pi) := fun θ ↦ by
  rw [angularEigenfun_def, angularEigenfun_def]; congr 1
  have hcont := continuous_polarAlphaInf hB hsupp
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hint_2pi : ∫ τ in (0 : ℝ)..(2 * Real.pi), polarAlphaInf B τ = 2 * Real.pi * totalFlux B := by
    rw [← average_polarAlphaInf_eq_totalFlux hB hsupp]; field_simp [h2pi_ne]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable 0 (2 * Real.pi))
    (hcont.intervalIntegrable (2 * Real.pi) (θ + 2 * Real.pi))
  have hshift : ∫ τ in (2 * Real.pi)..(θ + 2 * Real.pi), polarAlphaInf B τ =
      ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ := by
    simpa only [zero_add, polarAlphaInf_periodic B _] using
      (intervalIntegral.integral_comp_add_right (polarAlphaInf B) (2 * Real.pi)
        (a := 0) (b := θ)).symm
  rw [← hadj, hint_2pi, hshift, show -Complex.I *
      ((((m : ℝ) + totalFlux B) * (θ + 2 * Real.pi) -
        (2 * Real.pi * totalFlux B + ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ) : ℝ) : ℂ) =
      -Complex.I *
        ((((m : ℝ) + totalFlux B) * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ) +
      (-m : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Derivative of `angularEigenfun B m` at any `θ ∈ ℝ`. -/
theorem hasDerivAt_angularEigenfun {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) (θ : ℝ) :
    HasDerivAt (angularEigenfun B m)
      ((-Complex.I * (((m : ℝ) + totalFlux B - polarAlphaInf B θ : ℝ) : ℂ)) *
        angularEigenfun B m θ) θ := by
  have hcont := continuous_polarAlphaInf hB hsupp
  have hprim : HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, polarAlphaInf B τ)
      (polarAlphaInf B θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt
  have hlin : HasDerivAt (fun t : ℝ ↦ ((m : ℝ) + totalFlux B) * t) ((m : ℝ) + totalFlux B) θ := by
    simpa using (hasDerivAt_id θ).const_mul ((m : ℝ) + totalFlux B)
  have hcphase : HasDerivAt
      (fun t : ℝ ↦ -Complex.I *
        ((((m : ℝ) + totalFlux B) * t - ∫ τ in (0 : ℝ)..t, polarAlphaInf B τ : ℝ) : ℂ))
      (-Complex.I * (((m : ℝ) + totalFlux B - polarAlphaInf B θ : ℝ) : ℂ)) θ :=
    ((hlin.sub hprim).ofReal_comp).const_mul (-Complex.I)
  convert hcphase.cexp.const_mul ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) using 1
  · ext t; exact angularEigenfun_def B m t
  · rw [angularEigenfun_def]; ring

/-- Continuity of `angularEigenfun B m` for `B ∈ C_c(ℝ²)`. -/
theorem continuous_angularEigenfun {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) :
    Continuous (angularEigenfun B m) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_angularEigenfun hB hsupp m θ).continuousAt

/-- Eigenvalue equation `(∂_θ - i α_∞(θ)) φ_m(θ) = -i (m + Φ_B) φ_m(θ)`. -/
theorem deriv_angularEigenfun_sub_eq {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) (θ : ℝ) :
    deriv (angularEigenfun B m) θ - Complex.I * (polarAlphaInf B θ : ℂ) * angularEigenfun B m θ =
      -Complex.I * (((m : ℝ) + totalFlux B : ℝ) : ℂ) * angularEigenfun B m θ := by
  rw [(hasDerivAt_angularEigenfun hB hsupp m θ).deriv]; push_cast; ring

/-- `angularEigenfun B m` belongs to `L²(0, 2π)`. -/
theorem memLp_angularEigenfun {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) :
    MemLp (angularEigenfun B m) 2 (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
  refine MemLp.of_bound (continuous_angularEigenfun hB hsupp m).aestronglyMeasurable
    ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ?_
  filter_upwards with θ; rw [norm_angularEigenfun]

/-- `L²(0, 2π)` representative of `angularEigenfun B m`. -/
def angularEigenfunLp (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) :=
  (memLp_angularEigenfun hB hsupp m).toLp (angularEigenfun B m)

theorem angularEigenfunLp_def (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) :
    angularEigenfunLp B hB hsupp m =
      (memLp_angularEigenfun hB hsupp m).toLp (angularEigenfun B m) := rfl

theorem coeFn_angularEigenfunLp (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB : Continuous B) (hsupp : HasCompactSupport B) (m : ℤ) :
    (angularEigenfunLp B hB hsupp m : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
      angularEigenfun B m :=
  (memLp_angularEigenfun hB hsupp m).coeFn_toLp

/-- Orthonormality of `(angularEigenfunLp B hB hsupp m)_{m ∈ ℤ}` in `L²(0, 2π)`. -/
theorem orthonormal_angularEigenfunLp {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    Orthonormal ℂ (angularEigenfunLp B hB hsupp) := by
  rw [orthonormal_iff_ite]
  intro m k
  rw [MeasureTheory.L2.inner_def]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc_sq : (c₀ : ℂ) * (c₀ : ℂ) = ((2 * (Real.pi : ℂ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, show c₀ * c₀ = (2 * Real.pi)⁻¹ by
      dsimp [c₀]; rw [← Real.rpow_add (by positivity),
        show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]]
    push_cast; rfl
  have hcongr : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ⟪(angularEigenfunLp B hB hsupp m : ℝ → ℂ) θ,
          (angularEigenfunLp B hB hsupp k : ℝ → ℂ) θ⟫_ℂ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (angularEigenfun B m θ) * angularEigenfun B k θ := by
    rw [intervalIntegral.integral_of_le h2pi.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [coeFn_angularEigenfunLp B hB hsupp m,
      coeFn_angularEigenfunLp B hB hsupp k] with θ hm hk
    rw [hm, hk, RCLike.inner_apply']
  have hprod : ∀ θ : ℝ, conj (angularEigenfun B m θ) * angularEigenfun B k θ =
      ((2 * (Real.pi : ℂ))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (((m - k : ℤ) : ℂ) * (θ : ℂ))) := fun θ ↦ by
    rw [conj_angularEigenfun, angularEigenfun_def]
    change (c₀ : ℂ) * _ * ((c₀ : ℂ) * _) = _
    rw [show ∀ a b : ℂ, (c₀ : ℂ) * a * ((c₀ : ℂ) * b) = ((c₀ : ℂ) * (c₀ : ℂ)) * (a * b) by
      intro a b; ring, hc_sq, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hcongr, intervalIntegral.integral_congr fun θ _ ↦ hprod θ,
    intervalIntegral.integral_const_mul]
  by_cases hmk : m = k
  · subst hmk
    simp only [sub_self, Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, ↓reduceIte]
    have hpi_c : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [hpi_c]
  · simp only [hmk, ↓reduceIte]
    have hc_ne : Complex.I * ((m - k : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk))
    have hprim : ∀ θ : ℝ, HasDerivAt
        (fun t : ℝ ↦ (Complex.I * ((m - k : ℤ) : ℂ))⁻¹ *
          Complex.exp (Complex.I * (((m - k : ℤ) : ℂ) * (t : ℂ))))
        (Complex.exp (Complex.I * (((m - k : ℤ) : ℂ) * (θ : ℂ)))) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (((m - k : ℤ) : ℂ) * (t : ℂ)))
          (Complex.I * ((m - k : ℤ) : ℂ)) θ := by
        simpa [mul_assoc] using ((hasDerivAt_id θ).ofReal_comp).const_mul
          (Complex.I * ((m - k : ℤ) : ℂ))
      convert h1.cexp.const_mul (Complex.I * ((m - k : ℤ) : ℂ))⁻¹ using 1; field_simp [hc_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hprim θ)
      ((Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)]
    have hexp_per : Complex.exp (Complex.I * (((m - k : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((m - k : ℤ) : ℂ) * ((0 : ℝ) : ℂ))) := by
      rw [show Complex.I * (((m - k : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        ((m - k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]; simp
    rw [hexp_per, sub_self, mul_zero]

/-- Complete orthonormal Hilbert basis `(angularEigenfunLp B hB hsupp m)_{m ∈ ℤ}` of
`Lp ℂ 2 (volume.restrict (Set.Ioo 0 (2 * Real.pi)))`. -/
def angularHilbertBasis (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_angularEigenfunLp hB hsupp) <| by
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
    let c₁ : ℝ := (2 * Real.pi) ^ (1 / 2 : ℝ)
    have hc_prod : (c₁ : ℂ) * (c₀ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, show c₁ * c₀ = 1 by
        dsimp [c₁, c₀]; rw [← Real.rpow_add (by positivity)]; norm_num, Complex.ofReal_one]
    let u : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I *
      ((totalFlux B * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ))
    have hcont_alpha := continuous_polarAlphaInf hB hsupp
    have hu_cont : Continuous u := Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub
        (continuous_iff_continuousAt.mpr fun θ ↦ (intervalIntegral.integral_hasDerivAt_right
          (hcont_alpha.intervalIntegrable 0 θ)
          (hcont_alpha.stronglyMeasurableAtFilter volume (𝓝 θ))
          hcont_alpha.continuousAt).continuousAt))))
    have hu_norm : ∀ θ : ℝ, ‖u θ‖ = 1 := fun θ ↦ Complex.norm_exp_I_mul_ofReal _
    have hf_Ioc : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]; exact Lp.memLp f
    have huf_Ioc : MemLp (fun θ ↦ u θ * (f : ℝ → ℂ) θ) 2
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      hf_Ioc.of_le (hu_cont.aestronglyMeasurable.mul hf_Ioc.aestronglyMeasurable)
        (ae_of_all _ fun θ ↦ by rw [norm_mul, hu_norm θ, one_mul])
    have hfc_zero : ∀ n : ℤ, AddCircle.fourierCoeffOn h2pi (fun θ ↦ u θ * (f : ℝ → ℂ) θ) n = 0 :=
      fun n ↦ by
      have horth := hf (angularEigenfunLp B hB hsupp (-n)) (Submodule.subset_span ⟨-n, rfl⟩)
      rw [MeasureTheory.L2.inner_def] at horth
      have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          conj (angularEigenfun B (-n) θ) * (f : ℝ → ℂ) θ = 0 := by
        rw [intervalIntegral.integral_of_le h2pi.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← horth]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [coeFn_angularEigenfunLp B hB hsupp (-n)] with θ hφ
        rw [hφ, RCLike.inner_apply']
      have hpoint : ∀ θ : ℝ,
          AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • (u θ * (f : ℝ → ℂ) θ) =
          (c₁ : ℂ) * (conj (angularEigenfun B (-n) θ) * (f : ℝ → ℂ) θ) := fun θ ↦ by
        rw [smul_eq_mul, AddCircle.fourier_coe_apply, conj_angularEigenfun]
        dsimp [u]
        have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) /
              ((2 * Real.pi - 0 : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((totalFlux B * θ - ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (((((-n : ℤ) : ℝ) + totalFlux B) * θ -
              ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          push_cast; field_simp [hpi_c]; ring
        change _ * (_ * _) = (c₁ : ℂ) * (((c₀ : ℂ) * _) * _)
        rw [← mul_assoc, hexp_eq]
        linear_combination (-(Complex.exp (Complex.I * (((((-n : ℤ) : ℝ) + totalFlux B) * θ -
          ∫ τ in (0 : ℝ)..θ, polarAlphaInf B τ : ℝ) : ℂ)) * (f : ℝ → ℂ) θ)) * hc_prod
      rw [AddCircle.fourierCoeffOn_eq_integral _ n h2pi,
        intervalIntegral.integral_congr fun θ _ ↦ hpoint θ,
        intervalIntegral.integral_const_mul, hint_zero, mul_zero, smul_zero]
    have hparseval := AddCircle.tsum_sq_fourierCoeffOn h2pi huf_Ioc
    simp only [hfc_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero, sub_zero, smul_eq_mul] at hparseval
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u θ * (f : ℝ → ℂ) θ‖ ^ 2) = 0 := by
      have := congrArg ((2 * Real.pi) * ·) hparseval.symm
      field_simp [h2pi.ne'] at this; linarith
    rw [intervalIntegral.integral_of_le h2pi.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
    have hint_norm_zero : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖(f : ℝ → ℂ) θ‖ ^ 2 = 0 :=
      (MeasureTheory.integral_congr_ae
        (ae_of_all _ fun θ ↦ by simp only [norm_mul, hu_norm θ, one_mul])).trans h1
    rw [← norm_eq_zero]
    have hsq : ‖f‖ ^ 2 = ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖(f : ℝ → ℂ) θ‖ ^ 2 := by
      have hinner := congrArg (RCLike.re : ℂ → ℝ) (MeasureTheory.L2.inner_def f f)
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hinner
      rw [hinner, ← integral_re (L2.integrable_inner f f)]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun θ ↦ inner_self_eq_norm_sq _)
    nlinarith [sq_nonneg ‖f‖]

@[simp] theorem coe_angularHilbertBasis (B : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hB : Continuous B) (hsupp : HasCompactSupport B) :
    ⇑(angularHilbertBasis B hB hsupp) = angularEigenfunLp B hB hsupp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### Concrete non-vacuity witnesses -/

/-- Explicit continuous compactly supported radial tent magnetic field
`B₀(x) = max (1 - ‖x‖) 0` on `ℝ²`, supported in the unit closed disc with total flux `1 / 6`. -/
def radialTentField (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max (1 - ‖x‖) 0

theorem radialTentField_def (x : EuclideanSpace ℝ (Fin 2)) :
    radialTentField x = max (1 - ‖x‖) 0 := rfl

/-- `radialTentField` is continuous on `ℝ²`. -/
theorem continuous_radialTentField : Continuous radialTentField :=
  (continuous_const.sub continuous_norm).max continuous_const

/-- `radialTentField` has compact support (contained in the closed unit ball). -/
theorem hasCompactSupport_radialTentField : HasCompactSupport radialTentField := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
  rw [Function.mem_support, radialTentField_def] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact by_contra fun hgt ↦ hx (max_eq_right (by linarith [not_le.mp hgt]))

/-- Exact total magnetic flux `totalFlux radialTentField = 1 / 6`. -/
theorem totalFlux_radialTentField : totalFlux radialTentField = 1 / 6 := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖x‖ → radialTentField x = 0 := fun x hx ↦ by
    rw [radialTentField_def]; exact max_eq_right (by linarith)
  have halpha : ∀ θ : ℝ, polarAlphaInf radialTentField θ = 1 / 6 := fun θ ↦ by
    rw [← polarAlpha_eq_polarAlphaInf_of_support_radius zero_lt_one h1 le_rfl θ, polarAlpha_def]
    have hcongr : (∫ τ in (0 : ℝ)..1, radialTentField (polarPoint τ θ) * τ) =
        ∫ τ in (0 : ℝ)..1, (τ - τ ^ 2) := intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hτ
      rw [radialTentField_def, norm_polarPoint hτ.1, max_eq_left (by linarith [hτ.2])]; ring
    have hsub : (∫ τ in (0 : ℝ)..1, (τ - τ ^ 2)) =
        (∫ τ in (0 : ℝ)..1, τ) - ∫ τ in (0 : ℝ)..1, τ ^ 2 :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1)
        ((continuous_pow 2).intervalIntegrable 0 1)
    rw [hcongr, hsub, integral_id, integral_pow]; norm_num
  rw [← average_polarAlphaInf_eq_totalFlux continuous_radialTentField
    hasCompactSupport_radialTentField,
    show (∫ θ in (0 : ℝ)..(2 * Real.pi), polarAlphaInf radialTentField θ) = 2 * Real.pi * (1 / 6)
      by simp only [halpha, intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
  field_simp [show 2 * Real.pi ≠ 0 by positivity]

/-- Positive flux witness: `0 < totalFlux radialTentField`. -/
theorem totalFlux_radialTentField_pos : 0 < totalFlux radialTentField := by
  rw [totalFlux_radialTentField]; norm_num

/-- `fluxDist radialTentField = 1 / 6`. -/
theorem fluxDist_radialTentField : fluxDist radialTentField = 1 / 6 := by
  rw [fluxDist_eq_abs_sub_round, totalFlux_radialTentField, show round ((1 : ℝ) / 6) = 0 from
    (round_eq _).trans (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩)]
  norm_num

/-- `0 < fluxDist radialTentField`. -/
theorem fluxDist_radialTentField_pos : 0 < fluxDist radialTentField := by
  rw [fluxDist_radialTentField]; norm_num

/-- Scaled radial tent magnetic field `(6 * Φ) • radialTentField` realizing any target flux `Φ`. -/
def scaledRadialTentField (Φ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ := (6 * Φ) • radialTentField

theorem scaledRadialTentField_def (Φ : ℝ) :
    scaledRadialTentField Φ = (6 * Φ) • radialTentField := rfl

/-- `scaledRadialTentField Φ` is continuous and compactly supported with exact total flux `Φ`. -/
theorem scaledRadialTentField_spec (Φ : ℝ) :
    Continuous (scaledRadialTentField Φ) ∧
      HasCompactSupport (scaledRadialTentField Φ) ∧
      totalFlux (scaledRadialTentField Φ) = Φ :=
  ⟨continuous_const.smul continuous_radialTentField, hasCompactSupport_radialTentField.smul_left,
    by rw [scaledRadialTentField_def, totalFlux_smul, totalFlux_radialTentField]; ring⟩

/-- Non-vacuity witness: there exists `B ∈ C_c(ℝ²)` with `fluxDist B > 0` (non-integer flux) as
well as `B ∈ C_c(ℝ²)` with `B ≠ 0` and `fluxDist B = 0` (nonzero quantized-flux field), alongside
`B = 0` with `fluxDist 0 = 0`. -/
theorem exists_compactSupport_fluxDist_witnesses :
    (∃ B : EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous B ∧ HasCompactSupport B ∧ 0 < totalFlux B ∧ 0 < fluxDist B) ∧
    (∃ B : EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous B ∧ HasCompactSupport B ∧ B ≠ 0 ∧ fluxDist B = 0) ∧
    fluxDist 0 = 0 := by
  refine ⟨⟨radialTentField, continuous_radialTentField, hasCompactSupport_radialTentField,
      totalFlux_radialTentField_pos, fluxDist_radialTentField_pos⟩,
    ⟨scaledRadialTentField 1, (scaledRadialTentField_spec 1).1, (scaledRadialTentField_spec 1).2.1,
      fun h0 ↦ ?_,
      (fluxDist_eq_zero_iff _).mpr ⟨1, by simpa using (scaledRadialTentField_spec 1).2.2⟩⟩,
    fluxDist_zero⟩
  have hflux := (scaledRadialTentField_spec 1).2.2
  rw [h0, totalFlux_zero] at hflux; norm_num at hflux

end MagneticSchrodinger

end
end
