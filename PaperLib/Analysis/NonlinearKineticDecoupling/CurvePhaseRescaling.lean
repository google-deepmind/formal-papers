module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry
public import PaperLib.Analysis.NonlinearKineticDecoupling.LpDecoupling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Curved Phase Extension, Parabolic Rescaling, and Fourier Curve Packets

Under standard Lean axioms, phase-geometry and Fourier-packet infrastructure for Bourgain–Demeter
$\ell^2(L^p)$
decoupling along one-dimensional $C^2$ curves $y = \eta(x)$ in $\mathbb{R}^2$:

* Global $C^2(\mathbb{R})$ curves with pinched positive second derivative
  $c_\eta \le \eta''(t) \le M$ (`IsCurvedPhase`), mean-value and quadratic Taylor bounds,
  exact invariance under parabolic rescaling `rescalePhase`, and global $C^2$ Taylor extension
  from `IsNonvanishingC2CurveOnUnitInterval` (after vertical reflection if $\eta'' < 0$).
* Continuous integrable Fourier-localized packets `IsCurvePacket` on vertical curve neighborhoods
  `curveNbhd`, bounded-support Fourier inversion, $L^p$ membership, pointwise product closure
  under Minkowski sum of frequency supports, complex conjugation, Plancherel orthogonality for
  disjoint supports, vertical reflection, and parabolic rescaling `rescalePacket` with exact
  Fourier-support and $L^p$-norm scaling laws.

## Main declarations

* `MeasureTheory.IsCurvedPhase`, `MeasureTheory.isCurvedPhase_half_sq`,
  `MeasureTheory.not_isCurvedPhase_zero`, `MeasureTheory.IsCurvedPhase.deriv_sub_bounds`,
  `MeasureTheory.IsCurvedPhase.taylor_sub_bounds`, `MeasureTheory.rescalePhase`,
  `MeasureTheory.IsCurvedPhase.rescalePhase`, `MeasureTheory.extendCurvedPhase`,
  `MeasureTheory.exists_sign_extendCurvedPhase`.
* `MeasureTheory.curveNbhd`, `MeasureTheory.isBounded_curveNbhd`, `MeasureTheory.IsCurvePacket`,
  `MeasureTheory.not_isCurvePacket_const_one`, `MeasureTheory.isCurvePacket_of_schwartz`,
  `MeasureTheory.IsCurvePacket.integrable_fourier`,
  `MeasureTheory.IsCurvePacket.fourierInv_fourier_eq`, `MeasureTheory.IsCurvePacket.memLp`,
  `MeasureTheory.IsCurvePacket.mul`, `MeasureTheory.IsCurvePacket.conj`,
  `MeasureTheory.IsCurvePacket.integral_mul_conj_eq_zero`,
  `MeasureTheory.reflectYCLE`, `MeasureTheory.parabolicCLE`, `MeasureTheory.rescalePacket`,
  `MeasureTheory.IsCurvePacket.rescalePacket`, `MeasureTheory.eLpNorm_rescalePacket`.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform Set Filter
open scoped ENNReal NNReal ContDiff SchwartzMap InnerProductSpace Topology Convolution Pointwise

/-! ### Global Pinched $C^2(\mathbb{R})$ Phases and Parabolic Rescaling -/

section CurvedPhase

/-- A global $C^2(\mathbb{R})$ phase $\eta : \mathbb{R} \to \mathbb{R}$ whose second derivative
satisfies $c_\eta \le \eta''(t) \le M$ everywhere on $\mathbb{R}$. -/
def IsCurvedPhase (η : ℝ → ℝ) (c_eta M : ℝ) : Prop :=
  Differentiable ℝ η ∧ Differentiable ℝ (deriv η) ∧
    ∀ t : ℝ, c_eta ≤ deriv (deriv η) t ∧ deriv (deriv η) t ≤ M

/-- Definitional equality unfolding `IsCurvedPhase`. -/
lemma isCurvedPhase_def (η : ℝ → ℝ) (c_eta M : ℝ) :
    IsCurvedPhase η c_eta M =
      (Differentiable ℝ η ∧ Differentiable ℝ (deriv η) ∧
        ∀ t : ℝ, c_eta ≤ deriv (deriv η) t ∧ deriv (deriv η) t ≤ M) := rfl

/-- Unfolding characterization of `IsCurvedPhase`. -/
@[grind =]
lemma isCurvedPhase_iff {η : ℝ → ℝ} {c_eta M : ℝ} :
    IsCurvedPhase η c_eta M ↔
      Differentiable ℝ η ∧ Differentiable ℝ (deriv η) ∧
        ∀ t : ℝ, c_eta ≤ deriv (deriv η) t ∧ deriv (deriv η) t ≤ M := Iff.rfl

/-- The standard quadratic parabola $\eta(t) = \frac{1}{2} t^2$ is a global $(1, 1)$-pinched curved
phase. -/
theorem isCurvedPhase_half_sq :
    IsCurvedPhase (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 1 1 := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)) using 1
    ring
  have hd1_eq : deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) = id :=
    funext fun t ↦ (hd1 t).deriv
  refine ⟨fun t ↦ (hd1 t).differentiableAt, ?_, fun t ↦ ?_⟩
  · rw [hd1_eq]
    exact differentiable_id
  · rw [hd1_eq, deriv_id t]
    exact ⟨le_rfl, le_rfl⟩

/-- The flat zero phase $\eta \equiv 0$ fails `IsCurvedPhase` for every positive curvature lower
bound $c_\eta > 0$. -/
theorem not_isCurvedPhase_zero {c_eta M : ℝ} (hc : 0 < c_eta) :
    ¬ IsCurvedPhase (fun _ : ℝ ↦ (0 : ℝ)) c_eta M := by
  intro h
  have h0 : c_eta ≤ deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) 0 := (h.2.2 0).1
  have hd : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) 0 = 0 := by
    simp [deriv_const']
  linarith

/-- Mean-value slope bounds on $\eta'$ for a pinched $C^2(\mathbb{R})$ phase:
$c_\eta (t_2 - t_1) \le \eta'(t_2) - \eta'(t_1) \le M (t_2 - t_1)$ whenever $t_1 \le t_2$. -/
theorem IsCurvedPhase.deriv_sub_bounds {η : ℝ → ℝ} {c_eta M : ℝ}
    (hη : IsCurvedPhase η c_eta M) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    c_eta * (t₂ - t₁) ≤ deriv η t₂ - deriv η t₁ ∧
      deriv η t₂ - deriv η t₁ ≤ M * (t₂ - t₁) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (deriv η) hlt
      hη.2.1.continuous.continuousOn hη.2.1.differentiableOn
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have hmul : deriv η t₂ - deriv η t₁ = deriv (deriv η) ξ * (t₂ - t₁) := by
      rw [hξ, div_mul_cancel₀ _ hpos.ne']
    rw [hmul]
    exact ⟨mul_le_mul_of_nonneg_right (hη.2.2 ξ).1 hpos.le,
      mul_le_mul_of_nonneg_right (hη.2.2 ξ).2 hpos.le⟩

/-- Two-sided absolute slope bounds $c_\eta \lvert t_2 - t_1 \rvert \le \lvert \eta'(t_2) -
\eta'(t_1) \rvert \le M \lvert t_2 - t_1 \rvert$ for a pinched $C^2(\mathbb{R})$ phase with
$0 \le c_\eta$. -/
theorem IsCurvedPhase.abs_deriv_sub_bounds {η : ℝ → ℝ} {c_eta M : ℝ}
    (hη : IsCurvedPhase η c_eta M) (hc : 0 ≤ c_eta) (t₁ t₂ : ℝ) :
    c_eta * |t₂ - t₁| ≤ |deriv η t₂ - deriv η t₁| ∧
      |deriv η t₂ - deriv η t₁| ≤ M * |t₂ - t₁| := by
  rcases le_total t₁ t₂ with hle | hle
  · have hb := hη.deriv_sub_bounds hle
    have hsub : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
    have hnonneg : 0 ≤ deriv η t₂ - deriv η t₁ := (mul_nonneg hc hsub).trans hb.1
    rw [abs_of_nonneg hsub, abs_of_nonneg hnonneg]
    exact hb
  · have hb := hη.deriv_sub_bounds hle
    have hsub : 0 ≤ t₁ - t₂ := sub_nonneg.mpr hle
    have hnonneg : 0 ≤ deriv η t₁ - deriv η t₂ := (mul_nonneg hc hsub).trans hb.1
    rw [abs_sub_comm t₂ t₁, abs_sub_comm (deriv η t₂) (deriv η t₁),
      abs_of_nonneg hsub, abs_of_nonneg hnonneg]
    exact hb

/-- Quadratic Taylor remainder bounds
$\frac{c_\eta}{2}(t - t_0)^2 \le \eta(t) - \eta(t_0) - \eta'(t_0)(t - t_0) \le
\frac{M}{2}(t - t_0)^2$ for a pinched $C^2(\mathbb{R})$ phase. -/
theorem IsCurvedPhase.taylor_sub_bounds {η : ℝ → ℝ} {c_eta M : ℝ}
    (hη : IsCurvedPhase η c_eta M) (t₀ t : ℝ) :
    (c_eta / 2) * (t - t₀) ^ 2 ≤ η t - η t₀ - deriv η t₀ * (t - t₀) ∧
      η t - η t₀ - deriv η t₀ * (t - t₀) ≤ (M / 2) * (t - t₀) ^ 2 := by
  let g_lo : ℝ → ℝ := fun s ↦ η s - η t₀ - deriv η t₀ * (s - t₀) - (c_eta / 2) * (s - t₀) ^ 2
  let g_hi : ℝ → ℝ := fun s ↦ η s - η t₀ - deriv η t₀ * (s - t₀) - (M / 2) * (s - t₀) ^ 2
  have hderiv_lo : ∀ s, HasDerivAt g_lo (deriv η s - deriv η t₀ - c_eta * (s - t₀)) s := fun s ↦ by
    have h1 : HasDerivAt η (deriv η s) s := (hη.1 s).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ x - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
    have h3 : HasDerivAt (fun x ↦ deriv η t₀ * (x - t₀)) (deriv η t₀ * 1) s :=
      h2.const_mul (deriv η t₀)
    have h4 : HasDerivAt (fun x ↦ (c_eta / 2) * (x - t₀) ^ 2)
        ((c_eta / 2) * (2 * (s - t₀) ^ (2 - 1) * 1)) s :=
      (h2.pow 2).const_mul (c_eta / 2)
    convert ((h1.sub_const (η t₀)).sub h3).sub h4 using 1
    ring
  have hderiv_hi : ∀ s, HasDerivAt g_hi (deriv η s - deriv η t₀ - M * (s - t₀)) s := fun s ↦ by
    have h1 : HasDerivAt η (deriv η s) s := (hη.1 s).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ x - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
    have h3 : HasDerivAt (fun x ↦ deriv η t₀ * (x - t₀)) (deriv η t₀ * 1) s :=
      h2.const_mul (deriv η t₀)
    have h4 : HasDerivAt (fun x ↦ (M / 2) * (x - t₀) ^ 2)
        ((M / 2) * (2 * (s - t₀) ^ (2 - 1) * 1)) s :=
      (h2.pow 2).const_mul (M / 2)
    convert ((h1.sub_const (η t₀)).sub h3).sub h4 using 1
    ring
  have hg_lo0 : g_lo t₀ = 0 := by simp [g_lo]
  have hg_hi0 : g_hi t₀ = 0 := by simp [g_hi]
  have hlo : 0 ≤ g_lo t := by
    rcases le_total t₀ t with hle | hle
    · have hmono : MonotoneOn g_lo (Ici t₀) :=
        monotoneOn_of_deriv_nonneg (convex_Ici t₀)
          (fun s _ ↦ (hderiv_lo s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hderiv_lo s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hderiv_lo s).deriv]
            exact sub_nonneg.mpr (hη.deriv_sub_bounds (interior_subset hs)).1)
      simpa [hg_lo0] using hmono Set.self_mem_Ici hle hle
    · have hanti : AntitoneOn g_lo (Iic t₀) :=
        antitoneOn_of_deriv_nonpos (convex_Iic t₀)
          (fun s _ ↦ (hderiv_lo s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hderiv_lo s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hderiv_lo s).deriv]
            have hb := (hη.deriv_sub_bounds (interior_subset hs)).1
            linarith)
      simpa [hg_lo0] using hanti hle Set.self_mem_Iic hle
  have hhi : g_hi t ≤ 0 := by
    rcases le_total t₀ t with hle | hle
    · have hanti : AntitoneOn g_hi (Ici t₀) :=
        antitoneOn_of_deriv_nonpos (convex_Ici t₀)
          (fun s _ ↦ (hderiv_hi s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hderiv_hi s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hderiv_hi s).deriv]
            exact sub_nonpos.mpr (hη.deriv_sub_bounds (interior_subset hs)).2)
      simpa [hg_hi0] using hanti Set.self_mem_Ici hle hle
    · have hmono : MonotoneOn g_hi (Iic t₀) :=
        monotoneOn_of_deriv_nonneg (convex_Iic t₀)
          (fun s _ ↦ (hderiv_hi s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hderiv_hi s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hderiv_hi s).deriv]
            have hb := (hη.deriv_sub_bounds (interior_subset hs)).2
            linarith)
      simpa [hg_hi0] using hmono hle Set.self_mem_Iic hle
  exact ⟨by dsimp [g_lo] at hlo; linarith, by dsimp [g_hi] at hhi; linarith⟩

/-- Absolute quadratic Taylor bound
$\lvert \eta(t) - \eta(t_0) - \eta'(t_0)(t - t_0) \rvert \le \frac{M}{2}(t - t_0)^2$ when
$0 \le c_\eta$. -/
theorem IsCurvedPhase.abs_taylor_sub_le {η : ℝ → ℝ} {c_eta M : ℝ}
    (hη : IsCurvedPhase η c_eta M) (hc : 0 ≤ c_eta) (t₀ t : ℝ) :
    |η t - η t₀ - deriv η t₀ * (t - t₀)| ≤ (M / 2) * (t - t₀) ^ 2 := by
  have hb := hη.taylor_sub_bounds t₀ t
  have hnn : 0 ≤ η t - η t₀ - deriv η t₀ * (t - t₀) :=
    (mul_nonneg (by linarith) (sq_nonneg _)).trans hb.1
  rw [abs_of_nonneg hnn]
  exact hb.2

/-- Parabolic rescaling $\eta_{m, \sigma}(u) = \sigma^{-2} (\eta(m + \sigma u) - \eta(m) -
\sigma \eta'(m) u)$ of a univariate phase $\eta$ around center $m$ at scale $\sigma$. -/
noncomputable def rescalePhase (η : ℝ → ℝ) (m σ u : ℝ) : ℝ :=
  (η (m + σ * u) - η m - σ * deriv η m * u) / σ ^ 2

/-- Definitional equality unfolding `rescalePhase`. -/
lemma rescalePhase_def (η : ℝ → ℝ) (m σ u : ℝ) :
    rescalePhase η m σ u = (η (m + σ * u) - η m - σ * deriv η m * u) / σ ^ 2 := rfl

/-- Evaluation formula for the parabolically rescaled phase `rescalePhase`. -/
@[simp, grind =]
lemma rescalePhase_apply (η : ℝ → ℝ) (m σ u : ℝ) :
    rescalePhase η m σ u = (η (m + σ * u) - η m - σ * deriv η m * u) / σ ^ 2 := rfl

/-- Exact recovery identity $\eta(m + \sigma u) = \eta(m) + \eta'(m) (\sigma u) +
\sigma^2 \eta_{m, \sigma}(u)$ for $\sigma \ne 0$. -/
lemma rescalePhase_recover (η : ℝ → ℝ) (m : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (u : ℝ) :
    η (m + σ * u) = η m + deriv η m * (σ * u) + σ ^ 2 * rescalePhase η m σ u := by
  rw [rescalePhase_apply, mul_div_cancel₀ _ (pow_ne_zero 2 hσ)]
  ring

/-- Parabolic rescaling preserves `IsCurvedPhase` with the exact same curvature bounds
$c_\eta, M$. -/
theorem IsCurvedPhase.rescalePhase {η : ℝ → ℝ} {c_eta M : ℝ}
    (hη : IsCurvedPhase η c_eta M) (m : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsCurvedPhase (rescalePhase η m σ) c_eta M := by
  have hd1 : ∀ u, HasDerivAt (MeasureTheory.rescalePhase η m σ)
      ((deriv η (m + σ * u) - deriv η m) / σ) u := fun u ↦ by
    have haff : HasDerivAt (fun x ↦ m + σ * x) σ u := by
      simpa using ((hasDerivAt_id u).const_mul σ).const_add m
    have hcomp : HasDerivAt (fun x ↦ η (m + σ * x)) (deriv η (m + σ * u) * σ) u :=
      HasDerivAt.comp u (hη.1 (m + σ * u)).hasDerivAt haff
    have hlin : HasDerivAt (fun x ↦ σ * deriv η m * x) (σ * deriv η m) u := by
      simpa using (hasDerivAt_id u).const_mul (σ * deriv η m)
    have hnum := ((hcomp.sub_const (η m)).sub hlin).div_const (σ ^ 2)
    have hval : (deriv η (m + σ * u) * σ - σ * deriv η m) / σ ^ 2 =
        (deriv η (m + σ * u) - deriv η m) / σ := by
      field_simp [hσ]
    rw [← hval]
    exact hnum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd1_eq : deriv (MeasureTheory.rescalePhase η m σ) =
      fun u ↦ (deriv η (m + σ * u) - deriv η m) / σ :=
    funext fun u ↦ (hd1 u).deriv
  have hd2 : ∀ u, HasDerivAt (deriv (MeasureTheory.rescalePhase η m σ))
      (deriv (deriv η) (m + σ * u)) u := fun u ↦ by
    rw [hd1_eq]
    have haff : HasDerivAt (fun x ↦ m + σ * x) σ u := by
      simpa using ((hasDerivAt_id u).const_mul σ).const_add m
    have hcomp : HasDerivAt (deriv η ∘ fun x ↦ m + σ * x)
        (deriv (deriv η) (m + σ * u) * σ) u :=
      ((hη.2.1 (m + σ * u)).hasDerivAt).comp u haff
    have hdiv := (hcomp.sub_const (deriv η m)).div_const σ
    have hval : deriv (deriv η) (m + σ * u) * σ / σ = deriv (deriv η) (m + σ * u) := by
      field_simp [hσ]
    rw [← hval]
    exact hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨fun u ↦ (hd1 u).differentiableAt, fun u ↦ (hd2 u).differentiableAt, fun u ↦ ?_⟩
  rw [(hd2 u).deriv]
  exact hη.2.2 (m + σ * u)

/-! ### Global $C^2(\mathbb{R})$ Extension from `IsNonvanishingC2CurveOnUnitInterval` -/

/-- Global $C^2(\mathbb{R})$ extension of a $C^2([-1, 1])$ curve by matching second-order Taylor
polynomials at the endpoints $-1$ and $1$. -/
noncomputable def extendCurvedPhase (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < -1 then
    η (-1) + derivWithin η (Icc (-1) 1) (-1) * (t + 1) +
      (1 / 2) * iteratedDerivWithin 2 η (Icc (-1) 1) (-1) * (t + 1) ^ 2
  else if t ≤ 1 then
    η t
  else
    η 1 + derivWithin η (Icc (-1) 1) 1 * (t - 1) +
      (1 / 2) * iteratedDerivWithin 2 η (Icc (-1) 1) 1 * (t - 1) ^ 2

/-- On $[-1, 1]$, `extendCurvedPhase η` agrees identically with $\eta$. -/
lemma extendCurvedPhase_eq_of_mem_Icc (η : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    extendCurvedPhase η t = η t := by
  simp [extendCurvedPhase, not_lt.mpr ht.1, ht.2]

private noncomputable def extendCurvedPhaseDeriv (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < -1 then
    derivWithin η (Icc (-1) 1) (-1) +
      iteratedDerivWithin 2 η (Icc (-1) 1) (-1) * (t + 1)
  else if t ≤ 1 then
    derivWithin η (Icc (-1) 1) t
  else
    derivWithin η (Icc (-1) 1) 1 +
      iteratedDerivWithin 2 η (Icc (-1) 1) 1 * (t - 1)

private noncomputable def extendCurvedPhaseDeriv2 (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < -1 then iteratedDerivWithin 2 η (Icc (-1) 1) (-1)
  else if t ≤ 1 then iteratedDerivWithin 2 η (Icc (-1) 1) t
  else iteratedDerivWithin 2 η (Icc (-1) 1) 1

private lemma hasDerivAt_extendCurvedPhase {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Icc (-1) 1)) (t : ℝ) :
    HasDerivAt (extendCurvedPhase η) (extendCurvedPhaseDeriv η t) t := by
  let I : Set ℝ := Icc (-1) 1
  let d₁ : ℝ → ℝ := derivWithin η I
  let d₂ : ℝ → ℝ := iteratedDerivWithin 2 η I
  let pL : ℝ → ℝ := fun s ↦ η (-1) + d₁ (-1) * (s + 1) + (1 / 2) * d₂ (-1) * (s + 1) ^ 2
  let pR : ℝ → ℝ := fun s ↦ η 1 + d₁ 1 * (s - 1) + (1 / 2) * d₂ 1 * (s - 1) ^ 2
  have hpL : ∀ s, HasDerivAt pL (d₁ (-1) + d₂ (-1) * (s + 1)) s := fun s ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
    have h1 : HasDerivAt (fun x : ℝ ↦ d₁ (-1) * (x + 1)) (d₁ (-1) * 1) s := h0.const_mul (d₁ (-1))
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * d₂ (-1) * (x + 1) ^ 2)
        ((1 / 2) * d₂ (-1) * (2 * (s + 1) ^ (2 - 1) * 1)) s :=
      (h0.pow 2).const_mul ((1 / 2) * d₂ (-1))
    convert (h1.const_add (η (-1))).add h2 using 1
    ring
  have hpR : ∀ s, HasDerivAt pR (d₁ 1 + d₂ 1 * (s - 1)) s := fun s ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h1 : HasDerivAt (fun x : ℝ ↦ d₁ 1 * (x - 1)) (d₁ 1 * 1) s := h0.const_mul (d₁ 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * d₂ 1 * (x - 1) ^ 2)
        ((1 / 2) * d₂ 1 * (2 * (s - 1) ^ (2 - 1) * 1)) s :=
      (h0.pow 2).const_mul ((1 / 2) * d₂ 1)
    convert (h1.const_add (η 1)).add h2 using 1
    ring
  have hdiffI : DifferentiableOn ℝ η I := hη.differentiableOn (by norm_num)
  have hEqL : ∀ s ≤ (-1 : ℝ), extendCurvedPhase η s = pL s := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · simp [extendCurvedPhase, pL, d₁, d₂, I, hlt]
    · simp [extendCurvedPhase, pL, d₁, d₂, I]
  have hEqR : ∀ s ≥ (1 : ℝ), extendCurvedPhase η s = pR s := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hgt | rfl
    · simp [extendCurvedPhase, pR, d₁, d₂, I, not_lt.mpr (by linarith : (-1 : ℝ) ≤ s),
        not_le.mpr hgt]
    · simp [extendCurvedPhase, pR, d₁, d₂, I]
  by_cases hltL : t < -1
  · have hval : extendCurvedPhaseDeriv η t = d₁ (-1) + d₂ (-1) * (t + 1) := by
      simp [extendCurvedPhaseDeriv, d₁, d₂, I, hltL]
    rw [hval]
    refine (hpL t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hltL] with s hs
    exact hEqL s (le_of_lt hs)
  · by_cases hgtR : 1 < t
    · have hval : extendCurvedPhaseDeriv η t = d₁ 1 + d₂ 1 * (t - 1) := by
        simp [extendCurvedPhaseDeriv, d₁, d₂, I, hltL, not_le.mpr hgtR]
      rw [hval]
      refine (hpR t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgtR] with s hs
      exact hEqR s (le_of_lt hs)
    · have htI : t ∈ I := ⟨not_lt.mp hltL, not_lt.mp hgtR⟩
      have hval : extendCurvedPhaseDeriv η t = d₁ t := by
        simp [extendCurvedPhaseDeriv, d₁, I, hltL, htI.2]
      rw [hval]
      have hη_at : HasDerivWithinAt η (d₁ t) I t := (hdiffI t htI).hasDerivWithinAt
      by_cases heqL : t = -1
      · subst heqL
        have hleft : HasDerivWithinAt (extendCurvedPhase η) (d₁ (-1)) (Iic (-1)) (-1) := by
          have h1 : HasDerivWithinAt pL (d₁ (-1)) (Iic (-1)) (-1) := by
            simpa using (hpL (-1)).hasDerivWithinAt (s := Iic (-1))
          exact h1.congr (fun s hs ↦ hEqL s hs) (hEqL (-1) le_rfl)
        have hright : HasDerivWithinAt (extendCurvedPhase η) (d₁ (-1)) (Ici (-1)) (-1) := by
          have hI_mem : I ∈ 𝓝[Ici (-1 : ℝ)] (-1) :=
            mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num,
              fun s hs ↦ ⟨hs.2, le_of_lt hs.1⟩⟩
          exact (hη_at.congr (fun s hs ↦ extendCurvedPhase_eq_of_mem_Icc η hs)
            (extendCurvedPhase_eq_of_mem_Icc η htI)).mono_of_mem_nhdsWithin hI_mem
        simpa [Iic_union_Ici] using hleft.union hright
      · by_cases heqR : t = 1
        · subst heqR
          have hleft : HasDerivWithinAt (extendCurvedPhase η) (d₁ 1) (Iic 1) 1 := by
            have hI_mem : I ∈ 𝓝[Iic (1 : ℝ)] 1 :=
              mem_nhdsWithin.mpr ⟨Ioi (-1), isOpen_Ioi, by norm_num,
                fun s hs ↦ ⟨le_of_lt hs.1, hs.2⟩⟩
            exact (hη_at.congr (fun s hs ↦ extendCurvedPhase_eq_of_mem_Icc η hs)
              (extendCurvedPhase_eq_of_mem_Icc η htI)).mono_of_mem_nhdsWithin hI_mem
          have hright : HasDerivWithinAt (extendCurvedPhase η) (d₁ 1) (Ici 1) 1 := by
            have h1 : HasDerivWithinAt pR (d₁ 1) (Ici 1) 1 := by
              simpa using (hpR 1).hasDerivWithinAt (s := Ici 1)
            exact h1.congr (fun s hs ↦ hEqR s hs) (hEqR 1 le_rfl)
          simpa [Iic_union_Ici] using hleft.union hright
        · have ht_oo : t ∈ Ioo (-1 : ℝ) 1 :=
            ⟨lt_of_le_of_ne htI.1 (Ne.symm heqL), lt_of_le_of_ne htI.2 heqR⟩
          have hI_nhds : I ∈ 𝓝 t :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_oo) Ioo_subset_Icc_self
          have h_at : HasDerivAt η (d₁ t) t := hη_at.hasDerivAt hI_nhds
          refine h_at.congr_of_eventuallyEq ?_
          filter_upwards [hI_nhds] with s hs
          exact extendCurvedPhase_eq_of_mem_Icc η hs

private lemma hasDerivAt_extendCurvedPhaseDeriv {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 2 η (Icc (-1) 1)) (t : ℝ) :
    HasDerivAt (extendCurvedPhaseDeriv η) (extendCurvedPhaseDeriv2 η t) t := by
  let I : Set ℝ := Icc (-1) 1
  let d₁ : ℝ → ℝ := derivWithin η I
  let d₂ : ℝ → ℝ := iteratedDerivWithin 2 η I
  let qL : ℝ → ℝ := fun s ↦ d₁ (-1) + d₂ (-1) * (s + 1)
  let qR : ℝ → ℝ := fun s ↦ d₁ 1 + d₂ 1 * (s - 1)
  have hqL : ∀ s, HasDerivAt qL (d₂ (-1)) s := fun s ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
    simpa [qL] using (h0.const_mul (d₂ (-1))).const_add (d₁ (-1))
  have hqR : ∀ s, HasDerivAt qR (d₂ 1) s := fun s ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 s := (hasDerivAt_id s).sub_const 1
    simpa [qR] using (h0.const_mul (d₂ 1)).const_add (d₁ 1)
  have hcd1 : ContDiffOn ℝ 1 d₁ I :=
    hη.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by norm_num)
  have hdiff1 : DifferentiableOn ℝ d₁ I := hcd1.differentiableOn one_ne_zero
  have hd2_eq : d₂ = derivWithin d₁ I := by
    change iteratedDerivWithin (1 + 1) η I = derivWithin (derivWithin η I) I
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hEqI : ∀ s ∈ I, extendCurvedPhaseDeriv η s = d₁ s := fun s hs ↦ by
    simp [extendCurvedPhaseDeriv, d₁, I, not_lt.mpr hs.1, hs.2]
  have hEqL : ∀ s ≤ (-1 : ℝ), extendCurvedPhaseDeriv η s = qL s := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · simp [extendCurvedPhaseDeriv, qL, d₁, d₂, I, hlt]
    · simp [extendCurvedPhaseDeriv, qL, d₁, d₂, I]
  have hEqR : ∀ s ≥ (1 : ℝ), extendCurvedPhaseDeriv η s = qR s := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hgt | rfl
    · simp [extendCurvedPhaseDeriv, qR, d₁, d₂, I, not_lt.mpr (by linarith : (-1 : ℝ) ≤ s),
        not_le.mpr hgt]
    · simp [extendCurvedPhaseDeriv, qR, d₁, d₂, I]
  by_cases hltL : t < -1
  · have hval : extendCurvedPhaseDeriv2 η t = d₂ (-1) := by
      simp [extendCurvedPhaseDeriv2, d₂, I, hltL]
    rw [hval]
    refine (hqL t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hltL] with s hs
    exact hEqL s (le_of_lt hs)
  · by_cases hgtR : 1 < t
    · have hval : extendCurvedPhaseDeriv2 η t = d₂ 1 := by
        simp [extendCurvedPhaseDeriv2, d₂, I, hltL, not_le.mpr hgtR]
      rw [hval]
      refine (hqR t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgtR] with s hs
      exact hEqR s (le_of_lt hs)
    · have htI : t ∈ I := ⟨not_lt.mp hltL, not_lt.mp hgtR⟩
      have hval : extendCurvedPhaseDeriv2 η t = d₂ t := by
        simp [extendCurvedPhaseDeriv2, d₂, I, hltL, htI.2]
      rw [hval]
      have hd₁_at : HasDerivWithinAt d₁ (d₂ t) I t := by
        rw [hd2_eq]
        exact (hdiff1 t htI).hasDerivWithinAt
      by_cases heqL : t = -1
      · subst heqL
        have hleft : HasDerivWithinAt (extendCurvedPhaseDeriv η) (d₂ (-1)) (Iic (-1)) (-1) :=
          (hqL (-1)).hasDerivWithinAt.congr (fun s hs ↦ hEqL s hs) (hEqL (-1) le_rfl)
        have hright : HasDerivWithinAt (extendCurvedPhaseDeriv η) (d₂ (-1)) (Ici (-1)) (-1) := by
          have hI_mem : I ∈ 𝓝[Ici (-1 : ℝ)] (-1) :=
            mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num,
              fun s hs ↦ ⟨hs.2, le_of_lt hs.1⟩⟩
          exact (hd₁_at.congr (fun s hs ↦ hEqI s hs) (hEqI (-1) htI)).mono_of_mem_nhdsWithin hI_mem
        simpa [Iic_union_Ici] using hleft.union hright
      · by_cases heqR : t = 1
        · subst heqR
          have hleft : HasDerivWithinAt (extendCurvedPhaseDeriv η) (d₂ 1) (Iic 1) 1 := by
            have hI_mem : I ∈ 𝓝[Iic (1 : ℝ)] 1 :=
              mem_nhdsWithin.mpr ⟨Ioi (-1), isOpen_Ioi, by norm_num,
                fun s hs ↦ ⟨le_of_lt hs.1, hs.2⟩⟩
            exact (hd₁_at.congr (fun s hs ↦ hEqI s hs) (hEqI 1 htI)).mono_of_mem_nhdsWithin hI_mem
          have hright : HasDerivWithinAt (extendCurvedPhaseDeriv η) (d₂ 1) (Ici 1) 1 :=
            (hqR 1).hasDerivWithinAt.congr (fun s hs ↦ hEqR s hs) (hEqR 1 le_rfl)
          simpa [Iic_union_Ici] using hleft.union hright
        · have ht_oo : t ∈ Ioo (-1 : ℝ) 1 :=
            ⟨lt_of_le_of_ne htI.1 (Ne.symm heqL), lt_of_le_of_ne htI.2 heqR⟩
          have hI_nhds : I ∈ 𝓝 t :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_oo) Ioo_subset_Icc_self
          have h_at : HasDerivAt d₁ (d₂ t) t := hd₁_at.hasDerivAt hI_nhds
          refine h_at.congr_of_eventuallyEq ?_
          filter_upwards [hI_nhds] with s hs
          exact hEqI s hs

/-- Sign constancy and global $C^2(\mathbb{R})$ extension of a nonvanishing $C^2([-1, 1])$ curve:
there exists a sign $s \in \{-1, 1\}$ and a global pinched phase $\tilde{\eta}$ satisfying
`IsCurvedPhase ηe c_eta M` such that $\tilde{\eta}(t) = s \cdot \eta(t)$ on $[-1, 1]$. -/
theorem exists_sign_extendCurvedPhase {η : ℝ → ℝ} {M c_eta : ℝ}
    (hη : IsNonvanishingC2CurveOnUnitInterval η M c_eta) :
    (∃ ηe : ℝ → ℝ, IsCurvedPhase ηe c_eta M ∧ EqOn ηe η (Icc (-1) 1)) ∨
      (∃ ηe : ℝ → ℝ, IsCurvedPhase ηe c_eta M ∧ EqOn ηe (fun t ↦ -η t) (Icc (-1) 1)) := by
  let I : Set ℝ := Icc (-1) 1
  have hcd : ContDiffOn ℝ 2 η I := hη.2.2.1
  have hc : 0 < c_eta := hη.2.1
  have hcont2 : ContinuousOn (iteratedDerivWithin 2 η I) I :=
    hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by norm_num))
  have hne0 : ∀ t ∈ I, iteratedDerivWithin 2 η I t ≠ 0 := fun t ht h0 ↦ by
    have hge := (hη.2.2.2 t ht).2.2.1
    rw [h0, abs_zero] at hge
    linarith
  have hsign : (∀ t ∈ I, c_eta ≤ iteratedDerivWithin 2 η I t) ∨
      (∀ t ∈ I, iteratedDerivWithin 2 η I t ≤ -c_eta) := by
    by_cases hpos0 : 0 < iteratedDerivWithin 2 η I 0
    · left
      intro t ht
      have hpos : 0 < iteratedDerivWithin 2 η I t := by
        by_contra hle
        have hlt : iteratedDerivWithin 2 η I t < 0 :=
          lt_of_le_of_ne (not_lt.mp hle) (hne0 t ht)
        have h0mem : (0 : ℝ) ∈ Icc (iteratedDerivWithin 2 η I t) (iteratedDerivWithin 2 η I 0) :=
          ⟨hlt.le, hpos0.le⟩
        have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
        obtain ⟨u, huI, hu0⟩ :=
          isPreconnected_Icc.intermediate_value ht h0I hcont2 h0mem
        exact hne0 u huI hu0
      have hge := (hη.2.2.2 t ht).2.2.1
      rwa [abs_of_pos hpos] at hge
    · right
      have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
      have hneg0 : iteratedDerivWithin 2 η I 0 < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos0) (hne0 0 h0I)
      intro t ht
      have hneg : iteratedDerivWithin 2 η I t < 0 := by
        by_contra hge
        have hpos : 0 < iteratedDerivWithin 2 η I t :=
          lt_of_le_of_ne (not_lt.mp hge) (hne0 t ht).symm
        have h0mem : (0 : ℝ) ∈ Icc (iteratedDerivWithin 2 η I 0) (iteratedDerivWithin 2 η I t) :=
          ⟨hneg0.le, hpos.le⟩
        obtain ⟨u, huI, hu0⟩ :=
          isPreconnected_Icc.intermediate_value h0I ht hcont2 h0mem
        exact hne0 u huI hu0
      have hge := (hη.2.2.2 t ht).2.2.1
      rw [abs_of_neg hneg] at hge
      linarith
  have buildExt : ∀ {ψ : ℝ → ℝ}, ContDiffOn ℝ 2 ψ I →
      (∀ t ∈ I, c_eta ≤ iteratedDerivWithin 2 ψ I t ∧ iteratedDerivWithin 2 ψ I t ≤ M) →
      IsCurvedPhase (extendCurvedPhase ψ) c_eta M ∧ EqOn (extendCurvedPhase ψ) ψ I := by
    intro ψ hψ hbd
    have hd1 : ∀ t, HasDerivAt (extendCurvedPhase ψ) (extendCurvedPhaseDeriv ψ t) t :=
      hasDerivAt_extendCurvedPhase hψ
    have hd1_eq : deriv (extendCurvedPhase ψ) = extendCurvedPhaseDeriv ψ :=
      funext fun t ↦ (hd1 t).deriv
    have hd2 : ∀ t, HasDerivAt (deriv (extendCurvedPhase ψ)) (extendCurvedPhaseDeriv2 ψ t) t := by
      rw [hd1_eq]
      exact hasDerivAt_extendCurvedPhaseDeriv hψ
    refine ⟨⟨fun t ↦ (hd1 t).differentiableAt, fun t ↦ (hd2 t).differentiableAt, fun t ↦ ?_⟩,
      fun t ht ↦ extendCurvedPhase_eq_of_mem_Icc ψ ht⟩
    rw [(hd2 t).deriv]
    dsimp only [extendCurvedPhaseDeriv2]
    split_ifs with h1 h2
    · exact hbd (-1) ⟨by norm_num, by norm_num⟩
    · exact hbd t ⟨not_lt.mp h1, h2⟩
    · exact hbd 1 ⟨by norm_num, by norm_num⟩
  rcases hsign with hpos | hneg
  · left
    exact ⟨extendCurvedPhase η, buildExt hcd fun t ht ↦
      ⟨hpos t ht, (le_abs_self _).trans (hη.2.2.2 t ht).2.2.2⟩⟩
  · right
    have hcd_neg : ContDiffOn ℝ 2 (fun t ↦ -η t) I := hcd.neg
    have hd2_neg : ∀ t ∈ I, iteratedDerivWithin 2 (fun s ↦ -η s) I t =
        -iteratedDerivWithin 2 η I t := fun t ht ↦ by
      have h1 : iteratedDerivWithin 2 (fun s ↦ -η s) I =
          derivWithin (derivWithin (fun s ↦ -η s) I) I := by
        change iteratedDerivWithin (1 + 1) _ I = _
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have h2 : iteratedDerivWithin 2 η I = derivWithin (derivWithin η I) I := by
        change iteratedDerivWithin (1 + 1) _ I = _
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have hdiff1 : DifferentiableOn ℝ η I := hcd.differentiableOn (by decide)
      have hdiff2 : DifferentiableOn ℝ (derivWithin η I) I := by
        simpa only [iteratedDerivWithin_one] using
          hcd.differentiableOn_iteratedDerivWithin (m := 1) (by decide)
            (uniqueDiffOn_Icc (by norm_num))
      have hd1_eq : EqOn (derivWithin (fun s ↦ -η s) I) (fun s ↦ -derivWithin η I s) I := by
        intro s hs
        exact ((hdiff1 s hs).hasDerivWithinAt.neg).derivWithin
          (uniqueDiffOn_Icc (by norm_num) s hs)
      rw [h1, h2, derivWithin_congr hd1_eq (hd1_eq ht)]
      exact ((hdiff2 t ht).hasDerivWithinAt.neg).derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht)
    exact ⟨extendCurvedPhase (fun t ↦ -η t), buildExt hcd_neg fun t ht ↦ by
      rw [hd2_neg t ht]
      refine ⟨by linarith [hneg t ht], ?_⟩
      have habs := (hη.2.2.2 t ht).2.2.2
      linarith [neg_le_abs (iteratedDerivWithin 2 η I t)]⟩

end CurvedPhase

/-! ### Curve Neighborhoods and Fourier Packets -/

section CurvePacket

/-- Vertical $\delta$-neighborhood of the graph of $\eta : \mathbb{R} \to \mathbb{R}$ above
$I \subseteq \mathbb{R}$ inside $\mathbb{R}^2$. -/
def curveNbhd (η : ℝ → ℝ) (δ : ℝ) (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ I ∧ |ξ 1 - η (ξ 0)| ≤ δ}

/-- Definitional equality unfolding `curveNbhd`. -/
lemma curveNbhd_def (η : ℝ → ℝ) (δ : ℝ) (I : Set ℝ) :
    curveNbhd η δ I = {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ I ∧ |ξ 1 - η (ξ 0)| ≤ δ} := rfl

/-- Membership characterization for the vertical curve neighborhood `curveNbhd`. -/
@[simp, grind =]
lemma mem_curveNbhd_iff {η : ℝ → ℝ} {δ : ℝ} {I : Set ℝ} {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ curveNbhd η δ I ↔ ξ 0 ∈ I ∧ |ξ 1 - η (ξ 0)| ≤ δ := Iff.rfl

/-- Monotonicity of `curveNbhd` in thickness and base interval. -/
lemma curveNbhd_mono {η : ℝ → ℝ} {δ₁ δ₂ : ℝ} {I₁ I₂ : Set ℝ}
    (hδ : δ₁ ≤ δ₂) (hI : I₁ ⊆ I₂) :
    curveNbhd η δ₁ I₁ ⊆ curveNbhd η δ₂ I₂ :=
  fun _ hξ ↦ ⟨hI hξ.1, hξ.2.trans hδ⟩

/-- Vertical curve neighborhoods over bounded base sets are bounded when $\eta$ is continuous. -/
theorem isBounded_curveNbhd {η : ℝ → ℝ} (hη : Continuous η) (δ : ℝ) {I : Set ℝ}
    (hI : Bornology.IsBounded I) : Bornology.IsBounded (curveNbhd η δ I) := by
  obtain ⟨R, hR⟩ := hI.subset_closedBall 0
  let R' : ℝ := max R 0
  have hI' : ∀ t ∈ I, |t| ≤ R' := fun t ht ↦ by
    have h1 : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ht
    exact h1.trans (le_max_left R 0)
  have hcomp : IsCompact (Icc (-R') R') := isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hη.continuousOn
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R' + (max δ 0 + max B 0), fun ξ hξ ↦ ?_⟩
  have h0 : |ξ 0| ≤ R' := hI' (ξ 0) hξ.1
  have h0mem : ξ 0 ∈ Icc (-R') R' := abs_le.mp h0
  have hη_bd_raw : |η (ξ 0)| ≤ B := by simpa [Real.norm_eq_abs] using hB (ξ 0) h0mem
  have hη_bd : |η (ξ 0)| ≤ max B 0 := hη_bd_raw.trans (le_max_left B 0)
  have h1 : |ξ 1| ≤ max δ 0 + max B 0 := by
    have htri := abs_sub_abs_le_abs_sub (ξ 1) (η (ξ 0))
    have h2 : |ξ 1 - η (ξ 0)| ≤ max δ 0 := hξ.2.trans (le_max_left δ 0)
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  have hR'0 : 0 ≤ R' := le_max_right R 0
  have h1nn : 0 ≤ max δ 0 + max B 0 := add_nonneg (le_max_right δ 0) (le_max_right B 0)
  have hnorm_sq : ‖ξ‖ ^ 2 ≤ (R' + (max δ 0 + max B 0)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq0 : (ξ 0) ^ 2 ≤ R' ^ 2 := by
      rw [← sq_abs (ξ 0)]
      nlinarith [abs_nonneg (ξ 0), h0]
    have hsq1 : (ξ 1) ^ 2 ≤ (max δ 0 + max B 0) ^ 2 := by
      rw [← sq_abs (ξ 1)]
      nlinarith [abs_nonneg (ξ 1), h1]
    nlinarith
  nlinarith [norm_nonneg ξ]

/-- Continuous integrable functions on $\mathbb{R}^2$ whose Fourier transform vanishes pointwise
outside a frequency set $S \subseteq \mathbb{R}^2$. -/
def IsCurvePacket (S : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  Continuous g ∧ Integrable g volume ∧ ∀ ξ, ξ ∉ S → 𝓕 g ξ = 0

/-- Definitional equality unfolding `IsCurvePacket`. -/
lemma isCurvePacket_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsCurvePacket S g = (Continuous g ∧ Integrable g volume ∧ ∀ ξ, ξ ∉ S → 𝓕 g ξ = 0) := rfl

/-- Unfolding characterization of `IsCurvePacket`. -/
@[grind =]
lemma isCurvePacket_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsCurvePacket S g ↔ Continuous g ∧ Integrable g volume ∧ ∀ ξ, ξ ∉ S → 𝓕 g ξ = 0 := Iff.rfl

/-- The identically zero function is a curve packet on every frequency set $S$. -/
lemma isCurvePacket_zero (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCurvePacket S 0 :=
  ⟨continuous_const, integrable_zero _ _ _, fun _ _ ↦ by simp [Real.fourier_eq]⟩

/-- The constant function $1$ on $\mathbb{R}^2$ fails `IsCurvePacket` on every frequency set $S$,
since it is not integrable with respect to Lebesgue measure. -/
theorem not_isCurvePacket_const_one (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsCurvePacket S (fun _ ↦ (1 : ℂ)) := by
  intro h
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (integrable_const_iff.mp h.2.1).resolve_left one_ne_zero
  exact (measure_lt_top (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ).ne (by simp)

/-- Monotonicity of `IsCurvePacket` in the frequency support set $S$. -/
lemma IsCurvePacket.mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hS : S₁ ⊆ S₂) (hg : IsCurvePacket S₁ g) :
    IsCurvePacket S₂ g :=
  ⟨hg.1, hg.2.1, fun ξ hξ ↦ hg.2.2 ξ (fun h ↦ hξ (hS h))⟩

/-- Closure of curve packets on a frequency set $S$ under pointwise addition. -/
lemma IsCurvePacket.add {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg₁ : IsCurvePacket S g₁) (hg₂ : IsCurvePacket S g₂) :
    IsCurvePacket S (g₁ + g₂) := by
  refine ⟨hg₁.1.add hg₂.1, hg₁.2.1.add hg₂.2.1, fun ξ hξ ↦ ?_⟩
  have hadd : 𝓕 (g₁ + g₂) ξ = 𝓕 g₁ ξ + 𝓕 g₂ ξ := by
    simp only [Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hg₁.2.1)
      ((Real.fourierIntegral_convergent_iff ξ).2 hg₂.2.1)
  rw [hadd, hg₁.2.2 ξ hξ, hg₂.2.2 ξ hξ, add_zero]

/-- Closure of curve packets on a frequency set $S$ under complex scalar multiplication. -/
lemma IsCurvePacket.smul {S : Set (EuclideanSpace ℝ (Fin 2))}
    (c : ℂ) {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : IsCurvePacket S g) :
    IsCurvePacket S (c • g) := by
  refine ⟨hg.1.const_smul c, hg.2.1.smul c, fun ξ hξ ↦ ?_⟩
  have hsmul : 𝓕 (c • g) ξ = c • 𝓕 g ξ := by
    simp only [Real.fourier_eq, Pi.smul_apply, smul_comm (𝐞 (-⟪_, ξ⟫_ℝ)) c]
    exact integral_smul c _
  rw [hsmul, hg.2.2 ξ hξ, smul_zero]

/-- Closure of curve packets on a frequency set $S$ under finite sums. -/
lemma isCurvePacket_finset_sum {ι : Type*} (s : Finset ι)
    {S : Set (EuclideanSpace ℝ (Fin 2))} {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ∀ i ∈ s, IsCurvePacket S (f i)) :
    IsCurvePacket S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCurvePacket_zero S
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every Schwartz function whose Fourier topological support lies in $S$ is an `IsCurvePacket`. -/
theorem isCurvePacket_of_schwartz {S : Set (EuclideanSpace ℝ (Fin 2))}
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ)) ⊆ S) :
    IsCurvePacket S f :=
  ⟨f.continuous, f.integrable, fun _ hξ ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hξ (hf h))⟩

/-- A curve packet with bounded frequency support has compactly supported continuous (hence
integrable) Fourier transform. -/
theorem IsCurvePacket.hasCompactSupport_fourier {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hS : Bornology.IsBounded S)
    (hg : IsCurvePacket S g) : HasCompactSupport (𝓕 g) := by
  refine HasCompactSupport.of_support_subset_isCompact hS.isCompact_closure ?_
  intro ξ hξ
  refine subset_closure ?_
  by_contra hnot
  exact hξ (hg.2.2 ξ hnot)

/-- A bounded-support curve packet has integrable Fourier transform on $\mathbb{R}^2$. -/
theorem IsCurvePacket.integrable_fourier {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hS : Bornology.IsBounded S)
    (hg : IsCurvePacket S g) : Integrable (𝓕 g) volume :=
  hg.2.1.continuous_fourier.integrable_of_hasCompactSupport (hg.hasCompactSupport_fourier hS)

/-- Fourier inversion for a bounded-support curve packet: $\mathcal{F}^{-1}(\mathcal{F} g) = g$. -/
theorem IsCurvePacket.fourierInv_fourier_eq {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hS : Bornology.IsBounded S)
    (hg : IsCurvePacket S g) : 𝓕⁻ (𝓕 g) = g :=
  hg.1.fourierInv_fourier_eq hg.2.1 (hg.integrable_fourier hS)

/-- Uniform $L^\infty$ bound for a bounded-support curve packet via Fourier inversion. -/
theorem IsCurvePacket.bdd_norm {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hS : Bornology.IsBounded S)
    (hg : IsCurvePacket S g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := by
  refine ⟨∫ ξ, ‖𝓕 g ξ‖ ∂volume, integral_nonneg fun _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  have hinv := congrFun (hg.fourierInv_fourier_eq hS) x
  rw [← hinv, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp)

/-- Every bounded-support curve packet lies in $L^p(\mathbb{R}^2)$ for all $1 \le p \le \infty$. -/
theorem IsCurvePacket.memLp {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hS : Bornology.IsBounded S)
    (hg : IsCurvePacket S g) {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp g p volume := by
  obtain ⟨C, _, hbdd⟩ := hg.bdd_norm hS
  have h1 : MemLp g 1 volume := memLp_one_iff_integrable.mpr hg.2.1
  have htop : MemLp g ∞ volume :=
    memLp_top_of_bound hg.1.aestronglyMeasurable C (Eventually.of_forall hbdd)
  exact h1.of_le_of_le htop one_ne_zero hp le_top

/-- Pointwise product of two bounded-support curve packets is a curve packet on the Minkowski sum
of their frequency supports. -/
theorem IsCurvePacket.mul {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hS₁ : Bornology.IsBounded S₁) (hS₂ : Bornology.IsBounded S₂)
    (hg₁ : IsCurvePacket S₁ g₁) (hg₂ : IsCurvePacket S₂ g₂) :
    IsCurvePacket (S₁ + S₂) (fun x ↦ g₁ x * g₂ x) := by
  obtain ⟨C₁, hC₁, hbdd₁⟩ := hg₁.bdd_norm hS₁
  have hint_prod : Integrable (fun x ↦ g₁ x * g₂ x) volume :=
    (hg₂.2.1.norm.const_mul C₁).mono (hg₁.1.mul hg₂.1).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hC₁ (norm_nonneg _)), norm_mul]
        exact mul_le_mul_of_nonneg_right (hbdd₁ x) (norm_nonneg _))
  have hF₁ : Integrable (𝓕 g₁) volume := hg₁.integrable_fourier hS₁
  have hF₂ : Integrable (𝓕 g₂) volume := hg₂.integrable_fourier hS₂
  let h : EuclideanSpace ℝ (Fin 2) → ℂ := (𝓕 g₁) ⋆[ContinuousLinearMap.mul ℂ ℂ] (𝓕 g₂)
  have hh_int : Integrable h volume := hF₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hF₂
  have hh_cont : Continuous h :=
    (hg₁.hasCompactSupport_fourier hS₁).continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ)
      hg₁.2.1.continuous_fourier hF₂.locallyIntegrable
  have hinv : 𝓕⁻ h = fun x ↦ g₁ x * g₂ x := by
    ext x
    rw [Real.fourierInv_mul_convolution_eq hF₁ hF₂ x,
      hg₁.fourierInv_fourier_eq hS₁, hg₂.fourierInv_fourier_eq hS₂]
  have hFh_int : Integrable (𝓕 h) volume := by
    have hFh_eq : 𝓕 h = fun x ↦ (fun y ↦ g₁ y * g₂ y) (-x) := by
      ext x
      have hx : 𝓕 h x = 𝓕⁻ h (-x) := by
        simp [Real.fourier_eq, Real.fourierInv_eq]
      rw [hx, hinv]
    rw [hFh_eq]
    exact hint_prod.comp_neg
  have hF_prod : 𝓕 (fun x ↦ g₁ x * g₂ x) = h := by
    rw [← hinv]
    exact hh_cont.fourier_fourierInv_eq hh_int hFh_int
  refine ⟨hg₁.1.mul hg₂.1, hint_prod, fun ξ hξ ↦ ?_⟩
  rw [hF_prod]
  change ∫ η, 𝓕 g₁ η * 𝓕 g₂ (ξ - η) ∂volume = 0
  refine integral_eq_zero_of_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hη : η ∈ S₁
  · have hsub : ξ - η ∉ S₂ := fun h2 ↦ hξ ⟨η, hη, ξ - η, h2, add_sub_cancel η ξ⟩
    rw [hg₂.2.2 (ξ - η) hsub, mul_zero]
  · rw [hg₁.2.2 η hη, zero_mul]

/-- Complex conjugation negates the frequency support of a curve packet. -/
theorem IsCurvePacket.conj {S : Set (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : IsCurvePacket S g) :
    IsCurvePacket (-S) (fun x ↦ star (g x)) := by
  refine ⟨continuous_star.comp hg.1,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg.2.1, fun ξ hξ ↦ ?_⟩
  have hF : 𝓕 (fun x ↦ star (g x)) ξ = star (𝓕 g (-ξ)) := by
    simp only [Real.fourier_eq, inner_neg_right, neg_neg, Complex.star_def]
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv]
  rw [hF, hg.2.2 (-ξ) (by simpa [Set.mem_neg] using hξ), star_zero]

/-- Plancherel $L^2$ orthogonality for curve packets with disjoint bounded frequency supports:
$\int_{\mathbb{R}^2} g_1(x) \overline{g_2(x)}\,dx = 0$. -/
theorem IsCurvePacket.integral_mul_conj_eq_zero {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hS₁ : Bornology.IsBounded S₁) (hS₂ : Bornology.IsBounded S₂)
    (hg₁ : IsCurvePacket S₁ g₁) (hg₂ : IsCurvePacket S₂ g₂) (hdisj : Disjoint S₁ S₂) :
    ∫ x, g₁ x * star (g₂ x) ∂volume = 0 := by
  have hm₁ : MemLp g₁ 2 volume := hg₁.memLp hS₁ (by norm_num)
  have hm₂ : MemLp g₂ 2 volume := hg₂.memLp hS₂ (by norm_num)
  let u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hm₁.toLp g₁
  let u₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hm₂.toLp g₂
  have h1 : ∫ x, g₁ x * star (g₂ x) ∂volume = ⟪u₂, u₁⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, Complex.star_def, mul_comm]
  have h3 : ⟪𝓕 u₂, 𝓕 u₁⟫_ℂ = ∫ ξ, ⟪𝓕 g₂ ξ, 𝓕 g₁ ξ⟫_ℂ ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg₁.2.1.coeFn_fourier_toLp hm₁, hg₂.2.1.coeFn_fourier_toLp hm₂] with ξ hξ₁ hξ₂
    rw [hξ₁, hξ₂]
  rw [h1, (Lp.inner_fourier_eq u₂ u₁).symm, h3]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hmem : ξ ∈ S₁
  · rw [hg₂.2.2 ξ (Set.disjoint_left.1 hdisj hmem), inner_zero_left]
  · rw [hg₁.2.2 ξ hmem, inner_zero_right]

end CurvePacket

/-! ### Vertical Reflection and Parabolic Rescaling on $\mathbb{R}^2$ -/

section ReflectionAndRescaling

/-- Vertical reflection $(x_0, x_1) \mapsto (x_0, -x_1)$ on $\mathbb{R}^2$. -/
noncomputable def reflectYCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
      invFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }

/-- First-coordinate action of vertical reflection `reflectYCLE`. -/
@[simp, grind =]
lemma reflectYCLE_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : reflectYCLE x 0 = x 0 := rfl

/-- Second-coordinate action of vertical reflection `reflectYCLE`. -/
@[simp, grind =]
lemma reflectYCLE_apply_one (x : EuclideanSpace ℝ (Fin 2)) : reflectYCLE x 1 = -x 1 := rfl

/-- Vertical reflection `reflectYCLE` is an involution. -/
@[simp]
lemma reflectYCLE_symm : reflectYCLE.symm = reflectYCLE := by
  ext x i; fin_cases i <;> rfl

/-- Determinant of vertical reflection `reflectYCLE` equals $-1$. -/
lemma reflectYCLE_det : reflectYCLE.toLinearEquiv.toLinearMap.det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b reflectYCLE.toLinearEquiv.toLinearMap 0 0 = 1 := by
    simp [b, LinearMap.toMatrix_apply, reflectYCLE]
  have h01 : LinearMap.toMatrix b b reflectYCLE.toLinearEquiv.toLinearMap 0 1 = 0 := by
    simp [b, LinearMap.toMatrix_apply, reflectYCLE]
  have h10 : LinearMap.toMatrix b b reflectYCLE.toLinearEquiv.toLinearMap 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, reflectYCLE]
  have h11 : LinearMap.toMatrix b b reflectYCLE.toLinearEquiv.toLinearMap 1 1 = -1 := by
    simp [b, LinearMap.toMatrix_apply, reflectYCLE]
  rw [h00, h01, h10, h11]; ring

private lemma reflectYCLE_symm_adjoint (ξ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousLinearMap.adjoint (reflectYCLE.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ξ =
      reflectYCLE ξ := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    ContinuousLinearEquiv.coe_coe, reflectYCLE_symm, reflectYCLE_apply_zero, reflectYCLE_apply_one]
  ring

/-- Vertical reflection `reflectYCLE` preserves Lebesgue measure on $\mathbb{R}^2$. -/
lemma map_reflectYCLE_volume :
    Measure.map reflectYCLE (volume : Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (f := reflectYCLE.toLinearEquiv.toLinearMap) (by rw [reflectYCLE_det]; norm_num)
  simpa [reflectYCLE_det] using h

/-- Vertical reflection preserves $L^p$ norms on $\mathbb{R}^2$. -/
theorem eLpNorm_comp_reflectYCLE (g : EuclideanSpace ℝ (Fin 2) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (g ∘ reflectYCLE) p volume = eLpNorm g p volume := by
  have hmap : Measure.map reflectYCLE.toHomeomorph.toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) = (1 : ℝ≥0∞) • volume := by
    simpa [one_smul] using map_reflectYCLE_volume
  simpa using eLpNorm_comp_measurableEquiv_of_map_eq_smul
    reflectYCLE.toHomeomorph.toMeasurableEquiv one_ne_zero ENNReal.one_ne_top hmap p g

/-- Vertical reflection maps a curve packet supported in `curveNbhd η δ I` to a curve packet
supported in `curveNbhd (-η) δ I`. -/
theorem IsCurvePacket.comp_reflectYCLE {η : ℝ → ℝ} {δ : ℝ} {I : Set ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : IsCurvePacket (curveNbhd η δ I) g) :
    IsCurvePacket (curveNbhd (fun t ↦ -η t) δ I) (g ∘ reflectYCLE) := by
  have hmp : MeasurePreserving reflectYCLE volume volume :=
    ⟨reflectYCLE.continuous.measurable, map_reflectYCLE_volume⟩
  refine ⟨hg.1.comp reflectYCLE.continuous,
    hmp.integrable_comp_emb reflectYCLE.toHomeomorph.measurableEmbedding |>.mpr hg.2.1,
    fun ξ hξ ↦ ?_⟩
  rw [reflectYCLE.fourier_comp, reflectYCLE_det, abs_neg, abs_one, inv_one, one_smul,
    reflectYCLE_symm_adjoint]
  refine hg.2.2 (reflectYCLE ξ) fun hmem ↦ hξ ?_
  rw [mem_curveNbhd_iff] at hmem ⊢
  refine ⟨by simpa using hmem.1, ?_⟩
  have h1 : |-ξ 1 - η (ξ 0)| ≤ δ := by simpa using hmem.2
  have heq : |ξ 1 - -η (ξ 0)| = |-ξ 1 - η (ξ 0)| := by
    rw [show ξ 1 - -η (ξ 0) = -(-ξ 1 - η (ξ 0)) by ring, abs_neg]
  rwa [heq]

/-- Spatial parabolic linear equivalence $B_{s, \sigma}(y_0, y_1) =
(\sigma^{-1} y_0 - s \sigma^{-2} y_1, \sigma^{-2} y_1)$ on $\mathbb{R}^2$, whose inverse adjoint
is the frequency parabolic map $(u, v) \mapsto (\sigma u, \sigma s u + \sigma^2 v)$. -/
noncomputable def parabolicCLE (s σ : ℝ) (hσ : σ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ WithLp.toLp 2 ![σ⁻¹ * y 0 - s * (σ ^ 2)⁻¹ * y 1, (σ ^ 2)⁻¹ * y 1]
      invFun := fun y ↦ WithLp.toLp 2 ![σ * y 0 + σ * s * y 1, σ ^ 2 * y 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> (simp; ring)
      left_inv := fun y ↦ by
        ext i; fin_cases i
        · simp; field_simp [hσ]; ring
        · simp; field_simp [hσ]
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · simp; field_simp [hσ]; ring
        · simp; field_simp [hσ] }

/-- First-coordinate formula for the spatial parabolic map `parabolicCLE`. -/
@[simp, grind =]
lemma parabolicCLE_apply_zero (s σ : ℝ) (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    parabolicCLE s σ hσ y 0 = σ⁻¹ * y 0 - s * (σ ^ 2)⁻¹ * y 1 := rfl

/-- Second-coordinate formula for the spatial parabolic map `parabolicCLE`. -/
@[simp, grind =]
lemma parabolicCLE_apply_one (s σ : ℝ) (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    parabolicCLE s σ hσ y 1 = (σ ^ 2)⁻¹ * y 1 := rfl

/-- First-coordinate formula for the inverse spatial parabolic map `(parabolicCLE s σ hσ).symm`. -/
@[simp, grind =]
lemma parabolicCLE_symm_apply_zero (s σ : ℝ) (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    (parabolicCLE s σ hσ).symm y 0 = σ * y 0 + σ * s * y 1 := rfl

/-- Second-coordinate formula for the inverse spatial parabolic map `(parabolicCLE s σ hσ).symm`. -/
@[simp, grind =]
lemma parabolicCLE_symm_apply_one (s σ : ℝ) (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    (parabolicCLE s σ hσ).symm y 1 = σ ^ 2 * y 1 := rfl

/-- Determinant of the spatial parabolic map `parabolicCLE s σ hσ` equals $\sigma^{-3}$. -/
lemma parabolicCLE_det (s σ : ℝ) (hσ : σ ≠ 0) :
    (parabolicCLE s σ hσ).toLinearEquiv.toLinearMap.det = (σ ^ 3)⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b (parabolicCLE s σ hσ).toLinearEquiv.toLinearMap 0 0 =
      σ⁻¹ := by
    simp [b, LinearMap.toMatrix_apply, parabolicCLE]
  have h10 : LinearMap.toMatrix b b (parabolicCLE s σ hσ).toLinearEquiv.toLinearMap 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, parabolicCLE]
  have h11 : LinearMap.toMatrix b b (parabolicCLE s σ hσ).toLinearEquiv.toLinearMap 1 1 =
      (σ ^ 2)⁻¹ := by
    simp [b, LinearMap.toMatrix_apply, parabolicCLE]
  rw [h00, h10, h11, mul_zero, sub_zero]
  field_simp [hσ]

private lemma parabolicCLE_symm_adjoint (s σ : ℝ) (hσ : σ ≠ 0) (ζ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousLinearMap.adjoint ((parabolicCLE s σ hσ).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) ζ =
      WithLp.toLp 2 ![σ * ζ 0, σ * s * ζ 0 + σ ^ 2 * ζ 1] := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    ContinuousLinearEquiv.coe_coe, parabolicCLE_symm_apply_zero, parabolicCLE_symm_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Pushforward of Lebesgue measure on $\mathbb{R}^2$ under `parabolicCLE s σ hσ` scales volume
by $\lvert \sigma^3 \rvert$. -/
lemma map_parabolicCLE_volume (s σ : ℝ) (hσ : σ ≠ 0) :
    Measure.map (parabolicCLE s σ hσ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal |σ ^ 3| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (f := (parabolicCLE s σ hσ).toLinearEquiv.toLinearMap)
    (by rw [parabolicCLE_det]; exact inv_ne_zero (pow_ne_zero 3 hσ))
  simpa [parabolicCLE_det, abs_inv] using h

/-- Modulated parabolic rescaling of a function $g : \mathbb{R}^2 \to \mathbb{C}$ around
frequency basepoint $\xi_0 = (m, \eta(m))$ with slope $s$ and horizontal scale $\sigma \ne 0$:
$\tilde{g}(y) = \mathbf{e}(-\langle B_{s, \sigma} y, \xi_0 \rangle) \, g(B_{s, \sigma} y)$. -/
noncomputable def rescalePacket (ξ₀ : EuclideanSpace ℝ (Fin 2)) (s σ : ℝ) (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  𝐞 (-⟪parabolicCLE s σ hσ y, ξ₀⟫_ℝ) • g (parabolicCLE s σ hσ y)

/-- Definitional equality unfolding `rescalePacket`. -/
lemma rescalePacket_def (ξ₀ : EuclideanSpace ℝ (Fin 2)) (s σ : ℝ) (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (y : EuclideanSpace ℝ (Fin 2)) :
    rescalePacket ξ₀ s σ hσ g y =
      𝐞 (-⟪parabolicCLE s σ hσ y, ξ₀⟫_ℝ) • g (parabolicCLE s σ hσ y) := rfl

/-- Pointwise evaluation formula for `rescalePacket`. -/
@[simp, grind =]
lemma rescalePacket_apply (ξ₀ : EuclideanSpace ℝ (Fin 2)) (s σ : ℝ) (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (y : EuclideanSpace ℝ (Fin 2)) :
    rescalePacket ξ₀ s σ hσ g y =
      𝐞 (-⟪parabolicCLE s σ hσ y, ξ₀⟫_ℝ) • g (parabolicCLE s σ hσ y) := rfl

/-- Linearity of `rescalePacket` over finite sums. -/
lemma rescalePacket_sum {ι : Type*} (t : Finset ι) (ξ₀ : EuclideanSpace ℝ (Fin 2))
    (s σ : ℝ) (hσ : σ ≠ 0) (f : ι → EuclideanSpace ℝ (Fin 2) → ℂ) :
    rescalePacket ξ₀ s σ hσ (∑ i ∈ t, f i) = ∑ i ∈ t, rescalePacket ξ₀ s σ hσ (f i) := by
  ext y
  simp [rescalePacket_apply, Finset.sum_apply, Finset.smul_sum]

/-- Exact Fourier transform of `rescalePacket`:
$\mathcal{F}(\tilde{g})(\zeta) = \lvert \sigma^3 \rvert \cdot
\mathcal{F}(g)(L_{s,\sigma}\zeta + \xi_0)$. -/
theorem fourier_rescalePacket (ξ₀ : EuclideanSpace ℝ (Fin 2)) (s σ : ℝ) (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (ζ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (rescalePacket ξ₀ s σ hσ g) ζ =
      |σ ^ 3| • 𝓕 g (WithLp.toLp 2 ![σ * ζ 0 + ξ₀ 0, σ * s * ζ 0 + σ ^ 2 * ζ 1 + ξ₀ 1]) := by
  let h : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ 𝐞 ⟪x, -ξ₀⟫_ℝ • g x
  have heq : rescalePacket ξ₀ s σ hσ g = h ∘ parabolicCLE s σ hσ := by
    ext y
    simp [rescalePacket_apply, h, inner_neg_right]
  rw [heq, (parabolicCLE s σ hσ).fourier_comp, parabolicCLE_det, abs_inv, inv_inv,
    parabolicCLE_symm_adjoint]
  congr 1
  rw [TauCeti.fourier_fourierChar_smul g (-ξ₀), sub_neg_eq_add]
  congr 1

/-- Exact $L^p$ norm scaling of `rescalePacket`:
$\lVert \tilde{g} \rVert_{L^p} = \lvert \sigma^3 \rvert^{1/p} \lVert g \rVert_{L^p}$. -/
theorem eLpNorm_rescalePacket (ξ₀ : EuclideanSpace ℝ (Fin 2)) (s σ : ℝ) (hσ : σ ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (rescalePacket ξ₀ s σ hσ g) p volume =
      (ENNReal.ofReal |σ ^ 3|) ^ (1 / p.toReal) * eLpNorm g p volume := by
  let B := parabolicCLE s σ hσ
  have hchar : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ 𝐞 (-⟪B y, ξ₀⟫_ℝ) :=
    Real.continuous_fourierChar.comp (continuous_neg.comp
      (Continuous.inner B.continuous continuous_const))
  have hcharInv : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ 𝐞 ⟪B y, ξ₀⟫_ℝ :=
    Real.continuous_fourierChar.comp (Continuous.inner B.continuous continuous_const)
  have hnorm : eLpNorm (rescalePacket ξ₀ s σ hσ g) p volume =
      eLpNorm (g ∘ parabolicCLE s σ hσ) p volume := by
    by_cases hmeas : AEStronglyMeasurable (g ∘ B) volume
    · refine eLpNorm_congr_norm_ae ?_ hmeas (Eventually.of_forall fun y ↦ by
        simp [rescalePacket_apply])
      exact hchar.aestronglyMeasurable.smul hmeas
    · have hnot : ¬ AEStronglyMeasurable (rescalePacket ξ₀ s σ hσ g) volume := fun hm ↦ hmeas <| by
        have hrec : g ∘ B = fun y ↦ 𝐞 ⟪B y, ξ₀⟫_ℝ • rescalePacket ξ₀ s σ hσ g y := by
          ext y
          simp only [B, Function.comp_apply, rescalePacket_apply, smul_smul,
            ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul]
        rw [hrec]
        exact hcharInv.aestronglyMeasurable.smul hm
      rw [eLpNorm_of_not_aestronglyMeasurable hnot, eLpNorm_of_not_aestronglyMeasurable hmeas]
  rw [hnorm]
  have hc0 : ENNReal.ofReal |σ ^ 3| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (pow_ne_zero 3 hσ))).ne'
  have hmap : Measure.map (parabolicCLE s σ hσ).toHomeomorph.toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal |σ ^ 3| • volume :=
    map_parabolicCLE_volume s σ hσ
  exact eLpNorm_comp_measurableEquiv_of_map_eq_smul
    (parabolicCLE s σ hσ).toHomeomorph.toMeasurableEquiv hc0 ENNReal.ofReal_ne_top hmap p g

/-- Parabolic rescaling transports a curve packet supported in `curveNbhd η δ I` to a curve packet
supported in `curveNbhd (rescalePhase η m σ) (δ / σ²) ((m + σ * ·) ⁻¹' I)`. -/
theorem IsCurvePacket.rescalePacket {η : ℝ → ℝ} {δ : ℝ} {I : Set ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (m : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hg : IsCurvePacket (curveNbhd η δ I) g) :
    IsCurvePacket (curveNbhd (rescalePhase η m σ) (δ / σ ^ 2) ((fun u ↦ m + σ * u) ⁻¹' I))
      (MeasureTheory.rescalePacket (WithLp.toLp 2 ![m, η m]) (deriv η m) σ hσ.ne' g) := by
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![m, η m]
  let B := parabolicCLE (deriv η m) σ hσ.ne'
  have hcont : Continuous (MeasureTheory.rescalePacket ξ₀ (deriv η m) σ hσ.ne' g) := by
    have hchar : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ 𝐞 (-⟪B y, ξ₀⟫_ℝ) :=
      Real.continuous_fourierChar.comp (continuous_neg.comp
        (Continuous.inner B.continuous continuous_const))
    exact hchar.smul (hg.1.comp B.continuous)
  have hint : Integrable (MeasureTheory.rescalePacket ξ₀ (deriv η m) σ hσ.ne' g) volume := by
    rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero, eLpNorm_rescalePacket]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (memLp_one_iff_integrable.mpr hg.2.1).eLpNorm_lt_top
  refine ⟨hcont, hint, fun ζ hζ ↦ ?_⟩
  rw [fourier_rescalePacket]
  let ξ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![σ * ζ 0 + ξ₀ 0, σ * deriv η m * ζ 0 + σ ^ 2 * ζ 1 + ξ₀ 1]
  have hξ_not : ξ ∉ curveNbhd η δ I := fun hmem ↦ hζ <| by
    rw [mem_curveNbhd_iff] at hmem ⊢
    have hξ0 : ξ 0 = m + σ * ζ 0 := by simp [ξ, ξ₀]; ring
    have hξ1 : ξ 1 = η m + σ * deriv η m * ζ 0 + σ ^ 2 * ζ 1 := by simp [ξ, ξ₀]; ring
    refine ⟨by simpa [Set.mem_preimage, hξ0] using hmem.1, ?_⟩
    have hdiff : ξ 1 - η (ξ 0) = σ ^ 2 * (ζ 1 - rescalePhase η m σ (ζ 0)) := by
      rw [hξ1, hξ0, rescalePhase_recover η m hσ.ne' (ζ 0)]
      ring
    have habs : σ ^ 2 * |ζ 1 - rescalePhase η m σ (ζ 0)| ≤ δ := by
      have h2 := hmem.2
      rwa [hdiff, abs_mul, abs_of_pos (pow_pos hσ 2)] at h2
    exact (le_div_iff₀' (pow_pos hσ 2)).mpr habs
  rw [hg.2.2 ξ hξ_not, smul_zero]

end ReflectionAndRescaling

end MeasureTheory
