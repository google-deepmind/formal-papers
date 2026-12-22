/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BishopGromov
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Asymptotic Volume Ratio on Riemannian Manifolds

Pure formalization under standard Lean axioms of the **asymptotic volume ratio** `AVR(M, g)` on
complete boundaryless smooth Riemannian manifolds with `Ric ≥ 0`, including Euclidean
Bishop–Gromov monotonicity, basepoint independence, polynomial volume growth exponent bounds,
3D volume-ratio calibration, and Riemannian isometry invariance.

All public declarations live in `namespace PaperLib.Geometry.Riemannian`.

## Main definitions

- `ballVolumeRatio`: geodesic-ball volume ratio `Vol_g(B(p, r)) / V_0^{(n)}(r)`.
- `asymptoticVolumeRatioAt`, `asymptoticVolumeRatio`: pointwise and global asymptotic volume
  ratios.
- `HasPolynomialVolumeGrowth`: polynomial geodesic-ball volume growth predicate of order `1 + α`
  and asymptotic constant `L > 0`.

## Main results

- `modelBallVolume_zero_eq`, `ballVolumeRatio_def`, `ballVolumeRatio_of_nonpos`,
  `ballVolumeRatio_zero`, `ballVolumeRatio_nonneg`, `asymptoticVolumeRatioAt_def`,
  `asymptoticVolumeRatioAt_le_ballVolumeRatio`, `asymptoticVolumeRatioAt_nonneg`,
  `asymptoticVolumeRatio_def`, `asymptoticVolumeRatio_nonneg`, `hasPolynomialVolumeGrowth_def`,
  `hasPolynomialVolumeGrowth_iff`, `HasPolynomialVolumeGrowth.pos`,
  `HasPolynomialVolumeGrowth.tendsto`: basic volume-ratio and growth-predicate API.
- `ballVolumeRatio_le_one`, `ballVolumeRatio_antitoneOn`, `asymptoticVolumeRatioAt_le_one`,
  `tendsto_ballVolumeRatio_asymptoticVolumeRatioAt`, `asymptoticVolumeRatioAt_eq`,
  `asymptoticVolumeRatio_eq_at`, `asymptoticVolumeRatio_le_one`,
  `tendsto_ballVolumeRatio_asymptoticVolumeRatio`: Bishop–Gromov monotonicity, radial limit, and
  basepoint independence under `Ric ≥ 0`.
- `exponent_le_finrank_of_ricciNonneg`, `le_two_of_polynomial_volume_growth_three`,
  `HasPolynomialVolumeGrowth.le_two`, `unitSphereVolume_three`, `modelBallVolume_three_zero`,
  `tendsto_three_div_four_pi_mul_ballVolume_div_cube`,
  `hasPolynomialVolumeGrowth_euclideanSpace_three`,
  `not_hasPolynomialVolumeGrowth_euclideanSpace_three_of_two_lt`: growth exponent bounds, 3D
  calibration, and `ℝ³` sharpness.
- `ballVolumeRatio_eq_of_riemannianIsometry`,
  `asymptoticVolumeRatioAt_eq_of_riemannianIsometry`,
  `asymptoticVolumeRatio_eq_of_riemannianIsometry`: global Riemannian isometry invariance.

## References

- T. Sakai, *Riemannian Geometry*, Transl. Math. Monogr. **149**, American Mathematical Society,
  1996, `doi:10.1090/mmono/149`.
- J. Cheeger and T. H. Colding, *Lower bounds on Ricci curvature and the almost rigidity of warped
  products*, *Ann. of Math.* (2) **144** (1996), no. 1, 189–237, `doi:10.2307/2118589`.
- T. H. Colding, *Ricci curvature and volume convergence*, *Ann. of Math.* (2) **145** (1997),
  no. 3, 477–501, `doi:10.2307/2951841`.
- P. Petersen, *Riemannian Geometry*, Springer, 1998, `doi:10.1007/978-1-4757-6434-5`.
- J. Cheeger and D. G. Ebin, *Comparison Theorems in Riemannian Geometry*, American Mathematical
  Society, 2008, `doi:10.1090/chel/365`.
* Gerhard Huisken, Thomas Koerber, *Inverse mean curvature flow and Ricci-pinched
  three-manifolds*, arXiv:2305.04702 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module _root_.Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold NNReal
  RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.Riemannian

/-- The standard constant Riemannian metric on a real inner product space is continuous. -/
scoped instance instIsContinuousRiemannianBundleVectorSpace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V)) (n := ω)

/-! ### 1. Ball volume ratio and asymptotic volume ratio API -/

section AsymptoticVolumeRatioAPI

/-- Closed-form Euclidean model ball volume `V_0^{(n)}(r) = (ω_{n-1} / n) * r ^ n` for `1 ≤ n`
and `0 ≤ r`. -/
theorem modelBallVolume_zero_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    modelBallVolume n 0 r = (unitSphereVolume n / n) * r ^ n := by
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn1_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
  rw [modelBallVolume_def, modelBallRadius_of_nonpos le_rfl hr]
  simp only [modelSine_zero_left, integral_pow, hn1, zero_pow (show n ≠ 0 by omega), sub_zero,
    hn1_cast]
  ring

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **Euclidean geodesic-ball volume ratio**
`θ_M(p, r) = Vol_g(B(p, r)) / V_0^{(n)}(r)` of a Riemannian manifold `(M, g)` at `(p, r)`. -/
def ballVolumeRatio (p : M) (r : ℝ) : ℝ :=
  (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal /
    modelBallVolume (Module.finrank ℝ E) 0 r

/-- Definitional unfolding of `PaperLib.Geometry.Riemannian.ballVolumeRatio`. -/
theorem ballVolumeRatio_def (p : M) (r : ℝ) :
    ballVolumeRatio I M p r =
      (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal /
        modelBallVolume (Module.finrank ℝ E) 0 r :=
  (rfl)

/-- For nonpositive radius `r ≤ 0`, `ballVolumeRatio I M p r = 0`. -/
theorem ballVolumeRatio_of_nonpos (p : M) {r : ℝ} (hr : r ≤ 0) :
    ballVolumeRatio I M p r = 0 := by
  rw [ballVolumeRatio_def, Metric.ball_eq_empty.mpr hr, measure_empty, ENNReal.toReal_zero,
    zero_div]

/-- At radius `0`, `ballVolumeRatio I M p 0 = 0`. -/
@[simp]
theorem ballVolumeRatio_zero (p : M) : ballVolumeRatio I M p 0 = 0 :=
  ballVolumeRatio_of_nonpos I M p le_rfl

/-- The Euclidean ball volume ratio is nonnegative for every `p : M` and `r : ℝ`. -/
theorem ballVolumeRatio_nonneg (p : M) (r : ℝ) : 0 ≤ ballVolumeRatio I M p r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ballVolumeRatio_of_nonpos I M p hr]
  · rw [ballVolumeRatio_def]
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
    · rw [h0, modelBallVolume_def, modelBallRadius_of_nonpos le_rfl hr.le]
      exact div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (unitSphereVolume_nonneg 0) (by simp [hr.le]))
    · exact div_nonneg ENNReal.toReal_nonneg (modelBallVolume_pos hpos hr).le

/-- The **pointwise asymptotic volume ratio**
`AVR_p(M, g) = inf_{r > 0} θ_M(p, r)` at a basepoint `p : M`. -/
def asymptoticVolumeRatioAt (p : M) : ℝ :=
  sInf (ballVolumeRatio I M p '' Set.Ioi (0 : ℝ))

/-- Definitional unfolding of `PaperLib.Geometry.Riemannian.asymptoticVolumeRatioAt`. -/
theorem asymptoticVolumeRatioAt_def (p : M) :
    asymptoticVolumeRatioAt I M p = sInf (ballVolumeRatio I M p '' Set.Ioi (0 : ℝ)) :=
  (rfl)

/-- For every `r > 0`, `asymptoticVolumeRatioAt I M p ≤ ballVolumeRatio I M p r`. -/
theorem asymptoticVolumeRatioAt_le_ballVolumeRatio (p : M) {r : ℝ} (hr : 0 < r) :
    asymptoticVolumeRatioAt I M p ≤ ballVolumeRatio I M p r := by
  rw [asymptoticVolumeRatioAt_def]
  exact csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact ballVolumeRatio_nonneg I M p s⟩ ⟨r, hr, rfl⟩

/-- The pointwise asymptotic volume ratio `asymptoticVolumeRatioAt I M p` is nonnegative. -/
theorem asymptoticVolumeRatioAt_nonneg (p : M) : 0 ≤ asymptoticVolumeRatioAt I M p := by
  rw [asymptoticVolumeRatioAt_def]
  exact le_csInf ⟨ballVolumeRatio I M p 1, 1, zero_lt_one, rfl⟩
    (by rintro _ ⟨r, -, rfl⟩; exact ballVolumeRatio_nonneg I M p r)

/-- The **global asymptotic volume ratio** `AVR(M, g)` of a nonempty Riemannian manifold `(M, g)`,
defined at an arbitrary reference point (and independent of that choice on complete boundaryless
smooth manifolds of dimension `n ≥ 2` with `Ric ≥ 0`). -/
def asymptoticVolumeRatio [Nonempty M] : ℝ :=
  asymptoticVolumeRatioAt I M (Classical.arbitrary M)

/-- Definitional unfolding of `PaperLib.Geometry.Riemannian.asymptoticVolumeRatio`. -/
theorem asymptoticVolumeRatio_def [Nonempty M] :
    asymptoticVolumeRatio I M = asymptoticVolumeRatioAt I M (Classical.arbitrary M) :=
  (rfl)

/-- The global asymptotic volume ratio `asymptoticVolumeRatio I M` is nonnegative. -/
theorem asymptoticVolumeRatio_nonneg [Nonempty M] : 0 ≤ asymptoticVolumeRatio I M :=
  asymptoticVolumeRatioAt_nonneg I M (Classical.arbitrary M)

/-- A `C^1` Riemannian manifold `(M, g)` has **polynomial volume growth of order `1 + α`** with
asymptotic volume constant `L > 0` at a basepoint `p : M` if
`Vol_g(B(p, r)) / r ^ (1 + α) → L` as `r → ∞`. -/
def HasPolynomialVolumeGrowth (p : M) (α L : ℝ) : Prop :=
  0 < L ∧
    Tendsto (fun r : ℝ ↦
      (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal / r ^ (1 + α)) atTop (𝓝 L)

/-- Definitional unfolding of `PaperLib.Geometry.Riemannian.HasPolynomialVolumeGrowth`. -/
theorem hasPolynomialVolumeGrowth_def (p : M) (α L : ℝ) :
    HasPolynomialVolumeGrowth I M p α L =
      (0 < L ∧
        Tendsto (fun r : ℝ ↦
          (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal / r ^ (1 + α))
          atTop (𝓝 L)) :=
  (rfl)

/-- Characterization of `PaperLib.Geometry.Riemannian.HasPolynomialVolumeGrowth`. -/
@[grind =]
theorem hasPolynomialVolumeGrowth_iff (p : M) (α L : ℝ) :
    HasPolynomialVolumeGrowth I M p α L ↔
      0 < L ∧
        Tendsto (fun r : ℝ ↦
          (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal / r ^ (1 + α))
          atTop (𝓝 L) :=
  Iff.rfl

section

variable {I M}

/-- The asymptotic volume growth constant `L` in `HasPolynomialVolumeGrowth` is positive. -/
theorem HasPolynomialVolumeGrowth.pos {p : M} {α L : ℝ} (h : HasPolynomialVolumeGrowth I M p α L) :
    0 < L :=
  h.1

/-- Radial volume ratio convergence extracted from `HasPolynomialVolumeGrowth`. -/
theorem HasPolynomialVolumeGrowth.tendsto {p : M} {α L : ℝ}
    (h : HasPolynomialVolumeGrowth I M p α L) :
    Tendsto (fun r : ℝ ↦
      (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal / r ^ (1 + α))
      atTop (𝓝 L) :=
  h.2

end

end Defs

section RicciNonnegComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Euclidean Bishop–Gromov ball volume ratio bound**: on a complete boundaryless smooth
Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`, `ballVolumeRatio I M p r ≤ 1` for all `r : ℝ`. -/
theorem ballVolumeRatio_le_one (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) (r : ℝ) :
    ballVolumeRatio I M p r ≤ 1 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ballVolumeRatio_of_nonpos I M p hr]; exact zero_le_one
  · rw [ballVolumeRatio_def]
    have hV : 0 < modelBallVolume (Module.finrank ℝ E) 0 r :=
      modelBallVolume_pos (by omega) hr
    rw [div_le_one hV, ← Measure.real_def]
    exact riemannianVolume_ball_le_modelBallVolume hdim (K := 0)
      (fun x w ↦ by simp only [mul_zero, zero_mul]; exact hRic x w) p hr.le

/-- **Bishop–Gromov monotonicity of the Euclidean ball volume ratio**: on a complete boundaryless
smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`, `r ↦ ballVolumeRatio I M p r` is
nonincreasing on `(0, ∞)`. -/
theorem ballVolumeRatio_antitoneOn (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) :
    AntitoneOn (ballVolumeRatio I M p) (Set.Ioi (0 : ℝ)) := by
  have h := riemannianVolume_ball_div_modelBallVolume_antitoneOn (I := I) (M := M) hdim (K := 0)
    (fun x w ↦ by simp only [mul_zero, zero_mul]; exact hRic x w) p
  exact h.congr fun r _ ↦ by simp only [Measure.real_def, ballVolumeRatio_def]

/-- On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`,
`asymptoticVolumeRatioAt I M p ≤ 1`. -/
theorem asymptoticVolumeRatioAt_le_one (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) :
    asymptoticVolumeRatioAt I M p ≤ 1 :=
  (asymptoticVolumeRatioAt_le_ballVolumeRatio I M p zero_lt_one).trans
    (ballVolumeRatio_le_one hdim hRic p 1)

/-- As `r → ∞`, `ballVolumeRatio I M p r` converges to `asymptoticVolumeRatioAt I M p`. -/
theorem tendsto_ballVolumeRatio_asymptoticVolumeRatioAt (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) :
    Tendsto (ballVolumeRatio I M p) atTop (𝓝 (asymptoticVolumeRatioAt I M p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : (ballVolumeRatio I M p '' Set.Ioi (0 : ℝ)).Nonempty :=
    ⟨ballVolumeRatio I M p 1, 1, zero_lt_one, rfl⟩
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (asymptoticVolumeRatioAt I M p) hε)
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr₀.trans_le hr
  have hlow := asymptoticVolumeRatioAt_le_ballVolumeRatio I M p hr_pos
  have hhigh := (ballVolumeRatio_antitoneOn hdim hRic p hr₀ hr_pos hr).trans_lt hlt
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Basepoint independence of the asymptotic volume ratio**: on a complete boundaryless smooth
Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`, `asymptoticVolumeRatioAt I M p` is independent of
`p : M`. -/
theorem asymptoticVolumeRatioAt_eq (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p q : M) :
    asymptoticVolumeRatioAt I M p = asymptoticVolumeRatioAt I M q := by
  suffices hle : ∀ x y : M, asymptoticVolumeRatioAt I M y ≤ asymptoticVolumeRatioAt I M x from
    le_antisymm (hle q p) (hle p q)
  intro x y
  set n := Module.finrank ℝ E
  set d := dist y x
  have hd : 0 ≤ d := dist_nonneg
  have _ : ProperSpace M := properSpace_of_completeSpace I
  have hub : ∀ᶠ r : ℝ in atTop,
      ballVolumeRatio I M y r ≤ ballVolumeRatio I M x (r + d) * (1 + d / r) ^ n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrd : 0 < r + d := by linarith
    have hsub : Metric.ball y r ⊆ Metric.ball x (r + d) := fun z hz ↦ by
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z y x]
    have hvol : (TauCeti.riemannianVolume I M (Metric.ball y r)).toReal ≤
        (TauCeti.riemannianVolume I M (Metric.ball x (r + d))).toReal :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
    have hVr : 0 < modelBallVolume n 0 r := modelBallVolume_pos (by omega) hr
    have hVrd : 0 < modelBallVolume n 0 (r + d) := modelBallVolume_pos (by omega) hrd
    have hratio : modelBallVolume n 0 (r + d) / modelBallVolume n 0 r = (1 + d / r) ^ n := by
      have hω : unitSphereVolume n / n ≠ 0 :=
        div_ne_zero (unitSphereVolume_pos (by omega)).ne' (by exact_mod_cast (show n ≠ 0 by omega))
      rw [modelBallVolume_zero_eq (by omega) hrd.le, modelBallVolume_zero_eq (by omega) hr.le,
        mul_div_mul_left _ _ hω, ← div_pow, add_div, div_self hr.ne']
    calc ballVolumeRatio I M y r
        = (TauCeti.riemannianVolume I M (Metric.ball y r)).toReal / modelBallVolume n 0 r :=
          ballVolumeRatio_def I M y r
      _ ≤ (TauCeti.riemannianVolume I M (Metric.ball x (r + d))).toReal / modelBallVolume n 0 r :=
          div_le_div_of_nonneg_right hvol hVr.le
      _ = ballVolumeRatio I M x (r + d) *
            (modelBallVolume n 0 (r + d) / modelBallVolume n 0 r) := by
          rw [ballVolumeRatio_def, div_mul_div_cancel₀ hVrd.ne']
      _ = ballVolumeRatio I M x (r + d) * (1 + d / r) ^ n := by rw [hratio]
  have ht_x : Tendsto (fun r : ℝ ↦ ballVolumeRatio I M x (r + d)) atTop
      (𝓝 (asymptoticVolumeRatioAt I M x)) :=
    (tendsto_ballVolumeRatio_asymptoticVolumeRatioAt hdim hRic x).comp
      (tendsto_atTop_add_const_right atTop d tendsto_id)
  have ht_fac : Tendsto (fun r : ℝ ↦ (1 + d / r) ^ n) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun r : ℝ ↦ d / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).pow n)
  have ht_rhs : Tendsto (fun r : ℝ ↦ ballVolumeRatio I M x (r + d) * (1 + d / r) ^ n) atTop
      (𝓝 (asymptoticVolumeRatioAt I M x)) := by
    simpa using ht_x.mul ht_fac
  exact le_of_tendsto_of_tendsto
    (tendsto_ballVolumeRatio_asymptoticVolumeRatioAt hdim hRic y) ht_rhs hub

/-- On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`,
`asymptoticVolumeRatio I M` agrees with `asymptoticVolumeRatioAt I M p` at every `p : M`. -/
theorem asymptoticVolumeRatio_eq_at [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) :
    asymptoticVolumeRatio I M = asymptoticVolumeRatioAt I M p :=
  asymptoticVolumeRatioAt_eq hdim hRic (Classical.arbitrary M) p

/-- On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`,
`asymptoticVolumeRatio I M ≤ 1`. -/
theorem asymptoticVolumeRatio_le_one [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w) :
    asymptoticVolumeRatio I M ≤ 1 :=
  asymptoticVolumeRatioAt_le_one hdim hRic (Classical.arbitrary M)

/-- On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`,
`ballVolumeRatio I M p r → asymptoticVolumeRatio I M` as `r → ∞` for every `p : M`. -/
theorem tendsto_ballVolumeRatio_asymptoticVolumeRatio [Nonempty M] (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) :
    Tendsto (ballVolumeRatio I M p) atTop (𝓝 (asymptoticVolumeRatio I M)) := by
  rw [asymptoticVolumeRatio_eq_at hdim hRic p]
  exact tendsto_ballVolumeRatio_asymptoticVolumeRatioAt hdim hRic p

/-- **Bishop–Gromov polynomial volume growth exponent bound**: if `(M, g)` is a complete
boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0` and
`c * r ^ β ≤ Vol_g(B(p, r))` eventually as `r → ∞` for some `c > 0`, then `β ≤ n`. -/
theorem exponent_le_finrank_of_ricciNonneg (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {β : ℝ}
    (hgrowth : ∃ c > 0, ∀ᶠ r : ℝ in atTop,
      c * r ^ β ≤ (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal) :
    β ≤ (Module.finrank ℝ E : ℝ) := by
  obtain ⟨c, hc, hev⟩ := hgrowth
  set n := Module.finrank ℝ E
  by_contra! hβ
  have hdiv_tend : Tendsto (fun r : ℝ ↦ c * r ^ (β - (n : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).const_mul_atTop hc
  have hev_gt : ∀ᶠ r : ℝ in atTop, unitSphereVolume n / n + 1 ≤ c * r ^ (β - (n : ℝ)) :=
    hdiv_tend.eventually_ge_atTop (unitSphereVolume n / n + 1)
  have hev_le : ∀ᶠ r : ℝ in atTop, c * r ^ (β - (n : ℝ)) ≤ unitSphereVolume n / n := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with r hcr hr
    have hrn_pos : 0 < r ^ (n : ℝ) := Real.rpow_pos_of_pos hr n
    have hub : (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal ≤
        (unitSphereVolume n / n) * r ^ (n : ℝ) := by
      have h1 := riemannianVolume_ball_le_modelBallVolume hdim (K := 0)
        (fun x w ↦ by simp only [mul_zero, zero_mul]; exact hRic x w) p hr.le
      rwa [Measure.real_def, modelBallVolume_zero_eq (by omega) hr.le, ← Real.rpow_natCast] at h1
    have hmul : c * r ^ (β - (n : ℝ)) * r ^ (n : ℝ) ≤
        (unitSphereVolume n / n) * r ^ (n : ℝ) := by
      calc c * r ^ (β - (n : ℝ)) * r ^ (n : ℝ)
          = c * (r ^ (β - (n : ℝ)) * r ^ (n : ℝ)) := mul_assoc _ _ _
        _ = c * r ^ β := by rw [← Real.rpow_add hr, sub_add_cancel]
        _ ≤ (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal := hcr
        _ ≤ (unitSphereVolume n / n) * r ^ (n : ℝ) := hub
    exact le_of_mul_le_mul_right hmul hrn_pos
  obtain ⟨r, hr1, hr2⟩ := (hev_gt.and hev_le).exists
  linarith

/-- **3D polynomial volume growth specialization**: on a complete boundaryless smooth Riemannian
`3`-manifold with `Ric ≥ 0`, if `c * r ^ (1 + α) ≤ Vol_g(B(p, r))` eventually as `r → ∞` for some
`c > 0`, then `α ≤ 2`. -/
theorem le_two_of_polynomial_volume_growth_three (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {α : ℝ}
    (hgrowth : ∃ c > 0, ∀ᶠ r : ℝ in atTop,
      c * r ^ (1 + α) ≤ (TauCeti.riemannianVolume I M (Metric.ball p r)).toReal) :
    α ≤ 2 := by
  have hle := exponent_le_finrank_of_ricciNonneg (by omega : 2 ≤ Module.finrank ℝ E) hRic p hgrowth
  rw [hdim] at hle
  norm_num at hle
  linarith

/-- On a complete boundaryless smooth Riemannian `3`-manifold with `Ric ≥ 0`, polynomial volume
growth of order `1 + α` forces `α ≤ 2`. -/
theorem HasPolynomialVolumeGrowth.le_two (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    {p : M} {α L : ℝ} (hgrowth : HasPolynomialVolumeGrowth I M p α L) :
    α ≤ 2 := by
  refine le_two_of_polynomial_volume_growth_three hdim hRic p ⟨L / 2, half_pos hgrowth.pos, ?_⟩
  filter_upwards [hgrowth.tendsto.eventually (Ioi_mem_nhds (half_lt_self hgrowth.pos)),
    eventually_gt_atTop (0 : ℝ)] with r hlt hr
  have hrpow : 0 < r ^ (1 + α) := Real.rpow_pos_of_pos hr (1 + α)
  exact ((lt_div_iff₀ hrpow).mp hlt).le

end RicciNonnegComparison

section ThreeDimensionalCalibration

/-- The unit `2`-sphere `S² ⊂ ℝ³` has area `4 * π`. -/
@[simp]
theorem unitSphereVolume_three : unitSphereVolume 3 = 4 * Real.pi := by
  have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ENNReal.ofReal (4 / 3 * Real.pi) := by
    have h := InnerProductSpace.volume_ball_of_dim_odd (E := EuclideanSpace ℝ (Fin 3)) (k := 1)
      (by simp) 0 1
    rw [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul] at h
    exact h.trans (by congr 1; norm_num [Nat.doubleFactorial]; ring)
  have h1 : modelBallVolume 3 0 1 = 4 / 3 * Real.pi := by
    rw [modelBallVolume_zero_curvature (by omega) zero_le_one, hball,
      ENNReal.toReal_ofReal (by positivity)]
  have h2 : modelBallVolume 3 0 1 = (unitSphereVolume 3 / 3) * 1 ^ 3 :=
    modelBallVolume_zero_eq (by omega) zero_le_one
  linarith

/-- In dimension `3`, the flat model ball volume of radius `r ≥ 0` is `(4 / 3) * π * r ^ 3`. -/
theorem modelBallVolume_three_zero {r : ℝ} (hr : 0 ≤ r) :
    modelBallVolume 3 0 r = 4 / 3 * Real.pi * r ^ 3 := by
  rw [modelBallVolume_zero_eq (by omega) hr, unitSphereVolume_three]
  ring

/-- **3D explicit asymptotic volume ratio limit**: on a complete boundaryless smooth Riemannian
`3`-manifold with `Ric ≥ 0`, `(3 / (4 * π)) * (Vol_g(B(p, r)) / r ^ 3) → AVR(M, g)` as `r → ∞`. -/
theorem tendsto_three_div_four_pi_mul_ballVolume_div_cube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [Nonempty M]
    (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) :
    Tendsto (fun r : ℝ ↦
        (3 / (4 * Real.pi)) * ((TauCeti.riemannianVolume I M (Metric.ball p r)).toReal / r ^ 3))
      atTop (𝓝 (asymptoticVolumeRatio I M)) := by
  refine (tendsto_ballVolumeRatio_asymptoticVolumeRatio (by omega) hRic p).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [ballVolumeRatio_def, hdim, modelBallVolume_three_zero hr.le]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  field_simp [hpi, hr3]

private lemma riemannianVolume_euclideanSpace_eq_volume (n : ℕ) :
    TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n)) = volume := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine Measure.ext fun s hs ↦ ?_
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓡 n) (M := EuclideanSpace ℝ (Fin n))
    rfl hs injective_id.injOn (fun _ _ ↦ mdifferentiableAt_id) (fun _ ↦ 1)
  have hjac (x : EuclideanSpace ℝ (Fin n)) :
      TauCeti.riemannianJacobian (I := 𝓡 n) b (@id (EuclideanSpace ℝ (Fin n))) x = 1 := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv (𝓡 n) (𝓡 n) (@id (EuclideanSpace ℝ (Fin n))) x (b i)) = 1 := by
      ext i j
      rw [Matrix.gram_apply, Matrix.one_apply, mfderiv_id]
      exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  simp only [image_id, setLIntegral_one, mul_one] at hcov
  rw [hcov, setLIntegral_congr_fun hs (fun x _ ↦ by rw [hjac x, ENNReal.ofReal_one]),
    setLIntegral_one, OrthonormalBasis.addHaar_eq_volume]

/-- Standard Euclidean space `ℝ³` satisfies `HasPolynomialVolumeGrowth` at `0` with exponent
parameter `α = 2` (cubic growth `r ^ 3`) and asymptotic constant `(4 / 3) * π`. -/
theorem hasPolynomialVolumeGrowth_euclideanSpace_three :
    HasPolynomialVolumeGrowth (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 2 (4 / 3 * Real.pi) := by
  refine ⟨by positivity, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h3 : (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) := by norm_num
  rw [riemannianVolume_euclideanSpace_eq_volume 3, Measure.addHaar_ball_center volume 0 r,
    ← modelBallVolume_zero_curvature (by omega) hr.le, modelBallVolume_three_zero hr.le,
    h3, Real.rpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero 3 hr.ne')]

/-- Standard Euclidean space `ℝ³` does not satisfy `HasPolynomialVolumeGrowth` at `0` for any
exponent parameter `α > 2`, witnessing sharpness of `HasPolynomialVolumeGrowth.le_two`. -/
theorem not_hasPolynomialVolumeGrowth_euclideanSpace_three_of_two_lt
    {α L : ℝ} (hα : 2 < α) :
    ¬ HasPolynomialVolumeGrowth (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 α L := by
  intro h
  have hzero : Tendsto (fun r : ℝ ↦
      (TauCeti.riemannianVolume (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Metric.ball 0 r)).toReal /
        r ^ (1 + α)) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ (4 / 3 * Real.pi) * r ^ (-(α - 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := 4 / 3 * Real.pi)).mul (tendsto_rpow_neg_atTop (sub_pos.mpr hα))
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [riemannianVolume_euclideanSpace_eq_volume 3, Measure.addHaar_ball_center volume 0 r,
      ← modelBallVolume_zero_curvature (by omega) hr.le, modelBallVolume_three_zero hr.le,
      ← Real.rpow_natCast r 3, mul_div_assoc, ← Real.rpow_sub hr]
    congr 2
    norm_num
    ring
  have hL0 : L = 0 := tendsto_nhds_unique h.tendsto hzero
  linarith [h.pos]

end ThreeDimensionalCalibration

section IsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [MetricSpace N] [ChartedSpace H' N]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]

/-- A global Riemannian isometry `Φ : M → N` preserves Euclidean geodesic-ball volume ratios at
every point `p : M` and radius `r : ℝ`. -/
theorem ballVolumeRatio_eq_of_riemannianIsometry [IsManifold I 1 M] [IsManifold J 1 N]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (p : M) (r : ℝ) :
    ballVolumeRatio J N (Φ p) r = ballVolumeRatio I M p r := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by
    obtain ⟨L₀, -⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv p
    rw [← TauCeti.finrank_tangentSpace (I := I) p, ← TauCeti.finrank_tangentSpace (I := J) (Φ p)]
    exact L₀.toLinearEquiv.finrank_eq
  have hmp := Φ.measurePreserving_riemannianVolume
  have hpre : Φ ⁻¹' Metric.ball (Φ p) r = Metric.ball p r := by
    ext x; simp only [mem_preimage, Metric.mem_ball, (IsometryClass.isometry Φ).dist_eq]
  rw [ballVolumeRatio_def, ballVolumeRatio_def, ← hdim, ← hmp.measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet, hpre]

/-- A global Riemannian isometry `Φ : M → N` preserves pointwise asymptotic volume ratios. -/
theorem asymptoticVolumeRatioAt_eq_of_riemannianIsometry [IsManifold I 1 M] [IsManifold J 1 N]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (p : M) :
    asymptoticVolumeRatioAt J N (Φ p) = asymptoticVolumeRatioAt I M p := by
  rw [asymptoticVolumeRatioAt_def, asymptoticVolumeRatioAt_def]
  congr 1; ext y; simp only [mem_image, ballVolumeRatio_eq_of_riemannianIsometry Φ p]

/-- **Riemannian isometry invariance of the asymptotic volume ratio**: if `Φ : M → N` is a global
Riemannian isometry between nonempty complete boundaryless smooth Riemannian `n`-manifolds
(`2 ≤ n`) with `Ric_M ≥ 0`, then `asymptoticVolumeRatio I M = asymptoticVolumeRatio J N`. -/
theorem asymptoticVolumeRatio_eq_of_riemannianIsometry [I.Boundaryless] [J.Boundaryless]
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    [CompleteSpace M] [Nonempty M] [Nonempty N]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (Φ : RiemannianIsometry I J M N) :
    asymptoticVolumeRatio I M = asymptoticVolumeRatio J N := by
  let p₀ : M := Classical.arbitrary M
  have hdim_F : 2 ≤ Module.finrank ℝ F := by
    obtain ⟨L₀, -⟩ := Φ.isLocalRiemannianIsometry.exists_linearIsometryEquiv_eq_mfderiv p₀
    have heq : Module.finrank ℝ E = Module.finrank ℝ F := by
      rw [← TauCeti.finrank_tangentSpace (I := I) p₀,
        ← TauCeti.finrank_tangentSpace (I := J) (Φ p₀)]
      exact L₀.toLinearEquiv.finrank_eq
    omega
  have _ : CompleteSpace N := by
    rw [completeSpace_iff_isGeodesicallyCompleteAt (I := J) (Φ p₀),
      ← Φ.isGeodesicallyCompleteAt_iff p₀,
      ← completeSpace_iff_isGeodesicallyCompleteAt (I := I) p₀]
    infer_instance
  have hRic_N : ∀ (y : N) (w : TangentSpace J y),
      0 ≤ (leviCivitaConnection J N).ricciTensor y w w := fun y w ↦ by
    obtain ⟨x, rfl⟩ := EquivLike.surjective Φ y
    obtain ⟨v, rfl⟩ := Φ.isLocalRiemannianIsometry.mfderiv_surjective x w
    rw [Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv x v v]
    exact hRic x v
  rw [asymptoticVolumeRatio_def, asymptoticVolumeRatio_eq_at hdim_F hRic_N (Φ p₀),
    asymptoticVolumeRatioAt_eq_of_riemannianIsometry Φ p₀]

end IsometryInvariance

end AsymptoticVolumeRatioAPI

end PaperLib.Geometry.Riemannian
