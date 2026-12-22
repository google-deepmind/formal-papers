module

public import PaperLib.Geometry.Finsler.Reversibility

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $C^2$ Strictly Convex Minkowski Norms and Dual-Norm Duality Calculus

Generalizes Legendre-map bijectivity, dual-norm differentiability, Bellettini--Paolini /
Cianchi--Salani duality identities, Euler identities, and reversible symmetries from smooth
strongly convex Minkowski norms (`IsMinkowskiNorm`) to $C^2$ strictly convex Minkowski norms
(`IsC2MinkowskiNorm`), where `F²` is `C^2` on `{0}ᶜ` and strictly convex on `ℝⁿ` without requiring
global `C^∞` smoothness or everywhere positive-definite Hessian.

## Main declarations

- **Definition & bridges**: `IsC2MinkowskiNorm`, `isC2MinkowskiNorm_def`, `isC2MinkowskiNorm_iff`,
  `isC2MinkowskiNorm_and_isReversible_iff`, `IsMinkowskiNorm.isC2MinkowskiNorm`.
- **Basic regularity, equivalence & Euler identities**: `IsC2MinkowskiNorm.pos_of_ne_zero`,
  `IsC2MinkowskiNorm.contDiffOn_halfSq`, `IsC2MinkowskiNorm.contDiffOn`,
  `IsC2MinkowskiNorm.exists_norm_bounds`, `IsC2MinkowskiNorm.continuous`,
  `IsC2MinkowskiNorm.legendreMap_zero`, `IsC2MinkowskiNorm.legendreMap_eq_smul_gradient`,
  `IsC2MinkowskiNorm.inner_legendreMap_self`, `IsC2MinkowskiNorm.inner_gradient_self`,
  `IsC2MinkowskiNorm.inner_gradient_sq_self`, `IsC2MinkowskiNorm.inner_gradient_sq_bounds`.
- **Legendre duality & dual-norm calculus**: `IsC2MinkowskiNorm.inner_legendreMap_sub_lt`,
  `IsC2MinkowskiNorm.injOn_legendreMap`, `IsC2MinkowskiNorm.surjOn_legendreMap`,
  `IsC2MinkowskiNorm.dualNorm_legendreMap`, `IsC2MinkowskiNorm.dualNorm_bounds`,
  `IsC2MinkowskiNorm.inner_le_dualNorm_mul`, `IsC2MinkowskiNorm.legendreMap_legendreInv`,
  `IsC2MinkowskiNorm.legendreInv_legendreMap`, `IsC2MinkowskiNorm.continuousAt_legendreInv`,
  `IsC2MinkowskiNorm.hasFDerivAt_halfSq_dualNorm`, `IsC2MinkowskiNorm.hasFDerivAt_sq_dualNorm`,
  `IsC2MinkowskiNorm.hasFDerivAt_dualNorm`, `IsC2MinkowskiNorm.gradient_dualNorm`,
  `IsC2MinkowskiNorm.gradient_sq_dualNorm`.
- **Bellettini--Paolini / Cianchi--Salani identities**:
  `IsC2MinkowskiNorm.apply_gradient_dualNorm`, `IsC2MinkowskiNorm.dualNorm_gradient`,
  `IsC2MinkowskiNorm.dualNorm_smul_gradient_gradient_dualNorm`,
  `IsC2MinkowskiNorm.smul_gradient_dualNorm_gradient`.
- **Reversible symmetries**: `IsC2MinkowskiNorm.smul_abs`,
  `IsReversible.isReversible_dualNorm`, `IsC2MinkowskiNorm.dualNorm_smul_abs`,
  `IsC2MinkowskiNorm.abs_inner_le_mul_dualNorm`, `IsC2MinkowskiNorm.legendreMap_neg`,
  `IsC2MinkowskiNorm.legendreMap_smul`, `IsC2MinkowskiNorm.legendreInv_neg`,
  `IsC2MinkowskiNorm.legendreInv_smul`.
- **Witnesses & separation**: `isC2MinkowskiNorm_norm`, `ell4Norm2`, `ell4Norm2_nonneg`,
  `ell4Norm2_zero`, `ell4Norm2_pos`, `ell4Norm2_smul`, `isPosHomogeneousOn_ell4Norm2`,
  `contDiffOn_ell4Norm2`, `ell4Norm2_add_le`, `isC2MinkowskiNorm_ell4Norm2`,
  `isReversible_ell4Norm2`, `fundamentalTensor_ell4Norm2_single_eq_zero`,
  `not_isMinkowskiNorm_ell4Norm2`.

## References

* Nicola Garofalo, Paolo Salani, *Positive solutions of a critical equation in sub-Finsler
  geometry*, arXiv:2401.09319 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

/-! ### 1. $C^2$ Strictly Convex Minkowski Norms -/

section DefAndBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional `F : E → ℝ` is a *$C^2$ strictly convex Minkowski norm* if it is nonnegative,
vanishes at `0`, is positively `1`-homogeneous on `{0}ᶜ`, has `F²` of class `C^2` on `{0}ᶜ`, and
has `F²` strictly convex on `E`. -/
@[expose]
def IsC2MinkowskiNorm (F : E → ℝ) : Prop :=
  (∀ y, 0 ≤ F y) ∧ F 0 = 0 ∧
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F ∧
    ContDiffOn ℝ 2 (fun y ↦ F y ^ 2) ({(0 : E)}ᶜ : Set E) ∧
    StrictConvexOn ℝ Set.univ (fun y ↦ F y ^ 2)

/-- Definitional formula for `FinslerGeometry.IsC2MinkowskiNorm`. -/
theorem isC2MinkowskiNorm_def (F : E → ℝ) : IsC2MinkowskiNorm F =
    ((∀ y, 0 ≤ F y) ∧ F 0 = 0 ∧
      LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F ∧
      ContDiffOn ℝ 2 (fun y ↦ F y ^ 2) ({(0 : E)}ᶜ : Set E) ∧
      StrictConvexOn ℝ Set.univ (fun y ↦ F y ^ 2)) := rfl

/-- Characterization of `FinslerGeometry.IsC2MinkowskiNorm`. -/
@[grind =]
theorem isC2MinkowskiNorm_iff {F : E → ℝ} : IsC2MinkowskiNorm F ↔
    (∀ y, 0 ≤ F y) ∧ F 0 = 0 ∧
      LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F ∧
      ContDiffOn ℝ 2 (fun y ↦ F y ^ 2) ({(0 : E)}ᶜ : Set E) ∧
      StrictConvexOn ℝ Set.univ (fun y ↦ F y ^ 2) := Iff.rfl

section BasicLemmas

variable {F : E → ℝ}

/-- A $C^2$ strictly convex Minkowski norm is everywhere nonnegative. -/
theorem IsC2MinkowskiNorm.nonneg (hF : IsC2MinkowskiNorm F) (y : E) : 0 ≤ F y := hF.1 y

/-- A $C^2$ strictly convex Minkowski norm vanishes at `0`. -/
theorem IsC2MinkowskiNorm.map_zero (hF : IsC2MinkowskiNorm F) : F 0 = 0 := hF.2.1

/-- Positive `1`-homogeneity of a $C^2$ strictly convex Minkowski norm on `{0}ᶜ`. -/
theorem IsC2MinkowskiNorm.isPosHomogeneousOn (hF : IsC2MinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F := hF.2.2.1

/-- `F²` is `C^2` on `{0}ᶜ`. -/
theorem IsC2MinkowskiNorm.contDiffOn_sq (hF : IsC2MinkowskiNorm F) :
    ContDiffOn ℝ 2 (fun y ↦ F y ^ 2) ({(0 : E)}ᶜ : Set E) := hF.2.2.2.1

/-- `F²` is strictly convex on the entire space. -/
theorem IsC2MinkowskiNorm.strictConvexOn_sq (hF : IsC2MinkowskiNorm F) :
    StrictConvexOn ℝ Set.univ (fun y ↦ F y ^ 2) := hF.2.2.2.2

/-- A $C^2$ strictly convex Minkowski norm scales linearly under positive scalar multiplication. -/
theorem IsC2MinkowskiNorm.smul_pos (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 < t) (y : E) :
    F (t • y) = t * F y := by
  by_cases hy : y = 0
  · subst hy; rw [smul_zero, hF.map_zero, mul_zero]
  · simpa only [Real.rpow_one, smul_eq_mul] using hF.isPosHomogeneousOn hy ht

/-- A $C^2$ strictly convex Minkowski norm scales linearly under nonnegative scalar multiplication.
-/
theorem IsC2MinkowskiNorm.smul_nonneg (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    F (t • y) = t * F y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, zero_mul, hF.map_zero]
  · exact hF.smul_pos ht_pos y

/-- A $C^2$ strictly convex Minkowski norm is strictly positive at every nonzero vector. -/
theorem IsC2MinkowskiNorm.pos_of_ne_zero (hF : IsC2MinkowskiNorm F) {y : E} (hy : y ≠ 0) :
    0 < F y := by
  refine lt_of_le_of_ne (hF.nonneg y) (fun h0 ↦ ?_)
  have hmid := hF.strictConvexOn_sq.2 (mem_univ (0 : E)) (mem_univ y) hy.symm
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  dsimp only at hmid
  rw [smul_zero, zero_add, hF.smul_pos (by norm_num : (0 : ℝ) < 1 / 2), hF.map_zero, ← h0] at hmid
  norm_num at hmid

/-- A $C^2$ strictly convex Minkowski norm vanishes at `y` if and only if `y = 0`. -/
theorem IsC2MinkowskiNorm.eq_zero_iff (hF : IsC2MinkowskiNorm F) {y : E} : F y = 0 ↔ y = 0 :=
  ⟨fun hy ↦ by_contra fun hne ↦ (hF.pos_of_ne_zero hne).ne' hy, fun h ↦ h ▸ hF.map_zero⟩

/-- `halfSq F` is `C^2` on `{0}ᶜ`. -/
theorem IsC2MinkowskiNorm.contDiffOn_halfSq (hF : IsC2MinkowskiNorm F) :
    ContDiffOn ℝ 2 (halfSq F) ({(0 : E)}ᶜ : Set E) := by
  have heq : halfSq F = fun y ↦ (1 / 2 : ℝ) * F y ^ 2 := rfl
  rw [heq]
  exact contDiffOn_const.mul hF.contDiffOn_sq

/-- `halfSq F` is `C^2` at every nonzero vector `y`. -/
theorem IsC2MinkowskiNorm.contDiffAt_halfSq (hF : IsC2MinkowskiNorm F) {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (halfSq F) y :=
  hF.contDiffOn_halfSq.contDiffAt (isOpen_compl_singleton.mem_nhds hy)

/-- `halfSq F` is strictly convex on `E`. -/
theorem IsC2MinkowskiNorm.strictConvexOn_halfSq (hF : IsC2MinkowskiNorm F) :
    StrictConvexOn ℝ Set.univ (halfSq F) := by
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hF.strictConvexOn_sq.2 hx hy hxy ha hb hab
  dsimp only at h
  simp only [halfSq_apply, smul_eq_mul] at h ⊢
  linarith

/-- `F` itself is `C^2` on `{0}ᶜ`. -/
theorem IsC2MinkowskiNorm.contDiffOn (hF : IsC2MinkowskiNorm F) :
    ContDiffOn ℝ 2 F ({(0 : E)}ᶜ : Set E) := by
  have hsqrt : ContDiffOn ℝ 2 (fun y ↦ Real.sqrt (F y ^ 2)) ({(0 : E)}ᶜ : Set E) :=
    fun y hy ↦ (hF.contDiffOn_sq y hy).sqrt (pow_ne_zero 2 (hF.pos_of_ne_zero hy).ne')
  exact hsqrt.congr fun y _ ↦ (Real.sqrt_sq (hF.nonneg y)).symm

/-- `F` is `C^2` at every nonzero vector `y`. -/
theorem IsC2MinkowskiNorm.contDiffAt (hF : IsC2MinkowskiNorm F) {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 F y :=
  hF.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hy)

/-- For a reversible $C^2$ strictly convex Minkowski norm, `F (t • y) = |t| * F y` for all `t : ℝ`.
-/
theorem IsC2MinkowskiNorm.smul_abs (hF : IsC2MinkowskiNorm F) (hrev : IsReversible F)
    (t : ℝ) (y : E) : F (t • y) = |t| * F y := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, show t • y = (-t) • (-y) by simp, hF.smul_pos (neg_pos.mpr ht), hrev y]
  · simp [hF.map_zero]
  · rw [abs_of_pos ht, hF.smul_pos ht]

/-- Equivalence between `IsC2MinkowskiNorm F ∧ IsReversible F` and symmetric full-real homogeneity
together with `C^2` regularity off `0` and strict convexity of `F²`. -/
theorem isC2MinkowskiNorm_and_isReversible_iff :
    IsC2MinkowskiNorm F ∧ IsReversible F ↔
      (∀ y, 0 ≤ F y) ∧ (∀ (t : ℝ) (y : E), F (t • y) = |t| * F y) ∧
        ContDiffOn ℝ 2 (fun y ↦ F y ^ 2) ({(0 : E)}ᶜ : Set E) ∧
        StrictConvexOn ℝ Set.univ (fun y ↦ F y ^ 2) := by
  constructor
  · rintro ⟨hF, hrev⟩
    exact ⟨hF.nonneg, hF.smul_abs hrev, hF.contDiffOn_sq, hF.strictConvexOn_sq⟩
  · rintro ⟨hnn, hhom, hcd, hsc⟩
    refine ⟨⟨hnn, ?_, ?_, hcd, hsc⟩, fun y ↦ ?_⟩
    · simpa using hhom 0 0
    · intro y _ t ht
      simpa [abs_of_pos ht, Real.rpow_one, smul_eq_mul] using hhom t y
    · simpa using hhom (-1) y

end BasicLemmas

end DefAndBasics

/-! ### 2. Norm Equivalence, Legendre Duality, and Dual-Norm Calculus on `ℝⁿ` -/

section EuclideanDuality

variable {n : ℕ}

private lemma hasFDerivAt_halfSq_zero_of_bound {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 < C)
    (hfb : ∀ x, f x ≤ C * ‖x‖) :
    HasFDerivAt (halfSq f) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  have hK : 0 < (1 / 2 : ℝ) * C ^ 2 + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (div_pos hε hK)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  simp only [zero_add, halfSq_apply, hf0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, zero_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
  have h1 : 2⁻¹ * f x ^ 2 ≤ ((1 / 2 : ℝ) * C ^ 2 + 1) * ‖x‖ * ‖x‖ := by
    nlinarith [sq_nonneg (C * ‖x‖), hfb x, hf_nn x, sq_nonneg ‖x‖]
  have h2 : ((1 / 2 : ℝ) * C ^ 2 + 1) * ‖x‖ ≤ ε := by
    have := ((lt_div_iff₀ hK).mp hx).le; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))

/-- Every smooth strongly convex Minkowski norm on `ℝⁿ` is a $C^2$ strictly convex Minkowski norm.
-/
theorem IsMinkowskiNorm.isC2MinkowskiNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : IsC2MinkowskiNorm F := by
  refine ⟨hF.nonneg, hF.map_zero, hF.isPosHomogeneousOn,
    (hF.contDiffOn.pow 2).of_le (by simp), convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  set z := a • x + b • y
  by_cases hz : z = 0
  · have hpos : 0 < a * F x ^ 2 + b * F y ^ 2 := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun h0 ↦ hxy (hx.trans h0.symm)
        have hFy : 0 < F y ^ 2 := sq_pos_of_pos (hF.pos_of_ne_zero hy)
        nlinarith [sq_nonneg (F x)]
      · have hFx : 0 < F x ^ 2 := sq_pos_of_pos (hF.pos_of_ne_zero hx)
        nlinarith [sq_nonneg (F y)]
    simpa only [hz, hF.map_zero, zero_pow two_ne_zero, smul_eq_mul] using hpos
  · have hxz : x ≠ z := fun h ↦ by
      have h1 : b • (x - y) = 0 := by
        calc b • (x - y) = (1 - a) • x - b • y := by rw [smul_sub, show b = 1 - a by linarith]
          _ = x - z := by rw [sub_smul, one_smul]; simp [z, sub_sub]
          _ = 0 := sub_eq_zero.mpr h
      exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hb.ne'))
    have hyz : y ≠ z := fun h ↦ by
      have h1 : a • (y - x) = 0 := by
        calc a • (y - x) = (1 - b) • y - a • x := by rw [smul_sub, show a = 1 - b by linarith]
          _ = y - z := by rw [sub_smul, one_smul]; simp [z, sub_sub, add_comm]
          _ = 0 := sub_eq_zero.mpr h
      exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left ha.ne')).symm
    have h1 := hF.inner_legendreMap_sub_lt hz hxz
    have h2 := hF.inner_legendreMap_sub_lt hz hyz
    have hlin : a * ⟪legendreMap F z, x - z⟫ + b * ⟪legendreMap F z, y - z⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have hvec : a • (x - z) + b • (y - z) = 0 := by
        calc a • (x - z) + b • (y - z)
            = (a • x + b • y) - (a + b) • z := by rw [smul_sub, smul_sub, add_smul]; abel
          _ = z - z := by rw [hab, one_smul]
          _ = 0 := sub_self z
      rw [hvec, inner_zero_right]
    have hcomb : 0 < a * (halfSq F x - halfSq F z) + b * (halfSq F y - halfSq F z) := by
      linarith [mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 hb]
    simp only [halfSq_apply] at hcomb
    simp only [smul_eq_mul]
    nlinarith

/-- Every $C^2$ strictly convex Minkowski norm on `ℝⁿ` is equivalent to the Euclidean norm:
there exist `0 < c₁ ≤ c₂` with `c₁ * ‖y‖ ≤ F y ≤ c₂ * ‖y‖` for all `y`. -/
theorem IsC2MinkowskiNorm.exists_norm_bounds {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ y : EuclideanSpace ℝ (Fin n), c₁ * ‖y‖ ≤ F y ∧ F y ≤ c₂ * ‖y‖ := by
  cases n with
  | zero =>
    exact ⟨1, 1, zero_lt_one, le_rfl, fun y ↦ by rw [Subsingleton.elim y 0]; simp [hF.map_zero]⟩
  | succ k =>
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).Nonempty :=
      ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    have hcont : ContinuousOn F (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
      hF.contDiffOn.continuousOn.mono fun y hy h0 ↦ by
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy; norm_num at hy
    obtain ⟨u₁, hu₁, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hcont
    obtain ⟨u₂, hu₂, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hne hcont
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₁; norm_num at hu₁
    refine ⟨F u₁, F u₂, hF.pos_of_ne_zero hu₁_ne, hmin hu₂, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · subst hy; simp [hF.map_zero]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu : (‖y‖⁻¹ • y) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
      rw [show F y = F (‖y‖⁻¹ • y) * ‖y‖ by
        rw [hF.smul_pos (inv_pos.mpr hyn), mul_comm ‖y‖⁻¹, mul_assoc, inv_mul_cancel₀ hyn.ne',
          mul_one]]
      exact ⟨mul_le_mul_of_nonneg_right (hmin hu) hyn.le,
        mul_le_mul_of_nonneg_right (hmax hu) hyn.le⟩

/-- Every $C^2$ strictly convex Minkowski norm on `ℝⁿ` is globally continuous. -/
theorem IsC2MinkowskiNorm.continuous {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) : Continuous F := by
  obtain ⟨c₁, c₂, hc₁, hle, hb⟩ := hF.exists_norm_bounds
  rw [continuous_iff_continuousAt]; intro y; by_cases hy : y = 0
  · subst hy; rw [Metric.continuousAt_iff]; intro ε hε
    have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hle
    refine ⟨ε / c₂, div_pos hε hc₂, fun x hx ↦ ?_⟩
    rw [dist_zero_right] at hx
    rw [hF.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hF.nonneg x)]
    exact lt_of_le_of_lt (hb x).2 ((lt_div_iff₀' hc₂).mp hx)
  · exact hF.contDiffOn.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)

/-- `halfSq F` is Fréchet differentiable at `0` with derivative `0`. -/
theorem IsC2MinkowskiNorm.hasFDerivAt_halfSq_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) :
    HasFDerivAt (halfSq F) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
  obtain ⟨_, c₂, hc₁, hle, hb⟩ := hF.exists_norm_bounds
  exact hasFDerivAt_halfSq_zero_of_bound hF.map_zero hF.nonneg (lt_of_lt_of_le hc₁ hle)
    fun x ↦ (hb x).2

/-- The Legendre map of a $C^2$ strictly convex Minkowski norm vanishes at `0`. -/
@[simp] theorem IsC2MinkowskiNorm.legendreMap_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) : legendreMap F 0 = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_legendreMap, hF.hasFDerivAt_halfSq_zero.fderiv, zero_apply, inner_zero_left]

/-- For every `y : ℝⁿ` (including `y = 0`), `legendreMap F y = F y • gradient F y`. -/
theorem IsC2MinkowskiNorm.legendreMap_eq_smul_gradient {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap F y = F y • gradient F y := by
  by_cases hy : y = 0
  · subst hy; rw [hF.legendreMap_zero, hF.map_zero, zero_smul]
  · have hFd : HasFDerivAt F (fderiv ℝ F y) y :=
      ((hF.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
    have hhalf : HasFDerivAt (halfSq F) (F y • fderiv ℝ F y) y := by
      have hmul := (hFd.pow 2).const_mul (1 / 2 : ℝ)
      refine hmul.congr_fderiv ?_
      ext w
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_legendreMap, hhalf.fderiv, smul_apply, smul_eq_mul,
      real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]

/-- For `y ≠ 0`, `gradient F y = (F y)⁻¹ • legendreMap F y`. -/
theorem IsC2MinkowskiNorm.gradient_eq_inv_smul_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    gradient F y = (F y)⁻¹ • legendreMap F y := by
  rw [hF.legendreMap_eq_smul_gradient, smul_smul, inv_mul_cancel₀ (hF.pos_of_ne_zero hy).ne',
    one_smul]

/-- **Euler's Identity for the Legendre Map.** `⟪legendreMap F y, y⟫ = F y ^ 2` for every `y`. -/
theorem IsC2MinkowskiNorm.inner_legendreMap_self {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪legendreMap F y, y⟫ = F y ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp [hF.map_zero]
  · rw [inner_legendreMap]
    simpa only [two_mul_halfSq] using
      (isPosHomogeneousOn_halfSq hF.isPosHomogeneousOn).fderiv_apply_self_real hy
        ((hF.contDiffAt_halfSq hy).differentiableAt (by simp))

/-- **Euler's Identity for `F`.** `⟪gradient F y, y⟫ = F y` for every `y` (including `y = 0`). -/
theorem IsC2MinkowskiNorm.inner_gradient_self {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient F y, y⟫ = F y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.map_zero]
  · have hpos := hF.pos_of_ne_zero hy
    have h1 : F y * ⟪gradient F y, y⟫ = F y ^ 2 := by
      rw [← real_inner_smul_left, ← hF.legendreMap_eq_smul_gradient, hF.inner_legendreMap_self]
    exact mul_left_cancel₀ hpos.ne' (by simpa [sq] using h1)

/-- **Euler's Identity for `F²`.** For every `ξ : ℝⁿ`,
`⟪gradient (fun z ↦ F z ^ 2) ξ, ξ⟫ = 2 * F ξ ^ 2`. -/
theorem IsC2MinkowskiNorm.inner_gradient_sq_self {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (fun z ↦ F z ^ 2) ξ, ξ⟫ = 2 * F ξ ^ 2 := by
  have hsq : (fun z ↦ F z ^ 2) = (2 : ℝ) • halfSq F := funext fun z ↦ (two_mul_halfSq F z).symm
  rw [hsq, gradient, InnerProductSpace.toDual_symm_apply, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, smul_eq_mul, ← inner_legendreMap, hF.inner_legendreMap_self]

/-- **Two-Sided Ellipticity Bounds for `F²`.** If `α ‖ξ‖ ≤ F ξ ≤ β ‖ξ‖`, then
`2 α² ‖ξ‖² ≤ ⟪gradient (F²) ξ, ξ⟫ ≤ 2 β² ‖ξ‖²`. -/
theorem IsC2MinkowskiNorm.inner_gradient_sq_bounds {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {α β : ℝ} (hα : 0 ≤ α)
    (hbounds : ∀ ξ, α * ‖ξ‖ ≤ F ξ ∧ F ξ ≤ β * ‖ξ‖) (ξ : EuclideanSpace ℝ (Fin n)) :
    2 * α ^ 2 * ‖ξ‖ ^ 2 ≤ ⟪gradient (fun z ↦ F z ^ 2) ξ, ξ⟫ ∧
      ⟪gradient (fun z ↦ F z ^ 2) ξ, ξ⟫ ≤ 2 * β ^ 2 * ‖ξ‖ ^ 2 := by
  rw [hF.inner_gradient_sq_self]
  have h1 := (hbounds ξ).1
  have h2 := (hbounds ξ).2
  have hsq1 : (α * ‖ξ‖) ^ 2 ≤ F ξ ^ 2 := pow_le_pow_left₀ (mul_nonneg hα (norm_nonneg ξ)) h1 2
  have hsq2 : F ξ ^ 2 ≤ (β * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (hF.nonneg ξ) h2 2
  constructor <;> nlinarith [hsq1, hsq2]

/-- **Strict Convexity First-Order Inequality.** For `y ≠ 0` and `u ≠ y`,
`⟪legendreMap F y, u - y⟫ < halfSq F u - halfSq F y`. -/
theorem IsC2MinkowskiNorm.inner_legendreMap_sub_lt {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {y u : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) (huy : u ≠ y) :
    ⟪legendreMap F y, u - y⟫ < halfSq F u - halfSq F y := by
  set m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • u
  have hstrict : halfSq F m < (1 / 2 : ℝ) * halfSq F y + (1 / 2 : ℝ) * halfSq F u :=
    hF.strictConvexOn_halfSq.2 (mem_univ y) (mem_univ u) huy.symm (by norm_num) (by norm_num)
      (by norm_num)
  have hconv := hF.strictConvexOn_halfSq.convexOn
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • (m - y)
  have hγ0 : γ 0 = y := by simp [γ]
  have hγd : HasDerivAt γ (m - y) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (m - y)).const_add y
  have hcomp : HasDerivAt (fun t ↦ halfSq F (γ t)) ⟪legendreMap F y, m - y⟫ 0 := by
    have hfd : HasFDerivAt (halfSq F) (fderiv ℝ (halfSq F) (γ 0)) (γ 0) :=
      ((hF.contDiffAt_halfSq (hγ0 ▸ hy)).differentiableAt (by simp)).hasFDerivAt
    have hd := hfd.comp_hasDerivAt 0 hγd
    rw [hγ0, ← inner_legendreMap] at hd
    exact hd
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
  have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (halfSq F (γ t) - halfSq F y) ≤ halfSq F m - halfSq F y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hγeq : γ t = (1 - t) • y + t • m := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 (mem_univ y) (mem_univ m) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [← hγeq] at hcv
    simp only [smul_eq_mul] at hcv
    have hdiff : halfSq F (γ t) - halfSq F y ≤ t * (halfSq F m - halfSq F y) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
    rwa [inv_mul_cancel_left₀ ht.1.ne'] at hmul
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (halfSq F (γ t) - halfSq F y)) (𝓝[>] 0)
      (𝓝 ⟪legendreMap F y, m - y⟫) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun t ht ↦ ne_of_gt ht
    have h := hslope.mono_left (nhdsWithin_mono 0 hsub)
    simpa only [γ, zero_add, zero_smul, add_zero, smul_eq_mul] using h
  have hmid_le : ⟪legendreMap F y, m - y⟫ ≤ halfSq F m - halfSq F y :=
    le_of_tendsto hlim hle_ev
  have hmy : m - y = (1 / 2 : ℝ) • (u - y) := by
    simp only [m, smul_sub]
    module
  rw [hmy, real_inner_smul_right] at hmid_le
  linarith

/-- **Injectivity of the Legendre Map** on `{0}ᶜ`. -/
theorem IsC2MinkowskiNorm.injOn_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) :
    Set.InjOn (legendreMap F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  intro y₁ hy₁ y₂ hy₂ heq; by_contra hne
  have h1 := hF.inner_legendreMap_sub_lt hy₁ (Ne.symm hne)
  have h2 := hF.inner_legendreMap_sub_lt hy₂ hne; rw [heq] at h1
  have hadd : ⟪legendreMap F y₂, y₂ - y₁⟫ + ⟪legendreMap F y₂, y₁ - y₂⟫ = 0 := by
    rw [← inner_add_right, show (y₂ - y₁) + (y₁ - y₂) = 0 by abel, inner_zero_right]
  linarith

/-- **Fundamental Inequality.** `⟪legendreMap F y, w⟫ ≤ F y * F w` for every `y, w`. -/
theorem IsC2MinkowskiNorm.inner_legendreMap_le {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (y w : EuclideanSpace ℝ (Fin n)) :
    ⟪legendreMap F y, w⟫ ≤ F y * F w := by
  by_cases hy : y = 0
  · subst hy; simp [hF.legendreMap_zero, hF.map_zero]
  by_cases hw : w = 0
  · subst hw; simp [hF.map_zero]
  have hFy := hF.pos_of_ne_zero hy; have hFw := hF.pos_of_ne_zero hw
  let u : EuclideanSpace ℝ (Fin n) := (F y / F w) • w
  have hFu : F u = F y := by rw [hF.smul_pos (div_pos hFy hFw), div_mul_cancel₀ _ hFw.ne']
  have hle : ⟪legendreMap F y, u - y⟫ ≤ halfSq F u - halfSq F y :=
    if huy : u = y then by rw [huy, sub_self, inner_zero_right, sub_self]
    else (hF.inner_legendreMap_sub_lt hy huy).le
  rw [halfSq_apply, halfSq_apply, hFu, sub_self, inner_sub_right, hF.inner_legendreMap_self y,
    sub_nonpos, show ⟪legendreMap F y, u⟫ = (F y / F w) * ⟪legendreMap F y, w⟫ by
      simp [u, real_inner_smul_right]] at hle
  have hmul : F w * (F y / F w * ⟪legendreMap F y, w⟫) ≤ F w * F y ^ 2 :=
    mul_le_mul_of_nonneg_left hle hFw.le
  rw [show F w * (F y / F w * ⟪legendreMap F y, w⟫) = F y * ⟪legendreMap F y, w⟫ by
    field_simp] at hmul
  exact le_of_mul_le_mul_left (by nlinarith [sq (F y)]) hFy

/-- **Legendre Isometry.** `dualNorm F (legendreMap F y) = F y` for every `y`. -/
theorem IsC2MinkowskiNorm.dualNorm_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (y : EuclideanSpace ℝ (Fin n)) :
    dualNorm F (legendreMap F y) = F y := by
  by_cases hy : y = 0
  · subst hy; rw [hF.legendreMap_zero, dualNorm_zero, hF.map_zero]
  have hFy := hF.pos_of_ne_zero hy; let y₀ : EuclideanSpace ℝ (Fin n) := (F y)⁻¹ • y
  have hy₀ : F y₀ = 1 := by rw [hF.smul_pos (inv_pos.mpr hFy), inv_mul_cancel₀ hFy.ne']
  have hbd : ∀ r ∈ (fun w ↦ ⟪legendreMap F y, w⟫) '' {w | F w = 1}, r ≤ F y := by
    rintro _ ⟨w, hw, rfl⟩
    have h := hF.inner_legendreMap_le y w
    rw [show F w = 1 from hw, mul_one] at h; exact h
  refine le_antisymm (csSup_le ⟨_, y₀, hy₀, rfl⟩ hbd)
    (le_trans ?_ (le_csSup ⟨F y, hbd⟩ ⟨y₀, hy₀, rfl⟩))
  simp [y₀, real_inner_smul_right, hF.inner_legendreMap_self y, sq, inv_mul_cancel_left₀ hFy.ne']

/-- **Surjectivity of the Legendre Map** onto `{0}ᶜ`. -/
theorem IsC2MinkowskiNorm.surjOn_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) :
    Set.SurjOn (legendreMap F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  intro ξ hξ; have hξ_ne : ξ ≠ 0 := hξ; obtain ⟨c₁, _, hc₁, _, hb⟩ := hF.exists_norm_bounds
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ halfSq F y - ⟪ξ, y⟫
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (hF.continuous.pow 2)).sub (continuous_const.inner continuous_id)
  set R : ℝ := max 1 (2 * ‖ξ‖ / c₁ ^ 2 + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    |>.exists_isMinOn ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hψ_cont.continuousOn
  have hψ_neg : ψ y₀ < 0 := by
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne; have hFξ := hF.pos_of_ne_zero hξ_ne
    let t : ℝ := min (R / (2 * ‖ξ‖)) (‖ξ‖ ^ 2 / F ξ ^ 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have hty_mem : t • ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hξn.le).trans (by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hξn.ne']; linarith)
    refine lt_of_le_of_lt (hy₀_min hty_mem) ?_
    simp only [ψ, halfSq_apply, hF.smul_pos ht_pos, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mul_pow]
    have ht_le : t * F ξ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq (by field_simp)
    nlinarith [mul_pos ht_pos (sq_pos_of_pos hξn), mul_le_mul_of_nonneg_left ht_le ht_pos.le]
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by
    have hψ0 : ψ 0 = 0 := by simp [ψ, hF.map_zero]
    rw [h0, hψ0] at hψ_neg; exact lt_irrefl 0 hψ_neg
  have hy₀_lt : ‖y₀‖ < R := lt_of_le_of_ne
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy₀_mem) fun heq ↦ by
      have h1 : c₁ * R ≤ F y₀ := heq ▸ (hb y₀).1
      have h2 : ⟪ξ, y₀⟫ ≤ ‖ξ‖ * R := heq ▸ real_inner_le_norm ξ y₀
      have h3 : (1 / 2 : ℝ) * (c₁ * R) ^ 2 ≤ halfSq F y₀ := by
        rw [halfSq_apply]; nlinarith [mul_nonneg hc₁.le hR_pos.le]
      have hR3 : 2 * ‖ξ‖ + c₁ ^ 2 ≤ c₁ ^ 2 * R := by
        have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (2 * ‖ξ‖ / c₁ ^ 2 + 1))
          (sq_pos_of_pos hc₁).le
        rwa [mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hc₁).ne', mul_one] at this
      change halfSq F y₀ - ⟪ξ, y₀⟫ < 0 at hψ_neg; nlinarith [sq_pos_of_pos hc₁]
  have hloc : IsLocalMin ψ y₀ := hy₀_min.isLocalMin (Filter.mem_of_superset
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hy₀_lt))
    Metric.ball_subset_closedBall)
  have hsub : fderiv ℝ ψ y₀ = fderiv ℝ (halfSq F) y₀ - innerSL ℝ ξ :=
    (((hF.contDiffAt_halfSq hy₀_ne).differentiableAt (by simp)).hasFDerivAt.sub
      (innerSL ℝ ξ).hasFDerivAt).fderiv
  refine ⟨y₀, hy₀_ne, ext_inner_right ℝ fun w ↦ ?_⟩
  have h0 : (fderiv ℝ (halfSq F) y₀ - innerSL ℝ ξ) w = 0 := by
    rw [← hsub, hloc.fderiv_eq_zero]; simp
  rw [inner_legendreMap]; simpa [sub_eq_zero] using h0

/-- The Legendre map sends nonzero vectors to nonzero covectors. -/
theorem IsC2MinkowskiNorm.legendreMap_ne_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    legendreMap F y ≠ 0 := fun h0 ↦ by
  have h := hF.inner_legendreMap_self y; rw [h0, inner_zero_left] at h
  exact (sq_pos_of_pos (hF.pos_of_ne_zero hy)).ne h

/-- Positive `1`-homogeneity of the Legendre map. -/
theorem IsC2MinkowskiNorm.legendreMap_pos_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap F (t • y) = t • legendreMap F y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.legendreMap_zero]
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    t • ContinuousLinearMap.id ℝ _
  have hcomp : HasFDerivAt (fun u ↦ halfSq F (T u))
      ((fderiv ℝ (halfSq F) (t • y)).comp T) y :=
    ((hF.contDiffAt_halfSq (smul_ne_zero ht.ne' hy)).differentiableAt (by simp)).hasFDerivAt.comp
      y T.hasFDerivAt
  have heq : (fun u ↦ halfSq F (T u)) = fun u ↦ t ^ 2 * halfSq F u := funext fun u ↦ by
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, halfSq_apply, hF.smul_pos ht]; ring
  have hcomp2 : HasFDerivAt (fun u ↦ t ^ 2 * halfSq F u) (t ^ 2 • fderiv ℝ (halfSq F) y) y :=
    ((hF.contDiffAt_halfSq hy).differentiableAt (by simp)).hasFDerivAt.const_smul (t ^ 2)
  have hf_eq := (heq ▸ hcomp).unique hcomp2
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := DFunLike.congr_fun hf_eq w
  simp only [ContinuousLinearMap.comp_apply, T, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, ← inner_legendreMap] at hw
  rw [real_inner_smul_left]; nlinarith [ht]

/-- Nonnegative `1`-homogeneity of the Legendre map. -/
theorem IsC2MinkowskiNorm.legendreMap_smul_nonneg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap F (t • y) = t • legendreMap F y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hF.legendreMap_zero]
  · exact hF.legendreMap_pos_smul ht_pos y

/-- The pairing set `{⟪ξ, y⟫ | F y = 1}` is bounded above. -/
theorem IsC2MinkowskiNorm.dualNorm_bddAbove {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun y ↦ ⟪ξ, y⟫) '' {y | F y = 1}) := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := hF.exists_norm_bounds
  refine ⟨‖ξ‖ / c₁, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hny : ‖y‖ ≤ c₁⁻¹ := by
    have h1 : ‖y‖ * c₁ ≤ 1 := by linarith [(hb y).1, show F y = 1 from hy]
    simpa only [mul_one] using (le_inv_mul_iff₀' hc₁).mpr h1
  calc ⟪ξ, y⟫ ≤ ‖ξ‖ * ‖y‖ := real_inner_le_norm ξ y
    _ ≤ ‖ξ‖ * c₁⁻¹ := mul_le_mul_of_nonneg_left hny (norm_nonneg ξ)
    _ = ‖ξ‖ / c₁ := (div_eq_mul_inv _ _).symm

/-- `legendreInv F` sends nonzero covectors to nonzero vectors. -/
theorem IsC2MinkowskiNorm.legendreInv_ne_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    legendreInv F ξ ≠ 0 := by
  classical
  have hex : ∃ y ≠ 0, legendreMap F y = ξ := hF.surjOn_legendreMap hξ
  rw [legendreInv_def, ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim), dite_eq_left hex]
  exact hex.choose_spec.1

/-- Right inverse identity `legendreMap F (legendreInv F ξ) = ξ`. -/
theorem IsC2MinkowskiNorm.legendreMap_legendreInv {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreMap F (legendreInv F ξ) = ξ := by
  classical
  by_cases hξ : ξ = 0
  · subst hξ; simp [hF.legendreMap_zero]
  have hex : ∃ y ≠ 0, legendreMap F y = ξ := hF.surjOn_legendreMap hξ
  rw [legendreInv_def, ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim), dite_eq_left hex]
  exact hex.choose_spec.2

/-- Left inverse identity `legendreInv F (legendreMap F y) = y`. -/
theorem IsC2MinkowskiNorm.legendreInv_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (y : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (legendreMap F y) = y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.legendreMap_zero]
  exact hF.injOn_legendreMap (hF.legendreInv_ne_zero (hF.legendreMap_ne_zero hy)) hy
    (hF.legendreMap_legendreInv _)

/-- Equivalence `legendreInv F ξ = y ↔ legendreMap F y = ξ`. -/
theorem IsC2MinkowskiNorm.legendreInv_eq_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ y : EuclideanSpace ℝ (Fin n)) :
    legendreInv F ξ = y ↔ legendreMap F y = ξ :=
  ⟨fun h ↦ h ▸ hF.legendreMap_legendreInv ξ, fun h ↦ h ▸ hF.legendreInv_legendreMap y⟩

/-- `F (legendreInv F ξ) = dualNorm F ξ` for every `ξ`. -/
theorem IsC2MinkowskiNorm.apply_legendreInv_eq_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    F (legendreInv F ξ) = dualNorm F ξ := by
  have h := hF.dualNorm_legendreMap (legendreInv F ξ)
  rw [hF.legendreMap_legendreInv] at h; exact h.symm

/-- `⟪ξ, legendreInv F ξ⟫ = dualNorm F ξ ^ 2` for every `ξ`. -/
theorem IsC2MinkowskiNorm.inner_legendreInv_self {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, legendreInv F ξ⟫ = dualNorm F ξ ^ 2 := by
  have h := hF.inner_legendreMap_self (legendreInv F ξ)
  rwa [hF.legendreMap_legendreInv, hF.apply_legendreInv_eq_dualNorm] at h

/-- Positive `1`-homogeneity of the inverse Legendre map. -/
theorem IsC2MinkowskiNorm.legendreInv_pos_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (t • ξ) = t • legendreInv F ξ := by
  rw [hF.legendreInv_eq_iff, hF.legendreMap_pos_smul ht, hF.legendreMap_legendreInv]

/-- Nonnegative `1`-homogeneity of the inverse Legendre map. -/
theorem IsC2MinkowskiNorm.legendreInv_smul_nonneg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (t • ξ) = t • legendreInv F ξ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact hF.legendreInv_pos_smul ht_pos ξ

/-- The dual norm is nonnegative everywhere. -/
theorem IsC2MinkowskiNorm.dualNorm_nonneg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ dualNorm F ξ := by
  rw [← hF.apply_legendreInv_eq_dualNorm]; exact hF.nonneg _

/-- The dual norm is strictly positive off `0`. -/
theorem IsC2MinkowskiNorm.dualNorm_pos_of_ne_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    0 < dualNorm F ξ := by
  rw [← hF.apply_legendreInv_eq_dualNorm]
  exact hF.pos_of_ne_zero (hF.legendreInv_ne_zero hξ)

/-- The dual norm vanishes at `ξ` if and only if `ξ = 0`. -/
theorem IsC2MinkowskiNorm.dualNorm_eq_zero_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} : dualNorm F ξ = 0 ↔ ξ = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦ (hF.dualNorm_pos_of_ne_zero hne).ne' h,
    fun h ↦ h ▸ dualNorm_zero F⟩

/-- Positive `1`-homogeneity of the dual norm. -/
theorem IsC2MinkowskiNorm.dualNorm_pos_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm F (t • ξ) = t * dualNorm F ξ := by
  rw [← hF.apply_legendreInv_eq_dualNorm, hF.legendreInv_pos_smul ht, hF.smul_pos ht,
    hF.apply_legendreInv_eq_dualNorm]

/-- Nonnegative `1`-homogeneity of the dual norm. -/
theorem IsC2MinkowskiNorm.dualNorm_smul_nonneg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm F (t • ξ) = t * dualNorm F ξ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact hF.dualNorm_pos_smul ht_pos ξ

/-- **One-Sided Finsler Cauchy--Schwarz Inequality.** `⟪ξ, y⟫ ≤ dualNorm F ξ * F y`. -/
theorem IsC2MinkowskiNorm.inner_le_dualNorm_mul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ y : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, y⟫ ≤ dualNorm F ξ * F y := by
  have h := hF.inner_legendreMap_le (legendreInv F ξ) y
  rwa [hF.legendreMap_legendreInv, hF.apply_legendreInv_eq_dualNorm] at h

/-- **Dual Norm Equivalence.** There exist `0 < d₁ ≤ d₂` with `d₁ ‖ξ‖ ≤ dualNorm F ξ ≤ d₂ ‖ξ‖`. -/
theorem IsC2MinkowskiNorm.dualNorm_bounds {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ ≤ d₂ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), d₁ * ‖ξ‖ ≤ dualNorm F ξ ∧ dualNorm F ξ ≤ d₂ * ‖ξ‖ := by
  obtain ⟨c₁, c₂, hc₁, hle, hb⟩ := hF.exists_norm_bounds
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hle
  refine ⟨c₂⁻¹, c₁⁻¹, inv_pos.mpr hc₂, inv_anti₀ hc₁ hle, fun ξ ↦ ⟨?_, ?_⟩⟩
  · by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hcs := hF.inner_le_dualNorm_mul ξ ξ
      rw [real_inner_self_eq_norm_sq] at hcs
      have h1 : ‖ξ‖ ^ 2 ≤ dualNorm F ξ * (c₂ * ‖ξ‖) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hb ξ).2 (hF.dualNorm_nonneg ξ))
      have h2 : ‖ξ‖ ≤ dualNorm F ξ * c₂ := by nlinarith
      exact (inv_mul_le_iff₀ hc₂).mpr (by linarith)
  · by_cases hξ : ξ = 0
    · subst hξ; simp
    · set y := legendreInv F ξ
      have hy : y ≠ 0 := hF.legendreInv_ne_zero hξ
      have hFy : 0 < F y := hF.pos_of_ne_zero hy
      have h1 : F y ^ 2 ≤ ‖ξ‖ * ‖y‖ := by
        rw [hF.apply_legendreInv_eq_dualNorm, ← hF.inner_legendreInv_self]
        exact real_inner_le_norm ξ y
      have h2 : c₁ * (F y ^ 2) ≤ ‖ξ‖ * (c₁ * ‖y‖) := by
        calc c₁ * F y ^ 2 ≤ c₁ * (‖ξ‖ * ‖y‖) := mul_le_mul_of_nonneg_left h1 hc₁.le
          _ = ‖ξ‖ * (c₁ * ‖y‖) := by ring
      have h3 : c₁ * F y ^ 2 ≤ ‖ξ‖ * F y :=
        h2.trans (mul_le_mul_of_nonneg_left (hb y).1 (norm_nonneg ξ))
      have h4 : c₁ * F y ≤ ‖ξ‖ := by nlinarith
      rw [hF.apply_legendreInv_eq_dualNorm] at h4
      exact (le_inv_mul_iff₀' hc₁).mpr (by linarith)

/-- Continuity of `legendreInv F` everywhere on `ℝⁿ`. -/
theorem IsC2MinkowskiNorm.continuousAt_legendreInv {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (legendreInv F) ξ := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := hF.exists_norm_bounds
  obtain ⟨d₁, d₂, hd₁, hle_d, hdb⟩ := hF.dualNorm_bounds
  have hK : 0 < d₂ / c₁ := div_pos (lt_of_lt_of_le hd₁ hle_d) hc₁
  have hnorm_inv : ∀ ζ, ‖legendreInv F ζ‖ ≤ (d₂ / c₁) * ‖ζ‖ := fun ζ ↦ by
    have h1 := (hb (legendreInv F ζ)).1; rw [hF.apply_legendreInv_eq_dualNorm] at h1
    have h3 : ‖legendreInv F ζ‖ ≤ c₁⁻¹ * (d₂ * ‖ζ‖) :=
      (le_inv_mul_iff₀' hc₁).mpr (by linarith [h1.trans (hdb ζ).2])
    linarith [show c₁⁻¹ * (d₂ * ‖ζ‖) = (d₂ / c₁) * ‖ζ‖ by ring]
  by_cases hξ : ξ = 0
  · subst hξ; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (d₂ / c₁), div_pos hε hK, fun {ζ} hζ ↦ ?_⟩
    rw [dist_zero_right] at hζ
    rw [legendreInv_zero, dist_zero_right]
    exact (hnorm_inv ζ).trans_lt
      ((mul_lt_mul_of_pos_left hζ hK).trans_eq (mul_div_cancel₀ _ hK.ne'))
  · by_contra hnc; rw [Metric.continuousAt_iff] at hnc; push Not at hnc
    obtain ⟨ε, hε, hseq⟩ := hnc
    choose ζ hζ_dist hζ_far using fun k : ℕ ↦ hseq (1 / (k + 1 : ℝ)) (by positivity)
    set R := (d₂ / c₁) * (‖ξ‖ + 1)
    have hmem : ∀ k, legendreInv F (ζ k) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd : ‖ζ k - ξ‖ < 1 := (hζ_dist k).trans_le
        (div_le_one_of_le₀ (by norm_cast; omega) (by positivity))
      exact (hnorm_inv (ζ k)).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le (ζ k) ξ]) hK.le)
    obtain ⟨z₀, _, φ, hφ_mono, hz_lim⟩ := (isCompact_closedBall 0 R).tendsto_subseq hmem
    have hζ_lim : Tendsto (fun k ↦ ζ (φ k)) atTop (𝓝 ξ) := by
      rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ (hζ_dist (φ k)).trans_le ?_⟩
      have hle_n : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hk.trans (hφ_mono.id_le k)) 1
      exact (one_div_le_one_div_of_le (by positivity) hle_n).trans hN.le
    have hFz_pos : 0 < F z₀ := by
      have hhalf : ‖ξ‖ / 2 < ‖ξ‖ := half_lt_self (norm_pos_iff.mpr hξ)
      have hge_ev : ∀ᶠ k in atTop, d₁ * (‖ξ‖ / 2) ≤ F (legendreInv F (ζ (φ k))) := by
        filter_upwards [hζ_lim.norm.eventually (lt_mem_nhds hhalf)] with k hk
        rw [hF.apply_legendreInv_eq_dualNorm]
        exact (mul_le_mul_of_nonneg_left hk.le hd₁.le).trans (hdb _).1
      exact lt_of_lt_of_le (mul_pos hd₁ (half_pos (norm_pos_iff.mpr hξ)))
        (ge_of_tendsto (hF.continuous.continuousAt.tendsto.comp hz_lim) hge_ev)
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, hF.map_zero] at hFz_pos; exact lt_irrefl 0 hFz_pos
    let D : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap
    have hfderiv_cont : ContinuousAt (fderiv ℝ (halfSq F)) z₀ :=
      ((hF.contDiffAt_halfSq hz₀_ne).fderiv_right (m := 0) (by simp)).continuousAt
    have hleg_cont : ContinuousAt (legendreMap F) z₀ := D.continuous.continuousAt.comp hfderiv_cont
    have hleg_lim : Tendsto (fun k ↦ legendreMap F (legendreInv F (ζ (φ k)))) atTop
        (𝓝 (legendreMap F z₀)) := hleg_cont.tendsto.comp hz_lim
    simp_rw [hF.legendreMap_legendreInv] at hleg_lim
    have hz₀_eq : z₀ = legendreInv F ξ :=
      hF.injOn_legendreMap hz₀_ne (hF.legendreInv_ne_zero hξ)
        ((tendsto_nhds_unique hleg_lim hζ_lim).trans (hF.legendreMap_legendreInv ξ).symm)
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (hz₀_eq ▸ hz_lim) ε hε).exists
    exact not_lt_of_ge (hζ_far (φ k)) hk

/-- Global continuity of `legendreInv F`. -/
theorem IsC2MinkowskiNorm.continuous_legendreInv {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) : Continuous (legendreInv F) :=
  continuous_iff_continuousAt.mpr hF.continuousAt_legendreInv

/-- **Envelope / Legendre Derivative Formula.** For every `ξ : ℝⁿ`,
`HasFDerivAt (halfSq (dualNorm F)) (innerSL ℝ (legendreInv F ξ)) ξ`. -/
theorem IsC2MinkowskiNorm.hasFDerivAt_halfSq_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (halfSq (dualNorm F)) (innerSL ℝ (legendreInv F ξ)) ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : innerSL ℝ (legendreInv F 0) = (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
      rw [legendreInv_zero]; exact _root_.map_zero (innerSL ℝ)
    rw [h0]
    obtain ⟨_, d₂, hd₁, hle, hdb⟩ := hF.dualNorm_bounds
    exact hasFDerivAt_halfSq_zero_of_bound (dualNorm_zero F) hF.dualNorm_nonneg
      (lt_of_lt_of_le hd₁ hle) fun x ↦ (hdb x).2
  · set y := legendreInv F ξ; have hy := hF.legendreInv_ne_zero hξ
    have hFy := hF.pos_of_ne_zero hy; have hleg := hF.legendreMap_legendreInv ξ
    have hdual_y : dualNorm F ξ = F y := (hF.apply_legendreInv_eq_dualNorm ξ).symm
    have hinner_y : ⟪ξ, y⟫ = F y ^ 2 := by rw [← hleg, hF.inner_legendreMap_self y]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbound : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        ‖halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - (innerSL ℝ y) h‖ ≤
          ‖legendreInv F (ξ + h) - y‖ * ‖h‖ := by
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      filter_upwards [Metric.ball_mem_nhds 0 (div_pos (sq_pos_of_pos hFy) hyn)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hge0 : 0 ≤ F y + (F y)⁻¹ * ⟪h, y⟫ := by
        have hlt : -(F y ^ 2) < ⟪h, y⟫ := by
          linarith [(abs_lt.mp ((abs_real_inner_le_norm h y).trans_lt
            ((lt_div_iff₀ hyn).mp hh))).1]
        have hmul : 0 ≤ F y * (F y + (F y)⁻¹ * ⟪h, y⟫) := by
          rw [mul_add, ← sq, mul_inv_cancel_left₀ hFy.ne']; linarith
        exact nonneg_of_mul_nonneg_right hmul hFy
      have hlow : 0 ≤ halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - ⟪y, h⟫ := by
        have hw : F ((F y)⁻¹ • y) = 1 := by
          rw [hF.smul_pos (inv_pos.mpr hFy), inv_mul_cancel₀ hFy.ne']
        have hsup : F y + (F y)⁻¹ * ⟪h, y⟫ ≤ dualNorm F (ξ + h) := by
          have hle : ⟪ξ + h, (F y)⁻¹ • y⟫ ≤ dualNorm F (ξ + h) :=
            le_csSup (hF.dualNorm_bddAbove (ξ + h)) ⟨(F y)⁻¹ • y, hw, rfl⟩
          rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, hinner_y, sq,
            inv_mul_cancel_left₀ hFy.ne'] at hle
          exact hle
        have hsq := pow_le_pow_left₀ hge0 hsup 2
        rw [halfSq_apply, halfSq_apply, hdual_y, real_inner_comm h y]
        have hexp : (F y + (F y)⁻¹ * ⟪h, y⟫) ^ 2 =
            F y ^ 2 + 2 * ⟪h, y⟫ + ((F y)⁻¹ * ⟪h, y⟫) ^ 2 := by
          have hmul : F y * ((F y)⁻¹ * ⟪h, y⟫) = ⟪h, y⟫ := mul_inv_cancel_left₀ hFy.ne' _
          calc (F y + (F y)⁻¹ * ⟪h, y⟫) ^ 2
              = F y ^ 2 + 2 * (F y * ((F y)⁻¹ * ⟪h, y⟫)) + ((F y)⁻¹ * ⟪h, y⟫) ^ 2 := by ring
            _ = F y ^ 2 + 2 * ⟪h, y⟫ + ((F y)⁻¹ * ⟪h, y⟫) ^ 2 := by rw [hmul]
        nlinarith [sq_nonneg ((F y)⁻¹ * ⟪h, y⟫)]
      have hupp : halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - ⟪y, h⟫ ≤
          ‖legendreInv F (ξ + h) - y‖ * ‖h‖ := by
        set z := legendreInv F (ξ + h)
        have hconv : ⟪ξ, z - y⟫ ≤ halfSq F z - halfSq F y := by
          by_cases hzy : z = y
          · rw [hzy, sub_self, inner_zero_right, sub_self]
          · simpa [hleg] using (hF.inner_legendreMap_sub_lt hy hzy).le
        have hz_eq : halfSq (dualNorm F) (ξ + h) = ⟪ξ + h, z⟫ - halfSq F z := by
          rw [halfSq_apply, halfSq_apply, ← hF.apply_legendreInv_eq_dualNorm (ξ + h)]
          have hiz := hF.inner_legendreInv_self (ξ + h)
          rw [← hF.apply_legendreInv_eq_dualNorm (ξ + h)] at hiz; linarith
        have hy_eq : halfSq (dualNorm F) ξ = ⟪ξ, y⟫ - halfSq F y := by
          rw [halfSq_apply, halfSq_apply, hdual_y, hinner_y]; ring
        have hsub : halfSq (dualNorm F) (ξ + h) - halfSq (dualNorm F) ξ - ⟪y, h⟫ =
            (⟪ξ, z - y⟫ - (halfSq F z - halfSq F y)) + ⟪z - y, h⟫ := by
          rw [hz_eq, hy_eq, inner_add_left, inner_sub_right, inner_sub_left, real_inner_comm h z,
            real_inner_comm h y, real_inner_comm y h]; ring
        rw [hsub]; linarith [real_inner_le_norm (z - y) h]
      rw [innerSL_apply_apply, Real.norm_of_nonneg hlow]; exact hupp
    have hlim : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖legendreInv F (ξ + h) - y‖)
        (𝓝 0) (𝓝 0) := by
      have hadd : ContinuousAt (fun h : EuclideanSpace ℝ (Fin n) ↦ ξ + h) 0 :=
        continuousAt_const.add continuousAt_id
      have hc0 : ContinuousAt (fun h : EuclideanSpace ℝ (Fin n) ↦ legendreInv F (ξ + h)) 0 :=
        (show ContinuousAt (legendreInv F) (ξ + 0) by
          simpa using hF.continuousAt_legendreInv ξ).comp hadd
      have hsub : ContinuousAt (fun h : EuclideanSpace ℝ (Fin n) ↦ legendreInv F (ξ + h) - y) 0 :=
        hc0.sub continuousAt_const
      simpa [y] using hsub.norm.tendsto
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [hbound, hlim.eventually (gt_mem_nhds hc)] with h hb1 hb2
    exact hb1.trans (mul_le_mul_of_nonneg_right hb2.le (norm_nonneg h))

/-- Fréchet derivative of `(dualNorm F)²` everywhere on `ℝⁿ` (including `ξ = 0`). -/
theorem IsC2MinkowskiNorm.hasFDerivAt_sq_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun ζ ↦ dualNorm F ζ ^ 2) ((2 : ℝ) • innerSL ℝ (legendreInv F ξ)) ξ := by
  have heq : (fun ζ ↦ dualNorm F ζ ^ 2) = fun ζ ↦ 2 * halfSq (dualNorm F) ζ :=
    funext fun ζ ↦ (two_mul_halfSq (dualNorm F) ζ).symm
  rw [heq]
  exact (hF.hasFDerivAt_halfSq_dualNorm ξ).const_mul (2 : ℝ)

/-- Gradient of `(dualNorm F)²` everywhere on `ℝⁿ` (including `ξ = 0`). -/
theorem IsC2MinkowskiNorm.gradient_sq_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun ζ ↦ dualNorm F ζ ^ 2) ξ = (2 : ℝ) • legendreInv F ξ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hF.hasFDerivAt_sq_dualNorm ξ).fderiv,
    smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]

/-- `(dualNorm F)²` is globally `C¹` on `ℝⁿ`. -/
theorem IsC2MinkowskiNorm.contDiff_sq_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) : ContDiff ℝ 1 (fun ζ ↦ dualNorm F ζ ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun ξ ↦ (hF.hasFDerivAt_sq_dualNorm ξ).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (fun ζ ↦ dualNorm F ζ ^ 2) =
      fun ξ ↦ (2 : ℝ) • innerSL ℝ (legendreInv F ξ) :=
    funext fun ξ ↦ (hF.hasFDerivAt_sq_dualNorm ξ).fderiv
  rw [hfeq]
  exact Continuous.const_smul ((innerSL ℝ).continuous.comp hF.continuous_legendreInv) (2 : ℝ)

/-- Global continuity of `dualNorm F`. -/
theorem IsC2MinkowskiNorm.continuous_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) : Continuous (dualNorm F) := by
  have heq : dualNorm F = fun ξ ↦ Real.sqrt (dualNorm F ξ ^ 2) :=
    funext fun ξ ↦ (Real.sqrt_sq (hF.dualNorm_nonneg ξ)).symm
  rw [heq]
  exact Real.continuous_sqrt.comp hF.contDiff_sq_dualNorm.continuous

/-- Fréchet derivative of `dualNorm F` at every `ξ ≠ 0`. -/
theorem IsC2MinkowskiNorm.hasFDerivAt_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    HasFDerivAt (dualNorm F) ((dualNorm F ξ)⁻¹ • innerSL ℝ (legendreInv F ξ)) ξ := by
  have hpos := hF.dualNorm_pos_of_ne_zero hξ
  have h2_ne : dualNorm F ξ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  convert (hF.hasFDerivAt_sq_dualNorm ξ).sqrt h2_ne using 1
  · ext ζ; exact (Real.sqrt_sq (hF.dualNorm_nonneg ζ)).symm
  · ext w
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq (hF.dualNorm_nonneg ξ)]
    field_simp [hpos.ne']

/-- **Gradient of the Dual Norm.** For `ξ ≠ 0`,
`gradient (dualNorm F) ξ = (dualNorm F ξ)⁻¹ • legendreInv F ξ`. -/
theorem IsC2MinkowskiNorm.gradient_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    gradient (dualNorm F) ξ = (dualNorm F ξ)⁻¹ • legendreInv F ξ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hF.hasFDerivAt_dualNorm hξ).fderiv,
    smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]

/-- **Euler's Identity for the Dual Norm.** For every `ξ : ℝⁿ`,
`⟪gradient (dualNorm F) ξ, ξ⟫ = dualNorm F ξ`. -/
theorem IsC2MinkowskiNorm.inner_gradient_dualNorm_self {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (dualNorm F) ξ, ξ⟫ = dualNorm F ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [hF.gradient_dualNorm hξ, real_inner_smul_left, real_inner_comm, hF.inner_legendreInv_self,
      sq, inv_mul_cancel_left₀ (hF.dualNorm_pos_of_ne_zero hξ).ne']

/-! ### 3. Bellettini--Paolini / Cianchi--Salani Duality Identities -/

/-- **Bellettini--Paolini Identity I.** For `x ≠ 0`, `F (gradient (dualNorm F) x) = 1`. -/
theorem IsC2MinkowskiNorm.apply_gradient_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    F (gradient (dualNorm F) x) = 1 := by
  have hpos := hF.dualNorm_pos_of_ne_zero hx
  rw [hF.gradient_dualNorm hx, hF.smul_pos (inv_pos.mpr hpos), hF.apply_legendreInv_eq_dualNorm,
    inv_mul_cancel₀ hpos.ne']

/-- **Bellettini--Paolini Identity II.** For `x ≠ 0`, `dualNorm F (gradient F x) = 1`. -/
theorem IsC2MinkowskiNorm.dualNorm_gradient {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    dualNorm F (gradient F x) = 1 := by
  have hpos := hF.pos_of_ne_zero hx
  rw [hF.gradient_eq_inv_smul_legendreMap hx, hF.dualNorm_pos_smul (inv_pos.mpr hpos),
    hF.dualNorm_legendreMap, inv_mul_cancel₀ hpos.ne']

/-- **Bellettini--Paolini Inversion I.** For `x ≠ 0`,
`dualNorm F x • gradient F (gradient (dualNorm F) x) = x`. -/
theorem IsC2MinkowskiNorm.dualNorm_smul_gradient_gradient_dualNorm
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsC2MinkowskiNorm F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    dualNorm F x • gradient F (gradient (dualNorm F) x) = x := by
  have hpos := hF.dualNorm_pos_of_ne_zero hx
  have hunit : F (gradient (dualNorm F) x) = 1 := hF.apply_gradient_dualNorm hx
  have hgrad : gradient F (gradient (dualNorm F) x) = legendreMap F (gradient (dualNorm F) x) := by
    rw [hF.legendreMap_eq_smul_gradient, hunit, one_smul]
  rw [hgrad, hF.gradient_dualNorm hx, hF.legendreMap_pos_smul (inv_pos.mpr hpos),
    hF.legendreMap_legendreInv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **Bellettini--Paolini Inversion II.** For `x ≠ 0`,
`F x • gradient (dualNorm F) (gradient F x) = x`. -/
theorem IsC2MinkowskiNorm.smul_gradient_dualNorm_gradient
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsC2MinkowskiNorm F)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    F x • gradient (dualNorm F) (gradient F x) = x := by
  have hpos := hF.pos_of_ne_zero hx
  have hunit : dualNorm F (gradient F x) = 1 := hF.dualNorm_gradient hx
  have hne : gradient F x ≠ 0 := fun h0 ↦ by rw [h0, dualNorm_zero] at hunit; norm_num at hunit
  rw [hF.gradient_dualNorm hne, hunit, inv_one, one_smul, hF.gradient_eq_inv_smul_legendreMap hx,
    hF.legendreInv_pos_smul (inv_pos.mpr hpos), hF.legendreInv_legendreMap, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

/-! ### 4. Reversible Symmetries -/

/-- If `F` is reversible, then `dualNorm F` is also reversible: `dualNorm F (-ξ) = dualNorm F ξ`. -/
theorem IsReversible.isReversible_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hrev : IsReversible F) : IsReversible (dualNorm F) := by
  intro ξ
  rw [dualNorm_def, dualNorm_def]
  congr 1; ext r; constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, by simpa [hrev y] using hy, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨-y, by simpa [hrev y] using hy, by simp⟩

/-- For a reversible $C^2$ strictly convex Minkowski norm, `dualNorm F (t • ξ) = |t| * dualNorm F ξ`
for all `t : ℝ`. -/
theorem IsC2MinkowskiNorm.dualNorm_smul_abs {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (hrev : IsReversible F) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm F (t • ξ) = |t| * dualNorm F ξ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, show t • ξ = (-t) • (-ξ) by simp, hF.dualNorm_pos_smul (neg_pos.mpr ht),
      hrev.isReversible_dualNorm ξ]
  · simp
  · rw [abs_of_pos ht, hF.dualNorm_pos_smul ht]

/-- **Two-Sided Finsler Cauchy--Schwarz Inequality** for reversible $C^2$ strictly convex Minkowski
norms: `|⟪x, y⟫| ≤ F x * dualNorm F y`. -/
theorem IsC2MinkowskiNorm.abs_inner_le_mul_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (hrev : IsReversible F) (x y : EuclideanSpace ℝ (Fin n)) :
    |⟪x, y⟫| ≤ F x * dualNorm F y := by
  rw [abs_le]
  constructor
  · have hneg := hF.inner_le_dualNorm_mul y (-x)
    rw [inner_neg_right, real_inner_comm, hrev x, mul_comm] at hneg
    linarith
  · rw [real_inner_comm, mul_comm]
    exact hF.inner_le_dualNorm_mul y x

/-- For a reversible $C^2$ strictly convex Minkowski norm, `legendreMap F` is odd. -/
theorem IsC2MinkowskiNorm.legendreMap_neg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (hrev : IsReversible F) (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap F (-y) = -legendreMap F y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.legendreMap_zero]
  let N : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := -ContinuousLinearMap.id ℝ _
  have heq : (fun u ↦ halfSq F (N u)) = halfSq F := funext fun u ↦ by
    simp [N, halfSq_apply, hrev u]
  have hcomp : HasFDerivAt (fun u ↦ halfSq F (N u)) ((fderiv ℝ (halfSq F) (-y)).comp N) y :=
    ((hF.contDiffAt_halfSq (neg_ne_zero.mpr hy)).differentiableAt (by simp)).hasFDerivAt.comp
      y N.hasFDerivAt
  have hf_eq := (heq ▸ hcomp).unique
    ((hF.contDiffAt_halfSq hy).differentiableAt (by simp)).hasFDerivAt
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := DFunLike.congr_fun hf_eq w
  simp only [ContinuousLinearMap.comp_apply, N, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, ← inner_legendreMap] at hw
  rw [inner_neg_left]; linarith

/-- For a reversible $C^2$ strictly convex Minkowski norm,
`legendreMap F (t • y) = t • legendreMap F y` for **every** real scalar `t : ℝ`. -/
theorem IsC2MinkowskiNorm.legendreMap_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (hrev : IsReversible F) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    legendreMap F (t • y) = t • legendreMap F y := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [show t • y = (-t) • (-y) by simp, hF.legendreMap_pos_smul (neg_pos.mpr ht),
      hF.legendreMap_neg hrev, smul_neg, neg_smul, neg_neg]
  · simp [hF.legendreMap_zero]
  · exact hF.legendreMap_pos_smul ht y

/-- For a reversible $C^2$ strictly convex Minkowski norm, `legendreInv F` is odd. -/
theorem IsC2MinkowskiNorm.legendreInv_neg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (hrev : IsReversible F) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (-ξ) = -legendreInv F ξ := by
  rw [hF.legendreInv_eq_iff, hF.legendreMap_neg hrev, hF.legendreMap_legendreInv]

/-- For a reversible $C^2$ strictly convex Minkowski norm,
`legendreInv F (t • ξ) = t • legendreInv F ξ` for **every** real scalar `t : ℝ`. -/
theorem IsC2MinkowskiNorm.legendreInv_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsC2MinkowskiNorm F) (hrev : IsReversible F) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    legendreInv F (t • ξ) = t • legendreInv F ξ := by
  rw [hF.legendreInv_eq_iff, hF.legendreMap_smul hrev, hF.legendreMap_legendreInv]

end EuclideanDuality

/-! ### 5. Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

/-- Every Euclidean norm on `ℝⁿ` is a $C^2$ strictly convex Minkowski norm. -/
theorem isC2MinkowskiNorm_norm {n : ℕ} :
    IsC2MinkowskiNorm (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) :=
  isMinkowskiNorm_norm.isC2MinkowskiNorm

/-- The planar $\ell^4$ norm `(y₀⁴ + y₁⁴)^{1/4}` on `ℝ²`, illustrating a reversible $C^2$ strictly
convex Minkowski norm whose Hessian degenerates along the coordinate axes. -/
@[expose]
noncomputable def ell4Norm2 (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (Real.sqrt (y 0 ^ 4 + y 1 ^ 4))

/-- Definitional formula for `FinslerGeometry.ell4Norm2`. -/
theorem ell4Norm2_def :
    ell4Norm2 = fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (Real.sqrt (y 0 ^ 4 + y 1 ^ 4)) := rfl

/-- Pointwise evaluation of `FinslerGeometry.ell4Norm2`. -/
@[simp, grind =]
theorem ell4Norm2_apply (y : EuclideanSpace ℝ (Fin 2)) :
    ell4Norm2 y = Real.sqrt (Real.sqrt (y 0 ^ 4 + y 1 ^ 4)) := rfl

/-- Nonnegativity of `ell4Norm2`. -/
theorem ell4Norm2_nonneg (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ell4Norm2 y := Real.sqrt_nonneg _

/-- The square of `ell4Norm2 y` is `√(y₀⁴ + y₁⁴)`. -/
theorem sq_ell4Norm2 (y : EuclideanSpace ℝ (Fin 2)) :
    ell4Norm2 y ^ 2 = Real.sqrt (y 0 ^ 4 + y 1 ^ 4) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

/-- The fourth power of `ell4Norm2 y` is `y₀⁴ + y₁⁴`. -/
theorem pow_four_ell4Norm2 (y : EuclideanSpace ℝ (Fin 2)) :
    ell4Norm2 y ^ 4 = y 0 ^ 4 + y 1 ^ 4 := by
  have hnn : 0 ≤ y 0 ^ 4 + y 1 ^ 4 := by positivity
  calc ell4Norm2 y ^ 4 = (ell4Norm2 y ^ 2) ^ 2 := by ring
    _ = Real.sqrt (y 0 ^ 4 + y 1 ^ 4) ^ 2 := by rw [sq_ell4Norm2]
    _ = y 0 ^ 4 + y 1 ^ 4 := Real.sq_sqrt hnn

/-- `ell4Norm2` vanishes at `0`. -/
theorem ell4Norm2_zero : ell4Norm2 0 = 0 := by simp [ell4Norm2_apply]

private lemma sum_pow_four_pos {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    0 < y 0 ^ 4 + y 1 ^ 4 := by
  have hex : ∃ i : Fin 2, y i ≠ 0 := by
    by_contra hall; push Not at hall; exact hy (by ext i; exact hall i)
  rcases Fin.exists_fin_two.mp hex with h0 | h1
  · have hpos : 0 < (y 0 ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_ne_zero h0)
    nlinarith [show (y 0 ^ 2) ^ 2 = y 0 ^ 4 by ring, show 0 ≤ y 1 ^ 4 by positivity]
  · have hpos : 0 < (y 1 ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_ne_zero h1)
    nlinarith [show (y 1 ^ 2) ^ 2 = y 1 ^ 4 by ring, show 0 ≤ y 0 ^ 4 by positivity]

/-- `ell4Norm2` is strictly positive off `0`. -/
theorem ell4Norm2_pos {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) : 0 < ell4Norm2 y :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sum_pow_four_pos hy))

/-- Absolute `1`-homogeneity of `ell4Norm2` under real scalar multiplication. -/
theorem ell4Norm2_smul (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ell4Norm2 (t • y) = |t| * ell4Norm2 y := by
  have h1 : (t * y 0) ^ 4 + (t * y 1) ^ 4 = (t ^ 2) ^ 2 * (y 0 ^ 4 + y 1 ^ 4) := by ring
  rw [ell4Norm2_apply, ell4Norm2_apply]
  change Real.sqrt (Real.sqrt ((t * y 0) ^ 4 + (t * y 1) ^ 4)) = _
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg t),
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- `ell4Norm2` is reversible. -/
theorem isReversible_ell4Norm2 : IsReversible ell4Norm2 := fun y ↦ by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using ell4Norm2_smul (-1) y

/-- Positive `1`-homogeneity of `ell4Norm2` on `{0}ᶜ`. -/
theorem isPosHomogeneousOn_ell4Norm2 :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) ell4Norm2 := by
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro y _ t ht; rw [Real.rpow_one, smul_eq_mul, ell4Norm2_smul, abs_of_pos ht]

/-- `ell4Norm2` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_ell4Norm2 :
    ContDiffOn ℝ ∞ ell4Norm2 ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hq : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 4 + y 1 ^ 4)
      ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) :=
    (p₀.contDiff.contDiffOn.pow 4).add (p₁.contDiff.contDiffOn.pow 4)
  have hs1 := hq.sqrt fun _ hy ↦ (sum_pow_four_pos hy).ne'
  rw [ell4Norm2_def]; exact hs1.sqrt fun _ hy ↦ (Real.sqrt_pos.mpr (sum_pow_four_pos hy)).ne'

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := by
  by_contra hlt; push Not at hlt; nlinarith

/-- **Subadditivity (Minkowski Inequality) for `ell4Norm2`.** For all `u, v ∈ ℝ²`,
`ell4Norm2 (u + v) ≤ ell4Norm2 u + ell4Norm2 v`. -/
theorem ell4Norm2_add_le (u v : EuclideanSpace ℝ (Fin 2)) :
    ell4Norm2 (u + v) ≤ ell4Norm2 u + ell4Norm2 v := by
  set U := ell4Norm2 u; set V := ell4Norm2 v
  have hU : 0 ≤ U := ell4Norm2_nonneg u; have hV : 0 ≤ V := ell4Norm2_nonneg v
  have hU4 : U ^ 4 = u 0 ^ 4 + u 1 ^ 4 := pow_four_ell4Norm2 u
  have hV4 : V ^ 4 = v 0 ^ 4 + v 1 ^ 4 := pow_four_ell4Norm2 v
  set a := u 0; set c := u 1; set b := v 0; set d := v 1
  have h22 : a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 ≤ U ^ 2 * V ^ 2 := by
    refine le_of_sq_le_sq_nonneg ?_ (by positivity)
    have hid : U ^ 4 * V ^ 4 - (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) ^ 2 =
        (a ^ 2 * d ^ 2 - c ^ 2 * b ^ 2) ^ 2 := by rw [hU4, hV4]; ring
    nlinarith [sq_nonneg (a ^ 2 * d ^ 2 - c ^ 2 * b ^ 2),
      show (U ^ 2 * V ^ 2) ^ 2 = U ^ 4 * V ^ 4 by ring]
  have h31 : a ^ 3 * b + c ^ 3 * d ≤ U ^ 3 * V := by
    refine le_of_sq_le_sq_nonneg ?_ (by positivity)
    have hcs : U ^ 4 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) - (a ^ 3 * b + c ^ 3 * d) ^ 2 =
        (a ^ 2 * c * d - c ^ 2 * a * b) ^ 2 := by rw [hU4]; ring
    nlinarith [sq_nonneg (a ^ 2 * c * d - c ^ 2 * a * b),
      mul_le_mul_of_nonneg_left h22 (show 0 ≤ U ^ 4 by positivity),
      show U ^ 4 * (U ^ 2 * V ^ 2) = (U ^ 3 * V) ^ 2 by ring]
  have h13 : a * b ^ 3 + c * d ^ 3 ≤ U * V ^ 3 := by
    refine le_of_sq_le_sq_nonneg ?_ (by positivity)
    have hcs : V ^ 4 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) - (a * b ^ 3 + c * d ^ 3) ^ 2 =
        (b ^ 2 * c * d - d ^ 2 * a * b) ^ 2 := by rw [hV4]; ring
    nlinarith [sq_nonneg (b ^ 2 * c * d - d ^ 2 * a * b),
      mul_le_mul_of_nonneg_left h22 (show 0 ≤ V ^ 4 by positivity),
      show V ^ 4 * (U ^ 2 * V ^ 2) = (U * V ^ 3) ^ 2 by ring]
  have h4 : (ell4Norm2 (u + v) ^ 2) ^ 2 ≤ ((U + V) ^ 2) ^ 2 := by
    calc (ell4Norm2 (u + v) ^ 2) ^ 2 = ell4Norm2 (u + v) ^ 4 := by ring
      _ = (a + b) ^ 4 + (c + d) ^ 4 := pow_four_ell4Norm2 (u + v)
      _ = U ^ 4 + 4 * (a ^ 3 * b + c ^ 3 * d) + 6 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) +
            4 * (a * b ^ 3 + c * d ^ 3) + V ^ 4 := by rw [hU4, hV4]; ring
      _ ≤ U ^ 4 + 4 * (U ^ 3 * V) + 6 * (U ^ 2 * V ^ 2) + 4 * (U * V ^ 3) + V ^ 4 := by linarith
      _ = ((U + V) ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq_nonneg (le_of_sq_le_sq_nonneg h4 (by positivity)) (by positivity)

private lemma fourth_strict_convex {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hxy : x ≠ y) : (a * x + b * y) ^ 4 < a * x ^ 4 + b * y ^ 4 := by
  have hb_eq : b = 1 - a := by linarith
  have h1 : (a * x + b * y) ^ 2 < a * x ^ 2 + b * y ^ 2 := by
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [hb_eq]; ring
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith
  have h2 : (a * x ^ 2 + b * y ^ 2) ^ 2 ≤ a * x ^ 4 + b * y ^ 4 := by
    have hdiff : a * x ^ 4 + b * y ^ 4 - (a * x ^ 2 + b * y ^ 2) ^ 2 =
        a * b * (x ^ 2 - y ^ 2) ^ 2 := by
      rw [hb_eq]; ring
    have hnn : 0 ≤ a * b * (x ^ 2 - y ^ 2) ^ 2 := by positivity
    linarith
  have hnn_lhs : 0 ≤ (a * x + b * y) ^ 2 := sq_nonneg _
  have hlt_sq : ((a * x + b * y) ^ 2) ^ 2 < (a * x ^ 2 + b * y ^ 2) ^ 2 :=
    pow_lt_pow_left₀ h1 hnn_lhs two_ne_zero
  linarith [show ((a * x + b * y) ^ 2) ^ 2 = (a * x + b * y) ^ 4 by ring]

/-- `ell4Norm2` is a $C^2$ strictly convex Minkowski norm on `ℝ²`. -/
theorem isC2MinkowskiNorm_ell4Norm2 : IsC2MinkowskiNorm ell4Norm2 := by
  refine ⟨ell4Norm2_nonneg, ell4Norm2_zero, isPosHomogeneousOn_ell4Norm2, ?_, convex_univ, ?_⟩
  · have heq : (fun y ↦ ell4Norm2 y ^ 2) = fun y ↦ Real.sqrt (y 0 ^ 4 + y 1 ^ 4) :=
      funext sq_ell4Norm2
    rw [heq]
    intro y hy
    have hpos : 0 < y 0 ^ 4 + y 1 ^ 4 := sum_pow_four_pos hy
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hpoly : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 4 + z 1 ^ 4) :=
      (p0.contDiff.pow 4).add (p1.contDiff.pow 4)
    exact (hpoly.contDiffAt.contDiffWithinAt).sqrt hpos.ne'
  · intro u _ v _ huv a b ha hb hab
    have htri : ell4Norm2 (a • u + b • v) ≤ a * ell4Norm2 u + b * ell4Norm2 v := by
      calc ell4Norm2 (a • u + b • v) ≤ ell4Norm2 (a • u) + ell4Norm2 (b • v) :=
            ell4Norm2_add_le _ _
        _ = a * ell4Norm2 u + b * ell4Norm2 v := by
            rw [ell4Norm2_smul, abs_of_pos ha, ell4Norm2_smul, abs_of_pos hb]
    by_cases heq : ell4Norm2 u = ell4Norm2 v
    · have hcoord : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
        by_contra h; push Not at h
        exact huv (by ext i; fin_cases i <;> simp [h.1, h.2])
      have hle0 : (a * u 0 + b * v 0) ^ 4 ≤ a * u 0 ^ 4 + b * v 0 ^ 4 := by
        by_cases h0 : u 0 = v 0
        · rw [h0]; have : a * v 0 + b * v 0 = v 0 := by linear_combination v 0 * hab
          rw [this]; linear_combination -v 0 ^ 4 * hab
        · exact (fourth_strict_convex ha hb hab h0).le
      have hle1 : (a * u 1 + b * v 1) ^ 4 ≤ a * u 1 ^ 4 + b * v 1 ^ 4 := by
        by_cases h1 : u 1 = v 1
        · rw [h1]; have : a * v 1 + b * v 1 = v 1 := by linear_combination v 1 * hab
          rw [this]; linear_combination -v 1 ^ 4 * hab
        · exact (fourth_strict_convex ha hb hab h1).le
      have hlt4 : (a * u 0 + b * v 0) ^ 4 + (a * u 1 + b * v 1) ^ 4 <
          a * (u 0 ^ 4 + u 1 ^ 4) + b * (v 0 ^ 4 + v 1 ^ 4) := by
        rcases hcoord with h0 | h1
        · linarith [fourth_strict_convex ha hb hab h0]
        · linarith [fourth_strict_convex ha hb hab h1]
      have hpow4 : ell4Norm2 (a • u + b • v) ^ 4 < a * ell4Norm2 u ^ 4 + b * ell4Norm2 v ^ 4 := by
        simpa only [pow_four_ell4Norm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hlt4
      have hrhs4 : a * ell4Norm2 u ^ 4 + b * ell4Norm2 v ^ 4 = ell4Norm2 v ^ 4 := by
        rw [heq]; linear_combination ell4Norm2 v ^ 4 * hab
      rw [hrhs4] at hpow4
      have hsq_lt : ell4Norm2 (a • u + b • v) ^ 2 < ell4Norm2 v ^ 2 := by
        nlinarith [sq_nonneg (ell4Norm2 (a • u + b • v) ^ 2), sq_nonneg (ell4Norm2 v ^ 2)]
      simp only [smul_eq_mul, heq]
      nlinarith
    · have hsq_tri : ell4Norm2 (a • u + b • v) ^ 2 ≤ (a * ell4Norm2 u + b * ell4Norm2 v) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      have hstrict_sq : (a * ell4Norm2 u + b * ell4Norm2 v) ^ 2 <
          a * ell4Norm2 u ^ 2 + b * ell4Norm2 v ^ 2 := by
        have hb_eq : b = 1 - a := by linarith
        have hdiff : a * ell4Norm2 u ^ 2 + b * ell4Norm2 v ^ 2 -
            (a * ell4Norm2 u + b * ell4Norm2 v) ^ 2 = a * b * (ell4Norm2 u - ell4Norm2 v) ^ 2 := by
          rw [hb_eq]; ring
        have hpos : 0 < a * b * (ell4Norm2 u - ell4Norm2 v) ^ 2 :=
          mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr heq))
        linarith
      simp only [smul_eq_mul]; linarith

/-- At `y = e₀` and `w = e₁`, `fundamentalTensor ell4Norm2 e₀ e₁ e₁ = 0`. -/
theorem fundamentalTensor_ell4Norm2_single_eq_zero :
    fundamentalTensor ell4Norm2
      (EuclideanSpace.single (0 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₀ + t • e₁
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [γ, e₀, e₁, EuclideanSpace.single] at h
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ e₁ t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e₁).const_add e₀
  have hg_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ (halfSq ell4Norm2) (γ t) := fun t ↦
    (contDiffOn_halfSq contDiffOn_ell4Norm2).contDiffAt
      (isOpen_compl_singleton.mem_nhds (hγ_ne t))
  have hh_eq : ∀ t : ℝ, halfSq ell4Norm2 (γ t) = (1 / 2 : ℝ) * Real.sqrt (1 + t ^ 4) :=
    fun t ↦ by
      have hc0 : (γ t) 0 = 1 := by simp [γ, e₀, e₁, EuclideanSpace.single]
      have hc1 : (γ t) 1 = t := by simp [γ, e₀, e₁, EuclideanSpace.single]
      rw [halfSq_apply, ell4Norm2_apply, hc0, hc1, one_pow,
        Real.sq_sqrt (Real.sqrt_nonneg _), one_div]
  have hh_deriv1 : ∀ t : ℝ,
      HasDerivAt (fun s ↦ halfSq ell4Norm2 (γ s)) (t ^ 3 * (Real.sqrt (1 + t ^ 4))⁻¹) t :=
    fun t ↦ by
      rw [funext hh_eq]
      have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 4) (4 * t ^ 3) t := by
        simpa using (hasDerivAt_pow 4 t).const_add (1 : ℝ)
      have hpos : 0 < 1 + t ^ 4 := by positivity
      refine ((hp.sqrt hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
      have hsq_ne : Real.sqrt (1 + t ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsq_ne]; ring
  have hchain1 : ∀ t : ℝ,
      fderiv ℝ (halfSq ell4Norm2) (γ t) e₁ = t ^ 3 * (Real.sqrt (1 + t ^ 4))⁻¹ := fun t ↦
    (((hg_cd t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).unique
      (hh_deriv1 t)
  have hchain2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (halfSq ell4Norm2) (γ t) e₁)
      (fundamentalTensor ell4Norm2 e₀ e₁ e₁) 0 := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ (halfSq ell4Norm2)) (γ 0) :=
      (((hg_cd 0).of_le (by simp)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp_hasDerivAt 0
      (hdf.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0))).congr_deriv (by simp [γ]; rfl)
  have hh_deriv2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 * (Real.sqrt (1 + t ^ 4))⁻¹) 0 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (0 : ℝ) ^ (3 - 1)) 0 := hasDerivAt_pow 3 0
    have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 4))⁻¹) 0 :=
      (((differentiableAt_id.pow 4).const_add 1).sqrt (by norm_num)).inv (by norm_num)
    exact (hd1.mul hd2.hasDerivAt).congr_deriv (by norm_num)
  rw [funext hchain1] at hchain2; exact hchain2.unique hh_deriv2

/-- **Strict Separation Witness.** `ell4Norm2` is NOT a strongly convex `IsMinkowskiNorm`, because
its fundamental tensor vanishes in direction `e₁` at base point `e₀`. -/
theorem not_isMinkowskiNorm_ell4Norm2 : ¬ IsMinkowskiNorm ell4Norm2 := fun hM ↦ by
  have he₀ : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [EuclideanSpace.single] at h
  have he₁ : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 1; simp [EuclideanSpace.single] at h
  have hpos := hM.fundamentalTensor_pos he₀ he₁
  rw [fundamentalTensor_ell4Norm2_single_eq_zero] at hpos; exact lt_irrefl 0 hpos

end Witnesses

end FinslerGeometry
