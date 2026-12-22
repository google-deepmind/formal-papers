module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Planar Moving Frames, Within-Set Regular Plane Curves, and Legendre Curves

Develops the differential geometry of planar moving frames, within-set regular plane curves, and
smooth Legendre curves and frontals in the unit tangent bundle $\mathbb{R}^2 \times S^1$ over the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` on top of `PaperLib.Geometry.Euclidean.PlanarCurve`:

1. **Within-set calculus and linear-algebraic extensions for `rot90`, `planarCross`, and
   `planarRot`**: within-set and smoothness rules for `EuclideanGeometry.rot90`, compatibility of
   `EuclideanGeometry.planarCross` with `LinearMap.det`, inner-product and composition identities
   for `EuclideanGeometry.planarRot`, `uniqueDiffOn_of_convex_nontrivial`, and existence of a
   smooth angle lift `exists_contDiffOn_planarRot_eq` between any two smooth unit vector fields on
   a nontrivial convex real set.
2. **Within-set regular plane curves and Frenet equations on intervals**: `IsRegularPlaneCurveOn`,
   unit tangent `regularTangent`, unit normal `regularNormal`, within-set signed curvature
   `planarSignedCurvatureOn` (bridged via `planarSignedCurvatureOn_univ` and
   `planarSignedCurvatureOn_of_mem_interior` to `EuclideanGeometry.planarSignedCurvature`),
   general-speed and unit-speed Frenet equations, and differentiation of rotated frame fields.
3. **Legendre curves, planar frontals, and curvature comparison**: `IsLegendreCurveOn`,
   `IsPlanarFrontalOn`, coframe vector `legendreMu`, Legendre curvature invariants
   $(\ell, \beta) = (\mathrm{legendreL}, \mathrm{legendreBeta})$, Legendre Frenet formulas,
   singular-point and inflection-point characterizations (`IsLegendreInflectionAt`), normal-sign
   reversal, open-neighborhood `deriv` bridges, the curvature relation $\ell = \kappa |\beta|$ on
   regular loci, and concrete regular and singular frontal witnesses (unit circle and circle
   involute).

## Main declarations

* `EuclideanGeometry.hasDerivWithinAt_rot90_comp`, `EuclideanGeometry.derivWithin_rot90_comp`,
  `EuclideanGeometry.contDiffOn_rot90_comp`, `EuclideanGeometry.planarCross_comp_linearMap`,
  `EuclideanGeometry.planarRot_planarRot`, `EuclideanGeometry.inner_planarRot_self`,
  `EuclideanGeometry.contDiffOn_planarRot`.
* `LegendreCurve.uniqueDiffOn_of_convex_nontrivial`,
  `LegendreCurve.exists_contDiffOn_planarRot_eq`.
* `LegendreCurve.IsRegularPlaneCurveOn`, `LegendreCurve.regularTangent`,
  `LegendreCurve.regularNormal`, `LegendreCurve.planarSignedCurvatureOn`,
  `LegendreCurve.planarSignedCurvatureOn_univ`,
  `LegendreCurve.planarSignedCurvatureOn_of_mem_interior`,
  `LegendreCurve.IsRegularPlaneCurveOn.derivWithin_regularTangent`,
  `LegendreCurve.IsRegularPlaneCurveOn.derivWithin_regularNormal`,
  `LegendreCurve.IsRegularPlaneCurveOn.derivWithin_planarRot_regularTangent_of_unitSpeed`.
* `LegendreCurve.IsLegendreCurveOn`, `LegendreCurve.IsPlanarFrontalOn`,
  `LegendreCurve.legendreMu`, `LegendreCurve.legendreL`, `LegendreCurve.legendreBeta`,
  `LegendreCurve.IsLegendreInflectionAt`, `LegendreCurve.IsLegendreCurveOn.neg_normal`,
  `LegendreCurve.IsRegularPlaneCurveOn.isLegendreCurveOn_regularNormal`,
  `LegendreCurve.IsLegendreCurveOn.legendreL_eq_planarSignedCurvatureOn_mul_abs_beta`,
  `LegendreCurve.unitCircle`, `LegendreCurve.circleInvolute`.

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, *Bertrand Legendre curves in the unit tangent bundle
  over Euclidean plane*, arXiv:2604.07905 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

namespace EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Within-set calculus and algebraic extensions for `rot90`, `planarCross`, `planarRot` -/

private lemma inner_eq_coords (u v : ℝ²) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Inner-product preservation under `EuclideanGeometry.rot90`. -/
@[simp, grind =] theorem inner_rot90_rot90 (u v : ℝ²) : ⟪rot90 u, rot90 v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simpa only [rot90LI_apply] using rot90LI.inner_map_map u v

/-- Skew-symmetry of `EuclideanGeometry.rot90` with respect to the Euclidean inner product. -/
theorem inner_rot90_left (u v : ℝ²) : ⟪rot90 u, v⟫_ℝ = -⟪u, rot90 v⟫_ℝ := by
  rw [inner_eq_coords, inner_eq_coords]; simp only [rot90_apply_zero, rot90_apply_one]; ring

/-- Within-set derivative of `rot90 ∘ f`. -/
theorem hasDerivWithinAt_rot90_comp {f : ℝ → ℝ²} {f' : ℝ²} {I : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' I t) :
    HasDerivWithinAt (fun u ↦ rot90 (f u)) (rot90 f') I t := by
  simpa only [Function.comp_def, rot90CLM_apply] using
    rot90CLM.hasFDerivAt.comp_hasDerivWithinAt t hf

/-- Commutation of `derivWithin` with `rot90` at points of unique differentiability. -/
theorem derivWithin_rot90_comp (f : ℝ → ℝ²) {I : Set ℝ} {t : ℝ}
    (hI : UniqueDiffWithinAt ℝ I t) :
    derivWithin (fun u ↦ rot90 (f u)) I t = rot90 (derivWithin f I t) := by
  by_cases hf : DifferentiableWithinAt ℝ f I t
  · exact (hasDerivWithinAt_rot90_comp hf.hasDerivWithinAt).derivWithin hI
  · have hrf : ¬ DifferentiableWithinAt ℝ (fun u ↦ rot90 (f u)) I t := fun h ↦
      hf <| (rot90LI.symm.toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt t
        h).congr (fun u _ ↦ by simp) (by simp)
    rw [derivWithin_zero_of_not_differentiableWithinAt hf,
      derivWithin_zero_of_not_differentiableWithinAt hrf, rot90_zero]

/-- Pointwise derivative of `rot90 ∘ f`. -/
theorem hasDerivAt_rot90_comp {f : ℝ → ℝ²} {f' : ℝ²} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ rot90 (f u)) (rot90 f') t := by
  simpa only [Function.comp_def, rot90CLM_apply] using rot90CLM.hasFDerivAt.comp_hasDerivAt t hf

/-- Commutation of `deriv` with `rot90`. -/
theorem deriv_rot90_comp (f : ℝ → ℝ²) (t : ℝ) :
    deriv (fun u ↦ rot90 (f u)) t = rot90 (deriv f t) := by
  simpa only [← derivWithin_univ] using derivWithin_rot90_comp f uniqueDiffWithinAt_univ

/-- Smoothness of `rot90 ∘ f` on a set. -/
theorem contDiffOn_rot90_comp {n : WithTop ℕ∞} {f : ℝ → ℝ²} {I : Set ℝ}
    (hf : ContDiffOn ℝ n f I) : ContDiffOn ℝ n (fun u ↦ rot90 (f u)) I := by
  simpa only [Function.comp_def, rot90CLM_apply] using rot90CLM.contDiff.comp_contDiffOn hf

/-- Smoothness of `rot90 ∘ f` at a point. -/
theorem contDiffAt_rot90_comp {n : WithTop ℕ∞} {f : ℝ → ℝ²} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) : ContDiffAt ℝ n (fun u ↦ rot90 (f u)) t := by
  simpa only [Function.comp_def, rot90CLM_apply] using rot90CLM.contDiff.contDiffAt.comp t hf

@[simp, grind =] theorem planarCross_neg_left (u v : ℝ²) :
    planarCross (-u) v = -planarCross u v := by
  simp only [planarCross_def, PiLp.neg_apply]; ring

@[simp, grind =] theorem planarCross_neg_right (u v : ℝ²) :
    planarCross u (-v) = -planarCross u v := by
  simp only [planarCross_def, PiLp.neg_apply]; ring

@[simp, grind =] theorem planarCross_rot90_self (u : ℝ²) :
    planarCross (rot90 u) u = -‖u‖ ^ 2 := by
  rw [planarCross_antisymm, planarCross_self_rot90]

/-- Naturality of `planarCross` under any real linear endomorphism of `ℝ²`. -/
theorem planarCross_comp_linearMap (L : ℝ² →ₗ[ℝ] ℝ²) (u v : ℝ²) :
    planarCross (L u) (L v) = LinearMap.det L * planarCross u v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb_repr : ∀ w : ℝ², ∀ i : Fin 2, b.repr w i = w i := fun _ _ ↦ rfl
  have hdecomp : ∀ w : ℝ², w = w 0 • b 0 + w 1 • b 1 := fun w ↦ by
    conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_two]
    rw [hb_repr, hb_repr]
  rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
  have hM : ∀ i j : Fin 2, LinearMap.toMatrix b b L i j = (L (b j)) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply, hb_repr]
  simp only [hM]
  have hLu : L u = u 0 • L (b 0) + u 1 • L (b 1) := by
    conv_lhs => rw [hdecomp u, map_add, map_smul, map_smul]
  have hLv : L v = v 0 • L (b 0) + v 1 • L (b 1) := by
    conv_lhs => rw [hdecomp v, map_add, map_smul, map_smul]
  rw [hLu, hLv, planarCross_def, planarCross_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Pointwise evaluation `planarRot 0 ν = ν`. -/
theorem planarRot_zero_apply (ν : ℝ²) : planarRot 0 ν = ν := by simp

/-- Pointwise evaluation `planarRot (π / 2) ν = rot90 ν`. -/
theorem planarRot_pi_div_two_apply (ν : ℝ²) : planarRot (Real.pi / 2) ν = rot90 ν := by simp

@[simp, grind =] theorem planarRot_neg_pi_div_two_apply (ν : ℝ²) :
    planarRot (-(Real.pi / 2)) ν = -rot90 ν := by
  simp [planarRot_apply]

@[simp, grind =] theorem planarRot_add_pi_apply (θ : ℝ) (ν : ℝ²) :
    planarRot (θ + Real.pi) ν = -planarRot θ ν := by
  rw [planarRot_apply, planarRot_apply, Real.cos_add_pi, Real.sin_add_pi]
  ext i; simp [smul_eq_mul]; ring

/-- Expansion of `rot90 (planarRot θ ν)` in `{ν, rot90 ν}`. -/
@[simp, grind =] theorem rot90_planarRot (θ : ℝ) (ν : ℝ²) :
    rot90 (planarRot θ ν) = -Real.sin θ • ν + Real.cos θ • rot90 ν := by
  rw [planarRot_apply, rot90_add, rot90_smul, rot90_smul, rot90_rot90, smul_neg, neg_smul, add_comm]

/-- Rotating `planarRot θ ν` by $\pi / 2$ shifts the angle to $\theta + \pi / 2$. -/
theorem rot90_planarRot_eq (θ : ℝ) (ν : ℝ²) :
    rot90 (planarRot θ ν) = planarRot (θ + Real.pi / 2) ν := by
  rw [rot90_planarRot, planarRot_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_smul]

@[simp, grind =] theorem planarRot_planarRot (β α : ℝ) (ν : ℝ²) :
    planarRot β (planarRot α ν) = planarRot (α + β) ν := by
  rw [← planarRot_add, add_comm]

/-- Inner product between two rotated vectors in the same unit moving frame. -/
@[simp, grind =] theorem inner_planarRot_self {ν : ℝ²} (hν : ‖ν‖ = 1) (α β : ℝ) :
    ⟪planarRot α ν, planarRot β ν⟫_ℝ = Real.cos (α - β) := by
  rw [planarRot_apply, planarRot_apply, Real.cos_sub]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_rot90, inner_rot90_self, real_inner_self_eq_norm_sq, norm_rot90, hν]
  ring

/-- Smoothness of `t ↦ planarRot (θ t) (ν t)` on `I`. -/
theorem contDiffOn_planarRot {n : WithTop ℕ∞} {I : Set ℝ} {θ : ℝ → ℝ} {ν : ℝ → ℝ²}
    (hθ : ContDiffOn ℝ n θ I) (hν : ContDiffOn ℝ n ν I) :
    ContDiffOn ℝ n (fun t ↦ planarRot (θ t) (ν t)) I := by
  have h := ((Real.contDiff_cos.comp_contDiffOn hθ).smul hν).add
    ((Real.contDiff_sin.comp_contDiffOn hθ).smul (contDiffOn_rot90_comp hν))
  exact h.congr fun t _ ↦ planarRot_apply (θ t) (ν t)

end EuclideanGeometry

namespace LegendreCurve

open EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 2. Smooth angle lifting on nontrivial convex intervals -/

private lemma norm_sq_eq_coords (v : ℝ²) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Every nontrivial convex subset of `ℝ` has unique derivatives at all of its points. -/
theorem uniqueDiffOn_of_convex_nontrivial {I : Set ℝ} (hI : Convex ℝ I)
    (hIn : I.Nontrivial) : UniqueDiffOn ℝ I := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hIn
  refine uniqueDiffOn_convex hI ⟨(x + y) / 2, mem_interior.mpr ?_⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨Ioo x y, Ioo_subset_Icc_self.trans (hI.ordConnected.out hx hy), isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩
  · exact ⟨Ioo y x, Ioo_subset_Icc_self.trans (hI.ordConnected.out hy hx), isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩

private lemma inner_derivWithin_self_eq_zero {I : Set ℝ} {ν : ℝ → ℝ²} {t : ℝ}
    (hIu : UniqueDiffOn ℝ I) (hν : DifferentiableWithinAt ℝ ν I t)
    (hν1 : ∀ s ∈ I, ‖ν s‖ = 1) (ht : t ∈ I) :
    ⟪derivWithin ν I t, ν t⟫_ℝ = 0 := by
  have hd := hν.hasDerivWithinAt.norm_sq
  have hc : HasDerivWithinAt (fun s ↦ ‖ν s‖ ^ 2) 0 I t :=
    (hasDerivWithinAt_const t I (1 : ℝ)).congr (fun s hs ↦ by simp [hν1 s hs]) (by simp [hν1 t ht])
  have h0 := (hd.derivWithin (hIu t ht)).symm.trans (hc.derivWithin (hIu t ht))
  rw [real_inner_comm]; linarith

private lemma hasDerivWithinAt_unit_vec {I : Set ℝ} {ν : ℝ → ℝ²} {t : ℝ}
    (hIu : UniqueDiffOn ℝ I) (hν : DifferentiableWithinAt ℝ ν I t)
    (hν1 : ∀ s ∈ I, ‖ν s‖ = 1) (ht : t ∈ I) :
    HasDerivWithinAt ν (⟪derivWithin ν I t, rot90 (ν t)⟫_ℝ • rot90 (ν t)) I t := by
  have hexp := eq_inner_smul_add_rot90_of_norm_eq_one (hν1 t ht) (derivWithin ν I t)
  rw [inner_derivWithin_self_eq_zero hIu hν hν1 ht, zero_smul, zero_add] at hexp
  exact hexp ▸ hν.hasDerivWithinAt

private lemma hasDerivWithinAt_planarRot_of_angVel {I : Set ℝ} {ν : ℝ → ℝ²} {θ : ℝ → ℝ}
    {φ dθ : ℝ} {t : ℝ} (hν : HasDerivWithinAt ν (φ • rot90 (ν t)) I t)
    (hθ : HasDerivWithinAt θ dθ I t) :
    HasDerivWithinAt (fun u ↦ planarRot (θ u) (ν u))
      ((dθ + φ) • rot90 (planarRot (θ t) (ν t))) I t := by
  have hrν : HasDerivWithinAt (fun u ↦ rot90 (ν u)) (-φ • ν t) I t :=
    (hasDerivWithinAt_rot90_comp hν).congr_deriv
      (by rw [rot90_smul, rot90_rot90, smul_neg, neg_smul])
  have hsum := (hθ.cos.smul hν).add (hθ.sin.smul hrν)
  refine (hsum.congr (fun u _ ↦ planarRot_apply (θ u) (ν u))
    (planarRot_apply (θ t) (ν t))).congr_deriv ?_
  rw [rot90_planarRot]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma hasDerivWithinAt_intervalIntegral_of_convex {I : Set ℝ} {φ : ℝ → ℝ} {t₀ t : ℝ}
    (hI : Convex ℝ I) (hφ : ContinuousOn φ I) (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ ∫ x in t₀..u, φ x) (φ t) I t := by
  have hint : ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable φ volume a b := fun a ha b hb ↦
    (hφ.mono (hI.ordConnected.uIcc_subset ha hb)).intervalIntegrable
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hφ t ht) ε hε
  filter_upwards [Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩] with u ⟨hu_ball, huI⟩
  have hdiff : ((∫ x in t₀..u, φ x) - ∫ x in t₀..t, φ x) - (u - t) • φ t =
      ∫ x in t..u, (φ x - φ t) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint t₀ ht₀ t ht)
      (hint t ht u huI)
    rw [intervalIntegral.integral_sub (hint t ht u huI) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    linarith
  change ‖((∫ x in t₀..u, φ x) - ∫ x in t₀..t, φ x) - (u - t) • φ t‖ ≤ ε * ‖u - t‖
  rw [hdiff, Real.norm_eq_abs (u - t)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
  have hx_uIcc : x ∈ uIcc t u := uIoc_subset_uIcc hx
  have hxt : dist x t < δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu_ball
    rw [Real.dist_eq, abs_lt]; rw [mem_uIcc] at hx_uIcc
    rcases hx_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← dist_eq_norm]
  exact (hclose (hI.ordConnected.uIcc_subset ht huI hx_uIcc) hxt).le

private lemma contDiffOn_intervalIntegral_of_convex {I : Set ℝ} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hφ : ContDiffOn ℝ ∞ φ I) (ht₀ : t₀ ∈ I) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ x in t₀..u, φ x) I := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have hderiv : ∀ t ∈ I, HasDerivWithinAt (fun u ↦ ∫ x in t₀..u, φ x) (φ t) I t :=
    fun t ht ↦ hasDerivWithinAt_intervalIntegral_of_convex hI hφ.continuousOn ht₀ ht
  rw [contDiffOn_infty_iff_derivWithin hIu]
  exact ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
    hφ.congr fun t ht ↦ (hderiv t ht).derivWithin (hIu t ht)⟩

/-- **Smooth angle lifting on a nontrivial interval**: for any two smooth unit vector fields
`ν, v : ℝ → ℝ²` on a nontrivial convex set `I ⊆ ℝ`, there exists a smooth angle function
`θ : ℝ → ℝ` on `I` such that `v t = planarRot (θ t) (ν t)` for all `t ∈ I`. -/
theorem exists_contDiffOn_planarRot_eq {I : Set ℝ} {ν v : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial)
    (hν : ContDiffOn ℝ ∞ ν I) (hv : ContDiffOn ℝ ∞ v I)
    (hν1 : ∀ t ∈ I, ‖ν t‖ = 1) (hv1 : ∀ t ∈ I, ‖v t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧ ∀ t ∈ I, v t = planarRot (θ t) (ν t) := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  obtain ⟨t₀, ht₀⟩ := hIn.nonempty
  set c₀ : ℝ := ⟪v t₀, ν t₀⟫_ℝ
  set s₀ : ℝ := ⟪v t₀, rot90 (ν t₀)⟫_ℝ
  have hcs_sq : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    simpa [c₀, s₀, hv1 t₀ ht₀] using
      (norm_sq_eq_inner_sq_add_inner_rot90_sq (hν1 t₀ ht₀) (v t₀)).symm
  let z₀ : ℂ := ⟨c₀, s₀⟩
  have hz₀_norm : ‖z₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z₀, sq] using hcs_sq
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; exact one_ne_zero)
  let θ₀ : ℝ := Complex.arg z₀
  have hvt₀ : v t₀ = planarRot θ₀ (ν t₀) := by
    have hc : Real.cos θ₀ = c₀ := by simpa [θ₀, z₀, hz₀_norm] using Complex.cos_arg hz₀_ne
    have hs : Real.sin θ₀ = s₀ := by simpa [θ₀, z₀, hz₀_norm] using Complex.sin_arg z₀
    rw [planarRot_apply, hc, hs]
    exact eq_inner_smul_add_rot90_of_norm_eq_one (hν1 t₀ ht₀) (v t₀)
  let φv : ℝ → ℝ := fun t ↦ ⟪derivWithin v I t, rot90 (v t)⟫_ℝ
  let φn : ℝ → ℝ := fun t ↦ ⟪derivWithin ν I t, rot90 (ν t)⟫_ℝ
  let φ : ℝ → ℝ := fun t ↦ φv t - φn t
  have hφ_smooth : ContDiffOn ℝ ∞ φ I :=
    ((hv.derivWithin hIu (by simp)).inner ℝ (contDiffOn_rot90_comp hv)).sub
      ((hν.derivWithin hIu (by simp)).inner ℝ (contDiffOn_rot90_comp hν))
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ x in t₀..t, φ x
  have hθ_smooth : ContDiffOn ℝ ∞ θ I :=
    contDiffOn_const.add (contDiffOn_intervalIntegral_of_convex hI hIn hφ_smooth ht₀)
  refine ⟨θ, hθ_smooth, fun t ht ↦ ?_⟩
  let w : ℝ → ℝ² := fun u ↦ planarRot (θ u) (ν u)
  have hwt₀ : v t₀ - w t₀ = 0 := by simp [w, θ, hvt₀]
  have hdiff_zero : ∀ u ∈ I, HasDerivWithinAt (fun s ↦ ‖v s - w s‖ ^ 2) 0 I u := by
    intro u hu
    have hdu_v : HasDerivWithinAt v (φv u • rot90 (v u)) I u :=
      hasDerivWithinAt_unit_vec hIu (hv.differentiableOn (by simp) u hu) hv1 hu
    have hdu_n : HasDerivWithinAt ν (φn u • rot90 (ν u)) I u :=
      hasDerivWithinAt_unit_vec hIu (hν.differentiableOn (by simp) u hu) hν1 hu
    have hdu_θ : HasDerivWithinAt θ (φ u) I u :=
      (hasDerivWithinAt_intervalIntegral_of_convex hI hφ_smooth.continuousOn ht₀ hu).const_add θ₀
    have hdu_w : HasDerivWithinAt w (φv u • rot90 (w u)) I u :=
      (hasDerivWithinAt_planarRot_of_angVel hdu_n hdu_θ).congr_deriv
        (by simp [w, φ, sub_add_cancel])
    have hsub : HasDerivWithinAt (fun s ↦ v s - w s) (φv u • rot90 (v u - w u)) I u :=
      (hdu_v.sub hdu_w).congr_deriv (by rw [rot90_sub, smul_sub])
    refine hsub.norm_sq.congr_deriv ?_
    rw [real_inner_smul_right, real_inner_comm, inner_rot90_self, mul_zero, mul_zero]
  have hconst := hI.is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hdiff_zero u hu).differentiableWithinAt)
    (fun u hu ↦ by ext1; simp [fderivWithin_derivWithin, (hdiff_zero u hu).derivWithin (hIu u hu)])
    ht ht₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa [hwt₀] using hconst)))

/-! ### 3. Within-set regular plane curves and Frenet equations on intervals -/

/-- A smooth map `γ : ℝ → ℝ²` is a regular plane curve on `I` if it is $C^\infty$ on `I` and its
within-set velocity `derivWithin γ I t` vanishes nowhere on `I`. -/
def IsRegularPlaneCurveOn (I : Set ℝ) (γ : ℝ → ℝ²) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0

theorem isRegularPlaneCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ²) :
    IsRegularPlaneCurveOn I γ = (ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0) := by rfl

@[simp, grind =] theorem isRegularPlaneCurveOn_iff (I : Set ℝ) (γ : ℝ → ℝ²) :
    IsRegularPlaneCurveOn I γ ↔ ContDiffOn ℝ ∞ γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0 := Iff.rfl

/-- Smoothness component of `LegendreCurve.IsRegularPlaneCurveOn`. -/
theorem IsRegularPlaneCurveOn.contDiffOn {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) : ContDiffOn ℝ ∞ γ I := hγ.1

/-- Nonvanishing-velocity component of `LegendreCurve.IsRegularPlaneCurveOn`. -/
theorem IsRegularPlaneCurveOn.derivWithin_ne_zero {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) {t : ℝ} (ht : t ∈ I) : derivWithin γ I t ≠ 0 := hγ.2 t ht

/-- Strictly positive speed of a regular plane curve on `I`. -/
theorem IsRegularPlaneCurveOn.norm_derivWithin_pos {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) {t : ℝ} (ht : t ∈ I) : 0 < ‖derivWithin γ I t‖ :=
  norm_pos_iff.mpr (hγ.derivWithin_ne_zero ht)

/-- Within-set unit tangent vector $\mathbf{t}(t) = \dot{\gamma}(t) / |\dot{\gamma}(t)|$ of a plane
curve `γ` on `I`. -/
noncomputable def regularTangent (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) : ℝ² :=
  ‖derivWithin γ I t‖⁻¹ • derivWithin γ I t

theorem regularTangent_def (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) :
    regularTangent I γ t = ‖derivWithin γ I t‖⁻¹ • derivWithin γ I t := by rfl

/-- On `univ`, `regularTangent univ γ` coincides with `EuclideanGeometry.planarUnitTangent γ`. -/
@[simp] theorem regularTangent_univ (γ : ℝ → ℝ²) (t : ℝ) :
    regularTangent univ γ t = planarUnitTangent γ t := by
  rw [regularTangent_def, planarUnitTangent_def, derivWithin_univ]

/-- Within-set unit normal vector $\mathbf{n}(t) = J(\mathbf{t}(t))$ of a plane curve `γ` on `I`. -/
noncomputable def regularNormal (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) : ℝ² :=
  rot90 (regularTangent I γ t)

theorem regularNormal_def (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) :
    regularNormal I γ t = rot90 (regularTangent I γ t) := by rfl

/-- On `univ`, `regularNormal univ γ` coincides with `EuclideanGeometry.planarUnitNormal γ`. -/
@[simp] theorem regularNormal_univ (γ : ℝ → ℝ²) (t : ℝ) :
    regularNormal univ γ t = planarUnitNormal γ t := by
  rw [regularNormal_def, planarUnitNormal_def, regularTangent_univ]

/-- Within-set signed planar curvature
$\kappa(t) = (\dot{\gamma}_0(t)\ddot{\gamma}_1(t) - \dot{\gamma}_1(t)\ddot{\gamma}_0(t)) /
|\dot{\gamma}(t)|^3$ of a plane curve `γ` on `I`. -/
noncomputable def planarSignedCurvatureOn (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) : ℝ :=
  planarCross (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) / ‖derivWithin γ I t‖ ^ 3

theorem planarSignedCurvatureOn_def (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) :
    planarSignedCurvatureOn I γ t =
      planarCross (derivWithin γ I t) (derivWithin (derivWithin γ I) I t) /
        ‖derivWithin γ I t‖ ^ 3 := by rfl

/-- On `univ`, `planarSignedCurvatureOn univ γ` coincides with
`EuclideanGeometry.planarSignedCurvature γ`. -/
@[simp] theorem planarSignedCurvatureOn_univ (γ : ℝ → ℝ²) (t : ℝ) :
    planarSignedCurvatureOn univ γ t = planarSignedCurvature γ t := by
  simp [planarSignedCurvatureOn_def, planarSignedCurvature_def, derivWithin_univ]

/-- At any interior point `t ∈ interior I`, `planarSignedCurvatureOn I γ t` coincides with
`EuclideanGeometry.planarSignedCurvature γ t`. -/
theorem planarSignedCurvatureOn_of_mem_interior {I : Set ℝ} (γ : ℝ → ℝ²) {t : ℝ}
    (ht : t ∈ interior I) :
    planarSignedCurvatureOn I γ t = planarSignedCurvature γ t := by
  have hnhds : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hev : derivWithin γ I =ᶠ[𝓝 t] deriv γ := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)
  rw [planarSignedCurvatureOn_def, planarSignedCurvature_def, derivWithin_of_mem_nhds hnhds,
    derivWithin_of_mem_nhds hnhds, hev.deriv_eq]

/-- On an open set `I`, `planarSignedCurvatureOn I γ t` coincides with
`EuclideanGeometry.planarSignedCurvature γ t`. -/
theorem planarSignedCurvatureOn_of_isOpen {I : Set ℝ} (hI : IsOpen I) (γ : ℝ → ℝ²) {t : ℝ}
    (ht : t ∈ I) : planarSignedCurvatureOn I γ t = planarSignedCurvature γ t :=
  planarSignedCurvatureOn_of_mem_interior γ (hI.interior_eq.symm ▸ ht)

@[simp] theorem norm_derivWithin_smul_regularTangent (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) :
    ‖derivWithin γ I t‖ • regularTangent I γ t = derivWithin γ I t := by
  by_cases hv : derivWithin γ I t = 0
  · simp [regularTangent_def, hv]
  · rw [regularTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- The unit tangent of a regular plane curve has norm `1` at every point of `I`. -/
theorem IsRegularPlaneCurveOn.norm_regularTangent {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) {t : ℝ} (ht : t ∈ I) : ‖regularTangent I γ t‖ = 1 := by
  have hpos := hγ.norm_derivWithin_pos ht
  rw [regularTangent_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- The unit normal of a regular plane curve has norm `1` at every point of `I`. -/
theorem IsRegularPlaneCurveOn.norm_regularNormal {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) {t : ℝ} (ht : t ∈ I) : ‖regularNormal I γ t‖ = 1 := by
  rw [regularNormal_def, norm_rot90, hγ.norm_regularTangent ht]

@[simp] theorem inner_regularTangent_regularNormal (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) :
    ⟪regularTangent I γ t, regularNormal I γ t⟫_ℝ = 0 := inner_self_rot90 _

@[simp] theorem inner_regularNormal_regularTangent (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) :
    ⟪regularNormal I γ t, regularTangent I γ t⟫_ℝ = 0 := inner_rot90_self _

@[simp] theorem rot90_regularNormal (I : Set ℝ) (γ : ℝ → ℝ²) (t : ℝ) :
    rot90 (regularNormal I γ t) = -regularTangent I γ t := rot90_rot90 _

/-- Smoothness of `regularTangent I γ` on a nontrivial convex interval `I`. -/
theorem IsRegularPlaneCurveOn.contDiffOn_regularTangent {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial) :
    ContDiffOn ℝ ∞ (regularTangent I γ) I := by
  have hd : ContDiffOn ℝ ∞ (derivWithin γ I) I :=
    hγ.contDiffOn.derivWithin (uniqueDiffOn_of_convex_nontrivial hI hIn) (by simp)
  exact ((hd.norm ℝ fun t ht ↦ hγ.derivWithin_ne_zero ht).inv
    fun t ht ↦ (hγ.norm_derivWithin_pos ht).ne').smul hd

/-- Smoothness of `regularNormal I γ` on a nontrivial convex interval `I`. -/
theorem IsRegularPlaneCurveOn.contDiffOn_regularNormal {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial) :
    ContDiffOn ℝ ∞ (regularNormal I γ) I :=
  contDiffOn_rot90_comp (hγ.contDiffOn_regularTangent hI hIn)

/-- Smoothness of `planarSignedCurvatureOn I γ` on a nontrivial convex interval `I`. -/
theorem IsRegularPlaneCurveOn.contDiffOn_planarSignedCurvatureOn {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial) :
    ContDiffOn ℝ ∞ (planarSignedCurvatureOn I γ) I := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  have hd : ContDiffOn ℝ ∞ (derivWithin γ I) I := hγ.contDiffOn.derivWithin hIu (by simp)
  have hdd : ContDiffOn ℝ ∞ (derivWithin (derivWithin γ I) I) I := hd.derivWithin hIu (by simp)
  have hdet : ContDiffOn ℝ ∞ (fun t ↦ planarCross (derivWithin γ I t)
      (derivWithin (derivWithin γ I) I t)) I := by
    simpa only [planarCross_eq_inner_rot90] using (contDiffOn_rot90_comp hd).inner ℝ hdd
  exact hdet.div ((hd.norm ℝ fun t ht ↦ hγ.derivWithin_ne_zero ht).pow 3)
    fun t ht ↦ pow_ne_zero 3 (hγ.norm_derivWithin_pos ht).ne'

/-- Within-set Frenet derivative of the unit tangent vector for a general-speed regular plane
curve. -/
theorem IsRegularPlaneCurveOn.hasDerivWithinAt_regularTangent {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (regularTangent I γ)
      ((‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t) • regularNormal I γ t) I t := by
  have hIu := uniqueDiffOn_of_convex_nontrivial hI hIn
  let v := derivWithin γ I
  let a := derivWithin v I t
  have hv_smooth : ContDiffOn ℝ ∞ v I := hγ.contDiffOn.derivWithin hIu (by simp)
  have hv_deriv : HasDerivWithinAt v a I t :=
    (hv_smooth.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hr_pos : 0 < ‖v t‖ := hγ.norm_derivWithin_pos ht
  have hnorm_deriv : HasDerivWithinAt (fun u ↦ ‖v u‖) (⟪v t, a⟫_ℝ / ‖v t‖) I t := by
    have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hr_pos.ne')).comp_hasDerivWithinAt t
      hv_deriv.norm_sq
    refine (hsqrt.congr (fun u _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
      (Real.sqrt_sq (norm_nonneg _)).symm).congr_deriv ?_
    rw [Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne']
  have hinv_deriv : HasDerivWithinAt (fun u ↦ ‖v u‖⁻¹) (-(⟪v t, a⟫_ℝ / ‖v t‖ ^ 3)) I t :=
    (hnorm_deriv.inv hr_pos.ne').congr_deriv (by field_simp [hr_pos.ne'])
  refine (hinv_deriv.smul hv_deriv).congr_deriv ?_
  have ha_decomp : a = (‖v t‖⁻¹ * ⟪v t, a⟫_ℝ) • regularTangent I γ t +
      (‖v t‖⁻¹ * planarCross (v t) a) • regularNormal I γ t := by
    have h := eq_inner_smul_add_rot90_of_norm_eq_one (hγ.norm_regularTangent ht) a
    have h1 : ⟪a, regularTangent I γ t⟫_ℝ = ‖v t‖⁻¹ * ⟪v t, a⟫_ℝ := by
      rw [regularTangent_def, real_inner_smul_right, real_inner_comm]
    have h2 : ⟪a, rot90 (regularTangent I γ t)⟫_ℝ = ‖v t‖⁻¹ * planarCross (v t) a := by
      rw [regularTangent_def, rot90_smul, real_inner_smul_right, real_inner_comm,
        planarCross_eq_inner_rot90]
    rwa [h1, h2, ← regularNormal_def] at h
  set ip := ⟪v t, a⟫_ℝ
  set d := planarCross (v t) a
  rw [ha_decomp, planarSignedCurvatureOn_def, regularTangent_def]
  change ‖v t‖⁻¹ • ((‖v t‖⁻¹ * ip) • (‖v t‖⁻¹ • v t) +
      (‖v t‖⁻¹ * d) • regularNormal I γ t) + -(ip / ‖v t‖ ^ 3) • v t =
    (‖v t‖ * (d / ‖v t‖ ^ 3)) • regularNormal I γ t
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hr_pos.ne']; ring

/-- General-speed planar Frenet equation for the derivative of `regularTangent I γ`. -/
theorem IsRegularPlaneCurveOn.derivWithin_regularTangent {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) :
    derivWithin (regularTangent I γ) I t =
      (‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t) • regularNormal I γ t :=
  (hγ.hasDerivWithinAt_regularTangent hI hIn ht).derivWithin
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Within-set Frenet derivative of the unit normal vector for a general-speed regular plane
curve. -/
theorem IsRegularPlaneCurveOn.hasDerivWithinAt_regularNormal {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (regularNormal I γ)
      (-(‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t) • regularTangent I γ t) I t :=
  (hasDerivWithinAt_rot90_comp (hγ.hasDerivWithinAt_regularTangent hI hIn ht)).congr_deriv
    (by rw [rot90_smul, rot90_regularNormal, smul_neg, neg_smul])

/-- General-speed planar Frenet equation for the derivative of `regularNormal I γ`. -/
theorem IsRegularPlaneCurveOn.derivWithin_regularNormal {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) :
    derivWithin (regularNormal I γ) I t =
      -(‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t) • regularTangent I γ t :=
  (hγ.hasDerivWithinAt_regularNormal hI hIn ht).derivWithin
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- At a unit-speed point (`‖derivWithin γ I s‖ = 1`), `regularTangent I γ s` equals
`derivWithin γ I s`. -/
theorem regularTangent_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hunit : ‖derivWithin γ I s‖ = 1) : regularTangent I γ s = derivWithin γ I s := by
  simp [regularTangent_def, hunit]

/-- At a unit-speed point (`‖derivWithin γ I s‖ = 1`), `regularNormal I γ s` equals
`rot90 (derivWithin γ I s)`. -/
theorem regularNormal_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hunit : ‖derivWithin γ I s‖ = 1) : regularNormal I γ s = rot90 (derivWithin γ I s) := by
  rw [regularNormal_def, regularTangent_of_unitSpeed hunit]

/-- At a unit-speed point (`‖derivWithin γ I s‖ = 1`), `planarSignedCurvatureOn` simplifies to
`planarCross (derivWithin γ I s) (derivWithin (derivWithin γ I) I s)`. -/
theorem planarSignedCurvatureOn_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ²} {s : ℝ}
    (hunit : ‖derivWithin γ I s‖ = 1) :
    planarSignedCurvatureOn I γ s =
      planarCross (derivWithin γ I s) (derivWithin (derivWithin γ I) I s) := by
  simp [planarSignedCurvatureOn_def, hunit]

/-- Unit-speed planar Frenet equation for `derivWithin (regularTangent I γ) I s`. -/
theorem IsRegularPlaneCurveOn.derivWithin_regularTangent_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {s : ℝ} (hs : s ∈ I) (hunit : ‖derivWithin γ I s‖ = 1) :
    derivWithin (regularTangent I γ) I s =
      planarSignedCurvatureOn I γ s • regularNormal I γ s := by
  rw [hγ.derivWithin_regularTangent hI hIn hs, hunit, one_mul]

/-- Unit-speed planar Frenet equation for `derivWithin (regularNormal I γ) I s`. -/
theorem IsRegularPlaneCurveOn.derivWithin_regularNormal_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {s : ℝ} (hs : s ∈ I) (hunit : ‖derivWithin γ I s‖ = 1) :
    derivWithin (regularNormal I γ) I s =
      -planarSignedCurvatureOn I γ s • regularTangent I γ s := by
  rw [hγ.derivWithin_regularNormal hI hIn hs, hunit, one_mul]

/-- Unit-speed curvature identity $\kappa(s) = \langle \mathbf{t}'(s), \mathbf{n}(s) \rangle$. -/
theorem IsRegularPlaneCurveOn.planarSignedCurvatureOn_eq_inner_regularNormal
    {I : Set ℝ} {γ : ℝ → ℝ²} (hγ : IsRegularPlaneCurveOn I γ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) {s : ℝ} (hs : s ∈ I)
    (hunit : ‖derivWithin γ I s‖ = 1) :
    planarSignedCurvatureOn I γ s =
      ⟪derivWithin (regularTangent I γ) I s, regularNormal I γ s⟫_ℝ := by
  rw [hγ.derivWithin_regularTangent_of_unitSpeed hI hIn hs hunit, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hγ.norm_regularNormal hs]; ring

/-- Derivative of a rotated moving-frame vector `planarRot (θ u) (regularTangent I γ u)` along a
general-speed regular plane curve. -/
theorem IsRegularPlaneCurveOn.derivWithin_planarRot_regularTangent {I : Set ℝ} {γ : ℝ → ℝ²}
    {θ : ℝ → ℝ} (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) (hθ : DifferentiableWithinAt ℝ θ I t) :
    derivWithin (fun u ↦ planarRot (θ u) (regularTangent I γ u)) I t =
      (derivWithin θ I t + ‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t) •
        rot90 (planarRot (θ t) (regularTangent I γ t)) :=
  (hasDerivWithinAt_planarRot_of_angVel (hγ.hasDerivWithinAt_regularTangent hI hIn ht)
    hθ.hasDerivWithinAt).derivWithin (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Derivative of a rotated moving-frame vector `planarRot (θ u) (regularTangent I γ u)` along a
regular plane curve at a unit-speed point `‖derivWithin γ I s‖ = 1`. -/
theorem IsRegularPlaneCurveOn.derivWithin_planarRot_regularTangent_of_unitSpeed {I : Set ℝ}
    {γ : ℝ → ℝ²} {θ : ℝ → ℝ} (hγ : IsRegularPlaneCurveOn I γ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) {s : ℝ} (hs : s ∈ I)
    (hunit : ‖derivWithin γ I s‖ = 1) (hθ : DifferentiableWithinAt ℝ θ I s) :
    derivWithin (fun u ↦ planarRot (θ u) (regularTangent I γ u)) I s =
      (derivWithin θ I s + planarSignedCurvatureOn I γ s) •
        rot90 (planarRot (θ s) (regularTangent I γ s)) := by
  rw [hγ.derivWithin_planarRot_regularTangent hI hIn hs hθ, hunit, one_mul]

/-! ### 4. Legendre curves, frontals, Legendre curvature $(\ell, \beta)$, and regular locus -/

/-- A pair `(γ, ν) : ℝ → ℝ² × ℝ²` is a smooth Legendre curve on `I` if both `γ` and `ν` are
$C^\infty$ on `I`, `ν` takes values in the unit circle $S^1$, and the contact condition
$\langle \dot{\gamma}(t), \nu(t) \rangle = 0$ holds at every $t \in I$. -/
def IsLegendreCurveOn (I : Set ℝ) (γ ν : ℝ → ℝ²) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν I ∧ (∀ t ∈ I, ‖ν t‖ = 1) ∧
    ∀ t ∈ I, ⟪derivWithin γ I t, ν t⟫_ℝ = 0

theorem isLegendreCurveOn_def (I : Set ℝ) (γ ν : ℝ → ℝ²) :
    IsLegendreCurveOn I γ ν = (ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν I ∧
      (∀ t ∈ I, ‖ν t‖ = 1) ∧ ∀ t ∈ I, ⟪derivWithin γ I t, ν t⟫_ℝ = 0) := by rfl

@[simp, grind =] theorem isLegendreCurveOn_iff (I : Set ℝ) (γ ν : ℝ → ℝ²) :
    IsLegendreCurveOn I γ ν ↔ ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν I ∧
      (∀ t ∈ I, ‖ν t‖ = 1) ∧ ∀ t ∈ I, ⟪derivWithin γ I t, ν t⟫_ℝ = 0 := Iff.rfl

/-- Smoothness of the base curve `γ` of a Legendre curve `(γ, ν)`. -/
theorem IsLegendreCurveOn.contDiffOn_curve {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) : ContDiffOn ℝ ∞ γ I := h.1

/-- Smoothness of the unit normal field `ν` of a Legendre curve `(γ, ν)`. -/
theorem IsLegendreCurveOn.contDiffOn_normal {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) : ContDiffOn ℝ ∞ ν I := h.2.1

/-- Unit-norm property `‖ν t‖ = 1` of a Legendre curve `(γ, ν)` at `t ∈ I`. -/
theorem IsLegendreCurveOn.norm_normal {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ I) : ‖ν t‖ = 1 := h.2.2.1 t ht

/-- Contact orthogonality `⟪derivWithin γ I t, ν t⟫_ℝ = 0` of a Legendre curve `(γ, ν)` at
`t ∈ I`. -/
theorem IsLegendreCurveOn.inner_derivWithin_normal {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ I) : ⟪derivWithin γ I t, ν t⟫_ℝ = 0 :=
  h.2.2.2 t ht

/-- A smooth plane curve `γ : ℝ → ℝ²` is a frontal on `I` if it admits a smooth unit normal field
`ν` on `I` making `(γ, ν)` a Legendre curve. -/
def IsPlanarFrontalOn (I : Set ℝ) (γ : ℝ → ℝ²) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ∃ ν : ℝ → ℝ², IsLegendreCurveOn I γ ν

theorem isPlanarFrontalOn_def (I : Set ℝ) (γ : ℝ → ℝ²) :
    IsPlanarFrontalOn I γ = (ContDiffOn ℝ ∞ γ I ∧ ∃ ν : ℝ → ℝ², IsLegendreCurveOn I γ ν) := by
  rfl

@[simp, grind =] theorem isPlanarFrontalOn_iff (I : Set ℝ) (γ : ℝ → ℝ²) :
    IsPlanarFrontalOn I γ ↔ ContDiffOn ℝ ∞ γ I ∧ ∃ ν : ℝ → ℝ², IsLegendreCurveOn I γ ν := Iff.rfl

/-- Every Legendre curve `(γ, ν)` projects to a planar frontal `γ`. -/
theorem IsLegendreCurveOn.isPlanarFrontalOn {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) : IsPlanarFrontalOn I γ := ⟨h.contDiffOn_curve, ν, h⟩

/-- Coframe unit vector field $\mu(t) = J(\nu(t))$ associated with a normal field `ν`. -/
noncomputable def legendreMu (ν : ℝ → ℝ²) (t : ℝ) : ℝ² := rot90 (ν t)

theorem legendreMu_def (ν : ℝ → ℝ²) (t : ℝ) : legendreMu ν t = rot90 (ν t) := by rfl

theorem legendreMu_apply (ν : ℝ → ℝ²) (t : ℝ) : legendreMu ν t = rot90 (ν t) := by rfl

@[simp] theorem legendreMu_apply_zero (ν : ℝ → ℝ²) (t : ℝ) :
    legendreMu ν t 0 = -ν t 1 := by simp [legendreMu_def]

@[simp] theorem legendreMu_apply_one (ν : ℝ → ℝ²) (t : ℝ) :
    legendreMu ν t 1 = ν t 0 := by simp [legendreMu_def]

@[simp] theorem norm_legendreMu (ν : ℝ → ℝ²) (t : ℝ) : ‖legendreMu ν t‖ = ‖ν t‖ := by
  rw [legendreMu_def, norm_rot90]

@[simp] theorem inner_legendreMu_self (ν : ℝ → ℝ²) (t : ℝ) :
    ⟪legendreMu ν t, ν t⟫_ℝ = 0 := by rw [legendreMu_def, inner_rot90_self]

@[simp] theorem inner_self_legendreMu (ν : ℝ → ℝ²) (t : ℝ) :
    ⟪ν t, legendreMu ν t⟫_ℝ = 0 := by rw [legendreMu_def, inner_self_rot90]

@[simp] theorem rot90_legendreMu (ν : ℝ → ℝ²) (t : ℝ) : rot90 (legendreMu ν t) = -ν t := by
  rw [legendreMu_def, rot90_rot90]

@[simp] theorem legendreMu_neg (ν : ℝ → ℝ²) (t : ℝ) :
    legendreMu (-ν) t = -legendreMu ν t := by simp [legendreMu_def]

/-- Unit-norm property `‖legendreMu ν t‖ = 1` along a Legendre curve. -/
theorem IsLegendreCurveOn.norm_legendreMu {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ I) : ‖legendreMu ν t‖ = 1 := by
  rw [LegendreCurve.norm_legendreMu, h.norm_normal ht]

/-- First Legendre curvature component $\ell(t) = \langle \dot{\nu}(t), \mu(t) \rangle$. -/
noncomputable def legendreL (I : Set ℝ) (ν : ℝ → ℝ²) (t : ℝ) : ℝ :=
  ⟪derivWithin ν I t, legendreMu ν t⟫_ℝ

theorem legendreL_def (I : Set ℝ) (ν : ℝ → ℝ²) (t : ℝ) :
    legendreL I ν t = ⟪derivWithin ν I t, legendreMu ν t⟫_ℝ := by rfl

/-- Second Legendre curvature component $\beta(t) = \langle \dot{\gamma}(t), \mu(t) \rangle$. -/
noncomputable def legendreBeta (I : Set ℝ) (γ ν : ℝ → ℝ²) (t : ℝ) : ℝ :=
  ⟪derivWithin γ I t, legendreMu ν t⟫_ℝ

theorem legendreBeta_def (I : Set ℝ) (γ ν : ℝ → ℝ²) (t : ℝ) :
    legendreBeta I γ ν t = ⟪derivWithin γ I t, legendreMu ν t⟫_ℝ := by rfl

/-- Smoothness of `legendreMu ν` on `I`. -/
theorem contDiffOn_legendreMu {n : WithTop ℕ∞} {I : Set ℝ} {ν : ℝ → ℝ²}
    (hν : ContDiffOn ℝ n ν I) : ContDiffOn ℝ n (legendreMu ν) I := contDiffOn_rot90_comp hν

/-- Smoothness of `legendreMu ν` along a Legendre curve `(γ, ν)`. -/
theorem IsLegendreCurveOn.contDiffOn_legendreMu {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) : ContDiffOn ℝ ∞ (legendreMu ν) I :=
  LegendreCurve.contDiffOn_legendreMu h.contDiffOn_normal

/-- Smoothness of `legendreL I ν` on a nontrivial convex interval `I`. -/
theorem contDiffOn_legendreL {I : Set ℝ} {ν : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hν : ContDiffOn ℝ ∞ ν I) :
    ContDiffOn ℝ ∞ (legendreL I ν) I :=
  (hν.derivWithin (uniqueDiffOn_of_convex_nontrivial hI hIn) (by simp)).inner ℝ
    (contDiffOn_legendreMu hν)

/-- Smoothness of `legendreL I ν` along a Legendre curve `(γ, ν)`. -/
theorem IsLegendreCurveOn.contDiffOn_legendreL {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : Convex ℝ I) (hIn : I.Nontrivial) :
    ContDiffOn ℝ ∞ (legendreL I ν) I :=
  LegendreCurve.contDiffOn_legendreL hI hIn h.contDiffOn_normal

/-- Smoothness of `legendreBeta I γ ν` on a nontrivial convex interval `I`. -/
theorem contDiffOn_legendreBeta {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (hI : Convex ℝ I) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ ∞ γ I) (hν : ContDiffOn ℝ ∞ ν I) :
    ContDiffOn ℝ ∞ (legendreBeta I γ ν) I :=
  (hγ.derivWithin (uniqueDiffOn_of_convex_nontrivial hI hIn) (by simp)).inner ℝ
    (contDiffOn_legendreMu hν)

/-- Smoothness of `legendreBeta I γ ν` along a Legendre curve `(γ, ν)`. -/
theorem IsLegendreCurveOn.contDiffOn_legendreBeta {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : Convex ℝ I) (hIn : I.Nontrivial) :
    ContDiffOn ℝ ∞ (legendreBeta I γ ν) I :=
  LegendreCurve.contDiffOn_legendreBeta hI hIn h.contDiffOn_curve h.contDiffOn_normal

/-- Within-set Frenet derivative `HasDerivWithinAt ν (legendreL I ν t • legendreMu ν t) I t` along
a Legendre curve. -/
theorem IsLegendreCurveOn.hasDerivWithinAt_normal {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : Convex ℝ I) (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt ν (legendreL I ν t • legendreMu ν t) I t :=
  hasDerivWithinAt_unit_vec (uniqueDiffOn_of_convex_nontrivial hI hIn)
    (h.contDiffOn_normal.differentiableOn (by simp) t ht) h.2.2.1 ht

/-- First Legendre Frenet equation $\dot{\nu}(t) = \ell(t)\,\mu(t)$ on a nontrivial convex
interval `I`. -/
theorem IsLegendreCurveOn.derivWithin_normal {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : Convex ℝ I) (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    derivWithin ν I t = legendreL I ν t • legendreMu ν t :=
  (h.hasDerivWithinAt_normal hI hIn ht).derivWithin
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Within-set Frenet derivative `HasDerivWithinAt (legendreMu ν) (-legendreL I ν t • ν t) I t`
along a Legendre curve. -/
theorem IsLegendreCurveOn.hasDerivWithinAt_legendreMu {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : Convex ℝ I) (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (legendreMu ν) (-legendreL I ν t • ν t) I t :=
  (hasDerivWithinAt_rot90_comp (h.hasDerivWithinAt_normal hI hIn ht)).congr_deriv
    (by rw [rot90_smul, rot90_legendreMu, smul_neg, neg_smul])

/-- Second Legendre Frenet equation $\dot{\mu}(t) = -\ell(t)\,\nu(t)$ on a nontrivial convex
interval `I`. -/
theorem IsLegendreCurveOn.derivWithin_legendreMu {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : Convex ℝ I) (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    derivWithin (legendreMu ν) I t = -legendreL I ν t • ν t :=
  (h.hasDerivWithinAt_legendreMu hI hIn ht).derivWithin
    (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Velocity equation $\dot{\gamma}(t) = \beta(t)\,\mu(t)$ of a Legendre curve `(γ, ν)`. -/
theorem IsLegendreCurveOn.derivWithin_curve {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ I) :
    derivWithin γ I t = legendreBeta I γ ν t • legendreMu ν t := by
  have hexp := eq_inner_smul_add_rot90_of_norm_eq_one (h.norm_normal ht) (derivWithin γ I t)
  rwa [h.inner_derivWithin_normal ht, zero_smul, zero_add, ← legendreMu_def,
    ← legendreBeta_def] at hexp

/-- Within-set velocity derivative `HasDerivWithinAt γ (legendreBeta I γ ν t • legendreMu ν t) I t`
along a Legendre curve. -/
theorem IsLegendreCurveOn.hasDerivWithinAt_curve {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γ (legendreBeta I γ ν t • legendreMu ν t) I t :=
  h.derivWithin_curve ht ▸ (h.contDiffOn_curve.differentiableOn (by simp) t ht).hasDerivWithinAt

/-- Derivative of a rotated moving-frame vector `planarRot (θ u) (ν u)` along a Legendre curve on a
nontrivial convex interval `I`. -/
theorem IsLegendreCurveOn.derivWithin_planarRot {I : Set ℝ} {γ ν : ℝ → ℝ²} {θ : ℝ → ℝ}
    (h : IsLegendreCurveOn I γ ν) (hI : Convex ℝ I) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) (hθ : DifferentiableWithinAt ℝ θ I t) :
    derivWithin (fun u ↦ planarRot (θ u) (ν u)) I t =
      (derivWithin θ I t + legendreL I ν t) • rot90 (planarRot (θ t) (ν t)) :=
  (hasDerivWithinAt_planarRot_of_angVel (h.hasDerivWithinAt_normal hI hIn ht)
    hθ.hasDerivWithinAt).derivWithin (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)

/-- Along a Legendre curve `(γ, ν)`, the speed `‖derivWithin γ I t‖` equals
`|legendreBeta I γ ν t|`. -/
theorem IsLegendreCurveOn.abs_legendreBeta_eq_norm_derivWithin {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ I) :
    |legendreBeta I γ ν t| = ‖derivWithin γ I t‖ := by
  rw [h.derivWithin_curve ht, norm_smul, Real.norm_eq_abs, h.norm_legendreMu ht, mul_one]

/-- Singular-point characterization for a Legendre curve: `derivWithin γ I t = 0` if and only if
`legendreBeta I γ ν t = 0`. -/
theorem IsLegendreCurveOn.derivWithin_eq_zero_iff_legendreBeta_eq_zero {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ I) :
    derivWithin γ I t = 0 ↔ legendreBeta I γ ν t = 0 := by
  rw [← norm_eq_zero, ← h.abs_legendreBeta_eq_norm_derivWithin ht, abs_eq_zero]

/-- A parameter `t` is an inflection point of a Legendre curve `(γ, ν)` on `I` when its first
Legendre curvature component `legendreL I ν t` vanishes. -/
def IsLegendreInflectionAt (I : Set ℝ) (ν : ℝ → ℝ²) (t : ℝ) : Prop := legendreL I ν t = 0

theorem isLegendreInflectionAt_def (I : Set ℝ) (ν : ℝ → ℝ²) (t : ℝ) :
    IsLegendreInflectionAt I ν t = (legendreL I ν t = 0) := by rfl

@[simp, grind =] theorem isLegendreInflectionAt_iff (I : Set ℝ) (ν : ℝ → ℝ²) (t : ℝ) :
    IsLegendreInflectionAt I ν t ↔ legendreL I ν t = 0 := Iff.rfl

@[simp] theorem legendreBeta_neg_right (I : Set ℝ) (γ ν : ℝ → ℝ²) (t : ℝ) :
    legendreBeta I γ (-ν) t = -legendreBeta I γ ν t := by simp [legendreBeta_def]

/-- Invariance of `legendreL` under reversing the sign of the normal vector field `ν`. -/
theorem legendreL_neg (I : Set ℝ) (ν : ℝ → ℝ²) {t : ℝ} (hI : UniqueDiffWithinAt ℝ I t) :
    legendreL I (-ν) t = legendreL I ν t := by
  have hd : derivWithin (-ν) I t = -derivWithin ν I t := by
    by_cases hν : DifferentiableWithinAt ℝ ν I t
    · exact hν.hasDerivWithinAt.neg.derivWithin hI
    · have hnν : ¬ DifferentiableWithinAt ℝ (-ν) I t := fun h ↦ hν (by simpa using h.neg)
      rw [derivWithin_zero_of_not_differentiableWithinAt hν,
        derivWithin_zero_of_not_differentiableWithinAt hnν, neg_zero]
  rw [legendreL_def, legendreL_def, hd, legendreMu_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Reversing the normal field `ν ↦ -ν` preserves `IsLegendreCurveOn` and transforms the Legendre
curvature from `(ℓ, β)` to `(ℓ, -β)`. -/
theorem IsLegendreCurveOn.neg_normal {I : Set ℝ} {γ ν : ℝ → ℝ²} (h : IsLegendreCurveOn I γ ν) :
    IsLegendreCurveOn I γ (-ν) ∧
      (Convex ℝ I → I.Nontrivial → ∀ t ∈ I, legendreL I (-ν) t = legendreL I ν t) ∧
      ∀ t ∈ I, legendreBeta I γ (-ν) t = -legendreBeta I γ ν t :=
  ⟨⟨h.contDiffOn_curve, h.contDiffOn_normal.neg, fun t ht ↦ by simp [h.norm_normal ht],
    fun t ht ↦ by simp [Pi.neg_apply, h.inner_derivWithin_normal ht]⟩, fun hI hIn t ht ↦
      legendreL_neg I ν (uniqueDiffOn_of_convex_nontrivial hI hIn t ht),
    fun t _ ↦ legendreBeta_neg_right I γ ν t⟩

/-! ### 5. Open-neighborhood `deriv` bridges -/

/-- On `interior I`, `legendreL I ν t` agrees with `⟪deriv ν t, legendreMu ν t⟫_ℝ`. -/
theorem legendreL_eq_inner_deriv {I : Set ℝ} (ν : ℝ → ℝ²) {t : ℝ} (ht : t ∈ interior I) :
    legendreL I ν t = ⟪deriv ν t, legendreMu ν t⟫_ℝ := by
  rw [legendreL_def, derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]

/-- On an open set `I`, `legendreL I ν t` agrees with `⟪deriv ν t, legendreMu ν t⟫_ℝ`. -/
theorem legendreL_eq_inner_deriv_of_isOpen {I : Set ℝ} (hI : IsOpen I) (ν : ℝ → ℝ²)
    {t : ℝ} (ht : t ∈ I) : legendreL I ν t = ⟪deriv ν t, legendreMu ν t⟫_ℝ :=
  legendreL_eq_inner_deriv ν (hI.interior_eq.symm ▸ ht)

/-- On `interior I`, `legendreBeta I γ ν t` agrees with `⟪deriv γ t, legendreMu ν t⟫_ℝ`. -/
theorem legendreBeta_eq_inner_deriv {I : Set ℝ} (γ ν : ℝ → ℝ²) {t : ℝ} (ht : t ∈ interior I) :
    legendreBeta I γ ν t = ⟪deriv γ t, legendreMu ν t⟫_ℝ := by
  rw [legendreBeta_def, derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]

/-- On an open set `I`, `legendreBeta I γ ν t` agrees with `⟪deriv γ t, legendreMu ν t⟫_ℝ`. -/
theorem legendreBeta_eq_inner_deriv_of_isOpen {I : Set ℝ} (hI : IsOpen I) (γ ν : ℝ → ℝ²)
    {t : ℝ} (ht : t ∈ I) : legendreBeta I γ ν t = ⟪deriv γ t, legendreMu ν t⟫_ℝ :=
  legendreBeta_eq_inner_deriv γ ν (hI.interior_eq.symm ▸ ht)

/-- Pointwise first Frenet equation `deriv ν t = legendreL I ν t • legendreMu ν t` at any interior
point `t ∈ interior I` of a Legendre curve. -/
theorem IsLegendreCurveOn.deriv_normal_of_mem_interior {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ interior I) :
    deriv ν t = legendreL I ν t • legendreMu ν t := by
  have hnhds : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hdiff : DifferentiableAt ℝ ν t :=
    (h.contDiffOn_normal.contDiffAt hnhds).differentiableAt (by simp)
  have hconst : HasDerivAt (fun s ↦ ‖ν s‖ ^ 2) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun s hs ↦ by simp [h.norm_normal hs])
  have horth : ⟪deriv ν t, ν t⟫_ℝ = 0 := by
    rw [real_inner_comm]; linarith [hdiff.hasDerivAt.norm_sq.unique hconst]
  have hexp := eq_inner_smul_add_rot90_of_norm_eq_one (h.norm_normal (interior_subset ht))
    (deriv ν t)
  rw [horth, zero_smul, zero_add, ← legendreMu_def] at hexp
  rwa [legendreL_eq_inner_deriv ν ht]

/-- Pointwise first Frenet equation `deriv ν t = legendreL I ν t • legendreMu ν t` on an open
interval `I`. -/
theorem IsLegendreCurveOn.deriv_normal_of_isOpen {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    deriv ν t = legendreL I ν t • legendreMu ν t :=
  h.deriv_normal_of_mem_interior (hI.interior_eq.symm ▸ ht)

/-- Pointwise second Frenet equation `deriv (legendreMu ν) t = -legendreL I ν t • ν t` at any
interior point `t ∈ interior I` of a Legendre curve. -/
theorem IsLegendreCurveOn.deriv_legendreMu_of_mem_interior {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ interior I) :
    deriv (legendreMu ν) t = -legendreL I ν t • ν t := by
  calc
    deriv (legendreMu ν) t = rot90 (deriv ν t) := deriv_rot90_comp ν t
    _ = -legendreL I ν t • ν t := by
      rw [h.deriv_normal_of_mem_interior ht, rot90_smul, rot90_legendreMu, smul_neg, neg_smul]

/-- Pointwise second Frenet equation `deriv (legendreMu ν) t = -legendreL I ν t • ν t` on an open
interval `I`. -/
theorem IsLegendreCurveOn.deriv_legendreMu_of_isOpen {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    deriv (legendreMu ν) t = -legendreL I ν t • ν t :=
  h.deriv_legendreMu_of_mem_interior (hI.interior_eq.symm ▸ ht)

/-- Pointwise velocity equation `deriv γ t = legendreBeta I γ ν t • legendreMu ν t` at any interior
point `t ∈ interior I` of a Legendre curve. -/
theorem IsLegendreCurveOn.deriv_curve_of_mem_interior {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) {t : ℝ} (ht : t ∈ interior I) :
    deriv γ t = legendreBeta I γ ν t • legendreMu ν t := by
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]
  exact h.derivWithin_curve (interior_subset ht)

/-- Pointwise velocity equation `deriv γ t = legendreBeta I γ ν t • legendreMu ν t` on an open
interval `I`. -/
theorem IsLegendreCurveOn.deriv_curve_of_isOpen {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    deriv γ t = legendreBeta I γ ν t • legendreMu ν t :=
  h.deriv_curve_of_mem_interior (hI.interior_eq.symm ▸ ht)

/-! ### 6. Curvature comparison between regular plane curves and Legendre curves -/

/-- Pairing a regular plane curve `γ` with its unit normal `regularNormal I γ` on a nontrivial
convex interval `I` yields a smooth Legendre curve. -/
theorem IsRegularPlaneCurveOn.isLegendreCurveOn_regularNormal {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial) :
    IsLegendreCurveOn I γ (regularNormal I γ) := by
  refine ⟨hγ.contDiffOn, hγ.contDiffOn_regularNormal hI hIn,
    fun t ht ↦ hγ.norm_regularNormal ht, fun t _ ↦ ?_⟩
  rw [(norm_derivWithin_smul_regularTangent I γ t).symm, real_inner_smul_left,
    inner_regularTangent_regularNormal, mul_zero]

/-- Every regular plane curve on a nontrivial convex interval `I` is a planar frontal. -/
theorem IsRegularPlaneCurveOn.isPlanarFrontalOn {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial) :
    IsPlanarFrontalOn I γ :=
  (hγ.isLegendreCurveOn_regularNormal hI hIn).isPlanarFrontalOn

/-- The first Legendre curvature component of `(γ, regularNormal I γ)` equals
`‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t`. -/
theorem IsRegularPlaneCurveOn.legendreL_regularNormal {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) (hI : Convex ℝ I) (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    legendreL I (regularNormal I γ) t = ‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t := by
  rw [legendreL_def, hγ.derivWithin_regularNormal hI hIn ht, legendreMu_def, rot90_regularNormal,
    real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, hγ.norm_regularTangent ht]
  ring

/-- The second Legendre curvature component of `(γ, regularNormal I γ)` equals
`-‖derivWithin γ I t‖`. -/
theorem IsRegularPlaneCurveOn.legendreBeta_regularNormal {I : Set ℝ} {γ : ℝ → ℝ²}
    (hγ : IsRegularPlaneCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I γ (regularNormal I γ) t = -‖derivWithin γ I t‖ := by
  have hv := (norm_derivWithin_smul_regularTangent I γ t).symm
  conv_lhs => rw [legendreBeta_def, hv]
  rw [legendreMu_def, rot90_regularNormal, real_inner_smul_left, inner_neg_right,
    real_inner_self_eq_norm_sq, hγ.norm_regularTangent ht]
  ring

/-- At any regular point of `γ`, the Legendre curvature component `legendreBeta I γ ν t` is
nonzero. -/
theorem IsLegendreCurveOn.legendreBeta_ne_zero_of_isRegularPlaneCurveOn {I : Set ℝ} {γ ν : ℝ → ℝ²}
    (h : IsLegendreCurveOn I γ ν) (hγ : IsRegularPlaneCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    legendreBeta I γ ν t ≠ 0 :=
  mt (h.derivWithin_eq_zero_iff_legendreBeta_eq_zero ht).mpr (hγ.derivWithin_ne_zero ht)

/-- When the base curve `γ` of a Legendre curve `(γ, ν)` is regular on `I`, the coframe vector
`legendreMu ν t` equals `Real.sign (legendreBeta I γ ν t) • regularTangent I γ t`. -/
theorem IsLegendreCurveOn.legendreMu_eq_sign_legendreBeta_smul_regularTangent {I : Set ℝ}
    {γ ν : ℝ → ℝ²} (h : IsLegendreCurveOn I γ ν) (hγ : IsRegularPlaneCurveOn I γ)
    {t : ℝ} (ht : t ∈ I) :
    legendreMu ν t = Real.sign (legendreBeta I γ ν t) • regularTangent I γ t := by
  set β := legendreBeta I γ ν t
  have hβ_ne : β ≠ 0 := h.legendreBeta_ne_zero_of_isRegularPlaneCurveOn hγ ht
  rw [regularTangent_def, ← h.abs_legendreBeta_eq_norm_derivWithin ht, h.derivWithin_curve ht,
    smul_smul, smul_smul]
  have hscalar : Real.sign β * |β|⁻¹ * β = 1 := by
    rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; field_simp [hneg.ne]
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; field_simp [hpos.ne']
  rw [hscalar, one_smul]

/-- When the base curve `γ` of a Legendre curve `(γ, ν)` is regular on `I`, the unit normal `ν t`
equals `-(Real.sign (legendreBeta I γ ν t)) • regularNormal I γ t`. -/
theorem IsLegendreCurveOn.normal_eq_neg_sign_legendreBeta_smul_regularNormal {I : Set ℝ}
    {γ ν : ℝ → ℝ²} (h : IsLegendreCurveOn I γ ν) (hγ : IsRegularPlaneCurveOn I γ)
    {t : ℝ} (ht : t ∈ I) :
    ν t = -(Real.sign (legendreBeta I γ ν t)) • regularNormal I γ t := by
  have hmu := congrArg rot90 (h.legendreMu_eq_sign_legendreBeta_smul_regularTangent hγ ht)
  rw [rot90_legendreMu, rot90_smul, ← regularNormal_def] at hmu
  simpa only [neg_neg, neg_smul] using congrArg Neg.neg hmu

/-- **Curvature identity for regular Legendre curves**: if `(γ, ν)` is a Legendre curve on a
nontrivial convex interval `I` whose base curve `γ` is regular on `I`, then at every `t ∈ I`,
`|legendreBeta I γ ν t| = ‖derivWithin γ I t‖`, `legendreBeta I γ ν t ≠ 0`,
`legendreMu ν t = Real.sign (legendreBeta I γ ν t) • regularTangent I γ t`,
`ν t = -(Real.sign (legendreBeta I γ ν t)) • regularNormal I γ t`, and
`legendreL I ν t = planarSignedCurvatureOn I γ t * |legendreBeta I γ ν t|`. -/
theorem IsLegendreCurveOn.legendreL_eq_planarSignedCurvatureOn_mul_abs_beta
    {I : Set ℝ} {γ ν : ℝ → ℝ²} (h : IsLegendreCurveOn I γ ν) (hγ : IsRegularPlaneCurveOn I γ)
    (hI : Convex ℝ I) (hIn : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    |legendreBeta I γ ν t| = ‖derivWithin γ I t‖ ∧
      legendreBeta I γ ν t ≠ 0 ∧
      legendreMu ν t = Real.sign (legendreBeta I γ ν t) • regularTangent I γ t ∧
      ν t = -(Real.sign (legendreBeta I γ ν t)) • regularNormal I γ t ∧
      legendreL I ν t = planarSignedCurvatureOn I γ t * |legendreBeta I γ ν t| := by
  set β := legendreBeta I γ ν t
  have habs : |β| = ‖derivWithin γ I t‖ := h.abs_legendreBeta_eq_norm_derivWithin ht
  have hβ_ne : β ≠ 0 := h.legendreBeta_ne_zero_of_isRegularPlaneCurveOn hγ ht
  have hmu := h.legendreMu_eq_sign_legendreBeta_smul_regularTangent hγ ht
  have hnu := h.normal_eq_neg_sign_legendreBeta_smul_regularNormal hγ ht
  refine ⟨habs, hβ_ne, hmu, hnu, ?_⟩
  have hβ_cont : ContinuousWithinAt (legendreBeta I γ ν) I t :=
    (h.contDiffOn_legendreBeta hI hIn).continuousOn t ht
  have hsign_ev : ∀ᶠ s in 𝓝[I] t, Real.sign (legendreBeta I γ ν s) = Real.sign β := by
    rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
    · filter_upwards [hβ_cont.eventually (gt_mem_nhds hneg)] with s hs
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · filter_upwards [hβ_cont.eventually (lt_mem_nhds hpos)] with s hs
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  have hnu_ev : ν =ᶠ[𝓝[I] t] fun s ↦ -(Real.sign β) • regularNormal I γ s := by
    filter_upwards [self_mem_nhdsWithin, hsign_ev] with s hsI hssign
    rw [h.normal_eq_neg_sign_legendreBeta_smul_regularNormal hγ hsI, hssign]
  have hd_eq : derivWithin ν I t =
      derivWithin (fun s ↦ -(Real.sign β) • regularNormal I γ s) I t := hnu_ev.derivWithin_eq hnu
  have hd_rhs : derivWithin (fun s ↦ -(Real.sign β) • regularNormal I γ s) I t =
      -(Real.sign β) • -(‖derivWithin γ I t‖ * planarSignedCurvatureOn I γ t) •
        regularTangent I γ t :=
    ((hγ.hasDerivWithinAt_regularNormal hI hIn ht).const_smul (-(Real.sign β))).derivWithin
      (uniqueDiffOn_of_convex_nontrivial hI hIn t ht)
  rw [legendreL_def, hd_eq, hd_rhs, hmu]
  simp only [smul_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hγ.norm_regularTangent ht]
  have hsign_sq : Real.sign β * Real.sign β = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero β hβ_ne with hs | hs <;> simp [hs]
  rw [← habs]
  linear_combination (planarSignedCurvatureOn I γ t * |β|) * hsign_sq

/-! ### 7. Concrete benchmark witnesses: unit circle and circle involute -/

/-- Standard counterclockwise parametrization $t \mapsto (\cos t, \sin t)$ of the unit circle in
`ℝ²`. -/
noncomputable def unitCircle (t : ℝ) : ℝ² := WithLp.toLp 2 ![Real.cos t, Real.sin t]

theorem unitCircle_def (t : ℝ) : unitCircle t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by rfl

@[simp] theorem unitCircle_apply_zero (t : ℝ) : unitCircle t 0 = Real.cos t := by rfl

@[simp] theorem unitCircle_apply_one (t : ℝ) : unitCircle t 1 = Real.sin t := by rfl

@[simp] theorem norm_unitCircle (t : ℝ) : ‖unitCircle t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_eq_coords]; simp [Real.cos_sq_add_sin_sq]

private lemma contDiff_unitCircle : ContDiff ℝ ∞ unitCircle := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

private lemma hasDerivAt_unitCircle (t : ℝ) :
    HasDerivAt unitCircle (rot90 (unitCircle t)) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · ext i; fin_cases i <;> simp [unitCircle_def]
  · ext i; fin_cases i <;> simp [unitCircle_def]

/-- The unit circle `unitCircle` is a smooth unit-speed regular plane curve on `univ` with
constant signed curvature `1`. -/
theorem isRegularPlaneCurveOn_unitCircle :
    IsRegularPlaneCurveOn univ unitCircle ∧
      (∀ t : ℝ, ‖derivWithin unitCircle univ t‖ = 1) ∧
      ∀ t : ℝ, planarSignedCurvatureOn univ unitCircle t = 1 := by
  have hd : ∀ t : ℝ, deriv unitCircle t = rot90 (unitCircle t) :=
    fun t ↦ (hasDerivAt_unitCircle t).deriv
  have hdd : ∀ t : ℝ, deriv (deriv unitCircle) t = -unitCircle t := fun t ↦ by
    rw [funext hd, deriv_rot90_comp, hd, rot90_rot90]
  have hnorm_d : ∀ t : ℝ, ‖derivWithin unitCircle univ t‖ = 1 := fun t ↦ by
    rw [derivWithin_univ, hd, norm_rot90, norm_unitCircle]
  refine ⟨⟨contDiff_unitCircle.contDiffOn,
    fun t _ ↦ norm_ne_zero_iff.mp (by rw [hnorm_d]; norm_num)⟩, hnorm_d, fun t ↦ ?_⟩
  rw [planarSignedCurvatureOn_of_unitSpeed (hnorm_d t), derivWithin_univ, derivWithin_univ, hd,
    hdd, planarCross_neg_right, planarCross_rot90_self, norm_unitCircle]
  ring

/-- Paired with its outward radial normal `unitCircle`, the unit circle is a smooth Legendre curve
on `univ` with constant Legendre curvature `(1, 1)` and no inflection points. -/
theorem isLegendreCurveOn_unitCircle :
    IsLegendreCurveOn univ unitCircle unitCircle ∧
      (∀ t : ℝ, legendreL univ unitCircle t = 1) ∧
      (∀ t : ℝ, legendreBeta univ unitCircle unitCircle t = 1) ∧
      ∀ t : ℝ, ¬ IsLegendreInflectionAt univ unitCircle t := by
  have hd : ∀ t : ℝ, derivWithin unitCircle univ t = rot90 (unitCircle t) := fun t ↦ by
    rw [derivWithin_univ, (hasDerivAt_unitCircle t).deriv]
  have hL : ∀ t : ℝ, legendreL univ unitCircle t = 1 := fun t ↦ by
    rw [legendreL_def, hd, legendreMu_def, inner_rot90_rot90, real_inner_self_eq_norm_sq,
      norm_unitCircle, one_pow]
  refine ⟨⟨contDiff_unitCircle.contDiffOn, contDiff_unitCircle.contDiffOn,
    fun t _ ↦ norm_unitCircle t, fun t _ ↦ by rw [hd, inner_rot90_self]⟩, hL,
    fun t ↦ ?_, fun t ↦ by simp [hL t]⟩
  rw [legendreBeta_def, hd, legendreMu_def, inner_rot90_rot90, real_inner_self_eq_norm_sq,
    norm_unitCircle, one_pow]

/-- The classical involute $t \mapsto (\cos t + t \sin t, \sin t - t \cos t)$ of the unit circle,
which has a $3/2$-cusp singularity at $t = 0$. -/
noncomputable def circleInvolute (t : ℝ) : ℝ² := unitCircle t - t • rot90 (unitCircle t)

theorem circleInvolute_def (t : ℝ) :
    circleInvolute t = unitCircle t - t • rot90 (unitCircle t) := by rfl

/-- `circleInvolute` is **not** a regular plane curve on `univ` (its velocity vanishes at `0`), yet
`(circleInvolute, fun t ↦ rot90 (unitCircle t))` is a smooth Legendre curve (hence a planar frontal)
with Legendre curvature `(1, -t)`. -/
theorem isLegendreCurveOn_circleInvolute_and_not_regular :
    ¬ IsRegularPlaneCurveOn univ circleInvolute ∧
      IsLegendreCurveOn univ circleInvolute (fun t ↦ rot90 (unitCircle t)) ∧
      IsPlanarFrontalOn univ circleInvolute ∧
      (∀ t : ℝ, legendreL univ (fun s ↦ rot90 (unitCircle s)) t = 1) ∧
      ∀ t : ℝ, legendreBeta univ circleInvolute (fun s ↦ rot90 (unitCircle s)) t = -t := by
  let ν : ℝ → ℝ² := fun t ↦ rot90 (unitCircle t)
  have hν_smooth : ContDiffOn ℝ ∞ ν univ := contDiffOn_rot90_comp contDiff_unitCircle.contDiffOn
  have hinv_smooth : ContDiffOn ℝ ∞ circleInvolute univ :=
    contDiff_unitCircle.contDiffOn.sub (contDiffOn_id.smul hν_smooth)
  have hd_ν : ∀ t : ℝ, HasDerivAt ν (-unitCircle t) t := fun t ↦ by
    simpa [ν, rot90_rot90] using hasDerivAt_rot90_comp (hasDerivAt_unitCircle t)
  have hd_inv : ∀ t : ℝ, derivWithin circleInvolute univ t = t • unitCircle t := fun t ↦ by
    rw [derivWithin_univ]
    refine ((hasDerivAt_unitCircle t).sub ((hasDerivAt_id t).smul (hd_ν t))).deriv.trans ?_
    simp [ν, one_smul, smul_neg]
  have hnot_reg : ¬ IsRegularPlaneCurveOn univ circleInvolute := fun hreg ↦
    hreg.derivWithin_ne_zero (mem_univ (0 : ℝ)) (by simp [hd_inv 0])
  have hleg : IsLegendreCurveOn univ circleInvolute ν :=
    ⟨hinv_smooth, hν_smooth, fun t _ ↦ by simp [ν, norm_rot90],
      fun t _ ↦ by rw [hd_inv t, real_inner_smul_left, inner_self_rot90, mul_zero]⟩
  refine ⟨hnot_reg, hleg, hleg.isPlanarFrontalOn, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [legendreL_def, derivWithin_univ, (hd_ν t).deriv, legendreMu_def]
    simp only [rot90_rot90, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, norm_unitCircle, one_pow]
  · rw [legendreBeta_def, hd_inv t, legendreMu_def]
    simp only [rot90_rot90, real_inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_unitCircle]
    ring

end LegendreCurve
