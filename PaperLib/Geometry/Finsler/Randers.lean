module

public import PaperLib.Geometry.Finsler.Duality
public import PaperLib.Geometry.Finsler.SCurvature

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Randers Metrics, Volume Density, Christoffel Connection, and One-Form Calculus

Foundational Randers geometry on `EuclideanSpace ℝ (Fin n)`: the Randers norm and metric
(`randersNorm`, `randersMetric`), strong convexity and smooth regularity, the Busemann--Hausdorff
volume density `σ_BH = (1 - ‖b‖²_α)^((n+1)/2) √det(A)` (`busemannHausdorffSigma_randersNorm`),
the Riemannian Christoffel connection (`riemannianChristoffel`, `contDiffOn_riemannianChristoffel`,
`sprayCoeff_riemannianMetric`, `metricCompat_riemannianChristoffel`), and covariant derivatives of
`1`-forms (`covDerivOneForm`, `IsClosedOneFormOn`, `randersR`, `randersS`, `randersSSharp`,
`randersSVec`, `randersE`, `randersCovDeriv2`).

## Main declarations

- **Randers norm, metric & volume**: `randersNorm`, `randersMetric`, `randersNorm_eq_alphaBetaNorm`,
  `isMinkowskiNorm_randersNorm`, `isSmoothFinslerMetricOn_randersMetric`,
  `alphaBetaBHVolumeFactor_randers`, `busemannHausdorffSigma_randersNorm`.
- **Riemannian Christoffel & 1-form calculus**: `riemannianChristoffel`,
  `riemannianChristoffel_symm`, `contDiffOn_riemannianChristoffel`,
  `sprayCoeff_riemannianMetric`, `nonlinearConn_riemannianMetric`,
  `berwaldConn_riemannianMetric`, `metricCompat_riemannianChristoffel`, `covDerivOneForm`,
  `IsClosedOneFormOn`, `randersR`, `randersS`, `randersSSharp`, `randersSVec`, `randersE`,
  `randersCovDeriv2`, `isClosedOneFormOn_iff_randersS_eq_zero`,
  `dotProduct_mulVec_randersSSharp`, `inner_randersSVec_eq_inner_randersSSharp`.
- **Witnesses**: `randersNorm_const_witness`, `busemannHausdorffSigma_randersNorm_witness`,
  `isClosedOneFormOn_const_witness`.

## References

* Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari, *The Funk-Finsler Structure in the
  Constant Curvature Spaces*, arXiv:2502.16149 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator Interval

namespace FinslerGeometry

/-! ### 1. Randers Norm, Metric, Strong Convexity, and Smoothness -/

section RandersDefs

variable {n : ℕ}

section NormExplicit
variable (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n))

/-- The Randers norm `riemannianNorm A y + ⟪b, y⟫` associated to `A` and covector `b`. -/
@[expose] noncomputable def randersNorm : ℝ := riemannianNorm A y + ⟪b, y⟫

/-- Definitional formula for `FinslerGeometry.randersNorm`. -/
theorem randersNorm_def : randersNorm A b = fun y ↦ riemannianNorm A y + ⟪b, y⟫ := rfl

/-- Evaluation formula for `FinslerGeometry.randersNorm`. -/
@[simp, grind =] theorem randersNorm_apply :
    randersNorm A b y = riemannianNorm A y + ⟪b, y⟫ := rfl

/-- Vanishing at zero: `randersNorm A b 0 = 0`. -/
theorem randersNorm_zero : randersNorm A b 0 = 0 := by simp

/-- Positive `1`-homogeneity of `randersNorm A b` for nonnegative scalars `t ≥ 0`. -/
theorem randersNorm_smul_nonneg {t : ℝ} (ht : 0 ≤ t) :
    randersNorm A b (t • y) = t * randersNorm A b y := by
  rw [randersNorm_apply, riemannianNorm_smul_nonneg A y ht, real_inner_smul_right,
    randersNorm_apply]; ring

end NormExplicit

/-- Identification of `randersNorm A b` with `alphaBetaNorm A b (fun s ↦ 1 + s)` when `A.PosDef`. -/
theorem randersNorm_eq_alphaBetaNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    randersNorm A b = alphaBetaNorm A b (fun s ↦ 1 + s) := by
  ext y; by_cases hy : y = 0
  · subst hy; simp
  · have hα : riemannianNorm A y ≠ 0 := (riemannianNorm_pos hA hy).ne'
    rw [randersNorm_apply, alphaBetaNorm_apply, ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]
    field_simp [hα]

/-- Strong convexity of `randersNorm A b`: when `A.PosDef` and `covectorNormSq A b < 1`,
`randersNorm A b` is a Minkowski norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem isMinkowskiNorm_randersNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : EuclideanSpace ℝ (Fin n)} (hb : covectorNormSq A b < 1) :
    IsMinkowskiNorm (randersNorm A b) := by
  rw [randersNorm_eq_alphaBetaNorm hA b]
  exact isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA b
    (isRegularGenAlphaBetaProfile_randers (covectorNormSq_nonneg hA b) hb)

section MetricExplicit
variable (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x y : EuclideanSpace ℝ (Fin n))

/-- The Randers metric family `(x, y) ↦ randersNorm (A x) (b x) y`. -/
@[expose] noncomputable def randersMetric : ℝ := randersNorm (A x) (b x) y

/-- Definitional formula for `FinslerGeometry.randersMetric`. -/
theorem randersMetric_def : randersMetric A b = fun x y ↦ randersNorm (A x) (b x) y := rfl

/-- Evaluation formula for `FinslerGeometry.randersMetric`. -/
@[simp, grind =] theorem randersMetric_apply :
    randersMetric A b x y = randersNorm (A x) (b x) y := rfl

end MetricExplicit

/-- Smoothness and Minkowski regularity of `randersMetric A b` on `U`. -/
theorem isSmoothFinslerMetricOn_randersMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) :
    IsSmoothFinslerMetricOn (randersMetric A b) U := by
  refine ⟨?_, fun x hx ↦ isMinkowskiNorm_randersNorm (hA_pd x hx) (hb_lt x hx)⟩
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
  have hα := (isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd).1
  have hβ : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪b p.1, p.2⟫) S :=
    (hb_cd.comp (contDiffOn_fst (s := S)) fun _ hp ↦ hp.1).inner ℝ contDiffOn_snd
  exact hα.add hβ

end RandersDefs

/-! ### 2. Randers Busemann--Hausdorff Volume Formula -/

section RandersVolume

/-- Exact Randers Busemann--Hausdorff scaling factor for `n ≥ 2` and `0 ≤ b < 1`:
`alphaBetaBHVolumeFactor n b (fun s ↦ 1 + s) = (1 - b ^ 2) ^ (((n : ℝ) + 1) / 2)`. -/
theorem alphaBetaBHVolumeFactor_randers {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b < 1) :
    alphaBetaBHVolumeFactor n b (fun s ↦ 1 + s) = (1 - b ^ 2) ^ (((n : ℝ) + 1) / 2) := by
  have h1b2 : 0 < 1 - b ^ 2 := by nlinarith
  set s := Real.sqrt (1 - b ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr h1b2
  have hs2 : s ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b2.le
  let D : ℝ → ℝ := fun u ↦ 1 - b * Real.cos u
  let c : ℝ → ℝ := fun u ↦ (Real.cos u - b) / D u
  let f : ℝ → ℝ := fun u ↦ Real.arccos (c u)
  let f' : ℝ → ℝ := fun u ↦ s / D u
  let g : ℝ → ℝ := fun t ↦ Real.sin t ^ (n - 2) / (1 + b * Real.cos t) ^ n
  have hD_pos : ∀ u : ℝ, 0 < D u := fun u ↦ by
    have := Real.cos_le_one u; have := Real.neg_one_le_cos u; nlinarith
  have hc_sub_sq : ∀ u : ℝ, 1 - c u ^ 2 = (s * Real.sin u / D u) ^ 2 := fun u ↦ by
    have hDne : D u ≠ 0 := (hD_pos u).ne'
    have hsin2 : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    dsimp only [c]; rw [div_pow, div_pow, mul_pow, hs2, hsin2, one_sub_div (pow_ne_zero 2 hDne)]
    congr 1; dsimp only [D]; ring
  have hsin_f : ∀ u ∈ Set.Icc (0 : ℝ) Real.pi,
      Real.sin (f u) = s * Real.sin u / D u := fun u hu ↦ by
    rw [show f u = Real.arccos (c u) from rfl, Real.sin_arccos, hc_sub_sq]
    exact Real.sqrt_sq (div_nonneg (mul_nonneg hs.le
      (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)) (hD_pos u).le)
  have hcos_f : ∀ u : ℝ, Real.cos (f u) = c u := fun u ↦ by
    refine Real.cos_arccos ?_ ?_
    · dsimp only [c, D]; rw [le_div_iff₀ (hD_pos u)]; have := Real.neg_one_le_cos u; nlinarith
    · dsimp only [c, D]; rw [div_le_iff₀ (hD_pos u)]; have := Real.cos_le_one u; nlinarith
  have hc_bnd : ∀ u ∈ Set.Ioo (0 : ℝ) Real.pi, c u ≠ -1 ∧ c u ≠ 1 := fun u hu ↦ by
    have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hlt : 0 < 1 - c u ^ 2 := by
      rw [hc_sub_sq]; exact sq_pos_of_pos (div_pos (mul_pos hs hsp) (hD_pos u))
    exact ⟨fun h ↦ by rw [h] at hlt; norm_num at hlt,
      fun h ↦ by rw [h] at hlt; norm_num at hlt⟩
  have hf_cont : ContinuousOn f [[(0 : ℝ), Real.pi]] :=
    Real.continuous_arccos.continuousOn.comp
      (((Real.continuous_cos.sub continuous_const).div
        (continuous_const.sub (continuous_const.mul Real.continuous_cos))
        fun u ↦ (hD_pos u).ne').continuousOn) (mapsTo_univ _ _)
  have hf_deriv : ∀ u ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi),
      HasDerivAt f (f' u) u := fun u hu ↦ by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hu
    have hDne := (hD_pos u).ne'; have hsp := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hcd : HasDerivAt c (-s ^ 2 * Real.sin u / D u ^ 2) u := by
      have hnum : HasDerivAt (fun t ↦ Real.cos t - b) (-Real.sin u) u :=
        (Real.hasDerivAt_cos u).sub_const b
      have hden : HasDerivAt D (b * Real.sin u) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((Real.hasDerivAt_cos u).const_mul b)
      convert hnum.div hden hDne using 1; dsimp only [D]; rw [hs2]; ring
    have hac := (Real.hasDerivAt_arccos (hc_bnd u hu).1 (hc_bnd u hu).2).comp u hcd
    refine hac.congr_deriv ?_
    have hrt : Real.sqrt (1 - c u ^ 2) = s * Real.sin u / D u := by
      rw [hc_sub_sq]; exact Real.sqrt_sq (div_nonneg (mul_nonneg hs.le hsp.le) (hD_pos u).le)
    rw [hrt]; dsimp only [f']; field_simp [hDne, hsp.ne', hs.ne']
  have hf0 : f 0 = 0 := by
    have hc0 : c 0 = 1 := by simp [c, D, div_self (by linarith : 1 - b ≠ 0)]
    rw [show f 0 = Real.arccos (c 0) from rfl, hc0, Real.arccos_one]
  have hfpi : f Real.pi = Real.pi := by
    have hcpi : c Real.pi = -1 := by
      simp only [c, D, Real.cos_pi]; field_simp [(by linarith : 1 + b ≠ 0)]; ring
    rw [show f Real.pi = Real.arccos (c Real.pi) from rfl, hcpi, Real.arccos_neg_one]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hf_cont hf_deriv
    (fun u _ ↦ div_nonneg hs.le (hD_pos u).le)
  rw [hf0, hfpi] at hsub
  have heq_on : Set.EqOn (fun u ↦ (g ∘ f) u * f' u)
      (fun u ↦ (s ^ (n + 1))⁻¹ * (Real.sin u ^ (n - 2) * D u)) [[(0 : ℝ), Real.pi]] := by
    intro u hu; rw [uIcc_of_le Real.pi_pos.le] at hu
    have h1bc : 1 + b * Real.cos (f u) = s ^ 2 / D u := by
      have hDne : 1 - b * Real.cos u ≠ 0 := (hD_pos u).ne'
      rw [hcos_f]; dsimp only [c, D]; field_simp [hDne]; rw [hs2]; ring
    have hs_pow : s ^ (n - 2) * s / s ^ (2 * n) = (s ^ (n + 1))⁻¹ := by
      rw [show 2 * n = (n - 1) + (n + 1) by omega, pow_add,
        show s ^ (n - 2) * s = s ^ (n - 1) by rw [← pow_succ]; congr 1; omega]
      field_simp [hs.ne']
    have hD_pow : (D u)⁻¹ ^ (n - 2) * (D u) ^ n * (D u)⁻¹ = D u := by
      rw [inv_pow, show D u ^ n = D u ^ (n - 2) * D u * D u by
        rw [← pow_succ, ← pow_succ]; congr 1; omega]
      field_simp [(hD_pos u).ne']
    dsimp only [Function.comp_apply, g, f']
    have h1 : s ^ (n - 2) * Real.sin u ^ (n - 2) / D u ^ (n - 2) /
        ((s ^ 2) ^ n / D u ^ n) * (s / D u) =
        (s ^ (n - 2) * s / s ^ (2 * n)) * Real.sin u ^ (n - 2) *
          ((D u)⁻¹ ^ (n - 2) * D u ^ n * (D u)⁻¹) := by
      rw [← pow_mul s 2 n, inv_pow]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    rw [hsin_f u hu, h1bc, div_pow, mul_pow, div_pow, h1, hs_pow, hD_pow]; ring
  have hsplit : (fun u ↦ Real.sin u ^ (n - 2) * D u) =
      fun u ↦ Real.sin u ^ (n - 2) - b * (Real.sin u ^ (n - 2) * Real.cos u ^ (2 * 0 + 1)) := by
    ext u; dsimp only [D]; ring
  have hden_eq : ∫ t in (0 : ℝ)..Real.pi, g t =
      (s ^ (n + 1))⁻¹ * ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ (n - 2) := by
    have hsub_int : ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ (n - 2) * D u =
        (∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ (n - 2)) -
          b * ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ (n - 2) * Real.cos u ^ (2 * 0 + 1) := by
      rw [hsplit, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul]
    rw [← hsub, intervalIntegral.integral_congr heq_on, intervalIntegral.integral_const_mul,
      hsub_int, integral_sin_pow_mul_cos_pow_odd, Real.sin_zero, Real.sin_pi,
      intervalIntegral.integral_same, mul_zero, sub_zero]
  have hI_pos : 0 < ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2) :=
    integral_sin_pow_pos (n - 2)
  have hrpow : (1 - b ^ 2) ^ (((n : ℝ) + 1) / 2) = s ^ (n + 1) := by
    rw [show (((n : ℝ) + 1) / 2) = (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul h1b2.le, Real.rpow_natCast, show (1 - b ^ 2) ^ (1 / 2 : ℝ) = s from
        (Real.sqrt_eq_rpow (1 - b ^ 2)).symm]
  rw [alphaBetaBHVolumeFactor_def, show (fun t ↦ Real.sin t ^ (n - 2) / (1 + b * Real.cos t) ^ n) =
    g from rfl, hden_eq, hrpow]
  field_simp [hI_pos.ne', hs.ne']

/-- **Randers Busemann--Hausdorff Volume Formula.** For `n ≥ 2`, `A.PosDef`,
and `covectorNormSq A b < 1`, `busemannHausdorffSigma (randersNorm A b)` equals
`(1 - covectorNormSq A b) ^ (((n : ℝ) + 1) / 2) * √det(A)`. -/
theorem busemannHausdorffSigma_randersNorm {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {b : EuclideanSpace ℝ (Fin n)}
    (hb : covectorNormSq A b < 1) :
    busemannHausdorffSigma (randersNorm A b) =
      (1 - covectorNormSq A b) ^ (((n : ℝ) + 1) / 2) * Real.sqrt A.det := by
  have hnn := covectorNormSq_nonneg hA b
  set β := Real.sqrt (covectorNormSq A b)
  have hβ_lt : β < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hnn hb
  have hφ_c : ContinuousOn (fun s : ℝ ↦ 1 + s) (Set.Icc (-β) β) :=
    (continuous_const.add continuous_id).continuousOn
  have hφ_p : ∀ s ∈ Set.Icc (-β) β, 0 < (1 : ℝ) + s := fun _ hs ↦ by linarith [hs.1]
  rw [randersNorm_eq_alphaBetaNorm hA b, busemannHausdorffSigma_alphaBetaNorm hn hA b hφ_c hφ_p,
    alphaBetaBHVolumeFactor_randers hn (Real.sqrt_nonneg _) hβ_lt, Real.sq_sqrt hnn]

end RandersVolume

/-! ### 3. Riemannian Christoffel Symbols and One-Form Covariant Calculus -/

section ChristoffelAndOneForm

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev basisVec (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

private lemma eq_sum_basisVec (v : Euc n) : v = ∑ i : Fin n, v i • basisVec i := by
  ext k; simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma inner_eq_dotProduct (u v : Euc n) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma fderiv_congr_nhds {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → G} {f' : E →L[ℝ] G} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hg : HasFDerivAt g f' x) (heq : ∀ z ∈ s, f z = g z) : fderiv ℝ f x = f' :=
  (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hs heq)).trans hg.fderiv

private lemma contDiffOn_matrix_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) : ContDiffOn ℝ ∞ A s := by
  let mCLM : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  rw [show A = mCLM ∘ fun x i j ↦ A x i j from by ext x i j; rfl]
  exact mCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i))

private lemma contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) s) (hdet : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹) s := by
  have hd := (Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
    (contDiffOn_matrix_of hA)
  refine contDiffOn_matrix_of fun i j ↦ ?_
  rw [show (fun x ↦ (A x)⁻¹ i j) = fun x ↦
      (A x).det⁻¹ * ((A x).updateRow j (Pi.single i (1 : ℝ))).det from funext fun x ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply] ]
  refine (hd.inv hdet).mul ((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
    (contDiffOn_matrix_of fun a b ↦ ?_))
  by_cases ha : a = j
  · subst ha; simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

private noncomputable def riemannianBil (M : Matrix (Fin n) (Fin n) ℝ) :
    Euc n →L[ℝ] Euc n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
          map_add' := fun _ _ ↦ by simp [WithLp.ofLp_add, mulVec_add, dotProduct_add]
          map_smul' := fun _ _ ↦ by simp [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul] }
      map_add' := fun _ _ ↦ by ext v; simp [WithLp.ofLp_add, add_dotProduct]
      map_smul' := fun _ _ ↦ by ext v; simp [WithLp.ofLp_smul, smul_dotProduct] }

private noncomputable def chrisCoef (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x : Euc n) (k a b : Fin n) : ℝ :=
  (1 / 2 : ℝ) *
    (fderiv ℝ (fun z ↦ A z a k) x (basisVec b) + fderiv ℝ (fun z ↦ A z b k) x (basisVec a) -
      (1 / 2 : ℝ) * (fderiv ℝ (fun z ↦ A z a b) x (basisVec k) +
        fderiv ℝ (fun z ↦ A z b a) x (basisVec k)))

private lemma chrisCoef_symm (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (x : Euc n) (k a b : Fin n) : chrisCoef A x k a b = chrisCoef A x k b a := by
  simp only [chrisCoef]; ring

private lemma chrisFirst_symm (A : Euc n → Matrix (Fin n) (Fin n) ℝ) (x u v : Euc n) (k : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, u a * v b * chrisCoef A x k a b =
      ∑ a : Fin n, ∑ b : Fin n, v a * u b * chrisCoef A x k a b := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [chrisCoef_symm A x k a b]; ring

private lemma fderiv_bil_matrix {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) {x : Euc n} (hx : x ∈ U) (p q d : Euc n) :
    fderiv ℝ (fun z ↦ p.ofLp ⬝ᵥ (A z *ᵥ q.ofLp)) x d =
      ∑ a : Fin n, ∑ b : Fin n, p a * q b * fderiv ℝ (fun z ↦ A z a b) x d := by
  let evA (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdiff : ∀ a b : Fin n, DifferentiableAt ℝ (fun z ↦ A z a b) x := fun a b ↦
    (((evA a b).contDiff.comp_contDiffOn hA_cd).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have heq : (fun z ↦ p.ofLp ⬝ᵥ (A z *ᵥ q.ofLp)) =
      fun z ↦ ∑ a : Fin n, ∑ b : Fin n, p a * q b * A z a b := funext fun z ↦ by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hf := (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
      (hdiff a b).hasFDerivAt.const_mul (p a * q b)).fderiv
  rw [heq, hf]; simp only [sum_apply, smul_apply, smul_eq_mul]

private lemma toLp_mulVec_add {M : Matrix (Fin n) (Fin n) ℝ} (v₁ v₂ : Fin n → ℝ) :
    WithLp.toLp 2 (M *ᵥ (v₁ + v₂)) = WithLp.toLp 2 (M *ᵥ v₁) + WithLp.toLp 2 (M *ᵥ v₂) := by
  ext i; simp [mulVec_add]

private lemma toLp_mulVec_smul {M : Matrix (Fin n) (Fin n) ℝ} (r : ℝ) (v : Fin n → ℝ) :
    WithLp.toLp 2 (M *ᵥ (r • v)) = r • WithLp.toLp 2 (M *ᵥ v) := by
  ext i; simp [mulVec_smul]

private lemma euc_sum_apply {α : Type*} (s : Finset α) (f : α → Euc n) (i : Fin n) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    change (f a + ∑ x ∈ s, f x) i = _
    rw [PiLp.add_apply, ih, Finset.sum_insert ha]

/-- The Levi--Civita Christoffel symbol operator `Γ̄(x)(u, v)` of a Riemannian metric
matrix field `A : ℝⁿ → ℝⁿˣⁿ`. -/
@[expose] noncomputable def riemannianChristoffel
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ((A x)⁻¹ *ᵥ fun k ↦
            ∑ a : Fin n, ∑ b : Fin n, u a * v b * ((1 / 2 : ℝ) *
              (fderiv ℝ (fun z ↦ A z a k) x (EuclideanSpace.single b 1) +
                fderiv ℝ (fun z ↦ A z b k) x (EuclideanSpace.single a 1) - (1 / 2 : ℝ) *
                (fderiv ℝ (fun z ↦ A z a b) x (EuclideanSpace.single k 1) +
                  fderiv ℝ (fun z ↦ A z b a) x (EuclideanSpace.single k 1)))))
          map_add' := fun v₁ v₂ ↦ by
            rw [← toLp_mulVec_add]; congr 2; ext k
            simp only [Pi.add_apply, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            rw [RingHom.id_apply, ← toLp_mulVec_smul]; congr 2; ext k
            simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v : 1; simp only [add_apply]
        change WithLp.toLp 2 ((A x)⁻¹ *ᵥ _) =
          WithLp.toLp 2 ((A x)⁻¹ *ᵥ _) + WithLp.toLp 2 ((A x)⁻¹ *ᵥ _)
        rw [← toLp_mulVec_add]; congr 2; ext k
        simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext v : 1; simp only [smul_apply, RingHom.id_apply]
        change WithLp.toLp 2 ((A x)⁻¹ *ᵥ _) = r • WithLp.toLp 2 ((A x)⁻¹ *ᵥ _)
        rw [← toLp_mulVec_smul]; congr 2; ext k
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Definitional formula for `FinslerGeometry.riemannianChristoffel`. -/
theorem riemannianChristoffel_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    riemannianChristoffel A x u v = WithLp.toLp 2 ((A x)⁻¹ *ᵥ fun k ↦
      ∑ a : Fin n, ∑ b : Fin n, u a * v b * ((1 / 2 : ℝ) *
        (fderiv ℝ (fun z ↦ A z a k) x (EuclideanSpace.single b 1) +
          fderiv ℝ (fun z ↦ A z b k) x (EuclideanSpace.single a 1) - (1 / 2 : ℝ) *
          (fderiv ℝ (fun z ↦ A z a b) x (EuclideanSpace.single k 1) +
            fderiv ℝ (fun z ↦ A z b a) x (EuclideanSpace.single k 1))))) := rfl

/-- Coordinate entry formula for `FinslerGeometry.riemannianChristoffel`: when `A` is symmetric,
`Γ̄^i_{ab} = (1 / 2) ∑ k, (A x)⁻¹ i k * (∂_b A_{ak} + ∂_a A_{bk} - ∂_k A_{ab})`. -/
@[simp, grind =] theorem riemannianChristoffel_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    riemannianChristoffel A x u v i =
      ∑ k : Fin n, (A x)⁻¹ i k * ∑ a : Fin n, ∑ b : Fin n, u a * v b * ((1 / 2 : ℝ) *
        (fderiv ℝ (fun z ↦ A z a k) x (EuclideanSpace.single b 1) +
          fderiv ℝ (fun z ↦ A z b k) x (EuclideanSpace.single a 1) - (1 / 2 : ℝ) *
          (fderiv ℝ (fun z ↦ A z a b) x (EuclideanSpace.single k 1) +
            fderiv ℝ (fun z ↦ A z b a) x (EuclideanSpace.single k 1)))) := rfl

/-- Symmetry `riemannianChristoffel A x u v = riemannianChristoffel A x v u`. -/
theorem riemannianChristoffel_symm (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x u v : EuclideanSpace ℝ (Fin n)) :
    riemannianChristoffel A x u v = riemannianChristoffel A x v u := by
  ext i; simp only [riemannianChristoffel_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    congr 1; exact chrisFirst_symm A x u v k

/-- Smoothness (`C^∞`) of `riemannianChristoffel A` on open `U`. -/
theorem contDiffOn_riemannianChristoffel
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) :
    ContDiffOn ℝ ∞ (riemannianChristoffel A) U := by
  let evA (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hA_entry : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U :=
    fun i j ↦ (evA i j).contDiff.comp_contDiffOn hA_cd
  have hAinv := contDiffOn_matrix_inv hA_entry fun x hx ↦ (hA_pd x hx).det_pos.ne'
  have hAd_entry : ∀ a b m : Fin n,
      ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (fun z ↦ A z a b) x (basisVec m)) U := fun a b m ↦
    (ContinuousLinearMap.apply ℝ ℝ (basisVec m)).contDiff.comp_contDiffOn
      ((hA_entry a b).fderiv_of_isOpen hU (m := ∞) (by simp))
  have hC_cd : ∀ k a b, ContDiffOn ℝ ∞ (fun x ↦ chrisCoef A x k a b) U := fun k a b ↦
    contDiffOn_const.mul (((hAd_entry a k b).add (hAd_entry b k a)).sub
      (contDiffOn_const.mul ((hAd_entry a b k).add (hAd_entry b a k))))
  let G : Euc n → Fin n → Fin n → Fin n → ℝ := fun x i a b ↦
    ∑ k : Fin n, (A x)⁻¹ i k * chrisCoef A x k a b
  have hG_cd : ∀ i a b, ContDiffOn ℝ ∞ (fun x ↦ G x i a b) U := fun i a b ↦
    ContDiffOn.sum fun k _ ↦ ((evA i k).contDiff.comp_contDiffOn hAinv).mul (hC_cd k a b)
  let E (i a b : Fin n) : Euc n →L[ℝ] Euc n →L[ℝ] Euc n :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).smulRight
      ((EuclideanSpace.proj (𝕜 := ℝ) b).smulRight (basisVec i))
  have heq : riemannianChristoffel A =
      fun x ↦ ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, G x i a b • E i a b := by
    ext x u v i
    change riemannianChristoffel A x u v i =
      (((∑ i₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n, G x i₁ a b • E i₁ a b) u) v) i
    have hR : (((∑ i₁ : Fin n, ∑ a : Fin n, ∑ b : Fin n, G x i₁ a b • E i₁ a b) u) v) i =
        ∑ a : Fin n, ∑ b : Fin n, G x i a b * (u a * v b) := by
      simp only [sum_apply, smul_apply]
      rw [euc_sum_apply]; simp_rw [euc_sum_apply]
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          simp [E, basisVec, EuclideanSpace.single, hj])
        (by simp)]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp [E, basisVec, EuclideanSpace.single, smul_eq_mul]
    rw [riemannianChristoffel_apply, hR]
    have hL : ∀ k : Fin n, (A x)⁻¹ i k * ∑ a : Fin n, ∑ b : Fin n,
        u a * v b * chrisCoef A x k a b =
        ∑ a : Fin n, ∑ b : Fin n, (A x)⁻¹ i k * chrisCoef A x k a b * (u a * v b) := fun k ↦ by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl
        fun b _ ↦ by ring
    have hL' : ∑ k : Fin n, (A x)⁻¹ i k * ∑ a : Fin n, ∑ b : Fin n,
        u a * v b * chrisCoef A x k a b =
        ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (A x)⁻¹ i k * chrisCoef A x k a b * (u a * v b) :=
      Finset.sum_congr rfl fun k _ ↦ hL k
    have hfold : ∑ k : Fin n, (A x)⁻¹ i k * ∑ a : Fin n, ∑ b : Fin n, u a * v b *
          ((1 / 2 : ℝ) * (fderiv ℝ (fun z ↦ A z a k) x (EuclideanSpace.single b 1) +
            fderiv ℝ (fun z ↦ A z b k) x (EuclideanSpace.single a 1) - (1 / 2 : ℝ) *
            (fderiv ℝ (fun z ↦ A z a b) x (EuclideanSpace.single k 1) +
              fderiv ℝ (fun z ↦ A z b a) x (EuclideanSpace.single k 1)))) =
        ∑ k : Fin n, (A x)⁻¹ i k * ∑ a : Fin n, ∑ b : Fin n, u a * v b * chrisCoef A x k a b :=
      rfl
    rw [hfold, hL', Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    change _ = G x i a b * (u a * v b)
    rw [Finset.sum_mul]
  rw [heq]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (E i a b)).contDiff.comp_contDiffOn
      (hG_cd i a b)).congr fun _ _ ↦ rfl

/-- Exact formula `sprayCoeff α x y = (1 / 2) • riemannianChristoffel A x y y` for a smooth
Riemannian metric `α(x, y) = riemannianNorm (A x) y`. -/
theorem sprayCoeff_riemannianMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (y : EuclideanSpace ℝ (Fin n)) :
    sprayCoeff (fun z w ↦ riemannianNorm (A z) w) x y =
      (1 / 2 : ℝ) • riemannianChristoffel A x y y := by
  let F : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
  have hhs : ∀ z ∈ U, ∀ w : Euc n, halfSq (F z) w = (1 / 2 : ℝ) * (w.ofLp ⬝ᵥ (A z *ᵥ w.ofLp)) :=
    fun z hz w ↦ by rw [halfSq_apply, sq_riemannianNorm (hA_pd z hz).posSemidef w]; ring
  have hvel : ∀ z ∈ U, ∀ y' w : Euc n, velDerivHalfSq F z y' w = y'.ofLp ⬝ᵥ (A z *ᵥ w.ofLp) :=
    fun z hz y' w ↦ by
      have hsym : (A z)ᵀ = A z := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hA_pd z hz).isHermitian.eq
      have hfd := (((riemannianBil (A z)).hasFDerivAt.clm_apply
        (hasFDerivAt_id y')).const_mul (1 / 2 : ℝ)).fderiv
      change fderiv ℝ (fun v ↦ (1 / 2 : ℝ) * riemannianBil (A z) v v) y' = _ at hfd
      have hsb : riemannianBil (A z) y' w = riemannianBil (A z) w y' := by
        change y'.ofLp ⬝ᵥ (A z *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (A z *ᵥ y'.ofLp)
        rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hsym]
      rw [velDerivHalfSq_apply, show halfSq (F z) =
        fun v ↦ (1 / 2 : ℝ) * riemannianBil (A z) v v from funext (hhs z hz), hfd]
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hsb]
      change (1 / 2 : ℝ) * (riemannianBil (A z) w y' + riemannianBil (A z) w y') =
        riemannianBil (A z) y' w; rw [← hsb]; ring
  let evA (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdiff : ∀ a b : Fin n, DifferentiableAt ℝ (fun z ↦ A z a b) x := fun a b ↦
    (((evA a b).contDiff.comp_contDiffOn hA_cd).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have hpos : ∀ w : Euc n, posDerivHalfSq F x y w =
      (1 / 2 : ℝ) * fderiv ℝ (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp)) x w := fun w ↦ by
    have heq : (fun z ↦ halfSq (F z) y) =ᶠ[𝓝 x]
        fun z ↦ (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp)) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hhs z hz y
    have hqd : DifferentiableAt ℝ (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp)) x := by
      rw [show (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ y.ofLp)) = fun z ↦ ∑ a, ∑ b, y a * y b * A z a b from
        funext fun z ↦ by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        (hdiff a b).const_mul _
    rw [posDerivHalfSq_apply, heq.fderiv_eq, fderiv_const_mul hqd]; rfl
  have hvel_val : ∀ w : Euc n, fderiv ℝ (fun z ↦ velDerivHalfSq F z y) x y w =
      fderiv ℝ (fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ w.ofLp)) x y := fun w ↦ by
    have heq : (fun z ↦ velDerivHalfSq F z y w) =ᶠ[𝓝 x] fun z ↦ y.ofLp ⬝ᵥ (A z *ᵥ w.ofLp) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hvel z hz y w
    have hvd : DifferentiableAt ℝ (fun z ↦ velDerivHalfSq F z y) x := by
      have hev : (fun z ↦ velDerivHalfSq F z y) =ᶠ[𝓝 x] fun z ↦ riemannianBil (A z) y :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ by ext v; exact hvel z hz y v
      rw [hev.differentiableAt_iff]
      let evb : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Euc n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ riemannianBil M y,
          map_add' := fun _ _ ↦ by ext v; simp [riemannianBil, add_mulVec, dotProduct_add],
          map_smul' := fun _ _ ↦ by ext v; simp [riemannianBil, smul_mulVec, dotProduct_smul] }
      exact evb.differentiableAt.comp x
        ((hA_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    rw [← heq.fderiv_eq]
    exact (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
      hvd.hasFDerivAt).fderiv y).symm
  have hRHS_eq : ∀ k : Fin n, sprayRHS F x y (basisVec k) =
      ∑ a : Fin n, ∑ b : Fin n, y a * y b * chrisCoef A x k a b := fun k ↦ by
    rw [sprayRHS_apply, hvel_val (basisVec k), hpos (basisVec k),
      fderiv_bil_matrix hU hA_cd hx y (basisVec k) y,
      fderiv_bil_matrix hU hA_cd hx y y (basisVec k)]
    have hs1 : ∑ a : Fin n, ∑ b : Fin n, y a * (basisVec k) b * fderiv ℝ (fun z ↦ A z a b) x y =
        ∑ a : Fin n, ∑ b : Fin n, y a * y b * fderiv ℝ (fun z ↦ A z a k) x (basisVec b) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single k
        (fun b _ hbk ↦ by simp [basisVec, EuclideanSpace.single, hbk])
        (by simp)]
      have hk1 : (basisVec k) k = 1 := by simp [basisVec, EuclideanSpace.single]
      rw [hk1, mul_one]
      have hy_exp : fderiv ℝ (fun z ↦ A z a k) x y =
          ∑ b : Fin n, y b * fderiv ℝ (fun z ↦ A z a k) x (basisVec b) := by
        conv_lhs => rw [eq_sum_basisVec y]
        simp only [map_sum, map_smul, smul_eq_mul]
      rw [hy_exp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hs1, show ∑ a : Fin n, ∑ b : Fin n, y a * y b * fderiv ℝ (fun z ↦ A z a k) x (basisVec b) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, y a * y b * fderiv ℝ (fun z ↦ A z a k) x (basisVec b) +
        ∑ a, ∑ b, y a * y b * fderiv ℝ (fun z ↦ A z b k) x (basisVec a)) by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a b ↦
        y a * y b * fderiv ℝ (fun z ↦ A z b k) x (basisVec a))]
      simp_rw [mul_comm (y _) (y _)]; ring]
    rw [show ∑ a : Fin n, ∑ b : Fin n, y a * y b * fderiv ℝ (fun z ↦ A z a b) x (basisVec k) =
      (1 / 2 : ℝ) * (∑ a, ∑ b, y a * y b * fderiv ℝ (fun z ↦ A z a b) x (basisVec k) +
        ∑ a, ∑ b, y a * y b * fderiv ℝ (fun z ↦ A z b a) x (basisVec k)) by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a b ↦
        y a * y b * fderiv ℝ (fun z ↦ A z b a) x (basisVec k))]
      simp_rw [mul_comm (y _) (y _)]; ring]
    have hcomb : ∀ f₁ f₂ f₃ f₄ : Fin n → Fin n → ℝ,
        (1 / 2 : ℝ) * ((∑ a, ∑ b, f₁ a b) + (∑ a, ∑ b, f₂ a b)) -
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((∑ a, ∑ b, f₃ a b) + (∑ a, ∑ b, f₄ a b))) =
          ∑ a, ∑ b, (1 / 2 : ℝ) * (f₁ a b + f₂ a b - (1 / 2 : ℝ) * (f₃ a b + f₄ a b)) := by
      intro f₁ f₂ f₃ f₄
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hcomb]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [chrisCoef]; ring
  ext i; rw [sprayCoeff_apply, fundamentalMatrix_riemannianNorm (hA_pd x hx) y, PiLp.smul_apply,
    smul_eq_mul, riemannianChristoffel_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hRHS_eq k]; rfl

/-- Nonlinear connection of a smooth Riemannian metric equals `riemannianChristoffel A x y`. -/
theorem nonlinearConn_riemannianMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    nonlinearConn (fun z w ↦ riemannianNorm (A z) w) x y = riemannianChristoffel A x y := by
  have hfd := (((riemannianChristoffel A x).hasFDerivAt (x := y)).clm_apply
    (hasFDerivAt_id y)).const_smul (1 / 2 : ℝ)
  rw [nonlinearConn_def, fderiv_congr_nhds (isOpen_compl_singleton.mem_nhds hy) hfd
    fun v _ ↦ sprayCoeff_riemannianMetric hU hA_cd hA_pd hx v]
  ext u i; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    riemannianChristoffel_symm A x u y, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, id_eq]; ring

/-- Berwald connection of a smooth Riemannian metric equals `riemannianChristoffel A x`. -/
theorem berwaldConn_riemannianMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    berwaldConn (fun z w ↦ riemannianNorm (A z) w) x y = riemannianChristoffel A x :=
  fderiv_congr_nhds (isOpen_compl_singleton.mem_nhds hy)
    (riemannianChristoffel A x).hasFDerivAt fun _ hv ↦
      nonlinearConn_riemannianMetric hU hA_cd hA_pd hx hv

/-- Levi--Civita metric compatibility: `D_x(uᵀ A(·) v)(w) = Γ̄(u, w)ᵀ A v + uᵀ A Γ̄(v, w)`. -/
theorem metricCompat_riemannianChristoffel
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ u.ofLp ⬝ᵥ (A z *ᵥ v.ofLp)) x w =
      (riemannianChristoffel A x u w).ofLp ⬝ᵥ (A x *ᵥ v.ofLp) +
        u.ofLp ⬝ᵥ (A x *ᵥ (riemannianChristoffel A x v w).ofLp) := by
  have hunit : IsUnit (A x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA_pd x hx).isUnit
  have hsymm : (A x)ᵀ = A x := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hA_pd x hx).isHermitian.eq
  have hbil : ∀ p q r : Euc n,
      (riemannianChristoffel A x p q).ofLp ⬝ᵥ (A x *ᵥ r.ofLp) =
        ∑ k : Fin n, r k * ∑ a : Fin n, ∑ b : Fin n, p a * q b * chrisCoef A x k a b :=
    fun p q r ↦ by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
      have hmv : A x *ᵥ (riemannianChristoffel A x p q).ofLp =
          fun k ↦ ∑ a, ∑ b, p a * q b * chrisCoef A x k a b := by
        rw [riemannianChristoffel_def, WithLp.ofLp_toLp, mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hunit, one_mulVec]
        rfl
      rw [hmv]; rfl
  have hlhs := fderiv_bil_matrix hU hA_cd hx u v w
  have hrhs1 := hbil u w v; have hrhs2 := hbil v w u
  have hur : u.ofLp ⬝ᵥ (A x *ᵥ (riemannianChristoffel A x v w).ofLp) =
      (riemannianChristoffel A x v w).ofLp ⬝ᵥ (A x *ᵥ u.ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
  rw [hlhs, hur, hrhs1, hrhs2]
  have hw_exp : ∀ a b : Fin n, fderiv ℝ (fun z ↦ A z a b) x w =
      ∑ k : Fin n, w k * fderiv ℝ (fun z ↦ A z a b) x (basisVec k) := fun a b ↦ by
    conv_lhs => arg 2; rw [eq_sum_basisVec w]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hsym_mat : ∀ a b k : Fin n,
      fderiv ℝ (fun z ↦ A z a b) x (basisVec k) =
        fderiv ℝ (fun z ↦ A z b a) x (basisVec k) := fun a b k ↦ by
    have hev : (fun z ↦ A z a b) =ᶠ[𝓝 x] fun z ↦ A z b a := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hsz : (A z)ᵀ = A z := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hA_pd z hz).isHermitian.eq
      exact (congrFun (congrFun hsz a) b).symm
    rw [hev.fderiv_eq]
  have hterm1 : ∑ k : Fin n, v k * ∑ a : Fin n, ∑ b : Fin n,
      u a * w b * chrisCoef A x k a b =
      ∑ a : Fin n, ∑ b : Fin n, u a * v b * ∑ k : Fin n, w k * (1 / 2 : ℝ) *
        (fderiv ℝ (fun z ↦ A z a b) x (basisVec k) +
          fderiv ℝ (fun z ↦ A z k b) x (basisVec a) -
          fderiv ℝ (fun z ↦ A z a k) x (basisVec b)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [chrisCoef, hsym_mat k a b]; ring
  have hterm2 : ∑ k : Fin n, u k * ∑ a : Fin n, ∑ b : Fin n,
      v a * w b * chrisCoef A x k a b =
      ∑ a : Fin n, ∑ b : Fin n, u a * v b * ∑ k : Fin n, w k * (1 / 2 : ℝ) *
        (fderiv ℝ (fun z ↦ A z b a) x (basisVec k) +
          fderiv ℝ (fun z ↦ A z k a) x (basisVec b) -
          fderiv ℝ (fun z ↦ A z b k) x (basisVec a)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [chrisCoef, hsym_mat k b a]; ring
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hw_exp a b, ← mul_add]; congr 1
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsym_mat b a k, hsym_mat k b a, hsym_mat a k b]; ring

/-- Covariant derivative `b_{i|j} = ∂_j b_i - b_k Γ̄^k_{ij}` of the `1`-form `b` with respect to
`A` at `x`: `(u, v) ↦ ⟪fderiv ℝ b x v, u⟫ - ⟪b x, riemannianChristoffel A x u v⟫`. -/
@[expose] noncomputable def covDerivOneForm
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ⟪fderiv ℝ b x v, u⟫ - ⟪b x, riemannianChristoffel A x u v⟫
          map_add' := fun v₁ v₂ ↦ by simp only [map_add, inner_add_left, inner_add_right]; ring
          map_smul' := fun r v ↦ by
            simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, map_add, inner_add_right]; ring
      map_smul' := fun r u ↦ by
        ext v; simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, map_smul, real_inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }

/-- Definitional formula for `FinslerGeometry.covDerivOneForm`. -/
theorem covDerivOneForm_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) :
    covDerivOneForm A b x u v = ⟪fderiv ℝ b x v, u⟫ - ⟪b x, riemannianChristoffel A x u v⟫ :=
  rfl

/-- Evaluation formula for `FinslerGeometry.covDerivOneForm`. -/
@[simp, grind =] theorem covDerivOneForm_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) :
    covDerivOneForm A b x u v = ⟪fderiv ℝ b x v, u⟫ - ⟪b x, riemannianChristoffel A x u v⟫ :=
  rfl

/-- A `1`-form `β(x, ξ) = ⟪b x, ξ⟫` is *closed* on `U` if
`⟪fderiv ℝ b x v, u⟫ = ⟪fderiv ℝ b x u, v⟫` for all `x ∈ U` and `u, v : ℝⁿ`. -/
@[expose] def IsClosedOneFormOn
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ U, ∀ u v : EuclideanSpace ℝ (Fin n), ⟪fderiv ℝ b x v, u⟫ = ⟪fderiv ℝ b x u, v⟫

/-- Definitional formula for `FinslerGeometry.IsClosedOneFormOn`. -/
theorem isClosedOneFormOn_def (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosedOneFormOn b U =
      (∀ x ∈ U, ∀ u v : EuclideanSpace ℝ (Fin n), ⟪fderiv ℝ b x v, u⟫ = ⟪fderiv ℝ b x u, v⟫) :=
  rfl

/-- Characterization of `FinslerGeometry.IsClosedOneFormOn`. -/
@[simp] theorem isClosedOneFormOn_iff
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsClosedOneFormOn b U ↔
      ∀ x ∈ U, ∀ u v : EuclideanSpace ℝ (Fin n), ⟪fderiv ℝ b x v, u⟫ = ⟪fderiv ℝ b x u, v⟫ :=
  Iff.rfl

/-- Symmetrized covariant derivative `r_{ij} = (1 / 2) * (b_{i|j} + b_{j|i})`. -/
@[expose] noncomputable def randersR
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (covDerivOneForm A b x + (covDerivOneForm A b x).flip)

/-- Definitional formula for `FinslerGeometry.randersR`. -/
theorem randersR_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersR A b x u v =
      (1 / 2 : ℝ) * (covDerivOneForm A b x u v + covDerivOneForm A b x v u) := rfl

/-- Evaluation formula for `FinslerGeometry.randersR`. -/
@[simp, grind =] theorem randersR_apply (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersR A b x u v =
      (1 / 2 : ℝ) * (covDerivOneForm A b x u v + covDerivOneForm A b x v u) := rfl

/-- Symmetry `randersR A b x u v = randersR A b x v u`. -/
theorem randersR_symm (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersR A b x u v = randersR A b x v u := by
  simp only [randersR_def, add_comm]

/-- Skew-symmetrized covariant derivative `s_{ij} = (1 / 2) * (b_{i|j} - b_{j|i})`. -/
@[expose] noncomputable def randersS
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (covDerivOneForm A b x - (covDerivOneForm A b x).flip)

/-- Definitional formula for `FinslerGeometry.randersS`. -/
theorem randersS_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersS A b x u v =
      (1 / 2 : ℝ) * (covDerivOneForm A b x u v - covDerivOneForm A b x v u) := rfl

/-- Evaluation formula for `FinslerGeometry.randersS`. -/
@[simp, grind =] theorem randersS_apply (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersS A b x u v =
      (1 / 2 : ℝ) * (covDerivOneForm A b x u v - covDerivOneForm A b x v u) := rfl

/-- Skew-symmetry `randersS A b x u v = -randersS A b x v u`. -/
theorem randersS_skew (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersS A b x u v = -randersS A b x v u := by
  simp only [randersS_def]; ring

/-- Self-annihilation `randersS A b x u u = 0`. -/
theorem randersS_self (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) : randersS A b x u u = 0 := by simp

/-- `IsClosedOneFormOn b U` holds if and only if `randersS A b x` vanishes identically on `U`. -/
theorem isClosedOneFormOn_iff_randersS_eq_zero
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsClosedOneFormOn b U ↔ ∀ x ∈ U, ∀ u v : EuclideanSpace ℝ (Fin n), randersS A b x u v = 0 := by
  refine ⟨fun h x hx u v ↦ ?_, fun h x hx u v ↦ ?_⟩
  · rw [randersS_def, covDerivOneForm_apply, covDerivOneForm_apply,
      riemannianChristoffel_symm A x v u, h x hx u v]; ring
  · have hz := h x hx u v
    rw [randersS_def, covDerivOneForm_apply, covDerivOneForm_apply,
      riemannianChristoffel_symm A x v u] at hz
    linarith

/-- The `A⁻¹`-raised skew operator `s^♯(x)(v) = (A x)⁻¹ *ᵥ (s_{· j} v^j)` (`s^i_j v^j`). -/
@[expose] noncomputable def randersSSharp
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ((A x)⁻¹ *ᵥ fun h ↦
        randersS A b x (EuclideanSpace.single h 1) v)
      map_add' := fun v₁ v₂ ↦ by
        ext i; simp only [PiLp.add_apply, mulVec, dotProduct, map_add,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, mulVec, dotProduct,
          map_smul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Definitional formula for `FinslerGeometry.randersSSharp`. -/
theorem randersSSharp_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    randersSSharp A b x v =
      WithLp.toLp 2 ((A x)⁻¹ *ᵥ fun h ↦ randersS A b x (EuclideanSpace.single h 1) v) := rfl

/-- Coordinate entry formula for `FinslerGeometry.randersSSharp`. -/
@[simp, grind =] theorem randersSSharp_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    randersSSharp A b x v i =
      ∑ h : Fin n, (A x)⁻¹ i h * randersS A b x (EuclideanSpace.single h 1) v := rfl

/-- Contraction identity `uᵀ A(x) s^♯(v) = randersS A b x u v` when `(A x).PosDef`. -/
theorem dotProduct_mulVec_randersSSharp
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hAx : (A x).PosDef)
    (u v : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ (A x *ᵥ (randersSSharp A b x v).ofLp) = randersS A b x u v := by
  have hunit : IsUnit (A x).det := (Matrix.isUnit_iff_isUnit_det _).mp hAx.isUnit
  have hAx_v : A x *ᵥ (randersSSharp A b x v).ofLp =
      fun h ↦ randersS A b x (basisVec h) v := by
    rw [randersSSharp_def, WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      one_mulVec]
  rw [hAx_v]; conv_rhs => rw [eq_sum_basisVec u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct]

/-- The Randers contraction covector `s_j = b^h s_{hj}` (`randersSVec A b x`). -/
@[expose] noncomputable def randersSVec
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦
    randersS A b x (WithLp.toLp 2 ((A x)⁻¹ *ᵥ (b x).ofLp)) (EuclideanSpace.single j 1)

/-- Definitional formula for `FinslerGeometry.randersSVec`. -/
theorem randersSVec_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    randersSVec A b x = WithLp.toLp 2 fun j ↦
      randersS A b x (WithLp.toLp 2 ((A x)⁻¹ *ᵥ (b x).ofLp)) (EuclideanSpace.single j 1) := rfl

/-- Coordinate entry formula for `FinslerGeometry.randersSVec`. -/
@[simp, grind =] theorem randersSVec_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    randersSVec A b x j =
      randersS A b x (WithLp.toLp 2 ((A x)⁻¹ *ᵥ (b x).ofLp)) (EuclideanSpace.single j 1) := rfl

/-- Pairing identity `⟪randersSVec A b x, v⟫ = ⟪b x, randersSSharp A b x v⟫` when `(A x).PosDef`.
-/
theorem inner_randersSVec_eq_inner_randersSSharp
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hAx : (A x).PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪randersSVec A b x, v⟫ = ⟪b x, randersSSharp A b x v⟫ := by
  have h1 : ⟪randersSVec A b x, v⟫ =
      randersS A b x (WithLp.toLp 2 ((A x)⁻¹ *ᵥ (b x).ofLp)) v := by
    conv_rhs => rw [eq_sum_basisVec v]
    simp only [map_sum, map_smul, smul_eq_mul, inner_eq_dotProduct, dotProduct, randersSVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsymm : (A x)ᵀ = A x := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hAx.isHermitian.eq
  have h2 : ⟪b x, randersSSharp A b x v⟫ =
      (WithLp.toLp 2 ((A x)⁻¹ *ᵥ (b x).ofLp)).ofLp ⬝ᵥ
        (A x *ᵥ (randersSSharp A b x v).ofLp) := by
    rw [inner_eq_dotProduct, WithLp.ofLp_toLp]; symm
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAx.isUnit), one_mulVec]
  rw [h1, h2, dotProduct_mulVec_randersSSharp hAx]

/-- The Randers symmetric tensor `e_{ij} = r_{ij} + b_i s_j + b_j s_i`. -/
@[expose] noncomputable def randersE
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  randersR A b x + (innerSL ℝ (b x)).smulRight (innerSL ℝ (randersSVec A b x)) +
    (innerSL ℝ (randersSVec A b x)).smulRight (innerSL ℝ (b x))

/-- Definitional formula for `FinslerGeometry.randersE`. -/
theorem randersE_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersE A b x u v =
      randersR A b x u v + ⟪b x, u⟫ * ⟪randersSVec A b x, v⟫ +
        ⟪b x, v⟫ * ⟪randersSVec A b x, u⟫ := by
  simp [randersE, mul_comm ⟪randersSVec A b x, u⟫]

/-- Evaluation formula for `FinslerGeometry.randersE`. -/
@[simp, grind =] theorem randersE_apply (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersE A b x u v =
      randersR A b x u v + ⟪b x, u⟫ * ⟪randersSVec A b x, v⟫ +
        ⟪b x, v⟫ * ⟪randersSVec A b x, u⟫ := randersE_def A b x u v

/-- Symmetry `randersE A b x u v = randersE A b x v u`. -/
theorem randersE_symm (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v : EuclideanSpace ℝ (Fin n)) : randersE A b x u v = randersE A b x v u := by
  simp only [randersE_def, randersR_symm]; ring

/-- Second covariant derivative `b_{i|j|k} = ∂_k b_{i|j} - b_{m|j} Γ̄^m_{ik} - b_{i|m} Γ̄^m_{jk}`
evaluated on `(u, v, w)`. -/
@[expose] noncomputable def randersCovDeriv2
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun z ↦ covDerivOneForm A b z u v) x w -
    covDerivOneForm A b x (riemannianChristoffel A x u w) v -
    covDerivOneForm A b x u (riemannianChristoffel A x v w)

/-- Definitional formula for `FinslerGeometry.randersCovDeriv2`. -/
theorem randersCovDeriv2_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v w : EuclideanSpace ℝ (Fin n)) : randersCovDeriv2 A b x u v w =
      fderiv ℝ (fun z ↦ covDerivOneForm A b z u v) x w -
        covDerivOneForm A b x (riemannianChristoffel A x u w) v -
        covDerivOneForm A b x u (riemannianChristoffel A x v w) := rfl

/-- Evaluation formula for `FinslerGeometry.randersCovDeriv2`. -/
@[simp, grind =] theorem randersCovDeriv2_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u v w : EuclideanSpace ℝ (Fin n)) : randersCovDeriv2 A b x u v w =
      fderiv ℝ (fun z ↦ covDerivOneForm A b z u v) x w -
        covDerivOneForm A b x (riemannianChristoffel A x u w) v -
        covDerivOneForm A b x u (riemannianChristoffel A x v w) := rfl

end ChristoffelAndOneForm

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on `ℝ²`, the flat Randers norm with `A = 1` and `b = (1/2) e₀` is a
Minkowski norm with `covectorNormSq 1 b = 1 / 4 < 1`. -/
theorem randersNorm_const_witness :
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
    IsMinkowskiNorm (randersNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) b) :=
  isMinkowskiNorm_randersNorm Matrix.PosDef.one (by rw [covectorNormSq_one_single]; norm_num)

/-- Explicit Busemann--Hausdorff volume witness in `ℝ²` (`lem 3.A1` at `b = (1/2) e₀`):
`busemannHausdorffSigma (randersNorm 1 ((1/2) e₀)) = (3 / 4) ^ (3 / 2 : ℝ)`. -/
theorem busemannHausdorffSigma_randersNorm_witness :
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
    busemannHausdorffSigma (randersNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) b) =
      (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
  intro b
  have hcov : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) b = 1 / 4 := by
    rw [covectorNormSq_one_single]; norm_num
  rw [busemannHausdorffSigma_randersNorm (by omega) Matrix.PosDef.one (by rw [hcov]; norm_num),
    hcov, Matrix.det_one, Real.sqrt_one, mul_one]
  norm_num

/-- Closedness witness: the constant `1`-form `b(x) = (1/2) e₀` on `ℝ²` is closed (`dβ = 0`)
and satisfies `covDerivOneForm 1 b x = 0` everywhere. -/
theorem isClosedOneFormOn_const_witness :
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
    IsClosedOneFormOn b Set.univ ∧
      ∀ x u v, covDerivOneForm (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) b x u v = 0 := by
  intro b
  refine ⟨fun x _ u v ↦ ?_, fun x u v ↦ ?_⟩
  · simp [b]
  · have hΓ : riemannianChristoffel (fun _ : Euc 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x u v = 0 := by
      ext i; simp [riemannianChristoffel_apply]
    simp [b, covDerivOneForm_apply, hΓ]

end Witnesses

end FinslerGeometry
