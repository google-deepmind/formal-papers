module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
import TauCeti.Analysis.InnerProductSpace.Sylvester.Integral
import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise

/-!
# Continuous-Time Operator Lyapunov Equation on Complex Hilbert Spaces

Develops the improper Bochner integral representation, exponential decay bounds, existence,
uniqueness, self-adjointness, and positivity preservation for solutions `Z : E →L[ℂ] E` of the
continuous-time operator Lyapunov equation `H * Z + Z * H = R` on a complete complex Hilbert
space `E`, when `H` is self-adjoint and uniformly positive (`algebraMap ℝ (E →L[ℂ] E) δ ≤ H`
with `0 < δ`).

## Main declarations

- `ContinuousLinearMap.lyapunovIntegral`: the improper Bochner integral
  `∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)`.
- `ContinuousLinearMap.norm_exp_neg_smul_le_of_le_selfAdjoint`: operator-norm decay bound
  `‖NormedSpace.exp ((-t) • H)‖ ≤ Real.exp (-δ * t)` for `0 ≤ t`.
- `ContinuousLinearMap.integrableOn_exp_neg_smul_mul_exp_neg_smul`: Bochner integrability of
  `t ↦ NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)` on `Set.Ioi (0 : ℝ)`.
- `ContinuousLinearMap.lyapunovIntegral_spec`: verification that `lyapunovIntegral H R` solves
  `H * Z + Z * H = R`.
- `ContinuousLinearMap.lyapunov_unique`: uniqueness of the solution to `H * Z + Z * H = R`.
- `ContinuousLinearMap.isSelfAdjoint_lyapunovIntegral`: self-adjointness of `lyapunovIntegral H R`
  when `R` is self-adjoint.
- `ContinuousLinearMap.lyapunovIntegral_nonneg`: positivity `0 ≤ lyapunovIntegral H R` when
  `0 ≤ R`.
- `ContinuousLinearMap.nonpos_of_isSelfAdjoint_of_lyapunov_nonpos`: comparison principle
  `H * Z + Z * H ≤ 0 → Z ≤ 0` for self-adjoint `Z`.

## References

* Mohamed Amine Aouichaoui, Fuad Kittaneh, Yicen Ma, *A proof of the Fong--Tsui conjecture*,
  arXiv:2609.16236 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The continuous-time Lyapunov integral
`∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)`
for bounded linear operators `H, R : E →L[ℂ] E` on a complex Hilbert space. -/
noncomputable def lyapunovIntegral (H R : E →L[ℂ] E) : E →L[ℂ] E :=
  ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)

omit [CompleteSpace E] in
private lemma re_inner_ge_of_algebraMap_le {H : E →L[ℂ] E} {δ : ℝ}
    (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H) (y : E) :
    δ * ‖y‖ ^ 2 ≤ RCLike.re ⟪H y, y⟫_ℂ := by
  rw [ContinuousLinearMap.le_def] at hH_ge
  have hpos := hH_ge.re_inner_nonneg_left y
  have hscal : RCLike.re ⟪(algebraMap ℝ (E →L[ℂ] E) δ) y, y⟫_ℂ = δ * ‖y‖ ^ 2 := by
    rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ δ (1 : E →L[ℂ] E), smul_apply,
      one_apply_eq_self, inner_smul_left, RCLike.algebraMap_eq_ofReal,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, mul_comm]
  rw [sub_apply, inner_sub_left, map_sub, hscal] at hpos
  linarith

private lemma hasDerivAt_exp_neg_smul_left (H : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • H))
      (-(H * NormedSpace.exp ((-t) • H))) t := by
  have h1 := (hasDerivAt_exp_smul_const' H (-t)).scomp t (hasDerivAt_neg t)
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((-s) • H)) =
      (fun u : ℝ ↦ NormedSpace.exp (u • H)) ∘ Neg.neg := rfl
  rw [hfun]
  simpa [neg_smul] using h1

private lemma hasDerivAt_exp_neg_smul_right (H : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • H))
      (-(NormedSpace.exp ((-t) • H) * H)) t := by
  have h1 := (hasDerivAt_exp_smul_const H (-t)).scomp t (hasDerivAt_neg t)
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((-s) • H)) =
      (fun u : ℝ ↦ NormedSpace.exp (u • H)) ∘ Neg.neg := rfl
  rw [hfun]
  simpa [neg_smul] using h1

private lemma isSelfAdjoint_exp_neg_smul {H : E →L[ℂ] E} (hH_sa : IsSelfAdjoint H) (t : ℝ) :
    IsSelfAdjoint (NormedSpace.exp ((-t) • H)) := by
  rw [IsSelfAdjoint, NormedSpace.star_exp, star_smul, star_trivial, hH_sa.star_eq]

/-- Exponential operator-norm decay bound for `NormedSpace.exp ((-t) • H)` when `H` is
self-adjoint and bounded below by `δ • 1` in the Loewner order. -/
theorem norm_exp_neg_smul_le_of_le_selfAdjoint {H : E →L[ℂ] E} {δ t : ℝ}
    (_hH_sa : IsSelfAdjoint H) (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • H)‖ ≤ Real.exp (-δ * t) := by
  refine opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  let u : ℝ → E := fun s ↦ NormedSpace.exp ((-s) • H) x
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (-(H (u s))) s := fun s ↦ by
    have hev := ((apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_neg_smul_left H s)
    have hfun : u = ((apply ℂ E x).restrictScalars ℝ) ∘ (fun r : ℝ ↦ NormedSpace.exp ((-r) • H)) :=
      rfl
    rw [hfun]
    exact hev
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * δ * s) * ‖u s‖ ^ 2
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g
        (Real.exp (2 * δ * s) * (2 * δ * ‖u s‖ ^ 2 - 2 * RCLike.re ⟪H (u s), u s⟫_ℂ)) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * δ * r))
          (Real.exp (2 * δ * s) * (2 * δ)) s := by
        have hfun : (fun r : ℝ ↦ Real.exp (2 * δ * r)) =
            Real.exp ∘ (fun r : ℝ ↦ 2 * δ * r) := rfl
        rw [hfun]
        simpa using (Real.hasDerivAt_exp (2 * δ * s)).comp s ((hasDerivAt_id s).const_mul (2 * δ))
      have hnsq : HasDerivAt (fun r : ℝ ↦ ‖u r‖ ^ 2) (-2 * RCLike.re ⟪H (u s), u s⟫_ℂ) s := by
        have h0 := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt s
          ((hu_deriv s).inner ℂ (hu_deriv s))
        have hfun : (RCLike.reCLM ∘ fun r : ℝ ↦ ⟪u r, u r⟫_ℂ) = fun r : ℝ ↦ ‖u r‖ ^ 2 := by
          ext r
          simp only [Function.comp_apply, RCLike.reCLM_apply, inner_self_eq_norm_sq]
        rw [hfun] at h0
        have hval : RCLike.reCLM (⟪u s, -(H (u s))⟫_ℂ + ⟪-(H (u s)), u s⟫_ℂ) =
            -2 * RCLike.re ⟪H (u s), u s⟫_ℂ := by
          simp only [RCLike.reCLM_apply, inner_neg_right, inner_neg_left, map_add, map_neg]
          rw [inner_re_symm (u s) (H (u s))]
          ring
        rw [hval] at h0
        exact h0
      convert hexp.mul hnsq using 1
      ring
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_nonpos : ∀ s : ℝ, deriv g s ≤ 0 := fun s ↦ by
    rw [(hg_deriv s).deriv]
    have hquad := re_inner_ge_of_algebraMap_le hH_ge (u s)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_diff.continuous.continuousOn
      hg_diff.differentiableOn fun s _ ↦ hg_nonpos s
  have hgt_le : g t ≤ g 0 := hg_anti Set.self_mem_Ici ht ht
  have hg0 : g 0 = ‖x‖ ^ 2 := by simp [g, u]
  rw [hg0] at hgt_le
  have hsq : (Real.exp (δ * t) * ‖u t‖) ^ 2 ≤ ‖x‖ ^ 2 := by
    calc
      (Real.exp (δ * t) * ‖u t‖) ^ 2 = (Real.exp (δ * t) * Real.exp (δ * t)) * ‖u t‖ ^ 2 := by
        ring
      _ = Real.exp (2 * δ * t) * ‖u t‖ ^ 2 := by
        rw [← Real.exp_add]
        ring_nf
      _ ≤ ‖x‖ ^ 2 := hgt_le
  have hmul : Real.exp (δ * t) * ‖u t‖ ≤ ‖x‖ := by
    nlinarith [Real.exp_pos (δ * t), norm_nonneg (u t), norm_nonneg x]
  calc
    ‖NormedSpace.exp ((-t) • H) x‖ = ‖u t‖ := rfl
    _ = Real.exp (-δ * t) * (Real.exp (δ * t) * ‖u t‖) := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    _ ≤ Real.exp (-δ * t) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)

/-- Bochner integrability of the Lyapunov integrand
`t ↦ NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)` on `(0, ∞)` whenever `H` is
self-adjoint and bounded below by `δ • 1` with `0 < δ`. -/
theorem integrableOn_exp_neg_smul_mul_exp_neg_smul {H R : E →L[ℂ] E} {δ : ℝ}
    (hδ : 0 < δ) (hH_sa : IsSelfAdjoint H) (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H))
      (Set.Ioi 0) := by
  have hcont : Continuous
      (fun t : ℝ ↦ NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)) := by
    have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp ((-t) • H)) :=
      (differentiable_exp_smul_const ℝ H).continuous.comp continuous_neg
    exact (hexp.mul continuous_const).mul hexp
  have hdom : IntegrableOn (fun t : ℝ ↦ ‖R‖ * Real.exp (-(2 * δ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * δ) < 0) 0).const_mul ‖R‖
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnorm := norm_exp_neg_smul_le_of_le_selfAdjoint hH_sa hH_ge (le_of_lt ht)
  calc
    ‖NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)‖
        ≤ ‖NormedSpace.exp ((-t) • H) * R‖ * ‖NormedSpace.exp ((-t) • H)‖ := norm_mul_le _ _
    _ ≤ (‖NormedSpace.exp ((-t) • H)‖ * ‖R‖) * ‖NormedSpace.exp ((-t) • H)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (Real.exp (-δ * t) * ‖R‖) * Real.exp (-δ * t) := by
        gcongr
    _ = ‖R‖ * (Real.exp (-δ * t) * Real.exp (-δ * t)) := by ring
    _ = ‖R‖ * Real.exp (-(2 * δ) * t) := by
        rw [← Real.exp_add]
        ring_nf

/-- The Lyapunov integral `lyapunovIntegral H R` solves the continuous-time operator Lyapunov
equation `H * Z + Z * H = R` whenever `H` is self-adjoint and bounded below by `δ • 1` with
`0 < δ`. -/
theorem lyapunovIntegral_spec {H R : E →L[ℂ] E} {δ : ℝ}
    (hδ : 0 < δ) (hH_sa : IsSelfAdjoint H) (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H) :
    H * lyapunovIntegral H R + lyapunovIntegral H R * H = R := by
  let f : ℝ → E →L[ℂ] E := fun t ↦ NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    integrableOn_exp_neg_smul_mul_exp_neg_smul hδ hH_sa hH_ge
  let L : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
    ContinuousLinearMap.mul ℝ (E →L[ℂ] E) H + (ContinuousLinearMap.mul ℝ (E →L[ℂ] E)).flip H
  have hL_apply : ∀ X : E →L[ℂ] E, L X = H * X + X * H := fun _ ↦ rfl
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (-(L (f t))) t := fun t _ ↦ by
    have hleft : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • H) * R)
        (-(H * NormedSpace.exp ((-t) • H)) * R) t :=
      (hasDerivAt_exp_neg_smul_left H t).mul_const R
    have hmul := hleft.mul (hasDerivAt_exp_neg_smul_right H t)
    convert hmul using 1
    simp only [hL_apply, f, neg_mul, mul_neg, neg_add_rev, mul_assoc]
    abel
  have hf'_int : IntegrableOn (fun t : ℝ ↦ -(L (f t))) (Set.Ioi 0) :=
    (L.integrable_comp hf_int).neg
  have hf_tendsto : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ ‖R‖ * Real.exp (-(2 * δ) * t))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hnorm := norm_exp_neg_smul_le_of_le_selfAdjoint hH_sa hH_ge ht
      calc
        ‖f t‖ ≤ ‖NormedSpace.exp ((-t) • H) * R‖ * ‖NormedSpace.exp ((-t) • H)‖ := norm_mul_le _ _
        _ ≤ (‖NormedSpace.exp ((-t) • H)‖ * ‖R‖) * ‖NormedSpace.exp ((-t) • H)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (Real.exp (-δ * t) * ‖R‖) * Real.exp (-δ * t) := by gcongr
        _ = ‖R‖ * (Real.exp (-δ * t) * Real.exp (-δ * t)) := by ring
        _ = ‖R‖ * Real.exp (-(2 * δ) * t) := by
            rw [← Real.exp_add]
            ring_nf
    · have hlin : Tendsto (fun t : ℝ ↦ -(2 * δ) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖R‖
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hf_deriv hf'_int hf_tendsto
  have hf0 : f 0 = R := by simp [f]
  rw [hf0, zero_sub, integral_neg, L.integral_comp_comm hf_int] at hftc
  have hneg : L (lyapunovIntegral H R) = R := neg_inj.mp hftc
  simpa [hL_apply] using hneg

/-- Uniqueness of the solution to `H * Z + Z * H = R` when `H` is self-adjoint and bounded below
by `δ • 1` with `0 < δ`. -/
theorem lyapunov_unique {H R Z : E →L[ℂ] E} {δ : ℝ}
    (hδ : 0 < δ) (hH_sa : IsSelfAdjoint H) (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H)
    (hZ : H * Z + Z * H = R) :
    Z = lyapunovIntegral H R := by
  let W : E →L[ℂ] E := Z - lyapunovIntegral H R
  have hW_eq : H ∘L W + W ∘L H = 0 := by
    have hspec := lyapunovIntegral_spec (R := R) hδ hH_sa hH_ge
    change H * W + W * H = 0
    simp only [W, mul_sub, sub_mul]
    rw [sub_add_sub_comm, hZ, hspec, sub_self]
  have hquad : ∀ x : E, δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ :=
    re_inner_ge_of_algebraMap_le hH_ge
  have hbound := add_mul_norm_le_norm_comp_add_comp hquad hquad W
  rw [hW_eq, norm_zero] at hbound
  have hW_norm : ‖W‖ = 0 := by nlinarith [norm_nonneg W]
  exact sub_eq_zero.mp (norm_eq_zero.mp hW_norm)

/-- Self-adjointness of `lyapunovIntegral H R` when `H` and `R` are self-adjoint. -/
theorem isSelfAdjoint_lyapunovIntegral {H R : E →L[ℂ] E} {δ : ℝ}
    (_hδ : 0 < δ) (hH_sa : IsSelfAdjoint H) (_hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H)
    (hR_sa : IsSelfAdjoint R) :
    IsSelfAdjoint (lyapunovIntegral H R) := by
  rw [IsSelfAdjoint]
  calc
    star (lyapunovIntegral H R)
        = (starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)) (lyapunovIntegral H R) := rfl
    _ = ∫ t in Set.Ioi (0 : ℝ),
          (starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E))
            (NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)) :=
        ((starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)).integral_comp_comm _).symm
    _ = lyapunovIntegral H R := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [starL'_apply, star_mul, mul_assoc, hR_sa.star_eq,
          (isSelfAdjoint_exp_neg_smul hH_sa t).star_eq]

/-- Positivity preservation: if `0 ≤ R` in the Loewner order, then `0 ≤ lyapunovIntegral H R`. -/
theorem lyapunovIntegral_nonneg {H R : E →L[ℂ] E} {δ : ℝ}
    (hδ : 0 < δ) (hH_sa : IsSelfAdjoint H) (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H)
    (hR_nonneg : 0 ≤ R) :
    0 ≤ lyapunovIntegral H R := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  have hR_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hR_nonneg
  refine ⟨isSelfAdjoint_lyapunovIntegral hδ hH_sa hH_ge hR_pos.isSelfAdjoint, fun x ↦ ?_⟩
  let φ : (E →L[ℂ] E) →L[ℝ] ℝ :=
    RCLike.reCLM.comp (((innerSL ℂ x).restrictScalars ℝ).comp ((apply ℂ E x).restrictScalars ℝ))
  have hφ_apply : ∀ A : E →L[ℂ] E, φ A = RCLike.re ⟪A x, x⟫_ℂ := fun A ↦ by
    simp only [φ, comp_apply, RCLike.reCLM_apply]
    exact inner_re_symm x (A x)
  have hf_int := integrableOn_exp_neg_smul_mul_exp_neg_smul (R := R) hδ hH_sa hH_ge
  have hcomm : RCLike.re ⟪lyapunovIntegral H R x, x⟫_ℂ =
      ∫ t in Set.Ioi (0 : ℝ),
        φ (NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)) := by
    rw [← hφ_apply, lyapunovIntegral, φ.integral_comp_comm hf_int]
  rw [reApplyInnerSelf, hcomm]
  refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
  rw [hφ_apply]
  let y : E := NormedSpace.exp ((-t) • H) x
  have hadj : star (NormedSpace.exp ((-t) • H)) = NormedSpace.exp ((-t) • H) :=
    (isSelfAdjoint_exp_neg_smul hH_sa t).star_eq
  have hinner :
      ⟪(NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)) x, x⟫_ℂ = ⟪R y, y⟫_ℂ := by
    calc
      ⟪(NormedSpace.exp ((-t) • H) * R * NormedSpace.exp ((-t) • H)) x, x⟫_ℂ
          = ⟪NormedSpace.exp ((-t) • H) (R y), x⟫_ℂ := by simp [y]
      _ = ⟪R y, star (NormedSpace.exp ((-t) • H)) x⟫_ℂ := (adjoint_inner_right _ _ _).symm
      _ = ⟪R y, y⟫_ℂ := by rw [hadj]
  rw [hinner]
  exact hR_pos.re_inner_nonneg_left y

/-- Lyapunov comparison principle: if `Z` is self-adjoint and `H * Z + Z * H ≤ 0`, then `Z ≤ 0`. -/
theorem nonpos_of_isSelfAdjoint_of_lyapunov_nonpos {H Z : E →L[ℂ] E} {δ : ℝ}
    (hδ : 0 < δ) (hH_sa : IsSelfAdjoint H) (hH_ge : algebraMap ℝ (E →L[ℂ] E) δ ≤ H)
    (_hZ_sa : IsSelfAdjoint Z) (hHZ : H * Z + Z * H ≤ 0) :
    Z ≤ 0 := by
  let R : E →L[ℂ] E := -(H * Z + Z * H)
  have hR_nonneg : 0 ≤ R := neg_nonneg.mpr hHZ
  have hnegZ : H * (-Z) + (-Z) * H = R := by
    simp only [R, mul_neg, neg_mul, neg_add_rev, add_comm]
  have heq : -Z = lyapunovIntegral H R := lyapunov_unique hδ hH_sa hH_ge hnegZ
  have hnonneg : 0 ≤ -Z := heq ▸ lyapunovIntegral_nonneg hδ hH_sa hH_ge hR_nonneg
  exact neg_nonneg.mp hnonneg

end ContinuousLinearMap
