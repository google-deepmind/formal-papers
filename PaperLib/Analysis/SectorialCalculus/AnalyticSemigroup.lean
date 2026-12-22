module

public import PaperLib.Analysis.SectorialCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Semigroups.Resolvent.Complex
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Identity
import TauCeti.Analysis.Semigroups.PhaseShift
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Analytic Semigroups and Sectorial Generators

This module establishes the theory of bounded analytic extensions of complex-linear
$C_0$-semigroups on complex Banach spaces `X` and proves the backward direction of the sectorial
characterization: a bounded analytic extension on $\Sigma_\alpha$ ($0 < \alpha < \pi/2$) forces
the negative infinitesimal generator $-G$ to be sectorial of angle $\pi/2 - \alpha$.

## Main declarations

- `TauCeti.Semigroups.StronglyContinuousSemigroup`:
  `resolvent_neg_complexGenerator_apply_eq_neg_integral` and
  `isSectorialOfAngle_neg_complexGenerator_pi_div_two` (negated Laplace resolvent and sectoriality
  of angle $\pi/2$ for bounded complex-linear $C_0$-semigroups).
- `IsBoundedAnalyticExtension`, `isBoundedAnalyticExtension_iff`, accessors (`pos`,
  `differentiableOn`, `eq_complexLinearOperator_of_pos`, `exists_norm_le`, `mono`),
  `deriv_T_ext_apply_eq`, `eq_of_mem_openSector`, `comp_eq_add`, `iteratedDeriv_T_ext_apply_eq`,
  `apply_mem_neg_complexGenerator_domainPow`, `neg_complexGenerator_pow_apply_eq_iteratedDeriv`,
  and `pow_neg_complexGenerator_smul_eq_iteratedDeriv`.
- `isSectorialOfAngle_neg_complexGenerator_of_isBoundedAnalyticExtension` and
  `isSectorialOfAngle_neg_complexGenerator_of_forall_isBoundedAnalyticExtension` (backward
  direction of `prop:AnalyticSemigroup` via Cauchy contour rotation of the Laplace integral).
- Positive and negative non-vacuity witnesses: `diagDecayExt`, `diagDecaySemigroup`,
  `isComplexLinear_diagDecaySemigroup`, `isBoundedAnalyticExtension_diagDecaySemigroup`,
  `hasGrowthBound_diagDecaySemigroup`, `isSectorialOfAngle_diagDecaySemigroup`,
  `unitaryPhaseSemigroup`, `isComplexLinear_unitaryPhaseSemigroup`,
  `hasGrowthBound_unitaryPhaseSemigroup`, `isSectorialOfAngle_unitaryPhaseSemigroup_pi_div_two`,
  `not_isSectorialOfAngle_unitaryPhaseSemigroup`, and
  `not_isBoundedAnalyticExtension_unitaryPhaseSemigroup`.

## References

* Anna Muranova, *$m$-sectorial discrete Laplacians and recurrence of complex-weighted graphs*,
  arXiv:2606.16554 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal Real

/-! ### Private geometry, Cauchy-contour, and integral helpers -/

section PrivateHelpers

private lemma notMem_closedSector_pi_div_two_iff {z : ℂ} :
    z ∉ Complex.closedSector (Real.pi / 2) ↔ z.re < 0 := by
  rw [Complex.mem_closedSector_iff, not_or, not_le]
  refine ⟨fun ⟨hz0, harg⟩ ↦ ?_, fun hre ↦ ⟨fun h ↦ by simp [h] at hre, ?_⟩⟩
  · have hcos : Real.cos z.arg < 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt harg
        (lt_of_le_of_lt (Complex.abs_arg_le_pi z) (by linarith [Real.pi_pos]))
    rw [← Complex.norm_mul_cos_arg z]; exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz0) hcos
  · by_contra hle; push Not at hle
    have hcos : 0 ≤ Real.cos z.arg := by
      rw [← Real.cos_abs]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], hle⟩
    linarith [mul_nonneg (norm_nonneg z) hcos, Complex.norm_mul_cos_arg z]

private lemma re_pos_of_mem_openSector {α : ℝ} (hα : α ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector α) : 0 < z.re := by
  obtain ⟨hz0, hzarg⟩ := Complex.mem_openSector_iff.mp hz
  have hcos : 0 < Real.cos z.arg := by
    rw [← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], hzarg.trans_le hα⟩
  rw [← Complex.norm_mul_cos_arg z]; exact mul_pos (norm_pos_iff.mpr hz0) hcos

private lemma add_mem_openSector {α : ℝ} (hα : α ≤ Real.pi / 2)
    {z w : ℂ} (hz : z ∈ Complex.openSector α) (hw : w ∈ Complex.openSector α) :
    z + w ∈ Complex.openSector α := by
  have hsum_re : 0 < (z + w).re := by
    simpa [Complex.add_re] using
      add_pos (re_pos_of_mem_openSector hα hz) (re_pos_of_mem_openSector hα hw)
  rw [Complex.mem_openSector_iff]; refine ⟨fun h ↦ by simp [h] at hsum_re, ?_⟩
  rcases hα.eq_or_lt with rfl | hα_lt
  · exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hsum_re)
  · have hα0 : 0 < α := lt_of_le_of_lt (abs_nonneg z.arg) (Complex.mem_openSector_iff.mp hz).2
    have htan_eq : ∀ u : ℂ, 0 < u.re → |u.im| / u.re = Real.tan |u.arg| := fun u hure ↦ by
      have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hure
      have harg_lt : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hure)
      have hsin_abs : |Real.sin u.arg| = Real.sin |u.arg| := by
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg u.arg)
          (by linarith [Real.pi_pos, harg_lt])
        rcases le_or_gt 0 u.arg with h | h
        · rw [abs_of_nonneg h] at hsn ⊢; exact abs_of_nonneg hsn
        · rw [abs_of_neg h, Real.sin_neg] at hsn ⊢; exact abs_of_nonpos (by linarith)
      rw [← Complex.norm_mul_sin_arg u, ← Complex.norm_mul_cos_arg u, abs_mul, abs_norm,
        mul_div_mul_left _ _ (norm_pos_iff.mpr hu0).ne', hsin_abs, Real.tan_eq_sin_div_cos,
        Real.cos_abs]
    have htan_lt : ∀ u ∈ Complex.openSector α, |u.im| < Real.tan α * u.re := fun u hu ↦ by
      have hure : 0 < u.re := re_pos_of_mem_openSector hα_lt.le hu
      obtain ⟨_, huarg⟩ := Complex.mem_openSector_iff.mp hu
      rw [← div_lt_iff₀ hure, htan_eq u hure]
      exact Real.strictMonoOn_tan
        ⟨by linarith [abs_nonneg u.arg, Real.pi_pos], huarg.trans hα_lt⟩
        ⟨by linarith [Real.pi_pos, hα0], hα_lt⟩ huarg
    have htan_sum : Real.tan |(z + w).arg| < Real.tan α := by
      rw [← htan_eq (z + w) hsum_re, div_lt_iff₀ hsum_re, Complex.add_im, Complex.add_re,
        mul_add]
      exact (abs_add_le z.im w.im).trans_lt (add_lt_add (htan_lt z hz) (htan_lt w hw))
    exact (Real.strictMonoOn_tan.lt_iff_lt
      ⟨by linarith [abs_nonneg (z + w).arg, Real.pi_pos],
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hsum_re)⟩
      ⟨by linarith [Real.pi_pos, hα0], hα_lt⟩).mp htan_sum

private lemma polar_sector_cauchy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hg : ∀ r ∈ [[r₁, r₂]], ∀ φ ∈ [[a, b]],
      DifferentiableAt ℂ g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) :
    (∫ t in r₁..r₂, Complex.exp ((a : ℂ) * Complex.I) • g (Complex.sectorRay a t)) -
      (∫ t in r₁..r₂, Complex.exp ((b : ℂ) * Complex.I) • g (Complex.sectorRay b t)) +
      (∫ φ in a..b, (Complex.I * (r₂ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) •
        g ((r₂ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) -
      (∫ φ in a..b, (Complex.I * (r₁ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) •
        g ((r₁ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) = 0 := by
  let h : ℂ → E := fun ζ ↦ Complex.exp ζ • g (Complex.exp ζ)
  have hh_diff : DifferentiableOn ℂ h ([[Real.log r₁, Real.log r₂]] ×ℂ [[a, b]]) := by
    intro ζ hζ
    have hre : Real.exp ζ.re ∈ [[r₁, r₂]] := by
      have hm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : Real.log x ≤ ζ.re)
          (h2 : ζ.re ≤ Real.log y) : x ≤ Real.exp ζ.re ∧ Real.exp ζ.re ≤ y :=
        ⟨by simpa [Real.exp_log hx] using Real.exp_le_exp.mpr h1,
         by simpa [Real.exp_log hy] using Real.exp_le_exp.mpr h2⟩
      exact Set.mem_uIcc.mpr ((Set.mem_uIcc.mp hζ.1).imp
        (fun h ↦ hm hr₁ hr₂ h.1 h.2) (fun h ↦ hm hr₂ hr₁ h.1 h.2))
    have hexp_eq : Complex.exp ζ =
        ((Real.exp ζ.re : ℝ) : ℂ) * Complex.exp ((ζ.im : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im ζ]
      rw [Complex.exp_add, Complex.ofReal_exp]
    exact (Complex.differentiableAt_exp.smul
      ((by rw [hexp_eq]; exact hg (Real.exp ζ.re) hre ζ.im hζ.2 :
        DifferentiableAt ℂ g (Complex.exp ζ)).comp ζ
          Complex.differentiableAt_exp)).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
    (⟨Real.log r₁, a⟩ : ℂ) (⟨Real.log r₂, b⟩ : ℂ) hh_diff
  have hside (γ : ℝ) :
      (∫ s in Real.log r₁..Real.log r₂, h ((s : ℂ) + (γ : ℂ) * Complex.I)) =
      ∫ t in r₁..r₂, Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t) := by
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Real.exp) (f' := Real.exp)
      (g := fun t : ℝ ↦ Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t))
      (a := Real.log r₁) (b := Real.log r₂) Real.continuous_exp.continuousOn
      (fun s _ ↦ Real.hasDerivAt_exp s) (fun s _ ↦ (Real.exp_pos s).le)
    rw [Real.exp_log hr₁, Real.exp_log hr₂] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [h, Function.comp_apply]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.sectorRay_def, ← Complex.real_smul,
      smul_assoc]
  have harc {r : ℝ} (hr : 0 < r) :
      Complex.I • (∫ φ in a..b, h ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)) =
      ∫ φ in a..b, (Complex.I * (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) •
        g ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    dsimp only [h]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, smul_smul, mul_assoc]
  simpa only [hside a, hside b, harc hr₂, harc hr₁] using hrect

private lemma frequently_eq_of_eq_on_unit_ray {E : Type*}
    {u : ℂ} (hu : ‖u‖ = 1) {f g : ℂ → E}
    (hfg : ∀ t : ℝ, 0 < t → f ((t : ℂ) * u) = g ((t : ℂ) * u)) :
    ∃ᶠ z in 𝓝[≠] u, f z = g z := by
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨V, hV, huV, hVU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV u huV
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  refine ⟨(((1 + δ / 2 : ℝ) : ℂ) * u), hVU ⟨hball ?_, fun h ↦ ?_⟩,
    hfg (1 + δ / 2) (by linarith)⟩
  · rw [Metric.mem_ball, Complex.dist_eq,
      show (((1 + δ / 2 : ℝ) : ℂ) * u) - u = ((δ / 2 : ℝ) : ℂ) * u by push_cast; ring,
      norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · have h1 := mul_right_cancel₀ hu0 (by simpa using h : ((1 + δ / 2 : ℝ) : ℂ) * u = 1 * u)
    have h2 := congrArg Complex.re h1; simp at h2; linarith

end PrivateHelpers

/-! ### Bounded $C_0$-semigroups have negative generator sectorial of angle $\pi/2$ -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section BoundedGeneratorSectorial

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- For a bounded complex-linear $C_0$-semigroup $S$ with growth bound $(0, M)$, the resolvent of
its negative complex generator $-G$ outside $\overline{\Sigma}_{\pi/2}$ equals the negated Laplace
integral $-\int_0^\infty e^{z t} S(t) x \,\mathrm{d}t$. -/
theorem resolvent_neg_complexGenerator_apply_eq_neg_integral
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) {z : ℂ} (hz : z ∉ Complex.closedSector (Real.pi / 2)) (x : X) :
    (-S.complexGenerator hS).resolvent z x =
      -∫ t in Set.Ioi (0 : ℝ), Complex.exp (z * (t : ℂ)) • S.realOperator t x := by
  have hzre : 0 < (-z).re := by
    rw [Complex.neg_re, neg_pos]; exact notMem_closedSector_pi_div_two_iff.mp hz
  have hmem : -z ∈ (S.complexGenerator hS).continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb hzre
  have hneg : (-S.complexGenerator hS).resolvent z = -(S.complexGenerator hS).resolvent (-z) := by
    simpa only [neg_neg] using LinearPMap.resolvent_neg hmem
  rw [hneg, _root_.neg_apply,
    S.resolvent_complexGenerator_apply hS hb hzre x]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [neg_mul, neg_neg]

/-- The negative complex generator of any bounded complex-linear $C_0$-semigroup is sectorial of
angle $\pi / 2$. -/
theorem isSectorialOfAngle_neg_complexGenerator_pi_div_two
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) :
    (-S.complexGenerator hS).IsSectorialOfAngle (Real.pi / 2) := by
  have hres_of_re :
      ∀ z : ℂ, z.re < 0 → z ∈ (-S.complexGenerator hS).continuousResolventSet := by
    intro z hz
    have hmem : -z ∈ (S.complexGenerator hS).continuousResolventSet :=
      S.mem_continuousResolventSet_complexGenerator hS hb (by simpa [Complex.neg_re] using hz)
    simpa only [neg_neg] using LinearPMap.mem_continuousResolventSet_neg_iff.mpr hmem
  rw [LinearPMap.isSectorialOfAngle_iff]
  refine ⟨by positivity, by linarith [Real.pi_pos],
    LinearPMap.isClosed_of_mem_continuousResolventSet (hres_of_re (-1) (by simp)),
    by simpa only [LinearPMap.neg_domain, S.complexGenerator_domain hS] using
      S.dense_complexDomain hS,
    fun z hz ↦ by
      by_contra hnot
      exact ((LinearPMap.mem_spectrum_iff _ z).mp hz)
        (hres_of_re z (notMem_closedSector_pi_div_two_iff.mp hnot)),
    fun θ hθ_lo hθ_hi ↦ ?_⟩
  have hcos_neg : Real.cos θ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ_lo (by linarith [Real.pi_pos])
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  refine ⟨M / (-Real.cos θ), div_pos hM_pos (neg_pos.mpr hcos_neg), fun z hz ↦ ?_⟩
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz; obtain ⟨hz0, harg⟩ := hz
  have hcos_le : Real.cos z.arg ≤ Real.cos θ := by
    rw [← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (Complex.abs_arg_le_pi z) harg.le
  have hre_neg : 0 < (-z).re := by
    rw [Complex.neg_re, neg_pos, ← Complex.norm_mul_cos_arg z]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz0) (lt_of_le_of_lt hcos_le hcos_neg)
  have hnorm_res : ‖(-S.complexGenerator hS).resolvent z‖ ≤ M / (-z).re := by
    rw [show (-S.complexGenerator hS).resolvent z = -(S.complexGenerator hS).resolvent (-z) by
      simpa only [neg_neg] using LinearPMap.resolvent_neg
        (S.mem_continuousResolventSet_complexGenerator hS hb hre_neg), norm_neg]
    simpa only [sub_zero] using S.norm_resolvent_complexGenerator_le hS hb hre_neg
  have hre_lb : (-Real.cos θ) * ‖z‖ ≤ (-z).re := by
    rw [Complex.neg_re, ← Complex.norm_mul_cos_arg z]; nlinarith [norm_nonneg z]
  rw [norm_smul]
  calc ‖z‖ * ‖(-S.complexGenerator hS).resolvent z‖
      ≤ ‖z‖ * (M / (-z).re) := mul_le_mul_of_nonneg_left hnorm_res (norm_nonneg z)
    _ ≤ ‖z‖ * (M / ((-Real.cos θ) * ‖z‖)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hM_pos.le
          (mul_pos (neg_pos.mpr hcos_neg) (norm_pos_iff.mpr hz0)) hre_lb) (norm_nonneg z)
    _ = M / (-Real.cos θ) := by field_simp [(norm_pos_iff.mpr hz0).ne', (neg_pos.mpr hcos_neg).ne']

end BoundedGeneratorSectorial

/-! ### Bounded analytic extensions on complex sectors -/

section BoundedAnalyticExtension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A family `T_ext : ℂ → X →L[ℂ] X` of bounded complex-linear operators is a *bounded
analytic extension* of a complex-linear $C_0$-semigroup `S` on the open sector $\Sigma_\alpha$
($\alpha > 0$) if `T_ext` is holomorphic on $\Sigma_\alpha$, agrees with `S` on $(0, \infty)$, and
is uniformly bounded in operator norm on $\Sigma_\alpha$. -/
def IsBoundedAnalyticExtension (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (α : ℝ) (T_ext : ℂ → X →L[ℂ] X) : Prop :=
  0 < α ∧ DifferentiableOn ℂ T_ext (Complex.openSector α) ∧
    (∀ t : ℝ, 0 < t → T_ext t = S.complexLinearOperator hS t.toNNReal) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.openSector α, ‖T_ext z‖ ≤ M

@[simp, grind =]
lemma isBoundedAnalyticExtension_iff (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (α : ℝ) (T_ext : ℂ → X →L[ℂ] X) :
    S.IsBoundedAnalyticExtension hS α T_ext ↔
      0 < α ∧ DifferentiableOn ℂ T_ext (Complex.openSector α) ∧
        (∀ t : ℝ, 0 < t → T_ext t = S.complexLinearOperator hS t.toNNReal) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.openSector α, ‖T_ext z‖ ≤ M := Iff.rfl

namespace IsBoundedAnalyticExtension

variable {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {α : ℝ}
  {T_ext T₁ T₂ : ℂ → X →L[ℂ] X}

lemma pos (hT : S.IsBoundedAnalyticExtension hS α T_ext) : 0 < α := hT.1

lemma differentiableOn (hT : S.IsBoundedAnalyticExtension hS α T_ext) :
    DifferentiableOn ℂ T_ext (Complex.openSector α) := hT.2.1

lemma eq_complexLinearOperator_of_pos (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    {t : ℝ} (ht : 0 < t) : T_ext t = S.complexLinearOperator hS t.toNNReal :=
  hT.2.2.1 t ht

lemma exists_norm_le (hT : S.IsBoundedAnalyticExtension hS α T_ext) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.openSector α, ‖T_ext z‖ ≤ M := hT.2.2.2

lemma mono (hT : S.IsBoundedAnalyticExtension hS α T_ext) {β : ℝ} (hβ : 0 < β)
    (hβα : β ≤ α) : S.IsBoundedAnalyticExtension hS β T_ext :=
  ⟨hβ, hT.differentiableOn.mono (Complex.openSector_mono hβα), hT.2.2.1,
    let ⟨M, hM, hbound⟩ := hT.exists_norm_le
    ⟨M, hM, fun z hz ↦ hbound z (Complex.openSector_mono hβα hz)⟩⟩

/-- Pointwise evaluation commutes with differentiation of a bounded analytic semigroup extension. -/
theorem deriv_T_ext_apply_eq (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    {z : ℂ} (hz : z ∈ Complex.openSector α) (x : X) :
    deriv (fun ζ : ℂ ↦ T_ext ζ x) z = (deriv T_ext z) x := by
  have hclm := (hT.differentiableOn.differentiableAt
    ((Complex.isOpen_openSector α).mem_nhds hz)).hasDerivAt.clm_apply (hasDerivAt_const z x)
  rw [ContinuousLinearMap.map_zero, add_zero] at hclm; exact hclm.deriv

section Complete

variable [CompleteSpace X]

/-- Any two bounded analytic extensions of `S` on the same open sector $\Sigma_\alpha$ coincide on
$\Sigma_\alpha$. -/
theorem eq_of_mem_openSector (h₁ : S.IsBoundedAnalyticExtension hS α T₁)
    (h₂ : S.IsBoundedAnalyticExtension hS α T₂) {z : ℂ} (hz : z ∈ Complex.openSector α) :
    T₁ z = T₂ z :=
  AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (h₁.differentiableOn.analyticOnNhd (Complex.isOpen_openSector α))
    (h₂.differentiableOn.analyticOnNhd (Complex.isOpen_openSector α))
    (Complex.isPreconnected_openSector α)
    (by simpa using Complex.ofReal_mem_openSector zero_lt_one h₁.pos)
    (frequently_eq_of_eq_on_unit_ray (u := 1) norm_one fun t ht ↦ by
      rw [mul_one, h₁.eq_complexLinearOperator_of_pos ht,
        h₂.eq_complexLinearOperator_of_pos ht]) hz

/-- A bounded analytic extension on $\Sigma_\alpha$ ($\alpha \le \pi/2$) satisfies the complex
semigroup law $T(z) \circ T(w) = T(z + w)$ for all $z, w \in \Sigma_\alpha$. -/
theorem comp_eq_add (hT : S.IsBoundedAnalyticExtension hS α T_ext) (hα : α ≤ Real.pi / 2)
    {z w : ℂ} (hz : z ∈ Complex.openSector α) (hw : w ∈ Complex.openSector α) :
    (T_ext z).comp (T_ext w) = T_ext (z + w) := by
  have ha : AnalyticOnNhd ℂ T_ext (Complex.openSector α) :=
    hT.differentiableOn.analyticOnNhd (Complex.isOpen_openSector α)
  have h1 : (1 : ℂ) ∈ Complex.openSector α := by
    simpa using Complex.ofReal_mem_openSector zero_lt_one hT.pos
  have hstep1 : ∀ s : ℝ, 0 < s → ∀ u ∈ Complex.openSector α,
      (T_ext (s : ℂ)).comp (T_ext u) = T_ext ((s : ℂ) + u) := fun s hs u hu ↦ by
    have hs_mem : (s : ℂ) ∈ Complex.openSector α := Complex.ofReal_mem_openSector hs hT.pos
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (f := fun v ↦ (T_ext (s : ℂ)).comp (T_ext v)) (g := fun v ↦ T_ext ((s : ℂ) + v))
      (fun v hv ↦ ((ContinuousLinearMap.compL ℂ X X X (T_ext (s : ℂ))).analyticAt _).comp
        (ha v hv))
      (fun v hv ↦ (ha _ (add_mem_openSector hα hs_mem hv)).comp
        (analyticAt_const.add analyticAt_id))
      (Complex.isPreconnected_openSector α) h1
      (frequently_eq_of_eq_on_unit_ray (u := 1) norm_one fun t ht ↦ by
        rw [mul_one, show (s : ℂ) + (t : ℂ) = ((s + t : ℝ) : ℂ) by push_cast; rfl,
          hT.eq_complexLinearOperator_of_pos hs, hT.eq_complexLinearOperator_of_pos ht,
          hT.eq_complexLinearOperator_of_pos (add_pos hs ht),
          Real.toNNReal_add hs.le ht.le, S.complexLinearOperator_add hS]) hu
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (f := fun v ↦ (T_ext v).comp (T_ext w)) (g := fun v ↦ T_ext (v + w))
    (fun v hv ↦ (((ContinuousLinearMap.compL ℂ X X X).flip (T_ext w)).analyticAt _).comp
      (ha v hv))
    (fun v hv ↦ (ha (v + w) (add_mem_openSector hα hv hw)).comp
      (f := fun u : ℂ ↦ u + w) (analyticAt_id.add analyticAt_const))
    (Complex.isPreconnected_openSector α) h1
    (frequently_eq_of_eq_on_unit_ray (u := 1) norm_one fun s hs ↦ by
      rw [mul_one]; exact hstep1 s hs w hw) hz

/-- Pointwise evaluation commutes with iterated complex derivatives of a bounded analytic
semigroup extension. -/
theorem iteratedDeriv_T_ext_apply_eq (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (k : ℕ) {z : ℂ} (hz : z ∈ Complex.openSector α) (x : X) :
    iteratedDeriv k (fun ζ : ℂ ↦ T_ext ζ x) z = (iteratedDeriv k T_ext z) x := by
  have hdiff : ∀ n, DifferentiableOn ℂ (iteratedDeriv n T_ext) (Complex.openSector α) := by
    intro n; induction n with
    | zero => simpa only [iteratedDeriv_zero] using hT.differentiableOn
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv (Complex.isOpen_openSector α)
  induction k generalizing z with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      (by filter_upwards [(Complex.isOpen_openSector α).mem_nhds hz] with ζ hζ; exact ih hζ :
        iteratedDeriv k (fun ζ : ℂ ↦ T_ext ζ x) =ᶠ[𝓝 z]
          fun ζ : ℂ ↦ (iteratedDeriv k T_ext ζ) x).deriv_eq]
    have hclm := ((hdiff k).differentiableAt
      ((Complex.isOpen_openSector α).mem_nhds hz)).hasDerivAt.clm_apply (hasDerivAt_const z x)
    rw [ContinuousLinearMap.map_zero, add_zero] at hclm; exact hclm.deriv

private lemma apply_mem_neg_complexGenerator_domain_and_eq
    (hT : S.IsBoundedAnalyticExtension hS α T_ext) (hα : α ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector α) (x : X) :
    ∃ hmem : T_ext z x ∈ (-S.complexGenerator hS).domain,
      (-S.complexGenerator hS) ⟨T_ext z x, hmem⟩ = -deriv (fun ζ : ℂ ↦ T_ext ζ x) z := by
  have hd_C : HasDerivAt (fun ζ : ℂ ↦ T_ext ζ x) (deriv (fun ζ : ℂ ↦ T_ext ζ x) z)
      (z + ((0 : ℝ) : ℂ)) := by
    have hclm := (hT.differentiableOn.differentiableAt
      ((Complex.isOpen_openSector α).mem_nhds hz)).hasDerivAt.clm_apply (hasDerivAt_const z x)
    rw [ContinuousLinearMap.map_zero, add_zero, ← hT.deriv_T_ext_apply_eq hz x] at hclm
    simpa only [Complex.ofReal_zero, add_zero] using hclm
  have hd_R : HasDerivAt (fun t : ℝ ↦ T_ext (z + (t : ℂ)) x)
      (deriv (fun ζ : ℂ ↦ T_ext ζ x) z) 0 := by
    have hshift : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) (1 : ℂ) 0 := by
      simpa only [id_eq, Complex.ofReal_one] using
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add z
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hd_C.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hshift
  have horb : HasDerivWithinAt (fun t : ℝ ↦ S.realOperator t (T_ext z x))
      (deriv (fun ζ : ℂ ↦ T_ext ζ x) z) (Set.Ici 0) 0 := by
    refine hd_R.hasDerivWithinAt.congr (fun t (ht : 0 ≤ t) ↦ ?_) (by simp)
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · rw [S.realOperator_def, ← S.complexLinearOperator_apply hS,
        ← hT.eq_complexLinearOperator_of_pos ht_pos, ← ContinuousLinearMap.comp_apply,
        hT.comp_eq_add hα (Complex.ofReal_mem_openSector ht_pos hT.pos) hz, add_comm]
  obtain ⟨hxdom, hgen⟩ := (S.realOperator_hasDerivWithinAt_zero_iff (T_ext z x) _).mp horb
  refine ⟨by simpa only [LinearPMap.neg_domain, S.complexGenerator_domain hS,
      S.mem_complexDomain_iff hS] using hxdom, ?_⟩
  rw [LinearPMap.neg_apply, S.complexGenerator_apply hS, hgen]

private lemma apply_mem_and_pow_eq_iteratedDeriv
    (hT : S.IsBoundedAnalyticExtension hS α T_ext) (hα : α ≤ Real.pi / 2) :
    ∀ (k : ℕ) {z : ℂ}, z ∈ Complex.openSector α → ∀ x : X,
      ∃ hmem : T_ext z x ∈ (-S.complexGenerator hS).domainPow k,
        (-S.complexGenerator hS).pow k ⟨T_ext z x, hmem⟩ =
          (-1 : ℂ) ^ k • iteratedDeriv k (fun ζ : ℂ ↦ T_ext ζ x) z := by
  intro k; induction k with
  | zero =>
    exact fun _ x ↦ ⟨by rw [LinearPMap.domainPow_zero]; exact Submodule.mem_top,
      by rw [LinearPMap.pow_zero_apply, pow_zero, one_smul, iteratedDeriv_zero]⟩
  | succ k ih =>
    intro z hz x
    obtain ⟨hmem1, hA1⟩ := hT.apply_mem_neg_complexGenerator_domain_and_eq hα hz x
    let w : ℂ := ((1 / 2 : ℝ) : ℂ) * z
    have hw : w ∈ Complex.openSector α :=
      (Complex.ofReal_mul_mem_openSector_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hz
    have hww : w + w = z := by dsimp only [w]; push_cast; ring
    have hda {u : ℂ} (hu : u ∈ Complex.openSector α) :
        HasDerivAt (fun ζ : ℂ ↦ T_ext ζ x) ((deriv T_ext u) x) u := by
      have h := (hT.differentiableOn.differentiableAt
        ((Complex.isOpen_openSector α).mem_nhds hu)).hasDerivAt.clm_apply (hasDerivAt_const u x)
      rwa [ContinuousLinearMap.map_zero, add_zero] at h
    let y : X := (deriv T_ext w) x
    have hTy_eq {ζ : ℂ} (hζ : ζ ∈ Complex.openSector α) :
        T_ext ζ y = deriv (fun u : ℂ ↦ T_ext u x) (ζ + w) := by
      have hzw := add_mem_openSector hα hζ hw
      have hcomp := ((T_ext ζ).hasFDerivAt.comp_hasDerivAt w (hda hw)).congr_of_eventuallyEq (by
        filter_upwards [(Complex.isOpen_openSector α).mem_nhds hw] with u hu
        rw [Function.comp_apply, ← ContinuousLinearMap.comp_apply, hT.comp_eq_add hα hζ hu])
      have hshift := (hda hzw).comp_const_add ζ w
      rw [← hT.deriv_T_ext_apply_eq hzw x] at hshift
      exact hcomp.unique hshift
    have hderiv_eq : deriv (fun ζ : ℂ ↦ T_ext ζ x) z = T_ext w y := by rw [hTy_eq hw, hww]
    obtain ⟨hmem_wy, hpow_wy⟩ := ih hw y
    have hmem_succ : T_ext z x ∈ (-S.complexGenerator hS).domainPow (k + 1) := by
      rw [LinearPMap.mem_domainPow_succ]; refine ⟨hmem1, ?_⟩
      rw [hA1, hderiv_eq]; exact ((-S.complexGenerator hS).domainPow k).neg_mem hmem_wy
    refine ⟨hmem_succ, ?_⟩
    rw [LinearPMap.pow_succ_apply, show (⟨(-S.complexGenerator hS) ⟨T_ext z x,
        LinearPMap.domainPow_succ_le_domain _ k hmem_succ⟩,
        LinearPMap.apply_mem_domainPow hmem_succ⟩ : ((-S.complexGenerator hS).pow k).domain) =
        -⟨T_ext w y, hmem_wy⟩ from Subtype.ext (by
          change (-S.complexGenerator hS) ⟨T_ext z x, hmem1⟩ = -(T_ext w y)
          rw [hA1, hderiv_eq]),
      LinearPMap.map_neg, hpow_wy,
      (by filter_upwards [(Complex.isOpen_openSector α).mem_nhds hw] with ζ hζ
          exact hTy_eq hζ : (fun ζ : ℂ ↦ T_ext ζ y) =ᶠ[𝓝 w]
            fun ζ : ℂ ↦ deriv (fun u : ℂ ↦ T_ext u x) (ζ + w)).iteratedDeriv_eq k,
      iteratedDeriv_comp_add_const, ← iteratedDeriv_succ']
    dsimp only; rw [hww, pow_succ', neg_one_mul, neg_smul]

/-- For a bounded analytic extension `T_ext` on $\Sigma_\alpha$ ($\alpha \le \pi/2$), every
$T_{\mathrm{ext}}(z) x$ lies in every iterated domain $D((-G)^k)$ of the negative complex
generator. -/
theorem apply_mem_neg_complexGenerator_domainPow
    (hT : S.IsBoundedAnalyticExtension hS α T_ext) (hα : α ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector α) (k : ℕ) (x : X) :
    T_ext z x ∈ (-S.complexGenerator hS).domainPow k :=
  (hT.apply_mem_and_pow_eq_iteratedDeriv hα k hz x).1

/-- For a bounded analytic extension `T_ext` on $\Sigma_\alpha$ ($\alpha \le \pi/2$), the $k$-th
power of the negative complex generator applied to $T_{\mathrm{ext}}(z) x$ equals
$(-1)^k \frac{\mathrm{d}^k}{\mathrm{d}z^k} (T_{\mathrm{ext}}(z) x)$. -/
theorem neg_complexGenerator_pow_apply_eq_iteratedDeriv
    (hT : S.IsBoundedAnalyticExtension hS α T_ext) (hα : α ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector α) (k : ℕ) (x : X) :
    (-S.complexGenerator hS).pow k
        ⟨T_ext z x, hT.apply_mem_neg_complexGenerator_domainPow hα hz k x⟩ =
      (-1 : ℂ) ^ k • iteratedDeriv k (fun ζ : ℂ ↦ T_ext ζ x) z :=
  (hT.apply_mem_and_pow_eq_iteratedDeriv hα k hz x).2

/-- Scaled power identity $z^k (-G)^k T_{\mathrm{ext}}(z) x = (-z)^k T_{\mathrm{ext}}^{(k)}(z) x$
for a bounded analytic semigroup extension. -/
theorem pow_neg_complexGenerator_smul_eq_iteratedDeriv
    (hT : S.IsBoundedAnalyticExtension hS α T_ext) (hα : α ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ Complex.openSector α) (k : ℕ) (x : X) :
    z ^ k • (-S.complexGenerator hS).pow k
        ⟨T_ext z x, hT.apply_mem_neg_complexGenerator_domainPow hα hz k x⟩ =
      (-z) ^ k • iteratedDeriv k (fun ζ : ℂ ↦ T_ext ζ x) z := by
  rw [hT.neg_complexGenerator_pow_apply_eq_iteratedDeriv hα hz k x, smul_smul, ← mul_pow,
    mul_neg_one]

end Complete

end IsBoundedAnalyticExtension

end BoundedAnalyticExtension

section BackwardDirection

private lemma continuous_sectorRay (γ : ℝ) : Continuous (Complex.sectorRay γ) := by
  rw [show Complex.sectorRay γ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((γ : ℂ) * Complex.I)
    from funext (Complex.sectorRay_def γ)]; fun_prop

private lemma re_mul_sectorRay (z : ℂ) (β t : ℝ) :
    (z * Complex.sectorRay β t).re = (z * Complex.exp ((β : ℂ) * Complex.I)).re * t := by
  rw [show z * Complex.sectorRay β t = (z * Complex.exp ((β : ℂ) * Complex.I)) * (t : ℂ) by
    rw [Complex.sectorRay_def]; ring]; simp [Complex.mul_re]

private lemma re_mul_exp_I_eq (z : ℂ) (β : ℝ) :
    (z * Complex.exp ((β : ℂ) * Complex.I)).re = ‖z‖ * Real.cos (z.arg + β) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, Real.cos_add]
  ring

private abbrev rotHalfPlane (β : ℝ) : Set ℂ :=
  {z : ℂ | (z * Complex.exp ((β : ℂ) * Complex.I)).re < 0}

private lemma isPreconnected_rotHalfPlane (β : ℝ) : IsPreconnected (rotHalfPlane β) := by
  refine Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ ?_
  change (((a : ℂ) * z + (b : ℂ) * w) * Complex.exp ((β : ℂ) * Complex.I)).re < 0
  have hlin : (((a : ℂ) * z + (b : ℂ) * w) * Complex.exp ((β : ℂ) * Complex.I)).re =
      a * (z * Complex.exp ((β : ℂ) * Complex.I)).re +
        b * (w * Complex.exp ((β : ℂ) * Complex.I)).re := by
    rw [add_mul, mul_assoc, mul_assoc, Complex.add_re]; simp [Complex.mul_re]
  rw [hlin]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [show b = 1 by linarith]; simpa using hw
  · nlinarith [mul_neg_of_pos_of_neg ha' hz, mul_nonpos_of_nonneg_of_nonpos hb hw.le]

private lemma tendsto_intervalIntegral_to_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Set.Ioi (0 : ℝ))) :
    Tendsto (fun n : ℕ ↦ ∫ t in ((n + 1 : ℝ)⁻¹)..((n + 1 : ℝ)), f t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) := by
  have hrew (n : ℕ) : (∫ t in ((n + 1 : ℝ)⁻¹)..((n + 1 : ℝ)), f t) =
      ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ))).indicator f t := by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [intervalIntegral.integral_of_le ((inv_le_one_of_one_le₀ h1).trans h1),
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1; ext t; by_cases ht : t ∈ Set.Ioc ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ))
    · simp [Set.indicator_of_mem ht,
        Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from lt_trans (by positivity) ht.1)]
    · simp [Set.indicator_apply, ht]
  simp_rw [hrew]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (Eventually.of_forall fun n ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Ioc ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ)) <;> simp [ht]) hf.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt t⁻¹; obtain ⟨N₂, hN₂⟩ := exists_nat_gt t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
  have h1 : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
  have h2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
  exact (Set.indicator_of_mem (s := Set.Ioc ((n + 1 : ℝ)⁻¹) ((n + 1 : ℝ)))
    ⟨(inv_lt_comm₀ ht (by positivity)).mp (by linarith), by linarith⟩ f).symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private abbrev rotLaplaceIntegrand (T_ext : ℂ → X →L[ℂ] X) (β : ℝ) (z : ℂ) (t : ℝ) :
    X →L[ℂ] X :=
  (Complex.exp (z * Complex.sectorRay β t) * Complex.exp ((β : ℂ) * Complex.I)) •
    T_ext (Complex.sectorRay β t)

private abbrev rotLaplaceOp (T_ext : ℂ → X →L[ℂ] X) (β : ℝ) (z : ℂ) : X →L[ℂ] X :=
  -∫ t in Set.Ioi (0 : ℝ), rotLaplaceIntegrand T_ext β z t

private lemma rotLaplaceIntegrand_norm_le {α M : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M)
    {β : ℝ} (hβ : |β| < α) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖rotLaplaceIntegrand T_ext β z t‖ ≤
      M * Real.exp ((z * Complex.exp ((β : ℂ) * Complex.I)).re * t) := by
  dsimp only [rotLaplaceIntegrand]
  rw [norm_smul, norm_mul, Complex.norm_exp, Complex.norm_exp_ofReal_mul_I, mul_one,
    re_mul_sectorRay, mul_comm M]
  exact mul_le_mul_of_nonneg_left
    (hbound _ (Complex.sectorRay_mem_openSector ht hβ)) (Real.exp_nonneg _)

private lemma rotLaplaceIntegrand_continuousOn {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {α : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hT : S.IsBoundedAnalyticExtension hS α T_ext) {β : ℝ} (hβ : |β| < α) (z : ℂ) :
    ContinuousOn (rotLaplaceIntegrand T_ext β z) (Set.Ioi (0 : ℝ)) :=
  ((Complex.continuous_exp.comp (continuous_const.mul (continuous_sectorRay β))).mul
    continuous_const).continuousOn.smul (hT.differentiableOn.continuousOn.comp
      (continuous_sectorRay β).continuousOn fun _ ht ↦ Complex.sectorRay_mem_openSector ht hβ)

private lemma integrableOn_rotLaplaceIntegrand {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {α M : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M)
    {β : ℝ} (hβ : |β| < α) {z : ℂ} (hz : z ∈ rotHalfPlane β) :
    IntegrableOn (rotLaplaceIntegrand T_ext β z) (Set.Ioi (0 : ℝ)) :=
  ((integrableOn_exp_mul_Ioi hz 0).const_mul M).mono'
    ((rotLaplaceIntegrand_continuousOn hT hβ z).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      rotLaplaceIntegrand_norm_le hbound hβ z ht)

private lemma norm_rotLaplaceOp_le {α M : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M)
    {β : ℝ} (hβ : |β| < α) {z : ℂ} (hz : z ∈ rotHalfPlane β) :
    ‖rotLaplaceOp T_ext β z‖ ≤ M / (-(z * Complex.exp ((β : ℂ) * Complex.I)).re) := by
  let a : ℝ := (z * Complex.exp ((β : ℂ) * Complex.I)).re
  dsimp only [rotLaplaceOp]; rw [norm_neg]
  calc ‖∫ t in Set.Ioi (0 : ℝ), rotLaplaceIntegrand T_ext β z t‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), M * Real.exp (a * t) :=
        norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hz 0).const_mul M)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
            rotLaplaceIntegrand_norm_le hbound hβ z ht)
    _ = M / (-a) := by
        have hlt : a < 0 := hz
        rw [integral_const_mul, integral_exp_mul_Ioi hlt 0, mul_zero, Real.exp_zero]
        field_simp [hlt.ne]

private lemma hasGrowthBound_of_isBoundedAnalyticExtension
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {α M : ℝ}
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M) :
    S.HasGrowthBound 0 (max 1 M) := by
  refine hasGrowthBound_of_bound (le_max_left 1 M) fun t ht ↦ ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [S.realOperator_zero]; exact ContinuousLinearMap.norm_id_le.trans (le_max_left 1 M)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [S.realOperator_def, ← S.complexLinearOperator_apply hS,
      ← hT.eq_complexLinearOperator_of_pos ht_pos]
    exact ((T_ext (t : ℂ)).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
      ((hbound _ (Complex.ofReal_mem_openSector ht_pos hT.pos)).trans (le_max_right 1 M))
      (norm_nonneg x)

private lemma differentiableOn_rotLaplaceOp {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} {α M : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hT : S.IsBoundedAnalyticExtension hS α T_ext) (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M) {β : ℝ} (hβ : |β| < α) :
    DifferentiableOn ℂ (rotLaplaceOp T_ext β) (rotHalfPlane β) := by
  intro z₀ hz₀
  let e : ℂ := Complex.exp ((β : ℂ) * Complex.I)
  let c : ℝ := -(z₀ * e).re; have hc : 0 < c := neg_pos.mpr hz₀
  let F' : ℂ → ℝ → X →L[ℂ] X := fun z t ↦
    (Complex.sectorRay β t * Complex.exp (z * Complex.sectorRay β t) * e) •
      T_ext (Complex.sectorRay β t)
  have hF'_cont : ContinuousOn (F' z₀) (Set.Ioi (0 : ℝ)) :=
    (((continuous_sectorRay β).mul (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_sectorRay β)))).mul continuous_const).continuousOn.smul
      (hT.differentiableOn.continuousOn.comp (continuous_sectorRay β).continuousOn
        fun _ ht ↦ Complex.sectorRay_mem_openSector ht hβ)
  have hdom : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ (c / 2),
        ‖F' z t‖ ≤ (4 * M / c) * Real.exp (-(c / 4) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    have hre_le : (z * e).re ≤ -(c / 2) := by
      have h1 : ((z - z₀) * e).re ≤ c / 2 := (Complex.re_le_norm _).trans <| by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - z₀‖ < c / 2).le
      rw [sub_mul, Complex.sub_re] at h1; dsimp only [c] at h1 ⊢; linarith
    have ht_exp : t * Real.exp (-(c / 4) * t) ≤ 4 / c := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
      linarith [Real.add_one_le_exp ((c / 4) * t)]
    dsimp only [F', e]
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_sectorRay β ht.le, Complex.norm_exp,
      Complex.norm_exp_ofReal_mul_I, mul_one, re_mul_sectorRay]
    calc t * Real.exp ((z * e).re * t) * ‖T_ext (Complex.sectorRay β t)‖
        ≤ t * Real.exp (-(c / 2) * t) * M := mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre_le ht.le)) ht.le)
            (hbound _ (Complex.sectorRay_mem_openSector ht hβ)) (norm_nonneg _)
            (mul_nonneg ht.le (Real.exp_nonneg _))
      _ = M * (t * Real.exp (-(c / 4) * t)) * Real.exp (-(c / 4) * t) := by
            rw [show -(c / 2) * t = -(c / 4) * t + -(c / 4) * t by ring, Real.exp_add]; ring
      _ ≤ (4 * M / c) * Real.exp (-(c / 4) * t) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_exp hM)
              (Real.exp_nonneg _)).trans_eq (by ring)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ z ∈ Metric.ball z₀ (c / 2),
        HasDerivAt (fun w ↦ rotLaplaceIntegrand T_ext β w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
    have h1 : HasDerivAt (fun w : ℂ ↦ w * Complex.sectorRay β t)
        (Complex.sectorRay β t) z := by
      simpa only [one_mul] using (hasDerivAt_id' z).mul_const (Complex.sectorRay β t)
    exact (by simpa only [Function.comp_def, mul_comm (Complex.exp (z * Complex.sectorRay β t))]
      using ((Complex.hasDerivAt_exp (z * Complex.sectorRay β t)).comp z h1).mul_const e
      : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * Complex.sectorRay β t) * e) _ z).smul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ (half_pos hc))
    (Eventually.of_forall fun z ↦
      (rotLaplaceIntegrand_continuousOn hT hβ z).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_rotLaplaceIntegrand hT hbound hβ hz₀)
    (hF'_cont.aestronglyMeasurable measurableSet_Ioi) hdom
    ((integrableOn_exp_mul_Ioi (by linarith : -(c / 4) < 0) 0).const_mul _)
    hdiff).2.neg.differentiableAt.differentiableWithinAt

section CompleteBackward

variable [CompleteSpace X]

private lemma rotLaplaceOp_eq_resolvent_neg_ofReal
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {α M : ℝ}
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (hα : α < Real.pi / 2) (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M)
    {β : ℝ} (hβ : |β| < α) {r : ℝ} (hr : 0 < r) :
    rotLaplaceOp T_ext β (-(r : ℂ)) = (-S.complexGenerator hS).resolvent (-(r : ℂ)) := by
  have hcosβ : 0 < Real.cos β := by
    rw [← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg β, Real.pi_pos], hβ.trans hα⟩
  have hmem0 : -(r : ℂ) ∈ rotHalfPlane 0 := by simp [rotHalfPlane, hr]
  have hmemβ : -(r : ℂ) ∈ rotHalfPlane β := by
    change ((-(r : ℂ)) * Complex.exp ((β : ℂ) * Complex.I)).re < 0
    have hre : ((-(r : ℂ)) * Complex.exp ((β : ℂ) * Complex.I)).re = -r * Real.cos β := by
      simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    rw [hre]; nlinarith
  have h0_eq_β :
      (∫ t in Set.Ioi (0 : ℝ), rotLaplaceIntegrand T_ext 0 (-(r : ℂ)) t) =
        ∫ t in Set.Ioi (0 : ℝ), rotLaplaceIntegrand T_ext β (-(r : ℂ)) t := by
    let F (γ : ℝ) := rotLaplaceIntegrand T_ext γ (-(r : ℂ))
    let g : ℂ → X →L[ℂ] X := fun w ↦ Complex.exp (-(r : ℂ) * w) • T_ext w
    let arc (ρ : ℝ) : X →L[ℂ] X := ∫ φ in (0 : ℝ)..β,
      (Complex.I * (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) •
        g ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    have hφ_le {φ : ℝ} (hφ : φ ∈ [[(0 : ℝ), β]]) : |φ| ≤ |β| := by
      rcases Set.mem_uIcc.mp hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self β)
      · rw [abs_of_nonpos h2]; linarith [(abs_le.mp (le_refl |β|)).1]
    have hsec_mem {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : |φ| ≤ |β|) :
        (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ Complex.openSector α := by
      simpa only [Complex.sectorRay_def] using
        Complex.sectorRay_mem_openSector hρ (hφ.trans_lt hβ)
    have hcauchy (n : ℕ) :
        (∫ t in ((n + 1 : ℝ)⁻¹)..((n + 1 : ℝ)), F 0 t) -
        (∫ t in ((n + 1 : ℝ)⁻¹)..((n + 1 : ℝ)), F β t) +
        arc (n + 1 : ℝ) - arc ((n + 1 : ℝ)⁻¹) = 0 := by
      have h := polar_sector_cauchy (g := g) (r₁ := (n + 1 : ℝ)⁻¹) (r₂ := (n + 1 : ℝ))
        (a := 0) (b := β) (by positivity) (by positivity) fun ρ hρ φ hφ ↦ by
          have hρ0 : 0 < ρ := by
            rcases Set.mem_uIcc.mp hρ with ⟨_, _⟩ | ⟨_, _⟩ <;>
              linarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)]
          exact (Complex.differentiableAt_exp.comp _
            ((differentiableAt_const _).mul differentiableAt_id)).smul
            (hT.differentiableOn.differentiableAt
              ((Complex.isOpen_openSector α).mem_nhds (hsec_mem hρ0 (hφ_le hφ))))
      have hside (γ : ℝ) : (∫ t in ((n + 1 : ℝ)⁻¹)..((n + 1 : ℝ)),
          Complex.exp ((γ : ℂ) * Complex.I) • g (Complex.sectorRay γ t)) =
          ∫ t in ((n + 1 : ℝ)⁻¹)..((n + 1 : ℝ)), F γ t :=
        intervalIntegral.integral_congr fun t _ ↦ by
          dsimp only [g, F, rotLaplaceIntegrand]; rw [smul_smul, mul_comm (Complex.exp _)]
      simpa only [hside 0, hside β] using h
    have harc_norm (ρ : ℝ) (hρ : 0 < ρ) :
        ‖arc ρ‖ ≤ |β| * M * (ρ * Real.exp (-(r * Real.cos β) * ρ)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M * (ρ * Real.exp (-(r * Real.cos β) * ρ))) fun φ hφ ↦ ?_).trans_eq
        (by rw [sub_zero]; ring)
      have hle := hφ_le (Set.uIoc_subset_uIcc hφ)
      have hcos_ge : Real.cos β ≤ Real.cos φ := by
        rw [← Real.cos_abs β, ← Real.cos_abs φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ)
          (by linarith [hβ.trans hα, Real.pi_pos]) hle
      have hre : (-(r : ℂ) * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re ≤
          -(r * Real.cos β) * ρ := by
        rw [show (-(r : ℂ) * ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))).re =
            -(r * Real.cos φ) * ρ by simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]; ring]
        nlinarith [mul_pos hr hρ]
      dsimp only [g]
      rw [smul_smul, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_exp]
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hρ.le)
        (hbound _ (hsec_mem hρ hle)) (norm_nonneg _) (mul_nonneg hρ.le (Real.exp_nonneg _))]
    let c := r * Real.cos β; have hc : 0 < c := mul_pos hr hcosβ
    have harc_tend {u : ℕ → ℝ} {C : ℝ} (hu : ∀ n, 0 < u n)
        (hbd : ∀ n, u n * Real.exp (-c * u n) ≤ C * ((n : ℝ) + 1)⁻¹) :
        Tendsto (fun n : ℕ ↦ arc (u n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun n ↦ (harc_norm (u n) (hu n)).trans ?_)
        (by simpa using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (|β| * M * C))
      linarith [mul_le_mul_of_nonneg_left (hbd n) (mul_nonneg (abs_nonneg β) hM)]
    have hout_tend : Tendsto (fun n : ℕ ↦ arc (n + 1 : ℝ)) atTop (𝓝 0) :=
      harc_tend (C := 2 / c ^ 2) (fun _ ↦ by positivity) fun n ↦ by
        have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hexp := Real.pow_div_factorial_le_exp (c * ((n : ℝ) + 1)) (by positivity) 2
        rw [Nat.factorial_two, Nat.cast_ofNat, mul_pow] at hexp
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
          div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hc)]
        have h2 : 2 * ((n : ℝ) + 1)⁻¹ * Real.exp (c * ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
            2 * Real.exp (c * ((n : ℝ) + 1)) := by field_simp [hx.ne']
        nlinarith [sq_nonneg ((n : ℝ) + 1)]
    have hin_tend : Tendsto (fun n : ℕ ↦ arc ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      harc_tend (C := 1) (fun _ ↦ by positivity) fun n ↦ by
        rw [one_mul]; refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
        nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)]
    have hzero := tendsto_nhds_unique
      ((((tendsto_intervalIntegral_to_Ioi (integrableOn_rotLaplaceIntegrand hT hbound
        (by simpa using hT.pos) hmem0)).sub (tendsto_intervalIntegral_to_Ioi
          (integrableOn_rotLaplaceIntegrand hT hbound hβ hmemβ))).add hout_tend).sub hin_tend)
      (tendsto_const_nhds.congr fun n ↦ (hcauchy n).symm)
    exact sub_eq_zero.mp (by simpa only [add_zero, sub_zero] using hzero)
  ext x; dsimp only [rotLaplaceOp]
  rw [← h0_eq_β, _root_.neg_apply, ContinuousLinearMap.integral_apply
    (integrableOn_rotLaplaceIntegrand hT hbound (by simpa using hT.pos) hmem0) x,
    S.resolvent_neg_complexGenerator_apply_eq_neg_integral hS
      (hasGrowthBound_of_isBoundedAnalyticExtension hT hbound)
      (Complex.neg_ofReal_notMem_closedSector hr (by linarith [Real.pi_pos])) x]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp only [rotLaplaceIntegrand]
  rw [Complex.sectorRay_def, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_one,
    _root_.smul_apply, S.realOperator_def, ← S.complexLinearOperator_apply hS,
    hT.eq_complexLinearOperator_of_pos ht]

private lemma isResolventAt_rotLaplaceOp
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {α M : ℝ}
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (hα : α < Real.pi / 2) (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M)
    {β : ℝ} (hβ : |β| < α) {z : ℂ} (hz : z ∈ rotHalfPlane β) :
    LinearPMap.IsResolventAt (-S.complexGenerator hS) z (rotLaplaceOp T_ext β z) := by
  let A := -S.complexGenerator hS
  have hA_half := S.isSectorialOfAngle_neg_complexGenerator_pi_div_two hS
    (hasGrowthBound_of_isBoundedAnalyticExtension hT hbound)
  have hm1_mem : (-1 : ℂ) ∈ rotHalfPlane β := by
    change ((-1 : ℂ) * Complex.exp ((β : ℂ) * Complex.I)).re < 0
    rw [neg_one_mul, Complex.neg_re, Complex.exp_ofReal_mul_I_re, neg_lt_zero, ← Real.cos_abs]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg β, Real.pi_pos], hβ.trans hα⟩
  have hm1_res : (-1 : ℂ) ∈ A.continuousResolventSet := by
    simpa only [Complex.ofReal_one] using hA_half.neg_ofReal_mem_resolventSet zero_lt_one
  let R₀ : X →L[ℂ] X := A.resolvent (-1)
  have han : AnalyticOnNhd ℂ (rotLaplaceOp T_ext β) (rotHalfPlane β) :=
    (differentiableOn_rotLaplaceOp hT hM hbound hβ).analyticOnNhd
      (isOpen_lt (Complex.continuous_re.comp (continuous_id.mul continuous_const)) continuous_const)
  have hident (L : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X))
      (hL : ∀ r : ℝ, 0 < r → A.resolvent (-(r : ℂ)) =
        R₀ + ((-1 : ℂ) - -(r : ℂ)) • L (A.resolvent (-(r : ℂ)))) :
      rotLaplaceOp T_ext β z = R₀ + ((-1 : ℂ) - z) • L (rotLaplaceOp T_ext β z) :=
    han.eqOn_of_preconnected_of_frequently_eq
      (g := fun w : ℂ ↦ R₀ + ((-1 : ℂ) - w) • L (rotLaplaceOp T_ext β w))
      (fun w hw ↦ analyticAt_const.add ((analyticAt_const.sub analyticAt_id).smul
        ((L.analyticAt _).comp (han w hw))))
      (isPreconnected_rotHalfPlane β) hm1_mem
      (frequently_eq_of_eq_on_unit_ray (u := -1) (by simp) fun r hr ↦ by
        rw [mul_neg_one, rotLaplaceOp_eq_resolvent_neg_ofReal hT hα hM hbound hβ hr]
        exact hL r hr) hz
  have hleft_id := hident (ContinuousLinearMap.compL ℂ X X X R₀) fun r hr ↦ by
    have hr_res := hA_half.neg_ofReal_mem_resolventSet hr
    have hsub := LinearPMap.resolvent_sub_resolvent hr_res hm1_res
    rw [LinearPMap.resolvent_comm hr_res hm1_res] at hsub; exact eq_add_of_sub_eq' hsub
  have hright_id := hident ((ContinuousLinearMap.compL ℂ X X X).flip R₀) fun r hr ↦
    eq_add_of_sub_eq' (LinearPMap.resolvent_sub_resolvent
      (hA_half.neg_ofReal_mem_resolventSet hr) hm1_res)
  have hRw (y : X) :
      rotLaplaceOp T_ext β z y = R₀ (y + ((-1 : ℂ) - z) • rotLaplaceOp T_ext β z y) := by
    have hy := congrArg (fun L : X →L[ℂ] X ↦ L y) hleft_id
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply] at hy
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]; exact hy
  have hmem_dom (y : X) : rotLaplaceOp T_ext β z y ∈ A.domain := by
    rw [hRw y]; exact LinearPMap.resolvent_mem_domain hm1_res _
  refine ⟨hmem_dom, fun y ↦ ?_, fun x ↦ ?_⟩
  · let w : X := y + ((-1 : ℂ) - z) • rotLaplaceOp T_ext β z y
    rw [show (⟨rotLaplaceOp T_ext β z y, hmem_dom y⟩ : A.domain) =
        ⟨R₀ w, LinearPMap.resolvent_mem_domain hm1_res w⟩ from Subtype.ext (hRw y),
      LinearPMap.apply_resolvent hm1_res w, ← hRw y]
    dsimp only [w]; rw [sub_smul, neg_one_smul]; abel
  · let u : X := (-1 : ℂ) • (x : X) - A x
    have hu := congrArg (fun L : X →L[ℂ] X ↦ L u) hright_id
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply] at hu
    rw [show z • (x : X) - A x = u - ((-1 : ℂ) - z) • (x : X) by
        dsimp only [u]; rw [sub_smul, neg_one_smul]; abel,
      ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, hu,
      LinearPMap.resolvent_smul_sub_apply hm1_res x, add_sub_cancel_right]

private lemma resolvent_bound_on_compl_closedSector
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {α M : ℝ}
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (hα : α < Real.pi / 2) (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M)
    {θ : ℝ} (hθ_lo : Real.pi / 2 - α < θ) :
    ∃ K > 0, ∀ z : ℂ, z ∉ Complex.closedSector θ →
      z ∈ (-S.complexGenerator hS).continuousResolventSet ∧
        ‖z • (-S.complexGenerator hS).resolvent z‖ ≤ K := by
  let θ' : ℝ := min θ (Real.pi / 2)
  have hθ'_lo : Real.pi / 2 - α < θ' := lt_min hθ_lo (by linarith [hT.pos])
  have hθ'_hi : θ' ≤ Real.pi / 2 := min_le_right _ _
  let β : ℝ := (α + (Real.pi / 2 - θ')) / 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith [hT.pos]
  have hβ_lt : β < α := by dsimp only [β]; linarith
  let c : ℝ := min (-Real.cos (θ' + β)) (Real.cos β)
  have hc_pos : 0 < c := lt_min
    (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by dsimp only [β]; linarith)
      (by linarith [hα, Real.pi_pos])))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt.trans hα⟩)
  refine ⟨(M + 1) / c, div_pos (by linarith) hc_pos, fun z hz ↦ ?_⟩
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz; obtain ⟨hz0, harg⟩ := hz
  have harg' : θ' < |z.arg| := lt_of_le_of_lt (min_le_left _ _) harg
  have hcos_neg {φ} (hφ1 : θ' < φ) (hφ2 : φ ≤ Real.pi) : c ≤ -Real.cos (φ + β) := by
    rcases le_or_gt (φ + β) Real.pi with hle | hgt
    · exact (min_le_left _ _).trans (neg_le_neg
        (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hle (by linarith)))
    · rw [show Real.cos (φ + β) = -Real.cos (φ + β - Real.pi) by
        rw [← Real.cos_add_pi (φ + β - Real.pi)]; congr 1; ring, neg_neg]
      exact (min_le_right _ _).trans (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith [hβ_lt.trans hα]) (by linarith))
  have hsolve (σ : ℝ) (hσ : |σ| < α)
      (hlb : c * ‖z‖ ≤ -(z * Complex.exp ((σ : ℂ) * Complex.I)).re) :
      z ∈ (-S.complexGenerator hS).continuousResolventSet ∧
        ‖z • (-S.complexGenerator hS).resolvent z‖ ≤ (M + 1) / c := by
    have hz_mem : z ∈ rotHalfPlane σ := by
      change (z * Complex.exp ((σ : ℂ) * Complex.I)).re < 0
      linarith [mul_pos hc_pos (norm_pos_iff.mpr hz0)]
    have hisres := isResolventAt_rotLaplaceOp hT hα hM hbound hσ hz_mem
    refine ⟨hisres.mem_continuousResolventSet, ?_⟩
    rw [LinearPMap.resolvent_eq_of_isResolventAt hisres, norm_smul]
    have hmc : ‖z‖ * (M / (c * ‖z‖)) = M / c := by
      field_simp [(norm_pos_iff.mpr hz0).ne', hc_pos.ne']
    calc ‖z‖ * ‖rotLaplaceOp T_ext σ z‖
        ≤ ‖z‖ * (M / (-(z * Complex.exp ((σ : ℂ) * Complex.I)).re)) :=
          mul_le_mul_of_nonneg_left (norm_rotLaplaceOp_le hbound hσ hz_mem) (norm_nonneg z)
      _ ≤ ‖z‖ * (M / (c * ‖z‖)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hM (mul_pos hc_pos (norm_pos_iff.mpr hz0)) hlb) (norm_nonneg z)
      _ ≤ (M + 1) / c := hmc ▸ div_le_div_of_nonneg_right (by linarith) hc_pos.le
  rcases le_or_gt 0 z.arg with hpos | hneg
  · refine hsolve β (by rwa [abs_of_pos hβ_pos]) ?_
    rw [re_mul_exp_I_eq, ← mul_neg, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hcos_neg (by rwa [abs_of_nonneg hpos] at harg')
      (abs_le.mp (Complex.abs_arg_le_pi z)).2) (norm_nonneg z)
  · refine hsolve (-β) (by rwa [abs_neg, abs_of_pos hβ_pos]) ?_
    rw [re_mul_exp_I_eq, ← mul_neg, mul_comm c,
      show Real.cos (z.arg + -β) = Real.cos (-z.arg + β) by
        rw [← Real.cos_neg (z.arg + -β)]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (hcos_neg (by rwa [abs_of_neg hneg] at harg')
      (by linarith [(abs_le.mp (Complex.abs_arg_le_pi z)).1])) (norm_nonneg z)

/-- Backward direction of the analytic semigroup characterization: if a complex-linear
$C_0$-semigroup `S` admits a bounded analytic extension on the open sector $\Sigma_\alpha$ with
$0 < \alpha < \pi / 2$, then its negative complex generator $-G$ is sectorial of angle
$\pi / 2 - \alpha$. -/
theorem isSectorialOfAngle_neg_complexGenerator_of_isBoundedAnalyticExtension
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {α : ℝ}
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (hα : α < Real.pi / 2) :
    (-S.complexGenerator hS).IsSectorialOfAngle (Real.pi / 2 - α) := by
  obtain ⟨M, hM, hbound⟩ := hT.exists_norm_le
  have hA_half := S.isSectorialOfAngle_neg_complexGenerator_pi_div_two hS
    (hasGrowthBound_of_isBoundedAnalyticExtension hT hbound)
  rw [LinearPMap.isSectorialOfAngle_iff]
  refine ⟨by linarith, by linarith [hT.pos, Real.pi_pos], hA_half.isClosed, hA_half.dense_domain,
    fun z hz ↦ ?_, fun θ hθ_lo _ ↦ ?_⟩
  · by_contra hnot; rw [Complex.mem_closedSector_iff, not_or, not_le] at hnot
    let θ := (Real.pi / 2 - α + |z.arg|) / 2
    obtain ⟨_, _, hres⟩ := resolvent_bound_on_compl_closedSector hT hα hM hbound
      (θ := θ) (by dsimp only [θ]; linarith [hnot.2])
    exact ((LinearPMap.mem_spectrum_iff _ z).mp hz) (hres z (by
      rw [Complex.mem_closedSector_iff, not_or, not_le]
      exact ⟨hnot.1, by dsimp only [θ]; linarith [hnot.2]⟩)).1
  · obtain ⟨K, hK, hres⟩ := resolvent_bound_on_compl_closedSector hT hα hM hbound hθ_lo
    exact ⟨K, hK, fun z hz ↦ (hres z hz).2⟩

/-- If $0 \le \omega < \pi / 2$ and a complex-linear $C_0$-semigroup `S` admits a bounded analytic
extension on $\Sigma_\alpha$ for every $\alpha \in (0, \pi / 2 - \omega)$, then its negative
complex generator $-G$ is sectorial of angle $\omega$. -/
theorem isSectorialOfAngle_neg_complexGenerator_of_forall_isBoundedAnalyticExtension
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω : ω < Real.pi / 2)
    (hext : ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2 - ω),
      ∃ T_ext : ℂ → X →L[ℂ] X, S.IsBoundedAnalyticExtension hS α T_ext) :
    (-S.complexGenerator hS).IsSectorialOfAngle ω := by
  have hstep (s : ℝ) (hs : ω < s) : ∃ α, Real.pi / 2 - α < s ∧
      (-S.complexGenerator hS).IsSectorialOfAngle (Real.pi / 2 - α) := by
    let α : ℝ := max ((Real.pi / 2 - ω) / 2) ((Real.pi / 2 - s + (Real.pi / 2 - ω)) / 2)
    have hα_mem : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2 - ω) :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    obtain ⟨T_ext, hT⟩ := hext α hα_mem
    have hge : (Real.pi / 2 - s + (Real.pi / 2 - ω)) / 2 ≤ α := le_max_right _ _
    exact ⟨α, by linarith,
      S.isSectorialOfAngle_neg_complexGenerator_of_isBoundedAnalyticExtension hS hT
        (by linarith [hα_mem.2])⟩
  obtain ⟨_, _, hA₀⟩ := hstep (Real.pi / 2) hω
  rw [LinearPMap.isSectorialOfAngle_iff]
  refine ⟨hω0, by linarith [Real.pi_pos], hA₀.isClosed, hA₀.dense_domain,
    fun z hz ↦ ?_, fun θ hθ_lo hθ_hi ↦ ?_⟩
  · by_contra hnot; rw [Complex.mem_closedSector_iff, not_or, not_le] at hnot
    obtain ⟨α, hlt, hAα⟩ := hstep |z.arg| hnot.2
    exact (show z ∉ Complex.closedSector (Real.pi / 2 - α) by
      rw [Complex.mem_closedSector_iff, not_or, not_le]; exact ⟨hnot.1, hlt⟩)
      (hAα.spectrum_subset hz)
  · obtain ⟨_, hlt, hAα⟩ := hstep θ hθ_lo; exact hAα.exists_resolvent_bound hlt hθ_hi

end CompleteBackward

end BackwardDirection

/-! ### Positive and negative non-vacuity witnesses -/

section Witnesses

private def coordProjCLM (k : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then x i else 0)
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    1 fun x ↦ by
      let y := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = k then x i else 0)
      change ‖y‖ ≤ 1 * ‖x‖; rw [one_mul]
      have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        fin_cases k <;> simp [y, Fin.sum_univ_two]
      nlinarith [norm_nonneg y, norm_nonneg x]

/-- Holomorphic diagonal contraction family $T(z)(x_0, x_1) = (e^{-z} x_0, e^{-2z} x_1)$ on
$\mathbb{C}^2$. -/
def diagDecayExt (z : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Complex.exp (-z) • coordProjCLM 0 + Complex.exp (-(2 * z)) • coordProjCLM 1

@[simp, grind =]
lemma diagDecayExt_apply (z : ℂ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagDecayExt z x i = Complex.exp (-(((![(1 : ℝ), 2] i : ℝ) : ℂ) * z)) * x i := by
  fin_cases i <;> simp [diagDecayExt, coordProjCLM]

private lemma norm_diagDecayExt_le_one {z : ℂ} (hz : 0 ≤ z.re) :
    ‖diagDecayExt z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
  have he (c : ℝ) (hc : 0 ≤ c) : ‖Complex.exp (-(c * z))‖ ≤ 1 := by
    have hre : ((c : ℂ) * z).re = c * z.re := by simp [Complex.mul_re]
    rw [Complex.norm_exp, Complex.neg_re, hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hsq : ‖diagDecayExt z x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, diagDecayExt_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat, norm_mul, mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (by simpa using he 1 zero_le_one) 2,
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using he 2 zero_le_two) 2,
      sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  nlinarith [norm_nonneg (diagDecayExt z x), norm_nonneg x]

/-- Positive witness: the analytic contraction semigroup
$T(t)(x_0, x_1) = (e^{-t} x_0, e^{-2t} x_1)$ on `EuclideanSpace ℂ (Fin 2)`. -/
def diagDecaySemigroup : StronglyContinuousSemigroup (EuclideanSpace ℂ (Fin 2)) where
  toFun t := (diagDecayExt (t : ℂ)).restrictScalars ℝ
  map_zero' := by ext x i; fin_cases i <;> simp [diagDecayExt_apply]
  map_add' s t := by
    ext x i
    change diagDecayExt (((s + t : ℝ≥0) : ℝ) : ℂ) x i =
      diagDecayExt ((s : ℝ) : ℂ) (diagDecayExt ((t : ℝ) : ℂ) x) i
    simp only [diagDecayExt_apply, NNReal.coe_add, Complex.ofReal_add]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  continuousAt_zero' x :=
    (((by fun_prop : Continuous fun t : ℝ≥0 ↦ Complex.exp (-((t : ℝ) : ℂ))).smul
      continuous_const).add ((by fun_prop : Continuous fun t : ℝ≥0 ↦
        Complex.exp (-(2 * ((t : ℝ) : ℂ)))).smul continuous_const)).continuousAt

@[simp, grind =]
lemma diagDecaySemigroup_apply (t : ℝ≥0) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagDecaySemigroup t x i =
      Complex.exp (-(((![(1 : ℝ), 2] i : ℝ) : ℂ) * ((t : ℝ) : ℂ))) * x i :=
  diagDecayExt_apply ((t : ℝ) : ℂ) x i

/-- `diagDecaySemigroup` is complex linear. -/
theorem isComplexLinear_diagDecaySemigroup : diagDecaySemigroup.IsComplexLinear := by
  rw [isComplexLinear_iff]; intro t c x; exact (diagDecayExt ((t : ℝ) : ℂ)).map_smul c x

/-- For every $\alpha \in (0, \pi / 2]$, `diagDecayExt` is a bounded analytic extension of
`diagDecaySemigroup` on $\Sigma_\alpha$. -/
theorem isBoundedAnalyticExtension_diagDecaySemigroup {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ Real.pi / 2) :
    diagDecaySemigroup.IsBoundedAnalyticExtension isComplexLinear_diagDecaySemigroup α
      diagDecayExt :=
  ⟨hα0, (((by fun_prop : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-z)).smul_const _).add
    ((by fun_prop : Differentiable ℂ fun z : ℂ ↦ Complex.exp (-(2 * z))).smul_const
      _)).differentiableOn,
    fun t ht ↦ by
      ext x i
      rw [diagDecaySemigroup.complexLinearOperator_apply isComplexLinear_diagDecaySemigroup]
      simp [Real.coe_toNNReal t ht.le],
    1, zero_le_one, fun z hz ↦ norm_diagDecayExt_le_one (re_pos_of_mem_openSector hα hz).le⟩

/-- `diagDecaySemigroup` is a contraction semigroup, hence has growth bound `(0, 1)`. -/
theorem hasGrowthBound_diagDecaySemigroup : diagDecaySemigroup.HasGrowthBound 0 1 := by
  simpa only [max_self] using hasGrowthBound_of_isBoundedAnalyticExtension
    (isBoundedAnalyticExtension_diagDecaySemigroup (by positivity : (0 : ℝ) < Real.pi / 2) le_rfl)
    (M := 1) fun z hz ↦ norm_diagDecayExt_le_one (re_pos_of_mem_openSector le_rfl hz).le

/-- The negative complex generator of `diagDecaySemigroup` is sectorial of angle $0$. -/
theorem isSectorialOfAngle_diagDecaySemigroup :
    (-diagDecaySemigroup.complexGenerator isComplexLinear_diagDecaySemigroup).IsSectorialOfAngle
      0 :=
  diagDecaySemigroup.isSectorialOfAngle_neg_complexGenerator_of_forall_isBoundedAnalyticExtension
    isComplexLinear_diagDecaySemigroup le_rfl (by linarith [Real.pi_pos])
    fun α hα ↦ ⟨diagDecayExt,
      isBoundedAnalyticExtension_diagDecaySemigroup hα.1 (by linarith [hα.2])⟩

private lemma isComplexLinear_id_complex :
    (StronglyContinuousSemigroup.id ℂ).IsComplexLinear := by
  rw [isComplexLinear_iff]; intro t z x; simp

/-- Negative witness: the bounded unitary phase group $t \mapsto e^{i t}$ on $\mathbb{C}$, whose
negative generator is multiplication by $-i$ (sectorial of angle $\pi/2$ and of no smaller angle,
hence admitting no bounded analytic extension). -/
def unitaryPhaseSemigroup : StronglyContinuousSemigroup ℂ :=
  (StronglyContinuousSemigroup.id ℂ).phaseShift isComplexLinear_id_complex (-1)

@[simp, grind =]
lemma unitaryPhaseSemigroup_apply (t : ℝ≥0) (x : ℂ) :
    unitaryPhaseSemigroup t x = Complex.exp ((t : ℂ) * Complex.I) * x := by
  dsimp only [unitaryPhaseSemigroup]
  rw [phaseShift_apply_apply, id_apply_apply, smul_eq_mul]; congr 2; push_cast; ring

/-- `unitaryPhaseSemigroup` is complex linear. -/
theorem isComplexLinear_unitaryPhaseSemigroup : unitaryPhaseSemigroup.IsComplexLinear :=
  isComplexLinear_id_complex.phaseShift (-1)

/-- `unitaryPhaseSemigroup` is bounded with growth bound `(0, 1)`. -/
theorem hasGrowthBound_unitaryPhaseSemigroup : unitaryPhaseSemigroup.HasGrowthBound 0 1 :=
  (id_hasGrowthBound (X := ℂ)).phaseShift isComplexLinear_id_complex (-1)

/-- The negative complex generator of `unitaryPhaseSemigroup` is sectorial of angle $\pi / 2$. -/
theorem isSectorialOfAngle_unitaryPhaseSemigroup_pi_div_two :
    (-unitaryPhaseSemigroup.complexGenerator
      isComplexLinear_unitaryPhaseSemigroup).IsSectorialOfAngle (Real.pi / 2) :=
  unitaryPhaseSemigroup.isSectorialOfAngle_neg_complexGenerator_pi_div_two
    isComplexLinear_unitaryPhaseSemigroup hasGrowthBound_unitaryPhaseSemigroup

/-- The negative complex generator of `unitaryPhaseSemigroup` is not sectorial of any angle
$\omega < \pi / 2$. -/
theorem not_isSectorialOfAngle_unitaryPhaseSemigroup {ω : ℝ} (hω : ω < Real.pi / 2) :
    ¬ (-unitaryPhaseSemigroup.complexGenerator
        isComplexLinear_unitaryPhaseSemigroup).IsSectorialOfAngle ω := by
  intro hsec
  have hres := hsec.mem_resolventSet (by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    exact ⟨neg_ne_zero.mpr Complex.I_ne_zero, by
      rw [Complex.arg_neg_I, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
      exact hω⟩)
  have h1_dom : (1 : ℂ) ∈ unitaryPhaseSemigroup.domain := by
    dsimp only [unitaryPhaseSemigroup]; rw [phaseShift_domain, id_domain_eq_top]
    exact Submodule.mem_top
  refine one_ne_zero (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres ⟨1, by
    rwa [LinearPMap.neg_domain, complexGenerator_domain, mem_complexDomain_iff]⟩ ?_))
  rw [LinearPMap.neg_apply, complexGenerator_apply]
  have hgen : unitaryPhaseSemigroup.generator ⟨1, by rwa [generator_domain]⟩ = Complex.I := by
    dsimp only [unitaryPhaseSemigroup]
    rw [generator_phaseShift_apply (StronglyContinuousSemigroup.id ℂ)
      isComplexLinear_id_complex (-1) (mem_id_domain 1),
      (StronglyContinuousSemigroup.id ℂ).generator_eq_of_tendsto (y := 0) (mem_id_domain 1)
        (tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t _; simp [realOperator_def]))]; simp
  rw [hgen]; simp

/-- `unitaryPhaseSemigroup` admits no bounded analytic extension on any open sector
$\Sigma_\alpha$. -/
theorem not_isBoundedAnalyticExtension_unitaryPhaseSemigroup {α : ℝ}
    (T_ext : ℂ → ℂ →L[ℂ] ℂ) :
    ¬ unitaryPhaseSemigroup.IsBoundedAnalyticExtension
        isComplexLinear_unitaryPhaseSemigroup α T_ext := by
  intro hT
  let β : ℝ := min α (Real.pi / 4)
  have hβ_pos : 0 < β := lt_min hT.pos (by positivity)
  have hβ_lt : β < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  exact not_isSectorialOfAngle_unitaryPhaseSemigroup (by linarith) <|
    unitaryPhaseSemigroup.isSectorialOfAngle_neg_complexGenerator_of_isBoundedAnalyticExtension
      isComplexLinear_unitaryPhaseSemigroup (hT.mono hβ_pos (min_le_left _ _)) hβ_lt

end Witnesses

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
