/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Fractional Powers, Spectral Truncations, and Bounded Perturbations

This module develops fractional powers `LinearPMap.rpow`, support projections
`LinearPMap.supportProj`, spectral truncations `LinearPMap.truncate`, and bounded self-adjoint
perturbations `LinearPMap.addBounded` (with quadratic-form domination) for nonnegative self-adjoint
partial linear maps on a complex Hilbert space `H`.

## Main declarations

* **Fractional powers:** `LinearPMap.measurable_max_zero_rpow`, `LinearPMap.rpow`,
  `LinearPMap.rpow_def`, `LinearPMap.mem_rpow_domain_iff`, `LinearPMap.isSelfAdjoint_rpow`,
  `LinearPMap.isNonnegative_rpow`, `LinearPMap.norm_sq_rpow_apply`, `LinearPMap.inner_rpow_self`,
  `LinearPMap.rpow_domain_le_of_le`, `LinearPMap.norm_sq_rpow_half_eq_re_inner`,
  `LinearPMap.rpow_one`, `LinearPMap.spectralPVM_rpow`, `LinearPMap.tendsto_rpow_apply`.
* **Support projection:** `LinearPMap.supportProj`, `LinearPMap.supportProj_def`,
  `LinearPMap.isStarProjection_supportProj`, `LinearPMap.supportProj_nonneg`,
  `LinearPMap.supportProj_le_one`, `LinearPMap.supportProj_rpow`,
  `LinearPMap.apply_eq_zero_iff_supportProj_eq_zero`, `LinearPMap.supportProj_apply_eq_zero_iff`,
  `LinearPMap.ker_eq_ker_supportProj`, `LinearPMap.supportProj_eq_starProjection_ker_orthogonal`.
* **Spectral truncation:** `LinearPMap.truncateSymbol`, `LinearPMap.truncateRpowSymbol`,
  `LinearPMap.truncate`, `LinearPMap.truncate_def`, `LinearPMap.isSelfAdjoint_truncate`,
  `LinearPMap.truncate_nonneg`, `LinearPMap.truncate_le_smul_one`, `LinearPMap.norm_truncate_le`,
  `LinearPMap.truncate_mono`, `LinearPMap.truncate_rpow_eq_integral`,
  `LinearPMap.ker_truncate_eq_ker_supportProj`, `LinearPMap.supportProj_truncate_eq`,
  `LinearPMap.norm_truncate_rpow_apply_le`, `LinearPMap.tendsto_truncate_rpow_apply`.
* **Bounded perturbations & form domination:** `LinearPMap.addBounded`,
  `LinearPMap.addBounded_domain`, `LinearPMap.addBounded_apply`, `LinearPMap.addBounded_eq_vadd`,
  `LinearPMap.isSelfAdjoint_addBounded`, `LinearPMap.isNonnegative_addBounded`,
  `LinearPMap.rpow_resolvent_addBounded_mem_domain`,
  `LinearPMap.rpow_half_resolvent_addBounded_mem_domain`,
  `LinearPMap.rpow_half_resolvent_addBounded_norm_sq`,
  `LinearPMap.rpow_half_resolvent_addBounded_le`,
  `LinearPMap.continuous_rpow_half_resolvent_addBounded`,
  `LinearPMap.norm_rpow_half_le_norm_addBounded_sqrt`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265 (2012),
  Chapters 4–5 and 13.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Polynomial

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Private spectral-integral helpers -/

section Helpers

private lemma pvm_integral_add (P : ProjValMeasure ℝ H) (f g : BoundedBorelFunction ℝ) :
    P.integral (f + g) = P.integral f + P.integral g := by simp

private lemma pvm_integral_sub (P : ProjValMeasure ℝ H) (f g : BoundedBorelFunction ℝ) :
    P.integral (f - g) = P.integral f - P.integral g := by simp

private lemma pvm_integral_smul (P : ProjValMeasure ℝ H) (c : ℂ) (f : BoundedBorelFunction ℝ) :
    P.integral (c • f) = c • P.integral f := by simp

private lemma isSelfAdjoint_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) : IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint

private lemma isSelfAdjoint_inner_left {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := hT.isSymmetric x y

private lemma re_inner_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    0 ≤ (⟪x, T x⟫_ℂ).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  rw [← isSelfAdjoint_inner_left hpos.isSelfAdjoint x x]; exact hpos.re_inner_nonneg_left x

private lemma pvm_integral_nonneg (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    (hf : ∀ᶠ r in P.ae, ∃ c : ℝ, 0 ≤ c ∧ f r = (c : ℂ)) : 0 ≤ P.integral f := by
  have hsa : IsSelfAdjoint (P.integral f) := by
    change star (P.integral f) = P.integral f
    rw [← map_star]; exact P.integral_congr_ae (hf.mono fun r ⟨c, _, hc⟩ ↦ by simp [hc])
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
    isSelfAdjoint_inner_left hsa x x, ← P.integral_diag_eq_inner_integral f x,
    ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (Integrable.of_bound f.measurable.aestronglyMeasurable ‖f‖
        (Eventually.of_forall f.norm_coe_le_norm))]
  exact integral_nonneg_of_ae
    ((P.ae_diag_of_ae x hf).mono fun r ⟨c, hc, hfc⟩ ↦ by simpa [hfc] using hc)

private lemma pvm_integral_le (P : ProjValMeasure ℝ H) (f g : BoundedBorelFunction ℝ)
    (hfg : ∀ᶠ r in P.ae, ∃ a b : ℝ, a ≤ b ∧ f r = (a : ℂ) ∧ g r = (b : ℂ)) :
    P.integral f ≤ P.integral g := by
  rw [← sub_nonneg, ← pvm_integral_sub]
  exact pvm_integral_nonneg P (g - f)
    (hfg.mono fun r ⟨a, b, hab, hf, hg⟩ ↦ ⟨b - a, sub_nonneg.mpr hab, by simp [hf, hg]⟩)

private lemma aeval_pvm_integral (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    (p : ℂ[X]) : Polynomial.aeval (P.integral f) p = P.integral (Polynomial.aeval f p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [Polynomial.aeval_add, Polynomial.aeval_add, pvm_integral_add, h₁, h₂]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, map_mul, map_pow]
    rw [pvm_integral_smul, map_one]

private lemma aeval_bbf_apply (f : BoundedBorelFunction ℝ) (p : ℂ[X]) (r : ℝ) :
    (Polynomial.aeval f p) r = p.eval (f r) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [Polynomial.aeval_add, _root_.add_apply, Polynomial.eval_add, h₁, h₂]
  | monomial k c =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.eval_monomial]

end Helpers

/-! ### Fractional powers of nonnegative self-adjoint operators -/

section FractionalPowers

/-- Measurability of `r ↦ (max r 0) ^ p`. -/
@[fun_prop]
theorem measurable_max_zero_rpow (p : ℝ) : Measurable (fun r : ℝ ↦ (max r 0) ^ p) :=
  (measurable_id.max measurable_const).pow_const p

/-- The **fractional power** `B ^ p` of a nonnegative self-adjoint operator `B` for `p : ℝ`,
defined via the unbounded Borel functional calculus of `λ ↦ (max λ 0) ^ p`. -/
def rpow (B : H →ₗ.[ℂ] H) (hB : IsSelfAdjoint B) (_hB_nn : B.IsNonnegative) (p : ℝ) :
    H →ₗ.[ℂ] H :=
  B.borelFunc hB (fun r : ℝ ↦ (max r 0) ^ p) (measurable_max_zero_rpow p)

/-- Explicit Borel functional calculus definition of `LinearPMap.rpow`. -/
theorem rpow_def (B : H →ₗ.[ℂ] H) (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) (p : ℝ) :
    B.rpow hB hB_nn p =
      B.borelFunc hB (fun r : ℝ ↦ (max r 0) ^ p) (measurable_max_zero_rpow p) := (rfl)

@[simp]
theorem mem_rpow_domain_iff {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) (x : H) :
    x ∈ (B.rpow hB hB_nn p).domain ↔
      Integrable (fun r : ℝ ↦ ((max r 0) ^ p) ^ 2) ((B.spectralPVM hB).diag x) :=
  mem_borelFunc_domain_iff hB (measurable_max_zero_rpow p) x

/-- Every fractional power `B ^ p` of a nonnegative self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_rpow {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) : IsSelfAdjoint (B.rpow hB hB_nn p) :=
  isSelfAdjoint_borelFunc hB (measurable_max_zero_rpow p)

/-- Every fractional power `B ^ p` of a nonnegative self-adjoint operator is nonnegative. -/
theorem isNonnegative_rpow {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) : (B.rpow hB hB_nn p).IsNonnegative :=
  isNonnegative_borelFunc hB (measurable_max_zero_rpow p)
    (Eventually.of_forall fun r ↦ Real.rpow_nonneg (le_max_right r 0) p)

/-- Vector norm identity for `B.rpow hB hB_nn p`. -/
theorem norm_sq_rpow_apply {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) (x : (B.rpow hB hB_nn p).domain) :
    ‖B.rpow hB hB_nn p x‖ ^ 2 =
      ∫ r : ℝ, ((max r 0) ^ p) ^ 2 ∂((B.spectralPVM hB).diag (x : H)) :=
  norm_sq_borelFunc_apply hB (measurable_max_zero_rpow p) x

/-- Quadratic-form identity for `B.rpow hB hB_nn p`. -/
theorem inner_rpow_self {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) (x : (B.rpow hB hB_nn p).domain) :
    ⟪(x : H), B.rpow hB hB_nn p x⟫_ℂ =
      ∫ r : ℝ, (((max r 0) ^ p : ℝ) : ℂ) ∂((B.spectralPVM hB).diag (x : H)) :=
  inner_borelFunc_self hB (measurable_max_zero_rpow p) x

/-- Domain monotonicity for fractional powers: if `0 < q ≤ p`, then `dom(B^p) ≤ dom(B^q)`. -/
theorem rpow_domain_le_of_le {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    (B.rpow hB hB_nn p).domain ≤ (B.rpow hB hB_nn q).domain := by
  intro x hx; rw [mem_rpow_domain_iff] at hx ⊢
  refine ((integrable_const (1 : ℝ)).add hx).mono'
    ((measurable_max_zero_rpow q).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  set t : ℝ := max r 0; have ht : 0 ≤ t := le_max_right r 0
  by_cases ht1 : t ≤ 1
  · nlinarith [Real.rpow_le_one ht ht1 hq.le, Real.rpow_nonneg ht q, sq_nonneg (t ^ p)]
  · push Not at ht1
    linarith [pow_le_pow_left₀ (Real.rpow_nonneg ht q)
      (Real.rpow_le_rpow_of_exponent_le ht1.le hqp) 2]

/-- Half-power energy identity: for `p > 0` and `x ∈ dom(B^p)`,
`‖B^(p/2) x‖ ^ 2 = (⟪x, B^p x⟫_ℂ).re`. -/
theorem norm_sq_rpow_half_eq_re_inner {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p : ℝ} (hp : 0 < p) (x : (B.rpow hB hB_nn p).domain) :
    ‖B.rpow hB hB_nn (p / 2)
        ⟨(x : H), rpow_domain_le_of_le hB hB_nn (half_pos hp)
            (half_le_self hp.le) x.property⟩‖ ^ 2 =
      (⟪(x : H), B.rpow hB hB_nn p x⟫_ℂ).re := by
  rw [norm_sq_rpow_apply, inner_rpow_self, integral_complex_ofReal, Complex.ofReal_re]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_); dsimp only
  rw [← Real.rpow_natCast (max r 0 ^ (p / 2)) 2, ← Real.rpow_mul (le_max_right r 0)]; norm_num

/-- The first fractional power recovers `B`: `B.rpow hB hB_nn 1 = B`. -/
theorem rpow_one {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) :
    B.rpow hB hB_nn 1 = B :=
  (borelFunc_congr_ae hB (measurable_max_zero_rpow 1) measurable_id
    ((hB_nn.spectralPVM_ae_nonneg hB).mono fun r hr ↦ by simp [max_eq_left hr])).trans
    (borelFunc_id hB)

/-- Spectral projection-valued measure of a fractional power `B.rpow hB hB_nn p`. -/
theorem spectralPVM_rpow {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) :
    (B.rpow hB hB_nn p).spectralPVM (isSelfAdjoint_rpow hB hB_nn p) =
      (B.spectralPVM hB).map (fun r : ℝ ↦ (max r 0) ^ p) (measurable_max_zero_rpow p) :=
  spectralPVM_borelFunc hB (measurable_max_zero_rpow p)

/-- Strong cutoff convergence defining `B.rpow hB hB_nn p` on `dom(B^p)`. -/
theorem tendsto_rpow_apply {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) (x : (B.rpow hB hB_nn p).domain) :
    Tendsto (fun n : ℕ ↦
        (B.spectralPVM hB).integral
          (BoundedBorelFunction.truncate (fun r : ℝ ↦ (((max r 0) ^ p : ℝ) : ℂ))
            (Complex.continuous_ofReal.measurable.comp (measurable_max_zero_rpow p)) (n : ℝ))
          (x : H))
      atTop (𝓝 (B.rpow hB hB_nn p x)) :=
  tendsto_borelFunc_apply hB (measurable_max_zero_rpow p) x

end FractionalPowers

/-! ### Support projection and kernel characterization -/

section SupportProjection

/-- The **support projection** `P_B((0, ∞))` of a self-adjoint operator `B`. -/
def supportProj (B : H →ₗ.[ℂ] H) (hB : IsSelfAdjoint B) : H →L[ℂ] H :=
  (B.spectralPVM hB).proj (Set.Ioi 0) measurableSet_Ioi

/-- Explicit spectral-PVM formula for `LinearPMap.supportProj`. -/
theorem supportProj_def (B : H →ₗ.[ℂ] H) (hB : IsSelfAdjoint B) :
    B.supportProj hB = (B.spectralPVM hB).proj (Set.Ioi 0) measurableSet_Ioi := (rfl)

/-- `B.supportProj hB` is an orthogonal (`star`) projection. -/
theorem isStarProjection_supportProj {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) :
    IsStarProjection (B.supportProj hB) :=
  (B.spectralPVM hB).isStarProjection_proj (Set.Ioi 0) measurableSet_Ioi

/-- `B.supportProj hB` is a positive operator (`0 ≤ B.supportProj hB`). -/
theorem supportProj_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) :
    0 ≤ B.supportProj hB :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((B.spectralPVM hB).isPositive_proj (Set.Ioi 0) measurableSet_Ioi)

/-- `B.supportProj hB ≤ 1`. -/
theorem supportProj_le_one {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) :
    B.supportProj hB ≤ 1 := by
  rw [← sub_nonneg, supportProj_def,
    show (1 : H →L[ℂ] H) - (B.spectralPVM hB).proj (Set.Ioi 0) measurableSet_Ioi =
      (B.spectralPVM hB).proj (Set.Ioi 0)ᶜ measurableSet_Ioi.compl from
        ((B.spectralPVM hB).proj_compl (Set.Ioi 0) measurableSet_Ioi).symm]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((B.spectralPVM hB).isPositive_proj _ measurableSet_Ioi.compl)

/-- Every strictly positive fractional power `B^p` has the same support projection as `B`. -/
theorem supportProj_rpow {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    {p : ℝ} (hp : 0 < p) :
    (B.rpow hB hB_nn p).supportProj (isSelfAdjoint_rpow hB hB_nn p) = B.supportProj hB := by
  rw [supportProj_def, supportProj_def, spectralPVM_rpow, ProjValMeasure.map_proj]
  refine (B.spectralPVM hB).proj_congr ?_ ((measurable_max_zero_rpow p) measurableSet_Ioi)
    measurableSet_Ioi
  ext r; simp only [Set.mem_preimage, Set.mem_Ioi]
  refine ⟨fun hr ↦ ?_, fun hr ↦ by rw [max_eq_left hr.le]; exact Real.rpow_pos_of_pos hr p⟩
  by_contra hle; push Not at hle
  rw [max_eq_right hle, Real.zero_rpow hp.ne'] at hr; exact lt_irrefl 0 hr

/-- For nonnegative self-adjoint `B` and `x ∈ B.domain`, `B x = 0 ↔ B.supportProj hB x = 0`. -/
theorem apply_eq_zero_iff_supportProj_eq_zero {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (x : B.domain) :
    B x = 0 ↔ B.supportProj hB (x : H) = 0 := by
  set P := B.spectralPVM hB
  rw [supportProj_def, ← P.integral_indicator measurableSet_Ioi, P.integral_apply_eq_zero_iff]
  refine ⟨fun hBx ↦ ?_, fun hSx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
  · have hae : (fun r : ℝ ↦ r ^ 2) =ᵐ[P.diag (x : H)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((mem_domain_iff_integrable_sq hB (x : H)).mp x.property)).mp
        (by rw [← norm_sq_apply_eq_integral hB x, hBx, norm_zero, zero_pow two_ne_zero])
    filter_upwards [hae] with r hr; simp [sq_eq_zero_iff.mp hr]
  · rw [norm_sq_apply_eq_integral hB x]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [P.ae_diag_of_ae (x : H) (hB_nn.spectralPVM_ae_nonneg hB), hSx] with r hr hsr
    by_cases hpos : 0 < r
    · simp [Set.mem_Ioi.mpr hpos] at hsr
    · simp [le_antisymm (not_lt.mp hpos) hr]

/-- A vector `x : H` lies in `ker (B.supportProj hB)` iff `x ∈ B.domain ∧ B x = 0`. -/
theorem supportProj_apply_eq_zero_iff {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (x : H) :
    B.supportProj hB x = 0 ↔ ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ = 0 := by
  refine ⟨fun hSx ↦ ?_, fun ⟨hx, hBx⟩ ↦
    (apply_eq_zero_iff_supportProj_eq_zero hB hB_nn ⟨x, hx⟩).mp hBx⟩
  set P := B.spectralPVM hB; have hSx' := hSx
  rw [supportProj_def, ← P.integral_indicator measurableSet_Ioi,
    P.integral_apply_eq_zero_iff] at hSx'
  have hae : (fun r : ℝ ↦ r ^ 2) =ᵐ[P.diag x] 0 := by
    filter_upwards [P.ae_diag_of_ae x (hB_nn.spectralPVM_ae_nonneg hB), hSx'] with r hr hsr
    by_cases hpos : 0 < r
    · simp [Set.mem_Ioi.mpr hpos] at hsr
    · simp [le_antisymm (not_lt.mp hpos) hr]
  have hx : x ∈ B.domain :=
    (mem_domain_iff_integrable_sq hB x).mpr ((integrable_zero _ _ _).congr hae.symm)
  exact ⟨hx, (apply_eq_zero_iff_supportProj_eq_zero hB hB_nn ⟨x, hx⟩).mpr hSx⟩

/-- For a nonnegative self-adjoint operator `B`, `B.ker` is the kernel of `B.supportProj hB`. -/
theorem ker_eq_ker_supportProj {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) :
    B.ker = LinearMap.ker (B.supportProj hB).toLinearMap := by
  ext x
  rw [LinearPMap.mem_ker_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    supportProj_apply_eq_zero_iff hB hB_nn]
  refine ⟨fun ⟨⟨y, hy_mem⟩, hy, hBy⟩ ↦ ?_, fun ⟨hx, hBx⟩ ↦ ⟨⟨x, hx⟩, rfl, hBx⟩⟩
  subst hy; exact ⟨hy_mem, hBy⟩

/-- For nonnegative self-adjoint `B`, `B.supportProj hB` is the orthogonal projection onto
`B.kerᗮ`. -/
theorem supportProj_eq_starProjection_ker_orthogonal {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) :
    B.supportProj hB = B.kerᗮ.starProjection := by
  have hstar := isStarProjection_supportProj hB
  obtain ⟨_, hproj⟩ := isStarProjection_iff_eq_starProjection_range.mp hstar
  have hker : LinearMap.ker (B.supportProj hB).toLinearMap = (B.supportProj hB).rangeᗮ := by
    ext x; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
      rw [ContinuousLinearMap.coe_coe, isSelfAdjoint_inner_left hstar.isSelfAdjoint, hx,
        inner_zero_right]
    · have hid : (B.supportProj hB) ((B.supportProj hB) x) = (B.supportProj hB) x := by
        simpa [mul_apply_eq_comp] using
          congrArg (fun T : H →L[ℂ] H ↦ T x) hstar.isIdempotentElem
      exact (inner_self_eq_zero (𝕜 := ℂ)).mp (by
        rw [← isSelfAdjoint_inner_left hstar.isSelfAdjoint, hid]
        exact hx ((B.supportProj hB) x) ⟨x, rfl⟩)
  have hsub : (B.supportProj hB).range = B.kerᗮ := by
    rw [ker_eq_ker_supportProj hB hB_nn, hker, Submodule.orthogonal_orthogonal]
  have : CompleteSpace B.kerᗮ := B.ker.isClosed_orthogonal.completeSpace_coe
  rw [hproj]; ext x; simp [hsub]

end SupportProjection

/-! ### Spectral truncation -/

section Truncation

/-- The bounded Borel truncation symbol `λ ↦ min (max λ 0) N` for `0 ≤ N`. -/
def truncateSymbol (N : ℝ) (hN : 0 ≤ N) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ ((min (max r 0) N : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.max measurable_const).min measurable_const))
    ⟨N, hN, fun r ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_min (le_max_right r 0) hN)]
      exact min_le_right _ _⟩

@[simp]
theorem truncateSymbol_apply (N : ℝ) (hN : 0 ≤ N) (r : ℝ) :
    truncateSymbol N hN r = ((min (max r 0) N : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- The bounded Borel symbol `λ ↦ (min (max λ 0) N) ^ p` for `0 ≤ N` and `0 < p`. -/
def truncateRpowSymbol (N : ℝ) (hN : 0 ≤ N) (p : ℝ) (hp : 0 < p) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (((min (max r 0) N) ^ p : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (((measurable_id.max measurable_const).min measurable_const).pow_const p))
    ⟨N ^ p, Real.rpow_nonneg hN p, fun r ↦ by
      have h0 : 0 ≤ min (max r 0) N := le_min (le_max_right r 0) hN
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0 p)]
      exact Real.rpow_le_rpow h0 (min_le_right _ _) hp.le⟩

@[simp]
theorem truncateRpowSymbol_apply (N : ℝ) (hN : 0 ≤ N) (p : ℝ) (hp : 0 < p) (r : ℝ) :
    truncateRpowSymbol N hN p hp r = (((min (max r 0) N) ^ p : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- The **spectral truncation** `min(B, N I)` of a self-adjoint operator `B` at level `N ≥ 0`. -/
def truncate (B : H →ₗ.[ℂ] H) (hB : IsSelfAdjoint B) (N : ℝ) (hN : 0 ≤ N) : H →L[ℂ] H :=
  (B.spectralPVM hB).integral (truncateSymbol N hN)

/-- Explicit spectral-integral formula for `LinearPMap.truncate`. -/
theorem truncate_def (B : H →ₗ.[ℂ] H) (hB : IsSelfAdjoint B) (N : ℝ) (hN : 0 ≤ N) :
    B.truncate hB N hN = (B.spectralPVM hB).integral (truncateSymbol N hN) := (rfl)

/-- Every spectral truncation `B.truncate hB N hN` is self-adjoint. -/
theorem isSelfAdjoint_truncate {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) {N : ℝ} (hN : 0 ≤ N) :
    IsSelfAdjoint (B.truncate hB N hN) := by
  change star ((B.spectralPVM hB).integral (truncateSymbol N hN)) = _
  rw [← map_star]; congr 1; ext r; simp

/-- Every spectral truncation `B.truncate hB N hN` is a positive bounded operator. -/
theorem truncate_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ B.truncate hB N hN :=
  pvm_integral_nonneg (B.spectralPVM hB) (truncateSymbol N hN)
    (Eventually.of_forall fun r ↦ ⟨min (max r 0) N, le_min (le_max_right r 0) hN, by simp⟩)

/-- `B.truncate hB N hN ≤ N • 1`. -/
theorem truncate_le_smul_one {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) {N : ℝ} (hN : 0 ≤ N) :
    B.truncate hB N hN ≤ N • (1 : H →L[ℂ] H) := by
  have h1 : N • (1 : H →L[ℂ] H) =
      (B.spectralPVM hB).integral ((N : ℂ) • (1 : BoundedBorelFunction ℝ)) := by
    rw [pvm_integral_smul, map_one, Complex.coe_smul]
  rw [truncate_def, h1]
  refine pvm_integral_le (B.spectralPVM hB) (truncateSymbol N hN)
    ((N : ℂ) • (1 : BoundedBorelFunction ℝ)) (Eventually.of_forall fun r ↦
      ⟨min (max r 0) N, N, min_le_right _ _, truncateSymbol_apply N hN r, by
        simp only [_root_.smul_apply, _root_.one_apply, smul_eq_mul, mul_one]⟩)

/-- Operator-norm bound `‖B.truncate hB N hN‖ ≤ N`. -/
theorem norm_truncate_le {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) {N : ℝ} (hN : 0 ≤ N) :
    ‖B.truncate hB N hN‖ ≤ N :=
  (B.spectralPVM hB).norm_integral_le hN fun r ↦ by
    rw [truncateSymbol_apply, Complex.norm_real,
      Real.norm_of_nonneg (le_min (le_max_right r 0) hN)]
    exact min_le_right _ _

/-- Monotonicity of spectral truncation in the cutoff level: `M ≤ N → B_M ≤ B_N`. -/
theorem truncate_mono {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hMN : M ≤ N) :
    B.truncate hB M hM ≤ B.truncate hB N hN :=
  pvm_integral_le (B.spectralPVM hB) _ _ (Eventually.of_forall fun r ↦
    ⟨min (max r 0) M, min (max r 0) N, min_le_min_left _ hMN, by simp, by simp⟩)

/-- **CFC fractional power of a spectral truncation.** For every `N ≥ 0` and `p > 0`,
`(B.truncate hB N hN) ^ p` equals the spectral integral of `λ ↦ (min (max λ 0) N) ^ p`. -/
theorem truncate_rpow_eq_integral {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) {N : ℝ} (hN : 0 ≤ N)
    {p : ℝ} (hp : 0 < p) :
    (B.truncate hB N hN) ^ p = (B.spectralPVM hB).integral (truncateRpowSymbol N hN p hp) := by
  set T : H →L[ℂ] H := B.truncate hB N hN
  have hT_nn : 0 ≤ T := truncate_nonneg hB hN
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_truncate hB hN
  set P := B.spectralPVM hB
  rw [CFC.rpow_eq_cfc_real hT_nn]
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (Set.Icc (0 : ℝ) N) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp.le
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 N (fun r : ℝ ↦ r ^ p) hcont (ε / 2)
    (half_pos hε)
  have hspec : _root_.spectrum ℝ T ⊆ Set.Icc (0 : ℝ) N := fun s hs ↦ by
    refine ⟨spectrum_nonneg_of_nonneg hT_nn hs, ?_⟩
    have hneg : -s ∈ _root_.spectrum ℝ (-T) := by
      rw [← spectrum.neg_eq]; exact Set.neg_mem_neg.mpr hs
    have hs' : N - s ∈ _root_.spectrum ℝ (N • (1 : H →L[ℂ] H) - T) := by
      have hadd := (spectrum.add_mem_add_iff (a := -T) (r := -s) (s := N)).mpr hneg
      rw [Algebra.algebraMap_eq_smul_one] at hadd; simpa [sub_eq_add_neg, add_comm] using hadd
    linarith [spectrum_nonneg_of_nonneg (sub_nonneg.mpr (truncate_le_smul_one hB hN)) hs']
  have haeval_map (q' : ℝ[X]) :
      Polynomial.aeval T q' = Polynomial.aeval T (q'.map (algebraMap ℝ ℂ)) := by
    induction q' using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [Polynomial.map_add, Polynomial.aeval_add, Polynomial.aeval_add, h₁, h₂]
    | monomial k a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        ← IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) a]
  have hq_eq : cfc q.eval T = P.integral (Polynomial.aeval (truncateSymbol N hN)
      (q.map (algebraMap ℝ ℂ))) := by
    rw [cfc_polynomial q T hT_sa, haeval_map q, show T = P.integral (truncateSymbol N hN) from rfl,
      aeval_pvm_integral]
  have h1 : ‖cfc (fun r : ℝ ↦ r ^ p) T - cfc q.eval T‖ ≤ ε / 2 := by
    rw [← cfc_sub (fun r : ℝ ↦ r ^ p) q.eval T
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hp.le) q.continuous.continuousOn]
    refine norm_cfc_le (half_pos hε).le fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]; exact (hq s (hspec hs)).le
  have h2 : ‖P.integral (Polynomial.aeval (truncateSymbol N hN) (q.map (algebraMap ℝ ℂ))) -
      P.integral (truncateRpowSymbol N hN p hp)‖ ≤ ε / 2 := by
    rw [← pvm_integral_sub]
    refine P.norm_integral_le (half_pos hε).le fun r ↦ ?_
    rw [_root_.sub_apply, aeval_bbf_apply, truncateSymbol_apply,
      truncateRpowSymbol_apply]
    set t : ℝ := min (max r 0) N
    have hmem : t ∈ Set.Icc (0 : ℝ) N := ⟨le_min (le_max_right r 0) hN, min_le_right _ _⟩
    have hev : (q.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((q.eval t : ℝ) : ℂ) :=
      Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := q) t
    rw [hev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hq t hmem).le
  calc ‖cfc (fun r : ℝ ↦ r ^ p) T - P.integral (truncateRpowSymbol N hN p hp)‖
      ≤ ‖cfc (fun r : ℝ ↦ r ^ p) T - cfc q.eval T‖ +
          ‖P.integral (Polynomial.aeval (truncateSymbol N hN) (q.map (algebraMap ℝ ℂ))) -
            P.integral (truncateRpowSymbol N hN p hp)‖ := by
          rw [hq_eq]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- For every `N > 0`, `B.truncate hB N hN.le` has the same kernel as `B.supportProj hB`. -/
theorem ker_truncate_eq_ker_supportProj {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {N : ℝ} (hN : 0 < N) :
    LinearMap.ker (B.truncate hB N hN.le).toLinearMap =
      LinearMap.ker (B.supportProj hB).toLinearMap := by
  set P := B.spectralPVM hB
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, truncate_def, supportProj_def,
    ← P.integral_indicator measurableSet_Ioi, P.integral_apply_eq_zero_iff,
    P.integral_apply_eq_zero_iff]
  have hnn := P.ae_diag_of_ae x (hB_nn.spectralPVM_ae_nonneg hB)
  constructor <;> intro h <;> filter_upwards [hnn, h] with r hr h0
  · by_cases hpos : 0 < r
    · have hmin : 0 < min (max r 0) N := lt_min (lt_max_of_lt_left hpos) hN
      simp only [truncateSymbol_apply, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
      exact absurd h0 hmin.ne'
    · simp [Set.mem_Ioi, hpos]
  · by_cases hpos : 0 < r
    · simp [Set.mem_Ioi.mpr hpos] at h0
    · simp [le_antisymm (not_lt.mp hpos) hr, min_eq_left hN.le]

/-- For every `N > 0`, the orthogonal projection onto `(ker (B.truncate hB N hN.le))ᗮ` equals
`B.supportProj hB`. -/
theorem supportProj_truncate_eq {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {N : ℝ} (hN : 0 < N) :
    (LinearMap.ker (B.truncate hB N hN.le).toLinearMap)ᗮ.starProjection = B.supportProj hB := by
  have hker : LinearMap.ker (B.truncate hB N hN.le).toLinearMap = B.ker := by
    rw [ker_truncate_eq_ker_supportProj hB hB_nn hN, ker_eq_ker_supportProj hB hB_nn]
  have : CompleteSpace (LinearMap.ker (B.truncate hB N hN.le).toLinearMap)ᗮ :=
    (LinearMap.ker _).isClosed_orthogonal.completeSpace_coe
  have : CompleteSpace B.kerᗮ := B.ker.isClosed_orthogonal.completeSpace_coe
  rw [supportProj_eq_starProjection_ker_orthogonal hB hB_nn]; ext x; simp [hker]

/-- Norm bound `‖(B.truncate hB N hN) ^ p x‖ ≤ ‖B^p x‖` for `x ∈ dom(B^p)`. -/
theorem norm_truncate_rpow_apply_le {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {N p : ℝ} (hN : 0 ≤ N) (hp : 0 < p)
    (x : (B.rpow hB hB_nn p).domain) :
    ‖((B.truncate hB N hN) ^ p) (x : H)‖ ≤ ‖B.rpow hB hB_nn p x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [truncate_rpow_eq_integral hB hN hp, (B.spectralPVM hB).norm_sq_integral_apply,
    norm_sq_rpow_apply]
  refine integral_mono
    (Integrable.of_bound
      ((truncateRpowSymbol N hN p hp).measurable.norm.pow_const 2).aestronglyMeasurable
      (‖truncateRpowSymbol N hN p hp‖ ^ 2) (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((truncateRpowSymbol N hN p hp).norm_coe_le_norm r) 2))
    ((mem_rpow_domain_iff hB hB_nn p (x : H)).mp x.property) fun r ↦ ?_
  have h0 : 0 ≤ min (max r 0) N := le_min (le_max_right r 0) hN
  rw [truncateRpowSymbol_apply, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0 p)]
  exact pow_le_pow_left₀ (Real.rpow_nonneg h0 p) (Real.rpow_le_rpow h0 (min_le_left _ _) hp.le) 2

/-- **Strong convergence of truncated fractional powers.** For `p > 0` and `x ∈ dom(B^p)`,
`((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ p) x → B^p x` as `N : ℕ → ∞`. -/
theorem tendsto_truncate_rpow_apply {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p : ℝ} (hp : 0 < p) (x : (B.rpow hB hB_nn p).domain) :
    Tendsto (fun N : ℕ ↦ ((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ p) (x : H))
      atTop (𝓝 (B.rpow hB hB_nn p x)) := by
  set P := B.spectralPVM hB; set f : ℝ → ℝ := fun r ↦ (max r 0) ^ p
  have hf : Measurable f := measurable_max_zero_rpow p
  have hint_x := (mem_rpow_domain_iff hB hB_nn p (x : H)).mp x.property
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N : ℕ ↦
      ‖((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ p) (x : H) - B.rpow hB hB_nn p x‖ ^ 2)
      atTop (𝓝 0) := by
    have hnorm_eq (N : ℕ) :
        ‖((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ p) (x : H) - B.rpow hB hB_nn p x‖ ^ 2 =
          ∫ r : ℝ, ((min (max r 0) (N : ℝ)) ^ p - (max r 0) ^ p) ^ 2 ∂(P.diag (x : H)) := by
      let cut : ℕ → BoundedBorelFunction ℝ := fun m ↦
        BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
          (Complex.continuous_ofReal.measurable.comp hf) (m : ℝ)
      have hcut_apply (m : ℕ) (r : ℝ) :
          cut m r = if |f r| ≤ (m : ℝ) then (f r : ℂ) else 0 := by
        simp [cut, BoundedBorelFunction.truncate_apply, Set.indicator_apply]
      have hlim1 : Tendsto (fun m : ℕ ↦
            ‖P.integral (truncateRpowSymbol (N : ℝ) (Nat.cast_nonneg N) p hp -
              cut m) (x : H)‖ ^ 2)
          atTop (𝓝 (‖((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ p) (x : H) -
            B.rpow hB hB_nn p x‖ ^ 2)) :=
        (((tendsto_const_nhds.sub (tendsto_borelFunc_apply hB hf x)).norm).pow 2).congr fun m ↦ by
          rw [truncate_rpow_eq_integral hB (Nat.cast_nonneg N) hp, pvm_integral_sub,
            _root_.sub_apply]
      have hlim2 : Tendsto (fun m : ℕ ↦
            ∫ r : ℝ, ‖(truncateRpowSymbol (N : ℝ) (Nat.cast_nonneg N) p hp -
              cut m) r‖ ^ 2 ∂(P.diag (x : H)))
          atTop (𝓝 (∫ r : ℝ, ((min (max r 0) (N : ℝ)) ^ p - (max r 0) ^ p) ^ 2
            ∂(P.diag (x : H)))) := by
        refine tendsto_integral_of_dominated_convergence
          (bound := fun r : ℝ ↦ 4 * ((max r 0) ^ p) ^ 2)
          (fun m ↦ ((truncateRpowSymbol (N : ℝ) (Nat.cast_nonneg N) p hp -
            cut m).measurable.norm.pow_const 2).aestronglyMeasurable)
          (hint_x.const_mul 4) (fun m ↦ Eventually.of_forall fun r ↦ ?_)
          (Eventually.of_forall fun r ↦ ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _), _root_.sub_apply,
            truncateRpowSymbol_apply, hcut_apply]
          have h0 : 0 ≤ min (max r 0) (N : ℝ) := le_min (le_max_right r 0) (Nat.cast_nonneg N)
          have hle1 := Real.rpow_le_rpow h0 (min_le_left _ _) hp.le
          have hnn1 := Real.rpow_nonneg h0 p
          split_ifs
          · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith
          · rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hnn1]; nlinarith
        · obtain ⟨M, hM⟩ := exists_nat_ge |f r|
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
          have hrm : |f r| ≤ (m : ℝ) := hM.trans (Nat.cast_le.mpr hm)
          simp only [_root_.sub_apply, truncateRpowSymbol_apply, hcut_apply,
            hrm, ↓reduceIte, f]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact tendsto_nhds_unique hlim1
        (hlim2.congr fun m ↦ (P.norm_sq_integral_apply _ (x : H)).symm)
    simp_rw [hnorm_eq]
    have hdom : Tendsto (fun N : ℕ ↦ ∫ r : ℝ, ((min (max r 0) (N : ℝ)) ^ p - (max r 0) ^ p) ^ 2
        ∂(P.diag (x : H))) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂(P.diag (x : H)))) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun r : ℝ ↦ ((max r 0) ^ p) ^ 2)
        (fun N ↦ (((((measurable_id.max measurable_const).min measurable_const).pow_const p).sub
          (measurable_max_zero_rpow p)).pow_const 2).aestronglyMeasurable)
        hint_x (fun N ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h0 : 0 ≤ min (max r 0) (N : ℝ) := le_min (le_max_right r 0) (Nat.cast_nonneg N)
        nlinarith [Real.rpow_le_rpow h0 (min_le_left _ _) hp.le, Real.rpow_nonneg h0 p]
      · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max r 0)
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
        rw [min_eq_left (hN₀.trans (Nat.cast_le.mpr hN)), sub_self, zero_pow two_ne_zero]
    simpa using hdom
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end Truncation

/-! ### Bounded self-adjoint perturbations and quadratic-form domination -/

section BoundedPerturbation

/-- Bounded perturbation `T + A` of a partial linear map `T : H →ₗ.[ℂ] H` by a bounded operator
`A : H →L[ℂ] H`, defined on `T.domain` by `x ↦ T x + A x`. -/
def addBounded (T : H →ₗ.[ℂ] H) (A : H →L[ℂ] H) : H →ₗ.[ℂ] H where
  domain := T.domain
  toFun := T.toFun + A.toLinearMap.comp T.domain.subtype

omit [CompleteSpace H] in
/-- The domain of `T.addBounded A` is `T.domain`. -/
@[simp]
theorem addBounded_domain (T : H →ₗ.[ℂ] H) (A : H →L[ℂ] H) :
    (T.addBounded A).domain = T.domain := (rfl)

omit [CompleteSpace H] in
/-- Action of `T.addBounded A` on `x ∈ (T.addBounded A).domain`. -/
@[simp]
theorem addBounded_apply (T : H →ₗ.[ℂ] H) (A : H →L[ℂ] H) (x : (T.addBounded A).domain) :
    (T.addBounded A) x = T ⟨(x : H), (addBounded_domain T A) ▸ x.property⟩ + A (x : H) := (rfl)

omit [CompleteSpace H] in
/-- Equivalence between `LinearPMap.addBounded` and `TauCeti`'s `+ᵥ` bounded perturbation. -/
theorem addBounded_eq_vadd (T : H →ₗ.[ℂ] H) (A : H →L[ℂ] H) :
    T.addBounded A = A.toLinearMap +ᵥ T := by
  refine LinearPMap.ext rfl fun x hx1 hx2 ↦ ?_
  change T ⟨x, hx1⟩ + A x = (A.toLinearMap +ᵥ T) ⟨x, hx2⟩
  rw [LinearPMap.vadd_apply, add_comm]; rfl

/-- Bounded Kato–Rellich: adding a bounded self-adjoint operator preserves self-adjointness. -/
theorem isSelfAdjoint_addBounded {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (T.addBounded A) := by
  rw [addBounded_eq_vadd]; exact isSelfAdjoint_perturb_bounded hT hA

/-- Adding a positive bounded operator preserves nonnegativity. -/
theorem isNonnegative_addBounded {T : H →ₗ.[ℂ] H} (hT_nn : T.IsNonnegative) {A : H →L[ℂ] H}
    (hA_nn : 0 ≤ A) : (T.addBounded A).IsNonnegative := by
  rw [isNonnegative_iff]; intro x
  rw [addBounded_apply, inner_add_right, RCLike.re_to_complex, Complex.add_re]
  exact add_nonneg (hT_nn.re_inner_nonneg ⟨(x : H), x.property⟩) (re_inner_nonneg_of_nonneg hA_nn
      (x : H))

/-- For bounded `0 ≤ A`, nonnegative self-adjoint `B`, `α : ℝ`, and `t > 0`, the negative-real
resolvent `R_t = -(B^α + A).resolvent (-t)` maps every `x : H` into `dom(B^α)`. -/
theorem rpow_resolvent_addBounded_mem_domain {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α t : ℝ} (ht : 0 < t) (x : H) :
    let S := (B.rpow hB hB_nn α).addBounded A
    (-S.resolvent (-(t : ℂ))) x ∈ (B.rpow hB hB_nn α).domain := by
  intro S
  have hS := isSelfAdjoint_addBounded (isSelfAdjoint_rpow hB hB_nn α)
    (isSelfAdjoint_of_nonneg hA_nn)
  have hS_nn := isNonnegative_addBounded (isNonnegative_rpow hB hB_nn α) hA_nn
  rw [_root_.neg_apply]
  exact Submodule.neg_mem _
    (resolvent_mem_domain (hS_nn.neg_ofReal_mem_continuousResolventSet hS ht) x)

/-- For bounded `0 ≤ A`, nonnegative self-adjoint `B`, `α > 0`, and `t > 0`, the negative-real
resolvent `R_t = -(B^α + A).resolvent (-t)` maps every `x : H` into `dom(B^(α/2))`. -/
theorem rpow_half_resolvent_addBounded_mem_domain {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (x : H) :
    let S := (B.rpow hB hB_nn α).addBounded A
    (-S.resolvent (-(t : ℂ))) x ∈ (B.rpow hB hB_nn (α / 2)).domain :=
  rpow_domain_le_of_le hB hB_nn (half_pos hα) (half_le_self hα.le)
    (rpow_resolvent_addBounded_mem_domain hB hB_nn hA_nn ht x)

/-- **Exact quadratic-form identity for `B^{α/2} (B^α + A + t I)^{-1}`.** -/
theorem rpow_half_resolvent_addBounded_norm_sq {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (x : H) :
    let S := (B.rpow hB hB_nn α).addBounded A
    let R := -S.resolvent (-(t : ℂ))
    ‖B.rpow hB hB_nn (α / 2)
        ⟨R x, rpow_half_resolvent_addBounded_mem_domain hB hB_nn hA_nn hα ht x⟩‖ ^ 2 =
      (⟪x, (R - t • (R * R) - R * A * R) x⟫_ℂ).re := by
  intro S R
  have hS := isSelfAdjoint_addBounded (isSelfAdjoint_rpow hB hB_nn α)
    (isSelfAdjoint_of_nonneg hA_nn)
  have hS_nn := isNonnegative_addBounded (isNonnegative_rpow hB hB_nn α) hA_nn
  have hz := hS_nn.neg_ofReal_mem_continuousResolventSet hS ht
  have hR_sa : IsSelfAdjoint R := (hS.isSelfAdjoint_resolvent hz (by simp)).neg
  have hmem := rpow_resolvent_addBounded_mem_domain (α := α) hB hB_nn hA_nn ht x
  have hSR : S ⟨R x, hmem⟩ = x - (t : ℂ) • R x := by
    have hRx : (⟨R x, hmem⟩ : S.domain) = -⟨S.resolvent (-(t : ℂ)) x, resolvent_mem_domain hz x⟩ :=
      Subtype.ext rfl
    rw [hRx, map_neg, apply_resolvent hz x]
    simp only [R, S, _root_.neg_apply, neg_sub, _root_.neg_smul, _root_.smul_neg]
  have hBR : B.rpow hB hB_nn α ⟨R x, hmem⟩ = x - (t : ℂ) • R x - A (R x) := eq_sub_of_add_eq hSR
  rw [norm_sq_rpow_half_eq_re_inner hB hB_nn hα ⟨R x, hmem⟩, hBR]; congr 1
  simp only [inner_sub_right, inner_smul_right, _root_.sub_apply, _root_.smul_apply,
    mul_apply_eq_comp]
  rw [isSelfAdjoint_inner_left hR_sa x x, isSelfAdjoint_inner_left hR_sa x (R x),
    isSelfAdjoint_inner_left hR_sa x (A (R x)), ← Complex.coe_smul t (R (R x)), inner_smul_right]

/-- Operator inequality `0 ≤ R_t - t • R_t^2 - R_t A R_t ≤ R_t` for
`R_t = -(B^α + A).resolvent (-t)`. -/
theorem rpow_half_resolvent_addBounded_le {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) :
    let S := (B.rpow hB hB_nn α).addBounded A
    let R := -S.resolvent (-(t : ℂ))
    0 ≤ R - t • (R * R) - R * A * R ∧ R - t • (R * R) - R * A * R ≤ R := by
  intro S R
  have hA_sa := isSelfAdjoint_of_nonneg hA_nn
  have hS := isSelfAdjoint_addBounded (isSelfAdjoint_rpow hB hB_nn α) hA_sa
  have hS_nn := isNonnegative_addBounded (isNonnegative_rpow hB hB_nn α) hA_nn
  have hR_sa : IsSelfAdjoint R :=
    (hS.isSelfAdjoint_resolvent (hS_nn.neg_ofReal_mem_continuousResolventSet hS ht) (by simp)).neg
  have hRR_sa : IsSelfAdjoint (R * R) := by
    change star (R * R) = R * R; rw [star_mul, hR_sa.star_eq]
  have hRR_nn : 0 ≤ R * R := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ⟨hRR_sa.isSymmetric, fun x ↦ by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, mul_apply_eq_comp,
        isSelfAdjoint_inner_left hR_sa (R x) x]; exact inner_self_nonneg⟩
  have hRAR_sa : IsSelfAdjoint (R * A * R) := by
    change star (R * A * R) = R * A * R
    rw [star_mul, star_mul, hR_sa.star_eq, hA_sa.star_eq, mul_assoc]
  have hRAR_nn : 0 ≤ R * A * R := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ⟨hRAR_sa.isSymmetric, fun x ↦ by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        isSelfAdjoint_inner_left hR_sa (A (R x)) x]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nn).re_inner_nonneg_left (R x)⟩
  have htRR_sa : IsSelfAdjoint (t • (R * R)) := by
    change star (t • (R * R)) = t • (R * R)
    rw [← Complex.coe_smul, star_smul, hRR_sa.star_eq]; simp
  have hdiff_sa : IsSelfAdjoint (R - t • (R * R) - R * A * R) := (hR_sa.sub htRR_sa).sub hRAR_sa
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨hdiff_sa.isSymmetric, fun x ↦ ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, isSelfAdjoint_inner_left hdiff_sa x x,
      RCLike.re_to_complex, ← rpow_half_resolvent_addBounded_norm_sq hB hB_nn hA_nn hα ht x]
    exact sq_nonneg _
  · rw [← sub_nonneg, show R - (R - t • (R * R) - R * A * R) = t • (R * R) + R * A * R by abel]
    exact add_nonneg (smul_nonneg ht.le hRR_nn) hRAR_nn

/-- The linear map `x ↦ B^{α/2} (-(B^α + A).resolvent (-t) x)` extends to a bounded operator
`T : H →L[ℂ] H` satisfying `T† T = R_t - t • R_t^2 - R_t A R_t`. -/
theorem continuous_rpow_half_resolvent_addBounded {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) :
    let S := (B.rpow hB hB_nn α).addBounded A
    let R := -S.resolvent (-(t : ℂ))
    ∃ T : H →L[ℂ] H,
      (∀ x : H, T x = B.rpow hB hB_nn (α / 2)
        ⟨R x, rpow_half_resolvent_addBounded_mem_domain hB hB_nn hA_nn hα ht x⟩) ∧
      T.adjoint * T = R - t • (R * R) - R * A * R := by
  intro S R
  have hS := isSelfAdjoint_addBounded (isSelfAdjoint_rpow hB hB_nn α)
    (isSelfAdjoint_of_nonneg hA_nn)
  have hS_nn := isNonnegative_addBounded (isNonnegative_rpow hB hB_nn α) hA_nn
  have hR_le : ‖R‖ ≤ t⁻¹ := by
    simpa [R, norm_neg] using hS_nn.norm_resolvent_neg_ofReal_le hS ht
  let f : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ B.rpow hB hB_nn (α / 2)
        ⟨R x, rpow_half_resolvent_addBounded_mem_domain hB hB_nn hA_nn hα ht x⟩
      map_add' := fun x y ↦ by
        simpa [map_add] using map_add (B.rpow hB hB_nn (α / 2))
          ⟨R x, rpow_half_resolvent_addBounded_mem_domain hB hB_nn hA_nn hα ht x⟩
          ⟨R y, rpow_half_resolvent_addBounded_mem_domain hB hB_nn hA_nn hα ht y⟩
      map_smul' := fun c x ↦ by
        simpa [map_smul] using map_smul (B.rpow hB hB_nn (α / 2)) c
          ⟨R x, rpow_half_resolvent_addBounded_mem_domain hB hB_nn hA_nn hα ht x⟩ }
  have hbd : ∀ x : H, ‖f x‖ ≤ Real.sqrt t⁻¹ * ‖x‖ := fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ht.le)]
    have hdiff_nn := re_inner_nonneg_of_nonneg
      (sub_nonneg.mpr (rpow_half_resolvent_addBounded_le hB hB_nn hA_nn hα ht).2) x
    have hre_le : (⟪x, (R - t • (R * R) - R * A * R) x⟫_ℂ).re ≤ (⟪x, R x⟫_ℂ).re := by
      rw [_root_.sub_apply, inner_sub_right, Complex.sub_re] at hdiff_nn; linarith
    have hR_bd : (⟪x, R x⟫_ℂ).re ≤ ‖R‖ * ‖x‖ ^ 2 := calc
      (⟪x, R x⟫_ℂ).re ≤ ‖⟪x, R x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖R x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖R‖ * ‖x‖) := mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg x)
      _ = ‖R‖ * ‖x‖ ^ 2 := by ring
    change ‖B.rpow hB hB_nn (α / 2) _‖ ^ 2 ≤ _
    rw [rpow_half_resolvent_addBounded_norm_sq hB hB_nn hA_nn hα ht x]
    exact hre_le.trans (hR_bd.trans (mul_le_mul_of_nonneg_right hR_le (sq_nonneg _)))
  let T : H →L[ℂ] H := f.mkContinuous (Real.sqrt t⁻¹) hbd
  refine ⟨T, fun _ ↦ rfl, ContinuousLinearMap.eq_of_diagonal _ _ fun x ↦ ?_⟩
  have hTT : ⟪x, (T.adjoint * T) x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    simp [Complex.ofReal_pow]
  have hdiag : (⟪x, (T.adjoint * T) x⟫_ℂ).re =
      (⟪x, (R - t • (R * R) - R * A * R) x⟫_ℂ).re := by
    rw [hTT, Complex.ofReal_re]
    exact rpow_half_resolvent_addBounded_norm_sq hB hB_nn hA_nn hα ht x
  have h2_im : (⟪x, (R - t • (R * R) - R * A * R) x⟫_ℂ).im = 0 := by
    have hsa := isSelfAdjoint_of_nonneg (rpow_half_resolvent_addBounded_le hB hB_nn hA_nn hα ht).1
    have hconj := inner_conj_symm (𝕜 := ℂ) x ((R - t • (R * R) - R * A * R) x)
    rw [isSelfAdjoint_inner_left hsa x x] at hconj
    exact Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext hdiag (by rw [hTT, Complex.ofReal_im, h2_im])

/-- **Quadratic-form domination:** for bounded `0 ≤ A`, nonnegative self-adjoint `B`, `α > 0`,
and `h ∈ dom(B^α)`, setting `S = B^α + A`, one has `‖B^{α/2} h‖ ≤ ‖S^{1/2} h‖`. -/
theorem norm_rpow_half_le_norm_addBounded_sqrt {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α : ℝ} (hα : 0 < α)
    (h : (B.rpow hB hB_nn α).domain) :
    let S := (B.rpow hB hB_nn α).addBounded A
    let hS := isSelfAdjoint_addBounded (isSelfAdjoint_rpow hB hB_nn α)
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nn).isSelfAdjoint
    let hS_nn := isNonnegative_addBounded (isNonnegative_rpow hB hB_nn α) hA_nn
    ‖B.rpow hB hB_nn (α / 2)
        ⟨(h : H), rpow_domain_le_of_le hB hB_nn (half_pos hα) (half_le_self hα.le) h.property⟩‖ ≤
      ‖S.rpow hS hS_nn (1 / 2)
        ⟨(h : H), rpow_domain_le_of_le hS hS_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
          (by rw [rpow_one hS hS_nn]; exact h.property)⟩‖ := by
  intro S hS hS_nn
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hSdom : (h : H) ∈ (S.rpow hS hS_nn 1).domain := by rw [rpow_one hS hS_nn]; exact h.property
  have hval : S.rpow hS hS_nn 1 ⟨(h : H), hSdom⟩ = S ⟨(h : H), h.property⟩ :=
    (LinearPMap.ext_iff.mp (rpow_one hS hS_nn)).2 (hf := hSdom) (hg := h.property)
  rw [norm_sq_rpow_half_eq_re_inner hB hB_nn hα h,
    norm_sq_rpow_half_eq_re_inner hS hS_nn zero_lt_one ⟨(h : H), hSdom⟩, hval, addBounded_apply,
    inner_add_right, Complex.add_re]
  linarith [re_inner_nonneg_of_nonneg hA_nn (h : H)]

end BoundedPerturbation

end LinearPMap

end
