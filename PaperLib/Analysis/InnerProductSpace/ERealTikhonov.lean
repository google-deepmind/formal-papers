module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# Extended-Real Hilbert-Space Tikhonov Regularization, Vasin Duality, and Bregman Bounds

This module develops convex extended-real Tikhonov regularization for bounded linear operators
`B : H →L[ℝ] K` between real Hilbert (or inner product) spaces `H` and `K`:
\[
  J_{B, y, \alpha, R}(x) = \frac{1}{2} \|B x - y\|^2 + \alpha R(x),
\]
where `α > 0` and `R : H → EReal` is a proper extended-real penalty functional.

It complements `PaperLib.Analysis.InnerProductSpace.Tikhonov` (quadratic Hilbert-space Tikhonov
theory via Lax--Milgram) by covering general nonsmooth and extended-real convex penalties `R`
without differentiability assumptions:

* **Subdifferential scaling (`VariationalAnalysis`)**:
  `VariationalAnalysis.mem_subdifferential_const_mul_pos_iff` and
  `VariationalAnalysis.smul_mem_subdifferential_const_mul_pos_iff` for positive scalar multiples
  of `R`.
* **Structural regularity & existence**: epigraph convexity, sequential weak lower semicontinuity
  (`TauCeti.SeqLowerSemicontinuous` on `WeakSpace ℝ H`), norm coercivity (`TauCeti.IsNormCoercive`),
  `(α * m)`-strong convexity (`VariationalAnalysis.IsStronglyConvexWith`), and Tonelli direct-method
  existence (`ContinuousLinearMap.exists_isMinOn_erealTikhonovFunctional`).
* **Elementary first-order Fermat rule**: necessary and sufficient characterization
  `-B† (B x₀ - y) ∈ α • ∂R(x₀)` without dual constraint qualification, together with exact
  quadratic residual excess when `x₀` satisfies the normal inclusion.
* **Strong convexity, Looney minimizing-sequence convergence, and joint continuity**:
  sharp `(α * m / 2)` quadratic growth, uniqueness, `ContinuousLinearMap.erealTikhonovMinimizer`,
  Looney-type norm convergence of minimizing sequences, and joint norm continuity of
  `(B, y) ↦ B.erealTikhonovMinimizer ... y`.
* **Convex scalar Ivanov--Tikhonov equivalence (Vasin's theorem)**: reduction between constrained
  minimization over `{x | g x ≤ r}` and penalized Tikhonov minimization under Slater's condition
  (`TauCeti.HasSlaterCondition`), in both real-valued and extended-real forms, plus the squared-norm
  specialization `‖x‖ ^ 2 ≤ r`.
* **Set-valued extended-real Bregman distance & Burger--Osher bounds**: nonnegativity of
  `InnerProductSpace.erealBregmanDistance`, optimality under the adjoint source condition
  `A† w ∈ ∂R(x†)`, and explicit residual/Bregman error bounds for noisy Tikhonov minimizers.
* **Infinite-dimensional witness & sharpness**: positive witness on `lp (fun _ : ℕ ↦ ℝ) 2` and
  counterexamples showing failure of minimizer continuity without strong convexity and failure of
  Lagrange--Ivanov duality without Slater's condition.

## Main declarations

* `VariationalAnalysis.mem_subdifferential_const_mul_pos_iff`,
  `VariationalAnalysis.smul_mem_subdifferential_const_mul_pos_iff`
* `ContinuousLinearMap.erealTikhonovFunctional`,
  `ContinuousLinearMap.erealTikhonovFunctional_def`,
  `ContinuousLinearMap.convex_epigraph_erealTikhonovFunctional`,
  `ContinuousLinearMap.isWeakSeqLowerSemicontinuous_erealTikhonovFunctional`,
  `ContinuousLinearMap.isNormCoercive_erealTikhonovFunctional`,
  `ContinuousLinearMap.isStronglyConvexWith_erealTikhonovFunctional`
* `ContinuousLinearMap.exists_isMinOn_erealTikhonovFunctional`,
  `ContinuousLinearMap.isMinOn_erealTikhonovFunctional_iff_mem_subdifferential`,
  `ContinuousLinearMap.erealTikhonovFunctional_sub_ge_of_isMinOn`
* `ContinuousLinearMap.existsUnique_isMinOn_erealTikhonovFunctional`,
  `ContinuousLinearMap.erealTikhonovMinimizer`,
  `ContinuousLinearMap.erealTikhonovMinimizer_spec`,
  `ContinuousLinearMap.erealTikhonovMinimizer_eq`,
  `ContinuousLinearMap.tendsto_erealTikhonovMinimizer`
* `ContinuousLinearMap.ivanov_equiv_tikhonov_of_hasSlater`,
  `ContinuousLinearMap.erealIvanov_equiv_tikhonov_of_hasSlater`,
  `ContinuousLinearMap.vasin_normSq_equiv_tikhonov`
* `InnerProductSpace.erealBregmanDistance`,
  `InnerProductSpace.erealBregmanDistance_nonneg`,
  `InnerProductSpace.isMinOn_of_adjoint_mem_subdifferential`,
  `InnerProductSpace.norm_apply_erealTikhonov_sub_le_of_source`,
  `InnerProductSpace.erealBregmanDistance_erealTikhonov_le_of_source`
* `ContinuousLinearMap.exists_infiniteDim_erealTikhonov_witness`,
  `ContinuousLinearMap.not_continuous_erealTikhonovMinimizer_without_strongConvex`,
  `ContinuousLinearMap.not_ivanov_lagrange_without_slater`

## References

* Clemens Arndt, *Regularization Theory of the Analytic Deep Prior Approach*, arXiv:2205.06493
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology
open scoped InnerProductSpace

namespace VariationalAnalysis

section SubdifferentialScale

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- Positive scalar scaling of the subdifferential for an arbitrary bilinear pairing `B`:
`g ∈ ∂(c • f)(x)` iff `c⁻¹ • g ∈ ∂f(x)` (`0 < c`). -/
theorem mem_subdifferential_const_mul_pos_iff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    {c : ℝ} (hc : 0 < c) {x : E} {g : F} :
    g ∈ TauCeti.subdifferential B (fun z ↦ (c : EReal) * f z) x ↔
      c⁻¹ • g ∈ TauCeti.subdifferential B f x := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  cases hfx : f x with
  | bot => simp [EReal.coe_mul_bot_of_pos hc]
  | top => simp [EReal.coe_mul_top_of_pos hc]
  | coe rx =>
    simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true,
      EReal.coe_ne_top, true_and]
    refine forall_congr' fun x' ↦ ?_
    cases hfx' : f x' with
    | top => simp [EReal.coe_mul_top_of_pos hc]
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, ← EReal.coe_add, ← EReal.coe_add]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
        fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff, map_smul, smul_eq_mul]
      have hne : c ≠ 0 := hc.ne'
      exact ⟨fun h ↦ by
        have hm := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le
        field_simp [hne] at hm ⊢
        linarith,
      fun h ↦ by
        have hm := mul_le_mul_of_nonneg_left h hc.le
        field_simp [hne] at hm ⊢
        linarith⟩

/-- Equivalent formulation of positive scalar subdifferential scaling:
`c • g ∈ ∂(c • f)(x)` iff `g ∈ ∂f(x)` (`0 < c`). -/
theorem smul_mem_subdifferential_const_mul_pos_iff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    {c : ℝ} (hc : 0 < c) {x : E} {g : F} :
    c • g ∈ TauCeti.subdifferential B (fun z ↦ (c : EReal) * f z) x ↔
      g ∈ TauCeti.subdifferential B f x := by
  rw [mem_subdifferential_const_mul_pos_iff B hc, inv_smul_smul₀ hc.ne']

end SubdifferentialScale

end VariationalAnalysis

namespace ContinuousLinearMap

/-! ### Extended-Real Tikhonov Functional and Regularity -/

section CoerciveScale

variable {H : Type*} [NormedAddCommGroup H]

/-- Scaling by `0 < α` preserves global norm coercivity. -/
theorem isNormCoercive_const_mul_pos {R : H → EReal} {α : ℝ} (hα : 0 < α)
    (hR : TauCeti.IsNormCoercive R) :
    TauCeti.IsNormCoercive (fun x : H ↦ (α : EReal) * R x) := by
  rw [TauCeti.isNormCoercive_iff]
  intro t
  refine (TauCeti.isNormCoercive_iff.mp hR (t / α)).subset fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx ⊢
  cases hRx : R x with
  | bot => simp
  | top =>
    rw [hRx, EReal.coe_mul_top_of_pos hα] at hx
    exact absurd hx (not_le_of_gt (EReal.coe_lt_top t))
  | coe r =>
    rw [hRx, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hx
    rw [EReal.coe_le_coe_iff]
    exact (le_div_iff₀ hα).mpr (by linarith)

end CoerciveScale

section Functional

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Extended-real Tikhonov objective functional
`J(x) = (1 / 2) * ‖B x - y‖ ^ 2 + α * R(x)` for a bounded linear operator `B : H →L[ℝ] K`,
datum `y : K`, weight `α : ℝ`, and extended-real penalty `R : H → EReal`. -/
noncomputable def erealTikhonovFunctional (B : H →L[ℝ] K) (y : K) (α : ℝ) (R : H → EReal)
    (x : H) : EReal :=
  (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) + (α : EReal) * R x

/-- Definitional formula for `ContinuousLinearMap.erealTikhonovFunctional`. -/
theorem erealTikhonovFunctional_def (B : H →L[ℝ] K) (y : K) (α : ℝ) (R : H → EReal) (x : H) :
    B.erealTikhonovFunctional y α R x =
      (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) + (α : EReal) * R x := rfl

@[simp, grind =]
theorem erealTikhonovFunctional_zero_param (B : H →L[ℝ] K) (y : K) (R : H → EReal) (x : H) :
    B.erealTikhonovFunctional y 0 R x = (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) := by
  simp [erealTikhonovFunctional_def]

@[simp, grind =]
theorem erealTikhonovFunctional_zero_op (y : K) (α : ℝ) (R : H → EReal) (x : H) :
    (0 : H →L[ℝ] K).erealTikhonovFunctional y α R x =
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) + (α : EReal) * R x := by
  simp [erealTikhonovFunctional_def]

/-- Nonnegativity of `B.erealTikhonovFunctional y α R` when `0 ≤ α` and `∀ z, 0 ≤ R z`. -/
theorem erealTikhonovFunctional_nonneg (B : H →L[ℝ] K) (y : K) {α : ℝ} (hα : 0 ≤ α)
    {R : H → EReal} (hR : ∀ z, 0 ≤ R z) (x : H) :
    0 ≤ B.erealTikhonovFunctional y α R x := by
  rw [erealTikhonovFunctional_def]
  have h1 : (0 : EReal) ≤ (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  have h2 : (0 : EReal) ≤ (α : EReal) * R x :=
    mul_nonneg (EReal.coe_nonneg.mpr hα) (hR x)
  exact add_nonneg h1 h2

/-- If `0 ≤ α` and `R` never takes `⊥`, neither does `B.erealTikhonovFunctional y α R`. -/
theorem erealTikhonovFunctional_ne_bot (B : H →L[ℝ] K) (y : K) {α : ℝ} (hα : 0 ≤ α)
    {R : H → EReal} (hR : ∀ z, R z ≠ ⊥) (x : H) :
    B.erealTikhonovFunctional y α R x ≠ ⊥ := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · rw [erealTikhonovFunctional_zero_param]
    exact EReal.coe_ne_bot _
  · rw [erealTikhonovFunctional_def]
    refine EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, fun hbot ↦ ?_⟩
    cases hRx : R x with
    | bot => exact hR x hRx
    | top =>
      rw [hRx, EReal.coe_mul_top_of_pos hpos] at hbot
      simp at hbot
    | coe r =>
      rw [hRx, ← EReal.coe_mul] at hbot
      exact EReal.coe_ne_bot _ hbot

private lemma erealTikhonovFunctional_eq_top_of_eq_top (B : H →L[ℝ] K) (y : K) {α : ℝ}
    (hα : 0 < α) {R : H → EReal} {x : H} (hx : R x = ⊤) :
    B.erealTikhonovFunctional y α R x = ⊤ := by
  rw [erealTikhonovFunctional_def, hx, EReal.coe_mul_top_of_pos hα, EReal.coe_add_top]

private lemma erealTikhonovFunctional_ne_top (B : H →L[ℝ] K) (y : K) {α : ℝ}
    {R : H → EReal} (hR_bot : ∀ z, R z ≠ ⊥) {x : H} (hx : R x ≠ ⊤) :
    B.erealTikhonovFunctional y α R x ≠ ⊤ := by
  rw [erealTikhonovFunctional_def, ← EReal.coe_toReal hx (hR_bot x), ← EReal.coe_mul,
    ← EReal.coe_add]
  exact EReal.coe_ne_top _

private lemma erealTikhonovFunctional_eq_coe (B : H →L[ℝ] K) (y : K) (α : ℝ)
    {R : H → EReal} (hR_bot : ∀ z, R z ≠ ⊥) {x : H} (hx : R x ≠ ⊤) :
    B.erealTikhonovFunctional y α R x =
      (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 + α * (R x).toReal : ℝ) : EReal) := by
  conv_lhs =>
    rw [erealTikhonovFunctional_def, ← EReal.coe_toReal hx (hR_bot x), ← EReal.coe_mul,
      ← EReal.coe_add]

private lemma erealTikhonovFunctional_toReal (B : H →L[ℝ] K) (y : K) (α : ℝ)
    {R : H → EReal} (hR_bot : ∀ z, R z ≠ ⊥) {x : H} (hx : R x ≠ ⊤) :
    (B.erealTikhonovFunctional y α R x).toReal =
      (1 / 2 : ℝ) * ‖B x - y‖ ^ 2 + α * (R x).toReal := by
  rw [B.erealTikhonovFunctional_eq_coe y α hR_bot hx, EReal.toReal_coe]

private lemma apply_ne_top_of_isMinOn_erealTikhonov (B : H →L[ℝ] K) (y : K) {α : ℝ}
    (hα : 0 < α) {R : H → EReal} (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    {x₀ : H} (hmin : IsMinOn (B.erealTikhonovFunctional y α R) univ x₀) : R x₀ ≠ ⊤ := by
  obtain ⟨x₁, hx₁⟩ := hR_dom
  intro htop
  have hle := isMinOn_iff.mp hmin x₁ (mem_univ x₁)
  rw [B.erealTikhonovFunctional_eq_top_of_eq_top y hα htop,
    B.erealTikhonovFunctional_eq_coe y α hR_bot hx₁] at hle
  exact EReal.coe_ne_top _ (top_le_iff.mp hle)

/-- Real quadratic misfit `x ↦ (1 / 2) * ‖B x - y‖ ^ 2` is convex and continuous on `H`. -/
private lemma convexOn_half_norm_sq_sub (B : H →L[ℝ] K) (y : K) :
    ConvexOn ℝ univ (fun x : H ↦ (1 / 2 : ℝ) * ‖B x - y‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  have hlin : B (a • x + b • z) - y = a • (B x - y) + b • (B z - y) := by
    calc B (a • x + b • z) - y
        = a • B x + b • B z - (a + b) • y := by rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (B x - y) + b • (B z - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖B (a • x + b • z) - y‖ ≤ a * ‖B x - y‖ + b * ‖B z - y‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hsq : ‖B (a • x + b • z) - y‖ ^ 2 ≤ (a * ‖B x - y‖ + b * ‖B z - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (a * ‖B x - y‖ + b * ‖B z - y‖) ^ 2 ≤
      a * ‖B x - y‖ ^ 2 + b * ‖B z - y‖ ^ 2 := by
    have hmul : a * ‖B x - y‖ ^ 2 + b * ‖B z - y‖ ^ 2 - (a * ‖B x - y‖ + b * ‖B z - y‖) ^ 2 =
        a * b * (‖B x - y‖ - ‖B z - y‖) ^ 2 := by
      linear_combination (a * ‖B x - y‖ ^ 2 + b * ‖B z - y‖ ^ 2) * hab.symm
    have : 0 ≤ a * b * (‖B x - y‖ - ‖B z - y‖) ^ 2 := by positivity
    linarith
  simp only [smul_eq_mul]
  linarith

/-- Epigraph convexity of `B.erealTikhonovFunctional y α R` for `0 ≤ α` and convex `R`. -/
theorem convex_epigraph_erealTikhonovFunctional (B : H →L[ℝ] K) (y : K) {α : ℝ} (hα : 0 ≤ α)
    {R : H → EReal} (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) :
    Convex ℝ {p : H × ℝ | B.erealTikhonovFunctional y α R p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, t₁⟩ hp ⟨x₂, t₂⟩ hq a b ha hb hab
  simp only [mem_ofPred_eq] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hq_conv := (convexOn_half_norm_sq_sub B y).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hq_conv
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp only [erealTikhonovFunctional_zero_param, EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  · have htop₁ : R x₁ ≠ ⊤ := fun htop ↦ by
      rw [B.erealTikhonovFunctional_eq_top_of_eq_top y hpos htop] at hp
      exact EReal.coe_ne_top t₁ (top_le_iff.mp hp)
    have htop₂ : R x₂ ≠ ⊤ := fun htop ↦ by
      rw [B.erealTikhonovFunctional_eq_top_of_eq_top y hpos htop] at hq
      exact EReal.coe_ne_top t₂ (top_le_iff.mp hq)
    rw [B.erealTikhonovFunctional_eq_coe y α hR_bot htop₁, EReal.coe_le_coe_iff] at hp
    rw [B.erealTikhonovFunctional_eq_coe y α hR_bot htop₂, EReal.coe_le_coe_iff] at hq
    have hR_comb := TauCeti.le_coe_of_convex_epigraph hR_conv htop₁ htop₂ ha hb hab
    have hcomb_top : R (a • x₁ + b • x₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hR_comb
    rw [← EReal.coe_toReal hcomb_top (hR_bot _), EReal.coe_le_coe_iff] at hR_comb
    rw [B.erealTikhonovFunctional_eq_coe y α hR_bot hcomb_top, EReal.coe_le_coe_iff]
    nlinarith

/-- Sequential weak lower semicontinuity of `B.erealTikhonovFunctional y α R` for `0 ≤ α`. -/
theorem isWeakSeqLowerSemicontinuous_erealTikhonovFunctional (B : H →L[ℝ] K) (y : K)
    {α : ℝ} (hα : 0 ≤ α) {R : H → EReal}
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w))) :
    TauCeti.SeqLowerSemicontinuous
      (fun w ↦ B.erealTikhonovFunctional y α R ((toWeakSpace ℝ H).symm w)) := by
  have hquad_cont : Continuous (fun x : H ↦ (1 / 2 : ℝ) * ‖B x - y‖ ^ 2) := by fun_prop
  have hquad_wlsc :
      TauCeti.SeqLowerSemicontinuous
        (fun w ↦ (((1 / 2 : ℝ) * ‖B ((toWeakSpace ℝ H).symm w) - y‖ ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp hquad_cont).lowerSemicontinuous
      |>.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph
        (convexOn_half_norm_sq_sub B y).convex_epigraph_coe
  exact hquad_wlsc.ereal_add (hR_lsc.ereal_const_mul hα)

/-- Norm coercivity of `B.erealTikhonovFunctional y α R` when `0 < α` and `R` is norm-coercive. -/
theorem isNormCoercive_erealTikhonovFunctional (B : H →L[ℝ] K) (y : K) {α : ℝ} (hα : 0 < α)
    {R : H → EReal} (hR : TauCeti.IsNormCoercive R) :
    TauCeti.IsNormCoercive (B.erealTikhonovFunctional y α R) := by
  refine (isNormCoercive_const_mul_pos hα hR).mono fun x ↦ ?_
  rw [erealTikhonovFunctional_def]
  have hnn : (0 : EReal) ≤ (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  simpa using add_le_add hnn (le_refl ((α : EReal) * R x))

/-- `(α * m)`-strong convexity of `B.erealTikhonovFunctional y α R` when `0 < α` and `R` is
`m`-strongly convex (`m : ℝ`, `∀ z, R z ≠ ⊥`). -/
theorem isStronglyConvexWith_erealTikhonovFunctional (B : H →L[ℝ] K) (y : K)
    {α m : ℝ} (hα : 0 < α) {R : H → EReal}
    (hR : VariationalAnalysis.IsStronglyConvexWith m R) (hR_bot : ∀ z, R z ≠ ⊥) :
    VariationalAnalysis.IsStronglyConvexWith (α * m) (B.erealTikhonovFunctional y α R) := by
  have hbot_J := B.erealTikhonovFunctional_ne_bot y hα.le hR_bot
  rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hbot_J]
  intro x z hx hz a b ha hb hab
  have hRx : R x ≠ ⊤ := fun ht ↦ hx (B.erealTikhonovFunctional_eq_top_of_eq_top y hα ht)
  have hRz : R z ≠ ⊤ := fun ht ↦ hz (B.erealTikhonovFunctional_eq_top_of_eq_top y hα ht)
  have hR_comb := (VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hR_bot).mp hR
    hRx hRz ha hb hab
  have hR_comb_top : R (a • x + b • z) ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_coe] at hR_comb
    exact EReal.coe_ne_top _ (top_le_iff.mp hR_comb)
  rw [← EReal.coe_toReal hR_comb_top (hR_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hR_comb
  have hJ_comb_top : B.erealTikhonovFunctional y α R (a • x + b • z) ≠ ⊤ :=
    B.erealTikhonovFunctional_ne_top y hR_bot hR_comb_top
  rw [← EReal.coe_toReal hJ_comb_top (hbot_J _), ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hq := (convexOn_half_norm_sq_sub B y).2 (mem_univ x) (mem_univ z) ha hb hab
  simp only [smul_eq_mul] at hq
  rw [B.erealTikhonovFunctional_toReal y α hR_bot hR_comb_top,
    B.erealTikhonovFunctional_toReal y α hR_bot hRx,
    B.erealTikhonovFunctional_toReal y α hR_bot hRz]
  have hmul := mul_le_mul_of_nonneg_left hR_comb hα.le
  nlinarith

end Functional

/-! ### Existence, Fermat Rule, and Exact Quadratic Excess -/

section Optimality

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Exact quadratic expansion of `(1 / 2) * ‖B z - y‖ ^ 2` around `x₀` in inner-product form. -/
private lemma half_norm_sub_sq_expand (B : H →L[ℝ] K) (y : K) (x₀ z : H) :
    (1 / 2 : ℝ) * ‖B z - y‖ ^ 2 - (1 / 2 : ℝ) * ‖B x₀ - y‖ ^ 2 =
      ⟪B x₀ - y, B (z - x₀)⟫_ℝ + (1 / 2 : ℝ) * ‖B (z - x₀)‖ ^ 2 := by
  have hsplit : B z - y = (B x₀ - y) + B (z - x₀) := by rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real]
  ring

/-- Adjoint form of the exact quadratic expansion of `(1 / 2) * ‖B z - y‖ ^ 2`. -/
private lemma half_norm_sub_sq_expand_adjoint [CompleteSpace H] [CompleteSpace K]
    (B : H →L[ℝ] K) (y : K) (x₀ z : H) :
    (1 / 2 : ℝ) * ‖B z - y‖ ^ 2 - (1 / 2 : ℝ) * ‖B x₀ - y‖ ^ 2 =
      ⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ + (1 / 2 : ℝ) * ‖B (z - x₀)‖ ^ 2 := by
  rw [half_norm_sub_sq_expand, ContinuousLinearMap.adjoint_inner_left]

/-- **Existence of Tikhonov minimizers** via Tonelli's direct method for sequentially weakly lower
semicontinuous and norm-coercive penalties `R : H → EReal` (`0 < α`). -/
theorem exists_isMinOn_erealTikhonovFunctional [CompleteSpace H]
    (B : H →L[ℝ] K) (y : K) {α : ℝ} (hα : 0 < α) {R : H → EReal}
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R) :
    ∃ x₀ : H, IsMinOn (B.erealTikhonovFunctional y α R) univ x₀ := by
  obtain ⟨x₀, -, hmin, -⟩ := TauCeti.exists_isMinOn_of_seqLowerSemicontinuousOn_toWeakSpace
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace ⟨0, mem_univ 0⟩
    (by
      rw [image_univ_of_surjective (toWeakSpace ℝ H).surjective]
      exact isClosed_univ.isSeqClosed)
    ((B.isWeakSeqLowerSemicontinuous_erealTikhonovFunctional y hα.le
      hR_lsc).seqLowerSemicontinuousOn _)
    (Or.inr ((B.isNormCoercive_erealTikhonovFunctional y hα hR_coerc).isNormCoerciveOn univ))
  exact ⟨x₀, hmin⟩

/-- **First-order sufficiency with exact residual excess**: if `v ∈ ∂R(x₀)` and
`-(B† (B x₀ - y)) = α • v`, then `J(x) ≥ J(x₀) + (1 / 2) * ‖B (x - x₀)‖ ^ 2` for every `x : H`. -/
theorem erealTikhonovFunctional_ge_add_quad_of_mem_subdifferential [CompleteSpace H]
    [CompleteSpace K] (B : H →L[ℝ] K) (y : K) {α : ℝ} (hα : 0 < α) {R : H → EReal} {x₀ v : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) R x₀)
    (heq : -(B.adjoint (B x₀ - y)) = α • v) (x : H) :
    B.erealTikhonovFunctional y α R x₀ + (((1 / 2 : ℝ) * ‖B (x - x₀)‖ ^ 2 : ℝ) : EReal) ≤
      B.erealTikhonovFunctional y α R x := by
  have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hv x
  rw [innerₗ_apply_apply] at hsub
  have hmul : (α : EReal) * (R x₀ + (⟪x - x₀, v⟫_ℝ : EReal)) ≤ (α : EReal) * R x :=
    mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.mpr hα.le)
  have hR_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hv
  have hR_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv
  have hdist : (α : EReal) * (R x₀ + (⟪x - x₀, v⟫_ℝ : EReal)) =
      (α : EReal) * R x₀ + ((α * ⟪x - x₀, v⟫_ℝ : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hR_top hR_bot, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, mul_add]
  rw [hdist] at hmul
  have hexp := half_norm_sub_sq_expand_adjoint B y x₀ x
  have hinner : α * ⟪x - x₀, v⟫_ℝ = -⟪B.adjoint (B x₀ - y), x - x₀⟫_ℝ := by
    calc α * ⟪x - x₀, v⟫_ℝ
        = ⟪x - x₀, α • v⟫_ℝ := (real_inner_smul_right _ _ _).symm
      _ = ⟪x - x₀, -(B.adjoint (B x₀ - y))⟫_ℝ := by rw [← heq]
      _ = -⟪B.adjoint (B x₀ - y), x - x₀⟫_ℝ := by rw [inner_neg_right, real_inner_comm]
  have hq : (((1 / 2 : ℝ) * ‖B x₀ - y‖ ^ 2 : ℝ) : EReal) +
        (((1 / 2 : ℝ) * ‖B (x - x₀)‖ ^ 2 : ℝ) : EReal) =
      (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) + ((α * ⟪x - x₀, v⟫_ℝ : ℝ) : EReal) := by
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith
  calc B.erealTikhonovFunctional y α R x₀ + (((1 / 2 : ℝ) * ‖B (x - x₀)‖ ^ 2 : ℝ) : EReal)
      = ((((1 / 2 : ℝ) * ‖B x₀ - y‖ ^ 2 : ℝ) : EReal) +
          (((1 / 2 : ℝ) * ‖B (x - x₀)‖ ^ 2 : ℝ) : EReal)) + (α : EReal) * R x₀ := by
          rw [erealTikhonovFunctional_def]; ac_rfl
    _ = (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) +
          (((α * ⟪x - x₀, v⟫_ℝ : ℝ) : EReal) + (α : EReal) * R x₀) := by rw [hq]; ac_rfl
    _ = (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) +
          ((α : EReal) * R x₀ + ((α * ⟪x - x₀, v⟫_ℝ : ℝ) : EReal)) := by
          rw [add_comm ((α * _ : ℝ) : EReal)]
    _ ≤ (((1 / 2 : ℝ) * ‖B x - y‖ ^ 2 : ℝ) : EReal) + (α : EReal) * R x :=
          add_le_add (le_refl _) hmul
    _ = B.erealTikhonovFunctional y α R x := (B.erealTikhonovFunctional_def y α R x).symm

/-- **Elementary Fermat rule for extended-real Tikhonov regularization**: under epigraph convexity
and properness of `R`, `x₀` minimizes `B.erealTikhonovFunctional y α R` over `H` iff
`-(α⁻¹ • B† (B x₀ - y)) ∈ ∂R(x₀)` (equivalently `-B† (B x₀ - y) ∈ α • ∂R(x₀)`). -/
theorem isMinOn_erealTikhonovFunctional_iff_mem_subdifferential
    [CompleteSpace H] [CompleteSpace K]
    (B : H →L[ℝ] K) (y : K) {α : ℝ} (hα : 0 < α) {R : H → EReal}
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) (x₀ : H) :
    IsMinOn (B.erealTikhonovFunctional y α R) univ x₀ ↔
      (-(α⁻¹ • B.adjoint (B x₀ - y))) ∈ TauCeti.subdifferential (innerₗ H) R x₀ := by
  constructor
  · intro hmin
    have hx₀_top : R x₀ ≠ ⊤ :=
      B.apply_ne_top_of_isMinOn_erealTikhonov y hα hR_bot hR_dom hmin
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hR_bot hx₀_top]
    intro z hz
    have hray : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ t * ⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ + (t ^ 2 / 2) * ‖B (z - x₀)‖ ^ 2 +
          α * t * ((R z).toReal - (R x₀).toReal) := fun t ht ↦ by
      set xt : H := (1 - t) • x₀ + t • z
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
      have hR_comb := TauCeti.le_coe_of_convex_epigraph hR_conv hx₀_top hz h1t ht.1.le
        (sub_add_cancel 1 t)
      have hxt_top : R xt ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hR_comb
      rw [← EReal.coe_toReal hxt_top (hR_bot xt), EReal.coe_le_coe_iff] at hR_comb
      have hmin_xt := isMinOn_iff.mp hmin xt (mem_univ xt)
      rw [B.erealTikhonovFunctional_eq_coe y α hR_bot hx₀_top,
        B.erealTikhonovFunctional_eq_coe y α hR_bot hxt_top, EReal.coe_le_coe_iff] at hmin_xt
      have hdiff_xt : xt - x₀ = t • (z - x₀) := by dsimp [xt]; module
      have hexp := half_norm_sub_sq_expand_adjoint B y x₀ xt
      rw [hdiff_xt, real_inner_smul_right, map_smul, norm_smul, Real.norm_of_nonneg ht.1.le,
        mul_pow] at hexp
      nlinarith
    have hdiv : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ ⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ + (t / 2) * ‖B (z - x₀)‖ ^ 2 +
          α * ((R z).toReal - (R x₀).toReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hr := hray t ht
      have hfac : t * ⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ + (t ^ 2 / 2) * ‖B (z - x₀)‖ ^ 2 +
            α * t * ((R z).toReal - (R x₀).toReal) =
          t * (⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ + (t / 2) * ‖B (z - x₀)‖ ^ 2 +
            α * ((R z).toReal - (R x₀).toReal)) := by ring
      rw [hfac] at hr
      exact (mul_nonneg_iff_of_pos_left ht.1).mp hr
    have hlim : Tendsto (fun t : ℝ ↦ ⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ +
          (t / 2) * ‖B (z - x₀)‖ ^ 2 + α * ((R z).toReal - (R x₀).toReal))
        (𝓝[>] (0 : ℝ))
        (𝓝 (⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ + (0 / 2) * ‖B (z - x₀)‖ ^ 2 +
          α * ((R z).toReal - (R x₀).toReal))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have h0 := ge_of_tendsto hlim hdiv
    simp only [zero_div, zero_mul, add_zero] at h0
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_smul_right, neg_mul_eq_mul_neg]
    have hmul : 0 ≤ α⁻¹ * (⟪B.adjoint (B x₀ - y), z - x₀⟫_ℝ + α * ((R z).toReal - (R x₀).toReal)) :=
      mul_nonneg (inv_pos.mpr hα).le h0
    rw [mul_add, inv_mul_cancel_left₀ hα.ne'] at hmul
    rw [real_inner_comm] at hmul
    linarith
  · intro hv
    refine isMinOn_iff.mpr fun x _ ↦ ?_
    have hq := B.erealTikhonovFunctional_ge_add_quad_of_mem_subdifferential y hα hv
      (by rw [smul_neg, smul_inv_smul₀ hα.ne']) x
    have hnn : (0 : EReal) ≤ (((1 / 2 : ℝ) * ‖B (x - x₀)‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    simpa only [add_zero] using
      (add_le_add (le_refl (B.erealTikhonovFunctional y α R x₀)) hnn).trans hq

/-- Sharp quadratic growth at a minimizer `x₀` when `0 < α` and `R` is `m`-strongly convex
(`m : ℝ`, `∀ z, R z ≠ ⊥`): `((α * m) / 2) * ‖x - x₀‖ ^ 2 ≤ (J x).toReal - (J x₀).toReal`. -/
theorem erealTikhonovFunctional_sub_ge_of_isMinOn
    (B : H →L[ℝ] K) (y : K) {α m : ℝ} (hα : 0 < α) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R) (hR_bot : ∀ z, R z ≠ ⊥)
    {x₀ : H} (hx₀_top : R x₀ ≠ ⊤)
    (hmin : IsMinOn (B.erealTikhonovFunctional y α R) univ x₀) {x : H} (hx_top : R x ≠ ⊤) :
    ((α * m) / 2) * ‖x - x₀‖ ^ 2 ≤
      (B.erealTikhonovFunctional y α R x).toReal - (B.erealTikhonovFunctional y α R x₀).toReal := by
  have hJ_sc := B.isStronglyConvexWith_erealTikhonovFunctional y hα hR_sc hR_bot
  have hx₀_J : B.erealTikhonovFunctional y α R x₀ ≠ ⊤ :=
    B.erealTikhonovFunctional_ne_top y hR_bot hx₀_top
  have hx_J : B.erealTikhonovFunctional y α R x ≠ ⊤ :=
    B.erealTikhonovFunctional_ne_top y hR_bot hx_top
  have hJ_prop : VariationalAnalysis.IsProperPotential (B.erealTikhonovFunctional y α R) :=
    ⟨B.erealTikhonovFunctional_ne_bot y hα.le hR_bot, x₀, hx₀_J⟩
  have hzero : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (B.erealTikhonovFunctional y α R) x₀ :=
    (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hJ_prop).mpr hmin
  have hpar := hJ_sc.toReal_add_inner_add_sq_le hzero hx_J
  simp only [inner_zero_right, add_zero] at hpar
  linarith

/-- **Looney's minimizing-sequence theorem for strongly convex Tikhonov functionals**:
if `(x n)` eventually stays finite under `R` and `(J (x n)).toReal → (J x₀).toReal`, then
`x n → x₀` in norm. -/
theorem tendsto_of_erealTikhonovFunctional_minimizing
    (B : H →L[ℝ] K) (y : K) {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R) (hR_bot : ∀ z, R z ≠ ⊥)
    {x₀ : H} (hx₀_top : R x₀ ≠ ⊤) (hmin : IsMinOn (B.erealTikhonovFunctional y α R) univ x₀)
    {u : ℕ → H} (hu_top : ∀ᶠ n in atTop, R (u n) ≠ ⊤)
    (hu_lim : Tendsto (fun n ↦ (B.erealTikhonovFunctional y α R (u n)).toReal) atTop
      (𝓝 (B.erealTikhonovFunctional y α R x₀).toReal)) :
    Tendsto u atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff : Tendsto (fun n ↦ (2 / (α * m)) *
      ((B.erealTikhonovFunctional y α R (u n)).toReal -
        (B.erealTikhonovFunctional y α R x₀).toReal)) atTop (𝓝 0) := by
    have h0 := (hu_lim.sub_const ((B.erealTikhonovFunctional y α R x₀).toReal)).const_mul
      (2 / (α * m))
    simpa only [sub_self, mul_zero] using h0
  have hsq : Tendsto (fun n ↦ ‖u n - x₀‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hdiff
    filter_upwards [hu_top] with n hnt
    have hg := B.erealTikhonovFunctional_sub_ge_of_isMinOn y hα hR_sc hR_bot hx₀_top hmin hnt
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hα hm)]
    linarith
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end Optimality

/-! ### Uniqueness, Canonical Minimizer, and Looney Continuity -/

private lemma tendsto_half_norm_sub_sq_perturbation {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K] {B : ℕ → H →L[ℝ] K}
    {B₀ : H →L[ℝ] K} {y : ℕ → K} {y₀ : K} {x : ℕ → H} {C : ℝ} (hC : ∀ n, ‖x n‖ ≤ C)
    (hB : Tendsto B atTop (𝓝 B₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦
        (1 / 2 : ℝ) * ‖B₀ (x n) - y₀‖ ^ 2 - (1 / 2 : ℝ) * ‖B n (x n) - y n‖ ^ 2)
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC 0)
  have hdiff_norm : Tendsto (fun n ↦ ‖(B₀ (x n) - y₀) - (B n (x n) - y n)‖) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦ C * ‖B n - B₀‖ + ‖y n - y₀‖) atTop (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hB).const_mul C
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hy
      simpa only [mul_zero, add_zero] using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_lim
    have hsub_eq : (B₀ (x n) - y₀) - (B n (x n) - y n) = (B₀ - B n) (x n) + (y n - y₀) := by
      simp only [sub_apply]; abel
    rw [hsub_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    calc ‖(B₀ - B n) (x n)‖ ≤ ‖B₀ - B n‖ * ‖x n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖B₀ - B n‖ * C := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
      _ = C * ‖B n - B₀‖ := by rw [norm_sub_rev, mul_comm]
  have hsum_bdd : ∀ᶠ n in atTop,
      ‖B₀ (x n) - y₀‖ + ‖B n (x n) - y n‖ ≤ 2 * (‖B₀‖ * C + ‖y₀‖) + 1 := by
    filter_upwards [hdiff_norm.eventually (Iic_mem_nhds zero_lt_one)] with n hn
    have h1 : ‖B₀ (x n) - y₀‖ ≤ ‖B₀‖ * C + ‖y₀‖ := by
      calc ‖B₀ (x n) - y₀‖ ≤ ‖B₀ (x n)‖ + ‖y₀‖ := norm_sub_le _ _
        _ ≤ ‖B₀‖ * ‖x n‖ + ‖y₀‖ := add_le_add (B₀.le_opNorm _) le_rfl
        _ ≤ ‖B₀‖ * C + ‖y₀‖ := add_le_add (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)) le_rfl
    have h2 : ‖B n (x n) - y n‖ ≤ ‖B₀‖ * C + ‖y₀‖ + 1 := by
      have htri : ‖B n (x n) - y n‖ ≤
          ‖(B n (x n) - y n) - (B₀ (x n) - y₀)‖ + ‖B₀ (x n) - y₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((B n (x n) - y n) - (B₀ (x n) - y₀))
          (B₀ (x n) - y₀)
      rw [norm_sub_rev ((B n) (x n) - y n) (B₀ (x n) - y₀)] at htri
      linarith [mem_Iic.mp hn]
    linarith
  have hprod : Tendsto (fun n ↦
      ‖(B₀ (x n) - y₀) - (B n (x n) - y n)‖ * (2 * (‖B₀‖ * C + ‖y₀‖) + 1)) atTop (𝓝 0) := by
    have h0 := hdiff_norm.mul_const (2 * (‖B₀‖ * C + ‖y₀‖) + 1)
    simpa only [zero_mul] using h0
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hprod.const_mul (1 / 2))
  filter_upwards [hsum_bdd] with n hsum
  rw [Real.norm_eq_abs, show (1 / 2 : ℝ) * ‖B₀ (x n) - y₀‖ ^ 2 -
        (1 / 2 : ℝ) * ‖B n (x n) - y n‖ ^ 2 =
      (1 / 2 : ℝ) * ((‖B₀ (x n) - y₀‖ - ‖B n (x n) - y n‖) *
        (‖B₀ (x n) - y₀‖ + ‖B n (x n) - y n‖)) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (by positivity : 0 ≤ ‖B₀ (x n) - y₀‖ + ‖B n (x n) - y n‖)]
  have hsub := abs_norm_sub_norm_le (B₀ (x n) - y₀) (B n (x n) - y n)
  have hnn_sum : 0 ≤ 2 * (‖B₀‖ * C + ‖y₀‖) + 1 := by positivity
  calc (1 / 2 : ℝ) * (|‖B₀ (x n) - y₀‖ - ‖B n (x n) - y n‖| *
        (‖B₀ (x n) - y₀‖ + ‖B n (x n) - y n‖))
      ≤ (1 / 2 : ℝ) * (‖(B₀ (x n) - y₀) - (B n (x n) - y n)‖ *
          (2 * (‖B₀‖ * C + ‖y₀‖) + 1)) := by
        gcongr

section Stability

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Existence and uniqueness of the minimizer of `B.erealTikhonovFunctional y α R` for `0 < α`
and `m`-strongly convex (`0 < m`), sequentially weakly lower semicontinuous, coercive `R`. -/
theorem existsUnique_isMinOn_erealTikhonovFunctional
    (B : H →L[ℝ] K) (y : K) {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    ∃! x₀ : H, IsMinOn (B.erealTikhonovFunctional y α R) univ x₀ := by
  obtain ⟨x₀, hx₀⟩ := B.exists_isMinOn_erealTikhonovFunctional y hα hR_lsc hR_coerc
  have hx₀_top : R x₀ ≠ ⊤ :=
    B.apply_ne_top_of_isMinOn_erealTikhonov y hα hR_bot hR_dom hx₀
  refine ⟨x₀, hx₀, fun z hz ↦ ?_⟩
  have hz_top : R z ≠ ⊤ :=
    B.apply_ne_top_of_isMinOn_erealTikhonov y hα hR_bot hR_dom hz
  have h1 := B.erealTikhonovFunctional_sub_ge_of_isMinOn y hα hR_sc hR_bot hx₀_top hx₀ hz_top
  have h2 : B.erealTikhonovFunctional y α R z = B.erealTikhonovFunctional y α R x₀ :=
    le_antisymm (isMinOn_iff.mp hz x₀ (mem_univ x₀)) (isMinOn_iff.mp hx₀ z (mem_univ z))
  rw [h2, sub_self] at h1
  have hpos : 0 < α * m := mul_pos hα hm
  have hnorm0 : ‖z - x₀‖ = 0 := by
    have hsq : ‖z - x₀‖ ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg ‖z - x₀‖, norm_nonneg (z - x₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Canonical unique global minimizer `x(B, y)` of `B.erealTikhonovFunctional y α R`. -/
noncomputable def erealTikhonovMinimizer (B : H →L[ℝ] K) (y : K) {α m : ℝ}
    (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) : H :=
  (B.existsUnique_isMinOn_erealTikhonovFunctional y hα hm hR_sc hR_lsc hR_coerc
    hR_bot hR_dom).choose

/-- Optimality specification for `ContinuousLinearMap.erealTikhonovMinimizer`. -/
theorem erealTikhonovMinimizer_spec (B : H →L[ℝ] K) (y : K) {α m : ℝ}
    (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    IsMinOn (B.erealTikhonovFunctional y α R) univ
      (B.erealTikhonovMinimizer y hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom) :=
  (B.existsUnique_isMinOn_erealTikhonovFunctional y hα hm hR_sc hR_lsc hR_coerc
    hR_bot hR_dom).choose_spec.1

/-- Uniqueness characterization for `ContinuousLinearMap.erealTikhonovMinimizer`. -/
theorem erealTikhonovMinimizer_eq (B : H →L[ℝ] K) (y : K) {α m : ℝ}
    (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) {z : H}
    (hz : IsMinOn (B.erealTikhonovFunctional y α R) univ z) :
    z = B.erealTikhonovMinimizer y hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom :=
  (B.existsUnique_isMinOn_erealTikhonovFunctional y hα hm hR_sc hR_lsc hR_coerc
    hR_bot hR_dom).choose_spec.2 z hz

/-- Finiteness of `R` at `erealTikhonovMinimizer`. -/
theorem apply_erealTikhonovMinimizer_ne_top (B : H →L[ℝ] K) (y : K) {α m : ℝ}
    (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    R (B.erealTikhonovMinimizer y hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom) ≠ ⊤ :=
  B.apply_ne_top_of_isMinOn_erealTikhonov y hα hR_bot hR_dom
    (B.erealTikhonovMinimizer_spec y hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom)

/-- **Joint norm continuity of `ContinuousLinearMap.erealTikhonovMinimizer`** in `(B, y)`
(generalizing Arndt's continuity of `B ↦ x(B)` and Looney's theorem). -/
theorem continuous_erealTikhonovMinimizer {α m : ℝ} (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤) :
    Continuous (fun p : (H →L[ℝ] K) × K ↦
      p.1.erealTikhonovMinimizer p.2 hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom) := by
  refine continuous_iff_seqContinuous.mpr fun s p₀ hs ↦ ?_
  set x : ℕ → H := fun n ↦
    (s n).1.erealTikhonovMinimizer (s n).2 hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom
  set x₀ : H := p₀.1.erealTikhonovMinimizer p₀.2 hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom
  have hx₀_top : R x₀ ≠ ⊤ :=
    p₀.1.apply_erealTikhonovMinimizer_ne_top p₀.2 hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom
  have hx_top : ∀ n, R (x n) ≠ ⊤ := fun n ↦
    (s n).1.apply_erealTikhonovMinimizer_ne_top (s n).2 hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom
  have hB : Tendsto (fun n ↦ (s n).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hs
  have hy : Tendsto (fun n ↦ (s n).2) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hs
  have hval_x₀ : Tendsto (fun n ↦ (1 / 2 : ℝ) * ‖(s n).1 x₀ - (s n).2‖ ^ 2 + α * (R x₀).toReal)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖p₀.1 x₀ - p₀.2‖ ^ 2 + α * (R x₀).toReal)) := by
    have hBx₀ : Tendsto (fun n ↦ (s n).1 x₀) atTop (𝓝 (p₀.1 x₀)) :=
      ((ContinuousLinearMap.apply ℝ K x₀).continuous.tendsto p₀.1).comp hB
    exact (((hBx₀.sub hy).norm.pow 2).const_mul (1 / 2)).add tendsto_const_nhds
  set M : ℝ := ((1 / 2 : ℝ) * ‖p₀.1 x₀ - p₀.2‖ ^ 2 + α * (R x₀).toReal) + 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hval_x₀.eventually (Iio_mem_nhds (lt_add_one _)))
  have hbdd_tail : IsBounded (x '' {n : ℕ | N ≤ n}) := by
    refine (TauCeti.isNormCoercive_iff.mp (isNormCoercive_const_mul_pos hα hR_coerc) M).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    simp only [mem_ofPred_eq]
    have hmin_n := isMinOn_iff.mp ((s n).1.erealTikhonovMinimizer_spec (s n).2 hα hm hR_sc
      hR_lsc hR_coerc hR_bot hR_dom) x₀ (mem_univ x₀)
    have hnn : (0 : EReal) ≤ (((1 / 2 : ℝ) * ‖(s n).1 (x n) - (s n).2‖ ^ 2 : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    have h1 : (α : EReal) * R (x n) ≤ (s n).1.erealTikhonovFunctional (s n).2 α R (x n) := by
      rw [erealTikhonovFunctional_def]
      simpa using add_le_add hnn (le_refl ((α : EReal) * R (x n)))
    have h2 : (s n).1.erealTikhonovFunctional (s n).2 α R x₀ =
        (((1 / 2 : ℝ) * ‖(s n).1 x₀ - (s n).2‖ ^ 2 + α * (R x₀).toReal : ℝ) : EReal) :=
      (s n).1.erealTikhonovFunctional_eq_coe (s n).2 α hR_bot hx₀_top
    exact (h1.trans hmin_n).trans (h2 ▸ EReal.coe_le_coe_iff.mpr (mem_Iio.mp (hN n hn)).le)
  have hbdd_all : IsBounded (range x) :=
    (((finite_lt_nat N).image x).isBounded.union hbdd_tail).subset fun _ ⟨n, hn⟩ ↦
      hn ▸ (lt_or_ge n N).imp (fun h ↦ ⟨n, h, rfl⟩) (fun h ↦ ⟨n, h, rfl⟩)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd_all
  have hpert := tendsto_half_norm_sub_sq_perturbation (fun n ↦ hC _ (mem_range_self n)) hB hy
  let J₀ : H → ℝ := fun z ↦ (p₀.1.erealTikhonovFunctional p₀.2 α R z).toReal
  have hx_min_val : Tendsto (fun n ↦ J₀ (x n)) atTop (𝓝 (J₀ x₀)) := by
    have hupper : ∀ n, J₀ (x n) ≤
        ((1 / 2 : ℝ) * ‖(s n).1 x₀ - (s n).2‖ ^ 2 + α * (R x₀).toReal) +
          ((1 / 2 : ℝ) * ‖p₀.1 (x n) - p₀.2‖ ^ 2 -
            (1 / 2 : ℝ) * ‖(s n).1 (x n) - (s n).2‖ ^ 2) := fun n ↦ by
      have hmin_n := isMinOn_iff.mp ((s n).1.erealTikhonovMinimizer_spec (s n).2 hα hm hR_sc
        hR_lsc hR_coerc hR_bot hR_dom) x₀ (mem_univ x₀)
      rw [(s n).1.erealTikhonovFunctional_eq_coe (s n).2 α hR_bot (hx_top n),
        (s n).1.erealTikhonovFunctional_eq_coe (s n).2 α hR_bot hx₀_top,
        EReal.coe_le_coe_iff] at hmin_n
      have hJ0_n : J₀ (x n) = (1 / 2 : ℝ) * ‖p₀.1 (x n) - p₀.2‖ ^ 2 + α * (R (x n)).toReal :=
        p₀.1.erealTikhonovFunctional_toReal p₀.2 α hR_bot (hx_top n)
      linarith
    have hlower : ∀ n, J₀ x₀ ≤ J₀ (x n) := fun n ↦ by
      have hmin0 := isMinOn_iff.mp (p₀.1.erealTikhonovMinimizer_spec p₀.2 hα hm hR_sc
        hR_lsc hR_coerc hR_bot hR_dom) (x n) (mem_univ (x n))
      exact EReal.toReal_le_toReal hmin0
        (p₀.1.erealTikhonovFunctional_ne_bot p₀.2 hα.le hR_bot x₀)
        (p₀.1.erealTikhonovFunctional_ne_top p₀.2 hR_bot (hx_top n))
    have hlim_rhs : Tendsto (fun n ↦
        ((1 / 2 : ℝ) * ‖(s n).1 x₀ - (s n).2‖ ^ 2 + α * (R x₀).toReal) +
          ((1 / 2 : ℝ) * ‖p₀.1 (x n) - p₀.2‖ ^ 2 -
            (1 / 2 : ℝ) * ‖(s n).1 (x n) - (s n).2‖ ^ 2)) atTop (𝓝 (J₀ x₀)) := by
      rw [show J₀ x₀ = (1 / 2 : ℝ) * ‖p₀.1 x₀ - p₀.2‖ ^ 2 + α * (R x₀).toReal from
        p₀.1.erealTikhonovFunctional_toReal p₀.2 α hR_bot hx₀_top]
      simpa only [add_zero] using hval_x₀.add hpert
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hlower hupper
  exact p₀.1.tendsto_of_erealTikhonovFunctional_minimizing p₀.2 hα hm hR_sc hR_bot hx₀_top
    (p₀.1.erealTikhonovMinimizer_spec p₀.2 hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom)
    (Eventually.of_forall hx_top) hx_min_val

/-- Sequential convergence of `ContinuousLinearMap.erealTikhonovMinimizer` along converging
operators `B n → B` and data `y n → y`. -/
theorem tendsto_erealTikhonovMinimizer {ι : Type*} {l : Filter ι} {α m : ℝ}
    (hα : 0 < α) (hm : 0 < m) {R : H → EReal}
    (hR_sc : VariationalAnalysis.IsStronglyConvexWith m R)
    (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
    (hR_coerc : TauCeti.IsNormCoercive R)
    (hR_bot : ∀ z, R z ≠ ⊥) (hR_dom : ∃ x₁, R x₁ ≠ ⊤)
    {B : ι → H →L[ℝ] K} {B₀ : H →L[ℝ] K} {y : ι → K} {y₀ : K}
    (hB : Tendsto B l (𝓝 B₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i ↦ (B i).erealTikhonovMinimizer (y i) hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom)
      l (𝓝 (B₀.erealTikhonovMinimizer y₀ hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom)) := by
  have hc := Metric.continuous_iff.mp
    (continuous_erealTikhonovMinimizer (K := K) hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom)
    (B₀, y₀)
  rw [Metric.tendsto_nhds] at hB hy ⊢
  intro ε hε
  obtain ⟨δ, hδ, hBall⟩ := hc ε hε
  filter_upwards [hB δ hδ, hy δ hδ] with i hiB hiy
  exact hBall (B i, y i) (max_lt hiB hiy)

end Stability

/-! ### Convex Scalar Ivanov--Tikhonov Equivalence (Vasin's Theorem) -/

section VasinDuality

/-- **Vasin's convex scalar Ivanov--Tikhonov equivalence** for real-valued convex functionals:
under Slater's condition `∃ x_s, g x_s < r`, `x₀` minimizes `f₀` over `{x | g x ≤ r}` iff there
exists a Lagrange multiplier `lam ≥ 0` with `lam * (g x₀ - r) = 0` such that `x₀` globally
minimizes `f₀ + lam • g`. -/
theorem ivanov_equiv_tikhonov_of_hasSlater {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f₀ g : E → ℝ} {r : ℝ} (hf₀ : ConvexOn ℝ univ f₀) (hg : ConvexOn ℝ univ g)
    (hsl : ∃ x_s : E, g x_s < r) {x₀ : E} (hfeas : g x₀ ≤ r) :
    IsMinOn f₀ {x : E | g x ≤ r} x₀ ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam * (g x₀ - r) = 0 ∧
        IsMinOn (fun x : E ↦ f₀ x + lam * g x) univ x₀ := by
  constructor
  · intro hmin
    let φ : Fin 1 → E → ℝ := fun _ x ↦ g x - r
    have hfeas_set : TauCeti.ineqFeasibleSet univ φ = {x : E | g x ≤ r} := by
      ext x
      rw [TauCeti.mem_ineqFeasibleSet_iff]
      simp [φ]
    have hx₀_mem : x₀ ∈ TauCeti.ineqFeasibleSet univ φ := by rwa [hfeas_set]
    have hmin' : IsMinOn f₀ (TauCeti.ineqFeasibleSet univ φ) x₀ := by rwa [hfeas_set]
    have hsl' : TauCeti.HasSlaterCondition univ φ := by
      obtain ⟨x_s, hx_s⟩ := hsl
      exact TauCeti.hasSlaterCondition_iff.mpr ⟨x_s, mem_univ x_s, fun _ ↦ sub_neg.mpr hx_s⟩
    have hφ_conv : ∀ i : Fin 1, ConvexOn ℝ univ (φ i) := fun _ ↦
      hg.sub (concaveOn_const r convex_univ)
    obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
      convex_univ hf₀ hφ_conv hsl' hx₀_mem hmin'
    obtain ⟨_, hlam_nn, hcompl, hlag⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad
    refine ⟨lamBar 0, hlam_nn 0, hcompl 0, isMinOn_iff.mpr fun x _ ↦ ?_⟩
    have hle := hlag x (mem_univ x)
    rw [TauCeti.ineqLagrangian_def, TauCeti.ineqLagrangian_def, Fin.sum_univ_one,
      Fin.sum_univ_one] at hle
    dsimp only [φ] at hle
    linarith
  · rintro ⟨lam, hlam_nn, hcompl, hmin⟩
    refine isMinOn_iff.mpr fun x hx ↦ ?_
    have hle := isMinOn_iff.mp hmin x (mem_univ x)
    have hx_r : g x ≤ r := hx
    have hlam_mul : lam * g x ≤ lam * r := mul_le_mul_of_nonneg_left hx_r hlam_nn
    have hlam_x₀ : lam * g x₀ = lam * r := sub_eq_zero.mp (by linarith)
    linarith

/-- **Extended-real scalar Ivanov--Tikhonov equivalence** under Slater's condition
`∃ x_s, R x_s < r`: `x₀` minimizes convex `f₀` over `{x | R x ≤ r}` iff there exists `lam ≥ 0` with
complementary slackness such that `x₀` minimizes `f₀ + lam • (R ·).toReal` on the effective
domain `{x | R x ≠ ⊤}` (and when `0 < lam`, minimizes `(f₀ · : EReal) + lam * R ·` on `E`). -/
theorem erealIvanov_equiv_tikhonov_of_hasSlater {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f₀ : E → ℝ} {R : E → EReal} {r : ℝ} (hf₀ : ConvexOn ℝ univ f₀)
    (hR_conv : Convex ℝ {p : E × ℝ | R p.1 ≤ (p.2 : EReal)})
    (hR_bot : ∀ z, R z ≠ ⊥) (hsl : ∃ x_s : E, R x_s < (r : EReal))
    {x₀ : E} (hfeas : R x₀ ≤ (r : EReal)) :
    IsMinOn f₀ {x : E | R x ≤ (r : EReal)} x₀ ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam * ((R x₀).toReal - r) = 0 ∧
        IsMinOn (fun x : E ↦ f₀ x + lam * (R x).toReal) {x : E | R x ≠ ⊤} x₀ ∧
          (0 < lam → IsMinOn (fun x : E ↦ (f₀ x : EReal) + (lam : EReal) * R x) univ x₀) := by
  let D : Set E := {x : E | R x ≠ ⊤}
  have hR_toReal : ConvexOn ℝ D (fun x : E ↦ (R x).toReal) :=
    TauCeti.convexOn_toReal hR_conv hR_bot
  have hD_conv : Convex ℝ D := hR_toReal.1
  have hfeas_eq : {x : E | R x ≤ (r : EReal)} = {x ∈ D | (R x).toReal - r ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, sub_nonpos, D]
    constructor
    · intro hle
      have hx_top : R x ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top r)).ne
      refine ⟨hx_top, ?_⟩
      rwa [← EReal.coe_toReal hx_top (hR_bot x), EReal.coe_le_coe_iff] at hle
    · rintro ⟨hx_top, hle⟩
      rw [← EReal.coe_toReal hx_top (hR_bot x), EReal.coe_le_coe_iff]
      exact hle
  have hx₀_top : R x₀ ≠ ⊤ := (hfeas.trans_lt (EReal.coe_lt_top r)).ne
  constructor
  · intro hmin
    let φ : Fin 1 → E → ℝ := fun _ x ↦ (R x).toReal - r
    have hfeas_set : TauCeti.ineqFeasibleSet D φ = {x : E | R x ≤ (r : EReal)} := by
      rw [hfeas_eq]
      ext x
      rw [TauCeti.mem_ineqFeasibleSet_iff]
      simp [φ]
    have hx₀_mem : x₀ ∈ TauCeti.ineqFeasibleSet D φ := by rwa [hfeas_set]
    have hmin' : IsMinOn f₀ (TauCeti.ineqFeasibleSet D φ) x₀ := by rwa [hfeas_set]
    have hsl' : TauCeti.HasSlaterCondition D φ := by
      obtain ⟨x_s, hx_s⟩ := hsl
      have hx_s_top : R x_s ≠ ⊤ := (hx_s.trans (EReal.coe_lt_top r)).ne
      refine TauCeti.hasSlaterCondition_iff.mpr ⟨x_s, hx_s_top, fun _ ↦ sub_neg.mpr ?_⟩
      rwa [← EReal.coe_toReal hx_s_top (hR_bot x_s), EReal.coe_lt_coe_iff] at hx_s
    have hφ_conv : ∀ i : Fin 1, ConvexOn ℝ D (φ i) := fun _ ↦
      hR_toReal.sub (concaveOn_const r hD_conv)
    obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
      hD_conv (hf₀.subset (subset_univ D) hD_conv) hφ_conv hsl' hx₀_mem hmin'
    obtain ⟨_, hlam_nn, hcompl, hlag⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad
    refine ⟨lamBar 0, hlam_nn 0, hcompl 0, ?_, fun hpos ↦ isMinOn_iff.mpr fun x _ ↦ ?_⟩
    · refine isMinOn_iff.mpr fun x hxD ↦ ?_
      have hle := hlag x hxD
      rw [TauCeti.ineqLagrangian_def, TauCeti.ineqLagrangian_def, Fin.sum_univ_one,
        Fin.sum_univ_one] at hle
      linarith
    · by_cases hx_top : R x = ⊤
      · simp only [hx_top, EReal.coe_mul_top_of_pos hpos, EReal.coe_add_top, le_top]
      · have hle := hlag x hx_top
        rw [TauCeti.ineqLagrangian_def, TauCeti.ineqLagrangian_def, Fin.sum_univ_one,
          Fin.sum_univ_one] at hle
        rw [← EReal.coe_toReal hx₀_top (hR_bot x₀), ← EReal.coe_toReal hx_top (hR_bot x),
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        linarith
  · rintro ⟨lam, hlam_nn, hcompl, hmin, -⟩
    refine isMinOn_iff.mpr fun x hx ↦ ?_
    have hx' : x ∈ D ∧ (R x).toReal - r ≤ 0 := by rwa [hfeas_eq] at hx
    have hle := isMinOn_iff.mp hmin x hx'.1
    have hlam_mul : lam * (R x).toReal ≤ lam * r :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp hx'.2) hlam_nn
    have hlam_x₀ : lam * (R x₀).toReal = lam * r := sub_eq_zero.mp (by linarith)
    linarith

/-- **Vasin's theorem for squared Hilbert-norm Ivanov regularization**: for any `0 < r` and
`‖x₀‖ ^ 2 ≤ r`, `x₀` minimizes `(1 / 2) * ‖A x - y‖ ^ 2` over `{x | ‖x‖ ^ 2 ≤ r}` iff there exists
`a' ≥ 0` with `a' * (‖x₀‖ ^ 2 - r) = 0` such that `x₀` minimizes
`x ↦ (1 / 2) * ‖A x - y‖ ^ 2 + (a' / 2) * ‖x‖ ^ 2` over `H`. -/
theorem vasin_normSq_equiv_tikhonov {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (A : H →L[ℝ] K) (y : K) {r : ℝ} (hr : 0 < r) {x₀ : H} (hx₀ : ‖x₀‖ ^ 2 ≤ r) :
    IsMinOn (fun x : H ↦ (1 / 2 : ℝ) * ‖A x - y‖ ^ 2) {x : H | ‖x‖ ^ 2 ≤ r} x₀ ↔
      ∃ a' : ℝ, 0 ≤ a' ∧ a' * (‖x₀‖ ^ 2 - r) = 0 ∧
        IsMinOn (fun x : H ↦ (1 / 2 : ℝ) * ‖A x - y‖ ^ 2 + (a' / 2) * ‖x‖ ^ 2) univ x₀ := by
  have hg : ConvexOn ℝ univ (fun x : H ↦ ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    have hq := (convexOn_half_norm_sq_sub (ContinuousLinearMap.id ℝ H) 0).2 (mem_univ x)
      (mem_univ z) ha hb hab
    simp only [ContinuousLinearMap.id_apply, sub_zero, smul_eq_mul] at hq ⊢
    linarith
  have h1 := ivanov_equiv_tikhonov_of_hasSlater (convexOn_half_norm_sq_sub A y) hg
    ⟨0, by simpa using hr⟩ hx₀
  rw [h1]
  constructor
  · rintro ⟨lam, hlam_nn, hcompl, hmin⟩
    refine ⟨2 * lam, by linarith, by linarith, ?_⟩
    convert hmin using 1
    ext x
    ring
  · rintro ⟨a', ha'_nn, hcompl, hmin⟩
    refine ⟨a' / 2, by linarith, by linarith, ?_⟩
    exact hmin

end VasinDuality

end ContinuousLinearMap

namespace InnerProductSpace

/-! ### Extended-Real Set-Valued Bregman Distance and Burger--Osher Bounds -/

section BregmanAndConvergence

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The set-valued generalized Bregman distance
`D_R(x, y) = {R(x) - R(y) - ⟪p, x - y⟫ | p ∈ ∂R(y)}` in `EReal` for an extended-real
functional `R : H → EReal`. -/
def erealBregmanDistance (R : H → EReal) (x y : H) : Set EReal :=
  {d : EReal | ∃ p ∈ TauCeti.subdifferential (innerₗ H) R y,
    d = R x - R y - (⟪p, x - y⟫_ℝ : EReal)}

/-- Definitional formula for `InnerProductSpace.erealBregmanDistance`. -/
theorem erealBregmanDistance_def (R : H → EReal) (x y : H) :
    erealBregmanDistance R x y =
      {d : EReal | ∃ p ∈ TauCeti.subdifferential (innerₗ H) R y,
        d = R x - R y - (⟪p, x - y⟫_ℝ : EReal)} := rfl

@[simp, grind =]
theorem mem_erealBregmanDistance_iff {R : H → EReal} {x y : H} {d : EReal} :
    d ∈ erealBregmanDistance R x y ↔
      ∃ p ∈ TauCeti.subdifferential (innerₗ H) R y,
        d = R x - R y - (⟪p, x - y⟫_ℝ : EReal) := Iff.rfl

/-- Every element of `erealBregmanDistance R x y` is nonnegative in `EReal`. -/
theorem erealBregmanDistance_nonneg {R : H → EReal} {x y : H} {d : EReal}
    (hd : d ∈ erealBregmanDistance R x y) : 0 ≤ d := by
  obtain ⟨p, hp, rfl⟩ := hd
  have hRy_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hp
  have hRy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hp
  cases hRx : R x with
  | bot => exact absurd hRx (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hp x)
  | top =>
    rw [← EReal.coe_toReal hRy_top hRy_bot, EReal.top_sub_coe, EReal.top_sub_coe]
    exact le_top
  | coe rx =>
    have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hp
      (by rw [hRx]; exact EReal.coe_ne_top _)
    rw [hRx, EReal.toReal_coe, innerₗ_apply_apply, real_inner_comm] at hle
    rw [← EReal.coe_toReal hRy_top hRy_bot, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_nonneg]
    linarith

/-- Any vector `x_exact` satisfying the adjoint source condition `A† w ∈ ∂R(x_exact)`
minimizes `R` over the affine solution fiber `{x | A x = A x_exact}`. -/
theorem isMinOn_of_adjoint_mem_subdifferential [CompleteSpace H] [CompleteSpace K]
    (A : H →L[ℝ] K) {R : H → EReal} {x_exact : H} {w : K}
    (hsrc : A.adjoint w ∈ TauCeti.subdifferential (innerₗ H) R x_exact) :
    IsMinOn R {x : H | A x = A x_exact} x_exact := by
  refine isMinOn_iff.mpr fun x hx ↦ ?_
  have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsrc x
  have h0 : innerₗ H (x - x_exact) (A.adjoint w) = 0 := by
    rw [innerₗ_apply_apply, real_inner_comm, ContinuousLinearMap.adjoint_inner_left,
      map_sub, show A x = A x_exact from hx, sub_self, inner_zero_right]
  rwa [h0, EReal.coe_zero, add_zero] at hle

/-- **Burger--Osher residual discrepancy bound** under the source condition `A† w ∈ ∂R(x_exact)`:
if `A x_exact = y_exact`, `‖y_delta - y_exact‖ ≤ δ`, `0 < α`, and `x_α` minimizes
`A.erealTikhonovFunctional y_delta α R`, then `‖A x_α - y_delta‖ ≤ δ + 2 * α * ‖w‖`. -/
theorem norm_apply_erealTikhonov_sub_le_of_source [CompleteSpace H] [CompleteSpace K]
    (A : H →L[ℝ] K) {R : H → EReal} {x_exact x_α : H} {y_exact y_delta w : K} {α δ : ℝ}
    (hα : 0 < α) (hx_eq : A x_exact = y_exact) (hnoise : ‖y_delta - y_exact‖ ≤ δ)
    (hsrc : A.adjoint w ∈ TauCeti.subdifferential (innerₗ H) R x_exact)
    (hmin : IsMinOn (A.erealTikhonovFunctional y_delta α R) univ x_α) :
    ‖A x_α - y_delta‖ ≤ δ + 2 * α * ‖w‖ := by
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hsrc
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsrc
  have hmin_le := isMinOn_iff.mp hmin x_exact (mem_univ x_exact)
  have hx_α_top : R x_α ≠ ⊤ :=
    A.apply_ne_top_of_isMinOn_erealTikhonov y_delta hα hbot ⟨x_exact, hx_top⟩ hmin
  rw [A.erealTikhonovFunctional_eq_coe y_delta α hbot hx_α_top,
    A.erealTikhonovFunctional_eq_coe y_delta α hbot hx_top, EReal.coe_le_coe_iff, hx_eq] at hmin_le
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsrc hx_α_top
  rw [innerₗ_apply_apply, real_inner_comm, ContinuousLinearMap.adjoint_inner_left,
    map_sub, hx_eq] at hsub
  have hdiff_split : A x_α - y_exact = (A x_α - y_delta) + (y_delta - y_exact) := by abel
  rw [hdiff_split, inner_add_right] at hsub
  have hcs1 : |⟪w, y_delta - y_exact⟫_ℝ| ≤ ‖w‖ * δ :=
    (abs_real_inner_le_norm w (y_delta - y_exact)).trans
      (mul_le_mul_of_nonneg_left hnoise (norm_nonneg w))
  have hnoise_sq : ‖y_delta - y_exact‖ ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have hcomp_sq :
      (1 / 2 : ℝ) * ‖(A x_α - y_delta) + α • w‖ ^ 2 =
        (1 / 2 : ℝ) * ‖A x_α - y_delta‖ ^ 2 + α * ⟪w, A x_α - y_delta⟫_ℝ +
          (1 / 2 : ℝ) * (α * ‖w‖) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow]
    ring
  have hhalf_bd :
      (1 / 2 : ℝ) * ‖(A x_α - y_delta) + α • w‖ ^ 2 ≤ (1 / 2 : ℝ) * (δ + α * ‖w‖) ^ 2 := by
    have hscale := mul_le_mul_of_nonneg_left hsub hα.le
    have hneg : -⟪w, y_delta - y_exact⟫_ℝ ≤ ‖w‖ * δ := (neg_le_abs _).trans hcs1
    have hneg_α : α * (-⟪w, y_delta - y_exact⟫_ℝ) ≤ α * (‖w‖ * δ) :=
      mul_le_mul_of_nonneg_left hneg hα.le
    rw [norm_sub_rev y_exact y_delta] at hmin_le
    calc (1 / 2 : ℝ) * ‖(A x_α - y_delta) + α • w‖ ^ 2
        = (1 / 2 : ℝ) * ‖A x_α - y_delta‖ ^ 2 + α * ⟪w, A x_α - y_delta⟫_ℝ +
            (1 / 2 : ℝ) * (α * ‖w‖) ^ 2 := hcomp_sq
      _ ≤ (1 / 2 : ℝ) * ‖y_delta - y_exact‖ ^ 2 + α * (-⟪w, y_delta - y_exact⟫_ℝ) +
            (1 / 2 : ℝ) * (α * ‖w‖) ^ 2 := by linarith
      _ ≤ (1 / 2 : ℝ) * δ ^ 2 + α * (‖w‖ * δ) + (1 / 2 : ℝ) * (α * ‖w‖) ^ 2 := by linarith
      _ = (1 / 2 : ℝ) * (δ + α * ‖w‖) ^ 2 := by ring
  have hbd : ‖(A x_α - y_delta) + α • w‖ ^ 2 ≤ (δ + α * ‖w‖) ^ 2 := by linarith
  have hδw_nn : 0 ≤ δ + α * ‖w‖ := by
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hnoise
    positivity
  have hnorm_shift : ‖(A x_α - y_delta) + α • w‖ ≤ δ + α * ‖w‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero hδw_nn hbd
  calc ‖A x_α - y_delta‖
      = ‖((A x_α - y_delta) + α • w) - α • w‖ := by simp
    _ ≤ ‖(A x_α - y_delta) + α • w‖ + ‖α • w‖ := norm_sub_le _ _
    _ ≤ (δ + α * ‖w‖) + α * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hα.le]
        exact add_le_add hnorm_shift le_rfl
    _ = δ + 2 * α * ‖w‖ := by ring

/-- **Burger--Osher Bregman error bound** for extended-real Tikhonov regularization:
under `A x_exact = y_exact`, `‖y_delta - y_exact‖ ≤ δ`, `0 < α`, `A† w ∈ ∂R(x_exact)`, and
minimality of `x_α`, the explicit finite Bregman representative
`d = (R x_α).toReal - (R x_exact).toReal - ⟪A† w, x_α - x_exact⟫` belongs to
`erealBregmanDistance R x_α x_exact`, is nonnegative, and satisfies
`d ≤ (δ + α * ‖w‖) ^ 2 / (2 * α)`. -/
theorem erealBregmanDistance_erealTikhonov_le_of_source [CompleteSpace H] [CompleteSpace K]
    (A : H →L[ℝ] K) {R : H → EReal} {x_exact x_α : H} {y_exact y_delta w : K} {α δ : ℝ}
    (hα : 0 < α) (hx_eq : A x_exact = y_exact) (hnoise : ‖y_delta - y_exact‖ ≤ δ)
    (hsrc : A.adjoint w ∈ TauCeti.subdifferential (innerₗ H) R x_exact)
    (hmin : IsMinOn (A.erealTikhonovFunctional y_delta α R) univ x_α) :
    let d : ℝ := (R x_α).toReal - (R x_exact).toReal - ⟪A.adjoint w, x_α - x_exact⟫_ℝ
    (d : EReal) ∈ erealBregmanDistance R x_α x_exact ∧ 0 ≤ d ∧
      d ≤ (δ + α * ‖w‖) ^ 2 / (2 * α) := by
  have hbot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hsrc
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsrc
  have hmin_le := isMinOn_iff.mp hmin x_exact (mem_univ x_exact)
  have hx_α_top : R x_α ≠ ⊤ :=
    A.apply_ne_top_of_isMinOn_erealTikhonov y_delta hα hbot ⟨x_exact, hx_top⟩ hmin
  let d : ℝ := (R x_α).toReal - (R x_exact).toReal - ⟪A.adjoint w, x_α - x_exact⟫_ℝ
  have hd_mem : (d : EReal) ∈ erealBregmanDistance R x_α x_exact := by
    refine ⟨A.adjoint w, hsrc, ?_⟩
    rw [← EReal.coe_toReal hx_α_top (hbot x_α), ← EReal.coe_toReal hx_top (hbot x_exact),
      ← EReal.coe_sub, ← EReal.coe_sub]
  have hd_nn : 0 ≤ d := EReal.coe_nonneg.mp (erealBregmanDistance_nonneg hd_mem)
  rw [A.erealTikhonovFunctional_eq_coe y_delta α hbot hx_α_top,
    A.erealTikhonovFunctional_eq_coe y_delta α hbot hx_top, EReal.coe_le_coe_iff, hx_eq] at hmin_le
  have hinner : ⟪A.adjoint w, x_α - x_exact⟫_ℝ =
      ⟪w, A x_α - y_delta⟫_ℝ + ⟪w, y_delta - y_exact⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hx_eq,
      show A x_α - y_exact = (A x_α - y_delta) + (y_delta - y_exact) by abel, inner_add_right]
  have hcs1 : -⟪w, y_delta - y_exact⟫_ℝ ≤ ‖w‖ * δ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm w (y_delta - y_exact)).trans
      (mul_le_mul_of_nonneg_left hnoise (norm_nonneg w)))
  have hnoise_sq : ‖y_delta - y_exact‖ ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnoise 2
  have hcomp_sq :
      (1 / 2 : ℝ) * ‖A x_α - y_delta‖ ^ 2 + α * ⟪w, A x_α - y_delta⟫_ℝ =
        (1 / 2 : ℝ) * ‖(A x_α - y_delta) + α • w‖ ^ 2 - (1 / 2 : ℝ) * (α * ‖w‖) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow]
    ring
  have hsq_nn : 0 ≤ ‖(A x_α - y_delta) + α • w‖ ^ 2 := sq_nonneg _
  have hneg_α : α * (-⟪w, y_delta - y_exact⟫_ℝ) ≤ α * (‖w‖ * δ) :=
    mul_le_mul_of_nonneg_left hcs1 hα.le
  have hαd : α * d ≤ (1 / 2 : ℝ) * (δ + α * ‖w‖) ^ 2 := by
    rw [norm_sub_rev y_exact y_delta] at hmin_le
    calc α * d
        = (α * (R x_α).toReal - α * (R x_exact).toReal - α * ⟪w, A x_α - y_delta⟫_ℝ) +
            α * (-⟪w, y_delta - y_exact⟫_ℝ) := by
          dsimp only [d]
          rw [hinner]
          ring
      _ ≤ ((1 / 2 : ℝ) * ‖y_delta - y_exact‖ ^ 2 -
              ((1 / 2 : ℝ) * ‖A x_α - y_delta‖ ^ 2 + α * ⟪w, A x_α - y_delta⟫_ℝ)) +
            α * (-⟪w, y_delta - y_exact⟫_ℝ) := by linarith
      _ = (1 / 2 : ℝ) * ‖y_delta - y_exact‖ ^ 2 - (1 / 2 : ℝ) * ‖(A x_α - y_delta) + α • w‖ ^ 2 +
            (1 / 2 : ℝ) * (α * ‖w‖) ^ 2 + α * (-⟪w, y_delta - y_exact⟫_ℝ) := by
          rw [hcomp_sq]
          ring
      _ ≤ (1 / 2 : ℝ) * δ ^ 2 + (1 / 2 : ℝ) * (α * ‖w‖) ^ 2 + α * (‖w‖ * δ) := by linarith
      _ = (1 / 2 : ℝ) * (δ + α * ‖w‖) ^ 2 := by ring
  have hd_le : d ≤ (δ + α * ‖w‖) ^ 2 / (2 * α) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact ⟨hd_mem, hd_nn, hd_le⟩

end BregmanAndConvergence

end InnerProductSpace

namespace ContinuousLinearMap

/-! ### Infinite-Dimensional Witness and Sharpness Counterexamples -/

section Witnesses

/-- Positive infinite-dimensional witness on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`: for `A = id`,
`R x = (1 / 2) * ‖x‖ ^ 2`, `α = 1`, and `y = e₀ = lp.single 2 0 1`, `R` is `1`-strongly convex,
coercive, and sequentially weakly lower semicontinuous, `erealTikhonovMinimizer` equals
`(1/2) • e₀`, the minimizer map is jointly continuous in `(B, y)`, Vasin's equivalence identifies
the ball `‖x‖ ^ 2 ≤ 1 / 4` with the penalized problem, and `x_exact = e₀` satisfies the source
condition with strictly positive Bregman representative `1 / 8`. -/
theorem exists_infiniteDim_erealTikhonov_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let R : H → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let y : H := lp.single 2 0 (1 : ℝ)
    ∃ (hm : (0 : ℝ) < 1) (hα : (0 : ℝ) < 1)
      (hR_sc : VariationalAnalysis.IsStronglyConvexWith 1 R)
      (hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)))
      (hR_coerc : TauCeti.IsNormCoercive R)
      (hR_bot : ∀ z : H, R z ≠ ⊥) (hR_dom : ∃ x₁ : H, R x₁ ≠ ⊤),
      (ContinuousLinearMap.id ℝ H).erealTikhonovMinimizer y hα hm hR_sc hR_lsc hR_coerc
          hR_bot hR_dom = (1 / 2 : ℝ) • y ∧
        Continuous (fun p : (H →L[ℝ] H) × H ↦
          p.1.erealTikhonovMinimizer p.2 hα hm hR_sc hR_lsc hR_coerc hR_bot hR_dom) ∧
        y ∈ TauCeti.subdifferential (innerₗ H) R y ∧
        ((1 / 8 : ℝ) : EReal) ∈ InnerProductSpace.erealBregmanDistance R ((1 / 2 : ℝ) • y) y := by
  intro H R y
  have hq : ConvexOn ℝ univ (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    simpa using convexOn_half_norm_sq_sub (ContinuousLinearMap.id ℝ H) 0
  have hR_sc : VariationalAnalysis.IsStronglyConvexWith 1 R := by
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    convert convexOn_const (0 : ℝ) convex_univ using 2 with x
    ring
  have hR_lsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ H).symm w)) :=
    (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)).lowerSemicontinuous
      |>.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph hq.convex_epigraph_coe
  have hR_coerc : TauCeti.IsNormCoercive R :=
    TauCeti.isNormCoercive_of_rpow_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) ≤ 2) (β := 0) fun x ↦ by
        rw [Real.rpow_two, sub_zero]
  have hR_bot : ∀ z : H, R z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  have hR_dom : ∃ x₁ : H, R x₁ ≠ ⊤ := ⟨0, EReal.coe_ne_top _⟩
  have hsub_y : y ∈ TauCeti.subdifferential (innerₗ H) R y := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
    have hsq : 0 ≤ ‖z - y‖ ^ 2 := sq_nonneg _
    have hexp : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real _ _
    linarith
  refine ⟨zero_lt_one, zero_lt_one, hR_sc, hR_lsc, hR_coerc, hR_bot, hR_dom, ?_, ?_, hsub_y, ?_⟩
  · symm
    refine (ContinuousLinearMap.id ℝ H).erealTikhonovMinimizer_eq y zero_lt_one zero_lt_one
      hR_sc hR_lsc hR_coerc hR_bot hR_dom ?_
    rw [isMinOn_erealTikhonovFunctional_iff_mem_subdifferential _ _ zero_lt_one
      (hR_sc.convex_epigraph zero_lt_one.le) hR_bot hR_dom]
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    have hid : -((1 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ H).adjoint
        ((ContinuousLinearMap.id ℝ H) ((1 / 2 : ℝ) • y) - y)) = (1 / 2 : ℝ) • y := by
      simp only [inv_one, one_smul, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      module
    rw [hid, innerₗ_apply_apply, real_inner_smul_right]
    have hsq : 0 ≤ ‖z - (1 / 2 : ℝ) • y‖ ^ 2 := sq_nonneg _
    have hexp : ‖z - (1 / 2 : ℝ) • y‖ ^ 2 =
        ‖z‖ ^ 2 - 2 * ⟪z, (1 / 2 : ℝ) • y⟫_ℝ + ‖(1 / 2 : ℝ) • y‖ ^ 2 := norm_sub_sq_real _ _
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hexp
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  · exact continuous_erealTikhonovMinimizer zero_lt_one zero_lt_one hR_sc hR_lsc hR_coerc
      hR_bot hR_dom
  · refine ⟨y, hsub_y, ?_⟩
    have hy_norm : ‖y‖ = 1 := by
      simp only [y]
      rw [lp.norm_single (by norm_num) 0 1]
      norm_num
    have hhalf_norm : ‖(1 / 2 : ℝ) • y‖ = 1 / 2 := by
      rw [norm_smul, hy_norm, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hinner : ⟪y, (1 / 2 : ℝ) • y - y⟫_ℝ = -(1 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) • y - y = (-(1 / 2 : ℝ)) • y by module,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hy_norm]
      norm_num
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff, hhalf_norm, hy_norm, hinner]
    norm_num

/-- **Sharpness of strong convexity for minimizer continuity**: on `ℝ`, the extended-real indicator
`R x = 0` on `[-1, 1]` (`⊤` outside) has convex real epigraph, is nonnegative, norm-coercive,
and sequentially weakly lower semicontinuous, yet the unique minimizer of
`1/2 * (b * x - 1)^2 + R x` equals `+1` on `(0, 1]` and `-1` on `[-1, 0)`, so no continuous
selector `x : ℝ → ℝ` of global minimizers exists around `b = 0`. -/
theorem not_continuous_erealTikhonovMinimizer_without_strongConvex :
    let R : ℝ → EReal := fun x ↦ if |x| ≤ 1 then (0 : EReal) else ⊤
    (Convex ℝ {p : ℝ × ℝ | R p.1 ≤ (p.2 : EReal)}) ∧ (∀ z : ℝ, 0 ≤ R z) ∧ (∃ x₁ : ℝ, R x₁ ≠ ⊤) ∧
      TauCeti.IsNormCoercive R ∧
      TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ ℝ).symm w)) ∧
      (¬ ∃ x : ℝ → ℝ, Continuous x ∧ ∀ b : ℝ,
        IsMinOn (((b : ℝ) • ContinuousLinearMap.id ℝ ℝ).erealTikhonovFunctional 1 1 R)
          univ (x b)) := by
  intro R
  have hepi_eq : {p : ℝ × ℝ | R p.1 ≤ (p.2 : EReal)} = Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, mem_Ici, abs_le, R]
    by_cases hx : -1 ≤ x ∧ x ≤ 1 <;> simp [hx]
  have hepi : Convex ℝ {p : ℝ × ℝ | R p.1 ≤ (p.2 : EReal)} := by
    rw [hepi_eq]
    exact (convex_Icc (-1 : ℝ) 1).prod (convex_Ici (0 : ℝ))
  have hnonneg : ∀ z : ℝ, 0 ≤ R z := fun z ↦ by
    by_cases hz : |z| ≤ 1 <;> simp [R, hz]
  have hdom : ∃ x₁ : ℝ, R x₁ ≠ ⊤ := ⟨0, by simp [R]⟩
  have hcoerc : TauCeti.IsNormCoercive R := TauCeti.isNormCoercive_iff.mpr fun t ↦
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset fun x hx ↦ by
      simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, R] at hx ⊢
      by_contra hlt
      simp [hlt] at hx
  have hlsc_norm : LowerSemicontinuous R :=
    lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ by
      induction a with
      | top => simp [isClosed_univ]
      | bot =>
        have hempty : R ⁻¹' Iic ⊥ = ∅ := by
          ext x
          by_cases hx : |x| ≤ 1 <;> simp [R, hx]
        exact hempty ▸ isClosed_empty
      | coe r =>
        by_cases hr : 0 ≤ r
        · have hpre : R ⁻¹' Iic (r : EReal) = Icc (-1 : ℝ) 1 := by
            ext x
            simp only [mem_preimage, mem_Iic, mem_Icc, R]
            by_cases hx : |x| ≤ 1
            · simp [hx, abs_le.mp hx, hr]
            · have hx' := mt abs_le.mpr hx
              simp [hx, hx']
          exact hpre ▸ isClosed_Icc
        · have hpre : R ⁻¹' Iic (r : EReal) = ∅ := by
            ext x
            simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, R]
            by_cases hx : |x| ≤ 1 <;> simp [hx, hr]
          exact hpre ▸ isClosed_empty
  have hlsc : TauCeti.SeqLowerSemicontinuous (fun w ↦ R ((toWeakSpace ℝ ℝ).symm w)) :=
    hlsc_norm.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph hepi
  refine ⟨hepi, hnonneg, hdom, hcoerc, hlsc, ?_⟩
  rintro ⟨x, hx_cont, hx_min⟩
  have hfeas : ∀ b z : ℝ, |z| ≤ 1 → |x b| ≤ 1 ∧
      (1 / 2 : ℝ) * (b * x b - 1) ^ 2 ≤ (1 / 2 : ℝ) * (b * z - 1) ^ 2 := fun b z hz ↦ by
    have hmin := isMinOn_iff.mp (hx_min b) z (mem_univ z)
    have hRz : R z = 0 := by simp [R, hz]
    have hRx_top : R (x b) ≠ ⊤ := fun ht ↦ by
      rw [erealTikhonovFunctional_def, erealTikhonovFunctional_def, ht,
        EReal.coe_mul_top_of_pos zero_lt_one, EReal.coe_add_top, hRz, mul_zero, add_zero] at hmin
      exact EReal.coe_ne_top _ (top_le_iff.mp hmin)
    have hxb : |x b| ≤ 1 := by
      by_contra hlt
      exact hRx_top (by simp [R, hlt])
    have hRx : R (x b) = 0 := by simp [R, hxb]
    rw [erealTikhonovFunctional_def, erealTikhonovFunctional_def, hRx, hRz, mul_zero, add_zero,
      add_zero, EReal.coe_le_coe_iff] at hmin
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs] at hmin
    exact ⟨hxb, hmin⟩
  have hpos_val : ∀ b : ℝ, 0 < b → b ≤ 1 → x b = 1 := fun b hb0 hb1 ↦ by
    obtain ⟨hxb, hle⟩ := hfeas b 1 (by norm_num)
    rw [mul_one] at hle
    obtain ⟨hxb_ge, hxb_le⟩ := abs_le.mp hxb
    by_contra hne
    have hlt : x b < 1 := lt_of_le_of_ne hxb_le hne
    have hbx_le : b * x b < 1 := (mul_lt_of_lt_one_right hb0 hlt).trans_le hb1
    have hdiff : (b * x b - 1) ^ 2 - (b - 1) ^ 2 =
        b * (1 - x b) * ((1 - b) + (1 - b * x b)) := by ring
    have hpos : 0 < b * (1 - x b) * ((1 - b) + (1 - b * x b)) := by
      have h1 : 0 < 1 - x b := sub_pos.mpr hlt
      have h2 : 0 ≤ 1 - b := sub_nonneg.mpr hb1
      have h3 : 0 < 1 - b * x b := sub_pos.mpr hbx_le
      positivity
    linarith
  have hneg_val : ∀ b : ℝ, -1 ≤ b → b < 0 → x b = -1 := fun b hb1 hb0 ↦ by
    obtain ⟨hxb, hle⟩ := hfeas b (-1) (by norm_num)
    obtain ⟨hxb_ge, hxb_le⟩ := abs_le.mp hxb
    by_contra hne
    have hgt : -1 < x b := lt_of_le_of_ne hxb_ge (Ne.symm hne)
    have hbx_lt : b * x b < 1 := by
      have hm : b * x b < b * (-1) := mul_lt_mul_of_neg_left hgt hb0
      linarith
    have hdiff : (b * x b - 1) ^ 2 - (b * (-1) - 1) ^ 2 =
        (-b) * (x b + 1) * ((1 + b) + (1 - b * x b)) := by ring
    have hpos : 0 < (-b) * (x b + 1) * ((1 + b) + (1 - b * x b)) := by
      have h1 : 0 < -b := neg_pos.mpr hb0
      have h2 : 0 < x b + 1 := by linarith
      have h3 : 0 ≤ 1 + b := by linarith
      have h4 : 0 < 1 - b * x b := sub_pos.mpr hbx_lt
      positivity
    linarith
  have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_def]
      push_cast
      ring
  have hlim_pos : Tendsto (fun k : ℕ ↦ x (1 / ((k : ℝ) + 2))) atTop (𝓝 (x 0)) :=
    (hx_cont.tendsto 0).comp hdiv
  have hev_pos : ∀ k : ℕ, x (1 / ((k : ℝ) + 2)) = 1 := fun k ↦
    hpos_val _ (by positivity)
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  have hx0_one : x 0 = 1 :=
    tendsto_nhds_unique hlim_pos (tendsto_const_nhds.congr fun k ↦ (hev_pos k).symm)
  have hlim_neg : Tendsto (fun k : ℕ ↦ x (-(1 / ((k : ℝ) + 2)))) atTop (𝓝 (x 0)) :=
    (hx_cont.tendsto 0).comp (by simpa only [neg_zero] using hdiv.neg)
  have hev_neg : ∀ k : ℕ, x (-(1 / ((k : ℝ) + 2))) = -1 := fun k ↦
    hneg_val _ (by
      have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [div_le_one_of_le₀ hk (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)])
      (neg_lt_zero.mpr (by positivity))
  have hx0_neg_one : x 0 = -1 :=
    tendsto_nhds_unique hlim_neg (tendsto_const_nhds.congr fun k ↦ (hev_neg k).symm)
  linarith

/-- **Sharpness of Slater's condition for Ivanov--Tikhonov equivalence**: on `ℝ`, minimizing
`f₀ x = x` subject to `g x = x ^ 2 ≤ 0` achieves its unique minimum at `x₀ = 0`, yet no `lam ≥ 0`
makes `0` minimize `x ↦ x + lam * x ^ 2` globally on `ℝ`. -/
theorem not_ivanov_lagrange_without_slater :
    let f₀ : ℝ → ℝ := fun x ↦ x
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    ConvexOn ℝ univ f₀ ∧ ConvexOn ℝ univ g ∧ ¬ (∃ x_s : ℝ, g x_s < 0) ∧
      IsMinOn f₀ {x : ℝ | g x ≤ 0} 0 ∧
      ¬ (∃ lam : ℝ, 0 ≤ lam ∧ IsMinOn (fun x : ℝ ↦ f₀ x + lam * g x) univ 0) := by
  refine ⟨convexOn_id convex_univ, ?_, fun ⟨x_s, hx_s⟩ ↦ by linarith [sq_nonneg x_s],
    isMinOn_iff.mpr fun x hx ↦ ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    have hq := (convexOn_half_norm_sq_sub (ContinuousLinearMap.id ℝ ℝ) 0).2 (mem_univ x)
      (mem_univ z) ha hb hab
    simp only [ContinuousLinearMap.id_apply, sub_zero, Real.norm_eq_abs, sq_abs,
      smul_eq_mul] at hq ⊢
    linarith
  · have hx0 : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x))
    subst hx0
    rfl
  · rintro ⟨lam, hlam, hmin⟩
    have hden : 0 < lam + 1 := by linarith
    set x : ℝ := -(1 / (2 * (lam + 1)))
    have hle := isMinOn_iff.mp hmin x (mem_univ x)
    dsimp only at hle
    have hlt : x + lam * x ^ 2 < 0 + lam * (0 : ℝ) ^ 2 := by
      have hcalc : x + lam * x ^ 2 = -(lam + 2) / (4 * (lam + 1) ^ 2) := by
        dsimp only [x]
        field_simp [hden.ne']
        ring
      rw [hcalc, zero_pow two_ne_zero, mul_zero, add_zero]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith

end Witnesses

end ContinuousLinearMap
