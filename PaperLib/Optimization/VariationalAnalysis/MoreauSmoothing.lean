/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Moreau Smoothing of Convex Lipschitz Potentials

Quantitative smoothing estimates, parameter-variation bounds, and proximal composition formulas
for the Moreau–Yosida envelope $M_\mu(x) := \mathrm{re}(e_\mu \varphi(x))$ on a real Hilbert
space $H$, built on `VariationalAnalysis.proximalOp`, `TauCeti.moreauYosida`,
`TauCeti.subdifferential`, and `gradient`.

## Main declarations

- Convex Lipschitz subdifferential and envelope bounds:
  `VariationalAnalysis.isProperPotential_coe`,
  `VariationalAnalysis.convex_epigraph_coe_of_convexOn`,
  `VariationalAnalysis.lowerSemicontinuous_coe_of_continuous`,
  `VariationalAnalysis.norm_le_of_mem_subdifferential_of_lipschitzWith`,
  `VariationalAnalysis.norm_gradient_toReal_moreauYosida_le`,
  `VariationalAnalysis.norm_sub_proximalOp_le_mul`,
  `VariationalAnalysis.lipschitzWith_toReal_moreauYosida`,
  `VariationalAnalysis.toReal_moreauYosida_le_self`,
  `VariationalAnalysis.sub_toReal_moreauYosida_le`.
- Parameter monotonicity and Lipschitz variation in the smoothing parameter:
  `VariationalAnalysis.toReal_moreauYosida_sub_nonneg`,
  `VariationalAnalysis.toReal_moreauYosida_sub_le_mul_sub`,
  `VariationalAnalysis.toReal_moreauYosida_sub_div_bounds`,
  `VariationalAnalysis.norm_gradient_toReal_moreauYosida_sub_le_one_sub_div`,
  `VariationalAnalysis.norm_gradient_toReal_moreauYosida_sub_le_div_sub_one`.
- Proximal composition of the Moreau envelope:
  `VariationalAnalysis.isProperPotential_moreauYosida`,
  `VariationalAnalysis.lowerSemicontinuous_moreauYosida`,
  `VariationalAnalysis.proximalOp_moreauYosida_eq`,
  `VariationalAnalysis.isMinOn_toReal_moreauYosida_add_quad_iff`,
  `VariationalAnalysis.smul_sub_proximalOp_moreauYosida_mem_subdifferential`,
  `VariationalAnalysis.norm_proximalOp_moreauYosida_sub_le`.
- Sharpness examples:
  `VariationalAnalysis.moreauSmoothing_mul_norm_exact`,
  `VariationalAnalysis.exists_nontrivial_moreauSmoothing_exact`,
  `VariationalAnalysis.exists_nontrivial_not_moreau_linear_bound`.

## References

* Ganzhao Yuan, *ADMM for Nonconvex Optimization under Minimal Continuity Assumption*,
  arXiv:2405.03233 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Convex Lipschitz subdifferential and envelope bounds -/

section RealPotentialRegularity

/-- Every real-valued function $h : E \to \mathbb{R}$ on a nonempty type defines a proper
extended-real potential $z \mapsto (h(z) : \overline{\mathbb{R}})$. -/
theorem isProperPotential_coe {E : Type*} [Nonempty E] (h : E → ℝ) :
    IsProperPotential (fun z ↦ (h z : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, Classical.arbitrary E, EReal.coe_ne_top _⟩

/-- If $h : E \to \mathbb{R}$ is convex on `Set.univ`, then the extended-real potential
$z \mapsto (h(z) : \overline{\mathbb{R}})$ has convex real epigraph. -/
theorem convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    Convex ℝ {q : E × ℝ | ((h q.1 : EReal) ≤ q.2)} := by
  convert hh.convex_epigraph using 1
  ext ⟨z, r⟩
  simp [EReal.coe_le_coe_iff]

/-- If $h : X \to \mathbb{R}$ is continuous, then $z \mapsto (h(z) : \overline{\mathbb{R}})$ is
lower semicontinuous. -/
theorem lowerSemicontinuous_coe_of_continuous {X : Type*} [TopologicalSpace X]
    {h : X → ℝ} (hh : Continuous h) :
    LowerSemicontinuous (fun z ↦ (h z : EReal)) :=
  (continuous_coe_real_ereal.comp hh).lowerSemicontinuous

end RealPotentialRegularity

section InnerProductEnvelopeBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Subgradient norm bound for Lipschitz potentials**: if $h : H \to \mathbb{R}$ is
$C$-Lipschitz and $g \in \partial h(x)$, then $\|g\| \le C$. -/
theorem norm_le_of_mem_subdifferential_of_lipschitzWith {h : H → ℝ} {C : ℝ≥0}
    (hlip : LipschitzWith C h) {x g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x) :
    ‖g‖ ≤ C := by
  by_cases hg0 : g = 0
  · simp [hg0]
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) h).1 hg (x + g)
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hsub
  have hdist := hlip.dist_le_mul (x + g) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hdist
  have hsq : ‖g‖ ^ 2 ≤ (C : ℝ) * ‖g‖ := by linarith [le_abs_self (h (x + g) - h x)]
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
  nlinarith [sq ‖g‖]

/-- **Envelope majorization**: for convex continuous $h : H \to \mathbb{R}$ and $\mu > 0$,
$\mathrm{re}(e_\mu h(x)) \le h(x)$. -/
theorem toReal_moreauYosida_le_self {h : H → ℝ} {μ : ℝ≥0} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) (hμ : 0 < μ) (x : H) :
    (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ x).toReal ≤ h x := by
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hcont
  simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal (TauCeti.moreauYosida_le_self (fun w ↦ (h w : EReal)) μ x)
      (moreauYosida_ne_bot hprop hepi hlsc hμ x) (EReal.coe_ne_top _)

/-- **Parameter monotonicity of the real Moreau envelope**: if $0 < \mu_2 \le \mu_1$, then
$0 \le \mathrm{re}(e_{\mu_2} h(x)) - \mathrm{re}(e_{\mu_1} h(x))$. -/
theorem toReal_moreauYosida_sub_nonneg {h : H → ℝ} {μ₁ μ₂ : ℝ≥0} (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) (hμ₂ : 0 < μ₂) (hμ : μ₂ ≤ μ₁) (x : H) :
    0 ≤ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal -
      (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans_le hμ
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hcont
  have hle := EReal.toReal_le_toReal
    (TauCeti.antitone_moreauYosida (fun w ↦ (h w : EReal)) x hμ)
    (moreauYosida_ne_bot hprop hepi hlsc hμ₁ x) (moreauYosida_ne_top hprop hμ₂ x)
  linarith

end InnerProductEnvelopeBounds

section ConvexLipschitzEnvelope

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {h : H → ℝ} {C μ : ℝ≥0}

/-- **Uniform gradient bound for the Moreau envelope of a convex $C$-Lipschitz potential**:
$\|\nabla M_\mu(x)\| \le C$ for every $x \in H$ and $\mu > 0$. -/
theorem norm_gradient_toReal_moreauYosida_le (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ : 0 < μ) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ z).toReal) x‖ ≤ C := by
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hlip.continuous
  rw [gradient_toReal_moreauYosida hprop hepi hlsc hμ x]
  exact norm_le_of_mem_subdifferential_of_lipschitzWith hlip
    (smul_sub_proximalOp_mem_subdifferential hprop hepi hlsc hμ x)

/-- **Proximal displacement bound for a convex $C$-Lipschitz potential**:
$\|x - \mathrm{prox}_{\mu h}(x)\| \le \mu C$ for every $x \in H$ and $\mu > 0$. -/
theorem norm_sub_proximalOp_le_mul (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ : 0 < μ) (x : H) :
    ‖x - proximalOp (fun w ↦ (h w : EReal)) μ x‖ ≤ (μ : ℝ) * C := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hlip.continuous
  have hg := norm_gradient_toReal_moreauYosida_le hconv hlip hμ x
  rw [gradient_toReal_moreauYosida hprop hepi hlsc hμ x, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hμ_pos.le)] at hg
  have hmul := mul_le_mul_of_nonneg_left hg hμ_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at hmul

/-- **Lipschitz continuity of the Moreau envelope**: if $h : H \to \mathbb{R}$ is convex and
$C$-Lipschitz and $\mu > 0$, then $x \mapsto \mathrm{re}(e_\mu h(x))$ is $C$-Lipschitz. -/
theorem lipschitzWith_toReal_moreauYosida (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ : 0 < μ) :
    LipschitzWith C (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ z).toReal) := by
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hlip.continuous
  have hstep : ∀ x y : H,
      (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ x).toReal -
        (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ y).toReal ≤ (C : ℝ) * ‖x - y‖ := by
    intro x y
    set py := proximalOp (fun w ↦ (h w : EReal)) μ y
    set q := py + (x - y)
    have hle := TauCeti.moreauYosida_le (fun w ↦ (h w : EReal)) μ (x := x) (y := q)
      (edist_ne_top x q)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hμ x q, dist_eq_norm, ← EReal.coe_add] at hle
    have hMx_le : (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ x).toReal ≤
        h q + ‖x - q‖ ^ 2 / (2 * μ) := by
      simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hle
        (moreauYosida_ne_bot hprop hepi hlsc hμ x) (EReal.coe_ne_top _)
    have hxq : x - q = y - py := by dsimp only [q]; abel
    have hMy := toReal_moreauYosida_eq hprop hepi hlsc hμ y
    rw [EReal.toReal_coe] at hMy
    have hhq : h q - h py ≤ (C : ℝ) * ‖x - y‖ := by
      have hd := hlip.dist_le_mul q py
      rw [Real.dist_eq, dist_eq_norm, show q - py = x - y by dsimp only [q]; abel] at hd
      exact (le_abs_self _).trans hd
    rw [hxq] at hMx_le
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hswap := hstep y x
  rw [norm_sub_rev y x] at hswap
  exact abs_le.2 ⟨by linarith, hstep x y⟩

/-- **Quadratic smoothing error bound**: for convex $C$-Lipschitz $h : H \to \mathbb{R}$ and
$\mu > 0$, $h(x) - \mathrm{re}(e_\mu h(x)) \le \frac{1}{2} \mu C^2$. -/
theorem sub_toReal_moreauYosida_le (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ : 0 < μ) (x : H) :
    h x - (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ x).toReal ≤
      (1 / 2 : ℝ) * μ * (C : ℝ) ^ 2 := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hlip.continuous
  set p := proximalOp (fun w ↦ (h w : EReal)) μ x
  have hMx := toReal_moreauYosida_eq hprop hepi hlsc hμ x
  rw [EReal.toReal_coe] at hMx
  have hhd : h x - h p ≤ (C : ℝ) * ‖x - p‖ := by
    have hd := hlip.dist_le_mul x p
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  have hsq : 0 ≤ (‖x - p‖ - (μ : ℝ) * C) ^ 2 / (2 * μ) := by positivity
  have hexp : (‖x - p‖ - (μ : ℝ) * C) ^ 2 / (2 * μ) =
      ‖x - p‖ ^ 2 / (2 * μ) - (C : ℝ) * ‖x - p‖ + (1 / 2 : ℝ) * μ * (C : ℝ) ^ 2 := by
    field_simp [hμ_pos.ne']
    ring
  linarith

end ConvexLipschitzEnvelope

/-! ### Parameter monotonicity and Lipschitz variation in the smoothing parameter -/

section ParameterVariation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {h : H → ℝ} {C μ₁ μ₂ : ℝ≥0}

/-- **Lipschitz variation of the Moreau envelope in the smoothing parameter**: for convex
$C$-Lipschitz $h : H \to \mathbb{R}$ and $0 < \mu_2 \le \mu_1$,
$\mathrm{re}(e_{\mu_2} h(x)) - \mathrm{re}(e_{\mu_1} h(x)) \le \frac{1}{2} C^2 (\mu_1 - \mu_2)$. -/
theorem toReal_moreauYosida_sub_le_mul_sub (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ₂ : 0 < μ₂) (hμ : μ₂ ≤ μ₁) (x : H) :
    (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal -
        (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal ≤
      (1 / 2 : ℝ) * (C : ℝ) ^ 2 * ((μ₁ : ℝ) - μ₂) := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans_le hμ
  have hμ₁_pos : (0 : ℝ) < μ₁ := NNReal.coe_pos.2 hμ₁
  have hμ₂_pos : (0 : ℝ) < μ₂ := NNReal.coe_pos.2 hμ₂
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hlip.continuous
  set p₁ := proximalOp (fun w ↦ (h w : EReal)) μ₁ x
  set q := ((μ₂ : ℝ) / μ₁) • p₁ + (1 - (μ₂ : ℝ) / μ₁) • x
  have hle := TauCeti.moreauYosida_le (fun w ↦ (h w : EReal)) μ₂ (x := x) (y := q)
    (edist_ne_top x q)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hμ₂ x q, dist_eq_norm, ← EReal.coe_add] at hle
  have hM₂_le : (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal ≤
      h q + ‖x - q‖ ^ 2 / (2 * μ₂) := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hle
      (moreauYosida_ne_bot hprop hepi hlsc hμ₂ x) (EReal.coe_ne_top _)
  have hM₁ := toReal_moreauYosida_eq hprop hepi hlsc hμ₁ x
  rw [EReal.toReal_coe] at hM₁
  have hxq : x - q = ((μ₂ : ℝ) / μ₁) • (x - p₁) := by dsimp only [q]; module
  have hqp₁ : q - p₁ = (1 - (μ₂ : ℝ) / μ₁) • (x - p₁) := by dsimp only [q]; module
  have hratio_nonneg : 0 ≤ (μ₂ : ℝ) / μ₁ := by positivity
  have hcomp_nonneg : 0 ≤ 1 - (μ₂ : ℝ) / μ₁ :=
    sub_nonneg.2 ((div_le_one hμ₁_pos).2 (NNReal.coe_le_coe.2 hμ))
  have hxq_norm : ‖x - q‖ = ((μ₂ : ℝ) / μ₁) * ‖x - p₁‖ := by
    rw [hxq, norm_smul, Real.norm_of_nonneg hratio_nonneg]
  have hqp₁_norm : ‖q - p₁‖ = (1 - (μ₂ : ℝ) / μ₁) * ‖x - p₁‖ := by
    rw [hqp₁, norm_smul, Real.norm_of_nonneg hcomp_nonneg]
  have hhq : h q - h p₁ ≤ (C : ℝ) * ((1 - (μ₂ : ℝ) / μ₁) * ‖x - p₁‖) := by
    have hd := hlip.dist_le_mul q p₁
    rw [Real.dist_eq, dist_eq_norm, hqp₁_norm] at hd
    exact (le_abs_self _).trans hd
  have hpen : ‖x - q‖ ^ 2 / (2 * μ₂) - ‖x - p₁‖ ^ 2 / (2 * μ₁) =
      -((1 - (μ₂ : ℝ) / μ₁) * ‖x - p₁‖ ^ 2 / (2 * μ₁)) := by
    rw [hxq_norm, mul_pow]
    field_simp [hμ₁_pos.ne', hμ₂_pos.ne']
    ring
  have hsq : 0 ≤ (1 - (μ₂ : ℝ) / μ₁) * (‖x - p₁‖ - (μ₁ : ℝ) * C) ^ 2 / (2 * μ₁) := by
    positivity
  have hid : (1 - (μ₂ : ℝ) / μ₁) * (‖x - p₁‖ - (μ₁ : ℝ) * C) ^ 2 / (2 * μ₁) =
      (1 - (μ₂ : ℝ) / μ₁) * ‖x - p₁‖ ^ 2 / (2 * μ₁) -
        (C : ℝ) * ((1 - (μ₂ : ℝ) / μ₁) * ‖x - p₁‖) +
        (1 / 2 : ℝ) * (C : ℝ) ^ 2 * ((μ₁ : ℝ) - μ₂) := by
    field_simp [hμ₁_pos.ne']
    ring
  linarith

/-- **Two-sided difference-quotient bounds in the smoothing parameter**: for convex $C$-Lipschitz
$h : H \to \mathbb{R}$ and $0 < \mu_2 < \mu_1$,
$0 \le \frac{\mathrm{re}(e_{\mu_2} h(x)) - \mathrm{re}(e_{\mu_1} h(x))}{\mu_1 - \mu_2}
\le \frac{1}{2} C^2$. -/
theorem toReal_moreauYosida_sub_div_bounds (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) (x : H) :
    0 ≤ ((TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal -
          (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal) / ((μ₁ : ℝ) - μ₂) ∧
      ((TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal -
          (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal) / ((μ₁ : ℝ) - μ₂) ≤
        (1 / 2 : ℝ) * (C : ℝ) ^ 2 := by
  have hdiff_pos : (0 : ℝ) < (μ₁ : ℝ) - μ₂ := sub_pos.2 (NNReal.coe_lt_coe.2 hμ)
  refine ⟨div_nonneg (toReal_moreauYosida_sub_nonneg hconv hlip.continuous hμ₂ hμ.le x)
      hdiff_pos.le,
    (div_le_iff₀ hdiff_pos).2 (toReal_moreauYosida_sub_le_mul_sub hconv hlip hμ₂ hμ.le x)⟩

private lemma inner_gradient_sub_nonneg (hconv : ConvexOn ℝ Set.univ h)
    (hcont : Continuous h) (hμ₂ : 0 < μ₂) (hμ : μ₂ ≤ μ₁) (x : H) :
    0 ≤ ⟪(μ₁ : ℝ) • gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ z).toReal) x
          - (μ₂ : ℝ) •
            gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ z).toReal) x,
        gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ z).toReal) x -
          gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ z).toReal) x⟫_ℝ := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans_le hμ
  have hμ₁_pos : (0 : ℝ) < μ₁ := NNReal.coe_pos.2 hμ₁
  have hμ₂_pos : (0 : ℝ) < μ₂ := NNReal.coe_pos.2 hμ₂
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hcont
  set g₁ := gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ z).toReal) x
  set g₂ := gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ z).toReal) x
  set p₁ := proximalOp (fun w ↦ (h w : EReal)) μ₁ x
  set p₂ := proximalOp (fun w ↦ (h w : EReal)) μ₂ x
  have hg₁ : g₁ = (μ₁ : ℝ)⁻¹ • (x - p₁) := gradient_toReal_moreauYosida hprop hepi hlsc hμ₁ x
  have hg₂ : g₂ = (μ₂ : ℝ)⁻¹ • (x - p₂) := gradient_toReal_moreauYosida hprop hepi hlsc hμ₂ x
  have hsub₁ : g₁ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) p₁ :=
    hg₁ ▸ smul_sub_proximalOp_mem_subdifferential hprop hepi hlsc hμ₁ x
  have hsub₂ : g₂ ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) p₂ :=
    hg₂ ▸ smul_sub_proximalOp_mem_subdifferential hprop hepi hlsc hμ₂ x
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hsub₁ hsub₂
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hp_eq : p₂ - p₁ = (μ₁ : ℝ) • g₁ - (μ₂ : ℝ) • g₂ := by
    rw [hg₁, hg₂, smul_smul, smul_smul, mul_inv_cancel₀ hμ₁_pos.ne',
      mul_inv_cancel₀ hμ₂_pos.ne', one_smul, one_smul]
    abel
  rw [← hp_eq, inner_sub_right]
  linarith

/-- **Gradient variation bound in the smoothing parameter (ratio form)**: for convex
$C$-Lipschitz $h : H \to \mathbb{R}$ and $0 < \mu_2 < \mu_1$,
$\|\nabla M_{\mu_1}(x) - \nabla M_{\mu_2}(x)\| \le \bigl(1 - \frac{\mu_2}{\mu_1}\bigr) C$. -/
theorem norm_gradient_toReal_moreauYosida_sub_le_one_sub_div (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ z).toReal) x -
        gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ z).toReal) x‖ ≤
      (1 - (μ₂ : ℝ) / μ₁) * C := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans hμ
  have hμ₁_pos : (0 : ℝ) < μ₁ := NNReal.coe_pos.2 hμ₁
  have hdiff_nonneg : (0 : ℝ) ≤ (μ₁ : ℝ) - μ₂ := sub_nonneg.2 (NNReal.coe_le_coe.2 hμ.le)
  have hmono := inner_gradient_sub_nonneg hconv hlip.continuous hμ₂ hμ.le x
  set g₁ := gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ z).toReal) x
  set g₂ := gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ z).toReal) x
  have hdecomp : (μ₁ : ℝ) • g₁ - (μ₂ : ℝ) • g₂ =
      ((μ₁ : ℝ) - μ₂) • g₂ - (μ₁ : ℝ) • (g₂ - g₁) := by module
  rw [hdecomp, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  have hcs := real_inner_le_norm g₂ (g₂ - g₁)
  have hg₂_le : ‖g₂‖ ≤ C := norm_gradient_toReal_moreauYosida_le hconv hlip hμ₂ x
  have hcs2 : ((μ₁ : ℝ) - μ₂) * ⟪g₂, g₂ - g₁⟫_ℝ ≤ ((μ₁ : ℝ) - μ₂) * ((C : ℝ) * ‖g₂ - g₁‖) :=
    mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hg₂_le (norm_nonneg _)))
      hdiff_nonneg
  have hsq : (μ₁ : ℝ) * ‖g₂ - g₁‖ ^ 2 ≤ ((μ₁ : ℝ) - μ₂) * (C : ℝ) * ‖g₂ - g₁‖ := by linarith
  rw [norm_sub_rev g₁ g₂]
  by_cases hzero : ‖g₂ - g₁‖ = 0
  · rw [hzero]
    have h1 : 0 ≤ 1 - (μ₂ : ℝ) / μ₁ :=
      sub_nonneg.2 ((div_le_one hμ₁_pos).2 (NNReal.coe_le_coe.2 hμ.le))
    positivity
  have hpos : 0 < ‖g₂ - g₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hlin : (μ₁ : ℝ) * ‖g₂ - g₁‖ ≤ ((μ₁ : ℝ) - μ₂) * C := by nlinarith [sq ‖g₂ - g₁‖]
  have hdiv : ‖g₂ - g₁‖ ≤ (((μ₁ : ℝ) - μ₂) * C) / μ₁ := (le_div_iff₀' hμ₁_pos).2 hlin
  calc ‖g₂ - g₁‖ ≤ (((μ₁ : ℝ) - μ₂) * C) / μ₁ := hdiv
    _ = (1 - (μ₂ : ℝ) / μ₁) * C := by field_simp [hμ₁_pos.ne']

/-- **Gradient variation bound in the smoothing parameter (inverse-ratio form)**: for convex
$C$-Lipschitz $h : H \to \mathbb{R}$ and $0 < \mu_2 < \mu_1$,
$\|\nabla M_{\mu_1}(x) - \nabla M_{\mu_2}(x)\| \le \bigl(\frac{\mu_1}{\mu_2} - 1\bigr) C$. -/
theorem norm_gradient_toReal_moreauYosida_sub_le_div_sub_one (hconv : ConvexOn ℝ Set.univ h)
    (hlip : LipschitzWith C h) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) (x : H) :
    ‖gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ z).toReal) x -
        gradient (fun z ↦ (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ z).toReal) x‖ ≤
      ((μ₁ : ℝ) / μ₂ - 1) * C := by
  have hμ₁ : 0 < μ₁ := hμ₂.trans hμ
  have hμ₁_pos : (0 : ℝ) < μ₁ := NNReal.coe_pos.2 hμ₁
  have hμ₂_pos : (0 : ℝ) < μ₂ := NNReal.coe_pos.2 hμ₂
  have hle := norm_gradient_toReal_moreauYosida_sub_le_one_sub_div hconv hlip hμ₂ hμ x
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (NNReal.coe_nonneg C))
  have h1 : (μ₂ : ℝ) / μ₁ ≤ 1 := (div_le_one hμ₁_pos).2 (NNReal.coe_le_coe.2 hμ.le)
  have h2 : 1 ≤ (μ₁ : ℝ) / μ₂ := (one_le_div hμ₂_pos).2 (NNReal.coe_le_coe.2 hμ.le)
  have h3 : (μ₂ : ℝ) / μ₁ * ((μ₁ : ℝ) / μ₂) = 1 := by field_simp [hμ₁_pos.ne', hμ₂_pos.ne']
  nlinarith

end ParameterVariation

/-! ### Proximal composition of the Moreau envelope -/

section ProximalComposition

/-- For any proper lower semicontinuous potential $\varphi : H \to \overline{\mathbb{R}}$ with
convex real epigraph and $\mu > 0$, the Moreau–Yosida envelope $e_\mu \varphi$ is proper. -/
theorem isProperPotential_moreauYosida {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {μ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hμ : 0 < μ) :
    IsProperPotential (TauCeti.moreauYosida φ μ) :=
  ⟨moreauYosida_ne_bot hφ hconv hlsc hμ, 0, moreauYosida_ne_top hφ hμ 0⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a complete real inner product space, for any proper lower semicontinuous potential
$\varphi : H \to \overline{\mathbb{R}}$ with convex real epigraph and $\mu > 0$, the Moreau–Yosida
envelope $e_\mu \varphi$ is lower semicontinuous. -/
theorem lowerSemicontinuous_moreauYosida {φ : H → EReal} {μ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hμ : 0 < μ) :
    LowerSemicontinuous (TauCeti.moreauYosida φ μ) := by
  have hcont_real : Continuous (fun z ↦ (TauCeti.moreauYosida φ μ z).toReal) :=
    continuous_iff_continuousAt.2 fun x ↦
      (hasGradientAt_toReal_moreauYosida hφ hconv hlsc hμ x).differentiableAt.continuousAt
  have heq : TauCeti.moreauYosida φ μ = fun z ↦ ((TauCeti.moreauYosida φ μ z).toReal : EReal) :=
    funext fun z ↦ (EReal.coe_toReal (moreauYosida_ne_top hφ hμ z)
      (moreauYosida_ne_bot hφ hconv hlsc hμ z)).symm
  rw [heq]
  exact lowerSemicontinuous_coe_of_continuous hcont_real

private lemma gradient_mem_subdifferential_moreauYosida {φ : H → EReal} {μ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hμ : 0 < μ) (x : H) :
    (μ : ℝ)⁻¹ • (x - proximalOp φ μ x) ∈
      TauCeti.subdifferential (innerₗ H) (TauCeti.moreauYosida φ μ) x := by
  have hconv_M := convexOn_toReal_moreauYosida hφ hconv hlsc hμ
  have hgrad := hasGradientAt_toReal_moreauYosida hφ hconv hlsc hμ x
  have hfin (z : H) : TauCeti.moreauYosida φ μ z = ((TauCeti.moreauYosida φ μ z).toReal : EReal) :=
    (EReal.coe_toReal (moreauYosida_ne_top hφ hμ z)
      (moreauYosida_ne_bot hφ hconv hlsc hμ z)).symm
  rw [show TauCeti.moreauYosida φ μ = fun z ↦ ((TauCeti.moreauYosida φ μ z).toReal : EReal) from
    funext hfin, TauCeti.mem_subdifferential_coe_iff (innerₗ H)]
  intro y
  rw [innerₗ_apply_apply]
  set M : H → ℝ := fun z ↦ (TauCeti.moreauYosida φ μ z).toReal
  set g : H := (μ : ℝ)⁻¹ • (x - proximalOp φ μ x)
  have hsec (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      M (x + t • (y - x)) - M x - t * ⟪g, y - x⟫_ℝ ≤ t * (M y - M x - ⟪g, y - x⟫_ℝ) := by
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hcv := hconv_M.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    linarith
  by_contra! hgt
  set ε : ℝ := (M x + ⟪y - x, g⟫_ℝ - M y) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  by_cases hyx : y = x
  · subst hyx
    simp only [sub_self, inner_zero_left] at hgt
    linarith
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have ho := (hasGradientAt_iff_isLittleO.1 hgrad).bound (div_pos hε hyx_pos)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.1 ho
  set t : ℝ := min (1 / 2) ((δ / 2) / ‖y - x‖)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (half_pos hδ_pos) hyx_pos)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hdist : dist (x + t • (y - x)) x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    have htle : t * ‖y - x‖ ≤ δ / 2 := (le_div_iff₀ hyx_pos).1 (min_le_right _ _)
    linarith
  have hlt_ball := hball (x + t • (y - x)) hdist
  rw [add_sub_cancel_left, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht0.le] at hlt_ball
  have hsimp : ε / ‖y - x‖ * (t * ‖y - x‖) = t * ε := by
    field_simp [hyx_pos.ne']
  rw [hsimp] at hlt_ball
  have hlow : -(t * ε) ≤ M (x + t • (y - x)) - M x - t * ⟪g, y - x⟫_ℝ := by
    have h1 := (abs_le.1 hlt_ball).1
    rwa [real_inner_smul_right] at h1
  have hupp := hsec t ht0 ht1
  have hcomm : ⟪g, y - x⟫_ℝ = ⟪y - x, g⟫_ℝ := real_inner_comm _ _
  have h2ε : M y - M x - ⟪g, y - x⟫_ℝ = -2 * ε := by
    dsimp only [ε]
    rw [hcomm]
    ring
  rw [h2ε] at hupp
  nlinarith

/-- **Proximal composition formula for the Moreau envelope**: for any proper, convex,
lower semicontinuous potential $\varphi : H \to \overline{\mathbb{R}}$, $\mu > 0$, $\rho > 0$,
and $c \in H$,
$\mathrm{prox}_{\rho^{-1} e_\mu \varphi}(c) =
\frac{1}{1 + \mu \rho}\bigl(\mathrm{prox}_{(\mu + \rho^{-1})\varphi}(c) + \mu \rho c\bigr)$. -/
theorem proximalOp_moreauYosida_eq {φ : H → EReal} {μ ρ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hμ : 0 < μ) (hρ : 0 < ρ) (c : H) :
    proximalOp (TauCeti.moreauYosida φ μ) ρ⁻¹ c =
      ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (proximalOp φ (μ + ρ⁻¹) c + ((μ : ℝ) * ρ) • c) := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hρ_pos : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hden_pos : (0 : ℝ) < 1 + (μ : ℝ) * ρ := by positivity
  have hμρ : 0 < μ + ρ⁻¹ := add_pos hμ (inv_pos.2 hρ)
  set yBar := proximalOp φ (μ + ρ⁻¹) c
  set xBar := ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (yBar + ((μ : ℝ) * ρ) • c)
  have hsub_y : ((μ + ρ⁻¹ : ℝ≥0) : ℝ)⁻¹ • (c - yBar) ∈
      TauCeti.subdifferential (innerₗ H) φ yBar :=
    smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hμρ c
  have hcoef : (μ : ℝ)⁻¹ • (xBar - yBar) = ((μ + ρ⁻¹ : ℝ≥0) : ℝ)⁻¹ • (c - yBar) := by
    have hx_sub : xBar - yBar = (((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ)) • (c - yBar) := by
      dsimp only [xBar]
      rw [smul_add, smul_smul, show ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar +
          ((1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ)) • c - yBar =
          (((1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ))) • c -
          (1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar by module]
      have h1 : (1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ) =
          ((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ) := by ring
      have h2 : 1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ) = ((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ) := by
        field_simp [hden_pos.ne']
        ring
      rw [h1, h2, ← smul_sub]
    rw [hx_sub, smul_smul]
    congr 1
    rw [NNReal.coe_add, NNReal.coe_inv]
    field_simp [hμ_pos.ne', hρ_pos.ne', hden_pos.ne']
    ring
  have hy_eq : yBar = proximalOp φ μ xBar :=
    (eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc hμ).2 (hcoef.symm ▸ hsub_y)
  have hgrad_x : (μ : ℝ)⁻¹ • (xBar - proximalOp φ μ xBar) ∈
      TauCeti.subdifferential (innerₗ H) (TauCeti.moreauYosida φ μ) xBar :=
    gradient_mem_subdifferential_moreauYosida hφ hconv hlsc hμ xBar
  have hgrad_eq : ((ρ⁻¹ : ℝ≥0) : ℝ)⁻¹ • (c - xBar) =
      (μ : ℝ)⁻¹ • (xBar - proximalOp φ μ xBar) := by
    rw [← hy_eq, hcoef, NNReal.coe_add, NNReal.coe_inv, inv_inv]
    have hcx : c - xBar = ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (c - yBar) := by
      dsimp only [xBar]
      rw [smul_add, smul_smul, show c - (((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar +
          ((1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ)) • c) =
          (1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ)) • c -
          ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar by module]
      have h1 : 1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ) =
          (1 : ℝ) / (1 + (μ : ℝ) * ρ) := by
        field_simp [hden_pos.ne']
        ring
      rw [h1, ← smul_sub]
    rw [hcx, smul_smul]
    congr 1
    field_simp [hρ_pos.ne', hden_pos.ne']
    ring
  exact ((eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_moreauYosida hφ hconv hlsc hμ)
    (convex_epigraph_moreauYosida hφ.ne_bot hconv hμ)
    (lowerSemicontinuous_moreauYosida hφ hconv hlsc hμ) (inv_pos.2 hρ)).2
    (hgrad_eq.symm ▸ hgrad_x)).symm

/-- **Unique global minimizer characterization for quadratically regularized Moreau envelopes**:
$x$ minimizes $z \mapsto \mathrm{re}(e_\mu \varphi(z)) + \frac{\rho}{2}\|z - c\|^2$ globally if
and only if $x = \frac{1}{1 + \mu \rho}\bigl(\mathrm{prox}_{(\mu + \rho^{-1})\varphi}(c) +
\mu \rho c\bigr)$. -/
theorem isMinOn_toReal_moreauYosida_add_quad_iff {φ : H → EReal} {μ ρ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hμ : 0 < μ) (hρ : 0 < ρ) (c xBar : H) :
    IsMinOn (fun x ↦ (TauCeti.moreauYosida φ μ x).toReal + ((ρ : ℝ) / 2) * ‖x - c‖ ^ 2)
      Set.univ xBar ↔
      xBar = ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (proximalOp φ (μ + ρ⁻¹) c + ((μ : ℝ) * ρ) • c) := by
  have hρ_pos : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hρ_inv : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hM_prop := isProperPotential_moreauYosida hφ hconv hlsc hμ
  have hM_conv := convex_epigraph_moreauYosida hφ.ne_bot hconv hμ
  have hM_lsc := lowerSemicontinuous_moreauYosida hφ hconv hlsc hμ
  rw [← proximalOp_moreauYosida_eq hφ hconv hlsc hμ hρ c,
    eq_proximalOp_iff_mem_moreauYosidaResolvent hM_prop hM_conv hM_lsc hρ_inv,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  have hfin_x := (EReal.coe_toReal (moreauYosida_ne_top hφ hμ xBar)
    (moreauYosida_ne_bot hφ hconv hlsc hμ xBar)).symm
  have hfin_z := (EReal.coe_toReal (moreauYosida_ne_top hφ hμ z)
    (moreauYosida_ne_bot hφ hconv hlsc hμ z)).symm
  have hquad (w : H) : ‖w - c‖ ^ 2 / (2 * ((ρ⁻¹ : ℝ≥0) : ℝ)) = ((ρ : ℝ) / 2) * ‖w - c‖ ^ 2 := by
    rw [NNReal.coe_inv]
    field_simp [hρ_pos.ne']
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hρ_inv c xBar,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hρ_inv c z, dist_eq_norm, dist_eq_norm,
    norm_sub_rev c xBar, norm_sub_rev c z, hquad xBar, hquad z]
  conv_rhs => rw [hfin_x, hfin_z, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- **Subgradient identity for the proximal composition**:
$\rho\bigl(c - \mathrm{prox}_{\rho^{-1} e_\mu \varphi}(c)\bigr) \in
\partial \varphi\bigl(\mathrm{prox}_{(\mu + \rho^{-1})\varphi}(c)\bigr)$. -/
theorem smul_sub_proximalOp_moreauYosida_mem_subdifferential {φ : H → EReal} {μ ρ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hμ : 0 < μ) (hρ : 0 < ρ) (c : H) :
    (ρ : ℝ) • (c - proximalOp (TauCeti.moreauYosida φ μ) ρ⁻¹ c) ∈
      TauCeti.subdifferential (innerₗ H) φ (proximalOp φ (μ + ρ⁻¹) c) := by
  have hρ_pos : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hden_pos : (0 : ℝ) < 1 + (μ : ℝ) * ρ := by positivity
  have hμρ : 0 < μ + ρ⁻¹ := add_pos hμ (inv_pos.2 hρ)
  have hsub := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hμρ c
  have heq : (ρ : ℝ) • (c - proximalOp (TauCeti.moreauYosida φ μ) ρ⁻¹ c) =
      ((μ + ρ⁻¹ : ℝ≥0) : ℝ)⁻¹ • (c - proximalOp φ (μ + ρ⁻¹) c) := by
    rw [proximalOp_moreauYosida_eq hφ hconv hlsc hμ hρ c]
    set yBar := proximalOp φ (μ + ρ⁻¹) c
    have hcx : c - ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (yBar + ((μ : ℝ) * ρ) • c) =
        ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • (c - yBar) := by
      rw [smul_add, smul_smul, show c - (((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar +
          ((1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ)) • c) =
          (1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ)) • c -
          ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar by module]
      have h1 : 1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ) =
          (1 : ℝ) / (1 + (μ : ℝ) * ρ) := by
        field_simp [hden_pos.ne']
        ring
      rw [h1, ← smul_sub]
    rw [hcx, smul_smul, NNReal.coe_add, NNReal.coe_inv]
    congr 1
    field_simp [hρ_pos.ne', hden_pos.ne']
    ring
  rwa [heq]

/-- **Distance bound between proximal steps of $e_\mu h$ and $h$**: for convex $C$-Lipschitz
$h : H \to \mathbb{R}$, $\mu > 0$, $\rho > 0$, and $c \in H$,
$\|\mathrm{prox}_{\rho^{-1} e_\mu h}(c) - \mathrm{prox}_{(\mu + \rho^{-1}) h}(c)\| \le \mu C$. -/
theorem norm_proximalOp_moreauYosida_sub_le {h : H → ℝ} {C μ ρ : ℝ≥0}
    (hconv : ConvexOn ℝ Set.univ h) (hlip : LipschitzWith C h)
    (hμ : 0 < μ) (hρ : 0 < ρ) (c : H) :
    ‖proximalOp (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ) ρ⁻¹ c -
        proximalOp (fun w ↦ (h w : EReal)) (μ + ρ⁻¹) c‖ ≤ (μ : ℝ) * C := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hρ_pos : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ
  have hden_pos : (0 : ℝ) < 1 + (μ : ℝ) * ρ := by positivity
  have hprop := isProperPotential_coe h
  have hepi := convex_epigraph_coe_of_convexOn hconv
  have hlsc := lowerSemicontinuous_coe_of_continuous hlip.continuous
  have hsub := smul_sub_proximalOp_moreauYosida_mem_subdifferential hprop hepi hlsc hμ hρ c
  have hgnorm := norm_le_of_mem_subdifferential_of_lipschitzWith hlip hsub
  have hdiff : proximalOp (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ) ρ⁻¹ c -
      proximalOp (fun w ↦ (h w : EReal)) (μ + ρ⁻¹) c =
      (μ : ℝ) • ((ρ : ℝ) • (c - proximalOp (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ) ρ⁻¹ c))
      := by
    rw [proximalOp_moreauYosida_eq hprop hepi hlsc hμ hρ c]
    set yBar := proximalOp (fun w ↦ (h w : EReal)) (μ + ρ⁻¹) c
    rw [smul_add, smul_smul]
    have h1 : (1 : ℝ) / (1 + (μ : ℝ) * ρ) * ((μ : ℝ) * ρ) =
        ((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ) := by ring
    have h2 : 1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ) = ((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ) := by
      field_simp [hden_pos.ne']
      ring
    have h3 : 1 - ((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ) = (1 : ℝ) / (1 + (μ : ℝ) * ρ) := by
      field_simp [hden_pos.ne']
      ring
    rw [h1, smul_smul, show ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar +
        (((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ)) • c - yBar =
        (((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ)) • c - (1 - (1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar by
          module,
      show c - (((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar +
        (((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ)) • c) =
        (1 - ((μ : ℝ) * ρ) / (1 + (μ : ℝ) * ρ)) • c - ((1 : ℝ) / (1 + (μ : ℝ) * ρ)) • yBar by
          module,
      h2, h3, ← smul_sub, ← smul_sub, smul_smul]
    congr 1
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg hμ_pos.le]
  exact mul_le_mul_of_nonneg_left hgnorm hμ_pos.le

end ProximalComposition

/-! ### Sharpness examples -/

section Witnesses

private lemma convexOn_mul_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ≥0) : ConvexOn ℝ Set.univ (fun z : E ↦ (C : ℝ) * ‖z‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc (C : ℝ) * ‖a • x + b • y‖ ≤ (C : ℝ) * (a * ‖x‖ + b * ‖y‖) :=
        mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg C)
    _ = a * ((C : ℝ) * ‖x‖) + b * ((C : ℝ) * ‖y‖) := by ring

private lemma lipschitzWith_mul_norm {E : Type*} [SeminormedAddCommGroup E] (C : ℝ≥0) :
    LipschitzWith C (fun z : E ↦ (C : ℝ) * ‖z‖) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg C)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (NNReal.coe_nonneg C)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma proximalOp_mul_norm_of_lt {C μ : ℝ≥0} (hC : 0 < C) (hμ : 0 < μ) {x : H}
    (hx : (μ : ℝ) * C < ‖x‖) :
    proximalOp (fun z : H ↦ (((C : ℝ) * ‖z‖ : ℝ) : EReal)) μ x =
      (1 - ((μ : ℝ) * C) / ‖x‖) • x := by
  have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.2 hC
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hx_pos : 0 < ‖x‖ := (mul_pos hμ_pos hC_pos).trans hx
  have hprop := isProperPotential_coe (fun z : H ↦ (C : ℝ) * ‖z‖)
  have hepi := convex_epigraph_coe_of_convexOn (convexOn_mul_norm (E := H) C)
  have hlsc := lowerSemicontinuous_coe_of_continuous (lipschitzWith_mul_norm (E := H) C).continuous
  set p := (1 - ((μ : ℝ) * C) / ‖x‖) • x
  have hcoef_pos : 0 < 1 - ((μ : ℝ) * C) / ‖x‖ := sub_pos.2 ((div_lt_one hx_pos).2 hx)
  have hp_norm : ‖p‖ = ‖x‖ - (μ : ℝ) * C := by
    rw [norm_smul, Real.norm_of_nonneg hcoef_pos.le]
    field_simp [hx_pos.ne']
  have hg : (μ : ℝ)⁻¹ • (x - p) = ((C : ℝ) / ‖x‖) • x := by
    have hxp : x - p = (((μ : ℝ) * C) / ‖x‖) • x := by dsimp only [p]; module
    rw [hxp, smul_smul]
    congr 1
    field_simp [hμ_pos.ne', hx_pos.ne']
  have hsub : (μ : ℝ)⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (((C : ℝ) * ‖z‖ : ℝ) : EReal)) p := by
    rw [hg, TauCeti.mem_subdifferential_coe_iff (innerₗ H)]
    intro z
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_smul_right, real_inner_smul_right]
    have hpx : ⟪p, x⟫_ℝ = (1 - ((μ : ℝ) * C) / ‖x‖) * ‖x‖ ^ 2 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hterm : (C : ℝ) * ‖p‖ - ((C : ℝ) / ‖x‖) * ⟪p, x⟫_ℝ = 0 := by
      rw [hp_norm, hpx]
      field_simp [hx_pos.ne']
      ring
    have hcs : ((C : ℝ) / ‖x‖) * ⟪z, x⟫_ℝ ≤ (C : ℝ) * ‖z‖ := by
      calc ((C : ℝ) / ‖x‖) * ⟪z, x⟫_ℝ ≤ ((C : ℝ) / ‖x‖) * (‖z‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm z x) (by positivity)
        _ = (C : ℝ) * ‖z‖ := by field_simp [hx_pos.ne']
    linarith
  exact ((eq_proximalOp_iff_mem_subdifferential hprop hepi hlsc hμ).2 hsub).symm

private lemma toReal_moreauYosida_mul_norm_of_lt {C μ : ℝ≥0} (hC : 0 < C) (hμ : 0 < μ) {x : H}
    (hx : (μ : ℝ) * C < ‖x‖) :
    (TauCeti.moreauYosida (fun z : H ↦ (((C : ℝ) * ‖z‖ : ℝ) : EReal)) μ x).toReal =
      (C : ℝ) * ‖x‖ - (1 / 2 : ℝ) * μ * (C : ℝ) ^ 2 := by
  have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.2 hC
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hx_pos : 0 < ‖x‖ := (mul_pos hμ_pos hC_pos).trans hx
  have hprop := isProperPotential_coe (fun z : H ↦ (C : ℝ) * ‖z‖)
  have hepi := convex_epigraph_coe_of_convexOn (convexOn_mul_norm (E := H) C)
  have hlsc := lowerSemicontinuous_coe_of_continuous (lipschitzWith_mul_norm (E := H) C).continuous
  rw [toReal_moreauYosida_eq hprop hepi hlsc hμ x, proximalOp_mul_norm_of_lt hC hμ hx,
    EReal.toReal_coe]
  have hcoef_pos : 0 < 1 - ((μ : ℝ) * C) / ‖x‖ := sub_pos.2 ((div_lt_one hx_pos).2 hx)
  have hp_norm : ‖(1 - ((μ : ℝ) * C) / ‖x‖) • x‖ = ‖x‖ - (μ : ℝ) * C := by
    rw [norm_smul, Real.norm_of_nonneg hcoef_pos.le]
    field_simp [hx_pos.ne']
  have hxp_norm : ‖x - (1 - ((μ : ℝ) * C) / ‖x‖) • x‖ = (μ : ℝ) * C := by
    rw [show x - (1 - ((μ : ℝ) * C) / ‖x‖) • x = (((μ : ℝ) * C) / ‖x‖) • x by module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hx_pos.ne']
  rw [hp_norm, hxp_norm]
  field_simp [hμ_pos.ne']
  ring

end Witnesses

section NontrivialWitnesses

/-- **Universal scaled-norm exactness**: on any complete real inner product space $H$, for every
$0 < \mu_2 < \mu_1$, $0 < C$, and unit vector $e \in H$ ($\|e\| = 1$), the convex $C$-Lipschitz
potential $h(z) := C \|z\|$ attains simultaneous equality in both the smoothing error bound and the
parameter difference-quotient bound at $x := (2 \mu_1 C) e$. -/
theorem moreauSmoothing_mul_norm_exact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {C μ₁ μ₂ : ℝ≥0} (hC : 0 < C) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) {e : H} (he : ‖e‖ = 1) :
    let h : H → ℝ := fun z ↦ (C : ℝ) * ‖z‖
    let x : H := (2 * (μ₁ : ℝ) * C) • e
    ConvexOn ℝ Set.univ h ∧ LipschitzWith C h ∧
      h x - (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal =
        (1 / 2 : ℝ) * μ₁ * (C : ℝ) ^ 2 ∧
      ((TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal -
          (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal) / ((μ₁ : ℝ) - μ₂) =
        (1 / 2 : ℝ) * (C : ℝ) ^ 2 := by
  dsimp only
  have hμ₁ : 0 < μ₁ := hμ₂.trans hμ
  have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.2 hC
  have hμ₁_pos : (0 : ℝ) < μ₁ := NNReal.coe_pos.2 hμ₁
  have hdiff_ne : (μ₁ : ℝ) - μ₂ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hμ)).ne'
  set x : H := (2 * (μ₁ : ℝ) * C) • e
  have hx_norm : ‖x‖ = 2 * (μ₁ : ℝ) * C := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
  have hx₁ : (μ₁ : ℝ) * C < ‖x‖ := by rw [hx_norm]; nlinarith [mul_pos hμ₁_pos hC_pos]
  have hx₂ : (μ₂ : ℝ) * C < ‖x‖ :=
    (mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.2 hμ) hC_pos).trans hx₁
  refine ⟨convexOn_mul_norm C, lipschitzWith_mul_norm C, ?_, ?_⟩
  · rw [toReal_moreauYosida_mul_norm_of_lt hC hμ₁ hx₁]
    ring
  · rw [toReal_moreauYosida_mul_norm_of_lt hC hμ₂ hx₂,
      toReal_moreauYosida_mul_norm_of_lt hC hμ₁ hx₁]
    field_simp [hdiff_ne]
    ring

/-- **Exact sharpness of the smoothing bounds**: on any nontrivial real Hilbert space $H$, for
$0 < \mu_2 < \mu_1$ and $0 < C$, there exist a convex $C$-Lipschitz potential $h : H \to \mathbb{R}$
and a point $x \in H$ attaining simultaneous equality in both the smoothing error bound
$h(x) - \mathrm{re}(e_{\mu_1} h(x)) = \frac{1}{2} \mu_1 C^2$ and the parameter difference-quotient
bound $\frac{\mathrm{re}(e_{\mu_2} h(x)) - \mathrm{re}(e_{\mu_1} h(x))}{\mu_1 - \mu_2} =
\frac{1}{2} C^2$. -/
theorem exists_nontrivial_moreauSmoothing_exact (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {C μ₁ μ₂ : ℝ≥0} (hC : 0 < C) (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    ∃ (h : H → ℝ) (x : H), ConvexOn ℝ Set.univ h ∧ LipschitzWith C h ∧
      h x - (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal =
        (1 / 2 : ℝ) * μ₁ * (C : ℝ) ^ 2 ∧
      ((TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal -
          (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal) / ((μ₁ : ℝ) - μ₂) =
        (1 / 2 : ℝ) * (C : ℝ) ^ 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have he_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  exact ⟨_, _, moreauSmoothing_mul_norm_exact hC hμ₂ hμ he_norm⟩

/-- **Failure of a linear-in-$C$ bound**: on any nontrivial real Hilbert space $H$, for
$0 < \mu_2 < \mu_1$ and $C = 2$, the quadratic dependence $\frac{1}{2} C^2$ cannot be improved to
$\frac{1}{2} C$ in either the smoothing error bound or the parameter difference-quotient bound. -/
theorem exists_nontrivial_not_moreau_linear_bound (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {μ₁ μ₂ : ℝ≥0} (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) :
    ∃ (h : H → ℝ) (x : H), ConvexOn ℝ Set.univ h ∧ LipschitzWith (2 : ℝ≥0) h ∧
      ¬ (h x - (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal ≤
          (1 / 2 : ℝ) * μ₁ * (2 : ℝ)) ∧
      ¬ (((TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₂ x).toReal -
            (TauCeti.moreauYosida (fun w ↦ (h w : EReal)) μ₁ x).toReal) / ((μ₁ : ℝ) - μ₂) ≤
          (1 / 2 : ℝ) * (2 : ℝ)) := by
  have hμ₁_pos : (0 : ℝ) < μ₁ := NNReal.coe_pos.2 (hμ₂.trans hμ)
  obtain ⟨h, x, hconv, hlip, herr, hquot⟩ :=
    exists_nontrivial_moreauSmoothing_exact H (C := (2 : ℝ≥0)) two_pos hμ₂ hμ
  refine ⟨h, x, hconv, hlip, ?_, ?_⟩
  · rw [herr]
    push Not
    norm_num
    linarith
  · rw [hquot]
    push Not
    norm_num

end NontrivialWitnesses

end VariationalAnalysis

end
