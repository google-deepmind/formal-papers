/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Supercritical Boundary Trace Integrability on Bounded Lipschitz Domains

Under standard Lean axioms, this module establishes supercritical `L^q(\partial\Omega)` (`q > 2`)
boundary trace integrability and `H^1(\Omega) \to L^q(\partial\Omega)` norm bounds on any bounded
Lipschitz domain `\Omega \subset \mathbb{R} \times E` for every exponent `q > 2` satisfying the
subcritical Sobolev trace condition
`(2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹`
(i.e. `2 < q < \infty` when `\dim(\mathbb{R} \times E) \le 2` and
`2 < q < 2 (d - 1) / (d - 2)` when `d = \dim(\mathbb{R} \times E) \ge 3`).

## Main results

* `PaperLib.exists_supercritical_frontierTrace_lintegral_bound`: `lintegral` bound
  `\int_{\partial\Omega} |\gamma_\Omega u|^q \, d\sigma \le K \|u\|_{H^1(\Omega)}^q` for
  arbitrary subcritical `q > 2`.
* `PaperLib.exists_supercritical_frontierTrace_bound`: `eLpNorm` bound
  `\|\gamma_\Omega u\|_{L^q(\partial\Omega)} \le C \|u\|_{H^1(\Omega)}` for arbitrary
  subcritical `q > 2`.
* `PaperLib.memLp_frontierTrace_of_subcritical`: `MemLp` integrability of the frontier trace in
  `L^q(\partial\Omega)` for arbitrary subcritical `q > 2`.

## References

* V. Maz'ya, *Sobolev Spaces: with Applications to Elliptic Partial Differential Equations*,
  2nd ed., Springer, 2011, DOI 10.1007/978-3-642-15564-2.
* M. Marcus and L. Véron, *The Boundary Trace of Positive Solutions of Semilinear Elliptic
  Equations: the Subcritical Case*, Arch. Ration. Mech. Anal. **144** (1998), 201–231,
  DOI 10.1007/s002050050116.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib (frontierSurfaceMeasure)

namespace PaperLib

section SupercriticalTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Elementary superadditivity `a^r + b^r ≤ (a + b)^r` for `a, b ≥ 0` and `r ≥ 1`. -/
private lemma rpow_add_rpow_le_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  have hr0 : r ≠ 0 := by linarith
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, hr0]
  · have hta : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha hab_pos.le, (div_le_one hab_pos).2 (by linarith)⟩
    have htb : b / (a + b) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hb hab_pos.le, (div_le_one hab_pos).2 (by linarith)⟩
    have h1 : (a / (a + b)) ^ r ≤ a / (a + b) := by
      rcases eq_or_lt_of_le hta.1 with h0 | hpos
      · rw [← h0, Real.zero_rpow hr0]
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos hta.2 hr).trans_eq (Real.rpow_one _)
    have h2 : (b / (a + b)) ^ r ≤ b / (a + b) := by
      rcases eq_or_lt_of_le htb.1 with h0 | hpos
      · rw [← h0, Real.zero_rpow hr0]
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos htb.2 hr).trans_eq (Real.rpow_one _)
    have hsum : (a / (a + b)) ^ r + (b / (a + b)) ^ r ≤ 1 := by
      calc (a / (a + b)) ^ r + (b / (a + b)) ^ r
          ≤ a / (a + b) + b / (a + b) := add_le_add h1 h2
        _ = (a + b) / (a + b) := (add_div a b (a + b)).symm
        _ = 1 := div_self hab_pos.ne'
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab_pos.le r)
    rw [one_mul, add_mul,
      Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos r).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos r).ne'] at hmul
    exact hmul

/-- Smooth regularization `g_ε(x) = ((φ x)^2 + ε^2)^(q/2) - ε^q` as a test function on `⊤`. -/
private def rpowRegTestFun
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {q ε : ℝ} (hε : 0 < ε) :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
  TestFunction.mk
    (fun x ↦ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) - ε ^ q)
    (by
      have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (φ x) ^ 2 + ε ^ 2) :=
        (φ.contDiff.pow 2).add contDiff_const
      have hpow : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2)) := by
        rw [contDiff_iff_contDiffAt]
        intro x
        have hpos : (φ x) ^ 2 + ε ^ 2 ≠ 0 := by positivity
        exact (Real.contDiffAt_rpow_const_of_ne hpos).comp x hbase.contDiffAt
      exact hpow.sub contDiff_const)
    (by
      refine IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) ?_
      refine closure_minimal (fun x hx ↦ subset_tsupport _ ?_) (isClosed_tsupport _)
      rw [Function.mem_support] at hx ⊢
      intro hφ0
      apply hx
      simp only [hφ0, zero_pow two_ne_zero, zero_add]
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      have hexp : (2 : ℝ) * (q / 2) = q := by ring
      simp [hexp])
    (by intro _ _; trivial)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise properties of the smooth regularization `rpowRegTestFun φ hε`: lower bound by
`|φ x|^q`, nonnegativity, upper bound, and gradient norm estimate. -/
private lemma rpowRegTestFun_props
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) {q ε : ℝ} (hq : 2 < q) (hε : 0 < ε)
    (x : WithLp 2 (ℝ × E)) :
    |φ x| ^ q ≤ rpowRegTestFun φ (q := q) hε x ∧
      0 ≤ rpowRegTestFun φ (q := q) hε x ∧
      rpowRegTestFun φ (q := q) hε x ≤ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) ∧
      ‖∇ (rpowRegTestFun φ (q := q) hε : WithLp 2 (ℝ × E) → ℝ) x‖ ≤
        q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ := by
  have hbase_pos : 0 < (φ x) ^ 2 + ε ^ 2 := by positivity
  have h1 : |φ x| ^ q ≤ rpowRegTestFun φ (q := q) hε x := by
    change |φ x| ^ q ≤ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) - ε ^ q
    have ha : ((φ x) ^ 2) ^ (q / 2) = |φ x| ^ q := by
      rw [← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have hb : (ε ^ 2) ^ (q / 2) = ε ^ q := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      congr 1; push_cast; ring
    have hsup := rpow_add_rpow_le_add_rpow (sq_nonneg (φ x)) (sq_nonneg ε) (by linarith : 1 ≤ q / 2)
    rw [ha, hb] at hsup
    linarith
  have h2 : 0 ≤ rpowRegTestFun φ (q := q) hε x := (Real.rpow_nonneg (abs_nonneg _) q).trans h1
  have h3 : rpowRegTestFun φ (q := q) hε x ≤ ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) := by
    change ((φ x) ^ 2 + ε ^ 2) ^ (q / 2) - ε ^ q ≤ _
    linarith [Real.rpow_nonneg hε.le q]
  have h4 : ‖∇ (rpowRegTestFun φ (q := q) hε : WithLp 2 (ℝ × E) → ℝ) x‖ ≤
      q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ := by
    have hφd : HasFDerivAt (φ : WithLp 2 (ℝ × E) → ℝ) (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x) x :=
      (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hsq : HasFDerivAt (fun y ↦ (φ y) ^ 2 + ε ^ 2)
        ((2 * φ x) • fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x) x := by
      have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * φ x) (φ x) := by
        simpa using ((hasDerivAt_pow 2 (φ x)).add_const (ε ^ 2))
      exact hpow2.comp_hasFDerivAt x hφd
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (q / 2) - ε ^ q)
        ((q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1)) ((φ x) ^ 2 + ε ^ 2) := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hbase_pos.ne')).sub_const (ε ^ q)
    have hcomp := hrpow.comp_hasFDerivAt x hsq
    have hfderiv : fderiv ℝ (rpowRegTestFun φ (q := q) hε : WithLp 2 (ℝ × E) → ℝ) x =
        ((q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * (2 * φ x)) •
          fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x := by
      change fderiv ℝ ((fun t : ℝ ↦ t ^ (q / 2) - ε ^ q) ∘ fun y ↦ (φ y) ^ 2 + ε ^ 2) x = _
      rw [hcomp.fderiv, smul_smul]
    have hgnorm : ∀ f : WithLp 2 (ℝ × E) → ℝ, ‖∇ f x‖ = ‖fderiv ℝ f x‖ := fun f ↦ by
      simp only [gradient, LinearIsometryEquiv.norm_map]
    rw [hgnorm, hgnorm, hfderiv, norm_smul, Real.norm_eq_abs]
    have habs : |(q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * (2 * φ x)| ≤
        q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) := by
      have hsimp : (q / 2) * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * (2 * φ x) =
          q * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * φ x := by ring
      rw [hsimp, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q),
        abs_of_pos (Real.rpow_pos_of_pos hbase_pos _)]
      have hφ_le : |φ x| ≤ ((φ x) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      calc q * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * |φ x|
          ≤ q * ((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * ((φ x) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by gcongr
        _ = q * (((φ x) ^ 2 + ε ^ 2) ^ (q / 2 - 1) * ((φ x) ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ)) := by ring
        _ = q * ((φ x) ^ 2 + ε ^ 2) ^ ((q - 1) / 2) := by
            rw [← Real.rpow_add hbase_pos]; congr 2; ring
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  exact ⟨h1, h2, h3, h4⟩

/-- Test-function supercritical boundary trace estimate: for `q > 2`,
`∫_∂Ω |φ|^q dσ ≤ ‖T₁‖ * (∫_Ω |φ|^q + q * ∫_Ω |φ|^(q-1) ‖∇φ‖)`. -/
private lemma testFun_frontierTrace_rpow_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq : 2 < q) (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let T₁ := W1p.frontierTrace (p := 1) ENNReal.one_ne_top hΩ hb
    ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) ≤
      ENNReal.ofReal (‖T₁‖ * ((∫ x in (Ω : Set _), |φ x| ^ q ∂volume) +
        q * ∫ x in (Ω : Set _), |φ x| ^ (q - 1) * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ∂volume)) := by
  intro T₁
  let X := WithLp 2 (ℝ × E)
  let σ := frontierSurfaceMeasure (Ω : Set X)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_le1 (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂σ ≤
        ENNReal.ofReal (‖T₁‖ *
          ((∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) +
            q * ∫ x in (Ω : Set X),
              ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume)) := by
    let g := rpowRegTestFun φ (q := q) (hε_pos n)
    let w : W1p volume Ω 1 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 1 g)
    have htr_ae : (T₁ w : X → ℝ) =ᵐ[σ] g :=
      W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.one_ne_top hΩ hb
        g.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top g)
    have hval_ae : (W1p.value w : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] g :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top g
    have hgrad_ae : (W1p.gradient w : X → X) =ᵐ[volume.restrict (Ω : Set X)] ∇ (g : X → ℝ) :=
      (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
        (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 1) g))
    have hnorm_T : ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂σ ≤ ENNReal.ofReal ‖T₁ w‖ := by
      have h1 : ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂σ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂σ :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).1
      have h2 : ∫⁻ x, ENNReal.ofReal (g x) ∂σ = ∫⁻ x, ‖(T₁ w : X → ℝ) x‖ₑ ∂σ := by
        refine lintegral_congr_ae (htr_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, Real.eNorm_eq_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).2.1]
      have h3 : ∫⁻ x, ‖(T₁ w : X → ℝ) x‖ₑ ∂σ = ENNReal.ofReal ‖T₁ w‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (T₁ w)),
          eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (T₁ w))]
      exact h1.trans (h2.trans h3).le
    have hnorm_val : ‖W1p.value w‖ ≤
        ∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume := by
      have hmem : IntegrableOn (fun x ↦ ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2)) (Ω : Set X) volume :=
        (((φ.continuous.pow 2).add continuous_const).rpow_const
          (fun _ ↦ Or.inr (by linarith))).continuousOn.integrableOn_compact
          hb.isCompact_closure |>.mono_set subset_closure
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (W1p.value w))]
      have hcongr : ∫⁻ x in (Ω : Set X), ‖(W1p.value w : X → ℝ) x‖ₑ ∂volume =
          ∫⁻ x in (Ω : Set X), ENNReal.ofReal (g x) ∂volume := by
        refine lintegral_congr_ae (hval_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, Real.eNorm_eq_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).2.1]
      rw [hcongr]
      have hle : ∫⁻ x in (Ω : Set X), ENNReal.ofReal (g x) ∂volume ≤
          ENNReal.ofReal (∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hmem (Eventually.of_forall fun _ ↦ by positivity)]
        exact lintegral_mono fun x ↦
          ENNReal.ofReal_le_ofReal (rpowRegTestFun_props φ hq (hε_pos n) x).2.2.1
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity))
    have hnorm_grad : ‖W1p.gradient w‖ ≤
        q * ∫ x in (Ω : Set X),
          ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume := by
      have hcont_rhs : Continuous
          (fun x ↦ ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖) :=
        (((φ.continuous.pow 2).add continuous_const).rpow_const
          (fun _ ↦ Or.inr (by linarith))).mul (φ.contDiff.continuous_gradient (by simp)).norm
      have hmem : IntegrableOn
          (fun x ↦ ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖)
          (Ω : Set X) volume :=
        (hcont_rhs.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (W1p.gradient w))]
      have hcongr : ∫⁻ x in (Ω : Set X), ‖(W1p.gradient w : X → X) x‖ₑ ∂volume =
          ∫⁻ x in (Ω : Set X), ENNReal.ofReal ‖∇ (g : X → ℝ) x‖ ∂volume := by
        refine lintegral_congr_ae (hgrad_ae.mono fun x hx ↦ ?_)
        dsimp only at hx ⊢
        rw [hx, ofReal_norm]
      rw [hcongr]
      have hle : ∫⁻ x in (Ω : Set X), ENNReal.ofReal ‖∇ (g : X → ℝ) x‖ ∂volume ≤
          ENNReal.ofReal (q * ∫ x in (Ω : Set X),
            ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume) := by
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hmem.const_mul q)
            (Eventually.of_forall fun _ ↦ by positivity)]
        refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
        have := (rpowRegTestFun_props φ hq (hε_pos n) x).2.2.2
        linarith
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (by linarith) (integral_nonneg fun _ ↦ by positivity)))
    have hTw : ‖T₁ w‖ ≤ ‖T₁‖ *
        ((∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) +
          q * ∫ x in (Ω : Set X),
            ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume) :=
      calc ‖T₁ w‖ ≤ ‖T₁‖ * ‖w‖ := T₁.le_opNorm w
        _ ≤ ‖T₁‖ * (‖W1p.value w‖ + ‖W1p.gradient w‖) :=
            mul_le_mul_of_nonneg_left (W1p.norm_le_norm_value_add_norm_gradient w) (norm_nonneg T₁)
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hnorm_val hnorm_grad) (norm_nonneg T₁)
    exact hnorm_T.trans (ENNReal.ofReal_le_ofReal hTw)
  -- Pass `n → ∞` on the RHS by dominated convergence on bounded `Ω`.
  have hlim1 : Tendsto (fun n ↦ ∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume)
      atTop (𝓝 (∫ x in (Ω : Set X), |φ x| ^ q ∂volume)) := by
    have hdom : IntegrableOn (fun x ↦ ((φ x) ^ 2 + 1) ^ (q / 2)) (Ω : Set X) volume :=
      (((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).continuousOn.integrableOn_compact
        hb.isCompact_closure |>.mono_set subset_closure
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ((φ x) ^ 2 + 1) ^ (q / 2))
      (fun n ↦ (((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable)
      hdom
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (by positivity)
          (by nlinarith [hε_pos n, hε_le1 n]) (by linarith))
      (Eventually.of_forall fun x ↦ ?_)
    have hbase : Tendsto (fun n ↦ (φ x) ^ 2 + (ε n) ^ 2) atTop (𝓝 ((φ x) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε_lim.pow 2)
    have hpow := (Real.continuous_rpow_const (by linarith : 0 ≤ q / 2)).continuousAt.tendsto.comp
      hbase
    have heq : ((φ x) ^ 2) ^ (q / 2) = |φ x| ^ q := by
      rw [← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    simpa only [Function.comp_def, heq] using hpow
  have hlim2 : Tendsto
      (fun n ↦ ∫ x in (Ω : Set X),
        ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume)
      atTop (𝓝 (∫ x in (Ω : Set X), |φ x| ^ (q - 1) * ‖∇ (φ : X → ℝ) x‖ ∂volume)) := by
    have hdom : IntegrableOn
        (fun x ↦ ((φ x) ^ 2 + 1) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖) (Ω : Set X) volume :=
      ((((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).mul
        (φ.contDiff.continuous_gradient (by simp)).norm).continuousOn.integrableOn_compact
        hb.isCompact_closure |>.mono_set subset_closure
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ((φ x) ^ 2 + 1) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖)
      (fun n ↦ ((((φ.continuous.pow 2).add continuous_const).rpow_const
        (fun _ ↦ Or.inr (by linarith))).mul
        (φ.contDiff.continuous_gradient (by simp)).norm).aestronglyMeasurable)
      hdom
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by nlinarith [hε_pos n, hε_le1 n]) (by linarith))
          (norm_nonneg _))
      (Eventually.of_forall fun x ↦ ?_)
    have hbase : Tendsto (fun n ↦ (φ x) ^ 2 + (ε n) ^ 2) atTop (𝓝 ((φ x) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hε_lim.pow 2)
    have hpow := (Real.continuous_rpow_const
      (by linarith : 0 ≤ (q - 1) / 2)).continuousAt.tendsto.comp hbase
    have heq : ((φ x) ^ 2) ^ ((q - 1) / 2) = |φ x| ^ (q - 1) := by
      rw [← sq_abs (φ x), ← Real.rpow_natCast |φ x| 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    simpa only [Function.comp_def, heq] using hpow.mul tendsto_const_nhds
  have hrhs_lim : Tendsto
      (fun n ↦ ENNReal.ofReal (‖T₁‖ *
        ((∫ x in (Ω : Set X), ((φ x) ^ 2 + (ε n) ^ 2) ^ (q / 2) ∂volume) +
          q * ∫ x in (Ω : Set X),
            ((φ x) ^ 2 + (ε n) ^ 2) ^ ((q - 1) / 2) * ‖∇ (φ : X → ℝ) x‖ ∂volume)))
      atTop
      (𝓝 (ENNReal.ofReal (‖T₁‖ * ((∫ x in (Ω : Set X), |φ x| ^ q ∂volume) +
        q * ∫ x in (Ω : Set X), |φ x| ^ (q - 1) * ‖∇ (φ : X → ℝ) x‖ ∂volume)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hlim1.add (tendsto_const_nhds.mul hlim2)))
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall hstep)

/-- Subcritical exponent monotonicity: for `2 < q`, the subcritical condition for
`2 * (q - 1)` implies the subcritical condition for `q`. -/
private lemma subcritical_of_two_mul_sub_one {d : ℕ} {q : ℝ} (hq : 2 < q)
    (hq_sub : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (d : ℝ≥0∞)⁻¹) :
    (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal q)⁻¹ + (d : ℝ≥0∞)⁻¹ := by
  have hq_lt : q < 2 * (q - 1) := by linarith
  have hinv_le : (ENNReal.ofReal (2 * (q - 1)))⁻¹ ≤ (ENNReal.ofReal q)⁻¹ :=
    ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hq_lt.le)
  exact lt_of_lt_of_le hq_sub (by gcongr)

/-- Convert `eLpNorm f (ENNReal.ofReal r) μ ≤ C * ‖u‖ₑ` into `∫ |f|^r ≤ (C * ‖u‖)^r` for `r > 0`. -/
private lemma setIntegral_abs_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {r C U : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hf : AEStronglyMeasurable f μ)
    (hle : eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (C * U)) :
    ∫ x, |f x| ^ r ∂μ ≤ (C * U) ^ r := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have hlint_le : ∫⁻ x, ENNReal.ofReal (|f x| ^ r) ∂μ ≤ ENNReal.ofReal ((C * U) ^ r) := by
    have hpow := ENNReal.rpow_le_rpow hle hr.le
    rw [eLpNorm_eq_eLpNorm' hr_ne0 hr_top hf, htoReal,
      ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC hU) hr.le] at hpow
    refine (lintegral_mono fun x ↦ ?_).trans hpow
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le, Real.eNorm_eq_ofReal_abs]
  have hint : Integrable (fun x ↦ |f x| ^ r) μ := by
    refine ⟨(hf.norm.aemeasurable.pow_const r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (lintegral_mono fun x ↦ ?_).trans_lt (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (mul_nonneg hC hU) r),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
  exact hlint_le

/-- Pure real arithmetic step combining the `L^q` and `L^{2(q-1)}` bounds for `testFun`. -/
private lemma real_supercritical_combine {q Cq Cs T₁N U I₁ I₂ : ℝ}
    (hq : 2 < q) (hCq : 0 ≤ Cq) (hCs : 0 ≤ Cs) (hT : 0 ≤ T₁N) (hU : 0 ≤ U)
    (hI₁ : I₁ ≤ (Cq * U) ^ q) (hI₂ : I₂ ≤ (Cs * U) ^ (q - 1) * U) :
    T₁N * (I₁ + q * I₂) ≤ (1 + T₁N * (Cq ^ q + q * Cs ^ (q - 1))) * U ^ q := by
  have hq_split : (Cq * U) ^ q = Cq ^ q * U ^ q := Real.mul_rpow hCq hU
  have hs_split : (Cs * U) ^ (q - 1) * U = Cs ^ (q - 1) * U ^ q := by
    rw [Real.mul_rpow hCs hU, mul_assoc]
    congr 1
    rcases eq_or_lt_of_le hU with rfl | hpos
    · rw [mul_zero, Real.zero_rpow (by linarith)]
    · calc U ^ (q - 1) * U = U ^ (q - 1) * U ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = U ^ (q - 1 + 1) := (Real.rpow_add hpos _ _).symm
        _ = U ^ q := by ring_nf
  have h1 : T₁N * (I₁ + q * I₂) ≤ T₁N * (Cq ^ q * U ^ q + q * (Cs ^ (q - 1) * U ^ q)) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (hq_split ▸ hI₁) (mul_le_mul_of_nonneg_left (hs_split ▸ hI₂) (by linarith))) hT
  have h2 : T₁N * (Cq ^ q * U ^ q + q * (Cs ^ (q - 1) * U ^ q)) =
      T₁N * (Cq ^ q + q * Cs ^ (q - 1)) * U ^ q := by ring
  nlinarith [Real.rpow_nonneg hU q]

/-- Test-function case of `exists_supercritical_frontierTrace_lintegral_bound`. -/
private lemma testFun_supercritical_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq_gt2 : 2 < q) {Cq Cs : ℝ≥0}
    (hCq : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict (Ω : Set _)) ≤ Cq * ‖u‖ₑ)
    (hCs : ∀ u : W1p volume Ω 2,
      eLpNorm (W1p.value u) (ENNReal.ofReal (2 * (q - 1))) (volume.restrict (Ω : Set _)) ≤
        Cs * ‖u‖ₑ)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    let T₁ := W1p.frontierTrace (p := 1) ENNReal.one_ne_top hΩ hb
    let K : ℝ := 1 + ‖T₁‖ * ((Cq : ℝ) ^ q + q * (Cs : ℝ) ^ (q - 1))
    let uφ : W1p volume Ω 2 :=
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) ≤
      ENNReal.ofReal (K * ‖uφ‖ ^ q) := by
  intro T₁ K uφ
  let X := WithLp 2 (ℝ × E)
  let s : ℝ := 2 * (q - 1)
  have hval_ae : (W1p.value uφ : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)] φ :=
    W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have hgrad_ae : (W1p.gradient uφ : X → X) =ᵐ[volume.restrict (Ω : Set X)] ∇ (φ : X → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) φ))
  have hq_int : ∫ x in (Ω : Set X), |φ x| ^ q ∂volume ≤ ((Cq : ℝ) * ‖uφ‖) ^ q := by
    have hle : eLpNorm (φ : X → ℝ) (ENNReal.ofReal q) (volume.restrict (Ω : Set X)) ≤
        ENNReal.ofReal ((Cq : ℝ) * ‖uφ‖) := by
      rw [← eLpNorm_congr_ae hval_ae]
      exact (hCq uφ).trans_eq (by
        rw [ENNReal.ofReal_mul Cq.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm])
    exact setIntegral_abs_rpow_le_of_eLpNorm_le (by linarith) Cq.coe_nonneg (norm_nonneg _)
      φ.continuous.aestronglyMeasurable hle
  have hs_int : ∫ x in (Ω : Set X), |φ x| ^ s ∂volume ≤ ((Cs : ℝ) * ‖uφ‖) ^ s := by
    have hle : eLpNorm (φ : X → ℝ) (ENNReal.ofReal s) (volume.restrict (Ω : Set X)) ≤
        ENNReal.ofReal ((Cs : ℝ) * ‖uφ‖) := by
      rw [← eLpNorm_congr_ae hval_ae]
      exact (hCs uφ).trans_eq (by
        rw [ENNReal.ofReal_mul Cs.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm])
    exact setIntegral_abs_rpow_le_of_eLpNorm_le (by dsimp only [s]; linarith) Cs.coe_nonneg
      (norm_nonneg _) φ.continuous.aestronglyMeasurable hle
  have hgrad_sq : ∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ 2 ∂volume ≤ ‖uφ‖ ^ 2 := by
    have heq : ∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ 2 ∂volume =
        ∫ x in (Ω : Set X), ‖W1p.gradient uφ x‖ ^ 2 ∂volume :=
      integral_congr_ae (hgrad_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [heq, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq uφ]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (W1p.norm_gradient_le uφ)
  have hcs : ∫ x in (Ω : Set X), |φ x| ^ (q - 1) * ‖∇ (φ : X → ℝ) x‖ ∂volume ≤
      ((Cs : ℝ) * ‖uφ‖) ^ (q - 1) * ‖uφ‖ := by
    have hcont : Continuous (fun x ↦ |φ x| ^ (q - 1)) :=
      φ.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
      isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    obtain ⟨Mφ, hMφ⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    have hf_mem :
        MemLp (fun x ↦ |φ x| ^ (q - 1)) (ENNReal.ofReal 2) (volume.restrict (Ω : Set X)) :=
      MemLp.of_bound hcont.aestronglyMeasurable Mφ
        (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ hMφ x (subset_closure hx))
    have hg_mem :
        MemLp (fun x ↦ ‖∇ (φ : X → ℝ) x‖) (ENNReal.ofReal 2) (volume.restrict (Ω : Set X)) := by
      rw [ENNReal.ofReal_ofNat]
      exact ((Lp.memLp (W1p.gradient uφ)).ae_eq hgrad_ae).norm
    have hpair := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hf_mem hg_mem
    have h1 : (∫ x in (Ω : Set X), (|φ x| ^ (q - 1)) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤
        ((Cs : ℝ) * ‖uφ‖) ^ (q - 1) := by
      have hrew : ∀ x, (|φ x| ^ (q - 1)) ^ (2 : ℝ) = |φ x| ^ s := fun x ↦ by
        rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; dsimp only [s]; ring
      simp_rw [hrew]
      calc (∫ x in (Ω : Set X), |φ x| ^ s ∂volume) ^ (1 / 2 : ℝ)
          ≤ (((Cs : ℝ) * ‖uφ‖) ^ s) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hs_int (by norm_num)
        _ = ((Cs : ℝ) * ‖uφ‖) ^ (q - 1) := by
            rw [← Real.rpow_mul (mul_nonneg Cs.coe_nonneg (norm_nonneg _))]
            congr 1; dsimp only [s]; ring
    have h2 : (∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤
        ‖uφ‖ := by
      simp_rw [Real.rpow_two]
      calc (∫ x in (Ω : Set X), ‖∇ (φ : X → ℝ) x‖ ^ 2 ∂volume) ^ (1 / 2 : ℝ)
          ≤ (‖uφ‖ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hgrad_sq (by norm_num)
        _ = ‖uφ‖ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    exact hpair.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  exact (testFun_frontierTrace_rpow_le hΩ hb hq_gt2 φ).trans
    (ENNReal.ofReal_le_ofReal (real_supercritical_combine hq_gt2 Cq.coe_nonneg Cs.coe_nonneg
      (norm_nonneg T₁) (norm_nonneg uφ) hq_int hcs))

/-- **Supercritical frontier trace `lintegral` estimate**: on any bounded Lipschitz domain
`\Omega \subset \mathbb{R} \times E`, for every `q > 2` satisfying the subcritical Sobolev trace
condition
`(2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹`,
there exists `K > 0` such that every `u \in H^1(\Omega)` satisfies
`\int_{\partial\Omega} |\gamma_\Omega u|^q \, d\sigma \le K \|u\|_{H^1(\Omega)}^q`. -/
theorem exists_supercritical_frontierTrace_lintegral_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq : 2 < q)
    (hq_sub : (2 : ℝ≥0∞)⁻¹ <
      (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : W1p volume Ω 2,
      ∫⁻ x, ENNReal.ofReal
          (|(W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u : WithLp 2 (ℝ × E) → ℝ) x| ^
            q) ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) ≤
        ENNReal.ofReal (K * ‖u‖ ^ q) := by
  let X := WithLp 2 (ℝ × E)
  have hq_sub' : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal q)⁻¹ + (finrank ℝ X : ℝ≥0∞)⁻¹ :=
    subcritical_of_two_mul_sub_one hq hq_sub
  obtain ⟨Cq, hCq⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
    (Ω := Ω) (p := 2) ENNReal.ofReal_ne_top hq_sub' hΩ hb
  obtain ⟨Cs, hCs⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
    (Ω := Ω) (p := 2) ENNReal.ofReal_ne_top hq_sub hΩ hb
  let T₁ := W1p.frontierTrace (p := 1) ENNReal.one_ne_top hΩ hb
  let T₂ := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let σ := frontierSurfaceMeasure (Ω : Set X)
  let K : ℝ := 1 + ‖T₁‖ * ((Cq : ℝ) ^ q + q * (Cs : ℝ) ^ (q - 1))
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun u ↦ ?_⟩
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp
    ((W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ hb) u)
  choose φ hφ using ha_mem
  have hT_lim : Tendsto (fun n ↦ T₂ (a n)) atTop (𝓝 (T₂ u)) :=
    (T₂.continuous.tendsto u).comp ha_lim
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_lim).exists_seq_tendsto_ae
  have htr_ae (i : ℕ) : (T₂ (a (ns i)) : X → ℝ) =ᵐ[σ] φ (ns i) := by
    rw [← hφ (ns i)]
    exact W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (φ (ns i)).continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top _)
  have hlim_ae : ∀ᵐ x ∂σ,
      Tendsto (fun i ↦ ENNReal.ofReal (|φ (ns i) x| ^ q)) atTop
        (𝓝 (ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q))) := by
    have hall : ∀ᵐ x ∂σ, ∀ i, (T₂ (a (ns i)) : X → ℝ) x = φ (ns i) x :=
      ae_all_iff.2 htr_ae
    filter_upwards [hns_ae, hall] with x hx hxeq
    have hcont : Continuous (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ q)) :=
      ENNReal.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have h1 := (hcont.tendsto _).comp hx
    exact h1.congr fun i ↦ by dsimp only [Function.comp_apply]; rw [hxeq i]
  have hfatou :
      ∫⁻ x, ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q) ∂σ ≤
        liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (|φ (ns i) x| ^ q) ∂σ) atTop := by
    have heq : ∫⁻ x, ENNReal.ofReal (|(T₂ u : X → ℝ) x| ^ q) ∂σ =
        ∫⁻ x, liminf (fun i ↦ ENNReal.ofReal (|φ (ns i) x| ^ q)) atTop ∂σ :=
      lintegral_congr_ae (hlim_ae.mono fun x hx ↦ hx.liminf_eq.symm)
    rw [heq]
    exact lintegral_liminf_le' fun i ↦
      (ENNReal.continuous_ofReal.comp
        ((φ (ns i)).continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith))).aemeasurable
  have hrhs_lim : Tendsto (fun i ↦ ENNReal.ofReal (K * ‖a (ns i)‖ ^ q)) atTop
      (𝓝 (ENNReal.ofReal (K * ‖u‖ ^ q))) := by
    have hnorm : Tendsto (fun i ↦ ‖a (ns i)‖) atTop (𝓝 ‖u‖) :=
      (continuous_norm.tendsto u).comp (ha_lim.comp hns.tendsto_atTop)
    have hpow := ((Real.continuous_rpow_const (by linarith : 0 ≤ q)).tendsto ‖u‖).comp hnorm
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hpow)
  have hle_i (i : ℕ) : ∫⁻ x, ENNReal.ofReal (|φ (ns i) x| ^ q) ∂σ ≤
      ENNReal.ofReal (K * ‖a (ns i)‖ ^ q) := by
    rw [← hφ (ns i)]
    exact testFun_supercritical_bound hΩ hb hq hCq hCs (φ (ns i))
  exact hfatou.trans ((liminf_le_liminf (Eventually.of_forall hle_i)).trans_eq hrhs_lim.liminf_eq)

/-- **Supercritical frontier trace `eLpNorm` bound**: on any bounded Lipschitz domain
`\Omega \subset \mathbb{R} \times E`, for every `q > 2` satisfying the subcritical Sobolev trace
condition
`(2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹`,
there exists `C > 0` such that every `u \in H^1(\Omega)` satisfies
`eLpNorm (W1p.frontierTrace ... u) (ENNReal.ofReal q) (frontierSurfaceMeasure Ω) ≤ C * ‖u‖ₑ`. -/
theorem exists_supercritical_frontierTrace_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq : 2 < q)
    (hq_sub : (2 : ℝ≥0∞)⁻¹ <
      (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ u : W1p volume Ω 2,
      eLpNorm
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
            WithLp 2 (ℝ × E) → ℝ)
          (ENNReal.ofReal q)
          (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) ≤
        (C : ℝ≥0∞) * ‖u‖ₑ := by
  obtain ⟨K, hK_pos, hK⟩ := exists_supercritical_frontierTrace_lintegral_bound hΩ hb hq hq_sub
  have hq_pos : 0 < q := by linarith
  obtain ⟨C, hC_pos, hCK⟩ : ∃ C : ℝ≥0, 0 < C ∧ (C : ℝ) ^ q = K := by
    refine ⟨⟨K ^ (1 / q), Real.rpow_nonneg hK_pos.le _⟩, ?_, ?_⟩
    · change (0 : ℝ) < K ^ (1 / q)
      exact Real.rpow_pos_of_pos hK_pos _
    · change (K ^ (1 / q)) ^ q = K
      rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  let X := WithLp 2 (ℝ × E)
  let σ := frontierSurfaceMeasure (Ω : Set X)
  let f : X → ℝ := (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u : X → ℝ)
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf_meas : AEStronglyMeasurable f σ := Lp.aestronglyMeasurable _
  have hpow_le : (eLpNorm f (ENNReal.ofReal q) σ) ^ q ≤ ((C : ℝ≥0∞) * ‖u‖ₑ) ^ q := by
    have heq_lhs : (eLpNorm f (ENNReal.ofReal q) σ) ^ q = ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂σ := by
      rw [eLpNorm_eq_eLpNorm' hq_ne0 hq_top hf_meas, ENNReal.toReal_ofReal hq_pos.le,
        ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hq_pos]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    have heq_rhs : ENNReal.ofReal (K * ‖u‖ ^ q) = ((C : ℝ≥0∞) * ‖u‖ₑ) ^ q := by
      rw [← hCK, ← Real.mul_rpow C.coe_nonneg (norm_nonneg u),
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg u)) hq_pos.le,
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    rw [heq_lhs, ← heq_rhs]
    exact hK u
  have hr := ENNReal.rpow_le_rpow hpow_le (by positivity : 0 ≤ 1 / q)
  have hinv_cancel (a : ℝ≥0∞) : (a ^ q) ^ (1 / q) = a := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  simpa only [hinv_cancel] using hr

/-- **Supercritical frontier trace `MemLp` integrability**: on any bounded Lipschitz domain
`\Omega \subset \mathbb{R} \times E`, for every `q > 2` satisfying the subcritical Sobolev trace
condition
`(2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹`,
every `u \in H^1(\Omega)` has frontier trace in `L^q(\partial\Omega)`. -/
theorem memLp_frontierTrace_of_subcritical
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {q : ℝ} (hq : 2 < q)
    (hq_sub : (2 : ℝ≥0∞)⁻¹ <
      (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (u : W1p volume Ω 2) :
    MemLp
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
        WithLp 2 (ℝ × E) → ℝ)
      (ENNReal.ofReal q)
      (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) := by
  obtain ⟨C, _, hC⟩ := exists_supercritical_frontierTrace_bound hΩ hb hq hq_sub
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (by linarith))).mpr
    ((hC u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))

end SupercriticalTrace

end PaperLib
