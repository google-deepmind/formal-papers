/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.NFunction

import Mathlib.Analysis.Convex.Slope

/-!
# Orlicz Dual-Modular Norms, Equivalence with Luxemburg Norms, and Hölder's Inequality

For an arbitrary measure space `(α, μ)` (without σ-finiteness or `Δ₂` assumptions), a real
seminormed group `E`, and a real Krasnosel'skii–Rutickii $N$-function `Φ : ℝ → ℝ`, this module
develops Krasnosel'skii–Rutickii Young-inverse product bounds, the dual-modular unit set
`MeasureTheory.orliczDualUnitSet Φ μ`, the real Orlicz norm `MeasureTheory.orliczNorm Φ f μ`, the
two-sided equivalence `luxemburgNorm Φ f μ ≤ orliczNorm Φ f μ ≤ 2 * luxemburgNorm Φ f μ`, and the
constant-`1` Orlicz–Hölder pairing inequality. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `MeasureTheory.orliczDualUnitSet`: the dual-modular unit ball of `μ`-a.e. strongly measurable
  functions `v : α → ℝ` with `Integrable (fun x ↦ nComplement Φ (v x)) μ` and integral at most `1`.
* `MeasureTheory.orliczNorm`: the real-valued Orlicz dual-modular norm `‖f‖_{(Φ), μ}`.

## Main results

* `MeasureTheory.IsNFunction.nFunctionInv_mul_nComplement_bounds`:
  `p ≤ nFunctionInv Φ p * nFunctionInv (nComplement Φ) p ≤ 2 * p` for `p ≥ 0`.
* `MeasureTheory.orliczNorm_nonneg`, `MeasureTheory.orliczNorm_const_smul`,
  `MeasureTheory.orliczNorm_add_le`, `MeasureTheory.orliczNorm_eq_sSup_abs_integral`:
  seminorm properties, boundedness on `MemOrlicz`, and signed integral representation.
* `MeasureTheory.orliczNorm_le_two_mul_luxemburgNorm`, `MeasureTheory.luxemburgNorm_le_orliczNorm`,
  `MeasureTheory.orliczNorm_eq_zero_iff_ae_eq_zero`: two-sided equivalence between the Orlicz and
  Luxemburg norms and nullity characterization.
* `MeasureTheory.integral_norm_mul_le_orliczNorm_mul_luxemburgNorm`,
  `MeasureTheory.integral_norm_mul_le_orliczNorm`,
  `MeasureTheory.abs_integral_mul_le_orliczNorm`: constant-`1` Orlicz–Hölder pairing inequalities.

## References

* M. A. Krasnosel'skiĭ and Ya. B. Rutitskiĭ, *Convex Functions and Orlicz Spaces*,
  P. Noordhoff, Groningen, 1961 (Theorem 9.3).
* M. M. Rao and Z. D. Ren, *Theory of Orlicz Spaces*, Marcel Dekker, New York, 1991.
* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*,
  Lecture Notes in Mathematics 2236, Springer, 2019, `doi:10.1007/978-3-030-15100-3`.
* Ning-An Lai, Nico Michele Schiavone, *Lifespan estimates for the compressible Euler equations
  with damping via Orlicz spaces techniques*, arXiv:2211.11377 (2022) (source licensed under CC
  BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

section YoungInverseProduct

/-- **Krasnosel'skii–Rutickii inverse product bounds**: for any $N$-function `Φ` and `p ≥ 0`,
`p ≤ nFunctionInv Φ p * nFunctionInv (nComplement Φ) p ≤ 2 * p`. -/
theorem IsNFunction.nFunctionInv_mul_nComplement_bounds {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p : ℝ}
    (hp : 0 ≤ p) :
    p ≤ nFunctionInv Φ p * nFunctionInv (MeasureTheory.nComplement Φ) p ∧
      nFunctionInv Φ p * nFunctionInv (MeasureTheory.nComplement Φ) p ≤ 2 * p := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    have ha : 0 < nFunctionInv Φ p := by
      simpa [nFunctionInv_zero] using hΦ.strictMonoOn_nFunctionInv (mem_Ici.2 le_rfl) hp hp_pos
    have hsec := hΦ.nComplement_div_le ha
    rw [hΦ.apply_nFunctionInv hp] at hsec
    have hle := hΦ.nComplement.strictMonoOn_nFunctionInv.monotoneOn
      (hΦ.nComplement.nonneg (p / nFunctionInv Φ p)) hp hsec
    rw [hΦ.nComplement.nFunctionInv_apply, abs_of_nonneg (div_nonneg hp ha.le)] at hle
    exact (div_le_iff₀ ha).1 hle |>.trans_eq (mul_comm _ _)
  · have h1 := abs_mul_le_add_nComplement hΦ (nFunctionInv Φ p)
      (nFunctionInv (MeasureTheory.nComplement Φ) p)
    rw [abs_of_nonneg (mul_nonneg (hΦ.nFunctionInv_nonneg p)
        (hΦ.nComplement.nFunctionInv_nonneg p)),
      hΦ.apply_nFunctionInv hp, hΦ.nComplement.apply_nFunctionInv hp] at h1
    linarith

end YoungInverseProduct

section OrliczDualUnitSet

variable {α : Type*} [MeasurableSpace α]

/-- The *dual-modular unit set* of `μ`-a.e. strongly measurable functions `v : α → ℝ` whose
complementary Orlicz modular `∫ x, nComplement Φ (v x) ∂μ` is finite and at most `1`. -/
@[expose]
def orliczDualUnitSet (Φ : ℝ → ℝ) (μ : Measure α) : Set (α → ℝ) :=
  {v | AEStronglyMeasurable v μ ∧ Integrable (fun x ↦ nComplement Φ (v x)) μ ∧
    ∫ x, nComplement Φ (v x) ∂μ ≤ 1}

/-- Definitional unfolding of `MeasureTheory.orliczDualUnitSet`. -/
theorem orliczDualUnitSet_def (Φ : ℝ → ℝ) (μ : Measure α) :
    orliczDualUnitSet Φ μ =
      {v | AEStronglyMeasurable v μ ∧ Integrable (fun x ↦ nComplement Φ (v x)) μ ∧
        ∫ x, nComplement Φ (v x) ∂μ ≤ 1} := rfl

/-- Membership characterization for `MeasureTheory.orliczDualUnitSet`. -/
@[simp, grind =]
theorem mem_orliczDualUnitSet_iff {Φ : ℝ → ℝ} {μ : Measure α} {v : α → ℝ} :
    v ∈ orliczDualUnitSet Φ μ ↔
      AEStronglyMeasurable v μ ∧ Integrable (fun x ↦ nComplement Φ (v x)) μ ∧
        ∫ x, nComplement Φ (v x) ∂μ ≤ 1 := Iff.rfl

/-- The zero function belongs to `orliczDualUnitSet Φ μ` for every $N$-function `Φ`. -/
theorem zero_mem_orliczDualUnitSet {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (μ : Measure α) :
    (0 : α → ℝ) ∈ orliczDualUnitSet Φ μ := by
  refine ⟨aestronglyMeasurable_zero, ?_, ?_⟩ <;> simp [hΦ.nComplement_zero]

end OrliczDualUnitSet

section OrliczNorm

variable {α 𝕜 E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- The real-valued *Orlicz norm* `‖f‖_{(Φ), μ}` defined as the supremum of `∫ x, ‖f x‖ * |v x| ∂μ`
over all `v ∈ orliczDualUnitSet Φ μ` for which `x ↦ ‖f x‖ * |v x|` is Bochner integrable. -/
@[expose]
def orliczNorm (Φ : ℝ → ℝ) (f : α → E) (μ : Measure α) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ orliczDualUnitSet Φ μ, Integrable (fun x ↦ ‖f x‖ * |v x|) μ ∧
    r = ∫ x, ‖f x‖ * |v x| ∂μ}

/-- Definitional unfolding of `MeasureTheory.orliczNorm`. -/
theorem orliczNorm_def (Φ : ℝ → ℝ) (f : α → E) (μ : Measure α) :
    orliczNorm Φ f μ =
      sSup {r : ℝ | ∃ v ∈ orliczDualUnitSet Φ μ, Integrable (fun x ↦ ‖f x‖ * |v x|) μ ∧
        r = ∫ x, ‖f x‖ * |v x| ∂μ} := rfl

/-- Nonnegativity of `MeasureTheory.orliczNorm`. -/
theorem orliczNorm_nonneg (Φ : ℝ → ℝ) (f : α → E) (μ : Measure α) : 0 ≤ orliczNorm Φ f μ := by
  rw [orliczNorm_def]
  exact Real.sSup_nonneg fun r ⟨_, _, _, h⟩ ↦
    h ▸ integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)

/-- The Orlicz norm of the zero function vanishes. -/
@[simp, grind =]
theorem orliczNorm_zero (Φ : ℝ → ℝ) (μ : Measure α) : orliczNorm Φ (0 : α → E) μ = 0 := by
  rw [orliczNorm_def]
  exact le_antisymm (Real.sSup_le (by rintro r ⟨_, _, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro r ⟨_, _, _, rfl⟩; simp))

/-- The Orlicz norm vanishes on the zero measure. -/
@[simp, grind =]
theorem orliczNorm_zero_measure (Φ : ℝ → ℝ) (f : α → E) :
    orliczNorm Φ f (0 : Measure α) = 0 := by
  rw [orliczNorm_def]
  exact le_antisymm (Real.sSup_le (by rintro r ⟨_, _, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro r ⟨_, _, _, rfl⟩; simp))

/-- Negation invariance of `MeasureTheory.orliczNorm`. -/
@[simp, grind =]
theorem orliczNorm_neg (Φ : ℝ → ℝ) (f : α → E) (μ : Measure α) :
    orliczNorm Φ (-f) μ = orliczNorm Φ f μ := by simp [orliczNorm_def]

/-- Almost-everywhere norm congruence invariance of `MeasureTheory.orliczNorm`. -/
theorem orliczNorm_congr_norm_ae {Φ : ℝ → ℝ} {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : orliczNorm Φ f μ = orliczNorm Φ g μ := by
  have hae : ∀ v : α → ℝ, (fun x ↦ ‖f x‖ * |v x|) =ᵐ[μ] fun x ↦ ‖g x‖ * |v x| := fun v ↦
    hfg.mono fun _ hx ↦ by dsimp only; rw [hx]
  simp only [orliczNorm_def]; congr 1; ext r
  exact ⟨fun ⟨v, hv, hint, h⟩ ↦ ⟨v, hv, hint.congr (hae v), h ▸ integral_congr_ae (hae v)⟩,
    fun ⟨v, hv, hint, h⟩ ↦ ⟨v, hv, hint.congr (hae v).symm, h ▸ integral_congr_ae (hae v).symm⟩⟩

/-- Almost-everywhere congruence invariance of `MeasureTheory.orliczNorm`. -/
theorem orliczNorm_congr_ae {Φ : ℝ → ℝ} {f g : α → E} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    orliczNorm Φ f μ = orliczNorm Φ g μ :=
  orliczNorm_congr_norm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- Scalar homogeneity of `MeasureTheory.orliczNorm` over any normed field `𝕜`. -/
theorem orliczNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (Φ : ℝ → ℝ) (k : 𝕜)
    (f : α → E) (μ : Measure α) :
    orliczNorm Φ (k • f) μ = ‖k‖ * orliczNorm Φ f μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hfn : ∀ v : α → ℝ,
      (fun x ↦ ‖(k • f) x‖ * |v x|) = fun x ↦ ‖k‖ * (‖f x‖ * |v x|) := fun v ↦ by
    ext x; simp [norm_smul, mul_assoc]
  have himage :
      {r : ℝ | ∃ v ∈ orliczDualUnitSet Φ μ, Integrable (fun x ↦ ‖(k • f) x‖ * |v x|) μ ∧
        r = ∫ x, ‖(k • f) x‖ * |v x| ∂μ} =
      (‖k‖ • {r : ℝ | ∃ v ∈ orliczDualUnitSet Φ μ, Integrable (fun x ↦ ‖f x‖ * |v x|) μ ∧
        r = ∫ x, ‖f x‖ * |v x| ∂μ}) := by
    ext r; constructor
    · rintro ⟨v, hv, hint, rfl⟩
      have hint' : Integrable (fun x ↦ ‖f x‖ * |v x|) μ := by
        rw [hfn v] at hint; simpa [← mul_assoc, hk_pos.ne'] using hint.const_mul ‖k‖⁻¹
      refine ⟨∫ x, ‖f x‖ * |v x| ∂μ, ⟨v, hv, hint', rfl⟩, ?_⟩
      dsimp only; rw [smul_eq_mul, hfn v, integral_const_mul]
    · rintro ⟨_, ⟨v, hv, hint, rfl⟩, rfl⟩
      refine ⟨v, hv, (hfn v).symm ▸ hint.const_mul ‖k‖, ?_⟩
      dsimp only; rw [smul_eq_mul, hfn v, integral_const_mul]
  rw [orliczNorm_def, himage, Real.sSup_smul_of_nonneg hk_pos.le, smul_eq_mul, orliczNorm_def]

private lemma lintegral_ofReal_comp_div_luxemburg_le_one {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hr : 0 < luxemburgNorm Φ f μ) :
    ∫⁻ x, ENNReal.ofReal (Φ (‖f x‖ / luxemburgNorm Φ f μ)) ∂μ ≤ 1 := by
  have he0 : eLuxemburgNorm (toYoungFunction Φ) f μ ≠ 0 := fun h0 ↦ by
    rw [luxemburgNorm_def, h0, ENNReal.toReal_zero] at hr; exact lt_irrefl 0 hr
  have hcongr : (fun x ↦ ENNReal.ofReal (Φ (‖f x‖ / luxemburgNorm Φ f μ))) = fun x ↦
      toYoungFunction Φ (‖f x‖₊ / (eLuxemburgNorm (toYoungFunction Φ) f μ).toNNReal) := by
    ext x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm,
      ENNReal.coe_toNNReal_eq_toReal, luxemburgNorm_def]
  rw [hcongr]
  exact lintegral_div_eLuxemburgNorm_le_one hΦ.isYoungFunction hf.aestronglyMeasurable
    he0 hf.eLuxemburgNorm_lt_top.ne

private lemma norm_ae_eq_zero_of_luxemburgNorm_eq_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (h0 : luxemburgNorm Φ f μ = 0) : ∀ᵐ x ∂μ, ‖f x‖ = 0 := by
  have he0 : eLuxemburgNorm (toYoungFunction Φ) f μ = 0 := by
    rwa [luxemburgNorm_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left hf.eLuxemburgNorm_lt_top.ne] at h0
  exact (eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hf.aestronglyMeasurable).1 he0

private lemma integrable_comp_div_luxemburg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) (hr : 0 < luxemburgNorm Φ f μ) :
    Integrable (fun x ↦ Φ (‖f x‖ / luxemburgNorm Φ f μ)) μ ∧
      ∫ x, Φ (‖f x‖ / luxemburgNorm Φ f μ) ∂μ ≤ 1 := by
  have hm : AEStronglyMeasurable (fun x ↦ Φ (‖f x‖ / luxemburgNorm Φ f μ)) μ :=
    (hΦ.continuous.comp (continuous_id.div_const (luxemburgNorm Φ f μ))).comp_aestronglyMeasurable
      hf.aestronglyMeasurable.norm
  have hle1 : ∫⁻ x, ENNReal.ofReal (Φ (‖f x‖ / luxemburgNorm Φ f μ)) ∂μ ≤ 1 :=
    lintegral_ofReal_comp_div_luxemburg_le_one hΦ hf hr
  have hint : Integrable (fun x ↦ Φ (‖f x‖ / luxemburgNorm Φ f μ)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).1
      (hle1.trans_lt ENNReal.one_lt_top).ne
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_one,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
  exact hle1

private lemma integrable_and_integral_le_two_mul_luxemburg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) {v : α → ℝ}
    (hv : v ∈ orliczDualUnitSet Φ μ) :
    Integrable (fun x ↦ ‖f x‖ * |v x|) μ ∧ ∫ x, ‖f x‖ * |v x| ∂μ ≤ 2 * luxemburgNorm Φ f μ := by
  rcases eq_or_lt_of_le (luxemburgNorm_nonneg Φ f μ) with hr0 | hr
  · have hae0 : (fun x ↦ ‖f x‖ * |v x|) =ᵐ[μ] fun _ ↦ 0 :=
      (norm_ae_eq_zero_of_luxemburgNorm_eq_zero hΦ hf hr0.symm).mono
        fun x hx ↦ by dsimp only; rw [hx, zero_mul]
    exact ⟨(integrable_zero α ℝ μ).congr hae0.symm,
      by rw [integral_congr_ae hae0, integral_zero, ← hr0, mul_zero]⟩
  obtain ⟨hint_Φ, hle_Φ⟩ := integrable_comp_div_luxemburg hΦ hf hr
  set r := luxemburgNorm Φ f μ
  have hm_prod : AEStronglyMeasurable (fun x ↦ ‖f x‖ * |v x|) μ :=
    hf.aestronglyMeasurable.norm.mul (continuous_abs.comp_aestronglyMeasurable hv.1)
  have hpt : ∀ x, ‖f x‖ * |v x| ≤ r * (Φ (‖f x‖ / r) + nComplement Φ (v x)) := fun x ↦ by
    have hy := abs_mul_le_add_nComplement hΦ (‖f x‖ / r) (v x)
    rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hr.le)] at hy
    have hmul := mul_le_mul_of_nonneg_left hy hr.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hr.ne'] at hmul
  have hint_sum : Integrable (fun x ↦ r * (Φ (‖f x‖ / r) + nComplement Φ (v x))) μ :=
    (hint_Φ.add hv.2.1).const_mul r
  have hint_prod : Integrable (fun x ↦ ‖f x‖ * |v x|) μ :=
    Integrable.mono' hint_sum hm_prod (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]; exact hpt x)
  have hint_le := integral_mono hint_prod hint_sum hpt
  rw [integral_const_mul, integral_add hint_Φ hv.2.1] at hint_le
  exact ⟨hint_prod, hint_le.trans (by nlinarith [hv.2.2])⟩

/-- If `f ∈ MemOrlicz (toYoungFunction Φ) · μ` and `v ∈ orliczDualUnitSet Φ μ`, then
`x ↦ ‖f x‖ * |v x|` is Bochner integrable. -/
theorem integrable_norm_mul_of_memOrlicz {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) {v : α → ℝ}
    (hv : v ∈ orliczDualUnitSet Φ μ) : Integrable (fun x ↦ ‖f x‖ * |v x|) μ :=
  (integrable_and_integral_le_two_mul_luxemburg hΦ hf hv).1

/-- For `f ∈ MemOrlicz (toYoungFunction Φ) · μ`, the set of pairings defining `orliczNorm Φ f μ`
is bounded above. -/
theorem orliczNorm_bddAbove {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    BddAbove {r : ℝ | ∃ v ∈ orliczDualUnitSet Φ μ, Integrable (fun x ↦ ‖f x‖ * |v x|) μ ∧
      r = ∫ x, ‖f x‖ * |v x| ∂μ} := by
  refine ⟨2 * luxemburgNorm Φ f μ, ?_⟩
  rintro _ ⟨v, hv, _, rfl⟩
  exact (integrable_and_integral_le_two_mul_luxemburg hΦ hf hv).2

/-- Every dual unit test function `v ∈ orliczDualUnitSet Φ μ` satisfies
`∫ x, ‖f x‖ * |v x| ∂μ ≤ orliczNorm Φ f μ` when `f ∈ MemOrlicz (toYoungFunction Φ) · μ`. -/
theorem integral_norm_abs_mul_le_orliczNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) {v : α → ℝ}
    (hv : v ∈ orliczDualUnitSet Φ μ) : ∫ x, ‖f x‖ * |v x| ∂μ ≤ orliczNorm Φ f μ :=
  le_csSup (orliczNorm_bddAbove hΦ hf) ⟨v, hv, integrable_norm_mul_of_memOrlicz hΦ hf hv, rfl⟩

/-- **Triangle inequality for `MeasureTheory.orliczNorm`** on `MemOrlicz (toYoungFunction Φ)`. -/
theorem orliczNorm_add_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f g : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) (hg : MemOrlicz (toYoungFunction Φ) g μ) :
    orliczNorm Φ (f + g) μ ≤ orliczNorm Φ f μ + orliczNorm Φ g μ := by
  rw [orliczNorm_def]
  refine Real.sSup_le ?_ (add_nonneg (orliczNorm_nonneg Φ f μ) (orliczNorm_nonneg Φ g μ))
  rintro r ⟨v, hv, _, rfl⟩
  have hif := integrable_norm_mul_of_memOrlicz hΦ hf hv
  have hig := integrable_norm_mul_of_memOrlicz hΦ hg hv
  have hle : ∫ x, ‖(f + g) x‖ * |v x| ∂μ ≤ ∫ x, (‖f x‖ * |v x| + ‖g x‖ * |v x|) ∂μ :=
    integral_mono ((hif.add hig).mono'
      ((hf.aestronglyMeasurable.add hg.aestronglyMeasurable).norm.mul
        (continuous_abs.comp_aestronglyMeasurable hv.1))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (abs_nonneg _)).trans_eq
          (add_mul _ _ _)))
      (hif.add hig) fun x ↦
        (mul_le_mul_of_nonneg_right (norm_add_le _ _) (abs_nonneg _)).trans_eq (add_mul _ _ _)
  rw [integral_add hif hig] at hle
  exact hle.trans (add_le_add (integral_norm_abs_mul_le_orliczNorm hΦ hf hv)
    (integral_norm_abs_mul_le_orliczNorm hΦ hg hv))

/-- **Signed integral characterization of `MeasureTheory.orliczNorm`** for scalar `u : α → ℝ` in
`MemOrlicz (toYoungFunction Φ) · μ`. -/
theorem orliczNorm_eq_sSup_abs_integral {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {u : α → ℝ}
    {μ : Measure α} (hu : MemOrlicz (toYoungFunction Φ) u μ) :
    orliczNorm Φ u μ =
      sSup {r : ℝ | ∃ v ∈ orliczDualUnitSet Φ μ, r = |∫ x, u x * v x ∂μ|} := by
  have habs_le : ∀ v ∈ orliczDualUnitSet Φ μ, |∫ x, u x * v x ∂μ| ≤ orliczNorm Φ u μ := fun v hv ↦
    ((norm_integral_le_integral_norm (fun x ↦ u x * v x)).trans_eq
      (integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_mul]))).trans
      (integral_norm_abs_mul_le_orliczNorm hΦ hu hv)
  have hbdd : BddAbove {r : ℝ | ∃ v ∈ orliczDualUnitSet Φ μ, r = |∫ x, u x * v x ∂μ|} :=
    ⟨orliczNorm Φ u μ, fun _ ⟨v, hv, h⟩ ↦ h ▸ habs_le v hv⟩
  refine le_antisymm ?_ (Real.sSup_le (fun _ ⟨v, hv, h⟩ ↦ h ▸ habs_le v hv)
    (orliczNorm_nonneg Φ u μ))
  rw [orliczNorm_def]
  refine Real.sSup_le ?_ (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))
  rintro r ⟨v, hv, _, rfl⟩
  let sgn : α → ℝ := fun x ↦ if 0 ≤ hu.aestronglyMeasurable.mk u x then 1 else -1
  let w : α → ℝ := fun x ↦ sgn x * |v x|
  have hsgn_meas : Measurable sgn := Measurable.ite (measurableSet_le measurable_const
    hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable) measurable_const measurable_const
  have hw_abs : ∀ x, |w x| = |v x| := fun x ↦ by dsimp only [w, sgn]; split_ifs <;> simp
  have hw_mem : w ∈ orliczDualUnitSet Φ μ :=
    ⟨hsgn_meas.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hv.1),
      by simpa only [← nComplement_abs Φ (w _), hw_abs, nComplement_abs] using hv.2.1,
      by simpa only [← nComplement_abs Φ (w _), hw_abs, nComplement_abs] using hv.2.2⟩
  have hae_mul : (fun x ↦ |u x| * |v x|) =ᵐ[μ] fun x ↦ u x * w x := by
    filter_upwards [hu.aestronglyMeasurable.ae_eq_mk] with x hx
    dsimp only [w, sgn]; rw [hx]
    split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · push Not at h0; rw [abs_of_neg h0]; ring
  have hint_eq : ∫ x, ‖u x‖ * |v x| ∂μ = |∫ x, u x * w x ∂μ| := by
    have hnn : 0 ≤ ∫ x, ‖u x‖ * |v x| ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)
    have heq : ∫ x, ‖u x‖ * |v x| ∂μ = ∫ x, u x * w x ∂μ := by
      simpa only [Real.norm_eq_abs] using integral_congr_ae hae_mul
    rw [heq] at hnn ⊢; rw [abs_of_nonneg hnn]
  exact hint_eq ▸ le_csSup hbdd ⟨w, hw_mem, rfl⟩

end OrliczNorm

section EquivalenceAndHolder

variable {α E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- **Upper equivalence bound**: `orliczNorm Φ f μ ≤ 2 * luxemburgNorm Φ f μ` for every
`f ∈ MemOrlicz (toYoungFunction Φ) · μ`. -/
theorem orliczNorm_le_two_mul_luxemburgNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    orliczNorm Φ f μ ≤ 2 * luxemburgNorm Φ f μ := by
  rw [orliczNorm_def]
  exact Real.sSup_le (fun _ ⟨v, hv, _, h⟩ ↦
    h ▸ (integrable_and_integral_le_two_mul_luxemburg hΦ hf hv).2)
    (mul_nonneg zero_le_two (luxemburgNorm_nonneg Φ f μ))

private def nRightSlope (Φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ v > a, y = (Φ v - Φ a) / (v - a)}

private lemma bddBelow_slopeSet {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (a : ℝ) :
    BddBelow {y : ℝ | ∃ v > a, y = (Φ v - Φ a) / (v - a)} :=
  ⟨(Φ a - Φ (a - 1)) / (a - (a - 1)), fun _ ⟨v, hv, h⟩ ↦
    h ▸ hΦ.convexOn.slope_mono_adjacent (mem_univ (a - 1)) (mem_univ v) (by linarith) hv⟩

private lemma nonempty_slopeSet (Φ : ℝ → ℝ) (a : ℝ) :
    {y : ℝ | ∃ v > a, y = (Φ v - Φ a) / (v - a)}.Nonempty :=
  ⟨(Φ (a + 1) - Φ a) / (a + 1 - a), a + 1, by linarith, rfl⟩

private lemma monotone_nRightSlope {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Monotone (nRightSlope Φ) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  refine le_csInf (nonempty_slopeSet Φ b) fun _ ⟨v, hv, h⟩ ↦ ?_
  subst h
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  exact (csInf_le (bddBelow_slopeSet hΦ a) ⟨(a + b) / 2, ham, rfl⟩).trans
    ((hΦ.convexOn.slope_mono_adjacent (mem_univ a) (mem_univ b) ham hmb).trans
      (hΦ.convexOn.slope_mono_adjacent (mem_univ ((a + b) / 2)) (mem_univ v) hmb hv))

private lemma nRightSlope_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : nRightSlope Φ 0 = 0 := by
  refine le_antisymm ?_ (le_csInf (nonempty_slopeSet Φ 0) fun _ ⟨v, hv, h⟩ ↦ by
    subst h; rw [hΦ.map_zero, sub_zero, sub_zero]; exact div_nonneg (hΦ.nonneg v) hv.le)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨v, hv0, hv_lt⟩ := (eventually_mem_nhdsWithin.and
    ((tendsto_order.1 hΦ.tendsto_div_nhdsWithin_zero).2 ε hε)).exists
  have hle : nRightSlope Φ 0 ≤ (Φ v - Φ 0) / (v - 0) :=
    csInf_le (bddBelow_slopeSet hΦ 0) ⟨v, hv0, rfl⟩
  rw [hΦ.map_zero, sub_zero, sub_zero] at hle; linarith

private lemma nRightSlope_nonneg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ nRightSlope Φ a := (nRightSlope_zero hΦ).symm.trans_le (monotone_nRightSlope hΦ ha)

private lemma mul_nRightSlope_eq_add_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {a : ℝ}
    (ha : 0 ≤ a) :
    a * nRightSlope Φ a = Φ a + MeasureTheory.nComplement Φ (nRightSlope Φ a) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [nRightSlope_zero hΦ, hΦ.map_zero, hΦ.nComplement_zero]
  set s := nRightSlope Φ a
  have hs_nn : 0 ≤ s := nRightSlope_nonneg hΦ ha
  have hsup : ∀ u : ℝ, Φ a + s * (u - a) ≤ Φ u := fun u ↦ by
    rcases lt_trichotomy u a with hua | rfl | hau
    · have hle : (Φ a - Φ u) / (a - u) ≤ s :=
        le_csInf (nonempty_slopeSet Φ a) fun _ ⟨v, hv, h⟩ ↦
          h ▸ hΦ.convexOn.slope_mono_adjacent (mem_univ u) (mem_univ v) hua hv
      rw [div_le_iff₀ (sub_pos.2 hua)] at hle; linarith
    · simp
    · have hle : s ≤ (Φ u - Φ a) / (u - a) := csInf_le (bddBelow_slopeSet hΦ a) ⟨u, hau, rfl⟩
      rw [le_div_iff₀ (sub_pos.2 hau)] at hle; linarith
  have hcomp : MeasureTheory.nComplement Φ s ≤ a * s - Φ a := by
    rw [nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ fun _ ⟨u, _, h⟩ ↦ ?_
    subst h; rw [abs_of_nonneg hs_nn]; linarith [hsup u]
  have hsub := hΦ.sub_le_nComplement ha s
  rw [abs_of_nonneg hs_nn] at hsub; linarith

private lemma exists_fin_meas_annulus_gt {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {μ : Measure α}
    {f₀ : α → E} (hf₀ : StronglyMeasurable f₀) {R r : ℝ} (hR : 0 < R)
    (hleR : ∫⁻ x, ENNReal.ofReal (Φ (‖f₀ x‖ / R)) ∂μ ≤ 1)
    (hgt : (1 : ℝ≥0∞) < ∫⁻ x, ENNReal.ofReal (Φ (‖f₀ x‖ / r)) ∂μ) :
    ∃ (E : Set α) (k : ℕ), MeasurableSet E ∧ μ E < ∞ ∧ (∀ x ∈ E, ‖f₀ x‖ ≤ (k : ℝ)) ∧
      (1 : ℝ≥0∞) < ∫⁻ x, E.indicator (fun y ↦ ENNReal.ofReal (Φ (‖f₀ y‖ / r))) x ∂μ := by
  let A : ℕ → Set α := fun k ↦ {x | 1 / ((k : ℝ) + 1) ≤ ‖f₀ x‖ ∧ ‖f₀ x‖ ≤ (k : ℝ)}
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_le measurable_const hf₀.norm.measurable).inter
      (measurableSet_le hf₀.norm.measurable measurable_const)
  have hAmono : Monotone A := fun m n hmn x hx ↦
    ⟨le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hx.1,
      le_trans hx.2 (by exact_mod_cast hmn)⟩
  have hm : ∀ k, Measurable fun x ↦
      (A k).indicator (fun y ↦ ENNReal.ofReal (Φ (‖f₀ y‖ / r))) x := fun k ↦
    ((ENNReal.continuous_ofReal.comp hΦ.continuous).measurable.comp
      (hf₀.norm.measurable.div_const r)).indicator (hAm k)
  have hsup : ⨆ k, ∫⁻ x, (A k).indicator (fun y ↦ ENNReal.ofReal (Φ (‖f₀ y‖ / r))) x ∂μ =
      ∫⁻ x, ENNReal.ofReal (Φ (‖f₀ x‖ / r)) ∂μ := by
    rw [← lintegral_iSup hm
      (fun m n hmn x ↦ indicator_le_indicator_of_subset (hAmono hmn) (fun _ ↦ zero_le) x)]
    refine lintegral_congr fun x ↦ ?_
    rcases eq_or_ne ‖f₀ x‖ 0 with hx0 | hx0
    · have h0 : ∀ i, (A i).indicator (fun y ↦ ENNReal.ofReal (Φ (‖f₀ y‖ / r))) x = 0 := fun i ↦
        by by_cases h : x ∈ A i <;> simp [h, hx0, hΦ.map_zero]
      simp [h0, hx0, hΦ.map_zero]
    · obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))
      obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖f₀ x‖
      have hxA : x ∈ A (max k₁ k₂) :=
        ⟨le_trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_left k₁ k₂) 1)) hk₁.le,
          hk₂.trans (by exact_mod_cast le_max_right k₁ k₂)⟩
      exact le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ x)
        (le_iSup_of_le (max k₁ k₂) (by rw [indicator_of_mem hxA]))
  rw [← hsup, lt_iSup_iff] at hgt; obtain ⟨k, hk⟩ := hgt
  have hμA : μ (A k) < ∞ := by
    set δ := Φ (1 / (R * ((k : ℝ) + 1)))
    have hδ_pos : 0 < δ := hΦ.pos_of_ne_zero (one_div_pos.2 (mul_pos hR (by positivity))).ne'
    have hsub : A k ⊆ {x | ENNReal.ofReal δ ≤ ENNReal.ofReal (Φ (‖f₀ x‖ / R))} := fun x hx ↦
      ENNReal.ofReal_le_ofReal (hΦ.strictMonoOn_Ici.monotoneOn
        (one_div_nonneg.2 (mul_nonneg hR.le (by positivity))) (div_nonneg (norm_nonneg _) hR.le)
        (by rw [div_mul_eq_div_div_swap]; exact div_le_div_of_nonneg_right hx.1 hR.le))
    have hmeas_le := mul_meas_ge_le_lintegral₀ (μ := μ)
      ((ENNReal.continuous_ofReal.comp hΦ.continuous).measurable.comp
        (hf₀.norm.measurable.div_const R)).aemeasurable (ENNReal.ofReal δ)
    have hmul_le : ENNReal.ofReal δ * μ (A k) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmeas_le.trans hleR)
    exact lt_top_iff_ne_top.2 fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hδ_pos).ne'] at hmul_le
      exact not_lt_of_ge hmul_le ENNReal.one_lt_top
  exact ⟨A k, k, hAm k, hμA, fun _ hx ↦ hx.2, hk⟩

private lemma exists_orlicz_gt_of_lt_luxemburg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) {r : ℝ}
    (hr : 0 < r) (hr_lt : r < luxemburgNorm Φ f μ) : r ≤ orliczNorm Φ f μ := by
  -- Step 1: Pass to a strongly measurable representative and establish modular strictness at `r`.
  set f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_mem : MemOrlicz (toYoungFunction Φ) f₀ μ := hf.congr_ae hf.aestronglyMeasurable.ae_eq_mk
  have hnorm_eq : luxemburgNorm Φ f₀ μ = luxemburgNorm Φ f μ := by
    rw [luxemburgNorm_def, luxemburgNorm_def,
      eLuxemburgNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk.symm]
  rw [← orliczNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk.symm]
  set R := luxemburgNorm Φ f μ; have hR : 0 < R := hr.trans hr_lt
  have hleR : ∫⁻ x, ENNReal.ofReal (Φ (‖f₀ x‖ / R)) ∂μ ≤ 1 := by
    simpa only [hnorm_eq] using
      lintegral_ofReal_comp_div_luxemburg_le_one hΦ hf₀_mem (hnorm_eq.symm ▸ hR)
  have hgt_r : (1 : ℝ≥0∞) < ∫⁻ x, ENNReal.ofReal (Φ (‖f₀ x‖ / r)) ∂μ := by
    by_contra! hle
    let rnn : ℝ≥0 := ⟨r, hr.le⟩
    have hcongr : (fun x ↦ toYoungFunction Φ (‖f₀ x‖₊ / rnn)) =
        fun x ↦ ENNReal.ofReal (Φ (‖f₀ x‖ / r)) := by
      ext x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl
    have he_le := (eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hf₀_mem.aestronglyMeasurable
      (hr : 0 < rnn)).2 (hcongr ▸ hle)
    have hle_real : R ≤ r := by
      have h := ENNReal.toReal_mono ENNReal.coe_ne_top he_le
      rwa [ENNReal.coe_toReal, ← luxemburgNorm_def, hnorm_eq] at h
    linarith
  -- Step 2: Restrict to a finite-measure bounded annulus `E` with modular at scale `r` above `1`.
  obtain ⟨E, k, hEm, hμE, hk_bd, hk_gt⟩ := exists_fin_meas_annulus_gt hΦ hf₀_sm hR hleR hgt_r
  -- Step 3: Build the right-slope dual candidate `w` on `E` and compute its exact Young pairing.
  let w : α → ℝ := E.indicator fun x ↦ nRightSlope Φ (‖f₀ x‖ / r)
  have hw_meas : Measurable w :=
    ((monotone_nRightSlope hΦ).measurable.comp (hf₀_sm.norm.measurable.div_const r)).indicator hEm
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ by
    by_cases hx : x ∈ E
    · simp only [w, indicator_of_mem hx]
      exact nRightSlope_nonneg hΦ (div_nonneg (norm_nonneg _) hr.le)
    · simp [w, hx]
  have hw_bd : ∀ x, w x ≤ nRightSlope Φ ((k : ℝ) / r) := fun x ↦ by
    by_cases hx : x ∈ E
    · simp only [w, indicator_of_mem hx]
      exact monotone_nRightSlope hΦ (div_le_div_of_nonneg_right (hk_bd x hx) hr.le)
    · simp only [w, indicator_of_notMem hx]
      exact nRightSlope_nonneg hΦ (div_nonneg (Nat.cast_nonneg k) hr.le)
  have hint_bound : ∀ {g : α → ℝ} (C : ℝ), Measurable g →
      (∀ x ∈ E, ‖g x‖ ≤ C) → (∀ x, x ∉ E → g x = 0) → Integrable g μ := fun {g} C hgm hE h0 ↦
    Integrable.mono' ((integrableOn_const (C := (1 : ℝ)) (hs := hμE.ne)).integrable_indicator hEm
      |>.const_mul C) hgm.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ E
        · simpa [indicator_of_mem hx] using hE x hx
        · simp [indicator_of_notMem hx, h0 x hx])
  have hint_Φ : Integrable (E.indicator fun x ↦ Φ (‖f₀ x‖ / r)) μ :=
    hint_bound (Φ ((k : ℝ) / r))
      ((hΦ.continuous.measurable.comp (hf₀_sm.norm.measurable.div_const r)).indicator hEm)
      (fun x hx ↦ by
        rw [indicator_of_mem hx, Real.norm_of_nonneg (hΦ.nonneg _)]
        exact hΦ.strictMonoOn_Ici.monotoneOn (div_nonneg (norm_nonneg _) hr.le)
          (div_nonneg (Nat.cast_nonneg k) hr.le)
          (div_le_div_of_nonneg_right (hk_bd x hx) hr.le))
      (fun x hx ↦ indicator_of_notMem hx _)
  have hint_Ψ : Integrable (fun x ↦ MeasureTheory.nComplement Φ (w x)) μ :=
    hint_bound (MeasureTheory.nComplement Φ (nRightSlope Φ ((k : ℝ) / r)))
      (hΦ.nComplement.continuous.measurable.comp hw_meas)
      (fun x _ ↦ by
        rw [Real.norm_of_nonneg (hΦ.nComplement.nonneg _)]
        exact hΦ.nComplement.strictMonoOn_Ici.monotoneOn (hw_nn x)
          (nRightSlope_nonneg hΦ (div_nonneg (Nat.cast_nonneg k) hr.le)) (hw_bd x))
      (fun x hx ↦ by simp [w, hx, hΦ.nComplement_zero])
  let IΦ := ∫ x, E.indicator (fun y ↦ Φ (‖f₀ y‖ / r)) x ∂μ
  let IΨ := ∫ x, MeasureTheory.nComplement Φ (w x) ∂μ
  have hIΦ_gt : 1 < IΦ := by
    have hofReal : ENNReal.ofReal IΦ =
        ∫⁻ x, E.indicator (fun y ↦ ENNReal.ofReal (Φ (‖f₀ y‖ / r))) x ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_Φ (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ E <;> simp [hx, hΦ.nonneg])]
      exact lintegral_congr fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]
    have hlt := hk_gt; rw [← hofReal] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 (by simpa using hlt)
  have hIΨ_nn : 0 ≤ IΨ := integral_nonneg fun _ ↦ hΦ.nComplement.nonneg _
  have hI_eq : ∫ x, (‖f₀ x‖ / r) * w x ∂μ = IΦ + IΨ := by
    rw [← integral_add hint_Φ hint_Ψ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ E
    · simp only [w, indicator_of_mem hx]
      exact mul_nRightSlope_eq_add_nComplement hΦ (div_nonneg (norm_nonneg _) hr.le)
    · simp [w, hx, hΦ.nComplement_zero]
  -- Step 4: Rescale `w` into `orliczDualUnitSet Φ μ` by `M = max 1 IΨ` and conclude `r ≤ ‖f₀‖`.
  set M := max 1 IΨ
  have hM1 : 1 ≤ M := le_max_left 1 IΨ
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let v : α → ℝ := fun x ↦ M⁻¹ * w x
  have hv_le : ∀ x, MeasureTheory.nComplement Φ (v x) ≤
      M⁻¹ * MeasureTheory.nComplement Φ (w x) := fun x ↦ by
    have hc := hΦ.nComplement.convexOn.2 (mem_univ (0 : ℝ)) (mem_univ (w x))
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hM1)) (inv_nonneg.2 hM_pos.le) (sub_add_cancel 1 M⁻¹)
    simpa only [smul_eq_mul, mul_zero, zero_add, hΦ.nComplement_zero] using hc
  have hv_int : Integrable (fun x ↦ MeasureTheory.nComplement Φ (v x)) μ :=
    Integrable.mono' (hint_Ψ.const_mul M⁻¹)
      (hΦ.nComplement.continuous.measurable.comp
        (measurable_const.mul hw_meas)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hΦ.nComplement.nonneg _)]; exact hv_le x)
  have hv_mem : v ∈ orliczDualUnitSet Φ μ := by
    refine ⟨hw_meas.aestronglyMeasurable.const_mul M⁻¹, hv_int, ?_⟩
    refine (integral_mono hv_int (hint_Ψ.const_mul M⁻¹) hv_le).trans ?_
    rw [integral_const_mul, inv_mul_le_iff₀ hM_pos, mul_one]; exact le_max_right 1 IΨ
  have hpair_eq : ∫ x, ‖f₀ x‖ * |v x| ∂μ = (r / M) * (IΦ + IΨ) := by
    have hfn : (fun x ↦ ‖f₀ x‖ * |v x|) = fun x ↦ (r / M) * ((‖f₀ x‖ / r) * w x) := by
      ext x; rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hM_pos.le) (hw_nn x))]
      field_simp [hr.ne', hM_pos.ne']
    rw [hfn, integral_const_mul, hI_eq]
  have hfrac : 1 ≤ (IΦ + IΨ) / M := (one_le_div hM_pos).2 (max_le (by linarith) (by linarith))
  calc r = r * 1 := (mul_one r).symm
    _ ≤ r * ((IΦ + IΨ) / M) := mul_le_mul_of_nonneg_left hfrac hr.le
    _ = (r / M) * (IΦ + IΨ) := by ring
    _ = ∫ x, ‖f₀ x‖ * |v x| ∂μ := hpair_eq.symm
    _ ≤ orliczNorm Φ f₀ μ := integral_norm_abs_mul_le_orliczNorm hΦ hf₀_mem hv_mem

/-- **Lower equivalence bound (unconditional)**: `luxemburgNorm Φ f μ ≤ orliczNorm Φ f μ` for every
$N$-function `Φ` and `f ∈ MemOrlicz (toYoungFunction Φ) · μ` (no `σ`-finiteness or `Δ₂` needed). -/
theorem luxemburgNorm_le_orliczNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    luxemburgNorm Φ f μ ≤ orliczNorm Φ f μ := by
  rcases eq_or_lt_of_le (luxemburgNorm_nonneg Φ f μ) with hr0 | hr_pos
  · exact hr0 ▸ orliczNorm_nonneg Φ f μ
  by_contra hlt; push Not at hlt
  have hr0 : 0 < (orliczNorm Φ f μ + luxemburgNorm Φ f μ) / 2 := by
    linarith [orliczNorm_nonneg Φ f μ]
  have hr_lt : (orliczNorm Φ f μ + luxemburgNorm Φ f μ) / 2 < luxemburgNorm Φ f μ := by linarith
  linarith [exists_orlicz_gt_of_lt_luxemburg hΦ hf hr0 hr_lt]

/-- **Nullity characterization for `MeasureTheory.orliczNorm`** on `MemOrlicz` over a normed
group `F`. -/
theorem orliczNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {f : α → F} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    orliczNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [← luxemburgNorm_eq_zero_iff_ae_eq_zero hΦ hf]
  refine ⟨fun h ↦ le_antisymm ?_ (luxemburgNorm_nonneg Φ f μ), fun h ↦ le_antisymm ?_
    (orliczNorm_nonneg Φ f μ)⟩
  · linarith [luxemburgNorm_le_orliczNorm hΦ hf]
  · linarith [orliczNorm_le_two_mul_luxemburgNorm hΦ hf]

/-- **Sharp Orlicz–Hölder inequality (Orlicz–Luxemburg pairing)**:
`∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ orliczNorm Φ f μ * luxemburgNorm (nComplement Φ) g μ`. -/
theorem integral_norm_mul_le_orliczNorm_mul_luxemburgNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hg : MemOrlicz (toYoungFunction (nComplement Φ)) g μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ orliczNorm Φ f μ * luxemburgNorm (nComplement Φ) g μ := by
  rcases eq_or_lt_of_le (luxemburgNorm_nonneg (nComplement Φ) g μ) with hg0 | hg_pos
  · have hae0 : (fun x ↦ ‖f x‖ * ‖g x‖) =ᵐ[μ] fun _ ↦ 0 :=
      (norm_ae_eq_zero_of_luxemburgNorm_eq_zero hΦ.nComplement hg hg0.symm).mono
        fun x hx ↦ by dsimp only; rw [hx, mul_zero]
    rw [integral_congr_ae hae0, integral_zero, ← hg0, mul_zero]
  set R := luxemburgNorm (nComplement Φ) g μ
  let v : α → ℝ := fun x ↦ ‖g x‖ / R
  obtain ⟨hint_g, hint_c⟩ := integrable_comp_div_luxemburg hΦ.nComplement hg hg_pos
  have hv_mem : v ∈ orliczDualUnitSet Φ μ :=
    ⟨(continuous_id.div_const R).comp_aestronglyMeasurable hg.aestronglyMeasurable.norm,
      hint_g, hint_c⟩
  have hfn : (fun x ↦ ‖f x‖ * ‖g x‖) = fun x ↦ R * (‖f x‖ * |v x|) := by
    ext x; rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hg_pos.le)]; field_simp [hg_pos.ne']
  rw [hfn, integral_const_mul, mul_comm R]
  exact mul_le_mul_of_nonneg_right (integral_norm_abs_mul_le_orliczNorm hΦ hf hv_mem) hg_pos.le

/-- **Orlicz–Hölder inequality (Krasnosel'skii–Rutickii Thm. 9.3, norm form)**:
`∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ orliczNorm Φ f μ * orliczNorm (nComplement Φ) g μ`. -/
theorem integral_norm_mul_le_orliczNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hg : MemOrlicz (toYoungFunction (nComplement Φ)) g μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ orliczNorm Φ f μ * orliczNorm (nComplement Φ) g μ :=
  (integral_norm_mul_le_orliczNorm_mul_luxemburgNorm hΦ hf hg).trans
    (mul_le_mul_of_nonneg_left (luxemburgNorm_le_orliczNorm hΦ.nComplement hg)
      (orliczNorm_nonneg Φ f μ))

/-- **Orlicz–Hölder inequality (scalar integral form)**:
`|∫ x, f x * g x ∂μ| ≤ orliczNorm Φ f μ * orliczNorm (nComplement Φ) g μ`. -/
theorem abs_integral_mul_le_orliczNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f g : α → ℝ}
    {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hg : MemOrlicz (toYoungFunction (nComplement Φ)) g μ) :
    |∫ x, f x * g x ∂μ| ≤ orliczNorm Φ f μ * orliczNorm (nComplement Φ) g μ :=
  ((norm_integral_le_integral_norm (fun x ↦ f x * g x)).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul]))).trans
    (integral_norm_mul_le_orliczNorm hΦ hf hg)

end EquivalenceAndHolder

section Witnesses

private lemma integrable_indicator_Ioo_const (a b c : ℝ) :
    Integrable ((Set.Ioo a b).indicator fun _ ↦ c) (volume : Measure ℝ) :=
  (integrableOn_const (hs := Real.volume_Ioo.symm ▸ ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioo

private lemma integral_indicator_Ioo_const {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    ∫ x, (Set.Ioo (0 : ℝ) b).indicator (fun _ ↦ c) x ∂(volume : Measure ℝ) = b * c := by
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hb]

/-- Exact Legendre–Fenchel self-duality of `t ↦ |t| ^ 2 / 2`:
`nComplement (fun t ↦ |t| ^ (2 : ℝ) / 2) s = |s| ^ (2 : ℝ) / 2`. -/
theorem nComplement_rpow_two_div (s : ℝ) :
    MeasureTheory.nComplement (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2) s = |s| ^ (2 : ℝ) / 2 := by
  have hΦ := isNFunction_rpow_div one_lt_two
  have hrpow : ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 := fun x ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  refine le_antisymm ?_ ?_
  · rw [nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp⟩ fun _ ⟨t, _, h⟩ ↦ ?_
    subst h; rw [hrpow t, hrpow s]; linarith [sq_nonneg (t - |s|), sq_abs s]
  · have h := hΦ.sub_le_nComplement (abs_nonneg s) s
    rw [hrpow (|s|), sq_abs] at h; rw [hrpow s]
    linarith [show |s| * |s| = s ^ 2 by rw [← sq, sq_abs]]

/-- **Positive witness on `(ℝ, volume)`**: for `Φ(t) = |t| ^ 2 / 2` and `f = 1_{(0, 2)}`,
`MemOrlicz (toYoungFunction Φ) f volume`, `f ∈ orliczDualUnitSet Φ volume`,
`luxemburgNorm Φ f volume = 1`, and `orliczNorm Φ f volume = 2 = 2 * luxemburgNorm Φ f volume`,
witnessing strict positivity and exact sharpness of the factor `2` equivalence bound. -/
theorem orliczNorm_rpow_two_div_indicator_Ioo_two :
    let Φ : ℝ → ℝ := fun t ↦ |t| ^ (2 : ℝ) / 2
    let f : ℝ → ℝ := (Set.Ioo (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
    MemOrlicz (toYoungFunction Φ) f volume ∧ f ∈ orliczDualUnitSet Φ volume ∧
      luxemburgNorm Φ f volume = 1 ∧ orliczNorm Φ f volume = 2 := by
  let Φ : ℝ → ℝ := fun t ↦ |t| ^ (2 : ℝ) / 2
  let f : ℝ → ℝ := (Set.Ioo (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
  have hΦ : IsNFunction Φ := isNFunction_rpow_div one_lt_two
  have hf_meas : AEStronglyMeasurable f volume :=
    (stronglyMeasurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  have hΦ_eq : (fun x ↦ Φ (f x)) = (Set.Ioo (0 : ℝ) 2).indicator fun _ ↦ (1 / 2 : ℝ) := by
    ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 2 <;> simp [f, Φ, hx]
  have hint_Φ : Integrable (fun x ↦ Φ (f x)) volume :=
    hΦ_eq ▸ integrable_indicator_Ioo_const 0 2 (1 / 2)
  have hint_Φ_val : ∫ x, Φ (f x) ∂volume = 1 := by
    rw [hΦ_eq, integral_indicator_Ioo_const zero_le_two]; norm_num
  have hlux_le : eLuxemburgNorm (toYoungFunction Φ) f volume ≤ 1 := by
    rw [eLuxemburgNorm_le_one_iff hΦ.isYoungFunction hf_meas, orliczModular_def]
    have hcongr : (fun x ↦ toYoungFunction Φ ‖f x‖₊) = fun x ↦ ENNReal.ofReal (Φ (f x)) := by
      ext x; rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs, hΦ.abs]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_Φ
      (Eventually.of_forall fun _ ↦ hΦ.nonneg _), hint_Φ_val, ENNReal.ofReal_one]
  have hf_mem : MemOrlicz (toYoungFunction Φ) f volume :=
    memOrlicz_iff.2 ⟨hf_meas, hlux_le.trans_lt ENNReal.one_lt_top⟩
  have hf_dual : f ∈ orliczDualUnitSet Φ volume := by
    rw [mem_orliczDualUnitSet_iff]; dsimp only [Φ]; simp_rw [nComplement_rpow_two_div]
    exact ⟨hf_meas, hint_Φ, hint_Φ_val.le⟩
  have hprod_eq : (fun x ↦ ‖f x‖ * |f x|) = (Set.Ioo (0 : ℝ) 2).indicator fun _ ↦ (1 : ℝ) := by
    ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 2 <;> simp [f, hx]
  have hprod_val : ∫ x, ‖f x‖ * |f x| ∂volume = 2 := by
    rw [hprod_eq, integral_indicator_Ioo_const zero_le_two]; norm_num
  have htwo_le : 2 ≤ orliczNorm Φ f volume :=
    hprod_val ▸ integral_norm_abs_mul_le_orliczNorm hΦ hf_mem hf_dual
  have hlux_real_le : luxemburgNorm Φ f volume ≤ 1 := by
    rw [luxemburgNorm_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hlux_le).trans_eq ENNReal.toReal_one
  have horl_le : orliczNorm Φ f volume ≤ 2 :=
    (orliczNorm_le_two_mul_luxemburgNorm hΦ hf_mem).trans (by linarith)
  have hlux_ge : 1 ≤ luxemburgNorm Φ f volume := by
    linarith [orliczNorm_le_two_mul_luxemburgNorm hΦ hf_mem]
  exact ⟨hf_mem, hf_dual, le_antisymm hlux_real_le hlux_ge, le_antisymm horl_le htwo_le⟩

/-- **Negative dual-set witness on `(ℝ, volume)`**: for every $N$-function `Φ`, the constant
function `1 : ℝ → ℝ` does not belong to `orliczDualUnitSet Φ volume`. -/
theorem not_mem_orliczDualUnitSet_const_one_volume {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    (fun _ : ℝ ↦ (1 : ℝ)) ∉ orliczDualUnitSet Φ (volume : Measure ℝ) := fun hv ↦ by
  have hint := hv.2.1; rw [integrable_const_iff] at hint
  exact hint.elim (fun h0 ↦ (hΦ.nComplement.pos_of_ne_zero one_ne_zero).ne' h0)
    fun hfin ↦ absurd hfin.measure_univ_lt_top (by simp)

/-- **Negative boundedness witness on `(ℝ, volume)`**: for `Φ(t) = |t| ^ 2 / 2` and the constant
function `1 ∉ L^Φ(volume)`, the defining set for `orliczNorm Φ (fun _ ↦ 1) volume` is not bounded
above, witnessing the necessity of `MemOrlicz` in `orliczNorm_bddAbove`. -/
theorem not_bddAbove_orliczNorm_const_one_volume :
    ¬ BddAbove {r : ℝ | ∃ v ∈ orliczDualUnitSet (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2)
      (volume : Measure ℝ), Integrable (fun x ↦ ‖(1 : ℝ)‖ * |v x|) (volume : Measure ℝ) ∧
        r = ∫ x, ‖(1 : ℝ)‖ * |v x| ∂(volume : Measure ℝ)} := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max M 1)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hn)
  set len : ℝ := 2 * (n : ℝ) ^ 2; have hlen_pos : 0 < len := by positivity
  let v : ℝ → ℝ := (Set.Ioo (0 : ℝ) len).indicator fun _ ↦ (1 / (n : ℝ))
  have hv_meas : AEStronglyMeasurable v volume :=
    (stronglyMeasurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  have hcomp_eq : (fun x ↦ MeasureTheory.nComplement (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2) (v x)) =
      (Set.Ioo (0 : ℝ) len).indicator fun _ ↦ (1 / len : ℝ) := by
    ext x; rw [nComplement_rpow_two_div]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) len
    · simp only [v, indicator_of_mem hx, one_div]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      dsimp only [len]; field_simp [hn_pos.ne']; ring
    · simp [v, hx]
  have hint_comp_val :
      ∫ x, MeasureTheory.nComplement (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2) (v x) ∂volume ≤ 1 := by
    rw [hcomp_eq, integral_indicator_Ioo_const hlen_pos.le, mul_one_div, div_self hlen_pos.ne']
  have hprod_eq : (fun x ↦ ‖(1 : ℝ)‖ * |v x|) =
      (Set.Ioo (0 : ℝ) len).indicator fun _ ↦ (1 / (n : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) len <;> simp [v, hx, abs_of_pos hn_pos]
  have hprod_val : ∫ x, ‖(1 : ℝ)‖ * |v x| ∂volume = 2 * (n : ℝ) := by
    rw [hprod_eq, integral_indicator_Ioo_const hlen_pos.le]
    dsimp only [len]; field_simp [hn_pos.ne']
  have hleM := hM ⟨v, ⟨hv_meas, hcomp_eq ▸ integrable_indicator_Ioo_const 0 len (1 / len),
    hint_comp_val⟩, hprod_eq ▸ integrable_indicator_Ioo_const 0 len (1 / (n : ℝ)), hprod_val.symm⟩
  linarith [le_max_left M 1]

end Witnesses
end MeasureTheory
