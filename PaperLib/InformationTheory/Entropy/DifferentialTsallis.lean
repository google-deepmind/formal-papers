module

public import PaperLib.InformationTheory.Renyi.EntropyPower
public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.InformationTheory.Entropy.Tsallis
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic

import PaperLib.InformationTheory.Renyi.Scaling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Exponential.PDF
import TauCeti.Probability.Distributions.Exponential.Hazard

/-!
# Continuous Differential Tsallis Entropy and Countable Discrete Tsallis Entropy

Extended Euclidean differential Tsallis entropy $T_\alpha \in [-\infty, +\infty]$ across
$\alpha \in [0, \infty]$ on finite-dimensional real inner product spaces `E` (`diffTsallisEntropy`,
`diffTsallisEntropyMeasure`), scalar rescaling on `E` and $\mathbb{R}$, discrete `pmfTsallisEntropy`
bridging to `tsallisEntropy`, $L^\alpha$ / power-sum bridges, and exponential/geometric laws.

## Main declarations

- Continuous & measure: `diffTsallisEntropy` (`_def`, `_zero`, `_one`, `_top`, `_of_ne`,
  `_max_zero`, `_congr_ae`, `_congr_ae_posPart`, `_ofReal_eq`, `_scale`),
  `diffTsallisEntropyMeasure` (`_def`, `_of_not_ac`, `_of_ac`, `_one`, `_withDensity_ofReal`,
  `_map_smul`, `_one_map_smul`, `_map_mul_real`, `_one_map_mul_real`),
  `diffRenyiEntropyMeasure_map_mul_real`.
- Discrete & bridges: `pmfTsallisEntropy` (`_def`, `_zero`, `_one`, `_top`, `_of_ne`, `_eq_ofReal`,
  `_map_equiv`, `_eq_tsallisEntropy`, `_ofReal_eq_tsallisEntropy`),
  `extendedDiffRenyiEntropy_ofReal_*`, `diffTsallisEntropy_ofReal_*`,
  `diffRenyiEntropyMeasure_ofReal_*`, `diffTsallisEntropyMeasure_ofReal_*`,
  `pmfRenyiEntropy_ofReal_*`, `pmfTsallisEntropy_ofReal_*`.
- Exponential & geometric: `lintegral_exponentialPDF_rpow`, `evariance_expMeasure`,
  `diffRenyiEntropyMeasure_expMeasure`, `diffRenyiEntropyMeasure_one_expMeasure`,
  `diffTsallisEntropyMeasure_expMeasure`, `diffTsallisEntropyMeasure_one_expMeasure`,
  `geomPMF` (`_def`, `_apply`), `tsum_geomPMF_rpow`, `pmfRenyiEntropy_geomPMF`,
  `pmfTsallisEntropy_geomPMF`, `pmfShannonEntropy_geomPMF`, `evariance_geomPMF`.

## References

* Jiange Li, *Symmetrization resistance for exponential and geometric distributions*,
  arXiv:2607.17576 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace InformationTheory

/-! ### Private `EReal` and `ENNReal` helpers -/

section Helpers

private lemma ereal_coe_mul_mono {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction x <;> induction y <;>
      simp_all [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, ← EReal.coe_mul]

private lemma ereal_coe_mul_anti {c : ℝ} (hc : c ≤ 0) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * y ≤ (c : EReal) * x := by
  rw [← EReal.neg_le_neg_iff, ← EReal.neg_mul, ← EReal.neg_mul, ← EReal.coe_neg]
  exact ereal_coe_mul_mono (neg_nonneg.mpr hc) h

private lemma ereal_coe_mul_inj {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun z : EReal ↦ (c : EReal) * z) := fun x y hxy ↦ by
  have hinv : ∀ z : EReal, ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z := fun z ↦ by
    rcases lt_or_gt_of_ne hc with h | h <;> induction z <;> simp_all [EReal.coe_mul_bot_of_neg,
      EReal.coe_mul_top_of_neg, EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, ← EReal.coe_mul]
  simpa only [hinv] using congrArg (fun w : EReal ↦ ((c⁻¹ : ℝ) : EReal) * w) hxy

private lemma ennreal_coe_sub_one_mono {x y : ℝ≥0∞} (h : x ≤ y) :
    (x : EReal) - 1 ≤ (y : EReal) - 1 :=
  EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) le_rfl

private lemma ennreal_coe_sub_one_inj : Function.Injective (fun x : ℝ≥0∞ ↦ (x : EReal) - 1) :=
  fun x y hxy ↦ by
  dsimp only at hxy; rcases eq_or_ne x ⊤ with rfl | hx <;> rcases eq_or_ne y ⊤ with rfl | hy
  · rfl
  · rw [EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_one, ← EReal.coe_sub]
      at hxy; exact absurd hxy.symm (EReal.coe_ne_top _)
  · rw [EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hx, ← EReal.coe_one, ← EReal.coe_sub]
      at hxy; exact absurd hxy (EReal.coe_ne_top _)
  · rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_one,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hxy
    rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy, sub_left_inj.mp hxy]

private lemma ennreal_log_inj : Function.Injective ENNReal.log :=
  fun _ _ h ↦ by simpa using congrArg EReal.exp h

private lemma ereal_sub_one_nonneg_of_one_le {x : ℝ≥0∞} (hx : 1 ≤ x) : 0 ≤ (x : EReal) - 1 := by
  rcases eq_or_ne x ⊤ with rfl | htop
  · exact le_top
  · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_nonneg]
    exact sub_nonneg.mpr (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hx)

private lemma ereal_sub_one_nonpos_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) : (x : EReal) - 1 ≤ 0 := by
  have htop : x ≠ ⊤ := (hx.trans_lt ENNReal.one_lt_top).ne; rw [← EReal.coe_ennreal_toReal htop,
    ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_nonpos]
  exact sub_nonpos.mpr (by simpa using (ENNReal.toReal_le_toReal htop ENNReal.one_ne_top).mpr hx)

private lemma ereal_scale_sub_one {I : ℝ≥0∞} {k a : ℝ} (hk : 0 < k) (ha : a ≠ 1) :
    (((1 - a)⁻¹ : ℝ) : EReal) * (((ENNReal.ofReal k * I : ℝ≥0∞) : EReal) - 1) = (k : EReal) *
      ((((1 - a)⁻¹ : ℝ) : EReal) * ((I : EReal) - 1)) + (((k - 1) / (1 - a) : ℝ) : EReal) := by
  have ha1 : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm; rcases eq_or_ne I ⊤ with rfl | hI
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne', EReal.coe_ennreal_top, show (⊤ : EReal) -
      1 = ⊤ from rfl]; rcases lt_or_gt_of_ne ha1 with h | h <;> simp [EReal.coe_mul_top_of_neg,
      EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, hk, h]
  · rw [← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_mul hk.le, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hk.le ENNReal.toReal_nonneg), EReal.coe_ennreal_ofReal, max_eq_left
      ENNReal.toReal_nonneg, ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    field_simp [ha1]; ring

end Helpers

/-! ### 1. Continuous Differential Tsallis Entropy -/

section ContinuousDiffTsallis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Extended Euclidean differential Tsallis entropy $T_\alpha(f) \in [-\infty, +\infty]$ (`EReal`)
of order $\alpha \in [0, \infty]$ for $f : E \to \mathbb{R}$. -/
def diffTsallisEntropy (α : ℝ≥0∞) (f : E → ℝ) : EReal :=
  if α = 0 then ((volume {x : E | 0 < f x} : ℝ≥0∞) : EReal) - 1
  else if α = 1 then extendedDiffRenyiEntropy 1 f
  else if α = ⊤ then if essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume ≤ 1 then 0 else ⊥
  else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
    (((∫⁻ x : E, ENNReal.ofReal (f x) ^ α.toReal : ℝ≥0∞) : EReal) - 1)

/-- Definitional unfolding of `diffTsallisEntropy`. -/
theorem diffTsallisEntropy_def (α : ℝ≥0∞) (f : E → ℝ) : diffTsallisEntropy α f =
    if α = 0 then ((volume {x : E | 0 < f x} : ℝ≥0∞) : EReal) - 1
    else if α = 1 then extendedDiffRenyiEntropy 1 f
    else if α = ⊤ then if essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume ≤ 1 then 0 else ⊥
    else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
      (((∫⁻ x : E, ENNReal.ofReal (f x) ^ α.toReal : ℝ≥0∞) : EReal) - 1) := rfl

/-- At $\alpha = 0$, `diffTsallisEntropy 0 f` equals $\mathrm{vol}(\{x \mid 0 < f(x)\}) - 1$. -/
@[simp] theorem diffTsallisEntropy_zero (f : E → ℝ) : diffTsallisEntropy 0 f =
    ((volume {x : E | 0 < f x} : ℝ≥0∞) : EReal) - 1 := by simp [diffTsallisEntropy]

/-- At order $\alpha = 1$, `diffTsallisEntropy 1 f` agrees with `extendedDiffRenyiEntropy 1 f`. -/
@[simp] theorem diffTsallisEntropy_one (f : E → ℝ) :
    diffTsallisEntropy 1 f = extendedDiffRenyiEntropy 1 f := by simp [diffTsallisEntropy]

/-- At order $\alpha = \infty$, `diffTsallisEntropy ⊤ f` is `0` when
$\|\max(f, 0)\|_{L^\infty(\mathrm{vol})} \le 1$ and `⊥` otherwise. -/
@[simp] theorem diffTsallisEntropy_top (f : E → ℝ) : diffTsallisEntropy ⊤ f =
    if essSup (fun x : E ↦ ENNReal.ofReal (f x)) volume ≤ 1 then 0 else ⊥ := by
  simp [diffTsallisEntropy]

/-- Evaluation of `diffTsallisEntropy` for finite orders $\alpha \notin \{0, 1, \infty\}$. -/
theorem diffTsallisEntropy_of_ne {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ⊤)
    (f : E → ℝ) : diffTsallisEntropy α f = (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
      (((∫⁻ x : E, ENNReal.ofReal (f x) ^ α.toReal : ℝ≥0∞) : EReal) - 1) := by
  simp [diffTsallisEntropy, h0, h1, htop]

/-- `diffTsallisEntropy` depends on $f$ only through its positive part $\max(f, 0)$. -/
@[simp] theorem diffTsallisEntropy_max_zero (α : ℝ≥0∞) (f : E → ℝ) :
    diffTsallisEntropy α (fun x ↦ max (f x) 0) = diffTsallisEntropy α f := by
  have hpos : {x : E | 0 < max (f x) 0} = {x : E | 0 < f x} := by ext x; simp [lt_max_iff]
  have hof : ∀ x : E, ENNReal.ofReal (max (f x) 0) = ENNReal.ofReal (f x) :=
    fun x ↦ by simp [ENNReal.ofReal_max]
  simp only [diffTsallisEntropy_def, hpos, hof, extendedDiffRenyiEntropy_max_zero]

/-- Almost-everywhere equal functions have identical `diffTsallisEntropy` across all
$\alpha \in [0, \infty]$. -/
theorem diffTsallisEntropy_congr_ae (α : ℝ≥0∞) {f g : E → ℝ} (hfg : f =ᵐ[volume] g) :
    diffTsallisEntropy α f = diffTsallisEntropy α g := by
  have hof : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (g x) :=
    hfg.mono fun x hx ↦ congrArg ENNReal.ofReal hx
  rcases eq_or_ne α 0 with rfl | h0
  · simp only [diffTsallisEntropy_zero]; exact congrArg (fun m : ℝ≥0∞ ↦ (m : EReal) - 1)
      (measure_congr (hfg.mono fun x hx ↦ by change (0 < f x) ↔ (0 < g x); rw [hx]))
  rcases eq_or_ne α 1 with rfl | h1
  · simp [extendedDiffRenyiEntropy_congr_ae 1 hfg]
  rcases eq_or_ne α ⊤ with rfl | htop
  · simp [essSup_congr_ae hof]
  · simp only [diffTsallisEntropy_of_ne h0 h1 htop]
    congr 3; exact lintegral_congr_ae (hof.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])

/-- Functions whose positive parts $\max(f, 0)$ and $\max(g, 0)$ agree `volume`-almost everywhere
have identical `diffTsallisEntropy` across all $\alpha \in [0, \infty]$. -/
theorem diffTsallisEntropy_congr_ae_posPart (α : ℝ≥0∞) {f g : E → ℝ}
    (hfg : (fun x ↦ max (f x) 0) =ᵐ[volume] fun x ↦ max (g x) 0) :
    diffTsallisEntropy α f = diffTsallisEntropy α g := by
  rw [← diffTsallisEntropy_max_zero α f, ← diffTsallisEntropy_max_zero α g]
  exact diffTsallisEntropy_congr_ae α hfg

/-- For $a > 0$, $a \ne 1$, $f \ge 0$, and $f^a$ Lebesgue-integrable,
`diffTsallisEntropy (ENNReal.ofReal a) f` evaluates to
$((1 - a)^{-1} (\int f^a - 1) : \mathbb{R})$. -/
theorem diffTsallisEntropy_ofReal_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {f : E → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hint : Integrable (fun x ↦ (f x) ^ a) volume) :
    diffTsallisEntropy (ENNReal.ofReal a) f =
      (((1 - a)⁻¹ * ((∫ x : E, (f x) ^ a) - 1) : ℝ) : EReal) := by
  have h1 : ENNReal.ofReal a ≠ 1 := fun h ↦ ha1 (by simpa [ha.le] using congrArg ENNReal.toReal h)
  have hnn : ∀ x : E, 0 ≤ (f x) ^ a := fun x ↦ Real.rpow_nonneg (hf0 x) a
  rw [diffTsallisEntropy_of_ne (ENNReal.ofReal_pos.mpr ha).ne' h1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha.le, show (∫⁻ x : E, ENNReal.ofReal (f x) ^ a) = ENNReal.ofReal
      (∫ x : E, (f x) ^ a) by rw [show (fun x : E ↦ ENNReal.ofReal (f x) ^ a) = fun x ↦
      ENNReal.ofReal ((f x) ^ a) from funext fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hf0 x)
      ha.le, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)],
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hnn), ← EReal.coe_one, ← EReal.coe_sub,
    ← EReal.coe_mul]

private lemma map_smul_inv_volume {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun y : E ↦ c⁻¹ • y) (volume : Measure E) =
      ENNReal.ofReal (|c| ^ Module.finrank ℝ E) • (volume : Measure E) := by
  ext s hs; rw [Measure.map_apply (measurable_const_smul c⁻¹) hs, show (fun y : E ↦ c⁻¹ • y) ⁻¹' s
    = c • s from Set.ext fun y ↦ by simp [mem_smul_set_iff_inv_smul_mem₀ hc],
    Measure.addHaar_smul volume c s, abs_pow, smul_apply, smul_eq_mul]

private lemma lintegral_comp_smul_ne_zero_local {c : ℝ} (hc : c ≠ 0) (H : E → ℝ≥0∞) :
    (∫⁻ x : E, H (c • x)) = ENNReal.ofReal (|c|⁻¹ ^ Module.finrank ℝ E) * ∫⁻ y : E, H y := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc).toMeasurableEquiv
  change (∫⁻ x : E, H (e x)) = _; rw [← lintegral_map_equiv H e, show Measure.map (e : E → E)
    (volume : Measure E) = ENNReal.ofReal (|c|⁻¹ ^ Module.finrank ℝ E) • (volume : Measure E)
    by simpa [e, inv_inv, abs_inv] using map_smul_inv_volume (E := E) (inv_ne_zero hc),
    lintegral_smul_measure, smul_eq_mul]

/-- Density-level scalar rescaling law for `diffTsallisEntropy` under
$x \mapsto |c|^{-d} f(c^{-1} x)$ ($c \ne 0$) for orders $\alpha \notin \{0, 1, \infty\}$. -/
theorem diffTsallisEntropy_scale {c : ℝ} (hc : c ≠ 0) {α : ℝ≥0∞}
    (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ⊤) (f : E → ℝ) :
    diffTsallisEntropy α (fun x ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • x)) =
      (((|c| ^ ((Module.finrank ℝ E : ℝ) * (1 - α.toReal)) : ℝ)) : EReal) *
          diffTsallisEntropy α f +
        ((((|c| ^ ((Module.finrank ℝ E : ℝ) * (1 - α.toReal)) - 1) /
          (1 - α.toReal) : ℝ)) : EReal) := by
  set d := Module.finrank ℝ E; have ha_pos : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hc_abs : 0 < |c| := abs_pos.mpr hc; have hcd_nn : 0 ≤ (|c| ^ d)⁻¹ := inv_nonneg.mpr
    (pow_nonneg hc_abs.le d)
  rw [diffTsallisEntropy_of_ne h0 h1 htop, diffTsallisEntropy_of_ne h0 h1 htop, show (∫⁻ x : E,
      ENNReal.ofReal ((|c| ^ d)⁻¹ * f (c⁻¹ • x)) ^ α.toReal) = ENNReal.ofReal (|c| ^ ((d : ℝ) *
      (1 - α.toReal))) * ∫⁻ y : E, ENNReal.ofReal (f y) ^ α.toReal by
    rw [show (fun x : E ↦ ENNReal.ofReal ((|c| ^ d)⁻¹ * f (c⁻¹ • x)) ^ α.toReal) = fun x ↦
          ENNReal.ofReal ((|c| ^ d)⁻¹ ^ α.toReal) * (ENNReal.ofReal (f (c⁻¹ • x)) ^ α.toReal)
        from funext fun x ↦ by rw [ENNReal.ofReal_mul hcd_nn,
          ENNReal.mul_rpow_of_nonneg _ _ ha_pos.le, ENNReal.ofReal_rpow_of_nonneg hcd_nn
          ha_pos.le], lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_smul_ne_zero_local (inv_ne_zero hc) (fun y ↦ ENNReal.ofReal (f y) ^
        α.toReal), ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hcd_nn _)]
    congr 2; rw [abs_inv, inv_inv, ← Real.rpow_natCast |c| d, Real.inv_rpow
      (Real.rpow_nonneg hc_abs.le _), ← Real.rpow_neg (Real.rpow_nonneg hc_abs.le _),
      ← Real.rpow_mul hc_abs.le, ← Real.rpow_add hc_abs]; congr 1; ring]
  exact ereal_scale_sub_one (Real.rpow_pos_of_pos hc_abs _)
    (fun heq ↦ h1 ((ENNReal.ofReal_toReal htop).symm.trans (by simp [heq])))

end ContinuousDiffTsallis

/-! ### 2. Measure-Level Differential Tsallis Entropy and Scaling Laws -/

section MeasureDiffTsallis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Measure-level extended differential Tsallis entropy $T_\alpha(\mu) \in [-\infty, +\infty]$
(`EReal`) of a Borel measure $\mu$ on `E`. -/
def diffTsallisEntropyMeasure (α : ℝ≥0∞) (μ : Measure E) : EReal :=
  @ite EReal (μ ≪ volume) (Classical.propDecidable _)
    (diffTsallisEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal)) ⊥

/-- Definitional unfolding of `diffTsallisEntropyMeasure`. -/
theorem diffTsallisEntropyMeasure_def (α : ℝ≥0∞) (μ : Measure E) :
    diffTsallisEntropyMeasure α μ = @ite EReal (μ ≪ volume) (Classical.propDecidable _)
      (diffTsallisEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal)) ⊥ := rfl

/-- When $\neg\,\mu \ll \mathrm{vol}$, `diffTsallisEntropyMeasure α μ` equals `⊥`. -/
theorem diffTsallisEntropyMeasure_of_not_ac (α : ℝ≥0∞) {μ : Measure E} (h : ¬ μ ≪ volume) :
    diffTsallisEntropyMeasure α μ = ⊥ := by rw [diffTsallisEntropyMeasure_def, ite_eq_right h]

/-- When $\mu \ll \mathrm{vol}$, `diffTsallisEntropyMeasure α μ` equals
`diffTsallisEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal)`. -/
theorem diffTsallisEntropyMeasure_of_ac (α : ℝ≥0∞) {μ : Measure E} (h : μ ≪ volume) :
    diffTsallisEntropyMeasure α μ = diffTsallisEntropy α (fun x ↦ (μ.rnDeriv volume x).toReal) :=
  by rw [diffTsallisEntropyMeasure_def, ite_eq_left h]

/-- At order $\alpha = 1$, measure-level Tsallis entropy agrees with measure-level Rényi
(Boltzmann–Shannon) entropy for every Borel measure $\mu$. -/
@[simp] theorem diffTsallisEntropyMeasure_one (μ : Measure E) :
    diffTsallisEntropyMeasure 1 μ = diffRenyiEntropyMeasure 1 μ := by
  by_cases hac : μ ≪ volume
  · rw [diffTsallisEntropyMeasure_of_ac 1 hac, diffRenyiEntropyMeasure_of_ac 1 hac,
      diffTsallisEntropy_one, extendedDiffRenyiEntropy_one]; simp only [one_ne_zero, ↓reduceIte]
    congr 1; let g : E → ℝ≥0 := fun x ↦ (μ.rnDeriv volume x).toReal.toNNReal
    rw [show (volume.withDensity fun x : E ↦ ENNReal.ofReal (μ.rnDeriv volume x).toReal) =
        volume.withDensity fun x : E ↦ (g x : ℝ≥0∞) from rfl, TauCeti.boltzmannEntropy_withDensity
        (Measure.measurable_rnDeriv μ volume).ennreal_toReal.real_toNNReal.aemeasurable, show
        (fun x : E ↦ ((g x : ℝ≥0) : ℝ) * Real.log ((g x : ℝ≥0) : ℝ)) = fun x : E ↦ (μ.rnDeriv
        volume x).toReal * Real.log (μ.rnDeriv volume x).toReal from funext fun x ↦
        by rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg],
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac]
  · rw [diffTsallisEntropyMeasure_of_not_ac 1 hac, diffRenyiEntropyMeasure_of_not_ac 1 hac]

/-- For every `volume`-a.e. measurable $f : E \to \mathbb{R}$, `diffTsallisEntropyMeasure` of
`volume.withDensity (ENNReal.ofReal ∘ f)` coincides with `diffTsallisEntropy α f`. -/
theorem diffTsallisEntropyMeasure_withDensity_ofReal (α : ℝ≥0∞) {f : E → ℝ}
    (hf : AEMeasurable f volume) : diffTsallisEntropyMeasure α (volume.withDensity fun x ↦
      ENNReal.ofReal (f x)) = diffTsallisEntropy α f := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hrn : (fun x : E ↦ (μ.rnDeriv volume x).toReal) =ᵐ[volume] fun x ↦ max (f x) 0 :=
    (Measure.rnDeriv_withDensity₀ volume hf.ennreal_ofReal).mono fun _ hx ↦ by
      dsimp only; rw [hx, ENNReal.toReal_ofReal']
  rw [diffTsallisEntropyMeasure_of_ac α (withDensity_absolutelyContinuous volume _),
    diffTsallisEntropy_congr_ae α hrn, diffTsallisEntropy_max_zero]

private lemma not_ac_map_smul {c : ℝ} (hc : c ≠ 0) {μ : Measure E} (h : ¬ μ ≪ volume) :
    ¬ Measure.map (fun x : E ↦ c • x) μ ≪ volume := fun hmap_ac ↦ by
  have hback : Measure.map (fun y : E ↦ c⁻¹ • y) (Measure.map (fun x : E ↦ c • x) μ) ≪
      Measure.map (fun y : E ↦ c⁻¹ • y) volume := (Homeomorph.smulOfNeZero c⁻¹
    (inv_ne_zero hc)).toMeasurableEquiv.measurableEmbedding.absolutelyContinuous_map hmap_ac
  rw [Measure.map_map (measurable_const_smul c⁻¹) (measurable_const_smul c), show (fun y : E ↦
      c⁻¹ • y) ∘ (fun x : E ↦ c • x) = id from funext fun x ↦ by simp [inv_smul_smul₀ hc],
    Measure.map_id, map_smul_inv_volume hc] at hback
  exact h (hback.trans Measure.smul_absolutelyContinuous)

private lemma map_smul_withDensity_ofReal_local {c : ℝ} (hc : c ≠ 0) (f : E → ℝ) :
    Measure.map (fun x : E ↦ c • x) (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity fun y : E ↦
        ENNReal.ofReal ((|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • y)) := by
  ext s hs; rw [Measure.map_apply (measurable_const_smul c) hs, withDensity_apply _ (hs.preimage
      (measurable_const_smul c)), withDensity_apply _ hs, ← lintegral_indicator (hs.preimage
      (measurable_const_smul c)), ← lintegral_indicator hs, show ((fun x : E ↦ c • x) ⁻¹'
      s).indicator (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ s.indicator (fun y ↦ ENNReal.ofReal
      (f (c⁻¹ • y))) (c • x) from funext fun x ↦ by by_cases hx : c • x ∈ s <;> simp [hx,
      inv_smul_smul₀ hc], lintegral_comp_smul_ne_zero_local hc, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ s
  · simp [hy, inv_pow, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (abs_nonneg c) _))]
  · simp [hy]

/-- Measure-pushforward rescaling law for `diffTsallisEntropyMeasure` at finite orders
$\alpha \notin \{0, 1, \infty\}$ on $\sigma$-finite Borel measures $\mu$ on `E`. -/
theorem diffTsallisEntropyMeasure_map_smul {c : ℝ} (hc : c ≠ 0) {α : ℝ≥0∞}
    (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ⊤) (μ : Measure E) [SigmaFinite μ] :
    diffTsallisEntropyMeasure α (Measure.map (fun x ↦ c • x) μ) =
      (((|c| ^ ((Module.finrank ℝ E : ℝ) * (1 - α.toReal)) : ℝ)) : EReal) *
          diffTsallisEntropyMeasure α μ +
        ((((|c| ^ ((Module.finrank ℝ E : ℝ) * (1 - α.toReal)) - 1) /
          (1 - α.toReal) : ℝ)) : EReal) := by
  by_cases hac : μ ≪ volume
  · set f : E → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
    have hfm : Measurable f := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
    have hgm : Measurable fun y : E ↦ (|c| ^ Module.finrank ℝ E)⁻¹ * f (c⁻¹ • y) :=
      (hfm.comp (measurable_const_smul c⁻¹)).const_mul _
    rw [← show volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) = μ by rw [withDensity_congr_ae
        ((Measure.rnDeriv_lt_top μ volume).mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne),
        Measure.withDensity_rnDeriv_eq μ volume hac], map_smul_withDensity_ofReal_local hc f,
      diffTsallisEntropyMeasure_withDensity_ofReal α hgm.aemeasurable,
      diffTsallisEntropyMeasure_withDensity_ofReal α hfm.aemeasurable]
    exact diffTsallisEntropy_scale hc h0 h1 htop f
  · rw [diffTsallisEntropyMeasure_of_not_ac α (not_ac_map_smul hc hac),
      diffTsallisEntropyMeasure_of_not_ac α hac, EReal.coe_mul_bot_of_pos (Real.rpow_pos_of_pos
      (abs_pos.mpr hc) _), EReal.bot_add]

/-- Measure-pushforward rescaling law for `diffTsallisEntropyMeasure` at order $\alpha = 1$. -/
theorem diffTsallisEntropyMeasure_one_map_smul {c : ℝ} (hc : c ≠ 0) (μ : Measure E)
    [IsProbabilityMeasure μ] : diffTsallisEntropyMeasure 1 (Measure.map (fun x ↦ c • x) μ) =
      diffTsallisEntropyMeasure 1 μ +
        (((Module.finrank ℝ E : ℝ) * Real.log |c| : ℝ) : EReal) :=
  by simp only [diffTsallisEntropyMeasure_one]; exact diffRenyiEntropyMeasure_map_smul hc 1 μ

/-- One-dimensional scalar rescaling law for `diffRenyiEntropyMeasure` on $\mathbb{R}$. -/
theorem diffRenyiEntropyMeasure_map_mul_real {c : ℝ} (hc : c ≠ 0) (α : ℝ≥0∞) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : diffRenyiEntropyMeasure α (Measure.map (fun x : ℝ ↦ c * x) μ) =
      diffRenyiEntropyMeasure α μ + ((Real.log |c| : ℝ) : EReal) := by
  simpa [smul_eq_mul, Module.finrank_self] using diffRenyiEntropyMeasure_map_smul (E := ℝ) hc α μ

/-- Real-line scaling for `diffTsallisEntropyMeasure` ($\alpha \notin \{0, 1, \infty\}$). -/
theorem diffTsallisEntropyMeasure_map_mul_real {c : ℝ} (hc : c ≠ 0) {α : ℝ≥0∞} (h0 : α ≠ 0)
    (h1 : α ≠ 1) (htop : α ≠ ⊤) (μ : Measure ℝ) [SigmaFinite μ] :
    diffTsallisEntropyMeasure α (Measure.map (fun x : ℝ ↦ c * x) μ) =
      (((|c| ^ (1 - α.toReal) : ℝ)) : EReal) * diffTsallisEntropyMeasure α μ +
        ((((|c| ^ (1 - α.toReal) - 1) / (1 - α.toReal) : ℝ)) : EReal) :=
  by simpa [smul_eq_mul, Module.finrank_self] using
    diffTsallisEntropyMeasure_map_smul (E := ℝ) hc h0 h1 htop μ

/-- One-dimensional rescaling law for `diffTsallisEntropyMeasure` at order $\alpha = 1$. -/
theorem diffTsallisEntropyMeasure_one_map_mul_real {c : ℝ} (hc : c ≠ 0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : diffTsallisEntropyMeasure 1 (Measure.map (fun x : ℝ ↦ c * x) μ) =
      diffTsallisEntropyMeasure 1 μ + ((Real.log |c| : ℝ) : EReal) :=
  by simp only [diffTsallisEntropyMeasure_one]; exact diffRenyiEntropyMeasure_map_mul_real hc 1 μ

end MeasureDiffTsallis

/-! ### 3. Countable Discrete Tsallis Entropy -/

section DiscreteTsallis

variable {X Y : Type*}

/-- Countable discrete Tsallis entropy $T_\alpha(p) \in [0, \infty]$ (`ℝ≥0∞`) of order
$\alpha \in [0, \infty]$ for `p : PMF X`. -/
def pmfTsallisEntropy (α : ℝ≥0∞) (p : PMF X) : ℝ≥0∞ :=
  if α = 0 then p.support.encard.toENNReal - 1
  else if α = 1 then pmfShannonEntropy p
  else if α = ⊤ then 0
  else (((1 - α.toReal)⁻¹ : ℝ) * (((∑' x, p x ^ α.toReal : ℝ≥0∞) : EReal) - 1)).toENNReal

/-- Definitional unfolding of `pmfTsallisEntropy`. -/
theorem pmfTsallisEntropy_def (α : ℝ≥0∞) (p : PMF X) : pmfTsallisEntropy α p =
    if α = 0 then p.support.encard.toENNReal - 1 else if α = 1 then pmfShannonEntropy p
    else if α = ⊤ then 0 else (((1 - α.toReal)⁻¹ : ℝ) *
      (((∑' x, p x ^ α.toReal : ℝ≥0∞) : EReal) - 1)).toENNReal := rfl

/-- At order $\alpha = 0$, `pmfTsallisEntropy 0 p` equals $|\mathrm{supp}(p)| - 1$. -/
@[simp, grind =] theorem pmfTsallisEntropy_zero (p : PMF X) :
    pmfTsallisEntropy 0 p = p.support.encard.toENNReal - 1 := by simp [pmfTsallisEntropy]

/-- At order $\alpha = 1$, `pmfTsallisEntropy 1 p` agrees with `pmfShannonEntropy p`. -/
@[simp, grind =] theorem pmfTsallisEntropy_one (p : PMF X) :
    pmfTsallisEntropy 1 p = pmfShannonEntropy p := by simp [pmfTsallisEntropy]

/-- At order $\alpha = \infty$, `pmfTsallisEntropy ⊤ p` vanishes. -/
@[simp, grind =] theorem pmfTsallisEntropy_top (p : PMF X) :
    pmfTsallisEntropy ⊤ p = 0 := by simp [pmfTsallisEntropy]

/-- For finite orders $\alpha \notin \{0, 1, \infty\}$,
$T_\alpha(p) = \bigl((1 - \alpha)^{-1} (\sum_x p(x)^\alpha - 1)\bigr)^+$. -/
@[simp, grind =] theorem pmfTsallisEntropy_of_ne {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1)
    (htop : α ≠ ⊤) (p : PMF X) : pmfTsallisEntropy α p = ((((1 - α.toReal)⁻¹ : ℝ) : EReal) *
      (((∑' x, p x ^ α.toReal : ℝ≥0∞) : EReal) - 1)).toENNReal := by
  simp [pmfTsallisEntropy, h0, h1, htop]

/-- Real-valued representation of `pmfTsallisEntropy α p` when $0 < \alpha.\mathrm{toReal}$,
$\alpha \ne 1$, $\alpha \ne \infty$, and $\sum_x p(x)^\alpha < \infty$. -/
theorem pmfTsallisEntropy_eq_ofReal {α : ℝ≥0∞} (h0 : 0 < α.toReal) (h1 : α ≠ 1) (htop : α ≠ ⊤)
    {p : PMF X} (hfin : ∑' x, p x ^ α.toReal ≠ ⊤) : pmfTsallisEntropy α p =
      ENNReal.ofReal ((1 - α.toReal)⁻¹ * ((∑' x, p x ^ α.toReal).toReal - 1)) := by
  rw [pmfTsallisEntropy_of_ne (fun h ↦ by simp [h] at h0) h1 htop, ← EReal.coe_ennreal_toReal
    hfin, ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul, EReal.real_coe_toENNReal]

private lemma map_equiv_apply_local (e : X ≃ Y) (p : PMF X) (y : Y) :
    p.map e y = p (e.symm y) := by
  classical
  exact (PMF.map_apply e p y).trans <| (tsum_eq_single (e.symm y) fun x hx ↦ by
    simp [show y ≠ e x from fun hye ↦ hx (e.injective (by simpa using hye.symm))]).trans
    (by simp)

/-- Discrete Tsallis entropy is invariant under pushforward along an equivalence
$e : X \simeq Y$. -/
theorem pmfTsallisEntropy_map_equiv (e : X ≃ Y) (α : ℝ≥0∞) (p : PMF X) :
    pmfTsallisEntropy α (p.map e) = pmfTsallisEntropy α p := by
  rcases eq_or_ne α 0 with rfl | h0; · simp [PMF.support_map, e.injective.encard_image]
  rcases eq_or_ne α 1 with rfl | h1; · simp [← pmfRenyiEntropy_one, pmfRenyiEntropy_map_equiv]
  rcases eq_or_ne α ⊤ with rfl | htop; · simp
  rw [pmfTsallisEntropy_of_ne h0 h1 htop, pmfTsallisEntropy_of_ne h0 h1 htop]
  simp_rw [map_equiv_apply_local]; rw [e.symm.tsum_eq fun x ↦ p x ^ α.toReal]

/-- On a finite type $X$, `pmfTsallisEntropy α p` for $\alpha \notin \{0, \infty\}$ coincides with
`ENNReal.ofReal (tsallisEntropy α.toReal p.toProbDist)`. -/
theorem pmfTsallisEntropy_eq_tsallisEntropy [Fintype X] {α : ℝ≥0∞} (h0 : α ≠ 0) (htop : α ≠ ⊤)
    (p : PMF X) :
    pmfTsallisEntropy α p = ENNReal.ofReal (tsallisEntropy α.toReal p.toProbDist) := by
  have hpos : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  rcases eq_or_ne α 1 with rfl | h1
  · simp [PMF.finiteShannonEntropy_toProbDist, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  · have hr1 : α.toReal ≠ 1 :=
      fun heq ↦ h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
    have hfin : ∑' x, p x ^ α.toReal ≠ ⊤ := by
      rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun x _ ↦
        ENNReal.rpow_ne_top_of_nonneg hpos.le (p.apply_ne_top x)
    rw [pmfTsallisEntropy_eq_ofReal hpos h1 htop hfin, tsallisEntropy_of_ne_one hr1,
      show (∑' x, p x ^ α.toReal).toReal = ∑ x : X, (p.toProbDist x) ^ α.toReal by
        rw [tsum_fintype, ENNReal.toReal_sum fun x _ ↦
          ENNReal.rpow_ne_top_of_nonneg hpos.le (p.apply_ne_top x)]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [PMF.toProbDist_apply, ← ENNReal.toReal_rpow]]
    congr 1; field_simp [sub_ne_zero.mpr hr1, sub_ne_zero.mpr hr1.symm]; ring

/-- On a finite type $X$, `pmfTsallisEntropy (ENNReal.ofReal q) p` for $q > 0$ coincides with
`ENNReal.ofReal (tsallisEntropy q p.toProbDist)`. -/
theorem pmfTsallisEntropy_ofReal_eq_tsallisEntropy [Fintype X] {q : ℝ} (hq : 0 < q) (p : PMF X) :
    pmfTsallisEntropy (ENNReal.ofReal q) p = ENNReal.ofReal (tsallisEntropy q p.toProbDist) := by
  simpa [ENNReal.toReal_ofReal hq.le] using
    pmfTsallisEntropy_eq_tsallisEntropy (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top p

end DiscreteTsallis

/-! ### 4. Order-Comparison and Equality-Rigidity Bridges -/

section OrderBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma ofReal_ne_zero_and_ne_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) :
    ENNReal.ofReal a ≠ 0 ∧ ENNReal.ofReal a ≠ 1 := ⟨(ENNReal.ofReal_pos.mpr ha0).ne',
  fun h ↦ ha1 (by simpa [ha0.le] using congrArg ENNReal.toReal h)⟩

private lemma ereal_one_sub_mono {a : ℝ} (ha : a < 1) {x y : EReal} (h : x ≤ y) :
    (((1 - a)⁻¹ : ℝ) : EReal) * x ≤ (((1 - a)⁻¹ : ℝ) : EReal) * y :=
  ereal_coe_mul_mono (inv_nonneg.mpr (sub_nonneg.mpr ha.le)) h

private lemma ereal_one_sub_anti {a : ℝ} (ha : 1 < a) {x y : EReal} (h : y ≤ x) :
    (((1 - a)⁻¹ : ℝ) : EReal) * x ≤ (((1 - a)⁻¹ : ℝ) : EReal) * y :=
  ereal_coe_mul_anti (inv_nonpos.mpr (sub_nonpos.mpr ha.le)) h

private lemma ereal_one_sub_inj {a : ℝ} (ha : a ≠ 1) :
    Function.Injective (fun z : EReal ↦ (((1 - a)⁻¹ : ℝ) : EReal) * z) :=
  ereal_coe_mul_inj (inv_ne_zero (sub_ne_zero.mpr ha.symm))

private lemma extendedDiffRenyiEntropy_ofReal_eq_mul_log {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (f : E → ℝ) : extendedDiffRenyiEntropy (ENNReal.ofReal a) f =
      (((1 - a)⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ x : E, ENNReal.ofReal (f x) ^ a) :=
  by obtain ⟨h0, h1⟩ := ofReal_ne_zero_and_ne_one ha0 ha1; rw [extendedDiffRenyiEntropy_of_ne
    h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha0.le]

private lemma diffTsallisEntropy_ofReal_eq_mul_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (f : E → ℝ) : diffTsallisEntropy (ENNReal.ofReal a) f = (((1 - a)⁻¹ : ℝ) : EReal) *
      (((∫⁻ x : E, ENNReal.ofReal (f x) ^ a : ℝ≥0∞) : EReal) - 1) :=
  by obtain ⟨h0, h1⟩ := ofReal_ne_zero_and_ne_one ha0 ha1; rw [diffTsallisEntropy_of_ne
    h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha0.le]

/-- Subcritical ($0 < a < 1$) $L^a$-integral monotonicity for `extendedDiffRenyiEntropy`. -/
theorem extendedDiffRenyiEntropy_ofReal_le_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f g : E → ℝ} (hle : ∫⁻ x : E, ENNReal.ofReal (f x) ^ a ≤ ∫⁻ x : E, ENNReal.ofReal (g x) ^ a) :
    extendedDiffRenyiEntropy (ENNReal.ofReal a) f ≤
      extendedDiffRenyiEntropy (ENNReal.ofReal a) g := by
  simpa only [extendedDiffRenyiEntropy_ofReal_eq_mul_log ha0 ha1.ne] using
    ereal_one_sub_mono ha1 (ENNReal.log_monotone hle)

/-- Subcritical ($0 < a < 1$) $L^a$-integral monotonicity for `diffTsallisEntropy`. -/
theorem diffTsallisEntropy_ofReal_le_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {f g : E → ℝ}
    (hle : ∫⁻ x : E, ENNReal.ofReal (f x) ^ a ≤ ∫⁻ x : E, ENNReal.ofReal (g x) ^ a) :
    diffTsallisEntropy (ENNReal.ofReal a) f ≤ diffTsallisEntropy (ENNReal.ofReal a) g := by
  simpa only [diffTsallisEntropy_ofReal_eq_mul_sub ha0 ha1.ne] using
    ereal_one_sub_mono ha1 (ennreal_coe_sub_one_mono hle)

/-- Supercritical ($1 < a$) reversed $L^a$-integral monotonicity for `extendedDiffRenyiEntropy`. -/
theorem extendedDiffRenyiEntropy_ofReal_le_of_one_lt {a : ℝ} (ha : 1 < a) {f g : E → ℝ}
    (hle : ∫⁻ x : E, ENNReal.ofReal (g x) ^ a ≤ ∫⁻ x : E, ENNReal.ofReal (f x) ^ a) :
    extendedDiffRenyiEntropy (ENNReal.ofReal a) f ≤
      extendedDiffRenyiEntropy (ENNReal.ofReal a) g := by
  simpa only [extendedDiffRenyiEntropy_ofReal_eq_mul_log (zero_lt_one.trans ha) ha.ne'] using
    ereal_one_sub_anti ha (ENNReal.log_monotone hle)

/-- Supercritical ($1 < a$) reversed $L^a$-integral monotonicity for `diffTsallisEntropy`. -/
theorem diffTsallisEntropy_ofReal_le_of_one_lt {a : ℝ} (ha : 1 < a) {f g : E → ℝ}
    (hle : ∫⁻ x : E, ENNReal.ofReal (g x) ^ a ≤ ∫⁻ x : E, ENNReal.ofReal (f x) ^ a) :
    diffTsallisEntropy (ENNReal.ofReal a) f ≤ diffTsallisEntropy (ENNReal.ofReal a) g := by
  simpa only [diffTsallisEntropy_ofReal_eq_mul_sub (zero_lt_one.trans ha) ha.ne'] using
    ereal_one_sub_anti ha (ennreal_coe_sub_one_mono hle)

/-- Equality rigidity for `extendedDiffRenyiEntropy` at order $a > 0$, $a \ne 1$. -/
theorem extendedDiffRenyiEntropy_ofReal_eq_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) {f g : E → ℝ} :
    extendedDiffRenyiEntropy (ENNReal.ofReal a) f = extendedDiffRenyiEntropy (ENNReal.ofReal a) g ↔
      ∫⁻ x : E, ENNReal.ofReal (f x) ^ a = ∫⁻ x : E, ENNReal.ofReal (g x) ^ a := by
  simpa only [extendedDiffRenyiEntropy_ofReal_eq_mul_log ha0 ha1] using
    (ereal_one_sub_inj ha1).eq_iff.trans ennreal_log_inj.eq_iff

/-- Equality rigidity for `diffTsallisEntropy` at order $a > 0$, $a \ne 1$. -/
theorem diffTsallisEntropy_ofReal_eq_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) {f g : E → ℝ} :
    diffTsallisEntropy (ENNReal.ofReal a) f = diffTsallisEntropy (ENNReal.ofReal a) g ↔
      ∫⁻ x : E, ENNReal.ofReal (f x) ^ a = ∫⁻ x : E, ENNReal.ofReal (g x) ^ a := by
  simpa only [diffTsallisEntropy_ofReal_eq_mul_sub ha0 ha1] using
    (ereal_one_sub_inj ha1).eq_iff.trans ennreal_coe_sub_one_inj.eq_iff

private lemma lintegral_ofReal_rnDeriv_rpow {μ : Measure E} [SigmaFinite μ] (a : ℝ) :
    (∫⁻ x : E, ENNReal.ofReal (μ.rnDeriv volume x).toReal ^ a) =
      ∫⁻ x : E, μ.rnDeriv volume x ^ a := lintegral_congr_ae <|
  (Measure.rnDeriv_lt_top μ volume).mono fun _ hx ↦ by dsimp only; rw [ENNReal.ofReal_toReal hx.ne]

private lemma diffRenyiEntropyMeasure_ofReal_eq_mul_log {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    {μ : Measure E} (hμ : μ ≪ volume) : diffRenyiEntropyMeasure (ENNReal.ofReal a) μ =
      (((1 - a)⁻¹ : ℝ) : EReal) * ENNReal.log (∫⁻ x : E, μ.rnDeriv volume x ^ a) :=
  by obtain ⟨h0, h1⟩ := ofReal_ne_zero_and_ne_one ha0 ha1; rw [diffRenyiEntropyMeasure_of_ac
    (ENNReal.ofReal a) hμ]; simp [h0, h1, ha0.le]

private lemma diffTsallisEntropyMeasure_ofReal_eq_mul_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    {μ : Measure E} [SigmaFinite μ] (hμ : μ ≪ volume) :
    diffTsallisEntropyMeasure (ENNReal.ofReal a) μ = (((1 - a)⁻¹ : ℝ) : EReal) *
      (((∫⁻ x : E, μ.rnDeriv volume x ^ a : ℝ≥0∞) : EReal) - 1) :=
  by rw [diffTsallisEntropyMeasure_of_ac _ hμ, diffTsallisEntropy_ofReal_eq_mul_sub ha0 ha1,
    lintegral_ofReal_rnDeriv_rpow]

/-- Measure-level subcritical ($0 < a < 1$) $L^a$ monotonicity for `diffRenyiEntropyMeasure`. -/
theorem diffRenyiEntropyMeasure_ofReal_le_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ ν : Measure E} (hμ : μ ≪ volume) (hν : ν ≪ volume)
    (hle : ∫⁻ x : E, μ.rnDeriv volume x ^ a ≤ ∫⁻ x : E, ν.rnDeriv volume x ^ a) :
    diffRenyiEntropyMeasure (ENNReal.ofReal a) μ ≤
      diffRenyiEntropyMeasure (ENNReal.ofReal a) ν := by
  simpa only [diffRenyiEntropyMeasure_ofReal_eq_mul_log ha0 ha1.ne hμ,
    diffRenyiEntropyMeasure_ofReal_eq_mul_log ha0 ha1.ne hν] using ereal_one_sub_mono ha1
    (ENNReal.log_monotone hle)

/-- Measure-level subcritical ($0 < a < 1$) $L^a$ monotonicity for `diffTsallisEntropyMeasure`. -/
theorem diffTsallisEntropyMeasure_ofReal_le_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {μ ν : Measure E} [SigmaFinite μ] [SigmaFinite ν] (hμ : μ ≪ volume) (hν : ν ≪ volume)
    (hle : ∫⁻ x : E, μ.rnDeriv volume x ^ a ≤ ∫⁻ x : E, ν.rnDeriv volume x ^ a) :
    diffTsallisEntropyMeasure (ENNReal.ofReal a) μ ≤
      diffTsallisEntropyMeasure (ENNReal.ofReal a) ν := by
  simpa only [diffTsallisEntropyMeasure_ofReal_eq_mul_sub ha0 ha1.ne hμ,
    diffTsallisEntropyMeasure_ofReal_eq_mul_sub ha0 ha1.ne hν] using ereal_one_sub_mono ha1
    (ennreal_coe_sub_one_mono hle)

/-- Supercritical ($1 < a$) measure $L^a$ anti-monotonicity for `diffRenyiEntropyMeasure`. -/
theorem diffRenyiEntropyMeasure_ofReal_le_of_one_lt {a : ℝ} (ha : 1 < a) {μ ν : Measure E}
    (hμ : μ ≪ volume) (hν : ν ≪ volume)
    (hle : ∫⁻ x : E, ν.rnDeriv volume x ^ a ≤ ∫⁻ x : E, μ.rnDeriv volume x ^ a) :
    diffRenyiEntropyMeasure (ENNReal.ofReal a) μ ≤
      diffRenyiEntropyMeasure (ENNReal.ofReal a) ν := by
  simpa only [diffRenyiEntropyMeasure_ofReal_eq_mul_log (zero_lt_one.trans ha) ha.ne' hμ,
    diffRenyiEntropyMeasure_ofReal_eq_mul_log (zero_lt_one.trans ha) ha.ne' hν] using
    ereal_one_sub_anti ha (ENNReal.log_monotone hle)

/-- Supercritical ($1 < a$) measure $L^a$ anti-monotonicity for `diffTsallisEntropyMeasure`. -/
theorem diffTsallisEntropyMeasure_ofReal_le_of_one_lt {a : ℝ} (ha : 1 < a) {μ ν : Measure E}
    [SigmaFinite μ] [SigmaFinite ν] (hμ : μ ≪ volume) (hν : ν ≪ volume)
    (hle : ∫⁻ x : E, ν.rnDeriv volume x ^ a ≤ ∫⁻ x : E, μ.rnDeriv volume x ^ a) :
    diffTsallisEntropyMeasure (ENNReal.ofReal a) μ ≤
      diffTsallisEntropyMeasure (ENNReal.ofReal a) ν := by
  simpa only [diffTsallisEntropyMeasure_ofReal_eq_mul_sub (zero_lt_one.trans ha) ha.ne' hμ,
    diffTsallisEntropyMeasure_ofReal_eq_mul_sub (zero_lt_one.trans ha) ha.ne' hν] using
    ereal_one_sub_anti ha (ennreal_coe_sub_one_mono hle)

/-- Measure-level equality rigidity for `diffRenyiEntropyMeasure` at order $a > 0$, $a \ne 1$. -/
theorem diffRenyiEntropyMeasure_ofReal_eq_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    {μ ν : Measure E} (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    diffRenyiEntropyMeasure (ENNReal.ofReal a) μ = diffRenyiEntropyMeasure (ENNReal.ofReal a) ν ↔
      ∫⁻ x : E, μ.rnDeriv volume x ^ a = ∫⁻ x : E, ν.rnDeriv volume x ^ a := by
  simpa only [diffRenyiEntropyMeasure_ofReal_eq_mul_log ha0 ha1 hμ,
    diffRenyiEntropyMeasure_ofReal_eq_mul_log ha0 ha1 hν] using
    (ereal_one_sub_inj ha1).eq_iff.trans ennreal_log_inj.eq_iff

/-- Measure-level equality rigidity for `diffTsallisEntropyMeasure` at order $a > 0$, $a \ne 1$. -/
theorem diffTsallisEntropyMeasure_ofReal_eq_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    {μ ν : Measure E} [SigmaFinite μ] [SigmaFinite ν] (hμ : μ ≪ volume) (hν : ν ≪ volume) :
    diffTsallisEntropyMeasure (ENNReal.ofReal a) μ =
        diffTsallisEntropyMeasure (ENNReal.ofReal a) ν ↔
      ∫⁻ x : E, μ.rnDeriv volume x ^ a = ∫⁻ x : E, ν.rnDeriv volume x ^ a := by
  simpa only [diffTsallisEntropyMeasure_ofReal_eq_mul_sub ha0 ha1 hμ,
    diffTsallisEntropyMeasure_ofReal_eq_mul_sub ha0 ha1 hν] using
    (ereal_one_sub_inj ha1).eq_iff.trans ennreal_coe_sub_one_inj.eq_iff

private lemma ereal_inv_one_sub_mul_nonneg {a : ℝ} (ha1 : a ≠ 1) {z : EReal}
    (h1 : a < 1 → 0 ≤ z) (h2 : 1 < a → z ≤ 0) : 0 ≤ (((1 - a)⁻¹ : ℝ) : EReal) * z := by
  rcases lt_or_gt_of_ne ha1 with h | h
  · exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_nonneg.mpr h.le))) (h1 h)
  · rw [← neg_mul_neg]; exact EReal.mul_nonneg (EReal.neg_nonneg.mpr (EReal.coe_nonpos.mpr
      (inv_nonpos.mpr (sub_nonpos.mpr h.le)))) (EReal.neg_nonneg.mpr (h2 h))

private lemma pmf_ereal_nonneg {X : Type*} {a : ℝ} (ha1 : a ≠ 1) (p : PMF X) :
    0 ≤ (((1 - a)⁻¹ : ℝ) : EReal) * ENNReal.log (∑' x, p x ^ a) ∧
      0 ≤ (((1 - a)⁻¹ : ℝ) : EReal) * (((∑' x, p x ^ a : ℝ≥0∞) : EReal) - 1) := by
  have hlt : a < 1 → 1 ≤ ∑' x, p x ^ a := fun h ↦ p.tsum_coe ▸ tsum_le_tsum fun x ↦
    by simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x) h.le
  have hgt : 1 < a → ∑' x, p x ^ a ≤ 1 := fun h ↦ (tsum_le_tsum fun x : X ↦ by
    by_cases hx : p x = 0
    · simp [hx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans h)]
    · simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x) h.le).trans_eq p.tsum_coe
  exact ⟨ereal_inv_one_sub_mul_nonneg ha1 (fun h ↦ ENNReal.zero_le_log_iff.mpr (hlt h)) (fun h ↦
    ENNReal.log_le_zero_iff.mpr (hgt h)), ereal_inv_one_sub_mul_nonneg ha1 (fun h ↦
    ereal_sub_one_nonneg_of_one_le (hlt h)) (fun h ↦ ereal_sub_one_nonpos_of_le_one (hgt h))⟩

private lemma pmfRenyiEntropy_ofReal_eq_mul_log {X : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (p : PMF X) : pmfRenyiEntropy (ENNReal.ofReal a) p =
      ((((1 - a)⁻¹ : ℝ) : EReal) * ENNReal.log (∑' x, p x ^ a)).toENNReal :=
  by obtain ⟨h0, h1⟩ := ofReal_ne_zero_and_ne_one ha0 ha1; rw [pmfRenyiEntropy_of_ne
    h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha0.le]

private lemma pmfTsallisEntropy_ofReal_eq_mul_sub {X : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (p : PMF X) : pmfTsallisEntropy (ENNReal.ofReal a) p =
      ((((1 - a)⁻¹ : ℝ) : EReal) * (((∑' x, p x ^ a : ℝ≥0∞) : EReal) - 1)).toENNReal :=
  by obtain ⟨h0, h1⟩ := ofReal_ne_zero_and_ne_one ha0 ha1; rw [pmfTsallisEntropy_of_ne
    h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha0.le]

/-- Subcritical ($0 < a < 1$) power-sum monotonicity for `pmfRenyiEntropy`. -/
theorem pmfRenyiEntropy_ofReal_le_of_lt_one {X : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {p q : PMF X} (hle : ∑' x, p x ^ a ≤ ∑' x, q x ^ a) :
    pmfRenyiEntropy (ENNReal.ofReal a) p ≤ pmfRenyiEntropy (ENNReal.ofReal a) q := by
  simpa only [pmfRenyiEntropy_ofReal_eq_mul_log ha0 ha1.ne] using EReal.toENNReal_le_toENNReal
    (ereal_one_sub_mono ha1 (ENNReal.log_monotone hle))

/-- Subcritical ($0 < a < 1$) power-sum monotonicity for `pmfTsallisEntropy`. -/
theorem pmfTsallisEntropy_ofReal_le_of_lt_one {X : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {p q : PMF X} (hle : ∑' x, p x ^ a ≤ ∑' x, q x ^ a) :
    pmfTsallisEntropy (ENNReal.ofReal a) p ≤ pmfTsallisEntropy (ENNReal.ofReal a) q := by
  simpa only [pmfTsallisEntropy_ofReal_eq_mul_sub ha0 ha1.ne] using EReal.toENNReal_le_toENNReal
    (ereal_one_sub_mono ha1 (ennreal_coe_sub_one_mono hle))

/-- Supercritical ($1 < a$) reversed power-sum monotonicity for `pmfRenyiEntropy`. -/
theorem pmfRenyiEntropy_ofReal_le_of_one_lt {X : Type*} {a : ℝ} (ha : 1 < a) {p q : PMF X}
    (hle : ∑' x, q x ^ a ≤ ∑' x, p x ^ a) :
    pmfRenyiEntropy (ENNReal.ofReal a) p ≤ pmfRenyiEntropy (ENNReal.ofReal a) q := by
  simpa only [pmfRenyiEntropy_ofReal_eq_mul_log (zero_lt_one.trans ha) ha.ne'] using
    EReal.toENNReal_le_toENNReal (ereal_one_sub_anti ha (ENNReal.log_monotone hle))

/-- Supercritical ($1 < a$) reversed power-sum monotonicity for `pmfTsallisEntropy`. -/
theorem pmfTsallisEntropy_ofReal_le_of_one_lt {X : Type*} {a : ℝ} (ha : 1 < a) {p q : PMF X}
    (hle : ∑' x, q x ^ a ≤ ∑' x, p x ^ a) :
    pmfTsallisEntropy (ENNReal.ofReal a) p ≤ pmfTsallisEntropy (ENNReal.ofReal a) q := by
  simpa only [pmfTsallisEntropy_ofReal_eq_mul_sub (zero_lt_one.trans ha) ha.ne'] using
    EReal.toENNReal_le_toENNReal (ereal_one_sub_anti ha (ennreal_coe_sub_one_mono hle))

private lemma toENNReal_eq_iff_of_nonneg {x y : EReal} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x.toENNReal = y.toENNReal ↔ x = y := ⟨fun h ↦ by rw [← EReal.coe_toENNReal hx,
  ← EReal.coe_toENNReal hy, h], fun h ↦ congrArg EReal.toENNReal h⟩

/-- Equality rigidity for `pmfRenyiEntropy` at order $a > 0$, $a \ne 1$. -/
theorem pmfRenyiEntropy_ofReal_eq_iff {X : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    {p q : PMF X} : pmfRenyiEntropy (ENNReal.ofReal a) p = pmfRenyiEntropy (ENNReal.ofReal a) q ↔
      ∑' x, p x ^ a = ∑' x, q x ^ a := by
  simpa only [pmfRenyiEntropy_ofReal_eq_mul_log ha0 ha1, toENNReal_eq_iff_of_nonneg
    (pmf_ereal_nonneg ha1 p).1 (pmf_ereal_nonneg ha1 q).1] using
    (ereal_one_sub_inj ha1).eq_iff.trans ennreal_log_inj.eq_iff

/-- Equality rigidity for `pmfTsallisEntropy` at order $a > 0$, $a \ne 1$. -/
theorem pmfTsallisEntropy_ofReal_eq_iff {X : Type*} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    {p q : PMF X} : pmfTsallisEntropy (ENNReal.ofReal a) p =
      pmfTsallisEntropy (ENNReal.ofReal a) q ↔ ∑' x, p x ^ a = ∑' x, q x ^ a := by
  simpa only [pmfTsallisEntropy_ofReal_eq_mul_sub ha0 ha1, toENNReal_eq_iff_of_nonneg
    (pmf_ereal_nonneg ha1 p).2 (pmf_ereal_nonneg ha1 q).2] using
    (ereal_one_sub_inj ha1).eq_iff.trans ennreal_coe_sub_one_inj.eq_iff

end OrderBridges

/-! ### 5. Closed-Form Exponential and Geometric Entropy and Variance Evaluations -/

section ExponentialEvaluations

private lemma exponentialPDF_eq_ofReal_exponentialPDFReal (r x : ℝ) :
    exponentialPDF r x = ENNReal.ofReal (exponentialPDFReal r x) :=
  by rw [exponentialPDF_eq]; simp [exponentialPDFReal, gammaPDFReal]

private lemma expMeasure_eq_withDensity_ofReal_local (r : ℝ) :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := by
  rw [expMeasure_eq_withDensity, show exponentialPDF r = fun x ↦ ENNReal.ofReal
    (exponentialPDFReal r x) from funext (exponentialPDF_eq_ofReal_exponentialPDFReal r)]

private lemma expMeasure_integrableOn_Ioi_one {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ r * Real.exp (-(r * x))) (Ioi 0) volume := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  simpa only [smul_eq_mul, mul_one] using
    (integrable_expMeasure_iff_integrableOn_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)

/-- Exact $L^a$ integral of `exponentialPDF r` for rate $r > 0$ and order $a > 0$:
$\int_{-\infty}^\infty (f_r(x))^a \, dx = r^{a - 1} / a$. -/
theorem lintegral_exponentialPDF_rpow {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∫⁻ x : ℝ, exponentialPDF r x ^ a = ENNReal.ofReal (r ^ (a - 1) / a) := by
  set s : ℝ := a * r; have hs : 0 < s := mul_pos ha hr
  have _ : IsProbabilityMeasure (expMeasure s) := isProbabilityMeasure_expMeasure hs
  have hae : (fun x : ℝ ↦ exponentialPDFReal r x ^ a) =ᵐ[volume] (Ioi (0 : ℝ)).indicator
      (fun x ↦ (r ^ a / s) * (s * Real.exp (-(s * x)))) := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ 0} = 0)] with x hx
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hx_neg, not_lt.mpr hx_neg.le,
        Real.zero_rpow ha.ne']
    · rw [indicator_of_mem hx_pos]; simp only [exponentialPDFReal, gammaPDFReal,
        ite_eq_left hx_pos.le, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
        mul_one]; rw [Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul,
        show -(r * x) * a = -(s * x) by dsimp only [s]; ring]; field_simp [hs.ne']
  rw [show (fun x : ℝ ↦ exponentialPDF r x ^ a) = fun x : ℝ ↦ ENNReal.ofReal (exponentialPDFReal
      r x ^ a) from funext fun x ↦ by rw [exponentialPDF_eq_ofReal_exponentialPDFReal,
      ENNReal.ofReal_rpow_of_nonneg (exponentialPDFReal_nonneg hr x) ha.le],
    ← ofReal_integral_eq_lintegral_ofReal (IntegrableOn.integrable_indicator
      ((expMeasure_integrableOn_Ioi_one hs).const_mul (r ^ a / s)) measurableSet_Ioi |>.congr
      hae.symm) (Eventually.of_forall fun x ↦ Real.rpow_nonneg (exponentialPDFReal_nonneg hr x) a),
    integral_congr_ae hae, integral_indicator measurableSet_Ioi, integral_const_mul, show (∫ x in
      Ioi 0, s * Real.exp (-(s * x))) = 1 by simpa only [smul_eq_mul, mul_one, integral_const,
      probReal_univ] using (integral_expMeasure_eq_integral_Ioi hs (fun _ : ℝ ↦ (1 : ℝ))).symm,
    mul_one]
  congr 1; dsimp only [s]; rw [div_eq_mul_inv, mul_inv, mul_left_comm, ← div_eq_mul_inv (r ^ a) r,
    ← Real.rpow_sub_one hr.ne', mul_comm, div_eq_mul_inv]

private lemma lintegral_ofReal_exponentialPDFReal_rpow {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∫⁻ x : ℝ, ENNReal.ofReal (exponentialPDFReal r x) ^ a =
      ENNReal.ofReal (r ^ (a - 1) / a) := by
  simpa only [exponentialPDF_eq_ofReal_exponentialPDFReal] using lintegral_exponentialPDF_rpow hr ha

/-- Closed-form differential Rényi entropy of `expMeasure r` ($r > 0$) for $a > 0$, $a \ne 1$. -/
theorem diffRenyiEntropyMeasure_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≠ 1) :
    diffRenyiEntropyMeasure (ENNReal.ofReal a) (expMeasure r) =
      (((1 - a)⁻¹ * Real.log (r ^ (a - 1) / a) : ℝ) : EReal) := by
  obtain ⟨h0, h1⟩ := ofReal_ne_zero_and_ne_one ha ha1; rw [expMeasure_eq_withDensity_ofReal_local,
    diffRenyiEntropyMeasure_withDensity_ofReal (ENNReal.ofReal a) (measurable_exponentialPDFReal
    r).aemeasurable, extendedDiffRenyiEntropy_of_ne h0 h1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha.le, lintegral_ofReal_exponentialPDFReal_rpow hr ha,
    ENNReal.log_ofReal_of_pos (div_pos (Real.rpow_pos_of_pos hr _) ha), ← EReal.coe_mul]

/-- Closed-form differential Shannon (order-$1$ Rényi) entropy of `expMeasure r` ($r > 0$):
$h_1(\mathrm{Exp}(r)) = 1 - \log r$. -/
theorem diffRenyiEntropyMeasure_one_expMeasure {r : ℝ} (hr : 0 < r) :
    diffRenyiEntropyMeasure 1 (expMeasure r) = ((1 - Real.log r : ℝ) : EReal) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmeas : Measurable (exponentialPDFReal r) := measurable_exponentialPDFReal r
  have hint_mul : Integrable (fun x : ℝ ↦ r * x) (expMeasure r) :=
    by simpa using (integrable_pow_expMeasure hr 1).const_mul r
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ (r * Real.exp (-(r * x))) * (Real.log r - r * x))
      (Ioi 0) volume := by
    simpa only [smul_eq_mul] using (integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun x : ℝ ↦ Real.log r - r * x)).mp ((integrable_const (Real.log r)).sub hint_mul)
  have hae : (fun x : ℝ ↦ exponentialPDFReal r x * Real.log (exponentialPDFReal r x)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x ↦ (r * Real.exp (-(r * x))) * (Real.log r - r * x)) := by
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ 0} = 0)] with x hx
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hx_neg, not_lt.mpr hx_neg.le]
    · rw [indicator_of_mem hx_pos]; simp only [exponentialPDFReal, gammaPDFReal,
        ite_eq_left hx_pos.le, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
        mul_one]; rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [expMeasure_eq_withDensity_ofReal_local, diffRenyiEntropyMeasure_withDensity_ofReal 1
      hmeas.aemeasurable, extendedDiffRenyiEntropy_one_of_integrable (Eventually.of_forall
      (exponentialPDFReal_nonneg hr)) hmeas.aemeasurable ((hint_Ioi.integrable_indicator
      measurableSet_Ioi).congr hae.symm), shannonDiffEntropy_def, show (∫ x : ℝ, exponentialPDFReal
      r x * Real.log (exponentialPDFReal r x)) = Real.log r - 1 by rw [integral_congr_ae hae,
      integral_indicator measurableSet_Ioi, show (∫ x in Ioi 0, (r * Real.exp (-(r * x))) *
        (Real.log r - r * x)) = ∫ x, (Real.log r - r * x) ∂expMeasure r by simpa only [smul_eq_mul]
        using (integral_expMeasure_eq_integral_Ioi hr (fun x : ℝ ↦ Real.log r - r * x)).symm,
      integral_sub (integrable_const (Real.log r)) hint_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_id_expMeasure hr, mul_inv_cancel₀ hr.ne']]
  congr 1; ring

/-- Closed-form differential Tsallis entropy of `expMeasure r` ($r > 0$) for $a > 0$, $a \ne 1$. -/
theorem diffTsallisEntropyMeasure_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≠ 1) :
    diffTsallisEntropyMeasure (ENNReal.ofReal a) (expMeasure r) =
      (((1 - a)⁻¹ * (r ^ (a - 1) / a - 1) : ℝ) : EReal) := by
  obtain ⟨h0, h1⟩ := ofReal_ne_zero_and_ne_one ha ha1; rw [expMeasure_eq_withDensity_ofReal_local,
    diffTsallisEntropyMeasure_withDensity_ofReal (ENNReal.ofReal a) (measurable_exponentialPDFReal
    r).aemeasurable, diffTsallisEntropy_of_ne h0 h1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha.le, lintegral_ofReal_exponentialPDFReal_rpow hr ha,
    EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg (Real.rpow_nonneg hr.le _) ha.le),
    ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul]

/-- Closed-form order-$1$ differential Tsallis entropy of `expMeasure r` ($r > 0$):
$T_1(\mathrm{Exp}(r)) = 1 - \log r$. -/
theorem diffTsallisEntropyMeasure_one_expMeasure {r : ℝ} (hr : 0 < r) :
    diffTsallisEntropyMeasure 1 (expMeasure r) = ((1 - Real.log r : ℝ) : EReal) :=
  by rw [diffTsallisEntropyMeasure_one, diffRenyiEntropyMeasure_one_expMeasure hr]

/-- Extended variance of the identity random variable under `expMeasure r` ($r > 0$):
$\mathrm{eVar}_{\mathrm{Exp}(r)}(\mathrm{id}) = \mathrm{ofReal}((r^2)^{-1})$. -/
theorem evariance_expMeasure {r : ℝ} (hr : 0 < r) :
    evariance id (expMeasure r) = ENNReal.ofReal (r ^ 2)⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← variance_id_expMeasure hr, ofReal_variance (memLp_id_expMeasure hr)]

end ExponentialEvaluations

section GeometricEvaluations

private lemma hasSum_geomPMF_real {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun k : ℕ ↦ p * (1 - p) ^ k) 1 := by
  simpa [mul_inv_cancel₀ hp0.ne'] using
    (hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1.le) (sub_lt_self 1 hp0)).mul_left p

private lemma hasSum_coe_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · convert (hasSum_zero : HasSum (0 : ℕ → ℝ) 0) using 1 <;> [ext k; ring]; cases k <;> simp
  · have hsumm : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (2 * r / (1 - r)); refine summable_of_ratio_norm_eventually_le
        (r := (r + 1) / 2) (by linarith) (eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hNk : (N : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
      have h1k : 1 / (k : ℝ) ≤ (1 - r) / (2 * r) := (div_le_div_iff₀ hk_pos (by positivity)).mpr <|
        by linarith [(div_le_iff₀ (sub_pos.mpr hr1)).mp (hN.trans hNk)]
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)),
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)), Nat.cast_add,
        Nat.cast_one, pow_succ']
      calc (k + 1 : ℝ) * (r * r ^ k)
          = (1 + 1 / (k : ℝ)) * r * ((k : ℝ) * r ^ k) := by field_simp [hk_pos.ne']
        _ ≤ (1 + (1 - r) / (2 * r)) * r * ((k : ℝ) * r ^ k) := by gcongr
        _ = (r + 1) / 2 * ((k : ℝ) * r ^ k) := by field_simp [hr_pos.ne']; ring
    have hsplit := hsumm.tsum_eq_zero_add; simp only [Nat.cast_zero, zero_mul, zero_add] at hsplit
    have hshift : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) = r * (∑' k : ℕ, (k : ℝ) * r ^ k) +
        r * (∑' k : ℕ, r ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hsumm.mul_left r).tsum_add
        ((summable_geometric_of_lt_one hr0 hr1).mul_left r)]
      exact tsum_congr fun k ↦ by rw [Nat.cast_add, Nat.cast_one, pow_succ']; ring
    rw [← hsplit, tsum_geometric_of_lt_one hr0 hr1] at hshift
    have hprod : (∑' k : ℕ, (k : ℝ) * r ^ k) * (1 - r) = r * (1 - r)⁻¹ := by linarith
    rw [← eq_div_iff (sub_ne_zero.mpr hr1.ne'), div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq,
      ← div_eq_mul_inv] at hprod; exact hprod ▸ hsumm.hasSum

/-- Geometric probability mass function on $\mathbb{N}$ with success probability $p \in (0, 1)$,
assigning mass $p (1 - p)^k$ to $k \in \mathbb{N}$. -/
def geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : PMF ℕ :=
  ⟨fun k : ℕ ↦ ENNReal.ofReal (p * (1 - p) ^ k), CompleteLattice.summable.hasSum_iff.2 <| by
    have hsum := hasSum_geomPMF_real hp0 hp1; rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦
      mul_nonneg hp0.le (pow_nonneg (sub_nonneg.mpr hp1.le) k)) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]⟩

/-- Definitional unfolding of `geomPMF`. -/
theorem geomPMF_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (geomPMF p hp0 hp1 : ℕ → ℝ≥0∞) = fun k : ℕ ↦ ENNReal.ofReal (p * (1 - p) ^ k) := rfl

/-- Pointwise evaluation of `geomPMF p hp0 hp1` at $k \in \mathbb{N}$:
`(geomPMF p hp0 hp1) k = ENNReal.ofReal (p * (1 - p) ^ k)`. -/
@[simp, grind =] theorem geomPMF_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    geomPMF p hp0 hp1 k = ENNReal.ofReal (p * (1 - p) ^ k) := rfl

/-- Exact power sum of `geomPMF p hp0 hp1` for order $a > 0$:
$\sum_{k = 0}^\infty (p (1 - p)^k)^a = \mathrm{ofReal}\bigl(p^a / (1 - (1 - p)^a)\bigr)$. -/
theorem tsum_geomPMF_rpow (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 < a) :
    ∑' k : ℕ, geomPMF p hp0 hp1 k ^ a = ENNReal.ofReal (p ^ a / (1 - (1 - p) ^ a)) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1; have hr_nn : 0 ≤ (1 - p) ^ a :=
    Real.rpow_nonneg h1p_pos.le a
  have hgeom : HasSum (fun k : ℕ ↦ p ^ a * ((1 - p) ^ a) ^ k) (p ^ a / (1 - (1 - p) ^ a)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr_nn
      (Real.rpow_lt_one h1p_pos.le (sub_lt_self 1 hp0) ha)).mul_left (p ^ a)
  rw [show (fun k : ℕ ↦ geomPMF p hp0 hp1 k ^ a) = fun k : ℕ ↦ ENNReal.ofReal (p ^ a * ((1 - p) ^
      a) ^ k) from funext fun k ↦ by rw [geomPMF_apply, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg hp0.le (pow_nonneg h1p_pos.le k)) ha.le, Real.mul_rpow hp0.le (pow_nonneg
      h1p_pos.le k), ← Real.rpow_natCast (1 - p) k, ← Real.rpow_mul h1p_pos.le, mul_comm (k : ℝ)
      a, Real.rpow_mul h1p_pos.le, Real.rpow_natCast], ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦
      mul_nonneg (Real.rpow_nonneg hp0.le a) (pow_nonneg hr_nn k)) hgeom.summable, hgeom.tsum_eq]

/-- Closed-form discrete Rényi entropy of `geomPMF p hp0 hp1` for $a > 0$, $a \ne 1$. -/
theorem pmfRenyiEntropy_geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≠ 1) : pmfRenyiEntropy (ENNReal.ofReal a) (geomPMF p hp0 hp1) =
      ENNReal.ofReal ((1 - a)⁻¹ * Real.log (p ^ a / (1 - (1 - p) ^ a))) := by
  rw [pmfRenyiEntropy_ofReal_eq_mul_log ha ha1, tsum_geomPMF_rpow p hp0 hp1 ha,
    ENNReal.log_ofReal_of_pos (div_pos (Real.rpow_pos_of_pos hp0 a) (sub_pos.mpr
      (Real.rpow_lt_one (sub_pos.mpr hp1).le (sub_lt_self 1 hp0) ha))), ← EReal.coe_mul,
    EReal.real_coe_toENNReal]

/-- Closed-form discrete Tsallis entropy of `geomPMF p hp0 hp1` for $a > 0$, $a \ne 1$. -/
theorem pmfTsallisEntropy_geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≠ 1) : pmfTsallisEntropy (ENNReal.ofReal a) (geomPMF p hp0 hp1) =
      ENNReal.ofReal ((1 - a)⁻¹ * (p ^ a / (1 - (1 - p) ^ a) - 1)) := by
  have hfin : ∑' k : ℕ, geomPMF p hp0 hp1 k ^ (ENNReal.ofReal a).toReal ≠ ⊤ := by
    rw [ENNReal.toReal_ofReal ha.le, tsum_geomPMF_rpow p hp0 hp1 ha]; exact ENNReal.ofReal_ne_top
  rw [pmfTsallisEntropy_eq_ofReal (by simpa [ha.le] using ha) (ofReal_ne_zero_and_ne_one ha
      ha1).2 ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal ha.le, tsum_geomPMF_rpow p
      hp0 hp1 ha, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hp0.le a)
      (sub_nonneg.mpr (Real.rpow_lt_one (sub_pos.mpr hp1).le (sub_lt_self 1 hp0) ha).le))]

/-- Closed-form discrete Shannon entropy of `geomPMF p hp0 hp1`: $\mathrm{ofReal}(H_2(p) / p)$. -/
theorem pmfShannonEntropy_geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    pmfShannonEntropy (geomPMF p hp0 hp1) = ENNReal.ofReal (Real.binEntropy p / p) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hmean : HasSum (fun k : ℕ ↦ (k : ℝ) * (p * (1 - p) ^ k)) ((1 - p) / p) := by
    have hmul := (hasSum_coe_mul_geom h1p_pos.le (sub_lt_self 1 hp0)).mul_left p
    rw [show (fun k : ℕ ↦ p * ((k : ℝ) * (1 - p) ^ k)) = fun k : ℕ ↦ (k : ℝ) * (p * (1 - p) ^ k)
      from funext fun k ↦ by ring, show p * ((1 - p) / (1 - (1 - p)) ^ 2) = (1 - p) / p by
      field_simp [hp0.ne']; ring] at hmul; exact hmul
  have htot' : HasSum (fun k : ℕ ↦ -(geomPMF p hp0 hp1 k).toReal * Real.log (geomPMF p hp0 hp1
      k).toReal) (Real.binEntropy p / p) := by
    refine (((hasSum_geomPMF_real hp0 hp1).mul_left (-Real.log p)).add (hmean.mul_left
      (-Real.log (1 - p)))).congr_fun (fun k ↦ ?_) |>.trans_eq ?_
    · rw [geomPMF_apply, ENNReal.toReal_ofReal (mul_nonneg hp0.le (pow_nonneg h1p_pos.le k)),
        Real.log_mul hp0.ne' (pow_pos h1p_pos k).ne', Real.log_pow]; ring
    · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      field_simp [hp0.ne']
  rw [pmfShannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      nlinarith [ENNReal.toReal_nonneg (a := geomPMF p hp0 hp1 k), Real.log_nonpos
        ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top (geomPMF p hp0 hp1
          |>.coe_le_one k))])
    htot'.summable, htot'.tsum_eq]

private lemma toMeasure_geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (geomPMF p hp0 hp1).toMeasure = ProbabilityTheory.geometricMeasure ⟨p, hp0.le, hp1.le⟩ := by
  let q : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have _ : IsProbabilityMeasure (geometricMeasure q) := isProbabilityMeasure_geometricMeasure
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), geomPMF_apply,
    ← ENNReal.ofReal_toReal (measure_ne_top (geometricMeasure q) {k}), ← measureReal_def,
    geometricMeasure_real_singleton (Subtype.coe_ne_coe.mp hp0.ne')]; congr 1
  dsimp only [q]; ring

/-- Extended variance of `Nat.cast : ℕ → ℝ` under `(geomPMF p hp0 hp1).toMeasure`:
$\mathrm{eVar}_{\mathrm{Geom}(p)}(\mathrm{id}_{\mathbb{N}}) = \mathrm{ofReal}((1 - p) / p^2)$. -/
theorem evariance_geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    evariance (Nat.cast : ℕ → ℝ) (geomPMF p hp0 hp1).toMeasure =
      ENNReal.ofReal ((1 - p) / p ^ 2) := by
  let q : unitInterval := ⟨p, hp0.le, hp1.le⟩
  have _ : IsProbabilityMeasure (geometricMeasure q) := isProbabilityMeasure_geometricMeasure
  have hmeas_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hvar_ne : Var[id; (geometricMeasure q).map (Nat.cast : ℕ → ℝ)] ≠ 0 := by
    rw [variance_id_map_cast_geometricMeasure]
    exact div_ne_zero (sub_pos.mpr hp1).ne' (pow_ne_zero 2 hp0.ne')
  rw [show evariance (Nat.cast : ℕ → ℝ) (geomPMF p hp0 hp1).toMeasure = evariance id
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) by
    rw [toMeasure_geomPMF p hp0 hp1, evariance, evariance, lintegral_map (by fun_prop)
      hmeas_cast, integral_map hmeas_cast.aemeasurable (by fun_prop)]; rfl, ← ofReal_variance
    (memLp_two_of_variance_ne_zero aestronglyMeasurable_id hvar_ne),
    variance_id_map_cast_geometricMeasure]

end GeometricEvaluations

end InformationTheory

end
