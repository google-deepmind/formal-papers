/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.StrictTriangularNorm
public import PaperLib.Order.Lattice.ParametricTriangularNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Classical Parametric Families of Strict Triangular Norms

This module develops the five classical one-parameter families of strict triangular norms and
their continuous strict additive generators on $[0, 1]$, together with the explicit inverse
formulas for the product generator. All results in this module are proved unconditionally under
standard Lean axioms.

## Main definitions

- `TNorm.schweizerSklarGenerator`, `TNorm.schweizerSklar`: the Schweizer--Sklar additive
  generator and strict triangular norm for $\gamma < 0$.
- `TNorm.hamacherParamGenerator`, `TNorm.hamacherParam`: the parametric Hamacher additive
  generator and strict triangular norm for $\gamma > 0$.
- `TNorm.frankGenerator`, `TNorm.frank`: the Frank additive generator and strict triangular norm
  for $\gamma > 0$ with $\gamma \ne 1$.
- `TNorm.dombiGenerator`, `TNorm.dombi`: the Dombi additive generator and strict triangular norm
  for $\gamma > 0$.
- `TNorm.aczelAlsinaGenerator`: the Aczél--Alsina strict additive generator for $\gamma > 0$.

## Main results

- `TNorm.coe_strictGenInv_productGenerator_of_ne_top`,
  `TNorm.coe_dualStrictGenInv_productGenerator_of_ne_top`,
  `TNorm.coe_strictGenInv_productGenerator_ofReal`,
  `TNorm.coe_dualStrictGenInv_productGenerator_ofReal`: explicit exponential inverses of the
  product additive generator $\tau_{\mathrm{P}}(x) = -\ln x$ and its dual generator.
- `TNorm.isStrictGenerator_schweizerSklarGenerator`, `TNorm.isStrict_schweizerSklar`,
  `TNorm.isAdditiveGenerator_schweizerSklar`,
  `TNorm.coe_strictGenInv_schweizerSklarGenerator_ofReal`, `TNorm.coe_schweizerSklar_of_pos`:
  strictness, explicit inverse formulas, and closed-form binary evaluation for the
  Schweizer--Sklar family ($\gamma < 0$).
- `TNorm.isStrictGenerator_hamacherParamGenerator`, `TNorm.isStrict_hamacherParam`,
  `TNorm.isAdditiveGenerator_hamacherParam`,
  `TNorm.coe_strictGenInv_hamacherParamGenerator_ofReal`, `TNorm.coe_hamacherParam_of_pos`,
  `TNorm.hamacherParam_one`: strictness, explicit inverses, binary evaluation, and coincidence
  with `TNorm.product` at $\gamma = 1$ for the parametric Hamacher family ($\gamma > 0$).
- `TNorm.isStrictGenerator_frankGenerator`, `TNorm.isStrict_frank`,
  `TNorm.isAdditiveGenerator_frank`, `TNorm.coe_strictGenInv_frankGenerator_ofReal`,
  `TNorm.coe_frank_of_pos`: strictness, base-$\gamma$ logarithmic inverses, and closed-form
  binary evaluation for the Frank family ($\gamma > 0$, $\gamma \ne 1$).
- `TNorm.isStrictGenerator_dombiGenerator`, `TNorm.isStrict_dombi`,
  `TNorm.isAdditiveGenerator_dombi`, `TNorm.coe_strictGenInv_dombiGenerator_ofReal`,
  `TNorm.coe_dombi_of_pos`, `TNorm.dombi_one`, `TNorm.isStrict_hamacher`: strictness, explicit
  inverses, binary evaluation, and coincidence with `TNorm.hamacher` at $\gamma = 1$ for the
  Dombi family ($\gamma > 0$).
- `TNorm.isStrictGenerator_aczelAlsinaGenerator`, `TNorm.aczelAlsina_eq_ofStrictGenerator`,
  `TNorm.isStrict_aczelAlsina`, `TNorm.isAdditiveGenerator_aczelAlsina`,
  `TNorm.coe_strictGenInv_aczelAlsinaGenerator_ofReal`, `TNorm.coe_aczelAlsina_of_pos`: strict
  additive generator representation, explicit inverses, and strictness for `TNorm.aczelAlsina`
  ($\gamma > 0$).

## References

- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic **8**, Kluwer
  Academic Publishers, Dordrecht, 2000, `doi:10.1007/978-94-015-9540-7`.
- C. Alsina, M. J. Frank, and B. Schweizer, *Associative Functions: Triangular Norms and
  Copulas*, World Scientific, Hackensack, NJ, 2006, `doi:10.1142/6036`.
- B. Schweizer and A. Sklar, *Probabilistic Metric Spaces*, North-Holland, New York, 1983.
- M. J. Frank, *On the simultaneous associativity of $F(x, y)$ and $x + y - F(x, y)$*,
  Aequationes Mathematicae **19** (1979), 194--226, `doi:10.1007/bf02189866`.
- J. Dombi, *A general class of fuzzy operators, the DeMorgan class of fuzzy operators and
  fuzziness measures induced by fuzzy operators*, Fuzzy Sets and Systems **8** (1982),
  149--163, `doi:10.1016/0165-0114(82)90005-7`.
- J. Aczél and C. Alsina, *Characterizations of some classes of quasilinear functions with
  applications to triangular norms and to synthesizing judgements*, Aequationes Mathematicae
  **25** (1982), 313--315, `doi:10.1007/bf02189626`.
* Lantian Liu, Xinxing Wu, Guanrong Chen, *Picture Fuzzy Interactional Bonferroni Mean Operators
  via Strict Triangular Norms and Applications to Multi-Criteria Decision Making*,
  arXiv:2301.01192 (2023) (source licensed under CC BY 4.0).

## Tags

triangular norm, strict t-norm, additive generator, Schweizer-Sklar, Hamacher, Frank, Dombi,
Aczel-Alsina
-/

open Filter Topology
open scoped unitInterval ENNReal

public section

namespace TNorm

/-! ### Helper criteria for real-valued strict generators and inverses -/

private noncomputable def mkRealGenerator (φ : ℝ → ℝ) (x : unitInterval) : ℝ≥0∞ := by
  classical
  exact if (x : ℝ) = 0 then ⊤ else ENNReal.ofReal (φ (x : ℝ))

private lemma mkRealGenerator_def (φ : ℝ → ℝ) (x : unitInterval) [Decidable ((x : ℝ) = 0)] :
    mkRealGenerator φ x = if (x : ℝ) = 0 then ⊤ else ENNReal.ofReal (φ (x : ℝ)) := by
  classical
  split_ifs with h <;> simp [mkRealGenerator, h]

private lemma mkRealGenerator_zero (φ : ℝ → ℝ) : mkRealGenerator φ 0 = ⊤ := by
  classical simp [mkRealGenerator]

private lemma mkRealGenerator_of_pos (φ : ℝ → ℝ) {x : unitInterval} (hx : 0 < x) :
    mkRealGenerator φ x = ENNReal.ofReal (φ (x : ℝ)) := by
  have hx0 : (x : ℝ) ≠ 0 := ne_of_gt hx
  classical simp [mkRealGenerator, hx0]

private lemma symm_pos_of_lt_one {x : unitInterval} (hx : x < 1) : 0 < σ x := by
  change (0 : ℝ) < 1 - (x : ℝ)
  exact sub_pos.mpr hx

private lemma dualStrictGen_of_realFun {τ : unitInterval → ℝ≥0∞} (φ : ℝ → ℝ)
    (hpos : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    {x : unitInterval} (hx : x < 1) :
    dualStrictGen τ x = ENNReal.ofReal (φ (1 - (x : ℝ))) := by
  rw [dualStrictGen_def, hpos (symm_pos_of_lt_one hx), unitInterval.coe_symm_eq]

private lemma isStrictGenerator_of_realFun {τ : unitInterval → ℝ≥0∞} {φ : ℝ → ℝ}
    (h0 : τ 0 = ⊤)
    (hpos : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hanti : ∀ ⦃x y : ℝ⦄, 0 < x → x < y → y ≤ 1 → φ y < φ x)
    (hcont : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ContinuousAt φ x)
    (h1 : φ 1 = 0)
    (htend : Tendsto φ (𝓝[>] 0) atTop) :
    IsStrictGenerator τ := by
  rw [isStrictGenerator_iff]
  refine ⟨?_, ?_, ?_, h0⟩
  · intro x y hxy
    have hy : 0 < y := lt_of_le_of_lt zero_le hxy
    rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
    · rw [show x = 0 from Subtype.ext hx0.symm, h0, hpos hy]
      exact ENNReal.ofReal_lt_top
    · rw [hpos hx, hpos hy]
      have hx_pos : 0 < φ (x : ℝ) := by
        simpa [h1] using hanti hx (lt_of_lt_of_le hxy y.property.2) le_rfl
      exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr (hanti hx hxy y.property.2)
  · rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
    · have hx' : x = 0 := Subtype.ext hx0.symm
      rw [hx', ContinuousAt, h0, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      have hreal : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), 0 < r → (M : ℝ) < φ r :=
        eventually_nhdsWithin_iff.mp (tendsto_def.mp htend _ (Ioi_mem_atTop (M : ℝ)))
      have hsub_cont : ContinuousAt (Subtype.val : unitInterval → ℝ) (0 : unitInterval) :=
        continuous_subtypeVal.continuousAt
      have hev : ∀ᶠ y : unitInterval in 𝓝 (0 : unitInterval),
          0 < (y : ℝ) → (M : ℝ) < φ (y : ℝ) :=
        hsub_cont.eventually hreal
      filter_upwards [hev] with y hy
      rcases eq_or_lt_of_le (unitInterval.nonneg y) with hy0 | hy0
      · rw [show y = 0 from Subtype.ext hy0.symm, h0]
        exact ENNReal.coe_lt_top
      · rw [hpos hy0]
        have hM : (M : ℝ) < φ (y : ℝ) := hy hy0
        simpa using (ENNReal.ofReal_lt_ofReal_iff
          (lt_of_le_of_lt (NNReal.coe_nonneg M) hM)).mpr hM
    · have hcont_aux : ContinuousAt (fun y : unitInterval ↦ ENNReal.ofReal (φ (y : ℝ))) x :=
        ENNReal.continuous_ofReal.continuousAt.comp
          ((hcont (x : ℝ) ⟨hx, x.property.2⟩).comp continuous_subtypeVal.continuousAt)
      refine hcont_aux.congr ?_
      filter_upwards [Ioi_mem_nhds (show (0 : unitInterval) < x from hx)] with y hy
      exact (hpos hy).symm
  · rw [hpos zero_lt_one]
    simp [h1]

private lemma coe_strictGenInv_ofReal_eq {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) {r v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hval : τ ⟨v, hv0, hv1⟩ = ENNReal.ofReal r) :
    (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = v := by
  have h : strictGenInv hτ (ENNReal.ofReal r) = ⟨v, hv0, hv1⟩ := by
    rw [← hval, strictGenInv_apply_gen]
  exact congrArg Subtype.val h

private lemma coe_eq_of_eq_strictGenInv {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x y : unitInterval} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hx : τ x = ENNReal.ofReal r₁) (hy : τ y = ENNReal.ofReal r₂) :
    (ofStrictGenerator τ hτ x y : ℝ) =
      (strictGenInv hτ (ENNReal.ofReal (r₁ + r₂)) : ℝ) := by
  rw [ofStrictGenerator_apply, hx, hy, ENNReal.ofReal_add hr₁ hr₂]

/-! ### Explicit inverses for the product generator -/

/-- Explicit inverse formula for `TNorm.productGenerator` at finite values:
$\tau_{\mathrm{P}}^{-1}(y) = e^{-y}$ for $y \in [0, \infty)$. -/
theorem coe_strictGenInv_productGenerator_of_ne_top {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    (strictGenInv isStrictGenerator_productGenerator y : ℝ) = Real.exp (-y.toReal) := by
  have hv0 : 0 < Real.exp (-y.toReal) := Real.exp_pos _
  have hv1 : Real.exp (-y.toReal) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  let x : unitInterval := ⟨Real.exp (-y.toReal), hv0.le, hv1⟩
  have hx0 : 0 < x := hv0
  have hval : productGenerator x = y := by
    rw [productGenerator_of_pos hx0]
    change ENNReal.ofReal (-Real.log (Real.exp (-y.toReal))) = y
    rw [Real.log_exp, neg_neg, ENNReal.ofReal_toReal hy]
  have h : strictGenInv isStrictGenerator_productGenerator y = x := by
    rw [← hval, strictGenInv_apply_gen]
  exact congrArg Subtype.val h

/-- Explicit dual inverse formula for `TNorm.productGenerator` at finite values:
$\zeta_{\mathrm{P}}^{-1}(y) = 1 - e^{-y}$ for $y \in [0, \infty)$. -/
theorem coe_dualStrictGenInv_productGenerator_of_ne_top {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    (dualStrictGenInv isStrictGenerator_productGenerator y : ℝ) = 1 - Real.exp (-y.toReal) := by
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_productGenerator_of_ne_top hy]

/-- Explicit inverse formula for `TNorm.productGenerator` at embedded nonnegative reals:
$\tau_{\mathrm{P}}^{-1}(r) = e^{-r}$ for $r \ge 0$. -/
theorem coe_strictGenInv_productGenerator_ofReal {r : ℝ} (hr : 0 ≤ r) :
    (strictGenInv isStrictGenerator_productGenerator (ENNReal.ofReal r) : ℝ) = Real.exp (-r) := by
  rw [coe_strictGenInv_productGenerator_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- Explicit dual inverse formula for `TNorm.productGenerator` at embedded nonnegative reals:
$\zeta_{\mathrm{P}}^{-1}(r) = 1 - e^{-r}$ for $r \ge 0$. -/
theorem coe_dualStrictGenInv_productGenerator_ofReal {r : ℝ} (hr : 0 ≤ r) :
    (dualStrictGenInv isStrictGenerator_productGenerator (ENNReal.ofReal r) : ℝ) =
      1 - Real.exp (-r) := by
  rw [coe_dualStrictGenInv_productGenerator_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr]

/-! ### Schweizer--Sklar family ($\gamma < 0$) -/

/-- The Schweizer--Sklar additive generator
$\tau_\gamma^{\mathrm{SS}}(x) = \frac{1 - x^\gamma}{\gamma}$ for $x \in (0, 1]$ and
$\tau_\gamma^{\mathrm{SS}}(0) = \infty$, with parameter $\gamma < 0$. -/
noncomputable def schweizerSklarGenerator (γ : ℝ) (x : unitInterval) : ℝ≥0∞ :=
  mkRealGenerator (fun t ↦ (1 - t ^ γ) / γ) x

/-- Definitional expansion of `TNorm.schweizerSklarGenerator`. -/
lemma schweizerSklarGenerator_def (γ : ℝ) (x : unitInterval) [Decidable ((x : ℝ) = 0)] :
    schweizerSklarGenerator γ x =
      if (x : ℝ) = 0 then ⊤ else ENNReal.ofReal ((1 - (x : ℝ) ^ γ) / γ) :=
  mkRealGenerator_def _ x

/-- Boundary value of the Schweizer--Sklar generator at $0$:
$\tau_\gamma^{\mathrm{SS}}(0) = \infty$. -/
@[simp]
lemma schweizerSklarGenerator_zero (γ : ℝ) : schweizerSklarGenerator γ 0 = ⊤ :=
  mkRealGenerator_zero _

/-- Formula for the Schweizer--Sklar generator on $(0, 1]$:
$\tau_\gamma^{\mathrm{SS}}(x) = \frac{1 - x^\gamma}{\gamma}$. -/
lemma schweizerSklarGenerator_of_pos (γ : ℝ) {x : unitInterval} (hx : 0 < x) :
    schweizerSklarGenerator γ x = ENNReal.ofReal ((1 - (x : ℝ) ^ γ) / γ) :=
  mkRealGenerator_of_pos _ hx

/-- Boundary value of the Schweizer--Sklar generator at $1$:
$\tau_\gamma^{\mathrm{SS}}(1) = 0$. -/
@[simp]
lemma schweizerSklarGenerator_one (γ : ℝ) : schweizerSklarGenerator γ 1 = 0 := by
  rw [schweizerSklarGenerator_of_pos γ zero_lt_one]
  simp

private lemma schweizerSklar_real_nonneg {γ x : ℝ} (hγ : γ < 0) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ (1 - x ^ γ) / γ := by
  have hpow : 1 ≤ x ^ γ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 hγ.le
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hpow) hγ.le

/-- For every $\gamma < 0$, `TNorm.schweizerSklarGenerator γ` is a strict generator. -/
theorem isStrictGenerator_schweizerSklarGenerator {γ : ℝ} (hγ : γ < 0) :
    IsStrictGenerator (schweizerSklarGenerator γ) := by
  refine isStrictGenerator_of_realFun (φ := fun x ↦ (1 - x ^ γ) / γ)
    (schweizerSklarGenerator_zero γ) (fun hx ↦ schweizerSklarGenerator_of_pos γ hx) ?_ ?_ ?_ ?_
  · intro x y hx hxy _
    have hpow : y ^ γ < x ^ γ := Real.rpow_lt_rpow_of_neg hx hxy hγ
    exact (div_lt_div_right_of_neg hγ).mpr (by linarith)
  · intro x hx
    exact (continuousAt_const.sub (Real.continuousAt_rpow_const x γ (.inl hx.1.ne'))).div_const γ
  · simp
  · have hpow : Tendsto (fun x : ℝ ↦ x ^ γ) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero hγ
    have hsub : Tendsto (fun x : ℝ ↦ x ^ γ + (-1)) (𝓝[>] 0) atTop :=
      Filter.tendsto_atTop_add_const_right _ (-1) hpow
    have hlin : Tendsto (fun x : ℝ ↦ (x ^ γ + (-1)) * (-γ)⁻¹) (𝓝[>] 0) atTop :=
      hsub.atTop_mul_const (inv_pos.mpr (neg_pos.mpr hγ))
    refine hlin.congr fun x ↦ ?_
    have hγne : γ ≠ 0 := hγ.ne
    field_simp
    ring

/-- The Schweizer--Sklar strict triangular norm $T_\gamma^{\mathrm{SS}}$ for $\gamma < 0$. -/
noncomputable def schweizerSklar (γ : ℝ) (hγ : γ < 0) : TNorm :=
  ofStrictGenerator (schweizerSklarGenerator γ) (isStrictGenerator_schweizerSklarGenerator hγ)

/-- Definitional expansion of `TNorm.schweizerSklar`. -/
lemma schweizerSklar_def (γ : ℝ) (hγ : γ < 0) :
    schweizerSklar γ hγ =
      ofStrictGenerator (schweizerSklarGenerator γ)
        (isStrictGenerator_schweizerSklarGenerator hγ) := by rfl

/-- Evaluation of `TNorm.schweizerSklar` via its generator inverse. -/
@[simp]
lemma schweizerSklar_apply (γ : ℝ) (hγ : γ < 0) (x y : unitInterval) :
    schweizerSklar γ hγ x y =
      strictGenInv (isStrictGenerator_schweizerSklarGenerator hγ)
        (schweizerSklarGenerator γ x + schweizerSklarGenerator γ y) := by
  rw [schweizerSklar_def, ofStrictGenerator_apply]

/-- Every Schweizer--Sklar t-norm ($\gamma < 0$) is strict. -/
theorem isStrict_schweizerSklar {γ : ℝ} (hγ : γ < 0) : (schweizerSklar γ hγ).IsStrict :=
  isStrict_ofStrictGenerator _ (isStrictGenerator_schweizerSklarGenerator hγ)

/-- `TNorm.schweizerSklarGenerator γ` is an additive generator of `TNorm.schweizerSklar γ hγ`. -/
theorem isAdditiveGenerator_schweizerSklar {γ : ℝ} (hγ : γ < 0) :
    (schweizerSklar γ hγ).IsAdditiveGenerator (schweizerSklarGenerator γ) :=
  isAdditiveGenerator_ofStrictGenerator _ (isStrictGenerator_schweizerSklarGenerator hγ)

/-- Explicit inverse formula for the Schweizer--Sklar generator on nonnegative reals:
$(\tau_\gamma^{\mathrm{SS}})^{-1}(r) = (1 - \gamma r)^{1/\gamma}$ for $r \ge 0$. -/
theorem coe_strictGenInv_schweizerSklarGenerator_ofReal {γ : ℝ} (hγ : γ < 0) {r : ℝ}
    (hr : 0 ≤ r) :
    (strictGenInv (isStrictGenerator_schweizerSklarGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      (1 - γ * r) ^ (1 / γ) := by
  have hbase : 1 ≤ 1 - γ * r := by nlinarith
  have hbase_pos : 0 < 1 - γ * r := lt_of_lt_of_le zero_lt_one hbase
  have hv0 : 0 < (1 - γ * r) ^ (1 / γ) := Real.rpow_pos_of_pos hbase_pos _
  have hv1 : (1 - γ * r) ^ (1 / γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hbase (one_div_nonpos.mpr hγ.le)
  refine coe_strictGenInv_ofReal_eq (isStrictGenerator_schweizerSklarGenerator hγ) hv0.le hv1 ?_
  rw [schweizerSklarGenerator_of_pos γ hv0]
  congr 1
  dsimp only
  rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hγ.ne, Real.rpow_one]
  have hγne : γ ≠ 0 := hγ.ne
  field_simp
  ring

/-- Explicit dual inverse formula for the Schweizer--Sklar generator on nonnegative reals:
$(\zeta_\gamma^{\mathrm{SS}})^{-1}(r) = 1 - (1 - \gamma r)^{1/\gamma}$ for $r \ge 0$. -/
theorem coe_dualStrictGenInv_schweizerSklarGenerator_ofReal {γ : ℝ} (hγ : γ < 0) {r : ℝ}
    (hr : 0 ≤ r) :
    (dualStrictGenInv (isStrictGenerator_schweizerSklarGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      1 - (1 - γ * r) ^ (1 / γ) := by
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_schweizerSklarGenerator_ofReal hγ hr]

/-- Explicit formula for the dual Schweizer--Sklar generator on $[0, 1)$:
$\zeta_\gamma^{\mathrm{SS}}(x) = \frac{1 - (1 - x)^\gamma}{\gamma}$. -/
lemma dualStrictGen_schweizerSklarGenerator_of_lt_one (γ : ℝ) {x : unitInterval} (hx : x < 1) :
    dualStrictGen (schweizerSklarGenerator γ) x =
      ENNReal.ofReal ((1 - (1 - (x : ℝ)) ^ γ) / γ) :=
  dualStrictGen_of_realFun (fun t ↦ (1 - t ^ γ) / γ) (schweizerSklarGenerator_of_pos γ) hx

/-- Closed-form binary formula for the Schweizer--Sklar t-norm on $(0, 1]^2$:
$T_\gamma^{\mathrm{SS}}(x, y) = (x^\gamma + y^\gamma - 1)^{1/\gamma}$. -/
theorem coe_schweizerSklar_of_pos {γ : ℝ} (hγ : γ < 0) {x y : unitInterval}
    (hx : 0 < x) (hy : 0 < y) :
    (schweizerSklar γ hγ x y : ℝ) = ((x : ℝ) ^ γ + (y : ℝ) ^ γ - 1) ^ (1 / γ) := by
  have hrx : 0 ≤ (1 - (x : ℝ) ^ γ) / γ := schweizerSklar_real_nonneg hγ hx x.property.2
  have hry : 0 ≤ (1 - (y : ℝ) ^ γ) / γ := schweizerSklar_real_nonneg hγ hy y.property.2
  rw [schweizerSklar_def,
    coe_eq_of_eq_strictGenInv (isStrictGenerator_schweizerSklarGenerator hγ) hrx hry
      (schweizerSklarGenerator_of_pos γ hx) (schweizerSklarGenerator_of_pos γ hy),
    coe_strictGenInv_schweizerSklarGenerator_ofReal hγ (add_nonneg hrx hry)]
  have hγne : γ ≠ 0 := hγ.ne
  congr 1
  field_simp
  ring

/-! ### Parametric Hamacher family ($\gamma > 0$) -/

/-- The parametric Hamacher additive generator
$\tau_\gamma^{\mathrm{H}}(x) = \ln\!\bigl(\frac{\gamma}{x} + 1 - \gamma\bigr)$ for
$x \in (0, 1]$ and $\tau_\gamma^{\mathrm{H}}(0) = \infty$, with parameter $\gamma > 0$. -/
noncomputable def hamacherParamGenerator (γ : ℝ) (x : unitInterval) : ℝ≥0∞ :=
  mkRealGenerator (fun t ↦ Real.log (γ / t + 1 - γ)) x

/-- Definitional expansion of `TNorm.hamacherParamGenerator`. -/
lemma hamacherParamGenerator_def (γ : ℝ) (x : unitInterval) [Decidable ((x : ℝ) = 0)] :
    hamacherParamGenerator γ x =
      if (x : ℝ) = 0 then ⊤ else ENNReal.ofReal (Real.log (γ / (x : ℝ) + 1 - γ)) :=
  mkRealGenerator_def _ x

/-- Boundary value of the parametric Hamacher generator at $0$:
$\tau_\gamma^{\mathrm{H}}(0) = \infty$. -/
@[simp]
lemma hamacherParamGenerator_zero (γ : ℝ) : hamacherParamGenerator γ 0 = ⊤ :=
  mkRealGenerator_zero _

/-- Formula for the parametric Hamacher generator on $(0, 1]$:
$\tau_\gamma^{\mathrm{H}}(x) = \ln(\gamma / x + 1 - \gamma)$. -/
lemma hamacherParamGenerator_of_pos (γ : ℝ) {x : unitInterval} (hx : 0 < x) :
    hamacherParamGenerator γ x = ENNReal.ofReal (Real.log (γ / (x : ℝ) + 1 - γ)) :=
  mkRealGenerator_of_pos _ hx

/-- Boundary value of the parametric Hamacher generator at $1$:
$\tau_\gamma^{\mathrm{H}}(1) = 0$. -/
@[simp]
lemma hamacherParamGenerator_one (γ : ℝ) : hamacherParamGenerator γ 1 = 0 := by
  rw [hamacherParamGenerator_of_pos γ zero_lt_one]
  simp

private lemma one_le_hamacherArg {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ γ / x + 1 - γ := by
  have hge : γ ≤ γ / x := (le_div_iff₀ hx0).mpr (mul_le_of_le_one_right hγ.le hx1)
  linarith

/-- For every $\gamma > 0$, `TNorm.hamacherParamGenerator γ` is a strict generator. -/
theorem isStrictGenerator_hamacherParamGenerator {γ : ℝ} (hγ : 0 < γ) :
    IsStrictGenerator (hamacherParamGenerator γ) := by
  refine isStrictGenerator_of_realFun (φ := fun x ↦ Real.log (γ / x + 1 - γ))
    (hamacherParamGenerator_zero γ) (fun hx ↦ hamacherParamGenerator_of_pos γ hx) ?_ ?_ ?_ ?_
  · intro x y hx hxy hy1
    have hy0 : 0 < y := hx.trans hxy
    have harg : 0 < γ / y + 1 - γ := lt_of_lt_of_le zero_lt_one (one_le_hamacherArg hγ hy0 hy1)
    have hlt : γ / y + 1 - γ < γ / x + 1 - γ := by
      have hdiv : γ / y < γ / x := div_lt_div_of_pos_left hγ hx hxy
      linarith
    exact Real.log_lt_log harg hlt
  · intro x hx
    have harg : γ / x + 1 - γ ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_hamacherArg hγ hx.1 hx.2)).ne'
    have hcont1 : ContinuousAt (fun t : ℝ ↦ γ / t + 1 - γ) x :=
      ((continuousAt_const.div continuousAt_id hx.1.ne').add continuousAt_const).sub
        continuousAt_const
    exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log harg) hcont1
  · simp
  · have harg : Tendsto (fun x : ℝ ↦ γ / x + 1 - γ) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ γ * x⁻¹) (𝓝[>] 0) atTop :=
        Filter.Tendsto.const_mul_atTop hγ tendsto_inv_nhdsGT_zero
      have h2 : Tendsto (fun x : ℝ ↦ γ * x⁻¹ + (1 - γ)) (𝓝[>] 0) atTop :=
        Filter.tendsto_atTop_add_const_right _ (1 - γ) h1
      refine h2.congr fun x ↦ ?_
      rw [div_eq_mul_inv]
      ring
    exact Real.tendsto_log_atTop.comp harg

/-- The parametric Hamacher strict triangular norm $T_\gamma^{\mathrm{H}}$ for $\gamma > 0$. -/
noncomputable def hamacherParam (γ : ℝ) (hγ : 0 < γ) : TNorm :=
  ofStrictGenerator (hamacherParamGenerator γ) (isStrictGenerator_hamacherParamGenerator hγ)

/-- Definitional expansion of `TNorm.hamacherParam`. -/
lemma hamacherParam_def (γ : ℝ) (hγ : 0 < γ) :
    hamacherParam γ hγ =
      ofStrictGenerator (hamacherParamGenerator γ)
        (isStrictGenerator_hamacherParamGenerator hγ) := by rfl

/-- Evaluation of `TNorm.hamacherParam` via its generator inverse. -/
@[simp]
lemma hamacherParam_apply (γ : ℝ) (hγ : 0 < γ) (x y : unitInterval) :
    hamacherParam γ hγ x y =
      strictGenInv (isStrictGenerator_hamacherParamGenerator hγ)
        (hamacherParamGenerator γ x + hamacherParamGenerator γ y) := by
  rw [hamacherParam_def, ofStrictGenerator_apply]

/-- Every parametric Hamacher t-norm ($\gamma > 0$) is strict. -/
theorem isStrict_hamacherParam {γ : ℝ} (hγ : 0 < γ) : (hamacherParam γ hγ).IsStrict :=
  isStrict_ofStrictGenerator _ (isStrictGenerator_hamacherParamGenerator hγ)

/-- `TNorm.hamacherParamGenerator γ` is an additive generator of `TNorm.hamacherParam γ hγ`. -/
theorem isAdditiveGenerator_hamacherParam {γ : ℝ} (hγ : 0 < γ) :
    (hamacherParam γ hγ).IsAdditiveGenerator (hamacherParamGenerator γ) :=
  isAdditiveGenerator_ofStrictGenerator _ (isStrictGenerator_hamacherParamGenerator hγ)

/-- Explicit inverse formula for the parametric Hamacher generator on nonnegative reals:
$(\tau_\gamma^{\mathrm{H}})^{-1}(r) = \frac{\gamma}{e^r + \gamma - 1}$ for $r \ge 0$. -/
theorem coe_strictGenInv_hamacherParamGenerator_ofReal {γ : ℝ} (hγ : 0 < γ) {r : ℝ}
    (hr : 0 ≤ r) :
    (strictGenInv (isStrictGenerator_hamacherParamGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      γ / (Real.exp r + γ - 1) := by
  have hexp : 1 ≤ Real.exp r := Real.one_le_exp hr
  have hden : γ ≤ Real.exp r + γ - 1 := by linarith
  have hden_pos : 0 < Real.exp r + γ - 1 := lt_of_lt_of_le hγ hden
  have hv0 : 0 < γ / (Real.exp r + γ - 1) := div_pos hγ hden_pos
  have hv1 : γ / (Real.exp r + γ - 1) ≤ 1 := (div_le_one hden_pos).mpr hden
  refine coe_strictGenInv_ofReal_eq (isStrictGenerator_hamacherParamGenerator hγ) hv0.le hv1 ?_
  rw [hamacherParamGenerator_of_pos γ hv0]
  congr 1
  have hγne : γ ≠ 0 := hγ.ne'
  have harg : γ / (γ / (Real.exp r + γ - 1)) + 1 - γ = Real.exp r := by
    field_simp
    ring
  dsimp only
  rw [harg, Real.log_exp]

/-- Explicit dual inverse formula for the parametric Hamacher generator on nonnegative reals:
$(\zeta_\gamma^{\mathrm{H}})^{-1}(r) = 1 - \frac{\gamma}{e^r + \gamma - 1}$ for $r \ge 0$. -/
theorem coe_dualStrictGenInv_hamacherParamGenerator_ofReal {γ : ℝ} (hγ : 0 < γ) {r : ℝ}
    (hr : 0 ≤ r) :
    (dualStrictGenInv (isStrictGenerator_hamacherParamGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      1 - γ / (Real.exp r + γ - 1) := by
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_hamacherParamGenerator_ofReal hγ hr]

/-- Explicit formula for the dual parametric Hamacher generator on $[0, 1)$:
$\zeta_\gamma^{\mathrm{H}}(x) = \ln(\gamma / (1 - x) + 1 - \gamma)$. -/
lemma dualStrictGen_hamacherParamGenerator_of_lt_one (γ : ℝ) {x : unitInterval} (hx : x < 1) :
    dualStrictGen (hamacherParamGenerator γ) x =
      ENNReal.ofReal (Real.log (γ / (1 - (x : ℝ)) + 1 - γ)) :=
  dualStrictGen_of_realFun (fun t ↦ Real.log (γ / t + 1 - γ)) (hamacherParamGenerator_of_pos γ) hx

/-- Closed-form binary formula for the parametric Hamacher t-norm on $(0, 1]^2$:
$T_\gamma^{\mathrm{H}}(x, y) = \frac{xy}{\gamma + (1 - \gamma)(x + y - xy)}$. -/
theorem coe_hamacherParam_of_pos {γ : ℝ} (hγ : 0 < γ) {x y : unitInterval}
    (hx : 0 < x) (hy : 0 < y) :
    (hamacherParam γ hγ x y : ℝ) =
      (x : ℝ) * (y : ℝ) / (γ + (1 - γ) * ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ))) := by
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hax : 1 ≤ γ / (x : ℝ) + 1 - γ := one_le_hamacherArg hγ hx0 x.property.2
  have hay : 1 ≤ γ / (y : ℝ) + 1 - γ := one_le_hamacherArg hγ hy0 y.property.2
  have hrx : 0 ≤ Real.log (γ / (x : ℝ) + 1 - γ) := Real.log_nonneg hax
  have hry : 0 ≤ Real.log (γ / (y : ℝ) + 1 - γ) := Real.log_nonneg hay
  rw [hamacherParam_def,
    coe_eq_of_eq_strictGenInv (isStrictGenerator_hamacherParamGenerator hγ) hrx hry
      (hamacherParamGenerator_of_pos γ hx) (hamacherParamGenerator_of_pos γ hy),
    coe_strictGenInv_hamacherParamGenerator_ofReal hγ (add_nonneg hrx hry),
    Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hax),
    Real.exp_log (lt_of_lt_of_le zero_lt_one hay)]
  have hxne : (x : ℝ) ≠ 0 := hx0.ne'
  have hyne : (y : ℝ) ≠ 0 := hy0.ne'
  have hprod_eq :
      (γ / (x : ℝ) + 1 - γ) * (γ / (y : ℝ) + 1 - γ) + γ - 1 =
        γ * (γ + (1 - γ) * ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ))) /
          ((x : ℝ) * (y : ℝ)) := by
    field_simp
    ring
  have hden2 : γ + (1 - γ) * ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) ≠ 0 := by
    have hxy_pos : 0 < (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) :=
      hamacherDenom_pos fun ⟨hx', _⟩ ↦ hx.ne' hx'
    have hxy_le : (x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ) ≤ 1 := hamacherDenom_le_one x y
    have h1 : 0 ≤ γ * (1 - ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ))) :=
      mul_nonneg hγ.le (sub_nonneg.mpr hxy_le)
    linarith
  have hγne : γ ≠ 0 := hγ.ne'
  rw [hprod_eq]
  field_simp

private lemma hamacherParamGenerator_one_param : hamacherParamGenerator 1 = productGenerator := by
  ext x
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
  · rw [show x = 0 from Subtype.ext hx0.symm, hamacherParamGenerator_zero, productGenerator_zero]
  · rw [hamacherParamGenerator_of_pos 1 hx, productGenerator_of_pos hx]
    simp

/-- At $\gamma = 1$, the parametric Hamacher t-norm reduces to the product t-norm:
$T_1^{\mathrm{H}} = T_{\mathrm{P}}$. -/
theorem hamacherParam_one : hamacherParam 1 one_pos = product := by
  refine TNorm.ext fun x y ↦ ?_
  have hrep := (isAdditiveGenerator_iff.mp isAdditiveGenerator_product).2.2.2.2 x y
  apply isStrictGenerator_productGenerator.strictAnti.injective
  rw [hamacherParam_apply, ← hamacherParamGenerator_one_param,
    apply_strictGenInv (isStrictGenerator_hamacherParamGenerator one_pos),
    hamacherParamGenerator_one_param, hrep,
    ← strictGenInv_eq_unitPseudoInverse isStrictGenerator_productGenerator,
    apply_strictGenInv isStrictGenerator_productGenerator]

/-! ### Frank family ($\gamma > 0$, $\gamma \ne 1$) -/

/-- The Frank additive generator
$\tau_\gamma^{\mathrm{F}}(x) = \ln\!\bigl(\frac{\gamma - 1}{\gamma^x - 1}\bigr)$ for $x \in (0, 1]$
and $\tau_\gamma^{\mathrm{F}}(0) = \infty$, with parameters $\gamma > 0$ and $\gamma \ne 1$. -/
noncomputable def frankGenerator (γ : ℝ) (x : unitInterval) : ℝ≥0∞ :=
  mkRealGenerator (fun t ↦ Real.log ((γ - 1) / (γ ^ t - 1))) x

/-- Definitional expansion of `TNorm.frankGenerator`. -/
lemma frankGenerator_def (γ : ℝ) (x : unitInterval) [Decidable ((x : ℝ) = 0)] :
    frankGenerator γ x =
      if (x : ℝ) = 0 then ⊤ else ENNReal.ofReal (Real.log ((γ - 1) / (γ ^ (x : ℝ) - 1))) :=
  mkRealGenerator_def _ x

/-- Boundary value of the Frank generator at $0$: $\tau_\gamma^{\mathrm{F}}(0) = \infty$. -/
@[simp]
lemma frankGenerator_zero (γ : ℝ) : frankGenerator γ 0 = ⊤ :=
  mkRealGenerator_zero _

/-- Formula for the Frank generator on $(0, 1]$:
$\tau_\gamma^{\mathrm{F}}(x) = \ln((\gamma - 1) / (\gamma^x - 1))$. -/
lemma frankGenerator_of_pos (γ : ℝ) {x : unitInterval} (hx : 0 < x) :
    frankGenerator γ x = ENNReal.ofReal (Real.log ((γ - 1) / (γ ^ (x : ℝ) - 1))) :=
  mkRealGenerator_of_pos _ hx

/-- Boundary value of the Frank generator at $1$: $\tau_\gamma^{\mathrm{F}}(1) = 0$. -/
@[simp]
lemma frankGenerator_one (γ : ℝ) : frankGenerator γ 1 = 0 := by
  rw [frankGenerator_of_pos γ zero_lt_one]
  simp

private lemma frank_rpow_ne_one {γ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (hx : 0 < x) :
    γ ^ x ≠ 1 := by
  rcases lt_or_gt_of_ne hγ1 with hlt | hgt
  · exact (Real.rpow_lt_one hγ0.le hlt hx).ne
  · exact (Real.one_lt_rpow hgt hx).ne'

private lemma div_sub_one_eq (a b : ℝ) : (a - 1) / (b - 1) = (1 - a) / (1 - b) := by
  rw [← neg_sub 1 a, ← neg_sub 1 b, neg_div_neg_eq]

private lemma one_le_frankArg {γ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) : 1 ≤ (γ - 1) / (γ ^ x - 1) := by
  rcases lt_or_gt_of_ne hγ1 with hlt | hgt
  · have h1 : γ ^ x < 1 := Real.rpow_lt_one hγ0.le hlt hx0
    have h2 : γ ≤ γ ^ x := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hγ0 hlt.le hx1
    have hpos : 0 < 1 - γ ^ x := sub_pos.mpr h1
    rw [div_sub_one_eq]
    exact (one_le_div hpos).mpr (by linarith)
  · have h1 : 1 < γ ^ x := Real.one_lt_rpow hgt hx0
    have h2 : γ ^ x ≤ γ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hx1
    have hpos : 0 < γ ^ x - 1 := sub_pos.mpr h1
    exact (one_le_div hpos).mpr (by linarith)

/-- For all $\gamma > 0$ with $\gamma \ne 1$, `TNorm.frankGenerator γ` is a strict generator. -/
theorem isStrictGenerator_frankGenerator {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) :
    IsStrictGenerator (frankGenerator γ) := by
  refine isStrictGenerator_of_realFun (φ := fun x ↦ Real.log ((γ - 1) / (γ ^ x - 1)))
    (frankGenerator_zero γ) (fun hx ↦ frankGenerator_of_pos γ hx) ?_ ?_ ?_ ?_
  · intro x y hx hxy hy1
    have hy0 : 0 < y := hx.trans hxy
    have harg : 0 < (γ - 1) / (γ ^ y - 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_frankArg hγ0 hγ1 hy0 hy1)
    have hlt : (γ - 1) / (γ ^ y - 1) < (γ - 1) / (γ ^ x - 1) := by
      rcases lt_or_gt_of_ne hγ1 with hlt1 | hgt1
      · have hx1 : γ ^ x < 1 := Real.rpow_lt_one hγ0.le hlt1 hx
        have hyx : γ ^ y < γ ^ x := Real.rpow_lt_rpow_of_exponent_gt hγ0 hlt1 hxy
        have hax : 0 < 1 - γ ^ x := sub_pos.mpr hx1
        have hc : 0 < 1 - γ := sub_pos.mpr hlt1
        rw [div_sub_one_eq γ (γ ^ y), div_sub_one_eq γ (γ ^ x)]
        exact div_lt_div_of_pos_left hc hax (by linarith)
      · have hx1 : 1 < γ ^ x := Real.one_lt_rpow hgt1 hx
        have hxy' : γ ^ x < γ ^ y := Real.rpow_lt_rpow_of_exponent_lt hgt1 hxy
        have hax : 0 < γ ^ x - 1 := sub_pos.mpr hx1
        have hc : 0 < γ - 1 := sub_pos.mpr hgt1
        exact div_lt_div_of_pos_left hc hax (by linarith)
    exact Real.log_lt_log harg hlt
  · intro x hx
    have hsub_ne : γ ^ x - 1 ≠ 0 := sub_ne_zero.mpr (frank_rpow_ne_one hγ0 hγ1 hx.1)
    have harg_ne : (γ - 1) / (γ ^ x - 1) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_frankArg hγ0 hγ1 hx.1 hx.2)).ne'
    have hcont1 : ContinuousAt (fun t : ℝ ↦ (γ - 1) / (γ ^ t - 1)) x :=
      continuousAt_const.div
        ((Real.continuous_const_rpow hγ0.ne').continuousAt.sub continuousAt_const) hsub_ne
    exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log harg_ne) hcont1
  · simp [sub_ne_zero.mpr hγ1]
  · have harg : Tendsto (fun x : ℝ ↦ (γ - 1) / (γ ^ x - 1)) (𝓝[>] 0) atTop := by
      have hlim0 : Tendsto (fun x : ℝ ↦ γ ^ x) (𝓝[>] 0) (𝓝 1) := by
        simpa [Real.rpow_zero] using
          ((Real.continuous_const_rpow hγ0.ne').continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      rcases lt_or_gt_of_ne hγ1 with hlt1 | hgt1
      · have ht1 : Tendsto (fun x : ℝ ↦ 1 - γ ^ x) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim0
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact sub_pos.mpr (Real.rpow_lt_one hγ0.le hlt1 hx)
        have hmul : Tendsto (fun x : ℝ ↦ (1 - γ) * (1 - γ ^ x)⁻¹) (𝓝[>] 0) atTop :=
          Filter.Tendsto.const_mul_atTop (sub_pos.mpr hlt1) (tendsto_inv_nhdsGT_zero.comp ht1)
        refine hmul.congr fun x ↦ ?_
        rw [← div_eq_mul_inv, div_sub_one_eq]
      · have ht1 : Tendsto (fun x : ℝ ↦ γ ^ x - 1) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using hlim0.sub (tendsto_const_nhds (x := (1 : ℝ)))
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact sub_pos.mpr (Real.one_lt_rpow hgt1 hx)
        have hmul : Tendsto (fun x : ℝ ↦ (γ - 1) * (γ ^ x - 1)⁻¹) (𝓝[>] 0) atTop :=
          Filter.Tendsto.const_mul_atTop (sub_pos.mpr hgt1) (tendsto_inv_nhdsGT_zero.comp ht1)
        refine hmul.congr fun x ↦ ?_
        rw [div_eq_mul_inv]
    exact Real.tendsto_log_atTop.comp harg

/-- The Frank strict triangular norm $T_\gamma^{\mathrm{F}}$ for $\gamma > 0$, $\gamma \ne 1$. -/
noncomputable def frank (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) : TNorm :=
  ofStrictGenerator (frankGenerator γ) (isStrictGenerator_frankGenerator hγ0 hγ1)

/-- Definitional expansion of `TNorm.frank`. -/
lemma frank_def (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) :
    frank γ hγ0 hγ1 =
      ofStrictGenerator (frankGenerator γ) (isStrictGenerator_frankGenerator hγ0 hγ1) := by rfl

/-- Evaluation of `TNorm.frank` via its generator inverse. -/
@[simp]
lemma frank_apply (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (x y : unitInterval) :
    frank γ hγ0 hγ1 x y =
      strictGenInv (isStrictGenerator_frankGenerator hγ0 hγ1)
        (frankGenerator γ x + frankGenerator γ y) := by
  rw [frank_def, ofStrictGenerator_apply]

/-- Every Frank t-norm ($\gamma > 0$, $\gamma \ne 1$) is strict. -/
theorem isStrict_frank {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) : (frank γ hγ0 hγ1).IsStrict :=
  isStrict_ofStrictGenerator _ (isStrictGenerator_frankGenerator hγ0 hγ1)

/-- `TNorm.frankGenerator γ` is an additive generator of `TNorm.frank γ hγ0 hγ1`. -/
theorem isAdditiveGenerator_frank {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) :
    (frank γ hγ0 hγ1).IsAdditiveGenerator (frankGenerator γ) :=
  isAdditiveGenerator_ofStrictGenerator _ (isStrictGenerator_frankGenerator hγ0 hγ1)

/-- Explicit inverse formula for the Frank generator on nonnegative reals:
$(\tau_\gamma^{\mathrm{F}})^{-1}(r) = \log_\gamma\bigl(\frac{\gamma - 1}{e^r} + 1\bigr)$
for $r \ge 0$. -/
theorem coe_strictGenInv_frankGenerator_ofReal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    (strictGenInv (isStrictGenerator_frankGenerator hγ0 hγ1) (ENNReal.ofReal r) : ℝ) =
      Real.logb γ ((γ - 1) / Real.exp r + 1) := by
  set u : ℝ := (γ - 1) / Real.exp r + 1
  have hu_eq : u = 1 - (1 - γ) / Real.exp r := by dsimp [u]; ring
  have hexp : 1 ≤ Real.exp r := Real.one_le_exp hr
  have hexp_pos : 0 < Real.exp r := Real.exp_pos r
  have ⟨hu_pos, hv0, hv1⟩ : 0 < u ∧ 0 < Real.logb γ u ∧ Real.logb γ u ≤ 1 := by
    rcases lt_or_gt_of_ne hγ1 with hlt1 | hgt1
    · have hle : (1 - γ) / Real.exp r ≤ 1 - γ := div_le_self (sub_nonneg.mpr hlt1.le) hexp
      have hdiv_pos : 0 < (1 - γ) / Real.exp r := div_pos (sub_pos.mpr hlt1) hexp_pos
      have hu_ge : γ ≤ u := by linarith
      have hu_pos : 0 < u := lt_of_lt_of_le hγ0 hu_ge
      have hu_lt : u < 1 := by linarith
      refine ⟨hu_pos, Real.logb_pos_of_base_lt_one hγ0 hlt1 hu_pos hu_lt, ?_⟩
      rw [Real.logb, div_le_one_of_neg (Real.log_neg hγ0 hlt1)]
      exact Real.log_le_log hγ0 hu_ge
    · have hle : (γ - 1) / Real.exp r ≤ γ - 1 := div_le_self (sub_nonneg.mpr hgt1.le) hexp
      have hdiv_pos : 0 < (γ - 1) / Real.exp r := div_pos (sub_pos.mpr hgt1) hexp_pos
      have hu_gt : 1 < u := by dsimp [u]; linarith
      have hu_pos : 0 < u := zero_lt_one.trans hu_gt
      have hu_le : u ≤ γ := by dsimp [u]; linarith
      refine ⟨hu_pos, Real.logb_pos hgt1 hu_gt, ?_⟩
      rw [Real.logb, div_le_one (Real.log_pos hgt1)]
      exact Real.log_le_log hu_pos hu_le
  refine coe_strictGenInv_ofReal_eq (isStrictGenerator_frankGenerator hγ0 hγ1) hv0.le hv1 ?_
  rw [frankGenerator_of_pos γ hv0]
  congr 1
  dsimp only
  rw [Real.rpow_logb hγ0 hγ1 hu_pos]
  have hγsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  have harg : (γ - 1) / (u - 1) = Real.exp r := by
    dsimp [u]
    rw [add_sub_cancel_right]
    field_simp
  rw [harg, Real.log_exp]

/-- Explicit dual inverse formula for the Frank generator on nonnegative reals:
$(\zeta_\gamma^{\mathrm{F}})^{-1}(r) = 1 - \log_\gamma\bigl(\frac{\gamma - 1}{e^r} + 1\bigr)$
for $r \ge 0$. -/
theorem coe_dualStrictGenInv_frankGenerator_ofReal {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    (dualStrictGenInv (isStrictGenerator_frankGenerator hγ0 hγ1) (ENNReal.ofReal r) : ℝ) =
      1 - Real.logb γ ((γ - 1) / Real.exp r + 1) := by
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_frankGenerator_ofReal hγ0 hγ1 hr]

/-- Explicit formula for the dual Frank generator on $[0, 1)$:
$\zeta_\gamma^{\mathrm{F}}(x) = \ln((\gamma - 1) / (\gamma^{1 - x} - 1))$. -/
lemma dualStrictGen_frankGenerator_of_lt_one (γ : ℝ) {x : unitInterval} (hx : x < 1) :
    dualStrictGen (frankGenerator γ) x =
      ENNReal.ofReal (Real.log ((γ - 1) / (γ ^ (1 - (x : ℝ)) - 1))) :=
  dualStrictGen_of_realFun (fun t ↦ Real.log ((γ - 1) / (γ ^ t - 1))) (frankGenerator_of_pos γ) hx

/-- Closed-form binary formula for the Frank t-norm on $(0, 1]^2$:
$T_\gamma^{\mathrm{F}}(x, y) =
\log_\gamma\bigl(1 + \frac{(\gamma^x - 1)(\gamma^y - 1)}{\gamma - 1}\bigr)$. -/
theorem coe_frank_of_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) {x y : unitInterval}
    (hx : 0 < x) (hy : 0 < y) :
    (frank γ hγ0 hγ1 x y : ℝ) =
      Real.logb γ (1 + ((γ ^ (x : ℝ) - 1) * (γ ^ (y : ℝ) - 1)) / (γ - 1)) := by
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hax : 1 ≤ (γ - 1) / (γ ^ (x : ℝ) - 1) := one_le_frankArg hγ0 hγ1 hx0 x.property.2
  have hay : 1 ≤ (γ - 1) / (γ ^ (y : ℝ) - 1) := one_le_frankArg hγ0 hγ1 hy0 y.property.2
  have hrx : 0 ≤ Real.log ((γ - 1) / (γ ^ (x : ℝ) - 1)) := Real.log_nonneg hax
  have hry : 0 ≤ Real.log ((γ - 1) / (γ ^ (y : ℝ) - 1)) := Real.log_nonneg hay
  rw [frank_def,
    coe_eq_of_eq_strictGenInv (isStrictGenerator_frankGenerator hγ0 hγ1) hrx hry
      (frankGenerator_of_pos γ hx) (frankGenerator_of_pos γ hy),
    coe_strictGenInv_frankGenerator_ofReal hγ0 hγ1 (add_nonneg hrx hry),
    Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hax),
    Real.exp_log (lt_of_lt_of_le zero_lt_one hay)]
  have hγsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  congr 1
  field_simp
  ring

/-! ### Dombi family ($\gamma > 0$) -/

/-- The Dombi additive generator $\tau_\gamma^{\mathrm{D}}(x) = \bigl(\frac{1 - x}{x}\bigr)^\gamma$
for $x \in (0, 1]$ and $\tau_\gamma^{\mathrm{D}}(0) = \infty$, with parameter $\gamma > 0$. -/
noncomputable def dombiGenerator (γ : ℝ) (x : unitInterval) : ℝ≥0∞ :=
  mkRealGenerator (fun t ↦ ((1 - t) / t) ^ γ) x

/-- Definitional expansion of `TNorm.dombiGenerator`. -/
lemma dombiGenerator_def (γ : ℝ) (x : unitInterval) [Decidable ((x : ℝ) = 0)] :
    dombiGenerator γ x =
      if (x : ℝ) = 0 then ⊤ else ENNReal.ofReal (((1 - (x : ℝ)) / (x : ℝ)) ^ γ) :=
  mkRealGenerator_def _ x

/-- Boundary value of the Dombi generator at $0$: $\tau_\gamma^{\mathrm{D}}(0) = \infty$. -/
@[simp]
lemma dombiGenerator_zero (γ : ℝ) : dombiGenerator γ 0 = ⊤ :=
  mkRealGenerator_zero _

/-- Formula for the Dombi generator on $(0, 1]$:
$\tau_\gamma^{\mathrm{D}}(x) = \bigl(\frac{1 - x}{x}\bigr)^\gamma$. -/
lemma dombiGenerator_of_pos (γ : ℝ) {x : unitInterval} (hx : 0 < x) :
    dombiGenerator γ x = ENNReal.ofReal (((1 - (x : ℝ)) / (x : ℝ)) ^ γ) :=
  mkRealGenerator_of_pos _ hx

/-- Boundary value of the Dombi generator at $1$: $\tau_\gamma^{\mathrm{D}}(1) = 0$. -/
@[simp]
lemma dombiGenerator_one {γ : ℝ} (hγ : 0 < γ) : dombiGenerator γ 1 = 0 := by
  rw [dombiGenerator_of_pos γ zero_lt_one]
  simp [Real.zero_rpow hγ.ne']

/-- For every $\gamma > 0$, `TNorm.dombiGenerator γ` is a strict generator. -/
theorem isStrictGenerator_dombiGenerator {γ : ℝ} (hγ : 0 < γ) :
    IsStrictGenerator (dombiGenerator γ) := by
  refine isStrictGenerator_of_realFun (φ := fun x ↦ ((1 - x) / x) ^ γ)
    (dombiGenerator_zero γ) (fun hx ↦ dombiGenerator_of_pos γ hx) ?_ ?_ ?_ ?_
  · intro x y hx hxy hy1
    have hy0 : 0 < y := hx.trans hxy
    have hnonneg : 0 ≤ (1 - y) / y := div_nonneg (sub_nonneg.mpr hy1) hy0.le
    have hdiv : (1 - y) / y < (1 - x) / x := by
      have hinv : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
      have eq1 : (1 - y) / y = y⁻¹ - 1 := by field_simp
      have eq2 : (1 - x) / x = x⁻¹ - 1 := by field_simp
      linarith
    exact Real.rpow_lt_rpow hnonneg hdiv hγ
  · intro x hx
    refine (Real.continuous_rpow_const hγ.le).continuousAt.comp ?_
    exact (continuousAt_const.sub continuousAt_id).div continuousAt_id hx.1.ne'
  · simp [Real.zero_rpow hγ.ne']
  · have harg : Tendsto (fun x : ℝ ↦ (1 - x) / x) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ x⁻¹ + (-1)) (𝓝[>] 0) atTop :=
        Filter.tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hxne : x ≠ 0 := hx.ne'
      field_simp
      ring
    exact (tendsto_rpow_atTop hγ).comp harg

/-- The Dombi strict triangular norm $T_\gamma^{\mathrm{D}}$ for $\gamma > 0$. -/
noncomputable def dombi (γ : ℝ) (hγ : 0 < γ) : TNorm :=
  ofStrictGenerator (dombiGenerator γ) (isStrictGenerator_dombiGenerator hγ)

/-- Definitional expansion of `TNorm.dombi`. -/
lemma dombi_def (γ : ℝ) (hγ : 0 < γ) :
    dombi γ hγ =
      ofStrictGenerator (dombiGenerator γ) (isStrictGenerator_dombiGenerator hγ) := by rfl

/-- Evaluation of `TNorm.dombi` via its generator inverse. -/
@[simp]
lemma dombi_apply (γ : ℝ) (hγ : 0 < γ) (x y : unitInterval) :
    dombi γ hγ x y =
      strictGenInv (isStrictGenerator_dombiGenerator hγ)
        (dombiGenerator γ x + dombiGenerator γ y) := by
  rw [dombi_def, ofStrictGenerator_apply]

/-- Every Dombi t-norm ($\gamma > 0$) is strict. -/
theorem isStrict_dombi {γ : ℝ} (hγ : 0 < γ) : (dombi γ hγ).IsStrict :=
  isStrict_ofStrictGenerator _ (isStrictGenerator_dombiGenerator hγ)

/-- `TNorm.dombiGenerator γ` is an additive generator of `TNorm.dombi γ hγ`. -/
theorem isAdditiveGenerator_dombi {γ : ℝ} (hγ : 0 < γ) :
    (dombi γ hγ).IsAdditiveGenerator (dombiGenerator γ) :=
  isAdditiveGenerator_ofStrictGenerator _ (isStrictGenerator_dombiGenerator hγ)

/-- Explicit inverse formula for the Dombi generator on nonnegative reals:
$(\tau_\gamma^{\mathrm{D}})^{-1}(r) = \frac{1}{1 + r^{1/\gamma}}$ for $r \ge 0$. -/
theorem coe_strictGenInv_dombiGenerator_ofReal {γ : ℝ} (hγ : 0 < γ) {r : ℝ} (hr : 0 ≤ r) :
    (strictGenInv (isStrictGenerator_dombiGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      1 / (1 + r ^ (1 / γ)) := by
  have hrpow : 0 ≤ r ^ (1 / γ) := Real.rpow_nonneg hr _
  have hden : 1 ≤ 1 + r ^ (1 / γ) := by linarith
  have hden_pos : 0 < 1 + r ^ (1 / γ) := lt_of_lt_of_le zero_lt_one hden
  have hv0 : 0 < 1 / (1 + r ^ (1 / γ)) := one_div_pos.mpr hden_pos
  have hv1 : 1 / (1 + r ^ (1 / γ)) ≤ 1 := (div_le_one hden_pos).mpr hden
  refine coe_strictGenInv_ofReal_eq (isStrictGenerator_dombiGenerator hγ) hv0.le hv1 ?_
  rw [dombiGenerator_of_pos γ hv0]
  congr 1
  dsimp only
  have hsub : (1 - 1 / (1 + r ^ (1 / γ))) / (1 / (1 + r ^ (1 / γ))) = r ^ (1 / γ) := by
    field_simp
    ring
  rw [hsub, ← Real.rpow_mul hr, one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- Explicit dual inverse formula for the Dombi generator on nonnegative reals:
$(\zeta_\gamma^{\mathrm{D}})^{-1}(r) = 1 - \frac{1}{1 + r^{1/\gamma}}$ for $r \ge 0$. -/
theorem coe_dualStrictGenInv_dombiGenerator_ofReal {γ : ℝ} (hγ : 0 < γ) {r : ℝ} (hr : 0 ≤ r) :
    (dualStrictGenInv (isStrictGenerator_dombiGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      1 - 1 / (1 + r ^ (1 / γ)) := by
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_dombiGenerator_ofReal hγ hr]

/-- Explicit formula for the dual Dombi generator on $[0, 1)$:
$\zeta_\gamma^{\mathrm{D}}(x) = \bigl(\frac{x}{1 - x}\bigr)^\gamma$. -/
lemma dualStrictGen_dombiGenerator_of_lt_one (γ : ℝ) {x : unitInterval} (hx : x < 1) :
    dualStrictGen (dombiGenerator γ) x =
      ENNReal.ofReal (((x : ℝ) / (1 - (x : ℝ))) ^ γ) := by
  rw [dualStrictGen_of_realFun (fun t ↦ ((1 - t) / t) ^ γ) (dombiGenerator_of_pos γ) hx]
  have hsub : (1 - (1 - (x : ℝ))) / (1 - (x : ℝ)) = (x : ℝ) / (1 - (x : ℝ)) := by ring
  rw [hsub]

/-- Closed-form binary formula for the Dombi t-norm on $(0, 1]^2$:
$T_\gamma^{\mathrm{D}}(x, y) =
\frac{1}{1 + \bigl(((1 - x)/x)^\gamma + ((1 - y)/y)^\gamma\bigr)^{1/\gamma}}$. -/
theorem coe_dombi_of_pos {γ : ℝ} (hγ : 0 < γ) {x y : unitInterval} (hx : 0 < x) (hy : 0 < y) :
    (dombi γ hγ x y : ℝ) =
      1 / (1 + (((1 - (x : ℝ)) / (x : ℝ)) ^ γ +
        ((1 - (y : ℝ)) / (y : ℝ)) ^ γ) ^ (1 / γ)) := by
  have hrx : 0 ≤ ((1 - (x : ℝ)) / (x : ℝ)) ^ γ :=
    Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr x.property.2) (le_of_lt hx)) _
  have hry : 0 ≤ ((1 - (y : ℝ)) / (y : ℝ)) ^ γ :=
    Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr y.property.2) (le_of_lt hy)) _
  rw [dombi_def,
    coe_eq_of_eq_strictGenInv (isStrictGenerator_dombiGenerator hγ) hrx hry
      (dombiGenerator_of_pos γ hx) (dombiGenerator_of_pos γ hy),
    coe_strictGenInv_dombiGenerator_ofReal hγ (add_nonneg hrx hry)]

/-- At $\gamma = 1$, the Dombi t-norm coincides with the Hamacher product t-norm:
$T_1^{\mathrm{D}} = T_{\mathrm{H}}$. -/
theorem dombi_one : dombi 1 one_pos = hamacher := by
  refine TNorm.ext fun x y ↦ ?_
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
  · rw [show x = 0 from Subtype.ext hx0.symm, TNorm.zero_left, TNorm.zero_left]
  rcases eq_or_lt_of_le (unitInterval.nonneg y) with hy0 | hy
  · rw [show y = 0 from Subtype.ext hy0.symm, TNorm.zero_right, TNorm.zero_right]
  rw [← Subtype.coe_inj, coe_dombi_of_pos one_pos hx hy, coe_hamacher_of_pos hx hy]
  have hxne : (x : ℝ) ≠ 0 := ne_of_gt hx
  have hyne : (y : ℝ) ≠ 0 := ne_of_gt hy
  simp only [div_one, Real.rpow_one]
  have hsum :
      1 + ((1 - (x : ℝ)) / (x : ℝ) + (1 - (y : ℝ)) / (y : ℝ)) =
        ((x : ℝ) + (y : ℝ) - (x : ℝ) * (y : ℝ)) / ((x : ℝ) * (y : ℝ)) := by
    field_simp
    ring
  rw [hsum, one_div_div]

/-- The Hamacher product t-norm `TNorm.hamacher` is strict. -/
theorem isStrict_hamacher : hamacher.IsStrict :=
  dombi_one ▸ isStrict_dombi one_pos

/-! ### Aczél--Alsina family ($\gamma > 0$) -/

/-- The Aczél--Alsina additive generator $\tau_\gamma^{\mathrm{AA}}(x) = (-\ln x)^\gamma$ for
$x \in (0, 1]$ and $\tau_\gamma^{\mathrm{AA}}(0) = \infty$, with parameter $\gamma > 0$. -/
noncomputable def aczelAlsinaGenerator (γ : ℝ) (x : unitInterval) : ℝ≥0∞ :=
  mkRealGenerator (fun t ↦ (-Real.log t) ^ γ) x

/-- Definitional expansion of `TNorm.aczelAlsinaGenerator`. -/
lemma aczelAlsinaGenerator_def (γ : ℝ) (x : unitInterval) [Decidable ((x : ℝ) = 0)] :
    aczelAlsinaGenerator γ x =
      if (x : ℝ) = 0 then ⊤ else ENNReal.ofReal ((-Real.log (x : ℝ)) ^ γ) :=
  mkRealGenerator_def _ x

/-- Boundary value of the Aczél--Alsina generator at $0$:
$\tau_\gamma^{\mathrm{AA}}(0) = \infty$. -/
@[simp]
lemma aczelAlsinaGenerator_zero (γ : ℝ) : aczelAlsinaGenerator γ 0 = ⊤ :=
  mkRealGenerator_zero _

/-- Formula for the Aczél--Alsina generator on $(0, 1]$:
$\tau_\gamma^{\mathrm{AA}}(x) = (-\ln x)^\gamma$. -/
lemma aczelAlsinaGenerator_of_pos (γ : ℝ) {x : unitInterval} (hx : 0 < x) :
    aczelAlsinaGenerator γ x = ENNReal.ofReal ((-Real.log (x : ℝ)) ^ γ) :=
  mkRealGenerator_of_pos _ hx

/-- Boundary value of the Aczél--Alsina generator at $1$:
$\tau_\gamma^{\mathrm{AA}}(1) = 0$. -/
@[simp]
lemma aczelAlsinaGenerator_one {γ : ℝ} (hγ : 0 < γ) : aczelAlsinaGenerator γ 1 = 0 := by
  rw [aczelAlsinaGenerator_of_pos γ zero_lt_one]
  simp [Real.zero_rpow hγ.ne']

/-- For every $\gamma > 0$, `TNorm.aczelAlsinaGenerator γ` is a strict generator. -/
theorem isStrictGenerator_aczelAlsinaGenerator {γ : ℝ} (hγ : 0 < γ) :
    IsStrictGenerator (aczelAlsinaGenerator γ) := by
  refine isStrictGenerator_of_realFun (φ := fun x ↦ (-Real.log x) ^ γ)
    (aczelAlsinaGenerator_zero γ) (fun hx ↦ aczelAlsinaGenerator_of_pos γ hx) ?_ ?_ ?_ ?_
  · intro x y hx hxy hy1
    have hy0 : 0 < y := hx.trans hxy
    have hnonneg : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy0.le hy1)
    have hlt : -Real.log y < -Real.log x := neg_lt_neg (Real.log_lt_log hx hxy)
    exact Real.rpow_lt_rpow hnonneg hlt hγ
  · intro x hx
    refine (Real.continuous_rpow_const hγ.le).continuousAt.comp ?_
    exact (Real.continuousAt_log hx.1.ne').neg
  · simp [Real.zero_rpow hγ.ne']
  · exact (tendsto_rpow_atTop hγ).comp
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- Explicit inverse formula for the Aczél--Alsina generator on nonnegative reals:
$(\tau_\gamma^{\mathrm{AA}})^{-1}(r) = \exp(-r^{1/\gamma})$ for $r \ge 0$. -/
theorem coe_strictGenInv_aczelAlsinaGenerator_ofReal {γ : ℝ} (hγ : 0 < γ) {r : ℝ}
    (hr : 0 ≤ r) :
    (strictGenInv (isStrictGenerator_aczelAlsinaGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      Real.exp (-(r ^ (1 / γ))) := by
  have hrpow : 0 ≤ r ^ (1 / γ) := Real.rpow_nonneg hr _
  have hv0 : 0 < Real.exp (-(r ^ (1 / γ))) := Real.exp_pos _
  have hv1 : Real.exp (-(r ^ (1 / γ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hrpow)
  refine coe_strictGenInv_ofReal_eq (isStrictGenerator_aczelAlsinaGenerator hγ) hv0.le hv1 ?_
  rw [aczelAlsinaGenerator_of_pos γ hv0]
  congr 1
  dsimp only
  rw [Real.log_exp, neg_neg, ← Real.rpow_mul hr, one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- Explicit dual inverse formula for the Aczél--Alsina generator on nonnegative reals:
$(\zeta_\gamma^{\mathrm{AA}})^{-1}(r) = 1 - \exp(-r^{1/\gamma})$ for $r \ge 0$. -/
theorem coe_dualStrictGenInv_aczelAlsinaGenerator_ofReal {γ : ℝ} (hγ : 0 < γ) {r : ℝ}
    (hr : 0 ≤ r) :
    (dualStrictGenInv (isStrictGenerator_aczelAlsinaGenerator hγ) (ENNReal.ofReal r) : ℝ) =
      1 - Real.exp (-(r ^ (1 / γ))) := by
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_aczelAlsinaGenerator_ofReal hγ hr]

/-- Explicit formula for the dual Aczél--Alsina generator on $[0, 1)$:
$\zeta_\gamma^{\mathrm{AA}}(x) = (-\ln(1 - x))^\gamma$. -/
lemma dualStrictGen_aczelAlsinaGenerator_of_lt_one (γ : ℝ) {x : unitInterval} (hx : x < 1) :
    dualStrictGen (aczelAlsinaGenerator γ) x =
      ENNReal.ofReal ((-Real.log (1 - (x : ℝ))) ^ γ) :=
  dualStrictGen_of_realFun (fun t ↦ (-Real.log t) ^ γ) (aczelAlsinaGenerator_of_pos γ) hx

/-- The canonical Aczél--Alsina t-norm `TNorm.aczelAlsina γ hγ` coincides with the strict t-norm
generated by `TNorm.aczelAlsinaGenerator γ`. -/
theorem aczelAlsina_eq_ofStrictGenerator (γ : ℝ) (hγ : 0 < γ) :
    aczelAlsina γ hγ =
      ofStrictGenerator (aczelAlsinaGenerator γ)
        (isStrictGenerator_aczelAlsinaGenerator hγ) := by
  refine TNorm.ext fun x y ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · apply Subtype.ext
      have hx0 : 0 < x := lt_of_le_of_ne (unitInterval.nonneg x) (Ne.symm hx)
      have hy0 : 0 < y := lt_of_le_of_ne (unitInterval.nonneg y) (Ne.symm hy)
      have hxR : (0 : ℝ) < x := hx0
      have hyR : (0 : ℝ) < y := hy0
      have hrx : 0 ≤ (-Real.log (x : ℝ)) ^ γ :=
        Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hxR.le x.property.2)) _
      have hry : 0 ≤ (-Real.log (y : ℝ)) ^ γ :=
        Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hyR.le y.property.2)) _
      rw [coe_aczelAlsina_of_ne_zero hγ hx hy,
        abs_of_nonpos (Real.log_nonpos hxR.le x.property.2),
        abs_of_nonpos (Real.log_nonpos hyR.le y.property.2),
        coe_eq_of_eq_strictGenInv (isStrictGenerator_aczelAlsinaGenerator hγ) hrx hry
          (aczelAlsinaGenerator_of_pos γ hx0) (aczelAlsinaGenerator_of_pos γ hy0),
        coe_strictGenInv_aczelAlsinaGenerator_ofReal hγ (add_nonneg hrx hry)]

/-- Every Aczél--Alsina t-norm ($\gamma > 0$) is strict. -/
theorem isStrict_aczelAlsina {γ : ℝ} (hγ : 0 < γ) : (aczelAlsina γ hγ).IsStrict := by
  rw [aczelAlsina_eq_ofStrictGenerator γ hγ]
  exact isStrict_ofStrictGenerator _ (isStrictGenerator_aczelAlsinaGenerator hγ)

/-- `TNorm.aczelAlsinaGenerator γ` is an additive generator of `TNorm.aczelAlsina γ hγ`. -/
theorem isAdditiveGenerator_aczelAlsina {γ : ℝ} (hγ : 0 < γ) :
    (aczelAlsina γ hγ).IsAdditiveGenerator (aczelAlsinaGenerator γ) := by
  rw [aczelAlsina_eq_ofStrictGenerator γ hγ]
  exact isAdditiveGenerator_ofStrictGenerator _ (isStrictGenerator_aczelAlsinaGenerator hγ)

/-- Closed-form binary formula for the Aczél--Alsina t-norm on $(0, 1]^2$:
$T_\gamma^{\mathrm{AA}}(x, y) = \exp\bigl(-((-\ln x)^\gamma + (-\ln y)^\gamma)^{1/\gamma}\bigr)$. -/
theorem coe_aczelAlsina_of_pos {γ : ℝ} (hγ : 0 < γ) {x y : unitInterval}
    (hx : 0 < x) (hy : 0 < y) :
    (aczelAlsina γ hγ x y : ℝ) =
      Real.exp (-(((-Real.log (x : ℝ)) ^ γ + (-Real.log (y : ℝ)) ^ γ) ^ (1 / γ))) := by
  have hxR : (0 : ℝ) < x := hx
  have hyR : (0 : ℝ) < y := hy
  rw [coe_aczelAlsina_of_ne_zero hγ hx.ne' hy.ne',
    abs_of_nonpos (Real.log_nonpos hxR.le x.property.2),
    abs_of_nonpos (Real.log_nonpos hyR.le y.property.2)]

end TNorm

end
