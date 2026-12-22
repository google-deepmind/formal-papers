/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.RingTheory.EuclideanDomain
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Boundary Bridge, Extreme Schur Symbols, Pythagorean Pairs, and Szegő Density

Isometric boundary bridge $H^\infty_b(B(0, 1)) \simeq_{\mathbb{C}} H^\infty(\mathbb{T})$, analytic
Toeplitz operators on `TauCeti.HardySpace`, radial-supremum $H^2$ norm, Boyd / de Leeuw–Rudin
extreme points of $H^\infty_1$, Pythagorean pairs, Helson–Lowdenslager Szegő density, and
non-extremality of rational non-inner Schur functions.

## Main declarations

- Boundary bridge & Toeplitz: `Complex.evalHInftyDisc`, `Complex.hInftyBoundaryEquiv`,
  `DeBrangesRovnyak.analyticToeplitz`, `TauCeti.HardySpace.norm_eq_iSup_sqrt_integral`.
- Extreme points of $H^\infty_1$: `Complex.boundaryDefectNegLogIntegral`,
  `Complex.mem_extremePoints_closedBall_hInfty_iff`,
  `Complex.IsInnerElement.mem_extremePoints_closedBall`,
  `Complex.not_mem_extremePoints_closedBall_of_norm_lt_one`,
  `Complex.norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints`.
- Pythagorean mates, Szegő density, rational symbols: `Complex.IsPythagoreanPair`,
  `Complex.existsUnique_isPythagoreanPair`, `Complex.pythagoreanMate`,
  `Complex.not_mem_extremePoints_of_eval_le_defect`, `Complex.IsRationalHInfty`,
  `Complex.IsRationalHInfty.not_mem_extremePoints_of_not_isInnerElement`.

## Source correspondence

- `Complex.evalHInftyDisc`,
  `Complex.hInftyBoundaryEquiv`, `Complex.norm_hInftyBoundaryEquiv`,
  `Complex.ae_hInftyBoundaryEquiv`, `Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero`,
  `Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff`,
  `Complex.isOuterHardy_toeplitz_hInftyBoundaryEquiv_zero_of_isOuterElement`,
  `DeBrangesRovnyak.analyticToeplitz`, `DeBrangesRovnyak.norm_analyticToeplitz`,
  `DeBrangesRovnyak.diskFunction_analyticToeplitz`,
  `DeBrangesRovnyak.adjoint_analyticToeplitz_reproducingKernel`,
  `TauCeti.HardySpace.norm_eq_iSup_sqrt_integral`.
- `Complex.boundaryDefectNegLogIntegral`,
  `Complex.boundaryDefectNegLogIntegral_lt_top_iff`,
  `Complex.mem_extremePoints_closedBall_hInfty_iff`,
  `Complex.not_mem_extremePoints_closedBall_hInfty_iff`,
  `Complex.IsInnerElement.mem_extremePoints_closedBall`,
  `Complex.not_mem_extremePoints_closedBall_of_norm_lt_one`,
  `Complex.norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints`.
- `Complex.IsPythagoreanPair`,
  `Complex.existsUnique_isPythagoreanPair`, `Complex.pythagoreanMate`,
  `Complex.isPythagoreanPair_pythagoreanMate`, `Complex.eq_pythagoreanMate_of_isPythagoreanPair`,
  `Complex.IsPythagoreanPair.evalHInftyDisc_ne_zero`,
  `Complex.IsPythagoreanPair.adjoint_analyticToeplitz_comp_add_eq_one`,
  `Complex.IsPythagoreanPair.denseRange_analyticToeplitz`,
  `Complex.IsPythagoreanPair.injective_adjoint_analyticToeplitz`.
- `Complex.not_mem_extremePoints_of_eval_le_defect`.
- `Complex.IsRationalHInfty`,
  `Complex.IsRationalHInfty.exists_coprime_ne_zero_closedBall`,
  `Complex.IsRationalHInfty.not_mem_extremePoints_of_not_isInnerElement`.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProduct InnerProductSpace NNReal Polynomial

/-! ### Point evaluation and the $H^\infty(\mathbb{D}) \simeq H^\infty(\mathbb{T})$ bridge -/

namespace Complex

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)
private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith
private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)
private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  unfold radialSeq
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_two
private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

/-- Point evaluation $b(z)$ of $b \in H^\infty_b(B(0, 1))$ extended by zero outside $B(0, 1)$. -/
noncomputable def evalHInftyDisc (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) : ℂ :=
  bcfZeroExtend b.val z
/-- Explicit formula for `Complex.evalHInftyDisc`. -/
theorem evalHInftyDisc_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    evalHInftyDisc b z = bcfZeroExtend b.val z := by rfl
@[simp] theorem evalHInftyDisc_zero (z : ℂ) :
    evalHInftyDisc (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) z = 0 := by
  by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [evalHInftyDisc_def, hz]
@[simp] theorem evalHInftyDisc_one_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    evalHInftyDisc (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) z = 1 := bcfZeroExtend_one_of_mem hz
@[simp] theorem evalHInftyDisc_add (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    evalHInftyDisc (a + b) z = evalHInftyDisc a z + evalHInftyDisc b z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact bcfZeroExtend_add_of_mem a b hz
  · simp [evalHInftyDisc_def, hz]
@[simp] theorem evalHInftyDisc_sub (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    evalHInftyDisc (a - b) z = evalHInftyDisc a z - evalHInftyDisc b z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [evalHInftyDisc_def, hz]
@[simp] theorem evalHInftyDisc_mul_of_mem (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    evalHInftyDisc (a * b) z = evalHInftyDisc a z * evalHInftyDisc b z :=
  bcfZeroExtend_mul_of_mem a b hz
@[simp] theorem evalHInftyDisc_smul (c : ℂ) (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    evalHInftyDisc (c • b) z = c * evalHInftyDisc b z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact bcfZeroExtend_smul_of_mem c b hz
  · simp [evalHInftyDisc_def, hz]
@[simp] theorem evalHInftyDisc_hInftyCoord_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    evalHInftyDisc hInftyCoord z = z := bcfZeroExtend_hInftyCoord_of_mem hz
/-- For every $b \in H^\infty_b(B(0, 1))$, `evalHInftyDisc b` is holomorphic on $B(0, 1)$. -/
@[simp] theorem differentiableOn_evalHInftyDisc (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (evalHInftyDisc b) (ball (0 : ℂ) 1) := b.property
/-- Pointwise modulus bound $\|b(z)\| \le \|b\|$ for `Complex.evalHInftyDisc`. -/
theorem norm_evalHInftyDisc_le (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    ‖evalHInftyDisc b z‖ ≤ ‖b‖ := norm_bcfZeroExtend_le_norm b z

private lemma memLp_radialBoundaryValue (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    MemLp (radialBoundaryValue b) ∞ μT :=
  memLp_top_of_bound (haar_vol ▸ (integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable)
    ‖b‖ (Eventually.of_forall (norm_radialBoundaryValue_le_norm b))
private def hInftyToLp (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : LinfT :=
  (memLp_radialBoundaryValue b).toLp (radialBoundaryValue b)
private lemma hInftyToLp_mem_and_diskFunction (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyToLp b ∈ TauCeti.hardyMultiplierAlgebra ∧ ∀ w ∈ ball (0 : ℂ) 1,
      (TauCeti.toeplitz (hInftyToLp b) (TauCeti.hardyBasis 0)).diskFunction w =
        evalHInftyDisc b w :=
  TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (differentiableOn_evalHInftyDisc b) (fun w _ ↦ norm_evalHInftyDisc_le b w)
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := hInftyToLp b) <| by
      have hfatou : ∀ᵐ t ∂μT, ∃ L : ℂ, HasRadialBoundaryLimitAt b t L :=
        haar_vol ▸ fatouRadialLimitProperty b
      filter_upwards [hfatou, (memLp_radialBoundaryValue b).coeFn_toLp] with t ⟨L, hL⟩ ha
      rw [show hInftyToLp b t = radialBoundaryValue b t from ha, hL.radialBoundaryValue_eq]
      exact (hasRadialBoundaryLimitAt_iff.mp hL).comp tendsto_radialSeq_nhdsLT
private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ TauCeti.hardyMultiplierAlgebra)
    (f : TauCeti.HardySpace) :
    TauCeti.toeplitz (a * b) f = TauCeti.toeplitz a (TauCeti.toeplitz b f) := by
  rw [← ContinuousLinearMap.comp_apply,
    TauCeti.toeplitz_comp_of_analytic a b ((TauCeti.mem_hardyMultiplierAlgebra_iff b).mp hb)]

/-- Canonical isometric $\mathbb{C}$-algebra equivalence
$H^\infty_b(B(0, 1)) \simeq_{\mathbb{C}} H^\infty(\mathbb{T})$ identifying a bounded holomorphic
function on the unit disc with its radial boundary multiplier in `TauCeti.hardyMultiplierAlgebra`.
-/
noncomputable def hInftyBoundaryEquiv :
    HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] TauCeti.hardyMultiplierAlgebra where
  toFun b := ⟨hInftyToLp b, (hInftyToLp_mem_and_diskFunction b).1⟩
  invFun a := toHInftyBanachAlg
    ⟨(TauCeti.toeplitz a.val (TauCeti.hardyBasis 0)).differentiableOn_diskFunction, ‖a.val‖,
      norm_nonneg a.val, fun _ hw ↦ TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le
          a.property hw⟩
  left_inv b := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
    change (TauCeti.toeplitz (hInftyToLp b) (TauCeti.hardyBasis 0)).diskFunction z.val = b.val z
    rw [(hInftyToLp_mem_and_diskFunction b).2 z.val z.property, evalHInftyDisc_def,
      bcfZeroExtend_of_mem b.val z.property]
  right_inv a := Subtype.ext <| TauCeti.eq_of_eqOn_diskFunction_toeplitz
    (hInftyToLp_mem_and_diskFunction _).1 a.property fun w hw ↦ by
      rw [(hInftyToLp_mem_and_diskFunction _).2 w hw, evalHInftyDisc_def,
        bcfZeroExtend_of_mem _ hw]; rfl
  map_mul' b₁ b₂ := Subtype.ext <| TauCeti.eq_of_eqOn_diskFunction_toeplitz
    (hInftyToLp_mem_and_diskFunction (b₁ * b₂)).1
    (mul_mem (hInftyToLp_mem_and_diskFunction b₁).1 (hInftyToLp_mem_and_diskFunction b₂).1)
    fun w hw ↦ by
      rw [(hInftyToLp_mem_and_diskFunction (b₁ * b₂)).2 w hw, evalHInftyDisc_mul_of_mem b₁ b₂ hw]
      change _ = (TauCeti.toeplitz (hInftyToLp b₁ * hInftyToLp b₂)
        (TauCeti.hardyBasis 0)).diskFunction w
      rw [toeplitz_mul_analytic (hInftyToLp_mem_and_diskFunction b₂).1,
        TauCeti.diskFunction_toeplitz_apply (hInftyToLp_mem_and_diskFunction b₁).1 _
          (mem_ball_zero_iff.mp hw),
        (hInftyToLp_mem_and_diskFunction b₁).2 w hw, (hInftyToLp_mem_and_diskFunction b₂).2 w hw]
  map_add' b₁ b₂ := Subtype.ext <| TauCeti.eq_of_eqOn_diskFunction_toeplitz
    (hInftyToLp_mem_and_diskFunction (b₁ + b₂)).1
    (add_mem (hInftyToLp_mem_and_diskFunction b₁).1 (hInftyToLp_mem_and_diskFunction b₂).1)
    fun w hw ↦ by
      rw [(hInftyToLp_mem_and_diskFunction (b₁ + b₂)).2 w hw, evalHInftyDisc_add]
      change _ = (TauCeti.toeplitz (hInftyToLp b₁ + hInftyToLp b₂)
        (TauCeti.hardyBasis 0)).diskFunction w
      rw [map_add, add_apply, TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hw),
        (hInftyToLp_mem_and_diskFunction b₁).2 w hw, (hInftyToLp_mem_and_diskFunction b₂).2 w hw]
  map_smul' c b := Subtype.ext <| TauCeti.eq_of_eqOn_diskFunction_toeplitz
    (hInftyToLp_mem_and_diskFunction (c • b)).1
    (Subalgebra.smul_mem _ (hInftyToLp_mem_and_diskFunction b).1 c) fun w hw ↦ by
      rw [(hInftyToLp_mem_and_diskFunction (c • b)).2 w hw, evalHInftyDisc_smul]
      change _ = (TauCeti.toeplitz (c • hInftyToLp b) (TauCeti.hardyBasis 0)).diskFunction w
      rw [map_smul, smul_apply, TauCeti.HardySpace.diskFunction_smul,
        (hInftyToLp_mem_and_diskFunction b).2 w hw]

/-- The radial boundary multiplier of $b \in H^\infty_b(B(0, 1))$ agrees almost everywhere on
$\mathbb{T}$ with `Complex.radialBoundaryValue b`. -/
theorem ae_hInftyBoundaryEquiv (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t =
        radialBoundaryValue b t := (memLp_radialBoundaryValue b).coeFn_toLp
/-- The disk function of $T_{\mathrm{hInftyBoundaryEquiv}(b)} e_0$ coincides with
`evalHInftyDisc b` on $B(0, 1)$. -/
theorem diskFunction_toeplitz_hInftyBoundaryEquiv_zero
    (b : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (TauCeti.toeplitz (hInftyBoundaryEquiv b) (TauCeti.hardyBasis 0)).diskFunction w =
      evalHInftyDisc b w := (hInftyToLp_mem_and_diskFunction b).2 w hw
/-- The boundary algebra isomorphism `Complex.hInftyBoundaryEquiv` is an isometry. -/
@[simp] theorem norm_hInftyBoundaryEquiv (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖(hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ = ‖b‖ := by
  refine le_antisymm ?_ ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z ↦ ?_)
  · change ‖(memLp_radialBoundaryValue b).toLp (radialBoundaryValue b)‖ ≤ ‖b‖
    rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal (norm_nonneg b)]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    simpa [eLpNorm_exponent_top] using (eLpNorm_le_of_ae_bound (p := (∞ : ℝ≥0∞))
      (memLp_radialBoundaryValue b).aestronglyMeasurable
      (Eventually.of_forall (norm_radialBoundaryValue_le_norm b)))
  · change ‖b.val z‖ ≤ ‖(hInftyBoundaryEquiv b : LinfT)‖
    rw [← bcfZeroExtend_of_mem b.val z.property, ← evalHInftyDisc_def,
      ← diskFunction_toeplitz_hInftyBoundaryEquiv_zero b z.property]
    exact TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le
        (hInftyBoundaryEquiv b).property z.property
/-- `Complex.hInftyBoundaryEquiv` preserves and reflects inner elements. -/
theorem isInnerMultiplier_hInftyBoundaryEquiv_iff {b : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    TauCeti.IsInnerMultiplier (hInftyBoundaryEquiv b) ↔ IsInnerElement b := by
  rw [TauCeti.isInnerMultiplier_iff, isInnerElement_iff]
  refine ⟨fun ⟨_, hae⟩ ↦ ⟨by rw [← norm_hInftyBoundaryEquiv b,
      (TauCeti.isInnerMultiplier_iff.mpr ⟨(hInftyBoundaryEquiv b).property, hae⟩).norm_eq_one], ?_⟩,
    fun ⟨_, hae⟩ ↦ ⟨(hInftyBoundaryEquiv b).property, ?_⟩⟩
  · have hbd : ∀ᵐ t ∂volume, (hInftyBoundaryEquiv b : LinfT) t = radialBoundaryValue b t := by
      rw [haar_vol]; exact ae_hInftyBoundaryEquiv b
    have h1 : ∀ᵐ t ∂volume, ‖(hInftyBoundaryEquiv b : LinfT) t‖ = 1 := by rw [haar_vol]; exact hae
    filter_upwards [fatouRadialLimitProperty b, hbd, h1] with t ⟨L, hL⟩ hbdt h1t
    exact ⟨L, hL, by rw [← hL.radialBoundaryValue_eq, ← hbdt, h1t]⟩
  · have hae' : ∀ᵐ t ∂μT, ∃ L : ℂ, HasRadialBoundaryLimitAt b t L ∧ ‖L‖ = 1 := by
      rw [← haar_vol]; exact hae
    filter_upwards [ae_hInftyBoundaryEquiv b, hae'] with t hbd ⟨L, hL, h1⟩
    rw [hbd, hL.radialBoundaryValue_eq, h1]

private lemma coe_toeplitz_hInftyBoundaryEquiv_zero_ae (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ((TauCeti.toeplitz (hInftyBoundaryEquiv b) (TauCeti.hardyBasis 0) :
        TauCeti.HardySpace) : L2T) =ᵐ[μT] radialBoundaryValue b := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hInftyBoundaryEquiv b).property]
  filter_upwards [Lp.multiplicationOperator_ae (hInftyBoundaryEquiv b : LinfT)
      ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0, ae_hInftyBoundaryEquiv b] with t ht h0 hbd
  rw [ht, TauCeti.coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
    AddCircle.fourier_zero, smul_eq_mul, mul_one, hbd]
private lemma norm_diskFunction_le_of_ae_norm_le {g : TauCeti.HardySpace} {M : ℝ}
    (hae : ∀ᵐ s ∂μT, ‖(g : L2T) s‖ ≤ M) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖g.diskFunction w‖ ≤ M := by
  have hpk_c : Continuous fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
      (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun _ ↦ by
        rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hpk_1 : ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂μT = 1 := by
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)
  have hpk_nn (s : UnitAddCircle) : 0 ≤ poissonKernel 0 w (toC s) :=
    TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hw).le)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hpk_c.continuousOn
  have hint : Integrable (fun s : UnitAddCircle ↦ ‖poissonKernel 0 w (toC s) • (g : L2T) s‖) μT :=
    (((Lp.memLp (g : L2T)).integrable one_le_two).norm.const_mul MK).mono'
      (hpk_c.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (g : L2T))).norm
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul]
        exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
  rw [g.diskFunction_eq_integral_poissonKernel hw]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_ae hint
    ((hpk_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const M)
    (hae.mono fun s hs ↦ ?_)).trans_eq (by rw [integral_mul_const, hpk_1, one_mul])
  change ‖poissonKernel 0 w (toC s) • (g : L2T) s‖ ≤ poissonKernel 0 w (toC s) * M
  rw [norm_smul, Real.norm_of_nonneg (hpk_nn s)]; exact mul_le_mul_of_nonneg_left hs (hpk_nn s)

/-- Every outer element $b \in H^\infty_b(B(0, 1))$ induces an outer Hardy vector
$T_{\mathrm{hInftyBoundaryEquiv}(b)} e_0 \in H^2(\mathbb{T})$. -/
theorem isOuterHardy_toeplitz_hInftyBoundaryEquiv_zero_of_isOuterElement
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsOuterElement b) :
    TauCeti.IsOuterHardy (TauCeti.toeplitz (hInftyBoundaryEquiv b) (TauCeti.hardyBasis 0)) := by
  let f : TauCeti.HardySpace := TauCeti.toeplitz (hInftyBoundaryEquiv b) (TauCeti.hardyBasis 0)
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hf0_eq : f.diskFunction 0 = b.val z0 := by
    rw [diskFunction_toeplitz_hInftyBoundaryEquiv_zero b z0.property, evalHInftyDisc_def,
      bcfZeroExtend_of_mem b.val z0.property]
  have hf_ne : f ≠ 0 := fun h0 ↦ hb.apply_ne_zero z0 <| by
    rw [← hf0_eq, h0, TauCeti.HardySpace.diskFunction_zero]
  obtain ⟨b_bl, s_sg, g, hb_bl, hs_sg, hg, hfac⟩ := TauCeti.exists_canonical_factorization hf_ne
  let θ : LinfT := b_bl * s_sg
  have hθ : TauCeti.IsInnerMultiplier θ := hb_bl.isInnerMultiplier.mul hs_sg.isInnerMultiplier
  have hfac_θ : f = TauCeti.toeplitz θ g :=
    hfac.trans (toeplitz_mul_analytic hs_sg.isInnerMultiplier.mem_hardyMultiplierAlgebra g).symm
  have hae_g : ∀ᵐ t ∂μT, ‖(g : L2T) t‖ = ‖radialBoundaryValue b t‖ := by
    have hcoe_θ : ((TauCeti.toeplitz θ g : TauCeti.HardySpace) : L2T) =ᵐ[μT]
        fun t ↦ θ t * (g : L2T) t := by
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
      exact (Lp.multiplicationOperator_ae θ (g : L2T)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
    filter_upwards [coe_toeplitz_hInftyBoundaryEquiv_zero_ae b, hfac_θ ▸ hcoe_θ,
      hθ.ae_norm_eq_one] with t hf_t hθ_t h1_t
    simpa [norm_mul, h1_t] using (congrArg Norm.norm (hf_t.symm.trans hθ_t)).symm
  let G : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg
    ⟨g.differentiableOn_diskFunction, ‖b‖, norm_nonneg b, fun _ hw ↦
      norm_diskFunction_le_of_ae_norm_le
        (hae_g.mono fun s hs ↦ hs.le.trans (norm_radialBoundaryValue_le_norm b s)) hw⟩
  have hG_eq : TauCeti.toeplitz (hInftyBoundaryEquiv G) (TauCeti.hardyBasis 0) = g :=
    sub_eq_zero.mp <| (TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp fun w hw ↦ by
      rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hw),
        diskFunction_toeplitz_hInftyBoundaryEquiv_zero G hw, evalHInftyDisc_def,
        bcfZeroExtend_of_mem G.val hw]; exact sub_self _
  have hG_ne : G ≠ 0 := fun h0 ↦ hg.ne_zero <| by
    rw [← hG_eq, h0, map_zero, Subalgebra.coe_zero, map_zero, zero_apply]
  obtain ⟨C_in, V_out, hC_in, hV_out, hG_fac⟩ := exists_inner_outer_mul_eq hG_ne
  have hae_V : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue V_out t‖ = ‖radialBoundaryValue b t‖ := by
    filter_upwards [haar_vol ▸ (hG_eq ▸ coe_toeplitz_hInftyBoundaryEquiv_zero_ae G),
      haar_vol ▸ hae_g, hC_in.2, fatouRadialLimitProperty V_out]
      with t hG_t hg_t ⟨LC, hLC, hnC⟩ ⟨LV, hLV⟩
    have hmul := hLC.mul hLV; rw [← hG_fac] at hmul
    rw [hLV.radialBoundaryValue_eq, ← hg_t, hG_t, hmul.radialBoundaryValue_eq, norm_mul, hnC,
      one_mul]
  have hV0_norm : ‖V_out.val z0‖ = ‖b.val z0‖ := by
    have hlog := hV_out.2.2.2.2.trans ((integral_congr_ae (hae_V.mono fun _ ht ↦
      congrArg Real.log ht)).trans hb.2.2.2.2.symm)
    rw [← Real.exp_log (norm_pos_iff.mpr (hV_out.apply_ne_zero z0)), hlog,
      Real.exp_log (norm_pos_iff.mpr (hb.apply_ne_zero z0))]
  have hg0_le : ‖g.diskFunction 0‖ ≤ ‖b.val z0‖ := by
    change ‖G.val z0‖ ≤ ‖b.val z0‖; rw [hG_fac, Subalgebra.coe_mul, mul_apply, norm_mul, hV0_norm]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((BoundedContinuousFunction.norm_coe_le_norm C_in.val z0).trans hC_in.norm_le_one)
  let θ0 : TauCeti.HardySpace := TauCeti.toeplitz θ (TauCeti.hardyBasis 0)
  have hprod0 : b.val z0 = θ0.diskFunction 0 * g.diskFunction 0 := by
    rw [← hf0_eq, hfac_θ]
    exact TauCeti.diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra g (by norm_num)
  have hθ0_ge : 1 ≤ ‖θ0.diskFunction 0‖ := (le_mul_iff_one_le_left
    (norm_pos_iff.mpr (hb.apply_ne_zero z0))).mp <| by
      calc ‖b.val z0‖ = ‖θ0.diskFunction 0‖ * ‖g.diskFunction 0‖ := by rw [hprod0, norm_mul]
        _ ≤ ‖θ0.diskFunction 0‖ * ‖b.val z0‖ := mul_le_mul_of_nonneg_left hg0_le (norm_nonneg _)
  have hθ0_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball θ0.differentiableOn_diskFunction z0.property
    fun w hw ↦ ((TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le
      hθ.mem_hardyMultiplierAlgebra hw).trans hθ.norm_eq_one.le).trans hθ0_ge
  let c : ℂ := θ0.diskFunction 0
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hθ0_ge).ne'
  have hθ_eq : θ = algebraMap ℂ LinfT c := TauCeti.eq_of_eqOn_diskFunction_toeplitz
    hθ.mem_hardyMultiplierAlgebra (TauCeti.hardyMultiplierAlgebra.algebraMap_mem c) fun w hw ↦ by
      rw [hθ0_const hw, TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply,
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
        pow_zero, mul_one]; rfl
  change TauCeti.IsOuterHardy f
  rw [hfac_θ, hθ_eq, TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply]
  exact hg.smul hc_ne

end Complex

namespace DeBrangesRovnyak

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

/-- The analytic Toeplitz operator $T_b : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ with bounded
holomorphic disc symbol $b \in H^\infty_b(B(0, 1))$. -/
noncomputable def analyticToeplitz
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : HardySpace →L[ℂ] HardySpace :=
  toeplitz (Complex.hInftyBoundaryEquiv b)
/-- Explicit definition of `DeBrangesRovnyak.analyticToeplitz`. -/
theorem analyticToeplitz_def (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    analyticToeplitz b = toeplitz (Complex.hInftyBoundaryEquiv b) := by rfl
@[simp] theorem analyticToeplitz_zero :
    analyticToeplitz (0 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = 0 := by
  rw [analyticToeplitz_def, map_zero, Subalgebra.coe_zero, map_zero]
@[simp] theorem analyticToeplitz_one :
    analyticToeplitz (1 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = 1 := by
  rw [analyticToeplitz_def, map_one, ← hardyMultiplierHom_apply, map_one]
@[simp] theorem analyticToeplitz_add (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    analyticToeplitz (a + b) = analyticToeplitz a + analyticToeplitz b := by
  rw [analyticToeplitz_def, map_add, Subalgebra.coe_add, map_add]; rfl
@[simp] theorem analyticToeplitz_sub (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    analyticToeplitz (a - b) = analyticToeplitz a - analyticToeplitz b := by
  rw [analyticToeplitz_def, map_sub, Subalgebra.coe_sub, map_sub]; rfl
@[simp] theorem analyticToeplitz_smul (c : ℂ) (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    analyticToeplitz (c • b) = c • analyticToeplitz b := by
  rw [analyticToeplitz_def, map_smul, SetLike.val_smul, map_smul]; rfl
/-- Multiplicativity of analytic Toeplitz operators: $T_{a b} = T_a \circ T_b$. -/
@[simp] theorem analyticToeplitz_mul (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    analyticToeplitz (a * b) = analyticToeplitz a ∘L analyticToeplitz b := by
  rw [analyticToeplitz_def, analyticToeplitz_def, analyticToeplitz_def, ← hardyMultiplierHom_apply,
    ← hardyMultiplierHom_apply, ← hardyMultiplierHom_apply, map_mul, map_mul]; rfl
/-- The analytic Toeplitz operator of the coordinate function $z$ is the unilateral shift $S$. -/
@[simp] theorem analyticToeplitz_hInftyCoord :
    analyticToeplitz Complex.hInftyCoord = hardyShift := by
  rw [analyticToeplitz_def, hardyShift_def]; congr 1
  exact eq_of_eqOn_diskFunction_toeplitz (Complex.hInftyBoundaryEquiv _).property
    ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) fun w hw ↦ by
      rw [Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero _ hw,
        Complex.evalHInftyDisc_hInftyCoord_of_mem hw, toeplitz_fourierLp_one_hardyBasis,
        HardySpace.diskFunction_hardyBasis, pow_one]
/-- The operator norm of an analytic Toeplitz operator equals the $H^\infty$ norm of its symbol. -/
@[simp] theorem norm_analyticToeplitz (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖analyticToeplitz b‖ = ‖b‖ := by
  rw [analyticToeplitz_def, norm_toeplitz, Complex.norm_hInftyBoundaryEquiv]
/-- Pointwise multiplication action of `DeBrangesRovnyak.analyticToeplitz` on disk functions. -/
theorem diskFunction_analyticToeplitz (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (f : HardySpace) {w : ℂ} (hw : ‖w‖ < 1) :
    (analyticToeplitz b f).diskFunction w = Complex.evalHInftyDisc b w * f.diskFunction w := by
  rw [analyticToeplitz_def, diskFunction_toeplitz_apply
      (Complex.hInftyBoundaryEquiv b).property f hw,
    Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero b (mem_ball_zero_iff.mpr hw)]
/-- Eigenvalue action of `(analyticToeplitz b)†` on the Szegő reproducing kernel $k_w$. -/
theorem adjoint_analyticToeplitz_reproducingKernel
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ball (0 : ℂ) 1) :
    ((analyticToeplitz b)†) (HardySpace.reproducingKernel w) =
      starRingEnd ℂ (Complex.evalHInftyDisc b w) • HardySpace.reproducingKernel w := by
  rw [analyticToeplitz_def, adjoint_toeplitz_reproducingKernel
      (Complex.hInftyBoundaryEquiv b).property w,
    Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero b w.property]

private lemma circleAverage_norm_sq_diskFunction_le (f : HardySpace) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : Real.circleAverage (fun w ↦ ‖f.diskFunction w‖ ^ 2) 0 r ≤ ‖f‖ ^ 2 := by
  let c : ℕ → ℂ := fun n ↦ (r : ℂ) ^ n * AddCircle.fourierCoeff (f : L2T) n
  have hc_bd (n : ℕ) : ‖c n‖ ≤ ‖f‖ * r ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_fourierCoeff_le n) (pow_nonneg hr0.le n)
  have hsum_r : Summable fun n : ℕ ↦ ‖f‖ * r ^ n :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left ‖f‖
  let gC : ℕ → C(UnitAddCircle, ℂ) := fun n ↦ c n • AddCircle.fourier (n : ℤ)
  have hgC_sum : Summable gC := Summable.of_norm_bounded hsum_r fun n ↦ by
    rw [norm_smul, AddCircle.fourier_norm, mul_one]; exact hc_bd n
  let fr : HardySpace := ∑' n : ℕ, c n • hardyBasis n
  have hfr_sum : Summable fun n : ℕ ↦ c n • hardyBasis n := Summable.of_norm_bounded hsum_r
    fun n ↦ by rw [norm_smul, hardyBasis.orthonormal.1 n, mul_one]; exact hc_bd n
  have hrepr (n : ℕ) : hardyBasis.repr fr n = c n := by
    rw [HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hfr_sum, tsum_eq_single n fun m hm ↦ by
        rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
          (orthonormal_iff_ite.mp hardyBasis.orthonormal n m).trans (ite_eq_right (Ne.symm hm)),
          mul_zero], innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
      inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 n), mul_one]
  have hcoe : (fr : L2T) =ᵐ[μT] fun t ↦ f.diskFunction ((r : ℂ) * toC t) := by
    rw [show (fr : L2T) = ContinuousMap.toLp 2 μT ℂ (∑' n, gC n) by
      rw [← hardySubmodule.subtypeL_apply, ContinuousLinearMap.map_tsum _ hfr_sum,
        ContinuousLinearMap.map_tsum _ hgC_sum]; congr 1; funext n; simp [gC,
            AddCircle.coe_fourierBasis]]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (∑' n, gC n)] with t ht
    rw [ht]; refine (tsum_apply hgC_sum t).trans ?_
    rw [HardySpace.diskFunction_def]; congr 1; funext n
    simp only [gC, c, smul_apply, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow]; ring
  have hfr_le : ‖fr‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr fr)
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1 h2
    rw [h1, h2]; refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyBasis.repr fr)).summable (by norm_num))
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyBasis.repr f)).summable (by norm_num))
    rw [hrepr n, hardyBasis_repr, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (pow_nonneg hr0.le n) (pow_le_one₀ hr0.le hr1.le))
  have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun w ↦ ‖f.diskFunction w‖ ^ 2) 0 r
  simp only [add_zero] at htr; rw [← htr]
  calc ∫ t : UnitAddCircle, ‖f.diskFunction ((r : ℂ) * toC t)‖ ^ 2 ∂μT
      = ∫ t : UnitAddCircle, ‖(fr : L2T) t‖ ^ 2 ∂μT :=
        integral_congr_ae (hcoe.mono fun _ ht ↦ by dsimp only; rw [ht])
    _ = ‖fr‖ ^ 2 := by rw [Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe]
    _ ≤ ‖f‖ ^ 2 := hfr_le

end DeBrangesRovnyak

namespace TauCeti.HardySpace
open TauCeti

/-- **Hardy Radial-Supremum Norm Formula.** For every $f \in H^2(\mathbb{T})$,
$\|f\| = \sup_{r \in (0, 1)} \sqrt{\frac{1}{2\pi} \int_0^{2\pi} |f(r e^{i\theta})|^2\,d\theta}$. -/
theorem norm_eq_iSup_sqrt_integral (f : HardySpace) :
    ‖f‖ = ⨆ r : Set.Ioo (0 : ℝ) 1,
      √((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f.diskFunction ((r.val : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2) := by
  let M : Set.Ioo (0 : ℝ) 1 → ℝ := fun r ↦ √((2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f.diskFunction ((r.val : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2)
  have hM_eq (r : Set.Ioo (0 : ℝ) 1) :
      M r = √(Real.circleAverage (fun w ↦ ‖f.diskFunction w‖ ^ 2) 0 r.val) := by
    dsimp only [M]; rw [Real.circleAverage_def, smul_eq_mul]
    congr 3; ext θ; simp [circleMap, mul_comm Complex.I]
  have hM_le (r : Set.Ioo (0 : ℝ) 1) : M r ≤ ‖f‖ := by
    rw [hM_eq, ← Real.sqrt_sq (norm_nonneg f)]
    exact Real.sqrt_le_sqrt
        (DeBrangesRovnyak.circleAverage_norm_sq_diskFunction_le f r.property.1 r.property.2)
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  have hbdd : BddAbove (Set.range M) := ⟨‖f‖, by rintro _ ⟨s, rfl⟩; exact hM_le s⟩
  refine le_antisymm ?_ (ciSup_le hM_le)
  have hlim : Tendsto (fun r : ℝ ↦ √(Real.circleAverage (fun w ↦ ‖f.diskFunction w‖ ^ 2) 0 r))
      (𝓝[<] (1 : ℝ)) (𝓝 ‖f‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg f)] using
      f.tendsto_circleAverage_norm_sq_diskFunction.sqrt
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [← hM_eq ⟨r, hr⟩]; exact le_ciSup hbdd ⟨r, hr⟩
end TauCeti.HardySpace

/-! ### Boyd / de Leeuw–Rudin extreme-point theorem on $H^\infty_1$ -/
namespace Complex

/-- Extended nonnegative integral $\int_{\mathbb{T}} -\log(1 - \|b^*(t)\|^2)\,dt \in [0, \infty]$
of the logarithmic boundary defect of $b \in H^\infty_b(B(0, 1))$, taking value $\top$ wherever
$\|b^*(t)\| \ge 1$. -/
noncomputable def boundaryDefectNegLogIntegral (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : ℝ≥0∞ :=
  ∫⁻ t : UnitAddCircle, if ‖radialBoundaryValue b t‖ < 1 then
    ENNReal.ofReal (-Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2)) else ⊤
/-- Explicit formula for `Complex.boundaryDefectNegLogIntegral`. -/
theorem boundaryDefectNegLogIntegral_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    boundaryDefectNegLogIntegral b = ∫⁻ t : UnitAddCircle, if ‖radialBoundaryValue b t‖ < 1 then
      ENNReal.ofReal (-Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2)) else ⊤ := by rfl

/-- For $\|b\| \le 1$, `Complex.boundaryDefectNegLogIntegral b` is finite if and only if
$\|b^*(t)\| < 1$ almost everywhere on $\mathbb{T}$ and $\log(1 - \|b^*\|^2)$ is integrable. -/
theorem boundaryDefectNegLogIntegral_lt_top_iff
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : ‖b‖ ≤ 1) :
    boundaryDefectNegLogIntegral b < ⊤ ↔
      (∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue b t‖ < 1) ∧
        Integrable (fun t : UnitAddCircle ↦ Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2))
          volume := by
  let φ : UnitAddCircle → ℝ := fun t ↦ ‖radialBoundaryValue b t‖
  let F : ℝ → ℝ≥0∞ := fun x ↦ if x < 1 then ENNReal.ofReal (-Real.log (1 - x ^ 2)) else ⊤
  have hφ_le1 : ∀ t, φ t ≤ 1 := fun t ↦ (norm_radialBoundaryValue_le_norm b t).trans hb
  have hφ_meas : AEMeasurable φ volume :=
    (integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable
  have hF_meas : Measurable F := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp (measurable_const.sub (measurable_id.pow_const 2))).neg))
    measurable_const
  have hcongr (hae : ∀ᵐ t : UnitAddCircle ∂volume, φ t < 1) :
      (fun t ↦ F (φ t)) =ᵐ[volume] fun t ↦ ‖Real.log (1 - φ t ^ 2)‖ₑ := by
    filter_upwards [hae] with t ht
    have hpos : 0 < 1 - φ t ^ 2 := by nlinarith [norm_nonneg (radialBoundaryValue b t), hφ_le1 t]
    dsimp only [F]; rw [ite_eq_left ht, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hpos.le (by nlinarith [sq_nonneg (φ t)]))]
  rw [boundaryDefectNegLogIntegral_def]; refine ⟨fun hlt ↦ ?_, fun ⟨hae, hint⟩ ↦ ?_⟩
  · have hae : ∀ᵐ t : UnitAddCircle ∂volume, φ t < 1 :=
      (ae_lt_top' (hF_meas.comp_aemeasurable hφ_meas) hlt.ne).mono fun t ht ↦ by
        by_contra hge; have htop : (F ∘ φ) t = ⊤ := ite_eq_right hge
        rw [htop] at ht; exact lt_irrefl ⊤ ht
    exact ⟨hae, (Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.sub (hφ_meas.pow_const 2))).aestronglyMeasurable,
      (lintegral_congr_ae (hcongr hae).symm).trans_lt hlt⟩
  · exact (lintegral_congr_ae (hcongr hae)).trans_lt hint.hasFiniteIntegral

/-- **Boyd / de Leeuw–Rudin Extreme-Point Theorem on $H^\infty_1$.** An element
$b \in \overline{B}_{H^\infty}(0, 1)$ is an extreme point of the closed unit ball if and only if
$\int_{\mathbb{T}} -\log(1 - \|b^*(t)\|^2)\,dt = \infty$. -/
theorem mem_extremePoints_closedBall_hInfty_iff
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) :
    b ∈ extremePoints ℝ (closedBall 0 1) ↔ boundaryDefectNegLogIntegral b = ⊤ := by
  have hb_norm : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top, boundaryDefectNegLogIntegral_lt_top_iff hb_norm]
  refine ⟨fun hnon ↦ ?_, fun ⟨hae_lt, hint⟩ ↦ ?_⟩
  · rw [mem_extremePoints_iff_left] at hnon; push Not at hnon
    obtain ⟨x₁, hx₁, x₂, hx₂, ⟨α, β, hα, hβ, hαβ, hcomb⟩, hne₁⟩ := hnon hb
    let δ : ℝ := min α β; have hδ_pos : 0 < δ := lt_min hα hβ
    have hx12_ne : x₁ - x₂ ≠ 0 := fun h0 ↦ hne₁ <| by
      have hx12 : x₁ = x₂ := sub_eq_zero.mp h0; rw [← hcomb, hx12, ← add_smul, hαβ, one_smul]
    let h : HInftyBanachAlg (ball (0 : ℂ) 1) := δ • (x₁ - x₂)
    have hp_norm : ‖b + h‖ ≤ 1 := mem_closedBall_zero_iff.mp <| by
      rw [show b + h = (α + δ) • x₁ + (β - δ) • x₂ by
        dsimp only [h]; rw [← hcomb, smul_sub, add_smul, sub_smul]; abel]
      exact (convex_closedBall 0 1) hx₁ hx₂ (by positivity)
        (sub_nonneg.mpr (min_le_right α β)) (by linarith)
    have hm_norm : ‖b - h‖ ≤ 1 := mem_closedBall_zero_iff.mp <| by
      rw [show b - h = (α - δ) • x₁ + (β + δ) • x₂ by
        dsimp only [h]; rw [← hcomb, smul_sub, sub_smul, add_smul]; abel]
      exact (convex_closedBall 0 1) hx₁ hx₂ (sub_nonneg.mpr (min_le_left α β))
        (by positivity) (by linarith)
    obtain ⟨C_in, v_out, hC_in, hv_out, hh_fac⟩ :=
      exists_inner_outer_mul_eq (smul_ne_zero hδ_pos.ne' hx12_ne)
    have hae_par : ∀ᵐ t : UnitAddCircle ∂volume,
        ‖radialBoundaryValue v_out t‖ ^ 2 ≤ 1 - ‖radialBoundaryValue b t‖ ^ 2 ∧
          radialBoundaryValue v_out t ≠ 0 := by
      filter_upwards [fatouRadialLimitProperty b, fatouRadialLimitProperty h, hC_in.2,
        fatouRadialLimitProperty v_out, hv_out.2.2.1]
        with t ⟨Lb, hLb⟩ ⟨Lh, hLh⟩ ⟨LC, hLC, hnC⟩ ⟨Lv, hLv⟩ hv_ne
      have hm : HasRadialBoundaryLimitAt (b - h) t (Lb - Lh) := by
        simpa [sub_eq_add_neg, neg_one_smul] using hLb.add (hLh.smul (-1 : ℂ))
      have hp2 : ‖Lb + Lh‖ ^ 2 ≤ 1 := by
        have h1 : ‖Lb + Lh‖ ≤ 1 := (hLb.add hLh).radialBoundaryValue_eq ▸
          (norm_radialBoundaryValue_le_norm (b + h) t).trans hp_norm
        nlinarith [norm_nonneg (Lb + Lh)]
      have hm2 : ‖Lb - Lh‖ ^ 2 ≤ 1 := by
        have h2 : ‖Lb - Lh‖ ≤ 1 :=
          hm.radialBoundaryValue_eq ▸ (norm_radialBoundaryValue_le_norm (b - h) t).trans hm_norm
        nlinarith [norm_nonneg (Lb - Lh)]
      have hpar := parallelogram_law_with_norm ℂ Lb Lh
      have hmul := hLC.mul hLv; rw [← hh_fac] at hmul
      have hn_eq : ‖Lh‖ = ‖radialBoundaryValue v_out t‖ := by
        rw [hLh.unique hmul, norm_mul, hnC, one_mul, hLv.radialBoundaryValue_eq]
      rw [hLb.radialBoundaryValue_eq]; exact ⟨by rw [← hn_eq]; linarith, hv_ne⟩
    have hae_lt : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue b t‖ < 1 :=
      hae_par.mono fun t ⟨hle, hne⟩ ↦ by
        have hpos : 0 < ‖radialBoundaryValue v_out t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        nlinarith [norm_nonneg (radialBoundaryValue b t),
          (norm_radialBoundaryValue_le_norm b t).trans hb_norm]
    refine ⟨hae_lt, (hv_out.2.2.2.1.norm.const_mul 2).mono'
      (Real.measurable_log.comp_aemeasurable (aemeasurable_const.sub
        ((integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable.pow_const
          2))).aestronglyMeasurable (hae_par.mono fun t ⟨hle, hne⟩ ↦ ?_)⟩
    have hv_pos : 0 < ‖radialBoundaryValue v_out t‖ := norm_pos_iff.mpr hne
    have hd_pos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hv_pos) hle
    have hlog_ge : 2 * Real.log ‖radialBoundaryValue v_out t‖ ≤
        Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2) := by
      have := Real.log_le_log (sq_pos_of_pos hv_pos) hle; rwa [Real.log_pow, Nat.cast_ofNat] at this
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hd_pos.le
      (by nlinarith [sq_nonneg ‖radialBoundaryValue b t‖])), Real.norm_eq_abs]
    linarith [neg_abs_le (Real.log ‖radialBoundaryValue v_out t‖)]
  · obtain ⟨v, _, hv_bd, hv_out⟩ := exists_outer_norm_le_and_ae_radialBoundaryValue_eq hint
      (M := 0) (hae_lt.mono fun t ht ↦ Real.log_nonpos
        (by nlinarith [norm_nonneg (radialBoundaryValue b t),
          (norm_radialBoundaryValue_le_norm b t).trans hb_norm])
        (by nlinarith [sq_nonneg ‖radialBoundaryValue b t‖]))
    let g : HInftyBanachAlg (ball (0 : ℂ) 1) := (1 / 2 : ℂ) • v
    have hg_ne : g ≠ 0 := smul_ne_zero (by norm_num) fun hv0 ↦
      hv_out.apply_ne_zero ⟨0, mem_ball_self zero_lt_one⟩ (by rw [hv0]; rfl)
    have hpm (c : ℂ) (hc : ‖c‖ = 1) : ‖b + c • g‖ ≤ 1 :=
      norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one <| by
        filter_upwards [fatouRadialLimitProperty b, fatouRadialLimitProperty v, hv_bd, hae_lt]
          with t ⟨Lb, hLb⟩ ⟨Lv, hLv⟩ hvt hlt
        have hsum : HasRadialBoundaryLimitAt (b + c • g) t (Lb + (c * (1 / 2 : ℂ)) * Lv) := by
          dsimp only [g]; rw [smul_smul]; exact hLb.add (hLv.smul _)
        have hd_pos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 := by
          nlinarith [norm_nonneg (radialBoundaryValue b t),
            (norm_radialBoundaryValue_le_norm b t).trans hb_norm]
        have hLv_norm : ‖Lv‖ = 1 - ‖Lb‖ ^ 2 := by
          rw [← hLv.radialBoundaryValue_eq, hvt, Real.exp_log hd_pos, hLb.radialBoundaryValue_eq]
        rw [hsum.radialBoundaryValue_eq]
        calc ‖Lb + (c * (1 / 2 : ℂ)) * Lv‖ ≤ ‖Lb‖ + ‖(c * (1 / 2 : ℂ)) * Lv‖ := norm_add_le _ _
          _ = ‖Lb‖ + (1 / 2 : ℝ) * (1 - ‖Lb‖ ^ 2) := by
              rw [norm_mul, norm_mul, hc, one_mul, hLv_norm]; norm_num
          _ = 1 - (1 - ‖Lb‖) ^ 2 / 2 := by ring
          _ ≤ 1 := by nlinarith [sq_nonneg (1 - ‖Lb‖)]
    rw [mem_extremePoints_iff_left]; intro ⟨_, hext⟩
    have heq := hext (b + g) (mem_closedBall_zero_iff.mpr (by simpa using hpm 1 norm_one))
      (b - g) (mem_closedBall_zero_iff.mpr
        (by simpa [sub_eq_add_neg, neg_one_smul] using hpm (-1) (by simp)))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num⟩
    exact hg_ne (by simpa using congrArg (· - b) heq)

/-- Non-extremality characterization on $H^\infty_1$ via finiteness of
`Complex.boundaryDefectNegLogIntegral`. -/
theorem not_mem_extremePoints_closedBall_hInfty_iff {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) :
    b ∉ extremePoints ℝ (closedBall 0 1) ↔ boundaryDefectNegLogIntegral b < ⊤ := by
  rw [mem_extremePoints_closedBall_hInfty_iff hb, ← ne_eq, lt_top_iff_ne_top]

/-- Integrability formulation of non-extremality on $H^\infty_1$. -/
theorem not_mem_extremePoints_closedBall_hInfty_iff_integrable
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) :
    b ∉ extremePoints ℝ (closedBall 0 1) ↔
      (∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue b t‖ < 1) ∧
        Integrable (fun t : UnitAddCircle ↦ Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2))
          volume :=
  (not_mem_extremePoints_closedBall_hInfty_iff hb).trans
    (boundaryDefectNegLogIntegral_lt_top_iff (mem_closedBall_zero_iff.mp hb))

/-- Every inner element $b \in H^\infty_b(B(0, 1))$ is an extreme point of the closed unit ball
$H^\infty_1$. -/
theorem IsInnerElement.mem_extremePoints_closedBall {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b) : b ∈ extremePoints ℝ (closedBall 0 1) := by
  by_contra hnon
  obtain ⟨hae_lt, _⟩ := (not_mem_extremePoints_closedBall_hInfty_iff_integrable
    (mem_closedBall_zero_iff.mpr hb.norm_le_one)).mp hnon
  obtain ⟨t, hlt, L, hL, hn1⟩ := (hae_lt.and hb.2).exists
  rw [hL.radialBoundaryValue_eq, hn1] at hlt; exact lt_irrefl 1 hlt

/-- Any element $b \in H^\infty_b(B(0, 1))$ with strict norm $\|b\| < 1$ is not an extreme point of
$H^\infty_1$. -/
theorem not_mem_extremePoints_closedBall_of_norm_lt_one {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : ‖b‖ < 1) : b ∉ extremePoints ℝ (closedBall 0 1) := by
  rw [not_mem_extremePoints_closedBall_hInfty_iff_integrable (mem_closedBall_zero_iff.mpr hb.le)]
  refine ⟨Eventually.of_forall fun t ↦ (norm_radialBoundaryValue_le_norm b t).trans_lt hb, ?_⟩
  have hd_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  refine (integrable_const (-Real.log (1 - ‖b‖ ^ 2))).mono'
    (Real.measurable_log.comp_aemeasurable (aemeasurable_const.sub
      ((integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable.pow_const
        2))).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hbt := norm_radialBoundaryValue_le_norm b t
  have hpos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 :=
    lt_of_lt_of_le hd_pos (by nlinarith [norm_nonneg (radialBoundaryValue b t)])
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hpos.le
    (by nlinarith [sq_nonneg ‖radialBoundaryValue b t‖])), neg_le_neg_iff]
  exact Real.log_le_log hd_pos (by nlinarith [norm_nonneg (radialBoundaryValue b t)])

/-- Every non-extreme element $b \in H^\infty_1$ maps the open unit disc strictly into itself:
$\|b(w)\| < 1$ for all $w \in B(0, 1)$. -/
theorem norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ‖evalHInftyDisc b w‖ < 1 := by
  have hb_norm : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  refine lt_of_le_of_ne ((norm_evalHInftyDisc_le b w).trans hb_norm) fun heq ↦ hnon ?_
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (differentiableOn_evalHInftyDisc b) hw
    fun z _ ↦ (norm_evalHInftyDisc_le b z).trans (hb_norm.trans_eq heq.symm)
  have hb_eq : b = algebraMap ℂ _ (evalHInftyDisc b w) :=
    Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
      simpa [evalHInftyDisc_def, bcfZeroExtend_of_mem b.val z.property,
        Algebra.algebraMap_eq_smul_one] using hconst z.property
  rw [hb_eq]; exact (isInnerElement_algebraMap heq).mem_extremePoints_closedBall

/-! ### Pythagorean pairs and canonical outer mates -/

/-- A pair $(a, b)$ in $H^\infty_b(B(0, 1))$ is a *Pythagorean pair* if $\|a\| \le 1$,
$\|b\| \le 1$, $a$ is outer with $a(0) \in (0, \infty)$, and $|a^*|^2 + |b^*|^2 = 1$ almost
everywhere on $\mathbb{T}$. -/
def IsPythagoreanPair (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ IsOuterElement a ∧ 0 < (evalHInftyDisc a 0).re ∧
    (evalHInftyDisc a 0).im = 0 ∧
    ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue a t‖ ^ 2 + ‖radialBoundaryValue b t‖ ^ 2 = 1
/-- Explicit formula for `Complex.IsPythagoreanPair`. -/
theorem isPythagoreanPair_def (a b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsPythagoreanPair a b =
      (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ IsOuterElement a ∧ 0 < (evalHInftyDisc a 0).re ∧
        (evalHInftyDisc a 0).im = 0 ∧
        ∀ᵐ t : UnitAddCircle ∂volume,
          ‖radialBoundaryValue a t‖ ^ 2 + ‖radialBoundaryValue b t‖ ^ 2 = 1) := by rfl
@[simp, grind =] theorem isPythagoreanPair_iff {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsPythagoreanPair a b ↔
      ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ IsOuterElement a ∧ 0 < (evalHInftyDisc a 0).re ∧
        (evalHInftyDisc a 0).im = 0 ∧
        ∀ᵐ t : UnitAddCircle ∂volume,
          ‖radialBoundaryValue a t‖ ^ 2 + ‖radialBoundaryValue b t‖ ^ 2 = 1 := Iff.rfl

private lemma denseRange_analyticToeplitz_of_isOuterElement
    {a : HInftyBanachAlg (ball (0 : ℂ) 1)} (ha : IsOuterElement a) :
    DenseRange (DeBrangesRovnyak.analyticToeplitz a) := by
  have hout := (TauCeti.isOuterHardy_iff.mp
    (isOuterHardy_toeplitz_hInftyBoundaryEquiv_zero_of_isOuterElement ha)).2
  rw [← DeBrangesRovnyak.analyticToeplitz_def] at hout
  have hpow (m : ℕ) : (TauCeti.hardyShift ^ m) ∘L DeBrangesRovnyak.analyticToeplitz a =
      DeBrangesRovnyak.analyticToeplitz a ∘L (TauCeti.hardyShift ^ m) := by
    induction m with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ih,
        ← ContinuousLinearMap.comp_assoc, ← DeBrangesRovnyak.analyticToeplitz_hInftyCoord,
        ← DeBrangesRovnyak.analyticToeplitz_mul, mul_comm, DeBrangesRovnyak.analyticToeplitz_mul,
        ContinuousLinearMap.comp_assoc]
  have hle : Submodule.span ℂ (Set.range fun n : ℕ ↦
      (TauCeti.hardyShift ^ n) (DeBrangesRovnyak.analyticToeplitz a (TauCeti.hardyBasis 0))) ≤
      LinearMap.range (DeBrangesRovnyak.analyticToeplitz a).toLinearMap :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨n, rfl⟩
      exact ⟨(TauCeti.hardyShift ^ n) (TauCeti.hardyBasis 0),
        (DFunLike.congr_fun (hpow n) (TauCeti.hardyBasis 0)).symm⟩
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (top_unique (hout ▸ Submodule.topologicalClosure_mono hle))

private lemma coe_analyticToeplitz_apply_ae (a : HInftyBanachAlg (ball (0 : ℂ) 1))
    (g : TauCeti.HardySpace) :
    ((DeBrangesRovnyak.analyticToeplitz a g : TauCeti.HardySpace) : L2T) =ᵐ[μT]
      fun t ↦ radialBoundaryValue a t * (g : L2T) t := by
  rw [DeBrangesRovnyak.analyticToeplitz_def,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (hInftyBoundaryEquiv a).property]
  filter_upwards [Lp.multiplicationOperator_ae (hInftyBoundaryEquiv a : LinfT) (g : L2T),
    ae_hInftyBoundaryEquiv a] with t ht hbd
  rw [ht, smul_eq_mul, hbd]

private lemma exists_contraction_mul_eq_of_isOuterElement
    {a₁ a₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} (ha₁ : IsOuterElement a₁)
    (ha₂_norm : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue a₂ t‖ = ‖radialBoundaryValue a₁ t‖) :
    ∃ φ : HInftyBanachAlg (ball (0 : ℂ) 1), ‖φ‖ ≤ 1 ∧ φ * a₁ = a₂ := by
  let A₁ := DeBrangesRovnyak.analyticToeplitz a₁; let A₂ := DeBrangesRovnyak.analyticToeplitz a₂
  have hnorm (g : TauCeti.HardySpace) : ‖A₂ g‖ = ‖A₁ g‖ := by
    have hsq : ‖A₂ g‖ ^ 2 = ‖A₁ g‖ ^ 2 := by
      rw [← Submodule.norm_coe, ← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq,
        ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [coe_analyticToeplitz_apply_ae a₂ g, coe_analyticToeplitz_apply_ae a₁ g,
        haar_vol ▸ ha₂_norm] with t h2 h1 hn
      change ‖((A₂ g : TauCeti.HardySpace) : L2T) t‖ ^ 2 =
        ‖((A₁ g : TauCeti.HardySpace) : L2T) t‖ ^ 2
      rw [h2, h1, norm_mul, norm_mul, hn]
    nlinarith [norm_nonneg (A₂ g), norm_nonneg (A₁ g)]
  have hdense := denseRange_analyticToeplitz_of_isOuterElement ha₁
  let U := (A₂.toLinearMap.extendOfIsometry hdense hnorm).toContinuousLinearMap
  have hU_eq (g : TauCeti.HardySpace) : U (A₁ g) = A₂ g :=
    LinearMap.extendOfIsometry_eq _ hdense hnorm g
  have hcomm_S (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (g : TauCeti.HardySpace) :
      TauCeti.hardyShift (DeBrangesRovnyak.analyticToeplitz b g) =
        DeBrangesRovnyak.analyticToeplitz b (TauCeti.hardyShift g) := by
    rw [← DeBrangesRovnyak.analyticToeplitz_hInftyCoord, ← ContinuousLinearMap.comp_apply,
      ← DeBrangesRovnyak.analyticToeplitz_mul, mul_comm, DeBrangesRovnyak.analyticToeplitz_mul,
      ContinuousLinearMap.comp_apply]
  have hU_comm : Commute U (TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) := by
    rw [← TauCeti.hardyShift_def, Commute, SemiconjBy, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def]
    refine ContinuousLinearMap.ext fun x ↦ hdense.induction (x := x) (fun y ⟨g, hg⟩ ↦ ?_)
      (isClosed_eq (by fun_prop) (by fun_prop))
    subst hg; simp only [ContinuousLinearMap.comp_apply]
    rw [hU_eq, hcomm_S a₁ g, hU_eq, hcomm_S a₂ g]
  obtain ⟨θ, hθ_eq, _⟩ := (TauCeti.existsUnique_toeplitz_eq_iff_commute U).mpr hU_comm
  let φ : HInftyBanachAlg (ball (0 : ℂ) 1) := hInftyBoundaryEquiv.symm θ
  have hU_φ : U = DeBrangesRovnyak.analyticToeplitz φ := by
    rw [DeBrangesRovnyak.analyticToeplitz_def, AlgEquiv.apply_symm_apply, hθ_eq]
  have hφ_norm : ‖φ‖ ≤ 1 := by
    rw [← DeBrangesRovnyak.norm_analyticToeplitz, ← hU_φ]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  have hop : DeBrangesRovnyak.analyticToeplitz (φ * a₁) = A₂ := by
    rw [DeBrangesRovnyak.analyticToeplitz_mul, ← hU_φ]; exact ContinuousLinearMap.ext hU_eq
  exact ⟨φ, hφ_norm, hInftyBoundaryEquiv.injective <| Subtype.ext <| TauCeti.toeplitz_injective hop⟩

private lemma isOuterElement_smul_circle {c : ℂ} (hc : ‖c‖ = 1)
    {v : HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : IsOuterElement v) : IsOuterElement (c • v) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hae_norm : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue (c • v) t‖ = ‖radialBoundaryValue v t‖ :=
    hv.2.1.mono fun t ⟨L, hL⟩ ↦ by
      rw [(hL.smul c).radialBoundaryValue_eq, hL.radialBoundaryValue_eq, norm_mul, hc, one_mul]
  refine ⟨fun z ↦ mul_ne_zero hc0 (hv.apply_ne_zero z),
    hv.2.1.mono fun t ⟨L, hL⟩ ↦ ⟨c * L, hL.smul c⟩,
    (hae_norm.and hv.2.2.1).mono fun t ⟨hn, hne⟩ ↦ norm_ne_zero_iff.mp (hn.trans_ne
      (norm_ne_zero_iff.mpr hne)),
    hv.2.2.2.1.congr (hae_norm.mono fun _ ht ↦ (congrArg Real.log ht).symm), ?_⟩
  rw [show ‖(c • v).val ⟨0, mem_ball_self zero_lt_one⟩‖ = ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ by
    change ‖c * v.val _‖ = _; rw [norm_mul, hc, one_mul], hv.2.2.2.2]
  exact integral_congr_ae (hae_norm.mono fun _ ht ↦ (congrArg Real.log ht).symm)

/-- **Existence and Uniqueness of Pythagorean Mates.** Every non-extreme element
$b \in \overline{B}_{H^\infty}(0, 1)$ admits a unique outer mate $a \in H^\infty_b(B(0, 1))$
forming a Pythagorean pair $(a, b)$. -/
theorem existsUnique_isPythagoreanPair {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    ∃! a : HInftyBanachAlg (ball (0 : ℂ) 1), IsPythagoreanPair a b := by
  have hb_norm : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  obtain ⟨hae_lt, hint⟩ := (not_mem_extremePoints_closedBall_hInfty_iff_integrable hb).mp hnon
  obtain ⟨v, hv_norm, hv_bd, hv_out⟩ :=
    exists_outer_norm_le_and_ae_radialBoundaryValue_eq (hint.const_mul (1 / 2 : ℝ)) (M := 0)
      (hae_lt.mono fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by nlinarith [norm_nonneg (radialBoundaryValue b t),
          (norm_radialBoundaryValue_le_norm b t).trans hb_norm])
          (by nlinarith [sq_nonneg ‖radialBoundaryValue b t‖])))
  rw [Real.exp_zero] at hv_norm
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩; let v0 : ℂ := v.val z0
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr (hv_out.apply_ne_zero z0)
  let c : ℂ := starRingEnd ℂ v0 / (‖v0‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]; rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hv0_pos.le,
      div_self hv0_pos.ne']
  let a₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := c • v
  have ha₀_0 : evalHInftyDisc a₀ 0 = (‖v0‖ : ℂ) := by
    rw [evalHInftyDisc_smul, evalHInftyDisc_def, bcfZeroExtend_of_mem v.val z0.property]
    change (starRingEnd ℂ v0 / (‖v0‖ : ℂ)) * v0 = (‖v0‖ : ℂ)
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hv0_pos.ne')]
  have ha₀_pair : IsPythagoreanPair a₀ b := by
    refine ⟨by dsimp only [a₀]; rw [norm_smul, hc_norm, one_mul]; exact hv_norm, hb_norm,
      isOuterElement_smul_circle hc_norm hv_out, by rw [ha₀_0, Complex.ofReal_re]; exact hv0_pos,
      by rw [ha₀_0, Complex.ofReal_im], ?_⟩
    filter_upwards [hv_out.2.1, hv_bd, hae_lt] with t ⟨Lv, hLv⟩ hvt hlt
    have hd_pos : 0 < 1 - ‖radialBoundaryValue b t‖ ^ 2 := by
      nlinarith [norm_nonneg (radialBoundaryValue b t),
        (norm_radialBoundaryValue_le_norm b t).trans hb_norm]
    rw [(hLv.smul c).radialBoundaryValue_eq, norm_mul, hc_norm, one_mul,
      ← hLv.radialBoundaryValue_eq, hvt, ← Real.exp_natCast_mul]
    rw [show ((2 : ℕ) : ℝ) * (1 / 2 * Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2)) =
      Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2) by ring, Real.exp_log hd_pos]; ring
  refine ⟨a₀, ha₀_pair, fun a₁ ha₁ ↦ ?_⟩
  have hae_eq : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖radialBoundaryValue a₀ t‖ = ‖radialBoundaryValue a₁ t‖ := by
    filter_upwards [ha₀_pair.2.2.2.2.2, ha₁.2.2.2.2.2] with t h0t h1t
    nlinarith [norm_nonneg (radialBoundaryValue a₀ t), norm_nonneg (radialBoundaryValue a₁ t)]
  obtain ⟨φ₁, hφ₁_norm, hφ₁_eq⟩ := exists_contraction_mul_eq_of_isOuterElement ha₁.2.2.1 hae_eq
  obtain ⟨φ₂, hφ₂_norm, hφ₂_eq⟩ :=
    exists_contraction_mul_eq_of_isOuterElement ha₀_pair.2.2.1 (hae_eq.mono fun _ h ↦ h.symm)
  have hprod0 : evalHInftyDisc φ₁ 0 * evalHInftyDisc φ₂ 0 = 1 := by
    have hval := congrArg (fun x ↦ evalHInftyDisc x 0) (by rw [mul_assoc, hφ₂_eq, hφ₁_eq] :
      (φ₁ * φ₂) * a₀ = a₀)
    rw [evalHInftyDisc_mul_of_mem _ _ z0.property,
      evalHInftyDisc_mul_of_mem _ _ z0.property] at hval
    have ha₀_nz : evalHInftyDisc a₀ 0 ≠ 0 := by
      rw [evalHInftyDisc_def, bcfZeroExtend_of_mem a₀.val z0.property]
      exact ha₀_pair.2.2.1.apply_ne_zero z0
    exact mul_right_cancel₀ ha₀_nz (hval.trans (one_mul _).symm)
  have hφ₁_0_norm : 1 ≤ ‖evalHInftyDisc φ₁ 0‖ := by
    have h0 := congrArg Norm.norm hprod0; rw [norm_mul, norm_one] at h0
    have h2 : ‖evalHInftyDisc φ₂ 0‖ ≤ 1 := (norm_evalHInftyDisc_le φ₂ 0).trans hφ₂_norm
    nlinarith [norm_nonneg (evalHInftyDisc φ₁ 0)]
  have hφ₁_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
        (differentiableOn_evalHInftyDisc φ₁) z0.property
    fun w _ ↦ ((norm_evalHInftyDisc_le φ₁ w).trans hφ₁_norm).trans hφ₁_0_norm
  have h0_eq := congrArg (fun x ↦ evalHInftyDisc x 0) hφ₁_eq
  rw [evalHInftyDisc_mul_of_mem _ _ z0.property] at h0_eq
  have ha₁_0 : evalHInftyDisc a₁ 0 = ((evalHInftyDisc a₁ 0).re : ℂ) :=
    Complex.ext rfl (by simp [ha₁.2.2.2.2.1])
  have ha₀_0' : evalHInftyDisc a₀ 0 = ((evalHInftyDisc a₀ 0).re : ℂ) :=
    Complex.ext rfl (by simp [ha₀_pair.2.2.2.2.1])
  have hφ₁_0_val : evalHInftyDisc φ₁ 0 = 1 := by
    have hre₁ := ha₁.2.2.2.1; have hre₀ := ha₀_pair.2.2.2.1
    have hdiv : evalHInftyDisc φ₁ 0 =
        (((evalHInftyDisc a₀ 0).re / (evalHInftyDisc a₁ 0).re : ℝ) : ℂ) := by
      rw [ha₁_0, ha₀_0'] at h0_eq; push_cast
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hre₁.ne') (by simpa using h0_eq)
    have hn1 : ‖evalHInftyDisc φ₁ 0‖ = 1 :=
      le_antisymm ((norm_evalHInftyDisc_le φ₁ 0).trans hφ₁_norm) hφ₁_0_norm
    rw [hdiv, Complex.norm_of_nonneg (div_nonneg hre₀.le hre₁.le)] at hn1
    rw [hdiv, hn1, Complex.ofReal_one]
  have hφ₁_one : φ₁ = 1 := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
    have hz := (hφ₁_const z.property).trans hφ₁_0_val
    rwa [evalHInftyDisc_def, bcfZeroExtend_of_mem φ₁.val z.property] at hz
  rw [hφ₁_one, one_mul] at hφ₁_eq; exact hφ₁_eq

/-- The canonical outer *Pythagorean mate* $a \in H^\infty_b(B(0, 1))$ associated to a non-extreme
element $b \in \overline{B}_{H^\infty}(0, 1)$ (returning `0` otherwise). -/
noncomputable def pythagoreanMate
    (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : HInftyBanachAlg (ball (0 : ℂ) 1) := by
  classical
  exact if h : b ∈ closedBall 0 1 ∧ b ∉ extremePoints ℝ (closedBall 0 1) then
    (existsUnique_isPythagoreanPair h.1 h.2).choose else 0
/-- Explicit definition of `Complex.pythagoreanMate`. -/
theorem pythagoreanMate_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    pythagoreanMate b = by
      classical
      exact if h : b ∈ closedBall 0 1 ∧ b ∉ extremePoints ℝ (closedBall 0 1) then
        (existsUnique_isPythagoreanPair h.1 h.2).choose else 0 := by rfl

/-- For every non-extreme $b \in H^\infty_1$, `(pythagoreanMate b, b)` is a Pythagorean pair. -/
theorem isPythagoreanPair_pythagoreanMate {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    IsPythagoreanPair (pythagoreanMate b) b := by
  classical
  rw [pythagoreanMate_def, dite_eq_left_of_eq_true (eq_true ⟨hb, hnon⟩)]
  exact (existsUnique_isPythagoreanPair hb hnon).choose_spec.1

/-- Uniqueness of `Complex.pythagoreanMate`: if $(a, b)$ is any Pythagorean pair, then
$a = \mathrm{pythagoreanMate}(b)$. -/
theorem eq_pythagoreanMate_of_isPythagoreanPair {a b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h : IsPythagoreanPair a b) : a = pythagoreanMate b := by
  have hb : b ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr h.2.1
  have hnon : b ∉ extremePoints ℝ (closedBall 0 1) := by
    rw [not_mem_extremePoints_closedBall_hInfty_iff_integrable hb]
    have hae_lt : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue b t‖ < 1 := by
      filter_upwards [h.2.2.2.2.2, h.2.2.1.2.2.1] with t hpy hne
      have hpos : 0 < ‖radialBoundaryValue a t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      nlinarith [norm_nonneg (radialBoundaryValue b t)]
    refine ⟨hae_lt, (h.2.2.1.2.2.2.1.const_mul 2).congr ?_⟩
    filter_upwards [h.2.2.2.2.2, h.2.2.1.2.2.1] with t hpy hne
    have h1 : 1 - ‖radialBoundaryValue b t‖ ^ 2 = ‖radialBoundaryValue a t‖ ^ 2 := by linarith
    change 2 * Real.log ‖radialBoundaryValue a t‖ = Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2)
    rw [h1, Real.log_pow, Nat.cast_ofNat]
  exact (existsUnique_isPythagoreanPair hb hnon).unique h
    (isPythagoreanPair_pythagoreanMate hb hnon)

/-- The outer mate $a$ in a Pythagorean pair $(a, b)$ vanishes nowhere on $B(0, 1)$. -/
theorem IsPythagoreanPair.evalHInftyDisc_ne_zero {a b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h : IsPythagoreanPair a b) : ∀ w ∈ ball (0 : ℂ) 1, evalHInftyDisc a w ≠ 0 := fun w hw ↦ by
  rw [evalHInftyDisc_def, bcfZeroExtend_of_mem a.val hw]; exact h.2.2.1.apply_ne_zero ⟨w, hw⟩

/-- Operator Pythagorean identity $T_a^\dagger T_a + T_b^\dagger T_b = 1$ on `TauCeti.HardySpace`.
-/
theorem IsPythagoreanPair.adjoint_analyticToeplitz_comp_add_eq_one
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (h : IsPythagoreanPair a b) :
    (DeBrangesRovnyak.analyticToeplitz a)† ∘L DeBrangesRovnyak.analyticToeplitz a +
      (DeBrangesRovnyak.analyticToeplitz b)† ∘L DeBrangesRovnyak.analyticToeplitz b = 1 := by
  let α : LinfT := hInftyBoundaryEquiv a; let β : LinfT := hInftyBoundaryEquiv b
  rw [DeBrangesRovnyak.analyticToeplitz_def, DeBrangesRovnyak.analyticToeplitz_def,
    TauCeti.adjoint_toeplitz, TauCeti.adjoint_toeplitz,
    TauCeti.toeplitz_comp_of_analytic (star α) α
      ((TauCeti.mem_hardyMultiplierAlgebra_iff α).mp (hInftyBoundaryEquiv a).property),
    TauCeti.toeplitz_comp_of_analytic (star β) β
      ((TauCeti.mem_hardyMultiplierAlgebra_iff β).mp (hInftyBoundaryEquiv b).property), ← map_add]
  have hone : star α * α + star β * β = 1 := Lp.ext <| by
    have hpy : ∀ᵐ t ∂μT, ‖radialBoundaryValue a t‖ ^ 2 + ‖radialBoundaryValue b t‖ ^ 2 = 1 :=
      haar_vol ▸ h.2.2.2.2.2
    filter_upwards [Lp.coeFn_add (star α * α) (star β * β), Lp.coeFn_mul (star α) α,
      Lp.coeFn_mul (star β) β, Lp.coeFn_star α, Lp.coeFn_star β, ae_hInftyBoundaryEquiv a,
      ae_hInftyBoundaryEquiv b, Lp.coeFn_one (E := ℂ) (μ := μT), hpy]
      with t hadd hma hmb hsa hsb ha hb h1 hp
    rw [hadd, Pi.add_apply, hma, hmb, Pi.mul_apply, Pi.mul_apply, hsa, hsb, Pi.star_apply,
      Pi.star_apply, RCLike.star_def, ha, hb, Complex.conj_mul', Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hp, Complex.ofReal_one]
    exact h1.symm
  rw [hone, show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm,
    TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.one_def]

/-- The analytic Toeplitz operator $T_a$ of the outer mate in $(a, b)$ has dense range. -/
theorem IsPythagoreanPair.denseRange_analyticToeplitz {a b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h : IsPythagoreanPair a b) : DenseRange (DeBrangesRovnyak.analyticToeplitz a) :=
  denseRange_analyticToeplitz_of_isOuterElement h.2.2.1

/-- The adjoint Toeplitz operator $T_a^\dagger$ of the outer mate in $(a, b)$ is injective. -/
theorem IsPythagoreanPair.injective_adjoint_analyticToeplitz
    {a b : HInftyBanachAlg (ball (0 : ℂ) 1)} (h : IsPythagoreanPair a b) :
    Function.Injective ((DeBrangesRovnyak.analyticToeplitz a)†) := by
  change Function.Injective (((DeBrangesRovnyak.analyticToeplitz a)† :
      TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
        TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)
  rw [← LinearMap.ker_eq_bot]; change ((DeBrangesRovnyak.analyticToeplitz a)†).ker = ⊥
  rw [← ContinuousLinearMap.orthogonal_range, ← Submodule.orthogonal_closure,
    (Submodule.dense_iff_topologicalClosure_eq_top
      (s := (DeBrangesRovnyak.analyticToeplitz a).range)).mp h.denseRange_analyticToeplitz]
  exact Submodule.top_orthogonal_eq_bot

/-! ### Helson–Lowdenslager Szegő density theorem -/

private lemma neg_log_eval_zero_le_harnack
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf_norm : ‖f‖ ≤ 1)
    (hf_nz : ∀ z ∈ ball (0 : ℂ) 1, evalHInftyDisc f z ≠ 0) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) :
    -Real.log ‖evalHInftyDisc f 0‖ ≤
      ((1 + ‖ω‖) / (1 - ‖ω‖)) * (-Real.log ‖evalHInftyDisc f ω‖) := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) := contractibleSpace_ball (E := ℂ) zero_lt_one
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (differentiableOn_evalHInftyDisc f) (by rintro ⟨z, hz, hz0⟩; exact hf_nz z hz hz0)
  let F : ℂ → ℂ := fun z ↦ -L z
  have hFre_eq (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (F z).re = -Real.log ‖evalHInftyDisc f z‖ := by
    have hlog := congrArg Real.log (show Real.exp (L z).re = ‖evalHInftyDisc f z‖ by
      rw [← Complex.norm_exp]; exact congrArg Norm.norm (hLeq hz))
    rw [Real.log_exp] at hlog; dsimp only [F]; rw [Complex.neg_re, hlog]
  have hFre_nn (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : 0 ≤ (F z).re := by
    rw [hFre_eq z hz, neg_nonneg]
    exact Real.log_nonpos (norm_pos_iff.mpr (hf_nz z hz)).le
      ((norm_evalHInftyDisc_le f z).trans hf_norm)
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hLd.neg hFre_nn
  have h0_re : (F 0).re = μ.real univ := by
    simpa [F] using congrArg Complex.re (hrep 0 (mem_ball_self zero_lt_one))
  have hω_lt : ‖ω‖ < 1 := mem_ball_zero_iff.mp hω
  have hω_re_ge : ((1 - ‖ω‖) / (1 + ‖ω‖)) * μ.real univ ≤ (F ω).re := by
    have h1 := congrArg Complex.re (hrep ω hω)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h1
    have hcont : Continuous fun z : Circle ↦ ((z : ℂ) + ω) / ((z : ℂ) - ω) :=
      (continuous_subtypeVal.add continuous_const).div
        (continuous_subtypeVal.sub continuous_const) fun z hz ↦ by
          rw [sub_eq_zero] at hz
          have h1' : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
          rw [← hz, h1'] at hω_lt; exact lt_irrefl 1 hω_lt
    have hint : Integrable (fun z : Circle ↦ ((z : ℂ) + ω) / ((z : ℂ) - ω)) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (F ω).re = (μ.herglotzTransform ω).re from h1, Measure.herglotzTransform_def,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    calc ((1 - ‖ω‖) / (1 + ‖ω‖)) * μ.real univ
        = ∫ _ : Circle, (1 - ‖ω‖) / (1 + ‖ω‖) ∂μ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z : Circle, (((z : ℂ) + ω) / ((z : ℂ) - ω)).re ∂μ :=
          integral_mono (integrable_const _) (Complex.reCLM.integrable_comp hint) fun z ↦ by
            simpa [herglotzRieszKernel_def] using
              le_re_herglotzRieszKernel (c := 0) (R := 1) (z := (z : ℂ)) (by simp) hω
  rw [← hFre_eq 0 (mem_ball_self zero_lt_one), ← hFre_eq ω hω, h0_re]
  have hpos1 : 0 < 1 - ‖ω‖ := sub_pos.mpr hω_lt; have hpos2 : 0 < 1 + ‖ω‖ := by positivity
  have hmul : (1 - ‖ω‖) * μ.real univ ≤ (1 + ‖ω‖) * (F ω).re := by
    have h2 := mul_le_mul_of_nonneg_left hω_re_ge hpos2.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hpos2.ne'] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos1]; linarith

private lemma eval_defect_step {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb_norm : ‖b‖ ≤ 1) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ u : TauCeti.HardySpace,
      ‖u.diskFunction ω‖ ^ 2 ≤ K * (‖u‖ ^ 2 - ‖DeBrangesRovnyak.analyticToeplitz b u‖ ^ 2))
    {w : UnitAddCircle → ℝ} (hw_def : ∀ t, w t = 1 - ‖radialBoundaryValue b t‖ ^ 2)
    (hw_meas : AEMeasurable w volume) (n : ℕ) :
    let ψ : UnitAddCircle → ℝ := fun t ↦ (w t + 1 / ((n : ℝ) + 2)) / 2
    Integrable (fun t ↦ -Real.log (ψ t)) volume ∧
      ∫⁻ t : UnitAddCircle, ENNReal.ofReal (-Real.log (ψ t)) ≤
        ENNReal.ofReal (((1 + ‖ω‖) / (1 - ‖ω‖)) * Real.log (2 * K + 1)) := by
  intro ψ
  have hw_nn (t : UnitAddCircle) : 0 ≤ w t := by
    rw [hw_def]; nlinarith [norm_nonneg (radialBoundaryValue b t),
      (norm_radialBoundaryValue_le_norm b t).trans hb_norm]
  have hw_le1 (t : UnitAddCircle) : w t ≤ 1 := by
    rw [hw_def]; nlinarith [sq_nonneg ‖radialBoundaryValue b t‖]
  have hlow : 0 < 1 / (2 * ((n : ℝ) + 2)) := by positivity
  have hψ_pos (t : UnitAddCircle) : 1 / (2 * ((n : ℝ) + 2)) ≤ ψ t := by
    have : 1 / (2 * ((n : ℝ) + 2)) = (1 / ((n : ℝ) + 2)) / 2 := by rw [div_div, mul_comm]
    dsimp only [ψ]; linarith [hw_nn t]
  have hψ_le1 (t : UnitAddCircle) : ψ t ≤ 1 := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ψ]; linarith [hw_le1 t]
  have hψ_int : Integrable (fun t ↦ -Real.log (ψ t)) volume := by
    refine (integrable_const (-Real.log (1 / (2 * ((n : ℝ) + 2))))).mono'
      ((Real.measurable_log.comp_aemeasurable
        ((hw_meas.add_const _).div_const 2)).neg).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    have hp : 0 < ψ t := lt_of_lt_of_le hlow (hψ_pos t)
    rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le (hψ_le1 t))),
      neg_le_neg_iff]; exact Real.log_le_log hlow (hψ_pos t)
  refine ⟨hψ_int, ?_⟩
  obtain ⟨fn, hfn_norm, hfn_bd, hfn_out⟩ := exists_outer_norm_le_and_ae_radialBoundaryValue_eq
    (hψ_int.neg.const_mul (1 / 2 : ℝ)) (M := 0) (Eventually.of_forall fun t ↦ by
      simp only [Pi.neg_apply, neg_neg]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (lt_of_lt_of_le hlow (hψ_pos t)).le (hψ_le1 t)))
  rw [Real.exp_zero] at hfn_norm
  have hfn_unit : IsUnit fn := isUnit_of_isOuterElement_of_ae_le_norm hfn_out
    (Real.sqrt_pos.mpr hlow) (hfn_bd.mono fun t ht ↦ by
      rw [ht, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlow]; refine Real.exp_le_exp.mpr ?_
      have hlog_le := Real.log_le_log hlow (hψ_pos t)
      change Real.log (1 / (2 * ((n : ℝ) + 2))) * (1 / 2 : ℝ) ≤
        (1 / 2 : ℝ) * (- -Real.log (ψ t)); linarith)
  obtain ⟨hn, hmul_one⟩ := isUnit_iff_exists_inv.mp hfn_unit
  let u : TauCeti.HardySpace := DeBrangesRovnyak.analyticToeplitz hn (TauCeti.hardyBasis 0)
  have hdef_le : ‖u‖ ^ 2 - ‖DeBrangesRovnyak.analyticToeplitz b u‖ ^ 2 ≤ 2 := by
    have hu_ae : ((u : TauCeti.HardySpace) : L2T) =ᵐ[μT] radialBoundaryValue hn :=
      coe_toeplitz_hInftyBoundaryEquiv_zero_ae hn
    have hbu_ae : ((DeBrangesRovnyak.analyticToeplitz b u : TauCeti.HardySpace) : L2T) =ᵐ[μT]
        fun t ↦ radialBoundaryValue b t * radialBoundaryValue hn t := by
      filter_upwards [coe_analyticToeplitz_apply_ae b u, hu_ae] with t h1 h2; rw [h1, h2]
    have hprod_ae : ∀ᵐ t ∂μT, ‖radialBoundaryValue hn t‖ ^ 2 = (ψ t)⁻¹ := by
      have h1 : ∀ᵐ t ∂μT, ‖radialBoundaryValue fn t‖ * ‖radialBoundaryValue hn t‖ = 1 :=
        haar_vol ▸ ((fatouRadialLimitProperty fn).and (fatouRadialLimitProperty hn)).mono
          fun t ⟨⟨L1, hL1⟩, ⟨L2, hL2⟩⟩ ↦ by
            have hm := hL1.mul hL2; rw [hmul_one] at hm
            have hv := congrArg Norm.norm hm.radialBoundaryValue_eq
            rw [radialBoundaryValue_one, norm_one, norm_mul, ← hL1.radialBoundaryValue_eq,
              ← hL2.radialBoundaryValue_eq] at hv; exact hv.symm
      have hbd' : ∀ᵐ t ∂μT, ‖radialBoundaryValue fn t‖ =
          Real.exp ((1 / 2 : ℝ) * Real.log (ψ t)) :=
        haar_vol ▸ hfn_bd.mono fun t ht ↦ by simpa [Pi.neg_apply] using ht
      filter_upwards [h1, hbd'] with t hmul_t hfn_t
      have hfn_sq : ‖radialBoundaryValue fn t‖ ^ 2 = ψ t := by
        rw [hfn_t, ← Real.exp_natCast_mul,
          show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log (ψ t)) = Real.log (ψ t) by ring,
          Real.exp_log (lt_of_lt_of_le hlow (hψ_pos t))]
      have := congrArg (· ^ 2) hmul_t; rw [mul_pow, one_pow, hfn_sq] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [← Submodule.norm_coe, ← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq,
      ← Lp.integral_norm_sq_eq_norm_sq, ← integral_sub (Lp.memLp (u : L2T)).norm.integrable_sq
        (Lp.memLp ((DeBrangesRovnyak.analyticToeplitz b u :
          TauCeti.HardySpace) : L2T)).norm.integrable_sq]
    calc ∫ t : UnitAddCircle, (‖(u : L2T) t‖ ^ 2 -
          ‖((DeBrangesRovnyak.analyticToeplitz b u : TauCeti.HardySpace) : L2T) t‖ ^ 2) ∂μT
        ≤ ∫ _ : UnitAddCircle, (2 : ℝ) ∂μT := integral_mono_ae
          ((Lp.memLp _).norm.integrable_sq.sub (Lp.memLp _).norm.integrable_sq)
          (integrable_const 2) (by
            filter_upwards [hu_ae, hbu_ae, hprod_ae] with t hut hbut hinv
            have hp : 0 < ψ t := lt_of_lt_of_le hlow (hψ_pos t)
            change ‖(u : L2T) t‖ ^ 2 -
              ‖((DeBrangesRovnyak.analyticToeplitz b u : TauCeti.HardySpace) : L2T) t‖ ^ 2 ≤ 2
            rw [hut, hbut, norm_mul, mul_pow,
              show ‖radialBoundaryValue hn t‖ ^ 2 -
                ‖radialBoundaryValue b t‖ ^ 2 * ‖radialBoundaryValue hn t‖ ^ 2 =
                w t * ‖radialBoundaryValue hn t‖ ^ 2 by rw [hw_def]; ring, hinv,
              mul_inv_le_iff₀ hp]
            dsimp only [ψ]; have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith)
      _ = 2 := by simp [μT]
  have hu_ω : ‖evalHInftyDisc fn ω‖ ^ 2 * ‖u.diskFunction ω‖ ^ 2 = 1 := by
    have hw1 : evalHInftyDisc fn ω * evalHInftyDisc hn ω = 1 := by
      rw [← evalHInftyDisc_mul_of_mem fn hn hω, hmul_one, evalHInftyDisc_one_of_mem hω]
    have hud : u.diskFunction ω = evalHInftyDisc hn ω :=
      diskFunction_toeplitz_hInftyBoundaryEquiv_zero hn hω
    rw [hud, ← mul_pow, ← norm_mul, hw1, norm_one, one_pow]
  have hfn_ω_nz (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : evalHInftyDisc fn z ≠ 0 := by
    rw [evalHInftyDisc_def, bcfZeroExtend_of_mem fn.val hz]; exact hfn_out.apply_ne_zero ⟨z, hz⟩
  have hlog_ω : -Real.log ‖evalHInftyDisc fn ω‖ ≤ (1 / 2 : ℝ) * Real.log (2 * K + 1) := by
    have h1 : 1 ≤ ‖evalHInftyDisc fn ω‖ ^ 2 * (2 * K + 1) := by
      have h2 := (hbd u).trans (mul_le_mul_of_nonneg_left hdef_le hK)
      nlinarith [sq_nonneg ‖evalHInftyDisc fn ω‖]
    have hlog := Real.log_le_log zero_lt_one h1
    rw [Real.log_one, Real.log_mul (sq_pos_of_pos (norm_pos_iff.mpr (hfn_ω_nz ω hω))).ne'
      (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  have hharn := (neg_log_eval_zero_le_harnack hfn_norm hfn_ω_nz hω).trans
    (mul_le_mul_of_nonneg_left hlog_ω
      (div_nonneg (by positivity) (sub_pos.mpr (mem_ball_zero_iff.mp hω)).le))
  have hint_eq : ∫ t : UnitAddCircle, (-Real.log (ψ t)) =
      2 * (-Real.log ‖evalHInftyDisc fn 0‖) := by
    have h0 : evalHInftyDisc fn 0 = fn.val ⟨0, mem_ball_self zero_lt_one⟩ := by
      rw [evalHInftyDisc_def, bcfZeroExtend_of_mem fn.val (mem_ball_self zero_lt_one)]
    rw [h0, hfn_out.2.2.2.2, show 2 * -∫ t : UnitAddCircle, Real.log ‖radialBoundaryValue fn t‖ =
      ∫ t : UnitAddCircle, (-2 : ℝ) * Real.log ‖radialBoundaryValue fn t‖ by
        rw [integral_const_mul]; ring]
    refine integral_congr_ae (hfn_bd.mono fun t ht ↦ ?_)
    change -Real.log (ψ t) = -2 * Real.log ‖radialBoundaryValue fn t‖
    rw [ht, Real.log_exp]; simp only [Pi.neg_apply]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (Eventually.of_forall fun t ↦
    neg_nonneg.mpr (Real.log_nonpos (lt_of_lt_of_le hlow (hψ_pos t)).le (hψ_le1 t)))]
  exact ENNReal.ofReal_le_ofReal (hint_eq.trans_le (by linarith))

/-- **Helson–Lowdenslager Szegő Density Theorem.** If $b \in \overline{B}_{H^\infty}(0, 1)$ admits
an interior point $\omega \in B(0, 1)$ and $K \ge 0$ such that
$\|u(\omega)\|^2 \le K (\|u\|^2 - \|T_b u\|^2)$ for all $u \in H^2(\mathbb{T})$, then $b$ is not an
extreme point of $H^\infty_1$. -/
theorem not_mem_extremePoints_of_eval_le_defect {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ u : TauCeti.HardySpace,
      ‖u.diskFunction ω‖ ^ 2 ≤ K * (‖u‖ ^ 2 - ‖DeBrangesRovnyak.analyticToeplitz b u‖ ^ 2)) :
    b ∉ extremePoints ℝ (closedBall 0 1) := by
  have hb_norm : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  rw [not_mem_extremePoints_closedBall_hInfty_iff hb]
  let w : UnitAddCircle → ℝ := fun t ↦ 1 - ‖radialBoundaryValue b t‖ ^ 2
  have hw_nn (t : UnitAddCircle) : 0 ≤ w t := by
    dsimp only [w]; nlinarith [norm_nonneg (radialBoundaryValue b t),
      (norm_radialBoundaryValue_le_norm b t).trans hb_norm]
  have hw_meas : AEMeasurable w volume := aemeasurable_const.sub
    ((integrable_radialBoundaryValue_hInfty b).aestronglyMeasurable.norm.aemeasurable.pow_const 2)
  let ψ : ℕ → UnitAddCircle → ℝ := fun n t ↦ (w t + 1 / ((n : ℝ) + 2)) / 2
  have hstep (n : ℕ) := eval_defect_step hb_norm hω hK hbd (fun _ ↦ rfl) hw_meas n
  have hpoint (t : UnitAddCircle) :
      (if ‖radialBoundaryValue b t‖ < 1 then
        ENNReal.ofReal (-Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2))
      else ⊤) ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (-Real.log (ψ n t))) atTop := by
    by_cases hlt : ‖radialBoundaryValue b t‖ < 1
    · rw [ite_eq_left hlt]
      have hwt_pos : 0 < w t := by dsimp only [w]; nlinarith [norm_nonneg (radialBoundaryValue b t)]
      have hlim_ψ : Tendsto (fun n : ℕ ↦ ψ n t) atTop (𝓝 (w t / 2)) := by
        simpa [ψ] using (tendsto_const_nhds.add tendsto_one_div_add_two).div_const 2
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (-Real.log (ψ n t))) atTop
          (𝓝 (ENNReal.ofReal (-Real.log (w t / 2)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((Real.continuousAt_log (half_pos hwt_pos).ne').tendsto.comp hlim_ψ).neg)
      rw [hlim.liminf_eq]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (half_pos hwt_pos)
        (half_le_self hwt_pos.le)))
    · rw [ite_eq_right hlt, top_le_iff]
      have hwt0 : w t = 0 := le_antisymm (by
        have hge : 1 ≤ ‖radialBoundaryValue b t‖ := not_lt.mp hlt
        dsimp only [w]; nlinarith) (hw_nn t)
      have hlim_top : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (-Real.log (ψ n t))) atTop (𝓝 ⊤) := by
        have h1 : ∀ n : ℕ, -Real.log (ψ n t) = Real.log (2 * ((n : ℝ) + 2)) := fun n ↦ by
          dsimp only [ψ]; rw [hwt0, zero_add, one_div, div_eq_mul_inv, ← mul_inv,
            mul_comm ((n : ℝ) + 2) 2, Real.log_inv, neg_neg]
        simp_rw [h1]
        exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_log_atTop.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two))
      exact hlim_top.liminf_eq
  calc boundaryDefectNegLogIntegral b
      ≤ ∫⁻ t : UnitAddCircle, liminf (fun n : ℕ ↦ ENNReal.ofReal (-Real.log (ψ n t))) atTop :=
        lintegral_mono hpoint
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ t : UnitAddCircle, ENNReal.ofReal (-Real.log (ψ n t))) atTop :=
        lintegral_liminf_le' fun n ↦
          ENNReal.measurable_ofReal.comp_aemeasurable (hstep n).1.aemeasurable
    _ ≤ ENNReal.ofReal (((1 + ‖ω‖) / (1 - ‖ω‖)) * Real.log (2 * K + 1)) :=
        liminf_le_of_le (by isBoundedDefault) fun _ hb' ↦ by
          obtain ⟨n, hn⟩ := hb'.exists; exact hn.trans (hstep n).2
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### Rational Schur functions and non-extremality -/

/-- An element $b \in H^\infty_b(B(0, 1))$ is *rational* if there exist polynomials
$p, q \in \mathbb{C}[X]$ with $q \ne 0$ such that $b(z) q(z) = p(z)$ for all $z \in B(0, 1)$. -/
def IsRationalHInfty (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, evalHInftyDisc b z * q.eval z = p.eval z
/-- Explicit formula for `Complex.IsRationalHInfty`. -/
theorem isRationalHInfty_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsRationalHInfty b = (∃ p q : ℂ[X], q ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, evalHInftyDisc b z * q.eval z = p.eval z) := by rfl
@[simp, grind =] theorem isRationalHInfty_iff {b : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsRationalHInfty b ↔ ∃ p q : ℂ[X], q ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, evalHInftyDisc b z * q.eval z = p.eval z := Iff.rfl

/-- Every rational element $b \in H^\infty_b(B(0, 1))$ admits a coprime polynomial representation
$b = p_0 / q_0$ on $B(0, 1)$ whose denominator $q_0$ has no zeros on $\overline{B}(0, 1)$. -/
theorem IsRationalHInfty.exists_coprime_ne_zero_closedBall
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsRationalHInfty b) :
    ∃ p₀ q₀ : ℂ[X], IsCoprime p₀ q₀ ∧ (∀ z ∈ closedBall (0 : ℂ) 1, q₀.eval z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1, evalHInftyDisc b z = p₀.eval z / q₀.eval z := by
  classical
  rcases hb with ⟨p, q, hq, heq⟩
  let g : ℂ[X] := GCDMonoid.gcd p q; have hg_ne : g ≠ 0 := gcd_ne_zero_of_right hq
  let p₀ : ℂ[X] := p / g; let q₀ : ℂ[X] := q / g
  have hcop : IsCoprime p₀ q₀ := isCoprime_div_gcd_div_gcd hq
  have hp_fac : g * p₀ = p := EuclideanDomain.mul_div_cancel' hg_ne (GCDMonoid.gcd_dvd_left p q)
  have hq_fac : g * q₀ = q := EuclideanDomain.mul_div_cancel' hg_ne (GCDMonoid.gcd_dvd_right p q)
  have heq₀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : evalHInftyDisc b z * q₀.eval z = p₀.eval z := by
    let δ : ℝ := (1 - ‖z‖) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz))
    let zk : ℕ → ℂ := fun k ↦ z + ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)
    have hzk_ball (k : ℕ) : zk k ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have h1 : δ / ((k : ℝ) + 2) ≤ δ := div_le_self hδ.le (by linarith)
      calc ‖zk k‖ ≤ ‖z‖ + ‖((δ / ((k : ℝ) + 2) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + δ / ((k : ℝ) + 2) := by rw [Complex.norm_of_nonneg (by positivity)]
        _ ≤ ‖z‖ + δ := by linarith
        _ < 1 := by dsimp [δ]; linarith [mem_ball_zero_iff.mp hz]
    have hzk_inj : Function.Injective zk := fun i j hij ↦ by
      have h1 := Complex.ofReal_injective (add_left_cancel hij)
      have h2 := inv_injective (mul_left_cancel₀ hδ.ne' (by simpa only [div_eq_mul_inv] using h1))
      exact Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ))
    have hfin : (zk ⁻¹' (g.roots.toFinset : Set ℂ)).Finite :=
      (g.roots.toFinset.finite_toSet).preimage hzk_inj.injOn
    have hev : ∀ᶠ k : ℕ in atTop, g.eval (zk k) ≠ 0 := by
      have hcof : ∀ᶠ k : ℕ in cofinite, g.eval (zk k) ≠ 0 :=
        Filter.Eventually.mono hfin.compl_mem_cofinite fun k hk h0 ↦
          hk (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr h0))
      rwa [← Nat.cofinite_eq_atTop]
    have hzk_lim : Tendsto zk atTop (𝓝 z) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.mul tendsto_one_div_add_two :
            Tendsto (fun k : ℕ ↦ δ * (1 / ((k : ℝ) + 2))) atTop (𝓝 0))).congr fun k ↦ by
          simp only [Function.comp_apply]; ring_nf
      simpa [zk] using tendsto_const_nhds.add h0
    refine tendsto_nhds_unique
      ((((differentiableOn_evalHInftyDisc b).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hz)).tendsto.comp hzk_lim).mul
        (q₀.continuous.continuousAt.tendsto.comp hzk_lim))
      ((p₀.continuous.continuousAt.tendsto.comp hzk_lim).congr' (hev.mono fun k hgk ↦ ?_))
    have hm := heq (zk k) (hzk_ball k)
    rw [← hp_fac, ← hq_fac, Polynomial.eval_mul, Polynomial.eval_mul] at hm
    dsimp only [Function.comp_apply]; exact mul_left_cancel₀ hgk (by linear_combination -hm)
  have hq₀_nz (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : q₀.eval z ≠ 0 := fun hqz0 ↦ by
    rcases hcop with ⟨u, v, huv⟩
    have hpz_nz : p₀.eval z ≠ 0 := fun hpz0 ↦ by
      have h1 := congrArg (Polynomial.eval z) huv; simp [hqz0, hpz0] at h1
    let zn : ℕ → ℂ := fun n ↦ (radialSeq n : ℂ) * z
    have hzn_ball (n : ℕ) : zn n ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (radialSeq_pos n).le]
      exact (mul_le_of_le_one_right (radialSeq_pos n).le
        (mem_closedBall_zero_iff.mp hz)).trans_lt (radialSeq_lt_one n)
    have hzn_lim : Tendsto zn atTop (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp tendsto_radialSeq).mul_const z
    have hp_le : ‖p₀.eval z‖ ≤ ‖b‖ * ‖q₀.eval z‖ :=
      le_of_tendsto_of_tendsto (tendsto_norm.comp (p₀.continuous.continuousAt.tendsto.comp hzn_lim))
        ((tendsto_norm.comp (q₀.continuous.continuousAt.tendsto.comp hzn_lim)).const_mul ‖b‖)
        (Eventually.of_forall fun n ↦ by
          change ‖p₀.eval (zn n)‖ ≤ ‖b‖ * ‖q₀.eval (zn n)‖
          rw [← heq₀ (zn n) (hzn_ball n), norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_evalHInftyDisc_le b (zn n)) (norm_nonneg _))
    rw [hqz0, norm_zero, mul_zero, norm_le_zero_iff] at hp_le; exact hpz_nz hp_le
  exact ⟨p₀, q₀, hcop, hq₀_nz, fun z hz ↦
    eq_div_of_mul_eq (hq₀_nz z (ball_subset_closedBall hz)) (heq₀ z hz)⟩

private def polyConjRecip (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (starRingEnd ℂ (P.coeff k)) * Polynomial.X ^ (d - k)

private lemma eval_polyConjRecip_of_norm_eq_one {d : ℕ} {P : ℂ[X]} (hdeg : P.natDegree ≤ d)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (polyConjRecip d P).eval ζ = ζ ^ d * starRingEnd ℂ (P.eval ζ) := by
  have hunit : ζ * starRingEnd ℂ ζ = 1 := by rw [Complex.mul_conj', hζ]; norm_num
  rw [polyConjRecip, Polynomial.eval_finsetSum,
    P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : ζ ^ d * (starRingEnd ℂ ζ) ^ k = ζ ^ (d - k) := by
    conv_lhs => rw [show d = (d - k) + k from (Nat.sub_add_cancel hkd).symm, pow_add, mul_assoc,
      ← mul_pow, hunit, one_pow, mul_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow]
  linear_combination starRingEnd ℂ (P.coeff k) * hpow.symm

private lemma volume_singleton_unitAddCircle (t : UnitAddCircle) :
    volume ({t} : Set UnitAddCircle) = 0 := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← AddCircle.volume_preimage_coe_eq_zero_iff]
  refine measure_mono_null (s := (((↑) : ℝ → UnitAddCircle) ⁻¹' {(x₀ : UnitAddCircle)}))
    (t := Set.range fun n : ℤ ↦ x₀ - (n : ℝ)) (fun x hx ↦ ?_)
    ((Set.countable_range _).measure_zero volume)
  rw [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff] at hx
  rcases hx with ⟨n, hn⟩; refine ⟨n, ?_⟩
  have h1 : (n : ℝ) = -x + x₀ := by simpa [zsmul_eq_mul] using hn
  linarith

/-- Every rational non-inner element $b \in \overline{B}_{H^\infty}(0, 1)$ is not an extreme point
of $H^\infty_1$. -/
theorem IsRationalHInfty.not_mem_extremePoints_of_not_isInnerElement
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hrat : IsRationalHInfty b) (hnin : ¬ IsInnerElement b) :
    b ∉ extremePoints ℝ (closedBall 0 1) := by
  classical
  have hb_norm : ‖b‖ ≤ 1 := mem_closedBall_zero_iff.mp hb
  obtain ⟨p₀, q₀, _, hq₀_nz, hb_div⟩ := hrat.exists_coprime_ne_zero_closedBall
  let R : ℂ → ℂ := fun z ↦ p₀.eval z / q₀.eval z
  have hrad_all (t : UnitAddCircle) : HasRadialBoundaryLimitAt b t (R (toC t)) := by
    have hcont : ContinuousAt R (toC t) := p₀.continuous.continuousAt.div
      q₀.continuous.continuousAt (hq₀_nz (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe]))
    have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * toC t) (𝓝[<] (1 : ℝ)) (𝓝 (toC t)) :=
      (((Complex.continuous_ofReal.mul continuous_const).tendsto' 1 (toC t) (by simp)).mono_left
        nhdsWithin_le_nhds)
    rw [hasRadialBoundaryLimitAt_iff]; refine (hcont.tendsto.comp hpath).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hrb : (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1.le]
      exact hr.2
    rw [Function.comp_apply, ← evalHInftyDisc_def, hb_div _ hrb]
  have hrbv (t : UnitAddCircle) : radialBoundaryValue b t = R (toC t) :=
    (hrad_all t).radialBoundaryValue_eq
  let d : ℕ := max p₀.natDegree q₀.natDegree
  let W : ℂ[X] := q₀ * polyConjRecip d q₀ - p₀ * polyConjRecip d p₀
  have hW_norm (t : UnitAddCircle) :
      ‖W.eval (toC t)‖ = ‖q₀.eval (toC t)‖ ^ 2 * (1 - ‖R (toC t)‖ ^ 2) := by
    have h1 : ‖toC t‖ = 1 := Circle.norm_coe _
    have hRt : ‖R (toC t)‖ ≤ 1 := by
      rw [← hrbv t]; exact (norm_radialBoundaryValue_le_norm b t).trans hb_norm
    have hq_nz : q₀.eval (toC t) ≠ 0 := hq₀_nz (toC t) (by rw [mem_closedBall_zero_iff, h1])
    have hp_le : ‖p₀.eval (toC t)‖ ^ 2 ≤ ‖q₀.eval (toC t)‖ ^ 2 := by
      have : ‖p₀.eval (toC t)‖ / ‖q₀.eval (toC t)‖ ≤ 1 := by rwa [← norm_div]
      exact pow_le_pow_left₀ (norm_nonneg _) ((div_le_one (norm_pos_iff.mpr hq_nz)).mp this) 2
    have hWeval : W.eval (toC t) =
        toC t ^ d * ((‖q₀.eval (toC t)‖ ^ 2 - ‖p₀.eval (toC t)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [W]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        eval_polyConjRecip_of_norm_eq_one (le_max_right _ _) h1,
        eval_polyConjRecip_of_norm_eq_one (le_max_left _ _) h1, ← mul_assoc,
        mul_comm (q₀.eval (toC t)) (toC t ^ d), mul_assoc, Complex.mul_conj', ← mul_assoc,
        mul_comm (p₀.eval (toC t)) (toC t ^ d), mul_assoc, Complex.mul_conj']; push_cast; ring
    rw [hWeval, norm_mul, norm_pow, h1, one_pow, one_mul,
      Complex.norm_of_nonneg (sub_nonneg.mpr hp_le)]
    dsimp only [R]; rw [norm_div, div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_nz))]
  have hW_ne : W ≠ 0 := fun hW0 ↦ hnin <| by
    refine ⟨hb_norm, Eventually.of_forall fun t ↦ ⟨R (toC t), hrad_all t, ?_⟩⟩
    have hv := hW_norm t; rw [hW0, Polynomial.eval_zero, norm_zero] at hv
    have hq_nz : ‖q₀.eval (toC t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 <| norm_ne_zero_iff.mpr <|
      hq₀_nz (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe])
    have hsq1 : 1 - ‖R (toC t)‖ ^ 2 = 0 := (mul_eq_zero.mp hv.symm).resolve_left hq_nz
    nlinarith [norm_nonneg (R (toC t))]
  have hae_W_nz : ∀ᵐ t : UnitAddCircle ∂volume, W.eval (toC t) ≠ 0 := by
    rw [ae_iff]
    have hinj : Function.Injective toC :=
      Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
    have hfin : {t : UnitAddCircle | ¬ W.eval (toC t) ≠ 0}.Finite :=
      ((W.roots.toFinset.finite_toSet).preimage hinj.injOn).subset fun t ht ↦ by
        change ¬ W.eval (toC t) ≠ 0 at ht; rw [not_not] at ht
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr ht)
    rw [show {t : UnitAddCircle | ¬ W.eval (toC t) ≠ 0} =
      ⋃ t ∈ {t : UnitAddCircle | ¬ W.eval (toC t) ≠ 0}, ({t} : Set UnitAddCircle) by ext x; simp]
    exact (measure_biUnion_null_iff hfin.countable).mpr fun t _ ↦ volume_singleton_unitAddCircle t
  have hW_log_int : Integrable (fun t : UnitAddCircle ↦ Real.log ‖W.eval (toC t)‖) volume := by
    have hci : CircleIntegrable (fun z ↦ Real.log ‖W.eval z‖) 0 1 :=
      ((AnalyticOnNhd.eval_polynomial W).mono (subset_univ _)
        ).meromorphicOn.circleIntegrable_log_norm
    have hint1 : IntervalIntegrable (fun x : ℝ ↦
        Real.log ‖W.eval (circleMap 0 1 (2 * Real.pi * x))‖) volume 0 1 := by
      simpa [div_self Real.two_pi_pos.ne'] using hci.comp_mul_left (c := 2 * Real.pi)
    rw [← (AddCircle.measurePreserving_mk 1 0).map_eq]
    refine (integrable_map_measure (Real.measurable_log.comp
      (W.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
        ).norm.measurable).aestronglyMeasurable AddCircle.measurable_mk'.aemeasurable).mpr ?_
    have hfun : (fun x : ℝ ↦ Real.log ‖W.eval (toC (x : UnitAddCircle))‖) =
        fun x : ℝ ↦ Real.log ‖W.eval (circleMap 0 1 (2 * Real.pi * x))‖ := funext fun x ↦ by
      simp [toC, circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    change Integrable (fun x : ℝ ↦ Real.log ‖W.eval (toC (x : UnitAddCircle))‖)
      (volume.restrict (Ioc 0 (0 + 1)))
    rw [zero_add, hfun]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  have hq_log_int : Integrable (fun t : UnitAddCircle ↦ 2 * Real.log ‖q₀.eval (toC t)‖) volume :=
    (continuous_const.mul (Continuous.log (continuous_norm.comp (q₀.continuous.comp
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle))) fun t ↦ norm_ne_zero_iff.mpr
      (hq₀_nz (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe])))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [not_mem_extremePoints_closedBall_hInfty_iff_integrable hb]
  have hae_lt : ∀ᵐ t : UnitAddCircle ∂volume, ‖radialBoundaryValue b t‖ < 1 :=
    hae_W_nz.mono fun t hWt ↦ by
      have hv := hW_norm t; have hpos : 0 < ‖W.eval (toC t)‖ := norm_pos_iff.mpr hWt
      rw [hv] at hpos; have hd_pos := pos_of_mul_pos_right hpos (sq_nonneg ‖q₀.eval (toC t)‖)
      rw [hrbv t]; nlinarith [norm_nonneg (R (toC t))]
  refine ⟨hae_lt, (hW_log_int.sub hq_log_int).congr ?_⟩
  filter_upwards [hae_W_nz, hae_lt] with t hWt hlt
  have hq_nz : ‖q₀.eval (toC t)‖ ≠ 0 := norm_ne_zero_iff.mpr <|
    hq₀_nz (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe])
  have hd_pos : 0 < 1 - ‖R (toC t)‖ ^ 2 := by
    rw [hrbv t] at hlt; nlinarith [norm_nonneg (R (toC t))]
  have hlog := congrArg Real.log (hW_norm t)
  rw [Real.log_mul (pow_ne_zero 2 hq_nz) hd_pos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
  change Real.log ‖W.eval (toC t)‖ - 2 * Real.log ‖q₀.eval (toC t)‖ =
    Real.log (1 - ‖radialBoundaryValue b t‖ ^ 2)
  rw [hrbv t]; linarith
end Complex
