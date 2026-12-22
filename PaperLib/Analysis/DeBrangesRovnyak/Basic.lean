/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.CowenDouglasCurvature.Basic
public import PaperLib.Analysis.DeBrangesRovnyak.ExtremeSymbol
public import PaperLib.Analysis.DeBrangesRovnyak.OperatorRange

/-!
# de Branges–Rovnyak Spaces, Reproducing Kernels, and Backward Shifts

Constructs the de Branges–Rovnyak Hilbert space
$\mathcal{H}(b) = \mathcal{M}((I - T_b T_b^*)^{1/2})$ associated with $b \in H^\infty_b(B(0, 1))$,
its contractive inclusion into `TauCeti.HardySpace`, reproducing kernels $k_\omega^b$, fundamental
backward-shift defect identity, contractive backward shift $X_b = S^*|_{\mathcal{H}(b)}$,
difference-quotient operators $Q_\omega$, isometric identification with $(\Theta H^2)^\perp$ for
inner symbols $\Theta$, and the point-spectrum and Cowen–Douglas non-membership theorems for
extreme symbols in $H^\infty_1$.

## Main declarations

* `DeBrangesRovnyak.defectOp`, `DeBrangesRovnyak.DeBrangesRovnyakSpace`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.toHardy`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.diskFunction`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.reproducingKernel`:
  Toeplitz defect operator $I - T_b T_b^*$, operator-range Hilbert space $\mathcal{H}(b)$,
  contractive ambient inclusion, holomorphic disk evaluation, and reproducing kernels $k_\omega^b$.
* `DeBrangesRovnyak.symbolHardy`, `DeBrangesRovnyak.shiftedSymbolHardy`,
  `DeBrangesRovnyak.adjoint_analyticToeplitz_comp_hardyShift`,
  `DeBrangesRovnyak.hardyBackwardShift_comp_defectOp_comp_hardyShift`,
  `DeBrangesRovnyak.shiftedSymbolHardy_mem_range`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.shiftedSymbolVec`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.backwardShift`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.diffQuotient`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.mul_sub_diskFunction_diffQuotient`: fundamental
  backward-shift defect identity, $S^* b \in \mathcal{H}(b)$, contractive backward shift $X_b$, and
  difference quotients $Q_\omega$.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.innerModelSpaceEquiv`,
  `DeBrangesRovnyak.ker_hardyBackwardShift_sub_smul_of_one_le`,
  `DeBrangesRovnyak.ker_hardyBackwardShift_sub_smul_of_lt_one`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.not_isCowenDouglas_backwardShift_of_mem_extremePoints`:
  inner model-space isometry $\mathcal{H}(b) \simeq_{\mathbb{C}} (b H^2)^\perp$, eigenspaces of
  $S^*$ and $X_b$, extreme-symbol point spectrum, and non-membership of $X_b$ in $B_n(\Omega)$.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule Topology
open PaperLib.ContinuousLinearMap hiding forwardShift backwardShift
open scoped ComplexConjugate ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal

namespace DeBrangesRovnyak

open TauCeti

/-- File-local continuous functional calculus instance for `HardySpace` endomorphisms. -/
local instance instCFCHardySpace :
    ContinuousFunctionalCalculus ℝ (HardySpace →L[ℂ] HardySpace) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-! ### 1. Toeplitz defect operator and the de Branges–Rovnyak space $\mathcal{H}(b)$ -/

section DefectAndSpace

/-- The Toeplitz defect operator $I_{H^2} - T_b T_b^*$ on `TauCeti.HardySpace`. -/
def defectOp (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : HardySpace →L[ℂ] HardySpace :=
  1 - analyticToeplitz b ∘L (analyticToeplitz b)†

/-- Explicit formula for `TauCeti.defectOp`. -/
theorem defectOp_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    defectOp b = 1 - analyticToeplitz b ∘L (analyticToeplitz b)† := by rfl

@[simp, grind =] theorem defectOp_apply (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (f : HardySpace) :
    defectOp b f = f - analyticToeplitz b (((analyticToeplitz b)†) f) := by
  rw [defectOp_def, sub_apply, one_apply_eq_self, comp_apply]

@[simp] theorem defectOp_zero : defectOp (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) = 1 := by
  rw [defectOp_def, analyticToeplitz_zero, map_zero, zero_comp, sub_zero]

/-- For every symbol `b`, `defectOp b` is self-adjoint on `HardySpace`. -/
theorem isSelfAdjoint_defectOp (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsSelfAdjoint (defectOp b) := by
  rw [defectOp_def]
  have hpos : ((analyticToeplitz b) ∘L (analyticToeplitz b)†).IsPositive := by
    simpa only [adjoint_adjoint] using isPositive_adjoint_comp_self ((analyticToeplitz b)†)
  exact isPositive_one.isSelfAdjoint.sub hpos.isSelfAdjoint

@[simp] theorem adjoint_defectOp (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (defectOp b)† = defectOp b := (isSelfAdjoint_defectOp b).adjoint_eq

/-- For every symbol `b`, `defectOp b ≤ 1` in the Loewner order on `HardySpace`. -/
theorem defectOp_le_one (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : defectOp b ≤ 1 := by
  rw [defectOp_def]; exact one_sub_comp_adjoint_le_one (analyticToeplitz b)

/-- For every Schur symbol `b ∈ closedBall 0 1`, `0 ≤ defectOp b`. -/
theorem defectOp_nonneg {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) :
    0 ≤ defectOp b := by
  rw [defectOp_def]
  exact one_sub_comp_adjoint_nonneg
    ((norm_analyticToeplitz b).trans_le (mem_closedBall_zero_iff.mp hb))

/-- For `b ∈ closedBall 0 1`, `CFC.sqrt (defectOp b) ∘L CFC.sqrt (defectOp b) = defectOp b`. -/
theorem sqrt_defectOp_comp_sqrt_defectOp {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) : CFC.sqrt (defectOp b) ∘L CFC.sqrt (defectOp b) = defectOp b :=
  CFC.sqrt_mul_sqrt_self (defectOp b) (defectOp_nonneg hb)

/-- For `b ∈ closedBall 0 1`, `CFC.sqrt (defectOp b) ∘L (CFC.sqrt (defectOp b))† = defectOp b`. -/
theorem sqrt_defectOp_comp_adjoint_sqrt_defectOp {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) : CFC.sqrt (defectOp b) ∘L (CFC.sqrt (defectOp b))† = defectOp b :=
  sqrt_comp_adjoint_sqrt (defectOp_nonneg hb)

/-- For `b ∈ closedBall 0 1`, `‖CFC.sqrt (defectOp b)‖ ≤ 1`. -/
theorem opNorm_sqrt_defectOp_le_one {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) : ‖CFC.sqrt (defectOp b)‖ ≤ 1 :=
  opNorm_sqrt_le_one (defectOp_nonneg hb) (defectOp_le_one b)

/-- Action of `defectOp b` on the Szegő reproducing kernel $k_w$:
`defectOp b k_w = k_w - conj (b(w)) • T_b k_w`. -/
theorem defectOp_reproducingKernel (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ball (0 : ℂ) 1) :
    defectOp b (HardySpace.reproducingKernel w) =
      HardySpace.reproducingKernel w -
        starRingEnd ℂ (evalHInftyDisc b w) • analyticToeplitz b (HardySpace.reproducingKernel w) :=
  by rw [defectOp_apply, adjoint_analyticToeplitz_reproducingKernel, map_smul]

/-- **de Branges–Rovnyak space $\mathcal{H}(b)$.** The operator-range Hilbert space
`OperatorRange (CFC.sqrt (defectOp b))` inside `TauCeti.HardySpace`. -/
abbrev DeBrangesRovnyakSpace (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : Type :=
  OperatorRange (CFC.sqrt (defectOp b))

namespace DeBrangesRovnyakSpace

/-- Canonical bounded linear inclusion $\iota_b : \mathcal{H}(b) \to H^2$ into `HardySpace`. -/
def toHardy (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : DeBrangesRovnyakSpace b →L[ℂ] HardySpace :=
  OperatorRange.inclusionCLM (CFC.sqrt (defectOp b))

/-- Explicit definition of `DeBrangesRovnyakSpace.toHardy`. -/
theorem toHardy_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    toHardy b = OperatorRange.inclusionCLM (CFC.sqrt (defectOp b)) := by rfl

@[simp, grind =] theorem toHardy_apply (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (f : DeBrangesRovnyakSpace b) : toHardy b f = f.val := by
  rw [toHardy_def, OperatorRange.inclusionCLM_apply]

/-- The ambient inclusion `toHardy b` is injective. -/
theorem injective_toHardy (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : Function.Injective (toHardy b) :=
  by rw [toHardy_def]; exact OperatorRange.injective_inclusionCLM _

@[simp] theorem ker_toHardy (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : (toHardy b).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_toHardy b)

@[simp] theorem range_toHardy (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (toHardy b).range = (CFC.sqrt (defectOp b)).range := by
  rw [toHardy_def, OperatorRange.range_inclusionCLM]

/-- For `b ∈ closedBall 0 1`, `‖toHardy b‖ ≤ 1`. -/
theorem opNorm_toHardy_le_one {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1) :
    ‖toHardy b‖ ≤ 1 := by
  rw [toHardy_def]
  exact (OperatorRange.opNorm_inclusionCLM_le _).trans (opNorm_sqrt_defectOp_le_one hb)

/-- **Contractive containment of $\mathcal{H}(b)$ in $H^2$.** For `b ∈ closedBall 0 1` and every
`f : DeBrangesRovnyakSpace b`, `‖toHardy b f‖ ≤ ‖f‖`. -/
theorem norm_toHardy_le {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (f : DeBrangesRovnyakSpace b) : ‖toHardy b f‖ ≤ ‖f‖ := by
  rw [toHardy_apply]
  exact OperatorRange.norm_val_le_of_le_one (defectOp_nonneg hb) (defectOp_le_one b) f

/-- **Range inner-product identity on $\mathcal{H}(b)$.** For vectors
`f, g ∈ ((CFC.sqrt (defectOp b)).ker)ᗮ`, the inner product of their images in
`DeBrangesRovnyakSpace b` equals `⟪f, g⟫_ℂ`. -/
theorem inner_ofApply_sqrt_defectOp {b : HInftyBanachAlg (ball (0 : ℂ) 1)} {f g : HardySpace}
    (hf : f ∈ ((CFC.sqrt (defectOp b)).ker)ᗮ) (hg : g ∈ ((CFC.sqrt (defectOp b)).ker)ᗮ) :
    ⟪OperatorRange.ofApply (CFC.sqrt (defectOp b)) f,
      OperatorRange.ofApply (CFC.sqrt (defectOp b)) g⟫_ℂ = ⟪f, g⟫_ℂ :=
  OperatorRange.inner_ofApply_of_mem_orthogonal hf hg

/-- For `b ∈ closedBall 0 1`, `toHardy b ∘L (toHardy b)† = defectOp b`. -/
theorem toHardy_comp_adjoint_toHardy {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) : toHardy b ∘L (toHardy b)† = defectOp b := by
  rw [toHardy_def, OperatorRange.inclusionCLM_comp_adjoint_inclusionCLM,
    sqrt_defectOp_comp_adjoint_sqrt_defectOp hb]

/-- For `b ∈ closedBall 0 1`, `toHardy b (((toHardy b)†) g) = defectOp b g`. -/
theorem toHardy_adjoint_toHardy {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (g : HardySpace) : toHardy b (((toHardy b)†) g) = defectOp b g :=
  DFunLike.congr_fun (toHardy_comp_adjoint_toHardy hb) g

/-- Holomorphic disk function $f(z)$ on $B(0, 1)$ of an element `f : DeBrangesRovnyakSpace b`. -/
def diskFunction {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (f : DeBrangesRovnyakSpace b) (z : ℂ) :
    ℂ := (toHardy b f).diskFunction z

/-- Explicit formula for `DeBrangesRovnyakSpace.diskFunction`. -/
theorem diskFunction_def {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (f : DeBrangesRovnyakSpace b)
    (z : ℂ) : f.diskFunction z = (toHardy b f).diskFunction z := by rfl

@[simp] theorem diskFunction_zero {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (z : ℂ) :
    (0 : DeBrangesRovnyakSpace b).diskFunction z = 0 := by
  rw [diskFunction_def, map_zero, HardySpace.diskFunction_zero]

theorem diskFunction_add {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (f g : DeBrangesRovnyakSpace b)
    {z : ℂ} (hz : ‖z‖ < 1) : (f + g).diskFunction z = f.diskFunction z + g.diskFunction z := by
  rw [diskFunction_def, map_add, HardySpace.diskFunction_add _ _ hz, ← diskFunction_def,
    ← diskFunction_def]

@[simp, grind =] theorem diskFunction_smul {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (c : ℂ)
    (f : DeBrangesRovnyakSpace b) (z : ℂ) : (c • f).diskFunction z = c * f.diskFunction z := by
  rw [diskFunction_def, map_smul, HardySpace.diskFunction_smul, ← diskFunction_def]

@[simp, grind =] theorem diskFunction_neg {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (f : DeBrangesRovnyakSpace b) (z : ℂ) : (-f).diskFunction z = -f.diskFunction z := by
  simpa only [neg_one_smul, neg_one_mul] using diskFunction_smul (-1 : ℂ) f z

theorem diskFunction_sub {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (f g : DeBrangesRovnyakSpace b)
    {z : ℂ} (hz : ‖z‖ < 1) : (f - g).diskFunction z = f.diskFunction z - g.diskFunction z := by
  rw [sub_eq_add_neg, diskFunction_add f (-g) hz, diskFunction_neg, ← sub_eq_add_neg]

/-- Every element of `DeBrangesRovnyakSpace b` has an analytic disk function on `B(0, 1)`. -/
theorem analyticOnNhd_diskFunction {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (f : DeBrangesRovnyakSpace b) : AnalyticOnNhd ℂ f.diskFunction (ball (0 : ℂ) 1) :=
  (toHardy b f).analyticOnNhd_diskFunction

/-- Every element of `DeBrangesRovnyakSpace b` has a holomorphic disk function on `B(0, 1)`. -/
@[simp] theorem differentiableOn_diskFunction {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (f : DeBrangesRovnyakSpace b) : DifferentiableOn ℂ f.diskFunction (ball (0 : ℂ) 1) :=
  f.analyticOnNhd_diskFunction.differentiableOn

/-- An element of `DeBrangesRovnyakSpace b` vanishes iff its disk function vanishes on `B(0, 1)`.
-/
theorem eqOn_diskFunction_zero_iff {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (f : DeBrangesRovnyakSpace b) : Set.EqOn f.diskFunction 0 (ball (0 : ℂ) 1) ↔ f = 0 := by
  change Set.EqOn (toHardy b f).diskFunction 0 (ball (0 : ℂ) 1) ↔ f = 0
  rw [HardySpace.eqOn_diskFunction_zero_iff, ← map_zero (toHardy b), (injective_toHardy b).eq_iff]

/-- **Identity principle for `DeBrangesRovnyakSpace.diskFunction`.** Two elements of
`DeBrangesRovnyakSpace b` are equal iff their disk functions agree at every point of `B(0, 1)`. -/
theorem forall_diskFunction_eq_iff {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {f g : DeBrangesRovnyakSpace b} :
    (∀ z ∈ ball (0 : ℂ) 1, f.diskFunction z = g.diskFunction z) ↔ f = g := by
  refine ⟨fun h ↦ sub_eq_zero.mp ((eqOn_diskFunction_zero_iff (f - g)).mp fun z hz ↦ ?_),
    fun h z _ ↦ h ▸ rfl⟩
  rw [diskFunction_sub f g (mem_ball_zero_iff.mp hz), h z hz, sub_self, Pi.zero_apply]

/-! ### 2. Reproducing kernels $k_\omega^b$ in $\mathcal{H}(b)$ -/

/-- The **de Branges–Rovnyak reproducing kernel** $k_\omega^b = \iota_b^* k_\omega \in
\mathcal{H}(b)$ at `w : ball (0 : ℂ) 1`. -/
def reproducingKernel (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ball (0 : ℂ) 1) :
    DeBrangesRovnyakSpace b := ((toHardy b)†) (HardySpace.reproducingKernel w)

/-- Explicit definition of `DeBrangesRovnyakSpace.reproducingKernel`. -/
theorem reproducingKernel_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ball (0 : ℂ) 1) :
    reproducingKernel b w = ((toHardy b)†) (HardySpace.reproducingKernel w) := by rfl

/-- **Reproducing property of $k_\omega^b$.** Pairing with `reproducingKernel b w` in
`DeBrangesRovnyakSpace b` evaluates `f.diskFunction w` for every `f : DeBrangesRovnyakSpace b`. -/
@[simp, grind =] theorem inner_reproducingKernel (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (w : ball (0 : ℂ) 1) (f : DeBrangesRovnyakSpace b) :
    ⟪reproducingKernel b w, f⟫_ℂ = f.diskFunction w := by
  rw [reproducingKernel_def, adjoint_inner_left, HardySpace.inner_reproducingKernel,
    ← diskFunction_def]

/-- Ambient `HardySpace` formula `toHardy b (reproducingKernel b w) = defectOp b k_w` when
`b ∈ closedBall 0 1`. -/
theorem toHardy_reproducingKernel_eq_defectOp {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (w : ball (0 : ℂ) 1) :
    toHardy b (reproducingKernel b w) = defectOp b (HardySpace.reproducingKernel w) := by
  rw [reproducingKernel_def, toHardy_adjoint_toHardy hb]

/-- Ambient `HardySpace` expansion `toHardy b (reproducingKernel b w) = k_w - conj (b(w)) • T_b k_w`
when `b ∈ closedBall 0 1`. -/
theorem toHardy_reproducingKernel {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (w : ball (0 : ℂ) 1) :
    toHardy b (reproducingKernel b w) =
      HardySpace.reproducingKernel w -
        starRingEnd ℂ (evalHInftyDisc b w) • analyticToeplitz b (HardySpace.reproducingKernel w) :=
  by rw [toHardy_reproducingKernel_eq_defectOp hb, defectOp_reproducingKernel]

/-- **Closed-form disk function of $k_\omega^b$.** For `b ∈ closedBall 0 1`, `w : ball 0 1`, and
`‖z‖ < 1`, `(reproducingKernel b w).diskFunction z = (1 - conj (b(w)) * b(z)) / (1 - conj w * z)`.
-/
theorem diskFunction_reproducingKernel {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (w : ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (reproducingKernel b w).diskFunction z =
      (1 - starRingEnd ℂ (evalHInftyDisc b w) * evalHInftyDisc b z) /
        (1 - starRingEnd ℂ (w : ℂ) * z) := by
  rw [diskFunction_def, toHardy_reproducingKernel hb, sub_eq_add_neg,
    HardySpace.diskFunction_add _ _ hz, ← neg_one_smul ℂ, HardySpace.diskFunction_smul,
    HardySpace.diskFunction_smul, diskFunction_analyticToeplitz b _ hz,
    HardySpace.diskFunction_reproducingKernel w hz]
  ring

/-- **Squared-norm formula for $k_\omega^b$.** For `b ∈ closedBall 0 1` and `w : ball 0 1`,
`‖reproducingKernel b w‖ ^ 2 = (1 - ‖b(w)‖ ^ 2) / (1 - ‖w‖ ^ 2)`. -/
theorem norm_reproducingKernel_sq {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (w : ball (0 : ℂ) 1) :
    ‖reproducingKernel b w‖ ^ 2 = (1 - ‖evalHInftyDisc b w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_reproducingKernel,
    diskFunction_reproducingKernel hb w (mem_ball_zero_iff.mp w.property), conj_mul', conj_mul']
  norm_cast

/-- When `b ∈ closedBall 0 1` is non-extreme, every `reproducingKernel b w` is nonzero. -/
theorem reproducingKernel_ne_zero {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) (w : ball (0 : ℂ) 1) :
    reproducingKernel b w ≠ 0 := fun h0 ↦ by
  have hbw := norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints hb hnon w.property
  have hw := mem_ball_zero_iff.mp w.property
  have hpos : 0 < (1 - ‖evalHInftyDisc b w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) :=
    div_pos (by nlinarith [norm_nonneg (evalHInftyDisc b w)]) (by nlinarith [norm_nonneg (w : ℂ)])
  have hsq := norm_reproducingKernel_sq hb w
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; exact hpos.ne' hsq.symm

/-- **Totality of reproducing kernels in $\mathcal{H}(b)$.** The linear span of
`Set.range (reproducingKernel b)` has topological closure `⊤` in `DeBrangesRovnyakSpace b`. -/
theorem topologicalClosure_span_reproducingKernel (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (span ℂ (Set.range (reproducingKernel b))).topologicalClosure = ⊤ := by
  set S := span ℂ (Set.range (reproducingKernel b)); set K := S.topologicalClosure
  have : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  suffices h : Kᗮ = ⊥ by rw [← orthogonal_orthogonal K, h, bot_orthogonal_eq_top]
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦
    (eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
  rw [Pi.zero_apply, ← inner_reproducingKernel b ⟨z, hz⟩ f]
  exact (mem_orthogonal K f).mp hf _ (le_topologicalClosure S (subset_span ⟨⟨z, hz⟩, rfl⟩))

/-- The linear span of `Set.range (reproducingKernel b)` is dense in `DeBrangesRovnyakSpace b`. -/
theorem dense_span_reproducingKernel (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Dense (span ℂ (Set.range (reproducingKernel b)) : Set (DeBrangesRovnyakSpace b)) :=
  dense_iff_topologicalClosure_eq_top.mpr (topologicalClosure_span_reproducingKernel b)

end DeBrangesRovnyakSpace

end DefectAndSpace

/-! ### 3. Fundamental shift defect identity, $S^* b \in \mathcal{H}(b)$, $X_b$, and $Q_\omega$ -/

section ShiftAndDiffQuotient

/-- The `HardySpace` vector $b = T_b e_0$ associated with `b`. -/
def symbolHardy (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : HardySpace :=
  analyticToeplitz b (hardyBasis 0)

/-- Explicit definition of `TauCeti.symbolHardy`. -/
theorem symbolHardy_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    symbolHardy b = analyticToeplitz b (hardyBasis 0) := by rfl

@[simp, grind =] theorem diskFunction_symbolHardy (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    {z : ℂ} (hz : ‖z‖ < 1) : (symbolHardy b).diskFunction z = evalHInftyDisc b z := by
  rw [symbolHardy_def, diskFunction_analyticToeplitz b (hardyBasis 0) hz,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- The backward-shifted symbol $S^* b = S^*(T_b e_0)$ in `TauCeti.HardySpace`. -/
def shiftedSymbolHardy (b : HInftyBanachAlg (ball (0 : ℂ) 1)) : HardySpace :=
  hardyBackwardShift (symbolHardy b)

/-- Explicit definition of `TauCeti.shiftedSymbolHardy`. -/
theorem shiftedSymbolHardy_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    shiftedSymbolHardy b = hardyBackwardShift (symbolHardy b) := by rfl

/-- The unilateral backward shift is a left inverse to `hardyShift`. -/
@[simp] theorem hardyBackwardShift_comp_hardyShift : hardyBackwardShift ∘L hardyShift = 1 := by
  rw [hardyBackwardShift_def]
  exact (isometry_iff_adjoint_comp_self hardyShift).mp isometry_hardyShift

@[simp] theorem hardyBackwardShift_hardyShift (f : HardySpace) :
    hardyBackwardShift (hardyShift f) = f := DFunLike.congr_fun hardyBackwardShift_comp_hardyShift f

/-- Orthogonal decomposition `S S^* + e_0 ⊗ e_0^* = I` on `HardySpace`. -/
theorem hardyShift_comp_hardyBackwardShift_add_rankOne :
    hardyShift ∘L hardyBackwardShift + rankOne ℂ (hardyBasis 0) (hardyBasis 0) = 1 := by
  refine ContinuousLinearMap.ext fun f ↦ hardyBasis.repr.injective ?_; ext n
  rw [add_apply, comp_apply, one_apply_eq_self, map_add, FunLike.coe_add, Pi.add_apply,
    rankOne_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  cases n with
  | zero =>
    have hS0 : hardyBasis.repr (hardyShift (hardyBackwardShift f)) 0 = 0 := by
      rw [HilbertBasis.repr_apply_apply, ← adjoint_inner_left hardyShift, ← hardyBackwardShift_def,
        hardyBackwardShift_hardyBasis_zero, inner_zero_left]
    rw [hS0, zero_add, HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, mul_one,
      HilbertBasis.repr_apply_apply]
  | succ k =>
    have hS_succ : hardyBasis.repr (hardyShift (hardyBackwardShift f)) (k + 1) =
        hardyBasis.repr f (k + 1) := by
      rw [HilbertBasis.repr_apply_apply, ← adjoint_inner_left hardyShift, ← hardyBackwardShift_def,
        hardyBackwardShift_hardyBasis_succ, ← HilbertBasis.repr_apply_apply,
        hardyBasis_repr_hardyBackwardShift]
    rw [hS_succ, HilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne (Nat.succ_ne_zero k),
      mul_zero, add_zero]

/-- Analytic Toeplitz operators commute with `hardyShift`. -/
theorem analyticToeplitz_comp_hardyShift (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    analyticToeplitz b ∘L hardyShift = hardyShift ∘L analyticToeplitz b := by
  rw [← analyticToeplitz_hInftyCoord, ← analyticToeplitz_mul, mul_comm, analyticToeplitz_mul]

/-- Backward-shift commutation defect `S^* T_b = T_b S^* + (S^* b) ⊗ e_0^*` on `HardySpace`. -/
theorem hardyBackwardShift_comp_analyticToeplitz (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hardyBackwardShift ∘L analyticToeplitz b =
      analyticToeplitz b ∘L hardyBackwardShift + rankOne ℂ (shiftedSymbolHardy b) (hardyBasis 0) :=
  ContinuousLinearMap.ext fun f ↦ by
    have hdecomp : f = hardyShift (hardyBackwardShift f) + ⟪hardyBasis 0, f⟫_ℂ • hardyBasis 0 := by
      simpa only [add_apply, comp_apply, rankOne_apply, one_apply_eq_self] using
        (DFunLike.congr_fun hardyShift_comp_hardyBackwardShift_add_rankOne f).symm
    have hcomm := DFunLike.congr_fun (analyticToeplitz_comp_hardyShift b) (hardyBackwardShift f)
    simp only [comp_apply, add_apply, rankOne_apply] at hcomm ⊢
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_add, map_smul, hcomm, hardyBackwardShift_hardyShift,
      ← symbolHardy_def, ← shiftedSymbolHardy_def]

/-- **Adjoint Toeplitz–shift commutation defect.** On `HardySpace`,
`(analyticToeplitz b)† ∘L hardyShift = hardyShift ∘L (analyticToeplitz b)† +
  rankOne ℂ (hardyBasis 0) (shiftedSymbolHardy b)`. -/
theorem adjoint_analyticToeplitz_comp_hardyShift (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (analyticToeplitz b)† ∘L hardyShift =
      hardyShift ∘L (analyticToeplitz b)† + rankOne ℂ (hardyBasis 0) (shiftedSymbolHardy b) := by
  have hadj := congrArg adjoint (hardyBackwardShift_comp_analyticToeplitz b)
  rw [hardyBackwardShift_def] at hadj
  simpa only [adjoint_comp, adjoint_adjoint, map_add, adjoint_rankOne] using hadj

/-- **Fundamental backward-shift defect identity on `HardySpace`.** For every bounded holomorphic
disc symbol `b`, `hardyBackwardShift ∘L defectOp b ∘L hardyShift +
  rankOne ℂ (shiftedSymbolHardy b) (shiftedSymbolHardy b) = defectOp b`. -/
theorem hardyBackwardShift_comp_defectOp_comp_hardyShift (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hardyBackwardShift ∘L defectOp b ∘L hardyShift +
      rankOne ℂ (shiftedSymbolHardy b) (shiftedSymbolHardy b) = defectOp b :=
  ContinuousLinearMap.ext fun f ↦ by
    have h1 : ((analyticToeplitz b)†) (hardyShift f) =
        hardyShift (((analyticToeplitz b)†) f) + ⟪shiftedSymbolHardy b, f⟫_ℂ • hardyBasis 0 := by
      simpa only [comp_apply, add_apply, rankOne_apply] using
        DFunLike.congr_fun (adjoint_analyticToeplitz_comp_hardyShift b) f
    have h2 : hardyBackwardShift (analyticToeplitz b (hardyShift (((analyticToeplitz b)†) f))) =
        analyticToeplitz b (((analyticToeplitz b)†) f) := by
      have hc := DFunLike.congr_fun (analyticToeplitz_comp_hardyShift b) (((analyticToeplitz b)†) f)
      simp only [comp_apply] at hc; rw [hc, hardyBackwardShift_hardyShift]
    simp only [add_apply, comp_apply, rankOne_apply, defectOp_apply]
    rw [h1, map_add, map_smul, map_sub, map_add, map_smul, hardyBackwardShift_hardyShift, h2,
      ← symbolHardy_def, ← shiftedSymbolHardy_def]
    abel

/-- Loewner bound `rankOne ℂ (shiftedSymbolHardy b) (shiftedSymbolHardy b) ≤ defectOp b` for
`b ∈ closedBall 0 1`. -/
theorem rankOne_shiftedSymbolHardy_le_defectOp {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) :
    rankOne ℂ (shiftedSymbolHardy b) (shiftedSymbolHardy b) ≤ defectOp b := by
  rw [ContinuousLinearMap.le_def, ← hardyBackwardShift_comp_defectOp_comp_hardyShift b,
    add_sub_cancel_right]
  have hterm : hardyBackwardShift ∘L defectOp b ∘L hardyShift =
      (CFC.sqrt (defectOp b) ∘L hardyShift)† ∘L (CFC.sqrt (defectOp b) ∘L hardyShift) :=
    ContinuousLinearMap.ext fun f ↦ by
      have hsq := DFunLike.congr_fun (sqrt_defectOp_comp_sqrt_defectOp hb).symm (hardyShift f)
      have hadj : ((CFC.sqrt (defectOp b))†) = CFC.sqrt (defectOp b) :=
        (CFC.sqrt_nonneg (defectOp b)).isSelfAdjoint.adjoint_eq
      rw [adjoint_comp, hadj, ← hardyBackwardShift_def]
      simpa only [comp_apply] using congrArg hardyBackwardShift hsq
  rw [hterm]; exact isPositive_adjoint_comp_self _

/-- Loewner bound `hardyBackwardShift ∘L defectOp b ∘L hardyShift ≤ defectOp b` on `HardySpace`. -/
theorem hardyBackwardShift_comp_defectOp_comp_hardyShift_le
    (b : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hardyBackwardShift ∘L defectOp b ∘L hardyShift ≤ defectOp b := by
  rw [ContinuousLinearMap.le_def,
    sub_eq_of_eq_add' (hardyBackwardShift_comp_defectOp_comp_hardyShift b).symm]
  exact isPositive_rankOne_self (shiftedSymbolHardy b)

private lemma exists_sqrt_defectOp_eq_shiftedSymbolHardy {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) :
    ∃ u : HardySpace, CFC.sqrt (defectOp b) u = shiftedSymbolHardy b ∧ ‖u‖ ≤ 1 := by
  let A : ℂ →L[ℂ] HardySpace := rankOne ℂ (shiftedSymbolHardy b) (1 : ℂ)
  have hgram : A ∘L A† ≤ ((1 ^ 2 : ℝ) : ℂ) • (CFC.sqrt (defectOp b) ∘L (CFC.sqrt (defectOp b))†) :=
    by
      have hAA : A ∘L A† = rankOne ℂ (shiftedSymbolHardy b) (shiftedSymbolHardy b) := by
        dsimp only [A]
        rw [adjoint_rankOne, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, norm_one]; norm_num
      rw [hAA, sqrt_defectOp_comp_adjoint_sqrt_defectOp hb, one_pow, ofReal_one, one_smul]
      exact rankOne_shiftedSymbolHardy_le_defectOp hb
  obtain ⟨D, hD, hD_norm⟩ := ((douglas_range_le_tfae A (CFC.sqrt (defectOp b)) zero_le_one).out
    2 3).mp hgram
  have hA1 : A (1 : ℂ) = shiftedSymbolHardy b := by
    dsimp only [A]; rw [rankOne_apply, inner_self_eq_norm_sq_to_K, norm_one]; norm_num
  exact ⟨D (1 : ℂ), (DFunLike.congr_fun hD (1 : ℂ)).trans hA1,
    (D.le_opNorm (1 : ℂ)).trans (by simpa [norm_one] using hD_norm)⟩

/-- **Membership of $S^* b$ in $\mathcal{H}(b)$.** For every Schur symbol `b ∈ closedBall 0 1`,
`shiftedSymbolHardy b` belongs to the algebraic range of `CFC.sqrt (defectOp b)`. -/
theorem shiftedSymbolHardy_mem_range {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) :
    shiftedSymbolHardy b ∈
      LinearMap.range ((CFC.sqrt (defectOp b) : HardySpace →L[ℂ] HardySpace) :
        HardySpace →ₗ[ℂ] HardySpace) :=
  let ⟨u, hu, _⟩ := exists_sqrt_defectOp_eq_shiftedSymbolHardy hb; ⟨u, hu⟩

namespace DeBrangesRovnyakSpace

/-- The vector $S^* b \in \mathcal{H}(b)$ associated with `b ∈ closedBall 0 1`. -/
def shiftedSymbolVec (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) :
    DeBrangesRovnyakSpace b := ⟨shiftedSymbolHardy b, shiftedSymbolHardy_mem_range hb⟩

/-- Explicit definition of `DeBrangesRovnyakSpace.shiftedSymbolVec`. -/
theorem shiftedSymbolVec_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) :
    shiftedSymbolVec b hb = ⟨shiftedSymbolHardy b, shiftedSymbolHardy_mem_range hb⟩ := by rfl

/-- Applying `toHardy b` to `shiftedSymbolVec b hb` recovers `shiftedSymbolHardy b`. -/
@[grind =] theorem toHardy_shiftedSymbolVec (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) : toHardy b (shiftedSymbolVec b hb) = shiftedSymbolHardy b := by
  rw [toHardy_apply, shiftedSymbolVec_def]

/-- For `b ∈ closedBall 0 1`, `‖shiftedSymbolVec b hb‖ ≤ 1` in `DeBrangesRovnyakSpace b`. -/
theorem norm_shiftedSymbolVec_le_one (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) : ‖shiftedSymbolVec b hb‖ ≤ 1 := by
  obtain ⟨u, hu, hu_norm⟩ := exists_sqrt_defectOp_eq_shiftedSymbolHardy hb
  have heq : shiftedSymbolVec b hb = OperatorRange.ofApply (CFC.sqrt (defectOp b)) u := by
    apply (injective_toHardy b)
    rw [toHardy_shiftedSymbolVec, toHardy_apply, OperatorRange.val_ofApply, hu]
  rw [heq]; exact (OperatorRange.norm_ofApply_le _ _).trans hu_norm

/-- Loewner majorization of `hardyBackwardShift` with respect to `CFC.sqrt (defectOp b)`. -/
theorem backwardShift_loewner_maj {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) :
    hardyBackwardShift ∘L (CFC.sqrt (defectOp b) ∘L (CFC.sqrt (defectOp b))†) ∘L
        (hardyBackwardShift)† ≤
      ((1 ^ 2 : ℝ) : ℂ) • (CFC.sqrt (defectOp b) ∘L (CFC.sqrt (defectOp b))†) := by
  rw [sqrt_defectOp_comp_adjoint_sqrt_defectOp hb, hardyBackwardShift_def, adjoint_adjoint,
    ← hardyBackwardShift_def, one_pow, ofReal_one, one_smul]
  exact hardyBackwardShift_comp_defectOp_comp_hardyShift_le b

/-- **Contractive backward shift $X_b = S^*|_{\mathcal{H}(b)}$.** The restricted backward shift on
`DeBrangesRovnyakSpace b` for `b ∈ closedBall 0 1`, constructed via `OperatorRange.liftEnd`. -/
def backwardShift (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) :
    DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b :=
  OperatorRange.liftEnd (CFC.sqrt (defectOp b)) hardyBackwardShift zero_le_one
    (backwardShift_loewner_maj hb)

/-- Explicit definition of `DeBrangesRovnyakSpace.backwardShift`. -/
theorem backwardShift_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) :
    backwardShift b hb = OperatorRange.liftEnd (CFC.sqrt (defectOp b)) hardyBackwardShift
      zero_le_one (backwardShift_loewner_maj hb) := by rfl

/-- `backwardShift b hb` intertwines `toHardy b` with `hardyBackwardShift`. -/
theorem toHardy_comp_backwardShift (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) : toHardy b ∘L backwardShift b hb = hardyBackwardShift ∘L toHardy b :=
  by rw [toHardy_def, backwardShift_def]; exact OperatorRange.inclusionCLM_comp_liftEnd _ _ _ _

/-- Pointwise intertwining of `toHardy b` and `backwardShift b hb` with `hardyBackwardShift`. -/
@[grind =] theorem toHardy_backwardShift (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (f : DeBrangesRovnyakSpace b) :
    toHardy b (backwardShift b hb f) = hardyBackwardShift (toHardy b f) :=
  DFunLike.congr_fun (toHardy_comp_backwardShift b hb) f

/-- **Contractivity of $X_b$.** For every `b ∈ closedBall 0 1`, `‖backwardShift b hb‖ ≤ 1`. -/
theorem opNorm_backwardShift_le_one (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) : ‖backwardShift b hb‖ ≤ 1 := by
  rw [backwardShift_def]; exact OperatorRange.opNorm_liftEnd_le _ _ zero_le_one _

/-- Disk-function action `z * (backwardShift b hb f).diskFunction z = f(z) - f(0)` on `B(0, 1)`. -/
theorem mul_diskFunction_backwardShift (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) (f : DeBrangesRovnyakSpace b) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (backwardShift b hb f).diskFunction z = f.diskFunction z - f.diskFunction 0 := by
  rw [diskFunction_def, toHardy_backwardShift, diskFunction_hardyBackwardShift _ hz,
    ← diskFunction_def, ← diskFunction_def]

/-- For `ω ∈ ball (0 : ℂ) 1`, `1 - ω • backwardShift b hb` is invertible (`IsUnit`) in
`DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b`. -/
theorem isUnit_one_sub_smul_backwardShift (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) :
    IsUnit ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
      ω • backwardShift b hb) := by
  have hlt : ‖ω • backwardShift b hb‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg ω) (opNorm_backwardShift_le_one b hb)).trans_lt
      (mem_ball_zero_iff.mp hω)
  exact (Units.oneSub (ω • backwardShift b hb) hlt).isUnit

/-- **Difference-quotient operator $Q_\omega = (I - \omega X_b)^{-1} X_b$.** Defined on
`DeBrangesRovnyakSpace b` for `b ∈ closedBall 0 1` and `ω : ℂ` via `Ring.inverse`. -/
def diffQuotient (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) (ω : ℂ) :
    DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b :=
  Ring.inverse ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
    ω • backwardShift b hb) ∘L backwardShift b hb

/-- Explicit formula for `DeBrangesRovnyakSpace.diffQuotient`. -/
theorem diffQuotient_def (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (ω : ℂ) :
    diffQuotient b hb ω =
      Ring.inverse ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) -
        ω • backwardShift b hb) ∘L backwardShift b hb := by rfl

@[simp] theorem diffQuotient_zero (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1) :
    diffQuotient b hb 0 = backwardShift b hb := by
  rw [diffQuotient_def, zero_smul, sub_zero, Ring.inverse_one, one_def, id_comp]

/-- Resolvent identity `(1 - ω • X_b) ∘L Q_ω = X_b` for `ω ∈ ball 0 1`. -/
theorem one_sub_smul_backwardShift_comp_diffQuotient (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) :
    ((1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) - ω • backwardShift b hb) ∘L
        diffQuotient b hb ω = backwardShift b hb := by
  rw [diffQuotient_def, ← comp_assoc]
  change ((1 - ω • backwardShift b hb) *
    Ring.inverse (1 - ω • backwardShift b hb)) ∘L backwardShift b hb = backwardShift b hb
  rw [Ring.mul_inverse_cancel _ (isUnit_one_sub_smul_backwardShift b hb hω), one_def, id_comp]

/-- **Difference-quotient disk-function identity.** For `b ∈ closedBall 0 1`, `ω ∈ ball 0 1`,
`z ∈ ball 0 1`, and `f : DeBrangesRovnyakSpace b`,
`(z - ω) * (diffQuotient b hb ω f).diskFunction z = f.diskFunction z - f.diskFunction ω`. -/
theorem mul_sub_diskFunction_diffQuotient (b : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hb : b ∈ closedBall 0 1) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) (f : DeBrangesRovnyakSpace b)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (z - ω) * (diffQuotient b hb ω f).diskFunction z =
      f.diskFunction z - f.diskFunction ω := by
  set g := diffQuotient b hb ω f
  have hg_eq : g - ω • backwardShift b hb g = backwardShift b hb f := by
    simpa only [comp_apply, sub_apply, one_apply_eq_self, smul_apply] using
      DFunLike.congr_fun (one_sub_smul_backwardShift_comp_diffQuotient b hb hω) f
  have haux : ∀ w : ℂ, ‖w‖ < 1 →
      (w - ω) * g.diskFunction w =
        f.diskFunction w - (f.diskFunction 0 + ω * g.diskFunction 0) := fun w hw ↦ by
    have hd : w * (g - ω • backwardShift b hb g).diskFunction w =
        w * (backwardShift b hb f).diskFunction w :=
      congrArg (fun u : DeBrangesRovnyakSpace b ↦ w * u.diskFunction w) hg_eq
    rw [diskFunction_sub _ _ hw, diskFunction_smul, mul_sub, mul_left_comm w ω,
      mul_diskFunction_backwardShift b hb g hw, mul_diskFunction_backwardShift b hb f hw] at hd
    linear_combination hd
  have hω0 := haux ω (mem_ball_zero_iff.mp hω); rw [sub_self, zero_mul] at hω0
  linear_combination haux z (mem_ball_zero_iff.mp hz) - hω0

/-- Pointwise quotient formula `(diffQuotient b hb ω f).diskFunction z =
(f.diskFunction z - f.diskFunction ω) / (z - ω)` for `z ∈ ball 0 1` with `z ≠ ω`. -/
theorem diskFunction_diffQuotient (b : HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) (f : DeBrangesRovnyakSpace b)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzω : z ≠ ω) :
    (diffQuotient b hb ω f).diskFunction z =
      (f.diskFunction z - f.diskFunction ω) / (z - ω) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hzω) <| by
    rw [mul_comm]; exact mul_sub_diskFunction_diffQuotient b hb hω f hz

end DeBrangesRovnyakSpace

end ShiftAndDiffQuotient

/-! ### 4. Inner model-space isometry, eigenspaces, and extreme Cowen–Douglas non-membership -/

section InnerAndExtreme

/-- Every orthogonal complement `Uᗮ` in `HardySpace` is complete and admits orthogonal projection.
-/
scoped instance instHasOrthogonalProjectionOrthogonalHardy
    (U : Submodule ℂ HardySpace) : Uᗮ.HasOrthogonalProjection :=
  have : CompleteSpace ↥(Uᗮ) := (isClosed_orthogonal U).completeSpace_coe
  HasOrthogonalProjection.ofCompleteSpace Uᗮ

/-- When `b` is an inner element of `HInftyBanachAlg (ball 0 1)`, `analyticToeplitz b` is an
isometry on `HardySpace`. -/
theorem isometry_analyticToeplitz_of_isInnerElement {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b) : Isometry (analyticToeplitz b) := by
  rw [analyticToeplitz_def]
  exact isometry_toeplitz_of_isInnerMultiplier (isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hb)

/-- When `b` is an inner element, `defectOp b` equals the orthogonal projection onto the model
subspace `(LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ`. -/
theorem defectOp_eq_starProjection_of_isInnerElement {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b) :
    defectOp b =
      starProjection (LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ := by
  have hiso := isometry_analyticToeplitz_of_isInnerElement hb
  set M : Submodule ℂ HardySpace :=
    LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace)
  have hclosed : IsClosed (M : Set HardySpace) := by
    rw [LinearMap.coe_range, coe_coe]; exact hiso.isClosedEmbedding.isClosed_range
  have : CompleteSpace ↥M := hclosed.completeSpace_coe
  have hadj_self : (analyticToeplitz b)† ∘L analyticToeplitz b = 1 :=
    (isometry_iff_adjoint_comp_self _).mp hiso
  have hTTadj : analyticToeplitz b ∘L (analyticToeplitz b)† = M.starProjection :=
    ContinuousLinearMap.ext fun x ↦ by
      obtain ⟨y, hy, z, hz, rfl⟩ := M.exists_add_mem_mem_orthogonal x
      rw [map_add, map_add, M.starProjection_eq_self_iff.mpr hy,
        (starProjection_apply_eq_zero_iff M).mpr hz, add_zero]
      obtain ⟨u, rfl⟩ := hy
      have hu : ((analyticToeplitz b)†) (analyticToeplitz b u) = u := DFunLike.congr_fun hadj_self u
      have hz_ker : ((analyticToeplitz b)†) z = 0 := by
        change z ∈ ((analyticToeplitz b)†).ker; rwa [← orthogonal_range]
      change analyticToeplitz b (((analyticToeplitz b)†) (analyticToeplitz b u)) +
        analyticToeplitz b (((analyticToeplitz b)†) z) = analyticToeplitz b u
      rw [hu, hz_ker, map_zero, add_zero]
  rw [defectOp_def, hTTadj]; refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [sub_apply, one_apply_eq_self]
  exact (eq_sub_of_add_eq' (starProjection_add_starProjection_orthogonal (K := M) x)).symm

/-- When `b` is an inner element, `CFC.sqrt (defectOp b) = defectOp b`. -/
theorem sqrt_defectOp_eq_of_isInnerElement {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b) : CFC.sqrt (defectOp b) = defectOp b := by
  have hidem : defectOp b * defectOp b = defectOp b := by
    rw [defectOp_eq_starProjection_of_isInnerElement hb]
    exact ContinuousLinearMap.ext fun x ↦
      starProjection_eq_self_iff.mpr (starProjection_apply_mem _ x)
  exact CFC.sqrt_unique hidem (defectOp_nonneg (mem_closedBall_zero_iff.mpr hb.norm_le_one))

namespace DeBrangesRovnyakSpace

private lemma toHardy_mem_model_of_isInnerElement {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b) (f : DeBrangesRovnyakSpace b) :
    toHardy b f ∈ (LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ := by
  obtain ⟨u, hu⟩ := f.property; rw [toHardy_apply, ← hu]; change CFC.sqrt (defectOp b) u ∈ _
  rw [sqrt_defectOp_eq_of_isInnerElement hb, defectOp_eq_starProjection_of_isInnerElement hb]
  exact starProjection_apply_mem _ u

private lemma sqrt_defectOp_eq_self_of_isInnerElement {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b)
    (g : ↥((LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ)) :
    CFC.sqrt (defectOp b) g.val = g.val := by
  rw [sqrt_defectOp_eq_of_isInnerElement hb, defectOp_eq_starProjection_of_isInnerElement hb]
  exact starProjection_eq_self_iff.mpr g.property

/-- **Inner model-space identification ($\mathcal{H}(\Theta) \simeq (\Theta H^2)^\perp$).** When
`b` is an inner element of `HInftyBanachAlg (ball 0 1)`, `toHardy b` restricts to a canonical
linear isometric equivalence between `DeBrangesRovnyakSpace b` and
`↥((LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ)`. -/
def innerModelSpaceEquiv {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsInnerElement b) :
    DeBrangesRovnyakSpace b ≃ₗᵢ[ℂ]
      ↥((LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ) where
  toFun f := ⟨toHardy b f, toHardy_mem_model_of_isInnerElement hb f⟩
  map_add' f₁ f₂ := Subtype.ext (map_add (toHardy b) f₁ f₂)
  map_smul' c f := Subtype.ext (map_smul (toHardy b) c f)
  invFun g := ⟨g.val, ⟨g.val, sqrt_defectOp_eq_self_of_isInnerElement hb g⟩⟩
  left_inv f := OperatorRange.ext (toHardy_apply b f)
  right_inv _ := Subtype.ext (toHardy_apply b _)
  norm_map' f := by
    let K := (LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ
    let g : ↥K := ⟨toHardy b f, toHardy_mem_model_of_isInnerElement hb f⟩
    have horth : (g : HardySpace) ∈ ((CFC.sqrt (defectOp b)).ker)ᗮ :=
      ((CFC.sqrt (defectOp b)).ker.mem_orthogonal' g.val).mpr fun w hw ↦ by
        have hw0 : starProjection K w = 0 := by
          rwa [← defectOp_eq_starProjection_of_isInnerElement hb,
            ← sqrt_defectOp_eq_of_isInnerElement hb]
        exact (mem_orthogonal K w).mp ((starProjection_apply_eq_zero_iff K).mp hw0) g.val g.property
    have hf_eq : f = OperatorRange.ofApply (CFC.sqrt (defectOp b)) g.val := by
      apply (injective_toHardy b)
      rw [toHardy_apply b, toHardy_apply b, OperatorRange.val_ofApply,
        sqrt_defectOp_eq_self_of_isInnerElement hb g]
      exact (toHardy_apply b f).symm
    change ‖g‖ = ‖f‖
    rw [hf_eq, OperatorRange.norm_ofApply_of_mem_orthogonal horth, norm_coe]

/-- Explicit ambient action of `DeBrangesRovnyakSpace.innerModelSpaceEquiv`. -/
theorem coe_innerModelSpaceEquiv_def {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : IsInnerElement b)
    (f : DeBrangesRovnyakSpace b) : (innerModelSpaceEquiv hb f : HardySpace) = toHardy b f := by rfl

@[simp, grind =] theorem coe_innerModelSpaceEquiv {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b) (f : DeBrangesRovnyakSpace b) :
    (innerModelSpaceEquiv hb f : HardySpace) = toHardy b f := by rfl

/-- Applying `toHardy b` to `(innerModelSpaceEquiv hb).symm g` recovers `(g : HardySpace)`. -/
@[grind =] theorem toHardy_innerModelSpaceEquiv_symm {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : IsInnerElement b)
    (g : ↥((LinearMap.range (analyticToeplitz b : HardySpace →ₗ[ℂ] HardySpace))ᗮ)) :
    toHardy b ((innerModelSpaceEquiv hb).symm g) = (g : HardySpace) := by
  have h : ((innerModelSpaceEquiv hb).symm g).val = (g : HardySpace) := rfl
  rw [toHardy_apply, h]

end DeBrangesRovnyakSpace
private lemma hardyBasis_repr_eq_pow_mul_of_backwardShift_eq_smul {f : HardySpace} {z : ℂ}
    (hf : hardyBackwardShift f = z • f) (n : ℕ) :
    hardyBasis.repr f n = z ^ n * hardyBasis.repr f 0 := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [← hardyBasis_repr_hardyBackwardShift, hf, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ih, pow_succ', mul_assoc]

/-- For `1 ≤ ‖z‖`, `hardyBackwardShift - z • 1` has trivial kernel on `HardySpace`. -/
theorem ker_hardyBackwardShift_sub_smul_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    LinearMap.ker ((hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) :
      HardySpace →ₗ[ℂ] HardySpace) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have heig : hardyBackwardShift f = z • f := by
    have h0 : (hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) f = 0 := hf
    simpa only [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] using h0
  have hc0 : hardyBasis.repr f 0 = 0 := by
    by_contra hne
    have hsum : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
    have hge : ∀ n : ℕ, ‖hardyBasis.repr f 0‖ ^ 2 ≤ ‖hardyBasis.repr f n‖ ^ 2 := fun n ↦ by
      rw [hardyBasis_repr_eq_pow_mul_of_backwardShift_eq_smul heig n, norm_mul, norm_pow, mul_pow]
      have h1 : 1 ≤ (‖z‖ ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ hz)
      nlinarith [sq_nonneg ‖hardyBasis.repr f 0‖]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero)
      (‖hardyBasis.repr f 0‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    exact (hlt.trans_le (hge N)).false
  refine hardyBasis.repr.injective ?_; ext n
  rw [hardyBasis_repr_eq_pow_mul_of_backwardShift_eq_smul heig n, hc0, mul_zero, map_zero,
    FunLike.coe_zero, Pi.zero_apply]

/-- For `‖z‖ < 1`, the kernel of `hardyBackwardShift - z • 1` on `HardySpace` is spanned by the
Szegő reproducing kernel at `conj z`. -/
theorem ker_hardyBackwardShift_sub_smul_of_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    LinearMap.ker ((hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) :
      HardySpace →ₗ[ℂ] HardySpace) =
      ℂ ∙ HardySpace.reproducingKernel
        ⟨starRingEnd ℂ z, mem_ball_zero_iff.mpr (by simpa using hz)⟩ := by
  let w : ball (0 : ℂ) 1 := ⟨starRingEnd ℂ z, mem_ball_zero_iff.mpr (by simpa using hz)⟩
  have hwz : starRingEnd ℂ (w : ℂ) = z := starRingEnd_self_apply z
  ext f; rw [LinearMap.mem_ker, mem_span_singleton]
  change (hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) f = 0 ↔
    ∃ a : ℂ, a • HardySpace.reproducingKernel w = f
  rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero]
  refine ⟨fun heig ↦ ⟨hardyBasis.repr f 0, hardyBasis.repr.injective <| ?_⟩, ?_⟩
  · ext n
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      HardySpace.hardyBasis_repr_reproducingKernel,
      hardyBasis_repr_eq_pow_mul_of_backwardShift_eq_smul heig n, hwz, mul_comm]
  · rintro ⟨a, rfl⟩
    have hkw : hardyBackwardShift (HardySpace.reproducingKernel w) =
        z • HardySpace.reproducingKernel w := by
      have h0 := hardyBackwardShift_genSzegoKernel_zero w
      rwa [HardySpace.genSzegoKernel_zero, hwz] at h0
    rw [map_smul, hkw, smul_comm]

namespace DeBrangesRovnyakSpace

/-- For `b ∈ closedBall 0 1` and `1 ≤ ‖z‖`, `backwardShift b hb - z • 1` has trivial kernel on
`DeBrangesRovnyakSpace b`. -/
theorem ker_backwardShift_sub_smul_of_one_le {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    LinearMap.ker ((backwardShift b hb -
        z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have hf_hardy : toHardy b f ∈
      LinearMap.ker ((hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) :
        HardySpace →ₗ[ℂ] HardySpace) := by
    have h0 : (backwardShift b hb -
        z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) f = 0 := hf
    have h1 : hardyBackwardShift (toHardy b f) - z • toHardy b f = 0 := by
      simpa only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, map_zero,
        toHardy_backwardShift] using congrArg (toHardy b) h0
    change (hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) (toHardy b f) = 0
    simpa only [sub_apply, smul_apply, one_apply_eq_self] using h1
  rw [ker_hardyBackwardShift_sub_smul_of_one_le hz, Submodule.mem_bot] at hf_hardy
  exact (injective_toHardy b) (hf_hardy.trans (map_zero (toHardy b)).symm)

/-- For `b ∈ closedBall 0 1` and `ω : ball 0 1`, `conj ω` is an eigenvalue of `backwardShift b hb`
on `DeBrangesRovnyakSpace b` iff `HardySpace.reproducingKernel ω` belongs to `range (toHardy b)`. -/
theorem exists_ne_zero_backwardShift_eq_smul_iff {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (ω : ball (0 : ℂ) 1) :
    (∃ f : DeBrangesRovnyakSpace b,
        f ≠ 0 ∧ backwardShift b hb f = starRingEnd ℂ (ω : ℂ) • f) ↔
      HardySpace.reproducingKernel ω ∈
        LinearMap.range ((toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace) := by
  constructor
  · rintro ⟨f, hf_ne, hf_eig⟩
    have hnorm : ‖starRingEnd ℂ (ω : ℂ)‖ < 1 := by
      simpa only [norm_conj] using mem_ball_zero_iff.mp ω.property
    have hker : toHardy b f ∈
        LinearMap.ker ((hardyBackwardShift -
            starRingEnd ℂ (ω : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)) :
          HardySpace →ₗ[ℂ] HardySpace) := by
      change (hardyBackwardShift - starRingEnd ℂ (ω : ℂ) • 1) (toHardy b f) = 0
      rw [sub_apply, smul_apply, one_apply_eq_self, ← toHardy_backwardShift b hb f, hf_eig,
        map_smul, sub_self]
    rw [ker_hardyBackwardShift_sub_smul_of_lt_one hnorm, mem_span_singleton] at hker
    obtain ⟨a, ha⟩ := hker
    have hkw_eq : HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (starRingEnd ℂ (ω : ℂ)),
          mem_ball_zero_iff.mpr (by simpa using hnorm)⟩ = HardySpace.reproducingKernel ω :=
      congrArg HardySpace.reproducingKernel (Subtype.ext (starRingEnd_self_apply (ω : ℂ)))
    rw [hkw_eq] at ha
    have ha_ne : a ≠ 0 := fun ha0 ↦ hf_ne <| (injective_toHardy b) <| by
      rw [← ha, ha0, zero_smul, map_zero]
    exact ⟨a⁻¹ • f, by rw [coe_coe, map_smul, ← ha, inv_smul_smul₀ ha_ne]⟩
  · rintro ⟨g, hg⟩
    change toHardy b g = HardySpace.reproducingKernel ω at hg
    refine ⟨g, fun h0 ↦ HardySpace.reproducingKernel_ne_zero ω (by rw [← hg, h0, map_zero]), ?_⟩
    apply (injective_toHardy b)
    rw [toHardy_backwardShift, map_smul, hg, ← HardySpace.genSzegoKernel_zero,
      hardyBackwardShift_genSzegoKernel_zero]

/-- **Extreme-symbol kernel membership criterion.** When `b ∈ closedBall 0 1` is an extreme point
of `closedBall 0 1` and `ω : ball 0 1`, `HardySpace.reproducingKernel ω` lies in
`range (toHardy b)` if and only if `b.evalHInftyDisc ω = 0`. -/
theorem reproducingKernel_mem_range_toHardy_iff_of_mem_extremePoints
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hext : b ∈ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    HardySpace.reproducingKernel ω ∈
        LinearMap.range ((toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace) ↔
      evalHInftyDisc b ω = 0 := by
  refine ⟨fun hmem ↦ ?_, fun h0 ↦ ⟨reproducingKernel b ω, ?_⟩⟩
  · by_contra hne
    have hkb : toHardy b (reproducingKernel b ω) ∈
        LinearMap.range ((toHardy b : DeBrangesRovnyakSpace b →L[ℂ] HardySpace) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] HardySpace) := ⟨reproducingKernel b ω, rfl⟩
    have hsub := sub_mem hmem hkb
    rw [toHardy_reproducingKernel hb ω, sub_sub_cancel] at hsub
    have hTb_mem : analyticToeplitz b (HardySpace.reproducingKernel ω) ∈
        LinearMap.range ((CFC.sqrt (defectOp b) : HardySpace →L[ℂ] HardySpace) :
          HardySpace →ₗ[ℂ] HardySpace) := by
      have h1 := smul_mem _ (starRingEnd ℂ (evalHInftyDisc b ω))⁻¹ hsub
      rw [inv_smul_smul₀ ((map_ne_zero (starRingEnd ℂ)).mpr hne)] at h1
      change _ ∈ (toHardy b).range at h1; rwa [range_toHardy] at h1
    have hT_norm : ‖analyticToeplitz b‖ ≤ 1 :=
      (norm_analyticToeplitz b).trans_le (mem_closedBall_zero_iff.mp hb)
    rw [defectOp_def] at hTb_mem
    obtain ⟨K, hK, hbd⟩ := exists_inner_sq_le_defect_of_map_mem_range_sqrt hT_norm hTb_mem
    exact not_mem_extremePoints_of_eval_le_defect hb ω.property hK
      (fun u ↦ by simpa only [HardySpace.inner_reproducingKernel] using hbd u) hext
  · change toHardy b (reproducingKernel b ω) = HardySpace.reproducingKernel ω
    rw [toHardy_reproducingKernel hb ω, h0, map_zero, zero_smul, sub_zero]

/-- **Extreme-symbol point spectrum of $X_b$.** When `b ∈ closedBall 0 1` is an extreme point of
`closedBall 0 1` and `ω : ball 0 1`, `conj ω` is an eigenvalue of `backwardShift b hb` if and only
if `b.evalHInftyDisc ω = 0`. -/
theorem exists_ne_zero_backwardShift_eq_smul_iff_of_mem_extremePoints
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hext : b ∈ extremePoints ℝ (closedBall 0 1)) (ω : ball (0 : ℂ) 1) :
    (∃ f : DeBrangesRovnyakSpace b,
        f ≠ 0 ∧ backwardShift b hb f = starRingEnd ℂ (ω : ℂ) • f) ↔
      evalHInftyDisc b ω = 0 :=
  (exists_ne_zero_backwardShift_eq_smul_iff hb ω).trans
    (reproducingKernel_mem_range_toHardy_iff_of_mem_extremePoints hb hext ω)

private lemma eq_zero_of_eqOn_evalHInftyDisc_zero {b : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (heq0 : Set.EqOn (evalHInftyDisc b) 0 (ball (0 : ℂ) 1)) : b = 0 := by
  have hhardy0 : symbolHardy b = 0 :=
    (HardySpace.eqOn_diskFunction_zero_iff (symbolHardy b)).mp fun z hz ↦ by
      rw [diskFunction_symbolHardy b (mem_ball_zero_iff.mp hz)]; exact heq0 hz
  have hT0 : analyticToeplitz b = 0 := ContinuousLinearMap.ext fun g ↦
    (HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ by
      have hz1 := mem_ball_zero_iff.mp hz
      rw [diskFunction_analyticToeplitz b g hz1, ← diskFunction_symbolHardy b hz1, hhardy0,
        HardySpace.diskFunction_zero, zero_mul, Pi.zero_apply]
  exact norm_eq_zero.mp (by rw [← norm_analyticToeplitz, hT0, norm_zero])

/-- **Cowen–Douglas non-membership in the extreme case.** If `b ∈ closedBall 0 1` is an extreme
point of `closedBall 0 1`, then for every `n : ℕ` and every nonempty open set `Ω ⊆ ℂ`,
`backwardShift b hb` does not belong to the Cowen–Douglas class `B_n(Ω)`. -/
theorem not_isCowenDouglas_backwardShift_of_mem_extremePoints
    {b : HInftyBanachAlg (ball (0 : ℂ) 1)} (hb : b ∈ closedBall 0 1)
    (hext : b ∈ extremePoints ℝ (closedBall 0 1)) (n : ℕ) {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) : ¬ IsCowenDouglas n Ω (backwardShift b hb) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact not_isCowenDouglas_zero_of_nonempty hΩ_ne (backwardShift b hb)
  · intro hCD
    have hker_ne_bot : ∀ z ∈ Ω,
        LinearMap.ker ((backwardShift b hb -
            z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) ≠ ⊥ := fun z hz hbot ↦ by
      have hr := hCD.rank_ker_eq hz; rw [hbot, rank_bot] at hr
      exact (Nat.cast_ne_zero.mpr hn.ne') hr.symm
    have hΩ_sub : ∀ z ∈ Ω, ‖z‖ < 1 := fun z hz ↦ by
      by_contra hge
      exact hker_ne_bot z hz (ker_backwardShift_sub_smul_of_one_le hb (not_lt.mp hge))
    have hvan : ∀ z ∈ Ω, evalHInftyDisc b (starRingEnd ℂ z) = 0 := fun z hz ↦ by
      let ω : ball (0 : ℂ) 1 :=
        ⟨starRingEnd ℂ z, mem_ball_zero_iff.mpr (by simpa using hΩ_sub z hz)⟩
      obtain ⟨f, hf_mem, hf_ne⟩ := exists_mem_ne_zero_of_ne_bot (hker_ne_bot z hz)
      have hf_eig : backwardShift b hb f = starRingEnd ℂ (ω : ℂ) • f := by
        have h0 : (backwardShift b hb -
            z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) f = 0 := hf_mem
        rw [show starRingEnd ℂ (ω : ℂ) = z from starRingEnd_self_apply z]
        simpa only [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] using h0
      exact (exists_ne_zero_backwardShift_eq_smul_iff_of_mem_extremePoints hb hext ω).mp
        ⟨f, hf_ne, hf_eig⟩
    obtain ⟨z₀, hz₀⟩ := hΩ_ne
    let w₀ : ℂ := starRingEnd ℂ z₀
    have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (by simpa [w₀] using hΩ_sub z₀ hz₀)
    have hev0 : evalHInftyDisc b =ᶠ[𝓝 w₀] 0 := by
      have hU_open : IsOpen ((starRingEnd ℂ) ⁻¹' Ω) := hΩ_open.preimage continuous_conj
      have hw₀_U : w₀ ∈ (starRingEnd ℂ) ⁻¹' Ω := by
        change starRingEnd ℂ (starRingEnd ℂ z₀) ∈ Ω; rwa [starRingEnd_self_apply]
      filter_upwards [hU_open.mem_nhds hw₀_U] with w hw
      simpa only [starRingEnd_self_apply, Pi.zero_apply] using hvan (starRingEnd ℂ w) hw
    have hb0 : b = 0 := eq_zero_of_eqOn_evalHInftyDisc_zero <|
      ((differentiableOn_evalHInftyDisc b).analyticOnNhd
        isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hw₀_ball hev0
    subst hb0
    exact not_mem_extremePoints_closedBall_of_norm_lt_one (b := 0)
      (by rw [norm_zero]; exact zero_lt_one) hext

end DeBrangesRovnyakSpace

end InnerAndExtreme

end DeBrangesRovnyak
