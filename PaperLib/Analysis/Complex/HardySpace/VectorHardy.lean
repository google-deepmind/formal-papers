/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz
public import TauCeti.Analysis.Fourier.Uniqueness
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
public import TauCeti.MeasureTheory.Function.Lp.Star

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vector-Valued Boundary Hardy Spaces

This module develops vector-valued boundary Hardy spaces $H^2(\mathbb{T}; E)$ and
$H^\infty(\mathbb{T}; E)$ on `UnitAddCircle` with normalized Haar measure
`VectorHardy.circleMeasure := AddCircle.haarAddCircle (T := 1)`, without any finite-dimensionality
assumption.

For an arbitrary complex normed (resp. Banach) space $E$, we construct the contractive inclusion
`linftyToL2`, the closed Hardy submodules `hardySubmodule E` (with carrier `HardySpace E`) and
`hardyInfty E`, holomorphic disk evaluation `diskEval`, the unilateral forward shift `hardyShift`,
and the vector Szegő kernel `szegoKernel`. For an arbitrary complex Hilbert space $E$, the Fourier
modes `fourierMode n x` yield a Hilbert-sum Parseval decomposition, orthogonal Riesz projections
`hardyProj` and `hardyAmbientProj`, the Szegő reproducing property with sharp estimate
$\|f(w)\| \le \|f\| / \sqrt{1 - |w|^2}$, the backward shift `hardyBackwardShift` with defect
formula $(I - S S^*) f = k_0(f(0))$ and strong stability $\|(S^*)^n f\| \to 0$, and isometric
compatibility `hardySpaceComplexEquiv` with `TauCeti.HardySpace` when $E = \mathbb{C}$.

All results are proved under standard Lean axioms.

## Main declarations

- `VectorHardy.circleMeasure`, `VectorHardy.linftyToL2`: circle Haar measure and $L^\infty \to L^2$.
- `VectorHardy.hardySubmodule`, `VectorHardy.HardySpace`, `VectorHardy.hardyInfty`: vector-valued
  $H^2(\mathbb{T}; E)$ and $H^\infty(\mathbb{T}; E)$ with completeness.
- `VectorHardy.diskEval`, `VectorHardy.hasFPowerSeriesOnBall_diskEval`,
  `VectorHardy.analyticOnNhd_diskEval`, `VectorHardy.differentiableOn_diskEval`,
  `VectorHardy.eqOn_diskEval_zero_iff`: holomorphic disk extension and uniqueness.
- `VectorHardy.fourierMode`, `VectorHardy.hasSum_fourierMode_fourierCoeff`,
  `VectorHardy.parseval_inner`, `VectorHardy.parseval_norm_sq`, `VectorHardy.norm_diskEval_le`:
  Fourier modes, Parseval identities, and sharp disk evaluation bound.
- `VectorHardy.hardyProj`, `VectorHardy.hardyAmbientProj`,
  `VectorHardy.fourierCoeff_hardyAmbientProj`, `VectorHardy.mem_hardySubmodule_orthogonal_iff`:
  orthogonal Riesz projections.
- `VectorHardy.szegoKernel`, `VectorHardy.fourierCoeff_szegoKernel`,
  `VectorHardy.diskEval_szegoKernel`, `VectorHardy.inner_szegoKernel`,
  `VectorHardy.szegoKernel_mem_hardyInfty`: vector Szegő reproducing kernel.
- `VectorHardy.hardyShift`, `VectorHardy.hardyBackwardShift`, `VectorHardy.isometry_hardyShift`,
  `VectorHardy.hardyBackwardShift_comp_hardyShift`, `VectorHardy.one_sub_hardyShift_comp_adjoint`,
  `VectorHardy.coe_hardyBackwardShift_apply`, `VectorHardy.diskEval_hardyBackwardShift`,
  `VectorHardy.tendsto_hardyBackwardShift_pow_apply`: forward and backward shifts.
- `VectorHardy.hardySubmodule_complex_eq`, `VectorHardy.hardySpaceComplexEquiv`: compatibility with
  `TauCeti.HardySpace`.

## References

* Rewayat Khan, Yagoub Ameur, Jamroz Khan, *Characterizations of Matrix Valued Asymmetric
  Truncated Toeplitz Operators*, arXiv:2103.15719 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Submodule Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace VectorHardy

/-- Normalized Haar probability measure on `UnitAddCircle`. -/
abbrev circleMeasure : Measure UnitAddCircle :=
  AddCircle.haarAddCircle (T := 1)

private theorem hasSum_int_iff_nat {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℤ → α} (hf : ∀ n : ℤ, n < 0 → f n = 0) {a : α} :
    HasSum f a ↔ HasSum (fun n : ℕ ↦ f (n : ℤ)) a := by
  refine (Function.Injective.hasSum_iff Nat.cast_injective ?_).symm
  intro n hn
  apply hf n
  by_contra h
  exact hn ⟨n.toNat, by omega⟩

/-! ### `L∞ → L²` embedding, boundary Hardy spaces, Fourier modes, and forward shift -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem integrable_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp E p circleMeasure) :
    Integrable (f : UnitAddCircle → E) circleMeasure :=
  (Lp.memLp f).integrable Fact.out

private def fourierCoeffCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℤ) :
    Lp E p circleMeasure →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ AddCircle.fourierCoeff (f : UnitAddCircle → E) n
      map_add' := fun f g ↦ by
        rw [congrFun (AddCircle.fourierCoeff_congr_ae (Lp.coeFn_add f g)) n]
        exact congrFun (AddCircle.fourierCoeff_add (integrable_lp f) (integrable_lp g)) n
      map_smul' := fun c f ↦ by
        rw [congrFun (AddCircle.fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n]
        exact AddCircle.fourierCoeff_const_smul (f : UnitAddCircle → E) c n }
    1 fun f ↦ by
      rw [one_mul]
      calc ‖AddCircle.fourierCoeff (f : UnitAddCircle → E) n‖
          ≤ ∫ t, ‖AddCircle.fourier (-n) t • (f : UnitAddCircle → E) t‖ ∂circleMeasure :=
            norm_integral_le_integral_norm _
        _ = ∫ t, ‖(f : UnitAddCircle → E) t‖ ∂circleMeasure := by
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
        _ ≤ (circleMeasure Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖f‖ :=
            Lp.integral_norm_le_mul_norm f
        _ = ‖f‖ := by simp [measure_univ]

private theorem fourierCoeff_coe_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (f g : Lp E p circleMeasure)
    (n : ℤ) :
    AddCircle.fourierCoeff ((f + g : Lp E p circleMeasure) : UnitAddCircle → E) n =
      AddCircle.fourierCoeff (f : UnitAddCircle →
          E) n + AddCircle.fourierCoeff (g : UnitAddCircle → E) n :=
  (fourierCoeffCLM (E := E) (p := p) n).map_add f g

private theorem fourierCoeff_coe_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (f g : Lp E p circleMeasure)
    (n : ℤ) :
    AddCircle.fourierCoeff ((f - g : Lp E p circleMeasure) : UnitAddCircle → E) n =
      AddCircle.fourierCoeff (f : UnitAddCircle →
          E) n - AddCircle.fourierCoeff (g : UnitAddCircle → E) n :=
  (fourierCoeffCLM (E := E) (p := p) n).map_sub f g

private theorem fourierCoeff_coe_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    (f : Lp E p circleMeasure) (n : ℤ) :
    AddCircle.fourierCoeff ((c • f : Lp E p circleMeasure) : UnitAddCircle → E) n =
      c • AddCircle.fourierCoeff (f : UnitAddCircle → E) n :=
  (fourierCoeffCLM (E := E) (p := p) n).map_smul c f

private theorem fourierCoeff_coe_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℤ) :
    AddCircle.fourierCoeff ((0 : Lp E p circleMeasure) : UnitAddCircle → E) n = 0 :=
  (fourierCoeffCLM (E := E) (p := p) n).map_zero

private theorem norm_fourierCoeff_lp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp E p circleMeasure) (n : ℤ) :
    ‖AddCircle.fourierCoeff (f : UnitAddCircle → E) n‖ ≤ ‖f‖ := by
  have h := (fourierCoeffCLM (E := E) (p := p) n).le_opNorm f
  have h1 : ‖fourierCoeffCLM (E := E) (p := p) n‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact h.trans (mul_le_of_le_one_left (norm_nonneg f) h1)

private theorem isClosed_neg_fourierCoeff_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed {f : Lp E p circleMeasure |
      ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0} := by
  have h : {f : Lp E p circleMeasure |
      ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0} =
      ⋂ (n : ℤ) (_ : n < 0), (fourierCoeffCLM (E := E) (p := p) n) ⁻¹' {0} := by
    ext f; simp [fourierCoeffCLM]
  rw [h]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (fourierCoeffCLM n).continuous

/-- The canonical contractive inclusion $L^\infty(\mathbb{T}; E) \to L^2(\mathbb{T}; E)$ on the
unit circle equipped with normalized Haar probability measure. -/
def linftyToL2 : Lp E ∞ circleMeasure →L[ℂ] Lp E 2 circleMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent le_top).toLp (f : UnitAddCircle → E)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).mono_exponent le_top).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent le_top).toLp _)
            (((Lp.memLp g).mono_exponent le_top).toLp _),
          ((Lp.memLp f).mono_exponent le_top).coeFn_toLp,
          ((Lp.memLp g).mono_exponent le_top).coeFn_toLp] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).mono_exponent le_top).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent le_top).toLp _),
          ((Lp.memLp f).mono_exponent le_top).coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, RingHom.id_apply, h3, Pi.smul_apply, h4] }
    1 fun f ↦ by
      rw [one_mul]
      change ‖((Lp.memLp f).mono_exponent le_top).toLp (f : UnitAddCircle → E)‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_le_eLpNorm_of_exponent_le (le_top : (2 : ℝ≥0∞) ≤ ∞))

/-- `linftyToL2 f` has the same almost-everywhere representative as `f`. -/
theorem coeFn_linftyToL2 (f : Lp E ∞ circleMeasure) :
    (linftyToL2 f : UnitAddCircle → E) =ᵐ[circleMeasure] f := by
  exact ((Lp.memLp f).mono_exponent le_top).coeFn_toLp

/-- The embedding `linftyToL2` is contractive. -/
theorem norm_linftyToL2_le (f : Lp E ∞ circleMeasure) : ‖linftyToL2 f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_linftyToL2 f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (le_top : (2 : ℝ≥0∞) ≤ ∞))

/-- `linftyToL2` preserves all Fourier coefficients. -/
@[simp]
theorem fourierCoeff_linftyToL2 (f : Lp E ∞ circleMeasure) (n : ℤ) :
    AddCircle.fourierCoeff (linftyToL2 f : UnitAddCircle →
        E) n = AddCircle.fourierCoeff (f : UnitAddCircle → E) n :=
  congrFun (AddCircle.fourierCoeff_congr_ae (coeFn_linftyToL2 f)) n

/-- `linftyToL2` is injective. -/
theorem linftyToL2_injective : Function.Injective (linftyToL2 (E := E)) := fun f g h ↦
  Lp.ext ((coeFn_linftyToL2 f).symm.trans (h ▸ coeFn_linftyToL2 g))

variable (E) in
/-- The vector-valued boundary Hardy submodule $H^2(\mathbb{T}; E) \subseteq L^2(\mathbb{T}; E)$
consisting of classes whose negative Bochner Fourier coefficients vanish. -/
def hardySubmodule : Submodule ℂ (Lp E 2 circleMeasure) where
  carrier := {f | ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0}
  add_mem' {f g} hf hg n hn := by
    rw [fourierCoeff_coe_add, hf n hn, hg n hn, add_zero]
  zero_mem' n _ := fourierCoeff_coe_zero n
  smul_mem' c {f} hf n hn := by
    rw [fourierCoeff_coe_smul, hf n hn, smul_zero]

/-- Definitional carrier characterization of `hardySubmodule`. -/
theorem hardySubmodule_def :
    (hardySubmodule E : Set (Lp E 2 circleMeasure)) =
      {f : Lp E 2 circleMeasure | ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle →
          E) n = 0} :=
  (rfl)

/-- Membership in `hardySubmodule E` is equivalent to vanishing negative Fourier coefficients. -/
@[simp]
theorem mem_hardySubmodule_iff (f : Lp E 2 circleMeasure) :
    f ∈ hardySubmodule E ↔ ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0 :=
  Iff.rfl

/-- `hardySubmodule E` is closed in `Lp E 2 circleMeasure`. -/
theorem isClosed_hardySubmodule : IsClosed (hardySubmodule E : Set (Lp E 2 circleMeasure)) :=
  isClosed_neg_fourierCoeff_zero

variable (E) in
/-- The vector-valued boundary Hardy space $H^2(\mathbb{T}; E)$ as a subtype of
`Lp E 2 circleMeasure`. -/
abbrev HardySpace :=
  ↥(hardySubmodule E)

/-- The vector-valued boundary Hardy space is complete whenever `E` is complete. -/
instance instCompleteSpaceHardySpace [CompleteSpace E] : CompleteSpace (HardySpace E) :=
  isClosed_hardySubmodule.completeSpace_coe

/-- Negative Fourier coefficients of a Hardy function vanish. -/
theorem fourierCoeff_eq_zero_of_neg (f : HardySpace E) {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) n = 0 :=
  f.property n hn

/-- Every Fourier coefficient of a Hardy function is bounded by its `H²` norm. -/
theorem norm_fourierCoeff_le (f : HardySpace E) (n : ℤ) :
    ‖AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) n‖ ≤ ‖f‖ :=
  norm_fourierCoeff_lp_le (f : Lp E 2 circleMeasure) n

variable (E) in
/-- The bounded vector-valued Hardy submodule $H^\infty(\mathbb{T}; E)$ inside
$L^\infty(\mathbb{T}; E)$, consisting of classes with vanishing negative Fourier coefficients. -/
def hardyInfty : Submodule ℂ (Lp E ∞ circleMeasure) where
  carrier := {f | ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0}
  add_mem' {f g} hf hg n hn := by
    rw [fourierCoeff_coe_add, hf n hn, hg n hn, add_zero]
  zero_mem' n _ := fourierCoeff_coe_zero n
  smul_mem' c {f} hf n hn := by
    rw [fourierCoeff_coe_smul, hf n hn, smul_zero]

/-- Definitional carrier characterization of `hardyInfty`. -/
theorem hardyInfty_def :
    (hardyInfty E : Set (Lp E ∞ circleMeasure)) =
      {f : Lp E ∞ circleMeasure | ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle →
          E) n = 0} :=
  (rfl)

/-- Membership in `hardyInfty E` is equivalent to vanishing negative Fourier coefficients. -/
@[simp]
theorem mem_hardyInfty_iff (f : Lp E ∞ circleMeasure) :
    f ∈ hardyInfty E ↔ ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0 :=
  Iff.rfl

/-- `hardyInfty E` is closed in `Lp E ∞ circleMeasure`. -/
theorem isClosed_hardyInfty : IsClosed (hardyInfty E : Set (Lp E ∞ circleMeasure)) :=
  isClosed_neg_fourierCoeff_zero

/-- The bounded Hardy space `hardyInfty E` is complete whenever `E` is complete. -/
instance instCompleteSpaceHardyInfty [CompleteSpace E] : CompleteSpace (hardyInfty E) :=
  isClosed_hardyInfty.completeSpace_coe

/-- Under `linftyToL2`, an `L∞` function lands in `H²` iff it belongs to `H∞`. -/
theorem linftyToL2_mem_hardySubmodule_iff (f : Lp E ∞ circleMeasure) :
    linftyToL2 f ∈ hardySubmodule E ↔ f ∈ hardyInfty E := by
  simp [mem_hardySubmodule_iff, mem_hardyInfty_iff]

/-- Multiplying an `L²` function by the bounded Fourier monomial `e_k` shifts its Fourier
coefficients by `k`. -/
theorem fourierCoeff_fourierLp_smul (k : ℤ) (f : Lp E 2 circleMeasure) (n : ℤ) :
    AddCircle.fourierCoeff (Lp.multiplicationOperator (AddCircle.fourierLp (T :=
        1) ∞ k) f : UnitAddCircle → E) n =
      AddCircle.fourierCoeff (f : UnitAddCircle → E) (n - k) := by
  have hae : (Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ k) f : UnitAddCircle → E)
      =ᵐ[circleMeasure] fun t ↦ AddCircle.fourier k t • f t := by
    filter_upwards [Lp.multiplicationOperator_ae (AddCircle.fourierLp (T := 1) ∞ k) f,
      AddCircle.coeFn_fourierLp (T := 1) ∞ k] with t h1 h2
    rw [h1, h2]
  rw [congrFun (AddCircle.fourierCoeff_congr_ae hae) n, AddCircle.fourierCoeff,
    AddCircle.fourierCoeff]
  congr 1
  funext t
  rw [smul_smul, ← AddCircle.fourier_add]
  congr 3
  ring

/-- Holomorphic disk evaluation $f(w) = \sum_{n=0}^\infty w^n \widehat{f}(n)$ of a Hardy function.
Outside the open unit disk the value is the `tsum` default. -/
def diskEval (f : HardySpace E) (w : ℂ) : E :=
  ∑' n : ℕ, w ^ n • AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ)

/-- Definitional power-series formula for `diskEval`. -/
theorem diskEval_def (f : HardySpace E) (w : ℂ) :
    diskEval f w = ∑' n : ℕ, w ^ n • AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ) :=
  (rfl)

/-- Evaluation at the origin returns the zeroth Fourier coefficient. -/
@[simp]
theorem diskEval_zero_arg (f : HardySpace E) :
    diskEval f 0 = AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) 0 := by
  rw [diskEval, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

/-- Disk evaluation of the zero Hardy function vanishes identically. -/
@[simp]
theorem diskEval_zero (w : ℂ) : diskEval (0 : HardySpace E) w = 0 := by
  simp only [diskEval, Submodule.coe_zero, fourierCoeff_coe_zero, smul_zero, tsum_zero]

/-- Disk evaluation commutes with scalar multiplication at every point. -/
theorem diskEval_smul (c : ℂ) (f : HardySpace E) (w : ℂ) :
    diskEval (c • f) w = c • diskEval f w := by
  simp only [diskEval, Submodule.coe_smul_of_tower, fourierCoeff_coe_smul]
  rw [← tsum_const_smul'']
  refine tsum_congr fun n ↦ ?_
  exact smul_comm (w ^ n) c _

/-- The unilateral forward shift $S f = e_1 f$ on `HardySpace E`. -/
def hardyShift : HardySpace E →L[ℂ] HardySpace E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ 1) (f : Lp E 2 circleMeasure),
          fun n hn ↦ by rw [fourierCoeff_fourierLp_smul]; exact f.property (n - 1) (by omega)⟩
      map_add' := fun f g ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c f ↦ Subtype.ext (map_smul _ _ _) }
    1 fun f ↦ by
      rw [one_mul]
      change ‖Lp.multiplicationOperator (AddCircle.fourierLp (T :=
          1) ∞ 1) (f : Lp E 2 circleMeasure)‖ ≤ ‖f‖
      rw [Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        (TauCeti.ae_norm_fourierLp_eq_one ∞ 1)]
      exact le_rfl

/-- Ambient `L²` formula for `hardyShift`. -/
theorem coe_hardyShift_apply (f : HardySpace E) :
    (hardyShift f : Lp E 2 circleMeasure) =
      Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ 1) (f : Lp E 2 circleMeasure) :=
  (rfl)

/-- `hardyShift` shifts all Fourier coefficients up by `1`. -/
@[simp]
theorem fourierCoeff_hardyShift (f : HardySpace E) (n : ℤ) :
    AddCircle.fourierCoeff (hardyShift f : Lp E 2 circleMeasure) n =
      AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n - 1) :=
  fourierCoeff_fourierLp_smul 1 (f : Lp E 2 circleMeasure) n

/-- `hardyShift` preserves norms on `HardySpace E`. -/
theorem norm_hardyShift_apply (f : HardySpace E) : ‖hardyShift f‖ = ‖f‖ := by
  change ‖Lp.multiplicationOperator (AddCircle.fourierLp (T :=
      1) ∞ 1) (f : Lp E 2 circleMeasure)‖ = ‖f‖
  exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
    (TauCeti.ae_norm_fourierLp_eq_one ∞ 1) (f : Lp E 2 circleMeasure)

/-- The unilateral forward shift is an isometry on `HardySpace E`. -/
theorem isometry_hardyShift : Isometry (hardyShift (E := E)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_hardyShift_apply

/-- The `n`-th vector-valued Fourier mode $t \mapsto e^{2\pi i n t} x$ in $L^2(\mathbb{T}; E)$. -/
def fourierMode (n : ℤ) (x : E) : Lp E 2 circleMeasure :=
  Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ n) (Lp.constL 2 circleMeasure ℂ x)

/-- Definitional formula for `fourierMode`. -/
theorem fourierMode_def (n : ℤ) (x : E) :
    fourierMode n x =
      Lp.multiplicationOperator (AddCircle.fourierLp (T :=
          1) ∞ n) (Lp.constL 2 circleMeasure ℂ x) :=
  (rfl)

/-- Almost-everywhere representative of `fourierMode n x`. -/
theorem coeFn_fourierMode (n : ℤ) (x : E) :
    (fourierMode n x : UnitAddCircle → E) =ᵐ[circleMeasure] fun t ↦ AddCircle.fourier n t • x := by
  rw [fourierMode_def]
  filter_upwards [Lp.multiplicationOperator_ae (AddCircle.fourierLp (T := 1) ∞ n)
      (Lp.constL 2 circleMeasure ℂ x),
    AddCircle.coeFn_fourierLp (T := 1) ∞ n, Lp.coeFn_const 2 circleMeasure x] with t h1 h2 h3
  rw [h1, h2, Lp.constL_apply, h3, Function.const_apply]

/-- The `L²` norm of `fourierMode n x` equals `‖x‖`. -/
@[simp]
theorem norm_fourierMode (n : ℤ) (x : E) : ‖fourierMode n x‖ = ‖x‖ := by
  rw [fourierMode_def, Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
      (TauCeti.ae_norm_fourierLp_eq_one ∞ n),
    Lp.constL_apply, Lp.norm_const' 2 circleMeasure x two_ne_zero ENNReal.ofNat_ne_top]
  simp [measureReal_def, measure_univ]

end NormedSpace

/-! ### Disk holomorphy, uniqueness, and Szegő kernels on Banach spaces -/

section BanachSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The `k`-th Fourier coefficient of `fourierMode n x` is `x` if `k = n` and `0` otherwise. -/
@[simp]
theorem fourierCoeff_fourierMode (n : ℤ) (x : E) (k : ℤ) :
    AddCircle.fourierCoeff (fourierMode n x : UnitAddCircle → E) k = if k = n then x else 0 := by
  rw [congrFun (AddCircle.fourierCoeff_congr_ae (coeFn_fourierMode n x)) k, AddCircle.fourierCoeff]
  have h : (fun t : UnitAddCircle ↦ AddCircle.fourier (-k) t • (AddCircle.fourier n t • x)) =
      fun t : UnitAddCircle ↦ (AddCircle.fourier (-k) t * AddCircle.fourier n t) • x :=
    funext fun t ↦ smul_smul _ _ _
  rw [h, integral_smul_const]
  have hfc : (∫ t : UnitAddCircle,
      AddCircle.fourier (-k) t * AddCircle.fourier n t ∂circleMeasure) =
      if k = n then 1 else 0 := by
    simpa [AddCircle.fourierCoeff, smul_eq_mul, Pi.single_apply] using
      congrFun (AddCircle.fourierCoeff_fourier (T := 1) n) k
  rw [hfc]
  split_ifs <;> simp

/-- Every nonnegative Fourier mode lies in `hardySubmodule E`. -/
theorem fourierMode_mem_hardySubmodule (n : ℕ) (x : E) :
    fourierMode (n : ℤ) x ∈ hardySubmodule E := fun k hk ↦ by
  rw [fourierCoeff_fourierMode, ite_eq_right (by omega)]

/-- On the open unit disk, the power series defining `diskEval f w` is absolutely summable. -/
theorem summable_pow_smul_fourierCoeff (f : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ ↦ w ^ n • AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_right ‖f‖) fun n ↦ ?_
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le f n) (by positivity)

/-- On the open unit disk, `diskEval f w` is the sum of its power series. -/
theorem hasSum_diskEval (f : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ w ^ n • AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ))
      (diskEval f w) :=
  (summable_pow_smul_fourierCoeff f hw).hasSum

/-- On the open unit disk, `diskEval` is additive in the Hardy function. -/
theorem diskEval_add (f g : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (f + g) w = diskEval f w + diskEval g w := by
  refine (hasSum_diskEval (f + g) hw).unique ?_
  convert (hasSum_diskEval f hw).add (hasSum_diskEval g hw) using 1
  funext n
  rw [Submodule.coe_add, fourierCoeff_coe_add, smul_add]

/-- On the open unit disk, `diskEval` respects subtraction of Hardy functions. -/
theorem diskEval_sub (f g : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (f - g) w = diskEval f w - diskEval g w := by
  refine (hasSum_diskEval (f - g) hw).unique ?_
  convert (hasSum_diskEval f hw).sub (hasSum_diskEval g hw) using 1
  funext n
  rw [Submodule.coe_sub, fourierCoeff_coe_sub, smul_sub]

/-- `diskEval f` equals the sum of its Taylor power series on the open unit disk. -/
theorem hasFPowerSeriesOnBall_diskEval (f : HardySpace E) :
    HasFPowerSeriesOnBall (diskEval f)
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
        (AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ))) 0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ E :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
      (AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ))
  have hr : (1 : ℝ≥0∞) ≤ p.radius := by
    simpa using p.le_radius_of_bound ‖f‖ (r := 1) fun n ↦ by
      rw [NNReal.coe_one, one_pow, mul_one, ContinuousMultilinearMap.norm_mkPiRing]
      exact norm_fourierCoeff_le f n
  have hps := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).mono zero_lt_one hr
  have hsum : p.sum = diskEval f := funext fun w ↦ by
    rw [FormalMultilinearSeries.sum, diskEval]
    exact tsum_congr fun n ↦ by simp [p, ContinuousMultilinearMap.mkPiRing_apply]
  rwa [hsum] at hps

/-- `diskEval f` is analytic on the open unit disk. -/
theorem analyticOnNhd_diskEval (f : HardySpace E) :
    AnalyticOnNhd ℂ (diskEval f) (Metric.ball 0 1) := fun w hw ↦ by
  simpa using (hasFPowerSeriesOnBall_diskEval f).analyticAt_of_mem
    (y := w) (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hw)

/-- `diskEval f` is holomorphic on the open unit disk. -/
theorem differentiableOn_diskEval (f : HardySpace E) :
    DifferentiableOn ℂ (diskEval f) (Metric.ball 0 1) :=
  (analyticOnNhd_diskEval f).differentiableOn

private theorem eq_of_forall_fourierCoeff_eq {f g : HardySpace E}
    (h : ∀ n : ℕ, AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ) =
      AddCircle.fourierCoeff (g : Lp E 2 circleMeasure) (n : ℤ)) : f = g := by
  apply Subtype.ext
  apply Lp.ext
  refine (integrable_lp (f : Lp E 2 circleMeasure)).ae_eq_of_forall_fourierCoeff_eq
    (integrable_lp (g : Lp E 2 circleMeasure)) fun n ↦ ?_
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact h k
  · rw [f.property n (by omega), g.property n (by omega)]

/-- A Hardy function vanishes iff its disk extension vanishes identically on the open unit disk. -/
theorem eqOn_diskEval_zero_iff (f : HardySpace E) :
    (∀ w ∈ Metric.ball (0 : ℂ) 1, diskEval f w = 0) ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun h w _ ↦ by rw [h, diskEval_zero]⟩
  have h0 : HasFPowerSeriesOnBall (diskEval f) (0 : FormalMultilinearSeries ℂ ℂ E) 0 1 :=
    { r_le := by simp
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        have hy' : y ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [← ENNReal.coe_one, Metric.eball_coe] using hy
        simp [zero_add, hf y hy'] }
  have hp := (hasFPowerSeriesOnBall_diskEval f).hasFPowerSeriesAt.eq_formalMultilinearSeries
    h0.hasFPowerSeriesAt
  refine eq_of_forall_fourierCoeff_eq fun n ↦ ?_
  have h1 := DFunLike.congr_fun (congrFun hp n) (fun _ : Fin n ↦ (1 : ℂ))
  rw [Submodule.coe_zero, fourierCoeff_coe_zero]
  simpa [ContinuousMultilinearMap.mkPiRing_apply] using h1

/-- `hardyShift` multiplies the disk evaluation by the coordinate `w`. -/
theorem diskEval_hardyShift (f : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (hardyShift f) w = w • diskEval f w := by
  have h1 : HasSum (fun n : ℕ ↦ w ^ (n +
      1) • AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ))
      (w • diskEval f w) := by
    convert (hasSum_diskEval f hw).const_smul w using 1
    funext n; rw [pow_succ', smul_smul]
  have h2 : HasSum
      (fun n : ℕ ↦ w ^ n • AddCircle.fourierCoeff (hardyShift f : Lp E 2 circleMeasure) (n : ℤ))
      (w • diskEval f w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, fourierCoeff_hardyShift, Nat.cast_zero, zero_sub,
      f.property (-1) (by omega), smul_zero, sub_zero]
    convert h1 using 1
    funext n; simp [Nat.cast_add]
  exact (hasSum_diskEval (hardyShift f) hw).unique h2

private def szegoKernelCont (w : Metric.ball (0 : ℂ) 1) (x : E) : C(UnitAddCircle, E) where
  toFun t := (1 - conj (w : ℂ) * AddCircle.fourier 1 t)⁻¹ • x
  continuous_toFun := by
    have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
    have hne : ∀ t : UnitAddCircle, 1 - conj (w : ℂ) * AddCircle.fourier 1 t ≠ 0 := fun t h ↦ by
      have h1 : ‖conj (w : ℂ) * AddCircle.fourier 1 t‖ = 1 := by
          rw [(sub_eq_zero.mp h).symm, norm_one]
      rw [norm_mul, Complex.norm_conj, AddCircle.fourier_apply, Circle.norm_coe, mul_one] at h1
      linarith
    exact ((continuous_const.sub (continuous_const.mul
        (AddCircle.fourier 1).continuous)).inv₀ hne).smul
      continuous_const

private theorem fourierCoeff_szegoKernelCont (w : Metric.ball (0 : ℂ) 1) (x : E) (k : ℤ) :
    AddCircle.fourierCoeff (szegoKernelCont w x : UnitAddCircle → E) k =
      if 0 ≤ k then (conj (w : ℂ)) ^ k.toNat • x else 0 := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  let c : ℤ → E := fun m ↦ if 0 ≤ m then (conj (w : ℂ)) ^ m.toNat • x else 0
  have hcsum : Summable fun m : ℤ ↦ ‖c m‖ := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (w : ℂ)) hw).mul_right ‖x‖)
      simp [c, norm_smul, norm_pow]
    · refine (summable_nat_add_iff 1).mp ?_
      have h0 : (fun n : ℕ ↦ ‖c (-((n + 1 : ℕ) : ℤ))‖) = 0 := funext fun n ↦ by
        dsimp only [c]
        rw [ite_eq_right (by omega), norm_zero, Pi.zero_apply]
      rw [h0]; exact summable_zero
  have hfun : (szegoKernelCont w x : UnitAddCircle →
      E) = fun t ↦ ∑' m : ℤ, AddCircle.fourier m t • c m := by
    funext t
    have hq : ‖conj (w : ℂ) * AddCircle.fourier 1 t‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, AddCircle.fourier_apply, Circle.norm_coe, mul_one]; exact hw
    have hnat : HasSum (fun n : ℕ ↦ AddCircle.fourier (n : ℤ) t • c (n : ℤ))
        ((1 - conj (w : ℂ) * AddCircle.fourier 1 t)⁻¹ • x) := by
      convert (hasSum_geometric_of_norm_lt_one hq).smul_const x using 1
      funext n
      simp only [c, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, smul_smul, mul_pow,
        AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow,
        one_zsmul, mul_comm]
    exact ((hasSum_int_iff_nat fun n hn ↦ by
      simp [c, show ¬(0 : ℤ) ≤ n by omega]).mpr hnat).tsum_eq.symm
  rw [hfun]
  exact congrFun (AddCircle.fourierCoeff_tsum_fourier_smul hcsum) k

/-- The vector Szegő kernel in $L^\infty(\mathbb{T}; E)$, represented by
$t \mapsto (1 - \overline{w} e^{2\pi i t})^{-1} x$. -/
def szegoKernelInfty (w : Metric.ball (0 : ℂ) 1) (x : E) : Lp E ∞ circleMeasure :=
  ContinuousMap.toLp ∞ circleMeasure ℂ (szegoKernelCont w x)

/-- `szegoKernelInfty w x` lies in `hardyInfty E`. -/
theorem szegoKernelInfty_mem_hardyInfty (w : Metric.ball (0 : ℂ) 1) (x : E) :
    szegoKernelInfty w x ∈ hardyInfty E := fun k hk ↦ by
  rw [szegoKernelInfty,
    congrFun (AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp circleMeasure _)) k,
    fourierCoeff_szegoKernelCont, ite_eq_right (by omega)]

/-- The vector Szegő reproducing kernel $x \mapsto k_w x \in H^2(\mathbb{T}; E)$ as a bounded
linear operator $E \to H^2(\mathbb{T}; E)$. -/
def szegoKernel (w : Metric.ball (0 : ℂ) 1) : E →L[ℂ] HardySpace E :=
  let hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨linftyToL2 (szegoKernelInfty w x),
          (linftyToL2_mem_hardySubmodule_iff _).mpr (szegoKernelInfty_mem_hardyInfty w x)⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        have hcont : szegoKernelCont w (x + y) = szegoKernelCont w x + szegoKernelCont w y :=
          ContinuousMap.ext fun t ↦ smul_add _ x y
        change linftyToL2 (ContinuousMap.toLp ∞ circleMeasure ℂ (szegoKernelCont w (x + y))) =
          linftyToL2 (szegoKernelInfty w x) + linftyToL2 (szegoKernelInfty w y)
        rw [hcont, map_add, map_add]; rfl
      map_smul' := fun c x ↦ Subtype.ext <| by
        have hcont : szegoKernelCont w (c • x) = c • szegoKernelCont w x :=
          ContinuousMap.ext fun t ↦ smul_comm _ c x
        change linftyToL2 (ContinuousMap.toLp ∞ circleMeasure ℂ (szegoKernelCont w (c • x))) =
          c • linftyToL2 (szegoKernelInfty w x)
        rw [hcont, map_smul, map_smul]; rfl }
    (1 - ‖(w : ℂ)‖)⁻¹ fun x ↦ by
      have hpos : 0 < 1 - ‖(w : ℂ)‖ := sub_pos.mpr hw
      change ‖linftyToL2 (szegoKernelInfty w x)‖ ≤ (1 - ‖(w : ℂ)‖)⁻¹ * ‖x‖
      refine (norm_linftyToL2_le _).trans (Lp.norm_le_of_ae_bound_top (by positivity) ?_)
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) circleMeasure
        (szegoKernelCont w x)] with t ht
      change ‖(ContinuousMap.toLp ∞ circleMeasure ℂ (szegoKernelCont w x)) t‖ ≤ _
      rw [ht]
      change ‖(1 - conj (w : ℂ) * AddCircle.fourier 1 t)⁻¹ • x‖ ≤ (1 - ‖(w : ℂ)‖)⁻¹ * ‖x‖
      rw [norm_smul, norm_inv]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ hpos ?_) (norm_nonneg x)
      have hsub := norm_sub_norm_le (1 : ℂ) (conj (w : ℂ) * AddCircle.fourier 1 t)
      rw [norm_one, norm_mul, Complex.norm_conj, AddCircle.fourier_apply, Circle.norm_coe,
        mul_one] at hsub
      exact hsub

/-- Definitional `L²` coercion of `szegoKernel w x`. -/
theorem szegoKernel_def (w : Metric.ball (0 : ℂ) 1) (x : E) :
    (szegoKernel w x : Lp E 2 circleMeasure) = linftyToL2 (szegoKernelInfty w x) :=
  (rfl)

/-- Almost-everywhere boundary formula for `szegoKernel w x`. -/
theorem coeFn_szegoKernel (w : Metric.ball (0 : ℂ) 1) (x : E) :
    (szegoKernel w x : Lp E 2 circleMeasure) =ᵐ[circleMeasure]
      fun t ↦ (1 - conj (w : ℂ) * AddCircle.fourier 1 t)⁻¹ • x :=
  (coeFn_linftyToL2 (szegoKernelInfty w x)).trans
    (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) circleMeasure (szegoKernelCont w x))

/-- Every vector Szegő kernel belongs to `H∞(E)` under the embedding `linftyToL2`. -/
theorem szegoKernel_mem_hardyInfty (w : Metric.ball (0 : ℂ) 1) (x : E) :
    ∃ g ∈ hardyInfty E, linftyToL2 g = (szegoKernel w x : Lp E 2 circleMeasure) :=
  ⟨szegoKernelInfty w x, szegoKernelInfty_mem_hardyInfty w x, rfl⟩

/-- The `n`-th nonnegative Fourier coefficient of `szegoKernel w x` is `conj w ^ n • x`. -/
@[simp]
theorem fourierCoeff_szegoKernel (w : Metric.ball (0 : ℂ) 1) (x : E) (n : ℕ) :
    AddCircle.fourierCoeff (szegoKernel w x : Lp E 2 circleMeasure) (n : ℤ) =
      (conj (w : ℂ)) ^ n • x := by
  rw [szegoKernel_def, fourierCoeff_linftyToL2, szegoKernelInfty,
    congrFun (AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp circleMeasure _)) (n : ℤ),
    fourierCoeff_szegoKernelCont]
  simp

/-- The Szegő kernel at the origin is the constant `L²` function `t ↦ x`. -/
theorem szegoKernel_zero_eq_const (x : E) :
    (szegoKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ x : Lp E 2 circleMeasure) =
      Lp.const 2 circleMeasure x := by
  apply Lp.ext
  filter_upwards [coeFn_szegoKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ x,
    Lp.coeFn_const 2 circleMeasure x] with t h1 h2
  rw [h1, h2]; simp

/-- Disk evaluation of `szegoKernel w x` at `z ∈ 𝔻` is `(1 - conj w * z)⁻¹ • x`. -/
theorem diskEval_szegoKernel (w : Metric.ball (0 : ℂ) 1) (x : E) {z : ℂ} (hz : ‖z‖ < 1) :
    diskEval (szegoKernel w x) z = (1 - conj (w : ℂ) * z)⁻¹ • x := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hprod : ‖conj (w : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (w : ℂ), norm_nonneg z]
  refine (hasSum_diskEval (szegoKernel w x) hz).unique ?_
  convert (hasSum_geometric_of_norm_lt_one hprod).smul_const x using 1
  funext n; simp [fourierCoeff_szegoKernel, smul_smul, mul_pow, mul_comm]

end BanachSpace

/-! ### Hilbert-space Parseval theory, Riesz projection, reproducing kernels, and shifts -/

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Inner product of a Fourier mode against any `L²` function extracts the Fourier coefficient. -/
theorem inner_fourierMode (n : ℤ) (x : E) (f : Lp E 2 circleMeasure) :
    ⟪fourierMode n x, f⟫_ℂ = ⟪x, AddCircle.fourierCoeff (f : UnitAddCircle → E) n⟫_ℂ := by
  rw [L2.inner_def, AddCircle.fourierCoeff, ← innerSL_apply_apply ℂ x,
    ← (innerSL ℂ x).integral_comp_comm ((integrable_lp f).fourier_smul (-n))]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierMode n x] with t ht
  rw [ht, inner_smul_left, innerSL_apply_apply, inner_smul_right, AddCircle.fourier_neg]

/-- Right-hand variant of `inner_fourierMode`. -/
theorem inner_fourierMode_right (f : Lp E 2 circleMeasure) (n : ℤ) (x : E) :
    ⟪f, fourierMode n x⟫_ℂ = ⟪AddCircle.fourierCoeff (f : UnitAddCircle → E) n, x⟫_ℂ := by
  rw [← inner_conj_symm, inner_fourierMode, inner_conj_symm]

/-- Distinct Fourier modes are orthogonal, and matching modes preserve inner products. -/
theorem inner_fourierMode_fourierMode (m n : ℤ) (x y : E) :
    ⟪fourierMode m x, fourierMode n y⟫_ℂ = if m = n then ⟪x, y⟫_ℂ else 0 := by
  rw [inner_fourierMode, fourierCoeff_fourierMode]
  split_ifs <;> simp

private def fourierModeIsometry (n : ℤ) : E →ₗᵢ[ℂ] Lp E 2 circleMeasure where
  toFun := fourierMode n
  map_add' x y := by simp [fourierMode]
  map_smul' c x := by simp [fourierMode]
  norm_map' := norm_fourierMode n

private theorem isHilbertSum_fourierMode :
    IsHilbertSum ℂ (fun _ : ℤ ↦ E) (fourierModeIsometry (E := E)) := by
  refine IsHilbertSum.mk (fun m n hmn x y ↦ ?_) ?_
  · change ⟪fourierMode m x, fourierMode n y⟫_ℂ = 0
    rw [inner_fourierMode_fourierMode, ite_eq_right hmn]
  · rw [top_le_iff]
    refine Submodule.orthogonal_eq_bot_iff.mp (eq_bot_iff.mpr fun f hf ↦ Lp.ext ?_)
    refine ((integrable_lp f).ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ ?_).trans
      (Lp.coeFn_zero E 2 circleMeasure).symm
    have hmem : fourierMode n (AddCircle.fourierCoeff (f : UnitAddCircle → E) n) ∈
        (⨆ i : ℤ, LinearMap.range
          (fourierModeIsometry (E := E) i).toLinearMap).topologicalClosure :=
      Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem n ⟨AddCircle.fourierCoeff (f : UnitAddCircle → E) n, rfl⟩)
    have horth := (Submodule.mem_orthogonal _ _).mp hf _ hmem
    rwa [inner_fourierMode, inner_self_eq_zero] at horth

private theorem fourierHilbertSumEquiv_apply (f : Lp E 2 circleMeasure) (n : ℤ) :
    (isHilbertSum_fourierMode (E := E)).linearIsometryEquiv f n =
      AddCircle.fourierCoeff (f : UnitAddCircle → E) n := by
  apply ext_inner_left ℂ
  intro x
  rw [← lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℤ ↦ E) n x,
    ← (isHilbertSum_fourierMode (E := E)).linearIsometryEquiv.symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply,
    IsHilbertSum.linearIsometryEquiv_symm_apply_single]
  exact inner_fourierMode n x f

/-- **Fourier expansion in $L^2(\mathbb{T}; E)$.** Every $f \in L^2(\mathbb{T}; E)$ is the
unconditional $L^2$ sum of its vector-valued Fourier modes. -/
theorem hasSum_fourierMode_fourierCoeff (f : Lp E 2 circleMeasure) :
    HasSum (fun n : ℤ ↦ fourierMode n (AddCircle.fourierCoeff (f : UnitAddCircle → E) n)) f := by
  have h := (isHilbertSum_fourierMode (E := E)).hasSum_linearIsometryEquiv_symm
    ((isHilbertSum_fourierMode (E := E)).linearIsometryEquiv f)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  convert h using 1
  funext n
  exact congrArg (fourierMode n) (fourierHilbertSumEquiv_apply f n).symm

/-- The series of inner products of Fourier coefficients sums unconditionally to `⟪f, g⟫_ℂ`. -/
theorem hasSum_inner_fourierCoeff (f g : Lp E 2 circleMeasure) :
    HasSum (fun n : ℤ ↦ ⟪AddCircle.fourierCoeff (f : UnitAddCircle → E) n,
      AddCircle.fourierCoeff (g : UnitAddCircle → E) n⟫_ℂ) ⟪f, g⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ)
    ((isHilbertSum_fourierMode (E := E)).linearIsometryEquiv f)
    ((isHilbertSum_fourierMode (E := E)).linearIsometryEquiv g)
  rw [LinearIsometryEquiv.inner_map_map] at h
  simpa only [fourierHilbertSumEquiv_apply] using h

/-- **Parseval's inner product identity** on $L^2(\mathbb{T}; E)$. -/
theorem parseval_inner (f g : Lp E 2 circleMeasure) :
    ⟪f, g⟫_ℂ = ∑' n : ℤ, ⟪AddCircle.fourierCoeff (f : UnitAddCircle → E) n,
      AddCircle.fourierCoeff (g : UnitAddCircle → E) n⟫_ℂ :=
  (hasSum_inner_fourierCoeff f g).tsum_eq.symm

/-- The sum of squared norms of Fourier coefficients equals the squared $L^2$ norm. -/
theorem tsum_norm_sq_fourierCoeff_eq (f : Lp E 2 circleMeasure) :
    ∑' n : ℤ, ‖AddCircle.fourierCoeff (f : UnitAddCircle → E) n‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    ((isHilbertSum_fourierMode (E := E)).linearIsometryEquiv f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    fourierHilbertSumEquiv_apply] at h
  exact h.symm

/-- **Parseval's norm identity** on $L^2(\mathbb{T}; E)$. -/
theorem parseval_norm_sq (f : Lp E 2 circleMeasure) :
    ‖f‖ ^ 2 = ∑' n : ℤ, ‖AddCircle.fourierCoeff (f : UnitAddCircle → E) n‖ ^ 2 :=
  (tsum_norm_sq_fourierCoeff_eq f).symm

/-- Hardy-space Parseval inner-product sum indexed by `ℕ`. -/
theorem hasSum_inner_fourierCoeff_hardy (f g : HardySpace E) :
    HasSum (fun n : ℕ ↦ ⟪AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ),
      AddCircle.fourierCoeff (g : Lp E 2 circleMeasure) (n : ℤ)⟫_ℂ) ⟪f, g⟫_ℂ :=
  let fL : Lp E 2 circleMeasure := f
  let gL : Lp E 2 circleMeasure := g
  (hasSum_int_iff_nat fun n hn ↦ by
    change ⟪AddCircle.fourierCoeff (fL : UnitAddCircle → E) n,
      AddCircle.fourierCoeff (gL : UnitAddCircle → E) n⟫_ℂ = 0
    rw [f.property n hn, inner_zero_left]).mp (hasSum_inner_fourierCoeff fL gL)

/-- Hardy-space Parseval inner-product identity indexed by `ℕ`. -/
theorem parseval_inner_hardy (f g : HardySpace E) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ, ⟪AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ),
      AddCircle.fourierCoeff (g : Lp E 2 circleMeasure) (n : ℤ)⟫_ℂ :=
  (hasSum_inner_fourierCoeff_hardy f g).tsum_eq.symm

private theorem hasSum_norm_sq_hardy (f : HardySpace E) :
    HasSum (fun n : ℕ ↦ ‖AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ)‖ ^ 2)
        (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num)
    ((isHilbertSum_fourierMode (E := E)).linearIsometryEquiv (f : Lp E 2 circleMeasure))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    fourierHilbertSumEquiv_apply] at h
  exact (hasSum_int_iff_nat fun n hn ↦ by rw [f.property n hn, norm_zero, zero_pow
      two_ne_zero]).mp h

/-- Hardy-space Parseval norm identity indexed by `ℕ`. -/
theorem parseval_norm_sq_hardy (f : HardySpace E) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (n : ℤ)‖ ^ 2 :=
  (hasSum_norm_sq_hardy f).tsum_eq.symm

/-- The orthogonal Riesz projection $P_+ \colon L^2(\mathbb{T}; E) \to H^2(\mathbb{T}; E)$. -/
def hardyProj : Lp E 2 circleMeasure →L[ℂ] HardySpace E :=
  (hardySubmodule E).orthogonalProjectionOnto

/-- Definitional characterization of `hardyProj`. -/
theorem hardyProj_def :
    hardyProj (E := E) = (hardySubmodule E).orthogonalProjectionOnto :=
  (rfl)

/-- The ambient orthogonal Riesz projection $L^2(\mathbb{T}; E) \to L^2(\mathbb{T}; E)$ onto
`hardySubmodule E`. -/
def hardyAmbientProj : Lp E 2 circleMeasure →L[ℂ] Lp E 2 circleMeasure :=
  (hardySubmodule E).starProjection

/-- Definitional characterization of `hardyAmbientProj`. -/
theorem hardyAmbientProj_def :
    hardyAmbientProj (E := E) = (hardySubmodule E).starProjection :=
  (rfl)

/-- Coercing `hardyProj f` to `L²` gives `hardyAmbientProj f`. -/
@[simp]
theorem coe_hardyProj_apply (f : Lp E 2 circleMeasure) :
    (hardyProj f : Lp E 2 circleMeasure) = hardyAmbientProj f :=
  (rfl)

/-- `hardyProj` fixes elements of `HardySpace E`. -/
@[simp]
theorem hardyProj_coe (f : HardySpace E) : hardyProj (f : Lp E 2 circleMeasure) = f :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self f

/-- `hardyAmbientProj` fixes elements of `HardySpace E`. -/
@[simp]
theorem hardyAmbientProj_coe (f : HardySpace E) :
    hardyAmbientProj (f : Lp E 2 circleMeasure) = f :=
  Submodule.starProjection_eq_self_iff.mpr f.property

/-- The orthogonal complement of `hardySubmodule E` consists of functions whose nonnegative
Fourier coefficients vanish. -/
theorem mem_hardySubmodule_orthogonal_iff (f : Lp E 2 circleMeasure) :
    f ∈ (hardySubmodule E)ᗮ ↔
        ∀ n : ℕ, AddCircle.fourierCoeff (f : UnitAddCircle → E) (n : ℤ) = 0 := by
  constructor
  · intro hf n
    have h0 := (Submodule.mem_orthogonal _ _).mp hf
      (fourierMode (n : ℤ) (AddCircle.fourierCoeff (f : UnitAddCircle → E) (n : ℤ)))
      (fourierMode_mem_hardySubmodule n _)
    rwa [inner_fourierMode, inner_self_eq_zero] at h0
  · intro hf
    rw [Submodule.mem_orthogonal]
    intro g hg
    rw [parseval_inner]
    have hzero : (fun n : ℤ ↦ ⟪AddCircle.fourierCoeff (g : UnitAddCircle → E) n,
        AddCircle.fourierCoeff (f : UnitAddCircle → E) n⟫_ℂ) = 0 := funext fun n ↦ by
      by_cases hn : 0 ≤ n
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; rw [hf k, inner_zero_right]; rfl
      · rw [hg n (by omega), inner_zero_left]; rfl
    rw [hzero]
    exact tsum_zero

/-- `hardyAmbientProj` retains nonnegative Fourier coefficients and kills negative ones. -/
@[simp]
theorem fourierCoeff_hardyAmbientProj (f : Lp E 2 circleMeasure) (n : ℤ) :
    AddCircle.fourierCoeff (hardyAmbientProj f : UnitAddCircle → E) n =
      if 0 ≤ n then AddCircle.fourierCoeff (f : UnitAddCircle → E) n else 0 := by
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hsub := (mem_hardySubmodule_orthogonal_iff _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := hardySubmodule E) f) k
    have hsub' := (fourierCoeffCLM (E := E) (p := 2) (k : ℤ)).map_sub f (hardyAmbientProj f)
    exact (sub_eq_zero.mp (hsub'.symm.trans hsub)).symm
  · exact (hardyProj f).property n (by omega)

/-- `hardyProj` retains nonnegative Fourier coefficients and kills negative ones. -/
theorem fourierCoeff_hardyProj (f : Lp E 2 circleMeasure) (n : ℤ) :
    AddCircle.fourierCoeff (hardyProj f : Lp E 2 circleMeasure) n =
      if 0 ≤ n then AddCircle.fourierCoeff (f : UnitAddCircle → E) n else 0 :=
  fourierCoeff_hardyAmbientProj f n

/-- Orthogonal decomposition of `L²(E)` into `hardySubmodule E` and its orthogonal complement. -/
theorem coe_hardyAmbientProj_add_orthogonal (f : Lp E 2 circleMeasure) :
    hardyAmbientProj f + (hardySubmodule E)ᗮ.starProjection f = f := by
  rw [Submodule.starProjection_orthogonal_val, hardyAmbientProj_def, add_sub_cancel]

/-- **Reproducing property.** Pairing with `szegoKernel w x` reproduces disk evaluation at `w`. -/
theorem inner_szegoKernel (w : Metric.ball (0 : ℂ) 1) (x : E) (f : HardySpace E) :
    ⟪szegoKernel w x, f⟫_ℂ = ⟪x, diskEval f w⟫_ℂ := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have h2 := (innerSL ℂ x).hasSum (hasSum_diskEval f hw)
  rw [innerSL_apply_apply] at h2
  refine (hasSum_inner_fourierCoeff_hardy (szegoKernel w x) f).unique ?_
  convert h2 using 1
  funext n
  simp [fourierCoeff_szegoKernel, inner_smul_left]

/-- Conjugate-symmetric form of the reproducing property. -/
theorem inner_left_szegoKernel (f : HardySpace E) (w : Metric.ball (0 : ℂ) 1) (x : E) :
    ⟪f, szegoKernel w x⟫_ℂ = ⟪diskEval f w, x⟫_ℂ := by
  rw [← inner_conj_symm, inner_szegoKernel, inner_conj_symm]

/-- Squared Hilbert norm of the vector Szegő kernel. -/
theorem norm_szegoKernel_sq (w : Metric.ball (0 : ℂ) 1) (x : E) :
    ‖szegoKernel w x‖ ^ 2 = (1 - ‖(w : ℂ)‖ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_szegoKernel, diskEval_szegoKernel w x hw,
    inner_smul_right, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_inv, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Sharp Hilbert norm of the vector Szegő kernel. -/
theorem norm_szegoKernel (w : Metric.ball (0 : ℂ) 1) (x : E) :
    ‖szegoKernel w x‖ = ‖x‖ / √(1 - ‖(w : ℂ)‖ ^ 2) := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hpos : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  have hroot := congrArg Real.sqrt (norm_szegoKernel_sq w x)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hpos.le), Real.sqrt_inv,
    Real.sqrt_sq (norm_nonneg x)] at hroot
  rw [hroot, div_eq_mul_inv, mul_comm]

/-- **Sharp Cauchy–Schwarz disk evaluation bound** on $H^2(\mathbb{T}; E)$:
$\|f(w)\| \le \|f\| / \sqrt{1 - |w|^2}$ for every $w \in \mathbb{D}$. -/
theorem norm_diskEval_le (f : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖diskEval f w‖ ≤ ‖f‖ / √(1 - ‖w‖ ^ 2) := by
  set wb : Metric.ball (0 : ℂ) 1 := ⟨w, by simpa only [Metric.mem_ball, dist_zero_right] using hw⟩
  by_cases h0 : diskEval f w = 0
  · rw [h0, norm_zero]; exact div_nonneg (norm_nonneg f) (Real.sqrt_nonneg _)
  · have hpos : 0 < ‖diskEval f w‖ := norm_pos_iff.mpr h0
    have hcs : ‖diskEval f w‖ * ‖diskEval f w‖ ≤
        ‖diskEval f w‖ * (‖f‖ / √(1 - ‖w‖ ^ 2)) := by
      calc ‖diskEval f w‖ * ‖diskEval f w‖
          = RCLike.re ⟪diskEval f w, diskEval f w⟫_ℂ := by
            rw [← sq, norm_sq_eq_re_inner (𝕜 := ℂ)]
        _ ≤ ‖⟪diskEval f w, diskEval f w⟫_ℂ‖ := RCLike.re_le_norm _
        _ = ‖⟪szegoKernel wb (diskEval f w), f⟫_ℂ‖ := by rw [inner_szegoKernel]
        _ ≤ ‖szegoKernel wb (diskEval f w)‖ * ‖f‖ := norm_inner_le_norm _ _
        _ = ‖diskEval f w‖ * (‖f‖ / √(1 - ‖w‖ ^ 2)) := by rw [norm_szegoKernel]; ring
    exact le_of_mul_le_mul_left hcs hpos

/-- The backward shift $S^* \colon H^2(\mathbb{T}; E) \to H^2(\mathbb{T}; E)$, defined as the
Hilbert-space adjoint of `hardyShift`. -/
def hardyBackwardShift : HardySpace E →L[ℂ] HardySpace E :=
  ContinuousLinearMap.adjoint (hardyShift (E := E))

/-- Definitional equality `hardyBackwardShift = hardyShift†`. -/
theorem hardyBackwardShift_def :
    hardyBackwardShift (E := E) = ContinuousLinearMap.adjoint (hardyShift (E := E)) :=
  (rfl)

private theorem hardyShift_eq_compress :
    hardyShift (E := E) =
      hardyProj ∘L Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ 1) ∘L
        (hardySubmodule E).subtypeL := by
  ext f : 1
  apply Subtype.ext
  rw [coe_hardyShift_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    coe_hardyProj_apply, Submodule.subtypeL_apply]
  exact (Submodule.starProjection_eq_self_iff.mpr (hardyShift f).property).symm

private theorem hardyBackwardShift_eq_compress :
    hardyBackwardShift (E := E) =
      hardyProj ∘L Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ (-1)) ∘L
        (hardySubmodule E).subtypeL := by
  rw [hardyBackwardShift_def, hardyShift_eq_compress, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Lp.adjoint_multiplicationOperator, TauCeti.star_fourierLp, hardyProj_def,
    Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_assoc]

/-- The backward shift shifts nonnegative Fourier coefficients down by `1`. -/
@[simp]
theorem fourierCoeff_hardyBackwardShift (f : HardySpace E) (n : ℕ) :
    AddCircle.fourierCoeff (hardyBackwardShift f : Lp E 2 circleMeasure) (n : ℤ) =
      AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) ((n : ℤ) + 1) := by
  rw [hardyBackwardShift_eq_compress, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, fourierCoeff_hardyProj,
    ite_eq_left (Nat.cast_nonneg n), fourierCoeff_fourierLp_smul, sub_neg_eq_add]

/-- Iterated backward shift shifts nonnegative Fourier coefficients down by `k`. -/
theorem fourierCoeff_hardyBackwardShift_pow (f : HardySpace E) (k n : ℕ) :
    AddCircle.fourierCoeff ((hardyBackwardShift ^ k) f : Lp E 2 circleMeasure) (n : ℤ) =
      AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) ((n + k : ℕ) : ℤ) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, fourierCoeff_hardyBackwardShift]
    congr 1

/-- Left-inverse identity $S^* S = I_{H^2(E)}$. -/
@[simp]
theorem hardyBackwardShift_comp_hardyShift :
    hardyBackwardShift (E := E) ∘L hardyShift = ContinuousLinearMap.id ℂ (HardySpace E) := by
  ext f : 1
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.comp_apply, hardyBackwardShift_def,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply]
  exact (LinearMap.norm_map_iff_inner_map_map (hardyShift (E := E)).toLinearMap).1
    norm_hardyShift_apply f g

/-- **Defect formula** $(I - S S^*) f = k_0(f(0))$. -/
theorem one_sub_hardyShift_comp_adjoint (f : HardySpace E) :
    (ContinuousLinearMap.id ℂ (HardySpace E) - hardyShift (E := E) ∘L hardyBackwardShift) f =
      szegoKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ (diskEval f 0) := by
  refine eq_of_forall_fourierCoeff_eq fun n ↦ ?_
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_sub, fourierCoeff_coe_sub,
    fourierCoeff_hardyShift, fourierCoeff_szegoKernel, diskEval_zero_arg]
  cases n with
  | zero => simp [(hardyBackwardShift f).property (-1) (by omega)]
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [hk, fourierCoeff_hardyBackwardShift]; simp [Nat.cast_add]

/-- Almost-everywhere circle action of the backward shift:
$(S^* f)(t) = e^{-2\pi i t}(f(t) - f(0))$. -/
theorem coe_hardyBackwardShift_apply (f : HardySpace E) :
    (hardyBackwardShift f : Lp E 2 circleMeasure) =ᵐ[circleMeasure]
      fun t ↦ AddCircle.fourier (-1) t • ((f : Lp E 2 circleMeasure) t - diskEval f 0) := by
  have hdef := congrArg (fun g : HardySpace E ↦ (g : Lp E 2 circleMeasure))
    (one_sub_hardyShift_comp_adjoint f)
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_sub, coe_hardyShift_apply, szegoKernel_zero_eq_const] at hdef
  have hshift : Lp.multiplicationOperator (AddCircle.fourierLp (T := 1) ∞ 1)
      (hardyBackwardShift f : Lp E 2 circleMeasure) =
      (f : Lp E 2 circleMeasure) - Lp.const 2 circleMeasure (diskEval f 0) :=
    eq_sub_of_add_eq (by rw [add_comm]; exact (eq_add_of_sub_eq hdef).symm)
  filter_upwards [Lp.multiplicationOperator_ae (AddCircle.fourierLp (T := 1) ∞ 1)
      (hardyBackwardShift f : Lp E 2 circleMeasure),
    AddCircle.coeFn_fourierLp (T := 1) ∞ 1,
    Lp.coeFn_sub (f : Lp E 2 circleMeasure) (Lp.const 2 circleMeasure (diskEval f 0)),
    Lp.coeFn_const 2 circleMeasure (diskEval f 0)] with t hm h1 hsub hconst
  have ht : AddCircle.fourier 1 t • (hardyBackwardShift f : Lp E 2 circleMeasure) t =
      (f : Lp E 2 circleMeasure) t - diskEval f 0 := by
    have := congrArg (fun g : Lp E 2 circleMeasure ↦ g t) hshift
    rw [hm, h1, hsub, Pi.sub_apply, hconst, Function.const_apply] at this
    exact this
  rw [← ht, smul_smul, TauCeti.fourier_neg_mul_fourier, one_smul]

/-- Polynomial form of the backward shift on disk evaluations:
$w (S^* f)(w) = f(w) - f(0)$ for all $w \in \mathbb{D}$. -/
theorem smul_diskEval_hardyBackwardShift (f : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) :
    w • diskEval (hardyBackwardShift f) w = diskEval f w - diskEval f 0 := by
  have hdef := congrArg (fun g : HardySpace E ↦ diskEval g w)
    (one_sub_hardyShift_comp_adjoint f)
  rw [sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, diskEval_sub _ _ hw, diskEval_hardyShift _ hw,
    diskEval_szegoKernel _ _ hw] at hdef
  simp only [map_zero, zero_mul, sub_zero, inv_one, one_smul] at hdef
  exact eq_sub_of_add_eq (by rw [add_comm]; exact (eq_add_of_sub_eq hdef).symm)

/-- Difference-quotient formula for the backward shift on $\mathbb{D} \setminus \{0\}$:
$(S^* f)(w) = w^{-1}(f(w) - f(0))$. -/
theorem diskEval_hardyBackwardShift (f : HardySpace E) {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    diskEval (hardyBackwardShift f) w = w⁻¹ • (diskEval f w - diskEval f 0) := by
  rw [← smul_diskEval_hardyBackwardShift f hw, inv_smul_smul₀ hw0]

/-- **Strong stability of the backward shift:** $\|(S^*)^n f\| \to 0$ as $n \to \infty$ for every
$f \in H^2(\mathbb{T}; E)$. -/
theorem tendsto_hardyBackwardShift_pow_apply (f : HardySpace E) :
    Tendsto (fun n : ℕ ↦ ‖(hardyBackwardShift ^ n) f‖) atTop (𝓝 0) := by
  have hsum := hasSum_norm_sq_hardy f
  have hsq : Tendsto (fun n : ℕ ↦ ‖(hardyBackwardShift ^ n) f‖ ^ 2) atTop (𝓝 0) := by
    have htail : Tendsto
        (fun n : ℕ ↦ ‖f‖ ^ 2 - ∑ k ∈ Finset.range n,
          ‖AddCircle.fourierCoeff (f : Lp E 2 circleMeasure) (k : ℤ)‖ ^ 2)
        atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub hsum.tendsto_sum_nat
      rw [show ‖f‖ ^ 2 - ‖f‖ ^ 2 = 0 from sub_self _] at hsub
      exact hsub
    refine htail.congr fun n ↦ ?_
    rw [parseval_norm_sq_hardy ((hardyBackwardShift ^ n) f)]
    simp_rw [fourierCoeff_hardyBackwardShift_pow]
    have hsplit := hsum.summable.sum_add_tsum_nat_add n
    rw [hsum.tsum_eq] at hsplit
    linarith [hsplit]
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end HilbertSpace

/-! ### Compatibility with the scalar Hardy space `TauCeti.HardySpace` -/

section ScalarCompatibility

/-- For `E = ℂ`, `VectorHardy.hardySubmodule ℂ` coincides with `TauCeti.hardySubmodule`. -/
theorem hardySubmodule_complex_eq : hardySubmodule ℂ = TauCeti.hardySubmodule :=
  Submodule.ext fun f ↦ (mem_hardySubmodule_iff f).trans (TauCeti.mem_hardySubmodule_iff f).symm

/-- Canonical isometric isomorphism `HardySpace ℂ ≃ₗᵢ[ℂ] TauCeti.HardySpace`. -/
def hardySpaceComplexEquiv : HardySpace ℂ ≃ₗᵢ[ℂ] TauCeti.HardySpace where
  toFun f := ⟨f.val, hardySubmodule_complex_eq ▸ f.property⟩
  invFun f := ⟨f.val, hardySubmodule_complex_eq.symm ▸ f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `hardySpaceComplexEquiv` preserves the underlying `L²` function. -/
@[simp]
theorem coe_hardySpaceComplexEquiv (f : HardySpace ℂ) :
    (hardySpaceComplexEquiv f : Lp ℂ 2 circleMeasure) = f :=
  (rfl)

/-- `hardySpaceComplexEquiv.symm` preserves the underlying `L²` function. -/
@[simp]
theorem coe_hardySpaceComplexEquiv_symm (f : TauCeti.HardySpace) :
    (hardySpaceComplexEquiv.symm f : Lp ℂ 2 circleMeasure) = f :=
  (rfl)

/-- For `E = ℂ`, `diskEval` agrees with `TauCeti.HardySpace.diskFunction`. -/
theorem diskEval_eq_diskFunction (f : HardySpace ℂ) (w : ℂ) :
    diskEval f w = (hardySpaceComplexEquiv f).diskFunction w := by
  rw [diskEval, TauCeti.HardySpace.diskFunction_def]
  exact tsum_congr fun n ↦ by rw [coe_hardySpaceComplexEquiv, smul_eq_mul, mul_comm]

/-- Under `hardySpaceComplexEquiv`, the scalar Szegő kernel `szegoKernel w c` is
`c • TauCeti.HardySpace.reproducingKernel w`. -/
theorem hardySpaceComplexEquiv_szegoKernel (w : Metric.ball (0 : ℂ) 1) (c : ℂ) :
    hardySpaceComplexEquiv (szegoKernel w c) =
      c • TauCeti.HardySpace.reproducingKernel w := by
  apply ext_inner_right ℂ
  intro g
  rw [inner_smul_left, TauCeti.HardySpace.inner_reproducingKernel,
    ← hardySpaceComplexEquiv.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    inner_szegoKernel, diskEval_eq_diskFunction, LinearIsometryEquiv.apply_symm_apply,
    RCLike.inner_apply, mul_comm]

end ScalarCompatibility

end VectorHardy
