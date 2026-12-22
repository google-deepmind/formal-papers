module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
public import PaperLib.Analysis.VonNeumannAlgebra.Weights
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Analysis.Normed.Lp.MapCLM

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Normal Positive Functionals and Predual of a Von Neumann Algebra

This module develops the space `VonNeumannAlgebra.NormalPositiveFunctional M` of ultraweakly
continuous positive linear functionals on a concrete von Neumann algebra
`M : VonNeumannAlgebra H`, together with the full Banach-space characterization and
norm-closedness of the predual
`{f : StrongDual ℂ M | M.IsUltraweakContinuousFunctional f}` and the equivalence between
ultraweak continuity and complete additivity on projections for positive linear functionals.

## Main declarations

* `VonNeumannAlgebra.NormalPositiveFunctional`: bundled ultraweakly continuous positive linear
  functionals on `M`, equipped with `0`, `+`, `ℝ≥0`-scalar multiplication, domination partial
  order `≤`, metric induced from `StrongDual ℂ M`, conjugation `conj`, vector functionals
  `vectorFunctional`, domination closure `ofLe`, and directed-supremum preservation.
* `VonNeumannAlgebra.isUltraweakContinuousFunctional_of_le_normal`: any positive linear
  functional dominated by an ultraweakly continuous positive linear functional is ultraweakly
  continuous.
* `VonNeumannAlgebra.isUltraweakContinuousFunctional_iff_exists_ampliation_inner`:
  characterization of ultraweakly continuous bounded linear functionals on `M` as matrix
  coefficients of the countable ampliation `lp.ampliation ℕ 2`.
* `VonNeumannAlgebra.isClosed_setOf_isUltraweakContinuousFunctional`: the predual of `M` is
  norm-closed in `StrongDual ℂ M`.
* `VonNeumannAlgebra.IsCompletelyAdditiveOnProj`,
  `VonNeumannAlgebra.isUltraweakContinuousFunctional_of_completelyAdditive_proj`,
  `VonNeumannAlgebra.isUltraweakContinuousFunctional_iff_isCompletelyAdditiveOnProj`: complete
  additivity on pairwise orthogonal families of projections is equivalent to ultraweak continuity
  for positive linear functionals on `M`.

## References

* David P. Blecher, Ikhan Choi, *A solution to Haagerup's problem: Normality of weights is
  commutatively determined*, arXiv:2610.35774 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace lp NNReal

namespace VonNeumannAlgebra

universe u

private lemma eq_coe_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2

private lemma norm_eq_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have h := Complex.nonneg_iff.mp hz
  conv_lhs => rw [← eq_coe_re_of_nonneg hz]
  rw [Complex.norm_real, Real.norm_of_nonneg h.1]

section NormalPositiveFunctionalSection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An ultraweakly ($\sigma$-weakly) continuous positive linear functional on a concrete von
Neumann algebra `M : VonNeumannAlgebra H`. -/
structure NormalPositiveFunctional (M : VonNeumannAlgebra H) where
  /-- The underlying positive linear functional on `M`. -/
  toPositiveLinearMap : M →ₚ[ℂ] ℂ
  /-- Ultraweak continuity of the underlying functional. -/
  isUltraweakContinuous' : M.IsUltraweakContinuousFunctional toPositiveLinearMap

namespace NormalPositiveFunctional

variable {M : VonNeumannAlgebra H}

instance : FunLike (NormalPositiveFunctional M) M ℂ where
  coe ω := ω.toPositiveLinearMap
  coe_injective ω₁ ω₂ h := by cases ω₁; cases ω₂; congr; exact DFunLike.coe_injective h

/-- Extensionality for normal positive functionals. -/
@[ext] theorem ext {ω₁ ω₂ : NormalPositiveFunctional M} (h : ∀ x : M, ω₁ x = ω₂ x) :
    ω₁ = ω₂ := DFunLike.ext ω₁ ω₂ h
/-- Unfolding of coercion to the underlying positive linear map. -/
@[simp, grind =] theorem coe_toPositiveLinearMap (ω : NormalPositiveFunctional M) :
    (ω.toPositiveLinearMap : M → ℂ) = ω := rfl
/-- The underlying map `NormalPositiveFunctional.toPositiveLinearMap` is injective. -/
theorem toPositiveLinearMap_injective :
    Function.Injective (toPositiveLinearMap : NormalPositiveFunctional M → M →ₚ[ℂ] ℂ) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x
/-- Every normal positive functional is ultraweakly continuous. -/
theorem isUltraweakContinuous (ω : NormalPositiveFunctional M) :
    M.IsUltraweakContinuousFunctional ω := ω.isUltraweakContinuous'

instance : LinearMapClass (NormalPositiveFunctional M) ℂ M ℂ where
  map_add ω := map_add ω.toPositiveLinearMap
  map_smulₛₗ ω := ω.toPositiveLinearMap.map_smul'

instance : OrderHomClass (NormalPositiveFunctional M) M ℂ where
  map_rel ω _ _ h := ω.toPositiveLinearMap.monotone' h

/-- Evaluation of a normal positive functional at `0`. -/
@[simp] theorem apply_zero (ω : NormalPositiveFunctional M) : ω 0 = 0 :=
  map_zero ω.toPositiveLinearMap
/-- Additivity of evaluation for a normal positive functional. -/
@[simp] theorem apply_add (ω : NormalPositiveFunctional M) (x y : M) : ω (x + y) = ω x + ω y :=
  map_add ω.toPositiveLinearMap x y
/-- Complex-scalar homogeneity of evaluation for a normal positive functional. -/
theorem apply_smul (ω : NormalPositiveFunctional M) (c : ℂ) (x : M) :
    ω (c • x) = c * ω x := map_smul ω.toPositiveLinearMap c x
/-- Positivity of evaluation on nonnegative elements. -/
theorem apply_nonneg (ω : NormalPositiveFunctional M) {x : M} (hx : 0 ≤ x) : 0 ≤ ω x :=
  map_nonneg ω.toPositiveLinearMap hx
/-- Nonnegativity of the real part of evaluation on nonnegative elements. -/
theorem re_apply_nonneg (ω : NormalPositiveFunctional M) {x : M} (hx : 0 ≤ x) : 0 ≤ (ω x).re :=
  (Complex.nonneg_iff.mp (ω.apply_nonneg hx)).1
/-- On positive elements `0 ≤ x`, `ω x` equals its real part coerced to `ℂ`. -/
theorem coe_re_apply_of_nonneg (ω : NormalPositiveFunctional M) {x : M} (hx : 0 ≤ x) :
    ((ω x).re : ℂ) = ω x := eq_coe_re_of_nonneg (ω.apply_nonneg hx)
/-- Compatibility with `star`. -/
theorem apply_star (ω : NormalPositiveFunctional M) (x : M) : ω (star x) = star (ω x) :=
  PositiveLinearMap.map_star_cstar ω.toPositiveLinearMap x

/-- View a normal positive functional as a continuous linear functional `M →L[ℂ] ℂ`. -/
noncomputable def toContinuousLinearMap (ω : NormalPositiveFunctional M) : M →L[ℂ] ℂ :=
  PositiveContinuousLinearMap.ofClass ω.toPositiveLinearMap
/-- Definitional unfolding of `NormalPositiveFunctional.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_def (ω : NormalPositiveFunctional M) :
    ω.toContinuousLinearMap =
      (PositiveContinuousLinearMap.ofClass ω.toPositiveLinearMap : M →L[ℂ] ℂ) := by rfl
/-- Evaluation formula for `NormalPositiveFunctional.toContinuousLinearMap`. -/
@[simp, grind =] theorem toContinuousLinearMap_apply (ω : NormalPositiveFunctional M) (x : M) :
    ω.toContinuousLinearMap x = ω x := by rfl
/-- Injectivity of `NormalPositiveFunctional.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap : NormalPositiveFunctional M → M →L[ℂ] ℂ) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- View a normal positive functional as an element of `StrongDual ℂ M`. -/
noncomputable def toStrongDual (ω : NormalPositiveFunctional M) : StrongDual ℂ M :=
  ω.toContinuousLinearMap
/-- Definitional unfolding of `NormalPositiveFunctional.toStrongDual`. -/
theorem toStrongDual_def (ω : NormalPositiveFunctional M) :
    ω.toStrongDual = ω.toContinuousLinearMap := by rfl
/-- Evaluation formula for `NormalPositiveFunctional.toStrongDual`. -/
@[simp, grind =] theorem toStrongDual_apply (ω : NormalPositiveFunctional M) (x : M) :
    ω.toStrongDual x = ω x := by rfl
/-- Injectivity of `NormalPositiveFunctional.toStrongDual`. -/
theorem toStrongDual_injective :
    Function.Injective (toStrongDual : NormalPositiveFunctional M → StrongDual ℂ M) :=
  toContinuousLinearMap_injective

noncomputable instance instMetricSpace : MetricSpace (NormalPositiveFunctional M) :=
  MetricSpace.induced toStrongDual toStrongDual_injective inferInstance

/-- Definitional unfolding of the distance on `NormalPositiveFunctional M`. -/
theorem dist_def (ω₁ ω₂ : NormalPositiveFunctional M) :
    dist ω₁ ω₂ = dist ω₁.toStrongDual ω₂.toStrongDual := rfl
/-- The metric on `NormalPositiveFunctional M` comes from the operator norm in
`StrongDual ℂ M`. -/
@[simp, grind =] theorem dist_eq_norm_sub (ω₁ ω₂ : NormalPositiveFunctional M) :
    dist ω₁ ω₂ = ‖ω₁.toStrongDual - ω₂.toStrongDual‖ :=
  dist_eq_norm ω₁.toStrongDual ω₂.toStrongDual
/-- `NormalPositiveFunctional.toStrongDual` is an isometry into `StrongDual ℂ M`. -/
theorem isometry_toStrongDual :
    Isometry (toStrongDual : NormalPositiveFunctional M → StrongDual ℂ M) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl
/-- `NormalPositiveFunctional.toStrongDual` is a topological embedding into `StrongDual ℂ M`. -/
theorem isEmbedding_toStrongDual :
    IsEmbedding (toStrongDual : NormalPositiveFunctional M → StrongDual ℂ M) :=
  isometry_toStrongDual.isEmbedding
/-- `NormalPositiveFunctional.toStrongDual` is continuous. -/
theorem continuous_toStrongDual :
    Continuous (toStrongDual : NormalPositiveFunctional M → StrongDual ℂ M) :=
  isometry_toStrongDual.continuous
/-- Pointwise evaluation `ω ↦ ω x` is continuous on `NormalPositiveFunctional M`. -/
theorem continuous_apply (x : M) : Continuous (fun ω : NormalPositiveFunctional M ↦ ω x) :=
  (ContinuousLinearMap.apply ℂ ℂ x).continuous.comp continuous_toStrongDual
/-- Pointwise evaluation of the real part `ω ↦ (ω x).re` is continuous on
`NormalPositiveFunctional M`. -/
theorem continuous_re_apply (x : M) :
    Continuous (fun ω : NormalPositiveFunctional M ↦ (ω x).re) :=
  Complex.continuous_re.comp (continuous_apply x)

noncomputable instance : Zero (NormalPositiveFunctional M) where zero := ⟨0, continuous_const⟩
/-- Evaluation of the zero normal positive functional. -/
@[simp, grind =] theorem zero_apply (x : M) : (0 : NormalPositiveFunctional M) x = 0 := rfl
/-- Underlying positive linear map of `0`. -/
@[simp] theorem zero_toPositiveLinearMap :
    (0 : NormalPositiveFunctional M).toPositiveLinearMap = 0 := rfl
/-- Strong-dual image of `0`. -/
@[simp] theorem zero_toStrongDual : (0 : NormalPositiveFunctional M).toStrongDual = 0 := by
  ext x; rfl

noncomputable instance : Add (NormalPositiveFunctional M) where
  add ω₁ ω₂ := ⟨ω₁.toPositiveLinearMap + ω₂.toPositiveLinearMap,
    ω₁.isUltraweakContinuous'.add ω₂.isUltraweakContinuous'⟩
/-- Evaluation of the sum of two normal positive functionals. -/
@[simp, grind =] theorem add_apply (ω₁ ω₂ : NormalPositiveFunctional M) (x : M) :
    (ω₁ + ω₂) x = ω₁ x + ω₂ x := rfl
/-- Underlying positive linear map of `ω₁ + ω₂`. -/
@[simp] theorem add_toPositiveLinearMap (ω₁ ω₂ : NormalPositiveFunctional M) :
    (ω₁ + ω₂).toPositiveLinearMap = ω₁.toPositiveLinearMap + ω₂.toPositiveLinearMap := rfl
/-- Strong-dual image of `ω₁ + ω₂`. -/
@[simp] theorem add_toStrongDual (ω₁ ω₂ : NormalPositiveFunctional M) :
    (ω₁ + ω₂).toStrongDual = ω₁.toStrongDual + ω₂.toStrongDual := by ext x; rfl

noncomputable instance : SMul ℝ≥0 (NormalPositiveFunctional M) where
  smul r ω :=
    { toPositiveLinearMap := PositiveLinearMap.mk₀
        ((r : ℂ) • ω.toPositiveLinearMap.toLinearMap) fun _ hx ↦
          mul_nonneg (Complex.zero_le_real.mpr r.coe_nonneg) (ω.apply_nonneg hx)
      isUltraweakContinuous' := continuous_const.mul ω.isUltraweakContinuous' }
/-- Evaluation of a nonnegative scalar multiple of a normal positive functional. -/
@[simp, grind =] theorem smul_apply (r : ℝ≥0) (ω : NormalPositiveFunctional M) (x : M) :
    (r • ω) x = (r : ℂ) * ω x := rfl
/-- Strong-dual image of `r • ω`. -/
@[simp] theorem smul_toStrongDual (r : ℝ≥0) (ω : NormalPositiveFunctional M) :
    (r • ω).toStrongDual = (r : ℂ) • ω.toStrongDual := by ext x; rfl

noncomputable instance : SMul ℕ (NormalPositiveFunctional M) where smul n ω := (n : ℝ≥0) • ω
/-- Evaluation of a natural-number multiple of a normal positive functional. -/
@[simp, grind =] theorem nsmul_apply (n : ℕ) (ω : NormalPositiveFunctional M) (x : M) :
    (n • ω) x = (n : ℂ) * ω x := rfl

noncomputable instance : AddCommMonoid (NormalPositiveFunctional M) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul n ω := n • ω
  nsmul_zero _ := ext fun _ ↦ by simp
  nsmul_succ n ω := ext fun _ ↦ by simp only [nsmul_apply, add_apply, Nat.cast_succ]; ring
  add_comm _ _ := ext fun _ ↦ add_comm _ _

noncomputable instance : Module ℝ≥0 (NormalPositiveFunctional M) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance instPartialOrder : PartialOrder (NormalPositiveFunctional M) where
  le ω₁ ω₂ := ω₁.toPositiveLinearMap ≤ ω₂.toPositiveLinearMap
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := toPositiveLinearMap_injective (le_antisymm h₁ h₂)
/-- Definitional unfolding of the partial order on `NormalPositiveFunctional M`. -/
theorem le_def (ω₁ ω₂ : NormalPositiveFunctional M) :
    (ω₁ ≤ ω₂) = (ω₁.toPositiveLinearMap ≤ ω₂.toPositiveLinearMap) := rfl
/-- Characterization of domination `ω₁ ≤ ω₂` via evaluation on nonnegative elements. -/
@[simp, grind =] theorem le_iff {ω₁ ω₂ : NormalPositiveFunctional M} :
    ω₁ ≤ ω₂ ↔ ∀ x : M, 0 ≤ x → ω₁ x ≤ ω₂ x := PositiveLinearMap.le_iff
/-- Domination order matches that on `M →ₚ[ℂ] ℂ`. -/
theorem toPositiveLinearMap_le_iff {ω₁ ω₂ : NormalPositiveFunctional M} :
    ω₁.toPositiveLinearMap ≤ ω₂.toPositiveLinearMap ↔ ω₁ ≤ ω₂ := Iff.rfl

/-- Difference `ω₂ - ω₁` of two normal positive functionals with `ω₁ ≤ ω₂`. -/
noncomputable def subOfLe {ω₁ ω₂ : NormalPositiveFunctional M} (h : ω₁ ≤ ω₂) :
    NormalPositiveFunctional M where
  toPositiveLinearMap := PositiveLinearMap.mk₀
    (ω₂.toPositiveLinearMap.toLinearMap - ω₁.toPositiveLinearMap.toLinearMap)
    fun x hx ↦ sub_nonneg.mpr (le_iff.mp h x hx)
  isUltraweakContinuous' := ω₂.isUltraweakContinuous'.sub ω₁.isUltraweakContinuous'
/-- Evaluation of `NormalPositiveFunctional.subOfLe`. -/
@[simp, grind =] theorem subOfLe_apply {ω₁ ω₂ : NormalPositiveFunctional M} (h : ω₁ ≤ ω₂)
    (x : M) : subOfLe h x = ω₂ x - ω₁ x := by rfl
/-- Addition recovers `ω₂` from `ω₁` and `subOfLe h`. -/
theorem add_subOfLe {ω₁ ω₂ : NormalPositiveFunctional M} (h : ω₁ ≤ ω₂) :
    ω₁ + subOfLe h = ω₂ := by ext x; simp

private lemma star_conj_nonneg {b x : M} (hx : 0 ≤ x) : 0 ≤ star b * x * b := by
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  exact (show star b * (star s * s) * b = star (s * b) * (s * b) by
    rw [star_mul]; simp only [mul_assoc]) ▸ star_mul_self_nonneg _

/-- Conjugation action `x ↦ ω (star b * x * b)` of an element `b : M` on a normal positive
functional `ω`. -/
noncomputable def conj (ω : NormalPositiveFunctional M) (b : M) :
    NormalPositiveFunctional M where
  toPositiveLinearMap := PositiveLinearMap.mk₀
    { toFun := fun x ↦ ω (star b * x * b)
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp }
    fun _ hx ↦ ω.apply_nonneg (star_conj_nonneg hx)
  isUltraweakContinuous' := (ω.isUltraweakContinuous'.comp ((continuous_mul_const
    (Ultraweak.ofElem b)).comp (continuous_const_mul (Ultraweak.ofElem (star b))))).congr
      fun x ↦ by change ω ((Ultraweak.ofElem (star b) * x * Ultraweak.ofElem b).toElem) = _
                 simp only [Ultraweak.toElem_mul]; rfl
/-- Definitional unfolding of `NormalPositiveFunctional.conj`. -/
theorem conj_def (ω : NormalPositiveFunctional M) (b : M) :
    (ω.conj b : M → ℂ) = fun x ↦ ω (star b * x * b) := by ext x; rfl
/-- Evaluation formula for `NormalPositiveFunctional.conj`. -/
@[simp, grind =] theorem conj_apply (ω : NormalPositiveFunctional M) (b x : M) :
    ω.conj b x = ω (star b * x * b) := by rfl
/-- Conjugation preserves `0`. -/
@[simp] theorem conj_zero (b : M) : (0 : NormalPositiveFunctional M).conj b = 0 := by ext; simp
/-- Conjugation by `0` vanishes. -/
@[simp] theorem conj_zero_right (ω : NormalPositiveFunctional M) : ω.conj 0 = 0 := by ext; simp
/-- Conjugation is additive in the functional. -/
@[simp] theorem conj_add (ω₁ ω₂ : NormalPositiveFunctional M) (b : M) :
    (ω₁ + ω₂).conj b = ω₁.conj b + ω₂.conj b := by ext; simp
/-- Conjugation commutes with nonnegative scalar multiplication. -/
@[simp] theorem conj_smul (r : ℝ≥0) (ω : NormalPositiveFunctional M) (b : M) :
    (r • ω).conj b = r • ω.conj b := by ext; simp
/-- Conjugation by `1` is the identity. -/
@[simp] theorem conj_one (ω : NormalPositiveFunctional M) : ω.conj 1 = ω := by ext; simp
/-- Multiplication law for conjugation: `ω.conj (a * b) = (ω.conj b).conj a`. -/
theorem conj_mul (ω : NormalPositiveFunctional M) (a b : M) :
    ω.conj (a * b) = (ω.conj b).conj a := by ext; simp only [conj_apply, star_mul, mul_assoc]
/-- Conjugation is monotone in the functional. -/
theorem conj_mono {ω₁ ω₂ : NormalPositiveFunctional M} (h : ω₁ ≤ ω₂) (b : M) :
    ω₁.conj b ≤ ω₂.conj b := fun _ hx ↦ le_iff.mp h _ (star_conj_nonneg hx)
/-- Distance bound for conjugation: `dist (ω₁.conj b) (ω₂.conj b) ≤ ‖b‖ ^ 2 * dist ω₁ ω₂`. -/
theorem dist_conj_le (b : M) (ω₁ ω₂ : NormalPositiveFunctional M) :
    dist (ω₁.conj b) (ω₂.conj b) ≤ ‖b‖ ^ 2 * dist ω₁ ω₂ := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖(ω₁.toStrongDual - ω₂.toStrongDual) (star b * x * b)‖ ≤
    ‖b‖ ^ 2 * ‖ω₁.toStrongDual - ω₂.toStrongDual‖ * ‖x‖
  exact ((ω₁.toStrongDual - ω₂.toStrongDual).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _)).trans_eq (by rw [norm_star]; ring))
/-- Conjugation by `b` is Lipschitz with constant `‖b‖₊ ^ 2`. -/
theorem conj_lipschitzWith (b : M) :
    LipschitzWith (‖b‖₊ ^ 2) (fun ω : NormalPositiveFunctional M ↦ ω.conj b) :=
  LipschitzWith.of_dist_le_mul fun ω₁ ω₂ ↦ by simpa [NNReal.coe_pow] using dist_conj_le b ω₁ ω₂
/-- Conjugation by `b` is continuous on `NormalPositiveFunctional M`. -/
theorem conj_continuous (b : M) : Continuous (fun ω : NormalPositiveFunctional M ↦ ω.conj b) :=
  (conj_lipschitzWith b).continuous

/-- Vector functional `x ↦ ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ` as a `NormalPositiveFunctional M`. -/
noncomputable def vectorFunctional (M : VonNeumannAlgebra H) (ξ : H) :
    NormalPositiveFunctional M where
  toPositiveLinearMap := PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ
      map_add' := fun _ _ ↦ by simp [inner_add_right]
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
    fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right ξ
  isUltraweakContinuous' := by
    classical
    refine ((ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply (lp.single 2 0 ξ)
      (lp.single 2 0 ξ)).comp Ultraweak.isInducing_toUltraweakCLM.continuous).congr fun x ↦ ?_
    change ⟪lp.single 2 0 ξ, lp.ampliation ℕ 2 (x.toElem : H →L[ℂ] H) (lp.single 2 0 ξ)⟫_ℂ = _
    rw [lp.ampliation_single, lp.inner_single_left, lp.single_apply_self]; rfl
/-- Definitional unfolding of `NormalPositiveFunctional.vectorFunctional`. -/
theorem vectorFunctional_def (M : VonNeumannAlgebra H) (ξ : H) :
    (vectorFunctional M ξ : M → ℂ) = fun x : M ↦ ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by ext x; rfl
/-- Evaluation formula for `NormalPositiveFunctional.vectorFunctional`. -/
@[simp, grind =] theorem vectorFunctional_apply (M : VonNeumannAlgebra H) (ξ : H) (x : M) :
    vectorFunctional M ξ x = ⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ := by rfl
/-- The vector functional at `0` vanishes. -/
@[simp] theorem vectorFunctional_zero (M : VonNeumannAlgebra H) :
    vectorFunctional M 0 = 0 := by ext; simp

/-- Every normal positive functional preserves directed suprema of bounded monotone families of
positive operators in `M`. -/
theorem preservesDirectedSuprema (ω : NormalPositiveFunctional M) :
    M.PreservesDirectedSuprema (fun x ↦ ⨅ (_ : 0 ≤ x), ENNReal.ofReal (ω x).re) := by
  intro S x ⟨s₀, hs₀⟩ hpos hdir hlub
  have hsa : ∀ s ∈ S, IsSelfAdjoint s := fun s hs ↦ Subtype.ext
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr (hpos s hs))).isSelfAdjoint.star_eq
  have htend := ((ENNReal.continuous_ofReal.comp
    (Complex.continuous_re.comp ω.isUltraweakContinuous')).tendsto _).comp
      (tendsto_ultraweak_of_isLUB_directedOn ⟨s₀, hs₀⟩ hsa hdir hlub)
  have : Nonempty ↥S := ⟨⟨s₀, hs₀⟩⟩
  have : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦
    let ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property; ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  have hmono : Monotone (fun s : ↥S ↦ ENNReal.ofReal (ω s.val).re) := fun _ _ hab ↦
    ENNReal.ofReal_le_ofReal (by
      rw [← sub_nonneg, ← Complex.sub_re, ← map_sub]
      exact ω.re_apply_nonneg (sub_nonneg.mpr hab))
  have hinf (s : ↥S) : (⨅ (_ : 0 ≤ s.val), ENNReal.ofReal (ω s.val).re) =
      ENNReal.ofReal (ω s.val).re := iInf_pos (hpos s.val s.property)
  dsimp only; rw [iInf_pos ((hpos s₀ hs₀).trans (hlub.1 hs₀))]; simp_rw [hinf]
  exact (isLUB_of_tendsto_atTop hmono htend).iSup_eq.symm

/-- For any nonempty upward-directed set `S ⊆ M₊` with least upper bound `x`, a normal positive
functional satisfies `(ω x).re = ⨆ s : S, (ω s.1).re`. -/
theorem map_isLUB_of_directedOn (ω : NormalPositiveFunctional M) {S : Set M} {x : M}
    (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 ≤ s) (hdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S x) :
    (ω x).re = ⨆ s : ↥S, (ω s.val).re := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hpres := ω.preservesDirectedSuprema S x ⟨s₀, hs₀⟩ hpos hdir hlub
  have hinf (s : ↥S) : (⨅ (_ : 0 ≤ s.val), ENNReal.ofReal (ω s.val).re) =
      ENNReal.ofReal (ω s.val).re := iInf_pos (hpos s.val s.property)
  dsimp only at hpres; rw [iInf_pos ((hpos s₀ hs₀).trans (hlub.1 hs₀))] at hpres
  simp_rw [hinf] at hpres
  have hle_x (s : ↥S) : (ω s.val).re ≤ (ω x).re := by
    rw [← sub_nonneg, ← Complex.sub_re, ← map_sub]
    exact ω.re_apply_nonneg (sub_nonneg.mpr (hlub.1 s.property))
  have hbdd : BddAbove (Set.range fun s : ↥S ↦ (ω s.val).re) :=
    ⟨(ω x).re, by rintro _ ⟨s, rfl⟩; exact hle_x s⟩
  have : Nonempty ↥S := ⟨⟨s₀, hs₀⟩⟩
  refine le_antisymm ?_ (ciSup_le hle_x)
  exact (ENNReal.ofReal_le_ofReal_iff ((ω.re_apply_nonneg (hpos s₀ hs₀)).trans
    (le_ciSup hbdd ⟨s₀, hs₀⟩))).mp
      (hpres ▸ iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd s))

end NormalPositiveFunctional

end NormalPositiveFunctionalSection

/-! ### Domination Closure of Ultraweak Continuity -/

section Domination

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any positive linear functional `ψ : M →ₚ[ℂ] ℂ` dominated by an ultraweakly continuous
positive linear functional `ω : M →ₚ[ℂ] ℂ` (`ψ ≤ ω`) is ultraweakly continuous. -/
theorem isUltraweakContinuousFunctional_of_le_normal {M : VonNeumannAlgebra H}
    {ψ ω : M →ₚ[ℂ] ℂ} (hψω : ψ ≤ ω) (hω : M.IsUltraweakContinuousFunctional ω) :
    M.IsUltraweakContinuousFunctional ψ := by
  let T := PositiveLinearMap.gnsRadonNikodymOp hψω
  refine (continuous_ultraweak_inner_rep ω hω ω.gnsStarAlgHom ω.gnsVector
    ω.inner_gnsStarAlgHom_gnsVector ω.denseRange_gnsStarAlgHom_gnsVector
    (T.adjoint ω.gnsVector) ω.gnsVector).congr fun x ↦ ?_
  change ⟪T.adjoint ω.gnsVector, ω.gnsStarAlgHom x.toElem ω.gnsVector⟫_ℂ = ψ x.toElem
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hfun := DFunLike.congr_fun (PositiveLinearMap.gnsRadonNikodymFunctional_op hψω) x.toElem
  rwa [PositiveLinearMap.gnsRadonNikodymFunctional_apply] at hfun

namespace NormalPositiveFunctional

variable {M : VonNeumannAlgebra H}

/-- Construct a normal positive functional from a positive linear functional dominated by `ω`. -/
noncomputable def ofLe {ψ : M →ₚ[ℂ] ℂ} {ω : NormalPositiveFunctional M}
    (hψω : ψ ≤ ω.toPositiveLinearMap) : NormalPositiveFunctional M where
  toPositiveLinearMap := ψ
  isUltraweakContinuous' :=
    isUltraweakContinuousFunctional_of_le_normal hψω ω.isUltraweakContinuous
/-- Underlying positive linear map of `NormalPositiveFunctional.ofLe`. -/
@[simp] theorem ofLe_toPositiveLinearMap {ψ : M →ₚ[ℂ] ℂ} {ω : NormalPositiveFunctional M}
    (hψω : ψ ≤ ω.toPositiveLinearMap) : (ofLe hψω).toPositiveLinearMap = ψ := by simp [ofLe]
/-- Evaluation formula for `NormalPositiveFunctional.ofLe`. -/
@[simp, grind =] theorem ofLe_apply {ψ : M →ₚ[ℂ] ℂ} {ω : NormalPositiveFunctional M}
    (hψω : ψ ≤ ω.toPositiveLinearMap) (x : M) : ofLe hψω x = ψ x := by
  change (ofLe hψω).toPositiveLinearMap x = ψ x; rw [ofLe_toPositiveLinearMap]

end NormalPositiveFunctional

end Domination

/-! ### Characterization and Norm-Closedness of the Predual -/

private lemma exists_dual_rep_of_norm_le {K M : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] ℂ) (v : M →ₗ[ℂ] K) (D : ℝ)
    (hf : ∀ x : M, ‖f x‖ ≤ D * ‖v x‖) : ∃ η : K, ∀ x : M, f x = ⟪η, v x⟫_ℂ := by
  classical
  have hwell : ∀ x y : M, v x = v y → f x = f y := fun x y hxy ↦ sub_eq_zero.mp
    (map_sub f x y ▸ norm_le_zero_iff.mp (by simpa [map_sub, hxy] using hf (x - y)))
  let W := LinearMap.range v; let pre (u : W) : M := Classical.choose u.property
  have hpre (u : W) : v (pre u) = u.val := Classical.choose_spec u.property
  let L₁ : StrongDual ℂ W := LinearMap.mkContinuous
    { toFun := fun u ↦ f (pre u)
      map_add' := fun u₁ u₂ ↦ (hwell _ _ (by
        rw [map_add, hpre (u₁ + u₂), hpre u₁, hpre u₂]; rfl)).trans (map_add f _ _)
      map_smul' := fun c u ↦ (hwell _ _ (by
        rw [hpre (c • u), Submodule.coe_smul, map_smul, hpre u])).trans (f.map_smul c (pre u)) }
    D fun u ↦ by change ‖f (pre u)‖ ≤ D * ‖u.val‖; rw [← hpre u]; exact hf (pre u)
  obtain ⟨L, hL_ext, -⟩ := exists_extension_norm_eq W L₁
  refine ⟨(InnerProductSpace.toDual ℂ K).symm L, fun x ↦ ?_⟩
  let y : W := ⟨v x, LinearMap.mem_range_self v x⟩
  rw [hwell x (pre y) (hpre y).symm]; change L₁ y = _; rw [← hL_ext y]
  exact (InnerProductSpace.toDual_symm_apply (x := v x) (y := L)).symm

section PredualClosedness

private noncomputable def elemDual {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η ξ : H) : StrongDual ℂ (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ⟪η, T ξ⟫_ℂ
      map_add' := fun _ _ ↦ by simp [inner_add_right]
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
    (‖η‖ * ‖ξ‖) fun T ↦ (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (T.le_opNorm ξ) (norm_nonneg _)).trans_eq (by ring))

@[simp] private lemma elemDual_apply {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (η ξ : H) (T : H →L[ℂ] H) : elemDual η ξ T = ⟪η, T ξ⟫_ℂ := rfl

private lemma elemDual_norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η ξ : H) : ‖elemDual η ξ‖ ≤ ‖η‖ * ‖ξ‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _

private noncomputable def finiteRankDualSubmodule (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Submodule ℂ (StrongDual ℂ (H →L[ℂ] H)) :=
  Submodule.span ℂ {g : StrongDual ℂ (H →L[ℂ] H) | ∃ ξ η : H, g = elemDual η ξ}

private noncomputable def nuclearDualSubmodule (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Submodule ℂ (StrongDual ℂ (H →L[ℂ] H)) :=
  (finiteRankDualSubmodule H).topologicalClosure

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma elemDual_mem_finiteRank (η ξ : H) : elemDual η ξ ∈ finiteRankDualSubmodule H :=
  Submodule.subset_span ⟨ξ, η, rfl⟩

omit [CompleteSpace H] in
private lemma elemDual_mem_nuclear (η ξ : H) : elemDual η ξ ∈ nuclearDualSubmodule H :=
  subset_closure (elemDual_mem_finiteRank η ξ)

omit [CompleteSpace H] in
private lemma exists_fin_sum_of_mem_finiteRank {g₀ : StrongDual ℂ (H →L[ℂ] H)}
    (hg₀ : g₀ ∈ finiteRankDualSubmodule H) :
    ∃ (m : ℕ) (ξ η : Fin m → H), ∀ T : H →L[ℂ] H, g₀ T = ∑ j : Fin m, ⟪η j, T (ξ j)⟫_ℂ := by
  classical
  obtain ⟨c, hsupp, hsum⟩ := Submodule.mem_span_set.mp hg₀
  let e : Fin c.support.card ≃ c.support := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  choose ξ₀ η₀ hg_eq using fun g : c.support ↦ hsupp g.property
  refine ⟨c.support.card, fun j ↦ ξ₀ (e j), fun j ↦ (star (c (e j).val)) • η₀ (e j), fun T ↦ ?_⟩
  rw [← hsum, Finsupp.sum, sum_apply, ← Finset.sum_coe_sort c.support, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (c (e j).val • (e j).val) T = ⟪(star (c (e j).val)) • η₀ (e j), T (ξ₀ (e j))⟫_ℂ
  rw [smul_apply, smul_eq_mul, hg_eq (e j), elemDual_apply, inner_smul_left,
    RCLike.star_def, starRingEnd_self_apply]

omit [CompleteSpace H] in
private lemma orthonormal_inner_self {k : ℕ} {v : Fin k → H} (hv : Orthonormal ℂ v)
    (i : Fin k) : ⟪v i, v i⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv.1 i]; norm_num

omit [CompleteSpace H] in
private lemma orthonormal_sum_rankOne_norm_le {k : ℕ} {v w : Fin k → H}
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    ‖∑ i : Fin k, InnerProductSpace.rankOne ℂ (v i) (w i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
  let T₀ : H →L[ℂ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℂ (v i) (w i)
  have hnorm_sq : ‖T₀ x‖ ^ 2 = ∑ i : Fin k, ‖⟪w i, x⟫_ℂ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),
      show T₀ x = ∑ i : Fin k, ⟪w i, x⟫_ℂ • v i by simp [T₀, InnerProductSpace.rankOne_apply],
      inner_sum]
    have hterm (i : Fin k) : ⟪∑ j : Fin k, ⟪w j, x⟫_ℂ • v j, ⟪w i, x⟫_ℂ • v i⟫_ℂ =
        ((‖⟪w i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner, Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [inner_smul_left, inner_smul_right, hv.2 hji, mul_zero, mul_zero]) (by simp),
        inner_smul_left, inner_smul_right, orthonormal_inner_self hv i, mul_one, RCLike.conj_mul]
      norm_cast
    simp_rw [hterm]; simp only [RCLike.re_to_complex, map_sum, Complex.ofReal_re]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_sq ▸ hw.sum_inner_products_le x)

private lemma svd_rep_of_mem_finiteRank {g₀ : StrongDual ℂ (H →L[ℂ] H)}
    (hg₀ : g₀ ∈ finiteRankDualSubmodule H) :
    ∃ (k : ℕ) (v w : Fin k → H) (s : Fin k → ℝ≥0),
      Orthonormal ℂ v ∧ Orthonormal ℂ w ∧
      (∀ T : H →L[ℂ] H, g₀ T = ∑ i : Fin k, ((s i : ℝ) : ℂ) * ⟪v i, T (w i)⟫_ℂ) ∧
      ‖g₀‖ = ∑ i : Fin k, (s i : ℝ) := by
  obtain ⟨m, ξ, η, hg₀_eq⟩ := exists_fin_sum_of_mem_finiteRank hg₀
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range ξ ∪ Set.range η)
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range ξ).union (Set.finite_range η))
  have : CompleteSpace W := (Submodule.isClosed_of_finiteDimensional W).completeSpace_coe
  let ιW : W →L[ℂ] H := W.subtypeL
  let ξ' : Fin m → W := fun j ↦ ⟨ξ j, Submodule.subset_span (Or.inl ⟨j, rfl⟩)⟩
  let η' : Fin m → W := fun j ↦ ⟨η j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  let A_W : W →ₗ[ℂ] W := ∑ j : Fin m, (InnerProductSpace.rankOne ℂ (ξ' j) (η' j)).toLinearMap
  obtain ⟨w_W, v_W, hw_W, hv_W, hAW_eq⟩ :=
    LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne A_W
  let k := min (Module.finrank ℂ W) (Module.finrank ℂ W)
  let s : Fin k → ℝ≥0 := fun i ↦ ⟨A_W.singularValues i, A_W.singularValues_nonneg i⟩
  let v : Fin k → H := fun i ↦ ιW (w_W i); let w : Fin k → H := fun i ↦ ιW (v_W i)
  have hv_orth : Orthonormal ℂ v := ⟨fun i ↦ hw_W.1 i, fun {i j} hij ↦ hw_W.2 hij⟩
  have hw_orth : Orthonormal ℂ w := ⟨fun i ↦ hv_W.1 i, fun {i j} hij ↦ hv_W.2 hij⟩
  let b := stdOrthonormalBasis ℂ W
  have hg₀_rep (T : H →L[ℂ] H) : g₀ T = ∑ i : Fin k, ((s i : ℝ) : ℂ) * ⟪v i, T (w i)⟫_ℂ := by
    let T_W : W →ₗ[ℂ] W := (W.orthogonalProjectionOnto ∘L T ∘L ιW).toLinearMap
    have hparse1 : ∑ r, ⟪b r, T_W (A_W (b r))⟫_ℂ = g₀ T := by
      have hterm (r) : ⟪b r, T_W (A_W (b r))⟫_ℂ =
          ∑ j : Fin m, ⟪η' j, b r⟫_ℂ * ⟪b r, T_W (ξ' j)⟫_ℂ := by
        rw [show A_W (b r) = ∑ j : Fin m, ⟪η' j, b r⟫_ℂ • ξ' j by
          simp [A_W, LinearMap.sum_apply, InnerProductSpace.rankOne_apply], map_sum, inner_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, inner_smul_right]
      simp_rw [hterm]; rw [Finset.sum_comm, hg₀_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [b.sum_inner_mul_inner]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (η' j) (T (ξ j))
    have hparse2 : ∑ r, ⟪b r, T_W (A_W (b r))⟫_ℂ =
        ∑ i : Fin k, ((s i : ℝ) : ℂ) * ⟪v i, T (w i)⟫_ℂ := by
      have hterm (r) : ⟪b r, T_W (A_W (b r))⟫_ℂ =
          ∑ i : Fin k, ((s i : ℝ) : ℂ) * (⟪w_W i, b r⟫_ℂ * ⟪b r, T_W (v_W i)⟫_ℂ) := by
        have hAWr : A_W (b r) = ∑ i : Fin k, ((s i : ℝ) : ℂ) • (⟪w_W i, b r⟫_ℂ • v_W i) := by
          conv_lhs => rw [hAW_eq]
          simp [LinearMap.sum_apply, LinearMap.smul_apply, InnerProductSpace.rankOne_apply]; rfl
        rw [hAWr, map_sum, inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_smul, map_smul, inner_smul_right, inner_smul_right]
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum, b.sum_inner_mul_inner]
      exact congrArg (((s i : ℝ) : ℂ) * ·)
        (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (w_W i) (T (w i)))
    exact hparse1.symm.trans hparse2
  have hnorm_le : ‖g₀‖ ≤ ∑ i : Fin k, (s i : ℝ) := ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ (s i).coe_nonneg) fun T ↦ by
    rw [hg₀_rep T, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s i).coe_nonneg]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (s i).coe_nonneg
    exact (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans_eq
      (by rw [hv_orth.1 i, hw_orth.1 i, one_mul, mul_one])
  have hle_norm : ∑ i : Fin k, (s i : ℝ) ≤ ‖g₀‖ := by
    let T₀ : H →L[ℂ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℂ (v i) (w i)
    have hT₀ (j : Fin k) : T₀ (w j) = v j := by
      simp only [T₀, sum_apply, InnerProductSpace.rankOne_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hw_orth.2 hij, zero_smul]) (by simp),
        orthonormal_inner_self hw_orth j, one_smul]
    have hg₀_T₀ : g₀ T₀ = (((∑ i : Fin k, (s i : ℝ)) : ℝ) : ℂ) := by
      rw [hg₀_rep T₀, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hT₀ i, orthonormal_inner_self hv_orth i, mul_one]
    calc ∑ i : Fin k, (s i : ℝ) = ‖g₀ T₀‖ := by
          rw [hg₀_T₀, Complex.norm_real,
            Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ (s i).coe_nonneg)]
      _ ≤ ‖g₀‖ * ‖T₀‖ := g₀.le_opNorm T₀
      _ ≤ ‖g₀‖ := ((mul_le_mul_of_nonneg_left (orthonormal_sum_rankOne_norm_le hv_orth hw_orth)
          (norm_nonneg _)).trans_eq (mul_one _))
  exact ⟨k, v, w, s, hv_orth, hw_orth, hg₀_rep, le_antisymm hnorm_le hle_norm⟩

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma memℓp_two_of_injective {I : Type*} {e : I → ℕ} (he : Function.Injective e)
    {f : ℕ → H} {a : I → ℝ} {C : ℝ} (hzero : ∀ m : ℕ, (∀ p : I, e p ≠ m) → f m = 0)
    (hnorm : ∀ p : I, ‖f (e p)‖ ^ 2 = a p) (hbound : ∀ F : Finset I, ∑ p ∈ F, a p ≤ C) :
    Memℓp f 2 := by
  classical
  refine memℓp_gen' (C := C) fun S ↦ ?_
  simp_rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  let S' := S.filter (fun m ↦ ∃ p : I, e p = m); let F := S'.preimage e he.injOn
  have hS_eq : ∑ m ∈ S, ‖f m‖ ^ 2 = ∑ m ∈ S', ‖f m‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : ∃ p : I, e p = m <;> [simp [hm]; (push Not at hm; simp [hzero m hm])]
  have hFe : F.image e = S' := by
    ext m; simp only [F, Finset.mem_image, Finset.mem_preimage]
    exact ⟨fun ⟨_, hp, hpm⟩ ↦ hpm ▸ hp,
      fun hm ↦ let ⟨p, hp⟩ := (Finset.mem_filter.mp hm).2; ⟨p, hp ▸ hm, hp⟩⟩
  rw [hS_eq, ← hFe, Finset.sum_image (he.injOn.mono fun _ _ ↦ Set.mem_univ _)]
  simp_rw [hnorm]; exact hbound F

private lemma exists_ampliation_inner_of_mem_nuclear {G : StrongDual ℂ (H →L[ℂ] H)}
    (hG : G ∈ nuclearDualSubmodule H) :
    ∃ ξ η : lp (fun _ : ℕ ↦ H) 2, ∀ T : H →L[ℂ] H, G T = ⟪η, lp.ampliation ℕ 2 T ξ⟫_ℂ := by
  have happrox (n : ℕ) : ∃ h ∈ finiteRankDualSubmodule H, ‖G - h‖ < (1 / 2 : ℝ) ^ (n + 3) := by
    simpa [dist_eq_norm] using
      Metric.mem_closure_iff.mp hG ((1 / 2 : ℝ) ^ (n + 3)) (by positivity)
  choose h hh_mem hh_dist using happrox
  let d : ℕ → StrongDual ℂ (H →L[ℂ] H) | 0 => h 0 | n + 1 => h (n + 1) - h n
  have hd_mem : ∀ n, d n ∈ finiteRankDualSubmodule H
    | 0 => hh_mem 0 | n + 1 => (finiteRankDualSubmodule H).sub_mem (hh_mem (n + 1)) (hh_mem n)
  have hd_bound (n : ℕ) : ‖d (n + 1)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    change ‖h (n + 1) - h n‖ ≤ (1 / 2 : ℝ) ^ (n + 1)
    rw [show h (n + 1) - h n = (G - h n) - (G - h (n + 1)) by abel]
    refine (norm_sub_le _ _).trans ((add_le_add (hh_dist n).le (hh_dist (n + 1)).le).trans ?_)
    rw [pow_add, pow_add, pow_add]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hd_norm_sum : Summable (fun n ↦ ‖d n‖) := (summable_nat_add_iff 1).mp
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd_bound
      (summable_geometric_two.comp_injective Nat.succ_injective))
  have hd_sum : HasSum d G := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hd_norm_sum]
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), d k = h n :=
      Nat.rec (by simp [d]) fun n ih ↦ by rw [Finset.sum_range_succ, ih]; dsimp [d]; abel
    refine (tendsto_add_atTop_iff_nat 1).mp ?_; rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [htel]; refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_sub_rev (h n) G).symm ▸ (hh_dist n).le) ?_
    simpa only [pow_add, zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ((1 / 2 : ℝ) ^ 3)
  choose k v w s hv hw hd_rep hd_norm using fun n ↦ svd_rep_of_mem_finiteRank (hd_mem n)
  let I := Σ n : ℕ, Fin (k n); obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  classical
  let mkFun (u : ∀ n, Fin (k n) → H) (m : ℕ) : H := if hm : ∃ p : I, e p = m then
    ((Real.sqrt (s (Classical.choose hm).1 (Classical.choose hm).2 : ℝ) : ℂ)) •
      u (Classical.choose hm).1 (Classical.choose hm).2 else 0
  have mkFun_eq (u) (p : I) : mkFun u (e p) = ((Real.sqrt (s p.1 p.2 : ℝ) : ℂ)) • u p.1 p.2 := by
    dsimp only [mkFun]; split_ifs with hm
    · rw [he (Classical.choose_spec hm)]
    · exact absurd ⟨p, rfl⟩ hm
  have hI_sum_le (F : Finset I) : ∑ p ∈ F, (s p.1 p.2 : ℝ) ≤ ∑' n, ‖d n‖ := by
    let Nset := F.image Sigma.fst
    calc ∑ p ∈ F, (s p.1 p.2 : ℝ)
        ≤ ∑ p ∈ Nset.sigma (fun n ↦ (Finset.univ : Finset (Fin (k n)))), (s p.1 p.2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_sigma.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩) fun _ _ _ ↦ (s _ _).coe_nonneg
      _ = ∑ n ∈ Nset, ‖d n‖ := by
          rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun n _ ↦ (hd_norm n).symm
      _ ≤ ∑' n, ‖d n‖ := hd_norm_sum.sum_le_tsum Nset fun _ _ ↦ norm_nonneg _
  have mkMem (u) (hu : ∀ n, Orthonormal ℂ (u n)) : Memℓp (mkFun u) 2 :=
    memℓp_two_of_injective he (fun m hm ↦ by simp [mkFun, hm]) (fun p ↦ by
      rw [mkFun_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        (hu p.1).1 p.2, mul_one, Real.sq_sqrt (s p.1 p.2).coe_nonneg]) hI_sum_le
  refine ⟨⟨mkFun w, mkMem w hw⟩, ⟨mkFun v, mkMem v hv⟩, fun T ↦ ?_⟩
  rw [lp.inner_ampliation_apply]
  have hs_sum : Summable (fun p : I ↦ (s p.1 p.2 : ℝ)) :=
    summable_of_sum_le (fun p ↦ (s p.1 p.2).coe_nonneg) hI_sum_le
  let term : I → ℂ := fun p ↦ ((s p.1 p.2 : ℝ) : ℂ) * ⟪v p.1 p.2, T (w p.1 p.2)⟫_ℂ
  have hterm_sum : Summable term := (hs_sum.mul_left ‖T‖).of_norm_bounded fun p ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s p.1 p.2).coe_nonneg, mul_comm ‖T‖]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (s p.1 p.2).coe_nonneg
    exact (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans_eq
      (by rw [(hv p.1).1 p.2, (hw p.1).1 p.2, one_mul, mul_one])
  have hsupp : Function.support (fun m : ℕ ↦ ⟪mkFun v m, T (mkFun w m)⟫_ℂ) ⊆ Set.range e :=
    fun m hm ↦ by_contra fun hnot ↦
      hm (by simp [mkFun, show ¬∃ p : I, e p = m from fun ⟨p, hp⟩ ↦ hnot ⟨p, hp⟩])
  have hterm_eq (p : I) : ⟪mkFun v (e p), T (mkFun w (e p))⟫_ℂ = term p := by
    rw [mkFun_eq, mkFun_eq]; simp only [term, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (s p.1 p.2).coe_nonneg]
  have htsum_eq : ∑' m : ℕ, ⟪mkFun v m, T (mkFun w m)⟫_ℂ = ∑' n : ℕ, d n T := by
    rw [← he.tsum_eq hsupp]; simp_rw [hterm_eq]; rw [hterm_sum.tsum_sigma]
    exact tsum_congr fun n ↦ by rw [tsum_fintype, hd_rep n T]
  change G T = ∑' m : ℕ, ⟪mkFun v m, T (mkFun w m)⟫_ℂ
  exact htsum_eq ▸ ((hd_sum.map (ContinuousLinearMap.apply ℂ ℂ T)
    (ContinuousLinearMap.apply ℂ ℂ T).continuous).tsum_eq).symm

private noncomputable def restrictToM (M : VonNeumannAlgebra H) :
    nuclearDualSubmodule H →L[ℂ] StrongDual ℂ M :=
  let incl : M →L[ℂ] (H →L[ℂ] H) := LinearMap.mkContinuous
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun _ ↦ by simp
  LinearMap.mkContinuous
    { toFun := fun G ↦ G.val.comp incl, map_add' := fun _ _ ↦ by ext; rfl,
      map_smul' := fun _ _ ↦ by ext; rfl } 1 fun G ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun _ ↦
      G.val.le_opNorm _

private lemma restrictToM_apply (M : VonNeumannAlgebra H) (G : nuclearDualSubmodule H) (x : M) :
    restrictToM M G x = G.val (x : H →L[ℂ] H) := rfl

private lemma restrictToM_norm_le (M : VonNeumannAlgebra H) : ‖restrictToM M‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun G ↦ by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun _ ↦
      G.val.le_opNorm _

private noncomputable def ampliationDual (u w : lp (fun _ : ℕ ↦ H) 2) :
    StrongDual ℂ (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun T : H →L[ℂ] H ↦ ⟪w, lp.ampliation ℕ 2 T u⟫_ℂ
      map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right] }
    (‖w‖ * ‖u‖) fun T ↦ (norm_inner_le_norm w _).trans ((mul_le_mul_of_nonneg_left
      (((lp.ampliation ℕ 2 T).le_opNorm u).trans (mul_le_mul_of_nonneg_right
        (lp.norm_ampliation_le T) (norm_nonneg u))) (norm_nonneg w)).trans_eq (by ring))

omit [CompleteSpace H] in
private lemma ampliationDual_apply (u w : lp (fun _ : ℕ ↦ H) 2) (T : H →L[ℂ] H) :
    ampliationDual u w T = ⟪w, lp.ampliation ℕ 2 T u⟫_ℂ := rfl

private lemma ampliationDual_mem_nuclear (u w : lp (fun _ : ℕ ↦ H) 2) :
    ampliationDual u w ∈ nuclearDualSubmodule H := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmaj : Summable fun n : ℕ ↦ (‖w n‖ ^ 2 + ‖u n‖ ^ 2) / 2 := by
    simpa [Real.rpow_two] using ((w.memℓp.summable h2).add (u.memℓp.summable h2)).div_const 2
  have hsumm : Summable (fun n : ℕ ↦ elemDual (w n) (u n)) :=
    hmaj.of_norm_bounded fun n ↦
      (elemDual_norm_le (w n) (u n)).trans (by nlinarith [sq_nonneg (‖w n‖ - ‖u n‖)])
  have hsum_mem : ∑' n : ℕ, elemDual (w n) (u n) ∈ nuclearDualSubmodule H :=
    (finiteRankDualSubmodule H).isClosed_topologicalClosure.mem_of_tendsto
      hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ Submodule.le_topologicalClosure _
        (Submodule.sum_mem _ fun n _ ↦ elemDual_mem_finiteRank (w n) (u n)))
  have heq : ampliationDual u w = ∑' n : ℕ, elemDual (w n) (u n) := by
    ext T; rw [ampliationDual_apply, lp.inner_ampliation_apply]
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply, elemDual_apply] using
      (hsumm.hasSum.map (ContinuousLinearMap.apply ℂ ℂ T)
        (ContinuousLinearMap.apply ℂ ℂ T).continuous).tsum_eq
  exact heq ▸ hsum_mem

private lemma norm_quotient_le_norm_restrict (M : VonNeumannAlgebra H)
    (G : nuclearDualSubmodule H) :
    ‖(LinearMap.ker (restrictToM M).toLinearMap).mkQL G‖ ≤ ‖restrictToM M G‖ := by
  let K := LinearMap.ker (restrictToM M).toLinearMap; let q := K.mkQL G
  obtain ⟨Λ, hΛ_norm, hΛ_q⟩ := exists_dual_vector'' ℂ q
  let psi : StrongDual ℂ (nuclearDualSubmodule H) := Λ.comp K.mkQL
  have hpsi_norm : ‖psi‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hΛ_norm K.norm_mkQL_le (norm_nonneg K.mkQL) zero_le_one).trans_eq (mul_one 1))
  let eNuc (η ξ : H) : nuclearDualSubmodule H := ⟨elemDual η ξ, elemDual_mem_nuclear η ξ⟩
  let B₀ : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
    { toFun := fun η ↦
        { toFun := fun ξ ↦ psi (eNuc η ξ)
          map_add' := fun ξ₁ ξ₂ ↦ by
            rw [show eNuc η (ξ₁ + ξ₂) = eNuc η ξ₁ + eNuc η ξ₂ from Subtype.ext
              (ContinuousLinearMap.ext fun T ↦ by
                change ⟪η, T (ξ₁ + ξ₂)⟫_ℂ = ⟪η, T ξ₁⟫_ℂ + ⟪η, T ξ₂⟫_ℂ
                rw [map_add, inner_add_right]), map_add]
          map_smul' := fun c ξ ↦ by
            rw [show eNuc η (c • ξ) = c • eNuc η ξ from Subtype.ext
              (ContinuousLinearMap.ext fun T ↦ by
                change ⟪η, T (c • ξ)⟫_ℂ = c * ⟪η, T ξ⟫_ℂ; rw [map_smul, inner_smul_right]),
              map_smul]; rfl }
      map_add' := fun η₁ η₂ ↦ by
        ext ξ; change psi (eNuc (η₁ + η₂) ξ) = psi (eNuc η₁ ξ) + psi (eNuc η₂ ξ)
        rw [show eNuc (η₁ + η₂) ξ = eNuc η₁ ξ + eNuc η₂ ξ from Subtype.ext
          (ContinuousLinearMap.ext fun T ↦ by
            change ⟪η₁ + η₂, T ξ⟫_ℂ = ⟪η₁, T ξ⟫_ℂ + ⟪η₂, T ξ⟫_ℂ; exact inner_add_left _ _ _),
          map_add]
      map_smul' := fun c η ↦ by
        ext ξ; change psi (eNuc (c • η) ξ) = (starRingEnd ℂ c) • psi (eNuc η ξ)
        rw [show eNuc (c • η) ξ = (starRingEnd ℂ c) • eNuc η ξ from Subtype.ext
          (ContinuousLinearMap.ext fun T ↦ by
            change ⟪c • η, T ξ⟫_ℂ = (starRingEnd ℂ c) * ⟪η, T ξ⟫_ℂ
            exact inner_smul_left _ _ _), map_smul] }
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ := LinearMap.mkContinuous₂ B₀ 1 fun η ξ ↦ by
    rw [one_mul]; exact (psi.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hpsi_norm
      (norm_nonneg _)).trans (by rw [one_mul]; exact elemDual_norm_le η ξ))
  let T_op : H →L[ℂ] H := (InnerProductSpace.continuousLinearMapOfBilin B).adjoint
  have hT_inner (η ξ : H) : ⟪η, T_op ξ⟫_ℂ = psi (eNuc η ξ) := by
    change ⟪η, (InnerProductSpace.continuousLinearMapOfBilin B).adjoint ξ⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl
  have hT_norm : ‖T_op‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]
    have hsq : ‖T_op ξ‖ ^ 2 ≤ 1 * ‖T_op ξ‖ * ‖ξ‖ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) _, hT_inner]
      exact (Complex.re_le_norm _).trans ((B.le_opNorm₂ (T_op ξ) ξ).trans
        (by gcongr; exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _))
    nlinarith [norm_nonneg (T_op ξ), norm_nonneg ξ]
  have hpsi_eq (F : nuclearDualSubmodule H) : psi F = F.val T_op := by
    have hfin (g) (hg : g ∈ finiteRankDualSubmodule H) : psi ⟨g, subset_closure hg⟩ = g T_op := by
      induction hg using Submodule.span_induction with
      | mem _ hg => rcases hg with ⟨ξ, η, rfl⟩; rw [← hT_inner η ξ, elemDual_apply]
      | zero => change psi 0 = (0 : StrongDual ℂ (H →L[ℂ] H)) T_op; simp
      | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
        change psi (⟨g₁, subset_closure hg₁⟩ + ⟨g₂, subset_closure hg₂⟩) = _
        rw [map_add, ih₁, ih₂, add_apply]
      | smul c g hg ih =>
        change psi (c • ⟨g, subset_closure hg⟩) = _
        rw [map_smul, smul_eq_mul, ih, smul_apply]; rfl
    obtain ⟨g, hg_mem, hg_tend⟩ := mem_closure_iff_seq_limit.mp F.property
    exact tendsto_nhds_unique ((psi.continuous.tendsto F).comp (tendsto_subtype_rng.mpr hg_tend))
      ((((ContinuousLinearMap.apply ℂ ℂ T_op).continuous.tendsto F.val).comp hg_tend).congr'
        (Eventually.of_forall fun n ↦ (hfin (g n) (hg_mem n)).symm))
  have hT_mem : T_op ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]; intro z hz; ext ξ
    refine ext_inner_left ℂ fun η ↦ ?_
    let g : StrongDual ℂ (H →L[ℂ] H) := elemDual η (z ξ) - elemDual (star z η) ξ
    have hg_mem : g ∈ nuclearDualSubmodule H := (nuclearDualSubmodule H).sub_mem
      (elemDual_mem_nuclear η (z ξ)) (elemDual_mem_nuclear (star z η) ξ)
    have hg_ker : (⟨g, hg_mem⟩ : nuclearDualSubmodule H) ∈ K := by
      ext a; change ⟪η, (a : H →L[ℂ] H) (z ξ)⟫_ℂ - ⟪star z η, (a : H →L[ℂ] H) ξ⟫_ℂ = 0
      rw [← mul_apply_eq_comp,
        congrArg (fun S : H →L[ℂ] H ↦ S ξ) (mem_commutant_iff.mp hz (a : H →L[ℂ] H) a.property),
        mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, sub_self]
    have h0 : psi ⟨g, hg_mem⟩ = 0 := by
      change Λ (K.mkQL ⟨g, hg_mem⟩) = 0
      rw [Submodule.mkQL_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hg_ker,
        map_zero]
    rw [hpsi_eq] at h0; change ⟪η, T_op (z ξ)⟫_ℂ - ⟪star z η, T_op ξ⟫_ℂ = 0 at h0
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      sub_eq_zero] at h0; exact h0.symm
  have hval : ((‖q‖ : ℝ) : ℂ) = restrictToM M G ⟨T_op, hT_mem⟩ :=
    (by simpa using hΛ_q.symm : ((‖q‖ : ℝ) : ℂ) = Λ q).trans (hpsi_eq G)
  rw [← Real.norm_of_nonneg (norm_nonneg q), ← Complex.norm_real, hval]
  exact ((restrictToM M G).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hT_norm)

private lemma exists_nuclear_of_isUltraweakContinuousFunctional {M : VonNeumannAlgebra H}
    {f : StrongDual ℂ M} (hf : M.IsUltraweakContinuousFunctional f) :
    ∃ G : nuclearDualSubmodule H, restrictToM M G = f := by
  let f_uw : Ultraweak M →L[ℂ] ℂ :=
    { toFun := fun x ↦ f x.toElem, map_add' := fun x y ↦ f.map_add x.toElem y.toElem,
      map_smul' := fun c x ↦ f.map_smul c x.toElem, cont := hf }
  have hws := (Ultraweak.isInducing_toUltraweakCLM (M := M)).withSeminorms
    (ContinuousLinearMapUltraweak.withSeminorms (𝕜 := ℂ) (E := H) (F := H))
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hws
    ((normSeminorm ℂ ℂ).comp f_uw.toLinearMap) (continuous_norm.comp f_uw.continuous)
  let K := PiLp 2 (fun _ : s ↦ lp (fun _ : ℕ ↦ H) 2)
  let v : M →ₗ[ℂ] K :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun p : s ↦ lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.val.1)
      map_add' := fun x y ↦ PiLp.ext fun p ↦ by
        rw [PiLp.add_apply]; change lp.ampliation ℕ 2 ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) _ = _
        rw [map_add]; rfl
      map_smul' := fun c x ↦ PiLp.ext fun p ↦ by
        rw [PiLp.smul_apply]; change lp.ampliation ℕ 2 (c • (x : H →L[ℂ] H)) p.val.1 = _
        rw [map_smul]; rfl }
  let D : ℝ := (C : ℝ) * ∑ p ∈ s, ‖p.2‖
  have hf_bound (x : M) : ‖f x‖ ≤ D * ‖v x‖ := by
    have hsup_le : (s.sup fun p ↦ (ContinuousLinearMapUltraweak.seminormFamily ℂ H H p).comp
        (Ultraweak.toUltraweakCLM M)) (Ultraweak.ofElem x) ≤ (∑ p ∈ s, ‖p.2‖) * ‖v x‖ := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
      simp only [Seminorm.comp_apply, ContinuousLinearMapUltraweak.seminormFamily_apply,
        ContinuousLinearMapUltraweak.seminorm_apply, Ultraweak.toUltraweakCLM_apply]
      have hp_norm : ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1‖ ≤ ‖v x‖ := by
        simpa [v] using PiLp.norm_apply_le (v x) ⟨p, hp⟩
      exact (norm_inner_le_norm _ _).trans (mul_le_mul
        (Finset.single_le_sum (fun q _ ↦ norm_nonneg q.2) hp) hp_norm (norm_nonneg _)
        (Finset.sum_nonneg fun q _ ↦ norm_nonneg q.2))
    exact (hC (Ultraweak.ofElem x)).trans
      ((mul_le_mul_of_nonneg_left hsup_le C.val_nonneg).trans_eq (by dsimp [D]; ring))
  obtain ⟨ζ, hζ⟩ := exists_dual_rep_of_norm_le f.toLinearMap v D hf_bound
  let G_clm : StrongDual ℂ (H →L[ℂ] H) := ∑ p : s, ampliationDual p.val.1 (ζ p)
  refine ⟨⟨G_clm, (nuclearDualSubmodule H).sum_mem fun p _ ↦
    ampliationDual_mem_nuclear p.val.1 (ζ p)⟩, ?_⟩
  ext x; rw [restrictToM_apply]; change G_clm (x : H →L[ℂ] H) = f.toLinearMap x
  rw [hζ x, PiLp.inner_apply]; simp only [G_clm, sum_apply, ampliationDual_apply]; rfl

/-- **Predual representation theorem**: a bounded linear functional `f : StrongDual ℂ M` on a
concrete von Neumann algebra `M : VonNeumannAlgebra H` is ultraweakly continuous if and only if
it is given by a matrix coefficient `x ↦ ⟪η, lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ⟫_ℂ` for some
pair of square-summable sequences `ξ, η : lp (fun _ : ℕ ↦ H) 2`. -/
theorem isUltraweakContinuousFunctional_iff_exists_ampliation_inner {M : VonNeumannAlgebra H}
    (f : StrongDual ℂ M) :
    M.IsUltraweakContinuousFunctional f ↔
      ∃ ξ η : lp (fun _ : ℕ ↦ H) 2, ∀ x : M,
        f x = ⟪η, lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ⟫_ℂ := by
  constructor
  · intro hf; obtain ⟨G, hG⟩ := exists_nuclear_of_isUltraweakContinuousFunctional hf
    obtain ⟨ξ, η, hG_rep⟩ := exists_ampliation_inner_of_mem_nuclear G.property
    exact ⟨ξ, η, fun x ↦ by rw [← hG, restrictToM_apply, hG_rep (x : H →L[ℂ] H)]⟩
  · rintro ⟨ξ, η, hf⟩
    exact ((ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply ξ η).comp
      Ultraweak.isInducing_toUltraweakCLM.continuous).congr fun x ↦ (hf x.toElem).symm

/-- The predual `{f : StrongDual ℂ M | M.IsUltraweakContinuousFunctional f}` of ultraweakly
continuous bounded linear functionals on `M` is norm-closed in `StrongDual ℂ M`. -/
theorem isClosed_setOf_isUltraweakContinuousFunctional (M : VonNeumannAlgebra H) :
    IsClosed {f : StrongDual ℂ M | M.IsUltraweakContinuousFunctional f} := by
  let K := LinearMap.ker (restrictToM M).toLinearMap
  have : IsClosed (K : Set (nuclearDualSubmodule H)) :=
    isClosed_singleton.preimage (restrictToM M).continuous
  let _ : NormedAddCommGroup (nuclearDualSubmodule H ⧸ K) :=
    Submodule.Quotient.normedAddCommGroup K
  let Φ : (nuclearDualSubmodule H ⧸ K) →L[ℂ] StrongDual ℂ M := K.liftQL (restrictToM M) le_rfl
  have hΦ_iso : Isometry Φ := AddMonoidHomClass.isometry_of_norm Φ fun q ↦ by
    obtain ⟨G, rfl⟩ := K.mkQ_surjective q
    refine le_antisymm ?_ (norm_quotient_le_norm_restrict M G)
    calc ‖Φ (K.mkQL G)‖ ≤ ‖Φ‖ * ‖K.mkQL G‖ := Φ.le_opNorm _
      _ = ‖restrictToM M‖ * ‖K.mkQL G‖ := by rw [K.norm_liftQL (restrictToM M) le_rfl]
      _ ≤ 1 * ‖K.mkQL G‖ := mul_le_mul_of_nonneg_right (restrictToM_norm_le M) (norm_nonneg _)
      _ = ‖K.mkQL G‖ := one_mul _
  have hrange : Set.range Φ = {f : StrongDual ℂ M | M.IsUltraweakContinuousFunctional f} := by
    ext f; constructor
    · rintro ⟨q, rfl⟩; obtain ⟨G, rfl⟩ := K.mkQ_surjective q
      obtain ⟨ξ, η, hG_rep⟩ := exists_ampliation_inner_of_mem_nuclear G.property
      exact (isUltraweakContinuousFunctional_iff_exists_ampliation_inner _).mpr
        ⟨ξ, η, fun x ↦ hG_rep (x : H →L[ℂ] H)⟩
    · intro hf; obtain ⟨G, hG⟩ := exists_nuclear_of_isUltraweakContinuousFunctional hf
      exact ⟨K.mkQL G, hG⟩
  rw [← hrange]
  have : CompleteSpace (nuclearDualSubmodule H) :=
    (finiteRankDualSubmodule H).isClosed_topologicalClosure.completeSpace_coe
  have : CompleteSpace (nuclearDualSubmodule H ⧸ K) := Submodule.Quotient.completeSpace K
  exact (Isometry.isClosedEmbedding hΦ_iso).isClosed_range

end PredualClosedness

/-! ### Complete Additivity on Projections -/

section CompletelyAdditive

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive linear functional `ω : M →ₚ[ℂ] ℂ` is **completely additive on projections** if
for every pairwise orthogonal family of $*$-projections `(p i)_{i : ι}` in `M` (`ι : Type u`),
the family `(ω (p i)).re` sums to `(ω (projSupFamily p)).re`. -/
@[expose] def IsCompletelyAdditiveOnProj (M : VonNeumannAlgebra H) (ω : M →ₚ[ℂ] ℂ) : Prop :=
  ∀ {ι : Type u} (p : ι → M), (∀ i, IsStarProjection (p i)) →
    (∀ i j, i ≠ j → p i * p j = 0) →
    HasSum (fun i ↦ (ω (p i)).re) (ω (projSupFamily p)).re

/-- Definitional unfolding of `VonNeumannAlgebra.IsCompletelyAdditiveOnProj`. -/
theorem isCompletelyAdditiveOnProj_def (M : VonNeumannAlgebra H) (ω : M →ₚ[ℂ] ℂ) :
    M.IsCompletelyAdditiveOnProj ω = (∀ {ι : Type u} (p : ι → M),
      (∀ i, IsStarProjection (p i)) → (∀ i j, i ≠ j → p i * p j = 0) →
      HasSum (fun i ↦ (ω (p i)).re) (ω (projSupFamily p)).re) := rfl

/-- Characterization of `VonNeumannAlgebra.IsCompletelyAdditiveOnProj`. -/
@[grind =] theorem isCompletelyAdditiveOnProj_iff {M : VonNeumannAlgebra H} {ω : M →ₚ[ℂ] ℂ} :
    M.IsCompletelyAdditiveOnProj ω ↔ ∀ {ι : Type u} (p : ι → M),
      (∀ i, IsStarProjection (p i)) → (∀ i j, i ≠ j → p i * p j = 0) →
      HasSum (fun i ↦ (ω (p i)).re) (ω (projSupFamily p)).re := Iff.rfl

/-- Complete additivity on projections extends to index types `ι : Type*` in arbitrary
universes. -/
theorem IsCompletelyAdditiveOnProj.hasSum {ι : Type*} {M : VonNeumannAlgebra H} {ω : M →ₚ[ℂ] ℂ}
    (hω : M.IsCompletelyAdditiveOnProj ω) (p : ι → M) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    HasSum (fun i ↦ (ω (p i)).re) (ω (projSupFamily p)).re := by
  classical
  let S : Set M := {e : M | e ≠ 0 ∧ ∃ i : ι, p i = e}
  have hq_proj (s : ↥S) : IsStarProjection s.val := let ⟨_, i, hi⟩ := s.property; hi ▸ hp i
  have hq_orth (s₁ s₂ : ↥S) (hne : s₁ ≠ s₂) : s₁.val * s₂.val = 0 := by
    rcases s₁.property with ⟨_, i₁, hi₁⟩; rcases s₂.property with ⟨_, i₂, hi₂⟩
    exact hi₁ ▸ hi₂ ▸ horth i₁ i₂ fun h ↦ hne (Subtype.ext (hi₁.symm.trans (h ▸ hi₂)))
  have hsumS := hω (Subtype.val : ↥S → M) hq_proj hq_orth
  have hsup_eq : projSupFamily (Subtype.val : ↥S → M) = projSupFamily p :=
    StarProjection.ProjLe.antisymm (isStarProjection_projSupFamily _)
      (isStarProjection_projSupFamily _)
      (projSupFamily_projLe hq_proj (isStarProjection_projSupFamily p) fun s ↦
        let ⟨_, i, hi⟩ := s.property; hi ▸ projLe_projSupFamily p hp i)
      (projSupFamily_projLe hp (isStarProjection_projSupFamily _) fun i ↦
        if hi0 : p i = 0 then hi0 ▸ StarProjection.projLe_zero_left _
        else projLe_projSupFamily (Subtype.val : ↥S → M) hq_proj ⟨p i, hi0, i, rfl⟩)
  rw [hsup_eq] at hsumS
  have hinj {i₁ i₂ : ι} (h1 : p i₁ ≠ 0) (h12 : p i₁ = p i₂) : i₁ = i₂ := by_contra fun hne ↦ h1
    ((hp i₁).isIdempotentElem.eq.symm.trans ((congrArg (p i₁ * ·) h12).trans (horth i₁ i₂ hne)))
  let e : {i : ι // p i ≠ 0} ≃ ↥S :=
    { toFun := fun i ↦ ⟨p i.val, i.property, i.val, rfl⟩
      invFun := fun s ↦ ⟨Classical.choose s.property.2,
        fun h0 ↦ s.property.1 (by rw [← Classical.choose_spec s.property.2, h0])⟩
      left_inv := fun i ↦
        Subtype.ext (hinj i.property (Classical.choose_spec
            (⟨p i.val, i.property, i.val, rfl⟩ : ↥S).property.2).symm).symm
      right_inv := fun s ↦ Subtype.ext (Classical.choose_spec s.property.2) }
  exact (hasSum_subtype_iff_of_support_subset (s := {i : ι | p i ≠ 0})
    fun i hi h0 ↦ hi (by simp [h0])).mp ((e.hasSum_iff).mpr hsumS)

private lemma re_inner_proj_eq_norm_sq {M : VonNeumannAlgebra H} {e : M}
    (he : IsStarProjection e) (ξ : H) :
    (⟪ξ, (e : H →L[ℂ] H) ξ⟫_ℂ).re = ‖(e : H →L[ℂ] H) ξ‖ ^ 2 := by
  have he_adj : (e : H →L[ℂ] H).adjoint = (e : H →L[ℂ] H) :=
    (ContinuousLinearMap.star_eq_adjoint _).symm.trans
      (congrArg Subtype.val he.isSelfAdjoint.star_eq)
  have h1 : ⟪ξ, (e : H →L[ℂ] H) ξ⟫_ℂ = ⟪(e : H →L[ℂ] H) ξ, (e : H →L[ℂ] H) ξ⟫_ℂ := by
    conv_lhs => rw [← he.isIdempotentElem.eq]
    change ⟪ξ, ((e : H →L[ℂ] H) * (e : H →L[ℂ] H)) ξ⟫_ℂ = _
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, he_adj]
  rw [h1, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

private lemma isStarProjection_finset_sum_orth {M : VonNeumannAlgebra H} {ι : Type*}
    (s : Finset ι) {p : ι → M} (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) : IsStarProjection (∑ i ∈ s, p i) :=
  isStarProjection_finset_sum s p (fun i _ ↦ hp i) (fun i _ j _ hij ↦ horth i j hij)

private lemma isLUB_finset_sum_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*} (p : ι → M)
    (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    IsLUB (Set.range fun s : Finset ι ↦ ∑ i ∈ s, p i) (projSupFamily p) := by
  classical
  let P := projSupFamily p; have hP := isStarProjection_projSupFamily p
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨s, rfl⟩
    have hle : StarProjection.ProjLe (∑ i ∈ s, p i) P := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (projLe_projSupFamily p hp i).mul_eq
    exact sub_nonneg.mp
      (hle.isStarProjection_sub (isStarProjection_finset_sum_orth s hp horth) hP).nonneg
  · have h0u : 0 ≤ u := by simpa using hu ⟨∅, rfl⟩
    have husa :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr h0u)).isSelfAdjoint
    rw [← Subtype.coe_le_coe, ← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_def']
    refine ⟨husa.sub (congrArg Subtype.val hP.isSelfAdjoint.star_eq), fun ξ ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
      inner_conj_symm, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
    let U₀ : Submodule ℂ H := ⨆ i : ι, (p i : H →L[ℂ] H).range.topologicalClosure
    have hU₀ (v : H) (hv : v ∈ U₀) :
        ∃ s : Finset ι, (((∑ i ∈ s, p i : M) : H →L[ℂ] H) v) = v := by
      refine Submodule.iSup_induction
        (p := fun i ↦ (p i : H →L[ℂ] H).range.topologicalClosure)
        (motive := fun v ↦ ∃ s : Finset ι, (((∑ i ∈ s, p i : M) : H →L[ℂ] H) v) = v)
        hv (fun i z hz ↦ ?_) ⟨∅, by simp⟩ fun x y ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ ?_
      · have hpi : IsIdempotentElem (p i : H →L[ℂ] H) :=
          congrArg Subtype.val (hp i).isIdempotentElem.eq
        rw [(ContinuousLinearMap.IsIdempotentElem.isClosed_range
          hpi).submodule_topologicalClosure_eq] at hz
        obtain ⟨w, rfl⟩ := hz
        exact ⟨{i}, by simpa using DFunLike.congr_fun hpi w⟩
      · have hfix (t : Finset ι) (ht : t ⊆ s₁ ∪ s₂) (z : H)
            (hz : (((∑ j ∈ t, p j : M) : H →L[ℂ] H) z) = z) :
            (((∑ i ∈ s₁ ∪ s₂, p i : M) : H →L[ℂ] H) z) = z := by
          have habsorb : (∑ i ∈ s₁ ∪ s₂, p i) * (∑ j ∈ t, p j) = ∑ j ∈ t, p j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
              (projLe_finset_sum (fun i _ ↦ hp i) (fun i _ j _ hij ↦ horth i j hij)
                (ht hj)).mul_eq_right (hp j) (isStarProjection_finset_sum_orth _ hp horth)
          conv_lhs => rw [← hz]
          change (((∑ i ∈ s₁ ∪ s₂, p i) * (∑ j ∈ t, p j) : M) : H →L[ℂ] H) z = z
          rw [habsorb, hz]
        exact ⟨s₁ ∪ s₂, by rw [map_add, hfix s₁ Finset.subset_union_left x hs₁,
          hfix s₂ Finset.subset_union_right y hs₂]⟩
    have hPξ_mem : (P : H →L[ℂ] H) ξ ∈ U₀.topologicalClosure := by
      change (projSupFamily p : H →L[ℂ] H) ξ ∈ U₀.topologicalClosure
      rw [projSupFamily_def]; exact Submodule.starProjection_apply_mem _ ξ
    have hsqrt : ‖(P : H →L[ℂ] H) ξ‖ ≤ Real.sqrt (⟪ξ, (u : H →L[ℂ] H) ξ⟫_ℂ).re := by
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨v, hv_mem, hv_dist⟩ :=
        Metric.mem_closure_iff.mp hPξ_mem _ (half_pos (sub_pos.mpr hlt))
      obtain ⟨s, hs⟩ := hU₀ v hv_mem; let Ps := ∑ i ∈ s, p i
      have hPs := isStarProjection_finset_sum_orth s hp horth
      have hPsP : Ps * P = Ps := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (projLe_projSupFamily p hp i).mul_eq
      have hsub_eq : ((1 - Ps : M) : H →L[ℂ] H) ((P : H →L[ℂ] H) ξ - v) =
          (P : H →L[ℂ] H) ξ - (Ps : H →L[ℂ] H) ξ := by
        simp only [AddSubgroupClass.coe_sub, sub_apply, OneMemClass.coe_one,
          one_apply_eq_self, map_sub]
        rw [show (Ps : H →L[ℂ] H) ((P : H →L[ℂ] H) ξ) = (Ps : H →L[ℂ] H) ξ from
          DFunLike.congr_fun (congrArg Subtype.val hPsP) ξ, hs, sub_self, sub_zero]
      have hnorm1 : ‖((1 - Ps : M) : H →L[ℂ] H)‖ ≤ 1 := IsStarProjection.norm_le
        ⟨congrArg Subtype.val hPs.one_sub.isIdempotentElem.eq,
          congrArg Subtype.val hPs.one_sub.isSelfAdjoint.star_eq⟩
      have hdist : ‖(P : H →L[ℂ] H) ξ - (Ps : H →L[ℂ] H) ξ‖ <
          (‖(P : H →L[ℂ] H) ξ‖ - Real.sqrt (⟪ξ, (u : H →L[ℂ] H) ξ⟫_ℂ).re) / 2 := by
        rw [← hsub_eq]; exact (((1 - Ps : M) : H →L[ℂ] H).le_opNorm _).trans_lt
          ((mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)).trans_lt
            (by simpa [dist_eq_norm] using hv_dist))
      have hle_u : ‖(Ps : H →L[ℂ] H) ξ‖ ^ 2 ≤ (⟪ξ, (u : H →L[ℂ] H) ξ⟫_ℂ).re := by
        have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (Subtype.coe_le_coe.mpr (sub_nonneg.mpr (hu ⟨s, rfl⟩)))).re_inner_nonneg_right ξ
        rwa [RCLike.re_to_complex, AddSubgroupClass.coe_sub, sub_apply, inner_sub_right,
          Complex.sub_re, sub_nonneg, re_inner_proj_eq_norm_sq hPs ξ] at hpos
      have htri : ‖(P : H →L[ℂ] H) ξ‖ ≤ ‖(Ps : H →L[ℂ] H) ξ‖ +
          ‖(P : H →L[ℂ] H) ξ - (Ps : H →L[ℂ] H) ξ‖ := by
        simpa [sub_eq_add_neg] using
          norm_le_norm_add_norm_sub' ((P : H →L[ℂ] H) ξ) ((Ps : H →L[ℂ] H) ξ)
      linarith [Real.le_sqrt_of_sq_le hle_u]
    have hre_nonneg : 0 ≤ (⟪ξ, (u : H →L[ℂ] H) ξ⟫_ℂ).re := by
      simpa [RCLike.re_to_complex] using (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr h0u)).re_inner_nonneg_right ξ
    rw [re_inner_proj_eq_norm_sq hP ξ]
    exact (pow_le_pow_left₀ (norm_nonneg _) hsqrt 2).trans_eq (Real.sq_sqrt hre_nonneg)

/-- Every normal positive functional is completely additive on projections. -/
theorem NormalPositiveFunctional.isCompletelyAdditiveOnProj {M : VonNeumannAlgebra H}
    (ω : NormalPositiveFunctional M) : M.IsCompletelyAdditiveOnProj ω.toPositiveLinearMap := by
  intro ι p hp horth; classical
  let q : Finset ι → M := fun s ↦ ∑ i ∈ s, p i
  have hpos : ∀ s ∈ Set.range q, 0 ≤ s := by
    rintro _ ⟨s, rfl⟩; exact (isStarProjection_finset_sum_orth s hp horth).nonneg
  have hdir : DirectedOn (· ≤ ·) (Set.range q) := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
    have hsub {t : Finset ι} (ht : t ⊆ s₁ ∪ s₂) : q t ≤ q (s₁ ∪ s₂) := sub_nonneg.mp (by
      rw [show q (s₁ ∪ s₂) - q t = ∑ i ∈ (s₁ ∪ s₂) \ t, p i by
        dsimp only [q]; rw [← Finset.sum_sdiff ht, add_sub_cancel_right]]
      exact (isStarProjection_finset_sum_orth _ hp horth).nonneg)
    exact ⟨q (s₁ ∪ s₂), ⟨s₁ ∪ s₂, rfl⟩,
      hsub Finset.subset_union_left, hsub Finset.subset_union_right⟩
  have hlub := isLUB_finset_sum_projSupFamily p hp horth
  have hsup := ω.map_isLUB_of_directedOn (S := Set.range q) ⟨q ∅, ∅, rfl⟩ hpos hdir hlub
  let L := (ω (projSupFamily p)).re
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, (ω (p i)).re) Filter.atTop (𝓝 L)
  have hle_L (s : Finset ι) : ∑ i ∈ s, (ω (p i)).re ≤ L := by
    rw [show ∑ i ∈ s, (ω (p i)).re = (ω (q s)).re by simp [q, map_sum, Complex.re_sum],
      ← sub_nonneg, ← Complex.sub_re, ← map_sub]
    exact ω.re_apply_nonneg (sub_nonneg.mpr (hlub.1 ⟨s, rfl⟩))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨⟨_, s₀, rfl⟩, hs₀⟩ : ∃ t : ↥(Set.range q), L - ε < (ω t.val).re := by
    by_contra! h; linarith [hsup, ciSup_le h]
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hmono :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦ ω.re_apply_nonneg (hp i).nonneg
  have hs₀' : L - ε < ∑ i ∈ s₀, (ω (p i)).re := by simpa [q, map_sum, Complex.re_sum] using hs₀
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle_L s)), sub_lt_iff_lt_add']
  linarith

private lemma spectralProjGt_projLe_of_corner {M : VonNeumannAlgebra H} {e x : M}
    (he : IsStarProjection e) (hx : 0 ≤ x) (hcorner : e * x * e = x) {t : ℝ} (ht : 0 < t) :
    StarProjection.ProjLe (spectralProjGt x hx t) e := by
  have hex : e * x = x := by
    rw [← hcorner, ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq, hcorner]
  have hxe : x * e = x := by
    rw [← hcorner, mul_assoc (e * x) e e, he.isIdempotentElem.eq, hcorner]
  let p := spectralProjGt x hx t; let r := p * (1 - e)
  have hep : Commute e p := by
    rw [show p = 1 - spectralProjLe x hx t from spectralProjGt_def x hx t]
    exact (Commute.one_right e).sub_right
      (commute_spectralProjLe_of_commute hx (hex.trans hxe.symm) t)
  have h1e_sa : star (1 - e) = 1 - e := he.one_sub.isSelfAdjoint.star_eq
  have h1e_p : (1 - e) * p = r := (Commute.sub_left (Commute.one_left p) hep).eq
  have hr_eq : (1 - e) * p * (1 - e) = r := by
    rw [h1e_p, mul_assoc, he.one_sub.isIdempotentElem.eq]
  have hconj := star_left_conjugate_le_conjugate (le_spectralProjGt_mul x hx t) (1 - e)
  rw [h1e_sa, mul_smul_comm, smul_mul_assoc, hr_eq, show (1 - e) * (p * x * p) * (1 - e) = 0 by
    calc (1 - e) * (p * x * p) * (1 - e) = ((1 - e) * p) * x * p * (1 - e) := by
          simp only [mul_assoc]
      _ = p * ((1 - e) * x) * p * (1 - e) := by rw [h1e_p]; simp only [r, mul_assoc]
      _ = 0 := by rw [sub_mul, one_mul, hex, sub_self, mul_zero, zero_mul, zero_mul]] at hconj
  have htr_nonneg : 0 ≤ (t : ℂ) • r := by
    rw [Complex.coe_smul, ← hr_eq]; refine smul_nonneg ht.le ?_
    have h := star_left_conjugate_nonneg (isStarProjection_spectralProjGt x hx t).nonneg (1 - e)
    rwa [h1e_sa] at h
  have hr0 : r = 0 := by
    rw [← one_smul ℂ r, ← inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), ← smul_smul,
      le_antisymm hconj htr_nonneg, smul_zero]
  rw [StarProjection.projLe_iff, eq_comm, ← sub_eq_zero]; simpa [r, p, mul_sub] using hr0

private lemma exists_maximal_orth_proj_set {M : VonNeumannAlgebra H} (P : M → Prop)
    (hP : ∀ {p : M}, P p → IsStarProjection p) :
    ∃ S : Set M, (∀ p ∈ S, P p) ∧ (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁ * p₂ = 0) ∧
      ∀ q : M, P q → (∀ p ∈ S, p * q = 0) → q ∈ S := by
  let ℱ : Set (Set M) := {S | (∀ p ∈ S, P p) ∧ (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁ * p₂ = 0)}
  obtain ⟨S, hS_max⟩ : ∃ S, Maximal (· ∈ ℱ) S :=
    zorn_subset ℱ fun ch hch hchain ↦ ⟨⋃₀ ch, ⟨fun p ⟨T, hTc, hpT⟩ ↦ (hch hTc).1 p hpT, by
      rintro p₁ ⟨T₁, hT₁c, hp₁⟩ p₂ ⟨T₂, hT₂c, hp₂⟩ hne
      rcases hchain.total hT₁c hT₂c with h12 | h21
      · exact (hch hT₂c).2 p₁ (h12 hp₁) p₂ hp₂ hne
      · exact (hch hT₁c).2 p₁ hp₁ p₂ (h21 hp₂) hne⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  refine ⟨S, hS_max.prop.1, hS_max.prop.2, fun q hq horth ↦ ?_⟩
  have hins : insert q S ∈ ℱ := ⟨fun p hp ↦ hp.elim (fun h ↦ h ▸ hq) (hS_max.prop.1 p), by
    rintro p₁ (rfl | hp₁) p₂ (rfl | hp₂) hne
    · exact absurd rfl hne
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
        (hP (hS_max.prop.1 p₂ hp₂)) (hP hq) (horth p₂ hp₂)
    · exact horth p₁ hp₁
    · exact hS_max.prop.2 p₁ hp₁ p₂ hp₂ hne⟩
  exact (hS_max.eq_of_subset hins (Set.subset_insert q S)) ▸ Set.mem_insert q S

private lemma corner_re_le_of_projLe_le {M : VonNeumannAlgebra H} {ω : M →ₚ[ℂ] ℂ}
    {φ : NormalPositiveFunctional M} {q : M} (hq : IsStarProjection q)
    (hr_le : ∀ r : M, IsStarProjection r → StarProjection.ProjLe r q → (ω r).re ≤ (φ r).re)
    {x : M} (hx : 0 ≤ x) : (ω (q * x * q)).re ≤ (φ (q * x * q)).re := by
  let y := q * x * q
  have hy : 0 ≤ y := by simpa [hq.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hx q
  have hcorner : q * y * q = y := by
    rw [show q * (q * x * q) * q = (q * q) * x * (q * q) by simp only [mul_assoc],
      hq.isIdempotentElem.eq]
  let C := ‖(y : H →L[ℂ] H)‖ + 1; have hC : 0 < C := by positivity
  have hle : y ≤ (C : ℂ) • (1 : M) := by
    have hy_sa :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hy)).isSelfAdjoint
    have h2 : algebraMap ℝ (H →L[ℂ] H) ‖(y : H →L[ℂ] H)‖ ≤ algebraMap ℝ (H →L[ℂ] H) C := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_nonneg,
        ← sub_smul]; exact smul_nonneg (by linarith) zero_le_one
    refine Subtype.coe_le_coe.mp ((hy_sa.le_algebraMap_norm_self.trans h2).trans_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]; rfl
  refine ge_of_tendsto (by
      simpa using tendsto_const_nhds.add (((tendsto_const_nhds (x := C)).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).mul_const
          (φ q).re)) (Eventually.of_forall fun M₀ ↦ ?_)
  let N := M₀ + 1; have hN : 0 < N := Nat.succ_pos M₀
  obtain ⟨hsand_lo, hsand_hi⟩ := spectral_sandwich hy hC hle hN
  let p : ℕ → M := fun k ↦ spectralProjGt y hy ((k : ℝ) * C / N)
  have hpk_le_q (k : ℕ) (hk : k ∈ Finset.Ico 1 N) : StarProjection.ProjLe (p k) q :=
    spectralProjGt_projLe_of_corner hq hy hcorner
      (div_pos (mul_pos (Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1) hC) (Nat.cast_pos.mpr hN))
  have hhi : y ≤ ((C / N : ℝ) : ℂ) • q + ((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N, p k := by
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hconj := star_left_conjugate_le_conjugate (show y ≤ ((C / N : ℝ) : ℂ) • p 0 +
        ((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N, p k by
      simpa [p, hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 N), smul_add,
        zero_mul, zero_div] using hsand_hi) q
    rw [hq.isSelfAdjoint.star_eq, hcorner, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [(hpk_le_q k hk).mul_eq_right (isStarProjection_spectralProjGt y hy _) hq,
          (hpk_le_q k hk).mul_eq]] at hconj
    have hp0_le : q * p 0 * q ≤ q := by
      simpa [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] using
        star_left_conjugate_le_conjugate
          (sub_nonneg.mp (isStarProjection_spectralProjGt y hy _).one_sub.nonneg) q
    refine hconj.trans (add_le_add ?_ le_rfl)
    rw [Complex.coe_smul, Complex.coe_smul, ← sub_nonneg, ← smul_sub]
    exact smul_nonneg (by positivity) (sub_nonneg.mpr hp0_le)
  have hω_hi : (ω y).re ≤ (C / N) * (ω q).re + (C / N) * ∑ k ∈ Finset.Ico 1 N, (ω (p k)).re := by
    have h1 := (Complex.nonneg_iff.mp (ω.map_nonneg (sub_nonneg.mpr hhi))).1
    rwa [map_sub, map_add, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_sum, sub_nonneg] at h1
  have hpk_le : ∑ k ∈ Finset.Ico 1 N, (ω (p k)).re ≤ ∑ k ∈ Finset.Ico 1 N, (φ (p k)).re :=
    Finset.sum_le_sum fun k hk ↦
      hr_le (p k) (isStarProjection_spectralProjGt y hy _) (hpk_le_q k hk)
  have hφ_lo : (C / N) * ∑ k ∈ Finset.Ico 1 N, (φ (p k)).re ≤ (φ y).re := by
    dsimp only [p]
    have h1 := (Complex.nonneg_iff.mp (φ.apply_nonneg (sub_nonneg.mpr hsand_lo))).1
    rwa [map_sub, map_smul, map_sum, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_sum, sub_nonneg] at h1
  have hCN0 : 0 ≤ C / N := by positivity
  calc (ω y).re ≤ (C / N) * (ω q).re + (C / N) * ∑ k ∈ Finset.Ico 1 N, (ω (p k)).re := hω_hi
    _ ≤ (C / N) * (φ q).re + (C / N) * ∑ k ∈ Finset.Ico 1 N, (φ (p k)).re := add_le_add
        (mul_le_mul_of_nonneg_left (hr_le q hq (StarProjection.projLe_refl hq)) hCN0)
        (mul_le_mul_of_nonneg_left hpk_le hCN0)
    _ ≤ (C / N) * (φ q).re + (φ y).re := add_le_add le_rfl hφ_lo
    _ = (φ (q * x * q)).re + C / ((M₀ : ℝ) + 1) * (φ q).re := by dsimp [y, N]; push_cast; ring

private lemma exists_subproj_le_of_lt {M : VonNeumannAlgebra H} {ω : M →ₚ[ℂ] ℂ}
    (hω : M.IsCompletelyAdditiveOnProj ω) (φ : NormalPositiveFunctional M)
    {e : M} (he : IsStarProjection e) (hlt : (ω e).re < (φ e).re) :
    ∃ q : M, q ≠ 0 ∧ IsStarProjection q ∧ StarProjection.ProjLe q e ∧
      ∀ r : M, IsStarProjection r → StarProjection.ProjLe r q → (ω r).re ≤ (φ r).re := by
  obtain ⟨S, hS₁, hS₂, hS_max⟩ := exists_maximal_orth_proj_set
    (fun p : M ↦ p ≠ 0 ∧ IsStarProjection p ∧ StarProjection.ProjLe p e ∧ (φ p).re ≤ (ω p).re)
    fun h ↦ h.2.1
  let P := projSupFamily (Subtype.val : ↥S → M)
  have hP := isStarProjection_projSupFamily (Subtype.val : ↥S → M)
  have hPe : StarProjection.ProjLe P e :=
    projSupFamily_projLe (fun s ↦ (hS₁ s.val s.property).2.1) he (fun s ↦
        (hS₁ s.val s.property).2.2.1)
  let q := e - P; have hq : IsStarProjection q := hPe.isStarProjection_sub hP he
  have hqe : StarProjection.ProjLe q e := by
    rw [StarProjection.projLe_iff, sub_mul, he.isIdempotentElem.eq, hPe.mul_eq]
  have hpq0 (p : M) (hp : p ∈ S) : p * q = 0 := by
    have hpP : p * P = p := (projLe_projSupFamily (Subtype.val : ↥S → M)
      (fun s ↦ (hS₁ s.val s.property).2.1) ⟨p, hp⟩).mul_eq
    rw [← hpP, mul_assoc, hPe.mul_sub hP, mul_zero]
  have hφ_sum : HasSum (fun s : ↥S ↦ (φ s.val).re) (φ P).re := by
    simpa only [NormalPositiveFunctional.coe_toPositiveLinearMap] using
      IsCompletelyAdditiveOnProj.hasSum φ.isCompletelyAdditiveOnProj (Subtype.val : ↥S → M)
        (fun s ↦ (hS₁ s.val s.property).2.1)
        fun s₁ s₂ hne ↦ hS₂ s₁.val s₁.property s₂.val s₂.property (fun h ↦ hne (Subtype.ext h))
  have hω_sum := IsCompletelyAdditiveOnProj.hasSum hω (Subtype.val : ↥S → M)
    (fun s ↦ (hS₁ s.val s.property).2.1)
    fun s₁ s₂ hne ↦ hS₂ s₁.val s₁.property s₂.val s₂.property (fun h ↦ hne (Subtype.ext h))
  have hφP_le : (φ P).re ≤ (ω P).re := le_of_tendsto_of_tendsto' hφ_sum hω_sum
    fun F ↦ Finset.sum_le_sum fun s _ ↦ (hS₁ s.val s.property).2.2.2
  have hωq_lt : (ω q).re < (φ q).re := by
    have he_eq : e = P + q := ((add_comm P q).trans (sub_add_cancel e P)).symm
    have h1 : (ω e).re = (ω P).re + (ω q).re := by rw [he_eq, map_add, Complex.add_re]
    have h2 : (φ e).re = (φ P).re + (φ q).re := by rw [he_eq, map_add, Complex.add_re]
    linarith only [hlt, hφP_le, h1, h2]
  have hq_ne : q ≠ 0 := fun hq0 ↦ by rw [hq0, map_zero, Complex.zero_re] at hωq_lt; simp at hωq_lt
  refine ⟨q, hq_ne, hq, hqe, fun r hr hrq ↦ by_contra fun hnot ↦ ?_⟩
  have hlt_r : (φ r).re < (ω r).re := lt_of_not_ge hnot
  have hr_ne : r ≠ 0 := by rintro rfl; simp [map_zero] at hlt_r
  have hrS := hS_max r ⟨hr_ne, hr, hrq.trans hqe, hlt_r.le⟩ fun p hp ↦ by
    rw [← hrq.mul_eq_right hr hq, ← mul_assoc, hpq0 p hp, zero_mul]
  exact hr_ne (by simpa [hrq.mul_eq] using hpq0 r hrS)

private lemma exists_subproj_le_vectorFunctional {M : VonNeumannAlgebra H}
    {ω : M →ₚ[ℂ] ℂ} (hω : M.IsCompletelyAdditiveOnProj ω)
    {e : M} (he : IsStarProjection e) (he_pos : 0 < (ω e).re) :
    ∃ (ξ : H) (q : M), q ≠ 0 ∧ IsStarProjection q ∧ StarProjection.ProjLe q e ∧
      ∀ r : M, IsStarProjection r → StarProjection.ProjLe r q →
        (ω r).re ≤ (NormalPositiveFunctional.vectorFunctional M ξ r).re := by
  have he_ne : e ≠ 0 := by rintro rfl; simp [map_zero] at he_pos
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : H, (e : H →L[ℂ] H) ξ₀ ≠ 0 := by
    by_contra! h; exact he_ne (Subtype.ext (ContinuousLinearMap.ext h))
  let c : ℝ := Real.sqrt (((ω e).re + 1) / ‖(e : H →L[ℂ] H) ξ₀‖ ^ 2)
  have hlt : (ω e).re < (NormalPositiveFunctional.vectorFunctional M (c • ξ₀) e).re := by
    have hnorm_pos : 0 < ‖(e : H →L[ℂ] H) ξ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ₀)
    have hφe : (NormalPositiveFunctional.vectorFunctional M (c • ξ₀) e).re =
        c ^ 2 * ‖(e : H →L[ℂ] H) ξ₀‖ ^ 2 := by
      change (⟪c • ξ₀, (e : H →L[ℂ] H) (c • ξ₀)⟫_ℂ).re = _
      simp only [← Complex.coe_smul, map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ← mul_assoc]
      rw [← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul, re_inner_proj_eq_norm_sq he ξ₀]
    rw [hφe, Real.sq_sqrt (div_nonneg (by linarith) hnorm_pos.le),
      div_mul_cancel₀ _ hnorm_pos.ne']; linarith
  exact ⟨c • ξ₀, exists_subproj_le_of_lt hω _ he hlt⟩

private lemma exists_vector_eq_mul_proj_of_completelyAdditive {M : VonNeumannAlgebra H}
    {ω : M →ₚ[ℂ] ℂ} (hω : M.IsCompletelyAdditiveOnProj ω)
    {e : M} (he : IsStarProjection e) (he_pos : 0 < (ω e).re) :
    ∃ q : M, q ≠ 0 ∧ IsStarProjection q ∧ StarProjection.ProjLe q e ∧
      M.IsUltraweakContinuousFunctional (fun x : M ↦ ω (x * q)) := by
  obtain ⟨ξ, q, hq_ne, hq, hqe, hr_le⟩ := exists_subproj_le_vectorFunctional hω he he_pos
  let φ := NormalPositiveFunctional.vectorFunctional M ξ
  let ζ₀ : H := (q : H →L[ℂ] H) ξ; let D := Real.sqrt ‖ω 1‖
  have hcs (x : M) : ‖ω (x * q)‖ ≤ D * ‖(x : H →L[ℂ] H) ζ₀‖ := by
    have hqcs := PositiveLinearMap.norm_map_star_mul_sq_le ω 1 (x * q)
    simp only [star_one, one_mul, star_mul, hq.isSelfAdjoint.star_eq] at hqcs
    rw [mul_assoc q, ← mul_assoc (star x) x q, ← mul_assoc q (star x * x) q] at hqcs
    have hy_nonneg : 0 ≤ q * (star x * x) * q := by
      simpa [hq.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg (star_mul_self_nonneg x) q
    have hφ_eq : (φ (q * (star x * x) * q)).re = ‖(x : H →L[ℂ] H) ζ₀‖ ^ 2 := by
      change (⟪ξ, (q : H →L[ℂ] H) (((x : H →L[ℂ] H).adjoint * (x : H →L[ℂ] H))
        ((q : H →L[ℂ] H) ξ))⟫_ℂ).re = _
      have hq_adj : (q : H →L[ℂ] H).adjoint = (q : H →L[ℂ] H) :=
        (ContinuousLinearMap.star_eq_adjoint _).symm.trans
          (congrArg Subtype.val hq.isSelfAdjoint.star_eq)
      rw [← ContinuousLinearMap.adjoint_inner_left, hq_adj, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_to_complex,
        ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hsq : ‖ω (x * q)‖ ^ 2 ≤ (D * ‖(x : H →L[ℂ] H) ζ₀‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ← hφ_eq]
      refine hqcs.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_eq_re_of_nonneg (ω.map_nonneg hy_nonneg)]
      exact corner_re_le_of_projLe_le hq hr_le (star_mul_self_nonneg x)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  obtain ⟨η, hrep⟩ := exists_dual_rep_of_norm_le
    ({ toFun := fun x ↦ ω (x * q), map_add' := fun _ _ ↦ by simp [add_mul],
       map_smul' := fun _ _ ↦ by simp } : M →ₗ[ℂ] ℂ)
    ({ toFun := fun x ↦ (x : H →L[ℂ] H) ζ₀, map_add' := fun _ _ ↦ by simp,
       map_smul' := fun _ _ ↦ by simp } : M →ₗ[ℂ] H) D hcs
  refine ⟨q, hq_ne, hq, hqe, ((ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
    (lp.single 2 0 ζ₀) (lp.single 2 0 η)).comp
      Ultraweak.isInducing_toUltraweakCLM.continuous).congr fun x ↦ ?_⟩
  change ⟪lp.single 2 0 η,
    lp.ampliation ℕ 2 (x.toElem : H →L[ℂ] H) (lp.single 2 0 ζ₀)⟫_ℂ = ω (x.toElem * q)
  rw [lp.ampliation_single, lp.inner_single_left, lp.single_apply_self]
  exact (hrep x.toElem).symm

/-- Every positive linear functional `ω : M →ₚ[ℂ] ℂ` that is completely additive on projections
is ultraweakly ($\sigma$-weakly) continuous. -/
theorem isUltraweakContinuousFunctional_of_completelyAdditive_proj {M : VonNeumannAlgebra H}
    {ω : M →ₚ[ℂ] ℂ} (hω : M.IsCompletelyAdditiveOnProj ω) :
    M.IsUltraweakContinuousFunctional ω := by
  classical
  obtain ⟨S, hS₁, hS₂, hS_max⟩ := exists_maximal_orth_proj_set
    (fun p : M ↦ p ≠ 0 ∧ IsStarProjection p ∧
      M.IsUltraweakContinuousFunctional (fun x : M ↦ ω (x * p))) fun h ↦ h.2.1
  let P := projSupFamily (Subtype.val : ↥S → M)
  have hP := isStarProjection_projSupFamily (Subtype.val : ↥S → M)
  have hP1 : P = 1 := by
    by_contra hne
    let e := 1 - P; have he : IsStarProjection e := hP.one_sub
    have he_ne : e ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    have hpe0 (p : M) (hp : p ∈ S) : p * e = 0 := by
      have hpP : p * P = p := (projLe_projSupFamily (Subtype.val : ↥S → M)
        (fun s ↦ (hS₁ s.val s.property).2.1) ⟨p, hp⟩).mul_eq
      rw [← hpP, mul_assoc, (StarProjection.projLe_one_right P).mul_sub hP, mul_zero]
    have hinsert {q : M} (hq_ne : q ≠ 0) (hq : IsStarProjection q)
        (hqe : StarProjection.ProjLe q e)
        (hq_cont : M.IsUltraweakContinuousFunctional (fun x : M ↦ ω (x * q))) : False :=
      hq_ne (by
        have hqS := hS_max q ⟨hq_ne, hq, hq_cont⟩ fun p hp ↦ by
          rw [← hqe.mul_eq_right hq he, ← mul_assoc, hpe0 p hp, zero_mul]
        simpa [hqe.mul_eq] using hpe0 q hqS)
    rcases eq_or_lt_of_le (Complex.nonneg_iff.mp (ω.map_nonneg he.nonneg)).1 with h0 | hpos
    · have hωe0 : ω e = 0 := by rw [← eq_coe_re_of_nonneg (ω.map_nonneg he.nonneg), ← h0]; simp
      have hωxe0 (x : M) : ω (x * e) = 0 := by
        have hcs := PositiveLinearMap.norm_map_star_mul_sq_le ω 1 (x * e)
        simp only [star_one, one_mul, star_mul, he.isSelfAdjoint.star_eq, mul_assoc] at hcs
        have hle_smul : (star x * x : M) ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : M) := Subtype.coe_le_coe.mp
          ((CStarAlgebra.star_mul_le_algebraMap_norm_sq (x : H →L[ℂ] H)).trans_eq (by
            rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]; rfl))
        have hconj := star_left_conjugate_le_conjugate hle_smul e
        rw [he.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, mul_one,
          he.isIdempotentElem.eq] at hconj
        have h0_le : 0 ≤ ω (e * (star x * (x * e))) := ω.map_nonneg (by
          simpa [he.isSelfAdjoint.star_eq, mul_assoc] using
            star_left_conjugate_nonneg (star_mul_self_nonneg x) e)
        have hle_0 : ω (e * (star x * (x * e))) ≤ 0 := by
          simpa [hωe0, mul_assoc] using ω.monotone hconj
        rw [le_antisymm hle_0 h0_le, norm_zero, mul_zero] at hcs
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
      exact hinsert he_ne he (StarProjection.projLe_refl he)
        (continuous_const.congr fun x ↦ (hωxe0 x.toElem).symm)
    · obtain ⟨q, hq_ne, hq, hqe, hq_cont⟩ :=
        exists_vector_eq_mul_proj_of_completelyAdditive hω he hpos
      exact hinsert hq_ne hq hqe hq_cont
  have hsum : HasSum (fun p : ↥S ↦ (ω p.val).re) (ω 1).re := by
    simpa [P, hP1] using hω.hasSum (Subtype.val : ↥S → M) (fun s ↦ (hS₁ s.val s.property).2.1)
      fun s₁ s₂ hne ↦ hS₂ s₁.val s₁.property s₂.val s₂.property (fun h ↦ hne (Subtype.ext h))
  let ωL : M →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω
  let mulProjDual (p : M) : StrongDual ℂ M := LinearMap.mkContinuous
    { toFun := fun x ↦ ω (x * p), map_add' := fun _ _ ↦ by simp [add_mul],
      map_smul' := fun _ _ ↦ by simp } (‖ωL‖ * ‖p‖) fun x ↦
    (ωL.le_opNorm (x * p)).trans ((mul_le_mul_of_nonneg_left (norm_mul_le _ _)
      (norm_nonneg _)).trans_eq (by ring))
  let f : Finset ↥S → StrongDual ℂ M := fun F ↦ ∑ p ∈ F, mulProjDual p.val
  have hf_mem (F : Finset ↥S) :
      f F ∈ {g : StrongDual ℂ M | M.IsUltraweakContinuousFunctional g} := by
    have hcont : Continuous fun x : Ultraweak M ↦ ∑ p ∈ F, ω (x.toElem * p.val) := by
      induction F using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert p F hp ih =>
        simpa [Finset.sum_insert hp] using Continuous.fun_add (hS₁ p.val p.property).2.2 ih
    change M.IsUltraweakContinuousFunctional (f F); rw [isUltraweakContinuousFunctional_iff]
    exact hcont.congr fun x ↦ by simp [f, mulProjDual]
  have hnorm_tend : Tendsto (fun F : Finset ↥S ↦ ‖ωL - f F‖) Filter.atTop (𝓝 0) := by
    have hbound (F : Finset ↥S) :
        ‖ωL - f F‖ ≤ Real.sqrt (‖ωL‖ * ((ω 1).re - ∑ p ∈ F, (ω p.val).re)) := by
      let pF := ∑ p ∈ F, p.val
      have hpF : IsStarProjection pF := isStarProjection_finset_sum F (fun p ↦ p.val)
        (fun p _ ↦ (hS₁ p.val p.property).2.1)
        fun p₁ _ p₂ _ hne ↦ hS₂ p₁.val p₁.property p₂.val p₂.property (fun h ↦ hne (Subtype.ext h))
      have hrF : IsStarProjection (1 - pF) := hpF.one_sub
      have hre_rF : (ω (1 - pF)).re = (ω 1).re - ∑ p ∈ F, (ω p.val).re := by
        simp [pF, map_sub, map_sum, Complex.sub_re, Complex.re_sum]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hcs' := PositiveLinearMap.norm_map_mul_star_sq_le ω x (1 - pF)
      rw [hrF.isSelfAdjoint.star_eq, hrF.isIdempotentElem.eq] at hcs'
      have h1 : ‖ω (x * star x)‖ ≤ ‖ωL‖ * ‖x‖ ^ 2 := (ωL.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans_eq
          (by rw [norm_star, sq]))
      have hsq : ‖(ωL - f F) x‖ ^ 2 ≤ (Real.sqrt (‖ωL‖ * (ω (1 - pF)).re) * ‖x‖) ^ 2 := by
        rw [show (ωL - f F) x = ω (x * (1 - pF)) by
            simp [ωL, f, pF, mulProjDual, mul_sub, Finset.mul_sum, map_sum, map_sub],
          mul_pow, Real.sq_sqrt (mul_nonneg (norm_nonneg _)
            (Complex.nonneg_iff.mp (ω.map_nonneg hrF.nonneg)).1),
          ← norm_eq_re_of_nonneg (ω.map_nonneg hrF.nonneg)]
        exact hcs'.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring))
      rw [← hre_rF]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa [sub_self] using (((tendsto_const_nhds (x := (ω 1).re)).sub hsum).const_mul ‖ωL‖).sqrt
  change ωL ∈ {g : StrongDual ℂ M | M.IsUltraweakContinuousFunctional g}
  refine (isClosed_setOf_isUltraweakContinuousFunctional M).closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (hnorm_tend (Metric.ball_mem_nhds 0 hε))
  exact ⟨f F, hf_mem F, by
    simpa [dist_eq_norm, Real.norm_of_nonneg (norm_nonneg _)] using hF F le_rfl⟩

/-- A positive linear functional `ω : M →ₚ[ℂ] ℂ` on a concrete von Neumann algebra `M` is
ultraweakly ($\sigma$-weakly) continuous if and only if it is completely additive on
projections. -/
theorem isUltraweakContinuousFunctional_iff_isCompletelyAdditiveOnProj {M : VonNeumannAlgebra H}
    (ω : M →ₚ[ℂ] ℂ) :
    M.IsUltraweakContinuousFunctional ω ↔ M.IsCompletelyAdditiveOnProj ω :=
  ⟨fun h ↦ (NormalPositiveFunctional.mk ω h).isCompletelyAdditiveOnProj,
    isUltraweakContinuousFunctional_of_completelyAdditive_proj⟩

end CompletelyAdditive

end VonNeumannAlgebra
