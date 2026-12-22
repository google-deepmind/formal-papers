module

public import PaperLib.Analysis.NormedSpace.ContractiveProjection
public import PaperLib.MeasureTheory.Function.LpSmooth
public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Ando's Conditional-Expectation Theorem for Contractive Projections on `Lᵖ`

This module formalizes T. Ando's characterization (1966) of contractive linear projections fixing
the constant function `1` on finite-measure real `Lᵖ` spaces (`1 < p < ∞`, `p ≠ 2`) as conditional
expectations with respect to a sub-σ-algebra, proved unconditionally under standard Lean axioms.

## Main declarations

* `MeasureTheory.Lp.lpAdjoint`, `MeasureTheory.Lp.lpAdjoint_apply`,
  `MeasureTheory.Lp.integral_lpAdjoint_mul`, `MeasureTheory.Lp.norm_lpAdjoint_le`,
  `MeasureTheory.Lp.lpAdjoint_id`, `MeasureTheory.Lp.lpAdjoint_zero`,
  `MeasureTheory.Lp.lpAdjoint_add`, `MeasureTheory.Lp.lpAdjoint_neg`,
  `MeasureTheory.Lp.lpAdjoint_sub`, `MeasureTheory.Lp.lpAdjoint_smul`,
  `MeasureTheory.Lp.lpAdjoint_comp`, `MeasureTheory.Lp.lpAdjoint_lpAdjoint`,
  `MeasureTheory.Lp.isContractiveProjection_lpAdjoint`:
  Banach-space adjoint operator `Lp ℝ q μ →L[ℝ] Lp ℝ q μ` of a bounded linear operator on
  `Lp ℝ p μ` over a `σ`-finite measure space (`p ≠ ∞`, `[p.HolderConjugate q]`), preserving
  contractivity and idempotence.
* `MeasureTheory.Lp.integral_dualPowerMap_mul_eq_zero_of_isContractiveProjection`,
  `MeasureTheory.Lp.lpAdjoint_dualPowerMap_eq_of_mem_range`,
  `MeasureTheory.Lp.dualPowerMap_mem_range_of_lpAdjoint_eq`:
  variational semi-orthogonality and range-invariance under the Nemytskii extremal power map
  `MeasureTheory.Lp.dualPowerMap`.
* `MeasureTheory.Lp.ando_contractive_projection_eq_condExp`:
  for a finite measure `μ`, exponent `1 < p < ∞` with `p ≠ 2`, and contractive linear projection
  `Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` fixing `Lp.const p μ 1`, there exists a sub-σ-algebra `m ≤ mα`
  whose measurable sets are characterized by indicator membership in `Set.range Q`, such that
  `Q = condExpLpCLM ℝ p m μ`, `(Q f : α → ℝ) =ᵐ[μ] μ[(f : α → ℝ) | m]`, and
  `Set.range Q = (lpMeas ℝ ℝ m p μ : Set (Lp ℝ p μ))`.
* `MeasureTheory.Lp.ando_contractive_projection_witness_count_fin_two`:
  `[Nontrivial]` non-vacuity witness on `Lp ℝ 3 (Measure.count : Measure (Fin 2))`.
* `MeasureTheory.Lp.not_condExp_contractiveProjection_L2_fin_three`:
  `p = 2` sharpness witness on `Lp ℝ 2 (Measure.count : Measure (Fin 3))` showing that `p ≠ 2` is
  necessary in Ando's theorem.

## References

* Arian Bërdëllima, Gabriele Steidl, *On $α$-Firmly Nonexpansive Operators in $r$-Uniformly
  Convex Spaces*, arXiv:2104.05304 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Lp

/-! ### 1. Banach-space adjoint on `Lp` via Hölder duality -/

section LpAdjoint

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- The Banach-space adjoint `Lp ℝ q μ →L[ℝ] Lp ℝ q μ` of a bounded linear endomorphism
`Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` over a `σ`-finite measure space (`p ≠ ∞`, `[p.HolderConjugate q]`),
constructed via `dualEquivOfHolderConjugate ℝ μ q p hp_top`. -/
noncomputable def lpAdjoint (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) : Lp ℝ q μ →L[ℝ] Lp ℝ q μ :=
  have : q.HolderConjugate p := hpq.symm
  let e := dualEquivOfHolderConjugate ℝ μ q p hp_top
  LinearMap.mkContinuous
    { toFun := fun g ↦ e.symm ((e g).comp Q)
      map_add' := fun g₁ g₂ ↦ by
        simp only [map_add, ContinuousLinearMap.add_comp]
      map_smul' := fun c g ↦ by
        simp only [map_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply] }
    ‖Q‖
    fun g ↦ by
      calc ‖e.symm ((e g).comp Q)‖
          = ‖(e g).comp Q‖ := e.symm.norm_map _
        _ ≤ ‖e g‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖Q‖ * ‖g‖ := by rw [e.norm_map, mul_comm]

/-- Pointwise evaluation of `MeasureTheory.Lp.lpAdjoint` via `dualEquivOfHolderConjugate`. -/
theorem lpAdjoint_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (g : Lp ℝ q μ) :
    have : q.HolderConjugate p := hpq.symm
    lpAdjoint p q hp_top Q g =
      (dualEquivOfHolderConjugate ℝ μ q p hp_top).symm
        (((dualEquivOfHolderConjugate ℝ μ q p hp_top) g).comp Q) := by
  rfl

/-- Integral adjoint identity: `∫ lpAdjoint p q hp_top Q g * f ∂μ = ∫ g * Q f ∂μ`. -/
theorem integral_lpAdjoint_mul {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞) (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (g : Lp ℝ q μ) (f : Lp ℝ p μ) :
    ∫ x, lpAdjoint p q hp_top Q g x * f x ∂μ = ∫ x, g x * Q f x ∂μ := by
  have : q.HolderConjugate p := hpq.symm
  rw [lpAdjoint_apply, integral_dualEquivOfHolderConjugate_symm_mul,
    ContinuousLinearMap.comp_apply, dualEquivOfHolderConjugate_apply]

/-- Operator norm contractivity of the `Lᵖ` adjoint: `‖lpAdjoint p q hp_top Q‖ ≤ ‖Q‖`. -/
theorem norm_lpAdjoint_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    ‖lpAdjoint p q hp_top Q‖ ≤ ‖Q‖ := by
  have : q.HolderConjugate p := hpq.symm
  refine LinearMap.mkContinuous_norm_le _ (norm_nonneg Q) fun g ↦ ?_
  let e := dualEquivOfHolderConjugate ℝ μ q p hp_top
  calc ‖e.symm ((e g).comp Q)‖
      = ‖(e g).comp Q‖ := e.symm.norm_map _
    _ ≤ ‖e g‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖Q‖ * ‖g‖ := by rw [e.norm_map, mul_comm]

/-- The adjoint of the identity operator is the identity operator. -/
@[simp]
theorem lpAdjoint_id {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) :
    lpAdjoint p q hp_top (ContinuousLinearMap.id ℝ (Lp ℝ p μ)) =
      ContinuousLinearMap.id ℝ (Lp ℝ q μ) := by
  have : q.HolderConjugate p := hpq.symm
  ext1 g
  rw [lpAdjoint_apply, ContinuousLinearMap.comp_id, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearMap.id_apply]

/-- The adjoint of the zero operator is the zero operator. -/
@[simp]
theorem lpAdjoint_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) :
    lpAdjoint p q hp_top (0 : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) = 0 := by
  have : q.HolderConjugate p := hpq.symm
  ext1 g
  rw [lpAdjoint_apply, ContinuousLinearMap.comp_zero, map_zero, zero_apply]

/-- Adjoint distributes over addition of continuous linear operators. -/
@[simp]
theorem lpAdjoint_add {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (Q₁ Q₂ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    lpAdjoint p q hp_top (Q₁ + Q₂) = lpAdjoint p q hp_top Q₁ + lpAdjoint p q hp_top Q₂ := by
  have : q.HolderConjugate p := hpq.symm
  ext1 g
  simp only [lpAdjoint_apply, ContinuousLinearMap.comp_add, map_add, add_apply]

/-- Adjoint commutes with negation of continuous linear operators. -/
@[simp]
theorem lpAdjoint_neg {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    lpAdjoint p q hp_top (-Q) = -lpAdjoint p q hp_top Q := by
  have : q.HolderConjugate p := hpq.symm
  ext1 g
  simp only [lpAdjoint_apply, ContinuousLinearMap.comp_neg, map_neg, neg_apply]

/-- Adjoint distributes over subtraction of continuous linear operators. -/
@[simp]
theorem lpAdjoint_sub {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (Q₁ Q₂ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    lpAdjoint p q hp_top (Q₁ - Q₂) = lpAdjoint p q hp_top Q₁ - lpAdjoint p q hp_top Q₂ := by
  have : q.HolderConjugate p := hpq.symm
  ext1 g
  simp only [lpAdjoint_apply, ContinuousLinearMap.comp_sub, map_sub, sub_apply]

/-- Adjoint commutes with real scalar multiplication. -/
@[simp]
theorem lpAdjoint_smul {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (c : ℝ) (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    lpAdjoint p q hp_top (c • Q) = c • lpAdjoint p q hp_top Q := by
  have : q.HolderConjugate p := hpq.symm
  ext1 g
  simp only [lpAdjoint_apply, ContinuousLinearMap.comp_smul, map_smul, smul_apply]

/-- Adjoint reverses composition: `(Q₁ ∘ Q₂)* = Q₂* ∘ Q₁*`. -/
theorem lpAdjoint_comp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp_top : p ≠ ∞) (Q₁ Q₂ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    lpAdjoint p q hp_top (Q₁.comp Q₂) =
      (lpAdjoint p q hp_top Q₂).comp (lpAdjoint p q hp_top Q₁) := by
  have : q.HolderConjugate p := hpq.symm
  ext1 g
  simp only [lpAdjoint_apply, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_assoc]

/-- Double adjoint involution on reflexive `Lᵖ` (`1 < p < ∞`, i.e. `p ≠ ∞` and `q ≠ ∞`). -/
theorem lpAdjoint_lpAdjoint {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    have : q.HolderConjugate p := hpq.symm
    lpAdjoint q p hq_top (lpAdjoint p q hp_top Q) = Q := by
  have : q.HolderConjugate p := hpq.symm
  ext1 f
  refine Lp.ext ?_
  refine MemLp.ae_eq_of_forall_integral_mul_eq (p := q) (q := p)
    (Lp.memLp _) (Lp.memLp (Q f)) hp_top fun g ↦ ?_
  calc ∫ x, lpAdjoint q p hq_top (lpAdjoint p q hp_top Q) f x * g x ∂μ
      = ∫ x, f x * lpAdjoint p q hp_top Q g x ∂μ :=
        integral_lpAdjoint_mul (p := q) (q := p) hq_top (lpAdjoint p q hp_top Q) f g
    _ = ∫ x, lpAdjoint p q hp_top Q g x * f x ∂μ := by
        simp_rw [mul_comm]
    _ = ∫ x, g x * Q f x ∂μ :=
        integral_lpAdjoint_mul hp_top Q g f
    _ = ∫ x, Q f x * g x ∂μ := by
        simp_rw [mul_comm]

/-- The adjoint of a contractive linear projection on `Lp ℝ p μ` is a contractive linear
projection on `Lp ℝ q μ`. -/
theorem isContractiveProjection_lpAdjoint {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞) {Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hQ : NormedSpace.IsContractiveProjection Q) :
    NormedSpace.IsContractiveProjection (lpAdjoint p q hp_top Q) := by
  rw [NormedSpace.isContractiveProjection_iff]
  refine ⟨?_, (norm_lpAdjoint_le hp_top Q).trans hQ.opNorm_le_one⟩
  change (lpAdjoint p q hp_top Q).comp (lpAdjoint p q hp_top Q) = lpAdjoint p q hp_top Q
  rw [← lpAdjoint_comp, hQ.comp_self]

end LpAdjoint

/-! ### 2. Variational semi-orthogonality and range-invariance -/

section SemiOrthogonality

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Variational semi-orthogonality (`1 < p < ∞`, no `σ`-finiteness required):** for any
contractive linear projection `Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ`, `u ∈ Set.range Q`, and
`v ∈ Set.range (id - Q)`, the `Lᵖ`-gradient pairing vanishes:
`∫ x, Real.lpDualPower p.toReal (u x) * v x ∂μ = 0`. -/
theorem integral_dualPowerMap_mul_eq_zero_of_isContractiveProjection
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hQ : NormedSpace.IsContractiveProjection Q)
    {u v : Lp ℝ p μ} (hu : u ∈ Set.range Q)
    (hv : v ∈ Set.range (ContinuousLinearMap.id ℝ (Lp ℝ p μ) - Q)) :
    ∫ x, Real.lpDualPower p.toReal (u x) * v x ∂μ = 0 := by
  let q : ℝ≥0∞ := p.conjExponent
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hQu : Q u = u := by
    rcases hu with ⟨w, rfl⟩
    exact hQ.apply_idem w
  have hQv : Q v = 0 := by
    rcases hv with ⟨w, rfl⟩
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, hQ.apply_idem w, sub_self]
  let φ : ℝ → ℝ := fun t ↦ ‖u + t • v‖ ^ p.toReal / p.toReal
  have hmin : IsLocalMin φ 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change ‖u + (0 : ℝ) • v‖ ^ p.toReal / p.toReal ≤ ‖u + t • v‖ ^ p.toReal / p.toReal
    rw [zero_smul, add_zero]
    have hQ_eq : Q (u + t • v) = u := by
      rw [map_add, map_smul, hQu, hQv, smul_zero, add_zero]
    have hnorm : ‖u‖ ≤ ‖u + t • v‖ := by
      simpa only [hQ_eq] using hQ.norm_apply_le (u + t • v)
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg u) hnorm hr_pos.le) hr_pos.le
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hφ : HasDerivAt φ (powerGradCLM p q u v) 0 := by
    have hgrad : HasFDerivAt (fun w : Lp ℝ p μ ↦ ‖w‖ ^ p.toReal / p.toReal)
        (powerGradCLM p q u) (u + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hasFDerivAt_norm_rpow_div (q := q) hp1 hp_top u
    exact hgrad.comp_hasDerivAt 0 hline
  have hzero : powerGradCLM p q u v = 0 := hmin.hasDerivAt_eq_zero hφ
  rwa [powerGradCLM_apply hp_top] at hzero

/-- **Range invariance under `dualPowerMap`:** over a `σ`-finite measure space, if `1 < p < ∞`
and `u ∈ Set.range Q`, then `dualPowerMap p q u` is fixed by `lpAdjoint p q hp_top Q`. -/
theorem lpAdjoint_dualPowerMap_eq_of_mem_range [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hQ : NormedSpace.IsContractiveProjection Q)
    {u : Lp ℝ p μ} (hu : u ∈ Set.range Q) :
    lpAdjoint p q hp_top Q (dualPowerMap p q u) = dualPowerMap p q u := by
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have : q.HolderConjugate p := hpq.symm
  refine Lp.ext ?_
  refine MemLp.ae_eq_of_forall_integral_mul_eq (p := p) (q := q)
    (Lp.memLp _) (Lp.memLp _) hq_top fun f ↦ ?_
  rw [integral_lpAdjoint_mul]
  have hint_f : Integrable (fun x ↦ dualPowerMap p q u x * f x) μ :=
    (Lp.memLp (dualPowerMap p q u)).integrable_mul (Lp.memLp f)
  have hint_Qf : Integrable (fun x ↦ dualPowerMap p q u x * Q f x) μ :=
    (Lp.memLp (dualPowerMap p q u)).integrable_mul (Lp.memLp (Q f))
  have hdiff : ∫ x, dualPowerMap p q u x * (f x - Q f x) ∂μ = 0 := by
    have hcongr : (fun x ↦ dualPowerMap p q u x * (f x - Q f x)) =ᵐ[μ]
        fun x ↦ Real.lpDualPower p.toReal (u x) * (f - Q f) x := by
      filter_upwards [coeFn_dualPowerMap (q := q) hp_top u, Lp.coeFn_sub f (Q f)]
        with x hx1 hx2
      rw [hx1, hx2, Pi.sub_apply]
    rw [integral_congr_ae hcongr]
    exact integral_dualPowerMap_mul_eq_zero_of_isContractiveProjection hp1 hp_top hQ hu ⟨f, rfl⟩
  have hsub : ∫ x, dualPowerMap p q u x * (f x - Q f x) ∂μ =
      ∫ x, dualPowerMap p q u x * f x ∂μ - ∫ x, dualPowerMap p q u x * Q f x ∂μ := by
    simp_rw [mul_sub]
    exact integral_sub hint_f hint_Qf
  linarith

/-- **Dual range pull-back under `dualPowerMap`:** if `g ∈ Set.range (lpAdjoint p q hp_top Q)`,
then `dualPowerMap q p g ∈ Set.range Q`. -/
theorem dualPowerMap_mem_range_of_lpAdjoint_eq [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hQ : NormedSpace.IsContractiveProjection Q)
    {g : Lp ℝ q μ} (hg : g ∈ Set.range (lpAdjoint p q hp_top Q)) :
    dualPowerMap q p g ∈ Set.range Q := by
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have : q.HolderConjugate p := hpq.symm
  have hfix := lpAdjoint_dualPowerMap_eq_of_mem_range (p := q) (q := p) hq1 hq_top
    (isContractiveProjection_lpAdjoint hp_top hQ) hg
  rw [lpAdjoint_lpAdjoint hp_top hq_top Q] at hfix
  exact ⟨dualPowerMap q p g, hfix⟩

end SemiOrthogonality

/-! ### 3. Ando's conditional-expectation theorem (`1 < p < ∞`, `p ≠ 2`) -/

private lemma aestronglyMeasurable_real_of_Ioi {α : Type*} [m : MeasurableSpace α]
    {mα : MeasurableSpace α} (μ : @Measure α mα) (f : α → ℝ)
    (hf : ∀ c : ℝ, MeasurableSet[m] {x | c < f x}) :
    AEStronglyMeasurable[m] f μ :=
  (measurable_of_Ioi hf).stronglyMeasurable.aestronglyMeasurable

section AndoTheorem

variable {α : Type*} [mα : MeasurableSpace α] {μ : Measure α}

private lemma tendsto_Lp_of_dominated_convergence {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : ℕ → Lp ℝ p μ) (g : Lp ℝ p μ)
    (F : ℕ → α → ℝ) (G : α → ℝ)
    (hf : ∀ n, (f n : α → ℝ) =ᵐ[μ] F n) (hg : (g : α → ℝ) =ᵐ[μ] G)
    (bound : α → ℝ) (hb : MemLp bound p μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, |F n x - G x| ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) :
    Tendsto f atTop (𝓝 g) := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let H : ℕ → α → ℝ := fun n x ↦ |F n x - G x| ^ p.toReal
  have hH_ae (n : ℕ) : (fun x ↦ ‖(f n - g) x‖ ^ p.toReal) =ᵐ[μ] H n := by
    filter_upwards [Lp.coeFn_sub (f n) g, hf n, hg] with x hsub hfn hgx
    dsimp only [H]
    rw [hsub, Pi.sub_apply, hfn, hgx, Real.norm_eq_abs]
  have hH_meas (n : ℕ) : AEStronglyMeasurable (H n) μ :=
    ((Lp.memLp (f n - g)).integrable_norm_rpow hp0 hp_top).aestronglyMeasurable.congr (hH_ae n)
  have hbound_int : Integrable (fun x ↦ ‖bound x‖ ^ p.toReal) μ :=
    hb.integrable_norm_rpow hp0 hp_top
  have hH_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖H n x‖ ≤ ‖bound x‖ ^ p.toReal := by
    filter_upwards [hbound n] with x hx
    dsimp only [H]
    have hnn : 0 ≤ |F n x - G x| ^ p.toReal := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _) (hx.trans (le_abs_self _)) hr_pos.le
  have hH_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ H n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    have hsub : Tendsto (fun n ↦ F n x - G x) atTop (𝓝 0) := by
      simpa only [sub_self] using hx.sub_const (G x)
    have hc : Continuous (fun t : ℝ ↦ |t| ^ p.toReal) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hr_pos.le
    have hcomp : Tendsto (fun n ↦ |F n x - G x| ^ p.toReal) atTop (𝓝 ((0 : ℝ) ^ p.toReal)) := by
      have h0 := (hc.tendsto (0 : ℝ)).comp hsub
      rwa [Function.comp_def, abs_zero] at h0
    simpa only [H, Real.zero_rpow hr_pos.ne'] using hcomp
  have hint_lim : Tendsto (fun n ↦ ∫ x, H n x ∂μ) atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖bound x‖ ^ p.toReal) hH_meas hbound_int
      hH_bound hH_lim
  rw [integral_zero] at hint_lim
  have hnorm_pow_lim : Tendsto (fun n ↦ ‖f n - g‖ ^ p.toReal) atTop (𝓝 0) := by
    refine hint_lim.congr fun n ↦ ?_
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f n - g)]
    exact (integral_congr_ae (hH_ae n)).symm
  have hnorm_lim : Tendsto (fun n ↦ ‖f n - g‖) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p.toReal⁻¹) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (inv_pos.mpr hr_pos).le).continuousAt
    have hcomp := hcont.tendsto.comp hnorm_pow_lim
    rw [Function.comp_def, Real.zero_rpow (inv_ne_zero hr_pos.ne')] at hcomp
    refine hcomp.congr fun n ↦ ?_
    exact Real.rpow_rpow_inv (norm_nonneg _) hr_pos.ne'
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

private lemma dualPowerMap_const_one [IsFiniteMeasure μ] {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp_top : p ≠ ∞) :
    dualPowerMap p q (Lp.const p μ (1 : ℝ)) = Lp.const q μ (1 : ℝ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dualPowerMap (q := q) hp_top (Lp.const p μ (1 : ℝ)),
    Lp.coeFn_const p μ (1 : ℝ), Lp.coeFn_const q μ (1 : ℝ)] with x hx1 hx2 hx3
  simp only [hx1, hx2, hx3, Function.const_apply, Real.lpDualPower_of_pos p.toReal zero_lt_one,
    Real.one_rpow]

private lemma dualPowerMap_indicatorConstLp {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp_top : p ≠ ∞) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    dualPowerMap p q (indicatorConstLp p hs hμs (1 : ℝ)) =
      indicatorConstLp q hs hμs (1 : ℝ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dualPowerMap (q := q) hp_top (indicatorConstLp p hs hμs (1 : ℝ)),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμs) (c := (1 : ℝ))] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  by_cases hxs : x ∈ s
  · simp [hxs]
  · simp [hxs]

private lemma lt_two_of_two_lt_conj {s s' : ℝ≥0∞} [hs' : s.HolderConjugate s'] (hs2 : 2 < s) :
    s' < 2 := by
  by_contra hle
  push Not at hle
  have hs_inv : s⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.mpr hs2
  have hs'_inv : s'⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hle
  have hs'_ne_top : s'⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.HolderConjugate.ne_zero s' s)
  have hsum : s'⁻¹ + s⁻¹ < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.add_lt_add_of_le_of_lt hs'_ne_top hs'_inv hs_inv
  rw [ENNReal.inv_two_add_inv_two, hs'.symm.inv_add_inv_eq_one] at hsum
  exact lt_irrefl 1 hsum

private lemma range_mem_coe_of_two_lt [IsFiniteMeasure μ]
    {s s' : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ s')] [hconj : s.HolderConjugate s']
    (hs2 : 2 < s) (hs_top : s ≠ ∞)
    (R : Lp ℝ s μ →L[ℝ] Lp ℝ s μ) (hR : NormedSpace.IsContractiveProjection R)
    (hR1 : R (Lp.const s μ (1 : ℝ)) = Lp.const s μ (1 : ℝ))
    {u : Lp ℝ s μ} (hu : u ∈ Set.range R) :
    ((Lp.memLp u).mono_exponent ((lt_two_of_two_lt_conj (s' := s') hs2).le.trans hs2.le)).toLp
        (u : α → ℝ) ∈
      Set.range (lpAdjoint s s' hs_top R) := by
  have hs'2 : s' < 2 := lt_two_of_two_lt_conj hs2
  have hs'_le_s : s' ≤ s := hs'2.le.trans hs2.le
  have hs'0 : s' ≠ 0 := ENNReal.HolderConjugate.ne_zero s' s
  have hs'_top : s' ≠ ∞ := (hs'2.trans ENNReal.ofNat_lt_top).ne
  have hs0 : s ≠ 0 := (zero_lt_one.trans (lt_trans (by norm_num) hs2)).ne'
  have hs1 : 1 < s := (by norm_num : (1 : ℝ≥0∞) < 2).trans hs2
  have hr2 : 2 < s.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hs_top hs2
  have hr1 : 1 < s.toReal := one_lt_two.trans hr2
  have hconj_real : s.toReal.HolderConjugate s'.toReal := ENNReal.HolderConjugate.toReal hr1
  let iu : Lp ℝ s' μ := ((Lp.memLp u).mono_exponent hs'_le_s).toLp (u : α → ℝ)
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ht_pos (n : ℕ) : 0 < t n := by positivity
  have ht_le_one (n : ℕ) : t n ≤ 1 := by
    dsimp only [t]
    rw [inv_le_one_iff₀]
    right
    linarith
  let qn : ℕ → Lp ℝ s' μ := fun n ↦
    (t n)⁻¹ • (dualPowerMap s s' (Lp.const s μ (1 : ℝ) + (t n) • u) - Lp.const s' μ (1 : ℝ))
  have hconst1_range : Lp.const s' μ (1 : ℝ) ∈ Set.range (lpAdjoint s s' hs_top R) := by
    have h := lpAdjoint_dualPowerMap_eq_of_mem_range (q := s') (Q := R) hs1 hs_top hR
      ⟨Lp.const s μ (1 : ℝ), hR1⟩
    rw [dualPowerMap_const_one hs_top] at h
    exact ⟨Lp.const s' μ (1 : ℝ), h⟩
  have hqn_mem (n : ℕ) : qn n ∈ Set.range (lpAdjoint s s' hs_top R) := by
    have hsum : Lp.const s μ (1 : ℝ) + (t n) • u ∈ Set.range R := by
      rcases hu with ⟨w, rfl⟩
      refine ⟨Lp.const s μ (1 : ℝ) + (t n) • w, ?_⟩
      rw [map_add, map_smul, hR1]
    have hdual := lpAdjoint_dualPowerMap_eq_of_mem_range (q := s') (Q := R) hs1 hs_top hR hsum
    have hdual_mem : dualPowerMap s s' (Lp.const s μ (1 : ℝ) + (t n) • u) ∈
        Set.range (lpAdjoint s s' hs_top R) :=
      ⟨_, hdual⟩
    rcases hdual_mem with ⟨a, ha⟩
    rcases hconst1_range with ⟨b, hb⟩
    refine ⟨(t n)⁻¹ • (a - b), ?_⟩
    rw [map_smul, map_sub, ha, hb]
  let F : ℕ → α → ℝ := fun n x ↦ (t n)⁻¹ * (Real.lpDualPower s.toReal (1 + t n * u x) - 1)
  let G : α → ℝ := fun x ↦ (s.toReal - 1) * u x
  have hqn_ae (n : ℕ) : (qn n : α → ℝ) =ᵐ[μ] F n := by
    filter_upwards [Lp.coeFn_smul (t n)⁻¹
        (dualPowerMap s s' (Lp.const s μ (1 : ℝ) + (t n) • u) - Lp.const s' μ (1 : ℝ)),
      Lp.coeFn_sub (dualPowerMap s s' (Lp.const s μ (1 : ℝ) + (t n) • u)) (Lp.const s' μ (1 : ℝ)),
      coeFn_dualPowerMap (q := s') hs_top (Lp.const s μ (1 : ℝ) + (t n) • u),
      Lp.coeFn_add (Lp.const s μ (1 : ℝ)) ((t n) • u),
      Lp.coeFn_const s μ (1 : ℝ), Lp.coeFn_smul (t n) u,
      Lp.coeFn_const s' μ (1 : ℝ)] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4, Pi.add_apply, h5,
      Function.const_apply, h6, Pi.smul_apply, smul_eq_mul, h7, Function.const_apply]
  have hG_ae : (((s.toReal - 1) • iu : Lp ℝ s' μ) : α → ℝ) =ᵐ[μ] G := by
    filter_upwards [Lp.coeFn_smul (s.toReal - 1) iu,
      ((Lp.memLp u).mono_exponent hs'_le_s).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  let bound : α → ℝ := fun x ↦ 2 * (s.toReal - 1) * (2 + |u x|) ^ (s.toReal - 1)
  have hbound_mem : MemLp bound s' μ := by
    have hbase : MemLp (fun x ↦ 2 + |u x|) s μ := (memLp_const (2 : ℝ)).add (Lp.memLp u).norm
    have hpow : MemLp (fun x ↦ Real.lpDualPower s.toReal (2 + |u x|)) s' μ :=
      hbase.lpDualPower hs_top
    have heq : (fun x ↦ Real.lpDualPower s.toReal (2 + |u x|)) =
        fun x ↦ (2 + |u x|) ^ (s.toReal - 1) := by
      ext x
      exact Real.lpDualPower_of_pos _ (by positivity)
    rw [heq] at hpow
    simpa only [bound, mul_assoc] using hpow.const_mul (2 * (s.toReal - 1))
  have hbound_le (n : ℕ) : ∀ᵐ x ∂μ, |F n x - G x| ≤ bound x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hsub1 : Real.lpDualPower s.toReal (1 + t n * u x) - 1 =
        Real.lpDualPower s.toReal (1 + t n * u x) - Real.lpDualPower s.toReal 1 := by
      rw [Real.lpDualPower_of_pos _ zero_lt_one, Real.one_rpow]
    have hF_le : |F n x| ≤ (s.toReal - 1) * (2 + |u x|) ^ (s.toReal - 1) := by
      dsimp only [F]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (ht_pos n)), hsub1]
      have hloc := Real.abs_lpDualPower_sub_le_of_two_le hr2.le (1 + t n * u x) 1
      have harg : |(1 + t n * u x) - 1| = t n * |u x| := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (ht_pos n)]
      rw [harg] at hloc
      have h1 : |1 + t n * u x| + |1| ≤ 2 + |u x| := by
        have htri : |1 + t n * u x| ≤ 1 + t n * |u x| := by
          calc |1 + t n * u x| ≤ |1| + |t n * u x| := abs_add_le _ _
            _ = 1 + t n * |u x| := by rw [abs_one, abs_mul, abs_of_pos (ht_pos n)]
        have htu : t n * |u x| ≤ 1 * |u x| :=
          mul_le_mul_of_nonneg_right (ht_le_one n) (abs_nonneg _)
        rw [abs_one]
        linarith
      have h2 : |u x| ≤ 2 + |u x| := by linarith
      have hnonneg : 0 ≤ |1 + t n * u x| + |1| := by positivity
      have hpow_le : (|1 + t n * u x| + |1|) ^ (s.toReal - 2) ≤ (2 + |u x|) ^ (s.toReal - 2) :=
        Real.rpow_le_rpow hnonneg h1 (sub_nonneg.mpr hr2.le)
      calc (t n)⁻¹ * |Real.lpDualPower s.toReal (1 + t n * u x) - Real.lpDualPower s.toReal 1|
          ≤ (t n)⁻¹ * ((s.toReal - 1) * (|1 + t n * u x| + |1|) ^ (s.toReal - 2) *
              (t n * |u x|)) := by
            gcongr
        _ = (s.toReal - 1) * (|1 + t n * u x| + |1|) ^ (s.toReal - 2) * |u x| := by
            field_simp [(ht_pos n).ne']
        _ ≤ (s.toReal - 1) * (2 + |u x|) ^ (s.toReal - 2) * (2 + |u x|) := by
            have hs1_nn : 0 ≤ s.toReal - 1 := by linarith
            gcongr
        _ = (s.toReal - 1) * (2 + |u x|) ^ (s.toReal - 1) := by
            rw [mul_assoc, ← Real.rpow_add_one (by positivity : (2 + |u x|) ≠ 0)]
            ring_nf
    have hG_le : |G x| ≤ (s.toReal - 1) * (2 + |u x|) ^ (s.toReal - 1) := by
      dsimp only [G]
      rw [abs_mul, abs_of_pos (sub_pos.mpr hr1)]
      have hpow_ge : 2 + |u x| ≤ (2 + |u x|) ^ (s.toReal - 1) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by linarith [abs_nonneg (u x)] : (1 : ℝ) ≤ 2 + |u x|) (by linarith : 1 ≤ s.toReal - 1)
      exact mul_le_mul_of_nonneg_left ((by linarith : |u x| ≤ 2 + |u x|).trans hpow_ge)
        (sub_pos.mpr hr1).le
    calc |F n x - G x| ≤ |F n x| + |G x| := abs_sub _ _
      _ ≤ (s.toReal - 1) * (2 + |u x|) ^ (s.toReal - 1) +
            (s.toReal - 1) * (2 + |u x|) ^ (s.toReal - 1) := add_le_add hF_le hG_le
      _ = bound x := by dsimp only [bound]; ring
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    let φ : ℝ → ℝ := fun τ ↦ Real.lpDualPower s.toReal (1 + τ * u x)
    have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + τ * u x) (u x) 0 := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (u x)).const_add 1
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (s.toReal - 1))
        ((s.toReal - 1) * (1 : ℝ) ^ (s.toReal - 1 - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have hpow' : HasDerivAt (fun y : ℝ ↦ y ^ (s.toReal - 1))
        ((s.toReal - 1) * (1 : ℝ) ^ (s.toReal - 1 - 1)) (1 + (0 : ℝ) * u x) := by
      simpa only [zero_mul, add_zero] using hpow
    have hcomp : HasDerivAt (fun τ : ℝ ↦ (1 + τ * u x) ^ (s.toReal - 1)) (G x) 0 := by
      have hc : HasDerivAt ((fun y : ℝ ↦ y ^ (s.toReal - 1)) ∘ fun τ : ℝ ↦ 1 + τ * u x)
          ((s.toReal - 1) * (1 : ℝ) ^ (s.toReal - 1 - 1) * u x) 0 := hpow'.comp 0 hlin
      rw [Real.one_rpow, mul_one] at hc
      exact hc
    have hev : φ =ᶠ[𝓝 0] fun τ : ℝ ↦ (1 + τ * u x) ^ (s.toReal - 1) := by
      have hcont : Continuous (fun τ : ℝ ↦ 1 + τ * u x) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hpos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u x := by
        have h1 : ∀ᶠ y in 𝓝 (1 : ℝ), (0 : ℝ) < y := lt_mem_nhds zero_lt_one
        have h1' : ∀ᶠ y in 𝓝 (1 + (0 : ℝ) * u x), (0 : ℝ) < y := by
          simpa only [zero_mul, add_zero] using h1
        exact (hcont.tendsto 0).eventually h1'
      filter_upwards [hpos] with τ hτ
      exact Real.lpDualPower_of_pos _ hτ
    have hφ : HasDerivAt φ (G x) 0 := hcomp.congr_of_eventuallyEq hev
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ
    have ht_lim : Tendsto t atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Filter.Eventually.of_forall fun n ↦ (ht_pos n).ne')
    have hres := hslope.comp ht_lim
    refine hres.congr fun n ↦ ?_
    dsimp only [Function.comp_def, φ, F]
    rw [zero_add, zero_mul, add_zero, Real.lpDualPower_of_pos _ zero_lt_one, Real.one_rpow,
      smul_eq_mul]
  have hconv : Tendsto qn atTop (𝓝 ((s.toReal - 1) • iu)) :=
    tendsto_Lp_of_dominated_convergence hs'0 hs'_top qn ((s.toReal - 1) • iu) F G hqn_ae hG_ae
      bound hbound_mem hbound_le hlim
  have hclosed : IsClosed (Set.range (lpAdjoint s s' hs_top R)) :=
    (isContractiveProjection_lpAdjoint hs_top hR).isClosed_range
  have hsmul_mem : (s.toReal - 1) • iu ∈ Set.range (lpAdjoint s s' hs_top R) :=
    hclosed.mem_of_tendsto hconv (Filter.Eventually.of_forall hqn_mem)
  rcases hsmul_mem with ⟨w, hw⟩
  refine ⟨(s.toReal - 1)⁻¹ • w, ?_⟩
  rw [map_smul, hw, smul_smul, inv_mul_cancel₀ (sub_pos.mpr hr1).ne', one_smul]

private noncomputable def iterDualPower (p : ℝ) : ℕ → ℝ → ℝ
  | 0, y => y
  | k + 1, y => Real.lpDualPower p (iterDualPower p k y)

private lemma iterDualPower_zero (p : ℝ) (k : ℕ) : iterDualPower p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterDualPower, ih, Real.lpDualPower_zero]

private lemma iterDualPower_neg (p : ℝ) (k : ℕ) (y : ℝ) :
    iterDualPower p k (-y) = -iterDualPower p k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterDualPower, ih, Real.lpDualPower_neg]; rfl

private lemma iterDualPower_of_pos (p : ℝ) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    iterDualPower p k y = y ^ ((p - 1) ^ k) := by
  induction k with
  | zero => simp [iterDualPower]
  | succ k ih =>
      rw [iterDualPower, ih, Real.lpDualPower_of_pos p (Real.rpow_pos_of_pos hy _),
        ← Real.rpow_mul hy.le, pow_succ]

private lemma tendsto_iterDualPower_sign {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (y : ℝ) :
    Tendsto (fun k ↦ iterDualPower p k y) atTop (𝓝 (Real.sign y)) := by
  have hα0 : 0 ≤ p - 1 := (sub_pos.mpr hp1).le
  have hα1 : p - 1 < 1 := by linarith
  have hpow0 : Tendsto (fun k : ℕ ↦ (p - 1) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hy]
    have hcont : ContinuousAt (fun t : ℝ ↦ -((-y) ^ t)) 0 :=
      (continuousAt_const.rpow continuousAt_id (Or.inl (neg_pos.mpr hy).ne')).neg
    have hlim := hcont.tendsto.comp hpow0
    rw [Function.comp_def, Real.rpow_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    have h_eq : iterDualPower p k y = -iterDualPower p k (-y) := by
      rw [← iterDualPower_neg, neg_neg]
    rw [h_eq, iterDualPower_of_pos p k (neg_pos.mpr hy)]
  · rw [Real.sign_zero]
    simp only [iterDualPower_zero, tendsto_const_nhds_iff]
  · rw [Real.sign_of_pos hy]
    have hcont : ContinuousAt (fun t : ℝ ↦ y ^ t) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl hy.ne')
    have hlim := hcont.tendsto.comp hpow0
    rw [Function.comp_def, Real.rpow_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    exact (iterDualPower_of_pos p k hy).symm

private lemma abs_iterDualPower_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (k : ℕ) (y : ℝ) :
    |iterDualPower p k y| ≤ 1 + |y| := by
  have hα0 : 0 ≤ p - 1 := (sub_pos.mpr hp1).le
  have hα1 : p - 1 ≤ 1 := by linarith
  have hpow0 : 0 ≤ (p - 1) ^ k := pow_nonneg hα0 k
  have hpow1 : (p - 1) ^ k ≤ 1 := pow_le_one₀ hα0 hα1
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hpos : 0 < -y := neg_pos.mpr hy
    have h_eq : iterDualPower p k y = -iterDualPower p k (-y) := by
      rw [← iterDualPower_neg, neg_neg]
    rw [h_eq, abs_neg, iterDualPower_of_pos p k hpos,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_neg hy]
    rcases le_or_gt (-y) 1 with hle | hlt
    · exact (Real.rpow_le_one hpos.le hle hpow0).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hlt.le hpow1).trans (by rw [Real.rpow_one]; linarith)
  · rw [iterDualPower_zero, abs_zero]
    positivity
  · rw [iterDualPower_of_pos p k hy, abs_of_pos (Real.rpow_pos_of_pos hy _), abs_of_pos hy]
    rcases le_or_gt y 1 with hle | hlt
    · exact (Real.rpow_le_one hy.le hle hpow0).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hlt.le hpow1).trans (by rw [Real.rpow_one]; linarith)

private lemma measurable_real_sign : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r; rfl
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma memLp_sign_comp [IsFiniteMeasure μ] {p : ℝ≥0∞} (f : α → ℝ) (hf : MemLp f p μ) :
    MemLp (fun x ↦ Real.sign (f x)) p μ := by
  have hae : AEStronglyMeasurable (fun x ↦ Real.sign (f x)) μ :=
    (measurable_real_sign.comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine MemLp.of_bound hae 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases Real.sign_apply_eq (f x) with h | h | h <;> rw [h] <;> norm_num

private lemma measurableSet_gt_const {p : ℝ≥0∞} (u : Lp ℝ p μ) (c : ℝ) :
    MeasurableSet {x | c < (u : α → ℝ) x} :=
  measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable

private lemma range_sign_of_two_lt [IsFiniteMeasure μ]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs2 : 2 < s) (hs_top : s ≠ ∞)
    (R : Lp ℝ s μ →L[ℝ] Lp ℝ s μ) (hR : NormedSpace.IsContractiveProjection R)
    (hR1 : R (Lp.const s μ (1 : ℝ)) = Lp.const s μ (1 : ℝ))
    {u : Lp ℝ s μ} (hu : u ∈ Set.range R) :
    (memLp_sign_comp (u : α → ℝ) (Lp.memLp u)).toLp (fun x ↦ Real.sign (u x)) ∈ Set.range R := by
  let s' := s.conjExponent
  have hconj : s.HolderConjugate s' := ENNReal.HolderConjugate.conjExponent Fact.out
  have hs'1 : Fact (1 ≤ s') := ⟨ENNReal.HolderConjugate.one_le s' s⟩
  have hs'2 : s' < 2 := lt_two_of_two_lt_conj hs2
  have hs'_le_s : s' ≤ s := hs'2.le.trans hs2.le
  have hs'0 : s' ≠ 0 := ENNReal.HolderConjugate.ne_zero s' s
  have hs'_top : s' ≠ ∞ := (hs'2.trans ENNReal.ofNat_lt_top).ne
  have hs0 : s ≠ 0 := (zero_lt_one.trans (lt_trans (by norm_num) hs2)).ne'
  have hs1 : 1 < s := (by norm_num : (1 : ℝ≥0∞) < 2).trans hs2
  have hs'1_lt : 1 < s' := (ENNReal.HolderConjugate.lt_top_iff_one_lt s s').1 hs_top.lt_top
  have hr'_gt1 : 1 < s'.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hs'_top hs'1_lt
  have hr'_lt2 : s'.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hs'2
  let step : Lp ℝ s μ → Lp ℝ s μ := fun w ↦
    dualPowerMap s' s (((Lp.memLp w).mono_exponent hs'_le_s).toLp (w : α → ℝ))
  have hstep_mem {w : Lp ℝ s μ} (hw : w ∈ Set.range R) : step w ∈ Set.range R := by
    have hmem_adj := range_mem_coe_of_two_lt (s' := s') hs2 hs_top R hR hR1 hw
    exact dualPowerMap_mem_range_of_lpAdjoint_eq hs1 hs_top hR hmem_adj
  let useq : ℕ → Lp ℝ s μ := Nat.rec u (fun _ w ↦ step w)
  have huseq_mem (k : ℕ) : useq k ∈ Set.range R := by
    induction k with
    | zero => exact hu
    | succ k ih => exact hstep_mem ih
  have huseq_ae (k : ℕ) : (useq k : α → ℝ) =ᵐ[μ] fun x ↦ iterDualPower s'.toReal k (u x) := by
    induction k with
    | zero => exact Filter.EventuallyEq.rfl
    | succ k ih =>
        dsimp only [useq, step]
        filter_upwards [coeFn_dualPowerMap (p := s') (q := s) hs'_top
            (((Lp.memLp (useq k)).mono_exponent hs'_le_s).toLp (useq k : α → ℝ)),
          ((Lp.memLp (useq k)).mono_exponent hs'_le_s).coeFn_toLp, ih] with x h1 h2 h3
        rw [h1, h2, h3, iterDualPower]
  let sig_u : Lp ℝ s μ := (memLp_sign_comp (u : α → ℝ) (Lp.memLp u)).toLp
    (fun x ↦ Real.sign (u x))
  have hbound_mem : MemLp (fun x ↦ 2 + |u x|) s μ := (memLp_const (2 : ℝ)).add (Lp.memLp u).norm
  have hbound_le (k : ℕ) :
      ∀ᵐ x ∂μ, |iterDualPower s'.toReal k (u x) - Real.sign (u x)| ≤ 2 + |u x| := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have h1 := abs_iterDualPower_le hr'_gt1 hr'_lt2 k (u x)
    have h2 : |Real.sign (u x)| ≤ 1 := by
      rcases Real.sign_apply_eq (u x) with h | h | h <;> rw [h] <;> norm_num
    calc |iterDualPower s'.toReal k (u x) - Real.sign (u x)|
        ≤ |iterDualPower s'.toReal k (u x)| + |Real.sign (u x)| := abs_sub _ _
      _ ≤ (1 + |u x|) + 1 := add_le_add h1 h2
      _ = 2 + |u x| := by ring
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ iterDualPower s'.toReal k (u x)) atTop
      (𝓝 (Real.sign (u x))) :=
    Filter.Eventually.of_forall fun x ↦ tendsto_iterDualPower_sign hr'_gt1 hr'_lt2 (u x)
  have hconv : Tendsto useq atTop (𝓝 sig_u) :=
    tendsto_Lp_of_dominated_convergence hs0 hs_top useq sig_u
      (fun k x ↦ iterDualPower s'.toReal k (u x)) (fun x ↦ Real.sign (u x))
      huseq_ae (memLp_sign_comp (u : α → ℝ) (Lp.memLp u)).coeFn_toLp
      (fun x ↦ 2 + |u x|) hbound_mem hbound_le hlim
  exact hR.isClosed_range.mem_of_tendsto hconv (Filter.Eventually.of_forall huseq_mem)

private lemma range_indicatorConstLp_of_two_lt [IsFiniteMeasure μ]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs2 : 2 < s) (hs_top : s ≠ ∞)
    (R : Lp ℝ s μ →L[ℝ] Lp ℝ s μ) (hR : NormedSpace.IsContractiveProjection R)
    (hR1 : R (Lp.const s μ (1 : ℝ)) = Lp.const s μ (1 : ℝ))
    {u : Lp ℝ s μ} (hu : u ∈ Set.range R) (c : ℝ) :
    indicatorConstLp s (measurableSet_gt_const u c) (measure_ne_top μ _) (1 : ℝ) ∈ Set.range R := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans (lt_trans (by norm_num) hs2)).ne'
  let v : ℕ → Lp ℝ s μ := fun n ↦ u - (c + ((n : ℝ) + 1)⁻¹) • Lp.const s μ (1 : ℝ)
  have hv_mem (n : ℕ) : v n ∈ Set.range R := by
    rcases hu with ⟨w, rfl⟩
    refine ⟨w - (c + ((n : ℝ) + 1)⁻¹) • Lp.const s μ (1 : ℝ), ?_⟩
    rw [map_sub, map_smul, hR1]
  let w : ℕ → Lp ℝ s μ := fun n ↦
    (2 : ℝ)⁻¹ • (Lp.const s μ (1 : ℝ) +
      (memLp_sign_comp (v n : α → ℝ) (Lp.memLp (v n))).toLp (fun x ↦ Real.sign (v n x)))
  have hw_mem (n : ℕ) : w n ∈ Set.range R := by
    have hsig := range_sign_of_two_lt hs2 hs_top R hR hR1 (hv_mem n)
    rcases hsig with ⟨a, ha⟩
    refine ⟨(2 : ℝ)⁻¹ • (Lp.const s μ (1 : ℝ) + a), ?_⟩
    rw [map_smul, map_add, hR1, ha]
  let F : ℕ → α → ℝ := fun n x ↦
    (2 : ℝ)⁻¹ * (1 + Real.sign (u x - (c + ((n : ℝ) + 1)⁻¹)))
  let A : Set α := {x | c < (u : α → ℝ) x}
  have hA : MeasurableSet A := measurableSet_gt_const u c
  let G : α → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hw_ae (n : ℕ) : (w n : α → ℝ) =ᵐ[μ] F n := by
    let sv : Lp ℝ s μ :=
      (memLp_sign_comp (v n : α → ℝ) (Lp.memLp (v n))).toLp (fun x ↦ Real.sign (v n x))
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (Lp.const s μ (1 : ℝ) + sv),
      Lp.coeFn_add (Lp.const s μ (1 : ℝ)) sv, Lp.coeFn_const s μ (1 : ℝ),
      (memLp_sign_comp (v n : α → ℝ) (Lp.memLp (v n))).coeFn_toLp,
      Lp.coeFn_sub u ((c + ((n : ℝ) + 1)⁻¹) • Lp.const s μ (1 : ℝ)),
      Lp.coeFn_smul (c + ((n : ℝ) + 1)⁻¹) (Lp.const s μ (1 : ℝ)),
      Lp.coeFn_const s μ (1 : ℝ)] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Function.const_apply, h4, h5,
      Pi.sub_apply, h6, Pi.smul_apply, smul_eq_mul, h7, Function.const_apply, mul_one]
  have hbound_le (n : ℕ) : ∀ᵐ x ∂μ, |F n x - G x| ≤ 2 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hF_le : |F n x| ≤ 1 := by
      dsimp only [F]
      have hsig : |Real.sign (u x - (c + ((n : ℝ) + 1)⁻¹))| ≤ 1 := by
        rcases Real.sign_apply_eq (u x - (c + ((n : ℝ) + 1)⁻¹)) with h | h | h <;>
          rw [h] <;> norm_num
      have htri : |1 + Real.sign (u x - (c + ((n : ℝ) + 1)⁻¹))| ≤ 2 := by
        calc |1 + Real.sign _| ≤ |1| + |Real.sign _| := abs_add_le _ _
          _ ≤ 1 + 1 := by rw [abs_one]; linarith
          _ = 2 := by norm_num
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      linarith
    have hG_le : |G x| ≤ 1 := by
      dsimp only [G]
      by_cases hx : x ∈ A <;> simp [hx]
    calc |F n x - G x| ≤ |F n x| + |G x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hF_le hG_le
      _ = 2 := by norm_num
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (G x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : c < u x
    · have hG : G x = 1 := Set.indicator_of_mem hx _
      rw [hG]
      have hdiff : 0 < u x - c := sub_pos.mpr hx
      have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hev : ∀ᶠ (n : ℕ) in atTop, ((n : ℝ) + 1)⁻¹ < u x - c :=
        ht0.eventually (gt_mem_nhds hdiff)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      dsimp only [F]
      have hpos : 0 < u x - (c + ((n : ℝ) + 1)⁻¹) := by linarith
      rw [Real.sign_of_pos hpos]
      norm_num
    · have hG : G x = 0 := Set.indicator_of_notMem hx _
      rw [hG]
      have hle : u x ≤ c := not_lt.mp hx
      have hconst : (fun n ↦ F n x) = fun _ ↦ 0 := by
        ext n
        dsimp only [F]
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
        have hneg : u x - (c + ((n : ℝ) + 1)⁻¹) < 0 := by linarith
        rw [Real.sign_of_neg hneg]
        norm_num
      rw [hconst]
      exact tendsto_const_nhds
  have hconv : Tendsto w atTop (𝓝 (indicatorConstLp s hA (measure_ne_top μ A) (1 : ℝ))) :=
    tendsto_Lp_of_dominated_convergence hs0 hs_top w
      (indicatorConstLp s hA (measure_ne_top μ A) (1 : ℝ)) F G hw_ae indicatorConstLp_coeFn
      (fun _ ↦ 2) (memLp_const (2 : ℝ)) hbound_le hlim
  exact hR.isClosed_range.mem_of_tendsto hconv (Filter.Eventually.of_forall hw_mem)

private lemma range_indicatorConstLp [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (hQ : NormedSpace.IsContractiveProjection Q)
    (hQ1 : Q (Lp.const p μ (1 : ℝ)) = Lp.const p μ (1 : ℝ))
    {u : Lp ℝ p μ} (hu : u ∈ Set.range Q) (c : ℝ) :
    indicatorConstLp p (measurableSet_gt_const u c) (measure_ne_top μ _) (1 : ℝ) ∈ Set.range Q := by
  rcases lt_or_gt_of_ne hp2 with hp_lt2 | hp_gt2
  · let q := p.conjExponent
    have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
    have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
    have hq2 : 2 < q := by
      by_contra hle
      push Not at hle
      have hp_inv : (2 : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.mpr hp_lt2
      have hq_inv : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.mpr hle
      have hsum : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ < p⁻¹ + q⁻¹ :=
        ENNReal.add_lt_add_of_lt_of_le (by norm_num) hp_inv hq_inv
      rw [ENNReal.inv_two_add_inv_two, hconj.inv_add_inv_eq_one] at hsum
      exact lt_irrefl 1 hsum
    let Qs := lpAdjoint p q hp_top Q
    have hQs : NormedSpace.IsContractiveProjection Qs := isContractiveProjection_lpAdjoint hp_top hQ
    have hQs1 : Qs (Lp.const q μ (1 : ℝ)) = Lp.const q μ (1 : ℝ) := by
      have h := lpAdjoint_dualPowerMap_eq_of_mem_range (q := q) hp1 hp_top hQ
        ⟨Lp.const p μ (1 : ℝ), hQ1⟩
      rwa [dualPowerMap_const_one hp_top] at h
    let w : Lp ℝ q μ := dualPowerMap p q u
    have hw_mem : w ∈ Set.range Qs :=
      ⟨w, lpAdjoint_dualPowerMap_eq_of_mem_range hp1 hp_top hQ hu⟩
    let d : ℝ := Real.lpDualPower p.toReal c
    have hind_w := range_indicatorConstLp_of_two_lt hq2 hq_top Qs hQs hQs1 hw_mem d
    have hr1 : 1 < p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp1
    have hset_ae :
        {x | c < (u : α → ℝ) x} =ᵐ[μ] {x | d < (w : α → ℝ) x} := by
      filter_upwards [coeFn_dualPowerMap (q := q) hp_top u] with x hx
      dsimp only [Set.mem_ofPred_eq, d]
      rw [hx]
      exact (Real.strictMono_lpDualPower hr1).lt_iff_lt.symm
    have hAu : MeasurableSet {x | c < (u : α → ℝ) x} := measurableSet_gt_const u c
    have hAw : MeasurableSet {x | d < (w : α → ℝ) x} := measurableSet_gt_const w d
    have hind_eq :
        indicatorConstLp q hAu (measure_ne_top μ _) (1 : ℝ) =
          indicatorConstLp q hAw (measure_ne_top μ _) (1 : ℝ) :=
      (indicatorConstLp_inj hAu (measure_ne_top μ _) hAw (measure_ne_top μ _) one_ne_zero).mpr
        hset_ae
    have hind_q_mem : indicatorConstLp q hAu (measure_ne_top μ _) (1 : ℝ) ∈ Set.range Qs := by
      rwa [hind_eq]
    have hback := dualPowerMap_mem_range_of_lpAdjoint_eq hp1 hp_top hQ hind_q_mem
    have : q.HolderConjugate p := hconj.symm
    rwa [dualPowerMap_indicatorConstLp hq_top] at hback
  · exact range_indicatorConstLp_of_two_lt hp_gt2 hp_top Q hQ hQ1 hu c

@[instance_reducible]
private noncomputable def andoMeasurableSpace [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (hQ : NormedSpace.IsContractiveProjection Q)
    (hQ1 : Q (Lp.const p μ (1 : ℝ)) = Lp.const p μ (1 : ℝ))
    (h_thresh : ∀ {u : Lp ℝ p μ}, u ∈ Set.range Q → ∀ c : ℝ,
      indicatorConstLp p (measurableSet_gt_const u c) (measure_ne_top μ _) (1 : ℝ) ∈ Set.range Q) :
    MeasurableSpace α where
  MeasurableSet' s :=
    ∃ hs : MeasurableSet[mα] s,
      indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) ∈ Set.range Q
  measurableSet_empty := ⟨MeasurableSet.empty, by
    rw [indicatorConstLp_empty]
    exact ⟨0, map_zero Q⟩⟩
  measurableSet_compl := by
    rintro s ⟨hs, hmem⟩
    refine ⟨hs.compl, ?_⟩
    have heq : indicatorConstLp p hs.compl (measure_ne_top μ sᶜ) (1 : ℝ) =
        Lp.const p μ (1 : ℝ) - indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) := by
      refine Lp.ext ?_
      filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs.compl)
          (hμs := measure_ne_top μ sᶜ) (c := (1 : ℝ)),
        Lp.coeFn_sub (Lp.const p μ (1 : ℝ)) (indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)),
        Lp.coeFn_const p μ (1 : ℝ),
        indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s) (c := (1 : ℝ))]
        with x hx1 hx2 hx3 hx4
      rw [hx1, hx2, Pi.sub_apply, hx3, Function.const_apply, hx4]
      by_cases hxs : x ∈ s <;> simp [hxs]
    rw [heq]
    rcases hmem with ⟨a, ha⟩
    exact ⟨Lp.const p μ (1 : ℝ) - a, by rw [map_sub, hQ1, ha]⟩
  measurableSet_iUnion := by
    intro f hf
    have hf_m : ∀ n, MeasurableSet[mα] (f n) := fun n ↦ (hf n).1
    have h_inter : ∀ {a b : Set α} (ha : MeasurableSet[mα] a) (hb : MeasurableSet[mα] b),
        indicatorConstLp p ha (measure_ne_top μ a) (1 : ℝ) ∈ Set.range Q →
        indicatorConstLp p hb (measure_ne_top μ b) (1 : ℝ) ∈ Set.range Q →
        indicatorConstLp p (ha.inter hb) (measure_ne_top μ (a ∩ b)) (1 : ℝ) ∈ Set.range Q := by
      intro a b ha hb hma hmb
      let u := indicatorConstLp p ha (measure_ne_top μ a) (1 : ℝ) +
        indicatorConstLp p hb (measure_ne_top μ b) (1 : ℝ)
      have hu : u ∈ Set.range Q := by
        rcases hma with ⟨x, hx⟩
        rcases hmb with ⟨y, hy⟩
        exact ⟨x + y, by rw [map_add, hx, hy]⟩
      have hth := h_thresh hu (3 / 2 : ℝ)
      have hset_ae :
          a ∩ b =ᵐ[μ] {x | (3 / 2 : ℝ) < (u : α → ℝ) x} := by
        filter_upwards [Lp.coeFn_add (indicatorConstLp p ha (measure_ne_top μ a) (1 : ℝ))
            (indicatorConstLp p hb (measure_ne_top μ b) (1 : ℝ)),
          indicatorConstLp_coeFn (p := p) (hs := ha) (hμs := measure_ne_top μ a) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := p) (hs := hb) (hμs := measure_ne_top μ b) (c := (1 : ℝ))]
          with x hadd hxa hxb
        rw [hadd, Pi.add_apply, hxa, hxb]
        by_cases ha_x : x ∈ a <;> by_cases hb_x : x ∈ b <;> simp [ha_x, hb_x] <;> norm_num
      have hind_eq := (indicatorConstLp_inj (p := p) (ha.inter hb) (measure_ne_top μ (a ∩ b))
        (measurableSet_gt_const u (3 / 2 : ℝ)) (measure_ne_top μ _)
        (one_ne_zero : (1 : ℝ) ≠ 0)).mpr hset_ae
      rwa [hind_eq]
    have h_union : ∀ {a b : Set α} (ha : MeasurableSet[mα] a) (hb : MeasurableSet[mα] b),
        indicatorConstLp p ha (measure_ne_top μ a) (1 : ℝ) ∈ Set.range Q →
        indicatorConstLp p hb (measure_ne_top μ b) (1 : ℝ) ∈ Set.range Q →
        indicatorConstLp p (ha.union hb) (measure_ne_top μ (a ∪ b)) (1 : ℝ) ∈ Set.range Q := by
      intro a b ha hb hma hmb
      have hcompl {s : Set α} (hs : MeasurableSet[mα] s)
          (hm : indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) ∈ Set.range Q) :
          indicatorConstLp p hs.compl (measure_ne_top μ sᶜ) (1 : ℝ) ∈ Set.range Q := by
        have heq : indicatorConstLp p hs.compl (measure_ne_top μ sᶜ) (1 : ℝ) =
            Lp.const p μ (1 : ℝ) - indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) := by
          refine Lp.ext ?_
          filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs.compl)
              (hμs := measure_ne_top μ sᶜ) (c := (1 : ℝ)),
            Lp.coeFn_sub (Lp.const p μ (1 : ℝ))
              (indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)),
            Lp.coeFn_const p μ (1 : ℝ),
            indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s) (c := (1 : ℝ))]
            with x hx1 hx2 hx3 hx4
          rw [hx1, hx2, Pi.sub_apply, hx3, Function.const_apply, hx4]
          by_cases hxs : x ∈ s <;> simp [hxs]
        rw [heq]
        rcases hm with ⟨z, hz⟩
        exact ⟨Lp.const p μ (1 : ℝ) - z, by rw [map_sub, hQ1, hz]⟩
      have hic := hcompl (ha.compl.inter hb.compl)
        (h_inter ha.compl hb.compl (hcompl ha hma) (hcompl hb hmb))
      have heq_set : (aᶜ ∩ bᶜ)ᶜ = a ∪ b := by rw [Set.compl_inter, compl_compl, compl_compl]
      have hind_eq : indicatorConstLp p (ha.union hb) (measure_ne_top μ (a ∪ b)) (1 : ℝ) =
          indicatorConstLp p (ha.compl.inter hb.compl).compl (measure_ne_top μ _) (1 : ℝ) := by
        refine (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr ?_
        rw [heq_set]
      rwa [hind_eq]
    let F : ℕ → Set α := Set.accumulate f
    have hF_m (n : ℕ) : MeasurableSet[mα] (F n) := by
      induction n with
      | zero =>
          dsimp only [F]
          rw [Set.accumulate_zero_nat]
          exact hf_m 0
      | succ n ih =>
          dsimp only [F]
          rw [Set.accumulate_succ]
          exact ih.union (hf_m (n + 1))
    have hF_mem (n : ℕ) : indicatorConstLp p (hF_m n) (measure_ne_top μ (F n)) (1 : ℝ) ∈
        Set.range Q := by
      induction n with
      | zero =>
          have heq : F 0 = f 0 := Set.accumulate_zero_nat f
          have h0 := (hf 0).2
          have hind_eq :
              indicatorConstLp p (hF_m 0) (measure_ne_top μ (F 0)) (1 : ℝ) =
                indicatorConstLp p (hf_m 0) (measure_ne_top μ (f 0)) (1 : ℝ) :=
            (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr (by rw [heq])
          rwa [hind_eq]
      | succ n ih =>
          have h_u := h_union (hF_m n) (hf_m (n + 1)) ih (hf (n + 1)).2
          have hind_eq :
              indicatorConstLp p (hF_m (n + 1)) (measure_ne_top μ (F (n + 1))) (1 : ℝ) =
                indicatorConstLp p ((hF_m n).union (hf_m (n + 1)))
                  (measure_ne_top μ (F n ∪ f (n + 1))) (1 : ℝ) :=
            (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr
              (by dsimp only [F]; rw [Set.accumulate_succ])
          rwa [hind_eq]
    have hU : MeasurableSet[mα] (⋃ n, f n) := MeasurableSet.iUnion hf_m
    refine ⟨hU, ?_⟩
    have hF_sub (n : ℕ) : F n ⊆ ⋃ k, f k := Set.accumulate_subset_iUnion n
    have hmeas_tend : Tendsto (fun n ↦ μ (F n)) atTop (𝓝 (μ (⋃ k, f k))) :=
      tendsto_measure_iUnion_accumulate
    have hsymm (n : ℕ) : μ (symmDiff (F n) (⋃ k, f k)) = μ (⋃ k, f k) - μ (F n) := by
      rw [symmDiff_of_le (hF_sub n),
        measure_sdiff (hF_sub n) (hF_m n).nullMeasurableSet (measure_ne_top μ (F n))]
    have htend_diff : Tendsto (fun n ↦ μ (symmDiff (F n) (⋃ k, f k))) atTop (𝓝 0) := by
      simp_rw [hsymm]
      have hconst : Tendsto (fun _ : ℕ ↦ μ (⋃ k, f k)) atTop (𝓝 (μ (⋃ k, f k))) :=
        tendsto_const_nhds
      have hsub := ENNReal.Tendsto.sub hconst hmeas_tend (Or.inl (measure_ne_top μ (⋃ k, f k)))
      simpa only [tsub_self] using hsub
    have htend_ind : Tendsto (fun n ↦ indicatorConstLp p (hF_m n) (measure_ne_top μ (F n)) (1 : ℝ))
        atTop (𝓝 (indicatorConstLp p hU (measure_ne_top μ (⋃ k, f k)) (1 : ℝ))) :=
      tendsto_indicatorConstLp_set hp_top htend_diff
    exact hQ.isClosed_range.mem_of_tendsto htend_ind (Filter.Eventually.of_forall hF_mem)

private lemma measurableSet_andoMeasurableSpace_iff [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (hQ : NormedSpace.IsContractiveProjection Q)
    (hQ1 : Q (Lp.const p μ (1 : ℝ)) = Lp.const p μ (1 : ℝ))
    (h_thresh : ∀ {u : Lp ℝ p μ}, u ∈ Set.range Q → ∀ c : ℝ,
      indicatorConstLp p (measurableSet_gt_const u c) (measure_ne_top μ _) (1 : ℝ) ∈ Set.range Q)
    (s : Set α) :
    MeasurableSet[andoMeasurableSpace p hp_top Q hQ hQ1 h_thresh] s ↔
      ∃ hs : MeasurableSet[mα] s,
        indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) ∈ Set.range Q := by
  exact ⟨fun h ↦ h, fun h ↦ h⟩

end AndoTheorem

/-- **Ando's Conditional-Expectation Theorem (`1 < p < ∞`, `p ≠ 2`):**
On a finite measure space `(α, mα, μ)`, every contractive linear projection
`Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` fixing the constant function `Lp.const p μ 1` is the conditional
expectation operator `condExpLpCLM ℝ p m μ` with respect to the sub-σ-algebra `m ≤ mα` whose
measurable sets are those `mα`-measurable sets `s` with `1_s ∈ Set.range Q`. Moreover,
`(Q f : α → ℝ) =ᵐ[μ] μ[(f : α → ℝ) | m]` for every `f` and
`Set.range Q = (lpMeas ℝ ℝ m p μ : Set (Lp ℝ p μ))`. -/
theorem ando_contractive_projection_eq_condExp
    {α : Type*} [mα : MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (Q : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hQ : NormedSpace.IsContractiveProjection Q)
    (hQ1 : Q (Lp.const p μ (1 : ℝ)) = Lp.const p μ (1 : ℝ)) :
    ∃ (m : MeasurableSpace α) (_ : m ≤ mα),
      (∀ (s : Set α) (hs : MeasurableSet[mα] s),
        MeasurableSet[m] s ↔
          indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) ∈ Set.range Q) ∧
      (∀ f : Lp ℝ p μ, Q f = condExpLpCLM ℝ p m μ f) ∧
      (∀ f : Lp ℝ p μ, (Q f : α → ℝ) =ᵐ[μ] μ[(f : α → ℝ) | m]) ∧
      Set.range Q = (@lpMeas α ℝ ℝ _ _ _ m mα p μ : Set (Lp ℝ p μ)) := by
  have h_thresh : ∀ {u : Lp ℝ p μ}, u ∈ Set.range Q → ∀ c : ℝ,
      indicatorConstLp p (measurableSet_gt_const u c) (measure_ne_top μ _) (1 : ℝ) ∈ Set.range Q :=
    fun hu c ↦ range_indicatorConstLp hp1 hp_top hp2 Q hQ hQ1 hu c
  let m : MeasurableSpace α := andoMeasurableSpace p hp_top Q hQ hQ1 h_thresh
  have hm_raw : ∀ s : Set α, MeasurableSet[m] s ↔
      ∃ hs : MeasurableSet[mα] s,
        indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) ∈ Set.range Q :=
    @measurableSet_andoMeasurableSpace_iff α mα μ _ p _ hp_top Q hQ hQ1 h_thresh
  have hm : m ≤ mα := fun s hs ↦ ((hm_raw s).mp hs).1
  have hm_iff : ∀ (s : Set α) (hs : MeasurableSet[mα] s),
      MeasurableSet[m] s ↔ indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ) ∈ Set.range Q :=
    fun s hs ↦ ⟨fun h ↦ ((hm_raw s).mp h).2, fun h ↦ (hm_raw s).mpr ⟨hs, h⟩⟩
  have hrange_eq : Set.range Q = (@lpMeas α ℝ ℝ _ _ _ m mα p μ : Set (Lp ℝ p μ)) := by
    apply Set.Subset.antisymm
    · rintro u hu
      change u ∈ @lpMeas α ℝ ℝ _ _ _ m mα p μ
      rw [@mem_lpMeas_iff_aestronglyMeasurable α ℝ ℝ _ _ _ _ m mα]
      exact @aestronglyMeasurable_real_of_Ioi α m mα μ (u : α → ℝ) fun c ↦ by
        have hs0 : MeasurableSet[mα] {x | c < (u : α → ℝ) x} :=
          @measurableSet_gt_const α mα μ p u c
        exact (hm_raw _).mpr ⟨hs0, h_thresh hu c⟩
    · intro f hf
      have hf_aesm : AEStronglyMeasurable[m] (f : α → ℝ) μ :=
        (@mem_lpMeas_iff_aestronglyMeasurable α ℝ ℝ _ _ _ _ m mα μ f).mp hf
      refine Lp.induction_stronglyMeasurable hm hp_top (fun g ↦ g ∈ Set.range Q) ?_ ?_ ?_ f hf_aesm
      · intro c s hs hμs
        rw [@Lp.simpleFunc.coe_indicatorConst α ℝ mα]
        have hind_smul : indicatorConstLp p (hm s hs) hμs.ne c =
            c • indicatorConstLp p (hm s hs) (measure_ne_top μ s) (1 : ℝ) := by
          refine Lp.ext ?_
          filter_upwards
            [indicatorConstLp_coeFn (p := p) (hs := hm s hs) (hμs := hμs.ne) (c := c),
             Lp.coeFn_smul c (indicatorConstLp p (hm s hs) (measure_ne_top μ s) (1 : ℝ)),
             indicatorConstLp_coeFn (p := p) (hs := hm s hs)
               (hμs := measure_ne_top μ s) (c := (1 : ℝ))]
            with x hx1 hx2 hx3
          rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
          by_cases hxs : x ∈ s <;> simp [hxs]
        rw [hind_smul]
        rcases (hm_iff s (hm s hs)).1 hs with ⟨w, hw⟩
        exact ⟨c • w, by rw [map_smul, hw]⟩
      · intro f g hf_mem hg_mem _ _ _ hf_range hg_range
        rcases hf_range with ⟨a, ha⟩
        rcases hg_range with ⟨b, hb⟩
        exact ⟨a + b, by rw [map_add, ha, hb]⟩
      · exact hQ.isClosed_range.preimage continuous_subtypeVal
  have hcond_ae : ∀ f : Lp ℝ p μ, (Q f : α → ℝ) =ᵐ[μ] μ[(f : α → ℝ) | m] := by
    intro f
    have : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
    refine ae_eq_condExp_of_forall_setIntegral_eq hm ((Lp.memLp f).integrable Fact.out)
      (fun _ _ _ ↦ ((Lp.memLp (Q f)).integrable Fact.out).integrableOn) ?_ ?_
    · intro s hs _
      let q := p.conjExponent
      have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
      have hq1 : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
      have hind_p : indicatorConstLp p (hm s hs) (measure_ne_top μ s) (1 : ℝ) ∈ Set.range Q :=
        (hm_iff s (hm s hs)).1 hs
      have hfix_q := @lpAdjoint_dualPowerMap_eq_of_mem_range α mα μ _ p q _ _ hconj
        hp1 hp_top Q hQ _ hind_p
      rw [@dualPowerMap_indicatorConstLp α mα μ p q hconj hp_top] at hfix_q
      let ind_q := indicatorConstLp q (hm s hs) (measure_ne_top μ s) (1 : ℝ)
      have hpair_eq : ∫ x, ind_q x * (Q f : α → ℝ) x ∂μ = ∫ x, ind_q x * (f : α → ℝ) x ∂μ := by
        calc ∫ x, ind_q x * (Q f : α → ℝ) x ∂μ
            = ∫ x, @lpAdjoint α mα μ _ p q _ _ hconj hp_top Q ind_q x * (f : α → ℝ) x ∂μ :=
              (@integral_lpAdjoint_mul α mα μ _ p q _ _ hconj hp_top Q ind_q f).symm
          _ = ∫ x, ind_q x * (f : α → ℝ) x ∂μ := by rw [hfix_q]
      have hset_int (g : Lp ℝ p μ) :
          ∫ x, ind_q x * (g : α → ℝ) x ∂μ = ∫ x in s, (g : α → ℝ) x ∂μ := by
        rw [← integral_indicator (hm s hs)]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hm s hs)
          (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hx
        rw [hx]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [← hset_int (Q f), hpair_eq, hset_int f]
    · have hQf_mem : Q f ∈ (@lpMeas α ℝ ℝ _ _ _ m mα p μ : Set (Lp ℝ p μ)) := by
        rw [← hrange_eq]
        exact ⟨f, rfl⟩
      exact (@mem_lpMeas_iff_aestronglyMeasurable α ℝ ℝ _ _ _ _ m mα μ (Q f)).mp hQf_mem
  have hcond_clm : ∀ f : Lp ℝ p μ, Q f = condExpLpCLM ℝ p m μ f := fun f ↦
    Lp.ext ((hcond_ae f).trans (coeFn_condExpLpCLM f).symm)
  exact ⟨m, hm, hm_iff, hcond_clm, hcond_ae, hrange_eq⟩

/-! ### 4. Non-vacuity and `p = 2` sharpness witnesses -/

section Witnesses

private lemma finTwo_eq_of_ae {u v : Fin 2 → ℝ}
    (h : u =ᵐ[(Measure.count : Measure (Fin 2))] v) : u = v := by
  ext i
  by_contra hne
  have hzero : (Measure.count : Measure (Fin 2)) {x | u x ≠ v x} = 0 := ae_iff.mp h
  have hone : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Fin 2)) {x | u x ≠ v x} := by
    rw [← Measure.count_singleton i]
    exact measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [hzero] at hone
  exact absurd hone (by norm_num)

private lemma finTwo_memLp {p : ℝ≥0∞} (u : Fin 2 → ℝ) :
    MemLp u p (Measure.count : Measure (Fin 2)) := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite u))
    (∑ i : Fin 2, ‖u i‖) (Filter.Eventually.of_forall fun i ↦ ?_)
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_univ i)

/-- **`[Nontrivial]` non-vacuity witness for Ando's theorem:** on
`Lp ℝ 3 (Measure.count : Measure (Fin 2))`, the conditional expectation `Q := condExpLpCLM ℝ 3 ⊥ _`
is a proper contractive linear projection (`Q ≠ 0`, `Q ≠ id`) fixing `Lp.const 3 _ 1`, satisfying
all hypotheses and conclusions of `MeasureTheory.Lp.ando_contractive_projection_eq_condExp`. -/
theorem ando_contractive_projection_witness_count_fin_two :
    let m₂ : MeasurableSpace (Fin 2) := Fin.instMeasurableSpace 2
    let μ₂ : @Measure (Fin 2) m₂ := @Measure.count (Fin 2) m₂
    let _ : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let Q : Lp ℝ 3 μ₂ →L[ℝ] Lp ℝ 3 μ₂ := condExpLpCLM ℝ 3 ⊥ μ₂
    Nontrivial (Lp ℝ 3 μ₂) ∧
    NormedSpace.IsContractiveProjection Q ∧
    Q (Lp.const 3 μ₂ (1 : ℝ)) = Lp.const 3 μ₂ (1 : ℝ) ∧
    Q ≠ 0 ∧
    Q ≠ ContinuousLinearMap.id ℝ (Lp ℝ 3 μ₂) ∧
    ∃ (m : MeasurableSpace (Fin 2)), m ≤ m₂ ∧
      (∀ (s : Set (Fin 2)) (hs : MeasurableSet[m₂] s),
        MeasurableSet[m] s ↔
          @indicatorConstLp (Fin 2) ℝ m₂ μ₂ _ s 3 hs
            (measure_ne_top μ₂ s) (1 : ℝ) ∈ Set.range Q) ∧
      (∀ f : Lp ℝ 3 μ₂, Q f = condExpLpCLM ℝ 3 m μ₂ f) ∧
      (∀ f : Lp ℝ 3 μ₂, (Q f : Fin 2 → ℝ) =ᵐ[μ₂] μ₂[(f : Fin 2 → ℝ) | m]) ∧
      Set.range Q = (@lpMeas (Fin 2) ℝ ℝ _ _ _ m m₂ 3 μ₂ : Set (Lp ℝ 3 μ₂)) := by
  intro m₂ μ₂ _ Q
  have hQ : NormedSpace.IsContractiveProjection Q := by
    rw [NormedSpace.isContractiveProjection_iff]
    exact ⟨condExpLpCLM_comp_self, norm_condExpLpCLM_le⟩
  have hQ1 : Q (Lp.const 3 μ₂ (1 : ℝ)) = Lp.const 3 μ₂ (1 : ℝ) := by
    refine condExpLpCLM_of_aestronglyMeasurable' bot_le ?_
    exact ⟨fun _ ↦ (1 : ℝ), @stronglyMeasurable_const _ _ ⊥ _ _, Lp.coeFn_const 3 μ₂ (1 : ℝ)⟩
  have h1_ne : Lp.const 3 μ₂ (1 : ℝ) ≠ 0 := by
    intro h0
    have hae : (Lp.const 3 μ₂ (1 : ℝ) : Fin 2 → ℝ) =ᵐ[μ₂] ((0 : Lp ℝ 3 μ₂) : Fin 2 → ℝ) := by
      rw [h0]
    have heq := finTwo_eq_of_ae ((Lp.coeFn_const 3 μ₂ (1 : ℝ)).symm.trans
      (hae.trans (Lp.coeFn_zero ℝ 3 μ₂)))
    exact one_ne_zero (congrFun heq 0)
  have hnt : Nontrivial (Lp ℝ 3 μ₂) := ⟨⟨Lp.const 3 μ₂ (1 : ℝ), 0, h1_ne⟩⟩
  have hQ_ne_zero : Q ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at hQ1
    exact h1_ne hQ1.symm
  have hQ_ne_id : Q ≠ ContinuousLinearMap.id ℝ (Lp ℝ 3 μ₂) := by
    intro hid
    let f : Lp ℝ 3 μ₂ := (finTwo_memLp (p := 3) ![1, -1]).toLp ![1, -1]
    have hf_ne : f ≠ 0 := by
      intro h0
      have hae : (f : Fin 2 → ℝ) =ᵐ[μ₂] ((0 : Lp ℝ 3 μ₂) : Fin 2 → ℝ) := by rw [h0]
      have heq := finTwo_eq_of_ae (((finTwo_memLp (p := 3) ![1, -1]).coeFn_toLp).symm.trans
        (hae.trans (Lp.coeFn_zero ℝ 3 μ₂)))
      have h0_val := congrFun heq 0
      norm_num at h0_val
    have hQf_zero : Q f = 0 := by
      refine Lp.ext ?_
      refine (coeFn_condExpLpCLM f).trans ?_
      have hint : ∫ x, (f : Fin 2 → ℝ) x ∂μ₂ = 0 := by
        have hcoe : (f : Fin 2 → ℝ) = ![1, -1] :=
          finTwo_eq_of_ae (finTwo_memLp (p := 3) ![1, -1]).coeFn_toLp
        rw [hcoe, integral_fintype Integrable.of_finite]
        simp [μ₂, Measure.real, Fin.sum_univ_two]
      refine (condExp_bot_ae_eq (f : Fin 2 → ℝ)).trans ?_
      rw [hint, smul_zero]
      exact (Lp.coeFn_zero ℝ 3 μ₂).symm
    have h1 := DFunLike.congr_fun hid f
    rw [hQf_zero, ContinuousLinearMap.id_apply] at h1
    exact hf_ne h1.symm
  rcases @ando_contractive_projection_eq_condExp (Fin 2) m₂ μ₂ _ _ _
      (by norm_num : (1 : ℝ≥0∞) < 3) (by norm_num) (by norm_num) Q hQ hQ1 with
    ⟨m, hm, hm_iff, hclm, hae, hrange⟩
  exact ⟨hnt, hQ, hQ1, hQ_ne_zero, hQ_ne_id, m, hm, hm_iff, hclm, hae, hrange⟩

private lemma finThree_eq_of_ae {u v : Fin 3 → ℝ}
    (h : u =ᵐ[(Measure.count : Measure (Fin 3))] v) : u = v := by
  ext i
  by_contra hne
  have hzero : (Measure.count : Measure (Fin 3)) {x | u x ≠ v x} = 0 := ae_iff.mp h
  have hone : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Fin 3)) {x | u x ≠ v x} := by
    rw [← Measure.count_singleton i]
    exact measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [hzero] at hone
  exact absurd hone (by norm_num)

private lemma finThree_forall_nonneg_of_ae
    {g : Fin 3 → ℝ} (hg : (0 : Fin 3 → ℝ) ≤ᵐ[(Measure.count : Measure (Fin 3))] g)
    (i : Fin 3) : 0 ≤ g i := by
  by_contra hlt
  push Not at hlt
  have hzero : (Measure.count : Measure (Fin 3)) {x | ¬ (0 ≤ g x)} = 0 := ae_iff.mp hg
  have hone : (1 : ℝ≥0∞) ≤ (Measure.count : Measure (Fin 3)) {x | ¬ (0 ≤ g x)} := by
    rw [← Measure.count_singleton i]
    exact measure_mono (Set.singleton_subset_iff.mpr (not_le.mpr hlt))
  rw [hzero] at hone
  exact absurd hone (by norm_num)

private lemma finThreeL2_norm_sq (f : Lp ℝ 2 (Measure.count : Measure (Fin 3))) :
    ‖f‖ ^ 2 = (f 0) ^ 2 + (f 1) ^ 2 + (f 2) ^ 2 := by
  have h_int := integral_norm_sq_eq_norm_sq (m := (Measure.count : Measure (Fin 3))) f
  have hrpow : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x ↦ by
    rw [Real.norm_eq_abs, sq_abs]
  rw [← h_int, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, hrpow,
    Fin.sum_univ_three]

private lemma finThree_memLp {p : ℝ≥0∞} (u : Fin 3 → ℝ) :
    MemLp u p (Measure.count : Measure (Fin 3)) := by
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite u))
    (∑ i : Fin 3, ‖u i‖) (Filter.Eventually.of_forall fun i ↦ ?_)
  exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_univ i)

private noncomputable def finThreeToLp {p : ℝ≥0∞} (u : Fin 3 → ℝ) :
    Lp ℝ p (Measure.count : Measure (Fin 3)) :=
  (finThree_memLp u).toLp u

private lemma finThreeToLp_apply {p : ℝ≥0∞} (u : Fin 3 → ℝ) (i : Fin 3) :
    (finThreeToLp (p := p) u : Fin 3 → ℝ) i = u i :=
  congrFun (finThree_eq_of_ae (MemLp.coeFn_toLp (finThree_memLp u))) i

private lemma finThreeLp_add_apply {p : ℝ≥0∞}
    (f g : Lp ℝ p (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    ((f + g : Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = f i + g i :=
  congrFun (finThree_eq_of_ae (Lp.coeFn_add f g)) i

private lemma finThreeLp_sub_apply {p : ℝ≥0∞}
    (f g : Lp ℝ p (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    ((f - g : Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = f i - g i :=
  congrFun (finThree_eq_of_ae (Lp.coeFn_sub f g)) i

private lemma finThreeLp_smul_apply {p : ℝ≥0∞} (c : ℝ)
    (f : Lp ℝ p (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    ((c • f : Lp ℝ p (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = c * f i :=
  congrFun (finThree_eq_of_ae (Lp.coeFn_smul c f)) i

private noncomputable def finThreeEvalL2CLM (i : Fin 3) :
    Lp ℝ 2 (Measure.count : Measure (Fin 3)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f : Fin 3 → ℝ) i
      map_add' := fun f g ↦ finThreeLp_add_apply f g i
      map_smul' := fun c f ↦ finThreeLp_smul_apply c f i }
    1
    (fun f ↦ by
      rw [one_mul, Real.norm_eq_abs]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : (f i) ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [finThreeL2_norm_sq f]
        have h0 : 0 ≤ (f 0) ^ 2 := sq_nonneg _
        have h1 : 0 ≤ (f 1) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (f 2) ^ 2 := sq_nonneg _
        fin_cases i <;> dsimp <;> linarith
      nlinarith [sq_abs (f i), norm_nonneg f])

private noncomputable def finThreeOrthProjL2 :
    Lp ℝ 2 (Measure.count : Measure (Fin 3)) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 3)) :=
  ContinuousLinearMap.id ℝ _ -
    ((6 : ℝ)⁻¹ • (finThreeEvalL2CLM 0 + finThreeEvalL2CLM 1 -
      (2 : ℝ) • finThreeEvalL2CLM 2)).smulRight (finThreeToLp ![1, 1, -2])

private lemma finThreeOrthProjL2_apply
    (f : Lp ℝ 2 (Measure.count : Measure (Fin 3))) (i : Fin 3) :
    (finThreeOrthProjL2 f : Fin 3 → ℝ) i =
      f i - ((f 0 + f 1 - 2 * f 2) / 6) * ![1, 1, -2] i := by
  change ((f - (((6 : ℝ)⁻¹ * (f 0 + f 1 - 2 * f 2)) • finThreeToLp (p := 2) ![1, 1, -2]) :
    Lp ℝ 2 (Measure.count : Measure (Fin 3))) : Fin 3 → ℝ) i = _
  rw [finThreeLp_sub_apply, finThreeLp_smul_apply, finThreeToLp_apply]
  ring

/-- **Sharpness of `p ≠ 2` in Ando's theorem:** on `Lp ℝ 2 (Measure.count : Measure (Fin 3))`,
the orthogonal projection `P` onto `{f | f 0 + f 1 = 2 * f 2}` is a contractive linear projection
fixing `Lp.const 2 _ 1`, yet there exists no sub-σ-algebra `m ≤ inferInstance` such that
`∀ f, P f = condExpLpCLM ℝ 2 m _ f`. -/
theorem not_condExp_contractiveProjection_L2_fin_three :
    let m₃ : MeasurableSpace (Fin 3) := Fin.instMeasurableSpace 3
    let μ₃ : @Measure (Fin 3) m₃ := @Measure.count (Fin 3) m₃
    ∃ P : Lp ℝ 2 μ₃ →L[ℝ] Lp ℝ 2 μ₃,
      NormedSpace.IsContractiveProjection P ∧
      P (Lp.const 2 μ₃ (1 : ℝ)) = Lp.const 2 μ₃ (1 : ℝ) ∧
      ¬ ∃ (m : MeasurableSpace (Fin 3)), m ≤ m₃ ∧
        ∀ f : Lp ℝ 2 μ₃, P f = condExpLpCLM ℝ 2 m μ₃ f := by
  intro m₃ μ₃
  refine ⟨finThreeOrthProjL2, ?_, ?_, ?_⟩
  · rw [NormedSpace.isContractiveProjection_iff_forall_norm_le]
    refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
    · apply Lp.ext
      refine Filter.Eventually.of_forall fun i ↦ ?_
      rw [finThreeOrthProjL2_apply, finThreeOrthProjL2_apply, finThreeOrthProjL2_apply,
        finThreeOrthProjL2_apply, finThreeOrthProjL2_apply]
      fin_cases i <;> norm_num <;> ring
    · have hsq : ‖finThreeOrthProjL2 f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [finThreeL2_norm_sq, finThreeL2_norm_sq,
          finThreeOrthProjL2_apply, finThreeOrthProjL2_apply, finThreeOrthProjL2_apply]
        norm_num
        nlinarith [sq_nonneg (f 0 + f 1 - 2 * f 2)]
      nlinarith [norm_nonneg (finThreeOrthProjL2 f), norm_nonneg f]
  · apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 μ₃ (1 : ℝ)] with i _
    have h1 : ∀ j : Fin 3, (Lp.const 2 μ₃ (1 : ℝ) : Fin 3 → ℝ) j = 1 :=
      fun j ↦ congrFun (finThree_eq_of_ae (Lp.coeFn_const 2 _ (1 : ℝ))) j
    rw [finThreeOrthProjL2_apply, h1 0, h1 1, h1 2, h1 i]
    norm_num
  · rintro ⟨m, _, hm_eq⟩
    let f₀ : Lp ℝ 2 μ₃ := finThreeToLp ![1, 0, 0]
    have hcond : (finThreeOrthProjL2 f₀ : Fin 3 → ℝ) =ᵐ[μ₃] μ₃[(f₀ : Fin 3 → ℝ) | m] := by
      rw [hm_eq f₀]
      exact coeFn_condExpLpCLM f₀
    have hf₀_nonneg : (0 : Fin 3 → ℝ) ≤ᵐ[μ₃] (f₀ : Fin 3 → ℝ) := by
      refine Filter.Eventually.of_forall fun i ↦ ?_
      dsimp only [Pi.zero_apply]
      change 0 ≤ (finThreeToLp (p := 2) ![1, 0, 0] : Fin 3 → ℝ) i
      rw [finThreeToLp_apply]
      fin_cases i <;> norm_num
    have hcond_nonneg := condExp_nonneg (m := m) hf₀_nonneg
    have h1_nonneg := finThree_forall_nonneg_of_ae (hcond_nonneg.trans_eq hcond.symm) 1
    rw [finThreeOrthProjL2_apply, finThreeToLp_apply, finThreeToLp_apply,
      finThreeToLp_apply] at h1_nonneg
    norm_num at h1_nonneg

end Witnesses

end MeasureTheory.Lp

end
