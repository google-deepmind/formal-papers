module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Integral.Average

/-!
# Constant Subspace, Zero-Mean Complement, and Quotient Poincaré Inequalities on `W^{1,p}(Ω)`

On an open subset `Ω ⊆ E` with finite Haar measure `μ(Ω) < ∞` (`1 ≤ p ≤ ∞`), the constant
Sobolev functions `W1p.const c` form a closed (at most one-dimensional) subspace
`constSubmodule mu Omega p` contained in `ker ∇`. When `μ(Ω) > 0`, the domain mean functional
`meanL` yields a topological direct sum decomposition with the closed zero-mean subspace
`zeroMeanSubmodule mu Omega p`, while `quotientGradientL` descends the weak gradient `∇` onto
`W^{1,p}(Ω, μ) ⧸ ℝ`.

When `Ω` is preconnected and the value map `W1p.valueL : W^{1,p}(Ω, μ) → L^p(Ω, μ)` is a compact
operator, Peetre's compact-error estimate yields lower bounds `c ‖u‖ ≤ ‖∇u‖` on closed subspaces
disjoint from `ker ∇` (in particular on `zeroMeanSubmodule`), closedness of `range ∇` and
`range quotientGradientL`, injectivity and coercivity of `quotientGradientL`, and the
Poincaré–Wirtinger norm inequality `‖u - W1p.const (meanL u)‖ ≤ C ‖∇u‖`.

## Main declarations

- `Sobolev.PoincareQuotient.meanL`, `Sobolev.PoincareQuotient.zeroMeanSubmodule`,
  `Sobolev.PoincareQuotient.instIsClosedZeroMeanSubmodule`: continuous domain-average functional
  and closed zero-mean subspace.
- `Sobolev.PoincareQuotient.constL`, `Sobolev.PoincareQuotient.norm_const`,
  `Sobolev.PoincareQuotient.const_injective`: continuous linear constant-function embedding
  `ℝ →L[ℝ] W^{1,p}(Ω, μ)` and norm/injectivity identities.
- `Sobolev.PoincareQuotient.constSubmodule`,
  `Sobolev.PoincareQuotient.constSubmodule_le_ker_gradientL`,
  `Sobolev.PoincareQuotient.ker_gradientL_eq_constSubmodule`: closedness of the constant subspace
  and its identification with `ker ∇` on preconnected domains.
- `Sobolev.PoincareQuotient.isTopCompl_constSubmodule_zeroMeanSubmodule`,
  `Sobolev.PoincareQuotient.quotientGradientL`,
  `Sobolev.PoincareQuotient.norm_quotientGradientL_le`,
  `Sobolev.PoincareQuotient.norm_mk_eq_iInf_norm_sub_const`: topological direct sum decomposition
  and descended weak gradient on `W^{1,p}(Ω, μ) ⧸ ℝ`.
- `Sobolev.PoincareQuotient.isClosed_range_gradientL_of_isCompactOperator`,
  `Sobolev.PoincareQuotient.exists_pos_mul_norm_le_norm_gradient_of_disjoint`,
  `Sobolev.PoincareQuotient.exists_pos_mul_norm_le_norm_gradient_zeroMean`,
  `Sobolev.PoincareQuotient.exists_pos_mul_norm_quotient_le_norm_gradient`,
  `Sobolev.PoincareQuotient.quotientGradientL_injective`,
  `Sobolev.PoincareQuotient.isClosed_range_quotientGradientL_of_isCompactOperator`,
  `Sobolev.PoincareQuotient.exists_norm_value_sub_const_le_of_isCompactOperator`: Peetre compactness
  bounds, closedness of gradient range, and quotient/zero-mean Poincaré–Wirtinger inequalities.

## References

* Natasha S. Sharma, Giordano Tierra, *Unconditionally Energy Stable Second Order Numerical
  Scheme for a Microemulsion model*, arXiv:2503.23516 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal

namespace Sobolev.PoincareQuotient

section Mean

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Continuous linear domain-average functional `u ↦ ⨍_{Ω} u dμ` on `W^{1,p}(Ω, μ)`. -/
def meanL : W1p mu Omega p →L[ℝ] ℝ :=
  (mu.real (Omega : Set E))⁻¹ •
    ((Set.setIntegralLp (𝕜 := ℝ) Set.univ
      (measure_lt_top (mu.restrict (Omega : Set E)) Set.univ)).comp W1p.value)

/-- Explicit composition formula for `meanL`. -/
theorem meanL_def :
    meanL (mu := mu) (Omega := Omega) (p := p) =
      (mu.real (Omega : Set E))⁻¹ •
        ((Set.setIntegralLp (𝕜 := ℝ) Set.univ
          (measure_lt_top (mu.restrict (Omega : Set E)) Set.univ)).comp W1p.value) :=
  rfl

/-- Evaluation formula `meanL u = ⨍ x in Ω, W1p.value u x ∂μ`. -/
@[simp, grind =]
theorem meanL_apply (u : W1p mu Omega p) :
    meanL u = ⨍ x in (Omega : Set E), W1p.value u x ∂mu := by
  rw [meanL_def, smul_apply, ContinuousLinearMap.comp_apply,
    Set.setIntegralLp_apply, setIntegral_univ, setAverage_eq]

end Mean

section ZeroMeanSubmodule

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E]

/-- Closed subspace `{u ∈ W^{1,p}(Ω, μ) | ⨍_Ω u dμ = 0}` of zero-mean Sobolev functions. -/
def zeroMeanSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    Submodule ℝ (W1p mu Omega p) :=
  LinearMap.ker (meanL (mu := mu) (Omega := Omega) (p := p)).toLinearMap

variable {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Explicit kernel formula for `zeroMeanSubmodule`. -/
theorem zeroMeanSubmodule_def :
    zeroMeanSubmodule mu Omega p =
      LinearMap.ker (meanL (mu := mu) (Omega := Omega) (p := p)).toLinearMap :=
  rfl

/-- `zeroMeanSubmodule` is a closed subspace of `W^{1,p}(Ω, μ)`. -/
instance instIsClosedZeroMeanSubmodule :
    IsClosed (zeroMeanSubmodule mu Omega p : Set (W1p mu Omega p)) := by
  rw [zeroMeanSubmodule_def]
  exact meanL.isClosed_ker

/-- Membership characterization for `zeroMeanSubmodule` in terms of the domain average. -/
@[simp, grind =]
theorem mem_zeroMeanSubmodule_iff (u : W1p mu Omega p) :
    u ∈ zeroMeanSubmodule mu Omega p ↔ ⨍ x in (Omega : Set E), W1p.value u x ∂mu = 0 := by
  rw [zeroMeanSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, meanL_apply]

private lemma measureReal_ne_zero_of_ne_zero {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    {ν : Measure F} {U : Opens F} [IsFiniteMeasure (ν.restrict (U : Set F))]
    (hU : ν (U : Set F) ≠ 0) :
    ν.real (U : Set F) ≠ 0 := by
  have hfin : ν (U : Set F) ≠ ∞ := by
    have hlt := measure_lt_top (ν.restrict (U : Set F)) Set.univ
    rw [Measure.restrict_apply_univ] at hlt
    exact hlt.ne
  exact (ENNReal.toReal_pos hU hfin).ne'

/-- When `μ(Ω) ≠ 0`, `u ∈ zeroMeanSubmodule` iff `∫_Ω u dμ = 0`. -/
theorem mem_zeroMeanSubmodule_iff_setIntegral_eq_zero (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega p) :
    u ∈ zeroMeanSubmodule mu Omega p ↔ ∫ x in (Omega : Set E), W1p.value u x ∂mu = 0 := by
  have hreal := measureReal_ne_zero_of_ne_zero hOmega
  rw [mem_zeroMeanSubmodule_iff, setAverage_eq, smul_eq_mul, mul_eq_zero, inv_eq_zero,
    or_iff_right hreal]

end ZeroMeanSubmodule

section ConstAndCompl

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Algebraic zero compatibility of `W1p.const`. -/
theorem const_zero : (W1p.const 0 : W1p mu Omega p) = 0 := by
  apply W1p.ext_value
  rw [W1p.value_const, map_zero, map_zero]

/-- Constant Sobolev embedding is additive in the scalar constant. -/
theorem const_add (a b : ℝ) :
    (W1p.const (a + b) : W1p mu Omega p) = W1p.const a + W1p.const b := by
  apply W1p.ext_value
  rw [W1p.value_const, map_add, map_add, W1p.value_const, W1p.value_const]

/-- Constant Sobolev embedding commutes with negation. -/
theorem const_neg (a : ℝ) : (W1p.const (-a) : W1p mu Omega p) = -W1p.const a := by
  apply W1p.ext_value
  rw [W1p.value_const, map_neg, map_neg, W1p.value_const]

/-- Constant Sobolev embedding commutes with subtraction. -/
theorem const_sub (a b : ℝ) :
    (W1p.const (a - b) : W1p mu Omega p) = W1p.const a - W1p.const b := by
  rw [sub_eq_add_neg, const_add, const_neg, ← sub_eq_add_neg]

/-- Constant Sobolev embedding commutes with real scalar multiplication. -/
theorem const_smul (a b : ℝ) :
    (W1p.const (a * b) : W1p mu Omega p) = a • W1p.const b := by
  apply W1p.ext_value
  have hsmul : Lp.const p (mu.restrict (Omega : Set E)) (a * b) =
      a • Lp.const p (mu.restrict (Omega : Set E)) b :=
    map_smul (Lp.constₗ p (mu.restrict (Omega : Set E)) ℝ) a b
  rw [W1p.value_const, hsmul, map_smul, W1p.value_const]

/-- Norm of a constant Sobolev function equals the `Lᵖ` norm of its constant value. -/
theorem norm_const (c : ℝ) :
    ‖(W1p.const c : W1p mu Omega p)‖ = ‖Lp.const p (mu.restrict Omega) c‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖(W1p.const c : W1p mu Omega p)‖
        ≤ ‖W1p.value (W1p.const c : W1p mu Omega p)‖ +
            ‖W1p.gradient (W1p.const c : W1p mu Omega p)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ = ‖Lp.const p (mu.restrict Omega) c‖ := by
          rw [W1p.value_const, W1p.gradient_const, norm_zero, add_zero]
  · simpa only [W1p.value_const] using W1p.norm_value_le (W1p.const c : W1p mu Omega p)

/-- Norm bound `‖W1p.const c‖ ≤ μ(Ω)^{1/p} * ‖c‖`. -/
theorem norm_const_le (c : ℝ) :
    ‖(W1p.const c : W1p mu Omega p)‖ ≤ mu.real (Omega : Set E) ^ (1 / p.toReal) * ‖c‖ := by
  rw [norm_const]
  refine (Lp.norm_const_le p (mu.restrict (Omega : Set E)) c).trans_eq ?_
  rw [mul_comm, measureReal_restrict_apply_univ]

/-- Linear embedding `c ↦ W1p.const c` from `ℝ` into `W^{1,p}(Ω, μ)`. -/
def constₗ : ℝ →ₗ[ℝ] W1p mu Omega p where
  toFun := W1p.const
  map_add' := const_add
  map_smul' a b := by
    simpa only [smul_eq_mul, RingHom.id_apply] using const_smul a b

/-- Continuous linear map `c ↦ W1p.const c` embedding `ℝ` into `W^{1,p}(Ω, μ)`. -/
def constL : ℝ →L[ℝ] W1p mu Omega p :=
  (constₗ (mu := mu) (Omega := Omega) (p := p)).mkContinuous
    (mu.real (Omega : Set E) ^ (1 / p.toReal)) norm_const_le

/-- Explicit `LinearMap.mkContinuous` formula for `constL`. -/
theorem constL_def :
    constL (mu := mu) (Omega := Omega) (p := p) =
      (constₗ (mu := mu) (Omega := Omega) (p := p)).mkContinuous
        (mu.real (Omega : Set E) ^ (1 / p.toReal)) norm_const_le :=
  rfl

/-- Evaluation formula for `constL`. -/
@[simp, grind =]
theorem constL_apply (c : ℝ) :
    constL (mu := mu) (Omega := Omega) (p := p) c = W1p.const c :=
  rfl

/-- Operator norm bound `‖constL‖ ≤ μ(Ω)^{1/p}` (with `μ(Ω)^0 = 1` at `p = ∞`). -/
theorem norm_constL_le :
    ‖constL (mu := mu) (Omega := Omega) (p := p)‖ ≤
      mu.real (Omega : Set E) ^ (1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg measureReal_nonneg _) _

/-- Injectivity of `W1p.const : ℝ → W^{1,p}(Ω, μ)` whenever `μ(Ω) ≠ 0`. -/
theorem const_injective (hOmega : mu (Omega : Set E) ≠ 0) :
    Function.Injective (W1p.const : ℝ → W1p mu Omega p) := by
  have hreal := measureReal_ne_zero_of_ne_zero hOmega
  intro a b hab
  have hval : ∫ x in (Omega : Set E), W1p.value (W1p.const a : W1p mu Omega p) x ∂mu =
      ∫ x in (Omega : Set E), W1p.value (W1p.const b : W1p mu Omega p) x ∂mu := by
    rw [hab]
  have hint (c : ℝ) : ∫ x in (Omega : Set E), W1p.value (W1p.const c : W1p mu Omega p) x ∂mu =
      mu.real (Omega : Set E) * c := by
    rw [W1p.value_const]
    refine (integral_congr_ae (Lp.coeFn_const p (mu.restrict Omega) c)).trans ?_
    change ∫ _ in (Omega : Set E), c ∂mu = mu.real (Omega : Set E) * c
    rw [setIntegral_const, smul_eq_mul]
  rw [hint a, hint b] at hval
  exact mul_left_cancel₀ hreal hval

end ConstAndCompl

section ConstSubmodule

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Submodule of constant Sobolev functions in `W^{1,p}(Ω, μ)`. -/
def constSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] [IsFiniteMeasure (mu.restrict (Omega : Set E))] :
    Submodule ℝ (W1p mu Omega p) :=
  LinearMap.range (constL (mu := mu) (Omega := Omega) (p := p)).toLinearMap

variable {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- Explicit range formula for `constSubmodule`. -/
theorem constSubmodule_def :
    constSubmodule mu Omega p =
      LinearMap.range (constL (mu := mu) (Omega := Omega) (p := p)).toLinearMap :=
  rfl

/-- Membership characterization for `constSubmodule`. -/
@[simp, grind =]
theorem mem_constSubmodule_iff (u : W1p mu Omega p) :
    u ∈ constSubmodule mu Omega p ↔ ∃ c : ℝ, W1p.const c = u :=
  Iff.rfl

/-- Every constant Sobolev function belongs to `constSubmodule`. -/
theorem const_mem_constSubmodule (c : ℝ) :
    (W1p.const c : W1p mu Omega p) ∈ constSubmodule mu Omega p :=
  (mem_constSubmodule_iff _).mpr ⟨c, rfl⟩

/-- `constSubmodule` is a finite-dimensional, hence closed, subspace of `W^{1,p}(Ω, μ)`. -/
instance instIsClosedConstSubmodule :
    IsClosed (constSubmodule mu Omega p : Set (W1p mu Omega p)) := by
  have : FiniteDimensional ℝ (constSubmodule mu Omega p) := by
    rw [constSubmodule_def]
    infer_instance
  exact (constSubmodule mu Omega p).isClosed_of_finiteDimensional

/-- Every constant Sobolev function has zero weak gradient. -/
theorem constSubmodule_le_ker_gradientL :
    constSubmodule mu Omega p ≤
      LinearMap.ker (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap := by
  intro u hu
  obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff u).mp hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W1p.gradient_const]

/-- On a preconnected open set `Ω` with `μ(Ω) < ∞`, `ker ∇ = constSubmodule mu Omega p`. -/
theorem ker_gradientL_eq_constSubmodule (hconn : IsPreconnected (Omega : Set E)) :
    LinearMap.ker (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap =
      constSubmodule mu Omega p := by
  refine le_antisymm ?_ constSubmodule_le_ker_gradientL
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hu
  refine (mem_constSubmodule_iff u).mpr ⟨c, W1p.ext_value (Lp.ext ?_)⟩
  rw [W1p.value_const]
  filter_upwards [Lp.coeFn_const p (mu.restrict Omega) c, hc] with x hconst hval
  rw [hconst, Function.const_apply, hval]

/-- The domain average of a constant function `W1p.const c` is `c` when `μ(Ω) ≠ 0`. -/
theorem meanL_const (hOmega : mu (Omega : Set E) ≠ 0) (c : ℝ) :
    meanL (W1p.const c : W1p mu Omega p) = c := by
  have hreal := measureReal_ne_zero_of_ne_zero hOmega
  rw [meanL_apply, W1p.value_const]
  have hint : ⨍ x in (Omega : Set E), (Lp.const p (mu.restrict (Omega : Set E)) c) x ∂mu =
      ⨍ _x in (Omega : Set E), c ∂mu :=
    average_congr (Lp.coeFn_const p (mu.restrict Omega) c)
  rw [hint, setAverage_eq, setIntegral_const, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hreal]

/-- Subtracting the domain average places `u - W1p.const (meanL u)` into
`zeroMeanSubmodule`. -/
theorem sub_const_mean_mem_zeroMeanSubmodule (hOmega : mu (Omega : Set E) ≠ 0)
    (u : W1p mu Omega p) :
    u - W1p.const (meanL u) ∈ zeroMeanSubmodule mu Omega p := by
  rw [zeroMeanSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    meanL_const hOmega, sub_self]

/-- On `Ω` with `0 < μ(Ω) < ∞`, `constSubmodule` and `zeroMeanSubmodule` form a
topological direct sum decomposition of `W^{1,p}(Ω, μ)`. -/
theorem isTopCompl_constSubmodule_zeroMeanSubmodule (hOmega : mu (Omega : Set E) ≠ 0) :
    (constSubmodule mu Omega p).IsTopCompl (zeroMeanSubmodule mu Omega p) := by
  have hinv : Function.LeftInverse (meanL (mu := mu) (Omega := Omega) (p := p))
      (constL (mu := mu) (Omega := Omega) (p := p)) := fun c ↦ by
    simp [meanL_const hOmega]
  simpa only [constSubmodule_def, zeroMeanSubmodule_def] using
    ContinuousLinearMap.isTopCompl_range_ker_of_leftInverse
      (constL (mu := mu) (Omega := Omega) (p := p)) meanL hinv

/-- On `Ω` with `0 < μ(Ω) < ∞`, `constSubmodule` and `zeroMeanSubmodule` are algebraic
complements in `W^{1,p}(Ω, μ)`. -/
theorem isCompl_constSubmodule_zeroMeanSubmodule (hOmega : mu (Omega : Set E) ≠ 0) :
    IsCompl (constSubmodule mu Omega p) (zeroMeanSubmodule mu Omega p) :=
  (isTopCompl_constSubmodule_zeroMeanSubmodule hOmega).isCompl

/-- Descended weak gradient `W^{1,p}(Ω, μ) ⧸ ℝ →L[ℝ] L^p(Ω, μ; E)` on the quotient modulo
constants. -/
def quotientGradientL :
    (W1p mu Omega p ⧸ constSubmodule mu Omega p) →L[ℝ] Lp E p (mu.restrict Omega) :=
  (constSubmodule mu Omega p).liftQL
    (W1p.gradient (mu := mu) (Omega := Omega) (p := p)) constSubmodule_le_ker_gradientL

/-- Explicit `liftQL` formula for `quotientGradientL`. -/
theorem quotientGradientL_def :
    quotientGradientL (mu := mu) (Omega := Omega) (p := p) =
      (constSubmodule mu Omega p).liftQL
        (W1p.gradient (mu := mu) (Omega := Omega) (p := p))
        constSubmodule_le_ker_gradientL :=
  rfl

/-- Evaluation of `quotientGradientL` on a quotient class `[u]`. -/
@[simp, grind =]
theorem quotientGradientL_mk (u : W1p mu Omega p) :
    quotientGradientL (Submodule.Quotient.mk u :
        W1p mu Omega p ⧸ constSubmodule mu Omega p) = W1p.gradient u := by
  rw [quotientGradientL_def, Submodule.liftQL_apply, Submodule.liftQ_apply,
    ContinuousLinearMap.coe_coe]

/-- Contraction bound `‖quotientGradientL q‖ ≤ ‖q‖`. -/
theorem norm_quotientGradientL_apply_le
    (q : W1p mu Omega p ⧸ constSubmodule mu Omega p) :
    ‖quotientGradientL q‖ ≤ ‖q‖ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨u, rfl, hu⟩ := Submodule.Quotient.norm_mk_lt q hε
  rw [quotientGradientL_mk]
  exact (W1p.norm_gradient_le u).trans_lt hu

/-- Operator norm bound `‖quotientGradientL‖ ≤ 1`. -/
theorem norm_quotientGradientL_le :
    ‖quotientGradientL (mu := mu) (Omega := Omega) (p := p)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    simpa only [one_mul] using norm_quotientGradientL_apply_le q

/-- Infimum characterization of the quotient norm modulo constants:
`‖[u]‖ = ⨅ c : ℝ, ‖u - W1p.const c‖`. -/
theorem norm_mk_eq_iInf_norm_sub_const (u : W1p mu Omega p) :
    ‖(Submodule.Quotient.mk u : W1p mu Omega p ⧸ constSubmodule mu Omega p)‖ =
      ⨅ c : ℝ, ‖u - W1p.const c‖ := by
  change ‖QuotientAddGroup.mk' (constSubmodule mu Omega p).toAddSubgroup u‖ = _
  rw [quotient_norm_mk_eq]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun c ↦ csInf_le ⟨0, by rintro _ ⟨m, -, rfl⟩; exact norm_nonneg _⟩ ?_
    refine ⟨W1p.const (-c), const_mem_constSubmodule (-c), ?_⟩
    dsimp only
    rw [const_neg, ← sub_eq_add_neg]
  · refine le_csInf ?_ ?_
    · exact ⟨‖u‖, ⟨0, (constSubmodule mu Omega p).zero_mem, by simp⟩⟩
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff m).mp hm
      dsimp only
      rw [show u + W1p.const c = u - W1p.const (-c) by rw [const_neg, sub_neg_eq_add]]
      exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩ (-c)

end ConstSubmodule

section PeetrePoincare

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Whenever `W1p.value : W^{1,p}(Ω, μ) → L^p(Ω, μ)` is compact, the weak gradient operator
`W1p.gradient` has closed range in `L^p(Ω, μ; E)`. -/
theorem isClosed_range_gradientL_of_isCompactOperator
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p))) :
    IsClosed (LinearMap.range (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap :
      Set (Lp E p (mu.restrict Omega))) :=
  (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).isClosed_range_of_compact_estimate
    (C := 1) hK fun u ↦ by
      rw [one_mul, add_comm]
      exact W1p.norm_le_norm_value_add_norm_gradient u

/-- Peetre coercivity on any closed subspace `M ≤ W^{1,p}(Ω, μ)` disjoint from `ker ∇`, under
compactness of `W1p.value`. -/
theorem exists_pos_mul_norm_le_norm_gradient_of_disjoint
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)))
    {M : Submodule ℝ (W1p mu Omega p)} (hM : IsClosed (M : Set (W1p mu Omega p)))
    (hdisj : Disjoint
      (LinearMap.ker (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap) M) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ M, c * ‖u‖ ≤ ‖W1p.gradient u‖ := by
  obtain ⟨c, hc, hle⟩ :=
    (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).exists_pos_mul_norm_le_of_compact_estimate
      (C := 1) hK
      (fun u ↦ by
        rw [one_mul, add_comm]
        exact W1p.norm_le_norm_value_add_norm_gradient u)
      hM hdisj
  exact ⟨c, hc, fun u hu ↦ hle u hu⟩

variable [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- On a preconnected open set `Ω` with `0 < μ(Ω) < ∞`, `ker ∇` meets `zeroMeanSubmodule`
only at `0`. -/
theorem disjoint_ker_gradientL_zeroMeanSubmodule (hconn : IsPreconnected (Omega : Set E))
    (hOmega : mu (Omega : Set E) ≠ 0) :
    Disjoint
      (LinearMap.ker (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap)
      (zeroMeanSubmodule mu Omega p) := by
  rw [ker_gradientL_eq_constSubmodule hconn]
  exact (isCompl_constSubmodule_zeroMeanSubmodule hOmega).disjoint

/-- Zero-mean Poincaré inequality: if `Ω` is preconnected with `μ(Ω) < ∞` and `W1p.value` is
compact, then `∃ c > 0` such that `c ‖u‖ ≤ ‖∇u‖` for all `u ∈ zeroMeanSubmodule mu Omega p`.
-/
theorem exists_pos_mul_norm_le_norm_gradient_zeroMean
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)))
    (hconn : IsPreconnected (Omega : Set E)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ zeroMeanSubmodule mu Omega p, c * ‖u‖ ≤ ‖W1p.gradient u‖ := by
  by_cases hOmega : mu (Omega : Set E) = 0
  · refine ⟨1, zero_lt_one, fun u _ ↦ ?_⟩
    have hres : mu.restrict (Omega : Set E) = 0 := Measure.restrict_eq_zero.mpr hOmega
    have hjet : Subsingleton (Sobolev1JetLp mu Omega p) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    have hW : Subsingleton (W1p mu Omega p) := Function.Injective.subsingleton Subtype.coe_injective
    rw [Subsingleton.elim u 0, norm_zero, mul_zero]
    exact norm_nonneg _
  · exact exists_pos_mul_norm_le_norm_gradient_of_disjoint hK
      inferInstance (disjoint_ker_gradientL_zeroMeanSubmodule hconn hOmega)

/-- Quotient Poincaré coercivity: if `Ω` is preconnected with `μ(Ω) < ∞` and `W1p.value` is
compact, then `∃ c > 0` with `c ‖q‖ ≤ ‖quotientGradientL q‖` for all quotient classes `q`. -/
theorem exists_pos_mul_norm_quotient_le_norm_gradient
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)))
    (hconn : IsPreconnected (Omega : Set E)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ q : W1p mu Omega p ⧸ constSubmodule mu Omega p,
        c * ‖q‖ ≤ ‖quotientGradientL q‖ := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_le_norm_gradient_zeroMean hK hconn
  refine ⟨c, hc, fun q ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  by_cases hOmega : mu (Omega : Set E) = 0
  · have hres : mu.restrict (Omega : Set E) = 0 := Measure.restrict_eq_zero.mpr hOmega
    have hjet : Subsingleton (Sobolev1JetLp mu Omega p) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    have hW : Subsingleton (W1p mu Omega p) := Function.Injective.subsingleton Subtype.coe_injective
    rw [Subsingleton.elim u 0, Submodule.Quotient.mk_zero, norm_zero, mul_zero]
    exact norm_nonneg _
  · let w : W1p mu Omega p := u - W1p.const (meanL u)
    have hw_mem : w ∈ zeroMeanSubmodule mu Omega p :=
      sub_const_mean_mem_zeroMeanSubmodule hOmega u
    have hw_mk : (Submodule.Quotient.mk w :
        W1p mu Omega p ⧸ constSubmodule mu Omega p) = Submodule.Quotient.mk u := by
      rw [eq_comm, Submodule.Quotient.eq]
      rw [show u - w = W1p.const (meanL u) by simp [w]]
      exact const_mem_constSubmodule _
    have hgrad_w : W1p.gradient w = W1p.gradient u := by
      rw [show w = u - W1p.const (meanL u) from rfl, map_sub,
        W1p.gradient_const, sub_zero]
    rw [quotientGradientL_mk, ← hgrad_w, ← hw_mk]
    exact (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le _ w) hc.le).trans
      (hle w hw_mem)

/-- On a preconnected open set `Ω` with `μ(Ω) < ∞`, `quotientGradientL` is injective. -/
theorem quotientGradientL_injective (hconn : IsPreconnected (Omega : Set E)) :
    Function.Injective (quotientGradientL (mu := mu) (Omega := Omega) (p := p)) := by
  change Function.Injective (quotientGradientL (mu := mu) (Omega := Omega) (p := p)).toLinearMap
  rw [← LinearMap.ker_eq_bot, quotientGradientL_def]
  change LinearMap.ker ((constSubmodule mu Omega p).liftQ
    (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap
    constSubmodule_le_ker_gradientL) = ⊥
  rw [Submodule.ker_liftQ_eq_bot']
  exact (ker_gradientL_eq_constSubmodule hconn).symm

/-- Whenever `W1p.value` is compact and `μ(Ω) < ∞`, `quotientGradientL` has closed range in
`L^p(Ω, μ; E)`. -/
theorem isClosed_range_quotientGradientL_of_isCompactOperator
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p))) :
    IsClosed (LinearMap.range
      (quotientGradientL (mu := mu) (Omega := Omega) (p := p)).toLinearMap :
      Set (Lp E p (mu.restrict Omega))) := by
  have hrange : LinearMap.range
      (quotientGradientL (mu := mu) (Omega := Omega) (p := p)).toLinearMap =
      LinearMap.range (W1p.gradient (mu := mu) (Omega := Omega) (p := p)).toLinearMap := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨Submodule.Quotient.mk u, rfl⟩
  rw [hrange]
  exact isClosed_range_gradientL_of_isCompactOperator hK

/-- Sobolev-norm Poincaré–Wirtinger inequality from compactness: if `Ω` is preconnected with
`μ(Ω) < ∞` and `W1p.value` is compact, then there exists `C ≥ 0` such that both
`‖u - W1p.const (meanL u)‖ ≤ C ‖∇u‖` and
`‖W1p.value u - Lp.const ... (meanL u)‖ ≤ C ‖∇u‖` for all `u ∈ W^{1,p}(Ω, μ)`. -/
theorem exists_norm_value_sub_const_le_of_isCompactOperator
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)))
    (hconn : IsPreconnected (Omega : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p mu Omega p,
      ‖u - W1p.const (meanL u)‖ ≤ C * ‖W1p.gradient u‖ ∧
        ‖W1p.value u - Lp.const p (mu.restrict Omega) (meanL u)‖ ≤ C * ‖W1p.gradient u‖ := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_le_norm_gradient_zeroMean hK hconn
  refine ⟨c⁻¹, inv_nonneg.2 hc.le, fun u ↦ ?_⟩
  by_cases hOmega : mu (Omega : Set E) = 0
  · have hres : mu.restrict (Omega : Set E) = 0 := Measure.restrict_eq_zero.mpr hOmega
    have hjet : Subsingleton (Sobolev1JetLp mu Omega p) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    have hW : Subsingleton (W1p mu Omega p) := Function.Injective.subsingleton Subtype.coe_injective
    have hLp : Subsingleton (Lp ℝ p (mu.restrict (Omega : Set E))) := ⟨fun f g ↦
      Lp.ext (measure_mono_null (Set.subset_univ _) (by simp [hres]))⟩
    rw [Subsingleton.elim (u - W1p.const (meanL u)) 0,
      Subsingleton.elim (W1p.value u - Lp.const p (mu.restrict Omega) (meanL u)) 0]
    simp only [norm_zero]
    exact ⟨mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _),
      mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _)⟩
  · have hnorm : ‖u - W1p.const (meanL u)‖ ≤ c⁻¹ * ‖W1p.gradient u‖ := by
      rw [le_inv_mul_iff₀ hc]
      have hg : W1p.gradient (u - W1p.const (meanL u)) = W1p.gradient u := by
        rw [map_sub, W1p.gradient_const, sub_zero]
      rw [← hg]
      exact hle _ (sub_const_mean_mem_zeroMeanSubmodule hOmega u)
    have hval_eq : W1p.value (u - W1p.const (meanL u)) =
        W1p.value u - Lp.const p (mu.restrict Omega) (meanL u) := by
      rw [map_sub, W1p.value_const]
    have hval : ‖W1p.value u - Lp.const p (mu.restrict Omega) (meanL u)‖ ≤
        ‖u - W1p.const (meanL u)‖ := by
      rw [← hval_eq]
      exact W1p.norm_value_le _
    exact ⟨hnorm, hval.trans hnorm⟩

end PeetrePoincare

end Sobolev.PoincareQuotient
