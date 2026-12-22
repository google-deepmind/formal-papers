module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Finitely Additive Markov Kernels, Dual Operators, Invariant Charges, and Šidák Splitting

Develops finitely additive sub-Markov and Markov kernels (`FinitelyAdditiveSubMarkovKernel`) on an
arbitrary measurable space `(X, Σ)`, their dual continuous linear operators `T = P.funcOp` on
`BoundedBorelMap X ℝ` and `A = P.chargeOp` on `BoundedCharge X`, `n`-step convolution kernels
`P.pow n`, preservation of countable additivity for countably additive kernels, the discrete
Yosida–Hewitt kernel decomposition `P = P.caPart + P.pfaPart`, the Krylov–Bogolyubov–Šidák–Zhdanok
existence theorem for invariant probability charges (`exists_invariant_prob_charge`), and Šidák's
invariance splitting (`sidak_invariant_splitting`).

## Main definitions

- `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel`,
  `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.IsMarkov`,
  `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.IsCountablyAdditive`,
  `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.IsPurelyFinitelyAdditive`: finitely
  additive sub-Markov kernels on `(X, Σ)` and their structural predicates.
- `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.funcOp`,
  `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.chargeOp`: dual Markov operators `T` on
  `BoundedBorelMap X ℝ` and `A = T^*` on `BoundedCharge X`.
- `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.diracKernel`,
  `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.comp`,
  `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.pow`: identity kernel, convolution
  composition, and `n`-step convolution kernels.
- `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.caPart`,
  `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.pfaPart`: discrete Yosida–Hewitt kernel
  splitting.

## Main results

- `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_chargeOp`:
  preservation of countable additivity under the dual operator of a countably additive kernel.
- `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.exists_invariant_prob_charge`:
  existence of invariant finitely additive probability charges via weak* ultrafilter limits.
- `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.sidak_invariant_splitting`: Šidák's
  invariance splitting for Yosida–Hewitt components of invariant nonnegative charges.

## References

- Z. Šidák, *Integral representations for transition probabilities of Markov chains with a general
  state space*, Czechoslovak Math. J. 12 (1962), 492–522, `doi:10.21136/cmj.1962.100535`.
- K. Yosida and E. Hewitt, *Finitely Additive Measures*, Trans. Amer. Math. Soc. 72 (1952),
  46–66, `doi:10.1090/s0002-9947-1952-0045194-x`.
- N. Dunford and J. T. Schwartz, *Linear Operators, Part I: General Theory*, John Wiley & Sons,
  1958, ISBN `0-471-60848-3`.
- O. Hernández-Lerma and J. B. Lasserre, *Markov Chains and Invariant Probabilities*, Birkhäuser,
  2003, `doi:10.1007/978-3-0348-8024-4`.
* Alexander Zhdanok, Anna Khuruma, *Decompositions of finitely additive Markov chains and
  invariant measures in discrete space*, arXiv:2105.10418 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Finitely additive sub-Markov and Markov kernels -/

/-- A finitely additive sub-Markov kernel on `(X, Σ)`: a family `x ↦ P x : BoundedCharge X` of
nonnegative sub-probability charges (`P x Set.univ ≤ 1`) such that `x ↦ P x s` is measurable for
every measurable `s`. -/
structure FinitelyAdditiveSubMarkovKernel (X : Type*) [MeasurableSpace X] where
  /-- The underlying transition charge at each point `x : X`. -/
  toFun : X → BoundedCharge X
  /-- Nonnegativity of each transition charge. -/
  nonneg' : ∀ x, 0 ≤ toFun x
  /-- Sub-probability total-mass bound `P x Set.univ ≤ 1`. -/
  apply_univ_le_one' : ∀ x, toFun x Set.univ ≤ 1
  /-- Measurability of `x ↦ P x s` for every measurable set `s`. -/
  measurable_apply' : ∀ s, MeasurableSet s → Measurable fun x ↦ toFun x s

namespace FinitelyAdditiveSubMarkovKernel

section Basic

variable {X : Type*} [MeasurableSpace X]

/-- Function coercion viewing a sub-Markov kernel as a map `X → BoundedCharge X`. -/
instance instFunLike : FunLike (FinitelyAdditiveSubMarkovKernel X) X (BoundedCharge X) where
  coe := FinitelyAdditiveSubMarkovKernel.toFun
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

@[simp] theorem coe_mk (f : X → BoundedCharge X) (h1 h2 h3) :
    ⇑(mk f h1 h2 h3 : FinitelyAdditiveSubMarkovKernel X) = f := by rfl

theorem ext_iff {P Q : FinitelyAdditiveSubMarkovKernel X} :
    P = Q ↔ ∀ x s, MeasurableSet s → P x s = Q x s :=
  ⟨by rintro rfl _ _ _; rfl,
    fun h ↦ DFunLike.ext _ _ fun x ↦ BoundedCharge.ext fun s hs ↦ h x s hs⟩

@[ext] theorem ext {P Q : FinitelyAdditiveSubMarkovKernel X}
    (h : ∀ x s, MeasurableSet s → P x s = Q x s) : P = Q :=
  ext_iff.2 h

theorem nonneg (P : FinitelyAdditiveSubMarkovKernel X) (x : X) : 0 ≤ P x := P.nonneg' x

theorem apply_nonneg (P : FinitelyAdditiveSubMarkovKernel X) (x : X) (s : Set X) : 0 ≤ P x s :=
  BoundedCharge.nonneg_apply (P.nonneg x) s

theorem apply_univ_le_one (P : FinitelyAdditiveSubMarkovKernel X) (x : X) : P x Set.univ ≤ 1 :=
  P.apply_univ_le_one' x

theorem apply_le_one (P : FinitelyAdditiveSubMarkovKernel X) (x : X) (s : Set X) : P x s ≤ 1 :=
  (BoundedCharge.apply_le_univ_of_nonneg (P.nonneg x) s).trans (P.apply_univ_le_one x)

theorem norm_apply_le_one (P : FinitelyAdditiveSubMarkovKernel X) (x : X) : ‖P x‖ ≤ 1 := by
  rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (P.nonneg x)]
  exact P.apply_univ_le_one x

@[fun_prop] theorem measurable_apply (P : FinitelyAdditiveSubMarkovKernel X) {s : Set X}
    (hs : MeasurableSet s) : Measurable fun x ↦ P x s :=
  P.measurable_apply' s hs

/-- View `x ↦ P x s` as a `BoundedBorelMap X ℝ` for a measurable set `s`. -/
def toBoundedBorelMap (P : FinitelyAdditiveSubMarkovKernel X) (s : Set X)
    (hs : MeasurableSet s) : BoundedBorelMap X ℝ :=
  BoundedBorelMap.ofFunction (fun x ↦ P x s) (P.measurable_apply hs)
    ⟨1, zero_le_one, fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.apply_nonneg x s)]
      exact P.apply_le_one x s⟩

@[simp] theorem toBoundedBorelMap_apply (P : FinitelyAdditiveSubMarkovKernel X) {s : Set X}
    (hs : MeasurableSet s) (x : X) : P.toBoundedBorelMap s hs x = P x s := by
  rw [toBoundedBorelMap, BoundedBorelMap.ofFunction_apply]

theorem norm_toBoundedBorelMap_le (P : FinitelyAdditiveSubMarkovKernel X) {s : Set X}
    (hs : MeasurableSet s) : ‖P.toBoundedBorelMap s hs‖ ≤ 1 :=
  (BoundedBorelMap.norm_le zero_le_one).2 fun x ↦ by
    rw [toBoundedBorelMap_apply, Real.norm_eq_abs, abs_of_nonneg (P.apply_nonneg x s)]
    exact P.apply_le_one x s

/-- A sub-Markov kernel is Markov if `P x Set.univ = 1` for every `x : X`. -/
def IsMarkov (P : FinitelyAdditiveSubMarkovKernel X) : Prop := ∀ x : X, P x Set.univ = 1

theorem isMarkov_def (P : FinitelyAdditiveSubMarkovKernel X) :
    P.IsMarkov ↔ ∀ x : X, P x Set.univ = 1 := Iff.rfl

theorem IsMarkov.apply_univ {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov) (x : X) :
    P x Set.univ = 1 := hP x

theorem IsMarkov.norm_apply {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov) (x : X) :
    ‖P x‖ = 1 := by
  rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (P.nonneg x), hP.apply_univ x]

/-- A sub-Markov kernel is countably additive if `P x` is countably additive for every `x`. -/
def IsCountablyAdditive (P : FinitelyAdditiveSubMarkovKernel X) : Prop :=
  ∀ x : X, (P x).IsCountablyAdditive

theorem isCountablyAdditive_def (P : FinitelyAdditiveSubMarkovKernel X) :
    P.IsCountablyAdditive ↔ ∀ x : X, (P x).IsCountablyAdditive := Iff.rfl

/-- A sub-Markov kernel is purely finitely additive if `P x` is purely finitely additive for
every `x`. -/
def IsPurelyFinitelyAdditive (P : FinitelyAdditiveSubMarkovKernel X) : Prop :=
  ∀ x : X, (P x).IsPurelyFinitelyAdditive

theorem isPurelyFinitelyAdditive_def (P : FinitelyAdditiveSubMarkovKernel X) :
    P.IsPurelyFinitelyAdditive ↔ ∀ x : X, (P x).IsPurelyFinitelyAdditive := Iff.rfl

end Basic

/-! ### 2. Markov integral operators `T = P.funcOp` and `A = P.chargeOp` -/

section Operators

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_integral_kernel (P : FinitelyAdditiveSubMarkovKernel X)
    (f : BoundedBorelMap X ℝ) : Measurable fun x ↦ (P x).integral f := by
  obtain ⟨u, hu_mem, hu_tend⟩ :=
    mem_closure_iff_seq_limit.1 (SimpleFunc.denseRange_toBoundedBorelMapLM f)
  have hu_meas : ∀ n, Measurable fun x ↦ (P x).integral (u n) := fun n ↦ by
    obtain ⟨g, hg⟩ := hu_mem n
    have heq : (fun x ↦ (P x).integral (u n)) =
        fun x ↦ ∑ c ∈ g.range, P x (g ⁻¹' {c}) * c := by
      ext x
      rw [← hg, SimpleFunc.toBoundedBorelMapLM_apply, BoundedCharge.integral_toBoundedBorelMap,
        MeasureTheory.AddContent.integralSimple_apply]
      simp_rw [BoundedCharge.toAddContent_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun c _ ↦
      (P.measurable_apply (SimpleFunc.measurableSet_fiber g c)).mul_const c
  refine measurable_of_tendsto_metrizable hu_meas (tendsto_pi_nhds.2 fun x ↦ ?_)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu_tend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← BoundedCharge.integral_sub]
  calc |(P x).integral (u n - f)| ≤ ‖P x‖ * ‖u n - f‖ := BoundedCharge.abs_integral_le _ _
    _ ≤ 1 * ‖u n - f‖ := mul_le_mul_of_nonneg_right (P.norm_apply_le_one x) (norm_nonneg _)
    _ = dist (u n) f := by rw [one_mul, dist_eq_norm]
    _ < ε := hN n hn

/-- The Markov operator `T : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ` given by
`(P.funcOp f) x = (P x).integral f`. -/
def funcOp (P : FinitelyAdditiveSubMarkovKernel X) :
    BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedBorelMap.ofFunction (fun x ↦ (P x).integral f) (measurable_integral_kernel P f)
          ⟨‖f‖, norm_nonneg f, fun x ↦ by
            rw [Real.norm_eq_abs]
            calc |(P x).integral f| ≤ ‖P x‖ * ‖f‖ := BoundedCharge.abs_integral_le _ _
              _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (P.norm_apply_le_one x) (norm_nonneg f)
              _ = ‖f‖ := one_mul _⟩
      map_add' := fun f g ↦ BoundedBorelMap.ext fun x ↦ by
        simp [BoundedCharge.integral_add]
      map_smul' := fun c f ↦ BoundedBorelMap.ext fun x ↦ by
        simp [BoundedCharge.integral_smul] }
    1 fun f ↦ by
      rw [one_mul]
      refine (BoundedBorelMap.norm_le (norm_nonneg f)).2 fun x ↦ ?_
      change ‖BoundedBorelMap.ofFunction (fun x ↦ (P x).integral f) _ _ x‖ ≤ ‖f‖
      rw [BoundedBorelMap.ofFunction_apply, Real.norm_eq_abs]
      calc |(P x).integral f| ≤ ‖P x‖ * ‖f‖ := BoundedCharge.abs_integral_le _ _
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (P.norm_apply_le_one x) (norm_nonneg f)
        _ = ‖f‖ := one_mul _

@[simp] theorem funcOp_apply (P : FinitelyAdditiveSubMarkovKernel X)
    (f : BoundedBorelMap X ℝ) (x : X) : P.funcOp f x = (P x).integral f := by
  rw [funcOp, LinearMap.mkContinuous_apply]
  exact BoundedBorelMap.ofFunction_apply _ _ _ x

theorem norm_funcOp_le (P : FinitelyAdditiveSubMarkovKernel X) : ‖P.funcOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem funcOp_nonneg (P : FinitelyAdditiveSubMarkovKernel X) {f : BoundedBorelMap X ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ P.funcOp f x := by
  rw [funcOp_apply]; exact BoundedCharge.integral_nonneg (P.nonneg x) hf

theorem funcOp_mono (P : FinitelyAdditiveSubMarkovKernel X) {f g : BoundedBorelMap X ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : X) : P.funcOp f x ≤ P.funcOp g x := by
  rw [funcOp_apply, funcOp_apply]; exact BoundedCharge.integral_mono (P.nonneg x) hfg

@[simp] theorem funcOp_indicator (P : FinitelyAdditiveSubMarkovKernel X) {s : Set X}
    (hs : MeasurableSet s) :
    P.funcOp (BoundedBorelMap.indicator s hs) = P.toBoundedBorelMap s hs :=
  BoundedBorelMap.ext fun x ↦ by rw [funcOp_apply, BoundedCharge.integral_indicator,
    toBoundedBorelMap_apply]

theorem funcOp_const (P : FinitelyAdditiveSubMarkovKernel X) (c : ℝ) (x : X) :
    P.funcOp (BoundedBorelMap.const c) x = c * P x Set.univ := by
  rw [funcOp_apply, BoundedCharge.integral_const]

theorem funcOp_const_one {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov) :
    P.funcOp (BoundedBorelMap.const 1) = BoundedBorelMap.const 1 :=
  BoundedBorelMap.ext fun x ↦ by rw [funcOp_const, hP.apply_univ x, mul_one,
    BoundedBorelMap.const_apply]

theorem norm_funcOp_eq_one [Nonempty X] {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsMarkov) : ‖P.funcOp‖ = 1 := by
  refine le_antisymm P.norm_funcOp_le ?_
  have hnorm1 : ‖(BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap X ℝ)‖ = 1 := by
    rw [BoundedBorelMap.norm_const, norm_one]
  calc (1 : ℝ) = ‖(BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap X ℝ)‖ := hnorm1.symm
    _ = ‖P.funcOp (BoundedBorelMap.const 1)‖ := by rw [funcOp_const_one hP]
    _ ≤ ‖P.funcOp‖ * ‖(BoundedBorelMap.const (1 : ℝ) : BoundedBorelMap X ℝ)‖ := P.funcOp.le_opNorm _
    _ = ‖P.funcOp‖ := by rw [hnorm1, mul_one]

/-- The dual Markov operator `A = T^* : BoundedCharge X →L[ℝ] BoundedCharge X`, satisfying
`(P.chargeOp μ).integral f = μ.integral (P.funcOp f)` and `(P.chargeOp μ) s = ∫ P x s dμ(x)`. -/
def chargeOp (P : FinitelyAdditiveSubMarkovKernel X) : BoundedCharge X →L[ℝ] BoundedCharge X :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ BoundedCharge.dualEquiv.symm (μ.toDualCLM.comp P.funcOp)
      map_add' := fun μ ν ↦ by
        rw [BoundedCharge.toDualCLM_add, ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c μ ↦ by
        rw [BoundedCharge.toDualCLM_smul, ContinuousLinearMap.smul_comp, map_smul,
          RingHom.id_apply] }
    1 fun μ ↦ by
      rw [one_mul]
      change ‖BoundedCharge.dualEquiv.symm (μ.toDualCLM.comp P.funcOp)‖ ≤ ‖μ‖
      rw [LinearIsometryEquiv.norm_map]
      calc ‖μ.toDualCLM.comp P.funcOp‖ ≤ ‖μ.toDualCLM‖ * ‖P.funcOp‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖μ‖ * 1 := by
            rw [BoundedCharge.norm_toDualCLM]
            exact mul_le_mul_of_nonneg_left P.norm_funcOp_le (norm_nonneg μ)
        _ = ‖μ‖ := mul_one _

@[simp] theorem chargeOp_integral (P : FinitelyAdditiveSubMarkovKernel X) (μ : BoundedCharge X)
    (f : BoundedBorelMap X ℝ) : (P.chargeOp μ).integral f = μ.integral (P.funcOp f) := by
  rw [← BoundedCharge.dualEquiv_apply, chargeOp, LinearMap.mkContinuous_apply]
  change BoundedCharge.dualEquiv
    (BoundedCharge.dualEquiv.symm (μ.toDualCLM.comp P.funcOp)) f = μ.integral (P.funcOp f)
  rw [BoundedCharge.dualEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    BoundedCharge.integral_def]

theorem chargeOp_apply (P : FinitelyAdditiveSubMarkovKernel X) (μ : BoundedCharge X)
    {s : Set X} (hs : MeasurableSet s) :
    P.chargeOp μ s = μ.integral (P.toBoundedBorelMap s hs) := by
  rw [← BoundedCharge.integral_indicator (P.chargeOp μ) hs, chargeOp_integral, funcOp_indicator]

theorem norm_chargeOp_le (P : FinitelyAdditiveSubMarkovKernel X) : ‖P.chargeOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_chargeOp_apply_le (P : FinitelyAdditiveSubMarkovKernel X) (μ : BoundedCharge X) :
    ‖P.chargeOp μ‖ ≤ ‖μ‖ :=
  (P.chargeOp.le_opNorm μ).trans (by
    simpa using mul_le_mul_of_nonneg_right P.norm_chargeOp_le (norm_nonneg μ))

theorem chargeOp_nonneg (P : FinitelyAdditiveSubMarkovKernel X) {μ : BoundedCharge X}
    (hμ : 0 ≤ μ) : 0 ≤ P.chargeOp μ := fun s hs ↦ by
  rw [chargeOp_apply P μ hs]
  exact BoundedCharge.integral_nonneg hμ fun x ↦ by
    rw [toBoundedBorelMap_apply]; exact P.apply_nonneg x s

theorem chargeOp_mono (P : FinitelyAdditiveSubMarkovKernel X) {μ ν : BoundedCharge X}
    (hμν : μ ≤ ν) : P.chargeOp μ ≤ P.chargeOp ν := by
  rw [← sub_nonneg, ← map_sub]
  exact P.chargeOp_nonneg (sub_nonneg.2 hμν)

@[simp] theorem chargeOp_apply_univ_of_isMarkov {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsMarkov) (μ : BoundedCharge X) : P.chargeOp μ Set.univ = μ Set.univ := by
  rw [← BoundedCharge.integral_indicator (P.chargeOp μ) MeasurableSet.univ, chargeOp_integral,
    BoundedBorelMap.indicator_univ, funcOp_const_one hP, BoundedCharge.integral_const, one_mul]

theorem norm_chargeOp_apply_of_isMarkov_of_nonneg {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsMarkov) {μ : BoundedCharge X} (hμ : 0 ≤ μ) : ‖P.chargeOp μ‖ = ‖μ‖ := by
  rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (P.chargeOp_nonneg hμ),
    BoundedCharge.norm_eq_apply_univ_of_nonneg hμ, chargeOp_apply_univ_of_isMarkov hP μ]

theorem norm_chargeOp_eq_one [Nonempty X] {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsMarkov) : ‖P.chargeOp‖ = 1 := by
  refine le_antisymm P.norm_chargeOp_le ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hdirac : ‖P.chargeOp (BoundedCharge.dirac x₀)‖ = 1 := by
    rw [norm_chargeOp_apply_of_isMarkov_of_nonneg hP (BoundedCharge.dirac_nonneg x₀),
      BoundedCharge.norm_dirac]
  calc (1 : ℝ) = ‖P.chargeOp (BoundedCharge.dirac x₀)‖ := hdirac.symm
    _ ≤ ‖P.chargeOp‖ * ‖BoundedCharge.dirac x₀‖ := P.chargeOp.le_opNorm _
    _ = ‖P.chargeOp‖ := by rw [BoundedCharge.norm_dirac, mul_one]

@[simp] theorem chargeOp_dirac (P : FinitelyAdditiveSubMarkovKernel X) (x : X) :
    P.chargeOp (BoundedCharge.dirac x) = P x :=
  BoundedCharge.ext fun s hs ↦ by
    rw [chargeOp_apply P _ hs, BoundedCharge.integral_dirac, toBoundedBorelMap_apply]

private theorem isCountablyAdditive_chargeOp_of_nonneg
    {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsCountablyAdditive)
    {μ : BoundedCharge X} (hμ0 : 0 ≤ μ) (hμca : μ.IsCountablyAdditive) :
    (P.chargeOp μ).IsCountablyAdditive := by
  refine (BoundedCharge.isCountablyAdditive_iff_tendsto_zero_of_nonneg
    (P.chargeOp_nonneg hμ0)).2 fun s hs hm h0 ↦ ?_
  let ν : Measure X := μ.toMeasure hμ0 hμca
  have hval (n : ℕ) : P.chargeOp μ (s n) = ∫ x, P x (s n) ∂ν := by
    rw [chargeOp_apply P μ (hs n), BoundedCharge.integral_eq_bochner hμ0 hμca]
    dsimp only [ν]
    simp_rw [toBoundedBorelMap_apply]
  simp_rw [hval]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x ↦ P x (s n)) ν :=
    (P.measurable_apply (hs n)).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂ν, ‖P x (s n)‖ ≤ (1 : ℝ) :=
    ae_of_all ν fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.apply_nonneg x (s n))]
      exact P.apply_le_one x (s n)
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ P x (s n)) atTop (𝓝 0) :=
    ae_of_all ν fun x ↦ BoundedCharge.tendsto_zero_of_isCountablyAdditive (hP x) hm hs h0
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hmeas (integrable_const (1 : ℝ)) hbound hlim

/-- If `P` is a countably additive kernel, then `P.chargeOp` preserves countable additivity:
`A(ca(X, Σ)) ⊆ ca(X, Σ)`. -/
theorem isCountablyAdditive_chargeOp {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsCountablyAdditive) {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    (P.chargeOp μ).IsCountablyAdditive := by
  rw [← BoundedCharge.posPart_sub_negPart μ, map_sub]
  exact (isCountablyAdditive_chargeOp_of_nonneg hP (BoundedCharge.posPart_nonneg μ)
    hμ.posPart).sub (isCountablyAdditive_chargeOp_of_nonneg hP (BoundedCharge.negPart_nonneg μ)
      hμ.negPart)

end Operators

/-! ### 3. Kernel composition and `n`-step convolution kernels -/

section CompositionAndPowers

variable {X : Type*} [MeasurableSpace X]

variable (X) in
/-- The identity (Dirac) Markov kernel `x ↦ BoundedCharge.dirac x`. -/
def diracKernel : FinitelyAdditiveSubMarkovKernel X where
  toFun := BoundedCharge.dirac
  nonneg' := BoundedCharge.dirac_nonneg
  apply_univ_le_one' x := by
    rw [BoundedCharge.dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x)]
  measurable_apply' s hs := by
    have heq : (fun x : X ↦ BoundedCharge.dirac x s) = s.indicator 1 :=
      funext fun x ↦ BoundedCharge.dirac_apply x hs
    rw [heq]
    exact measurable_one.indicator hs

@[simp] theorem diracKernel_apply (x : X) : diracKernel X x = BoundedCharge.dirac x := by
  rw [diracKernel]; rfl

theorem diracKernel_isMarkov : (diracKernel X).IsMarkov := fun x ↦ by
  rw [diracKernel_apply, BoundedCharge.dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x)]

theorem diracKernel_isCountablyAdditive : (diracKernel X).IsCountablyAdditive := fun x ↦ by
  rw [diracKernel_apply]; exact BoundedCharge.isCountablyAdditive_dirac x

@[simp] theorem funcOp_diracKernel :
    (diracKernel X).funcOp = ContinuousLinearMap.id ℝ (BoundedBorelMap X ℝ) :=
  ContinuousLinearMap.ext fun f ↦ BoundedBorelMap.ext fun x ↦ by
    rw [funcOp_apply, diracKernel_apply, BoundedCharge.integral_dirac,
      ContinuousLinearMap.id_apply]

@[simp] theorem chargeOp_diracKernel :
    (diracKernel X).chargeOp = ContinuousLinearMap.id ℝ (BoundedCharge X) :=
  ContinuousLinearMap.ext fun μ ↦ BoundedCharge.ext fun s hs ↦ by
    rw [← BoundedCharge.integral_indicator ((diracKernel X).chargeOp μ) hs,
      chargeOp_integral, funcOp_diracKernel, ContinuousLinearMap.id_apply,
      BoundedCharge.integral_indicator, ContinuousLinearMap.id_apply]

/-- Convolution composition `(P.comp Q) x E = ∫ Q y E P(x, dy) = Q.chargeOp (P x) E` of two
sub-Markov kernels `P` and `Q`. -/
def comp (P Q : FinitelyAdditiveSubMarkovKernel X) : FinitelyAdditiveSubMarkovKernel X where
  toFun x := Q.chargeOp (P x)
  nonneg' x := Q.chargeOp_nonneg (P.nonneg x)
  apply_univ_le_one' x := by
    calc Q.chargeOp (P x) Set.univ ≤ ‖Q.chargeOp (P x)‖ :=
          (le_abs_self _).trans (BoundedCharge.abs_apply_le_norm _ _)
      _ ≤ ‖P x‖ := Q.norm_chargeOp_apply_le (P x)
      _ ≤ 1 := P.norm_apply_le_one x
  measurable_apply' s hs := by
    have heq : (fun x ↦ Q.chargeOp (P x) s) =
        fun x ↦ P.funcOp (Q.toBoundedBorelMap s hs) x :=
      funext fun x ↦ by rw [Q.chargeOp_apply (P x) hs, P.funcOp_apply]
    rw [heq]
    exact (P.funcOp (Q.toBoundedBorelMap s hs)).measurable

@[simp] theorem comp_apply_charge (P Q : FinitelyAdditiveSubMarkovKernel X) (x : X) :
    P.comp Q x = Q.chargeOp (P x) := by
  rw [comp]; rfl

theorem comp_apply (P Q : FinitelyAdditiveSubMarkovKernel X) (x : X) {s : Set X}
    (hs : MeasurableSet s) : P.comp Q x s = (P x).integral (Q.toBoundedBorelMap s hs) := by
  rw [comp_apply_charge, Q.chargeOp_apply (P x) hs]

theorem funcOp_comp (P Q : FinitelyAdditiveSubMarkovKernel X) :
    (P.comp Q).funcOp = P.funcOp.comp Q.funcOp :=
  ContinuousLinearMap.ext fun f ↦ BoundedBorelMap.ext fun x ↦ by
    rw [funcOp_apply, comp_apply_charge, Q.chargeOp_integral, ContinuousLinearMap.comp_apply,
      P.funcOp_apply]

theorem chargeOp_comp (P Q : FinitelyAdditiveSubMarkovKernel X) :
    (P.comp Q).chargeOp = Q.chargeOp.comp P.chargeOp :=
  ContinuousLinearMap.ext fun μ ↦ BoundedCharge.ext fun s hs ↦ by
    rw [← BoundedCharge.integral_indicator ((P.comp Q).chargeOp μ) hs, chargeOp_integral,
      funcOp_comp, ContinuousLinearMap.comp_apply, ← P.chargeOp_integral,
      ContinuousLinearMap.comp_apply, ← BoundedCharge.integral_indicator (Q.chargeOp _) hs,
      Q.chargeOp_integral]

theorem IsMarkov.comp {P Q : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov)
    (hQ : Q.IsMarkov) : (P.comp Q).IsMarkov := fun x ↦ by
  rw [comp_apply_charge, chargeOp_apply_univ_of_isMarkov hQ, hP.apply_univ x]

theorem IsCountablyAdditive.comp {P Q : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsCountablyAdditive) (hQ : Q.IsCountablyAdditive) :
    (P.comp Q).IsCountablyAdditive := fun x ↦ by
  rw [comp_apply_charge]; exact isCountablyAdditive_chargeOp hQ (hP x)

/-- The `n`-step convolution kernel `P.pow n`, with `P.pow 0 = diracKernel X` and
`P.pow (n + 1) = P.comp (P.pow n)`, i.e. `(P.pow (n + 1)) x E = ∫ (P.pow n) y E P(x, dy)`. -/
def pow (P : FinitelyAdditiveSubMarkovKernel X) : ℕ → FinitelyAdditiveSubMarkovKernel X
  | 0 => diracKernel X
  | n + 1 => P.comp (P.pow n)

@[simp] theorem pow_zero (P : FinitelyAdditiveSubMarkovKernel X) : P.pow 0 = diracKernel X := by
  rw [pow]

@[simp] theorem pow_succ (P : FinitelyAdditiveSubMarkovKernel X) (n : ℕ) :
    P.pow (n + 1) = P.comp (P.pow n) := by
  rw [pow]

@[simp] theorem comp_diracKernel (P : FinitelyAdditiveSubMarkovKernel X) :
    P.comp (diracKernel X) = P :=
  ext fun x s hs ↦ by
    rw [comp_apply_charge, chargeOp_diracKernel, ContinuousLinearMap.id_apply]

theorem pow_one (P : FinitelyAdditiveSubMarkovKernel X) : P.pow 1 = P := by
  rw [pow_succ, pow_zero, comp_diracKernel]

theorem pow_succ_apply (P : FinitelyAdditiveSubMarkovKernel X) (n : ℕ) (x : X) {s : Set X}
    (hs : MeasurableSet s) :
    P.pow (n + 1) x s = (P x).integral ((P.pow n).toBoundedBorelMap s hs) := by
  rw [pow_succ, comp_apply P (P.pow n) x hs]

@[simp] theorem funcOp_pow (P : FinitelyAdditiveSubMarkovKernel X) (n : ℕ) :
    (P.pow n).funcOp = P.funcOp ^ n := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ, funcOp_comp, ih, _root_.pow_succ', ContinuousLinearMap.mul_def]

@[simp] theorem chargeOp_pow (P : FinitelyAdditiveSubMarkovKernel X) (n : ℕ) :
    (P.pow n).chargeOp = P.chargeOp ^ n := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ, chargeOp_comp, ih, _root_.pow_succ, ContinuousLinearMap.mul_def]

theorem chargeOp_pow_apply (P : FinitelyAdditiveSubMarkovKernel X) (n : ℕ) (μ : BoundedCharge X)
    {s : Set X} (hs : MeasurableSet s) :
    (P.chargeOp ^ n) μ s = μ.integral ((P.pow n).toBoundedBorelMap s hs) := by
  rw [← chargeOp_pow, chargeOp_apply (P.pow n) μ hs]

theorem IsMarkov.pow {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov) (n : ℕ) :
    (P.pow n).IsMarkov := by
  induction n with
  | zero => exact diracKernel_isMarkov
  | succ n ih => rw [pow_succ]; exact hP.comp ih

theorem IsCountablyAdditive.pow {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsCountablyAdditive) (n : ℕ) : (P.pow n).IsCountablyAdditive := by
  induction n with
  | zero => exact diracKernel_isCountablyAdditive
  | succ n ih => rw [pow_succ]; exact hP.comp ih

end CompositionAndPowers

/-! ### 4. Discrete Yosida–Hewitt kernel decomposition -/

section DiscreteDecomposition

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- The countably additive sub-Markov component `P.caPart x = (P x).caPart` on a discrete
measurable space. -/
def caPart (P : FinitelyAdditiveSubMarkovKernel X) : FinitelyAdditiveSubMarkovKernel X where
  toFun x := (P x).caPart
  nonneg' x := BoundedCharge.caPart_nonneg_of_nonneg (P.nonneg x)
  apply_univ_le_one' x :=
    ((BoundedCharge.caPart_le_of_nonneg (P.nonneg x)) Set.univ .of_discrete).trans
      (P.apply_univ_le_one x)
  measurable_apply' _ _ := Measurable.of_discrete

/-- The purely finitely additive sub-Markov component `P.pfaPart x = (P x).pfaPart` on a
discrete measurable space. -/
def pfaPart (P : FinitelyAdditiveSubMarkovKernel X) : FinitelyAdditiveSubMarkovKernel X where
  toFun x := (P x).pfaPart
  nonneg' x := BoundedCharge.pfaPart_nonneg_of_nonneg (P.nonneg x)
  apply_univ_le_one' x :=
    ((BoundedCharge.pfaPart_le_of_nonneg (P.nonneg x)) Set.univ .of_discrete).trans
      (P.apply_univ_le_one x)
  measurable_apply' _ _ := Measurable.of_discrete

@[simp] theorem caPart_apply (P : FinitelyAdditiveSubMarkovKernel X) (x : X) :
    P.caPart x = (P x).caPart := by rw [caPart]; rfl

@[simp] theorem pfaPart_apply (P : FinitelyAdditiveSubMarkovKernel X) (x : X) :
    P.pfaPart x = (P x).pfaPart := by rw [pfaPart]; rfl

theorem caPart_add_pfaPart_apply (P : FinitelyAdditiveSubMarkovKernel X) (x : X) :
    P.caPart x + P.pfaPart x = P x := by
  rw [caPart_apply, pfaPart_apply, BoundedCharge.caPart_add_pfaPart]

theorem isCountablyAdditive_caPart (P : FinitelyAdditiveSubMarkovKernel X) :
    P.caPart.IsCountablyAdditive := fun x ↦ by
  rw [caPart_apply]; exact BoundedCharge.isCountablyAdditive_caPart (P x)

theorem isPurelyFinitelyAdditive_pfaPart (P : FinitelyAdditiveSubMarkovKernel X) :
    P.pfaPart.IsPurelyFinitelyAdditive := fun x ↦ by
  rw [pfaPart_apply]; exact BoundedCharge.isPurelyFinitelyAdditive_pfaPart (P x)

theorem funcOp_eq_caPart_add_pfaPart (P : FinitelyAdditiveSubMarkovKernel X) :
    P.funcOp = P.caPart.funcOp + P.pfaPart.funcOp :=
  ContinuousLinearMap.ext fun f ↦ BoundedBorelMap.ext fun x ↦ by
    rw [funcOp_apply, add_apply, BoundedBorelMap.add_apply, funcOp_apply, funcOp_apply,
      caPart_apply, pfaPart_apply, ← BoundedCharge.add_integral, BoundedCharge.caPart_add_pfaPart]

theorem chargeOp_eq_caPart_add_pfaPart (P : FinitelyAdditiveSubMarkovKernel X) :
    P.chargeOp = P.caPart.chargeOp + P.pfaPart.chargeOp :=
  ContinuousLinearMap.ext fun μ ↦ BoundedCharge.ext fun s hs ↦ by
    rw [← BoundedCharge.integral_indicator (P.chargeOp μ) hs, chargeOp_integral,
      funcOp_eq_caPart_add_pfaPart, add_apply, BoundedCharge.integral_add,
      ← P.caPart.chargeOp_integral, ← P.pfaPart.chargeOp_integral,
      BoundedCharge.integral_indicator, BoundedCharge.integral_indicator, add_apply, add_apply]

end DiscreteDecomposition

/-! ### 5. Krylov–Bogolyubov–Šidák–Zhdanok existence and Šidák splitting -/

section InvariantCharges

variable {X : Type*} [MeasurableSpace X]

private theorem cesaro_nonneg (P : FinitelyAdditiveSubMarkovKernel X)
    (μ₀ : BoundedCharge X) (hμ₀ : 0 ≤ μ₀) (N : ℕ) :
    0 ≤ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (P.chargeOp ^ k) μ₀ := by
  refine smul_nonneg (inv_nonneg.2 (by positivity)) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← chargeOp_pow]
  exact (P.pow k).chargeOp_nonneg hμ₀

private theorem cesaro_univ {P : FinitelyAdditiveSubMarkovKernel X} (hP : P.IsMarkov)
    (μ₀ : BoundedCharge X) (hμ₀ : μ₀ Set.univ = 1) (N : ℕ) :
    (((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (P.chargeOp ^ k) μ₀) Set.univ = 1 := by
  have hk_univ (k : ℕ) : (P.chargeOp ^ k) μ₀ Set.univ = 1 := by
    rw [← chargeOp_pow, chargeOp_apply_univ_of_isMarkov (hP.pow k) μ₀, hμ₀]
  simp only [smul_apply, smul_eq_mul, BoundedCharge.finset_sum_apply, hk_univ,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

private theorem cesaro_sub_chargeOp (P : FinitelyAdditiveSubMarkovKernel X)
    (μ₀ : BoundedCharge X) (N : ℕ) :
    let bar : BoundedCharge X :=
      ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (P.chargeOp ^ k) μ₀
    P.chargeOp bar - bar = ((N + 1 : ℝ)⁻¹) • ((P.chargeOp ^ (N + 1)) μ₀ - μ₀) := by
  intro bar
  dsimp only [bar]
  rw [map_smul, map_sum, ← smul_sub]
  congr 1
  have hterm (k : ℕ) : P.chargeOp ((P.chargeOp ^ k) μ₀) = (P.chargeOp ^ (k + 1)) μ₀ := by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp_rw [hterm]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_range_sub (fun k ↦ (P.chargeOp ^ k) μ₀) (N + 1)

/-- **Krylov–Bogolyubov–Šidák–Zhdanok theorem**: every finitely additive Markov kernel on a
nonempty measurable space `(X, Σ)` admits an invariant finitely additive probability charge
`μ ≥ 0`, `μ Set.univ = 1`, `P.chargeOp μ = μ`. -/
theorem exists_invariant_prob_charge [Nonempty X] {P : FinitelyAdditiveSubMarkovKernel X}
    (hP : P.IsMarkov) :
    ∃ μ : BoundedCharge X, 0 ≤ μ ∧ μ Set.univ = 1 ∧ P.chargeOp μ = μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let μ₀ : BoundedCharge X := BoundedCharge.dirac x₀
  have hμ₀0 : 0 ≤ μ₀ := BoundedCharge.dirac_nonneg x₀
  have hμ₀1 : μ₀ Set.univ = 1 := by
    simp [μ₀, BoundedCharge.dirac_apply_of_mem x₀ MeasurableSet.univ (Set.mem_univ x₀)]
  let bar : ℕ → BoundedCharge X :=
    fun N ↦ ((N + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (N + 1), (P.chargeOp ^ k) μ₀
  have hbar_nonneg (N : ℕ) : 0 ≤ bar N := cesaro_nonneg P μ₀ hμ₀0 N
  have hbar_univ (N : ℕ) : bar N Set.univ = 1 := cesaro_univ hP μ₀ hμ₀1 N
  have hbar_norm (N : ℕ) : ‖bar N‖ ≤ 1 := by
    rw [BoundedCharge.norm_eq_apply_univ_of_nonneg (hbar_nonneg N), hbar_univ N]
  obtain ⟨U, μ, hU_top, _, hU_lim⟩ := BoundedCharge.exists_weakStar_ultrafilter_limit bar hbar_norm
  have hμ0 : 0 ≤ μ := fun s hs ↦ by
    have hge : ∀ N, 0 ≤ (bar N).integral (BoundedBorelMap.indicator s hs) := fun N ↦ by
      rw [BoundedCharge.integral_indicator]; exact hbar_nonneg N s hs
    simpa [BoundedCharge.integral_indicator] using
      ge_of_tendsto (hU_lim (BoundedBorelMap.indicator s hs)) (Eventually.of_forall hge)
  have hμ1 : μ Set.univ = 1 := by
    have heq : ∀ N, (bar N).integral (BoundedBorelMap.const 1) = 1 := fun N ↦ by
      rw [BoundedCharge.integral_const, one_mul, hbar_univ N]
    have htend : Tendsto (fun N ↦ (bar N).integral (BoundedBorelMap.const 1)) U (𝓝 1) := by
      simp_rw [heq]; exact tendsto_const_nhds
    have hlim := hU_lim (BoundedBorelMap.const 1)
    rw [BoundedCharge.integral_const, one_mul] at hlim
    exact tendsto_nhds_unique hlim htend
  have hμ_inv : P.chargeOp μ = μ := by
    refine BoundedCharge.ext fun s hs ↦ ?_
    let f := BoundedBorelMap.indicator s hs
    have hdiff_bound (N : ℕ) :
        ‖(bar N).integral (P.funcOp f) - (bar N).integral f‖ ≤ 2 * ‖f‖ / (N + 1 : ℝ) := by
      rw [← chargeOp_integral P (bar N) f, ← BoundedCharge.sub_integral,
        cesaro_sub_chargeOp P μ₀ N, BoundedCharge.smul_integral, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.2 (by positivity)), inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc |((P.chargeOp ^ (N + 1)) μ₀ - μ₀).integral f|
          ≤ ‖(P.chargeOp ^ (N + 1)) μ₀ - μ₀‖ * ‖f‖ := BoundedCharge.abs_integral_le _ _
        _ ≤ (‖(P.chargeOp ^ (N + 1)) μ₀‖ + ‖μ₀‖) * ‖f‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg f)
        _ ≤ (1 + 1) * ‖f‖ := by
            gcongr
            · rw [← chargeOp_pow]
              exact ((P.pow (N + 1)).norm_chargeOp_apply_le μ₀).trans
                (by simp [μ₀, BoundedCharge.norm_dirac])
            · simp [μ₀, BoundedCharge.norm_dirac]
        _ = 2 * ‖f‖ := by ring
    have hzero_atTop : Tendsto (fun N : ℕ ↦ 2 * ‖f‖ / (N + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiff_zero :
        Tendsto (fun N ↦ (bar N).integral (P.funcOp f) - (bar N).integral f) U (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hzero_atTop.mono_left hU_top)
          (fun N ↦ norm_nonneg _) hdiff_bound
    have hdiff_lim :
        Tendsto (fun N ↦ (bar N).integral (P.funcOp f) - (bar N).integral f) U
          (𝓝 (μ.integral (P.funcOp f) - μ.integral f)) :=
      (hU_lim (P.funcOp f)).sub (hU_lim f)
    have heq := sub_eq_zero.1 (tendsto_nhds_unique hdiff_lim hdiff_zero)
    rw [BoundedCharge.integral_indicator] at heq
    rw [chargeOp_apply P μ hs]
    simpa [f, funcOp_indicator] using heq
  exact ⟨μ, hμ0, hμ1, hμ_inv⟩

/-- **Šidák's invariance splitting theorem**: if `P` is a countably additive Markov kernel and
`μ ≥ 0` is `P.chargeOp`-invariant (`P.chargeOp μ = μ`), then both Yosida–Hewitt components
`μ.caPart` and `μ.pfaPart` are individually `P.chargeOp`-invariant. -/
theorem sidak_invariant_splitting {P : FinitelyAdditiveSubMarkovKernel X}
    (hPca : P.IsCountablyAdditive) (hPm : P.IsMarkov) {μ : BoundedCharge X} (hμ0 : 0 ≤ μ)
    (hμinv : P.chargeOp μ = μ) :
    P.chargeOp μ.caPart = μ.caPart ∧ P.chargeOp μ.pfaPart = μ.pfaPart := by
  have hca_ca : (P.chargeOp μ.caPart).IsCountablyAdditive :=
    isCountablyAdditive_chargeOp hPca (BoundedCharge.isCountablyAdditive_caPart μ)
  have hca0 : 0 ≤ P.chargeOp μ.caPart :=
    P.chargeOp_nonneg (BoundedCharge.caPart_nonneg_of_nonneg hμ0)
  have hpfa0 : 0 ≤ P.chargeOp μ.pfaPart :=
    P.chargeOp_nonneg (BoundedCharge.pfaPart_nonneg_of_nonneg hμ0)
  have hsum :
      (P.chargeOp μ.caPart + (P.chargeOp μ.pfaPart).caPart) + (P.chargeOp μ.pfaPart).pfaPart =
        μ := by
    calc (P.chargeOp μ.caPart + (P.chargeOp μ.pfaPart).caPart) + (P.chargeOp μ.pfaPart).pfaPart
        = P.chargeOp μ.caPart +
            ((P.chargeOp μ.pfaPart).caPart + (P.chargeOp μ.pfaPart).pfaPart) := by abel
      _ = P.chargeOp μ.caPart + P.chargeOp μ.pfaPart := by
            rw [BoundedCharge.caPart_add_pfaPart]
      _ = P.chargeOp (μ.caPart + μ.pfaPart) := (map_add P.chargeOp _ _).symm
      _ = P.chargeOp μ := by rw [BoundedCharge.caPart_add_pfaPart]
      _ = μ := hμinv
  have huniq := BoundedCharge.eq_caPart_and_pfaPart hsum
    (hca_ca.add (BoundedCharge.isCountablyAdditive_caPart _))
    (BoundedCharge.isPurelyFinitelyAdditive_pfaPart _)
  have hca_eq : P.chargeOp μ.caPart + (P.chargeOp μ.pfaPart).caPart = μ.caPart := huniq.1
  have hpfa_ca_nonneg : 0 ≤ (P.chargeOp μ.pfaPart).caPart :=
    BoundedCharge.caPart_nonneg_of_nonneg hpfa0
  have hpfa_ca_univ : (P.chargeOp μ.pfaPart).caPart Set.univ = 0 := by
    have hsum_univ := congrArg (fun τ : BoundedCharge X ↦ τ Set.univ) hca_eq
    rw [add_apply, chargeOp_apply_univ_of_isMarkov hPm] at hsum_univ
    linarith
  have hpfa_ca_zero : (P.chargeOp μ.pfaPart).caPart = 0 := by
    rw [← norm_eq_zero, BoundedCharge.norm_eq_apply_univ_of_nonneg hpfa_ca_nonneg, hpfa_ca_univ]
  have hAca : P.chargeOp μ.caPart = μ.caPart := by
    simpa [hpfa_ca_zero] using hca_eq
  have hApfa : P.chargeOp μ.pfaPart = μ.pfaPart := by
    have htot : P.chargeOp μ.caPart + P.chargeOp μ.pfaPart = μ.caPart + μ.pfaPart := by
      calc P.chargeOp μ.caPart + P.chargeOp μ.pfaPart
          = P.chargeOp (μ.caPart + μ.pfaPart) := (map_add P.chargeOp _ _).symm
        _ = P.chargeOp μ := by rw [BoundedCharge.caPart_add_pfaPart]
        _ = μ := hμinv
        _ = μ.caPart + μ.pfaPart := (BoundedCharge.caPart_add_pfaPart μ).symm
    rw [hAca] at htot
    exact add_left_cancel htot
  exact ⟨hAca, hApfa⟩

end InvariantCharges

/-! ### 6. Bridge from Mathlib `ProbabilityTheory.Kernel` -/

section KernelBridge

variable {X : Type*} [MeasurableSpace X]

/-- View a Mathlib Markov kernel `κ : ProbabilityTheory.Kernel X X` as a
`FinitelyAdditiveSubMarkovKernel X`. -/
def ofKernel (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ] :
    FinitelyAdditiveSubMarkovKernel X where
  toFun x := BoundedCharge.ofMeasure (κ x)
  nonneg' x := BoundedCharge.ofMeasure_nonneg (κ x)
  apply_univ_le_one' x := by
    rw [BoundedCharge.ofMeasure_apply (κ x) MeasurableSet.univ, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  measurable_apply' s hs := by
    simp_rw [BoundedCharge.ofMeasure_apply _ hs, measureReal_def]
    exact (κ.measurable_coe hs).ennreal_toReal

@[simp] theorem ofKernel_apply (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (x : X) :
    ofKernel κ x = BoundedCharge.ofMeasure (κ x) := by
  rw [ofKernel]; rfl

theorem ofKernel_isMarkov (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] : (ofKernel κ).IsMarkov := fun x ↦ by
  rw [ofKernel_apply, BoundedCharge.ofMeasure_apply (κ x) MeasurableSet.univ, measureReal_def,
    measure_univ, ENNReal.toReal_one]

theorem ofKernel_isCountablyAdditive (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] : (ofKernel κ).IsCountablyAdditive := fun x ↦ by
  rw [ofKernel_apply]; exact BoundedCharge.isCountablyAdditive_ofMeasure (κ x)

theorem funcOp_ofKernel_apply (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (f : BoundedBorelMap X ℝ) (x : X) :
    (ofKernel κ).funcOp f x = ∫ y, f y ∂(κ x) := by
  rw [funcOp_apply, ofKernel_apply, BoundedCharge.integral_ofMeasure]

theorem chargeOp_ofKernel_ofMeasure (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (ν : Measure X) [IsFiniteMeasure ν] :
    (ofKernel κ).chargeOp (BoundedCharge.ofMeasure ν) = BoundedCharge.ofMeasure (ν.bind κ) :=
  BoundedCharge.ext fun s hs ↦ by
    rw [chargeOp_apply _ _ hs, BoundedCharge.integral_ofMeasure, BoundedCharge.ofMeasure_apply _ hs]
    simp_rw [toBoundedBorelMap_apply, ofKernel_apply, BoundedCharge.ofMeasure_apply _ hs]
    exact (Measure.bind_apply_real κ.aemeasurable hs
      (ae_of_all ν fun x ↦ measure_ne_top (κ x) s)).symm

end KernelBridge

end FinitelyAdditiveSubMarkovKernel

end PaperLib.MeasureTheory
