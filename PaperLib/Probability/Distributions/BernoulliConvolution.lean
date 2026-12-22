/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.MeasureTheory.Constructions.CantorMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.InfinitePi

/-!
# Symmetric Bernoulli Convolutions, Pure-Type Dichotomy, and Classical Parameter Regimes

This module develops the one-parameter family of symmetric Bernoulli convolutions
`ProbabilityTheory.bernoulliConvolution c` on `ℝ` under standard Lean axioms, defined as the
distribution of the random signed geometric series $\sum_{k=0}^\infty c^{k+1} B_k$ for independent
fair signs $B_k \in \{-1, +1\}$ when $|c| < 1$ (and $\delta_0$ when $|c| \ge 1$).

We establish continuity, measurability, tail bounds, prefix-shift decompositions, and the finite
cosine-product factorization of the characteristic function; prove the Jessen--Wintner law of pure
types asserting that $\nu_c$ is always either absolutely continuous or mutually singular with
respect to Lebesgue measure; identify the special cases $c = 1/2$ (uniform law on $[-1, 1]$ with
square-integrable density) and $c = 1/3$ (translated middle-thirds Cantor measure); construct the
compact generalized Cantor support showing $\nu_c \perp \lambda$ for all $|c| < 1/2$; and prove
Erdős's theorem that $\nu_c \perp \lambda$ at the reciprocal golden ratio
$c = (\sqrt{5} - 1) / 2 \in (1/2, 1)$ via Pisot--Lucas algebraic integer approximation and the
Riemann--Lebesgue lemma.

## Main declarations

* `ProbabilityTheory.bernoulliConvolutionSeries`, `ProbabilityTheory.bernoulliConvolution`:
  random signed geometric series and symmetric Bernoulli convolution measure on `ℝ`, with
  continuity, measurability, support bound `abs_bernoulliConvolutionSeries_le`, prefix-shift
  splittings `bernoulliConvolutionSeries_eq_add_shift` and
  `bernoulliConvolutionSeries_eq_sum_add_shift`, and reflection symmetries
  `bernoulliConvolution_neg` and `map_neg_bernoulliConvolution`.
* `ProbabilityTheory.charFun_bernoulliConvolution_eq_mul`,
  `ProbabilityTheory.charFun_bernoulliConvolution_eq_prod_mul`: one-step and $n$-step finite
  cosine-product identities for the characteristic function of `bernoulliConvolution c`.
* `ProbabilityTheory.bernoulliConvolution_ac_or_mutuallySingular`: the Jessen--Wintner law of pure
  types (`bernoulliConvolution c ≪ volume ∨ bernoulliConvolution c ⟂ₘ volume`).
* `ProbabilityTheory.map_bernoulliConvolution_half`,
  `ProbabilityTheory.bernoulliConvolution_half`,
  `ProbabilityTheory.bernoulliConvolution_half_absolutelyContinuous`,
  `ProbabilityTheory.memLp_two_rnDeriv_bernoulliConvolution_half`: identification of $\nu_{1/2}$
  with `TauCeti.Probability.uniformMeasure (-1) 1` and its $L^2$ Radon--Nikodym density.
* `ProbabilityTheory.map_bernoulliConvolution_one_third`,
  `ProbabilityTheory.mutuallySingular_bernoulliConvolution_one_third`: identification of
  $\nu_{1/3}$ shifted by $1/2$ with `TauCeti.cantorStieltjesFunction.measure`.
* `ProbabilityTheory.generalizedCantorSet`,
  `ProbabilityTheory.isCompact_generalizedCantorSet`,
  `ProbabilityTheory.bernoulliConvolution_compl_generalizedCantorSet_eq_zero`,
  `ProbabilityTheory.volume_generalizedCantorSet_eq_zero`,
  `ProbabilityTheory.mutuallySingular_bernoulliConvolution_of_lt_half`,
  `ProbabilityTheory.mutuallySingular_bernoulliConvolution_of_abs_lt_half`: compact generalized
  Cantor sets and mutual singularity for $|c| < 1/2$.
* `ProbabilityTheory.invGoldenRatio`,
  `ProbabilityTheory.invGoldenRatio_mem_Ioo`,
  `ProbabilityTheory.mutuallySingular_bernoulliConvolution_invGoldenRatio`,
  `ProbabilityTheory.exists_mem_Ioo_half_one_mutuallySingular_bernoulliConvolution`: Erdős's
  singular Pisot Bernoulli convolution inside $(1/2, 1)$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real

namespace ProbabilityTheory

/-! ### Signed geometric series and symmetric Bernoulli convolution measure -/

section SeriesAndMeasure

private def bernoulliSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma abs_bernoulliSign (b : Bool) : |bernoulliSign b| = 1 := by
  cases b <;> simp [bernoulliSign]

private lemma summable_bernoulliTerm {c : ℝ} (hc : |c| < 1) (ω : ℕ → Bool) :
    Summable (fun k : ℕ ↦ c ^ (k + 1) * (if ω k then (1 : ℝ) else -1)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg c) hc).mul_left |c|) fun k ↦ ?_
  have hs : |if ω k then (1 : ℝ) else -1| = 1 := by cases ω k <;> norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_pow, hs, mul_one, pow_succ']

/-- Random signed geometric series $\sum_{k=0}^\infty c^{k+1} (\pm 1)$ driven by a binary sequence
`ω : ℕ → Bool` when `|c| < 1`, totalized to `0` when `1 ≤ |c|`. -/
def bernoulliConvolutionSeries (c : ℝ) (ω : ℕ → Bool) : ℝ :=
  if |c| < 1 then ∑' k : ℕ, c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0

/-- Definitional formula for `ProbabilityTheory.bernoulliConvolutionSeries`. -/
theorem bernoulliConvolutionSeries_def (c : ℝ) (ω : ℕ → Bool) :
    bernoulliConvolutionSeries c ω =
      if |c| < 1 then ∑' k : ℕ, c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) else 0 := by
  rfl

/-- Series evaluation of `bernoulliConvolutionSeries c ω` in the convergent regime `|c| < 1`. -/
theorem bernoulliConvolutionSeries_of_abs_lt_one {c : ℝ} (hc : |c| < 1) (ω : ℕ → Bool) :
    bernoulliConvolutionSeries c ω =
      ∑' k : ℕ, c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) := by
  simp [bernoulliConvolutionSeries, hc]

/-- Outside the open unit interval (`1 ≤ |c|`), `bernoulliConvolutionSeries c` vanishes. -/
theorem bernoulliConvolutionSeries_of_one_le_abs {c : ℝ} (hc : 1 ≤ |c|) (ω : ℕ → Bool) :
    bernoulliConvolutionSeries c ω = 0 := by
  rw [bernoulliConvolutionSeries_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hc)]

/-- At `c = 0`, `bernoulliConvolutionSeries 0` vanishes identically. -/
@[simp, grind =]
theorem bernoulliConvolutionSeries_zero (ω : ℕ → Bool) :
    bernoulliConvolutionSeries 0 ω = 0 := by
  simp [bernoulliConvolutionSeries]

/-- For every `c : ℝ`, `bernoulliConvolutionSeries c` is continuous on the Cantor space
`ℕ → Bool`. -/
theorem continuous_bernoulliConvolutionSeries (c : ℝ) :
    Continuous (bernoulliConvolutionSeries c) := by
  by_cases hc : |c| < 1
  · have hfn : bernoulliConvolutionSeries c =
        fun ω : ℕ → Bool ↦ ∑' k : ℕ, c ^ (k + 1) * (if ω k then (1 : ℝ) else -1) :=
      funext (bernoulliConvolutionSeries_of_abs_lt_one hc)
    rw [hfn]
    refine continuous_tsum
      (fun k ↦ continuous_const.mul
        ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (continuous_apply k)))
      ((summable_geometric_of_lt_one (abs_nonneg c) hc).mul_left |c|) fun k ω ↦ ?_
    have hs : |if ω k then (1 : ℝ) else -1| = 1 := by cases ω k <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_pow, hs, mul_one, pow_succ']
  · have hfn : bernoulliConvolutionSeries c = fun _ ↦ 0 :=
      funext (bernoulliConvolutionSeries_of_one_le_abs (not_lt.mp hc))
    rw [hfn]
    exact continuous_const

/-- For every `c : ℝ`, `bernoulliConvolutionSeries c` is Borel measurable on `ℕ → Bool`. -/
@[fun_prop]
theorem measurable_bernoulliConvolutionSeries (c : ℝ) :
    Measurable (bernoulliConvolutionSeries c) :=
  (continuous_bernoulliConvolutionSeries c).measurable

/-- Uniform geometric bound `|bernoulliConvolutionSeries c ω| ≤ |c| / (1 - |c|)` for `|c| < 1`. -/
theorem abs_bernoulliConvolutionSeries_le {c : ℝ} (hc : |c| < 1) (ω : ℕ → Bool) :
    |bernoulliConvolutionSeries c ω| ≤ |c| / (1 - |c|) := by
  rw [bernoulliConvolutionSeries_of_abs_lt_one hc, ← Real.norm_eq_abs]
  have hsum := summable_bernoulliTerm hc ω
  have hmaj : HasSum (fun k : ℕ ↦ |c| * |c| ^ k) (|c| / (1 - |c|)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (abs_nonneg c) hc).mul_left |c|
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine (hsum.norm.tsum_le_tsum (fun k ↦ ?_) hmaj.summable).trans_eq hmaj.tsum_eq
  have hs : |if ω k then (1 : ℝ) else -1| = 1 := by cases ω k <;> norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_pow, hs, mul_one, pow_succ']

/-- One-step shift decomposition of `bernoulliConvolutionSeries c` when `|c| < 1`. -/
theorem bernoulliConvolutionSeries_eq_add_shift {c : ℝ} (hc : |c| < 1) (ω : ℕ → Bool) :
    bernoulliConvolutionSeries c ω =
      c * (if ω 0 then (1 : ℝ) else -1) +
        c * bernoulliConvolutionSeries c (fun k ↦ ω (k + 1)) := by
  rw [bernoulliConvolutionSeries_of_abs_lt_one hc,
    bernoulliConvolutionSeries_of_abs_lt_one hc,
    (summable_bernoulliTerm hc ω).tsum_eq_zero_add, pow_one, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ', mul_assoc]

/-- Finite-prefix decomposition of `bernoulliConvolutionSeries c` after `n` steps when `|c| < 1`. -/
theorem bernoulliConvolutionSeries_eq_sum_add_shift {c : ℝ} (hc : |c| < 1) (n : ℕ)
    (ω : ℕ → Bool) :
    bernoulliConvolutionSeries c ω =
      (∑ k ∈ Finset.range n, c ^ (k + 1) * (if ω k then (1 : ℝ) else -1)) +
        c ^ n * bernoulliConvolutionSeries c (fun k ↦ ω (k + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, bernoulliConvolutionSeries_eq_add_shift hc (fun k ↦ ω (k + n))]
      have hshift : (fun k ↦ ω (k + 1 + n)) = fun k ↦ ω (k + (n + 1)) := by
        funext k; congr 1; omega
      rw [hshift]
      simp only [zero_add, pow_succ]
      ring

/-- The symmetric Bernoulli convolution $\nu_c$ on `ℝ`, defined as the pushforward of the fair
coin-tossing measure `MeasureTheory.cantorUniformMeasure` under `bernoulliConvolutionSeries c`. -/
def bernoulliConvolution (c : ℝ) : Measure ℝ :=
  MeasureTheory.cantorUniformMeasure.map (bernoulliConvolutionSeries c)

/-- Definitional formula for `ProbabilityTheory.bernoulliConvolution`. -/
theorem bernoulliConvolution_def (c : ℝ) :
    bernoulliConvolution c =
      MeasureTheory.cantorUniformMeasure.map (bernoulliConvolutionSeries c) := by
  rfl

/-- For every real parameter `c`, `bernoulliConvolution c` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureBernoulliConvolution (c : ℝ) :
    IsProbabilityMeasure (bernoulliConvolution c) := by
  rw [bernoulliConvolution_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_bernoulliConvolutionSeries c).aemeasurable).mpr inferInstance

/-- At `c = 0`, `bernoulliConvolution 0` is the Dirac point mass at `0`. -/
@[simp, grind =]
theorem bernoulliConvolution_zero : bernoulliConvolution 0 = Measure.dirac 0 := by
  rw [bernoulliConvolution_def]
  have h0 : bernoulliConvolutionSeries 0 = fun _ ↦ (0 : ℝ) :=
    funext bernoulliConvolutionSeries_zero
  rw [h0, Measure.map_const, measure_univ, one_smul]

/-- For `1 ≤ |c|`, `bernoulliConvolution c` equals `Measure.dirac 0` via totalization. -/
theorem bernoulliConvolution_of_one_le_abs {c : ℝ} (hc : 1 ≤ |c|) :
    bernoulliConvolution c = Measure.dirac 0 := by
  rw [bernoulliConvolution_def]
  have h0 : bernoulliConvolutionSeries c = fun _ ↦ (0 : ℝ) :=
    funext (bernoulliConvolutionSeries_of_one_le_abs hc)
  rw [h0, Measure.map_const, measure_univ, one_smul]

private lemma map_xorMask_cantorUniformMeasure (mask : ℕ → Bool) :
    MeasureTheory.cantorUniformMeasure.map (fun ω k ↦ xor (mask k) (ω k)) =
      MeasureTheory.cantorUniformMeasure := by
  have hm : Measurable (fun ω : ℕ → Bool ↦ fun k ↦ xor (mask k) (ω k)) :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ xor (mask k) b)).comp (measurable_pi_apply k)
  have _ : IsProbabilityMeasure
      (MeasureTheory.cantorUniformMeasure.map (fun ω k ↦ xor (mask k) (ω k))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply hm (PiNat.measurableSet_wordCylinder w)]
  let w' : List Bool := List.ofFn fun i : Fin w.length ↦ xor (mask i.val) (w[i.val]'i.isLt)
  have hpre : (fun ω : ℕ → Bool ↦ fun k ↦ xor (mask k) (ω k)) ⁻¹' PiNat.wordCylinder w =
      PiNat.wordCylinder w' := by
    ext ω
    simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, List.length_ofFn, w']
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi' := h i hi
      rw [List.getElem_ofFn, ← hi']
      rcases mask i <;> rcases ω i <;> rfl
    · have hi' := h i hi
      rw [List.getElem_ofFn] at hi'
      rw [hi']
      rcases mask i <;> rcases w[i]'hi <;> rfl
  rw [hpre, MeasureTheory.cantorUniformMeasure_wordCylinder,
    MeasureTheory.cantorUniformMeasure_wordCylinder, List.length_ofFn]

/-- Sign-parameter symmetry: `bernoulliConvolution (-c) = bernoulliConvolution c` for all
`c : ℝ`. -/
theorem bernoulliConvolution_neg (c : ℝ) :
    bernoulliConvolution (-c) = bernoulliConvolution c := by
  by_cases hc : |c| < 1
  · have hc_neg : |-c| < 1 := by simpa using hc
    let mask : ℕ → Bool := fun k ↦ decide (Even k)
    have hflip : bernoulliConvolutionSeries (-c) =
        bernoulliConvolutionSeries c ∘ (fun ω k ↦ xor (mask k) (ω k)) := by
      funext ω
      simp only [Function.comp_apply, bernoulliConvolutionSeries_of_abs_lt_one hc_neg,
        bernoulliConvolutionSeries_of_abs_lt_one hc]
      refine tsum_congr fun k ↦ ?_
      rcases Nat.even_or_odd k with hk | hk
      · have hodd : Odd (k + 1) := hk.add_one
        simp only [mask, hk, decide_true, Bool.true_xor, hodd.neg_pow]
        cases ω k <;> simp
      · have heven : Even (k + 1) := hk.add_one
        have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hk
        simp only [mask, hnot, decide_false, Bool.false_xor, heven.neg_pow]
    have hm : Measurable (fun ω : ℕ → Bool ↦ fun k ↦ xor (mask k) (ω k)) :=
      measurable_pi_iff.mpr fun k ↦
        (Measurable.of_discrete (f := fun b : Bool ↦ xor (mask k) b)).comp (measurable_pi_apply k)
    rw [bernoulliConvolution_def, hflip,
      ← Measure.map_map (measurable_bernoulliConvolutionSeries c) hm,
      map_xorMask_cantorUniformMeasure, ← bernoulliConvolution_def]
  · have hc1 : 1 ≤ |c| := not_lt.mp hc
    have hc1' : 1 ≤ |-c| := by simpa using hc1
    rw [bernoulliConvolution_of_one_le_abs hc1, bernoulliConvolution_of_one_le_abs hc1']

/-- Reflection symmetry: `bernoulliConvolution c` is invariant under negation on `ℝ`. -/
theorem map_neg_bernoulliConvolution (c : ℝ) :
    (bernoulliConvolution c).map Neg.neg = bernoulliConvolution c := by
  let mask : ℕ → Bool := fun _ ↦ true
  have hneg : Neg.neg ∘ bernoulliConvolutionSeries c =
      bernoulliConvolutionSeries c ∘ (fun ω k ↦ xor (mask k) (ω k)) := by
    funext ω
    by_cases hc : |c| < 1
    · simp only [Function.comp_apply, bernoulliConvolutionSeries_of_abs_lt_one hc, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      simp only [mask, Bool.true_xor]
      cases ω k <;> simp
    · simp [Function.comp_apply, bernoulliConvolutionSeries_of_one_le_abs (not_lt.mp hc)]
  have hm : Measurable (fun ω : ℕ → Bool ↦ fun k ↦ xor (mask k) (ω k)) :=
    measurable_pi_iff.mpr fun k ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ xor (mask k) b)).comp (measurable_pi_apply k)
  rw [bernoulliConvolution_def, Measure.map_map measurable_neg
    (measurable_bernoulliConvolutionSeries c), hneg,
    ← Measure.map_map (measurable_bernoulliConvolutionSeries c) hm,
    map_xorMask_cantorUniformMeasure, ← bernoulliConvolution_def]

end SeriesAndMeasure

/-! ### Prefix-tail independence and characteristic-function product formula -/

section CharacteristicFunction

private lemma map_shift_add_cantorUniformMeasure (n : ℕ) :
    MeasureTheory.cantorUniformMeasure.map (fun ω k ↦ ω (k + n)) =
      MeasureTheory.cantorUniformMeasure := by
  rw [MeasureTheory.cantorUniformMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective n)

private lemma indepFun_prefix_shift_cantorUniformMeasure (n : ℕ) :
    IndepFun (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i.val)
      (fun ω : ℕ → Bool ↦ fun k : ℕ ↦ ω (k + n))
      MeasureTheory.cantorUniformMeasure := by
  rw [MeasureTheory.cantorUniformMeasure_def]
  let S : Set ℕ := {k | k < n}
  let T : Set ℕ := {k | n ≤ k}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [S, T, Set.mem_ofPred_eq] at hk1 hk2; omega
  have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ ↦ MeasureTheory.uniformBoolPMF.toMeasure) hST
  have hφ : Measurable (fun (x : S → Bool) (i : Fin n) ↦ x (⟨i.val, i.isLt⟩ : S)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.val, i.isLt⟩ : S)
  have hψ : Measurable (fun (y : T → Bool) (k : ℕ) ↦ y (⟨k + n, Nat.le_add_left n k⟩ : T)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨k + n, Nat.le_add_left n k⟩ : T)
  exact hdom.comp hφ hψ

/-- One-step characteristic-function self-similarity identity
$\widehat{\nu}_c(t) = \cos(tc)\,\widehat{\nu}_c(tc)$ for `|c| < 1`. -/
theorem charFun_bernoulliConvolution_eq_mul {c : ℝ} (hc : |c| < 1) (t : ℝ) :
    MeasureTheory.charFun (bernoulliConvolution c) t =
      (Real.cos (t * c) : ℂ) * MeasureTheory.charFun (bernoulliConvolution c) (t * c) := by
  let μ := MeasureTheory.cantorUniformMeasure
  let X : (ℕ → Bool) → ℝ := fun ω ↦ c * (if ω 0 then (1 : ℝ) else -1)
  let Y : (ℕ → Bool) → ℝ := fun ω ↦ c * bernoulliConvolutionSeries c (fun k ↦ ω (k + 1))
  have hX_m : Measurable X :=
    measurable_const.mul
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply 0))
  have hsh_m : Measurable (fun ω : ℕ → Bool ↦ fun k ↦ ω (k + 1)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  have hY_m : Measurable Y :=
    measurable_const.mul ((measurable_bernoulliConvolutionSeries c).comp hsh_m)
  have hind : IndepFun X Y μ := by
    have h0 := indepFun_prefix_shift_cantorUniformMeasure 1
    exact h0.comp
      (measurable_const.mul
        ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (measurable_pi_apply 0)))
      (measurable_const.mul (measurable_bernoulliConvolutionSeries c))
  have hsum : bernoulliConvolutionSeries c = fun ω ↦ X ω + Y ω :=
    funext (bernoulliConvolutionSeries_eq_add_shift hc)
  have hprod := congrFun
    (hind.charFun_map_fun_add_eq_mul hX_m.aemeasurable hY_m.aemeasurable) t
  have hν_eq : bernoulliConvolution c = μ.map (fun ω ↦ X ω + Y ω) := by
    rw [bernoulliConvolution_def, hsum]
  have hcharX : MeasureTheory.charFun (μ.map X) t = (Real.cos (t * c) : ℂ) := by
    have h0 : μ.map (fun ω : ℕ → Bool ↦ ω 0) = MeasureTheory.uniformBoolPMF.toMeasure := by
      rw [show μ = Measure.infinitePi fun _ : ℕ ↦ MeasureTheory.uniformBoolPMF.toMeasure from
        MeasureTheory.cantorUniformMeasure_def]
      exact Measure.infinitePi_map_eval _ 0
    let f0 : Bool → ℝ := fun b ↦ c * (if b then (1 : ℝ) else -1)
    have hf0_m : Measurable f0 := .of_discrete
    have hmapX : μ.map X = MeasureTheory.uniformBoolPMF.toMeasure.map f0 := by
      change μ.map (f0 ∘ fun ω ↦ ω 0) = _
      rw [← Measure.map_map hf0_m (measurable_pi_apply 0), h0]
    rw [MeasureTheory.charFun_apply_real, hmapX,
      integral_map hf0_m.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      MeasureTheory.uniformBoolPMF_apply, measureReal_def, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Complex.real_smul, f0, Bool.false_eq_true, ↓reduceIte, mul_one,
      mul_neg]
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  have hcharY : MeasureTheory.charFun (μ.map Y) t =
      MeasureTheory.charFun (bernoulliConvolution c) (t * c) := by
    have hY_map : μ.map Y = (bernoulliConvolution c).map (c * ·) := by
      have hY_eq : Y = ((c * ·) ∘ bernoulliConvolutionSeries c) ∘ (fun ω k ↦ ω (k + 1)) := rfl
      dsimp only [μ]
      rw [hY_eq, ← Measure.map_map ((measurable_const_mul c).comp
        (measurable_bernoulliConvolutionSeries c)) hsh_m,
        map_shift_add_cantorUniformMeasure 1,
        ← Measure.map_map (measurable_const_mul c) (measurable_bernoulliConvolutionSeries c),
        ← bernoulliConvolution_def]
    rw [hY_map, MeasureTheory.charFun_map_mul, mul_comm c t]
  calc
    MeasureTheory.charFun (bernoulliConvolution c) t =
        MeasureTheory.charFun (μ.map (fun ω ↦ X ω + Y ω)) t := by rw [hν_eq]
    _ = MeasureTheory.charFun (μ.map X) t * MeasureTheory.charFun (μ.map Y) t := by
      simpa using hprod
    _ = (Real.cos (t * c) : ℂ) * MeasureTheory.charFun (bernoulliConvolution c) (t * c) := by
      rw [hcharX, hcharY]

/-- Finite-product identity for the characteristic function of `bernoulliConvolution c` when
`|c| < 1`:
$\widehat{\nu}_c(t) = \bigl(\prod_{k=0}^{n-1} \cos(t c^{k+1})\bigr)\,\widehat{\nu}_c(t c^n)$. -/
theorem charFun_bernoulliConvolution_eq_prod_mul {c : ℝ} (hc : |c| < 1) (n : ℕ) (t : ℝ) :
    MeasureTheory.charFun (bernoulliConvolution c) t =
      (∏ k ∈ Finset.range n, (Real.cos (t * c ^ (k + 1)) : ℂ)) *
        MeasureTheory.charFun (bernoulliConvolution c) (t * c ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ih, charFun_bernoulliConvolution_eq_mul hc (t * c ^ n), Finset.prod_range_succ,
        mul_assoc t (c ^ n) c, ← pow_succ, mul_assoc]

end CharacteristicFunction

/-! ### Jessen--Wintner law of pure types -/

section JessenWintner

private def signedDyadicGroup (c : ℝ) : Set ℝ :=
  Set.range fun l : List (ℕ × Bool) ↦
    (l.map fun p ↦ if p.2 then 2 * c ^ (p.1 + 1) else -(2 * c ^ (p.1 + 1))).sum

private lemma countable_signedDyadicGroup (c : ℝ) : Set.Countable (signedDyadicGroup c) :=
  Set.countable_range _

private lemma zero_mem_signedDyadicGroup (c : ℝ) : (0 : ℝ) ∈ signedDyadicGroup c :=
  ⟨[], by simp⟩

private lemma add_mem_signedDyadicGroup {c x y : ℝ}
    (hx : x ∈ signedDyadicGroup c) (hy : y ∈ signedDyadicGroup c) :
    x + y ∈ signedDyadicGroup c := by
  rcases hx with ⟨lx, rfl⟩
  rcases hy with ⟨ly, rfl⟩
  exact ⟨lx ++ ly, by simp [List.map_append, List.sum_append]⟩

private lemma neg_mem_signedDyadicGroup {c x : ℝ} (hx : x ∈ signedDyadicGroup c) :
    -x ∈ signedDyadicGroup c := by
  rcases hx with ⟨l, rfl⟩
  refine ⟨l.map (fun p ↦ (p.1, !p.2)), ?_⟩
  induction l with
  | nil => simp
  | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      cases p.2 <;> simp <;> ring

private lemma sub_bernoulliConvolutionSeries_mem_signedDyadicGroup {c : ℝ} (hc : |c| < 1)
    {n : ℕ} {ω₁ ω₂ : ℕ → Bool} (h_tail : ∀ k, ω₁ (k + n) = ω₂ (k + n)) :
    bernoulliConvolutionSeries c ω₁ - bernoulliConvolutionSeries c ω₂ ∈
      signedDyadicGroup c := by
  have hshift : (fun k ↦ ω₁ (k + n)) = fun k ↦ ω₂ (k + n) := funext h_tail
  rw [bernoulliConvolutionSeries_eq_sum_add_shift hc n ω₁,
    bernoulliConvolutionSeries_eq_sum_add_shift hc n ω₂, hshift, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ (· ∈ signedDyadicGroup c)
    (fun _ _ ↦ add_mem_signedDyadicGroup) (zero_mem_signedDyadicGroup c) fun k _ ↦ ?_
  cases h1 : ω₁ k <;> cases h2 : ω₂ k
  · simp [zero_mem_signedDyadicGroup c]
  · refine ⟨[(k, false)], ?_⟩; simp; ring
  · refine ⟨[(k, true)], ?_⟩; simp; ring
  · simp [zero_mem_signedDyadicGroup c]

/-- **Jessen--Wintner Law of Pure Types**: for every parameter `c : ℝ`, the symmetric Bernoulli
convolution `bernoulliConvolution c` is either absolutely continuous or mutually singular with
respect to Lebesgue measure on `ℝ`. -/
theorem bernoulliConvolution_ac_or_mutuallySingular (c : ℝ) :
    bernoulliConvolution c ≪ volume ∨ bernoulliConvolution c ⟂ₘ volume := by
  by_cases hc : |c| < 1
  · let ν := bernoulliConvolution c
    let μ := MeasureTheory.cantorUniformMeasure
    rcases Measure.mutuallySingular_singularPart ν volume with ⟨S, hS_meas, hS_sing, hS_vol⟩
    let E : Set ℝ := Sᶜ
    have hE_meas : MeasurableSet E := hS_meas.compl
    have hE_vol : volume E = 0 := hS_vol
    have hE_sing : (ν.singularPart volume) Eᶜ = 0 := by simpa [E] using hS_sing
    let G : Set ℝ := signedDyadicGroup c
    let Estar : Set ℝ := ⋃ g ∈ G, (fun x : ℝ ↦ g + x) ⁻¹' E
    have hEstar_meas : MeasurableSet Estar :=
      MeasurableSet.biUnion (countable_signedDyadicGroup c) fun g _ ↦
        hE_meas.preimage (measurable_const_add g)
    have hEstar_vol : volume Estar = 0 := by
      rw [MeasureTheory.measure_biUnion_null_iff (countable_signedDyadicGroup c)]
      intro g _
      rw [measure_preimage_add volume g E, hE_vol]
    have hE_sub : E ⊆ Estar := fun x hx ↦
      Set.mem_biUnion (zero_mem_signedDyadicGroup c) (by simpa using hx)
    have hEstar_sing : (ν.singularPart volume) Estarᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hE_sub) hE_sing
    let A : Set (ℕ → Bool) := bernoulliConvolutionSeries c ⁻¹' Estar
    have hA_meas : MeasurableSet A :=
      hEstar_meas.preimage (measurable_bernoulliConvolutionSeries c)
    have hA_shift (n : ℕ) :
        A = (fun ω k ↦ ω (k + n)) ⁻¹'
          (PiNat.prependWord (List.replicate n false) ⁻¹' A) := by
      ext ω
      simp only [A, Set.mem_preimage]
      let ω₀ := PiNat.prependWord (List.replicate n false) (fun k ↦ ω (k + n))
      have htail (k : ℕ) : ω (k + n) = ω₀ (k + n) := by
        have hlen : (List.replicate n false).length ≤ k + n := by simp
        rw [show ω₀ (k + n) = (fun m ↦ ω (m + n)) (k + n - (List.replicate n false).length) from
          PiNat.prependWord_apply_of_le hlen]
        simp
      have hdiff := sub_bernoulliConvolutionSeries_mem_signedDyadicGroup hc htail
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Set.mem_iUnion₂.mp h with ⟨g, hg, hgx⟩
        refine Set.mem_iUnion₂.mpr ⟨g + (bernoulliConvolutionSeries c ω -
          bernoulliConvolutionSeries c ω₀), add_mem_signedDyadicGroup hg hdiff, ?_⟩
        simp only [Set.mem_preimage] at hgx ⊢
        have heq : g + (bernoulliConvolutionSeries c ω - bernoulliConvolutionSeries c ω₀) +
            bernoulliConvolutionSeries c ω₀ = g + bernoulliConvolutionSeries c ω := by ring
        rwa [heq]
      · rcases Set.mem_iUnion₂.mp h with ⟨g, hg, hgx⟩
        refine Set.mem_iUnion₂.mpr ⟨g + -(bernoulliConvolutionSeries c ω -
          bernoulliConvolutionSeries c ω₀),
          add_mem_signedDyadicGroup hg (neg_mem_signedDyadicGroup hdiff), ?_⟩
        simp only [Set.mem_preimage] at hgx ⊢
        have heq : g + -(bernoulliConvolutionSeries c ω - bernoulliConvolutionSeries c ω₀) +
            bernoulliConvolutionSeries c ω = g + bernoulliConvolutionSeries c ω₀ := by ring
        rwa [heq]
    have hrestrict : μ.restrict A = (μ A) • μ := by
      refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
      let n := w.length
      rw [Measure.restrict_apply (PiNat.measurableSet_wordCylinder w), smul_apply, smul_eq_mul]
      have hw_pre : PiNat.wordCylinder w =
          (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i.val) ⁻¹' {fun i : Fin n ↦ w[i.val]'i.isLt} := by
        ext ω
        dsimp only [n]
        simp [PiNat.mem_wordCylinder_iff, funext_iff, Fin.forall_iff]
      have hAtail_m : MeasurableSet (PiNat.prependWord (List.replicate n false) ⁻¹' A) :=
        hA_meas.preimage (PiNat.measurable_prependWord _)
      have hind := (indepFun_prefix_shift_cantorUniformMeasure n).measure_inter_preimage_eq_mul
        {fun i : Fin n ↦ w[i.val]'i.isLt} (PiNat.prependWord (List.replicate n false) ⁻¹' A)
        (measurableSet_singleton _) hAtail_m
      rw [← hw_pre, ← hA_shift n] at hind
      rw [hind, mul_comm]
    have hsq : μ A = μ A * μ A := by
      have heval := congrArg (fun m : Measure (ℕ → Bool) ↦ m A) hrestrict
      simpa [Measure.restrict_apply hA_meas] using heval
    have h01 : μ A = 0 ∨ μ A = 1 := by
      by_cases h0 : μ A = 0
      · exact Or.inl h0
      · right
        have htop : μ A ≠ ∞ := measure_ne_top μ A
        exact (ENNReal.mul_eq_left h0 htop).mp hsq.symm
    have hνEstar : ν Estar = μ A :=
      Measure.map_apply (measurable_bernoulliConvolutionSeries c) hEstar_meas
    rcases h01 with hA0 | hA1
    · left
      rw [← Measure.singularPart_eq_zero ν volume]
      have hsing_Estar : (ν.singularPart volume) Estar = 0 :=
        measure_mono_null (Set.Subset.refl _)
          (le_antisymm ((Measure.singularPart_le ν volume Estar).trans_eq (hνEstar.trans hA0))
            zero_le)
      have huniv : (ν.singularPart volume) Set.univ = 0 := by
        rw [← Set.union_compl_self Estar]
        exact measure_union_null hsing_Estar hEstar_sing
      exact Measure.measure_univ_eq_zero.mp huniv
    · right
      have hν_compl : ν Estarᶜ = 0 := by
        rw [prob_compl_eq_zero_iff hEstar_meas, hνEstar, hA1]
      exact ⟨Estarᶜ, hEstar_meas.compl, hν_compl, by simpa using hEstar_vol⟩
  · right
    rw [bernoulliConvolution_of_one_le_abs (not_lt.mp hc)]
    exact MeasureTheory.mutuallySingular_dirac 0 volume

end JessenWintner

/-! ### Uniform ($c = 1/2$) and Cantor ($c = 1/3$) special cases -/

section HalfAndThird

/-- Exact affine relation between the binary expansion map `MeasureTheory.binaryCantorToReal` and
`bernoulliConvolutionSeries (1 / 2)`. -/
theorem binaryCantorToReal_eq_bernoulliConvolutionSeries_half (ω : ℕ → Bool) :
    MeasureTheory.binaryCantorToReal ω = (bernoulliConvolutionSeries (1 / 2) ω + 1) / 2 := by
  have hc : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hgeo : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    convert h1 using 1
    · ext k; rw [pow_succ']
    · norm_num
  have hadd : bernoulliConvolutionSeries (1 / 2) ω + 1 =
      ∑' k : ℕ, ((1 / 2 : ℝ) ^ (k + 1) * (if ω k then 1 else -1) + (1 / 2 : ℝ) ^ (k + 1)) := by
    rw [bernoulliConvolutionSeries_of_abs_lt_one hc,
      (summable_bernoulliTerm hc ω).tsum_add hgeo.summable, hgeo.tsum_eq]
  rw [MeasureTheory.binaryCantorToReal_apply]
  change (∑' k : ℕ, Real.ofDigitsTerm (b := 2) (fun n ↦ if ω n then (1 : Fin 2) else 0) k) = _
  rw [hadd, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  simp only [Real.ofDigitsTerm]
  cases ω k <;> simp

/-- Rescaling `bernoulliConvolution (1 / 2)` by `x ↦ (x + 1) / 2` yields the uniform distribution
`TauCeti.Probability.uniformMeasure 0 1` on `[0, 1]`. -/
theorem map_bernoulliConvolution_half :
    (bernoulliConvolution (1 / 2)).map (fun x : ℝ ↦ (x + 1) / 2) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hcomp : (fun x : ℝ ↦ (x + 1) / 2) ∘ bernoulliConvolutionSeries (1 / 2) =
      MeasureTheory.binaryCantorToReal :=
    funext fun ω ↦ (binaryCantorToReal_eq_bernoulliConvolutionSeries_half ω).symm
  rw [bernoulliConvolution_def,
    Measure.map_map (by fun_prop) (measurable_bernoulliConvolutionSeries (1 / 2)), hcomp,
    MeasureTheory.map_binaryCantorToReal_cantorUniformMeasure,
    TauCeti.Probability.uniformMeasure_eq_smul]
  have h1 : (ENNReal.ofReal (1 - (0 : ℝ)))⁻¹ = 1 := by simp
  rw [h1, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- At $c = 1/2$, `bernoulliConvolution (1 / 2)` is the uniform probability measure on `[-1, 1]`. -/
theorem bernoulliConvolution_half :
    bernoulliConvolution (1 / 2) = TauCeti.Probability.uniformMeasure (-1) 1 := by
  have haff := TauCeti.Probability.map_uniformMeasure_affine (a := -1) (b := 1) (by norm_num)
  rw [← map_bernoulliConvolution_half,
    Measure.map_map (by fun_prop) (by fun_prop)] at haff
  have hid : (fun x : ℝ ↦ (-1 : ℝ) + (1 - -1) * x) ∘ (fun x : ℝ ↦ (x + 1) / 2) = id := by
    funext x; simp; ring
  rwa [hid, Measure.map_id] at haff

/-- At $c = 1/2$, `bernoulliConvolution (1 / 2)` is absolutely continuous with respect to Lebesgue
measure. -/
theorem bernoulliConvolution_half_absolutelyContinuous :
    bernoulliConvolution (1 / 2) ≪ volume := by
  rw [bernoulliConvolution_half, TauCeti.Probability.uniformMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _

/-- At $c = 1/2$, the Radon--Nikodym density of `bernoulliConvolution (1 / 2)` belongs to
$L^2(\mathbb{R})$. -/
theorem memLp_two_rnDeriv_bernoulliConvolution_half :
    MemLp (fun x : ℝ ↦ ((bernoulliConvolution (1 / 2)).rnDeriv volume x).toReal) 2 volume := by
  rw [bernoulliConvolution_half]
  let g : ℝ → ℝ := (Set.Ioc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  have hae : (fun x : ℝ ↦ ((TauCeti.Probability.uniformMeasure (-1) 1).rnDeriv volume x).toReal)
      =ᵐ[volume] g := by
    filter_upwards [TauCeti.Probability.rnDeriv_uniformMeasure (a := -1) (b := 1)] with x hx
    rw [hx, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hmem : x ∈ Set.Ioc (-1 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hmem, TauCeti.Probability.uniformPDFReal_of_mem hmem]
      norm_num
    · simp [g, Set.indicator_of_notMem hmem, TauCeti.Probability.uniformPDFReal_of_notMem hmem]
  have hg_m : Measurable g := measurable_const.indicator measurableSet_Ioc
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg_rest : MemLp g 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    MemLp.of_bound hg_m.aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1 <;> simp [g, hx])
  have hg_lp : MemLp g 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
      ((eLpNorm_restrict_eq_of_support_subset hg_m.aestronglyMeasurable
        Set.support_indicator_subset).symm.trans_lt hg_rest.eLpNorm_lt_top)
  exact hg_lp.ae_eq hae.symm

/-- Translating `bernoulliConvolutionSeries (1 / 3)` by `1 / 2` yields the canonical ternary
expansion coding `cantorSetEquivNatToBool.symm` of the middle-thirds Cantor set. -/
theorem bernoulliConvolutionSeries_one_third_add_half (ω : ℕ → Bool) :
    bernoulliConvolutionSeries (1 / 3) ω + 1 / 2 = (cantorSetEquivNatToBool.symm ω : ℝ) := by
  have hc : |(1 / 3 : ℝ)| < 1 := by norm_num
  have hgeo : HasSum (fun k : ℕ ↦ (1 / 3 : ℝ) ^ (k + 1)) (1 / 2) := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)).mul_left (1 / 3 : ℝ)
    convert h1 using 1
    · ext k; rw [pow_succ']
    · norm_num
  have hsymm : (cantorSetEquivNatToBool.symm ω : ℝ) =
      ∑' k : ℕ, Real.ofDigitsTerm (b := 3) (fun n ↦ _root_.cond (ω n) (2 : Fin 3) 0) k := rfl
  rw [hsymm, bernoulliConvolutionSeries_of_abs_lt_one hc, ← hgeo.tsum_eq,
    ← (summable_bernoulliTerm hc ω).tsum_add hgeo.summable]
  refine tsum_congr fun k ↦ ?_
  simp only [Real.ofDigitsTerm]
  cases ω k <;> simp
  ring

/-- Translating `bernoulliConvolution (1 / 3)` by `1 / 2` yields the middle-thirds Cantor
probability measure `TauCeti.cantorStieltjesFunction.measure`. -/
theorem map_bernoulliConvolution_one_third :
    (bernoulliConvolution (1 / 3)).map (fun x : ℝ ↦ x + 1 / 2) =
      TauCeti.cantorStieltjesFunction.measure := by
  let μC := TauCeti.cantorStieltjesFunction.measure
  have hemb : MeasurableEmbedding (Subtype.val : cantorSet → ℝ) :=
    MeasurableEmbedding.subtypeVal isClosed_cantorSet.measurableSet
  let νC : Measure cantorSet := μC.comap Subtype.val
  have hνC_univ : νC Set.univ = 1 := by
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe, MeasureTheory.cantorMeasure_cantorSet]
  have _ : IsProbabilityMeasure νC := ⟨hνC_univ⟩
  have hhomeo : Measurable (cantorSetHomeomorphNatToBool : cantorSet → (ℕ → Bool)) :=
    cantorSetHomeomorphNatToBool.continuous.measurable
  have _ : IsProbabilityMeasure (νC.map cantorSetHomeomorphNatToBool) :=
    (Measure.isProbabilityMeasure_map_iff hhomeo.aemeasurable).mpr inferInstance
  have hmap_eq : νC.map cantorSetHomeomorphNatToBool = MeasureTheory.cantorUniformMeasure := by
    refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
    rw [Measure.map_apply hhomeo (PiNat.measurableSet_wordCylinder w), hemb.comap_apply,
      MeasureTheory.cantorUniformMeasure_wordCylinder]
    let wFin : Fin w.length → Bool := fun i ↦ w[i.val]'i.isLt
    have himg : Subtype.val '' (cantorSetHomeomorphNatToBool ⁻¹' PiNat.wordCylinder w) =
        cantorSet ∩ MeasureTheory.cantorCylinder wFin := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
        refine ⟨hx, (MeasureTheory.mem_cantorCylinder_iff_cantorSetEquivNatToBool hx).mpr ?_⟩
        intro i
        exact (PiNat.mem_wordCylinder_iff.mp hmem) i.val i.isLt
      · rintro ⟨hx, hcyl⟩
        refine ⟨⟨x, hx⟩, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_, rfl⟩
        exact (MeasureTheory.mem_cantorCylinder_iff_cantorSetEquivNatToBool hx).mp hcyl ⟨i, hi⟩
    rw [himg, MeasureTheory.cantorMeasure_inter_cantorSet,
      MeasureTheory.cantorMeasure_cantorCylinder, ENNReal.inv_pow]
  have hsymm_m : Measurable (fun ω : ℕ → Bool ↦ (cantorSetEquivNatToBool.symm ω : ℝ)) :=
    continuous_subtypeVal.measurable.comp cantorSetHomeomorphNatToBool.symm.continuous.measurable
  have hcomp : (fun x : ℝ ↦ x + 1 / 2) ∘ bernoulliConvolutionSeries (1 / 3) =
      fun ω : ℕ → Bool ↦ (cantorSetEquivNatToBool.symm ω : ℝ) :=
    funext bernoulliConvolutionSeries_one_third_add_half
  rw [bernoulliConvolution_def,
    Measure.map_map (by fun_prop) (measurable_bernoulliConvolutionSeries (1 / 3)), hcomp,
    ← hmap_eq, Measure.map_map hsymm_m hhomeo]
  have hid : ((fun ω : ℕ → Bool ↦ (cantorSetEquivNatToBool.symm ω : ℝ)) ∘
      cantorSetHomeomorphNatToBool) = Subtype.val := by
    funext z
    change (cantorSetEquivNatToBool.symm (cantorSetEquivNatToBool z) : ℝ) = (z : ℝ)
    simp
  rw [hid, hemb.map_comap]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Subtype.range_coe, Set.inter_comm]
  exact MeasureTheory.cantorMeasure_inter_cantorSet s

/-- At $c = 1/3$, `bernoulliConvolution (1 / 3)` is mutually singular with respect to Lebesgue
measure. -/
theorem mutuallySingular_bernoulliConvolution_one_third :
    bernoulliConvolution (1 / 3) ⟂ₘ volume := by
  rcases TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume with ⟨S, hSm, hS1, hS2⟩
  rw [← map_bernoulliConvolution_one_third] at hS1
  refine ⟨(fun x : ℝ ↦ x + 1 / 2) ⁻¹' S, hSm.preimage (by fun_prop), ?_, ?_⟩
  · rwa [← Measure.map_apply (by fun_prop) hSm]
  · change volume ((fun x : ℝ ↦ x + 1 / 2) ⁻¹' Sᶜ) = 0
    rwa [measure_preimage_add_right volume (1 / 2 : ℝ) Sᶜ]

end HalfAndThird

/-! ### Generalized Cantor sets and singularity for $|c| < 1/2$ -/

section GeneralizedCantor

private def generalizedCantorCenter (c : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, c ^ (i.val + 1) * (if w i then (1 : ℝ) else -1)

private def generalizedCantorInterval (c : ℝ) {n : ℕ} (w : Fin n → Bool) : Set ℝ :=
  Set.Icc (generalizedCantorCenter c w - c ^ (n + 1) / (1 - c))
    (generalizedCantorCenter c w + c ^ (n + 1) / (1 - c))

/-- The symmetric generalized Cantor set $K_c \subseteq [-c / (1 - c),\, c / (1 - c)]$ associated
with parameter `c ∈ (0, 1)`, defined as the nested intersection over `n : ℕ` of the $2^n$ closed
prefix cylinder intervals of radius $c^{n+1} / (1 - c)$, totalized to `{0}` outside `(0, 1)`. -/
def generalizedCantorSet (c : ℝ) : Set ℝ :=
  if 0 < c ∧ c < 1 then
    ⋂ n : ℕ, ⋃ w : Fin n → Bool,
      Set.Icc ((∑ i : Fin n, c ^ (i.val + 1) * (if w i then (1 : ℝ) else -1)) - c ^ (n +
          1) / (1 - c))
        ((∑ i : Fin n, c ^ (i.val + 1) * (if w i then (1 : ℝ) else -1)) + c ^ (n + 1) / (1 - c))
  else {0}

/-- Definitional formula for `ProbabilityTheory.generalizedCantorSet`. -/
theorem generalizedCantorSet_def (c : ℝ) :
    generalizedCantorSet c =
      if 0 < c ∧ c < 1 then
        ⋂ n : ℕ, ⋃ w : Fin n → Bool,
          Set.Icc
            ((∑ i : Fin n, c ^ (i.val + 1) * (if w i then (1 : ℝ) else -1)) - c ^ (n + 1) / (1 - c))
            ((∑ i : Fin n, c ^ (i.val + 1) * (if w i then (1 : ℝ) else -1)) + c ^ (n + 1) / (1 - c))
      else {0} := by
  rfl

/-- Nested interval-intersection characterization of `generalizedCantorSet c` for `0 < c < 1`. -/
theorem generalizedCantorSet_of_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    generalizedCantorSet c =
      ⋂ n : ℕ, ⋃ w : Fin n → Bool,
        Set.Icc
          ((∑ i : Fin n, c ^ (i.val + 1) * (if w i then (1 : ℝ) else -1)) - c ^ (n + 1) / (1 - c))
          ((∑ i : Fin n, c ^ (i.val + 1) * (if w i then (1 : ℝ) else -1)) +
            c ^ (n + 1) / (1 - c)) := by
  simp [generalizedCantorSet, hc0, hc1]

/-- For every `c : ℝ`, `generalizedCantorSet c` is compact in `ℝ`. -/
theorem isCompact_generalizedCantorSet (c : ℝ) : IsCompact (generalizedCantorSet c) := by
  by_cases hc : 0 < c ∧ c < 1
  · rw [generalizedCantorSet_of_mem_Ioo hc.1 hc.2]
    have hclosed : IsClosed
        (⋂ n : ℕ, ⋃ w : Fin n → Bool, generalizedCantorInterval c w) :=
      isClosed_iInter fun n ↦ isClosed_iUnion_of_finite fun w ↦ isClosed_Icc
    have hsub : (⋂ n : ℕ, ⋃ w : Fin n → Bool, generalizedCantorInterval c w) ⊆
        Set.Icc (-(c / (1 - c))) (c / (1 - c)) := by
      intro x hx
      rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hx 0) with ⟨w, hw⟩
      simpa [generalizedCantorInterval, generalizedCantorCenter] using hw
    exact isCompact_Icc.of_isClosed_subset hclosed hsub
  · rw [generalizedCantorSet_def, ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    exact isCompact_singleton

/-- Every realization of `bernoulliConvolutionSeries c` lies in `generalizedCantorSet c` when
`0 < c < 1`. -/
theorem bernoulliConvolutionSeries_mem_generalizedCantorSet {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ω : ℕ → Bool) :
    bernoulliConvolutionSeries c ω ∈ generalizedCantorSet c := by
  have habs : |c| = c := abs_of_pos hc0
  have hc_abs : |c| < 1 := habs.trans_lt hc1
  rw [generalizedCantorSet_of_mem_Ioo hc0 hc1]
  refine Set.mem_iInter.mpr fun n ↦ Set.mem_iUnion.mpr ⟨fun i : Fin n ↦ ω i.val, ?_⟩
  rw [bernoulliConvolutionSeries_eq_sum_add_shift hc_abs n ω, ← Fin.sum_univ_eq_sum_range]
  have htail := abs_bernoulliConvolutionSeries_le hc_abs (fun k ↦ ω (k + n))
  rw [habs] at htail
  have hmul : |c ^ n * bernoulliConvolutionSeries c (fun k ↦ ω (k + n))| ≤
      c ^ (n + 1) / (1 - c) := by
    rw [abs_mul, abs_of_pos (pow_pos hc0 n)]
    calc
      c ^ n * |bernoulliConvolutionSeries c (fun k ↦ ω (k + n))| ≤
          c ^ n * (c / (1 - c)) := mul_le_mul_of_nonneg_left htail (pow_nonneg hc0.le n)
      _ = c ^ (n + 1) / (1 - c) := by rw [pow_succ]; ring
  rcases abs_le.mp hmul with ⟨hlow, hhigh⟩
  exact ⟨by linarith, by linarith⟩

/-- For `0 < c < 1`, `bernoulliConvolution c` is concentrated on `generalizedCantorSet c`. -/
theorem bernoulliConvolution_compl_generalizedCantorSet_eq_zero {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    bernoulliConvolution c (generalizedCantorSet c)ᶜ = 0 := by
  rw [bernoulliConvolution_def,
    Measure.map_apply (measurable_bernoulliConvolutionSeries c)
      (isCompact_generalizedCantorSet c).isClosed.measurableSet.compl]
  have hempty : bernoulliConvolutionSeries c ⁻¹' (generalizedCantorSet c)ᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
      hω (bernoulliConvolutionSeries_mem_generalizedCantorSet hc0 hc1 ω)
  rw [hempty, measure_empty]

/-- For `0 < c < 1 / 2`, the generalized Cantor set `generalizedCantorSet c` has Lebesgue measure
zero. -/
theorem volume_generalizedCantorSet_eq_zero {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / 2) :
    volume (generalizedCantorSet c) = 0 := by
  have hc1 : c < 1 := by linarith
  have hbound (n : ℕ) :
      volume (generalizedCantorSet c) ≤
        ENNReal.ofReal ((2 * c / (1 - c)) * (2 * c) ^ n) := by
    have hsub : generalizedCantorSet c ⊆ ⋃ w : Fin n → Bool, generalizedCantorInterval c w := by
      rw [generalizedCantorSet_of_mem_Ioo hc0 hc1]
      exact Set.iInter_subset _ n
    calc
      volume (generalizedCantorSet c) ≤
          volume (⋃ w : Fin n → Bool, generalizedCantorInterval c w) := measure_mono hsub
      _ ≤ ∑ w : Fin n → Bool, volume (generalizedCantorInterval c w) :=
        measure_iUnion_fintype_le _ _
      _ = ∑ _w : Fin n → Bool, ENNReal.ofReal (2 * c ^ (n + 1) / (1 - c)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [generalizedCantorInterval, Real.volume_Icc]
        congr 1; ring
      _ = ENNReal.ofReal ((2 * c / (1 - c)) * (2 * c) ^ n) := by
        have hr_nn : 0 ≤ 2 * c ^ (n + 1) / (1 - c) :=
          div_nonneg (mul_nonneg zero_le_two (pow_nonneg hc0.le _)) (by linarith)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast (2 ^ n),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        rw [pow_succ, mul_pow]
        ring
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * c / (1 - c)) * (2 * c) ^ n))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ (2 * c / (1 - c)) * (2 * c) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith : 2 * c < 1)
        ).const_mul (2 * c / (1 - c))
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound) zero_le

/-- For every `0 < c < 1 / 2`, `bernoulliConvolution c` is mutually singular with respect to
Lebesgue measure on `ℝ`. -/
theorem mutuallySingular_bernoulliConvolution_of_lt_half {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / 2) :
    bernoulliConvolution c ⟂ₘ volume :=
  ⟨(generalizedCantorSet c)ᶜ, (isCompact_generalizedCantorSet c).isClosed.measurableSet.compl,
    bernoulliConvolution_compl_generalizedCantorSet_eq_zero hc0 (by linarith),
    by simpa using volume_generalizedCantorSet_eq_zero hc0 hc⟩

/-- For every `|c| < 1 / 2`, `bernoulliConvolution c` is mutually singular with respect to Lebesgue
measure on `ℝ`. -/
theorem mutuallySingular_bernoulliConvolution_of_abs_lt_half {c : ℝ} (hc : |c| < 1 / 2) :
    bernoulliConvolution c ⟂ₘ volume := by
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · rw [← bernoulliConvolution_neg]
    exact mutuallySingular_bernoulliConvolution_of_lt_half (neg_pos.mpr hneg)
      (by simpa [abs_of_neg hneg] using hc)
  · rw [bernoulliConvolution_zero]
    exact MeasureTheory.mutuallySingular_dirac 0 volume
  · exact mutuallySingular_bernoulliConvolution_of_lt_half hpos
      (by simpa [abs_of_pos hpos] using hc)

end GeneralizedCantor

/-! ### Erdős's theorem at the reciprocal golden ratio $c = (\sqrt{5} - 1) / 2$ -/

section ErdosGoldenRatio

/-- The reciprocal golden ratio $(\sqrt{5} - 1) / 2 \approx 0.61803$, whose reciprocal is the
smallest Pisot--Vijayaraghavan number $(1 + \sqrt{5}) / 2$. -/
def invGoldenRatio : ℝ := (Real.sqrt 5 - 1) / 2

/-- Definitional formula for `ProbabilityTheory.invGoldenRatio`. -/
theorem invGoldenRatio_def : invGoldenRatio = (Real.sqrt 5 - 1) / 2 := by
  rfl

private lemma sqrt_five_bounds : (223 : ℝ) / 100 < Real.sqrt 5 ∧ Real.sqrt 5 < 224 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 223 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 224 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The reciprocal golden ratio lies strictly inside `(1 / 2, 1)`. -/
theorem invGoldenRatio_mem_Ioo : invGoldenRatio ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  rcases sqrt_five_bounds with ⟨hlow, hhigh⟩
  rw [invGoldenRatio_def, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

private def lucasInt : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucasInt (n + 1) + lucasInt n

private lemma golden_mul_invGoldenRatio :
    ((Real.sqrt 5 + 1) / 2) * invGoldenRatio = 1 := by
  rw [invGoldenRatio_def]
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  linarith

private lemma invGoldenRatio_sq : invGoldenRatio ^ 2 = 1 - invGoldenRatio := by
  rw [invGoldenRatio_def]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma lucasInt_cast_eq (n : ℕ) :
    (lucasInt n : ℝ) = ((Real.sqrt 5 + 1) / 2) ^ n + (-invGoldenRatio) ^ n := by
  let θ : ℝ := (Real.sqrt 5 + 1) / 2
  have hθ_sq : θ ^ 2 = θ + 1 := by
    dsimp only [θ]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hψ_sq : (-invGoldenRatio) ^ 2 = (-invGoldenRatio) + 1 := by
    nlinarith [invGoldenRatio_sq]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucasInt]
  | one =>
      dsimp only [lucasInt, θ]
      rw [invGoldenRatio_def]
      push_cast
      ring
  | more n ih0 ih1 =>
      change (lucasInt (n + 1) + lucasInt n : ℤ) = θ ^ (n + 2) + (-invGoldenRatio) ^ (n + 2)
      push_cast
      rw [ih1, ih0]
      have h1 : θ ^ (n + 2) = θ ^ n * θ ^ 2 := by ring
      have h2 : (-invGoldenRatio) ^ (n + 2) = (-invGoldenRatio) ^ n * (-invGoldenRatio) ^ 2 := by
        ring
      rw [h1, h2, hθ_sq, hψ_sq]
      ring

private lemma abs_cos_int_mul_pi_sub (k : ℤ) (x : ℝ) :
    |Real.cos ((k : ℝ) * Real.pi - x)| = |Real.cos x| := by
  induction k using Int.induction_on with
  | zero => simp [Real.cos_neg]
  | succ n ih =>
      push_cast at ih ⊢
      have hstep : ((n : ℝ) + 1) * Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi := by ring
      rw [hstep, Real.cos_add_pi, abs_neg, ih]
  | pred n ih =>
      push_cast at ih ⊢
      have hstep : (- (n : ℝ) - 1) * Real.pi - x = (-(n : ℝ) * Real.pi - x) - Real.pi := by ring
      rw [hstep, Real.cos_sub_pi, abs_neg, ih]

private lemma abs_cos_pi_mul_golden_pow (j : ℕ) :
    |Real.cos (Real.pi * ((Real.sqrt 5 + 1) / 2) ^ j)| =
      |Real.cos (Real.pi * invGoldenRatio ^ j)| := by
  have hθ : ((Real.sqrt 5 + 1) / 2) ^ j = (lucasInt j : ℝ) - (-invGoldenRatio) ^ j := by
    linarith [lucasInt_cast_eq j]
  have harg : Real.pi * ((Real.sqrt 5 + 1) / 2) ^ j =
      (lucasInt j : ℝ) * Real.pi - Real.pi * (-invGoldenRatio) ^ j := by
    rw [hθ]; ring
  rw [harg, abs_cos_int_mul_pi_sub]
  rcases Nat.even_or_odd j with hj | hj
  · rw [hj.neg_pow]
  · rw [hj.neg_pow, mul_neg, Real.cos_neg]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have hprod : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    calc
      (1 : ℝ) ≤ 1 + x * (1 - 2 * x) :=
        le_add_of_nonneg_right (mul_nonneg hx0 (by linarith))
      _ = (2 * x + 1) * (1 - x) := by ring
      _ ≤ Real.exp (2 * x) * (1 - x) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * x)) (by linarith)
  calc
    Real.exp (-(2 * x)) = Real.exp (-(2 * x)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(2 * x)) * (Real.exp (2 * x) * (1 - x)) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
    _ = 1 - x := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma norm_charFun_invGoldenRatio_pi_pos :
    0 < ‖MeasureTheory.charFun (bernoulliConvolution invGoldenRatio) Real.pi‖ := by
  rcases sqrt_five_bounds with ⟨hs5_lo, hs5_hi⟩
  have hφ_lo : (615 : ℝ) / 1000 < invGoldenRatio := by rw [invGoldenRatio_def]; linarith
  have hφ_hi : invGoldenRatio < 62 / 100 := by rw [invGoldenRatio_def]; linarith
  have hφ_pos : 0 < invGoldenRatio := by linarith
  have hφ_abs : |invGoldenRatio| < 1 := by rw [abs_of_pos hφ_pos]; linarith
  have hpi_lo : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1_neg : Real.cos (Real.pi * invGoldenRatio) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  have hφ2_pos : 0 < Real.pi * invGoldenRatio ^ 2 := mul_pos hpi_pos (pow_pos hφ_pos 2)
  have hφ2_hi : Real.pi * invGoldenRatio ^ 2 < Real.pi / 2 := by
    have hsq : invGoldenRatio ^ 2 = 1 - invGoldenRatio := invGoldenRatio_sq
    nlinarith
  have h2_pos : 0 < Real.cos (Real.pi * invGoldenRatio ^ 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2_hi⟩
  have hφ3_pos : 0 < Real.pi * invGoldenRatio ^ 3 := mul_pos hpi_pos (pow_pos hφ_pos 3)
  have hφ3_lt : Real.pi * invGoldenRatio ^ 3 < Real.pi / 2 := by
    have hpow : invGoldenRatio ^ 3 < invGoldenRatio ^ 2 :=
      pow_lt_pow_right_of_lt_one₀ hφ_pos (by linarith) (by omega)
    nlinarith
  have h3_pos : 0 < Real.cos (Real.pi * invGoldenRatio ^ 3) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ3_lt⟩
  have hrem_pos :
      0 < ‖MeasureTheory.charFun (bernoulliConvolution invGoldenRatio)
        (Real.pi * invGoldenRatio ^ 3)‖ := by
    let ν := bernoulliConvolution invGoldenRatio
    let u : ℝ := Real.pi * invGoldenRatio ^ 3
    have hu_pos : 0 < u := hφ3_pos
    have hre : Real.cos (Real.pi * invGoldenRatio ^ 2) ≤
        (MeasureTheory.charFun ν u).re := by
      rw [MeasureTheory.charFun_apply_real]
      have hint : Integrable (fun x : ℝ ↦ Complex.exp (↑u * ↑x * Complex.I)) ν :=
        Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
          (Eventually.of_forall fun x ↦ by
            have hnorm : ‖Complex.exp (↑u * ↑x * Complex.I)‖ = 1 := by
              simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (u * x)
            exact hnorm.le)
      rw [← RCLike.re_eq_complex_re, ← integral_re hint]
      have hre_exp (x : ℝ) : RCLike.re (Complex.exp (↑u * ↑x * Complex.I)) = Real.cos (u * x) := by
        have hexp : Complex.exp (↑u * ↑x * Complex.I) = Complex.exp (↑(u * x) * Complex.I) := by
          push_cast; ring_nf
        rw [RCLike.re_eq_complex_re, hexp, Complex.exp_ofReal_mul_I_re]
      simp_rw [hre_exp]
      dsimp only [ν]
      rw [bernoulliConvolution_def,
        integral_map (measurable_bernoulliConvolutionSeries invGoldenRatio).aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      have hpoint (ω : ℕ → Bool) :
          Real.cos (Real.pi * invGoldenRatio ^ 2) ≤
            Real.cos (u * bernoulliConvolutionSeries invGoldenRatio ω) := by
        have hb := abs_bernoulliConvolutionSeries_le hφ_abs ω
        rw [abs_of_pos hφ_pos, ← invGoldenRatio_sq] at hb
        have hub : |u * bernoulliConvolutionSeries invGoldenRatio ω| ≤
            Real.pi * invGoldenRatio ^ 2 := by
          rw [abs_mul, abs_of_pos hu_pos]
          calc
            Real.pi * invGoldenRatio ^ 3 * |bernoulliConvolutionSeries invGoldenRatio ω| ≤
                Real.pi * invGoldenRatio ^ 3 * (invGoldenRatio / invGoldenRatio ^ 2) :=
              mul_le_mul_of_nonneg_left hb hu_pos.le
            _ = Real.pi * invGoldenRatio ^ 2 := by field_simp [hφ_pos.ne']
        rw [← Real.cos_abs (u * bernoulliConvolutionSeries invGoldenRatio ω)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, hub.trans (hφ2_hi.le.trans (by linarith))⟩
          ⟨hφ2_pos.le, hφ2_hi.le.trans (by linarith)⟩ hub
      calc
        Real.cos (Real.pi * invGoldenRatio ^ 2) =
            ∫ _ω, Real.cos (Real.pi * invGoldenRatio ^ 2) ∂MeasureTheory.cantorUniformMeasure := by
          simp
        _ ≤ ∫ ω, Real.cos (u * bernoulliConvolutionSeries invGoldenRatio ω)
              ∂MeasureTheory.cantorUniformMeasure :=
          integral_mono (integrable_const _)
            (Integrable.of_bound (Continuous.aestronglyMeasurable
              (Real.continuous_cos.comp (continuous_const.mul
                (continuous_bernoulliConvolutionSeries invGoldenRatio)))) 1
              (Eventually.of_forall fun ω ↦ Real.abs_cos_le_one _)) hpoint
    exact (h2_pos.trans_le hre).trans_le (Complex.re_le_norm _)
  have hexp3 := charFun_bernoulliConvolution_eq_prod_mul hφ_abs 3 Real.pi
  rw [hexp3, norm_mul, norm_prod]
  refine mul_pos (Finset.prod_pos fun k hk ↦ ?_) hrem_pos
  rw [Complex.norm_real, Real.norm_eq_abs]
  fin_cases hk
  · simp [abs_pos.mpr h1_neg.ne]
  · simp [abs_pos.mpr h2_pos.ne']
  · simp [abs_pos.mpr h3_pos.ne']

/-- **Erdős's theorem (1939)** for the reciprocal golden ratio: the symmetric Bernoulli convolution
`bernoulliConvolution invGoldenRatio` at $c = (\sqrt{5} - 1) / 2 \in (1/2, 1)$ is mutually singular
with respect to Lebesgue measure on `ℝ`. -/
theorem mutuallySingular_bernoulliConvolution_invGoldenRatio :
    bernoulliConvolution invGoldenRatio ⟂ₘ volume := by
  let ν := bernoulliConvolution invGoldenRatio
  rcases bernoulliConvolution_ac_or_mutuallySingular invGoldenRatio with hac | hsing
  · exfalso
    rcases sqrt_five_bounds with ⟨hs5_lo, hs5_hi⟩
    have hφ_lo : (615 : ℝ) / 1000 < invGoldenRatio := by rw [invGoldenRatio_def]; linarith
    have hφ_hi : invGoldenRatio < 62 / 100 := by rw [invGoldenRatio_def]; linarith
    have hφ_pos : 0 < invGoldenRatio := by linarith
    have hφ_abs : |invGoldenRatio| < 1 := by rw [abs_of_pos hφ_pos]; linarith
    have hφ2_lt : invGoldenRatio ^ 2 < 1 := by rw [invGoldenRatio_sq]; linarith
    have hpi_lo : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    let θ : ℝ := (Real.sqrt 5 + 1) / 2
    have hθ_gt : (16 : ℝ) / 10 < θ := by dsimp only [θ]; linarith
    have hθφ : θ * invGoldenRatio = 1 := golden_mul_invGoldenRatio
    let a : ℕ → ℝ := fun j ↦ |Real.cos (Real.pi * invGoldenRatio ^ j)|
    have ha_le_one (j : ℕ) : a j ≤ 1 := Real.abs_cos_le_one _
    have ha_nonneg (j : ℕ) : 0 ≤ a j := abs_nonneg _
    have ha0 : 0 < a 0 := by simp [a]
    have ha1 : 0 < a 1 :=
      abs_pos.mpr (by
        simp only [pow_one]
        exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)).ne)
    have ha2 : 0 < a 2 := by
      have hsq : invGoldenRatio ^ 2 = 1 - invGoldenRatio := invGoldenRatio_sq
      have hφ2_pos : 0 < Real.pi * invGoldenRatio ^ 2 := mul_pos hpi_pos (pow_pos hφ_pos 2)
      exact abs_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩).ne'
    let Csum : ℝ := Real.pi ^ 2 / (1 - invGoldenRatio ^ 2)
    let δ : ℝ := (a 0 * a 1 * a 2) * Real.exp (-Csum) *
      ‖MeasureTheory.charFun ν Real.pi‖
    have hδ_pos : 0 < δ :=
      mul_pos (mul_pos (mul_pos (mul_pos ha0 ha1) ha2) (Real.exp_pos _))
        norm_charFun_invGoldenRatio_pi_pos
    have htail_ge (k : ℕ) :
        Real.exp (-((Real.pi * invGoldenRatio ^ (k + 3)) ^ 2)) ≤ a (k + 3) := by
      let u := Real.pi * invGoldenRatio ^ (k + 3)
      have hu_pos : 0 < u := mul_pos hpi_pos (pow_pos hφ_pos (k + 3))
      have hu_lt : u < 1 := by
        have hpow_le : invGoldenRatio ^ (k + 3) ≤ invGoldenRatio ^ 3 :=
          pow_le_pow_of_le_one hφ_pos.le (by linarith) (by omega)
        have hpow3 : invGoldenRatio ^ 3 < 24 / 100 := by
          calc
            invGoldenRatio ^ 3 < (62 / 100 : ℝ) ^ 3 :=
              pow_lt_pow_left₀ hφ_hi hφ_pos.le (by omega)
            _ < 24 / 100 := by norm_num
        dsimp only [u]
        nlinarith
      have hcos_pos : 0 ≤ Real.cos u :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, hu_lt.le.trans (by linarith)⟩
      have hx_half : u ^ 2 / 2 ≤ 1 / 2 := by nlinarith
      calc
        Real.exp (-(u ^ 2)) = Real.exp (-(2 * (u ^ 2 / 2))) := by ring_nf
        _ ≤ 1 - u ^ 2 / 2 := exp_neg_two_mul_le_one_sub (by positivity) hx_half
        _ ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
        _ = |Real.cos u| := (abs_of_nonneg hcos_pos).symm
    have hprod_ge (m : ℕ) :
        (a 0 * a 1 * a 2) * Real.exp (-Csum) ≤ ∏ j ∈ Finset.range m, a j := by
      have hanti : Antitone (fun n : ℕ ↦ ∏ j ∈ Finset.range n, a j) :=
        antitone_nat_of_succ_le fun n ↦ by
          rw [Finset.prod_range_succ]
          exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ ha_nonneg j) (ha_le_one n)
      by_cases hm : m < 3
      · refine le_trans ?_ (hanti (le_of_lt hm))
        dsimp only
        have h3 : ∏ j ∈ Finset.range 3, a j = a 0 * a 1 * a 2 := by
          simp [Finset.prod_range_succ]
        rw [h3]
        have hC_nn : 0 ≤ Csum := div_nonneg (sq_nonneg _) (by linarith)
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
      · obtain ⟨N, rfl⟩ : ∃ N, m = 3 + N := ⟨m - 3, by omega⟩
        rw [Finset.prod_range_add]
        have h3 : ∏ j ∈ Finset.range 3, a j = a 0 * a 1 * a 2 := by
          simp [Finset.prod_range_succ]
        rw [h3]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          Real.exp (-Csum) ≤
              Real.exp (- ∑ k ∈ Finset.range N, (Real.pi * invGoldenRatio ^ (3 + k)) ^ 2) := by
            refine Real.exp_le_exp.mpr (neg_le_neg ?_)
            have hsum_le : ∑ k ∈ Finset.range N, (Real.pi * invGoldenRatio ^ (3 + k)) ^ 2 ≤
                ∑ k ∈ Finset.range N, Real.pi ^ 2 * (invGoldenRatio ^ 2) ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hle1 : invGoldenRatio ^ 6 ≤ 1 :=
                pow_le_one₀ hφ_pos.le (by linarith)
              calc
                (Real.pi * invGoldenRatio ^ (3 + k)) ^ 2 =
                    Real.pi ^ 2 * (invGoldenRatio ^ 2) ^ k * invGoldenRatio ^ 6 := by ring
                _ ≤ Real.pi ^ 2 * (invGoldenRatio ^ 2) ^ k * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (by positivity)
                _ = Real.pi ^ 2 * (invGoldenRatio ^ 2) ^ k := mul_one _
            have hgeo := Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
              ((summable_geometric_of_lt_one (sq_nonneg _) hφ2_lt).mul_left (Real.pi ^ 2))
            have htsum : (∑' k : ℕ, Real.pi ^ 2 * (invGoldenRatio ^ 2) ^ k) = Csum := by
              simpa [Csum, div_eq_mul_inv] using
                ((hasSum_geometric_of_lt_one (sq_nonneg _) hφ2_lt).mul_left
                  (Real.pi ^ 2)).tsum_eq
            exact hsum_le.trans (hgeo.trans_eq htsum)
          _ = ∏ k ∈ Finset.range N,
                Real.exp (-((Real.pi * invGoldenRatio ^ (3 + k)) ^ 2)) := by
            rw [← Finset.sum_neg_distrib, Real.exp_sum]
          _ ≤ ∏ k ∈ Finset.range N, a (3 + k) := by
            gcongr with k _
            simpa [add_comm 3 k] using htail_ge k
    have hnorm_ge (m : ℕ) : δ ≤ ‖MeasureTheory.charFun ν (Real.pi * θ ^ m)‖ := by
      have hexp := charFun_bernoulliConvolution_eq_prod_mul hφ_abs m (Real.pi * θ ^ m)
      have harg_m : Real.pi * θ ^ m * invGoldenRatio ^ m = Real.pi := by
        rw [mul_assoc, ← mul_pow, hθφ, one_pow, mul_one]
      dsimp only [ν]
      rw [hexp, harg_m, norm_mul, norm_prod]
      have hrefl : (∏ k ∈ Finset.range m,
            ‖(Real.cos (Real.pi * θ ^ m * invGoldenRatio ^ (k + 1)) : ℂ)‖) =
          ∏ j ∈ Finset.range m, a j := by
        rw [← Finset.prod_range_reflect]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
        have hpow : θ ^ m * invGoldenRatio ^ (m - 1 - k + 1) = θ ^ k := by
          have hm_split : m = k + (m - 1 - k + 1) := by omega
          have h1 : θ ^ m = θ ^ k * θ ^ (m - 1 - k + 1) := by rw [← pow_add, ← hm_split]
          rw [h1, mul_assoc, ← mul_pow, hθφ, one_pow, mul_one]
        rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc, hpow, abs_cos_pi_mul_golden_pow]
      rw [hrefl]
      exact mul_le_mul_of_nonneg_right (hprod_ge m) (norm_nonneg _)
    have hν_eq : ν = volume.withDensity (ν.rnDeriv volume) := by
      have hdec := Measure.haveLebesgueDecomposition_add ν volume
      rw [Measure.singularPart_eq_zero_of_ac hac, zero_add] at hdec
      exact hdec
    let F : ℝ → ℂ := fun v ↦ ((ν.rnDeriv volume v).toReal : ℂ)
    have hchar_eq (m : ℕ) :
        MeasureTheory.charFun ν (Real.pi * θ ^ m) =
          ∫ v : ℝ, Real.fourierChar (-(v * (-(θ ^ m / 2)))) • F v := by
      rw [MeasureTheory.charFun_apply_real]
      conv_lhs => rw [hν_eq]
      rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν volume)
        (Measure.rnDeriv_lt_top ν volume)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only [F]
      rw [Circle.smul_def, Real.fourierChar_apply]
      have harg : (2 * Real.pi * -(v * -(θ ^ m / 2)) : ℝ) = Real.pi * θ ^ m * v := by ring
      rw [harg, Complex.real_smul]
      push_cast
      ring_nf
    have hco : Tendsto (fun m : ℕ ↦ -(θ ^ m / 2)) atTop (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      have hpow_top : Tendsto (fun m : ℕ ↦ θ ^ m / 2) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_div_const (by norm_num)
      exact (Filter.tendsto_neg_atTop_atBot.comp hpow_top).mono_right le_sup_left
    have hrl := (Real.tendsto_integral_exp_smul_cocompact F).comp hco
    have hzero' : Tendsto
        (fun m : ℕ ↦ ‖∫ v : ℝ, Real.fourierChar (-(v * (-(θ ^ m / 2)))) • F v‖)
        atTop (𝓝 0) := by
      simpa using hrl.norm
    have hzero : Tendsto (fun m : ℕ ↦ ‖MeasureTheory.charFun ν (Real.pi * θ ^ m)‖)
        atTop (𝓝 0) :=
      hzero'.congr fun m ↦ by rw [← hchar_eq m]
    have hle0 : δ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hzero hnorm_ge
    linarith
  · exact hsing

/-- There exists a parameter `c ∈ (1 / 2, 1)` for which `bernoulliConvolution c` is mutually
singular with respect to Lebesgue measure on `ℝ`. -/
theorem exists_mem_Ioo_half_one_mutuallySingular_bernoulliConvolution :
    ∃ c ∈ Set.Ioo (1 / 2 : ℝ) 1, bernoulliConvolution c ⟂ₘ volume :=
  ⟨invGoldenRatio, invGoldenRatio_mem_Ioo, mutuallySingular_bernoulliConvolution_invGoldenRatio⟩

end ErdosGoldenRatio

end ProbabilityTheory
