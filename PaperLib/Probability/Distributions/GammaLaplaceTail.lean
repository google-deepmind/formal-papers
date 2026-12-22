module

public import PaperLib.Probability.Distributions.RayleighFading.Erlang
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Erlang/Gamma Laplace-Derivative Tail Identities

This module develops exponential moment integrability, iterated Laplace-transform derivatives, and
closed-form threshold probabilities comparing an integer-shape Gamma (or Erlang or exponential)
random variable against an independent nonnegative random variable via derivatives of its Laplace
transform $s \mapsto \mathbb{E}[e^{-s I}]$.

## Main declarations

* `PaperLib.ProbabilityTheory.integrable_exp_neg_mul_of_ae_nonneg`: for an almost surely
  nonnegative random variable `X` on a finite measure space and `0 ≤ s`, `exp (-s * X)` is
  integrable.
* `PaperLib.ProbabilityTheory.Iio_zero_subset_interior_integrableExpSet`: `(-∞, 0)` lies in the
  interior of `integrableExpSet X P` whenever `0 ≤ᵐ[P] X`.
* `PaperLib.ProbabilityTheory.integrable_pow_mul_exp_neg_mul_of_ae_nonneg`: for `0 < s`,
  `X ^ k * exp (-s * X)` is integrable for every `k : ℕ`.
* `PaperLib.ProbabilityTheory.iteratedDeriv_mgf_neg`: for `0 < s`, the `k`-th derivative of
  `t ↦ mgf X P (-t)` at `s` equals `(-1) ^ k * ∫ ω, X ω ^ k * exp (-s * X ω) ∂P`.
* `PaperLib.ProbabilityTheory.iteratedDeriv_mgf_neg_const_mul`: scaling law for iterated
  derivatives of `t ↦ mgf (fun ω ↦ a * X ω) P (-t)`.
* `PaperLib.ProbabilityTheory.measureReal_lt_of_indepFun_gammaMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_le_of_indepFun_gammaMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_mul_lt_of_indepFun_gammaMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_mul_le_of_indepFun_gammaMeasure`: closed-form
  Laplace-derivative representations of `P.real {ω | I ω < H ω}`, `P.real {ω | I ω ≤ H ω}`,
  `P.real {ω | c * I ω < H ω}`, and `P.real {ω | c * I ω ≤ H ω}` when `H ~ Gamma(m, r)`
  (`1 ≤ m`, `0 < r`) is independent of `I ≥ 0`.
* `PaperLib.ProbabilityTheory.measureReal_mul_lt_of_indepFun_erlangMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_mul_le_of_indepFun_erlangMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_mul_lt_of_indepFun_expMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_mul_le_of_indepFun_expMeasure`: specializations to
  `erlangMeasure` and `expMeasure`.

## References

* Harris K. Armeniakos, Petros S. Bithas, Athanasios G. Kanatas, Harpreet S. Dhillon, *Joint
  Communication and Sensing in Aerial Corridors: A Novel Stochastic Geometry Framework*,
  arXiv:2610.01359 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Exponential integrability and MGF derivatives for nonnegative random variables -/

/-- For an almost everywhere nonnegative random variable `X` on a finite measure space and `0 ≤ s`,
the damped exponential `ω ↦ Real.exp (-s * X ω)` is bounded between `0` and `1` almost everywhere
and hence integrable. -/
private theorem integrable_exp_neg_mul_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (-s * X ω)) P := by
  refine Integrable.of_mem_Icc (0 : ℝ) 1
    (Real.measurable_exp.comp_aemeasurable (hX.const_mul (-s))) ?_
  filter_upwards [hX0] with ω hω
  exact ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hω)⟩

/-- For an almost everywhere nonnegative random variable `X` on a finite measure space, the open
negative half-line `Set.Iio 0` lies inside `interior (integrableExpSet X P)`. -/
theorem Iio_zero_subset_interior_integrableExpSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X) :
    Set.Iio (0 : ℝ) ⊆ interior (integrableExpSet X P) := by
  refine interior_maximal (fun t ht ↦ ?_) isOpen_Iio
  have h := integrable_exp_neg_mul_of_ae_nonneg hX hX0
    (s := -t) (neg_nonneg.mpr (Set.mem_Iio.mp ht).le)
  change Integrable (fun ω ↦ Real.exp (t * X ω)) P
  simpa only [neg_neg] using h

/-- For an almost everywhere nonnegative random variable `X` on a finite measure space and `0 < s`,
every polynomial-exponential moment integrand `ω ↦ X ω ^ k * Real.exp (-s * X ω)` is
integrable. -/
theorem integrable_pow_mul_exp_neg_mul_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX0 : 0 ≤ᵐ[P] X) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k * Real.exp (-s * X ω)) P :=
  integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (Iio_zero_subset_interior_integrableExpSet hX hX0 (Set.mem_Iio.mpr (neg_lt_zero.mpr hs))) k

/-- For an almost everywhere nonnegative random variable `X` on a finite measure space and `0 < s`,
the `k`-th derivative of the Laplace transform `t ↦ mgf X P (-t)` at `s` equals
`(-1) ^ k * ∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂P`. -/
theorem iteratedDeriv_mgf_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    iteratedDeriv k (fun t ↦ mgf X P (-t)) s =
      (-1 : ℝ) ^ k * ∫ ω, X ω ^ k * Real.exp (-s * X ω) ∂P := by
  rw [iteratedDeriv_comp_neg, smul_eq_mul,
    iteratedDeriv_mgf (Iio_zero_subset_interior_integrableExpSet hX hX0
      (Set.mem_Iio.mpr (neg_lt_zero.mpr hs))) k]

/-- Scaling law for iterated derivatives of the Laplace transform: the `k`-th derivative of
`t ↦ mgf (fun ω ↦ a * X ω) P (-t)` at `s` equals
`a ^ k * iteratedDeriv k (fun u ↦ mgf X P (-u)) (a * s)`. -/
theorem iteratedDeriv_mgf_neg_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) (a s : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t ↦ mgf (fun ω ↦ a * X ω) P (-t)) s =
      a ^ k * iteratedDeriv k (fun u ↦ mgf X P (-u)) (a * s) := by
  have hfun : (fun t ↦ mgf (fun ω ↦ a * X ω) P (-t)) =
      fun t ↦ (fun u ↦ mgf X P (-u)) (a * t) := by
    funext t
    rw [mgf_const_mul, mul_neg]
  rw [hfun]
  simpa only [smul_eq_mul] using
    congrFun (TauCeti.iteratedDeriv_comp_mul_left k a (fun u ↦ mgf X P (-u))) s

/-! ### Gamma, Erlang, and exponential Laplace-derivative tail identities -/

private lemma measureReal_indepFun_gammaMeasure_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ} {n : ℕ}
    {r : ℝ} (hr : 0 < r) (hind : H ⟂ᵢ[P] I)
    (hH : HasLaw H (gammaMeasure ((n : ℝ) + 1) r) P) (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hslice : ∀ y : ℝ, (gammaMeasure ((n : ℝ) + 1) r).real {x : ℝ | (x, y) ∈ S} =
      erlangTail (n + 1) r y) :
    P.real {ω | (H ω, I ω) ∈ S} =
      ∑ k ∈ Finset.range (n + 1),
        ((-r) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) r := by
  let μH : Measure ℝ := gammaMeasure ((n : ℝ) + 1) r
  let μI : Measure ℝ := P.map I
  have hprobH : IsProbabilityMeasure μH :=
    isProbabilityMeasure_gammaMeasure (by positivity) hr
  have hI_law : HasLaw I μI P := hasLaw_map hI
  have hprobI : IsProbabilityMeasure μI :=
    (Measure.isProbabilityMeasure_map_iff hI).mpr inferInstance
  have hpair : HasLaw (fun ω ↦ (H ω, I ω)) (μH.prod μI) P := hind.hasLaw_prod hH hI_law
  have hpre : P.real {ω | (H ω, I ω) ∈ S} = (μH.prod μI).real S := by
    rw [hpair.measureReal_eq (p := fun z : ℝ × ℝ ↦ z ∈ S) hS, Set.ofPred_mem_eq]
  rw [hpre, ← integral_indicator_one hS]
  have hint_ind : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (μH.prod μI) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [integral_prod_symm _ hint_ind]
  have hinner : ∀ y : ℝ,
      (∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂μH) = erlangTail (n + 1) r y := by
    intro y
    have hslice_meas : MeasurableSet {x : ℝ | (x, y) ∈ S} :=
      hS.preimage (measurable_id.prodMk measurable_const)
    have hind_eq : (fun x : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
        {x : ℝ | (x, y) ∈ S}.indicator 1 := by
      funext x
      by_cases hx : (x, y) ∈ S <;> simp [hx]
    rw [hind_eq, integral_indicator_one hslice_meas]
    exact hslice y
  simp_rw [hinner]
  have htail_meas : Measurable (erlangTail (n + 1) r) := by
    have heq : erlangTail (n + 1) r = fun y : ℝ ↦
        if 0 ≤ y then Real.exp (-r * y) *
          ∑ k ∈ Finset.range (n + 1), (r * y) ^ k / (k.factorial : ℝ) else 1 := by
      funext y
      exact erlangTail_def (n + 1) r y
    rw [heq]
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  rw [show μI = P.map I from rfl, integral_map hI htail_meas.aestronglyMeasurable]
  have hae : (fun ω ↦ erlangTail (n + 1) r (I ω)) =ᵐ[P] fun ω ↦
      ∑ k ∈ Finset.range (n + 1),
        (r ^ k / (k.factorial : ℝ)) * (I ω ^ k * Real.exp (-r * I ω)) := by
    filter_upwards [hI0] with ω hω
    rw [erlangTail_of_nonneg (n + 1) r hω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  have hint_term : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun ω ↦ (r ^ k / (k.factorial : ℝ)) * (I ω ^ k * Real.exp (-r * I ω))) P :=
    fun k _ ↦ (integrable_pow_mul_exp_neg_mul_of_ae_nonneg hI hI0 hr k).const_mul _
  rw [integral_congr_ae hae, integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  have hderiv := iteratedDeriv_mgf_neg hI hI0 hr k
  have hsign : (-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ mgf I P (-s)) r =
      ∫ ω, I ω ^ k * Real.exp (-r * I ω) ∂P := by
    rw [hderiv, ← mul_assoc, ← mul_pow]
    norm_num
  have hpow : (r ^ k / (k.factorial : ℝ)) * (-1 : ℝ) ^ k = (-r) ^ k / (k.factorial : ℝ) := by
    rw [div_mul_eq_mul_div, ← mul_pow, mul_neg_one]
  rw [← hsign, ← mul_assoc, hpow]

/-- Exact Laplace-derivative formula for `P.real {ω | I ω < H ω}` when `H ~ gammaMeasure m r`
(`1 ≤ m`, `0 < r`) is independent of a nonnegative random variable `I`. -/
theorem measureReal_lt_of_indepFun_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) (hind : H ⟂ᵢ[P] I) (hH : HasLaw H (gammaMeasure (m : ℝ) r) P)
    (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | I ω < H ω} =
      ∑ k ∈ Finset.range m,
        ((-r) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) r := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.cast_succ] at hH
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  refine measureReal_indepFun_gammaMeasure_aux hr hind hH hI hI0 hS fun y ↦ ?_
  have hset : {x : ℝ | (x, y) ∈ S} = Set.Ioi y := rfl
  rw [hset, measureReal_Ioi_gammaMeasure_nat_succ n hr y]

/-- Exact Laplace-derivative formula for `P.real {ω | I ω ≤ H ω}` when `H ~ gammaMeasure m r`
(`1 ≤ m`, `0 < r`) is independent of a nonnegative random variable `I`. -/
theorem measureReal_le_of_indepFun_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) (hind : H ⟂ᵢ[P] I) (hH : HasLaw H (gammaMeasure (m : ℝ) r) P)
    (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | I ω ≤ H ω} =
      ∑ k ∈ Finset.range m,
        ((-r) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) r := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.cast_succ] at hH
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 ≤ z.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  refine measureReal_indepFun_gammaMeasure_aux hr hind hH hI hI0 hS fun y ↦ ?_
  have hset : {x : ℝ | (x, y) ∈ S} = Set.Ici y := rfl
  rw [hset, measureReal_Ici_gammaMeasure_nat_succ n hr y]

/-- Exact Laplace-derivative formula for `P.real {ω | c * I ω < H ω}` when `H ~ gammaMeasure m r`
(`1 ≤ m`, `0 < r`) is independent of a nonnegative random variable `I` and `0 < c`. -/
theorem measureReal_mul_lt_of_indepFun_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hind : H ⟂ᵢ[P] I)
    (hH : HasLaw H (gammaMeasure (m : ℝ) r) P) (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | c * I ω < H ω} =
      ∑ k ∈ Finset.range m,
        ((-r * c) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) (r * c) := by
  have hindc : H ⟂ᵢ[P] (fun ω ↦ c * I ω) := hind.comp measurable_id (measurable_const_mul c)
  have hIc : AEMeasurable (fun ω ↦ c * I ω) P := hI.const_mul c
  have hIc0 : 0 ≤ᵐ[P] (fun ω ↦ c * I ω) := hI0.mono fun _ hω ↦ mul_nonneg hc.le hω
  rw [measureReal_lt_of_indepFun_gammaMeasure hm hr hindc hH hIc hIc0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_mgf_neg_const_mul I P c r k, ← mul_assoc, mul_comm c r]
  congr 1
  rw [mul_comm ((-r) ^ k / (k.factorial : ℝ)) (c ^ k), ← mul_div_assoc, ← mul_pow, mul_comm c (-r)]

/-- Exact Laplace-derivative formula for `P.real {ω | c * I ω ≤ H ω}` when `H ~ gammaMeasure m r`
(`1 ≤ m`, `0 < r`) is independent of a nonnegative random variable `I` and `0 < c`. -/
theorem measureReal_mul_le_of_indepFun_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hind : H ⟂ᵢ[P] I)
    (hH : HasLaw H (gammaMeasure (m : ℝ) r) P) (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | c * I ω ≤ H ω} =
      ∑ k ∈ Finset.range m,
        ((-r * c) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) (r * c) := by
  have hindc : H ⟂ᵢ[P] (fun ω ↦ c * I ω) := hind.comp measurable_id (measurable_const_mul c)
  have hIc : AEMeasurable (fun ω ↦ c * I ω) P := hI.const_mul c
  have hIc0 : 0 ≤ᵐ[P] (fun ω ↦ c * I ω) := hI0.mono fun _ hω ↦ mul_nonneg hc.le hω
  rw [measureReal_le_of_indepFun_gammaMeasure hm hr hindc hH hIc hIc0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_mgf_neg_const_mul I P c r k, ← mul_assoc, mul_comm c r]
  congr 1
  rw [mul_comm ((-r) ^ k / (k.factorial : ℝ)) (c ^ k), ← mul_div_assoc, ← mul_pow, mul_comm c (-r)]

/-- Exact Laplace-derivative formula for `P.real {ω | c * I ω < H ω}` when `H ~ erlangMeasure m r`
(`1 ≤ m`, `0 < r`) is independent of a nonnegative random variable `I` and `0 < c`. -/
theorem measureReal_mul_lt_of_indepFun_erlangMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hind : H ⟂ᵢ[P] I)
    (hH : HasLaw H (erlangMeasure m r) P) (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | c * I ω < H ω} =
      ∑ k ∈ Finset.range m,
        ((-r * c) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) (r * c) := by
  rw [erlangMeasure_def, ite_eq_right (by omega : m ≠ 0)] at hH
  exact measureReal_mul_lt_of_indepFun_gammaMeasure hm hr hc hind hH hI hI0

/-- Exact Laplace-derivative formula for `P.real {ω | c * I ω ≤ H ω}` when `H ~ erlangMeasure m r`
(`1 ≤ m`, `0 < r`) is independent of a nonnegative random variable `I` and `0 < c`. -/
theorem measureReal_mul_le_of_indepFun_erlangMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hind : H ⟂ᵢ[P] I)
    (hH : HasLaw H (erlangMeasure m r) P) (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | c * I ω ≤ H ω} =
      ∑ k ∈ Finset.range m,
        ((-r * c) ^ k / (k.factorial : ℝ)) * iteratedDeriv k (fun s ↦ mgf I P (-s)) (r * c) := by
  rw [erlangMeasure_def, ite_eq_right (by omega : m ≠ 0)] at hH
  exact measureReal_mul_le_of_indepFun_gammaMeasure hm hr hc hind hH hI hI0

/-- Exponential Laplace-transform tail identity (`m = 1` specialization): when `H ~ expMeasure r`
(`0 < r`) is independent of a nonnegative random variable `I` and `0 < c`,
`P.real {ω | c * I ω < H ω} = mgf I P (-(r * c))`. -/
theorem measureReal_mul_lt_of_indepFun_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ}
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hind : H ⟂ᵢ[P] I)
    (hH : HasLaw H (expMeasure r) P) (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | c * I ω < H ω} = mgf I P (-(r * c)) := by
  have hH' : HasLaw H (gammaMeasure ((1 : ℕ) : ℝ) r) P := by
    simpa [expMeasure] using hH
  have h := measureReal_mul_lt_of_indepFun_gammaMeasure le_rfl hr hc hind hH' hI hI0
  simpa using h

/-- Exponential Laplace-transform tail identity (`m = 1` specialization): when `H ~ expMeasure r`
(`0 < r`) is independent of a nonnegative random variable `I` and `0 < c`,
`P.real {ω | c * I ω ≤ H ω} = mgf I P (-(r * c))`. -/
theorem measureReal_mul_le_of_indepFun_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H I : Ω → ℝ}
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hind : H ⟂ᵢ[P] I)
    (hH : HasLaw H (expMeasure r) P) (hI : AEMeasurable I P) (hI0 : 0 ≤ᵐ[P] I) :
    P.real {ω | c * I ω ≤ H ω} = mgf I P (-(r * c)) := by
  have hH' : HasLaw H (gammaMeasure ((1 : ℕ) : ℝ) r) P := by
    simpa [expMeasure] using hH
  have h := measureReal_mul_le_of_indepFun_gammaMeasure le_rfl hr hc hind hH' hI hI0
  simpa using h

/-! ### Concrete Non-Vacuity Witness -/

/-- Concrete intended-domain witness on `(gammaMeasure 2 2).prod (expMeasure 1)`: for
independent `H ~ Gamma(2, 2)` and `I ~ Exp(1)`, the threshold event `{ω | I ω < H ω}` has
probability `5 / 9 = 1 / 3 + 2 / 9`, strictly inside `(0, 1)`. -/
private theorem exists_gammaLaplaceTail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H I : Ω → ℝ),
      H ⟂ᵢ[P] I ∧ HasLaw H (gammaMeasure (2 : ℝ) 2) P ∧ HasLaw I (expMeasure 1) P ∧
      P.real {ω | I ω < H ω} = 5 / 9 ∧
      0 < P.real {ω | I ω < H ω} ∧ P.real {ω | I ω < H ω} < 1 := by
  let P : Measure (ℝ × ℝ) := (gammaMeasure 2 2).prod (expMeasure 1)
  have _ : IsProbabilityMeasure (gammaMeasure (2 : ℝ) 2) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have _ : IsProbabilityMeasure P := inferInstance
  have hH : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMeasure (2 : ℝ) 2) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hI : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod hH hI).mpr HasLaw.id
  have hI0 : 0 ≤ᵐ[P] (Prod.snd : ℝ × ℝ → ℝ) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hI] with ω hω
    exact hω.le
  have htail : P.real {ω | ω.2 < ω.1} = 5 / 9 := by
    have hH' : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gammaMeasure ((2 : ℕ) : ℝ) 2) P := by
      simpa using hH
    have hform := measureReal_lt_of_indepFun_gammaMeasure (m := 2) (by omega)
      (by norm_num : (0 : ℝ) < 2) hind hH' hI.aemeasurable hI0
    have hmgf_eq : (fun s : ℝ ↦ mgf (Prod.snd : ℝ × ℝ → ℝ) P (-s)) =ᶠ[𝓝 (2 : ℝ)]
        fun s : ℝ ↦ (1 + s)⁻¹ := by
      filter_upwards [isOpen_Ioi.eventually_mem (by norm_num : (2 : ℝ) ∈ Set.Ioi (-1 : ℝ))]
        with s hs
      have hneg : -s < 1 := by linarith [Set.mem_Ioi.mp hs]
      rw [← mgf_id_map hI.aemeasurable, hI.map_eq,
        TauCeti.Probability.mgf_id_expMeasure one_pos hneg]
      rw [sub_neg_eq_add, one_div]
    have hd0 : iteratedDeriv 0 (fun s : ℝ ↦ mgf (Prod.snd : ℝ × ℝ → ℝ) P (-s)) 2 = 1 / 3 := by
      rw [hmgf_eq.iteratedDeriv_eq 0, iteratedDeriv_zero]
      norm_num
    have hd1 : iteratedDeriv 1 (fun s : ℝ ↦ mgf (Prod.snd : ℝ × ℝ → ℝ) P (-s)) 2 = -1 / 9 := by
      rw [hmgf_eq.iteratedDeriv_eq 1, iteratedDeriv_one]
      have hd : deriv (fun s : ℝ ↦ (1 + s)⁻¹) 2 = -1 / (1 + 2) ^ 2 := by
        simpa only [id_eq] using
          (((hasDerivAt_id (2 : ℝ)).const_add (1 : ℝ)).fun_inv (by norm_num)).deriv
      rw [hd]
      norm_num
    rw [hform, Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1]
    norm_num
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, Prod.fst, Prod.snd, hind, hH, hI, htail, ?_, ?_⟩
  · rw [htail]; norm_num
  · rw [htail]; norm_num

end PaperLib.ProbabilityTheory

end
