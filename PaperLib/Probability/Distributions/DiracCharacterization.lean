/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Characterization of Dirac Measures via Pairwise Independence

Characteristic-function characterization of degenerate (Dirac / almost surely constant) real
random variables via independence of `X + Y` and `Y` when `X` and `Y` are already independent,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. If `X, Y : Ω → ℝ` are a.e. measurable on a probability space `(Ω, P)` with `X ⟂ᵢ[P] Y` and
   `(X + Y) ⟂ᵢ[P] Y`, then the law `P.map Y` equals `Measure.dirac c` for some `c : ℝ`, and
   hence `Y =ᵐ[P] fun _ ↦ c`.
2. Symmetric forms `(fun ω ↦ X ω + Y ω) ⟂ᵢ[P] Y`, `X ⟂ᵢ[P] (X + Y)`, and
   `X ⟂ᵢ[P] (fun ω ↦ X ω + Y ω)` (yielding a.e. constancy of `X`).
3. Positive non-degenerate witness (`X ~ N(0, 1)` independent of constant `Y = c`) and sharpness
   counterexamples showing that neither independence hypothesis can be omitted.

## Main results

- `ProbabilityTheory.IndepFun.exists_map_eq_dirac_of_add_left`,
  `ProbabilityTheory.IndepFun.exists_ae_eq_const_of_add_left`,
  `ProbabilityTheory.IndepFun.exists_ae_eq_const_of_fun_add_left`:
  if `X ⟂ᵢ[P] Y` and `(X + Y) ⟂ᵢ[P] Y`, then `P.map Y = Measure.dirac c` and `Y` is a.e.
  constant.
- `ProbabilityTheory.IndepFun.exists_ae_eq_const_of_add_right`,
  `ProbabilityTheory.IndepFun.exists_ae_eq_const_of_fun_add_right`:
  symmetric characterizations concluding `X` is a.e. constant when `X ⟂ᵢ[P] Y` and
  `X ⟂ᵢ[P] (X + Y)`.
- `ProbabilityTheory.exists_indepFun_add_left_and_not_ae_eq_const_left`,
  `ProbabilityTheory.exists_indepFun_add_left_not_indepFun`,
  `ProbabilityTheory.exists_indepFun_not_indepFun_add_left`:
  positive non-degenerate witness and sharpness counterexamples for each independence hypothesis.

## References

- H. Cramér, *Über eine Eigenschaft der normalen Verteilungsfunktion*, Math. Z. 41 (1936),
  405–414, `doi:10.1007/bf01180430`.
- O. Kallenberg, *Foundations of Modern Probability*, Springer, 2002 / 2021,
  `doi:10.1007/978-1-4757-4015-8`, `doi:10.1007/978-3-030-61871-1`.
- Ju. V. Linnik and I. V. Ostrovskiĭ, *Decomposition of Random Variables and Vectors*,
  AMS, 2008, `doi:10.1090/mmono/048`.
* Kazuki Okamura, *Non-existence of measurable solutions of certain functional equations via
  probabilistic approaches*, arXiv:2105.09804 (2021) (source licensed under CC BY 4.0).

## Tags

probability, characteristic function, Dirac measure, pairwise independence, functional equation
-/

public section

open MeasureTheory Set
open scoped Complex

namespace ProbabilityTheory

open TauCeti.Probability

section DiracCharacterization

private theorem charFun_map_const_mul_add_const_mul_at_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hUV : U ⟂ᵢ[P] V) (a b : ℝ) :
    charFun (P.map (fun ω ↦ a * U ω + b * V ω)) 1 =
      charFun (P.map U) a * charFun (P.map V) b := by
  have hind : (fun ω ↦ a * U ω) ⟂ᵢ[P] (fun ω ↦ b * V ω) :=
    hUV.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hmul : charFun (P.map (fun ω ↦ a * U ω + b * V ω)) 1 =
      charFun (P.map (fun ω ↦ a * U ω)) 1 * charFun (P.map (fun ω ↦ b * V ω)) 1 :=
    congrArg (fun f ↦ f 1) (hind.charFun_map_fun_add_eq_mul (hU.const_mul a) (hV.const_mul b))
  rw [hmul, charFun_map_mul_comp hU, charFun_map_mul_comp hV, mul_one, mul_one]

/-- **Characteristic-function characterization of Dirac laws:** if `X` and `Y` are a.e. measurable
real random variables on a probability space `(Ω, P)` such that `X ⟂ᵢ[P] Y` and `(X + Y) ⟂ᵢ[P] Y`,
then the pushforward law `P.map Y` equals `Measure.dirac c` for some `c : ℝ`. -/
theorem IndepFun.exists_map_eq_dirac_of_add_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hadd : (X + Y) ⟂ᵢ[P] Y) :
    ∃ c : ℝ, P.map Y = Measure.dirac c := by
  let φX : ℝ → ℂ := charFun (P.map X)
  let φY : ℝ → ℂ := charFun (P.map Y)
  -- Step 1: Compare characteristic functions of `s * (X + Y) + t * Y` and `s * X + (s + t) * Y`.
  have hmul_eq : ∀ s t : ℝ, φX s * (φY s * φY t) = φX s * φY (s + t) := by
    intro s t
    have hcf_lhs : charFun (P.map (fun ω ↦ s * (X ω + Y ω) + t * Y ω)) 1 =
        φX s * φY s * φY t := by
      have h1 := charFun_map_const_mul_add_const_mul_at_one (hX.add hY) hY hadd s t
      have hsum : charFun (P.map (X + Y)) s = φX s * φY s :=
        congrArg (fun f ↦ f s) (hXY.charFun_map_add_eq_mul hX hY)
      change charFun (P.map (fun ω ↦ s * (X ω + Y ω) + t * Y ω)) 1 = φX s * φY s * φY t
      rw [show (fun ω ↦ s * (X ω + Y ω) + t * Y ω) = fun ω ↦ s * (X + Y) ω + t * Y ω from rfl,
        h1, hsum]
    have hfun_eq : (fun ω ↦ s * (X ω + Y ω) + t * Y ω) =
        fun ω ↦ s * X ω + (s + t) * Y ω := by
      ext ω
      ring
    have hcf_rhs : charFun (P.map (fun ω ↦ s * X ω + (s + t) * Y ω)) 1 = φX s * φY (s + t) :=
      charFun_map_const_mul_add_const_mul_at_one hX hY hXY s (s + t)
    calc
      φX s * (φY s * φY t) = φX s * φY s * φY t := (mul_assoc _ _ _).symm
      _ = charFun (P.map (fun ω ↦ s * (X ω + Y ω) + t * Y ω)) 1 := hcf_lhs.symm
      _ = charFun (P.map (fun ω ↦ s * X ω + (s + t) * Y ω)) 1 := by rw [hfun_eq]
      _ = φX s * φY (s + t) := hcf_rhs
  -- Step 2: Continuity of `φX` at `0` forces `φY` to satisfy Cauchy's equation locally near `0`.
  have hφX_cont : Continuous φX := continuous_charFun
  have hφX_zero : φX 0 = 1 := by simp [φX]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hφX_cont.continuousAt (1 / 2) (by norm_num)
  have hφY_loc : ∀ s ∈ Icc (-(δ / 2)) (δ / 2), ∀ t : ℝ, φY (s + t) = φY s * φY t := by
    intro s hs t
    have hnear := hδ (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hs).trans_lt (by linarith))
    have hne : φX s ≠ 0 := by
      intro h0
      rw [h0, hφX_zero, dist_zero_left, norm_one] at hnear
      norm_num at hnear
    exact mul_left_cancel₀ hne (hmul_eq s t).symm
  -- Step 3: Extend Cauchy's equation globally, classify bounded continuous solutions, and invert.
  have hφY_cauchy : Complex.IsExponentialCauchy φY :=
    Complex.isExponentialCauchy_of_local_Icc (by linarith) hφY_loc
  have hφY_cont : Continuous φY := continuous_charFun
  have hφY_zero : φY 0 = 1 := by simp [φY]
  have hφY_bdd : ∀ t : ℝ, ‖φY t‖ ≤ 1 := norm_charFun_le_one
  obtain ⟨b, hb⟩ :=
    hφY_cauchy.exists_eq_exp_real_mul_I_of_continuous hφY_cont hφY_zero hφY_bdd
  refine ⟨b, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  change φY t = charFun (Measure.dirac b) t
  rw [hb t, charFun_dirac]
  congr 1
  simp only [Real.inner_apply]
  push_cast
  ring

/-- **Dirac / a.e.-constancy characterization:** if `X` and `Y` are a.e. measurable real random
variables on a probability space `(Ω, P)` with `X ⟂ᵢ[P] Y` and `(X + Y) ⟂ᵢ[P] Y`, then `Y` is
almost surely constant. -/
theorem IndepFun.exists_ae_eq_const_of_add_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hadd : (X + Y) ⟂ᵢ[P] Y) :
    ∃ c : ℝ, Y =ᵐ[P] fun _ ↦ c := by
  obtain ⟨c, hc⟩ := hXY.exists_map_eq_dirac_of_add_left hX hY hadd
  exact ⟨c, HasLaw.ae_eq_of_dirac ⟨hY, hc⟩⟩

/-- Pointwise-sum form of `IndepFun.exists_ae_eq_const_of_add_left`. -/
theorem IndepFun.exists_ae_eq_const_of_fun_add_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) (hadd : (fun ω ↦ X ω + Y ω) ⟂ᵢ[P] Y) :
    ∃ c : ℝ, Y =ᵐ[P] fun _ ↦ c :=
  hXY.exists_ae_eq_const_of_add_left hX hY hadd

/-- Symmetric characterization: if `X ⟂ᵢ[P] Y` and `X ⟂ᵢ[P] (X + Y)` on a probability space
`(Ω, P)` with `X, Y` a.e. measurable, then `X` is almost surely constant. -/
theorem IndepFun.exists_ae_eq_const_of_add_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : X ⟂ᵢ[P] Y) (hadd : X ⟂ᵢ[P] (X + Y)) :
    ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c := by
  have hadd' : (Y + X) ⟂ᵢ[P] X := by simpa [add_comm] using hadd.symm
  exact hXY.symm.exists_ae_eq_const_of_add_left hY hX hadd'

/-- Pointwise-sum form of `IndepFun.exists_ae_eq_const_of_add_right`. -/
theorem IndepFun.exists_ae_eq_const_of_fun_add_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) (hadd : X ⟂ᵢ[P] (fun ω ↦ X ω + Y ω)) :
    ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c :=
  hXY.exists_ae_eq_const_of_add_right hX hY hadd

end DiracCharacterization

section Witnesses

private theorem not_exists_ae_eq_const_of_null_singleton_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {μ : Measure ℝ}
    (hZ : HasLaw Z μ P) (hnull : ∀ a : ℝ, μ {a} = 0) :
    ¬ (∃ a : ℝ, Z =ᵐ[P] fun _ ↦ a) := by
  rintro ⟨a, ha⟩
  have h_univ : P (Z ⁻¹' ({a} : Set ℝ)) = P Set.univ := by
    refine measure_congr ?_
    filter_upwards [ha] with ω hω
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hω
  rw [measure_univ] at h_univ
  have hlaw : μ {a} = 1 := by
    rw [← hZ.map_eq, Measure.map_apply₀ hZ.aemeasurable
      (MeasurableSet.singleton a).nullMeasurableSet, h_univ]
  rw [hnull a] at hlaw
  exact zero_ne_one hlaw

private theorem uniformMeasure_zero_one_singleton (a : ℝ) : uniformMeasure 0 1 {a} = 0 := by
  rw [uniformMeasure_apply, measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

private theorem not_exists_ae_eq_const_uniformMeasure :
    ¬ ∃ c : ℝ, (id : ℝ → ℝ) =ᵐ[uniformMeasure 0 1] fun _ ↦ c := by
  have : IsProbabilityMeasure (uniformMeasure 0 1) := isProbabilityMeasure_uniformMeasure_zero_one
  exact not_exists_ae_eq_const_of_null_singleton_law
    ⟨aemeasurable_id, Measure.map_id⟩ uniformMeasure_zero_one_singleton

/-- Positive non-degenerate witness: for `X ~ N(0, 1)` independent of a constant variable
`Y = c`, both `X ⟂ᵢ[P] Y` and `(X + Y) ⟂ᵢ[P] Y` hold and `Y` is a.e. constant, while `X` is not
a.e. constant. -/
theorem exists_indepFun_add_left_and_not_ae_eq_const_left (c : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧
        (X ⟂ᵢ[P] Y) ∧ ((X + Y) ⟂ᵢ[P] Y) ∧ (Y =ᵐ[P] fun _ ↦ c) ∧
        ¬ (∃ a : ℝ, X =ᵐ[P] fun _ ↦ a) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (Measure.dirac c)
  have hP : IsProbabilityMeasure P := inferInstance
  have hY_const : (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[P] fun _ ↦ c :=
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := Measure.dirac c)).hasLaw.ae_eq_of_dirac
  have hX_law : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) P :=
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := Measure.dirac c)).hasLaw
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨ℝ × ℝ, inferInstance, P, hP, Prod.fst, Prod.snd,
    measurable_fst.aemeasurable, measurable_snd.aemeasurable,
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id,
    (indepFun_const_right (Prod.fst + Prod.snd) c).congr Filter.EventuallyEq.rfl hY_const.symm,
    hY_const, not_exists_ae_eq_const_of_null_singleton_law hX_law measure_singleton⟩

/-- Sharpness witness for omitting `X ⟂ᵢ[P] Y`: with `X = -id` and `Y = id` on
`(ℝ, uniformMeasure 0 1)`, `(X + Y) ⟂ᵢ[P] Y` holds (as `X + Y = 0`), while `X ⟂ᵢ[P] Y` fails
and `Y` is not almost surely constant. -/
theorem exists_indepFun_add_left_not_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧
        ((X + Y) ⟂ᵢ[P] Y) ∧ ¬ (X ⟂ᵢ[P] Y) ∧ ¬ (∃ c : ℝ, Y =ᵐ[P] fun _ ↦ c) := by
  let P : Measure ℝ := uniformMeasure 0 1
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformMeasure_zero_one
  have hadd : ((-id + id : ℝ → ℝ)) ⟂ᵢ[P] id := by
    rw [show (-id + id : ℝ → ℝ) = fun _ ↦ 0 from funext fun x ↦ neg_add_cancel x]
    exact indepFun_const_left 0 id
  refine ⟨ℝ, inferInstance, P, hP, (-id), id,
    measurable_id.neg.aemeasurable, measurable_id.aemeasurable, hadd, ?_,
    not_exists_ae_eq_const_uniformMeasure⟩
  intro hXY
  exact not_exists_ae_eq_const_uniformMeasure
    (hXY.exists_ae_eq_const_of_add_left measurable_id.neg.aemeasurable measurable_id.aemeasurable
      hadd)

/-- Sharpness witness for omitting `(X + Y) ⟂ᵢ[P] Y`: for independent `X, Y ~ uniformMeasure 0 1`,
`X ⟂ᵢ[P] Y` holds, while `(X + Y) ⟂ᵢ[P] Y` fails and `Y` is not almost surely constant. -/
theorem exists_indepFun_not_indepFun_add_left :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧
        (X ⟂ᵢ[P] Y) ∧ ¬ ((X + Y) ⟂ᵢ[P] Y) ∧ ¬ (∃ c : ℝ, Y =ᵐ[P] fun _ ↦ c) := by
  let P : Measure (ℝ × ℝ) := (uniformMeasure 0 1).prod (uniformMeasure 0 1)
  have hP : IsProbabilityMeasure P := inferInstance
  have hY_law : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (uniformMeasure 0 1) P :=
    (measurePreserving_snd (μ := uniformMeasure 0 1) (ν := uniformMeasure 0 1)).hasLaw
  have hnot_const : ¬ (∃ c : ℝ, (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[P] fun _ ↦ c) :=
    not_exists_ae_eq_const_of_null_singleton_law hY_law uniformMeasure_zero_one_singleton
  have hindep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  refine ⟨ℝ × ℝ, inferInstance, P, hP, Prod.fst, Prod.snd,
    measurable_fst.aemeasurable, measurable_snd.aemeasurable, hindep, ?_, hnot_const⟩
  intro hadd
  exact hnot_const (hindep.exists_ae_eq_const_of_add_left
    measurable_fst.aemeasurable measurable_snd.aemeasurable hadd)

end Witnesses

end ProbabilityTheory
