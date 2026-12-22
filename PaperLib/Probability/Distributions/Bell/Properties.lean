/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.Bell.Basic
public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import PaperLib.Probability.LevyProcess.InfinitelyDivisible
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.Probability.Distributions.CountConvergence
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Bell Distribution: Compound Poisson Structure, Infinite Divisibility, and Identifiability

Develops the compound Poisson structure, infinite divisibility, mean-reparametrization inverse,
identifiability, monotone likelihood ratio, stochastic ordering, and Poisson comparison theory of
the one-parameter Bell distribution on `ℕ` (Castellares, Ferrari, and Lemonte, *Applied
Mathematical Modelling* **56**, 2018, 172–185; Johnson, Kemp, and Kotz, *Univariate Discrete
Distributions*, 3rd ed., Wiley, 2005, §4.10.1), built on `ProbabilityTheory.bellMeasure` and the
canonical zero-truncated Poisson measure `ProbabilityTheory.ztPoissonMeasure`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.bellMeanOrderIso`: order isomorphism `θ ↦ θ * exp θ` of `ℝ≥0`
  onto `ℝ≥0`.
- `PaperLib.ProbabilityTheory.bellMeanInv`: continuous inverse `ℝ≥0 → ℝ≥0` of the Bell mean map
  (nonnegative branch of Lambert's `W` function).

## Main results

- **Compound Poisson representation and infinite divisibility**:
  `PaperLib.ProbabilityTheory.bellMeasure_eq_compoundPoissonMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_sum_of_hasLaw_ztPoissonMeasure`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_bellMeasure`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_map_natCast_bellMeasure`.
- **Mean reparametrization and identifiability**:
  `PaperLib.ProbabilityTheory.strictMono_bellMean`,
  `PaperLib.ProbabilityTheory.integral_natCast_bellMeasure_lt_iff`,
  `PaperLib.ProbabilityTheory.existsUnique_integral_natCast_bellMeasure_eq`,
  `PaperLib.ProbabilityTheory.bellMeanOrderIso_apply`,
  `PaperLib.ProbabilityTheory.bellMeanInv_def`,
  `PaperLib.ProbabilityTheory.continuous_bellMeanInv`,
  `PaperLib.ProbabilityTheory.bellMeanInv_spec`,
  `PaperLib.ProbabilityTheory.integral_natCast_bellMeasure_bellMeanInv`,
  `PaperLib.ProbabilityTheory.bellMeanInv_zero`,
  `PaperLib.ProbabilityTheory.bellMeanInv_pos_iff`,
  `PaperLib.ProbabilityTheory.bellMeanInv_le`,
  `PaperLib.ProbabilityTheory.injective_bellMeasure`,
  `PaperLib.ProbabilityTheory.bellMeasure_eq_iff`,
  `PaperLib.ProbabilityTheory.bellMeasure_singleton_zero_eq_iff`.
- **Monotone likelihood ratio, stochastic dominance, and Poisson comparison**:
  `PaperLib.ProbabilityTheory.bellMeasure_mlr_le`,
  `PaperLib.ProbabilityTheory.bellMeasure_mlr_lt`,
  `PaperLib.ProbabilityTheory.bellMeasure_mlr_lt_zero`,
  `PaperLib.ProbabilityTheory.bellMeasure_Ici_le_of_le`,
  `PaperLib.ProbabilityTheory.bellMeasure_Ici_lt_of_lt`,
  `PaperLib.ProbabilityTheory.cdf_map_natCast_bellMeasure_anti`,
  `PaperLib.ProbabilityTheory.integral_bellMeasure_le_of_monotone`,
  `PaperLib.ProbabilityTheory.bellMeasure_eq_poissonMeasure_iff`,
  `PaperLib.ProbabilityTheory.tvDist_bellMeasure_poissonMeasure_le_two_mul_one_sub`,
  `PaperLib.ProbabilityTheory.tvDist_bellMeasure_poissonMeasure_le`,
  `PaperLib.ProbabilityTheory.tendsto_tvDist_bellMeasure_poissonMeasure_zero`,
  `PaperLib.ProbabilityTheory.tendsto_pgf_bellMeasure_convolutionPower`,
  `PaperLib.ProbabilityTheory.tendsto_bellMeasure_convolutionPower_real_singleton`,
  `PaperLib.ProbabilityTheory.tendsto_tvDist_bellMeasure_convolutionPower`.

## References

- F. Castellares, S. L. P. Ferrari, and A. J. Lemonte, *On the Bell distribution and its associated
  regression model for count data*, Applied Mathematical Modelling **56** (2018), 172–185,
  `doi:10.1016/j.apm.2017.12.014`.
- N. L. Johnson, A. W. Kemp, and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., John Wiley
  & Sons, 2005, §4.10.1, `doi:10.1002/0471715816`, `ISBN 978-0-471-27246-5`.
- J. Grandell, *Mixed Poisson Processes*, Chapman & Hall, 1997,
  `doi:10.1007/978-1-4899-3117-7`, `ISBN 978-0-412-78700-3`.
* Ying Wang, Shuang Chen, Lianyong Qian, *Bell-INGARCH Model*, arXiv:2311.11352 (2023) (source
  licensed under CC BY 4.0).

## Tags

Bell distribution, compound Poisson, infinite divisibility, Lambert W, monotone likelihood ratio,
stochastic dominance, total variation distance
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Compound Poisson representation and infinite divisibility -/

private lemma exp_sub_one_pos_of_pos {θ : ℝ≥0} (hθ : 0 < θ) :
    0 < Real.exp (θ : ℝ) - 1 := by
  have hlt : 1 < Real.exp (θ : ℝ) := Real.one_lt_exp_iff.mpr (NNReal.coe_pos.mpr hθ)
  linarith

private lemma convolutionPower_compoundPoissonMeasure {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α] (r : ℝ≥0) (η : Measure α) [SFinite η] (k : ℕ) :
    (TauCeti.Probability.compoundPoissonMeasure r η).convolutionPower k =
      TauCeti.Probability.compoundPoissonMeasure ((k : ℝ≥0) * r) η := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih,
      TauCeti.Probability.compoundPoissonMeasure_conv_compoundPoissonMeasure,
      Nat.cast_succ, add_mul, one_mul]

private lemma isInfinitelyDivisible_compoundPoissonMeasure {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α] (r : ℝ≥0) (η : Measure α) [IsProbabilityMeasure η] :
    IsInfinitelyDivisible (TauCeti.Probability.compoundPoissonMeasure r η) := by
  refine ⟨inferInstance, fun n hn ↦ ⟨TauCeti.Probability.compoundPoissonMeasure (r / n) η,
    inferInstance, ?_⟩⟩
  rw [convolutionPower_compoundPoissonMeasure, mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hn.ne')]

/-- **Compound Poisson representation of the Bell distribution**: for every `θ : ℝ≥0`,
`bellMeasure θ` is the compound Poisson law with Poisson intensity `(exp θ - 1).toNNReal` and
zero-truncated Poisson jump measure `ztPoissonMeasure θ`. -/
theorem bellMeasure_eq_compoundPoissonMeasure (θ : ℝ≥0) :
    bellMeasure θ =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.exp (θ : ℝ) - 1).toNNReal (ztPoissonMeasure θ) := by
  by_cases hθ : θ = 0
  · subst hθ
    simp
  · have hθ_pos : 0 < θ := pos_iff_ne_zero.mpr hθ
    have hθ_coe_ne : (θ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hθ
    have hexp_pos : 0 < Real.exp (θ : ℝ) - 1 := exp_sub_one_pos_of_pos hθ_pos
    refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun s hs ↦ ?_
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    rw [pgf_id_bellMeasure, pgf_compoundPoissonMeasure_of_abs_le_one _ _ hs_abs,
      Real.coe_toNNReal _ hexp_pos.le, pgf_ztPoissonMeasure, ztpPgfFun_of_ne_zero hθ_coe_ne]
    congr 1
    have hexp_ne : Real.exp (θ : ℝ) - 1 ≠ 0 := hexp_pos.ne'
    field_simp
    ring

/-- **Random-sum representation of the Bell distribution**: if `N` has law
`poissonMeasure (exp θ - 1).toNNReal`, `(Y i)` are mutually independent with common law
`ztPoissonMeasure θ`, and `N` is independent of the sequence `Y`, then `∑ i ∈ range (N ω), Y i ω`
has law `bellMeasure θ`. -/
theorem hasLaw_sum_of_hasLaw_ztPoissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {N : Ω → ℕ} {Y : ℕ → Ω → ℕ}
    (hN : HasLaw N (poissonMeasure (Real.exp (θ : ℝ) - 1).toNNReal) P)
    (hY : ∀ i, HasLaw (Y i) (ztPoissonMeasure θ) P)
    (hindep : iIndepFun Y P)
    (hNY : IndepFun N (fun ω i ↦ Y i ω) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range (N ω), Y i ω) (bellMeasure θ) P := by
  rw [bellMeasure_eq_compoundPoissonMeasure θ]
  exact hindep.hasLaw_sum_range_compoundPoissonMeasure hY hN hNY

/-- Every Bell distribution `bellMeasure θ` (`θ : ℝ≥0`) is infinitely divisible on `ℕ`. -/
theorem isInfinitelyDivisible_bellMeasure (θ : ℝ≥0) :
    IsInfinitelyDivisible (bellMeasure θ) := by
  rw [bellMeasure_eq_compoundPoissonMeasure]
  exact isInfinitelyDivisible_compoundPoissonMeasure _ _

/-- The real pushforward `(bellMeasure θ).map Nat.cast` is infinitely divisible on `ℝ` for every
`θ : ℝ≥0`. -/
theorem isInfinitelyDivisible_map_natCast_bellMeasure (θ : ℝ≥0) :
    IsInfinitelyDivisible ((bellMeasure θ).map (Nat.cast : ℕ → ℝ)) :=
  (isInfinitelyDivisible_bellMeasure θ).map (Nat.castAddMonoidHom ℝ) (by fun_prop)

/-! ### 2. Mean reparametrization and parameter identifiability -/

/-- The Bell mean function `θ ↦ θ * exp θ` is strictly increasing on `ℝ≥0`. -/
theorem strictMono_bellMean : StrictMono (fun θ : ℝ≥0 ↦ (θ : ℝ) * Real.exp (θ : ℝ)) := by
  intro θ₁ θ₂ hlt
  have hlt_coe : (θ₁ : ℝ) < (θ₂ : ℝ) := NNReal.coe_lt_coe.mpr hlt
  have hexp_le : Real.exp (θ₁ : ℝ) ≤ Real.exp (θ₂ : ℝ) := Real.exp_le_exp.mpr hlt_coe.le
  calc
    (θ₁ : ℝ) * Real.exp (θ₁ : ℝ) ≤ (θ₁ : ℝ) * Real.exp (θ₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_le θ₁.coe_nonneg
    _ < (θ₂ : ℝ) * Real.exp (θ₂ : ℝ) :=
      mul_lt_mul_of_pos_right hlt_coe (Real.exp_pos _)

/-- Mean order characterization: the expectation of `bellMeasure θ₁` is strictly less than that of
`bellMeasure θ₂` if and only if `θ₁ < θ₂`. -/
theorem integral_natCast_bellMeasure_lt_iff {θ₁ θ₂ : ℝ≥0} :
    (∫ z : ℕ, (z : ℝ) ∂bellMeasure θ₁) < (∫ z : ℕ, (z : ℝ) ∂bellMeasure θ₂) ↔ θ₁ < θ₂ := by
  rw [integral_natCast_bellMeasure, integral_natCast_bellMeasure]
  exact strictMono_bellMean.lt_iff_lt

/-- Mean reparametrization bijectivity: every nonnegative real `m ≥ 0` is the mean of a unique Bell
distribution `bellMeasure θ`. -/
theorem existsUnique_integral_natCast_bellMeasure_eq {m : ℝ} (hm : 0 ≤ m) :
    ∃! θ : ℝ≥0, ∫ z : ℕ, (z : ℝ) ∂bellMeasure θ = m := by
  let f : ℝ → ℝ := fun x ↦ x * Real.exp x
  have hf_cont : ContinuousOn f (Set.Icc 0 m) := by fun_prop
  have hm_le : m ≤ f m := by
    dsimp only [f]
    nlinarith [Real.one_le_exp hm]
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hm hf_cont ⟨by simp [f, hm], hm_le⟩
  have hx0 : 0 ≤ x := (Set.mem_Icc.mp hx_mem).1
  refine ⟨x.toNNReal, ?_, fun θ hθ ↦ strictMono_bellMean.injective ?_⟩
  · dsimp only
    rw [integral_natCast_bellMeasure, Real.coe_toNNReal x hx0]
    exact hfx
  · dsimp only at hθ ⊢
    rw [integral_natCast_bellMeasure] at hθ
    rw [Real.coe_toNNReal x hx0]
    exact hθ.trans hfx.symm

/-- Order isomorphism `θ ↦ θ * exp θ` of `ℝ≥0` onto `ℝ≥0` relating the canonical Bell parameter
`θ` and the Bell mean `E[Z] = θ * exp θ`. -/
@[expose]
def bellMeanOrderIso : ℝ≥0 ≃o ℝ≥0 :=
  StrictMono.orderIsoOfSurjective
    (fun θ : ℝ≥0 ↦ ((θ : ℝ) * Real.exp (θ : ℝ)).toNNReal)
    (fun θ₁ θ₂ hlt ↦ by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      exact strictMono_bellMean hlt)
    (fun m ↦ by
      obtain ⟨θ, hθ, -⟩ := existsUnique_integral_natCast_bellMeasure_eq m.coe_nonneg
      refine ⟨θ, NNReal.coe_inj.mp ?_⟩
      rw [Real.coe_toNNReal _ (by positivity)]
      simpa only [integral_natCast_bellMeasure] using hθ)

/-- Value of `bellMeanOrderIso θ` coerced to `ℝ` equals `θ * exp θ`. -/
@[simp, grind =]
theorem bellMeanOrderIso_apply (θ : ℝ≥0) :
    (bellMeanOrderIso θ : ℝ) = (θ : ℝ) * Real.exp (θ : ℝ) :=
  Real.coe_toNNReal _ (by positivity)

/-- Continuous inverse `m ↦ bellMeanOrderIso.symm m` on `ℝ≥0` assigning to each target mean
`m : ℝ≥0` the unique Bell parameter `θ : ℝ≥0` with `θ * exp θ = m` (the nonnegative branch of
Lambert's `W` function). -/
@[expose]
def bellMeanInv (m : ℝ≥0) : ℝ≥0 := bellMeanOrderIso.symm m

/-- Defining equation for `PaperLib.ProbabilityTheory.bellMeanInv`. -/
theorem bellMeanInv_def (m : ℝ≥0) : bellMeanInv m = bellMeanOrderIso.symm m := rfl

/-- `bellMeanInv : ℝ≥0 → ℝ≥0` is continuous. -/
@[fun_prop]
theorem continuous_bellMeanInv : Continuous bellMeanInv :=
  bellMeanOrderIso.toHomeomorph.continuous_symm

/-- Defining identity `(bellMeanInv m) * exp (bellMeanInv m) = m` for every `m : ℝ≥0`. -/
@[simp, grind =]
theorem bellMeanInv_spec (m : ℝ≥0) :
    (bellMeanInv m : ℝ) * Real.exp (bellMeanInv m : ℝ) = (m : ℝ) := by
  have heq : bellMeanOrderIso (bellMeanInv m) = m :=
    bellMeanOrderIso.apply_symm_apply m
  have hcoe : (bellMeanOrderIso (bellMeanInv m) : ℝ) = (m : ℝ) :=
    congrArg NNReal.toReal heq
  rwa [bellMeanOrderIso_apply] at hcoe

/-- The Bell distribution with parameter `bellMeanInv m` has expectation `(m : ℝ)`. -/
@[grind =]
theorem integral_natCast_bellMeasure_bellMeanInv (m : ℝ≥0) :
    ∫ z : ℕ, (z : ℝ) ∂bellMeasure (bellMeanInv m) = (m : ℝ) := by
  rw [integral_natCast_bellMeasure, bellMeanInv_spec]

/-- At mean zero, `bellMeanInv 0 = 0`. -/
@[simp]
theorem bellMeanInv_zero : bellMeanInv 0 = 0 := by
  apply bellMeanOrderIso.injective
  apply NNReal.coe_inj.mp
  have h0 : bellMeanOrderIso (bellMeanInv 0) = 0 := bellMeanOrderIso.apply_symm_apply 0
  rw [h0, bellMeanOrderIso_apply]
  simp

/-- `bellMeanInv m` is strictly positive if and only if `0 < m`. -/
@[simp]
theorem bellMeanInv_pos_iff {m : ℝ≥0} : 0 < bellMeanInv m ↔ 0 < m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hm
    have hm0 : m = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hm)
    subst hm0
    simp at h
  · rw [← bellMeanInv_zero, bellMeanInv_def, bellMeanInv_def]
    exact bellMeanOrderIso.symm.lt_iff_lt.mpr h

/-- Because `exp θ ≥ 1` on `ℝ≥0`, `bellMeanInv m ≤ m` for every `m : ℝ≥0`. -/
theorem bellMeanInv_le (m : ℝ≥0) : bellMeanInv m ≤ m := by
  rw [← NNReal.coe_le_coe]
  have h1 : (1 : ℝ) ≤ Real.exp (bellMeanInv m : ℝ) :=
    Real.one_le_exp (bellMeanInv m).coe_nonneg
  calc
    (bellMeanInv m : ℝ) = (bellMeanInv m : ℝ) * 1 := (mul_one _).symm
    _ ≤ (bellMeanInv m : ℝ) * Real.exp (bellMeanInv m : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (bellMeanInv m).coe_nonneg
    _ = (m : ℝ) := bellMeanInv_spec m

/-- Parameter identifiability: `θ ↦ bellMeasure θ` is injective on `ℝ≥0`. -/
theorem injective_bellMeasure : Function.Injective bellMeasure := fun θ₁ θ₂ h ↦ by
  apply strictMono_bellMean.injective
  simpa only [integral_natCast_bellMeasure] using
    congrArg (fun μ : Measure ℕ ↦ ∫ z : ℕ, (z : ℝ) ∂μ) h

/-- Two Bell distributions coincide if and only if their parameters coincide. -/
@[simp]
theorem bellMeasure_eq_iff (θ₁ θ₂ : ℝ≥0) :
    bellMeasure θ₁ = bellMeasure θ₂ ↔ θ₁ = θ₂ :=
  injective_bellMeasure.eq_iff

/-- Two Bell distributions assign the same mass to `{0}` iff their parameters coincide. -/
theorem bellMeasure_singleton_zero_eq_iff (θ₁ θ₂ : ℝ≥0) :
    bellMeasure θ₁ {0} = bellMeasure θ₂ {0} ↔ θ₁ = θ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hreal : (bellMeasure θ₁).real {0} = (bellMeasure θ₂).real {0} := by
    simp [measureReal_def, h]
  simp only [bellMeasure_real_singleton, pow_zero, one_mul, Nat.bell_zero, Nat.cast_one,
    mul_one, Nat.factorial_zero, div_one, Real.exp_eq_exp, sub_right_inj, NNReal.coe_inj] at hreal
  exact hreal

/-! ### 3. Monotone likelihood ratio, stochastic dominance, and Poisson limits -/

private lemma bellMeasure_mlr_prefactor_pos (θ₁ θ₂ : ℝ≥0) (z₁ d : ℕ) :
    0 < (z₁.bell : ℝ) * ((z₁ + d).bell : ℝ) / ((z₁ ! : ℝ) * ((z₁ + d) ! : ℝ)) *
      Real.exp (2 - Real.exp (θ₁ : ℝ) - Real.exp (θ₂ : ℝ)) := by
  have hb₁ : 0 < z₁.bell := nat_bell_pos z₁
  have hb₂ : 0 < (z₁ + d).bell := nat_bell_pos (z₁ + d)
  positivity

private lemma bellMeasure_mlr_prod_eq_pair (θ₁ θ₂ : ℝ≥0) (z₁ d : ℕ) :
    (bellMeasure θ₁).real {z₁ + d} * (bellMeasure θ₂).real {z₁} =
        ((z₁.bell : ℝ) * ((z₁ + d).bell : ℝ) / ((z₁ ! : ℝ) * ((z₁ + d) ! : ℝ)) *
          Real.exp (2 - Real.exp (θ₁ : ℝ) - Real.exp (θ₂ : ℝ))) *
          (((θ₁ : ℝ) * (θ₂ : ℝ)) ^ z₁ * (θ₁ : ℝ) ^ d) ∧
      (bellMeasure θ₁).real {z₁} * (bellMeasure θ₂).real {z₁ + d} =
        ((z₁.bell : ℝ) * ((z₁ + d).bell : ℝ) / ((z₁ ! : ℝ) * ((z₁ + d) ! : ℝ)) *
          Real.exp (2 - Real.exp (θ₁ : ℝ) - Real.exp (θ₂ : ℝ))) *
          (((θ₁ : ℝ) * (θ₂ : ℝ)) ^ z₁ * (θ₂ : ℝ) ^ d) := by
  have hfactor (a b : ℝ≥0) :
      (bellMeasure a).real {z₁ + d} * (bellMeasure b).real {z₁} =
        ((z₁.bell : ℝ) * ((z₁ + d).bell : ℝ) / ((z₁ ! : ℝ) * ((z₁ + d) ! : ℝ)) *
          Real.exp (2 - Real.exp (a : ℝ) - Real.exp (b : ℝ))) *
          (((a : ℝ) * (b : ℝ)) ^ z₁ * (a : ℝ) ^ d) := by
    rw [bellMeasure_real_singleton, bellMeasure_real_singleton, pow_add, mul_pow,
      show 2 - Real.exp (a : ℝ) - Real.exp (b : ℝ) =
        (1 - Real.exp (a : ℝ)) + (1 - Real.exp (b : ℝ)) by ring,
      Real.exp_add]
    ring
  refine ⟨hfactor θ₁ θ₂, ?_⟩
  rw [mul_comm ((bellMeasure θ₁).real {z₁}), hfactor θ₂ θ₁,
    show 2 - Real.exp (θ₂ : ℝ) - Real.exp (θ₁ : ℝ) =
      2 - Real.exp (θ₁ : ℝ) - Real.exp (θ₂ : ℝ) by ring,
    mul_comm (θ₂ : ℝ) (θ₁ : ℝ)]

/-- **Monotone likelihood ratio** (log-supermodularity) of `bellMeasure`: for `θ₁ ≤ θ₂` and
`z₁ ≤ z₂`, `p_{θ₁}(z₂) * p_{θ₂}(z₁) ≤ p_{θ₁}(z₁) * p_{θ₂}(z₂)`. -/
theorem bellMeasure_mlr_le {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ ≤ θ₂) {z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    (bellMeasure θ₁).real {z₂} * (bellMeasure θ₂).real {z₁} ≤
      (bellMeasure θ₁).real {z₁} * (bellMeasure θ₂).real {z₂} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨hL, hR⟩ := bellMeasure_mlr_prod_eq_pair θ₁ θ₂ z₁ d
  rw [hL, hR]
  have hpow : (θ₁ : ℝ) ^ d ≤ (θ₂ : ℝ) ^ d :=
    pow_le_pow_left₀ θ₁.coe_nonneg (NNReal.coe_le_coe.mpr hθ) d
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
    (bellMeasure_mlr_prefactor_pos θ₁ θ₂ z₁ d).le

private lemma bellMeasure_mlr_lt_aux {θ₁ θ₂ : ℝ≥0} {z₁ z₂ : ℕ} (hθ₀ : 0 < θ₁ ∨ z₁ = 0)
    (hθ : θ₁ < θ₂) (hz : z₁ < z₂) :
    (bellMeasure θ₁).real {z₂} * (bellMeasure θ₂).real {z₁} <
      (bellMeasure θ₁).real {z₁} * (bellMeasure θ₂).real {z₂} := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ z₂ = z₁ + d := ⟨z₂ - z₁, by omega, by omega⟩
  obtain ⟨hL, hR⟩ := bellMeasure_mlr_prod_eq_pair θ₁ θ₂ z₁ d
  rw [hL, hR]
  have hC := bellMeasure_mlr_prefactor_pos θ₁ θ₂ z₁ d
  have hprod_pos : 0 < ((θ₁ : ℝ) * (θ₂ : ℝ)) ^ z₁ := by
    rcases hθ₀ with hpos | rfl
    · have hθ₂_pos : 0 < θ₂ := hpos.trans hθ
      positivity
    · simp
  have hpow_lt : (θ₁ : ℝ) ^ d < (θ₂ : ℝ) ^ d :=
    pow_lt_pow_left₀ (NNReal.coe_lt_coe.mpr hθ) θ₁.coe_nonneg hd.ne'
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpow_lt hprod_pos) hC

/-- **Strict monotone likelihood ratio** of `bellMeasure`: for `0 < θ₁ < θ₂` and `z₁ < z₂`,
`p_{θ₁}(z₂) * p_{θ₂}(z₁) < p_{θ₁}(z₁) * p_{θ₂}(z₂)`. -/
theorem bellMeasure_mlr_lt {θ₁ θ₂ : ℝ≥0} (hθ₀ : 0 < θ₁) (hθ : θ₁ < θ₂) {z₁ z₂ : ℕ}
    (hz : z₁ < z₂) :
    (bellMeasure θ₁).real {z₂} * (bellMeasure θ₂).real {z₁} <
      (bellMeasure θ₁).real {z₁} * (bellMeasure θ₂).real {z₂} :=
  bellMeasure_mlr_lt_aux (Or.inl hθ₀) hθ hz

/-- **Boundary strict monotone likelihood ratio** at `z₁ = 0`: for `θ₁ < θ₂` (including
`θ₁ = 0`) and `0 < z₂`, `p_{θ₁}(z₂) * p_{θ₂}(0) < p_{θ₁}(0) * p_{θ₂}(z₂)`. -/
theorem bellMeasure_mlr_lt_zero {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ < θ₂) {z₂ : ℕ} (hz : 0 < z₂) :
    (bellMeasure θ₁).real {z₂} * (bellMeasure θ₂).real {0} <
      (bellMeasure θ₁).real {0} * (bellMeasure θ₂).real {z₂} :=
  bellMeasure_mlr_lt_aux (Or.inr rfl) hθ hz

private lemma hasSum_bellMeasure_Ici (θ : ℝ≥0) (k : ℕ) :
    HasSum (fun j : ℕ ↦ (bellMeasure θ).real {j + k}) ((bellMeasure θ).real (Set.Ici k)) ∧
      (bellMeasure θ).real (Set.Ici k) = 1 - ∑ i ∈ Finset.range k, (bellMeasure θ).real {i} := by
  have hprob : HasSum (fun z : ℕ ↦ (bellMeasure θ).real {z}) 1 := by
    simpa using hasSum_bellMeasure_mul_pow θ 1
  have hshift := (hasSum_nat_add_iff' k).mpr hprob
  have hcompl : (Finset.range k : Set ℕ)ᶜ = Set.Ici k := by ext j; simp
  have hadd := measureReal_add_measureReal_compl (μ := bellMeasure θ)
    (Finset.measurableSet (Finset.range k))
  rw [probReal_univ, hcompl, ← sum_measureReal_singleton] at hadd
  have heq : (bellMeasure θ).real (Set.Ici k) =
      1 - ∑ i ∈ Finset.range k, (bellMeasure θ).real {i} := by linarith
  exact ⟨heq ▸ hshift, heq⟩

private lemma bellMeasure_Ici_cross_le {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ ≤ θ₂) (k : ℕ) (i : ℕ)
    (hi : i < k) :
    (bellMeasure θ₁).real (Set.Ici k) * (bellMeasure θ₂).real {i} ≤
      (bellMeasure θ₁).real {i} * (bellMeasure θ₂).real (Set.Ici k) :=
  hasSum_le (fun j ↦ bellMeasure_mlr_le hθ (by omega))
    ((hasSum_bellMeasure_Ici θ₁ k).1.mul_right ((bellMeasure θ₂).real {i}))
    ((hasSum_bellMeasure_Ici θ₂ k).1.mul_left ((bellMeasure θ₁).real {i}))

/-- **First-order stochastic monotonicity** (upper tails): for `θ₁ ≤ θ₂` and every `k : ℕ`,
`bellMeasure θ₁ (Set.Ici k) ≤ bellMeasure θ₂ (Set.Ici k)`. -/
theorem bellMeasure_Ici_le_of_le {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ ≤ θ₂) (k : ℕ) :
    bellMeasure θ₁ (Set.Ici k) ≤ bellMeasure θ₂ (Set.Ici k) := by
  have hU₁_eq := (hasSum_bellMeasure_Ici θ₁ k).2
  have hU₂_eq := (hasSum_bellMeasure_Ici θ₂ k).2
  have hcross :
      (bellMeasure θ₁).real (Set.Ici k) * (1 - (bellMeasure θ₂).real (Set.Ici k)) ≤
        (1 - (bellMeasure θ₁).real (Set.Ici k)) * (bellMeasure θ₂).real (Set.Ici k) := by
    have hL₁ : ∑ i ∈ Finset.range k, (bellMeasure θ₁).real {i} =
        1 - (bellMeasure θ₁).real (Set.Ici k) := by linarith [hU₁_eq]
    have hL₂ : ∑ i ∈ Finset.range k, (bellMeasure θ₂).real {i} =
        1 - (bellMeasure θ₂).real (Set.Ici k) := by linarith [hU₂_eq]
    rw [← hL₁, ← hL₂, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ bellMeasure_Ici_cross_le hθ k i (Finset.mem_range.mp hi)
  have hreal_le : (bellMeasure θ₁).real (Set.Ici k) ≤ (bellMeasure θ₂).real (Set.Ici k) := by
    linarith
  rw [← ofReal_measureReal (measure_ne_top (bellMeasure θ₁) _),
    ← ofReal_measureReal (measure_ne_top (bellMeasure θ₂) _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Strict upper-tail monotonicity**: for `θ₁ < θ₂` and `0 < k`,
`bellMeasure θ₁ (Set.Ici k) < bellMeasure θ₂ (Set.Ici k)`. -/
theorem bellMeasure_Ici_lt_of_lt {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ < θ₂) {k : ℕ} (hk : 0 < k) :
    bellMeasure θ₁ (Set.Ici k) < bellMeasure θ₂ (Set.Ici k) := by
  have hU₁ := hasSum_bellMeasure_Ici θ₁ k
  have hU₂ := hasSum_bellMeasure_Ici θ₂ k
  have hcross :
      (bellMeasure θ₁).real (Set.Ici k) * (1 - (bellMeasure θ₂).real (Set.Ici k)) <
        (1 - (bellMeasure θ₁).real (Set.Ici k)) * (bellMeasure θ₂).real (Set.Ici k) := by
    have hL₁ : ∑ i ∈ Finset.range k, (bellMeasure θ₁).real {i} =
        1 - (bellMeasure θ₁).real (Set.Ici k) := by linarith [hU₁.2]
    have hL₂ : ∑ i ∈ Finset.range k, (bellMeasure θ₂).real {i} =
        1 - (bellMeasure θ₂).real (Set.Ici k) := by linarith [hU₂.2]
    rw [← hL₁, ← hL₂, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_lt_sum
      (fun i hi ↦ bellMeasure_Ici_cross_le hθ.le k i (Finset.mem_range.mp hi))
      ⟨0, Finset.mem_range.mpr hk, ?_⟩
    have hL := hU₁.1.mul_right ((bellMeasure θ₂).real {0})
    have hR := hU₂.1.mul_left ((bellMeasure θ₁).real {0})
    rw [← hL.tsum_eq, ← hR.tsum_eq]
    exact Summable.tsum_lt_tsum (i := 0)
      (fun j ↦ bellMeasure_mlr_le hθ.le (Nat.zero_le (j + k)))
      (by simpa only [zero_add] using bellMeasure_mlr_lt_aux (Or.inr rfl) hθ hk)
      hL.summable hR.summable
  have hreal_lt : (bellMeasure θ₁).real (Set.Ici k) < (bellMeasure θ₂).real (Set.Ici k) := by
    linarith
  rw [← ofReal_measureReal (measure_ne_top (bellMeasure θ₁) _),
    ← ofReal_measureReal (measure_ne_top (bellMeasure θ₂) _)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).mpr hreal_lt

/-- **Reversed CDF comparison** for the real pushforward of `bellMeasure`: for `θ₁ ≤ θ₂` and
`x : ℝ`, `cdf ((bellMeasure θ₂).map Nat.cast) x ≤ cdf ((bellMeasure θ₁).map Nat.cast) x`. -/
theorem cdf_map_natCast_bellMeasure_anti {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ ≤ θ₂) (x : ℝ) :
    cdf ((bellMeasure θ₂).map (Nat.cast : ℕ → ℝ)) x ≤
      cdf ((bellMeasure θ₁).map (Nat.cast : ℕ → ℝ)) x := by
  rw [cdf_eq_real, cdf_eq_real,
    map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  by_cases hx : x < 0
  · have hempty : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic x = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le (Nat.cast_nonneg z)
    simp [hempty]
  · push Not at hx
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic x = (Set.Ici (⌊x⌋₊ + 1))ᶜ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_Ici, not_le,
        Nat.lt_succ_iff]
      exact (Nat.le_floor_iff hx).symm
    rw [hpre]
    have h₁ := measureReal_add_measureReal_compl (μ := bellMeasure θ₁)
      (s := Set.Ici (⌊x⌋₊ + 1)) measurableSet_Ici
    have h₂ := measureReal_add_measureReal_compl (μ := bellMeasure θ₂)
      (s := Set.Ici (⌊x⌋₊ + 1)) measurableSet_Ici
    rw [probReal_univ] at h₁ h₂
    have hle : (bellMeasure θ₁).real (Set.Ici (⌊x⌋₊ + 1)) ≤
        (bellMeasure θ₂).real (Set.Ici (⌊x⌋₊ + 1)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (bellMeasure_Ici_le_of_le hθ (⌊x⌋₊ + 1))
    linarith

/-- **Monotone expectation comparison**: for `θ₁ ≤ θ₂` and any nondecreasing function `f : ℕ → ℝ`
integrable under both `bellMeasure θ₁` and `bellMeasure θ₂`,
`∫ z, f z ∂bellMeasure θ₁ ≤ ∫ z, f z ∂bellMeasure θ₂`. -/
theorem integral_bellMeasure_le_of_monotone {θ₁ θ₂ : ℝ≥0} (hθ : θ₁ ≤ θ₂) {f : ℕ → ℝ}
    (hf : Monotone f) (hint₁ : Integrable f (bellMeasure θ₁))
    (hint₂ : Integrable f (bellMeasure θ₂)) :
    ∫ z : ℕ, f z ∂bellMeasure θ₁ ≤ ∫ z : ℕ, f z ∂bellMeasure θ₂ := by
  let g : ℕ → ℝ := fun z ↦ f z - f 0
  have hg_nonneg (z : ℕ) : 0 ≤ g z := sub_nonneg.mpr (hf (Nat.zero_le z))
  have hg_step (k : ℕ) : 0 ≤ f (k + 1) - f k := sub_nonneg.mpr (hf (Nat.le_succ k))
  have hg_tsum (z : ℕ) :
      ENNReal.ofReal (g z) =
        ∑' k : ℕ, ENNReal.ofReal (f (k + 1) - f k) *
          (Set.Ici (k + 1)).indicator (1 : ℕ → ℝ≥0∞) z := by
    rw [tsum_eq_sum (s := Finset.range z) fun k hk ↦ by
      have hnot : z ∉ Set.Ici (k + 1) := by
        simp only [Finset.mem_range, not_lt] at hk
        simp only [Set.mem_Ici, not_le]
        omega
      simp [hnot]]
    have hind : ∀ k ∈ Finset.range z,
        ENNReal.ofReal (f (k + 1) - f k) * (Set.Ici (k + 1)).indicator (1 : ℕ → ℝ≥0∞) z =
          ENNReal.ofReal (f (k + 1) - f k) := fun k hk ↦ by
      have hmem : z ∈ Set.Ici (k + 1) := by
        simp only [Finset.mem_range] at hk
        simp only [Set.mem_Ici]
        omega
      simp [hmem]
    rw [Finset.sum_congr rfl hind, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg_step k,
      Finset.sum_range_sub]
  have hlayer (θ : ℝ≥0) :
      ∫⁻ z : ℕ, ENNReal.ofReal (g z) ∂bellMeasure θ =
        ∑' k : ℕ, ENNReal.ofReal (f (k + 1) - f k) * bellMeasure θ (Set.Ici (k + 1)) := by
    simp_rw [hg_tsum]
    rw [lintegral_tsum fun k ↦ .of_discrete]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_const_mul _ .of_discrete, lintegral_indicator_one measurableSet_Ici]
  have hg_int₁ : Integrable g (bellMeasure θ₁) := hint₁.sub (integrable_const (f 0))
  have hg_int₂ : Integrable g (bellMeasure θ₂) := hint₂.sub (integrable_const (f 0))
  have hlin_le : ∫⁻ z : ℕ, ENNReal.ofReal (g z) ∂bellMeasure θ₁ ≤
      ∫⁻ z : ℕ, ENNReal.ofReal (g z) ∂bellMeasure θ₂ := by
    rw [hlayer θ₁, hlayer θ₂]
    exact tsum_le_tsum fun k ↦
      mul_le_mul_of_nonneg_left (bellMeasure_Ici_le_of_le hθ (k + 1)) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int₁ (ae_of_all _ hg_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hg_int₂ (ae_of_all _ hg_nonneg),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg_nonneg)] at hlin_le
  have hsub₁ : ∫ z : ℕ, g z ∂bellMeasure θ₁ = (∫ z : ℕ, f z ∂bellMeasure θ₁) - f 0 := by
    simpa [g] using integral_sub hint₁ (integrable_const (f 0))
  have hsub₂ : ∫ z : ℕ, g z ∂bellMeasure θ₂ = (∫ z : ℕ, f z ∂bellMeasure θ₂) - f 0 := by
    simpa [g] using integral_sub hint₂ (integrable_const (f 0))
  linarith

/-- **Exact intersection with the Poisson family**: `bellMeasure θ = poissonMeasure r` if and only
if `θ = 0` and `r = 0`. -/
theorem bellMeasure_eq_poissonMeasure_iff (θ r : ℝ≥0) :
    bellMeasure θ = poissonMeasure r ↔ θ = 0 ∧ r = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmean : (θ : ℝ) * Real.exp (θ : ℝ) = (r : ℝ) := by
      have hm := congrArg (fun μ : Measure ℕ ↦ ∫ z : ℕ, (z : ℝ) ∂μ) h
      simpa only [integral_natCast_bellMeasure,
        TauCeti.Probability.integral_natCast_poissonMeasure] using hm
    have hvar : (θ : ℝ) * (1 + (θ : ℝ)) * Real.exp (θ : ℝ) = (r : ℝ) := by
      have hv := congrArg (fun μ : Measure ℕ ↦ variance (fun z : ℕ ↦ (z : ℝ)) μ) h
      simpa only [variance_natCast_bellMeasure,
        TauCeti.Probability.variance_natCast_poissonMeasure] using hv
    have hθ0 : θ = 0 := by
      by_contra hne
      have hlt := integral_lt_variance_bellMeasure (pos_iff_ne_zero.mpr hne)
      rw [integral_natCast_bellMeasure, variance_natCast_bellMeasure, hmean, hvar] at hlt
      exact lt_irrefl _ hlt
    subst hθ0
    simp only [NNReal.coe_zero, zero_mul, eq_comm, NNReal.coe_eq_zero] at hmean
    exact ⟨rfl, hmean⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Sharp explicit small-rate total-variation bound between `bellMeasure θ` and `poissonMeasure θ`:
`tvDist (bellMeasure θ) (poissonMeasure θ) ≤ 2 * (1 - (1 + θ) * exp (1 - exp θ))`. -/
theorem tvDist_bellMeasure_poissonMeasure_le_two_mul_one_sub (θ : ℝ≥0) :
    tvDist (bellMeasure θ) (poissonMeasure θ) ≤
      2 * (1 - (1 + (θ : ℝ)) * Real.exp (1 - Real.exp (θ : ℝ))) := by
  have hsum_diff :
      Summable (fun z : ℕ ↦ |(bellMeasure θ).real {z} - (poissonMeasure θ).real {z}|) :=
    summable_abs_measureReal_singleton_sub
  have hb_prob : HasSum (fun z : ℕ ↦ (bellMeasure θ).real {z}) 1 := by
    simpa only [one_pow, mul_one, one_mul, sub_self, Real.exp_zero] using
      hasSum_bellMeasure_mul_pow θ 1
  have hb_s := (hasSum_nat_add_iff' 2).mpr hb_prob
  have hp_prob : HasSum (fun k : ℕ ↦ (poissonMeasure θ).real {k}) 1 := by
    simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure θ
  have hp_s := (hasSum_nat_add_iff' 2).mpr hp_prob
  have hexp_le : Real.exp (1 - Real.exp (θ : ℝ)) ≤ Real.exp (-(θ : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith [Real.add_one_le_exp (θ : ℝ)]
  have hb0 : (bellMeasure θ).real {0} = Real.exp (1 - Real.exp (θ : ℝ)) := by simp
  have hb1 : (bellMeasure θ).real {1} = (θ : ℝ) * Real.exp (1 - Real.exp (θ : ℝ)) := by simp
  have hp0 : (poissonMeasure θ).real {0} = Real.exp (-(θ : ℝ)) := by
    simp [poissonMeasure_real_singleton]
  have hp1 : (poissonMeasure θ).real {1} = (θ : ℝ) * Real.exp (-(θ : ℝ)) := by
    simp [poissonMeasure_real_singleton, mul_comm]
  have hd0 : |(bellMeasure θ).real {0} - (poissonMeasure θ).real {0}| =
      Real.exp (-(θ : ℝ)) - Real.exp (1 - Real.exp (θ : ℝ)) := by
    rw [hb0, hp0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hexp_le)]
  have hd1 : |(bellMeasure θ).real {1} - (poissonMeasure θ).real {1}| =
      (θ : ℝ) * (Real.exp (-(θ : ℝ)) - Real.exp (1 - Real.exp (θ : ℝ))) := by
    rw [hb1, hp1, ← mul_sub, abs_mul, abs_of_nonneg θ.coe_nonneg, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hexp_le)]
  have htail_le :
      ∑' n : ℕ, |(bellMeasure θ).real {n + 2} - (poissonMeasure θ).real {n + 2}| ≤
        (1 - ((bellMeasure θ).real {0} + (bellMeasure θ).real {1})) +
          (1 - ((poissonMeasure θ).real {0} + (poissonMeasure θ).real {1})) := by
    have hpt (n : ℕ) :
        |(bellMeasure θ).real {n + 2} - (poissonMeasure θ).real {n + 2}| ≤
          (bellMeasure θ).real {n + 2} + (poissonMeasure θ).real {n + 2} := by
      simpa only [abs_of_nonneg measureReal_nonneg] using
        abs_sub ((bellMeasure θ).real {n + 2}) ((poissonMeasure θ).real {n + 2})
    calc
      ∑' n : ℕ, |(bellMeasure θ).real {n + 2} - (poissonMeasure θ).real {n + 2}|
        ≤ ∑' n : ℕ, ((bellMeasure θ).real {n + 2} + (poissonMeasure θ).real {n + 2}) :=
          (hsum_diff.comp_injective (add_left_injective 2)).tsum_le_tsum hpt
            (hb_s.summable.add hp_s.summable)
      _ = (1 - ((bellMeasure θ).real {0} + (bellMeasure θ).real {1})) +
            (1 - ((poissonMeasure θ).real {0} + (poissonMeasure θ).real {1})) := by
          rw [hb_s.summable.tsum_add hp_s.summable, hb_s.tsum_eq, hp_s.tsum_eq]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [tvDist_eq_tsum_abs_singleton, ← hsum_diff.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htail_le ⊢
  rw [hd0, hd1]
  rw [hb0, hb1, hp0, hp1] at htail_le
  linarith

/-- Quadratic small-parameter total-variation bound:
`tvDist (bellMeasure θ) (poissonMeasure θ) ≤ 2 * θ ^ 2` for every `θ : ℝ≥0`. -/
theorem tvDist_bellMeasure_poissonMeasure_le (θ : ℝ≥0) :
    tvDist (bellMeasure θ) (poissonMeasure θ) ≤ 2 * (θ : ℝ) ^ 2 := by
  refine (tvDist_bellMeasure_poissonMeasure_le_two_mul_one_sub θ).trans ?_
  let g : ℝ → ℝ := fun u ↦ u ^ 2 - (1 - (1 + u) * Real.exp (1 - Real.exp u))
  have hg_deriv (u : ℝ) :
      HasDerivAt g (2 * u - ((1 + u) * Real.exp u - 1) * Real.exp (1 - Real.exp u)) u := by
    have hexp1 : HasDerivAt (fun v : ℝ ↦ 1 - Real.exp v) (-Real.exp u) u := by
      simpa using (Real.hasDerivAt_exp u).const_sub 1
    have hprod : HasDerivAt (fun v : ℝ ↦ (1 + v) * Real.exp (1 - Real.exp v))
        (1 * Real.exp (1 - Real.exp u) +
          (1 + u) * (-Real.exp u * Real.exp (1 - Real.exp u))) u :=
      ((hasDerivAt_id u).const_add 1).mul (hexp1.exp.congr_deriv (by ring))
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    convert hsq.sub (hprod.const_sub 1) using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu_pos : 0 ≤ u := hu.le
    rw [(hg_deriv u).deriv]
    have h1 : Real.exp u - 1 ≤ u * Real.exp u := by
      have hneg := Real.one_sub_le_exp_neg u
      have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have h2 : ((1 + u) * Real.exp u - 1) * Real.exp (1 - Real.exp u) ≤
        2 * u * Real.exp (u + 1 - Real.exp u) := by
      have hsum : (1 + u) * Real.exp u - 1 ≤ 2 * u * Real.exp u := by linarith
      calc
        ((1 + u) * Real.exp u - 1) * Real.exp (1 - Real.exp u)
          ≤ (2 * u * Real.exp u) * Real.exp (1 - Real.exp u) :=
            mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
        _ = 2 * u * Real.exp (u + 1 - Real.exp u) := by
            rw [mul_assoc, ← Real.exp_add]
            ring_nf
    have h3 : 2 * u * Real.exp (u + 1 - Real.exp u) ≤ 2 * u := by
      have hexp_le_one : Real.exp (u + 1 - Real.exp u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [Real.add_one_le_exp u]
      nlinarith
    linarith
  have hg0 : g 0 ≤ g (θ : ℝ) :=
    hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr θ.coe_nonneg) θ.coe_nonneg
  have hg0_eq : g 0 = 0 := by simp [g]
  rw [hg0_eq] at hg0
  dsimp only [g] at hg0
  linarith

/-- As `θ → 0`, the total-variation distance between `bellMeasure θ` and `poissonMeasure θ` tends
to `0`. -/
theorem tendsto_tvDist_bellMeasure_poissonMeasure_zero :
    Tendsto (fun θ : ℝ≥0 ↦ tvDist (bellMeasure θ) (poissonMeasure θ)) (𝓝 0) (𝓝 0) :=
  squeeze_zero (fun _ ↦ tvDist_nonneg) tvDist_bellMeasure_poissonMeasure_le <| by
    simpa using (((NNReal.continuous_coe.pow 2).const_mul (2 : ℝ)).tendsto (0 : ℝ≥0))

private lemma integrable_pow_convolutionPower (μ : Measure ℕ) (s : ℝ)
    (hμ : Integrable (fun k : ℕ ↦ s ^ k) μ) (n : ℕ) :
    Integrable (fun k : ℕ ↦ s ^ k) (μ.convolutionPower n) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero]
    exact integrable_dirac (by simp)
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      integrable_map_measure .of_discrete .of_discrete]
    convert ih.mul_prod hμ using 1
    ext p
    simp [pow_add]

private lemma pgf_id_convolutionPower (μ : Measure ℕ) (s : ℝ)
    (hμ : Integrable (fun k : ℕ ↦ s ^ k) μ) (n : ℕ) :
    TauCeti.Probability.pgf id (μ.convolutionPower n) s =
      (TauCeti.Probability.pgf id μ s) ^ n := by
  induction n with
  | zero => simp [TauCeti.Probability.pgf_def]
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      Measure.pgf_conv _ _ s (integrable_pow_convolutionPower μ s hμ n) hμ, ih, pow_succ]

/-- **Convolution-power PGF Poisson limit**: for every `lam : ℝ≥0` and `s : ℝ`,
`pgf id ((bellMeasure (lam / n)).convolutionPower n) s → pgf id (poissonMeasure lam) s` as
`n → ∞`. -/
theorem tendsto_pgf_bellMeasure_convolutionPower (lam : ℝ≥0) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ TauCeti.Probability.pgf id ((bellMeasure (lam / n)).convolutionPower n) s)
      atTop (𝓝 (TauCeti.Probability.pgf id (poissonMeasure lam) s)) := by
  rw [TauCeti.Probability.pgf_poissonMeasure]
  have hpgf (n : ℕ) :
      TauCeti.Probability.pgf id ((bellMeasure (lam / n)).convolutionPower n) s =
        Real.exp ((n : ℝ) * (Real.exp (s * ((lam : ℝ) / (n : ℝ))) -
          Real.exp ((lam : ℝ) / (n : ℝ)))) := by
    rw [pgf_id_convolutionPower _ s (integrable_pow_bellMeasure _ s) n, pgf_id_bellMeasure,
      ← exp_natCast_mul]
    simp [NNReal.coe_div]
  simp_rw [hpgf]
  let f : ℝ → ℝ := fun u ↦ Real.exp (s * (lam : ℝ) * u) - Real.exp ((lam : ℝ) * u)
  have hf : HasDerivAt f ((lam : ℝ) * (s - 1)) 0 := by
    have h₁ : HasDerivAt (fun u : ℝ ↦ Real.exp (s * (lam : ℝ) * u)) (s * (lam : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (s * (lam : ℝ))).exp
    have h₂ : HasDerivAt (fun u : ℝ ↦ Real.exp ((lam : ℝ) * u)) (lam : ℝ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (lam : ℝ)).exp
    convert h₁.sub h₂ using 1
    ring
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
        (eventually_ge_atTop 1).mono fun n hn ↦ inv_ne_zero (by positivity)⟩
  have hslope := hf.tendsto_slope_zero.comp hinv
  have hexp_lim :
      Tendsto (fun n : ℕ ↦
        (n : ℝ) * (Real.exp (s * ((lam : ℝ) / (n : ℝ))) - Real.exp ((lam : ℝ) / (n : ℝ))))
        atTop (𝓝 ((lam : ℝ) * (s - 1))) := by
    refine hslope.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    dsimp only [Function.comp_def, f]
    simp only [mul_zero, Real.exp_zero, sub_self, sub_zero, inv_inv, smul_eq_mul, div_eq_mul_inv]
    ring_nf
  exact (Real.continuous_exp.tendsto _).comp hexp_lim

/-- **Convolution-power singleton Poisson limit**: for every `lam : ℝ≥0` and `z : ℕ`,
`((bellMeasure (lam / n)).convolutionPower n).real {z} → (poissonMeasure lam).real {z}` as
`n → ∞`. -/
theorem tendsto_bellMeasure_convolutionPower_real_singleton (lam : ℝ≥0) (z : ℕ) :
    Tendsto (fun n : ℕ ↦ ((bellMeasure (lam / n)).convolutionPower n).real {z})
      atTop (𝓝 ((poissonMeasure lam).real {z})) :=
  tendsto_real_singleton_of_tendsto_pgf_Ioo (C := 1)
    (Eventually.of_forall fun _ ↦ probReal_univ.le)
    ⟨1 / 2, by constructor <;> norm_num, fun t _ ↦ tendsto_pgf_bellMeasure_convolutionPower lam t⟩ z

/-- **Convolution-power total-variation Poisson limit**: for every `lam : ℝ≥0`,
`tvDist ((bellMeasure (lam / n)).convolutionPower n) (poissonMeasure lam) → 0` as `n → ∞`. -/
theorem tendsto_tvDist_bellMeasure_convolutionPower (lam : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ tvDist ((bellMeasure (lam / n)).convolutionPower n) (poissonMeasure lam))
      atTop (𝓝 0) :=
  tendsto_tvDist_zero_of_forall_tendsto_singleton
    (tendsto_bellMeasure_convolutionPower_real_singleton lam)

end PaperLib.ProbabilityTheory
