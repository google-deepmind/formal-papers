module

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Marginals
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection
import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Conditional Entropies, Mutual Informations, and Single-Letter Exponents

Discrete conditional Shannon entropy (`pmfCondEntropy`), mutual information (`pmfMutualInfo`),
conditional mutual information (`pmfCondMutualInfo`), and single-letter quantization and binning
exponents for distributed hypothesis testing:

- **Discrete entropy and mutual information calculus**: finite-sum log-ratio formulas,
  nonnegativity, Markov data processing (`pmfMutualInfo_UY_le_UX`), Markov-chain decomposition
  (`pmfCondMutualInfo_jointWithChannel`), and the noiseless specialization
  (`pmfCondMutualInfo_jointWithChannel_pure`).
- **Han's quantization exponent**: `hanConstraintSet` and `hanExponent`, upper bound by
  $D(P \Vert Q)$ (`hanExponent_le_klDiv`), compact-simplex attainment (`exists_hanExponent_eq`),
  and noiseless specialization (`hanExponent_pure`).
- **Shimokawa–Han–Amari quantize-and-binning exponent**: `binningConstraintSet` and
  `shaExponent`, comparison with Han's exponent (`shaExponent_le_hanExponent`) and $D(P \Vert Q)$
  (`shaExponent_le_klDiv`), rate monotonicity (`shaExponent_mono_rate`), unquantized binning
  specialization (`noQuantBinningConstraintSet`, `binningExponent`), and `shaExponent_pure`.

## Main declarations

- `PaperLib.InformationTheory.pmfCondEntropy`, `PaperLib.InformationTheory.pmfMutualInfo`,
  `PaperLib.InformationTheory.pmfCondMutualInfo`,
  `PaperLib.InformationTheory.pmfMutualInfo_UY_le_UX`,
  `PaperLib.InformationTheory.pmfCondMutualInfo_jointWithChannel`,
  `PaperLib.InformationTheory.pmfCondMutualInfo_jointWithChannel_pure`.
- `PaperLib.InformationTheory.hanConstraintSet`, `PaperLib.InformationTheory.hanExponent`,
  `PaperLib.InformationTheory.hanExponent_le_klDiv`,
  `PaperLib.InformationTheory.exists_hanExponent_eq`,
  `PaperLib.InformationTheory.hanExponent_pure`.
- `PaperLib.InformationTheory.binningConstraintSet`, `PaperLib.InformationTheory.shaExponent`,
  `PaperLib.InformationTheory.shaExponent_le_hanExponent`,
  `PaperLib.InformationTheory.shaExponent_le_klDiv`,
  `PaperLib.InformationTheory.shaExponent_mono_rate`,
  `PaperLib.InformationTheory.noQuantBinningConstraintSet`,
  `PaperLib.InformationTheory.binningExponent`,
  `PaperLib.InformationTheory.binningExponent_le_klDiv`,
  `PaperLib.InformationTheory.binningExponent_mono_rate`,
  `PaperLib.InformationTheory.shaExponent_pure`.

## References

* Shun Watanabe, *On Sub-optimality of Random Binning for Distributed Hypothesis Testing*,
  arXiv:2201.13005 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

private lemma pmf_ac_iff_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support :=
  ⟨fun hac a ha ↦ (q.mem_support_iff a).2 fun hqa ↦ (p.mem_support_iff a).1 ha <| by
    have h0 := hac (by rw [q.toMeasure_apply_singleton a (measurableSet_singleton a), hqa])
    rwa [p.toMeasure_apply_singleton a (measurableSet_singleton a)] at h0,
   fun hsub ↦ pmf_absolutelyContinuous_of_support_subset fun a ha ↦
    (q.mem_support_iff a).1 (hsub ((p.mem_support_iff a).2 ha))⟩

private lemma klDiv_pmf_of_not_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : ¬ p.support ⊆ q.support) :
    klDiv p.toMeasure q.toMeasure = ∞ :=
  klDiv_of_not_ac fun hac ↦ hsub ((pmf_ac_iff_support_subset p q).1 hac)

/-! ### Discrete conditional entropy, mutual information, and conditional mutual information -/

section DiscreteEntropyAndMutualInfo

variable {U X Y : Type*}

/-- Real-valued discrete conditional Shannon entropy $H_\pi(X \mid Y) = H_\pi(X, Y) - H_\pi(Y)$
(in nats) of a joint PMF `π : PMF (X × Y)` on finite alphabets `X` and `Y`. -/
@[expose] def pmfCondEntropy [Fintype X] [Fintype Y] (π : PMF (X × Y)) : ℝ :=
  pmfShannonEntropyReal π - pmfShannonEntropyReal (π.map Prod.snd)

/-- Definitional unfolding of `pmfCondEntropy`. -/
lemma pmfCondEntropy_def [Fintype X] [Fintype Y] (π : PMF (X × Y)) :
    pmfCondEntropy π = pmfShannonEntropyReal π - pmfShannonEntropyReal (π.map Prod.snd) := rfl

private lemma pmfCondEntropy_eq_condEntropyReal [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : PMF (X × Y)) :
    pmfCondEntropy π = condEntropyReal π.toMeasure := by
  have hsnd : π.toMeasure.snd = (π.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd]
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal π.toMeasure
  rw [hsnd, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure] at hchain
  rw [pmfCondEntropy_def]; linarith

/-- Explicit double-sum log-ratio formula for `pmfCondEntropy π`. -/
theorem pmfCondEntropy_eq_sum [Fintype X] [Fintype Y] (π : PMF (X × Y)) :
    pmfCondEntropy π =
      ∑ y : Y, ∑ x : X,
        (π (x, y)).toReal * Real.log ((π.map Prod.snd y).toReal / (π (x, y)).toReal) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfCondEntropy_eq_condEntropyReal, condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hsnd : π.toMeasure.snd.real {y} = (π.map Prod.snd y).toReal := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, Measure.real,
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)]
  have hsing : π.toMeasure.real {(x, y)} = (π (x, y)).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ (x, y) (measurableSet_singleton (x, y))]
  rw [hsnd, hsing]

/-- Conditional Shannon entropy of a finite joint PMF is nonnegative: `0 ≤ pmfCondEntropy π`. -/
theorem pmfCondEntropy_nonneg [Fintype X] [Fintype Y] (π : PMF (X × Y)) :
    0 ≤ pmfCondEntropy π := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfCondEntropy_eq_condEntropyReal]; exact condEntropyReal_nonneg π.toMeasure

/-- Real-valued discrete mutual information $I_\pi(X; Y) = H_\pi(X) + H_\pi(Y) - H_\pi(X, Y)$
(in nats) of a joint PMF `π : PMF (X × Y)` on finite alphabets `X` and `Y`. -/
@[expose] def pmfMutualInfo [Fintype X] [Fintype Y] (π : PMF (X × Y)) : ℝ :=
  pmfShannonEntropyReal (π.map Prod.fst) + pmfShannonEntropyReal (π.map Prod.snd) -
    pmfShannonEntropyReal π

/-- Definitional unfolding of `pmfMutualInfo`. -/
lemma pmfMutualInfo_def [Fintype X] [Fintype Y] (π : PMF (X × Y)) :
    pmfMutualInfo π = pmfShannonEntropyReal (π.map Prod.fst) +
      pmfShannonEntropyReal (π.map Prod.snd) - pmfShannonEntropyReal π := rfl

/-- Entropy-reduction identity for `pmfMutualInfo`: $I_\pi(X; Y) = H_\pi(X) - H_\pi(X \mid Y)$. -/
theorem pmfMutualInfo_eq_sub_pmfCondEntropy [Fintype X] [Fintype Y] (π : PMF (X × Y)) :
    pmfMutualInfo π = pmfShannonEntropyReal (π.map Prod.fst) - pmfCondEntropy π := by
  rw [pmfMutualInfo_def, pmfCondEntropy_def]; ring

private lemma pmfMutualInfo_eq_toReal_mutualInfo [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : PMF (X × Y)) :
    pmfMutualInfo π = (mutualInfo π.toMeasure).toReal := by
  have hfst : π.toMeasure.fst = (π.map Prod.fst).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst]
  have hsnd : π.toMeasure.snd = (π.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd]
  rw [toReal_mutualInfo_eq π.toMeasure, hfst, hsnd, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, pmfMutualInfo_def]

/-- Explicit double-sum log-ratio formula for `pmfMutualInfo π`. -/
theorem pmfMutualInfo_eq_sum [Fintype X] [Fintype Y] (π : PMF (X × Y)) :
    pmfMutualInfo π =
      ∑ x : X, ∑ y : Y,
        (π (x, y)).toReal *
          Real.log ((π (x, y)).toReal / ((π.map Prod.fst x).toReal *
            (π.map Prod.snd y).toReal)) := by
  have hterm : ∀ (x : X) (y : Y),
      (π (x, y)).toReal *
          Real.log ((π (x, y)).toReal / ((π.map Prod.fst x).toReal *
            (π.map Prod.snd y).toReal)) =
        (π (x, y)).toReal * (-Real.log (π.map Prod.fst x).toReal) +
          (π (x, y)).toReal * (-Real.log (π.map Prod.snd y).toReal) -
          Real.negMulLog (π (x, y)).toReal := fun x y ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := π (x, y))) with h0 | hpos
    · simp [← h0]
    · have hx_pos : 0 < (π.map Prod.fst x).toReal := by
        rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y' _ ↦ π.apply_ne_top (x, y')]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum
          (f := fun y' : Y ↦ (π (x, y')).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ y))
      have hy_pos : 0 < (π.map Prod.snd y).toReal := by
        rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x' _ ↦ π.apply_ne_top (x', y)]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum
          (f := fun x' : X ↦ (π (x', y)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ x))
      rw [Real.log_div hpos.ne' (mul_pos hx_pos hy_pos).ne',
        Real.log_mul hx_pos.ne' hy_pos.ne', Real.negMulLog]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfst : (∑ x : X, ∑ y : Y, (π (x, y)).toReal * (-Real.log (π.map Prod.fst x).toReal)) =
      pmfShannonEntropyReal (π.map Prod.fst) := by
    rw [pmfShannonEntropyReal_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun y _ ↦ π.apply_ne_top (x, y),
      ← PMF.map_fst_apply_fintype, Real.negMulLog]; ring
  have hsnd : (∑ x : X, ∑ y : Y, (π (x, y)).toReal * (-Real.log (π.map Prod.snd y).toReal)) =
      pmfShannonEntropyReal (π.map Prod.snd) := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun x _ ↦ π.apply_ne_top (x, y),
      ← PMF.map_snd_apply_fintype, Real.negMulLog]; ring
  have hjoint : (∑ x : X, ∑ y : Y, Real.negMulLog (π (x, y)).toReal) =
      pmfShannonEntropyReal π := by rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  rw [hfst, hsnd, hjoint, pmfMutualInfo_def]

/-- Mutual information of a finite joint PMF is nonnegative: `0 ≤ pmfMutualInfo π`. -/
theorem pmfMutualInfo_nonneg [Fintype X] [Fintype Y] (π : PMF (X × Y)) :
    0 ≤ pmfMutualInfo π := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfMutualInfo_eq_toReal_mutualInfo]; exact ENNReal.toReal_nonneg

/-- Real-valued discrete conditional mutual information
$I_\pi(U; X \mid Y) = H_\pi(U, Y) + H_\pi(X, Y) - H_\pi(U, X, Y) - H_\pi(Y)$ (in nats) of a
joint PMF `π : PMF (U × X × Y)` on finite alphabets `U`, `X`, and `Y`. -/
@[expose] def pmfCondMutualInfo [Fintype U] [Fintype X] [Fintype Y] (π : PMF (U × X × Y)) : ℝ :=
  pmfShannonEntropyReal (marginalUY π) + pmfShannonEntropyReal (marginalXY π) -
    pmfShannonEntropyReal π - pmfShannonEntropyReal (marginalY π)

/-- Definitional unfolding of `pmfCondMutualInfo`. -/
lemma pmfCondMutualInfo_def [Fintype U] [Fintype X] [Fintype Y] (π : PMF (U × X × Y)) :
    pmfCondMutualInfo π =
      pmfShannonEntropyReal (marginalUY π) + pmfShannonEntropyReal (marginalXY π) -
        pmfShannonEntropyReal π - pmfShannonEntropyReal (marginalY π) := rfl

private lemma pmfCondMutualInfo_eq_condMutualInfoRVReal [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (π : PMF (U × X × Y)) :
    pmfCondMutualInfo π =
      condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) π.toMeasure := by
  have h1 : (π.toMeasure.map fun z : U × X × Y ↦ (z.1, z.2.2)) = (marginalUY π).toMeasure := by
    rw [marginalUY_def, PMF.toMeasure_map _ π Measurable.of_discrete]
  have h2 : (π.toMeasure.map fun z : U × X × Y ↦ (z.2.1, z.2.2)) = (marginalXY π).toMeasure := by
    rw [marginalXY_def, PMF.toMeasure_map _ π Measurable.of_discrete]
  have h3 : (π.toMeasure.map fun z : U × X × Y ↦ ((z.1, z.2.1), z.2.2)) =
      (π.map fun z : U × X × Y ↦ ((z.1, z.2.1), z.2.2)).toMeasure := by
    rw [PMF.toMeasure_map _ π Measurable.of_discrete]
  have h4 : (π.toMeasure.map fun z : U × X × Y ↦ z.2.2) = (marginalY π).toMeasure := by
    rw [marginalY_def, PMF.toMeasure_map _ π Measurable.of_discrete]
  have h3_ent : pmfShannonEntropyReal (π.map fun z : U × X × Y ↦ ((z.1, z.2.1), z.2.2)) =
      pmfShannonEntropyReal π := by
    let e : U × X × Y ≃ (U × X) × Y :=
      { toFun := fun z ↦ ((z.1, z.2.1), z.2.2), invFun := fun z ↦ (z.1.1, z.1.2, z.2),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hmap : ∀ w : (U × X) × Y,
        (π.map fun z : U × X × Y ↦ ((z.1, z.2.1), z.2.2)) w = π (e.symm w) := fun w ↦ by
      rw [PMF.map_apply, tsum_eq_single (e.symm w)]
      · have heq : w = (((e.symm w).1, (e.symm w).2.1), (e.symm w).2.2) := rfl
        rw [ite_eq_left heq]
      · intro z hz
        have hne : w ≠ ((z.1, z.2.1), z.2.2) := fun h ↦ hz (e.eq_symm_apply.mpr h.symm)
        rw [ite_eq_right hne]
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    simp_rw [hmap]; exact e.symm.sum_comp fun z ↦ Real.negMulLog (π z).toReal
  rw [condMutualInfoRVReal_eq_joint Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    shannonEntropyRVReal_def]
  have ha : (fun ω : U × X × Y ↦ (ω.1, (Prod.snd ∘ Prod.snd) ω)) =
      fun z : U × X × Y ↦ (z.1, z.2.2) := rfl
  have hb : (fun ω : U × X × Y ↦ ((Prod.fst ∘ Prod.snd) ω, (Prod.snd ∘ Prod.snd) ω)) =
      fun z : U × X × Y ↦ (z.2.1, z.2.2) := rfl
  have hc : (fun ω : U × X × Y ↦ ((ω.1, (Prod.fst ∘ Prod.snd) ω), (Prod.snd ∘ Prod.snd) ω)) =
      fun z : U × X × Y ↦ ((z.1, z.2.1), z.2.2) := rfl
  have hd : (Prod.snd ∘ Prod.snd : U × X × Y → Y) = fun z : U × X × Y ↦ z.2.2 := rfl
  rw [ha, hb, hc, hd, h1, h2, h3, h4, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, h3_ent, pmfCondMutualInfo_def]

/-- Explicit triple-sum log-ratio formula for `pmfCondMutualInfo π`. -/
theorem pmfCondMutualInfo_eq_sum [Fintype U] [Fintype X] [Fintype Y] (π : PMF (U × X × Y)) :
    pmfCondMutualInfo π =
      ∑ u : U, ∑ x : X, ∑ y : Y,
        (π (u, x, y)).toReal *
          Real.log (((π (u, x, y)).toReal * (marginalY π y).toReal) /
            ((marginalUY π (u, y)).toReal * (marginalXY π (x, y)).toReal)) := by
  have hterm : ∀ (u : U) (x : X) (y : Y),
      (π (u, x, y)).toReal *
          Real.log (((π (u, x, y)).toReal * (marginalY π y).toReal) /
            ((marginalUY π (u, y)).toReal * (marginalXY π (x, y)).toReal)) =
        (π (u, x, y)).toReal * (-Real.log (marginalUY π (u, y)).toReal) +
          (π (u, x, y)).toReal * (-Real.log (marginalXY π (x, y)).toReal) -
          Real.negMulLog (π (u, x, y)).toReal -
          (π (u, x, y)).toReal * (-Real.log (marginalY π y).toReal) := fun u x y ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := π (u, x, y))) with h0 | hpos
    · simp [← h0]
    · have huy_pos : 0 < (marginalUY π (u, y)).toReal := by
        rw [marginalUY_apply, ENNReal.toReal_sum fun x' _ ↦ π.apply_ne_top (u, x', y)]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum
          (f := fun x' : X ↦ (π (u, x', y)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ x))
      have hxy_pos : 0 < (marginalXY π (x, y)).toReal := by
        rw [marginalXY_apply, ENNReal.toReal_sum fun u' _ ↦ π.apply_ne_top (u', x, y)]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum
          (f := fun u' : U ↦ (π (u', x, y)).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ u))
      have hy_pos : 0 < (marginalY π y).toReal := by
        have h2 : (marginalXY π (x, y)).toReal ≤ (marginalY π y).toReal := by
          rw [← map_snd_marginalXY, PMF.map_snd_apply_fintype,
            ENNReal.toReal_sum fun x' _ ↦ (marginalXY π).apply_ne_top (x', y)]
          exact Finset.single_le_sum (f := fun x' : X ↦ (marginalXY π (x', y)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
        exact lt_of_lt_of_le hxy_pos h2
      rw [Real.log_div (mul_pos hpos hy_pos).ne' (mul_pos huy_pos hxy_pos).ne',
        Real.log_mul hpos.ne' hy_pos.ne', Real.log_mul huy_pos.ne' hxy_pos.ne',
        Real.negMulLog]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have huy : (∑ u : U, ∑ x : X, ∑ y : Y,
      (π (u, x, y)).toReal * (-Real.log (marginalUY π (u, y)).toReal)) =
      pmfShannonEntropyReal (marginalUY π) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type (γ := ℝ)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun x _ ↦ π.apply_ne_top (u, x, y),
      ← marginalUY_apply, Real.negMulLog]; ring
  have hxy : (∑ u : U, ∑ x : X, ∑ y : Y,
      (π (u, x, y)).toReal * (-Real.log (marginalXY π (x, y)).toReal)) =
      pmfShannonEntropyReal (marginalXY π) := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def, Fintype.sum_prod_type (γ := ℝ)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun u _ ↦ π.apply_ne_top (u, x, y),
      ← marginalXY_apply, Real.negMulLog]; ring
  have hjoint : (∑ u : U, ∑ x : X, ∑ y : Y, Real.negMulLog (π (u, x, y)).toReal) =
      pmfShannonEntropyReal π := by
    rw [pmfShannonEntropyReal_def]; simp_rw [Fintype.sum_prod_type (γ := ℝ)]
  have hy : (∑ u : U, ∑ x : X, ∑ y : Y,
      (π (u, x, y)).toReal * (-Real.log (marginalY π y).toReal)) =
      pmfShannonEntropyReal (marginalY π) := by
    rw [Finset.sum_comm, pmfShannonEntropyReal_def]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := X))]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsum_y : (∑ u : U, ∑ x : X, (π (u, x, y)).toReal) = (marginalY π y).toReal := by
      rw [marginalY_apply, ENNReal.toReal_sum fun u _ ↦
        ENNReal.sum_ne_top.mpr fun x _ ↦ π.apply_ne_top (u, x, y)]
      exact Finset.sum_congr rfl fun u _ ↦
        (ENNReal.toReal_sum fun x _ ↦ π.apply_ne_top (u, x, y)).symm
    simp_rw [← Finset.sum_mul]; rw [hsum_y, Real.negMulLog]; ring
  rw [huy, hxy, hjoint, hy, pmfCondMutualInfo_def]

/-- Conditional mutual information of a finite joint PMF is nonnegative:
`0 ≤ pmfCondMutualInfo π`. -/
theorem pmfCondMutualInfo_nonneg [Fintype U] [Fintype X] [Fintype Y] (π : PMF (U × X × Y)) :
    0 ≤ pmfCondMutualInfo π := by
  let _ : MeasurableSpace U := ⊤; let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfCondMutualInfo_eq_condMutualInfoRVReal]
  exact condMutualInfoRVReal_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- For a Markov chain $U - X - Y$ induced by `jointWithChannel P W`, conditional mutual
information satisfies $I(U; X \mid Y) = I(U; X) - I(U; Y)$. -/
theorem pmfCondMutualInfo_jointWithChannel [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) :
    pmfCondMutualInfo (jointWithChannel P W) =
      pmfMutualInfo (marginalUX (jointWithChannel P W)) -
        pmfMutualInfo (marginalUY (jointWithChannel P W)) := by
  set π := jointWithChannel P W
  have hent_ux : pmfShannonEntropyReal (marginalUX π) =
      pmfShannonEntropyReal (P.map Prod.fst) +
        ∑ x : X, (P.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
    have hrow : ∀ x : X,
        (∑ u : U, Real.negMulLog (marginalUX π (u, x)).toReal) =
          Real.negMulLog (P.map Prod.fst x).toReal +
            (P.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) := fun x ↦ by
      have hterm : ∀ u : U, Real.negMulLog (marginalUX π (u, x)).toReal =
          (W x u).toReal * Real.negMulLog (P.map Prod.fst x).toReal +
            (P.map Prod.fst x).toReal * Real.negMulLog (W x u).toReal := fun u ↦ by
        rw [marginalUX_jointWithChannel_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W x).sum_toReal_eq_one,
        one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
    simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]
  have hent_joint : pmfShannonEntropyReal π =
      pmfShannonEntropyReal P +
        ∑ x : X, (P.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
    have hrow : ∀ p : X × Y,
        (∑ u : U, Real.negMulLog (π (u, p)).toReal) =
          Real.negMulLog (P p).toReal + (P p).toReal * pmfShannonEntropyReal (W p.1) :=
      fun ⟨x, y⟩ ↦ by
        have hterm : ∀ u : U, Real.negMulLog (π (u, (x, y))).toReal =
            (W x u).toReal * Real.negMulLog (P (x, y)).toReal +
              (P (x, y)).toReal * Real.negMulLog (W x u).toReal := fun u ↦ by
          rw [jointWithChannel_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W x).sum_toReal_eq_one,
          one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
    simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]
    congr 1; rw [Fintype.sum_prod_type (γ := ℝ)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only
    rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y),
      ← PMF.map_fst_apply_fintype]
  rw [pmfCondMutualInfo_def, pmfMutualInfo_def, pmfMutualInfo_def,
    map_fst_marginalUX, map_snd_marginalUX, map_fst_marginalUY, map_snd_marginalUY,
    marginalXY_jointWithChannel, marginalX_jointWithChannel, marginalY_jointWithChannel,
    hent_ux, hent_joint]
  ring

/-- **Markov data-processing inequality** for $U - X - Y$: $I(U; Y) \le I(U; X)$. -/
theorem pmfMutualInfo_UY_le_UX [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) :
    pmfMutualInfo (marginalUY (jointWithChannel P W)) ≤
      pmfMutualInfo (marginalUX (jointWithChannel P W)) := by
  have hnn := pmfCondMutualInfo_nonneg (jointWithChannel P W)
  rw [pmfCondMutualInfo_jointWithChannel] at hnn; linarith

/-- **Noiseless specialization** of conditional mutual information: when $W = \mathrm{PMF.pure}$
(so $U = X$ deterministically), $I(U; X \mid Y) = H(X \mid Y)$. -/
theorem pmfCondMutualInfo_jointWithChannel_pure [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    pmfCondMutualInfo (jointWithChannel P PMF.pure) = pmfCondEntropy P := by
  have huy : marginalUY (jointWithChannel P PMF.pure) = P := by
    ext ⟨u, y⟩
    rw [marginalUY_apply, Fintype.sum_eq_single u]
    · simp
    · intro x hx; rw [jointWithChannel_apply, PMF.pure_apply_of_ne x u hx.symm, mul_zero]
  have hu : marginalU (jointWithChannel P PMF.pure) = P.map Prod.fst := by
    rw [← map_fst_marginalUY, huy]
  have hux : pmfShannonEntropyReal (marginalUX (jointWithChannel P PMF.pure)) =
      pmfShannonEntropyReal (P.map Prod.fst) := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_eq_single u]
    · rw [marginalUX_jointWithChannel_apply, PMF.pure_apply_self, mul_one]
    · intro x hx
      rw [marginalUX_jointWithChannel_apply, PMF.pure_apply_of_ne x u hx.symm, mul_zero,
        ENNReal.toReal_zero, Real.negMulLog_zero]
  rw [pmfCondMutualInfo_jointWithChannel, pmfMutualInfo_def, pmfMutualInfo_def, huy,
    map_fst_marginalUX, map_snd_marginalUX, hu, marginalX_jointWithChannel, hux,
    pmfCondEntropy_def]
  ring

end DiscreteEntropyAndMutualInfo

/-! ### Quantization and quantize-and-binning single-letter exponents -/

section SingleLetterExponents

variable {U X Y : Type*}

/-- Han's single-letter constraint set $\mathcal{L}_{\mathrm{Han}}(P, W)$ of joint distributions
`P' : PMF (U × X × Y)` matching the `(U, X)`- and `(U, Y)`-marginals of
`jointWithChannel P W`. -/
@[expose] def hanConstraintSet (P : PMF (X × Y)) (W : X → PMF U) : Set (PMF (U × X × Y)) :=
  {P' : PMF (U × X × Y) | marginalUX P' = marginalUX (jointWithChannel P W) ∧
    marginalUY P' = marginalUY (jointWithChannel P W)}

/-- Definitional unfolding of `hanConstraintSet`. -/
lemma hanConstraintSet_def (P : PMF (X × Y)) (W : X → PMF U) :
    hanConstraintSet P W = {P' : PMF (U × X × Y) |
      marginalUX P' = marginalUX (jointWithChannel P W) ∧
        marginalUY P' = marginalUY (jointWithChannel P W)} := rfl

/-- Membership characterization for `hanConstraintSet P W`. -/
@[simp, grind =]
theorem mem_hanConstraintSet_iff {P : PMF (X × Y)} {W : X → PMF U} {P' : PMF (U × X × Y)} :
    P' ∈ hanConstraintSet P W ↔ marginalUX P' = marginalUX (jointWithChannel P W) ∧
      marginalUY P' = marginalUY (jointWithChannel P W) := Iff.rfl

/-- `jointWithChannel P W` belongs to `hanConstraintSet P W`. -/
theorem jointWithChannel_mem_hanConstraintSet (P : PMF (X × Y)) (W : X → PMF U) :
    jointWithChannel P W ∈ hanConstraintSet P W := ⟨rfl, rfl⟩

/-- `hanConstraintSet P W` is always nonempty. -/
theorem hanConstraintSet_nonempty (P : PMF (X × Y)) (W : X → PMF U) :
    (hanConstraintSet P W).Nonempty :=
  ⟨jointWithChannel P W, jointWithChannel_mem_hanConstraintSet P W⟩

/-- Han's single-letter quantization exponent $E_{\mathrm{Han}}(P, Q, W)$. -/
@[expose] def hanExponent [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) : ℝ≥0∞ :=
  ⨅ P' ∈ hanConstraintSet P W, klDiv P'.toMeasure (jointWithChannel Q W).toMeasure

/-- Definitional unfolding of `hanExponent`. -/
lemma hanExponent_def [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) :
    hanExponent P Q W =
      ⨅ P' ∈ hanConstraintSet P W, klDiv P'.toMeasure (jointWithChannel Q W).toMeasure := rfl

/-- Han's quantization exponent never exceeds the full-observation divergence $D(P \Vert Q)$. -/
theorem hanExponent_le_klDiv [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) :
    hanExponent P Q W ≤ klDiv P.toMeasure Q.toMeasure :=
  (iInf₂_le (jointWithChannel P W) (jointWithChannel_mem_hanConstraintSet P W)).trans_eq
    (klDiv_jointWithChannel P Q W)

/-- **Compact-simplex attainment of Han's exponent**: on finite alphabets, there exists
`P' ∈ hanConstraintSet P W` attaining `hanExponent P Q W`. -/
theorem exists_hanExponent_eq [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) :
    ∃ P' ∈ hanConstraintSet P W,
      klDiv P'.toMeasure (jointWithChannel Q W).toMeasure = hanExponent P Q W := by
  classical
  let _ : Fintype U := Fintype.ofFinite U; let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  by_cases htop : hanExponent P Q W = ∞
  · refine ⟨jointWithChannel P W, jointWithChannel_mem_hanConstraintSet P W, ?_⟩
    exact htop.symm ▸ top_unique (le_of_eq_of_le htop.symm
      (iInf₂_le (jointWithChannel P W) (jointWithChannel_mem_hanConstraintSet P W)))
  · have hex : ∃ P₀ ∈ hanConstraintSet P W,
        klDiv P₀.toMeasure (jointWithChannel Q W).toMeasure ≠ ∞ := by
      by_contra hall; push Not at hall; apply htop
      rw [hanExponent_def]; exact iInf₂_eq_top.mpr hall
    obtain ⟨P₀, hP₀_mem, hP₀_fin⟩ := hex
    set Q₀ := jointWithChannel Q W
    set P₀_ref := jointWithChannel P W
    have hP₀_sub : P₀.support ⊆ Q₀.support := by
      by_contra hnsub; exact hP₀_fin (klDiv_pmf_of_not_support hnsub)
    let K : Set (U × X × Y → ℝ) :=
      (⋂ z : U × X × Y, {w : U × X × Y → ℝ | 0 ≤ w z}) ∩
      {w : U × X × Y → ℝ | ∑ z : U × X × Y, w z = 1} ∩
      (⋂ z : U × X × Y, {w : U × X × Y → ℝ | Q₀ z = 0 → w z = 0}) ∩
      (⋂ u : U, ⋂ x : X, {w : U × X × Y → ℝ |
        ∑ y : Y, w (u, x, y) = (marginalUX P₀_ref (u, x)).toReal}) ∩
      (⋂ u : U, ⋂ y : Y, {w : U × X × Y → ℝ |
        ∑ x : X, w (u, x, y) = (marginalUY P₀_ref (u, y)).toReal})
    have hK_mem : ∀ w : U × X × Y → ℝ, w ∈ K ↔
        (∀ z, 0 ≤ w z) ∧ (∑ z : U × X × Y, w z = 1) ∧ (∀ z, Q₀ z = 0 → w z = 0) ∧
        (∀ u x, ∑ y : Y, w (u, x, y) = (marginalUX P₀_ref (u, x)).toReal) ∧
        (∀ u y, ∑ x : X, w (u, x, y) = (marginalUY P₀_ref (u, y)).toReal) := fun w ↦ by
      simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto
    have hK_closed : IsClosed K := by
      refine ((((isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)).inter
        (isClosed_eq (by fun_prop) continuous_const)).inter
        (isClosed_iInter fun z ↦ ?_)).inter
        (isClosed_iInter fun u ↦ isClosed_iInter fun x ↦
          isClosed_eq (by fun_prop) continuous_const)).inter
        (isClosed_iInter fun u ↦ isClosed_iInter fun y ↦
          isClosed_eq (by fun_prop) continuous_const)
      by_cases hqz : Q₀ z = 0
      · simp only [hqz, true_implies]; exact isClosed_eq (continuous_apply z) continuous_const
      · simp only [hqz, false_implies, Set.ofPred_true, isClosed_univ]
    have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed fun w hw ↦ by
      obtain ⟨hw0, hw1, _⟩ := (hK_mem w).1 hw
      refine ⟨hw0, fun z ↦ ?_⟩
      exact (Finset.single_le_sum (fun z' _ ↦ hw0 z') (Finset.mem_univ z)).trans_eq hw1
    have hmem_K : ∀ P' : PMF (U × X × Y), P' ∈ hanConstraintSet P W →
        P'.support ⊆ Q₀.support → (fun z ↦ (P' z).toReal) ∈ K :=
      fun P' ⟨hux, huy⟩ hsub' ↦ (hK_mem _).2 ⟨fun _ ↦ ENNReal.toReal_nonneg, P'.sum_toReal_eq_one,
        fun z hqz ↦ by
          have hpz : P' z = 0 := by
            by_contra hne; exact hsub' ((P'.mem_support_iff z).2 hne) hqz
          simp [hpz],
        fun u x ↦ by
          rw [← ENNReal.toReal_sum fun y _ ↦ P'.apply_ne_top (u, x, y), ← marginalUX_apply, hux],
        fun u y ↦ by
          rw [← ENNReal.toReal_sum fun x _ ↦ P'.apply_ne_top (u, x, y), ← marginalUY_apply, huy]⟩
    have hK_ne : K.Nonempty := ⟨fun z ↦ (P₀ z).toReal, hmem_K P₀ hP₀_mem hP₀_sub⟩
    let Φ : (U × X × Y → ℝ) → ℝ := fun w ↦
      ∑ z : U × X × Y, if Q₀ z = 0 then 0 else
        -Real.negMulLog (w z) - w z * Real.log (Q₀ z).toReal
    have hΦ_cont : Continuous Φ := by
      suffices ∀ s : Finset (U × X × Y), Continuous fun w : U × X × Y → ℝ ↦
          ∑ z ∈ s, if Q₀ z = 0 then 0 else -Real.negMulLog (w z) - w z * Real.log (Q₀ z).toReal
        from this Finset.univ
      intro s; induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert z s hz ih =>
        simp_rw [Finset.sum_insert hz]
        by_cases hqz : Q₀ z = 0
        · simpa [hqz] using ih
        · simp only [hqz, ↓reduceIte]
          exact Continuous.add (by fun_prop) ih
    have hΦ_kl : ∀ P' : PMF (U × X × Y), (fun z ↦ (P' z).toReal) ∈ K →
        klDiv P'.toMeasure Q₀.toMeasure = ENNReal.ofReal (Φ (fun z ↦ (P' z).toReal)) :=
      fun P' hwK ↦ by
        obtain ⟨_, _, hsupp, _⟩ := (hK_mem _).1 hwK
        have hsub' : P'.support ⊆ Q₀.support := fun z hz ↦ by
          rw [PMF.mem_support_iff] at hz ⊢; intro hqz
          exact hz ((ENNReal.toReal_eq_zero_iff _).mp (hsupp z hqz) |>.resolve_right
            (P'.apply_ne_top z))
        rw [klDiv_pmf_eq_ofReal_sum fun a ha ↦
          (Q₀.mem_support_iff a).1 (hsub' ((P'.mem_support_iff a).2 ha))]; congr 1; dsimp [Φ]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hqz : Q₀ z = 0
        · have hpz : P' z = 0 := by
            by_contra hne; exact hsub' ((P'.mem_support_iff z).2 hne) hqz
          simp [hqz, hpz]
        · rw [ite_eq_right hqz]
          have hq_pos : 0 < (Q₀ z).toReal := ENNReal.toReal_pos hqz (Q₀.apply_ne_top z)
          rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P' z)) with hp0 | hp_pos
          · rw [← hp0]; simp
          · rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.negMulLog]; ring
    obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
      hK_comp.exists_isMinOn hK_ne hΦ_cont.continuousOn
    obtain ⟨hw_nn, hw_sum, hw_supp, hw_ux, hw_uy⟩ := (hK_mem wStar).1 hwStar_mem
    let PStar : PMF (U × X × Y) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (wStar z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hw_nn z, hw_sum, ENNReal.ofReal_one])
    have hPStar_toReal : ∀ z, (PStar z).toReal = wStar z := fun z ↦ by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn z)]
    have hPStar_mem : PStar ∈ hanConstraintSet P W := by
      refine ⟨PMF.ext fun ⟨u, x⟩ ↦ ?_, PMF.ext fun ⟨u, y⟩ ↦ ?_⟩
      · apply (ENNReal.toReal_eq_toReal_iff' ((marginalUX PStar).apply_ne_top (u, x))
          ((marginalUX P₀_ref).apply_ne_top (u, x))).mp
        rw [marginalUX_apply, ENNReal.toReal_sum fun y _ ↦ PStar.apply_ne_top (u, x, y)]
        simp_rw [hPStar_toReal]; exact hw_ux u x
      · apply (ENNReal.toReal_eq_toReal_iff' ((marginalUY PStar).apply_ne_top (u, y))
          ((marginalUY P₀_ref).apply_ne_top (u, y))).mp
        rw [marginalUY_apply, ENNReal.toReal_sum fun x _ ↦ PStar.apply_ne_top (u, x, y)]
        simp_rw [hPStar_toReal]; exact hw_uy u y
    refine ⟨PStar, hPStar_mem, le_antisymm ?_ (iInf₂_le PStar hPStar_mem)⟩
    refine le_iInf₂ fun P' hP' ↦ ?_
    by_cases hsub' : P'.support ⊆ Q₀.support
    · have hwPStar : (fun z ↦ (PStar z).toReal) ∈ K := (hK_mem _).2
        ⟨fun _ ↦ ENNReal.toReal_nonneg, PStar.sum_toReal_eq_one,
          fun z hqz ↦ by rw [hPStar_toReal]; exact hw_supp z hqz,
          fun u x ↦ by simp_rw [hPStar_toReal]; exact hw_ux u x,
          fun u y ↦ by simp_rw [hPStar_toReal]; exact hw_uy u y⟩
      rw [hΦ_kl PStar hwPStar, hΦ_kl P' (hmem_K P' hP' hsub')]
      exact ENNReal.ofReal_le_ofReal
        (by simpa [hPStar_toReal] using hwStar_min (hmem_K P' hP' hsub'))
    · rw [klDiv_pmf_of_not_support hsub']; exact le_top

private lemma eq_jointWithChannel_pure_of_marginalUX [Finite X] [Finite Y]
    (P' : PMF (X × X × Y)) (P : PMF (X × Y))
    (hux : marginalUX P' = marginalUX (jointWithChannel P PMF.pure)) :
    P' = jointWithChannel (marginalXY P') PMF.pure := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  have hzero : ∀ u x y, u ≠ x → P' (u, x, y) = 0 := fun u x y hne ↦ by
    have hsum : ∑ y' : Y, P' (u, x, y') = 0 := by
      rw [← marginalUX_apply, hux, marginalUX_apply]
      exact Finset.sum_eq_zero fun y' _ ↦ by simp [hne]
    exact (Finset.sum_eq_zero_iff.mp hsum) y (Finset.mem_univ y)
  ext ⟨u, x, y⟩
  by_cases hne : u = x
  · subst hne; rw [jointWithChannel_apply, PMF.pure_apply_self, mul_one, marginalXY_apply,
      Fintype.sum_eq_single u]
    intro u' hu'; exact hzero u' u y hu'
  · simp [hzero u x y hne, hne]

/-- **Noiseless specialization of Han's exponent**: `hanExponent P Q PMF.pure = klDiv P Q`. -/
theorem hanExponent_pure [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) :
    hanExponent P Q PMF.pure = klDiv P.toMeasure Q.toMeasure := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  refine le_antisymm (hanExponent_le_klDiv P Q PMF.pure) (le_iInf₂ fun P' ⟨hux, huy⟩ ↦ ?_)
  have hP' := eq_jointWithChannel_pure_of_marginalUX P' P hux
  have hxy : marginalXY P' = P := by
    ext ⟨u, y⟩
    have hy_eq : marginalUY P' (u, y) = marginalUY (jointWithChannel P PMF.pure) (u, y) := by
      rw [huy]
    rw [hP', marginalUY_apply, marginalUY_apply, Fintype.sum_eq_single u,
      Fintype.sum_eq_single u] at hy_eq
    · simpa using hy_eq
    · intro x' hx'; rw [jointWithChannel_apply, PMF.pure_apply_of_ne x' u hx'.symm, mul_zero]
    · intro x' hx'; rw [jointWithChannel_apply, PMF.pure_apply_of_ne x' u hx'.symm, mul_zero]
  rw [hP', hxy, klDiv_jointWithChannel]

/-- Shimokawa–Han–Amari's binning constraint set $\mathcal{L}_{\mathrm{bin}}(P, W)$ matching the
`(U, X)`- and `Y`-marginals of `jointWithChannel P W` with $H_{P'}(U \mid Y) \ge H_P(U \mid Y)$. -/
@[expose] def binningConstraintSet [Fintype U] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) : Set (PMF (U × X × Y)) :=
  {P' : PMF (U × X × Y) | marginalUX P' = marginalUX (jointWithChannel P W) ∧
    marginalY P' = marginalY (jointWithChannel P W) ∧
    pmfCondEntropy (marginalUY (jointWithChannel P W)) ≤ pmfCondEntropy (marginalUY P')}

/-- Definitional unfolding of `binningConstraintSet`. -/
lemma binningConstraintSet_def [Fintype U] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) :
    binningConstraintSet P W = {P' : PMF (U × X × Y) |
      marginalUX P' = marginalUX (jointWithChannel P W) ∧
        marginalY P' = marginalY (jointWithChannel P W) ∧
        pmfCondEntropy (marginalUY (jointWithChannel P W)) ≤ pmfCondEntropy (marginalUY P')} := rfl

/-- Membership characterization for `binningConstraintSet P W`. -/
@[grind =]
theorem mem_binningConstraintSet_iff [Fintype U] [Fintype Y]
    {P : PMF (X × Y)} {W : X → PMF U} {P' : PMF (U × X × Y)} :
    P' ∈ binningConstraintSet P W ↔ marginalUX P' = marginalUX (jointWithChannel P W) ∧
      marginalY P' = marginalY (jointWithChannel P W) ∧
      pmfCondEntropy (marginalUY (jointWithChannel P W)) ≤ pmfCondEntropy (marginalUY P') :=
  Iff.rfl

/-- `jointWithChannel P W` belongs to `binningConstraintSet P W`. -/
theorem jointWithChannel_mem_binningConstraintSet [Fintype U] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) :
    jointWithChannel P W ∈ binningConstraintSet P W := ⟨rfl, rfl, le_rfl⟩

/-- `binningConstraintSet P W` is always nonempty. -/
theorem binningConstraintSet_nonempty [Fintype U] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) :
    (binningConstraintSet P W).Nonempty :=
  ⟨jointWithChannel P W, jointWithChannel_mem_binningConstraintSet P W⟩

/-- Han's constraint set is contained in Shimokawa–Han–Amari's binning constraint set. -/
theorem hanConstraintSet_subset_binningConstraintSet [Fintype U] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) :
    hanConstraintSet P W ⊆ binningConstraintSet P W := fun P' ⟨hux, huy⟩ ↦
  ⟨hux, by rw [← map_snd_marginalUY P', huy, map_snd_marginalUY], le_of_eq (congrArg _ huy.symm)⟩

/-- Shimokawa–Han–Amari's quantize-and-binning exponent $E_{\mathrm{SHA}}(P, Q, W, R)$. -/
@[expose] def shaExponent [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) (R : ℝ) : ℝ≥0∞ :=
  min (hanExponent P Q W) ((⨅ P' ∈ binningConstraintSet P W,
    klDiv P'.toMeasure (jointWithChannel Q W).toMeasure) +
      ENNReal.ofReal (max (R - pmfCondMutualInfo (jointWithChannel P W)) 0))

/-- Definitional unfolding of `shaExponent`. -/
lemma shaExponent_def [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) (R : ℝ) :
    shaExponent P Q W R = min (hanExponent P Q W) ((⨅ P' ∈ binningConstraintSet P W,
      klDiv P'.toMeasure (jointWithChannel Q W).toMeasure) +
        ENNReal.ofReal (max (R - pmfCondMutualInfo (jointWithChannel P W)) 0)) := rfl

/-- Shimokawa–Han–Amari's binning exponent never exceeds Han's quantization exponent. -/
theorem shaExponent_le_hanExponent [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) (R : ℝ) :
    shaExponent P Q W R ≤ hanExponent P Q W := min_le_left _ _

/-- Shimokawa–Han–Amari's binning exponent never exceeds $D(P \Vert Q)$. -/
theorem shaExponent_le_klDiv [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) (R : ℝ) :
    shaExponent P Q W R ≤ klDiv P.toMeasure Q.toMeasure :=
  (shaExponent_le_hanExponent P Q W R).trans (hanExponent_le_klDiv P Q W)

/-- Monotonicity of `shaExponent P Q W R` in the communication rate `R`. -/
theorem shaExponent_mono_rate [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    shaExponent P Q W R₁ ≤ shaExponent P Q W R₂ :=
  min_le_min_left _ (add_le_add_right
    (ENNReal.ofReal_le_ofReal (max_le_max_right 0 (sub_le_sub_right hR _))) _)

/-- Unquantized binning constraint set matching both marginals of `P` with
$H_{P'}(X \mid Y) \ge H_P(X \mid Y)$. -/
@[expose] def noQuantBinningConstraintSet [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) : Set (PMF (X × Y)) :=
  {P' : PMF (X × Y) | P'.map Prod.fst = P.map Prod.fst ∧ P'.map Prod.snd = P.map Prod.snd ∧
    pmfCondEntropy P ≤ pmfCondEntropy P'}

/-- Definitional unfolding of `noQuantBinningConstraintSet`. -/
lemma noQuantBinningConstraintSet_def [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    noQuantBinningConstraintSet P =
      {P' : PMF (X × Y) | P'.map Prod.fst = P.map Prod.fst ∧ P'.map Prod.snd = P.map Prod.snd ∧
        pmfCondEntropy P ≤ pmfCondEntropy P'} := rfl

/-- Membership characterization for `noQuantBinningConstraintSet P`. -/
@[grind =]
theorem mem_noQuantBinningConstraintSet_iff [Fintype X] [Fintype Y] {P P' : PMF (X × Y)} :
    P' ∈ noQuantBinningConstraintSet P ↔ P'.map Prod.fst = P.map Prod.fst ∧
      P'.map Prod.snd = P.map Prod.snd ∧ pmfCondEntropy P ≤ pmfCondEntropy P' := Iff.rfl

/-- `P` itself belongs to `noQuantBinningConstraintSet P`. -/
theorem self_mem_noQuantBinningConstraintSet [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    P ∈ noQuantBinningConstraintSet P := ⟨rfl, rfl, le_rfl⟩

/-- `noQuantBinningConstraintSet P` is always nonempty. -/
theorem noQuantBinningConstraintSet_nonempty [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    (noQuantBinningConstraintSet P).Nonempty := ⟨P, self_mem_noQuantBinningConstraintSet P⟩

/-- Unquantized (Slepian–Wolf) binning error exponent $E_{\mathrm{bin}}(P, Q, R)$. -/
@[expose] def binningExponent [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (R : ℝ) : ℝ≥0∞ :=
  min (klDiv P.toMeasure Q.toMeasure) ((⨅ P' ∈ noQuantBinningConstraintSet P,
    klDiv P'.toMeasure Q.toMeasure) + ENNReal.ofReal (max (R - pmfCondEntropy P) 0))

/-- Definitional unfolding of `binningExponent`. -/
lemma binningExponent_def [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (R : ℝ) :
    binningExponent P Q R = min (klDiv P.toMeasure Q.toMeasure)
      ((⨅ P' ∈ noQuantBinningConstraintSet P, klDiv P'.toMeasure Q.toMeasure) +
        ENNReal.ofReal (max (R - pmfCondEntropy P) 0)) := rfl

/-- Unquantized binning exponent never exceeds $D(P \Vert Q)$. -/
theorem binningExponent_le_klDiv [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) (R : ℝ) :
    binningExponent P Q R ≤ klDiv P.toMeasure Q.toMeasure := min_le_left _ _

/-- Monotonicity of `binningExponent P Q R` in the communication rate `R`. -/
theorem binningExponent_mono_rate [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : PMF (X × Y)) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    binningExponent P Q R₁ ≤ binningExponent P Q R₂ :=
  min_le_min_left _ (add_le_add_right
    (ENNReal.ofReal_le_ofReal (max_le_max_right 0 (sub_le_sub_right hR _))) _)

/-- **Noiseless specialization**: `shaExponent P Q PMF.pure R = binningExponent P Q R`. -/
theorem shaExponent_pure [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (R : ℝ) :
    shaExponent P Q PMF.pure R = binningExponent P Q R := by
  have huy_pure : ∀ R0 : PMF (X × Y), marginalUY (jointWithChannel R0 PMF.pure) = R0 := fun R0 ↦ by
    ext ⟨u, y⟩; rw [marginalUY_apply, Fintype.sum_eq_single u]
    · simp
    · intro x hx; rw [jointWithChannel_apply, PMF.pure_apply_of_ne x u hx.symm, mul_zero]
  rw [shaExponent_def, binningExponent_def, hanExponent_pure,
    pmfCondMutualInfo_jointWithChannel_pure]
  congr 1; congr 1; refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun P'' ⟨hfst, hsnd, hcond⟩ ↦ ?_
    have hmem : jointWithChannel P'' PMF.pure ∈ binningConstraintSet P PMF.pure := by
      refine ⟨PMF.ext fun ⟨u, x⟩ ↦ ?_, ?_, ?_⟩
      · rw [marginalUX_jointWithChannel_apply, marginalUX_jointWithChannel_apply, hfst]
      · rw [marginalY_jointWithChannel, marginalY_jointWithChannel, hsnd]
      · rw [huy_pure P, huy_pure P'']; exact hcond
    exact (iInf₂_le (jointWithChannel P'' PMF.pure) hmem).trans_eq (klDiv_jointWithChannel P'' Q _)
  · refine le_iInf₂ fun P' ⟨hux, hy, hcond⟩ ↦ ?_
    have hP' := eq_jointWithChannel_pure_of_marginalUX P' P hux
    have hmem'' : marginalXY P' ∈ noQuantBinningConstraintSet P := by
      refine ⟨?_, ?_, ?_⟩
      · rw [map_fst_marginalXY, ← map_snd_marginalUX, hux, map_snd_marginalUX,
          marginalX_jointWithChannel]
      · rw [map_snd_marginalXY, hy, marginalY_jointWithChannel]
      · rw [huy_pure P] at hcond
        have huy' : marginalUY P' = marginalXY P' := by rw [← huy_pure (marginalXY P'), ← hP']
        rwa [huy'] at hcond
    refine (iInf₂_le (marginalXY P') hmem'').trans_eq ?_
    conv_rhs => rw [hP', klDiv_jointWithChannel]

private lemma pmfShannonEntropyReal_marginalUY_eq_of_mul_eq_zero [Fintype U] [Fintype X]
    [Fintype Y] (π : PMF (U × X × Y))
    (hDisj : ∀ u : U, ∀ y : Y, ∀ {x x' : X}, x ≠ x' → π (u, x, y) * π (u, x', y) = 0) :
    pmfShannonEntropyReal (marginalUY π) = pmfShannonEntropyReal π := by
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    Fintype.sum_prod_type (γ := ℝ), Fintype.sum_prod_type (γ := ℝ)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [marginalUY_apply, ENNReal.toReal_sum fun x _ ↦ π.apply_ne_top (u, x, y)]
  by_cases hall : ∀ x : X, π (u, x, y) = 0
  · simp [hall]
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    have hzero : ∀ x : X, x ≠ x₀ → π (u, x, y) = 0 := fun x hx ↦
      (mul_eq_zero.mp (hDisj u y hx.symm)).resolve_left hx₀
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [hzero x hx])
          (fun h ↦ absurd (Finset.mem_univ x₀) h),
      Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [hzero x hx])
          (fun h ↦ absurd (Finset.mem_univ x₀) h)]

private lemma pmfShannonEntropyReal_marginalUX_jointWithChannel [Fintype U] [Fintype X]
    [Finite Y] (P : PMF (X × Y)) (W : X → PMF U) :
    pmfShannonEntropyReal (marginalUX (jointWithChannel P W)) =
      pmfShannonEntropyReal (P.map Prod.fst) +
        ∑ x : X, (P.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
  have hrow : ∀ x : X,
      (∑ u : U, Real.negMulLog (marginalUX (jointWithChannel P W) (u, x)).toReal) =
        Real.negMulLog (P.map Prod.fst x).toReal +
          (P.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) := fun x ↦ by
    have hterm : ∀ u : U, Real.negMulLog (marginalUX (jointWithChannel P W) (u, x)).toReal =
        (W x u).toReal * Real.negMulLog (P.map Prod.fst x).toReal +
          (P.map Prod.fst x).toReal * Real.negMulLog (W x u).toReal := fun u ↦ by
      rw [marginalUX_jointWithChannel_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W x).sum_toReal_eq_one,
      one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]

private lemma pmfShannonEntropyReal_jointWithChannel [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U) :
    pmfShannonEntropyReal (jointWithChannel P W) =
      pmfShannonEntropyReal P +
        ∑ x : X, (P.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type (γ := ℝ), Finset.sum_comm]
  have hrow : ∀ p : X × Y,
      (∑ u : U, Real.negMulLog (jointWithChannel P W (u, p)).toReal) =
        Real.negMulLog (P p).toReal + (P p).toReal * pmfShannonEntropyReal (W p.1) :=
    fun ⟨x, y⟩ ↦ by
      have hterm : ∀ u : U, Real.negMulLog (jointWithChannel P W (u, (x, y))).toReal =
          (W x u).toReal * Real.negMulLog (P (x, y)).toReal +
            (P (x, y)).toReal * Real.negMulLog (W x u).toReal := fun u ↦ by
        rw [jointWithChannel_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W x).sum_toReal_eq_one,
        one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]
  congr 1; rw [Fintype.sum_prod_type (γ := ℝ)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y),
    ← PMF.map_fst_apply_fintype]

private lemma pmfShannonEntropyReal_le_marginalXY_add_marginalUX_sub [Fintype U] [Fintype X]
    [Fintype Y] (π : PMF (U × X × Y)) :
    pmfShannonEntropyReal π ≤
      pmfShannonEntropyReal (marginalXY π) + pmfShannonEntropyReal (marginalUX π) -
        pmfShannonEntropyReal (marginalX π) := by
  let π' : PMF (U × Y × X) := π.map fun z ↦ (z.1, z.2.2, z.2.1)
  let e : U × X × Y ≃ U × Y × X :=
    { toFun := fun z ↦ (z.1, z.2.2, z.2.1), invFun := fun z ↦ (z.1, z.2.2, z.2.1),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hπ'_apply : ∀ z : U × Y × X, π' z = π (e.symm z) := fun z ↦ by
    rw [PMF.map_apply, tsum_eq_single (e.symm z)]
    · exact ite_eq_left rfl
    · intro w hw; exact ite_eq_right fun h ↦ hw (e.eq_symm_apply.mpr h.symm)
  have hjoint : pmfShannonEntropyReal π' = pmfShannonEntropyReal π := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    simp_rw [hπ'_apply]; exact e.symm.sum_comp fun z ↦ Real.negMulLog (π z).toReal
  have huy' : pmfShannonEntropyReal (marginalUY π') = pmfShannonEntropyReal (marginalUX π) := by
    have hmap : ∀ z : U × X, marginalUY π' z = marginalUX π z := fun ⟨u, x⟩ ↦ by
      rw [marginalUY_apply, marginalUX_apply]
      exact Finset.sum_congr rfl fun y _ ↦ hπ'_apply (u, y, x)
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    simp_rw [hmap]
  have hxy' : pmfShannonEntropyReal (marginalXY π') = pmfShannonEntropyReal (marginalXY π) := by
    let e' : Y × X ≃ X × Y := Equiv.prodComm Y X
    have hmap : ∀ z : Y × X, marginalXY π' z = marginalXY π (e' z) := fun ⟨y, x⟩ ↦ by
      rw [marginalXY_apply, marginalXY_apply]
      exact Finset.sum_congr rfl fun u _ ↦ hπ'_apply (u, y, x)
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    simp_rw [hmap]; exact e'.sum_comp fun z ↦ Real.negMulLog (marginalXY π z).toReal
  have hy' : pmfShannonEntropyReal (marginalY π') = pmfShannonEntropyReal (marginalX π) := by
    have hmap : ∀ x : X, marginalY π' x = marginalX π x := fun x ↦ by
      rw [marginalY_apply, marginalX_apply]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ hπ'_apply (u, y, x)
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]; simp_rw [hmap]
  have hcmi := pmfCondMutualInfo_nonneg π'
  rw [pmfCondMutualInfo_def, hjoint, huy', hxy', hy'] at hcmi
  linarith

/-- **Disjoint-support channel specialization of conditional mutual information**: when
$W(\cdot \mid x)$ has pairwise disjoint supports for distinct $x \ne x'$ (so $U$ determines $X$
almost surely), $I(U; X \mid Y) = H_P(X \mid Y)$. -/
theorem pmfCondMutualInfo_jointWithChannel_of_mul_eq_zero [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (W : X → PMF U)
    (hDisj : ∀ u : U, ∀ {x x' : X}, x ≠ x' → W x u * W x' u = 0) :
    pmfCondMutualInfo (jointWithChannel P W) = pmfCondEntropy P := by
  have hDisj' : ∀ u : U, ∀ y : Y, ∀ {x x' : X}, x ≠ x' →
      jointWithChannel P W (u, x, y) * jointWithChannel P W (u, x', y) = 0 :=
    fun u y {x x'} hx ↦ by
      rw [jointWithChannel_apply, jointWithChannel_apply,
        mul_mul_mul_comm, hDisj u hx, mul_zero]
  rw [pmfCondMutualInfo_def, marginalXY_jointWithChannel, marginalY_jointWithChannel,
    pmfShannonEntropyReal_marginalUY_eq_of_mul_eq_zero _ hDisj',
    pmfShannonEntropyReal_jointWithChannel, pmfCondEntropy_def]
  ring

/-- **Disjoint-support channel specialization of Han's exponent**: when $W(\cdot \mid x)$ has
pairwise disjoint supports for distinct $x \ne x'$, $E_{\mathrm{Han}}(P, Q, W) = D(P \Vert Q)$. -/
theorem hanExponent_of_mul_eq_zero [Finite U] [Finite X] [Finite Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (W : X → PMF U)
    (hDisj : ∀ u : U, ∀ {x x' : X}, x ≠ x' → W x u * W x' u = 0) :
    hanExponent P Q W = klDiv P.toMeasure Q.toMeasure := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  refine le_antisymm (hanExponent_le_klDiv P Q W) (le_iInf₂ fun P' ⟨hux, huy⟩ ↦ ?_)
  have hzero : ∀ u : U, ∀ x : X, ∀ y : Y, W x u = 0 → P' (u, x, y) = 0 := fun u x y hW ↦ by
    have hsum : ∑ y' : Y, P' (u, x, y') = 0 := by
      rw [← marginalUX_apply, hux, marginalUX_jointWithChannel_apply, hW, mul_zero]
    exact (Finset.sum_eq_zero_iff.mp hsum) y (Finset.mem_univ y)
  have hP'_eq : P' = jointWithChannel P W := by
    ext ⟨u, x, y⟩
    by_cases hW : W x u = 0
    · rw [hzero u x y hW, jointWithChannel_apply, hW, mul_zero]
    · have hother : ∀ x' : X, x' ≠ x → W x' u = 0 := fun x' hx ↦
        (mul_eq_zero.mp (hDisj u hx.symm)).resolve_left hW
      have hy_eq : marginalUY P' (u, y) = marginalUY (jointWithChannel P W) (u, y) := by rw [huy]
      rw [marginalUY_apply, marginalUY_apply,
        Fintype.sum_eq_single x (fun x' hx ↦ hzero u x' y (hother x' hx)),
        Fintype.sum_eq_single x (fun x' hx ↦ by
          rw [jointWithChannel_apply, hother x' hx, mul_zero]),
        jointWithChannel_apply] at hy_eq
      rw [jointWithChannel_apply, hy_eq]
  rw [hP'_eq, klDiv_jointWithChannel]

/-- **Disjoint-support channel specialization of the Shimokawa–Han–Amari exponent**: when
$W(\cdot \mid x)$ has pairwise disjoint supports for distinct $x \ne x'$,
$E_{\mathrm{SHA}}(P, Q, W, R) = E_{\mathrm{bin}}(P, Q, R)$. -/
theorem shaExponent_of_mul_eq_zero [Fintype U] [Fintype X] [Fintype Y]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) (W : X → PMF U) (R : ℝ)
    (hDisj : ∀ u : U, ∀ {x x' : X}, x ≠ x' → W x u * W x' u = 0) :
    shaExponent P Q W R = binningExponent P Q R := by
  have hDisj_chan : ∀ P₀ : PMF (X × Y), ∀ u : U, ∀ y : Y, ∀ {x x' : X}, x ≠ x' →
      jointWithChannel P₀ W (u, x, y) * jointWithChannel P₀ W (u, x', y) = 0 :=
    fun P₀ u y {x x'} hx ↦ by
      rw [jointWithChannel_apply, jointWithChannel_apply, mul_mul_mul_comm, hDisj u hx, mul_zero]
  have hcond_chan : ∀ P₀ : PMF (X × Y),
      pmfCondEntropy (marginalUY (jointWithChannel P₀ W)) =
        pmfCondEntropy P₀ + ∑ x : X, (P₀.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) :=
    fun P₀ ↦ by
      rw [pmfCondEntropy_def, map_snd_marginalUY, marginalY_jointWithChannel,
        pmfShannonEntropyReal_marginalUY_eq_of_mul_eq_zero _ (hDisj_chan P₀),
        pmfShannonEntropyReal_jointWithChannel, pmfCondEntropy_def]
      ring
  rw [shaExponent_def, binningExponent_def, hanExponent_of_mul_eq_zero P Q W hDisj,
    pmfCondMutualInfo_jointWithChannel_of_mul_eq_zero P W hDisj]
  congr 1; congr 1; refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun P'' ⟨hfst, hsnd, hcond⟩ ↦ ?_
    have hmem : jointWithChannel P'' W ∈ binningConstraintSet P W := by
      refine ⟨PMF.ext fun ⟨u, x⟩ ↦ ?_, ?_, ?_⟩
      · rw [marginalUX_jointWithChannel_apply, marginalUX_jointWithChannel_apply, hfst]
      · rw [marginalY_jointWithChannel, marginalY_jointWithChannel, hsnd]
      · rw [hcond_chan P, hcond_chan P'', hfst]; linarith
    exact (iInf₂_le (jointWithChannel P'' W) hmem).trans_eq (klDiv_jointWithChannel P'' Q W)
  · refine le_iInf₂ fun P' ⟨hux, hy, hcond⟩ ↦ ?_
    have hzero : ∀ u : U, ∀ x : X, ∀ y : Y, W x u = 0 → P' (u, x, y) = 0 := fun u x y hW ↦ by
      have hsum : ∑ y' : Y, P' (u, x, y') = 0 := by
        rw [← marginalUX_apply, hux, marginalUX_jointWithChannel_apply, hW, mul_zero]
      exact (Finset.sum_eq_zero_iff.mp hsum) y (Finset.mem_univ y)
    have hDisj_P' : ∀ u : U, ∀ y : Y, ∀ {x x' : X}, x ≠ x' →
        P' (u, x, y) * P' (u, x', y) = 0 := fun u y {x x'} hx ↦ by
      rcases mul_eq_zero.mp (hDisj u hx) with hW | hW'
      · rw [hzero u x y hW, zero_mul]
      · rw [hzero u x' y hW', mul_zero]
    have hmem'' : marginalXY P' ∈ noQuantBinningConstraintSet P := by
      refine ⟨?_, ?_, ?_⟩
      · rw [map_fst_marginalXY, ← map_snd_marginalUX, hux, map_snd_marginalUX,
          marginalX_jointWithChannel]
      · rw [map_snd_marginalXY, hy, marginalY_jointWithChannel]
      · have hle := pmfShannonEntropyReal_le_marginalXY_add_marginalUX_sub P'
        have hx' : marginalX P' = P.map Prod.fst := by
          rw [← map_snd_marginalUX, hux, map_snd_marginalUX, marginalX_jointWithChannel]
        have hcond' : pmfCondEntropy (marginalUY P') ≤
            pmfCondEntropy (marginalXY P') +
              ∑ x : X, (P.map Prod.fst x).toReal * pmfShannonEntropyReal (W x) := by
          rw [pmfCondEntropy_def, map_snd_marginalUY,
            pmfShannonEntropyReal_marginalUY_eq_of_mul_eq_zero P' hDisj_P',
            pmfCondEntropy_def, map_snd_marginalXY]
          rw [hux, pmfShannonEntropyReal_marginalUX_jointWithChannel, hx'] at hle
          linarith
        rw [hcond_chan P] at hcond
        linarith
    refine (iInf₂_le (marginalXY P') hmem'').trans ?_
    have hmapP : P'.toMeasure.map Prod.snd = (marginalXY P').toMeasure := by
      rw [marginalXY_def, PMF.toMeasure_map _ P' Measurable.of_discrete]
    have hmapQ : (jointWithChannel Q W).toMeasure.map Prod.snd = Q.toMeasure := by
      calc (jointWithChannel Q W).toMeasure.map Prod.snd
          = (marginalXY (jointWithChannel Q W)).toMeasure := by
              rw [marginalXY_def, PMF.toMeasure_map _ (jointWithChannel Q W) Measurable.of_discrete]
        _ = Q.toMeasure := by rw [marginalXY_jointWithChannel]
    rw [← hmapP, ← hmapQ]
    exact klDiv_map_le P'.toMeasure (jointWithChannel Q W).toMeasure measurable_snd

end SingleLetterExponents

end PaperLib.InformationTheory

end
