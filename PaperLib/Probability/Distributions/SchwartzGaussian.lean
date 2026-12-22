/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.RealFactorization
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Borel Gaussian Probability Measures on Real Tempered Distributions `𝓢'(ℝ, ℝ)`

This module establishes the Minlos–Bochner Borel Gaussian measure construction on the strong dual
`StrongDual ℝ 𝓢(ℝ, ℝ)` of the real one-dimensional Schwartz space `𝓢(ℝ, ℝ)` from the `L²(ℝ)`
factorization theorem in `PaperLib.Analysis.Distribution.SchwartzSpace.RealFactorization`:

1. **Scoped Borel measurable structure**: equips `StrongDual ℝ 𝓢(ℝ, ℝ)` with the Borel
   `σ`-algebra of its strong topology inside the scoped namespace
   `ProbabilityTheory.SchwartzGaussian`, avoiding global orphan instances on `StrongDual`.
2. **Borel Gaussian probability measures on `StrongDual ℝ 𝓢(ℝ, ℝ)`**: explicit construction of
   centered Borel Gaussian measures `ProbabilityTheory.schwartzGaussianOfOp T` and
   `ProbabilityTheory.schwartzGaussian A hsymm hpos` via Gram–Schmidt orthonormalization in
   `Lp ℝ 2 volume`, a continuous weighted `ℓ²` embedding into `StrongDual ℝ 𝓢(ℝ, ℝ)`, and
   pushforward of an infinite i.i.d. standard Gaussian product measure, together with exact
   marginal-law, characteristic-functional, mean, and covariance identities.
3. **Standard white noise on `𝓢'(ℝ, ℝ)`**: the canonical `L²(ℝ)` covariance operator
   `SchwartzMap.l2CovarianceOp` induces a nondegenerate Borel Gaussian probability measure
   whose zeroth Hermite marginal is `gaussianReal 0 1` and which is distinct from
   `Measure.dirac 0`.

## Main declarations

- `ProbabilityTheory.SchwartzGaussian.instMeasurableSpaceStrongDualSchwartz`,
  `ProbabilityTheory.SchwartzGaussian.instBorelSpaceStrongDualSchwartz`.
- `ProbabilityTheory.schwartzGaussianOfOp`,
  `ProbabilityTheory.instIsProbabilityMeasureSchwartzGaussianOfOp`,
  `ProbabilityTheory.schwartzGaussianOfOp_map_eval`,
  `ProbabilityTheory.schwartzGaussianOfOp_charFun`,
  `ProbabilityTheory.schwartzGaussianOfOp_mean`,
  `ProbabilityTheory.schwartzGaussian_covariance_eq_inner`.
- `ProbabilityTheory.schwartzGaussian`,
  `ProbabilityTheory.instIsProbabilityMeasureSchwartzGaussian`,
  `ProbabilityTheory.schwartzGaussian_map_eval`,
  `ProbabilityTheory.schwartzGaussian_charFun`,
  `ProbabilityTheory.schwartzGaussian_mean`,
  `ProbabilityTheory.schwartzGaussian_covariance`.
- `ProbabilityTheory.schwartzWhiteNoise_map_hermiteZero`,
  `ProbabilityTheory.schwartzWhiteNoise_ne_dirac_zero`.

## References

* D. Alpay, P. Cerejeiras, U. Kähler, *Generalized Grassmann algebras and applications to
  stochastic processes*, arXiv:2103.11449 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal RealInnerProductSpace SchwartzMap

namespace ProbabilityTheory

/-! ### Section 1: Scoped Borel Measurable Structure on `StrongDual ℝ 𝓢(ℝ, ℝ)` -/

namespace SchwartzGaussian

/-- The Borel measurable space on `StrongDual ℝ 𝓢(ℝ, ℝ)` associated to its strong topology,
scoped to `ProbabilityTheory.SchwartzGaussian` to avoid global orphan instances on `StrongDual`. -/
noncomputable scoped instance instMeasurableSpaceStrongDualSchwartz :
    MeasurableSpace (StrongDual ℝ 𝓢(ℝ, ℝ)) :=
  borel (StrongDual ℝ 𝓢(ℝ, ℝ))

/-- `StrongDual ℝ 𝓢(ℝ, ℝ)` equipped with its scoped Borel `σ`-algebra is a `BorelSpace`. -/
scoped instance instBorelSpaceStrongDualSchwartz : BorelSpace (StrongDual ℝ 𝓢(ℝ, ℝ)) := ⟨rfl⟩

end SchwartzGaussian

open scoped ProbabilityTheory.SchwartzGaussian

/-! ### Section 2: Gram–Schmidt Orthonormalization in Real Hilbert Spaces -/

section GramSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def gramSchmidtUnit (v : ℕ → H) : ℕ → H
  | k => by
    classical
    let w := v k - ∑ j : Fin k, ⟪gramSchmidtUnit v j.val, v k⟫_ℝ • gramSchmidtUnit v j.val
    exact if w = 0 then 0 else ‖w‖⁻¹ • w

private lemma gramSchmidtUnit_eq (v : ℕ → H) (k : ℕ) :
    gramSchmidtUnit v k =
      let w := v k - ∑ j ∈ Finset.range k, ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j
      @ite H (w = 0) (Classical.propDecidable _) 0 (‖w‖⁻¹ • w) := by
  classical
  conv_lhs => rw [gramSchmidtUnit]
  have hsum : ∑ j : Fin k, ⟪gramSchmidtUnit v j.val, v k⟫_ℝ • gramSchmidtUnit v j.val =
      ∑ j ∈ Finset.range k, ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j :=
    Fin.sum_univ_eq_sum_range (fun j ↦ ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j) k
  simp only [hsum]

private lemma gramSchmidtUnit_props (v : ℕ → H) :
    ∀ k : ℕ, (gramSchmidtUnit v k = 0 ∨ ‖gramSchmidtUnit v k‖ = 1) ∧
      ∀ i < k, ⟪gramSchmidtUnit v i, gramSchmidtUnit v k⟫_ℝ = 0 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    set w : H := v k - ∑ j ∈ Finset.range k, ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j
    have hw_orth : ∀ i < k, ⟪gramSchmidtUnit v i, w⟫_ℝ = 0 := by
      intro i hik
      simp only [w, inner_sub_right, inner_sum, inner_smul_right]
      have hterm : ∑ j ∈ Finset.range k, ⟪gramSchmidtUnit v j, v k⟫_ℝ *
            ⟪gramSchmidtUnit v i, gramSchmidtUnit v j⟫_ℝ =
          ⟪gramSchmidtUnit v i, v k⟫_ℝ * ⟪gramSchmidtUnit v i, gramSchmidtUnit v i⟫_ℝ := by
        refine Finset.sum_eq_single i ?_ (fun hi ↦ (hi (Finset.mem_range.2 hik)).elim)
        intro j hj hji
        have hjk : j < k := Finset.mem_range.1 hj
        have horth : ⟪gramSchmidtUnit v i, gramSchmidtUnit v j⟫_ℝ = 0 := by
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · rw [real_inner_comm]; exact (ih i hik).2 j hlt
          · exact (ih j hjk).2 i hgt
        rw [horth, mul_zero]
      rw [hterm, real_inner_self_eq_norm_sq]
      rcases (ih i hik).1 with h0 | h1
      · simp [h0]
      · rw [h1]; ring
    rw [gramSchmidtUnit_eq]
    dsimp only
    split_ifs with hw
    · simp
    · refine ⟨Or.inr ?_, fun i hik ↦ ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
      · rw [inner_smul_right, hw_orth i hik, mul_zero]

private lemma gramSchmidtUnit_zero_or_norm_one (v : ℕ → H) (k : ℕ) :
    gramSchmidtUnit v k = 0 ∨ ‖gramSchmidtUnit v k‖ = 1 :=
  (gramSchmidtUnit_props v k).1

private lemma inner_gramSchmidtUnit_of_ne (v : ℕ → H) {i j : ℕ} (hij : i ≠ j) :
    ⟪gramSchmidtUnit v i, gramSchmidtUnit v j⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (gramSchmidtUnit_props v j).2 i hlt
  · rw [real_inner_comm]; exact (gramSchmidtUnit_props v i).2 j hgt

private lemma gramSchmidtUnit_expansion (v : ℕ → H) (k : ℕ) :
    v k = ∑ j ∈ Finset.range (k + 1), ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j := by
  classical
  set w : H := v k - ∑ j ∈ Finset.range k, ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j
  have hvk : v k = w + ∑ j ∈ Finset.range k, ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j :=
    (sub_add_cancel _ _).symm
  have hinner_k : ⟪gramSchmidtUnit v k, v k⟫_ℝ = ⟪gramSchmidtUnit v k, w⟫_ℝ := by
    conv_lhs => rw [hvk]
    rw [inner_add_right, inner_sum]
    have h0 : ∑ j ∈ Finset.range k, ⟪gramSchmidtUnit v k,
        ⟪gramSchmidtUnit v j, v k⟫_ℝ • gramSchmidtUnit v j⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [inner_smul_right, inner_gramSchmidtUnit_of_ne v (Finset.mem_range.1 hj).ne', mul_zero]
    rw [h0, add_zero]
  have hlast : ⟪gramSchmidtUnit v k, v k⟫_ℝ • gramSchmidtUnit v k = w := by
    rw [hinner_k, gramSchmidtUnit_eq]
    change ⟪if w = 0 then 0 else ‖w‖⁻¹ • w, w⟫_ℝ • (if w = 0 then 0 else ‖w‖⁻¹ • w) = w
    split_ifs with hw
    · simp [hw]
    · simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, smul_smul]
      have hne : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      have hc : ‖w‖⁻¹ * ‖w‖ ^ 2 * ‖w‖⁻¹ = 1 := by field_simp [hne]
      rw [hc, one_smul]
  rw [Finset.sum_range_succ, hlast, add_comm]
  exact hvk

private lemma inner_gramSchmidtUnit_eq_zero_of_lt (v : ℕ → H) {k m : ℕ} (hkm : k < m) :
    ⟪gramSchmidtUnit v m, v k⟫_ℝ = 0 := by
  conv_lhs => rw [gramSchmidtUnit_expansion v k]
  rw [inner_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [inner_smul_right,
      inner_gramSchmidtUnit_of_ne v (Nat.lt_of_lt_of_le (Finset.mem_range.1 hj) hkm).ne', mul_zero]

private lemma gramSchmidtUnit_sum_eq (v : ℕ → H) (a : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a k • v k =
      ∑ m ∈ Finset.range K,
        (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) • gramSchmidtUnit v m := by
  have hexp (k : ℕ) (hk : k ∈ Finset.range K) :
      v k = ∑ m ∈ Finset.range K, ⟪gramSchmidtUnit v m, v k⟫_ℝ • gramSchmidtUnit v m := by
    conv_lhs => rw [gramSchmidtUnit_expansion v k]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hk))) ?_
    intro m _ hm
    have hlt : k < m := by
      have : ¬ m < k + 1 := by simpa only [Finset.mem_range] using hm
      omega
    rw [inner_gramSchmidtUnit_eq_zero_of_lt v hlt, zero_smul]
  calc ∑ k ∈ Finset.range K, a k • v k
      = ∑ k ∈ Finset.range K, a k •
          ∑ m ∈ Finset.range K, ⟪gramSchmidtUnit v m, v k⟫_ℝ • gramSchmidtUnit v m :=
        Finset.sum_congr rfl fun k hk ↦ by congr 1; exact hexp k hk
    _ = ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range K,
          (a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) • gramSchmidtUnit v m :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [Finset.smul_sum, smul_smul]
    _ = ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range K,
          (a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) • gramSchmidtUnit v m := Finset.sum_comm
    _ = ∑ m ∈ Finset.range K,
          (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) • gramSchmidtUnit v m :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_smul.symm

private lemma inner_gramSchmidtUnit_sum (v : ℕ → H) (a b : ℕ → ℝ) (K : ℕ) :
    ⟪∑ k ∈ Finset.range K, a k • v k, ∑ k ∈ Finset.range K, b k • v k⟫_ℝ =
      ∑ m ∈ Finset.range K,
        (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) *
          (∑ k ∈ Finset.range K, b k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) := by
  rw [gramSchmidtUnit_sum_eq v a K, gramSchmidtUnit_sum_eq v b K, sum_inner]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single m ?_ (fun h ↦ (h hm).elim)]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rcases gramSchmidtUnit_zero_or_norm_one v m with h0 | h1
    · simp [h0]
    · rw [h1]; ring
  · intro j _ hjm
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_gramSchmidtUnit_of_ne v hjm.symm, mul_zero, mul_zero]

private lemma norm_sq_gramSchmidtUnit_sum (v : ℕ → H) (a : ℕ → ℝ) (K : ℕ) :
    ‖∑ k ∈ Finset.range K, a k • v k‖ ^ 2 =
      ∑ m ∈ Finset.range K, (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gramSchmidtUnit_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

end GramSchmidt

/-! ### Section 3: Borel Gaussian Probability Measures on `StrongDual ℝ 𝓢(ℝ, ℝ)` -/

section GaussianConstruction

private noncomputable local instance instMeasurableSpaceLpNatReal :
    MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
  borel (lp (fun _ : ℕ ↦ ℝ) 2)

private local instance instBorelSpaceLpNatReal :
    BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩

private lemma summable_inv_one_add_sq : Summable fun k : ℕ ↦ ((1 + (k : ℝ)) ^ 2)⁻¹ := by
  have h := Real.summable_one_div_nat_pow.2 (show 1 < 2 by norm_num)
  rw [← summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) 1] at h
  exact h.congr fun k ↦ by simp [one_div, add_comm]

private lemma cauchy_schwarz_tsum {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ a k ^ 2) (hb : Summable fun k ↦ b k ^ 2) :
    Summable (fun k ↦ a k * b k) ∧
      |∑' k, a k * b k| ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
  have hab_abs : Summable fun k ↦ |a k * b k| := by
    refine ((ha.add hb).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|a k| - |b k|), sq_abs (a k), sq_abs (b k)]
  have hab : Summable fun k ↦ a k * b k := hab_abs.of_abs
  refine ⟨hab, ?_⟩
  have hfin (N : ℕ) :
      |∑ k ∈ Finset.range N, a k * b k| ≤
        Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
    have h1 : ∑ k ∈ Finset.range N, a k ^ 2 ≤ ∑' k, a k ^ 2 :=
      ha.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    have h2 : ∑ k ∈ Finset.range N, b k ^ 2 ≤ ∑' k, b k ^ 2 :=
      hb.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
    have hsq : (∑ k ∈ Finset.range N, a k * b k) ^ 2 ≤ (∑' k, a k ^ 2) * (∑' k, b k ^ 2) :=
      hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _))
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  exact le_of_tendsto hab.hasSum.tendsto_sum_nat.abs (Filter.Eventually.of_forall hfin)

private lemma lp_norm_sq_eq_tsum (r : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖r‖ ^ 2 = ∑' k : ℕ, (r k) ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp r
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2, Real.rpow_two] at h
  rw [h]
  exact tsum_congr fun k ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma lp_summable_sq (r : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k : ℕ ↦ (r k) ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := (memℓp_gen_iff hp).1 r.memℓp
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2] at h
  exact h.congr fun k ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma hermite_weight_bound (M : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (r : lp (fun _ : ℕ ↦ ℝ) 2) (f : 𝓢(ℝ, ℝ)),
        Summable (fun k : ℕ ↦ SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r k)) ∧
        |∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r k)| ≤
          C * ‖r‖ * (s.sup (schwartzSeminormFamily ℝ ℝ ℝ)) f := by
  obtain ⟨s, C₀, hC₀, hdecay⟩ := SchwartzMap.exists_pow_mul_norm_realHermiteCoeffCLM_le (M + 1)
  let S₂ : ℝ := ∑' k : ℕ, ((1 + (k : ℝ)) ^ 2)⁻¹
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨s, C₀ * Real.sqrt S₂, by positivity, fun r f ↦ ?_⟩
  let qf : ℝ := (s.sup (schwartzSeminormFamily ℝ ℝ ℝ)) f
  have hqf_nn : 0 ≤ qf := apply_nonneg _ _
  let a : ℕ → ℝ := fun k ↦ SchwartzMap.realHermiteCoeffCLM k f * (1 + (k : ℝ)) ^ M
  have ha_le (k : ℕ) : a k ^ 2 ≤ (C₀ * qf) ^ 2 * ((1 + (k : ℝ)) ^ 2)⁻¹ := by
    have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have h1 := hdecay f k
    have habs : |a k| ≤ C₀ * qf * (1 + (k : ℝ))⁻¹ := by
      have hmul : (1 + (k : ℝ)) * |a k| ≤ C₀ * qf := by
        have heq : (1 + (k : ℝ)) * |a k| =
            (1 + (k : ℝ)) ^ (M + 1) * |SchwartzMap.realHermiteCoeffCLM k f| := by
          simp only [a, abs_mul, abs_of_pos (pow_pos hk_pos M), pow_succ]; ring
        rw [heq]; exact h1
      rw [← div_eq_mul_inv, le_div_iff₀ hk_pos, mul_comm]; exact hmul
    calc a k ^ 2 = |a k| ^ 2 := (sq_abs _).symm
      _ ≤ (C₀ * qf * (1 + (k : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (C₀ * qf) ^ 2 * ((1 + (k : ℝ)) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
  have ha_sum : Summable fun k ↦ a k ^ 2 :=
    (summable_inv_one_add_sq.mul_left ((C₀ * qf) ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) ha_le
  have ha_tsum : ∑' k, a k ^ 2 ≤ (C₀ * qf) ^ 2 * S₂ := by
    have := ha_sum.tsum_le_tsum ha_le (summable_inv_one_add_sq.mul_left ((C₀ * qf) ^ 2))
    rwa [tsum_mul_left] at this
  have hcs := cauchy_schwarz_tsum ha_sum (lp_summable_sq r)
  have hfun_eq : (fun k : ℕ ↦ SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r k)) =
      fun k : ℕ ↦ a k * r k := funext fun k ↦ by simp only [a]; ring
  rw [hfun_eq]
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have hsqrt_a : Real.sqrt (∑' k, a k ^ 2) ≤ C₀ * qf * Real.sqrt S₂ := by
    calc Real.sqrt (∑' k, a k ^ 2)
        ≤ Real.sqrt ((C₀ * qf) ^ 2 * S₂) := Real.sqrt_le_sqrt ha_tsum
      _ = C₀ * qf * Real.sqrt S₂ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC₀ hqf_nn)]
  have hsqrt_r : Real.sqrt (∑' k, (r k) ^ 2) = ‖r‖ := by
    rw [← lp_norm_sq_eq_tsum r, Real.sqrt_sq (norm_nonneg r)]
  rw [hsqrt_r]
  calc Real.sqrt (∑' k, a k ^ 2) * ‖r‖
      ≤ (C₀ * qf * Real.sqrt S₂) * ‖r‖ := mul_le_mul_of_nonneg_right hsqrt_a (norm_nonneg r)
    _ = C₀ * Real.sqrt S₂ * ‖r‖ * qf := by ring

private noncomputable def lpToStrongDualSchwartz (M : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ) :=
  let hb := hermite_weight_bound M
  let s := hb.choose
  let C := hb.choose_spec.choose
  let hC : 0 ≤ C := hb.choose_spec.choose_spec.1
  let hspec := hb.choose_spec.choose_spec.2
  let q : Seminorm ℝ 𝓢(ℝ, ℝ) := s.sup (schwartzSeminormFamily ℝ ℝ ℝ)
  have hq_cont : Continuous q :=
    Seminorm.continuous_finsetSup fun p _ ↦ (schwartz_withSeminorms ℝ ℝ ℝ).continuous_seminorm p
  let evalLM (r : lp (fun _ : ℕ ↦ ℝ) 2) : 𝓢(ℝ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦
        ∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r k)
      map_add' := fun f g ↦ by
        simp_rw [map_add, add_mul]
        exact (hspec r f).1.tsum_add (hspec r g).1
      map_smul' := fun c f ↦ by
        simp_rw [map_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact tsum_mul_left }
  let evalCLM (r : lp (fun _ : ℕ ↦ ℝ) 2) : StrongDual ℝ 𝓢(ℝ, ℝ) :=
    { toLinearMap := evalLM r
      cont := by
        refine continuous_of_continuousAt_zero (evalLM r) ?_
        rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
        intro ε hε
        have hball : q.ball 0 (ε / (C * ‖r‖ + 1)) ∈ 𝓝 (0 : 𝓢(ℝ, ℝ)) :=
          q.ball_mem_nhds hq_cont (by positivity)
        filter_upwards [hball] with f hf
        rw [Seminorm.mem_ball_zero] at hf
        rw [Real.dist_eq, sub_zero]
        calc |evalLM r f| ≤ C * ‖r‖ * q f := (hspec r f).2
          _ ≤ (C * ‖r‖ + 1) * q f := by nlinarith [apply_nonneg q f]
          _ < (C * ‖r‖ + 1) * (ε / (C * ‖r‖ + 1)) := mul_lt_mul_of_pos_left hf (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity) }
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ) :=
    { toFun := evalCLM
      map_add' := fun r₁ r₂ ↦ by
        ext f
        change ∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * (r₁ + r₂) k) =
          (∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r₁ k)) +
            (∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r₂ k))
        simp_rw [FunLike.coe_add, Pi.add_apply, mul_add]
        exact (hspec r₁ f).1.tsum_add (hspec r₂ f).1
      map_smul' := fun c r ↦ by
        ext f
        change ∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * (c • r) k) =
          c * ∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r k)
        simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          show ∀ k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * (c * r k)) =
            c * (SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r k)) from
            fun _ ↦ by ring]
        exact tsum_mul_left }
  { toLinearMap := B
    cont := by
      refine ContinuousLinearMap.continuous_of_continuous_uncurry B ?_
      rw [continuous_iff_continuousAt]
      rintro ⟨r₀, f₀⟩
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let K₁ : ℝ := C * (q f₀ + 1) + 1
      let K₂ : ℝ := C * ‖r₀‖ + 1
      have hK₁ : 0 < K₁ := by have := apply_nonneg q f₀; positivity
      have hK₂ : 0 < K₂ := by positivity
      have hU : Metric.ball r₀ (ε / (2 * K₁)) ∈ 𝓝 r₀ := Metric.ball_mem_nhds r₀ (by positivity)
      have hV1 : (fun f : 𝓢(ℝ, ℝ) ↦ f - f₀) ⁻¹' q.ball 0 (min 1 (ε / (2 * K₂))) ∈ 𝓝 f₀ := by
        have hsub : Continuous fun f : 𝓢(ℝ, ℝ) ↦ f - f₀ := continuous_id.sub continuous_const
        exact hsub.continuousAt.preimage_mem_nhds
          (by simpa only [sub_self] using q.ball_mem_nhds hq_cont (by positivity))
      rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod hU hV1] with ⟨r, f⟩ ⟨hr, hf⟩
      rw [Metric.mem_ball, dist_eq_norm] at hr
      rw [Set.mem_preimage, Seminorm.mem_ball_zero] at hf
      have hqf : q f ≤ q f₀ + 1 := by
        have h1 : q f ≤ q (f - f₀) + q f₀ := by
          simpa only [sub_add_cancel] using map_add_le_add q (f - f₀) f₀
        linarith [lt_of_lt_of_le hf (min_le_left _ _)]
      have hdiff : B r f - B r₀ f₀ = B (r - r₀) f + B r₀ (f - f₀) := by
        simp only [map_sub, sub_apply]; ring
      rw [Real.dist_eq, hdiff]
      have h1 : |B (r - r₀) f| < ε / 2 := by
        calc |B (r - r₀) f| ≤ C * ‖r - r₀‖ * q f := (hspec (r - r₀) f).2
          _ ≤ C * ‖r - r₀‖ * (q f₀ + 1) :=
            mul_le_mul_of_nonneg_left hqf (mul_nonneg hC (norm_nonneg _))
          _ ≤ K₁ * ‖r - r₀‖ := by
            have : C * (q f₀ + 1) ≤ K₁ := by simp only [K₁]; linarith
            nlinarith [norm_nonneg (r - r₀)]
          _ < K₁ * (ε / (2 * K₁)) := mul_lt_mul_of_pos_left hr hK₁
          _ = ε / 2 := by field_simp [hK₁.ne']
      have h2 : |B r₀ (f - f₀)| < ε / 2 := by
        calc |B r₀ (f - f₀)| ≤ C * ‖r₀‖ * q (f - f₀) := (hspec r₀ (f - f₀)).2
          _ ≤ K₂ * q (f - f₀) := by nlinarith [apply_nonneg q (f - f₀)]
          _ < K₂ * (ε / (2 * K₂)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hf (min_le_right _ _)) hK₂
          _ = ε / 2 := by field_simp [hK₂.ne']
      exact (abs_add_le _ _).trans_lt (by linarith) }

private lemma lpToStrongDualSchwartz_apply (M : ℕ) (r : lp (fun _ : ℕ ↦ ℝ) 2) (f : 𝓢(ℝ, ℝ)) :
    lpToStrongDualSchwartz M r f =
      ∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k f * ((1 + (k : ℝ)) ^ M * r k) := rfl

private noncomputable def stdGaussPi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

private local instance instIsProbStdGaussPi : IsProbabilityMeasure stdGaussPi :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1))

private lemma memLp_eval_stdGaussPi (m : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω m) 2 stdGaussPi := by
  have hid : MemLp (id : ℝ → ℝ) 2 (stdGaussPi.map (fun ω : ℕ → ℝ ↦ ω m)) := by
    rw [stdGaussPi, Measure.infinitePi_map_eval _ m]
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) (2 : ℝ≥0)
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_pi_apply m).aemeasurable).1 hid

private lemma integral_eval_stdGaussPi (m : ℕ) : ∫ ω : ℕ → ℝ, ω m ∂stdGaussPi = 0 := by
  have hmap := integral_map (μ := stdGaussPi) (measurable_pi_apply m).aemeasurable
    (aestronglyMeasurable_id (μ := stdGaussPi.map (fun ω : ℕ → ℝ ↦ ω m)))
  have heval : stdGaussPi.map (fun ω : ℕ → ℝ ↦ ω m) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval _ m
  rw [heval] at hmap
  simpa [integral_id_gaussianReal] using hmap.symm

private lemma integral_eval_sq_stdGaussPi (m : ℕ) : ∫ ω : ℕ → ℝ, (ω m) ^ 2 ∂stdGaussPi = 1 := by
  have hmap := integral_map (μ := stdGaussPi) (measurable_pi_apply m).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
  have heval : stdGaussPi.map (fun ω : ℕ → ℝ ↦ ω m) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval _ m
  rw [heval] at hmap
  have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at hv
    simpa [integral_id_gaussianReal] using hv
  simpa [hvar] using hmap.symm

private lemma integral_eval_mul_eval_stdGaussPi (m m' : ℕ) :
    ∫ ω : ℕ → ℝ, ω m * ω m' ∂stdGaussPi = if m = m' then 1 else 0 := by
  by_cases h : m = m'
  · subst h
    simpa [sq] using integral_eval_sq_stdGaussPi m
  · rw [ite_eq_right_iff.mpr fun hm ↦ (h hm).elim]
    have hind : IndepFun (fun ω : ℕ → ℝ ↦ ω m) (fun ω : ℕ → ℝ ↦ ω m') stdGaussPi :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ gaussianReal 0 1)).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply m).aestronglyMeasurable
      (measurable_pi_apply m').aestronglyMeasurable, integral_eval_stdGaussPi, zero_mul]

private lemma memLp_finset_sum_stdGaussPi (K : ℕ) (b : ℕ → ℝ) :
    MemLp (fun ω : ℕ → ℝ ↦ ∑ m ∈ Finset.range K, b m * ω m) 2 stdGaussPi :=
  memLp_finsetSum (Finset.range K) fun m _ ↦ (memLp_eval_stdGaussPi m).const_mul (b m)

private lemma integral_finset_sum_stdGaussPi (K : ℕ) (b : ℕ → ℝ) :
    ∫ ω : ℕ → ℝ, (∑ m ∈ Finset.range K, b m * ω m) ∂stdGaussPi = 0 := by
  rw [integral_finsetSum _ fun m _ ↦
    ((memLp_eval_stdGaussPi m).const_mul (b m)).integrable one_le_two]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [integral_const_mul, integral_eval_stdGaussPi, mul_zero]

private lemma integral_finset_sum_mul_stdGaussPi (K : ℕ) (b b' : ℕ → ℝ) :
    ∫ ω : ℕ → ℝ, (∑ m ∈ Finset.range K, b m * ω m) * (∑ m' ∈ Finset.range K, b' m' * ω m')
      ∂stdGaussPi = ∑ m ∈ Finset.range K, b m * b' m := by
  have hprod : (fun ω : ℕ → ℝ ↦
      (∑ m ∈ Finset.range K, b m * ω m) * (∑ m' ∈ Finset.range K, b' m' * ω m')) =
      fun ω ↦ ∑ m ∈ Finset.range K, ∑ m' ∈ Finset.range K, (b m * b' m') * (ω m * ω m') := by
    funext ω
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m' _ ↦ by ring
  rw [hprod]
  have hint (m m' : ℕ) : Integrable (fun ω : ℕ → ℝ ↦ (b m * b' m') * (ω m * ω m')) stdGaussPi :=
    ((memLp_eval_stdGaussPi m).integrable_mul (memLp_eval_stdGaussPi m')).const_mul _
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ hint m m']
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum _ fun m' _ ↦ hint m m']
  simp_rw [integral_const_mul, integral_eval_mul_eval_stdGaussPi, mul_ite, mul_one, mul_zero]
  simp [hm]

private lemma integral_cexp_finset_sum_stdGaussPi (K : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    ∫ ω : ℕ → ℝ, Complex.exp (((t * ∑ m ∈ Finset.range K, b m * ω m : ℝ) : ℂ) * Complex.I)
      ∂stdGaussPi =
        Complex.exp (-(((∑ m ∈ Finset.range K, b m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
  let F : Finset ℕ := Finset.range K
  have hind : iIndepFun
      (fun (m : F) (ω : ℕ → ℝ) ↦
        Complex.exp ((((t * b m.val) * ω m.val : ℝ) : ℂ) * Complex.I)) stdGaussPi :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)).precomp
      Subtype.val_injective).comp
      (fun (m : F) (u : ℝ) ↦ Complex.exp ((((t * b m.val) * u : ℝ) : ℂ) * Complex.I))
      (fun _ ↦ by fun_prop)
  have hpt (ω : ℕ → ℝ) :
      Complex.exp (((t * ∑ m ∈ F, b m * ω m : ℝ) : ℂ) * Complex.I) =
        ∏ m : F, Complex.exp ((((t * b m.val) * ω m.val : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort F (fun m ↦ t * (b m * ω m)), ← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hint_eq :
      ∫ ω : ℕ → ℝ, Complex.exp (((t * ∑ m ∈ F, b m * ω m : ℝ) : ℂ) * Complex.I) ∂stdGaussPi =
        ∫ ω : ℕ → ℝ, ∏ m : F, Complex.exp ((((t * b m.val) * ω m.val : ℝ) : ℂ) * Complex.I)
          ∂stdGaussPi :=
    integral_congr_ae (ae_of_all _ hpt)
  change ∫ ω : ℕ → ℝ, Complex.exp (((t * ∑ m ∈ F, b m * ω m : ℝ) : ℂ) * Complex.I)
      ∂stdGaussPi = _
  rw [hint_eq, hind.integral_fun_prod_eq_prod_integral (fun m ↦
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).measurable.comp (measurable_pi_apply m.val)).aestronglyMeasurable)]
  have hfac (m : F) :
      ∫ ω : ℕ → ℝ, Complex.exp ((((t * b m.val) * ω m.val : ℝ) : ℂ) * Complex.I) ∂stdGaussPi =
        Complex.exp (-(((b m.val ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    have hcf : ∫ ω : ℕ → ℝ, Complex.exp ((((t * b m.val) * ω m.val : ℝ) : ℂ) * Complex.I)
          ∂stdGaussPi = charFun (stdGaussPi.map (fun ω : ℕ → ℝ ↦ ω m.val)) (t * b m.val) := by
      rw [charFun_apply_real, integral_map (measurable_pi_apply m.val).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Complex.ofReal_mul])
    rw [hcf, stdGaussPi, Measure.infinitePi_map_eval _ m.val, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_coe_sort F (fun m ↦ -(((b m ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)),
    Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, Complex.ofReal_sum]

private lemma exists_hermite_op_growth (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ k : ℕ, ‖T (TauCeti.hermiteSchwartzMap k)‖ ≤ C * (1 + (k : ℝ)) ^ N := by
  obtain ⟨C, N, hC, hbound⟩ := TauCeti.exists_hermiteSchwartzMap_le_of_continuous
    ((normSeminorm ℝ _).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  refine ⟨C + 1, N, by linarith, fun k ↦ ?_⟩
  have hW1 : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : ‖T (TauCeti.hermiteSchwartzMap k)‖ ≤ C * (1 + (k : ℝ)) ^ N := hbound k
  nlinarith [one_le_pow₀ hW1 (n := N)]

private noncomputable def opWeightExp (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) : ℕ :=
  (exists_hermite_op_growth T).choose_spec.choose + 1

private noncomputable def opHermiteCoord (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  let v := fun j : ℕ ↦ T (TauCeti.hermiteSchwartzMap j)
  ∑ m ∈ Finset.range (k + 1), ⟪gramSchmidtUnit v m, v k⟫_ℝ * ω m

private lemma measurable_opHermiteCoord (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    Measurable (opHermiteCoord T k) :=
  Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)

private lemma opHermiteCoord_linearComb (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (a : ℕ → ℝ) (K : ℕ) (ω : ℕ → ℝ) :
    ∑ k ∈ Finset.range K, a k * opHermiteCoord T k ω =
      ∑ m ∈ Finset.range K,
        (∑ k ∈ Finset.range K, a k *
          ⟪gramSchmidtUnit (fun j ↦ T (TauCeti.hermiteSchwartzMap j)) m,
            T (TauCeti.hermiteSchwartzMap k)⟫_ℝ) * ω m := by
  let v := fun j : ℕ ↦ T (TauCeti.hermiteSchwartzMap j)
  have hRk (k : ℕ) (hk : k ∈ Finset.range K) :
      opHermiteCoord T k ω = ∑ m ∈ Finset.range K, ⟪gramSchmidtUnit v m, v k⟫_ℝ * ω m := by
    simp only [opHermiteCoord, v]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hk))) ?_
    intro m _ hm
    have hlt : k < m := by
      have : ¬ m < k + 1 := by simpa only [Finset.mem_range] using hm
      omega
    rw [inner_gramSchmidtUnit_eq_zero_of_lt v hlt, zero_mul]
  calc ∑ k ∈ Finset.range K, a k * opHermiteCoord T k ω
      = ∑ k ∈ Finset.range K, a k * ∑ m ∈ Finset.range K, ⟪gramSchmidtUnit v m, v k⟫_ℝ * ω m :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hRk k hk]
    _ = ∑ k ∈ Finset.range K, ∑ m ∈ Finset.range K,
          a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ * ω m :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range K,
          a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ * ω m := Finset.sum_comm
    _ = ∑ m ∈ Finset.range K,
          (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) * ω m :=
        Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm

private lemma integral_opHermiteCoord_sq (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    ∫ ω : ℕ → ℝ, (opHermiteCoord T k ω) ^ 2 ∂stdGaussPi =
      ‖T (TauCeti.hermiteSchwartzMap k)‖ ^ 2 := by
  let v := fun j : ℕ ↦ T (TauCeti.hermiteSchwartzMap j)
  have hsq : ∫ ω : ℕ → ℝ, (opHermiteCoord T k ω) ^ 2 ∂stdGaussPi =
      ∑ m ∈ Finset.range (k + 1), ⟪gramSchmidtUnit v m, v k⟫_ℝ ^ 2 := by
    have h1 : ∫ ω : ℕ → ℝ, (opHermiteCoord T k ω) ^ 2 ∂stdGaussPi =
        ∑ m ∈ Finset.range (k + 1),
          ⟪gramSchmidtUnit v m, v k⟫_ℝ * ⟪gramSchmidtUnit v m, v k⟫_ℝ := by
      simp_rw [sq, opHermiteCoord]
      exact integral_finset_sum_mul_stdGaussPi (k + 1)
        (fun m ↦ ⟪gramSchmidtUnit v m, v k⟫_ℝ) (fun m ↦ ⟪gramSchmidtUnit v m, v k⟫_ℝ)
    rw [h1]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hsq]
  have hv_sum := norm_sq_gramSchmidtUnit_sum v (fun j ↦ if j = k then 1 else 0) (k + 1)
  have hlhs : ∑ j ∈ Finset.range (k + 1), (if j = k then (1 : ℝ) else 0) • v j = v k := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hk ↦ (hk (Finset.mem_range.2 (Nat.lt_succ_self k))).elim)]
    simp
  rw [hlhs] at hv_sum
  rw [hv_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
    (fun hk ↦ (hk (Finset.mem_range.2 (Nat.lt_succ_self k))).elim)]
  simp

private lemma ae_memℓp_weighted_opHermiteCoord
    (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ ω ∂stdGaussPi,
      Memℓp (fun k : ℕ ↦ ((1 + (k : ℝ)) ^ opWeightExp T)⁻¹ * opHermiteCoord T k ω) 2 := by
  let M : ℕ := opWeightExp T
  let C : ℝ := (exists_hermite_op_growth T).choose
  have hC : 0 < C := (exists_hermite_op_growth T).choose_spec.choose_spec.1
  have hgrowth := (exists_hermite_op_growth T).choose_spec.choose_spec.2
  let N : ℕ := (exists_hermite_op_growth T).choose_spec.choose
  have hM : M = N + 1 := rfl
  have hsum_v : Summable fun k : ℕ ↦
      (((1 + (k : ℝ)) ^ M)⁻¹ * ‖T (TauCeti.hermiteSchwartzMap k)‖) ^ 2 := by
    refine (summable_inv_one_add_sq.mul_left (C ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have h1 : ((1 + (k : ℝ)) ^ M)⁻¹ * ‖T (TauCeti.hermiteSchwartzMap k)‖ ≤
        C * (1 + (k : ℝ))⁻¹ := by
      have hle := hgrowth k
      rw [hM, pow_succ, mul_inv]
      calc ((1 + (k : ℝ)) ^ N)⁻¹ * (1 + (k : ℝ))⁻¹ * ‖T (TauCeti.hermiteSchwartzMap k)‖
          ≤ ((1 + (k : ℝ)) ^ N)⁻¹ * (1 + (k : ℝ))⁻¹ * (C * (1 + (k : ℝ)) ^ N) := by gcongr
        _ = C * (1 + (k : ℝ))⁻¹ := by
          have hne : (1 + (k : ℝ)) ^ N ≠ 0 := (pow_pos hk_pos N).ne'
          field_simp [hne]
    calc (((1 + (k : ℝ)) ^ M)⁻¹ * ‖T (TauCeti.hermiteSchwartzMap k)‖) ^ 2
        ≤ (C * (1 + (k : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = C ^ 2 * ((1 + (k : ℝ)) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
  let g : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal ((((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2)
  have hg_meas (k : ℕ) : Measurable (g k) :=
    (((measurable_const.mul (measurable_opHermiteCoord T k)).pow_const 2).ennreal_ofReal)
  have hlint_lt : ∫⁻ ω : ℕ → ℝ, ∑' k : ℕ, g k ω ∂stdGaussPi < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
    have hterm (k : ℕ) :
        ∫⁻ ω : ℕ → ℝ, g k ω ∂stdGaussPi =
          ENNReal.ofReal ((((1 + (k : ℝ)) ^ M)⁻¹ * ‖T (TauCeti.hermiteSchwartzMap k)‖) ^ 2) := by
      have hint : Integrable
          (fun ω : ℕ → ℝ ↦ (((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2) stdGaussPi := by
        have hlp : MemLp (fun ω : ℕ → ℝ ↦ ((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) 2
            stdGaussPi :=
          (memLp_finset_sum_stdGaussPi (k + 1) _).const_mul _
        exact hlp.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      congr 1
      simp_rw [mul_pow, integral_const_mul, integral_opHermiteCoord_sq]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_v]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hg_meas) hlint_lt.ne] with ω hω
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  have hsum : Summable fun k : ℕ ↦
      (((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2 := by
    have hne : (∑' k : ℕ,
        ((Real.toNNReal ((((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2) : ℝ≥0) : ℝ≥0∞)) ≠
          ⊤ := by
      simpa only [g, ENNReal.ofReal] using hω.ne
    exact ((ENNReal.tsum_coe_ne_top_iff_summable_coe).1 hne).congr
      fun k ↦ Real.coe_toNNReal _ (sq_nonneg _)
  exact hsum.congr fun k ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private noncomputable def opSampleLp (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (ω : ℕ → ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 := by
  classical
  exact if h : Memℓp (fun k : ℕ ↦ ((1 + (k : ℝ)) ^ opWeightExp T)⁻¹ * opHermiteCoord T k ω) 2
    then ⟨fun k : ℕ ↦ ((1 + (k : ℝ)) ^ opWeightExp T)⁻¹ * opHermiteCoord T k ω, h⟩
    else 0

private lemma measurable_opSampleLp (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (opSampleLp T) := by
  let M : ℕ := opWeightExp T
  let Ω₀ : Set (ℕ → ℝ) :=
    {ω | Memℓp (fun k : ℕ ↦ ((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) 2}
  have hΩ₀_meas : MeasurableSet Ω₀ := by
    let g : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k ω ↦
      ENNReal.ofReal ((((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2)
    have hg_meas (k : ℕ) : Measurable (g k) :=
      (((measurable_const.mul (measurable_opHermiteCoord T k)).pow_const 2).ennreal_ofReal)
    have heq : Ω₀ = {ω | ∑' k : ℕ, g k ω < ⊤} := by
      ext ω
      simp only [Ω₀, Set.mem_ofPred_eq, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2]
      constructor
      · intro h
        have hsq : Summable fun k : ℕ ↦
            (((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2 :=
          h.congr fun k ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        change ∑' k : ℕ, ENNReal.ofReal ((((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2) < ⊤
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsq]
        exact ENNReal.ofReal_lt_top
      · intro h
        have hne : (∑' k : ℕ,
            ((Real.toNNReal ((((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2) : ℝ≥0) :
              ℝ≥0∞)) ≠ ⊤ := by
          simpa only [g, ENNReal.ofReal] using h.ne
        have hsq : Summable fun k : ℕ ↦
            (((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω) ^ 2 :=
          ((ENNReal.tsum_coe_ne_top_iff_summable_coe).1 hne).congr
            fun k ↦ Real.coe_toNNReal _ (sq_nonneg _)
        exact hsq.congr fun k ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact measurableSet_lt (Measurable.tsum hg_meas) measurable_const
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have _ : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) :=
    UniformSpace.secondCountable_of_separable _
  let trunc : ℕ → (ℕ → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2 := fun N ↦
    Ω₀.indicator fun ω ↦ ∑ k ∈ Finset.range N,
      lp.single 2 k (((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω)
  have htrunc_meas (N : ℕ) : Measurable (trunc N) := by
    refine Measurable.indicator ?_ hΩ₀_meas
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hsingle : Continuous (lp.single (E := fun _ : ℕ ↦ ℝ) 2 k) := by
      refine isometry_iff_dist_eq.2 (fun x y ↦ ?_) |>.continuous
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : lp.single (E := fun _ : ℕ ↦ ℝ) 2 k x - lp.single (E := fun _ : ℕ ↦ ℝ) 2 k y =
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (x - y) := by
        ext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      rw [hsub, lp.norm_single (by norm_num)]
    exact hsingle.measurable.comp (measurable_const.mul (measurable_opHermiteCoord T k))
  refine measurable_of_tendsto_metrizable htrunc_meas (tendsto_pi_nhds.2 fun ω ↦ ?_)
  by_cases hω : ω ∈ Ω₀
  · have hEq : opSampleLp T ω =
        ⟨fun k : ℕ ↦ ((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω, hω⟩ := by
      classical
      have hω' : Memℓp (fun k : ℕ ↦ ((1 + (k : ℝ)) ^ opWeightExp T)⁻¹ * opHermiteCoord T k ω) 2 :=
        hω
      dsimp only [opSampleLp]
      split_ifs with h
      · rfl
      · exact (h hω').elim
    rw [hEq]
    have hhas := lp.hasSum_single (p := 2) (by norm_num)
      (⟨fun k : ℕ ↦ ((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω, hω⟩ : lp (fun _ : ℕ ↦ ℝ) 2)
    simpa only [trunc, Set.indicator_of_mem hω, lp.coe_mk] using hhas.tendsto_sum_nat
  · have hEq : opSampleLp T ω = 0 := by
      classical
      have hω' : ¬ Memℓp (fun k : ℕ ↦ ((1 + (k : ℝ)) ^ opWeightExp T)⁻¹ * opHermiteCoord T k ω) 2 :=
        hω
      dsimp only [opSampleLp]
      split_ifs with h
      · exact (hω' h).elim
      · rfl
    rw [hEq]
    simpa only [trunc, Set.indicator_of_notMem hω] using tendsto_const_nhds

private noncomputable def opSampleDual (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (ω : ℕ → ℝ) : StrongDual ℝ 𝓢(ℝ, ℝ) :=
  lpToStrongDualSchwartz (opWeightExp T) (opSampleLp T ω)

private lemma measurable_opSampleDual (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (opSampleDual T) :=
  (lpToStrongDualSchwartz (opWeightExp T)).continuous.measurable.comp (measurable_opSampleLp T)

private lemma opSampleDual_eval_ae_tendsto (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (s : 𝓢(ℝ, ℝ)) :
    ∀ᵐ ω ∂stdGaussPi,
      Tendsto (fun N : ℕ ↦
          ∑ k ∈ Finset.range N, SchwartzMap.realHermiteCoeffCLM k s * opHermiteCoord T k ω)
        atTop (𝓝 (opSampleDual T ω s)) := by
  filter_upwards [ae_memℓp_weighted_opHermiteCoord T] with ω hω
  let M : ℕ := opWeightExp T
  let r : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨fun k : ℕ ↦ ((1 + (k : ℝ)) ^ M)⁻¹ * opHermiteCoord T k ω, hω⟩
  have hr : opSampleLp T ω = r := by
    classical
    dsimp only [opSampleLp]
    split_ifs with h
    · rfl
    · exact (h hω).elim
  have hsum : Summable fun k : ℕ ↦
      SchwartzMap.realHermiteCoeffCLM k s * ((1 + (k : ℝ)) ^ M * r k) := by
    obtain ⟨_, _, _, hspec⟩ := hermite_weight_bound M
    exact (hspec r s).1
  have hterm (k : ℕ) :
      SchwartzMap.realHermiteCoeffCLM k s * ((1 + (k : ℝ)) ^ M * r k) =
        SchwartzMap.realHermiteCoeffCLM k s * opHermiteCoord T k ω := by
    have hne : (1 + (k : ℝ)) ^ M ≠ 0 := by positivity
    simp only [r, lp.coe_mk, mul_inv_cancel_left₀ hne]
  have hdual : opSampleDual T ω s =
      ∑' k : ℕ, SchwartzMap.realHermiteCoeffCLM k s * ((1 + (k : ℝ)) ^ M * r k) := by
    rw [opSampleDual, hr, lpToStrongDualSchwartz_apply]
  have hhas : HasSum (fun k : ℕ ↦ SchwartzMap.realHermiteCoeffCLM k s * opHermiteCoord T k ω)
      (opSampleDual T ω s) := by
    rw [hdual]
    exact hsum.hasSum.congr_fun fun k ↦ (hterm k).symm
  exact hhas.tendsto_sum_nat

private lemma opSampleDual_eval_L2_approx (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (s : 𝓢(ℝ, ℝ)) :
    MemLp (fun ω : ℕ → ℝ ↦ opSampleDual T ω s) 2 stdGaussPi ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω : ℕ → ℝ,
          ((∑ k ∈ Finset.range N, SchwartzMap.realHermiteCoeffCLM k s * opHermiteCoord T k ω) -
            opSampleDual T ω s) ^ 2 ∂stdGaussPi) atTop (𝓝 0) := by
  let v := fun j : ℕ ↦ T (TauCeti.hermiteSchwartzMap j)
  let c := fun k : ℕ ↦ SchwartzMap.realHermiteCoeffCLM k s
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, c k * opHermiteCoord T k ω
  let TN : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N ↦ ∑ k ∈ Finset.range N, c k • v k
  have hT_lim : Tendsto TN atTop (𝓝 (T s)) :=
    ((T.hasSum (SchwartzMap.hasSum_realHermite_expansion s)).congr_fun
      fun k ↦ (map_smul T (c k) (TauCeti.hermiteSchwartzMap k)).symm).tendsto_sum_nat
  have hdiff_sq (N K : ℕ) (hNK : N ≤ K) :
      ∫ ω : ℕ → ℝ, (S N ω - S K ω) ^ 2 ∂stdGaussPi = ‖TN N - TN K‖ ^ 2 := by
    let a : ℕ → ℝ := fun k ↦ (if k < N then c k else 0) - c k
    have hS_eq (ω : ℕ → ℝ) : S N ω - S K ω = ∑ k ∈ Finset.range K, a k * opHermiteCoord T k ω := by
      have hN : S N ω = ∑ k ∈ Finset.range K,
          (if k < N then c k else 0) * opHermiteCoord T k ω := by
        simp only [S, ite_mul, zero_mul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun hk ↦ ⟨lt_of_lt_of_le hk hNK, hk⟩, fun h ↦ h.2⟩
      rw [hN, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [a, sub_mul]
    have hT_eq : TN N - TN K = ∑ k ∈ Finset.range K, a k • v k := by
      have hN : TN N = ∑ k ∈ Finset.range K, (if k < N then c k else 0) • v k := by
        simp only [TN, ite_smul, zero_smul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun hk ↦ ⟨lt_of_lt_of_le hk hNK, hk⟩, fun h ↦ h.2⟩
      rw [hN, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [a, sub_smul]
    have hlhs : ∫ ω : ℕ → ℝ, (S N ω - S K ω) ^ 2 ∂stdGaussPi =
        ∑ m ∈ Finset.range K, (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) ^ 2 := by
      have h1 : ∫ ω : ℕ → ℝ, (S N ω - S K ω) ^ 2 ∂stdGaussPi =
          ∑ m ∈ Finset.range K,
            (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) *
              (∑ k ∈ Finset.range K, a k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) := by
        simp_rw [hS_eq, opHermiteCoord_linearComb, sq]
        exact integral_finset_sum_mul_stdGaussPi K _ _
      rw [h1]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    rw [hlhs, hT_eq, norm_sq_gramSchmidtUnit_sum]
  have hS_meas (N : ℕ) : Measurable (S N) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_opHermiteCoord T k)
  have hΦ_meas : Measurable (fun ω : ℕ → ℝ ↦ opSampleDual T ω s) :=
    (continuous_eval_const s).measurable.comp (measurable_opSampleDual T)
  have hfatou (N : ℕ) :
      ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal ((S N ω - opSampleDual T ω s) ^ 2) ∂stdGaussPi ≤
        ENNReal.ofReal (‖TN N - T s‖ ^ 2) := by
    have hae : ∀ᵐ ω ∂stdGaussPi,
        ENNReal.ofReal ((S N ω - opSampleDual T ω s) ^ 2) =
          liminf (fun K : ℕ ↦ ENNReal.ofReal ((S N ω - S K ω) ^ 2)) atTop := by
      filter_upwards [opSampleDual_eval_ae_tendsto T s] with ω hω
      have ht : Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((S N ω - S K ω) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((S N ω - opSampleDual T ω s) ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub hω).pow 2)
      exact ht.liminf_eq.symm
    rw [lintegral_congr_ae hae]
    refine (lintegral_liminf_le fun K ↦
      (((hS_meas N).sub (hS_meas K)).pow_const 2).ennreal_ofReal).trans ?_
    have hK_lim : Tendsto (fun K : ℕ ↦
        ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal ((S N ω - S K ω) ^ 2) ∂stdGaussPi) atTop
        (𝓝 (ENNReal.ofReal (‖TN N - T s‖ ^ 2))) := by
      have hnorm : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (‖TN N - TN K‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (‖TN N - T s‖ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds.sub hT_lim).norm.pow 2)
      refine hnorm.congr' ?_
      filter_upwards [eventually_ge_atTop N] with K hNK
      have hlp : MemLp (fun ω : ℕ → ℝ ↦ S N ω - S K ω) 2 stdGaussPi := by
        have hS_lp (m : ℕ) : MemLp (S m) 2 stdGaussPi := by
          have heq : S m = fun ω ↦ ∑ j ∈ Finset.range m,
              (∑ k ∈ Finset.range m, c k * ⟪gramSchmidtUnit v j, v k⟫_ℝ) * ω j :=
            funext fun ω ↦ opHermiteCoord_linearComb T c m ω
          rw [heq]; exact memLp_finset_sum_stdGaussPi m _
        exact (hS_lp N).sub (hS_lp K)
      rw [← ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
        hdiff_sq N K hNK]
    exact hK_lim.liminf_eq.le
  have hΦ_lp : MemLp (fun ω : ℕ → ℝ ↦ opSampleDual T ω s) 2 stdGaussPi := by
    have hlt : ∫⁻ ω : ℕ → ℝ, ‖opSampleDual T ω s‖ₑ ^ (2 : ℝ≥0∞).toReal ∂stdGaussPi < ⊤ := by
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2]
      have h0 := hfatou 0
      have hS0 (ω : ℕ → ℝ) : ENNReal.ofReal ((S 0 ω - opSampleDual T ω s) ^ 2) =
          ‖opSampleDual T ω s‖ₑ ^ (2 : ℝ) := by
        simp only [S, Finset.range_zero, Finset.sum_empty, zero_sub, neg_sq,
          ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [hS0] at h0
      exact h0.trans_lt ENNReal.ofReal_lt_top
    exact (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hΦ_meas.aestronglyMeasurable).2 hlt
  refine ⟨hΦ_lp, ?_⟩
  have hS_lp (N : ℕ) : MemLp (S N) 2 stdGaussPi := by
    have heq : S N = fun ω ↦ ∑ j ∈ Finset.range N,
        (∑ k ∈ Finset.range N, c k * ⟪gramSchmidtUnit v j, v k⟫_ℝ) * ω j :=
      funext fun ω ↦ opHermiteCoord_linearComb T c N ω
    rw [heq]; exact memLp_finset_sum_stdGaussPi N _
  have hbound (N : ℕ) :
      ∫ ω : ℕ → ℝ, (S N ω - opSampleDual T ω s) ^ 2 ∂stdGaussPi ≤ ‖TN N - T s‖ ^ 2 := by
    have h1 := hfatou N
    have hdiff_lp : MemLp (fun ω : ℕ → ℝ ↦ S N ω - opSampleDual T ω s) 2 stdGaussPi :=
      (hS_lp N).sub hΦ_lp
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1
  refine squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound ?_
  have hsub_lim : Tendsto (fun N : ℕ ↦ ‖TN N - T s‖ ^ 2) atTop (𝓝 (‖T s - T s‖ ^ 2)) :=
    (hT_lim.sub tendsto_const_nhds).norm.pow 2
  simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using hsub_lim

/-- **Centered Borel Gaussian probability measure on `StrongDual ℝ 𝓢(ℝ, ℝ)` associated to an `L²`
factorization operator `T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 volume`**, constructed as the pushforward of an
infinite i.i.d. standard Gaussian product measure through a continuous weighted `ℓ²` embedding
into `StrongDual ℝ 𝓢(ℝ, ℝ)`. -/
noncomputable def schwartzGaussianOfOp
    (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) : Measure (StrongDual ℝ 𝓢(ℝ, ℝ)) :=
  stdGaussPi.map (opSampleDual T)

/-- `schwartzGaussianOfOp T` is a Borel probability measure on `StrongDual ℝ 𝓢(ℝ, ℝ)`. -/
instance instIsProbabilityMeasureSchwartzGaussianOfOp
    (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    IsProbabilityMeasure (schwartzGaussianOfOp T) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_opSampleDual T).aemeasurable).2
    instIsProbStdGaussPi

/-- Every one-dimensional evaluation marginal of `schwartzGaussianOfOp T` is a centered real
Gaussian distribution with variance `‖T s‖₊ ^ 2`. -/
theorem schwartzGaussianOfOp_map_eval
    (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (s : 𝓢(ℝ, ℝ)) :
    (schwartzGaussianOfOp T).map (fun ω ↦ ω s) = gaussianReal 0 (‖T s‖₊ ^ 2) := by
  have heval_meas : Measurable (fun ω : StrongDual ℝ 𝓢(ℝ, ℝ) ↦ ω s) :=
    (continuous_eval_const s).measurable
  have _ : IsProbabilityMeasure ((schwartzGaussianOfOp T).map (fun ω ↦ ω s)) :=
    (Measure.isProbabilityMeasure_map_iff heval_meas.aemeasurable).2
      (instIsProbabilityMeasureSchwartzGaussianOfOp T)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, charFun_gaussianReal]
  have hmap : (schwartzGaussianOfOp T).map (fun ω ↦ ω s) =
      stdGaussPi.map (fun ω ↦ opSampleDual T ω s) := by
    rw [schwartzGaussianOfOp, Measure.map_map heval_meas (measurable_opSampleDual T)]
    rfl
  have hcomp_meas : Measurable (fun ω : ℕ → ℝ ↦ opSampleDual T ω s) :=
    heval_meas.comp (measurable_opSampleDual T)
  rw [hmap, integral_map hcomp_meas.aemeasurable (by fun_prop)]
  let v := fun j : ℕ ↦ T (TauCeti.hermiteSchwartzMap j)
  let c := fun k : ℕ ↦ SchwartzMap.realHermiteCoeffCLM k s
  let S : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, c k * opHermiteCoord T k ω
  let TN : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N ↦ ∑ k ∈ Finset.range N, c k • v k
  have hT_lim : Tendsto TN atTop (𝓝 (T s)) :=
    ((T.hasSum (SchwartzMap.hasSum_realHermite_expansion s)).congr_fun
      fun k ↦ (map_smul T (c k) (TauCeti.hermiteSchwartzMap k)).symm).tendsto_sum_nat
  have hlim1 : Tendsto (fun N : ℕ ↦
      ∫ ω : ℕ → ℝ, Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I) ∂stdGaussPi) atTop
      (𝓝 (∫ ω : ℕ → ℝ, Complex.exp (((t * opSampleDual T ω s : ℝ) : ℂ) * Complex.I)
        ∂stdGaussPi)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      have hSN : Measurable (S N) :=
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_opHermiteCoord T k)
      exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable.comp hSN).aestronglyMeasurable
    · intro N
      exact ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le
    · filter_upwards [opSampleDual_eval_ae_tendsto T s] with ω hω
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).continuousAt.tendsto.comp hω
  have hSN_eval (N : ℕ) :
      ∫ ω : ℕ → ℝ, Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I) ∂stdGaussPi =
        Complex.exp (-(((‖TN N‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    have hS_lin : S N = fun ω ↦ ∑ m ∈ Finset.range N,
        (∑ k ∈ Finset.range N, c k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) * ω m :=
      funext fun ω ↦ opHermiteCoord_linearComb T c N ω
    rw [hS_lin, integral_cexp_finset_sum_stdGaussPi, norm_sq_gramSchmidtUnit_sum]
  have hlim2 : Tendsto (fun N : ℕ ↦
      ∫ ω : ℕ → ℝ, Complex.exp (((t * S N ω : ℝ) : ℂ) * Complex.I) ∂stdGaussPi) atTop
      (𝓝 (Complex.exp (-(((‖T s‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)))) := by
    simp_rw [hSN_eval]
    have hcont_exp : Continuous fun r : ℝ ↦
        Complex.exp (-(((r : ℂ) * (t : ℂ) ^ 2) / 2)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.mul continuous_const).div_const 2).neg)
    exact hcont_exp.continuousAt.tendsto.comp (hT_lim.norm.pow 2)
  have heq := tendsto_nhds_unique hlim1 hlim2
  simpa only [Complex.ofReal_mul, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    NNReal.coe_pow, coe_nnNorm, mul_comm (t : ℂ) ((opSampleDual T _ s : ℝ) : ℂ)] using heq

/-- Characteristic functional of `schwartzGaussianOfOp T` evaluated at `s : 𝓢(ℝ, ℝ)`:
`∫ ω, Complex.exp (-Complex.I * (ω s : ℂ)) ∂(schwartzGaussianOfOp T) =
Complex.exp (-(1 / 2 : ℂ) * ((‖T s‖ ^ 2 : ℝ) : ℂ))`. -/
theorem schwartzGaussianOfOp_charFun
    (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (s : 𝓢(ℝ, ℝ)) :
    ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), Complex.exp (-Complex.I * (ω s : ℂ)) ∂(schwartzGaussianOfOp T) =
      Complex.exp (-(1 / 2 : ℂ) * ((‖T s‖ ^ 2 : ℝ) : ℂ)) := by
  have heval_meas : Measurable (fun ω : StrongDual ℝ 𝓢(ℝ, ℝ) ↦ ω s) :=
    (continuous_eval_const s).measurable
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmap := integral_map (μ := schwartzGaussianOfOp T) heval_meas.aemeasurable
    hcont.aestronglyMeasurable
  rw [schwartzGaussianOfOp_map_eval] at hmap
  rw [← hmap]
  have hcf := charFun_gaussianReal (μ := 0) (v := ‖T s‖₊ ^ 2) (-1)
  rw [charFun_apply_real] at hcf
  have hfun : (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (((-1 : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    funext x; congr 1; push_cast; ring
  rw [hfun, hcf]
  congr 1; simp; ring

/-- Every evaluation functional has zero mean under `schwartzGaussianOfOp T`. -/
theorem schwartzGaussianOfOp_mean
    (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (s : 𝓢(ℝ, ℝ)) :
    ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s ∂(schwartzGaussianOfOp T) = 0 := by
  have heval_meas : Measurable (fun ω : StrongDual ℝ 𝓢(ℝ, ℝ) ↦ ω s) :=
    (continuous_eval_const s).measurable
  have hmap := integral_map (μ := schwartzGaussianOfOp T) heval_meas.aemeasurable
    aestronglyMeasurable_id
  rw [schwartzGaussianOfOp_map_eval] at hmap
  simpa [integral_id_gaussianReal] using hmap.symm

/-- **Covariance identity for `schwartzGaussianOfOp T`**: for all `s₁, s₂ : 𝓢(ℝ, ℝ)`,
`∫ ω, ω s₁ * ω s₂ ∂(schwartzGaussianOfOp T) = inner ℝ (T s₁) (T s₂)`. -/
theorem schwartzGaussian_covariance_eq_inner
    (T : 𝓢(ℝ, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (s₁ s₂ : 𝓢(ℝ, ℝ)) :
    ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s₁ * ω s₂ ∂(schwartzGaussianOfOp T) = inner ℝ (T s₁) (T s₂) := by
  have hcont : Continuous fun ω : StrongDual ℝ 𝓢(ℝ, ℝ) ↦ ω s₁ * ω s₂ :=
    (continuous_eval_const s₁).mul (continuous_eval_const s₂)
  rw [schwartzGaussianOfOp,
    integral_map (measurable_opSampleDual T).aemeasurable hcont.aestronglyMeasurable]
  let v := fun j : ℕ ↦ T (TauCeti.hermiteSchwartzMap j)
  let c₁ := fun k : ℕ ↦ SchwartzMap.realHermiteCoeffCLM k s₁
  let c₂ := fun k : ℕ ↦ SchwartzMap.realHermiteCoeffCLM k s₂
  let S₁ : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, c₁ k * opHermiteCoord T k ω
  let S₂ : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, c₂ k * opHermiteCoord T k ω
  let T₁ : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N ↦ ∑ k ∈ Finset.range N, c₁ k • v k
  let T₂ : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N ↦ ∑ k ∈ Finset.range N, c₂ k • v k
  obtain ⟨hΦ₁_lp, hS₁_L2⟩ := opSampleDual_eval_L2_approx T s₁
  obtain ⟨hΦ₂_lp, hS₂_L2⟩ := opSampleDual_eval_L2_approx T s₂
  have hT₁_lim : Tendsto T₁ atTop (𝓝 (T s₁)) :=
    ((T.hasSum (SchwartzMap.hasSum_realHermite_expansion s₁)).congr_fun
      fun k ↦ (map_smul T (c₁ k) (TauCeti.hermiteSchwartzMap k)).symm).tendsto_sum_nat
  have hT₂_lim : Tendsto T₂ atTop (𝓝 (T s₂)) :=
    ((T.hasSum (SchwartzMap.hasSum_realHermite_expansion s₂)).congr_fun
      fun k ↦ (map_smul T (c₂ k) (TauCeti.hermiteSchwartzMap k)).symm).tendsto_sum_nat
  have hS_prod (N : ℕ) : ∫ ω : ℕ → ℝ, S₁ N ω * S₂ N ω ∂stdGaussPi = ⟪T₁ N, T₂ N⟫_ℝ := by
    have h1 : S₁ N = fun ω ↦ ∑ m ∈ Finset.range N,
        (∑ k ∈ Finset.range N, c₁ k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) * ω m :=
      funext fun ω ↦ opHermiteCoord_linearComb T c₁ N ω
    have h2 : S₂ N = fun ω ↦ ∑ m ∈ Finset.range N,
        (∑ k ∈ Finset.range N, c₂ k * ⟪gramSchmidtUnit v m, v k⟫_ℝ) * ω m :=
      funext fun ω ↦ opHermiteCoord_linearComb T c₂ N ω
    rw [h1, h2, integral_finset_sum_mul_stdGaussPi, inner_gramSchmidtUnit_sum]
  have hS_lp (s : 𝓢(ℝ, ℝ)) (N : ℕ) :
      MemLp (fun ω : ℕ → ℝ ↦
        ∑ k ∈ Finset.range N, SchwartzMap.realHermiteCoeffCLM k s * opHermiteCoord T k ω)
        2 stdGaussPi := by
    have heq : (fun ω : ℕ → ℝ ↦
        ∑ k ∈ Finset.range N, SchwartzMap.realHermiteCoeffCLM k s * opHermiteCoord T k ω) =
        fun ω ↦ ∑ m ∈ Finset.range N,
          (∑ k ∈ Finset.range N,
            SchwartzMap.realHermiteCoeffCLM k s * ⟪gramSchmidtUnit v m, v k⟫_ℝ) * ω m :=
      funext fun ω ↦ opHermiteCoord_linearComb T (fun k ↦ SchwartzMap.realHermiteCoeffCLM k s) N ω
    rw [heq]; exact memLp_finset_sum_stdGaussPi N _
  have hlim1 : Tendsto (fun N : ℕ ↦ ∫ ω : ℕ → ℝ, S₁ N ω * S₂ N ω ∂stdGaussPi) atTop
      (𝓝 (∫ ω : ℕ → ℝ, opSampleDual T ω s₁ * opSampleDual T ω s₂ ∂stdGaussPi)) := by
    let Y₁ : Lp ℝ 2 stdGaussPi := hΦ₁_lp.toLp _
    let Y₂ : Lp ℝ 2 stdGaussPi := hΦ₂_lp.toLp _
    let X₁ : ℕ → Lp ℝ 2 stdGaussPi := fun N ↦ (hS_lp s₁ N).toLp _
    let X₂ : ℕ → Lp ℝ 2 stdGaussPi := fun N ↦ (hS_lp s₂ N).toLp _
    have hX₁_lim : Tendsto X₁ atTop (𝓝 Y₁) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hS₁_L2.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with N hN
      rw [dist_eq_norm]
      have hsq : ‖X₁ N - Y₁‖ ^ 2 = ∫ ω : ℕ → ℝ, (S₁ N ω - opSampleDual T ω s₁) ^ 2 ∂stdGaussPi := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (X₁ N) Y₁, (hS_lp s₁ N).coeFn_toLp, hΦ₁_lp.coeFn_toLp]
          with ω hsub h1 h2
        rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply]
        dsimp only [X₁, Y₁, S₁, c₁]
        rw [h1, h2, sq]
      nlinarith [norm_nonneg (X₁ N - Y₁)]
    have hX₂_lim : Tendsto X₂ atTop (𝓝 Y₂) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hS₂_L2.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with N hN
      rw [dist_eq_norm]
      have hsq : ‖X₂ N - Y₂‖ ^ 2 = ∫ ω : ℕ → ℝ, (S₂ N ω - opSampleDual T ω s₂) ^ 2 ∂stdGaussPi := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (X₂ N) Y₂, (hS_lp s₂ N).coeFn_toLp, hΦ₂_lp.coeFn_toLp]
          with ω hsub h1 h2
        rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply]
        dsimp only [X₂, Y₂, S₂, c₂]
        rw [h1, h2, sq]
      nlinarith [norm_nonneg (X₂ N - Y₂)]
    have hinner_lim : Tendsto (fun N : ℕ ↦ ⟪X₁ N, X₂ N⟫_ℝ) atTop (𝓝 ⟪Y₁, Y₂⟫_ℝ) :=
      hX₁_lim.inner hX₂_lim
    have hX_eq (N : ℕ) : ⟪X₁ N, X₂ N⟫_ℝ = ∫ ω : ℕ → ℝ, S₁ N ω * S₂ N ω ∂stdGaussPi := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hS_lp s₁ N).coeFn_toLp, (hS_lp s₂ N).coeFn_toLp] with ω h1 h2
      rw [RCLike.inner_apply, conj_trivial]
      dsimp only [X₁, X₂, S₁, S₂, c₁, c₂]
      rw [h1, h2, mul_comm]
    have hY_eq :
        ⟪Y₁, Y₂⟫_ℝ = ∫ ω : ℕ → ℝ, opSampleDual T ω s₁ * opSampleDual T ω s₂ ∂stdGaussPi := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΦ₁_lp.coeFn_toLp, hΦ₂_lp.coeFn_toLp] with ω h1 h2
      rw [RCLike.inner_apply, conj_trivial]
      dsimp only [Y₁, Y₂]
      rw [h1, h2, mul_comm]
    simpa only [hX_eq, hY_eq] using hinner_lim
  have hlim2 : Tendsto (fun N : ℕ ↦ ∫ ω : ℕ → ℝ, S₁ N ω * S₂ N ω ∂stdGaussPi) atTop
      (𝓝 ⟪T s₁, T s₂⟫_ℝ) := by
    simp_rw [hS_prod]
    exact hT₁_lim.inner hT₂_lim
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Centered Borel Gaussian probability measure on `StrongDual ℝ 𝓢(ℝ, ℝ)` with covariance
operator `A`**: given any continuous symmetric nonnegative operator
`A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ)`, `schwartzGaussian A hsymm hpos` is a Borel probability
measure on `StrongDual ℝ 𝓢(ℝ, ℝ)` with mean `0` and covariance bilinear form `A`. -/
noncomputable def schwartzGaussian
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) : Measure (StrongDual ℝ 𝓢(ℝ, ℝ)) :=
  schwartzGaussianOfOp (SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos).choose

/-- `schwartzGaussian A hsymm hpos` is a Borel probability measure on `StrongDual ℝ 𝓢(ℝ, ℝ)`. -/
instance instIsProbabilityMeasureSchwartzGaussian
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) :
    IsProbabilityMeasure (schwartzGaussian A hsymm hpos) :=
  instIsProbabilityMeasureSchwartzGaussianOfOp _

/-- Every evaluation marginal of `schwartzGaussian A hsymm hpos` is
`gaussianReal 0 (Real.toNNReal (A s s))`. -/
theorem schwartzGaussian_map_eval
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) (s : 𝓢(ℝ, ℝ)) :
    (schwartzGaussian A hsymm hpos).map (fun ω ↦ ω s) = gaussianReal 0 (Real.toNNReal (A s s)) := by
  let T := (SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos).choose
  have hT := (SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos).choose_spec
  have hnorm : ‖T s‖₊ ^ 2 = Real.toNNReal (A s s) := by
    apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnNorm, Real.coe_toNNReal _ (hpos s), ← real_inner_self_eq_norm_sq,
      ← hT s s]
  simpa only [schwartzGaussian, T, hnorm] using schwartzGaussianOfOp_map_eval T s

/-- **Characteristic functional of `schwartzGaussian A hsymm hpos`**:
`∫ ω, Complex.exp (-Complex.I * (ω s : ℂ)) ∂(schwartzGaussian A hsymm hpos) =
Complex.exp (-(1 / 2 : ℂ) * (A s s : ℂ))`. -/
theorem schwartzGaussian_charFun
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) (s : 𝓢(ℝ, ℝ)) :
    ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), Complex.exp (-Complex.I * (ω s : ℂ))
      ∂(schwartzGaussian A hsymm hpos) = Complex.exp (-(1 / 2 : ℂ) * (A s s : ℂ)) := by
  let T := (SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos).choose
  have hT := (SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos).choose_spec
  have hnorm : ‖T s‖ ^ 2 = A s s := by rw [← real_inner_self_eq_norm_sq, ← hT s s]
  simpa only [schwartzGaussian, T, hnorm] using schwartzGaussianOfOp_charFun T s

/-- Every evaluation functional has zero mean under `schwartzGaussian A hsymm hpos`. -/
theorem schwartzGaussian_mean
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) (s : 𝓢(ℝ, ℝ)) :
    ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s ∂(schwartzGaussian A hsymm hpos) = 0 :=
  schwartzGaussianOfOp_mean _ s

/-- **Covariance identity for `schwartzGaussian A hsymm hpos`**: for all `s₁, s₂ : 𝓢(ℝ, ℝ)`,
`∫ ω, ω s₁ * ω s₂ ∂(schwartzGaussian A hsymm hpos) = A s₁ s₂`. -/
theorem schwartzGaussian_covariance
    (A : 𝓢(ℝ, ℝ) →L[ℝ] StrongDual ℝ 𝓢(ℝ, ℝ))
    (hsymm : ∀ s₁ s₂, A s₁ s₂ = A s₂ s₁)
    (hpos : ∀ s, 0 ≤ A s s) (s₁ s₂ : 𝓢(ℝ, ℝ)) :
    ∫ ω : StrongDual ℝ 𝓢(ℝ, ℝ), ω s₁ * ω s₂ ∂(schwartzGaussian A hsymm hpos) = A s₁ s₂ := by
  let T := (SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos).choose
  have hT := (SchwartzMap.exists_factorization_L2_of_symm_nonneg A hsymm hpos).choose_spec
  exact (schwartzGaussian_covariance_eq_inner T s₁ s₂).trans (hT s₁ s₂).symm

end GaussianConstruction

/-! ### Section 4: White-Noise Non-Vacuity Witness -/

section WhiteNoiseWitness

/-- Non-vacuity witness: the standard white-noise Gaussian measure on `StrongDual ℝ 𝓢(ℝ, ℝ)` has
standard normal marginal `gaussianReal 0 1` on the zeroth Hermite function
`TauCeti.hermiteSchwartzMap 0`. -/
theorem schwartzWhiteNoise_map_hermiteZero :
    (schwartzGaussian SchwartzMap.l2CovarianceOp SchwartzMap.l2CovarianceOp_symm
      SchwartzMap.l2CovarianceOp_nonneg).map (fun ω ↦ ω (TauCeti.hermiteSchwartzMap 0)) =
      gaussianReal 0 1 := by
  have h1 : SchwartzMap.l2CovarianceOp (TauCeti.hermiteSchwartzMap 0)
      (TauCeti.hermiteSchwartzMap 0) = 1 := by
    rw [SchwartzMap.l2CovarianceOp_apply]
    simpa [SchwartzMap.realHermiteCoeffCLM_apply] using
      SchwartzMap.realHermiteCoeffCLM_hermiteSchwartzMap 0 0
  have hmap := schwartzGaussian_map_eval SchwartzMap.l2CovarianceOp SchwartzMap.l2CovarianceOp_symm
    SchwartzMap.l2CovarianceOp_nonneg (TauCeti.hermiteSchwartzMap 0)
  simpa only [h1, Real.toNNReal_one] using hmap

/-- Non-vacuity witness: the white-noise Gaussian measure on `StrongDual ℝ 𝓢(ℝ, ℝ)` is
nondegenerate (distinct from the Dirac mass at `0`). -/
theorem schwartzWhiteNoise_ne_dirac_zero :
    schwartzGaussian SchwartzMap.l2CovarianceOp SchwartzMap.l2CovarianceOp_symm
      SchwartzMap.l2CovarianceOp_nonneg ≠ Measure.dirac 0 := by
  intro h
  have hcov := schwartzGaussian_covariance SchwartzMap.l2CovarianceOp
    SchwartzMap.l2CovarianceOp_symm SchwartzMap.l2CovarianceOp_nonneg
    (TauCeti.hermiteSchwartzMap 0) (TauCeti.hermiteSchwartzMap 0)
  rw [h, integral_dirac] at hcov
  have h1 : SchwartzMap.l2CovarianceOp (TauCeti.hermiteSchwartzMap 0)
      (TauCeti.hermiteSchwartzMap 0) = 1 := by
    rw [SchwartzMap.l2CovarianceOp_apply]
    simpa [SchwartzMap.realHermiteCoeffCLM_apply] using
      SchwartzMap.realHermiteCoeffCLM_hermiteSchwartzMap 0 0
  simp [h1] at hcov

end WhiteNoiseWitness

end ProbabilityTheory
