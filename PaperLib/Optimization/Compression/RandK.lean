/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Rand-K Random Coordinate Sparsification Compressor

Reusable theory of the unbiased Rand-$K$ random coordinate sparsification compressor on finite
real Euclidean spaces `EuclideanSpace ℝ ι`:

- Uniform probability mass function `Optimization.randKPMF` and induced probability measure
  `Optimization.randKMeasure` on $k$-element subsets `S ∈ Finset.univ.powersetCard k` of a finite
  coordinate index type `ι` with `k ≤ Fintype.card ι`.
- Scaled coordinate projection operator `Optimization.randKApply` sending $u$ to
  $(d / k) \sum_{j \in S} u_j e_j$ (where $d = \mathrm{card}(\iota)$), together with its
  linearity and joint strong measurability API.
- Unbiasedness $\int C_K(S, u)\,d\mu_K(S) = u$ (`Optimization.integral_randKApply`), exact
  relative compression error variance
  $\int \|C_K(S, u) - u\|^2\,d\mu_K(S) = (d / k - 1)\|u\|^2$
  (`Optimization.integral_norm_randKApply_sub_sq`), and `Optimization.IsUnbiasedCompressor`
  certification (`Optimization.isUnbiasedCompressor_randK`) for `1 ≤ k ≤ d`.
- Compression ratio `Optimization.randKRatio` ($\delta = k / d$), identity
  $\delta \alpha = 1 - \delta$, and inverse-variance bound $\delta \le 1 / \alpha$
  when $1 \le k < d$ (`Optimization.randKRatio_le_inv_variance`).
- Nontrivial positive witness on `Fin 4` with `k = 2`
  (`Optimization.exists_nontrivial_randK_witness`) and sharpness / unscaled-bias counterexamples
  (`Optimization.not_isUnbiasedCompressor_randK_of_lt`,
  `Optimization.not_isUnbiasedCompressor_unscaled_randK`).

## Main declarations

- **Rand-K sampling distribution & measure**: `Optimization.randKPMF`,
  `Optimization.randKPMF_def`, `Optimization.randKPMF_apply_of_mem`,
  `Optimization.randKPMF_apply_of_notMem`, `Optimization.randKMeasure`,
  `Optimization.randKMeasure_def`, `Optimization.instIsProbabilityMeasureRandKMeasure`,
  `Optimization.integral_randKMeasure`.
- **Rand-K operator & measurability**: `Optimization.randKApply`, `Optimization.randKApply_def`,
  `Optimization.randKApply_apply`, `Optimization.randKApply_zero_vec`,
  `Optimization.randKApply_add`, `Optimization.randKApply_smul`,
  `Optimization.stronglyMeasurable_randKApply`,
  `Optimization.stronglyMeasurable_uncurry_randKApply`.
- **Unbiasedness & exact variance**: `Optimization.integral_randKApply`,
  `Optimization.integral_norm_randKApply_sub_sq`, `Optimization.isUnbiasedCompressor_randK`.
- **Compression ratio & inverse-variance bound**: `Optimization.randKRatio`,
  `Optimization.randKRatio_def`, `Optimization.randKRatio_mem_Ioc`,
  `Optimization.randKRatio_mul_variance_eq`, `Optimization.randKRatio_le_inv_variance`.
- **Witnesses**: `Optimization.exists_nontrivial_randK_witness`,
  `Optimization.not_isUnbiasedCompressor_randK_of_lt`,
  `Optimization.not_isUnbiasedCompressor_unscaled_randK`.

## References

* Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov, *Effective Method with Compression for
  Distributed and Federated Cocoercive Variational Inequalities*, arXiv:2412.14935 (2024)
  (source licensed under CC BY 4.0).
-/

open MeasureTheory
open scoped ENNReal

namespace Optimization

/-! ### Rand-K uniform subset PMF and measure -/

section RandKMeasure

/-- Uniform probability mass function on $k$-element subsets of a finite index type `ι`
with `k ≤ Fintype.card ι`. -/
@[expose] public noncomputable def randKPMF (ι : Type*) [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) : PMF (Finset ι) :=
  PMF.ofFinset
    (fun S ↦ if S ∈ (Finset.univ : Finset ι).powersetCard k then
      (((Finset.univ : Finset ι).powersetCard k).card : ℝ≥0∞)⁻¹ else 0)
    ((Finset.univ : Finset ι).powersetCard k)
    (by
      have hsum :
          ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
              (if S ∈ (Finset.univ : Finset ι).powersetCard k then
                (((Finset.univ : Finset ι).powersetCard k).card : ℝ≥0∞)⁻¹ else 0) =
            ∑ _ ∈ (Finset.univ : Finset ι).powersetCard k,
              (((Finset.univ : Finset ι).powersetCard k).card : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun _ hS ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hS)
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hcard_pos : 0 < ((Finset.univ : Finset ι).powersetCard k).card := by
        rw [Finset.card_powersetCard, Finset.card_univ]
        exact Nat.choose_pos hk
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ hS ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hS h))

/-- Definitional evaluation of `Optimization.randKPMF`. -/
public theorem randKPMF_def (ι : Type*) [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) (S : Finset ι) :
    randKPMF ι hk S =
      if S ∈ (Finset.univ : Finset ι).powersetCard k then
        (((Finset.univ : Finset ι).powersetCard k).card : ℝ≥0∞)⁻¹
      else 0 :=
  rfl

/-- Evaluation of `Optimization.randKPMF` on a $k$-element subset. -/
@[simp, grind =]
public theorem randKPMF_apply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) {S : Finset ι}
    (hS : S ∈ (Finset.univ : Finset ι).powersetCard k) :
    randKPMF ι hk S = ((Nat.choose (Fintype.card ι) k : ℝ≥0∞))⁻¹ := by
  rw [randKPMF_def, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hS),
    Finset.card_powersetCard, Finset.card_univ]

/-- Evaluation of `Optimization.randKPMF` outside the $k$-element subsets. -/
@[simp, grind =]
public theorem randKPMF_apply_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) {S : Finset ι}
    (hS : S ∉ (Finset.univ : Finset ι).powersetCard k) :
    randKPMF ι hk S = 0 := by
  rw [randKPMF_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hS h)]

/-- Uniform probability measure on `Finset ι` supported on $k$-element subsets, induced by
`Optimization.randKPMF`. -/
@[expose] public noncomputable def randKMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) : Measure (Finset ι) :=
  (randKPMF ι hk).toMeasure

/-- Definitional unfolding of `Optimization.randKMeasure`. -/
public theorem randKMeasure_def (ι : Type*) [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    randKMeasure ι hk = (randKPMF ι hk).toMeasure :=
  rfl

/-- `Optimization.randKMeasure` is a probability measure on `Finset ι`. -/
public instance instIsProbabilityMeasureRandKMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsProbabilityMeasure (randKMeasure ι hk) := by
  rw [randKMeasure_def]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Integration against `Optimization.randKMeasure` averages over all $k$-element subsets of
`Finset.univ`. -/
public theorem integral_randKMeasure {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k : ℕ} (hk : k ≤ Fintype.card ι) (f : Finset ι → E) :
    ∫ S, f S ∂(randKMeasure ι hk) =
      ((Nat.choose (Fintype.card ι) k : ℝ))⁻¹ • ∑ S ∈ Finset.univ.powersetCard k, f S := by
  rw [randKMeasure_def, PMF.integral_eq_sum, Finset.smul_sum,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard k))]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [randKPMF_apply_of_mem hk hS, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · intro S _ hS
    rw [randKPMF_apply_of_notMem hk hS, ENNReal.toReal_zero, zero_smul]

end RandKMeasure

/-! ### Rand-K coordinate sparsification operator -/

section RandKOperator

/-- Rand-$K$ random coordinate sparsification operator on `EuclideanSpace ℝ ι`, retaining
coordinates in `S` scaled by `Fintype.card ι / k`. -/
@[expose] public noncomputable def randKApply (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (S : Finset ι) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ if j ∈ S then ((Fintype.card ι : ℝ) / (k : ℝ)) * u j else 0

/-- Definitional unfolding of `Optimization.randKApply`. -/
public theorem randKApply_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (S : Finset ι) (u : EuclideanSpace ℝ ι) :
    randKApply ι k S u =
      WithLp.toLp 2 fun j ↦ if j ∈ S then ((Fintype.card ι : ℝ) / (k : ℝ)) * u j else 0 :=
  rfl

/-- Coordinatewise evaluation of `Optimization.randKApply`. -/
@[simp, grind =]
public theorem randKApply_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (S : Finset ι) (u : EuclideanSpace ℝ ι) (j : ι) :
    randKApply ι k S u j = if j ∈ S then ((Fintype.card ι : ℝ) / (k : ℝ)) * u j else 0 :=
  rfl

/-- Evaluating `Optimization.randKApply` at the zero vector yields zero. -/
@[simp, grind =]
public theorem randKApply_zero_vec {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (S : Finset ι) :
    randKApply ι k S 0 = 0 := by
  ext j
  simp

/-- Additivity of `Optimization.randKApply` in the input vector. -/
public theorem randKApply_add {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (S : Finset ι) (u v : EuclideanSpace ℝ ι) :
    randKApply ι k S (u + v) = randKApply ι k S u + randKApply ι k S v := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj, mul_add]

/-- Scalar homogeneity of `Optimization.randKApply` in the input vector. -/
public theorem randKApply_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (S : Finset ι) (c : ℝ) (u : EuclideanSpace ℝ ι) :
    randKApply ι k S (c • u) = c • randKApply ι k S u := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]
  ring

/-- For every fixed vector `u`, `fun S ↦ randKApply ι k S u` is strongly measurable on
`Finset ι`. -/
public theorem stronglyMeasurable_randKApply (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : EuclideanSpace ℝ ι) :
    StronglyMeasurable (fun S : Finset ι ↦ randKApply ι k S u) :=
  StronglyMeasurable.of_discrete

/-- The uncurried Rand-$K$ map `Finset ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is
jointly strongly measurable. -/
public theorem stronglyMeasurable_uncurry_randKApply (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k : ℕ) :
    StronglyMeasurable (Function.uncurry (randKApply ι k)) := by
  refine stronglyMeasurable_uncurry_of_countable fun S ↦ ?_
  have hcont : Continuous (fun u : EuclideanSpace ℝ ι ↦ randKApply ι k S u) := by
    refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    have hcoord : Continuous (fun u : EuclideanSpace ℝ ι ↦ u j) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j)
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      exact continuous_const.mul hcoord
    · simp only [hj, ↓reduceIte]
      exact continuous_const
  exact hcont.stronglyMeasurable

end RandKOperator

/-! ### Unbiasedness and exact relative variance of Rand-K -/

private lemma card_filter_mem_powersetCard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk_pos : 1 ≤ k) (j : ι) :
    ((Finset.univ.powersetCard k).filter (fun S : Finset ι ↦ j ∈ S)).card =
      Nat.choose (Fintype.card ι - 1) (k - 1) := by
  have hfilt :
      (Finset.univ.powersetCard k).filter (fun S : Finset ι ↦ j ∈ S) =
        (Finset.univ.powersetCard k).filter ({j} ⊆ ·) := by
    ext S
    simp [Finset.singleton_subset_iff]
  rw [hfilt, Finset.card_filter_powersetCard_subset {j} Finset.univ k (Finset.subset_univ _)
    (by simpa using hk_pos), Finset.card_univ, Finset.card_singleton]

private lemma choose_pred_div_choose_eq {d k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ d) :
    (Nat.choose (d - 1) (k - 1) : ℝ) / (Nat.choose d k : ℝ) = (k : ℝ) / (d : ℝ) := by
  have hd_pos : 1 ≤ d := hk_pos.trans hk
  have hnat : d * Nat.choose (d - 1) (k - 1) = Nat.choose d k * k := by
    have h := Nat.add_one_mul_choose_eq (d - 1) (k - 1)
    rwa [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hk_pos] at h
  have hcast : (d : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ) =
      (Nat.choose d k : ℝ) * (k : ℝ) := by
    exact_mod_cast hnat
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Nat.choose d k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  exact (div_eq_div_iff hN_ne hd_ne).mpr (by linarith)

private lemma sum_euclideanSpace_apply {α ι : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι) (j : ι) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  change (PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : ι ↦ ℝ) j) (∑ a ∈ s, f a) = _
  rw [map_sum]
  rfl

section UnbiasedVariance

/-- Expectation identity for Rand-$K$: when `1 ≤ k ≤ Fintype.card ι`,
$\int C_K(S, u)\,d\mu_K(S) = u$. -/
public theorem integral_randKApply {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι) :
    ∫ S, randKApply ι k S u ∂(randKMeasure ι hk) = u := by
  rw [integral_randKMeasure hk]
  ext j
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [PiLp.smul_apply, smul_eq_mul, sum_euclideanSpace_apply]
  simp_rw [randKApply_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_mem_powersetCard hk_pos j]
  have hratio := choose_pred_div_choose_eq hk_pos hk
  calc
    ((Nat.choose (Fintype.card ι) k : ℝ))⁻¹ *
        ((Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ) *
          (((Fintype.card ι : ℝ) / (k : ℝ)) * u j))
      = ((Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ) /
          (Nat.choose (Fintype.card ι) k : ℝ)) *
          (((Fintype.card ι : ℝ) / (k : ℝ)) * u j) := by ring
    _ = ((k : ℝ) / (Fintype.card ι : ℝ)) * (((Fintype.card ι : ℝ) / (k : ℝ)) * u j) := by
        rw [hratio]
    _ = u j := by
        field_simp [hk_ne, hd_ne]

/-- Exact relative variance identity for Rand-$K$: when `1 ≤ k ≤ Fintype.card ι`,
$\int \|C_K(S, u) - u\|^2\,d\mu_K(S) = (d / k - 1)\|u\|^2$. -/
public theorem integral_norm_randKApply_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι) :
    ∫ S, ‖randKApply ι k S u - u‖ ^ 2 ∂(randKMeasure ι hk) =
      ((Fintype.card ι : ℝ) / (k : ℝ) - 1) * ‖u‖ ^ 2 := by
  rw [integral_randKMeasure hk, smul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (Nat.choose (Fintype.card ι) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hratio := choose_pred_div_choose_eq hk_pos hk
  have hN1 : (Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ) =
      (Nat.choose (Fintype.card ι) k : ℝ) * ((k : ℝ) / (Fintype.card ι : ℝ)) := by
    rw [← hratio]
    field_simp [hN_ne]
  have hexpand : ∀ S : Finset ι,
      ‖randKApply ι k S u - u‖ ^ 2 =
        ∑ j : ι,
          (if j ∈ S then (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 else (u j) ^ 2) := by
    intro S
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply, randKApply_apply]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      ring
    · simp only [hj, ↓reduceIte, zero_sub, neg_sq]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hj_term : ∀ j : ι,
      ∑ S ∈ Finset.univ.powersetCard k,
          (if j ∈ S then (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 else (u j) ^ 2) =
        (Nat.choose (Fintype.card ι) k : ℝ) *
          (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * (u j) ^ 2) := by
    intro j
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard k) (fun S ↦ j ∈ S)]
    have hsum1 :
        ∑ S ∈ (Finset.univ.powersetCard k).filter (fun S ↦ j ∈ S),
            (if j ∈ S then (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 else (u j) ^ 2) =
          (Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ) *
            (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 := by
      have hcongr :
          ∑ S ∈ (Finset.univ.powersetCard k).filter (fun S ↦ j ∈ S),
              (if j ∈ S then (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 else (u j) ^ 2) =
            ∑ _ ∈ (Finset.univ.powersetCard k).filter (fun S ↦ j ∈ S),
              (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 :=
        Finset.sum_congr rfl fun S hS ↦
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (Finset.mem_filter.mp hS).2)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_mem_powersetCard hk_pos j]
    have hnot_card :
        (((Finset.univ.powersetCard k).filter (fun S ↦ ¬ j ∈ S)).card : ℝ) =
          (Nat.choose (Fintype.card ι) k : ℝ) -
            (Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ) := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.powersetCard k) (fun S ↦ j ∈ S)
      rw [card_filter_mem_powersetCard hk_pos j, Finset.card_powersetCard,
        Finset.card_univ] at hsplit
      have hcast :
          (Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ) +
              (((Finset.univ.powersetCard k).filter (fun S ↦ ¬ j ∈ S)).card : ℝ) =
            (Nat.choose (Fintype.card ι) k : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have hsum2 :
        ∑ S ∈ (Finset.univ.powersetCard k).filter (fun S ↦ ¬ j ∈ S),
            (if j ∈ S then (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 else (u j) ^ 2) =
          ((Nat.choose (Fintype.card ι) k : ℝ) -
            (Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ)) * (u j) ^ 2 := by
      have hcongr :
          ∑ S ∈ (Finset.univ.powersetCard k).filter (fun S ↦ ¬ j ∈ S),
              (if j ∈ S then (((Fintype.card ι : ℝ) / (k : ℝ) - 1) * u j) ^ 2 else (u j) ^ 2) =
            ∑ _ ∈ (Finset.univ.powersetCard k).filter (fun S ↦ ¬ j ∈ S), (u j) ^ 2 :=
        Finset.sum_congr rfl fun S hS ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hS).2 h)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hnot_card]
    rw [hsum1, hsum2, hN1]
    field_simp [hk_ne, hd_ne]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hj_term j, ← Finset.mul_sum, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  field_simp [hN_ne]

/-- Rand-$K$ coordinate sparsification is an unbiased compressor on `EuclideanSpace ℝ ι`
with variance parameter $\alpha = d / k - 1$ whenever `1 ≤ k ≤ Fintype.card ι`. -/
public theorem isUnbiasedCompressor_randK {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsUnbiasedCompressor (randKApply ι k) (randKMeasure ι hk)
      ((Fintype.card ι : ℝ) / (k : ℝ) - 1) := by
  rw [isUnbiasedCompressor_iff]
  refine ⟨fun _ ↦ MemLp.of_discrete, fun u ↦ integral_randKApply hk_pos hk u, fun u ↦ ?_⟩
  rw [integral_norm_randKApply_sub_sq hk_pos hk u]

end UnbiasedVariance

/-! ### Compression fraction and inverse-variance bound -/

section RandKRatio

/-- Compression fraction $\delta = k / d$ of Rand-$K$ on `EuclideanSpace ℝ ι`. -/
@[expose] public noncomputable def randKRatio (ι : Type*) [Fintype ι] (k : ℕ) : ℝ :=
  (k : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `Optimization.randKRatio`. -/
public theorem randKRatio_def (ι : Type*) [Fintype ι] (k : ℕ) :
    randKRatio ι k = (k : ℝ) / (Fintype.card ι : ℝ) :=
  rfl

/-- For `1 ≤ k ≤ Fintype.card ι`, the Rand-$K$ compression fraction lies in `(0, 1]`. -/
public theorem randKRatio_mem_Ioc {ι : Type*} [Fintype ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    randKRatio ι k ∈ Set.Ioc (0 : ℝ) 1 := by
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hd_real_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (hk_pos.trans hk)
  refine ⟨div_pos hk_real_pos hd_real_pos, (div_le_one hd_real_pos).mpr ?_⟩
  exact_mod_cast hk

/-- For `1 ≤ k` and `1 ≤ Fintype.card ι`, exact product identity linking the Rand-$K$
compression fraction $\delta = k / d$ and variance parameter $\alpha = d / k - 1$:
$\delta \alpha = 1 - \delta$. -/
public theorem randKRatio_mul_variance_eq {ι : Type*} [Fintype ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hd_pos : 1 ≤ Fintype.card ι) :
    randKRatio ι k * ((Fintype.card ι : ℝ) / (k : ℝ) - 1) = 1 - randKRatio ι k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [randKRatio_def]
  field_simp [hk_ne, hd_ne]

/-- Whenever `1 ≤ k < Fintype.card ι`, the Rand-$K$ compression fraction satisfies
$\delta \le 1 / \alpha$, where $\alpha = d / k - 1 > 0$. -/
public theorem randKRatio_le_inv_variance {ι : Type*} [Fintype ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k < Fintype.card ι) :
    randKRatio ι k ≤ 1 / ((Fintype.card ι : ℝ) / (k : ℝ) - 1) := by
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hlt_real : (k : ℝ) < Fintype.card ι := by exact_mod_cast hk
  have hα_pos : 0 < (Fintype.card ι : ℝ) / (k : ℝ) - 1 := by
    linarith [(one_lt_div hk_real_pos).mpr hlt_real]
  have hδ_pos : 0 < randKRatio ι k := (randKRatio_mem_Ioc hk_pos hk.le).1
  refine (le_div_iff₀ hα_pos).mpr ?_
  rw [randKRatio_mul_variance_eq hk_pos (hk_pos.trans hk.le)]
  linarith

end RandKRatio

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Nontrivial positive witness for Rand-$K$ compression on `EuclideanSpace ℝ (Fin 4)` with
`k = 2`: `randKApply (Fin 4) 2` is a jointly strongly measurable unbiased $1$-compressor under
`randKMeasure`, attains exact error variance `‖u‖ ^ 2` on a nonzero vector, and has compression
fraction $\delta = 1 / 2 \le 1 / \alpha$. -/
public theorem exists_nontrivial_randK_witness :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (k : ℕ)
      (hk : k ≤ Fintype.card ι) (u : EuclideanSpace ℝ ι),
      1 ≤ k ∧ k < Fintype.card ι ∧ u ≠ 0 ∧
        IsUnbiasedCompressor (randKApply ι k) (randKMeasure ι hk) 1 ∧
        StronglyMeasurable (Function.uncurry (randKApply ι k)) ∧
        (∫ S, ‖randKApply ι k S u - u‖ ^ 2 ∂(randKMeasure ι hk) = ‖u‖ ^ 2) ∧
        randKRatio ι k = (2⁻¹ : ℝ) ∧
        randKRatio ι k ≤ 1 / ((Fintype.card ι : ℝ) / (k : ℝ) - 1) := by
  have hk_pos : (1 : ℕ) ≤ 2 := by decide
  have hk_lt : 2 < Fintype.card (Fin 4) := by norm_num
  have hk : 2 ≤ Fintype.card (Fin 4) := hk_lt.le
  let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ = 0 := by rw [h0, norm_zero]
    linarith [hu_norm, hnorm0]
  have hα_eq : (Fintype.card (Fin 4) : ℝ) / ((2 : ℕ) : ℝ) - 1 = 1 := by
    norm_num
  have hC : IsUnbiasedCompressor (randKApply (Fin 4) 2) (randKMeasure (Fin 4) hk) 1 := by
    rw [← hα_eq]
    exact isUnbiasedCompressor_randK hk_pos hk
  have hvar :
      ∫ S, ‖randKApply (Fin 4) 2 S u - u‖ ^ 2 ∂(randKMeasure (Fin 4) hk) = ‖u‖ ^ 2 := by
    rw [integral_norm_randKApply_sub_sq hk_pos hk u, hα_eq, one_mul]
  have hratio : randKRatio (Fin 4) 2 = (2⁻¹ : ℝ) := by
    rw [randKRatio_def]
    norm_num
  exact ⟨Fin 4, inferInstance, inferInstance, 2, hk, u, hk_pos, hk_lt, hu_ne, hC,
    stronglyMeasurable_uncurry_randKApply (Fin 4) 2, hvar, hratio,
    randKRatio_le_inv_variance hk_pos hk_lt⟩

/-- Sharpness of the Rand-$K$ variance parameter $\alpha = d / k - 1$: on any nonempty finite
coordinate index type `ι` with `1 ≤ k ≤ Fintype.card ι`, Rand-$K$ fails
`Optimization.IsUnbiasedCompressor` for every $\alpha < d / k - 1$. -/
public theorem not_isUnbiasedCompressor_randK_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) {α : ℝ}
    (hα : α < (Fintype.card ι : ℝ) / (k : ℝ) - 1) :
    ¬ IsUnbiasedCompressor (randKApply ι k) (randKMeasure ι hk) α := by
  intro hC
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ ι := EuclideanSpace.single j₀ 1
  have hnorm_pos : 0 < ‖u‖ ^ 2 := by simp [u]
  have hle := hC.integral_norm_sub_sq_le u
  rw [integral_norm_randKApply_sub_sq hk_pos hk] at hle
  linarith [mul_lt_mul_of_pos_right hα hnorm_pos]

/-- Necessity of the $d / k$ rescaling factor: whenever `k < Fintype.card ι`, dropping the
$(d / k)$ factor from Rand-$K$ produces a biased coordinate projection that violates
`Optimization.IsUnbiasedCompressor` for every variance parameter $\alpha \in \mathbb{R}$. -/
public theorem not_isUnbiasedCompressor_unscaled_randK {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : k < Fintype.card ι) (α : ℝ) :
    ¬ IsUnbiasedCompressor
      (fun (S : Finset ι) (u : EuclideanSpace ℝ ι) ↦
        WithLp.toLp 2 fun j ↦ if j ∈ S then u j else 0)
      (randKMeasure ι hk.le) α := by
  intro hC
  have hd_pos : 0 < Fintype.card ι := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hd_pos
  let u : EuclideanSpace ℝ ι := EuclideanSpace.single j₀ 1
  have hint := hC.integral_eq u
  rw [integral_randKMeasure hk.le] at hint
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v j₀) hint
  have hproj :
      (∑ S ∈ Finset.univ.powersetCard k,
          (WithLp.toLp 2 fun j ↦ if j ∈ S then u j else (0 : ℝ))) j₀ =
        ∑ S ∈ Finset.univ.powersetCard k, (if j₀ ∈ S then (1 : ℝ) else 0) := by
    rw [sum_euclideanSpace_apply (Finset.univ.powersetCard k)
      (fun S : Finset ι ↦ (WithLp.toLp 2 fun j ↦ if j ∈ S then u j else (0 : ℝ))) j₀]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change (if j₀ ∈ S then u j₀ else (0 : ℝ)) = _
    have hu_j0 : u j₀ = 1 := by simp [u]
    simp [hu_j0]
  rw [PiLp.smul_apply, smul_eq_mul, hproj] at hcoord
  have hu_j0 : u j₀ = 1 := by simp [u]
  rw [hu_j0] at hcoord
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero :
        ∑ S ∈ Finset.univ.powersetCard 0, (if j₀ ∈ S then (1 : ℝ) else 0) = 0 := by
      simp
    rw [hzero, mul_zero] at hcoord
    norm_num at hcoord
  · have hsum_filt :
        ∑ S ∈ Finset.univ.powersetCard k, (if j₀ ∈ S then (1 : ℝ) else 0) =
          (Nat.choose (Fintype.card ι - 1) (k - 1) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_filter_mem_powersetCard hk_pos j₀, mul_one]
    rw [hsum_filt, ← div_eq_inv_mul, choose_pred_div_choose_eq hk_pos hk.le] at hcoord
    have hk_lt_real : (k : ℝ) < Fintype.card ι := by exact_mod_cast hk
    have hd_real_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd_pos
    have hlt_one : (k : ℝ) / (Fintype.card ι : ℝ) < 1 := (div_lt_one hd_real_pos).mpr hk_lt_real
    linarith

end Witnesses

end Optimization
