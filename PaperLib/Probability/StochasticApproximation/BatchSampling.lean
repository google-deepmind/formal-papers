module

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Sym.Card

/-!
# Finite-Population Mini-Batch Sampling Schemes: Ordered Tuples, Multisets, and Variance Ordering

This module develops finite-population uniform mini-batch sampling with replacement—both via
ordered `b`-tuples `Fin b → α` (`Fintype.piFinset (fun _ : Fin b ↦ S)`) and via unordered
`b`-multisets `Sym α b` (`S.sym b`)—and compares their exact variances against uniform sampling
without replacement (`S.powersetCard b`) from
`PaperLib.Probability.StochasticApproximation.VarianceReduction`:

1. **Ordered-tuple mini-batch sampling (`Fin b → α`)**: empirical average
   `ProbabilityTheory.tupleMiniBatchAvg`, algebraic API, exact unbiasedness
   (`ProbabilityTheory.tupleMiniBatchAvg_piFinset_eq`), and exact variance
   `(b : ℝ)⁻¹ * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2)`
   (`ProbabilityTheory.inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq`).
2. **Unordered multiset mini-batch sampling (`Sym α b`)**: empirical average
   `ProbabilityTheory.symMiniBatchAvg`, algebraic API, exact unbiasedness
   (`ProbabilityTheory.symMiniBatchAvg_sym_eq`), and exact variance
   `((#S + b : ℝ) / ((#S + 1 : ℝ) * b)) * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2)`
   (`ProbabilityTheory.inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq`).
3. **Variance comparison across all three schemes**: non-strict ordering
   `Var_without ≤ Var_tuple ≤ Var_sym` for `1 ≤ b ≤ #S` and strict ordering
   `Var_without < Var_tuple < Var_sym` for `2 ≤ b ≤ #S` and non-constant `v` on `S` (while at
   `b = 1` all three variances equal the population variance).
4. **Bochner integral bridges under `ProbabilityTheory.uniformOn`**: probability-measure instances,
   expectation identities, variance identities, and variance orderings under `uniformOn` on
   `S.powersetCard b`, `Fintype.piFinset (fun _ : Fin b ↦ S)`, and `S.sym b`.
5. **Nontrivial witness on `EuclideanSpace ℝ (Fin 2)`**: non-collinear three-point population with
   `#S = 3` and `b = 2` achieving exact variances `1 < 2 < 5 / 2`.

## Main declarations

* `ProbabilityTheory.tupleMiniBatchAvg`, `ProbabilityTheory.tupleMiniBatchAvg_def`,
  `ProbabilityTheory.tupleMiniBatchAvg_zero_batch`, `ProbabilityTheory.tupleMiniBatchAvg_zero`,
  `ProbabilityTheory.tupleMiniBatchAvg_const`, `ProbabilityTheory.tupleMiniBatchAvg_add`,
  `ProbabilityTheory.tupleMiniBatchAvg_sub`, `ProbabilityTheory.tupleMiniBatchAvg_smul`,
  `ProbabilityTheory.tupleMiniBatchAvg_piFinset_eq`,
  `ProbabilityTheory.inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq`.
* `ProbabilityTheory.symMiniBatchAvg`, `ProbabilityTheory.symMiniBatchAvg_def`,
  `ProbabilityTheory.symMiniBatchAvg_zero_batch`, `ProbabilityTheory.symMiniBatchAvg_zero`,
  `ProbabilityTheory.symMiniBatchAvg_const`, `ProbabilityTheory.symMiniBatchAvg_add`,
  `ProbabilityTheory.symMiniBatchAvg_sub`, `ProbabilityTheory.symMiniBatchAvg_smul`,
  `ProbabilityTheory.symMiniBatchAvg_replicate`, `ProbabilityTheory.symMiniBatchAvg_sym_eq`,
  `ProbabilityTheory.inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq`.
* `ProbabilityTheory.powersetCard_var_le_tuple_var`,
  `ProbabilityTheory.tuple_var_le_sym_var`, `ProbabilityTheory.powersetCard_var_le_sym_var`,
  `ProbabilityTheory.powersetCard_var_lt_tuple_var`,
  `ProbabilityTheory.tuple_var_lt_sym_var`, `ProbabilityTheory.powersetCard_var_lt_sym_var`.
* `ProbabilityTheory.isProbabilityMeasure_uniformOn_finset`,
  `ProbabilityTheory.integral_uniformOn_finset`,
  `ProbabilityTheory.isProbabilityMeasure_uniformOn_powersetCard`,
  `ProbabilityTheory.integral_uniformOn_powersetCard_miniBatchAvg`,
  `ProbabilityTheory.integral_uniformOn_powersetCard_norm_sub_sq`,
  `ProbabilityTheory.integral_uniformOn_powersetCard_norm_sub_sq_le`,
  `ProbabilityTheory.isProbabilityMeasure_uniformOn_piFinset`,
  `ProbabilityTheory.integral_uniformOn_piFinset_tupleMiniBatchAvg`,
  `ProbabilityTheory.integral_uniformOn_piFinset_norm_sub_sq`,
  `ProbabilityTheory.isProbabilityMeasure_uniformOn_sym`,
  `ProbabilityTheory.integral_uniformOn_sym_symMiniBatchAvg`,
  `ProbabilityTheory.integral_uniformOn_sym_norm_sub_sq`,
  `ProbabilityTheory.integral_uniformOn_powersetCard_var_le_piFinset`,
  `ProbabilityTheory.integral_uniformOn_piFinset_var_le_sym`,
  `ProbabilityTheory.integral_uniformOn_powersetCard_var_lt_piFinset`,
  `ProbabilityTheory.integral_uniformOn_piFinset_var_lt_sym`.
* `ProbabilityTheory.exists_nontrivial_batchSampling_variance_ordering`,
  `ProbabilityTheory.exists_nontrivial_batchSampling_uniformOn_ordering`.

## References

* Marco Boresta, Alberto De Santis, Stefano Lucidi, *On the Batch Size Selection in Stochastic
  Gradient Methods Using No-Replacement Sampling*, arXiv:2506.08758 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Ordered-tuple mini-batch sampling (`Fin b → α`) -/

section TupleMiniBatchDefs

variable {α E : Type*}

/-- The empirical average of a vector family `v : α → E` along an ordered `b`-tuple
`τ : Fin b → α`: `(b : ℝ)⁻¹ • ∑ i : Fin b, v (τ i)` (evaluating to `0` when `b = 0`). -/
noncomputable def tupleMiniBatchAvg [AddCommMonoid E] [Module ℝ E]
    (v : α → E) {b : ℕ} (τ : Fin b → α) : E :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, v (τ i)

/-- Definitional expansion of `ProbabilityTheory.tupleMiniBatchAvg`. -/
theorem tupleMiniBatchAvg_def [AddCommMonoid E] [Module ℝ E]
    (v : α → E) {b : ℕ} (τ : Fin b → α) :
    tupleMiniBatchAvg v τ = (b : ℝ)⁻¹ • ∑ i : Fin b, v (τ i) := rfl

/-- For batch size `b = 0`, `ProbabilityTheory.tupleMiniBatchAvg` equals `0`. -/
@[simp, grind =]
theorem tupleMiniBatchAvg_zero_batch [AddCommMonoid E] [Module ℝ E]
    (v : α → E) (τ : Fin 0 → α) : tupleMiniBatchAvg v τ = 0 := by
  simp [tupleMiniBatchAvg_def]

/-- For the zero vector family `0`, `ProbabilityTheory.tupleMiniBatchAvg` equals `0`. -/
@[simp, grind =]
theorem tupleMiniBatchAvg_zero [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (τ : Fin b → α) : tupleMiniBatchAvg (fun _ ↦ (0 : E)) τ = 0 := by
  simp [tupleMiniBatchAvg_def]

/-- For any positive batch size `1 ≤ b`, `ProbabilityTheory.tupleMiniBatchAvg` preserves constant
vectors. -/
theorem tupleMiniBatchAvg_const [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (hb : 1 ≤ b) (c : E) (τ : Fin b → α) : tupleMiniBatchAvg (fun _ ↦ c) τ = c := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tupleMiniBatchAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]

/-- Additivity of `ProbabilityTheory.tupleMiniBatchAvg` in the vector family. -/
@[simp]
theorem tupleMiniBatchAvg_add [AddCommMonoid E] [Module ℝ E]
    (v w : α → E) {b : ℕ} (τ : Fin b → α) :
    tupleMiniBatchAvg (fun r ↦ v r + w r) τ =
      tupleMiniBatchAvg v τ + tupleMiniBatchAvg w τ := by
  simp only [tupleMiniBatchAvg_def, Finset.sum_add_distrib, smul_add]

/-- Subtractivity of `ProbabilityTheory.tupleMiniBatchAvg` in the vector family. -/
@[simp]
theorem tupleMiniBatchAvg_sub [AddCommGroup E] [Module ℝ E]
    (v w : α → E) {b : ℕ} (τ : Fin b → α) :
    tupleMiniBatchAvg (fun r ↦ v r - w r) τ =
      tupleMiniBatchAvg v τ - tupleMiniBatchAvg w τ := by
  simp only [tupleMiniBatchAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Real scalar homogeneity of `ProbabilityTheory.tupleMiniBatchAvg`. -/
@[simp]
theorem tupleMiniBatchAvg_smul [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (v : α → E) {b : ℕ} (τ : Fin b → α) :
    tupleMiniBatchAvg (fun r ↦ c • v r) τ = c • tupleMiniBatchAvg v τ := by
  rw [tupleMiniBatchAvg_def, tupleMiniBatchAvg_def, ← Finset.smul_sum, smul_comm]

end TupleMiniBatchDefs

section TupleMiniBatchSampling

private lemma sum_piFinset_eval {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (t : Fin b → Finset α) (j : Fin b) (f : α → E) :
    ∑ τ ∈ Fintype.piFinset t, f (τ j) =
      ((∏ k ∈ Finset.univ.erase j, #(t k) : ℕ) : ℝ) • ∑ r ∈ t j, f r := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun τ hτ ↦ Fintype.mem_piFinset.mp hτ j), Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hfilt : (Fintype.piFinset t).filter (fun τ ↦ τ j = r) =
      Fintype.piFinset (Function.update t j {r}) :=
    (Fintype.piFinset_update_singleton_eq_filter_piFinset_eq t j hr).symm
  have hcongr : ∑ τ ∈ (Fintype.piFinset t).filter (fun τ ↦ τ j = r), f (τ j) =
      ∑ _τ ∈ Fintype.piFinset (Function.update t j {r}), f r := by
    rw [hfilt]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ' : τ ∈ (Fintype.piFinset t).filter (fun τ ↦ τ j = r) := hfilt ▸ hτ
    rw [(Finset.mem_filter.mp hτ').2]
  have hcard : #(Fintype.piFinset (Function.update t j {r})) =
      ∏ k ∈ Finset.univ.erase j, #(t k) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self, Finset.card_singleton, one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hcongr, Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul]

private lemma sum_piFinset_const_eval {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (S : Finset α) (j : Fin b) (f : α → E) :
    ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S), f (τ j) =
      ((#S ^ (b - 1) : ℕ) : ℝ) • ∑ r ∈ S, f r := by
  rw [sum_piFinset_eval, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

/-- **Unbiasedness of ordered-tuple mini-batch sampling with replacement**: for `1 ≤ b` and
`1 ≤ #S`, averaging `tupleMiniBatchAvg v τ` uniformly over
`Fintype.piFinset (fun _ : Fin b ↦ S)` recovers `miniBatchAvg v S`. -/
theorem tupleMiniBatchAvg_piFinset_eq {α E : Type*} [AddCommMonoid E]
    [Module ℝ E] {S : Finset α} {b : ℕ} (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    ((#S : ℝ) ^ b)⁻¹ • ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S), tupleMiniBatchAvg v τ =
      miniBatchAvg v S := by
  classical
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_eq : (#S : ℝ) ^ b = (#S : ℝ) * ((#S ^ (b - 1) : ℕ) : ℝ) := by
    push_cast; rw [← pow_succ', Nat.sub_add_cancel hb]
  have hsum : ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S), tupleMiniBatchAvg v τ =
      (b : ℝ)⁻¹ • ∑ _i : Fin b, ((#S ^ (b - 1) : ℕ) : ℝ) • ∑ r ∈ S, v r := by
    simp_rw [tupleMiniBatchAvg_def]
    rw [← Finset.smul_sum, Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ sum_piFinset_const_eval S i v)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, smul_smul, miniBatchAvg_def, hpow_eq]
  congr 1
  have hpow_ne : ((#S ^ (b - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb_ne, hS_ne, hpow_ne]

/-- **Exact variance identity for ordered-tuple mini-batch sampling with replacement**: for `1 ≤ b`,
`1 ≤ #S`, and `v : α → E` in a real inner product space, averaging
`‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2` uniformly over
`Fintype.piFinset (fun _ : Fin b ↦ S)` equals
`(b : ℝ)⁻¹ * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2)`. -/
theorem inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    ((#S : ℝ) ^ b)⁻¹ *
        ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
          ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2 =
      (b : ℝ)⁻¹ * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by
  classical
  let u : α → E := fun r ↦ v r - miniBatchAvg v S
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzero : ∑ r ∈ S, u r = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      miniBatchAvg_def, smul_smul, mul_inv_cancel₀ hS_ne, one_smul, sub_self]
  have hterm : ∀ τ : Fin b → α,
      ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2 =
        (b : ℝ)⁻¹ ^ 2 * ∑ i : Fin b, ∑ j : Fin b, ⟪u (τ i), u (τ j)⟫_ℝ := fun τ ↦ by
    have hdiff : tupleMiniBatchAvg v τ - miniBatchAvg v S = (b : ℝ)⁻¹ • ∑ i : Fin b, u (τ i) := by
      rw [← tupleMiniBatchAvg_const hb (miniBatchAvg v S) τ, ← tupleMiniBatchAvg_sub,
        tupleMiniBatchAvg_def]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
  have hoff : ∀ i j : Fin b, i ≠ j →
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S), ⟪u (τ i), u (τ j)⟫_ℝ = 0 := by
    intro i j hij
    rw [← Finset.sum_fiberwise_of_maps_to (fun τ hτ ↦ Fintype.mem_piFinset.mp hτ i)]
    refine Finset.sum_eq_zero fun r₁ hr₁ ↦ ?_
    have hfilt : (Fintype.piFinset (fun _ : Fin b ↦ S)).filter (fun τ ↦ τ i = r₁) =
        Fintype.piFinset (Function.update (fun _ : Fin b ↦ S) i {r₁}) :=
      (Fintype.piFinset_update_singleton_eq_filter_piFinset_eq (fun _ : Fin b ↦ S) i hr₁).symm
    have hcongr : ∑ τ ∈ (Fintype.piFinset (fun _ : Fin b ↦ S)).filter (fun τ ↦ τ i = r₁),
          ⟪u (τ i), u (τ j)⟫_ℝ =
        ∑ τ ∈ Fintype.piFinset (Function.update (fun _ : Fin b ↦ S) i {r₁}),
          ⟪u r₁, u (τ j)⟫_ℝ := by
      rw [hfilt]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hτ' : τ ∈ (Fintype.piFinset (fun _ : Fin b ↦ S)).filter (fun τ ↦ τ i = r₁) :=
        hfilt ▸ hτ
      rw [(Finset.mem_filter.mp hτ').2]
    rw [hcongr]
    simpa only [smul_eq_mul, Function.update_of_ne hij.symm, ← inner_sum, hzero,
      inner_zero_right, mul_zero] using
      sum_piFinset_eval (Function.update (fun _ : Fin b ↦ S) i {r₁}) j (fun r₂ ↦ ⟪u r₁, u r₂⟫_ℝ)
  have hdiag : ∀ i : Fin b,
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S), ⟪u (τ i), u (τ i)⟫_ℝ =
        ((#S ^ (b - 1) : ℕ) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2 := fun i ↦ by
    simp_rw [real_inner_self_eq_norm_sq]
    simpa only [smul_eq_mul] using sum_piFinset_const_eval S i (fun r ↦ ‖u r‖ ^ 2)
  have hsum_all : ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
      ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2 =
      (b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * (((#S ^ (b - 1) : ℕ) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2)) := by
    rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    have hinner : ∀ i : Fin b,
        (∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S), ∑ j : Fin b, ⟪u (τ i), u (τ j)⟫_ℝ) =
          ((#S ^ (b - 1) : ℕ) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2 := fun i ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single i (fun j _ hij ↦ hoff i j hij.symm)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), hdiag i]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hpow_eq : (#S : ℝ) ^ b = (#S : ℝ) * ((#S ^ (b - 1) : ℕ) : ℝ) := by
    push_cast; rw [← pow_succ', Nat.sub_add_cancel hb]
  have hpow_ne : ((#S ^ (b - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsum_all]
  have hcoeff : ((#S : ℝ) ^ b)⁻¹ * ((b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * ((#S ^ (b - 1) : ℕ) : ℝ))) =
      (b : ℝ)⁻¹ * (#S : ℝ)⁻¹ := by
    rw [hpow_eq]; field_simp [hb_ne, hS_ne, hpow_ne]
  calc ((#S : ℝ) ^ b)⁻¹ *
        ((b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * (((#S ^ (b - 1) : ℕ) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2)))
      = (((#S : ℝ) ^ b)⁻¹ * ((b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * ((#S ^ (b - 1) : ℕ) : ℝ)))) *
          ∑ r ∈ S, ‖u r‖ ^ 2 := by ring
    _ = (b : ℝ)⁻¹ * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖u r‖ ^ 2) := by rw [hcoeff]; ring

end TupleMiniBatchSampling

/-! ### Unordered multiset mini-batch sampling (`Sym α b`) -/

section SymMiniBatchDefs

variable {α E : Type*}

/-- The empirical average of a vector family `v : α → E` over an unordered `b`-multiset
`m : Sym α b` (combination with repetition): `(b : ℝ)⁻¹ • (m.1.map v).sum` (evaluating to `0`
when `b = 0`). -/
noncomputable def symMiniBatchAvg [AddCommMonoid E] [Module ℝ E]
    (v : α → E) {b : ℕ} (m : Sym α b) : E :=
  (b : ℝ)⁻¹ • (m.val.map v).sum

/-- Definitional expansion of `ProbabilityTheory.symMiniBatchAvg`. -/
theorem symMiniBatchAvg_def [AddCommMonoid E] [Module ℝ E]
    (v : α → E) {b : ℕ} (m : Sym α b) :
    symMiniBatchAvg v m = (b : ℝ)⁻¹ • (m.val.map v).sum := rfl

/-- For batch size `b = 0`, `ProbabilityTheory.symMiniBatchAvg` equals `0`. -/
@[simp, grind =]
theorem symMiniBatchAvg_zero_batch [AddCommMonoid E] [Module ℝ E]
    (v : α → E) (m : Sym α 0) : symMiniBatchAvg v m = 0 := by
  simp [symMiniBatchAvg_def]

/-- For the zero vector family `0`, `ProbabilityTheory.symMiniBatchAvg` equals `0`. -/
@[simp, grind =]
theorem symMiniBatchAvg_zero [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (m : Sym α b) : symMiniBatchAvg (fun _ ↦ (0 : E)) m = 0 := by
  simp [symMiniBatchAvg_def]

/-- For any positive batch size `1 ≤ b`, `ProbabilityTheory.symMiniBatchAvg` preserves constant
vectors. -/
theorem symMiniBatchAvg_const [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (hb : 1 ≤ b) (c : E) (m : Sym α b) : symMiniBatchAvg (fun _ ↦ c) m = c := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [symMiniBatchAvg_def, Multiset.map_const', m.property, Multiset.sum_replicate,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]

/-- Additivity of `ProbabilityTheory.symMiniBatchAvg` in the vector family. -/
@[simp]
theorem symMiniBatchAvg_add [AddCommMonoid E] [Module ℝ E]
    (v w : α → E) {b : ℕ} (m : Sym α b) :
    symMiniBatchAvg (fun r ↦ v r + w r) m = symMiniBatchAvg v m + symMiniBatchAvg w m := by
  simp only [symMiniBatchAvg_def, ← smul_add]
  congr 1
  induction m.val using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, add_assoc, add_left_comm]

/-- Subtractivity of `ProbabilityTheory.symMiniBatchAvg` in the vector family. -/
@[simp]
theorem symMiniBatchAvg_sub [AddCommGroup E] [Module ℝ E]
    (v w : α → E) {b : ℕ} (m : Sym α b) :
    symMiniBatchAvg (fun r ↦ v r - w r) m = symMiniBatchAvg v m - symMiniBatchAvg w m := by
  simp only [symMiniBatchAvg_def, ← smul_sub]
  congr 1
  induction m.val using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; abel

/-- Real scalar homogeneity of `ProbabilityTheory.symMiniBatchAvg`. -/
@[simp]
theorem symMiniBatchAvg_smul [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (v : α → E) {b : ℕ} (m : Sym α b) :
    symMiniBatchAvg (fun r ↦ c • v r) m = c • symMiniBatchAvg v m := by
  rw [symMiniBatchAvg_def, symMiniBatchAvg_def, smul_comm]
  congr 1
  induction m.val using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, smul_add]

/-- On a uniform replicated multiset `Sym.replicate b r` (`1 ≤ b`),
`ProbabilityTheory.symMiniBatchAvg` equals `v r`. -/
theorem symMiniBatchAvg_replicate [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (hb : 1 ≤ b) (v : α → E) (r : α) :
    symMiniBatchAvg v (Sym.replicate b r) = v r := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [symMiniBatchAvg_def, Sym.val_replicate, Multiset.map_replicate, Multiset.sum_replicate,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]

end SymMiniBatchDefs

section SymMiniBatchSampling

private lemma card_sym_eq_choose_aux {α : Type*} [DecidableEq α] (S : Finset α) (b : ℕ) :
    #(S.sym b) = Nat.choose (#S + b - 1) b := by
  have hsym : S.sym b =
      (S.attach.sym b).map ⟨Sym.map Subtype.val, Sym.map_injective Subtype.val_injective b⟩ := by
    conv_lhs => rw [← Finset.attach_map_val (s := S)]
    exact Finset.sym_map ⟨Subtype.val, Subtype.val_injective⟩ S.attach
  rw [hsym, Finset.card_map, Finset.attach_eq_univ, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_coe]

private lemma sum_multiset_map_eq_sum_count {α E : Type*} [DecidableEq α]
    [AddCommMonoid E] [Module ℝ E] {S : Finset α} {b : ℕ} {m : Sym α b} (hm : m ∈ S.sym b)
    (v : α → E) :
    (m.val.map v).sum = ∑ r ∈ S, (Multiset.count r (m : Multiset α) : ℝ) • v r := by
  have hsub : (m : Multiset α).toFinset ⊆ S := by
    simpa using Multiset.toFinset_subset.mpr fun x hx ↦ Finset.mem_sym_iff.mp hm x hx
  have h0 : ∀ r ∈ S, r ∉ (m : Multiset α).toFinset →
      (Multiset.count r (m : Multiset α) : ℝ) • v r = 0 := by
    intro r _ hr
    rw [Multiset.mem_toFinset] at hr
    rw [Multiset.count_eq_zero.mpr hr, Nat.cast_zero, zero_smul]
  change ((m : Multiset α).map v).sum = ∑ r ∈ S, (Multiset.count r (m : Multiset α) : ℝ) • v r
  rw [Finset.sum_multiset_map_count]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact Finset.sum_subset hsub h0

private lemma sum_range_choose_mul_choose (k M b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), Nat.choose i k * Nat.choose (M + b - i) (b - i) =
      Nat.choose (M + b + 1) (k + M + 1) := by
  induction k generalizing b with
  | zero =>
    simp only [Nat.choose_zero_right, one_mul, zero_add]
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ']
      have hshift :
          ∑ i ∈ Finset.range (b + 1), Nat.choose (M + (b + 1) - (i + 1)) (b + 1 - (i + 1)) =
          ∑ i ∈ Finset.range (b + 1), Nat.choose (M + b - i) (b - i) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 1 <;> omega
      rw [hshift, ih, Nat.sub_zero, Nat.sub_zero]
      have had1 : M + (b + 1) = M + b + 1 := by omega
      have hsym1 : Nat.choose (M + b + 1) (M + 1) = Nat.choose (M + b + 1) b := by
        rw [← Nat.choose_symm (by omega)]; congr 1; omega
      have hsym2 : Nat.choose (M + b + 1 + 1) (M + 1) = Nat.choose (M + b + 1 + 1) (b + 1) := by
        rw [← Nat.choose_symm (by omega)]; congr 1; omega
      rw [had1, hsym1, hsym2]
      exact (Nat.choose_succ_succ (M + b + 1) b).symm
  | succ k ih =>
    induction b with
    | zero =>
      rw [Finset.sum_range_one, Nat.choose_zero_succ, zero_mul]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ b ihb =>
      rw [Finset.sum_range_succ', Nat.choose_zero_succ, zero_mul, add_zero]
      have hsplit : ∑ i ∈ Finset.range (b + 1),
          Nat.choose (i + 1) (k + 1) * Nat.choose (M + (b + 1) - (i + 1)) (b + 1 - (i + 1)) =
          (∑ i ∈ Finset.range (b + 1), Nat.choose i k * Nat.choose (M + b - i) (b - i)) +
            ∑ i ∈ Finset.range (b + 1), Nat.choose i (k + 1) * Nat.choose (M + b - i) (b - i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : M + (b + 1) - (i + 1) = M + b - i := by omega
        have h2 : b + 1 - (i + 1) = b - i := by omega
        rw [h1, h2, Nat.choose_succ_succ i k]; ring
      rw [hsplit, ih b, ihb]
      have hid1 : (k + 1) + M + 1 = (k + M + 1) + 1 := by omega
      have hid2 : M + (b + 1) + 1 = (M + b + 1) + 1 := by omega
      rw [hid1, hid2, Nat.choose_succ_succ (M + b + 1) (k + M + 1), add_comm]

private lemma sum_sym_insert_decomp {α : Type*} [DecidableEq α] {S : Finset α} {r : α}
    (hr : r ∈ S) (b : ℕ) (g : Sym α b → ℝ) :
    ∑ m ∈ S.sym b, g m =
      ∑ i : Fin (b + 1), ∑ m' ∈ (S.erase r).sym (b - (i : ℕ)), g (Sym.fill r i m') := by
  let S' := S.erase r
  let e : (insert r S').sym b ≃ Σ i : Fin (b + 1), S'.sym (b - i) :=
    Finset.symInsertEquiv (Finset.notMem_erase r S)
  have h1 : ∑ m ∈ S.sym b, g m = ∑ m : ↥((insert r S').sym b), g m.val := by
    conv_lhs => rw [← Finset.insert_erase hr]
    exact (Finset.sum_coe_sort ((insert r S').sym b) g).symm
  have h2 : ∑ m : ↥((insert r S').sym b), g m.val =
      ∑ x : (Σ i : Fin (b + 1), ↥(S'.sym (b - i))), g (e.symm x).val :=
    Fintype.sum_equiv e _ _ fun m ↦ by simp [e]
  rw [h1, h2, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_coe_sort (S'.sym (b - (i : ℕ))) (fun m' ↦ g (Sym.fill r i m'))

private lemma sum_sym_count_map_eq {α : Type*} [DecidableEq α] {S : Finset α} {r : α}
    (hr : r ∈ S) (hS2 : 2 ≤ #S) (b : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ S.sym b, f (Multiset.count r (m : Multiset α)) =
      ∑ i ∈ Finset.range (b + 1), f i * (Nat.choose (#S - 2 + b - i) (b - i) : ℝ) := by
  rw [sum_sym_insert_decomp hr b (fun m ↦ f (Multiset.count r (m : Multiset α)))]
  have hterm : ∀ i : Fin (b + 1),
      (∑ m' ∈ (S.erase r).sym (b - (i : ℕ)),
        f (Multiset.count r (Sym.fill r i m' : Multiset α))) =
      f i * (Nat.choose (#S - 2 + b - i) (b - i) : ℝ) := by
    intro i
    have hcongr : ∑ m' ∈ (S.erase r).sym (b - (i : ℕ)),
        f (Multiset.count r (Sym.fill r i m' : Multiset α)) =
        ∑ _m' ∈ (S.erase r).sym (b - (i : ℕ)), f i :=
      Finset.sum_congr rfl fun m' hm' ↦ by
        rw [Sym.count_coe_fill_self_of_notMem
          (fun h ↦ Finset.notMem_erase r S (Finset.mem_sym_iff.mp hm' r h))]
    have hsub : #(S.erase r) + (b - (i : ℕ)) - 1 = #S - 2 + b - i := by
      rw [Finset.card_erase_of_mem hr]; omega
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_sym_eq_choose_aux, hsub, mul_comm]
  rw [Fintype.sum_congr _ _ hterm]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ f i * (Nat.choose (#S - 2 + b - i) (b - i) : ℝ)) (b + 1)

private lemma sum_sym_count_eq {α : Type*} [DecidableEq α] {S : Finset α} {r : α}
    (hr : r ∈ S) (b : ℕ) :
    ∑ m ∈ S.sym b, (Multiset.count r (m : Multiset α) : ℝ) =
      (Nat.choose (#S + b - 1) #S : ℝ) := by
  rcases lt_or_ge #S 2 with hS_lt | hS2
  · have hSeq : #S = 1 := by have := Finset.one_le_card.mpr ⟨r, hr⟩; omega
    obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp hSeq
    obtain rfl : r = r₀ := Finset.mem_singleton.mp hr
    simp [Sym.coe_replicate]
  · rw [sum_sym_count_map_eq hr hS2 b (fun i ↦ (i : ℝ))]
    have hterm : ∀ i ∈ Finset.range (b + 1),
        (i : ℝ) * (Nat.choose (#S - 2 + b - i) (b - i) : ℝ) =
          ((Nat.choose i 1 * Nat.choose (#S - 2 + b - i) (b - i) : ℕ) : ℝ) := fun i _ ↦ by
      rw [Nat.choose_one_right, Nat.cast_mul]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
    congr 1
    have hhid := sum_range_choose_mul_choose 1 (#S - 2) b
    have hid1 : 1 + (#S - 2) + 1 = #S := by omega
    have hid2 : (#S - 2) + b + 1 = #S + b - 1 := by omega
    rwa [hid1, hid2] at hhid

private lemma sum_sym_count_sq_eq {α : Type*} [DecidableEq α] {S : Finset α} {r : α}
    (hr : r ∈ S) (hS2 : 2 ≤ #S) (b : ℕ) :
    ∑ m ∈ S.sym b, (Multiset.count r (m : Multiset α) : ℝ) ^ 2 =
      ((2 * Nat.choose (#S + b - 1) (#S + 1) + Nat.choose (#S + b - 1) #S : ℕ) : ℝ) := by
  rw [sum_sym_count_map_eq hr hS2 b (fun i ↦ (i : ℝ) ^ 2)]
  have hterm : ∀ i ∈ Finset.range (b + 1),
      (i : ℝ) ^ 2 * (Nat.choose (#S - 2 + b - i) (b - i) : ℝ) =
        (((2 * Nat.choose i 2 + Nat.choose i 1) *
          Nat.choose (#S - 2 + b - i) (b - i) : ℕ) : ℝ) := by
    intro i _
    have hisqN : i * i = 2 * Nat.choose i 2 + Nat.choose i 1 := by
      rw [Nat.choose_two_right, Nat.choose_one_right]
      cases i with
      | zero => simp
      | succ n =>
        have hdiv : (n + 1) * n = 2 * ((n + 1) * n / 2) := by
          rw [mul_comm (n + 1) n]
          exact (Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd).symm
        have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        rw [hsub, ← hdiv]; ring
    have hisqR : (i : ℝ) ^ 2 = ((2 * Nat.choose i 2 + Nat.choose i 1 : ℕ) : ℝ) := by
      simpa [sq] using congrArg (Nat.cast (R := ℝ)) hisqN
    rw [hisqR, ← Nat.cast_mul]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  congr 1
  have hexp : ∑ i ∈ Finset.range (b + 1),
      (2 * Nat.choose i 2 + Nat.choose i 1) * Nat.choose (#S - 2 + b - i) (b - i) =
      2 * (∑ i ∈ Finset.range (b + 1), Nat.choose i 2 * Nat.choose (#S - 2 + b - i) (b - i)) +
        ∑ i ∈ Finset.range (b + 1), Nat.choose i 1 * Nat.choose (#S - 2 + b - i) (b - i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 := sum_range_choose_mul_choose 1 (#S - 2) b
  have h2 := sum_range_choose_mul_choose 2 (#S - 2) b
  have hid1 : 1 + (#S - 2) + 1 = #S := by omega
  have hid2 : 2 + (#S - 2) + 1 = #S + 1 := by omega
  have hid3 : (#S - 2) + b + 1 = #S + b - 1 := by omega
  rw [hid1, hid3] at h1
  rw [hid2, hid3] at h2
  rw [hexp, h1, h2]

private lemma sum_sym_count_mul_count_eq {α : Type*} [DecidableEq α] {S : Finset α} {r₁ r₂ : α}
    (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) (hne : r₁ ≠ r₂) {b : ℕ} (hb : 1 ≤ b) :
    ∑ m ∈ S.sym b,
        (Multiset.count r₁ (m : Multiset α) : ℝ) * (Multiset.count r₂ (m : Multiset α) : ℝ) =
      (Nat.choose (#S + b - 1) (#S + 1) : ℝ) := by
  rw [sum_sym_insert_decomp hr₁ b
    (fun m ↦ (Multiset.count r₁ (m : Multiset α) : ℝ) * (Multiset.count r₂ (m : Multiset α) : ℝ))]
  have hr₂' : r₂ ∈ S.erase r₁ := Finset.mem_erase.mpr ⟨hne.symm, hr₂⟩
  have hterm : ∀ i : Fin (b + 1),
      (∑ m' ∈ (S.erase r₁).sym (b - (i : ℕ)),
        (Multiset.count r₁ (Sym.fill r₁ i m' : Multiset α) : ℝ) *
          (Multiset.count r₂ (Sym.fill r₁ i m' : Multiset α) : ℝ)) =
      ((i : ℕ) : ℝ) * ∑ m' ∈ (S.erase r₁).sym (b - (i : ℕ)),
          (Multiset.count r₂ (m' : Multiset α) : ℝ) := fun i ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    rw [Sym.count_coe_fill_self_of_notMem
        (fun h ↦ Finset.notMem_erase r₁ S (Finset.mem_sym_iff.mp hm' r₁ h)),
      Sym.count_coe_fill_of_ne hne.symm]
  rw [Fintype.sum_congr _ _ hterm,
    Fin.sum_univ_eq_sum_range (fun i ↦
      (i : ℝ) * ∑ m' ∈ (S.erase r₁).sym (b - i), (Multiset.count r₂ (m' : Multiset α) : ℝ))
      (b + 1)]
  have hb_eq : b + 1 = (b - 1 + 1) + 1 := by omega
  rw [hb_eq, Finset.sum_range_succ]
  have htop : ((b - 1 + 1 : ℕ) : ℝ) *
      ∑ m' ∈ (S.erase r₁).sym (b - (b - 1 + 1)), (Multiset.count r₂ (m' : Multiset α) : ℝ) = 0 := by
    have hzero : b - (b - 1 + 1) = 0 := by omega
    rw [hzero, Finset.sym_zero, Finset.sum_singleton]
    have hcnt0 : Multiset.count r₂ ((∅ : Sym α 0) : Multiset α) = 0 := rfl
    rw [hcnt0, Nat.cast_zero, mul_zero]
  rw [htop, add_zero]
  have hinner : ∀ i ∈ Finset.range (b - 1 + 1),
      (i : ℝ) * ∑ m' ∈ (S.erase r₁).sym (b - i), (Multiset.count r₂ (m' : Multiset α) : ℝ) =
        ((Nat.choose i 1 * Nat.choose ((#S - 1) + (b - 1) - i) ((b - 1) - i) : ℕ) : ℝ) := by
    intro i hi
    have hik : i ≤ b - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [sum_sym_count_eq hr₂' (b - i), Finset.card_erase_of_mem hr₁]
    have hsym : Nat.choose (#S - 1 + (b - i) - 1) (#S - 1) =
        Nat.choose ((#S - 1) + (b - 1) - i) ((b - 1) - i) := by
      have harg : #S - 1 + (b - i) - 1 = (#S - 1) + (b - 1) - i := by omega
      rw [harg, ← Nat.choose_symm (by omega)]; congr 1; omega
    rw [hsym, Nat.choose_one_right]; push_cast; ring
  rw [Finset.sum_congr rfl hinner, ← Nat.cast_sum]
  congr 1
  have hhid := sum_range_choose_mul_choose 1 (#S - 1) (b - 1)
  have hS2 : 1 < #S := Finset.one_lt_card.mpr ⟨r₁, hr₁, r₂, hr₂, hne⟩
  have hid1 : 1 + (#S - 1) + 1 = #S + 1 := by omega
  have hid2 : (#S - 1) + (b - 1) + 1 = #S + b - 1 := by omega
  rwa [hid1, hid2] at hhid

private lemma choose_sym_mean_identity {N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) :
    N * Nat.choose (N + b - 1) N = b * Nat.choose (N + b - 1) b := by
  have h1 := Nat.add_one_mul_choose_eq (N + b - 2) (N - 1)
  have h2 := Nat.add_one_mul_choose_eq (N + b - 2) (b - 1)
  have had1 : N + b - 2 + 1 = N + b - 1 := by omega
  have had2 : N - 1 + 1 = N := by omega
  have had3 : b - 1 + 1 = b := by omega
  rw [had1, had2] at h1
  rw [had1, had3] at h2
  have hsym : Nat.choose (N + b - 2) (N - 1) = Nat.choose (N + b - 2) (b - 1) := by
    rw [← Nat.choose_symm (by omega)]; congr 1; omega
  rw [hsym] at h1; linarith

private lemma choose_sym_var_identity {N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) :
    N * (N + 1) * Nat.choose (N + b) (N + 1) = b * (N + b) * Nat.choose (N + b - 1) b := by
  have h1 := Nat.add_one_mul_choose_eq (N + b - 1) N
  have had1 : N + b - 1 + 1 = N + b := by omega
  rw [had1] at h1
  have hsym : Nat.choose (N + b - 1) N = Nat.choose (N + b - 1) (b - 1) := by
    rw [← Nat.choose_symm (by omega)]; congr 1; omega
  have h2 := Nat.add_one_mul_choose_eq (N + b - 1) (b - 1)
  have had2 : b - 1 + 1 = b := by omega
  rw [had1, had2] at h2
  have hmean := choose_sym_mean_identity hN hb
  nlinarith

/-- **Unbiasedness of unordered multiset mini-batch sampling with replacement**: for `1 ≤ b` and
`1 ≤ #S`, averaging `symMiniBatchAvg v m` uniformly over `S.sym b` recovers `miniBatchAvg v S`.
-/
theorem symMiniBatchAvg_sym_eq {α E : Type*} [DecidableEq α] [AddCommMonoid E] [Module ℝ E]
    {S : Finset α} {b : ℕ} (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    (Nat.choose (#S + b - 1) b : ℝ)⁻¹ • ∑ m ∈ S.sym b, symMiniBatchAvg v m =
      miniBatchAvg v S := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose (#S + b - 1) b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hidR : (#S : ℝ) * (Nat.choose (#S + b - 1) #S : ℝ) =
      (b : ℝ) * (Nat.choose (#S + b - 1) b : ℝ) := by
    exact_mod_cast choose_sym_mean_identity hS hb
  have hsum : ∑ m ∈ S.sym b, (m.val.map v).sum =
      (Nat.choose (#S + b - 1) #S : ℝ) • ∑ r ∈ S, v r := by
    rw [Finset.sum_congr rfl fun m hm ↦ sum_multiset_map_eq_sum_count hm v, Finset.sum_comm,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [← Finset.sum_smul, sum_sym_count_eq hr b]
  rw [Finset.sum_congr rfl (fun m _ ↦ symMiniBatchAvg_def v m), ← Finset.smul_sum, hsum,
    smul_smul, smul_smul, miniBatchAvg_def]
  congr 1
  field_simp [hb_ne, hS_ne, hch_ne]
  linarith

private lemma norm_sum_smul_sq_eq {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset α) (c : α → ℝ) (u : α → E) :
    ‖∑ r ∈ S, c r • u r‖ ^ 2 = ∑ r₁ ∈ S, ∑ r₂ ∈ S, (c r₁ * c r₂) * ⟪u r₁, u r₂⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun r₂ _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring

private lemma sum_sym_norm_sum_sq_eq_zero_mean {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} (hS2 : 2 ≤ #S) {b : ℕ}
    (hb : 1 ≤ b) (u : α → E) (hzero : ∑ r ∈ S, u r = 0) :
    ∑ m ∈ S.sym b, ‖∑ r ∈ S, (Multiset.count r (m : Multiset α) : ℝ) • u r‖ ^ 2 =
      (Nat.choose (#S + b) (#S + 1) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2 := by
  have hoff_S : ∑ r₁ ∈ S, ∑ r₂ ∈ S.erase r₁, ⟪u r₁, u r₂⟫_ℝ = -∑ r ∈ S, ‖u r‖ ^ 2 := by
    have h0 : ‖∑ r ∈ S, (1 : ℝ) • u r‖ ^ 2 = 0 := by simp [hzero]
    rw [norm_sum_smul_sq_eq] at h0
    have hsplit : ∑ r₁ ∈ S, ∑ r₂ ∈ S, ((1 : ℝ) * 1) * ⟪u r₁, u r₂⟫_ℝ =
        (∑ r ∈ S, ‖u r‖ ^ 2) + ∑ r₁ ∈ S, ∑ r₂ ∈ S.erase r₁, ⟪u r₁, u r₂⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      rw [← Finset.add_sum_erase _ _ hr₁, one_mul, one_mul, real_inner_self_eq_norm_sq]
      exact congrArg _ (Finset.sum_congr rfl fun r₂ _ ↦ by simp)
    linarith
  have hexp : ∑ m ∈ S.sym b, ‖∑ r ∈ S, (Multiset.count r (m : Multiset α) : ℝ) • u r‖ ^ 2 =
      ∑ r₁ ∈ S, ∑ r₂ ∈ S,
        (∑ m ∈ S.sym b,
          (Multiset.count r₁ (m : Multiset α) : ℝ) * (Multiset.count r₂ (m : Multiset α) : ℝ)) *
          ⟪u r₁, u r₂⟫_ℝ := by
    simp_rw [norm_sum_smul_sq_eq S _ u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r₂ _ ↦ (Finset.sum_mul _ _ _).symm
  have hsplit : ∑ r₁ ∈ S, ∑ r₂ ∈ S,
      (∑ m ∈ S.sym b,
        (Multiset.count r₁ (m : Multiset α) : ℝ) * (Multiset.count r₂ (m : Multiset α) : ℝ)) *
        ⟪u r₁, u r₂⟫_ℝ =
      ((2 * Nat.choose (#S + b - 1) (#S + 1) + Nat.choose (#S + b - 1) #S : ℕ) : ℝ) *
        (∑ r ∈ S, ‖u r‖ ^ 2) +
      (Nat.choose (#S + b - 1) (#S + 1) : ℝ) *
        ∑ r₁ ∈ S, ∑ r₂ ∈ S.erase r₁, ⟪u r₁, u r₂⟫_ℝ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    rw [← Finset.add_sum_erase _ _ hr₁, real_inner_self_eq_norm_sq]
    congr 1
    · have hsq : ∑ m ∈ S.sym b,
          (Multiset.count r₁ (m : Multiset α) : ℝ) * (Multiset.count r₁ (m : Multiset α) : ℝ) =
          ∑ m ∈ S.sym b, (Multiset.count r₁ (m : Multiset α) : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ (sq _).symm
      rw [hsq, sum_sym_count_sq_eq hr₁ hS2 b, mul_comm]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₂ hr₂ ↦ by
        rw [sum_sym_count_mul_count_eq hr₁ (Finset.mem_erase.mp hr₂).2
          (Finset.mem_erase.mp hr₂).1.symm hb]
  have hpascalR : ((2 * Nat.choose (#S + b - 1) (#S + 1) + Nat.choose (#S + b - 1) #S : ℕ) : ℝ) -
      (Nat.choose (#S + b - 1) (#S + 1) : ℝ) = (Nat.choose (#S + b) (#S + 1) : ℝ) := by
    have had : #S + b - 1 + 1 = #S + b := by omega
    have hch := Nat.choose_succ_succ (#S + b - 1) #S
    simp only [Nat.succ_eq_add_one] at hch
    rw [had] at hch
    have hnat : 2 * Nat.choose (#S + b - 1) (#S + 1) + Nat.choose (#S + b - 1) #S =
        Nat.choose (#S + b) (#S + 1) + Nat.choose (#S + b - 1) (#S + 1) := by omega
    have hcast : ((2 * Nat.choose (#S + b - 1) (#S + 1) + Nat.choose (#S + b - 1) #S : ℕ) : ℝ) =
        (Nat.choose (#S + b) (#S + 1) : ℝ) + (Nat.choose (#S + b - 1) (#S + 1) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hexp, hsplit, hoff_S]
  calc ((2 * Nat.choose (#S + b - 1) (#S + 1) + Nat.choose (#S + b - 1) #S : ℕ) : ℝ) *
          (∑ r ∈ S, ‖u r‖ ^ 2) +
        (Nat.choose (#S + b - 1) (#S + 1) : ℝ) * -∑ r ∈ S, ‖u r‖ ^ 2
      = (((2 * Nat.choose (#S + b - 1) (#S + 1) + Nat.choose (#S + b - 1) #S : ℕ) : ℝ) -
          (Nat.choose (#S + b - 1) (#S + 1) : ℝ)) * ∑ r ∈ S, ‖u r‖ ^ 2 := by ring
    _ = (Nat.choose (#S + b) (#S + 1) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2 := by rw [hpascalR]

/-- **Exact variance identity for unordered multiset mini-batch sampling with replacement**: for
`1 ≤ b`, `1 ≤ #S`, and `v : α → E` in a real inner product space, averaging
`‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2` uniformly over `S.sym b` equals
`((#S + b : ℝ) / ((#S + 1 : ℝ) * b)) * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2)`.
-/
theorem inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
        ∑ m ∈ S.sym b, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 =
      ((#S + b : ℝ) / ((#S + 1 : ℝ) * b)) *
        ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by
  rcases lt_or_ge #S 2 with hS_lt | hS2
  · have hSeq : #S = 1 := by omega
    obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp hSeq
    simp only [Finset.sym_singleton, Finset.card_singleton, Nat.add_sub_cancel_left,
      Nat.choose_self, Nat.cast_one, inv_one, Finset.sum_singleton, symMiniBatchAvg_replicate hb,
      miniBatchAvg_singleton, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  · let u : α → E := fun r ↦ v r - miniBatchAvg v S
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hS_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hS1_ne : (#S + 1 : ℝ) ≠ 0 := by positivity
    have hch_ne : (Nat.choose (#S + b - 1) b : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hzero : ∑ r ∈ S, u r = 0 := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        miniBatchAvg_def, smul_smul, mul_inv_cancel₀ hS_ne, one_smul, sub_self]
    have hterm : ∀ m ∈ S.sym b,
        ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 =
          (b : ℝ)⁻¹ ^ 2 * ‖∑ r ∈ S, (Multiset.count r (m : Multiset α) : ℝ) • u r‖ ^ 2 := by
      intro m hm
      have hdiff : symMiniBatchAvg v m - miniBatchAvg v S =
          (b : ℝ)⁻¹ • ∑ r ∈ S, (Multiset.count r (m : Multiset α) : ℝ) • u r := by
        rw [← symMiniBatchAvg_const hb (miniBatchAvg v S) m, ← symMiniBatchAvg_sub,
          symMiniBatchAvg_def, sum_multiset_map_eq_sum_count hm u]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hidR : (#S : ℝ) * (#S + 1 : ℝ) * (Nat.choose (#S + b) (#S + 1) : ℝ) =
        (b : ℝ) * (#S + b : ℝ) * (Nat.choose (#S + b - 1) b : ℝ) := by
      exact_mod_cast choose_sym_var_identity hS hb
    have hcoeff : (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
          ((b : ℝ)⁻¹ ^ 2 * (Nat.choose (#S + b) (#S + 1) : ℝ)) =
        ((#S + b : ℝ) / ((#S + 1 : ℝ) * b)) * (#S : ℝ)⁻¹ := by
      field_simp [hb_ne, hS_ne, hS1_ne, hch_ne]; linarith
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_sym_norm_sum_sq_eq_zero_mean hS2 hb u hzero]
    calc (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
          ((b : ℝ)⁻¹ ^ 2 * ((Nat.choose (#S + b) (#S + 1) : ℝ) * ∑ r ∈ S, ‖u r‖ ^ 2))
        = ((Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
            ((b : ℝ)⁻¹ ^ 2 * (Nat.choose (#S + b) (#S + 1) : ℝ))) *
            ∑ r ∈ S, ‖u r‖ ^ 2 := by ring
      _ = ((#S + b : ℝ) / ((#S + 1 : ℝ) * b)) *
            ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖u r‖ ^ 2) := by rw [hcoeff]; ring

end SymMiniBatchSampling

/-! ### Variance comparisons across sampling schemes -/

section VarianceComparison

private lemma popVar_pos_of_exists_ne {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset α} {v : α → E} (hv : ∃ r ∈ S, v r ≠ miniBatchAvg v S) :
    0 < (#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2 := by
  obtain ⟨r₀, hr₀, hne⟩ := hv
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r₀, hr₀⟩)))
    (lt_of_lt_of_le (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg (‖v r - miniBatchAvg v S‖)) hr₀))

/-- **Without-replacement variance is at most ordered with-replacement variance** (`1 ≤ b ≤ #S`).
-/
theorem powersetCard_var_le_tuple_var {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 ≤
      ((#S : ℝ) ^ b)⁻¹ *
        ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
          ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2 := by
  rw [inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb1 (hb1.trans hbS) v,
    mul_comm (b : ℝ)⁻¹, ← div_eq_mul_inv]
  exact inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le hb1 hbS v

/-- **Ordered with-replacement variance is at most unordered multiset variance** (`1 ≤ b`,
`1 ≤ #S`). -/
theorem tuple_var_le_sym_var {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    ((#S : ℝ) ^ b)⁻¹ *
        ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
          ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2 ≤
      (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
        ∑ m ∈ S.sym b, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 := by
  rw [inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb hS v,
    inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq hb hS v]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < (#S + 1 : ℝ) := by positivity
  have hcoeff : (b : ℝ)⁻¹ ≤ (#S + b : ℝ) / ((#S + 1 : ℝ) * b) := by
    have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    rw [le_div_iff₀ (mul_pos hS1_pos hb_pos), mul_comm (b : ℝ)⁻¹, ← div_eq_mul_inv,
      mul_div_cancel_right₀ _ hb_pos.ne']
    linarith
  exact mul_le_mul_of_nonneg_right hcoeff
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Without-replacement variance is at most unordered multiset variance** (`1 ≤ b ≤ #S`). -/
theorem powersetCard_var_le_sym_var {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 ≤
      (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
        ∑ m ∈ S.sym b, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 :=
  (powersetCard_var_le_tuple_var hb1 hbS v).trans (tuple_var_le_sym_var hb1 (hb1.trans hbS) v)

/-- **Strict variance reduction of without-replacement vs ordered with-replacement sampling**
(`2 ≤ b ≤ #S` and non-constant `v`; at `b = 1` both variances coincide). -/
theorem powersetCard_var_lt_tuple_var {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb : 2 ≤ b) (hbS : b ≤ #S) {v : α → E} (hv : ∃ r ∈ S, v r ≠ miniBatchAvg v S) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 <
      ((#S : ℝ) ^ b)⁻¹ *
        ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
          ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  have hS2 : 2 ≤ #S := by omega
  rw [inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq hb1 hbS hS2 v,
    inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb1 (by omega) v]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < (#S - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS2
    linarith
  have hcoeff : (#S - b : ℝ) / ((#S - 1 : ℝ) * b) < (b : ℝ)⁻¹ := by
    have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    rw [div_lt_iff₀ (mul_pos hS1_pos hb_pos), mul_comm (b : ℝ)⁻¹, ← div_eq_mul_inv,
      mul_div_cancel_right₀ _ hb_pos.ne']
    linarith
  exact mul_lt_mul_of_pos_right hcoeff (popVar_pos_of_exists_ne hv)

/-- **Strict variance ordering between ordered and unordered with-replacement sampling** (`2 ≤ b`,
`1 ≤ #S`, and non-constant `v`). -/
theorem tuple_var_lt_sym_var {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb : 2 ≤ b) (hS : 1 ≤ #S) {v : α → E} (hv : ∃ r ∈ S, v r ≠ miniBatchAvg v S) :
    ((#S : ℝ) ^ b)⁻¹ *
        ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
          ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2 <
      (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
        ∑ m ∈ S.sym b, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rw [inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb1 hS v,
    inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq hb1 hS v]
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1_pos : (0 : ℝ) < (#S + 1 : ℝ) := by positivity
  have hcoeff : (b : ℝ)⁻¹ < (#S + b : ℝ) / ((#S + 1 : ℝ) * b) := by
    have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    rw [lt_div_iff₀ (mul_pos hS1_pos hb_pos), mul_comm (b : ℝ)⁻¹, ← div_eq_mul_inv,
      mul_div_cancel_right₀ _ hb_pos.ne']
    linarith
  exact mul_lt_mul_of_pos_right hcoeff (popVar_pos_of_exists_ne hv)

/-- **Strict variance ordering of without-replacement vs unordered multiset sampling** (`2 ≤ b ≤ #S`
and non-constant `v`). -/
theorem powersetCard_var_lt_sym_var {α E : Type*} [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb : 2 ≤ b) (hbS : b ≤ #S) {v : α → E} (hv : ∃ r ∈ S, v r ≠ miniBatchAvg v S) :
    (Nat.choose #S b : ℝ)⁻¹ *
        ∑ B ∈ S.powersetCard b, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2 <
      (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
        ∑ m ∈ S.sym b, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 :=
  (powersetCard_var_lt_tuple_var hb hbS hv).trans (tuple_var_lt_sym_var hb (by omega) hv)

end VarianceComparison

/-! ### Bochner integral bridges under `ProbabilityTheory.uniformOn` -/

section UniformOnIntegrals

private lemma uniformOn_finset_eq_smul_sum_dirac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (A : Finset Ω) :
    uniformOn (A : Set Ω) = (#A : ℝ≥0∞)⁻¹ • ∑ x ∈ A, Measure.dirac x := by
  classical
  ext s hs
  have hsum_dirac : (∑ x ∈ A, Measure.dirac x) s = ∑ x ∈ A, Measure.dirac x s := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert a B ha ih => simp [Finset.sum_insert ha, ih]
  rw [uniformOn, cond_apply A.measurableSet, Measure.count_apply_finset,
    smul_apply, hsum_dirac, smul_eq_mul]
  congr 1
  have hf : ((A.filter (· ∈ s) : Finset Ω) : Set Ω) = (A : Set Ω) ∩ s := by ext x; simp
  rw [← hf, Measure.count_apply_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : x ∈ s <;> simp [Measure.dirac_apply' _ hs, hx]

/-- On any nonempty `A : Finset Ω`, `ProbabilityTheory.uniformOn (A : Set Ω)` is a probability
measure. -/
theorem isProbabilityMeasure_uniformOn_finset {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {A : Finset Ω} (hA : A.Nonempty) :
    IsProbabilityMeasure (uniformOn (A : Set Ω)) :=
  isProbabilityMeasure_uniformOn A.finite_toSet hA

/-- **Bochner integral on a nonempty finite set under `uniformOn`**:
`∫ x, f x ∂uniformOn (A : Set Ω) = (#A : ℝ)⁻¹ • ∑ x ∈ A, f x`. -/
theorem integral_uniformOn_finset {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {A : Finset Ω} (hA : A.Nonempty)
    (f : Ω → F) :
    ∫ x, f x ∂uniformOn (A : Set Ω) = (#A : ℝ)⁻¹ • ∑ x ∈ A, f x := by
  rw [uniformOn_finset_eq_smul_sum_dirac, integral_smul_measure,
    integral_finsetSum_measure (fun x _ ↦ integrable_dirac (by simp))]
  have hpos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hinv : ((#A : ℝ≥0∞)⁻¹).toReal = (#A : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
  rw [Finset.sum_congr rfl (fun x _ ↦ integral_dirac f x), hinv]

/-- For `b ≤ #S`, `ProbabilityTheory.uniformOn (S.powersetCard b : Set (Finset α))` is a
probability measure. -/
theorem isProbabilityMeasure_uniformOn_powersetCard {α : Type*}
    [MeasurableSingletonClass (Finset α)] {S : Finset α} {b : ℕ} (hbS : b ≤ #S) :
    IsProbabilityMeasure (uniformOn (S.powersetCard b : Set (Finset α))) :=
  isProbabilityMeasure_uniformOn_finset (Finset.powersetCard_nonempty.mpr hbS)

/-- **Bochner expectation bridge for uniform without-replacement mini-batch sampling**
(`1 ≤ b ≤ #S`). -/
theorem integral_uniformOn_powersetCard_miniBatchAvg {α E : Type*}
    [MeasurableSingletonClass (Finset α)] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {S : Finset α} {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) :
    ∫ B, miniBatchAvg v B ∂uniformOn (S.powersetCard b : Set (Finset α)) = miniBatchAvg v S := by
  rw [integral_uniformOn_finset (Finset.powersetCard_nonempty.mpr hbS), Finset.card_powersetCard]
  exact miniBatchAvg_powersetCard_eq hb1 hbS v

/-- **Bochner variance bridge for uniform without-replacement mini-batch sampling** (`1 ≤ b ≤ #S`,
`2 ≤ #S`). -/
theorem integral_uniformOn_powersetCard_norm_sub_sq {α E : Type*}
    [MeasurableSingletonClass (Finset α)] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset α} {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S) (hS2 : 2 ≤ #S) (v : α → E) :
    ∫ B, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (S.powersetCard b : Set (Finset α)) =
      ((#S - b : ℝ) / ((#S - 1 : ℝ) * b)) *
        ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by
  rw [integral_uniformOn_finset (Finset.powersetCard_nonempty.mpr hbS), Finset.card_powersetCard,
    smul_eq_mul]
  exact inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq hb1 hbS hS2 v

/-- **Universal Bochner variance upper bound for uniform without-replacement mini-batch sampling**
(`1 ≤ b ≤ #S`). -/
theorem integral_uniformOn_powersetCard_norm_sub_sq_le {α E : Type*}
    [MeasurableSingletonClass (Finset α)] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset α} {b : ℕ} (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) :
    ∫ B, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (S.powersetCard b : Set (Finset α)) ≤
      ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) / (b : ℝ) := by
  rw [integral_uniformOn_finset (Finset.powersetCard_nonempty.mpr hbS), Finset.card_powersetCard,
    smul_eq_mul]
  exact inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le hb1 hbS v

/-- For `1 ≤ #S`,
`ProbabilityTheory.uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α))` is a
probability measure. -/
theorem isProbabilityMeasure_uniformOn_piFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Finset α} (hS : 1 ≤ #S) (b : ℕ) :
    IsProbabilityMeasure (uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α))) :=
  isProbabilityMeasure_uniformOn_finset
    (Finset.Nonempty.piFinset_const (Finset.card_pos.mp hS))

/-- **Bochner expectation bridge for ordered-tuple mini-batch sampling with replacement** (`1 ≤ b`,
`1 ≤ #S`). -/
theorem integral_uniformOn_piFinset_tupleMiniBatchAvg {α E : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Finset α} {b : ℕ} (hb : 1 ≤ b) (hS : 1 ≤ #S)
    (v : α → E) :
    ∫ τ, tupleMiniBatchAvg v τ
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α)) =
      miniBatchAvg v S := by
  rw [integral_uniformOn_finset (Finset.Nonempty.piFinset_const (Finset.card_pos.mp hS)),
    Fintype.card_piFinset_const, Nat.cast_pow]
  exact tupleMiniBatchAvg_piFinset_eq hb hS v

/-- **Bochner variance bridge for ordered-tuple mini-batch sampling with replacement** (`1 ≤ b`,
`1 ≤ #S`). -/
theorem integral_uniformOn_piFinset_norm_sub_sq {α E : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ} (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    ∫ τ, ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α)) =
      (b : ℝ)⁻¹ * ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by
  rw [integral_uniformOn_finset (Finset.Nonempty.piFinset_const (Finset.card_pos.mp hS)),
    Fintype.card_piFinset_const, Nat.cast_pow, smul_eq_mul]
  exact inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb hS v

/-- For `1 ≤ #S`, `ProbabilityTheory.uniformOn (S.sym b : Set (Sym α b))` is a probability
measure. -/
theorem isProbabilityMeasure_uniformOn_sym {α : Type*} [DecidableEq α]
    {b : ℕ} [MeasurableSpace (Sym α b)] [MeasurableSingletonClass (Sym α b)] {S : Finset α}
    (hS : 1 ≤ #S) :
    IsProbabilityMeasure (uniformOn (S.sym b : Set (Sym α b))) :=
  isProbabilityMeasure_uniformOn_finset ((Finset.card_pos.mp hS).sym b)

/-- **Bochner expectation bridge for unordered multiset mini-batch sampling with replacement**
(`1 ≤ b`, `1 ≤ #S`). -/
theorem integral_uniformOn_sym_symMiniBatchAvg {α E : Type*} [DecidableEq α]
    {b : ℕ} [MeasurableSpace (Sym α b)] [MeasurableSingletonClass (Sym α b)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {S : Finset α}
    (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    ∫ m, symMiniBatchAvg v m ∂uniformOn (S.sym b : Set (Sym α b)) = miniBatchAvg v S := by
  rw [integral_uniformOn_finset ((Finset.card_pos.mp hS).sym b), card_sym_eq_choose_aux]
  exact symMiniBatchAvg_sym_eq hb hS v

/-- **Bochner variance bridge for unordered multiset mini-batch sampling with replacement**
(`1 ≤ b`, `1 ≤ #S`). -/
theorem integral_uniformOn_sym_norm_sub_sq {α E : Type*} [DecidableEq α]
    {b : ℕ} [MeasurableSpace (Sym α b)] [MeasurableSingletonClass (Sym α b)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α}
    (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    ∫ m, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 ∂uniformOn (S.sym b : Set (Sym α b)) =
      ((#S + b : ℝ) / ((#S + 1 : ℝ) * b)) *
        ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖v r - miniBatchAvg v S‖ ^ 2) := by
  rw [integral_uniformOn_finset ((Finset.card_pos.mp hS).sym b), card_sym_eq_choose_aux,
    smul_eq_mul]
  exact inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq hb hS v

/-- **Bochner integral non-strict variance ordering (without replacement vs ordered tuple)**
(`1 ≤ b ≤ #S`). -/
theorem integral_uniformOn_powersetCard_var_le_piFinset {α E : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSingletonClass (Finset α)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb1 : 1 ≤ b) (hbS : b ≤ #S) (v : α → E) :
    ∫ B, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (S.powersetCard b : Set (Finset α)) ≤
      ∫ τ, ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α)) := by
  rw [integral_uniformOn_piFinset_norm_sub_sq hb1 (hb1.trans hbS) v, mul_comm (b : ℝ)⁻¹,
    ← div_eq_mul_inv]
  exact integral_uniformOn_powersetCard_norm_sub_sq_le hb1 hbS v

/-- **Bochner integral non-strict variance ordering (ordered tuple vs unordered multiset)**
(`1 ≤ b`, `1 ≤ #S`). -/
theorem integral_uniformOn_piFinset_var_le_sym {α E : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {b : ℕ} [MeasurableSpace (Sym α b)] [MeasurableSingletonClass (Sym α b)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α}
    (hb : 1 ≤ b) (hS : 1 ≤ #S) (v : α → E) :
    ∫ τ, ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α)) ≤
      ∫ m, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 ∂uniformOn (S.sym b : Set (Sym α b)) := by
  rw [integral_uniformOn_piFinset_norm_sub_sq hb hS v, integral_uniformOn_sym_norm_sub_sq hb hS v,
    ← inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb hS v,
    ← inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq hb hS v]
  exact tuple_var_le_sym_var hb hS v

/-- **Bochner integral strict variance ordering (without replacement vs ordered tuple)**
(`2 ≤ b ≤ #S` and non-constant `v`). -/
theorem integral_uniformOn_powersetCard_var_lt_piFinset {α E : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSingletonClass (Finset α)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α} {b : ℕ}
    (hb : 2 ≤ b) (hbS : b ≤ #S) {v : α → E} (hv : ∃ r ∈ S, v r ≠ miniBatchAvg v S) :
    ∫ B, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (S.powersetCard b : Set (Finset α)) <
      ∫ τ, ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α)) := by
  have hb1 : 1 ≤ b := by omega
  have hS2 : 2 ≤ #S := by omega
  rw [integral_uniformOn_powersetCard_norm_sub_sq hb1 hbS hS2 v,
    integral_uniformOn_piFinset_norm_sub_sq hb1 (by omega) v,
    ← inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq hb1 hbS hS2 v,
    ← inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb1 (by omega) v]
  exact powersetCard_var_lt_tuple_var hb hbS hv

/-- **Bochner integral strict variance ordering (ordered tuple vs unordered multiset)** (`2 ≤ b`,
`1 ≤ #S`, and non-constant `v`). -/
theorem integral_uniformOn_piFinset_var_lt_sym {α E : Type*} [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {b : ℕ} [MeasurableSpace (Sym α b)] [MeasurableSingletonClass (Sym α b)]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Finset α}
    (hb : 2 ≤ b) (hS : 1 ≤ #S) {v : α → E} (hv : ∃ r ∈ S, v r ≠ miniBatchAvg v S) :
    ∫ τ, ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → α)) <
      ∫ m, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2 ∂uniformOn (S.sym b : Set (Sym α b)) := by
  have hb1 : 1 ≤ b := by omega
  rw [integral_uniformOn_piFinset_norm_sub_sq hb1 hS v,
    integral_uniformOn_sym_norm_sub_sq hb1 hS v,
    ← inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq hb1 hS v,
    ← inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq hb1 hS v]
  exact tuple_var_lt_sym_var hb hS hv

end UniformOnIntegrals

/-! ### Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def batchWitnessVec : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  | 2 => (3 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma batchWitnessVec_injective : Function.Injective batchWitnessVec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [batchWitnessVec, PiLp.ext_iff] at hij ⊢

private lemma batchWitnessVec_mean :
    miniBatchAvg batchWitnessVec Finset.univ =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three]
  ext i
  fin_cases i <;> simp [batchWitnessVec, PiLp.add_apply]

private lemma batchWitnessVec_popVar :
    ((#(Finset.univ : Finset (Fin 3)) : ℝ)⁻¹ *
        ∑ r : Fin 3, ‖batchWitnessVec r - miniBatchAvg batchWitnessVec Finset.univ‖ ^ 2) = 4 := by
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three, batchWitnessVec_mean]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply,
    batchWitnessVec, PiLp.zero_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  norm_num

/-- **Nontrivial witness of the strict variance ordering across all three mini-batch sampling
schemes on `EuclideanSpace ℝ (Fin 2)`**: for `S = {(0, 0), (3, 0), (0, 3)}` (`#S = 3`) and
`b = 2`, the without-replacement, ordered with-replacement, and unordered multiset mini-batch
variances take the exact strictly increasing values `1 < 2 < 5 / 2`. -/
theorem exists_nontrivial_batchSampling_variance_ordering :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (b : ℕ),
      #S = 3 ∧ b = 2 ∧
      miniBatchAvg id S =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      ((#S : ℝ)⁻¹ * ∑ r ∈ S, ‖id r - miniBatchAvg id S‖ ^ 2) = 4 ∧
      (Nat.choose #S b : ℝ)⁻¹ *
          ∑ B ∈ S.powersetCard b, ‖miniBatchAvg id B - miniBatchAvg id S‖ ^ 2 = 1 ∧
      ((#S : ℝ) ^ b)⁻¹ *
          ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
            ‖tupleMiniBatchAvg id τ - miniBatchAvg id S‖ ^ 2 = 2 ∧
      (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
          ∑ m ∈ S.sym b, ‖symMiniBatchAvg id m - miniBatchAvg id S‖ ^ 2 = 5 / 2 ∧
      (Nat.choose #S b : ℝ)⁻¹ *
          ∑ B ∈ S.powersetCard b, ‖miniBatchAvg id B - miniBatchAvg id S‖ ^ 2 <
        ((#S : ℝ) ^ b)⁻¹ *
          ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
            ‖tupleMiniBatchAvg id τ - miniBatchAvg id S‖ ^ 2 ∧
      ((#S : ℝ) ^ b)⁻¹ *
          ∑ τ ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
            ‖tupleMiniBatchAvg id τ - miniBatchAvg id S‖ ^ 2 <
        (Nat.choose (#S + b - 1) b : ℝ)⁻¹ *
          ∑ m ∈ S.sym b, ‖symMiniBatchAvg id m - miniBatchAvg id S‖ ^ 2 := by
  classical
  let f : Fin 3 ↪ EuclideanSpace ℝ (Fin 2) := ⟨batchWitnessVec, batchWitnessVec_injective⟩
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.map f
  have hS_card : #S = 3 := by simp [S]
  have hmean : miniBatchAvg id S =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [miniBatchAvg_def, hS_card, show ∑ r ∈ S, id r = ∑ i : Fin 3, batchWitnessVec i from by
      simp [S, f, Finset.sum_map]]
    simpa [miniBatchAvg_def] using batchWitnessVec_mean
  have hpop : (#S : ℝ)⁻¹ * ∑ r ∈ S, ‖id r - miniBatchAvg id S‖ ^ 2 = 4 := by
    rw [hS_card, show ∑ r ∈ S, ‖id r - miniBatchAvg id S‖ ^ 2 =
      ∑ i : Fin 3, ‖batchWitnessVec i - miniBatchAvg batchWitnessVec Finset.univ‖ ^ 2 from by
        rw [hmean, ← batchWitnessVec_mean]; simp [S, f, Finset.sum_map]]
    simpa using batchWitnessVec_popVar
  have hvar1 : (Nat.choose #S 2 : ℝ)⁻¹ *
      ∑ B ∈ S.powersetCard 2, ‖miniBatchAvg id B - miniBatchAvg id S‖ ^ 2 = 1 := by
    rw [inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq (by omega) (by omega)
      (by omega) id, hpop, hS_card]
    norm_num
  have hvar2 : ((#S : ℝ) ^ 2)⁻¹ *
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin 2 ↦ S),
        ‖tupleMiniBatchAvg id τ - miniBatchAvg id S‖ ^ 2 = 2 := by
    rw [inv_pow_mul_sum_piFinset_norm_tupleMiniBatchAvg_sub_sq_eq (by omega) (by omega) id, hpop]
    norm_num
  have hvar3 : (Nat.choose (#S + 2 - 1) 2 : ℝ)⁻¹ *
      ∑ m ∈ S.sym 2, ‖symMiniBatchAvg id m - miniBatchAvg id S‖ ^ 2 = 5 / 2 := by
    rw [inv_choose_mul_sum_sym_norm_symMiniBatchAvg_sub_sq_eq (by omega) (by omega) id,
      hpop, hS_card]
    norm_num
  refine ⟨S, 2, hS_card, rfl, hmean, hpop, hvar1, hvar2, hvar3, ?_, ?_⟩
  · rw [hvar1, hvar2]; norm_num
  · rw [hvar2, hvar3]; norm_num

/-- **Bochner integral witness of the strict variance ordering under `ProbabilityTheory.uniformOn`**
on `Fin 3` valued in `EuclideanSpace ℝ (Fin 2)` with `b = 2`: all three uniform batch measures are
probability measures with expectation `(1, 1)` and Bochner variances `1 < 2 < 5 / 2`. -/
theorem exists_nontrivial_batchSampling_uniformOn_ordering :
    ∃ (S : Finset (Fin 3)) (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (b : ℕ)
      (_ : MeasurableSpace (Sym (Fin 3) b)) (_ : MeasurableSingletonClass (Sym (Fin 3) b)),
      #S = 3 ∧ b = 2 ∧
      IsProbabilityMeasure (uniformOn (S.powersetCard b : Set (Finset (Fin 3)))) ∧
      IsProbabilityMeasure
        (uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → Fin 3))) ∧
      IsProbabilityMeasure (uniformOn (S.sym b : Set (Sym (Fin 3) b))) ∧
      (∫ B, miniBatchAvg v B ∂uniformOn (S.powersetCard b : Set (Finset (Fin 3)))) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      (∫ τ, tupleMiniBatchAvg v τ
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → Fin 3))) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      (∫ m, symMiniBatchAvg v m ∂uniformOn (S.sym b : Set (Sym (Fin 3) b))) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      (∫ B, ‖miniBatchAvg v B - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (S.powersetCard b : Set (Finset (Fin 3)))) = 1 ∧
      (∫ τ, ‖tupleMiniBatchAvg v τ - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (Fintype.piFinset (fun _ : Fin b ↦ S) : Set (Fin b → Fin 3))) = 2 ∧
      (∫ m, ‖symMiniBatchAvg v m - miniBatchAvg v S‖ ^ 2
        ∂uniformOn (S.sym b : Set (Sym (Fin 3) b))) = 5 / 2 := by
  let : MeasurableSpace (Sym (Fin 3) 2) := ⊤
  let S : Finset (Fin 3) := Finset.univ
  have hS_card : #S = 3 := by decide
  refine ⟨S, batchWitnessVec, 2, inferInstance, inferInstance, hS_card, rfl,
    isProbabilityMeasure_uniformOn_powersetCard (by omega),
    isProbabilityMeasure_uniformOn_piFinset (by omega) 2,
    isProbabilityMeasure_uniformOn_sym (b := 2) (by omega),
    (integral_uniformOn_powersetCard_miniBatchAvg (by omega) (by omega) _).trans
      batchWitnessVec_mean,
    (integral_uniformOn_piFinset_tupleMiniBatchAvg (by omega) (by omega) _).trans
      batchWitnessVec_mean,
    (integral_uniformOn_sym_symMiniBatchAvg (by omega) (by omega) _).trans
      batchWitnessVec_mean,
    ?_, ?_, ?_⟩
  · rw [integral_uniformOn_powersetCard_norm_sub_sq (by omega) (by omega) (by omega),
      batchWitnessVec_popVar, hS_card]; norm_num
  · rw [integral_uniformOn_piFinset_norm_sub_sq (by omega) (by omega), batchWitnessVec_popVar]
    norm_num
  · rw [integral_uniformOn_sym_norm_sub_sq (by omega) (by omega), batchWitnessVec_popVar, hS_card]
    norm_num

end Witnesses

end ProbabilityTheory
