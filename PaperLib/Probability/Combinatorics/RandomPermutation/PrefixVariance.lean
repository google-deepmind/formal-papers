module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Prefix-Mean and Tail-Sum Variance Identities for Uniform Random Permutations

Exact second-moment formulas and variance identities for without-replacement prefix sums,
prefix means, and suffix sums under `Equiv.Perm.uniformMeasure` on finite symmetric groups:

1. **Subset expectation and second moments (`Equiv.Perm.uniformMeasure α`)**: Expectations of
   subset sums and means on finite types, and the centered subset-sum variance for
   `‖∑ j ∈ s, u (σ j)‖ ^ 2` when `∑ i : α, u i = 0`.
2. **Prefix-sum and prefix-mean variance on `Fin n`**: Exact formulas
   `Equiv.Perm.integral_prefixSum_sub_sq` and `Equiv.Perm.integral_prefixMean_sub_sq` (plus
   centered-vector, `Finset.filter`, and subtype variants) with factor `(n - k) / (k * (n - 1))`.
3. **Epoch prefix-mean and tail-sum variance identities**: Weighted epoch prefix-mean identity
   `Equiv.Perm.integral_sum_prefixMean_sub_sq`, upper bounds (`n / 6` and `1 / 4`), cumulative
   prefix-sum variance `Equiv.Perm.integral_sum_prefixSum_sub_sq`, and suffix-sum variance
   `Equiv.Perm.integral_sum_tail_sq` with factor `n * (n + 1) / 6`.
4. **Concrete witnesses on `Fin 2` and `Fin 3`**: Explicit real-valued evaluations and active
   probability-space witnesses on `Perm (Fin 2)` and `Perm (Fin 3)`.

## Main declarations

- Subset moments: `Equiv.Perm.integral_sum_uniformMeasure`,
  `Equiv.Perm.integral_mean_uniformMeasure`,
  `Equiv.Perm.integral_sum_norm_sq_uniformMeasure_of_sum_eq_zero`,
  `Equiv.Perm.integral_mean_norm_sq_uniformMeasure_of_sum_eq_zero`.
- Prefix variance (`Fin n`): `Equiv.Perm.integral_prefixSum_sub_sq`,
  `Equiv.Perm.integral_prefixMean_sub_sq`,
  `Equiv.Perm.integral_prefixMean_sub_sq_of_sum_eq_nsmul`,
  `Equiv.Perm.integral_prefixMean_sub_sq_of_sum_sub_eq_zero`,
  `Equiv.Perm.integral_prefixMean_filter_sub_sq`, `Equiv.Perm.integral_prefixMean_subtype_sub_sq`.
- Epoch and tail variance: `Equiv.Perm.integral_sum_prefixMean_sub_sq`,
  `Equiv.Perm.integral_sum_prefixMean_sub_sq_le`, `Equiv.Perm.integral_sum_prefixSum_sub_sq`,
  `Equiv.Perm.integral_sum_tail_sq`, `Equiv.Perm.prefixVariance_fin_two`,
  `Equiv.Perm.prefixVariance_fin_three`.

## References

* Qi He, Peiran Yu, Ziyi Chen, Heng Huang, *Revisiting Convergence: Shuffling Complexity Beyond
  Lipschitz Smoothness*, arXiv:2507.08913 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Finset RealInnerProductSpace

namespace Equiv.Perm

section MarginalHelpers

private lemma integral_ite_eq_uniformMeasure_real {β : Type*} [Finite β]
    [MeasurableSpace (Perm β)] [MeasurableSingletonClass (Perm β)] (P : Perm β → Prop)
    [DecidablePred P] :
    ∫ σ, (if P σ then (1 : ℝ) else 0) ∂uniformMeasure β =
      (uniformMeasure β).real {σ : Perm β | P σ} := by
  have heq : (fun σ : Perm β ↦ if P σ then (1 : ℝ) else 0) =
      {σ : Perm β | P σ}.indicator (1 : Perm β → ℝ) := by
    ext σ; by_cases h : P σ <;> simp [h]
  rw [heq, integral_indicator_one (_root_.Set.Finite.measurableSet (_root_.Set.toFinite _))]

private lemma integral_apply_uniformMeasure_gen {α E : Type*} [Fintype α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : α → E) (i : α) :
    ∫ σ, f (σ i) ∂uniformMeasure α = (Fintype.card α : ℝ)⁻¹ • ∑ r : α, f r := by
  classical
  have hpart (σ : Perm α) : f (σ i) = ∑ r : α, (if σ i = r then (1 : ℝ) else 0) • f r := by
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro r _ hri; simp [hri.symm]
    · simp
  simp_rw [hpart]
  rw [integral_finsetSum _ fun r _ ↦ integrable_uniformMeasure _]
  have hterm (r : α) : ∫ σ, (if σ i = r then (1 : ℝ) else 0) • f r ∂uniformMeasure α =
      (Fintype.card α : ℝ)⁻¹ • f r := by
    rw [integral_smul_const, integral_ite_eq_uniformMeasure_real, uniformMeasure_real_apply_eq]
  simp_rw [hterm, ← Finset.smul_sum]

private lemma integral_apply_uniformMeasure_real {α : Type*} [Fintype α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] (f : α → ℝ) (i : α) :
    ∫ σ, f (σ i) ∂uniformMeasure α = (Fintype.card α : ℝ)⁻¹ * ∑ r : α, f r := by
  simpa [smul_eq_mul] using integral_apply_uniformMeasure_gen f i

private lemma integral_apply_pair_uniformMeasure_real {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]
    (hcard : 2 ≤ Fintype.card α) (f : α → α → ℝ) {i j : α} (hij : i ≠ j) :
    ∫ σ, f (σ i) (σ j) ∂uniformMeasure α =
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
        ∑ r : α, ∑ s ∈ Finset.univ.erase r, f r s := by
  classical
  have hpart (σ : Perm α) : f (σ i) (σ j) =
      ∑ r : α, ∑ s ∈ Finset.univ.erase r, f r s * if σ i = r ∧ σ j = s then 1 else 0 := by
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single (σ j)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hm
        exact (hm (Finset.mem_erase.mpr ⟨σ.injective.ne hij.symm, Finset.mem_univ _⟩)).elim
    · intro r _ hri; exact Finset.sum_eq_zero fun s _ ↦ by simp [hri.symm]
    · simp
  simp_rw [hpart]
  rw [integral_finsetSum _ fun r _ ↦ integrable_uniformMeasure _]
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hrow (r : α) :
      (∫ σ, ∑ s ∈ Finset.univ.erase r,
          f r s * (if σ i = r ∧ σ j = s then (1 : ℝ) else 0) ∂uniformMeasure α) =
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ *
          ∑ s ∈ Finset.univ.erase r, f r s := by
    rw [integral_finsetSum _ fun s _ ↦ integrable_uniformMeasure _]
    have hterm : ∀ s ∈ Finset.univ.erase r,
        (∫ σ, f r s * (if σ i = r ∧ σ j = s then (1 : ℝ) else 0) ∂uniformMeasure α) =
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ * f r s := by
      intro s hs
      have hsr : r ≠ s := (Finset.mem_erase.mp hs).1.symm
      rw [integral_const_mul, integral_ite_eq_uniformMeasure_real,
        uniformMeasure_real_apply_pair_eq hij hsr, one_div, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp_rw [hrow, ← Finset.mul_sum]

end MarginalHelpers

section SubsetSecondMoment

variable {α E : Type*} [Fintype α] [MeasurableSpace (Perm α)]
variable [MeasurableSingletonClass (Perm α)]

/-- Expected value of a subset sum $\sum_{j \in s} v(\sigma(j))$ under
`Equiv.Perm.uniformMeasure α`. -/
theorem integral_sum_uniformMeasure [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset α) (v : α → E) :
    ∫ σ : Perm α, ∑ j ∈ s, v (σ j) ∂uniformMeasure α =
      ((#s : ℝ) / (Fintype.card α : ℝ)) • ∑ i : α, v i := by
  rw [integral_finsetSum _ fun j _ ↦ integrable_uniformMeasure _]
  have hterm (j : α) : ∫ σ : Perm α, v (σ j) ∂uniformMeasure α =
      (Fintype.card α : ℝ)⁻¹ • ∑ i : α, v i := integral_apply_uniformMeasure_gen v j
  simp_rw [hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ (#s), smul_smul]
  rw [div_eq_mul_inv, mul_comm (#s : ℝ)]

/-- Expected value of a nonempty subset mean $|s|^{-1} \sum_{j \in s} v(\sigma(j))$ under
`Equiv.Perm.uniformMeasure α`. -/
theorem integral_mean_uniformMeasure [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Finset α} (hs : s.Nonempty) (v : α → E) :
    ∫ σ : Perm α, ((#s : ℝ)⁻¹) • ∑ j ∈ s, v (σ j) ∂uniformMeasure α =
      (Fintype.card α : ℝ)⁻¹ • ∑ i : α, v i := by
  rw [integral_smul, integral_sum_uniformMeasure, smul_smul]
  have hcard : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Exact second moment of a centered subset sum $\sum_{j \in s} u(\sigma(j))$ under
`Equiv.Perm.uniformMeasure α` when $|\alpha| \ge 2$ and $\sum_{i \in \alpha} u(i) = 0$. -/
theorem integral_sum_norm_sq_uniformMeasure_of_sum_eq_zero [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hcard : 2 ≤ Fintype.card α) (s : Finset α) {u : α → E}
    (hu : ∑ i : α, u i = 0) :
    ∫ σ : Perm α, ‖∑ j ∈ s, u (σ j)‖ ^ 2 ∂uniformMeasure α =
      (((#s : ℝ) * ((Fintype.card α : ℝ) - (#s : ℝ))) / ((Fintype.card α : ℝ) - 1)) *
        ((Fintype.card α : ℝ)⁻¹ * ∑ i : α, ‖u i‖ ^ 2) := by
  classical
  have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hexpand (σ : Perm α) : ‖∑ j ∈ s, u (σ j)‖ ^ 2 =
      (∑ j ∈ s, ‖u (σ j)‖ ^ 2) + ∑ j ∈ s, ∑ l ∈ s.erase j, ⟪u (σ j), u (σ l)⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hsplit (j : α) (hj : j ∈ s) : ⟪u (σ j), ∑ l ∈ s, u (σ l)⟫ =
        ‖u (σ j)‖ ^ 2 + ∑ l ∈ s.erase j, ⟪u (σ j), u (σ l)⟫ := by
      rw [inner_sum, ← Finset.add_sum_erase s (fun l ↦ ⟪u (σ j), u (σ l)⟫) hj,
        real_inner_self_eq_norm_sq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp_rw [hexpand]
  rw [integral_add (integrable_uniformMeasure _) (integrable_uniformMeasure _),
    integral_finsetSum _ fun _ _ ↦ integrable_uniformMeasure _,
    integral_finsetSum _ fun _ _ ↦ integrable_uniformMeasure _]
  have hdiag (j : α) : ∫ σ : Perm α, ‖u (σ j)‖ ^ 2 ∂uniformMeasure α =
      (Fintype.card α : ℝ)⁻¹ * ∑ r : α, ‖u r‖ ^ 2 :=
    integral_apply_uniformMeasure_real (fun r ↦ ‖u r‖ ^ 2) j
  have hinner_off :
      (∑ r : α, ∑ r' ∈ Finset.univ.erase r, ⟪u r, u r'⟫) = -∑ r : α, ‖u r‖ ^ 2 := by
    have hrow (r : α) : ∑ r' ∈ Finset.univ.erase r, ⟪u r, u r'⟫ = -‖u r‖ ^ 2 := by
      have hsub : ∑ r' ∈ Finset.univ.erase r, u r' = -u r := by
        have hadd := Finset.add_sum_erase Finset.univ u (Finset.mem_univ r)
        rw [hu] at hadd; exact eq_neg_of_add_eq_zero_right hadd
      rw [← inner_sum, hsub, inner_neg_right, real_inner_self_eq_norm_sq]
    simp_rw [hrow, Finset.sum_neg_distrib]
  have hoff (j : α) (hj : j ∈ s) :
      (∫ σ : Perm α, ∑ l ∈ s.erase j, ⟪u (σ j), u (σ l)⟫ ∂uniformMeasure α) =
        ((#s : ℝ) - 1) *
          (((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ * -∑ r : α, ‖u r‖ ^ 2) := by
    rw [integral_finsetSum _ fun _ _ ↦ integrable_uniformMeasure _]
    have hterm : ∀ l ∈ s.erase j, ∫ σ : Perm α, ⟪u (σ j), u (σ l)⟫ ∂uniformMeasure α =
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))⁻¹ * -∑ r : α, ‖u r‖ ^ 2 := by
      intro l hl
      have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
      rw [integral_apply_pair_uniformMeasure_real hcard (fun r r' ↦ ⟪u r, u r'⟫) hjl, hinner_off]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj,
      Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
  rw [Finset.sum_congr rfl (fun j _ ↦ hdiag j), Finset.sum_congr rfl hoff]
  simp only [Finset.sum_const, nsmul_eq_mul]
  set N : ℝ := (Fintype.card α : ℝ)
  set k : ℝ := (#s : ℝ)
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hcard
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  field_simp [hN0, hN1]; ring

/-- Exact second moment of a nonempty centered subset mean $|s|^{-1} \sum_{j \in s} u(\sigma(j))$
under `Equiv.Perm.uniformMeasure α` when $|\alpha| \ge 2$ and $\sum_{i \in \alpha} u(i) = 0$. -/
theorem integral_mean_norm_sq_uniformMeasure_of_sum_eq_zero [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hcard : 2 ≤ Fintype.card α) {s : Finset α} (hs : s.Nonempty)
    {u : α → E} (hu : ∑ i : α, u i = 0) :
    ∫ σ : Perm α, ‖((#s : ℝ)⁻¹) • ∑ j ∈ s, u (σ j)‖ ^ 2 ∂uniformMeasure α =
      (((Fintype.card α : ℝ) - (#s : ℝ)) / ((#s : ℝ) * ((Fintype.card α : ℝ) - 1))) *
        ((Fintype.card α : ℝ)⁻¹ * ∑ i : α, ‖u i‖ ^ 2) := by
  have hk0 : (#s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hnorm (σ : Perm α) :
      ‖((#s : ℝ)⁻¹) • ∑ j ∈ s, u (σ j)‖ ^ 2 = (#s : ℝ)⁻¹ ^ 2 * ‖∑ j ∈ s, u (σ j)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hnorm]
  rw [integral_const_mul, integral_sum_norm_sq_uniformMeasure_of_sum_eq_zero hcard s hu]
  have hN1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.ofNat_le_cast.mpr hcard; linarith
  field_simp [hk0, hN1]

end SubsetSecondMoment

section PrefixVarianceFin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_castLE_eq_sum_map {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (f : Fin n → M) :
    ∑ j : Fin k, f (Fin.castLE hk j) = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk), f j := by
  rw [Finset.sum_map]; rfl

private lemma map_castLEEmb_eq_filter {n k : ℕ} (hk : k ≤ n) :
    Finset.univ.map (Fin.castLEEmb hk) = Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) := by
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply, true_and, Finset.mem_filter]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩⟩

private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    #(Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)) = k := by
  rw [← map_castLEEmb_eq_filter hk, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_sub_eq_zero_iff_sum_eq_nsmul (n : ℕ) (v : Fin n → E) (c : E) :
    ∑ i : Fin n, (v i - c) = 0 ↔ ∑ i : Fin n, v i = (n : ℝ) • c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul ℝ n c, sub_eq_zero]

/-- Exact second moment of the unnormalized prefix sum $\sum_{j < k} v(\sigma(j)) - k \cdot c$
under `Equiv.Perm.uniformMeasure (Fin n)` when $n \ge 2$, $k \le n$, and
$\sum_i v(i) = n \cdot c$. -/
theorem integral_prefixSum_sub_sq {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, v i = (n : ℝ) • c) :
    ∫ σ : Perm (Fin n),
      ‖(∑ j : Fin k, v (σ (Fin.castLE hk j))) - (k : ℝ) • c‖ ^ 2
      ∂(uniformMeasure (Fin n)) =
      (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  have hsum_zero : ∑ i : Fin n, (v i - c) = 0 :=
    (sum_sub_eq_zero_iff_sum_eq_nsmul n v c).mpr hc
  have hrew (σ : Perm (Fin n)) : (∑ j : Fin k, v (σ (Fin.castLE hk j))) - (k : ℝ) • c =
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb hk), (v (σ j) - c) := by
    rw [← sum_castLE_eq_sum_map hk (fun j ↦ v (σ j) - c), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℝ k c]
  simp_rw [hrew]
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hres := integral_sum_norm_sq_uniformMeasure_of_sum_eq_zero hcard
    (Finset.univ.map (Fin.castLEEmb hk)) hsum_zero
  simpa [Finset.card_map, Fintype.card_fin] using hres

/-- Centered-summand variant of `Equiv.Perm.integral_prefixSum_sub_sq` with hypothesis
$\sum_i (v(i) - c) = 0$. -/
theorem integral_prefixSum_sub_sq_of_sum_sub_eq_zero {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∫ σ : Perm (Fin n),
      ‖∑ j : Fin k, (v (σ (Fin.castLE hk j)) - c)‖ ^ 2 ∂(uniformMeasure (Fin n)) =
      (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  have hc' := (sum_sub_eq_zero_iff_sum_eq_nsmul n v c).mp hc
  have hrew (σ : Perm (Fin n)) : ∑ j : Fin k, (v (σ (Fin.castLE hk j)) - c) =
      (∑ j : Fin k, v (σ (Fin.castLE hk j))) - (k : ℝ) • c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul ℝ k c]
  simp_rw [hrew]; exact integral_prefixSum_sub_sq hn hk v c hc'

/-- Exact without-replacement prefix-mean variance under `Equiv.Perm.uniformMeasure (Fin n)` with
centering vector `c` satisfying $\sum_i v(i) = n \cdot c$. -/
theorem integral_prefixMean_sub_sq_of_sum_eq_nsmul {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, v i = (n : ℝ) • c) :
    ∫ σ : Perm (Fin n),
      ‖((k : ℝ)⁻¹) • (∑ j : Fin k, v (σ (Fin.castLE hk j))) - c‖ ^ 2
      ∂(uniformMeasure (Fin n)) =
      (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hrew (σ : Perm (Fin n)) : ‖((k : ℝ)⁻¹) • (∑ j : Fin k, v (σ (Fin.castLE hk j))) - c‖ ^ 2 =
      (k : ℝ)⁻¹ ^ 2 * ‖(∑ j : Fin k, v (σ (Fin.castLE hk j))) - (k : ℝ) • c‖ ^ 2 := by
    have hsmul : ((k : ℝ)⁻¹) • (∑ j : Fin k, v (σ (Fin.castLE hk j))) - c =
        ((k : ℝ)⁻¹) • ((∑ j : Fin k, v (σ (Fin.castLE hk j))) - (k : ℝ) • c) := by
      rw [smul_sub, inv_smul_smul₀ hk0]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hrew]; rw [integral_const_mul, integral_prefixSum_sub_sq hn hk v c hc]
  field_simp [hk0, hn1]

/-- Centered-summand variant of `Equiv.Perm.integral_prefixMean_sub_sq_of_sum_eq_nsmul` with
hypothesis $\sum_i (v(i) - c) = 0$. -/
theorem integral_prefixMean_sub_sq_of_sum_sub_eq_zero {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ n) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∫ σ : Perm (Fin n),
      ‖((k : ℝ)⁻¹) • ∑ j : Fin k, (v (σ (Fin.castLE hk j)) - c)‖ ^ 2
      ∂(uniformMeasure (Fin n)) =
      (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  have hc' := (sum_sub_eq_zero_iff_sum_eq_nsmul n v c).mp hc
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew (σ : Perm (Fin n)) : ((k : ℝ)⁻¹) • ∑ j : Fin k, (v (σ (Fin.castLE hk j)) - c) =
      ((k : ℝ)⁻¹) • (∑ j : Fin k, v (σ (Fin.castLE hk j))) - c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ k c, smul_sub, inv_smul_smul₀ hk0]
  simp_rw [hrew]; exact integral_prefixMean_sub_sq_of_sum_eq_nsmul hn hk1 hk v c hc'

/-- Exact without-replacement prefix-mean variance around the empirical mean
$\bar{v} = n^{-1} \sum_{i=0}^{n-1} v(i)$ under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_prefixMean_sub_sq {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) :
    ∫ σ : Perm (Fin n),
      ‖((k : ℝ)⁻¹) • (∑ j : Fin k, v (σ (Fin.castLE hk j))) -
        ((n : ℝ)⁻¹) • ∑ i : Fin n, v i‖ ^ 2 ∂(uniformMeasure (Fin n)) =
      (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - ((n : ℝ)⁻¹) • ∑ m : Fin n, v m‖ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact integral_prefixMean_sub_sq_of_sum_eq_nsmul hn hk1 hk v
    (((n : ℝ)⁻¹) • ∑ i : Fin n, v i) (smul_inv_smul₀ hn0 _).symm

/-- `Finset.filter` variant of `Equiv.Perm.integral_prefixMean_sub_sq` summing over
`Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)`. -/
theorem integral_prefixMean_filter_sub_sq {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) :
    ∫ σ : Perm (Fin n),
      ‖((k : ℝ)⁻¹) • (∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), v (σ j)) -
        ((n : ℝ)⁻¹) • ∑ i : Fin n, v i‖ ^ 2 ∂(uniformMeasure (Fin n)) =
      (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - ((n : ℝ)⁻¹) • ∑ m : Fin n, v m‖ ^ 2) := by
  have hrew (σ : Perm (Fin n)) :
      ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), v (σ j) =
        ∑ j : Fin k, v (σ (Fin.castLE hk j)) := by
    rw [sum_castLE_eq_sum_map hk (fun j ↦ v (σ j)), map_castLEEmb_eq_filter hk]
  simp_rw [hrew]; exact integral_prefixMean_sub_sq hn hk1 hk v

/-- Subtype variant of `Equiv.Perm.integral_prefixMean_sub_sq` summing over
`{j : Fin n // (j : ℕ) < k}`. -/
theorem integral_prefixMean_subtype_sub_sq {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) :
    ∫ σ : Perm (Fin n),
      ‖((k : ℝ)⁻¹) • (∑ j : {i : Fin n // (i : ℕ) < k}, v (σ j.val)) -
        ((n : ℝ)⁻¹) • ∑ i : Fin n, v i‖ ^ 2 ∂(uniformMeasure (Fin n)) =
      (((n : ℝ) - (k : ℝ)) / ((k : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - ((n : ℝ)⁻¹) • ∑ m : Fin n, v m‖ ^ 2) := by
  have hrew (σ : Perm (Fin n)) : ∑ j : {i : Fin n // (i : ℕ) < k}, v (σ j.val) =
      ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), v (σ j) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k))
      (by simp) (fun j ↦ v (σ j))]
  simp_rw [hrew]; exact integral_prefixMean_filter_sub_sq hn hk1 hk v

end PrefixVarianceFin

section EpochAndTailVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_range_id_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m hm => rw [Finset.sum_range_succ, hm, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_range_mul_sub_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * ((n : ℝ) - (k : ℝ)) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ m hm =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range m, (k : ℝ) * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) =
          (∑ k ∈ Finset.range m, (k : ℝ) * ((m : ℝ) - (k : ℝ))) +
            ∑ k ∈ Finset.range m, (k : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hsplit, hm, sum_range_id_real m, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_fin_mul_sub_real (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) * ((n : ℝ) - (k : ℝ)) =
      ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) * ((n : ℝ) - (k : ℝ))) n]
  exact sum_range_mul_sub_real n

/-- Exact weighted sum of prefix-mean variances across an epoch (`k : Fin n` form):
for $n \ge 2$ and $\sum_i (v(i) - c) = 0$, the weighted sum equals
$\frac{n + 1}{6 n} \cdot \frac{1}{n}\sum_{i=0}^{n-1} \|v(i) - c\|^2$. -/
theorem integral_sum_prefixMean_sub_sq {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∑ k : Fin n, (if 0 < (k : ℕ) then
      ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        ∫ σ : Perm (Fin n),
          ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), (v (σ (Fin.castLE k.isLt.le j)) - c)‖ ^ 2
          ∂(uniformMeasure (Fin n)) else 0) =
      (((n : ℝ) + 1) / (6 * (n : ℝ))) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hterm (k : Fin n) : (if 0 < (k : ℕ) then ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
      ∫ σ : Perm (Fin n),
        ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), (v (σ (Fin.castLE k.isLt.le j)) - c)‖ ^ 2
        ∂(uniformMeasure (Fin n)) else 0) =
      (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
    split_ifs with hk0
    · have hkℝ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
      rw [integral_prefixMean_sub_sq_of_sum_sub_eq_zero hn hk0 k.isLt.le v c hc, ← mul_assoc]
      congr 1; field_simp [hn0, hn1, hkℝ]
    · have hk_zero : (k : ℕ) = 0 := Nat.eq_zero_of_not_pos hk0; simp [hk_zero]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, sum_fin_mul_sub_real]
  congr 1; field_simp [hn0, hn1]

/-- Upper bound on `Equiv.Perm.integral_sum_prefixMean_sub_sq` by $(n / 6)$ times the empirical
variance. -/
theorem integral_sum_prefixMean_sub_sq_le {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∑ k : Fin n, (if 0 < (k : ℕ) then
      ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        ∫ σ : Perm (Fin n),
          ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), (v (σ (Fin.castLE k.isLt.le j)) - c)‖ ^ 2
          ∂(uniformMeasure (Fin n)) else 0) ≤
      ((n : ℝ) / 6) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  rw [integral_sum_prefixMean_sub_sq hn v c hc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnum : (n : ℝ) + 1 ≤ (n : ℝ) * (n : ℝ) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- Sharp constant upper bound on `Equiv.Perm.integral_sum_prefixMean_sub_sq` by $(1 / 4)$ times
the empirical variance. -/
theorem integral_sum_prefixMean_sub_sq_le_quarter {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∑ k : Fin n, (if 0 < (k : ℕ) then
      ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        ∫ σ : Perm (Fin n),
          ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), (v (σ (Fin.castLE k.isLt.le j)) - c)‖ ^ 2
          ∂(uniformMeasure (Fin n)) else 0) ≤
      (1 / 4 : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  rw [integral_sum_prefixMean_sub_sq hn v c hc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- `Finset.Ico 1 n` variant of `Equiv.Perm.integral_sum_prefixMean_sub_sq` using
`Finset.filter` prefixes. -/
theorem integral_sum_prefixMean_Ico_sub_sq {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∑ k ∈ Finset.Ico 1 n,
      ((k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        ∫ σ : Perm (Fin n),
          ‖((k : ℝ)⁻¹) •
            ∑ j ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), (v (σ j) - c)‖ ^ 2
          ∂(uniformMeasure (Fin n)) =
      (((n : ℝ) + 1) / (6 * (n : ℝ))) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  rw [← integral_sum_prefixMean_sub_sq hn v c hc, ← Finset.sum_filter]
  refine Eq.symm (Finset.sum_bij (fun k _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    fun k _ ↦ ?_)
  congr 2; ext σ; congr 2
  rw [sum_castLE_eq_sum_map k.isLt.le (fun j ↦ v (σ j) - c), map_castLEEmb_eq_filter k.isLt.le]

/-- Exact sum of unnormalized prefix-sum variances over $k \in \{0, \dots, n - 1\}$:
for $n \ge 1$ and $\sum_i (v(i) - c) = 0$, the sum equals
$\frac{n(n + 1)}{6} \cdot \frac{1}{n}\sum_{i=0}^{n-1} \|v(i) - c\|^2$. -/
theorem integral_sum_prefixSum_sub_sq {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∑ k : Fin n, ∫ σ : Perm (Fin n),
        ‖∑ j : Fin (k : ℕ), (v (σ (Fin.castLE k.isLt.le j)) - c)‖ ^ 2
        ∂(uniformMeasure (Fin n)) =
      ((n : ℝ) * ((n : ℝ) + 1) / 6) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hv0 : v 0 - c = 0 := by simpa using hc
    simp [hv0]
  · have hn2' : 2 ≤ n := by omega
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2'; linarith
    have hterm (k : Fin n) : ∫ σ : Perm (Fin n),
        ‖∑ j : Fin (k : ℕ), (v (σ (Fin.castLE k.isLt.le j)) - c)‖ ^ 2 ∂(uniformMeasure (Fin n)) =
        (((k : ℝ) * ((n : ℝ) - (k : ℝ))) / ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) :=
      integral_prefixSum_sub_sq_of_sum_sub_eq_zero hn2' k.isLt.le v c hc
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, sum_fin_mul_sub_real]
    congr 1; field_simp [hn1]

/-- Exact expected sum of squared suffix sums over $1 \le i < n$:
for $n \ge 1$ and $\sum_i v(i) = 0$, the integral equals
$\frac{n(n + 1)}{6} \cdot \frac{1}{n}\sum_{i=0}^{n-1} \|v(i)\|^2$. -/
theorem integral_sum_tail_sq {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    {v : Fin n → E} (hv : ∑ i : Fin n, v i = 0) :
    ∫ σ : Perm (Fin n),
      ∑ i : Fin n, (if 1 ≤ (i : ℕ) then ‖∑ j : Fin n, if i ≤ j then v (σ j) else 0‖ ^ 2 else 0)
      ∂(uniformMeasure (Fin n)) =
      ((n : ℝ) * ((n : ℝ) + 1) / 6) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hv0 : v 0 = 0 := by simpa using hv
    simp [hv0]
  · rw [integral_finsetSum _ fun _ _ ↦ integrable_uniformMeasure _]
    have hn2' : 2 ≤ n := by omega
    have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn2'
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2'; linarith
    have hterm (i : Fin n) : (∫ σ : Perm (Fin n),
        (if 1 ≤ (i : ℕ) then ‖∑ j : Fin n, if i ≤ j then v (σ j) else 0‖ ^ 2 else 0)
        ∂(uniformMeasure (Fin n))) =
        (((i : ℝ) * ((n : ℝ) - (i : ℝ))) / ((n : ℝ) - 1)) *
          ((n : ℝ)⁻¹ * ∑ m : Fin n, ‖v m‖ ^ 2) := by
      by_cases hi : 1 ≤ (i : ℕ)
      · simp only [hi, ↓reduceIte]
        let s : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ i ≤ j)
        have hrew (σ : Perm (Fin n)) :
            ∑ j : Fin n, (if i ≤ j then v (σ j) else 0) = ∑ j ∈ s, v (σ j) := by
          simp [s, Finset.sum_filter]
        simp_rw [hrew]
        have hs_compl : s = (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)))ᶜ := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and,
            Fin.le_iff_val_le_val, not_lt]
        have hcard_s : #s = n - (i : ℕ) := by
          rw [hs_compl, Finset.card_compl, Fintype.card_fin, card_filter_lt_fin i.isLt.le]
        have hres := integral_sum_norm_sq_uniformMeasure_of_sum_eq_zero hcard s hv
        rw [Fintype.card_fin, hcard_s, Nat.cast_sub i.isLt.le] at hres
        rw [hres]; congr 1; ring
      · have hi0 : (i : ℕ) = 0 := by omega
        simp [hi0]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, sum_fin_mul_sub_real]
    congr 1; field_simp [hn1]

/-- Centered-vector variant of `Equiv.Perm.integral_sum_tail_sq` with centering vector `c`
satisfying $\sum_i (v(i) - c) = 0$. -/
theorem integral_sum_tail_sub_sq {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (v : Fin n → E) (c : E) (hc : ∑ i : Fin n, (v i - c) = 0) :
    ∫ σ : Perm (Fin n),
      ∑ i : Fin n,
        (if 1 ≤ (i : ℕ) then ‖∑ j : Fin n, if i ≤ j then v (σ j) - c else 0‖ ^ 2 else 0)
      ∂(uniformMeasure (Fin n)) =
      ((n : ℝ) * ((n : ℝ) + 1) / 6) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i - c‖ ^ 2) :=
  integral_sum_tail_sq hn (v := fun i ↦ v i - c) hc

end EpochAndTailVariance

section ConcreteWitnesses

/-- Concrete $n = 2$ verification of prefix-mean variance (`![1, 3]`, $k = 1$, value `1`) and
tail-sum variance (`![-1, 1]`, value `1`) on `ℝ`. -/
theorem prefixVariance_fin_two
    (m : MeasurableSpace (Perm (Fin 2))) (hm : @MeasurableSingletonClass (Perm (Fin 2)) m) :
    (let v : Fin 2 → ℝ := ![1, 3]
     ∫ σ : Perm (Fin 2),
       ‖((1 : ℝ)⁻¹) • (∑ j : Fin 1, v (σ (Fin.castLE (by decide : 1 ≤ 2) j))) -
         ((2 : ℝ)⁻¹) • ∑ i : Fin 2, v i‖ ^ 2 ∂(@uniformMeasure (Fin 2) m) = 1) ∧
    (let u : Fin 2 → ℝ := ![-1, 1]
     ∫ σ : Perm (Fin 2),
       ∑ i : Fin 2, (if 1 ≤ (i : ℕ) then ‖∑ j : Fin 2, if i ≤ j then u (σ j) else 0‖ ^ 2 else 0)
       ∂(@uniformMeasure (Fin 2) m) = 1) := by
  let _ := m; have _ := hm; refine ⟨?_, ?_⟩
  · intro v
    have h := integral_prefixMean_sub_sq (by decide : 2 ≤ 2) (by decide : 1 ≤ 1)
      (by decide : 1 ≤ 2) v
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    rw [h]; simp [Fin.sum_univ_two, v]; norm_num
  · intro u
    have hu : ∑ i : Fin 2, u i = 0 := by simp [u]
    rw [integral_sum_tail_sq (by decide : 1 ≤ 2) hu]; simp [u]; norm_num

/-- Concrete $n = 3$ verification of prefix-mean (`k = 1` gives `6`, `k = 2` gives `3 / 2`),
epoch prefix-mean (`4 / 3`), and tail-sum (`12`) variances on `ℝ`. -/
theorem prefixVariance_fin_three
    (m : MeasurableSpace (Perm (Fin 3))) (hm : @MeasurableSingletonClass (Perm (Fin 3)) m) :
    (let v : Fin 3 → ℝ := ![0, 3, 6]
     (∫ σ : Perm (Fin 3),
       ‖((1 : ℝ)⁻¹) • (∑ j : Fin 1, v (σ (Fin.castLE (by decide : 1 ≤ 3) j))) -
         ((3 : ℝ)⁻¹) • ∑ i : Fin 3, v i‖ ^ 2 ∂(@uniformMeasure (Fin 3) m) = 6) ∧
     (∫ σ : Perm (Fin 3),
       ‖((2 : ℝ)⁻¹) • (∑ j : Fin 2, v (σ (Fin.castLE (by decide : 2 ≤ 3) j))) -
         ((3 : ℝ)⁻¹) • ∑ i : Fin 3, v i‖ ^ 2 ∂(@uniformMeasure (Fin 3) m) = 3 / 2) ∧
     (∑ k : Fin 3, (if 0 < (k : ℕ) then ((k : ℝ) ^ 2 / (3 : ℝ) ^ 2) *
       ∫ σ : Perm (Fin 3),
         ‖((k : ℝ)⁻¹) • ∑ j : Fin (k : ℕ), (v (σ (Fin.castLE k.isLt.le j)) - 3)‖ ^ 2
         ∂(@uniformMeasure (Fin 3) m) else 0) = 4 / 3)) ∧
    (let u : Fin 3 → ℝ := ![-3, 0, 3]
     ∫ σ : Perm (Fin 3),
       ∑ i : Fin 3, (if 1 ≤ (i : ℕ) then ‖∑ j : Fin 3, if i ≤ j then u (σ j) else 0‖ ^ 2 else 0)
       ∂(@uniformMeasure (Fin 3) m) = 12) := by
  let _ := m; have _ := hm; refine ⟨?_, ?_⟩
  · intro v; refine ⟨?_, ?_, ?_⟩
    · have h := integral_prefixMean_sub_sq (by decide : 2 ≤ 3) (by decide : 1 ≤ 1)
        (by decide : 1 ≤ 3) v
      simp only [Nat.cast_one, Nat.cast_ofNat] at h
      rw [h]; simp [Fin.sum_univ_three, v]; norm_num
    · have h := integral_prefixMean_sub_sq (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)
        (by decide : 2 ≤ 3) v
      simp only [Nat.cast_ofNat] at h
      rw [h]; simp [Fin.sum_univ_three, v]; norm_num
    · have hc : ∑ i : Fin 3, (v i - 3) = 0 := by simp [Fin.sum_univ_three, v]; norm_num
      have h := integral_sum_prefixMean_sub_sq (by decide : 2 ≤ 3) v 3 hc
      simp only [Nat.cast_ofNat] at h
      rw [h]; simp [Fin.sum_univ_three, v]; norm_num
  · intro u
    have hu : ∑ i : Fin 3, u i = 0 := by simp [Fin.sum_univ_three, u]
    rw [integral_sum_tail_sq (by decide : 1 ≤ 3) hu]; simp [Fin.sum_univ_three, u]; norm_num

/-- Active probability-space witness on `Perm (Fin 2)` realizing the $n = 2$ prefix-mean
variance `1`. -/
theorem exists_measurableSpace_perm_fin_two_prefixVariance :
    ∃ (m : MeasurableSpace (Perm (Fin 2))),
      @IsProbabilityMeasure (Perm (Fin 2)) m (@uniformMeasure (Fin 2) m) ∧
      (let v : Fin 2 → ℝ := ![1, 3]
       ∫ σ : Perm (Fin 2),
         ‖((1 : ℝ)⁻¹) • (∑ j : Fin 1, v (σ (Fin.castLE (by decide : 1 ≤ 2) j))) -
           ((2 : ℝ)⁻¹) • ∑ i : Fin 2, v i‖ ^ 2 ∂(@uniformMeasure (Fin 2) m) = 1) := by
  let _ : MeasurableSpace (Perm (Fin 2)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin 2)) := ⟨fun _ ↦ trivial⟩
  exact ⟨⊤, inferInstance, (prefixVariance_fin_two ⊤ inferInstance).1⟩

/-- Active probability-space witness on `Perm (Fin 3)` realizing the $n = 3$ prefix-mean (`3 / 2`)
and tail-sum (`12`) variances. -/
theorem exists_measurableSpace_perm_fin_three_prefixVariance :
    ∃ (m : MeasurableSpace (Perm (Fin 3))),
      @IsProbabilityMeasure (Perm (Fin 3)) m (@uniformMeasure (Fin 3) m) ∧
      (let v : Fin 3 → ℝ := ![0, 3, 6]
       ∫ σ : Perm (Fin 3),
         ‖((2 : ℝ)⁻¹) • (∑ j : Fin 2, v (σ (Fin.castLE (by decide : 2 ≤ 3) j))) -
           ((3 : ℝ)⁻¹) • ∑ i : Fin 3, v i‖ ^ 2 ∂(@uniformMeasure (Fin 3) m) = 3 / 2) ∧
      (let u : Fin 3 → ℝ := ![-3, 0, 3]
       ∫ σ : Perm (Fin 3),
         ∑ i : Fin 3, (if 1 ≤ (i : ℕ) then ‖∑ j : Fin 3, if i ≤ j then u (σ j) else 0‖ ^ 2 else 0)
         ∂(@uniformMeasure (Fin 3) m) = 12) := by
  let _ : MeasurableSpace (Perm (Fin 3)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  have h := prefixVariance_fin_three ⊤ inferInstance
  exact ⟨⊤, inferInstance, h.1.2.1, h.2⟩

end ConcreteWitnesses

end Equiv.Perm
