module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Algebra.Module.NatInt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Without-Replacement Sample Mean and Variance under Uniform Random Permutations

Expectation and second-moment variance identities for the prefix sample mean
$\bar{X}_k(\sigma) = \frac{1}{k} \sum_{j=0}^{k-1} X_{\sigma(j)}$ of $k$ elements drawn without
replacement from a finite family $(X_i)_{i \in \mathrm{Fin}\, n}$ in a real inner product space $E$,
where $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, n)$ is distributed according to
`Equiv.Perm.uniformMeasure (Fin n)`.

## Main declarations

- `Equiv.Perm.prefixSampleMean`, `Equiv.Perm.prefixSampleMean_def`,
  `Equiv.Perm.prefixSampleMean_zero`, `Equiv.Perm.prefixSampleMean_full`.
- `Equiv.Perm.sum_prefixSampleMean`, `Equiv.Perm.integral_prefixSampleMean`.
- `Equiv.Perm.integral_norm_prefixSampleMean_sub_sq`,
  `Equiv.Perm.integral_norm_prefixSampleMean_sub_sq_fin2_witness`.

## References

* Chen Fan, Christos Thrampoulidis, Mark Schmidt, *Fast Convergence of Random Reshuffling under
  Over-Parameterization and the Polyak-\L ojasiewicz Condition*, arXiv:2304.00459 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset RealInnerProductSpace

namespace Equiv.Perm

section PrefixSampleMean

/-- The without-replacement sample mean of the first $k$ entries of $X : \mathrm{Fin}\, n \to E$
along a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, n)$, defined as
$k^{-1} \sum_{j : \mathrm{Fin}\, k} X(\sigma(j))$ for $k \le n$. -/
@[expose] noncomputable def prefixSampleMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {n k : ℕ}
    (X : Fin n → E) (hk : k ≤ n) (σ : Perm (Fin n)) : E :=
  (k : ℝ)⁻¹ • ∑ j : Fin k, X (σ ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional unfolding of `Equiv.Perm.prefixSampleMean`. -/
theorem prefixSampleMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {n k : ℕ}
    (X : Fin n → E) (hk : k ≤ n) (σ : Perm (Fin n)) :
    prefixSampleMean X hk σ =
      (k : ℝ)⁻¹ • ∑ j : Fin k, X (σ ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩) :=
  rfl

/-- For $k = 0$, `Equiv.Perm.prefixSampleMean` vanishes. -/
@[simp, grind =]
theorem prefixSampleMean_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (X : Fin n → E) (h0 : 0 ≤ n) (σ : Perm (Fin n)) :
    prefixSampleMean X h0 σ = 0 := by
  simp [prefixSampleMean_def]

/-- For $k = n$, `Equiv.Perm.prefixSampleMean` equals the full sample mean
$n^{-1} \sum_{i : \mathrm{Fin}\, n} X(i)$. -/
@[simp, grind =]
theorem prefixSampleMean_full {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (X : Fin n → E) (hn : n ≤ n) (σ : Perm (Fin n)) :
    prefixSampleMean X hn σ = (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by
  rw [prefixSampleMean_def]
  congr 1
  exact Equiv.sum_comp σ X

private lemma sum_perm_apply_eq {E : Type*} [AddCommMonoid E] {n : ℕ} (X : Fin n → E)
    (x i : Fin n) :
    ∑ σ : Perm (Fin n), X (σ i) = ∑ σ : Perm (Fin n), X (σ x) := by
  calc
    ∑ σ : Perm (Fin n), X (σ i)
      = ∑ σ : Perm (Fin n), X ((σ * Equiv.swap x i) x) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp
    _ = ∑ σ : Perm (Fin n), X (σ x) :=
        Equiv.sum_comp (Equiv.mulRight (Equiv.swap x i)) (fun σ : Perm (Fin n) ↦ X (σ x))

private lemma inv_card_perm_smul_sum_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (X : Fin n → E) (x : Fin n) :
    ((Fintype.card (Perm (Fin n)) : ℝ)⁻¹) • ∑ σ : Perm (Fin n), X (σ x) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos x).ne'
  have hperm0 : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (n : ℝ) • ∑ σ : Perm (Fin n), X (σ x) =
      (Fintype.card (Perm (Fin n)) : ℝ) • ∑ i : Fin n, X i := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    calc
      n • ∑ σ : Perm (Fin n), X (σ x)
        = ∑ _i : Fin n, ∑ σ : Perm (Fin n), X (σ x) := by simp
      _ = ∑ i : Fin n, ∑ σ : Perm (Fin n), X (σ i) :=
        Finset.sum_congr rfl fun i _ ↦ (sum_perm_apply_eq X x i).symm
      _ = ∑ σ : Perm (Fin n), ∑ i : Fin n, X (σ i) := Finset.sum_comm
      _ = ∑ _σ : Perm (Fin n), ∑ i : Fin n, X i :=
        Finset.sum_congr rfl fun σ _ ↦ Equiv.sum_comp σ X
      _ = Fintype.card (Perm (Fin n)) • ∑ i : Fin n, X i := by simp
  calc
    ((Fintype.card (Perm (Fin n)) : ℝ)⁻¹) • ∑ σ : Perm (Fin n), X (σ x)
      = ((Fintype.card (Perm (Fin n)) : ℝ)⁻¹ * (n : ℝ)⁻¹) •
          ((n : ℝ) • ∑ σ : Perm (Fin n), X (σ x)) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hn0, mul_one]
    _ = ((Fintype.card (Perm (Fin n)) : ℝ)⁻¹ * (n : ℝ)⁻¹) •
          ((Fintype.card (Perm (Fin n)) : ℝ) • ∑ i : Fin n, X i) := by
        rw [hsum]
    _ = (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by
        rw [smul_smul, mul_comm (Fintype.card (Perm (Fin n)) : ℝ)⁻¹, mul_assoc,
          inv_mul_cancel₀ hperm0, mul_one]

/-- Averaging `Equiv.Perm.prefixSampleMean` over all $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, n)$
recovers the full sample mean for every $1 \le k \le n$. -/
theorem sum_prefixSampleMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {n k : ℕ}
    (X : Fin n → E) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ((Fintype.card (Perm (Fin n)) : ℝ)⁻¹) • ∑ σ : Perm (Fin n), prefixSampleMean X hk σ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [prefixSampleMean_def, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm, Finset.smul_sum]
  have hsum :
      ∑ j : Fin k, ((Fintype.card (Perm (Fin n)) : ℝ)⁻¹) •
        ∑ σ : Perm (Fin n), X (σ ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩) =
      ∑ _j : Fin k, (n : ℝ)⁻¹ • ∑ i : Fin n, X i :=
    Finset.sum_congr rfl fun j _ ↦ inv_card_perm_smul_sum_apply X _
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hk0, one_smul]

/-- Unbiasedness of the without-replacement sample mean: for $1 \le k \le n$, the Bochner
expectation of `Equiv.Perm.prefixSampleMean` under `Equiv.Perm.uniformMeasure (Fin n)` equals
$n^{-1} \sum_{i : \mathrm{Fin}\, n} X(i)$. -/
theorem integral_prefixSampleMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n k : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (X : Fin n → E) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ∫ σ, prefixSampleMean X hk σ ∂uniformMeasure (Fin n) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, X i := by
  rw [integral_uniformMeasure]
  have hcard : n.factorial = Fintype.card (Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [Fintype.card_fin, hcard]
  exact sum_prefixSampleMean X hk1 hk

end PrefixSampleMean

section PrefixSampleMeanVariance

private lemma sum_centered_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (X : Fin n → E) (hn1 : 1 ≤ n) :
    ∑ i : Fin n, (X i - (n : ℝ)⁻¹ • ∑ m : Fin n, X m) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]

private lemma prefixSampleMean_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n k : ℕ}
    (X : Fin n → E) (hk1 : 1 ≤ k) (hk : k ≤ n) (σ : Perm (Fin n)) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    prefixSampleMean X hk σ - xBar =
      (k : ℝ)⁻¹ • ∑ j : Fin k, (X (σ ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩) - xBar) := by
  intro xBar
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prefixSampleMean_def, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk0, one_smul]

private lemma norm_smul_sum_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → E) :
    ‖(k : ℝ)⁻¹ • ∑ j : Fin k, v j‖ ^ 2 =
      ((k : ℝ)⁻¹) ^ 2 * ∑ j₁ : Fin k, ∑ j₂ : Fin k, ⟪v j₁, v j₂⟫ := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [inner_sum]

private lemma integral_indicator_apply_eq {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (x i : Fin n) :
    ∫ σ : Perm (Fin n),
        ({τ : Perm (Fin n) | τ x = i}).indicator (fun _ ↦ (1 : ℝ)) σ ∂uniformMeasure (Fin n) =
      (n : ℝ)⁻¹ := by
  have hs : MeasurableSet {τ : Perm (Fin n) | τ x = i} :=
    (Set.toFinite {τ : Perm (Fin n) | τ x = i}).measurableSet
  rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, uniformMeasure_real_apply_eq]
  simp

private lemma integral_indicator_apply_pair_eq {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] {x₁ x₂ i₁ i₂ : Fin n}
    (hx : x₁ ≠ x₂) (hi : i₁ ≠ i₂) :
    ∫ σ : Perm (Fin n),
        ({τ : Perm (Fin n) | τ x₁ = i₁ ∧ τ x₂ = i₂}).indicator (fun _ ↦ (1 : ℝ)) σ
        ∂uniformMeasure (Fin n) =
      1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hs : MeasurableSet {τ : Perm (Fin n) | τ x₁ = i₁ ∧ τ x₂ = i₂} :=
    (Set.toFinite {τ : Perm (Fin n) | τ x₁ = i₁ ∧ τ x₂ = i₂}).measurableSet
  rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one,
    uniformMeasure_real_apply_pair_eq hx hi]
  simp

private lemma integral_finset_sum_uniform {ι : Type*} {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (s : Finset ι) (f : ι → Perm (Fin n) → ℝ) :
    ∫ σ : Perm (Fin n), ∑ i ∈ s, f i σ ∂uniformMeasure (Fin n) =
      ∑ i ∈ s, ∫ σ : Perm (Fin n), f i σ ∂uniformMeasure (Fin n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (integrable_uniformMeasure _) (integrable_uniformMeasure _), ih]

private lemma integral_inner_perm_apply_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (Y : Fin n → E) (x : Fin n) :
    ∫ σ : Perm (Fin n), ⟪Y (σ x), Y (σ x)⟫ ∂uniformMeasure (Fin n) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Y i‖ ^ 2 := by
  have hpoint : ∀ σ : Perm (Fin n), ⟪Y (σ x), Y (σ x)⟫ =
      ∑ i : Fin n, ({τ : Perm (Fin n) | τ x = i}).indicator (fun _ ↦ (1 : ℝ)) σ * ‖Y i‖ ^ 2 := by
    intro σ
    rw [real_inner_self_eq_norm_sq, Finset.sum_eq_single (σ x)]
    · simp
    · intro i _ hne
      have hnot : σ ∉ {τ : Perm (Fin n) | τ x = i} := by simp [hne.symm]
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ (σ x)) hmem
  simp_rw [hpoint]
  rw [integral_finset_sum_uniform]
  simp_rw [integral_mul_const, integral_indicator_apply_eq]
  rw [← Finset.mul_sum]

private lemma integral_inner_perm_apply_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (Y : Fin n → E) (hsumY : ∑ i : Fin n, Y i = 0)
    {x₁ x₂ : Fin n} (hx : x₁ ≠ x₂) :
    ∫ σ : Perm (Fin n), ⟪Y (σ x₁), Y (σ x₂)⟫ ∂uniformMeasure (Fin n) =
      -(1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ i : Fin n, ‖Y i‖ ^ 2 := by
  have hpoint : ∀ σ : Perm (Fin n), ⟪Y (σ x₁), Y (σ x₂)⟫ =
      ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        ({τ : Perm (Fin n) | τ x₁ = i₁ ∧ τ x₂ = i₂}).indicator (fun _ ↦ (1 : ℝ)) σ *
          ⟪Y i₁, Y i₂⟫ := by
    intro σ
    rw [Finset.sum_eq_single (σ x₁)]
    · rw [Finset.sum_eq_single (σ x₂)]
      · simp
      · intro i₂ _ hne₂
        have hnot : σ ∉ {τ : Perm (Fin n) | τ x₁ = σ x₁ ∧ τ x₂ = i₂} := by simp [hne₂.symm]
        simp [hnot]
      · intro hmem
        have hne12 : σ x₂ ≠ σ x₁ := fun h ↦ hx (σ.injective h.symm)
        exact absurd (Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ _⟩) hmem
    · intro i₁ _ hne₁
      refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
      have hnot : σ ∉ {τ : Perm (Fin n) | τ x₁ = i₁ ∧ τ x₂ = i₂} := by simp [hne₁.symm]
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ (σ x₁)) hmem
  simp_rw [hpoint]
  rw [integral_finset_sum_uniform]
  have hterm : ∀ i₁ : Fin n,
      ∫ σ : Perm (Fin n), ∑ i₂ ∈ Finset.univ.erase i₁,
        ({τ : Perm (Fin n) | τ x₁ = i₁ ∧ τ x₂ = i₂}).indicator (fun _ ↦ (1 : ℝ)) σ *
          ⟪Y i₁, Y i₂⟫ ∂uniformMeasure (Fin n) =
      -(1 / ((n : ℝ) * ((n : ℝ) - 1))) * ‖Y i₁‖ ^ 2 := by
    intro i₁
    rw [integral_finset_sum_uniform]
    have hinner_eq : ∀ i₂ ∈ Finset.univ.erase i₁,
        ∫ σ : Perm (Fin n),
          ({τ : Perm (Fin n) | τ x₁ = i₁ ∧ τ x₂ = i₂}).indicator (fun _ ↦ (1 : ℝ)) σ *
            ⟪Y i₁, Y i₂⟫ ∂uniformMeasure (Fin n) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ⟪Y i₁, Y i₂⟫ := by
      intro i₂ hi₂
      have hi12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
      rw [integral_mul_const, integral_indicator_apply_pair_eq hx hi12]
    rw [Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum, ← inner_sum,
      Finset.sum_erase_eq_sub (Finset.mem_univ i₁), hsumY, zero_sub, inner_neg_right,
      real_inner_self_eq_norm_sq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Exact variance of the without-replacement sample mean in a real inner product space: for
$1 \le k \le n$ and $\bar{x} = n^{-1} \sum_{i : \mathrm{Fin}\, n} X(i)$,
$$\mathbb{E}\bigl[\|\bar{X}_k(\sigma) - \bar{x}\|^2\bigr]
  = \frac{n - k}{k(n - 1)} \cdot \frac{1}{n} \sum_{i : \mathrm{Fin}\, n} \|X(i) - \bar{x}\|^2.$$
For $n = 1$ (so $k = 1$), both sides evaluate to $0$. -/
theorem integral_norm_prefixSampleMean_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n k : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (X : Fin n → E) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    let xBar := (n : ℝ)⁻¹ • ∑ i : Fin n, X i
    ∫ σ, ‖prefixSampleMean X hk σ - xBar‖ ^ 2 ∂uniformMeasure (Fin n) =
      ((n - k : ℝ) / ((k : ℝ) * (n - 1 : ℝ))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i - xBar‖ ^ 2) := by
  intro xBar
  have hn1 : 1 ≤ n := le_trans hk1 hk
  by_cases hn_eq : n = 1
  · subst hn_eq
    have hk_eq : k = 1 := le_antisymm hk hk1
    subst hk_eq
    simp [xBar]
  · let Y : Fin n → E := fun i ↦ X i - xBar
    have hsumY : ∑ i : Fin n, Y i = 0 := sum_centered_eq_zero X hn1
    let idx : Fin k → Fin n := fun j ↦ ⟨j, Nat.lt_of_lt_of_le j.isLt hk⟩
    have hidx_inj : Function.Injective idx :=
      fun j₁ j₂ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    have hrew : ∀ σ : Perm (Fin n), ‖prefixSampleMean X hk σ - xBar‖ ^ 2 =
        ((k : ℝ)⁻¹) ^ 2 * ∑ j₁ : Fin k, ∑ j₂ : Fin k, ⟪Y (σ (idx j₁)), Y (σ (idx j₂))⟫ := by
      intro σ
      rw [prefixSampleMean_sub_eq X hk1 hk σ, norm_smul_sum_sq_eq]
    simp_rw [hrew]
    rw [integral_const_mul, integral_finset_sum_uniform]
    have hrow : ∀ j₁ : Fin k,
        ∫ σ : Perm (Fin n), ∑ j₂ : Fin k, ⟪Y (σ (idx j₁)), Y (σ (idx j₂))⟫
          ∂uniformMeasure (Fin n) =
        ((n : ℝ)⁻¹ - ((k : ℝ) - 1) * (1 / ((n : ℝ) * ((n : ℝ) - 1)))) *
          ∑ i : Fin n, ‖Y i‖ ^ 2 := by
      intro j₁
      rw [integral_finset_sum_uniform,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), integral_inner_perm_apply_self Y]
      have hoff : ∀ j₂ ∈ Finset.univ.erase j₁,
          ∫ σ : Perm (Fin n), ⟪Y (σ (idx j₁)), Y (σ (idx j₂))⟫ ∂uniformMeasure (Fin n) =
          -(1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ i : Fin n, ‖Y i‖ ^ 2 := by
        intro j₂ hj₂
        have hj12 : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
        exact integral_inner_perm_apply_pair Y hsumY (hidx_inj.ne hj12)
      rw [Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₁),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one]
      ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn_eq)
    change ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) *
        (((n : ℝ)⁻¹ - ((k : ℝ) - 1) * (1 / ((n : ℝ) * ((n : ℝ) - 1)))) *
          ∑ i : Fin n, ‖Y i‖ ^ 2)) =
      ((n - k : ℝ) / ((k : ℝ) * (n - 1 : ℝ))) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Y i‖ ^ 2)
    field_simp
    ring

/-- Concrete non-vacuity witness on `Fin 2 → ℝ`: for $X = (1, 3)$ and $k = 1$, both sides of
`Equiv.Perm.integral_norm_prefixSampleMean_sub_sq` evaluate to $1$. -/
theorem integral_norm_prefixSampleMean_sub_sq_fin2_witness
    {m : MeasurableSpace (Perm (Fin 2))} [MeasurableSingletonClass (Perm (Fin 2))] :
    let X : Fin 2 → ℝ := ![1, 3]
    let xBar : ℝ := (2 : ℝ)⁻¹ • ∑ i : Fin 2, X i
    (∫ σ, ‖prefixSampleMean X (by decide : 1 ≤ 2) σ - xBar‖ ^ 2 ∂uniformMeasure (Fin 2)) = 1 ∧
      ((2 - 1 : ℝ) / ((1 : ℝ) * (2 - 1 : ℝ))) *
        ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖X i - xBar‖ ^ 2) = 1 := by
  intro X xBar
  have hmain := integral_norm_prefixSampleMean_sub_sq X (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
  dsimp only at hmain
  have hrhs : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) /
      (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) *
      ((((2 : ℕ) : ℝ))⁻¹ * ∑ i : Fin 2, ‖X i - (((2 : ℕ) : ℝ))⁻¹ • ∑ i : Fin 2, X i‖ ^ 2) = 1 := by
    simp [X, Fin.sum_univ_two]
    norm_num
  have hrhs' : (2 - 1) / (1 * (2 - 1)) * (2⁻¹ * ∑ i : Fin 2, ‖X i - xBar‖ ^ 2) = 1 := by
    simp [X, xBar, Fin.sum_univ_two]
    norm_num
  exact ⟨hmain.trans hrhs, hrhs'⟩

end PrefixSampleMeanVariance

end Equiv.Perm
