module

public import PaperLib.Probability.SteinMethod.CombinatorialCLT.ExchangeablePair

/-!
# Conditional-Swap Stein Identity and Bilinear Fluctuation Bound

Conditional transposition variance, entry-norm bounds, Bolthausen's conditional-swap Stein
identity, and the off-diagonal bilinear second-moment bound for linear permutation statistics
$W(\pi) = \sum_{i = 1}^n a_{i, \pi(i)}$ under `Equiv.Perm.uniformMeasure (Fin n)`.

## Main declarations

- `ProbabilityTheory.permCondVar`, `ProbabilityTheory.integral_permCondVar`,
  `ProbabilityTheory.permTruncatedCondVar_le_permCondVar`,
  `ProbabilityTheory.integral_abs_one_sub_permTruncatedCondVar_le`.
- `ProbabilityTheory.sum_sq_pow_three_le_card_mul_sum_cube`,
  `ProbabilityTheory.sum_abs_mul_sum_sq_le_card_mul_sum_cube`,
  `ProbabilityTheory.matrix_entry_norm_bounds`.
- `ProbabilityTheory.integral_cond_swap`,
  `ProbabilityTheory.integral_permLinearStat_mul_eq_cond_swap`,
  `ProbabilityTheory.bolthausen_linear_term_eq`, `ProbabilityTheory.integral_bilinear_off_sq_le`.

## References

* Pandelis Dodos, Konstantinos Tyros, *Anticoncentration and Berry–Esseen bounds for random
  tensors*, arXiv:2205.00708 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace ProbabilityTheory

/-! ### 1. Conditional Transposition Variance and Matrix Entry-Norm Bounds -/

section ConditionalVarianceAndNorms

/-- The normalized conditional transposition variance
$V_a(\pi) = \frac{1}{4n} \sum_{i, j} \Delta_a(i, j, \pi(i), \pi(j))^2$
of the linear permutation statistic `permLinearStat a`. -/
def permCondVar {n : ℕ} (a : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, permTransDiff a i j (π i) (π j) ^ 2

/-- Definitional equation for `permCondVar`. -/
theorem permCondVar_def {n : ℕ} (a : Fin n → Fin n → ℝ) :
    permCondVar a = fun π ↦
      (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, permTransDiff a i j (π i) (π j) ^ 2 := rfl

/-- Pointwise evaluation of `permCondVar`. -/
@[simp, grind =] theorem permCondVar_apply {n : ℕ} (a : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    permCondVar a π =
      (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n, permTransDiff a i j (π i) (π j) ^ 2 := rfl

/-- Upper bound `permTruncatedCondVar a δ π ≤ permCondVar a π` for all `δ : ℝ`. -/
theorem permTruncatedCondVar_le_permCondVar {n : ℕ} (a : Fin n → Fin n → ℝ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) : permTruncatedCondVar a δ π ≤ permCondVar a π := by
  rw [permTruncatedCondVar_apply, permCondVar_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    show permTransDiff a i i (π i) (π i) ^ 2 = 0 by simp, zero_add]
  exact Finset.sum_le_sum fun j _ ↦ by
    calc |permTransDiff a i j (π i) (π j)| * min |permTransDiff a i j (π i) (π j)| δ
        ≤ |permTransDiff a i j (π i) (π j)| * |permTransDiff a i j (π i) (π j)| :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
      _ = permTransDiff a i j (π i) (π j) ^ 2 := by rw [← sq, sq_abs]

/-- Elementary Hölder inequality $(\sum_{x \in s} f(x)^2)^3 \le |s| (\sum_{x \in s} |f(x)|^3)^2$. -/
theorem sum_sq_pow_three_le_card_mul_sum_cube {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x ^ 2) ^ 3 ≤ (#s : ℝ) * (∑ x ∈ s, |f x| ^ 3) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ Real.sqrt |f x|)
    (fun x ↦ |f x| * Real.sqrt |f x|)
  have hlhs : ∑ x ∈ s, Real.sqrt |f x| * (|f x| * Real.sqrt |f x|) = ∑ x ∈ s, f x ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [show Real.sqrt |f x| * (|f x| * Real.sqrt |f x|) =
          |f x| * (Real.sqrt |f x| * Real.sqrt |f x|) by ring,
        Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
  have hr1 : ∑ x ∈ s, (Real.sqrt |f x|) ^ 2 = ∑ x ∈ s, |f x| :=
    Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (abs_nonneg _)
  have hr2 : ∑ x ∈ s, (|f x| * Real.sqrt |f x|) ^ 2 = ∑ x ∈ s, |f x| ^ 3 :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), show |f x| ^ 2 * |f x| = |f x| ^ 3 by ring]
  rw [hlhs, hr1, hr2] at hcs
  have hcs1 : (∑ x ∈ s, |f x|) ^ 2 ≤ (#s : ℝ) * ∑ x ∈ s, f x ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun x ↦ |f x|)
  have hnn2 : 0 ≤ ∑ x ∈ s, f x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : (∑ x ∈ s, f x ^ 2) ^ 4 ≤ (#s : ℝ) * (∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, |f x| ^ 3) ^ 2 := by
    calc (∑ x ∈ s, f x ^ 2) ^ 4 = ((∑ x ∈ s, f x ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ x ∈ s, |f x|) * ∑ x ∈ s, |f x| ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
      _ = (∑ x ∈ s, |f x|) ^ 2 * (∑ x ∈ s, |f x| ^ 3) ^ 2 := mul_pow _ _ 2
      _ ≤ ((#s : ℝ) * ∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, |f x| ^ 3) ^ 2 :=
          mul_le_mul_of_nonneg_right hcs1 (sq_nonneg _)
  rcases eq_or_lt_of_le hnn2 with h0 | hpos
  · rw [← h0, zero_pow (by norm_num : 3 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith : (∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, f x ^ 2) ^ 3 ≤
      (∑ x ∈ s, f x ^ 2) * ((#s : ℝ) * (∑ x ∈ s, |f x| ^ 3) ^ 2)) hpos

/-- Elementary Hölder inequality $(\sum |f|) (\sum f^2) \le |s| \sum |f|^3$. -/
theorem sum_abs_mul_sum_sq_le_card_mul_sum_cube {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, |f x|) * (∑ x ∈ s, f x ^ 2) ≤ (#s : ℝ) * ∑ x ∈ s, |f x| ^ 3 := by
  have h1 : (∑ x ∈ s, |f x|) ^ 2 ≤ (#s : ℝ) * ∑ x ∈ s, f x ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun x ↦ |f x|)
  have h2 := sum_sq_pow_three_le_card_mul_sum_cube s f
  have hnn1 : 0 ≤ ∑ x ∈ s, |f x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnn2 : 0 ≤ ∑ x ∈ s, f x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn3 : 0 ≤ ∑ x ∈ s, |f x| ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsq : ((∑ x ∈ s, |f x|) * ∑ x ∈ s, f x ^ 2) ^ 2 ≤ ((#s : ℝ) * ∑ x ∈ s, |f x| ^ 3) ^ 2 := by
    calc ((∑ x ∈ s, |f x|) * ∑ x ∈ s, f x ^ 2) ^ 2
        = (∑ x ∈ s, |f x|) ^ 2 * (∑ x ∈ s, f x ^ 2) ^ 2 := mul_pow _ _ 2
      _ ≤ ((#s : ℝ) * ∑ x ∈ s, f x ^ 2) * (∑ x ∈ s, f x ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (#s : ℝ) * (∑ x ∈ s, f x ^ 2) ^ 3 := by ring
      _ ≤ (#s : ℝ) * ((#s : ℝ) * (∑ x ∈ s, |f x| ^ 3) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = ((#s : ℝ) * ∑ x ∈ s, |f x| ^ 3) ^ 2 := by ring
  nlinarith [mul_nonneg hnn1 hnn2, mul_nonneg (Nat.cast_nonneg (#s) : (0 : ℝ) ≤ #s) hnn3]

/-- Entry-norm comparison bounds for any normalized $n \times n$ matrix ($n \ge 2$) with
$\sum_{i, j} a_{i, j}^2 = n - 1$. -/
theorem matrix_entry_norm_bounds {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Fin n → ℝ)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1) :
    let Λ := ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3
    ((n : ℝ) - 1) ^ 3 ≤ (n : ℝ) ^ 2 * Λ ^ 2 ∧
      (1 / 2 : ℝ) ≤ Λ ∧
      ∑ i : Fin n, ∑ j : Fin n, a i j ^ 4 ≤ 2 * Λ ^ 2 ∧
      ∑ i : Fin n, ∑ j : Fin n, |a i j| ≤ (n : ℝ) * ((n : ℝ) - 1) ∧
      ((n : ℝ) - 1) * (∑ i : Fin n, ∑ j : Fin n, |a i j|) ≤ (n : ℝ) ^ 2 * Λ ∧
      (∀ i : Fin n, ∑ j : Fin n, |a i j| ≤ (n : ℝ)) ∧
      (∀ j : Fin n, ∑ i : Fin n, |a i j| ≤ (n : ℝ)) := by
  intro Λ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcube : ((n : ℝ) - 1) ^ 3 ≤ (n : ℝ) ^ 2 * Λ ^ 2 := by
    have h := sum_sq_pow_three_le_card_mul_sum_cube (Finset.univ : Finset (Fin n × Fin n))
      (fun x ↦ a x.1 x.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Fintype.sum_prod_type] at h
    rw [hsq] at h; linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have hΛ_ge : (1 / 2 : ℝ) ≤ Λ := by
    have hpoly : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
    have : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) ^ 2 * Λ ^ 2) := by linarith
    have : 1 ≤ 4 * Λ ^ 2 := by nlinarith [sq_pos_of_pos hn_pos]
    nlinarith
  have h4 : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 4 ≤ 2 * Λ ^ 2 := by
    have hpow4 : (∑ i : Fin n, ∑ j : Fin n, a i j ^ 4) ^ 3 ≤ Λ ^ 4 := by
      have hmax (i j : Fin n) : |a i j| ^ 3 ≤ Λ :=
        (Finset.single_le_sum (f := fun j' ↦ |a i j'| ^ 3) (fun _ _ ↦ by positivity)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
            (f := fun i' ↦ ∑ j' : Fin n, |a i' j'| ^ 3)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i))
      have hle_sum : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 4 ≤ Λ ^ (1 / 3 : ℝ) * Λ := by
        calc ∑ i : Fin n, ∑ j : Fin n, a i j ^ 4
            = ∑ i : Fin n, ∑ j : Fin n, |a i j| * |a i j| ^ 3 :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                have := sq_abs (a i j); rw [show a i j ^ 4 = (a i j ^ 2) ^ 2 by ring, ← this]; ring
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, Λ ^ (1 / 3 : ℝ) * |a i j| ^ 3 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (by
                  have h' := Real.rpow_le_rpow (by positivity) (hmax i j)
                    (by positivity : (0 : ℝ) ≤ 1 / 3)
                  rwa [← Real.rpow_natCast |a i j| 3, ← Real.rpow_mul (abs_nonneg _),
                    show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h')
                  (by positivity)
          _ = Λ ^ (1 / 3 : ℝ) * Λ := by simp_rw [← Finset.mul_sum]; rfl
      have hcub := pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hle_sum 3
      rw [mul_pow, ← Real.rpow_natCast (Λ ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hΛ_nn,
        show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hcub
      linarith [show Λ * Λ ^ 3 = Λ ^ 4 by ring]
    have hpoly : (n : ℝ) ^ 2 ≤ 8 * ((n : ℝ) - 1) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
    have hcomb : ((∑ i : Fin n, ∑ j : Fin n, a i j ^ 4) * ((n : ℝ) - 1)) ^ 3 ≤
        (2 * Λ ^ 2 * ((n : ℝ) - 1)) ^ 3 := by
      rw [mul_pow, mul_pow]
      calc (∑ i : Fin n, ∑ j : Fin n, a i j ^ 4) ^ 3 * ((n : ℝ) - 1) ^ 3
          ≤ Λ ^ 4 * ((n : ℝ) ^ 2 * Λ ^ 2) := mul_le_mul hpow4 hcube (by positivity) (by positivity)
        _ = (n : ℝ) ^ 2 * Λ ^ 6 := by ring
        _ ≤ (8 * ((n : ℝ) - 1) ^ 3) * Λ ^ 6 := mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = (2 * Λ ^ 2) ^ 3 * ((n : ℝ) - 1) ^ 3 := by ring
    have hmul : (∑ i : Fin n, ∑ j : Fin n, a i j ^ 4) * ((n : ℝ) - 1) ≤
        2 * Λ ^ 2 * ((n : ℝ) - 1) := by
      by_contra hlt; push Not at hlt
      have hnn : 0 ≤ 2 * Λ ^ 2 * ((n : ℝ) - 1) := by positivity
      linarith [pow_lt_pow_left₀ hlt hnn (by norm_num : 3 ≠ 0)]
    exact le_of_mul_le_mul_right hmul hn1_pos
  have habs_tot : ∑ i : Fin n, ∑ j : Fin n, |a i j| ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun _ ↦ (1 : ℝ)) (fun x ↦ |a x.1 x.2|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type, sq_abs] at hcs
    rw [hsq] at hcs
    have h1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |a i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith [mul_nonneg hn_pos.le hn1_pos.le]
  have habs_Λ : ((n : ℝ) - 1) * (∑ i : Fin n, ∑ j : Fin n, |a i j|) ≤ (n : ℝ) ^ 2 * Λ := by
    have h := sum_abs_mul_sum_sq_le_card_mul_sum_cube (Finset.univ : Finset (Fin n × Fin n))
      (fun x ↦ a x.1 x.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Fintype.sum_prod_type] at h
    rw [hsq] at h; linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
  have hrow (i : Fin n) : ∑ j : Fin n, |a i j| ≤ (n : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |a i j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hle : ∑ j : Fin n, a i j ^ 2 ≤ (n : ℝ) - 1 := hsq ▸
      Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin n, a i' j ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hnn : 0 ≤ ∑ j : Fin n, |a i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  have hcol (j : Fin n) : ∑ i : Fin n, |a i j| ≤ (n : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |a i j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hle : ∑ i : Fin n, a i j ^ 2 ≤ (n : ℝ) - 1 := by
      rw [← hsq, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun j' ↦ ∑ i : Fin n, a i j' ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hnn : 0 ≤ ∑ i : Fin n, |a i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  exact ⟨hcube, hΛ_ge, h4, habs_tot, habs_Λ, hrow, hcol⟩

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

private lemma measurable_of_perm_fin' {β : Type*} [MeasurableSpace β]
    (f : Equiv.Perm (Fin n) → β) : Measurable f := fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma int_sum' {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    ∫ π, ∑ x ∈ s, f x π ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ x ∈ s, ∫ π, f x π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_finsetSum s fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _

private lemma int_mono' {f g : Equiv.Perm (Fin n) → ℝ} (h : ∀ π, f π ≤ g π) :
    ∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin n) ≤ ∫ π, g π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_mono (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _) h

private lemma int_add' (f g : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, (f π + g π) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin n)) +
        ∫ π, g π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_add (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)

private lemma int_sub' (f g : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, (f π - g π) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin n)) -
        ∫ π, g π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_sub (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)

/-- `permCondVar a` is measurable on `Equiv.Perm (Fin n)`. -/
theorem measurable_permCondVar (a : Fin n → Fin n → ℝ) : Measurable (permCondVar a) :=
  measurable_of_perm_fin' _

/-- `permCondVar a` is integrable under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integrable_permCondVar (a : Fin n → Fin n → ℝ) :
    Integrable (permCondVar a) (Equiv.Perm.uniformMeasure (Fin n)) :=
  Equiv.Perm.integrable_uniformMeasure _

/-- Exact unit expectation of `permCondVar a` for a normalized doubly centered matrix
($n \ge 2$). -/
theorem integral_permCondVar (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1) :
    ∫ π, permCondVar a π ∂Equiv.Perm.uniformMeasure (Fin n) = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  simp_rw [permCondVar_apply, ← permLinearStat_sub_swap]
  rw [integral_const_mul, int_sum']; simp_rw [int_sum']
  have h2 := integral_transposition_diff_sq hn ha; rw [hsq] at h2
  have hmul := congrArg ((n : ℝ) ^ 2 * ·) h2
  field_simp [hn_pos.ne', hn1_pos.ne'] at hmul ⊢; linarith

/-- $L^1$ fluctuation bound for `permTruncatedCondVar`: for $n \ge 2$, a doubly centered matrix
$a$ with $\sum_{i, j} a_{i, j}^2 = n - 1$, and any $\delta > 0$,
$\mathbb{E}[|1 - \eta_\delta|] \le \frac{4}{n \delta} \sum_{i, j} |a_{i, j}|^3 + 3 \delta$. -/
theorem integral_abs_one_sub_permTruncatedCondVar_le (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ π, |1 - permTruncatedCondVar a δ π| ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      4 * (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / ((n : ℝ) * δ) + 3 * δ := by
  set mη : ℝ := ∫ π, permTruncatedCondVar a δ π ∂Equiv.Perm.uniformMeasure (Fin n)
  have hmη_le1 : mη ≤ 1 := (int_mono' (permTruncatedCondVar_le_permCondVar a δ)).trans_eq
    (integral_permCondVar hn ha hsq)
  have hmη_ge := le_integral_permTruncatedCondVar hn ha hsq hδ
  have hdev : ∫ π, |permTruncatedCondVar a δ π - mη| ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      3 * δ := by
    have hvar := variance_permTruncatedCondVar_le hn ha hsq hδ.le
    rw [variance_eq_integral (measurable_permTruncatedCondVar a δ).aemeasurable] at hvar
    calc ∫ π, |permTruncatedCondVar a δ π - mη| ∂Equiv.Perm.uniformMeasure (Fin n)
        ≤ ∫ π, ((9 * δ ^ 2 + (permTruncatedCondVar a δ π - mη) ^ 2) / (6 * δ))
            ∂Equiv.Perm.uniformMeasure (Fin n) := int_mono' fun π ↦ by
              rw [le_div_iff₀ (by positivity)]; have := sq_abs (permTruncatedCondVar a δ π - mη)
              nlinarith [sq_nonneg (|permTruncatedCondVar a δ π - mη| - 3 * δ)]
      _ = (9 * δ ^ 2 + ∫ π, (permTruncatedCondVar a δ π - mη) ^ 2
            ∂Equiv.Perm.uniformMeasure (Fin n)) / (6 * δ) := by
          rw [integral_div, int_add', integral_const, probReal_univ, one_smul]
      _ ≤ (9 * δ ^ 2 + 8 * δ ^ 2) / (6 * δ) :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg δ]) (by positivity)
      _ ≤ 3 * δ := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg δ]
  calc ∫ π, |1 - permTruncatedCondVar a δ π| ∂Equiv.Perm.uniformMeasure (Fin n)
      ≤ ∫ π, ((1 - mη) + |permTruncatedCondVar a δ π - mη|) ∂Equiv.Perm.uniformMeasure (Fin n) :=
        int_mono' fun π ↦ by
          have h1 : 1 - permTruncatedCondVar a δ π =
              (1 - mη) - (permTruncatedCondVar a δ π - mη) := by ring
          rw [h1]
          have h2 := abs_sub (1 - mη) (permTruncatedCondVar a δ π - mη)
          have h3 : |1 - mη| = 1 - mη := abs_of_nonneg (by linarith)
          linarith
    _ = (1 - mη) + ∫ π, |permTruncatedCondVar a δ π - mη| ∂Equiv.Perm.uniformMeasure (Fin n) := by
        rw [int_add', integral_const, probReal_univ, one_smul]
    _ ≤ 4 * (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / ((n : ℝ) * δ) + 3 * δ := by linarith

end ConditionalVarianceAndNorms

/-! ### 2. Conditional-Swap Stein Identity and Bilinear Fluctuation Bound -/

section ConditionalSwapAndBilinear

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- **Bolthausen's Conditional-Swap Identity**: for any `i, j : Fin n` and `g`,
`(1 / n) * E[g (π * swap i (π⁻¹ j))] = E[1_{π i = j} * g π]`. -/
theorem integral_cond_swap (hn : 1 ≤ n) (i j : Fin n) (g : Equiv.Perm (Fin n) → ℝ) :
    (1 / (n : ℝ)) * ∫ π, g (π * Equiv.swap i (π⁻¹ j)) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∫ π, (if π i = j then g π else 0) ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Equiv.Perm.integral_uniformMeasure, Equiv.Perm.integral_uniformMeasure, smul_eq_mul,
    smul_eq_mul, Fintype.card_fin]
  have hfib : ∑ π : Equiv.Perm (Fin n), g (π * Equiv.swap i (π⁻¹ j)) =
      (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), if σ i = j then g σ else 0 := by
    have hsplit : ∑ π : Equiv.Perm (Fin n), g (π * Equiv.swap i (π⁻¹ j)) =
        ∑ k : Fin n, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π⁻¹ j = k),
          g (π * Equiv.swap i k) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun π : Equiv.Perm (Fin n) ↦ π⁻¹ j) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun π hπ ↦ by
        rw [(Finset.mem_filter.mp hπ).2]
    have hconst (k : Fin n) :
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π⁻¹ j = k),
          g (π * Equiv.swap i k) =
        ∑ σ : Equiv.Perm (Fin n), if σ i = j then g σ else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun π _ ↦ π * Equiv.swap i k) (fun π hπ ↦ ?_)
        (fun π₁ _ π₂ _ h ↦ mul_right_cancel h) (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left] at hπ ⊢
        rw [← hπ]; simp
      · refine ⟨σ * Equiv.swap i k, ?_, by simp [mul_assoc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, ← hσ]; simp
    rw [hsplit]; simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hfib]; field_simp [hn_pos.ne']

/-- **Bolthausen's Stein Identity**: for a doubly centered matrix `a` ($n \ge 1$) and any
`f : ℝ → ℝ`,
$\mathbb{E}[W f(W)] = \frac{1}{n} \sum_{i, j} a_{i, j}
\mathbb{E}[f(W(\pi^{i, j})) - f(W(\pi))]$. -/
theorem integral_permLinearStat_mul_eq_cond_swap (hn : 1 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (f : ℝ → ℝ) :
    ∫ π, permLinearStat a π * f (permLinearStat a π) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, a i j *
        ∫ π, (f (permLinearStat a (π * Equiv.swap i (π⁻¹ j))) - f (permLinearStat a π))
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have h1 : ∫ π, permLinearStat a π * f (permLinearStat a π) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ i : Fin n, ∑ j : Fin n, a i j *
        ∫ π, (if π i = j then f (permLinearStat a π) else 0)
          ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have hpt (π : Equiv.Perm (Fin n)) : permLinearStat a π * f (permLinearStat a π) =
        ∑ i : Fin n, ∑ j : Fin n, a i j * (if π i = j then f (permLinearStat a π) else 0) := by
      rw [permLinearStat_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    simp_rw [hpt]; rw [int_sum']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [int_sum']; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have h2 : ∑ i : Fin n, ∑ j : Fin n, a i j *
        ∫ π, f (permLinearStat a π) ∂Equiv.Perm.uniformMeasure (Fin n) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, ha.1 i, zero_mul]
  rw [h1]
  simp_rw [← integral_cond_swap hn, int_sub', mul_sub, Finset.sum_sub_distrib, h2, sub_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
/-- Exact algebraic identity for the linear part of Bolthausen's conditional-swap expansion. -/
theorem bolthausen_linear_term_eq {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (π : Equiv.Perm (Fin n)) :
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
        a i j * (permLinearStat a (π * Equiv.swap i (π⁻¹ j)) - permLinearStat a π) =
      ((n : ℝ) - 1) / (n : ℝ) + (1 / (n : ℝ)) * (∑ i : Fin n, a i (π i) ^ 2) +
        (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, a i (π k) * a k (π i) := by
  have hdiff (i j : Fin n) : permLinearStat a (π * Equiv.swap i (π⁻¹ j)) - permLinearStat a π =
      a i j + a (π⁻¹ j) (π i) - a i (π i) - a (π⁻¹ j) j := by
    have h := permLinearStat_sub_swap a π i (π⁻¹ j)
    have hpi : π (π⁻¹ j) = j := by simp
    rw [permTransDiff_apply, hpi] at h; linarith
  simp_rw [hdiff, show ∀ i j : Fin n, a i j * (a i j + a (π⁻¹ j) (π i) - a i (π i) - a (π⁻¹ j) j) =
      a i j ^ 2 + a i j * a (π⁻¹ j) (π i) - a i j * a i (π i) - a i j * a (π⁻¹ j) j from
    fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, a i j * a i (π i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, ha.1 i, zero_mul]
  have h4 : ∑ i : Fin n, ∑ j : Fin n, a i j * a (π⁻¹ j) j = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, ha.2 j, zero_mul]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, a i j * a (π⁻¹ j) (π i) =
      (∑ i : Fin n, a i (π i) ^ 2) +
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, a i (π k) * a k (π i) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_equiv π.symm (fun j ↦ a i j * a (π⁻¹ j) (π i)) (fun k ↦ a i (π k) * a k (π i))
      (fun j ↦ by simp), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
  rw [hsq, h2, h3, h4]; ring

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
private lemma sum_erase_swap {α : Type*} [DecidableEq α] (s : Finset α) (F : α → α → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, F x y = ∑ x ∈ s, ∑ y ∈ s.erase x, F y x := by
  have h1 (G : α → α → ℝ) : ∑ x ∈ s, ∑ y ∈ s.erase x, G x y =
      ∑ x ∈ s, ∑ y ∈ s, if y ≠ x then G x y else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_filter, Finset.filter_ne']
  rw [h1, h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    by_cases hxy : x = y <;> simp [hxy, Ne.symm]

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
private lemma bilinear_zero_overlap_quad_bd (hn : 6 ≤ n) {a : Fin n → Fin n → ℝ}
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hsum_abs_sq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * a i p ^ 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1)) :
    let Λ := ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3
    (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * (4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2))) +
    (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * (2 * ∑ r : Fin n, (a i r ^ 2 + a k r ^ 2))) +
    (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * (2 * ∑ m : Fin n, (a m p ^ 2 + a m q ^ 2))) +
    (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * ((n : ℝ) - 1)) ≤
    8 * (n : ℝ) * ((n : ℝ) - 1) * Λ + 8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) +
      9 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
  intro Λ
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨_, _, _, habs_tot, _, hrow_abs, hcol_abs⟩ := matrix_entry_norm_bounds (by omega) a hsq
  have hP_abs_sq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * (4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2)) ≤
      8 * (n : ℝ) * ((n : ℝ) - 1) * Λ + 8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hterm (i k p q : Fin n) : |a i q| * |a k p| *
          (4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2)) =
        4 * (|a i q| * |a k p| * a i p ^ 2) + 4 * (|a k p| * |a i q| ^ 3) +
        4 * (|a i q| * |a k p| ^ 3) + 4 * (|a i q| * |a k p| * a k q ^ 2) := by
      rw [← sq_abs (a i q), ← sq_abs (a k p)]; ring
    have hpull4 (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
        ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, 4 * f i k p q =
          4 * ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, f i k p q := by
      simp_rw [← Finset.mul_sum]
    simp_rw [hterm, Finset.sum_add_distrib, hpull4]
    have hΛ1 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a k p| * |a i q| ^ 3 ≤
        (n : ℝ) * ((n : ℝ) - 1) * Λ := by
      have heq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a k p| * |a i q| ^ 3 =
          (∑ k : Fin n, ∑ p : Fin n, |a k p|) * Λ := by
        calc ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a k p| * |a i q| ^ 3
            = ∑ k : Fin n, ∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a k p| * |a i q| ^ 3 :=
              Finset.sum_comm
          _ = ∑ k : Fin n, ∑ p : Fin n, ∑ i : Fin n, ∑ q : Fin n, |a k p| * |a i q| ^ 3 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k : Fin n, ∑ p : Fin n, |a k p| * ∑ i : Fin n, ∑ q : Fin n, |a i q| ^ 3 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          _ = (∑ k : Fin n, ∑ p : Fin n, |a k p|) * Λ := by
              simp_rw [← Finset.sum_mul]; rfl
      rw [heq]; exact mul_le_mul_of_nonneg_right habs_tot
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hΛ2 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a k p| ^ 3 =
        ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a k p| * |a i q| ^ 3 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    have hkq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a k p| * a k q ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a k p| * a i p ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hΛ2, hkq]; linarith [hsum_abs_sq, hΛ1]
  have hP_row : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * (2 * ∑ r : Fin n, (a i r ^ 2 + a k r ^ 2)) ≤
      4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    have hsp (i k p q : Fin n) : |a i q| * |a k p| * (2 * ∑ r : Fin n, (a i r ^ 2 + a k r ^ 2)) =
        |a i q| * |a k p| * (2 * ∑ r : Fin n, a i r ^ 2) +
        |a i q| * |a k p| * (2 * ∑ r : Fin n, a k r ^ 2) := by rw [Finset.sum_add_distrib]; ring
    simp_rw [hsp, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        |a i q| * |a k p| * (2 * ∑ r : Fin n, a i r ^ 2) ≤
        2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
      have heq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          |a i q| * |a k p| * (2 * ∑ r : Fin n, a i r ^ 2) =
        2 * (∑ k : Fin n, ∑ p : Fin n, |a k p|) *
          ∑ i : Fin n, (∑ q : Fin n, |a i q|) * ∑ r : Fin n, a i r ^ 2 := by
        calc ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              |a i q| * |a k p| * (2 * ∑ r : Fin n, a i r ^ 2)
            = ∑ i : Fin n, 2 * (∑ k : Fin n, ∑ p : Fin n, |a k p|) *
              ((∑ q : Fin n, |a i q|) * ∑ r : Fin n, a i r ^ 2) :=
              Finset.sum_congr rfl fun i _ ↦ by
                symm; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [show 2 * (|a k p| * ((∑ q : Fin n, |a i q|) * ∑ r : Fin n, a i r ^ 2)) =
                    (∑ q : Fin n, |a i q|) * (|a k p| * (2 * ∑ r : Fin n, a i r ^ 2)) by ring,
                  Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [heq]
      have hri : ∑ i : Fin n, (∑ q : Fin n, |a i q|) * ∑ r : Fin n, a i r ^ 2 ≤
          (n : ℝ) * ((n : ℝ) - 1) :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow_abs i)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by rw [← Finset.mul_sum, hsq])
      calc _ ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) * ((n : ℝ) - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left habs_tot two_pos.le) hri
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
        _ = 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by ring
    have h2 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        |a i q| * |a k p| * (2 * ∑ r : Fin n, a k r ^ 2) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        |a i q| * |a k p| * (2 * ∑ r : Fin n, a i r ^ 2) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h2]; linarith
  have hP_col : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * (2 * ∑ m : Fin n, (a m p ^ 2 + a m q ^ 2)) ≤
      4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    have hsp (i k p q : Fin n) : |a i q| * |a k p| * (2 * ∑ m : Fin n, (a m p ^ 2 + a m q ^ 2)) =
        |a i q| * |a k p| * (2 * ∑ m : Fin n, a m p ^ 2) +
        |a i q| * |a k p| * (2 * ∑ m : Fin n, a m q ^ 2) := by rw [Finset.sum_add_distrib]; ring
    simp_rw [hsp, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        |a i q| * |a k p| * (2 * ∑ m : Fin n, a m p ^ 2) ≤
        2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
      have heq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          |a i q| * |a k p| * (2 * ∑ m : Fin n, a m p ^ 2) =
        2 * (∑ i : Fin n, ∑ q : Fin n, |a i q|) *
          ∑ p : Fin n, (∑ k : Fin n, |a k p|) * ∑ m : Fin n, a m p ^ 2 := by
        conv_rhs => rw [mul_assoc, mul_left_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.sum_mul]
        calc ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              |a i q| * |a k p| * (2 * ∑ m : Fin n, a m p ^ 2)
            = ∑ k : Fin n, ∑ q : Fin n, ∑ p : Fin n,
              |a i q| * |a k p| * (2 * ∑ m : Fin n, a m p ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ q : Fin n, ∑ k : Fin n, ∑ p : Fin n,
              |a i q| * |a k p| * (2 * ∑ m : Fin n, a m p ^ 2) := Finset.sum_comm
          _ = ∑ q : Fin n, |a i q| * (2 * ∑ p : Fin n, (∑ k : Fin n, |a k p|) *
              ∑ m : Fin n, a m p ^ 2) := Finset.sum_congr rfl fun q _ ↦ by
                rw [Finset.sum_comm]
                conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                conv_rhs => rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]
      have hcp : ∑ p : Fin n, (∑ k : Fin n, |a k p|) * ∑ m : Fin n, a m p ^ 2 ≤
          (n : ℝ) * ((n : ℝ) - 1) :=
        (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hcol_abs p)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
          (by rw [← Finset.mul_sum, Finset.sum_comm, hsq])
      calc _ ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) * ((n : ℝ) - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left habs_tot two_pos.le) hcp
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
        _ = 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by ring
    have h2 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        |a i q| * |a k p| * (2 * ∑ m : Fin n, a m q ^ 2) =
      ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        |a i q| * |a k p| * (2 * ∑ m : Fin n, a m p ^ 2) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h2]; linarith
  have hP_const : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    have heq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        |a i q| * |a k p| * ((n : ℝ) - 1) =
      (∑ i : Fin n, ∑ q : Fin n, |a i q|) ^ 2 * ((n : ℝ) - 1) := by
      have h1 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a k p| =
          (∑ i : Fin n, ∑ q : Fin n, |a i q|) ^ 2 := by
        rw [sq]; conv_rhs => rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.sum_mul]
        calc ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a k p|
            = ∑ k : Fin n, ∑ q : Fin n, ∑ p : Fin n, |a i q| * |a k p| :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ q : Fin n, ∑ k : Fin n, ∑ p : Fin n, |a i q| * |a k p| := Finset.sum_comm
          _ = ∑ q : Fin n, |a i q| * ∑ k : Fin n, ∑ p : Fin n, |a k p| :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [← h1]; simp_rw [← Finset.sum_mul]
    rw [heq]
    have hcs : (∑ i : Fin n, ∑ q : Fin n, |a i q|) ^ 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun _ ↦ (1 : ℝ)) (fun x ↦ |a x.1 x.2|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type,
        sq_abs] at h
      rw [hsq] at h; linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
    calc _ ≤ ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) * ((n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hcs hn1_pos.le
      _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by ring
  linarith

private lemma bilinear_zero_overlap_le (hn : 6 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 100)
    (hsum_abs_sq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * a i p ^ 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1)) :
    ∫ π, (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
      ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
        (a i (π k) * a k (π i)) * (a l (π m) * a m (π l)))
      ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 30 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  set Λ : ℝ := ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3
  have hΛ_le : Λ ≤ (n : ℝ) / 100 := by have := (div_le_iff₀ hn_pos).mp hγ; linarith
  rw [int_sum']; simp_rw [int_sum']
  have hpull : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
      ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
        ∫ π, (a i (π k) * a k (π i)) * (a l (π m) * a m (π l)) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          a i q * a k p * ∑ l ∈ (Finset.univ.erase i).erase k,
            ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
              ∑ r ∈ (Finset.univ.erase p).erase q,
                ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, a l s * a m r := by
    have hstep (i k : Fin n) (hk : k ∈ Finset.univ.erase i)
        (l : Fin n) (hl : l ∈ (Finset.univ.erase i).erase k)
        (m : Fin n) (hm : m ∈ ((Finset.univ.erase i).erase k).erase l) :
        ∫ π, (a i (π k) * a k (π i)) * (a l (π m) * a m (π l)) ∂Equiv.Perm.uniformMeasure (Fin n) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
            ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, (a i q * a k p) * (a l s * a m r) :=
      integral_perm_apply_quad (by omega) (Finset.mem_erase.mp hk).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).1.symm
        (Finset.mem_erase.mp hl).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm (Finset.mem_erase.mp hm).1.symm
        (fun p q r s ↦ (a i q * a k p) * (a l s * a m r))
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hcomm : ∑ l ∈ (Finset.univ.erase i).erase k,
        ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
          ∫ π, (a i (π k) * a k (π i)) * (a l (π m) * a m (π l))
            ∂Equiv.Perm.uniformMeasure (Fin n) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
          ∑ l ∈ (Finset.univ.erase i).erase k, ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
            ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
              ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, (a i q * a k p) * (a l s * a m r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ hstep i k hk l hl m hm
    rw [hcomm]; congr 1
    calc ∑ l ∈ (Finset.univ.erase i).erase k, ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
            ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, (a i q * a k p) * (a l s * a m r)
        = ∑ l ∈ (Finset.univ.erase i).erase k, ∑ p : Fin n,
          ∑ m ∈ ((Finset.univ.erase i).erase k).erase l, ∑ q ∈ Finset.univ.erase p,
            ∑ r ∈ (Finset.univ.erase p).erase q,
              ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, (a i q * a k p) * (a l s * a m r) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin n, ∑ l ∈ (Finset.univ.erase i).erase k,
          ∑ m ∈ ((Finset.univ.erase i).erase k).erase l, ∑ q ∈ Finset.univ.erase p,
            ∑ r ∈ (Finset.univ.erase p).erase q,
              ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, (a i q * a k p) * (a l s * a m r) :=
          Finset.sum_comm
      _ = ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, a i q * a k p *
          ∑ l ∈ (Finset.univ.erase i).erase k, ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
            ∑ r ∈ (Finset.univ.erase p).erase q,
              ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, a l s * a m r :=
          Finset.sum_congr rfl fun p _ ↦ by
            calc ∑ l ∈ (Finset.univ.erase i).erase k,
                  ∑ m ∈ ((Finset.univ.erase i).erase k).erase l, ∑ q ∈ Finset.univ.erase p,
                    ∑ r ∈ (Finset.univ.erase p).erase q,
                      ∑ s ∈ ((Finset.univ.erase p).erase q).erase r,
                        (a i q * a k p) * (a l s * a m r)
                = ∑ l ∈ (Finset.univ.erase i).erase k, ∑ q ∈ Finset.univ.erase p,
                  ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
                    ∑ r ∈ (Finset.univ.erase p).erase q,
                      ∑ s ∈ ((Finset.univ.erase p).erase q).erase r,
                        (a i q * a k p) * (a l s * a m r) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ q ∈ Finset.univ.erase p, ∑ l ∈ (Finset.univ.erase i).erase k,
                  ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
                    ∑ r ∈ (Finset.univ.erase p).erase q,
                      ∑ s ∈ ((Finset.univ.erase p).erase q).erase r,
                        (a i q * a k p) * (a l s * a m r) := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun q _ ↦ by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
                  simp_rw [← Finset.mul_sum]
  rw [hpull]
  have hinner_eq (i k p q : Fin n) (hik : i ≠ k) (hpq : p ≠ q) :
      ∑ l ∈ (Finset.univ.erase i).erase k, ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
        ∑ r ∈ (Finset.univ.erase p).erase q, ∑ s ∈ ((Finset.univ.erase p).erase q).erase r,
          a l s * a m r =
      (a i p + a i q + a k p + a k q) ^ 2 -
        (∑ r ∈ (Finset.univ.erase p).erase q, (a i r + a k r) ^ 2) -
        (∑ m ∈ (Finset.univ.erase i).erase k, (a m p + a m q) ^ 2) +
        ∑ m ∈ (Finset.univ.erase i).erase k, ∑ r ∈ (Finset.univ.erase p).erase q, a m r ^ 2 := by
    let U := (Finset.univ.erase i).erase k
    let V := (Finset.univ.erase p).erase q
    have hsum_U (s : Fin n) : ∑ l ∈ U, a l s = -(a i s + a k s) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
        Finset.sum_erase_eq_sub (Finset.mem_univ i), ha.2 s]; ring
    have hsum_V (l : Fin n) : ∑ s ∈ V, a l s = -(a l p + a l q) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
        Finset.sum_erase_eq_sub (Finset.mem_univ p), ha.1 l]; ring
    have hsum_UV : ∑ m ∈ U, ∑ r ∈ V, a m r = a i p + a i q + a k p + a k q := by
      simp_rw [hsum_V, Finset.sum_neg_distrib, Finset.sum_add_distrib, hsum_U]; ring
    have hswap_lm : ∑ l ∈ U, ∑ m ∈ U.erase l, ∑ r ∈ V, ∑ s ∈ V.erase r, a l s * a m r =
        ∑ m ∈ U, ∑ r ∈ V, a m r * ∑ l ∈ U.erase m, ∑ s ∈ V.erase r, a l s := by
      rw [sum_erase_swap U (fun l m ↦ ∑ r ∈ V, ∑ s ∈ V.erase r, a l s * a m r)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap_lm]
    have hinner_ls (m : Fin n) (hm : m ∈ U) (r : Fin n) (hr : r ∈ V) :
        ∑ l ∈ U.erase m, ∑ s ∈ V.erase r, a l s =
          (a i p + a i q + a k p + a k q) + (a i r + a k r) + (a m p + a m q) + a m r := by
      have h1 (l : Fin n) : ∑ s ∈ V.erase r, a l s = -(a l p + a l q) - a l r := by
        rw [Finset.sum_erase_eq_sub hr, hsum_V l]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_erase_eq_sub hm, Finset.sum_erase_eq_sub hm, Finset.sum_erase_eq_sub hm,
        hsum_U p, hsum_U q, hsum_U r]; ring
    have hstep : ∑ m ∈ U, ∑ r ∈ V, a m r * ∑ l ∈ U.erase m, ∑ s ∈ V.erase r, a l s =
        ∑ m ∈ U, ∑ r ∈ V, (a m r * (a i p + a i q + a k p + a k q) +
          a m r * (a i r + a k r) + a m r * (a m p + a m q) + a m r ^ 2) :=
      Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun r hr ↦ by
        rw [hinner_ls m hm r hr]; ring
    rw [hstep]; simp_rw [Finset.sum_add_distrib]
    have hA : ∑ m ∈ U, ∑ r ∈ V, a m r * (a i p + a i q + a k p + a k q) =
        (a i p + a i q + a k p + a k q) ^ 2 := by simp_rw [← Finset.sum_mul]; rw [hsum_UV, sq]
    have hB : ∑ m ∈ U, ∑ r ∈ V, a m r * (a i r + a k r) = -(∑ r ∈ V, (a i r + a k r) ^ 2) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_mul, hsum_U r]; ring
    have hC : ∑ m ∈ U, ∑ r ∈ V, a m r * (a m p + a m q) = -(∑ m ∈ U, (a m p + a m q) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_mul, hsum_V m]; ring
    rw [hA, hB, hC]; ring
  have hinner_abs (i k p q : Fin n) (hik : i ≠ k) (hpq : p ≠ q) :
      |∑ l ∈ (Finset.univ.erase i).erase k, ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
        ∑ r ∈ (Finset.univ.erase p).erase q, ∑ s ∈ ((Finset.univ.erase p).erase q).erase r,
          a l s * a m r| ≤
      4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2) +
        2 * (∑ r : Fin n, (a i r ^ 2 + a k r ^ 2)) +
        2 * (∑ m : Fin n, (a m p ^ 2 + a m q ^ 2)) + ((n : ℝ) - 1) := by
    rw [hinner_eq i k p q hik hpq]
    have h1 : (a i p + a i q + a k p + a k q) ^ 2 ≤
        4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2) := by
      nlinarith [sq_nonneg (a i p - a i q), sq_nonneg (a i p - a k p), sq_nonneg (a i p - a k q),
        sq_nonneg (a i q - a k p), sq_nonneg (a i q - a k q), sq_nonneg (a k p - a k q)]
    have h2 : ∑ r ∈ (Finset.univ.erase p).erase q, (a i r + a k r) ^ 2 ≤
        2 * ∑ r : Fin n, (a i r ^ 2 + a k r ^ 2) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun r _ ↦ show (a i r + a k r) ^ 2 ≤ 2 * (a i r ^ 2 + a k r ^ 2)
        by nlinarith [sq_nonneg (a i r - a k r)]).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ by positivity)
    have h3 : ∑ m ∈ (Finset.univ.erase i).erase k, (a m p + a m q) ^ 2 ≤
        2 * ∑ m : Fin n, (a m p ^ 2 + a m q ^ 2) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun m _ ↦ show (a m p + a m q) ^ 2 ≤ 2 * (a m p ^ 2 + a m q ^ 2)
        by nlinarith [sq_nonneg (a m p - a m q)]).trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ by positivity)
    have h4' : ∑ m ∈ (Finset.univ.erase i).erase k, ∑ r ∈ (Finset.univ.erase p).erase q,
        a m r ^ 2 ≤ (n : ℝ) - 1 := by
      rw [← hsq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun m _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ ∑ r ∈ (Finset.univ.erase p).erase q, (a i r + a k r) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn3 : 0 ≤ ∑ m ∈ (Finset.univ.erase i).erase k, (a m p + a m q) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn4 : 0 ≤ ∑ m ∈ (Finset.univ.erase i).erase k, ∑ r ∈ (Finset.univ.erase p).erase q,
        a m r ^ 2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_le]; constructor <;> linarith [sq_nonneg (a i p + a i q + a k p + a k q)]
  have hquad_bd : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
      a i q * a k p * ∑ l ∈ (Finset.univ.erase i).erase k,
        ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
          ∑ r ∈ (Finset.univ.erase p).erase q,
            ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, a l s * a m r ≤
      8 * (n : ℝ) * ((n : ℝ) - 1) * Λ + 8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) +
        9 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    let B (i k p q : Fin n) : ℝ :=
      |a i q| * |a k p| * (4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2)) +
        |a i q| * |a k p| * (2 * ∑ r : Fin n, (a i r ^ 2 + a k r ^ 2)) +
        |a i q| * |a k p| * (2 * ∑ m : Fin n, (a m p ^ 2 + a m q ^ 2)) +
        |a i q| * |a k p| * ((n : ℝ) - 1)
    have hB_nn (i k p q : Fin n) : 0 ≤ B i k p q := by
      have hab : 0 ≤ |a i q| * |a k p| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have h1 : 0 ≤ ∑ r : Fin n, (a i r ^ 2 + a k r ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h2 : 0 ≤ ∑ m : Fin n, (a m p ^ 2 + a m q ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h0 : 0 ≤ 4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2) :=
        mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (sq_nonneg _)) (sq_nonneg _))
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hab h0)
        (mul_nonneg hab (mul_nonneg two_pos.le h1)))
        (mul_nonneg hab (mul_nonneg two_pos.le h2))) (mul_nonneg hab hn1_pos.le)
    have hstep : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        a i q * a k p * ∑ l ∈ (Finset.univ.erase i).erase k,
          ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
            ∑ r ∈ (Finset.univ.erase p).erase q,
              ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, a l s * a m r ≤
        ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, B i k p q := by
      refine Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun p _ ↦
        Finset.sum_le_sum fun q hq ↦ ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB_nn _ _ _ _).trans
        (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            hB_nn _ _ _ _))
      have habs : a i q * a k p * ∑ l ∈ (Finset.univ.erase i).erase k,
            ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
              ∑ r ∈ (Finset.univ.erase p).erase q,
                ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, a l s * a m r ≤
          |a i q| * |a k p| * |∑ l ∈ (Finset.univ.erase i).erase k,
            ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
              ∑ r ∈ (Finset.univ.erase p).erase q,
                ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, a l s * a m r| := by
        calc _ ≤ |a i q * a k p * ∑ l ∈ (Finset.univ.erase i).erase k,
              ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
                ∑ r ∈ (Finset.univ.erase p).erase q,
                  ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, a l s * a m r| := le_abs_self _
          _ = _ := by rw [abs_mul, abs_mul]
      exact habs.trans ((mul_le_mul_of_nonneg_left (hinner_abs i k p q
        (Finset.mem_erase.mp hk).1.symm (Finset.mem_erase.mp hq).1.symm)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by dsimp only [B]; ring))
    refine hstep.trans ?_
    have hadd : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, B i k p q =
        (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          |a i q| * |a k p| * (4 * (a i p ^ 2 + a i q ^ 2 + a k p ^ 2 + a k q ^ 2))) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          |a i q| * |a k p| * (2 * ∑ r : Fin n, (a i r ^ 2 + a k r ^ 2))) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          |a i q| * |a k p| * (2 * ∑ m : Fin n, (a m p ^ 2 + a m q ^ 2))) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          |a i q| * |a k p| * ((n : ℝ) - 1)) := by
      dsimp only [B]; simp_rw [Finset.sum_add_distrib]
    rw [hadd]; exact bilinear_zero_overlap_quad_bd hn hsq hsum_abs_sq
  calc _ ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
        (8 * (n : ℝ) * ((n : ℝ) - 1) * Λ + 8 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) +
          9 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hquad_bd (by positivity)
    _ ≤ 30 := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        have h1 : 8 * (n : ℝ) * ((n : ℝ) - 1) * Λ ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
          have := mul_le_mul_of_nonneg_left hΛ_le
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ)) hn1_pos.le)
          linarith [mul_nonneg (sq_nonneg (n : ℝ)) hn1_pos.le]
        have hpoly : 9 * (n : ℝ) + 9 * (n : ℝ) * ((n : ℝ) - 1) ≤
            30 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) := by nlinarith [sq_nonneg ((n : ℝ) - 6)]
        have hmul := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hn_pos.le hn1_pos.le)
        linarith

/-- Second-moment bound on the off-diagonal bilinear term
$B_{\mathrm{off}}(\pi) = \sum_{i \neq k} a_{i, \pi(k)} a_{k, \pi(i)}$ for $n \ge 6$ and
$\Lambda / n \le 1 / 100$. -/
theorem integral_bilinear_off_sq_le (hn : 6 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 100) :
    ∫ π, (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, a i (π k) * a k (π i)) ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 56 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  obtain ⟨_, _, _, _, _, hrow_abs, hcol_abs⟩ := matrix_entry_norm_bounds (by omega) a hsq
  let φ (i k p q : Fin n) : ℝ := a i q * a k p
  have hsplit_pi (π : Equiv.Perm (Fin n)) :
      (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, a i (π k) * a k (π i)) ^ 2 =
        (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
          φ i k (π i) (π k) * (φ i k (π i) (π k) + φ k i (π k) (π i))) +
        (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase k,
          φ i k (π i) (π k) * (φ i m (π i) (π m) + φ m i (π m) (π i) +
            φ k m (π k) (π m) + φ m k (π m) (π k))) +
        (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          ∑ m ∈ ((Finset.univ.erase i).erase k).erase l,
            φ i k (π i) (π k) * φ l m (π l) (π m)) := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_distinct_pairs_split (Finset.mem_erase.mp hk).1.symm (fun l m ↦ φ l m (π l) (π m)),
        mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rfl
  simp_rw [hsplit_pi]; rw [int_add', int_add']
  have hsum_sq_sq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, a i q ^ 2 * a k p ^ 2 =
      ((n : ℝ) - 1) ^ 2 := by
    have h1 : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, a i q ^ 2 * a k p ^ 2 =
        (∑ i : Fin n, ∑ q : Fin n, a i q ^ 2) * (∑ k : Fin n, ∑ p : Fin n, a k p ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      calc ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, a i q ^ 2 * a k p ^ 2
          = ∑ k : Fin n, ∑ q : Fin n, ∑ p : Fin n, a i q ^ 2 * a k p ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ q : Fin n, ∑ k : Fin n, ∑ p : Fin n, a i q ^ 2 * a k p ^ 2 := Finset.sum_comm
        _ = ∑ q : Fin n, a i q ^ 2 * ∑ k : Fin n, ∑ p : Fin n, a k p ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum]
    rw [h1, hsq, sq]
  have hsum_abs_sq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a k p| * a i p ^ 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hre : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a k p| * a i p ^ 2 =
        ∑ i : Fin n, ∑ p : Fin n,
          a i p ^ 2 * ((∑ q : Fin n, |a i q|) * (∑ k : Fin n, |a k p|)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]
    calc _ ≤ ∑ i : Fin n, ∑ p : Fin n, a i p ^ 2 * ((n : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul (hrow_abs i) (hcol_abs p) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              hn_pos.le) (sq_nonneg _)
      _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by simp_rw [← Finset.sum_mul]; rw [hsq]; ring
  have hsum_abs_colsq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      |a i q| * |a i p| * a k p ^ 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hre : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a i p| * a k p ^ 2 =
        ∑ p : Fin n, (∑ k : Fin n, a k p ^ 2) * ∑ i : Fin n, |a i p| * ∑ q : Fin n, |a i q| := by
      calc ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a i p| * a k p ^ 2
          = ∑ k : Fin n, ∑ i : Fin n, ∑ p : Fin n, ∑ q : Fin n, |a i q| * |a i p| * a k p ^ 2 :=
            Finset.sum_comm
        _ = ∑ k : Fin n, ∑ p : Fin n, ∑ i : Fin n, ∑ q : Fin n, |a i q| * |a i p| * a k p ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ q : Fin n, |a i q| * |a i p| * a k p ^ 2 :=
            Finset.sum_comm
        _ = ∑ p : Fin n, (∑ k : Fin n, a k p ^ 2) * ∑ i : Fin n, |a i p| * ∑ q : Fin n, |a i q| :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]
    calc _ ≤ ∑ p : Fin n, (∑ k : Fin n, a k p ^ 2) * ((n : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_abs i)
              (abs_nonneg _)).trans (by rw [← Finset.sum_mul]
                                        exact mul_le_mul_of_nonneg_right (hcol_abs p) hn_pos.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by rw [← Finset.sum_mul, Finset.sum_comm, hsq]; ring
  have hsum_abs_rowsq : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      a i q ^ 2 * |a k p| * |a i p| ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hre : ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, a i q ^ 2 * |a k p| * |a i p| =
        ∑ i : Fin n, (∑ q : Fin n, a i q ^ 2) * ∑ p : Fin n, |a i p| * ∑ k : Fin n, |a k p| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, a i q ^ 2 * |a k p| * |a i p|
          = ∑ p : Fin n, ∑ k : Fin n, ∑ q : Fin n, a i q ^ 2 * |a k p| * |a i p| := Finset.sum_comm
        _ = ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, a i q ^ 2 * |a k p| * |a i p| :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ q : Fin n, ∑ p : Fin n, ∑ k : Fin n, a i q ^ 2 * |a k p| * |a i p| := Finset.sum_comm
        _ = (∑ q : Fin n, a i q ^ 2) * ∑ p : Fin n, |a i p| * ∑ k : Fin n, |a k p| := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hre]
    calc _ ≤ ∑ i : Fin n, (∑ q : Fin n, a i q ^ 2) * ((n : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hcol_abs p)
              (abs_nonneg _)).trans (by rw [← Finset.sum_mul]
                                        exact mul_le_mul_of_nonneg_right (hrow_abs i) hn_pos.le))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by rw [← Finset.sum_mul, hsq]; ring
  have hT2 : ∫ π, (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
      φ i k (π i) (π k) * (φ i k (π i) (π k) + φ k i (π k) (π i)))
      ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 2 := by
    rw [int_sum']; simp_rw [int_sum']
    have hsum : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        ∫ π, φ i k (π i) (π k) * (φ i k (π i) (π k) + φ k i (π k) (π i))
          ∂Equiv.Perm.uniformMeasure (Fin n) =
        (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, a i q ^ 2 * a k p ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_perm_apply_pair (Finset.mem_erase.mp hk).1.symm
        (fun p q ↦ φ i k p q * (φ i k p q + φ k i q p)),
        show ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, φ i k p q * (φ i k p q + φ k i q p) =
            2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, a i q ^ 2 * a k p ^ 2 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by simp only [φ]; ring]; ring
    rw [hsum]
    have hle : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        a i q ^ 2 * a k p ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by
      rw [← hsum_sq_sq]
      exact Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity).trans (Finset.sum_le_sum fun k _ ↦
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity)
    calc _ ≤ (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 2 := by
          rw [show (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) - 1) ^ 2 = 2 * ((n : ℝ) - 1) / (n : ℝ)
            by field_simp [hn_pos.ne', hn1_pos.ne'], div_le_iff₀ hn_pos]; linarith
  have hT1 : ∫ π, (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase k,
      φ i k (π i) (π k) * (φ i m (π i) (π m) + φ m i (π m) (π i) +
        φ k m (π k) (π m) + φ m k (π m) (π k)))
      ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 24 := by
    rw [int_sum']; simp_rw [int_sum']
    have hpull : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase k,
        ∫ π, φ i k (π i) (π k) * (φ i m (π i) (π m) + φ m i (π m) (π i) +
          φ k m (π k) (π m) + φ m k (π m) (π k)) ∂Equiv.Perm.uniformMeasure (Fin n) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) *
          ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase k,
            ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
              (2 * (a i q * a k p * a i r * a m p) + 2 * (a i q * a k p * a k r * a m q)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [integral_perm_apply_triple (by omega) (Finset.mem_erase.mp hk).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm (Finset.mem_erase.mp hm).1.symm
        (fun p q r ↦ φ i k p q * (φ i m p r + φ m i r p + φ k m q r + φ m k r q))]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun r _ ↦ by simp only [φ]; ring
    rw [hpull]
    have hred1 (i k : Fin n) (hik : i ≠ k) :
        ∑ m ∈ (Finset.univ.erase i).erase k, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          ∑ r ∈ (Finset.univ.erase p).erase q, a i q * a k p * a i r * a m p =
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          a i q * a k p * (a i p + a i q) * (a i p + a k p) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      have hr : ∑ r ∈ (Finset.univ.erase p).erase q, a i r = -(a i p + a i q) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ p), ha.1 i]; ring
      have hm : ∑ m ∈ (Finset.univ.erase i).erase k, a m p = -(a i p + a k p) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ i), ha.2 p]; ring
      calc _ = (a i q * a k p) * (∑ m ∈ (Finset.univ.erase i).erase k, a m p) *
              (∑ r ∈ (Finset.univ.erase p).erase q, a i r) := by
            rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = a i q * a k p * (a i p + a i q) * (a i p + a k p) := by rw [hr, hm]; ring
    have hred2 (i k : Fin n) (hik : i ≠ k) :
        ∑ m ∈ (Finset.univ.erase i).erase k, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          ∑ r ∈ (Finset.univ.erase p).erase q, a i q * a k p * a k r * a m q =
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          a i q * a k p * (a k p + a k q) * (a i q + a k q) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
      have hr : ∑ r ∈ (Finset.univ.erase p).erase q, a k r = -(a k p + a k q) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ p), ha.1 k]; ring
      have hm : ∑ m ∈ (Finset.univ.erase i).erase k, a m q = -(a i q + a k q) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
          Finset.sum_erase_eq_sub (Finset.mem_univ i), ha.2 q]; ring
      calc _ = (a i q * a k p) * (∑ m ∈ (Finset.univ.erase i).erase k, a m q) *
              (∑ r ∈ (Finset.univ.erase p).erase q, a k r) := by
            rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = a i q * a k p * (a k p + a k q) * (a i q + a k q) := by rw [hr, hm]; ring
    have hhalf_bd : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        a i q * a k p * (a i p + a i q) * (a i p + a k p) ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      have hpt (i k p q : Fin n) : a i q * a k p * (a i p + a i q) * (a i p + a k p) ≤
          |a i q| * |a k p| * a i p ^ 2 + |a i q| * |a i p| * a k p ^ 2 +
            a i q ^ 2 * |a k p| * |a i p| + a i q ^ 2 * a k p ^ 2 := by
        calc _ ≤ |a i q * a k p * (a i p + a i q) * (a i p + a k p)| := le_abs_self _
          _ = |a i q| * |a k p| * (|a i p + a i q| * |a i p + a k p|) := by
              simp only [abs_mul]; ring
          _ ≤ |a i q| * |a k p| * ((|a i p| + |a i q|) * (|a i p| + |a k p|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (abs_add_le _ _) (abs_add_le _ _)
                (abs_nonneg _) (by positivity)) (by positivity)
          _ = |a i q| * |a k p| * a i p ^ 2 + |a i q| * |a i p| * a k p ^ 2 +
              a i q ^ 2 * |a k p| * |a i p| + a i q ^ 2 * a k p ^ 2 := by
              rw [← sq_abs (a i p), ← sq_abs (a k p), ← sq_abs (a i q)]; ring
      calc _ ≤ ∑ i : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            (|a i q| * |a k p| * a i p ^ 2 + |a i q| * |a i p| * a k p ^ 2 +
              a i q ^ 2 * |a k p| * |a i p| + a i q ^ 2 * a k p ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦
              Finset.sum_le_sum fun q _ ↦ hpt i k p q).trans
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity).trans
              (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
                  positivity))
        _ ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
            simp_rw [Finset.sum_add_distrib]
            have hsq_le : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by nlinarith
            linarith [hsum_abs_sq, hsum_abs_colsq, hsum_abs_rowsq, hsum_sq_sq]
    have hhalf2_bd : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        a i q * a k p * (a k p + a k q) * (a i q + a k q) ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      have hcomm : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          a i q * a k p * (a k p + a k q) * (a i q + a k q) =
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          a i q * a k p * (a i p + a i q) * (a i p + a k p) := by
        rw [sum_erase_swap Finset.univ (fun i k ↦ ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          a i q * a k p * (a k p + a k q) * (a i q + a k q))]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_erase_swap Finset.univ
          (fun p q ↦ a i q * a k p * (a k p + a k q) * (a i q + a k q))]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hcomm]; exact hhalf_bd
    have htot1 : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase k,
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
          (2 * (a i q * a k p * a i r * a m p) + 2 * (a i q * a k p * a k r * a m q)) ≤
        16 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1_eq : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase k,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
            a i q * a k p * a i r * a m p =
          ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
            a i q * a k p * (a i p + a i q) * (a i p + a k p) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦
          hred1 i k (Finset.mem_erase.mp hk).1.symm
      have hs2_eq : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase k,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
            a i q * a k p * a k r * a m q =
          ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
            a i q * a k p * (a k p + a k q) * (a i q + a k q) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦
          hred2 i k (Finset.mem_erase.mp hk).1.symm
      rw [hs1_eq, hs2_eq]; linarith [hhalf_bd, hhalf2_bd]
    calc _ ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * (16 * (n : ℝ) ^ 2 * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left htot1 (by positivity)
      _ = 16 * (n : ℝ) / ((n : ℝ) - 2) := by field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne']
      _ ≤ 24 := by rw [div_le_iff₀ hn2_pos]; linarith
  have hT0 := bilinear_zero_overlap_le hn ha hsq hγ hsum_abs_sq
  linarith

end ConditionalSwapAndBilinear

end ProbabilityTheory
