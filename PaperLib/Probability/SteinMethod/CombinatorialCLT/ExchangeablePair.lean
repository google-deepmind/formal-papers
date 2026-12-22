module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Doubly Centered Matrices, Transposition Exchangeable Pairs, and Concentration

Combinatorial Stein-method foundations for linear permutation statistics
$W(\pi) = \sum_{i = 1}^n a_{i, \pi(i)}$ associated with a doubly centered real $n \times n$ matrix
$a : \mathrm{Fin}\ n \to \mathrm{Fin}\ n \to \mathbb{R}$ under `Equiv.Perm.uniformMeasure (Fin n)`.

## Main declarations

- `ProbabilityTheory.IsDoublyCenteredMatrix`, `isDoublyCenteredMatrix_fin_two_witness`,
  `not_isDoublyCenteredMatrix_fin_two_one`, `exists_isDoublyCenteredMatrix`,
  `exists_not_isDoublyCenteredMatrix`.
- `ProbabilityTheory.permLinearStat`, `ProbabilityTheory.permTransDiff`,
  `ProbabilityTheory.permLinearStat_sub_swap`.
- `ProbabilityTheory.integral_perm_mulRight`, `ProbabilityTheory.integral_perm_apply`,
  `ProbabilityTheory.integral_perm_apply_pair`, `ProbabilityTheory.integral_perm_apply_triple`,
  `ProbabilityTheory.integral_perm_apply_quad`, `ProbabilityTheory.sum_distinct_pairs_split`.
- `ProbabilityTheory.integral_permLinearStat`, `ProbabilityTheory.integral_permLinearStat_sq`,
  `ProbabilityTheory.avg_transposition_diff_permLinearStat`,
  `ProbabilityTheory.integral_transposition_diff_sq`,
  `ProbabilityTheory.integral_transposition_diff_abs_cube_le`.
- `ProbabilityTheory.permTruncatedCondVar`, `ProbabilityTheory.le_integral_permTruncatedCondVar`,
  `ProbabilityTheory.variance_permTruncatedCondVar_le` ($\mathrm{Var}(\eta_\delta) \le
  \frac{9}{2}\delta^2$), `ProbabilityTheory.permLinearStat_concentration_le`
  ($\mathbb{P}(z \le W \le z + t) \le t + \frac{50}{n}\sum_{i,j}|a_{i,j}|^3$).

## References

* Pandelis Dodos, Konstantinos Tyros, *Anticoncentration and Berry–Esseen bounds for random
  tensors*, arXiv:2205.00708 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Finset
namespace ProbabilityTheory
/-! ### 1. Doubly Centered Matrices and Linear Permutation Statistics -/
section DoublyCenteredAndLinearStat

/-- A real $n \times n$ matrix $a : \mathrm{Fin}\ n \to \mathrm{Fin}\ n \to \mathbb{R}$ is
*doubly centered* if every row sum and every column sum vanishes. -/
def IsDoublyCenteredMatrix {n : ℕ} (a : Fin n → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, a i j = 0) ∧ (∀ j : Fin n, ∑ i : Fin n, a i j = 0)
/-- Definitional equation for `IsDoublyCenteredMatrix`. -/
theorem isDoublyCenteredMatrix_def {n : ℕ} (a : Fin n → Fin n → ℝ) :
    IsDoublyCenteredMatrix a =
      ((∀ i : Fin n, ∑ j : Fin n, a i j = 0) ∧ (∀ j : Fin n, ∑ i : Fin n, a i j = 0)) := rfl
/-- Unfolding characterization of `IsDoublyCenteredMatrix`. -/
@[simp, grind =] theorem isDoublyCenteredMatrix_iff {n : ℕ} {a : Fin n → Fin n → ℝ} :
    IsDoublyCenteredMatrix a ↔
      (∀ i : Fin n, ∑ j : Fin n, a i j = 0) ∧ (∀ j : Fin n, ∑ i : Fin n, a i j = 0) := Iff.rfl
/-- The zero matrix is doubly centered. -/
theorem isDoublyCenteredMatrix_zero (n : ℕ) :
    IsDoublyCenteredMatrix (0 : Fin n → Fin n → ℝ) := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
/-- Negating a doubly centered matrix preserves double centering. -/
theorem IsDoublyCenteredMatrix.neg {n : ℕ} {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a) :
    IsDoublyCenteredMatrix (fun i j ↦ -a i j) :=
  ⟨fun i ↦ by simp [ha.1 i], fun j ↦ by simp [ha.2 j]⟩
/-- The sum of two doubly centered matrices is doubly centered. -/
theorem IsDoublyCenteredMatrix.add {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hb : IsDoublyCenteredMatrix b) :
    IsDoublyCenteredMatrix (fun i j ↦ a i j + b i j) :=
  ⟨fun i ↦ by rw [Finset.sum_add_distrib, ha.1 i, hb.1 i, add_zero],
   fun j ↦ by rw [Finset.sum_add_distrib, ha.2 j, hb.2 j, add_zero]⟩
/-- The difference of two doubly centered matrices is doubly centered. -/
theorem IsDoublyCenteredMatrix.sub {n : ℕ} {a b : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hb : IsDoublyCenteredMatrix b) :
    IsDoublyCenteredMatrix (fun i j ↦ a i j - b i j) :=
  ⟨fun i ↦ by rw [Finset.sum_sub_distrib, ha.1 i, hb.1 i, sub_zero],
   fun j ↦ by rw [Finset.sum_sub_distrib, ha.2 j, hb.2 j, sub_zero]⟩
/-- Scaling a doubly centered matrix preserves double centering. -/
theorem IsDoublyCenteredMatrix.const_mul {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (c : ℝ) : IsDoublyCenteredMatrix (fun i j ↦ c * a i j) :=
  ⟨fun i ↦ by rw [← Finset.mul_sum, ha.1 i, mul_zero],
   fun j ↦ by rw [← Finset.mul_sum, ha.2 j, mul_zero]⟩
/-- Transposing a doubly centered matrix preserves double centering. -/
theorem IsDoublyCenteredMatrix.transpose {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) : IsDoublyCenteredMatrix (fun i j ↦ a j i) := ⟨ha.2, ha.1⟩
/-- The grand entry sum of a doubly centered matrix vanishes. -/
theorem IsDoublyCenteredMatrix.sum_eq_zero {n : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) : ∑ i : Fin n, ∑ j : Fin n, a i j = 0 := by simp [ha.1]
/-- Positive `[Nontrivial]` witness on `Fin 2`: diagonal `1 / 2`, off-diagonal `-1 / 2` is doubly
centered with squared Frobenius norm `1 = 2 - 1`. -/
theorem isDoublyCenteredMatrix_fin_two_witness :
    IsDoublyCenteredMatrix (fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∧
      ∑ i : Fin 2, ∑ j : Fin 2,
        (if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ^ 2 = (2 : ℝ) - 1 :=
  ⟨⟨fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two],
    fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two]⟩, by norm_num [Fin.sum_univ_two]⟩
/-- Negative `[Nontrivial]` witness on `Fin 2`: the all-ones matrix is not doubly centered. -/
theorem not_isDoublyCenteredMatrix_fin_two_one :
    ¬ IsDoublyCenteredMatrix (fun _ _ : Fin 2 ↦ (1 : ℝ)) := fun ⟨h, _⟩ ↦ by
  have h0 := h 0; norm_num [Fin.sum_univ_two] at h0
/-- Existential positive witness for `IsDoublyCenteredMatrix` on a nontrivial index type. -/
theorem exists_isDoublyCenteredMatrix :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (a : Fin n → Fin n → ℝ),
      IsDoublyCenteredMatrix a ∧ ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1 :=
  ⟨2, inferInstance, fun i j ↦ if i = j then 1 / 2 else -(1 / 2),
    isDoublyCenteredMatrix_fin_two_witness⟩
/-- Existential negative witness for `IsDoublyCenteredMatrix` on a nontrivial index type. -/
theorem exists_not_isDoublyCenteredMatrix :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (a : Fin n → Fin n → ℝ), ¬ IsDoublyCenteredMatrix a :=
  ⟨2, inferInstance, fun _ _ ↦ 1, not_isDoublyCenteredMatrix_fin_two_one⟩
/-- The linear permutation statistic $W(\pi) = \sum_{i \in \mathrm{Fin}\ n} a_{i, \pi(i)}$. -/
def permLinearStat {n : ℕ} (a : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, a i (π i)
/-- Definitional equation for `permLinearStat`. -/
theorem permLinearStat_def {n : ℕ} (a : Fin n → Fin n → ℝ) :
    permLinearStat a = fun π ↦ ∑ i : Fin n, a i (π i) := rfl
/-- Pointwise evaluation of `permLinearStat a` at `π : Equiv.Perm (Fin n)`. -/
@[simp, grind =] theorem permLinearStat_apply {n : ℕ} (a : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) : permLinearStat a π = ∑ i : Fin n, a i (π i) := rfl
/-- Additivity of `permLinearStat` in the matrix argument. -/
theorem permLinearStat_add {n : ℕ} (a b : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    permLinearStat (fun i j ↦ a i j + b i j) π = permLinearStat a π + permLinearStat b π := by
  simp [permLinearStat_apply, Finset.sum_add_distrib]
/-- Subtraction of `permLinearStat` in the matrix argument. -/
theorem permLinearStat_sub {n : ℕ} (a b : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    permLinearStat (fun i j ↦ a i j - b i j) π = permLinearStat a π - permLinearStat b π := by
  simp [permLinearStat_apply, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `permLinearStat` in the matrix argument. -/
theorem permLinearStat_const_mul {n : ℕ} (c : ℝ) (a : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    permLinearStat (fun i j ↦ c * a i j) π = c * permLinearStat a π := by
  simp [permLinearStat_apply, Finset.mul_sum]
private lemma measurable_of_perm_fin {n : ℕ} {β : Type*} [MeasurableSpace β]
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (f : Equiv.Perm (Fin n) → β) : Measurable f := fun _ _ ↦ (Set.toFinite _).measurableSet
/-- `permLinearStat a` is measurable on `Equiv.Perm (Fin n)`. -/
theorem measurable_permLinearStat {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (a : Fin n → Fin n → ℝ) :
    Measurable (permLinearStat a) := measurable_of_perm_fin _
/-- `permLinearStat a` is integrable under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integrable_permLinearStat {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (a : Fin n → Fin n → ℝ) :
    Integrable (permLinearStat a) (Equiv.Perm.uniformMeasure (Fin n)) :=
  Equiv.Perm.integrable_uniformMeasure _
/-- The $2 \times 2$ transposition difference kernel
$\Delta_a(i, j, p, q) = a_{i, p} + a_{j, q} - a_{i, q} - a_{j, p}$. -/
def permTransDiff {n : ℕ} (a : Fin n → Fin n → ℝ) (i j p q : Fin n) : ℝ :=
  a i p + a j q - a i q - a j p
/-- Definitional equation for `permTransDiff`. -/
theorem permTransDiff_def {n : ℕ} (a : Fin n → Fin n → ℝ) (i j p q : Fin n) :
    permTransDiff a i j p q = a i p + a j q - a i q - a j p := rfl
/-- Pointwise evaluation of `permTransDiff`. -/
@[simp, grind =] theorem permTransDiff_apply {n : ℕ} (a : Fin n → Fin n → ℝ) (i j p q : Fin n) :
    permTransDiff a i j p q = a i p + a j q - a i q - a j p := rfl
/-- `permTransDiff` vanishes on diagonal row pairs `i = j`. -/
theorem permTransDiff_self_left {n : ℕ} (a : Fin n → Fin n → ℝ) (i p q : Fin n) :
    permTransDiff a i i p q = 0 := by simp only [permTransDiff_apply]; ring
/-- `permTransDiff` vanishes on diagonal column pairs `p = q`. -/
theorem permTransDiff_self_right {n : ℕ} (a : Fin n → Fin n → ℝ) (i j p : Fin n) :
    permTransDiff a i j p p = 0 := by simp only [permTransDiff_apply]; ring
/-- Swapping row indices negates `permTransDiff`. -/
theorem permTransDiff_swap_rows {n : ℕ} (a : Fin n → Fin n → ℝ) (i j p q : Fin n) :
    permTransDiff a j i p q = -permTransDiff a i j p q := by simp only [permTransDiff_apply]; ring
/-- Swapping column indices negates `permTransDiff`. -/
theorem permTransDiff_swap_cols {n : ℕ} (a : Fin n → Fin n → ℝ) (i j p q : Fin n) :
    permTransDiff a i j q p = -permTransDiff a i j p q := by simp only [permTransDiff_apply]; ring
/-- Simultaneously swapping row and column indices leaves `permTransDiff` invariant. -/
theorem permTransDiff_swap_both {n : ℕ} (a : Fin n → Fin n → ℝ) (i j p q : Fin n) :
    permTransDiff a j i q p = permTransDiff a i j p q := by simp only [permTransDiff_apply]; ring
/-- Exact transposition increment of `permLinearStat`:
$W(\pi) - W(\pi \circ (i\ j)) = \Delta_a(i, j, \pi(i), \pi(j))$. -/
theorem permLinearStat_sub_swap {n : ℕ} (a : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (i j : Fin n) :
    permLinearStat a π - permLinearStat a (π * Equiv.swap i j) =
      permTransDiff a i j (π i) (π j) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [permLinearStat_apply, permTransDiff_apply, ← Finset.sum_sub_distrib,
      Equiv.Perm.mul_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          (Finset.mem_erase.mp hk).1, sub_self],
      add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

end DoublyCenteredAndLinearStat

/-! ### 2. Marginal Expectations and Order-One Exchangeable-Pair Identities -/

section MarginalExpectationsAndMoments

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

private lemma int_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    ∫ π, ∑ x ∈ s, f x π ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∑ x ∈ s, ∫ π, f x π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_finsetSum s fun _ _ ↦ Equiv.Perm.integrable_uniformMeasure _
private lemma int_mono {f g : Equiv.Perm (Fin n) → ℝ} (h : ∀ π, f π ≤ g π) :
    ∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin n) ≤ ∫ π, g π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_mono (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _) h
private lemma int_add (f g : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, (f π + g π) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin n)) +
        ∫ π, g π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_add (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)
private lemma int_sub (f g : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, (f π - g π) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin n)) -
        ∫ π, g π ∂Equiv.Perm.uniformMeasure (Fin n) :=
  integral_sub (Equiv.Perm.integrable_uniformMeasure _) (Equiv.Perm.integrable_uniformMeasure _)
private lemma card_erase_fin {m : ℕ} (hm : 1 ≤ m) (p : Fin m) :
    (#(Finset.univ.erase p) : ℝ) = (m : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hm, Nat.cast_one]
private lemma card_erase2_fin {m : ℕ} (hm : 2 ≤ m) {x y : Fin m} (hxy : x ≠ y) :
    (#((Finset.univ.erase x).erase y) : ℝ) = (m : ℝ) - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
private lemma card_erase3_fin {m : ℕ} (hm : 3 ≤ m) {x y z : Fin m} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : (#(((Finset.univ.erase x).erase y).erase z) : ℝ) = (m : ℝ) - 3 := by
  have hz : z ∈ (Finset.univ.erase x).erase y :=
    Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z⟩⟩
  rw [Finset.card_erase_of_mem hz, Nat.cast_sub (Finset.one_le_card.mpr ⟨z, hz⟩),
    card_erase2_fin (by omega) hxy, Nat.cast_one]; ring
private lemma sum_erase_eq_ite {α : Type*} [DecidableEq α] (s : Finset α) (x : α) (f : α → ℝ) :
    ∑ y ∈ s.erase x, f y = ∑ y ∈ s, if y ≠ x then f y else 0 := by
  rw [← Finset.sum_filter, Finset.filter_ne']
private lemma sum_erase_comm {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, f a b = ∑ a ∈ s, ∑ b ∈ s.erase a, f b a := by
  simp_rw [sum_erase_eq_ite]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    by_cases hab : a = b <;> simp [hab, Ne.symm]
/-- Right multiplication by a fixed permutation preserves integrals under
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_perm_mulRight (f : Equiv.Perm (Fin n) → ℝ) (τ : Equiv.Perm (Fin n)) :
    ∫ π, f (π * τ) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∫ π, f π ∂Equiv.Perm.uniformMeasure (Fin n) := by
  calc ∫ π, f (π * τ) ∂Equiv.Perm.uniformMeasure (Fin n)
      = ∫ σ, f σ ∂(Equiv.Perm.uniformMeasure (Fin n)).map (· * τ) :=
        (integral_map (measurable_of_perm_fin _).aemeasurable
          (measurable_of_perm_fin f).aestronglyMeasurable).symm
    _ = ∫ σ, f σ ∂Equiv.Perm.uniformMeasure (Fin n) := by
        rw [Equiv.Perm.map_mulRight_uniformMeasure]
private lemma integral_ite_eq_uniformMeasure (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P]
    (c : ℝ) :
    ∫ π, (if P π then c else 0) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (Equiv.Perm.uniformMeasure (Fin n)).real {π | P π} * c := by
  have heq : (fun π : Equiv.Perm (Fin n) ↦ if P π then c else 0) =
      {π : Equiv.Perm (Fin n) | P π}.indicator (fun _ ↦ c) := by
    ext π; by_cases h : P π <;> simp [h]
  rw [heq, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul]

/-- Exact single-coordinate marginal expectation under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_perm_apply (i : Fin n) (f : Fin n → ℝ) :
    ∫ π, f (π i) ∂Equiv.Perm.uniformMeasure (Fin n) = (1 / (n : ℝ)) * ∑ p : Fin n, f p := by
  simp_rw [show ∀ π : Equiv.Perm (Fin n), f (π i) = ∑ p : Fin n, if π i = p then f p else 0 from
    fun _ ↦ by simp]
  rw [int_sum]
  simp_rw [integral_ite_eq_uniformMeasure, Equiv.Perm.uniformMeasure_real_apply_eq,
    Fintype.card_fin, one_div, ← Finset.mul_sum]

/-- Exact distinct-pair marginal expectation under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_perm_apply_pair {i j : Fin n} (hij : i ≠ j) (f : Fin n → Fin n → ℝ) :
    ∫ π, f (π i) (π j) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, f p q := by
  have hrepr (π : Equiv.Perm (Fin n)) : f (π i) (π j) =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, if π i = p ∧ π j = q then f p q else 0 := by
    rw [Finset.sum_eq_single (π i)]
    · rw [Finset.sum_eq_single (π j)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · exact fun h ↦ absurd (Finset.mem_erase.mpr
          ⟨π.injective.ne_iff.mpr hij.symm, Finset.mem_univ _⟩) h
    · exact fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hp]
    · simp
  simp_rw [hrepr]; rw [int_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [integral_ite_eq_uniformMeasure,
    Equiv.Perm.uniformMeasure_real_apply_pair_eq hij (Finset.mem_erase.mp hq).1.symm,
    Fintype.card_fin]

private lemma uniformMeasure_real_apply_k {s : Finset (Fin n)} {g : Fin n → Fin n}
    (hg : Set.InjOn g s) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {π | ∀ x ∈ s, π x = g x} =
      ((n).descFactorial #s : ℝ)⁻¹ := by
  simpa [Fintype.card_fin] using
    Equiv.Perm.uniformMeasure_real_eqOn_finset_eq_inv_descFactorial s g hg
/-- Exact distinct-triple marginal expectation under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_perm_apply_triple (hn : 3 ≤ n) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (f : Fin n → Fin n → Fin n → ℝ) :
    ∫ π, f (π i) (π j) (π k) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) *
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q, f p q r := by
  have hrepr (π : Equiv.Perm (Fin n)) : f (π i) (π j) (π k) =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
        if π i = p ∧ π j = q ∧ π k = r then f p q r else 0 := by
    rw [Finset.sum_eq_single (π i) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp),
      Finset.sum_eq_single (π j) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hij.symm, Finset.mem_univ _⟩)
          h),
      Finset.sum_eq_single (π k) (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hjk.symm,
          Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hik.symm, Finset.mem_univ _⟩⟩) h)]
    simp
  simp_rw [hrepr]; rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [integral_ite_eq_uniformMeasure]; congr 1
  have hpq := (Finset.mem_erase.mp hq).1.symm; have hqr := (Finset.mem_erase.mp hr).1.symm
  have hpr := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
  let s : Finset (Fin n) := {i, j, k}
  let g : Fin n → Fin n := fun x ↦ if x = i then p else if x = j then q else r
  have hs : #s = 3 := by rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]; simp [hij, hik]
  have hinj : Set.InjOn g s := fun a ha b hb hab ↦ by
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [g, hij.symm, hik.symm, hjk.symm, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm] at hab ⊢
  rw [show {π : Equiv.Perm (Fin n) | π i = p ∧ π j = q ∧ π k = r} = {π | ∀ x ∈ s, π x = g x} by
      ext π; simp [s, g, hij.symm, hik.symm, hjk.symm], uniformMeasure_real_apply_k hinj, hs]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_one,
    Nat.cast_ofNat, one_div]; ring
/-- Exact distinct-quadruple marginal expectation under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integral_perm_apply_quad (hn : 4 ≤ n) {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∫ π, f (π i) (π j) (π k) (π l) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
          ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, f p q r s := by
  have hrepr (π : Equiv.Perm (Fin n)) : f (π i) (π j) (π k) (π l) =
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
        ∑ s ∈ ((Finset.univ.erase p).erase q).erase r,
          if π i = p ∧ π j = q ∧ π k = r ∧ π l = s then f p q r s else 0 := by
    rw [Finset.sum_eq_single (π i) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h]) (by simp),
      Finset.sum_eq_single (π j) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hij.symm, Finset.mem_univ _⟩)
          h),
      Finset.sum_eq_single (π k) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hjk.symm,
          Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hik.symm, Finset.mem_univ _⟩⟩) h),
      Finset.sum_eq_single (π l) (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ absurd (Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hkl.symm,
          Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hjl.symm,
            Finset.mem_erase.mpr ⟨π.injective.ne_iff.mpr hil.symm, Finset.mem_univ _⟩⟩⟩) h)]
    simp
  simp_rw [hrepr]; rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_ite_eq_uniformMeasure]; congr 1
  have h1 := (Finset.mem_erase.mp hq).1.symm; have h2 := (Finset.mem_erase.mp hr).1.symm
  have h3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
  have h4 := (Finset.mem_erase.mp hs).1.symm
  have h5 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1.symm
  have h6 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).1.symm
  let t : Finset (Fin n) := {i, j, k, l}
  let g : Fin n → Fin n :=
    fun x ↦ if x = i then p else if x = j then q else if x = k then r else s
  have ht : #t = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hkl]
    · simp [hjk, hjl]
    · simp [hij, hik, hil]
  have hinj : Set.InjOn g t := fun a ha b hb hab ↦ by
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [g, hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, hkl.symm, h1, h2, h3, h4, h5, h6,
        h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm] at hab ⊢
  rw [show {π : Equiv.Perm (Fin n) | π i = p ∧ π j = q ∧ π k = r ∧ π l = s} =
        {π | ∀ x ∈ t, π x = g x} by
      ext π; simp [t, g, hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, hkl.symm],
    uniformMeasure_real_apply_k hinj, ht]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_one, Nat.cast_ofNat, one_div]; ring

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
/-- Decomposition of a sum over all ordered distinct pairs `(k, l)` in `Fin n` according to the
overlap `|{k, l} ∩ {i, j}| ∈ {2, 1, 0}` with a fixed distinct pair `i ≠ j`. -/
theorem sum_distinct_pairs_split {i j : Fin n} (hij : i ≠ j) (f : Fin n → Fin n → ℝ) :
    ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, f k l =
      f i j + f j i +
      ∑ m ∈ (Finset.univ.erase i).erase j, (f i m + f m i + f j m + f m j) +
      ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, f k l := by
  let U : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj_ei : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hi_ej : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have h1a := (Finset.add_sum_erase Finset.univ (fun k ↦ ∑ l ∈ Finset.univ.erase k, f k l)
    (Finset.mem_univ i)).symm
  have h1b := (Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ ∑ l ∈ Finset.univ.erase k, f k l)
    hj_ei).symm
  have h2 := (Finset.add_sum_erase (Finset.univ.erase i) (f i) hj_ei).symm
  have h3 : ∑ l ∈ Finset.univ.erase j, f j l = f j i + ∑ m ∈ U, f j m := by
    rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hi_ej, Finset.erase_right_comm]
  have h4 : ∑ k ∈ U, ∑ l ∈ Finset.univ.erase k, f k l =
      ∑ k ∈ U, (f k i + f k j + ∑ l ∈ U.erase k, f k l) := Finset.sum_congr rfl fun k hk ↦ by
    have hi_ek : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm, Finset.mem_univ i⟩
    have hj_eki : j ∈ (Finset.univ.erase k).erase i := Finset.mem_erase.mpr
      ⟨hij.symm, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, Finset.mem_univ j⟩⟩
    have hset : ((Finset.univ.erase k).erase i).erase j = U.erase k := by
      ext l; simp only [U, Finset.mem_erase]; tauto
    rw [← Finset.add_sum_erase (Finset.univ.erase k) _ hi_ek,
      ← Finset.add_sum_erase ((Finset.univ.erase k).erase i) _ hj_eki, hset, add_assoc]
  rw [h1a, h1b, h2, h3]
  change (f i j + ∑ m ∈ U, f i m) + ((f j i + ∑ m ∈ U, f j m) +
    ∑ k ∈ U, ∑ l ∈ Finset.univ.erase k, f k l) = _
  rw [h4]; simp only [Finset.sum_add_distrib]; ring
/-- Mean zero of a doubly centered linear permutation statistic. -/
theorem integral_permLinearStat {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a) :
    ∫ π, permLinearStat a π ∂Equiv.Perm.uniformMeasure (Fin n) = 0 := by
  simp_rw [permLinearStat_apply]; rw [int_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_perm_apply i (a i), ha.1 i, mul_zero]
private lemma integral_rowCentered_sq_le (hn : 2 ≤ n) {g : Fin n → Fin n → ℝ}
    (hg : ∀ i : Fin n, ∑ p : Fin n, g i p = 0) :
    ∫ π, (∑ i : Fin n, g i (π i)) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / ((n : ℝ) - 1)) * (∑ i : Fin n, ∑ p : Fin n, g i p ^ 2) -
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p : Fin n, (∑ i : Fin n, g i p) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  simp_rw [show ∀ π : Equiv.Perm (Fin n), (∑ i : Fin n, g i (π i)) ^ 2 =
      (∑ i : Fin n, g i (π i) ^ 2) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i (π i) * g j (π j) from fun π ↦ by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]]
  rw [int_add, int_sum, int_sum]
  have hdiag : ∑ i : Fin n, ∫ π, g i (π i) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ p : Fin n, g i p ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ integral_perm_apply i (fun p ↦ g i p ^ 2)
  have hoff : ∑ i : Fin n, ∫ π, (∑ j ∈ Finset.univ.erase i, g i (π i) * g j (π j))
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ((∑ i : Fin n, ∑ p : Fin n, g i p ^ 2) -
        ∑ p : Fin n, (∑ i : Fin n, g i p) ^ 2) := by
    have hstep (i : Fin n) : ∫ π, (∑ j ∈ Finset.univ.erase i, g i (π i) * g j (π j))
          ∂Equiv.Perm.uniformMeasure (Fin n) =
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ∑ j ∈ Finset.univ.erase i, ∑ p : Fin n, -(g i p * g j p) := by
      rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_perm_apply_pair (Finset.mem_erase.mp hj).1.symm fun p q ↦ g i p * g j q]
      congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ p), hg j]; ring
    simp_rw [hstep, ← Finset.mul_sum]; congr 1
    have hc : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ p : Fin n, -(g i p * g j p) =
        ∑ p : Fin n, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(g i p * g j p) := by
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hc, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i p ↦ g i p ^ 2),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsqp : (∑ i : Fin n, g i p) ^ 2 =
        (∑ i : Fin n, g i p ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i p * g j p := by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
    have hneg : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(g i p * g j p) =
        -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i p * g j p) := by
      simp_rw [Finset.sum_neg_distrib]
    linarith
  rw [hdiag, hoff]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
/-- Exact second moment of a doubly centered linear permutation statistic ($n \ge 2$). -/
theorem integral_permLinearStat_sq (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) :
    ∫ π, permLinearStat a π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) =
      (∑ i : Fin n, ∑ j : Fin n, a i j ^ 2) / ((n : ℝ) - 1) := by
  simp_rw [permLinearStat_apply]
  rw [integral_rowCentered_sq_le hn ha.1,
    show ∑ p : Fin n, (∑ i : Fin n, a i p) ^ 2 = 0 from
      Finset.sum_eq_zero fun p _ ↦ by rw [ha.2 p]; norm_num]; ring
omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
/-- Exact transposition linear regression for a doubly centered matrix at rate `2 / n`. -/
theorem avg_transposition_diff_permLinearStat {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (π : Equiv.Perm (Fin n)) :
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
        (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) =
      (2 / (n : ℝ)) * permLinearStat a π := by
  by_cases hn : n = 0
  · subst hn; simp [permLinearStat_apply]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp_rw [permLinearStat_sub_swap, permTransDiff_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ _j : Fin n, a i (π i) = (n : ℝ) * permLinearStat a π := by
      simp [permLinearStat_apply, Finset.mul_sum]
    have h2 : ∑ _i : Fin n, ∑ j : Fin n, a j (π j) = (n : ℝ) * permLinearStat a π := by
      simp [permLinearStat_apply]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, a i (π j) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [Fintype.sum_equiv π (fun j ↦ a i (π j)) (fun p ↦ a i p) (fun _ ↦ rfl), ha.1 i]
    have h4 : ∑ i : Fin n, ∑ j : Fin n, a j (π i) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Fintype.sum_equiv π (fun i ↦ a j (π i)) (fun p ↦ a j p) (fun _ ↦ rfl), ha.1 j]
    rw [h1, h2, h3, h4]; field_simp [hn_ne]; ring
/-- Exact second moment of the uniform transposition increment ($n \ge 2$). -/
theorem integral_transposition_diff_sq (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) :
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
        ∫ π, (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) ^ 2
          ∂Equiv.Perm.uniformMeasure (Fin n) =
      (4 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hpair (i j : Fin n) :
      ∫ π, (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin n) = 2 * ∫ π, permLinearStat a π *
        (permLinearStat a π - permLinearStat a (π * Equiv.swap i j))
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have hsw := integral_perm_mulRight (fun π ↦ permLinearStat a π ^ 2) (Equiv.swap i j)
    rw [show (fun π : Equiv.Perm (Fin n) ↦
          (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) ^ 2) =
        fun π ↦ (permLinearStat a π ^ 2 + permLinearStat a (π * Equiv.swap i j) ^ 2) -
          2 * (permLinearStat a π * permLinearStat a (π * Equiv.swap i j)) from
        funext fun _ ↦ by ring,
      show (fun π : Equiv.Perm (Fin n) ↦
          permLinearStat a π * (permLinearStat a π - permLinearStat a (π * Equiv.swap i j))) =
        fun π ↦ permLinearStat a π ^ 2 -
          permLinearStat a π * permLinearStat a (π * Equiv.swap i j) from
        funext fun _ ↦ by ring, int_sub, int_add, integral_const_mul, hsw, int_sub]; ring
  simp_rw [hpair, ← Finset.mul_sum]
  have hinner (i : Fin n) : ∑ j : Fin n, ∫ π, permLinearStat a π *
      (permLinearStat a π - permLinearStat a (π * Equiv.swap i j))
      ∂Equiv.Perm.uniformMeasure (Fin n) =
    ∫ π, ∑ j : Fin n, permLinearStat a π *
      (permLinearStat a π - permLinearStat a (π * Equiv.swap i j))
      ∂Equiv.Perm.uniformMeasure (Fin n) := (int_sum _ _).symm
  simp_rw [hinner]; rw [← int_sum, mul_left_comm, ← integral_const_mul]
  have hcongr : ∫ π, (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, permLinearStat a π *
      (permLinearStat a π - permLinearStat a (π * Equiv.swap i j))
      ∂Equiv.Perm.uniformMeasure (Fin n) =
    ∫ π, (2 / (n : ℝ)) * permLinearStat a π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun π ↦ ?_)
    have havg := avg_transposition_diff_permLinearStat ha π
    simp_rw [← Finset.mul_sum]; linarith [show permLinearStat a π *
      ((1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
        (permLinearStat a π - permLinearStat a (π * Equiv.swap i j))) =
      permLinearStat a π * ((2 / (n : ℝ)) * permLinearStat a π) from congrArg _ havg]
  rw [hcongr, integral_const_mul, integral_permLinearStat_sq hn ha]
  field_simp [hn_pos.ne', hn1_pos.ne']; ring
/-- Cubic absolute-moment bound for the uniform transposition increment:
$\frac{1}{n^2} \sum_{i, j} \mathbb{E}[|W(\pi) - W(\pi \circ (i\ j))|^3] \le
\frac{64}{n^2} \sum_{i, j} |a_{i, j}|^3$. -/
theorem integral_transposition_diff_abs_cube_le (hn : 1 ≤ n) (a : Fin n → Fin n → ℝ) :
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
        ∫ π, |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3
          ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      64 * (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htwo (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
  have hterm (i j : Fin n) :
      ∫ π, |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (32 / (n : ℝ)) * (∑ p : Fin n, |a i p| ^ 3 + ∑ p : Fin n, |a j p| ^ 3) := by
    have hm := int_mono
      (f := fun π ↦ |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3)
      (g := fun π ↦ 16 * (|a i (π i)| ^ 3 + |a j (π j)| ^ 3 + |a i (π j)| ^ 3 + |a j (π i)| ^ 3))
      fun π ↦ by
      rw [permLinearStat_sub_swap, permTransDiff_apply]
      have habs : |a i (π i) + a j (π j) - a i (π j) - a j (π i)| ≤
          |a i (π i)| + |a j (π j)| + |a i (π j)| + |a j (π i)| := by
        linarith [abs_sub (a i (π i) + a j (π j) - a i (π j)) (a j (π i)),
          abs_sub (a i (π i) + a j (π j)) (a i (π j)), abs_add_le (a i (π i)) (a j (π j))]
      have h4 : (|a i (π i)| + |a j (π j)| + |a i (π j)| + |a j (π i)|) ^ 3 ≤
          16 * (|a i (π i)| ^ 3 + |a j (π j)| ^ 3 + |a i (π j)| ^ 3 + |a j (π i)| ^ 3) := by
        nlinarith [htwo |a i (π i)| |a j (π j)| (abs_nonneg _) (abs_nonneg _),
          htwo |a i (π j)| |a j (π i)| (abs_nonneg _) (abs_nonneg _),
          htwo (|a i (π i)| + |a j (π j)|) (|a i (π j)| + |a j (π i)|)
            (by positivity) (by positivity)]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 3).trans h4
    rw [integral_const_mul, int_add, int_add, int_add,
      integral_perm_apply i (fun p ↦ |a i p| ^ 3), integral_perm_apply j (fun p ↦ |a j p| ^ 3),
      integral_perm_apply j (fun p ↦ |a i p| ^ 3),
      integral_perm_apply i (fun p ↦ |a j p| ^ 3)] at hm
    linarith [show 16 * ((1 / (n : ℝ)) * ∑ p : Fin n, |a i p| ^ 3 +
        (1 / (n : ℝ)) * ∑ p : Fin n, |a j p| ^ 3 + (1 / (n : ℝ)) * ∑ p : Fin n, |a i p| ^ 3 +
        (1 / (n : ℝ)) * ∑ p : Fin n, |a j p| ^ 3) =
        (32 / (n : ℝ)) * (∑ p : Fin n, |a i p| ^ 3 + ∑ p : Fin n, |a j p| ^ 3) by ring]
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      ∫ π, |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 64 * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := by
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            (32 / (n : ℝ)) * (∑ p : Fin n, |a i p| ^ 3 + ∑ p : Fin n, |a j p| ^ 3) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (32 / (n : ℝ)) * ((n : ℝ) * (∑ i : Fin n, ∑ p : Fin n, |a i p| ^ 3) +
            (n : ℝ) * (∑ j : Fin n, ∑ p : Fin n, |a j p| ^ 3)) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 64 * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := by field_simp [hn_pos.ne']; ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
end MarginalExpectationsAndMoments
/-! ### 3. Truncated Conditional Variance and Sharp Second-Order Variance Bound -/
section TruncatedCondVar

/-- The truncated conditional variance $\eta_\delta(\pi) =
\frac{1}{4n} \sum_{i \neq j} |\Delta_a(i, j, \pi(i), \pi(j))| \min(|\Delta_a|, \delta)$. -/
def permTruncatedCondVar {n : ℕ} (a : Fin n → Fin n → ℝ) (δ : ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    |permTransDiff a i j (π i) (π j)| * min |permTransDiff a i j (π i) (π j)| δ

/-- Definitional equation for `permTruncatedCondVar`. -/
theorem permTruncatedCondVar_def {n : ℕ} (a : Fin n → Fin n → ℝ) (δ : ℝ) :
    permTruncatedCondVar a δ = fun π ↦
      (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        |permTransDiff a i j (π i) (π j)| * min |permTransDiff a i j (π i) (π j)| δ := rfl

/-- Pointwise evaluation of `permTruncatedCondVar`. -/
@[simp, grind =] theorem permTruncatedCondVar_apply {n : ℕ} (a : Fin n → Fin n → ℝ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) :
    permTruncatedCondVar a δ π =
      (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        |permTransDiff a i j (π i) (π j)| * min |permTransDiff a i j (π i) (π j)| δ := rfl

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- `permTruncatedCondVar a δ` is measurable on `Equiv.Perm (Fin n)`. -/
theorem measurable_permTruncatedCondVar (a : Fin n → Fin n → ℝ) (δ : ℝ) :
    Measurable (permTruncatedCondVar a δ) := measurable_of_perm_fin _

/-- `permTruncatedCondVar a δ` is integrable under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem integrable_permTruncatedCondVar (a : Fin n → Fin n → ℝ) (δ : ℝ) :
    Integrable (permTruncatedCondVar a δ) (Equiv.Perm.uniformMeasure (Fin n)) :=
  Equiv.Perm.integrable_uniformMeasure _

/-- Lower bound on the expectation of `permTruncatedCondVar a δ` ($n \ge 2$, $\delta > 0$). -/
theorem le_integral_permTruncatedCondVar (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - 4 * (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / ((n : ℝ) * δ) ≤
      ∫ π, permTruncatedCondVar a δ π ∂Equiv.Perm.uniformMeasure (Fin n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hmin (x : ℝ) (hx : 0 ≤ x) : x ^ 2 - x ^ 3 / (4 * δ) ≤ x * min x δ := by
    have h1 : x - x ^ 2 / (4 * δ) ≤ min x δ := le_min
      (by linarith [div_nonneg (sq_nonneg x) (by positivity : (0 : ℝ) ≤ 4 * δ)])
      (by rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (x - 2 * δ)])
    linarith [mul_le_mul_of_nonneg_left h1 hx,
      show x * (x - x ^ 2 / (4 * δ)) = x ^ 2 - x ^ 3 / (4 * δ) by ring]
  have hint := int_mono
    (f := fun π ↦ (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n,
      ((permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) ^ 2 -
        |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3 / (4 * δ)))
    (g := permTruncatedCondVar a δ) fun π ↦ by
    rw [permTruncatedCondVar_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      show (permLinearStat a π - permLinearStat a (π * Equiv.swap i i)) ^ 2 -
        |permLinearStat a π - permLinearStat a (π * Equiv.swap i i)| ^ 3 / (4 * δ) = 0 by simp,
      zero_add]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [permLinearStat_sub_swap]
      simpa only [sq_abs] using hmin |permTransDiff a i j (π i) (π j)| (abs_nonneg _)
  rw [integral_const_mul, int_sum] at hint
  simp_rw [int_sum, int_sub, integral_div, Finset.sum_sub_distrib, ← Finset.sum_div] at hint
  have h2 := integral_transposition_diff_sq hn ha; rw [hsq] at h2
  have h2' : ∑ i : Fin n, ∑ j : Fin n,
      ∫ π, (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin n) = 4 * (n : ℝ) := by
    have hmul := congrArg ((n : ℝ) ^ 2 * ·) h2; field_simp [hn_pos.ne', hn1_pos.ne'] at hmul ⊢
    linarith
  have h3' : ∑ i : Fin n, ∑ j : Fin n,
      ∫ π, |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 64 * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left
      (integral_transposition_diff_abs_cube_le (by omega) a) (sq_nonneg (n : ℝ))
    field_simp [hn_pos.ne'] at hmul; linarith
  rw [h2'] at hint
  have hbound : (1 / (4 * (n : ℝ))) * ((∑ i : Fin n, ∑ j : Fin n,
      ∫ π, |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3
        ∂Equiv.Perm.uniformMeasure (Fin n)) / (4 * δ)) ≤
      4 * (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / ((n : ℝ) * δ) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3' (by positivity))
      (by positivity)).trans_eq (by field_simp [hn_pos.ne', hδ.ne']; ring)
  have hone : (1 / (4 * (n : ℝ))) * (4 * (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
  linarith [mul_sub (1 / (4 * (n : ℝ))) (4 * (n : ℝ))
    ((∑ i : Fin n, ∑ j : Fin n,
      ∫ π, |permLinearStat a π - permLinearStat a (π * Equiv.swap i j)| ^ 3
        ∂Equiv.Perm.uniformMeasure (Fin n)) / (4 * δ))]

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
private lemma sum_permTransDiff_sq {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        permTransDiff a i j p q ^ 2 =
      4 * (n : ℝ) ^ 2 * ∑ i : Fin n, ∑ p : Fin n, a i p ^ 2 := by
  have hfull : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        permTransDiff a i j p q ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, permTransDiff a i j p q ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      show ∑ p : Fin n, ∑ q : Fin n, permTransDiff a i i p q ^ 2 = 0 by simp, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]; simp
  rw [hfull]
  have hinner (i j p : Fin n) : ∑ q : Fin n, permTransDiff a i j p q ^ 2 =
      (n : ℝ) * (a i p - a j p) ^ 2 + ∑ q : Fin n, (a j q - a i q) ^ 2 := by
    simp_rw [show ∀ q : Fin n, permTransDiff a i j p q ^ 2 = (a i p - a j p) ^ 2 +
        (a j q - a i q) ^ 2 + 2 * (a i p - a j p) * (a j q - a i q) from
      fun _ ↦ by simp only [permTransDiff_apply]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha.1 j, ha.1 i,
      sub_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hdiff : ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, (a i p - a j p) ^ 2 =
      2 * (n : ℝ) * ∑ i : Fin n, ∑ p : Fin n, a i p ^ 2 := by
    simp_rw [show ∀ i j p : Fin n, (a i p - a j p) ^ 2 = a i p ^ 2 + a j p ^ 2 - 2 * a i p * a j p
      from fun _ _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ i : Fin n, ∑ _j : Fin n, ∑ p : Fin n, a i p ^ 2 =
        (n : ℝ) * ∑ i : Fin n, ∑ p : Fin n, a i p ^ 2 := by simp [Finset.mul_sum]
    have hB : ∑ _i : Fin n, ∑ j : Fin n, ∑ p : Fin n, a j p ^ 2 =
        (n : ℝ) * ∑ i : Fin n, ∑ p : Fin n, a i p ^ 2 := by simp
    have hC : ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, 2 * a i p * a j p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun p _ ↦ by
          rw [← Finset.mul_sum, ha.2 p, mul_zero]
    rw [hA, hB, hC]; ring
  rw [hdiff, show ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n, (a j q - a i q) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n, (a i q - a j q) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring, hdiff]; ring

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
private lemma symmetric_centering_sq_identity (hn : 2 ≤ n) (z : Fin n → Fin n → ℝ)
    (hsym : ∀ p q, z p q = z q p) :
    let r : Fin n → ℝ := fun p ↦ (1 / ((n : ℝ) - 1)) * ∑ q ∈ Finset.univ.erase p, z p q
    let m : ℝ := (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, z p q
    ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, (z p q - r p - r q + m) ^ 2 =
      (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, z p q ^ 2) -
        (n : ℝ) * ((n : ℝ) - 1) * m ^ 2 - 2 * (n : ℝ) * ∑ p : Fin n, (r p - m) ^ 2 := by
  intro r m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let u : Fin n → ℝ := fun p ↦ r p - m
  have hsum_r : ∑ p : Fin n, r p = (n : ℝ) * m := by
    simp only [r, m, ← Finset.mul_sum]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hsum_u : ∑ p : Fin n, u p = 0 := by
    simp only [u, Finset.sum_sub_distrib, hsum_r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_self]
  have hce := card_erase_fin (m := n) (by omega)
  have hsum_zq (p : Fin n) : ∑ q ∈ Finset.univ.erase p, (z p q - m) = ((n : ℝ) - 1) * u p := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hce,
      show ∑ q ∈ Finset.univ.erase p, z p q = ((n : ℝ) - 1) * r p by
        simp only [r]; field_simp [hn1_pos.ne']]; simp only [u]; ring
  simp_rw [show ∀ p q : Fin n, (z p q - r p - r q + m) ^ 2 = (z p q - m) ^ 2 +
      (u p ^ 2 + 2 * u p * u q + u q ^ 2) - 2 * (z p q - m) * u p - 2 * (z p q - m) * u q from
    fun _ _ ↦ by simp only [u]; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hP1 : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, (z p q - m) ^ 2 =
      (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, z p q ^ 2) - (n : ℝ) * ((n : ℝ) - 1) * m ^ 2 := by
    simp_rw [show ∀ p q : Fin n, (z p q - m) ^ 2 = z p q ^ 2 - 2 * m * z p q + m ^ 2 from
      fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, z p q = (n : ℝ) * ((n : ℝ) - 1) * m by
          simp only [m]; field_simp [hn_pos.ne', hn1_pos.ne'],
      show ∑ p : Fin n, ∑ _q ∈ Finset.univ.erase p, m ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * m ^ 2 by
        simp only [Finset.sum_const, nsmul_eq_mul, hce, Finset.card_univ, Fintype.card_fin]; ring]
    ring
  have hP2a : ∑ p : Fin n, ∑ _q ∈ Finset.univ.erase p, u p ^ 2 =
      ((n : ℝ) - 1) * ∑ p : Fin n, u p ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hce, ← Finset.mul_sum]
  have hP2c : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, u q ^ 2 =
      ((n : ℝ) - 1) * ∑ p : Fin n, u p ^ 2 := by
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hP2b : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, 2 * u p * u q =
      -2 * ∑ p : Fin n, u p ^ 2 := by
    simp_rw [show ∀ p : Fin n, ∑ q ∈ Finset.univ.erase p, 2 * u p * u q = -(2 * u p ^ 2) from
      fun p ↦ by rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ p), hsum_u]; ring,
      Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  have hP3 : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, 2 * (z p q - m) * u p =
      2 * ((n : ℝ) - 1) * ∑ p : Fin n, u p ^ 2 := by
    simp_rw [show ∀ p : Fin n, ∑ q ∈ Finset.univ.erase p, 2 * (z p q - m) * u p =
        2 * ((n : ℝ) - 1) * u p ^ 2 from fun p ↦ by
      rw [show ∑ q ∈ Finset.univ.erase p, 2 * (z p q - m) * u p =
          (2 * u p) * ∑ q ∈ Finset.univ.erase p, (z p q - m) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_zq p]; ring,
      ← Finset.mul_sum]
  have hP4 : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, 2 * (z p q - m) * u q =
      2 * ((n : ℝ) - 1) * ∑ p : Fin n, u p ^ 2 := by
    rw [sum_erase_comm Finset.univ (fun p q ↦ 2 * (z p q - m) * u q)]; simpa only [hsym] using hP3
  rw [hP1, hP2a, hP2b, hP2c, hP3, hP4]; ring
omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
private lemma sum_distinct_quad_left (hn : 4 ≤ n) (F : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ _k ∈ (Finset.univ.erase i).erase j,
        ∑ _l ∈ ((Finset.univ.erase i).erase j).erase _k, F i j =
      ((n : ℝ) - 2) * ((n : ℝ) - 3) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hinner : ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ _l ∈ ((Finset.univ.erase i).erase j).erase k, F i j =
      ∑ _k ∈ (Finset.univ.erase i).erase j, ((n : ℝ) - 3) * F i j :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, card_erase3_fin (by omega) (Finset.mem_erase.mp hj).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm (Finset.mem_erase.mp hk).1.symm]
  rw [hinner, Finset.sum_const, nsmul_eq_mul,
    card_erase2_fin (by omega) (Finset.mem_erase.mp hj).1.symm]; ring
omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] in
private lemma sum_distinct_quad_right (hn : 4 ≤ n) (F : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, F k l =
      ((n : ℝ) - 2) * ((n : ℝ) - 3) * ∑ k : Fin n, ∑ l ∈ Finset.univ.erase k, F k l := by
  have hconv (G : Fin n → Fin n → Fin n → Fin n → ℝ) :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, G i j k l =
      ∑ x : (Fin n × Fin n) × (Fin n × Fin n),
        if x.1.2 ≠ x.1.1 ∧ x.2.1 ≠ x.1.2 ∧ x.2.1 ≠ x.1.1 ∧
            x.2.2 ≠ x.2.1 ∧ x.2.2 ≠ x.1.2 ∧ x.2.2 ≠ x.1.1 then
          G x.1.1 x.1.2 x.2.1 x.2.2 else 0 := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_erase_eq_ite]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j ≠ i
    · rw [ite_eq_left hji, sum_erase_eq_ite, sum_erase_eq_ite]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k ≠ j
      · by_cases hki : k ≠ i
        · rw [ite_eq_left hki, ite_eq_left hkj, sum_erase_eq_ite, sum_erase_eq_ite,
            sum_erase_eq_ite]
          exact Finset.sum_congr rfl fun l _ ↦ by
            by_cases h1 : l ≠ k <;> by_cases h2 : l ≠ j <;> by_cases h3 : l ≠ i <;>
              simp [hji, hkj, hki, h1, h2, h3]
        · rw [ite_eq_right hki]
          exact (Finset.sum_eq_zero fun _ _ ↦ by rw [ite_eq_right fun h ↦ hki h.2.2.1]).symm
      · rw [ite_eq_right hkj]; simp only [ite_self]
        exact (Finset.sum_eq_zero fun _ _ ↦ by rw [ite_eq_right fun h ↦ hkj h.2.1]).symm
    · rw [ite_eq_right hji]
      exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right fun h ↦ hji h.1]).symm
  rw [← sum_distinct_quad_left hn F, hconv (fun _ _ k l ↦ F k l), hconv (fun i j _ _ ↦ F i j)]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin n × Fin n) (Fin n × Fin n)) _ _
    fun ⟨⟨i, j⟩, ⟨k, l⟩⟩ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases hp : j ≠ i ∧ k ≠ j ∧ k ≠ i ∧ l ≠ k ∧ l ≠ j ∧ l ≠ i
  · rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩
    simp [h1, h2, h3, h4, h5, h6, h2.symm, h3.symm, h5.symm, h6.symm]
  · have hp' : ¬(l ≠ k ∧ i ≠ l ∧ i ≠ k ∧ j ≠ i ∧ j ≠ l ∧ j ≠ k) :=
      fun ⟨h4, h6, h3, h1, h5, h2⟩ ↦ hp ⟨h1, h2.symm, h3.symm, h4, h5.symm, h6.symm⟩
    simp [hp, hp']

private lemma sum_distinct_pair_bound (hn : 2 ≤ n) (ψ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hsym_both : ∀ i j p q, ψ j i q p = ψ i j p q) (hsym_cols : ∀ i j p q, ψ i j q p = ψ i j p q)
    (hmean : ∀ i j, i ≠ j → ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ i j p q = 0) :
    ∫ π, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ i j (π i) (π j)) ^ 2
        ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (8 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ i j p q ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  set Z : ℝ := ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ i j p q ^ 2
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [show ∀ π : Equiv.Perm (Fin n),
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ i j (π i) (π j)) ^ 2 =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ψ i j (π i) (π j) * (ψ i j (π i) (π j) + ψ j i (π j) (π i))) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          ψ i j (π i) (π j) * (ψ i m (π i) (π m) + ψ m i (π m) (π i) +
            ψ j m (π j) (π m) + ψ m j (π m) (π j))) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ l ∈ ((Finset.univ.erase i).erase j).erase k,
            ψ i j (π i) (π j) * ψ k l (π k) (π l)) from fun π ↦ by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [sum_distinct_pairs_split (Finset.mem_erase.mp hj).1.symm (fun k l ↦ ψ k l (π k) (π l)),
        mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]]
  rw [int_add, int_add]
  have hT2 : ∫ π, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ψ i j (π i) (π j) * (ψ i j (π i) (π j) + ψ j i (π j) (π i)))
      ∂Equiv.Perm.uniformMeasure (Fin n) = (2 / ((n : ℝ) * ((n : ℝ) - 1))) * Z := by
    rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [int_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_perm_apply_pair (Finset.mem_erase.mp hj).1.symm
      (fun p q ↦ ψ i j p q * (ψ i j p q + ψ j i q p)),
      show ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ i j p q * (ψ i j p q + ψ j i q p) =
          2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ i j p q ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hsym_both]; ring]; ring
  have htri1 (k l : Fin n) : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
      ∑ r ∈ (Finset.univ.erase p).erase q, ψ k l p r ^ 2 =
      ((n : ℝ) - 2) * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ k l p q ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_erase_comm (Finset.univ.erase p), Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, card_erase2_fin hn (Finset.mem_erase.mp hr).1.symm]
  have htri2 (k l : Fin n) : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
      ∑ r ∈ (Finset.univ.erase p).erase q, ψ k l q r ^ 2 =
      ((n : ℝ) - 2) * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ k l p q ^ 2 := by
    rw [sum_erase_comm Finset.univ, show ∑ q : Fin n, ∑ p ∈ Finset.univ.erase q,
        ∑ r ∈ (Finset.univ.erase p).erase q, ψ k l q r ^ 2 = ∑ q : Fin n,
        ∑ p ∈ Finset.univ.erase q, ∑ r ∈ (Finset.univ.erase q).erase p, ψ k l q r ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.erase_right_comm]]
    exact htri1 k l
  have hT1 : ∫ π, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
      ψ i j (π i) (π j) * (ψ i m (π i) (π m) + ψ m i (π m) (π i) +
        ψ j m (π j) (π m) + ψ m j (π m) (π j)))
      ∂Equiv.Perm.uniformMeasure (Fin n) ≤ (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) * Z := by
    by_cases hn3 : 3 ≤ n
    · have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      rw [int_sum]; simp_rw [int_sum]
      have hpull : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          ∫ π, ψ i j (π i) (π j) * (ψ i m (π i) (π m) + ψ m i (π m) (π i) +
            ψ j m (π j) (π m) + ψ m j (π m) (π j)) ∂Equiv.Perm.uniformMeasure (Fin n) =
          (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
              ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
                (2 * (ψ i j p q * ψ i m p r) + 2 * (ψ i j p q * ψ j m q r)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [integral_perm_apply_triple hn3 (Finset.mem_erase.mp hj).1.symm
          (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm (Finset.mem_erase.mp hm).1.symm
          (fun p q r ↦ ψ i j p q * (ψ i m p r + ψ m i r p + ψ j m q r + ψ m j r q))]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          Finset.sum_congr rfl fun r _ ↦ by rw [hsym_both m i r p, hsym_both m j r q]; ring
      rw [hpull]
      have hA : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ _m ∈ (Finset.univ.erase i).erase j,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ _r ∈ (Finset.univ.erase p).erase q,
            ψ i j p q ^ 2 = ((n : ℝ) - 2) ^ 2 * Z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_erase2_fin hn (Finset.mem_erase.mp hj).1.symm,
          Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun q hq ↦ by
          rw [Finset.sum_const, nsmul_eq_mul, card_erase2_fin hn (Finset.mem_erase.mp hq).1.symm]
          ring
      have hB : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
            ψ i m p r ^ 2 = ((n : ℝ) - 2) ^ 2 * Z := by
        simp_rw [htri1, ← Finset.mul_sum]; rw [show ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ m ∈ (Finset.univ.erase i).erase j, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
            ψ i m p q ^ 2 = ((n : ℝ) - 2) * Z by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_erase_comm (Finset.univ.erase i), Finset.mul_sum]
          exact Finset.sum_congr rfl fun m hm ↦ by
            rw [Finset.sum_const, nsmul_eq_mul, card_erase2_fin hn (Finset.mem_erase.mp hm).1.symm]]
        ring
      have hC : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
            ψ j m q r ^ 2 = ((n : ℝ) - 2) ^ 2 * Z := by
        simp_rw [htri2, ← Finset.mul_sum]; rw [sum_erase_comm Finset.univ, show
          ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase i).erase j,
            ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ j m p q ^ 2 = ((n : ℝ) - 2) * Z by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ∑ i ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase i).erase j,
              ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ j m p q ^ 2 =
            ∑ i ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase i,
              ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ j m p q ^ 2 from
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.erase_right_comm],
            sum_erase_comm (Finset.univ.erase j), Finset.mul_sum]
          exact Finset.sum_congr rfl fun m hm ↦ by
            rw [Finset.sum_const, nsmul_eq_mul, card_erase2_fin hn (Finset.mem_erase.mp hm).1.symm]]
        ring
      have hstep : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ m ∈ (Finset.univ.erase i).erase j,
          ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
            (2 * (ψ i j p q * ψ i m p r) + 2 * (ψ i j p q * ψ j m q r)) ≤
          4 * (((n : ℝ) - 2) ^ 2 * Z) := by
        refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun r _ ↦
            show 2 * (ψ i j p q * ψ i m p r) + 2 * (ψ i j p q * ψ j m q r) ≤
                ψ i j p q ^ 2 + ψ i m p r ^ 2 + ψ i j p q ^ 2 + ψ j m q r ^ 2 by
              nlinarith [sq_nonneg (ψ i j p q - ψ i m p r),
                sq_nonneg (ψ i j p q - ψ j m q r)]).trans_eq ?_
        simp_rw [Finset.sum_add_distrib]; rw [hA, hB, hC]; ring
      exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne'])
    · have hn_eq2 : n = 2 := by omega
      rw [show (fun π : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ m ∈ (Finset.univ.erase i).erase j, ψ i j (π i) (π j) *
              (ψ i m (π i) (π m) + ψ m i (π m) (π i) + ψ j m (π j) (π m) + ψ m j (π m) (π j))) =
          fun _ ↦ 0 from funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hj ↦
            Finset.sum_eq_zero fun _ hm ↦ by
              have := (Finset.mem_erase.mp hm).1; have := (Finset.mem_erase.mp hj).1
              have := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1; omega,
        integral_zero, hn_eq2]; norm_num
  have hT0 : ∫ π, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, ψ i j (π i) (π j) * ψ k l (π k) (π l))
      ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      ((2 + 4 * ((n : ℝ) - 2)) / ((n : ℝ) * ((n : ℝ) - 1))) * Z := by
    by_cases hn4 : 4 ≤ n
    · have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      rw [int_sum]; simp_rw [int_sum]
      have hpull : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ l ∈ ((Finset.univ.erase i).erase j).erase k,
            ∫ π, ψ i j (π i) (π j) * ψ k l (π k) (π l) ∂Equiv.Perm.uniformMeasure (Fin n) =
          (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
              ∑ l ∈ ((Finset.univ.erase i).erase j).erase k,
                ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ i j p q *
                  ∑ r ∈ (Finset.univ.erase p).erase q,
                    ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, ψ k l r s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [integral_perm_apply_quad hn4 (Finset.mem_erase.mp hj).1.symm
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1.symm
          (Finset.mem_erase.mp hk).1.symm
          (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm (Finset.mem_erase.mp hl).1.symm
          (fun p q r s ↦ ψ i j p q * ψ k l r s)]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          simp_rw [← Finset.mul_sum]
      rw [hpull]
      have hcompl (k l p q : Fin n) (hkl : k ≠ l) (hpq : p ≠ q) :
          ∑ r ∈ (Finset.univ.erase p).erase q,
            ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, ψ k l r s =
          -(2 * ψ k l p q + 2 * ∑ r ∈ (Finset.univ.erase p).erase q, (ψ k l p r + ψ k l q r)) := by
        have hs := sum_distinct_pairs_split hpq (fun r s ↦ ψ k l r s)
        rw [hmean k l hkl] at hs
        simp_rw [hsym_cols k l p q, show ∀ r : Fin n, ψ k l p r + ψ k l r p + ψ k l q r +
            ψ k l r q = 2 * (ψ k l p r + ψ k l q r) from fun r ↦ by
          rw [hsym_cols k l p r, hsym_cols k l q r]; ring, ← Finset.mul_sum] at hs; linarith
      have hsum_bd : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
            ψ i j p q * ∑ r ∈ (Finset.univ.erase p).erase q,
              ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, ψ k l r s ≤
          (2 * ((n : ℝ) - 2) * ((n : ℝ) - 3) + 4 * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 3)) * Z := by
        have hstep : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
            ∑ l ∈ ((Finset.univ.erase i).erase j).erase k, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
              ψ i j p q * ∑ r ∈ (Finset.univ.erase p).erase q,
                ∑ s ∈ ((Finset.univ.erase p).erase q).erase r, ψ k l r s ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
            ∑ l ∈ ((Finset.univ.erase i).erase j).erase k,
              ((∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, (ψ i j p q ^ 2 + ψ k l p q ^ 2)) +
                ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ∑ r ∈ (Finset.univ.erase p).erase q,
                  (2 * ψ i j p q ^ 2 + ψ k l p r ^ 2 + ψ k l q r ^ 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l hl ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [hcompl k l p q (Finset.mem_erase.mp hl).1.symm (Finset.mem_erase.mp hq).1.symm]
          have h1 : -(2 * ψ i j p q * ψ k l p q) ≤ ψ i j p q ^ 2 + ψ k l p q ^ 2 := by
            nlinarith [sq_nonneg (ψ i j p q + ψ k l p q)]
          have h2 : ∑ r ∈ (Finset.univ.erase p).erase q,
              (-(2 * ψ i j p q * (ψ k l p r + ψ k l q r))) ≤
              ∑ r ∈ (Finset.univ.erase p).erase q,
                (2 * ψ i j p q ^ 2 + ψ k l p r ^ 2 + ψ k l q r ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ by
              nlinarith [sq_nonneg (ψ i j p q + ψ k l p r), sq_nonneg (ψ i j p q + ψ k l q r)]
          have heq : ψ i j p q * -(2 * ψ k l p q +
              2 * ∑ r ∈ (Finset.univ.erase p).erase q, (ψ k l p r + ψ k l q r)) =
              -(2 * ψ i j p q * ψ k l p q) + ∑ r ∈ (Finset.univ.erase p).erase q,
                (-(2 * ψ i j p q * (ψ k l p r + ψ k l q r))) := by
            rw [show ∑ r ∈ (Finset.univ.erase p).erase q,
                (-(2 * ψ i j p q * (ψ k l p r + ψ k l q r))) =
              (-(2 * ψ i j p q)) * ∑ r ∈ (Finset.univ.erase p).erase q, (ψ k l p r + ψ k l q r) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
          linarith
        refine hstep.trans_eq ?_
        simp_rw [Finset.sum_add_distrib, htri1, htri2]
        have hB1 (i j : Fin n) : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
            ∑ _r ∈ (Finset.univ.erase p).erase q, 2 * ψ i j p q ^ 2 =
            2 * ((n : ℝ) - 2) * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ψ i j p q ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q hq ↦ by
            rw [Finset.sum_const, nsmul_eq_mul, card_erase2_fin hn (Finset.mem_erase.mp hq).1.symm]
            ring
        simp_rw [hB1, ← Finset.mul_sum, sum_distinct_quad_left hn4, sum_distinct_quad_right hn4]
        ring
      exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hn3_pos.ne'])
    · rw [show (fun π : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ k ∈ (Finset.univ.erase i).erase j, ∑ l ∈ ((Finset.univ.erase i).erase j).erase k,
              ψ i j (π i) (π j) * ψ k l (π k) (π l)) = fun _ ↦ 0 from funext fun _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hj ↦ Finset.sum_eq_zero fun _ hk ↦
            Finset.sum_eq_zero fun _ hl ↦ by
              have := (Finset.mem_erase.mp hl).1; have := (Finset.mem_erase.mp hk).1
              have := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              have := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
              have := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              have := (Finset.mem_erase.mp hj).1; omega, integral_zero]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ 2 + 4 * ((n : ℝ) - 2) := by linarith
      positivity
  have hcoeff : (2 / ((n : ℝ) * ((n : ℝ) - 1))) + (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) +
      ((2 + 4 * ((n : ℝ) - 2)) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 8 / ((n : ℝ) - 1) := by
    rw [show (2 / ((n : ℝ) * ((n : ℝ) - 1))) + (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) +
        ((2 + 4 * ((n : ℝ) - 2)) / ((n : ℝ) * ((n : ℝ) - 1))) =
        (8 * (n : ℝ) - 12) / ((n : ℝ) * ((n : ℝ) - 1)) by
      field_simp [hn_pos.ne', hn1_pos.ne']; ring, div_le_div_iff₀ (by positivity) hn1_pos]
    nlinarith
  nlinarith [hT2, hT1, hT0, hcoeff, hZ_nn]

/-- **Sharp Variance Bound for the Truncated Conditional Variance**: for $n \ge 2$, a doubly
centered matrix $a$ with $\sum_{i, j} a_{i, j}^2 = n - 1$, and any $\delta \ge 0$,
$\mathrm{Var}(\eta_\delta) \le \frac{9}{2} \delta^2$ under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem variance_permTruncatedCondVar_le (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    variance (permTruncatedCondVar a δ) (Equiv.Perm.uniformMeasure (Fin n)) ≤ (9 / 2) * δ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  let ζ (i j p q : Fin n) : ℝ := |permTransDiff a i j p q| * min |permTransDiff a i j p q| δ
  have hζc (i j p q : Fin n) : ζ i j q p = ζ i j p q := by
    dsimp only [ζ]; rw [permTransDiff_swap_cols, abs_neg]
  have hζr (i j p q : Fin n) : ζ j i p q = ζ i j p q := by
    dsimp only [ζ]; rw [permTransDiff_swap_rows, abs_neg]
  let r (i j p : Fin n) : ℝ := (1 / ((n : ℝ) - 1)) * ∑ q ∈ Finset.univ.erase p, ζ i j p q
  let m (i j : Fin n) : ℝ :=
    (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζ i j p q
  let ζH (i j p q : Fin n) : ℝ := ζ i j p q - r i j p - r i j q + m i j
  let g (i p : Fin n) : ℝ := (1 / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, (r i j p - m i j)
  have hr_sym (i j p : Fin n) : r j i p = r i j p := by
    simp only [r]; congr 1; exact Finset.sum_congr rfl fun q _ ↦ hζr i j p q
  have hm_sym (i j : Fin n) : m j i = m i j := by
    simp only [m]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hζr i j p q
  have hζHc (i j p q : Fin n) : ζH i j q p = ζH i j p q := by dsimp only [ζH]; rw [hζc]; ring
  have hζHb (i j p q : Fin n) : ζH j i q p = ζH i j p q := by
    dsimp only [ζH]; rw [hζr, hζc, hr_sym i j q, hr_sym i j p, hm_sym i j]; ring
  have hsum_r (i j : Fin n) : ∑ p : Fin n, r i j p = (n : ℝ) * m i j := by
    simp only [r, m, ← Finset.mul_sum]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hce := card_erase_fin (m := n) (by omega)
  have hζH_mean (i j : Fin n) (_ : i ≠ j) :
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζH i j p q = 0 := by
    simp only [ζH, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [show ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζ i j p q = (n : ℝ) * ((n : ℝ) - 1) * m i j by
          simp only [m]; field_simp [hn_pos.ne', hn1_pos.ne'],
      show ∑ p : Fin n, ∑ _q ∈ Finset.univ.erase p, r i j p = (n : ℝ) * ((n : ℝ) - 1) * m i j by
        simp only [Finset.sum_const, nsmul_eq_mul, hce, ← Finset.mul_sum, hsum_r]; ring,
      show ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, r i j q = (n : ℝ) * ((n : ℝ) - 1) * m i j by
        simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hsum_r, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_r]; ring,
      show ∑ p : Fin n, ∑ _q ∈ Finset.univ.erase p, m i j = (n : ℝ) * ((n : ℝ) - 1) * m i j by
        simp only [Finset.sum_const, nsmul_eq_mul, hce, Finset.card_univ, Fintype.card_fin]
        ring]; ring
  have hg_mean (i : Fin n) : ∑ p : Fin n, g i p = 0 := by
    simp only [g, ← Finset.mul_sum]; rw [Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [Finset.sum_sub_distrib, hsum_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  let A (π : Equiv.Perm (Fin n)) : ℝ :=
    (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ζH i j (π i) (π j)
  let B (π : Equiv.Perm (Fin n)) : ℝ := (((n : ℝ) - 1) / (2 * (n : ℝ))) * ∑ i : Fin n, g i (π i)
  let M : ℝ := (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, m i j
  have hdecomp (π : Equiv.Perm (Fin n)) : permTruncatedCondVar a δ π = A π + B π + M := by
    rw [permTruncatedCondVar_apply]
    change (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ζ i j (π i) (π j) = _
    simp_rw [show ∀ i j : Fin n, ζ i j (π i) (π j) =
        ζH i j (π i) (π j) + (r i j (π i) - m i j) + (r i j (π j) - m i j) + m i j from
      fun _ _ ↦ by simp only [ζH]; ring, Finset.sum_add_distrib]
    have hB1 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (r i j (π i) - m i j) =
        ((n : ℝ) - 1) * ∑ i : Fin n, g i (π i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [g]; field_simp [hn1_pos.ne']
    have hB2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (r i j (π j) - m i j) =
        ((n : ℝ) - 1) * ∑ i : Fin n, g i (π i) := by
      rw [sum_erase_comm Finset.univ (fun i j ↦ r i j (π j) - m i j)]
      simpa only [hr_sym, hm_sym] using hB1
    rw [hB1, hB2]; simp only [A, B, M]; ring
  have hmean_eta : ∫ π, permTruncatedCondVar a δ π ∂Equiv.Perm.uniformMeasure (Fin n) = M := by
    have hA0 : ∫ π, A π ∂Equiv.Perm.uniformMeasure (Fin n) = 0 := by
      simp only [A]; rw [integral_const_mul, int_sum]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [int_sum]; exact Finset.sum_eq_zero fun j hj ↦ by
        rw [integral_perm_apply_pair (Finset.mem_erase.mp hj).1.symm (ζH i j),
          hζH_mean i j (Finset.mem_erase.mp hj).1.symm, mul_zero]
    have hB0 : ∫ π, B π ∂Equiv.Perm.uniformMeasure (Fin n) = 0 := by
      simp only [B]; rw [integral_const_mul, int_sum]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_perm_apply i (g i), hg_mean i, mul_zero])
    simp_rw [hdecomp]; rw [int_add, int_add, hA0, hB0, integral_const, probReal_univ, one_smul]
    ring
  set Z2 : ℝ := ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζ i j p q ^ 2
  have hZ2_le : Z2 ≤ 4 * δ ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    calc Z2 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          δ ^ 2 * permTransDiff a i j p q ^ 2 := Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum
            fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
              (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) hδ))
                ((mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans_eq
                  (mul_comm _ _)) 2).trans_eq (by rw [mul_pow, sq_abs])
      _ = δ ^ 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          permTransDiff a i j p q ^ 2 := by simp_rw [← Finset.mul_sum]
      _ = 4 * δ ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by rw [sum_permTransDiff_sq ha, hsq]; ring
  have hZH_and_u (i j : Fin n) : (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζH i j p q ^ 2) +
        2 * (n : ℝ) * ∑ p : Fin n, (r i j p - m i j) ^ 2 ≤
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζ i j p q ^ 2 := by
    have hid : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζH i j p q ^ 2 =
        (∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζ i j p q ^ 2) -
          (n : ℝ) * ((n : ℝ) - 1) * m i j ^ 2 - 2 * (n : ℝ) * ∑ p : Fin n, (r i j p - m i j) ^ 2 :=
      symmetric_centering_sq_identity hn (ζ i j) (fun p q ↦ (hζc i j p q).symm)
    nlinarith [mul_nonneg (mul_nonneg hn_pos.le hn1_pos.le) (sq_nonneg (m i j))]
  have hZH_le : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζH i j p q ^ 2 ≤ Z2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      have : 0 ≤ 2 * (n : ℝ) * ∑ p : Fin n, (r i j p - m i j) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [hZH_and_u i j]
  have hu_le : 2 * (n : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ∑ p : Fin n, (r i j p - m i j) ^ 2 ≤ Z2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have : 0 ≤ ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, ζH i j p q ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hZH_and_u i j]
  have hEA2 : ∫ π, A π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 2 * δ ^ 2 := by
    rw [show (fun π : Equiv.Perm (Fin n) ↦ A π ^ 2) = fun π ↦ (1 / (16 * (n : ℝ) ^ 2)) *
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ζH i j (π i) (π j)) ^ 2 from
      funext fun _ ↦ by simp only [A]; ring, integral_const_mul]
    calc _ ≤ (1 / (16 * (n : ℝ) ^ 2)) * ((8 / ((n : ℝ) - 1)) * Z2) :=
          mul_le_mul_of_nonneg_left ((sum_distinct_pair_bound hn ζH hζHb hζHc hζH_mean).trans
            (mul_le_mul_of_nonneg_left hZH_le (by positivity))) (by positivity)
      _ ≤ (1 / (16 * (n : ℝ) ^ 2)) * ((8 / ((n : ℝ) - 1)) *
            (4 * δ ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ2_le (by positivity))
            (by positivity)
      _ = 2 * δ ^ 2 := by field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hEB2 : ∫ π, B π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) ≤ (1 / 2 : ℝ) * δ ^ 2 := by
    have hg_sq : ∑ i : Fin n, ∑ p : Fin n, g i p ^ 2 ≤ 2 * (n : ℝ) * δ ^ 2 := by
      have hpt (i p : Fin n) :
          g i p ^ 2 ≤ (1 / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, (r i j p - m i j) ^ 2 := by
        have hcs' : (∑ j ∈ Finset.univ.erase i, (r i j p - m i j)) ^ 2 ≤
            ((n : ℝ) - 1) * ∑ j ∈ Finset.univ.erase i, (r i j p - m i j) ^ 2 := by
          simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hce i] using
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun _ ↦ (1 : ℝ))
              (fun j ↦ r i j p - m i j)
        have hdiv : ((∑ j ∈ Finset.univ.erase i, (r i j p - m i j)) / ((n : ℝ) - 1)) ^ 2 ≤
            (∑ j ∈ Finset.univ.erase i, (r i j p - m i j) ^ 2) / ((n : ℝ) - 1) := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn1_pos) hn1_pos]; nlinarith
        simpa only [g, one_div, inv_mul_eq_div] using hdiv
      have hu_bd : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ p : Fin n, (r i j p - m i j) ^ 2 ≤
          2 * δ ^ 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith [hu_le.trans hZ2_le]
      calc ∑ i : Fin n, ∑ p : Fin n, g i p ^ 2
          ≤ ∑ i : Fin n, ∑ p : Fin n,
            (1 / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, (r i j p - m i j) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ hpt i p
        _ = (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ p : Fin n, (r i j p - m i j) ^ 2 := by
            simp_rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ ≤ (1 / ((n : ℝ) - 1)) * (2 * δ ^ 2 * (n : ℝ) * ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hu_bd (by positivity)
        _ = 2 * (n : ℝ) * δ ^ 2 := by field_simp [hn1_pos.ne']
    have hsum_g_sq : ∫ π, (∑ i : Fin n, g i (π i)) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) ≤
        (1 / ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ p : Fin n, g i p ^ 2 := by
      rw [integral_rowCentered_sq_le hn hg_mean]
      have hnn : 0 ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ p : Fin n, (∑ i : Fin n, g i p) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    rw [show (fun π : Equiv.Perm (Fin n) ↦ B π ^ 2) = fun π ↦
          (((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2)) * (∑ i : Fin n, g i (π i)) ^ 2 from
        funext fun _ ↦ by simp only [B]; ring, integral_const_mul]
    calc _ ≤ (((n : ℝ) - 1) ^ 2 / (4 * (n : ℝ) ^ 2)) *
            ((1 / ((n : ℝ) - 1)) * (2 * (n : ℝ) * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hsum_g_sq.trans (mul_le_mul_of_nonneg_left hg_sq (by positivity))) (by positivity)
      _ = (((n : ℝ) - 1) / (2 * (n : ℝ))) * δ ^ 2 := by field_simp [hn_pos.ne', hn1_pos.ne']; ring
      _ ≤ (1 / 2 : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right
          (by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith) (sq_nonneg δ)
  rw [variance_eq_integral (measurable_permTruncatedCondVar a δ).aemeasurable, hmean_eta,
    show (fun π : Equiv.Perm (Fin n) ↦ (permTruncatedCondVar a δ π - M) ^ 2) =
        fun π ↦ (A π + B π) ^ 2 from funext fun π ↦ by rw [hdecomp π]; ring]
  have hle : ∫ π, (A π + B π) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (3 / 2 : ℝ) * (∫ π, A π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n)) +
        3 * (∫ π, B π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n)) :=
    (int_mono (g := fun π ↦ (3 / 2 : ℝ) * A π ^ 2 + 3 * B π ^ 2) fun π ↦ by
      nlinarith [sq_nonneg (A π - 2 * B π)]).trans_eq (by
        rw [int_add, integral_const_mul, integral_const_mul])
  linarith [hle, hEA2, hEB2]
end TruncatedCondVar

/-! ### 4. Concentration Inequality for Linear Permutation Statistics -/

section Concentration

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- **Stein-Method Concentration Inequality for Linear Permutation Statistics**: for $n \ge 2$, a
doubly centered matrix $a$ with $\sum_{i, j} a_{i, j}^2 = n - 1$, $z \in \mathbb{R}$, and
$t \ge 0$, $\mathbb{P}(z \le W(\pi) \le z + t) \le t + \frac{50}{n} \sum_{i, j} |a_{i, j}|^3$. -/
theorem permLinearStat_concentration_le (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {π | z ≤ permLinearStat a π ∧ permLinearStat a π ≤ z + t} ≤
      t + (50 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  set Λ : ℝ := ∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3
  have hΛ_pos : 0 < Λ := by
    by_contra hnot; push Not at hnot
    have hΛ0 : Λ = 0 := le_antisymm hnot
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hall0 (i j : Fin n) : a i j = 0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity).mp hΛ0 i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hi j
        (Finset.mem_univ j)
      exact abs_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [abs_nonneg (a i j)]))
    have hsq0 : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = 0 := by simp [hall0]
    linarith
  set δ : ℝ := 8 * Λ / (n : ℝ); have hδ_pos : 0 < δ := by positivity
  let f : ℝ → ℝ := fun x ↦
    if x ≤ z - δ then -(t / 2 + δ) else if x ≤ z + t + δ then (x - z) - t / 2 else t / 2 + δ
  have hf_abs (x : ℝ) : |f x| ≤ t / 2 + δ := by
    simp only [f]; split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg (by positivity)]
  have hf_mono : Monotone f := fun x y hxy ↦ by simp only [f]; split_ifs <;> linarith
  have hf_lower (x y : ℝ) :
      (if z ≤ x ∧ x ≤ z + t then (1 : ℝ) else 0) * (|y - x| * min |y - x| δ) ≤
        (y - x) * (f y - f x) := by
    split_ifs with hx
    · rw [one_mul]
      have hfx : f x = (x - z) - t / 2 := by
        dsimp only [f]; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      rcases le_or_gt x y with hxy | hyx
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxy)
        rw [hfx]; dsimp only [f]; split_ifs
        · linarith
        · exact (min_le_left _ _).trans_eq (by ring)
        · exact (min_le_right _ _).trans (by linarith)
      · rw [abs_of_neg (sub_neg.mpr hyx), neg_sub,
          show (y - x) * (f y - f x) = (x - y) * (f x - f y) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hyx.le)
        rw [hfx]; dsimp only [f]; split_ifs
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans_eq (by ring)
        · linarith
    · rw [zero_mul]; rcases le_or_gt x y with hxy | hyx
      · exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (hf_mono hxy))
      · rw [show (y - x) * (f y - f x) = (x - y) * (f x - f y) by ring]
        exact mul_nonneg (sub_nonneg.mpr hyx.le) (sub_nonneg.mpr (hf_mono hyx.le))
  have hstein : (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n,
        ∫ π, (permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
          (f (permLinearStat a (π * Equiv.swap i j)) - f (permLinearStat a π))
          ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∫ π, permLinearStat a π * f (permLinearStat a π) ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have hpair (i j : Fin n) : ∫ π, (permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
          (f (permLinearStat a (π * Equiv.swap i j)) - f (permLinearStat a π))
          ∂Equiv.Perm.uniformMeasure (Fin n) =
        2 * ∫ π, (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) *
          f (permLinearStat a π) ∂Equiv.Perm.uniformMeasure (Fin n) := by
      have hsw : ∫ π, (permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
            (f (permLinearStat a (π * Equiv.swap i j)) + f (permLinearStat a π))
            ∂Equiv.Perm.uniformMeasure (Fin n) = 0 := by
        have h1 := integral_perm_mulRight (n := n) (fun π ↦ (permLinearStat a (π * Equiv.swap i j)
          - permLinearStat a π) * (f (permLinearStat a (π * Equiv.swap i j)) +
          f (permLinearStat a π))) (Equiv.swap i j)
        rw [show (fun π : Equiv.Perm (Fin n) ↦
            (permLinearStat a (π * Equiv.swap i j * Equiv.swap i j) -
              permLinearStat a (π * Equiv.swap i j)) *
            (f (permLinearStat a (π * Equiv.swap i j * Equiv.swap i j)) +
              f (permLinearStat a (π * Equiv.swap i j)))) =
          fun π ↦ -((permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
            (f (permLinearStat a (π * Equiv.swap i j)) + f (permLinearStat a π))) from
          funext fun π ↦ by simp only [mul_assoc, Equiv.swap_mul_self, mul_one]; ring,
          integral_neg] at h1; linarith
      rw [show (fun π : Equiv.Perm (Fin n) ↦
          (permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
            (f (permLinearStat a (π * Equiv.swap i j)) + f (permLinearStat a π))) =
        fun π ↦ (permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
            (f (permLinearStat a (π * Equiv.swap i j)) - f (permLinearStat a π)) -
          2 * ((permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) *
            f (permLinearStat a π)) from funext fun _ ↦ by ring,
        int_sub, integral_const_mul] at hsw; linarith
    simp_rw [hpair, ← Finset.mul_sum]
    have hinner (i : Fin n) : ∑ j : Fin n,
        ∫ π, (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) *
          f (permLinearStat a π) ∂Equiv.Perm.uniformMeasure (Fin n) =
      ∫ π, ∑ j : Fin n, (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) *
          f (permLinearStat a π) ∂Equiv.Perm.uniformMeasure (Fin n) := (int_sum _ _).symm
    simp_rw [hinner]; rw [← int_sum, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun π ↦ ?_); dsimp only
    have hmul : ∑ i : Fin n, ∑ j : Fin n,
        (permLinearStat a π - permLinearStat a (π * Equiv.swap i j)) =
      2 * (n : ℝ) * permLinearStat a π := by
      have h1 := congrArg ((n : ℝ) ^ 2 * ·) (avg_transposition_diff_permLinearStat ha π)
      field_simp [hn_pos.ne'] at h1; linarith
    simp_rw [← Finset.sum_mul]; rw [hmul]; field_simp [hn_pos.ne']; ring
  have hupper : ∫ π, permLinearStat a π * f (permLinearStat a π)
      ∂Equiv.Perm.uniformMeasure (Fin n) ≤ t / 2 + δ := by
    have hWsq : ∫ π, permLinearStat a π ^ 2 ∂Equiv.Perm.uniformMeasure (Fin n) = 1 := by
      rw [integral_permLinearStat_sq hn ha, hsq, div_self hn1_pos.ne']
    have hWabs : ∫ π, |permLinearStat a π| ∂Equiv.Perm.uniformMeasure (Fin n) ≤ 1 :=
      (int_mono (g := fun π ↦ (1 + permLinearStat a π ^ 2) / 2) fun π ↦ by
        have := sq_abs (permLinearStat a π)
        nlinarith [sq_nonneg (|permLinearStat a π| - 1)]).trans_eq (by
          rw [integral_div, int_add, integral_const, probReal_univ, one_smul, hWsq]; norm_num)
    calc _ ≤ ∫ π, (t / 2 + δ) * |permLinearStat a π| ∂Equiv.Perm.uniformMeasure (Fin n) :=
          int_mono fun π ↦ ((le_abs_self _).trans_eq (abs_mul _ _)).trans
            ((mul_le_mul_of_nonneg_left (hf_abs _) (abs_nonneg _)).trans_eq (mul_comm _ _))
      _ = (t / 2 + δ) * ∫ π, |permLinearStat a π| ∂Equiv.Perm.uniformMeasure (Fin n) :=
          integral_const_mul _ _
      _ ≤ t / 2 + δ := (mul_le_mul_of_nonneg_left hWabs (by positivity)).trans_eq (mul_one _)
  let I : Equiv.Perm (Fin n) → ℝ := fun π ↦
    if z ≤ permLinearStat a π ∧ permLinearStat a π ≤ z + t then 1 else 0
  have hlower1 : ∫ π, I π * permTruncatedCondVar a δ π ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      t / 2 + δ := by
    calc _ ≤ ∫ π, ((1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n,
            (permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
              (f (permLinearStat a (π * Equiv.swap i j)) - f (permLinearStat a π)))
            ∂Equiv.Perm.uniformMeasure (Fin n) := int_mono fun π ↦ by
          rw [permTruncatedCondVar_apply, ← mul_assoc, mul_comm (I π), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            show (permLinearStat a (π * Equiv.swap i i) - permLinearStat a π) *
              (f (permLinearStat a (π * Equiv.swap i i)) - f (permLinearStat a π)) = 0 by simp,
            zero_add, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have habs : |permLinearStat a (π * Equiv.swap i j) - permLinearStat a π| =
              |permTransDiff a i j (π i) (π j)| := by
            rw [← abs_neg, neg_sub, permLinearStat_sub_swap]
          simpa only [I, habs] using
            hf_lower (permLinearStat a π) (permLinearStat a (π * Equiv.swap i j))
      _ = (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n,
            ∫ π, (permLinearStat a (π * Equiv.swap i j) - permLinearStat a π) *
              (f (permLinearStat a (π * Equiv.swap i j)) - f (permLinearStat a π))
              ∂Equiv.Perm.uniformMeasure (Fin n) := by
          rw [integral_const_mul, int_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ int_sum _ _
      _ ≤ t / 2 + δ := hstein.symm ▸ hupper
  set p : ℝ := (Equiv.Perm.uniformMeasure (Fin n)).real
    {π | z ≤ permLinearStat a π ∧ permLinearStat a π ≤ z + t}
  set mη : ℝ := ∫ π, permTruncatedCondVar a δ π ∂Equiv.Perm.uniformMeasure (Fin n)
  have hmη_ge : (1 / 2 : ℝ) ≤ mη := by
    have h1 := le_integral_permTruncatedCondVar hn ha hsq hδ_pos
    have h2 : 4 * Λ / ((n : ℝ) * δ) = 1 / 2 := by
      simp only [δ]; field_simp [hn_pos.ne', hΛ_pos.ne']; ring
    linarith
  have hp_eq : ∫ π, I π ∂Equiv.Perm.uniformMeasure (Fin n) = p := by
    simpa only [I, mul_one] using integral_ite_eq_uniformMeasure
      (fun π ↦ z ≤ permLinearStat a π ∧ permLinearStat a π ≤ z + t) (1 : ℝ)
  have hdev : ∫ π, |permTruncatedCondVar a δ π - mη| ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      (17 / 8 : ℝ) * δ := by
    have hvar := variance_permTruncatedCondVar_le hn ha hsq hδ_pos.le
    rw [variance_eq_integral (measurable_permTruncatedCondVar a δ).aemeasurable] at hvar
    calc _ ≤ ∫ π, ((4 * δ ^ 2 + (permTruncatedCondVar a δ π - mη) ^ 2) / (4 * δ))
            ∂Equiv.Perm.uniformMeasure (Fin n) := int_mono fun π ↦ by
              rw [le_div_iff₀ (by positivity)]; have := sq_abs (permTruncatedCondVar a δ π - mη)
              nlinarith [sq_nonneg (|permTruncatedCondVar a δ π - mη| - 2 * δ)]
      _ = (4 * δ ^ 2 + ∫ π, (permTruncatedCondVar a δ π - mη) ^ 2
            ∂Equiv.Perm.uniformMeasure (Fin n)) / (4 * δ) := by
          rw [integral_div, int_add, integral_const, probReal_univ, one_smul]
      _ ≤ (4 * δ ^ 2 + (9 / 2 : ℝ) * δ ^ 2) / (4 * δ) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (17 / 8 : ℝ) * δ := by field_simp [hδ_pos.ne']; ring
  have hsplit_eta : mη * p - ∫ π, |permTruncatedCondVar a δ π - mη|
      ∂Equiv.Perm.uniformMeasure (Fin n) ≤
      ∫ π, I π * permTruncatedCondVar a δ π ∂Equiv.Perm.uniformMeasure (Fin n) :=
    (by rw [int_sub, integral_const_mul, hp_eq] : _ = ∫ π, (mη * I π -
      |permTruncatedCondVar a δ π - mη|) ∂Equiv.Perm.uniformMeasure (Fin n)).trans_le <|
        int_mono fun π ↦ by
          dsimp only [I]; split_ifs
          · linarith [neg_abs_le (permTruncatedCondVar a δ π - mη)]
          · linarith [abs_nonneg (permTruncatedCondVar a δ π - mη)]
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have : (1 / 2 : ℝ) * p - (17 / 8 : ℝ) * δ ≤ t / 2 + δ := by nlinarith
  have h50 : (25 / 4 : ℝ) * δ = (50 / (n : ℝ)) * Λ := by simp only [δ]; ring
  linarith

end Concentration

end ProbabilityTheory
