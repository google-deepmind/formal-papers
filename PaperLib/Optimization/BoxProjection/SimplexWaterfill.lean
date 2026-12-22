module

public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Probability Simplex Projection, Quadratic Water-Filling, and Closed-Form k-NN Weights

Foundational theory for strictly convex quadratic projection onto the finite probability simplex
`{s : ι → ℝ | ProbabilityTheory.IsProbDist s}`:

1. **Quadratic water-filling operator and Lagrangian duality**:
   `simplexWaterfill d γ η j = max (-d j / (2 * γ) + η) 0`, Intermediate Value Theorem
   existence and strict-monotonicity uniqueness `existsUnique_simplexWaterfill_sum_eq_one` of
   the normalized multiplier `η`, and algebraic KKT optimality and uniqueness
   `isUniqueMinOn_simplexWaterfill` for `s ↦ ∑ j, (d j * s j + γ * s j ^ 2)` over
   `{s : ι → ℝ | ProbabilityTheory.IsProbDist s}`.
2. **Closed-form $k$-nearest-neighbor simplex weights**: `knnRowParam`, `knnMultiplier`, and
   `knnSimplexWeights`, together with `knnSimplexWeights_eq_ite`, `knnSimplexWeights_spec`, and
   individual feasibility, $k$-sparsity, and global optimality theorems (`knnRowParam_pos_iff`,
   `isProbDist_knnSimplexWeights`, `knnSimplexWeights_eq_zero_of_le`,
   `isUniqueMinOn_knnSimplexWeights`).
3. **Concrete `Fin 3` witnesses**: explicit verification of `knnSimplexWeights` on `![0, 1, 3]`
   with `k = 2` and `simplexWaterfill` with active zero clipping on `![-2, -1, 4]`.

## Main declarations

- `Optimization.BoxProjection.simplexWaterfill`,
  `Optimization.BoxProjection.simplexWaterfill_def`,
  `Optimization.BoxProjection.simplexWaterfill_apply`,
  `Optimization.BoxProjection.simplexWaterfill_nonneg`,
  `Optimization.BoxProjection.simplexWaterfill_eq_zero_of_le`,
  `Optimization.BoxProjection.simplexWaterfill_eq_of_nonneg`,
  `Optimization.BoxProjection.simplexWaterfill_monotone`,
  `Optimization.BoxProjection.continuous_simplexWaterfill`,
  `Optimization.BoxProjection.existsUnique_simplexWaterfill_sum_eq_one`,
  `Optimization.BoxProjection.isUniqueMinOn_simplexWaterfill`
- `Optimization.BoxProjection.knnRowParam`, `Optimization.BoxProjection.knnRowParam_def`,
  `Optimization.BoxProjection.knnMultiplier`,
  `Optimization.BoxProjection.knnMultiplier_def`,
  `Optimization.BoxProjection.knnSimplexWeights`,
  `Optimization.BoxProjection.knnSimplexWeights_def`,
  `Optimization.BoxProjection.knnSimplexWeights_apply`,
  `Optimization.BoxProjection.knnRowParam_nonneg`,
  `Optimization.BoxProjection.knnRowParam_pos_iff`,
  `Optimization.BoxProjection.knnSimplexWeights_eq_ite`,
  `Optimization.BoxProjection.knnSimplexWeights_eq_zero_of_le`,
  `Optimization.BoxProjection.sum_knnSimplexWeights_eq_one`,
  `Optimization.BoxProjection.isProbDist_knnSimplexWeights`,
  `Optimization.BoxProjection.isUniqueMinOn_knnSimplexWeights`,
  `Optimization.BoxProjection.knnSimplexWeights_spec`
- `Optimization.BoxProjection.fin3_knnSimplexWeights_witness`,
  `Optimization.BoxProjection.fin3_simplexWaterfill_witness`

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *A low-rank non-convex norm method for
  multiview graph clustering*, arXiv:2312.11157 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ProbabilityTheory

namespace Optimization.BoxProjection

/-! ### Quadratic water-filling operator, dual root, and global optimality -/

section Waterfilling

/-- Coordinatewise quadratic water-filling operator `j ↦ max (-d j / (2 * γ) + η) 0`. -/
noncomputable def simplexWaterfill {ι : Type*} (d : ι → ℝ) (γ η : ℝ) (j : ι) : ℝ :=
  max (-d j / (2 * γ) + η) 0

/-- Definitional unfolding of `Optimization.BoxProjection.simplexWaterfill`. -/
theorem simplexWaterfill_def {ι : Type*} (d : ι → ℝ) (γ η : ℝ) :
    simplexWaterfill d γ η = fun j ↦ max (-d j / (2 * γ) + η) 0 :=
  rfl

/-- Coordinatewise evaluation of `Optimization.BoxProjection.simplexWaterfill`. -/
@[simp, grind =]
theorem simplexWaterfill_apply {ι : Type*} (d : ι → ℝ) (γ η : ℝ) (j : ι) :
    simplexWaterfill d γ η j = max (-d j / (2 * γ) + η) 0 :=
  rfl

/-- Every coordinate of `simplexWaterfill d γ η` is nonnegative. -/
theorem simplexWaterfill_nonneg {ι : Type*} (d : ι → ℝ) (γ η : ℝ) (j : ι) :
    0 ≤ simplexWaterfill d γ η j :=
  le_max_right _ _

/-- Active zero-clipping branch of `simplexWaterfill`. -/
theorem simplexWaterfill_eq_zero_of_le {ι : Type*} {d : ι → ℝ} {γ η : ℝ} {j : ι}
    (hle : -d j / (2 * γ) + η ≤ 0) : simplexWaterfill d γ η j = 0 :=
  max_eq_right hle

/-- Interior linear branch of `simplexWaterfill`. -/
theorem simplexWaterfill_eq_of_nonneg {ι : Type*} {d : ι → ℝ} {γ η : ℝ} {j : ι}
    (hne : 0 ≤ -d j / (2 * γ) + η) : simplexWaterfill d γ η j = -d j / (2 * γ) + η :=
  max_eq_left hne

/-- Monotonicity of `η ↦ simplexWaterfill d γ η j`. -/
theorem simplexWaterfill_monotone {ι : Type*} (d : ι → ℝ) (γ : ℝ) (j : ι) :
    Monotone (fun η ↦ simplexWaterfill d γ η j) := fun _ _ hη ↦
  max_le_max_right 0 (add_le_add_right hη _)

/-- Continuity of `η ↦ simplexWaterfill d γ η j`. -/
theorem continuous_simplexWaterfill {ι : Type*} (d : ι → ℝ) (γ : ℝ) (j : ι) :
    Continuous (fun η ↦ simplexWaterfill d γ η j) :=
  (continuous_const.add continuous_id).max continuous_const

/-- **Existence and uniqueness of the water-filling dual multiplier**: for any nonempty finite
index type `ι`, linear cost vector `d : ι → ℝ`, and `0 < γ`, there exists a unique `η : ℝ`
satisfying `∑ j : ι, simplexWaterfill d γ η j = 1`. -/
theorem existsUnique_simplexWaterfill_sum_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℝ) {γ : ℝ} (_hγ : 0 < γ) :
    ∃! η : ℝ, ∑ j : ι, simplexWaterfill d γ η j = 1 := by
  let S : ℝ → ℝ := fun η ↦ ∑ j : ι, simplexWaterfill d γ η j
  have hS_cont : Continuous S :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_simplexWaterfill d γ j
  let ηMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ d j / (2 * γ))
  let ηSup : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ d j / (2 * γ))
  let ηMax : ℝ := ηSup + 1
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hle : ηMin ≤ ηMax := by
    have h1 : ηMin ≤ d j₀ / (2 * γ) :=
      Finset.inf'_le (f := fun j ↦ d j / (2 * γ)) (Finset.mem_univ j₀)
    have h2 : d j₀ / (2 * γ) ≤ ηSup :=
      Finset.le_sup' (f := fun j ↦ d j / (2 * γ)) (Finset.mem_univ j₀)
    linarith
  have hS_min : S ηMin ≤ 1 := by
    have h0 : S ηMin = 0 := Finset.sum_eq_zero fun j _ ↦ by
      apply simplexWaterfill_eq_zero_of_le
      have hj : ηMin ≤ d j / (2 * γ) :=
        Finset.inf'_le (f := fun k ↦ d k / (2 * γ)) (Finset.mem_univ j)
      linarith [neg_div (2 * γ) (d j)]
    linarith
  have hS_max : 1 ≤ S ηMax := by
    have h1 : ∀ j : ι, 1 ≤ simplexWaterfill d γ ηMax j := fun j ↦ by
      have hj : d j / (2 * γ) ≤ ηSup :=
        Finset.le_sup' (f := fun k ↦ d k / (2 * γ)) (Finset.mem_univ j)
      have harg : 1 ≤ -d j / (2 * γ) + ηMax := by linarith [neg_div (2 * γ) (d j)]
      exact le_max_of_le_left harg
    have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := ι)
    calc (1 : ℝ) ≤ (Fintype.card ι : ℝ) := hcard
      _ = ∑ _j : ι, (1 : ℝ) := by simp
      _ ≤ S ηMax := Finset.sum_le_sum fun j _ ↦ h1 j
  obtain ⟨η, -, hη⟩ := intermediate_value_Icc hle hS_cont.continuousOn ⟨hS_min, hS_max⟩
  refine ⟨η, hη, fun η' hη' ↦ ?_⟩
  by_contra hne
  wlog hlt : η' < η generalizing η η'
  · exact this η' hη' η hη (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hex_pos : ∃ j : ι, 0 < simplexWaterfill d γ η j := by
    by_contra! hle0
    have h0 : S η = 0 := Finset.sum_eq_zero fun j _ ↦
      le_antisymm (hle0 j) (simplexWaterfill_nonneg d γ η j)
    linarith
  obtain ⟨j₁, hj₁⟩ := hex_pos
  have hj₁_arg : 0 < -d j₁ / (2 * γ) + η := by
    by_contra! hle0
    rw [simplexWaterfill_eq_zero_of_le hle0] at hj₁
    exact lt_irrefl 0 hj₁
  have hj₁_lt : simplexWaterfill d γ η' j₁ < simplexWaterfill d γ η j₁ := by
    rw [simplexWaterfill_eq_of_nonneg hj₁_arg.le, simplexWaterfill_apply]
    exact max_lt (by linarith) hj₁_arg
  have hS_lt : S η' < S η :=
    Finset.sum_lt_sum (fun j _ ↦ simplexWaterfill_monotone d γ j hlt.le)
      ⟨j₁, Finset.mem_univ j₁, hj₁_lt⟩
  linarith

/-- **Global optimality and uniqueness of quadratic simplex water-filling**: for `0 < γ` and
`η : ℝ` with `∑ j, simplexWaterfill d γ η j = 1`, let `s* := simplexWaterfill d γ η`. Then
`IsProbDist s*`, and for all `s : ι → ℝ` with `IsProbDist s`,
`∑ j, (d j * s* j + γ * s* j ^ 2) ≤ ∑ j, (d j * s j + γ * s j ^ 2)` with equality iff
`s = s*`. -/
theorem isUniqueMinOn_simplexWaterfill {ι : Type*} [Fintype ι]
    (d : ι → ℝ) {γ : ℝ} (hγ : 0 < γ) (η : ℝ)
    (hsum : ∑ j : ι, simplexWaterfill d γ η j = 1) :
    IsProbDist (simplexWaterfill d γ η) ∧
      ∀ s : ι → ℝ, IsProbDist s →
        ∑ j : ι, (d j * simplexWaterfill d γ η j + γ * simplexWaterfill d γ η j ^ 2) ≤
          ∑ j : ι, (d j * s j + γ * s j ^ 2) ∧
        (∑ j : ι, (d j * simplexWaterfill d γ η j + γ * simplexWaterfill d γ η j ^ 2) =
          ∑ j : ι, (d j * s j + γ * s j ^ 2) ↔ s = simplexWaterfill d γ η) := by
  set sStar := simplexWaterfill d γ η
  have hsStar_mem : IsProbDist sStar :=
    isProbDist_iff.mpr ⟨simplexWaterfill_nonneg d γ η, hsum⟩
  refine ⟨hsStar_mem, fun s hs ↦ ?_⟩
  obtain ⟨hs_nonneg, hs_sum⟩ := isProbDist_iff.mp hs
  have hterm_nonneg : ∀ j : ι,
      0 ≤ (d j + 2 * γ * sStar j - 2 * γ * η) * (s j - sStar j) := fun j ↦ by
    by_cases hpos : 0 ≤ -d j / (2 * γ) + η
    · have hj : sStar j = -d j / (2 * γ) + η := simplexWaterfill_eq_of_nonneg hpos
      have h0 : d j + 2 * γ * sStar j - 2 * γ * η = 0 := by
        rw [hj]
        field_simp
        ring
      rw [h0, zero_mul]
    · have hlt : -d j / (2 * γ) + η < 0 := lt_of_not_ge hpos
      have hj : sStar j = 0 := simplexWaterfill_eq_zero_of_le hlt.le
      have hmult : 0 < d j - 2 * γ * η := by
        have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * γ)
        have h2γ : 2 * γ * (-d j / (2 * γ) + η) = -d j + 2 * γ * η := by field_simp
        linarith
      rw [hj, mul_zero, add_zero, sub_zero]
      exact mul_nonneg hmult.le (hs_nonneg j)
  have hexpand : ∑ j : ι, (d j * s j + γ * s j ^ 2) -
      ∑ j : ι, (d j * sStar j + γ * sStar j ^ 2) =
      γ * ∑ j : ι, (s j - sStar j) ^ 2 +
        ∑ j : ι, (d j + 2 * γ * sStar j - 2 * γ * η) * (s j - sStar j) := by
    have hzero : 2 * γ * η * ∑ j : ι, (s j - sStar j) = 0 := by
      rw [Finset.sum_sub_distrib, hs_sum, hsum, sub_self, mul_zero]
    have hpoint : ∀ j : ι,
        (d j * s j + γ * s j ^ 2) - (d j * sStar j + γ * sStar j ^ 2) =
          γ * (s j - sStar j) ^ 2 +
            (d j + 2 * γ * sStar j - 2 * γ * η) * (s j - sStar j) +
            2 * γ * η * (s j - sStar j) := fun j ↦ by ring
    simp_rw [← Finset.sum_sub_distrib, hpoint, Finset.sum_add_distrib, ← Finset.mul_sum,
      hzero, add_zero]
  have hquad_nonneg : 0 ≤ γ * ∑ j : ι, (s j - sStar j) ^ 2 :=
    mul_nonneg hγ.le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hlin_nonneg :
      0 ≤ ∑ j : ι, (d j + 2 * γ * sStar j - 2 * γ * η) * (s j - sStar j) :=
    Finset.sum_nonneg fun j _ ↦ hterm_nonneg j
  have hle : ∑ j : ι, (d j * sStar j + γ * sStar j ^ 2) ≤
      ∑ j : ι, (d j * s j + γ * s j ^ 2) := by
    linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hss ↦ by rw [hss]⟩⟩
  have hq0 : γ * ∑ j : ι, (s j - sStar j) ^ 2 = 0 := by linarith
  have hsum0 : ∑ j : ι, (s j - sStar j) ^ 2 = 0 :=
    (mul_eq_zero.mp hq0).resolve_left hγ.ne'
  ext j
  have hj0 : (s j - sStar j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)

end Waterfilling

/-! ### Closed-form $k$-nearest-neighbor simplex weights -/

section KNNWeights

/-- Regularization parameter `γ = (k / 2) * e k - (1 / 2) * ∑ j < k, e j` inducing exact
`k`-sparse simplex weights for a monotone distance vector `e : Fin n → ℝ`. -/
noncomputable def knnRowParam {n : ℕ} (e : Fin n → ℝ) (k : ℕ) (_hk1 : 1 ≤ k) (hkn : k < n) : ℝ :=
  (k : ℝ) / 2 * e ⟨k, hkn⟩ - (1 / 2 : ℝ) * ∑ j : Fin k, e ⟨j.val, lt_trans j.isLt hkn⟩

/-- Definitional unfolding of `Optimization.BoxProjection.knnRowParam`. -/
theorem knnRowParam_def {n : ℕ} (e : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    knnRowParam e k hk1 hkn =
      (k : ℝ) / 2 * e ⟨k, hkn⟩ - (1 / 2 : ℝ) * ∑ j : Fin k, e ⟨j.val, lt_trans j.isLt hkn⟩ :=
  rfl

/-- Water-filling Lagrange multiplier `η = 1 / k + (1 / (2 * k * γ)) * ∑ j < k, e j` for the
closed-form `k`-nearest-neighbor simplex projection. -/
noncomputable def knnMultiplier {n : ℕ} (e : Fin n → ℝ) (k : ℕ) (_hk1 : 1 ≤ k) (hkn : k < n)
    (γ : ℝ) : ℝ :=
  1 / (k : ℝ) + (1 / (2 * (k : ℝ) * γ)) * ∑ j : Fin k, e ⟨j.val, lt_trans j.isLt hkn⟩

/-- Definitional unfolding of `Optimization.BoxProjection.knnMultiplier`. -/
theorem knnMultiplier_def {n : ℕ} (e : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (γ : ℝ) :
    knnMultiplier e k hk1 hkn γ =
      1 / (k : ℝ) + (1 / (2 * (k : ℝ) * γ)) * ∑ j : Fin k, e ⟨j.val, lt_trans j.isLt hkn⟩ :=
  rfl

/-- Closed-form `k`-nearest-neighbor simplex weight vector
`simplexWaterfill e γ (knnMultiplier e k hk1 hkn γ)` with `γ := knnRowParam e k hk1 hkn`. -/
noncomputable def knnSimplexWeights {n : ℕ} (e : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    Fin n → ℝ :=
  let γ := knnRowParam e k hk1 hkn
  simplexWaterfill e γ (knnMultiplier e k hk1 hkn γ)

/-- Definitional unfolding of `Optimization.BoxProjection.knnSimplexWeights`. -/
theorem knnSimplexWeights_def {n : ℕ} (e : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    knnSimplexWeights e k hk1 hkn =
      simplexWaterfill e (knnRowParam e k hk1 hkn)
        (knnMultiplier e k hk1 hkn (knnRowParam e k hk1 hkn)) :=
  rfl

/-- Coordinatewise evaluation of `Optimization.BoxProjection.knnSimplexWeights`. -/
@[simp, grind =]
theorem knnSimplexWeights_apply {n : ℕ} (e : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (j : Fin n) :
    knnSimplexWeights e k hk1 hkn j =
      simplexWaterfill e (knnRowParam e k hk1 hkn)
        (knnMultiplier e k hk1 hkn (knnRowParam e k hk1 hkn)) j :=
  rfl

/-- Nonnegativity of `knnRowParam e k hk1 hkn` for any monotone vector `e : Fin n → ℝ`. -/
theorem knnRowParam_nonneg {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) : 0 ≤ knnRowParam e k hk1 hkn := by
  rw [knnRowParam_def]
  have hsum : ∑ j : Fin k, e ⟨j.val, lt_trans j.isLt hkn⟩ ≤ (k : ℝ) * e ⟨k, hkn⟩ := by
    calc ∑ j : Fin k, e ⟨j.val, lt_trans j.isLt hkn⟩
        ≤ ∑ _j : Fin k, e ⟨k, hkn⟩ :=
          Finset.sum_le_sum fun j _ ↦ he (Fin.mk_le_mk.mpr j.isLt.le)
      _ = (k : ℝ) * e ⟨k, hkn⟩ := by simp
  linarith

/-- Strict positivity characterization of `knnRowParam e k hk1 hkn` for a monotone vector
`e : Fin n → ℝ`: `0 < knnRowParam e k hk1 hkn` if and only if `e 0 < e k`. -/
theorem knnRowParam_pos_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) :
    0 < knnRowParam e k hk1 hkn ↔ e ⟨0, lt_of_lt_of_le hk1 hkn.le⟩ < e ⟨k, hkn⟩ := by
  rw [knnRowParam_def]
  have hrewrite : (k : ℝ) / 2 * e ⟨k, hkn⟩ -
      (1 / 2 : ℝ) * ∑ j : Fin k, e ⟨j.val, lt_trans j.isLt hkn⟩ =
      (1 / 2 : ℝ) * ∑ j : Fin k, (e ⟨k, hkn⟩ - e ⟨j.val, lt_trans j.isLt hkn⟩) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hrewrite, mul_pos_iff_of_pos_left (by norm_num)]
  have hterm : ∀ j : Fin k, 0 ≤ e ⟨k, hkn⟩ - e ⟨j.val, lt_trans j.isLt hkn⟩ :=
    fun j ↦ sub_nonneg.mpr (he (Fin.mk_le_mk.mpr j.isLt.le))
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hle
    have h0 : ∑ j : Fin k, (e ⟨k, hkn⟩ - e ⟨j.val, lt_trans j.isLt hkn⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj0 : e ⟨0, lt_of_lt_of_le hk1 hkn.le⟩ ≤ e ⟨j.val, lt_trans j.isLt hkn⟩ :=
          he (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
        linarith [hterm j]
    linarith
  · exact Finset.sum_pos' (fun j _ ↦ hterm j)
      ⟨⟨0, hk1⟩, Finset.mem_univ _, sub_pos.mpr hlt⟩

private lemma neg_div_two_mul_knnRowParam_add_knnMultiplier {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (e : Fin n → ℝ)
    (hγ : 0 < knnRowParam e k hk1 hkn) (j : Fin n) :
    -e j / (2 * knnRowParam e k hk1 hkn) +
        knnMultiplier e k hk1 hkn (knnRowParam e k hk1 hkn) =
      (e ⟨k, hkn⟩ - e j) / (2 * knnRowParam e k hk1 hkn) := by
  set γ := knnRowParam e k hk1 hkn
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ_ne : γ ≠ 0 := hγ.ne'
  rw [knnMultiplier_def]
  field_simp
  rw [show γ = (k : ℝ) / 2 * e ⟨k, hkn⟩ - (1 / 2 : ℝ) * ∑ i : Fin k, e ⟨i.val, lt_trans i.isLt hkn⟩
    from rfl]
  ring

/-- Closed-form piecewise formula for `knnSimplexWeights`: for `j.1 < k`,
`knnSimplexWeights e k hk1 hkn j = (e ⟨k, hkn⟩ - e j) / (2 * knnRowParam e k hk1 hkn)`, and for
`k ≤ j.1`, `knnSimplexWeights e k hk1 hkn j = 0`. -/
theorem knnSimplexWeights_eq_ite {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) (hγ : 0 < knnRowParam e k hk1 hkn) (j : Fin n) :
    knnSimplexWeights e k hk1 hkn j =
      if j.val < k then (e ⟨k, hkn⟩ - e j) / (2 * knnRowParam e k hk1 hkn) else 0 := by
  rw [knnSimplexWeights_apply, simplexWaterfill_apply,
    neg_div_two_mul_knnRowParam_add_knnMultiplier hk1 hkn e hγ j]
  split_ifs with hjk
  · exact max_eq_left
      (div_nonneg (sub_nonneg.mpr (he (Fin.mk_le_mk.mpr hjk.le))) (by positivity))
  · exact max_eq_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he (Fin.mk_le_mk.mpr (not_lt.mp hjk))))
        (by positivity))

/-- Exact `k`-sparsity of `knnSimplexWeights`: all entries at indices `j` with `k ≤ j.1`
vanish. -/
theorem knnSimplexWeights_eq_zero_of_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) (hγ : 0 < knnRowParam e k hk1 hkn) {j : Fin n} (hj : k ≤ j.val) :
    knnSimplexWeights e k hk1 hkn j = 0 := by
  rw [knnSimplexWeights_eq_ite hk1 hkn he hγ j,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj)]

/-- Unit-sum identity for `knnSimplexWeights`. -/
theorem sum_knnSimplexWeights_eq_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) (hγ : 0 < knnRowParam e k hk1 hkn) :
    ∑ j : Fin n, knnSimplexWeights e k hk1 hkn j = 1 := by
  set γ := knnRowParam e k hk1 hkn
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hfilt : ∑ j : Fin n, knnSimplexWeights e k hk1 hkn j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
        knnSimplexWeights e k hk1 hkn j := by
    symm
    refine Finset.sum_filter_of_ne fun j _ hne ↦ by_contra fun hlt ↦
      hne (knnSimplexWeights_eq_zero_of_le hk1 hkn he hγ (not_lt.mp hlt))
  let eFin : {j : Fin n // j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k)} ≃ Fin k :=
    { toFun := fun j ↦ ⟨j.val.val, (Finset.mem_filter.mp j.property).2⟩
      invFun := fun i ↦ ⟨⟨i.val, lt_trans i.isLt hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          i.isLt⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hfilt, ← Finset.sum_coe_sort]
  have hsub : (∑ j : {j : Fin n // j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k)},
      knnSimplexWeights e k hk1 hkn j.val) =
      ∑ i : Fin k, knnSimplexWeights e k hk1 hkn ⟨i.val, lt_trans i.isLt hkn⟩ :=
    Fintype.sum_equiv eFin _ _ fun _ ↦ rfl
  rw [hsub]
  have hterm : ∀ i : Fin k,
      knnSimplexWeights e k hk1 hkn ⟨i.val, lt_trans i.isLt hkn⟩ =
        (e ⟨k, hkn⟩ - e ⟨i.val, lt_trans i.isLt hkn⟩) / (2 * γ) := fun i ↦ by
    rw [knnSimplexWeights_eq_ite hk1 hkn he hγ, ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  field_simp
  rw [show γ = (k : ℝ) / 2 * e ⟨k, hkn⟩ - (1 / 2 : ℝ) * ∑ i : Fin k, e ⟨i.val, lt_trans i.isLt hkn⟩
    from rfl]
  ring

/-- Probability-distribution membership of `knnSimplexWeights`. -/
theorem isProbDist_knnSimplexWeights {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) (hγ : 0 < knnRowParam e k hk1 hkn) :
    IsProbDist (knnSimplexWeights e k hk1 hkn) :=
  isProbDist_iff.mpr
    ⟨fun j ↦ simplexWaterfill_nonneg _ _ _ j, sum_knnSimplexWeights_eq_one hk1 hkn he hγ⟩

/-- Global optimality and uniqueness of `knnSimplexWeights` for the regularized linear-quadratic
objective `u ↦ ∑ j : Fin n, (e j * u j + γ * u j ^ 2)` over `IsProbDist u`. -/
theorem isUniqueMinOn_knnSimplexWeights {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) (hγ : 0 < knnRowParam e k hk1 hkn) :
    ∀ u : Fin n → ℝ, IsProbDist u →
      ∑ j : Fin n,
          (e j * knnSimplexWeights e k hk1 hkn j +
            knnRowParam e k hk1 hkn * knnSimplexWeights e k hk1 hkn j ^ 2) ≤
        ∑ j : Fin n, (e j * u j + knnRowParam e k hk1 hkn * u j ^ 2) ∧
      (∑ j : Fin n,
          (e j * knnSimplexWeights e k hk1 hkn j +
            knnRowParam e k hk1 hkn * knnSimplexWeights e k hk1 hkn j ^ 2) =
        ∑ j : Fin n, (e j * u j + knnRowParam e k hk1 hkn * u j ^ 2) ↔
          u = knnSimplexWeights e k hk1 hkn) :=
  (isUniqueMinOn_simplexWaterfill e hγ
    (knnMultiplier e k hk1 hkn (knnRowParam e k hk1 hkn))
    (sum_knnSimplexWeights_eq_one hk1 hkn he hγ)).2

/-- **Closed-form $k$-nearest-neighbor simplex projection theorem**: for `1 ≤ k < n`, a monotone
vector `e : Fin n → ℝ`, and `γ := knnRowParam e k hk1 hkn` with `0 < γ`, the closed-form
vector `s := simplexWaterfill e γ (knnMultiplier e k hk1 hkn γ)` satisfies:
(a) `IsProbDist s`,
(b) `∀ j : Fin n, k ≤ j.1 → s j = 0`, and
(c) `s` is the unique global minimizer of `fun u ↦ ∑ j : Fin n, (e j * u j + γ * u j ^ 2)` over
`IsProbDist u`. -/
theorem knnSimplexWeights_spec {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {e : Fin n → ℝ}
    (he : Monotone e) (hγ : 0 < knnRowParam e k hk1 hkn) :
    let γ := knnRowParam e k hk1 hkn
    let s := simplexWaterfill e γ (knnMultiplier e k hk1 hkn γ)
    IsProbDist s ∧
      (∀ j : Fin n, k ≤ j.val → s j = 0) ∧
      ∀ u : Fin n → ℝ, IsProbDist u →
        ∑ j : Fin n, (e j * s j + γ * s j ^ 2) ≤ ∑ j : Fin n, (e j * u j + γ * u j ^ 2) ∧
        (∑ j : Fin n, (e j * s j + γ * s j ^ 2) = ∑ j : Fin n, (e j * u j + γ * u j ^ 2) ↔
          u = s) :=
  ⟨isProbDist_knnSimplexWeights hk1 hkn he hγ,
    fun _ hj ↦ knnSimplexWeights_eq_zero_of_le hk1 hkn he hγ hj,
    isUniqueMinOn_knnSimplexWeights hk1 hkn he hγ⟩

end KNNWeights

/-! ### Concrete `Fin 3` witnesses -/

section Witnesses

/-- Concrete `Fin 3` witness for `knnSimplexWeights` with `k = 2` on `e = ![0, 1, 3]`:
`γ = 5 / 2`, `η = 3 / 5`, `knnSimplexWeights e 2 hk1 hkn = ![3 / 5, 2 / 5, 0]`, membership in
`IsProbDist`, and unique global minimality over `IsProbDist` with objective value `17 / 10`. -/
theorem fin3_knnSimplexWeights_witness :
    let e : Fin 3 → ℝ := ![0, 1, 3]
    let γ := knnRowParam e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2)
    γ = 5 / 2 ∧
      knnMultiplier e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) γ = 3 / 5 ∧
      knnSimplexWeights e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) = ![3 / 5, 2 / 5, 0] ∧
      IsProbDist (knnSimplexWeights e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2)) ∧
      (∀ u : Fin 3 → ℝ, IsProbDist u →
        (17 / 10 : ℝ) ≤ ∑ j : Fin 3, (e j * u j + γ * u j ^ 2)) := by
  dsimp only
  set e : Fin 3 → ℝ := ![0, 1, 3]
  have he : Monotone e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e]
  have hγ_eq : knnRowParam e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) = 5 / 2 := by
    rw [knnRowParam_def, Fin.sum_univ_two]
    norm_num [e]
  have hη_eq : knnMultiplier e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2)
      (knnRowParam e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2)) = 3 / 5 := by
    rw [knnMultiplier_def, hγ_eq, Fin.sum_univ_two]
    norm_num [e]
  have hs_eq : knnSimplexWeights e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) =
      ![3 / 5, 2 / 5, 0] := by
    rw [knnSimplexWeights_def, hη_eq, hγ_eq]
    ext j
    fin_cases j <;> norm_num [simplexWaterfill_apply, e]
  have hγ_pos : 0 < knnRowParam e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) := by linarith
  obtain ⟨hmem, _, hmin⟩ :=
    knnSimplexWeights_spec (Nat.le_succ 1) (Nat.lt_succ_self 2) he hγ_pos
  have hval : ∑ j : Fin 3, (e j * knnSimplexWeights e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) j +
      knnRowParam e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) *
        knnSimplexWeights e 2 (Nat.le_succ 1) (Nat.lt_succ_self 2) j ^ 2) = 17 / 10 := by
    rw [hs_eq, hγ_eq, Fin.sum_univ_three]
    norm_num [e]
  refine ⟨hγ_eq, hη_eq, hs_eq, hmem, fun u hu ↦ ?_⟩
  convert (hmin u hu).1
  exact hval.symm

/-- Concrete `Fin 3` witness for `simplexWaterfill` with strict active zero clipping:
for `d = ![-2, -1, 4]`, `γ = 1`, and `η = -1 / 4`, the third coordinate has negative interior
argument `-9 / 4 < 0` and clips to `0`, yielding `![3 / 4, 1 / 4, 0]` as the unique global
minimizer of `s ↦ ∑ j, (d j * s j + s j ^ 2)` over `IsProbDist`. -/
theorem fin3_simplexWaterfill_witness :
    let d : Fin 3 → ℝ := ![-2, -1, 4]
    let sStar := simplexWaterfill d 1 (-1 / 4)
    sStar = ![3 / 4, 1 / 4, 0] ∧
      IsProbDist sStar ∧
      ∀ s : Fin 3 → ℝ, IsProbDist s →
        ∑ j : Fin 3, (d j * sStar j + 1 * sStar j ^ 2) ≤
          ∑ j : Fin 3, (d j * s j + 1 * s j ^ 2) ∧
        (∑ j : Fin 3, (d j * sStar j + 1 * sStar j ^ 2) =
          ∑ j : Fin 3, (d j * s j + 1 * s j ^ 2) ↔ s = sStar) := by
  dsimp only
  set d : Fin 3 → ℝ := ![-2, -1, 4]
  have hs_eq : simplexWaterfill d 1 (-1 / 4) = ![3 / 4, 1 / 4, 0] := by
    ext j
    fin_cases j <;> norm_num [simplexWaterfill_apply, d]
  have hsum : ∑ j : Fin 3, simplexWaterfill d 1 (-1 / 4) j = 1 := by
    rw [hs_eq, Fin.sum_univ_three]
    norm_num
  obtain ⟨hmem, hmin⟩ := isUniqueMinOn_simplexWaterfill d zero_lt_one (-1 / 4) hsum
  exact ⟨hs_eq, hmem, hmin⟩

end Witnesses

end Optimization.BoxProjection
