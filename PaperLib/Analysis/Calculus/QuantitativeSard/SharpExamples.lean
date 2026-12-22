module

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.MeasureTheory.Constructions.CantorMeasure

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Quantitative Sard Examples: Norton's $C^1$ Cantor Map and Moreira's $C^r$ Dimension Bound

Sharp regularity and Hausdorff-dimension counterexamples complementing classical and quantitative
Sard theorems on $\mathbb{R}$ and $\mathbb{R}^n$:

1. **Product Ahlfors Regularity** (`MeasureTheory.IsAhlforsRegularUpTo.prod`): lifts scale-bounded
   Ahlfors--David regularity across Cartesian products (with `SFinite` second factor).
2. **Self-Similar Binary Cantor Sets** (`selfSimilarCantorSet`, `selfSimilarCantorMeasure`):
   for $0 < \rho < 1/2$, proves `selfSimilarCantorSet (1 / 3) = cantorSet`, Ahlfors regularity,
   $\dim_{\mathrm{H}}(K_\rho) = \log 2 / \log(\rho^{-1})$, and
   $\dim_{\mathrm{H}}(K_\rho \times \mathbb{R}^d) = d + \log 2 / \log(\rho^{-1})$.
3. **$C^r$ Cantor Gap-Bridge & Norton's Theorem**: for $r \ge 1$ and $2^r \rho < 1$, constructs a
   $C^r$ map $\mathbb{R} \to \mathbb{R}$ with critical values $K_\rho$; $\rho = 1/3, r = 1$
   gives Norton's $C^1$ map with critical values `cantorSet`.
4. **Moreira's $C^r$ Sharpness**: gluing $C^r$ Cantor bridges for $\rho_j \uparrow 2^{-r}$ yields
   $C^r$ maps on $\mathbb{R}$, $\mathrm{Fin}\ n \to \mathbb{R}$, and `EuclideanSpace ℝ (Fin n)`
   whose critical value sets have exact Hausdorff dimension $(n - 1) + 1/r$.

## Main declarations

- `MeasureTheory.IsAhlforsRegularUpTo.prod`
- `selfSimilarCantorDim`, `selfSimilarCantorEval`, `selfSimilarCantorSet`,
  `selfSimilarCantorMeasure`, `isProbabilityMeasure_selfSimilarCantorMeasure`,
  `selfSimilarCantorSet_one_third`, `isAhlforsRegularUpTo_selfSimilarCantorMeasure`,
  `dimH_selfSimilarCantorSet`, `dimH_selfSimilarCantorSet_prod_univ`
- `exists_contDiff_criticalValues_eq_selfSimilarCantorSet`,
  `exists_contDiff_one_criticalValues_eq_cantorSet`,
  `exists_contDiff_one_dimH_criticalValues_eq_cantorDim`,
  `exists_contDiff_one_hausdorffMeasure_criticalValues_pos`
- `exists_contDiff_dimH_criticalValues_real_eq`,
  `exists_contDiff_dimH_criticalValues_pi_eq`, `exists_contDiff_dimH_criticalValues_eq`

## References

* Jiangtao Li, *Rational deformations of the set of multiple zeta-star values*, arXiv:2309.10259
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Product Ahlfors Regularity -/

namespace MeasureTheory

/-- The product of two scale-bounded Ahlfors-regular measures (with the second `SFinite`) is
Ahlfors-regular on the Cartesian product set with summed regularity exponent and multiplied
regularity constants. -/
theorem IsAhlforsRegularUpTo.prod
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ₁ : Measure X} {μ₂ : Measure Y} [SFinite μ₂]
    {s₁ c₁ c₂ s₂ d₁ d₂ : ℝ} {R₀ : ℝ≥0∞} {E₁ : Set X} {E₂ : Set Y}
    (h₁ : IsAhlforsRegularUpTo μ₁ s₁ c₁ c₂ R₀ E₁)
    (h₂ : IsAhlforsRegularUpTo μ₂ s₂ d₁ d₂ R₀ E₂) :
    IsAhlforsRegularUpTo (μ₁.prod μ₂) (s₁ + s₂) (c₁ * d₁) (c₂ * d₂) R₀ (E₁ ×ˢ E₂) := by
  refine ⟨add_nonneg h₁.nonneg_dim h₂.nonneg_dim, mul_pos h₁.c₁_pos h₂.c₁_pos,
    mul_pos h₁.c₂_pos h₂.c₂_pos, h₁.R₀_pos, fun ⟨x, y⟩ ⟨hx, hy⟩ r hr hrR ↦ ?_⟩
  rw [← closedBall_prod_same, Set.prod_inter_prod, Measure.prod_prod]
  have hr1 : 0 ≤ r ^ s₁ := Real.rpow_nonneg hr.le s₁
  refine ⟨?_, ?_⟩
  · rw [show c₁ * d₁ * r ^ (s₁ + s₂) = (c₁ * r ^ s₁) * (d₁ * r ^ s₂) by rw [Real.rpow_add hr]; ring,
      ENNReal.ofReal_mul (mul_nonneg h₁.c₁_pos.le hr1)]
    exact mul_le_mul' (h₁.le_measure_inter_closedBall hx hr hrR)
      (h₂.le_measure_inter_closedBall hy hr hrR)
  · rw [show c₂ * d₂ * r ^ (s₁ + s₂) = (c₂ * r ^ s₁) * (d₂ * r ^ s₂) by rw [Real.rpow_add hr]; ring,
      ENNReal.ofReal_mul (mul_nonneg h₁.c₂_pos.le hr1)]
    exact mul_le_mul' (h₁.measure_inter_closedBall_le hx hr hrR)
      (h₂.measure_inter_closedBall_le hy hr hrR)

end MeasureTheory

/-! ### Self-Similar Binary Cantor Sets, Ahlfors Regularity, and Dimension -/

section SelfSimilarCantor

/-- The similarity dimension $\log 2 / \log(\rho^{-1})$ of the binary self-similar Cantor set with
contraction ratio $\rho \in (0, 1/2)$. -/
@[expose] noncomputable def selfSimilarCantorDim (ρ : ℝ) : ℝ := Real.log 2 / Real.log ρ⁻¹
/-- Definitional unfolding of `selfSimilarCantorDim`. -/
theorem selfSimilarCantorDim_def (ρ : ℝ) :
    selfSimilarCantorDim ρ = Real.log 2 / Real.log ρ⁻¹ := rfl

private lemma two_lt_inv_of_lt_half {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) : (2 : ℝ) < ρ⁻¹ :=
  (lt_inv_comm₀ two_pos hρ₀).mpr (by simpa [one_div] using hρ)

/-- At $\rho = 1/3$, `selfSimilarCantorDim` equals `MeasureTheory.cantorDim`. -/
theorem selfSimilarCantorDim_one_third :
    selfSimilarCantorDim (1 / 3) = MeasureTheory.cantorDim := by
  rw [selfSimilarCantorDim_def, MeasureTheory.cantorDim_def]; norm_num

/-- For $0 < \rho < 1/2$, `selfSimilarCantorDim ρ` is strictly positive. -/
theorem selfSimilarCantorDim_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    0 < selfSimilarCantorDim ρ :=
  div_pos (Real.log_pos one_lt_two)
    (Real.log_pos (one_lt_two.trans (two_lt_inv_of_lt_half hρ₀ hρ)))

/-- For $0 < \rho < 1/2$, `selfSimilarCantorDim ρ` is strictly less than $1$. -/
theorem selfSimilarCantorDim_lt_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    selfSimilarCantorDim ρ < 1 :=
  (div_lt_one (Real.log_pos (one_lt_two.trans (two_lt_inv_of_lt_half hρ₀ hρ)))).mpr
    (Real.log_lt_log two_pos (two_lt_inv_of_lt_half hρ₀ hρ))

/-- Scaling identity $(\rho^{-1})^{\dim(K_\rho)} = 2$ for $0 < \rho < 1/2$. -/
theorem inv_rpow_selfSimilarCantorDim {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    ρ⁻¹ ^ selfSimilarCantorDim ρ = 2 := by
  have hlog : Real.log ρ⁻¹ ≠ 0 :=
    (Real.log_pos (one_lt_two.trans (two_lt_inv_of_lt_half hρ₀ hρ))).ne'
  rw [selfSimilarCantorDim_def, Real.rpow_def_of_pos (inv_pos.mpr hρ₀),
    mul_div_cancel₀ _ hlog, Real.exp_log two_pos]

/-- Power scaling identity $(\rho^m)^{\dim(K_\rho)} = 2^{-m}$ for $0 < \rho < 1/2$. -/
theorem pow_rpow_selfSimilarCantorDim {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) (m : ℕ) :
    (ρ ^ m) ^ selfSimilarCantorDim ρ = ((2 : ℝ) ^ m)⁻¹ := by
  rw [show ρ ^ m = (ρ⁻¹ ^ m)⁻¹ by rw [inv_pow, inv_inv], Real.inv_rpow (by positivity),
    ← Real.rpow_natCast ρ⁻¹ m, ← Real.rpow_mul (inv_nonneg.mpr hρ₀.le), mul_comm,
    Real.rpow_mul (inv_nonneg.mpr hρ₀.le), inv_rpow_selfSimilarCantorDim hρ₀ hρ,
    Real.rpow_natCast]

/-- Symbolic evaluation map $(\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ for the binary
self-similar Cantor set of contraction ratio $\rho$:
$s \mapsto \sum_{k=0}^\infty s_k (1 - \rho) \rho^k$. -/
@[expose] noncomputable def selfSimilarCantorEval (ρ : ℝ) (s : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, if s k then (1 - ρ) * ρ ^ k else 0
/-- Definitional unfolding of `selfSimilarCantorEval`. -/
theorem selfSimilarCantorEval_def (ρ : ℝ) (s : ℕ → Bool) :
    selfSimilarCantorEval ρ s = ∑' k : ℕ, if s k then (1 - ρ) * ρ ^ k else 0 := rfl

private lemma summable_selfSimilarTerm {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) :
    Summable (fun k : ℕ ↦ if s k then (1 - ρ) * ρ ^ k else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun k ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k)])
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (1 - ρ))

/-- Evaluating `selfSimilarCantorEval ρ` on the constant `false` sequence yields $0$. -/
@[simp, grind =]
theorem selfSimilarCantorEval_const_false (ρ : ℝ) :
    selfSimilarCantorEval ρ (fun _ ↦ false) = 0 := by simp [selfSimilarCantorEval_def]

/-- Evaluating `selfSimilarCantorEval ρ` on the constant `true` sequence yields $1$ for
$0 \le \rho < 1$. -/
@[simp, grind =]
theorem selfSimilarCantorEval_const_true {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    selfSimilarCantorEval ρ (fun _ ↦ true) = 1 := by
  rw [selfSimilarCantorEval_def]
  simp only [↓reduceIte, tsum_mul_left, tsum_geometric_of_lt_one hρ₀ hρ₁]
  exact mul_inv_cancel₀ (sub_pos.mpr hρ₁).ne'

/-- Every value of `selfSimilarCantorEval ρ` lies in $[0, 1]$ for $0 \le \rho < 1$. -/
theorem selfSimilarCantorEval_mem_Icc {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool) :
    selfSimilarCantorEval ρ s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun _ ↦ by split_ifs <;> positivity, ?_⟩
  rw [← selfSimilarCantorEval_const_true hρ₀ hρ₁]
  exact (summable_selfSimilarTerm hρ₀ hρ₁ s).tsum_le_tsum (fun k ↦ by
    simp only [↓reduceIte]; split_ifs <;>
      [exact le_rfl; exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k)])
    (summable_selfSimilarTerm hρ₀ hρ₁ (fun _ ↦ true))

private lemma selfSimilarCantorEval_split {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (s : ℕ → Bool)
    (m : ℕ) :
    selfSimilarCantorEval ρ s =
      (∑ i ∈ Finset.range m, if s i then (1 - ρ) * ρ ^ i else 0) +
        ρ ^ m * selfSimilarCantorEval ρ (fun k ↦ s (k + m)) := by
  rw [selfSimilarCantorEval_def, ← (summable_selfSimilarTerm hρ₀ hρ₁ s).sum_add_tsum_nat_add m]
  congr 1; rw [selfSimilarCantorEval_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by split_ifs <;> ring

private lemma abs_sub_selfSimilarCantorEval_le_of_prefix {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {s₁ s₂ : ℕ → Bool} {m : ℕ} (hp : ∀ i < m, s₁ i = s₂ i) :
    |selfSimilarCantorEval ρ s₁ - selfSimilarCantorEval ρ s₂| ≤ ρ ^ m := by
  have hsum : (∑ i ∈ Finset.range m, if s₁ i then (1 - ρ) * ρ ^ i else 0) =
      ∑ i ∈ Finset.range m, if s₂ i then (1 - ρ) * ρ ^ i else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hp i (Finset.mem_range.mp hi)]
  rw [selfSimilarCantorEval_split hρ₀ hρ₁ s₁ m, selfSimilarCantorEval_split hρ₀ hρ₁ s₂ m, hsum,
    add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hρ₀ m)]
  have h1 := selfSimilarCantorEval_mem_Icc hρ₀ hρ₁ (fun k ↦ s₁ (k + m))
  have h2 := selfSimilarCantorEval_mem_Icc hρ₀ hρ₁ (fun k ↦ s₂ (k + m))
  simpa using mul_le_mul_of_nonneg_left
    (abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩ : _ ≤ (1 : ℝ))
    (pow_nonneg hρ₀ m)

private lemma gap_le_abs_sub_selfSimilarCantorEval {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    {s₁ s₂ : ℕ → Bool} {k : ℕ} (hp : ∀ i < k, s₁ i = s₂ i) (hne : s₁ k ≠ s₂ k) :
    (1 - 2 * ρ) * ρ ^ k ≤ |selfSimilarCantorEval ρ s₁ - selfSimilarCantorEval ρ s₂| := by
  have hρ₁ : ρ < 1 := by linarith
  have hord : ∀ {a b : ℕ → Bool}, (∀ i < k, a i = b i) → a k = false → b k = true →
      (1 - 2 * ρ) * ρ ^ k ≤ selfSimilarCantorEval ρ b - selfSimilarCantorEval ρ a := by
    intro a b hab ha hb
    have hpre : (∑ i ∈ Finset.range k, if a i then (1 - ρ) * ρ ^ i else 0) =
        ∑ i ∈ Finset.range k, if b i then (1 - ρ) * ρ ^ i else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hab i (Finset.mem_range.mp hi)]
    rw [selfSimilarCantorEval_split hρ₀.le hρ₁ a (k + 1),
      selfSimilarCantorEval_split hρ₀.le hρ₁ b (k + 1), Finset.sum_range_succ,
      Finset.sum_range_succ, ha, hb, hpre]
    have hpa : ρ ^ (k + 1) * selfSimilarCantorEval ρ (fun j ↦ a (j + (k + 1))) ≤ ρ * ρ ^ k := by
      rw [pow_succ']
      simpa using mul_le_mul_of_nonneg_left
        (selfSimilarCantorEval_mem_Icc hρ₀.le hρ₁ (fun j ↦ a (j + (k + 1)))).2
        (by positivity : 0 ≤ ρ * ρ ^ k)
    have hpb : 0 ≤ ρ ^ (k + 1) * selfSimilarCantorEval ρ (fun j ↦ b (j + (k + 1))) :=
      mul_nonneg (pow_nonneg hρ₀.le (k + 1))
        (selfSimilarCantorEval_mem_Icc hρ₀.le hρ₁ (fun j ↦ b (j + (k + 1)))).1
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith
  cases h₁ : s₁ k <;> cases h₂ : s₂ k
  · exact absurd (h₁.trans h₂.symm) hne
  · rw [abs_sub_comm]; exact (hord hp h₁ h₂).trans (le_abs_self _)
  · exact (hord (fun i hi ↦ (hp i hi).symm) h₂ h₁).trans (le_abs_self _)
  · exact absurd (h₁.trans h₂.symm) hne

/-- For $0 < \rho < 1/2$, `selfSimilarCantorEval ρ` is injective. -/
theorem injective_selfSimilarCantorEval {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    Function.Injective (selfSimilarCantorEval ρ) := by
  classical
  intro s₁ s₂ heq; by_contra hne
  have hex : ∃ k : ℕ, s₁ k ≠ s₂ k := by by_contra! hall; exact hne (funext hall)
  have hgap := gap_le_abs_sub_selfSimilarCantorEval hρ₀ hρ
    (fun i hi ↦ by by_contra h; exact Nat.find_min hex hi h) (Nat.find_spec hex)
  rw [heq, sub_self, abs_zero] at hgap
  linarith [mul_pos (by linarith : 0 < 1 - 2 * ρ) (pow_pos hρ₀ (Nat.find hex))]

/-- For $0 \le \rho < 1$, `selfSimilarCantorEval ρ` is continuous on
$\mathbb{N} \to \mathrm{Bool}$. -/
theorem continuous_selfSimilarCantorEval {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Continuous (selfSimilarCantorEval ρ) :=
  continuous_tsum (fun k ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 - ρ) * ρ ^ k else 0)).comp (continuous_apply k))
    ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left (1 - ρ)) fun k s ↦ by
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs <;> [exact le_rfl; exact mul_nonneg (sub_nonneg.mpr hρ₁.le) (pow_nonneg hρ₀ k)]

/-- The binary self-similar Cantor set $K_\rho \subseteq [0, 1]$ with contraction ratio $\rho$. -/
@[expose] noncomputable def selfSimilarCantorSet (ρ : ℝ) : Set ℝ :=
  Set.range (selfSimilarCantorEval ρ)
/-- Definitional unfolding of `selfSimilarCantorSet`. -/
theorem selfSimilarCantorSet_def (ρ : ℝ) :
    selfSimilarCantorSet ρ = Set.range (selfSimilarCantorEval ρ) := rfl
/-- $0$ belongs to `selfSimilarCantorSet ρ`. -/
theorem zero_mem_selfSimilarCantorSet (ρ : ℝ) : (0 : ℝ) ∈ selfSimilarCantorSet ρ :=
  ⟨fun _ ↦ false, selfSimilarCantorEval_const_false ρ⟩
/-- $1$ belongs to `selfSimilarCantorSet ρ` for $0 \le \rho < 1$. -/
theorem one_mem_selfSimilarCantorSet {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (1 : ℝ) ∈ selfSimilarCantorSet ρ :=
  ⟨fun _ ↦ true, selfSimilarCantorEval_const_true hρ₀ hρ₁⟩
/-- For $0 \le \rho < 1$, `selfSimilarCantorSet ρ` is contained in $[0, 1]$. -/
theorem selfSimilarCantorSet_subset_Icc {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    selfSimilarCantorSet ρ ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨s, rfl⟩; exact selfSimilarCantorEval_mem_Icc hρ₀ hρ₁ s

/-- At $\rho = 1/3$, `selfSimilarCantorSet (1 / 3)` coincides with the ternary `cantorSet`. -/
theorem selfSimilarCantorSet_one_third : selfSimilarCantorSet (1 / 3) = cantorSet := by
  have heval : ∀ s : ℕ → Bool,
      selfSimilarCantorEval (1 / 3) s = (cantorSetEquivNatToBool.symm s : ℝ) := fun s ↦ by
    change (∑' k : ℕ, if s k then (1 - (1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ k else 0) =
      Real.ofDigits (b := 3) (fun k ↦ cond (s k) (2 : Fin 3) 0)
    rw [Real.ofDigits]; refine tsum_congr fun k ↦ ?_
    cases h : s k
    · simp [h, Real.ofDigitsTerm]
    · simp only [h, ↓reduceIte, Bool.cond_true, Real.ofDigitsTerm, Fin.isValue, Nat.cast_ofNat,
        one_div, inv_pow]
      change (1 - (3 : ℝ)⁻¹) * ((3 : ℝ) ^ k)⁻¹ = (2 : ℝ) * ((3 : ℝ) ^ (k + 1))⁻¹
      rw [pow_succ']; ring
  ext x; rw [selfSimilarCantorSet_def, Set.mem_range]
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ heval s ▸ (cantorSetEquivNatToBool.symm s).property,
    fun hx ↦ ⟨cantorSetEquivNatToBool ⟨x, hx⟩, by rw [heval]; simp⟩⟩

/-- The uniform self-similar probability measure on `selfSimilarCantorSet ρ`, defined as the
pushforward of `MeasureTheory.cantorUniformMeasure` along `selfSimilarCantorEval ρ`. -/
@[expose] noncomputable def selfSimilarCantorMeasure (ρ : ℝ) : Measure ℝ :=
  MeasureTheory.cantorUniformMeasure.map (selfSimilarCantorEval ρ)
/-- Definitional unfolding of `selfSimilarCantorMeasure`. -/
theorem selfSimilarCantorMeasure_def (ρ : ℝ) :
    selfSimilarCantorMeasure ρ = MeasureTheory.cantorUniformMeasure.map (selfSimilarCantorEval ρ) :=
  rfl

/-- For $0 \le \rho < 1$, `selfSimilarCantorMeasure ρ` is a probability measure. -/
theorem isProbabilityMeasure_selfSimilarCantorMeasure {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsProbabilityMeasure (selfSimilarCantorMeasure ρ) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_selfSimilarCantorEval hρ₀ hρ₁).measurable.aemeasurable).mpr inferInstance

private lemma exists_pow_le_and_lt_pow {ρ r : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hr₀ : 0 < r) (hr₁ : r < 1) : ∃ m : ℕ, ρ ^ (m + 1) ≤ r ∧ r < ρ ^ m := by
  classical
  have hex : ∃ k : ℕ, ρ ^ k ≤ r :=
    let ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).eventually
      (gt_mem_nhds hr₀)).exists; ⟨k, hk.le⟩
  set n := Nat.find hex with hn_eq; have hn : ρ ^ n ≤ r := Nat.find_spec hex
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) fun h0 ↦ by
    rw [h0, pow_zero] at hn; linarith
  exact ⟨m, by rwa [hm] at hn, not_le.mp (Nat.find_min hex (by rw [← hn_eq, hm]; omega))⟩

/-- For $0 < \rho < 1/2$, `selfSimilarCantorMeasure ρ` is Ahlfors
$(\dim(K_\rho), 1/2, 2 / (1 - 2\rho)^{\dim(K_\rho)})$-regular on `selfSimilarCantorSet ρ`
up to scale $1$. -/
theorem isAhlforsRegularUpTo_selfSimilarCantorMeasure {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    IsAhlforsRegularUpTo (selfSimilarCantorMeasure ρ) (selfSimilarCantorDim ρ) (1 / 2)
      (2 / (1 - 2 * ρ) ^ selfSimilarCantorDim ρ) 1 (selfSimilarCantorSet ρ) := by
  have hρ₁ : ρ < 1 := by linarith
  have hdim_pos := selfSimilarCantorDim_pos hρ₀ hρ
  have h12ρ : 0 < 1 - 2 * ρ := by linarith
  have hcont := continuous_selfSimilarCantorEval hρ₀.le hρ₁
  refine ⟨hdim_pos.le, by norm_num, by positivity, zero_lt_one, fun x hx r hr hr1 ↦ ?_⟩
  have hr_lt1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (ENNReal.ofReal_one ▸ hr1)
  obtain ⟨s, rfl⟩ := hx
  have hcyl : ∀ m : ℕ, MeasureTheory.cantorUniformMeasure
      (PiNat.wordCylinder (List.ofFn fun i : Fin m ↦ s i.val)) = ((2 : ℝ≥0∞) ^ m)⁻¹ := fun m ↦ by
    rw [MeasureTheory.cantorUniformMeasure_wordCylinder, List.length_ofFn, ENNReal.inv_pow]
  have hmem : ∀ m t, t ∈ PiNat.wordCylinder (List.ofFn fun i : Fin m ↦ s i.val) ↔
      ∀ i < m, t i = s i := fun m t ↦ by
    rw [PiNat.mem_wordCylinder_iff]; simp only [List.length_ofFn, List.getElem_ofFn]
  have hinter : selfSimilarCantorMeasure ρ
        (selfSimilarCantorSet ρ ∩ Metric.closedBall (selfSimilarCantorEval ρ s) r) =
      MeasureTheory.cantorUniformMeasure
        ((selfSimilarCantorEval ρ) ⁻¹' Metric.closedBall (selfSimilarCantorEval ρ s) r) := by
    rw [selfSimilarCantorMeasure_def, selfSimilarCantorSet_def, Measure.map_apply hcont.measurable
      ((isCompact_range hcont).isClosed.measurableSet.inter measurableSet_closedBall),
      Set.preimage_inter]
    congr 1; ext t; simp
  rw [hinter]; constructor
  · obtain ⟨m, hle, hlt⟩ := exists_pow_le_and_lt_pow hρ₀ hρ₁ hr hr_lt1
    have hsub : PiNat.wordCylinder (List.ofFn fun i : Fin (m + 1) ↦ s i.val) ⊆
        (selfSimilarCantorEval ρ) ⁻¹' Metric.closedBall (selfSimilarCantorEval ρ s) r :=
      fun t ht ↦ by
        rw [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
        exact (abs_sub_selfSimilarCantorEval_le_of_prefix hρ₀.le hρ₁
          ((hmem (m + 1) t).mp ht)).trans hle
    refine le_trans ?_ ((hcyl (m + 1)).symm.trans_le (measure_mono hsub))
    have hrpow : r ^ selfSimilarCantorDim ρ ≤ ((2 : ℝ) ^ m)⁻¹ :=
      pow_rpow_selfSimilarCantorDim hρ₀ hρ m ▸ Real.rpow_le_rpow hr.le hlt.le hdim_pos.le
    refine (ENNReal.ofReal_le_ofReal (q := ((2 : ℝ) ^ (m + 1))⁻¹)
      (by rw [pow_succ', mul_inv]; linarith)).trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  · have halg : (2 / (1 - 2 * ρ) ^ selfSimilarCantorDim ρ) * r ^ selfSimilarCantorDim ρ =
        2 * (r ^ selfSimilarCantorDim ρ / (1 - 2 * ρ) ^ selfSimilarCantorDim ρ) := by ring
    by_cases hgap_r : r < 1 - 2 * ρ
    · obtain ⟨m, hle, hlt⟩ :=
        exists_pow_le_and_lt_pow hρ₀ hρ₁ (div_pos hr h12ρ) ((div_lt_one h12ρ).mpr hgap_r)
      have hsub : (selfSimilarCantorEval ρ) ⁻¹' Metric.closedBall (selfSimilarCantorEval ρ s) r ⊆
          PiNat.wordCylinder (List.ofFn fun i : Fin m ↦ s i.val) := fun t ht ↦ by
        rw [hmem m t]; by_contra hnot; push Not at hnot; classical
        have ⟨hk_lt, hk_ne⟩ := Nat.find_spec hnot
        have hsep := gap_le_abs_sub_selfSimilarCantorEval hρ₀ hρ
          (fun i hik ↦ by by_contra h'; exact Nat.find_min hnot hik ⟨hik.trans hk_lt, h'⟩) hk_ne
        have hpow_le : ρ ^ m ≤ ρ ^ Nat.find hnot := pow_le_pow_of_le_one hρ₀.le hρ₁.le hk_lt.le
        have hdist : |selfSimilarCantorEval ρ t - selfSimilarCantorEval ρ s| ≤ r := by
          simpa [Real.dist_eq] using Metric.mem_closedBall.mp ht
        have hr_lt : r < (1 - 2 * ρ) * ρ ^ m :=
          ((div_lt_iff₀ h12ρ).mp hlt).trans_eq (mul_comm _ _)
        nlinarith
      refine (measure_mono hsub).trans ((hcyl m).trans_le ?_)
      have hrpow : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ (r / (1 - 2 * ρ)) ^ selfSimilarCantorDim ρ :=
        pow_rpow_selfSimilarCantorDim hρ₀ hρ (m + 1) ▸
          Real.rpow_le_rpow (by positivity) hle hdim_pos.le
      rw [pow_succ', mul_inv, Real.div_rpow hr.le h12ρ.le] at hrpow
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
        ← ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · push Not at hgap_r
      have h1_le : (1 : ℝ) ≤ (r / (1 - 2 * ρ)) ^ selfSimilarCantorDim ρ :=
        Real.one_le_rpow ((one_le_div h12ρ).mpr hgap_r) hdim_pos.le
      rw [Real.div_rpow hr.le h12ρ.le] at h1_le
      have := isProbabilityMeasure_selfSimilarCantorMeasure hρ₀.le hρ₁
      exact ((measure_mono (Set.subset_univ _)).trans_eq (by simp)).trans
        (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))

/-- Exact Hausdorff dimension of `selfSimilarCantorSet ρ` for $0 < \rho < 1/2$:
$\dim_{\mathrm{H}}(K_\rho) = \log 2 / \log(\rho^{-1})$. -/
theorem dimH_selfSimilarCantorSet {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) :
    dimH (selfSimilarCantorSet ρ) = ENNReal.ofReal (selfSimilarCantorDim ρ) := by
  have := isProbabilityMeasure_selfSimilarCantorMeasure hρ₀.le (by linarith)
  exact (isAhlforsRegularUpTo_selfSimilarCantorMeasure hρ₀ hρ).dimH_eq
    ⟨0, zero_mem_selfSimilarCantorSet ρ⟩ (measure_ne_top _ _)

/-- Exact Hausdorff dimension of the product $K_\rho \times \mathbb{R}^d$ in
$\mathbb{R} \times \mathbb{R}^d$ for $0 < \rho < 1/2$ and any $d \in \mathbb{N}$:
$\dim_{\mathrm{H}}(K_\rho \times \mathbb{R}^d) = d + \log 2 / \log(\rho^{-1})$. -/
theorem dimH_selfSimilarCantorSet_prod_univ {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) (d : ℕ) :
    dimH (selfSimilarCantorSet ρ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) =
      ENNReal.ofReal ((d : ℝ) + selfSimilarCantorDim ρ) := by
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}
  have := isProbabilityMeasure_selfSimilarCantorMeasure hρ₀.le (by linarith)
  have hQ_fin : (volume : Measure (EuclideanSpace ℝ (Fin d))) Q ≠ ⊤ := by
    have hsub : Q ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by simp : (∑ _ : Fin d, (1 : ℝ)) = d))
      rw [Real.norm_of_nonneg (hy i).1]; nlinarith [(hy i).1, (hy i).2]
    exact ((measure_mono hsub).trans_lt (ProperSpace.isCompact_closedBall 0 _).measure_lt_top).ne
  have hdimQ : dimH (selfSimilarCantorSet ρ ×ˢ Q) =
      ENNReal.ofReal ((d : ℝ) + selfSimilarCantorDim ρ) := by
    rw [((isAhlforsRegularUpTo_selfSimilarCantorMeasure hρ₀ hρ).prod
      (MeasureTheory.isAhlforsRegularUpTo_volume_euclideanUnitCube d)).dimH_eq
      (Set.Nonempty.prod ⟨0, zero_mem_selfSimilarCantorSet ρ⟩ ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩)
      (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (measure_ne_top _ _) hQ_fin), add_comm]
  let shift (z : Fin d → ℤ) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1, p.2 + (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (z i : ℝ)))
  have hunion : (selfSimilarCantorSet ρ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) =
      ⋃ z : Fin d → ℤ, shift z '' (selfSimilarCantorSet ρ ×ˢ Q) := by
    ext ⟨x, y⟩; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun hx ↦ ⟨fun i ↦ ⌊y i⌋,
      (x, y - (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (⌊y i⌋ : ℝ))),
      ⟨hx, fun i ↦ ⟨sub_nonneg.mpr (Int.floor_le _),
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩⟩,
      Prod.ext rfl (by simp [shift])⟩, fun ⟨_, ⟨x', _⟩, ⟨hx', _⟩, hEq⟩ ↦ by
        have h1 : x' = x := congrArg Prod.fst hEq; exact h1 ▸ hx'⟩
  rw [hunion, dimH_iUnion]
  have hpiece : ∀ z : Fin d → ℤ, dimH (shift z '' (selfSimilarCantorSet ρ ×ˢ Q)) =
      ENNReal.ofReal ((d : ℝ) + selfSimilarCantorDim ρ) := fun z ↦ by
    rw [(Isometry.prodMap isometry_id (isometry_add_right _)).dimH_image, hdimQ]
  simp_rw [hpiece]; exact ciSup_const

end SelfSimilarCantor

/-! ### Smooth Unit Bump and Stretched Cantor Coding -/

section SmoothBumpAndStretchedCantor

private noncomputable def rawBump (u : ℝ) : ℝ := expNegInvGlue u * expNegInvGlue (1 - u)
private lemma contDiff_rawBump {n : ℕ∞} : ContDiff ℝ n rawBump :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
private lemma rawBump_nonneg (u : ℝ) : 0 ≤ rawBump u :=
  mul_nonneg (expNegInvGlue.nonneg u) (expNegInvGlue.nonneg (1 - u))
private lemma rawBump_pos_iff {u : ℝ} : 0 < rawBump u ↔ u ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ⟨not_le.mp (mt expNegInvGlue.zero_of_nonpos fun hz ↦ by simp [rawBump, hz] at h),
    sub_pos.mp (not_le.mp (mt expNegInvGlue.zero_of_nonpos fun hz ↦ by simp [rawBump, hz] at h))⟩,
    fun ⟨h0, h1⟩ ↦ mul_pos (expNegInvGlue.pos_of_pos h0)
      (expNegInvGlue.pos_of_pos (sub_pos.mpr h1))⟩
private lemma rawBump_integral_pos : 0 < ∫ u in (0 : ℝ)..1, rawBump u :=
  intervalIntegral.integral_pos zero_lt_one (contDiff_rawBump (n := 0)).continuous.continuousOn
    (fun u _ ↦ rawBump_nonneg u) ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      rawBump_pos_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private noncomputable def unitBump (u : ℝ) : ℝ := rawBump u / ∫ t in (0 : ℝ)..1, rawBump t
private lemma contDiff_unitBump {n : ℕ∞} : ContDiff ℝ n unitBump := contDiff_rawBump.div_const _
private lemma unitBump_nonneg (u : ℝ) : 0 ≤ unitBump u :=
  div_nonneg (rawBump_nonneg u) rawBump_integral_pos.le
private lemma unitBump_pos_iff {u : ℝ} : 0 < unitBump u ↔ u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitBump, div_pos_iff_of_pos_right rawBump_integral_pos, rawBump_pos_iff]
private lemma unitBump_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Set.Ioo (0 : ℝ) 1) : unitBump u = 0 :=
  ((unitBump_nonneg u).eq_or_lt.resolve_right fun h ↦ hu (unitBump_pos_iff.mp h)).symm
private lemma integral_unitBump : ∫ u in (0 : ℝ)..1, unitBump u = 1 := by
  simp only [unitBump, intervalIntegral.integral_div]; exact div_self rawBump_integral_pos.ne'

private lemma iteratedDeriv_unitBump_eq_zero_of_notMem (k : ℕ) {u : ℝ}
    (hu : u ∉ Set.Ioo (0 : ℝ) 1) : iteratedDeriv k unitBump u = 0 := by
  have hclosed : IsClosed {x : ℝ | iteratedDeriv k unitBump x = 0} :=
    isClosed_eq ((contDiff_unitBump (n := k)).continuous_iteratedDeriv k le_rfl) continuous_const
  refine (hclosed.closure_subset_iff (s := Set.Iio (0 : ℝ) ∪ Set.Ioi (1 : ℝ))).mpr
    (fun x hx ↦ ?_) (by
      rw [closure_union, closure_Iio, closure_Ioi]
      exact (le_or_gt u 0).elim Or.inl fun h ↦ Or.inr (not_lt.mp fun h1 ↦ hu ⟨h, h1⟩))
  have hEq : unitBump =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := hx.elim
    (fun hx ↦ Filter.mem_of_superset (Iio_mem_nhds hx) fun y hy ↦
      unitBump_eq_zero_of_notMem fun h ↦ lt_asymm hy h.1)
    (fun hx ↦ Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy ↦
      unitBump_eq_zero_of_notMem fun h ↦ lt_asymm hy h.2)
  change iteratedDeriv k unitBump x = 0; rw [hEq.iteratedDeriv_eq k]; cases k <;> simp

private lemma exists_bound_iteratedDeriv_unitBump (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |iteratedDeriv k unitBump u| ≤ M := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    ((contDiff_unitBump (n := k)).continuous_iteratedDeriv k le_rfl).abs.continuousOn
  refine ⟨|iteratedDeriv k unitBump x₀|, abs_nonneg _, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · exact hx₀ hu
  · simp [iteratedDeriv_unitBump_eq_zero_of_notMem k (fun h ↦ hu (Set.Ioo_subset_Icc_self h))]

private noncomputable def stretchedCoord (k : ℕ) (s : ℕ → Bool) : ℝ :=
  (∑ i ∈ Finset.range k, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) +
    (if s k then ((2 : ℝ) ^ k)⁻¹ else 0)
private lemma sum_inv_two_pow_succ (k : ℕ) :
    (∑ i ∈ Finset.range k, ((2 : ℝ) ^ (i + 1))⁻¹) + ((2 : ℝ) ^ k)⁻¹ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc,
      show ((2 : ℝ) ^ (k + 1))⁻¹ + ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ by rw [pow_succ]; ring,
      ih]
private lemma sum_tail_inv_two_pow {m k : ℕ} (hgt : m < k) :
    (∑ i ∈ Finset.Ico (m + 1) k, ((2 : ℝ) ^ (i + 1))⁻¹) + ((2 : ℝ) ^ k)⁻¹ =
      ((2 : ℝ) ^ (m + 1))⁻¹ := by
  have hk1 := sum_inv_two_pow_succ k; have hm1 := sum_inv_two_pow_succ (m + 1)
  rw [← Finset.sum_range_add_sum_Ico _ hgt] at hk1; linarith
private lemma sum_stretched_prefix_eq {s₁ s₂ : ℕ → Bool} {k : ℕ} (h : ∀ i < k, s₁ i = s₂ i) :
    (∑ i ∈ Finset.range k, if s₁ i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) =
      ∑ i ∈ Finset.range k, if s₂ i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0 :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]
private lemma stretchedCoord_nonneg (k : ℕ) (s : ℕ → Bool) : 0 ≤ stretchedCoord k s :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (by split_ifs <;> positivity)
private lemma stretchedCoord_le_one (k : ℕ) (s : ℕ → Bool) : stretchedCoord k s ≤ 1 := by
  rw [← sum_inv_two_pow_succ k]
  exact add_le_add (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    (by split_ifs <;> [exact le_rfl; positivity])
private lemma summable_inv_sq_succ : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
private noncomputable def stretchedLength : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹
private lemma one_le_stretchedLength : 1 ≤ stretchedLength := by
  simpa [stretchedLength] using summable_inv_sq_succ.le_tsum 0 (fun _ _ ↦ by positivity)
private noncomputable def stretchedCantorEval (s : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, stretchedCoord k s / ((k + 1 : ℝ) ^ 2)
private lemma summable_stretchedCantorTerm (s : ℕ → Bool) :
    Summable (fun k : ℕ ↦ stretchedCoord k s / ((k + 1 : ℝ) ^ 2)) :=
  Summable.of_nonneg_of_le (fun k ↦ div_nonneg (stretchedCoord_nonneg k s) (by positivity))
    (fun k ↦ by rw [div_eq_mul_inv]; simpa using
      mul_le_mul_of_nonneg_right (stretchedCoord_le_one k s) (by positivity))
    summable_inv_sq_succ
private lemma stretchedCantorEval_const_false : stretchedCantorEval (fun _ ↦ false) = 0 := by
  simp [stretchedCantorEval, stretchedCoord]
private lemma stretchedCantorEval_const_true :
    stretchedCantorEval (fun _ ↦ true) = stretchedLength := by
  have h1 : ∀ k, stretchedCoord k (fun _ ↦ true) = 1 := fun k ↦ by
    simpa [stretchedCoord] using sum_inv_two_pow_succ k
  simp [stretchedCantorEval, h1, stretchedLength, one_div]
private lemma stretchedCantorEval_mem_Icc (s : ℕ → Bool) :
    stretchedCantorEval s ∈ Set.Icc 0 stretchedLength := by
  refine ⟨tsum_nonneg fun k ↦ div_nonneg (stretchedCoord_nonneg k s) (by positivity), ?_⟩
  rw [← stretchedCantorEval_const_true]
  exact (summable_stretchedCantorTerm s).tsum_le_tsum (fun k ↦ div_le_div_of_nonneg_right
    ((by simpa [stretchedCoord] using sum_inv_two_pow_succ k : stretchedCoord k (fun _ ↦ true) = 1)
      ▸ stretchedCoord_le_one k s) (by positivity)) (summable_stretchedCantorTerm (fun _ ↦ true))

private def lexLE (s₁ s₂ : ℕ → Bool) : Prop :=
  s₁ = s₂ ∨ ∃ m : ℕ, (∀ i < m, s₁ i = s₂ i) ∧ s₁ m = false ∧ s₂ m = true
private lemma lexLE_of_tail {s₁ s₂ : ℕ → Bool} {m : ℕ} (hpre : ∀ i < m, s₁ i = s₂ i)
    (htail : (∀ k, m ≤ k → s₁ k = false) ∨ (∀ k, m ≤ k → s₂ k = true)) : lexLE s₁ s₂ := by
  classical
  by_cases heq : s₁ = s₂
  · exact Or.inl heq
  · right; have hex : ∃ k, s₁ k ≠ s₂ k := by by_contra! h; exact heq (funext h)
    set k := Nat.find hex; have hk := Nat.find_spec hex
    have hmk : m ≤ k := not_lt.mp fun hlt ↦ hk (hpre k hlt)
    refine ⟨k, fun i hi ↦ by by_contra h; exact Nat.find_min hex hi h, ?_⟩
    rcases htail with hf | ht
    · have h1 := hf k hmk
      exact ⟨h1, by cases h : s₂ k <;> [exact absurd (h1.trans h.symm) hk; rfl]⟩
    · have h2 := ht k hmk
      exact ⟨by cases h : s₁ k <;> [rfl; exact absurd (h.trans h2.symm) hk], h2⟩

private lemma sum_stretched_split (s : ℕ → Bool) {m k : ℕ} (hgt : m < k) :
    (∑ i ∈ Finset.range k, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) =
      (∑ i ∈ Finset.range m, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) +
        (if s m then ((2 : ℝ) ^ (m + 1))⁻¹ else 0) +
        ∑ i ∈ Finset.Ico (m + 1) k, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0 := by
  rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ hgt]

private lemma stretchedCoord_le_of_first_diff {s₁ s₂ : ℕ → Bool} {m : ℕ}
    (hp : ∀ i < m, s₁ i = s₂ i) (h1 : s₁ m = false) (h2 : s₂ m = true) (k : ℕ) :
    stretchedCoord k s₁ ≤ stretchedCoord k s₂ := by
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · rw [stretchedCoord, stretchedCoord,
      sum_stretched_prefix_eq fun i hi ↦ hp i (hi.trans hlt), hp k hlt]
  · rw [stretchedCoord, stretchedCoord, sum_stretched_prefix_eq hp, h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ by positivity]
  · have htail₁ : (∑ i ∈ Finset.Ico (m + 1) k, if s₁ i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) +
        (if s₁ k then ((2 : ℝ) ^ k)⁻¹ else 0) ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by
      rw [← sum_tail_inv_two_pow hgt]
      exact add_le_add (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; positivity])
        (by split_ifs <;> [exact le_rfl; positivity])
    have htail₂ : 0 ≤ (∑ i ∈ Finset.Ico (m + 1) k, if s₂ i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) +
        (if s₂ k then ((2 : ℝ) ^ k)⁻¹ else 0) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        (by split_ifs <;> positivity)
    rw [stretchedCoord, stretchedCoord, sum_stretched_split s₁ hgt, sum_stretched_split s₂ hgt,
      sum_stretched_prefix_eq hp, h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith

private lemma stretchedCantorEval_lt_of_first_diff {s₁ s₂ : ℕ → Bool} {m : ℕ}
    (hp : ∀ i < m, s₁ i = s₂ i) (h1 : s₁ m = false) (h2 : s₂ m = true) :
    stretchedCantorEval s₁ < stretchedCantorEval s₂ := by
  have hlt_m : stretchedCoord m s₁ / ((m + 1 : ℝ) ^ 2) <
      stretchedCoord m s₂ / ((m + 1 : ℝ) ^ 2) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    rw [stretchedCoord, stretchedCoord, sum_stretched_prefix_eq hp, h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    linarith [show (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ by positivity]
  exact (summable_stretchedCantorTerm s₁).tsum_lt_tsum (i := m)
    (fun k ↦ div_le_div_of_nonneg_right
      (stretchedCoord_le_of_first_diff hp h1 h2 k) (by positivity))
    hlt_m (summable_stretchedCantorTerm s₂)

private lemma stretchedCantorEval_le_iff_lexLE {s₁ s₂ : ℕ → Bool} :
    stretchedCantorEval s₁ ≤ stretchedCantorEval s₂ ↔ lexLE s₁ s₂ := by
  constructor
  · intro h; classical
    by_cases heq : s₁ = s₂
    · exact Or.inl heq
    · have hex : ∃ k, s₁ k ≠ s₂ k := by by_contra! hall; exact heq (funext hall)
      set k := Nat.find hex; have hk := Nat.find_spec hex
      have hmin : ∀ i < k, s₁ i = s₂ i := fun i hi ↦ by by_contra h'; exact Nat.find_min hex hi h'
      cases h1 : s₁ k <;> cases h2 : s₂ k
      · exact absurd (h1.trans h2.symm) hk
      · exact Or.inr ⟨k, hmin, h1, h2⟩
      · exact absurd (stretchedCantorEval_lt_of_first_diff (fun i hi ↦ (hmin i hi).symm) h2 h1)
          (not_lt_of_ge h)
      · exact absurd (h1.trans h2.symm) hk
  · rintro (rfl | ⟨m, hp, h1, h2⟩)
    · exact le_rfl
    · exact (stretchedCantorEval_lt_of_first_diff hp h1 h2).le

private lemma stretchedCantorEval_injective : Function.Injective stretchedCantorEval :=
  fun _ _ heq ↦ (stretchedCantorEval_le_iff_lexLE.mp heq.le).resolve_right
    fun ⟨_, hp, h1, h2⟩ ↦ (stretchedCantorEval_lt_of_first_diff hp h1 h2).ne heq

private def extendAfter {m : ℕ} (v : Fin m → Bool) (b₀ b₁ : Bool) : ℕ → Bool :=
  fun k ↦ if h : k < m then v ⟨k, h⟩ else if k = m then b₀ else b₁
private lemma extendAfter_lt {m : ℕ} (v : Fin m → Bool) (b₀ b₁ : Bool) {k : ℕ} (hk : k < m) :
    extendAfter v b₀ b₁ k = v ⟨k, hk⟩ := by simp [extendAfter, hk]
private lemma extendAfter_eq {m : ℕ} (v : Fin m → Bool) (b₀ b₁ : Bool) :
    extendAfter v b₀ b₁ m = b₀ := by simp [extendAfter]
private lemma extendAfter_gt {m : ℕ} (v : Fin m → Bool) (b₀ b₁ : Bool) {k : ℕ} (hk : m < k) :
    extendAfter v b₀ b₁ k = b₁ := by simp [extendAfter, not_lt_of_gt hk, hk.ne']
private lemma sum_stretched_extendAfter_eq {m k : ℕ} (v : Fin m → Bool) (b₀ b₁ c₀ c₁ : Bool)
    (h : k ≤ m) :
    (∑ i ∈ Finset.range k, if extendAfter v b₀ b₁ i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) =
      ∑ i ∈ Finset.range k, if extendAfter v c₀ c₁ i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0 :=
  sum_stretched_prefix_eq fun i hi ↦ by
    rw [extendAfter_lt _ _ _ (hi.trans_le h), extendAfter_lt _ _ _ (hi.trans_le h)]
private noncomputable def gapWidth (m : ℕ) : ℝ := ((2 : ℝ) ^ m)⁻¹ / ((m + 1 : ℝ) ^ 2)
private lemma gapWidth_pos (m : ℕ) : 0 < gapWidth m := by unfold gapWidth; positivity
private noncomputable def gapLeft {m : ℕ} (v : Fin m → Bool) : ℝ :=
  stretchedCantorEval (extendAfter v false true)
private noncomputable def gapRight {m : ℕ} (v : Fin m → Bool) : ℝ :=
  stretchedCantorEval (extendAfter v true false)

private lemma gapRight_eq_gapLeft_add_gapWidth {m : ℕ} (v : Fin m → Bool) :
    gapRight v = gapLeft v + gapWidth m := by
  have hdiff : ∀ k : ℕ,
      stretchedCoord k (extendAfter v true false) - stretchedCoord k (extendAfter v false true) =
        if k = m then ((2 : ℝ) ^ m)⁻¹ else 0 := fun k ↦ by
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · rw [stretchedCoord, stretchedCoord, sum_stretched_extendAfter_eq v true false false true
        hlt.le, extendAfter_lt _ _ _ hlt, extendAfter_lt _ _ _ hlt, sub_self]; simp [hlt.ne]
    · rw [stretchedCoord, stretchedCoord, sum_stretched_extendAfter_eq v true false false true
        le_rfl, extendAfter_eq, extendAfter_eq]; simp
    · have hico : ∀ b₀ b₁ : Bool,
          (∑ i ∈ Finset.Ico (m + 1) k,
            if extendAfter v b₀ b₁ i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) =
          ∑ i ∈ Finset.Ico (m + 1) k, if b₁ then ((2 : ℝ) ^ (i + 1))⁻¹ else 0 := fun b₀ b₁ ↦
        Finset.sum_congr rfl fun i hi ↦ by
          rw [extendAfter_gt _ _ _ (Nat.lt_of_succ_le (Finset.mem_Ico.mp hi).1)]
      rw [stretchedCoord, stretchedCoord, sum_stretched_split _ hgt, sum_stretched_split _ hgt,
        sum_stretched_extendAfter_eq v true false false true le_rfl, extendAfter_eq, extendAfter_eq,
        hico, hico, extendAfter_gt _ _ _ hgt, extendAfter_gt _ _ _ hgt]
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, hgt.ne']
      linarith [sum_tail_inv_two_pow hgt]
  have hsub : gapRight v - gapLeft v = gapWidth m := by
    rw [gapRight, gapLeft, stretchedCantorEval, stretchedCantorEval,
      ← (summable_stretchedCantorTerm _).tsum_sub (summable_stretchedCantorTerm _)]
    have hterm : (fun k : ℕ ↦ stretchedCoord k (extendAfter v true false) / ((k + 1 : ℝ) ^ 2) -
        stretchedCoord k (extendAfter v false true) / ((k + 1 : ℝ) ^ 2)) =
        fun k ↦ if k = m then gapWidth m else 0 := funext fun k ↦ by
      rw [← sub_div, hdiff k]; split_ifs with h <;> [subst h; simp]; rfl
    rw [hterm, tsum_ite_eq]
  linarith

private lemma lexLE_gapLeft_or_gapRight_lexLE {m : ℕ} (v : Fin m → Bool) (s : ℕ → Bool) :
    lexLE s (extendAfter v false true) ∨ lexLE (extendAfter v true false) s := by
  classical
  by_cases hp : ∀ i : Fin m, s i.val = v i
  · cases hs : s m
    · exact Or.inl <| lexLE_of_tail (m := m + 1) (fun i hi ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
        · rw [extendAfter_lt _ _ _ him]; exact hp ⟨i, him⟩
        · rw [extendAfter_eq, hs]) (Or.inr fun k hk ↦ extendAfter_gt _ _ _ hk)
    · exact Or.inr <| lexLE_of_tail (m := m + 1) (fun i hi ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
        · rw [extendAfter_lt _ _ _ him]; exact (hp ⟨i, him⟩).symm
        · rw [extendAfter_eq, hs]) (Or.inl fun k hk ↦ extendAfter_gt _ _ _ hk)
  · push Not at hp
    have hex : ∃ j : ℕ, ∃ hj : j < m, s j ≠ v ⟨j, hj⟩ := let ⟨i, hi⟩ := hp; ⟨i.val, i.isLt, hi⟩
    set j := Nat.find hex; obtain ⟨hj, hjne⟩ := Nat.find_spec hex
    have hmin : ∀ i < j, ∀ hi : i < m, s i = v ⟨i, hi⟩ := fun i hij hi ↦ by
      by_contra h; exact Nat.find_min hex hij ⟨hi, h⟩
    cases hsj : s j <;> cases hvj : v ⟨j, hj⟩
    · exact absurd (hsj.trans hvj.symm) hjne
    · exact Or.inl <| Or.inr ⟨j, fun i hi ↦ by
        rw [extendAfter_lt _ _ _ (hi.trans hj)]; exact hmin i hi (hi.trans hj),
        hsj, by rw [extendAfter_lt _ _ _ hj, hvj]⟩
    · exact Or.inr <| Or.inr ⟨j, fun i hi ↦ by
        rw [extendAfter_lt _ _ _ (hi.trans hj)]; exact (hmin i hi (hi.trans hj)).symm,
        by rw [extendAfter_lt _ _ _ hj, hvj], hsj⟩
    · exact absurd (hsj.trans hvj.symm) hjne

private lemma stretchedCantorEval_notMem_gap (s : ℕ → Bool) {m : ℕ} (v : Fin m → Bool) :
    stretchedCantorEval s ∉ Set.Ioo (gapLeft v) (gapRight v) := by
  rintro ⟨hgt, hlt⟩; unfold gapLeft at hgt; unfold gapRight at hlt
  rcases lexLE_gapLeft_or_gapRight_lexLE v s with h | h <;>
    linarith [stretchedCantorEval_le_iff_lexLE.mpr h]

private lemma gap_disjoint_of_ne {m₁ m₂ : ℕ} {v₁ : Fin m₁ → Bool} {v₂ : Fin m₂ → Bool}
    (hne : (⟨m₁, v₁⟩ : Σ m, Fin m → Bool) ≠ ⟨m₂, v₂⟩) :
    gapRight v₁ ≤ gapLeft v₂ ∨ gapRight v₂ ≤ gapLeft v₁ := by
  by_contra! h
  have h1 : gapLeft v₂ ≤ gapLeft v₁ :=
    not_lt.mp fun hlt ↦ stretchedCantorEval_notMem_gap _ v₁ ⟨hlt, h.1⟩
  have h2 : gapLeft v₁ ≤ gapLeft v₂ :=
    not_lt.mp fun hlt ↦ stretchedCantorEval_notMem_gap _ v₂ ⟨hlt, h.2⟩
  have hext : extendAfter v₁ false true = extendAfter v₂ false true :=
    stretchedCantorEval_injective (le_antisymm h2 h1)
  have hm : m₁ = m₂ := by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have := congrFun hext m₂; rw [extendAfter_gt _ _ _ hlt, extendAfter_eq] at this; cases this
    · rfl
    · have := congrFun hext m₁; rw [extendAfter_eq, extendAfter_gt _ _ _ hgt] at this; cases this
  subst hm
  refine hne (congrArg (Sigma.mk m₁) (funext fun i ↦ ?_))
  have := congrFun hext i.val
  rwa [extendAfter_lt _ _ _ i.isLt, extendAfter_lt _ _ _ i.isLt] at this

private lemma continuous_stretchedCantorEval : Continuous stretchedCantorEval :=
  continuous_tsum (fun k ↦ ((continuous_finsetSum _ fun i _ ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then ((2 : ℝ) ^ (i + 1))⁻¹ else 0)).comp (continuous_apply i)).add
    ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then ((2 : ℝ) ^ k)⁻¹ else 0)).comp
      (continuous_apply k))).div_const _)
    summable_inv_sq_succ fun k s ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (stretchedCoord_nonneg k s) (by positivity)),
        div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right (stretchedCoord_le_one k s) (by positivity)

private lemma mem_range_stretchedCantorEval_iff {t : ℝ} :
    t ∈ Set.range stretchedCantorEval ↔
      t ∈ Set.Icc 0 stretchedLength ∧
        ∀ (m : ℕ) (v : Fin m → Bool), t ∉ Set.Ioo (gapLeft v) (gapRight v) := by
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ ⟨stretchedCantorEval_mem_Icc s,
    fun _ v ↦ stretchedCantorEval_notMem_gap s v⟩, fun ⟨htI, hnotgap⟩ ↦ ?_⟩
  by_contra hnot
  have hK : IsCompact (Set.range stretchedCantorEval) :=
    isCompact_range continuous_stretchedCantorEval
  obtain ⟨xL, ⟨⟨sL, rfl⟩, hxL⟩, hmax⟩ := (hK.inter_right isClosed_Iic).exists_isMaxOn
    ⟨0, ⟨fun _ ↦ false, stretchedCantorEval_const_false⟩, htI.1⟩ continuousOn_id
  obtain ⟨xR, ⟨⟨sR, rfl⟩, hxR⟩, hmin⟩ := (hK.inter_right isClosed_Ici).exists_isMinOn
    ⟨stretchedLength, ⟨fun _ ↦ true, stretchedCantorEval_const_true⟩, htI.2⟩ continuousOn_id
  have hltL : stretchedCantorEval sL < t := lt_of_le_of_ne hxL fun h ↦ hnot ⟨sL, h⟩
  have hltR : t < stretchedCantorEval sR := lt_of_le_of_ne hxR fun h ↦ hnot ⟨sR, h.symm⟩
  rcases stretchedCantorEval_le_iff_lexLE.mp (hltL.trans hltR).le with heq | ⟨m, hp, h1, h2⟩
  · linarith [congrArg stretchedCantorEval heq]
  let v : Fin m → Bool := fun i ↦ sL i.val
  have hL_le : stretchedCantorEval sL ≤ gapLeft v :=
    stretchedCantorEval_le_iff_lexLE.mpr <| lexLE_of_tail (m := m + 1) (fun i hi ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
      · rw [extendAfter_lt _ _ _ him]
      · rw [extendAfter_eq, h1]) (Or.inr fun k hk ↦ extendAfter_gt _ _ _ hk)
  have hR_ge : gapRight v ≤ stretchedCantorEval sR :=
    stretchedCantorEval_le_iff_lexLE.mpr <| lexLE_of_tail (m := m + 1) (fun i hi ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
      · rw [extendAfter_lt _ _ _ him]; exact hp i him
      · rw [extendAfter_eq, h2]) (Or.inl fun k hk ↦ extendAfter_gt _ _ _ hk)
  have hgap_lt : gapLeft v < gapRight v := by
    rw [gapRight_eq_gapLeft_add_gapWidth]; linarith [gapWidth_pos m]
  have hL_lt : gapLeft v < t := by
    by_contra hge; push Not at hge
    have : stretchedCantorEval sR ≤ gapLeft v := hmin ⟨⟨_, rfl⟩, hge⟩; linarith
  have hR_gt : t < gapRight v := by
    by_contra hle; push Not at hle
    have : gapRight v ≤ stretchedCantorEval sL := hmax ⟨⟨_, rfl⟩, hle⟩; linarith
  exact hnotgap m v ⟨hL_lt, hR_gt⟩

private lemma lexLE_iff_head_tail (a s : ℕ → Bool) :
    lexLE a s ↔ (a 0 = false ∧ s 0 = true) ∨
      (a 0 = s 0 ∧ lexLE (fun k ↦ a (k + 1)) (fun k ↦ s (k + 1))) := by
  constructor
  · rintro (rfl | ⟨_ | m, hp, h1, h2⟩)
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨hp 0 (Nat.succ_pos _),
        Or.inr ⟨m, fun i hi ↦ hp (i + 1) (Nat.succ_lt_succ hi), h1, h2⟩⟩
  · rintro (⟨h1, h2⟩ | ⟨h0, heq | ⟨m, hp, h1, h2⟩⟩)
    · exact Or.inr ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _), h1, h2⟩
    · exact Or.inl (funext fun k ↦ by
        cases k with | zero => exact h0 | succ k => exact congrFun heq k)
    · exact Or.inr ⟨m + 1, fun i hi ↦ by
        cases i with | zero => exact h0 | succ i => exact hp i (Nat.lt_of_succ_lt_succ hi), h1, h2⟩

private lemma sum_gapRight_le_eq (m : ℕ) (s : ℕ → Bool) :
    (∑ v : Fin m → Bool, if gapRight v ≤ stretchedCantorEval s then (1 : ℝ) else 0) =
      (2 : ℝ) ^ m * stretchedCoord m s := by
  induction m generalizing s with
  | zero =>
    have h0 : gapRight (Fin.elim0 : Fin 0 → Bool) ≤ stretchedCantorEval s ↔ s 0 = true := by
      rw [gapRight, stretchedCantorEval_le_iff_lexLE, lexLE_iff_head_tail, extendAfter_eq]
      have htail : (fun k ↦ extendAfter (Fin.elim0 : Fin 0 → Bool) true false (k + 1)) =
          fun _ ↦ false := funext fun k ↦ extendAfter_gt _ _ _ (Nat.succ_pos k)
      rw [htail]; simp [lexLE_of_tail (m := 0) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
        (Or.inl fun _ _ ↦ rfl)]
    rw [Finset.sum_eq_single Fin.elim0 (fun v _ hv ↦ absurd (Subsingleton.elim v Fin.elim0) hv)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [h0, stretchedCoord, Finset.range_zero, Finset.sum_empty, pow_zero, inv_one,
      zero_add, one_mul]
  | succ m ih =>
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun v ↦ (v 0, fun i ↦ v i.succ),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl),
        right_inv := fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hcoord : (2 : ℝ) ^ (m + 1) * stretchedCoord (m + 1) s =
        (if s 0 then (2 : ℝ) ^ m else 0) + (2 : ℝ) ^ m * stretchedCoord m (fun k ↦ s (k + 1)) := by
      rw [stretchedCoord, Finset.sum_range_succ', stretchedCoord]
      have hsum : (∑ i ∈ Finset.range m, if s (i + 1) then ((2 : ℝ) ^ (i + 1 + 1))⁻¹ else 0) =
          (2 : ℝ)⁻¹ * ∑ i ∈ Finset.range m, if s (i + 1) then ((2 : ℝ) ^ (i + 1))⁻¹ else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          split_ifs <;> [rw [pow_succ', mul_inv]; ring]
      rw [hsum, pow_succ', mul_add, mul_add]; split_ifs <;> ring
    rw [hcoord, Fintype.sum_bool]
    have hcons : ∀ (b : Bool) (v : Fin m → Bool),
        (gapRight (Fin.cons b v) ≤ stretchedCantorEval s) ↔
          (b = false ∧ s 0 = true) ∨
            (b = s 0 ∧ gapRight v ≤ stretchedCantorEval (fun k ↦ s (k + 1))) := fun b v ↦ by
      rw [gapRight, gapRight, stretchedCantorEval_le_iff_lexLE, stretchedCantorEval_le_iff_lexLE,
        lexLE_iff_head_tail, extendAfter_lt _ _ _ (Nat.succ_pos m)]
      have h0 : Fin.cons (α := fun _ ↦ Bool) b v ⟨0, Nat.succ_pos m⟩ = b := rfl
      have htail : (fun k ↦ extendAfter (Fin.cons b v) true false (k + 1)) =
          extendAfter v true false := funext fun k ↦ by
        rcases lt_trichotomy k m with hk | rfl | hk
        · rw [extendAfter_lt _ _ _ (Nat.succ_lt_succ hk), extendAfter_lt _ _ _ hk]; rfl
        · rw [extendAfter_eq, extendAfter_eq]
        · rw [extendAfter_gt _ _ _ (Nat.succ_lt_succ hk), extendAfter_gt _ _ _ hk]
      rw [h0, htail]
    cases hs0 : s 0
    · simp only [e, Equiv.coe_fn_mk, hcons, hs0, Bool.false_eq_true, and_false, false_or,
        Bool.true_eq_false, true_and, false_and, ite_false, Finset.sum_const_zero, zero_add]
      exact ih (fun k ↦ s (k + 1))
    · simp only [e, Equiv.coe_fn_mk, hcons, hs0, and_true, true_and, Bool.true_eq_false,
        false_or, true_or, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [add_comm, ih (fun k ↦ s (k + 1))]

end SmoothBumpAndStretchedCantor

/-! ### The $C^r$ Cantor Gap-Bridge Construction and Norton's Theorem -/

section CantorBridgeAndNorton

private noncomputable def gapBump (ρ : ℝ) {m : ℕ} (v : Fin m → Bool) (t : ℝ) : ℝ :=
  ((1 - 2 * ρ) * ρ ^ m / gapWidth m) * unitBump ((t - gapLeft v) / gapWidth m)
private lemma contDiff_gapBump {n : ℕ∞} (ρ : ℝ) {m : ℕ} (v : Fin m → Bool) :
    ContDiff ℝ n (gapBump ρ v) :=
  contDiff_const.mul (contDiff_unitBump.comp ((contDiff_id.sub contDiff_const).div_const _))
private lemma gapBump_nonneg {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1 / 2) {m : ℕ}
    (v : Fin m → Bool) (t : ℝ) : 0 ≤ gapBump ρ v t := by
  have h12 : 0 < 1 - 2 * ρ := by linarith
  have hw := gapWidth_pos m
  exact mul_nonneg (div_nonneg (mul_nonneg h12.le (pow_nonneg hρ₀ m)) hw.le) (unitBump_nonneg _)
private lemma mem_gap_iff_unit {m : ℕ} (v : Fin m → Bool) {t : ℝ} :
    (t - gapLeft v) / gapWidth m ∈ Set.Ioo (0 : ℝ) 1 ↔ t ∈ Set.Ioo (gapLeft v) (gapRight v) := by
  have hw := gapWidth_pos m
  rw [Set.mem_Ioo, Set.mem_Ioo, div_pos_iff_of_pos_right hw, div_lt_one hw, sub_pos,
    sub_lt_iff_lt_add', gapRight_eq_gapLeft_add_gapWidth]
private lemma gapBump_pos_iff {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) {m : ℕ}
    (v : Fin m → Bool) {t : ℝ} :
    0 < gapBump ρ v t ↔ t ∈ Set.Ioo (gapLeft v) (gapRight v) := by
  have h12 : 0 < 1 - 2 * ρ := by linarith
  have hw := gapWidth_pos m
  rw [gapBump, mul_pos_iff_of_pos_left (by positivity), unitBump_pos_iff, mem_gap_iff_unit]
private lemma gapBump_eq_zero_of_notMem (ρ : ℝ) {m : ℕ} (v : Fin m → Bool) {t : ℝ}
    (ht : t ∉ Set.Ioo (gapLeft v) (gapRight v)) : gapBump ρ v t = 0 := by
  rw [gapBump, unitBump_eq_zero_of_notMem (mt (mem_gap_iff_unit v).mp ht), mul_zero]

private lemma iteratedDeriv_gapBump (ρ : ℝ) {m : ℕ} (v : Fin m → Bool) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (gapBump ρ v) t =
      ((1 - 2 * ρ) * ρ ^ m / (gapWidth m) ^ (k + 1)) *
        iteratedDeriv k unitBump ((t - gapLeft v) / gapWidth m) := by
  have hfn : gapBump ρ v = fun x ↦
      ((1 - 2 * ρ) * ρ ^ m / gapWidth m) *
        ((fun z ↦ unitBump ((gapWidth m)⁻¹ * z)) (x - gapLeft v)) :=
    funext fun x ↦ by simp only [gapBump, div_eq_mul_inv, mul_comm (x - gapLeft v)]
  rw [hfn, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const k (fun z ↦ unitBump ((gapWidth m)⁻¹ * z)) (gapLeft v),
    iteratedDeriv_comp_const_mul (contDiff_unitBump (n := k)) (gapWidth m)⁻¹]
  dsimp only
  rw [div_eq_mul_inv (t - gapLeft v), mul_comm (t - gapLeft v), inv_pow, pow_succ,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma integral_gapBump_of_disjoint (ρ : ℝ) {m : ℕ} (v : Fin m → Bool) {a b : ℝ}
    (hab : a ≤ b) (hdisj : gapRight v ≤ a ∨ b ≤ gapLeft v) :
    ∫ t in a..b, gapBump ρ v t = 0 := by
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le hab] at ht
  exact gapBump_eq_zero_of_notMem ρ v fun hg ↦ by
    rcases hdisj with h | h <;> linarith [ht.1, ht.2, hg.1, hg.2]

private lemma integral_gapBump_of_subset (ρ : ℝ) {m : ℕ} (v : Fin m → Bool) {a b : ℝ}
    (ha : a ≤ gapLeft v) (hb : gapRight v ≤ b) :
    ∫ t in a..b, gapBump ρ v t = (1 - 2 * ρ) * ρ ^ m := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (gapBump ρ v) volume x y :=
    fun _ _ ↦ (contDiff_gapBump (n := 0) ρ v).continuous.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (gapLeft v)) (hint (gapLeft v) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (gapLeft v) (gapRight v))
      (hint (gapRight v) b),
    integral_gapBump_of_disjoint ρ v ha (Or.inr le_rfl),
    integral_gapBump_of_disjoint ρ v hb (Or.inl le_rfl), zero_add, add_zero]
  simp only [gapBump, intervalIntegral.integral_const_mul]
  have hw := gapWidth_pos m
  have hsub : ∫ t in gapLeft v..gapRight v, unitBump ((t - gapLeft v) / gapWidth m) =
      gapWidth m * ∫ u in (0 : ℝ)..1, unitBump u := by
    rw [intervalIntegral.integral_comp_sub_right (fun z ↦ unitBump (z / gapWidth m)) (gapLeft v),
      sub_self, gapRight_eq_gapLeft_add_gapWidth, add_sub_cancel_left]
    simpa [div_self hw.ne'] using intervalIntegral.integral_comp_div (f := unitBump) (a := (0 : ℝ))
      (b := gapWidth m) (c := gapWidth m) hw.ne'
  rw [hsub, integral_unitBump, mul_one, div_mul_cancel₀ _ hw.ne']

private noncomputable def levelDeriv (ρ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ v : Fin m → Bool, gapBump ρ v t
private lemma contDiff_levelDeriv {n : ℕ∞} (ρ : ℝ) (m : ℕ) : ContDiff ℝ n (levelDeriv ρ m) :=
  ContDiff.sum fun v _ ↦ contDiff_gapBump ρ v
private lemma norm_iteratedFDeriv_levelDeriv_le {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    (k m : ℕ) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ u : ℝ, |iteratedDeriv k unitBump u| ≤ M) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (levelDeriv ρ m) t‖ ≤
      M * (1 - 2 * ρ) * ((2 : ℝ) ^ (k + 1) * ρ) ^ m * ((m + 1 : ℝ) ^ (2 * (k + 1))) := by
  have h12 : 0 < 1 - 2 * ρ := by linarith
  have hw := gapWidth_pos m
  have hrhs_eq : M * (1 - 2 * ρ) * ((2 : ℝ) ^ (k + 1) * ρ) ^ m * ((m + 1 : ℝ) ^ (2 * (k + 1))) =
      ((1 - 2 * ρ) * ρ ^ m / (gapWidth m) ^ (k + 1)) * M := by
    rw [gapWidth, div_pow, div_div_eq_mul_div, inv_pow, div_inv_eq_mul, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm (k + 1) m, mul_comm 2 (k + 1)]; ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hrhs_eq,
    show iteratedDeriv k (levelDeriv ρ m) t = ∑ v : Fin m → Bool, iteratedDeriv k (gapBump ρ v) t
      from iteratedDeriv_fun_sum fun v _ ↦ (contDiff_gapBump (n := k) ρ v).contDiffAt]
  by_cases hex : ∃ v₀ : Fin m → Bool, t ∈ Set.Ioo (gapLeft v₀) (gapRight v₀)
  · obtain ⟨v₀, hv₀⟩ := hex
    rw [Finset.sum_eq_single v₀ (fun v _ hne ↦ by
        have hdisj := gap_disjoint_of_ne (m₁ := m) (m₂ := m) (v₁ := v) (v₂ := v₀)
          (fun h ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        have hnot : t ∉ Set.Ioo (gapLeft v) (gapRight v) := fun hv ↦ by
          rcases hdisj with h | h <;> linarith [hv.1, hv.2, hv₀.1, hv₀.2]
        rw [iteratedDeriv_gapBump,
          iteratedDeriv_unitBump_eq_zero_of_notMem k (mt (mem_gap_iff_unit v).mp hnot), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), iteratedDeriv_gapBump, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg h12.le (pow_nonneg hρ₀.le m)) (pow_nonneg hw.le _))]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  · push Not at hex
    rw [Finset.sum_eq_zero fun v _ ↦ by
      rw [iteratedDeriv_gapBump,
        iteratedDeriv_unitBump_eq_zero_of_notMem k (mt (mem_gap_iff_unit v).mp (hex v)), mul_zero],
      abs_zero]; positivity

private lemma summable_levelDeriv_bound {ρ : ℝ} (hρ₀ : 0 < ρ) {r k : ℕ} (hkr : k + 1 ≤ r)
    (h2r : (2 : ℝ) ^ r * ρ < 1) (c : ℝ) :
    Summable (fun m : ℕ ↦ c * ((2 : ℝ) ^ (k + 1) * ρ) ^ m * ((m + 1 : ℝ) ^ (2 * (k + 1)))) := by
  set q : ℝ := (2 : ℝ) ^ (k + 1) * ρ; have hq₀ : 0 < q := by positivity
  have hq₁ : q < 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkr) hρ₀.le).trans_lt h2r
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (2 * (k + 1)) * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (2 * (k + 1))
      (by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁)
  refine (((summable_nat_add_iff 1).mpr hbase).mul_left (c * q⁻¹)).congr fun m ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one]; rw [pow_succ']; field_simp [hq₀.ne']

private noncomputable def cantorBridgeDeriv (ρ : ℝ) (t : ℝ) : ℝ := ∑' m : ℕ, levelDeriv ρ m t
private lemma contDiff_cantorBridgeDeriv {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) {r : ℕ}
    (hr : 1 ≤ r) (h2r : (2 : ℝ) ^ r * ρ < 1) :
    ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (cantorBridgeDeriv ρ) := by
  choose M hM₀ hM using exists_bound_iteratedDeriv_unitBump
  change ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞) fun t ↦ ∑' m : ℕ, levelDeriv ρ m t
  refine contDiff_tsum (v := fun k (m : ℕ) ↦ M k * (1 - 2 * ρ) * ((2 : ℝ) ^ (k + 1) * ρ) ^ m *
      ((m + 1 : ℝ) ^ (2 * (k + 1)))) (fun m ↦ contDiff_levelDeriv ρ m)
    (fun k hk ↦ summable_levelDeriv_bound hρ₀ (by have : k ≤ r - 1 := Nat.cast_le.mp hk; omega)
      h2r (M k * (1 - 2 * ρ)))
    (fun k m t _ ↦ norm_iteratedFDeriv_levelDeriv_le hρ₀ hρ k m (hM₀ k) (hM k) t)
private lemma cantorBridgeDeriv_nonneg {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1 / 2) (t : ℝ) :
    0 ≤ cantorBridgeDeriv ρ t :=
  tsum_nonneg fun _ ↦ Finset.sum_nonneg fun v _ ↦ gapBump_nonneg hρ₀ hρ v t

private lemma cantorBridgeDeriv_eq_zero_iff {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) {r : ℕ}
    (hr : 1 ≤ r) (h2r : (2 : ℝ) ^ r * ρ < 1) {t : ℝ} :
    cantorBridgeDeriv ρ t = 0 ↔
      ∀ (m : ℕ) (v : Fin m → Bool), t ∉ Set.Ioo (gapLeft v) (gapRight v) := by
  have hsumm : Summable (fun m : ℕ ↦ levelDeriv ρ m t) := by
    obtain ⟨M, hM₀, hM⟩ := exists_bound_iteratedDeriv_unitBump 0
    refine Summable.of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun v _ ↦ gapBump_nonneg hρ₀.le hρ v t) (fun m ↦ ?_)
      (summable_levelDeriv_bound hρ₀ hr h2r (M * (1 - 2 * ρ)))
    have hb := norm_iteratedFDeriv_levelDeriv_le hρ₀ hρ 0 m hM₀ hM t
    have hnn : 0 ≤ levelDeriv ρ m t := Finset.sum_nonneg fun v _ ↦ gapBump_nonneg hρ₀.le hρ v t
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hnn] at hb; exact hb
  refine ⟨fun h0 m v ht ↦ ?_, fun hnot ↦
    (tsum_congr fun m ↦ Finset.sum_eq_zero fun v _ ↦
      gapBump_eq_zero_of_notMem ρ v (hnot m v)).trans tsum_zero⟩
  have hpos : 0 < levelDeriv ρ m t := lt_of_lt_of_le ((gapBump_pos_iff hρ₀ hρ v).mpr ht)
    (Finset.single_le_sum (fun w _ ↦ gapBump_nonneg hρ₀.le hρ w t) (Finset.mem_univ v))
  have hle := hsumm.le_tsum m fun _ _ ↦ Finset.sum_nonneg fun w _ ↦ gapBump_nonneg hρ₀.le hρ w t
  linarith [show cantorBridgeDeriv ρ t = ∑' n, levelDeriv ρ n t from rfl]

private lemma cantorBridgeDeriv_eq_zero_of_notMem {ρ : ℝ} {t : ℝ}
    (ht : t ∉ Set.Ioo 0 stretchedLength) : cantorBridgeDeriv ρ t = 0 :=
  (tsum_congr fun _ ↦ Finset.sum_eq_zero fun v _ ↦ gapBump_eq_zero_of_notMem ρ v fun hg ↦ ht
    ⟨lt_of_le_of_lt (stretchedCantorEval_mem_Icc (extendAfter v false true)).1 hg.1,
      lt_of_lt_of_le hg.2 (stretchedCantorEval_mem_Icc (extendAfter v true false)).2⟩).trans
    tsum_zero

private lemma summable_stretchedCoord_mul_gap {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    (s : ℕ → Bool) :
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ m * stretchedCoord m s * ((1 - 2 * ρ) * ρ ^ m)) := by
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (mul_nonneg (by positivity) (stretchedCoord_nonneg m s))
      (mul_nonneg (by linarith) (pow_nonneg hρ₀.le m))) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 2 * ρ < 1)).mul_left (1 - 2 * ρ))
  rw [show (1 - 2 * ρ) * (2 * ρ) ^ m = (2 : ℝ) ^ m * 1 * ((1 - 2 * ρ) * ρ ^ m) by
    rw [mul_pow]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (stretchedCoord_le_one m s)
    (by positivity)) (mul_nonneg (by linarith) (pow_nonneg hρ₀.le m))

private lemma tsum_stretchedCoord_mul_gap {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2) (s : ℕ → Bool) :
    (∑' m : ℕ, (2 : ℝ) ^ m * stretchedCoord m s * ((1 - 2 * ρ) * ρ ^ m)) =
      selfSimilarCantorEval ρ s := by
  have hρ₁ : ρ < 1 := by linarith
  have h2ρ₀ : 0 ≤ 2 * ρ := by positivity
  have h2ρ₁ : 2 * ρ < 1 := by linarith
  have hpartial : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, (2 : ℝ) ^ m * stretchedCoord m s * ((1 - 2 * ρ) * ρ ^ m)) =
        (∑ i ∈ Finset.range N, if s i then (1 - ρ) * ρ ^ i else 0) -
          (2 * ρ) ^ N * (∑ i ∈ Finset.range N, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, stretchedCoord]
      have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
      have hterm : (2 : ℝ) ^ N *
          ((∑ i ∈ Finset.range N, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) +
            (if s N then ((2 : ℝ) ^ N)⁻¹ else 0)) * ((1 - 2 * ρ) * ρ ^ N) =
          (1 - 2 * ρ) * (2 * ρ) ^ N *
            (∑ i ∈ Finset.range N, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) +
          (if s N then (1 - 2 * ρ) * ρ ^ N else 0) := by
        rw [mul_add, add_mul]; congr 1
        · rw [mul_pow]; ring
        · split_ifs <;> [field_simp [h2N]; ring]
      rw [hterm]; cases s N <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      · rw [pow_succ]; ring
      · have hmul : (2 * ρ) ^ (N + 1) * ((2 : ℝ) ^ (N + 1))⁻¹ = ρ ^ (N + 1) := by
          rw [mul_pow]; field_simp [show (2 : ℝ) ^ (N + 1) ≠ 0 by positivity]
        rw [mul_add, hmul, pow_succ, pow_succ]; ring
  have htend_err : Tendsto
      (fun N : ℕ ↦ (2 * ρ) ^ N * (∑ i ∈ Finset.range N, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0))
      atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ mul_nonneg (pow_nonneg h2ρ₀ N)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)) (fun N ↦ by
        have hle : (∑ i ∈ Finset.range N, if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) ≤ 1 := by
          have h2 := Finset.sum_le_sum (s := Finset.range N) fun i _ ↦
            show (if s i then ((2 : ℝ) ^ (i + 1))⁻¹ else 0) ≤ ((2 : ℝ) ^ (i + 1))⁻¹ by
              split_ifs <;> [exact le_rfl; positivity]
          linarith [sum_inv_two_pow_succ N, show (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹ by positivity]
        simpa using mul_le_mul_of_nonneg_left hle (pow_nonneg h2ρ₀ N))
      (tendsto_pow_atTop_nhds_zero_of_lt_one h2ρ₀ h2ρ₁)
  refine tendsto_nhds_unique (summable_stretchedCoord_mul_gap hρ₀ hρ s).hasSum.tendsto_sum_nat ?_
  simp_rw [hpartial]; rw [selfSimilarCantorEval_def]
  simpa only [sub_zero] using (summable_selfSimilarTerm hρ₀.le hρ₁ s).hasSum.tendsto_sum_nat.sub
    htend_err

private lemma integral_cantorBridgeDeriv_eval {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1 / 2)
    (s : ℕ → Bool) :
    ∫ x in (0 : ℝ)..(stretchedCantorEval s), cantorBridgeDeriv ρ x =
      selfSimilarCantorEval ρ s := by
  have hnonneg : 0 ≤ stretchedCantorEval s := (stretchedCantorEval_mem_Icc s).1
  have hlevel : ∀ m : ℕ, ∫ x in (0 : ℝ)..(stretchedCantorEval s), levelDeriv ρ m x =
      (2 : ℝ) ^ m * stretchedCoord m s * ((1 - 2 * ρ) * ρ ^ m) := fun m ↦ by
    rw [show (fun x ↦ levelDeriv ρ m x) = fun x ↦ ∑ v : Fin m → Bool, gapBump ρ v x from rfl,
      intervalIntegral.integral_finsetSum fun v _ ↦
        (contDiff_gapBump (n := 0) ρ v).continuous.intervalIntegrable _ _]
    have hterm : ∀ v : Fin m → Bool, ∫ x in (0 : ℝ)..(stretchedCantorEval s), gapBump ρ v x =
        (if gapRight v ≤ stretchedCantorEval s then (1 : ℝ) else 0) * ((1 - 2 * ρ) * ρ ^ m) :=
      fun v ↦ by
        by_cases hle : gapRight v ≤ stretchedCantorEval s
        · simp only [hle, ↓reduceIte, one_mul]
          exact integral_gapBump_of_subset ρ v (stretchedCantorEval_mem_Icc _).1 hle
        · simp only [hle, ↓reduceIte, zero_mul]
          exact integral_gapBump_of_disjoint ρ v hnonneg
            (Or.inr (not_lt.mp fun hlt ↦ stretchedCantorEval_notMem_gap s v ⟨hlt, not_le.mp hle⟩))
    simp_rw [hterm, ← Finset.sum_mul, sum_gapRight_le_eq]
  rw [intervalIntegral.integral_of_le hnonneg]
  have hsumm_int : Summable fun m : ℕ ↦
      ∫ x in Set.Ioc 0 (stretchedCantorEval s), ‖levelDeriv ρ m x‖ := by
    refine (summable_stretchedCoord_mul_gap hρ₀ hρ s).congr fun m ↦ ?_
    rw [← hlevel m, intervalIntegral.integral_of_le hnonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
      (Real.norm_of_nonneg (Finset.sum_nonneg fun v _ ↦ gapBump_nonneg hρ₀.le hρ v x)).symm
  rw [show (fun x ↦ cantorBridgeDeriv ρ x) = fun x ↦ ∑' m, levelDeriv ρ m x from rfl,
    ← integral_tsum_of_summable_integral_norm
      (fun m ↦ ((contDiff_levelDeriv (n := 0) ρ m).continuous.intervalIntegrable 0 _).1) hsumm_int]
  simp_rw [← intervalIntegral.integral_of_le hnonneg, hlevel]
  exact tsum_stretchedCoord_mul_gap hρ₀ hρ s

/-- **General $C^r$ Cantor gap-bridge theorem**: for any integer $r \ge 1$ and contraction ratio
$0 < \rho < 1/2$ with $2^r \rho < 1$, there exists a $C^r$ map $\xi : \mathbb{R} \to \mathbb{R}$
whose critical value set $\xi(\{x \in \mathbb{R} \mid \xi'(x) = 0\})$ equals
`selfSimilarCantorSet ρ`. -/
theorem exists_contDiff_criticalValues_eq_selfSimilarCantorSet {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ : ρ < 1 / 2) {r : ℕ} (hr : 1 ≤ r) (h2r : (2 : ℝ) ^ r * ρ < 1) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ r ξ ∧ (ξ '' {x : ℝ | deriv ξ x = 0}) = selfSimilarCantorSet ρ := by
  let g : ℝ → ℝ := fun x ↦
    cantorBridgeDeriv ρ x + expNegInvGlue (-x) + expNegInvGlue (x - stretchedLength)
  have hg_cd : ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞) g :=
    ((contDiff_cantorBridgeDeriv hρ₀ hρ hr h2r).add
      (expNegInvGlue.contDiff.comp contDiff_neg)).add
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
  let ξ : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, g x
  have hderiv : ∀ t : ℝ, HasDerivAt ξ (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 t)
      (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
  have hξ_cd : ContDiff ℝ r ξ := by
    rw [show (r : WithTop ℕ∞) = ((r - 1 : ℕ) : WithTop ℕ∞) + 1 by
      exact_mod_cast (Nat.sub_add_cancel hr).symm, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hderiv t).differentiableAt, fun h ↦ by simp at h,
      by rwa [show deriv ξ = g from funext fun t ↦ (hderiv t).deriv]⟩
  have hcrit : {x : ℝ | deriv ξ x = 0} = Set.range stretchedCantorEval := by
    ext t; rw [Set.mem_ofPred_eq, (hderiv t).deriv, mem_range_stretchedCantorEval_iff]
    have h1 := cantorBridgeDeriv_nonneg hρ₀.le hρ t
    have h2 := expNegInvGlue.nonneg (-t); have h3 := expNegInvGlue.nonneg (t - stretchedLength)
    refine ⟨fun hg0 ↦ ?_, fun ⟨⟨ht0, htL⟩, hnotgap⟩ ↦ by
      simp [g, (cantorBridgeDeriv_eq_zero_iff hρ₀ hρ hr h2r).mpr hnotgap,
        expNegInvGlue.zero_of_nonpos (by linarith : -t ≤ 0),
        expNegInvGlue.zero_of_nonpos (by linarith : t - stretchedLength ≤ 0)]⟩
    have hneg : -t ≤ 0 := expNegInvGlue.zero_iff_nonpos.mp (by linarith)
    have hpos : t - stretchedLength ≤ 0 := expNegInvGlue.zero_iff_nonpos.mp (by linarith)
    exact ⟨⟨by linarith, by linarith⟩,
      (cantorBridgeDeriv_eq_zero_iff hρ₀ hρ hr h2r).mp (by linarith)⟩
  have hval : ∀ s : ℕ → Bool, ξ (stretchedCantorEval s) = selfSimilarCantorEval ρ s := fun s ↦ by
    have hmem := stretchedCantorEval_mem_Icc s
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
      (integral_cantorBridgeDeriv_eval hρ₀ hρ s)
    rw [Set.uIcc_of_le hmem.1] at hx
    simp [g, expNegInvGlue.zero_of_nonpos (by linarith [hx.1] : -x ≤ 0),
      expNegInvGlue.zero_of_nonpos (by linarith [hx.2, hmem.2] : x - stretchedLength ≤ 0)]
  refine ⟨ξ, hξ_cd, ?_⟩
  rw [hcrit, ← Set.range_comp, selfSimilarCantorSet_def]; exact congrArg Set.range (funext hval)

/-- **Norton's theorem**: there exists a $C^1$ function $\xi : \mathbb{R} \to \mathbb{R}$ whose
critical value set equals the middle-thirds `cantorSet`. -/
theorem exists_contDiff_one_criticalValues_eq_cantorSet :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ 1 ξ ∧ (ξ '' {x : ℝ | deriv ξ x = 0}) = cantorSet := by
  obtain ⟨ξ, hcd, himg⟩ := exists_contDiff_criticalValues_eq_selfSimilarCantorSet
    (ρ := 1 / 3) (by norm_num) (by norm_num) (r := 1) le_rfl (by norm_num)
  exact ⟨ξ, hcd, himg.trans selfSimilarCantorSet_one_third⟩

/-- There exists a $C^1$ function $\xi : \mathbb{R} \to \mathbb{R}$ whose critical value set has
Hausdorff dimension equal to `MeasureTheory.cantorDim` ($\log 2 / \log 3$). -/
theorem exists_contDiff_one_dimH_criticalValues_eq_cantorDim :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ 1 ξ ∧
      dimH (ξ '' {x : ℝ | deriv ξ x = 0}) = ENNReal.ofReal MeasureTheory.cantorDim := by
  obtain ⟨ξ, hcd, himg⟩ := exists_contDiff_one_criticalValues_eq_cantorSet
  exact ⟨ξ, hcd, himg ▸ MeasureTheory.dimH_cantorSet⟩

/-- There exists a $C^1$ function $\xi : \mathbb{R} \to \mathbb{R}$ whose critical value set has
strictly positive $\mathcal{H}^{\log 2 / \log 3}$-measure. -/
theorem exists_contDiff_one_hausdorffMeasure_criticalValues_pos :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ 1 ξ ∧
      0 < μH[MeasureTheory.cantorDim] (ξ '' {x : ℝ | deriv ξ x = 0}) := by
  obtain ⟨ξ, hcd, himg⟩ := exists_contDiff_one_criticalValues_eq_cantorSet
  exact ⟨ξ, hcd, himg ▸ MeasureTheory.hausdorffMeasure_cantorSet_pos⟩

end CantorBridgeAndNorton

/-! ### Moreira's $C^r$ Critical-Value Hausdorff Dimension Sharpness -/

section MoreiraSharpness

private noncomputable def moreiraRatio (r j : ℕ) : ℝ :=
  (1 - 1 / ((j + 2 : ℕ) : ℝ)) / (2 : ℝ) ^ r
private lemma moreiraRatio_pos (r j : ℕ) : 0 < moreiraRatio r j := by
  have hj : (1 : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < j + 2)
  exact div_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hj)) (by positivity)
private lemma two_pow_mul_moreiraRatio_lt_one (r j : ℕ) : (2 : ℝ) ^ r * moreiraRatio r j < 1 := by
  rw [moreiraRatio, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ r ≠ 0)]
  linarith [show (0 : ℝ) < 1 / ((j + 2 : ℕ) : ℝ) by positivity]
private lemma moreiraRatio_lt_half {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : moreiraRatio r j < 1 / 2 := by
  have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    simpa only [pow_one] using pow_le_pow_right₀ one_le_two hr
  nlinarith [two_pow_mul_moreiraRatio_lt_one r j, moreiraRatio_pos r j]

private lemma selfSimilarCantorDim_moreiraRatio_le {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    selfSimilarCantorDim (moreiraRatio r j) ≤ 1 / (r : ℝ) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hlt : (2 : ℝ) ^ r < (moreiraRatio r j)⁻¹ :=
    (lt_inv_comm₀ (by positivity) (moreiraRatio_pos r j)).mpr (by
      rw [← one_div]
      exact (lt_div_iff₀' (by positivity)).mpr (two_pow_mul_moreiraRatio_lt_one r j))
  have hlog : (r : ℝ) * Real.log 2 < Real.log (moreiraRatio r j)⁻¹ := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hlt
  have hlog_pos : 0 < Real.log (moreiraRatio r j)⁻¹ :=
    lt_trans (mul_pos hr₀ (Real.log_pos one_lt_two)) hlog
  rw [selfSimilarCantorDim_def, div_le_div_iff₀ hlog_pos hr₀, one_mul, mul_comm]; exact hlog.le

private lemma tendsto_selfSimilarCantorDim_moreiraRatio {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun j : ℕ ↦ selfSimilarCantorDim (moreiraRatio r j)) atTop (𝓝 (1 / (r : ℝ))) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hinv_j : Tendsto (fun j : ℕ ↦ 1 / ((j + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hratio : Tendsto (fun j : ℕ ↦ moreiraRatio r j) atTop (𝓝 (((2 : ℝ) ^ r)⁻¹)) := by
    simpa [moreiraRatio, one_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_j).div_const ((2 : ℝ) ^ r)
  have hinv : Tendsto (fun j : ℕ ↦ (moreiraRatio r j)⁻¹) atTop (𝓝 ((2 : ℝ) ^ r)) := by
    simpa [inv_inv] using hratio.inv₀ (by positivity : (((2 : ℝ) ^ r)⁻¹) ≠ 0)
  have hlog : Tendsto (fun j : ℕ ↦ Real.log (moreiraRatio r j)⁻¹) atTop
      (𝓝 ((r : ℝ) * Real.log 2)) := by
    rw [← Real.log_pow]; exact (Real.continuousAt_log (by positivity)).tendsto.comp hinv
  have hdiv : Tendsto (fun j : ℕ ↦ Real.log 2 / Real.log (moreiraRatio r j)⁻¹) atTop
      (𝓝 (Real.log 2 / ((r : ℝ) * Real.log 2))) :=
    (tendsto_const_nhds (x := Real.log 2)).div hlog (mul_pos hr₀ (Real.log_pos one_lt_two)).ne'
  have heq : Real.log 2 / ((r : ℝ) * Real.log 2) = 1 / (r : ℝ) := by
    have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hl, hr₀.ne']
  simpa only [selfSimilarCantorDim_def, heq] using hdiv

private noncomputable def moreiraBlock (j : ℕ) : ℝ := (j : ℝ) * (stretchedLength + 1)
private lemma moreiraBlock_succ (j : ℕ) :
    moreiraBlock (j + 1) = moreiraBlock j + stretchedLength + 1 := by
  simp only [moreiraBlock, Nat.cast_add, Nat.cast_one]; ring
private noncomputable def moreiraTerm (r j : ℕ) (t : ℝ) : ℝ :=
  cantorBridgeDeriv (moreiraRatio r j) (t - moreiraBlock j) +
    unitBump (t - (moreiraBlock j + stretchedLength))
private lemma moreiraTerm_nonneg {r : ℕ} (hr : 1 ≤ r) (j : ℕ) (t : ℝ) : 0 ≤ moreiraTerm r j t :=
  add_nonneg (cantorBridgeDeriv_nonneg (moreiraRatio_pos r j).le (moreiraRatio_lt_half hr j) _)
    (unitBump_nonneg _)
private lemma moreiraTerm_eq_zero_of_notMem (r j : ℕ) {t : ℝ}
    (ht : t ∉ Set.Ioo (moreiraBlock j) (moreiraBlock (j + 1))) : moreiraTerm r j t = 0 := by
  have h1 : t - moreiraBlock j ∉ Set.Ioo 0 stretchedLength := fun h ↦
    ht ⟨by linarith [h.1], by linarith [h.2, moreiraBlock_succ j]⟩
  have h2 : t - (moreiraBlock j + stretchedLength) ∉ Set.Ioo 0 1 := fun h ↦
    ht ⟨by linarith [h.1, one_le_stretchedLength], by linarith [h.2, moreiraBlock_succ j]⟩
  simp [moreiraTerm, cantorBridgeDeriv_eq_zero_of_notMem h1, unitBump_eq_zero_of_notMem h2]
private noncomputable def moreiraDeriv (r : ℕ) (t : ℝ) : ℝ :=
  expNegInvGlue (-t) + ∑' j : ℕ, moreiraTerm r j t

private lemma contDiff_moreiraDeriv {r : ℕ} (hr : 1 ≤ r) :
    ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (moreiraDeriv r) := by
  rw [contDiff_iff_contDiffAt]; intro t₀
  let N : ℕ := ⌈max (0 : ℝ) (t₀ + 1)⌉₊ + 1
  have hEq : moreiraDeriv r =ᶠ[𝓝 t₀]
      fun t ↦ expNegInvGlue (-t) + ∑ j ∈ Finset.range N, moreiraTerm r j t := by
    refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : t₀ - 1 / 2 < t₀)
      (by linarith : t₀ < t₀ + 1 / 2)) fun t ht ↦ ?_
    change expNegInvGlue (-t) + ∑' j : ℕ, moreiraTerm r j t = _; congr 1
    refine tsum_eq_sum fun j hj ↦ moreiraTerm_eq_zero_of_notMem r j fun hmem ↦ ?_
    have hNj : (N : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast not_lt.mp (by simpa [Finset.mem_range] using hj : ¬ j < N)
    have hceil : t₀ + 1 ≤ (N : ℝ) := by
      have h1 : max (0 : ℝ) (t₀ + 1) ≤ (⌈max (0 : ℝ) (t₀ + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈max (0 : ℝ) (t₀ + 1)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith [le_max_right (0 : ℝ) (t₀ + 1)]
    have hj_le : (N : ℝ) ≤ moreiraBlock j := by
      rw [moreiraBlock]; nlinarith [one_le_stretchedLength]
    linarith [ht.2, hmem.1]
  have hfin_cd : ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞)
      (fun t ↦ expNegInvGlue (-t) + ∑ j ∈ Finset.range N, moreiraTerm r j t) :=
    (expNegInvGlue.contDiff.comp contDiff_neg).add (ContDiff.sum fun j _ ↦
      ((contDiff_cantorBridgeDeriv (moreiraRatio_pos r j) (moreiraRatio_lt_half hr j) hr
        (two_pow_mul_moreiraRatio_lt_one r j)).comp (contDiff_id.sub contDiff_const)).add
        (contDiff_unitBump.comp (contDiff_id.sub contDiff_const)))
  exact hfin_cd.contDiffAt.congr_of_eventuallyEq hEq

private noncomputable def moreiraFunc (r : ℕ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, moreiraDeriv r x
private lemma hasDerivAt_moreiraFunc {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    HasDerivAt (moreiraFunc r) (moreiraDeriv r t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_moreiraDeriv hr).continuous.intervalIntegrable 0 t)
    ((contDiff_moreiraDeriv hr).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_moreiraDeriv hr).continuous.continuousAt
private lemma contDiff_moreiraFunc {r : ℕ} (hr : 1 ≤ r) : ContDiff ℝ r (moreiraFunc r) := by
  rw [show (r : WithTop ℕ∞) = ((r - 1 : ℕ) : WithTop ℕ∞) + 1 by
    exact_mod_cast (Nat.sub_add_cancel hr).symm, contDiff_succ_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_moreiraFunc hr t).differentiableAt, fun h ↦ by simp at h, by
    rw [show deriv (moreiraFunc r) = moreiraDeriv r from
      funext fun t ↦ (hasDerivAt_moreiraFunc hr t).deriv]
    exact contDiff_moreiraDeriv hr⟩

private lemma moreiraDeriv_eq_on_block {r : ℕ} (j : ℕ) {t : ℝ}
    (ht0 : moreiraBlock j ≤ t) (ht1 : t < moreiraBlock (j + 1)) :
    moreiraDeriv r t = moreiraTerm r j t := by
  have hL : 0 ≤ stretchedLength + 1 := by linarith [one_le_stretchedLength]
  have hb : 0 ≤ moreiraBlock j := mul_nonneg (Nat.cast_nonneg j) hL
  have htsum : (∑' i : ℕ, moreiraTerm r i t) = moreiraTerm r j t := by
    refine tsum_eq_single j fun i hij ↦ moreiraTerm_eq_zero_of_notMem r i fun hmem ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hmem.2, show moreiraBlock (i + 1) ≤ moreiraBlock j from
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hL]
    · linarith [hmem.1, show moreiraBlock (j + 1) ≤ moreiraBlock i from
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hL]
  simp [moreiraDeriv, expNegInvGlue.zero_of_nonpos (by linarith : -t ≤ 0), htsum]

private lemma moreira_criticalValues {r : ℕ} (hr : 1 ≤ r) :
    moreiraFunc r '' {t : ℝ | deriv (moreiraFunc r) t = 0} =
      ⋃ j : ℕ, (· + moreiraFunc r (moreiraBlock j)) ''
        selfSimilarCantorSet (moreiraRatio r j) := by
  have hLpos : 0 < stretchedLength + 1 := by linarith [one_le_stretchedLength]
  have hcrit : {t : ℝ | deriv (moreiraFunc r) t = 0} =
      ⋃ j : ℕ, (· + moreiraBlock j) '' Set.range stretchedCantorEval := by
    ext t; simp only [Set.mem_ofPred_eq, (hasDerivAt_moreiraFunc hr t).deriv, Set.mem_iUnion,
      Set.mem_image]
    constructor
    · intro hd0
      have ht0 : 0 ≤ t := by
        by_contra hlt; push Not at hlt
        have hpos := expNegInvGlue.pos_of_pos (by linarith : 0 < -t)
        have hnn : 0 ≤ ∑' j : ℕ, moreiraTerm r j t :=
          tsum_nonneg fun j ↦ moreiraTerm_nonneg hr j t
        linarith [show moreiraDeriv r t = expNegInvGlue (-t) + ∑' j, moreiraTerm r j t from rfl]
      let j : ℕ := ⌊t / (stretchedLength + 1)⌋₊
      have hj0 : moreiraBlock j ≤ t := by
        rw [moreiraBlock]; exact (le_div_iff₀ hLpos).mp (Nat.floor_le (div_nonneg ht0 hLpos.le))
      have hj1 : t < moreiraBlock (j + 1) := by
        rw [moreiraBlock, Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hLpos).mp (Nat.lt_floor_add_one _)
      rw [moreiraDeriv_eq_on_block j hj0 hj1, moreiraTerm] at hd0
      have h1 := cantorBridgeDeriv_nonneg (moreiraRatio_pos r j).le (moreiraRatio_lt_half hr j)
        (t - moreiraBlock j)
      have h2 := unitBump_nonneg (t - (moreiraBlock j + stretchedLength))
      have ht_le : t - moreiraBlock j ≤ stretchedLength := by
        by_contra hgt; push Not at hgt
        exact (unitBump_pos_iff.mpr ⟨by linarith, by linarith [moreiraBlock_succ j]⟩).ne'
          (by linarith : unitBump (t - (moreiraBlock j + stretchedLength)) = 0)
      refine ⟨j, t - moreiraBlock j, mem_range_stretchedCantorEval_iff.mpr
        ⟨⟨by linarith, ht_le⟩, (cantorBridgeDeriv_eq_zero_iff (moreiraRatio_pos r j)
          (moreiraRatio_lt_half hr j) hr (two_pow_mul_moreiraRatio_lt_one r j)).mp
          (by linarith)⟩, by ring⟩
    · rintro ⟨j, x, hx, rfl⟩
      obtain ⟨hxI, hnotgap⟩ := mem_range_stretchedCantorEval_iff.mp hx
      rw [moreiraDeriv_eq_on_block j (by linarith [hxI.1])
          (by linarith [hxI.2, moreiraBlock_succ j]), moreiraTerm, add_sub_cancel_right,
        (cantorBridgeDeriv_eq_zero_iff (moreiraRatio_pos r j) (moreiraRatio_lt_half hr j) hr
          (two_pow_mul_moreiraRatio_lt_one r j)).mpr hnotgap,
        unitBump_eq_zero_of_notMem (fun h ↦ by linarith [hxI.2, h.1]), add_zero]
  have hval : ∀ (j : ℕ) (s : ℕ → Bool),
      moreiraFunc r (stretchedCantorEval s + moreiraBlock j) =
        selfSimilarCantorEval (moreiraRatio r j) s + moreiraFunc r (moreiraBlock j) := fun j s ↦ by
    have hmem := stretchedCantorEval_mem_Icc s
    have hcont := (contDiff_moreiraDeriv hr).continuous
    have hcongr : ∫ x in (moreiraBlock j)..(stretchedCantorEval s + moreiraBlock j),
          moreiraDeriv r x =
        ∫ x in (moreiraBlock j)..(stretchedCantorEval s + moreiraBlock j),
          cantorBridgeDeriv (moreiraRatio r j) (x - moreiraBlock j) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith [hmem.1])] at hx
        rw [moreiraDeriv_eq_on_block j hx.1 (by linarith [hx.2, hmem.2, moreiraBlock_succ j]),
          moreiraTerm, unitBump_eq_zero_of_notMem (fun h ↦ by linarith [hx.2, hmem.2, h.1]),
          add_zero]
    rw [show moreiraFunc r (stretchedCantorEval s + moreiraBlock j) =
          moreiraFunc r (moreiraBlock j) +
            ∫ x in (moreiraBlock j)..(stretchedCantorEval s + moreiraBlock j), moreiraDeriv r x from
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm,
      hcongr, intervalIntegral.integral_comp_sub_right
        (cantorBridgeDeriv (moreiraRatio r j)) (moreiraBlock j), sub_self, add_sub_cancel_right,
      integral_cantorBridgeDeriv_eval (moreiraRatio_pos r j) (moreiraRatio_lt_half hr j) s,
      add_comm]
  rw [hcrit, Set.image_iUnion]; refine Set.iUnion_congr fun j ↦ ?_
  ext y; simp only [Set.mem_image, Set.mem_range, selfSimilarCantorSet_def]; constructor
  · rintro ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨s, rfl⟩, (hval j s).symm⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨stretchedCantorEval s + moreiraBlock j, ⟨_, ⟨s, rfl⟩, rfl⟩, hval j s⟩

private lemma iSup_ofReal_add_selfSimilarCantorDim {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    (⨆ j : ℕ, ENNReal.ofReal ((d : ℝ) + selfSimilarCantorDim (moreiraRatio r j))) =
      ENNReal.ofReal ((d : ℝ) + 1 / (r : ℝ)) :=
  le_antisymm (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal
      (add_le_add le_rfl (selfSimilarCantorDim_moreiraRatio_le hr j)))
    (le_of_tendsto' (ENNReal.tendsto_ofReal
        (tendsto_const_nhds.add (tendsto_selfSimilarCantorDim_moreiraRatio hr)))
      fun j ↦ le_iSup
        (fun k : ℕ ↦ ENNReal.ofReal ((d : ℝ) + selfSimilarCantorDim (moreiraRatio r k))) j)

/-- **Moreira's 1D sharpness theorem**: for every $r \ge 1$, there exists a $C^r$ function
$\eta : \mathbb{R} \to \mathbb{R}$ whose critical value set has exact Hausdorff dimension $1/r$. -/
theorem exists_contDiff_dimH_criticalValues_real_eq (r : ℕ) (hr : 1 ≤ r) :
    ∃ η : ℝ → ℝ, ContDiff ℝ r η ∧
      dimH (η '' {x : ℝ | deriv η x = 0}) = ENNReal.ofReal (1 / (r : ℝ)) := by
  refine ⟨moreiraFunc r, contDiff_moreiraFunc hr, ?_⟩
  rw [moreira_criticalValues hr, dimH_iUnion]
  simp_rw [(isometry_add_right _).dimH_image,
    fun j ↦ dimH_selfSimilarCantorSet (moreiraRatio_pos r j) (moreiraRatio_lt_half hr j)]
  simpa using iSup_ofReal_add_selfSimilarCantorDim hr 0

private lemma exists_contDiff_dimH_criticalValues_of_equiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (e : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃L[ℝ] E) :
    ∃ η : E → E, ContDiff ℝ r η ∧
      dimH (η '' {x | ¬ Function.Surjective (fderiv ℝ η x)}) =
        ENNReal.ofReal ((n - 1 : ℝ) + 1 / (r : ℝ)) := by
  let η₀ : ℝ × EuclideanSpace ℝ (Fin (n - 1)) → ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
    Prod.map (moreiraFunc r) id
  have hcd₀ : ContDiff ℝ r η₀ := (contDiff_moreiraFunc hr).prodMap contDiff_id
  have hfderiv₀ : ∀ p : ℝ × EuclideanSpace ℝ (Fin (n - 1)), HasFDerivAt η₀
      ((ContinuousLinearMap.toSpanSingleton ℝ (moreiraDeriv r p.1)).prodMap
        (ContinuousLinearMap.id ℝ _)) p := fun p ↦
    HasFDerivAt.prodMap p (hasDerivAt_moreiraFunc hr p.1).hasFDerivAt (hasFDerivAt_id p.2)
  have hsurj₀ : ∀ p, Function.Surjective (fderiv ℝ η₀ p) ↔ deriv (moreiraFunc r) p.1 ≠ 0 :=
    fun p ↦ by
      rw [(hfderiv₀ p).fderiv, (hasDerivAt_moreiraFunc hr p.1).deriv]
      refine ⟨fun h hz ↦ by
        obtain ⟨v, hv⟩ := h (1, 0); have := congrArg Prod.fst hv; simp [hz] at this,
        fun hne w ↦ ⟨(w.1 * (moreiraDeriv r p.1)⁻¹, w.2),
          Prod.ext (by simp [mul_assoc, inv_mul_cancel₀ hne]) rfl⟩⟩
  have hdim₀ : dimH (η₀ '' {p | ¬ Function.Surjective (fderiv ℝ η₀ p)}) =
      ENNReal.ofReal ((n - 1 : ℝ) + 1 / (r : ℝ)) := by
    rw [show {p | ¬ Function.Surjective (fderiv ℝ η₀ p)} =
        {t : ℝ | deriv (moreiraFunc r) t = 0} ×ˢ Set.univ by
          ext p; simp [Set.mem_ofPred_eq, hsurj₀],
      Set.prodMap_image_prod, Set.image_id, moreira_criticalValues hr,
      Set.iUnion_prod_const, dimH_iUnion]
    have hpiece (j : ℕ) : dimH (((· + moreiraFunc r (moreiraBlock j)) ''
          selfSimilarCantorSet (moreiraRatio r j)) ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1))))) =
        ENNReal.ofReal (((n - 1 : ℕ) : ℝ) + selfSimilarCantorDim (moreiraRatio r j)) := by
      rw [← Set.image_id (Set.univ : Set (EuclideanSpace ℝ (Fin (n - 1)))),
        ← Set.prodMap_image_prod, (Isometry.prodMap (isometry_add_right _) isometry_id).dimH_image,
        dimH_selfSimilarCantorSet_prod_univ (moreiraRatio_pos r j) (moreiraRatio_lt_half hr j) _]
    simp_rw [hpiece, iSup_ofReal_add_selfSimilarCantorDim hr (n - 1), Nat.cast_sub hn, Nat.cast_one]
  let η : E → E := fun x ↦ e (η₀ (e.symm x))
  have hfderiv : ∀ x, fderiv ℝ η x =
      e.toContinuousLinearMap.comp ((fderiv ℝ η₀ (e.symm x)).comp e.symm.toContinuousLinearMap) :=
    fun x ↦ (e.hasFDerivAt.comp x
      ((hfderiv₀ (e.symm x)).fderiv ▸ (hfderiv₀ (e.symm x)).comp x e.symm.hasFDerivAt)).fderiv
  have hsurj : ∀ x, Function.Surjective (fderiv ℝ η x) ↔
      Function.Surjective (fderiv ℝ η₀ (e.symm x)) := fun x ↦ by
    rw [hfderiv x, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact ⟨fun h y ↦ let ⟨v, hv⟩ := h (e y); ⟨e.symm v, by simpa using congrArg e.symm hv⟩,
      fun h y ↦ let ⟨v, hv⟩ := h (e.symm y); ⟨e v, by simp [hv]⟩⟩
  have himg : η '' {x | ¬ Function.Surjective (fderiv ℝ η x)} =
      e '' (η₀ '' {p | ¬ Function.Surjective (fderiv ℝ η₀ p)}) := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨η₀ (e.symm x), ⟨e.symm x, by simpa [Set.mem_ofPred_eq, ← hsurj x] using hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨e p, by simpa [Set.mem_ofPred_eq, hsurj] using hp, by simp [η]⟩
  exact ⟨η, e.contDiff.comp (hcd₀.comp e.symm.contDiff), by rw [himg, e.dimH_image, hdim₀]⟩

private noncomputable def prodEuclideanEquivPi {n : ℕ} (hn : 1 ≤ n) :
    (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p i ↦ if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      invFun := fun x ↦ (x ⟨0, hn⟩, (EuclideanSpace.equiv (Fin (n - 1)) ℝ).symm
        (fun k ↦ x ⟨k.val + 1, by omega⟩))
      map_add' := fun p q ↦ funext fun i ↦ by by_cases h : i.val = 0 <;> simp [h]
      map_smul' := fun c p ↦ funext fun i ↦ by by_cases h : i.val = 0 <;> simp [h]
      left_inv := fun ⟨t, y⟩ ↦ Prod.ext (by simp) (by ext k; simp [EuclideanSpace.equiv])
      right_inv := fun x ↦ funext fun i ↦ by
        by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext h.symm)
        · simp only [h, ↓reduceDIte, EuclideanSpace.equiv]
          exact congrArg x (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h))) }

/-- **Moreira's $C^r$ critical-value Hausdorff dimension sharpness on
$\mathrm{Fin}\ n \to \mathbb{R}$**: for every $n \ge 1$ and $r \ge 1$, there exists a $C^r$ map
$\eta : (\mathrm{Fin}\ n \to \mathbb{R}) \to (\mathrm{Fin}\ n \to \mathbb{R})$ whose critical
value set has exact Hausdorff dimension $(n - 1) + 1 / r$. -/
theorem exists_contDiff_dimH_criticalValues_pi_eq (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ η : (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ r η ∧
      dimH (η '' {x | ¬ Function.Surjective (fderiv ℝ η x)}) =
        ENNReal.ofReal ((n - 1 : ℝ) + 1 / (r : ℝ)) :=
  exists_contDiff_dimH_criticalValues_of_equiv hn hr (prodEuclideanEquivPi hn)

/-- **Moreira's $C^r$ critical-value Hausdorff dimension sharpness on Euclidean space**: for every
$n \ge 1$ and $r \ge 1$, there exists a $C^r$ map
$\eta : \mathbb{R}^n \to \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) whose critical value set has
exact Hausdorff dimension $(n - 1) + 1 / r$. -/
theorem exists_contDiff_dimH_criticalValues_eq (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ r η ∧
      dimH (η '' {x | ¬ Function.Surjective (fderiv ℝ η x)}) =
        ENNReal.ofReal ((n - 1 : ℝ) + 1 / (r : ℝ)) :=
  exists_contDiff_dimH_criticalValues_of_equiv hn hr
    ((prodEuclideanEquivPi hn).trans (EuclideanSpace.equiv (Fin n) ℝ).symm)

end MoreiraSharpness
