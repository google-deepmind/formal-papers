module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel

/-!
# Bombieri–Iwaniec Spacing Counts and Huxley's Fejér Kernel Inequality

Four-dimensional Bombieri–Iwaniec phase vectors $\mathbf{v}(h) = (h, h^2, h^{3/2}, h^{1/2})$,
6-tuple sums $\mathbf{y}(\mathbf{h})$, first and second spacing counts $A$ and $B_V$, $2r$-th
moment integrals $A_r(N; \delta, \Delta)$, 1D/4D Fejér tent weights and kernels bridged to
`PaperLib.Real.euclideanBartlettWeight` and `PaperLib.Real.euclideanFejerKernel`, and Huxley's
Fejér kernel spacing inequality reducing $A(H, X)$ to $(\pi^8 / 4) A_6(H; \delta, H\delta)$.

## Main declarations

- `LargeSieve.bombieriIwaniecVec`, `LargeSieve.bombieriIwaniecTupleVec`,
  `LargeSieve.iteratedBoxIntegral4`, `LargeSieve.meanValuePhase`, `LargeSieve.meanValueExpSum`,
  `LargeSieve.meanValueIntegralAr`: phase vectors, 4D box integrals, and $2r$-th moment integrals.
- `LargeSieve.tupleBox6`, `LargeSieve.generalFirstSpacingPairs`,
  `LargeSieve.generalFirstSpacingCount`, `LargeSieve.firstSpacingPairs`,
  `LargeSieve.firstSpacingCount`, `LargeSieve.firstSpacingScale`, `LargeSieve.secondSpacingScale`,
  `LargeSieve.secondSpacingPairs`, `LargeSieve.secondSpacingCount`: spacing sets and counts.
- `LargeSieve.fejerWeight1D`, `LargeSieve.fejerKernel1D`, `LargeSieve.fejerKernelRescaled1D`,
  `LargeSieve.fejerBoxWeight4`: Fejér weights and kernels bridged to `EuclideanKernel`.
- `LargeSieve.generalFirstSpacingCount_le_fejer_integral`,
  `LargeSieve.fejer_integral_tupleBox6_eq_meanValueIntegralAr`,
  `LargeSieve.firstSpacingCount_le_pi_pow_eight_div_four_mul_meanValueIntegralAr`: Huxley's spacing
  inequality and twelfth-moment reduction.

## References

* Shigeki Akiyama, *Asymptotic formula for balanced words*, arXiv:2103.13619 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate Finset
open MeasureTheory Set Filter

namespace LargeSieve

/-! ### Bombieri–Iwaniec phase vectors, mean-value integrals, and spacing counts -/

/-- The 4D Bombieri–Iwaniec phase vector $\mathbf{v}(h) = (h, h^2, h^{3/2}, h^{1/2})$. -/
noncomputable def bombieriIwaniecVec (h : ℕ) : Fin 4 → ℝ :=
  ![(h : ℝ), (h : ℝ) ^ 2, (h : ℝ) ^ ((3 : ℝ) / 2), (h : ℝ) ^ ((1 : ℝ) / 2)]

/-- Definitional unfolding of `LargeSieve.bombieriIwaniecVec`. -/
theorem bombieriIwaniecVec_def (h : ℕ) : bombieriIwaniecVec h =
      ![(h : ℝ), (h : ℝ) ^ 2, (h : ℝ) ^ ((3 : ℝ) / 2), (h : ℝ) ^ ((1 : ℝ) / 2)] := by rfl

/-- Zeroth coordinate of `LargeSieve.bombieriIwaniecVec`. -/
@[simp, grind =] theorem bombieriIwaniecVec_zero (h : ℕ) : bombieriIwaniecVec h 0 = ↑h := by rfl

/-- First coordinate of `LargeSieve.bombieriIwaniecVec`. -/
@[simp, grind =] theorem bombieriIwaniecVec_one (h : ℕ) :
    bombieriIwaniecVec h 1 = (↑h : ℝ) ^ 2 := by rfl

/-- Second coordinate of `LargeSieve.bombieriIwaniecVec`. -/
@[simp, grind =] theorem bombieriIwaniecVec_two (h : ℕ) :
    bombieriIwaniecVec h 2 = (↑h : ℝ) ^ ((3 : ℝ) / 2) := by rfl

/-- Third coordinate of `LargeSieve.bombieriIwaniecVec`. -/
@[simp, grind =] theorem bombieriIwaniecVec_three (h : ℕ) :
    bombieriIwaniecVec h 3 = (↑h : ℝ) ^ ((1 : ℝ) / 2) := by rfl

/-- The 6-fold sum $\mathbf{y}(\mathbf{h}) = \sum_{j=0}^5 \mathbf{v}(h_j)$ in $\mathbb{R}^4$. -/
noncomputable def bombieriIwaniecTupleVec (h : Fin 6 → ℕ) : Fin 4 → ℝ :=
  ∑ j : Fin 6, bombieriIwaniecVec (h j)

/-- Definitional unfolding of `LargeSieve.bombieriIwaniecTupleVec`. -/
theorem bombieriIwaniecTupleVec_def (h : Fin 6 → ℕ) :
    bombieriIwaniecTupleVec h = ∑ j : Fin 6, bombieriIwaniecVec (h j) := by rfl

/-- Coordinatewise evaluation of `LargeSieve.bombieriIwaniecTupleVec`. -/
@[simp, grind =] theorem bombieriIwaniecTupleVec_apply (h : Fin 6 → ℕ) (i : Fin 4) :
    bombieriIwaniecTupleVec h i = ∑ j : Fin 6, bombieriIwaniecVec (h j) i :=
  Finset.sum_apply i Finset.univ fun j ↦ bombieriIwaniecVec (h j)

/-- Four-fold iterated box integral over $\prod_{i=0}^3 [-R_i, R_i]$. -/
noncomputable def iteratedBoxIntegral4 (R : Fin 4 → ℝ) (f : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ α₀ in Icc (-R 0) (R 0), ∫ α₁ in Icc (-R 1) (R 1),
    ∫ α₂ in Icc (-R 2) (R 2), ∫ α₃ in Icc (-R 3) (R 3), f ![α₀, α₁, α₂, α₃]

/-- Definitional unfolding of `LargeSieve.iteratedBoxIntegral4`. -/
theorem iteratedBoxIntegral4_def (R : Fin 4 → ℝ) (f : (Fin 4 → ℝ) → ℝ) :
    iteratedBoxIntegral4 R f = ∫ α₀ in Icc (-R 0) (R 0), ∫ α₁ in Icc (-R 1) (R 1),
      ∫ α₂ in Icc (-R 2) (R 2), ∫ α₃ in Icc (-R 3) (R 3), f ![α₀, α₁, α₂, α₃] := by rfl

/-- Vanishing of `LargeSieve.iteratedBoxIntegral4` for zero box radii. -/
@[simp, grind =] theorem iteratedBoxIntegral4_zero_left (f : (Fin 4 → ℝ) → ℝ) :
    iteratedBoxIntegral4 0 f = 0 := by simp [iteratedBoxIntegral4_def]

/-- Vanishing of `LargeSieve.iteratedBoxIntegral4` for the zero integrand. -/
@[simp, grind =] theorem iteratedBoxIntegral4_zero_right (R : Fin 4 → ℝ) :
    iteratedBoxIntegral4 R (fun _ ↦ 0) = 0 := by simp [iteratedBoxIntegral4_def]

/-- Phase $\Phi_{N, \delta, \Delta}(n, x) = n x_0 + n^2 x_1 + \delta^{-1}(n/N)^{3/2} x_2 +
\Delta^{-1}(n/N)^{1/2} x_3$ of the Bombieri–Iwaniec–Huxley exponential sum. -/
noncomputable def meanValuePhase (N : ℕ) (δ Δ : ℝ) (n : ℕ) (x : Fin 4 → ℝ) : ℝ :=
  (n : ℝ) * x 0 + (n : ℝ) ^ 2 * x 1 +
    δ⁻¹ * ((n : ℝ) / (N : ℝ)) ^ ((3 : ℝ) / 2) * x 2 +
    Δ⁻¹ * ((n : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 2) * x 3

/-- Definitional unfolding of `LargeSieve.meanValuePhase`. -/
theorem meanValuePhase_def (N : ℕ) (δ Δ : ℝ) (n : ℕ) (x : Fin 4 → ℝ) :
    meanValuePhase N δ Δ n x = (n : ℝ) * x 0 + (n : ℝ) ^ 2 * x 1 +
      δ⁻¹ * ((n : ℝ) / (N : ℝ)) ^ ((3 : ℝ) / 2) * x 2 +
      Δ⁻¹ * ((n : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 2) * x 3 := by rfl

/-- Vanishing of `LargeSieve.meanValuePhase` at $x = 0$. -/
@[simp, grind =] theorem meanValuePhase_zero_right (N : ℕ) (δ Δ : ℝ) (n : ℕ) :
    meanValuePhase N δ Δ n 0 = 0 := by simp [meanValuePhase_def]

/-- Exponential sum $S_{N, \delta, \Delta}(x) = \sum_{n=1}^N e(\Phi_{N, \delta, \Delta}(n, x))$. -/
noncomputable def meanValueExpSum (N : ℕ) (δ Δ : ℝ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (meanValuePhase N δ Δ n x)

/-- Definitional unfolding of `LargeSieve.meanValueExpSum`. -/
theorem meanValueExpSum_def (N : ℕ) (δ Δ : ℝ) (x : Fin 4 → ℝ) : meanValueExpSum N δ Δ x =
      ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (meanValuePhase N δ Δ n x) := by rfl

/-- Vanishing of `LargeSieve.meanValueExpSum` at $N = 0$. -/
@[simp, grind =] theorem meanValueExpSum_zero_left (δ Δ : ℝ) (x : Fin 4 → ℝ) :
    meanValueExpSum 0 δ Δ x = 0 := by simp [meanValueExpSum_def]

/-- Evaluation of `LargeSieve.meanValueExpSum` at $x = 0$. -/
@[simp, grind =] theorem meanValueExpSum_zero_right (N : ℕ) (δ Δ : ℝ) :
    meanValueExpSum N δ Δ 0 = N := by simp [meanValueExpSum_def]

/-- The $2r$-th moment integral $A_r(N; \delta, \Delta)$ on $[0, 1]^2 \times [-1, 1]^2$. -/
noncomputable def meanValueIntegralAr (r N : ℕ) (δ Δ : ℝ) : ℝ :=
  ∫ x₀ in Icc (0 : ℝ) 1, ∫ x₁ in Icc (0 : ℝ) 1, ∫ x₂ in Icc (-1 : ℝ) 1,
    ∫ x₃ in Icc (-1 : ℝ) 1, ‖meanValueExpSum N δ Δ ![x₀, x₁, x₂, x₃]‖ ^ (2 * r)

/-- Definitional unfolding of `LargeSieve.meanValueIntegralAr`. -/
theorem meanValueIntegralAr_def (r N : ℕ) (δ Δ : ℝ) :
    meanValueIntegralAr r N δ Δ = ∫ x₀ in Icc (0 : ℝ) 1, ∫ x₁ in Icc (0 : ℝ) 1,
      ∫ x₂ in Icc (-1 : ℝ) 1, ∫ x₃ in Icc (-1 : ℝ) 1,
        ‖meanValueExpSum N δ Δ ![x₀, x₁, x₂, x₃]‖ ^ (2 * r) := by rfl

/-- Evaluation of `LargeSieve.meanValueIntegralAr` at $r = 0$. -/
@[simp, grind =] theorem meanValueIntegralAr_zero_left (N : ℕ) (δ Δ : ℝ) :
    meanValueIntegralAr 0 N δ Δ = 4 := by simp [meanValueIntegralAr_def]; norm_num

private lemma setIntegral_Icc_symm_rescale {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    ∫ z in Icc (-c) c, f z = c * ∫ x in Icc (-1 : ℝ) 1, f (c * x) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -c ≤ c),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h_comp := intervalIntegral.integral_comp_mul_left f hc.ne' (a := -1) (b := 1)
  rw [mul_neg_one, mul_one, smul_eq_mul] at h_comp
  rw [h_comp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Nonnegativity of `LargeSieve.meanValueIntegralAr`. -/
theorem meanValueIntegralAr_nonneg (r N : ℕ) (δ Δ : ℝ) : 0 ≤ meanValueIntegralAr r N δ Δ :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ pow_nonneg (norm_nonneg _) _

/-- The 6-tuple integer box $\{1, \dots, H\}^6$ (`Fin 6 → ℕ`). -/
def tupleBox6 (H : ℕ) : Finset (Fin 6 → ℕ) :=
  Fintype.piFinset fun _ : Fin 6 ↦ Finset.Icc 1 H

/-- Definitional unfolding of `LargeSieve.tupleBox6`. -/
theorem tupleBox6_def (H : ℕ) :
    tupleBox6 H = Fintype.piFinset fun _ : Fin 6 ↦ Finset.Icc 1 H := by rfl

/-- Membership characterization for `LargeSieve.tupleBox6`. -/
@[simp, grind =] theorem mem_tupleBox6 {H : ℕ} {h : Fin 6 → ℕ} :
    h ∈ tupleBox6 H ↔ ∀ j : Fin 6, 1 ≤ h j ∧ h j ≤ H := by simp [tupleBox6_def]

/-- Cardinality $\#(\mathrm{tupleBox6}\,H) = H^6$. -/
@[simp, grind =] theorem card_tupleBox6 (H : ℕ) : #(tupleBox6 H) = H ^ 6 := by simp [tupleBox6_def]

/-- At $H = 0$, `LargeSieve.tupleBox6` is empty. -/
@[simp, grind =] theorem tupleBox6_zero : tupleBox6 0 = ∅ := by
  ext h; simp only [mem_tupleBox6, Finset.notMem_empty, iff_false, not_forall]; exact ⟨0, by omega⟩

/-- Pairs $(h, h') \in \mathcal{H}^2$ with $|y(h)_j - y(h')_j| < (2 X_j)^{-1}$ for all $j$. -/
noncomputable def generalFirstSpacingPairs {κ : Type*}
    (ℋ : Finset κ) (y : κ → Fin 4 → ℝ) (X : Fin 4 → ℝ) : Finset (κ × κ) :=
  have := Classical.decPred fun p : κ × κ ↦ ∀ j : Fin 4, |y p.1 j - y p.2 j| < (2 * X j)⁻¹
  (ℋ ×ˢ ℋ).filter fun p ↦ ∀ j : Fin 4, |y p.1 j - y p.2 j| < (2 * X j)⁻¹

/-- Definitional unfolding of `LargeSieve.generalFirstSpacingPairs`. -/
theorem generalFirstSpacingPairs_def {κ : Type*}
    (ℋ : Finset κ) (y : κ → Fin 4 → ℝ) (X : Fin 4 → ℝ) [DecidablePred fun p : κ × κ ↦
      ∀ j : Fin 4, |y p.1 j - y p.2 j| < (2 * X j)⁻¹] :
    generalFirstSpacingPairs ℋ y X =
      (ℋ ×ˢ ℋ).filter (fun p ↦ ∀ j : Fin 4, |y p.1 j - y p.2 j| < (2 * X j)⁻¹) := by
  ext p; classical simp [generalFirstSpacingPairs]

/-- Membership characterization for `LargeSieve.generalFirstSpacingPairs`. -/
@[simp, grind =] theorem mem_generalFirstSpacingPairs {κ : Type*}
    {ℋ : Finset κ} {y : κ → Fin 4 → ℝ} {X : Fin 4 → ℝ} {p : κ × κ} :
    p ∈ generalFirstSpacingPairs ℋ y X ↔
      (p.1 ∈ ℋ ∧ p.2 ∈ ℋ) ∧ ∀ j : Fin 4, |y p.1 j - y p.2 j| < (2 * X j)⁻¹ := by
  classical simp [generalFirstSpacingPairs]

/-- On an empty index set, `LargeSieve.generalFirstSpacingPairs` is empty. -/
@[simp, grind =] theorem generalFirstSpacingPairs_empty {κ : Type*} (y : κ → Fin 4 → ℝ)
    (X : Fin 4 → ℝ) : generalFirstSpacingPairs ∅ y X = ∅ := by ext p; simp

/-- Division-free characterization of `LargeSieve.generalFirstSpacingPairs` when $X_j > 0$. -/
theorem mem_generalFirstSpacingPairs_iff_mul_lt_one {κ : Type*}
    {ℋ : Finset κ} {y : κ → Fin 4 → ℝ} {X : Fin 4 → ℝ} (hX : ∀ j, 0 < X j) {p : κ × κ} :
    p ∈ generalFirstSpacingPairs ℋ y X ↔
      (p.1 ∈ ℋ ∧ p.2 ∈ ℋ) ∧ ∀ j : Fin 4, 2 * X j * |y p.1 j - y p.2 j| < 1 := by
  rw [mem_generalFirstSpacingPairs, and_congr_right_iff]
  exact fun _ ↦ forall_congr' fun j ↦ by
    rw [inv_eq_one_div, lt_div_iff₀ (mul_pos zero_lt_two (hX j)), mul_comm]

/-- General first spacing count $A(\mathcal{H}, y, X) = |\mathcal{P}_1(\mathcal{H}, y, X)|$. -/
noncomputable def generalFirstSpacingCount {κ : Type*}
    (ℋ : Finset κ) (y : κ → Fin 4 → ℝ) (X : Fin 4 → ℝ) : ℕ :=
  #(generalFirstSpacingPairs ℋ y X)

/-- Definitional unfolding of `LargeSieve.generalFirstSpacingCount`. -/
theorem generalFirstSpacingCount_def {κ : Type*}
    (ℋ : Finset κ) (y : κ → Fin 4 → ℝ) (X : Fin 4 → ℝ) :
    generalFirstSpacingCount ℋ y X = #(generalFirstSpacingPairs ℋ y X) := by rfl

/-- On an empty index set, `LargeSieve.generalFirstSpacingCount` vanishes. -/
@[simp, grind =] theorem generalFirstSpacingCount_empty {κ : Type*} (y : κ → Fin 4 → ℝ)
    (X : Fin 4 → ℝ) : generalFirstSpacingCount ∅ y X = 0 := by simp [generalFirstSpacingCount_def]

/-- First spacing set $\mathcal{P}_1(H, X)$ on `LargeSieve.tupleBox6`. -/
noncomputable def firstSpacingPairs (H : ℕ) (X : Fin 4 → ℝ) : Finset ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  generalFirstSpacingPairs (tupleBox6 H) bombieriIwaniecTupleVec X

/-- Definitional unfolding of `LargeSieve.firstSpacingPairs`. -/
theorem firstSpacingPairs_def (H : ℕ) (X : Fin 4 → ℝ) :
    firstSpacingPairs H X = generalFirstSpacingPairs (tupleBox6 H) bombieriIwaniecTupleVec X := by
  rfl

/-- Membership characterization for `LargeSieve.firstSpacingPairs`. -/
@[simp, grind =] theorem mem_firstSpacingPairs {H : ℕ} {X : Fin 4 → ℝ}
    {p : (Fin 6 → ℕ) × (Fin 6 → ℕ)} :
    p ∈ firstSpacingPairs H X ↔ (p.1 ∈ tupleBox6 H ∧ p.2 ∈ tupleBox6 H) ∧
      ∀ j : Fin 4, |bombieriIwaniecTupleVec p.1 j - bombieriIwaniecTupleVec p.2 j| <
        (2 * X j)⁻¹ := by simp [firstSpacingPairs_def]

/-- At $H = 0$, `LargeSieve.firstSpacingPairs` is empty. -/
@[simp, grind =] theorem firstSpacingPairs_zero (X : Fin 4 → ℝ) : firstSpacingPairs 0 X = ∅ := by
  simp [firstSpacingPairs_def]

/-- First spacing count $A(H, X) = |\mathcal{P}_1(H, X)|$. -/
noncomputable def firstSpacingCount (H : ℕ) (X : Fin 4 → ℝ) : ℕ := #(firstSpacingPairs H X)

/-- Definitional unfolding of `LargeSieve.firstSpacingCount`. -/
theorem firstSpacingCount_def (H : ℕ) (X : Fin 4 → ℝ) :
    firstSpacingCount H X = #(firstSpacingPairs H X) := by rfl

/-- `LargeSieve.firstSpacingCount` as `LargeSieve.generalFirstSpacingCount` on `tupleBox6`. -/
theorem firstSpacingCount_eq_generalFirstSpacingCount (H : ℕ) (X : Fin 4 → ℝ) :
    firstSpacingCount H X = generalFirstSpacingCount (tupleBox6 H) bombieriIwaniecTupleVec X := by
  rfl

/-- At $H = 0$, `LargeSieve.firstSpacingCount` vanishes. -/
@[simp, grind =] theorem firstSpacingCount_zero (X : Fin 4 → ℝ) : firstSpacingCount 0 X = 0 := by
  simp [firstSpacingCount_def]

/-- Natural numbers within real distance $< 1$ coincide. -/
theorem nat_eq_of_cast_abs_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have ha : a < b + 1 := (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
  have hb : b < a + 1 := (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
  omega

private theorem bombieriIwaniecTupleVec_zero_eq_cast_sum (h : Fin 6 → ℕ) :
    bombieriIwaniecTupleVec h 0 = ((∑ j : Fin 6, h j : ℕ) : ℝ) := by simp [Nat.cast_sum]

private theorem bombieriIwaniecTupleVec_one_eq_cast_sum_sq (h : Fin 6 → ℕ) :
    bombieriIwaniecTupleVec h 1 = ((∑ j : Fin 6, (h j) ^ 2 : ℕ) : ℝ) := by
  simp [Nat.cast_sum, Nat.cast_pow]

/-- For $1 / 2 \le X_0$, pairs in $\mathcal{P}_1(H, X)$ have equal linear sums. -/
theorem sum_eq_of_mem_firstSpacingPairs {H : ℕ} {X : Fin 4 → ℝ}
    {p : (Fin 6 → ℕ) × (Fin 6 → ℕ)} (hp : p ∈ firstSpacingPairs H X) (hX₀ : 1 / 2 ≤ X 0) :
    ∑ j : Fin 6, p.1 j = ∑ j : Fin 6, p.2 j := by
  rw [mem_firstSpacingPairs] at hp
  have h0_lt : |bombieriIwaniecTupleVec p.1 0 - bombieriIwaniecTupleVec p.2 0| < 1 :=
    (hp.2 0).trans_le (by rw [inv_le_one₀ (by linarith)]; linarith)
  rw [bombieriIwaniecTupleVec_zero_eq_cast_sum, bombieriIwaniecTupleVec_zero_eq_cast_sum] at h0_lt
  exact nat_eq_of_cast_abs_sub_lt_one h0_lt

/-- For $1 / 2 \le X_1$, pairs in $\mathcal{P}_1(H, X)$ have equal quadratic sums. -/
theorem sum_sq_eq_of_mem_firstSpacingPairs {H : ℕ} {X : Fin 4 → ℝ}
    {p : (Fin 6 → ℕ) × (Fin 6 → ℕ)} (hp : p ∈ firstSpacingPairs H X) (hX₁ : 1 / 2 ≤ X 1) :
    ∑ j : Fin 6, (p.1 j) ^ 2 = ∑ j : Fin 6, (p.2 j) ^ 2 := by
  rw [mem_firstSpacingPairs] at hp
  have h1_lt : |bombieriIwaniecTupleVec p.1 1 - bombieriIwaniecTupleVec p.2 1| < 1 :=
    (hp.2 1).trans_le (by rw [inv_le_one₀ (by linarith)]; linarith)
  rw [bombieriIwaniecTupleVec_one_eq_cast_sum_sq,
    bombieriIwaniecTupleVec_one_eq_cast_sum_sq] at h1_lt
  exact nat_eq_of_cast_abs_sub_lt_one h1_lt

/-- Exact coincidence in coordinate $0$ of `bombieriIwaniecTupleVec` when $1 / 2 \le X_0$. -/
theorem bombieriIwaniecTupleVec_zero_eq_of_mem_firstSpacingPairs {H : ℕ} {X : Fin 4 → ℝ}
    {p : (Fin 6 → ℕ) × (Fin 6 → ℕ)} (hp : p ∈ firstSpacingPairs H X) (hX₀ : 1 / 2 ≤ X 0) :
    bombieriIwaniecTupleVec p.1 0 = bombieriIwaniecTupleVec p.2 0 := by
  rw [bombieriIwaniecTupleVec_zero_eq_cast_sum, bombieriIwaniecTupleVec_zero_eq_cast_sum,
    sum_eq_of_mem_firstSpacingPairs hp hX₀]

/-- Exact coincidence in coordinate $1$ of `bombieriIwaniecTupleVec` when $1 / 2 \le X_1$. -/
theorem bombieriIwaniecTupleVec_one_eq_of_mem_firstSpacingPairs {H : ℕ} {X : Fin 4 → ℝ}
    {p : (Fin 6 → ℕ) × (Fin 6 → ℕ)} (hp : p ∈ firstSpacingPairs H X) (hX₁ : 1 / 2 ≤ X 1) :
    bombieriIwaniecTupleVec p.1 1 = bombieriIwaniecTupleVec p.2 1 := by
  rw [bombieriIwaniecTupleVec_one_eq_cast_sum_sq, bombieriIwaniecTupleVec_one_eq_cast_sum_sq,
    sum_sq_eq_of_mem_firstSpacingPairs hp hX₁]

/-- First spacing scale $X = (1/2, 1/2, (R/Q)^2 H^{1/2}, (R/Q)^2 H^{1/2})$. -/
noncomputable def firstSpacingScale (H : ℕ) (Q R : ℝ) : Fin 4 → ℝ :=
  ![1 / 2, 1 / 2, (R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2), (R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2)]

/-- Definitional unfolding of `LargeSieve.firstSpacingScale`. -/
theorem firstSpacingScale_def (H : ℕ) (Q R : ℝ) :
    firstSpacingScale H Q R = ![1 / 2, 1 / 2, (R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2),
      (R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2)] := by rfl

/-- Zeroth coordinate of `LargeSieve.firstSpacingScale`. -/
@[simp, grind =] theorem firstSpacingScale_zero (H : ℕ) (Q R : ℝ) :
    firstSpacingScale H Q R 0 = 1 / 2 := by rfl

/-- First coordinate of `LargeSieve.firstSpacingScale`. -/
@[simp, grind =] theorem firstSpacingScale_one (H : ℕ) (Q R : ℝ) :
    firstSpacingScale H Q R 1 = 1 / 2 := by rfl

/-- Second coordinate of `LargeSieve.firstSpacingScale`. -/
@[simp, grind =] theorem firstSpacingScale_two (H : ℕ) (Q R : ℝ) :
    firstSpacingScale H Q R 2 = (R / Q) ^ 2 * (↑H : ℝ) ^ ((1 : ℝ) / 2) := by rfl

/-- Third coordinate of `LargeSieve.firstSpacingScale`. -/
@[simp, grind =] theorem firstSpacingScale_three (H : ℕ) (Q R : ℝ) :
    firstSpacingScale H Q R 3 = (R / Q) ^ 2 * (↑H : ℝ) ^ ((1 : ℝ) / 2) := by rfl

/-- Rescaled scale vector $Y^{(V)} = (Y_0, V Y_1, Y_2, Y_3)$ for the second spacing problem. -/
noncomputable def secondSpacingScale (Y : Fin 4 → ℝ) (V : ℝ) : Fin 4 → ℝ :=
  ![Y 0, V * Y 1, Y 2, Y 3]

/-- Definitional unfolding of `LargeSieve.secondSpacingScale`. -/
theorem secondSpacingScale_def (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingScale Y V = ![Y 0, V * Y 1, Y 2, Y 3] := by rfl

/-- Zeroth coordinate of `LargeSieve.secondSpacingScale`. -/
@[simp, grind =] theorem secondSpacingScale_apply_zero (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingScale Y V 0 = Y 0 := by rfl

/-- First coordinate of `LargeSieve.secondSpacingScale`. -/
@[simp, grind =] theorem secondSpacingScale_apply_one (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingScale Y V 1 = V * Y 1 := by rfl

/-- Second coordinate of `LargeSieve.secondSpacingScale`. -/
@[simp, grind =] theorem secondSpacingScale_apply_two (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingScale Y V 2 = Y 2 := by rfl

/-- Third coordinate of `LargeSieve.secondSpacingScale`. -/
@[simp, grind =] theorem secondSpacingScale_apply_three (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingScale Y V 3 = Y 3 := by rfl

/-- At $V = 1$, `LargeSieve.secondSpacingScale` is the identity on $Y$. -/
@[simp, grind =] theorem secondSpacingScale_one (Y : Fin 4 → ℝ) : secondSpacingScale Y 1 = Y := by
  ext i; fin_cases i <;> simp

/-- Second spacing set $\mathcal{P}_2(\mathcal{I}, x, Y, V)$ at scale $Y^{(V)}$. -/
noncomputable def secondSpacingPairs {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ) (V : ℝ) : Finset (ι × ι) :=
  generalFirstSpacingPairs ℐ x (secondSpacingScale Y V)

/-- Definitional unfolding of `LargeSieve.secondSpacingPairs`. -/
theorem secondSpacingPairs_def {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingPairs ℐ x Y V = generalFirstSpacingPairs ℐ x (secondSpacingScale Y V) := by rfl

/-- Membership characterization for `LargeSieve.secondSpacingPairs`. -/
@[simp, grind =] theorem mem_secondSpacingPairs {ι : Type*}
    {ℐ : Finset ι} {x : ι → Fin 4 → ℝ} {Y : Fin 4 → ℝ} {V : ℝ} {p : ι × ι} :
    p ∈ secondSpacingPairs ℐ x Y V ↔ (p.1 ∈ ℐ ∧ p.2 ∈ ℐ) ∧
      ∀ j : Fin 4, |x p.1 j - x p.2 j| < (2 * secondSpacingScale Y V j)⁻¹ := by
  simp [secondSpacingPairs_def]

/-- At $V = 1$, `LargeSieve.secondSpacingPairs` equals `LargeSieve.generalFirstSpacingPairs`. -/
@[simp, grind =] theorem secondSpacingPairs_one {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ) :
    secondSpacingPairs ℐ x Y 1 = generalFirstSpacingPairs ℐ x Y := by simp [secondSpacingPairs_def]

/-- On an empty index set, `LargeSieve.secondSpacingPairs` is empty. -/
@[simp, grind =] theorem secondSpacingPairs_empty {ι : Type*} (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ)
    (V : ℝ) : secondSpacingPairs ∅ x Y V = ∅ := by simp [secondSpacingPairs_def]

/-- Second spacing count $B_V(\mathcal{I}, x, Y) = |\mathcal{P}_2(\mathcal{I}, x, Y, V)|$. -/
noncomputable def secondSpacingCount {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ) (V : ℝ) : ℕ := #(secondSpacingPairs ℐ x Y V)

/-- Definitional unfolding of `LargeSieve.secondSpacingCount`. -/
theorem secondSpacingCount_def {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingCount ℐ x Y V = #(secondSpacingPairs ℐ x Y V) := by rfl

/-- `LargeSieve.secondSpacingCount` as `generalFirstSpacingCount` at `secondSpacingScale`. -/
theorem secondSpacingCount_eq_generalFirstSpacingCount {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ) (V : ℝ) :
    secondSpacingCount ℐ x Y V = generalFirstSpacingCount ℐ x (secondSpacingScale Y V) := by rfl

/-- On an empty index set, `LargeSieve.secondSpacingCount` vanishes. -/
@[simp, grind =] theorem secondSpacingCount_empty {ι : Type*} (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ)
    (V : ℝ) : secondSpacingCount ∅ x Y V = 0 := by simp [secondSpacingCount_def]

/-- At $V = 1$, `LargeSieve.secondSpacingCount` equals `LargeSieve.generalFirstSpacingCount`. -/
@[simp, grind =] theorem secondSpacingCount_one {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) (Y : Fin 4 → ℝ) :
    secondSpacingCount ℐ x Y 1 = generalFirstSpacingCount ℐ x Y := by
  simp [secondSpacingCount_def, generalFirstSpacingCount_def]

/-- Antitonicity $B_{V_2} \le B_{V_1}$ of `secondSpacingCount` for $0 < Y_1$, $0 < V_1 \le V_2$. -/
theorem secondSpacingCount_le_of_le {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) {Y : Fin 4 → ℝ} {V₁ V₂ : ℝ}
    (hY₁ : 0 < Y 1) (hV₁ : 0 < V₁) (hV : V₁ ≤ V₂) :
    secondSpacingCount ℐ x Y V₂ ≤ secondSpacingCount ℐ x Y V₁ := by
  rw [secondSpacingCount_def, secondSpacingCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_secondSpacingPairs] at hp ⊢
  refine ⟨hp.1, fun j ↦ (hp.2 j).trans_le ?_⟩
  fin_cases j
  · simp
  · simp only [Fin.mk_one, secondSpacingScale_apply_one]
    exact inv_anti₀ (by positivity) (by nlinarith)
  · simp
  · simp

/-- Comparison $B_V \le B_1$ for `LargeSieve.secondSpacingCount` when $0 < Y_1$ and $1 \le V$. -/
theorem secondSpacingCount_le_one {ι : Type*}
    (ℐ : Finset ι) (x : ι → Fin 4 → ℝ) {Y : Fin 4 → ℝ} {V : ℝ} (hY₁ : 0 < Y 1) (hV : 1 ≤ V) :
    secondSpacingCount ℐ x Y V ≤ secondSpacingCount ℐ x Y 1 :=
  secondSpacingCount_le_of_le ℐ x hY₁ zero_lt_one hV

/-! ### 1D and 4D Fejér tent weights and kernels and Huxley's spacing inequality -/

/-- The 1D Fejér tent weight $w_{\mathrm{Fej}}(u) = \max(1 - |u|, 0)$ on $\mathbb{R}$. -/
noncomputable def fejerWeight1D (u : ℝ) : ℝ := max (1 - |u|) 0

/-- Definitional unfolding of `LargeSieve.fejerWeight1D`. -/
theorem fejerWeight1D_def (u : ℝ) : fejerWeight1D u = max (1 - |u|) 0 := by rfl

/-- Bridge from `LargeSieve.fejerWeight1D` to `PaperLib.Real.euclideanBartlettWeight` at cutoff
$1$. -/
theorem fejerWeight1D_eq_euclideanBartlettWeight (u : ℝ) :
    fejerWeight1D u = PaperLib.Real.euclideanBartlettWeight 1 u := by
  rw [fejerWeight1D_def, PaperLib.Real.euclideanBartlettWeight_of_pos zero_lt_one, div_one,
    max_comm]

/-- Rescaled bridge from `fejerWeight1D` to `PaperLib.Real.euclideanBartlettWeight` for
$\delta > 0$. -/
theorem fejerWeight1D_div_eq_euclideanBartlettWeight {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    fejerWeight1D (u / δ) = PaperLib.Real.euclideanBartlettWeight δ u := by
  rw [fejerWeight1D_def, PaperLib.Real.euclideanBartlettWeight_of_pos hδ, abs_div, abs_of_pos hδ,
    max_comm]

/-- Evaluation of `LargeSieve.fejerWeight1D` at $0$. -/
@[simp, grind =] theorem fejerWeight1D_zero : fejerWeight1D 0 = 1 := by simp [fejerWeight1D_def]

/-- Evaluation of `LargeSieve.fejerWeight1D` at $1$. -/
@[simp, grind =] theorem fejerWeight1D_one : fejerWeight1D 1 = 0 := by simp [fejerWeight1D_def]

/-- Evenness $w_{\mathrm{Fej}}(-u) = w_{\mathrm{Fej}}(u)$ of `LargeSieve.fejerWeight1D`. -/
@[simp, grind =] theorem fejerWeight1D_neg (u : ℝ) : fejerWeight1D (-u) = fejerWeight1D u := by
  simp [fejerWeight1D_def]

/-- Invariance $w_{\mathrm{Fej}}(|u|) = w_{\mathrm{Fej}}(u)$ of `LargeSieve.fejerWeight1D`. -/
@[simp, grind =] theorem fejerWeight1D_abs (u : ℝ) : fejerWeight1D |u| = fejerWeight1D u := by
  simp [fejerWeight1D_def]

/-- On $[-1, 1]$, `LargeSieve.fejerWeight1D` simplifies to $1 - |u|$. -/
theorem fejerWeight1D_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) : fejerWeight1D u = 1 - |u| :=
  max_eq_left (sub_nonneg.mpr hu)

/-- The 1D Fejér kernel $K(t) = \int_{-1}^1 (1 - |u|) \cos(2\pi t u)\,du$. -/
noncomputable def fejerKernel1D (t : ℝ) : ℝ :=
  ∫ u in Icc (-1 : ℝ) 1, (1 - |u|) * Real.cos (2 * Real.pi * t * u)

/-- Definitional unfolding of `LargeSieve.fejerKernel1D`. -/
theorem fejerKernel1D_def (t : ℝ) :
    fejerKernel1D t = ∫ u in Icc (-1 : ℝ) 1, (1 - |u|) * Real.cos (2 * Real.pi * t * u) := by rfl

/-- Rescaled 1D Fejér kernel $K_R(t)$ on $[-R, R]$. -/
noncomputable def fejerKernelRescaled1D (R t : ℝ) : ℝ :=
  ∫ α in Icc (-R) R, (1 - |α| / R) * Real.cos (2 * Real.pi * t * α)

/-- Definitional unfolding of `LargeSieve.fejerKernelRescaled1D`. -/
theorem fejerKernelRescaled1D_def (R t : ℝ) : fejerKernelRescaled1D R t =
      ∫ α in Icc (-R) R, (1 - |α| / R) * Real.cos (2 * Real.pi * t * α) := by rfl

/-- At scale $R = 1$, `LargeSieve.fejerKernelRescaled1D` equals `LargeSieve.fejerKernel1D`. -/
@[simp, grind =] theorem fejerKernelRescaled1D_one (t : ℝ) :
    fejerKernelRescaled1D 1 t = fejerKernel1D t := by
  simp [fejerKernelRescaled1D_def, fejerKernel1D_def]

/-- At scale $R = 0$, `LargeSieve.fejerKernelRescaled1D` vanishes. -/
@[simp, grind =] theorem fejerKernelRescaled1D_zero_left (t : ℝ) : fejerKernelRescaled1D 0 t = 0 :=
  by simp [fejerKernelRescaled1D_def]

private lemma integral_Icc_bartlett_stdExp_eq_euclideanFejerKernel {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ∫ α in Icc (-R) R, ((1 - |α| / R : ℝ) : ℂ) * CircleMethod.stdExp (-(t * α)) =
      (PaperLib.Real.euclideanFejerKernel R t : ℂ) := by
  have h_congr : ∀ α ∈ Icc (-R) R,
      ((1 - |α| / R : ℝ) : ℂ) * CircleMethod.stdExp (-(t * α)) =
        (PaperLib.Real.euclideanBartlettWeight R α : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * α * t) := fun α hα ↦ by
    rw [PaperLib.Real.euclideanBartlettWeight_of_abs_le hR (abs_le.mpr hα), CircleMethod.stdExp_def]
    congr 2; push_cast; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc h_congr,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun α hα ↦ by
      have hge : R ≤ |α| := le_of_not_gt fun hlt ↦ hα (abs_le.mp hlt.le)
      rw [PaperLib.Real.euclideanBartlettWeight_of_le_abs hge, Complex.ofReal_zero, zero_mul]]
  exact PaperLib.Real.integral_euclideanBartlettWeight_mul_cexp_neg hR t

/-- Bridge from `LargeSieve.fejerKernelRescaled1D` to `PaperLib.Real.euclideanFejerKernel` for
$R > 0$. -/
theorem fejerKernelRescaled1D_eq_euclideanFejerKernel {R : ℝ} (hR : 0 < R) (t : ℝ) :
    fejerKernelRescaled1D R t = PaperLib.Real.euclideanFejerKernel R t := by
  have h := congrArg Complex.re (integral_Icc_bartlett_stdExp_eq_euclideanFejerKernel hR t)
  rw [Complex.ofReal_re] at h
  have hint : IntegrableOn (fun α : ℝ ↦ ((1 - |α| / R : ℝ) : ℂ) * CircleMethod.stdExp (-(t * α)))
      (Icc (-R) R) volume := (by fun_prop : Continuous _).integrableOn_Icc
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h
  rw [fejerKernelRescaled1D_def]
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_).trans h
  change (1 - |α| / R) * Real.cos (2 * Real.pi * t * α) =
    (((1 - |α| / R : ℝ) : ℂ) * CircleMethod.stdExp (-(t * α))).re
  rw [CircleMethod.stdExp_def, show (2 * Real.pi * Complex.I * (-(t * α) : ℝ) : ℂ) =
      ((-(2 * Real.pi * t * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Bridge from `LargeSieve.fejerKernel1D` to `PaperLib.Real.euclideanFejerKernel` at bandwidth
$1$. -/
theorem fejerKernel1D_eq_euclideanFejerKernel (t : ℝ) :
    fejerKernel1D t = PaperLib.Real.euclideanFejerKernel 1 t := by
  rw [← fejerKernelRescaled1D_one, fejerKernelRescaled1D_eq_euclideanFejerKernel zero_lt_one]

/-- Evenness $K(-t) = K(t)$ of `LargeSieve.fejerKernel1D`. -/
@[simp, grind =] theorem fejerKernel1D_neg (t : ℝ) : fejerKernel1D (-t) = fejerKernel1D t := by
  rw [fejerKernel1D_eq_euclideanFejerKernel, fejerKernel1D_eq_euclideanFejerKernel,
    PaperLib.Real.euclideanFejerKernel_neg]

/-- Evaluation $K(0) = 1$ of `LargeSieve.fejerKernel1D`. -/
@[simp, grind =] theorem fejerKernel1D_zero : fejerKernel1D 0 = 1 := by
  rw [fejerKernel1D_eq_euclideanFejerKernel,
    PaperLib.Real.euclideanFejerKernel_zero_right zero_lt_one]

/-- Closed form $K(t) = (\sin(\pi t)/(\pi t))^2$ of `LargeSieve.fejerKernel1D` for $t \ne 0$. -/
theorem fejerKernel1D_eq_sinc_sq {t : ℝ} (ht : t ≠ 0) :
    fejerKernel1D t = (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 := by
  rw [fejerKernel1D_eq_euclideanFejerKernel,
    PaperLib.Real.euclideanFejerKernel_of_ne_zero zero_lt_one ht]
  field_simp [Real.pi_ne_zero, ht]

/-- At $t = 1/2$, `LargeSieve.fejerKernel1D` equals $4 / \pi^2$. -/
theorem fejerKernel1D_half : fejerKernel1D (1 / 2) = 4 / Real.pi ^ 2 := by
  rw [fejerKernel1D_eq_sinc_sq (by norm_num),
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]; ring

private lemma two_div_pi_le_sinc {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) : 2 / Real.pi ≤ Real.sinc θ := by
  rcases eq_or_ne θ 0 with rfl | h0
  · rw [Real.sinc_zero]; exact div_le_one_of_le₀ Real.two_le_pi Real.pi_pos.le
  · have habs_pos : 0 < |θ| := abs_pos.mpr h0
    have hsinc_abs : Real.sinc θ = Real.sinc |θ| := by
      rcases le_total 0 θ with hge | hle
      · rw [abs_of_nonneg hge]
      · rw [abs_of_nonpos hle, Real.sinc_neg]
    rw [hsinc_abs, Real.sinc_of_ne_zero habs_pos.ne', le_div_iff₀ habs_pos]
    exact Real.mul_le_sin habs_pos.le hθ

/-- Lower bound $4 / \pi^2 \le K(t)$ for `LargeSieve.fejerKernel1D` when $|t| \le 1 / 2$. -/
theorem four_div_pi_sq_le_fejerKernel1D {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 / Real.pi ^ 2 ≤ fejerKernel1D t := by
  rw [fejerKernel1D_eq_euclideanFejerKernel, PaperLib.Real.euclideanFejerKernel_of_pos zero_lt_one,
    one_mul, mul_one]
  have hθ : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  calc 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 := by ring
    _ ≤ Real.sinc (Real.pi * t) ^ 2 := pow_le_pow_left₀ (by positivity) (two_div_pi_le_sinc hθ) 2

/-- Nonnegativity of `LargeSieve.fejerKernel1D` on $\mathbb{R}$. -/
theorem fejerKernel1D_nonneg (t : ℝ) : 0 ≤ fejerKernel1D t :=
  (fejerKernel1D_eq_euclideanFejerKernel t).symm ▸ PaperLib.Real.euclideanFejerKernel_nonneg 1 t

/-- Scaling identity $K_R(t) = R\,K(R t)$ for `LargeSieve.fejerKernelRescaled1D` when $R > 0$. -/
theorem fejerKernelRescaled1D_eq_mul {R : ℝ} (hR : 0 < R) (t : ℝ) :
    fejerKernelRescaled1D R t = R * fejerKernel1D (R * t) := by
  rw [fejerKernelRescaled1D_eq_euclideanFejerKernel hR, fejerKernel1D_eq_euclideanFejerKernel,
    PaperLib.Real.euclideanFejerKernel_of_pos hR,
    PaperLib.Real.euclideanFejerKernel_of_pos zero_lt_one]
  ring_nf

/-- Nonnegativity of `LargeSieve.fejerKernelRescaled1D` for $R > 0$. -/
theorem fejerKernelRescaled1D_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 ≤ fejerKernelRescaled1D R t :=
  (fejerKernelRescaled1D_eq_euclideanFejerKernel hR t).symm ▸
    PaperLib.Real.euclideanFejerKernel_nonneg R t

/-- Lower bound $(4 / \pi^2) R \le K_R(t)$ when $R > 0$ and $|t| \le 1 / (2 R)$. -/
theorem four_div_pi_sq_mul_le_fejerKernelRescaled1D {R t : ℝ} (hR : 0 < R)
    (ht : |t| ≤ 1 / (2 * R)) : 4 / Real.pi ^ 2 * R ≤ fejerKernelRescaled1D R t := by
  rw [fejerKernelRescaled1D_eq_mul hR, mul_comm (4 / Real.pi ^ 2) R]
  refine mul_le_mul_of_nonneg_left (four_div_pi_sq_le_fejerKernel1D ?_) hR.le
  rw [abs_mul, abs_of_pos hR]
  calc R * |t| ≤ R * (1 / (2 * R)) := mul_le_mul_of_nonneg_left ht hR.le
    _ = 1 / 2 := by field_simp [hR.ne']

/-- Complex Fourier formula $\int_{-R}^R (1 - |\alpha|/R)\,e(-t\alpha)\,d\alpha = K_R(t)$. -/
theorem integral_fejerRescaled_stdExp {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ∫ α in Icc (-R) R, ((1 - |α| / R : ℝ) : ℂ) * CircleMethod.stdExp (-(t * α)) =
      (fejerKernelRescaled1D R t : ℂ) := by
  rw [integral_Icc_bartlett_stdExp_eq_euclideanFejerKernel hR t,
    fejerKernelRescaled1D_eq_euclideanFejerKernel hR]

private lemma integral_sum_mul_const_complex {ι : Type*} (ν : Measure ℝ) (s : Finset ι)
    (a b : ι → ℂ) (f : ι → ℝ → ℂ) (hf : ∀ p ∈ s, Integrable (f p) ν) :
    (∫ α, ∑ p ∈ s, a p * (f p α * b p) ∂ν) = ∑ p ∈ s, a p * ((∫ α, f p α ∂ν) * b p) := by
  rw [MeasureTheory.integral_finsetSum s fun p hp ↦ ((hf p hp).mul_const (b p)).const_mul (a p)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]

private lemma iteratedIntegral4_sum_prod_complex {ι : Type*} (μ : Fin 4 → Measure ℝ)
    (s : Finset ι) (g : ι → Fin 4 → ℝ → ℂ) (hg : ∀ p ∈ s, ∀ i : Fin 4, Integrable (g p i) (μ i)) :
    (∫ α₀, ∫ α₁, ∫ α₂, ∫ α₃, ∑ p ∈ s, ∏ i : Fin 4, g p i (![α₀, α₁, α₂, α₃] i)
      ∂(μ 3) ∂(μ 2) ∂(μ 1) ∂(μ 0)) = ∑ p ∈ s, ∏ i : Fin 4, ∫ α, g p i α ∂(μ i) := by
  have h0 : ∀ α₀ α₁ α₂ α₃, ∑ p ∈ s, ∏ i : Fin 4, g p i (![α₀, α₁, α₂, α₃] i) =
      ∑ p ∈ s, (g p 0 α₀ * g p 1 α₁ * g p 2 α₂) * (g p 3 α₃ * 1) := fun _ _ _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  have step := @integral_sum_mul_const_complex ι
  have h3 : ∀ α₀ α₁ α₂, (∫ α₃, ∑ p ∈ s, (g p 0 α₀ * g p 1 α₁ * g p 2 α₂) * (g p 3 α₃ * 1) ∂(μ 3)) =
      ∑ p ∈ s, (g p 0 α₀ * g p 1 α₁) * (g p 2 α₂ * ∫ α₃, g p 3 α₃ ∂(μ 3)) := fun _ _ _ ↦
    (step (μ 3) s _ _ _ fun p hp ↦ hg p hp 3).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h2 : ∀ α₀ α₁, (∫ α₂, ∑ p ∈ s, (g p 0 α₀ * g p 1 α₁) *
      (g p 2 α₂ * ∫ α₃, g p 3 α₃ ∂(μ 3)) ∂(μ 2)) = ∑ p ∈ s, g p 0 α₀ * (g p 1 α₁ *
        ((∫ α₂, g p 2 α₂ ∂(μ 2)) * ∫ α₃, g p 3 α₃ ∂(μ 3))) := fun _ _ ↦
    (step (μ 2) s _ _ _ fun p hp ↦ hg p hp 2).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h1 : ∀ α₀, (∫ α₁, ∑ p ∈ s, g p 0 α₀ * (g p 1 α₁ *
      ((∫ α₂, g p 2 α₂ ∂(μ 2)) * ∫ α₃, g p 3 α₃ ∂(μ 3))) ∂(μ 1)) = ∑ p ∈ s, 1 * (g p 0 α₀ *
        ((∫ α₁, g p 1 α₁ ∂(μ 1)) * ((∫ α₂, g p 2 α₂ ∂(μ 2)) * ∫ α₃, g p 3 α₃ ∂(μ 3)))) := fun _ ↦
    (step (μ 1) s _ _ _ fun p hp ↦ hg p hp 1).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [h0, h3, h2, h1]; rw [step (μ 0) s _ _ _ fun p hp ↦ hg p hp 0]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Fin.prod_univ_four]; ring

/-- Pointwise expansion of a weighted squared norm of a 4D exponential sum into a double sum over
$s \times s$ of factored 1D complex exponentials. -/
theorem ofReal_weight_mul_norm_sum_stdExp_sq {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (v : ι → Fin 4 → ℝ) (w : Fin 4 → ℝ → ℝ) (α : Fin 4 → ℝ) :
    (((∏ i : Fin 4, w i (α i)) * ‖∑ x ∈ s, a x * CircleMethod.stdExp (-(α ⬝ᵥ v x))‖ ^ 2 : ℝ) :
      ℂ) =
      ∑ p ∈ s ×ˢ s, (a p.1 * conj (a p.2)) *
        ∏ i : Fin 4, ((w i (α i) : ℂ) * CircleMethod.stdExp (-((v p.1 i - v p.2 i) * α i))) := by
  have h_norm : ((‖∑ x ∈ s, a x * CircleMethod.stdExp (-(α ⬝ᵥ v x))‖ ^ 2 : ℝ) : ℂ) =
      (∑ x ∈ s, a x * CircleMethod.stdExp (-(α ⬝ᵥ v x))) *
        conj (∑ y ∈ s, a y * CircleMethod.stdExp (-(α ⬝ᵥ v y))) := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  rw [Complex.ofReal_mul, h_norm, map_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.ofReal_prod, map_mul,
    show conj (CircleMethod.stdExp (-(α ⬝ᵥ v p.2))) = CircleMethod.stdExp (α ⬝ᵥ v p.2) by
      rw [← Complex.star_def, CircleMethod.star_stdExp, neg_neg]]
  have h_prod : (∏ i : Fin 4, (w i (α i) : ℂ)) *
      (CircleMethod.stdExp (-(α ⬝ᵥ v p.1)) * CircleMethod.stdExp (α ⬝ᵥ v p.2)) =
      ∏ i : Fin 4, ((w i (α i) : ℂ) * CircleMethod.stdExp (-((v p.1 i - v p.2 i) * α i))) := by
    rw [Finset.prod_mul_distrib, ← CircleMethod.stdExp_add]; congr 1
    simp only [dotProduct, Fin.sum_univ_four, Fin.prod_univ_four]
    rw [show -(α 0 * v p.1 0 + α 1 * v p.1 1 + α 2 * v p.1 2 + α 3 * v p.1 3) +
        (α 0 * v p.2 0 + α 1 * v p.2 1 + α 2 * v p.2 2 + α 3 * v p.2 3) =
        -((v p.1 0 - v p.2 0) * α 0) + -((v p.1 1 - v p.2 1) * α 1) +
        -((v p.1 2 - v p.2 2) * α 2) + -((v p.1 3 - v p.2 3) * α 3) by ring,
      CircleMethod.stdExp_add, CircleMethod.stdExp_add, CircleMethod.stdExp_add]
  linear_combination a p.1 * conj (a p.2) * h_prod

/-- The 4D Fejér box weight $W_R(\alpha) = \prod_{i=0}^3 (1 - |\alpha_i| / R_i)$. -/
noncomputable def fejerBoxWeight4 (R α : Fin 4 → ℝ) : ℝ := ∏ i : Fin 4, (1 - |α i| / R i)

/-- Definitional unfolding of `LargeSieve.fejerBoxWeight4`. -/
theorem fejerBoxWeight4_def (R α : Fin 4 → ℝ) :
    fejerBoxWeight4 R α = ∏ i : Fin 4, (1 - |α i| / R i) := by rfl

/-- Evaluation of `LargeSieve.fejerBoxWeight4` at $\alpha = 0$. -/
@[simp, grind =] theorem fejerBoxWeight4_zero_right (R : Fin 4 → ℝ) : fejerBoxWeight4 R 0 = 1 := by
  simp [fejerBoxWeight4_def]

/-- Evenness $W_R(-\alpha) = W_R(\alpha)$ of `LargeSieve.fejerBoxWeight4`. -/
@[simp, grind =] theorem fejerBoxWeight4_neg_right (R α : Fin 4 → ℝ) :
    fejerBoxWeight4 R (-α) = fejerBoxWeight4 R α := by simp [fejerBoxWeight4_def]

/-- On $\prod_i [-R_i, R_i]$ ($R_i > 0$), `fejerBoxWeight4` equals `mEuclideanBartlettWeight`. -/
theorem fejerBoxWeight4_eq_mEuclideanBartlettWeight {R α : Fin 4 → ℝ}
    (hR : ∀ i, 0 < R i) (hα : ∀ i, α i ∈ Icc (-R i) (R i)) :
    fejerBoxWeight4 R α = PaperLib.Real.mEuclideanBartlettWeight R α := by
  rw [fejerBoxWeight4_def, PaperLib.Real.mEuclideanBartlettWeight_def]
  exact Finset.prod_congr rfl fun i _ ↦
    (PaperLib.Real.euclideanBartlettWeight_of_abs_le (hR i) (abs_le.mpr (hα i))).symm

/-- Nonnegativity of `LargeSieve.fejerBoxWeight4` on $\prod_{i=0}^3 [-R_i, R_i]$ ($R_i > 0$). -/
theorem fejerBoxWeight4_nonneg {R : Fin 4 → ℝ} (hR : ∀ i, 0 < R i)
    {α : Fin 4 → ℝ} (hα : ∀ i, α i ∈ Icc (-R i) (R i)) : 0 ≤ fejerBoxWeight4 R α :=
  (fejerBoxWeight4_eq_mEuclideanBartlettWeight hR hα).symm ▸
    PaperLib.Real.mEuclideanBartlettWeight_nonneg R α

/-- Upper bound $W_R(\alpha) \le 1$ on $\prod_{i=0}^3 [-R_i, R_i]$ ($R_i > 0$). -/
theorem fejerBoxWeight4_le_one {R : Fin 4 → ℝ} (hR : ∀ i, 0 < R i)
    {α : Fin 4 → ℝ} (hα : ∀ i, α i ∈ Icc (-R i) (R i)) : fejerBoxWeight4 R α ≤ 1 :=
  (fejerBoxWeight4_eq_mEuclideanBartlettWeight hR hα).symm ▸
    PaperLib.Real.mEuclideanBartlettWeight_le_one R α

/-- Exact 4D Fejér-weighted box integral identity for an exponential sum over $M$. -/
theorem iteratedBoxIntegral4_fejer_norm_sq_eq {ι : Type*} (M : Finset ι)
    (v : ι → Fin 4 → ℝ) {R : Fin 4 → ℝ} (hR : ∀ i, 0 < R i) :
    iteratedBoxIntegral4 R (fun α ↦
      fejerBoxWeight4 R α * ‖∑ m ∈ M, CircleMethod.stdExp (-(α ⬝ᵥ v m))‖ ^ 2) =
      ∑ p ∈ M ×ˢ M, ∏ i : Fin 4, fejerKernelRescaled1D (R i) (v p.1 i - v p.2 i) := by
  refine Complex.ofReal_inj.mp ?_
  rw [iteratedBoxIntegral4_def]
  simp_rw [← integral_complex_ofReal]
  have h_pt : ∀ α : Fin 4 → ℝ, ((fejerBoxWeight4 R α *
      ‖∑ m ∈ M, CircleMethod.stdExp (-(α ⬝ᵥ v m))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ M ×ˢ M, ∏ i : Fin 4, (((1 - |α i| / R i : ℝ) : ℂ) *
        CircleMethod.stdExp (-((v p.1 i - v p.2 i) * α i))) := fun α ↦ by
    simpa [fejerBoxWeight4_def] using
      ofReal_weight_mul_norm_sum_stdExp_sq M (fun _ ↦ 1) v (fun i t ↦ 1 - |t| / R i) α
  simp_rw [h_pt]
  rw [iteratedIntegral4_sum_prod_complex (fun i ↦ volume.restrict (Icc (-R i) (R i))) (M ×ˢ M)
    (fun p i α ↦ ((1 - |α| / R i : ℝ) : ℂ) * CircleMethod.stdExp (-((v p.1 i - v p.2 i) * α)))
    (fun _ _ _ ↦ (by fun_prop : Continuous _).integrableOn_Icc), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (Complex.ofReal_prod _ _).symm ▸
    Finset.prod_congr rfl fun i _ ↦ integral_fejerRescaled_stdExp (hR i) (v p.1 i - v p.2 i)

private theorem neg_dotProduct_neg_comm (x y : Fin 4 → ℝ) : -(x ⬝ᵥ (-y)) = y ⬝ᵥ x := by
  rw [dotProduct_neg, neg_neg, dotProduct_comm]

/-- **Huxley's Fejér kernel spacing inequality (weighted box form)**: for any finite set
$\mathcal{H} \subseteq \kappa$, map $y : \kappa \to \mathrm{Fin}\,4 \to \mathbb{R}$, and positive
box radii $X : \mathrm{Fin}\,4 \to \mathbb{R}$, `LargeSieve.generalFirstSpacingCount` is bounded by
$(\pi^2 / 4)^4 (\prod_j X_j)^{-1}$ times the Fejér-weighted 4D box integral. -/
theorem generalFirstSpacingCount_le_fejer_integral {κ : Type*}
    (ℋ : Finset κ) (y : κ → Fin 4 → ℝ) {X : Fin 4 → ℝ} (hX : ∀ j, 0 < X j) :
    (generalFirstSpacingCount ℋ y X : ℝ) ≤
      (Real.pi ^ 2 / 4) ^ 4 * (∏ j : Fin 4, X j)⁻¹ *
        iteratedBoxIntegral4 X (fun z ↦
          fejerBoxWeight4 X z * ‖∑ h ∈ ℋ, CircleMethod.stdExp (y h ⬝ᵥ z)‖ ^ 2) := by
  classical
  set cX : ℝ := ∏ j : Fin 4, (4 / Real.pi ^ 2 * X j)
  have h_prod_pos : 0 < cX := Finset.prod_pos fun j _ ↦ mul_pos (by positivity) (hX j)
  have h_card : (generalFirstSpacingCount ℋ y X : ℝ) * cX ≤
      ∑ p ∈ ℋ ×ˢ ℋ, ∏ j : Fin 4, fejerKernelRescaled1D (X j) ((-y p.1) j - (-y p.2) j) := by
    rw [generalFirstSpacingCount_def, ← nsmul_eq_mul, ← Finset.sum_const cX]
    have h_sub : generalFirstSpacingPairs ℋ y X ⊆ ℋ ×ˢ ℋ := fun p hp ↦
      Finset.mem_product.mpr (mem_generalFirstSpacingPairs.mp hp).1
    refine (Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p _ _ ↦
      Finset.prod_nonneg fun j _ ↦ fejerKernelRescaled1D_nonneg (hX j) _).trans' ?_
    refine Finset.sum_le_sum fun p hp ↦ Finset.prod_le_prod₀
      (fun j _ ↦ mul_nonneg (by positivity) (hX j).le) fun j _ ↦ ?_
    rw [mem_generalFirstSpacingPairs] at hp
    refine four_div_pi_sq_mul_le_fejerKernelRescaled1D (hX j) ?_
    rw [show (-y p.1) j - (-y p.2) j = -(y p.1 j - y p.2 j) by simp only [Pi.neg_apply]; ring,
      abs_neg, one_div]
    exact (hp.2 j).le
  rw [← iteratedBoxIntegral4_fejer_norm_sq_eq ℋ (fun h ↦ -y h) hX] at h_card
  simp_rw [neg_dotProduct_neg_comm] at h_card
  have h_prod_eq : cX = (4 / Real.pi ^ 2) ^ 4 * ∏ j : Fin 4, X j := by
    dsimp only [cX]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_inv : ((4 / Real.pi ^ 2) ^ 4 * ∏ j : Fin 4, X j)⁻¹ =
      (Real.pi ^ 2 / 4) ^ 4 * (∏ j : Fin 4, X j)⁻¹ := by field_simp [Real.pi_ne_zero]
  calc (generalFirstSpacingCount ℋ y X : ℝ)
      = ((generalFirstSpacingCount ℋ y X : ℝ) * cX) * cX⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ h_prod_pos.ne', mul_one]
    _ ≤ iteratedBoxIntegral4 X (fun z ↦
          fejerBoxWeight4 X z * ‖∑ h ∈ ℋ, CircleMethod.stdExp (y h ⬝ᵥ z)‖ ^ 2) * cX⁻¹ :=
        mul_le_mul_of_nonneg_right h_card (inv_nonneg.mpr h_prod_pos.le)
    _ = _ := by rw [h_prod_eq, h_inv, mul_comm]

private lemma setIntegral_Icc_mono_of_nonneg {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) (hgi : IntegrableOn g (Icc a b) volume)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    ∫ x in Icc a b, f x ≤ ∫ x in Icc a b, g x :=
  MeasureTheory.integral_mono_of_nonneg
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hf)) hgi
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hfg))

private noncomputable def pairCoordStdExp {ι : Type*} (v : ι → Fin 4 → ℝ)
    (p : ι × ι) (i : Fin 4) (t : ℝ) : ℂ :=
  CircleMethod.stdExp (-((v p.1 i - v p.2 i) * t))

private lemma integrableOn_pairCoordStdExp {ι : Type*} (v : ι → Fin 4 → ℝ)
    (p : ι × ι) (i : Fin 4) (a b : ℝ) :
    Integrable (pairCoordStdExp v p i) (volume.restrict (Icc a b)) :=
  (by change Continuous fun t : ℝ ↦ CircleMethod.stdExp (-((v p.1 i - v p.2 i) * t))
      fun_prop : Continuous _).integrableOn_Icc

private lemma ofReal_setIntegral_norm_sum_stdExp_sq {ι : Type*}
    (M : Finset ι) (v : ι → Fin 4 → ℝ) (a₃ b₃ α₀ α₁ α₂ : ℝ) :
    ((∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ M ×ˢ M, (pairCoordStdExp v p 0 α₀ * pairCoordStdExp v p 1 α₁) *
        (pairCoordStdExp v p 2 α₂ * ∫ α₃ in Icc a₃ b₃, pairCoordStdExp v p 3 α₃) := by
  have h0 : ∀ α₃ : ℝ, ((‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ M ×ˢ M, (pairCoordStdExp v p 0 α₀ * pairCoordStdExp v p 1 α₁ *
        pairCoordStdExp v p 2 α₂) * (pairCoordStdExp v p 3 α₃ * 1) := fun α₃ ↦ by
    have h := ofReal_weight_mul_norm_sum_stdExp_sq M (fun _ ↦ 1) v (fun _ _ ↦ 1) ![α₀, α₁, α₂, α₃]
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one, one_mul,
      mul_one] at h
    exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [pairCoordStdExp]; simp only [map_one]; ring)
  rw [← integral_complex_ofReal]; simp_rw [h0]
  rw [integral_sum_mul_const_complex _ (M ×ˢ M) _ _ (fun p ↦ pairCoordStdExp v p 3)
    fun p _ ↦ integrableOn_pairCoordStdExp v p 3 a₃ b₃]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma ofReal_iteratedIntegral2_norm_sum_stdExp_sq {ι : Type*}
    (M : Finset ι) (v : ι → Fin 4 → ℝ) (a₂ b₂ a₃ b₃ α₀ α₁ : ℝ) :
    ((∫ α₂ in Icc a₂ b₂, ∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ M ×ˢ M, pairCoordStdExp v p 0 α₀ * (pairCoordStdExp v p 1 α₁ *
        ((∫ α₂ in Icc a₂ b₂, pairCoordStdExp v p 2 α₂) *
          ∫ α₃ in Icc a₃ b₃, pairCoordStdExp v p 3 α₃)) := by
  rw [← integral_complex_ofReal]
  simp_rw [ofReal_setIntegral_norm_sum_stdExp_sq M v a₃ b₃ α₀ α₁]
  rw [integral_sum_mul_const_complex _ (M ×ˢ M) _ _ (fun p ↦ pairCoordStdExp v p 2)
    fun p _ ↦ integrableOn_pairCoordStdExp v p 2 a₂ b₂]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_setIntegral_norm_sum_stdExp_sq {ι : Type*}
    (M : Finset ι) (v : ι → Fin 4 → ℝ) (a₃ b₃ α₀ α₁ : ℝ) :
    Continuous fun α₂ : ℝ ↦
      ∫ α₃ in Icc a₃ b₃, ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 := by
  have h_eq : ∀ α₂ : ℝ, ∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 =
      (∑ p ∈ M ×ˢ M, (pairCoordStdExp v p 0 α₀ * pairCoordStdExp v p 1 α₁) *
        (pairCoordStdExp v p 2 α₂ * ∫ α₃ in Icc a₃ b₃, pairCoordStdExp v p 3 α₃)).re := fun α₂ ↦
    (Complex.ofReal_re _).symm.trans
      (congr_arg Complex.re (ofReal_setIntegral_norm_sum_stdExp_sq M v a₃ b₃ α₀ α₁ α₂))
  simp_rw [h_eq]; dsimp only [pairCoordStdExp]; fun_prop

private lemma continuous_iteratedIntegral2_norm_sum_stdExp_sq {ι : Type*}
    (M : Finset ι) (v : ι → Fin 4 → ℝ) (a₂ b₂ a₃ b₃ α₀ : ℝ) :
    Continuous fun α₁ : ℝ ↦ ∫ α₂ in Icc a₂ b₂, ∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 := by
  have h_eq : ∀ α₁ : ℝ, ∫ α₂ in Icc a₂ b₂, ∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 =
      (∑ p ∈ M ×ˢ M, pairCoordStdExp v p 0 α₀ * (pairCoordStdExp v p 1 α₁ *
        ((∫ α₂ in Icc a₂ b₂, pairCoordStdExp v p 2 α₂) *
          ∫ α₃ in Icc a₃ b₃, pairCoordStdExp v p 3 α₃))).re := fun α₁ ↦
    (Complex.ofReal_re _).symm.trans
      (congr_arg Complex.re (ofReal_iteratedIntegral2_norm_sum_stdExp_sq M v a₂ b₂ a₃ b₃ α₀ α₁))
  simp_rw [h_eq]; dsimp only [pairCoordStdExp]; fun_prop

private lemma continuous_iteratedIntegral3_norm_sum_stdExp_sq {ι : Type*}
    (M : Finset ι) (v : ι → Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    Continuous fun α₀ : ℝ ↦ ∫ α₁ in Icc a₁ b₁, ∫ α₂ in Icc a₂ b₂, ∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 := by
  have hG1_c : ∀ α₀ : ℝ, ((∫ α₁ in Icc a₁ b₁, ∫ α₂ in Icc a₂ b₂, ∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ M ×ˢ M, pairCoordStdExp v p 0 α₀ * ((∫ α₁ in Icc a₁ b₁, pairCoordStdExp v p 1 α₁) *
        ((∫ α₂ in Icc a₂ b₂, pairCoordStdExp v p 2 α₂) *
          ∫ α₃ in Icc a₃ b₃, pairCoordStdExp v p 3 α₃)) := fun α₀ ↦ by
    rw [← integral_complex_ofReal]
    simp_rw [ofReal_iteratedIntegral2_norm_sum_stdExp_sq M v a₂ b₂ a₃ b₃ α₀]
    rw [integral_sum_mul_const_complex _ (M ×ˢ M) _ _ (fun p ↦ pairCoordStdExp v p 1)
      fun p _ ↦ integrableOn_pairCoordStdExp v p 1 a₁ b₁]
  have h_eq : ∀ α₀ : ℝ, ∫ α₁ in Icc a₁ b₁, ∫ α₂ in Icc a₂ b₂, ∫ α₃ in Icc a₃ b₃,
      ‖∑ m ∈ M, CircleMethod.stdExp (-(![α₀, α₁, α₂, α₃] ⬝ᵥ v m))‖ ^ 2 =
      (∑ p ∈ M ×ˢ M, pairCoordStdExp v p 0 α₀ * ((∫ α₁ in Icc a₁ b₁, pairCoordStdExp v p 1 α₁) *
        ((∫ α₂ in Icc a₂ b₂, pairCoordStdExp v p 2 α₂) *
          ∫ α₃ in Icc a₃ b₃, pairCoordStdExp v p 3 α₃))).re :=
    fun α₀ ↦ (Complex.ofReal_re _).symm.trans (congr_arg Complex.re (hG1_c α₀))
  simp_rw [h_eq]; dsimp only [pairCoordStdExp]; fun_prop

private lemma mem_Icc_vec4 {R : Fin 4 → ℝ} {α₀ α₁ α₂ α₃ : ℝ}
    (h₀ : α₀ ∈ Icc (-R 0) (R 0)) (h₁ : α₁ ∈ Icc (-R 1) (R 1))
    (h₂ : α₂ ∈ Icc (-R 2) (R 2)) (h₃ : α₃ ∈ Icc (-R 3) (R 3)) :
    ∀ i : Fin 4, (![α₀, α₁, α₂, α₃] i) ∈ Icc (-R i) (R i) := by intro i; fin_cases i <;> assumption

private lemma iteratedBoxIntegral4_fejer_nonneg {ι : Type*} (M : Finset ι)
    (v : ι → Fin 4 → ℝ) {R : Fin 4 → ℝ} (hR : ∀ i, 0 < R i) :
    0 ≤ iteratedBoxIntegral4 R (fun α ↦
      fejerBoxWeight4 R α * ‖∑ m ∈ M, CircleMethod.stdExp (-(α ⬝ᵥ v m))‖ ^ 2) := by
  rw [iteratedBoxIntegral4_def]
  exact setIntegral_nonneg measurableSet_Icc fun α₀ h₀ ↦
    setIntegral_nonneg measurableSet_Icc fun α₁ h₁ ↦
      setIntegral_nonneg measurableSet_Icc fun α₂ h₂ ↦
        setIntegral_nonneg measurableSet_Icc fun α₃ h₃ ↦
          mul_nonneg (fejerBoxWeight4_nonneg hR (mem_Icc_vec4 h₀ h₁ h₂ h₃)) (sq_nonneg _)

/-- Dropping the Fejér tent weight $W_R(\alpha) \le 1$ in the 4D box integral. -/
theorem iteratedBoxIntegral4_fejer_le_unweighted {ι : Type*} (M : Finset ι)
    (v : ι → Fin 4 → ℝ) {R : Fin 4 → ℝ} (hR : ∀ i, 0 < R i) :
    iteratedBoxIntegral4 R (fun α ↦
      fejerBoxWeight4 R α * ‖∑ m ∈ M, CircleMethod.stdExp (-(α ⬝ᵥ v m))‖ ^ 2) ≤
      iteratedBoxIntegral4 R (fun α ↦ ‖∑ m ∈ M, CircleMethod.stdExp (-(α ⬝ᵥ v m))‖ ^ 2) := by
  let G : (Fin 4 → ℝ) → ℝ := fun α ↦ ‖∑ m ∈ M, CircleMethod.stdExp (-(α ⬝ᵥ v m))‖ ^ 2
  let F : (Fin 4 → ℝ) → ℝ := fun α ↦ fejerBoxWeight4 R α * G α
  have hF_nn : ∀ {α₀ α₁ α₂ α₃ : ℝ}, α₀ ∈ Icc (-R 0) (R 0) → α₁ ∈ Icc (-R 1) (R 1) →
      α₂ ∈ Icc (-R 2) (R 2) → α₃ ∈ Icc (-R 3) (R 3) → 0 ≤ F ![α₀, α₁, α₂, α₃] :=
    fun h₀ h₁ h₂ h₃ ↦
      mul_nonneg (fejerBoxWeight4_nonneg hR (mem_Icc_vec4 h₀ h₁ h₂ h₃)) (sq_nonneg _)
  have hF_le : ∀ {α₀ α₁ α₂ α₃ : ℝ}, α₀ ∈ Icc (-R 0) (R 0) → α₁ ∈ Icc (-R 1) (R 1) →
      α₂ ∈ Icc (-R 2) (R 2) → α₃ ∈ Icc (-R 3) (R 3) →
      F ![α₀, α₁, α₂, α₃] ≤ G ![α₀, α₁, α₂, α₃] :=
    fun h₀ h₁ h₂ h₃ ↦
      mul_le_of_le_one_left (sq_nonneg _) (fejerBoxWeight4_le_one hR (mem_Icc_vec4 h₀ h₁ h₂ h₃))
  rw [iteratedBoxIntegral4_def, iteratedBoxIntegral4_def]
  exact setIntegral_Icc_mono_of_nonneg
    (fun _ h₀ ↦ setIntegral_nonneg measurableSet_Icc fun _ h₁ ↦
      setIntegral_nonneg measurableSet_Icc fun _ h₂ ↦
        setIntegral_nonneg measurableSet_Icc fun _ h₃ ↦ hF_nn h₀ h₁ h₂ h₃)
    (continuous_iteratedIntegral3_norm_sum_stdExp_sq M v
      (-R 1) (R 1) (-R 2) (R 2) (-R 3) (R 3)).integrableOn_Icc
    fun α₀ h₀ ↦ setIntegral_Icc_mono_of_nonneg
      (fun _ h₁ ↦ setIntegral_nonneg measurableSet_Icc fun _ h₂ ↦
        setIntegral_nonneg measurableSet_Icc fun _ h₃ ↦ hF_nn h₀ h₁ h₂ h₃)
      (continuous_iteratedIntegral2_norm_sum_stdExp_sq M v
        (-R 2) (R 2) (-R 3) (R 3) α₀).integrableOn_Icc
      fun α₁ h₁ ↦ setIntegral_Icc_mono_of_nonneg
        (fun _ h₂ ↦ setIntegral_nonneg measurableSet_Icc fun _ h₃ ↦ hF_nn h₀ h₁ h₂ h₃)
        (continuous_setIntegral_norm_sum_stdExp_sq M v (-R 3) (R 3) α₀ α₁).integrableOn_Icc
        fun α₂ h₂ ↦ setIntegral_Icc_mono_of_nonneg
          (fun _ h₃ ↦ hF_nn h₀ h₁ h₂ h₃)
          ((by fun_prop : Continuous fun α₃ : ℝ ↦ G ![α₀, α₁, α₂, α₃]).integrableOn_Icc)
          fun _ h₃ ↦ hF_le h₀ h₁ h₂ h₃

/-- Unweighted 4D box integral bound for `generalFirstSpacingCount` with $(\pi^2 / 4)^4$. -/
theorem generalFirstSpacingCount_le_unweighted_integral {κ : Type*}
    (ℋ : Finset κ) (y : κ → Fin 4 → ℝ) {X : Fin 4 → ℝ} (hX : ∀ j, 0 < X j) :
    (generalFirstSpacingCount ℋ y X : ℝ) ≤
      (Real.pi ^ 2 / 4) ^ 4 * (∏ j : Fin 4, X j)⁻¹ *
        iteratedBoxIntegral4 X (fun z ↦ ‖∑ h ∈ ℋ, CircleMethod.stdExp (y h ⬝ᵥ z)‖ ^ 2) := by
  have h1 := generalFirstSpacingCount_le_fejer_integral ℋ y hX
  have h2 := iteratedBoxIntegral4_fejer_le_unweighted ℋ (fun h ↦ -y h) hX
  simp_rw [neg_dotProduct_neg_comm] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by positivity) (inv_nonneg.mpr (Finset.prod_nonneg fun j _ ↦ (hX j).le))))

/-- Unweighted 4D box integral bound for `generalFirstSpacingCount` with $(\pi^2 / 2)^4$. -/
theorem generalFirstSpacingCount_le_unweighted_integral_div_two {κ : Type*}
    (ℋ : Finset κ) (y : κ → Fin 4 → ℝ) {X : Fin 4 → ℝ} (hX : ∀ j, 0 < X j) :
    (generalFirstSpacingCount ℋ y X : ℝ) ≤
      (Real.pi ^ 2 / 2) ^ 4 * (∏ j : Fin 4, X j)⁻¹ *
        iteratedBoxIntegral4 X (fun z ↦ ‖∑ h ∈ ℋ, CircleMethod.stdExp (y h ⬝ᵥ z)‖ ^ 2) := by
  have h_nn : 0 ≤ iteratedBoxIntegral4 X
      (fun z ↦ ‖∑ h ∈ ℋ, CircleMethod.stdExp (y h ⬝ᵥ z)‖ ^ 2) := by
    have h1 := (iteratedBoxIntegral4_fejer_nonneg ℋ (fun h ↦ -y h) hX).trans
      (iteratedBoxIntegral4_fejer_le_unweighted ℋ (fun h ↦ -y h) hX)
    simpa only [neg_dotProduct_neg_comm] using h1
  have h_c : (Real.pi ^ 2 / 4) ^ 4 ≤ (Real.pi ^ 2 / 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg Real.pi]) 4
  exact (generalFirstSpacingCount_le_unweighted_integral ℋ y hX).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_c
      (inv_nonneg.mpr (Finset.prod_nonneg fun j _ ↦ (hX j).le))) h_nn)

/-- Huxley's Fejér spacing inequality for `firstSpacingCount` with constant $(\pi^2 / 4)^4$. -/
theorem firstSpacingCount_le_fejer_integral (H : ℕ) {X : Fin 4 → ℝ} (hX : ∀ j, 0 < X j) :
    (firstSpacingCount H X : ℝ) ≤
      (Real.pi ^ 2 / 4) ^ 4 * (∏ j : Fin 4, X j)⁻¹ *
        iteratedBoxIntegral4 X (fun z ↦
          ‖∑ h ∈ tupleBox6 H, CircleMethod.stdExp (bombieriIwaniecTupleVec h ⬝ᵥ z)‖ ^ 2) :=
  generalFirstSpacingCount_le_unweighted_integral (tupleBox6 H) bombieriIwaniecTupleVec hX

/-- Huxley's Fejér spacing inequality for `firstSpacingCount` with constant $(\pi^2 / 2)^4$. -/
theorem firstSpacingCount_le_unweighted_integral_div_two (H : ℕ) {X : Fin 4 → ℝ}
    (hX : ∀ j, 0 < X j) :
    (firstSpacingCount H X : ℝ) ≤
      (Real.pi ^ 2 / 2) ^ 4 * (∏ j : Fin 4, X j)⁻¹ *
        iteratedBoxIntegral4 X (fun z ↦
          ‖∑ h ∈ tupleBox6 H, CircleMethod.stdExp (bombieriIwaniecTupleVec h ⬝ᵥ z)‖ ^ 2) :=
  generalFirstSpacingCount_le_unweighted_integral_div_two (tupleBox6 H) bombieriIwaniecTupleVec hX

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, CircleMethod.stdExp_add, ih, Finset.prod_insert ha]

/-- Sixth-power factorization of the exponential sum over `LargeSieve.tupleBox6`. -/
theorem sum_tupleBox6_stdExp_eq_pow_six (H : ℕ) (z : Fin 4 → ℝ) :
    (∑ h ∈ tupleBox6 H, CircleMethod.stdExp (bombieriIwaniecTupleVec h ⬝ᵥ z)) =
      (∑ h ∈ Finset.Icc 1 H, CircleMethod.stdExp (bombieriIwaniecVec h ⬝ᵥ z)) ^ 6 := by
  have h_term : ∀ h : Fin 6 → ℕ,
      CircleMethod.stdExp (bombieriIwaniecTupleVec h ⬝ᵥ z) =
        ∏ j : Fin 6, CircleMethod.stdExp (bombieriIwaniecVec (h j) ⬝ᵥ z) := fun h ↦ by
    have h_dot : bombieriIwaniecTupleVec h ⬝ᵥ z = ∑ j : Fin 6, (bombieriIwaniecVec (h j) ⬝ᵥ z) := by
      simp only [dotProduct, bombieriIwaniecTupleVec_apply, Finset.sum_mul]; exact Finset.sum_comm
    rw [h_dot, stdExp_sum]
  simp_rw [h_term]; rw [tupleBox6_def]
  rw [← Finset.prod_univ_sum (fun _ : Fin 6 ↦ Finset.Icc 1 H)
    fun _ h ↦ CircleMethod.stdExp (bombieriIwaniecVec h ⬝ᵥ z),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Twelfth-power identity for the squared norm of the sum over `LargeSieve.tupleBox6`. -/
theorem norm_sum_tupleBox6_stdExp_sq (H : ℕ) (z : Fin 4 → ℝ) :
    ‖∑ h ∈ tupleBox6 H, CircleMethod.stdExp (bombieriIwaniecTupleVec h ⬝ᵥ z)‖ ^ 2 =
      ‖∑ h ∈ Finset.Icc 1 H, CircleMethod.stdExp (bombieriIwaniecVec h ⬝ᵥ z)‖ ^ 12 := by
  rw [sum_tupleBox6_stdExp_eq_pow_six, norm_pow, ← pow_mul]

private lemma setIntegral_Icc_neg_half_half_eq_zero_one {f : ℝ → ℝ}
    (hf : Continuous f) (hper : ∀ t : ℝ, f (t + 1) = f t) :
    ∫ t in Icc (-(1 / 2 : ℝ)) (1 / 2), f t = ∫ t in Icc (0 : ℝ) 1, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-(1 / 2)) 0) (hf.intervalIntegrable 0 (1 / 2)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (1 / 2)) (hf.intervalIntegrable (1 / 2) 1)]
  have h_shift : ∫ t in (-(1 / 2 : ℝ))..0, f t = ∫ t in (1 / 2 : ℝ)..1, f t := by
    calc ∫ t in (-(1 / 2 : ℝ))..0, f t
        = ∫ t in (-(1 / 2 : ℝ))..0, f (t + 1) := by simp_rw [hper]
      _ = ∫ t in (-(1 / 2 : ℝ) + 1)..(0 + 1), f t := intervalIntegral.integral_comp_add_right f 1
      _ = ∫ t in (1 / 2 : ℝ)..1, f t := by norm_num
  linarith

private lemma firstSpacingScale_tail_mul_self {H : ℕ} (hH : 0 < H) (Q R : ℝ) :
    ((R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2)) * ((R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2)) =
      R ^ 4 * (H : ℝ) / Q ^ 4 := by
  calc ((R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2)) * ((R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2))
      = (R / Q) ^ 4 * ((H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 2)) := by ring
    _ = R ^ 4 * (H : ℝ) / Q ^ 4 := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hH), add_halves, Real.rpow_one]; ring

/-- **Exact mean-value reduction identity** for `LargeSieve.tupleBox6` at scale
`LargeSieve.firstSpacingScale H Q R` and $\delta = Q^2 / (H^2 R^2)$. -/
theorem fejer_integral_tupleBox6_eq_meanValueIntegralAr
    (H : ℕ) {Q R : ℝ} (hH : 0 < H) (hQ : 0 < Q) (hR : 0 < R) :
    (Real.pi ^ 2 / 2) ^ 4 * (∏ j : Fin 4, firstSpacingScale H Q R j)⁻¹ *
      iteratedBoxIntegral4 (firstSpacingScale H Q R) (fun z ↦
        ‖∑ h ∈ tupleBox6 H, CircleMethod.stdExp (bombieriIwaniecTupleVec h ⬝ᵥ z)‖ ^ 2) =
      (Real.pi ^ 8 / 4) *
        meanValueIntegralAr 6 H (Q ^ 2 / ((H : ℝ) ^ 2 * R ^ 2))
          ((H : ℝ) * (Q ^ 2 / ((H : ℝ) ^ 2 * R ^ 2))) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
  set c : ℝ := (R / Q) ^ 2 * (H : ℝ) ^ ((1 : ℝ) / 2)
  set δ : ℝ := Q ^ 2 / ((H : ℝ) ^ 2 * R ^ 2)
  have hc_pos : 0 < c := by positivity
  have h_c_sq : c * c = R ^ 4 * (H : ℝ) / Q ^ 4 := firstSpacingScale_tail_mul_self hH Q R
  have h_pref : (Real.pi ^ 2 / 2) ^ 4 * (∏ j : Fin 4, firstSpacingScale H Q R j)⁻¹ =
      Real.pi ^ 8 * Q ^ 4 / (4 * (H : ℝ) * R ^ 4) := by
    simp only [Fin.prod_univ_four, firstSpacingScale_zero, firstSpacingScale_one,
      firstSpacingScale_two, firstSpacingScale_three]
    have hcc : (1 : ℝ) / 2 * (1 / 2) * c * c = R ^ 4 * (H : ℝ) / (4 * Q ^ 4) := by
      rw [mul_assoc, h_c_sq]; ring
    rw [hcc]; field_simp [hH_ne, hQ.ne', hR.ne']; ring
  let F12 : (Fin 4 → ℝ) → ℝ := fun z ↦
    ‖∑ h ∈ Finset.Icc 1 H, CircleMethod.stdExp (bombieriIwaniecVec h ⬝ᵥ z)‖ ^ 12
  have h_F12_eq : ∀ z : Fin 4 → ℝ, F12 z = ‖∑ m ∈ tupleBox6 H,
      CircleMethod.stdExp (-(z ⬝ᵥ (-bombieriIwaniecTupleVec m)))‖ ^ 2 := fun z ↦ by
    simp_rw [neg_dotProduct_neg_comm]; exact (norm_sum_tupleBox6_stdExp_sq H z).symm
  have h_dot : ∀ (h : ℕ) (a b d e : ℝ), bombieriIwaniecVec h ⬝ᵥ ![a, b, d, e] =
      (h : ℝ) * a + (h : ℝ) ^ 2 * b + (h : ℝ) ^ ((3 : ℝ) / 2) * d +
        (h : ℝ) ^ ((1 : ℝ) / 2) * e := fun _ _ _ _ _ ↦ by
    simp [dotProduct, Fin.sum_univ_four]
  have h_per0 : ∀ z₀ z₁ z₂ z₃ : ℝ, F12 ![z₀ + 1, z₁, z₂, z₃] = F12 ![z₀, z₁, z₂, z₃] := by
    intro z₀ z₁ z₂ z₃; dsimp only [F12]; congr 2; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [h_dot, h_dot, show (h : ℝ) * (z₀ + 1) + (h : ℝ) ^ 2 * z₁ + (h : ℝ) ^ ((3 : ℝ) / 2) * z₂ +
      (h : ℝ) ^ ((1 : ℝ) / 2) * z₃ = ((h : ℝ) * z₀ + (h : ℝ) ^ 2 * z₁ +
        (h : ℝ) ^ ((3 : ℝ) / 2) * z₂ + (h : ℝ) ^ ((1 : ℝ) / 2) * z₃) + ((h : ℤ) : ℝ) by
      push_cast; ring, CircleMethod.stdExp_add_intCast]
  have h_per1 : ∀ z₀ z₁ z₂ z₃ : ℝ, F12 ![z₀, z₁ + 1, z₂, z₃] = F12 ![z₀, z₁, z₂, z₃] := by
    intro z₀ z₁ z₂ z₃; dsimp only [F12]; congr 2; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [h_dot, h_dot, show (h : ℝ) * z₀ + (h : ℝ) ^ 2 * (z₁ + 1) + (h : ℝ) ^ ((3 : ℝ) / 2) * z₂ +
      (h : ℝ) ^ ((1 : ℝ) / 2) * z₃ = ((h : ℝ) * z₀ + (h : ℝ) ^ 2 * z₁ +
        (h : ℝ) ^ ((3 : ℝ) / 2) * z₂ + (h : ℝ) ^ ((1 : ℝ) / 2) * z₃) + (((h ^ 2 : ℕ) : ℤ) : ℝ) by
      push_cast; ring, CircleMethod.stdExp_add_intCast]
  have h_cont_1 : ∀ z₀ : ℝ, Continuous fun z₁ : ℝ ↦
      ∫ z₂ in Icc (-c) c, ∫ z₃ in Icc (-c) c, F12 ![z₀, z₁, z₂, z₃] := fun z₀ ↦ by
    simpa only [← h_F12_eq] using continuous_iteratedIntegral2_norm_sum_stdExp_sq (tupleBox6 H)
      (fun m ↦ -bombieriIwaniecTupleVec m) (-c) c (-c) c z₀
  have h_cont_0 : Continuous fun z₀ : ℝ ↦
      ∫ z₁ in Icc (0 : ℝ) 1, ∫ z₂ in Icc (-c) c, ∫ z₃ in Icc (-c) c, F12 ![z₀, z₁, z₂, z₃] := by
    simpa only [← h_F12_eq] using continuous_iteratedIntegral3_norm_sum_stdExp_sq (tupleBox6 H)
      (fun m ↦ -bombieriIwaniecTupleVec m) 0 1 (-c) c (-c) c
  have h_shift : iteratedBoxIntegral4 (firstSpacingScale H Q R) (fun z ↦
      ‖∑ h ∈ tupleBox6 H, CircleMethod.stdExp (bombieriIwaniecTupleVec h ⬝ᵥ z)‖ ^ 2) =
      ∫ z₀ in Icc (0 : ℝ) 1, ∫ z₁ in Icc (0 : ℝ) 1, ∫ z₂ in Icc (-c) c, ∫ z₃ in Icc (-c) c,
        F12 ![z₀, z₁, z₂, z₃] := by
    rw [iteratedBoxIntegral4_def]
    simp only [firstSpacingScale_zero, firstSpacingScale_one, firstSpacingScale_two,
      firstSpacingScale_three, norm_sum_tupleBox6_stdExp_sq]
    refine (MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun z₀ _ ↦
      setIntegral_Icc_neg_half_half_eq_zero_one (h_cont_1 z₀) fun z₁ ↦ by simp_rw [h_per1]).trans
      (setIntegral_Icc_neg_half_half_eq_zero_one h_cont_0 fun z₀ ↦ by simp_rw [h_per0])
  have h_phase : ∀ (h : ℕ) (x₀ x₁ x₂ x₃ : ℝ),
      bombieriIwaniecVec h ⬝ᵥ ![x₀, x₁, c * x₂, c * x₃] =
        meanValuePhase H δ ((H : ℝ) * δ) h ![x₀, x₁, x₂, x₃] := fun h x₀ x₁ x₂ x₃ ↦ by
    rw [meanValuePhase_def, h_dot, Real.div_rpow (Nat.cast_nonneg h) hH_pos.le,
      Real.div_rpow (Nat.cast_nonneg h) hH_pos.le]
    have hH32_ne : (H : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hH_pos _).ne'
    have hH12_ne : (H : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hH_pos _).ne'
    have hH_pow2 : (H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((3 : ℝ) / 2) = (H : ℝ) ^ 2 := by
      rw [← Real.rpow_add hH_pos]; norm_num
    have h_c1 : δ⁻¹ / (H : ℝ) ^ ((3 : ℝ) / 2) = c := by
      dsimp only [δ, c]; rw [inv_div, ← hH_pow2]; field_simp [hQ.ne', hH32_ne]
    have h_c2 : ((H : ℝ) * δ)⁻¹ / (H : ℝ) ^ ((1 : ℝ) / 2) = c := by
      dsimp only [δ, c]
      rw [show (H : ℝ) * (Q ^ 2 / ((H : ℝ) ^ 2 * R ^ 2)) =
        Q ^ 2 / ((H : ℝ) ^ ((1 : ℝ) / 2) * (H : ℝ) ^ ((1 : ℝ) / 2) * R ^ 2) by
          rw [← Real.rpow_add hH_pos, add_halves, Real.rpow_one]; field_simp [hH_ne], inv_div]
      field_simp [hQ.ne', hH12_ne]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc (h : ℝ) * x₀ + (h : ℝ) ^ 2 * x₁ +
          (h : ℝ) ^ ((3 : ℝ) / 2) * (c * x₂) + (h : ℝ) ^ ((1 : ℝ) / 2) * (c * x₃)
        = (h : ℝ) * x₀ + (h : ℝ) ^ 2 * x₁ +
          (δ⁻¹ / (H : ℝ) ^ ((3 : ℝ) / 2)) * (h : ℝ) ^ ((3 : ℝ) / 2) * x₂ +
          (((H : ℝ) * δ)⁻¹ / (H : ℝ) ^ ((1 : ℝ) / 2)) * (h : ℝ) ^ ((1 : ℝ) / 2) * x₃ := by
          rw [h_c1, h_c2]; ring
      _ = _ := by ring
  have h_F12_res : ∀ x₀ x₁ x₂ x₃ : ℝ, F12 ![x₀, x₁, c * x₂, c * x₃] =
      ‖meanValueExpSum H δ ((H : ℝ) * δ) ![x₀, x₁, x₂, x₃]‖ ^ (2 * 6) := fun x₀ x₁ x₂ x₃ ↦ by
    dsimp only [F12]; rw [meanValueExpSum_def]; simp_rw [h_phase]
  have h_int_res : (∫ z₀ in Icc (0 : ℝ) 1, ∫ z₁ in Icc (0 : ℝ) 1,
      ∫ z₂ in Icc (-c) c, ∫ z₃ in Icc (-c) c, F12 ![z₀, z₁, z₂, z₃]) =
      (c * c) * meanValueIntegralAr 6 H δ ((H : ℝ) * δ) := by
    rw [meanValueIntegralAr_def]
    have h3 : ∀ z₀ z₁ z₂ : ℝ, (∫ z₃ in Icc (-c) c, F12 ![z₀, z₁, z₂, z₃]) =
        c * ∫ x₃ in Icc (-1 : ℝ) 1, F12 ![z₀, z₁, z₂, c * x₃] :=
      fun z₀ z₁ z₂ ↦ setIntegral_Icc_symm_rescale hc_pos fun z₃ ↦ F12 ![z₀, z₁, z₂, z₃]
    have h2 : ∀ z₀ z₁ : ℝ,
        (∫ z₂ in Icc (-c) c, c * ∫ x₃ in Icc (-1 : ℝ) 1, F12 ![z₀, z₁, z₂, c * x₃]) =
          (c * c) * ∫ x₂ in Icc (-1 : ℝ) 1, ∫ x₃ in Icc (-1 : ℝ) 1,
            ‖meanValueExpSum H δ ((H : ℝ) * δ) ![z₀, z₁, x₂, x₃]‖ ^ (2 * 6) := fun z₀ z₁ ↦ by
      rw [setIntegral_Icc_symm_rescale hc_pos, MeasureTheory.integral_const_mul, ← mul_assoc]
      simp_rw [h_F12_res]
    simp_rw [h3, h2, MeasureTheory.integral_const_mul]
  rw [h_pref, h_shift, h_int_res, h_c_sq, ← mul_assoc]
  congr 1; field_simp [hH_ne, hQ.ne', hR.ne']

/-- **Reduction of $A(H, X)$ to $A_6(H; \delta, H\delta)$**: for $H, Q, R > 0$,
`LargeSieve.firstSpacingCount H (LargeSieve.firstSpacingScale H Q R)` is bounded by
$(\pi^8 / 4) A_6(H; \delta, H\delta)$ with $\delta = Q^2 / (H^2 R^2)$. -/
theorem firstSpacingCount_le_pi_pow_eight_div_four_mul_meanValueIntegralAr
    (H : ℕ) {Q R : ℝ} (hH : 0 < H) (hQ : 0 < Q) (hR : 0 < R) :
    (firstSpacingCount H (firstSpacingScale H Q R) : ℝ) ≤
      (Real.pi ^ 8 / 4) *
        meanValueIntegralAr 6 H (Q ^ 2 / ((H : ℝ) ^ 2 * R ^ 2))
          ((H : ℝ) * (Q ^ 2 / ((H : ℝ) ^ 2 * R ^ 2))) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hX : ∀ j : Fin 4, 0 < firstSpacingScale H Q R j := by
    intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      firstSpacingScale_zero, firstSpacingScale_one, firstSpacingScale_two,
      firstSpacingScale_three] <;> positivity
  exact (firstSpacingCount_le_unweighted_integral_div_two H hX).trans_eq
    (fejer_integral_tupleBox6_eq_meanValueIntegralAr H hH hQ hR)

end LargeSieve
