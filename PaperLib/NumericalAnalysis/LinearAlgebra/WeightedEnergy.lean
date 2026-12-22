module

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Basic.Real.Pointwise

/-!
# Weighted Minimum Energy, Sensitivity Bounds, and Rank-1 Schur Augmentation

This module develops the weighted quadratic minimum energy functional
`weightedMinEnergy A b r = sInf {∑ i, r i * x i ^ 2 | A *ᵥ x = b}` over finite-dimensional real
linear systems `A *ᵥ x = b`, its characterization via `Matrix.weightedMinNormSolPinv`,
monotonicity and scaling inequalities, an explicit sensitivity lower bound for weight changes
(Christiano et al. 2011), and the exact rank-1 Schur-complement reduction for an augmented
constraint system `appendRow A g *ᵥ Δ = Sum.elim (0 : m → ℝ) (fun _ ↦ τ)`.

## Main declarations

- **Weighted minimum energy**: `Matrix.weightedMinEnergy`, `Matrix.weightedMinEnergy_def`,
  `Matrix.weightedMinEnergy_nonneg`, `Matrix.weightedMinEnergy_le_of_mulVec_eq`,
  `Matrix.weightedMinEnergy_zero_weights`, `Matrix.weightedMinEnergy_zero_rhs`,
  `Matrix.weightedMinEnergy_eq_weightedMinNormSolPinv`, `Matrix.weightedMinEnergy_mono`,
  `Matrix.weightedMinEnergy_smul`, `Matrix.weightedMinEnergy_add_smul_ge`.
- **Energy-increase lower bound**: `Matrix.weightedMinEnergy_sub_ge`.
- **Rank-1 Schur-complement reduction**: `Matrix.appendRow`, `Matrix.appendRow_def`,
  `Matrix.appendRow_inl`, `Matrix.appendRow_inr`, `Matrix.appendRow_mulVec`,
  `Matrix.appendRow_mulVec_iff`, `Matrix.schurAugmentedDir`, `Matrix.schurAugmentedDir_def`,
  `Matrix.schurAugmentedDir_apply`, `Matrix.schurAugmentedDir_eq_mul`,
  `Matrix.schurAugmentedDir_zero`, `Matrix.schurAugmentedDir_add`,
  `Matrix.schurAugmentedDir_smul`, `Matrix.schurAugmentedDenom`,
  `Matrix.schurAugmentedDenom_def`, `Matrix.mulVec_schurAugmentedDir_eq_zero`,
  `Matrix.schurAugmentedDenom_eq_sum`, `Matrix.schurAugmentedDenom_nonneg`,
  `Matrix.schurAugmentedDenom_eq_zero_iff`, `Matrix.exists_mulVec_appendRow_iff`,
  `Matrix.isLeast_schurAugmentedDir`, `Matrix.weightedMinNormSolPinv_appendRow_eq`,
  `Matrix.weightedMinEnergy_appendRow_eq`.
- **Concrete `Fin 2` witnesses**: `Matrix.weightedMinEnergy_sub_fin_two_witness`,
  `Matrix.schurAugmented_feasible_fin_two_witness`,
  `Matrix.schurAugmented_infeasible_fin_two_witness`.

## References

* Alina Ene, Ta Duy Nguyen, Adrian Vladu, *Improved $\ell_{p}$ Regression via Iteratively
  Reweighted Least Squares*, arXiv:2510.01729 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Weighted Minimum Energy and Basic Properties -/

section WeightedMinEnergy

variable {m n : Type*} [Fintype n]

/-- Minimum weighted quadratic energy `∑ i, r i * x i ^ 2` over all solutions `x` to the
linear system `A *ᵥ x = b`, taking the standard real infimum `0` when the feasible set is
empty or unbounded below. -/
noncomputable def weightedMinEnergy (A : Matrix m n ℝ) (b : m → ℝ) (r : n → ℝ) : ℝ :=
  sInf ((fun x : n → ℝ ↦ ∑ i : n, r i * x i ^ 2) '' {x | A *ᵥ x = b})

/-- Definitional formula for `Matrix.weightedMinEnergy`. -/
theorem weightedMinEnergy_def (A : Matrix m n ℝ) (b : m → ℝ) (r : n → ℝ) :
    weightedMinEnergy A b r =
      sInf ((fun x : n → ℝ ↦ ∑ i : n, r i * x i ^ 2) '' {x | A *ᵥ x = b}) := by
  rfl

private lemma weightedEnergy_nonneg {r : n → ℝ} (hr : ∀ i, 0 ≤ r i) (x : n → ℝ) :
    0 ≤ ∑ i : n, r i * x i ^ 2 :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (sq_nonneg _)

private lemma bddBelow_weightedEnergy_image (A : Matrix m n ℝ) (b : m → ℝ) {r : n → ℝ}
    (hr : ∀ i, 0 ≤ r i) :
    BddBelow ((fun x : n → ℝ ↦ ∑ i : n, r i * x i ^ 2) '' {x | A *ᵥ x = b}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact weightedEnergy_nonneg hr x

/-- Whenever all weights `r i` are nonnegative, `weightedMinEnergy A b r ≥ 0`. -/
theorem weightedMinEnergy_nonneg (A : Matrix m n ℝ) (b : m → ℝ) {r : n → ℝ}
    (hr : ∀ i, 0 ≤ r i) :
    0 ≤ weightedMinEnergy A b r := by
  rw [weightedMinEnergy_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact weightedEnergy_nonneg hr x

/-- Any feasible vector `x` (`A *ᵥ x = b`) provides an upper bound for `weightedMinEnergy A b r`
when `∀ i, 0 ≤ r i`. -/
theorem weightedMinEnergy_le_of_mulVec_eq {A : Matrix m n ℝ} {b : m → ℝ} {r : n → ℝ}
    (hr : ∀ i, 0 ≤ r i) {x : n → ℝ} (hx : A *ᵥ x = b) :
    weightedMinEnergy A b r ≤ ∑ i : n, r i * x i ^ 2 := by
  rw [weightedMinEnergy_def]
  exact csInf_le (bddBelow_weightedEnergy_image A b hr) ⟨x, hx, rfl⟩

private lemma inv_diagonal_eq [DecidableEq n] {w : n → ℝ} (hw : ∀ i, w i ≠ 0) :
    (diagonal w)⁻¹ = diagonal (fun i ↦ (w i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := n) (α := ℝ) using 2
  ext i
  exact mul_inv_cancel₀ (hw i)

private lemma dotProduct_diagonal_mulVec [DecidableEq n] (w x y : n → ℝ) :
    x ⬝ᵥ (diagonal w *ᵥ y) = ∑ i : n, w i * x i * y i := by
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_diagonal_mulVec_self [DecidableEq n] (w x : n → ℝ) :
    x ⬝ᵥ (diagonal w *ᵥ x) = ∑ i : n, w i * x i ^ 2 := by
  rw [dotProduct_diagonal_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For strictly positive weights `r` and consistent `b` (`∃ x, A *ᵥ x = b`),
`weightedMinEnergy A b r` is attained by `weightedMinNormSolPinv (diagonal (fun i ↦ (r i)⁻¹)) A b`.
-/
theorem weightedMinEnergy_eq_weightedMinNormSolPinv [Fintype m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {r : n → ℝ}
    (hr : ∀ i, 0 < r i) (hb : ∃ x : n → ℝ, A *ᵥ x = b) :
    weightedMinEnergy A b r =
      ∑ i : n, r i * weightedMinNormSolPinv (diagonal (fun j ↦ (r j)⁻¹)) A b i ^ 2 := by
  let W : Matrix n n ℝ := diagonal (fun j ↦ (r j)⁻¹)
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun j ↦ inv_pos.mpr (hr j)
  have hWinv : W⁻¹ = diagonal r := by
    have h := inv_diagonal_eq (w := fun j ↦ (r j)⁻¹) fun j ↦ inv_ne_zero (hr j).ne'
    simpa only [inv_inv] using h
  have hquad : ∀ x : n → ℝ, x ⬝ᵥ (W⁻¹ *ᵥ x) = ∑ i : n, r i * x i ^ 2 := by
    intro x
    rw [hWinv, dotProduct_diagonal_mulVec_self]
  have hleast := isLeast_weightedNormSq_weightedMinNormSolPinv hW A hb
  dsimp only at hleast
  simp only [hquad] at hleast
  rw [weightedMinEnergy_def]
  exact hleast.csInf_eq

/-- Monotonicity of `weightedMinEnergy` in the weights `r ≤ r'` when `∀ i, 0 ≤ r i`. -/
theorem weightedMinEnergy_mono (A : Matrix m n ℝ) (b : m → ℝ) {r r' : n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrr' : ∀ i, r i ≤ r' i) :
    weightedMinEnergy A b r ≤ weightedMinEnergy A b r' := by
  by_cases hb : ∃ x : n → ℝ, A *ᵥ x = b
  · obtain ⟨x₀, hx₀⟩ := hb
    rw [weightedMinEnergy_def A b r']
    refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine (weightedMinEnergy_le_of_mulVec_eq hr hx).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrr' i) (sq_nonneg _)
  · have hemp : {x : n → ℝ | A *ᵥ x = b} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      hb ⟨x, hx⟩
    simp only [weightedMinEnergy_def, hemp, Set.image_empty, Real.sInf_empty, le_refl]

open scoped Pointwise in
/-- Positive homogeneity of `weightedMinEnergy` under nonnegative scalar scaling of weights. -/
theorem weightedMinEnergy_smul (A : Matrix m n ℝ) (b : m → ℝ) (r : n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    weightedMinEnergy A b (c • r) = c * weightedMinEnergy A b r := by
  have himg :
      ((fun x : n → ℝ ↦ ∑ i : n, (c • r) i * x i ^ 2) '' {x | A *ᵥ x = b}) =
        c • ((fun x : n → ℝ ↦ ∑ i : n, r i * x i ^ 2) '' {x | A *ᵥ x = b}) := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, Pi.smul_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨∑ i : n, r i * x i ^ 2, ⟨x, hx, rfl⟩, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  rw [weightedMinEnergy_def, himg, Real.sInf_smul_of_nonneg hc, smul_eq_mul,
    ← weightedMinEnergy_def]

/-- Scaling-addition lower bound: for `1 ≤ c` and nonnegative weights `r, θ`,
`c⁻¹ * weightedMinEnergy A b (r + θ) ≤ weightedMinEnergy A b (c⁻¹ • r + θ)`. -/
theorem weightedMinEnergy_add_smul_ge (A : Matrix m n ℝ) (b : m → ℝ) {r θ : n → ℝ} {c : ℝ}
    (hc : 1 ≤ c) (hr : ∀ i, 0 ≤ r i) (hθ : ∀ i, 0 ≤ θ i) :
    c⁻¹ * weightedMinEnergy A b (r + θ) ≤ weightedMinEnergy A b (c⁻¹ • r + θ) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hc_inv_nonneg : 0 ≤ c⁻¹ := inv_nonneg.mpr hc_pos.le
  have hc_inv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  rw [← weightedMinEnergy_smul A b (r + θ) hc_inv_nonneg]
  refine weightedMinEnergy_mono A b ?_ ?_
  · intro i
    exact mul_nonneg hc_inv_nonneg (add_nonneg (hr i) (hθ i))
  · intro i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
    exact add_le_add_right (mul_le_of_le_one_left (hθ i) hc_inv_le) _

/-- Zero weights yield zero minimum weighted energy. -/
@[simp, grind =]
theorem weightedMinEnergy_zero_weights (A : Matrix m n ℝ) (b : m → ℝ) :
    weightedMinEnergy A b 0 = 0 := by
  have h := weightedMinEnergy_smul A b 0 (c := 0) le_rfl
  simpa only [zero_smul, zero_mul] using h

/-- Homogeneous right-hand side `b = 0` yields zero minimum weighted energy for nonnegative
weights. -/
theorem weightedMinEnergy_zero_rhs (A : Matrix m n ℝ) {r : n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    weightedMinEnergy A 0 r = 0 := by
  refine le_antisymm ?_ (weightedMinEnergy_nonneg A 0 hr)
  have hle := weightedMinEnergy_le_of_mulVec_eq hr (mulVec_zero A)
  simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero] using hle

end WeightedMinEnergy

/-! ### 2. Energy-Increase Lower Bound -/

section EnergyLowerBound

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma inv_diagonal_mulVec_weightedMinNormSolPinv [DecidableEq n]
    {r : n → ℝ} (hr : ∀ i, r i ≠ 0) (A : Matrix m n ℝ) (b : m → ℝ) :
    diagonal r *ᵥ weightedMinNormSolPinv (diagonal (fun j ↦ (r j)⁻¹)) A b =
      Aᵀ *ᵥ ((A * diagonal (fun j ↦ (r j)⁻¹) * Aᵀ).pinv *ᵥ b) := by
  rw [weightedMinNormSolPinv_def, mulVec_mulVec,
    show diagonal r * (diagonal (fun j ↦ (r j)⁻¹) * Aᵀ *
        (A * diagonal (fun j ↦ (r j)⁻¹) * Aᵀ).pinv) =
      (diagonal r * diagonal (fun j ↦ (r j)⁻¹)) * Aᵀ *
        (A * diagonal (fun j ↦ (r j)⁻¹) * Aᵀ).pinv by simp only [Matrix.mul_assoc]]
  have hdiag : diagonal r * diagonal (fun j ↦ (r j)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := n) (α := ℝ) using 2
    ext i
    exact mul_inv_cancel₀ (hr i)
  rw [hdiag, Matrix.one_mul, ← mulVec_mulVec]

/-- **Energy-increase lower bound** (Christiano et al. 2011). For strictly positive weight
vectors `r`, `r'` and consistent `b` (`∃ x, A *ᵥ x = b`), letting
`x = weightedMinNormSolPinv (diagonal (fun j ↦ (r j)⁻¹)) A b`, one has
`∑ i, r i * x i ^ 2 * (1 - r i / r' i) ≤ weightedMinEnergy A b r' - weightedMinEnergy A b r`. -/
theorem weightedMinEnergy_sub_ge [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {r r' : n → ℝ}
    (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i) (hb : ∃ x : n → ℝ, A *ᵥ x = b) :
    ∑ i : n, r i * weightedMinNormSolPinv (diagonal (fun j ↦ (r j)⁻¹)) A b i ^ 2 *
        (1 - r i / r' i) ≤
      weightedMinEnergy A b r' - weightedMinEnergy A b r := by
  let W : Matrix n n ℝ := diagonal (fun j ↦ (r j)⁻¹)
  let W' : Matrix n n ℝ := diagonal (fun j ↦ (r' j)⁻¹)
  let x : n → ℝ := weightedMinNormSolPinv W A b
  let x' : n → ℝ := weightedMinNormSolPinv W' A b
  have hW : W.PosDef := posDef_diagonal_iff.mpr fun j ↦ inv_pos.mpr (hr j)
  have hW' : W'.PosDef := posDef_diagonal_iff.mpr fun j ↦ inv_pos.mpr (hr' j)
  have hAx : A *ᵥ x = b := mulVec_weightedMinNormSolPinv hW hb
  have hAx' : A *ᵥ x' = b := mulVec_weightedMinNormSolPinv hW' hb
  have horth : (x' - x) ⬝ᵥ (diagonal r *ᵥ x) = 0 := by
    rw [inv_diagonal_mulVec_weightedMinNormSolPinv (fun j ↦ (hr j).ne') A b,
      dotProduct_mulVec, vecMul_transpose, mulVec_sub, hAx', hAx, sub_self, zero_dotProduct]
  have hcross : ∑ i : n, r i * x i * x' i = ∑ i : n, r i * x i ^ 2 := by
    have hsplit : (x' - x) ⬝ᵥ (diagonal r *ᵥ x) =
        (∑ i : n, r i * x i * x' i) - ∑ i : n, r i * x i ^ 2 := by
      simp only [dotProduct, Pi.sub_apply, mulVec_diagonal]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith [horth, hsplit]
  have hsq : 0 ≤ ∑ i : n, r' i * (x' i - (r i / r' i) * x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr' i).le (sq_nonneg _)
  have hexpand : ∑ i : n, r' i * (x' i - (r i / r' i) * x i) ^ 2 =
      (∑ i : n, r' i * x' i ^ 2) - 2 * (∑ i : n, r i * x i * x' i) +
        ∑ i : n, r i ^ 2 / r' i * x i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : r' i ≠ 0 := (hr' i).ne'
    field_simp [hne]
    ring
  have hdiff : ∑ i : n, r i * x i ^ 2 * (1 - r i / r' i) =
      (∑ i : n, r i * x i ^ 2) - ∑ i : n, r i ^ 2 / r' i * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [weightedMinEnergy_eq_weightedMinNormSolPinv hr hb,
    weightedMinEnergy_eq_weightedMinNormSolPinv hr' hb]
  change ∑ i : n, r i * x i ^ 2 * (1 - r i / r' i) ≤
    (∑ i : n, r' i * x' i ^ 2) - ∑ i : n, r i * x i ^ 2
  linarith [hsq, hexpand, hcross, hdiff]

end EnergyLowerBound

/-! ### 3. Rank-1 Augmented Linear System and Schur-Complement Reduction -/

section AppendRow

variable {m n : Type*}

/-- Append a single linear functional row `g : n → ℝ` below `A : Matrix m n ℝ` to form
`fromRows A (of fun _ : Unit ↦ g) : Matrix (m ⊕ Unit) n ℝ`. -/
def appendRow (A : Matrix m n ℝ) (g : n → ℝ) : Matrix (m ⊕ Unit) n ℝ :=
  fromRows A (of fun _ : Unit ↦ g)

/-- Definitional formula for `Matrix.appendRow`. -/
theorem appendRow_def (A : Matrix m n ℝ) (g : n → ℝ) :
    appendRow A g = fromRows A (of fun _ : Unit ↦ g) := by
  rfl

/-- Left block rows of `appendRow A g` equal the rows of `A`. -/
@[simp]
theorem appendRow_inl (A : Matrix m n ℝ) (g : n → ℝ) (i : m) :
    appendRow A g (Sum.inl i) = A i := by
  rfl

/-- Right block row of `appendRow A g` equals `g`. -/
@[simp]
theorem appendRow_inr (A : Matrix m n ℝ) (g : n → ℝ) (u : Unit) :
    appendRow A g (Sum.inr u) = g := by
  rfl

/-- Action of `appendRow A g` on a vector `x : n → ℝ`. -/
@[simp]
theorem appendRow_mulVec [Fintype n] (A : Matrix m n ℝ) (g x : n → ℝ) :
    appendRow A g *ᵥ x = Sum.elim (A *ᵥ x) (fun _ ↦ g ⬝ᵥ x) := by
  ext (i | _) <;> simp [mulVec]

/-- Characterization of `appendRow A g *ᵥ Δ = Sum.elim u (fun _ ↦ τ)` as `A *ᵥ Δ = u` and
`g ⬝ᵥ Δ = τ`. -/
theorem appendRow_mulVec_iff [Fintype n] (A : Matrix m n ℝ) (g Δ : n → ℝ) (u : m → ℝ) (τ : ℝ) :
    appendRow A g *ᵥ Δ = Sum.elim u (fun _ ↦ τ) ↔ A *ᵥ Δ = u ∧ g ⬝ᵥ Δ = τ := by
  rw [appendRow_mulVec]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      simpa using congrFun h (Sum.inl i)
    · simpa using congrFun h (Sum.inr ())
  · rintro ⟨hu, hτ⟩
    ext (i | _)
    · simp [hu]
    · simp [hτ]

end AppendRow

section SchurAugmented

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Schur-complement direction vector
`diagonal d *ᵥ (g - Aᵀ *ᵥ ((A * diagonal d * Aᵀ).pinv *ᵥ (A *ᵥ (diagonal d *ᵥ g))))`
for a rank-1 augmented weighted minimum-norm solve. -/
noncomputable def schurAugmentedDir [DecidableEq n] (A : Matrix m n ℝ) (g d : n → ℝ) :
    n → ℝ :=
  diagonal d *ᵥ (g - Aᵀ *ᵥ ((A * diagonal d * Aᵀ).pinv *ᵥ (A *ᵥ (diagonal d *ᵥ g))))

/-- Definitional formula for `Matrix.schurAugmentedDir`. -/
theorem schurAugmentedDir_def [DecidableEq n] (A : Matrix m n ℝ) (g d : n → ℝ) :
    schurAugmentedDir A g d =
      diagonal d *ᵥ (g - Aᵀ *ᵥ ((A * diagonal d * Aᵀ).pinv *ᵥ (A *ᵥ (diagonal d *ᵥ g)))) := by
  rfl

/-- Coordinatewise formula for `Matrix.schurAugmentedDir`. -/
theorem schurAugmentedDir_apply [DecidableEq n] (A : Matrix m n ℝ) (g d : n → ℝ) (i : n) :
    schurAugmentedDir A g d i =
      d i * (g - Aᵀ *ᵥ ((A * diagonal d * Aᵀ).pinv *ᵥ (A *ᵥ (diagonal d *ᵥ g)))) i := by
  rw [schurAugmentedDir_def, mulVec_diagonal]

/-- Pointwise product form of `Matrix.schurAugmentedDir`. -/
theorem schurAugmentedDir_eq_mul [DecidableEq n] (A : Matrix m n ℝ) (g d : n → ℝ) :
    schurAugmentedDir A g d =
      d * (g - Aᵀ *ᵥ ((A * diagonal d * Aᵀ).pinv *ᵥ (A *ᵥ (diagonal d *ᵥ g)))) := by
  ext i
  exact schurAugmentedDir_apply A g d i

/-- Zero linear functional yields zero Schur-complement direction. -/
@[simp, grind =]
theorem schurAugmentedDir_zero [DecidableEq n] (A : Matrix m n ℝ) (d : n → ℝ) :
    schurAugmentedDir A 0 d = 0 := by
  simp [schurAugmentedDir_def]

/-- Additivity of `schurAugmentedDir` in the linear functional `g`. -/
@[simp, grind =]
theorem schurAugmentedDir_add [DecidableEq n] (A : Matrix m n ℝ) (g₁ g₂ d : n → ℝ) :
    schurAugmentedDir A (g₁ + g₂) d =
      schurAugmentedDir A g₁ d + schurAugmentedDir A g₂ d := by
  simp only [schurAugmentedDir_def, mulVec_add]
  rw [add_sub_add_comm, mulVec_add]

/-- Scalar homogeneity of `schurAugmentedDir` in the linear functional `g`. -/
@[simp, grind =]
theorem schurAugmentedDir_smul [DecidableEq n] (A : Matrix m n ℝ) (a : ℝ) (g d : n → ℝ) :
    schurAugmentedDir A (a • g) d = a • schurAugmentedDir A g d := by
  simp only [schurAugmentedDir_def, mulVec_smul]
  rw [← smul_sub, mulVec_smul]

/-- Schur-complement denominator `g ⬝ᵥ schurAugmentedDir A g d`. -/
noncomputable def schurAugmentedDenom [DecidableEq n] (A : Matrix m n ℝ) (g d : n → ℝ) : ℝ :=
  g ⬝ᵥ schurAugmentedDir A g d

/-- Definitional formula for `Matrix.schurAugmentedDenom`. -/
theorem schurAugmentedDenom_def [DecidableEq n] (A : Matrix m n ℝ) (g d : n → ℝ) :
    schurAugmentedDenom A g d = g ⬝ᵥ schurAugmentedDir A g d := by
  rfl

/-- When `∀ i, 0 < d i`, `schurAugmentedDir A g d` lies in the kernel of `A`. -/
theorem mulVec_schurAugmentedDir_eq_zero [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    A *ᵥ schurAugmentedDir A g d = 0 := by
  let W : Matrix n n ℝ := diagonal d
  have hW : W.PosDef := posDef_diagonal_iff.mpr hd
  calc A *ᵥ schurAugmentedDir A g d
      = A *ᵥ (W *ᵥ (g - Aᵀ *ᵥ ((A * W * Aᵀ).pinv *ᵥ (A *ᵥ (W *ᵥ g))))) := by
          rw [schurAugmentedDir_def]
    _ = A *ᵥ (W *ᵥ g) - ((A * W * Aᵀ) * (A * W * Aᵀ).pinv) *ᵥ (A *ᵥ (W *ᵥ g)) := by
          rw [mulVec_sub W, mulVec_sub A, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
          congr 1
          simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by
          rw [mul_mul_pinv_mul_mulVec_of_mem_range hW A (W *ᵥ g), sub_self]

private lemma inv_diagonal_mulVec_schurAugmentedDir [DecidableEq n]
    {A : Matrix m n ℝ} {g d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ *ᵥ schurAugmentedDir A g d =
      g - Aᵀ *ᵥ ((A * diagonal d * Aᵀ).pinv *ᵥ (A *ᵥ (diagonal d *ᵥ g))) := by
  have hdet : IsUnit (diagonal d).det := (isUnit_iff_isUnit_det _).mp
    (isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).isUnit))
  rw [schurAugmentedDir_def, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

private lemma dotProduct_inv_diagonal_mulVec_schurAugmentedDir [DecidableEq n]
    {A : Matrix m n ℝ} {g d : n → ℝ} (hd : ∀ i, d i ≠ 0) {u : n → ℝ} (hu : A *ᵥ u = 0) :
    u ⬝ᵥ ((diagonal d)⁻¹ *ᵥ schurAugmentedDir A g d) = g ⬝ᵥ u := by
  rw [inv_diagonal_mulVec_schurAugmentedDir hd, dotProduct_sub, dotProduct_mulVec,
    vecMul_transpose, hu, zero_dotProduct, sub_zero, dotProduct_comm]

/-- Quadratic energy identity for the Schur-complement denominator: when `∀ i, 0 < d i`,
`schurAugmentedDenom A g d = ∑ i, (d i)⁻¹ * schurAugmentedDir A g d i ^ 2`. -/
theorem schurAugmentedDenom_eq_sum [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    schurAugmentedDenom A g d = ∑ i : n, (d i)⁻¹ * schurAugmentedDir A g d i ^ 2 := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  rw [schurAugmentedDenom_def,
    ← dotProduct_inv_diagonal_mulVec_schurAugmentedDir hd_ne
      (mulVec_schurAugmentedDir_eq_zero hd),
    inv_diagonal_eq hd_ne, dotProduct_diagonal_mulVec_self]

/-- Nonnegativity of `schurAugmentedDenom A g d` when `∀ i, 0 < d i`. -/
theorem schurAugmentedDenom_nonneg [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    0 ≤ schurAugmentedDenom A g d := by
  rw [schurAugmentedDenom_eq_sum hd]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hd i).le) (sq_nonneg _)

/-- Vanishing characterization of the Schur-complement denominator: for `∀ i, 0 < d i`,
`schurAugmentedDenom A g d = 0` holds if and only if `g` is orthogonal to `ker A`. -/
theorem schurAugmentedDenom_eq_zero_iff [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    schurAugmentedDenom A g d = 0 ↔ ∀ Δ : n → ℝ, A *ᵥ Δ = 0 → g ⬝ᵥ Δ = 0 := by
  constructor
  · intro hden Δ hΔ
    have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
    rw [schurAugmentedDenom_eq_sum hd] at hden
    have hterms : ∀ i ∈ (Finset.univ : Finset n),
        (d i)⁻¹ * schurAugmentedDir A g d i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr (hd i).le) (sq_nonneg _)).mp hden
    have hz : schurAugmentedDir A g d = 0 := by
      ext i
      have hmul := hterms i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hmul with hinv | hsq
      · exact absurd hinv (inv_ne_zero (hd_ne i))
      · exact sq_eq_zero_iff.mp hsq
    rw [← dotProduct_inv_diagonal_mulVec_schurAugmentedDir hd_ne hΔ, hz, mulVec_zero,
      dotProduct_zero]
  · intro hker
    rw [schurAugmentedDenom_def]
    exact hker (schurAugmentedDir A g d) (mulVec_schurAugmentedDir_eq_zero hd)

/-- Feasibility of the rank-1 augmented system
`appendRow A g *ᵥ Δ = Sum.elim (0 : m → ℝ) (fun _ ↦ τ)` for `τ ≠ 0` holds if and only if
`0 < schurAugmentedDenom A g d`. -/
theorem exists_mulVec_appendRow_iff [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) {τ : ℝ} (hτ : τ ≠ 0) :
    (∃ Δ : n → ℝ, appendRow A g *ᵥ Δ = Sum.elim (0 : m → ℝ) (fun _ ↦ τ)) ↔
      0 < schurAugmentedDenom A g d := by
  constructor
  · rintro ⟨Δ, hΔ⟩
    obtain ⟨hAΔ, hgΔ⟩ := (appendRow_mulVec_iff A g Δ 0 τ).mp hΔ
    refine lt_of_le_of_ne (schurAugmentedDenom_nonneg hd) ?_
    intro hzero
    have hker := (schurAugmentedDenom_eq_zero_iff hd).mp hzero.symm
    exact hτ (hgΔ ▸ hker Δ hAΔ)
  · intro hden
    refine ⟨(τ / schurAugmentedDenom A g d) • schurAugmentedDir A g d, ?_⟩
    rw [appendRow_mulVec_iff, mulVec_smul, mulVec_schurAugmentedDir_eq_zero hd, smul_zero,
      dotProduct_smul, smul_eq_mul, ← schurAugmentedDenom_def,
      div_mul_cancel₀ _ hden.ne']
    exact ⟨rfl, rfl⟩

private lemma appendRow_mulVec_schurAugmentedDir_scaled [DecidableEq n]
    {A : Matrix m n ℝ} {g d : n → ℝ} (hd : ∀ i, 0 < d i)
    (hden : 0 < schurAugmentedDenom A g d) (τ : ℝ) :
    appendRow A g *ᵥ ((τ / schurAugmentedDenom A g d) • schurAugmentedDir A g d) =
      Sum.elim (0 : m → ℝ) (fun _ ↦ τ) := by
  rw [appendRow_mulVec_iff, mulVec_smul, mulVec_schurAugmentedDir_eq_zero hd, smul_zero,
    dotProduct_smul, smul_eq_mul, ← schurAugmentedDenom_def, div_mul_cancel₀ _ hden.ne']
  exact ⟨rfl, rfl⟩

/-- **Variational optimality of the Schur-complement direction.** When `∀ i, 0 < d i` and
`0 < schurAugmentedDenom A g d`, `(τ / schurAugmentedDenom A g d) • schurAugmentedDir A g d`
minimizes `∑ i, (d i)⁻¹ * Δ i ^ 2` over `{Δ | A *ᵥ Δ = 0 ∧ g ⬝ᵥ Δ = τ}`. -/
theorem isLeast_schurAugmentedDir [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) (hden : 0 < schurAugmentedDenom A g d) (τ : ℝ) :
    let ΔStar := (τ / schurAugmentedDenom A g d) • schurAugmentedDir A g d
    IsLeast ((fun Δ : n → ℝ ↦ ∑ i : n, (d i)⁻¹ * Δ i ^ 2) ''
        {Δ | A *ᵥ Δ = 0 ∧ g ⬝ᵥ Δ = τ})
      (∑ i : n, (d i)⁻¹ * ΔStar i ^ 2) := by
  intro ΔStar
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have hfeas : A *ᵥ ΔStar = 0 ∧ g ⬝ᵥ ΔStar = τ :=
    (appendRow_mulVec_iff A g ΔStar 0 τ).mp
      (appendRow_mulVec_schurAugmentedDir_scaled hd hden τ)
  refine ⟨⟨ΔStar, hfeas, rfl⟩, ?_⟩
  rintro _ ⟨Δ, hΔ, rfl⟩
  dsimp only
  have horth : (Δ - ΔStar) ⬝ᵥ ((diagonal d)⁻¹ *ᵥ ΔStar) = 0 := by
    have hAsub : A *ᵥ (Δ - ΔStar) = 0 := by
      rw [mulVec_sub, hΔ.1, hfeas.1, sub_self]
    have hgsub : g ⬝ᵥ (Δ - ΔStar) = 0 := by
      rw [dotProduct_sub, hΔ.2, hfeas.2, sub_self]
    dsimp [ΔStar]
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_inv_diagonal_mulVec_schurAugmentedDir hd_ne hAsub, hgsub, mul_zero]
  have hW_pos : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd
  have hWinv_symm : (diagonal d)⁻¹ᵀ = (diagonal d)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW_pos.inv.isHermitian.eq
  have horth2 : ΔStar ⬝ᵥ ((diagonal d)⁻¹ *ᵥ (Δ - ΔStar)) = 0 := by
    calc ΔStar ⬝ᵥ ((diagonal d)⁻¹ *ᵥ (Δ - ΔStar))
        = (Δ - ΔStar) ⬝ᵥ ((diagonal d)⁻¹ᵀ *ᵥ ΔStar) := by
            rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
      _ = 0 := by rw [hWinv_symm, horth]
  have hsplit : Δ ⬝ᵥ ((diagonal d)⁻¹ *ᵥ Δ) =
      ΔStar ⬝ᵥ ((diagonal d)⁻¹ *ᵥ ΔStar) +
        (Δ - ΔStar) ⬝ᵥ ((diagonal d)⁻¹ *ᵥ (Δ - ΔStar)) := by
    have hΔ_eq : Δ = ΔStar + (Δ - ΔStar) := (add_sub_cancel ΔStar Δ).symm
    conv_lhs => rw [hΔ_eq]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth, horth2,
      add_zero, zero_add]
  have hnonneg : 0 ≤ (Δ - ΔStar) ⬝ᵥ ((diagonal d)⁻¹ *ᵥ (Δ - ΔStar)) := by
    simpa using hW_pos.inv.posSemidef.dotProduct_mulVec_nonneg (Δ - ΔStar)
  rw [inv_diagonal_eq hd_ne, dotProduct_diagonal_mulVec_self,
    dotProduct_diagonal_mulVec_self] at hsplit
  rw [← inv_diagonal_eq hd_ne] at hsplit
  exact hsplit ▸ le_add_of_nonneg_right hnonneg

/-- **Rank-1 Schur-complement equivalence.** When `∀ i, 0 < d i` and
`0 < schurAugmentedDenom A g d`, the pseudoinverse weighted minimum-norm solve for the
augmented system `appendRow A g *ᵥ Δ = Sum.elim (0 : m → ℝ) (fun _ ↦ τ)` coincides with
`(τ / schurAugmentedDenom A g d) • schurAugmentedDir A g d`. -/
theorem weightedMinNormSolPinv_appendRow_eq [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) (hden : 0 < schurAugmentedDenom A g d) (τ : ℝ) :
    weightedMinNormSolPinv (diagonal d) (appendRow A g) (Sum.elim (0 : m → ℝ) (fun _ ↦ τ)) =
      (τ / schurAugmentedDenom A g d) • schurAugmentedDir A g d := by
  let W : Matrix n n ℝ := diagonal d
  let C : Matrix (m ⊕ Unit) n ℝ := appendRow A g
  let rhs : m ⊕ Unit → ℝ := Sum.elim (0 : m → ℝ) (fun _ ↦ τ)
  let ΔStar : n → ℝ := (τ / schurAugmentedDenom A g d) • schurAugmentedDir A g d
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have hW : W.PosDef := posDef_diagonal_iff.mpr hd
  have hΔStar_feas : C *ᵥ ΔStar = rhs :=
    appendRow_mulVec_schurAugmentedDir_scaled hd hden τ
  have hrhs_feas : ∃ Δ : n → ℝ, C *ᵥ Δ = rhs := ⟨ΔStar, hΔStar_feas⟩
  have hleast_pinv := isLeast_weightedNormSq_weightedMinNormSolPinv hW C hrhs_feas
  dsimp only at hleast_pinv
  have hpStar_feas : C *ᵥ weightedMinNormSolPinv W C rhs = rhs :=
    mulVec_weightedMinNormSolPinv hW hrhs_feas
  have hpStar_split : A *ᵥ weightedMinNormSolPinv W C rhs = 0 ∧
      g ⬝ᵥ weightedMinNormSolPinv W C rhs = τ :=
    (appendRow_mulVec_iff A g _ 0 τ).mp hpStar_feas
  have hleast_schur := isLeast_schurAugmentedDir hd hden τ
  dsimp only at hleast_schur
  have hle₁ : weightedMinNormSolPinv W C rhs ⬝ᵥ (W⁻¹ *ᵥ weightedMinNormSolPinv W C rhs) ≤
      ΔStar ⬝ᵥ (W⁻¹ *ᵥ ΔStar) := hleast_pinv.2 ⟨ΔStar, hΔStar_feas, rfl⟩
  have hle₂ : ΔStar ⬝ᵥ (W⁻¹ *ᵥ ΔStar) ≤
      weightedMinNormSolPinv W C rhs ⬝ᵥ (W⁻¹ *ᵥ weightedMinNormSolPinv W C rhs) := by
    have hle := hleast_schur.2 ⟨weightedMinNormSolPinv W C rhs, hpStar_split, rfl⟩
    simpa only [W, inv_diagonal_eq hd_ne, dotProduct_diagonal_mulVec_self] using hle
  symm
  exact (eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hW hrhs_feas hΔStar_feas).mp
    (le_antisymm hle₂ hle₁)

/-- Exact closed-form weighted minimum energy of the rank-1 augmented system:
`weightedMinEnergy (appendRow A g) (Sum.elim (0 : m → ℝ) (fun _ ↦ τ)) (fun i ↦ (d i)⁻¹)` equals
`τ ^ 2 / schurAugmentedDenom A g d`. -/
theorem weightedMinEnergy_appendRow_eq [DecidableEq n] {A : Matrix m n ℝ} {g d : n → ℝ}
    (hd : ∀ i, 0 < d i) (hden : 0 < schurAugmentedDenom A g d) (τ : ℝ) :
    weightedMinEnergy (appendRow A g) (Sum.elim (0 : m → ℝ) (fun _ ↦ τ)) (fun i ↦ (d i)⁻¹) =
      τ ^ 2 / schurAugmentedDenom A g d := by
  have hinv_pos : ∀ i, 0 < (d i)⁻¹ := fun i ↦ inv_pos.mpr (hd i)
  have hfeas : ∃ Δ : n → ℝ, appendRow A g *ᵥ Δ = Sum.elim (0 : m → ℝ) (fun _ ↦ τ) :=
    ⟨_, appendRow_mulVec_schurAugmentedDir_scaled hd hden τ⟩
  rw [weightedMinEnergy_eq_weightedMinNormSolPinv hinv_pos hfeas]
  simp only [inv_inv, weightedMinNormSolPinv_appendRow_eq hd hden τ, Pi.smul_apply, smul_eq_mul]
  calc ∑ i : n, (d i)⁻¹ * ((τ / schurAugmentedDenom A g d) * schurAugmentedDir A g d i) ^ 2
      = (τ / schurAugmentedDenom A g d) ^ 2 *
          ∑ i : n, (d i)⁻¹ * schurAugmentedDir A g d i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (τ / schurAugmentedDenom A g d) ^ 2 * schurAugmentedDenom A g d := by
        rw [schurAugmentedDenom_eq_sum hd]
    _ = τ ^ 2 / schurAugmentedDenom A g d := by
        field_simp [hden.ne']

end SchurAugmented

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma finTwoGram_eq_of_one_by_two (a b : ℝ) :
    Matrix.of ![![(1 : ℝ), 1]] * diagonal ![a, b] * (Matrix.of ![![(1 : ℝ), 1]])ᵀ =
      Matrix.of ![![a + b]] := by
  ext i j
  fin_cases i; fin_cases j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoGram_inv_of_one_by_two (a b : ℝ) (hab : a + b ≠ 0) :
    (Matrix.of ![![(1 : ℝ), 1]] * diagonal ![a, b] * (Matrix.of ![![(1 : ℝ), 1]])ᵀ)⁻¹ =
      Matrix.of ![![(a + b)⁻¹]] := by
  rw [finTwoGram_eq_of_one_by_two a b]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  field_simp [hab]

private lemma finTwoGram_isUnit_of_one_by_two (a b : ℝ) (hab : a + b ≠ 0) :
    IsUnit (Matrix.of ![![(1 : ℝ), 1]] * diagonal ![a, b] * (Matrix.of ![![(1 : ℝ), 1]])ᵀ) := by
  rw [finTwoGram_eq_of_one_by_two a b]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  rw [det_unique]
  exact Ne.isUnit hab

/-- Concrete `Fin 2` strict energy increase witness: for `A = Matrix.of ![![1, 1]]`,
`b = ![1]`, `r = ![1, 1]`, and `r' = ![2, 4]`, the exact energies are `1 / 2` and `4 / 3`, and
the Christiano et al. lower bound evaluates to `5 / 16 ≤ 4 / 3 - 1 / 2`. -/
theorem weightedMinEnergy_sub_fin_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b : Fin 1 → ℝ := ![1]
    let r : Fin 2 → ℝ := ![1, 1]
    let r' : Fin 2 → ℝ := ![2, 4]
    let x := weightedMinNormSolPinv (diagonal (fun j ↦ (r j)⁻¹)) A b
    (∀ i, 0 < r i) ∧ (∀ i, 0 < r' i) ∧ (∃ v : Fin 2 → ℝ, A *ᵥ v = b) ∧
      weightedMinEnergy A b r = 1 / 2 ∧
      weightedMinEnergy A b r' = 4 / 3 ∧
      ∑ i : Fin 2, r i * x i ^ 2 * (1 - r i / r' i) = 5 / 16 ∧
      weightedMinEnergy A b r < weightedMinEnergy A b r' ∧
      ∑ i : Fin 2, r i * x i ^ 2 * (1 - r i / r' i) ≤
        weightedMinEnergy A b r' - weightedMinEnergy A b r := by
  intro A b r r' x
  have hr : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hr' : ∀ i, 0 < r' i := fun i ↦ by fin_cases i <;> norm_num [r']
  have hb : ∃ v : Fin 2 → ℝ, A *ᵥ v = b := by
    refine ⟨![1, 0], ?_⟩
    ext i; fin_cases i
    simp [A, b, mulVec, dotProduct, Fin.sum_univ_two]
  have hr_inv : (fun j : Fin 2 ↦ (r j)⁻¹) = ![(1 : ℝ), 1] := by
    ext j; fin_cases j <;> norm_num [r]
  have hr'_inv : (fun j : Fin 2 ↦ (r' j)⁻¹) = ![(1 / 2 : ℝ), 1 / 4] := by
    ext j; fin_cases j <;> norm_num [r']
  have hunit1 : IsUnit (A * diagonal ![(1 : ℝ), 1] * Aᵀ) :=
    finTwoGram_isUnit_of_one_by_two 1 1 (by norm_num)
  have hunit2 : IsUnit (A * diagonal ![(1 / 2 : ℝ), 1 / 4] * Aᵀ) :=
    finTwoGram_isUnit_of_one_by_two (1 / 2) (1 / 4) (by norm_num)
  have hx_val : x = ![1 / 2, 1 / 2] := by
    dsimp [x, A]
    rw [hr_inv, weightedMinNormSolPinv_eq_weightedMinNormSol hunit1 b, weightedMinNormSol_def,
      finTwoGram_inv_of_one_by_two 1 1 (by norm_num)]
    ext i; fin_cases i <;>
      simp [A, b, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hx'_val : weightedMinNormSolPinv (diagonal (fun j ↦ (r' j)⁻¹)) A b = ![2 / 3, 1 / 3] := by
    dsimp [A]
    rw [hr'_inv, weightedMinNormSolPinv_eq_weightedMinNormSol hunit2 b, weightedMinNormSol_def,
      finTwoGram_inv_of_one_by_two (1 / 2) (1 / 4) (by norm_num)]
    ext i; fin_cases i <;>
      simp [A, b, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have he1 : weightedMinEnergy A b r = 1 / 2 := by
    rw [weightedMinEnergy_eq_weightedMinNormSolPinv hr hb]
    change ∑ i : Fin 2, r i * x i ^ 2 = 1 / 2
    rw [hx_val, Fin.sum_univ_two]
    norm_num [r]
  have he2 : weightedMinEnergy A b r' = 4 / 3 := by
    rw [weightedMinEnergy_eq_weightedMinNormSolPinv hr' hb, hx'_val, Fin.sum_univ_two]
    norm_num [r']
  have hsum : ∑ i : Fin 2, r i * x i ^ 2 * (1 - r i / r' i) = 5 / 16 := by
    rw [hx_val, Fin.sum_univ_two]
    norm_num [r, r']
  refine ⟨hr, hr', hb, he1, he2, hsum, by linarith, weightedMinEnergy_sub_ge hr hr' hb⟩

/-- Concrete `Fin 2` feasible rank-1 Schur-complement witness: for `A = Matrix.of ![![1, 1]]`,
`g = ![1, 0]`, `d = ![1, 2]`, and `τ = 1`, we have `schurAugmentedDir A g d = ![2 / 3, -2 / 3]`,
`schurAugmentedDenom A g d = 2 / 3 > 0`, and
`weightedMinNormSolPinv (diagonal d) (appendRow A g) (Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ 1)) =
![1, -1]`. -/
theorem schurAugmented_feasible_fin_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let g : Fin 2 → ℝ := ![1, 0]
    let d : Fin 2 → ℝ := ![1, 2]
    let τ : ℝ := 1
    (∀ i, 0 < d i) ∧
      schurAugmentedDir A g d = ![2 / 3, -2 / 3] ∧
      schurAugmentedDenom A g d = 2 / 3 ∧
      0 < schurAugmentedDenom A g d ∧
      (∃ Δ : Fin 2 → ℝ, appendRow A g *ᵥ Δ = Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ τ)) ∧
      weightedMinNormSolPinv (diagonal d) (appendRow A g)
          (Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ τ)) =
        ![1, -1] := by
  intro A g d τ
  have hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hunit : IsUnit (A * diagonal d * Aᵀ) := by
    simpa [A, d] using finTwoGram_isUnit_of_one_by_two 1 2 (by norm_num)
  have hinv : (A * diagonal d * Aᵀ)⁻¹ = Matrix.of ![![(1 + 2 : ℝ)⁻¹]] := by
    simpa [A, d] using finTwoGram_inv_of_one_by_two 1 2 (by norm_num)
  have hAg : A *ᵥ (diagonal d *ᵥ g) = ![1] := by
    ext i; fin_cases i
    simp [A, d, g, mulVec, dotProduct, Fin.sum_univ_two]
  have hdir : schurAugmentedDir A g d = ![2 / 3, -2 / 3] := by
    rw [schurAugmentedDir_def, IsUnit.pinv_eq_inv hunit, hinv, hAg]
    ext i; fin_cases i <;>
      simp [A, g, d, mulVec, dotProduct] <;> norm_num
  have hden : schurAugmentedDenom A g d = 2 / 3 := by
    rw [schurAugmentedDenom_def, hdir, dotProduct, Fin.sum_univ_two]
    norm_num [g]
  have hden_pos : 0 < schurAugmentedDenom A g d := by linarith
  have hsol :
      weightedMinNormSolPinv (diagonal d) (appendRow A g)
          (Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ τ)) =
        ![1, -1] := by
    rw [weightedMinNormSolPinv_appendRow_eq hd hden_pos τ, hdir, hden]
    ext i; fin_cases i <;> simp [τ]
  exact ⟨hd, hdir, hden, hden_pos,
    (exists_mulVec_appendRow_iff hd (by norm_num [τ])).mpr hden_pos, hsol⟩

/-- Concrete `Fin 2` infeasible rank-1 Schur-complement witness: for
`A = Matrix.of ![![1, 1]]`, `g = ![2, 2]`, `d = ![1, 2]`, and `τ = 1`, `g` is orthogonal to
`ker A`, so `schurAugmentedDenom A g d = 0` and
`appendRow A g *ᵥ Δ = Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ 1)` has no solution. -/
theorem schurAugmented_infeasible_fin_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let g : Fin 2 → ℝ := ![2, 2]
    let d : Fin 2 → ℝ := ![1, 2]
    let τ : ℝ := 1
    (∀ i, 0 < d i) ∧
      schurAugmentedDir A g d = 0 ∧
      schurAugmentedDenom A g d = 0 ∧
      ¬ (∃ Δ : Fin 2 → ℝ,
          appendRow A g *ᵥ Δ = Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ τ)) := by
  intro A g d τ
  have hd : ∀ i, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hker : ∀ Δ : Fin 2 → ℝ, A *ᵥ Δ = 0 → g ⬝ᵥ Δ = 0 := by
    intro Δ hΔ
    have h0 := congrFun hΔ 0
    simp only [A, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Pi.zero_apply] at h0
    simp only [g, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hden : schurAugmentedDenom A g d = 0 := (schurAugmentedDenom_eq_zero_iff hd).mpr hker
  have hdir : schurAugmentedDir A g d = 0 := by
    have hsum : ∑ i : Fin 2, (d i)⁻¹ * schurAugmentedDir A g d i ^ 2 = 0 := by
      rw [← schurAugmentedDenom_eq_sum hd, hden]
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr (hd i).le) (sq_nonneg _)).mp hsum
    ext i
    rcases mul_eq_zero.mp (hterms i (Finset.mem_univ i)) with hinv | hsq
    · exact absurd hinv (inv_ne_zero (hd i).ne')
    · exact sq_eq_zero_iff.mp hsq
  have hnofeas : ¬ (∃ Δ : Fin 2 → ℝ,
      appendRow A g *ᵥ Δ = Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ τ)) := by
    rw [exists_mulVec_appendRow_iff hd (by norm_num [τ]), hden]
    exact lt_irrefl 0
  exact ⟨hd, hdir, hden, hnofeas⟩

end Witnesses

end Matrix
