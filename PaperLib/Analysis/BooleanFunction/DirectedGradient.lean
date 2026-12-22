module

public import PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Data.Finset.Sort

/-!
# Directed Hypercube Gradients, $L^1$ Monotonicity Distance, and Thresholding

This module extends the Boolean directed isoperimetry framework of
`PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry` to real-valued and preordered
functions on finite Boolean hypercubes $\Omega_\iota = (\iota \to \mathrm{Bool})$:

1. **Order-valued negative sensitivity and directed gradients**:
   `BooleanFunction.orderNegSensitiveCoords` isolates upward edge violations
   $x_i = \mathrm{false}$ with $f(x^{\oplus i}) < f(x)$ for any preordered codomain, bridging to
   `BooleanFunction.negSensitiveCoords` on Boolean functions via
   `BooleanFunction.orderNegSensitiveCoords_bool_eq`; `BooleanFunction.directedGrad` and
   `BooleanFunction.directedGradL2` quantify the positive downward jump
   $\max(f(x) - f(x^{\oplus i}), 0)$ and its Euclidean norm $\|\nabla^- f(x)\|_2$, identifying
   `directedGradL2 (fun y ↦ (f y).toReal) x` with `Real.sqrt (negSensitivity f x : ℝ)` via
   `BooleanFunction.directedGradL2_toReal_comp`.
2. **Normalized $L^1$ monotonicity distance**: `BooleanFunction.distToMonotoneL1` measures the
   infimal uniform hypercube expectation $\mathbb{E}_x[|f(x) - g(x)|]$ over monotone functions
   $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$, with range-clamped compactness guaranteeing
   monotone minimizers (`BooleanFunction.exists_monotone_distToMonotoneL1_eq`,
   `BooleanFunction.exists_monotone_nonneg_distToMonotoneL1_eq`) and establishing nonnegativity,
   zero-distance monotonicity equivalence, affine invariance, and `cubeCongr` reindexing invariance.
3. **Berman–Raskhodnikova–Yaroslavtsev superlevel thresholding identity**: for $f : (\iota \to
   \mathrm{Bool}) \to [0, 1]$ and `BooleanFunction.thresholdBool`,
   `BooleanFunction.distToMonotoneL1_eq_setIntegral_thresholdBool` and
   `BooleanFunction.distToMonotoneL1_eq_intervalIntegral_thresholdBool` express
   `BooleanFunction.distToMonotoneL1` as the Lebesgue integral of `BooleanFunction.monoDist` over
   $t \in [0, 1]$, specializing on `Bool.toReal` embeddings to
   `BooleanFunction.distToMonotoneL1_toReal_comp`.
4. **Two-coordinate benchmarks**: exact evaluations of `BooleanFunction.monoDist` on parity and
   `BooleanFunction.directedGradL2` on negated `orBool` over $\mathrm{Fin}\,2 \to \mathrm{Bool}$.

## Main declarations

- `BooleanFunction.orderNegSensitiveCoords`, `BooleanFunction.orderNegSensitiveCoords_bool_eq`,
  `BooleanFunction.directedGrad`, `BooleanFunction.directedGradL2`,
  `BooleanFunction.directedGradL2_toReal_comp`: order-valued negative sensitivity, directed
  gradients, and `{0, 1}` embedding bridges.
- `BooleanFunction.distToMonotoneL1`, `BooleanFunction.exists_monotone_distToMonotoneL1_eq`,
  `BooleanFunction.exists_monotone_nonneg_distToMonotoneL1_eq`: $L^1$ distance to monotonicity and
  range-bounded monotone minimizers.
- `BooleanFunction.thresholdBool`, `BooleanFunction.integrableOn_monoDist_thresholdBool`,
  `BooleanFunction.integrableOn_sqrt_negSensitivity_thresholdBool`,
  `BooleanFunction.distToMonotoneL1_eq_setIntegral_thresholdBool`,
  `BooleanFunction.distToMonotoneL1_eq_intervalIntegral_thresholdBool`,
  `BooleanFunction.distToMonotoneL1_toReal_comp`: superlevel thresholding and the BRY integral
  identity.
- `BooleanFunction.monoDist_parity_fin_two`,
  `BooleanFunction.directedGradL2_toReal_comp_not_orBool_false_fin_two`: two-coordinate hypercube
  benchmarks.

## References

* Deeparnab Chakrabarty, Xi Chen, Simeon Ristic, C. Seshadhri, Erik Waingarten, *Monotonicity
  Testing of High-Dimensional Distributions with Subcube Conditioning*, arXiv:2502.16355 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

open scoped BigOperators BooleanFunction

section DirectedGrad

private lemma flipCoord_congr_dec {ι : Type*} (d₁ d₂ : DecidableEq ι) (i : ι) (x : ι → Bool) :
    @flipCoord ι d₁ i x = @flipCoord ι d₂ i x := by
  ext j; simp [@flipCoord_apply ι d₁, @flipCoord_apply ι d₂]

private lemma le_flipCoord_of_false {ι : Type*} [DecidableEq ι] {x : ι → Bool} {i : ι}
    (hx : x i = false) : x ≤ flipCoord i x := fun j ↦ by
  rw [flipCoord_apply]; split_ifs with hji
  · subst hji; simp [hx]
  · exact le_rfl

private lemma cubeCongr_flipCoord {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (i : ι₁) (x : ι₁ → Bool) :
    cubeCongr e (flipCoord i x) = flipCoord (e i) (cubeCongr e x) := by
  ext j
  rw [cubeCongr_apply, flipCoord_apply, flipCoord_apply, cubeCongr_apply, cubeCongr_apply,
    e.symm_apply_apply]
  by_cases hj : j = e i
  · subst hj; simp
  · simp [hj, show e.symm j ≠ i from fun h ↦ hj (by rw [← h, e.apply_symm_apply])]

/-- Coordinates $i \in \iota$ with $x_i = \mathrm{false}$ and $f(x^{\oplus i}) < f(x)$ for a map
$f : (\iota \to \mathrm{Bool}) \to \alpha$ into a preorder. -/
noncomputable def orderNegSensitiveCoords {ι α : Type*} [Fintype ι] [Preorder α]
    (f : (ι → Bool) → α) (x : ι → Bool) : Finset ι := by
  classical exact Finset.univ.filter fun i ↦ x i = false ∧ f (flipCoord i x) < f x

/-- Definitional unfolding of `BooleanFunction.orderNegSensitiveCoords`. -/
lemma orderNegSensitiveCoords_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
    [DecidableLT α] (f : (ι → Bool) → α) (x : ι → Bool) :
    orderNegSensitiveCoords f x =
      Finset.univ.filter fun i ↦ x i = false ∧ f (flipCoord i x) < f x := by
  ext i; dsimp only [orderNegSensitiveCoords]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [flipCoord_congr_dec _ _ i x]

/-- Membership criterion for `BooleanFunction.orderNegSensitiveCoords`. -/
@[simp, grind =]
lemma mem_orderNegSensitiveCoords_iff {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
    {f : (ι → Bool) → α} {x : ι → Bool} {i : ι} :
    i ∈ orderNegSensitiveCoords f x ↔ x i = false ∧ f (flipCoord i x) < f x := by
  dsimp only [orderNegSensitiveCoords]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [flipCoord_congr_dec _ _ i x]

/-- Every coordinate in `BooleanFunction.orderNegSensitiveCoords` is sensitive. -/
lemma orderNegSensitiveCoords_subset_sensitiveCoords {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder α] [DecidableEq α] (f : (ι → Bool) → α) (x : ι → Bool) :
    orderNegSensitiveCoords f x ⊆ sensitiveCoords f x := fun _ hi ↦
  mem_sensitiveCoords_iff.mpr (ne_of_gt (mem_orderNegSensitiveCoords_iff.mp hi).2)

/-- Monotone functions have empty `BooleanFunction.orderNegSensitiveCoords`. -/
lemma orderNegSensitiveCoords_eq_empty_of_monotone {ι α : Type*} [Fintype ι] [Preorder α]
    {f : (ι → Bool) → α} (hf : Monotone f) (x : ι → Bool) :
    orderNegSensitiveCoords f x = ∅ := by
  classical
  ext i; simp only [mem_orderNegSensitiveCoords_iff, Finset.notMem_empty, iff_false, not_and]
  exact fun hx ↦ not_lt_of_ge (hf (le_flipCoord_of_false hx))

/-- On Boolean functions, `BooleanFunction.orderNegSensitiveCoords` agrees with
`BooleanFunction.negSensitiveCoords`. -/
lemma orderNegSensitiveCoords_bool_eq {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (x : ι → Bool) : orderNegSensitiveCoords f x = negSensitiveCoords f x := by
  classical
  ext i
  rw [mem_orderNegSensitiveCoords_iff, mem_negSensitiveCoords_iff_eq]
  refine and_congr_right fun _ ↦ ?_
  cases f (flipCoord i x) <;> cases f x <;> decide

/-- Directed coordinate gradient $\max(f(x) - f(x^{\oplus i}), 0)\,\mathbf{1}_{x_i =
\mathrm{false}}$. -/
noncomputable def directedGrad {ι : Type*} (f : (ι → Bool) → ℝ) (x : ι → Bool) (i : ι) : ℝ := by
  classical exact if x i = false then max (f x - f (flipCoord i x)) 0 else 0

/-- Unapplied unfolding of `BooleanFunction.directedGrad` at input $x$. -/
lemma directedGrad_def {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    directedGrad f x = fun i ↦ if x i = false then max (f x - f (flipCoord i x)) 0 else 0 := by
  ext i; dsimp only [directedGrad]; rw [flipCoord_congr_dec _ _ i x]

/-- Pointwise evaluation of `BooleanFunction.directedGrad`. -/
@[simp, grind =]
lemma directedGrad_apply {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) (i : ι) :
    directedGrad f x i = if x i = false then max (f x - f (flipCoord i x)) 0 else 0 :=
  congr_fun (directedGrad_def f x) i

/-- `BooleanFunction.directedGrad` is everywhere nonnegative. -/
lemma directedGrad_nonneg {ι : Type*} (f : (ι → Bool) → ℝ) (x : ι → Bool) (i : ι) :
    0 ≤ directedGrad f x i := by
  classical
  rw [directedGrad_apply]; split_ifs <;> positivity

/-- `BooleanFunction.directedGrad` vanishes when $x_i = \mathrm{true}$. -/
lemma directedGrad_eq_zero_of_true {ι : Type*} (f : (ι → Bool) → ℝ) {x : ι → Bool} {i : ι}
    (hx : x i = true) : directedGrad f x i = 0 := by classical simp [hx]

/-- Evaluation of `BooleanFunction.directedGrad` when $x_i = \mathrm{false}$. -/
lemma directedGrad_of_false {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ) {x : ι → Bool}
    {i : ι} (hx : x i = false) : directedGrad f x i = max (f x - f (flipCoord i x)) 0 := by
  simp [hx]

/-- `BooleanFunction.directedGrad` vanishes identically for monotone $f$. -/
lemma directedGrad_eq_zero_of_monotone {ι : Type*} {f : (ι → Bool) → ℝ} (hf : Monotone f)
    (x : ι → Bool) (i : ι) : directedGrad f x i = 0 := by
  classical
  rw [directedGrad_apply]; split_ifs with hx
  · exact max_eq_right (sub_nonpos.mpr (hf (le_flipCoord_of_false hx)))
  · rfl

/-- Nonnegative scalar homogeneity of `BooleanFunction.directedGrad`. -/
lemma directedGrad_const_mul {ι : Type*} {α : ℝ} (hα : 0 ≤ α) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) (i : ι) : directedGrad (fun y ↦ α * f y) x i = α * directedGrad f x i := by
  classical
  rw [directedGrad_apply, directedGrad_apply]; split_ifs
  · rw [← mul_sub, mul_max_of_nonneg _ _ hα, mul_zero]
  · rw [mul_zero]

/-- Translation invariance of `BooleanFunction.directedGrad` under adding a constant. -/
lemma directedGrad_add_const {ι : Type*} (f : (ι → Bool) → ℝ) (c : ℝ) (x : ι → Bool) (i : ι) :
    directedGrad (fun y ↦ f y + c) x i = directedGrad f x i := by
  classical simp [add_sub_add_right_eq_sub]

/-- Euclidean norm $\sqrt{\sum_{i \in \iota} (\nabla^-_i f(x))^2}$ of the directed gradient. -/
noncomputable def directedGradL2 {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  Real.sqrt (∑ i : ι, (directedGrad f x i) ^ 2)

/-- Definitional unfolding of `BooleanFunction.directedGradL2`. -/
lemma directedGradL2_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    directedGradL2 f x = Real.sqrt (∑ i : ι, (directedGrad f x i) ^ 2) := by rfl

/-- `BooleanFunction.directedGradL2` is everywhere nonnegative. -/
lemma directedGradL2_nonneg {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    0 ≤ directedGradL2 f x := by rw [directedGradL2_def]; exact Real.sqrt_nonneg _

/-- Squaring `BooleanFunction.directedGradL2` yields the sum of squared coordinate gradients. -/
lemma directedGradL2_sq {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    (directedGradL2 f x) ^ 2 = ∑ i : ι, (directedGrad f x i) ^ 2 := by
  rw [directedGradL2_def]; exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- `BooleanFunction.directedGradL2` vanishes for monotone $f$. -/
lemma directedGradL2_eq_zero_of_monotone {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    (hf : Monotone f) (x : ι → Bool) : directedGradL2 f x = 0 := by
  simp [directedGradL2_def, directedGrad_eq_zero_of_monotone hf]

/-- Nonnegative scalar homogeneity of `BooleanFunction.directedGradL2`. -/
lemma directedGradL2_const_mul {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (f : (ι → Bool) → ℝ)
    (x : ι → Bool) : directedGradL2 (fun y ↦ α * f y) x = α * directedGradL2 f x := by
  rw [directedGradL2_def, directedGradL2_def]
  have hsum : (∑ i : ι, (directedGrad (fun y ↦ α * f y) x i) ^ 2) =
      α ^ 2 * ∑ i : ι, (directedGrad f x i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [directedGrad_const_mul hα, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- Translation invariance of `BooleanFunction.directedGradL2` under adding a constant. -/
lemma directedGradL2_add_const {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (c : ℝ)
    (x : ι → Bool) : directedGradL2 (fun y ↦ f y + c) x = directedGradL2 f x := by
  simp [directedGradL2_def, directedGrad_add_const]

/-- Reindexing equivariance of `BooleanFunction.directedGradL2` along `BooleanFunction.cubeCongr`
for a bijection $e : \iota_1 \simeq \iota_2$. -/
@[simp]
theorem directedGradL2_comp_cubeCongr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (f : (ι₂ → Bool) → ℝ) (x : ι₁ → Bool) :
    directedGradL2 (fun y ↦ f (cubeCongr e y)) x = directedGradL2 f (cubeCongr e x) := by
  classical
  rw [directedGradL2_def, directedGradL2_def]; congr 1
  have hcoord : ∀ i : ι₁,
      directedGrad (fun y ↦ f (cubeCongr e y)) x i = directedGrad f (cubeCongr e x) (e i) :=
    fun i ↦ by
      rw [directedGrad_apply, directedGrad_apply, cubeCongr_flipCoord e i x, cubeCongr_apply,
        e.symm_apply_apply]
  simp_rw [hcoord]; exact e.sum_comp fun j ↦ (directedGrad f (cubeCongr e x) j) ^ 2

/-- Composition of $f : \alpha \to \mathrm{Bool}$ with `Bool.toReal` is monotone if and only if
$f$ is monotone. -/
@[simp]
lemma monotone_toReal_comp_iff {α : Type*} [Preorder α] {f : α → Bool} :
    Monotone (fun x ↦ (f x).toReal) ↔ Monotone f := by
  refine ⟨fun hm x y hxy ↦ ?_, fun hf x y hxy ↦ ?_⟩
  · have h := hm hxy; dsimp only at h
    cases hfx : f x <;> cases hfy : f y
    · exact le_rfl
    · exact Bool.false_le true
    · rw [hfx, hfy, Bool.toReal_true, Bool.toReal_false] at h; linarith
    · exact le_rfl
  · have h := hf hxy; dsimp only
    cases hfx : f x <;> cases hfy : f y
    · exact le_rfl
    · simp only [Bool.toReal_false, Bool.toReal_true]; exact zero_le_one
    · rw [hfx, hfy] at h; exact absurd h (by decide)
    · exact le_rfl

/-- `BooleanFunction.directedGradL2` of the $\{0, 1\}$-valued embedding `x ↦ (f x).toReal` equals
`Real.sqrt (BooleanFunction.negSensitivity f x : ℝ)`. -/
theorem directedGradL2_toReal_comp {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (x : ι → Bool) :
    directedGradL2 (fun y ↦ (f y).toReal) x = Real.sqrt (negSensitivity f x : ℝ) := by
  classical
  rw [directedGradL2_def, negSensitivity_def]; congr 1
  have hterm : ∀ i : ι, (directedGrad (fun y ↦ (f y).toReal) x i) ^ 2 =
      if i ∈ negSensitiveCoords f x then 1 else 0 := fun i ↦ by
    simp only [directedGrad_apply, mem_negSensitiveCoords_iff_eq, Bool.toReal_def]
    cases x i <;> cases f x <;> cases f (flipCoord i x) <;> simp
  simp_rw [hterm]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

end DirectedGrad

section MonotoneDistances

private lemma continuous_sum_finset {κ α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset κ) (F : κ → α → β)
    (hF : ∀ i ∈ s, Continuous (F i)) : Continuous (fun a ↦ ∑ i ∈ s, F i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hF j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Normalized $L^1$ distance from $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ to monotone
functions, $\mathrm{dist}_1(f, \mathcal{M}^{\mathbb{R}}_\iota) := \inf_{g \text{ monotone}}
\mathbb{E}_x[|f(x) - g(x)|]$. -/
noncomputable def distToMonotoneL1 {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) : ℝ :=
  sInf {cubeExpect (fun x ↦ |f x - g x|) | (g : (ι → Bool) → ℝ) (_ : Monotone g)}

/-- Definitional unfolding of `BooleanFunction.distToMonotoneL1`. -/
lemma distToMonotoneL1_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    distToMonotoneL1 f =
      sInf {cubeExpect (fun x ↦ |f x - g x|) | (g : (ι → Bool) → ℝ) (_ : Monotone g)} := by rfl

/-- Upper bound on `BooleanFunction.distToMonotoneL1` against any monotone function $g$. -/
lemma distToMonotoneL1_le_of_monotone {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    {g : (ι → Bool) → ℝ} (hg : Monotone g) :
    distToMonotoneL1 f ≤ cubeExpect (fun x ↦ |f x - g x|) := by
  rw [distToMonotoneL1_def]; refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro _ ⟨_, -, rfl⟩; exact cubeExpect_abs_nonneg _

/-- Attainment of `BooleanFunction.distToMonotoneL1` by a range-bounded monotone minimizer. -/
theorem exists_monotone_distToMonotoneL1_eq {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    ∃ g : (ι → Bool) → ℝ, Monotone g ∧ (∀ x, (⨅ y, f y) ≤ g x ∧ g x ≤ (⨆ y, f y)) ∧
      distToMonotoneL1 f = cubeExpect (fun x ↦ |f x - g x|) := by
  have : Nonempty (ι → Bool) := ⟨fun _ ↦ false⟩
  let m : ℝ := ⨅ y, f y
  let M : ℝ := ⨆ y, f y
  have hlow : ∀ x, m ≤ f x := fun x ↦ ciInf_le (Set.finite_range f).bddBelow x
  have hhigh : ∀ x, f x ≤ M := fun x ↦ le_ciSup (Set.finite_range f).bddAbove x
  have hmM : m ≤ M := (hlow (fun _ ↦ false)).trans (hhigh (fun _ ↦ false))
  let box : Set ((ι → Bool) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m M
  let monoSet : Set ((ι → Bool) → ℝ) := {g | Monotone g}
  have hclosed : IsClosed monoSet := by
    rw [show monoSet = ⋂ (x : ι → Bool) (y : ι → Bool) (_ : x ≤ y), {g | g x ≤ g y} by
      ext g; simp [monoSet, Monotone]]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply x) (continuous_apply y)
  have hK : IsCompact (box ∩ monoSet) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hclosed
  let Φ : ((ι → Bool) → ℝ) → ℝ := fun g ↦ cubeExpect (fun x ↦ |f x - g x|)
  have hΦ : Continuous Φ := by
    simp only [Φ, cubeExpect_def]
    exact (continuous_sum_finset Finset.univ (fun x (g : (ι → Bool) → ℝ) ↦ |f x - g x|) fun x _ ↦
      (continuous_const.sub (continuous_apply x)).abs).div_const _
  obtain ⟨g₀, ⟨hg₀_box, hg₀_mono⟩, hg₀_min⟩ :=
    hK.exists_isMinOn ⟨fun _ ↦ m, fun _ _ ↦ ⟨le_rfl, hmM⟩, monotone_const⟩ hΦ.continuousOn
  refine ⟨g₀, hg₀_mono, fun x ↦ hg₀_box x (Set.mem_univ x),
    le_antisymm (distToMonotoneL1_le_of_monotone f hg₀_mono) ?_⟩
  rw [distToMonotoneL1_def]; refine le_csInf ⟨Φ (fun _ ↦ m), ⟨fun _ ↦ m, monotone_const, rfl⟩⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  let gc : (ι → Bool) → ℝ := fun x ↦ min (max (g x) m) M
  have hgc : gc ∈ box ∩ monoSet :=
    ⟨fun _ _ ↦ ⟨le_min (le_max_right _ _) hmM, min_le_right _ _⟩,
      fun _ _ hxy ↦ min_le_min_right M (max_le_max_right m (hg hxy))⟩
  refine (hg₀_min hgc).trans (cubeExpect_mono fun x ↦ ?_)
  have hlo := hlow x; have hhi := hhigh x; dsimp [gc]
  rcases lt_or_ge (g x) m with hgm | hgm
  · rw [max_eq_right hgm.le, min_eq_left hmM, abs_of_nonneg (sub_nonneg.mpr hlo),
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left hgm]; rcases le_or_gt (g x) M with hgM | hgM
    · rw [min_eq_left hgM]
    · rw [min_eq_right hgM.le, abs_of_nonpos (sub_nonpos.mpr hhi),
        abs_of_nonpos (by linarith)]; linarith

/-- Nonnegative functions admit a nonnegative monotone $L^1$ minimizer. -/
theorem exists_monotone_nonneg_distToMonotoneL1_eq {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∃ g : (ι → Bool) → ℝ, Monotone g ∧ (∀ x, 0 ≤ g x) ∧
      distToMonotoneL1 f = cubeExpect (fun x ↦ |f x - g x|) := by
  have : Nonempty (ι → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨g, hg, hbounds, hdist⟩ := exists_monotone_distToMonotoneL1_eq f
  exact ⟨g, hg, fun x ↦ (le_ciInf hf).trans (hbounds x).1, hdist⟩

/-- `BooleanFunction.distToMonotoneL1` is nonnegative. -/
lemma distToMonotoneL1_nonneg {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    0 ≤ distToMonotoneL1 f := by
  obtain ⟨g, -, -, hdist⟩ := exists_monotone_distToMonotoneL1_eq f; rw [hdist]
  exact cubeExpect_abs_nonneg _

/-- `BooleanFunction.distToMonotoneL1` vanishes if and only if $f$ is monotone. -/
theorem distToMonotoneL1_eq_zero_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} :
    distToMonotoneL1 f = 0 ↔ Monotone f := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ le_antisymm ?_ (distToMonotoneL1_nonneg f)⟩
  · obtain ⟨g, hg, -, hdist⟩ := exists_monotone_distToMonotoneL1_eq f; rw [h0] at hdist
    have hall := (cubeExpect_eq_zero_iff_of_nonneg fun x ↦ abs_nonneg (f x - g x)).mp hdist.symm
    exact (funext fun x ↦ sub_eq_zero.mp (abs_eq_zero.mp (hall x))) ▸ hg
  · simpa using distToMonotoneL1_le_of_monotone f hf

private lemma distToMonotoneL1_const_mul_le {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α)
    (f : (ι → Bool) → ℝ) : distToMonotoneL1 (fun x ↦ α * f x) ≤ α * distToMonotoneL1 f := by
  obtain ⟨g, hg, -, hdist⟩ := exists_monotone_distToMonotoneL1_eq f; rw [hdist]
  refine (distToMonotoneL1_le_of_monotone _
    fun x y hxy ↦ mul_le_mul_of_nonneg_left (hg hxy) hα).trans_eq ?_
  rw [← cubeExpect_smul]
  exact congr_arg cubeExpect (funext fun x ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg hα])

/-- Nonnegative scalar homogeneity of `BooleanFunction.distToMonotoneL1`. -/
lemma distToMonotoneL1_const_mul {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α)
    (f : (ι → Bool) → ℝ) : distToMonotoneL1 (fun x ↦ α * f x) = α * distToMonotoneL1 f := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [distToMonotoneL1_eq_zero_iff.mpr monotone_const]
  · refine le_antisymm (distToMonotoneL1_const_mul_le hα f) ?_
    have h := distToMonotoneL1_const_mul_le (inv_nonneg.mpr hα) (fun x ↦ α * f x)
    rw [show (fun x ↦ α⁻¹ * (α * f x)) = f from funext fun x ↦ inv_mul_cancel_left₀ hα_pos.ne' _]
      at h
    exact (le_inv_mul_iff₀ hα_pos).mp h

/-- Translation invariance of `BooleanFunction.distToMonotoneL1` under adding a constant. -/
lemma distToMonotoneL1_add_const {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (c : ℝ) :
    distToMonotoneL1 (fun x ↦ f x + c) = distToMonotoneL1 f := by
  have hle : ∀ (h : (ι → Bool) → ℝ) (d : ℝ),
      distToMonotoneL1 (fun x ↦ h x + d) ≤ distToMonotoneL1 h := fun h d ↦ by
    obtain ⟨g, hg, -, hdist⟩ := exists_monotone_distToMonotoneL1_eq h; rw [hdist]
    refine (distToMonotoneL1_le_of_monotone _ fun x y hxy ↦ add_le_add_left (hg hxy) d).trans_eq ?_
    simp [add_sub_add_right_eq_sub]
  exact le_antisymm (hle f c) (by simpa using hle (fun x ↦ f x + c) (-c))

/-- Reindexing invariance of `BooleanFunction.distToMonotoneL1` along `BooleanFunction.cubeCongr`
for a bijection $e : \iota_1 \simeq \iota_2$. -/
@[simp]
theorem distToMonotoneL1_comp_cubeCongr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂)
    (f : (ι₂ → Bool) → ℝ) :
    distToMonotoneL1 (fun x ↦ f (cubeCongr e x)) = distToMonotoneL1 f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg, -, hdist⟩ := exists_monotone_distToMonotoneL1_eq f; rw [hdist]
    exact (distToMonotoneL1_le_of_monotone _ (hg.comp (cubeCongr e).monotone)).trans_eq
      (cubeExpect_comp_cubeCongr e fun y ↦ |f y - g y|)
  · obtain ⟨g', hg', -, hdist⟩ :=
      exists_monotone_distToMonotoneL1_eq (fun x ↦ f (cubeCongr e x))
    rw [hdist]
    have hg : Monotone (fun y : ι₂ → Bool ↦ g' ((cubeCongr e).symm y)) :=
      hg'.comp (cubeCongr e).symm.monotone
    refine (distToMonotoneL1_le_of_monotone f hg).trans_eq ?_
    rw [← cubeExpect_comp_cubeCongr e (fun y ↦ |f y - g' ((cubeCongr e).symm y)|)]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    simp

end MonotoneDistances

section Thresholding

/-- Superlevel Boolean threshold $f_{\ge t}(x) := \mathbf{1}_{t \le f(x)}$. -/
noncomputable def thresholdBool (t : ℝ) {α : Type*} (f : α → ℝ) (x : α) : Bool := decide (t ≤ f x)

/-- Unapplied unfolding of `BooleanFunction.thresholdBool`. -/
lemma thresholdBool_def (t : ℝ) {α : Type*} (f : α → ℝ) :
    thresholdBool t f = fun x ↦ decide (t ≤ f x) := by rfl

/-- Pointwise evaluation of `BooleanFunction.thresholdBool`. -/
@[simp, grind =]
lemma thresholdBool_apply (t : ℝ) {α : Type*} (f : α → ℝ) (x : α) :
    thresholdBool t f x = decide (t ≤ f x) := by rfl

/-- `BooleanFunction.thresholdBool` evaluates to `true` if and only if $t \le f(x)$. -/
lemma thresholdBool_eq_true_iff {t : ℝ} {α : Type*} {f : α → ℝ} {x : α} :
    thresholdBool t f x = true ↔ t ≤ f x := by simp

/-- Superlevel thresholding preserves monotonicity at every threshold $t \in \mathbb{R}$. -/
lemma monotone_thresholdBool (t : ℝ) {α : Type*} [Preorder α] {f : α → ℝ} (hf : Monotone f) :
    Monotone (thresholdBool t f) := fun x y hxy ↦ by
  simp only [thresholdBool_apply]
  by_cases htx : t ≤ f x <;> simp [htx, fun h : t ≤ f x ↦ h.trans (hf hxy)]

private lemma mem_unique_grid_Ioo {r : ℕ} {w : Fin (r + 1) → ℝ}
    (hw0 : w 0 = 0) (hwlast : w (Fin.last r) = 1) {t : ℝ}
    (htIcc : t ∈ Set.Icc (0 : ℝ) 1) (htnot : t ∉ Set.range w) :
    ∃ l : Fin r, t ∈ Set.Ioo (w l.castSucc) (w l.succ) := by
  let S : Finset (Fin (r + 1)) := Finset.univ.filter fun j ↦ w j < t
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne (hw0 ▸ htIcc.1) fun h ↦ htnot ⟨0, h⟩⟩⟩
  let j₀ : Fin (r + 1) := S.max' hSne
  have hj₀_lt : w j₀ < t := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.mpr fun hlast : j₀ = Fin.last r ↦
    lt_irrefl t (lt_of_le_of_lt htIcc.2 (hwlast ▸ hlast ▸ hj₀_lt))
  refine ⟨l, hl.symm ▸ hj₀_lt, ?_⟩
  have hnot_lt : ¬ w l.succ < t := fun hlt ↦
    not_lt_of_ge (hl ▸ S.le_max' l.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      l.castSucc_lt_succ
  exact lt_of_le_of_ne (not_lt.mp hnot_lt) fun h ↦ htnot ⟨l.succ, h.symm⟩

private lemma integrableOn_and_integral_finset_sum {κ : Type*} (s : Finset κ)
    (F : κ → ℝ → ℝ) (A : Set ℝ)
    (hF : ∀ k ∈ s, MeasureTheory.IntegrableOn (F k) A MeasureTheory.volume) :
    MeasureTheory.IntegrableOn (fun t ↦ ∑ k ∈ s, F k t) A MeasureTheory.volume ∧
      (∫ t in A, ∑ k ∈ s, F k t) = ∑ k ∈ s, ∫ t in A, F k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    obtain ⟨hu_int, hu_eq⟩ := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have hj_int := hF j (Finset.mem_insert_self j u)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add hu_int, by rw [MeasureTheory.integral_add hj_int hu_int, hu_eq]⟩

private lemma exists_grid_setIntegral_thresholdBool {ι : Type*} (f : (ι → Bool) → ℝ)
    (Ψ : ((ι → Bool) → Bool) → ℝ) (S : Finset ℝ) (hS : ∀ v ∈ S, v ∈ Set.Icc (0 : ℝ) 1)
    (hfS : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 → f x ∈ S) :
    MeasureTheory.IntegrableOn (fun t ↦ Ψ (thresholdBool t f)) (Set.Icc 0 1)
        MeasureTheory.volume ∧
      ∃ (r : ℕ) (w : Fin (r + 1) → ℝ), StrictMono w ∧ w 0 = 0 ∧ (∀ v ∈ S, v ∈ Set.range w) ∧
        (∫ t in Set.Icc (0 : ℝ) 1, Ψ (thresholdBool t f)) =
          ∑ l : Fin r, (w l.succ - w l.castSucc) * Ψ (thresholdBool (w l.succ) f) := by
  let T : Finset ℝ := insert 0 (insert 1 S)
  have h0 : (0 : ℝ) ∈ T := by simp [T]
  have h1 : (1 : ℝ) ∈ T := by simp [T]
  have hTIcc : ∀ v ∈ T, v ∈ Set.Icc (0 : ℝ) 1 := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hS v hv2
  have htwo : 2 ≤ T.card := by
    simpa using Finset.card_le_card (show ({0, 1} : Finset ℝ) ⊆ T from fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'; · exact h0
      · exact (Finset.mem_singleton.mp hv') ▸ h1)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, T.card = r + 1 := ⟨T.card - 1, by omega⟩
  let emb : Fin (r + 1) ↪o ℝ := T.orderEmbOfFin hr
  let w : Fin (r + 1) → ℝ := ⇑emb
  have hw : StrictMono w := emb.strictMono
  have hrange : Set.range w = (T : Set ℝ) := Finset.range_orderEmbOfFin T hr
  have hmem : ∀ i, w i ∈ T := fun i ↦ Finset.mem_coe.mp (hrange ▸ Set.mem_range_self i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i = 0 := Set.mem_range.mp (hrange.symm ▸ Finset.mem_coe.mpr h0)
  obtain ⟨i₁, hi₁⟩ : ∃ i, w i = 1 := Set.mem_range.mp (hrange.symm ▸ Finset.mem_coe.mpr h1)
  have hw0 : w 0 = 0 := by
    rw [← hi₀]; congr 1
    have hle0 : emb i₀ ≤ emb 0 := by change w i₀ ≤ w 0; rw [hi₀]; exact (hTIcc _ (hmem 0)).1
    exact le_antisymm (Fin.zero_le i₀) (emb.map_rel_iff.mp hle0)
  have hwlast : w (Fin.last r) = 1 := by
    rw [← hi₁]; congr 1
    have hle1 : emb (Fin.last r) ≤ emb i₁ := by
      change w (Fin.last r) ≤ w i₁; rw [hi₁]; exact (hTIcc _ (hmem (Fin.last r))).2
    exact le_antisymm (emb.map_rel_iff.mp hle1) (Fin.le_last i₁)
  have hS_range : ∀ v ∈ S, v ∈ Set.range w := fun v hv ↦
    hrange.symm ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
  let piece : Fin r → ℝ → ℝ := fun l ↦
    Set.indicator (Set.Ioo (w l.castSucc) (w l.succ)) (fun _ ↦ Ψ (thresholdBool (w l.succ) f))
  have hsub : ∀ l : Fin r, Set.Ioo (w l.castSucc) (w l.succ) ⊆ Set.Icc 0 1 := fun l t ht ↦
    ⟨(hw0 ▸ hw.monotone (Fin.zero_le l.castSucc)).trans ht.1.le,
      ht.2.le.trans (hwlast ▸ hw.monotone (Fin.le_last l.succ))⟩
  obtain ⟨hstep_int, hstep_eq⟩ := integrableOn_and_integral_finset_sum Finset.univ piece
    (Set.Icc 0 1) fun l _ ↦ ((MeasureTheory.integrableOn_const
      (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo).integrableOn
  have hae : (fun t ↦ Ψ (thresholdBool t f)) =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 1)]
      fun t ↦ ∑ l : Fin r, piece l t := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      ((Set.finite_range w).measure_zero MeasureTheory.volume)] with t htnot htIcc
    obtain ⟨l₀, hl₀⟩ := mem_unique_grid_Ioo hw0 hwlast htIcc htnot
    rw [Finset.sum_eq_single l₀]
    · dsimp [piece]; rw [Set.indicator_of_mem hl₀]; congr 1; ext x
      simp only [thresholdBool_apply, decide_eq_decide]
      refine ⟨fun htx ↦ ?_, fun hwx ↦ hl₀.2.le.trans hwx⟩
      by_contra hlt; push Not at hlt
      have h0le : 0 ≤ f x :=
        (hw0 ▸ hw.monotone (Fin.zero_le l₀.castSucc)).trans (hl₀.1.le.trans htx)
      have hle1 : f x ≤ 1 := hlt.le.trans (hwlast ▸ hw.monotone (Fin.le_last l₀.succ))
      obtain ⟨j, hj⟩ := hS_range _ (hfS x ⟨h0le, hle1⟩)
      have hlt_idx : l₀.castSucc < j := hw.lt_iff_lt.mp (hl₀.1.trans_le (hj ▸ htx))
      exact not_le_of_gt (hj ▸ hlt) (hw.monotone (show l₀.succ ≤ j from hlt_idx))
    · intro l _ hne; dsimp [piece]; refine Set.indicator_of_notMem (fun htl ↦ hne ?_) _
      rcases lt_trichotomy l l₀ with hll | rfl | hll
      · linarith [htl.2, hl₀.1, hw.monotone (show l.succ ≤ l₀.castSucc from hll)]
      · rfl
      · linarith [hl₀.2, htl.1, hw.monotone (show l₀.succ ≤ l.castSucc from hll)]
    · intro habs; exact (habs (Finset.mem_univ l₀)).elim
  refine ⟨hstep_int.congr_fun_ae hae.symm, r, w, hw, hw0, hS_range, ?_⟩
  rw [MeasureTheory.integral_congr_ae hae, hstep_eq]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp [piece]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (hsub l),
    MeasureTheory.setIntegral_const, Real.volume_real_Ioo, smul_eq_mul,
    max_eq_left (sub_nonneg.mpr (hw l.castSucc_lt_succ).le)]

private lemma integrableOn_thresholdBool_comp {ι : Type*} [Finite ι] (f : (ι → Bool) → ℝ)
    (Ψ : ((ι → Bool) → Bool) → ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Ψ (thresholdBool t f))
      (Set.Icc 0 1) MeasureTheory.volume := by
  let _ := Fintype.ofFinite ι
  exact (exists_grid_setIntegral_thresholdBool f Ψ
    ((Finset.univ.image f).filter (· ∈ Set.Icc (0 : ℝ) 1))
    (fun _ hv ↦ (Finset.mem_filter.mp hv).2) fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ x), hx⟩).1

/-- Lebesgue integrability of $t \mapsto \varepsilon(f_{\ge t})$ (`BooleanFunction.monoDist`) on
$[0, 1]$. -/
theorem integrableOn_monoDist_thresholdBool {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ monoDist (thresholdBool t f))
      (Set.Icc 0 1) MeasureTheory.volume :=
  integrableOn_thresholdBool_comp f monoDist

/-- Lebesgue integrability of $t \mapsto \sqrt{\mathrm{sens}^-_{f_{\ge t}}(x)}$ on $[0, 1]$. -/
theorem integrableOn_sqrt_negSensitivity_thresholdBool {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.sqrt (negSensitivity (thresholdBool t f) x : ℝ))
      (Set.Icc 0 1) MeasureTheory.volume :=
  integrableOn_thresholdBool_comp f fun h ↦ Real.sqrt (negSensitivity h x : ℝ)

private lemma grid_telescope_indicator {r : ℕ} {w : Fin (r + 1) → ℝ} (hw : StrictMono w)
    (j : Fin (r + 1)) :
    (∑ l : Fin r, (w l.succ - w l.castSucc) * (if w l.succ ≤ w j then (1 : ℝ) else 0)) =
      w j - w 0 := by
  induction j using Fin.induction with
  | zero => simp [fun l : Fin r ↦ not_le_of_gt (hw (Fin.succ_pos l))]
  | succ m ih =>
    have hsplit : ∀ l : Fin r, (if w l.succ ≤ w m.succ then (1 : ℝ) else 0) =
        (if w l.succ ≤ w m.castSucc then 1 else 0) + (if l = m then 1 else 0) := fun l ↦ by
      simp only [hw.le_iff_le]; by_cases hlm : l = m
      · subst hlm; simp [not_le_of_gt l.castSucc_lt_succ]
      · have hiff : l.succ ≤ m.succ ↔ l.succ ≤ m.castSucc := by
          rw [Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
          exact ⟨fun hle ↦ lt_of_le_of_ne hle hlm, le_of_lt⟩
        simp [hlm, hiff]
    simp_rw [hsplit, mul_add]; rw [Finset.sum_add_distrib, ih]; simp

private lemma grid_telescope_abs_sub {r : ℕ} {w : Fin (r + 1) → ℝ} (hw : StrictMono w)
    (hw0 : w 0 = 0) {a b : ℝ} (ha : a ∈ Set.range w) (hb : b ∈ Set.range w) :
    (∑ l : Fin r, (w l.succ - w l.castSucc) *
      (if decide (w l.succ ≤ a) ≠ decide (w l.succ ≤ b) then (1 : ℝ) else 0)) = |a - b| := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm, ← this j i (le_of_not_ge hij)]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [iff_comm]
  have hwij : w i ≤ w j := hw.monotone hij
  have hterm : ∀ l : Fin r,
      (if decide (w l.succ ≤ w i) ≠ decide (w l.succ ≤ w j) then (1 : ℝ) else 0) =
        (if w l.succ ≤ w j then 1 else 0) - (if w l.succ ≤ w i then 1 else 0) := fun l ↦ by
    by_cases hli : w l.succ ≤ w i
    · simp [hli, hli.trans hwij]
    · by_cases hlj : w l.succ ≤ w j <;> simp [hli, hlj]
  simp_rw [hterm, mul_sub]
  rw [Finset.sum_sub_distrib, grid_telescope_indicator hw j, grid_telescope_indicator hw i, hw0,
    sub_zero, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hwij)]

/-- Berman–Raskhodnikova–Yaroslavtsev thresholding integral identity on $[0, 1]$:
$\mathrm{dist}_1(f, \mathcal{M}^{\mathbb{R}}_\iota) = \int_{[0, 1]} \varepsilon(f_{\ge t})\,
\mathrm{d}t$ for $[0, 1]$-valued $f$. -/
theorem distToMonotoneL1_eq_setIntegral_thresholdBool {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    distToMonotoneL1 f = ∫ t in Set.Icc (0 : ℝ) 1, monoDist (thresholdBool t f) := by
  have : Nonempty (ι → Bool) := ⟨fun _ ↦ false⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨-, r, w, hw, hw0, hS_range, hint_eq⟩ := exists_grid_setIntegral_thresholdBool f
      monoDist (Finset.univ.image f)
      (fun _ hv ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv; exact hf x)
      fun x _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ x)
    rw [hint_eq]
    choose gk hgk_mono hgk_dist using fun l : Fin r ↦
      exists_monotone_boolDist_eq_monoDist (thresholdBool (w l.succ) f)
    let G : (ι → Bool) → ℝ := fun x ↦
      ∑ l : Fin r, (w l.succ - w l.castSucc) * (gk l x).toReal
    have hG_mono : Monotone G := fun x y hxy ↦ Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left ((monotone_toReal_comp_iff.mpr (hgk_mono l)) hxy)
        (sub_nonneg.mpr (hw l.castSucc_lt_succ).le)
    refine (distToMonotoneL1_le_of_monotone f hG_mono).trans ?_
    have hf_rep : ∀ x, f x =
        ∑ l : Fin r, (w l.succ - w l.castSucc) * (thresholdBool (w l.succ) f x).toReal := by
      intro x; obtain ⟨j, hj⟩ := hS_range _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
      simpa [Bool.toReal_def, thresholdBool_apply, ← hj, hw0] using
        (grid_telescope_indicator hw j).symm
    have hpt : ∀ x, |f x - G x| ≤ ∑ l : Fin r, (w l.succ - w l.castSucc) *
        (if thresholdBool (w l.succ) f x ≠ gk l x then (1 : ℝ) else 0) := fun x ↦ by
      have hsub : f x - G x = ∑ l : Fin r, (w l.succ - w l.castSucc) *
          ((thresholdBool (w l.succ) f x).toReal - (gk l x).toReal) := by
        dsimp [G]; conv_lhs => rw [hf_rep x]
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
      rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw l.castSucc_lt_succ).le)]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sub_nonneg.mpr (hw l.castSucc_lt_succ).le)
      rw [Bool.toReal_def, Bool.toReal_def]
      cases thresholdBool (w l.succ) f x <;> cases gk l x <;> norm_num
    refine (cubeExpect_mono hpt).trans_eq ?_
    rw [cubeExpect_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [cubeExpect_smul, ← boolDist_eq_cubeExpect_ne, hgk_dist l]
  · obtain ⟨g, hg_mono, hg_bounds, hdist⟩ := exists_monotone_distToMonotoneL1_eq f
    have hgIcc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨(le_ciInf fun y ↦ (hf y).1).trans (hg_bounds x).1,
        (hg_bounds x).2.trans (ciSup_le fun y ↦ (hf y).2)⟩
    obtain ⟨-, r, w, hw, hw0, hS_range, hint_eq⟩ := exists_grid_setIntegral_thresholdBool f
      monoDist (Finset.univ.image f ∪ Finset.univ.image g)
      (fun _ hv ↦ by
        rcases Finset.mem_union.mp hv with hvf | hvg
        · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hvf; exact hf x
        · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hvg; exact hgIcc x)
      fun x _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
    rw [hint_eq, hdist]
    have hl : ∀ l : Fin r, monoDist (thresholdBool (w l.succ) f) ≤
        cubeExpect (fun x : ι → Bool ↦
          if decide (w l.succ ≤ f x) ≠ decide (w l.succ ≤ g x) then (1 : ℝ) else 0) :=
      fun l ↦ (monoDist_le_of_monotone (monotone_thresholdBool (w l.succ) hg_mono)).trans_eq
        (boolDist_eq_cubeExpect_ne _ _)
    refine (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hl l)
      (sub_nonneg.mpr (hw l.castSucc_lt_succ).le)).trans_eq ?_
    simp_rw [← cubeExpect_smul, ← cubeExpect_sum]
    refine congr_arg cubeExpect (funext fun x ↦ grid_telescope_abs_sub hw hw0
      (hS_range _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ x))))
      (hS_range _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ x)))))

/-- Interval-integral formulation of the thresholding identity on $0..1$. -/
theorem distToMonotoneL1_eq_intervalIntegral_thresholdBool {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    distToMonotoneL1 f = ∫ t in (0 : ℝ)..1, monoDist (thresholdBool t f) := by
  rw [distToMonotoneL1_eq_setIntegral_thresholdBool hf,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Normalized $L^1$ monotonicity distance of `x ↦ (f x).toReal` equals `BooleanFunction.monoDist`
of $f$. -/
theorem distToMonotoneL1_toReal_comp {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    distToMonotoneL1 (fun x ↦ (f x).toReal) = monoDist f := by
  rw [distToMonotoneL1_eq_setIntegral_thresholdBool
      (fun x ↦ ⟨Bool.toReal_nonneg (f x), Bool.toReal_le_one (f x)⟩),
    MeasureTheory.integral_Icc_eq_integral_Ioo]
  have heq : Set.EqOn (fun t : ℝ ↦ monoDist (thresholdBool t (fun x ↦ (f x).toReal)))
      (fun _ ↦ monoDist f) (Set.Ioo 0 1) := fun t ht ↦ by
    have htf : thresholdBool t (fun x ↦ (f x).toReal) = f := by
      ext x; cases hfx : f x
      · simp [thresholdBool_apply, Bool.toReal_def, hfx, not_le_of_gt ht.1]
      · simp [thresholdBool_apply, Bool.toReal_def, hfx, ht.2.le]
    simp [htf]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo heq, MeasureTheory.setIntegral_const,
    Real.volume_real_Ioo, smul_eq_mul]; norm_num

end Thresholding

section Benchmarks

/-- On $\mathrm{Fin}\,2 \to \mathrm{Bool}$, global parity has distance $1 / 4$ to monotonicity. -/
theorem monoDist_parity_fin_two : monoDist (parity (ι := Fin 2)) = 1 / 4 := by
  have hor_mono : Monotone (orBool (ι := Fin 2)) := by decide
  refine le_antisymm ?_ ?_
  · refine (monoDist_le_of_monotone hor_mono).trans_eq ?_
    rw [boolDist_eq_cubeExpect_ne, cubeExpect_def, Fintype.card_fin,
      Subsingleton.elim instFintypeBoolCube Pi.instFintype, Finset.sum_boole]
    have hfil : ((@Finset.univ (Fin 2 → Bool) Pi.instFintype).filter
        fun x ↦ parity x ≠ orBool x).card = 1 := by decide
    rw [hfil]; norm_num
  · obtain ⟨g, hg, hdist⟩ := exists_monotone_boolDist_eq_monoDist (parity (ι := Fin 2))
    rw [← hdist, boolDist_eq_cubeExpect_ne, cubeExpect_def, Fintype.card_fin,
      Subsingleton.elim instFintypeBoolCube Pi.instFintype]
    have hnot : ¬ Monotone (parity (ι := Fin 2)) := by decide
    have hex : ∃ x : Fin 2 → Bool, parity x ≠ g x := by
      by_contra hall; push Not at hall; exact hnot (funext hall ▸ hg)
    obtain ⟨x, hx⟩ := hex
    have h1 : (1 : ℝ) ≤ ∑ y : Fin 2 → Bool, if parity y ≠ g y then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      have hpos : 1 ≤ (Finset.univ.filter fun y : Fin 2 → Bool ↦ parity y ≠ g y).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      exact_mod_cast hpos
    linarith

/-- On $\mathrm{Fin}\,2 \to \mathrm{Bool}$, $x \mapsto (\neg\,\mathrm{OR}_2(x)).\mathrm{toReal}$ has
directed $\ell_2$ gradient $\sqrt{2}$ at the all-`false` input. -/
theorem directedGradL2_toReal_comp_not_orBool_false_fin_two :
    directedGradL2 (fun x : Fin 2 → Bool ↦ (!orBool x).toReal) (fun _ ↦ false) = Real.sqrt 2 := by
  rw [directedGradL2_toReal_comp, negSensitivity_def]
  have huniv : negSensitiveCoords (fun x : Fin 2 → Bool ↦ !orBool x) (fun _ ↦ false) =
      Finset.univ := by
    ext i
    simp only [mem_negSensitiveCoords_iff_eq, Finset.mem_univ, iff_true, true_and, orBool_false,
      Bool.not_false]
    rw [orBool_eq_true_of_eq_true (i := i) (by simp)]; decide
  rw [huniv]; simp

end Benchmarks

end BooleanFunction
