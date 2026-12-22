module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Rounding, Product Perturbations, Summation, and Inner Products

This module develops foundational forward rounding-error analysis in the standard IEEE-style model
$\mathrm{fl}(x) = x(1 + \delta)$ with $|\delta| \le u$ (following Higham's *Accuracy and
Stability of Numerical Algorithms*, Chapter 3). It provides:

1. **Standard floating-point rounding** (`IsFloatRound`, `flAdd`, `flSub`, `flMul`):
   relative-error predicates, elementary arithmetic operations, exact perturbation bounds, and
   non-vacuity witnesses.
2. **Binomial quadratic remainders and product perturbations** (`binomQuadRem`, `binomQuadCoeff`,
   `abs_prod_one_add_sub_one_le`, `exists_theta_prod_one_add`, `perturbedMulQuadRem`,
   `abs_mul_sub_perturbedMul_le`): exact separation of $(1 + u)^k - 1 = k u + O(u^2)$ with
   explicit monotone nonneg quadratic coefficients, Higham's product lemma, and second-order
   perturbed multiplication bounds.
3. **Left-to-right floating-point summation** (`flSum`, `abs_sum_sub_flSum_le_mul`,
   `abs_sum_sub_flSum_le`, `flSumPerturbedQuadRem`, `abs_sum_sub_flSum_perturbed_le`): recursive
   left-to-right accumulation of $n$ real numbers with both exact and perturbed summands.
4. **Floating-point inner products** (`flDot`, `abs_dot_sub_flDot_le_mul`,
   `abs_dot_sub_flDot_le`, `abs_dot_sub_flDot_le_norm`, `isBigO_dot_sub_flDot`): componentwise,
   Cauchy–Schwarz Euclidean-norm, and asymptotic $O(u^2)$ remainder bounds.

## Main declarations

- `FloatingPoint.IsFloatRound`, `FloatingPoint.isFloatRound_def`,
  `FloatingPoint.isFloatRound_iff`, `FloatingPoint.flAdd`, `FloatingPoint.flSub`,
  `FloatingPoint.flMul`, `FloatingPoint.exists_isFloatRound`,
  `FloatingPoint.exists_not_isFloatRound`.
- `FloatingPoint.binomQuadRem`, `FloatingPoint.binomQuadCoeff`,
  `FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq`,
  `FloatingPoint.isBigO_binomQuadRem_sq`,
  `FloatingPoint.isBigO_mul_sq_of_nonneg_of_le_one`.
- `FloatingPoint.abs_prod_one_add_sub_one_le`, `FloatingPoint.abs_prod_one_add_le`,
  `FloatingPoint.exists_theta_prod_one_add`, `FloatingPoint.perturbedMulQuadRem`,
  `FloatingPoint.abs_mul_sub_perturbedMul_le`.
- `FloatingPoint.flSum`, `FloatingPoint.abs_sum_sub_flSum_le_mul`,
  `FloatingPoint.abs_sum_sub_flSum_le`, `FloatingPoint.flSumPerturbedQuadRem`,
  `FloatingPoint.abs_sum_sub_flSum_perturbed_le`.
- `FloatingPoint.flDot`, `FloatingPoint.abs_dot_sub_flDot_le_mul`,
  `FloatingPoint.abs_dot_sub_flDot_le`, `FloatingPoint.abs_dot_sub_flDot_le_norm`,
  `FloatingPoint.isBigO_dot_sub_flDot`.

## References

* Zhen Dai, Lek-Heng Lim, *Numerical stability and tensor nuclear norm*, arXiv:2207.08769 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace FloatingPoint

/-! ### Standard floating-point rounding -/

section StandardModel

/-- Standard relative floating-point rounding predicate: `x_hat` rounds `x` with unit roundoff
bound `u` if `x_hat = x * (1 + δ)` for some relative error `|δ| ≤ u`. -/
def IsFloatRound (u x x_hat : ℝ) : Prop :=
  ∃ δ : ℝ, |δ| ≤ u ∧ x_hat = x * (1 + δ)

/-- Definitional expansion of `FloatingPoint.IsFloatRound`. -/
theorem isFloatRound_def (u x x_hat : ℝ) :
    IsFloatRound u x x_hat = (∃ δ : ℝ, |δ| ≤ u ∧ x_hat = x * (1 + δ)) := by rfl

/-- Characterization of `FloatingPoint.IsFloatRound`. -/
@[simp, grind =] theorem isFloatRound_iff (u x x_hat : ℝ) :
    IsFloatRound u x x_hat ↔ ∃ δ : ℝ, |δ| ≤ u ∧ x_hat = x * (1 + δ) := by rfl

/-- Every real number rounds to itself whenever `0 ≤ u`. -/
theorem isFloatRound_self {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : IsFloatRound u x x :=
  ⟨0, by simpa using hu, by ring⟩

/-- Absolute error bound implied by `IsFloatRound u x x_hat`: `|x_hat - x| ≤ u * |x|`. -/
theorem IsFloatRound.abs_sub_le {u x x_hat : ℝ} (h : IsFloatRound u x x_hat) :
    |x_hat - x| ≤ u * |x| := by
  rcases h with ⟨δ, hδ, rfl⟩
  have hsub : x * (1 + δ) - x = δ * x := by ring
  rw [hsub, abs_mul]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg x)

/-- Magnitude propagation bound implied by `IsFloatRound u x x_hat`: `|x_hat| ≤ (1 + u) * |x|`. -/
theorem IsFloatRound.abs_le {u x x_hat : ℝ} (h : IsFloatRound u x x_hat) :
    |x_hat| ≤ (1 + u) * |x| := by
  rcases h with ⟨δ, hδ, rfl⟩
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
  calc |1 + δ| ≤ |1| + |δ| := abs_add_le 1 δ
    _ = 1 + |δ| := by simp
    _ ≤ 1 + u := by linarith

/-- Non-vacuity witness: there exist nontrivial values satisfying `IsFloatRound`. -/
theorem exists_isFloatRound : ∃ u x x_hat : ℝ, 0 < u ∧ x ≠ 0 ∧ x_hat ≠ x ∧
    IsFloatRound u x x_hat :=
  ⟨1 / 4, 2, 5 / 2, by norm_num, by norm_num, by norm_num,
    ⟨1 / 4, by norm_num, by norm_num⟩⟩

/-- Non-tautology witness: there exist values violating `IsFloatRound`. -/
theorem exists_not_isFloatRound : ∃ u x x_hat : ℝ, 0 < u ∧ ¬ IsFloatRound u x x_hat := by
  refine ⟨1 / 4, 1, 2, by norm_num, ?_⟩
  rintro ⟨δ, hδ, heq⟩
  have hδ1 : δ = 1 := by linarith
  subst hδ1
  norm_num at hδ

/-- Floating-point addition `fl(x + y) = (x + y) * (1 + δ)`. -/
def flAdd (x y δ : ℝ) : ℝ := (x + y) * (1 + δ)

/-- Floating-point subtraction `fl(x - y) = (x - y) * (1 + δ)`. -/
def flSub (x y δ : ℝ) : ℝ := (x - y) * (1 + δ)

/-- Floating-point multiplication `fl(x * y) = (x * y) * (1 + δ)`. -/
def flMul (x y δ : ℝ) : ℝ := x * y * (1 + δ)

/-- Definitional expansion of `FloatingPoint.flAdd`. -/
@[simp, grind =] theorem flAdd_def (x y δ : ℝ) : flAdd x y δ = (x + y) * (1 + δ) := by rfl

/-- Definitional expansion of `FloatingPoint.flSub`. -/
@[simp, grind =] theorem flSub_def (x y δ : ℝ) : flSub x y δ = (x - y) * (1 + δ) := by rfl

/-- Definitional expansion of `FloatingPoint.flMul`. -/
@[simp, grind =] theorem flMul_def (x y δ : ℝ) : flMul x y δ = x * y * (1 + δ) := by rfl

/-- `flAdd x y δ` satisfies `IsFloatRound u (x + y)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flAdd {u x y δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (x + y) (flAdd x y δ) :=
  ⟨δ, hδ, by rfl⟩

/-- `flSub x y δ` satisfies `IsFloatRound u (x - y)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flSub {u x y δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (x - y) (flSub x y δ) :=
  ⟨δ, hδ, by rfl⟩

/-- `flMul x y δ` satisfies `IsFloatRound u (x * y)` whenever `|δ| ≤ u`. -/
theorem isFloatRound_flMul {u x y δ : ℝ} (hδ : |δ| ≤ u) :
    IsFloatRound u (x * y) (flMul x y δ) :=
  ⟨δ, hδ, by rfl⟩

end StandardModel

/-! ### Binomial quadratic remainder and product perturbations -/

section BinomialRemainder

/-- Quadratic-and-higher-order binomial remainder `(1 + u)^k - 1 - k * u`. -/
def binomQuadRem (k : ℕ) (u : ℝ) : ℝ := (1 + u) ^ k - 1 - (k : ℝ) * u

/-- Definitional expansion of `FloatingPoint.binomQuadRem`. -/
theorem binomQuadRem_def (k : ℕ) (u : ℝ) :
    binomQuadRem k u = (1 + u) ^ k - 1 - (k : ℝ) * u := by rfl

/-- The binomial quadratic remainder vanishes at `k = 0`. -/
@[simp, grind =] theorem binomQuadRem_zero (u : ℝ) : binomQuadRem 0 u = 0 := by
  simp [binomQuadRem_def]

/-- The binomial quadratic remainder vanishes at `k = 1`. -/
@[simp, grind =] theorem binomQuadRem_one (u : ℝ) : binomQuadRem 1 u = 0 := by
  simp [binomQuadRem_def]

/-- The binomial quadratic remainder vanishes at `u = 0`. -/
@[simp, grind =] theorem binomQuadRem_zero_right (k : ℕ) : binomQuadRem k 0 = 0 := by
  simp [binomQuadRem_def]

/-- Exact split `(1 + u)^k - 1 = k * u + binomQuadRem k u`. -/
theorem one_add_pow_sub_one_eq_add_binomQuadRem (k : ℕ) (u : ℝ) :
    (1 + u) ^ k - 1 = (k : ℝ) * u + binomQuadRem k u := by
  rw [binomQuadRem_def]; ring

/-- Explicit coefficient polynomial `∑_{j=2}^k C(k, j) u^{j-2}` such that
`binomQuadRem k u = binomQuadCoeff k u * u^2`. -/
def binomQuadCoeff (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 k, (Nat.choose k j : ℝ) * u ^ (j - 2)

/-- Definitional expansion of `FloatingPoint.binomQuadCoeff`. -/
theorem binomQuadCoeff_def (k : ℕ) (u : ℝ) :
    binomQuadCoeff k u = ∑ j ∈ Finset.Icc 2 k, (Nat.choose k j : ℝ) * u ^ (j - 2) := by rfl

/-- `binomQuadCoeff 0 u = 0`. -/
@[simp, grind =] theorem binomQuadCoeff_zero (u : ℝ) : binomQuadCoeff 0 u = 0 := by
  simp [binomQuadCoeff_def]

/-- `binomQuadCoeff 1 u = 0`. -/
@[simp, grind =] theorem binomQuadCoeff_one (u : ℝ) : binomQuadCoeff 1 u = 0 := by
  simp [binomQuadCoeff_def]

/-- Exact factorization `binomQuadRem k u = binomQuadCoeff k u * u^2`. -/
theorem binomQuadRem_eq_binomQuadCoeff_mul_sq (k : ℕ) (u : ℝ) :
    binomQuadRem k u = binomQuadCoeff k u * u ^ 2 := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      rw [binomQuadRem_def, binomQuadCoeff_def, Finset.sum_mul]
      have hbin : (1 + u) ^ (r + 2) =
          ∑ j ∈ Finset.range (r + 3), (Nat.choose (r + 2) j : ℝ) * u ^ j := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hbin]
      have hsplit : Finset.range (r + 3) =
          insert 0 (insert 1 (Finset.Icc 2 (r + 2))) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert, Finset.sum_insert]
      · have h0 : (Nat.choose (r + 2) 0 : ℝ) * u ^ 0 = 1 := by simp
        have h1 : (Nat.choose (r + 2) 1 : ℝ) * u ^ 1 = ((r + 2 : ℕ) : ℝ) * u := by simp
        rw [h0, h1]
        have hsum : ∑ j ∈ Finset.Icc 2 (r + 2), (Nat.choose (r + 2) j : ℝ) * u ^ j =
            ∑ j ∈ Finset.Icc 2 (r + 2),
              (Nat.choose (r + 2) j : ℝ) * u ^ (j - 2) * u ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj2]
        rw [hsum]
        ring
      · simp
      · simp

/-- `binomQuadCoeff k u` is nonnegative whenever `0 ≤ u`. -/
theorem binomQuadCoeff_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ binomQuadCoeff k u := by
  rw [binomQuadCoeff_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _)

/-- `binomQuadCoeff k u` is monotone in `u ≥ 0`. -/
theorem binomQuadCoeff_mono_right (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    binomQuadCoeff k u ≤ binomQuadCoeff k v := by
  rw [binomQuadCoeff_def, binomQuadCoeff_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (Nat.cast_nonneg _)

/-- `binomQuadRem k u` is nonnegative whenever `0 ≤ u`. -/
theorem binomQuadRem_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ binomQuadRem k u := by
  rw [binomQuadRem_eq_binomQuadCoeff_mul_sq]
  exact mul_nonneg (binomQuadCoeff_nonneg k hu) (sq_nonneg u)

/-- `binomQuadRem k u` is monotone in the exponent `k` for `0 ≤ u`. -/
theorem binomQuadRem_mono_left {k m : ℕ} (hkm : k ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    binomQuadRem k u ≤ binomQuadRem m u := by
  induction hkm with
  | refl => exact le_rfl
  | @step n hkn ih =>
    refine le_trans ih ?_
    have hpow : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
    have hdiff : binomQuadRem (n + 1) u - binomQuadRem n u = u * ((1 + u) ^ n - 1) := by
      rw [binomQuadRem_def, binomQuadRem_def, pow_succ, Nat.cast_succ]
      ring
    nlinarith

/-- Generic $O(u^2)$ lemma for functions bounded by `C * u^2` on `0 ≤ u ≤ 1`. -/
theorem isBigO_mul_sq_of_nonneg_of_le_one {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |f u| ≤ C * u ^ 2) :
    f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (1 : ℝ), isOpen_Iio, by norm_num, ?_⟩
    intro x hx
    exact ⟨hx.2, le_of_lt hx.1⟩
  filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  exact hf u hu.1 hu.2

/-- The binomial quadratic remainder satisfies `binomQuadRem k u = O(u^2)` as `u → 0⁺`. -/
theorem isBigO_binomQuadRem_sq (k : ℕ) :
    (fun u : ℝ ↦ binomQuadRem k u) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  refine isBigO_mul_sq_of_nonneg_of_le_one (C := binomQuadCoeff k 1) fun u hu hu1 ↦ ?_
  rw [abs_of_nonneg (binomQuadRem_nonneg k hu), binomQuadRem_eq_binomQuadCoeff_mul_sq]
  exact mul_le_mul_of_nonneg_right (binomQuadCoeff_mono_right k hu hu1) (sq_nonneg u)

/-- Multiplicative product-perturbation bound: if `|δ i| ≤ u` for all `i ∈ s`, then
`|∏ i ∈ s, (1 + δ i) - 1| ≤ (1 + u)^(#s) - 1`. -/
theorem abs_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (δ : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i ∈ s, |δ i| ≤ u) :
    |∏ i ∈ s, (1 + δ i) - 1| ≤ (1 + u) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hδa : |δ a| ≤ u := hδ a (Finset.mem_insert_self a t)
    have hδt : ∀ i ∈ t, |δ i| ≤ u := fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi)
    have iht := ih hδt
    set P : ℝ := ∏ i ∈ t, (1 + δ i)
    have hid : (1 + δ a) * P - 1 = (1 + δ a) * (P - 1) + δ a := by ring
    have h1a : |1 + δ a| ≤ 1 + u := by
      calc |1 + δ a| ≤ |1| + |δ a| := abs_add_le 1 (δ a)
        _ = 1 + |δ a| := by simp
        _ ≤ 1 + u := by linarith
    have hP1 : 0 ≤ (1 + u) ^ t.card - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    calc |(1 + δ a) * P - 1|
        = |(1 + δ a) * (P - 1) + δ a| := by rw [hid]
      _ ≤ |(1 + δ a) * (P - 1)| + |δ a| := abs_add_le _ _
      _ = |1 + δ a| * |P - 1| + |δ a| := by rw [abs_mul]
      _ ≤ (1 + u) * ((1 + u) ^ t.card - 1) + u := by
          gcongr
      _ = (1 + u) * (1 + u) ^ t.card - 1 := by ring

/-- Magnitude bound for products of relative perturbations:
`|∏ i ∈ s, (1 + δ i)| ≤ (1 + u)^(#s)`. -/
theorem abs_prod_one_add_le {ι : Type*} (s : Finset ι) (δ : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i ∈ s, |δ i| ≤ u) :
    |∏ i ∈ s, (1 + δ i)| ≤ (1 + u) ^ s.card := by
  have hsub := abs_prod_one_add_sub_one_le s δ hu hδ
  have htri : |∏ i ∈ s, (1 + δ i)| - 1 ≤ |∏ i ∈ s, (1 + δ i) - 1| := by
    have := abs_sub_abs_le_abs_sub (∏ i ∈ s, (1 + δ i)) 1
    simpa using this
  linarith

/-- Existential product-perturbation bound: `∏ i ∈ s, (1 + δ i) = 1 + θ` with
`|θ| ≤ (1 + u)^(#s) - 1`. -/
theorem exists_theta_prod_one_add {ι : Type*} (s : Finset ι) (δ : ι → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i ∈ s, |δ i| ≤ u) :
    ∃ θ : ℝ, |θ| ≤ (1 + u) ^ s.card - 1 ∧ ∏ i ∈ s, (1 + δ i) = 1 + θ :=
  ⟨∏ i ∈ s, (1 + δ i) - 1, abs_prod_one_add_sub_one_le s δ hu hδ, by ring⟩

/-- Explicit quadratic-order remainder coefficient for the rounded product of two perturbed values
`(a + Δ₁) * (b + Δ₂) * (1 + δ)` when `|Δ₁| ≤ A₁ u + B₁ u²`, `|Δ₂| ≤ A₂ u + B₂ u²`, and `|δ| ≤ u`. -/
def perturbedMulQuadRem (a b A₁ B₁ A₂ B₂ u : ℝ) : ℝ :=
  |a| * B₂ + |b| * B₁ + |a| * A₂ + |b| * A₁ + A₁ * A₂ +
    (|a| * B₂ + |b| * B₁ + A₁ * A₂ + A₁ * B₂ + B₁ * A₂) * u +
    (A₁ * B₂ + B₁ * A₂ + B₁ * B₂) * u ^ 2 +
    B₁ * B₂ * u ^ 3

/-- Definitional expansion of `FloatingPoint.perturbedMulQuadRem`. -/
theorem perturbedMulQuadRem_def (a b A₁ B₁ A₂ B₂ u : ℝ) :
    perturbedMulQuadRem a b A₁ B₁ A₂ B₂ u =
      |a| * B₂ + |b| * B₁ + |a| * A₂ + |b| * A₁ + A₁ * A₂ +
        (|a| * B₂ + |b| * B₁ + A₁ * A₂ + A₁ * B₂ + B₁ * A₂) * u +
        (A₁ * B₂ + B₁ * A₂ + B₁ * B₂) * u ^ 2 +
        B₁ * B₂ * u ^ 3 := by rfl

/-- Nonnegativity of `perturbedMulQuadRem` for nonnegative perturbation constants and `0 ≤ u`. -/
theorem perturbedMulQuadRem_nonneg (a b : ℝ) {A₁ B₁ A₂ B₂ u : ℝ}
    (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂) (hu : 0 ≤ u) :
    0 ≤ perturbedMulQuadRem a b A₁ B₁ A₂ B₂ u := by
  rw [perturbedMulQuadRem_def]
  positivity

/-- Monotonicity of `perturbedMulQuadRem` in `u ≥ 0`. -/
theorem perturbedMulQuadRem_mono_right (a b : ℝ) {A₁ B₁ A₂ B₂ u v : ℝ}
    (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    perturbedMulQuadRem a b A₁ B₁ A₂ B₂ u ≤ perturbedMulQuadRem a b A₁ B₁ A₂ B₂ v := by
  rw [perturbedMulQuadRem_def, perturbedMulQuadRem_def]
  have h1 : 0 ≤ |a| * B₂ + |b| * B₁ + A₁ * A₂ + A₁ * B₂ + B₁ * A₂ := by positivity
  have h2 : 0 ≤ A₁ * B₂ + B₁ * A₂ + B₁ * B₂ := by positivity
  have h3 : 0 ≤ B₁ * B₂ := by positivity
  gcongr

/-- Error bound for floating-point multiplication of two perturbed operands:
if `|Δ₁| ≤ A₁ u + B₁ u²`, `|Δ₂| ≤ A₂ u + B₂ u²`, and `|δ| ≤ u`, then
`|a * b - flMul (a + Δ₁) (b + Δ₂) δ| ≤ (|a| * A₂ + |b| * A₁ + |a| * |b|) * u + Q * u²`. -/
theorem abs_mul_sub_perturbedMul_le {a b Δ₁ Δ₂ δ A₁ B₁ A₂ B₂ u : ℝ}
    (hu : 0 ≤ u) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂)
    (h1 : |Δ₁| ≤ A₁ * u + B₁ * u ^ 2) (h2 : |Δ₂| ≤ A₂ * u + B₂ * u ^ 2) (hδ : |δ| ≤ u) :
    |a * b - flMul (a + Δ₁) (b + Δ₂) δ| ≤
      (|a| * A₂ + |b| * A₁ + |a| * |b|) * u +
        perturbedMulQuadRem a b A₁ B₁ A₂ B₂ u * u ^ 2 := by
  have hexp : a * b - flMul (a + Δ₁) (b + Δ₂) δ =
      -(a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂ + (a * b + a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂) * δ) := by
    rw [flMul_def]; ring
  rw [hexp, abs_neg]
  have hE1 : 0 ≤ A₁ * u + B₁ * u ^ 2 := by positivity
  have hE2 : 0 ≤ A₂ * u + B₂ * u ^ 2 := by positivity
  have htri : |a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂ + (a * b + a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂) * δ| ≤
      (|a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂|) * (1 + |δ|) + |a| * |b| * |δ| := by
    calc |a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂ + (a * b + a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂) * δ|
        ≤ |a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂| + |(a * b + a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂) * δ| :=
          abs_add_le _ _
      _ = |a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂| + |a * b + a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂| * |δ| := by
          rw [abs_mul]
      _ ≤ (|a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂|) +
            (|a| * |b| + |a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂|) * |δ| := by
          have ha1 : |a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂| ≤ |a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂| := by
            calc |a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂|
                ≤ |a * Δ₂ + b * Δ₁| + |Δ₁ * Δ₂| := abs_add_le _ _
              _ ≤ |a * Δ₂| + |b * Δ₁| + |Δ₁ * Δ₂| := by linarith [abs_add_le (a * Δ₂) (b * Δ₁)]
              _ = |a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂| := by simp only [abs_mul]
          have ha2 : |a * b + a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂| ≤
              |a| * |b| + |a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂| := by
            calc |a * b + a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂|
                ≤ |a * b + (a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂)| := by ring_nf; exact le_rfl
              _ ≤ |a * b| + |a * Δ₂ + b * Δ₁ + Δ₁ * Δ₂| := abs_add_le _ _
              _ ≤ |a| * |b| + (|a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂|) := by
                  rw [abs_mul]; linarith
              _ = |a| * |b| + |a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂| := by ring
          nlinarith [abs_nonneg δ]
      _ = (|a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂|) * (1 + |δ|) + |a| * |b| * |δ| := by ring
  have hmono : (|a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂|) * (1 + |δ|) + |a| * |b| * |δ| ≤
      (|a| * (A₂ * u + B₂ * u ^ 2) + |b| * (A₁ * u + B₁ * u ^ 2) +
        (A₁ * u + B₁ * u ^ 2) * (A₂ * u + B₂ * u ^ 2)) * (1 + u) + |a| * |b| * u := by
    have hprod : |Δ₁| * |Δ₂| ≤ (A₁ * u + B₁ * u ^ 2) * (A₂ * u + B₂ * u ^ 2) :=
      mul_le_mul h1 h2 (abs_nonneg Δ₂) hE1
    have hsum_le : |a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂| ≤
        |a| * (A₂ * u + B₂ * u ^ 2) + |b| * (A₁ * u + B₁ * u ^ 2) +
          (A₁ * u + B₁ * u ^ 2) * (A₂ * u + B₂ * u ^ 2) := by
      have ha2 : |a| * |Δ₂| ≤ |a| * (A₂ * u + B₂ * u ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
      have hb1 : |b| * |Δ₁| ≤ |b| * (A₁ * u + B₁ * u ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
      linarith
    have h1δ : 1 + |δ| ≤ 1 + u := by linarith
    have hterm1 : (|a| * |Δ₂| + |b| * |Δ₁| + |Δ₁| * |Δ₂|) * (1 + |δ|) ≤
        (|a| * (A₂ * u + B₂ * u ^ 2) + |b| * (A₁ * u + B₁ * u ^ 2) +
          (A₁ * u + B₁ * u ^ 2) * (A₂ * u + B₂ * u ^ 2)) * (1 + u) := by
      refine mul_le_mul hsum_le h1δ (by positivity) (by positivity)
    have hterm2 : |a| * |b| * |δ| ≤ |a| * |b| * u :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    linarith
  have hident : (|a| * (A₂ * u + B₂ * u ^ 2) + |b| * (A₁ * u + B₁ * u ^ 2) +
      (A₁ * u + B₁ * u ^ 2) * (A₂ * u + B₂ * u ^ 2)) * (1 + u) + |a| * |b| * u =
      (|a| * A₂ + |b| * A₁ + |a| * |b|) * u +
        perturbedMulQuadRem a b A₁ B₁ A₂ B₂ u * u ^ 2 := by
    rw [perturbedMulQuadRem_def]; ring
  linarith

end BinomialRemainder

/-! ### Left-to-right floating-point summation -/

section Summation

/-- Left-to-right floating-point summation of `x : Fin n → ℝ` with addition rounding errors
`η : Fin n → ℝ` (where `η (Fin.last _)` is the rounding error of the final addition; for `n ≤ 1`,
no additions are performed). -/
def flSum : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | 1, x, _ => x 0
  | _ + 2, x, η => (flSum (Fin.init x) (Fin.init η) + x (Fin.last _)) * (1 + η (Fin.last _))

/-- Floating-point sum of an empty tuple is `0`. -/
@[simp, grind =] theorem flSum_zero (x η : Fin 0 → ℝ) : flSum x η = 0 := by rfl

/-- Floating-point sum of a singleton tuple requires no rounding and equals `x 0`. -/
@[simp, grind =] theorem flSum_one (x η : Fin 1 → ℝ) : flSum x η = x 0 := by rfl

/-- Recursive left-to-right step of `FloatingPoint.flSum` for length `n + 2`. -/
@[simp, grind =] theorem flSum_succ_succ {n : ℕ} (x η : Fin (n + 2) → ℝ) :
    flSum x η = (flSum (Fin.init x) (Fin.init η) + x (Fin.last _)) * (1 + η (Fin.last _)) := by
  rfl

/-- With zero rounding errors, `flSum x 0` equals the exact sum `∑ i, x i`. -/
@[simp, grind =] theorem flSum_zero_pert : ∀ {n : ℕ} (x : Fin n → ℝ),
    flSum x 0 = ∑ i : Fin n, x i
  | 0, _ => by simp
  | 1, x => by simp
  | n + 2, x => by
    rw [flSum_succ_succ, Fin.sum_univ_castSucc]
    have hinit : Fin.init (0 : Fin (n + 2) → ℝ) = 0 := by ext i; rfl
    rw [hinit, flSum_zero_pert (Fin.init x)]
    simp [Fin.init]

/-- Forward error bound for left-to-right summation:
if `|η i| ≤ u` for all `i`, then `|∑ i, x i - flSum x η| ≤ ((1 + u)^(n - 1) - 1) * ∑ i, |x i|`. -/
theorem abs_sum_sub_flSum_le_mul {n : ℕ} (x η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i - flSum x η| ≤ ((1 + u) ^ (n - 1) - 1) * ∑ i : Fin n, |x i| := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [flSum_succ_succ, Fin.sum_univ_castSucc]
      set S : ℝ := ∑ i : Fin (k + 1), x i.castSucc
      set Shat : ℝ := flSum (Fin.init x) (Fin.init η)
      set a : ℝ := x (Fin.last (k + 1))
      set e : ℝ := η (Fin.last (k + 1))
      have he : |e| ≤ u := hη (Fin.last (k + 1))
      have hinit_η : ∀ i : Fin (k + 1), |Fin.init η i| ≤ u := fun i ↦ hη i.castSucc
      have ih_step := ih (Fin.init x) (Fin.init η) hinit_η
      have hS_eq : ∑ i : Fin (k + 1), Fin.init x i = S := rfl
      have hA_eq : ∑ i : Fin (k + 1), |Fin.init x i| = ∑ i : Fin (k + 1), |x i.castSucc| := rfl
      rw [hS_eq, hA_eq] at ih_step
      set A : ℝ := ∑ i : Fin (k + 1), |x i.castSucc|
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hS_le : |S| ≤ A := Finset.abs_sum_le_sum_abs _ _
      have hpow_ge : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
      have h1e : |1 + e| ≤ 1 + u := by
        calc |1 + e| ≤ |1| + |e| := abs_add_le 1 e
          _ = 1 + |e| := by simp
          _ ≤ 1 + u := by linarith
      have hid : S + a - (Shat + a) * (1 + e) = (S - Shat) * (1 + e) - (S + a) * e := by ring
      have hstep : |S + a - (Shat + a) * (1 + e)| ≤
          |S - Shat| * |1 + e| + (|S| + |a|) * |e| := by
        rw [hid]
        calc |(S - Shat) * (1 + e) - (S + a) * e|
            ≤ |(S - Shat) * (1 + e)| + |(S + a) * e| := abs_sub _ _
          _ = |S - Shat| * |1 + e| + |S + a| * |e| := by rw [abs_mul, abs_mul]
          _ ≤ |S - Shat| * |1 + e| + (|S| + |a|) * |e| := by
              gcongr; exact abs_add_le S a
      have hterm1 : |S - Shat| * |1 + e| ≤ ((1 + u) ^ k - 1) * A * (1 + u) := by
        have hpow_sub : 0 ≤ (1 + u) ^ k - 1 := sub_nonneg.mpr hpow_ge
        exact mul_le_mul ih_step h1e (abs_nonneg _) (mul_nonneg hpow_sub hA_nonneg)
      have hterm2 : (|S| + |a|) * |e| ≤ (A + |a|) * u :=
        mul_le_mul (add_le_add_left hS_le |a|) he (abs_nonneg e) (by positivity)
      have hfinal : ((1 + u) ^ k - 1) * A * (1 + u) + (A + |a|) * u ≤
          ((1 + u) ^ (k + 1) - 1) * (A + |a|) := by
        have hu_le : u ≤ (1 + u) ^ (k + 1) - 1 := by
          have hrem := binomQuadRem_nonneg (k + 1) hu
          rw [binomQuadRem_def] at hrem
          have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        have halg : ((1 + u) ^ k - 1) * A * (1 + u) + A * u = ((1 + u) ^ (k + 1) - 1) * A := by
          rw [pow_succ]; ring
        nlinarith [abs_nonneg a]
      have hmain : |S + a - (Shat + a) * (1 + e)| ≤ ((1 + u) ^ (k + 1) - 1) * (A + |a|) :=
        le_trans hstep (le_trans (add_le_add hterm1 hterm2) hfinal)
      have hsub : k + 1 + 1 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      have hsum_abs : ∑ i : Fin (k + 2), |x i| = A + |a| := by
        rw [Fin.sum_univ_castSucc]
      rw [hsub, hsum_abs]
      exact hmain

/-- Magnitude propagation bound for left-to-right summation:
`|flSum x η| ≤ (1 + u)^(n - 1) * ∑ i, |x i|`. -/
theorem abs_flSum_le {n : ℕ} (x η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |flSum x η| ≤ (1 + u) ^ (n - 1) * ∑ i : Fin n, |x i| := by
  have herr := abs_sum_sub_flSum_le_mul x η hu hη
  have hS : |∑ i : Fin n, x i| ≤ ∑ i : Fin n, |x i| := Finset.abs_sum_le_sum_abs _ _
  have htri : |flSum x η| - |∑ i : Fin n, x i| ≤ |∑ i : Fin n, x i - flSum x η| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  linarith

/-- Linear-plus-quadratic error bound for left-to-right summation:
`|∑ i, x i - flSum x η| ≤ ((n - 1 : ℕ) * u + binomQuadRem (n - 1) u) * ∑ i, |x i|`. -/
theorem abs_sum_sub_flSum_le {n : ℕ} (x η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i - flSum x η| ≤
      (((n - 1 : ℕ) : ℝ) * u + binomQuadRem (n - 1) u) * ∑ i : Fin n, |x i| := by
  rw [← one_add_pow_sub_one_eq_add_binomQuadRem]
  exact abs_sum_sub_flSum_le_mul x η hu hη

/-- Explicit quadratic-order remainder coefficient for left-to-right summation of perturbed summands
`dHat` approximating `d` with `|d i - dHat i| ≤ A i * u + B i * u²`. -/
def flSumPerturbedQuadRem {r : ℕ} (d A B : Fin r → ℝ) (u : ℝ) : ℝ :=
  (∑ i : Fin r, B i) +
    binomQuadCoeff (r - 1) u * (∑ i : Fin r, |d i|) +
    (((r - 1 : ℕ) : ℝ) + binomQuadCoeff (r - 1) u * u) *
      ((∑ i : Fin r, A i) + (∑ i : Fin r, B i) * u)

/-- Definitional expansion of `FloatingPoint.flSumPerturbedQuadRem`. -/
theorem flSumPerturbedQuadRem_def {r : ℕ} (d A B : Fin r → ℝ) (u : ℝ) :
    flSumPerturbedQuadRem d A B u =
      (∑ i : Fin r, B i) +
        binomQuadCoeff (r - 1) u * (∑ i : Fin r, |d i|) +
        (((r - 1 : ℕ) : ℝ) + binomQuadCoeff (r - 1) u * u) *
          ((∑ i : Fin r, A i) + (∑ i : Fin r, B i) * u) := by rfl

/-- Nonnegativity of `flSumPerturbedQuadRem` when `0 ≤ A i`, `0 ≤ B i`, and `0 ≤ u`. -/
theorem flSumPerturbedQuadRem_nonneg {r : ℕ} (d A B : Fin r → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    0 ≤ flSumPerturbedQuadRem d A B u := by
  rw [flSumPerturbedQuadRem_def]
  have hSA : 0 ≤ ∑ i : Fin r, A i := Finset.sum_nonneg fun i _ ↦ hA i
  have hSB : 0 ≤ ∑ i : Fin r, B i := Finset.sum_nonneg fun i _ ↦ hB i
  have hSd : 0 ≤ ∑ i : Fin r, |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc : 0 ≤ binomQuadCoeff (r - 1) u := binomQuadCoeff_nonneg (r - 1) hu
  positivity

/-- Monotonicity of `flSumPerturbedQuadRem` in `u ≥ 0`. -/
theorem flSumPerturbedQuadRem_mono_right {r : ℕ} (d A B : Fin r → ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    flSumPerturbedQuadRem d A B u ≤ flSumPerturbedQuadRem d A B v := by
  rw [flSumPerturbedQuadRem_def, flSumPerturbedQuadRem_def]
  have hv : 0 ≤ v := le_trans hu huv
  have hSA : 0 ≤ ∑ i : Fin r, A i := Finset.sum_nonneg fun i _ ↦ hA i
  have hSB : 0 ≤ ∑ i : Fin r, B i := Finset.sum_nonneg fun i _ ↦ hB i
  have hSd : 0 ≤ ∑ i : Fin r, |d i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc_u : 0 ≤ binomQuadCoeff (r - 1) u := binomQuadCoeff_nonneg (r - 1) hu
  have hc_v : 0 ≤ binomQuadCoeff (r - 1) v := binomQuadCoeff_nonneg (r - 1) hv
  have hc_mono : binomQuadCoeff (r - 1) u ≤ binomQuadCoeff (r - 1) v :=
    binomQuadCoeff_mono_right (r - 1) hu huv
  have hmul_u : binomQuadCoeff (r - 1) u * u ≤ binomQuadCoeff (r - 1) v * v :=
    mul_le_mul hc_mono huv hu hc_v
  have hfac1 : ((r - 1 : ℕ) : ℝ) + binomQuadCoeff (r - 1) u * u ≤
      ((r - 1 : ℕ) : ℝ) + binomQuadCoeff (r - 1) v * v := by linarith
  have hfac2 : (∑ i : Fin r, A i) + (∑ i : Fin r, B i) * u ≤
      (∑ i : Fin r, A i) + (∑ i : Fin r, B i) * v := by
    have : (∑ i : Fin r, B i) * u ≤ (∑ i : Fin r, B i) * v :=
      mul_le_mul_of_nonneg_left huv hSB
    linarith
  have hprod : (((r - 1 : ℕ) : ℝ) + binomQuadCoeff (r - 1) u * u) *
      ((∑ i : Fin r, A i) + (∑ i : Fin r, B i) * u) ≤
      (((r - 1 : ℕ) : ℝ) + binomQuadCoeff (r - 1) v * v) *
        ((∑ i : Fin r, A i) + (∑ i : Fin r, B i) * v) :=
    mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  have hmid : binomQuadCoeff (r - 1) u * ∑ i : Fin r, |d i| ≤
      binomQuadCoeff (r - 1) v * ∑ i : Fin r, |d i| :=
    mul_le_mul_of_nonneg_right hc_mono hSd
  linarith

/-- Forward error bound for left-to-right summation of perturbed summands:
if `|d i - dHat i| ≤ A i * u + B i * u²` and `|η i| ≤ u`, then
`|∑ d i - flSum dHat η| ≤ (∑ A i + (r - 1) * ∑ |d i|) * u + flSumPerturbedQuadRem d A B u * u²`. -/
theorem abs_sum_sub_flSum_perturbed_le {r : ℕ} (d dHat A B η : Fin r → ℝ) {u : ℝ}
    (hu : 0 ≤ u)
    (hd : ∀ i, |d i - dHat i| ≤ A i * u + B i * u ^ 2) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin r, d i - flSum dHat η| ≤
      ((∑ i : Fin r, A i) + ((r - 1 : ℕ) : ℝ) * ∑ i : Fin r, |d i|) * u +
        flSumPerturbedQuadRem d A B u * u ^ 2 := by
  have hsplit : ∑ i : Fin r, d i - flSum dHat η =
      (∑ i : Fin r, (d i - dHat i)) + (∑ i : Fin r, dHat i - flSum dHat η) := by
    rw [Finset.sum_sub_distrib]; ring
  have h1 : |∑ i : Fin r, (d i - dHat i)| ≤
      (∑ i : Fin r, A i) * u + (∑ i : Fin r, B i) * u ^ 2 := by
    calc |∑ i : Fin r, (d i - dHat i)|
        ≤ ∑ i : Fin r, |d i - dHat i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin r, (A i * u + B i * u ^ 2) := Finset.sum_le_sum fun i _ ↦ hd i
      _ = (∑ i : Fin r, A i) * u + (∑ i : Fin r, B i) * u ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have h2 : |∑ i : Fin r, dHat i - flSum dHat η| ≤
      ((1 + u) ^ (r - 1) - 1) * ∑ i : Fin r, |dHat i| :=
    abs_sum_sub_flSum_le_mul dHat η hu hη
  have hsum_abs : ∑ i : Fin r, |dHat i| ≤
      (∑ i : Fin r, |d i|) + (∑ i : Fin r, A i) * u + (∑ i : Fin r, B i) * u ^ 2 := by
    have hpt : ∀ i : Fin r, |dHat i| ≤ |d i| + A i * u + B i * u ^ 2 := fun i ↦ by
      have htri : |dHat i| - |d i| ≤ |d i - dHat i| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith [hd i]
    calc ∑ i : Fin r, |dHat i|
        ≤ ∑ i : Fin r, (|d i| + A i * u + B i * u ^ 2) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (∑ i : Fin r, |d i|) + (∑ i : Fin r, A i) * u + (∑ i : Fin r, B i) * u ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hpow_nonneg : 0 ≤ (1 + u) ^ (r - 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have h2' : |∑ i : Fin r, dHat i - flSum dHat η| ≤
      ((1 + u) ^ (r - 1) - 1) *
        ((∑ i : Fin r, |d i|) + (∑ i : Fin r, A i) * u + (∑ i : Fin r, B i) * u ^ 2) :=
    le_trans h2 (mul_le_mul_of_nonneg_left hsum_abs hpow_nonneg)
  have hpow_eq : (1 + u) ^ (r - 1) - 1 =
      ((r - 1 : ℕ) : ℝ) * u + binomQuadCoeff (r - 1) u * u ^ 2 := by
    rw [one_add_pow_sub_one_eq_add_binomQuadRem, binomQuadRem_eq_binomQuadCoeff_mul_sq]
  have htri : |∑ i : Fin r, d i - flSum dHat η| ≤
      |∑ i : Fin r, (d i - dHat i)| + |∑ i : Fin r, dHat i - flSum dHat η| := by
    rw [hsplit]; exact abs_add_le _ _
  have hident : (∑ i : Fin r, A i) * u + (∑ i : Fin r, B i) * u ^ 2 +
      (((r - 1 : ℕ) : ℝ) * u + binomQuadCoeff (r - 1) u * u ^ 2) *
        ((∑ i : Fin r, |d i|) + (∑ i : Fin r, A i) * u + (∑ i : Fin r, B i) * u ^ 2) =
      ((∑ i : Fin r, A i) + ((r - 1 : ℕ) : ℝ) * ∑ i : Fin r, |d i|) * u +
        flSumPerturbedQuadRem d A B u * u ^ 2 := by
    rw [flSumPerturbedQuadRem_def]; ring
  rw [hpow_eq] at h2'
  linarith

end Summation

/-! ### Floating-point inner products -/

section InnerProduct

/-- Floating-point inner product computed by rounding each product `x i * y i` with error `δ i`
and accumulating left-to-right with addition rounding errors `η`. -/
def flDot {n : ℕ} (x y δ η : Fin n → ℝ) : ℝ :=
  flSum (fun i ↦ x i * y i * (1 + δ i)) η

/-- Definitional expansion of `FloatingPoint.flDot`. -/
theorem flDot_def {n : ℕ} (x y δ η : Fin n → ℝ) :
    flDot x y δ η = flSum (fun i ↦ x i * y i * (1 + δ i)) η := by rfl

/-- Floating-point inner product of empty vectors is `0`. -/
@[simp, grind =] theorem flDot_zero (x y δ η : Fin 0 → ℝ) : flDot x y δ η = 0 := by rfl

/-- With zero rounding errors, `flDot x y 0 0` equals the exact inner product `∑ i, x i * y i`. -/
@[simp, grind =] theorem flDot_zero_pert {n : ℕ} (x y : Fin n → ℝ) :
    flDot x y 0 0 = ∑ i : Fin n, x i * y i := by
  rw [flDot_def, flSum_zero_pert]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Forward error bound for floating-point inner products:
if `|δ i| ≤ u` and `|η i| ≤ u`, then
`|∑ i, x i * y i - flDot x y δ η| ≤ ((1 + u)^n - 1) * ∑ i, |x i| * |y i|`. -/
theorem abs_dot_sub_flDot_le_mul {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i * y i - flDot x y δ η| ≤
      ((1 + u) ^ n - 1) * ∑ i : Fin n, |x i| * |y i| := by
  cases n with
  | zero => simp
  | succ m =>
    rw [flDot_def]
    set p : Fin (m + 1) → ℝ := fun i ↦ x i * y i * (1 + δ i)
    have hsplit : ∑ i : Fin (m + 1), x i * y i - flSum p η =
        (∑ i : Fin (m + 1), (x i * y i - p i)) + (∑ i : Fin (m + 1), p i - flSum p η) := by
      rw [Finset.sum_sub_distrib]; ring
    have h1 : |∑ i : Fin (m + 1), (x i * y i - p i)| ≤
        u * ∑ i : Fin (m + 1), |x i| * |y i| := by
      calc |∑ i : Fin (m + 1), (x i * y i - p i)|
          ≤ ∑ i : Fin (m + 1), |x i * y i - p i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (m + 1), u * (|x i| * |y i|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hdiff : x i * y i - p i = -(x i * y i * δ i) := by simp [p]; ring
            rw [hdiff, abs_neg, abs_mul, abs_mul, mul_comm (|x i| * |y i|)]
            exact mul_le_mul_of_nonneg_right (hδ i) (by positivity)
        _ = u * ∑ i : Fin (m + 1), |x i| * |y i| := by rw [← Finset.mul_sum]
    have h2 : |∑ i : Fin (m + 1), p i - flSum p η| ≤
        ((1 + u) ^ m - 1) * ∑ i : Fin (m + 1), |p i| := by
      simpa only [Nat.add_sub_cancel] using abs_sum_sub_flSum_le_mul p η hu hη
    have hsum_p : ∑ i : Fin (m + 1), |p i| ≤
        (1 + u) * ∑ i : Fin (m + 1), |x i| * |y i| := by
      calc ∑ i : Fin (m + 1), |p i|
          ≤ ∑ i : Fin (m + 1), (1 + u) * (|x i| * |y i|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1δ : |1 + δ i| ≤ 1 + u := by
              calc |1 + δ i| ≤ |1| + |δ i| := abs_add_le 1 (δ i)
                _ = 1 + |δ i| := by simp
                _ ≤ 1 + u := by linarith [hδ i]
            simp only [p, abs_mul]
            rw [mul_comm (|x i| * |y i|)]
            exact mul_le_mul_of_nonneg_right h1δ (by positivity)
        _ = (1 + u) * ∑ i : Fin (m + 1), |x i| * |y i| := by rw [← Finset.mul_sum]
    have hpow_nonneg : 0 ≤ (1 + u) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have h2' : |∑ i : Fin (m + 1), p i - flSum p η| ≤
        ((1 + u) ^ m - 1) * ((1 + u) * ∑ i : Fin (m + 1), |x i| * |y i|) :=
      le_trans h2 (mul_le_mul_of_nonneg_left hsum_p hpow_nonneg)
    have htri : |∑ i : Fin (m + 1), x i * y i - flSum p η| ≤
        |∑ i : Fin (m + 1), (x i * y i - p i)| + |∑ i : Fin (m + 1), p i - flSum p η| := by
      rw [hsplit]; exact abs_add_le _ _
    have hcomb : u * (∑ i : Fin (m + 1), |x i| * |y i|) +
        ((1 + u) ^ m - 1) * ((1 + u) * ∑ i : Fin (m + 1), |x i| * |y i|) =
        ((1 + u) ^ (m + 1) - 1) * ∑ i : Fin (m + 1), |x i| * |y i| := by
      rw [pow_succ]; ring
    linarith

/-- Linear-plus-quadratic error bound for floating-point inner products:
`|∑ i, x i * y i - flDot x y δ η| ≤ (n * u + binomQuadRem n u) * ∑ i, |x i| * |y i|`. -/
theorem abs_dot_sub_flDot_le {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x i * y i - flDot x y δ η| ≤
      ((n : ℝ) * u + binomQuadRem n u) * ∑ i : Fin n, |x i| * |y i| := by
  rw [← one_add_pow_sub_one_eq_add_binomQuadRem]
  exact abs_dot_sub_flDot_le_mul x y δ η hu hδ hη

/-- Euclidean-norm inner-product rounding bound via Cauchy–Schwarz on `EuclideanSpace ℝ (Fin n)`:
`|∑ i, x i * y i - flDot x y δ η| ≤ ((1 + u)^n - 1) * ‖x‖ * ‖y‖`. -/
theorem abs_dot_sub_flDot_le_norm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    |∑ i : Fin n, x.ofLp i * y.ofLp i - flDot x.ofLp y.ofLp δ η| ≤
      ((1 + u) ^ n - 1) * ‖x‖ * ‖y‖ := by
  have hcomp := abs_dot_sub_flDot_le_mul x.ofLp y.ofLp δ η hu hδ hη
  have hcs : ∑ i : Fin n, |x.ofLp i| * |y.ofLp i| ≤ ‖x‖ * ‖y‖ := by
    let xabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |x.ofLp i|)
    let yabs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |y.ofLp i|)
    have hinner : @inner ℝ _ _ xabs yabs = ∑ i : Fin n, |x.ofLp i| * |y.ofLp i| := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xabs, yabs, mul_comm]
    have hnx : ‖xabs‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xabs]
    have hny : ‖yabs‖ = ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [yabs]
    calc ∑ i : Fin n, |x.ofLp i| * |y.ofLp i|
        = @inner ℝ _ _ xabs yabs := hinner.symm
      _ ≤ |@inner ℝ _ _ xabs yabs| := le_abs_self _
      _ ≤ ‖xabs‖ * ‖yabs‖ := abs_real_inner_le_norm xabs yabs
      _ = ‖x‖ * ‖y‖ := by rw [hnx, hny]
  have hpow_nonneg : 0 ≤ (1 + u) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  calc |∑ i : Fin n, x.ofLp i * y.ofLp i - flDot x.ofLp y.ofLp δ η|
      ≤ ((1 + u) ^ n - 1) * ∑ i : Fin n, |x.ofLp i| * |y.ofLp i| := hcomp
    _ ≤ ((1 + u) ^ n - 1) * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs hpow_nonneg
    _ = ((1 + u) ^ n - 1) * ‖x‖ * ‖y‖ := by ring

/-- Asymptotic $O(u^2)$ remainder bound for floating-point inner products: for any rounding
schedules `δ(u), η(u)` with `|δ u i| ≤ u` and `|η u i| ≤ u`, the excess of the inner-product
rounding error above the first-order term `n * u * ∑ |x i| * |y i|` is `O(u^2)` as `u → 0⁺`. -/
theorem isBigO_dot_sub_flDot {n : ℕ} (x y : Fin n → ℝ) (δ η : ℝ → Fin n → ℝ)
    (hδ : ∀ u : ℝ, 0 ≤ u → ∀ i, |δ u i| ≤ u) (hη : ∀ u : ℝ, 0 ≤ u → ∀ i, |η u i| ≤ u) :
    (fun u : ℝ ↦ max 0
      (|∑ i : Fin n, x i * y i - flDot x y (δ u) (η u)| -
        (n : ℝ) * u * ∑ i : Fin n, |x i| * |y i|))
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  set S : ℝ := ∑ i : Fin n, |x i| * |y i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC : 0 ≤ binomQuadCoeff n 1 * S :=
    mul_nonneg (binomQuadCoeff_nonneg n zero_le_one) hS
  refine isBigO_mul_sq_of_nonneg_of_le_one (C := binomQuadCoeff n 1 * S) fun u hu hu1 ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg u)) ?_
  have hdot := abs_dot_sub_flDot_le x y (δ u) (η u) hu (hδ u hu) (hη u hu)
  rw [binomQuadRem_eq_binomQuadCoeff_mul_sq] at hdot
  have hmono : binomQuadCoeff n u ≤ binomQuadCoeff n 1 := binomQuadCoeff_mono_right n hu hu1
  have hterm : binomQuadCoeff n u * u ^ 2 * S ≤ binomQuadCoeff n 1 * S * u ^ 2 := by
    calc binomQuadCoeff n u * u ^ 2 * S
        = binomQuadCoeff n u * S * u ^ 2 := by ring
      _ ≤ binomQuadCoeff n 1 * S * u ^ 2 := by
          gcongr
  linarith

end InnerProduct

end FloatingPoint
