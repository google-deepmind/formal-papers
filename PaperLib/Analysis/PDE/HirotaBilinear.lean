module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Hirota Bilinear Operators and Plane-Wave Calculus

This module develops the calculus and algebraic foundations of Ryogo Hirota's bilinear
differential operators over normed commutative algebras under standard Lean axioms:

1. The one-variable Hirota bilinear operator `Hirota.hirotaD1` over normed commutative algebras,
   its explicit expansions up to fourth order, graded exchange symmetry, odd self-bilinear
   vanishing, constant-one reductions, bilinearity, shift-difference Leibniz representation
   `iteratedDeriv m (fun y ↦ f (x + y) * g (x - y)) 0 = hirotaD1 m f g x`, and rational quotient
   logarithmic-derivative formulas up to order three.
2. Mixed space-time partial derivatives `Hirota.partialST` and the two-variable Hirota bilinear
   operator `Hirota.hirotaD2`, together with low-order expansions, Schwarz symmetry, smoothness and
   differentiation rules, bilinearity, graded exchange symmetry, odd total-order self-bilinear
   vanishing, shift-difference characterization, and exact eigenfunction action on exponential plane
   waves `exp(k₁ s + ω₁ t + δ₁)` and `exp(k₂ s + ω₂ t + δ₂)`.
3. Complex exponential phase gauge invariance for `hirotaD1` (orders `1, 2, 3`) and `hirotaD2`
   (orders `(1, 1)` and `(1, 2)`).

## Main declarations

* `Hirota.hirotaD1`, `Hirota.hirotaD1_def`, `Hirota.hirotaD1_apply`, `Hirota.hirotaD1_zero`,
  `Hirota.hirotaD1_one`, `Hirota.hirotaD1_two`, `Hirota.hirotaD1_three`, `Hirota.hirotaD1_four`,
  `Hirota.hirotaD1_two_self`, `Hirota.hirotaD1_swap`, `Hirota.hirotaD1_self_odd`,
  `Hirota.hirotaD1_const_one_right`, `Hirota.hirotaD1_const_one_left`,
  `Hirota.hirotaD1_zero_left`, `Hirota.hirotaD1_zero_right`, `Hirota.hirotaD1_neg_left`,
  `Hirota.hirotaD1_neg_right`, `Hirota.hirotaD1_smul_left`, `Hirota.hirotaD1_smul_right`,
  `Hirota.hirotaD1_const_mul_left`, `Hirota.hirotaD1_const_mul_right`,
  `Hirota.hirotaD1_add_left`, `Hirota.hirotaD1_add_right`,
  `Hirota.hirotaD1_eq_iteratedDeriv_shift`, `Hirota.deriv_div_eq_hirotaD1`,
  `Hirota.iteratedDeriv_two_div_eq_hirotaD1`, `Hirota.iteratedDeriv_three_div_eq_hirotaD1`
* `Hirota.partialST`, `Hirota.partialST_def`, `Hirota.partialST_apply`,
  `Hirota.partialST_zero_zero`, `Hirota.partialST_zero_left`, `Hirota.partialST_zero_right`,
  `Hirota.partialST_zero_one`, `Hirota.partialST_one_zero`, `Hirota.partialST_one_one`,
  `Hirota.partialST_succ_left`, `Hirota.partialST_zero`, `Hirota.partialST_neg`,
  `Hirota.contDiffAt_partialST`, `Hirota.partialST_const_mul`, `Hirota.partialST_add`,
  `Hirota.partialST_sub`, `Hirota.partialST_comm`, `Hirota.hasDerivAt_partialST_fst`,
  `Hirota.hasDerivAt_partialST_snd`
* `Hirota.hirotaD2`, `Hirota.hirotaD2_def`, `Hirota.hirotaD2_apply`,
  `Hirota.hirotaD2_zero_zero`, `Hirota.hirotaD2_zero_one`, `Hirota.hirotaD2_one_zero`,
  `Hirota.hirotaD2_one_one`, `Hirota.hirotaD2_one_two`, `Hirota.hirotaD2_two_zero`,
  `Hirota.hirotaD2_three_zero`, `Hirota.hirotaD2_four_zero`, `Hirota.hirotaD2_swap`,
  `Hirota.hirotaD2_self_odd`, `Hirota.hirotaD2_zero_left`, `Hirota.hirotaD2_zero_right`,
  `Hirota.hirotaD2_neg_left`, `Hirota.hirotaD2_neg_right`, `Hirota.hirotaD2_const_mul_left`,
  `Hirota.hirotaD2_const_mul_right`, `Hirota.hirotaD2_add_left`, `Hirota.hirotaD2_add_right`,
  `Hirota.hirotaD2_sub_left`, `Hirota.hirotaD2_sub_right`,
  `Hirota.hirotaD2_eq_iteratedDeriv_shift`, `Hirota.hirotaD2_exp_linear`,
  `Hirota.hirotaD1_one_exp_mul`, `Hirota.hirotaD1_two_exp_mul`, `Hirota.hirotaD1_three_exp_mul`,
  `Hirota.hirotaD2_one_one_exp_mul`, `Hirota.hirotaD2_one_two_exp_mul`

## References

* Metin Gürses, Asli Pekcan, *Moving null curves and integrability*, arXiv:2401.12841 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Hirota

open scoped Topology ContDiff

/-! ### 1. One-Variable Hirota Bilinear Operator -/

section OneVariable

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- The one-variable Hirota bilinear differential operator $D_x^m \{f \cdot g\}(x)$ of order
$m \in \mathbb{N}$ on functions $f, g : \mathbb{K} \to \mathbb{K}'$. -/
noncomputable def hirotaD1 (m : ℕ) (f g : 𝕜 → 𝕜') (x : 𝕜) : 𝕜' :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : 𝕜') ^ k * (Nat.choose m k : 𝕜') * iteratedDeriv (m - k) f x * iteratedDeriv k g x

/-- Unapplied definitional equality for `Hirota.hirotaD1`. -/
theorem hirotaD1_def (m : ℕ) (f g : 𝕜 → 𝕜') :
    hirotaD1 m f g = fun x ↦ ∑ k ∈ Finset.range (m + 1),
      (-1 : 𝕜') ^ k * (Nat.choose m k : 𝕜') * iteratedDeriv (m - k) f x * iteratedDeriv k g x := by
  rfl

/-- Pointwise evaluation of `Hirota.hirotaD1`. -/
@[simp, grind =]
theorem hirotaD1_apply (m : ℕ) (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m f g x = ∑ k ∈ Finset.range (m + 1),
      (-1 : 𝕜') ^ k * (Nat.choose m k : 𝕜') * iteratedDeriv (m - k) f x * iteratedDeriv k g x := by
  rfl

/-- Zeroth-order one-variable Hirota operator: $D_x^0 \{f \cdot g\}(x) = f(x) g(x)$. -/
theorem hirotaD1_zero (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 0 f g x = f x * g x := by
  simp [hirotaD1_apply]

/-- First-order one-variable Hirota operator:
$D_x^1 \{f \cdot g\}(x) = f'(x) g(x) - f(x) g'(x)$. -/
theorem hirotaD1_one (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 1 f g x = deriv f x * g x - f x * deriv g x := by
  rw [hirotaD1_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, iteratedDeriv_zero, Nat.sub_self,
    Nat.choose_self, pow_one, iteratedDeriv_one]
  ring

/-- Second-order one-variable Hirota operator:
$D_x^2 \{f \cdot g\} = f'' g - 2 f' g' + f g''$. -/
theorem hirotaD1_two (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 2 f g x =
      iteratedDeriv 2 f x * g x - 2 * deriv f x * deriv g x + f x * iteratedDeriv 2 g x := by
  rw [hirotaD1_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num [iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Third-order one-variable Hirota operator:
$D_x^3 \{f \cdot g\} = f^{(3)} g - 3 f'' g' + 3 f' g'' - f g^{(3)}$. -/
theorem hirotaD1_three (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 3 f g x =
      iteratedDeriv 3 f x * g x - 3 * iteratedDeriv 2 f x * deriv g x +
        3 * deriv f x * iteratedDeriv 2 g x - f x * iteratedDeriv 3 g x := by
  rw [hirotaD1_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  norm_num [iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- Fourth-order one-variable Hirota operator:
$D_x^4 \{f \cdot g\} = f^{(4)} g - 4 f^{(3)} g' + 6 f'' g'' - 4 f' g^{(3)} + f g^{(4)}$. -/
theorem hirotaD1_four (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 4 f g x =
      iteratedDeriv 4 f x * g x - 4 * iteratedDeriv 3 f x * deriv g x +
        6 * iteratedDeriv 2 f x * iteratedDeriv 2 g x -
        4 * deriv f x * iteratedDeriv 3 g x + f x * iteratedDeriv 4 g x := by
  rw [hirotaD1_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hc : (Nat.choose 4 2 : 𝕜') = 6 := by norm_num [Nat.choose]
  norm_num [iteratedDeriv_zero, iteratedDeriv_one]
  rw [hc]
  ring

private lemma neg_one_pow_sub {R : Type*} [CommRing R] {m k : ℕ} (hk : k ≤ m) :
    (-1 : R) ^ (m - k) = (-1 : R) ^ m * (-1 : R) ^ k := by
  have h1 : (-1 : R) ^ m = (-1 : R) ^ (m - k) * (-1 : R) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have h2 : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : R) ^ (m - k) = (-1 : R) ^ (m - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by rw [h2, mul_one]
    _ = ((-1 : R) ^ (m - k) * (-1 : R) ^ k) * (-1 : R) ^ k := by rw [mul_assoc]
    _ = (-1 : R) ^ m * (-1 : R) ^ k := by rw [← h1]

/-- Graded exchange symmetry of `Hirota.hirotaD1`:
$D_x^m \{g \cdot f\}(x) = (-1)^m D_x^m \{f \cdot g\}(x)$. -/
theorem hirotaD1_swap (m : ℕ) (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m g f x = (-1 : 𝕜') ^ m * hirotaD1 m f g x := by
  rw [hirotaD1_apply, hirotaD1_apply, ← Finset.sum_flip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle, neg_one_pow_sub hle]
  ring

/-- Odd-order self-bilinear vanishing for `Hirota.hirotaD1`: if $m$ is odd and $2$ is invertible
in $\mathbb{K}'$ (for example over $\mathbb{K}$ of characteristic zero), then
$D_x^m \{f \cdot f\}(x) = 0$. -/
theorem hirotaD1_self_odd [CharZero 𝕜] {m : ℕ} (hm : Odd m) (f : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m f f x = 0 := by
  have hswap := hirotaD1_swap m f f x
  rw [hm.neg_one_pow] at hswap
  have htwo : (2 : 𝕜) • hirotaD1 m f f x = 0 := by
    rw [two_smul]
    linear_combination hswap
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Shift-difference Leibniz representation of `Hirota.hirotaD1`: when $f$ and $g$ are $C^m$ at
$x$, differentiating $y \mapsto f(x + y) g(x - y)$ $m$ times at $y = 0$ yields
$D_x^m \{f \cdot g\}(x)$. -/
theorem hirotaD1_eq_iteratedDeriv_shift {m : ℕ} {f g : 𝕜 → 𝕜'} {x : 𝕜}
    (hf : ContDiffAt 𝕜 m f x) (hg : ContDiffAt 𝕜 m g x) :
    iteratedDeriv m (fun y ↦ f (x + y) * g (x - y)) 0 = hirotaD1 m f g x := by
  have hf_shift : ContDiffAt 𝕜 m (fun y ↦ f (x + y)) 0 := by
    have h1 : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ x + y) 0 := contDiffAt_const.add contDiffAt_id
    have hf' : ContDiffAt 𝕜 m f (x + 0) := by simpa only [add_zero] using hf
    exact hf'.comp (0 : 𝕜) h1
  have hg_shift : ContDiffAt 𝕜 m (fun y ↦ g (x - y)) 0 := by
    have h2 : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ x - y) 0 := contDiffAt_const.sub contDiffAt_id
    have hg' : ContDiffAt 𝕜 m g (x - 0) := by simpa only [sub_zero] using hg
    exact hg'.comp (0 : 𝕜) h2
  have hmul := iteratedDeriv_fun_mul (n := m) (x := (0 : 𝕜)) hf_shift hg_shift
  rw [hmul, ← Finset.sum_flip, hirotaD1_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfk : iteratedDeriv (m - k) (fun y ↦ f (x + y)) 0 = iteratedDeriv (m - k) f x := by
    simpa only [add_zero] using congrFun (iteratedDeriv_comp_const_add (m - k) f x) 0
  have hgk : iteratedDeriv k (fun y ↦ g (x - y)) 0 = (-1 : 𝕜') ^ k * iteratedDeriv k g x := by
    have hc := congrFun (iteratedDeriv_comp_const_sub k g x) 0
    rw [sub_zero, Algebra.smul_def, map_pow, map_neg, map_one] at hc
    exact hc
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle, hfk, hgk]
  ring

/-- Second-order diagonal identity: $D_x^2 \{f \cdot f\}(x) = 2 (f''(x) f(x) - f'(x)^2)$. -/
theorem hirotaD1_two_self (f : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 2 f f x = 2 * (iteratedDeriv 2 f x * f x - deriv f x ^ 2) := by
  rw [hirotaD1_two]
  ring

/-- Constant-one right reduction: $D_x^m \{f \cdot 1\}(x) = f^{(m)}(x)$. -/
theorem hirotaD1_const_one_right (m : ℕ) (f : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m f (fun _ ↦ 1) x = iteratedDeriv m f x := by
  rw [hirotaD1_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [iteratedDeriv_const, hk0]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

/-- Constant-one left reduction: $D_x^m \{1 \cdot g\}(x) = (-1)^m g^{(m)}(x)$. -/
theorem hirotaD1_const_one_left (m : ℕ) (g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m (fun _ ↦ 1) g x = (-1 : 𝕜') ^ m * iteratedDeriv m g x := by
  rw [hirotaD1_swap, hirotaD1_const_one_right]

/-- Left zero annihilation of `Hirota.hirotaD1`. -/
theorem hirotaD1_zero_left (m : ℕ) (g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m (fun _ : 𝕜 ↦ (0 : 𝕜')) g x = 0 := by
  simp [hirotaD1_apply]

/-- Right zero annihilation of `Hirota.hirotaD1`. -/
theorem hirotaD1_zero_right (m : ℕ) (f : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m f (fun _ : 𝕜 ↦ (0 : 𝕜')) x = 0 := by
  simp [hirotaD1_apply]

/-- Left negation equivariance of `Hirota.hirotaD1`. -/
theorem hirotaD1_neg_left (m : ℕ) (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m (fun y ↦ -f y) g x = -hirotaD1 m f g x := by
  simp [hirotaD1_apply, iteratedDeriv_fun_neg, ← Finset.sum_neg_distrib]

/-- Right negation equivariance of `Hirota.hirotaD1`. -/
theorem hirotaD1_neg_right (m : ℕ) (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m f (fun y ↦ -g y) x = -hirotaD1 m f g x := by
  simp [hirotaD1_apply, iteratedDeriv_fun_neg, ← Finset.sum_neg_distrib]

/-- Left `𝕜`-scalar homogeneity of `Hirota.hirotaD1`. -/
theorem hirotaD1_smul_left (m : ℕ) (c : 𝕜) (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m (fun y ↦ c • f y) g x = c • hirotaD1 m f g x := by
  simp only [hirotaD1_apply, iteratedDeriv_fun_const_smul_field, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm, smul_mul_assoc]

/-- Right `𝕜`-scalar homogeneity of `Hirota.hirotaD1`. -/
theorem hirotaD1_smul_right (m : ℕ) (c : 𝕜) (f g : 𝕜 → 𝕜') (x : 𝕜) :
    hirotaD1 m f (fun y ↦ c • g y) x = c • hirotaD1 m f g x := by
  simp only [hirotaD1_apply, iteratedDeriv_fun_const_smul_field, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm]

/-- Left constant multiplication compatibility of `Hirota.hirotaD1` under $C^m$ regularity. -/
theorem hirotaD1_const_mul_left {m : ℕ} (c : 𝕜') {f : 𝕜 → 𝕜'} (g : 𝕜 → 𝕜') {x : 𝕜}
    (hf : ContDiffAt 𝕜 m f x) :
    hirotaD1 m (fun y ↦ c * f y) g x = c * hirotaD1 m f g x := by
  rw [hirotaD1_apply, hirotaD1_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : ((m - k : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_le m k
  rw [iteratedDeriv_const_mul c (hf.of_le hle)]
  ring

/-- Right constant multiplication compatibility of `Hirota.hirotaD1` under $C^m$ regularity. -/
theorem hirotaD1_const_mul_right {m : ℕ} (c : 𝕜') (f : 𝕜 → 𝕜') {g : 𝕜 → 𝕜'} {x : 𝕜}
    (hg : ContDiffAt 𝕜 m g x) :
    hirotaD1 m f (fun y ↦ c * g y) x = c * hirotaD1 m f g x := by
  rw [hirotaD1_swap, hirotaD1_const_mul_left c f hg, mul_left_comm, ← hirotaD1_swap]

/-- Left additivity of `Hirota.hirotaD1` under $C^m$ regularity at `x`. -/
theorem hirotaD1_add_left {m : ℕ} {f₁ f₂ : 𝕜 → 𝕜'} (g : 𝕜 → 𝕜') {x : 𝕜}
    (hf₁ : ContDiffAt 𝕜 m f₁ x) (hf₂ : ContDiffAt 𝕜 m f₂ x) :
    hirotaD1 m (fun y ↦ f₁ y + f₂ y) g x = hirotaD1 m f₁ g x + hirotaD1 m f₂ g x := by
  rw [hirotaD1_apply, hirotaD1_apply, hirotaD1_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hle : ((m - k : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_le m k
  rw [iteratedDeriv_fun_add (hf₁.of_le hle) (hf₂.of_le hle)]
  ring

/-- Right additivity of `Hirota.hirotaD1` under $C^m$ regularity at `x`. -/
theorem hirotaD1_add_right {m : ℕ} (f : 𝕜 → 𝕜') {g₁ g₂ : 𝕜 → 𝕜'} {x : 𝕜}
    (hg₁ : ContDiffAt 𝕜 m g₁ x) (hg₂ : ContDiffAt 𝕜 m g₂ x) :
    hirotaD1 m f (fun y ↦ g₁ y + g₂ y) x = hirotaD1 m f g₁ x + hirotaD1 m f g₂ x := by
  rw [hirotaD1_swap, hirotaD1_add_left f hg₁ hg₂, mul_add, ← hirotaD1_swap, ← hirotaD1_swap]

end OneVariable

section QuotientDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {m : ℕ} {n : WithTop ℕ∞}
    {f : 𝕜 → 𝕜} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hmn : (m : WithTop ℕ∞) < n) :
    DifferentiableAt 𝕜 (iteratedDeriv m f) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv 𝕜 (Fin m) 𝕜).symm.differentiableAt).comp x
    (hf.differentiableAt_iteratedFDeriv hmn)

private lemma differentiableAt_deriv_of_contDiffAt_two {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 2 f x) : DifferentiableAt 𝕜 (deriv f) x := by
  rw [← iteratedDeriv_one]
  exact differentiableAt_iteratedDeriv_of_contDiffAt hf (by decide)

private lemma differentiableAt_iteratedDeriv_two_of_contDiffAt_three {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : ContDiffAt 𝕜 3 f x) : DifferentiableAt 𝕜 (iteratedDeriv 2 f) x :=
  differentiableAt_iteratedDeriv_of_contDiffAt hf (by decide)

/-- First derivative of a quotient expressed via `Hirota.hirotaD1`:
$(g / f)'(x) = D_x^1 \{g \cdot f\}(x) / f(x)^2$. -/
theorem deriv_div_eq_hirotaD1 {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : DifferentiableAt 𝕜 g x) (hf : DifferentiableAt 𝕜 f x) (hfx : f x ≠ 0) :
    deriv (fun y ↦ g y / f y) x = hirotaD1 1 g f x / f x ^ 2 := by
  rw [deriv_fun_div hg hf hfx, hirotaD1_one]

/-- Second derivative of a quotient expressed via `Hirota.hirotaD1`:
$(g / f)''(x) = D_x^2 \{g \cdot f\}(x) / f(x)^2 - g(x) D_x^2 \{f \cdot f\}(x) / f(x)^3$. -/
theorem iteratedDeriv_two_div_eq_hirotaD1 {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 2 g x) (hf : ContDiffAt 𝕜 2 f x) (hfx : f x ≠ 0) :
    iteratedDeriv 2 (fun y ↦ g y / f y) x =
      hirotaD1 2 g f x / f x ^ 2 - g x * hirotaD1 2 f f x / f x ^ 3 := by
  have hev :
      deriv (fun y ↦ g y / f y) =ᶠ[𝓝 x] fun y ↦ (deriv g y * f y - g y * deriv f y) / f y ^ 2 := by
    filter_upwards [hg.eventually (by decide), hf.eventually (by decide),
      hf.continuousAt.eventually_ne hfx] with y hgy hfy hfy0
    rw [deriv_div_eq_hirotaD1 (hgy.differentiableAt (by decide))
      (hfy.differentiableAt (by decide)) hfy0, hirotaD1_one]
  have h1 : iteratedDeriv 2 (fun y ↦ g y / f y) x =
      deriv (fun y ↦ (deriv g y * f y - g y * deriv f y) / f y ^ 2) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact hev.deriv_eq
  have hg0 : DifferentiableAt 𝕜 g x := hg.differentiableAt (by decide)
  have hf0 : DifferentiableAt 𝕜 f x := hf.differentiableAt (by decide)
  have hg1 : DifferentiableAt 𝕜 (deriv g) x := differentiableAt_deriv_of_contDiffAt_two hg
  have hf1 : DifferentiableAt 𝕜 (deriv f) x := differentiableAt_deriv_of_contDiffAt_two hf
  have hnum : DifferentiableAt 𝕜 (fun y ↦ deriv g y * f y - g y * deriv f y) x :=
    (hg1.mul hf0).sub (hg0.mul hf1)
  have hden : DifferentiableAt 𝕜 (fun y ↦ f y ^ 2) x := hf0.pow 2
  rw [h1, deriv_fun_div hnum hden (pow_ne_zero 2 hfx),
    deriv_fun_sub (hg1.fun_mul hf0) (hg0.fun_mul hf1),
    deriv_fun_mul hg1 hf0, deriv_fun_mul hg0 hf1, deriv_fun_pow hf0 2]
  have hg2 : deriv (deriv g) x = iteratedDeriv 2 g x := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)]
  have hf2 : deriv (deriv f) x = iteratedDeriv 2 f x := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)]
  rw [hg2, hf2, hirotaD1_two, hirotaD1_two_self]
  norm_num
  field_simp [hfx]
  ring

private lemma hasDerivAt_hirotaD1_two {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 3 g x) (hf : ContDiffAt 𝕜 3 f x) :
    HasDerivAt (fun y ↦ hirotaD1 2 g f y)
      (iteratedDeriv 3 g x * f x - iteratedDeriv 2 g x * deriv f x -
        deriv g x * iteratedDeriv 2 f x + g x * iteratedDeriv 3 f x) x := by
  have hg0 : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by decide)).hasDerivAt
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two (hg.of_le (by decide))).hasDerivAt
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two (hf.of_le (by decide))).hasDerivAt
  have hg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (differentiableAt_iteratedDeriv_two_of_contDiffAt_three hg).hasDerivAt
  have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (differentiableAt_iteratedDeriv_two_of_contDiffAt_three hf).hasDerivAt
  have heq : (fun y ↦ hirotaD1 2 g f y) = fun y ↦
      iteratedDeriv 2 g y * f y - 2 * deriv g y * deriv f y +
        g y * iteratedDeriv 2 f y := by
    ext y
    exact hirotaD1_two g f y
  rw [heq]
  have hcomb := ((hg2.fun_mul hf0).fun_sub ((hg1.const_mul 2).fun_mul hf1)).fun_add
    (hg0.fun_mul hf2)
  convert hcomb using 1
  ring

/-- Third derivative of a quotient expressed via `Hirota.hirotaD1` of orders $1, 2, 3$:
$(g / f)'''(x) = D_x^3 \{g \cdot f\}(x) / f(x)^2
  - 3 D_x^1 \{g \cdot f\}(x) D_x^2 \{f \cdot f\}(x) / f(x)^4$. -/
theorem iteratedDeriv_three_div_eq_hirotaD1 {f g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 3 g x) (hf : ContDiffAt 𝕜 3 f x) (hfx : f x ≠ 0) :
    iteratedDeriv 3 (fun y ↦ g y / f y) x =
      hirotaD1 3 g f x / f x ^ 2 -
        3 * hirotaD1 1 g f x * hirotaD1 2 f f x / f x ^ 4 := by
  have hev : iteratedDeriv 2 (fun y ↦ g y / f y) =ᶠ[𝓝 x]
      fun y ↦ hirotaD1 2 g f y / f y ^ 2 - g y * hirotaD1 2 f f y / f y ^ 3 := by
    filter_upwards [hg.eventually (by decide), hf.eventually (by decide),
      hf.continuousAt.eventually_ne hfx] with y hgy hfy hfy0
    exact iteratedDeriv_two_div_eq_hirotaD1 (hgy.of_le (by decide)) (hfy.of_le (by decide)) hfy0
  have hstep : iteratedDeriv 3 (fun y ↦ g y / f y) x =
      deriv (fun y ↦ hirotaD1 2 g f y / f y ^ 2 - g y * hirotaD1 2 f f y / f y ^ 3) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact hev.deriv_eq
  have hg0 : HasDerivAt g (deriv g x) x := (hg.differentiableAt (by decide)).hasDerivAt
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hd_gf := hasDerivAt_hirotaD1_two hg hf
  have hd_ff := hasDerivAt_hirotaD1_two hf hf
  have hf2 : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * deriv f x) x := by
    convert hf0.fun_pow 2 using 1
    ring
  have hf3 : HasDerivAt (fun y ↦ f y ^ 3) (3 * f x ^ 2 * deriv f x) x := by
    convert hf0.fun_pow 3 using 1
  have hq1 : HasDerivAt (fun y ↦ hirotaD1 2 g f y / f y ^ 2)
      (((iteratedDeriv 3 g x * f x - iteratedDeriv 2 g x * deriv f x -
          deriv g x * iteratedDeriv 2 f x + g x * iteratedDeriv 3 f x) * f x ^ 2 -
        hirotaD1 2 g f x * (2 * f x * deriv f x)) / (f x ^ 2) ^ 2) x :=
    hd_gf.fun_div hf2 (pow_ne_zero 2 hfx)
  have hq2 : HasDerivAt (fun y ↦ g y * hirotaD1 2 f f y / f y ^ 3)
      (((deriv g x * hirotaD1 2 f f x +
          g x * (iteratedDeriv 3 f x * f x - iteratedDeriv 2 f x * deriv f x -
            deriv f x * iteratedDeriv 2 f x + f x * iteratedDeriv 3 f x)) * f x ^ 3 -
        g x * hirotaD1 2 f f x * (3 * f x ^ 2 * deriv f x)) / (f x ^ 3) ^ 2) x :=
    (hg0.fun_mul hd_ff).fun_div hf3 (pow_ne_zero 3 hfx)
  rw [hstep, (hq1.fun_sub hq2).deriv, hirotaD1_one, hirotaD1_two, hirotaD1_two_self,
    hirotaD1_three]
  field_simp [hfx]
  ring

end QuotientDerivatives

/-! ### 2. Two-Variable Hirota Bilinear Operator -/

section TwoVariable

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- Mixed space-time partial derivative $\partial_s^m \partial_t^n f(s, t)$, defined by
iterated differentiation in the second argument followed by the first argument. -/
noncomputable def partialST (m n : ℕ) (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) : 𝕜' :=
  iteratedDeriv m (fun y ↦ iteratedDeriv n (fun r ↦ f y r) t) s

/-- Unapplied definitional equality for `Hirota.partialST`. -/
theorem partialST_def (m n : ℕ) (f : 𝕜 → 𝕜 → 𝕜') :
    partialST m n f = fun s t ↦
      iteratedDeriv m (fun y ↦ iteratedDeriv n (fun r ↦ f y r) t) s := by
  rfl

/-- Pointwise evaluation of `Hirota.partialST`. -/
@[simp, grind =]
theorem partialST_apply (m n : ℕ) (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST m n f s t = iteratedDeriv m (fun y ↦ iteratedDeriv n (fun r ↦ f y r) t) s := by
  rfl

/-- Zeroth-order evaluation of `Hirota.partialST`: $\partial_s^0 \partial_t^0 f(s, t) = f(s, t)$.
-/
theorem partialST_zero_zero (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST 0 0 f s t = f s t := by
  simp [partialST_apply]

/-- Pure $t$-derivative evaluation of `Hirota.partialST`:
$\partial_s^0 \partial_t^n f(s, t) = \partial_t^n f(s, t)$. -/
theorem partialST_zero_left (n : ℕ) (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST 0 n f s t = iteratedDeriv n (fun r ↦ f s r) t := by
  simp [partialST_apply]

/-- Pure $s$-derivative evaluation of `Hirota.partialST`:
$\partial_s^m \partial_t^0 f(s, t) = \partial_s^m f(s, t)$. -/
theorem partialST_zero_right (m : ℕ) (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST m 0 f s t = iteratedDeriv m (fun y ↦ f y t) s := by
  simp [partialST_apply]

/-- First $t$-derivative via `Hirota.partialST`. -/
theorem partialST_zero_one (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST 0 1 f s t = deriv (fun r ↦ f s r) t := by
  simp [partialST_apply]

/-- First $s$-derivative via `Hirota.partialST`. -/
theorem partialST_one_zero (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST 1 0 f s t = deriv (fun y ↦ f y t) s := by
  simp [partialST_apply]

/-- First mixed $(s, t)$-derivative via `Hirota.partialST`. -/
theorem partialST_one_one (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST 1 1 f s t = deriv (fun y ↦ deriv (fun r ↦ f y r) t) s := by
  simp [partialST_apply]

/-- Successor step in the $s$-order of `Hirota.partialST`. -/
theorem partialST_succ_left (m n : ℕ) (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST (m + 1) n f s t = deriv (fun y ↦ partialST m n f y t) s := by
  simp only [partialST_apply, iteratedDeriv_succ]

private lemma iteratedDeriv_zero_fun (k : ℕ) (x : 𝕜) :
    iteratedDeriv k (fun _ : 𝕜 ↦ (0 : 𝕜')) x = 0 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun _ : 𝕜 ↦ (0 : 𝕜')) = fun _ ↦ (0 : 𝕜') := funext ih
    rw [hfun, deriv_const]

/-- Mixed partial derivative of the zero function vanishes unconditionally. -/
theorem partialST_zero (m n : ℕ) (s t : 𝕜) :
    partialST m n (fun _ _ : 𝕜 ↦ (0 : 𝕜')) s t = 0 := by
  rw [partialST_apply]
  have hfun : (fun y : 𝕜 ↦ iteratedDeriv n (fun _ : 𝕜 ↦ (0 : 𝕜')) t) = fun _ ↦ (0 : 𝕜') := by
    ext y
    exact iteratedDeriv_zero_fun n t
  rw [hfun, iteratedDeriv_zero_fun]

/-- Mixed partial derivative commutes with negation unconditionally. -/
theorem partialST_neg (m n : ℕ) (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    partialST m n (fun u v ↦ -f u v) s t = -partialST m n f s t := by
  rw [partialST_apply]
  have hfun : (fun y ↦ iteratedDeriv n (fun r ↦ -f y r) t) =
      fun y ↦ -(iteratedDeriv n (fun r ↦ f y r) t) := by
    ext y
    exact iteratedDeriv_fun_neg n (fun r ↦ f y r) t
  rw [hfun, iteratedDeriv_fun_neg, partialST_apply]

private lemma contDiffAt_prod_iteratedDeriv_snd {f : 𝕜 → 𝕜 → 𝕜'} {b : ℕ} {a : ℕ∞ω}
    {s t : 𝕜} (hf : ContDiffAt 𝕜 (a + b) (Function.uncurry f) (s, t)) :
    ContDiffAt 𝕜 a (fun p : 𝕜 × 𝕜 ↦ iteratedDeriv b (fun v ↦ f p.1 v) p.2) (s, t) := by
  induction b generalizing a with
  | zero =>
    simpa only [Nat.cast_zero, add_zero, iteratedDeriv_zero, Function.uncurry_def] using hf
  | succ b ih =>
    have hf' : ContDiffAt 𝕜 ((a + 1) + b) (Function.uncurry f) (s, t) := by
      have hcast : (a + 1 : ℕ∞ω) + (b : ℕ∞ω) = a + ((b + 1 : ℕ) : ℕ∞ω) := by
        push_cast
        abel
      rwa [hcast]
    have hg := ih hf'
    have hg_comp : ContDiffAt 𝕜 (a + 1)
        (Function.uncurry fun (p : 𝕜 × 𝕜) (v : 𝕜) ↦
          iteratedDeriv b (fun w ↦ f p.1 w) v) ((s, t), t) :=
      hg.comp ((s, t), t) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hfd := hg_comp.fderiv contDiffAt_snd le_rfl
    have hclm := hfd.clm_apply (contDiffAt_const (c := (1 : 𝕜)))
    simpa [iteratedDeriv_succ, fderiv_apply_one_eq_deriv] using hclm

private lemma contDiffAt_partialST_prod {f : 𝕜 → 𝕜 → 𝕜'} {m n : ℕ} {a : ℕ∞ω}
    {s t : 𝕜} (hf : ContDiffAt 𝕜 (a + (m + n : ℕ)) (Function.uncurry f) (s, t)) :
    ContDiffAt 𝕜 a (fun p : 𝕜 × 𝕜 ↦ partialST m n f p.1 p.2) (s, t) := by
  induction m generalizing a with
  | zero =>
    simpa [partialST_apply, iteratedDeriv_zero] using
      contDiffAt_prod_iteratedDeriv_snd (a := a) (b := n) (by simpa using hf)
  | succ m ih =>
    have hf' : ContDiffAt 𝕜 ((a + 1) + (m + n : ℕ)) (Function.uncurry f) (s, t) := by
      have hcast : (a + 1 : ℕ∞ω) + ((m + n : ℕ) : ℕ∞ω) = a + ((m + 1 + n : ℕ) : ℕ∞ω) := by
        push_cast
        abel
      rwa [hcast]
    have hg := ih hf'
    have hg_comp : ContDiffAt 𝕜 (a + 1)
        (Function.uncurry fun (p : 𝕜 × 𝕜) (u : 𝕜) ↦ partialST m n f u p.2) ((s, t), s) :=
      hg.comp ((s, t), s) (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
    have hfd := hg_comp.fderiv contDiffAt_fst le_rfl
    have hclm := hfd.clm_apply (contDiffAt_const (c := (1 : 𝕜)))
    simpa [partialST_apply, iteratedDeriv_succ, fderiv_apply_one_eq_deriv] using hclm

private lemma natCast_ne_infty (k : ℕ) : (k : ℕ∞ω) ≠ ∞ :=
  fun h ↦ ENat.natCast_ne_top k (WithTop.coe_inj.mp h)

/-- Joint `ContDiffAt` regularity of `Hirota.partialST m n f` from joint `C^{a + m + n}`
regularity of `f`. -/
theorem contDiffAt_partialST {f : 𝕜 → 𝕜 → 𝕜'} {m n a : ℕ} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (a + m + n : ℕ) (Function.uncurry f) (s, t)) :
    ContDiffAt 𝕜 a (fun p : 𝕜 × 𝕜 ↦ partialST m n f p.1 p.2) (s, t) := by
  refine contDiffAt_partialST_prod (a := a) (m := m) (n := n) (hf.of_le ?_)
  push_cast
  exact le_of_eq (by abel)

private lemma eventually_contDiffAt_snd {f : 𝕜 → 𝕜 → 𝕜'} {m n : ℕ} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f) (s, t)) :
    ∀ᶠ y in 𝓝 s, ContDiffAt 𝕜 n (fun r ↦ f y r) t := by
  have hf_nat : ContDiffAt 𝕜 ((m + n : ℕ) : ℕ∞ω) (Function.uncurry f) (s, t) := by
    push_cast
    exact hf
  have hcont : ContinuousAt (fun y : 𝕜 ↦ (y, t)) s := continuousAt_id.prodMk continuousAt_const
  refine (hcont.eventually (hf_nat.eventually (natCast_ne_infty (m + n)))).mono fun y hy ↦ ?_
  have hslice : ContDiffAt 𝕜 (m + n : ℕ) (fun r ↦ f y r) t :=
    hy.comp t ((contDiffAt_const (𝕜 := 𝕜)).prodMk (contDiffAt_id (𝕜 := 𝕜)))
  exact hslice.of_le (by exact_mod_cast Nat.le_add_left n m)

/-- Constant left scalar multiplication commutes with `Hirota.partialST` under joint $C^{m + n}$
regularity. -/
theorem partialST_const_mul {m n : ℕ} {f : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜} (c : 𝕜')
    (hf : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f) (s, t)) :
    partialST m n (fun u v ↦ c * f u v) s t = c * partialST m n f s t := by
  have hev : (fun y ↦ iteratedDeriv n (fun r ↦ c * f y r) t) =ᶠ[𝓝 s]
      fun y ↦ c * iteratedDeriv n (fun r ↦ f y r) t := by
    filter_upwards [eventually_contDiffAt_snd hf] with y hfy
    exact iteratedDeriv_const_mul c hfy
  have hcd : ContDiffAt 𝕜 m (fun y ↦ iteratedDeriv n (fun r ↦ f y r) t) s := by
    have h0 := contDiffAt_partialST (f := f) (a := m) (m := 0) (n := n) (by
      have hcast : m + 0 + n = m + n := by omega
      rwa [hcast])
    have hmap : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ (y, t)) s :=
      (contDiffAt_id (𝕜 := 𝕜)).prodMk (contDiffAt_const (𝕜 := 𝕜))
    have hc := h0.comp s hmap
    simpa only [Function.comp_def, partialST_zero_left] using hc
  rw [partialST_apply, hev.iteratedDeriv_eq, iteratedDeriv_const_mul c hcd, partialST_apply]

/-- Additivity of `Hirota.partialST` under joint $C^{m + n}$ regularity. -/
theorem partialST_add {m n : ℕ} {f g : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f) (s, t))
    (hg : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry g) (s, t)) :
    partialST m n (fun u v ↦ f u v + g u v) s t =
      partialST m n f s t + partialST m n g s t := by
  have hev : (fun y ↦ iteratedDeriv n (fun r ↦ f y r + g y r) t) =ᶠ[𝓝 s]
      fun y ↦ iteratedDeriv n (fun r ↦ f y r) t + iteratedDeriv n (fun r ↦ g y r) t := by
    filter_upwards [eventually_contDiffAt_snd hf, eventually_contDiffAt_snd hg] with y hfy hgy
    exact iteratedDeriv_fun_add hfy hgy
  have hmap : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ (y, t)) s :=
    (contDiffAt_id (𝕜 := 𝕜)).prodMk (contDiffAt_const (𝕜 := 𝕜))
  have hcdf : ContDiffAt 𝕜 m (fun y ↦ iteratedDeriv n (fun r ↦ f y r) t) s := by
    have h0 := contDiffAt_partialST (f := f) (a := m) (m := 0) (n := n) (by
      have hcast : m + 0 + n = m + n := by omega
      rwa [hcast])
    have hc := h0.comp s hmap
    simpa only [Function.comp_def, partialST_zero_left] using hc
  have hcdg : ContDiffAt 𝕜 m (fun y ↦ iteratedDeriv n (fun r ↦ g y r) t) s := by
    have h0 := contDiffAt_partialST (f := g) (a := m) (m := 0) (n := n) (by
      have hcast : m + 0 + n = m + n := by omega
      rwa [hcast])
    have hc := h0.comp s hmap
    simpa only [Function.comp_def, partialST_zero_left] using hc
  rw [partialST_apply, hev.iteratedDeriv_eq, iteratedDeriv_fun_add hcdf hcdg,
    partialST_apply, partialST_apply]

/-- Subtractivity of `Hirota.partialST` under joint $C^{m + n}$ regularity. -/
theorem partialST_sub {m n : ℕ} {f g : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f) (s, t))
    (hg : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry g) (s, t)) :
    partialST m n (fun u v ↦ f u v - g u v) s t =
      partialST m n f s t - partialST m n g s t := by
  have heq : (fun u v ↦ f u v - g u v) = fun u v ↦ f u v + -g u v := by
    ext u v
    exact sub_eq_add_neg _ _
  have hng : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry fun u v ↦ -g u v) (s, t) := hg.neg
  rw [heq, partialST_add hf hng, partialST_neg, sub_eq_add_neg]

/-- Schwarz symmetry for first-order mixed partials of `Hirota.partialST`. -/
theorem partialST_one_one_comm {f : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (minSmoothness 𝕜 2) (Function.uncurry f) (s, t)) :
    partialST 1 1 f s t = deriv (fun r ↦ deriv (fun y ↦ f y r) s) t := by
  rw [partialST_one_one]
  exact deriv_deriv_comm hf

/-- Successor step in the $t$-order of `Hirota.partialST` under joint smoothness. -/
theorem partialST_succ_right {m n : ℕ} {f : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (minSmoothness 𝕜 2 + (m + n : ℕ)) (Function.uncurry f) (s, t)) :
    partialST m (n + 1) f s t = deriv (fun r ↦ partialST m n f s r) t := by
  induction m generalizing s with
  | zero =>
    simp only [partialST_apply, iteratedDeriv_zero, iteratedDeriv_succ]
  | succ m ih =>
    have hle :
        minSmoothness 𝕜 ((m + n + 3 : ℕ) : ℕ∞ω) ≤
          minSmoothness 𝕜 2 + ((m + 1 + n : ℕ) : ℕ∞ω) := by
      have hcast : ((m + n + 3 : ℕ) : ℕ∞ω) = (2 : ℕ∞ω) + ((m + 1 + n : ℕ) : ℕ∞ω) := by
        push_cast
        abel
      rw [hcast, minSmoothness_add]
    have hne : minSmoothness 𝕜 ((m + n + 3 : ℕ) : ℕ∞ω) ≠ ∞ := by
      rw [ne_eq, minSmoothness_eq_infty]
      rintro ⟨h, _⟩
      exact natCast_ne_infty (m + n + 3) h
    have hev_cd : ∀ᶠ y in 𝓝 s,
        ContDiffAt 𝕜 (minSmoothness 𝕜 2 + (m + n : ℕ)) (Function.uncurry f) (y, t) := by
      have hcd := (hf.of_le hle).eventually hne
      have hcont : ContinuousAt (fun y : 𝕜 ↦ (y, t)) s := continuousAt_id.prodMk continuousAt_const
      refine (hcont.eventually hcd).mono fun y hy ↦ ?_
      refine hy.of_le ?_
      have hcast : ((m + n + 3 : ℕ) : ℕ∞ω) = (2 : ℕ∞ω) + ((m + 1 + n : ℕ) : ℕ∞ω) := by
        push_cast
        abel
      rw [hcast, minSmoothness_add]
      gcongr
      omega
    have hev : (fun y ↦ partialST m (n + 1) f y t) =ᶠ[𝓝 s]
        fun y ↦ deriv (fun r ↦ partialST m n f y r) t :=
      hev_cd.mono fun y hy ↦ ih hy
    have hle_mn : minSmoothness 𝕜 2 + ((m + n : ℕ) : ℕ∞ω) ≤
        minSmoothness 𝕜 2 + ((m + 1 + n : ℕ) : ℕ∞ω) := by
      gcongr
      omega
    have hg : ContDiffAt 𝕜 (minSmoothness 𝕜 2)
        (Function.uncurry fun y r ↦ partialST m n f y r) (s, t) :=
      contDiffAt_partialST_prod (a := minSmoothness 𝕜 2) (m := m) (n := n) (hf.of_le hle_mn)
    have hcomm := deriv_deriv_comm hg
    dsimp only [Function.uncurry_apply_pair] at hcomm
    rw [partialST_succ_left, hev.deriv_eq, hcomm]
    simp only [partialST_succ_left]

/-- Full Schwarz symmetry for `Hirota.partialST`: under joint smoothness of order
`minSmoothness 𝕜 2 + (m + n)`, partial differentiation in $s$ and $t$ commutes. -/
theorem partialST_comm {m n : ℕ} {f : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (minSmoothness 𝕜 2 + (m + n : ℕ)) (Function.uncurry f) (s, t)) :
    partialST m n f s t = partialST n m (fun r y ↦ f y r) t s := by
  induction n generalizing t with
  | zero =>
    simp only [partialST_apply, iteratedDeriv_zero]
  | succ n ih =>
    have hle :
        minSmoothness 𝕜 ((m + n + 3 : ℕ) : ℕ∞ω) ≤
          minSmoothness 𝕜 2 + ((m + (n + 1) : ℕ) : ℕ∞ω) := by
      have hcast : ((m + n + 3 : ℕ) : ℕ∞ω) = (2 : ℕ∞ω) + ((m + (n + 1) : ℕ) : ℕ∞ω) := by
        push_cast
        abel
      rw [hcast, minSmoothness_add]
    have hne : minSmoothness 𝕜 ((m + n + 3 : ℕ) : ℕ∞ω) ≠ ∞ := by
      rw [ne_eq, minSmoothness_eq_infty]
      rintro ⟨h, _⟩
      exact natCast_ne_infty (m + n + 3) h
    have hev_cd : ∀ᶠ r in 𝓝 t,
        ContDiffAt 𝕜 (minSmoothness 𝕜 2 + (m + n : ℕ)) (Function.uncurry f) (s, r) := by
      have hcd := (hf.of_le hle).eventually hne
      have hcont : ContinuousAt (fun r : 𝕜 ↦ (s, r)) t := continuousAt_const.prodMk continuousAt_id
      refine (hcont.eventually hcd).mono fun r hr ↦ ?_
      refine hr.of_le ?_
      have hcast : ((m + n + 3 : ℕ) : ℕ∞ω) = (2 : ℕ∞ω) + ((m + (n + 1) : ℕ) : ℕ∞ω) := by
        push_cast
        abel
      rw [hcast, minSmoothness_add]
      gcongr
      omega
    have hev : (fun r ↦ partialST m n f s r) =ᶠ[𝓝 t]
        fun r ↦ partialST n m (fun r' y ↦ f y r') r s :=
      hev_cd.mono fun r hr ↦ ih hr
    have hle_mn : minSmoothness 𝕜 2 + ((m + n : ℕ) : ℕ∞ω) ≤
        minSmoothness 𝕜 2 + ((m + (n + 1) : ℕ) : ℕ∞ω) := by
      gcongr
      omega
    rw [partialST_succ_right (hf.of_le hle_mn), hev.deriv_eq, partialST_succ_left]

/-- First-coordinate derivative witness for `Hirota.partialST m n f` over `ℝ` at a `C^{m + n + 1}`
point. -/
theorem hasDerivAt_partialST_fst {f : ℝ → ℝ → ℝ} {m n : ℕ} {s t : ℝ}
    (hf : ContDiffAt ℝ (m + n + 1 : ℕ) (Function.uncurry f) (s, t)) :
    HasDerivAt (fun u ↦ partialST m n f u t) (partialST (m + 1) n f s t) s := by
  have hcd0 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ partialST m n f p.1 p.2) (s, t) :=
    contDiffAt_partialST (by
      have h : 1 + m + n = m + n + 1 := by omega
      rwa [h])
  have hmap : ContDiffAt ℝ 1 (fun u : ℝ ↦ (u, t)) s :=
    (contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ))
  have hcd := hcd0.comp s hmap
  rw [partialST_succ_left]
  exact (hcd.differentiableAt one_ne_zero).hasDerivAt

/-- Second-coordinate derivative witness for `Hirota.partialST m n f` over `ℝ` at a
`C^{m + n + 2}` point. -/
theorem hasDerivAt_partialST_snd {f : ℝ → ℝ → ℝ} {m n : ℕ} {s t : ℝ}
    (hf : ContDiffAt ℝ (m + n + 2 : ℕ) (Function.uncurry f) (s, t)) :
    HasDerivAt (fun r ↦ partialST m n f s r) (partialST m (n + 1) f s t) t := by
  have hcd0 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ partialST m n f p.1 p.2) (s, t) :=
    contDiffAt_partialST (hf.of_le (by exact_mod_cast (by omega : 1 + m + n ≤ m + n + 2)))
  have hmap : ContDiffAt ℝ 1 (fun r : ℝ ↦ (s, r)) t :=
    (contDiffAt_const (𝕜 := ℝ)).prodMk (contDiffAt_id (𝕜 := ℝ))
  have hcd : ContDiffAt ℝ 1 (fun r ↦ partialST m n f s r) t := hcd0.comp t hmap
  have hsucc := partialST_succ_right (m := m) (n := n) (f := f) (s := s) (t := t) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    refine hf.of_le ?_
    push_cast
    exact le_of_eq (by abel))
  rw [hsucc]
  exact (hcd.differentiableAt one_ne_zero).hasDerivAt

/-- The two-variable Hirota bilinear differential operator $D_s^m D_t^n \{f \cdot g\}(s, t)$
of orders $m, n \in \mathbb{N}$ on functions $f, g : \mathbb{K} \to \mathbb{K} \to \mathbb{K}'$. -/
noncomputable def hirotaD2 (m n : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) : 𝕜' :=
  ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
    (-1 : 𝕜') ^ (j + k) * (Nat.choose m j : 𝕜') * (Nat.choose n k : 𝕜') *
      partialST (m - j) (n - k) f s t * partialST j k g s t

/-- Unapplied definitional equality for `Hirota.hirotaD2`. -/
theorem hirotaD2_def (m n : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') :
    hirotaD2 m n f g = fun s t ↦
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (-1 : 𝕜') ^ (j + k) * (Nat.choose m j : 𝕜') * (Nat.choose n k : 𝕜') *
          partialST (m - j) (n - k) f s t * partialST j k g s t := by
  rfl

/-- Pointwise evaluation of `Hirota.hirotaD2`. -/
@[simp, grind =]
theorem hirotaD2_apply (m n : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 m n f g s t =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (-1 : 𝕜') ^ (j + k) * (Nat.choose m j : 𝕜') * (Nat.choose n k : 𝕜') *
          partialST (m - j) (n - k) f s t * partialST j k g s t := by
  rfl

/-- Reduction of $D_s^m D_t^0 \{f \cdot g\}(s, t)$ to the one-variable operator in $s$. -/
theorem hirotaD2_eq_hirotaD1_left (m : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 m 0 f g s t = hirotaD1 m (fun y ↦ f y t) (fun y ↦ g y t) s := by
  simp [hirotaD2_apply, hirotaD1_apply]

/-- Reduction of $D_s^0 D_t^n \{f \cdot g\}(s, t)$ to the one-variable operator in $t$. -/
theorem hirotaD2_eq_hirotaD1_right (n : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 0 n f g s t = hirotaD1 n (f s) (g s) t := by
  simp [hirotaD2_apply, hirotaD1_apply]

/-- Zeroth-order two-variable Hirota operator:
$D_s^0 D_t^0 \{f \cdot g\}(s, t) = f(s, t) g(s, t)$. -/
theorem hirotaD2_zero_zero (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 0 0 f g s t = f s t * g s t := by
  rw [hirotaD2_eq_hirotaD1_left, hirotaD1_zero]

/-- Pure first $t$-order Hirota operator:
$D_s^0 D_t^1 \{f \cdot g\}(s, t) = f_t(s, t) g(s, t) - f(s, t) g_t(s, t)$. -/
theorem hirotaD2_zero_one (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 0 1 f g s t =
      deriv (fun r ↦ f s r) t * g s t - f s t * deriv (fun r ↦ g s r) t := by
  rw [hirotaD2_eq_hirotaD1_right, hirotaD1_one]

/-- Pure first $s$-order Hirota operator:
$D_s^1 D_t^0 \{f \cdot g\}(s, t) = f_s(s, t) g(s, t) - f(s, t) g_s(s, t)$. -/
theorem hirotaD2_one_zero (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 1 0 f g s t =
      deriv (fun y ↦ f y t) s * g s t - f s t * deriv (fun y ↦ g y t) s := by
  rw [hirotaD2_eq_hirotaD1_left, hirotaD1_one]

/-- Mixed first-order Hirota operator:
$D_s D_t \{f \cdot g\} = (\partial_s \partial_t f) g - f_s g_t - f_t g_s +
f (\partial_s \partial_t g)$. -/
theorem hirotaD2_one_one (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 1 1 f g s t =
      partialST 1 1 f s t * g s t -
        deriv (fun y ↦ f y t) s * deriv (fun r ↦ g s r) t -
        deriv (fun r ↦ f s r) t * deriv (fun y ↦ g y t) s +
        f s t * partialST 1 1 g s t := by
  rw [hirotaD2_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
    partialST_zero_zero, partialST_zero_one, partialST_one_zero]
  ring

/-- Mixed third-order Hirota operator:
$D_s D_t^2 \{f \cdot g\} = (\partial_s \partial_t^2 f) g - 2 (\partial_s \partial_t f) g_t +
f_s g_{tt} - f_{tt} g_s + 2 f_t (\partial_s \partial_t g) - f (\partial_s \partial_t^2 g)$. -/
theorem hirotaD2_one_two (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 1 2 f g s t =
      partialST 1 2 f s t * g s t -
        2 * partialST 1 1 f s t * deriv (fun r ↦ g s r) t +
        deriv (fun y ↦ f y t) s * iteratedDeriv 2 (fun r ↦ g s r) t -
        iteratedDeriv 2 (fun r ↦ f s r) t * deriv (fun y ↦ g y t) s +
        2 * deriv (fun r ↦ f s r) t * partialST 1 1 g s t -
        f s t * partialST 1 2 g s t := by
  rw [hirotaD2_apply]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
    partialST_one_zero, partialST_zero_left]
  norm_num [Nat.choose]; ring

/-- Pure second $s$-order Hirota operator:
$D_s^2 \{f \cdot g\} = f_{ss} g - 2 f_s g_s + f g_{ss}$. -/
theorem hirotaD2_two_zero (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 2 0 f g s t =
      iteratedDeriv 2 (fun y ↦ f y t) s * g s t -
        2 * deriv (fun y ↦ f y t) s * deriv (fun y ↦ g y t) s +
        f s t * iteratedDeriv 2 (fun y ↦ g y t) s := by
  rw [hirotaD2_eq_hirotaD1_left, hirotaD1_two]

/-- Pure third $s$-order Hirota operator:
$D_s^3 \{f \cdot g\} = f_{sss} g - 3 f_{ss} g_s + 3 f_s g_{ss} - f g_{sss}$. -/
theorem hirotaD2_three_zero (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 3 0 f g s t =
      iteratedDeriv 3 (fun y ↦ f y t) s * g s t -
        3 * iteratedDeriv 2 (fun y ↦ f y t) s * deriv (fun y ↦ g y t) s +
        3 * deriv (fun y ↦ f y t) s * iteratedDeriv 2 (fun y ↦ g y t) s -
        f s t * iteratedDeriv 3 (fun y ↦ g y t) s := by
  rw [hirotaD2_eq_hirotaD1_left, hirotaD1_three]

/-- Pure fourth $s$-order Hirota operator:
$D_s^4 \{f \cdot g\} = f_{4s} g - 4 f_{3s} g_s + 6 f_{ss} g_{ss} - 4 f_s g_{3s} + f g_{4s}$. -/
theorem hirotaD2_four_zero (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 4 0 f g s t =
      iteratedDeriv 4 (fun y ↦ f y t) s * g s t -
        4 * iteratedDeriv 3 (fun y ↦ f y t) s * deriv (fun y ↦ g y t) s +
        6 * iteratedDeriv 2 (fun y ↦ f y t) s * iteratedDeriv 2 (fun y ↦ g y t) s -
        4 * deriv (fun y ↦ f y t) s * iteratedDeriv 3 (fun y ↦ g y t) s +
        f s t * iteratedDeriv 4 (fun y ↦ g y t) s := by
  rw [hirotaD2_eq_hirotaD1_left, hirotaD1_four]

/-- Graded exchange symmetry of `Hirota.hirotaD2`:
$D_s^m D_t^n \{g \cdot f\}(s, t) = (-1)^{m + n} D_s^m D_t^n \{f \cdot g\}(s, t)$. -/
theorem hirotaD2_swap (m n : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 m n g f s t = (-1 : 𝕜') ^ (m + n) * hirotaD2 m n f g s t := by
  rw [hirotaD2_apply, hirotaD2_apply, ← Finset.sum_flip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_flip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.sub_sub_self hjm, Nat.sub_sub_self hkn, Nat.choose_symm hjm, Nat.choose_symm hkn,
    pow_add, pow_add, neg_one_pow_sub hjm, neg_one_pow_sub hkn]
  ring

/-- Odd total-order self-bilinear vanishing for `Hirota.hirotaD2`: if $m + n$ is odd and $2$ is
invertible in $\mathbb{K}'$, then $D_s^m D_t^n \{f \cdot f\}(s, t) = 0$. -/
theorem hirotaD2_self_odd [CharZero 𝕜] {m n : ℕ} (hmn : Odd (m + n))
    (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) : hirotaD2 m n f f s t = 0 := by
  have hswap := hirotaD2_swap m n f f s t
  rw [hmn.neg_one_pow] at hswap
  have htwo : (2 : 𝕜) • hirotaD2 m n f f s t = 0 := by
    rw [two_smul]
    linear_combination hswap
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Left zero annihilation of `Hirota.hirotaD2`. -/
theorem hirotaD2_zero_left (m n : ℕ) (g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 m n (fun _ _ : 𝕜 ↦ (0 : 𝕜')) g s t = 0 := by
  simp [hirotaD2_apply]

/-- Right zero annihilation of `Hirota.hirotaD2`. -/
theorem hirotaD2_zero_right (m n : ℕ) (f : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 m n f (fun _ _ : 𝕜 ↦ (0 : 𝕜')) s t = 0 := by
  simp [hirotaD2_apply]

/-- Left negation equivariance of `Hirota.hirotaD2`. -/
theorem hirotaD2_neg_left (m n : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 m n (fun u v ↦ -f u v) g s t = -hirotaD2 m n f g s t := by
  simp only [hirotaD2_apply, partialST_neg, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Right negation equivariance of `Hirota.hirotaD2`. -/
theorem hirotaD2_neg_right (m n : ℕ) (f g : 𝕜 → 𝕜 → 𝕜') (s t : 𝕜) :
    hirotaD2 m n f (fun u v ↦ -g u v) s t = -hirotaD2 m n f g s t := by
  simp only [hirotaD2_apply, partialST_neg, mul_neg, Finset.sum_neg_distrib]

/-- Left constant scalar multiplication compatibility of `Hirota.hirotaD2` under joint
$C^{m + n}$ regularity. -/
theorem hirotaD2_const_mul_left {m n : ℕ} {f g : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜} (c : 𝕜')
    (hf : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f) (s, t)) :
    hirotaD2 m n (fun u v ↦ c * f u v) g s t = c * hirotaD2 m n f g s t := by
  rw [hirotaD2_apply, hirotaD2_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hle : ((m - j + (n - k) : ℕ) : ℕ∞ω) ≤ ((m + n : ℕ) : ℕ∞ω) := by
    norm_cast
    omega
  rw [partialST_const_mul c (hf.of_le hle)]
  ring

/-- Right constant scalar multiplication compatibility of `Hirota.hirotaD2` under joint
$C^{m + n}$ regularity. -/
theorem hirotaD2_const_mul_right {m n : ℕ} {f g : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜} (c : 𝕜')
    (hg : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry g) (s, t)) :
    hirotaD2 m n f (fun u v ↦ c * g u v) s t = c * hirotaD2 m n f g s t := by
  rw [hirotaD2_apply, hirotaD2_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hle : ((j + k : ℕ) : ℕ∞ω) ≤ ((m + n : ℕ) : ℕ∞ω) := by
    norm_cast
    omega
  rw [partialST_const_mul c (hg.of_le hle)]
  ring

/-- Left additivity of `Hirota.hirotaD2` under joint $C^{m + n}$ regularity. -/
theorem hirotaD2_add_left {m n : ℕ} {f₁ f₂ g : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf₁ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f₁) (s, t))
    (hf₂ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f₂) (s, t)) :
    hirotaD2 m n (fun u v ↦ f₁ u v + f₂ u v) g s t =
      hirotaD2 m n f₁ g s t + hirotaD2 m n f₂ g s t := by
  rw [hirotaD2_apply, hirotaD2_apply, hirotaD2_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hle : ((m - j + (n - k) : ℕ) : ℕ∞ω) ≤ ((m + n : ℕ) : ℕ∞ω) := by
    norm_cast
    omega
  rw [partialST_add (hf₁.of_le hle) (hf₂.of_le hle)]
  ring

/-- Right additivity of `Hirota.hirotaD2` under joint $C^{m + n}$ regularity. -/
theorem hirotaD2_add_right {m n : ℕ} {f g₁ g₂ : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hg₁ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry g₁) (s, t))
    (hg₂ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry g₂) (s, t)) :
    hirotaD2 m n f (fun u v ↦ g₁ u v + g₂ u v) s t =
      hirotaD2 m n f g₁ s t + hirotaD2 m n f g₂ s t := by
  rw [hirotaD2_apply, hirotaD2_apply, hirotaD2_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hle : ((j + k : ℕ) : ℕ∞ω) ≤ ((m + n : ℕ) : ℕ∞ω) := by
    norm_cast
    omega
  rw [partialST_add (hg₁.of_le hle) (hg₂.of_le hle)]
  ring

/-- Left subtractivity of `Hirota.hirotaD2` under joint $C^{m + n}$ regularity. -/
theorem hirotaD2_sub_left {m n : ℕ} {f₁ f₂ g : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf₁ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f₁) (s, t))
    (hf₂ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry f₂) (s, t)) :
    hirotaD2 m n (fun u v ↦ f₁ u v - f₂ u v) g s t =
      hirotaD2 m n f₁ g s t - hirotaD2 m n f₂ g s t := by
  have hnf₂ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry fun u v ↦ -f₂ u v) (s, t) := hf₂.neg
  simp_rw [sub_eq_add_neg]
  rw [hirotaD2_add_left hf₁ hnf₂, hirotaD2_neg_left]

/-- Right subtractivity of `Hirota.hirotaD2` under joint $C^{m + n}$ regularity. -/
theorem hirotaD2_sub_right {m n : ℕ} {f g₁ g₂ : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hg₁ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry g₁) (s, t))
    (hg₂ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry g₂) (s, t)) :
    hirotaD2 m n f (fun u v ↦ g₁ u v - g₂ u v) s t =
      hirotaD2 m n f g₁ s t - hirotaD2 m n f g₂ s t := by
  have hng₂ : ContDiffAt 𝕜 (m + n : ℕ) (Function.uncurry fun u v ↦ -g₂ u v) (s, t) := hg₂.neg
  simp_rw [sub_eq_add_neg]
  rw [hirotaD2_add_right hg₁ hng₂, hirotaD2_neg_right]

/-- Shift-difference Leibniz representation of `Hirota.hirotaD2`: when $f$ and $g$ are jointly
$C^{m+n}$ at $(s, t)$, iterated differentiation at $(y, z) = (0, 0)$ of
$f(s + y, t + z) g(s - y, t - z)$ yields $D_s^m D_t^n \{f \cdot g\}(s, t)$. -/
theorem hirotaD2_eq_iteratedDeriv_shift {m n : ℕ} {f g : 𝕜 → 𝕜 → 𝕜'} {s t : 𝕜}
    (hf : ContDiffAt 𝕜 (m + n) (Function.uncurry f) (s, t))
    (hg : ContDiffAt 𝕜 (m + n) (Function.uncurry g) (s, t)) :
    iteratedDeriv m
        (fun y ↦ iteratedDeriv n (fun z ↦ f (s + y) (t + z) * g (s - y) (t - z)) 0) 0 =
      hirotaD2 m n f g s t := by
  have hf_nat : ContDiffAt 𝕜 ((m + n : ℕ) : ℕ∞ω) (Function.uncurry f) (s, t) := by
    push_cast
    exact hf
  have hg_nat : ContDiffAt 𝕜 ((m + n : ℕ) : ℕ∞ω) (Function.uncurry g) (s, t) := by
    push_cast
    exact hg
  have hne : ((m + n : ℕ) : ℕ∞ω) ≠ ∞ := natCast_ne_infty (m + n)
  have hfn : ∀ᶠ y in 𝓝 (0 : 𝕜), ContDiffAt 𝕜 n (f (s + y)) t := by
    have hcont : ContinuousAt (fun y : 𝕜 ↦ (s + y, t)) 0 :=
      (continuousAt_const.add continuousAt_id).prodMk continuousAt_const
    have hcd : ∀ᶠ p in 𝓝 ((s + 0, t) : 𝕜 × 𝕜),
        ContDiffAt 𝕜 ((m + n : ℕ) : ℕ∞ω) (Function.uncurry f) p := by
      simpa only [add_zero] using hf_nat.eventually hne
    refine (hcont.eventually hcd).mono fun y hy ↦ ?_
    have hslice : ContDiffAt 𝕜 (m + n : ℕ) (f (s + y)) t :=
      hy.comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact hslice.of_le (by exact_mod_cast Nat.le_add_left n m)
  have hgn : ∀ᶠ y in 𝓝 (0 : 𝕜), ContDiffAt 𝕜 n (g (s - y)) t := by
    have hcont : ContinuousAt (fun y : 𝕜 ↦ (s - y, t)) 0 :=
      (continuousAt_const.sub continuousAt_id).prodMk continuousAt_const
    have hcd : ∀ᶠ p in 𝓝 ((s - 0, t) : 𝕜 × 𝕜),
        ContDiffAt 𝕜 ((m + n : ℕ) : ℕ∞ω) (Function.uncurry g) p := by
      simpa only [sub_zero] using hg_nat.eventually hne
    refine (hcont.eventually hcd).mono fun y hy ↦ ?_
    have hslice : ContDiffAt 𝕜 (m + n : ℕ) (g (s - y)) t :=
      hy.comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact hslice.of_le (by exact_mod_cast Nat.le_add_left n m)
  have hev_inner :
      (fun y ↦ iteratedDeriv n (fun z ↦ f (s + y) (t + z) * g (s - y) (t - z)) 0) =ᶠ[𝓝 (0 : 𝕜)]
        fun y ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : 𝕜') ^ k * (Nat.choose n k : 𝕜') *
            iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t *
            iteratedDeriv k (fun r ↦ g (s - y) r) t := by
    filter_upwards [hfn, hgn] with y hfy hgy
    simpa only [hirotaD1_apply] using hirotaD1_eq_iteratedDeriv_shift hfy hgy
  rw [hev_inner.iteratedDeriv_eq]
  have hF : ∀ k ≤ n, ContDiffAt 𝕜 m (fun u ↦ iteratedDeriv (n - k) (fun r ↦ f u r) t) s := by
    intro k hk
    have hle : (m : ℕ∞ω) + ((n - k : ℕ) : ℕ∞ω) ≤ ((m + n : ℕ) : ℕ∞ω) := by
      norm_cast
      omega
    exact (contDiffAt_prod_iteratedDeriv_snd (hf_nat.of_le hle)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have hG : ∀ k ≤ n, ContDiffAt 𝕜 m (fun u ↦ iteratedDeriv k (fun r ↦ g u r) t) s := by
    intro k hk
    have hle : (m : ℕ∞ω) + (k : ℕ∞ω) ≤ ((m + n : ℕ) : ℕ∞ω) := by
      norm_cast
      omega
    exact (contDiffAt_prod_iteratedDeriv_snd (hg_nat.of_le hle)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have hsum : iteratedDeriv m (fun y ↦ ∑ k ∈ Finset.range (n + 1),
      (-1 : 𝕜') ^ k * (Nat.choose n k : 𝕜') *
        iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t *
        iteratedDeriv k (fun r ↦ g (s - y) r) t) 0 =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv m (fun y ↦
        (-1 : 𝕜') ^ k * (Nat.choose n k : 𝕜') *
          (iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t *
            iteratedDeriv k (fun r ↦ g (s - y) r) t)) 0 := by
    have hcd : ∀ k ∈ Finset.range (n + 1), ContDiffAt 𝕜 m (fun y ↦
        (-1 : 𝕜') ^ k * (Nat.choose n k : 𝕜') *
          (iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t *
            iteratedDeriv k (fun r ↦ g (s - y) r) t)) 0 := by
      intro k hk
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hFs : ContDiffAt 𝕜 m (fun y ↦ iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t) 0 := by
        have h1 : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ s + y) 0 := contDiffAt_const.add contDiffAt_id
        have hf' : ContDiffAt 𝕜 m (fun u ↦ iteratedDeriv (n - k) (fun r ↦ f u r) t) (s + 0) := by
          simpa only [add_zero] using hF k hle
        exact hf'.comp 0 h1
      have hGs : ContDiffAt 𝕜 m (fun y ↦ iteratedDeriv k (fun r ↦ g (s - y) r) t) 0 := by
        have h2 : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ s - y) 0 := contDiffAt_const.sub contDiffAt_id
        have hg' : ContDiffAt 𝕜 m (fun u ↦ iteratedDeriv k (fun r ↦ g u r) t) (s - 0) := by
          simpa only [sub_zero] using hG k hle
        exact hg'.comp 0 h2
      exact contDiffAt_const.mul (hFs.mul hGs)
    have hfun : (fun y ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : 𝕜') ^ k * (Nat.choose n k : 𝕜') *
          iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t *
          iteratedDeriv k (fun r ↦ g (s - y) r) t) =
        fun y ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : 𝕜') ^ k * (Nat.choose n k : 𝕜') *
            (iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t *
              iteratedDeriv k (fun r ↦ g (s - y) r) t) := by
      funext y
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun]
    exact iteratedDeriv_fun_sum (I := Finset.range (n + 1)) (x := (0 : 𝕜)) hcd
  rw [hsum, hirotaD2_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hprod : ContDiffAt 𝕜 m (fun y ↦
      iteratedDeriv (n - k) (fun r ↦ f (s + y) r) t *
        iteratedDeriv k (fun r ↦ g (s - y) r) t) 0 := by
    have h1 : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ s + y) 0 := contDiffAt_const.add contDiffAt_id
    have h2 : ContDiffAt 𝕜 m (fun y : 𝕜 ↦ s - y) 0 := contDiffAt_const.sub contDiffAt_id
    have hf' : ContDiffAt 𝕜 m (fun u ↦ iteratedDeriv (n - k) (fun r ↦ f u r) t) (s + 0) := by
      simpa only [add_zero] using hF k hle
    have hg' : ContDiffAt 𝕜 m (fun u ↦ iteratedDeriv k (fun r ↦ g u r) t) (s - 0) := by
      simpa only [sub_zero] using hG k hle
    exact (hf'.comp 0 h1).mul (hg'.comp 0 h2)
  rw [iteratedDeriv_const_mul ((-1 : 𝕜') ^ k * (Nat.choose n k : 𝕜')) hprod,
    hirotaD1_eq_iteratedDeriv_shift (hF k hle) (hG k hle), hirotaD1_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [partialST_apply]
  rw [pow_add]
  ring

private lemma iteratedDeriv_exp_affine (a : ℕ) (k c s : ℝ) :
    iteratedDeriv a (fun y ↦ Real.exp (k * y + c)) s = k ^ a * Real.exp (k * s + c) := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have heq : (iteratedDeriv a fun y ↦ Real.exp (k * y + c)) =
        fun y ↦ k ^ a * Real.exp (k * y + c) := funext fun y ↦ ih y
    rw [heq]
    have hd : HasDerivAt (fun y ↦ k ^ a * Real.exp (k * y + c))
        (k ^ a * (Real.exp (k * s + c) * (k * 1))) s := by
      simpa only [id_eq] using
        (((hasDerivAt_id s).const_mul k).add_const c).exp.const_mul (k ^ a)
    rw [hd.deriv, pow_succ]
    ring

private lemma partialST_exp_linear (a b : ℕ) (k w δ s t : ℝ) :
    partialST a b (fun u v ↦ Real.exp (k * u + w * v + δ)) s t =
      k ^ a * w ^ b * Real.exp (k * s + w * t + δ) := by
  rw [partialST_apply]
  have hinner : (fun y ↦ iteratedDeriv b (fun r ↦ Real.exp (k * y + w * r + δ)) t) =
      fun y ↦ w ^ b * Real.exp (k * y + (w * t + δ)) := by
    ext y
    have hfun : (fun r ↦ Real.exp (k * y + w * r + δ)) =
        fun r ↦ Real.exp (w * r + (k * y + δ)) := by
      ext r
      ring_nf
    rw [hfun, iteratedDeriv_exp_affine b w (k * y + δ) t]
    ring_nf
  rw [hinner, iteratedDeriv_const_mul_field (w ^ b) (fun y ↦ Real.exp (k * y + (w * t + δ))),
    iteratedDeriv_exp_affine a k (w * t + δ) s]
  ring_nf

/-- Eigenfunction identity of `Hirota.hirotaD2` on exponential plane waves:
$D_s^m D_t^n \{\mathrm{e}^{k_1 s + \omega_1 t + \delta_1} \cdot
\mathrm{e}^{k_2 s + \omega_2 t + \delta_2}\} =
(k_1 - k_2)^m (\omega_1 - \omega_2)^n \mathrm{e}^{(k_1 + k_2)s + (\omega_1 + \omega_2)t +
(\delta_1 + \delta_2)}$. -/
theorem hirotaD2_exp_linear (m n : ℕ) (k₁ w₁ δ₁ k₂ w₂ δ₂ s t : ℝ) :
    hirotaD2 m n (fun u v ↦ Real.exp (k₁ * u + w₁ * v + δ₁))
        (fun u v ↦ Real.exp (k₂ * u + w₂ * v + δ₂)) s t =
      (k₁ - k₂) ^ m * (w₁ - w₂) ^ n *
        Real.exp ((k₁ + k₂) * s + (w₁ + w₂) * t + (δ₁ + δ₂)) := by
  rw [hirotaD2_apply]
  have hexp : Real.exp (k₁ * s + w₁ * t + δ₁) * Real.exp (k₂ * s + w₂ * t + δ₂) =
      Real.exp ((k₁ + k₂) * s + (w₁ + w₂) * t + (δ₁ + δ₂)) := by
    rw [← Real.exp_add]
    ring_nf
  have hk : (k₁ - k₂) ^ m = ∑ j ∈ Finset.range (m + 1),
      (-k₂) ^ j * k₁ ^ (m - j) * (Nat.choose m j : ℝ) := by
    rw [sub_eq_add_neg, add_comm k₁ (-k₂)]
    exact add_pow (-k₂) k₁ m
  have hw : (w₁ - w₂) ^ n = ∑ k ∈ Finset.range (n + 1),
      (-w₂) ^ k * w₁ ^ (n - k) * (Nat.choose n k : ℝ) := by
    rw [sub_eq_add_neg, add_comm w₁ (-w₂)]
    exact add_pow (-w₂) w₁ n
  rw [hk, hw, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialST_exp_linear, partialST_exp_linear]
  have hterm : (-1 : ℝ) ^ (j + k) * (Nat.choose m j : ℝ) * (Nat.choose n k : ℝ) *
      (k₁ ^ (m - j) * w₁ ^ (n - k) * Real.exp (k₁ * s + w₁ * t + δ₁)) *
      (k₂ ^ j * w₂ ^ k * Real.exp (k₂ * s + w₂ * t + δ₂)) =
      (-k₂) ^ j * k₁ ^ (m - j) * (Nat.choose m j : ℝ) *
        ((-w₂) ^ k * w₁ ^ (n - k) * (Nat.choose n k : ℝ)) *
        (Real.exp (k₁ * s + w₁ * t + δ₁) * Real.exp (k₂ * s + w₂ * t + δ₂)) := by
    rw [pow_add, neg_eq_neg_one_mul k₂, mul_pow, neg_eq_neg_one_mul w₂, mul_pow]
    ring
  rw [hterm, hexp]

end TwoVariable

/-! ### 3. Exponential Phase Gauge Invariance -/

section ExponentialGauge

private lemma hasDerivAt_cexp_linear (p η x : ℂ) :
    HasDerivAt (fun y ↦ Complex.exp (p * y + η)) (p * Complex.exp (p * x + η)) x := by
  have hlin : HasDerivAt (fun y ↦ p * y + η) p x := by
    simpa using ((hasDerivAt_id x).const_mul p).add_const η
  simpa [mul_comm] using hlin.cexp

private lemma deriv_cexp_mul (p η : ℂ) {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x) :
    deriv (fun y ↦ Complex.exp (p * y + η) * f y) x =
      Complex.exp (p * x + η) * (p * f x + deriv f x) := by
  rw [((hasDerivAt_cexp_linear p η x).fun_mul hf.hasDerivAt).deriv]
  ring

private lemma iteratedDeriv_two_cexp_mul (p η : ℂ) {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℂ 2 f x) :
    iteratedDeriv 2 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      Complex.exp (p * x + η) * (p ^ 2 * f x + 2 * p * deriv f x + iteratedDeriv 2 f x) := by
  have hev : deriv (fun y ↦ Complex.exp (p * y + η) * f y) =ᶠ[𝓝 x]
      fun y ↦ Complex.exp (p * y + η) * (p * f y + deriv f y) := by
    filter_upwards [hf.eventually (by decide)] with y hfy
    exact deriv_cexp_mul p η (hfy.differentiableAt (by decide))
  have hstep : iteratedDeriv 2 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      deriv (fun y ↦ Complex.exp (p * y + η) * (p * f y + deriv f y)) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact hev.deriv_eq
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt
  rw [hstep, ((hasDerivAt_cexp_linear p η x).fun_mul ((hf0.const_mul p).fun_add hf1)).deriv]
  ring

private lemma iteratedDeriv_three_cexp_mul (p η : ℂ) {f : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ 3 f x) :
    iteratedDeriv 3 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      Complex.exp (p * x + η) *
        (p ^ 3 * f x + 3 * p ^ 2 * deriv f x + 3 * p * iteratedDeriv 2 f x +
          iteratedDeriv 3 f x) := by
  have hev : iteratedDeriv 2 (fun y ↦ Complex.exp (p * y + η) * f y) =ᶠ[𝓝 x]
      fun y ↦ Complex.exp (p * y + η) *
        (p ^ 2 * f y + 2 * p * deriv f y + iteratedDeriv 2 f y) := by
    filter_upwards [hf.eventually (by decide)] with y hfy
    exact iteratedDeriv_two_cexp_mul p η (hfy.of_le (by decide))
  have hstep : iteratedDeriv 3 (fun y ↦ Complex.exp (p * y + η) * f y) x =
      deriv (fun y ↦ Complex.exp (p * y + η) *
        (p ^ 2 * f y + 2 * p * deriv f y + iteratedDeriv 2 f y)) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact hev.deriv_eq
  have hf0 : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by decide)).hasDerivAt
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (differentiableAt_deriv_of_contDiffAt_two (hf.of_le (by decide))).hasDerivAt
  have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (differentiableAt_iteratedDeriv_two_of_contDiffAt_three hf).hasDerivAt
  have hinner : HasDerivAt (fun y ↦ p ^ 2 * f y + 2 * p * deriv f y + iteratedDeriv 2 f y)
      (p ^ 2 * deriv f x + 2 * p * iteratedDeriv 2 f x + iteratedDeriv 3 f x) x :=
    ((hf0.const_mul (p ^ 2)).fun_add (hf1.const_mul (2 * p))).fun_add hf2
  rw [hstep, ((hasDerivAt_cexp_linear p η x).fun_mul hinner).deriv]
  ring

/-- First-order exponential phase gauge invariance for `Hirota.hirotaD1`: multiplying both
arguments by $y \mapsto \exp(p y + \eta)$ pulls out $\exp(p x + \eta)^2$. -/
theorem hirotaD1_one_exp_mul (p η : ℂ) {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    hirotaD1 1 (fun y ↦ Complex.exp (p * y + η) * f y)
      (fun y ↦ Complex.exp (p * y + η) * g y) x =
      Complex.exp (p * x + η) ^ 2 * hirotaD1 1 f g x := by
  rw [hirotaD1_one, hirotaD1_one, deriv_cexp_mul p η hf, deriv_cexp_mul p η hg]
  ring

/-- Second-order exponential phase gauge invariance for `Hirota.hirotaD1`: multiplying both
arguments by $y \mapsto \exp(p y + \eta)$ pulls out $\exp(p x + \eta)^2$. -/
theorem hirotaD1_two_exp_mul (p η : ℂ) {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ 2 f x) (hg : ContDiffAt ℂ 2 g x) :
    hirotaD1 2 (fun y ↦ Complex.exp (p * y + η) * f y)
      (fun y ↦ Complex.exp (p * y + η) * g y) x =
      Complex.exp (p * x + η) ^ 2 * hirotaD1 2 f g x := by
  rw [hirotaD1_two, hirotaD1_two,
    deriv_cexp_mul p η (hf.differentiableAt (by decide)),
    deriv_cexp_mul p η (hg.differentiableAt (by decide)),
    iteratedDeriv_two_cexp_mul p η hf, iteratedDeriv_two_cexp_mul p η hg]
  ring

/-- Third-order exponential phase gauge invariance for `Hirota.hirotaD1`: multiplying both
arguments by $y \mapsto \exp(p y + \eta)$ pulls out $\exp(p x + \eta)^2$. -/
theorem hirotaD1_three_exp_mul (p η : ℂ) {f g : ℂ → ℂ} {x : ℂ}
    (hf : ContDiffAt ℂ 3 f x) (hg : ContDiffAt ℂ 3 g x) :
    hirotaD1 3 (fun y ↦ Complex.exp (p * y + η) * f y)
      (fun y ↦ Complex.exp (p * y + η) * g y) x =
      Complex.exp (p * x + η) ^ 2 * hirotaD1 3 f g x := by
  rw [hirotaD1_three, hirotaD1_three,
    deriv_cexp_mul p η (hf.differentiableAt (by decide)),
    deriv_cexp_mul p η (hg.differentiableAt (by decide)),
    iteratedDeriv_two_cexp_mul p η (hf.of_le (by decide)),
    iteratedDeriv_two_cexp_mul p η (hg.of_le (by decide)),
    iteratedDeriv_three_cexp_mul p η hf, iteratedDeriv_three_cexp_mul p η hg]
  ring

private lemma contDiffAt_slice_snd {k : WithTop ℕ∞} {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ k (Function.uncurry f) (r, x)) :
    ContDiffAt ℂ k (fun x' ↦ f r x') x :=
  hf.comp x ((contDiff_const.prodMk contDiff_id).contDiffAt)

private lemma contDiffAt_slice_fst {k : WithTop ℕ∞} {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ k (Function.uncurry f) (r, x)) :
    ContDiffAt ℂ k (fun r' ↦ f r' x) r :=
  hf.comp r ((contDiff_id.prodMk contDiff_const).contDiffAt)

private lemma differentiableAt_partialST_fst {f : ℂ → ℂ → ℂ} {n : ℕ} {r x : ℂ}
    (hf : ContDiffAt ℂ (1 + 0 + n : ℕ) (Function.uncurry f) (r, x)) :
    DifferentiableAt ℂ (fun r' ↦ partialST 0 n f r' x) r := by
  have hcd := (contDiffAt_partialST hf).comp r (contDiffAt_id.prodMk contDiffAt_const)
  exact hcd.differentiableAt one_ne_zero

private lemma partialST_one_one_cexp_mul (c p η : ℂ) {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 2 (Function.uncurry f) (r, x)) :
    partialST 1 1 (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') r x =
      Complex.exp (c * r + p * x + η) *
        (c * p * f r x + c * deriv (fun x' ↦ f r x') x +
          p * deriv (fun r' ↦ f r' x) r + partialST 1 1 f r x) := by
  have hev : (fun r' ↦ deriv (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') x) =ᶠ[𝓝 r]
      fun r' ↦ Complex.exp (c * r' + (p * x + η)) *
        (p * f r' x + deriv (fun x' ↦ f r' x') x) := by
    have hcont : ContinuousAt (fun r' : ℂ ↦ (r', x)) r :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hf.eventually (by decide))] with r' hfr'
    have hslice : DifferentiableAt ℂ (fun x' ↦ f r' x') x :=
      (contDiffAt_slice_snd (hfr'.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))).differentiableAt
        (by decide)
    have hrw : (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') =
        fun x' ↦ Complex.exp (p * x' + (c * r' + η)) * f r' x' := by ext x'; ring_nf
    rw [hrw, deriv_cexp_mul p (c * r' + η) hslice]
    ring_nf
  have hd_r : DifferentiableAt ℂ (fun r' ↦ f r' x) r :=
    (contDiffAt_slice_fst hf).differentiableAt (by decide)
  have hd_rx : DifferentiableAt ℂ (fun r' ↦ deriv (fun x' ↦ f r' x') x) r := by
    simpa [partialST_zero_one] using differentiableAt_partialST_fst (n := 1) hf
  have hinner : DifferentiableAt ℂ (fun r' ↦ p * f r' x + deriv (fun x' ↦ f r' x') x) r :=
    (hd_r.const_mul p).fun_add hd_rx
  rw [partialST_one_one, hev.deriv_eq, deriv_cexp_mul c (p * x + η) hinner,
    deriv_fun_add (hd_r.const_mul p) hd_rx, deriv_const_mul p hd_r, ← partialST_one_one]
  have hexp : Complex.exp (c * r + (p * x + η)) = Complex.exp (c * r + p * x + η) := by
    ring_nf
  rw [hexp]
  ring

private lemma partialST_one_two_cexp_mul (c p η : ℂ) {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 3 (Function.uncurry f) (r, x)) :
    partialST 1 2 (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') r x =
      Complex.exp (c * r + p * x + η) *
        (c * p ^ 2 * f r x + 2 * c * p * deriv (fun x' ↦ f r x') x +
          c * iteratedDeriv 2 (fun x' ↦ f r x') x + p ^ 2 * deriv (fun r' ↦ f r' x) r +
          2 * p * partialST 1 1 f r x + partialST 1 2 f r x) := by
  have hev : (fun r' ↦
        iteratedDeriv 2 (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') x) =ᶠ[𝓝 r]
      fun r' ↦ Complex.exp (c * r' + (p * x + η)) *
        (p ^ 2 * f r' x + 2 * p * deriv (fun x' ↦ f r' x') x +
          iteratedDeriv 2 (fun x' ↦ f r' x') x) := by
    have hcont : ContinuousAt (fun r' : ℂ ↦ (r', x)) r :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hf.eventually (by decide))] with r' hfr'
    have hslice : ContDiffAt ℂ 2 (fun x' ↦ f r' x') x :=
      contDiffAt_slice_snd (hfr'.of_le (by decide))
    have hrw : (fun x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x') =
        fun x' ↦ Complex.exp (p * x' + (c * r' + η)) * f r' x' := by ext x'; ring_nf
    rw [hrw, iteratedDeriv_two_cexp_mul p (c * r' + η) hslice]
    ring_nf
  have hd_r : DifferentiableAt ℂ (fun r' ↦ f r' x) r :=
    (contDiffAt_slice_fst hf).differentiableAt (by decide)
  have hd_rx : DifferentiableAt ℂ (fun r' ↦ deriv (fun x' ↦ f r' x') x) r := by
    simpa [partialST_zero_one] using differentiableAt_partialST_fst (n := 1) (hf.of_le (by decide))
  have hd_rxx : DifferentiableAt ℂ (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r := by
    simpa [partialST_zero_left] using differentiableAt_partialST_fst (n := 2) hf
  have hinner : DifferentiableAt ℂ
      (fun r' ↦ p ^ 2 * f r' x + 2 * p * deriv (fun x' ↦ f r' x') x +
        iteratedDeriv 2 (fun x' ↦ f r' x') x) r :=
    ((hd_r.const_mul (p ^ 2)).fun_add (hd_rx.const_mul (2 * p))).fun_add hd_rxx
  have hp12 : partialST 1 2 f r x =
      deriv (fun r' ↦ iteratedDeriv 2 (fun x' ↦ f r' x') x) r := by
    rw [partialST_apply, iteratedDeriv_one]
  rw [partialST_apply, iteratedDeriv_one, hev.deriv_eq, deriv_cexp_mul c (p * x + η) hinner,
    deriv_fun_add ((hd_r.const_mul (p ^ 2)).fun_add (hd_rx.const_mul (2 * p))) hd_rxx,
    deriv_fun_add (hd_r.const_mul (p ^ 2)) (hd_rx.const_mul (2 * p)),
    deriv_const_mul (p ^ 2) hd_r, deriv_const_mul (2 * p) hd_rx, ← partialST_one_one, ← hp12]
  have hexp : Complex.exp (c * r + (p * x + η)) = Complex.exp (c * r + p * x + η) := by
    ring_nf
  rw [hexp]
  ring

private lemma deriv_snd_cexp_mul (c p η : ℂ) {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 1 (Function.uncurry f) (r, x)) :
    deriv (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') x =
      Complex.exp (c * r + p * x + η) * (p * f r x + deriv (fun x' ↦ f r x') x) := by
  have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') =
      fun x' ↦ Complex.exp (p * x' + (c * r + η)) * f r x' := by ext x'; ring_nf
  rw [hrw, deriv_cexp_mul p (c * r + η) ((contDiffAt_slice_snd hf).differentiableAt (by decide))]
  ring_nf

private lemma deriv_fst_cexp_mul (c p η : ℂ) {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 1 (Function.uncurry f) (r, x)) :
    deriv (fun r' ↦ Complex.exp (c * r' + p * x + η) * f r' x) r =
      Complex.exp (c * r + p * x + η) * (c * f r x + deriv (fun r' ↦ f r' x) r) := by
  have hrw : (fun r' ↦ Complex.exp (c * r' + p * x + η) * f r' x) =
      fun r' ↦ Complex.exp (c * r' + (p * x + η)) * f r' x := by ext r'; ring_nf
  rw [hrw, deriv_cexp_mul c (p * x + η) ((contDiffAt_slice_fst hf).differentiableAt (by decide))]
  ring_nf

private lemma iteratedDeriv_two_snd_cexp_mul (c p η : ℂ) {f : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 2 (Function.uncurry f) (r, x)) :
    iteratedDeriv 2 (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') x =
      Complex.exp (c * r + p * x + η) *
        (p ^ 2 * f r x + 2 * p * deriv (fun x' ↦ f r x') x +
          iteratedDeriv 2 (fun x' ↦ f r x') x) := by
  have hrw : (fun x' ↦ Complex.exp (c * r + p * x' + η) * f r x') =
      fun x' ↦ Complex.exp (p * x' + (c * r + η)) * f r x' := by ext x'; ring_nf
  rw [hrw, iteratedDeriv_two_cexp_mul p (c * r + η) (contDiffAt_slice_snd hf)]
  ring_nf

/-- Exponential phase gauge invariance for `Hirota.hirotaD2 1 1`: multiplying both arguments by
$(r', x') \mapsto \exp(c r' + p x' + \eta)$ pulls out $\exp(c r + p x + \eta)^2$. -/
theorem hirotaD2_one_one_exp_mul (c p η : ℂ) {f g : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 2 (Function.uncurry f) (r, x))
    (hg : ContDiffAt ℂ 2 (Function.uncurry g) (r, x)) :
    hirotaD2 1 1 (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x')
      (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * g r' x') r x =
      Complex.exp (c * r + p * x + η) ^ 2 * hirotaD2 1 1 f g r x := by
  simp only [hirotaD2_one_one]
  rw [partialST_one_one_cexp_mul c p η hf, partialST_one_one_cexp_mul c p η hg,
    deriv_snd_cexp_mul c p η (hf.of_le (by decide)),
    deriv_snd_cexp_mul c p η (hg.of_le (by decide)),
    deriv_fst_cexp_mul c p η (hf.of_le (by decide)),
    deriv_fst_cexp_mul c p η (hg.of_le (by decide))]
  ring

/-- Exponential phase gauge invariance for `Hirota.hirotaD2 1 2`: multiplying both arguments by
$(r', x') \mapsto \exp(c r' + p x' + \eta)$ pulls out $\exp(c r + p x + \eta)^2$. -/
theorem hirotaD2_one_two_exp_mul (c p η : ℂ) {f g : ℂ → ℂ → ℂ} {r x : ℂ}
    (hf : ContDiffAt ℂ 3 (Function.uncurry f) (r, x))
    (hg : ContDiffAt ℂ 3 (Function.uncurry g) (r, x)) :
    hirotaD2 1 2 (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * f r' x')
      (fun r' x' ↦ Complex.exp (c * r' + p * x' + η) * g r' x') r x =
      Complex.exp (c * r + p * x + η) ^ 2 * hirotaD2 1 2 f g r x := by
  simp only [hirotaD2_one_two]
  rw [partialST_one_two_cexp_mul c p η hf, partialST_one_two_cexp_mul c p η hg,
    partialST_one_one_cexp_mul c p η (hf.of_le (by decide)),
    partialST_one_one_cexp_mul c p η (hg.of_le (by decide)),
    deriv_snd_cexp_mul c p η (hf.of_le (by decide)),
    deriv_snd_cexp_mul c p η (hg.of_le (by decide)),
    iteratedDeriv_two_snd_cexp_mul c p η (hf.of_le (by decide)),
    iteratedDeriv_two_snd_cexp_mul c p η (hg.of_le (by decide)),
    deriv_fst_cexp_mul c p η (hf.of_le (by decide)),
    deriv_fst_cexp_mul c p η (hg.of_le (by decide))]
  ring

end ExponentialGauge

/-! ### 4. Non-Vanishing Plane-Wave Witness -/

-- Positive and negative plane-wave witness for `Hirota.hirotaD2`.
example :
    hirotaD2 2 1 (fun u v : ℝ ↦ Real.exp (2 * u + 3 * v + 0))
        (fun u v : ℝ ↦ Real.exp (1 * u + 1 * v + 0)) 0 0 = 2 ∧
      hirotaD2 2 1 (fun u v : ℝ ↦ Real.exp (2 * u + 3 * v + 0))
        (fun u v : ℝ ↦ Real.exp (1 * u + 1 * v + 0)) 0 0 ≠ 0 ∧
      hirotaD2 2 1 (fun u v : ℝ ↦ Real.exp (1 * u + 1 * v + 0))
        (fun u v : ℝ ↦ Real.exp (1 * u + 1 * v + 0)) 0 0 = 0 := by
  refine ⟨?_, ?_, hirotaD2_self_odd (m := 2) (n := 1) (by decide) _ 0 0⟩
  · rw [hirotaD2_exp_linear]; norm_num
  · rw [hirotaD2_exp_linear]; norm_num

end Hirota
