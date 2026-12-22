module

public import PaperLib.Analysis.Harmonic.Polyharmonic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Iterated Laplacians of Radial Inverse-Power Profiles

This module computes the exact closed-form $m$-fold iterated negative Laplacian $(-\Delta)^m$ of
the smooth radial inverse-power profile $x \mapsto (1 + \|x\|^2)^{-b}$ ($b \in \mathbb{R}$) on any
finite-dimensional real inner product space $E$ of dimension $N = \mathrm{finrank}_{\mathbb{R}} E$,
establishes strict positivity and pointwise lower bounds in the subcritical regime $b > 0$ and
$2 b + 2 m < N$, and verifies positive and sign-changing sharpness witnesses on $\mathbb{R}^3$.

Specifically, for every $m \in \mathbb{N}$, $b \in \mathbb{R}$, and $x \in E$:
$$
  (-1)^m \Delta^m \bigl(y \mapsto (1 + \|y\|^2)^{-b}\bigr)(x)
  = \sum_{k=0}^{m} c_{N, m, k}(b)\,(1 + \|x\|^2)^{-(b + m + k)},
$$
where the radial coefficient is
$$
  c_{N, m, k}(b)
  = 4^m \binom{m}{k} \left(\prod_{i=0}^{m+k-1} (b + i)\right)
    \left(\prod_{i=k+1}^{m} \left(\frac{N}{2} - b - i\right)\right).
$$
When $b > 0$ and $2 b + 2 m < N$, every coefficient $c_{N, m, k}(b)$ ($0 \le k \le m$) is strictly
positive, giving the lower bound $c_{N, m, 0}(b) (1 + \|x\|^2)^{-(b + m)} \le (-\Delta)^m
(1 + \|x\|^2)^{-b}$ and strict positivity everywhere.

## Main declarations

* `InnerProductSpace.polyharmonicRadialCoeff`: closed-form coefficient $c_{N, m, k}(b)$ in the
  expansion of $(-\Delta)^m (1 + \|x\|^2)^{-b}$.
* `InnerProductSpace.polyharmonicRadialCoeff_def`,
  `InnerProductSpace.polyharmonicRadialCoeff_zero_order`,
  `InnerProductSpace.polyharmonicRadialCoeff_of_lt`,
  `InnerProductSpace.polyharmonicRadialCoeff_nonneg`,
  `InnerProductSpace.polyharmonicRadialCoeff_pos`,
  `InnerProductSpace.polyharmonicRadialCoeff_zero_pos`: definitional, vanishing, nonnegativity, and
  positivity API for `polyharmonicRadialCoeff`.
* `InnerProductSpace.contDiff_one_add_norm_sq_rpow`: global $C^\infty$ smoothness of
  $y \mapsto (1 + \|y\|^2)^b$ on any real inner product space.
* `InnerProductSpace.neg_laplacian_one_add_norm_sq_rpow`: exact negative Laplacian formula for
  $y \mapsto (1 + \|y\|^2)^{-b}$ on a finite-dimensional real inner product space.
* `InnerProductSpace.iteratedNegLaplacian_one_add_norm_sq_rpow`: exact closed-form expansion for
  $(-1)^m \Delta^m (y \mapsto (1 + \|y\|^2)^{-b})$.
* `InnerProductSpace.le_iteratedNegLaplacian_one_add_norm_sq_rpow`,
  `InnerProductSpace.iteratedNegLaplacian_one_add_norm_sq_rpow_pos`: subcritical lower bound and
  strict positivity for $0 < b$ and $2 b + 2 m < \mathrm{finrank}_{\mathbb{R}} E$.
* `InnerProductSpace.iteratedNegLaplacian_one_add_norm_sq_rpow_fin3_zero_eq`,
  `InnerProductSpace.iteratedNegLaplacian_one_add_norm_sq_rpow_fin3_zero_pos`,
  `InnerProductSpace.exists_iteratedNegLaplacian_one_add_norm_sq_rpow_lt_zero_fin3`:
  three-dimensional positive witness ($b = 1 / 4$, $x = 0$) and threshold-sharpness
  sign-changing counterexample ($b = 1$, $m = 1$).

## References

* Roberta Filippucci, Marius Ghergu, *Higher order evolution inequalities with nonlinear
  convolution terms*, arXiv:2203.10911 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Laplacian

open scoped ContDiff Gradient Topology

namespace InnerProductSpace

/-!
## Radial Iterated-Laplacian Coefficients
-/

/-- Closed-form coefficient `c_{N, m, k}(b)` of `(1 + ‖x‖ ^ 2) ^ (-(b + m + k))` in the expansion
of `(-Δ)^m (y ↦ (1 + ‖y‖ ^ 2) ^ (-b))` on an `N`-dimensional real inner product space. -/
@[expose] noncomputable def polyharmonicRadialCoeff (N m k : ℕ) (b : ℝ) : ℝ :=
  4 ^ m * (m.choose k : ℝ) * (∏ i ∈ Finset.range (m + k), (b + (i : ℝ))) *
    (∏ i ∈ Finset.Icc (k + 1) m, ((N : ℝ) / 2 - b - (i : ℝ)))

/-- Definitional unfolding of `polyharmonicRadialCoeff`. -/
theorem polyharmonicRadialCoeff_def (N m k : ℕ) (b : ℝ) :
    polyharmonicRadialCoeff N m k b =
      4 ^ m * (m.choose k : ℝ) * (∏ i ∈ Finset.range (m + k), (b + (i : ℝ))) *
        (∏ i ∈ Finset.Icc (k + 1) m, ((N : ℝ) / 2 - b - (i : ℝ))) :=
  rfl

/-- At order `m = 0` and index `k = 0`, `polyharmonicRadialCoeff N 0 0 b` equals `1`. -/
@[simp]
theorem polyharmonicRadialCoeff_zero_order (N : ℕ) (b : ℝ) :
    polyharmonicRadialCoeff N 0 0 b = 1 := by
  simp [polyharmonicRadialCoeff_def]

/-- Coefficients beyond the expansion order (`m < k`) vanish identically. -/
@[simp]
theorem polyharmonicRadialCoeff_of_lt {N m k : ℕ} (hk : m < k) (b : ℝ) :
    polyharmonicRadialCoeff N m k b = 0 := by
  simp [polyharmonicRadialCoeff_def, Nat.choose_eq_zero_of_lt hk]

/-- Nonnegativity of `polyharmonicRadialCoeff N m k b` in the subcritical closed range `0 ≤ b` and
`2 * b + 2 * m ≤ N`. -/
theorem polyharmonicRadialCoeff_nonneg {N m k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hbm : 2 * b + 2 * (m : ℝ) ≤ (N : ℝ)) :
    0 ≤ polyharmonicRadialCoeff N m k b := by
  rw [polyharmonicRadialCoeff_def]
  have h1 : 0 ≤ (4 : ℝ) ^ m * (m.choose k : ℝ) := by positivity
  have h2 : 0 ≤ ∏ i ∈ Finset.range (m + k), (b + (i : ℝ)) :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  have h3 : 0 ≤ ∏ i ∈ Finset.Icc (k + 1) m, ((N : ℝ) / 2 - b - (i : ℝ)) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    linarith
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Strict positivity of `polyharmonicRadialCoeff N m k b` for `k ≤ m`, `0 < b`, and
`2 * b + 2 * m < N`. -/
theorem polyharmonicRadialCoeff_pos {N m k : ℕ} {b : ℝ} (hk : k ≤ m) (hb : 0 < b)
    (hbm : 2 * b + 2 * (m : ℝ) < (N : ℝ)) :
    0 < polyharmonicRadialCoeff N m k b := by
  rw [polyharmonicRadialCoeff_def]
  have hchoose : 0 < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h1 : 0 < (4 : ℝ) ^ m * (m.choose k : ℝ) := by positivity
  have h2 : 0 < ∏ i ∈ Finset.range (m + k), (b + (i : ℝ)) :=
    Finset.prod_pos fun i _ ↦ by positivity
  have h3 : 0 < ∏ i ∈ Finset.Icc (k + 1) m, ((N : ℝ) / 2 - b - (i : ℝ)) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have him : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    linarith
  exact mul_pos (mul_pos h1 h2) h3

/-- Strict positivity of the leading (`k = 0`) coefficient `polyharmonicRadialCoeff N m 0 b` for
`0 < b` and `2 * b + 2 * m < N`. -/
theorem polyharmonicRadialCoeff_zero_pos {N m : ℕ} {b : ℝ} (hb : 0 < b)
    (hbm : 2 * b + 2 * (m : ℝ) < (N : ℝ)) :
    0 < polyharmonicRadialCoeff N m 0 b :=
  polyharmonicRadialCoeff_pos (Nat.zero_le m) hb hbm

/-- Splitting the bottom factor out of a `Finset.Icc` product over `ℕ`. -/
private lemma prod_Icc_succ_bot {a m : ℕ} (ham : a ≤ m) (f : ℕ → ℝ) :
    ∏ i ∈ Finset.Icc a m, f i = f a * ∏ i ∈ Finset.Icc (a + 1) m, f i := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_eq_prod_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc]

/-- Pascal-type recurrence for `polyharmonicRadialCoeff` corresponding to applying `-Δ` to the
radial expansion at step `m`. -/
private lemma polyharmonicRadialCoeff_succ_eq (N m k : ℕ) (hk : k ≤ m + 1) (b : ℝ) :
    polyharmonicRadialCoeff N (m + 1) k b =
      polyharmonicRadialCoeff N m k b *
          (4 * (b + (m : ℝ) + (k : ℝ)) * ((N : ℝ) / 2 - 1 - (b + (m : ℝ) + (k : ℝ)))) +
        if k = 0 then 0
        else polyharmonicRadialCoeff N m (k - 1) b *
          (4 * (b + (m : ℝ) + ((k - 1 : ℕ) : ℝ)) *
            (b + (m : ℝ) + ((k - 1 : ℕ) : ℝ) + 1)) := by
  rcases k with _ | k'
  · simp only [↓reduceIte, polyharmonicRadialCoeff_def, pow_succ, Nat.choose_zero_right,
      Nat.cast_one, Nat.add_zero, Nat.cast_zero, zero_add]
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    ring
  · have hk' : k' ≤ m := Nat.le_of_lt_succ hk
    rcases hk'.eq_or_lt with hk_eq | hlt
    · rw [hk_eq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one]
      rw [polyharmonicRadialCoeff_of_lt (Nat.lt_succ_self m), zero_mul, zero_add,
        polyharmonicRadialCoeff_def, polyharmonicRadialCoeff_def]
      rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.prod_empty,
        Nat.choose_self, Nat.choose_self]
      have hrange : (m + 1) + (m + 1) = (m + m) + 1 + 1 := by omega
      rw [hrange, Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
      push_cast
      ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one]
      rw [polyharmonicRadialCoeff_def, polyharmonicRadialCoeff_def, polyharmonicRadialCoeff_def]
      have hchoose_add : ((m + 1).choose (k' + 1) : ℝ) =
          (m.choose k' : ℝ) + (m.choose (k' + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ m k'
      have hchoose_mul : (m.choose (k' + 1) : ℝ) * ((k' : ℝ) + 1) =
          (m.choose k' : ℝ) * ((m : ℝ) - (k' : ℝ)) := by
        have hcast : ((m.choose (k' + 1) * (k' + 1) : ℕ) : ℝ) =
            ((m.choose k' * (m - k') : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq m k'
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (le_of_lt hlt)] at hcast
        exact hcast
      have hrange_lhs : (m + 1) + (k' + 1) = (m + k') + 1 + 1 := by omega
      have hrange_mid : m + (k' + 1) = (m + k') + 1 := by omega
      rw [hrange_lhs, Finset.prod_range_succ, Finset.prod_range_succ,
        hrange_mid, Finset.prod_range_succ]
      rw [Finset.prod_Icc_succ_top (by omega : k' + 1 + 1 ≤ m + 1),
        prod_Icc_succ_bot (by omega : k' + 1 ≤ m)]
      rw [hchoose_add, pow_succ]
      set P := ∏ i ∈ Finset.range (m + k'), (b + (i : ℝ))
      set Q := ∏ i ∈ Finset.Icc (k' + 1 + 1) m, ((N : ℝ) / 2 - b - (i : ℝ))
      push_cast
      have hlin : (m.choose k' : ℝ) * ((N : ℝ) / 2 - b - ((m : ℝ) + 1)) +
            (m.choose (k' + 1) : ℝ) * ((N : ℝ) / 2 - b - ((m : ℝ) + 1)) =
          (m.choose (k' + 1) : ℝ) * ((N : ℝ) / 2 - 1 - (b + (m : ℝ) + ((k' : ℝ) + 1))) +
            (m.choose k' : ℝ) * ((N : ℝ) / 2 - b - ((k' : ℝ) + 1)) := by
        calc
          (m.choose k' : ℝ) * ((N : ℝ) / 2 - b - ((m : ℝ) + 1)) +
              (m.choose (k' + 1) : ℝ) * ((N : ℝ) / 2 - b - ((m : ℝ) + 1))
            = (m.choose (k' + 1) : ℝ) * ((N : ℝ) / 2 - 1 - (b + (m : ℝ) + ((k' : ℝ) + 1))) +
                (m.choose k' : ℝ) * ((N : ℝ) / 2 - b - ((k' : ℝ) + 1)) +
                ((m.choose (k' + 1) : ℝ) * ((k' : ℝ) + 1) -
                  (m.choose k' : ℝ) * ((m : ℝ) - (k' : ℝ))) := by ring
          _ = _ := by rw [hchoose_mul, sub_self, add_zero]
      calc
        4 ^ m * 4 * ((m.choose k' : ℝ) + (m.choose (k' + 1) : ℝ)) *
            (P * (b + ((m : ℝ) + (k' : ℝ))) * (b + ((m : ℝ) + (k' : ℝ) + 1))) *
            (Q * ((N : ℝ) / 2 - b - ((m : ℝ) + 1)))
          = 4 ^ m * 4 * (P * (b + ((m : ℝ) + (k' : ℝ))) * (b + ((m : ℝ) + (k' : ℝ) + 1))) * Q *
              ((m.choose k' : ℝ) * ((N : ℝ) / 2 - b - ((m : ℝ) + 1)) +
                (m.choose (k' + 1) : ℝ) * ((N : ℝ) / 2 - b - ((m : ℝ) + 1))) := by ring
        _ = 4 ^ m * 4 * (P * (b + ((m : ℝ) + (k' : ℝ))) * (b + ((m : ℝ) + (k' : ℝ) + 1))) * Q *
              ((m.choose (k' + 1) : ℝ) * ((N : ℝ) / 2 - 1 - (b + (m : ℝ) + ((k' : ℝ) + 1))) +
                (m.choose k' : ℝ) * ((N : ℝ) / 2 - b - ((k' : ℝ) + 1))) := by rw [hlin]
        _ = _ := by ring

/-!
## Smoothness and First-Order Laplacian of `(1 + ‖x‖ ^ 2) ^ (-b)`
-/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every real power `y ↦ (1 + ‖y‖ ^ 2) ^ b` is globally smooth (`C^⊤`) on any real inner product
space. -/
theorem contDiff_one_add_norm_sq_rpow (b : ℝ) :
    ContDiff ℝ ⊤ (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ b) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun y ↦ by positivity

end Smoothness

section IteratedLaplacianFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Squared gradient norm of `y ↦ 1 + ‖y‖ ^ 2` at `x`. -/
private lemma norm_gradient_one_add_norm_sq_sq (x : E) :
    ‖∇ (fun y : E ↦ (1 + ‖y‖ ^ 2 : ℝ)) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  have hg : HasGradientAt (fun y : E ↦ (1 + ‖y‖ ^ 2 : ℝ)) ((2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1).congr_fderiv ?_
    ext v
    simp [toDual_apply_apply]
  rw [hg.gradient, norm_smul, mul_pow, Real.norm_two]
  norm_num

/-- Laplacian of `y ↦ 1 + ‖y‖ ^ 2` at `x`. -/
private lemma laplacian_one_add_norm_sq (x : E) :
    Δ (fun y : E ↦ (1 + ‖y‖ ^ 2 : ℝ)) x = 2 * (Module.finrank ℝ E : ℝ) := by
  have hq_add : (fun y : E ↦ (1 + ‖y‖ ^ 2 : ℝ)) =
      (fun _ : E ↦ (1 : ℝ)) + fun y : E ↦ ‖y‖ ^ 2 := rfl
  rw [hq_add, contDiffAt_const.laplacian_add (contDiff_norm_sq ℝ).contDiffAt, laplacian_const,
    Pi.zero_apply, zero_add, TauCeti.laplacian_norm_sq]

/-- Algebraic rearrangement for the first-order negative Laplacian of `(1 + ‖x‖ ^ 2) ^ (-b)`. -/
private lemma neg_laplacian_one_add_norm_sq_algebra {b N r n2 : ℝ} (hr : 0 < r)
    (hn2 : n2 = r - 1) :
    -((-b) * ((-b - 1) * r ^ (-b - 1 - 1)) * (4 * n2) + (-b) * r ^ (-b - 1) * (2 * N)) =
      4 * b * (N / 2 - 1 - b) * r ^ (-(b + 1)) + 4 * b * (b + 1) * r ^ (-(b + 2)) := by
  have hrpow : r * r ^ (-(b + 2)) = r ^ (-(b + 1)) := by
    calc
      r * r ^ (-(b + 2)) = r ^ (1 : ℝ) * r ^ (-(b + 2)) := by rw [Real.rpow_one]
      _ = r ^ (1 + -(b + 2)) := (Real.rpow_add hr 1 (-(b + 2))).symm
      _ = r ^ (-(b + 1)) := by ring_nf
  rw [hn2, show (-b - 1 - 1 : ℝ) = -(b + 2) by ring, show (-b - 1 : ℝ) = -(b + 1) by ring]
  calc
    -((-b) * (-(b + 1) * r ^ (-(b + 2))) * (4 * (r - 1)) + (-b) * r ^ (-(b + 1)) * (2 * N))
      = -4 * b * (b + 1) * (r * r ^ (-(b + 2))) + 2 * b * N * r ^ (-(b + 1)) +
          4 * b * (b + 1) * r ^ (-(b + 2)) := by ring
    _ = -4 * b * (b + 1) * r ^ (-(b + 1)) + 2 * b * N * r ^ (-(b + 1)) +
          4 * b * (b + 1) * r ^ (-(b + 2)) := by rw [hrpow]
    _ = 4 * b * (N / 2 - 1 - b) * r ^ (-(b + 1)) + 4 * b * (b + 1) * r ^ (-(b + 2)) := by ring

/-- Exact negative Laplacian of the smooth radial inverse-power profile `y ↦ (1 + ‖y‖ ^ 2) ^ (-b)`
on a finite-dimensional real inner product space `E`. -/
theorem neg_laplacian_one_add_norm_sq_rpow (b : ℝ) (x : E) :
    -Δ (fun y : E ↦ ((1 + ‖y‖ ^ 2) ^ (-b) : ℝ)) x =
      4 * b * ((Module.finrank ℝ E : ℝ) / 2 - 1 - b) * (1 + ‖x‖ ^ 2) ^ (-(b + 1)) +
        4 * b * (b + 1) * (1 + ‖x‖ ^ 2) ^ (-(b + 2)) := by
  have hq_pos : 0 < (1 + ‖x‖ ^ 2 : ℝ) := by positivity
  have hF : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (-b)) (1 + ‖x‖ ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne hq_pos.ne'
  have hq : ContDiffAt ℝ 2 (fun y : E ↦ (1 + ‖y‖ ^ 2 : ℝ)) x :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
  have hFd : deriv (fun s : ℝ ↦ s ^ (-b)) = fun s ↦ (-b) * s ^ (-b - 1) :=
    Real.deriv_rpow_const' (-b)
  have hFdd : deriv (deriv (fun s : ℝ ↦ s ^ (-b))) (1 + ‖x‖ ^ 2) =
      (-b) * ((-b - 1) * (1 + ‖x‖ ^ 2) ^ (-b - 1 - 1)) := by
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (-b - 1)) (1 + ‖x‖ ^ 2) :=
      Real.differentiableAt_rpow_const_of_ne _ hq_pos.ne'
    rw [hFd, deriv_const_mul _ hdiff, Real.deriv_rpow_const]
  have hUF : (fun y : E ↦ ((1 + ‖y‖ ^ 2) ^ (-b) : ℝ)) =
      (fun s : ℝ ↦ s ^ (-b)) ∘ fun y : E ↦ (1 + ‖y‖ ^ 2 : ℝ) := rfl
  rw [hUF, ContDiffAt.laplacian_comp (q := fun y : E ↦ (1 + ‖y‖ ^ 2 : ℝ)) hF hq,
    hFdd, hFd, norm_gradient_one_add_norm_sq_sq x, laplacian_one_add_norm_sq x]
  exact neg_laplacian_one_add_norm_sq_algebra hq_pos (by ring)

/-- Linearity of the Laplacian across finite sums of `C^2` scalar functions. -/
private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) (g : ι → E → ℝ)
    (hg : ∀ i ∈ s, ContDiff ℝ 2 (g i)) (x : E) :
    Δ (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, Δ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha2 : ContDiff ℝ 2 (g a) := hg a (Finset.mem_insert_self a s)
    have hs2 : ContDiff ℝ 2 (fun y ↦ ∑ i ∈ s, g i y) :=
      ContDiff.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, ha2.contDiffAt.laplacian_add hs2.contDiffAt, Finset.sum_insert ha,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Closed-form `m`-fold iterated negative Laplacian `(-Δ)^m` of `y ↦ (1 + ‖y‖ ^ 2) ^ (-b)` on
any finite-dimensional real inner product space `E`. -/
theorem iteratedNegLaplacian_one_add_norm_sq_rpow (m : ℕ) (b : ℝ) (x : E) :
    (-1 : ℝ) ^ m * iteratedLaplacian m (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-b)) x =
      ∑ k ∈ Finset.range (m + 1),
        polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
          (1 + ‖x‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ))) := by
  induction m generalizing x with
  | zero => simp [iteratedLaplacian_zero]
  | succ m ih =>
    let f : E → ℝ := fun y ↦ (1 + ‖y‖ ^ 2) ^ (-b)
    have hf_smooth : ContDiff ℝ ⊤ f := contDiff_one_add_norm_sq_rpow (-b)
    have hiter_smooth : ContDiff ℝ 2 (iteratedLaplacian m f) :=
      hf_smooth.iteratedLaplacian le_top
    have hfun : (fun y : E ↦ (-1 : ℝ) ^ m * iteratedLaplacian m f y) =
        fun y ↦ ∑ k ∈ Finset.range (m + 1),
          polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
            (1 + ‖y‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ))) :=
      funext ih
    have hterm_cd : ∀ k ∈ Finset.range (m + 1),
        ContDiff ℝ 2 (fun y : E ↦ polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
          (1 + ‖y‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ)))) := fun k _ ↦
      contDiff_const.mul ((contDiff_one_add_norm_sq_rpow _).of_le le_top)
    have hsmul_lap : (-1 : ℝ) ^ m * Δ (iteratedLaplacian m f) x =
        Δ (fun y : E ↦ (-1 : ℝ) ^ m * iteratedLaplacian m f y) x :=
      (laplacian_smul ((-1 : ℝ) ^ m) hiter_smooth.contDiffAt).symm
    have hstep : (-1 : ℝ) ^ (m + 1) * iteratedLaplacian (m + 1) f x =
        -Δ (fun y : E ↦ (-1 : ℝ) ^ m * iteratedLaplacian m f y) x := by
      rw [iteratedLaplacian_succ, pow_succ, mul_assoc, neg_one_mul, mul_neg, hsmul_lap]
    rw [hstep, hfun, laplacian_finset_sum _ _ hterm_cd, ← Finset.sum_neg_distrib]
    let g : ℕ → ℝ := fun k ↦ (1 + ‖x‖ ^ 2) ^ (-(b + ((m + 1 : ℕ) : ℝ) + (k : ℝ)))
    let A : ℕ → ℝ := fun k ↦ polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
      (4 * (b + (m : ℝ) + (k : ℝ)) *
        ((Module.finrank ℝ E : ℝ) / 2 - 1 - (b + (m : ℝ) + (k : ℝ))))
    let B : ℕ → ℝ := fun k ↦ polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
      (4 * (b + (m : ℝ) + (k : ℝ)) * (b + (m : ℝ) + (k : ℝ) + 1))
    have hterm : ∀ k ∈ Finset.range (m + 1),
        -Δ (fun y : E ↦ ((polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
            (1 + ‖y‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ)))) : ℝ)) x =
          A k * g k + B k * g (k + 1) := by
      intro k _
      have hcd_k : ContDiffAt ℝ 2 (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ)))) x :=
        ((contDiff_one_add_norm_sq_rpow _).of_le le_top).contDiffAt
      have hmul_eq : (fun y : E ↦ polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
            (1 + ‖y‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ)))) =
          polyharmonicRadialCoeff (Module.finrank ℝ E) m k b •
            (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ)))) := rfl
      rw [hmul_eq, laplacian_smul _ hcd_k, smul_eq_mul, ← mul_neg,
        neg_laplacian_one_add_norm_sq_rpow (b + (m : ℝ) + (k : ℝ)) x]
      have he1 : -(b + (m : ℝ) + (k : ℝ) + 1) = -(b + ((m + 1 : ℕ) : ℝ) + (k : ℝ)) := by
        push_cast; ring
      have he2 : -(b + (m : ℝ) + (k : ℝ) + 2) =
          -(b + ((m + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
        push_cast; ring
      dsimp only [A, B, g]
      rw [he1, he2]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ k ∈ Finset.range (m + 1), A k * g k =
        ∑ k ∈ Finset.range (m + 2), A k * g k := by
      rw [Finset.sum_range_succ (fun k ↦ A k * g k) (m + 1)]
      have hAm : A (m + 1) = 0 := by
        simp [A]
      rw [hAm, zero_mul, add_zero]
    have hB : ∑ k ∈ Finset.range (m + 1), B k * g (k + 1) =
        ∑ k ∈ Finset.range (m + 2), (if k = 0 then 0 else B (k - 1)) * g k := by
      rw [Finset.sum_range_succ' (fun k ↦ (if k = 0 then 0 else B (k - 1)) * g k) (m + 1)]
      simp
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← add_mul]
    congr 1
    exact (polyharmonicRadialCoeff_succ_eq (Module.finrank ℝ E) m k hk_le b).symm

/-!
## Subcritical Positivity and Lower Bound
-/

/-- Pointwise lower bound for `(-Δ)^m (y ↦ (1 + ‖y‖ ^ 2) ^ (-b))` by its leading (`k = 0`) term
in the subcritical regime `0 < b` and `2 * b + 2 * m < finrank ℝ E`. -/
theorem le_iteratedNegLaplacian_one_add_norm_sq_rpow {m : ℕ} {b : ℝ} (hb : 0 < b)
    (hbm : 2 * b + 2 * (m : ℝ) < (Module.finrank ℝ E : ℝ)) (x : E) :
    polyharmonicRadialCoeff (Module.finrank ℝ E) m 0 b * (1 + ‖x‖ ^ 2) ^ (-(b + (m : ℝ))) ≤
      (-1 : ℝ) ^ m * iteratedLaplacian m (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-b)) x := by
  rw [iteratedNegLaplacian_one_add_norm_sq_rpow]
  have hnonneg : ∀ k ∈ Finset.range (m + 1),
      0 ≤ polyharmonicRadialCoeff (Module.finrank ℝ E) m k b *
        (1 + ‖x‖ ^ 2) ^ (-(b + (m : ℝ) + (k : ℝ))) := fun k _ ↦
    mul_nonneg (polyharmonicRadialCoeff_nonneg hb.le hbm.le)
      (Real.rpow_pos_of_pos (by positivity) _).le
  have hle := Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  simpa using hle

/-- Strict positivity of `(-Δ)^m (y ↦ (1 + ‖y‖ ^ 2) ^ (-b))` everywhere on `E` in the subcritical
regime `0 < b` and `2 * b + 2 * m < finrank ℝ E`. -/
theorem iteratedNegLaplacian_one_add_norm_sq_rpow_pos {m : ℕ} {b : ℝ} (hb : 0 < b)
    (hbm : 2 * b + 2 * (m : ℝ) < (Module.finrank ℝ E : ℝ)) (x : E) :
    0 < (-1 : ℝ) ^ m * iteratedLaplacian m (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-b)) x :=
  lt_of_lt_of_le
    (mul_pos (polyharmonicRadialCoeff_zero_pos hb hbm) (Real.rpow_pos_of_pos (by positivity) _))
    (le_iteratedNegLaplacian_one_add_norm_sq_rpow hb hbm x)

/-!
## Three-Dimensional Positive and Sharpness Witnesses
-/

/-- Exact value `3 / 2` of `-Δ (y ↦ (1 + ‖y‖ ^ 2) ^ (-(1 / 4)))` at the origin on `ℝ³`
(`m = 1`, `b = 1 / 4`, satisfying `2 * b + 2 * m = 5 / 2 < 3`). -/
theorem iteratedNegLaplacian_one_add_norm_sq_rpow_fin3_zero_eq :
    (-1 : ℝ) ^ 1 *
        iteratedLaplacian 1
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-(1 / 4 : ℝ))) 0 =
      3 / 2 := by
  rw [iteratedNegLaplacian_one_add_norm_sq_rpow, Finset.sum_range_succ, Finset.sum_range_one,
    polyharmonicRadialCoeff_def, polyharmonicRadialCoeff_def, finrank_euclideanSpace_fin,
    norm_zero]
  norm_num [Finset.prod_range_succ, Finset.Icc_self]

/-- Positive non-vacuity witness on `ℝ³` at `m = 1`, `b = 1 / 4`, and `x = 0`. -/
theorem iteratedNegLaplacian_one_add_norm_sq_rpow_fin3_zero_pos :
    0 < (-1 : ℝ) ^ 1 *
      iteratedLaplacian 1
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-(1 / 4 : ℝ))) 0 := by
  rw [iteratedNegLaplacian_one_add_norm_sq_rpow_fin3_zero_eq]
  norm_num

/-- Threshold-sharpness counterexample on `ℝ³` at `m = 1`, `b = 1` (where `2 * b = 2 ≥ 3 - 2`):
the negative Laplacian of `(1 + ‖y‖ ^ 2) ^ (-1)` becomes strictly negative at `‖x‖ = 2`. -/
theorem exists_iteratedNegLaplacian_one_add_norm_sq_rpow_lt_zero_fin3 :
    ∃ x : EuclideanSpace ℝ (Fin 3),
      (-1 : ℝ) ^ 1 *
        iteratedLaplacian 1
          (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-1 : ℝ)) x < 0 := by
  refine ⟨(2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0, ?_⟩
  have hnorm : ‖(2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0, mul_one]
  have hf : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖y‖ ^ 2) ^ (-1 : ℝ)) =
      fun y ↦ (1 + ‖y‖ ^ 2) ^ (-(1 : ℝ)) := rfl
  rw [hf, iteratedLaplacian_one, pow_one, neg_one_mul, neg_laplacian_one_add_norm_sq_rpow,
    finrank_euclideanSpace_fin, hnorm]
  norm_num

end IteratedLaplacianFormula

end InnerProductSpace
