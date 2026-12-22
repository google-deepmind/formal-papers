module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.NumericalAnalysis.ScatteredData.RadialPolynomialWindow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Stability and Minimum-Eigenvalue Bounds for Gaussian Kernel Matrices

This module proves Wendland's separation-distance minimum-eigenvalue lower bound for Gaussian
radial-basis-function Gram matrices $G_\beta(X) = [\exp(-\beta \|x_i - x_j\|^2)]_{i,j \in \iota}$
on $\mathbb{R}^D$ under standard Lean axioms, together with single-node specialization and
sharpness witnesses for node separation and shape-parameter positivity:

1. **Gaussian Gram matrices (`RadialBasis`)**: `RadialBasis.gaussianGramMatrix` with `_def` and
   `@[simp, grind =]` `_apply` lemmas, symmetry (`RadialBasis.isHermitian_gaussianGramMatrix`),
   positive semidefiniteness for $\beta \ge 0$ (`RadialBasis.posSemidef_gaussianGramMatrix`),
   strict positive definiteness (`RadialBasis.posDef_gaussianGramMatrix`), and strict positivity
   of the minimum eigenvalue (`RadialBasis.minEigenvalue_gaussianGramMatrix_pos`) for $\beta > 0$
   and injective nodes.
2. **Wendland stability constants (`RadialBasis`)**: dimensional constants
   `RadialBasis.wendlandGaussianM` and `RadialBasis.wendlandGaussianC` together with `_def`
   unfolding formulas and strict positivity lemmas.
3. **Wendland minimum-eigenvalue theorem (`RadialBasis`)**: complete proof under standard Lean
   axioms of `RadialBasis.wendland_gaussian_quadratic_lower_bound` and
   `RadialBasis.wendland_gaussian_minEigenvalue_bound` (Wendland 2004, Theorem 12.3 &
   Corollary 12.4), combining the Gaussian Fourier representation with the compactly supported
   radial polynomial frequency window from
   `PaperLib.NumericalAnalysis.ScatteredData.RadialPolynomialWindow`.
4. **Single-node specialization and sharpness witnesses (`RadialBasis`)**: single-node
   specialization `RadialBasis.wendland_gaussian_minEigenvalue_bound_of_unique` for all $D \ge 1$
   and $\delta, \beta > 0$, together with counterexamples for colliding nodes
   (`RadialBasis.exists_not_wendland_bound_of_not_separated`) and nonpositive shape parameters
   (`RadialBasis.exists_not_posDef_gaussianGramMatrix_of_nonpos`).

## Main declarations

* `RadialBasis.gaussianGramMatrix`, `RadialBasis.gaussianGramMatrix_def`,
  `RadialBasis.gaussianGramMatrix_apply`, `RadialBasis.isHermitian_gaussianGramMatrix`,
  `RadialBasis.posSemidef_gaussianGramMatrix`, `RadialBasis.posDef_gaussianGramMatrix`,
  `RadialBasis.minEigenvalue_gaussianGramMatrix_pos`.
* `RadialBasis.wendlandGaussianM`, `RadialBasis.wendlandGaussianM_def`,
  `RadialBasis.wendlandGaussianM_pos`, `RadialBasis.wendlandGaussianC`,
  `RadialBasis.wendlandGaussianC_def`, `RadialBasis.wendlandGaussianC_pos`.
* `RadialBasis.wendland_gaussian_quadratic_lower_bound`,
  `RadialBasis.wendland_gaussian_minEigenvalue_bound`.
* `RadialBasis.wendland_gaussian_minEigenvalue_bound_of_unique`,
  `RadialBasis.exists_not_wendland_bound_of_not_separated`,
  `RadialBasis.exists_not_posDef_gaussianGramMatrix_of_nonpos`.

## References

* Andreas Oslandsbotn, Zeljko Kereta, Valeriya Naumova, Yoav Freund, Alexander Cloninger,
  *StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm*, arXiv:2108.10411 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace RadialBasis

/-! ### 1. Gaussian Kernel Gram Matrices -/

section GaussianGram

/-- The Gaussian kernel Gram matrix $G_\beta(X)_{i,j} = \exp(-\beta \|x_i - x_j\|^2)$ associated
with shape parameter $\beta \in \mathbb{R}$ and node family $x : \iota \to V$. -/
noncomputable def gaussianGramMatrix {V ι : Type*} [SeminormedAddCommGroup V]
    (β : ℝ) (x : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ gaussianKernel β (x i) (x j)

/-- Definitional formula for `RadialBasis.gaussianGramMatrix`. -/
theorem gaussianGramMatrix_def {V ι : Type*} [SeminormedAddCommGroup V]
    (β : ℝ) (x : ι → V) :
    gaussianGramMatrix β x = Matrix.of fun i j ↦ gaussianKernel β (x i) (x j) := rfl

/-- Entrywise evaluation of `RadialBasis.gaussianGramMatrix`. -/
@[simp, grind =]
theorem gaussianGramMatrix_apply {V ι : Type*} [SeminormedAddCommGroup V]
    (β : ℝ) (x : ι → V) (i j : ι) :
    gaussianGramMatrix β x i j = gaussianKernel β (x i) (x j) := rfl

/-- Symmetry (Hermitian property) of `RadialBasis.gaussianGramMatrix` for any $\beta \in \mathbb{R}$
and any seminormed additive commutative group $V$. -/
theorem isHermitian_gaussianGramMatrix {V ι : Type*} [SeminormedAddCommGroup V]
    (β : ℝ) (x : ι → V) : (gaussianGramMatrix β x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simp [gaussianGramMatrix_apply, gaussianKernel_symm]

/-- Positive semidefiniteness of `RadialBasis.gaussianGramMatrix` for $\beta \ge 0$ on any real
inner-product space $V$. -/
theorem posSemidef_gaussianGramMatrix {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {β : ℝ} (hβ : 0 ≤ β) (x : ι → V) :
    (gaussianGramMatrix β x).PosSemidef := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · refine ⟨isHermitian_gaussianGramMatrix 0 x, fun v ↦ ?_⟩
    have hsum : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * gaussianGramMatrix 0 x i j * vj) =
        (v.sum fun _ vi ↦ vi) ^ 2 := by
      simp only [Finsupp.sum, gaussianGramMatrix_apply, gaussianKernel_def, neg_zero, zero_mul,
        Real.exp_zero, star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact sq_nonneg _
  · exact (isStrictlyPosDefKernel_gaussianKernel hβ_pos).posSemidef.submatrix x

/-- Strict positive definiteness of `RadialBasis.gaussianGramMatrix` for $\beta > 0$ and injective
nodes $x : \iota \to V$ on any real inner-product space $V$. -/
theorem posDef_gaussianGramMatrix {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {β : ℝ} (hβ : 0 < β) {x : ι → V} (hx : Function.Injective x) :
    (gaussianGramMatrix β x).PosDef :=
  (isStrictlyPosDefKernel_gaussianKernel hβ).posDef_of_injective hx

/-- Strict positivity of the minimum eigenvalue of `RadialBasis.gaussianGramMatrix` for $\beta > 0$
and injective finite nonempty nodes $x : \iota \to V$. -/
theorem minEigenvalue_gaussianGramMatrix_pos {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 < β) {x : ι → V} (hx : Function.Injective x) :
    0 < (isHermitian_gaussianGramMatrix β x).minEigenvalue :=
  (posDef_gaussianGramMatrix hβ hx).minEigenvalue_pos

end GaussianGram

/-! ### 2. Wendland Stability Constants -/

section WendlandConstants

/-- Wendland's dimensional Gaussian stability constant
$M_D = 12 \bigl(\pi \, \Gamma(D / 2 + 1)^2 / 9\bigr)^{1 / (D + 1)}$. -/
noncomputable def wendlandGaussianM (D : ℕ) : ℝ :=
  12 * ((Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9) ^ ((1 : ℝ) / ((D : ℝ) + 1)))

/-- Definitional formula for `RadialBasis.wendlandGaussianM`. -/
theorem wendlandGaussianM_def (D : ℕ) :
    wendlandGaussianM D =
      12 * ((Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9) ^ ((1 : ℝ) / ((D : ℝ) + 1))) :=
  rfl

/-- Strict positivity of `RadialBasis.wendlandGaussianM D` for every $D \in \mathbb{N}$. -/
theorem wendlandGaussianM_pos (D : ℕ) : 0 < wendlandGaussianM D := by
  rw [wendlandGaussianM_def]
  have hgam : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hbase : 0 < Real.pi * (Real.Gamma ((D : ℝ) / 2 + 1)) ^ 2 / 9 := by positivity
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hbase _)

/-- Wendland's dimensional Gaussian prefactor
$C_D = \frac{1}{2 \Gamma(D / 2 + 1)} \bigl(M_D / 2^{3 / 2}\bigr)^D$. -/
noncomputable def wendlandGaussianC (D : ℕ) : ℝ :=
  (1 / (2 * Real.Gamma ((D : ℝ) / 2 + 1))) * (wendlandGaussianM D / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ D

/-- Definitional formula for `RadialBasis.wendlandGaussianC`. -/
theorem wendlandGaussianC_def (D : ℕ) :
    wendlandGaussianC D =
      (1 / (2 * Real.Gamma ((D : ℝ) / 2 + 1))) *
        (wendlandGaussianM D / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ D := rfl

/-- Strict positivity of `RadialBasis.wendlandGaussianC D` for every $D \in \mathbb{N}$. -/
theorem wendlandGaussianC_pos (D : ℕ) : 0 < wendlandGaussianC D := by
  rw [wendlandGaussianC_def]
  have hgam : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hM : 0 < wendlandGaussianM D := wendlandGaussianM_pos D
  have hpow : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  positivity

end WendlandConstants

/-! ### 3. Wendland Minimum-Eigenvalue Theorem -/

section WendlandTheorem

open MeasureTheory
open scoped InnerProductSpace Pointwise

private lemma prod_range_shift_three (a : ℝ) (n : ℕ) :
    a * ∏ j ∈ Finset.range (n + 4), (a + 1 + (j : ℝ)) =
      (∏ j ∈ Finset.range (n + 2), (a + (j : ℝ))) *
        (a + (n : ℝ) + 2) * (a + (n : ℝ) + 3) * (a + (n : ℝ) + 4) := by
  have hL : ∏ j ∈ Finset.range (n + 4), (a + 1 + (j : ℝ)) =
      (∏ j ∈ Finset.range (n + 1), (a + 1 + (j : ℝ))) *
        (a + (n : ℝ) + 2) * (a + (n : ℝ) + 3) * (a + (n : ℝ) + 4) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    ring
  have hR : ∏ j ∈ Finset.range (n + 2), (a + (j : ℝ)) =
      a * ∏ j ∈ Finset.range (n + 1), (a + 1 + (j : ℝ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hL, hR]
  ring

private lemma nat_factorial_mul_prod_range (s n : ℕ) :
    s.factorial * ∏ j ∈ Finset.range n, (s + 1 + j) = (s + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show s + (n + 1) = (s + n) + 1 by omega,
      Nat.factorial_succ]
    ring

private lemma nat_prod_range_eq_factorial_mul_choose (s n : ℕ) :
    ∏ j ∈ Finset.range n, (s + 1 + j) = n.factorial * (n + s).choose s := by
  have h1 : s.factorial * ∏ j ∈ Finset.range n, (s + 1 + j) =
      s.factorial * (n.factorial * (n + s).choose s) := by
    rw [nat_factorial_mul_prod_range]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left s n)
    rw [Nat.add_sub_cancel] at hch
    calc (s + n).factorial = (n + s).factorial := by rw [add_comm]
      _ = (n + s).choose s * s.factorial * n.factorial := hch.symm
      _ = s.factorial * (n.factorial * (n + s).choose s) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos s) h1

private lemma nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma prod_half_dim_add_one_le_four_pow_mul_factorial {D : ℕ} (hD : 1 ≤ D) :
    let m : ℕ := D / 2 + 1
    ∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ)) ≤
      (4 : ℝ) ^ D * ((2 * m).factorial : ℝ) := by
  intro m
  let s : ℕ := (D + 1) / 2
  have hDs : (D : ℝ) / 2 ≤ (s : ℝ) := by
    have hnat : D ≤ 2 * s := by omega
    have hr : (D : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hnat
    linarith
  have hstep1 : ∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ)) ≤
      ∏ j ∈ Finset.range (2 * m), (((s + 1 + j : ℕ) : ℝ)) := by
    gcongr with j _
    push_cast
    linarith
  have hchoose_nat : (2 * m + s).choose s ≤ 4 ^ D := by
    by_cases hD1 : D = 1
    · subst hD1; norm_num [m, s]
    · by_cases hD2 : D = 2
      · subst hD2; norm_num [m, s]
      · have hle : 2 * m + s ≤ 2 * D := by omega
        calc (2 * m + s).choose s ≤ 2 ^ (2 * m + s) := nat_choose_le_two_pow _ _
          _ ≤ 2 ^ (2 * D) := Nat.pow_le_pow_right (by norm_num) hle
          _ = 4 ^ D := by rw [pow_mul]; norm_num
  have hnat_prod : ((∏ j ∈ Finset.range (2 * m), (s + 1 + j) : ℕ) : ℝ) ≤
      (4 : ℝ) ^ D * ((2 * m).factorial : ℝ) := by
    rw [nat_prod_range_eq_factorial_mul_choose]
    have hch : (((2 * m + s).choose s : ℕ) : ℝ) ≤ (4 : ℝ) ^ D := by exact_mod_cast hchoose_nat
    push_cast
    calc ((2 * m).factorial : ℝ) * (((2 * m + s).choose s : ℕ) : ℝ)
        ≤ ((2 * m).factorial : ℝ) * (4 : ℝ) ^ D := by gcongr
      _ = (4 : ℝ) ^ D * ((2 * m).factorial : ℝ) := mul_comm _ _
  calc ∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ))
      ≤ ∏ j ∈ Finset.range (2 * m), (((s + 1 + j : ℕ) : ℝ)) := hstep1
    _ = ((∏ j ∈ Finset.range (2 * m), (s + 1 + j) : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ (4 : ℝ) ^ D * ((2 * m).factorial : ℝ) := hnat_prod

private lemma wendland_odd_prod_le (k : ℕ) :
    2 * ((2 * k + 2 : ℕ) : ℝ) * ∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ)) ≤
      (64 : ℝ) ^ (k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2 := by
  induction k with
  | zero =>
    have hprod : ∏ j ∈ Finset.range 2, ((0 : ℝ) + 3 / 2 + (j : ℝ)) = 15 / 4 := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      norm_num
    have hgam : Real.Gamma ((0 : ℝ) + 3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
      rw [show (0 : ℝ) + 3 / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    simp only [Nat.cast_zero]
    rw [show 2 * 0 + 2 = 2 by norm_num, hprod, hgam]
    have hsq : ((1 / 2 : ℝ) * Real.sqrt Real.pi) ^ 2 = Real.pi / 4 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [hsq]
    linarith [Real.pi_gt_three]
  | succ k ih =>
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ha_pos : (0 : ℝ) < (k : ℝ) + 3 / 2 := by positivity
    have hgam_pos : 0 < Real.Gamma ((k : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos ha_pos
    have hP_nn : 0 ≤ ∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by positivity
    have hshift : ((k : ℝ) + 3 / 2) *
        ∏ j ∈ Finset.range (2 * (k + 1) + 2), (((k + 1 : ℕ) : ℝ) + 3 / 2 + (j : ℝ)) =
        (∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ))) *
          (3 * (k : ℝ) + 7 / 2) * (3 * (k : ℝ) + 9 / 2) * (3 * (k : ℝ) + 11 / 2) := by
      have h := prod_range_shift_three ((k : ℝ) + 3 / 2) (2 * k)
      have heq_prod :
          ∏ j ∈ Finset.range (2 * (k + 1) + 2), (((k + 1 : ℕ) : ℝ) + 3 / 2 + (j : ℝ)) =
            ∏ j ∈ Finset.range (2 * k + 4), ((k : ℝ) + 3 / 2 + 1 + (j : ℝ)) := by
        rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast; ring
      rw [heq_prod, h]
      push_cast; ring
    have hpoly : ((k : ℝ) + 2) * (3 * (k : ℝ) + 7 / 2) * (3 * (k : ℝ) + 9 / 2) *
        (3 * (k : ℝ) + 11 / 2) ≤ 64 * ((k : ℝ) + 1) * ((k : ℝ) + 3 / 2) ^ 3 := by
      have hdiff : 64 * ((k : ℝ) + 1) * ((k : ℝ) + 3 / 2) ^ 3 -
          ((k : ℝ) + 2) * (3 * (k : ℝ) + 7 / 2) * (3 * (k : ℝ) + 9 / 2) *
            (3 * (k : ℝ) + 11 / 2) =
          171 / 4 + 1623 / 8 * (k : ℝ) + 1191 / 4 * (k : ℝ) ^ 2 +
            353 / 2 * (k : ℝ) ^ 3 + 37 * (k : ℝ) ^ 4 := by ring
      have hpos : 0 ≤ 171 / 4 + 1623 / 8 * (k : ℝ) + 1191 / 4 * (k : ℝ) ^ 2 +
          353 / 2 * (k : ℝ) ^ 3 + 37 * (k : ℝ) ^ 4 := by positivity
      linarith
    have hgam_succ : Real.Gamma (((k + 1 : ℕ) : ℝ) + 3 / 2) =
        ((k : ℝ) + 3 / 2) * Real.Gamma ((k : ℝ) + 3 / 2) := by
      rw [show (((k + 1 : ℕ) : ℝ) + 3 / 2) = ((k : ℝ) + 3 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one ha_pos.ne']
    have hmul : ((k : ℝ) + 3 / 2) *
        (2 * ((2 * (k + 1) + 2 : ℕ) : ℝ) *
          ∏ j ∈ Finset.range (2 * (k + 1) + 2), (((k + 1 : ℕ) : ℝ) + 3 / 2 + (j : ℝ))) ≤
        ((k : ℝ) + 3 / 2) *
          ((64 : ℝ) ^ (k + 1 + 1) * (Real.Gamma (((k + 1 : ℕ) : ℝ) + 3 / 2)) ^ 2) := by
      calc ((k : ℝ) + 3 / 2) *
              (2 * ((2 * (k + 1) + 2 : ℕ) : ℝ) *
                ∏ j ∈ Finset.range (2 * (k + 1) + 2), (((k + 1 : ℕ) : ℝ) + 3 / 2 + (j : ℝ)))
          = 4 * ((k : ℝ) + 2) * (((k : ℝ) + 3 / 2) *
              ∏ j ∈ Finset.range (2 * (k + 1) + 2), (((k + 1 : ℕ) : ℝ) + 3 / 2 + (j : ℝ))) := by
            push_cast; ring
        _ = 4 * ((k : ℝ) + 2) *
              ((∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ))) *
                (3 * (k : ℝ) + 7 / 2) * (3 * (k : ℝ) + 9 / 2) * (3 * (k : ℝ) + 11 / 2)) := by
            rw [hshift]
        _ = 4 * (∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ))) *
              (((k : ℝ) + 2) * (3 * (k : ℝ) + 7 / 2) *
                (3 * (k : ℝ) + 9 / 2) * (3 * (k : ℝ) + 11 / 2)) := by ring
        _ ≤ 4 * (∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ))) *
              (64 * ((k : ℝ) + 1) * ((k : ℝ) + 3 / 2) ^ 3) := by gcongr
        _ = 64 * ((k : ℝ) + 3 / 2) ^ 3 *
              (2 * ((2 * k + 2 : ℕ) : ℝ) *
                ∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ))) := by
            push_cast; ring
        _ ≤ 64 * ((k : ℝ) + 3 / 2) ^ 3 *
              ((64 : ℝ) ^ (k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2) := by gcongr
        _ = ((k : ℝ) + 3 / 2) *
              ((64 : ℝ) ^ (k + 1 + 1) * (Real.Gamma (((k + 1 : ℕ) : ℝ) + 3 / 2)) ^ 2) := by
            rw [hgam_succ, pow_succ]; ring
    exact le_of_mul_le_mul_left hmul ha_pos

private lemma wendland_even_prod_le (t : ℕ) :
    2 * ((t + 2 : ℕ) : ℝ) * ∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ)) ≤
      (64 : ℝ) ^ (t + 2) * ((t + 1).factorial : ℝ) ^ 2 := by
  induction t with
  | zero =>
    have hprod : ∏ j ∈ Finset.range 4, (((2 : ℕ) : ℝ) + (j : ℝ)) = 120 := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one]
      norm_num
    rw [show 2 * 0 + 4 = 4 by norm_num, show 0 + 2 = 2 by norm_num, hprod]
    norm_num
  | succ t ih =>
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ha_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have hP_nn : 0 ≤ ∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by positivity
    have hshift : ((t : ℝ) + 2) *
        ∏ j ∈ Finset.range (2 * (t + 1) + 4), (((t + 1 + 2 : ℕ) : ℝ) + (j : ℝ)) =
        (∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ))) *
          (3 * (t : ℝ) + 6) * (3 * (t : ℝ) + 7) * (3 * (t : ℝ) + 8) := by
      have h := prod_range_shift_three ((t : ℝ) + 2) (2 * t + 2)
      have heq1 :
          ∏ j ∈ Finset.range (2 * (t + 1) + 4), (((t + 1 + 2 : ℕ) : ℝ) + (j : ℝ)) =
            ∏ j ∈ Finset.range (2 * t + 2 + 4), ((t : ℝ) + 2 + 1 + (j : ℝ)) := by
        rw [show 2 * (t + 1) + 4 = 2 * t + 2 + 4 by omega]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast; ring
      have heq2 :
          ∏ j ∈ Finset.range (2 * t + 2 + 2), ((t : ℝ) + 2 + (j : ℝ)) =
            ∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ)) := by
        rw [show 2 * t + 2 + 2 = 2 * t + 4 by omega]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast; ring
      rw [heq1, h, heq2]
      push_cast; ring
    have hpoly : ((t : ℝ) + 3) * (3 * (t : ℝ) + 6) * (3 * (t : ℝ) + 7) * (3 * (t : ℝ) + 8) ≤
        64 * ((t : ℝ) + 2) ^ 4 := by
      have hdiff : 64 * ((t : ℝ) + 2) ^ 4 -
          ((t : ℝ) + 3) * (3 * (t : ℝ) + 6) * (3 * (t : ℝ) + 7) * (3 * (t : ℝ) + 8) =
          16 + 398 * (t : ℝ) + 531 * (t : ℝ) ^ 2 + 242 * (t : ℝ) ^ 3 + 37 * (t : ℝ) ^ 4 := by
        ring
      have hpos : 0 ≤ 16 + 398 * (t : ℝ) + 531 * (t : ℝ) ^ 2 +
          242 * (t : ℝ) ^ 3 + 37 * (t : ℝ) ^ 4 := by positivity
      linarith
    have hfac : ((t + 1 + 1).factorial : ℝ) = ((t : ℝ) + 2) * ((t + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hmul : ((t : ℝ) + 2) *
        (2 * ((t + 1 + 2 : ℕ) : ℝ) *
          ∏ j ∈ Finset.range (2 * (t + 1) + 4), (((t + 1 + 2 : ℕ) : ℝ) + (j : ℝ))) ≤
        ((t : ℝ) + 2) * ((64 : ℝ) ^ (t + 1 + 2) * ((t + 1 + 1).factorial : ℝ) ^ 2) := by
      calc ((t : ℝ) + 2) *
              (2 * ((t + 1 + 2 : ℕ) : ℝ) *
                ∏ j ∈ Finset.range (2 * (t + 1) + 4), (((t + 1 + 2 : ℕ) : ℝ) + (j : ℝ)))
          = 2 * ((t : ℝ) + 3) * (((t : ℝ) + 2) *
              ∏ j ∈ Finset.range (2 * (t + 1) + 4), (((t + 1 + 2 : ℕ) : ℝ) + (j : ℝ))) := by
            push_cast; ring
        _ = 2 * ((t : ℝ) + 3) *
              ((∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ))) *
                (3 * (t : ℝ) + 6) * (3 * (t : ℝ) + 7) * (3 * (t : ℝ) + 8)) := by
            rw [hshift]
        _ = 2 * (∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ))) *
              (((t : ℝ) + 3) * (3 * (t : ℝ) + 6) * (3 * (t : ℝ) + 7) * (3 * (t : ℝ) + 8)) := by
            ring
        _ ≤ 2 * (∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ))) *
              (64 * ((t : ℝ) + 2) ^ 4) := by gcongr
        _ = 64 * ((t : ℝ) + 2) ^ 3 *
              (2 * ((t + 2 : ℕ) : ℝ) *
                ∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ))) := by
            push_cast; ring
        _ ≤ 64 * ((t : ℝ) + 2) ^ 3 * ((64 : ℝ) ^ (t + 2) * ((t + 1).factorial : ℝ) ^ 2) := by
            gcongr
        _ = ((t : ℝ) + 2) * ((64 : ℝ) ^ (t + 1 + 2) * ((t + 1 + 1).factorial : ℝ) ^ 2) := by
            rw [hfac, show t + 1 + 2 = (t + 2) + 1 by omega, pow_succ]; ring
    exact le_of_mul_le_mul_left hmul ha_pos

private lemma wendland_offDiag_ratio_le_half {D : ℕ} (hD : 1 ≤ D) :
    let m : ℕ := D / 2 + 1
    ((4 : ℝ) ^ m)⁻¹ * (∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ))) *
        ((wendlandGaussianM D) ^ (2 * m))⁻¹ *
        (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D ≤ 1 / 2 := by
  intro m
  have hM_pos : 0 < wendlandGaussianM D := wendlandGaussianM_pos D
  have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hM2m_pos : (0 : ℝ) < (wendlandGaussianM D) ^ (2 * m) := pow_pos hM_pos _
  suffices hmain :
      2 * (∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ))) *
          (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D ≤
        (4 : ℝ) ^ m * (wendlandGaussianM D) ^ (2 * m) by
    have hdenom_pos : (0 : ℝ) < (4 : ℝ) ^ m * (wendlandGaussianM D) ^ (2 * m) := by positivity
    rw [show ((4 : ℝ) ^ m)⁻¹ * (∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ))) *
          ((wendlandGaussianM D) ^ (2 * m))⁻¹ *
          (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D =
        ((∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ))) *
          (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D) /
          ((4 : ℝ) ^ m * (wendlandGaussianM D) ^ (2 * m)) by ring]
    rw [div_le_iff₀ hdenom_pos]
    linarith
  rcases Nat.even_or_odd D with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have hm_eq : m = t + 2 := by dsimp only [m]; omega
    have h2m_eq : 2 * m = 2 * t + 4 := by omega
    have hratio_eq : (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (((t + 1) + (t + 1) : ℕ) : ℝ))) =
        ((t + 2 : ℕ) : ℝ) := by
      rw [h2m_eq]; push_cast
      have h2 : (2 * (t : ℝ) + 4) - (((t : ℝ) + 1) + ((t : ℝ) + 1)) = 2 := by ring
      rw [h2]; ring
    have hD_half : ((((t + 1) + (t + 1) : ℕ) : ℝ) / 2 + 1) = ((t + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have hprod_eq :
        ∏ j ∈ Finset.range (2 * m), ((((t + 1) + (t + 1) : ℕ) : ℝ) / 2 + 1 + (j : ℝ)) =
          ∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ)) := by
      rw [h2m_eq]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hD_half]
    let B : ℝ := Real.pi * (Real.Gamma (((t + 1 : ℕ) : ℝ) + 1)) ^ 2 / 9
    have hgam_fac : Real.Gamma (((t + 1 : ℕ) : ℝ) + 1) = ((t + 1).factorial : ℝ) :=
      Real.Gamma_nat_eq_factorial (t + 1)
    have hB_eq : B = Real.pi * ((t + 1).factorial : ℝ) ^ 2 / 9 := by rw [← hgam_fac]
    have hfac_ge : (1 : ℝ) ≤ ((t + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (t + 1)
    have hB_ge : (1 / 3 : ℝ) ≤ B := by
      rw [hB_eq]
      have hsq : (1 : ℝ) ≤ ((t + 1).factorial : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.pi_gt_three]
    have hB_pos : 0 < B := by linarith
    have hpow_ge : (1 / 2 : ℝ) ≤ B ^ ((1 : ℝ) / (2 * (t : ℝ) + 3)) := by
      have hbase : ((1 / 2 : ℝ) ^ (2 * t + 3)) ≤ B := by
        have h1 : (1 / 2 : ℝ) ^ (2 * t + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2 : (1 / 2 : ℝ) ^ 3 = (1 / 8 : ℝ) := by norm_num
        linarith
      have hexp : (0 : ℝ) ≤ (1 : ℝ) / (2 * (t : ℝ) + 3) := by positivity
      calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (2 * t + 3)) ^ ((1 : ℝ) / (2 * (t : ℝ) + 3)) := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) (2 * t + 3), ← Real.rpow_mul (by norm_num)]
            have hne : (2 * (t : ℝ) + 3) ≠ 0 := by positivity
            rw [show ((2 * t + 3 : ℕ) : ℝ) * ((1 : ℝ) / (2 * (t : ℝ) + 3)) = 1 by
              push_cast; field_simp [hne], Real.rpow_one]
        _ ≤ B ^ ((1 : ℝ) / (2 * (t : ℝ) + 3)) := Real.rpow_le_rpow (by positivity) hbase hexp
    have hM_eq : wendlandGaussianM ((t + 1) + (t + 1)) =
        12 * B ^ ((1 : ℝ) / (2 * (t : ℝ) + 3)) := by
      have harg : ((((t + 1) + (t + 1) : ℕ) : ℝ) / 2 + 1) = (((t + 1 : ℕ) : ℝ) + 1) := by
        push_cast; ring
      have hexp : ((1 : ℝ) / ((((t + 1) + (t + 1) : ℕ) : ℝ) + 1)) =
          ((1 : ℝ) / (2 * (t : ℝ) + 3)) := by
        push_cast; ring
      rw [wendlandGaussianM_def, harg, hexp]
    have hM2m_ge : (4 : ℝ) ^ m * (wendlandGaussianM ((t + 1) + (t + 1))) ^ (2 * m) ≥
        (64 : ℝ) ^ (t + 2) * (3 : ℝ) ^ ((t + 1) + (t + 1)) * ((t + 1).factorial : ℝ) ^ 2 := by
      have hB_rpow : (B ^ ((1 : ℝ) / (2 * (t : ℝ) + 3))) ^ (2 * t + 4) =
          B * B ^ ((1 : ℝ) / (2 * (t : ℝ) + 3)) := by
        rw [← Real.rpow_natCast (B ^ _) (2 * t + 4), ← Real.rpow_mul hB_pos.le,
          show ((1 : ℝ) / (2 * (t : ℝ) + 3)) * ((2 * t + 4 : ℕ) : ℝ) =
            1 + (1 : ℝ) / (2 * (t : ℝ) + 3) by
              have hne : (2 * (t : ℝ) + 3) ≠ 0 := by positivity
              push_cast; field_simp [hne]; ring,
          Real.rpow_add hB_pos, Real.rpow_one]
      have hpow12 : (4 : ℝ) ^ (t + 2) * (12 : ℝ) ^ (2 * t + 4) =
          (64 : ℝ) ^ (t + 2) * (3 : ℝ) ^ (2 * t + 4) := by
        rw [show (12 : ℝ) = 4 * 3 by norm_num, mul_pow, ← mul_assoc, ← pow_add,
          show (t + 2) + (2 * t + 4) = 3 * (t + 2) by omega, pow_mul]
        norm_num
      have h3pow : (3 : ℝ) ^ (2 * t + 4) = 9 * (3 : ℝ) ^ ((t + 1) + (t + 1)) := by
        rw [show 2 * t + 4 = 2 + ((t + 1) + (t + 1)) by omega, pow_add]
        norm_num
      have hpi_half : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      rw [h2m_eq, hm_eq, hM_eq, mul_pow, ← mul_assoc, hpow12, hB_rpow, h3pow]
      calc (64 : ℝ) ^ (t + 2) * (3 : ℝ) ^ ((t + 1) + (t + 1)) * ((t + 1).factorial : ℝ) ^ 2
          = (64 : ℝ) ^ (t + 2) * (3 : ℝ) ^ ((t + 1) + (t + 1)) * ((t + 1).factorial : ℝ) ^ 2 * 1 :=
            (mul_one _).symm
        _ ≤ (64 : ℝ) ^ (t + 2) * (3 : ℝ) ^ ((t + 1) + (t + 1)) * ((t + 1).factorial : ℝ) ^ 2 *
              (Real.pi / 2) := by gcongr
        _ = (64 : ℝ) ^ (t + 2) * (9 * (3 : ℝ) ^ ((t + 1) + (t + 1))) * (B * (1 / 2)) := by
            rw [hB_eq]; ring
        _ ≤ (64 : ℝ) ^ (t + 2) * (9 * (3 : ℝ) ^ ((t + 1) + (t + 1))) *
              (B * B ^ ((1 : ℝ) / (2 * (t : ℝ) + 3))) := by gcongr
    rw [hprod_eq, hratio_eq]
    calc 2 * (∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ))) *
            ((t + 2 : ℕ) : ℝ) * (3 : ℝ) ^ ((t + 1) + (t + 1))
        = (2 * ((t + 2 : ℕ) : ℝ) *
            ∏ j ∈ Finset.range (2 * t + 4), (((t + 2 : ℕ) : ℝ) + (j : ℝ))) *
            (3 : ℝ) ^ ((t + 1) + (t + 1)) := by ring
      _ ≤ ((64 : ℝ) ^ (t + 2) * ((t + 1).factorial : ℝ) ^ 2) *
            (3 : ℝ) ^ ((t + 1) + (t + 1)) :=
          mul_le_mul_of_nonneg_right (wendland_even_prod_le t) (by positivity)
      _ = (64 : ℝ) ^ (t + 2) * (3 : ℝ) ^ ((t + 1) + (t + 1)) * ((t + 1).factorial : ℝ) ^ 2 := by
            ring
      _ ≤ (4 : ℝ) ^ m * (wendlandGaussianM ((t + 1) + (t + 1))) ^ (2 * m) := hM2m_ge
  · have hm_eq : m = k + 1 := by dsimp only [m]; omega
    have h2m_eq : 2 * m = 2 * k + 2 := by omega
    have hratio_eq : (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ))) =
        ((2 * k + 2 : ℕ) : ℝ) := by
      rw [h2m_eq]; push_cast
      have h1 : (2 * (k : ℝ) + 2) - (2 * (k : ℝ) + 1) = 1 := by ring
      rw [h1, div_one]
    have hD_half : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = (k : ℝ) + 3 / 2 := by push_cast; ring
    have hprod_eq :
        ∏ j ∈ Finset.range (2 * m), (((2 * k + 1 : ℕ) : ℝ) / 2 + 1 + (j : ℝ)) =
          ∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ)) := by
      rw [h2m_eq]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hD_half]
    let B : ℝ := Real.pi * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2 / 9
    have hgam_pos : 0 < Real.Gamma ((k : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hB_pos : 0 < B := by positivity
    have hM_eq : wendlandGaussianM (2 * k + 1) = 12 * B ^ ((1 : ℝ) / (2 * (k : ℝ) + 2)) := by
      have harg : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = (k : ℝ) + 3 / 2 := by push_cast; ring
      have hexp : ((1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) = ((1 : ℝ) / (2 * (k : ℝ) + 2)) := by
        push_cast; ring
      rw [wendlandGaussianM_def, harg, hexp]
    have hM2m_ge : (4 : ℝ) ^ m * (wendlandGaussianM (2 * k + 1)) ^ (2 * m) ≥
        (64 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2 := by
      have hB_rpow : (B ^ ((1 : ℝ) / (2 * (k : ℝ) + 2))) ^ (2 * k + 2) = B := by
        rw [← Real.rpow_natCast (B ^ _) (2 * k + 2), ← Real.rpow_mul hB_pos.le]
        have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
        rw [show ((1 : ℝ) / (2 * (k : ℝ) + 2)) * ((2 * k + 2 : ℕ) : ℝ) = 1 by
          push_cast; field_simp [hne], Real.rpow_one]
      have hpow12 : (4 : ℝ) ^ (k + 1) * (12 : ℝ) ^ (2 * k + 2) =
          (64 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 2) := by
        rw [show (12 : ℝ) = 4 * 3 by norm_num, mul_pow, ← mul_assoc, ← pow_add,
          show (k + 1) + (2 * k + 2) = 3 * (k + 1) by omega, pow_mul]
        norm_num
      have h3pow : (3 : ℝ) ^ (2 * k + 2) = 3 * (3 : ℝ) ^ (2 * k + 1) := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; ring
      have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
      rw [h2m_eq, hm_eq, hM_eq, mul_pow, ← mul_assoc, hpow12, hB_rpow, h3pow]
      calc (64 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2
          = (64 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2 * 1 :=
            (mul_one _).symm
        _ ≤ (64 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2 *
              (Real.pi / 3) := by gcongr
        _ = (64 : ℝ) ^ (k + 1) * (3 * (3 : ℝ) ^ (2 * k + 1)) * B := by
            dsimp only [B]; ring
    rw [hprod_eq, hratio_eq]
    calc 2 * (∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ))) *
            ((2 * k + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * k + 1)
        = (2 * ((2 * k + 2 : ℕ) : ℝ) *
            ∏ j ∈ Finset.range (2 * k + 2), ((k : ℝ) + 3 / 2 + (j : ℝ))) *
            (3 : ℝ) ^ (2 * k + 1) := by ring
      _ ≤ ((64 : ℝ) ^ (k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2) *
            (3 : ℝ) ^ (2 * k + 1) :=
          mul_le_mul_of_nonneg_right (wendland_odd_prod_le k) (by positivity)
      _ = (64 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (2 * k + 1) * (Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2 := by
            ring
      _ ≤ (4 : ℝ) ^ m * (wendlandGaussianM (2 * k + 1)) ^ (2 * m) := hM2m_ge

private lemma gaussianGramMatrix_quadForm_eq_integral {D : ℕ} {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 < β) (x : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) :
    (4 * Real.pi * β) ^ ((D : ℝ) / 2) * (w ⬝ᵥ gaussianGramMatrix β x *ᵥ w) =
      ∫ ω : EuclideanSpace ℝ (Fin D),
        Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) *
          ‖∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ))‖ ^ 2 := by
  let α : ℝ := (4 * β)⁻¹
  have hα : 0 < α := by positivity
  have hαc : 0 < ((α : ℂ)).re := by simpa [α] using hα
  let K : ℝ := (4 * Real.pi * β) ^ ((D : ℝ) / 2)
  have hpiα : Real.pi / α = 4 * Real.pi * β := by
    dsimp only [α]; field_simp [hβ.ne']
  have hpair : ∀ a b : ι,
      ((K * gaussianKernel β (x a) (x b) : ℝ) : ℂ) =
        ∫ ω : EuclideanSpace ℝ (Fin D),
          Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ)) := by
    intro a b
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin D) hαc Complex.I (x a - x b)
    rw [Fintype.card_fin] at h
    rw [h]
    have hpow : ((Real.pi : ℂ) / (α : ℂ)) ^ ((D : ℂ) / 2) = (K : ℂ) := by
      rw [show ((Real.pi : ℂ) / (α : ℂ)) = ((Real.pi / α : ℝ) : ℂ) by push_cast; rfl,
        hpiα, show ((D : ℂ) / 2) = (((D : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    have h4α : (4 : ℂ) * (α : ℂ) = (β : ℂ)⁻¹ := by
      dsimp only [α]; push_cast; field_simp [hβ.ne']
    have harg : Complex.I ^ 2 * (‖x a - x b‖ : ℂ) ^ 2 / (4 * (α : ℂ)) =
        ((-β * ‖x a - x b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.I_sq, h4α, div_inv_eq_mul]; push_cast; ring
    rw [hpow, harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, gaussianKernel_def]
  have hterm_int : ∀ a b : ι,
      Integrable (fun ω : EuclideanSpace ℝ (Fin D) ↦
        (w a : ℂ) * (w b : ℂ) *
          Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ))) :=
    fun a b ↦
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
        hαc Complex.I (x a - x b)).const_mul _
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun ω ↦
    Real.exp (-α * ‖ω‖ ^ 2) *
      ‖∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ))‖ ^ 2
  have hpoint : ∀ ω : EuclideanSpace ℝ (Fin D),
      (∑ a : ι, ∑ b : ι, (w a : ℂ) * (w b : ℂ) *
        Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ))) =
        (g ω : ℂ) := by
    intro ω
    let S : ℂ := ∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ))
    have hconj : starRingEnd ℂ S =
        ∑ b : ι, (w b : ℂ) * Complex.exp (-(Complex.I * (⟪x b, ω⟫_ℝ : ℂ))) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      exact Finset.sum_congr rfl fun b _ ↦ by congr 2; ring
    have hexp : ∀ a b : ι,
        Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ)) =
          ((Real.exp (-α * ‖ω‖ ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ)) *
            Complex.exp (-(Complex.I * (⟪x b, ω⟫_ℝ : ℂ))) := fun a b ↦ by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [inner_sub_left]; push_cast; ring
    calc ∑ a : ι, ∑ b : ι, (w a : ℂ) * (w b : ℂ) *
            Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ))
        = ((Real.exp (-α * ‖ω‖ ^ 2) : ℝ) : ℂ) * (S * starRingEnd ℂ S) := by
          rw [hconj, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [hexp a b]; ring
      _ = (g ω : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [g, S]
  have hquad_eq : w ⬝ᵥ gaussianGramMatrix β x *ᵥ w =
      ∑ a : ι, ∑ b : ι, w a * w b * gaussianKernel β (x a) (x b) := by
    simp only [dotProduct, Matrix.mulVec, gaussianGramMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  apply Complex.ofReal_injective
  have hlhs : ((K * (w ⬝ᵥ gaussianGramMatrix β x *ᵥ w) : ℝ) : ℂ) =
      ∑ a : ι, ∑ b : ι, (w a : ℂ) * (w b : ℂ) * ((K * gaussianKernel β (x a) (x b) : ℝ) : ℂ) := by
    rw [hquad_eq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  change ((K * (w ⬝ᵥ gaussianGramMatrix β x *ᵥ w) : ℝ) : ℂ) = ((∫ ω, g ω : ℝ) : ℂ)
  rw [hlhs]
  calc ∑ a : ι, ∑ b : ι, (w a : ℂ) * (w b : ℂ) * ((K * gaussianKernel β (x a) (x b) : ℝ) : ℂ)
      = ∑ a : ι, ∑ b : ι, ∫ ω : EuclideanSpace ℝ (Fin D),
          (w a : ℂ) * (w b : ℂ) *
            Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ)) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [hpair a b, integral_const_mul]
    _ = ∫ ω : EuclideanSpace ℝ (Fin D),
          ∑ a : ι, ∑ b : ι, (w a : ℂ) * (w b : ℂ) *
            Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ)) := by
        symm
        rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b]
        exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hterm_int a b
    _ = ∫ ω : EuclideanSpace ℝ (Fin D), (g ω : ℂ) := integral_congr_ae (.of_forall hpoint)
    _ = ((∫ ω : EuclideanSpace ℝ (Fin D), g ω : ℝ) : ℂ) := integral_ofReal

private lemma integrable_gaussian_trig_sq {D : ℕ} {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 < β) (x : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) *
        ‖∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ))‖ ^ 2) := by
  let α : ℝ := (4 * β)⁻¹
  have hα : 0 < α := by positivity
  have hαc : 0 < ((α : ℂ)).re := by simpa [α] using hα
  have hsum_int : Integrable (fun ω : EuclideanSpace ℝ (Fin D) ↦
      ((Real.exp (-α * ‖ω‖ ^ 2) *
        ‖∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ)) := by
    refine (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
          hαc Complex.I (x a - x b)).const_mul ((w a : ℂ) * (w b : ℂ))).congr
      (.of_forall fun ω ↦ ?_)
    let S : ℂ := ∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ))
    have hconj : starRingEnd ℂ S =
        ∑ b : ι, (w b : ℂ) * Complex.exp (-(Complex.I * (⟪x b, ω⟫_ℝ : ℂ))) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      exact Finset.sum_congr rfl fun b _ ↦ by congr 2; ring
    have hexp : ∀ a b : ι,
        Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ)) =
          ((Real.exp (-α * ‖ω‖ ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ)) *
            Complex.exp (-(Complex.I * (⟪x b, ω⟫_ℝ : ℂ))) := fun a b ↦ by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [inner_sub_left]; push_cast; ring
    calc ∑ a : ι, ∑ b : ι, (w a : ℂ) * (w b : ℂ) *
            Complex.exp (-(α : ℂ) * (‖ω‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, ω⟫_ℝ : ℂ))
        = ((Real.exp (-α * ‖ω‖ ^ 2) : ℝ) : ℂ) * (S * starRingEnd ℂ S) := by
          rw [hconj, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [hexp a b]; ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [S]
  simpa only [RCLike.re_to_complex, Complex.ofReal_re, α] using hsum_int.re

/-- **Lower quadratic-form bound for separated Gaussian Gram matrices**: for $D \ge 1$, any finite
$\delta$-separated node family $x : \iota \to \mathbb{R}^D$ ($\delta > 0$,
$\|x_i - x_j\| \ge \delta$ for $i \ne j$), any shape parameter $\beta > 0$, and any weight vector
$w \in \mathbb{R}^\iota$, $w^\top G_\beta(X) w$ is bounded below by Wendland's dimensional stability
constant times $w \cdot w$. -/
theorem wendland_gaussian_quadratic_lower_bound
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (x : ι → EuclideanSpace ℝ (Fin D))
    (hsep : ∀ i j : ι, i ≠ j → δ ≤ ‖x i - x j‖)
    (w : ι → ℝ) :
    (wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) *
        Real.exp (-4 * (wendlandGaussianM D) ^ 2 / (δ ^ 2 * β))) * (w ⬝ᵥ w) ≤
      w ⬝ᵥ gaussianGramMatrix β x *ᵥ w := by
  classical
  let m : ℕ := D / 2 + 1
  have h2m_gt : D < 2 * m := by omega
  let M : ℝ := wendlandGaussianM D
  have hM : 0 < M := wendlandGaussianM_pos D
  let R : ℝ := 4 * M / δ
  have hR : 0 < R := by positivity
  let K : ℝ := (4 * Real.pi * β) ^ ((D : ℝ) / 2)
  have hK : 0 < K := by positivity
  let E : ℝ := Real.exp (-4 * M ^ 2 / (δ ^ 2 * β))
  have hE : 0 < E := Real.exp_pos _
  let B1 : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 1
  let BR : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 R
  have hBR_eq : R • B1 = BR := by
    ext y
    simp only [B1, BR, Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    · intro hy
      refine ⟨R⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      have h1 := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hR.le)
      rwa [inv_mul_cancel₀ hR.ne'] at h1
  let trigSq : EuclideanSpace ℝ (Fin D) → ℝ := fun ω ↦
    ‖∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, ω⟫_ℝ : ℂ))‖ ^ 2
  have htrig_cont : Continuous trigSq := by
    unfold trigSq
    fun_prop
  have htrig_nn : ∀ ω, 0 ≤ trigSq ω := fun _ ↦ sq_nonneg _
  have hquad_repr : K * (w ⬝ᵥ gaussianGramMatrix β x *ᵥ w) =
      ∫ ω : EuclideanSpace ℝ (Fin D), Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω :=
    gaussianGramMatrix_quadForm_eq_integral hβ x w
  have hg_int : Integrable (fun ω : EuclideanSpace ℝ (Fin D) ↦
      Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω) :=
    integrable_gaussian_trig_sq hβ x w
  let hWin : EuclideanSpace ℝ (Fin D) → ℝ := fun ω ↦
    (1 - (‖ω‖ / R) ^ 2) ^ (2 * m) * trigSq ω
  have hWin_int : IntegrableOn hWin BR :=
    (((continuous_const.sub ((continuous_norm.div_const R).pow 2)).pow (2 * m)).mul
      htrig_cont).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hstep_ball : E * ∫ ω in BR, hWin ω ≤
      ∫ ω : EuclideanSpace ℝ (Fin D), Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω := by
    rw [← integral_const_mul]
    have h1 : ∫ ω in BR, E * hWin ω ≤
        ∫ ω in BR, Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω := by
      refine setIntegral_mono_on (hWin_int.const_mul E) hg_int.integrableOn
        measurableSet_closedBall fun ω hω ↦ ?_
      have hω_le : ‖ω‖ ≤ R := by simpa [BR, Metric.mem_closedBall, dist_zero_right] using hω
      have hdiv_le : ‖ω‖ / R ≤ 1 := (div_le_one hR).mpr hω_le
      have hdiv_sq : (‖ω‖ / R) ^ 2 ≤ 1 := by nlinarith [div_nonneg (norm_nonneg ω) hR.le]
      have h1sub_nn : 0 ≤ 1 - (‖ω‖ / R) ^ 2 := by linarith
      have h1sub_le : 1 - (‖ω‖ / R) ^ 2 ≤ 1 := by linarith [sq_nonneg (‖ω‖ / R)]
      have hpow_le : (1 - (‖ω‖ / R) ^ 2) ^ (2 * m) ≤ 1 :=
        pow_le_one₀ h1sub_nn h1sub_le
      have hexp_le : E ≤ Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hR2 : ‖ω‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg ω]
        have hEq : -4 * M ^ 2 / (δ ^ 2 * β) = -(4 * β)⁻¹ * R ^ 2 := by
          dsimp only [R]; field_simp [hδ.ne', hβ.ne']
        rw [hEq]
        nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < 4 * β)]
      dsimp only [hWin]
      calc E * ((1 - (‖ω‖ / R) ^ 2) ^ (2 * m) * trigSq ω)
          = (E * (1 - (‖ω‖ / R) ^ 2) ^ (2 * m)) * trigSq ω := by ring
        _ ≤ (Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * 1) * trigSq ω := by gcongr
        _ = Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω := by rw [mul_one]
    have h2 : ∫ ω in BR, Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω ≤
        ∫ ω : EuclideanSpace ℝ (Fin D), Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω :=
      setIntegral_le_integral hg_int (.of_forall fun ω ↦
        mul_nonneg (Real.exp_pos _).le (htrig_nn ω))
    exact h1.trans h2
  have hscale : ∫ ω in BR, hWin ω =
      R ^ D * ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * trigSq (R • u) := by
    have hsc := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin D)))) hWin B1 hR
    rw [hBR_eq, finrank_euclideanSpace_fin, smul_eq_mul] at hsc
    have hcongr : ∫ u in B1, hWin (R • u) =
        ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * trigSq (R • u) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ ?_
      dsimp only [hWin]
      rw [norm_smul, Real.norm_of_nonneg hR.le, mul_div_cancel_left₀ _ hR.ne']
    rw [hcongr] at hsc
    calc ∫ ω in BR, hWin ω = R ^ D * ((R ^ D)⁻¹ * ∫ ω in BR, hWin ω) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero D hR.ne'), one_mul]
      _ = R ^ D * ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * trigSq (R • u) := by rw [← hsc]
  let Ψ : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦
    ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * Real.cos ⟪v, u⟫_ℝ
  have hΨ_even : ∀ v, Ψ (-v) = Ψ v := fun v ↦ by
    dsimp only [Ψ]
    refine setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ ?_
    rw [inner_neg_left, Real.cos_neg]
  have htrig_cos : ∀ u : EuclideanSpace ℝ (Fin D),
      trigSq (R • u) = ∑ a : ι, ∑ b : ι, w a * w b * Real.cos ⟪R • (x a - x b), u⟫_ℝ := by
    intro u
    let S : ℂ := ∑ a : ι, (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, R • u⟫_ℝ : ℂ))
    have hconj : starRingEnd ℂ S =
        ∑ b : ι, (w b : ℂ) * Complex.exp (-(Complex.I * (⟪x b, R • u⟫_ℝ : ℂ))) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      exact Finset.sum_congr rfl fun b _ ↦ by congr 2; ring
    have hS2 : ((trigSq (R • u) : ℝ) : ℂ) =
        ∑ a : ι, ∑ b : ι, (w a : ℂ) * (w b : ℂ) *
          Complex.exp (((⟪R • (x a - x b), u⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      have h1 : ((trigSq (R • u) : ℝ) : ℂ) = S * starRingEnd ℂ S := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, hconj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hexp : Complex.exp (Complex.I * (⟪x a, R • u⟫_ℝ : ℂ)) *
          Complex.exp (-(Complex.I * (⟪x b, R • u⟫_ℝ : ℂ))) =
          Complex.exp (((⟪R • (x a - x b), u⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [inner_smul_left, inner_sub_left, inner_smul_right, inner_smul_right]
        simp only [conj_trivial]
        push_cast; ring
      calc (w a : ℂ) * Complex.exp (Complex.I * (⟪x a, R • u⟫_ℝ : ℂ)) *
              ((w b : ℂ) * Complex.exp (-(Complex.I * (⟪x b, R • u⟫_ℝ : ℂ))))
          = (w a : ℂ) * (w b : ℂ) *
              (Complex.exp (Complex.I * (⟪x a, R • u⟫_ℝ : ℂ)) *
                Complex.exp (-(Complex.I * (⟪x b, R • u⟫_ℝ : ℂ)))) := by ring
        _ = (w a : ℂ) * (w b : ℂ) *
              Complex.exp (((⟪R • (x a - x b), u⟫_ℝ : ℝ) : ℂ) * Complex.I) := by rw [hexp]
    have hre := congrArg Complex.re hS2
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (w a : ℂ) * (w b : ℂ) = ((w a * w b : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hterm_B1_int : ∀ a b : ι, IntegrableOn (fun u : EuclideanSpace ℝ (Fin D) ↦
      w a * w b * ((1 - ‖u‖ ^ 2) ^ (2 * m) * Real.cos ⟪R • (x a - x b), u⟫_ℝ)) B1 := fun a b ↦
    (continuous_const.mul (((continuous_const.sub (continuous_norm.pow 2)).pow (2 * m)).mul
      (Real.continuous_cos.comp (continuous_const.inner continuous_id)))).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 1)
  have hexpand : ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * trigSq (R • u) =
      ∑ a : ι, ∑ b : ι, w a * w b * Ψ (R • (x a - x b)) := by
    have hcongr : ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * trigSq (R • u) =
        ∫ u in B1, ∑ a : ι, ∑ b : ι,
          w a * w b * ((1 - ‖u‖ ^ 2) ^ (2 * m) * Real.cos ⟪R • (x a - x b), u⟫_ℝ) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun u _ ↦ ?_
      rw [htrig_cos u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hcongr, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_B1_int a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hterm_B1_int a b]
    exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  let Vd : ℝ := Real.sqrt Real.pi ^ D / Real.Gamma ((D : ℝ) / 2 + 1)
  have hgam_pos : 0 < Real.Gamma ((D : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hVd_pos : 0 < Vd := by positivity
  let P_D : ℝ := ∏ j ∈ Finset.range (2 * m), ((D : ℝ) / 2 + 1 + (j : ℝ))
  have hPD_pos : 0 < P_D := Finset.prod_pos fun j _ ↦ by positivity
  have hΨ0 : Ψ 0 = Vd * (((2 * m).factorial : ℝ) / P_D) := by
    have h0 : Ψ 0 = ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) := by
      dsimp only [Ψ]; simp only [inner_zero_left, Real.cos_zero, mul_one]
    rw [h0]
    exact integral_closedBall_one_sub_norm_sq_pow hD (2 * m)
  have hΨ0_pos : 0 < Ψ 0 := by rw [hΨ0]; positivity
  have hoff_row : ∀ a : ι, ∑ b ∈ Finset.univ.erase a, |Ψ (R • (x a - x b))| ≤ (1 / 2) * Ψ 0 := by
    intro a
    have hterm_le : ∀ b ∈ Finset.univ.erase a,
        |Ψ (R • (x a - x b))| ≤
          Vd * (4 ^ m * ((2 * m).factorial : ℝ)) * (R ^ (2 * m))⁻¹ *
            (‖x b - x a‖ ^ (2 * m))⁻¹ := by
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hdist_ge : δ ≤ ‖x b - x a‖ := hsep b a hba
      have hdist_pos : 0 < ‖x b - x a‖ := lt_of_lt_of_le hδ hdist_ge
      have hv_ne : R • (x a - x b) ≠ 0 := by
        intro h0
        have h1 : x a - x b = 0 := (smul_eq_zero.mp h0).resolve_left hR.ne'
        have h2 : ‖x b - x a‖ = 0 := by rw [norm_sub_rev, h1, norm_zero]
        linarith
      have hdec := abs_integral_closedBall_one_sub_norm_sq_mul_cos_le hD m hv_ne
      have hnorm_v : ‖R • (x a - x b)‖ = R * ‖x b - x a‖ := by
        rw [norm_smul, Real.norm_of_nonneg hR.le, norm_sub_rev]
      rw [hnorm_v, mul_pow, div_eq_mul_inv, mul_inv] at hdec
      calc |Ψ (R • (x a - x b))|
          ≤ Vd * (4 ^ m * ((2 * m).factorial : ℝ)) *
              ((R ^ (2 * m))⁻¹ * (‖x b - x a‖ ^ (2 * m))⁻¹) := hdec
        _ = Vd * (4 ^ m * ((2 * m).factorial : ℝ)) * (R ^ (2 * m))⁻¹ *
              (‖x b - x a‖ ^ (2 * m))⁻¹ := by ring
    have hpack := separated_inv_pow_sum_le hD h2m_gt hδ x hsep a
    have hratio := wendland_offDiag_ratio_le_half hD
    have hRδ : (R ^ (2 * m))⁻¹ * (δ ^ (2 * m))⁻¹ = ((4 : ℝ) ^ (2 * m))⁻¹ * (M ^ (2 * m))⁻¹ := by
      rw [← mul_inv, ← mul_pow, show R * δ = 4 * M by dsimp only [R]; field_simp [hδ.ne'],
        mul_pow, mul_inv]
    have h4pow : (4 : ℝ) ^ m * ((4 : ℝ) ^ (2 * m))⁻¹ = ((4 : ℝ) ^ m)⁻¹ := by
      have hm2 : (4 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [two_mul, pow_add]
      rw [hm2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m (by norm_num)), one_mul]
    calc ∑ b ∈ Finset.univ.erase a, |Ψ (R • (x a - x b))|
        ≤ ∑ b ∈ Finset.univ.erase a,
            Vd * (4 ^ m * ((2 * m).factorial : ℝ)) * (R ^ (2 * m))⁻¹ *
              (‖x b - x a‖ ^ (2 * m))⁻¹ := Finset.sum_le_sum hterm_le
      _ = Vd * (4 ^ m * ((2 * m).factorial : ℝ)) * (R ^ (2 * m))⁻¹ *
            ∑ b ∈ Finset.univ.erase a, (‖x b - x a‖ ^ (2 * m))⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ Vd * (4 ^ m * ((2 * m).factorial : ℝ)) * (R ^ (2 * m))⁻¹ *
            ((((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D *
              (δ ^ (2 * m))⁻¹) := by gcongr
      _ = (Vd * (((2 * m).factorial : ℝ) / P_D)) *
            (((4 : ℝ) ^ m)⁻¹ * P_D * (M ^ (2 * m))⁻¹ *
              (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D) := by
          have hP_ne : P_D ≠ 0 := hPD_pos.ne'
          calc Vd * (4 ^ m * ((2 * m).factorial : ℝ)) * (R ^ (2 * m))⁻¹ *
                  ((((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D *
                    (δ ^ (2 * m))⁻¹)
              = Vd * ((2 * m).factorial : ℝ) * (4 ^ m * ((R ^ (2 * m))⁻¹ * (δ ^ (2 * m))⁻¹)) *
                  (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D := by ring
            _ = Vd * ((2 * m).factorial : ℝ) *
                  ((4 ^ m * ((4 : ℝ) ^ (2 * m))⁻¹) * (M ^ (2 * m))⁻¹) *
                  (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D := by
                rw [hRδ]; ring
            _ = Vd * ((2 * m).factorial : ℝ) * (((4 : ℝ) ^ m)⁻¹ * (M ^ (2 * m))⁻¹) *
                  (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D := by
                rw [h4pow]
            _ = (Vd * (((2 * m).factorial : ℝ) / P_D)) *
                  (((4 : ℝ) ^ m)⁻¹ * P_D * (M ^ (2 * m))⁻¹ *
                    (((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - (D : ℝ))) * (3 : ℝ) ^ D) := by
                field_simp [hP_ne]
      _ ≤ (Vd * (((2 * m).factorial : ℝ) / P_D)) * (1 / 2) := by
          gcongr
      _ = (1 / 2) * Ψ 0 := by rw [← hΨ0, mul_comm]
  have hdiag_split : ∑ a : ι, ∑ b : ι, w a * w b * Ψ (R • (x a - x b)) =
      Ψ 0 * (w ⬝ᵥ w) + ∑ a : ι, ∑ b ∈ Finset.univ.erase a, w a * w b * Ψ (R • (x a - x b)) := by
    have hsplit_inner : ∀ a : ι,
        ∑ b : ι, w a * w b * Ψ (R • (x a - x b)) =
          w a * w a * Ψ 0 + ∑ b ∈ Finset.univ.erase a, w a * w b * Ψ (R • (x a - x b)) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sub_self, smul_zero]
    simp_rw [hsplit_inner]
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hoff_total :
      -(∑ a : ι, ∑ b ∈ Finset.univ.erase a, w a * w b * Ψ (R • (x a - x b))) ≤
        (1 / 2) * Ψ 0 * (w ⬝ᵥ w) := by
    have hterm_amgm : ∀ a : ι, ∀ b ∈ Finset.univ.erase a,
        -(w a * w b * Ψ (R • (x a - x b))) ≤
          ((w a ^ 2 + w b ^ 2) / 2) * |Ψ (R • (x a - x b))| := fun a b _ ↦ by
      have h1 : -(w a * w b * Ψ (R • (x a - x b))) ≤ |w a * w b * Ψ (R • (x a - x b))| :=
        neg_le_abs _
      rw [abs_mul, abs_mul] at h1
      have h2 : |w a| * |w b| ≤ (w a ^ 2 + w b ^ 2) / 2 := by
        nlinarith [sq_nonneg (|w a| - |w b|), sq_abs (w a), sq_abs (w b)]
      calc -(w a * w b * Ψ (R • (x a - x b)))
          ≤ |w a| * |w b| * |Ψ (R • (x a - x b))| := h1
        _ ≤ ((w a ^ 2 + w b ^ 2) / 2) * |Ψ (R • (x a - x b))| := by gcongr
    have hswap : ∑ a : ι, ∑ b ∈ Finset.univ.erase a, w b ^ 2 * |Ψ (R • (x a - x b))| =
        ∑ a : ι, ∑ b ∈ Finset.univ.erase a, w a ^ 2 * |Ψ (R • (x a - x b))| := by
      have hfull : ∀ F : ι → ι → ℝ, (∀ a, F a a = 0) →
          ∑ a : ι, ∑ b ∈ Finset.univ.erase a, F a b = ∑ a : ι, ∑ b : ι, F a b := fun F hF ↦
        Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hF a, zero_add]
      let F₁ : ι → ι → ℝ := fun a b ↦ if a = b then 0 else w b ^ 2 * |Ψ (R • (x a - x b))|
      let F₂ : ι → ι → ℝ := fun a b ↦ if a = b then 0 else w a ^ 2 * |Ψ (R • (x a - x b))|
      have h1 : ∑ a : ι, ∑ b ∈ Finset.univ.erase a, w b ^ 2 * |Ψ (R • (x a - x b))| =
          ∑ a : ι, ∑ b ∈ Finset.univ.erase a, F₁ a b :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ by
          have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          simp [F₁, hne]
      have h2 : ∑ a : ι, ∑ b ∈ Finset.univ.erase a, w a ^ 2 * |Ψ (R • (x a - x b))| =
          ∑ a : ι, ∑ b ∈ Finset.univ.erase a, F₂ a b :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ by
          have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          simp [F₂, hne]
      rw [h1, h2, hfull F₁ (fun a ↦ by simp [F₁]), hfull F₂ (fun a ↦ by simp [F₂]),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a = b
      · simp [F₁, F₂, hab]
      · have hba : b ≠ a := Ne.symm hab
        simp only [F₁, F₂, hab, hba, ↓reduceIte]
        have hev : Ψ (R • (x b - x a)) = Ψ (R • (x a - x b)) := by
          rw [show R • (x b - x a) = -(R • (x a - x b)) by rw [← smul_neg, neg_sub], hΨ_even]
        rw [hev]
    calc -(∑ a : ι, ∑ b ∈ Finset.univ.erase a, w a * w b * Ψ (R • (x a - x b)))
        = ∑ a : ι, ∑ b ∈ Finset.univ.erase a, -(w a * w b * Ψ (R • (x a - x b))) := by
          simp only [Finset.sum_neg_distrib]
      _ ≤ ∑ a : ι, ∑ b ∈ Finset.univ.erase a,
            ((w a ^ 2 + w b ^ 2) / 2) * |Ψ (R • (x a - x b))| :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b hb ↦ hterm_amgm a b hb
      _ = (1 / 2) * (∑ a : ι, ∑ b ∈ Finset.univ.erase a, w a ^ 2 * |Ψ (R • (x a - x b))|) +
            (1 / 2) * (∑ a : ι, ∑ b ∈ Finset.univ.erase a, w b ^ 2 * |Ψ (R • (x a - x b))|) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : ι, w a ^ 2 * ∑ b ∈ Finset.univ.erase a, |Ψ (R • (x a - x b))| := by
          rw [hswap]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ ≤ ∑ a : ι, w a ^ 2 * ((1 / 2) * Ψ 0) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hoff_row a) (sq_nonneg _)
      _ = (1 / 2) * Ψ 0 * (w ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hball_lb : (1 / 2) * Ψ 0 * (w ⬝ᵥ w) ≤
      ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * trigSq (R • u) := by
    rw [hexpand, hdiag_split]
    linarith
  have hK_lb : E * R ^ D * ((1 / 2) * Ψ 0) * (w ⬝ᵥ w) ≤
      K * (w ⬝ᵥ gaussianGramMatrix β x *ᵥ w) := by
    calc E * R ^ D * ((1 / 2) * Ψ 0) * (w ⬝ᵥ w)
        = E * (R ^ D * ((1 / 2) * Ψ 0 * (w ⬝ᵥ w))) := by ring
      _ ≤ E * (R ^ D * ∫ u in B1, (1 - ‖u‖ ^ 2) ^ (2 * m) * trigSq (R • u)) := by gcongr
      _ = E * ∫ ω in BR, hWin ω := by rw [← hscale]
      _ ≤ ∫ ω : EuclideanSpace ℝ (Fin D), Real.exp (-(4 * β)⁻¹ * ‖ω‖ ^ 2) * trigSq ω := hstep_ball
      _ = K * (w ⬝ᵥ gaussianGramMatrix β x *ᵥ w) := hquad_repr.symm
  have hprefactor :
      wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) ≤
        K⁻¹ * (R ^ D * ((1 / 2) * Ψ 0)) := by
    have hA := prod_half_dim_add_one_le_four_pow_mul_factorial hD
    have hA_ge : (1 : ℝ) ≤ (4 : ℝ) ^ D * (((2 * m).factorial : ℝ) / P_D) := by
      rw [mul_div_assoc', one_le_div hPD_pos]
      exact hA
    have hsqrt_pi : Real.sqrt Real.pi ^ D = Real.pi ^ ((D : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) D,
        ← Real.rpow_mul Real.pi_pos.le]
      congr 1; ring
    have hK_inv : K⁻¹ = (2 * β) ^ (-(D : ℝ) / 2) * (2 : ℝ) ^ (-(D : ℝ) / 2) *
        (Real.pi ^ ((D : ℝ) / 2))⁻¹ := by
      dsimp only [K]
      rw [show 4 * Real.pi * β = (2 * β) * 2 * Real.pi by ring,
        Real.mul_rpow (by positivity) Real.pi_pos.le,
        Real.mul_rpow (by positivity) zero_le_two,
        mul_inv, mul_inv,
        ← Real.rpow_neg (by positivity : 0 ≤ 2 * β),
        ← Real.rpow_neg zero_le_two, neg_div]
    have hC_eq : wendlandGaussianC D * (2 : ℝ) ^ D =
        (1 / (2 * Real.Gamma ((D : ℝ) / 2 + 1))) * M ^ D * (2 : ℝ) ^ (-(D : ℝ) / 2) := by
      rw [wendlandGaussianC_def]
      have hpow : (M / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ D * (2 : ℝ) ^ D =
          M ^ D * (2 : ℝ) ^ (-(D : ℝ) / 2) := by
        rw [div_pow, div_eq_mul_inv, mul_assoc]
        congr 1
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) D, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (2 : ℝ) D, ← Real.rpow_add zero_lt_two]
        congr 1; ring
      change (1 / (2 * Real.Gamma ((D : ℝ) / 2 + 1))) *
          (M / (2 : ℝ) ^ ((3 : ℝ) / 2)) ^ D * (2 : ℝ) ^ D = _
      rw [mul_assoc, hpow, ← mul_assoc]
    have hR_pow : R ^ D = (4 : ℝ) ^ D * M ^ D * δ ^ (-(D : ℝ)) := by
      dsimp only [R]
      rw [div_pow, mul_pow, div_eq_mul_inv, Real.rpow_neg hδ.le, Real.rpow_natCast]
    have hident : K⁻¹ * (R ^ D * ((1 / 2) * Ψ 0)) =
        (wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ))) *
          ((4 : ℝ) ^ D * (((2 * m).factorial : ℝ) / P_D)) := by
      rw [hΨ0, hK_inv, hR_pow, hC_eq]
      dsimp only [Vd]
      rw [hsqrt_pi]
      have hpi_ne : Real.pi ^ ((D : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have hgam_ne : Real.Gamma ((D : ℝ) / 2 + 1) ≠ 0 := hgam_pos.ne'
      field_simp [hpi_ne, hgam_ne]
    rw [hident]
    have hW_nn : 0 ≤ wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) *
        δ ^ (-(D : ℝ)) := by
      have hC_pos := wendlandGaussianC_pos D
      have h1 := Real.rpow_pos_of_pos (by positivity : 0 < 2 * β) (-(D : ℝ) / 2)
      have h2 := Real.rpow_pos_of_pos hδ (-(D : ℝ))
      positivity
    calc wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ))
        = (wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ))) * 1 :=
          (mul_one _).symm
      _ ≤ (wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ))) *
            ((4 : ℝ) ^ D * (((2 * m).factorial : ℝ) / P_D)) :=
          mul_le_mul_of_nonneg_left hA_ge hW_nn
  have hw_nn : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  have hdivK : K⁻¹ * (E * R ^ D * ((1 / 2) * Ψ 0) * (w ⬝ᵥ w)) ≤
      w ⬝ᵥ gaussianGramMatrix β x *ᵥ w := by
    have h := mul_le_mul_of_nonneg_left hK_lb (inv_nonneg.mpr hK.le)
    rw [← mul_assoc K⁻¹ K, inv_mul_cancel₀ hK.ne', one_mul] at h
    exact h
  calc (wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) * E) *
          (w ⬝ᵥ w)
      ≤ (K⁻¹ * (R ^ D * ((1 / 2) * Ψ 0)) * E) * (w ⬝ᵥ w) := by gcongr
    _ = K⁻¹ * (E * R ^ D * ((1 / 2) * Ψ 0) * (w ⬝ᵥ w)) := by ring
    _ ≤ w ⬝ᵥ gaussianGramMatrix β x *ᵥ w := hdivK

/-- **Wendland's Gaussian Minimum-Eigenvalue Lower Bound** (Wendland, *Scattered Data
Approximation*, Cambridge University Press, 2004, Chapter 12, Theorem 12.3 & Corollary 12.4,
pp. 200–201): for $D \ge 1$, any finite nonempty $\delta$-separated node family
$x : \iota \to \mathbb{R}^D$ ($\delta > 0$, $\|x_i - x_j\| \ge \delta$ for $i \ne j$), and any
shape parameter $\beta > 0$, the smallest eigenvalue of the Gaussian Gram matrix
$G_\beta(X)_{i,j} = \exp(-\beta \|x_i - x_j\|^2)$ satisfies
$$\lambda_{\min}(G_\beta(X)) \ge C_D \, 2^D \, (2\beta)^{-D/2} \, \delta^{-D}
  \exp\!\left(-\frac{4 M_D^2}{\delta^2 \beta}\right).$$ -/
theorem wendland_gaussian_minEigenvalue_bound
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (x : ι → EuclideanSpace ℝ (Fin D))
    (hsep : ∀ i j : ι, i ≠ j → δ ≤ ‖x i - x j‖) :
    wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) *
        Real.exp (-4 * (wendlandGaussianM D) ^ 2 / (δ ^ 2 * β)) ≤
      (isHermitian_gaussianGramMatrix β x).minEigenvalue := by
  let hA := isHermitian_gaussianGramMatrix β x
  obtain ⟨i₀, hi₀⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ ι := hA.eigenvectorBasis i₀
  let w : ι → ℝ := v.ofLp
  have hw_dot : w ⬝ᵥ w = 1 := by
    have hnorm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i₀
    have hsq : ‖v‖ ^ 2 = w ⬝ᵥ w := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, w, Real.norm_eq_abs, sq]
    rw [← hsq, hnorm, one_pow]
  have hw_eig : gaussianGramMatrix β x *ᵥ w = hA.eigenvalues i₀ • w :=
    hA.mulVec_eigenvectorBasis i₀
  have hquad := wendland_gaussian_quadratic_lower_bound hD hδ hβ x hsep w
  rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_dot, mul_one, mul_one, hi₀] at hquad
  exact hquad

end WendlandTheorem

/-! ### 4. Single-Node Specialization and Sharpness Witnesses -/

section BaseCaseAndSharpness

/-- **Single-node (`Unique ι`) specialization**: for any $D \ge 1$, any unique index type $\iota$,
any $\delta > 0$, any $\beta > 0$, and any single node $x : \iota \to \mathbb{R}^D$, Wendland's
lower bound holds automatically since node separation is vacuous. -/
theorem wendland_gaussian_minEigenvalue_bound_of_unique
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (x : ι → EuclideanSpace ℝ (Fin D)) :
    wendlandGaussianC D * (2 : ℝ) ^ D * (2 * β) ^ (-(D : ℝ) / 2) * δ ^ (-(D : ℝ)) *
        Real.exp (-4 * (wendlandGaussianM D) ^ 2 / (δ ^ 2 * β)) ≤
      (isHermitian_gaussianGramMatrix β x).minEigenvalue :=
  wendland_gaussian_minEigenvalue_bound hD hδ hβ x fun i j hij ↦ (hij (Subsingleton.elim i j)).elim

/-- **Hypothesis sharpness for node separation**: on $\mathbb{R}^1$ ($D = 1$) with colliding nodes
$x_0 = x_1 = 0$, the Gaussian Gram matrix at $\beta = 1$ has minimum eigenvalue $\le 0$, whereas
Wendland's lower bound at $\delta = 1, \beta = 1$ is strictly positive. -/
theorem exists_not_wendland_bound_of_not_separated :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (isHermitian_gaussianGramMatrix 1 x).minEigenvalue ≤ 0 ∧
      0 < wendlandGaussianC 1 * (2 : ℝ) ^ 1 * (2 * (1 : ℝ)) ^ (-(1 : ℝ) / 2) *
        (1 : ℝ) ^ (-(1 : ℝ)) * Real.exp (-4 * (wendlandGaussianM 1) ^ 2 / ((1 : ℝ) ^ 2 * 1)) := by
  intro x
  refine ⟨?_, ?_⟩
  · let w : Fin 2 → ℝ := ![1, -1]
    have hquad := (isHermitian_gaussianGramMatrix 1 x).minEigenvalue_mul_dotProduct_le w
    have hw_dot : w ⬝ᵥ w = 2 := by
      simp only [w, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hquad_zero : w ⬝ᵥ gaussianGramMatrix 1 x *ᵥ w = 0 := by
      simp [w, x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, gaussianGramMatrix_apply]
    rw [hw_dot, hquad_zero] at hquad
    linarith
  · have hC : 0 < wendlandGaussianC 1 := wendlandGaussianC_pos 1
    have h2b : 0 < (2 * (1 : ℝ)) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hδ : 0 < (1 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_pos_of_pos zero_lt_one _
    positivity

/-- **Hypothesis sharpness for shape-parameter positivity**: for any $\beta \le 0$, there exists a
$1$-separated pair of nodes in $\mathbb{R}^1$ whose Gaussian Gram matrix fails `Matrix.PosDef`. -/
theorem exists_not_posDef_gaussianGramMatrix_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ i j : Fin 2, i ≠ j → (1 : ℝ) ≤ ‖x i - x j‖) ∧
        ¬ (gaussianGramMatrix β x).PosDef := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, WithLp.toLp 2 ![1]]
  have hnorm01 : ‖x 0 - x 1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [x]
  have hnorm10 : ‖x 1 - x 0‖ = 1 := by
    rw [norm_sub_rev, hnorm01]
  refine ⟨x, ?_, fun hpd ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [hnorm01]
    · simp [hnorm10]
    · exact (hij rfl).elim
  · let w : Fin 2 → ℝ := ![1, -1]
    have hw : w ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [w] at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hw
    have hquad : star w ⬝ᵥ gaussianGramMatrix β x *ᵥ w = 2 * (1 - Real.exp (-β)) := by
      simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two, gaussianGramMatrix_apply,
        gaussianKernel_def, hnorm01, hnorm10]
      ring
    have hexp : 1 ≤ Real.exp (-β) := Real.one_le_exp (neg_nonneg.mpr hβ)
    linarith

end BaseCaseAndSharpness

end RadialBasis
