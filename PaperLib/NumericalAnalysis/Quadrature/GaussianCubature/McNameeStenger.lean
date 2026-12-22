module

public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.Basic

import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# McNamee–Stenger Fifth-Degree Fully Symmetric Gaussian Cubature Rule

This module constructs and verifies the $(2 n^2 + 1)$-point fifth-degree fully symmetric cubature
rule of McNamee and Stenger (1967, Section 4.1) for centered isotropic Gaussian measures
$\gamma_{n, \sigma} = \mathcal{N}(0, \sigma^2 I_n)$ on $\mathbb{R}^n$:

1. **Node index type and cardinality**: `PaperLib.Quadrature.McNameeStengerIdx` and
   `PaperLib.Quadrature.card_mcNameeStengerIdx`, establishing that the rule uses $2 n^2 + 1$
   nodes: the origin $0$, $2 n$ axial nodes $\pm \delta e_i$, and $2 n (n - 1)$ diagonal nodes
   $\delta (\pm e_i \pm e_j)$ ($j < i$).
2. **Step radius, weights, and moment-ratio identities**: `PaperLib.Quadrature.mcNameeStengerDelta`,
   `PaperLib.Quadrature.mcNameeStengerWeight0`, `PaperLib.Quadrature.mcNameeStengerWeight1`,
   `PaperLib.Quadrature.mcNameeStengerWeight2`, and their moment-ratio characterizations
   `PaperLib.Quadrature.mcNameeStengerWeight0_eq_moments`,
   `PaperLib.Quadrature.mcNameeStengerWeight1_eq_moments`,
   `PaperLib.Quadrature.mcNameeStengerWeight2_eq_moments`, and
   `PaperLib.Quadrature.mcNameeStengerDelta_eq_moments` in terms of $I_0 = 1$, $I_2 = \sigma^2$,
   $I_4 = 3 \sigma^4$, and $I_{22} = \sigma^4$.
3. **Cubature rule, symmetry, degree-`5` exactness, and degree-`6` sharpness**:
   `PaperLib.Quadrature.mcNameeStengerRule`, `PaperLib.Quadrature.sum_mcNameeStengerRule_weights`,
   `PaperLib.Quadrature.isCentrallySymmetric_mcNameeStengerRule`,
   `PaperLib.Quadrature.isExactOfDegree_mcNameeStengerRule` (proved via
   `PaperLib.Quadrature.CubatureRule.isExactOfDegree_five_of_symmetric_moments`), and the
   sharpness witness `PaperLib.Quadrature.not_isExactOfDegree_six_mcNameeStengerRule` on
   $P(x) = x_0^6$.

## Main definitions

* `PaperLib.Quadrature.McNameeStengerIdx`: index type of the $(2 n^2 + 1)$-point rule.
* `PaperLib.Quadrature.mcNameeStengerDelta`, `PaperLib.Quadrature.mcNameeStengerWeight0`,
  `PaperLib.Quadrature.mcNameeStengerWeight1`, `PaperLib.Quadrature.mcNameeStengerWeight2`:
  step radius and center, axial, and diagonal weights.
* `PaperLib.Quadrature.mcNameeStengerRule`: the $(2 n^2 + 1)$-point McNamee–Stenger fifth-degree
  fully symmetric Gaussian cubature rule.

## Main results

* `PaperLib.Quadrature.card_mcNameeStengerIdx`: node count equals $2 n^2 + 1$.
* `PaperLib.Quadrature.mcNameeStengerWeight0_eq_moments`,
  `PaperLib.Quadrature.mcNameeStengerWeight1_eq_moments`,
  `PaperLib.Quadrature.mcNameeStengerWeight2_eq_moments`,
  `PaperLib.Quadrature.mcNameeStengerDelta_eq_moments`: moment-ratio characterizations.
* `PaperLib.Quadrature.sum_mcNameeStengerRule_weights`,
  `PaperLib.Quadrature.isCentrallySymmetric_mcNameeStengerRule`,
  `PaperLib.Quadrature.isExactOfDegree_mcNameeStengerRule`: weight normalization, central
  symmetry, and exact degree-$5$ integration against $\mathcal{N}(0, \sigma^2 I_n)$.
* `PaperLib.Quadrature.not_isExactOfDegree_six_mcNameeStengerRule`: degree-$6$ sharpness witness.

## References

* J. McNamee and F. Stenger, *Construction of fully symmetric numerical integration formulas*,
  Numer. Math. **10** (1967), 327–344, DOI `10.1007/bf02162032`.
* A. H. Stroud and D. Secrest, *Gaussian Quadrature Formulas*, Prentice-Hall, 1966.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984,
  DOI `10.1016/c2013-0-10566-1`.
* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, Cambridge University
  Press, 2014, DOI `10.1017/cbo9781107786134`.
* Martin Bubel, Jochen Schmid, Maximilian Carmesin, Volodymyr Kozachynskyi, Erik Esche, et al.,
  *Cubature-based uncertainty estimation for nonlinear regression models*, arXiv:2409.08756
  (2024) (source licensed under CC BY 4.0).

## Tags

Gaussian cubature, McNamee-Stenger rule, fully symmetric cubature, numerical integration
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder InnerProductSpace Nat

namespace PaperLib.Quadrature

/-! ### 1. Node Index Type and Combinatorial Pair-Sum Identities -/

/-- Index type of the $(2 n^2 + 1)$-point McNamee–Stenger fifth-degree cubature rule on
$\mathbb{R}^n$:
* `none` indexes the center node $0$,
* `some (Sum.inl (i, b))` indexes the $2 n$ axial nodes $\pm \delta e_i$, and
* `some (Sum.inr (p, b₁, b₂))` indexes the $2 n (n - 1)$ diagonal nodes
  $\delta (\pm e_{p_1} \pm e_{p_2})$ with $p_2 < p_1$. -/
abbrev McNameeStengerIdx (n : ℕ) : Type :=
  Option ((Fin n × Bool) ⊕ ({ p : Fin n × Fin n // p.2 < p.1 } × Bool × Bool))

private def pairSwapEquiv (n : ℕ) :
    { p : Fin n × Fin n // p.2 < p.1 } ≃ { p : Fin n × Fin n // p.1 < p.2 } where
  toFun p := ⟨(p.val.2, p.val.1), p.property⟩
  invFun p := ⟨(p.val.2, p.val.1), p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pairPartitionEquiv (n : ℕ) :
    Fin n × Fin n ≃
      ({ p : Fin n × Fin n // p.2 < p.1 } ⊕ { p : Fin n × Fin n // p.1 < p.2 }) ⊕ Fin n where
  toFun p :=
    if hlt : p.2 < p.1 then Sum.inl (Sum.inl ⟨p, hlt⟩)
    else if hgt : p.1 < p.2 then Sum.inl (Sum.inr ⟨p, hgt⟩)
    else Sum.inr p.1
  invFun
    | Sum.inl (Sum.inl p) => p.val
    | Sum.inl (Sum.inr p) => p.val
    | Sum.inr i => (i, i)
  left_inv p := by
    dsimp only
    split_ifs with hlt hgt
    · rfl
    · rfl
    · ext
      · rfl
      · exact le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
  right_inv x := by
    rcases x with (⟨p, hlt⟩ | ⟨p, hgt⟩) | i
    · simp [hlt]
    · have hnot : ¬ p.2 < p.1 := not_lt.mpr hgt.le
      simp [hnot, hgt]
    · simp

private lemma two_mul_card_lt_add (n : ℕ) :
    2 * Fintype.card { p : Fin n × Fin n // p.2 < p.1 } + n = n * n := by
  have hcard := Fintype.card_congr (pairPartitionEquiv n)
  have hswap := Fintype.card_congr (pairSwapEquiv n)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hcard
  omega

/-- Cardinality of `PaperLib.Quadrature.McNameeStengerIdx n` is $2 n^2 + 1$. -/
theorem card_mcNameeStengerIdx (n : ℕ) :
    Fintype.card (McNameeStengerIdx n) = 2 * n ^ 2 + 1 := by
  simp only [McNameeStengerIdx, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  have hlt := two_mul_card_lt_add n
  nlinarith

private lemma sum_lt_pair_add (n : ℕ) (f : Fin n → ℝ) :
    ∑ p : { p : Fin n × Fin n // p.2 < p.1 }, (f p.val.1 + f p.val.2) =
      ((n : ℝ) - 1) * ∑ i : Fin n, f i := by
  have hpart := Fintype.sum_equiv (pairPartitionEquiv n) (fun p : Fin n × Fin n ↦ f p.1)
    (fun x ↦ match x with
      | Sum.inl (Sum.inl p) => f p.val.1
      | Sum.inl (Sum.inr p) => f p.val.1
      | Sum.inr i => f i)
    (fun p ↦ by
      dsimp only [pairPartitionEquiv, Equiv.coe_fn_mk]
      split_ifs <;> rfl)
  simp only [Fintype.sum_sum_type] at hpart
  have hswap : ∑ p : { p : Fin n × Fin n // p.1 < p.2 }, f p.val.1 =
      ∑ p : { p : Fin n × Fin n // p.2 < p.1 }, f p.val.2 :=
    (Fintype.sum_equiv (pairSwapEquiv n)
      (fun p : { p : Fin n × Fin n // p.2 < p.1 } ↦ f p.val.2)
      (fun p : { p : Fin n × Fin n // p.1 < p.2 } ↦ f p.val.1)
      (fun _ ↦ rfl)).symm
  have hprod : ∑ p : Fin n × Fin n, f p.1 = (n : ℝ) * ∑ i : Fin n, f i := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, mul_comm]
  rw [Finset.sum_add_distrib, ← hswap]
  linarith

private lemma two_mul_sum_lt_pair_mul (n : ℕ) (f : Fin n → ℝ) :
    2 * ∑ p : { p : Fin n × Fin n // p.2 < p.1 }, f p.val.1 * f p.val.2 =
      (∑ i : Fin n, f i) ^ 2 - ∑ i : Fin n, f i ^ 2 := by
  have hpart := Fintype.sum_equiv (pairPartitionEquiv n) (fun p : Fin n × Fin n ↦ f p.1 * f p.2)
    (fun x ↦ match x with
      | Sum.inl (Sum.inl p) => f p.val.1 * f p.val.2
      | Sum.inl (Sum.inr p) => f p.val.1 * f p.val.2
      | Sum.inr i => f i * f i)
    (fun p ↦ by
      dsimp only [pairPartitionEquiv, Equiv.coe_fn_mk]
      split_ifs with hlt hgt
      · rfl
      · rfl
      · dsimp only
        rw [le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)])
  simp only [Fintype.sum_sum_type] at hpart
  have hswap : ∑ p : { p : Fin n × Fin n // p.1 < p.2 }, f p.val.1 * f p.val.2 =
      ∑ p : { p : Fin n × Fin n // p.2 < p.1 }, f p.val.1 * f p.val.2 :=
    (Fintype.sum_equiv (pairSwapEquiv n)
      (fun p : { p : Fin n × Fin n // p.2 < p.1 } ↦ f p.val.1 * f p.val.2)
      (fun p : { p : Fin n × Fin n // p.1 < p.2 } ↦ f p.val.1 * f p.val.2)
      (fun _ ↦ mul_comm _ _)).symm
  have hprod : ∑ p : Fin n × Fin n, f p.1 * f p.2 = (∑ i : Fin n, f i) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hdiag : ∑ i : Fin n, f i * f i = ∑ i : Fin n, f i ^ 2 := by
    simp_rw [sq]
  linarith

/-! ### 2. Step Radius, Weights, and Moment-Ratio Identities -/

/-- Step radius $\delta = \sqrt{3}\,\sigma$ of the McNamee–Stenger fifth-degree cubature rule. -/
def mcNameeStengerDelta (σ : ℝ) : ℝ := √3 * σ

/-- Definitional unfolding of `PaperLib.Quadrature.mcNameeStengerDelta`. -/
theorem mcNameeStengerDelta_def (σ : ℝ) :
    mcNameeStengerDelta σ = √3 * σ := by
  rfl

/-- Center weight $w_0 = 1 - \frac{n (7 - n)}{18}$ of the McNamee–Stenger fifth-degree cubature
rule. -/
def mcNameeStengerWeight0 (n : ℕ) : ℝ := 1 - (n : ℝ) * (7 - (n : ℝ)) / 18

/-- Definitional unfolding of `PaperLib.Quadrature.mcNameeStengerWeight0`. -/
theorem mcNameeStengerWeight0_def (n : ℕ) :
    mcNameeStengerWeight0 n = 1 - (n : ℝ) * (7 - (n : ℝ)) / 18 := by
  rfl

/-- Axial weight $w_1 = \frac{4 - n}{18}$ of the McNamee–Stenger fifth-degree cubature rule. -/
def mcNameeStengerWeight1 (n : ℕ) : ℝ := (4 - (n : ℝ)) / 18

/-- Definitional unfolding of `PaperLib.Quadrature.mcNameeStengerWeight1`. -/
theorem mcNameeStengerWeight1_def (n : ℕ) :
    mcNameeStengerWeight1 n = (4 - (n : ℝ)) / 18 := by
  rfl

/-- Diagonal weight $w_2 = \frac{1}{36}$ of the McNamee–Stenger fifth-degree cubature rule. -/
def mcNameeStengerWeight2 : ℝ := 1 / 36

/-- Definitional unfolding of `PaperLib.Quadrature.mcNameeStengerWeight2`. -/
theorem mcNameeStengerWeight2_def :
    mcNameeStengerWeight2 = 1 / 36 := by
  rfl

/-- Moment-ratio formula for `PaperLib.Quadrature.mcNameeStengerWeight0` in terms of $I_0 = 1$,
$I_2 = \sigma^2$, $I_4 = 3 \sigma^4$, and $I_{22} = \sigma^4$ when $\sigma \neq 0$. -/
theorem mcNameeStengerWeight0_eq_moments (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    let I0 : ℝ := 1
    let I2 : ℝ := σ ^ 2
    let I4 : ℝ := 3 * σ ^ 4
    let I22 : ℝ := σ ^ 4
    mcNameeStengerWeight0 n =
      I0 - (n : ℝ) * I2 ^ 2 * (2 * I4 - ((n : ℝ) - 1) * I22) / (2 * I4 ^ 2) := by
  dsimp only
  rw [mcNameeStengerWeight0_def]
  field_simp
  ring

/-- Moment-ratio formula for `PaperLib.Quadrature.mcNameeStengerWeight1` in terms of
$I_2 = \sigma^2$, $I_4 = 3 \sigma^4$, and $I_{22} = \sigma^4$ when $\sigma \neq 0$. -/
theorem mcNameeStengerWeight1_eq_moments (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    let I2 : ℝ := σ ^ 2
    let I4 : ℝ := 3 * σ ^ 4
    let I22 : ℝ := σ ^ 4
    mcNameeStengerWeight1 n =
      I2 ^ 2 * (I4 - ((n : ℝ) - 1) * I22) / (2 * I4 ^ 2) := by
  dsimp only
  rw [mcNameeStengerWeight1_def]
  field_simp
  ring

/-- Moment-ratio formula for `PaperLib.Quadrature.mcNameeStengerWeight2` in terms of
$I_2 = \sigma^2$, $I_4 = 3 \sigma^4$, and $I_{22} = \sigma^4$ when $\sigma \neq 0$. -/
theorem mcNameeStengerWeight2_eq_moments {σ : ℝ} (hσ : σ ≠ 0) :
    let I2 : ℝ := σ ^ 2
    let I4 : ℝ := 3 * σ ^ 4
    let I22 : ℝ := σ ^ 4
    mcNameeStengerWeight2 = I2 ^ 2 * I22 / (4 * I4 ^ 2) := by
  dsimp only
  rw [mcNameeStengerWeight2_def]
  field_simp
  ring

/-- Moment-ratio formula $\sqrt{I_4 / I_2} = \delta$ for `PaperLib.Quadrature.mcNameeStengerDelta`
when $\sigma > 0$. -/
theorem mcNameeStengerDelta_eq_moments {σ : ℝ} (hσ : 0 < σ) :
    let I2 : ℝ := σ ^ 2
    let I4 : ℝ := 3 * σ ^ 4
    √(I4 / I2) = mcNameeStengerDelta σ := by
  dsimp only
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hdiv : 3 * σ ^ 4 / σ ^ 2 = 3 * σ ^ 2 := by
    field_simp [hσ2]
  rw [hdiv, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le, mcNameeStengerDelta_def]

/-! ### 3. McNamee–Stenger Cubature Rule, Exactness, and Sharpness -/

/-- The $(2 n^2 + 1)$-point McNamee–Stenger fifth-degree fully symmetric cubature rule on
$\mathbb{R}^n$ with scale parameter $\sigma$. -/
def mcNameeStengerRule (n : ℕ) (σ : ℝ) : CubatureRule (Fin n) (McNameeStengerIdx n) where
  nodes
    | none => 0
    | some (Sum.inl (i, b)) =>
        (if b then 1 else -1) • (mcNameeStengerDelta σ • EuclideanSpace.single i 1)
    | some (Sum.inr (p, b₁, b₂)) =>
        mcNameeStengerDelta σ •
          ((if b₁ then 1 else -1) • EuclideanSpace.single p.val.1 1 +
           (if b₂ then 1 else -1) • EuclideanSpace.single p.val.2 1)
  weights
    | none => mcNameeStengerWeight0 n
    | some (Sum.inl _) => mcNameeStengerWeight1 n
    | some (Sum.inr _) => mcNameeStengerWeight2

/-- Definitional unfolding of `PaperLib.Quadrature.mcNameeStengerRule`. -/
theorem mcNameeStengerRule_def (n : ℕ) (σ : ℝ) :
    mcNameeStengerRule n σ =
      { nodes := fun
          | none => 0
          | some (Sum.inl (i, b)) =>
              (if b then 1 else -1) • (mcNameeStengerDelta σ • EuclideanSpace.single i 1)
          | some (Sum.inr (p, b₁, b₂)) =>
              mcNameeStengerDelta σ •
                ((if b₁ then 1 else -1) • EuclideanSpace.single p.val.1 1 +
                 (if b₂ then 1 else -1) • EuclideanSpace.single p.val.2 1)
        weights := fun
          | none => mcNameeStengerWeight0 n
          | some (Sum.inl _) => mcNameeStengerWeight1 n
          | some (Sum.inr _) => mcNameeStengerWeight2 } := by
  rfl

/-- The center node of `PaperLib.Quadrature.mcNameeStengerRule` is $0$. -/
@[simp]
theorem mcNameeStengerRule_nodes_none (n : ℕ) (σ : ℝ) :
    (mcNameeStengerRule n σ).nodes none = 0 := by
  rfl

/-- Axial nodes of `PaperLib.Quadrature.mcNameeStengerRule` are $\pm \delta e_i$. -/
@[simp]
theorem mcNameeStengerRule_nodes_inl (n : ℕ) (σ : ℝ) (i : Fin n) (b : Bool) :
    (mcNameeStengerRule n σ).nodes (some (Sum.inl (i, b))) =
      (if b then 1 else -1) • (mcNameeStengerDelta σ • EuclideanSpace.single i 1) := by
  rfl

/-- Diagonal nodes of `PaperLib.Quadrature.mcNameeStengerRule` are
$\delta (\pm e_{p_1} \pm e_{p_2})$. -/
@[simp]
theorem mcNameeStengerRule_nodes_inr (n : ℕ) (σ : ℝ)
    (p : { p : Fin n × Fin n // p.2 < p.1 }) (b₁ b₂ : Bool) :
    (mcNameeStengerRule n σ).nodes (some (Sum.inr (p, b₁, b₂))) =
      mcNameeStengerDelta σ •
        ((if b₁ then 1 else -1) • EuclideanSpace.single p.val.1 1 +
         (if b₂ then 1 else -1) • EuclideanSpace.single p.val.2 1) := by
  rfl

/-- The center weight of `PaperLib.Quadrature.mcNameeStengerRule` is `mcNameeStengerWeight0 n`. -/
@[simp]
theorem mcNameeStengerRule_weights_none (n : ℕ) (σ : ℝ) :
    (mcNameeStengerRule n σ).weights none = mcNameeStengerWeight0 n := by
  rfl

/-- Each axial weight of `PaperLib.Quadrature.mcNameeStengerRule` is `mcNameeStengerWeight1 n`. -/
@[simp]
theorem mcNameeStengerRule_weights_inl (n : ℕ) (σ : ℝ) (i : Fin n) (b : Bool) :
    (mcNameeStengerRule n σ).weights (some (Sum.inl (i, b))) = mcNameeStengerWeight1 n := by
  rfl

/-- Each diagonal weight of `PaperLib.Quadrature.mcNameeStengerRule` is
`mcNameeStengerWeight2`. -/
@[simp]
theorem mcNameeStengerRule_weights_inr (n : ℕ) (σ : ℝ)
    (p : { p : Fin n × Fin n // p.2 < p.1 }) (b₁ b₂ : Bool) :
    (mcNameeStengerRule n σ).weights (some (Sum.inr (p, b₁, b₂))) = mcNameeStengerWeight2 := by
  rfl

/-- The weights of `PaperLib.Quadrature.mcNameeStengerRule` sum to $1$ for every $n \in \mathbb{N}$
and $\sigma \in \mathbb{R}$. -/
theorem sum_mcNameeStengerRule_weights (n : ℕ) (σ : ℝ) :
    ∑ m : McNameeStengerIdx n, (mcNameeStengerRule n σ).weights m = 1 := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [mcNameeStengerRule_weights_none, mcNameeStengerRule_weights_inl,
    mcNameeStengerRule_weights_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mcNameeStengerWeight0_def, mcNameeStengerWeight1_def,
    mcNameeStengerWeight2_def]
  have hlt : 2 * (Fintype.card { p : Fin n × Fin n // p.2 < p.1 } : ℝ) + (n : ℝ) =
      (n : ℝ) * (n : ℝ) := by
    exact_mod_cast two_mul_card_lt_add n
  linarith

/-- `PaperLib.Quadrature.mcNameeStengerRule` is centrally symmetric for all $n \in \mathbb{N}$ and
$\sigma \in \mathbb{R}$. -/
theorem isCentrallySymmetric_mcNameeStengerRule (n : ℕ) (σ : ℝ) :
    (mcNameeStengerRule n σ).IsCentrallySymmetric := by
  let negIdx : McNameeStengerIdx n ≃ McNameeStengerIdx n :=
    { toFun
        | none => none
        | some (Sum.inl (i, b)) => some (Sum.inl (i, !b))
        | some (Sum.inr (p, b₁, b₂)) => some (Sum.inr (p, !b₁, !b₂))
      invFun
        | none => none
        | some (Sum.inl (i, b)) => some (Sum.inl (i, !b))
        | some (Sum.inr (p, b₁, b₂)) => some (Sum.inr (p, !b₁, !b₂))
      left_inv := fun m ↦ by
        rcases m with _ | (⟨i, b⟩ | ⟨p, b₁, b₂⟩)
        · rfl
        · cases b <;> rfl
        · cases b₁ <;> cases b₂ <;> rfl
      right_inv := fun m ↦ by
        rcases m with _ | (⟨i, b⟩ | ⟨p, b₁, b₂⟩)
        · rfl
        · cases b <;> rfl
        · cases b₁ <;> cases b₂ <;> rfl }
  intro h
  simp only [CubatureRule.eval_apply]
  refine (Fintype.sum_equiv negIdx _ _ fun m ↦ ?_).symm
  rcases m with _ | (⟨i, b⟩ | ⟨p, b₁, b₂⟩)
  · simp [negIdx]
  · cases b <;> simp [negIdx]
  · cases b₁ <;> cases b₂ <;> simp [negIdx, smul_add, add_comm]

private lemma inner_mcNameeStenger_inl {n : ℕ} (σ : ℝ) (i : Fin n) (b : Bool)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪(mcNameeStengerRule n σ).nodes (some (Sum.inl (i, b))), u⟫_ℝ =
      (if b then 1 else -1) * mcNameeStengerDelta σ * u i := by
  cases b <;>
    simp [mcNameeStengerRule_nodes_inl, inner_smul_left, EuclideanSpace.inner_single_left]

private lemma inner_mcNameeStenger_inr {n : ℕ} (σ : ℝ)
    (p : { p : Fin n × Fin n // p.2 < p.1 }) (b₁ b₂ : Bool)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪(mcNameeStengerRule n σ).nodes (some (Sum.inr (p, b₁, b₂))), u⟫_ℝ =
      mcNameeStengerDelta σ *
        ((if b₁ then 1 else -1) * u p.val.1 + (if b₂ then 1 else -1) * u p.val.2) := by
  cases b₁ <;> cases b₂ <;>
    (simp [mcNameeStengerRule_nodes_inr, inner_smul_left, inner_add_left,
      EuclideanSpace.inner_single_left]; ring)

private lemma mcNameeStengerRule_eval_inner_sq (n : ℕ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (mcNameeStengerRule n σ).eval (fun x ↦ ⟪x, u⟫_ℝ ^ 2) = σ ^ 2 * ‖u‖ ^ 2 := by
  have h1 : ∀ i : Fin n,
      mcNameeStengerWeight1 n * ((1 : ℝ) * mcNameeStengerDelta σ * u i) ^ 2 +
        mcNameeStengerWeight1 n * ((-1 : ℝ) * mcNameeStengerDelta σ * u i) ^ 2 =
        (2 * mcNameeStengerWeight1 n * mcNameeStengerDelta σ ^ 2) * u i ^ 2 := fun _ ↦ by
    ring
  have h2 : ∀ p : { p : Fin n × Fin n // p.2 < p.1 },
      mcNameeStengerWeight2 *
          (mcNameeStengerDelta σ * ((1 : ℝ) * u p.val.1 + (1 : ℝ) * u p.val.2)) ^ 2 +
        mcNameeStengerWeight2 *
          (mcNameeStengerDelta σ * ((1 : ℝ) * u p.val.1 + (-1 : ℝ) * u p.val.2)) ^ 2 +
        (mcNameeStengerWeight2 *
            (mcNameeStengerDelta σ * ((-1 : ℝ) * u p.val.1 + (1 : ℝ) * u p.val.2)) ^ 2 +
          mcNameeStengerWeight2 *
            (mcNameeStengerDelta σ * ((-1 : ℝ) * u p.val.1 + (-1 : ℝ) * u p.val.2)) ^ 2) =
        (4 * mcNameeStengerWeight2 * mcNameeStengerDelta σ ^ 2) *
          (u p.val.1 ^ 2 + u p.val.2 ^ 2) := fun _ ↦ by
    ring
  rw [CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [mcNameeStengerRule_nodes_none, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, mcNameeStengerRule_weights_inl,
    mcNameeStengerRule_weights_inr, inner_mcNameeStenger_inl, inner_mcNameeStenger_inr,
    ↓reduceIte, Bool.false_eq_true, h1, h2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_lt_pair_add n (fun i ↦ u i ^ 2),
    ← EuclideanSpace.real_norm_sq_eq, mcNameeStengerWeight1_def, mcNameeStengerWeight2_def,
    mcNameeStengerDelta_def, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

private lemma mcNameeStengerRule_eval_inner_pow_four (n : ℕ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (mcNameeStengerRule n σ).eval (fun x ↦ ⟪x, u⟫_ℝ ^ 4) = 3 * σ ^ 4 * ‖u‖ ^ 4 := by
  have h1 : ∀ i : Fin n,
      mcNameeStengerWeight1 n * ((1 : ℝ) * mcNameeStengerDelta σ * u i) ^ 4 +
        mcNameeStengerWeight1 n * ((-1 : ℝ) * mcNameeStengerDelta σ * u i) ^ 4 =
        (2 * mcNameeStengerWeight1 n * mcNameeStengerDelta σ ^ 4) * u i ^ 4 := fun _ ↦ by
    ring
  have h2 : ∀ p : { p : Fin n × Fin n // p.2 < p.1 },
      mcNameeStengerWeight2 *
          (mcNameeStengerDelta σ * ((1 : ℝ) * u p.val.1 + (1 : ℝ) * u p.val.2)) ^ 4 +
        mcNameeStengerWeight2 *
          (mcNameeStengerDelta σ * ((1 : ℝ) * u p.val.1 + (-1 : ℝ) * u p.val.2)) ^ 4 +
        (mcNameeStengerWeight2 *
            (mcNameeStengerDelta σ * ((-1 : ℝ) * u p.val.1 + (1 : ℝ) * u p.val.2)) ^ 4 +
          mcNameeStengerWeight2 *
            (mcNameeStengerDelta σ * ((-1 : ℝ) * u p.val.1 + (-1 : ℝ) * u p.val.2)) ^ 4) =
        (4 * mcNameeStengerWeight2 * mcNameeStengerDelta σ ^ 4) *
          ((u p.val.1 ^ 4 + u p.val.2 ^ 4) + 3 * (2 * (u p.val.1 ^ 2 * u p.val.2 ^ 2))) :=
            fun _ ↦ by
    ring
  rw [CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [mcNameeStengerRule_nodes_none, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, mcNameeStengerRule_weights_inl,
    mcNameeStengerRule_weights_inr, inner_mcNameeStenger_inl, inner_mcNameeStenger_inr,
    ↓reduceIte, Bool.false_eq_true, h1, h2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_lt_pair_add n (fun i ↦ u.ofLp i ^ 4),
    two_mul_sum_lt_pair_mul n (fun i ↦ u.ofLp i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
  have hdelta4 : mcNameeStengerDelta σ ^ 4 = 9 * σ ^ 4 := by
    rw [mcNameeStengerDelta_def, mul_pow, show (√3 : ℝ) ^ 4 = (√3 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    ring
  have hnorm4 : (‖u‖ ^ 2) ^ 2 = ‖u‖ ^ 4 := by ring
  rw [mcNameeStengerWeight1_def, mcNameeStengerWeight2_def, hdelta4, hnorm4]
  simp only [← pow_mul]
  ring

/-- The $(2 n^2 + 1)$-point McNamee–Stenger cubature rule is exact of degree $5$ against
$\mathcal{N}(0, \sigma^2 I_n)$ for all $n \in \mathbb{N}$ and $\sigma \in \mathbb{R}$. -/
theorem isExactOfDegree_mcNameeStengerRule (n : ℕ) (σ : ℝ) :
    (mcNameeStengerRule n σ).IsExactOfDegree (isotropicGaussianMeasure (Fin n) σ) 5 :=
  (mcNameeStengerRule n σ).isExactOfDegree_five_of_symmetric_moments σ
    (isCentrallySymmetric_mcNameeStengerRule n σ)
    (sum_mcNameeStengerRule_weights n σ)
    (mcNameeStengerRule_eval_inner_sq n σ)
    (mcNameeStengerRule_eval_inner_pow_four n σ)

/-- Degree-$6$ sharpness witness: for $n = 1$ and $\sigma = 1$, the McNamee–Stenger cubature rule
fails degree-$6$ exactness on $P(x) = x_0^6$, where the cubature rule evaluates to $9$ while the
standard Gaussian sixth moment equals $15$. -/
theorem not_isExactOfDegree_six_mcNameeStengerRule :
    ¬ (mcNameeStengerRule 1 1).IsExactOfDegree (isotropicGaussianMeasure (Fin 1) 1) 6 := by
  intro hexact
  let P : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 6
  have hPdeg : P.totalDegree ≤ 6 :=
    (MvPolynomial.totalDegree_pow _ 6).trans (by simp)
  have heq := hexact P hPdeg
  have hQ9 : (mcNameeStengerRule 1 1).eval (fun x ↦ MvPolynomial.eval (fun k ↦ x k) P) = 9 := by
    rw [CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_sum_type,
      Fintype.sum_prod_type (f := fun x : { p : Fin 1 × Fin 1 // p.2 < p.1 } × Bool × Bool ↦ _),
      Finset.sum_eq_zero (fun (p : { p : Fin 1 × Fin 1 // p.2 < p.1 }) _ ↦
        absurd (Subsingleton.elim p.val.1 0 ▸ p.property) (Fin.not_lt_zero _)),
      add_zero, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    simp only [P, map_pow, MvPolynomial.eval_X, mcNameeStengerRule_weights_none,
      mcNameeStengerRule_nodes_none, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, mcNameeStengerRule_weights_inl,
      mcNameeStengerRule_nodes_inl, Fin.sum_univ_one, PiLp.smul_apply, ↓reduceIte, smul_eq_mul,
      Bool.false_eq_true]
    have hdelta6 : mcNameeStengerDelta 1 ^ 6 = 27 := by
      rw [mcNameeStengerDelta_def, mul_one, show (√3 : ℝ) ^ 6 = (√3 ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [mcNameeStengerWeight1_def]
    norm_num [even_two, Even.neg_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hdelta6]
    have hneg6 : (-mcNameeStengerDelta 1) ^ 6 = mcNameeStengerDelta 1 ^ 6 := by ring
    linarith [hneg6]
  have hI15 : (∫ x : EuclideanSpace ℝ (Fin 1),
      MvPolynomial.eval (fun k ↦ x k) P ∂(isotropicGaussianMeasure (Fin 1) 1)) = 15 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap e0
    have hmean : (isotropicGaussianMeasure (Fin 1) 1)[id] = 0 := by
      rw [isotropicGaussianMeasure_def]
      exact integral_id_multivariateGaussian'
    have hL : ∀ x : EuclideanSpace ℝ (Fin 1),
        L (x - (isotropicGaussianMeasure (Fin 1) 1)[id]) = x 0 := by
      intro x
      rw [hmean, sub_zero]
      simp [L, e0, EuclideanSpace.inner_single_left]
    have hgauss := IsGaussian.integral_pow_two_mul_sub_dual (isotropicGaussianMeasure (Fin 1) 1) L 3
    have hcov : covarianceBilinDual (isotropicGaussianMeasure (Fin 1) 1)
        (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 1)) e0)
        (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 1)) e0) = 1 := by
      rw [← covarianceBilin_eq_covarianceBilinDual, isotropicGaussianMeasure_def,
        covarianceBilin_multivariateGaussian (isotropicCov_posSemidef (Fin 1) 1),
        isotropicCov_def]
      simp [e0, dotProduct]
    change (∫ x : EuclideanSpace ℝ (Fin 1),
        (L (x - (isotropicGaussianMeasure (Fin 1) 1)[id])) ^ (2 * 3)
          ∂(isotropicGaussianMeasure (Fin 1) 1)) =
      (covarianceBilinDual (isotropicGaussianMeasure (Fin 1) 1)
        (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 1)) e0)
        (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 1)) e0)) ^ 3 * (2 * 3 - 1 : ℕ)‼
      at hgauss
    simp only [hL, hcov] at hgauss
    have hfn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ MvPolynomial.eval (fun k ↦ x k) P) =
        fun x ↦ x 0 ^ (2 * 3) := by
      ext x
      simp [P]
    rw [hfn, hgauss]
    norm_num [Nat.doubleFactorial]
  linarith

end PaperLib.Quadrature

end
