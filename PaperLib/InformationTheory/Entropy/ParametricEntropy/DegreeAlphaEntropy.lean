module

public import PaperLib.InformationTheory.Entropy.ParametricEntropy.Domains
public import PaperLib.InformationTheory.Entropy.ParametricEntropy.FundamentalEquation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Havrda–Charvát–Daróczy Entropy of Degree $\alpha$, $\alpha$-Recursivity, and $3$-Semi-Symmetry

This module develops under standard Lean axioms the multi-outcome entropy layer built over the
open probability simplices $\Gamma^\circ_n$ (`PaperLib.InformationTheory.openProbSimplex`): the
bit-normalized Havrda–Charvát–Daróczy–Tsallis entropy of degree $\alpha$
$$H^\alpha_n(p) = (2^{1 - \alpha} - 1)^{-1}\left(\sum_{i=1}^n p_i^\alpha - 1\right)
  \quad (\alpha \ne 1), \qquad
  H^1_n(p) = -(\log 2)^{-1} \sum_{i=1}^n p_i \log p_i,$$
the first-coordinate skew term $p_1^\alpha - 1$, the two-parameter model family
$I_n^{(a,b,\alpha)}(p) = a H^\alpha_n(p) + b(p_1^\alpha - 1)$, $\alpha$-recursivity,
$3$-semi-symmetry, $2$-symmetry, and the complete algebraic characterization of $\alpha$-recursive,
$3$-semi-symmetric information measures for all $\alpha \in \mathbb{R} \setminus \{0, 1\}$.

## Main definitions

- `PaperLib.InformationTheory.degreeAlphaEntropy`.
- `PaperLib.InformationTheory.firstCoordPowerDefect`.
- `PaperLib.InformationTheory.parametricEntropyModel`.
- `PaperLib.InformationTheory.IsAlphaRecursive`.
- `PaperLib.InformationTheory.IsThreeSemiSymmetric`.
- `PaperLib.InformationTheory.IsTwoSymmetric`.

## Main results

- `PaperLib.InformationTheory.two_rpow_one_sub_sub_one_ne_zero`.
- `PaperLib.InformationTheory.degreeAlphaEntropy_def`,
  `PaperLib.InformationTheory.degreeAlphaEntropy_of_ne_one`,
  `PaperLib.InformationTheory.degreeAlphaEntropy_one`,
  `PaperLib.InformationTheory.degreeAlphaEntropy_two_vecCons`,
  `PaperLib.InformationTheory.degreeAlphaEntropy_three_vecCons`,
  `PaperLib.InformationTheory.degreeAlphaEntropy_comp_equiv`,
  `PaperLib.InformationTheory.degreeAlphaEntropy_uniform_two`,
  `PaperLib.InformationTheory.degreeAlphaEntropy_nonneg_of_mem_openProbSimplex`.
- `PaperLib.InformationTheory.firstCoordPowerDefect_zero`,
  `PaperLib.InformationTheory.firstCoordPowerDefect_succ`.
- `PaperLib.InformationTheory.parametricEntropyModel_def`,
  `PaperLib.InformationTheory.parametricEntropyModel_apply`,
  `PaperLib.InformationTheory.parametricEntropyModel_succ`,
  `PaperLib.InformationTheory.parametricEntropyModel_two_vecCons_one_sub`.
- `PaperLib.InformationTheory.isAlphaRecursive_def`,
  `PaperLib.InformationTheory.isAlphaRecursive_iff`,
  `PaperLib.InformationTheory.IsAlphaRecursive.eq_of_mem_openProbSimplex`,
  `PaperLib.InformationTheory.isAlphaRecursive_congr`,
  `PaperLib.InformationTheory.isAlphaRecursive_zero`,
  `PaperLib.InformationTheory.IsAlphaRecursive.add`,
  `PaperLib.InformationTheory.IsAlphaRecursive.sub`,
  `PaperLib.InformationTheory.IsAlphaRecursive.const_mul`,
  `PaperLib.InformationTheory.exists_isAlphaRecursive`,
  `PaperLib.InformationTheory.exists_not_isAlphaRecursive`.
- `PaperLib.InformationTheory.isThreeSemiSymmetric_def`,
  `PaperLib.InformationTheory.isThreeSemiSymmetric_iff`,
  `PaperLib.InformationTheory.IsThreeSemiSymmetric.eq_of_mem_openProbSimplex`,
  `PaperLib.InformationTheory.isThreeSemiSymmetric_congr`,
  `PaperLib.InformationTheory.isThreeSemiSymmetric_zero`,
  `PaperLib.InformationTheory.IsThreeSemiSymmetric.add`,
  `PaperLib.InformationTheory.IsThreeSemiSymmetric.sub`,
  `PaperLib.InformationTheory.IsThreeSemiSymmetric.const_mul`,
  `PaperLib.InformationTheory.exists_isThreeSemiSymmetric`,
  `PaperLib.InformationTheory.exists_not_isThreeSemiSymmetric`.
- `PaperLib.InformationTheory.isTwoSymmetric_def`,
  `PaperLib.InformationTheory.isTwoSymmetric_iff`,
  `PaperLib.InformationTheory.IsTwoSymmetric.eq_of_mem_openProbSimplex`,
  `PaperLib.InformationTheory.exists_isTwoSymmetric`,
  `PaperLib.InformationTheory.exists_not_isTwoSymmetric`.
- `PaperLib.InformationTheory.sum_rpow_contractFirstTwo`,
  `PaperLib.InformationTheory.isAlphaRecursive_degreeAlphaEntropy`,
  `PaperLib.InformationTheory.isAlphaRecursive_firstCoordPowerDefect`,
  `PaperLib.InformationTheory.isAlphaRecursive_parametricEntropyModel`,
  `PaperLib.InformationTheory.isThreeSemiSymmetric_degreeAlphaEntropy`,
  `PaperLib.InformationTheory.isThreeSemiSymmetric_firstCoordPowerDefect`,
  `PaperLib.InformationTheory.isThreeSemiSymmetric_parametricEntropyModel`,
  `PaperLib.InformationTheory.isTwoSymmetric_parametricEntropyModel_iff`.
- Characterization results in `PaperLib.InformationTheory`:
  `isParametricInfoSolution_of_isAlphaRecursive_and_isThreeSemiSymmetric`,
  `exists_eq_parametricEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric`,
  `isAlphaRecursive_and_isThreeSemiSymmetric_iff_exists_eq`,
  `isAlphaRecursive_and_isThreeSemiSymmetric_and_isTwoSymmetric_iff_exists_eq`,
  `parametricEntropyModel_params_eq_of_eq_on_openProbSimplex`.

## References

- Z. Daróczy, *Generalized information functions*, Information and Control (1970).
  `doi:10.1016/s0019-9958(70)80040-7`
- J. Havrda and F. Charvát, *Quantification method of classification processes. Concept of
  structural a-entropy*, Kybernetika (1967). `Zbl 0178.22401`
- C. Tsallis, *Possible generalization of Boltzmann-Gibbs statistics*, Journal of Statistical
  Physics (1988). `doi:10.1007/bf01016429`
- J. Aczél and Z. Daróczy, *On Measures of Information and their Characterizations*, Academic
  Press, 1975. `doi:10.1016/s0076-5392(08)x6157-0`
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley-Interscience, 2006.
  `ISBN 978-0-471-24195-9`
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless
  Systems*, Cambridge University Press, 2011. `ISBN 978-0-521-19681-9`
* Eszter Gselmann, *Hyperstability of a functional equation*, arXiv:1307.0631 (2013) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.InformationTheory

section DegreeAlphaEntropy

/-- For every $\alpha \ne 1$, the Havrda–Charvát–Daróczy normalization denominator
$2^{1 - \alpha} - 1$ is nonzero. -/
theorem two_rpow_one_sub_sub_one_ne_zero {α : ℝ} (hα : α ≠ 1) :
    (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
  intro heq
  have hpow : (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero]
    linarith
  have h0 : 1 - α = 0 := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow
  exact hα (by linarith)

/-- The bit-normalized Havrda–Charvát–Daróczy entropy of degree $\alpha \in \mathbb{R}$:
for $\alpha \ne 1$,
$$H^\alpha_n(p) = (2^{1 - \alpha} - 1)^{-1}\left(\sum_{i=1}^n p_i^\alpha - 1\right),$$
and at the critical limit $\alpha = 1$, the bit-normalized discrete Shannon entropy
$$H^1_n(p) = -(\log 2)^{-1} \sum_{i=1}^n p_i \log p_i.$$ -/
def degreeAlphaEntropy (α : ℝ) (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  if α = 1 then
    -(Real.log 2)⁻¹ * ∑ i, p i * Real.log (p i)
  else
    ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * ((∑ i, p i ^ α) - 1)

/-- Definitional unfolding of `degreeAlphaEntropy`. -/
lemma degreeAlphaEntropy_def (α : ℝ) (n : ℕ) (p : Fin n → ℝ) :
    degreeAlphaEntropy α n p =
      if α = 1 then -(Real.log 2)⁻¹ * ∑ i, p i * Real.log (p i)
      else ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * ((∑ i, p i ^ α) - 1) := by
  rfl

/-- Evaluation of `degreeAlphaEntropy` for $\alpha \ne 1$. -/
@[simp, grind =]
lemma degreeAlphaEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (n : ℕ) (p : Fin n → ℝ) :
    degreeAlphaEntropy α n p = ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * ((∑ i, p i ^ α) - 1) := by
  simp [degreeAlphaEntropy, hα]

/-- Evaluation of `degreeAlphaEntropy` at the Shannon limit $\alpha = 1$. -/
@[simp, grind =]
lemma degreeAlphaEntropy_one (n : ℕ) (p : Fin n → ℝ) :
    degreeAlphaEntropy 1 n p = -(Real.log 2)⁻¹ * ∑ i, p i * Real.log (p i) := by
  simp [degreeAlphaEntropy]

/-- Explicit binary evaluation of `degreeAlphaEntropy` on `![x, y]` for $\alpha \ne 1$. -/
theorem degreeAlphaEntropy_two_vecCons {α : ℝ} (hα : α ≠ 1) (x y : ℝ) :
    degreeAlphaEntropy α 2 ![x, y] = ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * (x ^ α + y ^ α - 1) := by
  rw [degreeAlphaEntropy_of_ne_one hα, Fin.sum_univ_two]
  rfl

/-- Explicit ternary evaluation of `degreeAlphaEntropy` on `![x, y, z]` for $\alpha \ne 1$. -/
theorem degreeAlphaEntropy_three_vecCons {α : ℝ} (hα : α ≠ 1) (x y z : ℝ) :
    degreeAlphaEntropy α 3 ![x, y, z] =
      ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * (x ^ α + y ^ α + z ^ α - 1) := by
  rw [degreeAlphaEntropy_of_ne_one hα, Fin.sum_univ_three]
  rfl

/-- Full permutation symmetry of `degreeAlphaEntropy` under any bijection `e : Fin n ≃ Fin n`. -/
theorem degreeAlphaEntropy_comp_equiv (α : ℝ) {n : ℕ} (e : Fin n ≃ Fin n) (p : Fin n → ℝ) :
    degreeAlphaEntropy α n (p ∘ e) = degreeAlphaEntropy α n p := by
  by_cases hα : α = 1
  · subst hα
    simp only [degreeAlphaEntropy_one, Function.comp_apply]
    congr 1
    exact Fintype.sum_equiv e (fun i ↦ p (e i) * Real.log (p (e i)))
      (fun j ↦ p j * Real.log (p j)) (fun _ ↦ rfl)
  · simp only [degreeAlphaEntropy_of_ne_one hα, Function.comp_apply]
    congr 2
    exact Fintype.sum_equiv e (fun i ↦ p (e i) ^ α) (fun j ↦ p j ^ α) (fun _ ↦ rfl)

/-- Bit normalization: for every $\alpha \in \mathbb{R}$ (including the Shannon limit $\alpha = 1$),
the uniform binary distribution has degree-$\alpha$ entropy $H^\alpha_2(1/2, 1/2) = 1$. -/
theorem degreeAlphaEntropy_uniform_two (α : ℝ) :
    degreeAlphaEntropy α 2 ![((1 : ℝ) / 2), ((1 : ℝ) / 2)] = 1 := by
  by_cases hα : α = 1
  · subst hα
    rw [degreeAlphaEntropy_one, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div, Real.log_inv]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
    ring
  · rw [degreeAlphaEntropy_two_vecCons hα]
    have hpow : (1 / 2 : ℝ) ^ α + (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (1 - α) := by
      have h2 : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      rw [h2, ← two_mul, show (1 : ℝ) - α = 1 + (-α) by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]
    rw [hpow, inv_mul_cancel₀ (two_rpow_one_sub_sub_one_ne_zero hα)]

/-- Nonnegativity of `degreeAlphaEntropy` on $\Gamma^\circ_n$ for every $\alpha \in \mathbb{R}$
(including the Shannon limit $\alpha = 1$). -/
theorem degreeAlphaEntropy_nonneg_of_mem_openProbSimplex (α : ℝ)
    {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ openProbSimplex n) :
    0 ≤ degreeAlphaEntropy α n p := by
  obtain ⟨hmem, hsum⟩ := mem_openProbSimplex_iff.mp hp
  by_cases hα1 : α = 1
  · subst hα1
    rw [degreeAlphaEntropy_one]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_nonpos : ∑ i, p i * Real.log (p i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hi := hmem i
      exact mul_nonpos_of_nonneg_of_nonpos hi.1.le (Real.log_nonpos hi.1.le hi.2.le)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hlog2.le)) hsum_nonpos
  · rw [degreeAlphaEntropy_of_ne_one hα1]
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hden_pos : 0 < (2 : ℝ) ^ (1 - α) - 1 := by
        have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (by linarith)
        linarith
      have hsum_ge : 1 ≤ ∑ i, p i ^ α := by
        calc
          (1 : ℝ) = ∑ i, p i := hsum.symm
          _ ≤ ∑ i, p i ^ α := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := hmem i
            have h1 : p i ^ (1 : ℝ) ≤ p i ^ α :=
              Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2.le hlt.le
            simpa using h1
      exact mul_nonneg (inv_nonneg.mpr hden_pos.le) (sub_nonneg.mpr hsum_ge)
    · have hden_neg : (2 : ℝ) ^ (1 - α) - 1 < 0 := by
        have h1 : (2 : ℝ) ^ (1 - α) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        rw [Real.rpow_zero] at h1
        linarith
      have hsum_le : ∑ i, p i ^ α ≤ 1 := by
        calc
          ∑ i, p i ^ α ≤ ∑ i, p i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := hmem i
            have h1 : p i ^ α ≤ p i ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2.le hgt.le
            simpa using h1
          _ = 1 := hsum
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hden_neg.le) (sub_nonpos.mpr hsum_le)

/-- The first-coordinate power defect $B_n^\alpha(p) = p_0^\alpha - 1$ for $n \ge 1$ (and $0$ for
$n = 0$). -/
def firstCoordPowerDefect (α : ℝ) : ∀ n, (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, p => p 0 ^ α - 1

/-- Value of `firstCoordPowerDefect` in dimension `0`. -/
@[simp, grind =]
lemma firstCoordPowerDefect_zero (α : ℝ) (p : Fin 0 → ℝ) :
    firstCoordPowerDefect α 0 p = 0 := by
  rfl

/-- Value of `firstCoordPowerDefect` in positive dimension `m + 1`. -/
@[simp, grind =]
lemma firstCoordPowerDefect_succ (α : ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ) :
    firstCoordPowerDefect α (m + 1) p = p 0 ^ α - 1 := by
  rfl

/-- The two-parameter $\alpha$-recursive, $3$-semi-symmetric model family
$I_n^{(a,b,\alpha)}(p) = a H^\alpha_n(p) + b(p_0^\alpha - 1)$. -/
def parametricEntropyModel (α a b : ℝ) (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  a * degreeAlphaEntropy α n p + b * firstCoordPowerDefect α n p

/-- Definitional unfolding of `parametricEntropyModel`. -/
lemma parametricEntropyModel_def (α a b : ℝ) (n : ℕ) (p : Fin n → ℝ) :
    parametricEntropyModel α a b n p =
      a * degreeAlphaEntropy α n p + b * firstCoordPowerDefect α n p := by
  rfl

/-- Evaluation form of `parametricEntropyModel`. -/
@[grind =]
lemma parametricEntropyModel_apply (α a b : ℝ) (n : ℕ) (p : Fin n → ℝ) :
    parametricEntropyModel α a b n p =
      a * degreeAlphaEntropy α n p + b * firstCoordPowerDefect α n p := by
  rfl

/-- Explicit evaluation of `parametricEntropyModel` in positive dimension `m + 1`. -/
lemma parametricEntropyModel_succ (α a b : ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ) :
    parametricEntropyModel α a b (m + 1) p =
      a * degreeAlphaEntropy α (m + 1) p + b * (p 0 ^ α - 1) := by
  rfl

/-- Reparametrization identity linking `parametricEntropyModel` at $n = 2$ to
`parametricInfoModel`: for $\alpha \ne 1$, $a = (2^{1 - \alpha} - 1) c$, and $b = d - c$,
$I_2^{(a,b,\alpha)}(1 - x, x) = c x^\alpha + d(1 - x)^\alpha - d$. -/
theorem parametricEntropyModel_two_vecCons_one_sub {α : ℝ} (hα : α ≠ 1) (c d x : ℝ) :
    parametricEntropyModel α ((2 ^ (1 - α) - 1) * c) (d - c) 2 ![1 - x, x] =
      parametricInfoModel α c d x := by
  rw [parametricEntropyModel_succ, degreeAlphaEntropy_two_vecCons hα, parametricInfoModel_apply]
  simp only [Matrix.cons_val_zero]
  have hne := two_rpow_one_sub_sub_one_ne_zero hα
  calc
    (2 ^ (1 - α) - 1) * c * (((2 : ℝ) ^ (1 - α) - 1)⁻¹ * ((1 - x) ^ α + x ^ α - 1)) +
        (d - c) * ((1 - x) ^ α - 1)
      = ((2 ^ (1 - α) - 1) * ((2 : ℝ) ^ (1 - α) - 1)⁻¹) * c * ((1 - x) ^ α + x ^ α - 1) +
          (d - c) * ((1 - x) ^ α - 1) := by ring
    _ = 1 * c * ((1 - x) ^ α + x ^ α - 1) + (d - c) * ((1 - x) ^ α - 1) := by
          rw [mul_inv_cancel₀ hne]
    _ = c * x ^ α + d * (1 - x) ^ α - d := by ring

end DegreeAlphaEntropy

section RecursivityAndSymmetry

/-- A family of functionals $I_n : \mathbb{R}^n \to \mathbb{R}$ is $\alpha$-recursive on the open
probability simplices if for every $m \in \mathbb{N}$ and every $p \in \Gamma^\circ_{m + 3}$,
$I_{m + 3}(p) = I_{m + 2}(\mathrm{contractFirstTwo}\; p) +
(p_0 + p_1)^\alpha I_2(\mathrm{normalizeFirstTwo}\; p)$. -/
def IsAlphaRecursive (α : ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄, p ∈ openProbSimplex (m + 3) →
    I (m + 3) p = I (m + 2) (contractFirstTwo p) + (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p)

/-- Definitional unfolding of `IsAlphaRecursive`. -/
lemma isAlphaRecursive_def (α : ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) :
    IsAlphaRecursive α I ↔
      ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄, p ∈ openProbSimplex (m + 3) →
        I (m + 3) p =
          I (m + 2) (contractFirstTwo p) + (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p) := by
  rfl

/-- Unfolded coordinate characterization of `IsAlphaRecursive`. -/
@[grind =]
lemma isAlphaRecursive_iff {α : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsAlphaRecursive α I ↔
      ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄,
        (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) → ∑ i, p i = 1 →
          I (m + 3) p =
            I (m + 2) (contractFirstTwo p) + (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p) := by
  simp [isAlphaRecursive_def, mem_openProbSimplex_iff, and_imp]

/-- Evaluates `IsAlphaRecursive α I` at a point `p ∈ openProbSimplex (m + 3)`. -/
lemma IsAlphaRecursive.eq_of_mem_openProbSimplex {α : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) :
    I (m + 3) p = I (m + 2) (contractFirstTwo p) + (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p) := by
  exact hI m hp

/-- Congruence on `openProbSimplex` for `IsAlphaRecursive`. -/
theorem isAlphaRecursive_congr {α : ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (h : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n → I n p = J n p) :
    IsAlphaRecursive α I ↔ IsAlphaRecursive α J := by
  constructor <;> intro hrec m p hp
  · have heq := hrec m hp
    rw [h (by omega) hp, h (by omega) (contractFirstTwo_mem_openProbSimplex hp),
      h (by omega) (normalizeFirstTwo_mem_openProbSimplex hp)] at heq
    exact heq
  · have heq := hrec m hp
    rw [← h (by omega) hp, ← h (by omega) (contractFirstTwo_mem_openProbSimplex hp),
      ← h (by omega) (normalizeFirstTwo_mem_openProbSimplex hp)] at heq
    exact heq

/-- The zero family is $\alpha$-recursive for every $\alpha \in \mathbb{R}$. -/
lemma isAlphaRecursive_zero (α : ℝ) : IsAlphaRecursive α (fun _ _ ↦ 0) := by
  intro _ _ _
  simp

/-- Sums of $\alpha$-recursive families are $\alpha$-recursive. -/
lemma IsAlphaRecursive.add {α : ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) (hJ : IsAlphaRecursive α J) :
    IsAlphaRecursive α (fun n p ↦ I n p + J n p) := by
  intro m p hp
  have h1 := hI m hp
  have h2 := hJ m hp
  linarith

/-- Differences of $\alpha$-recursive families are $\alpha$-recursive. -/
lemma IsAlphaRecursive.sub {α : ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) (hJ : IsAlphaRecursive α J) :
    IsAlphaRecursive α (fun n p ↦ I n p - J n p) := by
  intro m p hp
  have h1 := hI m hp
  have h2 := hJ m hp
  linarith

/-- Scalar multiples of $\alpha$-recursive families are $\alpha$-recursive. -/
lemma IsAlphaRecursive.const_mul {α : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) (c : ℝ) :
    IsAlphaRecursive α (fun n p ↦ c * I n p) := by
  intro m p hp
  have h1 := hI m hp
  linear_combination c * h1

/-- Non-vacuity witness for `IsAlphaRecursive α`. -/
theorem exists_isAlphaRecursive (α : ℝ) :
    ∃ I : ∀ n, (Fin n → ℝ) → ℝ, IsAlphaRecursive α I := by
  exact ⟨fun _ _ ↦ 0, isAlphaRecursive_zero α⟩

/-- Non-tautology witness for `IsAlphaRecursive α`: the constant-$1$ family fails
$\alpha$-recursivity for every $\alpha \in \mathbb{R}$. -/
theorem exists_not_isAlphaRecursive (α : ℝ) :
    ∃ I : ∀ n, (Fin n → ℝ) → ℝ, ¬ IsAlphaRecursive α I := by
  refine ⟨fun _ _ ↦ 1, fun hrec ↦ ?_⟩
  have hp : (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∈ openProbSimplex 3 :=
    uniform_mem_openProbSimplex (by decide)
  have heq := hrec 0 hp
  have hpos : (0 : ℝ) < ((3 : ℝ)⁻¹ + (3 : ℝ)⁻¹) ^ α :=
    Real.rpow_pos_of_pos (by norm_num) α
  linarith

/-- A family of functionals $I_n : \mathbb{R}^n \to \mathbb{R}$ is $3$-semi-symmetric if
$I_3(p_0, p_1, p_2) = I_3(p_0, p_2, p_1)$ for all $p \in \Gamma^\circ_3$. -/
def IsThreeSemiSymmetric (I : ∀ n, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → I 3 p = I 3 (swapSecondThird p)

/-- Definitional unfolding of `IsThreeSemiSymmetric`. -/
lemma isThreeSemiSymmetric_def (I : ∀ n, (Fin n → ℝ) → ℝ) :
    IsThreeSemiSymmetric I ↔
      ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → I 3 p = I 3 (swapSecondThird p) := by
  rfl

/-- Unfolded coordinate characterization of `IsThreeSemiSymmetric`. -/
@[grind =]
lemma isThreeSemiSymmetric_iff {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsThreeSemiSymmetric I ↔
      ∀ ⦃p : Fin 3 → ℝ⦄, (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) → ∑ i, p i = 1 →
        I 3 p = I 3 (swapSecondThird p) := by
  simp [isThreeSemiSymmetric_def, mem_openProbSimplex_iff, and_imp]

/-- Evaluates `IsThreeSemiSymmetric I` at a point `p ∈ openProbSimplex 3`. -/
lemma IsThreeSemiSymmetric.eq_of_mem_openProbSimplex {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) {p : Fin 3 → ℝ} (hp : p ∈ openProbSimplex 3) :
    I 3 p = I 3 (swapSecondThird p) := by
  exact hI hp

/-- Congruence on `openProbSimplex 3` for `IsThreeSemiSymmetric`. -/
theorem isThreeSemiSymmetric_congr {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (h : ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → I 3 p = J 3 p) :
    IsThreeSemiSymmetric I ↔ IsThreeSemiSymmetric J := by
  constructor <;> intro hsym p hp
  · have heq := hsym hp
    rw [h hp, h (swapSecondThird_mem_openProbSimplex hp)] at heq
    exact heq
  · have heq := hsym hp
    rw [← h hp, ← h (swapSecondThird_mem_openProbSimplex hp)] at heq
    exact heq

/-- The zero family is $3$-semi-symmetric. -/
lemma isThreeSemiSymmetric_zero : IsThreeSemiSymmetric (fun _ _ ↦ 0) := by
  intro _ _
  rfl

/-- Sums of $3$-semi-symmetric families are $3$-semi-symmetric. -/
lemma IsThreeSemiSymmetric.add {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) (hJ : IsThreeSemiSymmetric J) :
    IsThreeSemiSymmetric (fun n p ↦ I n p + J n p) := by
  intro p hp
  dsimp only
  rw [hI hp, hJ hp]

/-- Differences of $3$-semi-symmetric families are $3$-semi-symmetric. -/
lemma IsThreeSemiSymmetric.sub {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) (hJ : IsThreeSemiSymmetric J) :
    IsThreeSemiSymmetric (fun n p ↦ I n p - J n p) := by
  intro p hp
  dsimp only
  rw [hI hp, hJ hp]

/-- Scalar multiples of $3$-semi-symmetric families are $3$-semi-symmetric. -/
lemma IsThreeSemiSymmetric.const_mul {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) (c : ℝ) :
    IsThreeSemiSymmetric (fun n p ↦ c * I n p) := by
  intro p hp
  dsimp only
  rw [hI hp]

/-- Non-vacuity witness for `IsThreeSemiSymmetric`. -/
theorem exists_isThreeSemiSymmetric :
    ∃ I : ∀ n, (Fin n → ℝ) → ℝ, IsThreeSemiSymmetric I := by
  exact ⟨fun _ _ ↦ 0, isThreeSemiSymmetric_zero⟩

/-- Non-tautology witness for `IsThreeSemiSymmetric`: projection onto the second coordinate of a
ternary distribution is not $3$-semi-symmetric. -/
theorem exists_not_isThreeSemiSymmetric :
    ∃ I : ∀ n, (Fin n → ℝ) → ℝ, ¬ IsThreeSemiSymmetric I := by
  refine ⟨fun n p ↦ if h : 1 < n then p ⟨1, h⟩ else 0, fun hsym ↦ ?_⟩
  have htri : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ openTriangle := by
    rw [mem_openTriangle_iff]
    norm_num
  have hp : ![(1 : ℝ) - 1 / 2 - 1 / 4, 1 / 4, 1 / 2] ∈ openProbSimplex 3 :=
    vecCons_mem_openProbSimplex_three_iff.mpr htri
  have heq := hsym hp
  have h1 : swapSecondThird ![(1 : ℝ) - 1 / 2 - 1 / 4, 1 / 4, 1 / 2] 1 = 1 / 2 := by
    rw [swapSecondThird_one]
    rfl
  simp only [show (1 : ℕ) < 3 by decide, ↓reduceDIte] at heq
  change (1 / 4 : ℝ) = swapSecondThird ![(1 : ℝ) - 1 / 2 - 1 / 4, 1 / 4, 1 / 2] 1 at heq
  rw [h1] at heq
  norm_num at heq

/-- A family of functionals $I_n : \mathbb{R}^n \to \mathbb{R}$ is $2$-symmetric if
$I_2(p_0, p_1) = I_2(p_1, p_0)$ for all $p \in \Gamma^\circ_2$. -/
def IsTwoSymmetric (I : ∀ n, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃p : Fin 2 → ℝ⦄, p ∈ openProbSimplex 2 → I 2 p = I 2 ![p 1, p 0]

/-- Definitional unfolding of `IsTwoSymmetric`. -/
lemma isTwoSymmetric_def (I : ∀ n, (Fin n → ℝ) → ℝ) :
    IsTwoSymmetric I ↔ ∀ ⦃p : Fin 2 → ℝ⦄, p ∈ openProbSimplex 2 → I 2 p = I 2 ![p 1, p 0] := by
  rfl

/-- Unfolded coordinate characterization of `IsTwoSymmetric`. -/
@[grind =]
lemma isTwoSymmetric_iff {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsTwoSymmetric I ↔
      ∀ ⦃p : Fin 2 → ℝ⦄, (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) → ∑ i, p i = 1 →
        I 2 p = I 2 ![p 1, p 0] := by
  simp [isTwoSymmetric_def, mem_openProbSimplex_iff, and_imp]

/-- Evaluates `IsTwoSymmetric I` at a point `p ∈ openProbSimplex 2`. -/
lemma IsTwoSymmetric.eq_of_mem_openProbSimplex {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsTwoSymmetric I) {p : Fin 2 → ℝ} (hp : p ∈ openProbSimplex 2) :
    I 2 p = I 2 ![p 1, p 0] := by
  exact hI hp

/-- Non-vacuity witness for `IsTwoSymmetric`. -/
theorem exists_isTwoSymmetric : ∃ I : ∀ n, (Fin n → ℝ) → ℝ, IsTwoSymmetric I := by
  exact ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl⟩

/-- Non-tautology witness for `IsTwoSymmetric`: projection onto the first coordinate is not
$2$-symmetric. -/
theorem exists_not_isTwoSymmetric : ∃ I : ∀ n, (Fin n → ℝ) → ℝ, ¬ IsTwoSymmetric I := by
  refine ⟨fun n p ↦ if h : 0 < n then p ⟨0, h⟩ else 0, fun hsym ↦ ?_⟩
  have hp : ![(1 : ℝ) - 1 / 3, 1 / 3] ∈ openProbSimplex 2 :=
    vecCons_mem_openProbSimplex_two_iff.mpr (by norm_num)
  have heq := hsym hp
  simp only [show (0 : ℕ) < 2 by decide, ↓reduceDIte] at heq
  change (1 : ℝ) - 1 / 3 = (1 : ℝ) / 3 at heq
  norm_num at heq

end RecursivityAndSymmetry

section ModelPropertiesAndCharacterization

/-- Relates the $\alpha$-power sum of `contractFirstTwo p` to the $\alpha$-power sum of `p`. -/
theorem sum_rpow_contractFirstTwo (α : ℝ) {m : ℕ} (p : Fin (m + 3) → ℝ) :
    ∑ i, contractFirstTwo p i ^ α =
      (p 0 + p 1) ^ α + ∑ i : Fin (m + 1), p i.succ.succ ^ α := by
  rw [Fin.sum_univ_succ, contractFirstTwo_zero]
  simp only [contractFirstTwo_succ]

/-- For every $\alpha \in \mathbb{R}$ (including the Shannon limit $\alpha = 1$), the
degree-$\alpha$ entropy `degreeAlphaEntropy α` is $\alpha$-recursive on $\Gamma^\circ$. -/
theorem isAlphaRecursive_degreeAlphaEntropy (α : ℝ) :
    IsAlphaRecursive α (degreeAlphaEntropy α) := by
  intro m p hp
  have hp0 : 0 < p 0 := ((mem_openProbSimplex_iff.mp hp).1 0).1
  have hp1 : 0 < p 1 := ((mem_openProbSimplex_iff.mp hp).1 1).1
  have hp01 : 0 < p 0 + p 1 := add_first_two_pos_of_mem_openProbSimplex hp
  by_cases hα1 : α = 1
  · subst hα1
    have hsum_c :
        ∑ i : Fin (m + 2), contractFirstTwo p i * Real.log (contractFirstTwo p i) =
          (p 0 + p 1) * Real.log (p 0 + p 1) +
            ∑ i : Fin (m + 1), p i.succ.succ * Real.log (p i.succ.succ) := by
      rw [Fin.sum_univ_succ, contractFirstTwo_zero]
      simp only [contractFirstTwo_succ]
    rw [degreeAlphaEntropy_one, degreeAlphaEntropy_one, degreeAlphaEntropy_one,
      Real.rpow_one, hsum_c, sum_fin_succ_succ (fun i ↦ p i * Real.log (p i)), Fin.sum_univ_two,
      normalizeFirstTwo_zero, normalizeFirstTwo_one,
      Real.log_div hp0.ne' hp01.ne', Real.log_div hp1.ne' hp01.ne']
    have hpow01 : p 0 + p 1 ≠ 0 := hp01.ne'
    have hnorm :
        (p 0 + p 1) *
            (-(Real.log 2)⁻¹ *
              (p 0 / (p 0 + p 1) * (Real.log (p 0) - Real.log (p 0 + p 1)) +
                p 1 / (p 0 + p 1) * (Real.log (p 1) - Real.log (p 0 + p 1)))) =
          -(Real.log 2)⁻¹ *
            (p 0 * Real.log (p 0) + p 1 * Real.log (p 1) -
              (p 0 + p 1) * Real.log (p 0 + p 1)) := by
      field_simp [hpow01]
      ring
    rw [hnorm]
    ring
  · have hpow01 : (p 0 + p 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hp01 α).ne'
    rw [degreeAlphaEntropy_of_ne_one hα1, degreeAlphaEntropy_of_ne_one hα1,
      degreeAlphaEntropy_of_ne_one hα1, sum_rpow_contractFirstTwo,
      sum_fin_succ_succ (fun i ↦ p i ^ α), Fin.sum_univ_two, normalizeFirstTwo_zero,
      normalizeFirstTwo_one, Real.div_rpow hp0.le hp01.le, Real.div_rpow hp1.le hp01.le]
    have hnorm :
        (p 0 + p 1) ^ α *
            (((2 : ℝ) ^ (1 - α) - 1)⁻¹ *
              (p 0 ^ α / (p 0 + p 1) ^ α + p 1 ^ α / (p 0 + p 1) ^ α - 1)) =
          ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * (p 0 ^ α + p 1 ^ α - (p 0 + p 1) ^ α) := by
      field_simp [hpow01]
    rw [hnorm]
    ring

/-- For every $\alpha \in \mathbb{R}$, the first-coordinate skew term `firstCoordPowerDefect α` is
$\alpha$-recursive on $\Gamma^\circ$. -/
theorem isAlphaRecursive_firstCoordPowerDefect (α : ℝ) :
    IsAlphaRecursive α (firstCoordPowerDefect α) := by
  intro m p hp
  have hp0 : 0 < p 0 := ((mem_openProbSimplex_iff.mp hp).1 0).1
  have hp01 : 0 < p 0 + p 1 := add_first_two_pos_of_mem_openProbSimplex hp
  have hpow01 : (p 0 + p 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hp01 α).ne'
  rw [firstCoordPowerDefect_succ, firstCoordPowerDefect_succ, firstCoordPowerDefect_succ,
    contractFirstTwo_zero, normalizeFirstTwo_zero, Real.div_rpow hp0.le hp01.le, mul_sub, mul_one,
    mul_div_cancel₀ _ hpow01]
  ring

/-- For every $\alpha, a, b \in \mathbb{R}$ (including the Shannon limit $\alpha = 1$),
`parametricEntropyModel α a b` is $\alpha$-recursive. -/
theorem isAlphaRecursive_parametricEntropyModel (α a b : ℝ) :
    IsAlphaRecursive α (parametricEntropyModel α a b) := by
  exact ((isAlphaRecursive_degreeAlphaEntropy α).const_mul a).add
    ((isAlphaRecursive_firstCoordPowerDefect α).const_mul b)

/-- For every $\alpha \in \mathbb{R}$ (including $\alpha = 1$), `degreeAlphaEntropy α` is
$3$-semi-symmetric. -/
theorem isThreeSemiSymmetric_degreeAlphaEntropy (α : ℝ) :
    IsThreeSemiSymmetric (degreeAlphaEntropy α) := by
  intro p _
  have heq : swapSecondThird p = p ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i
    fin_cases i
    · simp [swapSecondThird_zero]; rfl
    · simp [swapSecondThird_one]
    · simp [swapSecondThird_two]
  rw [heq, degreeAlphaEntropy_comp_equiv]

/-- For every $\alpha \in \mathbb{R}$, `firstCoordPowerDefect α` is $3$-semi-symmetric. -/
theorem isThreeSemiSymmetric_firstCoordPowerDefect (α : ℝ) :
    IsThreeSemiSymmetric (firstCoordPowerDefect α) := by
  intro p _
  rw [firstCoordPowerDefect_succ, firstCoordPowerDefect_succ, swapSecondThird_zero]

/-- For every $\alpha, a, b \in \mathbb{R}$ (including $\alpha = 1$),
`parametricEntropyModel α a b` is $3$-semi-symmetric. -/
theorem isThreeSemiSymmetric_parametricEntropyModel (α a b : ℝ) :
    IsThreeSemiSymmetric (parametricEntropyModel α a b) := by
  exact ((isThreeSemiSymmetric_degreeAlphaEntropy α).const_mul a).add
    ((isThreeSemiSymmetric_firstCoordPowerDefect α).const_mul b)

/-- For every $\alpha \ne 0$ (including $\alpha = 1$), the model family
`parametricEntropyModel α a b` is $2$-symmetric if and only if $b = 0$. -/
theorem isTwoSymmetric_parametricEntropyModel_iff {α a b : ℝ} (hα0 : α ≠ 0) :
    IsTwoSymmetric (parametricEntropyModel α a b) ↔ b = 0 := by
  have hsym_ent : ∀ p : Fin 2 → ℝ,
      degreeAlphaEntropy α 2 ![p 1, p 0] = degreeAlphaEntropy α 2 p := by
    intro p
    have heq : ![p 1, p 0] = p ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i
      fin_cases i <;> rfl
    rw [heq, degreeAlphaEntropy_comp_equiv]
  constructor
  · intro hsym
    have hp : ![(1 : ℝ) - 2 / 3, 2 / 3] ∈ openProbSimplex 2 :=
      vecCons_mem_openProbSimplex_two_iff.mpr (by norm_num)
    have heq := hsym hp
    rw [parametricEntropyModel_succ, parametricEntropyModel_succ, hsym_ent] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by ring
    rw [h13] at heq
    have hmul : b * ((1 / 3 : ℝ) ^ α - (2 / 3 : ℝ) ^ α) = 0 := by linarith
    have hne : (1 / 3 : ℝ) ^ α - (2 / 3 : ℝ) ^ α ≠ 0 := by
      intro hz
      have hinj : (1 / 3 : ℝ) = 2 / 3 :=
        (Real.rpow_left_inj (by norm_num) (by norm_num) hα0).mp (sub_eq_zero.mp hz)
      norm_num at hinj
    exact (mul_eq_zero.mp hmul).resolve_right hne
  · rintro rfl p _
    rw [parametricEntropyModel_succ, parametricEntropyModel_succ, zero_mul, zero_mul, add_zero,
      add_zero, hsym_ent]

/-- If a family $I$ is $\alpha$-recursive and $3$-semi-symmetric, then its binary trace
$x \mapsto I_2(1 - x, x)$ solves the degree-$\alpha$ fundamental equation on $D_2$. -/
theorem isParametricInfoSolution_of_isAlphaRecursive_and_isThreeSemiSymmetric {α : ℝ}
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hrec : IsAlphaRecursive α I) (hsym : IsThreeSemiSymmetric I) :
    IsParametricInfoSolution α (fun x ↦ I 2 ![1 - x, x]) := by
  rw [isParametricInfoSolution_def]
  intro x y hxy
  have hyx : (y, x) ∈ openTriangle := swap_mem_openTriangle_of_mem_openTriangle hxy
  have hp : ![1 - x - y, y, x] ∈ openProbSimplex 3 :=
    vecCons_mem_openProbSimplex_three_iff.mpr hxy
  have hp' : ![1 - y - x, x, y] ∈ openProbSimplex 3 :=
    vecCons_mem_openProbSimplex_three_iff.mpr hyx
  have h1 := hrec 0 hp
  have h2 := hrec 0 hp'
  rw [contractFirstTwo_vecCons_three,
    normalizeFirstTwo_vecCons_three (one_sub_fst_ne_zero_of_mem_openTriangle hxy)] at h1
  rw [contractFirstTwo_vecCons_three,
    normalizeFirstTwo_vecCons_three (one_sub_snd_ne_zero_of_mem_openTriangle hxy)] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel] at h1 h2
  have hswap : swapSecondThird ![1 - x - y, y, x] = ![1 - y - x, x, y] := by
    ext i
    fin_cases i
    · rw [Fin.zero_eta, swapSecondThird_zero]
      simp only [Matrix.cons_val_zero]
      ring
    · simp [swapSecondThird_one]
    · simp [swapSecondThird_two]
  have h3 := hsym hp
  rw [hswap] at h3
  linarith

private lemma eq_parametricEntropyModel_of_base {α a b : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hrec : IsAlphaRecursive α I)
    (h2 : ∀ ⦃p : Fin 2 → ℝ⦄, p ∈ openProbSimplex 2 →
      I 2 p = parametricEntropyModel α a b 2 p) :
    ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
      I n p = parametricEntropyModel α a b n p := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact h2
  | succ m ih =>
    intro p hp
    have hrecI := hrec m hp
    have hrecJ :=
      (isAlphaRecursive_parametricEntropyModel α a b).eq_of_mem_openProbSimplex hp
    rw [hrecI, hrecJ, ih (by omega) (contractFirstTwo_mem_openProbSimplex hp),
      h2 (normalizeFirstTwo_mem_openProbSimplex hp)]

/-- For every $\alpha \in \mathbb{R} \setminus \{0, 1\}$, any $\alpha$-recursive,
$3$-semi-symmetric family $I_n$ agrees on $\Gamma^\circ_n$ ($n \ge 2$) with
`parametricEntropyModel α a b` for some $a, b \in \mathbb{R}$. -/
theorem exists_eq_parametricEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric {α : ℝ}
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hrec : IsAlphaRecursive α I)
    (hsym : IsThreeSemiSymmetric I) :
    ∃ a b : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
      I n p = parametricEntropyModel α a b n p := by
  have hsol := isParametricInfoSolution_of_isAlphaRecursive_and_isThreeSemiSymmetric hrec hsym
  obtain ⟨c, d, hcd⟩ := exists_eq_parametricInfoModel_of_isParametricInfoSolution hα0 hα1 hsol
  refine ⟨(2 ^ (1 - α) - 1) * c, d - c,
    eq_parametricEntropyModel_of_base hrec fun p hp ↦ ?_⟩
  have hp_eq : p = ![1 - p 1, p 1] := by
    have hsum : p 0 + p 1 = 1 := by
      have h := (mem_openProbSimplex_iff.mp hp).2
      rwa [Fin.sum_univ_two] at h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · rfl
  have hp1 : p 1 ∈ Set.Ioo (0 : ℝ) 1 := (mem_openProbSimplex_iff.mp hp).1 1
  rw [hp_eq, hcd (p 1) hp1, parametricEntropyModel_two_vecCons_one_sub hα1]

/-- Complete characterization of $\alpha$-recursive, $3$-semi-symmetric information measures on
$\Gamma^\circ_n$ for every $\alpha \in \mathbb{R} \setminus \{0, 1\}$. -/
theorem isAlphaRecursive_and_isThreeSemiSymmetric_iff_exists_eq {α : ℝ}
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    IsAlphaRecursive α I ∧ IsThreeSemiSymmetric I ↔
      ∃ a b : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        I n p = parametricEntropyModel α a b n p := by
  constructor
  · rintro ⟨hrec, hsym⟩
    exact exists_eq_parametricEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric
      hα0 hα1 hrec hsym
  · rintro ⟨a, b, hI⟩
    exact ⟨(isAlphaRecursive_congr hI).mpr (isAlphaRecursive_parametricEntropyModel α a b),
      (isThreeSemiSymmetric_congr (fun _ hp ↦ hI (by omega) hp)).mpr
        (isThreeSemiSymmetric_parametricEntropyModel α a b)⟩

/-- Complete characterization of $\alpha$-recursive, $3$-semi-symmetric, $2$-symmetric information
measures on $\Gamma^\circ_n$ for $\alpha \in \mathbb{R} \setminus \{0, 1\}$: they are precisely
the scalar multiples $a H^\alpha_n$. -/
theorem isAlphaRecursive_and_isThreeSemiSymmetric_and_isTwoSymmetric_iff_exists_eq {α : ℝ}
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    IsAlphaRecursive α I ∧ IsThreeSemiSymmetric I ∧ IsTwoSymmetric I ↔
      ∃ a : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        I n p = a * degreeAlphaEntropy α n p := by
  constructor
  · rintro ⟨hrec, hsym3, hsym2⟩
    obtain ⟨a, b, hI⟩ :=
      exists_eq_parametricEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric
        hα0 hα1 hrec hsym3
    have h2m : IsTwoSymmetric (parametricEntropyModel α a b) := by
      intro p hp
      rw [← hI (by omega) hp, ← hI (by omega) (swap_mem_openProbSimplex_two hp)]
      exact hsym2 hp
    have hb : b = 0 := (isTwoSymmetric_parametricEntropyModel_iff hα0).mp h2m
    refine ⟨a, fun n hn p hp ↦ ?_⟩
    rw [hI hn hp, hb, parametricEntropyModel_apply, zero_mul, add_zero]
  · rintro ⟨a, hI⟩
    have hIm : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        I n p = parametricEntropyModel α a 0 n p := fun n hn p hp ↦ by
      rw [hI hn hp, parametricEntropyModel_apply, zero_mul, add_zero]
    refine ⟨(isAlphaRecursive_congr hIm).mpr (isAlphaRecursive_parametricEntropyModel α a 0),
      (isThreeSemiSymmetric_congr (fun _ hp ↦ hIm (by omega) hp)).mpr
        (isThreeSemiSymmetric_parametricEntropyModel α a 0),
      fun p hp ↦ ?_⟩
    rw [hIm (by omega) hp, hIm (by omega) (swap_mem_openProbSimplex_two hp)]
    exact ((isTwoSymmetric_parametricEntropyModel_iff hα0).mpr rfl) hp

/-- Parameter uniqueness for `parametricEntropyModel` when $\alpha \in \mathbb{R} \setminus
\{0, 1\}$: agreement at $n = 2$ on $\Gamma^\circ_2$ uniquely determines $(a, b)$. -/
theorem parametricEntropyModel_params_eq_of_eq_on_openProbSimplex {α a₁ b₁ a₂ b₂ : ℝ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (h : ∀ ⦃p : Fin 2 → ℝ⦄, p ∈ openProbSimplex 2 →
      parametricEntropyModel α a₁ b₁ 2 p = parametricEntropyModel α a₂ b₂ 2 p) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hne := two_rpow_one_sub_sub_one_ne_zero hα1
  let c₁ : ℝ := (2 ^ (1 - α) - 1)⁻¹ * a₁
  let d₁ : ℝ := c₁ + b₁
  let c₂ : ℝ := (2 ^ (1 - α) - 1)⁻¹ * a₂
  let d₂ : ℝ := c₂ + b₂
  have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      parametricInfoModel α c₁ d₁ x = parametricInfoModel α c₂ d₂ x := by
    intro x hx
    have hp : ![1 - x, x] ∈ openProbSimplex 2 := vecCons_mem_openProbSimplex_two_iff.mpr hx
    have h1 := parametricEntropyModel_two_vecCons_one_sub hα1 c₁ d₁ x
    have h2 := parametricEntropyModel_two_vecCons_one_sub hα1 c₂ d₂ x
    have ha1 : (2 ^ (1 - α) - 1) * c₁ = a₁ := by
      dsimp only [c₁]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have ha2 : (2 ^ (1 - α) - 1) * c₂ = a₂ := by
      dsimp only [c₂]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hb1 : d₁ - c₁ = b₁ := by dsimp only [d₁]; ring
    have hb2 : d₂ - c₂ = b₂ := by dsimp only [d₂]; ring
    rw [ha1, hb1] at h1
    rw [ha2, hb2] at h2
    rw [← h1, ← h2]
    exact h hp
  have hc : c₁ = c₂ := fst_eq_of_parametricInfoModel_eq_on_Ioo hα0 hα1 hIoo
  have hd : d₁ = d₂ := snd_eq_of_parametricInfoModel_eq_on_Ioo hα0 hα1 hIoo
  have ha : a₁ = a₂ := by
    have := congrArg ((2 ^ (1 - α) - 1) * ·) hc
    dsimp only [c₁, c₂] at this
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, one_mul] at this
  have hb : b₁ = b₂ := by
    dsimp only [d₁, d₂] at hd
    linarith
  exact ⟨ha, hb⟩

end ModelPropertiesAndCharacterization

end PaperLib.InformationTheory

end
