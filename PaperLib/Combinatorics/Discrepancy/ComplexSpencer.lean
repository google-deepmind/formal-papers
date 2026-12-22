module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# The Complex Spencer Conjecture and Unimodular Hadamard Lower Bounds

This module defines the Complex Spencer Conjecture (Kobos--Varivoda 2026, Conjecture 1.2) as
canonical Layer 3 `Prop` predicates (`Discrepancy.ComplexSpencerConjectureAt`,
`Discrepancy.ComplexSpencerConjecture`) together with their `PiLp ⊤` norm reformulations,
unconditional small-dimension base cases (`n = 0, 1, 2`), sharpness witnesses, and unconditional
Parseval lower bounds for complex Hadamard matrices (`Matrix.IsHadamard`).

1. **Complex Spencer Conjecture predicates and `PiLp ⊤` reformulations**:
   - `Discrepancy.ComplexSpencerConjectureAt`: for a dimension $n \in \mathbb{N}$, every
     $n \times n$ complex matrix $a$ with $\|a_{i,j}\| \le 1$ admits a unimodular vector
     $x \in \mathbb{C}^n$ ($\|x_j\| = 1$) such that
     $\bigl\|\sum_j x_j \overline{a_{i,j}}\bigr\| \le \sqrt{n}$ for all $i$.
   - `Discrepancy.ComplexSpencerConjecture`: $\forall n \ge 1$, `ComplexSpencerConjectureAt n`.
   - `Discrepancy.forall_norm_le_one_iff_norm_toLp_top`,
     `Discrepancy.complexSpencerConjectureAt_iff_piLp_top`,
     `Discrepancy.complexSpencerConjectureAt_iff_norm_toLp_top`: `PiLp ⊤` supremum-norm
     reformulations.
2. **Unconditional base cases and sharpness witnesses**:
   - `Discrepancy.complexSpencerConjectureAt_zero`,
     `Discrepancy.complexSpencerConjectureAt_one`,
     `Discrepancy.complexSpencerConjectureAt_two`: unconditional proofs for $n = 0, 1, 2$.
   - `Discrepancy.complexSpencerConjectureAt_one_sharp`,
     `Discrepancy.not_complexSpencerConjectureAt_one_lt`: sharpness of the $\sqrt{n}$ bound at
     $n = 1$.
3. **Unconditional complex Hadamard lower bounds and conditional optimality**:
   - `Discrepancy.sum_norm_sq_eq_hadamard_complex`: Parseval identity
     $\sum_i \bigl\|\sum_j x_j \overline{H_{i,j}}\bigr\|^2 = |\iota|^2$ for any unimodular $x$ and
     complex Hadamard matrix $H$.
   - `Discrepancy.hadamard_complex_discrepancy_ge_sqrt_fintype`,
     `Discrepancy.hadamard_complex_discrepancy_ge_sqrt`: every unimodular vector incurs discrepancy
     at least $\sqrt{n}$ against any $n \times n$ complex Hadamard matrix ($n \ge 1$).
   - `Discrepancy.hadamardMatrixTwoComplex`, `Discrepancy.isHadamard_hadamardMatrixTwoComplex`,
     `Discrepancy.exists_hadamard_complex_discrepancy_ge_sqrt_two`: explicit $2 \times 2$ complex
     Hadamard witness showing non-vacuity and sharpness at $n = 2$.
   - `Discrepancy.exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt`: conditional
     attainment of exact equality $\max_i \|\sum_j x_j \overline{H_{i,j}}\| = \sqrt{n}$ under
     `ComplexSpencerConjectureAt n`.

## Main declarations

- `Discrepancy.ComplexSpencerConjectureAt`, `Discrepancy.ComplexSpencerConjecture`: canonical open
  conjecture predicates for complex unimodular vector balancing.
- `Discrepancy.complexSpencerConjectureAt_iff_piLp_top`,
  `Discrepancy.complexSpencerConjectureAt_iff_norm_toLp_top`: `PiLp ⊤` norm reformulations.
- `Discrepancy.complexSpencerConjectureAt_zero`, `Discrepancy.complexSpencerConjectureAt_one`,
  `Discrepancy.complexSpencerConjectureAt_two`: unconditional small-dimension theorems.
- `Discrepancy.complexSpencerConjectureAt_one_sharp`,
  `Discrepancy.not_complexSpencerConjectureAt_one_lt`: $n = 1$ sharpness witnesses.
- `Discrepancy.sum_norm_sq_eq_hadamard_complex`,
  `Discrepancy.hadamard_complex_discrepancy_ge_sqrt`: Parseval identity and $\sqrt{n}$ Hadamard
  discrepancy lower bound.

## References

* Tomasz Kobos, Marin Varivoda, *A Complex Analogue of Spencer's Six Standard Deviations Theorem
  and the Complex Banach-Mazur Distance*, arXiv:2602.12868 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Discrepancy

/-! ### Section 1: Complex Spencer Conjecture Predicates and `PiLp ⊤` Reformulations -/

section Conjecture

/-- **Complex Spencer Conjecture at dimension $n$** (Kobos--Varivoda 2026, Conjecture 1.2):
for every $n \times n$ complex matrix $a$ with $\|a_{i, j}\| \le 1$, there exists a unimodular
vector $x \in \mathbb{C}^n$ ($\|x_j\| = 1$) such that
$\bigl\|\sum_{j} x_j \overline{a_{i, j}}\bigr\| \le \sqrt{n}$ for every $i$. -/
def ComplexSpencerConjectureAt (n : ℕ) : Prop :=
  ∀ a : Fin n → Fin n → ℂ, (∀ i j, ‖a i j‖ ≤ 1) →
    ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ ∀ i, ‖∑ j, x j * star (a i j)‖ ≤ √n

/-- Explicit definitional formula for `Discrepancy.ComplexSpencerConjectureAt`. -/
lemma complexSpencerConjectureAt_def (n : ℕ) :
    ComplexSpencerConjectureAt n =
      (∀ a : Fin n → Fin n → ℂ, (∀ i j, ‖a i j‖ ≤ 1) →
        ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ ∀ i, ‖∑ j, x j * star (a i j)‖ ≤ √n) := rfl

/-- Characterization of `Discrepancy.ComplexSpencerConjectureAt`. -/
@[simp, grind =] lemma complexSpencerConjectureAt_iff {n : ℕ} :
    ComplexSpencerConjectureAt n ↔
      ∀ a : Fin n → Fin n → ℂ, (∀ i j, ‖a i j‖ ≤ 1) →
        ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ ∀ i, ‖∑ j, x j * star (a i j)‖ ≤ √n := Iff.rfl

/-- **The Complex Spencer Conjecture** (Kobos--Varivoda 2026, Conjecture 1.2):
`ComplexSpencerConjectureAt n` holds for all $n \ge 1$. -/
def ComplexSpencerConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ComplexSpencerConjectureAt n

/-- Explicit definitional formula for `Discrepancy.ComplexSpencerConjecture`. -/
lemma complexSpencerConjecture_def :
    ComplexSpencerConjecture = (∀ n : ℕ, 1 ≤ n → ComplexSpencerConjectureAt n) := rfl

/-- Characterization of `Discrepancy.ComplexSpencerConjecture`. -/
@[simp, grind =] lemma complexSpencerConjecture_iff :
    ComplexSpencerConjecture ↔ ∀ n : ℕ, 1 ≤ n → ComplexSpencerConjectureAt n := Iff.rfl

/-- Equivalence between entrywise norm bounds `‖a i j‖ ≤ 1` and `PiLp ⊤` row-norm bounds
`‖WithLp.toLp ⊤ (a i)‖ ≤ 1`. -/
lemma forall_norm_le_one_iff_norm_toLp_top {ι κ : Type*} [Fintype κ] {a : ι → κ → ℂ} :
    (∀ i, ‖WithLp.toLp ⊤ (a i)‖ ≤ 1) ↔ ∀ i j, ‖a i j‖ ≤ 1 := by
  simp [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]

/-- `PiLp ⊤` row-norm formulation of `Discrepancy.ComplexSpencerConjectureAt`. -/
theorem complexSpencerConjectureAt_iff_piLp_top {n : ℕ} :
    ComplexSpencerConjectureAt n ↔
      ∀ a : Fin n → Fin n → ℂ, (∀ i, ‖WithLp.toLp ⊤ (a i)‖ ≤ 1) →
        ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ ∀ i, ‖∑ j, x j * star (a i j)‖ ≤ √n := by
  simp only [complexSpencerConjectureAt_iff, forall_norm_le_one_iff_norm_toLp_top]

/-- Full `PiLp ⊤` formulation of `Discrepancy.ComplexSpencerConjectureAt`, expressing both row
bounds and discrepancy output via `WithLp.toLp ⊤`. -/
theorem complexSpencerConjectureAt_iff_norm_toLp_top {n : ℕ} :
    ComplexSpencerConjectureAt n ↔
      ∀ a : Fin n → Fin n → ℂ, (∀ i, ‖WithLp.toLp ⊤ (a i)‖ ≤ 1) →
        ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧
          ‖WithLp.toLp ⊤ (fun i ↦ ∑ j, x j * star (a i j))‖ ≤ √n := by
  simp only [complexSpencerConjectureAt_iff_piLp_top, PiLp.norm_toLp,
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg n)]

/-- `PiLp ⊤` row-norm formulation of `Discrepancy.ComplexSpencerConjecture`. -/
theorem complexSpencerConjecture_iff_piLp_top :
    ComplexSpencerConjecture ↔
      ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → Fin n → ℂ, (∀ i, ‖WithLp.toLp ⊤ (a i)‖ ≤ 1) →
        ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ ∀ i, ‖∑ j, x j * star (a i j)‖ ≤ √n :=
  forall₂_congr fun _ _ ↦ complexSpencerConjectureAt_iff_piLp_top

end Conjecture

/-! ### Section 2: Unconditional Base Cases and Sharpness Witnesses -/

section BaseCases

/-- Vacuous base case $n = 0$ of `Discrepancy.ComplexSpencerConjectureAt`. -/
theorem complexSpencerConjectureAt_zero : ComplexSpencerConjectureAt 0 :=
  fun _ _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩

/-- Unconditional base case $n = 1$ of `Discrepancy.ComplexSpencerConjectureAt`. -/
theorem complexSpencerConjectureAt_one : ComplexSpencerConjectureAt 1 := by
  intro a ha
  refine ⟨fun _ ↦ 1, fun _ ↦ norm_one, fun i ↦ ?_⟩
  simpa using ha i 0

private lemma complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.ofReal_pow] using Complex.mul_conj' z

private lemma complex_mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [complex_mul_star, Complex.ofReal_re]

private lemma complex_norm_sq_add_mul (z u w : ℂ) :
    ‖z + u * w‖ ^ 2 = ‖z‖ ^ 2 + ‖u‖ ^ 2 * ‖w‖ ^ 2 + 2 * (u * (w * star z)).re := by
  have h1 : ((‖z + u * w‖ ^ 2 : ℝ) : ℂ) = (z + u * w) * star (z + u * w) :=
    (complex_mul_star (z + u * w)).symm
  have h2 : (z + u * w) * star (z + u * w) =
      z * star z + (u * star u) * (w * star w) + (u * (w * star z) + star (u * (w * star z))) := by
    simp only [star_add, star_mul, star_star]
    ring
  have hre := congrArg Complex.re (h1.trans h2)
  have hprod : ((u * star u) * (w * star w)).re = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hstar_re : (star (u * (w * star z))).re = (u * (w * star z)).re := Complex.conj_re _
  simp only [Complex.ofReal_re, Complex.add_re, hprod, complex_mul_star_re, hstar_re] at hre
  linarith

private noncomputable def unitDir (c : ℂ) : ℂ :=
  if c = 0 then 0 else star c / (‖c‖ : ℂ)

private lemma norm_unitDir_of_ne_zero {c : ℂ} (hc : c ≠ 0) : ‖unitDir c‖ = 1 := by
  simp [unitDir, hc, Complex.norm_real]

private lemma norm_unitDir_le_one (c : ℂ) : ‖unitDir c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [unitDir, hc]
  · exact (norm_unitDir_of_ne_zero hc).le

private lemma re_mul_eq_norm_mul_re_star_unitDir (c u : ℂ) :
    (u * c).re = ‖c‖ * (u * star (unitDir c)).re := by
  by_cases hc : c = 0
  · simp [hc]
  · have hstar : star (unitDir c) = c / (‖c‖ : ℂ) := by
      simp [unitDir, hc, div_eq_mul_inv, Complex.conj_ofReal]
    have hmul : (‖c‖ : ℂ) * (u * star (unitDir c)) = u * c := by
      have hc0 : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      rw [hstar]
      field_simp [hc0]
    have hre := congrArg Complex.re hmul.symm
    simpa [Complex.re_ofReal_mul] using hre

private lemma exists_unimodular_re_mul_nonpos (c₀ c₁ : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u * c₀).re ≤ 0 ∧ (u * c₁).re ≤ 0 := by
  let p₀ : ℂ := unitDir c₀
  let p₁ : ℂ := unitDir c₁
  by_cases hs : p₀ + p₁ = 0
  · by_cases h0 : p₀ = 0
    · have hc₀ : c₀ = 0 := by
        by_contra hne
        have hnorm := norm_unitDir_of_ne_zero hne
        simp [p₀, h0] at hnorm
      have h1 : p₁ = 0 := by simpa [h0] using hs
      have hc₁ : c₁ = 0 := by
        by_contra hne
        have hnorm := norm_unitDir_of_ne_zero hne
        simp [p₁, h1] at hnorm
      exact ⟨1, norm_one, by simp [hc₀], by simp [hc₁]⟩
    · have hc₀ : c₀ ≠ 0 := fun h ↦ h0 (by simp [p₀, unitDir, h])
      have hp0_norm : ‖p₀‖ = 1 := norm_unitDir_of_ne_zero hc₀
      have hI_re : (Complex.I * p₀ * star p₀).re = 0 := by
        rw [mul_assoc, complex_mul_star, Complex.I_mul, Complex.ofReal_im, Complex.ofReal_re]
        simp
      refine ⟨Complex.I * p₀, by simp [hp0_norm], ?_, ?_⟩
      · rw [re_mul_eq_norm_mul_re_star_unitDir]
        change ‖c₀‖ * (Complex.I * p₀ * star p₀).re ≤ 0
        rw [hI_re, mul_zero]
      · rw [re_mul_eq_norm_mul_re_star_unitDir]
        have hp1_eq : p₁ = -p₀ := eq_neg_of_add_eq_zero_right hs
        change ‖c₁‖ * (Complex.I * p₀ * star p₁).re ≤ 0
        rw [hp1_eq, star_neg, mul_neg, Complex.neg_re, hI_re, neg_zero, mul_zero]
  · refine ⟨-(p₀ + p₁) / (‖p₀ + p₁‖ : ℂ), ?_, ?_, ?_⟩
    · rw [norm_div, norm_neg, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hs)]
    · rw [re_mul_eq_norm_mul_re_star_unitDir]
      have hrew : (-(p₀ + p₁) / (‖p₀ + p₁‖ : ℂ) * star p₀).re =
          -(‖p₀ + p₁‖)⁻¹ * (p₀ * star p₀ + p₁ * star p₀).re := by
        have hcmul : -(p₀ + p₁) / (‖p₀ + p₁‖ : ℂ) * star p₀ =
            ((-(‖p₀ + p₁‖)⁻¹ : ℝ) : ℂ) * (p₀ * star p₀ + p₁ * star p₀) := by
          push_cast; ring
        rw [hcmul, Complex.re_ofReal_mul]
      have hdot : 0 ≤ (p₀ * star p₀ + p₁ * star p₀).re := by
        by_cases hc₀ : c₀ = 0
        · simp [p₀, unitDir, hc₀]
        · have hp0_norm : ‖p₀‖ = 1 := norm_unitDir_of_ne_zero hc₀
          have h10 : -(1 : ℝ) ≤ (p₁ * star p₀).re := by
            have hle : |(p₁ * star p₀).re| ≤ ‖p₁ * star p₀‖ := Complex.abs_re_le_norm _
            have hn : ‖p₁ * star p₀‖ ≤ 1 := by
              rw [norm_mul, norm_star, hp0_norm, mul_one]
              exact norm_unitDir_le_one c₁
            linarith [(abs_le.mp (hle.trans hn)).1]
          rw [Complex.add_re, complex_mul_star_re, hp0_norm]
          linarith
      change ‖c₀‖ * (-(p₀ + p₁) / (‖p₀ + p₁‖ : ℂ) * star p₀).re ≤ 0
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hdot)
    · rw [re_mul_eq_norm_mul_re_star_unitDir]
      have hrew : (-(p₀ + p₁) / (‖p₀ + p₁‖ : ℂ) * star p₁).re =
          -(‖p₀ + p₁‖)⁻¹ * (p₁ * star p₁ + p₀ * star p₁).re := by
        have hcmul : -(p₀ + p₁) / (‖p₀ + p₁‖ : ℂ) * star p₁ =
            ((-(‖p₀ + p₁‖)⁻¹ : ℝ) : ℂ) * (p₁ * star p₁ + p₀ * star p₁) := by
          push_cast; ring
        rw [hcmul, Complex.re_ofReal_mul]
      have hdot : 0 ≤ (p₁ * star p₁ + p₀ * star p₁).re := by
        by_cases hc₁ : c₁ = 0
        · simp [p₁, unitDir, hc₁]
        · have hp1_norm : ‖p₁‖ = 1 := norm_unitDir_of_ne_zero hc₁
          have h01 : -(1 : ℝ) ≤ (p₀ * star p₁).re := by
            have hle : |(p₀ * star p₁).re| ≤ ‖p₀ * star p₁‖ := Complex.abs_re_le_norm _
            have hn : ‖p₀ * star p₁‖ ≤ 1 := by
              rw [norm_mul, norm_star, hp1_norm, mul_one]
              exact norm_unitDir_le_one c₀
            linarith [(abs_le.mp (hle.trans hn)).1]
          rw [Complex.add_re, complex_mul_star_re, hp1_norm]
          linarith
      change ‖c₁‖ * (-(p₀ + p₁) / (‖p₀ + p₁‖ : ℂ) * star p₁).re ≤ 0
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hdot)

/-- Unconditional base case $n = 2$ of `Discrepancy.ComplexSpencerConjectureAt`. -/
theorem complexSpencerConjectureAt_two : ComplexSpencerConjectureAt 2 := by
  intro a ha
  obtain ⟨u, hu_norm, hu0, hu1⟩ :=
    exists_unimodular_re_mul_nonpos (star (a 0 1) * star (star (a 0 0)))
      (star (a 1 1) * star (star (a 1 0)))
  refine ⟨fun j ↦ if j = 0 then 1 else u, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> simp [hu_norm]
  · rw [Fin.sum_univ_two]
    have hrow : ‖star (a i 0) + u * star (a i 1)‖ ^ 2 ≤ 2 := by
      rw [complex_norm_sq_add_mul, hu_norm, one_pow, one_mul]
      have h0 : ‖star (a i 0)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simpa using ha i 0)
      have h1 : ‖star (a i 1)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simpa using ha i 1)
      by_cases hi : i = 0
      · subst hi; linarith
      · have hi1 : i = 1 := by omega
        subst hi1; linarith
    have hle : ‖(if (0 : Fin 2) = 0 then 1 else u) * star (a i 0) +
        (if (1 : Fin 2) = 0 then 1 else u) * star (a i 1)‖ ≤ √(2 : ℝ) := by
      simpa using Real.le_sqrt_of_sq_le hrow
    simpa using hle

/-- Sharpness witness at $n = 1$: the $1 \times 1$ matrix $a_{0, 0} = 1$ satisfies $\|a_{i,j}\| \le
1$, and every unimodular vector $x$ achieves exact discrepancy $\sqrt{1}$. -/
theorem complexSpencerConjectureAt_one_sharp :
    ∃ a : Fin 1 → Fin 1 → ℂ, (∀ i j, ‖a i j‖ ≤ 1) ∧
      ∀ x : Fin 1 → ℂ, (∀ j, ‖x j‖ = 1) →
        ∀ i, ‖∑ j, x j * star (a i j)‖ = √((1 : ℕ) : ℝ) := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ by simp, fun x hx i ↦ ?_⟩
  simp [hx 0]

/-- Tightness of the $\sqrt{n}$ bound at $n = 1$: no strictly smaller constant than $\sqrt{1}$
holds uniformly across $1 \times 1$ unit-entry complex matrices. -/
theorem not_complexSpencerConjectureAt_one_lt :
    ¬ ∀ a : Fin 1 → Fin 1 → ℂ, (∀ i j, ‖a i j‖ ≤ 1) →
      ∃ x : Fin 1 → ℂ, (∀ j, ‖x j‖ = 1) ∧ ∀ i, ‖∑ j, x j * star (a i j)‖ < √((1 : ℕ) : ℝ) := by
  intro h
  obtain ⟨a, ha, heq⟩ := complexSpencerConjectureAt_one_sharp
  obtain ⟨x, hx, hlt⟩ := h a ha
  exact (lt_irrefl _) ((heq x hx 0) ▸ hlt 0)

end BaseCases

/-! ### Section 3: Complex Hadamard Lower Bounds and Conditional Optimality -/

section HadamardLowerBound

/-- Every entry of a complex Hadamard matrix (`Matrix.IsHadamard`) has norm $1$. -/
lemma isHadamard_complex_norm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (i j : ι) : ‖H i j‖ = 1 := by
  have hunit : H i j * star (H i j) = 1 := Unitary.coe_mul_star_self ⟨H i j, hH.apply_mem i j⟩
  have hsq : ‖H i j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hunit
    rw [complex_mul_star_re] at hre
    simpa using hre
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (H i j)])

/-- **Parseval identity for complex Hadamard matrices**: for any complex Hadamard matrix
$H \in M_\iota(\mathbb{C})$ and any unimodular vector $x : \iota \to \mathbb{C}$,
$\sum_{i \in \iota} \bigl\|\sum_{j \in \iota} x_j \overline{H_{i, j}}\bigr\|^2 = |\iota|^2$. -/
theorem sum_norm_sq_eq_hadamard_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHadamard) {x : ι → ℂ} (hx : ∀ j, ‖x j‖ = 1) :
    ∑ i : ι, ‖∑ j : ι, x j * star (H i j)‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 := by
  have hC : (∑ i : ι, (‖∑ j : ι, x j * star (H i j)‖ ^ 2 : ℂ)) =
      (Fintype.card ι : ℂ) ^ 2 := by
    calc
      (∑ i : ι, (‖∑ j : ι, x j * star (H i j)‖ ^ 2 : ℂ))
        = ∑ i : ι, (∑ j₁ : ι, x j₁ * star (H i j₁)) * star (∑ j₂ : ι, x j₂ * star (H i j₂)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Complex.ofReal_pow]
            exact (complex_mul_star _).symm
      _ = ∑ i : ι, ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * star (x j₂) * (star (H i j₁) * H i j₂) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [star_mul, star_star]; ring
      _ = ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * star (x j₂) * ∑ i : ι, star (H i j₁) * H i j₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * star (x j₂) * ((H.conjTranspose * H) j₁ j₂) := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = ∑ j₁ : ι, ∑ j₂ : ι, x j₁ * star (x j₂) *
            (if j₁ = j₂ then (Fintype.card ι : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [hH.conjTranspose_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            split_ifs <;> simp
      _ = ∑ j₁ : ι, x j₁ * star (x j₁) * (Fintype.card ι : ℂ) := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            simp
      _ = ∑ _j₁ : ι, (Fintype.card ι : ℂ) := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            have hxj : x j₁ * star (x j₁) = 1 := by
              rw [complex_mul_star, hx j₁, one_pow, Complex.ofReal_one]
            rw [hxj, one_mul]
      _ = (Fintype.card ι : ℂ) ^ 2 := by
            simp [sq]
  have hre := congrArg Complex.re hC
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    Complex.ofReal_re] using hre

/-- **Unconditional complex Hadamard lower bound** (general `[Fintype ι]`): for any nonempty
complex Hadamard matrix $H \in M_\iota(\mathbb{C})$ and any unimodular vector
$x : \iota \to \mathbb{C}$, there exists a row $i \in \iota$ with
$\sqrt{|\iota|} \le \bigl\|\sum_{j} x_j \overline{H_{i, j}}\bigr\|$. -/
theorem hadamard_complex_discrepancy_ge_sqrt_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) {x : ι → ℂ} (hx : ∀ j, ‖x j‖ = 1) :
    ∃ i : ι, √(Fintype.card ι : ℝ) ≤ ‖∑ j : ι, x j * star (H i j)‖ := by
  by_contra! hlt
  have hsq_lt : ∀ i : ι, ‖∑ j : ι, x j * star (H i j)‖ ^ 2 < (Fintype.card ι : ℝ) := by
    intro i
    have hi := hlt i
    have hnonneg : 0 ≤ ‖∑ j : ι, x j * star (H i j)‖ := norm_nonneg _
    have hmul := mul_self_lt_mul_self hnonneg hi
    rw [← sq, Real.mul_self_sqrt (Nat.cast_nonneg _)] at hmul
    exact hmul
  have hsum_lt : ∑ i : ι, ‖∑ j : ι, x j * star (H i j)‖ ^ 2 <
      ∑ _i : ι, (Fintype.card ι : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hsq_lt i
  rw [sum_norm_sq_eq_hadamard_complex hH hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← sq] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Unconditional complex Hadamard lower bound**: for any $n \ge 1$, any complex Hadamard matrix
$H \in M_n(\mathbb{C})$, and any unimodular vector $x : \mathrm{Fin}\,n \to \mathbb{C}$, there
exists $i \in \mathrm{Fin}\,n$ with
$\sqrt{n} \le \bigl\|\sum_{j} x_j \overline{H_{i, j}}\bigr\|$. -/
theorem hadamard_complex_discrepancy_ge_sqrt {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) {x : Fin n → ℂ} (hx : ∀ j, ‖x j‖ = 1) :
    ∃ i : Fin n, √(n : ℝ) ≤ ‖∑ j : Fin n, x j * star (H i j)‖ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using hadamard_complex_discrepancy_ge_sqrt_fintype hH hx

/-- Explicit $2 \times 2$ complex Hadamard matrix
$\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
def hadamardMatrixTwoComplex : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Explicit evaluation of `Discrepancy.hadamardMatrixTwoComplex`. -/
lemma hadamardMatrixTwoComplex_apply (i j : Fin 2) :
    hadamardMatrixTwoComplex i j = if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- `Discrepancy.hadamardMatrixTwoComplex` is a complex Hadamard matrix. -/
lemma isHadamard_hadamardMatrixTwoComplex : hadamardMatrixTwoComplex.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hadamardMatrixTwoComplex_apply, Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMatrixTwoComplex_apply, one_add_one_eq_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMatrixTwoComplex_apply, one_add_one_eq_two]

/-- Non-vacuity and $n = 2$ sharpness witness: `Discrepancy.hadamardMatrixTwoComplex` satisfies
$\|H_{i,j}\| \le 1$, and every unimodular vector $x$ incurs discrepancy at least $\sqrt{2}$ on some
row of $H$. -/
lemma exists_hadamard_complex_discrepancy_ge_sqrt_two :
    (∀ i j, ‖hadamardMatrixTwoComplex i j‖ ≤ 1) ∧
      ∀ x : Fin 2 → ℂ, (∀ j, ‖x j‖ = 1) →
        ∃ i : Fin 2, √((2 : ℕ) : ℝ) ≤ ‖∑ j, x j * star (hadamardMatrixTwoComplex i j)‖ :=
  ⟨fun i j ↦ (isHadamard_complex_norm_eq_one isHadamard_hadamardMatrixTwoComplex i j).le,
    fun _ hx ↦ hadamard_complex_discrepancy_ge_sqrt (by decide)
      isHadamard_hadamardMatrixTwoComplex hx⟩

/-- Conditional optimality of `Discrepancy.ComplexSpencerConjectureAt`: assuming
`ComplexSpencerConjectureAt n` for $n \ge 1$, every complex Hadamard matrix $H \in M_n(\mathbb{C})$
admits a unimodular vector achieving discrepancy at most $\sqrt{n}$ on all rows and exact equality
$\sqrt{n}$ on at least one row. -/
theorem exists_unimodular_eq_sqrt_hadamard_of_complexSpencerConjectureAt {n : ℕ} (hn : 1 ≤ n)
    (h : ComplexSpencerConjectureAt n) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) :
    ∃ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) ∧ (∀ i, ‖∑ j, x j * star (H i j)‖ ≤ √n) ∧
      ∃ i, ‖∑ j, x j * star (H i j)‖ = √n := by
  obtain ⟨x, hx, hle⟩ := h H fun i j ↦ (isHadamard_complex_norm_eq_one hH i j).le
  obtain ⟨i, hge⟩ := hadamard_complex_discrepancy_ge_sqrt hn hH hx
  exact ⟨x, hx, hle, i, le_antisymm (hle i) hge⟩

end HadamardLowerBound

end Discrepancy
