module

public import Mathlib.NumberTheory.Height.NumberField

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import PaperLib.NumberTheory.Transcendental.Baker
import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.NumberField

/-!
# Matveev's Theorem for Linear Forms in Three Logarithms (Theorem 2.1 Specialization)

This module formalizes Matveev's explicit lower bound (Matveev 2000, Theorem 2.1; Mignotte–Voutier
2024 specialization for three logarithms) for nonvanishing linear forms $\Lambda = b_1 \ell_1 +
b_2 \ell_2 + b_3 \ell_3$ in logarithms of algebraic numbers over a number field $K \subset
\mathbb{C}$ of degree $D = [K : \mathbb{Q}]$ with $\chi = [\mathbb{R}(K) : \mathbb{R}] \in
\{1, 2\}$.

Unlike the $30^{t+3} t^{4.5}$ relaxation of Bugeaud–Mignotte–Siksek (2006)
(`PaperLib.Real.matveev_linearForm_log`), Theorem 2.1 at $n = 3$ retains the sharper structural
factor $\kappa_1(D, \chi) = \frac{5 \cdot 16^5}{6\chi} e^3 (7 + 2\chi) (3e / 2)^\chi
(26.25 + \log(D^2 \log(e D)))$ together with $\log(1.5 e D B \log(e D))$.

## Main declarations

- `PaperLib.Complex.matveevThreeKappa`, `PaperLib.Complex.matveevThreeLowerBoundRHS`,
  `PaperLib.Complex.matveevRealIndex`, `PaperLib.Complex.SatisfiesMatveevThreeBound`,
  `PaperLib.Real.SatisfiesMatveevThreeBound`: explicit three-logarithm Matveev constants,
  real-embedding index, and predicates (proved under standard Lean axioms).
- `PaperLib.Complex.matveev_three_logs`: canonical `megatheorem` stating Matveev (2000),
  Theorem 2.1 for three $\mathbb{Q}$-linearly independent logarithms over any finite-degree
  intermediate field $K \subseteq \mathbb{C}$.
- `PaperLib.Real.satisfiesMatveevThreeBound_rank_one`,
  `PaperLib.Real.satisfiesMatveevThreeBound_two_three_five`,
  `PaperLib.Real.exists_not_satisfiesMatveevThreeBound_transcendental`,
  `PaperLib.Real.exists_not_satisfiesMatveevThreeBound_zero_first_coeff`,
  `PaperLib.Real.exists_matveevThree_linearForm_eq_zero`: unconditional proofs under standard Lean
  axioms for the rank-$1$ case ($b_2 = b_3 = 0$), a concrete $(2, 3, 5)$ witness, and
  hypothesis-sharpness counterexamples dropping algebraicity, $b_1 \ne 0$, or
  $\mathbb{Q}$-linear independence.
- `PaperLib.Complex.matveev_three_logs_adjoin`,
  `PaperLib.Complex.matveev_three_logs_mignotteVoutier`, `PaperLib.Real.matveev_three_logs`,
  `PaperLib.Real.satisfiesMatveevThreeBound_of_matveev`,
  `PaperLib.Real.mul_log_sub_log_lt_of_matveevThree`: `@[megatheorem_corollary]` consequences for
  adjoined fields $\mathbb{Q}(\alpha_1, \alpha_2, \alpha_3)$, norm lower bounds, positive real
  bases, and exponential-elimination bounds.
-/

public section

namespace PaperLib.Complex

/-! ### Constants, Predicates, and API Under Standard Lean Axioms -/

/-- Structural constant
$\kappa_1(D, \chi) = \frac{5 \cdot 16^5}{6\chi} e^3 (7 + 2\chi) \left(\frac{3e}{2}\right)^\chi
(26.25 + \log(D^2 \log(e D)))$ in Matveev's Theorem 2.1 for three logarithms over a number field
of degree $D$ and real-embedding index $\chi \in \{1, 2\}$. -/
@[expose] noncomputable def matveevThreeKappa (D χ : ℕ) : ℝ :=
  ((5 * (16 : ℝ) ^ 5) / (6 * (χ : ℝ))) * (Real.exp 1) ^ 3 * (7 + 2 * (χ : ℝ)) *
    ((3 * Real.exp 1 / 2) ^ χ) *
    (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))))

/-- Defining formula for `PaperLib.Complex.matveevThreeKappa`. -/
theorem matveevThreeKappa_def (D χ : ℕ) :
    matveevThreeKappa D χ =
      ((5 * (16 : ℝ) ^ 5) / (6 * (χ : ℝ))) * (Real.exp 1) ^ 3 * (7 + 2 * (χ : ℝ)) *
        ((3 * Real.exp 1 / 2) ^ χ) *
        (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)))) := rfl

/-- At `χ = 0`, `PaperLib.Complex.matveevThreeKappa D 0` equals `0` by totalized division. -/
@[simp, grind =]
theorem matveevThreeKappa_zero_right (D : ℕ) : matveevThreeKappa D 0 = 0 := by
  simp [matveevThreeKappa_def]

/-- Positivity of `PaperLib.Complex.matveevThreeKappa` for $D \ge 1$ and $\chi \ge 1$. -/
theorem matveevThreeKappa_pos {D χ : ℕ} (hD : 1 ≤ D) (hχ : 1 ≤ χ) :
    0 < matveevThreeKappa D χ := by
  rw [matveevThreeKappa_def]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := Nat.cast_pos.mpr hχ
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have heD : Real.exp 1 ≤ Real.exp 1 * (D : ℝ) := le_mul_of_one_le_right (by positivity) hD1
  have hlog_eD : 1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (D : ℝ)) := Real.log_le_log (Real.exp_pos 1) heD
  have hprod_ge : 1 ≤ (D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) hlog_eD
  have hlog_nn : 0 ≤ Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))) :=
    Real.log_nonneg hprod_ge
  positivity

/-- Explicit magnitude
$M_3(D, \chi, A, B) = \kappa_1(D, \chi) D^2 A_0 A_1 A_2 \log(1.5 e D B \log(e D))$
in Matveev's Theorem 2.1 for three logarithms. -/
@[expose] noncomputable def matveevThreeLowerBoundRHS (D χ : ℕ) (A : Fin 3 → ℝ) (B : ℝ) : ℝ :=
  matveevThreeKappa D χ * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 *
    Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)))

/-- Defining formula for `PaperLib.Complex.matveevThreeLowerBoundRHS`. -/
theorem matveevThreeLowerBoundRHS_def (D χ : ℕ) (A : Fin 3 → ℝ) (B : ℝ) :
    matveevThreeLowerBoundRHS D χ A B =
      matveevThreeKappa D χ * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 *
        Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := rfl

/-- At `D = 0`, `PaperLib.Complex.matveevThreeLowerBoundRHS 0 χ A B` vanishes. -/
@[simp, grind =]
theorem matveevThreeLowerBoundRHS_zero_degree (χ : ℕ) (A : Fin 3 → ℝ) (B : ℝ) :
    matveevThreeLowerBoundRHS 0 χ A B = 0 := by
  simp [matveevThreeLowerBoundRHS_def]

/-- At `χ = 0`, `PaperLib.Complex.matveevThreeLowerBoundRHS D 0 A B` vanishes. -/
@[simp, grind =]
theorem matveevThreeLowerBoundRHS_zero_chi (D : ℕ) (A : Fin 3 → ℝ) (B : ℝ) :
    matveevThreeLowerBoundRHS D 0 A B = 0 := by
  simp [matveevThreeLowerBoundRHS_def]

/-- Positivity of `PaperLib.Complex.matveevThreeLowerBoundRHS` when $D \ge 1$, $\chi \ge 1$,
$A_j > 0$, and $B \ge 1$. -/
theorem matveevThreeLowerBoundRHS_pos {D χ : ℕ} (hD : 1 ≤ D) (hχ : 1 ≤ χ)
    {A : Fin 3 → ℝ} (hA : ∀ j, 0 < A j) {B : ℝ} (hB : 1 ≤ B) :
    0 < matveevThreeLowerBoundRHS D χ A B := by
  rw [matveevThreeLowerBoundRHS_def]
  have hκ := matveevThreeKappa_pos hD hχ
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have heD : Real.exp 1 ≤ Real.exp 1 * (D : ℝ) := le_mul_of_one_le_right (by positivity) hD1
  have hlog_eD : 1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (D : ℝ)) := Real.log_le_log (Real.exp_pos 1) heD
  have harg : 1 < 1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) := by
    have h1 : 3 < 1.5 * Real.exp 1 := by linarith
    have h2 : 1 < (1.5 * Real.exp 1) * (D : ℝ) := by nlinarith
    have h3 : 1 < 1.5 * Real.exp 1 * (D : ℝ) * B := by nlinarith
    nlinarith
  have hlog_arg : 0 < Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) :=
    Real.log_pos harg
  have hA0 := hA 0
  have hA1 := hA 1
  have hA2 := hA 2
  positivity

/-- Lower-bound predicate for complex three-logarithm linear forms:
$-M_3(D, \chi, A, B) < \log \|\sum_{j=0}^2 b_j \ell_j\|$. -/
@[expose] def SatisfiesMatveevThreeBound (D χ : ℕ) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) : Prop :=
  -matveevThreeLowerBoundRHS D χ A B < Real.log ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖

/-- Unfolding characterization of `PaperLib.Complex.SatisfiesMatveevThreeBound`. -/
@[simp, grind =]
theorem satisfiesMatveevThreeBound_iff (D χ : ℕ) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) :
    SatisfiesMatveevThreeBound D χ ℓ b A B ↔
      -matveevThreeLowerBoundRHS D χ A B < Real.log ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖ :=
  Iff.rfl

/-- Increasing any parameter `A j` preserves `PaperLib.Complex.SatisfiesMatveevThreeBound` when
$D \ge 1$, $\chi \ge 1$, $B \ge 1$, and $A_j > 0$. -/
theorem SatisfiesMatveevThreeBound.mono_A {D χ : ℕ} (hD : 1 ≤ D) (hχ : 1 ≤ χ)
    {ℓ : Fin 3 → ℂ} {b : Fin 3 → ℤ} {A A' : Fin 3 → ℝ} {B : ℝ}
    (hA : ∀ j, 0 < A j) (hAA' : ∀ j, A j ≤ A' j) (hB : 1 ≤ B)
    (h : SatisfiesMatveevThreeBound D χ ℓ b A B) :
    SatisfiesMatveevThreeBound D χ ℓ b A' B := by
  rw [satisfiesMatveevThreeBound_iff] at h ⊢
  have hκ := (matveevThreeKappa_pos hD hχ).le
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have heD : Real.exp 1 ≤ Real.exp 1 * (D : ℝ) := le_mul_of_one_le_right (by positivity) hD1
  have hlog_eD : 1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (D : ℝ)) := Real.log_le_log (Real.exp_pos 1) heD
  have harg : 1 ≤ 1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) := by
    have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
    have h1 : (1 : ℝ) ≤ 1.5 * Real.exp 1 := by linarith
    have h2 : (1 : ℝ) ≤ (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hB) hlog_eD
    simpa [mul_assoc] using one_le_mul_of_one_le_of_one_le h1 h2
  have hlog_nn : 0 ≤ Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) :=
    Real.log_nonneg harg
  have hA0 := (hA 0).le
  have hA1 := (hA 1).le
  have hA2 := (hA 2).le
  have hA'0 := hA0.trans (hAA' 0)
  have hA'1 := hA1.trans (hAA' 1)
  have hle : matveevThreeLowerBoundRHS D χ A B ≤ matveevThreeLowerBoundRHS D χ A' B := by
    rw [matveevThreeLowerBoundRHS_def, matveevThreeLowerBoundRHS_def]
    gcongr
    · exact hAA' 0
    · exact hAA' 1
    · exact hAA' 2
  linarith

/-- Real-embedding index $\chi = [\mathbb{R}(K) : \mathbb{R}] \in \{1, 2\}$ of a complex
intermediate field $K \subseteq \mathbb{C}$: `1` when $K \subseteq \mathbb{R}$, and `2` otherwise.
-/
@[expose] noncomputable def matveevRealIndex (K : IntermediateField ℚ ℂ) : ℕ := by
  classical
  exact if ∀ x ∈ K, (x : ℂ).im = 0 then 1 else 2

/-- `PaperLib.Complex.matveevRealIndex K = 1` whenever every element of `K` is real. -/
theorem matveevRealIndex_eq_one {K : IntermediateField ℚ ℂ}
    (h : ∀ x ∈ K, (x : ℂ).im = 0) : matveevRealIndex K = 1 := by
  rw [matveevRealIndex]
  split_ifs
  rfl

/-- `PaperLib.Complex.matveevRealIndex K = 2` whenever `K` contains a non-real element. -/
theorem matveevRealIndex_eq_two {K : IntermediateField ℚ ℂ}
    (h : ¬ ∀ x ∈ K, (x : ℂ).im = 0) : matveevRealIndex K = 2 := by
  rw [matveevRealIndex]
  split_ifs
  rfl

/-- `PaperLib.Complex.matveevRealIndex K` is always at least `1`. -/
theorem one_le_matveevRealIndex (K : IntermediateField ℚ ℂ) : 1 ≤ matveevRealIndex K := by
  rw [matveevRealIndex]
  split_ifs <;> norm_num

/-! ### Matveev's Theorem 2.1 for Three Logarithms (Canonical Megatheorem) -/

/-- **Matveev's Theorem 2.1 for linear forms in three logarithms**: for any finite-degree
intermediate field $K \subseteq \mathbb{C}$ of degree $D = [K : \mathbb{Q}]$ and real-embedding
index $\chi = [\mathbb{R}(K) : \mathbb{R}] \in \{1, 2\}$, nonzero elements
$\alpha_0, \alpha_1, \alpha_2 \in K \setminus \{0\}$, $\mathbb{Q}$-linearly independent complex
logarithms $\ell_j \in \mathbb{C}$ with $\exp(\ell_j) = \alpha_j$, integer exponents
$b_0, b_1, b_2 \in \mathbb{Z}$ with $b_0 \ne 0$, and real parameters $A_0, A_1, A_2, B$
satisfying $A_j \ge \max\{D\, h(\alpha_j), \lVert \ell_j \rVert, 0.16\}$ and
$B \ge \max_j \lvert b_j \rvert A_j / A_0$, one has
\[
  \log \lVert \Lambda \rVert > -M_3(D, \chi, A, B),
  \qquad \Lambda = b_0 \ell_0 + b_1 \ell_1 + b_2 \ell_2.
\]

References:
- E. M. Matveev (2000), *An explicit lower bound for a homogeneous rational linear form in
  logarithms of algebraic numbers. II*, Izv. Math. 64(6), 1217–1269, Theorem 2.1 ($n = 3$, using
  $20.2 + \log(3^{5.5}) \le 26.25$).
- M. Mignotte and P. Voutier (2024), *A kit for linear forms in three logarithms*,
  Math. Comp. 93(348), 1903–1951, Theorem 2.1. -/
megatheorem matveev_three_logs
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (α : Fin 3 → K) (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hα₀ : ∀ j : Fin 3, (α j : ℂ) ≠ 0)
    (hℓ : ∀ j : Fin 3, Complex.exp (ℓ j) = (α j : ℂ))
    (hℓ_li : LinearIndependent ℚ ℓ)
    (hb₀ : b 0 ≠ 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (α j : ℂ))
        (max ‖ℓ j‖ 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    -matveevThreeLowerBoundRHS (Module.finrank ℚ K) (matveevRealIndex K) A B <
      Real.log ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖

end PaperLib.Complex

namespace PaperLib.Real

/-- Lower-bound predicate for real three-logarithm linear forms:
$-M_3(D, 1, A, B) < \log \lvert \sum_{j=0}^2 b_j \log \gamma_j \rvert$. -/
@[expose] def SatisfiesMatveevThreeBound (D : ℕ) (γ : Fin 3 → ℝ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) : Prop :=
  -Complex.matveevThreeLowerBoundRHS D 1 A B <
    Real.log |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j)|

/-- Unfolding characterization of `PaperLib.Real.SatisfiesMatveevThreeBound`. -/
@[simp, grind =]
theorem satisfiesMatveevThreeBound_iff (D : ℕ) (γ : Fin 3 → ℝ) (b : Fin 3 → ℤ)
    (A : Fin 3 → ℝ) (B : ℝ) :
    SatisfiesMatveevThreeBound D γ b A B ↔
      -Complex.matveevThreeLowerBoundRHS D 1 A B <
        Real.log |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j)| :=
  Iff.rfl

/-- Bridge between `PaperLib.Real.SatisfiesMatveevThreeBound` and
`PaperLib.Complex.SatisfiesMatveevThreeBound` for real bases $\gamma_j \in \mathbb{R}$. -/
theorem satisfiesMatveevThreeBound_iff_complex (D : ℕ) (γ : Fin 3 → ℝ)
    (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ) :
    SatisfiesMatveevThreeBound D γ b A B ↔
      Complex.SatisfiesMatveevThreeBound D 1 (fun j ↦ (Real.log (γ j) : ℂ)) b A B := by
  have hsum :
      ∑ j : Fin 3, (b j : ℂ) * (Real.log (γ j) : ℂ) =
        ((∑ j : Fin 3, (b j : ℝ) * Real.log (γ j) : ℝ) : ℂ) := by
    simp [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [satisfiesMatveevThreeBound_iff, Complex.satisfiesMatveevThreeBound_iff, hsum,
    Complex.norm_real, Real.norm_eq_abs]

/-! ### Base Cases and Sharpness Counterexamples Under Standard Lean Axioms -/

private lemma one_le_B_of_hB {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B : ℝ}
    (hb₀ : b 0 ≠ 0) (hA₀ : 0 < A 0) (hB : ∀ j, |(b j : ℝ)| * A j / A 0 ≤ B) :
    1 ≤ B := by
  have h1 : (1 : ℝ) ≤ |(b 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hb₀
  have h0 : |(b 0 : ℝ)| = |(b 0 : ℝ)| * A 0 / A 0 := by field_simp [hA₀.ne']
  exact (h1.trans_eq h0).trans (hB 0)

private lemma min_abs_sub_one_le_abs_log_three {γ : ℝ} (hγ : 0 < γ) :
    min |γ - 1| |γ⁻¹ - 1| ≤ |Real.log γ| := by
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  · have hlog : Real.log γ ≤ γ - 1 := Real.log_le_sub_one_of_pos hγ
    have habs_sub : |γ - 1| = -(γ - 1) := abs_of_neg (sub_neg.mpr hlt)
    have habs_log : |Real.log γ| = -Real.log γ := abs_of_neg (Real.log_neg hγ hlt)
    exact (min_le_left _ _).trans (by linarith)
  · simp
  · have hlog_inv : Real.log (γ⁻¹) ≤ γ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ)
    rw [Real.log_inv] at hlog_inv
    have habs_inv : |γ⁻¹ - 1| = 1 - γ⁻¹ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le))]
    have habs_log : |Real.log γ| = Real.log γ := abs_of_pos (Real.log_pos hgt)
    exact (min_le_right _ _).trans (by linarith)

private lemma log_two_lt_one_three : Real.log 2 < 1 :=
  Real.log_two_lt_d9.trans (by norm_num)

private lemma finrank_add_lt_matveevThreeLowerBoundRHS_one {D : ℕ} (hD : 1 ≤ D)
    {A : Fin 3 → ℝ}
    (hA0_16 : 0.16 ≤ A 0) (hA1_16 : 0.16 ≤ A 1) (hA2_16 : 0.16 ≤ A 2) {B : ℝ} (hB : 1 ≤ B) :
    (D : ℝ) + A 0 < Complex.matveevThreeLowerBoundRHS D 1 A B := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have heD : Real.exp 1 ≤ Real.exp 1 * (D : ℝ) := le_mul_of_one_le_right (by positivity) hD1
  have hlog_eD : 1 ≤ Real.log (Real.exp 1 * (D : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (D : ℝ)) := Real.log_le_log (Real.exp_pos 1) heD
  have h26 : (26.25 : ℝ) ≤
      26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ))) :=
    le_add_of_nonneg_right
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) hlog_eD))
  have hlogB : 1 ≤ Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
        apply Real.log_le_log (Real.exp_pos 1)
        have h1 : Real.exp 1 ≤ 1.5 * Real.exp 1 := by linarith
        have h2 : 1 ≤ (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ)) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hB) hlog_eD
        nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity)]
  have hκ_ge : (1000 : ℝ) ≤ Complex.matveevThreeKappa D 1 := by
    rw [Complex.matveevThreeKappa_def]
    simp only [Nat.cast_one, mul_one, pow_one]
    have hpow : (8 : ℝ) < (Real.exp 1) ^ 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := by gcongr
    have hfrac : (3 : ℝ) < 3 * Real.exp 1 / 2 := by linarith
    have hcoeff : (1000 : ℝ) ≤ (5 * (16 : ℝ) ^ 5) / 6 := by norm_num
    have h1 : (1000 : ℝ) * 8 * (7 + 2) * 3 * 26.25 ≤
        ((5 * (16 : ℝ) ^ 5) / 6) * (Real.exp 1) ^ 3 * (7 + 2) * (3 * Real.exp 1 / 2) *
          (26.25 + Real.log ((D : ℝ) ^ 2 * Real.log (Real.exp 1 * (D : ℝ)))) := by
      gcongr
    linarith
  have hA12 : (0.0256 : ℝ) ≤ A 1 * A 2 := by nlinarith
  have hD2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have h_prod_ge : (25 : ℝ) * (D : ℝ) ^ 2 * A 0 ≤ Complex.matveevThreeLowerBoundRHS D 1 A B := by
    rw [Complex.matveevThreeLowerBoundRHS_def]
    have h1 : (25 : ℝ) * (D : ℝ) ^ 2 * A 0 ≤
        Complex.matveevThreeKappa D 1 * (D : ℝ) ^ 2 * A 0 * (A 1 * A 2) := by
      have hκA12 : 25 ≤ Complex.matveevThreeKappa D 1 * (A 1 * A 2) := by nlinarith
      have hDA0 : 0 ≤ (D : ℝ) ^ 2 * A 0 := by positivity
      calc (25 : ℝ) * (D : ℝ) ^ 2 * A 0 = 25 * ((D : ℝ) ^ 2 * A 0) := by ring
        _ ≤ Complex.matveevThreeKappa D 1 * (A 1 * A 2) * ((D : ℝ) ^ 2 * A 0) :=
            mul_le_mul_of_nonneg_right hκA12 hDA0
        _ = Complex.matveevThreeKappa D 1 * (D : ℝ) ^ 2 * A 0 * (A 1 * A 2) := by ring
    calc (25 : ℝ) * (D : ℝ) ^ 2 * A 0
      _ ≤ Complex.matveevThreeKappa D 1 * (D : ℝ) ^ 2 * A 0 * (A 1 * A 2) := h1
      _ = Complex.matveevThreeKappa D 1 * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 * 1 := by ring
      _ ≤ Complex.matveevThreeKappa D 1 * (D : ℝ) ^ 2 * A 0 * A 1 * A 2 *
          Real.log (1.5 * Real.exp 1 * (D : ℝ) * B * Real.log (Real.exp 1 * (D : ℝ))) := by
          gcongr
  have hD2_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ hD1
  have h_lhs_le : (D : ℝ) + A 0 < (25 : ℝ) * (D : ℝ) ^ 2 * A 0 := by
    have hD_bound : (D : ℝ) ≤ 7 * (D : ℝ) ^ 2 * A 0 := by nlinarith
    have hA_bound : A 0 ≤ (D : ℝ) ^ 2 * A 0 := by nlinarith
    have hDA_pos : 0 < (D : ℝ) ^ 2 * A 0 := by positivity
    linarith
  exact h_lhs_le.trans_le h_prod_ge

/-- Unconditional (under standard Lean axioms) rank-$1$ Matveev bound ($b_1 = b_2 = 0$): over
every finite-degree real intermediate field $E \subseteq \mathbb{R}$, any single-term nonzero form
$b_0 \log \gamma_0$ satisfies `PaperLib.Real.SatisfiesMatveevThreeBound` via Liouville's height
inequality. -/
theorem satisfiesMatveevThreeBound_rank_one (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 3 → E) {b₀ : ℤ} (hb₀ : b₀ ≠ 0) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ₀ : 0 < (γ 0 : ℝ)) (hγ₀_ne : (γ 0 : ℝ) ≠ 1)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(![b₀, 0, 0] j : ℝ)| * A j / A 0 ≤ B) :
    SatisfiesMatveevThreeBound (Module.finrank ℚ E) (fun j ↦ (γ j : ℝ)) ![b₀, 0, 0] A B := by
  have hsum :
      (∑ j : Fin 3, (![b₀, 0, 0] j : ℝ) * Real.log (γ j : ℝ)) =
        (b₀ : ℝ) * Real.log (γ 0 : ℝ) := by
    simp [Fin.sum_univ_three]
  rw [satisfiesMatveevThreeBound_iff, hsum]
  set D : ℕ := Module.finrank ℚ E
  have hD : 1 ≤ D := Module.finrank_pos
  have hA0_ht : (D : ℝ) * NumberField.absLogHeight₁ (γ 0 : ℝ) ≤ A 0 :=
    (le_max_left _ _).trans (hA 0)
  have hA0_16 : 0.16 ≤ A 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 0)
  have hA1_16 : 0.16 ≤ A 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 1)
  have hA2_16 : 0.16 ≤ A 2 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 2)
  have h1B : 1 ≤ B := one_le_B_of_hB hb₀ (by linarith) hB
  have hmin_pos : 0 < min |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1| :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hγ₀_ne))
      (abs_pos.mpr (sub_ne_zero.mpr (inv_ne_one.mpr hγ₀_ne)))
  have hb₀_ge : (1 : ℝ) ≤ |(b₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hb₀
  have hmin_le : min |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1| ≤ |(b₀ : ℝ) * Real.log (γ 0 : ℝ)| := by
    rw [abs_mul]
    calc min |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1|
      _ ≤ |Real.log (γ 0 : ℝ)| := min_abs_sub_one_le_abs_log_three hγ₀
      _ = 1 * |Real.log (γ 0 : ℝ)| := (one_mul _).symm
      _ ≤ |(b₀ : ℝ)| * |Real.log (γ 0 : ℝ)| := mul_le_mul_of_nonneg_right hb₀_ge (abs_nonneg _)
  have hlog_ge : Real.log (min |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1|) ≤
      Real.log |(b₀ : ℝ) * Real.log (γ 0 : ℝ)| := Real.log_le_log hmin_pos hmin_le
  have hliouv_sign : ∀ s : ℤ, |s| = 1 →
      -((D : ℝ) * (NumberField.absLogHeight₁ (γ 0 : ℝ) + Real.log 2)) ≤
        Real.log |(γ 0 : ℝ) ^ s - 1| := by
    intro s hs
    have hne_s : mulLinearFormSubOne (fun _ : Fin 1 ↦ s) (fun _ ↦ (γ 0 : ℝ)) ≠ 0 := by
      rw [mulLinearFormSubOne_fin_one]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs with rfl | rfl
      · rw [zpow_one]; exact sub_ne_zero.mpr hγ₀_ne
      · rw [zpow_neg_one]; exact sub_ne_zero.mpr (inv_ne_one.mpr hγ₀_ne)
    have hl := liouville_log_abs_mulLinearFormSubOne_ge E (fun _ : Fin 1 ↦ s) (fun _ ↦ γ 0) hne_s
    have hsR : |(s : ℝ)| = 1 := by exact_mod_cast hs
    rw [Fin.sum_univ_one, hsR, one_mul, mulLinearFormSubOne_fin_one] at hl
    linarith
  have hD_log2 : (D : ℝ) * Real.log 2 < (D : ℝ) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    nlinarith [log_two_lt_one_three]
  have hlog_min : -((D : ℝ) + A 0) < Real.log (min |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1|) := by
    rcases min_cases |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1| with ⟨heq, _⟩ | ⟨heq, _⟩
    · have hl1 := hliouv_sign 1 (by norm_num)
      rw [zpow_one] at hl1
      rw [heq]
      linarith
    · have hl_neg1 := hliouv_sign (-1) (by norm_num)
      rw [zpow_neg_one] at hl_neg1
      rw [heq]
      linarith
  have hrhs := finrank_add_lt_matveevThreeLowerBoundRHS_one hD hA0_16 hA1_16 hA2_16 h1B
  linarith

/-- Unconditional (under standard Lean axioms) concrete witness for
`PaperLib.Real.SatisfiesMatveevThreeBound` at $\gamma = (2, 3, 5)$, $b = (1, -1, 0)$, $D = 1$,
$A = (2, 2, 2)$, $B = 1$. -/
theorem satisfiesMatveevThreeBound_two_three_five :
    SatisfiesMatveevThreeBound 1 ![2, 3, 5] ![1, -1, 0] ![2, 2, 2] 1 := by
  have hsum :
      (∑ j : Fin 3, (![(1 : ℤ), -1, 0] j : ℝ) * Real.log (![(2 : ℝ), 3, 5] j)) =
        Real.log 2 + -Real.log 3 := by
    simp [Fin.sum_univ_three]
  rw [satisfiesMatveevThreeBound_iff, hsum]
  have hdiff : (0.4 : ℝ) ≤ |Real.log 2 + -Real.log 3| := by
    have hlog2 := Real.log_two_lt_d9
    have hlog3 := Real.log_three_gt_d9
    rw [abs_of_neg (by linarith)]
    linarith
  have hlog_ge : -1 ≤ Real.log |Real.log 2 + -Real.log 3| := by
    have h04 : Real.exp (-1) ≤ 0.4 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
    calc (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
      _ ≤ Real.log 0.4 := Real.log_le_log (Real.exp_pos _) h04
      _ ≤ Real.log |Real.log 2 + -Real.log 3| := Real.log_le_log (by norm_num) hdiff
  have hrhs : 1 < Complex.matveevThreeLowerBoundRHS 1 1 ![2, 2, 2] 1 := by
    have h := finrank_add_lt_matveevThreeLowerBoundRHS_one (D := 1) le_rfl (A := ![2, 2, 2])
      (by norm_num) (by norm_num) (by norm_num) le_rfl
    simpa using lt_trans (by norm_num) h
  linarith

/-- Unconditional (under standard Lean axioms) hypothesis-sharpness counterexample: dropping
algebraicity of the bases refutes `PaperLib.Real.SatisfiesMatveevThreeBound` even when all three
logarithms are $\mathbb{Q}$-linearly independent and the bases are pairwise distinct, witnessed by
$\gamma = (2, 3, 2 e^{1/N})$ and $b = (1, 0, -1)$ for large $N \in \mathbb{N}$. -/
theorem exists_not_satisfiesMatveevThreeBound_transcendental :
    ∃ (γ : Fin 3 → ℝ) (b : Fin 3 → ℤ),
      (∀ j, 0 < γ j) ∧ Pairwise (fun i j ↦ γ i ≠ γ j) ∧
      LinearIndependent ℚ (fun j ↦ Real.log (γ j)) ∧ b 0 ≠ 0 ∧
      (∀ j, |Real.log (γ j)| ≤ (2 : ℝ)) ∧
      (∀ j, |(b j : ℝ)| * 2 / 2 ≤ (1 : ℝ)) ∧
      ¬ SatisfiesMatveevThreeBound 1 γ b ![2, 2, 2] 1 := by
  set M : ℝ := Complex.matveevThreeLowerBoundRHS 1 1 ![2, 2, 2] 1
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 4 (Real.exp (max M 0)))
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) < N := (le_max_left _ _).trans_lt hN_gt
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_exp : Real.exp (max M 0) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
  let γ : Fin 3 → ℝ := ![2, 3, 2 * Real.exp (1 / (N : ℝ))]
  let b : Fin 3 → ℤ := ![1, 0, -1]
  have h2e_lt_3 : 2 * Real.exp (1 / (N : ℝ)) < 3 := by
    have h1 : (1 / (N : ℝ)) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN4)
    have h2 : Real.exp (1 / (N : ℝ)) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (1 / 4 : ℝ) < 1.4 := by
      have he3 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (1.4 : ℝ) ^ 4 := by
        rw [hpow]
        linarith [show (2.72 : ℝ) < (1.4 : ℝ) ^ 4 by norm_num]
      by_contra! hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.4) hge 4
      linarith
    linarith
  have h2_lt_2e : 2 < 2 * Real.exp (1 / (N : ℝ)) := by
    have : 1 < Real.exp (1 / (N : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ by
    fin_cases j <;> dsimp [γ] <;> positivity
  have hpair : Pairwise (fun i j ↦ γ i ≠ γ j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | dsimp [γ]; linarith
  have hli_23 : LinearIndependent ℚ (fun i : Fin 2 ↦ Real.log (![(2 : ℝ), 3] i)) := by
    have hprime : ∀ i : Fin 2, (![2, 3] i).Prime := fun i ↦ by
      fin_cases i
      · exact Nat.prime_two
      · exact Nat.prime_three
    have hinj : Function.Injective ![2, 3] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    have hfun : (fun i : Fin 2 ↦ Real.log ((![2, 3] i : ℕ) : ℝ)) =
        fun i ↦ Real.log (![(2 : ℝ), 3] i) := by
      ext i
      fin_cases i <;> simp
    exact hfun ▸ Real.linearIndependent_rat_log_of_prime hprime hinj
  have hli : LinearIndependent ℚ (fun j ↦ Real.log (γ j)) := by
    refine Fintype.linearIndependent_iff.mpr fun q hq j ↦ ?_
    have hlog2e : Real.log (2 * Real.exp (1 / (N : ℝ))) = Real.log 2 + 1 / (N : ℝ) := by
      rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
    have hq_exp :
        (q 0 : ℝ) * Real.log 2 + (q 1 : ℝ) * Real.log 3 +
          (q 2 : ℝ) * (Real.log 2 + 1 / (N : ℝ)) = 0 := by
      have hq' :
          (q 0 : ℝ) * Real.log 2 + (q 1 : ℝ) * Real.log 3 +
            (q 2 : ℝ) * Real.log (2 * Real.exp (1 / (N : ℝ))) = 0 := by
        simpa [γ, Fin.sum_univ_three, Rat.smul_def] using hq
      rwa [hlog2e] at hq'
    have hrew :
        ((q 2 : ℝ) * (1 / (N : ℝ))) +
          ∑ i : Fin 2, (![q 0 + q 2, q 1] i : ℝ) * Real.log (![(2 : ℝ), 3] i) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_add]
      linarith [hq_exp]
    have hβ₀ : IsAlgebraic ℚ ((q 2 : ℝ) * (1 / (N : ℝ))) := by
      simpa [div_eq_mul_inv] using
        (isAlgebraic_ratCast (R := ℚ) (A := ℝ) (q 2)).mul (isAlgebraic_natCast N).inv
    have hq02 : q 0 + q 2 = 0 := by
      by_contra hne
      have htr := Real.transcendental_rat_sum_mul_log_of_linearIndependent
        (α := ![2, 3]) (β := fun i ↦ (![q 0 + q 2, q 1] i : ℝ))
        (β₀ := (q 2 : ℝ) * (1 / (N : ℝ)))
        (fun i ↦ by fin_cases i <;> norm_num)
        (fun i ↦ by fin_cases i <;> exact isAlgebraic_natCast _)
        hli_23
        hβ₀
        (fun i ↦ by fin_cases i <;> exact isAlgebraic_ratCast _ _)
        ⟨0, by exact_mod_cast hne⟩
      rw [hrew] at htr
      exact htr isAlgebraic_zero
    have hq1 : q 1 = 0 := by
      by_contra hne
      have htr := Real.transcendental_rat_sum_mul_log_of_linearIndependent
        (α := ![2, 3]) (β := fun i ↦ (![q 0 + q 2, q 1] i : ℝ))
        (β₀ := (q 2 : ℝ) * (1 / (N : ℝ)))
        (fun i ↦ by fin_cases i <;> norm_num)
        (fun i ↦ by fin_cases i <;> exact isAlgebraic_natCast _)
        hli_23
        hβ₀
        (fun i ↦ by fin_cases i <;> exact isAlgebraic_ratCast _ _)
        ⟨1, by exact_mod_cast hne⟩
      rw [hrew] at htr
      exact htr isAlgebraic_zero
    have hq2 : q 2 = 0 := by
      rw [hq02, hq1, Fin.sum_univ_two] at hrew
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_zero, zero_mul,
        add_zero] at hrew
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hrew).resolve_right (one_div_ne_zero hN_pos.ne'))
    have hq0 : q 0 = 0 := by linarith
    fin_cases j <;> assumption
  refine ⟨γ, b, hγ_pos, hpair, hli, by decide, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · change |Real.log 2| ≤ 2
      rw [abs_of_nonneg (Real.log_nonneg one_le_two)]
      exact Real.log_two_lt_d9.le.trans (by norm_num)
    · change |Real.log 3| ≤ 2
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact Real.log_three_lt_d9.le.trans (by norm_num)
    · change |Real.log (2 * Real.exp (1 / (N : ℝ)))| ≤ 2
      have hlog_pos : 0 ≤ Real.log (2 * Real.exp (1 / (N : ℝ))) :=
        Real.log_nonneg (by linarith)
      have hlog_lt : Real.log (2 * Real.exp (1 / (N : ℝ))) < 2 := by
        rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
        have : 1 / (N : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN4)
        linarith [Real.log_two_lt_d9]
      rw [abs_of_nonneg hlog_pos]
      exact hlog_lt.le
  · intro j; fin_cases j <;> simp [b]
  · have hlog2e : Real.log (2 * Real.exp (1 / (N : ℝ))) = Real.log 2 + 1 / (N : ℝ) := by
      rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
    have hsum : ∑ j : Fin 3, (b j : ℝ) * Real.log (γ j) = -(1 / (N : ℝ)) := by
      have h0 : ∑ j : Fin 3, (b j : ℝ) * Real.log (γ j) =
          Real.log 2 - Real.log (2 * Real.exp (1 / (N : ℝ))) := by
        simp [b, γ, Fin.sum_univ_three]
        ring
      rw [h0, hlog2e]
      ring
    rw [satisfiesMatveevThreeBound_iff, not_lt, hsum,
      abs_neg, abs_of_pos (one_div_pos.mpr hN_pos), one_div, Real.log_inv]
    have hlogN : max M 0 < Real.log (N : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hN_exp
      rwa [Real.log_exp] at this
    have : M < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlogN
    change -M ≥ -Real.log (N : ℝ)
    linarith

/-- Unconditional (under standard Lean axioms) hypothesis-sharpness counterexample: dropping
$b_0 \ne 0$ refutes `Real.SatisfiesMatveevThreeBound` even when the three logarithms are
$\mathbb{Q}$-linearly independent if $A_0$ is large enough to make
$B < (1.5 e D \log(e D))^{-1}$, witnessed by $\gamma = (2, 3, 5)$ and $b = (0, 1, -1)$ over
$\mathbb{Q}$. -/
theorem exists_not_satisfiesMatveevThreeBound_zero_first_coeff :
    ∃ (A : Fin 3 → ℝ) (B : ℝ),
      LinearIndependent ℚ (fun j : Fin 3 ↦ Real.log (![(2 : ℝ), 3, 5] j)) ∧
      (∀ j : Fin 3,
        max ((Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) *
            NumberField.absLogHeight₁ (![(2 : ℝ), 3, 5] j))
          (max |Real.log (![(2 : ℝ), 3, 5] j)| 0.16) ≤ A j) ∧
      (∀ j : Fin 3, |(![0, 1, -1] j : ℝ)| * A j / A 0 ≤ B) ∧
      0 < B ∧ ¬ SatisfiesMatveevThreeBound 1 ![2, 3, 5] ![0, 1, -1] A B := by
  have hli_235 : LinearIndependent ℚ (fun j : Fin 3 ↦ Real.log (![(2 : ℝ), 3, 5] j)) := by
    have hprime : ∀ j : Fin 3, (![2, 3, 5] j).Prime := fun j ↦ by
      fin_cases j <;> decide
    have hinj : Function.Injective ![2, 3, 5] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    have hfun : (fun j : Fin 3 ↦ Real.log ((![2, 3, 5] j : ℕ) : ℝ)) =
        fun j ↦ Real.log (![(2 : ℝ), 3, 5] j) := by
      ext j
      fin_cases j <;> simp
    exact hfun ▸ Real.linearIndependent_rat_log_of_prime hprime hinj
  refine ⟨![1000, 2, 2], 1 / 500, hli_235, ?_, ?_, by norm_num, ?_⟩
  · intro j
    have hfin : (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) = 1 := by
      simp [IntermediateField.finrank_bot]
    rw [hfin, one_mul]
    fin_cases j
    · change max (NumberField.absLogHeight₁ ((2 : ℕ) : ℝ)) (max |Real.log 2| 0.16) ≤ 1000
      rw [NumberField.absLogHeight₁_natCast, Nat.cast_ofNat,
        abs_of_nonneg (Real.log_nonneg one_le_two)]
      exact max_le (by linarith [Real.log_two_lt_d9])
        (max_le (by linarith [Real.log_two_lt_d9]) (by norm_num))
    · change max (NumberField.absLogHeight₁ ((3 : ℕ) : ℝ)) (max |Real.log 3| 0.16) ≤ 2
      rw [NumberField.absLogHeight₁_natCast, Nat.cast_ofNat,
        abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact max_le (by linarith [Real.log_three_lt_d9])
        (max_le (by linarith [Real.log_three_lt_d9]) (by norm_num))
    · change max (NumberField.absLogHeight₁ ((5 : ℕ) : ℝ)) (max |Real.log 5| 0.16) ≤ 2
      rw [NumberField.absLogHeight₁_natCast, Nat.cast_ofNat,
        abs_of_nonneg (Real.log_nonneg (by norm_num))]
      exact max_le (by linarith [Real.log_five_lt_d9])
        (max_le (by linarith [Real.log_five_lt_d9]) (by norm_num))
  · intro j; fin_cases j <;> norm_num
  · have hsum :
        ∑ j : Fin 3, (![(0 : ℤ), 1, -1] j : ℝ) * Real.log (![(2 : ℝ), 3, 5] j) =
          Real.log 3 + -Real.log 5 := by
      simp [Fin.sum_univ_three]
    rw [satisfiesMatveevThreeBound_iff, not_lt, hsum]
    have hsum_neg : Real.log 3 + -Real.log 5 < 0 := by
      linarith [Real.log_three_lt_d9, Real.log_five_gt_d9]
    have hlog_lhs_lt_one : |Real.log 3 + -Real.log 5| < 1 := by
      rw [abs_of_neg hsum_neg]
      linarith [Real.log_three_gt_d9, Real.log_five_lt_d9]
    have hlog_lhs_pos : 0 < |Real.log 3 + -Real.log 5| := abs_pos.mpr hsum_neg.ne
    have hlog_lhs_neg : Real.log |Real.log 3 + -Real.log 5| < 0 :=
      Real.log_neg hlog_lhs_pos hlog_lhs_lt_one
    have hrhs_neg : Complex.matveevThreeLowerBoundRHS 1 1 ![1000, 2, 2] (1 / 500) < 0 := by
      rw [Complex.matveevThreeLowerBoundRHS_def]
      have hκ := Complex.matveevThreeKappa_pos (D := 1) (χ := 1) le_rfl le_rfl
      have harg_pos : 0 < 1.5 * Real.exp 1 * (1 : ℕ) * (1 / 500 : ℝ) *
          Real.log (Real.exp 1 * (1 : ℕ)) := by
        have := Real.exp_one_gt_two
        simp only [Nat.cast_one, mul_one, Real.log_exp]
        positivity
      have harg_lt : 1.5 * Real.exp 1 * (1 : ℕ) * (1 / 500 : ℝ) *
          Real.log (Real.exp 1 * (1 : ℕ)) < 1 := by
        simp only [Nat.cast_one, mul_one, Real.log_exp]
        linarith [Real.exp_one_lt_three]
      have hlog_arg_neg :
          Real.log (1.5 * Real.exp 1 * (1 : ℕ) * (1 / 500 : ℝ) *
            Real.log (Real.exp 1 * (1 : ℕ))) < 0 := Real.log_neg harg_pos harg_lt
      have hpref_pos :
          0 < Complex.matveevThreeKappa 1 1 * ((1 : ℕ) : ℝ) ^ 2 * 1000 * 2 * 2 := by
        simp only [Nat.cast_one, one_pow, mul_one]
        positivity
      exact mul_neg_of_pos_of_neg hpref_pos hlog_arg_neg
    linarith

/-- Unconditional (under standard Lean axioms) hypothesis-sharpness counterexample: dropping
$\mathbb{Q}$-linear independence of the logarithms refutes the exponential lower bound
$\exp(-M_3(D, 1, A, B)) < \lvert \Lambda \rvert$, witnessed over $\mathbb{Q}$ by
$\gamma = (2, 4, 3)$ and $b = (2, -1, 0)$ where $2 \log 2 - \log 4 = 0$. -/
theorem exists_matveevThree_linearForm_eq_zero :
    ∃ (γ : Fin 3 → ℝ) (b : Fin 3 → ℤ),
      (∀ j, 0 < γ j) ∧ b 0 ≠ 0 ∧
      ∑ j : Fin 3, (b j : ℝ) * Real.log (γ j) = 0 ∧
      ∀ (D : ℕ) (A : Fin 3 → ℝ) (B : ℝ),
        1 ≤ D → (∀ j, 0 < A j) → 1 ≤ B →
          ¬ Real.exp (-Complex.matveevThreeLowerBoundRHS D 1 A B) <
            |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j)| := by
  have hsum :
      ∑ j : Fin 3, (![(2 : ℤ), -1, 0] j : ℝ) * Real.log (![(2 : ℝ), 4, 3] j) = 0 := by
    have h0 :
        ∑ j : Fin 3, (![(2 : ℤ), -1, 0] j : ℝ) * Real.log (![(2 : ℝ), 4, 3] j) =
          2 * Real.log 2 - Real.log 4 := by
      simp [Fin.sum_univ_three]
      ring
    rw [h0, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  refine ⟨![2, 4, 3], ![2, -1, 0], ?_, by decide, hsum, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro _ _ _ _ _ _
    rw [hsum, abs_zero, not_lt]
    exact (Real.exp_pos _).le

end PaperLib.Real

/-! ### `@[megatheorem_corollary]` Specializations and Diophantine Elimination -/

namespace PaperLib.Complex

/-- **Matveev's Theorem 2.1 on $\mathbb{Q}(\alpha_0, \alpha_1, \alpha_2)$**: specialization of
`PaperLib.Complex.matveev_three_logs` to the field $K = \mathbb{Q}(\alpha_0, \alpha_1, \alpha_2)$
generated by three nonzero algebraic numbers $\alpha_j$ with $\mathbb{Q}$-linearly independent
logarithms. -/
@[megatheorem_corollary]
theorem matveev_three_logs_adjoin
    (α : Fin 3 → ℂ) (hα_alg : ∀ j : Fin 3, IsAlgebraic ℚ (α j))
    (ℓ : Fin 3 → ℂ) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hα₀ : ∀ j : Fin 3, α j ≠ 0)
    (hℓ : ∀ j : Fin 3, Complex.exp (ℓ j) = α j)
    (hℓ_li : LinearIndependent ℚ ℓ)
    (hb₀ : b 0 ≠ 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range α)) : ℝ) *
          NumberField.absLogHeight₁ (α j)) (max ‖ℓ j‖ 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    -matveevThreeLowerBoundRHS
        (Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range α)))
        (if ∀ j : Fin 3, (α j).im = 0 then 1 else 2) A B <
      Real.log ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖ := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range α)
  have hfin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
    rcases hz with ⟨j, rfl⟩
    exact (hα_alg j).isIntegral
  let αK : Fin 3 → K := fun j ↦ ⟨α j, IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩
  have hchi :
      matveevRealIndex K = (if ∀ j : Fin 3, (α j).im = 0 then 1 else 2) := by
    by_cases hre : ∀ j : Fin 3, (α j).im = 0
    · let Rsub : IntermediateField ℚ ℂ :=
        { carrier := {z : ℂ | z.im = 0}
          zero_mem' := by simp
          one_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            have ha' : a.im = 0 := ha
            have hb' : b.im = 0 := hb
            change (a + b).im = 0
            simp [ha', hb']
          mul_mem' := fun {a b} ha hb ↦ by
            have ha' : a.im = 0 := ha
            have hb' : b.im = 0 := hb
            change (a * b).im = 0
            simp [ha', hb']
          inv_mem' := fun {a} ha ↦ by
            have ha' : a.im = 0 := ha
            change a⁻¹.im = 0
            simp [Complex.inv_im, ha']
          algebraMap_mem' := fun q ↦ by simp }
      have hK_le : K ≤ Rsub := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
        rcases hz with ⟨j, rfl⟩
        exact hre j
      rw [matveevRealIndex_eq_one fun x hx ↦ hK_le hx]
      split_ifs
      rfl
    · have hK_not_re : ¬ ∀ x ∈ K, (x : ℂ).im = 0 := by
        intro hK
        apply hre
        intro j
        exact hK (α j) (IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩)
      rw [matveevRealIndex_eq_two hK_not_re]
      split_ifs
      rfl
  rw [← hchi]
  exact matveev_three_logs K αK ℓ b A B hα₀ hℓ hℓ_li hb₀ hA hB

/-- **Exponential norm form of Mignotte–Voutier (2024) Theorem 2.1 for three logarithms**: for
three nonzero algebraic numbers $\alpha_0, \alpha_1, \alpha_2 \in \mathbb{C}$ with
$\mathbb{Q}$-linearly independent logarithms $\ell_j$, nonzero $b_0 \in \mathbb{Z}$, and valid
height/coefficient bounds $A_j, B$, one has
$\exp(-M_3(D, \chi, A, B)) < \lVert \sum_{j=0}^2 b_j \ell_j \rVert$. -/
@[megatheorem_corollary]
theorem matveev_three_logs_mignotteVoutier
    (α : Fin 3 → ℂ) (hα_alg : ∀ j : Fin 3, IsAlgebraic ℚ (α j))
    (hα₀ : ∀ j : Fin 3, α j ≠ 0)
    (ℓ : Fin 3 → ℂ) (hℓ : ∀ j : Fin 3, Complex.exp (ℓ j) = α j)
    (hℓ_li : LinearIndependent ℚ ℓ)
    (b : Fin 3 → ℤ) (hb₀ : b 0 ≠ 0) (A : Fin 3 → ℝ) (B : ℝ)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range α)) : ℝ) *
          NumberField.absLogHeight₁ (α j)) (max ‖ℓ j‖ 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    Real.exp (-matveevThreeLowerBoundRHS
        (Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range α)))
        (if ∀ j : Fin 3, (α j).im = 0 then 1 else 2) A B) <
      ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖ := by
  have hΛ : ∑ j : Fin 3, (b j : ℂ) * ℓ j ≠ 0 := by
    intro h0
    have hrel : ∑ j : Fin 3, (b j : ℚ) • ℓ j = 0 := by
      simpa [Rat.smul_def] using h0
    have hq0 := Fintype.linearIndependent_iff.mp hℓ_li (fun j ↦ (b j : ℚ)) hrel 0
    exact hb₀ (Int.cast_eq_zero.mp hq0)
  have hlog := matveev_three_logs_adjoin α hα_alg ℓ b A B hα₀ hℓ hℓ_li hb₀ hA hB
  calc Real.exp (-matveevThreeLowerBoundRHS
          (Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range α)))
          (if ∀ j : Fin 3, (α j).im = 0 then 1 else 2) A B)
      < Real.exp (Real.log ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖) := Real.exp_lt_exp.mpr hlog
    _ = ‖∑ j : Fin 3, (b j : ℂ) * ℓ j‖ := Real.exp_log (norm_pos_iff.mpr hΛ)

end PaperLib.Complex

namespace PaperLib.Real

/-- **Real specialization of Matveev's Theorem 2.1 for three logarithms**: for any finite-degree
real intermediate field $E \subseteq \mathbb{R}$ of degree $D = [E : \mathbb{Q}]$, positive
elements $\gamma_0, \gamma_1, \gamma_2 \in E \cap \mathbb{R}_{>0}$ with $\mathbb{Q}$-linearly
independent real logarithms, integer exponents $b_j$ with $b_0 \ne 0$, and admissible parameters
$A_j, B$, one has $\log \lvert \sum_{j=0}^2 b_j \log \gamma_j \rvert > -M_3(D, 1, A, B)$. -/
@[megatheorem_corollary]
theorem matveev_three_logs
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 3 → E) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ_pos : ∀ j : Fin 3, 0 < (γ j : ℝ))
    (hγ_li : LinearIndependent ℚ (fun j : Fin 3 ↦ Real.log (γ j : ℝ)))
    (hb₀ : b 0 ≠ 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    -Complex.matveevThreeLowerBoundRHS (Module.finrank ℚ E) 1 A B <
      Real.log |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ)| := by
  let f : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let K : IntermediateField ℚ ℂ := E.map f
  have hfin : FiniteDimensional ℚ K :=
    LinearEquiv.finiteDimensional (E.equivMap f).toLinearEquiv
  have hdeg : Module.finrank ℚ K = Module.finrank ℚ E :=
    (E.equivMap f).toLinearEquiv.finrank_eq.symm
  let αK : Fin 3 → K := fun j ↦ E.equivMap f (γ j)
  let ℓ : Fin 3 → ℂ := fun j ↦ (Real.log (γ j : ℝ) : ℂ)
  have hα_coe : ∀ j : Fin 3, (αK j : ℂ) = ((γ j : ℝ) : ℂ) := fun j ↦ rfl
  have hα₀ : ∀ j : Fin 3, (αK j : ℂ) ≠ 0 := fun j ↦ by
    rw [hα_coe]
    exact Complex.ofReal_ne_zero.mpr (hγ_pos j).ne'
  have hℓ : ∀ j : Fin 3, Complex.exp (ℓ j) = (αK j : ℂ) := fun j ↦ by
    rw [hα_coe]
    change Complex.exp (Real.log (γ j : ℝ) : ℂ) = ((γ j : ℝ) : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log (hγ_pos j)]
  have hℓ_li : LinearIndependent ℚ ℓ := by
    refine Fintype.linearIndependent_iff.mpr fun q hq j ↦ ?_
    have hre : ∑ i : Fin 3, q i • Real.log (γ i : ℝ) = 0 := by
      have hq' := congrArg Complex.re hq
      simpa [ℓ, Rat.smul_def] using hq'
    exact Fintype.linearIndependent_iff.mp hγ_li q hre j
  have hsum :
      ∑ j : Fin 3, (b j : ℂ) * ℓ j =
        ((∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ) : ℝ) : ℂ) := by
    simp [ℓ, Complex.ofReal_sum, Complex.ofReal_mul]
  have hAC : ∀ j : Fin 3,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (αK j : ℂ))
        (max ‖ℓ j‖ 0.16) ≤ A j :=
    fun j ↦ by
      rw [hα_coe]
      have hht :
          NumberField.absLogHeight₁ (((γ j : ℝ) : ℂ)) = NumberField.absLogHeight₁ (γ j : ℝ) :=
        NumberField.absLogHeight₁_map Complex.ofRealHom (γ j : ℝ)
      have hnorm : ‖ℓ j‖ = |Real.log (γ j : ℝ)| := by
        simp [ℓ, Real.norm_eq_abs]
      rw [hdeg, hht, hnorm]
      exact hA j
  have hK_re : ∀ x ∈ K, (x : ℂ).im = 0 := by
    intro x hx
    rw [IntermediateField.mem_map] at hx
    rcases hx with ⟨r, -, rfl⟩
    change ((r : ℝ) : ℂ).im = 0
    simp
  have hC := Complex.matveev_three_logs K αK ℓ b A B hα₀ hℓ hℓ_li hb₀ hAC hB
  rw [hdeg, Complex.matveevRealIndex_eq_one hK_re, hsum, Complex.norm_real, Real.norm_eq_abs] at hC
  exact hC

/-- Predicate form of `PaperLib.Real.matveev_three_logs`. -/
@[megatheorem_corollary]
theorem satisfiesMatveevThreeBound_of_matveev
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 3 → E) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ)
    (hγ_pos : ∀ j : Fin 3, 0 < (γ j : ℝ))
    (hγ_li : LinearIndependent ℚ (fun j : Fin 3 ↦ Real.log (γ j : ℝ)))
    (hb₀ : b 0 ≠ 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B) :
    SatisfiesMatveevThreeBound (Module.finrank ℚ E) (fun j ↦ (γ j : ℝ)) b A B :=
  matveev_three_logs E γ b A B hγ_pos hγ_li hb₀ hA hB

/-- Exponential-elimination corollary of `PaperLib.Real.matveev_three_logs`: combining an upper
bound $\lvert \sum_{j=0}^2 b_j \log \gamma_j \rvert \le C \rho^{-x}$ ($C > 0$, $\rho > 0$) with
$\mathbb{Q}$-linear independence of $\log \gamma_j$ and $b_0 \ne 0$ yields
$x \log \rho - \log C < M_3([E : \mathbb{Q}], 1, A, B)$. -/
@[megatheorem_corollary]
theorem mul_log_sub_log_lt_of_matveevThree
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin 3 → E} {b : Fin 3 → ℤ} {A : Fin 3 → ℝ} {B C ρ x : ℝ}
    (hγ_pos : ∀ j : Fin 3, 0 < (γ j : ℝ))
    (hγ_li : LinearIndependent ℚ (fun j : Fin 3 ↦ Real.log (γ j : ℝ)))
    (hb₀ : b 0 ≠ 0)
    (hA : ∀ j : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ j : ℝ))
        (max |Real.log (γ j : ℝ)| 0.16) ≤ A j)
    (hB : ∀ j : Fin 3, |(b j : ℝ)| * A j / A 0 ≤ B)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ)| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C <
      Complex.matveevThreeLowerBoundRHS (Module.finrank ℚ E) 1 A B := by
  have hΛ : ∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ) ≠ 0 := by
    intro h0
    have hrel : ∑ j : Fin 3, (b j : ℚ) • Real.log (γ j : ℝ) = 0 := by
      simpa [Rat.smul_def] using h0
    have hq0 := Fintype.linearIndependent_iff.mp hγ_li (fun j ↦ (b j : ℚ)) hrel 0
    exact hb₀ (Int.cast_eq_zero.mp hq0)
  have hlb := matveev_three_logs E γ b A B hγ_pos hγ_li hb₀ hA hB
  have hlog_ub :
      Real.log |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ)| ≤
        Real.log C - x * Real.log ρ := by
    calc Real.log |∑ j : Fin 3, (b j : ℝ) * Real.log (γ j : ℝ)|
      _ ≤ Real.log (C * ρ ^ (-x)) := Real.log_le_log (abs_pos.mpr hΛ) hub
      _ = Real.log C + Real.log (ρ ^ (-x)) :=
          Real.log_mul hC.ne' (Real.rpow_pos_of_pos hρ (-x)).ne'
      _ = Real.log C - x * Real.log ρ := by rw [Real.log_rpow hρ]; ring
  linarith

end PaperLib.Real
