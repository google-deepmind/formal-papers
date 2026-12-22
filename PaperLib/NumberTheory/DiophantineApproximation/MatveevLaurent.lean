module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.DiophantineApproximation.LaurentProof
import PaperLib.NumberTheory.DiophantineApproximation.Matveev
import TauCeti.NumberTheory.Height.FundamentalInequality
import TauCeti.NumberTheory.Height.NumberField

/-!
# Matveev's Theorem and Laurent–Mignotte–Nesterenko Two-Logarithm Bounds

This module establishes two quantitative lower bounds for real archimedean linear forms in
logarithms of positive algebraic numbers:

1. **Matveev's explicit $t$-logarithm theorem** (Matveev 2000; Bugeaud–Mignotte–Siksek 2006,
   Theorem 9.4 for $\chi = 1$) for $\Lambda = \prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$ over a
   finite-degree real number field $E \subseteq \mathbb{R}$, derived as a
   `@[megatheorem_corollary]` theorem from the unified additive Matveev pillar
   `PaperLib.NumberField.matveev_linearForm_log` in
   `PaperLib.NumberTheory.DiophantineApproximation.Matveev`;
2. **Laurent–Mignotte–Nesterenko's explicit two-logarithm theorem** (1995) for
   $\Gamma = b_1 \log \gamma_1 + b_2 \log \gamma_2$ of two positive multiplicatively independent
   elements $\gamma_1, \gamma_2 \in E \cap \mathbb{R}_{>0}$, proved unconditionally under standard
   Lean axioms via `LaurentProof`.

Alongside both bounds, the module develops their height/parameter APIs under standard Lean axioms,
proves Liouville's archimedean height lower bound, establishes multiplicative independence of real
pairs (with witnesses $(2, \varphi)$ and $(2, 4)$), proves unconditional base cases and
hypothesis-sharpness counterexamples, and deduces support reduction, exponential lower bounds, and
exponential upper-bound elimination inequalities for Diophantine applications.

## Main declarations

- `PaperLib.Real.mulLinearFormSubOne`, `PaperLib.Real.matveevLowerBoundRHS`,
  `PaperLib.Real.SatisfiesMatveevBound`, `PaperLib.Real.liouville_log_abs_mulLinearFormSubOne_ge`:
  multiplicative form $\prod_i \gamma_i^{b_i} - 1$, Matveev lower-bound magnitude and predicate,
  and Liouville height lower bound under standard Lean axioms.
- `PaperLib.Real.matveev_rank_one`, `PaperLib.Real.matveev_two_three`,
  `PaperLib.Real.exists_satisfiesMatveevBound`,
  `PaperLib.Real.exists_mulLinearFormSubOne_eq_zero`,
  `PaperLib.Real.exists_not_satisfiesMatveevBound`: unconditional base cases ($t = 1$ over every
  real number field and concrete $t = 2$ witness at $(2, 3)$ over $\mathbb{Q}$) and
  hypothesis-sharpness counterexamples under standard Lean axioms.
- `PaperLib.Real.matveev_linearForm_log`, `PaperLib.Real.satisfiesMatveevBound_of_ne_zero`,
  `PaperLib.Real.exp_neg_lt_abs_of_matveev`, `PaperLib.Real.mul_log_sub_log_lt_of_matveev`:
  `@[megatheorem_corollary]` proof of Matveev's real lower bound and its support-reduced,
  exponential, and upper-bound-elimination consequences.
- `PaperLib.Real.IsMulIndepPair`, `PaperLib.Real.isMulIndepPair_two_goldenRatio`,
  `PaperLib.Real.not_isMulIndepPair_two_four`,
  `PaperLib.Real.linearForm_two_ne_zero_of_isMulIndepPair`, `PaperLib.Real.exp_two_logs_sub_one_eq`,
  `PaperLib.Real.lmnLogBound`, `PaperLib.Real.lmnCoeffBound`, `PaperLib.Real.lmnLowerBoundRHS`,
  `PaperLib.Real.SatisfiesLMNBound`: multiplicative independence API and
  Laurent–Mignotte–Nesterenko parameter and predicate API under standard Lean axioms.
- `PaperLib.Real.satisfiesLMNBound_of_left_eq_zero`,
  `PaperLib.Real.satisfiesLMNBound_of_right_eq_zero`, `PaperLib.Real.exists_satisfiesLMNBound`,
  `PaperLib.Real.exists_not_satisfiesLMNBound`,
  `PaperLib.Real.exists_linearForm_two_eq_zero_of_not_isMulIndepPair`: unconditional boundary
  cases, concrete witness at $(2, \varphi)$, and sharpness counterexamples under standard Lean
  axioms.
- `PaperLib.Real.laurentMignotteNesterenko_two_logs`, `PaperLib.Real.satisfiesLMNBound_of_lmn`,
  `PaperLib.Real.exp_neg_lt_abs_of_lmn`, `PaperLib.Real.mul_log_sub_log_lt_of_lmn`,
  `PaperLib.Real.satisfiesLMNBound_of_or_ne_zero`,
  `PaperLib.Real.mul_log_sub_log_lt_of_or_ne_zero`: proof of the Laurent–Mignotte–Nesterenko
  two-logarithm lower bound and consequences under standard Lean axioms.
-/

public section

namespace PaperLib.Real

/-! ### standard Lean axioms Matveev Definitions, API, and Liouville Bound -/

/-- Multiplicative linear form minus one $\Lambda = \prod_i \gamma_i^{b_i} - 1$ for real bases
$\gamma_i$ and integer exponents $b_i$. -/
noncomputable def mulLinearFormSubOne {ι : Type*} [Fintype ι] (b : ι → ℤ) (γ : ι → ℝ) : ℝ :=
  (∏ i, γ i ^ b i) - 1

/-- Defining formula for `Real.mulLinearFormSubOne`. -/
theorem mulLinearFormSubOne_def {ι : Type*} [Fintype ι] (b : ι → ℤ) (γ : ι → ℝ) :
    mulLinearFormSubOne b γ = (∏ i, γ i ^ b i) - 1 :=
  (rfl)

/-- For the zero exponent tuple, `Real.mulLinearFormSubOne 0 γ` vanishes. -/
@[simp, grind =]
theorem mulLinearFormSubOne_zero_left {ι : Type*} [Fintype ι] (γ : ι → ℝ) :
    mulLinearFormSubOne (0 : ι → ℤ) γ = 0 := by
  simp [mulLinearFormSubOne_def]

/-- When all bases equal `1`, `Real.mulLinearFormSubOne b 1` vanishes. -/
@[simp, grind =]
theorem mulLinearFormSubOne_one_right {ι : Type*} [Fintype ι] (b : ι → ℤ) :
    mulLinearFormSubOne b (1 : ι → ℝ) = 0 := by
  simp [mulLinearFormSubOne_def]

/-- Evaluation of `Real.mulLinearFormSubOne` on a single-term tuple indexed by `Fin 1`. -/
@[simp]
theorem mulLinearFormSubOne_fin_one (b : Fin 1 → ℤ) (γ : Fin 1 → ℝ) :
    mulLinearFormSubOne b γ = γ 0 ^ b 0 - 1 := by
  rw [mulLinearFormSubOne_def, Fin.prod_univ_one]

/-- `Real.mulLinearFormSubOne b γ` vanishes if and only if $\prod_i \gamma_i^{b_i} = 1$. -/
theorem mulLinearFormSubOne_eq_zero_iff {ι : Type*} [Fintype ι] (b : ι → ℤ) (γ : ι → ℝ) :
    mulLinearFormSubOne b γ = 0 ↔ ∏ i, γ i ^ b i = 1 :=
  sub_eq_zero

/-- For positive real bases $\gamma_i > 0$, the multiplicative form equals
$\exp\bigl(\sum_i b_i \log \gamma_i\bigr) - 1$. -/
theorem mulLinearFormSubOne_eq_exp_sub_one {ι : Type*} [Fintype ι] (b : ι → ℤ) {γ : ι → ℝ}
    (hγ : ∀ i, 0 < γ i) :
    mulLinearFormSubOne b γ = Real.exp (∑ i, (b i : ℝ) * Real.log (γ i)) - 1 := by
  rw [mulLinearFormSubOne_def, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm (b i : ℝ), Real.exp_mul, Real.exp_log (hγ i), Real.rpow_intCast]

/-- Explicit magnitude $M(t, D, B, A) = 1.4 \cdot 30^{t+3} t^{4.5} D^2 (1 + \log D)(1 + \log B)
\prod_{i=1}^t A_i$ in Matveev's lower bound for real logarithmic forms. -/
noncomputable def matveevLowerBoundRHS (t D : ℕ) (B : ℝ) (A : Fin t → ℝ) : ℝ :=
  1.4 * 30 ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
    (1 + Real.log D) * (1 + Real.log B) * ∏ i, A i

/-- Defining formula for `Real.matveevLowerBoundRHS`. -/
theorem matveevLowerBoundRHS_def (t D : ℕ) (B : ℝ) (A : Fin t → ℝ) :
    matveevLowerBoundRHS t D B A =
      1.4 * 30 ^ (t + 3) * (t : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 *
        (1 + Real.log D) * (1 + Real.log B) * ∏ i, A i :=
  (rfl)

/-- For $t = 0$ terms, `Real.matveevLowerBoundRHS 0 D B A` equals `0`. -/
@[simp, grind =]
theorem matveevLowerBoundRHS_zero_left (D : ℕ) (B : ℝ) (A : Fin 0 → ℝ) :
    matveevLowerBoundRHS 0 D B A = 0 := by
  rw [matveevLowerBoundRHS_def, Nat.cast_zero, Real.zero_rpow (by norm_num)]
  simp

/-- At degree $D = 0$, `Real.matveevLowerBoundRHS t 0 B A` equals `0`. -/
@[simp, grind =]
theorem matveevLowerBoundRHS_zero_degree (t : ℕ) (B : ℝ) (A : Fin t → ℝ) :
    matveevLowerBoundRHS t 0 B A = 0 := by
  simp [matveevLowerBoundRHS_def]

/-- Positivity of `Real.matveevLowerBoundRHS` for $t \ge 1$, $D \ge 1$, $B \ge 1$, and
$A_i > 0$. -/
theorem matveevLowerBoundRHS_pos {t D : ℕ} (ht : 1 ≤ t) (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B)
    {A : Fin t → ℝ} (hA : ∀ i, 0 < A i) :
    0 < matveevLowerBoundRHS t D B A := by
  rw [matveevLowerBoundRHS_def]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hprod : 0 < ∏ i : Fin t, A i := Finset.prod_pos fun i _ ↦ hA i
  positivity

/-- Nonnegativity of `Real.matveevLowerBoundRHS` for $D \ge 1$, $B \ge 1$, and $A_i \ge 0$. -/
theorem matveevLowerBoundRHS_nonneg {t D : ℕ} (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B)
    {A : Fin t → ℝ} (hA : ∀ i, 0 ≤ A i) :
    0 ≤ matveevLowerBoundRHS t D B A := by
  rw [matveevLowerBoundRHS_def]
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hprod : 0 ≤ ∏ i : Fin t, A i := Finset.prod_nonneg fun i _ ↦ hA i
  positivity

/-- Single-tuple Matveev lower-bound predicate
$-M(t, D, B, A) < \log \lvert \prod_{i=1}^t \gamma_i^{b_i} - 1 \rvert$. -/
def SatisfiesMatveevBound (t D : ℕ) (γ : Fin t → ℝ) (b : Fin t → ℤ) (B : ℝ)
    (A : Fin t → ℝ) : Prop :=
  -matveevLowerBoundRHS t D B A < Real.log |mulLinearFormSubOne b γ|

/-- Unfolding characterization of `Real.SatisfiesMatveevBound`. -/
@[simp, grind =]
theorem satisfiesMatveevBound_iff (t D : ℕ) (γ : Fin t → ℝ) (b : Fin t → ℤ) (B : ℝ)
    (A : Fin t → ℝ) :
    SatisfiesMatveevBound t D γ b B A ↔
      -matveevLowerBoundRHS t D B A < Real.log |mulLinearFormSubOne b γ| :=
  Iff.rfl

/-- **Liouville's archimedean height lower bound** for a nonzero multiplicative linear form minus
one $\prod_{i : \iota} \gamma_i^{b_i} - 1 \ne 0$ over a finite-dimensional intermediate field
$E \subseteq \mathbb{R}$ over $\mathbb{Q}$, proved directly from the fundamental inequality for
heights (`NumberField.InfinitePlace.inv_mulHeight₁_le_min_one_apply`). -/
theorem liouville_log_abs_mulLinearFormSubOne_ge
    {ι : Type*} [Fintype ι] (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (b : ι → ℤ) (γ : ι → E)
    (hne : mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0) :
    -(Module.finrank ℚ E : ℝ) *
        ((∑ i : ι, |(b i : ℝ)| * NumberField.absLogHeight₁ (γ i : ℝ)) + Real.log 2) ≤
      Real.log |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
  have : NumberField E := {}
  let v : NumberField.InfinitePlace E :=
    NumberField.InfinitePlace.mk (Complex.ofRealHom.comp E.val.toRingHom)
  let ξ : E := (∏ i : ι, γ i ^ b i) - 1
  have hval : (ξ : ℝ) = mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) := by
    change E.val ((∏ i : ι, γ i ^ b i) - 1) = (∏ i : ι, (γ i : ℝ) ^ b i) - 1
    simp [map_sub, map_prod, map_zpow₀]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hne (by rw [← hval, h0, ZeroMemClass.coe_zero])
  have hv_eq : v ξ = |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
    change ‖(Complex.ofRealHom.comp E.val.toRingHom) ξ‖ = _
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      IntermediateField.coe_val, hval, Complex.ofRealHom_eq_coe, Complex.norm_real,
      Real.norm_eq_abs]
  have hfund : (Height.mulHeight₁ ξ)⁻¹ ≤ |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
    rw [← hv_eq]
    exact (v.inv_mulHeight₁_le_min_one_apply hξ_ne).trans (min_le_right _ _)
  have hlog_inv : -Height.logHeight₁ ξ ≤ Real.log |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
    have h1 := Real.log_le_log (inv_pos.mpr (Height.mulHeight₁_pos ξ)) hfund
    rwa [Real.log_inv, ← Height.logHeight₁_eq_log_mulHeight₁] at h1
  have hD0 : (Module.finrank ℚ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := E)).ne'
  have hht_term : ∀ i : ι,
      Height.logHeight₁ (γ i ^ b i) =
        (Module.finrank ℚ E : ℝ) * (|(b i : ℝ)| * NumberField.absLogHeight₁ (γ i : ℝ)) := by
    intro i
    rw [Height.logHeight₁_zpow]
    have hmap : NumberField.absLogHeight₁ (γ i : ℝ) = NumberField.absLogHeight₁ (γ i) := by
      simpa using NumberField.absLogHeight₁_map E.val.toRingHom (γ i)
    rw [hmap, NumberField.absLogHeight₁_eq_div, Nat.cast_natAbs, Int.cast_abs]
    field_simp [hD0]
  have hht_ξ :
      Height.logHeight₁ ξ ≤
        (Module.finrank ℚ E : ℝ) *
          ((∑ i : ι, |(b i : ℝ)| * NumberField.absLogHeight₁ (γ i : ℝ)) + Real.log 2) := by
    calc Height.logHeight₁ ξ
      _ ≤ Height.totalWeight E * Real.log 2 +
            Height.logHeight₁ (∏ i : ι, γ i ^ b i) + Height.logHeight₁ (1 : E) :=
          Height.logHeight₁_sub_le _ _
      _ = (Module.finrank ℚ E : ℝ) * Real.log 2 +
            Height.logHeight₁ (∏ i : ι, γ i ^ b i) := by
          rw [NumberField.totalWeight_eq_finrank E, Height.logHeight₁_one, add_zero]
      _ ≤ (Module.finrank ℚ E : ℝ) * Real.log 2 +
            ∑ i : ι, Height.logHeight₁ (γ i ^ b i) := by
          gcongr
          exact Height.logHeight₁_prod_le Finset.univ (fun i ↦ γ i ^ b i)
      _ = (Module.finrank ℚ E : ℝ) *
            ((∑ i : ι, |(b i : ℝ)| * NumberField.absLogHeight₁ (γ i : ℝ)) + Real.log 2) := by
          simp_rw [hht_term]
          rw [← Finset.mul_sum]
          ring
  linarith

/-! ### standard Lean axioms Matveev Base Cases and Hypothesis-Sharpness Counterexamples -/

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hhalf3 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf3 2
  rw [← Real.exp_natCast_mul] at hsq
  have h2e : (2 : ℝ) < Real.exp 1 := by norm_num at hsq; linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log zero_lt_two h2e

private lemma min_abs_sub_one_le_abs_zpow_sub_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1)
    {b : ℤ} (hb : b ≠ 0) :
    min |γ - 1| |γ⁻¹ - 1| ≤ |γ ^ b - 1| := by
  have hpow_ge : ∀ {u : ℝ}, 0 < u → u ≠ 1 → ∀ {n : ℕ}, 1 ≤ n → |u - 1| ≤ |u ^ n - 1| := by
    intro u hu0 hu1 n hn
    have hn0 : n ≠ 0 := by omega
    rcases lt_or_gt_of_ne hu1 with hlt | hgt
    · have hle : u ^ n ≤ u := pow_le_of_le_one hu0.le hlt.le hn0
      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have hge : u ≤ u ^ n := le_self_pow₀ hgt.le hn0
      rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
      linarith
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · have hpow : γ ^ b = (γ⁻¹) ^ (-b).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow, zpow_neg, inv_inv]
    rw [hpow]
    exact (min_le_right _ _).trans (hpow_ge (inv_pos.mpr hγ0) (inv_ne_one.mpr hγ1) (by omega))
  · have hpow : γ ^ b = γ ^ b.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hpow]
    exact (min_le_left _ _).trans (hpow_ge hγ0 hγ1 (by omega))

private lemma log_min_abs_sub_one_gt_neg_finrank_mul {E : IntermediateField ℚ ℝ}
    [FiniteDimensional ℚ E] {γ : E} (hγ1 : (γ : ℝ) ≠ 1) :
    -(Module.finrank ℚ E : ℝ) * (NumberField.absLogHeight₁ (γ : ℝ) + 1) <
      Real.log (min |(γ : ℝ) - 1| |(γ : ℝ)⁻¹ - 1|) := by
  set D : ℕ := Module.finrank ℚ E
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hD_log2 : (D : ℝ) * Real.log 2 < (D : ℝ) := by nlinarith [log_two_lt_one]
  have hliouv_sign : ∀ s : ℤ, |s| = 1 →
      -((D : ℝ) * (NumberField.absLogHeight₁ (γ : ℝ) + Real.log 2)) ≤
        Real.log |(γ : ℝ) ^ s - 1| := by
    intro s hs
    have hne_s : mulLinearFormSubOne (fun _ : Fin 1 ↦ s) (fun _ ↦ (γ : ℝ)) ≠ 0 := by
      rw [mulLinearFormSubOne_fin_one]
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs with rfl | rfl
      · rw [zpow_one]; exact sub_ne_zero.mpr hγ1
      · rw [zpow_neg_one]; exact sub_ne_zero.mpr (inv_ne_one.mpr hγ1)
    have hl := liouville_log_abs_mulLinearFormSubOne_ge E (fun _ : Fin 1 ↦ s) (fun _ ↦ γ) hne_s
    have hsR : |(s : ℝ)| = 1 := by exact_mod_cast hs
    rw [Fin.sum_univ_one, hsR, one_mul, mulLinearFormSubOne_fin_one] at hl
    linarith
  rcases min_cases |(γ : ℝ) - 1| |(γ : ℝ)⁻¹ - 1| with ⟨heq, _⟩ | ⟨heq, _⟩
  · have hl1 := hliouv_sign 1 (by norm_num)
    rw [zpow_one] at hl1
    rw [heq]
    linarith
  · have hl_neg1 := hliouv_sign (-1) (by norm_num)
    rw [zpow_neg_one] at hl_neg1
    rw [heq]
    linarith

private lemma finrank_add_lt_matveevLowerBoundRHS_one {D : ℕ} (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B)
    {A : Fin 1 → ℝ} (hA : 0.16 ≤ A 0) :
    (D : ℝ) + A 0 < matveevLowerBoundRHS 1 D B A := by
  rw [matveevLowerBoundRHS_def, Fin.prod_univ_one]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  rw [show (30 : ℝ) ^ (1 + 3) = 810000 by norm_num,
    show ((1 : ℕ) : ℝ) ^ (4.5 : ℝ) = 1 by rw [Nat.cast_one, Real.one_rpow]]
  have hD2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hprod1 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hprod2 : (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) ≤
      (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) * (1 + Real.log B) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  nlinarith

/-- **Under standard Lean axioms, rank-one ($t = 1$) Matveev bound**: over every
finite-dimensional real intermediate
field $E \subseteq \mathbb{R}$, the exact $t = 1$ Matveev lower bound holds unconditionally via
Liouville's height inequality and monotonicity of positive powers. -/
theorem matveev_rank_one (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin 1 → E) (b : Fin 1 → ℤ) (B : ℝ) (A : Fin 1 → ℝ)
    (hγ_pos : ∀ i : Fin 1, 0 < (γ i : ℝ))
    (hΛ : mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0)
    (hB : ∀ i : Fin 1, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin 1,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i) :
    SatisfiesMatveevBound 1 (Module.finrank ℚ E) (fun i ↦ (γ i : ℝ)) b B A := by
  rw [satisfiesMatveevBound_iff]
  have hprod_eq : mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) = (γ 0 : ℝ) ^ b 0 - 1 :=
    mulLinearFormSubOne_fin_one _ _
  have hb0 : b 0 ≠ 0 := fun h0 ↦ hΛ (by rw [hprod_eq, h0, zpow_zero, sub_self])
  have hγ1 : (γ 0 : ℝ) ≠ 1 := fun h1 ↦ hΛ (by rw [hprod_eq, h1, one_zpow, sub_self])
  have h1B : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hb0 : (1 : ℝ) ≤ |(b 0 : ℝ)|).trans (hB 0)
  have hA_ht : (Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ 0 : ℝ) ≤ A 0 :=
    (le_max_left _ _).trans (hA 0)
  have hA_16 : (0.16 : ℝ) ≤ A 0 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 0)
  have hmin_pos : 0 < min |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1| :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hγ1))
      (abs_pos.mpr (sub_ne_zero.mpr (inv_ne_one.mpr hγ1)))
  have hlog_zpow : Real.log (min |(γ 0 : ℝ) - 1| |(γ 0 : ℝ)⁻¹ - 1|) ≤
      Real.log |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
    rw [hprod_eq]
    exact Real.log_le_log hmin_pos (min_abs_sub_one_le_abs_zpow_sub_one (hγ_pos 0) hγ1 hb0)
  linarith [log_min_abs_sub_one_gt_neg_finrank_mul hγ1,
    finrank_add_lt_matveevLowerBoundRHS_one (Module.finrank_pos (R := ℚ) (M := E)) h1B hA_16]

private lemma coe_bot_two : ((2 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 2 :=
  map_ofNat (⊥ : IntermediateField ℚ ℝ).val 2

private lemma coe_bot_three : ((3 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 3 :=
  map_ofNat (⊥ : IntermediateField ℚ ℝ).val 3

private lemma coe_bot_four : ((4 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 4 :=
  map_ofNat (⊥ : IntermediateField ℚ ℝ).val 4

/-- **Under standard Lean axioms, concrete $t = 2$ Matveev witness**: over $\mathbb{Q} \subseteq
\mathbb{R}$, the pair
$\gamma = (2, 3)$ with exponents $b = (1, -1)$ satisfies the exact Matveev lower bound
unconditionally for every admissible $(B, A)$. -/
theorem matveev_two_three (B : ℝ) (A : Fin 2 → ℝ)
    (hB : ∀ i : Fin 2, |((![(1 : ℤ), -1] i : ℤ) : ℝ)| ≤ B)
    (hA : ∀ i : Fin 2,
      max ((Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) *
          NumberField.absLogHeight₁ ((![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] i : ℝ)))
        (max |Real.log ((![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] i : ℝ))| 0.16) ≤ A i) :
    SatisfiesMatveevBound 2 (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ))
      (fun i ↦ (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] i : ℝ)) ![1, -1] B A := by
  rw [satisfiesMatveevBound_iff]
  have hfin : Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) = 1 := IntermediateField.finrank_bot
  have hΛ : mulLinearFormSubOne ![1, -1]
      (fun i ↦ (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] i : ℝ)) = -(1 / 3 : ℝ) := by
    rw [mulLinearFormSubOne_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coe_bot_two, coe_bot_three]
    norm_num
  have hlog_ge : -2 ≤ Real.log |mulLinearFormSubOne ![1, -1]
      (fun i ↦ (![(2 : (⊥ : IntermediateField ℚ ℝ)), 3] i : ℝ))| := by
    rw [hΛ, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), one_div, Real.log_inv]
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have h1B : (1 : ℝ) ≤ B := by simpa using hB 0
  have hA0 : (0.16 : ℝ) ≤ A 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 0)
  have hA1 : (0.16 : ℝ) ≤ A 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (hA 1)
  have hrhs_gt : 2 < matveevLowerBoundRHS 2 (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ)) B A := by
    rw [hfin, matveevLowerBoundRHS_def, Fin.prod_univ_two]
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg h1B
    have h2rpow : (1 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (4.5 : ℝ) := by
      rw [Nat.cast_ofNat]
      exact Real.one_le_rpow (by norm_num) (by norm_num)
    have hprodA : (0.0256 : ℝ) ≤ A 0 * A 1 := by nlinarith
    rw [Nat.cast_one, one_pow, Real.log_one, add_zero, mul_one, mul_one]
    have h1 : (1.4 * 30 ^ (2 + 3) * 1 * 1 * 0.0256 : ℝ) ≤
        1.4 * 30 ^ (2 + 3) * ((2 : ℕ) : ℝ) ^ (4.5 : ℝ) * (1 + Real.log B) * (A 0 * A 1) := by
      gcongr
      linarith
    norm_num at h1
    linarith
  linarith

/-- Non-vacuity witness for `Real.SatisfiesMatveevBound`: over `ℚ ⊆ ℝ` with $t = 2$,
$\gamma = (2, 3)$, $b = (1, -1)$, $B = 1$, and $A = (2, 2)$, the Matveev lower bound holds. -/
theorem exists_satisfiesMatveevBound :
    ∃ (t D : ℕ) (γ : Fin t → ℝ) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ),
      1 ≤ t ∧ 1 ≤ D ∧ (∀ i, 0 < γ i) ∧ (∀ i, b i ≠ 0) ∧
      mulLinearFormSubOne b γ ≠ 0 ∧ (∀ i, |(b i : ℝ)| ≤ B) ∧
      (∀ i, max |Real.log (γ i)| 0.16 ≤ A i) ∧
      SatisfiesMatveevBound t D γ b B A := by
  let E := (⊥ : IntermediateField ℚ ℝ)
  let γE : Fin 2 → E := ![2, 3]
  refine ⟨2, Module.finrank ℚ E, fun i ↦ (γE i : ℝ), ![1, -1], 1, ![2, 2],
    by decide, Module.finrank_pos, ?_, ?_, ?_, ?_, ?_, matveev_two_three 1 ![2, 2] ?_ ?_⟩
  · intro i; fin_cases i
    · change 0 < ((2 : E) : ℝ); rw [coe_bot_two]; norm_num
    · change 0 < ((3 : E) : ℝ); rw [coe_bot_three]; norm_num
  · intro i; fin_cases i <;> decide
  · rw [mulLinearFormSubOne_def, Fin.prod_univ_two]
    simp only [γE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coe_bot_two, coe_bot_three]
    norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i
    · change max |Real.log ((2 : E) : ℝ)| 0.16 ≤ 2
      rw [coe_bot_two, abs_of_nonneg (Real.log_nonneg one_le_two)]
      exact max_le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by norm_num)
    · change max |Real.log ((3 : E) : ℝ)| 0.16 ≤ 2
      rw [coe_bot_three, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]
      exact max_le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
        (by norm_num)
  · intro i; fin_cases i <;> norm_num
  · intro i
    have hfin : (Module.finrank ℚ E : ℝ) = 1 := by simp [E, IntermediateField.finrank_bot]
    rw [hfin, one_mul]
    have hbot : NumberField.absLogHeight₁ ((![(2 : E), 3] i : ℝ)) ≤ 2 := by
      have hrat2 : ((2 : E) : ℝ) = ((2 : ℚ) : ℝ) := by rw [coe_bot_two]; norm_num
      have hrat3 : ((3 : E) : ℝ) = ((3 : ℚ) : ℝ) := by rw [coe_bot_three]; norm_num
      fin_cases i
      · change NumberField.absLogHeight₁ ((2 : E) : ℝ) ≤ 2
        rw [hrat2, NumberField.absLogHeight₁_ratCast, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
          Rat.logHeight₁_natCast]
        norm_num
        exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
      · change NumberField.absLogHeight₁ ((3 : E) : ℝ) ≤ 2
        rw [hrat3, NumberField.absLogHeight₁_ratCast, show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
          Rat.logHeight₁_natCast]
        norm_num
        exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
    fin_cases i
    · refine max_le hbot ?_
      change max |Real.log ((2 : E) : ℝ)| 0.16 ≤ 2
      rw [coe_bot_two, abs_of_nonneg (Real.log_nonneg one_le_two)]
      exact max_le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by norm_num)
    · refine max_le hbot ?_
      change max |Real.log ((3 : E) : ℝ)| 0.16 ≤ 2
      rw [coe_bot_three, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]
      exact max_le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
        (by norm_num)

/-- **Sharpness (under standard Lean axioms) counterexample (nonvanishing hypothesis $\Lambda \ne
0$)**: the hypothesis
`mulLinearFormSubOne b γ ≠ 0` cannot be weakened to `∀ i, 0 < γ i`, `∀ i, γ i ≠ 1`, and
`∀ i, b i ≠ 0`, witnessed over $\mathbb{Q}$ by $\gamma = (2, 4)$ and $b = (2, -1)$, for which
$2^2 \cdot 4^{-1} - 1 = 0$ and the exponential lower bound fails for every $(B, A)$. -/
theorem exists_mulLinearFormSubOne_eq_zero :
    ∃ (γ : Fin 2 → (⊥ : IntermediateField ℚ ℝ)) (b : Fin 2 → ℤ),
      (∀ i, 0 < (γ i : ℝ)) ∧ (∀ i, (γ i : ℝ) ≠ 1) ∧ (∀ i, b i ≠ 0) ∧
      mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) = 0 ∧
      ∀ B A, ¬ Real.exp (-matveevLowerBoundRHS 2 (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ)) B A)
        < |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
  have hzero : mulLinearFormSubOne ![2, -1]
      (fun i ↦ (![(2 : (⊥ : IntermediateField ℚ ℝ)), 4] i : ℝ)) = 0 := by
    rw [mulLinearFormSubOne_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coe_bot_two, coe_bot_four]
    norm_num
  refine ⟨![2, 4], ![2, -1], ?_, ?_, ?_, hzero, ?_⟩
  · intro i
    fin_cases i
    · change 0 < ((2 : (⊥ : IntermediateField ℚ ℝ)) : ℝ); rw [coe_bot_two]; norm_num
    · change 0 < ((4 : (⊥ : IntermediateField ℚ ℝ)) : ℝ); rw [coe_bot_four]; norm_num
  · intro i
    fin_cases i
    · change ((2 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) ≠ 1; rw [coe_bot_two]; norm_num
    · change ((4 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) ≠ 1; rw [coe_bot_four]; norm_num
  · intro i; fin_cases i <;> norm_num
  · intro B A
    rw [hzero, abs_zero, not_lt]
    exact (Real.exp_pos _).le

/-- **Sharpness (under standard Lean axioms) counterexample (algebraicity hypothesis for Matveev's
bound)**: for any
parameters $(D, B, A)$, the transcendental pair $\gamma = (e, \exp(1 + \delta))$ with
$\delta = \exp(-(\max(M(2, D, B, A), 0) + 1))$ and $b = (1, -1)$ satisfies all positivity,
distinctness, nonvanishing, and logarithm-size conditions yet violates
`Real.SatisfiesMatveevBound`. -/
theorem exists_not_satisfiesMatveevBound_of_params (D : ℕ) (B : ℝ) (A : Fin 2 → ℝ) :
    ∃ γ : Fin 2 → ℝ,
      (∀ i, 0 < γ i) ∧ γ 0 ≠ γ 1 ∧ mulLinearFormSubOne ![1, -1] γ ≠ 0 ∧
      (∀ i, max |Real.log (γ i)| 0.16 ≤ 2) ∧
      ¬ SatisfiesMatveevBound 2 D γ ![1, -1] B A := by
  set M : ℝ := max (matveevLowerBoundRHS 2 D B A) 0
  set δ : ℝ := Real.exp (-(M + 1))
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  let γ : Fin 2 → ℝ := ![Real.exp 1, Real.exp (1 + δ)]
  have hΛ : mulLinearFormSubOne ![1, -1] γ = Real.exp (-δ) - 1 := by
    rw [mulLinearFormSubOne_def, Fin.prod_univ_two]
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zpow_one, zpow_neg_one, ← Real.exp_neg, ← Real.exp_add]
    ring_nf
  have hexp_lt1 : Real.exp (-δ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hΛ_ne : mulLinearFormSubOne ![1, -1] γ ≠ 0 := by
    rw [hΛ]
    linarith
  refine ⟨γ, ?_, ?_, hΛ_ne, ?_, ?_⟩
  · intro i; fin_cases i <;> exact Real.exp_pos _
  · exact (Real.exp_lt_exp.mpr (by linarith)).ne
  · intro i
    fin_cases i
    · change max |Real.log (Real.exp 1)| 0.16 ≤ 2
      rw [Real.log_exp]
      norm_num
    · change max |Real.log (Real.exp (1 + δ))| 0.16 ≤ 2
      rw [Real.log_exp, abs_of_pos (by linarith)]
      exact max_le (by linarith) (by norm_num)
  · rw [satisfiesMatveevBound_iff, not_lt, hΛ, abs_of_neg (by linarith)]
    have habs_le : -(Real.exp (-δ) - 1) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
    have hlog_le : Real.log (-(Real.exp (-δ) - 1)) ≤ -(M + 1) := by
      calc Real.log (-(Real.exp (-δ) - 1))
        _ ≤ Real.log δ := Real.log_le_log (by linarith) habs_le
        _ = -(M + 1) := Real.log_exp _
    have hleM : matveevLowerBoundRHS 2 D B A ≤ M := le_max_left _ _
    linarith

/-- Non-tautology witness for `Real.SatisfiesMatveevBound` showing that algebraicity cannot be
dropped even when $D = 1$, $B = 1$, $A = (2, 2)$, $b = (1, -1)$, and $\Lambda \ne 0$. -/
theorem exists_not_satisfiesMatveevBound :
    ∃ (γ : Fin 2 → ℝ) (b : Fin 2 → ℤ),
      (∀ i, 0 < γ i) ∧ γ 0 ≠ γ 1 ∧ (∀ i, b i ≠ 0) ∧
      mulLinearFormSubOne b γ ≠ 0 ∧ (∀ i, |(b i : ℝ)| ≤ 1) ∧
      (∀ i, max |Real.log (γ i)| 0.16 ≤ 2) ∧
      ¬ SatisfiesMatveevBound 2 1 γ b 1 ![2, 2] := by
  obtain ⟨γ, hpos, hne, hΛ, hlog, hnot⟩ :=
    exists_not_satisfiesMatveevBound_of_params 1 1 ![2, 2]
  refine ⟨γ, ![1, -1], hpos, hne, ?_, hΛ, ?_, hlog, hnot⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num

/-! ### Matveev's Theorem and Corollaries -/

/-- **Matveev's explicit lower bound for real logarithmic forms**: for every $t \ge 1$, every
finite-dimensional intermediate field $E \subseteq \mathbb{R}$ over $\mathbb{Q}$ of degree
$D = [E : \mathbb{Q}]$, positive elements $\gamma_1, \dots, \gamma_t \in E \cap \mathbb{R}_{>0}$,
and nonzero integer exponents $b_1, \dots, b_t \in \mathbb{Z} \setminus \{0\}$ such that
$\Lambda = \prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$, whenever $\lvert b_i \rvert \le B$ and
$\max\{D\, h(\gamma_i), \lvert \log \gamma_i \rvert, 0.16\} \le A_i$ for all $i$,
\[
  \log \lvert \Lambda \rvert >
    -1.4 \cdot 30^{t+3} t^{4.5} D^2 (1 + \log D)(1 + \log B) \prod_{i=1}^t A_i.
\]

References:
- E. M. Matveev (2000), *An explicit lower bound for a homogeneous rational linear form in
  logarithms of algebraic numbers. II*, Izv. Math. 64(6), 1217–1269.
- Y. Bugeaud, M. Mignotte, and S. Siksek (2006), *Classical and modular approaches to exponential
  Diophantine equations I. Fibonacci and Lucas perfect powers*, Ann. of Math. 163(3), 969–1018. -/
@[megatheorem_corollary]
theorem matveev_linearForm_log
    {t : ℕ} (ht : 1 ≤ t) (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ : Fin t → E) (b : Fin t → ℤ) (B : ℝ) (A : Fin t → ℝ)
    (hγ_pos : ∀ i : Fin t, 0 < (γ i : ℝ))
    (hb_ne : ∀ i : Fin t, b i ≠ 0)
    (hΛ : mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i) :
    -matveevLowerBoundRHS t (Module.finrank ℚ E) B A <
      Real.log |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
  have : NumberField E := {}
  let σ : E →+* ℂ := Complex.ofRealHom.comp E.val.toRingHom
  have hval : E.val ((∏ i : Fin t, γ i ^ b i) - 1) =
      mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) := by
    rw [mulLinearFormSubOne_def]
    simp [map_sub, map_prod, map_zpow₀]
  have hξ_ne : (∏ i : Fin t, γ i ^ b i) - 1 ≠ 0 :=
    fun h0 ↦ hΛ (by rw [← hval, h0, map_zero])
  have hA' : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i))
        (max |Real.log (σ (γ i)).re| 0.16) ≤ A i := by
    intro i
    have hht : NumberField.absLogHeight₁ (γ i) = NumberField.absLogHeight₁ (γ i : ℝ) :=
      (NumberField.absLogHeight₁_map E.val.toRingHom (γ i)).symm
    have hre : (σ (γ i)).re = (γ i : ℝ) := by simp [σ]
    rw [hht, hre]
    exact hA i
  have hres := PaperLib.NumberField.realMatveev_linearForm_log σ ht γ b B A
    (fun i ↦ by simp [σ]) (fun i ↦ by simpa [σ] using hγ_pos i) hb_ne hξ_ne hB hA'
  have hnorm : ‖σ ((∏ i : Fin t, γ i ^ b i) - 1)‖ =
      |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| := by
    simp only [σ, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, hval, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  rwa [hnorm, ← matveevLowerBoundRHS_def] at hres

private lemma prod_orderEmbOfFin_eq {t : ℕ} (S : Finset (Fin t)) (f : Fin t → ℝ) :
    (∏ j : Fin S.card, f (S.orderEmbOfFin rfl j)) = ∏ i ∈ S, f i := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by ext; simp
  conv_rhs => rw [← hmap, Finset.prod_map]
  rfl

private lemma thirty_pow_mul_prod_subfinset_le {t : ℕ} (S : Finset (Fin t)) {A : Fin t → ℝ}
    (hA : ∀ i : Fin t, 0.16 ≤ A i) :
    (30 : ℝ) ^ (S.card + 3) * (∏ j : Fin S.card, A (S.orderEmbOfFin rfl j)) ≤
      (30 : ℝ) ^ (t + 3) * ∏ i : Fin t, A i := by
  rw [prod_orderEmbOfFin_eq]
  have hA_pos : ∀ i : Fin t, 0 ≤ A i := fun i ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i)
  have hcard : S.card + Sᶜ.card + 3 = t + 3 := by
    have hc : S.card + Sᶜ.card = t := by simp
    omega
  have hsplit_prod : (∏ i : Fin t, A i) = (∏ i ∈ S, A i) * ∏ i ∈ Sᶜ, A i := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), Finset.sdiff_eq_inter_compl,
      Finset.univ_inter, mul_comm]
  have hcompl_ge_one : 1 ≤ (30 : ℝ) ^ Sᶜ.card * ∏ i ∈ Sᶜ, A i := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const_one (s := Sᶜ)]
    gcongr with i
    linarith [hA i]
  have hpow : (30 : ℝ) ^ (t + 3) = (30 : ℝ) ^ (S.card + 3) * (30 : ℝ) ^ Sᶜ.card := by
    rw [← hcard, add_right_comm, pow_add]
  have hbase_nn : 0 ≤ (30 : ℝ) ^ (S.card + 3) * ∏ i ∈ S, A i :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ hA_pos i)
  calc (30 : ℝ) ^ (S.card + 3) * ∏ i ∈ S, A i
      = ((30 : ℝ) ^ (S.card + 3) * ∏ i ∈ S, A i) * 1 := (mul_one _).symm
    _ ≤ ((30 : ℝ) ^ (S.card + 3) * ∏ i ∈ S, A i) * ((30 : ℝ) ^ Sᶜ.card * ∏ i ∈ Sᶜ, A i) :=
        mul_le_mul_of_nonneg_left hcompl_ge_one hbase_nn
    _ = (30 : ℝ) ^ (t + 3) * ∏ i : Fin t, A i := by rw [hpow, hsplit_prod]; ring

private lemma matveevLowerBoundRHS_subfinset_le {t D : ℕ} (hD : 1 ≤ D) {B : ℝ} (hB : 1 ≤ B)
    (S : Finset (Fin t)) {A : Fin t → ℝ} (hA : ∀ i : Fin t, 0.16 ≤ A i) :
    matveevLowerBoundRHS S.card D B (fun j ↦ A (S.orderEmbOfFin rfl j)) ≤
      matveevLowerBoundRHS t D B A := by
  rw [matveevLowerBoundRHS_def, matveevLowerBoundRHS_def]
  have hrpow : (S.card : ℝ) ^ (4.5 : ℝ) ≤ (t : ℝ) ^ (4.5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by simpa using S.card_le_univ))
      (by norm_num)
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hD)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hK_nn : 0 ≤ 1.4 * (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ)) * (1 + Real.log B) := by positivity
  have h1 := mul_le_mul (thirty_pow_mul_prod_subfinset_le S hA) hrpow
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i)))
  linarith [mul_le_mul_of_nonneg_left h1 hK_nn]

private lemma exp_lt_abs_of_lt_log_abs {x y : ℝ} (hy : y ≠ 0) (h : x < Real.log |y|) :
    Real.exp x < |y| := by
  rwa [← Real.exp_log (abs_pos.mpr hy), Real.exp_lt_exp]

private lemma log_le_sub_mul_log_of_le_mul_rpow_neg {y C ρ x : ℝ} (hy : y ≠ 0) (hC : 0 < C)
    (hρ : 0 < ρ) (hub : |y| ≤ C * ρ ^ (-x)) :
    Real.log |y| ≤ Real.log C - x * Real.log ρ := by
  calc Real.log |y| ≤ Real.log (C * ρ ^ (-x)) := Real.log_le_log (abs_pos.mpr hy) hub
    _ = Real.log C + Real.log (ρ ^ (-x)) :=
        Real.log_mul hC.ne' (Real.rpow_pos_of_pos hρ (-x)).ne'
    _ = Real.log C - x * Real.log ρ := by rw [Real.log_rpow hρ]; ring

/-- **Support-reduced Matveev lower bound**: Matveev's lower bound holds for arbitrary integer
exponent tuples $b : \mathrm{Fin}\ t \to \mathbb{Z}$ (possibly containing zero entries) whenever
$\prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$, obtained by restricting to the nonempty support
$S = \{i \mid b_i \ne 0\}$ and using $30 A_i \ge 4.8 \ge 1$ on $S^c$. -/
@[megatheorem_corollary]
theorem satisfiesMatveevBound_of_ne_zero
    {t : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin t → E} {b : Fin t → ℤ} {B : ℝ} {A : Fin t → ℝ}
    (hγ_pos : ∀ i : Fin t, 0 < (γ i : ℝ))
    (hΛ : mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i) :
    SatisfiesMatveevBound t (Module.finrank ℚ E) (fun i ↦ (γ i : ℝ)) b B A := by
  let S : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ b i ≠ 0
  have hS_nonempty : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hS_empty
    refine hΛ ?_
    rw [mulLinearFormSubOne_def, sub_eq_zero]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hb0 : b i = 0 := by
      by_contra hbi
      exact Finset.notMem_empty i (hS_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)
    simp [hb0]
  have hS_card : 1 ≤ S.card := Finset.card_pos.mpr hS_nonempty
  obtain ⟨i₀, hi₀⟩ := hS_nonempty
  have h1B : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs (Finset.mem_filter.mp hi₀).2 :
      (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (hB i₀)
  let γ' : Fin S.card → E := fun j ↦ γ (S.orderEmbOfFin rfl j)
  let b' : Fin S.card → ℤ := fun j ↦ b (S.orderEmbOfFin rfl j)
  let A' : Fin S.card → ℝ := fun j ↦ A (S.orderEmbOfFin rfl j)
  have hΛ_eq :
      mulLinearFormSubOne b' (fun j ↦ (γ' j : ℝ)) =
        mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) := by
    rw [mulLinearFormSubOne_def, mulLinearFormSubOne_def]
    congr 1
    rw [prod_orderEmbOfFin_eq S (fun i ↦ (γ i : ℝ) ^ b i)]
    refine Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hb0 : b i = 0 := by
      by_contra hbi
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)
    simp [hb0]
  have hb'_ne : ∀ j : Fin S.card, b' j ≠ 0 := fun j ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
  have hres := matveev_linearForm_log hS_card E γ' b' B A'
    (fun j ↦ hγ_pos _) hb'_ne (hΛ_eq.symm ▸ hΛ) (fun j ↦ hB _) (fun j ↦ hA _)
  rw [satisfiesMatveevBound_iff]
  rw [hΛ_eq] at hres
  have hA16 : ∀ i : Fin t, 0.16 ≤ A i := fun i ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hA i)
  linarith [matveevLowerBoundRHS_subfinset_le (Module.finrank_pos (R := ℚ) (M := E)) h1B S hA16]

/-- Exponential form of Matveev's lower bound for arbitrary integer exponents $b : \mathrm{Fin}\ t
\to \mathbb{Z}$: whenever $\prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$,
$\exp\bigl(-M(t, [E : \mathbb{Q}], B, A)\bigr) < \lvert \prod_{i=1}^t \gamma_i^{b_i} - 1 \rvert$.
-/
@[megatheorem_corollary]
theorem exp_neg_lt_abs_of_matveev
    {t : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin t → E} {b : Fin t → ℤ} {B : ℝ} {A : Fin t → ℝ}
    (hγ_pos : ∀ i : Fin t, 0 < (γ i : ℝ))
    (hΛ : mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i) :
    Real.exp (-matveevLowerBoundRHS t (Module.finrank ℚ E) B A) <
      |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| :=
  exp_lt_abs_of_lt_log_abs hΛ <| (satisfiesMatveevBound_iff _ _ _ _ _ _).mp
    (satisfiesMatveevBound_of_ne_zero E hγ_pos hΛ hB hA)

/-- Exponential-elimination corollary of Matveev's lower bound: combining an upper bound
$\lvert \prod_{i=1}^t \gamma_i^{b_i} - 1 \rvert \le C \rho^{-x}$ ($C > 0$, $\rho > 0$) with
$\prod_{i=1}^t \gamma_i^{b_i} - 1 \ne 0$ yields
$x \log \rho - \log C < M(t, [E : \mathbb{Q}], B, A)$. -/
@[megatheorem_corollary]
theorem mul_log_sub_log_lt_of_matveev
    {t : ℕ} (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ : Fin t → E} {b : Fin t → ℤ} {B : ℝ} {A : Fin t → ℝ} {C ρ x : ℝ}
    (hγ_pos : ∀ i : Fin t, 0 < (γ i : ℝ))
    (hΛ : mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0)
    (hB : ∀ i : Fin t, |(b i : ℝ)| ≤ B)
    (hA : ∀ i : Fin t,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C < matveevLowerBoundRHS t (Module.finrank ℚ E) B A := by
  have hlb := (satisfiesMatveevBound_iff _ _ _ _ _ _).mp
    (satisfiesMatveevBound_of_ne_zero E hγ_pos hΛ hB hA)
  linarith [log_le_sub_mul_log_of_le_mul_rpow_neg hΛ hC hρ hub]

/-! ### standard Lean axioms Multiplicative Independence and LMN Parameters -/

/-- Multiplicative independence of a pair of real numbers $(\gamma_1, \gamma_2)$: both
$\gamma_1 \ne 0$ and $\gamma_2 \ne 0$, and for all integer exponents $k_1, k_2 \in \mathbb{Z}$,
$\gamma_1^{k_1} \gamma_2^{k_2} = 1$ implies $k_1 = 0 \wedge k_2 = 0$. -/
def IsMulIndepPair (γ₁ γ₂ : ℝ) : Prop :=
  γ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, γ₁ ^ k₁ * γ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0

/-- Unfolding characterization of `Real.IsMulIndepPair`. -/
@[grind =]
theorem isMulIndepPair_iff {γ₁ γ₂ : ℝ} :
    IsMulIndepPair γ₁ γ₂ ↔
      γ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, γ₁ ^ k₁ * γ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 :=
  Iff.rfl

/-- Zero in the left component is never multiplicatively independent of any real number. -/
theorem not_isMulIndepPair_zero_left (γ₂ : ℝ) : ¬ IsMulIndepPair 0 γ₂ := by
  simp [isMulIndepPair_iff]

/-- Zero in the right component is never multiplicatively independent of any real number. -/
theorem not_isMulIndepPair_zero_right (γ₁ : ℝ) : ¬ IsMulIndepPair γ₁ 0 := by
  simp [isMulIndepPair_iff]

/-- Symmetry of multiplicative independence of real pairs. -/
theorem IsMulIndepPair.symm {γ₁ γ₂ : ℝ} (h : IsMulIndepPair γ₁ γ₂) :
    IsMulIndepPair γ₂ γ₁ := by
  rw [isMulIndepPair_iff] at h ⊢
  exact ⟨h.2.1, h.1, fun k₁ k₂ hmul ↦ (h.2.2 k₂ k₁ (by rwa [mul_comm] at hmul)).symm⟩

/-- Multiplicative independence of real pairs is symmetric in its two arguments. -/
theorem isMulIndepPair_comm {γ₁ γ₂ : ℝ} :
    IsMulIndepPair γ₁ γ₂ ↔ IsMulIndepPair γ₂ γ₁ :=
  ⟨IsMulIndepPair.symm, IsMulIndepPair.symm⟩

/-- The first component of a multiplicatively independent real pair is never equal to $1$. -/
theorem IsMulIndepPair.ne_one_left {γ₁ γ₂ : ℝ} (h : IsMulIndepPair γ₁ γ₂) : γ₁ ≠ 1 :=
  fun h1 ↦ absurd ((isMulIndepPair_iff.mp h).2.2 1 0 (by simp [h1])).1 one_ne_zero

/-- The second component of a multiplicatively independent real pair is never equal to $1$. -/
theorem IsMulIndepPair.ne_one_right {γ₁ γ₂ : ℝ} (h : IsMulIndepPair γ₁ γ₂) : γ₂ ≠ 1 :=
  h.symm.ne_one_left

private lemma isIntegral_int_zpow_goldenRatio (k : ℤ) : IsIntegral ℤ (Real.goldenRatio ^ k) := by
  have hφ : IsIntegral ℤ Real.goldenRatio :=
    ⟨Polynomial.X ^ 2 - Polynomial.X - 1, by monicity!, by simp⟩
  have hφ_inv : IsIntegral ℤ Real.goldenRatio⁻¹ :=
    ⟨Polynomial.X ^ 2 + Polynomial.X - 1, by monicity!, by rw [Real.inv_goldenRatio]; simp⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact hφ.pow n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hφ_inv.pow n

private lemma not_isIntegral_int_two_zpow_neg {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsIntegral ℤ ((2 : ℝ) ^ (-(n : ℤ))) := by
  intro h
  have hcast : algebraMap ℚ ℝ ((2 : ℚ) ^ (-(n : ℤ))) = (2 : ℝ) ^ (-(n : ℤ)) := by simp
  rw [← hcast] at h
  have hq : IsIntegral ℤ ((2 : ℚ) ^ (-(n : ℤ))) :=
    (isIntegral_algHom_iff (Rat.castHom ℝ).toIntAlgHom Rat.cast_injective).mp h
  obtain ⟨m, hm⟩ := (isIntegrallyClosed_iff ℚ).mp inferInstance hq
  have hm' : (m : ℚ) = ((2 : ℚ) ^ n)⁻¹ := by simpa [zpow_neg, zpow_natCast] using hm
  have hmulQ : (m : ℚ) * (2 : ℚ) ^ n = 1 := by
    rw [hm', inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]
  have hmulZ : m * (2 : ℤ) ^ n = 1 := by exact_mod_cast hmulQ
  have h2le : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hn
  rcases le_or_gt m 0 with hm0 | hm_pos
  · have : m * (2 : ℤ) ^ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm0 (by positivity)
    omega
  · have : (2 : ℤ) ≤ m * (2 : ℤ) ^ n := by nlinarith
    omega

/-- The real algebraic numbers $2$ and $\varphi = (1 + \sqrt{5}) / 2$ are multiplicatively
independent, since $\varphi$ is an algebraic unit over $\mathbb{Z}$ whereas $2$ is not. -/
theorem isMulIndepPair_two_goldenRatio : IsMulIndepPair 2 Real.goldenRatio := by
  rw [isMulIndepPair_iff]
  refine ⟨two_ne_zero, Real.goldenRatio_pos.ne', fun k₁ k₂ hmul ↦ ?_⟩
  have hk₁ : k₁ = 0 := by
    by_contra hk₁_ne
    have hpow_eq : (2 : ℝ) ^ (-k₁) = Real.goldenRatio ^ k₂ := by
      rw [zpow_neg]; exact (eq_inv_of_mul_eq_one_right hmul).symm
    rcases lt_or_gt_of_ne hk₁_ne with hk₁_neg | hk₁_pos
    · have h2_eq : (2 : ℝ) ^ ((-k₁).toNat : ℤ) = Real.goldenRatio ^ k₂ := by
        rw [Int.toNat_of_nonneg (by omega), hpow_eq]
      have h2_int : IsIntegral ℤ ((2 : ℝ) ^ (-((-k₁).toNat : ℤ))) := by
        rw [zpow_neg, h2_eq, ← zpow_neg]; exact isIntegral_int_zpow_goldenRatio (-k₂)
      exact not_isIntegral_int_two_zpow_neg (by omega) h2_int
    · have h2_int : IsIntegral ℤ ((2 : ℝ) ^ (-(k₁.toNat : ℤ))) := by
        rw [Int.toNat_of_nonneg (by omega), hpow_eq]; exact isIntegral_int_zpow_goldenRatio k₂
      exact not_isIntegral_int_two_zpow_neg (by omega) h2_int
  subst hk₁
  rw [zpow_zero, one_mul] at hmul
  refine ⟨rfl, ?_⟩
  by_contra hk₂_ne
  have hlog := congr_arg Real.log hmul
  rw [Real.log_zpow, Real.log_one] at hlog
  exact hk₂_ne (Int.cast_eq_zero.mp
    ((mul_eq_zero.mp hlog).resolve_right (Real.log_pos Real.one_lt_goldenRatio).ne'))

/-- Non-tautology witness for `Real.IsMulIndepPair`: the distinct positive integers $2$ and
$4 = 2^2$ are multiplicatively dependent since $2^2 \cdot 4^{-1} = 1$. -/
theorem not_isMulIndepPair_two_four : ¬ IsMulIndepPair 2 4 := by
  rw [isMulIndepPair_iff]
  exact fun h ↦ absurd (h.2.2 2 (-1) (by norm_num)).1 (by decide)

/-- Non-vacuity witness for `Real.IsMulIndepPair` with distinct positive real arguments. -/
theorem exists_isMulIndepPair :
    ∃ γ₁ γ₂ : ℝ, γ₁ ≠ γ₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ IsMulIndepPair γ₁ γ₂ :=
  ⟨2, Real.goldenRatio, Real.goldenRatio_lt_two.ne', zero_lt_two, Real.goldenRatio_pos,
    isMulIndepPair_two_goldenRatio⟩

/-- Non-tautology witness for `Real.IsMulIndepPair` with distinct positive real arguments. -/
theorem exists_not_isMulIndepPair :
    ∃ γ₁ γ₂ : ℝ, γ₁ ≠ γ₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ ¬ IsMulIndepPair γ₁ γ₂ :=
  ⟨2, 4, by norm_num, by norm_num, by norm_num, not_isMulIndepPair_two_four⟩

/-- Nonvanishing of a nontrivial homogeneous integer linear form in two real logarithms of
positive multiplicatively independent real numbers: if $\gamma_1, \gamma_2 > 0$ satisfy
`Real.IsMulIndepPair` and $(b_1, b_2) \ne (0, 0)$, then
$b_1 \log \gamma_1 + b_2 \log \gamma_2 \ne 0$. -/
theorem linearForm_two_ne_zero_of_isMulIndepPair {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hindep : IsMulIndepPair γ₁ γ₂)
    {b₁ b₂ : ℤ} (hb : b₁ ≠ 0 ∨ b₂ ≠ 0) :
    (b₁ : ℝ) * Real.log γ₁ + (b₂ : ℝ) * Real.log γ₂ ≠ 0 := by
  intro hzero
  have hexp : Real.exp ((b₁ : ℝ) * Real.log γ₁ + (b₂ : ℝ) * Real.log γ₂) = 1 := by
    rw [hzero, Real.exp_zero]
  rw [Real.exp_add, mul_comm (b₁ : ℝ), Real.exp_mul, Real.exp_log hγ₁, Real.rpow_intCast,
    mul_comm (b₂ : ℝ), Real.exp_mul, Real.exp_log hγ₂, Real.rpow_intCast] at hexp
  obtain ⟨hb₁0, hb₂0⟩ := (isMulIndepPair_iff.mp hindep).2.2 b₁ b₂ hexp
  exact hb.elim (fun h ↦ h hb₁0) (fun h ↦ h hb₂0)

/-- Connection between the two-logarithm form $\Gamma = b_1 \log \gamma_1 + b_2 \log \gamma_2$
and the two-variable multiplicative form $\Lambda = \gamma_1^{b_1} \gamma_2^{b_2} - 1$: for
$\gamma_1, \gamma_2 > 0$, one has $e^\Gamma - 1 = \Lambda$. -/
theorem exp_two_logs_sub_one_eq {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (b₁ b₂ : ℤ) :
    Real.exp ((b₁ : ℝ) * Real.log γ₁ + (b₂ : ℝ) * Real.log γ₂) - 1 =
      mulLinearFormSubOne ![b₁, b₂] ![γ₁, γ₂] := by
  have hγ : ∀ i : Fin 2, 0 < ![γ₁, γ₂] i := fun i ↦ by fin_cases i <;> assumption
  rw [mulLinearFormSubOne_eq_exp_sub_one ![b₁, b₂] hγ, Fin.sum_univ_two]
  rfl

/-- Modified logarithmic Weil height $\max\{h(\gamma), \lvert \log \gamma \rvert / D, 1 / D\}$
of a real number $\gamma$ at degree $D$ in the Laurent–Mignotte–Nesterenko two-logarithm theorem.
-/
noncomputable def lmnLogBound (D : ℕ) (γ : ℝ) : ℝ :=
  max (NumberField.absLogHeight₁ γ) (max (|Real.log γ| / (D : ℝ)) (1 / (D : ℝ)))

/-- Defining formula for `Real.lmnLogBound`. -/
theorem lmnLogBound_def (D : ℕ) (γ : ℝ) :
    lmnLogBound D γ =
      max (NumberField.absLogHeight₁ γ) (max (|Real.log γ| / (D : ℝ)) (1 / (D : ℝ))) :=
  (rfl)

/-- At $\gamma = 1$, `Real.lmnLogBound D 1` simplifies to `(D : ℝ)⁻¹`. -/
@[simp, grind =]
theorem lmnLogBound_one (D : ℕ) : lmnLogBound D 1 = (D : ℝ)⁻¹ := by
  rw [lmnLogBound_def, NumberField.absLogHeight₁_one, Real.log_one, abs_zero, zero_div, one_div,
    max_eq_right (inv_nonneg.mpr (Nat.cast_nonneg D)),
    max_eq_right (inv_nonneg.mpr (Nat.cast_nonneg D))]

/-- The absolute logarithmic Weil height is bounded above by `Real.lmnLogBound D γ`. -/
theorem absLogHeight₁_le_lmnLogBound (D : ℕ) (γ : ℝ) :
    NumberField.absLogHeight₁ γ ≤ lmnLogBound D γ :=
  le_max_left _ _

/-- The normalized logarithm $\lvert \log \gamma \rvert / D$ is bounded above by
`Real.lmnLogBound D γ`. -/
theorem abs_log_div_le_lmnLogBound (D : ℕ) (γ : ℝ) :
    |Real.log γ| / (D : ℝ) ≤ lmnLogBound D γ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The reciprocal degree $1 / D$ is bounded above by `Real.lmnLogBound D γ`. -/
theorem one_div_le_lmnLogBound (D : ℕ) (γ : ℝ) :
    1 / (D : ℝ) ≤ lmnLogBound D γ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Strict positivity of `Real.lmnLogBound D γ` whenever $D \ge 1$. -/
theorem lmnLogBound_pos {D : ℕ} (hD : 1 ≤ D) (γ : ℝ) : 0 < lmnLogBound D γ :=
  lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hD)) (one_div_le_lmnLogBound D γ)

/-- Normalized coefficient height $b' = \frac{\lvert b_1 \rvert}{D \log B_2} +
\frac{\lvert b_2 \rvert}{D \log B_1}$ in the Laurent–Mignotte–Nesterenko two-logarithm theorem. -/
noncomputable def lmnCoeffBound (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) : ℝ :=
  |(b₁ : ℝ)| / ((D : ℝ) * Real.log B₂) + |(b₂ : ℝ)| / ((D : ℝ) * Real.log B₁)

/-- Defining formula for `Real.lmnCoeffBound`. -/
theorem lmnCoeffBound_def (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnCoeffBound D B₁ B₂ b₁ b₂ =
      |(b₁ : ℝ)| / ((D : ℝ) * Real.log B₂) + |(b₂ : ℝ)| / ((D : ℝ) * Real.log B₁) :=
  (rfl)

/-- For zero exponents $(b_1, b_2) = (0, 0)$, `Real.lmnCoeffBound` vanishes. -/
@[simp, grind =]
theorem lmnCoeffBound_zero_zero (D : ℕ) (B₁ B₂ : ℝ) :
    lmnCoeffBound D B₁ B₂ 0 0 = 0 := by
  simp [lmnCoeffBound_def]

/-- At degree $D = 0$, `Real.lmnCoeffBound` equals `0`. -/
@[simp, grind =]
theorem lmnCoeffBound_zero_degree (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnCoeffBound 0 B₁ B₂ b₁ b₂ = 0 := by
  simp [lmnCoeffBound_def]

/-- Negating the first integer exponent leaves `Real.lmnCoeffBound` unchanged. -/
@[simp]
theorem lmnCoeffBound_neg_left (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnCoeffBound D B₁ B₂ (-b₁) b₂ = lmnCoeffBound D B₁ B₂ b₁ b₂ := by
  simp [lmnCoeffBound_def]

/-- Negating the second integer exponent leaves `Real.lmnCoeffBound` unchanged. -/
@[simp]
theorem lmnCoeffBound_neg_right (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnCoeffBound D B₁ B₂ b₁ (-b₂) = lmnCoeffBound D B₁ B₂ b₁ b₂ := by
  simp [lmnCoeffBound_def]

/-- Symmetry of `Real.lmnCoeffBound` under simultaneously swapping $(B_1, b_1) \leftrightarrow
(B_2, b_2)$. -/
theorem lmnCoeffBound_comm (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnCoeffBound D B₁ B₂ b₁ b₂ = lmnCoeffBound D B₂ B₁ b₂ b₁ := by
  rw [lmnCoeffBound_def, lmnCoeffBound_def, add_comm]

/-- Magnitude of the Laurent–Mignotte–Nesterenko lower bound for two real logarithms:
$24.34\, D^4 \bigl(\max\{\log b' + 0.14, 21 / D, 1 / 2\}\bigr)^2 \log B_1 \log B_2$. -/
noncomputable def lmnLowerBoundRHS (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) : ℝ :=
  24.34 * (D : ℝ) ^ 4 *
    (max (Real.log (lmnCoeffBound D B₁ B₂ b₁ b₂) + 0.14) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
    Real.log B₁ * Real.log B₂

/-- Defining formula for `Real.lmnLowerBoundRHS`. -/
theorem lmnLowerBoundRHS_def (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnLowerBoundRHS D B₁ B₂ b₁ b₂ =
      24.34 * (D : ℝ) ^ 4 *
        (max (Real.log (lmnCoeffBound D B₁ B₂ b₁ b₂) + 0.14) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 *
        Real.log B₁ * Real.log B₂ :=
  (rfl)

/-- At degree $D = 0$, `Real.lmnLowerBoundRHS` equals `0`. -/
@[simp, grind =]
theorem lmnLowerBoundRHS_zero_degree (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnLowerBoundRHS 0 B₁ B₂ b₁ b₂ = 0 := by
  simp [lmnLowerBoundRHS_def]

/-- When $B_1 = 1$, `Real.lmnLowerBoundRHS` vanishes. -/
@[simp, grind =]
theorem lmnLowerBoundRHS_one_left (D : ℕ) (B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnLowerBoundRHS D 1 B₂ b₁ b₂ = 0 := by
  simp [lmnLowerBoundRHS_def]

/-- When $B_2 = 1$, `Real.lmnLowerBoundRHS` vanishes. -/
@[simp, grind =]
theorem lmnLowerBoundRHS_one_right (D : ℕ) (B₁ : ℝ) (b₁ b₂ : ℤ) :
    lmnLowerBoundRHS D B₁ 1 b₁ b₂ = 0 := by
  simp [lmnLowerBoundRHS_def]

/-- Negating the first integer exponent leaves `Real.lmnLowerBoundRHS` unchanged. -/
@[simp]
theorem lmnLowerBoundRHS_neg_left (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnLowerBoundRHS D B₁ B₂ (-b₁) b₂ = lmnLowerBoundRHS D B₁ B₂ b₁ b₂ := by
  simp [lmnLowerBoundRHS_def]

/-- Negating the second integer exponent leaves `Real.lmnLowerBoundRHS` unchanged. -/
@[simp]
theorem lmnLowerBoundRHS_neg_right (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnLowerBoundRHS D B₁ B₂ b₁ (-b₂) = lmnLowerBoundRHS D B₁ B₂ b₁ b₂ := by
  simp [lmnLowerBoundRHS_def]

/-- Symmetry of `Real.lmnLowerBoundRHS` under simultaneously swapping $(B_1, b_1) \leftrightarrow
(B_2, b_2)$. -/
theorem lmnLowerBoundRHS_comm (D : ℕ) (B₁ B₂ : ℝ) (b₁ b₂ : ℤ) :
    lmnLowerBoundRHS D B₁ B₂ b₁ b₂ = lmnLowerBoundRHS D B₂ B₁ b₂ b₁ := by
  rw [lmnLowerBoundRHS_def, lmnLowerBoundRHS_def, lmnCoeffBound_comm D B₁ B₂ b₁ b₂]
  ring

/-- Strict positivity of `Real.lmnLowerBoundRHS` when $D \ge 1$, $B_1 > 1$, and $B_2 > 1$. -/
theorem lmnLowerBoundRHS_pos {D : ℕ} (hD : 1 ≤ D) {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (b₁ b₂ : ℤ) :
    0 < lmnLowerBoundRHS D B₁ B₂ b₁ b₂ := by
  rw [lmnLowerBoundRHS_def]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hlog₁ : 0 < Real.log B₁ := Real.log_pos hB₁
  have hlog₂ : 0 < Real.log B₂ := Real.log_pos hB₂
  have hmax_pos : 0 < max (Real.log (lmnCoeffBound D B₁ B₂ b₁ b₂) + 0.14)
      (max (21 / (D : ℝ)) (1 / 2)) :=
    lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  positivity

/-- Single-tuple Laurent–Mignotte–Nesterenko lower-bound predicate
$-L(D, B_1, B_2, b_1, b_2) < \log \lvert b_1 \log \gamma_1 + b_2 \log \gamma_2 \rvert$. -/
def SatisfiesLMNBound (D : ℕ) (γ₁ γ₂ : ℝ) (b₁ b₂ : ℤ) (B₁ B₂ : ℝ) : Prop :=
  -lmnLowerBoundRHS D B₁ B₂ b₁ b₂ < Real.log |(b₁ : ℝ) * Real.log γ₁ + (b₂ : ℝ) * Real.log γ₂|

/-- Unfolding characterization of `Real.SatisfiesLMNBound`. -/
@[simp, grind =]
theorem satisfiesLMNBound_iff (D : ℕ) (γ₁ γ₂ : ℝ) (b₁ b₂ : ℤ) (B₁ B₂ : ℝ) :
    SatisfiesLMNBound D γ₁ γ₂ b₁ b₂ B₁ B₂ ↔
      -lmnLowerBoundRHS D B₁ B₂ b₁ b₂ <
        Real.log |(b₁ : ℝ) * Real.log γ₁ + (b₂ : ℝ) * Real.log γ₂| :=
  Iff.rfl

/-! ### standard Lean axioms LMN Base Cases and Hypothesis-Sharpness Counterexamples -/

private lemma min_abs_sub_one_le_abs_log {γ : ℝ} (hγ : 0 < γ) :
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

private lemma finrank_mul_add_one_lt_lmnLowerBoundRHS {D : ℕ} (hD : 1 ≤ D)
    {h B₁ B₂ : ℝ} (hB₁ : 1 / (D : ℝ) ≤ Real.log B₁)
    (hB₂_h : h ≤ Real.log B₂) (hB₂_d : 1 / (D : ℝ) ≤ Real.log B₂) (b₁ b₂ : ℤ) :
    (D : ℝ) * (h + 1) < lmnLowerBoundRHS D B₁ B₂ b₁ b₂ := by
  rw [lmnLowerBoundRHS_def]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hlog₁_pos : 0 < Real.log B₁ := (one_div_pos.mpr hD_pos).trans_le hB₁
  have hlog₂_pos : 0 < Real.log B₂ := (one_div_pos.mpr hD_pos).trans_le hB₂_d
  have hD_mul₁ : 1 ≤ (D : ℝ) * Real.log B₁ := by
    have := mul_le_mul_of_nonneg_left hB₁ hD_pos.le
    rwa [mul_one_div_cancel hD_pos.ne'] at this
  have hD_mul₂ : 1 ≤ (D : ℝ) * Real.log B₂ := by
    have := mul_le_mul_of_nonneg_left hB₂_d hD_pos.le
    rwa [mul_one_div_cancel hD_pos.ne'] at this
  have hmax_half : (1 / 2 : ℝ) ≤
      max (Real.log (lmnCoeffBound D B₁ B₂ b₁ b₂) + 0.14) (max (21 / (D : ℝ)) (1 / 2)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hsq_ge : (1 / 4 : ℝ) ≤
      (max (Real.log (lmnCoeffBound D B₁ B₂ b₁ b₂) + 0.14) (max (21 / (D : ℝ)) (1 / 2))) ^ 2 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hmax_half 2]
  have hcore : (24.34 / 4) * (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ ≤
      24.34 * (D : ℝ) ^ 4 *
        (max (Real.log (lmnCoeffBound D B₁ B₂ b₁ b₂) + 0.14)
          (max (21 / (D : ℝ)) (1 / 2))) ^ 2 * Real.log B₁ * Real.log B₂ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg hD_pos.le 4]) hlog₁_pos.le) hlog₂_pos.le
  have hD_le_D2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hD2_le_D4 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 4 := by nlinarith [sq_nonneg ((D : ℝ) ^ 2 - 1)]
  have hterm_h : (D : ℝ) * h ≤ (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ := by
    calc (D : ℝ) * h ≤ (D : ℝ) * Real.log B₂ := mul_le_mul_of_nonneg_left hB₂_h hD_pos.le
      _ = 1 * ((D : ℝ) * Real.log B₂) := (one_mul _).symm
      _ ≤ ((D : ℝ) * Real.log B₁) * ((D : ℝ) * Real.log B₂) :=
          mul_le_mul_of_nonneg_right hD_mul₁ (by positivity)
      _ = (D : ℝ) ^ 2 * (Real.log B₁ * Real.log B₂) := by ring
      _ ≤ (D : ℝ) ^ 4 * (Real.log B₁ * Real.log B₂) :=
          mul_le_mul_of_nonneg_right hD2_le_D4 (by positivity)
      _ = (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ := by ring
  have hterm_D : (D : ℝ) ≤ (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ := by
    calc (D : ℝ) ≤ (D : ℝ) ^ 2 := hD_le_D2
      _ = (D : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (D : ℝ) ^ 2 * (((D : ℝ) * Real.log B₁) * ((D : ℝ) * Real.log B₂)) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hD_mul₁ hD_mul₂) (by positivity)
      _ = (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ := by ring
  have hpos_prod : 0 < (D : ℝ) ^ 4 * Real.log B₁ * Real.log B₂ := by positivity
  linarith

/-- **Under standard Lean axioms, boundary case ($b_1 = 0, b_2 \ne 0$)**: unconditional
verification of
`Real.SatisfiesLMNBound` for any $\gamma_2 \in E \cap \mathbb{R}_{>0}$ with $\gamma_2 \ne 1$,
via Liouville's height inequality on $\gamma_2^{\pm 1} - 1$. -/
theorem satisfiesLMNBound_of_left_eq_zero
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ₁ : ℝ) {γ₂ : E} {b₂ : ℤ} {B₁ B₂ : ℝ}
    (hγ₂ : 0 < (γ₂ : ℝ)) (hγ₂_ne : (γ₂ : ℝ) ≠ 1) (hb₂ : b₂ ≠ 0)
    (hlogB₁ : 1 / (Module.finrank ℚ E : ℝ) ≤ Real.log B₁)
    (hlogB₂ : lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂) :
    SatisfiesLMNBound (Module.finrank ℚ E) γ₁ (γ₂ : ℝ) 0 b₂ B₁ B₂ := by
  rw [satisfiesLMNBound_iff]
  simp only [Int.cast_zero, zero_mul, zero_add]
  have hmin_pos : 0 < min |(γ₂ : ℝ) - 1| |(γ₂ : ℝ)⁻¹ - 1| :=
    lt_min (abs_pos.mpr (sub_ne_zero.mpr hγ₂_ne))
      (abs_pos.mpr (sub_ne_zero.mpr (inv_ne_one.mpr hγ₂_ne)))
  have hb₂_ge : (1 : ℝ) ≤ |(b₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hb₂
  have hmin_le_prod : min |(γ₂ : ℝ) - 1| |(γ₂ : ℝ)⁻¹ - 1| ≤ |(b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
    rw [abs_mul]
    calc min |(γ₂ : ℝ) - 1| |(γ₂ : ℝ)⁻¹ - 1| ≤ |Real.log (γ₂ : ℝ)| :=
          min_abs_sub_one_le_abs_log hγ₂
      _ = 1 * |Real.log (γ₂ : ℝ)| := (one_mul _).symm
      _ ≤ |(b₂ : ℝ)| * |Real.log (γ₂ : ℝ)| := mul_le_mul_of_nonneg_right hb₂_ge (abs_nonneg _)
  have hlog_ge := Real.log_le_log hmin_pos hmin_le_prod
  linarith [log_min_abs_sub_one_gt_neg_finrank_mul hγ₂_ne,
    finrank_mul_add_one_lt_lmnLowerBoundRHS (Module.finrank_pos (R := ℚ) (M := E))
      hlogB₁ ((absLogHeight₁_le_lmnLogBound _ _).trans hlogB₂)
      ((one_div_le_lmnLogBound _ _).trans hlogB₂) 0 b₂]

/-- **Under standard Lean axioms, boundary case ($b_1 \ne 0, b_2 = 0$)**: unconditional
verification of
`Real.SatisfiesLMNBound` for any $\gamma_1 \in E \cap \mathbb{R}_{>0}$ with $\gamma_1 \ne 1$,
deduced by symmetry from `Real.satisfiesLMNBound_of_left_eq_zero`. -/
theorem satisfiesLMNBound_of_right_eq_zero
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ₁ : E} (γ₂ : ℝ) {b₁ : ℤ} {B₁ B₂ : ℝ}
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₁_ne : (γ₁ : ℝ) ≠ 1) (hb₁ : b₁ ≠ 0)
    (hlogB₁ : lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁)
    (hlogB₂ : 1 / (Module.finrank ℚ E : ℝ) ≤ Real.log B₂) :
    SatisfiesLMNBound (Module.finrank ℚ E) (γ₁ : ℝ) γ₂ b₁ 0 B₁ B₂ := by
  have hsymm := satisfiesLMNBound_of_left_eq_zero E γ₂ hγ₁ hγ₁_ne hb₁ hlogB₂ hlogB₁
  rw [satisfiesLMNBound_iff] at hsymm ⊢
  rwa [lmnLowerBoundRHS_comm, add_comm ((b₁ : ℝ) * Real.log (γ₁ : ℝ))]

/-- **Under standard Lean axioms, concrete witness for `Real.SatisfiesLMNBound`**: on the
multiplicatively
independent algebraic pair $(\gamma_1, \gamma_2) = (2, \varphi)$ with $D = 2$, $B_1 = B_2 = e$,
and $b_1 = b_2 = 1$, the Laurent–Mignotte–Nesterenko inequality holds unconditionally. -/
theorem exists_satisfiesLMNBound :
    ∃ (D : ℕ) (γ₁ γ₂ : ℝ) (b₁ b₂ : ℤ) (B₁ B₂ : ℝ),
      1 ≤ D ∧ γ₁ ≠ γ₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ IsMulIndepPair γ₁ γ₂ ∧
      b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ 1 < B₁ ∧ 1 < B₂ ∧
      SatisfiesLMNBound D γ₁ γ₂ b₁ b₂ B₁ B₂ := by
  refine ⟨2, 2, Real.goldenRatio, 1, 1, Real.exp 1, Real.exp 1, by decide,
    Real.goldenRatio_lt_two.ne', zero_lt_two, Real.goldenRatio_pos, isMulIndepPair_two_goldenRatio,
    one_ne_zero, one_ne_zero,
    Real.one_lt_exp_iff.mpr zero_lt_one, Real.one_lt_exp_iff.mpr zero_lt_one, ?_⟩
  rw [satisfiesLMNBound_iff]
  simp only [Int.cast_one, one_mul]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hφ_gt : (3 / 2 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have h5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt zero_le_two]; norm_num
    linarith
  have hlogφ_gt : (1 / 3 : ℝ) ≤ Real.log Real.goldenRatio := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 3 : ℝ)).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    have hlt := Real.log_lt_log (Real.exp_pos _)
      ((by linarith : Real.exp (1 / 3 : ℝ) ≤ 3 / 2).trans_lt hφ_gt)
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hsum_gt : (1 / 3 : ℝ) ≤ |Real.log 2 + Real.log Real.goldenRatio| := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hlog_ge : Real.log (1 / 3 : ℝ) ≤ Real.log |Real.log 2 + Real.log Real.goldenRatio| :=
    Real.log_le_log (by norm_num) hsum_gt
  have hlog13 : -2 ≤ Real.log (1 / 3 : ℝ) := by
    have he13 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 2])
    have hle := Real.log_le_log (Real.exp_pos (-2)) he13
    rwa [Real.log_exp] at hle
  have hrhs_ge : 2 < lmnLowerBoundRHS 2 (Real.exp 1) (Real.exp 1) 1 1 := by
    rw [lmnLowerBoundRHS_def, Real.log_exp]
    have hmax : (10.5 : ℝ) ≤
        max (Real.log (lmnCoeffBound 2 (Real.exp 1) (Real.exp 1) 1 1) + 0.14)
          (max (21 / (2 : ℝ)) (1 / 2)) :=
      le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10.5) hmax 2]
  linarith

/-- **Sharpness (under standard Lean axioms) counterexample (algebraicity hypothesis for LMN)**: on
the transcendental
pair $(e, \exp(1 + e^{-20000}))$ with $D = 1$, $B_1 = B_2 = e$, and $(b_1, b_2) = (1, -1)$,
`Real.SatisfiesLMNBound` fails even though $b_1 \log \gamma_1 + b_2 \log \gamma_2 \ne 0$. -/
theorem exists_not_satisfiesLMNBound :
    ∃ (D : ℕ) (γ₁ γ₂ : ℝ) (b₁ b₂ : ℤ) (B₁ B₂ : ℝ),
      1 ≤ D ∧ γ₁ ≠ γ₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ 1 < B₁ ∧ 1 < B₂ ∧
      (b₁ : ℝ) * Real.log γ₁ + (b₂ : ℝ) * Real.log γ₂ ≠ 0 ∧
      ¬ SatisfiesLMNBound D γ₁ γ₂ b₁ b₂ B₁ B₂ := by
  refine ⟨1, Real.exp 1, Real.exp (1 + Real.exp (-20000)), 1, -1, Real.exp 1, Real.exp 1,
    le_rfl, (Real.exp_lt_exp.mpr (lt_add_of_pos_right 1 (Real.exp_pos (-20000)))).ne,
    Real.exp_pos _, Real.exp_pos _, one_ne_zero, by decide,
    Real.one_lt_exp_iff.mpr zero_lt_one, Real.one_lt_exp_iff.mpr zero_lt_one, ?_, ?_⟩
  · simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Real.log_exp]
    have hpos := Real.exp_pos (-20000 : ℝ)
    linarith
  · rw [satisfiesLMNBound_iff, not_lt]
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Real.log_exp]
    rw [show (1 : ℝ) + -(1 + Real.exp (-20000)) = -Real.exp (-20000) by ring,
      abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp,
      lmnLowerBoundRHS_def, lmnCoeffBound_def, Real.log_exp]
    simp only [Nat.cast_one, one_pow, mul_one, Int.cast_one, Int.cast_neg, abs_one, abs_neg,
      div_one]
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    have hmax_eq : max (Real.log 2 + 0.14) (max 21 (1 / 2)) = 21 := by
      rw [show max (21 : ℝ) (1 / 2) = 21 by norm_num, max_eq_right]
      linarith [log_two_lt_one]
    rw [hmax_eq]
    norm_num

/-- **Sharpness (under standard Lean axioms) counterexample (multiplicative independence hypothesis
for LMN)**: over
$\mathbb{Q}$, the positive algebraic pair $(2, 4)$ is multiplicatively dependent with
$2 \log 2 - \log 4 = 0$, refuting the exponential Laurent–Mignotte–Nesterenko lower bound for
every $(B_1, B_2)$. -/
theorem exists_linearForm_two_eq_zero_of_not_isMulIndepPair :
    ∃ (γ₁ γ₂ : (⊥ : IntermediateField ℚ ℝ)) (b₁ b₂ : ℤ),
      0 < (γ₁ : ℝ) ∧ 0 < (γ₂ : ℝ) ∧ (γ₁ : ℝ) ≠ (γ₂ : ℝ) ∧
      ¬ IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ) ∧ b₁ ≠ 0 ∧ b₂ ≠ 0 ∧
      (b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ) = 0 ∧
      ∀ B₁ B₂,
        ¬ Real.exp (-lmnLowerBoundRHS (Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ)) B₁ B₂ b₁ b₂) <
          |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
  have hzero : ((2 : ℤ) : ℝ) * Real.log (2 : ℝ) + ((-1 : ℤ) : ℝ) * Real.log (4 : ℝ) = 0 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hz : ((2 : ℤ) : ℝ) * Real.log ((2 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) +
      ((-1 : ℤ) : ℝ) * Real.log ((4 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 0 := by
    rw [coe_bot_two, coe_bot_four]
    exact hzero
  refine ⟨2, 4, 2, -1, ?_, ?_, ?_, ?_, by decide, by decide, hz, ?_⟩
  · rw [coe_bot_two]; norm_num
  · rw [coe_bot_four]; norm_num
  · rw [coe_bot_two, coe_bot_four]; norm_num
  · rw [coe_bot_two, coe_bot_four]; exact not_isMulIndepPair_two_four
  · intro B₁ B₂
    rw [hz, abs_zero, not_lt]
    exact (Real.exp_pos _).le

/-! ### Laurent–Mignotte–Nesterenko Theorem (Canonical Megatheorem) and Corollaries -/

/-- **Laurent–Mignotte–Nesterenko two-logarithm lower bound**: for every finite-dimensional
intermediate field $E \subseteq \mathbb{R}$ over $\mathbb{Q}$ of degree $D = [E : \mathbb{Q}]$,
positive multiplicatively independent elements $\gamma_1, \gamma_2 \in E \cap \mathbb{R}_{>0}$,
nonzero integers $b_1, b_2 \in \mathbb{Z} \setminus \{0\}$, and real numbers $B_1, B_2 > 1$
satisfying $\log B_i \ge \max\{h(\gamma_i), \lvert \log \gamma_i \rvert / D, 1 / D\}$ ($i = 1, 2$),
\[
  \log \lvert b_1 \log \gamma_1 + b_2 \log \gamma_2 \rvert >
    -24.34\, D^4 \Bigl(\max\Bigl\{\log b' + 0.14, \frac{21}{D}, \frac{1}{2}\Bigr\}\Bigr)^2
      \log B_1 \log B_2,
\]
where $b' = \lvert b_1 \rvert / (D \log B_2) + \lvert b_2 \rvert / (D \log B_1)$.

Reference: Michel Laurent, Maurice Mignotte, and Yuri Nesterenko (1995), *Formes linéaires en deux
logarithmes et déterminants d'interpolation*, J. Number Theory 55(2), 285–321. -/
theorem laurentMignotteNesterenko_two_logs
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    (γ₁ γ₂ : E) (b₁ b₂ : ℤ) (B₁ B₂ : ℝ)
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₂ : 0 < (γ₂ : ℝ))
    (hindep : IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ))
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁)
    (hlogB₂ : lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂) :
    -lmnLowerBoundRHS (Module.finrank ℚ E) B₁ B₂ b₁ b₂ <
      Real.log |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| := by
  simpa only [lmnLowerBoundRHS_def, lmnCoeffBound_def] using
    LaurentProof.laurentMignotteNesterenko_two_logs_proof E γ₁ γ₂ b₁ b₂ B₁ B₂
      hγ₁ hγ₂ (isMulIndepPair_iff.mp hindep).2.2 hb₁ hb₂ hB₁ hB₂ hlogB₁ hlogB₂

/-- Predicate form of `Real.laurentMignotteNesterenko_two_logs` for nonzero integer coefficients
$b_1, b_2 \in \mathbb{Z} \setminus \{0\}$. -/
theorem satisfiesLMNBound_of_lmn
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {B₁ B₂ : ℝ}
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₂ : 0 < (γ₂ : ℝ))
    (hindep : IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ))
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁)
    (hlogB₂ : lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂) :
    SatisfiesLMNBound (Module.finrank ℚ E) (γ₁ : ℝ) (γ₂ : ℝ) b₁ b₂ B₁ B₂ :=
  laurentMignotteNesterenko_two_logs E γ₁ γ₂ b₁ b₂ B₁ B₂
    hγ₁ hγ₂ hindep hb₁ hb₂ hB₁ hB₂ hlogB₁ hlogB₂

/-- Exponential lower bound on $\lvert b_1 \log \gamma_1 + b_2 \log \gamma_2 \rvert$ deduced from
`Real.laurentMignotteNesterenko_two_logs` for nonzero $b_1, b_2 \in \mathbb{Z} \setminus \{0\}$. -/
theorem exp_neg_lt_abs_of_lmn
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {B₁ B₂ : ℝ}
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₂ : 0 < (γ₂ : ℝ))
    (hindep : IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ))
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁)
    (hlogB₂ : lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂) :
    Real.exp (-lmnLowerBoundRHS (Module.finrank ℚ E) B₁ B₂ b₁ b₂) <
      |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| :=
  exp_lt_abs_of_lt_log_abs
    (linearForm_two_ne_zero_of_isMulIndepPair hγ₁ hγ₂ hindep (Or.inl hb₁)) <|
    (satisfiesLMNBound_iff _ _ _ _ _ _ _).mp
      (satisfiesLMNBound_of_lmn E hγ₁ hγ₂ hindep hb₁ hb₂ hB₁ hB₂ hlogB₁ hlogB₂)

/-- Exponential-elimination corollary of `Real.laurentMignotteNesterenko_two_logs` for nonzero
$b_1, b_2 \ne 0$: whenever $\lvert b_1 \log \gamma_1 + b_2 \log \gamma_2 \rvert \le C \rho^{-x}$
($C > 0$, $\rho > 0$), one has
$x \log \rho - \log C < L([E : \mathbb{Q}], B_1, B_2, b_1, b_2)$. -/
theorem mul_log_sub_log_lt_of_lmn
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {B₁ B₂ C ρ x : ℝ}
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₂ : 0 < (γ₂ : ℝ))
    (hindep : IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ))
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁)
    (hlogB₂ : lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C < lmnLowerBoundRHS (Module.finrank ℚ E) B₁ B₂ b₁ b₂ := by
  have hne := linearForm_two_ne_zero_of_isMulIndepPair hγ₁ hγ₂ hindep (b₂ := b₂) (Or.inl hb₁)
  have hlb := (satisfiesLMNBound_iff _ _ _ _ _ _ _).mp
    (satisfiesLMNBound_of_lmn E hγ₁ hγ₂ hindep hb₁ hb₂ hB₁ hB₂ hlogB₁ hlogB₂)
  linarith [log_le_sub_mul_log_of_le_mul_rpow_neg hne hC hρ hub]

/-- Extended Laurent–Mignotte–Nesterenko bound valid for every integer pair $(b_1, b_2)$ with
$b_1 \ne 0 \vee b_2 \ne 0$, combining `Real.laurentMignotteNesterenko_two_logs` when both
$b_1, b_2 \ne 0$ with unconditional Liouville height estimates when one coefficient vanishes. -/
theorem satisfiesLMNBound_of_or_ne_zero
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {B₁ B₂ : ℝ}
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₂ : 0 < (γ₂ : ℝ))
    (hindep : IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ))
    (hb : b₁ ≠ 0 ∨ b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁)
    (hlogB₂ : lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂) :
    SatisfiesLMNBound (Module.finrank ℚ E) (γ₁ : ℝ) (γ₂ : ℝ) b₁ b₂ B₁ B₂ := by
  by_cases hb₁ : b₁ = 0
  · subst hb₁
    exact satisfiesLMNBound_of_left_eq_zero E (γ₁ : ℝ) hγ₂ hindep.ne_one_right
      (hb.resolve_left (by decide)) ((one_div_le_lmnLogBound _ _).trans hlogB₁) hlogB₂
  · by_cases hb₂ : b₂ = 0
    · subst hb₂
      exact satisfiesLMNBound_of_right_eq_zero E (γ₂ : ℝ) hγ₁ hindep.ne_one_left hb₁
        hlogB₁ ((one_div_le_lmnLogBound _ _).trans hlogB₂)
    · exact satisfiesLMNBound_of_lmn E hγ₁ hγ₂ hindep hb₁ hb₂ hB₁ hB₂ hlogB₁ hlogB₂

/-- Exponential-elimination corollary of `Real.satisfiesLMNBound_of_or_ne_zero` valid for any
$(b_1, b_2) \ne (0, 0)$: whenever
$\lvert b_1 \log \gamma_1 + b_2 \log \gamma_2 \rvert \le C \rho^{-x}$ ($C > 0$, $\rho > 0$),
one has $x \log \rho - \log C < L([E : \mathbb{Q}], B_1, B_2, b_1, b_2)$. -/
theorem mul_log_sub_log_lt_of_or_ne_zero
    (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E]
    {γ₁ γ₂ : E} {b₁ b₂ : ℤ} {B₁ B₂ C ρ x : ℝ}
    (hγ₁ : 0 < (γ₁ : ℝ)) (hγ₂ : 0 < (γ₂ : ℝ))
    (hindep : IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ))
    (hb : b₁ ≠ 0 ∨ b₂ ≠ 0)
    (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlogB₁ : lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁)
    (hlogB₂ : lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂)
    (hC : 0 < C) (hρ : 0 < ρ)
    (hub : |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| ≤ C * ρ ^ (-x)) :
    x * Real.log ρ - Real.log C < lmnLowerBoundRHS (Module.finrank ℚ E) B₁ B₂ b₁ b₂ := by
  have hne := linearForm_two_ne_zero_of_isMulIndepPair hγ₁ hγ₂ hindep hb
  have hlb := (satisfiesLMNBound_iff _ _ _ _ _ _ _).mp
    (satisfiesLMNBound_of_or_ne_zero E hγ₁ hγ₂ hindep hb hB₁ hB₂ hlogB₁ hlogB₂)
  linarith [log_le_sub_mul_log_of_le_mul_rpow_neg hne hC hρ hub]

end PaperLib.Real
