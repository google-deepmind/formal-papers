module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Explicit Adams–Bashforth and Adams–Moulton Multistep Methods

General $k$-step Adams linear multistep methods ($\rho_k(\zeta) = \zeta^k - \zeta^{k-1}$),
lag-indexed explicit Adams–Bashforth schemes ($\mathrm{AB}1$–$\mathrm{AB}4$), and the implicit
Adams–Moulton trapezoidal scheme ($\mathrm{AM}2$): exact Frobenius companion-matrix power formulas,
companion idempotence for $m \ge k - 1$, unit row-sum companion norm $\|C_{\rho_k}^n\|_\infty = 1$,
universal zero-stability, consistency characterization via lag-weight sums, exact consistency orders
and leading error constants, uniqueness of $\mathrm{AB}2$, multistep $A$-stability separation
between $\mathrm{AM}2$ and explicit Adams–Bashforth schemes, and unconditional Banach-space global
$O(h^p)$ convergence of explicit Adams–Bashforth methods without upper step-size restrictions.

## Main declarations

- `LinearMultistep.adamsAlpha`, `LinearMultistep.adamsMethod`,
  `LinearMultistep.adamsBashforthBeta`, `LinearMultistep.adamsBashforth`,
  `LinearMultistep.adamsBashforthStep`, `LinearMultistep.ab1`, `LinearMultistep.ab2`,
  `LinearMultistep.ab3`, `LinearMultistep.ab4`, `LinearMultistep.am2`: general $k$-step Adams and
  explicit Adams–Bashforth constructors, explicit vector-space step map, canonical explicit schemes
  $\mathrm{AB}1$–$\mathrm{AB}4$, and implicit trapezoidal method $\mathrm{AM}2$.
- `LinearMultistep.adamsBashforth_step_eq_iff`,
  `LinearMultistep.existsUnique_adamsBashforth_step_solution`: exact equivalence between the
  multistep recurrence and the lag-indexed explicit step update, and unconditional unique explicit
  step solvability.
- `LinearMultistep.rhoPoly_adamsMethod`,
  `LinearMultistep.satisfiesDahlquistRootCondition_adamsMethod`,
  `LinearMultistep.companionMatrix_adamsMethod_apply`,
  `LinearMultistep.companionMatrix_pow_adamsMethod_apply`,
  `LinearMultistep.companionMatrix_pow_succ_adamsMethod_of_ge`,
  `LinearMultistep.matrixInfNorm_companionMatrix_pow_adamsMethod`,
  `LinearMultistep.isZeroStable_adamsMethod`,
  `LinearMultistep.isZeroStable_adamsBashforth`: generating polynomial, Dahlquist root condition,
  closed-form companion powers, companion idempotence, exact norm $\|C_{\rho_k}^n\|_\infty = 1$,
  and universal zero-stability.
- `LinearMultistep.isConsistent_adamsBashforth_iff`,
  `LinearMultistep.isConvergentOnConstantComplexODEs_adamsBashforth_iff`,
  `LinearMultistep.isConsistentOfOrder_ab1`, `LinearMultistep.errorConstant_ab1_two`,
  `LinearMultistep.isConsistentOfOrder_ab2`, `LinearMultistep.errorConstant_ab2_three`,
  `LinearMultistep.isConsistentOfOrder_two_adamsBashforth_two_iff`,
  `LinearMultistep.isConsistentOfOrder_ab3`, `LinearMultistep.errorConstant_ab3_four`,
  `LinearMultistep.isConsistentOfOrder_ab4`, `LinearMultistep.errorConstant_ab4_five`,
  `LinearMultistep.isConsistentOfOrder_am2`, `LinearMultistep.errorConstant_am2_three`:
  lag-sum consistency and Dahlquist-convergence characterization, exact orders and error constants,
  and uniqueness of $\mathrm{AB}2$.
- `LinearMultistep.isMultistepAStable_am2`,
  `LinearMultistep.not_isMultistepAStable_adamsBashforth`,
  `LinearMultistep.not_isMultistepAStable_ab2`,
  `LinearMultistep.exists_real_instability_ab2`: multistep $A$-stability of $\mathrm{AM}2$ versus
  universal failure of multistep $A$-stability for consistent explicit Adams–Bashforth methods.
- `LinearMultistep.adamsBashforthDefectFactor`,
  `LinearMultistep.adamsBashforth_global_error_bound`: unconditional global $O(h^p)$ Banach-space
  convergence bound for explicit Adams–Bashforth methods for every $h > 0$.

## References

* Davoud Mirzaei, Behnam Hashemi, Vahid Azimi-Mousolou, *LREI: A fast numerical solver for
  quantum Landau-Lifshitz equations*, arXiv:2508.21200 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace LinearMultistep

section AdamsDefinitions

/-- State-coefficient vector $\alpha^{\mathrm{Ad}} \in \mathbb{R}^{k+1}$ of a $k$-step Adams
method: $\alpha_k^{\mathrm{Ad}} = 1$, $\alpha_{k-1}^{\mathrm{Ad}} = -1$ (for $k \ge 1$), and
$\alpha_j^{\mathrm{Ad}} = 0$ for $j < k - 1$ (with $\alpha_0^{\mathrm{Ad}} = 1$ at $k = 0$). -/
@[expose] def adamsAlpha (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  if (j : ℕ) = k then 1 else if (j : ℕ) + 1 = k then -1 else 0

/-- Definitional unfolding of `adamsAlpha`. -/
lemma adamsAlpha_def (k : ℕ) (j : Fin (k + 1)) :
    adamsAlpha k j = if (j : ℕ) = k then 1 else if (j : ℕ) + 1 = k then -1 else 0 := rfl

/-- Leading state coefficient $\alpha_k^{\mathrm{Ad}} = 1$. -/
@[simp, grind =] lemma adamsAlpha_last (k : ℕ) : adamsAlpha k (Fin.last k) = 1 := by
  simp [adamsAlpha]

/-- Penultimate state coefficient $\alpha_{k-1}^{\mathrm{Ad}} = -1$ for $k \ge 1$. -/
lemma adamsAlpha_pred {k : ℕ} (hk : 1 ≤ k) :
    adamsAlpha k ⟨k - 1, by omega⟩ = -1 := by
  dsimp [adamsAlpha]
  split_ifs with h1 h2
  · exfalso; omega
  · rfl
  · exfalso; omega

/-- State coefficients $\alpha_j^{\mathrm{Ad}}$ vanish strictly below $k - 1$. -/
lemma adamsAlpha_of_lt_pred {k : ℕ} {j : Fin (k + 1)} (hj : (j : ℕ) + 1 < k) :
    adamsAlpha k j = 0 := by
  dsimp [adamsAlpha]
  split_ifs with h1 h2
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- General $k$-step Adams linear multistep method $(\alpha^{\mathrm{Ad}}, \beta)$ with arbitrary
derivative weights $\beta \in \mathbb{R}^{k+1}$. -/
@[expose] def adamsMethod (k : ℕ) (beta : Fin (k + 1) → ℝ) : LinearMultistep k :=
  ⟨adamsAlpha k, beta⟩

/-- Definitional unfolding of `adamsMethod`. -/
lemma adamsMethod_def (k : ℕ) (beta : Fin (k + 1) → ℝ) :
    adamsMethod k beta = ⟨adamsAlpha k, beta⟩ := rfl

/-- State-coefficient projection of `adamsMethod`. -/
@[simp, grind =] lemma adamsMethod_alpha (k : ℕ) (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).alpha = adamsAlpha k := rfl

/-- Derivative-coefficient projection of `adamsMethod`. -/
@[simp, grind =] lemma adamsMethod_beta (k : ℕ) (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).beta = beta := rfl

/-- Every Adams method is normalized ($\alpha_k = 1$). -/
theorem isNormalized_adamsMethod (k : ℕ) (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).IsNormalized := by
  rw [isNormalized_iff, adamsMethod_alpha, adamsAlpha_last]

/-- Forward-indexed derivative weights $\beta \in \mathbb{R}^{k+1}$ associated with lag-indexed
explicit Adams–Bashforth history weights `bLag : Fin k → ℝ` ($\beta_k = 0$ and
$\beta_j = b_{\mathrm{lag}}(k - 1 - j)$ for $0 \le j < k$). -/
@[expose] def adamsBashforthBeta {k : ℕ} (bLag : Fin k → ℝ) (j : Fin (k + 1)) : ℝ :=
  if hj : (j : ℕ) < k then bLag ⟨k - 1 - (j : ℕ), by omega⟩ else 0

/-- Definitional unfolding of `adamsBashforthBeta`. -/
lemma adamsBashforthBeta_def {k : ℕ} (bLag : Fin k → ℝ) (j : Fin (k + 1)) :
    adamsBashforthBeta bLag j =
      if hj : (j : ℕ) < k then bLag ⟨k - 1 - (j : ℕ), by omega⟩ else 0 := rfl

/-- Leading derivative weight of an explicit Adams–Bashforth method vanishes ($\beta_k = 0$). -/
@[simp, grind =] lemma adamsBashforthBeta_last {k : ℕ} (bLag : Fin k → ℝ) :
    adamsBashforthBeta bLag (Fin.last k) = 0 := by
  simp [adamsBashforthBeta]

/-- History derivative weight $\beta_j = b_{\mathrm{lag}}(k - 1 - j)$ for $j : \mathrm{Fin}\,k$. -/
@[simp, grind =] lemma adamsBashforthBeta_castSucc {k : ℕ} (bLag : Fin k → ℝ) (j : Fin k) :
    adamsBashforthBeta bLag (Fin.castSucc j) = bLag ⟨k - 1 - (j : ℕ), by omega⟩ := by
  simp [adamsBashforthBeta, j.isLt]

private def lagRevEquiv (k : ℕ) : Fin k ≃ Fin k where
  toFun j := ⟨k - 1 - (j : ℕ), by have := j.isLt; omega⟩
  invFun ℓ := ⟨k - 1 - (ℓ : ℕ), by have := ℓ.isLt; omega⟩
  left_inv j := Fin.ext (by have := j.isLt; dsimp; omega)
  right_inv ℓ := Fin.ext (by have := ℓ.isLt; dsimp; omega)

private lemma sum_adamsBashforthBeta_castSucc_apply {M : Type*} [AddCommMonoid M]
    {k : ℕ} (F : ℝ → ℕ → M) (bLag : Fin k → ℝ) :
    (∑ j : Fin k, F (adamsBashforthBeta bLag (Fin.castSucc j)) (j : ℕ)) =
      ∑ ℓ : Fin k, F (bLag ℓ) (k - 1 - (ℓ : ℕ)) := by
  rw [← Equiv.sum_comp (lagRevEquiv k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adamsBashforthBeta_castSucc]
  have hj_eq : (⟨k - 1 - ((lagRevEquiv k j : Fin k) : ℕ), by
      have := (lagRevEquiv k j).isLt; omega⟩ : Fin k) = j :=
    (lagRevEquiv k).left_inv j
  have hval : ((lagRevEquiv k j : Fin k) : ℕ) = k - 1 - (j : ℕ) := rfl
  rw [hj_eq, hval]

/-- Explicit $k$-step Adams–Bashforth linear multistep method $\mathcal{M}_{\mathrm{AB}}(k, b)$
parameterized by lag-indexed weights `bLag : Fin k → ℝ`, where `bLag ℓ` weights the lag-$(\ell+1)$
derivative evaluation $f(y_{n+k-1-\ell})$. -/
@[expose] def adamsBashforth (k : ℕ) (bLag : Fin k → ℝ) : LinearMultistep k :=
  adamsMethod k (adamsBashforthBeta bLag)

/-- Definitional unfolding of `adamsBashforth`. -/
lemma adamsBashforth_def (k : ℕ) (bLag : Fin k → ℝ) :
    adamsBashforth k bLag = adamsMethod k (adamsBashforthBeta bLag) := rfl

/-- State-coefficient projection of `adamsBashforth`. -/
@[simp, grind =] lemma adamsBashforth_alpha (k : ℕ) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).alpha = adamsAlpha k := rfl

/-- Derivative-coefficient projection of `adamsBashforth`. -/
@[simp, grind =] lemma adamsBashforth_beta (k : ℕ) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).beta = adamsBashforthBeta bLag := rfl

/-- Every explicit Adams–Bashforth method is normalized ($\alpha_k = 1$). -/
theorem isNormalized_adamsBashforth (k : ℕ) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).IsNormalized :=
  isNormalized_adamsMethod k (adamsBashforthBeta bLag)

/-- Every `adamsBashforth` method is explicit ($\beta_k = 0$). -/
theorem isExplicit_adamsBashforth (k : ℕ) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).IsExplicit := by
  rw [isExplicit_iff, adamsBashforth_beta, adamsBashforthBeta_last]

/-- Explicit $k$-step Adams–Bashforth vector-space step map
$\Phi_{\mathrm{AB}, b, h}(y_{\mathrm{curr}}; F_0, \dots, F_{k-1}) =
y_{\mathrm{curr}} + \sum_{\ell=0}^{k-1} (h \, b_\ell) F_\ell$. -/
@[expose] def adamsBashforthStep {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (bLag : Fin k → ℝ) (h : ℝ) (yCurr : E) (fHist : Fin k → E) : E :=
  yCurr + ∑ ℓ : Fin k, (h * bLag ℓ) • fHist ℓ

/-- Definitional unfolding of `adamsBashforthStep`. -/
lemma adamsBashforthStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (bLag : Fin k → ℝ) (h : ℝ) (yCurr : E) (fHist : Fin k → E) :
    adamsBashforthStep bLag h yCurr fHist = yCurr + ∑ ℓ : Fin k, (h * bLag ℓ) • fHist ℓ := rfl

/-- Evaluation formula for `adamsBashforthStep`. -/
lemma adamsBashforthStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (bLag : Fin k → ℝ) (h : ℝ) (yCurr : E) (fHist : Fin k → E) :
    adamsBashforthStep bLag h yCurr fHist = yCurr + ∑ ℓ : Fin k, (h * bLag ℓ) • fHist ℓ := rfl

private lemma sum_adamsAlpha_castSucc_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (u : Fin k → E) :
    ∑ j : Fin k, adamsAlpha k (Fin.castSucc j) • u j = -u ⟨k - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
  · have hpred : Fin.castSucc (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := rfl
    rw [hpred, adamsAlpha_pred hk, neg_one_smul]
  · intro j _ hj
    have hjlt : (j : ℕ) + 1 < k := by
      have hne : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h)
      have := j.isLt; omega
    rw [adamsAlpha_of_lt_pred hjlt, zero_smul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact equivalence between the forward-indexed linear multistep equation for
`adamsBashforth k bLag` ($k \ge 1$) and the lag-indexed explicit recurrence
$y_{n+k} = y_{n+k-1} + \sum_{\ell=0}^{k-1} (h \, b_\ell) f(y_{n+k-1-\ell})$. -/
theorem adamsBashforth_step_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (bLag : Fin k → ℝ) (f : E → E) (ySeq : ℕ → E) (h : ℝ) (n : ℕ) :
    (∑ j : Fin (k + 1), (adamsBashforth k bLag).alpha j • ySeq (n + (j : ℕ)) =
      ∑ j : Fin (k + 1), (h * (adamsBashforth k bLag).beta j) • f (ySeq (n + (j : ℕ)))) ↔
    ySeq (n + k) = adamsBashforthStep bLag h (ySeq (n + k - 1))
      (fun ℓ ↦ f (ySeq (n + k - 1 - (ℓ : ℕ)))) := by
  rw [adamsBashforth_alpha, adamsBashforth_beta, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    adamsAlpha_last, Fin.val_last, one_smul, adamsBashforthBeta_last, mul_zero, zero_smul,
    add_zero]
  simp only [Fin.val_castSucc]
  rw [sum_adamsAlpha_castSucc_smul hk (fun j ↦ ySeq (n + (j : ℕ))),
    show n + (⟨k - 1, by omega⟩ : Fin k).val = n + k - 1 by dsimp; omega,
    neg_add_eq_sub]
  have hrhs := sum_adamsBashforthBeta_castSucc_apply
    (fun w m ↦ (h * w) • f (ySeq (n + m))) bLag
  rw [hrhs, adamsBashforthStep_apply, sub_eq_iff_eq_add']
  have hcongr : (∑ ℓ : Fin k, (h * bLag ℓ) • f (ySeq (n + (k - 1 - (ℓ : ℕ))))) =
      ∑ ℓ : Fin k, (h * bLag ℓ) • f (ySeq (n + k - 1 - (ℓ : ℕ))) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [show n + (k - 1 - (ℓ : ℕ)) = n + k - 1 - (ℓ : ℕ) by have := ℓ.isLt; omega]
  rw [hcongr]

/-- Unconditional unique step solvability of explicit $k$-step Adams–Bashforth methods ($k \ge 1$)
on any real vector space $E$, with no Lipschitz or step-size restriction. -/
theorem existsUnique_adamsBashforth_step_solution {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (bLag : Fin k → ℝ) (f : E → E) (h : ℝ) (yHist : Fin k → E) :
    ∃! yk : E,
      (adamsBashforth k bLag).alpha (Fin.last k) • yk +
        ∑ j : Fin k, (adamsBashforth k bLag).alpha (Fin.castSucc j) • yHist j =
      (h * (adamsBashforth k bLag).beta (Fin.last k)) • f yk +
        ∑ j : Fin k, (h * (adamsBashforth k bLag).beta (Fin.castSucc j)) • f (yHist j) := by
  let rhs : E := adamsBashforthStep bLag h (yHist ⟨k - 1, by omega⟩)
    (fun ℓ ↦ f (yHist (lagRevEquiv k ℓ)))
  have hR_sum : (∑ j : Fin k, (h * adamsBashforthBeta bLag (Fin.castSucc j)) • f (yHist j)) =
      ∑ ℓ : Fin k, (h * bLag ℓ) • f (yHist (lagRevEquiv k ℓ)) := by
    rw [← Equiv.sum_comp (lagRevEquiv k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adamsBashforthBeta_castSucc]
    have hj_eq : (⟨k - 1 - ((lagRevEquiv k j : Fin k) : ℕ), by
        have := (lagRevEquiv k j).isLt; omega⟩ : Fin k) = j :=
      (lagRevEquiv k).left_inv j
    rw [hj_eq]
  have heq_iff (yk : E) :
      ((adamsBashforth k bLag).alpha (Fin.last k) • yk +
        ∑ j : Fin k, (adamsBashforth k bLag).alpha (Fin.castSucc j) • yHist j =
      (h * (adamsBashforth k bLag).beta (Fin.last k)) • f yk +
        ∑ j : Fin k, (h * (adamsBashforth k bLag).beta (Fin.castSucc j)) • f (yHist j)) ↔
      yk = rhs := by
    rw [adamsBashforth_alpha, adamsAlpha_last, one_smul, sum_adamsAlpha_castSucc_smul hk yHist,
      ← sub_eq_add_neg, adamsBashforth_beta, adamsBashforthBeta_last, mul_zero, zero_smul,
      zero_add, hR_sum, sub_eq_iff_eq_add']
    rfl
  exact ⟨rhs, (heq_iff rhs).mpr rfl, fun yk hyk ↦ (heq_iff yk).mp hyk⟩

/-- Canonical $1$-step explicit Adams–Bashforth method $\mathrm{AB}1$ (Forward Euler,
$b = (1)$). -/
@[expose] def ab1 : LinearMultistep 1 := adamsBashforth 1 ![1]

/-- Definitional unfolding of `ab1`. -/
lemma ab1_def : ab1 = adamsBashforth 1 ![1] := rfl

/-- Canonical $2$-step explicit Adams–Bashforth method $\mathrm{AB}2$
($b = (\frac{3}{2}, -\frac{1}{2})$). -/
@[expose] noncomputable def ab2 : LinearMultistep 2 := adamsBashforth 2 ![3 / 2, -1 / 2]

/-- Definitional unfolding of `ab2`. -/
lemma ab2_def : ab2 = adamsBashforth 2 ![3 / 2, -1 / 2] := rfl

/-- Canonical $3$-step explicit Adams–Bashforth method $\mathrm{AB}3$
($b = (\frac{23}{12}, -\frac{16}{12}, \frac{5}{12})$). -/
@[expose] noncomputable def ab3 : LinearMultistep 3 :=
  adamsBashforth 3 ![23 / 12, -16 / 12, 5 / 12]

/-- Definitional unfolding of `ab3`. -/
lemma ab3_def : ab3 = adamsBashforth 3 ![23 / 12, -16 / 12, 5 / 12] := rfl

/-- Canonical $4$-step explicit Adams–Bashforth method $\mathrm{AB}4$
($b = (\frac{55}{24}, -\frac{59}{24}, \frac{37}{24}, -\frac{9}{24})$). -/
@[expose] noncomputable def ab4 : LinearMultistep 4 :=
  adamsBashforth 4 ![55 / 24, -59 / 24, 37 / 24, -9 / 24]

/-- Definitional unfolding of `ab4`. -/
lemma ab4_def : ab4 = adamsBashforth 4 ![55 / 24, -59 / 24, 37 / 24, -9 / 24] := rfl

/-- Canonical $1$-step implicit Adams–Moulton trapezoidal method $\mathrm{AM}2$
($\rho(\zeta) = \zeta - 1$, $\sigma(\zeta) = \frac{1}{2}\zeta + \frac{1}{2}$). -/
@[expose] noncomputable def am2 : LinearMultistep 1 := adamsMethod 1 ![1 / 2, 1 / 2]

/-- Definitional unfolding of `am2`. -/
lemma am2_def : am2 = adamsMethod 1 ![1 / 2, 1 / 2] := rfl

/-- $\mathrm{AB}1$ is normalized. -/
lemma isNormalized_ab1 : ab1.IsNormalized := isNormalized_adamsBashforth 1 _

/-- $\mathrm{AB}2$ is normalized. -/
lemma isNormalized_ab2 : ab2.IsNormalized := isNormalized_adamsBashforth 2 _

/-- $\mathrm{AB}3$ is normalized. -/
lemma isNormalized_ab3 : ab3.IsNormalized := isNormalized_adamsBashforth 3 _

/-- $\mathrm{AB}4$ is normalized. -/
lemma isNormalized_ab4 : ab4.IsNormalized := isNormalized_adamsBashforth 4 _

/-- $\mathrm{AM}2$ is normalized. -/
lemma isNormalized_am2 : am2.IsNormalized := isNormalized_adamsMethod 1 _

/-- $\mathrm{AB}1$ is explicit. -/
lemma isExplicit_ab1 : ab1.IsExplicit := isExplicit_adamsBashforth 1 _

/-- $\mathrm{AB}2$ is explicit. -/
lemma isExplicit_ab2 : ab2.IsExplicit := isExplicit_adamsBashforth 2 _

/-- $\mathrm{AB}3$ is explicit. -/
lemma isExplicit_ab3 : ab3.IsExplicit := isExplicit_adamsBashforth 3 _

/-- $\mathrm{AB}4$ is explicit. -/
lemma isExplicit_ab4 : ab4.IsExplicit := isExplicit_adamsBashforth 4 _

/-- $\mathrm{AM}2$ is implicit ($\beta_1 = \frac{1}{2} \ne 0$). -/
lemma not_isExplicit_am2 : ¬ am2.IsExplicit := by
  rw [isExplicit_iff, am2_def, adamsMethod_beta]; simp

end AdamsDefinitions

section CompanionAndZeroStability

/-- For $k \ge 1$, the first generating polynomial of any $k$-step Adams method is
$\rho_k^{\mathrm{Ad}}(\zeta) = \zeta^k - \zeta^{k-1}$. -/
theorem rhoPoly_adamsMethod {k : ℕ} (hk : 1 ≤ k) (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).rhoPoly = X ^ k - X ^ (k - 1) := by
  rw [rhoPoly_def, adamsMethod_alpha, Fin.sum_univ_castSucc, adamsAlpha_last, Fin.val_last, C_1,
    one_mul]
  simp only [Fin.val_castSucc]
  have hinit : (∑ j : Fin k, C (adamsAlpha k (Fin.castSucc j)) * X ^ (j : ℕ)) = -X ^ (k - 1) := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · have hpred : Fin.castSucc (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := rfl
      rw [hpred, adamsAlpha_pred hk]; simp
    · intro j _ hj
      have hjlt : (j : ℕ) + 1 < k := by
        have hne : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h)
        have := j.isLt; omega
      rw [adamsAlpha_of_lt_pred hjlt]; simp
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hinit]; ring

/-- For $k \ge 1$, the first generating polynomial of `adamsBashforth k bLag` is
$\zeta^k - \zeta^{k-1}$. -/
theorem rhoPoly_adamsBashforth {k : ℕ} (hk : 1 ≤ k) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).rhoPoly = X ^ k - X ^ (k - 1) :=
  rhoPoly_adamsMethod hk (adamsBashforthBeta bLag)

private lemma derivative_rhoPoly_adamsMethod_eval_one {k : ℕ} (hk : 1 ≤ k)
    (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).rhoPoly.derivative.eval 1 = 1 := by
  rw [rhoPoly_adamsMethod hk beta, derivative_sub]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · rw [derivative_X_pow, derivative_X_pow]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    rw [Nat.cast_sub hk]; ring

/-- Every $k$-step Adams generating polynomial ($k \ge 1$) satisfies the Dahlquist root condition
over $\mathbb{C}$. -/
theorem satisfiesDahlquistRootCondition_adamsMethod {k : ℕ} (hk : 1 ≤ k)
    (beta : Fin (k + 1) → ℝ) :
    SatisfiesDahlquistRootCondition (adamsMethod k beta).rhoPoly := by
  rw [satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  have hfact : aeval ζ (adamsMethod k beta).rhoPoly = ζ ^ (k - 1) * (ζ - 1) := by
    rw [rhoPoly_adamsMethod hk beta, map_sub, map_pow, map_pow, aeval_X,
      ← Nat.sub_add_cancel hk, pow_succ, Nat.add_sub_cancel]
    ring
  rw [hfact] at hζ
  rcases mul_eq_zero.mp hζ with hpow0 | hsub1
  · have hζ0 : ζ = 0 := eq_zero_of_pow_eq_zero hpow0
    subst hζ0; exact ⟨by simp, fun h1 ↦ by simp at h1⟩
  · rcases sub_eq_zero.mp hsub1 with rfl
    refine ⟨by simp, fun _ hd0 ↦ ?_⟩
    have h1 := derivative_rhoPoly_adamsMethod_eval_one hk beta
    rw [aeval_def, ← map_one (algebraMap ℝ ℂ), eval₂_hom, h1, map_one] at hd0
    exact one_ne_zero hd0

/-- Entrywise formula for the Frobenius companion matrix of a $k$-step Adams method:
$(C_{\rho_k^{\mathrm{Ad}}})_{rs} = \delta_{s, \min(r + 1, k - 1)}$. -/
theorem companionMatrix_adamsMethod_apply {k : ℕ} (beta : Fin (k + 1) → ℝ) (r s : Fin k) :
    (adamsMethod k beta).companionMatrix r s =
      if (s : ℕ) = min ((r : ℕ) + 1) (k - 1) then 1 else 0 := by
  rw [companionMatrix_apply, adamsMethod_alpha, adamsAlpha_def, Fin.val_castSucc]
  have hr_lt : (r : ℕ) < k := r.isLt
  have hs_lt : (s : ℕ) < k := s.isLt
  by_cases hr : (r : ℕ) + 1 < k
  · rw [ite_eq_left hr, show min ((r : ℕ) + 1) (k - 1) = (r : ℕ) + 1 by omega]
  · rw [ite_eq_right hr, show min ((r : ℕ) + 1) (k - 1) = k - 1 by omega,
      ite_eq_right (by omega : ¬ (s : ℕ) = k)]
    by_cases hs1 : (s : ℕ) + 1 = k
    · rw [ite_eq_left hs1, neg_neg, ite_eq_left (by omega : (s : ℕ) = k - 1)]
    · rw [ite_eq_right hs1, neg_zero, ite_eq_right (by omega : ¬ (s : ℕ) = k - 1)]

/-- Closed-form entrywise formula for all powers $C_{\rho_k^{\mathrm{Ad}}}^n$ ($n \in \mathbb{N}$):
$(C_{\rho_k^{\mathrm{Ad}}}^n)_{rs} = \delta_{s, \min(r + n, k - 1)}$. -/
theorem companionMatrix_pow_adamsMethod_apply {k : ℕ} (beta : Fin (k + 1) → ℝ)
    (n : ℕ) (r s : Fin k) :
    ((adamsMethod k beta).companionMatrix ^ n) r s =
      if (s : ℕ) = min ((r : ℕ) + n) (k - 1) then 1 else 0 := by
  induction n generalizing r s with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.add_zero,
      show min (r : ℕ) (k - 1) = (r : ℕ) by have := r.isLt; omega]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, show (s : ℕ) ≠ (r : ℕ) from fun h ↦ hrs (Fin.ext h.symm)]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    let t0 : Fin k := ⟨min ((r : ℕ) + m) (k - 1), by have := r.isLt; omega⟩
    rw [Finset.sum_eq_single t0]
    · rw [ih r t0, companionMatrix_adamsMethod_apply]
      simp only [t0, ite_true, one_mul]
      congr 2; omega
    · intro t _ ht
      rw [ih r t, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) ht, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ t0))

/-- Companion-power stabilization (idempotence from index $k - 1$ onward): for every $m \ge k - 1$,
$C_{\rho_k^{\mathrm{Ad}}}^{m+1} = C_{\rho_k^{\mathrm{Ad}}}^m$. -/
theorem companionMatrix_pow_succ_adamsMethod_of_ge {k : ℕ} (beta : Fin (k + 1) → ℝ)
    {m : ℕ} (hm : k - 1 ≤ m) :
    (adamsMethod k beta).companionMatrix ^ (m + 1) = (adamsMethod k beta).companionMatrix ^ m := by
  ext r s
  rw [companionMatrix_pow_adamsMethod_apply, companionMatrix_pow_adamsMethod_apply]
  congr 2; omega

/-- Every power of the companion matrix of a $k$-step Adams method ($k \ge 1$) has exact row-sum
norm $\|C_{\rho_k^{\mathrm{Ad}}}^n\|_\infty = 1$. -/
theorem matrixInfNorm_companionMatrix_pow_adamsMethod {k : ℕ} (hk : 1 ≤ k)
    (beta : Fin (k + 1) → ℝ) (n : ℕ) :
    matrixInfNorm ((adamsMethod k beta).companionMatrix ^ n) = 1 := by
  have hrow : ∀ r : Fin k, ∑ s : Fin k, |((adamsMethod k beta).companionMatrix ^ n) r s| = 1 := by
    intro r
    let s0 : Fin k := ⟨min ((r : ℕ) + n) (k - 1), by omega⟩
    rw [Finset.sum_eq_single s0]
    · rw [companionMatrix_pow_adamsMethod_apply]; simp [s0]
    · intro s _ hs
      rw [companionMatrix_pow_adamsMethod_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hs, abs_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ s0))
  exact le_antisymm
    ((matrixInfNorm_le_iff zero_le_one).mpr fun r ↦ (hrow r).le)
    ((hrow ⟨0, hk⟩).symm.trans_le (row_sum_le_matrixInfNorm _ ⟨0, hk⟩))

/-- Universal zero-stability of $k$-step Adams methods ($k \ge 1$) with stability constant
$K = 1$. -/
theorem isZeroStable_adamsMethod {k : ℕ} (hk : 1 ≤ k) (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).IsZeroStable := by
  rw [isZeroStable_iff]
  exact ⟨1, le_rfl, fun n ↦ (matrixInfNorm_companionMatrix_pow_adamsMethod hk beta n).le⟩

/-- Universal zero-stability of explicit $k$-step Adams–Bashforth methods ($k \ge 1$). -/
theorem isZeroStable_adamsBashforth {k : ℕ} (hk : 1 ≤ k) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).IsZeroStable :=
  isZeroStable_adamsMethod hk (adamsBashforthBeta bLag)

end CompanionAndZeroStability

section OrdersAndUniqueness

/-- Every $k$-step Adams method ($k \ge 1$) satisfies $C_0 = 0$. -/
theorem errorConstant_zero_adamsMethod {k : ℕ} (hk : 1 ≤ k) (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).errorConstant 0 = 0 := by
  rw [errorConstant_zero_eq_eval_one, rhoPoly_adamsMethod hk beta]; simp

/-- Every $k$-step Adams method ($k \ge 1$) has $C_1 = 1 - \sum_{j=0}^k \beta_j$. -/
theorem errorConstant_one_adamsMethod {k : ℕ} (hk : 1 ≤ k) (beta : Fin (k + 1) → ℝ) :
    (adamsMethod k beta).errorConstant 1 = 1 - ∑ j : Fin (k + 1), beta j := by
  rw [errorConstant_one_eq_deriv_sub_eval_one, derivative_rhoPoly_adamsMethod_eval_one hk beta,
    sigmaPoly_def, adamsMethod_beta, eval_finsetSum]
  simp

/-- Every explicit $k$-step Adams–Bashforth method ($k \ge 1$) satisfies $C_0 = 0$. -/
theorem errorConstant_zero_adamsBashforth {k : ℕ} (hk : 1 ≤ k) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).errorConstant 0 = 0 :=
  errorConstant_zero_adamsMethod hk (adamsBashforthBeta bLag)

/-- Every explicit $k$-step Adams–Bashforth method ($k \ge 1$) has first error constant
$C_1 = 1 - \sum_{\ell=0}^{k-1} b_\ell$. -/
theorem errorConstant_one_adamsBashforth {k : ℕ} (hk : 1 ≤ k) (bLag : Fin k → ℝ) :
    (adamsBashforth k bLag).errorConstant 1 = 1 - ∑ ℓ : Fin k, bLag ℓ := by
  rw [adamsBashforth_def, errorConstant_one_adamsMethod hk, Fin.sum_univ_castSucc,
    adamsBashforthBeta_last, add_zero]
  congr 1
  exact sum_adamsBashforthBeta_castSucc_apply (fun w _ ↦ w) bLag

/-- Consistency characterization for explicit $k$-step Adams–Bashforth methods ($k \ge 1$):
`adamsBashforth k bLag` is consistent iff $\sum_{\ell=0}^{k-1} b_\ell = 1$. -/
theorem isConsistent_adamsBashforth_iff {k : ℕ} (hk : 1 ≤ k) {bLag : Fin k → ℝ} :
    (adamsBashforth k bLag).IsConsistent ↔ ∑ ℓ : Fin k, bLag ℓ = 1 := by
  rw [isConsistent_def, errorConstant_zero_adamsBashforth hk, errorConstant_one_adamsBashforth hk]
  refine ⟨fun ⟨_, h1⟩ ↦ by linarith, fun h ↦ ⟨rfl, by linarith⟩⟩

/-- Dahlquist convergence characterization for explicit $k$-step Adams–Bashforth methods
($k \ge 1$): convergence on constant complex scalar ODEs holds iff
$\sum_{\ell=0}^{k-1} b_\ell = 1$. -/
theorem isConvergentOnConstantComplexODEs_adamsBashforth_iff {k : ℕ} (hk : 1 ≤ k)
    {bLag : Fin k → ℝ} :
    (adamsBashforth k bLag).IsConvergentOnConstantComplexODEs ↔ ∑ ℓ : Fin k, bLag ℓ = 1 := by
  rw [isConvergentOnConstantComplexODEs_iff_isZeroStable_and_isConsistent hk
      (isNormalized_adamsBashforth k bLag),
    and_iff_right (isZeroStable_adamsBashforth hk bLag), isConsistent_adamsBashforth_iff hk]

private lemma not_isConsistentOfOrder_of_errorConstant_ne_zero {k p q : ℕ} {M : LinearMultistep k}
    (hqp : q ≤ p) (hne : M.errorConstant q ≠ 0) : ¬ M.IsConsistentOfOrder p :=
  fun h ↦ hne (isConsistentOfOrder_iff.mp h q hqp)

private lemma isConsistent_of_isConsistentOfOrder {k p : ℕ} {M : LinearMultistep k}
    (hp : 1 ≤ p) (h : M.IsConsistentOfOrder p) : M.IsConsistent := by
  rw [isConsistent_def]
  exact ⟨isConsistentOfOrder_iff.mp h 0 (Nat.zero_le p), isConsistentOfOrder_iff.mp h 1 hp⟩

/-- $\mathrm{AB}1$ is consistent of order $1$. -/
theorem isConsistentOfOrder_ab1 : ab1.IsConsistentOfOrder 1 := by
  rw [isConsistentOfOrder_iff]; intro q hq
  interval_cases q <;>
    simp [ab1, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_two,
      Nat.factorial]

/-- $\mathrm{AB}1$ has second error constant $C_2(\mathrm{AB}1) = \frac{1}{2}$. -/
theorem errorConstant_ab1_two : ab1.errorConstant 2 = 1 / 2 := by
  simp [ab1, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_two,
    Nat.factorial]

/-- $\mathrm{AB}1$ is not consistent of order $2$. -/
theorem not_isConsistentOfOrder_ab1_two : ¬ ab1.IsConsistentOfOrder 2 :=
  not_isConsistentOfOrder_of_errorConstant_ne_zero le_rfl (by rw [errorConstant_ab1_two]; norm_num)

/-- $\mathrm{AB}2$ is consistent of order $2$. -/
theorem isConsistentOfOrder_ab2 : ab2.IsConsistentOfOrder 2 := by
  rw [isConsistentOfOrder_iff]; intro q hq
  interval_cases q <;>
    simp [ab2, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_three,
      Nat.factorial] <;> norm_num

/-- $\mathrm{AB}2$ has third error constant $C_3(\mathrm{AB}2) = \frac{5}{12}$. -/
theorem errorConstant_ab2_three : ab2.errorConstant 3 = 5 / 12 := by
  simp [ab2, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_three,
    Nat.factorial]
  norm_num

/-- $\mathrm{AB}2$ is not consistent of order $3$. -/
theorem not_isConsistentOfOrder_ab2_three : ¬ ab2.IsConsistentOfOrder 3 :=
  not_isConsistentOfOrder_of_errorConstant_ne_zero le_rfl
    (by rw [errorConstant_ab2_three]; norm_num)

private lemma errorConstant_two_adamsBashforth_two (bLag : Fin 2 → ℝ) :
    (adamsBashforth 2 bLag).errorConstant 2 = 3 / 2 - bLag 0 := by
  rw [errorConstant_succ, Fin.sum_univ_three]
  simp [adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Nat.factorial]
  ring

/-- Uniqueness of $\mathrm{AB}2$: a $2$-step explicit Adams–Bashforth method is consistent of order
at least $2$ if and only if its lag weights satisfy $b_0 = \frac{3}{2}$ and $b_1 = -\frac{1}{2}$. -/
theorem isConsistentOfOrder_two_adamsBashforth_two_iff {bLag : Fin 2 → ℝ} :
    (adamsBashforth 2 bLag).IsConsistentOfOrder 2 ↔ bLag 0 = 3 / 2 ∧ bLag 1 = -1 / 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hC1 : (adamsBashforth 2 bLag).errorConstant 1 = 0 :=
      isConsistentOfOrder_iff.mp h 1 (by decide)
    have hC2 : (adamsBashforth 2 bLag).errorConstant 2 = 0 :=
      isConsistentOfOrder_iff.mp h 2 le_rfl
    rw [errorConstant_one_adamsBashforth (by decide) bLag, Fin.sum_univ_two] at hC1
    rw [errorConstant_two_adamsBashforth_two] at hC2
    constructor <;> linarith
  · have hb : bLag = ![3 / 2, -1 / 2] := by
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hb, ← ab2_def]
    exact isConsistentOfOrder_ab2

/-- $\mathrm{AB}3$ is consistent of order $3$. -/
theorem isConsistentOfOrder_ab3 : ab3.IsConsistentOfOrder 3 := by
  rw [isConsistentOfOrder_iff]; intro q hq
  interval_cases q <;>
    simp [ab3, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_four,
      Nat.factorial] <;> norm_num

/-- $\mathrm{AB}3$ has fourth error constant $C_4(\mathrm{AB}3) = \frac{3}{8}$. -/
theorem errorConstant_ab3_four : ab3.errorConstant 4 = 3 / 8 := by
  simp [ab3, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_four,
    Nat.factorial]
  norm_num

/-- $\mathrm{AB}3$ is not consistent of order $4$. -/
theorem not_isConsistentOfOrder_ab3_four : ¬ ab3.IsConsistentOfOrder 4 :=
  not_isConsistentOfOrder_of_errorConstant_ne_zero le_rfl
    (by rw [errorConstant_ab3_four]; norm_num)

/-- $\mathrm{AB}4$ is consistent of order $4$. -/
theorem isConsistentOfOrder_ab4 : ab4.IsConsistentOfOrder 4 := by
  rw [isConsistentOfOrder_iff]; intro q hq
  interval_cases q <;>
    simp [ab4, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_five,
      Nat.factorial] <;> norm_num

/-- $\mathrm{AB}4$ has fifth error constant $C_5(\mathrm{AB}4) = \frac{251}{720}$. -/
theorem errorConstant_ab4_five : ab4.errorConstant 5 = 251 / 720 := by
  simp [ab4, adamsBashforth, adamsMethod, adamsAlpha, adamsBashforthBeta, Fin.sum_univ_five,
    Nat.factorial]
  norm_num

/-- $\mathrm{AB}4$ is not consistent of order $5$. -/
theorem not_isConsistentOfOrder_ab4_five : ¬ ab4.IsConsistentOfOrder 5 :=
  not_isConsistentOfOrder_of_errorConstant_ne_zero le_rfl
    (by rw [errorConstant_ab4_five]; norm_num)

/-- Implicit trapezoidal method $\mathrm{AM}2$ is consistent of order $2$. -/
theorem isConsistentOfOrder_am2 : am2.IsConsistentOfOrder 2 := by
  rw [isConsistentOfOrder_iff]; intro q hq
  interval_cases q <;>
    simp [am2, adamsMethod, adamsAlpha, Fin.sum_univ_two, Nat.factorial]; norm_num

/-- Implicit trapezoidal method $\mathrm{AM}2$ has third error constant
$C_3(\mathrm{AM}2) = -\frac{1}{12}$. -/
theorem errorConstant_am2_three : am2.errorConstant 3 = -1 / 12 := by
  simp [am2, adamsMethod, adamsAlpha, Fin.sum_univ_two, Nat.factorial]
  norm_num

/-- Implicit trapezoidal method $\mathrm{AM}2$ is not consistent of order $3$. -/
theorem not_isConsistentOfOrder_am2_three : ¬ am2.IsConsistentOfOrder 3 :=
  not_isConsistentOfOrder_of_errorConstant_ne_zero le_rfl
    (by rw [errorConstant_am2_three]; norm_num)

end OrdersAndUniqueness

section StabilitySeparation

private lemma eval_stabilityPoly_am2 (q ζ : ℂ) :
    (am2.stabilityPoly q).eval ζ = (ζ - 1) - q * ((1 / 2 : ℂ) * ζ + 1 / 2) := by
  rw [eval_stabilityPoly, am2_def, rhoPoly_adamsMethod le_rfl, sigmaPoly_def, adamsMethod_beta,
    Fin.sum_univ_two]
  simp only [pow_one, Nat.sub_self, pow_zero, map_sub, map_one, aeval_X, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one,
    map_add, map_mul, aeval_C, mul_one, Complex.real_smul, Algebra.algebraMap_eq_smul_one]
  push_cast; ring

/-- The $1$-step implicit Adams–Moulton trapezoidal method $\mathrm{AM}2$ is multistep
$A$-stable. -/
theorem isMultistepAStable_am2 : am2.IsMultistepAStable := by
  rw [isMultistepAStable_iff]
  intro q hq
  have hden_ne : (1 : ℂ) - q * (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    simp at hre; linarith
  refine ⟨fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [am2_def, adamsMethod_alpha, adamsAlpha_last, adamsMethod_beta] at h0
    exact hden_ne (by simpa using h0)
  · rw [eval_stabilityPoly_am2] at hζ
    have hlin : (1 - q * (1 / 2 : ℂ)) * ζ = 1 + q * (1 / 2 : ℂ) := by
      linear_combination hζ
    have hnorm_eq : ‖(1 : ℂ) - q * (1 / 2 : ℂ)‖ * ‖ζ‖ = ‖(1 : ℂ) + q * (1 / 2 : ℂ)‖ := by
      rw [← norm_mul, hlin]
    have hsq_lt : ‖(1 : ℂ) + q * (1 / 2 : ℂ)‖ ^ 2 < ‖(1 : ℂ) - q * (1 / 2 : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
      norm_num; nlinarith [hq]
    have hlt : ‖(1 : ℂ) + q * (1 / 2 : ℂ)‖ < ‖(1 : ℂ) - q * (1 / 2 : ℂ)‖ := by
      nlinarith [norm_nonneg ((1 : ℂ) + q * (1 / 2 : ℂ)),
        norm_nonneg ((1 : ℂ) - q * (1 / 2 : ℂ))]
    have hden_pos : 0 < ‖(1 : ℂ) - q * (1 / 2 : ℂ)‖ := norm_pos_iff.mpr hden_ne
    nlinarith

private lemma norm_eval_one_le_two_pow_of_roots_lt_one :
    ∀ (d : ℕ) (P : ℂ[X]), P.Monic → P.natDegree = d →
      (∀ ζ : ℂ, P.eval ζ = 0 → ‖ζ‖ < 1) → ‖P.eval 1‖ ≤ (2 : ℝ) ^ d
  | 0, P, hPmon, hPdeg, _ => by
    rw [eq_one_of_monic_natDegree_zero hPmon hPdeg]; simp
  | d + 1, P, hPmon, hPdeg, hroots => by
    obtain ⟨ζ, hζroot⟩ := Complex.exists_root (f := P)
      (by rw [degree_eq_natDegree hPmon.ne_zero, hPdeg]; exact_mod_cast Nat.succ_pos d)
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hζroot
    have hlin_mon : (X - C ζ).Monic := monic_X_sub_C ζ
    have hQmon : Q.Monic := hlin_mon.of_mul_monic_left (hPQ ▸ hPmon)
    have hQdeg : Q.natDegree = d := by
      have h1 := congr_arg natDegree hPQ
      rw [hPdeg, hlin_mon.natDegree_mul hQmon, natDegree_X_sub_C] at h1; omega
    have hQ_bound : ‖Q.eval 1‖ ≤ (2 : ℝ) ^ d :=
      norm_eval_one_le_two_pow_of_roots_lt_one d Q hQmon hQdeg fun ξ hξ ↦
        hroots ξ (by rw [hPQ, eval_mul, hξ, mul_zero])
    have hζlt : ‖ζ‖ < 1 := hroots ζ hζroot
    have h1ζ : ‖(1 : ℂ) - ζ‖ ≤ 2 :=
      (norm_sub_le 1 ζ).trans (by rw [norm_one]; linarith)
    rw [hPQ, eval_mul, eval_sub, eval_X, eval_C, norm_mul, pow_succ']
    exact mul_le_mul h1ζ hQ_bound (norm_nonneg _) (by positivity)

private lemma monic_and_natDegree_stabilityPoly_of_isNormalized_of_isExplicit {k : ℕ}
    {M : LinearMultistep k} (hnorm : M.IsNormalized) (hexp : M.IsExplicit) (q : ℂ) :
    (M.stabilityPoly q).Monic ∧ (M.stabilityPoly q).natDegree = k := by
  have hρk : M.rhoPoly.coeff k = 1 :=
    M.coeff_rhoPoly (Fin.last k) |>.trans (isNormalized_iff.mp hnorm)
  have hσk : M.sigmaPoly.coeff k = 0 :=
    M.coeff_sigmaPoly (Fin.last k) |>.trans (isExplicit_iff.mp hexp)
  have hck : (M.stabilityPoly q).coeff k = 1 := by
    rw [stabilityPoly_def, coeff_sub, coeff_map, hρk, coeff_C_mul, coeff_map, hσk, map_one,
      map_zero, mul_zero, sub_zero]
  have hcgt : ∀ m : ℕ, k < m → (M.stabilityPoly q).coeff m = 0 := fun m hm ↦ by
    have hσ0 : M.sigmaPoly.coeff m = 0 := by
      rw [sigmaPoly_def, Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [coeff_C_mul, coeff_X_pow, show m ≠ (j : ℕ) by have := j.isLt; omega]
    rw [stabilityPoly_def, coeff_sub, coeff_map, M.coeff_rhoPoly_of_gt hm, coeff_C_mul,
      coeff_map, hσ0, map_zero, mul_zero, sub_zero]
  have hdeg : (M.stabilityPoly q).natDegree = k :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ hcgt _ hm)
      (le_natDegree_of_ne_zero (hck.symm ▸ one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hck], hdeg⟩

/-- No consistent explicit $k$-step Adams–Bashforth method ($k \ge 1$) is multistep $A$-stable. -/
theorem not_isMultistepAStable_adamsBashforth {k : ℕ} (hk : 1 ≤ k) {bLag : Fin k → ℝ}
    (hcons : (adamsBashforth k bLag).IsConsistent) :
    ¬ (adamsBashforth k bLag).IsMultistepAStable := by
  intro hast
  let q : ℂ := -(((2 : ℝ) ^ k + 1 : ℝ) : ℂ)
  have hq_re : q.re < 0 := by
    simp only [q, Complex.neg_re, Complex.ofReal_re]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_stabilityPoly_of_isNormalized_of_isExplicit
    (isNormalized_adamsBashforth k bLag) (isExplicit_adamsBashforth k bLag) q
  have hroots := (isMultistepAStable_iff.mp hast q hq_re).2
  have hle := norm_eval_one_le_two_pow_of_roots_lt_one k
    ((adamsBashforth k bLag).stabilityPoly q) hmon hdeg hroots
  obtain ⟨hrho1, hsig1⟩ := isConsistent_iff.mp hcons
  have hderiv1 : (adamsBashforth k bLag).rhoPoly.derivative.eval 1 = 1 :=
    derivative_rhoPoly_adamsMethod_eval_one hk (adamsBashforthBeta bLag)
  rw [hderiv1] at hsig1
  have heval1 : ((adamsBashforth k bLag).stabilityPoly q).eval 1 = ((2 : ℝ) ^ k + 1 : ℂ) := by
    rw [eval_stabilityPoly]
    have ha_rho : aeval (1 : ℂ) (adamsBashforth k bLag).rhoPoly = 0 := by
      simpa [aeval_def, eval_map] using congr_arg (algebraMap ℝ ℂ) hrho1
    have ha_sig : aeval (1 : ℂ) (adamsBashforth k bLag).sigmaPoly = 1 := by
      simpa [aeval_def, eval_map] using congr_arg (algebraMap ℝ ℂ) hsig1.symm
    rw [ha_rho, ha_sig]; simp [q]
  have hnorm_eval1 : ‖((adamsBashforth k bLag).stabilityPoly q).eval 1‖ = (2 : ℝ) ^ k + 1 := by
    rw [heval1, show ((2 : ℝ) ^ k + 1 : ℂ) = (((2 : ℝ) ^ k + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [hk]

/-- $\mathrm{AB}1$ fails multistep $A$-stability. -/
theorem not_isMultistepAStable_ab1 : ¬ ab1.IsMultistepAStable :=
  not_isMultistepAStable_adamsBashforth le_rfl
    (isConsistent_of_isConsistentOfOrder le_rfl isConsistentOfOrder_ab1)

/-- $\mathrm{AB}2$ fails multistep $A$-stability. -/
theorem not_isMultistepAStable_ab2 : ¬ ab2.IsMultistepAStable :=
  not_isMultistepAStable_adamsBashforth (by decide)
    (isConsistent_of_isConsistentOfOrder (by decide) isConsistentOfOrder_ab2)

/-- $\mathrm{AB}3$ fails multistep $A$-stability. -/
theorem not_isMultistepAStable_ab3 : ¬ ab3.IsMultistepAStable :=
  not_isMultistepAStable_adamsBashforth (by decide)
    (isConsistent_of_isConsistentOfOrder (by decide) isConsistentOfOrder_ab3)

/-- $\mathrm{AB}4$ fails multistep $A$-stability. -/
theorem not_isMultistepAStable_ab4 : ¬ ab4.IsMultistepAStable :=
  not_isMultistepAStable_adamsBashforth (by decide)
    (isConsistent_of_isConsistentOfOrder (by decide) isConsistentOfOrder_ab4)

private lemma eval_stabilityPoly_ab2_real (q ζ : ℝ) :
    (ab2.stabilityPoly (q : ℂ)).eval (ζ : ℂ) =
      ((ζ ^ 2 - ζ - q * ((-1 / 2 : ℝ) + (3 / 2 : ℝ) * ζ) : ℝ) : ℂ) := by
  rw [eval_stabilityPoly, ab2_def, rhoPoly_adamsBashforth (by decide), sigmaPoly_def,
    adamsBashforth_beta, Fin.sum_univ_three]
  simp [adamsBashforthBeta, Complex.real_smul, Algebra.algebraMap_eq_smul_one]

/-- Sharp real-axis instability of $\mathrm{AB}2$ beyond $q = -1$: for every real $q < -1$,
$\pi_{\mathrm{AB}2}(\zeta; q) = 0$ admits a real root $\zeta_* < -1$ (so $|\zeta_*| > 1$). -/
theorem exists_real_instability_ab2 {q : ℝ} (hq : q < -1) :
    ∃ ζ : ℝ, ζ < -1 ∧ (ab2.stabilityPoly (q : ℂ)).eval (ζ : ℂ) = 0 := by
  let disc : ℝ := (1 + (3 / 2 : ℝ) * q) ^ 2 - 2 * q
  have hdisc_pos : 0 < disc := by
    have hsq : 0 ≤ ((3 / 2 : ℝ) * q + 1 / 3) ^ 2 := sq_nonneg _
    dsimp [disc]; nlinarith
  let s : ℝ := Real.sqrt disc
  have hs_sq : s ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  let ζ : ℝ := (1 + (3 / 2 : ℝ) * q - s) / 2
  have hζ_lt : ζ < -1 := by
    have hdiff : (3 + (3 / 2 : ℝ) * q) ^ 2 < s ^ 2 := by
      rw [hs_sq]; dsimp [disc]; nlinarith
    have hlt_s : 3 + (3 / 2 : ℝ) * q < s := by
      by_cases hnonpos : 3 + (3 / 2 : ℝ) * q ≤ 0
      · linarith
      · nlinarith
    dsimp [ζ]; linarith
  have hreal_root : ζ ^ 2 - ζ - q * ((-1 / 2 : ℝ) + (3 / 2 : ℝ) * ζ) = 0 := by
    rw [show ζ ^ 2 - ζ - q * ((-1 / 2 : ℝ) + (3 / 2 : ℝ) * ζ) = (s ^ 2 - disc) / 4 by
      dsimp [ζ, disc]; ring, hs_sq, sub_self, zero_div]
  refine ⟨ζ, hζ_lt, ?_⟩
  rw [eval_stabilityPoly_ab2_real, hreal_root, Complex.ofReal_zero]

end StabilitySeparation

section GlobalConvergenceAndWitnesses

/-- Local Taylor truncation factor for `adamsBashforth k bLag` at smoothness order $p$:
$\sum_{j=0}^k \bigl(\frac{j^{p+1}}{(p+1)!} |\alpha_j^{\mathrm{Ad}}| +
\frac{j^p}{p!} |\beta_j|\bigr)$. -/
@[expose] noncomputable def adamsBashforthDefectFactor {k : ℕ} (bLag : Fin k → ℝ) (p : ℕ) : ℝ :=
  ∑ j : Fin (k + 1),
    ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |(adamsBashforth k bLag).alpha j| +
      (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |(adamsBashforth k bLag).beta j|)

/-- Definitional unfolding of `adamsBashforthDefectFactor`. -/
lemma adamsBashforthDefectFactor_def {k : ℕ} (bLag : Fin k → ℝ) (p : ℕ) :
    adamsBashforthDefectFactor bLag p =
      ∑ j : Fin (k + 1),
        ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |(adamsBashforth k bLag).alpha j| +
          (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |(adamsBashforth k bLag).beta j|) := rfl

/-- Closed-form lag-indexed expression for `adamsBashforthDefectFactor` when $k \ge 1$. -/
theorem adamsBashforthDefectFactor_eq {k : ℕ} (hk : 1 ≤ k) (bLag : Fin k → ℝ) (p : ℕ) :
    adamsBashforthDefectFactor bLag p =
      (((k : ℝ) ^ (p + 1) + ((k - 1 : ℕ) : ℝ) ^ (p + 1)) / ((p + 1).factorial : ℝ)) +
        ∑ ℓ : Fin k, (((k - 1 - (ℓ : ℕ) : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |bLag ℓ| := by
  rw [adamsBashforthDefectFactor_def, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc, adamsBashforth_alpha, adamsAlpha_last, Fin.val_last, abs_one,
      mul_one]
    simp only [Fin.val_castSucc]
    have hinit : (∑ j : Fin k,
          (((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) *
            |adamsAlpha k (Fin.castSucc j)|) =
        ((k - 1 : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · have hpred : Fin.castSucc (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := rfl
        rw [hpred, adamsAlpha_pred hk, abs_neg, abs_one, mul_one]
      · intro j _ hj
        have hjlt : (j : ℕ) + 1 < k := by
          have hne : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h)
          have := j.isLt; omega
        rw [adamsAlpha_of_lt_pred hjlt, abs_zero, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hinit]; ring
  · rw [Fin.sum_univ_castSucc, adamsBashforth_beta, adamsBashforthBeta_last, abs_zero, mul_zero,
      add_zero]
    simp only [Fin.val_castSucc]
    exact sum_adamsBashforthBeta_castSucc_apply
      (fun w m ↦ ((m : ℝ) ^ p / (p.factorial : ℝ)) * |w|) bLag

/-- Unconditional global $O(h^p)$ Banach-space error bound for explicit $k$-step Adams–Bashforth
methods ($k \ge 1$, $p \ge 1$): since $\beta_k = 0$ and $\|C_{\rho_k^{\mathrm{Ad}}}^m\|_\infty = 1$,
every step size $h > 0$ satisfies Dahlquist's stability condition with $K = 1$ and no upper
restriction on $h L$. -/
theorem adamsBashforth_global_error_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {k p N : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) {bLag : Fin k → ℝ}
    (hcons : (adamsBashforth k bLag).IsConsistentOfOrder p)
    {f : E → E} {L : NNReal} (hf : LipschitzWith L f)
    {y : ℝ → E} (hy : ContDiff ℝ (p + 1 : ℕ) y)
    {ySeq : ℕ → E} {h M_bound : ℝ} (hh : 0 < h)
    (hy_ode : ∀ s ∈ Set.Icc 0 (((N + k - 1 : ℕ) : ℝ) * h), deriv y s = f (y s))
    (hy_bound : ∀ s ∈ Set.Icc 0 (((N + k - 1 : ℕ) : ℝ) * h),
      ‖iteratedDeriv (p + 1) y s‖ ≤ M_bound)
    (hsol : ∀ n < N, ySeq (n + k) = adamsBashforthStep bLag h (ySeq (n + k - 1))
      (fun ℓ ↦ f (ySeq (n + k - 1 - (ℓ : ℕ))))) :
    let B : ℝ := ∑ ℓ : Fin k, |bLag ℓ|
    let Λ_star : ℝ := 2 * B * (L : ℝ)
    let C_loc : ℝ := M_bound * adamsBashforthDefectFactor bLag p
    ∀ n ≤ N, ∀ r : Fin k,
      ‖ySeq (n + (r : ℕ)) - y (((n + (r : ℕ) : ℕ) : ℝ) * h)‖ ≤
        Real.exp (Λ_star * (n : ℝ) * h) *
            ‖fun j : Fin k ↦ ySeq (j : ℕ) - y ((j : ℝ) * h)‖ +
          2 * C_loc * h ^ p * gronwallEnvelope Λ_star ((n : ℝ) * h) := by
  intro B Λ_star C_loc
  have hM0 : 0 ≤ M_bound :=
    (norm_nonneg _).trans (hy_bound 0 ⟨le_rfl, by positivity⟩)
  have hfac0 : 0 ≤ adamsBashforthDefectFactor bLag p := by
    rw [adamsBashforthDefectFactor_def]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCloc0 : 0 ≤ C_loc := mul_nonneg hM0 hfac0
  have hK : ∀ m : ℕ, matrixInfNorm ((adamsBashforth k bLag).companionMatrix ^ m) ≤ 1 := fun m ↦
    (matrixInfNorm_companionMatrix_pow_adamsMethod hk (adamsBashforthBeta bLag) m).le
  have hstep : (1 : ℝ) * h * |(adamsBashforth k bLag).beta (Fin.last k)| * (L : ℝ) ≤ 1 / 2 := by
    rw [adamsBashforth_beta, adamsBashforthBeta_last, abs_zero]; norm_num
  have hsol_ms : ∀ n < N,
      ∑ j : Fin (k + 1), (adamsBashforth k bLag).alpha j • ySeq (n + (j : ℕ)) =
        ∑ j : Fin (k + 1), (h * (adamsBashforth k bLag).beta j) • f (ySeq (n + (j : ℕ))) :=
    fun n hn ↦ (adamsBashforth_step_eq_iff hk bLag f ySeq h n).mpr (hsol n hn)
  have hdef : ∀ n < N,
      ‖(adamsBashforth k bLag).multistepDefect y (f ∘ y) ((n : ℝ) * h) h‖ ≤
        C_loc * h ^ (p + 1) := by
    intro n hn
    have hsub : Set.Icc ((n : ℝ) * h) ((n : ℝ) * h + (k : ℝ) * h) ⊆
        Set.Icc 0 (((N + k - 1 : ℕ) : ℝ) * h) := by
      intro s hs
      have hnk : (n : ℝ) + (k : ℝ) ≤ ((N + k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + k ≤ N + k - 1)
      exact ⟨le_trans (by positivity) hs.1,
        hs.2.trans (by nlinarith [mul_le_mul_of_nonneg_right hnk hh.le])⟩
    have hdef_eq : (adamsBashforth k bLag).multistepDefect y (f ∘ y) ((n : ℝ) * h) h =
        (adamsBashforth k bLag).multistepDefect y (deriv y) ((n : ℝ) * h) h := by
      rw [multistepDefect_apply, multistepDefect_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_mem : (n : ℝ) * h + (j : ℝ) * h ∈
          Set.Icc ((n : ℝ) * h) ((n : ℝ) * h + (k : ℝ) * h) := by
        have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
        exact ⟨le_add_of_nonneg_right (by positivity),
          by linarith [mul_le_mul_of_nonneg_right hj_le hh.le]⟩
      rw [Function.comp_apply, hy_ode _ (hsub hj_mem)]
    rw [hdef_eq]
    have hbd := norm_multistepDefect_le_of_isConsistentOfOrder (adamsBashforth k bLag) hp hcons
      hy hh.le fun s hs ↦ hy_bound s (hsub hs)
    exact hbd.trans_eq (by rw [mul_right_comm M_bound, ← adamsBashforthDefectFactor_def])
  have hB_eq : (∑ j : Fin k, |(adamsBashforth k bLag).beta (Fin.castSucc j)|) = B := by
    rw [adamsBashforth_beta]
    exact sum_adamsBashforthBeta_castSucc_apply (fun w _ ↦ |w|) bLag
  have hmain := global_error_bound_of_isZeroStable hk (isNormalized_adamsBashforth k bLag) le_rfl
    hK hf hh hstep hCloc0 hsol_ms hdef
  intro n hn r
  have hr := hmain n hn r
  rwa [hB_eq, adamsBashforth_beta, adamsBashforthBeta_last, abs_zero, add_zero, one_mul,
    mul_one] at hr

/-- Non-vacuity witness on any nontrivial real vector space: `adamsBashforthStep` advances a
constant nonzero history to a state strictly distinct from the current state. -/
theorem exists_adamsBashforthStep_ne_self (E : Type*) [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ∃ (yCurr : E) (fHist : Fin 2 → E),
      adamsBashforthStep ![3 / 2, -1 / 2] 1 yCurr fHist ≠ yCurr := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨0, fun _ ↦ v, ?_⟩
  rw [adamsBashforthStep_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_add]
  intro h0
  have hv0 : (1 : ℝ) • v = 0 := by
    calc (1 : ℝ) • v = (3 / 2 : ℝ) • v + (-1 / 2 : ℝ) • v := by rw [← add_smul]; norm_num
      _ = 0 := h0
  exact hv (by simpa using hv0)

/-- Separation witness between consistent and inconsistent $2$-step explicit Adams–Bashforth
methods: $(b_0, b_1) = (\frac{3}{2}, -\frac{3}{2})$ violates $\sum_{\ell=0}^1 b_\ell = 1$ and is
neither consistent nor convergent on constant complex scalar ODEs. -/
theorem not_isConsistent_adamsBashforth_two_neg_three_halves :
    ¬ (adamsBashforth 2 ![3 / 2, -3 / 2]).IsConsistent ∧
      ¬ (adamsBashforth 2 ![3 / 2, -3 / 2]).IsConvergentOnConstantComplexODEs := by
  rw [isConsistent_adamsBashforth_iff (by decide),
    isConvergentOnConstantComplexODEs_adamsBashforth_iff (by decide), Fin.sum_univ_two]
  norm_num

end GlobalConvergenceAndWitnesses

end LinearMultistep
