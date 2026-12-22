module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Inversion
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Multinomial Mittag-Leffler Functions: Series, Shift, Laplace Transform, and Complete Monotonicity

Develops the real multinomial Mittag-Leffler function
$E_{(\beta_1, \dots, \beta_m), \beta_0}(s_1, \dots, s_m)$ and its fractional kernel
$\mathcal{F}_{(\mu_1, \dots, \mu_m), \beta}(t; a_1, \dots, a_m) =
t^{\beta - 1} E_{\mu, \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m})$:
(1) algebraic symmetries, one-dimensional reduction, and zero-coordinate dropping;
(2) absolute convergence of graded and tuple series and continuity;
(3) the Li–Liu–Yamamoto parameter-shift identity;
(4) unilateral Laplace transform and Bazhlekova's Theorem 3.2 (complete monotonicity and
nonnegativity via Pick/Stieltjes/Bernstein theory and Lerch uniqueness).

## Main declarations

- `Real.multinomialMittagLeffler`, `Real.multinomialMittagLefflerKernel`,
  `Real.multinomialMittagLeffler_zero`, `Real.multinomialMittagLeffler_perm`,
  `Real.multinomialMittagLeffler_rev`, `Real.multinomialMittagLeffler_finOne`,
  `Real.multinomialMittagLeffler_drop_zero`, `Real.multinomialMittagLeffler_succAbove_of_eq_zero`.
- `Real.summable_norm_multinomialMittagLeffler`, `Real.summable_multinomialMittagLeffler`,
  `Real.hasSum_multinomialMittagLeffler`, `Real.summable_norm_multinomialMittagLeffler_tuple`,
  `Real.summable_multinomialMittagLeffler_tuple`, `Real.hasSum_multinomialMittagLeffler_tuple`,
  `Real.continuous_multinomialMittagLeffler`, `Real.continuousOn_multinomialMittagLefflerKernel`,
  `Real.continuousOn_rpow_mul_multinomialMittagLeffler`.
- `Real.inv_Gamma_add_sum_mul_multinomialMittagLeffler`.
- `Real.integrableOn_exp_neg_mul_multinomialMittagLefflerKernel`,
  `Real.integral_exp_neg_mul_multinomialMittagLefflerKernel`,
  `Real.isCompletelyMonotoneOnIoi_multinomialMittagLefflerKernel`,
  `Real.multinomialMittagLefflerKernel_nonneg`, `Real.multinomialMittagLeffler_neg_rpow_nonneg`.

## References

* Natalia Kopteva, Martin Stynes, *A posteriori error analysis for variable-coefficient
  multiterm time-fractional subdiffusion equations*, arXiv:2202.13357 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Nat NNReal Topology

namespace Real

/-! ### Definitions, Symmetries, and Reductions -/

/-- Multinomial Mittag-Leffler function
$E_{(\beta_1, \dots, \beta_m), \beta_0}(s_1, \dots, s_m) =
\sum_{k=0}^\infty \sum_{\kappa_1 + \dots + \kappa_m = k}
\frac{(k; \kappa_1, \dots, \kappa_m)\,\prod_{j=1}^m s_j^{\kappa_j}}
{\Gamma(\beta_0 + \sum_{j=1}^m \beta_j \kappa_j)}$. -/
noncomputable def multinomialMittagLeffler {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ)
    (s : Fin m → ℝ) : ℝ :=
  ∑' k : ℕ, ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
    ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
      Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))

/-- Definitional unfolding of `Real.multinomialMittagLeffler`. -/
lemma multinomialMittagLeffler_def {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) (s : Fin m → ℝ) :
    multinomialMittagLeffler β β₀ s =
      ∑' k : ℕ, ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
        ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
          Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ)) := rfl

/-- Multinomial Mittag-Leffler fractional kernel
$\mathcal{F}_{(\mu_1, \dots, \mu_m), \beta}(t; a_1, \dots, a_m) =
t^{\beta - 1} E_{\mu, \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m})$. -/
noncomputable def multinomialMittagLefflerKernel {m : ℕ} (μ : Fin m → ℝ)
    (β t : ℝ) (a : Fin m → ℝ) : ℝ :=
  t ^ (β - 1) * multinomialMittagLeffler μ β (fun j ↦ -a j * t ^ μ j)

/-- Definitional unfolding of `Real.multinomialMittagLefflerKernel`. -/
lemma multinomialMittagLefflerKernel_def {m : ℕ} (μ : Fin m → ℝ) (β t : ℝ) (a : Fin m → ℝ) :
    multinomialMittagLefflerKernel μ β t a =
      t ^ (β - 1) * multinomialMittagLeffler μ β (fun j ↦ -a j * t ^ μ j) := rfl

private noncomputable def mmlTerm {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) (s : Fin m → ℝ)
    (κ : Fin m → ℕ) : ℝ :=
  ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
    Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))

private noncomputable def mmlLayer {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) (s : Fin m → ℝ)
    (k : ℕ) : ℝ :=
  ∑ κ ∈ Finset.Nat.antidiagonalTuple m k, mmlTerm β β₀ s κ

private lemma multinomialMittagLeffler_eq_tsum_mmlLayer {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ)
    (s : Fin m → ℝ) :
    multinomialMittagLeffler β β₀ s = ∑' k : ℕ, mmlLayer β β₀ s k := rfl

/-- Origin value $E_{\beta, \beta_0}(0) = \Gamma(\beta_0)^{-1}$. -/
@[simp, grind =] theorem multinomialMittagLeffler_zero {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) :
    multinomialMittagLeffler β β₀ 0 = (Real.Gamma β₀)⁻¹ := by
  rw [multinomialMittagLeffler_def, tsum_eq_single 0]
  · simp [Finset.Nat.antidiagonalTuple_zero_right, Nat.multinomial]
  · intro k hk; refine Finset.sum_eq_zero fun κ hκ ↦ ?_
    have hsum := Finset.Nat.mem_antidiagonalTuple.mp hκ
    have hne : ∃ j : Fin m, κ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (by simp [← hsum, hall])
    rcases hne with ⟨j, hj⟩
    have hprod : ∏ i : Fin m, (0 : ℝ) ^ κ i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    simp [hprod]

/-- Permutation invariance of `Real.multinomialMittagLeffler`. -/
theorem multinomialMittagLeffler_perm {m : ℕ} (e : Equiv.Perm (Fin m)) (β : Fin m → ℝ)
    (β₀ : ℝ) (s : Fin m → ℝ) :
    multinomialMittagLeffler (β ∘ e) β₀ (s ∘ e) = multinomialMittagLeffler β β₀ s := by
  rw [multinomialMittagLeffler_def, multinomialMittagLeffler_def]; congr 1; ext k
  refine Finset.sum_bij (fun κ _ ↦ κ ∘ e.symm) (fun κ hκ ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun κ' hκ' ↦ ?_) (fun κ _ ↦ ?_)
  · rw [Finset.Nat.mem_antidiagonalTuple] at hκ ⊢
    simpa [Function.comp_def] using (Equiv.sum_comp e.symm κ).trans hκ
  · ext j; simpa using congr_fun h (e j)
  · refine ⟨κ' ∘ e, ?_, by ext j; simp⟩
    rw [Finset.Nat.mem_antidiagonalTuple] at hκ' ⊢
    simpa [Function.comp_def] using (Equiv.sum_comp e κ').trans hκ'
  · have hmult : Nat.multinomial Finset.univ κ = Nat.multinomial Finset.univ (κ ∘ e.symm) := by
      simp only [Nat.multinomial]
      have hs : ∑ i : Fin m, κ i = ∑ i : Fin m, (κ ∘ e.symm) i :=
        (Equiv.sum_comp e.symm κ).symm
      have hp : ∏ i : Fin m, (κ i)! = ∏ i : Fin m, ((κ ∘ e.symm) i)! :=
        (Equiv.prod_comp e.symm (fun i ↦ (κ i)!)).symm
      rw [hs, hp]
    rw [hmult, show (∏ j, (s ∘ e) j ^ κ j) = ∏ j, s j ^ (κ ∘ e.symm) j from by
        simpa [Function.comp_def] using Equiv.prod_comp e (fun j ↦ s j ^ (κ ∘ e.symm) j),
      show (∑ j, (β ∘ e) j * (κ j : ℝ)) = ∑ j, β j * ((κ ∘ e.symm) j : ℝ) from by
        simpa [Function.comp_def] using Equiv.sum_comp e (fun j ↦ β j * ((κ ∘ e.symm) j : ℝ))]

/-- Order-reversal invariance of `Real.multinomialMittagLeffler`. -/
theorem multinomialMittagLeffler_rev {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) (s : Fin m → ℝ) :
    multinomialMittagLeffler (β ∘ Fin.rev) β₀ (s ∘ Fin.rev) = multinomialMittagLeffler β β₀ s :=
  multinomialMittagLeffler_perm Fin.revPerm β β₀ s

/-- Permutation invariance of `Real.multinomialMittagLefflerKernel`. -/
theorem multinomialMittagLefflerKernel_perm {m : ℕ} (e : Equiv.Perm (Fin m))
    (μ : Fin m → ℝ) (β t : ℝ) (a : Fin m → ℝ) :
    multinomialMittagLefflerKernel (μ ∘ e) β t (a ∘ e) =
      multinomialMittagLefflerKernel μ β t a := by
  simp only [multinomialMittagLefflerKernel_def]; congr 1
  simpa [Function.comp_def] using multinomialMittagLeffler_perm e μ β (fun j ↦ -a j * t ^ μ j)

/-- Order-reversal invariance of `Real.multinomialMittagLefflerKernel`. -/
theorem multinomialMittagLefflerKernel_rev {m : ℕ} (μ : Fin m → ℝ) (β t : ℝ) (a : Fin m → ℝ) :
    multinomialMittagLefflerKernel (μ ∘ Fin.rev) β t (a ∘ Fin.rev) =
      multinomialMittagLefflerKernel μ β t a :=
  multinomialMittagLefflerKernel_perm Fin.revPerm μ β t a

/-- One-dimensional reduction: for `m = 1`, `multinomialMittagLeffler` equals
`Real.mittagLeffler`. -/
@[simp, grind =] theorem multinomialMittagLeffler_finOne (β : Fin 1 → ℝ) (β₀ : ℝ)
    (s : Fin 1 → ℝ) :
    multinomialMittagLeffler β β₀ s = Real.mittagLeffler (β 0) β₀ (s 0) := by
  rw [multinomialMittagLeffler_def, Real.mittagLeffler_def, Complex.mittagLeffler_def]
  have hterm : ∀ k : ℕ, (∑ κ ∈ Finset.Nat.antidiagonalTuple 1 k,
      ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
        Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))) = (s 0) ^ k / Real.Gamma (β₀ + β 0 * k) := by
    intro k; rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
    simp [Nat.multinomial, Nat.div_self (Nat.factorial_pos k)]
  simp_rw [hterm]
  have hofReal : (∑' k : ℕ, (((s 0) ^ k / Real.Gamma (β₀ + β 0 * (k : ℝ)) : ℝ) : ℂ)) =
      ∑' k : ℕ, ((s 0 : ℂ) ^ k / Complex.Gamma ((β 0 : ℂ) * k + (β₀ : ℂ))) := by
    congr 1; ext k; rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.Gamma_ofReal]
    congr 2; push_cast; ring
  rw [← hofReal, ← Complex.ofReal_tsum (f := fun k : ℕ ↦ (s 0) ^ k / Real.Gamma (β₀ + β 0 * k)),
    Complex.ofReal_re]

/-- If `s j = 0`, all tuples with `κ j > 0` vanish in `Real.multinomialMittagLeffler`. -/
theorem multinomialMittagLeffler_drop_zero {m : ℕ} {β : Fin m → ℝ} {β₀ : ℝ}
    {s : Fin m → ℝ} {j : Fin m} (hs : s j = 0) :
    multinomialMittagLeffler β β₀ s =
      ∑' k : ℕ, ∑ κ ∈ (Finset.Nat.antidiagonalTuple m k).filter (fun κ ↦ κ j = 0),
        ((Nat.multinomial Finset.univ κ : ℝ) * (∏ i, s i ^ κ i)) /
          Real.Gamma (β₀ + ∑ i, β i * (κ i : ℝ)) := by
  rw [multinomialMittagLeffler_def]; congr 1; ext k; symm
  refine Finset.sum_filter_of_ne fun κ _ hne ↦ ?_; by_contra hkj
  have hprod : ∏ i : Fin m, s i ^ κ i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hs, hkj])
  exact hne (by simp [hprod])

/-- Dimension-dropping reduction: if `s j = 0`, deleting coordinate `j` via `Fin.succAbove`
preserves `Real.multinomialMittagLeffler`. -/
theorem multinomialMittagLeffler_succAbove_of_eq_zero {m : ℕ} {β : Fin (m + 1) → ℝ}
    {β₀ : ℝ} {s : Fin (m + 1) → ℝ} {j : Fin (m + 1)} (hs : s j = 0) :
    multinomialMittagLeffler β β₀ s =
      multinomialMittagLeffler (β ∘ j.succAbove) β₀ (s ∘ j.succAbove) := by
  rw [multinomialMittagLeffler_drop_zero hs, multinomialMittagLeffler_def]; congr 1; ext k
  refine Finset.sum_bij (fun κ _ ↦ κ ∘ j.succAbove) (fun κ hκ ↦ ?_)
    (fun κ₁ hκ₁ κ₂ hκ₂ h ↦ ?_) (fun κ' hκ' ↦ ?_) (fun κ hκ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hκ ⊢
    have hsum := Fin.sum_univ_succAbove κ j; rw [hκ.2, zero_add] at hsum; exact hsum.symm.trans hκ.1
  · simp only [Finset.mem_filter] at hκ₁ hκ₂; ext i
    rcases eq_or_ne i j with rfl | hij
    · exact hκ₁.2.trans hκ₂.2.symm
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij; exact congr_fun h r
  · refine ⟨Fin.insertNth j 0 κ', ?_, by ext i; simp⟩
    simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hκ' ⊢
    exact ⟨by rw [Fin.sum_univ_succAbove _ j]; simp [hκ'], by simp⟩
  · simp only [Finset.mem_filter] at hκ
    have hmult : Nat.multinomial Finset.univ κ = Nat.multinomial Finset.univ (κ ∘ j.succAbove) := by
      simp only [Nat.multinomial]
      rw [show ∑ i, κ i = ∑ i, (κ ∘ j.succAbove) i from by
          rw [Fin.sum_univ_succAbove κ j, hκ.2, zero_add]; rfl,
        show ∏ i, (κ i)! = ∏ i, ((κ ∘ j.succAbove) i)! from by
          rw [Fin.prod_univ_succAbove (fun i ↦ (κ i)!) j, hκ.2, Nat.factorial_zero, one_mul]; rfl]
    rw [hmult, show (∏ i, s i ^ κ i) = ∏ i, (s ∘ j.succAbove) i ^ (κ ∘ j.succAbove) i from by
        rw [Fin.prod_univ_succAbove (fun i ↦ s i ^ κ i) j, hκ.2]; simp,
      show (∑ i, β i * (κ i : ℝ)) = ∑ i, (β ∘ j.succAbove) i * ((κ ∘ j.succAbove) i : ℝ) from by
        rw [Fin.sum_univ_succAbove (fun i ↦ β i * (κ i : ℝ)) j, hκ.2]; simp]

/-! ### Absolute Convergence and Continuity -/

private noncomputable def mmlLayerBound {m : ℕ} (β : Fin m → ℝ) (β₀ R : ℝ) (k : ℕ) : ℝ :=
  ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
    ((Nat.multinomial Finset.univ κ : ℝ) * R ^ k) / |Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))|

private lemma norm_mmlTerm_le {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) {s : Fin m → ℝ} {R : ℝ}
    (hs : ∀ j, |s j| ≤ R) {k : ℕ} {κ : Fin m → ℕ}
    (hκ : κ ∈ Finset.Nat.antidiagonalTuple m k) :
    ‖mmlTerm β β₀ s κ‖ ≤
      ((Nat.multinomial Finset.univ κ : ℝ) * R ^ k) /
        |Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))| := by
  rw [mmlTerm, Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, Finset.abs_prod]
  have hprod_le : (∏ j : Fin m, |s j ^ κ j|) ≤ R ^ k := by
    calc (∏ j : Fin m, |s j ^ κ j|) = ∏ j : Fin m, |s j| ^ κ j :=
          Finset.prod_congr rfl fun j _ ↦ abs_pow _ _
      _ ≤ ∏ j : Fin m, R ^ κ j := by gcongr with j _; exact hs j
      _ = R ^ k := by rw [Finset.prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.mp hκ]
  exact div_le_div_of_nonneg_right (by gcongr) (abs_nonneg _)

private lemma sum_antidiagonalTuple_multinomial_mul_pow {m : ℕ} (R : ℝ) (k : ℕ) :
    ∑ κ ∈ Finset.Nat.antidiagonalTuple m k, (Nat.multinomial Finset.univ κ : ℝ) * R ^ k =
      ((m : ℝ) * R) ^ k := by
  have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin m)) (fun _ ↦ R) k
  rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple k m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  rw [h1]; refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.mp hκ]

private lemma summable_mmlLayerBound {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ j, 0 < β j)
    (β₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) : Summable (mmlLayerBound β β₀ R) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.mp hk)
    simp [mmlLayerBound]
  · let α : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) β
    have hα : 0 < α := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hβ j
    obtain ⟨N, hN⟩ := eventually_atTop.mp (((tendsto_natCast_atTop_atTop.const_mul_atTop'
      hα).atTop_add tendsto_const_nhds).eventually_ge_atTop 2)
    have hmaj := Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β₀ : ℂ)
      (mul_nonneg (Nat.cast_nonneg m) hR)
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hmaj)
    have hkN : 2 ≤ α * ((k + N : ℕ) : ℝ) + β₀ := hN (k + N) (Nat.le_add_left N k)
    have hG_pos : 0 < Real.Gamma (α * ((k + N : ℕ) : ℝ) + β₀) := Real.Gamma_pos_of_pos (by linarith)
    have hle_sum : mmlLayerBound β β₀ R (k + N) ≤
        (∑ κ ∈ Finset.Nat.antidiagonalTuple m (k + N),
          (Nat.multinomial Finset.univ κ : ℝ) * R ^ (k + N)) /
          Real.Gamma (α * ((k + N : ℕ) : ℝ) + β₀) := by
      rw [mmlLayerBound, Finset.sum_div]; refine Finset.sum_le_sum fun κ hκ ↦ ?_
      have hκ_sum : (∑ j : Fin m, (κ j : ℝ)) = ((k + N : ℕ) : ℝ) := by
        exact_mod_cast Finset.Nat.mem_antidiagonalTuple.mp hκ
      have harg_le : α * ((k + N : ℕ) : ℝ) + β₀ ≤ β₀ + ∑ j, β j * (κ j : ℝ) := by
        have hα_le : ∀ j, α ≤ β j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
        rw [← hκ_sum, Finset.mul_sum]; linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_right (hα_le j) (Nat.cast_nonneg (α := ℝ) (κ j))]
      have hG_le := Real.Gamma_strictMonoOn_Ici.monotoneOn hkN (hkN.trans harg_le) harg_le
      rw [abs_of_pos (hG_pos.trans_le hG_le)]
      exact div_le_div_of_nonneg_left (by positivity) hG_pos hG_le
    refine hle_sum.trans_eq ?_; rw [sum_antidiagonalTuple_multinomial_mul_pow R (k + N)]
    have hGc : ‖Complex.Gamma ((α : ℂ) * ((k + N : ℕ) : ℂ) + (β₀ : ℂ))‖ =
        Real.Gamma (α * ((k + N : ℕ) : ℝ) + β₀) := by
      rw [show (α : ℂ) * ((k + N : ℕ) : ℂ) + (β₀ : ℂ) =
          ((α * ((k + N : ℕ) : ℝ) + β₀ : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG_pos.le]
    simpa [Nat.cast_add] using congrArg (((m : ℝ) * R) ^ (k + N) / ·) hGc.symm

/-- When $\beta_j > 0$ for all $j$, the graded layers of `Real.multinomialMittagLeffler` are
norm-summable for all $\beta_0 \in \mathbb{R}$ and $s \in \mathbb{R}^m$. -/
theorem summable_norm_multinomialMittagLeffler {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ j, 0 < β j)
    (β₀ : ℝ) (s : Fin m → ℝ) :
    Summable fun k : ℕ ↦ ‖∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
      ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
        Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ hκ ↦
      norm_mmlTerm_le β β₀ (fun j ↦ by simpa using norm_le_pi_norm s j) hκ))
    (summable_mmlLayerBound hβ β₀ (norm_nonneg s))

/-- When $\beta_j > 0$ for all $j$, the graded series of `Real.multinomialMittagLeffler` is
summable. -/
theorem summable_multinomialMittagLeffler {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ j, 0 < β j)
    (β₀ : ℝ) (s : Fin m → ℝ) :
    Summable fun k : ℕ ↦ ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
      ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
        Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ)) :=
  (summable_norm_multinomialMittagLeffler hβ β₀ s).of_norm

/-- When $\beta_j > 0$ for all $j$, the graded series sums to `Real.multinomialMittagLeffler`. -/
theorem hasSum_multinomialMittagLeffler {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ j, 0 < β j)
    (β₀ : ℝ) (s : Fin m → ℝ) :
    HasSum (fun k : ℕ ↦ ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
      ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
        Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))) (multinomialMittagLeffler β β₀ s) :=
  (summable_multinomialMittagLeffler hβ β₀ s).hasSum

/-- When $\beta_j > 0$ for all $j$, the flattened multi-index tuple series of
`Real.multinomialMittagLeffler` is norm-summable. -/
theorem summable_norm_multinomialMittagLeffler_tuple {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ j, 0 < β j) (β₀ : ℝ) (s : Fin m → ℝ) :
    Summable fun κ : Fin m → ℕ ↦ ‖((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
      Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))‖ := by
  have hlayer : Summable fun k : ℕ ↦
      ∑' κ : Finset.Nat.antidiagonalTuple m k, ‖mmlTerm β β₀ s κ.val‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (summable_mmlLayerBound hβ β₀ (norm_nonneg s))
    rw [tsum_fintype, Finset.sum_coe_sort_eq_attach]
    change ∑ κ ∈ (Finset.Nat.antidiagonalTuple m k).attach, ‖mmlTerm β β₀ s κ.val‖ ≤ _
    rw [Finset.sum_attach (Finset.Nat.antidiagonalTuple m k) (fun κ ↦ ‖mmlTerm β β₀ s κ‖)]
    exact Finset.sum_le_sum fun _ hκ ↦ norm_mmlTerm_le β β₀ (fun j ↦ by
      simpa using norm_le_pi_norm s j) hκ
  have hsig : Summable fun x : (Σ k : ℕ, Finset.Nat.antidiagonalTuple m k) ↦
      ‖mmlTerm β β₀ s x.2.val‖ :=
    (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, hlayer⟩
  exact ((Finset.Nat.sigmaAntidiagonalTupleEquivTuple m).symm.summable_iff).mpr
    (hsig.congr fun _ ↦ rfl)

/-- When $\beta_j > 0$ for all $j$, the flattened multi-index tuple series is summable. -/
theorem summable_multinomialMittagLeffler_tuple {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ j, 0 < β j) (β₀ : ℝ) (s : Fin m → ℝ) :
    Summable fun κ : Fin m → ℕ ↦ ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
      Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ)) :=
  (summable_norm_multinomialMittagLeffler_tuple hβ β₀ s).of_norm

/-- When $\beta_j > 0$ for all $j$, the flattened multi-index tuple series sums to
`Real.multinomialMittagLeffler`. -/
theorem hasSum_multinomialMittagLeffler_tuple {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ j, 0 < β j) (β₀ : ℝ) (s : Fin m → ℝ) :
    HasSum (fun κ : Fin m → ℕ ↦ ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
      Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ))) (multinomialMittagLeffler β β₀ s) := by
  have hsum := summable_multinomialMittagLeffler_tuple hβ β₀ s
  refine hsum.hasSum_iff.mpr ?_
  have hsig : Summable fun x :
      (Σ k : ℕ, Finset.Nat.antidiagonalTuple m k) ↦ mmlTerm β β₀ s x.2.val :=
    (Finset.Nat.sigmaAntidiagonalTupleEquivTuple m).summable_iff.mpr hsum
  rw [← (Finset.Nat.sigmaAntidiagonalTupleEquivTuple m).tsum_eq
      (fun κ ↦ ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, s j ^ κ j)) /
        Real.Gamma (β₀ + ∑ j, β j * (κ j : ℝ)))]
  change ∑' x : (Σ k : ℕ, Finset.Nat.antidiagonalTuple m k), mmlTerm β β₀ s x.2.val = _
  rw [hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), multinomialMittagLeffler_def]
  congr 1; ext k; rw [tsum_fintype, Finset.sum_coe_sort_eq_attach]
  change ∑ κ ∈ (Finset.Nat.antidiagonalTuple m k).attach, mmlTerm β β₀ s κ.val = _
  rw [Finset.sum_attach (Finset.Nat.antidiagonalTuple m k) (fun κ ↦ mmlTerm β β₀ s κ)]; rfl

/-- Global continuity of `Real.multinomialMittagLeffler β β₀` in $s \in \mathbb{R}^m$ whenever
$\beta_j > 0$ for all $j$. -/
theorem continuous_multinomialMittagLeffler {m : ℕ} {β : Fin m → ℝ} (hβ : ∀ j, 0 < β j)
    (β₀ : ℝ) : Continuous (multinomialMittagLeffler β β₀) := by
  rw [continuous_iff_continuousAt]; intro s₀
  let R : ℝ := ‖s₀‖ + 1
  have hcont_layer : ∀ k : ℕ, ContinuousOn (fun s ↦ mmlLayer β β₀ s k) (Metric.ball s₀ 1) :=
    fun k ↦ continuousOn_finsetSum _ fun _ _ ↦ ContinuousOn.div_const
      (ContinuousOn.mul continuousOn_const
        (continuousOn_finsetProd _ fun j _ ↦ ((continuous_apply j).continuousOn).pow _)) _
  have hbound : ∀ k : ℕ, ∀ s ∈ Metric.ball s₀ 1, ‖mmlLayer β β₀ s k‖ ≤ mmlLayerBound β β₀ R k := by
    intro k s hs
    have hs_norm : ‖s‖ ≤ R := by
      have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      linarith [show ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ from by simpa using norm_add_le (s - s₀) s₀]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ hκ ↦
      norm_mmlTerm_le β β₀ (fun j ↦ ?_) hκ)
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm s j).trans hs_norm
  exact (continuousOn_tsum hcont_layer (summable_mmlLayerBound hβ β₀ (by positivity))
    hbound).continuousAt (Metric.ball_mem_nhds s₀ zero_lt_one)

/-- Continuity of `Real.multinomialMittagLefflerKernel μ β · a` on $(0, \infty)$ when
$\mu_j > 0$ for all $j$. -/
theorem continuousOn_multinomialMittagLefflerKernel {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) (β : ℝ) (a : Fin m → ℝ) :
    ContinuousOn (fun t ↦ multinomialMittagLefflerKernel μ β t a) (Ioi 0) := by
  simp_rw [multinomialMittagLefflerKernel_def]
  exact (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
    Or.inl (mem_Ioi.mp ht).ne').mul ((continuous_multinomialMittagLeffler hμ β).comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')))

/-- Continuity of $t \mapsto t^\gamma E_{\mu, \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m})$
on $[0, \infty)$ when $\gamma \ge 0$ and $\mu_j > 0$ for all $j$. -/
theorem continuousOn_rpow_mul_multinomialMittagLeffler {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) (a : Fin m → ℝ) :
    ContinuousOn
      (fun t ↦ t ^ γ * multinomialMittagLeffler μ β (fun j ↦ -a j * t ^ μ j)) (Ici 0) :=
  (Real.continuous_rpow_const hγ).continuousOn.mul
    ((continuous_multinomialMittagLeffler hμ β).comp_continuousOn
      (continuousOn_pi.mpr fun j ↦
        continuousOn_const.mul (Real.continuous_rpow_const (hμ j).le).continuousOn))

/-! ### Li–Liu–Yamamoto Parameter-Shift Identity -/

private lemma sum_multinomial_update_pred {m : ℕ} {k : ℕ} {κ' : Fin m → ℕ}
    (hκ' : κ' ∈ Finset.Nat.antidiagonalTuple m (k + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < κ' j),
        Nat.multinomial Finset.univ (Function.update κ' j (κ' j - 1)) =
      Nat.multinomial Finset.univ κ' := by
  have hsum : ∑ j : Fin m, κ' j = k + 1 := Finset.Nat.mem_antidiagonalTuple.mp hκ'
  let P : ℕ := ∏ i : Fin m, (κ' i)!
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hP ?_; rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ 0 < κ' j),
      P * Nat.multinomial Finset.univ (Function.update κ' j (κ' j - 1)) = κ' j * k ! := by
    intro j hj; have hkj : 0 < κ' j := (Finset.mem_filter.mp hj).2
    let κj : Fin m → ℕ := Function.update κ' j (κ' j - 1)
    have hP_split : P = κ' j * ∏ i : Fin m, (κj i)! := by
      have h1 : P = (κ' j)! * ∏ i ∈ Finset.univ.erase j, (κ' i)! := by
        dsimp only [P]
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (κ' i)!) (Finset.mem_univ j)]
      have h2 : (∏ i : Fin m, (κj i)!) = (κ' j - 1)! * ∏ i ∈ Finset.univ.erase j, (κ' i)! := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (κj i)!) (Finset.mem_univ j)]
        congr 1
        · simp [κj]
        · exact Finset.prod_congr rfl fun i hi ↦ by
            simp [κj, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [h1, h2, (Nat.mul_factorial_pred hkj.ne').symm, mul_assoc]
    have hsum_j : ∑ i : Fin m, κj i = k := by
      have ha1 : ∑ i : Fin m, κj i = (κ' j - 1) + ∑ i ∈ Finset.univ.erase j, κ' i := by
        rw [← Finset.add_sum_erase Finset.univ κj (Finset.mem_univ j)]
        congr 1
        · simp [κj]
        · exact Finset.sum_congr rfl fun i hi ↦ by
            simp [κj, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have ha2 : κ' j + ∑ i ∈ Finset.univ.erase j, κ' i = k + 1 := by
        rw [Finset.add_sum_erase Finset.univ κ' (Finset.mem_univ j)]; exact hsum
      omega
    rw [hP_split, mul_assoc, Nat.multinomial_spec Finset.univ κj, hsum_j]
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter_of_ne (p := fun j ↦ 0 < κ' j)
      (fun j _ hj ↦ Nat.pos_of_ne_zero (left_ne_zero_of_mul hj)),
    ← Finset.sum_mul, hsum, Nat.multinomial_spec Finset.univ κ', hsum, Nat.factorial_succ]

private lemma sum_mul_mmlLayer_succ {m : ℕ} (β : Fin m → ℝ) (β₀ : ℝ) (z : Fin m → ℝ) (k : ℕ) :
    ∑ j : Fin m, z j * mmlLayer β (β₀ + β j) z k = mmlLayer β β₀ z (k + 1) := by
  have hj_eq : ∀ j : Fin m, z j * mmlLayer β (β₀ + β j) z k =
      ∑ κ' ∈ (Finset.Nat.antidiagonalTuple m (k + 1)).filter (fun κ' ↦ 0 < κ' j),
        ((Nat.multinomial Finset.univ (Function.update κ' j (κ' j - 1)) : ℝ) *
          (∏ i, z i ^ κ' i)) / Real.Gamma (β₀ + ∑ i, β i * (κ' i : ℝ)) := by
    intro j; rw [mmlLayer, Finset.mul_sum]
    refine Finset.sum_bij (fun κ _ ↦ Function.update κ j (κ j + 1)) (fun κ hκ ↦ ?_)
      (fun _ _ _ _ h ↦ ?_) (fun κ' hκ' ↦ ?_) (fun κ _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hκ ⊢
      refine ⟨?_, by simp⟩
      rw [← Finset.add_sum_erase Finset.univ (Function.update κ j (κ j + 1)) (Finset.mem_univ j),
        Function.update_self, Finset.sum_congr rfl fun i hi ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
        ← Finset.add_sum_erase Finset.univ κ (Finset.mem_univ j)] at *; omega
    · ext i; rcases eq_or_ne i j with rfl | hij
      · have h0 := congr_fun h i; simp only [Function.update_self] at h0; omega
      · have h0 := congr_fun h i; simp only [Function.update_of_ne hij] at h0; exact h0
    · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hκ'
      refine ⟨Function.update κ' j (κ' j - 1), ?_, by ext i; rcases eq_or_ne i j with rfl | hij <;>
        simp [*, Nat.sub_add_cancel hκ'.2]⟩
      rw [Finset.Nat.mem_antidiagonalTuple, ← Finset.add_sum_erase Finset.univ
          (Function.update κ' j (κ' j - 1)) (Finset.mem_univ j), Function.update_self,
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
      have htot : κ' j + ∑ i ∈ Finset.univ.erase j, κ' i = k + 1 := by
        rw [Finset.add_sum_erase Finset.univ κ' (Finset.mem_univ j)]; exact hκ'.1
      omega
    · have hupd : Function.update (Function.update κ j (κ j + 1)) j
          (Function.update κ j (κ j + 1) j - 1) = κ := by
        ext i; rcases eq_or_ne i j with rfl | hij <;> simp [*]
      have hprod : z j * ∏ i : Fin m, z i ^ κ i =
          ∏ i : Fin m, z i ^ Function.update κ j (κ j + 1) i := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ z i ^ κ i) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ z i ^ Function.update κ j (κ j + 1) i)
            (Finset.mem_univ j), Function.update_self, pow_succ']
        have hrest : ∏ i ∈ Finset.univ.erase j, z i ^ Function.update κ j (κ j + 1) i =
            ∏ i ∈ Finset.univ.erase j, z i ^ κ i := Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest]; ring
      have harg : β₀ + β j + ∑ i : Fin m, β i * (κ i : ℝ) =
          β₀ + ∑ i : Fin m, β i * (Function.update κ j (κ j + 1) i : ℝ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ β i * (κ i : ℝ)) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ
            (fun i ↦ β i * (Function.update κ j (κ j + 1) i : ℝ)) (Finset.mem_univ j),
          Function.update_self]
        have hrest : ∑ i ∈ Finset.univ.erase j,
              β i * (Function.update κ j (κ j + 1) i : ℝ) =
            ∑ i ∈ Finset.univ.erase j, β i * (κ i : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest, Nat.cast_add, Nat.cast_one]; ring
      rw [hupd, mmlTerm, mul_div_assoc', mul_left_comm (z j), hprod, harg]
  simp_rw [hj_eq, Finset.sum_filter]; rw [Finset.sum_comm, mmlLayer]
  refine Finset.sum_congr rfl fun κ' hκ' ↦ ?_
  have hpas : ∑ x : Fin m, (if 0 < κ' x then
        (Nat.multinomial Finset.univ (Function.update κ' x (κ' x - 1)) : ℝ) else 0) =
      (Nat.multinomial Finset.univ κ' : ℝ) := by
    rw [← Finset.sum_filter]; exact_mod_cast sum_multinomial_update_pred hκ'
  rw [show (∑ x : Fin m, if 0 < κ' x then ((Nat.multinomial Finset.univ (Function.update κ' x
      (κ' x - 1)) : ℝ) * ∏ i, z i ^ κ' i) / Real.Gamma (β₀ + ∑ i, β i * (κ' i : ℝ)) else 0) =
    (∑ x : Fin m, if 0 < κ' x then (Nat.multinomial Finset.univ
      (Function.update κ' x (κ' x - 1)) : ℝ) else 0) *
      ((∏ i, z i ^ κ' i) / Real.Gamma (β₀ + ∑ i, β i * (κ' i : ℝ))) from by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_div_assoc],
    hpas, mmlTerm, mul_div_assoc]

/-- **Li–Liu–Yamamoto parameter-shift identity**: for $\beta_j > 0$ for all $j$, every
$\beta_0 \in \mathbb{R}$, and every $z \in \mathbb{R}^m$,
$\Gamma(\beta_0)^{-1} + \sum_{j=1}^m z_j E_{\beta, \beta_0 + \beta_j}(z) =
E_{\beta, \beta_0}(z)$. -/
theorem inv_Gamma_add_sum_mul_multinomialMittagLeffler {m : ℕ} {β : Fin m → ℝ}
    (hβ : ∀ j, 0 < β j) (β₀ : ℝ) (z : Fin m → ℝ) :
    (Real.Gamma β₀)⁻¹ + ∑ j : Fin m, z j * multinomialMittagLeffler β (β₀ + β j) z =
      multinomialMittagLeffler β β₀ z := by
  have hs0 : Summable (mmlLayer β β₀ z) := summable_multinomialMittagLeffler hβ β₀ z
  have hsum_j : ∑ j : Fin m, z j * multinomialMittagLeffler β (β₀ + β j) z =
      ∑' k : ℕ, ∑ j : Fin m, z j * mmlLayer β (β₀ + β j) z k := by
    simp_rw [multinomialMittagLeffler_eq_tsum_mmlLayer, ← tsum_mul_left]
    exact (Summable.tsum_finsetSum fun j _ ↦
      (summable_multinomialMittagLeffler hβ (β₀ + β j) z).mul_left (z j)).symm
  have h0 : mmlLayer β β₀ z 0 = (Real.Gamma β₀)⁻¹ := by
    simp [mmlLayer, mmlTerm, Finset.Nat.antidiagonalTuple_zero_right, Nat.multinomial]
  rw [hsum_j, multinomialMittagLeffler_eq_tsum_mmlLayer, hs0.tsum_eq_zero_add, h0]
  congr 1; congr 1; ext k; exact sum_mul_mmlLayer_succ β β₀ z k

/-! ### Laplace Transform and Bazhlekova's Theorem 3.2 -/

private lemma rpow_sum_eq_prod_rpow {m : ℕ} {t : ℝ} (ht : 0 < t) (f : Fin m → ℝ) :
    t ^ (∑ j : Fin m, f j) = ∏ j : Fin m, t ^ f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Real.rpow_add ht, ih]

private lemma add_sum_mul_pos {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {β : ℝ} (hβ : 0 < β) (κ : Fin m → ℕ) :
    0 < β + ∑ j : Fin m, μ j * (κ j : ℝ) :=
  add_pos_of_pos_of_nonneg hβ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ j).le (Nat.cast_nonneg _))

private lemma rpow_mul_mmlLayer_eq_sum {m : ℕ} (μ : Fin m → ℝ) (β : ℝ) (c : Fin m → ℝ)
    (k : ℕ) {s : ℝ} (hs : 0 < s) :
    s ^ (β - 1) * mmlLayer μ β (fun j ↦ -c j * s ^ μ j) k =
      ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
        ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-c j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) * s ^ (β + ∑ j, μ j * (κ j : ℝ) - 1) := by
  rw [mmlLayer, Finset.mul_sum]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hprod : (∏ j : Fin m, (-c j * s ^ μ j) ^ κ j) =
      (∏ j : Fin m, (-c j) ^ κ j) * s ^ (∑ j : Fin m, μ j * (κ j : ℝ)) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      ← rpow_sum_eq_prod_rpow hs]
  have hpow : s ^ (β - 1) * s ^ (∑ j : Fin m, μ j * (κ j : ℝ)) =
      s ^ (β + ∑ j : Fin m, μ j * (κ j : ℝ) - 1) := by rw [← Real.rpow_add hs]; congr 1; ring
  dsimp only [mmlTerm]; rw [hprod]
  calc s ^ (β - 1) * ((Nat.multinomial Finset.univ κ : ℝ) *
          ((∏ j, (-c j) ^ κ j) * s ^ ∑ j, μ j * (κ j : ℝ)) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ)))
      = ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-c j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) *
          (s ^ (β - 1) * s ^ ∑ j, μ j * (κ j : ℝ)) := by ring
    _ = _ := by rw [hpow]

private lemma integrableOn_rpow_sub_one_mul_exp_neg_mul {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-(p * t))) (Ioi 0) := by
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (p * t) ^ (γ - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (γ - 1)) 0 hp).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hγ)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul (p ^ (-(γ - 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have hs_c : p ^ (-(γ - 1)) * p ^ (γ - 1) = 1 := by
    rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hp.le (mem_Ioi.mp ht).le, neg_mul]
  linear_combination t ^ (γ - 1) * Real.exp (-(p * t)) * hs_c

private noncomputable def mmlKernelLaplaceTerm {m : ℕ} (μ : Fin m → ℝ) (β p : ℝ)
    (a : Fin m → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-p * t) * (t ^ (β - 1) * mmlLayer μ β (fun j ↦ -a j * t ^ μ j) k)

private lemma mmlKernelLaplaceTerm_eq_on {m : ℕ} (μ : Fin m → ℝ) (β p : ℝ)
    (a : Fin m → ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    mmlKernelLaplaceTerm μ β p a k t =
      ∑ κ ∈ Finset.Nat.antidiagonalTuple m k,
        ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-a j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) *
          (t ^ (β + ∑ j, μ j * (κ j : ℝ) - 1) * Real.exp (-(p * t))) := by
  rw [mmlKernelLaplaceTerm, rpow_mul_mmlLayer_eq_sum μ β a k (mem_Ioi.mp ht), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_mul]; ring

private lemma integrableOn_mmlKernelLaplaceTerm {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {β p : ℝ} (hβ : 0 < β) (a : Fin m → ℝ) (hp : 0 < p) (k : ℕ) :
    IntegrableOn (mmlKernelLaplaceTerm μ β p a k) (Ioi 0) :=
  IntegrableOn.congr_fun (integrable_finsetSum _ fun κ _ ↦
    (integrableOn_rpow_sub_one_mul_exp_neg_mul (add_sum_mul_pos hμ hβ κ) hp).const_mul _)
    (fun _ ht ↦ (mmlKernelLaplaceTerm_eq_on μ β p a k ht).symm) measurableSet_Ioi

private lemma integral_mmlKernelLaplaceTerm {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ j, 0 < μ j)
    {β p : ℝ} (hβ : 0 < β) (a : Fin m → ℝ) (hp : 0 < p) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), mmlKernelLaplaceTerm μ β p a k t) =
      p ^ (-β) * (-(∑ j : Fin m, a j * p ^ (-μ j))) ^ k := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ mmlKernelLaplaceTerm_eq_on μ β p a k ht,
    integral_finsetSum _ fun κ _ ↦
      (integrableOn_rpow_sub_one_mul_exp_neg_mul (add_sum_mul_pos hμ hβ κ) hp).const_mul _]
  have hterm : ∀ κ ∈ Finset.Nat.antidiagonalTuple m k,
      (∫ t in Ioi (0 : ℝ), ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-a j) ^ κ j) /
          Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) *
          (t ^ (β + ∑ j, μ j * (κ j : ℝ) - 1) * Real.exp (-(p * t)))) =
        p ^ (-β) * ((Nat.multinomial Finset.univ κ : ℝ) *
          ∏ j : Fin m, (-a j * p ^ (-μ j)) ^ κ j) := by
    intro κ _; have hpos := add_sum_mul_pos hμ hβ κ
    have hG_ne := (Real.Gamma_pos_of_pos hpos).ne'
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hpos hp]
    have hpow_p : (1 / p) ^ (β + ∑ j : Fin m, μ j * (κ j : ℝ)) =
        p ^ (-β) * ∏ j : Fin m, (p ^ (-μ j)) ^ κ j := by
      rw [one_div, Real.inv_rpow hp.le, Real.rpow_add hp, mul_inv, ← Real.rpow_neg hp.le,
        rpow_sum_eq_prod_rpow hp, ← Finset.prod_inv_distrib]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_neg hp.le, neg_mul]
    have hprod_mul : (∏ j : Fin m, (-a j) ^ κ j) * (∏ j : Fin m, (p ^ (-μ j)) ^ κ j) =
        ∏ j : Fin m, (-a j * p ^ (-μ j)) ^ κ j := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
    rw [hpow_p]
    calc ((Nat.multinomial Finset.univ κ : ℝ) * (∏ j, (-a j) ^ κ j) /
            Real.Gamma (β + ∑ j, μ j * (κ j : ℝ))) *
          (p ^ (-β) * (∏ j, (p ^ (-μ j)) ^ κ j) * Real.Gamma (β + ∑ j, μ j * (κ j : ℝ)))
        = p ^ (-β) * ((Nat.multinomial Finset.univ κ : ℝ) *
            ((∏ j, (-a j) ^ κ j) * (∏ j, (p ^ (-μ j)) ^ κ j))) := by field_simp [hG_ne]
      _ = _ := by rw [hprod_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hexp := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin m))
    (fun j ↦ -a j * p ^ (-μ j)) k
  rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple k m] at hexp
  rw [← hexp]; simp_rw [neg_mul, Finset.sum_neg_distrib]

private lemma summable_integral_norm_mmlKernelLaplaceTerm {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {β p : ℝ} (hβ : 0 < β) {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hp : 0 < p) (hq : ∑ j : Fin m, a j * p ^ (-μ j) < 1) :
    Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖mmlKernelLaplaceTerm μ β p a k t‖ := by
  let q : ℝ := ∑ j : Fin m, a j * p ^ (-μ j)
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha j) (Real.rpow_nonneg hp.le _)) hq).mul_left (p ^ (-β)))
  rw [← show ∫ t in Ioi (0 : ℝ), mmlKernelLaplaceTerm μ β p (-a) k t = p ^ (-β) * q ^ k from by
    rw [integral_mmlKernelLaplaceTerm hμ hβ (-a) hp k]; simp [q]]
  refine setIntegral_mono_on (integrableOn_mmlKernelLaplaceTerm hμ hβ a hp k).norm
    (integrableOn_mmlKernelLaplaceTerm hμ hβ (-a) hp k) measurableSet_Ioi fun t ht ↦ ?_
  rw [Real.norm_eq_abs, mmlKernelLaplaceTerm_eq_on μ β p a k ht,
    mmlKernelLaplaceTerm_eq_on μ β p (-a) k ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ ↦ ?_)
  have habs_prod : |∏ j : Fin m, (-a j) ^ κ j| = ∏ j : Fin m, (- -a j) ^ κ j := by
    rw [Finset.abs_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_pow, abs_neg, abs_of_nonneg (ha j), neg_neg]
  rw [abs_mul, abs_div, abs_mul, Nat.abs_cast, habs_prod,
    abs_of_pos (Real.Gamma_pos_of_pos (add_sum_mul_pos hμ hβ κ)),
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _) (Real.exp_pos _))]; simp

/-- Half-line integrability of the damped multinomial Mittag-Leffler kernel for $\mu_j > 0$,
$\beta > 0$, $a_j \ge 0$, and $p > 0$ satisfying $\sum_{j=1}^m a_j p^{-\mu_j} < 1$. -/
theorem integrableOn_exp_neg_mul_multinomialMittagLefflerKernel {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {β p : ℝ} (hβ : 0 < β) {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hp : 0 < p) (hq : ∑ j : Fin m, a j * p ^ (-μ j) < 1) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * multinomialMittagLefflerKernel μ β t a)
      (Ioi 0) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0); let F := mmlKernelLaplaceTerm μ β p a
  have hF_int : ∀ k : ℕ, Integrable (F k) ν :=
    fun k ↦ integrableOn_mmlKernelLaplaceTerm hμ hβ a hp k
  have hae : (fun t : ℝ ↦ ‖Real.exp (-p * t) * multinomialMittagLefflerKernel μ β t a‖ₑ)
      ≤ᵐ[ν] fun t : ℝ ↦ ∑' k : ℕ, ‖F k t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [multinomialMittagLefflerKernel_def,
      ← (hasSum_multinomialMittagLeffler hμ β (fun j ↦ -a j * t ^ μ j)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun k ↦ F k t)
  refine ⟨((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_multinomialMittagLefflerKernel hμ β a)).aestronglyMeasurable
      measurableSet_Ioi, lt_of_le_of_lt (lintegral_mono_ae hae) ?_⟩
  rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
  have hl (k : ℕ) : ∫⁻ t, ‖F k t‖ₑ ∂ν = ‖∫ t, ‖F k t‖ ∂ν‖ₑ := by
    dsimp only [eNorm]; rw [lintegral_coe_eq_integral _ (hF_int k).norm, ENNReal.coe_nnreal_eq,
      coe_nnNorm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]; exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp
    (summable_integral_norm_mmlKernelLaplaceTerm hμ hβ ha hp hq).abs)).lt_top

/-- Exact unilateral Laplace transform of `Real.multinomialMittagLefflerKernel`:
for $\mu_j > 0$, $\beta > 0$, $a_j \ge 0$, and $p > 0$ with $\sum_{j=1}^m a_j p^{-\mu_j} < 1$,
$\int_0^\infty e^{-p t} \mathcal{F}_{\mu, \beta}(t; a)\,dt =
p^{-\beta} / (1 + \sum_{j=1}^m a_j p^{-\mu_j})$. -/
theorem integral_exp_neg_mul_multinomialMittagLefflerKernel {m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 < μ j) {β p : ℝ} (hβ : 0 < β) {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hp : 0 < p) (hq : ∑ j : Fin m, a j * p ^ (-μ j) < 1) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * multinomialMittagLefflerKernel μ β t a) =
      p ^ (-β) / (1 + ∑ j : Fin m, a j * p ^ (-μ j)) := by
  let q : ℝ := ∑ j : Fin m, a j * p ^ (-μ j)
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (Real.rpow_nonneg hp.le _)
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun k ↦ integrableOn_mmlKernelLaplaceTerm hμ hβ a hp k)
    (summable_integral_norm_mmlKernelLaplaceTerm hμ hβ ha hp hq)
  have hint_eq : (∫ t in Ioi (0 : ℝ),
      Real.exp (-p * t) * multinomialMittagLefflerKernel μ β t a) =
      ∫ t in Ioi (0 : ℝ), (∑' k : ℕ, mmlKernelLaplaceTerm μ β p a k t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [multinomialMittagLefflerKernel_def,
        ← (hasSum_multinomialMittagLeffler hμ β (fun j ↦ -a j * t ^ μ j)).tsum_eq,
        ← tsum_mul_left, ← tsum_mul_left]; rfl
  have hgeom := (hasSum_geometric_of_abs_lt_one (by rwa [abs_neg, abs_of_nonneg hq_nn] :
    |(-q)| < 1)).mul_left (p ^ (-β))
  rw [funext (integral_mmlKernelLaplaceTerm hμ hβ a hp)] at htsum
  rw [hint_eq, htsum.unique hgeom, div_eq_mul_inv]; ring

private lemma cpow_denom_slitPlane_ne_zero {m : ℕ} {μ : Fin m → ℝ}
    (hμ_pos : ∀ j, 0 < μ j) (hμ_le : ∀ j, μ j ≤ 1) {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    1 + ∑ j : Fin m, (a j : ℂ) * z ^ (μ j : ℂ) ≠ 0 := by
  intro h0; have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rcases lt_trichotomy z.im 0 with him_neg | him_zero | him_pos
  · have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr him_neg
    have him_j : ∀ j : Fin m, 0 < -((z ^ (μ j : ℂ)).im) := by
      intro j; rw [Complex.cpow_ofReal_im, ← mul_neg]
      refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _) ?_
      rw [← Real.sin_neg]
      have hsin_pos : 0 < -(z.arg * μ j) := by
        rw [← neg_mul]; exact mul_pos (neg_pos.mpr harg_neg) (hμ_pos j)
      exact Real.sin_pos_of_pos_of_lt_pi hsin_pos
        (by nlinarith [hμ_le j, harg_neg, Complex.neg_pi_lt_arg z])
    have him_sum : ∑ j : Fin m, a j * -((z ^ (μ j : ℂ)).im) = 0 := by
      have h1 := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_sum,
        Complex.im_ofReal_mul, Complex.zero_im] at h1
      simpa [← Finset.sum_neg_distrib, mul_neg] using congrArg Neg.neg h1
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (ha j) (him_j j).le).mp him_sum
    have ha0 : ∀ j, a j = 0 := fun j ↦
      (mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_right (him_j j).ne'
    simp [ha0] at h0
  · have hre_pos : 0 < z.re :=
      (Complex.mem_slitPlane_iff.mp hz).resolve_right (not_not.mpr him_zero)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him_zero
    have hre_eq : (1 + ∑ j : Fin m, (a j : ℂ) * z ^ (μ j : ℂ)).re =
        1 + ∑ j : Fin m, a j * z.re ^ μ j := by
      rw [Complex.add_re, Complex.one_re, Complex.re_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [hz_eq]
      rw [← Complex.ofReal_cpow hre_pos.le, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (ha j) (Real.rpow_nonneg hre_pos.le (μ j)),
      hre_eq, congrArg Complex.re h0, Complex.zero_re]
  · have harg_pos : 0 < z.arg := (Complex.arg_nonneg_iff.mpr him_pos.le).lt_of_ne'
      (fun h ↦ him_pos.ne' (Complex.arg_eq_zero_iff.mp h).2)
    have him_j : ∀ j : Fin m, 0 < (z ^ (μ j : ℂ)).im := fun j ↦
      Complex.im_cpow_ofReal_pos (mul_pos harg_pos (hμ_pos j))
        (by nlinarith [hμ_le j, Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')])
    have him_sum : ∑ j : Fin m, a j * (z ^ (μ j : ℂ)).im = 0 := by
      have h1 := congrArg Complex.im h0
      simpa [Complex.add_im, Complex.one_im, Complex.im_sum, Complex.im_ofReal_mul] using h1
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (ha j) (him_j j).le).mp him_sum
    have ha0 : ∀ j, a j = 0 := fun j ↦
      (mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_right (him_j j).ne'
    simp [ha0] at h0

private lemma im_cpow_div_denom_nonneg {m : ℕ} {μ : Fin m → ℝ} {β : ℝ}
    (hμ_pos : ∀ j, 0 < μ j) (hμβ : ∀ j, μ j ≤ β) (hβ_pos : 0 < β) (hβ : β ≤ 1)
    {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 ≤ (z ^ (β : ℂ) / (1 + ∑ j : Fin m, (a j : ℂ) * z ^ (μ j : ℂ))).im := by
  have hzim : 0 < z.im := hz
  have harg_pos : 0 < z.arg := (Complex.arg_nonneg_iff.mpr hzim.le).lt_of_ne'
    (fun h ↦ hzim.ne' (Complex.arg_eq_zero_iff.mp h).2)
  have harg_lt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hzim.ne')
  let N : ℂ := z ^ (β : ℂ); let D : ℂ := 1 + ∑ j : Fin m, (a j : ℂ) * z ^ (μ j : ℂ)
  rw [Complex.div_im, ← sub_div]; refine div_nonneg ?_ (Complex.normSq_nonneg D)
  have hN_im : 0 < N.im :=
    Complex.im_cpow_ofReal_pos (mul_pos harg_pos hβ_pos) (by nlinarith [hβ, harg_lt])
  have hsplit : N.im * D.re - N.re * D.im = N.im +
      ∑ j : Fin m, a j * (N.im * (z ^ (μ j : ℂ)).re - N.re * (z ^ (μ j : ℂ)).im) := by
    simp only [D, Complex.add_re, Complex.one_re, Complex.re_sum, Complex.add_im, Complex.one_im,
      zero_add, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_add,
      Finset.mul_sum, mul_one]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]; refine add_nonneg hN_im.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) ?_)
  have hdiff : N.im * (z ^ (μ j : ℂ)).re - N.re * (z ^ (μ j : ℂ)).im =
      ‖z‖ ^ β * ‖z‖ ^ μ j * Real.sin (z.arg * (β - μ j)) := by
    dsimp only [N]; rw [Complex.cpow_ofReal_re, Complex.cpow_ofReal_im, Complex.cpow_ofReal_re,
      Complex.cpow_ofReal_im, show z.arg * (β - μ j) = z.arg * β - z.arg * μ j by ring,
      Real.sin_sub]; ring
  rw [hdiff]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
    (Real.rpow_nonneg (norm_nonneg z) _))
    (Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg harg_pos.le (sub_nonneg.mpr (hμβ j)),
      by nlinarith [harg_lt, harg_pos, hβ, hμ_pos j]⟩)

/-- **Bazhlekova's Theorem 3.2 (Complete Monotonicity of Multinomial Mittag-Leffler Kernels)**:
for $m \ge 1$, $0 < \mu_j \le \beta \le 1$, and $a_j \ge 0$, the kernel
$t \mapsto t^{\beta - 1} E_{\mu, \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m})$ is completely
monotone on $(0, \infty)$. -/
theorem isCompletelyMonotoneOnIoi_multinomialMittagLefflerKernel {m : ℕ} (hm : 0 < m)
    {μ : Fin m → ℝ} {β : ℝ} {a : Fin m → ℝ} (hμ : ∀ j, 0 < μ j) (hμβ : ∀ j, μ j ≤ β)
    (hβ : β ≤ 1) (ha : ∀ j, 0 ≤ a j) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦ multinomialMittagLefflerKernel μ β t a) := by
  let j₀ : Fin m := ⟨0, hm⟩; have hβ_pos : 0 < β := (hμ j₀).trans_le (hμβ j₀)
  let f : ℝ → ℝ := fun p ↦ p ^ (-β) / (1 + ∑ j : Fin m, a j * p ^ (-μ j))
  let fInv : ℝ → ℝ := fun t ↦ t ^ β / (1 + ∑ j : Fin m, a j * t ^ μ j)
  let Ψ : ℂ → ℂ := fun z ↦ z ^ (β : ℂ) / (1 + ∑ j : Fin m, (a j : ℂ) * z ^ (μ j : ℂ))
  have hΨ_ana : AnalyticOnNhd ℂ Ψ Complex.slitPlane :=
    (DifferentiableOn.div (differentiableOn_id.cpow_const fun _ hz ↦ hz)
      ((differentiableOn_const _).add (DifferentiableOn.fun_sum fun j _ ↦
        (differentiableOn_id.cpow_const fun _ hz ↦ hz).const_mul _))
      (fun _ hz ↦ cpow_denom_slitPlane_ne_zero hμ (fun j ↦ (hμβ j).trans hβ) ha hz)).analyticOnNhd
      Complex.isOpen_slitPlane
  have hΨ_real : ∀ t : ℝ, 0 < t → Ψ (t : ℂ) = (fInv t : ℂ) := fun t ht ↦ by
    dsimp only [Ψ, fInv]; rw [← Complex.ofReal_cpow ht.le]
    have hsum : (∑ j : Fin m, (a j : ℂ) * (t : ℂ) ^ (μ j : ℂ)) =
        ((∑ j : Fin m, a j * t ^ μ j : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.ofReal_cpow ht.le]
    rw [hsum]; push_cast; rfl
  obtain ⟨hCBF, hCBF_is, hCBF_eq⟩ :=
    TauCeti.exists_isCompleteBernsteinFunction_eqOn_of_analyticOnNhd hΨ_ana hΨ_real
      (fun _ hz ↦ im_cpow_div_denom_nonneg hμ hμβ hβ_pos hβ ha hz)
      (fun t ht ↦ div_nonneg (Real.rpow_nonneg ht.le _) (add_nonneg zero_le_one
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (Real.rpow_nonneg ht.le _))))
  have hfInv_comp : EqOn hCBF (fun t ↦ f t⁻¹) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht; rw [hCBF_eq ht]; dsimp only [fInv, f]
    simp_rw [Real.inv_rpow ht0.le, Real.rpow_neg ht0.le, inv_inv]
  obtain ⟨a_st, b_st, ν, hrep⟩ := TauCeti.isStieltjesFunction_iff.mp
    (TauCeti.isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_comp_inv.mpr
      ⟨hCBF, hCBF_is, hfInv_comp⟩)
  have hb_zero : (b_st : ℝ) = 0 := by
    have hlim_rep : Tendsto f atTop (𝓝 (b_st : ℝ)) := by
      have h1 : Tendsto (fun p : ℝ ↦ (a_st : ℝ) / p + (b_st : ℝ) +
          ∫ x : ℝ≥0, (p + (x : ℝ))⁻¹ ∂ν) atTop (𝓝 (0 + (b_st : ℝ) + 0)) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).add
          (TauCeti.tendsto_integral_inv_add_atTop_nhds_zero hrep.integrable_weight)
      rw [zero_add, add_zero] at h1
      exact h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hp ↦
        (hrep.eq_div_add_add_integral_inv_add hp).symm)
    exact tendsto_nhds_unique hlim_rep (squeeze_zero'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun p hp ↦ div_nonneg (Real.rpow_nonneg hp.le _)
        (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (ha j) (Real.rpow_nonneg hp.le _))))
      (eventually_gt_atTop (0 : ℝ) |>.mono fun p hp ↦ div_le_self (Real.rpow_nonneg hp.le _)
        (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
          mul_nonneg (ha j) (Real.rpow_nonneg hp.le (-(μ j)))]))
      (tendsto_rpow_neg_atTop hβ_pos))
  obtain ⟨g, hg_cm, hg_int, hg_eq⟩ := hrep.exists_isCompletelyMonotoneOnIoi
  let S : ℝ := ∑ j : Fin m, a j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ ha j
  let μ_min : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨j₀⟩) μ
  have hμ_min : 0 < μ_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hμ j
  let p₀ : ℝ := max 1 ((2 * S + 2) ^ μ_min⁻¹)
  have hp₀_pos : 0 < p₀ := by linarith [le_max_left 1 ((2 * S + 2) ^ μ_min⁻¹)]
  have hq_le : ∀ p : ℝ, p₀ ≤ p → ∑ j : Fin m, a j * p ^ (-μ j) < 1 := by
    intro p hp; have hp1 : 1 ≤ p := (le_max_left _ _).trans hp
    have hp_pow : p ^ (-μ_min) ≤ (2 * S + 2)⁻¹ := by
      have h1 : p ^ (-μ_min) ≤ ((2 * S + 2) ^ μ_min⁻¹) ^ (-μ_min) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (Real.rpow_nonneg (by positivity) _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by positivity) _) _)
          (Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) ((le_max_right _ _).trans hp)
            hμ_min.le)
      rwa [← Real.rpow_mul (by positivity), mul_neg, inv_mul_cancel₀ hμ_min.ne',
        Real.rpow_neg_one] at h1
    calc ∑ j : Fin m, a j * p ^ (-μ j)
        ≤ ∑ j : Fin m, a j * p ^ (-μ_min) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1
            (neg_le_neg (Finset.inf'_le _ (Finset.mem_univ j)))) (ha j)
      _ ≤ S * (2 * S + 2)⁻¹ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_left hp_pow hS
      _ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  refine hg_cm.congr (eq_of_laplace_eq_of_continuousOn
    (continuousOn_multinomialMittagLefflerKernel hμ β a) hg_cm.contDiffOn.continuousOn ?_
    (hg_int p₀ hp₀_pos) fun p hp ↦ ?_)
  · simpa only [neg_mul] using integrableOn_exp_neg_mul_multinomialMittagLefflerKernel
      hμ hβ_pos ha hp₀_pos (hq_le p₀ le_rfl)
  · have hp_pos : 0 < p := hp₀_pos.trans_le hp
    have hint_g := hg_eq p hp_pos; rw [hb_zero, zero_add] at hint_g; simp_rw [← neg_mul] at hint_g ⊢
    rw [integral_exp_neg_mul_multinomialMittagLefflerKernel hμ hβ_pos ha hp_pos (hq_le p hp),
      ← hint_g]

/-- Nonnegativity of `Real.multinomialMittagLefflerKernel` on $(0, \infty)$ under Bazhlekova's
conditions $m \ge 1$, $0 < \mu_j \le \beta \le 1$, and $a_j \ge 0$. -/
theorem multinomialMittagLefflerKernel_nonneg {m : ℕ} (hm : 0 < m) {μ : Fin m → ℝ}
    {β t : ℝ} {a : Fin m → ℝ} (hμ : ∀ j, 0 < μ j) (hμβ : ∀ j, μ j ≤ β) (hβ : β ≤ 1)
    (ha : ∀ j, 0 ≤ a j) (ht : 0 < t) :
    0 ≤ multinomialMittagLefflerKernel μ β t a :=
  (isCompletelyMonotoneOnIoi_multinomialMittagLefflerKernel hm hμ hμβ hβ ha).nonneg ht

/-- Nonnegativity of $E_{\mu, \beta}(-a_1 t^{\mu_1}, \dots, -a_m t^{\mu_m})$ for all $t > 0$
under Bazhlekova's conditions $m \ge 1$, $0 < \mu_j \le \beta \le 1$, and $a_j \ge 0$. -/
theorem multinomialMittagLeffler_neg_rpow_nonneg {m : ℕ} (hm : 0 < m) {μ : Fin m → ℝ}
    {β t : ℝ} {a : Fin m → ℝ} (hμ : ∀ j, 0 < μ j) (hμβ : ∀ j, μ j ≤ β) (hβ : β ≤ 1)
    (ha : ∀ j, 0 ≤ a j) (ht : 0 < t) :
    0 ≤ multinomialMittagLeffler μ β (fun j ↦ -a j * t ^ μ j) := by
  have hker := multinomialMittagLefflerKernel_nonneg hm hμ hμβ hβ ha ht
  rw [multinomialMittagLefflerKernel_def] at hker
  exact nonneg_of_mul_nonneg_right hker (Real.rpow_pos_of_pos ht _)

end Real
