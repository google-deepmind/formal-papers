module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Data.Nat.Choose.Multinomial

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Multivariate Mittag-Leffler Functions and Their Unilateral Laplace Transforms

Develops the complex and real $n$-variable (Luchko--Gorenflo) Mittag-Leffler functions
$$E_{(a_1, \dots, a_n), b}(z_1, \dots, z_n)
  = \sum_{k=0}^\infty \sum_{\substack{l \in \mathbb{N}^n \\ \sum_i l_i = k}}
    \frac{k!}{\prod_i l_i!} \frac{\prod_i z_i^{l_i}}{\Gamma\bigl(b + \sum_i a_i l_i\bigr)},$$
establishing origin and low-arity reductions (including the exact arity-$1$ bridge to
`Complex.mittagLeffler` and `Real.mittagLeffler`), coordinate projections and permutation
invariance, uniform absolute convergence on bounded sets for $\mathrm{Re}(a_i) > 0$, global
continuity on $\mathbb{C}^n$ and $\mathbb{R}^n$, strict positivity on $[0, \infty)^n$, continuity of
fractional power kernels on $(0, \infty)$ and $[0, \infty)$, exact unilateral Laplace transforms on
$\sum_i |c_i| s^{-a_i} < 1$, leading-order rational resolvent specializations in general arity
$m + 1$ as well as concrete arities $2$, $3$, and $4$, and bivariate evaluation and
convergence-abscissa sharpness witnesses.

## Main declarations

* `Complex.multiMittagLeffler`, `Real.multiMittagLeffler`: complex and real $n$-variable
  Mittag-Leffler functions.
* `Complex.multiMittagLeffler_zero`, `Real.multiMittagLeffler_zero`,
  `Complex.multiMittagLeffler_fin_zero`, `Real.multiMittagLeffler_fin_zero`,
  `Complex.multiMittagLeffler_fin_one`, `Real.multiMittagLeffler_fin_one`,
  `Complex.multiMittagLeffler_snoc_zero`, `Real.multiMittagLeffler_snoc_zero`,
  `Complex.multiMittagLeffler_comp_equiv`, `Real.multiMittagLeffler_comp_equiv`,
  `Complex.multiMittagLeffler_ones_one`, `Real.multiMittagLeffler_ones_one`,
  `Complex.ofReal_multiMittagLeffler`: origin, arity, coordinate-projection, permutation,
  exponential, and real-coercion identities.
* `Complex.exists_summable_bound_multiMittagLeffler`,
  `Complex.summable_sum_norm_multiMittagLeffler_term`, `Complex.hasSum_multiMittagLeffler`,
  `Real.summable_sum_norm_multiMittagLeffler_term`, `Real.hasSum_multiMittagLeffler`,
  `Real.multiMittagLeffler_pos`, `Complex.continuous_multiMittagLeffler`,
  `Real.continuous_multiMittagLeffler`, `Real.continuousOn_rpow_mul_multiMittagLeffler_Ioi`,
  `Real.continuousOn_rpow_mul_multiMittagLeffler_Ici`: uniform absolute convergence, positivity, and
  continuity API.
* `Real.integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler`,
  `Real.integral_exp_neg_mul_rpow_mul_multiMittagLeffler`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_multiMittagLeffler`,
  `LaplaceTransform.laplaceTransform_ofReal_rpow_mul_multiMittagLeffler`: general $n$-variable
  half-line integrability and unilateral Laplace transforms.
* `LaplaceTransform.realLaplaceTransform_rpow_mul_multiMittagLeffler_snoc`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_multiMittagLeffler_fin_two`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_multiMittagLeffler_fin_three`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_multiMittagLeffler_fin_four`: leading-order
  $(m + 1)$-, $2$-, $3$-, and $4$-variable rational resolvent Laplace transforms (with half-line
  `IntegrableOn` companions).
* `Real.multiMittagLeffler_bivariate_exp_example`,
  `LaplaceTransform.realLaplaceTransform_multiMittagLeffler_bivariate_example`,
  `Real.not_integrableOn_multiMittagLeffler_abscissa_counterexample`,
  `LaplaceTransform.realLaplaceTransform_multiMittagLeffler_abscissa_ne`,
  `Real.not_integrableOn_multiMittagLeffler_ones_counterexample`,
  `LaplaceTransform.realLaplaceTransform_multiMittagLeffler_ones_ne`: bivariate evaluation and
  convergence-abscissa sharpness witnesses.

## References

* Sachin Bhalekar, Madhuri Patil, *Can we split fractional derivative while analyzing fractional
  differential equations?*, arXiv:1901.02189 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Nat Real Topology

/-! ### Private Multinomial and Multi-Index Helpers -/

private lemma multinomial_univ_zero {n : ℕ} :
    Nat.multinomial (Finset.univ : Finset (Fin n)) 0 = 1 := by
  have h := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) 0
  simpa using h

private lemma piAntidiag_univ_fin_one (k : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 1)) k = {fun _ ↦ k} := by
  ext l
  simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_univ, imp_true_iff, and_true,
    Finset.mem_singleton, funext_iff, Fin.forall_fin_one]

private lemma multinomial_univ_snoc_zero {m : ℕ} (l : Fin m → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin (m + 1))) (Fin.snoc l 0) =
      Nat.multinomial (Finset.univ : Finset (Fin m)) l := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (m + 1))) (Fin.snoc l 0)
  have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin m)) l
  rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc] at h1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.factorial_zero, mul_one, add_zero] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (l i))
    (h1.trans h2.symm)

private lemma multinomial_univ_comp_equiv {n : ℕ} (σ : Fin n ≃ Fin n) (l : Fin n → ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin n)) (l ∘ σ) =
      Nat.multinomial (Finset.univ : Finset (Fin n)) l := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) (l ∘ σ)
  have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) l
  have hp : (∏ i : Fin n, (l (σ i))!) = ∏ i : Fin n, (l i)! :=
    Fintype.prod_equiv σ (fun i ↦ (l (σ i))!) (fun i ↦ (l i)!) fun _ ↦ rfl
  have hs : (∑ i : Fin n, l (σ i)) = ∑ i : Fin n, l i :=
    Fintype.sum_equiv σ (fun i ↦ l (σ i)) (fun i ↦ l i) fun _ ↦ rfl
  dsimp only [Function.comp_def] at h1
  rw [hp, hs] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (l i))
    (h1.trans h2.symm)

namespace Complex

/-! ### Complex Definitions, Origin Evaluations, Arity Reductions, and Symmetries -/

/-- Multivariate complex Mittag-Leffler function
$E_{(a_1, \dots, a_n), b}(z_1, \dots, z_n) = \sum_{k=0}^\infty \sum_{\substack{l \in \mathbb{N}^n \\
\sum_i l_i = k}} \frac{k!}{\prod_i l_i!} \frac{\prod_i z_i^{l_i}}{\Gamma(b + \sum_i a_i l_i)}$. -/
noncomputable def multiMittagLeffler {n : ℕ} (a : Fin n → ℂ) (b : ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑' k : ℕ, ∑ l ∈ Finset.piAntidiag Finset.univ k,
    (Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, z i ^ l i) /
      Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ))

/-- Definitional unfolding of `Complex.multiMittagLeffler`. -/
lemma multiMittagLeffler_def {n : ℕ} (a : Fin n → ℂ) (b : ℂ) (z : Fin n → ℂ) :
    multiMittagLeffler a b z = ∑' k : ℕ, ∑ l ∈ Finset.piAntidiag Finset.univ k,
      (Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, z i ^ l i) /
        Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ)) := rfl

/-- Origin value $E_{(a_1, \dots, a_n), b}(0, \dots, 0) = \Gamma(b)^{-1}$. -/
@[simp, grind =]
theorem multiMittagLeffler_zero {n : ℕ} (a : Fin n → ℂ) (b : ℂ) :
    multiMittagLeffler a b 0 = (Complex.Gamma b)⁻¹ := by
  rw [multiMittagLeffler_def, tsum_eq_single 0]
  · simp [multinomial_univ_zero, one_div]
  · intro k hk
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hsum : ∑ i : Fin n, l i ≠ 0 := by rwa [(Finset.mem_piAntidiag.mp hl).1]
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hprod : (∏ j : Fin n, (0 : ℂ) ^ l j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    simp [hprod]

/-- Arity-zero reduction $E_{(), b}(z) = \Gamma(b)^{-1}$. -/
@[simp, grind =]
theorem multiMittagLeffler_fin_zero (a : Fin 0 → ℂ) (b : ℂ) (z : Fin 0 → ℂ) :
    multiMittagLeffler a b z = (Complex.Gamma b)⁻¹ := by
  rw [Subsingleton.elim z 0, multiMittagLeffler_zero]

/-- Arity-one reduction $E_{(a_0), b}(z_0) = E_{a_0, b}(z_0)$ to `Complex.mittagLeffler`. -/
@[simp, grind =]
theorem multiMittagLeffler_fin_one (a : Fin 1 → ℂ) (b : ℂ) (z : Fin 1 → ℂ) :
    multiMittagLeffler a b z = mittagLeffler (a 0) b (z 0) := by
  rw [multiMittagLeffler_def, mittagLeffler_def]
  congr 1; ext k
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [piAntidiag_univ_fin_one, Finset.sum_singleton, huniv, Nat.multinomial_singleton]
  simp [add_comm]

/-- Trailing-zero coordinate projection
$E_{(a_1, \dots, a_m, a_{\mathrm{last}}), b}(z_1, \dots, z_m, 0)
= E_{(a_1, \dots, a_m), b}(z_1, \dots, z_m)$. -/
@[simp, grind =]
theorem multiMittagLeffler_snoc_zero {m : ℕ} (a : Fin m → ℂ) (a_last b : ℂ) (z : Fin m → ℂ) :
    multiMittagLeffler (Fin.snoc a a_last) b (Fin.snoc z 0) = multiMittagLeffler a b z := by
  rw [multiMittagLeffler_def, multiMittagLeffler_def]
  congr 1; ext k
  have hsub : (∑ l ∈ Finset.piAntidiag Finset.univ k,
      (Nat.multinomial Finset.univ l : ℂ) *
        (∏ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ ℂ) z 0 i ^ l i) /
        Complex.Gamma (b + ∑ i : Fin (m + 1),
          Fin.snoc (α := fun _ ↦ ℂ) a a_last i * (l i : ℂ))) =
      ∑ l ∈ {l ∈ Finset.piAntidiag Finset.univ k | l (Fin.last m) = 0},
        (Nat.multinomial Finset.univ l : ℂ) *
          (∏ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ ℂ) z 0 i ^ l i) /
          Complex.Gamma (b + ∑ i : Fin (m + 1),
            Fin.snoc (α := fun _ ↦ ℂ) a a_last i * (l i : ℂ)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnot ↦ ?_).symm
    have hne : l (Fin.last m) ≠ 0 := fun h0 ↦ hnot (Finset.mem_filter.mpr ⟨hl, h0⟩)
    have hp : (∏ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ ℂ) z 0 i ^ l i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) (by simp [zero_pow hne])
    simp [hp]
  rw [hsub]
  refine Finset.sum_bij' (fun l _ ↦ Fin.init l) (fun l' _ ↦ Fin.snoc l' 0) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hl_ad, hl_last⟩
    have hsum := (Finset.mem_piAntidiag.mp hl_ad).1
    rw [Fin.sum_univ_castSucc, hl_last, add_zero] at hsum
    exact Finset.mem_piAntidiag.mpr ⟨hsum, fun i _ ↦ Finset.mem_univ i⟩
  · intro l' hl'
    have hsum := (Finset.mem_piAntidiag.mp hl').1
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩,
      by simp⟩
    rw [Fin.sum_univ_castSucc]; simpa using hsum
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨_, hl_last⟩
    simpa [hl_last] using Fin.snoc_init_self l
  · intro l' _; simp
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨_, hl_last⟩
    have h_eq : l = Fin.snoc (Fin.init l) 0 := by
      simpa [hl_last] using (Fin.snoc_init_self l).symm
    conv_lhs => rw [h_eq]
    rw [multinomial_univ_snoc_zero, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    simp [Fin.init]

/-- Simultaneous permutation invariance of `Complex.multiMittagLeffler`. -/
theorem multiMittagLeffler_comp_equiv {n : ℕ} (σ : Fin n ≃ Fin n) (a : Fin n → ℂ) (b : ℂ)
    (z : Fin n → ℂ) :
    multiMittagLeffler (a ∘ σ) b (z ∘ σ) = multiMittagLeffler a b z := by
  rw [multiMittagLeffler_def, multiMittagLeffler_def]
  congr 1; ext k
  refine Finset.sum_bij' (fun l _ ↦ l ∘ σ.symm) (fun l' _ ↦ l' ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have hsum := (Finset.mem_piAntidiag.mp hl).1
    refine Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    have heq : (∑ i : Fin n, l (σ.symm i)) = ∑ i : Fin n, l i :=
      Fintype.sum_equiv σ.symm (fun i ↦ l (σ.symm i)) l fun _ ↦ rfl
    exact heq.trans hsum
  · intro l' hl'
    have hsum := (Finset.mem_piAntidiag.mp hl').1
    refine Finset.mem_piAntidiag.mpr ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    have heq : (∑ i : Fin n, l' (σ i)) = ∑ i : Fin n, l' i :=
      Fintype.sum_equiv σ (fun i ↦ l' (σ i)) l' fun _ ↦ rfl
    exact heq.trans hsum
  · intro l _; ext i; simp
  · intro l' _; ext i; simp
  · intro l _
    have hm : Nat.multinomial (Finset.univ : Finset (Fin n)) l =
        Nat.multinomial (Finset.univ : Finset (Fin n)) (l ∘ σ.symm) := by
      have h := multinomial_univ_comp_equiv σ (l ∘ σ.symm)
      have hcomp : (l ∘ σ.symm) ∘ σ = l := by ext i; simp
      rwa [hcomp] at h
    have hp : (∏ i : Fin n, z (σ i) ^ l i) = ∏ i : Fin n, z i ^ l (σ.symm i) :=
      Fintype.prod_equiv σ (fun i ↦ z (σ i) ^ l i) (fun i ↦ z i ^ l (σ.symm i)) fun i ↦ by simp
    have hs : (∑ i : Fin n, a (σ i) * (l i : ℂ)) = ∑ i : Fin n, a i * (l (σ.symm i) : ℂ) :=
      Fintype.sum_equiv σ (fun i ↦ a (σ i) * (l i : ℂ))
        (fun i ↦ a i * (l (σ.symm i) : ℂ)) fun i ↦ by simp
    dsimp only [Function.comp_def] at hm ⊢
    rw [hm, hp, hs]

/-- Coordinate swap symmetry for bivariate `Complex.multiMittagLeffler`. -/
theorem multiMittagLeffler_swap (a₁ a₂ b z₁ z₂ : ℂ) :
    multiMittagLeffler ![a₁, a₂] b ![z₁, z₂] = multiMittagLeffler ![a₂, a₁] b ![z₂, z₁] := by
  have ha : ![a₂, a₁] ∘ Equiv.swap (0 : Fin 2) 1 = ![a₁, a₂] := by ext i; fin_cases i <;> rfl
  have hz : ![z₂, z₁] ∘ Equiv.swap (0 : Fin 2) 1 = ![z₁, z₂] := by ext i; fin_cases i <;> rfl
  rw [← ha, ← hz, multiMittagLeffler_comp_equiv]

/-- Multivariate exponential reduction $E_{(1, \dots, 1), 1}(z_1, \dots, z_n) =
\exp(\sum_i z_i)$. -/
@[simp, grind =]
theorem multiMittagLeffler_ones_one {n : ℕ} (z : Fin n → ℂ) :
    multiMittagLeffler (fun _ ↦ 1) 1 z = Complex.exp (∑ i : Fin n, z i) := by
  rw [← mittagLeffler_one_one, multiMittagLeffler_def, mittagLeffler_def]
  congr 1; ext k
  have hterm (l : Fin n → ℕ) (hl : l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) :
      (Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, z i ^ l i) /
        Complex.Gamma (1 + ∑ i : Fin n, 1 * (l i : ℂ)) =
      ((Nat.multinomial Finset.univ l : ℂ) * ∏ i : Fin n, z i ^ l i) /
        Complex.Gamma (1 * (k : ℂ) + 1) := by
    have hk : (∑ i : Fin n, (l i : ℂ)) = (k : ℂ) := by
      exact_mod_cast (Finset.mem_piAntidiag.mp hl).1
    simp [hk, add_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_pow_eq_sum_piAntidiag]

end Complex

namespace Real

/-! ### Real Definitions, Origin Evaluations, Arity Reductions, and Symmetries -/

/-- Multivariate real Mittag-Leffler function, defined as the real part of
`Complex.multiMittagLeffler` along $\mathbb{R}^n \hookrightarrow \mathbb{C}^n$. -/
noncomputable def multiMittagLeffler {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Complex.multiMittagLeffler (fun i ↦ (a i : ℂ)) (b : ℂ) (fun i ↦ (x i : ℂ))).re

/-- Definitional unfolding of `Real.multiMittagLeffler`. -/
lemma multiMittagLeffler_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    multiMittagLeffler a b x =
      (Complex.multiMittagLeffler (fun i ↦ (a i : ℂ)) (b : ℂ) (fun i ↦ (x i : ℂ))).re := rfl

/-- Real origin value $E_{(a_1, \dots, a_n), b}(0, \dots, 0) = \Gamma(b)^{-1}$. -/
@[simp, grind =]
theorem multiMittagLeffler_zero {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    multiMittagLeffler a b 0 = (Real.Gamma b)⁻¹ := by
  have hz : (fun i : Fin n ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ)) = 0 := by ext i; simp
  rw [multiMittagLeffler_def, hz, Complex.multiMittagLeffler_zero, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Real arity-zero reduction $E_{(), b}(x) = \Gamma(b)^{-1}$. -/
@[simp, grind =]
theorem multiMittagLeffler_fin_zero (a : Fin 0 → ℝ) (b : ℝ) (x : Fin 0 → ℝ) :
    multiMittagLeffler a b x = (Real.Gamma b)⁻¹ := by
  rw [Subsingleton.elim x 0, multiMittagLeffler_zero]

/-- Real arity-one reduction $E_{(a_0), b}(x_0) = E_{a_0, b}(x_0)$ to `Real.mittagLeffler`. -/
@[simp, grind =]
theorem multiMittagLeffler_fin_one (a : Fin 1 → ℝ) (b : ℝ) (x : Fin 1 → ℝ) :
    multiMittagLeffler a b x = mittagLeffler (a 0) b (x 0) := by
  rw [multiMittagLeffler_def, Complex.multiMittagLeffler_fin_one, mittagLeffler_def]

/-- Real trailing-zero coordinate projection
$E_{(a_1, \dots, a_m, a_{\mathrm{last}}), b}(x_1, \dots, x_m, 0)
= E_{(a_1, \dots, a_m), b}(x_1, \dots, x_m)$. -/
@[simp, grind =]
theorem multiMittagLeffler_snoc_zero {m : ℕ} (a : Fin m → ℝ) (a_last b : ℝ) (x : Fin m → ℝ) :
    multiMittagLeffler (Fin.snoc a a_last) b (Fin.snoc x 0) = multiMittagLeffler a b x := by
  have ha : (fun i : Fin (m + 1) ↦ (Fin.snoc (α := fun _ ↦ ℝ) a a_last i : ℂ)) =
      Fin.snoc (α := fun _ ↦ ℂ) (fun j ↦ (a j : ℂ)) (a_last : ℂ) := by
    ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  have hx : (fun i : Fin (m + 1) ↦ (Fin.snoc (α := fun _ ↦ ℝ) x 0 i : ℂ)) =
      Fin.snoc (α := fun _ ↦ ℂ) (fun j ↦ (x j : ℂ)) 0 := by
    ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  rw [multiMittagLeffler_def, ha, hx, Complex.multiMittagLeffler_snoc_zero, multiMittagLeffler_def]

/-- Simultaneous permutation invariance of `Real.multiMittagLeffler`. -/
theorem multiMittagLeffler_comp_equiv {n : ℕ} (σ : Fin n ≃ Fin n) (a : Fin n → ℝ) (b : ℝ)
    (x : Fin n → ℝ) :
    multiMittagLeffler (a ∘ σ) b (x ∘ σ) = multiMittagLeffler a b x := by
  rw [multiMittagLeffler_def, multiMittagLeffler_def]
  exact congrArg Complex.re
    (Complex.multiMittagLeffler_comp_equiv σ (fun i ↦ (a i : ℂ)) (b : ℂ) (fun i ↦ (x i : ℂ)))

/-- Coordinate swap symmetry for bivariate `Real.multiMittagLeffler`. -/
theorem multiMittagLeffler_swap (a₁ a₂ b x₁ x₂ : ℝ) :
    multiMittagLeffler ![a₁, a₂] b ![x₁, x₂] = multiMittagLeffler ![a₂, a₁] b ![x₂, x₁] := by
  have ha : ![a₂, a₁] ∘ Equiv.swap (0 : Fin 2) 1 = ![a₁, a₂] := by ext i; fin_cases i <;> rfl
  have hx : ![x₂, x₁] ∘ Equiv.swap (0 : Fin 2) 1 = ![x₁, x₂] := by ext i; fin_cases i <;> rfl
  rw [← ha, ← hx, multiMittagLeffler_comp_equiv]

end Real

namespace Complex

/-! ### Coercion Bridge, Uniform Absolute Convergence, and Global Continuity -/

private lemma ofReal_multiMittagLeffler_term {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ)
    (k : ℕ) :
    ((∑ l ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, x i ^ l i) /
          Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)) : ℝ) : ℂ) =
      ∑ l ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, (x i : ℂ) ^ l i) /
          Complex.Gamma ((b : ℂ) + ∑ i : Fin n, (a i : ℂ) * (l i : ℂ)) := by
  push_cast
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hG : (Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)) : ℂ) =
      Complex.Gamma ((b : ℂ) + ∑ i : Fin n, (a i : ℂ) * (l i : ℂ)) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [hG]

/-- Real coercion identity `(Real.multiMittagLeffler a b x : ℂ) =
Complex.multiMittagLeffler ...`. -/
@[simp, norm_cast]
theorem ofReal_multiMittagLeffler {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    (Real.multiMittagLeffler a b x : ℂ) =
      multiMittagLeffler (fun i ↦ (a i : ℂ)) (b : ℂ) (fun i ↦ (x i : ℂ)) := by
  have hval : multiMittagLeffler (fun i ↦ (a i : ℂ)) (b : ℂ) (fun i ↦ (x i : ℂ)) =
      ((∑' k : ℕ, ∑ l ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, x i ^ l i) /
          Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)) : ℝ) : ℂ) := by
    rw [multiMittagLeffler_def, ← funext (ofReal_multiMittagLeffler_term a b x),
      Complex.ofReal_tsum]
  rw [Real.multiMittagLeffler_def, hval, Complex.ofReal_re]

private lemma eventually_pow_le_norm_Gamma_multi {n : ℕ} (hn : 0 < n) {a : Fin n → ℂ}
    (ha : ∀ i, 0 < (a i).re) (b : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ k : ℕ in atTop, ∀ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      (2 * R + 2) ^ k ≤ ‖Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ))‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let a_min : ℝ := Finset.univ.inf' hne fun i ↦ (a i).re
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ ha i
  let a_max : ℝ := Finset.univ.sup' hne fun i ↦ ‖a i‖
  have ha_max_nonneg : 0 ≤ a_max :=
    (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖a i‖) (Finset.mem_univ ⟨0, hn⟩))
  let A : ℝ := a_min / 2
  have hA : 0 < A := half_pos ha_min_pos
  let K : ℝ := (π + 1) * (a_max + ‖b‖ + 1) + Real.log (2 * R + 2) + 4
  let rseq : ℕ → ℝ := fun k ↦ b.re + a_min * (k : ℝ)
  have hr_top : Tendsto rseq atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop' ha_min_pos)
  have hr_log : Tendsto (fun k : ℕ ↦ Real.log (rseq k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hr_top
  have hlin : ∀ᶠ k : ℕ in atTop, A * (k : ℝ) ≤ rseq k - 1 / 2 := by
    have hdiff : Tendsto (fun k : ℕ ↦ A * (k : ℝ) + (b.re - 1 / 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop' hA).atTop_add tendsto_const_nhds
    filter_upwards [hdiff.eventually_ge_atTop 0] with k hk
    dsimp only [A, rseq] at hk ⊢; linarith
  filter_upwards [eventually_ge_atTop 1, hr_top.eventually_ge_atTop 1,
    hr_log.eventually_ge_atTop (K / A), hlin] with k hk1 hr1 hlog hre_lin l hl
  let s : ℂ := b + ∑ i : Fin n, a i * (l i : ℂ)
  have hl_sum : (∑ i : Fin n, (l i : ℝ)) = (k : ℝ) := by
    exact_mod_cast (Finset.mem_piAntidiag.mp hl).1
  have hs_re : rseq k ≤ s.re := by
    have hre : s.re = b.re + ∑ i : Fin n, (a i).re * (l i : ℝ) := by simp [s]
    have hsum_le : a_min * (k : ℝ) ≤ ∑ i : Fin n, (a i).re * (l i : ℝ) := by
      rw [← hl_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le (fun j ↦ (a j).re) (Finset.mem_univ i)) (Nat.cast_nonneg _)
    rw [hre]; dsimp only [rseq]; linarith
  have hs_pos : 0 < s.re := lt_of_lt_of_le zero_lt_one (hr1.trans hs_re)
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  have hnorm1 : 1 ≤ ‖s‖ := (hr1.trans hs_re).trans (Complex.re_le_norm s)
  have hst : |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
      Real.log (2 * π) / 2)| < 1 / (6 * ‖s‖) := by
    rw [← TauCeti.stirlingRemainder_re (Complex.mem_slitPlane_iff.mpr (Or.inl hs_pos))]
    exact (Complex.abs_re_le_norm _).trans_lt
      (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hs_pos.le hs_ne)
  have herr : 1 / (6 * ‖s‖) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hsn_le : ‖s‖ ≤ (a_max + ‖b‖ + 1) * (k : ℝ) := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hsum_norm : ‖∑ i : Fin n, a i * (l i : ℂ)‖ ≤ a_max * (k : ℝ) := by
      calc ‖∑ i : Fin n, a i * (l i : ℂ)‖
          ≤ ∑ i : Fin n, ‖a i * (l i : ℂ)‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖a i‖ * (l i : ℝ) := by simp
        _ ≤ ∑ i : Fin n, a_max * (l i : ℝ) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i))
              (Nat.cast_nonneg _)
        _ = a_max * (k : ℝ) := by rw [← Finset.mul_sum, hl_sum]
    calc ‖s‖ ≤ ‖b‖ + ‖∑ i : Fin n, a i * (l i : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖b‖ + a_max * (k : ℝ) := by linarith
      _ ≤ (a_max + ‖b‖ + 1) * (k : ℝ) := by nlinarith [norm_nonneg b]
  have him_arg : |s.im * s.arg| ≤ π * ‖s‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (Complex.abs_arg_le_pi _) (Complex.abs_im_le_norm _)
      (abs_nonneg _) Real.pi_nonneg
  have hlog_s : K / A ≤ Real.log ‖s‖ :=
    hlog.trans (Real.log_le_log (by linarith) (hs_re.trans (Complex.re_le_norm s)))
  have hmain : K * (k : ℝ) ≤ (s.re - 1 / 2) * Real.log ‖s‖ := by
    calc K * (k : ℝ) = (K / A) * (A * (k : ℝ)) := by field_simp [hA.ne']
      _ ≤ Real.log ‖s‖ * (s.re - 1 / 2) := mul_le_mul hlog_s (hre_lin.trans (by linarith))
          (by positivity) (Real.log_nonneg hnorm1)
      _ = (s.re - 1 / 2) * Real.log ‖s‖ := mul_comm _ _
  have hlogG : (k : ℝ) * Real.log (2 * R + 2) ≤ Real.log ‖Complex.Gamma s‖ := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
      div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
    have hpi1 : (π + 1) * ‖s‖ ≤ ((π + 1) * (a_max + ‖b‖ + 1)) * (k : ℝ) := by
      calc (π + 1) * ‖s‖ ≤ (π + 1) * ((a_max + ‖b‖ + 1) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsn_le (by positivity)
        _ = ((π + 1) * (a_max + ‖b‖ + 1)) * (k : ℝ) := (mul_assoc _ _ _).symm
    have hlow := (abs_lt.mp hst).1
    have hre_le := Complex.re_le_norm s
    have hpi2 : π * ‖s‖ + s.re ≤ (π + 1) * ‖s‖ := by nlinarith
    dsimp only [K] at hmain
    have hmain' : ((π + 1) * (a_max + ‖b‖ + 1)) * (k : ℝ) +
        (k : ℝ) * Real.log (2 * R + 2) + 4 * (k : ℝ) ≤
        (s.re - 1 / 2) * Real.log ‖s‖ := by linear_combination hmain
    linarith [(abs_le.mp him_arg).1, (abs_le.mp him_arg).2]
  have hG_pos : 0 < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_pos)
  rw [← Real.exp_log hG_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Uniform absolute convergence bound on bounded sets: when $\mathrm{Re}(a_i) > 0$ for all $i$,
for every radius $M \ge 0$ there exists a summable sequence $u : \mathbb{N} \to \mathbb{R}$
bounding the $k$-th inner sum of norms uniformly over all $z \in \mathbb{C}^n$ with
$\|z_i\| \le M$. -/
theorem exists_summable_bound_multiMittagLeffler {n : ℕ} {a : Fin n → ℂ}
    (ha : ∀ i, 0 < (a i).re) (b : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (k : ℕ) (z : Fin n → ℂ), (∀ i, ‖z i‖ ≤ M) →
      (∑ l ∈ Finset.piAntidiag Finset.univ k,
        ‖(Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, z i ^ l i) /
          Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ))‖) ≤ u k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun k ↦ if k = 0 then ‖(Complex.Gamma b)⁻¹‖ else 0,
      summable_of_ne_finset_zero (s := {0}) (fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]),
      fun k z _ ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*]
  · let R : ℝ := (n : ℝ) * M
    have hR : 0 ≤ R := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pow_le_norm_Gamma_multi hn ha b hR)
    let C : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      (Nat.multinomial Finset.univ l : ℝ) * (M ^ k) /
        ‖Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ))‖
    let u : ℕ → ℝ := fun k ↦ if k < N then C k else (1 / 2 : ℝ) ^ k
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff N]
      refine (summable_geometric_two.comp_injective (add_left_injective N)).congr fun k ↦ ?_
      have hk_not_lt : ¬ k + N < N := by omega
      simp [u, hk_not_lt]
    refine ⟨u, hu_sum, fun k z hz ↦ ?_⟩
    dsimp only [u]; split_ifs with hkN
    · refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [norm_div, norm_mul, Complex.norm_natCast, norm_prod]
      have hprod_le : (∏ i : Fin n, ‖z i ^ l i‖) ≤ M ^ k := by
        calc (∏ i : Fin n, ‖z i ^ l i‖)
            = ∏ i : Fin n, ‖z i‖ ^ l i := Finset.prod_congr rfl fun _ _ ↦ norm_pow _ _
          _ ≤ ∏ i : Fin n, M ^ l i := by gcongr with i; exact hz i
          _ = M ^ (∑ i : Fin n, l i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = M ^ k := by rw [(Finset.mem_piAntidiag.mp hl).1]
      gcongr
    · have hk_ge : N ≤ k := Nat.le_of_not_lt hkN
      have hsum_z : (∑ i : Fin n, ‖z i‖) ≤ R := by
        calc (∑ i : Fin n, ‖z i‖) ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun i _ ↦ hz i
          _ = R := by simp [R]
      calc (∑ l ∈ Finset.piAntidiag Finset.univ k,
            ‖(Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, z i ^ l i) /
              Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ))‖)
          ≤ ∑ l ∈ Finset.piAntidiag Finset.univ k,
              ((Nat.multinomial Finset.univ l : ℝ) * ∏ i : Fin n, ‖z i‖ ^ l i) /
                (2 * R + 2) ^ k := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hG := hN k hk_ge l hl
            rw [norm_div, norm_mul, Complex.norm_natCast, norm_prod]
            have hp : (∏ i : Fin n, ‖z i ^ l i‖) = ∏ i : Fin n, ‖z i‖ ^ l i :=
              Finset.prod_congr rfl fun _ _ ↦ norm_pow _ _
            rw [hp]; gcongr
        _ = ((∑ i : Fin n, ‖z i‖) ^ k) / (2 * R + 2) ^ k := by
            rw [← Finset.sum_div, ← Finset.sum_pow_eq_sum_piAntidiag]
        _ ≤ R ^ k / (2 * R + 2) ^ k := by gcongr
        _ = (R / (2 * R + 2)) ^ k := (div_pow _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) k

/-- Absolute convergence of the outer degree-$k$ series of inner norm sums for
`Complex.multiMittagLeffler` whenever $\mathrm{Re}(a_i) > 0$ for all $i$. -/
theorem summable_sum_norm_multiMittagLeffler_term {n : ℕ} {a : Fin n → ℂ}
    (ha : ∀ i, 0 < (a i).re) (b : ℂ) (z : Fin n → ℂ) :
    Summable fun k : ℕ ↦ ∑ l ∈ Finset.piAntidiag Finset.univ k,
      ‖(Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, z i ^ l i) /
        Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ))‖ := by
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_multiMittagLeffler ha b (M := ‖z‖) (norm_nonneg z)
  exact Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun k ↦ hle k z fun i ↦ norm_le_pi_norm z i) hu

/-- Degree-$k$ `HasSum` expansion of `Complex.multiMittagLeffler` when $\mathrm{Re}(a_i) > 0$ for
all $i$. -/
theorem hasSum_multiMittagLeffler {n : ℕ} {a : Fin n → ℂ}
    (ha : ∀ i, 0 < (a i).re) (b : ℂ) (z : Fin n → ℂ) :
    HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.piAntidiag Finset.univ k,
      (Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, z i ^ l i) /
        Complex.Gamma (b + ∑ i : Fin n, a i * (l i : ℂ))) (multiMittagLeffler a b z) := by
  refine Summable.hasSum ?_
  exact Summable.of_norm_bounded (summable_sum_norm_multiMittagLeffler_term ha b z)
    fun k ↦ norm_sum_le _ _

/-- Global continuity of `Complex.multiMittagLeffler a b` on $\mathbb{C}^n$ when
$\mathrm{Re}(a_i) > 0$ for all $i$. -/
theorem continuous_multiMittagLeffler {n : ℕ} {a : Fin n → ℂ}
    (ha : ∀ i, 0 < (a i).re) (b : ℂ) :
    Continuous (multiMittagLeffler a b) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let M : ℝ := ‖z₀‖ + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_multiMittagLeffler ha b (M := M) (by positivity)
  have hcont : ContinuousOn (multiMittagLeffler a b) (Metric.closedBall 0 M) := by
    refine continuousOn_tsum (fun k ↦ Continuous.continuousOn (by fun_prop)) hu fun k z hz ↦ ?_
    have hzM : ∀ i, ‖z i‖ ≤ M := fun i ↦
      (norm_le_pi_norm z i).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    exact (norm_sum_le _ _).trans (hle k z hzM)
  refine hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem ?_)
  simp [Metric.mem_ball, dist_zero_right, M]

end Complex

namespace Real

/-! ### Real Series Expansion, Positivity, and Power-Kernel Continuity -/

/-- Real outer series formula for `Real.multiMittagLeffler`. -/
theorem multiMittagLeffler_eq_tsum {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    multiMittagLeffler a b x = ∑' k : ℕ, ∑ l ∈ Finset.piAntidiag Finset.univ k,
      (Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, x i ^ l i) /
        Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_multiMittagLeffler, Complex.ofReal_tsum, Complex.multiMittagLeffler_def]
  exact congrArg tsum (funext fun k ↦ (Complex.ofReal_multiMittagLeffler_term a b x k).symm)

/-- Real multivariate exponential reduction
$E_{(1, \dots, 1), 1}(x_1, \dots, x_n) = \exp(\sum_i x_i)$. -/
@[simp, grind =]
theorem multiMittagLeffler_ones_one {n : ℕ} (x : Fin n → ℝ) :
    multiMittagLeffler (fun _ ↦ 1) 1 x = Real.exp (∑ i : Fin n, x i) := by
  apply Complex.ofReal_injective
  have h := Complex.multiMittagLeffler_ones_one (fun i ↦ (x i : ℂ))
  simp [Complex.ofReal_exp, h]

/-- Absolute convergence of the real outer degree-$k$ series of inner norm sums for
`Real.multiMittagLeffler` when $a_i > 0$ for all $i$. -/
theorem summable_sum_norm_multiMittagLeffler_term {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (b : ℝ) (x : Fin n → ℝ) :
    Summable fun k : ℕ ↦ ∑ l ∈ Finset.piAntidiag Finset.univ k,
      ‖(Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, x i ^ l i) /
        Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ))‖ := by
  refine (Complex.summable_sum_norm_multiMittagLeffler_term
    (a := fun i ↦ (a i : ℂ)) (by simpa using ha) (b : ℂ) (fun i ↦ (x i : ℂ))).congr fun k ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : (((Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, x i ^ l i) /
      Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)) : ℝ) : ℂ) =
      (Nat.multinomial Finset.univ l : ℂ) * (∏ i : Fin n, (x i : ℂ) ^ l i) /
        Complex.Gamma ((b : ℂ) + ∑ i : Fin n, (a i : ℂ) * (l i : ℂ)) := by
    have hG : (Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)) : ℂ) =
        Complex.Gamma ((b : ℂ) + ∑ i : Fin n, (a i : ℂ) * (l i : ℂ)) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    push_cast; rw [hG]
  rw [← hterm, Complex.norm_real]

/-- Degree-$k$ `HasSum` expansion of `Real.multiMittagLeffler` when $a_i > 0$ for all $i$. -/
theorem hasSum_multiMittagLeffler {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (b : ℝ) (x : Fin n → ℝ) :
    HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.piAntidiag Finset.univ k,
      (Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, x i ^ l i) /
        Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ))) (multiMittagLeffler a b x) := by
  rw [multiMittagLeffler_eq_tsum]
  exact (Summable.of_norm_bounded (summable_sum_norm_multiMittagLeffler_term ha b x)
    fun _ ↦ norm_sum_le _ _).hasSum

/-- Strict positivity of `Real.multiMittagLeffler` on $[0, \infty)^n$ when $a_i > 0$ and
$b > 0$. -/
theorem multiMittagLeffler_pos {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (hx : ∀ i, 0 ≤ x i) :
    0 < multiMittagLeffler a b x := by
  have hs := hasSum_multiMittagLeffler ha b x
  rw [← hs.tsum_eq]
  refine hs.summable.tsum_pos (fun k ↦ Finset.sum_nonneg fun l _ ↦ ?_) 0 ?_
  · have hp : 0 < b + ∑ i : Fin n, a i * (l i : ℝ) :=
      add_pos_of_pos_of_nonneg hb
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (Nat.cast_nonneg _))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _)) (Real.Gamma_pos_of_pos hp).le
  · simp only [Finset.piAntidiag_zero, Finset.sum_singleton, multinomial_univ_zero, Nat.cast_one,
      Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, add_zero, one_div, inv_pos]
    exact Real.Gamma_pos_of_pos hb

/-- Global continuity of `Real.multiMittagLeffler a b` on $\mathbb{R}^n$ when $a_i > 0$ for all
$i$. -/
theorem continuous_multiMittagLeffler {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (b : ℝ) :
    Continuous (multiMittagLeffler a b) := by
  have hc := Complex.continuous_multiMittagLeffler (a := fun i ↦ (a i : ℂ)) (by simpa using ha) b
  have hincl : Continuous (fun (x : Fin n → ℝ) (i : Fin n) ↦ (x i : ℂ)) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  exact Complex.continuous_re.comp (hc.comp hincl)

/-- Continuity on $(0, \infty)$ of the fractional power kernel
$t \mapsto t^{b - 1} E_{a, b}(c_1 t^{a_1}, \dots, c_n t^{a_n})$ when $a_i > 0$ for all $i$. -/
theorem continuousOn_rpow_mul_multiMittagLeffler_Ioi {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (b : ℝ) (c : Fin n → ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ (b - 1) * multiMittagLeffler a b (fun i ↦ c i * t ^ a i))
      (Ioi 0) := by
  refine (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
  refine (continuous_multiMittagLeffler ha b).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  exact continuousOn_const.mul
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne')

/-- Continuity on $[0, \infty)$ of the fractional power kernel
$t \mapsto t^{b - 1} E_{a, b}(c_1 t^{a_1}, \dots, c_n t^{a_n})$ when $b \ge 1$ and $a_i > 0$ for
all $i$. -/
theorem continuousOn_rpow_mul_multiMittagLeffler_Ici {n : ℕ} {a : Fin n → ℝ} {b : ℝ}
    (ha : ∀ i, 0 < a i) (hb : 1 ≤ b) (c : Fin n → ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ (b - 1) * multiMittagLeffler a b (fun i ↦ c i * t ^ a i))
      (Ici 0) := by
  refine (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (sub_nonneg.mpr hb)).mul ?_
  refine (continuous_multiMittagLeffler ha b).comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  exact continuousOn_const.mul
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (ha i).le)

/-! ### General $n$-Variable Unilateral Laplace Transform -/

private lemma rpow_sum_finset {ι : Type*} (s : Finset ι) {t : ℝ} (ht : 0 < t) (f : ι → ℝ) :
    (∏ i ∈ s, t ^ f i) = t ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.rpow_add ht, ih]

private noncomputable def mmlLaplaceTerm {n : ℕ} (a c : Fin n → ℝ) (b s : ℝ) (k : ℕ) (t : ℝ) :
    ℝ :=
  Real.exp (-s * t) * (t ^ (b - 1) * ∑ l ∈ Finset.piAntidiag Finset.univ k,
    (Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, (c i * t ^ a i) ^ l i) /
      Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)))

private lemma mmlLaplaceTerm_eq_on {n : ℕ} {a c : Fin n → ℝ} {b s t : ℝ} (ht : t ∈ Ioi (0 : ℝ))
    (k : ℕ) :
    mmlLaplaceTerm a c b s k t = ∑ l ∈ Finset.piAntidiag Finset.univ k,
      ((Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, c i ^ l i) /
        Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ))) *
        (t ^ (b + (∑ i : Fin n, a i * (l i : ℝ)) - 1) * Real.exp (-(s * t))) := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [mmlLaplaceTerm]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hprod : (∏ i : Fin n, (c i * t ^ a i) ^ l i) =
      (∏ i : Fin n, c i ^ l i) * t ^ (∑ i : Fin n, a i * (l i : ℝ)) := by
    calc (∏ i : Fin n, (c i * t ^ a i) ^ l i)
        = ∏ i : Fin n, (c i ^ l i * t ^ (a i * (l i : ℝ))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [mul_pow, ← Real.rpow_natCast (t ^ a i), ← Real.rpow_mul ht0.le]
      _ = (∏ i : Fin n, c i ^ l i) * ∏ i : Fin n, t ^ (a i * (l i : ℝ)) := Finset.prod_mul_distrib
      _ = (∏ i : Fin n, c i ^ l i) * t ^ (∑ i : Fin n, a i * (l i : ℝ)) := by
          rw [rpow_sum_finset _ ht0]
  have hrpow : t ^ (b + (∑ i : Fin n, a i * (l i : ℝ)) - 1) =
      t ^ (b - 1) * t ^ (∑ i : Fin n, a i * (l i : ℝ)) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  rw [hprod, hrpow, neg_mul]; ring

private lemma integrableOn_rpow_mul_exp_neg {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(s * t))) (Ioi 0) := by
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (p - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (p - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hp)).congr_fun
      (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(p - 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have hs_c : s ^ (-(p - 1)) * s ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le, neg_mul]
  linear_combination t ^ (p - 1) * Real.exp (-(s * t)) * hs_c

private lemma integrableOn_mmlLaplaceTerm {n : ℕ} {a : Fin n → ℝ} {b s : ℝ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (c : Fin n → ℝ) (hs : 0 < s) (k : ℕ) :
    IntegrableOn (mmlLaplaceTerm a c b s k) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    (integrable_finsetSum _ fun l _ ↦ ?_)
    (fun t ht ↦ (mmlLaplaceTerm_eq_on ht k).symm) measurableSet_Ioi
  have hp : 0 < b + ∑ i : Fin n, a i * (l i : ℝ) :=
    add_pos_of_pos_of_nonneg hb
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (Nat.cast_nonneg _))
  exact (integrableOn_rpow_mul_exp_neg hp hs).const_mul _

private lemma integral_mmlLaplaceTerm {n : ℕ} {a : Fin n → ℝ} {b s : ℝ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (c : Fin n → ℝ) (hs : 0 < s) (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), mmlLaplaceTerm a c b s k t) =
      s ^ (-b) * (∑ i : Fin n, c i * s ^ (-a i)) ^ k := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ mmlLaplaceTerm_eq_on ht k,
    integral_finsetSum _ fun l _ ↦ by
      have hp : 0 < b + ∑ i : Fin n, a i * (l i : ℝ) :=
        add_pos_of_pos_of_nonneg hb
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (Nat.cast_nonneg _))
      exact (integrableOn_rpow_mul_exp_neg hp hs).const_mul _]
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i ↦ c i * s ^ (-a i)) k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let p : ℝ := b + ∑ i : Fin n, a i * (l i : ℝ)
  have hp : 0 < p :=
    add_pos_of_pos_of_nonneg hb
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (Nat.cast_nonneg _))
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hs]
  have hG_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hspow : (1 / s) ^ p = s ^ (-b) * ∏ i : Fin n, (s ^ (-a i)) ^ l i := by
    have h1 : (1 / s) ^ p = s ^ (-p) := by
      rw [one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
    have h2 : s ^ (-p) = s ^ (-b) * s ^ (∑ i : Fin n, -a i * (l i : ℝ)) := by
      dsimp only [p]
      rw [neg_add, Real.rpow_add hs, ← Finset.sum_neg_distrib]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 : (∏ i : Fin n, (s ^ (-a i)) ^ l i) = s ^ (∑ i : Fin n, -a i * (l i : ℝ)) := by
      calc (∏ i : Fin n, (s ^ (-a i)) ^ l i)
          = ∏ i : Fin n, s ^ (-a i * (l i : ℝ)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← Real.rpow_natCast (s ^ (-a i)), ← Real.rpow_mul hs.le]
        _ = s ^ (∑ i : Fin n, -a i * (l i : ℝ)) := rpow_sum_finset _ hs _
    rw [h1, h2, h3]
  have hc_prod : (∏ i : Fin n, c i ^ l i) * (∏ i : Fin n, (s ^ (-a i)) ^ l i) =
      ∏ i : Fin n, (c i * s ^ (-a i)) ^ l i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
  change ((Nat.multinomial Finset.univ l : ℝ) * (∏ i : Fin n, c i ^ l i) / Real.Gamma p) *
    ((1 / s) ^ p * Real.Gamma p) = _
  rw [hspow, ← hc_prod]
  field_simp [hG_ne]

private lemma summable_integral_norm_mmlLaplaceTerm {n : ℕ} {a c : Fin n → ℝ} {b s : ℝ}
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (hs : 0 < s) (hc : ∑ i : Fin n, |c i| * s ^ (-a i) < 1) :
    Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖mmlLaplaceTerm a c b s k t‖ := by
  have hq0 : 0 ≤ ∑ i : Fin n, |c i| * s ^ (-a i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hs _).le
  have hgeom : Summable fun k : ℕ ↦ s ^ (-b) * (∑ i : Fin n, |c i| * s ^ (-a i)) ^ k :=
    (summable_geometric_of_lt_one hq0 hc).mul_left (s ^ (-b))
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  rw [← integral_mmlLaplaceTerm ha hb (fun i ↦ |c i|) hs k]
  refine setIntegral_mono_on (integrableOn_mmlLaplaceTerm ha hb c hs k).norm
    (integrableOn_mmlLaplaceTerm ha hb (fun i ↦ |c i|) hs k) measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [mmlLaplaceTerm]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have hp : 0 < Real.Gamma (b + ∑ i : Fin n, a i * (l i : ℝ)) :=
    Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hb
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (Nat.cast_nonneg _)))
  rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hp, Finset.abs_prod]
  refine le_of_eq ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [abs_pow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]

/-- Half-line Lebesgue integrability of the damped multivariate Mittag-Leffler kernel when
$a_i > 0$, $b > 0$, $s > 0$, and $\sum_i |c_i| s^{-a_i} < 1$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler {n : ℕ} {a c : Fin n → ℝ}
    {b s : ℝ} (ha : ∀ i, 0 < a i) (hb : 0 < b) (hs : 0 < s)
    (hc : ∑ i : Fin n, |c i| * s ^ (-a i) < 1) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
      (t ^ (b - 1) * multiMittagLeffler a b (fun i ↦ c i * t ^ a i))) (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := mmlLaplaceTerm a c b s
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ integrableOn_mmlLaplaceTerm ha hb c hs k
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    summable_integral_norm_mmlLaplaceTerm ha hb hs hc
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (b - 1) * multiMittagLeffler a b (fun i ↦ c i * t ^ a i))) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_rpow_mul_multiMittagLeffler_Ioi ha b c)
  refine ⟨hmeas, ?_⟩
  have hae : (fun t : ℝ ↦ ‖Real.exp (-s * t) *
      (t ^ (b - 1) * multiMittagLeffler a b (fun i ↦ c i * t ^ a i))‖ₑ) ≤ᵐ[μ]
      fun t : ℝ ↦ ∑' k : ℕ, ‖F k t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F, mmlLaplaceTerm]
    rw [← (hasSum_multiMittagLeffler ha b (fun i ↦ c i * t ^ a i)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun k ↦ F k t)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
  have hl (k : ℕ) : ∫⁻ t, ‖F k t‖ₑ ∂μ = ‖∫ t, ‖F k t‖ ∂μ‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int k),
      eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

/-- Exact half-line integral (unilateral Laplace transform) of the multivariate Mittag-Leffler
power kernel for $a_i > 0$, $b > 0$, $s > 0$, and $\sum_i |c_i| s^{-a_i} < 1$. -/
theorem integral_exp_neg_mul_rpow_mul_multiMittagLeffler {n : ℕ} {a c : Fin n → ℝ}
    {b s : ℝ} (ha : ∀ i, 0 < a i) (hb : 0 < b) (hs : 0 < s)
    (hc : ∑ i : Fin n, |c i| * s ^ (-a i) < 1) :
    (∫ t in Ioi (0 : ℝ),
      Real.exp (-s * t) * (t ^ (b - 1) * multiMittagLeffler a b (fun i ↦ c i * t ^ a i))) =
      s ^ (-b) / (1 - ∑ i : Fin n, c i * s ^ (-a i)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := mmlLaplaceTerm a c b s
  have hq : |∑ i : Fin n, c i * s ^ (-a i)| < 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ ↦ ?_) hc
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun k ↦ integrableOn_mmlLaplaceTerm ha hb c hs k)
    (summable_integral_norm_mmlLaplaceTerm ha hb hs hc)
  have hint_eq : (∫ t in Ioi (0 : ℝ),
      Real.exp (-s * t) * (t ^ (b - 1) * multiMittagLeffler a b (fun i ↦ c i * t ^ a i))) =
      ∫ t, (∑' k : ℕ, F k t) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [F, mmlLaplaceTerm]
      rw [← (hasSum_multiMittagLeffler ha b (fun i ↦ c i * t ^ a i)).tsum_eq,
        ← tsum_mul_left, ← tsum_mul_left]
  have hgeom := (hasSum_geometric_of_abs_lt_one hq).mul_left (s ^ (-b))
  rw [funext (integral_mmlLaplaceTerm ha hb c hs)] at htsum
  rw [hint_eq, htsum.unique hgeom, div_eq_mul_inv]

/-! ### Leading-Order Rational Specializations (Integrability & Integral) -/

private lemma snoc_abscissa_lt_one {m : ℕ} {α₀ : ℝ} {α a : Fin m → ℝ} {a_last s : ℝ}
    (hs : 0 < s) (hc : (∑ j : Fin m, |a j| * s ^ α j) + |a_last| < s ^ α₀) :
    (∑ i : Fin (m + 1), |Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ -a j) (-a_last) i| *
      s ^ (-Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ α₀ - α j) α₀ i)) < 1 := by
  have hs0 : 0 < s ^ α₀ := Real.rpow_pos_of_pos hs α₀
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, abs_neg]
  have hsum : (∑ j : Fin m, |a j| * s ^ (-(α₀ - α j))) + |a_last| * s ^ (-α₀) =
      ((∑ j : Fin m, |a j| * s ^ α j) + |a_last|) / s ^ α₀ := by
    rw [Real.rpow_neg hs.le, div_eq_mul_inv, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(α₀ - α j) = α j - α₀ by ring, Real.rpow_sub hs, div_eq_mul_inv, mul_assoc]
  rw [hsum, div_lt_one hs0]
  exact hc

private lemma snoc_ord_pos {m : ℕ} {α₀ : ℝ} {α : Fin m → ℝ} (hα₀ : 0 < α₀)
    (hα : ∀ j, α j < α₀) :
    ∀ i : Fin (m + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ α₀ - α j) α₀ i := fun i ↦ by
  refine Fin.lastCases ?_ ?_ i
  · simpa using hα₀
  · intro j; simpa using sub_pos.mpr (hα j)

private lemma snoc_arg_eq {m : ℕ} (α₀ : ℝ) (α a : Fin m → ℝ) (a_last t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ -a j * t ^ (α₀ - α j)) (-a_last * t ^ α₀) =
      fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ -a j) (-a_last) i *
        t ^ Fin.snoc (α := fun _ ↦ ℝ) (fun j ↦ α₀ - α j) α₀ i := by
  ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i

/-- Half-line integrability of the leading-order $(m + 1)$-variable rational Mittag-Leffler
kernel. -/
theorem integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler_snoc {m : ℕ}
    {α₀ : ℝ} {α a : Fin m → ℝ} {a_last b s : ℝ}
    (hb : 0 < b) (hα₀ : 0 < α₀) (hα : ∀ j, α j < α₀) (hs : 0 < s)
    (hc : (∑ j : Fin m, |a j| * s ^ α j) + |a_last| < s ^ α₀) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (b - 1) *
      multiMittagLeffler (Fin.snoc (fun j ↦ α₀ - α j) α₀) b
        (Fin.snoc (fun j ↦ -a j * t ^ (α₀ - α j)) (-a_last * t ^ α₀)))) (Ioi 0) := by
  simp_rw [snoc_arg_eq]
  exact integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler (snoc_ord_pos hα₀ hα) hb hs
    (snoc_abscissa_lt_one hs hc)

/-- Exact half-line integral of the leading-order $(m + 1)$-variable rational Mittag-Leffler
kernel. -/
theorem integral_exp_neg_mul_rpow_mul_multiMittagLeffler_snoc {m : ℕ}
    {α₀ : ℝ} {α a : Fin m → ℝ} {a_last b s : ℝ}
    (hb : 0 < b) (hα₀ : 0 < α₀) (hα : ∀ j, α j < α₀) (hs : 0 < s)
    (hc : (∑ j : Fin m, |a j| * s ^ α j) + |a_last| < s ^ α₀) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (b - 1) *
      multiMittagLeffler (Fin.snoc (fun j ↦ α₀ - α j) α₀) b
        (Fin.snoc (fun j ↦ -a j * t ^ (α₀ - α j)) (-a_last * t ^ α₀)))) =
      s ^ (α₀ - b) / (s ^ α₀ + (∑ j : Fin m, a j * s ^ α j) + a_last) := by
  simp_rw [snoc_arg_eq]
  rw [integral_exp_neg_mul_rpow_mul_multiMittagLeffler (snoc_ord_pos hα₀ hα) hb hs
    (snoc_abscissa_lt_one hs hc)]
  have hs0 : 0 < s ^ α₀ := Real.rpow_pos_of_pos hs α₀
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsum : (∑ j : Fin m, -a j * s ^ (-(α₀ - α j))) + -a_last * s ^ (-α₀) =
      -(((∑ j : Fin m, a j * s ^ α j) + a_last) / s ^ α₀) := by
    rw [Real.rpow_neg hs.le, div_eq_mul_inv, add_mul, Finset.sum_mul, neg_add_rev]
    have h1 : (∑ j : Fin m, -a j * s ^ (-(α₀ - α j))) =
        -(∑ j : Fin m, a j * s ^ α j * (s ^ α₀)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show -(α₀ - α j) = α j - α₀ by ring, Real.rpow_sub hs, div_eq_mul_inv]
      ring
    rw [h1]; ring
  have hden_pos : 0 < s ^ α₀ + (∑ j : Fin m, a j * s ^ α j) + a_last := by
    have habs : |(∑ j : Fin m, a j * s ^ α j) + a_last| < s ^ α₀ := by
      calc |(∑ j : Fin m, a j * s ^ α j) + a_last|
          ≤ |∑ j : Fin m, a j * s ^ α j| + |a_last| := abs_add_le _ _
        _ ≤ (∑ j : Fin m, |a j * s ^ α j|) + |a_last| :=
            add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _
        _ = (∑ j : Fin m, |a j| * s ^ α j) + |a_last| := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
        _ < s ^ α₀ := hc
    linarith [(abs_lt.mp habs).1]
  rw [hsum, sub_neg_eq_add,
    show 1 + ((∑ j : Fin m, a j * s ^ α j) + a_last) / s ^ α₀ =
      (s ^ α₀ + (∑ j : Fin m, a j * s ^ α j) + a_last) / s ^ α₀ by
      field_simp [hs0.ne']; ring,
    div_div_eq_mul_div, ← Real.rpow_add hs, show -b + α₀ = α₀ - b by ring]

private lemma fin_two_snoc_ord (α β : ℝ) :
    ![α - β, α] = Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin 1 ↦ α - (![β] j)) α := by
  ext i; fin_cases i <;> rfl

private lemma fin_two_snoc_arg (α β a₁ a₂ t : ℝ) :
    ![-a₁ * t ^ (α - β), -a₂ * t ^ α] =
      Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin 1 ↦ -(![a₁] j) * t ^ (α - (![β] j)))
        (-a₂ * t ^ α) := by
  ext i; fin_cases i <;> rfl

private lemma fin_three_snoc_ord (α₁ α₂ α₃ : ℝ) :
    ![α₁ - α₂, α₁ - α₃, α₁] =
      Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin 2 ↦ α₁ - (![α₂, α₃] j)) α₁ := by
  ext i; fin_cases i <;> rfl

private lemma fin_three_snoc_arg (α₁ α₂ α₃ a₁ a₂ a₃ t : ℝ) :
    ![-a₁ * t ^ (α₁ - α₂), -a₂ * t ^ (α₁ - α₃), -a₃ * t ^ α₁] =
      Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin 2 ↦ -(![a₁, a₂] j) * t ^ (α₁ - (![α₂, α₃] j)))
        (-a₃ * t ^ α₁) := by
  ext i; fin_cases i <;> rfl

private lemma fin_four_snoc_ord (α₁ α₂ α₃ α₄ : ℝ) :
    ![α₁ - α₂, α₁ - α₃, α₁ - α₄, α₁] =
      Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin 3 ↦ α₁ - (![α₂, α₃, α₄] j)) α₁ := by
  ext i; fin_cases i <;> rfl

private lemma fin_four_snoc_arg (α₁ α₂ α₃ α₄ a₁ a₂ a₃ a₄ t : ℝ) :
    ![-a₁ * t ^ (α₁ - α₂), -a₂ * t ^ (α₁ - α₃), -a₃ * t ^ (α₁ - α₄), -a₄ * t ^ α₁] =
      Fin.snoc (α := fun _ ↦ ℝ)
        (fun j : Fin 3 ↦ -(![a₁, a₂, a₃] j) * t ^ (α₁ - (![α₂, α₃, α₄] j)))
        (-a₄ * t ^ α₁) := by
  ext i; fin_cases i <;> rfl

/-- Half-line integrability of the $2$-variable Podlubny Mittag-Leffler kernel. -/
theorem integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler_fin_two
    {α β b a₁ a₂ s : ℝ} (hα : 0 < α) (hβα : β < α) (hb : 0 < b) (hs : 0 < s)
    (hc : |a₁| * s ^ β + |a₂| < s ^ α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (b - 1) *
      multiMittagLeffler ![α - β, α] b ![-a₁ * t ^ (α - β), -a₂ * t ^ α])) (Ioi 0) := by
  simp_rw [fin_two_snoc_ord, fin_two_snoc_arg]
  exact integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler_snoc (α := ![β]) (a := ![a₁])
    (a_last := a₂) hb hα (Fin.forall_fin_one.mpr hβα) hs (by simpa using hc)

/-- Half-line integrability of the $3$-variable rational Mittag-Leffler kernel. -/
theorem integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler_fin_three
    {α₁ α₂ α₃ b a₁ a₂ a₃ s : ℝ} (hα₁ : 0 < α₁) (h₂₁ : α₂ < α₁) (h₃₁ : α₃ < α₁)
    (hb : 0 < b) (hs : 0 < s)
    (hc : |a₁| * s ^ α₂ + |a₂| * s ^ α₃ + |a₃| < s ^ α₁) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (b - 1) *
      multiMittagLeffler ![α₁ - α₂, α₁ - α₃, α₁] b
        ![-a₁ * t ^ (α₁ - α₂), -a₂ * t ^ (α₁ - α₃), -a₃ * t ^ α₁])) (Ioi 0) := by
  simp_rw [fin_three_snoc_ord, fin_three_snoc_arg]
  exact integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler_snoc (α := ![α₂, α₃])
    (a := ![a₁, a₂]) (a_last := a₃) hb hα₁ (Fin.forall_fin_two.mpr ⟨h₂₁, h₃₁⟩) hs
    (by simpa [Fin.sum_univ_two] using hc)

/-- Half-line integrability of the $4$-variable rational Mittag-Leffler kernel. -/
theorem integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler_fin_four
    {α₁ α₂ α₃ α₄ b a₁ a₂ a₃ a₄ s : ℝ} (hα₁ : 0 < α₁) (h₂₁ : α₂ < α₁) (h₃₁ : α₃ < α₁)
    (h₄₁ : α₄ < α₁) (hb : 0 < b) (hs : 0 < s)
    (hc : |a₁| * s ^ α₂ + |a₂| * s ^ α₃ + |a₃| * s ^ α₄ + |a₄| < s ^ α₁) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (b - 1) *
      multiMittagLeffler ![α₁ - α₂, α₁ - α₃, α₁ - α₄, α₁] b
        ![-a₁ * t ^ (α₁ - α₂), -a₂ * t ^ (α₁ - α₃), -a₃ * t ^ (α₁ - α₄), -a₄ * t ^ α₁]))
      (Ioi 0) := by
  simp_rw [fin_four_snoc_ord, fin_four_snoc_arg]
  refine integrableOn_exp_neg_mul_rpow_mul_multiMittagLeffler_snoc (α := ![α₂, α₃, α₄])
    (a := ![a₁, a₂, a₃]) (a_last := a₄) hb hα₁ ?_ hs
    (by simpa [Fin.sum_univ_three, add_assoc] using hc)
  intro j; fin_cases j <;> assumption

end Real

namespace LaplaceTransform

/-! ### Unilateral Laplace Transform API and Rational Resolvent Specializations -/

/-- Unilateral real Laplace transform of the $n$-variable Mittag-Leffler power kernel for
$a_i > 0$, $b > 0$, $s > 0$, and $\sum_i |c_i| s^{-a_i} < 1$. -/
theorem realLaplaceTransform_rpow_mul_multiMittagLeffler {n : ℕ} {a c : Fin n → ℝ}
    {b s : ℝ} (ha : ∀ i, 0 < a i) (hb : 0 < b) (hs : 0 < s)
    (hc : ∑ i : Fin n, |c i| * s ^ (-a i) < 1) :
    realLaplaceTransform
      (fun t ↦ t ^ (b - 1) * Real.multiMittagLeffler a b (fun i ↦ c i * t ^ a i)) s =
      s ^ (-b) / (1 - ∑ i : Fin n, c i * s ^ (-a i)) := by
  rw [realLaplaceTransform_def]
  exact Real.integral_exp_neg_mul_rpow_mul_multiMittagLeffler ha hb hs hc

/-- Unilateral complex Laplace transform at a real frequency $s > 0$ of the $n$-variable
Mittag-Leffler power kernel for $a_i > 0$, $b > 0$, and $\sum_i |c_i| s^{-a_i} < 1$. -/
theorem laplaceTransform_ofReal_rpow_mul_multiMittagLeffler {n : ℕ} {a c : Fin n → ℝ}
    {b s : ℝ} (ha : ∀ i, 0 < a i) (hb : 0 < b) (hs : 0 < s)
    (hc : ∑ i : Fin n, |c i| * s ^ (-a i) < 1) :
    laplaceTransform
      (fun t ↦ t ^ (b - 1) * Real.multiMittagLeffler a b (fun i ↦ c i * t ^ a i)) (s : ℂ) =
      ((s ^ (-b) / (1 - ∑ i : Fin n, c i * s ^ (-a i)) : ℝ) : ℂ) := by
  rw [laplaceTransform_ofReal, realLaplaceTransform_rpow_mul_multiMittagLeffler ha hb hs hc]

/-- Leading-order $(m + 1)$-variable rational resolvent Laplace transform: for $b > 0$,
$\alpha_0 > 0$, $\alpha_j < \alpha_0$, $s > 0$, and
$\sum_j |a_j| s^{\alpha_j} + |a_{\mathrm{last}}| < s^{\alpha_0}$, the unilateral Laplace transform
evaluates to $s^{\alpha_0 - b} / (s^{\alpha_0} + \sum_j a_j s^{\alpha_j} + a_{\mathrm{last}})$. -/
theorem realLaplaceTransform_rpow_mul_multiMittagLeffler_snoc {m : ℕ}
    {α₀ : ℝ} {α a : Fin m → ℝ} {a_last b s : ℝ}
    (hb : 0 < b) (hα₀ : 0 < α₀) (hα : ∀ j, α j < α₀) (hs : 0 < s)
    (hc : (∑ j : Fin m, |a j| * s ^ α j) + |a_last| < s ^ α₀) :
    realLaplaceTransform (fun t ↦ t ^ (b - 1) *
      Real.multiMittagLeffler (Fin.snoc (fun j ↦ α₀ - α j) α₀) b
        (Fin.snoc (fun j ↦ -a j * t ^ (α₀ - α j)) (-a_last * t ^ α₀))) s =
      s ^ (α₀ - b) / (s ^ α₀ + (∑ j : Fin m, a j * s ^ α j) + a_last) := by
  rw [realLaplaceTransform_def]
  exact Real.integral_exp_neg_mul_rpow_mul_multiMittagLeffler_snoc hb hα₀ hα hs hc

/-- Two-variable Podlubny rational Laplace transform specialization: for $\alpha > 0$,
$\beta < \alpha$, $b > 0$, $s > 0$, and $|a_1| s^\beta + |a_2| < s^\alpha$,
$\mathcal{L}_{\mathbb{R}}\{t^{b - 1} E_{(\alpha - \beta, \alpha), b}(-a_1 t^{\alpha - \beta},
-a_2 t^\alpha)\}(s) = s^{\alpha - b} / (s^\alpha + a_1 s^\beta + a_2)$. -/
theorem realLaplaceTransform_rpow_mul_multiMittagLeffler_fin_two
    {α β b a₁ a₂ s : ℝ} (hα : 0 < α) (hβα : β < α) (hb : 0 < b) (hs : 0 < s)
    (hc : |a₁| * s ^ β + |a₂| < s ^ α) :
    realLaplaceTransform (fun t ↦ t ^ (b - 1) *
      Real.multiMittagLeffler ![α - β, α] b ![-a₁ * t ^ (α - β), -a₂ * t ^ α]) s =
      s ^ (α - b) / (s ^ α + a₁ * s ^ β + a₂) := by
  simp_rw [Real.fin_two_snoc_ord, Real.fin_two_snoc_arg]
  have h := realLaplaceTransform_rpow_mul_multiMittagLeffler_snoc (α := ![β]) (a := ![a₁])
    (a_last := a₂) hb hα (Fin.forall_fin_one.mpr hβα) hs (by simpa using hc)
  simpa using h

/-- Three-variable rational Laplace transform specialization: for $\alpha_1 > 0$,
$\alpha_2, \alpha_3 < \alpha_1$, $b > 0$, $s > 0$, and
$|a_1| s^{\alpha_2} + |a_2| s^{\alpha_3} + |a_3| < s^{\alpha_1}$, the unilateral Laplace transform
evaluates to $s^{\alpha_1 - b} / (s^{\alpha_1} + a_1 s^{\alpha_2} + a_2 s^{\alpha_3} + a_3)$. -/
theorem realLaplaceTransform_rpow_mul_multiMittagLeffler_fin_three
    {α₁ α₂ α₃ b a₁ a₂ a₃ s : ℝ} (hα₁ : 0 < α₁) (h₂₁ : α₂ < α₁) (h₃₁ : α₃ < α₁)
    (hb : 0 < b) (hs : 0 < s)
    (hc : |a₁| * s ^ α₂ + |a₂| * s ^ α₃ + |a₃| < s ^ α₁) :
    realLaplaceTransform (fun t ↦ t ^ (b - 1) *
      Real.multiMittagLeffler ![α₁ - α₂, α₁ - α₃, α₁] b
        ![-a₁ * t ^ (α₁ - α₂), -a₂ * t ^ (α₁ - α₃), -a₃ * t ^ α₁]) s =
      s ^ (α₁ - b) / (s ^ α₁ + a₁ * s ^ α₂ + a₂ * s ^ α₃ + a₃) := by
  simp_rw [Real.fin_three_snoc_ord, Real.fin_three_snoc_arg]
  have h := realLaplaceTransform_rpow_mul_multiMittagLeffler_snoc (α := ![α₂, α₃])
    (a := ![a₁, a₂]) (a_last := a₃) hb hα₁ (Fin.forall_fin_two.mpr ⟨h₂₁, h₃₁⟩) hs
    (by simpa [Fin.sum_univ_two] using hc)
  simpa [Fin.sum_univ_two, add_assoc] using h

/-- Four-variable rational Laplace transform specialization: for $\alpha_1 > 0$,
$\alpha_2, \alpha_3, \alpha_4 < \alpha_1$, $b > 0$, $s > 0$, and
$|a_1| s^{\alpha_2} + |a_2| s^{\alpha_3} + |a_3| s^{\alpha_4} + |a_4| < s^{\alpha_1}$, the
unilateral Laplace transform evaluates to
$s^{\alpha_1 - b} / (s^{\alpha_1} + a_1 s^{\alpha_2} + a_2 s^{\alpha_3} + a_3 s^{\alpha_4}
+ a_4)$. -/
theorem realLaplaceTransform_rpow_mul_multiMittagLeffler_fin_four
    {α₁ α₂ α₃ α₄ b a₁ a₂ a₃ a₄ s : ℝ} (hα₁ : 0 < α₁) (h₂₁ : α₂ < α₁) (h₃₁ : α₃ < α₁)
    (h₄₁ : α₄ < α₁) (hb : 0 < b) (hs : 0 < s)
    (hc : |a₁| * s ^ α₂ + |a₂| * s ^ α₃ + |a₃| * s ^ α₄ + |a₄| < s ^ α₁) :
    realLaplaceTransform (fun t ↦ t ^ (b - 1) *
      Real.multiMittagLeffler ![α₁ - α₂, α₁ - α₃, α₁ - α₄, α₁] b
        ![-a₁ * t ^ (α₁ - α₂), -a₂ * t ^ (α₁ - α₃), -a₃ * t ^ (α₁ - α₄), -a₄ * t ^ α₁]) s =
      s ^ (α₁ - b) / (s ^ α₁ + a₁ * s ^ α₂ + a₂ * s ^ α₃ + a₃ * s ^ α₄ + a₄) := by
  simp_rw [Real.fin_four_snoc_ord, Real.fin_four_snoc_arg]
  have h := realLaplaceTransform_rpow_mul_multiMittagLeffler_snoc (α := ![α₂, α₃, α₄])
    (a := ![a₁, a₂, a₃]) (a_last := a₄) hb hα₁ (fun j : Fin 3 ↦ by fin_cases j <;> assumption) hs
    (by simpa [Fin.sum_univ_three, add_assoc] using hc)
  simpa [Fin.sum_univ_three, add_assoc] using h

end LaplaceTransform

/-! ### Explicit Bivariate Evaluations and Convergence-Abscissa Sharpness Witnesses -/

private lemma not_integrableOn_Ioi_of_const_le {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ t ∈ Ioi (0 : ℝ), c ≤ g t) : ¬ IntegrableOn g (Ioi 0) := by
  intro hg
  have htop : ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal c = ⊤ := by
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  have hmono : ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal c ≤ ∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ :=
    setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
      rw [Real.eNorm_eq_ofReal (hc.le.trans (hle t ht))]
      exact ENNReal.ofReal_le_ofReal (hle t ht)
  exact absurd (htop ▸ hmono.trans_lt hg.2) (lt_irrefl ⊤)

namespace Real

/-- Concrete positive bivariate evaluation $E_{(1, 1), 1}(1, 2) = \mathrm{e}^3$. -/
theorem multiMittagLeffler_bivariate_exp_example :
    multiMittagLeffler ![1, 1] 1 ![1, 2] = Real.exp 3 := by
  have h1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  rw [h1, multiMittagLeffler_ones_one, Fin.sum_univ_two]
  norm_num

/-- Convergence-abscissa sharpness witness ($n = 2$, $\alpha = 2$, $\beta = 1$, $b = 1$,
$a_1 = 0$, $a_2 = -4$, $s = 1$): when $|a_1| s^\beta + |a_2| = 4 > 1 = s^\alpha$, the damped
Podlubny kernel is not Lebesgue integrable on $(0, \infty)$. -/
theorem not_integrableOn_multiMittagLeffler_abscissa_counterexample :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t) * (t ^ ((1 : ℝ) - 1) *
      multiMittagLeffler ![(2 : ℝ) - 1, 2] 1 ![-0 * t ^ ((2 : ℝ) - 1), -(-4) * t ^ (2 : ℝ)]))
      (Ioi 0) := by
  refine not_integrableOn_Ioi_of_const_le (c := 1 / 2) (by positivity) fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have heval : multiMittagLeffler ![(2 : ℝ) - 1, 2] 1
      ![-0 * t ^ ((2 : ℝ) - 1), -(-4) * t ^ (2 : ℝ)] = Real.cosh (2 * t) := by
    have hswap := multiMittagLeffler_swap ((2 : ℝ) - 1) 2 1
      (-0 * t ^ ((2 : ℝ) - 1)) (-(-4) * t ^ (2 : ℝ))
    have hsnoc : ![2, (2 : ℝ) - 1] = Fin.snoc (α := fun _ ↦ ℝ) ![(2 : ℝ)] ((2 : ℝ) - 1) := by
      ext i; fin_cases i <;> rfl
    have harg : ![-(-4) * t ^ (2 : ℝ), -0 * t ^ ((2 : ℝ) - 1)] =
        Fin.snoc (α := fun _ ↦ ℝ) ![(2 * t) ^ 2] 0 := by
      ext i; fin_cases i
      · simp [Fin.snoc]; ring
      · simp [Fin.snoc]
    rw [hswap, hsnoc, harg, multiMittagLeffler_snoc_zero, multiMittagLeffler_fin_one]
    exact mittagLeffler_two_one_sq (2 * t)
  rw [heval, sub_self, Real.rpow_zero, one_mul, Real.cosh_eq]
  have hexp : Real.exp t = Real.exp (-1 * t) * Real.exp (2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht0.le
  have h2 : 0 ≤ Real.exp (-(2 * t)) := (Real.exp_pos _).le
  have h3 : 0 ≤ Real.exp (-1 * t) := (Real.exp_pos _).le
  nlinarith

/-- Convergence-abscissa sharpness witness ($n = 2$, $a = (1, 1)$, $b = 1$, $c = (1, 1)$,
$s = 1$) with both coordinates non-zero: when $\sum_i |c_i| s^{-a_i} = 2 > 1$, the damped kernel
is not Lebesgue integrable on $(0, \infty)$. -/
theorem not_integrableOn_multiMittagLeffler_ones_counterexample :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t) * (t ^ ((1 : ℝ) - 1) *
      multiMittagLeffler ![1, 1] 1 ![1 * t ^ (1 : ℝ), 1 * t ^ (1 : ℝ)])) (Ioi 0) := by
  refine not_integrableOn_Ioi_of_const_le (c := 1) zero_lt_one fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have h1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  rw [h1, multiMittagLeffler_ones_one, Fin.sum_univ_two, sub_self, Real.rpow_zero, one_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.rpow_one, one_mul, ← Real.exp_add]
  have hlin : -1 * t + (t + t) = t := by ring
  rw [hlin]
  exact Real.one_le_exp ht0.le

end Real

namespace LaplaceTransform

/-- Concrete bivariate fractional Laplace evaluation: at $\alpha = 3 / 2$, $\beta = 1 / 2$,
$b = 1$, $a_1 = a_2 = 1$, and $s = 4$,
$\mathcal{L}_{\mathbb{R}}\{E_{(1, 3/2), 1}(-t, -t^{3/2})\}(4) = 2 / 11$. -/
theorem realLaplaceTransform_multiMittagLeffler_bivariate_example :
    realLaplaceTransform (fun t ↦
      Real.multiMittagLeffler ![1, 3 / 2] 1 ![-t, -t ^ (3 / 2 : ℝ)]) 4 = 2 / 11 := by
  have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have h4_32 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have h := realLaplaceTransform_rpow_mul_multiMittagLeffler_fin_two
    (α := 3 / 2) (β := 1 / 2) (b := 1) (a₁ := 1) (a₂ := 1) (s := 4)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num)
    (by rw [h4_half, h4_32]; norm_num)
  have hfun : (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) *
      Real.multiMittagLeffler ![(3 / 2 : ℝ) - 1 / 2, 3 / 2] 1
        ![-1 * t ^ ((3 / 2 : ℝ) - 1 / 2), -1 * t ^ (3 / 2 : ℝ)]) =
      fun t : ℝ ↦ Real.multiMittagLeffler ![1, 3 / 2] 1 ![-t, -t ^ (3 / 2 : ℝ)] := by
    ext t
    rw [sub_self, Real.rpow_zero, one_mul, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
      Real.rpow_one, neg_one_mul, neg_one_mul]
  rw [← hfun, h, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, h4_half, h4_32]
  norm_num

/-- When the convergence-abscissa bound $|a_1| s^\beta + |a_2| < s^\alpha$ is violated at
$\alpha = 2$, $\beta = 1$, $b = 1$, $a_1 = 0$, $a_2 = -4$, and $s = 1$, the real Laplace transform
does not equal the formal rational expression $s^{\alpha - b} / (s^\alpha + a_1 s^\beta + a_2)
= -1 / 3$. -/
theorem realLaplaceTransform_multiMittagLeffler_abscissa_ne :
    realLaplaceTransform (fun t ↦ t ^ ((1 : ℝ) - 1) *
      Real.multiMittagLeffler ![(2 : ℝ) - 1, 2] 1
        ![-0 * t ^ ((2 : ℝ) - 1), -(-4) * t ^ (2 : ℝ)]) 1 ≠
      (1 : ℝ) ^ ((2 : ℝ) - 1) / ((1 : ℝ) ^ (2 : ℝ) + 0 * (1 : ℝ) ^ (1 : ℝ) + (-4)) := by
  rw [realLaplaceTransform_def,
    MeasureTheory.integral_undef Real.not_integrableOn_multiMittagLeffler_abscissa_counterexample]
  norm_num

/-- When $\sum_i |c_i| s^{-a_i} < 1$ is violated with non-zero bivariate weights $a = (1, 1)$,
$b = 1$, $c = (1, 1)$, and $s = 1$, the real Laplace transform does not equal the formal rational
expression $s^{-b} / (1 - \sum_i c_i s^{-a_i}) = -1$. -/
theorem realLaplaceTransform_multiMittagLeffler_ones_ne :
    realLaplaceTransform (fun t ↦ t ^ ((1 : ℝ) - 1) *
      Real.multiMittagLeffler ![1, 1] 1 ![1 * t ^ (1 : ℝ), 1 * t ^ (1 : ℝ)]) 1 ≠
      (1 : ℝ) ^ (-(1 : ℝ)) /
        (1 - ∑ i : Fin 2, (![(1 : ℝ), 1] i) * (1 : ℝ) ^ (-(![(1 : ℝ), 1] i))) := by
  rw [realLaplaceTransform_def,
    MeasureTheory.integral_undef Real.not_integrableOn_multiMittagLeffler_ones_counterexample,
    Fin.sum_univ_two]
  norm_num

end LaplaceTransform
