module

public import PaperLib.Probability.MarkovChain.RelaxationTime

/-!
# Spectral Contraction and Maximal Inequalities for Lazy Reversible Chains

Spectral nonnegativity, Cesàro domination in $\ell^2(\pi)$, and dyadic maximal inequalities for
finite-state lazy reversible Markov chains whose diagonal entries satisfy $P(x, x) \ge \frac{1}{2}$
for every state $x$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

This module introduces no new definitions; it operates on `Matrix.meanZeroEigenvalues`,
`Matrix.meanZeroSubmodule`, `ProbabilityTheory.IsStochasticMatrix`,
`ProbabilityTheory.IsReversibleMeasure`, `ProbabilityTheory.IsProbDist`, and
`ProbabilityTheory.l2Inner` from `PaperLib.Probability.MarkovChain.RelaxationTime`.

## Main results

* `PaperLib.Probability.meanZeroEigenvalues_nonneg_of_lazy`: every mean-zero eigenvalue $\lambda_j$
  of a finite reversible stochastic matrix with $P(x, x) \ge \frac{1}{2}$ for all $x$ satisfies
  $0 \le \lambda_j \le 1$.
* `PaperLib.Probability.scalar_spectral_maximal_bound`: scalar maximal inequality
  $T \sum_{k=T}^{2T - 1} \lambda^{2k} (1 - \lambda)^2 \le \lambda^T$ for $\lambda \in [0, 1]$ and
  $T \ge 1$.
* `PaperLib.Probability.l2NormSq_pow_le_cesaroMatrix`: $\ell^2(\pi)$ Cesàro domination
  $\langle P^{t_0} g, P^{t_0} g \rangle_\pi \le \langle Q_{t_0} g, Q_{t_0} g \rangle_\pi$ for
  mean-zero $g$ and $Q_{t_0} = \frac{1}{t_0} \sum_{s=0}^{t_0 - 1} P^s$.
* `PaperLib.Probability.sum_pi_mul_sq_sup_Icc_le`: dyadic $\ell^2(\pi)$ maximal inequality
  $\sum_z \pi(z) (\max_{2 t_0 \le s \le 4 t_0} |(P^s g)(z)|)^2 \le 4\,\langle P^{t_0} g,
  P^{t_0} g \rangle_\pi$ for mean-zero $g$ and $t_0 \ge 1$.

## References

* Y. Peres and P. Sousi, *Mixing times are hitting times of large sets*, J. Theor. Probab. **28**
  (2015), no. 2, 488–519.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017, Chapter 12 and
  Chapter 24.
* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory

namespace PaperLib.Probability

section LazyEigenvalues

/-- Quadratic-form nonnegativity for a lazy reversible stochastic matrix:
$\langle f, P f \rangle_\pi \ge 0$ whenever $P(x, x) \ge 1 / 2$ for every $x \in S$. -/
private lemma l2Inner_mulVec_nonneg_of_lazy {S : Type*} [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x : S, 0 < π x)
    (hlazy : ∀ x : S, (1 / 2 : ℝ) ≤ P x x) (f : S → ℝ) :
    0 ≤ l2Inner π f (P *ᵥ f) := by
  classical
  have hterm (x y : S) :
      π x * P x y * (f x * f y) ≥
        if x = y then π x * P x x * f x ^ 2
        else -(1 / 2 : ℝ) * (π x * P x y * (f x ^ 2 + f y ^ 2)) := by
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, sq]
      linarith
    · simp only [hxy, ↓reduceIte]
      have hcoeff : 0 ≤ π x * P x y := mul_nonneg (hπ x).le (hP.nonneg x y)
      have hsq : 0 ≤ (f x + f y) ^ 2 := sq_nonneg (f x + f y)
      nlinarith
  have hl2 : l2Inner π f (P *ᵥ f) = ∑ x : S, ∑ y : S, π x * P x y * (f x * f y) := by
    simp only [l2Inner_def, mulVec, dotProduct]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have hge :
      ∑ x : S, ∑ y : S,
        (if x = y then π x * P x x * f x ^ 2
          else -(1 / 2 : ℝ) * (π x * P x y * (f x ^ 2 + f y ^ 2))) ≤
      l2Inner π f (P *ᵥ f) := by
    rw [hl2]
    exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hterm x y
  have hsplit :
      (∑ x : S, ∑ y : S,
        if x = y then π x * P x x * f x ^ 2
        else -(1 / 2 : ℝ) * (π x * P x y * (f x ^ 2 + f y ^ 2))) =
      ∑ x : S, π x * (2 * P x x - 1) * f x ^ 2 := by
    have hrewrite (x y : S) :
        (if x = y then π x * P x x * f x ^ 2
          else -(1 / 2 : ℝ) * (π x * P x y * (f x ^ 2 + f y ^ 2))) =
        (if x = y then 2 * (π x * P x x * f x ^ 2) else 0) -
          (1 / 2 : ℝ) * (π x * P x y * f x ^ 2) -
          (1 / 2 : ℝ) * (π x * P x y * f y ^ 2) := by
      split_ifs with hxy
      · subst hxy; ring
      · ring
    simp_rw [hrewrite, sum_sub_distrib]
    have hdiag :
        (∑ x : S, ∑ y : S, if x = y then 2 * (π x * P x x * f x ^ 2) else 0) =
          ∑ x : S, 2 * (π x * P x x * f x ^ 2) :=
      sum_congr rfl fun x _ ↦ by simp
    have hfirst :
        (∑ x : S, ∑ y : S, (1 / 2 : ℝ) * (π x * P x y * f x ^ 2)) =
          ∑ x : S, (1 / 2 : ℝ) * (π x * f x ^ 2) := by
      refine sum_congr rfl fun x _ ↦ ?_
      have : (∑ y : S, (1 / 2 : ℝ) * (π x * P x y * f x ^ 2)) =
          (1 / 2 : ℝ) * (π x * f x ^ 2) * ∑ y : S, P x y := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
      rw [this, hP.row_sum x, mul_one]
    have hsecond :
        (∑ x : S, ∑ y : S, (1 / 2 : ℝ) * (π x * P x y * f y ^ 2)) =
          ∑ y : S, (1 / 2 : ℝ) * (π y * f y ^ 2) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      have : (∑ x : S, (1 / 2 : ℝ) * (π x * P x y * f y ^ 2)) =
          (1 / 2 : ℝ) * (π y * f y ^ 2) * ∑ x : S, P y x := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        calc (1 / 2 : ℝ) * (π x * P x y * f y ^ 2)
            = (1 / 2 : ℝ) * ((π x * P x y) * f y ^ 2) := by ring
          _ = (1 / 2 : ℝ) * ((π y * P y x) * f y ^ 2) := by rw [hrev x y]
          _ = (1 / 2 : ℝ) * (π y * f y ^ 2) * P y x := by ring
      rw [this, hP.row_sum y, mul_one]
    rw [hdiag, hfirst, hsecond, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [hsplit] at hge
  refine le_trans ?_ hge
  refine sum_nonneg fun x _ ↦ ?_
  have h1 : 0 ≤ 2 * P x x - 1 := by linarith [hlazy x]
  exact mul_nonneg (mul_nonneg (hπ x).le h1) (sq_nonneg (f x))

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every mean-zero eigenvalue $\lambda_j$ of a lazy reversible stochastic matrix satisfies
$0 \le \lambda_j \le 1$. -/
theorem meanZeroEigenvalues_nonneg_of_lazy {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x : S, 0 < π x) (hlazy : ∀ x : S, (1 / 2 : ℝ) ≤ P x x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    0 ≤ meanZeroEigenvalues hP hrev hπ j ∧ meanZeroEigenvalues hP hrev hπ j ≤ 1 := by
  refine ⟨?_, (abs_le.mp (abs_meanZeroEigenvalues_le_one hP hrev hπ_prob hπ j)).2⟩
  set u : EuclideanSpace ℝ S := (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)
  let f : S → ℝ := fun x ↦ u x / √(π x)
  have hmul (x : S) : √(π x) * f x = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hPf : P *ᵥ f = meanZeroEigenvalues hP hrev hπ j • f := by
    rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
    exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j
  have hnorm : l2Inner π f f = 1 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f f,
      show (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S) = u by
        ext x; exact hmul x,
      real_inner_self_eq_norm_sq]
    have hu : ‖u‖ = 1 := (meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j
    rw [hu, one_pow]
  have hnonneg : 0 ≤ l2Inner π f (P *ᵥ f) := l2Inner_mulVec_nonneg_of_lazy hP hrev hπ hlazy f
  rw [hPf, l2Inner_comm, l2Inner_smul_left, hnorm, mul_one] at hnonneg
  exact hnonneg

end LazyEigenvalues

section ScalarMaximal

/-- Telescoping sum over `Finset.Ico a b`:
$\sum_{k=a}^{b-1} (f(k+1) - f(k)) = f(b) - f(a)$ for $a \le b$. -/
private lemma sum_Ico_sub_eq {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    rw [sum_Ico_succ_top hle, ih]
    ring

/-- Elementary scalar maximal inequality for $\lambda \in [0, 1]$ and $T \ge 1$:
$T \sum_{k=T}^{2T - 1} \lambda^{2k} (1 - \lambda)^2 \le \lambda^T$. -/
theorem scalar_spectral_maximal_bound {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ) * ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) ^ 2 ≤ lam ^ T := by
  have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  have htelesc : ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) ≤ lam ^ (2 * T) := by
    have hstep (k : ℕ) : lam ^ (2 * k) * (1 - lam) ≤ lam ^ (2 * k) - lam ^ (2 * (k + 1)) := by
      have hsq : lam ^ 2 ≤ lam := by nlinarith
      have hpow : 0 ≤ lam ^ (2 * k) := pow_nonneg h0 _
      have hexp : lam ^ (2 * (k + 1)) = lam ^ (2 * k) * lam ^ 2 := by
        rw [Nat.mul_add, pow_add, mul_one]
      rw [hexp]
      nlinarith
    have hsum_le :
        ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) ≤
          ∑ k ∈ Ico T (2 * T), (lam ^ (2 * k) - lam ^ (2 * (k + 1))) :=
      sum_le_sum fun k _ ↦ hstep k
    have htel :
        ∑ k ∈ Ico T (2 * T), (lam ^ (2 * k) - lam ^ (2 * (k + 1))) =
          lam ^ (2 * T) - lam ^ (2 * (2 * T)) := by
      have h := sum_Ico_sub_eq (by omega : T ≤ 2 * T) (fun k : ℕ ↦ lam ^ (2 * k))
      have hneg := congrArg Neg.neg h
      rw [← sum_neg_distrib] at hneg
      have hl :
          ∑ k ∈ Ico T (2 * T), -(lam ^ (2 * (k + 1)) - lam ^ (2 * k)) =
            ∑ k ∈ Ico T (2 * T), (lam ^ (2 * k) - lam ^ (2 * (k + 1))) :=
        sum_congr rfl fun k _ ↦ by ring
      linarith
    have hnonneg : 0 ≤ lam ^ (2 * (2 * T)) := pow_nonneg h0 _
    linarith
  have hmul :
      (T : ℝ) * ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) ^ 2 ≤
        ((T : ℝ) * (1 - lam) * lam ^ T) * lam ^ T := by
    have hlhs :
        (T : ℝ) * ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) ^ 2 =
          ((T : ℝ) * (1 - lam)) * ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hlhs]
    calc ((T : ℝ) * (1 - lam)) * ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam)
        ≤ ((T : ℝ) * (1 - lam)) * lam ^ (2 * T) :=
            mul_le_mul_of_nonneg_left htelesc (mul_nonneg (Nat.cast_nonneg T) h1m)
      _ = ((T : ℝ) * (1 - lam) * lam ^ T) * lam ^ T := by
            rw [two_mul, pow_add]; ring
  have hgeom : (T : ℝ) * (1 - lam) * lam ^ T ≤ 1 := by
    have hsum_ge : (T : ℝ) * lam ^ (T - 1) ≤ ∑ i ∈ range T, lam ^ i := by
      have hcard : (T : ℝ) * lam ^ (T - 1) = ∑ _i ∈ range T, lam ^ (T - 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]
      rw [hcard]
      exact sum_le_sum fun i hi ↦
        pow_le_pow_of_le_one h0 h1 (by have := mem_range.mp hi; omega)
    have hmul_geom : (T : ℝ) * (1 - lam) * lam ^ (T - 1) ≤ 1 - lam ^ T := by
      have hgs : (∑ i ∈ range T, lam ^ i) * (1 - lam) = 1 - lam ^ T := by
        have h := mul_neg_geom_sum lam T
        linarith [show (lam - 1) * ∑ i ∈ range T, lam ^ i =
            -((∑ i ∈ range T, lam ^ i) * (1 - lam)) by ring,
          show lam ^ T - 1 = -(1 - lam ^ T) by ring]
      have hle := mul_le_mul_of_nonneg_right hsum_ge h1m
      rw [hgs] at hle
      linarith
    have h1le : (T : ℝ) * (1 - lam) * lam ^ (T - 1) ≤ 1 := by
      linarith [pow_nonneg h0 T]
    have hpow_eq : lam ^ T = lam ^ (T - 1) * lam := by
      conv_lhs => rw [show T = (T - 1) + 1 by omega, pow_succ]
    rw [hpow_eq]
    have : (T : ℝ) * (1 - lam) * (lam ^ (T - 1) * lam) =
        ((T : ℝ) * (1 - lam) * lam ^ (T - 1)) * lam := by ring
    rw [this]
    have hnonneg : 0 ≤ (T : ℝ) * (1 - lam) * lam ^ (T - 1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg T) h1m) (pow_nonneg h0 _)
    nlinarith
  calc (T : ℝ) * ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) ^ 2
      ≤ ((T : ℝ) * (1 - lam) * lam ^ T) * lam ^ T := hmul
    _ ≤ 1 * lam ^ T := mul_le_mul_of_nonneg_right hgeom (pow_nonneg h0 T)
    _ = lam ^ T := one_mul _

end ScalarMaximal

section SpectralExpansion

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Coordinate action of `symmetrizedMarkov P π ^ k` on $x \mapsto \sqrt{\pi(x)} g(x)$. -/
private lemma toEuclideanLin_symmetrizedMarkov_pow_mul_sqrt {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x : S, 0 < π x) (k : ℕ) (g : S → ℝ) :
    (symmetrizedMarkov P π ^ k).toEuclideanLin (WithLp.toLp 2 (fun x ↦ √(π x) * g x)) =
      WithLp.toLp 2 (fun x ↦ √(π x) * ((P ^ k) *ᵥ g) x) := by
  rw [symmetrizedMarkov_pow hπ k]
  ext x
  simp only [toLpLin_apply, mulVec, dotProduct, symmetrizedMarkov_apply, PiLp.toLp_apply, mul_sum]
  exact sum_congr rfl fun y _ ↦ by
    have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
    field_simp [hsy]

/-- Restriction power applied to a vector in `meanZeroSubmodule π` equals the ambient power. -/
private lemma coe_symmetrizedMarkovRestrict_pow_apply {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x : S, 0 < π x)
    (k : ℕ) (w : meanZeroSubmodule π) :
    (((symmetrizedMarkovRestrict hP hrev hπ ^ k) w : meanZeroSubmodule π) : EuclideanSpace ℝ S) =
      (symmetrizedMarkov P π ^ k).toEuclideanLin (w : EuclideanSpace ℝ S) := by
  induction k with
  | zero => simp [Matrix.toLpLin_one]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_symmetrizedMarkovRestrict_apply, ih, pow_succ',
      Matrix.toLpLin_mul]
    rfl

/-- Eigenbasis inner-product formula for powers of `symmetrizedMarkovRestrict`. -/
private lemma inner_meanZeroEigenvectorBasis_pow {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x : S, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (k : ℕ) (w : meanZeroSubmodule π) :
    ⟪meanZeroEigenvectorBasis hP hrev hπ j,
        (symmetrizedMarkovRestrict hP hrev hπ ^ k) w⟫ =
      meanZeroEigenvalues hP hrev hπ j ^ k * ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      ← (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ)
        (meanZeroEigenvectorBasis hP hrev hπ j)
        ((symmetrizedMarkovRestrict hP hrev hπ ^ k) w),
      apply_meanZeroEigenvectorBasis hP hrev hπ j, inner_smul_left, conj_trivial, ih]
    ring

omit [DecidableEq S] in
/-- Weighted mean-zero vector $x \mapsto \sqrt{\pi(x)}\,g(x)$ inside `meanZeroSubmodule π`. -/
private noncomputable def weightedMeanZeroVec {π : S → ℝ} (hπ_prob : IsProbDist π)
    {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) : meanZeroSubmodule π :=
  ⟨WithLp.toLp 2 (fun x ↦ √(π x) * g x),
    (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg g).mpr hg⟩

omit [DecidableEq S] in
private lemma coe_weightedMeanZeroVec {π : S → ℝ} (hπ_prob : IsProbDist π)
    {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) :
    (weightedMeanZeroVec hπ_prob hg : EuclideanSpace ℝ S) =
      WithLp.toLp 2 (fun x ↦ √(π x) * g x) := rfl

/-- General Parseval reduction for any function $f : S \to \mathbb{R}$ whose weighted vector
$x \mapsto \sqrt{\pi(x)}\,f(x)$ agrees with a vector $u \in \text{meanZeroSubmodule }\pi$
having eigenbasis coordinates $\langle e_j, u \rangle = a_j \langle e_j, w \rangle$. -/
private lemma l2Inner_self_eq_sum_eigenvalues {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x : S, 0 < π x) {f : S → ℝ} {u w : meanZeroSubmodule π}
    {a : Fin (Module.finrank ℝ (meanZeroSubmodule π)) → ℝ}
    (hcoe : (u : EuclideanSpace ℝ S) = WithLp.toLp 2 (fun x ↦ √(π x) * f x))
    (hinner : ∀ j, ⟪meanZeroEigenvectorBasis hP hrev hπ j, u⟫ =
      a j * ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫) :
    l2Inner π f f =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        a j ^ 2 * ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫ ^ 2 := by
  have hnorm : l2Inner π f f = ‖u‖ ^ 2 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg, real_inner_self_eq_norm_sq, ← hcoe]
    rfl
  rw [hnorm, ← (meanZeroEigenvectorBasis hP hrev hπ).sum_sq_norm_inner_right u]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hinner j, Real.norm_eq_abs, sq_abs, mul_pow]

/-- Parseval identity for `l2Inner π ((P ^ k) *ᵥ g) ((P ^ k) *ᵥ g)` on a mean-zero function $g$. -/
private lemma l2Inner_pow_eq_sum_eigenvalues {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x : S, 0 < π x) {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) (k : ℕ) :
    l2Inner π ((P ^ k) *ᵥ g) ((P ^ k) *ᵥ g) =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        meanZeroEigenvalues hP hrev hπ j ^ (2 * k) *
          ⟪meanZeroEigenvectorBasis hP hrev hπ j, weightedMeanZeroVec hπ_prob hg⟫ ^ 2 := by
  have h := l2Inner_self_eq_sum_eigenvalues hP hrev hπ_prob hπ
    (u := (symmetrizedMarkovRestrict hP hrev hπ ^ k) (weightedMeanZeroVec hπ_prob hg))
    (w := weightedMeanZeroVec hπ_prob hg)
    (a := fun j ↦ meanZeroEigenvalues hP hrev hπ j ^ k)
    (by
      rw [coe_symmetrizedMarkovRestrict_pow_apply, coe_weightedMeanZeroVec]
      exact toEuclideanLin_symmetrizedMarkov_pow_mul_sqrt hπ k g)
    (fun j ↦ inner_meanZeroEigenvectorBasis_pow hP hrev hπ j k _)
  rw [h]
  exact sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm k 2]

/-- Parseval identity for the one-step difference `(P ^ (k + 1) - P ^ k) *ᵥ g` on mean-zero $g$. -/
private lemma l2Inner_pow_succ_sub_pow_eq_sum_eigenvalues {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x : S, 0 < π x) {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) (k : ℕ) :
    l2Inner π ((P ^ (k + 1) - P ^ k) *ᵥ g) ((P ^ (k + 1) - P ^ k) *ᵥ g) =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (meanZeroEigenvalues hP hrev hπ j ^ (2 * k) *
          (1 - meanZeroEigenvalues hP hrev hπ j) ^ 2) *
          ⟪meanZeroEigenvectorBasis hP hrev hπ j, weightedMeanZeroVec hπ_prob hg⟫ ^ 2 := by
  let R := symmetrizedMarkovRestrict hP hrev hπ
  let w := weightedMeanZeroVec hπ_prob hg
  have h := l2Inner_self_eq_sum_eigenvalues hP hrev hπ_prob hπ
    (f := (P ^ (k + 1) - P ^ k) *ᵥ g) (u := (R ^ (k + 1)) w - (R ^ k) w) (w := w)
    (a := fun j ↦ meanZeroEigenvalues hP hrev hπ j ^ (k + 1) -
      meanZeroEigenvalues hP hrev hπ j ^ k)
    (by
      rw [Submodule.coe_sub, coe_symmetrizedMarkovRestrict_pow_apply,
        coe_symmetrizedMarkovRestrict_pow_apply, coe_weightedMeanZeroVec,
        toEuclideanLin_symmetrizedMarkov_pow_mul_sqrt hπ (k + 1) g,
        toEuclideanLin_symmetrizedMarkov_pow_mul_sqrt hπ k g]
      ext x
      simp only [PiLp.sub_apply, sub_mulVec, Pi.sub_apply]
      ring)
    (fun j ↦ by
      rw [inner_sub_right, inner_meanZeroEigenvectorBasis_pow hP hrev hπ j (k + 1) w,
        inner_meanZeroEigenvectorBasis_pow hP hrev hπ j k w]
      ring)
  rw [h]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsq :
      (meanZeroEigenvalues hP hrev hπ j ^ (k + 1) - meanZeroEigenvalues hP hrev hπ j ^ k) ^ 2 =
        meanZeroEigenvalues hP hrev hπ j ^ (2 * k) *
          (1 - meanZeroEigenvalues hP hrev hπ j) ^ 2 := by
    rw [pow_succ, two_mul, pow_add]
    ring
  rw [hsq]

/-- Parseval identity for the Cesàro average `(1 / t₀) ∑_{s=0}^{t₀ - 1} P^s` on mean-zero $g$. -/
private lemma l2Inner_cesaro_eq_sum_eigenvalues {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x : S, 0 < π x) {g : S → ℝ} (hg : l2Inner π g (fun _ ↦ 1) = 0) (t₀ : ℕ) :
    l2Inner π (((1 / (t₀ : ℝ)) • ∑ s ∈ range t₀, P ^ s) *ᵥ g)
        (((1 / (t₀ : ℝ)) • ∑ s ∈ range t₀, P ^ s) *ᵥ g) =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        ((1 / (t₀ : ℝ)) * ∑ s ∈ range t₀, meanZeroEigenvalues hP hrev hπ j ^ s) ^ 2 *
          ⟪meanZeroEigenvectorBasis hP hrev hπ j, weightedMeanZeroVec hπ_prob hg⟫ ^ 2 := by
  let R := symmetrizedMarkovRestrict hP hrev hπ
  let w := weightedMeanZeroVec hπ_prob hg
  refine l2Inner_self_eq_sum_eigenvalues hP hrev hπ_prob hπ
    (u := (1 / (t₀ : ℝ)) • ∑ s ∈ range t₀, (R ^ s) w) (w := w)
    (a := fun j ↦ (1 / (t₀ : ℝ)) * ∑ s ∈ range t₀, meanZeroEigenvalues hP hrev hπ j ^ s)
    (by
      simp only [Submodule.coe_smul, Submodule.coe_sum]
      have hsum :
          (∑ s ∈ range t₀, (((R ^ s) w : meanZeroSubmodule π) : EuclideanSpace ℝ S)) =
            ∑ s ∈ range t₀, WithLp.toLp 2 (fun x ↦ √(π x) * ((P ^ s) *ᵥ g) x) :=
        sum_congr rfl fun s _ ↦ by
          rw [coe_symmetrizedMarkovRestrict_pow_apply hP hrev hπ s w, coe_weightedMeanZeroVec]
          exact toEuclideanLin_symmetrizedMarkov_pow_mul_sqrt hπ s g
      rw [hsum]
      ext x
      have hsum_apply :
          (∑ s ∈ range t₀,
            (WithLp.toLp 2 (fun y ↦ √(π y) * ((P ^ s) *ᵥ g) y) : EuclideanSpace ℝ S)) x =
          ∑ s ∈ range t₀, √(π x) * ((P ^ s) *ᵥ g) x := by
        simp
      rw [PiLp.smul_apply, smul_eq_mul, hsum_apply, PiLp.toLp_apply, smul_mulVec, sum_mulVec,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_sum]
      ring)
    (fun j ↦ by
      simp only [inner_smul_right, inner_sum]
      have hterms :
          ∑ s ∈ range t₀, ⟪meanZeroEigenvectorBasis hP hrev hπ j, (R ^ s) w⟫ =
            (∑ s ∈ range t₀, meanZeroEigenvalues hP hrev hπ j ^ s) *
              ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫ := by
        rw [sum_mul]
        exact sum_congr rfl fun s _ ↦ inner_meanZeroEigenvectorBasis_pow hP hrev hπ j s w
      rw [hterms, mul_assoc])

/-- $\ell^2(\pi)$ Cesàro domination for lazy reversible chains: for every mean-zero function $g$
and $t_0 \ge 1$, $\langle P^{t_0} g, P^{t_0} g \rangle_\pi \le
\langle Q_{t_0} g, Q_{t_0} g \rangle_\pi$, where $Q_{t_0} = \frac{1}{t_0} \sum_{s=0}^{t_0 - 1} P^s$.
-/
theorem l2NormSq_pow_le_cesaroMatrix {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x : S, 0 < π x) (hlazy : ∀ x : S, (1 / 2 : ℝ) ≤ P x x) {g : S → ℝ}
    (hg : l2Inner π g (fun _ ↦ 1) = 0) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) :
    l2Inner π (P ^ t₀ *ᵥ g) (P ^ t₀ *ᵥ g) ≤
      l2Inner π (((1 / (t₀ : ℝ)) • ∑ s ∈ range t₀, P ^ s) *ᵥ g)
        (((1 / (t₀ : ℝ)) • ∑ s ∈ range t₀, P ^ s) *ᵥ g) := by
  rw [l2Inner_pow_eq_sum_eigenvalues hP hrev hπ_prob hπ hg t₀,
    l2Inner_cesaro_eq_sum_eigenvalues hP hrev hπ_prob hπ hg t₀]
  refine sum_le_sum fun j _ ↦ ?_
  have ⟨h0, h1⟩ := meanZeroEigenvalues_nonneg_of_lazy hP hrev hπ_prob hπ hlazy j
  set lam : ℝ := meanZeroEigenvalues hP hrev hπ j
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  have havg : lam ^ t₀ ≤ (1 / (t₀ : ℝ)) * ∑ s ∈ range t₀, lam ^ s := by
    have hsum : (t₀ : ℝ) * lam ^ t₀ ≤ ∑ s ∈ range t₀, lam ^ s := by
      rw [show (t₀ : ℝ) * lam ^ t₀ = ∑ _s ∈ range t₀, lam ^ t₀ by
        rw [sum_const, card_range, nsmul_eq_mul]]
      exact sum_le_sum fun s hs ↦
        pow_le_pow_of_le_one h0 h1 (by have := mem_range.mp hs; omega)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ht₀_pos]
    linarith
  have hsq : lam ^ (2 * t₀) ≤ ((1 / (t₀ : ℝ)) * ∑ s ∈ range t₀, lam ^ s) ^ 2 := by
    rw [two_mul, pow_add, ← sq]
    exact pow_le_pow_left₀ (pow_nonneg h0 t₀) havg 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Dyadic $\ell^2(\pi)$ maximal inequality for lazy reversible chains: for every mean-zero
function $g$ and $t_0 \ge 1$,
$\sum_{z \in S} \pi(z) (\max_{2 t_0 \le s \le 4 t_0} |(P^s g)(z)|)^2 \le
4\,\langle P^{t_0} g, P^{t_0} g \rangle_\pi$. -/
theorem sum_pi_mul_sq_sup_Icc_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x : S, 0 < π x) (hlazy : ∀ x : S, (1 / 2 : ℝ) ≤ P x x) {g : S → ℝ}
    (hg : l2Inner π g (fun _ ↦ 1) = 0) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) :
    ∑ z : S, π z *
        ((Icc (2 * t₀) (4 * t₀)).sup' (nonempty_Icc.mpr (by omega))
          (fun s ↦ |((P ^ s) *ᵥ g) z|)) ^ 2 ≤
      4 * l2Inner π (P ^ t₀ *ᵥ g) (P ^ t₀ *ᵥ g) := by
  set T : ℕ := 2 * t₀
  have hT_ge : 1 ≤ T := by omega
  have h2T : 2 * T = 4 * t₀ := by omega
  have hne : (Icc T (2 * T)).Nonempty := nonempty_Icc.mpr (by omega)
  have hpt (z : S) :
      ((Icc T (2 * T)).sup' hne (fun s ↦ |((P ^ s) *ᵥ g) z|)) ^ 2 ≤
        2 * ((P ^ T *ᵥ g) z) ^ 2 +
          2 * (T : ℝ) * ∑ k ∈ Ico T (2 * T), (((P ^ (k + 1) - P ^ k) *ᵥ g) z) ^ 2 := by
    have hsup_le :
        (Icc T (2 * T)).sup' hne (fun s ↦ |((P ^ s) *ᵥ g) z|) ≤
          |((P ^ T) *ᵥ g) z| + ∑ k ∈ Ico T (2 * T), |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)| := by
      refine sup'_le _ _ fun s hs ↦ ?_
      have hsT : T ≤ s := (mem_Icc.mp hs).1
      have hs2T : s ≤ 2 * T := (mem_Icc.mp hs).2
      have htel :
          ((P ^ s) *ᵥ g) z =
            ((P ^ T) *ᵥ g) z + ∑ k ∈ Ico T s, (((P ^ (k + 1) - P ^ k) *ᵥ g) z) := by
        have h := sum_Ico_sub_eq hsT (fun k : ℕ ↦ ((P ^ k) *ᵥ g) z)
        have hcongr :
            ∑ k ∈ Ico T s, (((P ^ (k + 1) - P ^ k) *ᵥ g) z) =
              ∑ k ∈ Ico T s, (((P ^ (k + 1)) *ᵥ g) z - ((P ^ k) *ᵥ g) z) :=
          sum_congr rfl fun k _ ↦ by simp [sub_mulVec]
        rw [hcongr, h]
        ring
      have habs :
          |((P ^ s) *ᵥ g) z| ≤
            |((P ^ T) *ᵥ g) z| + ∑ k ∈ Ico T s, |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)| := by
        rw [htel]
        have h1 := abs_add_le (((P ^ T) *ᵥ g) z)
          (∑ k ∈ Ico T s, (((P ^ (k + 1) - P ^ k) *ᵥ g) z))
        have h2 := abs_sum_le_sum_abs (fun k ↦ (((P ^ (k + 1) - P ^ k) *ᵥ g) z)) (Ico T s)
        linarith
      have hsub :
          ∑ k ∈ Ico T s, |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)| ≤
            ∑ k ∈ Ico T (2 * T), |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)| :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hs2T) fun _ _ _ ↦ abs_nonneg _
      linarith
    have hsup_nonneg : 0 ≤ (Icc T (2 * T)).sup' hne (fun s ↦ |((P ^ s) *ᵥ g) z|) :=
      le_trans (abs_nonneg _) (le_sup' (fun s ↦ |((P ^ s) *ᵥ g) z|) (left_mem_Icc.mpr (by omega)))
    have hsq1 :
        ((Icc T (2 * T)).sup' hne (fun s ↦ |((P ^ s) *ᵥ g) z|)) ^ 2 ≤
          2 * |((P ^ T) *ᵥ g) z| ^ 2 +
            2 * (∑ k ∈ Ico T (2 * T), |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)|) ^ 2 := by
      have hle2 := pow_le_pow_left₀ hsup_nonneg hsup_le 2
      have hab := sq_nonneg (|((P ^ T) *ᵥ g) z| -
        ∑ k ∈ Ico T (2 * T), |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)|)
      nlinarith
    have hcs :
        (∑ k ∈ Ico T (2 * T), |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)|) ^ 2 ≤
          (T : ℝ) * ∑ k ∈ Ico T (2 * T), (((P ^ (k + 1) - P ^ k) *ᵥ g) z) ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq (Ico T (2 * T)) (fun _ ↦ (1 : ℝ))
        (fun k ↦ |(((P ^ (k + 1) - P ^ k) *ᵥ g) z)|)
      simp only [one_mul, one_pow, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, sq_abs] at h
      have hcard : ((2 * T - T : ℕ) : ℝ) = (T : ℝ) := by
        rw [show 2 * T - T = T by omega]
      rwa [hcard] at h
    rw [sq_abs] at hsq1
    nlinarith
  have hsum_step :
      ∑ z : S, π z * ((Icc T (2 * T)).sup' hne (fun s ↦ |((P ^ s) *ᵥ g) z|)) ^ 2 ≤
        2 * l2Inner π ((P ^ T) *ᵥ g) ((P ^ T) *ᵥ g) +
          2 * (T : ℝ) *
            ∑ k ∈ Ico T (2 * T),
              l2Inner π ((P ^ (k + 1) - P ^ k) *ᵥ g) ((P ^ (k + 1) - P ^ k) *ᵥ g) := by
    have hle :
        ∑ z : S, π z * ((Icc T (2 * T)).sup' hne (fun s ↦ |((P ^ s) *ᵥ g) z|)) ^ 2 ≤
          ∑ z : S, π z * (2 * ((P ^ T *ᵥ g) z) ^ 2 +
            2 * (T : ℝ) * ∑ k ∈ Ico T (2 * T), (((P ^ (k + 1) - P ^ k) *ᵥ g) z) ^ 2) :=
      sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hpt z) (hπ z).le
    have heq :
        (∑ z : S, π z * (2 * ((P ^ T *ᵥ g) z) ^ 2 +
            2 * (T : ℝ) * ∑ k ∈ Ico T (2 * T), (((P ^ (k + 1) - P ^ k) *ᵥ g) z) ^ 2)) =
          2 * l2Inner π ((P ^ T) *ᵥ g) ((P ^ T) *ᵥ g) +
            2 * (T : ℝ) *
              ∑ k ∈ Ico T (2 * T),
                l2Inner π ((P ^ (k + 1) - P ^ k) *ᵥ g) ((P ^ (k + 1) - P ^ k) *ᵥ g) := by
      simp_rw [mul_add, sum_add_distrib]
      congr 1
      · rw [l2Inner_def, mul_sum]
        exact sum_congr rfl fun z _ ↦ by ring
      · simp_rw [← mul_assoc (π _), mul_sum, l2Inner_def]
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun z _ ↦ by ring
    exact hle.trans_eq heq
  have hspec :
      2 * l2Inner π ((P ^ T) *ᵥ g) ((P ^ T) *ᵥ g) +
        2 * (T : ℝ) *
          ∑ k ∈ Ico T (2 * T),
            l2Inner π ((P ^ (k + 1) - P ^ k) *ᵥ g) ((P ^ (k + 1) - P ^ k) *ᵥ g) ≤
      4 * l2Inner π (P ^ t₀ *ᵥ g) (P ^ t₀ *ᵥ g) := by
    let w := weightedMeanZeroVec hπ_prob hg
    rw [l2Inner_pow_eq_sum_eigenvalues hP hrev hπ_prob hπ hg T,
      l2Inner_pow_eq_sum_eigenvalues hP hrev hπ_prob hπ hg t₀]
    simp_rw [l2Inner_pow_succ_sub_pow_eq_sum_eigenvalues hP hrev hπ_prob hπ hg]
    rw [sum_comm]
    have hfactor :
        2 * (T : ℝ) *
          ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
            ∑ k ∈ Ico T (2 * T),
              (meanZeroEigenvalues hP hrev hπ j ^ (2 * k) *
                (1 - meanZeroEigenvalues hP hrev hπ j) ^ 2) *
                ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
          (2 * ((T : ℝ) * ∑ k ∈ Ico T (2 * T),
            meanZeroEigenvalues hP hrev hπ j ^ (2 * k) *
              (1 - meanZeroEigenvalues hP hrev hπ j) ^ 2)) *
            ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_mul]
      ring
    rw [hfactor, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    have ⟨h0, h1⟩ := meanZeroEigenvalues_nonneg_of_lazy hP hrev hπ_prob hπ hlazy j
    set lam : ℝ := meanZeroEigenvalues hP hrev hπ j
    have hpow_le : lam ^ (2 * T) ≤ lam ^ (2 * t₀) :=
      pow_le_pow_of_le_one h0 h1 (by omega)
    have hmax_le :
        (T : ℝ) * ∑ k ∈ Ico T (2 * T), lam ^ (2 * k) * (1 - lam) ^ 2 ≤ lam ^ (2 * t₀) := by
      have h := scalar_spectral_maximal_bound h0 h1 hT_ge
      rwa [show T = 2 * t₀ from rfl] at h
    have hc : 0 ≤ ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫ ^ 2 := sq_nonneg _
    nlinarith
  have hgoal_eq :
      (∑ z : S, π z *
          ((Icc (2 * t₀) (4 * t₀)).sup' (nonempty_Icc.mpr (by omega))
            (fun s ↦ |((P ^ s) *ᵥ g) z|)) ^ 2) =
      ∑ z : S, π z * ((Icc T (2 * T)).sup' hne (fun s ↦ |((P ^ s) *ᵥ g) z|)) ^ 2 := by
    refine sum_congr rfl fun z _ ↦ ?_
    congr 2
    simp only [T, h2T]
  rw [hgoal_eq]
  exact hsum_step.trans hspec

end SpectralExpansion

end PaperLib.Probability
