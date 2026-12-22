module

public import PaperLib.NumberTheory.EpsteinZeta.CrandallBessel
public import PaperLib.NumberTheory.EpsteinZeta.GaussianDeriv

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Multivariate Weierstrass Differentiation and Upper Crandall Partial Derivatives

This module establishes coordinatewise multi-index parity and factorial product factorizations for
the Crandall--Hermite derivative polynomials $P_{\alpha,\beta}$, multivariate Weierstrass
holomorphy and term-by-term multi-index differentiation on $\mathbb{C}^d$, parametric
differentiation of weighted Gaussian transforms, and closed-form multi-index partial derivative
identities for the real and complex upper Crandall functions $G_\nu$.

## Main declarations

* `MultiIndex.evenParityIndicator`, `MultiIndex.evenParityIndicator_def`,
  `MultiIndex.evenParityIndicator_zero`, `MultiIndex.evenParityIndicator_two_smul`,
  `MultiIndex.evenParityIndicator_eq_one_iff`, `MultiIndex.evenParityIndicator_eq_zero_iff`,
  `MultiIndex.eq_two_smul_div_two_iff`, `MultiIndex.two_smul_degree_div_two`,
  `MultiIndex.degree_le_half_of_two_smul_le`: coordinatewise even-parity indicator $\chi(\alpha)$
  and half-index arithmetic.
* `MultiIndex.choose_eq_prod`, `MultiIndex.factorial_sub_eq_prod_mul_factorial_sub_two_smul`,
  `MultiIndex.factorial_sub_div_factorial_sub_two_smul`,
  `MultiIndex.cast_factorial_sub_div_factorial_sub_two_smul`,
  `Real.crandallPoly_eq_prod_of_two_smul_le`, `Complex.crandallPoly_eq_prod_of_two_smul_le`,
  `Complex.continuous_crandallPoly`, `Complex.norm_crandallPoly_le_pow`: factorial product
  factorization, continuity, and polynomial growth bound of $P_{\alpha,\beta}$.
* `Complex.differentiableOn_tsum_of_summable_norm_pi`,
  `Complex.hasSum_partialDerivVec_tsum`: multivariate Weierstrass holomorphy and term-by-term
  multi-index partial differentiation on open subsets of `Fin d → ℂ`.
* `Complex.partialDerivVec_two_mul_integral_exp_mul_sq`: multi-index partial differentiation of
  weighted Gaussian transforms $2 \int_0^1 K(t) \exp(-\pi q(u) t^2)\,\mathrm{d}t$.
* `Complex.partialDerivVec_upperCrandall`, `Real.partialDerivVec_upperCrandall`: multi-index
  partial derivatives $\partial^\alpha G_\nu$ on the open complex cone and on
  $\mathbb{R}^d \setminus \{0\}$.

## References

* Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, Filipp N. Rybakov, *Zeta expansion for
  long-range interactions under periodic boundary conditions with applications to
  micromagnetics*, arXiv:2509.26274 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology

/-! ### Multi-index parity indicator and factorial product identities -/

namespace MultiIndex

section ParityAndProducts

variable {d : ℕ}

/-- Coordinatewise even-parity indicator $\chi(\alpha) \in \{0, 1\}$, equal to $1$ if every
coordinate $\alpha_i$ is even and $0$ otherwise. -/
def evenParityIndicator (α : MultiIndex d) : ℕ :=
  if ∀ i : Fin d, Even (α i) then 1 else 0

/-- Definitional unfolding of `MultiIndex.evenParityIndicator`. -/
theorem evenParityIndicator_def (α : MultiIndex d) :
    α.evenParityIndicator = if ∀ i : Fin d, Even (α i) then 1 else 0 := by
  rw [evenParityIndicator]

@[simp, grind =]
theorem evenParityIndicator_zero : evenParityIndicator (0 : MultiIndex d) = 1 := by
  simp [evenParityIndicator]

@[grind =]
theorem evenParityIndicator_two_smul (β : MultiIndex d) :
    evenParityIndicator (2 • β) = 1 := by
  simp [evenParityIndicator]

/-- Characterization `α.evenParityIndicator = 1 ↔ ∀ i, Even (α i)`. -/
theorem evenParityIndicator_eq_one_iff (α : MultiIndex d) :
    α.evenParityIndicator = 1 ↔ ∀ i : Fin d, Even (α i) := by
  unfold evenParityIndicator
  split_ifs with h <;> simp [h]

/-- Characterization `α.evenParityIndicator = 0 ↔ ¬ ∀ i, Even (α i)`. -/
theorem evenParityIndicator_eq_zero_iff (α : MultiIndex d) :
    α.evenParityIndicator = 0 ↔ ¬ ∀ i : Fin d, Even (α i) := by
  unfold evenParityIndicator
  split_ifs with h <;> simp [h]

/-- A multi-index satisfies `α = 2 • (α / 2)` if and only if every coordinate is even. -/
theorem eq_two_smul_div_two_iff (α : MultiIndex d) :
    α = 2 • (α / 2) ↔ ∀ i : Fin d, Even (α i) := by
  constructor
  · intro h i
    have hi : α i = 2 * (α i / 2) := by simpa [smul_eq_mul] using congr_fun h i
    exact ⟨α i / 2, by omega⟩
  · intro h
    ext i
    rcases h i with ⟨k, hk⟩
    simp only [Pi.smul_apply, Pi.div_apply, Pi.ofNat_apply, smul_eq_mul]
    omega

/-- When every coordinate of `α` is even, `2 * (α / 2).degree = α.degree`. -/
theorem two_smul_degree_div_two {α : MultiIndex d} (h : ∀ i : Fin d, Even (α i)) :
    2 * (α / 2).degree = α.degree := by
  have heq : α = 2 • (α / 2) := (eq_two_smul_div_two_iff α).mpr h
  calc 2 * (α / 2).degree = ∑ i : Fin d, 2 * (α / 2) i := by
        rw [degree_def, mul_sum]
    _ = (2 • (α / 2)).degree := by
        rw [degree_def]; exact sum_congr rfl fun i _ ↦ rfl
    _ = α.degree := by rw [← heq]

/-- Coordinatewise dominance `2 • β ≤ α` implies total degree bound `β.degree ≤ α.degree / 2`. -/
theorem degree_le_half_of_two_smul_le {α β : MultiIndex d} (h : 2 • β ≤ α) :
    β.degree ≤ α.degree / 2 := by
  have h2 : 2 * β.degree ≤ α.degree := by
    calc 2 * β.degree = ∑ i : Fin d, 2 * β i := by rw [degree_def, mul_sum]
      _ ≤ ∑ i : Fin d, α i := sum_le_sum fun i _ ↦ by simpa [smul_eq_mul] using h i
      _ = α.degree := (degree_def α).symm
  omega

/-- Product factorization of the multi-index binomial coefficient into one-dimensional binomial
coefficients. -/
theorem choose_eq_prod (α β : MultiIndex d) :
    α.choose β = ∏ i : Fin d, (α i).choose (β i) := rfl

private lemma add_factorial_eq_prod_mul_factorial (k : ℕ) :
    ∀ b : ℕ, (k + b).factorial = (∏ m ∈ range b, (k + 1 + m)) * k.factorial
  | 0 => by simp
  | b + 1 => by
    rw [show k + (b + 1) = (k + b) + 1 by omega, Nat.factorial_succ,
      add_factorial_eq_prod_mul_factorial k b, prod_range_succ]
    ring

private lemma sub_factorial_eq_prod_mul_factorial_sub_two_mul {a b : ℕ} (h : 2 * b ≤ a) :
    (a - b).factorial = (∏ m ∈ range b, (a - 2 * b + 1 + m)) * (a - 2 * b).factorial := by
  have heq : a - 2 * b + b = a - b := by omega
  simpa [heq] using add_factorial_eq_prod_mul_factorial (a - 2 * b) b

/-- Factorial product identity
$(\alpha - \beta)! = \bigl(\prod_{i} \prod_{m < \beta_i} (\alpha_i - 2\beta_i + 1 + m)\bigr)
(\alpha - 2\beta)!$ for $2\beta \le \alpha$. -/
theorem factorial_sub_eq_prod_mul_factorial_sub_two_smul {α β : MultiIndex d} (h : 2 • β ≤ α) :
    (α - β).factorial =
      (∏ i : Fin d, ∏ m ∈ range (β i), (α i - 2 * β i + 1 + m)) * (α - 2 • β).factorial := by
  simp only [factorial_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  exact sub_factorial_eq_prod_mul_factorial_sub_two_mul (by simpa [smul_eq_mul] using h i)

/-- Natural-number quotient identity
$(\alpha - \beta)! / (\alpha - 2\beta)! =
\prod_{i} \prod_{m < \beta_i} (\alpha_i - 2\beta_i + 1 + m)$ for $2\beta \le \alpha$. -/
theorem factorial_sub_div_factorial_sub_two_smul {α β : MultiIndex d} (h : 2 • β ≤ α) :
    (α - β).factorial / (α - 2 • β).factorial =
      ∏ i : Fin d, ∏ m ∈ range (β i), (α i - 2 * β i + 1 + m) := by
  rw [factorial_sub_eq_prod_mul_factorial_sub_two_smul h,
    Nat.mul_div_cancel _ (factorial_pos (α - 2 • β))]

/-- Exact quotient formula for $(\alpha - \beta)! / (\alpha - 2\beta)!$ in any characteristic-zero
semifield $\mathbb{K}$ when $2\beta \le \alpha$. -/
theorem cast_factorial_sub_div_factorial_sub_two_smul {𝕜 : Type*} [Semifield 𝕜]
    [CharZero 𝕜] {α β : MultiIndex d} (h : 2 • β ≤ α) :
    (((α - β).factorial : 𝕜) / ((α - 2 • β).factorial : 𝕜)) =
      ∏ i : Fin d, ∏ m ∈ range (β i), ((α i - 2 * β i + 1 + m : ℕ) : 𝕜) := by
  have hnat : (∏ i : Fin d, ∏ m ∈ range (β i), (α i - 2 * β i + 1 + m)) *
      (α - 2 • β).factorial = (α - β).factorial :=
    (factorial_sub_eq_prod_mul_factorial_sub_two_smul h).symm
  have hmul : (∏ i : Fin d, ∏ m ∈ range (β i), ((α i - 2 * β i + 1 + m : ℕ) : 𝕜)) *
      ((α - 2 • β).factorial : 𝕜) = ((α - β).factorial : 𝕜) := by
    exact_mod_cast hnat
  exact (eq_div_of_mul_eq (cast_factorial_ne_zero (α - 2 • β)) hmul).symm

end ParityAndProducts

end MultiIndex

namespace Real

/-- Factored evaluation of `Real.crandallPoly α β r` for `2 • β ≤ α` using coordinatewise
binomial coefficients and rising factorial products. -/
theorem crandallPoly_eq_prod_of_two_smul_le {d : ℕ} {α β : MultiIndex d} (h : 2 • β ≤ α)
    (r : Fin d → ℝ) :
    crandallPoly α β r =
      (-Real.pi) ^ (α.degree - β.degree) *
        (∏ i : Fin d, ((α i).choose (β i) : ℝ)) *
        (∏ i : Fin d, ∏ m ∈ range (β i), ((α i - 2 * β i + 1 + m : ℕ) : ℝ)) *
        MultiIndex.monomial (fun i ↦ 2 * r i) (α - 2 • β) := by
  have h' : ∀ i : Fin d, 2 * β i ≤ α i := fun i ↦ by simpa [smul_eq_mul] using h i
  rw [crandallPoly_def, ite_eq_left h', MultiIndex.choose_eq_prod, Nat.cast_prod,
    MultiIndex.cast_factorial_sub_div_factorial_sub_two_smul (𝕜 := ℝ) h]

end Real

namespace Complex

/-- Factored evaluation of `Complex.crandallPoly α β u` for `2 • β ≤ α` using coordinatewise
binomial coefficients and rising factorial products. -/
theorem crandallPoly_eq_prod_of_two_smul_le {d : ℕ} {α β : MultiIndex d} (h : 2 • β ≤ α)
    (u : Fin d → ℂ) :
    crandallPoly α β u =
      (-Real.pi : ℂ) ^ (α.degree - β.degree) *
        (∏ i : Fin d, ((α i).choose (β i) : ℂ)) *
        (∏ i : Fin d, ∏ m ∈ range (β i), ((α i - 2 * β i + 1 + m : ℕ) : ℂ)) *
        MultiIndex.monomial (fun i ↦ 2 * u i) (α - 2 • β) := by
  have h' : ∀ i : Fin d, 2 * β i ≤ α i := fun i ↦ by simpa [smul_eq_mul] using h i
  rw [crandallPoly_def, ite_eq_left h', MultiIndex.choose_eq_prod, Nat.cast_prod,
    MultiIndex.cast_factorial_sub_div_factorial_sub_two_smul (𝕜 := ℂ) h]

end Complex

/-! ### Private integrability, polynomial bound, and differentiation-under-integral helpers -/

private lemma image_div_sq_Ioo {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ a / t ^ 2) '' Ioo 0 1 = Ioi a := by
  ext s; simp only [mem_image, Set.mem_Ioo, Set.mem_Ioi]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have htsq : t ^ 2 < 1 := (sq_lt_one_iff₀ ht0.le).mpr ht1
    exact (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr (by nlinarith)
  · intro hs
    refine ⟨Real.sqrt (a / s), ⟨Real.sqrt_pos.mpr (div_pos ha (ha.trans hs)), ?_⟩,
      by rw [Real.sq_sqrt (div_nonneg ha.le (ha.trans hs).le), div_div_cancel₀ ha.ne']⟩
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact (div_lt_one (ha.trans hs)).mpr hs

private lemma injOn_div_sq_Ioi {a : ℝ} (ha : 0 < a) : InjOn (fun t : ℝ ↦ a / t ^ 2) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h
  rw [div_eq_div_iff (sq_pos_of_pos ht₁).ne' (sq_pos_of_pos ht₂).ne'] at h
  have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ ha.ne' h.symm
  nlinarith [Set.mem_Ioi.mp ht₁, Set.mem_Ioi.mp ht₂]

private lemma hasDerivAt_div_sq (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ a / u ^ 2) (-2 * a / t ^ 3) t := by
  refine (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul a).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ div_eq_mul_inv a (u ^ 2)) |>.congr_deriv ?_
  field_simp [ht]; ring

private lemma div_sq_jacobian_rpow (ν : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    |-2 * a / t ^ 3| • ((a / t ^ 2) ^ (ν / 2 - 1) * Real.exp (-(a / t ^ 2))) =
      a ^ (ν / 2) * (2 * (t ^ (-ν - 1) * Real.exp (-a / t ^ 2))) := by
  have hpos : 0 < 2 * a / t ^ 3 := by positivity
  have hpow : (2 * a / t ^ 3) * (a / t ^ 2) ^ (ν / 2 - 1) = a ^ (ν / 2) * (2 * t ^ (-ν - 1)) := by
    rw [Real.div_rpow ha.le (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
      show (2 : ℕ) * (ν / 2 - 1) = ν - 2 by push_cast; ring,
      show (t : ℝ) ^ 3 = t ^ (3 : ℝ) by norm_cast, div_eq_mul_inv (2 * a), ← Real.rpow_neg ht.le,
      div_eq_mul_inv (a ^ (ν / 2 - 1)), ← Real.rpow_neg ht.le]
    have h1 : a * a ^ (ν / 2 - 1) = a ^ (ν / 2) := by
      calc a * a ^ (ν / 2 - 1) = a ^ (1 : ℝ) * a ^ (ν / 2 - 1) := by rw [Real.rpow_one]
        _ = a ^ (ν / 2) := by rw [← Real.rpow_add ha]; congr 1; ring
    calc 2 * a * t ^ (-3 : ℝ) * (a ^ (ν / 2 - 1) * t ^ (-(ν - 2)))
        = (a * a ^ (ν / 2 - 1)) * (2 * (t ^ (-3 : ℝ) * t ^ (-(ν - 2)))) := by ring
      _ = a ^ (ν / 2) * (2 * t ^ (-ν - 1)) := by
            rw [h1, ← Real.rpow_add ht]; congr 3; ring
  rw [smul_eq_mul, show -2 * a / t ^ 3 = -(2 * a / t ^ 3) by ring, abs_neg, abs_of_pos hpos,
    ← mul_assoc, hpow, neg_div]; ring

private lemma integrableOn_Ioo_rpow_mul_exp_neg_div_sq (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-ν - 1) * Real.exp (-a / t ^ 2)) (Ioo 0 1) := by
  have himg := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := ν / 2) ha
  rw [← image_div_sq_Ioo ha, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_div_sq a ht.1.ne').hasDerivWithinAt)
    ((injOn_div_sq_Ioi ha).mono Ioo_subset_Ioi_self)] at himg
  have hmul := himg.congr_fun (fun t ht ↦ div_sq_jacobian_rpow ν ha ht.1) measurableSet_Ioo
  have hne : 2 * a ^ (ν / 2) ≠ 0 := mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos ha _).ne'
  exact IntegrableOn.congr_fun (hmul.const_mul (2 * a ^ (ν / 2))⁻¹)
    (fun t _ ↦ by field_simp [hne]) measurableSet_Ioo

private lemma aestronglyMeasurable_cpow_exp_kernel (p z w c : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ c * ((t : ℂ) ^ p * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * w * (t : ℂ) ^ 2)))
      (volume.restrict (Ioo 0 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  exact ContinuousAt.continuousWithinAt (continuousAt_const.mul
    (((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).mul
      (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.div (Complex.continuous_ofReal.continuousAt.pow 2)
          (pow_ne_zero 2 ht0)))).mul (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2)))))

private lemma norm_cpow_mul_exp_div_sq (ν z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)‖ =
      t ^ (-ν.re - 1) * Real.exp (-Real.pi * z.re / t ^ 2) := by
  have hre : (-Real.pi * z / (t : ℂ) ^ 2).re = -Real.pi * z.re / t ^ 2 := by
    rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]; simp
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, hre]; simp

private lemma exp_re_neg_pi_mul_sq_le {z : ℂ} {R t : ℝ} (hz : ‖z‖ ≤ R) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.exp ((-Real.pi * z * (t : ℂ) ^ 2).re) ≤ Real.exp (Real.pi * R) := by
  apply Real.exp_le_exp.mpr
  calc (-Real.pi * z * (t : ℂ) ^ 2).re ≤ ‖-Real.pi * z * (t : ℂ) ^ 2‖ := Complex.re_le_norm _
    _ = Real.pi * ‖z‖ * t ^ 2 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    _ ≤ Real.pi * R * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hz Real.pi_pos.le)
        (by nlinarith [ht.1, ht.2]) (sq_nonneg t)
        (mul_nonneg Real.pi_pos.le ((norm_nonneg z).trans hz))
    _ = Real.pi * R := mul_one _

/-- Continuity of the multivariate complex Crandall--Hermite polynomial `Complex.crandallPoly`. -/
theorem Complex.continuous_crandallPoly {d : ℕ} (α β : MultiIndex d) :
    Continuous (Complex.crandallPoly α β) := by
  have hrew : Complex.crandallPoly α β = fun u : Fin d → ℂ ↦
      if ∀ i : Fin d, 2 * β i ≤ α i then
        (-Real.pi : ℂ) ^ (α.degree - β.degree) * (α.choose β : ℂ) *
          (((α - β).factorial : ℂ) / ((α - 2 • β).factorial : ℂ)) *
          MultiIndex.monomial (fun i ↦ 2 * u i) (α - 2 • β)
      else 0 := funext fun u ↦ Complex.crandallPoly_def α β u
  rw [hrew]
  split_ifs
  · have hmon : Continuous (fun u : Fin d → ℂ ↦
        MultiIndex.monomial (fun i ↦ 2 * u i) (α - 2 • β)) := by
      simp only [MultiIndex.monomial_def]
      exact continuous_finsetProd _ fun i _ ↦ (continuous_const.mul (continuous_apply i)).pow _
    exact continuous_const.mul hmon
  · exact continuous_const

/-- Homogeneous norm growth bound for `Complex.crandallPoly α β`. -/
theorem Complex.norm_crandallPoly_le_pow {d : ℕ} (α β : MultiIndex d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin d → ℂ,
      ‖Complex.crandallPoly α β u‖ ≤ C * ‖u‖ ^ (α.degree - 2 * β.degree) := by
  by_cases h : ∀ i : Fin d, 2 * β i ≤ α i
  · have h2βle : 2 • β ≤ α := fun i ↦ by simpa [smul_eq_mul] using h i
    have hdeg : (α - 2 • β).degree = α.degree - 2 * β.degree := by
      rw [MultiIndex.degree_sub h2βle]
      congr 1
      calc (2 • β).degree = ∑ i : Fin d, 2 * β i := rfl
        _ = 2 * β.degree := by rw [MultiIndex.degree_def, mul_sum]
    let c₀ : ℂ := (-Real.pi : ℂ) ^ (α.degree - β.degree) * (α.choose β : ℂ) *
      (((α - β).factorial : ℂ) / ((α - 2 • β).factorial : ℂ))
    refine ⟨‖c₀‖ * 2 ^ (α.degree - 2 * β.degree), by positivity, fun u ↦ ?_⟩
    rw [Complex.crandallPoly_def, ite_eq_left h, norm_mul, MultiIndex.monomial_def, norm_prod]
    have hprod : ∏ i : Fin d, ‖(2 * u i) ^ ((α - 2 • β) i)‖ ≤
        (2 * ‖u‖) ^ (α.degree - 2 * β.degree) := by
      calc ∏ i : Fin d, ‖(2 * u i) ^ ((α - 2 • β) i)‖
          ≤ ∏ i : Fin d, (2 * ‖u‖) ^ ((α - 2 • β) i) := by
            gcongr with i
            rw [norm_pow, norm_mul, Complex.norm_ofNat]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) zero_le_two) _
        _ = (2 * ‖u‖) ^ (α - 2 • β).degree := by
            rw [MultiIndex.degree_def, prod_pow_eq_pow_sum]
        _ = (2 * ‖u‖) ^ (α.degree - 2 * β.degree) := by rw [hdeg]
    calc ‖c₀‖ * ∏ i : Fin d, ‖(2 * u i) ^ ((α - 2 • β) i)‖
        ≤ ‖c₀‖ * (2 * ‖u‖) ^ (α.degree - 2 * β.degree) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖c₀‖ * 2 ^ (α.degree - 2 * β.degree) * ‖u‖ ^ (α.degree - 2 * β.degree) := by
          rw [mul_pow]; ring
  · refine ⟨0, le_rfl, fun u ↦ ?_⟩
    rw [Complex.crandallPoly_def, ite_eq_right h, norm_zero, zero_mul]

private lemma integrableOn_upperCrandall_kernel (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)) (Ioo 0 1) := by
  refine (integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos hz)).mono'
    (by simpa using aestronglyMeasurable_cpow_exp_kernel (-ν - 1) z 0 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_cpow_mul_exp_div_sq ν z ht.1, neg_mul]

private lemma integrableOn_incompleteBessel_kernel (ν : ℂ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * (a : ℂ) / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)) (Ioo 0 1) := by
  refine ((integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos ha)).const_mul
    (Real.exp (Real.pi * ‖z‖))).mono'
    (by simpa using aestronglyMeasurable_cpow_exp_kernel (-ν - 1) (a : ℂ) z 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, norm_cpow_mul_exp_div_sq ν (a : ℂ) ht.1, Complex.ofReal_re, Complex.norm_exp,
    neg_mul]
  exact (mul_le_mul_of_nonneg_left (exp_re_neg_pi_mul_sq_le le_rfl ht)
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)).trans_eq (mul_comm _ _)

private lemma exists_shift_multiIndex {d : ℕ} {α : MultiIndex d} (hα : α ≠ 0) :
    ∃ (i : Fin d) (β : MultiIndex d), Pi.single i 1 + β = α ∧ β.degree + 1 = α.degree := by
  have hex : ∃ i : Fin d, α i ≠ 0 := by
    by_contra! hall
    exact hα (funext hall)
  rcases hex with ⟨i, hi⟩
  refine ⟨i, Function.update α i (α i - 1), ?_, ?_⟩
  · ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  · have hsum : (Pi.single i 1 + Function.update α i (α i - 1) : MultiIndex d).degree =
        α.degree := by
      congr 1; ext j; by_cases hj : j = i <;> simp [hj]; omega
    rw [MultiIndex.degree_add, MultiIndex.degree_single, add_comm] at hsum
    exact hsum

private lemma fderiv_single_eq_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {g : (Fin d → ℂ) → E} {u : Fin d → ℂ} (hg : DifferentiableAt ℂ g u) (i : Fin d) :
    fderiv ℂ g u (Pi.single i 1) = deriv (fun s : ℂ ↦ g (u + s • Pi.single i 1)) 0 := by
  have h1 : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • Pi.single i 1) := by
    rw [zero_smul, add_zero]; exact hg.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℂ ↦ u + s • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i 1)).const_add u
  exact (h1.comp_hasDerivAt 0 h2).deriv.symm

private lemma cpow_div_sq_shift {ν : ℂ} {d : ℕ} {α β : MultiIndex d}
    (hβ : β ∈ α.iicFinset) {t : ℂ} (ht : t ≠ 0) :
    t ^ (-ν - 1) * (t ^ (2 * (α.degree - β.degree)))⁻¹ =
      t ^ (-(ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) - 1) := by
  have hle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
  have hdeg : β.degree ≤ α.degree := by
    simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i _ ↦ hle i
  rw [← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ ht]
  congr 1
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hdeg]
  ring

private lemma integrableOn_upperCrandall_partialDeriv_kernel (ν : ℂ) {d : ℕ} (β : MultiIndex d)
    {w : Fin d → ℂ} (hw : Complex.inComplexCone w) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) *
        partialDerivVec ℂ β
          (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z / (t : ℂ) ^ 2)) w)
      (Ioo 0 1) := by
  have hint : IntegrableOn
      (fun t : ℝ ↦ ∑ γ ∈ β.iicFinset, Complex.crandallPoly β γ w *
        ((t : ℂ) ^ (-(ν + 2 * (β.degree : ℂ) - 2 * (γ.degree : ℂ)) - 1) *
          Complex.exp (-Real.pi * Complex.euclidSq w / (t : ℂ) ^ 2)))
      (Ioo 0 1) :=
    MeasureTheory.integrable_finsetSum _ fun γ _ ↦
      (integrableOn_upperCrandall_kernel _
        (Complex.inComplexCone_iff_re_euclidSq_pos.mp hw)).const_mul _
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  rw [Complex.partialDerivVec_exp_neg_pi_euclidSq_div_sq, ← mul_assoc, mul_sum, sum_mul]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  calc Complex.crandallPoly β γ w *
        ((t : ℂ) ^ (-(ν + 2 * (β.degree : ℂ) - 2 * (γ.degree : ℂ)) - 1) *
          Complex.exp (-Real.pi * Complex.euclidSq w / (t : ℂ) ^ 2))
      = Complex.crandallPoly β γ w *
          ((t : ℂ) ^ (-ν - 1) * ((t : ℂ) ^ (2 * (β.degree - γ.degree)))⁻¹ *
            Complex.exp (-Real.pi * Complex.euclidSq w / (t : ℂ) ^ 2)) := by
          rw [cpow_div_sq_shift hγ htc]
    _ = (t : ℂ) ^ (-ν - 1) * (((t : ℂ) ^ (2 * (β.degree - γ.degree)))⁻¹ *
          Complex.crandallPoly β γ w) *
          Complex.exp (-Real.pi * Complex.euclidSq w / (t : ℂ) ^ 2) := by ring

private lemma differentiable_complex_crandallPoly {d : ℕ} (α β : MultiIndex d) :
    Differentiable ℂ (Complex.crandallPoly α β) := by
  intro u
  have hrew : Complex.crandallPoly α β = fun z : Fin d → ℂ ↦
      if ∀ i : Fin d, 2 * β i ≤ α i then
        (-Real.pi : ℂ) ^ (α.degree - β.degree) * (α.choose β : ℂ) *
          (((α - β).factorial : ℂ) / ((α - 2 • β).factorial : ℂ)) *
          MultiIndex.monomial (fun i ↦ 2 * z i) (α - 2 • β)
      else 0 := funext fun z ↦ Complex.crandallPoly_def α β z
  rw [hrew]
  split_ifs
  · refine DifferentiableAt.const_mul ?_ _
    simp only [MultiIndex.monomial_def]
    have hfin := HasFDerivAt.finsetProd (u := (univ : Finset (Fin d)))
      (g := fun i (z : Fin d → ℂ) ↦ (2 * z i) ^ ((α - 2 • β) i))
      fun i _ ↦ ((((differentiableAt_apply (𝕜 := ℂ) i u).const_mul (2 : ℂ)).pow
        ((α - 2 • β) i)).hasFDerivAt)
    exact hfin.differentiableAt
  · exact differentiableAt_const 0

private lemma differentiableOn_upperCrandall_partialDeriv_integral (ν : ℂ) {d : ℕ}
    (β : MultiIndex d) :
    DifferentiableOn ℂ
      (fun u : Fin d → ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) *
        partialDerivVec ℂ β
          (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z / (t : ℂ) ^ 2)) u)
      {u : Fin d → ℂ | Complex.inComplexCone u} := by
  have heq : EqOn
      (fun u : Fin d → ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) *
        partialDerivVec ℂ β
          (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z / (t : ℂ) ^ 2)) u)
      (fun u : Fin d → ℂ ↦ ∑ γ ∈ β.iicFinset, Complex.crandallPoly β γ u *
        Complex.upperCrandall (ν + 2 * (β.degree : ℂ) - 2 * (γ.degree : ℂ)) u)
      {u : Fin d → ℂ | Complex.inComplexCone u} := by
    intro u hu
    have hcongr :
        ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) *
          partialDerivVec ℂ β
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z / (t : ℂ) ^ 2)) u =
        ∫ t in Ioo (0 : ℝ) 1, ∑ γ ∈ β.iicFinset, Complex.crandallPoly β γ u *
          ((t : ℂ) ^ (-(ν + 2 * (β.degree : ℂ) - 2 * (γ.degree : ℂ)) - 1) *
            Complex.exp (-Real.pi * Complex.euclidSq u / (t : ℂ) ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      rw [Complex.partialDerivVec_exp_neg_pi_euclidSq_div_sq, ← mul_assoc, mul_sum, sum_mul]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      calc (t : ℂ) ^ (-ν - 1) * (((t : ℂ) ^ (2 * (β.degree - γ.degree)))⁻¹ *
            Complex.crandallPoly β γ u) *
            Complex.exp (-Real.pi * Complex.euclidSq u / (t : ℂ) ^ 2)
          = Complex.crandallPoly β γ u *
              ((t : ℂ) ^ (-ν - 1) * ((t : ℂ) ^ (2 * (β.degree - γ.degree)))⁻¹ *
                Complex.exp (-Real.pi * Complex.euclidSq u / (t : ℂ) ^ 2)) := by ring
        _ = _ := by rw [cpow_div_sq_shift hγ htc]
    dsimp only
    rw [hcongr, MeasureTheory.integral_finsetSum _ fun γ _ ↦
      (integrableOn_upperCrandall_kernel _
        (Complex.inComplexCone_iff_re_euclidSq_pos.mp hu)).const_mul _, mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [integral_const_mul,
      Complex.upperCrandall_of_ne_zero _ (Complex.ne_zero_of_inComplexCone hu)]
    ring
  refine DifferentiableOn.congr (fun u hu ↦ ?_) heq
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun γ _ ↦ ?_)
  exact (differentiable_complex_crandallPoly β γ u).mul
    ((Complex.differentiableOn_upperCrandall _).differentiableAt
      (Complex.isOpen_inComplexCone.mem_nhds hu))

/-! ### Multi-index partial derivatives of upper Crandall functions -/

namespace Complex

private lemma partialDerivVec_upperCrandall_eq_integral (ν : ℂ) {d : ℕ} (α : MultiIndex d)
    {u : Fin d → ℂ} (hu : inComplexCone u) :
    partialDerivVec ℂ α (upperCrandall ν) u =
      2 * ∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (-ν - 1) *
          partialDerivVec ℂ α
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2)) u := by
  suffices h : ∀ (m : ℕ) (β : MultiIndex d), β.degree = m → ∀ w : Fin d → ℂ, inComplexCone w →
      partialDerivVec ℂ β (upperCrandall ν) w =
        2 * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) *
          partialDerivVec ℂ β
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2)) w from
    h α.degree α rfl u hu
  intro m
  induction m with
  | zero =>
    intro β hβ w hw
    have h0 : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hβ
    subst h0
    simp [partialDerivVec_zero, upperCrandall_of_ne_zero ν (ne_zero_of_inComplexCone hw)]
  | succ m ih =>
    intro β hβ w hw
    have hne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
    obtain ⟨i, β', hβ_eq, hβ'_deg⟩ := exists_shift_multiIndex hne
    have hβ'_m : β'.degree = m := by omega
    let U : Set (Fin d → ℂ) := {z : Fin d → ℂ | inComplexCone z}
    have hU_open : IsOpen U := isOpen_inComplexCone
    have hw_an : AnalyticAt ℂ (upperCrandall ν) w :=
      ((TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional hU_open).mpr
        (differentiableOn_upperCrandall ν)) w hw
    rw [← hβ_eq, partialDerivVec_single_add i β' (hw_an.contDiffAt.of_le le_top)]
    let Iβ : (Fin d → ℂ) → ℂ := fun z ↦
      2 * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) *
        partialDerivVec ℂ β'
          (fun y : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq y / (t : ℂ) ^ 2)) z
    have hev : partialDerivVec ℂ β' (upperCrandall ν) =ᶠ[𝓝 w] Iβ := by
      filter_upwards [hU_open.mem_nhds hw] with z hz
      exact ih β' hβ'_m z hz
    have hIβ_diff : DifferentiableAt ℂ Iβ w :=
      (differentiableOn_upperCrandall_partialDeriv_integral ν β').differentiableAt
        (hU_open.mem_nhds hw)
    rw [hev.fderiv_eq, fderiv_single_eq_deriv_line hIβ_diff i]
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open w hw
    let r' : ℝ := r / 2
    have hr' : 0 < r' := half_pos hr_pos
    have hcb_sub : closedBall w r' ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hcb_ne : (closedBall w r').Nonempty := ⟨w, mem_closedBall_self hr'.le⟩
    obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_closedBall w r').exists_isMinOn hcb_ne
      (continuous_re.comp differentiable_euclidSq.continuous).continuousOn
    set δ : ℝ := (euclidSq w_min).re
    have hδ : 0 < δ := inComplexCone_iff_re_euclidSq_pos.mp (hcb_sub hw_min_mem)
    have hδ_le : ∀ z ∈ closedBall w r', δ ≤ (euclidSq z).re := fun z hz ↦ hw_min hz
    have hpoly_bound : ∀ γ : MultiIndex d, ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall w r', ‖crandallPoly β γ z‖ ≤ C := by
      intro γ
      obtain ⟨C, hC⟩ := (isCompact_closedBall w r').exists_bound_of_continuousOn
        (Complex.continuous_crandallPoly β γ).continuousOn
      exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
    choose C hC_nonneg hC_le using hpoly_bound
    let F : ℂ → ℝ → ℂ := fun s t ↦ (t : ℂ) ^ (-ν - 1) *
      partialDerivVec ℂ β'
        (fun y : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq y / (t : ℂ) ^ 2))
        (w + s • Pi.single i 1)
    let F' : ℂ → ℝ → ℂ := fun s t ↦ (t : ℂ) ^ (-ν - 1) *
      partialDerivVec ℂ β
        (fun y : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq y / (t : ℂ) ^ 2))
        (w + s • Pi.single i 1)
    let bound : ℝ → ℝ := fun t ↦ ∑ γ ∈ β.iicFinset, C γ *
      (t ^ (-(ν.re + 2 * (β.degree : ℝ) - 2 * (γ.degree : ℝ)) - 1) *
        Real.exp (-(Real.pi * δ) / t ^ 2))
    have hmaps : ∀ s ∈ ball (0 : ℂ) r', w + s • Pi.single i 1 ∈ closedBall w r' := by
      intro s hs
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsingle : ‖(Pi.single i (1 : ℂ) : Fin d → ℂ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j; by_cases hj : j = i <;> simp [hj]
      rw [Metric.mem_ball, dist_zero_right] at hs
      calc ‖s‖ * ‖(Pi.single i (1 : ℂ) : Fin d → ℂ)‖ ≤ ‖s‖ * 1 :=
            mul_le_mul_of_nonneg_left hsingle (norm_nonneg s)
        _ = ‖s‖ := mul_one _
        _ ≤ r' := hs.le
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := ball (0 : ℂ) r') (x₀ := 0)
      (F := F) (F' := F') (bound := bound)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'))
      (Eventually.of_forall fun s ↦ by
        let z : Fin d → ℂ := w + s • Pi.single i 1
        refine AEStronglyMeasurable.congr
          (f := fun t : ℝ ↦ ∑ γ ∈ β'.iicFinset, crandallPoly β' γ z *
            ((t : ℂ) ^ (-(ν + 2 * (β'.degree : ℂ) - 2 * (γ.degree : ℂ)) - 1) *
              Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2) *
              Complex.exp (-Real.pi * 0 * (t : ℂ) ^ 2))) ?_ ?_
        · exact Finset.aestronglyMeasurable_fun_sum _ fun γ _ ↦
            aestronglyMeasurable_cpow_exp_kernel
              (-(ν + 2 * (β'.degree : ℂ) - 2 * (γ.degree : ℂ)) - 1) (euclidSq z) 0
              (crandallPoly β' γ z)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
          dsimp only [F, z]
          rw [partialDerivVec_exp_neg_pi_euclidSq_div_sq, ← mul_assoc, mul_sum, sum_mul]
          refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
          calc crandallPoly β' γ z *
                ((t : ℂ) ^ (-(ν + 2 * (β'.degree : ℂ) - 2 * (γ.degree : ℂ)) - 1) *
                  Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2))
              = crandallPoly β' γ z *
                  ((t : ℂ) ^ (-ν - 1) * ((t : ℂ) ^ (2 * (β'.degree - γ.degree)))⁻¹ *
                    Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2)) := by
                  rw [cpow_div_sq_shift hγ htc]
            _ = (t : ℂ) ^ (-ν - 1) * (((t : ℂ) ^ (2 * (β'.degree - γ.degree)))⁻¹ *
                  crandallPoly β' γ z) *
                  Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2) := by ring)
      (by
        simpa only [F, zero_smul, add_zero, IntegrableOn] using
          integrableOn_upperCrandall_partialDeriv_kernel ν β' hw)
      (by
        simpa only [F', zero_smul, add_zero] using
          (integrableOn_upperCrandall_partialDeriv_kernel ν β hw).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs
        have hmem := hmaps s hs
        have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
        dsimp only [F', bound]
        rw [partialDerivVec_exp_neg_pi_euclidSq_div_sq, ← mul_assoc, mul_sum, sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ ↦ ?_)
        rw [show (t : ℂ) ^ (-ν - 1) * (((t : ℂ) ^ (2 * (β.degree - γ.degree)))⁻¹ *
              crandallPoly β γ (w + s • Pi.single i 1)) *
              Complex.exp (-Real.pi * euclidSq (w + s • Pi.single i 1) / (t : ℂ) ^ 2) =
            crandallPoly β γ (w + s • Pi.single i 1) *
              ((t : ℂ) ^ (-(ν + 2 * (β.degree : ℂ) - 2 * (γ.degree : ℂ)) - 1) *
                Complex.exp (-Real.pi * euclidSq (w + s • Pi.single i 1) / (t : ℂ) ^ 2)) by
              rw [← cpow_div_sq_shift hγ htc]; ring,
          norm_mul, norm_cpow_mul_exp_div_sq _ _ ht.1]
        simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im,
          zero_mul, sub_zero]
        refine mul_le_mul (hC_le γ _ hmem)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ht.1.le _))
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)) (hC_nonneg γ)
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, hδ_le _ hmem]) (sq_nonneg t))
      (MeasureTheory.integrable_finsetSum _ fun γ _ ↦
        (integrableOn_Ioo_rpow_mul_exp_neg_div_sq _ (mul_pos Real.pi_pos hδ)).const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s _
        dsimp only [F, F']
        let g : (Fin d → ℂ) → ℂ := fun y ↦
          partialDerivVec ℂ β'
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2)) y
        have hg_diff : Differentiable ℂ g := by
          intro y
          have hrew : g = fun z : Fin d → ℂ ↦ ∑ γ ∈ β'.iicFinset,
              ((t : ℂ) ^ (2 * (β'.degree - γ.degree)))⁻¹ * crandallPoly β' γ z *
                Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2) := by
            funext z
            rw [show g z = partialDerivVec ℂ β'
                (fun w : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq w / (t : ℂ) ^ 2)) z from rfl,
              partialDerivVec_exp_neg_pi_euclidSq_div_sq (t : ℂ) β' z, sum_mul]
          rw [hrew]
          refine DifferentiableAt.fun_sum fun γ _ ↦ ?_
          have hpow_diff : DifferentiableAt ℂ (fun z : Fin d → ℂ ↦
              Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2)) y :=
            (((differentiable_euclidSq y).const_mul (-Real.pi : ℂ)).mul_const
              (((t : ℂ) ^ 2)⁻¹)).cexp
          exact ((differentiable_complex_crandallPoly β' γ y).const_mul _).mul hpow_diff
        have h1 : HasFDerivAt g (fderiv ℂ g (w + s • Pi.single i 1))
            (w + s • Pi.single i 1) := (hg_diff _).hasFDerivAt
        have h2 : HasDerivAt (fun r : ℂ ↦ w + r • Pi.single i 1) (Pi.single i 1) s := by
          simpa using ((hasDerivAt_id s).smul_const (Pi.single i 1)).const_add w
        have hcomp := (h1.comp_hasDerivAt s h2).const_mul ((t : ℂ) ^ (-ν - 1))
        refine hcomp.congr_deriv ?_
        have hcd_exp : ContDiff ℂ ⊤
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2)) :=
          Differentiable.contDiff_of_finiteDimensional (fun z ↦
            (((differentiable_euclidSq z).const_mul (-Real.pi : ℂ)).mul_const
              (((t : ℂ) ^ 2)⁻¹)).cexp)
        have hstep := partialDerivVec_single_add i β' (hcd_exp.contDiffAt.of_le le_top)
          (x := w + s • Pi.single i 1)
        rw [hβ_eq] at hstep
        change (t : ℂ) ^ (-ν - 1) * fderiv ℂ g (w + s • Pi.single i 1) (Pi.single i 1) =
          (t : ℂ) ^ (-ν - 1) *
            partialDerivVec ℂ β
              (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2))
              (w + s • Pi.single i 1)
        rw [← hstep])).2
    have hIβ_line : (fun s : ℂ ↦ Iβ (w + s • Pi.single i 1)) =
        fun s : ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1, F s t := rfl
    rw [hIβ_line, deriv_const_mul _ hd.differentiableAt, hd.deriv]
    simp only [F', zero_smul, add_zero, hβ_eq]

/-- **Higher-order multi-index partial derivative of the complex upper Crandall function**:
for $\nu \in \mathbb{C}$, $\alpha \in \mathbb{N}_0^d$, and $u$ in the open complex Euclidean cone,
$$\partial^\alpha G_\nu(u) = \sum_{\beta \le \alpha} P_{\alpha,\beta}(u)\,
G_{\nu + 2|\alpha| - 2|\beta|}(u).$$ -/
theorem partialDerivVec_upperCrandall (ν : ℂ) {d : ℕ} (α : MultiIndex d)
    {u : Fin d → ℂ} (hu : inComplexCone u) :
    partialDerivVec ℂ α (upperCrandall ν) u =
      ∑ β ∈ α.iicFinset,
        crandallPoly α β u *
          upperCrandall (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u := by
  rw [partialDerivVec_upperCrandall_eq_integral ν α hu]
  have hcongr :
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (-ν - 1) *
        partialDerivVec ℂ α
          (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * euclidSq z / (t : ℂ) ^ 2)) u =
      ∫ t in Ioo (0 : ℝ) 1, ∑ β ∈ α.iicFinset, crandallPoly α β u *
        ((t : ℂ) ^ (-(ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) - 1) *
          Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    rw [partialDerivVec_exp_neg_pi_euclidSq_div_sq, ← mul_assoc, mul_sum, sum_mul]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    calc (t : ℂ) ^ (-ν - 1) * (((t : ℂ) ^ (2 * (α.degree - β.degree)))⁻¹ * crandallPoly α β u) *
          Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)
        = crandallPoly α β u *
            ((t : ℂ) ^ (-ν - 1) * ((t : ℂ) ^ (2 * (α.degree - β.degree)))⁻¹ *
              Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)) := by ring
      _ = _ := by rw [cpow_div_sq_shift hβ htc]
  rw [hcongr, MeasureTheory.integral_finsetSum _ fun β _ ↦
    (integrableOn_upperCrandall_kernel _ (inComplexCone_iff_re_euclidSq_pos.mp hu)).const_mul _,
    mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_const_mul, upperCrandall_of_ne_zero _ (ne_zero_of_inComplexCone hu)]
  ring

end Complex

namespace Real

/-- **Higher-order multi-index partial derivative of the real upper Crandall function**:
for $\nu \in \mathbb{R}$, $\alpha \in \mathbb{N}_0^d$, and $r \in \mathbb{R}^d \setminus \{0\}$,
$$\partial^\alpha G_\nu(r) = \sum_{\beta \le \alpha} P_{\alpha,\beta}(r)\,
G_{\nu + 2|\alpha| - 2|\beta|}(r).$$ -/
theorem partialDerivVec_upperCrandall (ν : ℝ) {d : ℕ} (α : MultiIndex d)
    {r : Fin d → ℝ} (hr : r ≠ 0) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ upperCrandall ν (WithLp.toLp 2 y)) r =
      ∑ β ∈ α.iicFinset,
        crandallPoly α β r *
          upperCrandall (ν + 2 * (α.degree : ℝ) - 2 * (β.degree : ℝ)) (WithLp.toLp 2 r) := by
  have hlp : (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0; exact hr (congrArg WithLp.ofLp h0)
  have hcone : Complex.inComplexCone (ofRealPi r) :=
    Complex.inComplexCone_ofReal hlp
  have hF : AnalyticAt ℂ (Complex.upperCrandall (ν : ℂ)) (ofRealPi r) :=
    ((TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional
        Complex.isOpen_inComplexCone).mpr
      (Complex.differentiableOn_upperCrandall (ν : ℂ))) (ofRealPi r) hcone
  have hFf : ∀ᶠ y : Fin d → ℝ in 𝓝 r,
      Complex.upperCrandall (ν : ℂ) (ofRealPi y) =
        cplxEmbed ℝ (upperCrandall ν (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by
      simp [cplxEmbed_apply, ofReal_upperCrandall]; rfl
  have hbridge := partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α
  apply Complex.ofReal_inj.mp
  have hcplx : ∀ x : ℝ, (x : ℂ) = cplxEmbed ℝ x := fun x ↦ by simp [cplxEmbed_apply]
  rw [hcplx, ← hbridge,
    Complex.partialDerivVec_upperCrandall (ν : ℂ) α hcone, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Complex.ofReal_mul, ofReal_crandallPoly, ofReal_upperCrandall]
  congr 2; push_cast; ring

end Real

/-! ### Multivariate Weierstrass holomorphy and term-by-term partial differentiation -/

namespace Complex

/-- **Multivariate Weierstrass M-test for holomorphic series**: if each `f i` is holomorphic on an
open set `U ⊆ Fin d → ℂ` and around every `u₀ ∈ U` there is a closed ball `closedBall u₀ r ⊆ U`
(`r > 0`) on which `‖f i z‖ ≤ M i` with `Summable M`, then `z ↦ ∑' i, f i z` is holomorphic on
`U`. -/
theorem differentiableOn_tsum_of_summable_norm_pi {ι : Type*} {d : ℕ} {U : Set (Fin d → ℂ)}
    {f : ι → (Fin d → ℂ) → ℂ} (hU : IsOpen U) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hbound : ∀ u₀ ∈ U, ∃ r > 0, ∃ M : ι → ℝ, closedBall u₀ r ⊆ U ∧ Summable M ∧
      ∀ i, ∀ z ∈ closedBall u₀ r, ‖f i z‖ ≤ M i) :
    DifferentiableOn ℂ (fun z ↦ ∑' i, f i z) U := by
  intro u₀ hu₀
  obtain ⟨r, hr, M, hsub, hM, hb⟩ := hbound u₀ hu₀
  have hcont : ContinuousOn (fun z ↦ ∑' i, f i z) (ball u₀ r) :=
    continuousOn_tsum (fun i ↦ (hf i).continuousOn.mono (ball_subset_closedBall.trans hsub))
      hM fun i z hz ↦ hb i z (ball_subset_closedBall hz)
  have hsep : ∀ y ∈ ball u₀ r, ∀ j : Fin d,
      DifferentiableAt ℂ (fun x ↦ ∑' i, f i (Function.update y j x)) (y j) := by
    intro y hy j
    have hy_dist : dist y u₀ < r := mem_ball.mp hy
    let δ : ℝ := r - dist y u₀
    have hδ : 0 < δ := sub_pos.mpr hy_dist
    have hupd_mem : ∀ x ∈ ball (y j) δ, Function.update y j x ∈ ball u₀ r := by
      intro x hx
      rw [mem_ball, dist_pi_lt_iff hr]
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
        calc dist x (u₀ k) ≤ dist x (y k) + dist (y k) (u₀ k) := dist_triangle _ _ _
          _ < δ + dist y u₀ := add_lt_add_of_lt_of_le (mem_ball.mp hx) (dist_le_pi_dist y u₀ k)
          _ = r := sub_add_cancel r _
      · rw [Function.update_of_ne hkj]
        exact (dist_le_pi_dist y u₀ k).trans_lt hy_dist
    have h1d : DifferentiableOn ℂ (fun x ↦ ∑' i, f i (Function.update y j x)) (ball (y j) δ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hM (fun i x hx ↦ ?_) isOpen_ball
        fun i x hx ↦ hb i _ (ball_subset_closedBall (hupd_mem x hx))
      have hupd_fun : Function.update y j = fun w : ℂ ↦ y + (w - y j) • Pi.single j (1 : ℂ) := by
        funext w; ext k; by_cases hkj : k = j <;> simp [hkj]
      have hlin : DifferentiableAt ℂ (Function.update y j) x := by
        rw [hupd_fun]
        exact (((differentiableAt_id (𝕜 := ℂ)).sub_const (y j)).smul_const
          (Pi.single j (1 : ℂ))).const_add y
      exact (((hf i).differentiableAt (hU.mem_nhds (hsub (ball_subset_closedBall
        (hupd_mem x hx))))).comp x hlin).differentiableWithinAt
    exact h1d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have han : AnalyticOnNhd ℂ (fun z ↦ ∑' i, f i z) (ball u₀ r) :=
    hcont.analyticOnNhd_of_differentiableAt_update isOpen_ball hsep
  exact (han u₀ (mem_ball_self hr)).differentiableAt.differentiableWithinAt

private lemma partialDerivVec_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    {g : ι → (Fin d → ℂ) → ℂ} {u₀ : Fin d → ℂ} (α : MultiIndex d)
    (hg : ∀ i ∈ s, ContDiffAt ℂ α.degree (g i) u₀) :
    partialDerivVec ℂ α (fun z ↦ ∑ i ∈ s, g i z) u₀ =
      ∑ i ∈ s, partialDerivVec ℂ α (g i) u₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : Fin d → ℂ ↦ (0 : ℂ)) = (0 : (Fin d → ℂ) → ℂ) from rfl]
  | insert a s ha ih =>
    have ha_cd : ContDiffAt ℂ α.degree (g a) u₀ := hg a (mem_insert_self a s)
    have hs_cd : ContDiffAt ℂ α.degree (fun z ↦ ∑ i ∈ s, g i z) u₀ :=
      ContDiffAt.sum fun i hi ↦ hg i (mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, g i z) = g a + fun z ↦ ∑ i ∈ s, g i z := by
      funext z; simp [Finset.sum_insert ha]
    rw [hfun, partialDerivVec_add ha_cd hs_cd, Finset.sum_insert ha,
      ih (fun i hi ↦ hg i (mem_insert_of_mem hi))]

/-- **Term-by-term multi-index differentiation of uniformly bounded holomorphic series**: if each
`f i` is holomorphic on `ball u₀ r` (`r > 0`) with `‖f i z‖ ≤ M i` and `Summable M`, then
`HasSum (fun i ↦ partialDerivVec ℂ α (f i) u₀) (partialDerivVec ℂ α (fun z ↦ ∑' i, f i z) u₀)`. -/
theorem hasSum_partialDerivVec_tsum {ι : Type*} {d : ℕ} {u₀ : Fin d → ℂ} {r : ℝ} (hr : 0 < r)
    {f : ι → (Fin d → ℂ) → ℂ} {M : ι → ℝ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) (ball u₀ r)) (hM : Summable M)
    (hb : ∀ i, ∀ z ∈ ball u₀ r, ‖f i z‖ ≤ M i) (α : MultiIndex d) :
    HasSum (fun i ↦ partialDerivVec ℂ α (f i) u₀)
      (partialDerivVec ℂ α (fun z ↦ ∑' i, f i z) u₀) := by
  classical
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (norm_nonneg _).trans (hb i u₀ (mem_ball_self hr))
  let F : (Fin d → ℂ) → ℂ := fun z ↦ ∑' i, f i z
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, partialDerivVec ℂ α (f i) u₀)
    atTop (𝓝 (partialDerivVec ℂ α F u₀))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := (α.factorial : ℝ) * (r / 4)⁻¹ ^ α.degree + 1
  have hK : 0 < K := by positivity
  have hM_tend : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, M i) atTop (𝓝 (∑' i, M i)) := hM.hasSum
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hM_tend (ε / K) (div_pos hε hK)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  let g : ι → (Fin d → ℂ) → ℂ := fun i z ↦ if i ∈ s then 0 else f i z
  let M_s : ι → ℝ := fun i ↦ if i ∈ s then 0 else M i
  have hM_s : Summable M_s :=
    hM.of_nonneg_of_le (fun i ↦ by dsimp [M_s]; split_ifs <;> [exact le_rfl; exact hM_nn i])
      fun i ↦ by dsimp [M_s]; split_ifs <;> [exact hM_nn i; exact le_rfl]
  have hg_diff : ∀ i, DifferentiableOn ℂ (g i) (ball u₀ (r / 2)) := by
    intro i; dsimp [g]; split_ifs
    · exact differentiableOn_const 0
    · exact (hf i).mono (ball_subset_ball (by linarith))
  have hg_bound : ∀ i, ∀ z ∈ ball u₀ (r / 2), ‖g i z‖ ≤ M_s i := by
    intro i z hz; dsimp [g, M_s]; split_ifs
    · simp
    · exact hb i z (ball_subset_ball (by linarith) hz)
  let R_s : (Fin d → ℂ) → ℂ := fun z ↦ ∑' i, g i z
  have hR_diff : DifferentiableOn ℂ R_s (ball u₀ (r / 2)) := by
    refine differentiableOn_tsum_of_summable_norm_pi isOpen_ball hg_diff fun w hw ↦ ?_
    let δ : ℝ := (r / 2 - dist w u₀) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball.mp hw))
    have hδ_def : δ = (r / 2 - dist w u₀) / 2 := rfl
    have hcb : closedBall w δ ⊆ ball u₀ (r / 2) := fun z hz ↦ mem_ball.mpr
      ((dist_triangle z w u₀).trans_lt
        (by linarith [mem_closedBall.mp hz, mem_ball.mp hw, hδ_def]))
    exact ⟨δ, hδ, M_s, hcb, hM_s, fun i z hz ↦ hg_bound i z (hcb hz)⟩
  have hF_split : ∀ z ∈ ball u₀ (r / 2), F z = (∑ i ∈ s, f i z) + R_s z := by
    intro z hz
    have hgz : Summable (fun i ↦ g i z) :=
      Summable.of_norm_bounded hM_s fun i ↦ hg_bound i z hz
    have h1 : Summable (fun i ↦ if i ∈ s then f i z else 0) :=
      Summable.of_norm_bounded hM fun i ↦ by
        split_ifs
        · exact hb i z (ball_subset_ball (by linarith) hz)
        · simp [hM_nn i]
    have hsum_eq : (∑' i, f i z) =
        (∑' i, if i ∈ s then f i z else 0) + ∑' i, g i z := by
      rw [← h1.tsum_add hgz]
      exact tsum_congr fun i ↦ by dsimp [g]; split_ifs <;> simp
    dsimp only [F, R_s]
    rw [hsum_eq, tsum_eq_sum (s := s) (fun i hi ↦ ite_eq_right hi)]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
  have hev : F =ᶠ[𝓝 u₀] ((fun z ↦ ∑ i ∈ s, f i z) + R_s) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with z hz
    exact hF_split z hz
  have hf_cd : ∀ i ∈ s, ContDiffAt ℂ α.degree (f i) u₀ := fun i _ ↦
    ((hf i).analyticAt_of_finiteDimensional
      (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffAt.of_le le_top
  have hsum_cd : ContDiffAt ℂ α.degree (fun z ↦ ∑ i ∈ s, f i z) u₀ :=
    ContDiffAt.sum hf_cd
  have hR_cd : ContDiffAt ℂ α.degree R_s u₀ :=
    (hR_diff.analyticAt_of_finiteDimensional
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))).contDiffAt.of_le le_top
  have hderiv_split : partialDerivVec ℂ α F u₀ =
      (∑ i ∈ s, partialDerivVec ℂ α (f i) u₀) + partialDerivVec ℂ α R_s u₀ := by
    rw [partialDerivVec_congr_of_eventuallyEq hev, partialDerivVec_add hsum_cd hR_cd,
      partialDerivVec_finset_sum s α hf_cd]
  rw [dist_eq_norm, hderiv_split, sub_add_cancel_left, norm_neg]
  have hR_bound : ∀ z ∈ ball u₀ (r / 2), ‖R_s z‖ ≤ ∑' i, M_s i := fun z hz ↦
    (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hM_s (fun i ↦ hg_bound i z hz)).norm).trans
      (Summable.tsum_le_tsum (fun i ↦ hg_bound i z hz)
        (Summable.of_norm_bounded hM_s (fun i ↦ hg_bound i z hz)).norm hM_s)
  have hcauchy := norm_partialDerivVec_le_of_bound isOpen_ball hR_diff (by positivity : 0 < r / 4)
    (closedBall_subset_ball (by linarith)) hR_bound α
  have hM_tail : ∑' i, M_s i = (∑' i, M i) - ∑ i ∈ s, M i := by
    have h1 : Summable (fun i ↦ if i ∈ s then M i else 0) :=
      hM.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hM_nn i; exact le_rfl])
        fun i ↦ by split_ifs <;> [exact le_rfl; exact hM_nn i]
    have h2 : (∑' i, M i) = (∑' i, if i ∈ s then M i else 0) + ∑' i, M_s i := by
      rw [← h1.tsum_add hM_s]
      exact tsum_congr fun i ↦ by dsimp [M_s]; split_ifs <;> simp
    have h3 : (∑' i, if i ∈ s then M i else 0) = ∑ i ∈ s, M i := by
      rw [tsum_eq_sum (s := s) (fun i hi ↦ ite_eq_right hi)]
      exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
    linarith
  have htail_nn : 0 ≤ ∑' i, M_s i := tsum_nonneg fun i ↦ by
    dsimp [M_s]; split_ifs <;> [exact le_rfl; exact hM_nn i]
  have htail_lt : ∑' i, M_s i < ε / K := by
    have hd := hs₀ s hs
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hM_tail, htail_nn]), neg_sub, ← hM_tail] at hd
    exact hd
  calc ‖partialDerivVec ℂ α R_s u₀‖
      ≤ (∑' i, M_s i) * (α.factorial : ℝ) * (r / 4)⁻¹ ^ α.degree := hcauchy
    _ ≤ (∑' i, M_s i) * K := by
        dsimp [K]; nlinarith [htail_nn]
    _ < (ε / K) * K := mul_lt_mul_of_pos_right htail_lt hK
    _ = ε := div_mul_cancel₀ ε hK.ne'

end Complex

/-! ### Parametric Gaussian-kernel differentiation helper -/

private lemma aestronglyMeasurable_weight_mul_exp {d : ℕ} {K : ℝ → ℂ}
    (hK : AEStronglyMeasurable K (volume.restrict (Ioo 0 1))) (m : ℕ) (u : Fin d → ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ K t * (t : ℂ) ^ (2 * m) *
        Complex.exp (-Real.pi * Complex.euclidSq u * (t : ℂ) ^ 2))
      (volume.restrict (Ioo 0 1)) := by
  refine (hK.mul ?_).mul ?_
  · exact (Complex.continuous_ofReal.pow (2 * m)).aestronglyMeasurable
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.pow 2))).aestronglyMeasurable

private lemma integrableOn_weight_mul_exp {d : ℕ} {K : ℝ → ℂ}
    (hK : IntegrableOn K (Ioo 0 1)) (m : ℕ) (u : Fin d → ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ K t * (t : ℂ) ^ (2 * m) *
        Complex.exp (-Real.pi * Complex.euclidSq u * (t : ℂ) ^ 2))
      (Ioo 0 1) := by
  refine (hK.norm.const_mul (Real.exp (Real.pi * ‖Complex.euclidSq u‖))).mono'
    (aestronglyMeasurable_weight_mul_exp hK.aestronglyMeasurable m u) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
    Complex.norm_exp]
  have ht1 : t ^ (2 * m) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  calc ‖K t‖ * t ^ (2 * m) * Real.exp (-Real.pi * Complex.euclidSq u * (t : ℂ) ^ 2).re
      ≤ ‖K t‖ * 1 * Real.exp (Real.pi * ‖Complex.euclidSq u‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht1 (norm_nonneg _))
          (exp_re_neg_pi_mul_sq_le le_rfl ht) (Real.exp_nonneg _)
          (mul_nonneg (norm_nonneg _) zero_le_one)
    _ = Real.exp (Real.pi * ‖Complex.euclidSq u‖) * ‖K t‖ := by ring

private lemma differentiable_weight_mul_exp_integral {d : ℕ} {K : ℝ → ℂ}
    (hK : IntegrableOn K (Ioo 0 1)) :
    Differentiable ℂ (fun u : Fin d → ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1,
      K t * Complex.exp (-Real.pi * Complex.euclidSq u * (t : ℂ) ^ 2)) := by
  have hg : Differentiable ℂ (fun z : ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1,
      K t * Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)) := by
    intro z₀
    let R : ℝ := ‖z₀‖ + 1
    let F : ℂ → ℝ → ℂ := fun z t ↦ K t * Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)
    let F' : ℂ → ℝ → ℂ := fun z t ↦
      K t * (-Real.pi * (t : ℂ) ^ 2) * Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := ball z₀ 1) (x₀ := z₀) (F := F) (F' := F')
      (bound := fun t ↦ (Real.pi * Real.exp (Real.pi * R)) * ‖K t‖)
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (Eventually.of_forall fun z ↦
        (hK.aestronglyMeasurable.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.pow 2))).aestronglyMeasurable))
      (by
        refine (hK.norm.const_mul (Real.exp (Real.pi * ‖z₀‖))).mono'
          (hK.aestronglyMeasurable.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.pow 2))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul, Complex.norm_exp]
        exact (mul_le_mul_of_nonneg_left (exp_re_neg_pi_mul_sq_le le_rfl ht)
          (norm_nonneg _)).trans_eq (mul_comm _ _))
      (by
        exact (hK.aestronglyMeasurable.mul (continuous_const.mul
          (Complex.continuous_ofReal.pow 2)).aestronglyMeasurable).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.pow 2))).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
        have hzR : ‖z‖ ≤ R := by
          rw [mem_ball, dist_eq_norm] at hz; linarith [norm_sub_norm_le z z₀]
        dsimp only [F']
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le, Complex.norm_exp]
        have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
        calc ‖K t‖ * (Real.pi * t ^ 2) * Real.exp (-Real.pi * z * (t : ℂ) ^ 2).re
            ≤ ‖K t‖ * (Real.pi * 1) * Real.exp (Real.pi * R) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2 Real.pi_pos.le)
                (norm_nonneg _)) (exp_re_neg_pi_mul_sq_le hzR ht) (Real.exp_nonneg _)
                (mul_nonneg (norm_nonneg _) (by positivity))
          _ = (Real.pi * Real.exp (Real.pi * R)) * ‖K t‖ := by ring)
      (hK.norm.const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _ z _
        dsimp only [F, F']
        have hlin : HasDerivAt (fun w : ℂ ↦ -Real.pi * w * (t : ℂ) ^ 2)
            (-Real.pi * (t : ℂ) ^ 2) z := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_id z).const_mul (-Real.pi : ℂ)).mul_const ((t : ℂ) ^ 2)
        exact (hlin.cexp.const_mul (K t)).congr_deriv (by ring))).2
    exact (hd.const_mul 2).differentiableAt
  exact hg.comp Complex.differentiable_euclidSq

/-- Multi-index partial derivative of the weighted Gaussian integral
`u ↦ 2 * ∫ t in Ioo 0 1, K t * exp (-π * euclidSq u * t ^ 2)`. -/
theorem Complex.partialDerivVec_two_mul_integral_exp_mul_sq {d : ℕ} {K : ℝ → ℂ}
    (hK : IntegrableOn K (Ioo 0 1)) (α : MultiIndex d) (u : Fin d → ℂ) :
    partialDerivVec ℂ α
        (fun z : Fin d → ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1,
          K t * Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) u =
      ∑ β ∈ α.iicFinset, Complex.crandallPoly α β u *
        (2 * ∫ t in Ioo (0 : ℝ) 1, K t * (t : ℂ) ^ (2 * (α.degree - β.degree)) *
          Complex.exp (-Real.pi * Complex.euclidSq u * (t : ℂ) ^ 2)) := by
  have hint_eq : ∀ (β : MultiIndex d) (w : Fin d → ℂ),
      2 * ∫ t in Ioo (0 : ℝ) 1, K t *
          partialDerivVec ℂ β
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) w =
        ∑ γ ∈ β.iicFinset, Complex.crandallPoly β γ w *
          (2 * ∫ t in Ioo (0 : ℝ) 1, K t * (t : ℂ) ^ (2 * (β.degree - γ.degree)) *
            Complex.exp (-Real.pi * Complex.euclidSq w * (t : ℂ) ^ 2)) := by
    intro β w
    have hcongr : ∫ t in Ioo (0 : ℝ) 1, K t *
          partialDerivVec ℂ β
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) w =
        ∫ t in Ioo (0 : ℝ) 1, ∑ γ ∈ β.iicFinset, Complex.crandallPoly β γ w *
          (K t * (t : ℂ) ^ (2 * (β.degree - γ.degree)) *
            Complex.exp (-Real.pi * Complex.euclidSq w * (t : ℂ) ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Complex.partialDerivVec_exp_neg_pi_euclidSq_mul_sq, ← mul_assoc, mul_sum, sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [hcongr, MeasureTheory.integral_finsetSum _ fun γ _ ↦
      (integrableOn_weight_mul_exp hK (β.degree - γ.degree) w).const_mul _, mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [integral_const_mul]; ring
  suffices h : ∀ (m : ℕ) (β : MultiIndex d), β.degree = m → ∀ w : Fin d → ℂ,
      partialDerivVec ℂ β
        (fun z : Fin d → ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1,
          K t * Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) w =
      2 * ∫ t in Ioo (0 : ℝ) 1, K t *
        partialDerivVec ℂ β
          (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) w by
    rw [h α.degree α rfl u, hint_eq α u]
  intro m
  induction m with
  | zero =>
    intro β hβ w
    rcases MultiIndex.eq_zero_of_degree_eq_zero hβ with rfl
    simp [partialDerivVec_zero]
  | succ m ih =>
    intro β hβ w
    have hne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
    obtain ⟨i, β', hβ_eq, hβ'_deg⟩ := exists_shift_multiIndex hne
    have hβ'_m : β'.degree = m := by omega
    let G₀ : (Fin d → ℂ) → ℂ := fun z ↦
      2 * ∫ t in Ioo (0 : ℝ) 1, K t * Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)
    have hG₀_cd : ContDiff ℂ ⊤ G₀ :=
      Differentiable.contDiff_of_finiteDimensional (differentiable_weight_mul_exp_integral hK)
    rw [← hβ_eq, partialDerivVec_single_add i β' (hG₀_cd.contDiffAt.of_le le_top)]
    let Iβ : (Fin d → ℂ) → ℂ := fun z ↦
      2 * ∫ t in Ioo (0 : ℝ) 1, K t *
        partialDerivVec ℂ β'
          (fun y : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq y * (t : ℂ) ^ 2)) z
    have hev : partialDerivVec ℂ β' G₀ = Iβ := funext (ih β' hβ'_m)
    have hIβ_diff : DifferentiableAt ℂ Iβ w := by
      have hIβ_eq : Iβ = fun z ↦ ∑ γ ∈ β'.iicFinset, Complex.crandallPoly β' γ z *
          (2 * ∫ t in Ioo (0 : ℝ) 1, K t * (t : ℂ) ^ (2 * (β'.degree - γ.degree)) *
            Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) := funext (hint_eq β')
      rw [hIβ_eq]
      refine DifferentiableAt.fun_sum fun γ _ ↦ (differentiable_complex_crandallPoly β' γ w).mul ?_
      have hKγ : IntegrableOn (fun t : ℝ ↦ K t * (t : ℂ) ^ (2 * (β'.degree - γ.degree)))
          (Ioo 0 1) := by
        simpa using integrableOn_weight_mul_exp hK (β'.degree - γ.degree) (0 : Fin d → ℂ)
      exact differentiable_weight_mul_exp_integral hKγ w
    rw [hev, fderiv_single_eq_deriv_line hIβ_diff i]
    obtain ⟨R₀, hR₀⟩ := (isCompact_closedBall w 1).exists_bound_of_continuousOn
      Complex.differentiable_euclidSq.continuous.continuousOn
    let R : ℝ := max R₀ 0
    have hpoly_bound : ∀ γ : MultiIndex d, ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall w 1, ‖Complex.crandallPoly β γ z‖ ≤ C := fun γ ↦ by
      obtain ⟨C, hC⟩ := (isCompact_closedBall w 1).exists_bound_of_continuousOn
        (Complex.continuous_crandallPoly β γ).continuousOn
      exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
    choose C hC_nonneg hC_le using hpoly_bound
    have hmaps : ∀ s ∈ ball (0 : ℂ) 1, w + s • Pi.single i 1 ∈ closedBall w 1 := by
      intro s hs
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsingle : ‖(Pi.single i (1 : ℂ) : Fin d → ℂ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j; by_cases hj : j = i <;> simp [hj]
      rw [mem_ball, dist_zero_right] at hs
      exact (mul_le_mul_of_nonneg_left hsingle (norm_nonneg s)).trans (by linarith)
    let F : ℂ → ℝ → ℂ := fun s t ↦ K t *
      partialDerivVec ℂ β'
        (fun y : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq y * (t : ℂ) ^ 2))
        (w + s • Pi.single i 1)
    let F' : ℂ → ℝ → ℂ := fun s t ↦ K t *
      partialDerivVec ℂ β
        (fun y : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq y * (t : ℂ) ^ 2))
        (w + s • Pi.single i 1)
    let bound : ℝ → ℝ := fun t ↦
      (∑ γ ∈ β.iicFinset, C γ * Real.exp (Real.pi * R)) * ‖K t‖
    have hint_part : ∀ (μ : MultiIndex d) (z : Fin d → ℂ),
        IntegrableOn (fun t : ℝ ↦ K t * partialDerivVec ℂ μ
          (fun y : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq y * (t : ℂ) ^ 2)) z)
          (Ioo 0 1) := fun μ z ↦ by
      have hsum_int : IntegrableOn
          (fun t : ℝ ↦ ∑ γ ∈ μ.iicFinset, Complex.crandallPoly μ γ z *
            (K t * (t : ℂ) ^ (2 * (μ.degree - γ.degree)) *
              Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2))) (Ioo 0 1) :=
        MeasureTheory.integrable_finsetSum μ.iicFinset fun γ _ ↦
          (integrableOn_weight_mul_exp hK (μ.degree - γ.degree) z).const_mul
            (Complex.crandallPoly μ γ z)
      refine hsum_int.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      rw [Complex.partialDerivVec_exp_neg_pi_euclidSq_mul_sq, ← mul_assoc, mul_sum, sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := ball (0 : ℂ) 1) (x₀ := 0)
      (F := F) (F' := F') (bound := bound)
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      (Eventually.of_forall fun s ↦ (hint_part β' (w + s • Pi.single i 1)).aestronglyMeasurable)
      (by simpa only [F, zero_smul, add_zero, IntegrableOn] using hint_part β' w)
      (by simpa only [F', zero_smul, add_zero] using (hint_part β w).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs
        have hmem := hmaps s hs
        have hzR : ‖Complex.euclidSq (w + s • Pi.single i 1)‖ ≤ R :=
          (hR₀ _ hmem).trans (le_max_left _ _)
        dsimp only [F', bound]
        rw [Complex.partialDerivVec_exp_neg_pi_euclidSq_mul_sq, ← mul_assoc, mul_sum, sum_mul,
          Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
        rw [show K t * ((t : ℂ) ^ (2 * (β.degree - γ.degree)) *
              Complex.crandallPoly β γ (w + s • Pi.single i 1)) *
              Complex.exp (-Real.pi * Complex.euclidSq (w + s • Pi.single i 1) * (t : ℂ) ^ 2) =
            Complex.crandallPoly β γ (w + s • Pi.single i 1) *
              (K t * (t : ℂ) ^ (2 * (β.degree - γ.degree)) *
                Complex.exp (-Real.pi * Complex.euclidSq (w + s • Pi.single i 1) * (t : ℂ) ^ 2))
            by ring, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le, Complex.norm_exp]
        have ht1 : t ^ (2 * (β.degree - γ.degree)) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
        calc ‖Complex.crandallPoly β γ (w + s • Pi.single i 1)‖ *
              (‖K t‖ * t ^ (2 * (β.degree - γ.degree)) *
                Real.exp (-Real.pi * Complex.euclidSq (w + s • Pi.single i 1) * (t : ℂ) ^ 2).re)
            ≤ C γ * (‖K t‖ * 1 * Real.exp (Real.pi * R)) :=
              mul_le_mul (hC_le γ _ hmem) (mul_le_mul
                (mul_le_mul_of_nonneg_left ht1 (norm_nonneg _))
                (exp_re_neg_pi_mul_sq_le hzR ht) (Real.exp_nonneg _)
                (mul_nonneg (norm_nonneg _) zero_le_one))
                (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ht.1.le _))
                  (Real.exp_nonneg _)) (hC_nonneg γ)
          _ = C γ * Real.exp (Real.pi * R) * ‖K t‖ := by ring)
      (hK.norm.const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _ s _
        dsimp only [F, F']
        let g : (Fin d → ℂ) → ℂ := fun y ↦
          partialDerivVec ℂ β'
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) y
        have hcd_exp : ContDiff ℂ ⊤
            (fun z : Fin d → ℂ ↦ Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2)) :=
          Differentiable.contDiff_of_finiteDimensional fun z ↦
            (((Complex.differentiable_euclidSq z).const_mul (-Real.pi : ℂ)).mul_const
              ((t : ℂ) ^ 2)).cexp
        have hg_diff : Differentiable ℂ g := by
          intro y
          have hrew : g = fun z : Fin d → ℂ ↦ ∑ γ ∈ β'.iicFinset,
              ((t : ℂ) ^ (2 * (β'.degree - γ.degree)) * Complex.crandallPoly β' γ z) *
                Complex.exp (-Real.pi * Complex.euclidSq z * (t : ℂ) ^ 2) := by
            funext z
            simp only [g, Complex.partialDerivVec_exp_neg_pi_euclidSq_mul_sq, sum_mul]
          rw [hrew]
          refine DifferentiableAt.fun_sum fun γ _ ↦
            ((differentiable_complex_crandallPoly β' γ y).const_mul _).mul ?_
          exact (((Complex.differentiable_euclidSq y).const_mul (-Real.pi : ℂ)).mul_const
            ((t : ℂ) ^ 2)).cexp
        have h1 : HasFDerivAt g (fderiv ℂ g (w + s • Pi.single i 1))
            (w + s • Pi.single i 1) := (hg_diff _).hasFDerivAt
        have h2 : HasDerivAt (fun r : ℂ ↦ w + r • Pi.single i 1) (Pi.single i 1) s := by
          simpa using ((hasDerivAt_id s).smul_const (Pi.single i 1)).const_add w
        refine ((h1.comp_hasDerivAt s h2).const_mul (K t)).congr_deriv ?_
        have hstep := partialDerivVec_single_add i β' (hcd_exp.contDiffAt.of_le le_top)
          (x := w + s • Pi.single i 1)
        rw [hβ_eq] at hstep
        change K t * fderiv ℂ g (w + s • Pi.single i 1) (Pi.single i 1) = _
        rw [← hstep])).2
    have hIβ_line : (fun s : ℂ ↦ Iβ (w + s • Pi.single i 1)) =
        fun s : ℂ ↦ 2 * ∫ t in Ioo (0 : ℝ) 1, F s t := rfl
    rw [hIβ_line, deriv_const_mul _ hd.differentiableAt, hd.deriv]
    simp only [F', zero_smul, add_zero, hβ_eq]

end
