module

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.NumberTheory.LSeries.EulerProduct

/-!
# Selberg--Delange Co-Factor Extraction and Multiplicative Euler Products

Algebraic and analytic co-factor extraction theory of the Selberg--Delange method over binomial
rings and $\mathbb{C}$, establishing the multiplicative prime-power summability criterion and
extending co-factor Dirichlet series and Euler products across $\mathrm{Re}(s) = 1$ toward
$\mathrm{Re}(s) = 1 / 2$.

## Main declarations

- `ArithmeticFunction.selbergDelangeCofactor`, `ArithmeticFunction.eq_selbergDelangeCofactor_iff`,
  `ArithmeticFunction.isMultiplicative_selbergDelangeCofactor_iff`,
  `ArithmeticFunction.selbergDelangeCofactor_prime_pow`,
  `ArithmeticFunction.selbergDelangeCofactor_prime`
- `EulerProduct.summable_norm_of_prime_pow`, `EulerProduct.eulerProduct_hasProd_of_prime_pow`,
  `EulerProduct.hasProd_primes_one_sub_inv_sq`
- `ArithmeticFunction.LSeriesSummable_selbergDelangeCofactor`,
  `ArithmeticFunction.differentiableOn_LSeries_selbergDelangeCofactor`,
  `ArithmeticFunction.LSeries_eq_mul_riemannZetaPow`,
  `ArithmeticFunction.LSeries_selbergDelangeCofactor_eulerProduct_hasProd`,
  `ArithmeticFunction.LSeries_selbergDelangeCofactor_ne_zero`

## References

* Bikram Misra, Biswajyoti Saha, *Triple convolution sums of the generalised divisor functions
  and related sums over primes*, arXiv:2509.04610 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.sigma Topology

/-! ### Selberg--Delange Co-Factor over Binomial Rings -/

namespace ArithmeticFunction

section CommRing
variable {R : Type*} [CommRing R] [BinomialRing R]

/-- The Selberg--Delange co-factor $g_z(f) := f * \tau_{-z}$ of order $z \in R$. -/
def selbergDelangeCofactor (z : R) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  f * divisorPow (-z)

/-- Defining Dirichlet convolution formula for `ArithmeticFunction.selbergDelangeCofactor`. -/
theorem selbergDelangeCofactor_def (z : R) (f : ArithmeticFunction R) :
    selbergDelangeCofactor z f = f * divisorPow (-z) := rfl

/-- At order $0$, `selbergDelangeCofactor 0 f` equals $f$. -/
@[simp, grind =] theorem selbergDelangeCofactor_zero_left (f : ArithmeticFunction R) :
    selbergDelangeCofactor 0 f = f := by
  rw [selbergDelangeCofactor_def, neg_zero, divisorPow_zero_left, mul_one]

/-- Extracting the order-$z$ co-factor of $\tau_w$ shifts the order to $\tau_{w - z}$. -/
@[simp] theorem selbergDelangeCofactor_divisorPow (z w : R) :
    selbergDelangeCofactor z (divisorPow w) = divisorPow (w - z) := by
  rw [selbergDelangeCofactor_def, divisorPow_mul, sub_eq_add_neg]

/-- Fundamental reconstruction identity $g_z(f) * \tau_z = f$. -/
@[simp] theorem selbergDelangeCofactor_mul_divisorPow (z : R) (f : ArithmeticFunction R) :
    selbergDelangeCofactor z f * divisorPow z = f := by
  rw [selbergDelangeCofactor_def, mul_assoc, divisorPow_mul, neg_add_cancel, divisorPow_zero_left,
    mul_one]

/-- Convolving $f$ with $\tau_z$ and extracting the order-$z$ co-factor recovers $f$. -/
@[simp] theorem mul_divisorPow_selbergDelangeCofactor (z : R) (f : ArithmeticFunction R) :
    selbergDelangeCofactor z (f * divisorPow z) = f := by
  rw [selbergDelangeCofactor_def, mul_assoc, divisorPow_mul, add_neg_cancel, divisorPow_zero_left,
    mul_one]

/-- Unique factorization characterization: $h = g_z(f)$ if and only if $f = h * \tau_z$. -/
theorem eq_selbergDelangeCofactor_iff {z : R} {f h : ArithmeticFunction R} :
    h = selbergDelangeCofactor z f ↔ f = h * divisorPow z :=
  ⟨fun hh ↦ hh ▸ (selbergDelangeCofactor_mul_divisorPow z f).symm,
   fun hf ↦ hf ▸ (mul_divisorPow_selbergDelangeCofactor z h).symm⟩

/-- Evaluation of `selbergDelangeCofactor z f` at $1$ equals $f(1)$. -/
@[simp, grind =] theorem selbergDelangeCofactor_one_apply (z : R) (f : ArithmeticFunction R) :
    selbergDelangeCofactor z f 1 = f 1 := by
  rw [selbergDelangeCofactor_def, mul_apply_one, divisorPow_one, mul_one]

/-- `selbergDelangeCofactor z f` is multiplicative if and only if $f$ is multiplicative. -/
@[simp, grind =] theorem isMultiplicative_selbergDelangeCofactor_iff {z : R}
    {f : ArithmeticFunction R} :
    (selbergDelangeCofactor z f).IsMultiplicative ↔ f.IsMultiplicative :=
  ⟨fun hg ↦ selbergDelangeCofactor_mul_divisorPow z f ▸ hg.mul (isMultiplicative_divisorPow z),
   fun hf ↦ (selbergDelangeCofactor_def z f).symm ▸ hf.mul (isMultiplicative_divisorPow (-z))⟩

/-- Multiplicativity of `selbergDelangeCofactor z f` for multiplicative $f$. -/
@[arith_mult] theorem IsMultiplicative.selbergDelangeCofactor {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (z : R) : (selbergDelangeCofactor z f).IsMultiplicative :=
  isMultiplicative_selbergDelangeCofactor_iff.mpr hf

/-- For multiplicative $f$, `selbergDelangeCofactor z f 1 = 1`. -/
theorem selbergDelangeCofactor_one {z : R} {f : ArithmeticFunction R} (hf : f.IsMultiplicative) :
    selbergDelangeCofactor z f 1 = 1 := (selbergDelangeCofactor_one_apply z f).trans hf.map_one

/-- Signed binomial formula $g_z(f)(p^k) = \sum_{j = 0}^k (-1)^{k - j} \binom{z}{k - j} f(p^j)$. -/
theorem selbergDelangeCofactor_prime_pow (z : R) (f : ArithmeticFunction R) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : selbergDelangeCofactor z f (p ^ k) =
      ∑ j ∈ Finset.range (k + 1), (k - j : ℤ).negOnePow • Ring.choose z (k - j) * f (p ^ j) := by
  have hmc (m : ℕ) : Ring.multichoose (-z) m = (m : ℤ).negOnePow • Ring.choose z m := by
    have h := Ring.choose_neg' (-z) m
    rw [neg_neg] at h
    rw [h, smul_smul, Int.units_mul_self, one_smul]
  rw [selbergDelangeCofactor_def, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ f x * divisorPow (-z) y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := Finset.mem_range_succ_iff.mp hj
  simp only [Function.Embedding.coeFn_mk, Nat.pow_div hjk hp.pos, divisorPow_prime_pow (-z) hp,
    hmc, mul_comm (f (p ^ j)), Nat.cast_sub hjk]

/-- Prime discrepancy formula: for multiplicative $f$ and prime $p$, $g_z(f)(p) = f(p) - z$. -/
theorem selbergDelangeCofactor_prime {z : R} {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) : selbergDelangeCofactor z f p = f p - z := by
  simpa [Finset.sum_range_succ, hf.map_one, Ring.choose_one_right, sub_eq_add_neg, add_comm] using
    selbergDelangeCofactor_prime_pow z f hp 1
end CommRing

/-- Non-vacuity witness in `ArithmeticFunction ℤ`: $g_1(\zeta) \ne g_1(\sigma_0)$. -/
theorem selbergDelangeCofactor_one_zeta_ne_sigma :
    selbergDelangeCofactor (1 : ℤ) (ζ : ArithmeticFunction ℤ) ≠
      selbergDelangeCofactor (1 : ℤ) (σ 0 : ArithmeticFunction ℤ) := by
  rw [← divisorPow_one_left, ← divisorPow_two_left, selbergDelangeCofactor_divisorPow,
    selbergDelangeCofactor_divisorPow, sub_self, show (2 : ℤ) - 1 = 1 by ring]
  exact fun h ↦ by have := divisorPow_injective h; omega

end ArithmeticFunction

/-! ### Multiplicative Prime-Power Summability and Euler Product Criterion -/

namespace EulerProduct

/-- **Multiplicative prime-power summability criterion**: if $h(0) = 0$, $h(1) = 1$, $h$ is
coprime-multiplicative, and $\sum_p \sum_{k \ge 1} \|h(p^k)\| < \infty$, then `Summable (‖h ·‖)`. -/
theorem summable_norm_of_prime_pow {R : Type*} [NormedField R] {h : ℕ → R} (hh₀ : h 0 = 0)
    (hh₁ : h 1 = 1) (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hloc : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦ ‖h ((p : ℕ) ^ (k + 1))‖))
    (hsum : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, ‖h ((p : ℕ) ^ (k + 1))‖)) :
    Summable (fun n : ℕ ↦ ‖h n‖) := by
  let g : ℕ → ℝ := fun n ↦ ‖h n‖
  have hg₀ : g 0 = 0 := by simp [g, hh₀]
  have hg₁ : g 1 = 1 := by simp [g, hh₁]
  have hgmul {m n : ℕ} (hmn : m.Coprime n) : g (m * n) = g m * g n := by simp [g, hmul hmn]
  have hgloc {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ ↦ ‖g (p ^ k)‖) :=
    ((summable_nat_add_iff 1).mp (hloc ⟨p, hp⟩)).congr fun _ ↦
      (Real.norm_of_nonneg (norm_nonneg _)).symm
  set S : ℝ := ∑' p : Nat.Primes, ∑' k : ℕ, g ((p : ℕ) ^ (k + 1))
  refine summable_of_sum_le (c := Real.exp S) (fun n ↦ norm_nonneg (h n)) fun F ↦ ?_
  set N : ℕ := F.sup id + 1
  obtain ⟨hs_sum, hs_has⟩ := summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hg₁ hgmul
    hgloc N
  have hs_ind : Summable (N.smoothNumbers.indicator g) := summable_subtype_iff_indicator.mp
    (hs_sum.congr fun _ ↦ Real.norm_of_nonneg (norm_nonneg _))
  have hF_le : ∑ n ∈ F, g n ≤ ∑' m : N.smoothNumbers, g m := by
    rw [tsum_subtype]; refine (Finset.sum_le_sum fun n hnF ↦ ?_).trans
      (hs_ind.sum_le_tsum F fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hg₀]; exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_iff_forall_le.mpr ⟨hn0, fun _ hpn _ _ ↦
        lt_of_le_of_lt (hpn.trans (Finset.le_sup (f := id) hnF)) (Nat.lt_succ_self _)⟩)]
  have hprod_le : ∏ p ∈ N.primesBelow, ∑' k : ℕ, g (p ^ k) ≤
      ∏ p ∈ N.primesBelow, Real.exp (∑' k : ℕ, g (p ^ (k + 1))) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun p hp ↦ ?_
    have hp0 : Summable (fun k : ℕ ↦ g (p ^ k)) :=
      (summable_nat_add_iff 1).mp (hloc ⟨p, Nat.prime_of_mem_primesBelow hp⟩)
    rw [hp0.tsum_eq_zero_add, pow_zero, hg₁, add_comm]; exact Real.add_one_le_exp _
  refine hF_le.trans (hs_has.tsum_eq.le.trans (hprod_le.trans ?_))
  rw [← Real.exp_sum, Real.exp_le_exp]
  let Pset : Set ℕ := {p : ℕ | p.Prime}; let φ : ℕ → ℝ := fun p ↦ ∑' k : ℕ, g (p ^ (k + 1))
  have hP_ind : Summable (Pset.indicator φ) := summable_subtype_iff_indicator.mp hsum
  rw [show S = ∑' p : ℕ, Pset.indicator φ p from tsum_subtype Pset φ]
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans (hP_ind.sum_le_tsum N.primesBelow fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) _)
  rw [Set.indicator_of_mem (Nat.prime_of_mem_primesBelow hp : p ∈ Pset)]

/-- **Euler product from prime-power summability** (`HasProd` form) over a complete normed field. -/
theorem eulerProduct_hasProd_of_prime_pow {R : Type*} [NormedField R] [CompleteSpace R] {h : ℕ → R}
    (hh₀ : h 0 = 0) (hh₁ : h 1 = 1) (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hloc : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦ ‖h ((p : ℕ) ^ (k + 1))‖))
    (hsum : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, ‖h ((p : ℕ) ^ (k + 1))‖)) :
    HasProd (fun p : Nat.Primes ↦ ∑' k : ℕ, h ((p : ℕ) ^ k)) (∑' n : ℕ, h n) :=
  eulerProduct_hasProd hh₁ hmul (summable_norm_of_prime_pow hh₀ hh₁ hmul hloc hsum) hh₀

/-- **Euler product from prime-power summability** (`tprod` form) over a complete normed field. -/
theorem eulerProduct_tprod_of_prime_pow {R : Type*} [NormedField R] [CompleteSpace R] {h : ℕ → R}
    (hh₀ : h 0 = 0) (hh₁ : h 1 = 1) (hmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n)
    (hloc : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦ ‖h ((p : ℕ) ^ (k + 1))‖))
    (hsum : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, ‖h ((p : ℕ) ^ (k + 1))‖)) :
    ∏' p : Nat.Primes, ∑' k : ℕ, h ((p : ℕ) ^ k) = ∑' n : ℕ, h n :=
  (eulerProduct_hasProd_of_prime_pow hh₀ hh₁ hmul hloc hsum).tprod_eq

/-- Evaluation $\prod_p (1 - p^{-2}) = \zeta(2)^{-1} = 6 / \pi^2$ (`HasProd` form). -/
theorem hasProd_primes_one_sub_inv_sq :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℂ) ^ 2) (6 / (Real.pi : ℂ) ^ 2) := by
  have hs2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hp := ArithmeticFunction.LSeries_divisorPow_eulerProduct_hasProd (-1 : ℂ) hs2
  rw [ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow (-1 : ℂ) hs2,
    Complex.riemannZetaPow_neg, Complex.riemannZetaPow_one_left hs2, riemannZeta_two, inv_div] at hp
  refine hp.congr_fun fun _ ↦ ?_
  rw [neg_neg, Complex.cpow_one, Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    Complex.cpow_natCast, one_div]

end EulerProduct

/-! ### Selberg--Delange Co-Factor Convergence and Euler Product Theorem -/

namespace ArithmeticFunction

/-- Equivalence between uncurried product summability and guarded iterated summability for higher
prime-power tails $\sum_p \sum_{k = 2}^\infty \|f(p^k)\|\,p^{-k\sigma_0}$. -/
theorem summable_prime_pow_tail_prod_iff (f : ℕ → ℂ) (σ₀ : ℝ) :
    Summable (fun pk : Nat.Primes × ℕ ↦
        ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)) ↔
      (∀ p : Nat.Primes, Summable (fun k : ℕ ↦
          ‖f ((p : ℕ) ^ (k + 2))‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀))) ∧
        Summable (fun p : Nat.Primes ↦ ∑' k : ℕ,
          ‖f ((p : ℕ) ^ (k + 2))‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀)) :=
  summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity)

/-- **Geometric prime-power tail criterion**: $\|f(p^k)\| \le C M^k$ ($k \ge 2$, $0 \le M <
2^{\sigma_0}$, $\sigma_0 > 1 / 2$) implies prime-power tail summability. -/
theorem summable_prime_pow_tail_of_norm_le_mul_pow {f : ℕ → ℂ} {σ₀ C M : ℝ} (hσ₀ : 1 / 2 < σ₀)
    (hC : 0 ≤ C) (hM₀ : 0 ≤ M) (hM : M < (2 : ℝ) ^ σ₀)
    (hf : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k → ‖f (p ^ k)‖ ≤ C * M ^ k) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)) := by
  rw [summable_prime_pow_tail_prod_iff]; let θ : ℝ := M / (2 : ℝ) ^ σ₀
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ σ₀ := by positivity
  have hgeom := summable_geometric_of_lt_one (div_nonneg hM₀ h2pos.le) ((div_lt_one h2pos).mpr hM)
  have hterm (p : Nat.Primes) (k : ℕ) :
      ‖f ((p : ℕ) ^ (k + 2))‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀) ≤
        C * M ^ 2 * (p : ℝ) ^ (-2 * σ₀) * θ ^ k := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hexp : (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀) =
        (p : ℝ) ^ (-2 * σ₀) * ((p : ℝ) ^ (-σ₀)) ^ k := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
      congr 1; push_cast; ring
    have hMθ : M * (p : ℝ) ^ (-σ₀) ≤ θ := by
      rw [Real.rpow_neg hp_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hM₀ h2pos
        (Real.rpow_le_rpow zero_le_two (by exact_mod_cast p.prop.two_le) (by linarith))
    rw [hexp]
    refine (mul_le_mul_of_nonneg_right (hf p p.prop (k + 2) (by omega)) (by positivity)).trans ?_
    rw [show (C * M ^ (k + 2)) * ((p : ℝ) ^ (-2 * σ₀) * ((p : ℝ) ^ (-σ₀)) ^ k) =
      C * M ^ 2 * (p : ℝ) ^ (-2 * σ₀) * (M * (p : ℝ) ^ (-σ₀)) ^ k by
      rw [pow_add M k 2, mul_pow]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMθ k) (by positivity)
  have hloc (p : Nat.Primes) :=
    (hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ by positivity) (hterm p)
  refine ⟨hloc, ((Nat.Primes.summable_rpow.mpr (by linarith : -2 * σ₀ < -1)).mul_left
      (C * M ^ 2 * ∑' k : ℕ, θ ^ k)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun p ↦ ?_⟩
  exact ((hloc p).tsum_le_tsum (hterm p) (hgeom.mul_left _)).trans_eq (by rw [tsum_mul_left]; ring)

private lemma multichoose_real_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ Ring.multichoose r k := by
  simpa [divisorPow_prime_pow r Nat.prime_two k] using divisorPow_nonneg hr (2 ^ k)

private lemma norm_selbergDelangeCofactor_prime_pow_add_two_le {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (z : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖selbergDelangeCofactor z f (p ^ (k + 2))‖ ≤
      Ring.multichoose ‖z‖ (k + 2) + ‖f p‖ * Ring.multichoose ‖z‖ (k + 1) +
        ∑ i ∈ Finset.range (k + 1), ‖f (p ^ (i + 2))‖ * Ring.multichoose ‖z‖ (k - i) := by
  have hexp : selbergDelangeCofactor z f (p ^ (k + 2)) =
      ∑ j ∈ Finset.range (k + 3), f (p ^ j) * divisorPow (-z) (p ^ (k + 2 - j)) := by
    rw [selbergDelangeCofactor_def, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * divisorPow (-z) b),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    exact Finset.sum_congr rfl fun _ hj ↦ by
      simp [Nat.pow_div (Finset.mem_range_succ_iff.mp hj) hp.pos]
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hexp
  simp only [Nat.zero_add, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, pow_zero, pow_one,
    Nat.sub_zero, Nat.add_sub_add_right, show k + 2 - 1 = k + 1 by omega, hf.map_one,
    one_mul] at hexp
  have hd (m : ℕ) : ‖divisorPow (-z) (p ^ m)‖ ≤ Ring.multichoose ‖z‖ m := by
    simpa [divisorPow_prime_pow ‖z‖ hp m] using norm_divisorPow_le (-z) (p ^ m)
  rw [hexp]
  have h12 := norm_add_le
    ((∑ i ∈ Finset.range (k + 1), f (p ^ (i + 2)) * divisorPow (-z) (p ^ (k - i))) +
      f p * divisorPow (-z) (p ^ (k + 1))) (divisorPow (-z) (p ^ (k + 2)))
  have h1 := norm_add_le (∑ i ∈ Finset.range (k + 1), f (p ^ (i + 2)) *
    divisorPow (-z) (p ^ (k - i))) (f p * divisorPow (-z) (p ^ (k + 1)))
  have hs : ‖∑ i ∈ Finset.range (k + 1), f (p ^ (i + 2)) * divisorPow (-z) (p ^ (k - i))‖ ≤
      ∑ i ∈ Finset.range (k + 1), ‖f (p ^ (i + 2))‖ * Ring.multichoose ‖z‖ (k - i) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _))
  have hp1 : ‖f p * divisorPow (-z) (p ^ (k + 1))‖ ≤ ‖f p‖ * Ring.multichoose ‖z‖ (k + 1) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)
  linarith [hd (k + 2)]

private lemma exists_cofactor_prime_tail_bound {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (z : ℂ) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re)
    (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀))) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ p : Nat.Primes,
      Summable (fun k : ℕ ↦ ‖LSeries.term (selbergDelangeCofactor z f ·) s ((p : ℕ) ^ (k + 2))‖) ∧
        ∑' k : ℕ, ‖LSeries.term (selbergDelangeCofactor z f ·) s ((p : ℕ) ^ (k + 2))‖ ≤
          C₂ * (p : ℝ) ^ (-2 * σ₀) + C₁ * (‖f (p : ℕ)‖ * (p : ℝ) ^ (-2 * σ₀)) +
          C₀ * ∑' i : ℕ, ‖f ((p : ℕ) ^ (i + 2))‖ * (p : ℝ) ^ (-((i + 2 : ℕ) : ℝ) * σ₀) := by
  let x₀ : ℝ := (2 : ℝ) ^ (-σ₀); let V : ℕ → ℝ := fun m ↦ Ring.multichoose ‖z‖ m * x₀ ^ m
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_abs : |x₀| < 1 := by
    rw [abs_of_pos hx₀_pos]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hV_nn (m : ℕ) : 0 ≤ V m :=
    mul_nonneg (multichoose_real_nonneg (norm_nonneg z) m) (by positivity)
  have hV := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ‖z‖) hx₀_abs).summable
  have hV1 : Summable (fun k ↦ V (k + 1)) := (summable_nat_add_iff 1).mpr hV
  have hV2 : Summable (fun k ↦ V (k + 2)) := (summable_nat_add_iff 2).mpr hV
  have hV_norm : Summable (fun m ↦ ‖V m‖) := hV.congr fun m ↦ (Real.norm_of_nonneg (hV_nn m)).symm
  refine ⟨∑' m, V m, tsum_nonneg hV_nn, x₀⁻¹ * ∑' k, V (k + 1),
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦ hV_nn (k + 1)), (x₀ ^ 2)⁻¹ * ∑' k, V (k + 2),
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦ hV_nn (k + 2)), fun p ↦ ?_⟩
  have hU_norm := (hpow.prod_factor p).congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hs1 := hV2.mul_left ((p : ℝ) ^ (-2 * σ₀) * (x₀ ^ 2)⁻¹)
  have hs2 := hV1.mul_left (‖f (p : ℕ)‖ * (p : ℝ) ^ (-2 * σ₀) * x₀⁻¹)
  have hs3 := (hasSum_sum_range_mul_of_summable_norm hU_norm hV_norm).summable
  have hM := (hs1.add hs2).add hs3; set xp : ℝ := (p : ℝ) ^ (-s.re)
  have hxp_pos : 0 < xp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.prop.pos) _
  have hxp_σ₀ : xp ≤ (p : ℝ) ^ (-σ₀) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (neg_le_neg hs)
  have hxp_x₀ : xp ≤ x₀ := hxp_σ₀.trans (by
    dsimp [x₀]; rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg zero_le_two]
    exact inv_anti₀ (by positivity)
      (Real.rpow_le_rpow zero_le_two (by exact_mod_cast p.prop.two_le) (by linarith)))
  have hxp_pow (m : ℕ) : xp ^ m ≤ (p : ℝ) ^ (-(m : ℝ) * σ₀) := by
    refine (pow_le_pow_left₀ hxp_pos.le hxp_σ₀ m).trans_eq ?_
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
  have hle (k : ℕ) : ‖LSeries.term (selbergDelangeCofactor z f ·) s ((p : ℕ) ^ (k + 2))‖ ≤
      ((p : ℝ) ^ (-2 * σ₀) * (x₀ ^ 2)⁻¹) * V (k + 2) +
        (‖f (p : ℕ)‖ * (p : ℝ) ^ (-2 * σ₀) * x₀⁻¹) * V (k + 1) + ∑ i ∈ Finset.range (k + 1),
          (‖f ((p : ℕ) ^ (i + 2))‖ * (p : ℝ) ^ (-((i + 2 : ℕ) : ℝ) * σ₀)) * V (k - i) := by
    rw [TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero (k + 2), norm_mul, norm_pow,
      Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    change ‖selbergDelangeCofactor z f ((p : ℕ) ^ (k + 2))‖ * xp ^ (k + 2) ≤ _
    have hx_k2 : xp ^ (k + 2) ≤ (p : ℝ) ^ (-2 * σ₀) * x₀ ^ k := by
      rw [pow_add xp k 2, mul_comm (xp ^ k)]; exact mul_le_mul (by simpa using hxp_pow 2)
        (pow_le_pow_left₀ hxp_pos.le hxp_x₀ k) (by positivity) (by positivity)
    have ht1 : Ring.multichoose ‖z‖ (k + 2) * xp ^ (k + 2) ≤
        ((p : ℝ) ^ (-2 * σ₀) * (x₀ ^ 2)⁻¹) * V (k + 2) :=
      (mul_le_mul_of_nonneg_left hx_k2
        (multichoose_real_nonneg (norm_nonneg z) (k + 2))).trans_eq
        (by dsimp [V]; rw [pow_add x₀ k 2]; field_simp [hx₀_pos.ne'])
    have ht2 : ‖f (p : ℕ)‖ * Ring.multichoose ‖z‖ (k + 1) * xp ^ (k + 2) ≤
        (‖f (p : ℕ)‖ * (p : ℝ) ^ (-2 * σ₀) * x₀⁻¹) * V (k + 1) :=
      (mul_le_mul_of_nonneg_left hx_k2 (mul_nonneg (norm_nonneg (f (p : ℕ)))
        (multichoose_real_nonneg (norm_nonneg z) (k + 1)))).trans_eq
        (by dsimp [V]; rw [pow_succ x₀ k]; field_simp [hx₀_pos.ne'])
    have ht3 : (∑ i ∈ Finset.range (k + 1),
          ‖f ((p : ℕ) ^ (i + 2))‖ * Ring.multichoose ‖z‖ (k - i)) * xp ^ (k + 2) ≤
        ∑ i ∈ Finset.range (k + 1),
          (‖f ((p : ℕ) ^ (i + 2))‖ * (p : ℝ) ^ (-((i + 2 : ℕ) : ℝ) * σ₀)) * V (k - i) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik := Finset.mem_range_succ_iff.mp hi
      rw [show xp ^ (k + 2) = xp ^ (i + 2) * xp ^ (k - i) by rw [← pow_add]; congr 1; omega,
        show ‖f ((p : ℕ) ^ (i + 2))‖ * Ring.multichoose ‖z‖ (k - i) *
          (xp ^ (i + 2) * xp ^ (k - i)) = (‖f ((p : ℕ) ^ (i + 2))‖ * xp ^ (i + 2)) *
          (Ring.multichoose ‖z‖ (k - i) * xp ^ (k - i)) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hxp_pow (i + 2)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxp_pos.le hxp_x₀ _)
          (multichoose_real_nonneg (norm_nonneg z) _))
        (mul_nonneg (multichoose_real_nonneg (norm_nonneg z) _) (by positivity)) (by positivity)
    have htri := mul_le_mul_of_nonneg_right
      (norm_selbergDelangeCofactor_prime_pow_add_two_le hf z p.prop k)
      (by positivity : 0 ≤ xp ^ (k + 2))
    linarith
  have hsum_term := hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ⟨hsum_term, (hsum_term.tsum_le_tsum hle hM).trans_eq ?_⟩
  rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
    ← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hU_norm hV_norm]; ring

/-- Local prime-power series summability on $\mathrm{Re}(s) \ge \sigma_0$ from tail summability. -/
theorem summable_prime_pow_mul_cpow_of_tail {f : ℕ → ℂ} {σ₀ : ℝ}
    (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)))
    {s : ℂ} (hs : σ₀ ≤ s.re) (p : Nat.Primes) :
    Summable (fun k : ℕ ↦ f ((p : ℕ) ^ k) * ((p : ℂ) ^ (-s)) ^ k) := by
  rw [← summable_norm_iff, ← summable_nat_add_iff 2]
  refine (hpow.prod_factor p).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re,
    ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)), ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hexp : -s.re * ((k + 2 : ℕ) : ℝ) ≤ -((k + 2 : ℕ) : ℝ) * σ₀ := by
    have := mul_le_mul_of_nonneg_left (neg_le_neg hs) (Nat.cast_nonneg (k + 2)); linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) hexp) (norm_nonneg _)

private lemma tsum_term_selbergDelangeCofactor_prime_pow {f : ArithmeticFunction ℂ} {z : ℂ}
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)))
    {s : ℂ} (hs : σ₀ ≤ s.re) (p : Nat.Primes) :
    ∑' k : ℕ, LSeries.term (selbergDelangeCofactor z f ·) s ((p : ℕ) ^ k) =
      (1 - (p : ℂ) ^ (-s)) ^ z * ∑' k : ℕ, f ((p : ℕ) ^ k) * ((p : ℂ) ^ (-s)) ^ k := by
  let w : ℂ := (p : ℂ) ^ (-s)
  have hw_norm : ‖w‖ < 1 := by
    dsimp [w]; rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hA := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := -z) hw_norm
  rw [one_div, ← Complex.cpow_neg, neg_neg] at hA
  have hB := summable_prime_pow_mul_cpow_of_tail hpow hs p
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hB.norm hA.summable.norm
  rw [hA.tsum_eq, mul_comm _ ((1 - w) ^ z)] at hcauchy
  refine (hcauchy.trans (tsum_congr fun k ↦ ?_)).symm
  rw [TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero k, selbergDelangeCofactor_def,
    ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * divisorPow (-z) b),
    Nat.divisors_prime_pow p.prop, Finset.sum_map, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := Finset.mem_range_succ_iff.mp hj
  simp only [Function.Embedding.coeFn_mk, Nat.pow_div hjk p.prop.pos,
    divisorPow_prime_pow (-z) p.prop]
  change _ = _ * w ^ k
  rw [show w ^ k = w ^ j * w ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]; ring

section CofactorConvergence
variable {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) {z : ℂ} {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
  (hprime : Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - z‖ * (p : ℝ) ^ (-σ₀)))
  (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
    ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)))
include hf hσ₀ hprime hpow

/-- **Selberg--Delange co-factor absolute convergence** on $\mathrm{Re}(s) \ge \sigma_0$. -/
theorem LSeriesSummable_selbergDelangeCofactor {s : ℂ} (hs : σ₀ ≤ s.re) :
    LSeriesSummable (selbergDelangeCofactor z f ·) s := by
  have hg := hf.selbergDelangeCofactor z; refine Summable.of_norm ?_
  obtain ⟨C₀, _, C₁, hC₁_nn, C₂, _, htail⟩ := exists_cofactor_prime_tail_bound hf z hσ₀ hs hpow
  have hloc (p : Nat.Primes) :
      Summable (fun k : ℕ ↦ ‖LSeries.term (selbergDelangeCofactor z f ·) s ((p : ℕ) ^ (k + 1))‖) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦
      ‖LSeries.term (selbergDelangeCofactor z f ·) s ((p : ℕ) ^ (k + 1))‖) 1).mp (htail p).1
  have hh₁ : LSeries.term (selbergDelangeCofactor z f ·) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, hg.map_one, Nat.cast_one, Complex.one_cpow, div_one]
  refine EulerProduct.summable_norm_of_prime_pow (LSeries.term_zero _ _) hh₁
    (TauCeti.LSeries.term_mul_of_coprime fun _ _ hmn ↦ hg.map_mul_of_coprime hmn) hloc ?_
  have hp2 : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ₀)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hpow_outer := ((summable_prime_pow_tail_prod_iff (f ·) σ₀).mp hpow).2
  refine (((hprime.mul_left (1 + C₁)).add (hp2.mul_left (C₂ + ‖z‖ * C₁))).add
      (hpow_outer.mul_left C₀)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [(hloc p).tsum_eq_zero_add]
  have hp1 : ‖LSeries.term (selbergDelangeCofactor z f ·) s ((p : ℕ) ^ (0 + 1))‖ ≤
      ‖f (p : ℕ) - z‖ * (p : ℝ) ^ (-σ₀) := by
    rw [Nat.zero_add, TauCeti.LSeries.term_pow (p : ℕ) p.prop.ne_zero 1, pow_one, pow_one, norm_mul,
      Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re,
      selbergDelangeCofactor_prime hf p.prop]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (neg_le_neg hs))
      (norm_nonneg _)
  have hfp_bound : ‖f (p : ℕ)‖ * (p : ℝ) ^ (-2 * σ₀) ≤
      ‖f (p : ℕ) - z‖ * (p : ℝ) ^ (-σ₀) + ‖z‖ * (p : ℝ) ^ (-2 * σ₀) := by
    have hfp : ‖f (p : ℕ)‖ ≤ ‖f (p : ℕ) - z‖ + ‖z‖ := by simpa using norm_add_le (f (p : ℕ) - z) z
    have hp_rpow : (p : ℝ) ^ (-2 * σ₀) ≤ (p : ℝ) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)
    refine (mul_le_mul_of_nonneg_right hfp (by positivity)).trans ?_; rw [add_mul]; gcongr
  refine (add_le_add hp1 (htail p).2).trans ?_; rw [← add_assoc, add_le_add_iff_right]
  linarith only [mul_le_mul_of_nonneg_left hfp_bound hC₁_nn]

/-- Upper bound $\sigma_a(g_z(f)) \le \sigma_0$ on the abscissa of absolute convergence. -/
theorem abscissaOfAbsConv_selbergDelangeCofactor_le :
    LSeries.abscissaOfAbsConv (selbergDelangeCofactor z f ·) ≤ σ₀ :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦
    LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow (by simpa using hy.le)

/-- Holomorphicity of $s \mapsto L(g_z(f), s)$ on $\{\sigma_0 < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_LSeries_selbergDelangeCofactor :
    DifferentiableOn ℂ (LSeries (selbergDelangeCofactor z f ·)) {s : ℂ | σ₀ < s.re} :=
  (LSeries_differentiableOn _).mono fun _ hs ↦
    (abscissaOfAbsConv_selbergDelangeCofactor_le hf hσ₀ hprime hpow).trans_lt
      (EReal.coe_lt_coe_iff.mpr hs)

/-- When $\sigma_0 \le 1$, $L(f, s)$ converges absolutely on $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_of_selbergDelangeCofactor (hσ₁ : σ₀ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (f ·) s := by
  simpa [selbergDelangeCofactor_mul_divisorPow] using LSeriesSummable_mul
    (LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow (hσ₁.trans hs.le))
    (LSeriesSummable_divisorPow z hs)

/-- **Selberg--Delange zeta-power factorization**: $L(f, s) = L(g_z(f), s)\,\zeta(s)^z$ on
$\mathrm{Re}(s) > 1$. -/
theorem LSeries_eq_mul_riemannZetaPow (hσ₁ : σ₀ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (f ·) s = LSeries (selbergDelangeCofactor z f ·) s * Complex.riemannZetaPow z s := by
  have hmul := LSeries_mul'
    (LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow (hσ₁.trans hs.le))
    (LSeriesSummable_divisorPow z hs)
  rwa [selbergDelangeCofactor_mul_divisorPow, LSeries_divisorPow_eq_riemannZetaPow z hs] at hmul

/-- **Selberg--Delange co-factor Euler product** (`HasProd` form) on $\mathrm{Re}(s) \ge
\sigma_0$. -/
theorem LSeries_selbergDelangeCofactor_eulerProduct_hasProd {s : ℂ} (hs : σ₀ ≤ s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) ^ z *
        ∑' k : ℕ, f ((p : ℕ) ^ k) * ((p : ℂ) ^ (-s)) ^ k)
      (LSeries (selbergDelangeCofactor z f ·) s) := by
  have hg := hf.selbergDelangeCofactor z
  have hprod := EulerProduct.eulerProduct_hasProd (by simp [hg.map_one])
    (TauCeti.LSeries.term_mul_of_coprime fun _ _ hmn ↦ hg.map_mul_of_coprime hmn)
    (LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow hs).norm (LSeries.term_zero _ _)
  rwa [funext (tsum_term_selbergDelangeCofactor_prime_pow hσ₀ hpow hs)] at hprod

/-- **Selberg--Delange co-factor Euler product** (`tprod` form) on $\mathrm{Re}(s) \ge \sigma_0$. -/
theorem LSeries_selbergDelangeCofactor_eulerProduct_tprod {s : ℂ} (hs : σ₀ ≤ s.re) :
    ∏' p : Nat.Primes, ((1 - (p : ℂ) ^ (-s)) ^ z *
        ∑' k : ℕ, f ((p : ℕ) ^ k) * ((p : ℂ) ^ (-s)) ^ k) =
      LSeries (selbergDelangeCofactor z f ·) s :=
  (LSeries_selbergDelangeCofactor_eulerProduct_hasProd hf hσ₀ hprime hpow hs).tprod_eq

/-- Specialization of `LSeries_selbergDelangeCofactor_eulerProduct_hasProd` at $s = 1$. -/
theorem LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd (hσ₁ : σ₀ ≤ 1) :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) ^ z * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k)
      (LSeries (selbergDelangeCofactor z f ·) 1) := by
  refine (LSeries_selbergDelangeCofactor_eulerProduct_hasProd hf hσ₀ hprime hpow
    (s := 1) (by simpa using hσ₁)).congr_fun fun _ ↦ ?_
  rw [Complex.cpow_neg_one, ← one_div]
  exact congrArg _ (tsum_congr fun _ ↦ by rw [one_div_pow, mul_one_div])

/-- **Nonvanishing criterion for $L(g_z(f), s)$** when no local prime-power series vanishes. -/
theorem LSeries_selbergDelangeCofactor_ne_zero {s : ℂ} (hs : σ₀ ≤ s.re)
    (hloc : ∀ p : Nat.Primes, ∑' k : ℕ, f ((p : ℕ) ^ k) * ((p : ℂ) ^ (-s)) ^ k ≠ 0) :
    LSeries (selbergDelangeCofactor z f ·) s ≠ 0 := by
  have hg := hf.selbergDelangeCofactor z
  refine TauCeti.LSeries.LSeries_ne_zero_of_tsum_term_prime_pow_ne_zero hg.map_one
    (fun _ _ hmn ↦ hg.map_mul_of_coprime hmn)
    (LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow hs) fun p ↦ ?_
  rw [tsum_term_selbergDelangeCofactor_prime_pow hσ₀ hpow hs p]; refine mul_ne_zero ?_ (hloc p)
  have hpnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 :=
    Units.val_oneSub _ hpnorm ▸ (Units.oneSub _ hpnorm).ne_zero
  rw [Complex.cpow_def_of_ne_zero hne]
  exact Complex.exp_ne_zero _

/-- Specialization of `LSeries_selbergDelangeCofactor_ne_zero` at $s = 1$. -/
theorem LSeries_selbergDelangeCofactor_one_ne_zero (hσ₁ : σ₀ ≤ 1)
    (hloc : ∀ p : Nat.Primes, ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k ≠ 0) :
    LSeries (selbergDelangeCofactor z f ·) 1 ≠ 0 :=
  LSeries_selbergDelangeCofactor_ne_zero hf hσ₀ hprime hpow (by simpa using hσ₁) fun p ↦ by
    have hrew : (∑' k : ℕ, f ((p : ℕ) ^ k) * ((p : ℂ) ^ (-(1 : ℂ))) ^ k) =
        ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k :=
      tsum_congr fun _ ↦ by rw [Complex.cpow_neg_one, ← one_div, one_div_pow, mul_one_div]
    rw [hrew]; exact hloc p
end CofactorConvergence

/-- Iterated-summability form of `ArithmeticFunction.LSeriesSummable_selbergDelangeCofactor`. -/
theorem LSeriesSummable_selbergDelangeCofactor_of_iterated {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) {z : ℂ} {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    (hprime : Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - z‖ * (p : ℝ) ^ (-σ₀)))
    (hloc : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦
      ‖f ((p : ℕ) ^ (k + 2))‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀)))
    (hpow : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ,
      ‖f ((p : ℕ) ^ (k + 2))‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀)))
    {s : ℂ} (hs : σ₀ ≤ s.re) : LSeriesSummable (selbergDelangeCofactor z f ·) s :=
  LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime
    ((summable_prime_pow_tail_prod_iff _ σ₀).mpr ⟨hloc, hpow⟩) hs

end ArithmeticFunction
