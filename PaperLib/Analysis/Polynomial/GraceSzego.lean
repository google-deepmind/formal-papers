module

public import PaperLib.Analysis.Polynomial.PolarDerivative
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Grace's Apolarity Theorem and Szegő's Composition Theorem

This module formalizes the classical algebraic and complex-analytic theory of apolarity and
binomial composition for univariate polynomials, following Grace (1902), Szegő (1922), and
Borwein–Erdélyi (*Polynomials and Polynomial Inequalities*, GTM 161, §3.4).

## Main declarations

* `Polynomial.apolarityPairing`: the degree-`n` apolarity pairing of two polynomials over a field
  `K`, with bilinearity, graded symmetry, polar-derivative reduction
  (`Polynomial.apolarityPairing_mul_X_sub_C`), and iterated derivative reduction
  (`Polynomial.apolarityPairing_of_coeff_zero_iter`).
* `Polynomial.natDegree_polarDeriv_eq_sub_one`: centroid degree preservation for the order-`n`
  Laguerre polar derivative with a pole outside a closed disk containing all roots.
* `Polynomial.exists_isRoot_mem_closedBall_of_apolarityPairing_eq_zero` and
  `Polynomial.exists_isRoot_mem_closedBall_of_apolarityPairing_eq_zero_of_le`: Grace's apolarity
  theorem on closed disks in `ℂ`, for equal degrees and generalized to `q.natDegree ≤ n`.
* `Polynomial.szegoComposition`: the degree-`n` Szegő (binomial) composition of two polynomials
  over a field `K`, with coefficient, commutativity, evaluation, and binomial-sum formulas.
* `Polynomial.exists_isRoot_eq_neg_mul_of_isRoot_szegoComposition` and
  `Polynomial.exists_isRoot_eq_neg_mul_of_binomial_szegoComposition`: Szegő's composition theorem
  on closed disks in `ℂ`.
* `Polynomial.grace_witness_quadratic`, `Polynomial.szegoComposition_sign_sharp`: concrete
  inhabitation and sign-sharpness theorems under standard Lean axioms.

## References

* Roberto S. Costas-Santos, *On Polar Jacobi Polynomials*, arXiv:2409.04502 (2024) (source
  licensed under CC0 1.0).
-/

public section

namespace Polynomial

section ApolarityPairing

variable {K : Type*} [Field K]

/-- The degree-`n` apolarity pairing of two univariate polynomials `p, q : K[X]` over a field `K`,
defined as `∑ k ∈ Finset.range (n + 1), (-1) ^ k / (n.choose k) * p.coeff k * q.coeff (n - k)`. -/
noncomputable def apolarityPairing (n : ℕ) (p q : K[X]) : K :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : K) ^ k / (n.choose k : K) * p.coeff k * q.coeff (n - k)

/-- Unfolding formula for `Polynomial.apolarityPairing`. -/
theorem apolarityPairing_def (n : ℕ) (p q : K[X]) :
    apolarityPairing n p q =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k / (n.choose k : K) * p.coeff k * q.coeff (n - k) := by
  rfl

/-- The apolarity pairing vanishes when the left polynomial is zero. -/
@[simp, grind =]
theorem apolarityPairing_zero_left (n : ℕ) (q : K[X]) :
    apolarityPairing n (0 : K[X]) q = 0 := by
  simp [apolarityPairing_def]

/-- The apolarity pairing vanishes when the right polynomial is zero. -/
@[simp, grind =]
theorem apolarityPairing_zero_right (n : ℕ) (p : K[X]) :
    apolarityPairing n p (0 : K[X]) = 0 := by
  simp [apolarityPairing_def]

/-- Left additivity of `Polynomial.apolarityPairing`. -/
theorem apolarityPairing_add_left (n : ℕ) (p₁ p₂ q : K[X]) :
    apolarityPairing n (p₁ + p₂) q =
      apolarityPairing n p₁ q + apolarityPairing n p₂ q := by
  simp only [apolarityPairing_def, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Right additivity of `Polynomial.apolarityPairing`. -/
theorem apolarityPairing_add_right (n : ℕ) (p q₁ q₂ : K[X]) :
    apolarityPairing n p (q₁ + q₂) =
      apolarityPairing n p q₁ + apolarityPairing n p q₂ := by
  simp only [apolarityPairing_def, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Left `K`-linearity of `Polynomial.apolarityPairing` with respect to scalar multiplication. -/
theorem apolarityPairing_smul_left (n : ℕ) (a : K) (p q : K[X]) :
    apolarityPairing n (a • p) q = a * apolarityPairing n p q := by
  simp only [apolarityPairing_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Right `K`-linearity of `Polynomial.apolarityPairing` with respect to scalar multiplication. -/
theorem apolarityPairing_smul_right (n : ℕ) (a : K) (p q : K[X]) :
    apolarityPairing n p (a • q) = a * apolarityPairing n p q := by
  simp only [apolarityPairing_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Graded symmetry of `Polynomial.apolarityPairing`: swapping `p` and `q` multiplies the pairing
by `(-1) ^ n`. -/
theorem apolarityPairing_symm (n : ℕ) (p q : K[X]) :
    apolarityPairing n q p = (-1 : K) ^ n * apolarityPairing n p q := by
  rw [apolarityPairing_def, apolarityPairing_def, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦
    (-1 : K) ^ k / (n.choose k : K) * q.coeff k * p.coeff (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
  have hchoose : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
  have hsign : (-1 : K) ^ (n - k) = (-1 : K) ^ n * (-1 : K) ^ k := by
    have h1 : (-1 : K) ^ (n - k) * (-1 : K) ^ k = (-1 : K) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have h2 : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : K) ^ (n - k) = (-1 : K) ^ (n - k) * ((-1 : K) ^ k * (-1 : K) ^ k) := by
        rw [h2, mul_one]
      _ = ((-1 : K) ^ (n - k) * (-1 : K) ^ k) * (-1 : K) ^ k := by ring
      _ = (-1 : K) ^ n * (-1 : K) ^ k := by rw [h1]
  rw [hsub, hsub2, hchoose, hsign]
  ring

/-- At degree `n = 0`, the apolarity pairing equals the product of constant terms. -/
@[simp, grind =]
theorem apolarityPairing_zero_degree (p q : K[X]) :
    apolarityPairing 0 p q = p.coeff 0 * q.coeff 0 := by
  simp [apolarityPairing_def]

end ApolarityPairing

section ApolarityReductions

variable {K : Type*} [Field K] [CharZero K]

private lemma choose_sub_mul_eq (m k : ℕ) (hk : k ≤ m) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have h1 := Nat.add_one_mul_choose_eq m (m - k)
  have hsub : m - k + 1 = m + 1 - k := by omega
  rw [hsub, Nat.choose_symm hk, Nat.choose_symm (by omega : k ≤ m + 1)] at h1
  linarith

/-- **Polar-derivative apolarity reduction**: for `1 ≤ n` and any polynomial `q : K[X]` whose
coefficients vanish above degree `n - 1`, multiplying `q` by `X - C ζ` transfers to taking the
order-`n` Laguerre polar derivative of `p` at pole `ζ`, scaled by `(n : K)⁻¹`. -/
theorem apolarityPairing_mul_X_sub_C {n : ℕ} (hn : 1 ≤ n) (p q : K[X]) (ζ : K)
    (hq : ∀ j > n - 1, q.coeff j = 0) :
    apolarityPairing n p ((X - C ζ) * q) =
      (n : K)⁻¹ * apolarityPairing (n - 1) (polarDeriv n ζ p) q := by
  cases n with
  | zero => omega
  | succ m =>
    have hq' : ∀ j > m, q.coeff j = 0 := fun j hj ↦ hq j (by omega)
    rw [show m + 1 - 1 = m by omega]
    rw [apolarityPairing_def, apolarityPairing_def, Finset.mul_sum]
    have hcoeff : ∀ k ∈ Finset.range (m + 2),
        (-1 : K) ^ k / ((m + 1).choose k : K) * p.coeff k * ((X - C ζ) * q).coeff (m + 1 - k) =
          (-1 : K) ^ k / ((m + 1).choose k : K) * p.coeff k * (X * q).coeff (m + 1 - k) -
            (-1 : K) ^ k / ((m + 1).choose k : K) * p.coeff k * (ζ * q.coeff (m + 1 - k)) := by
      intro k _
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_sub_distrib]
    have hS1 :
        ∑ k ∈ Finset.range (m + 2),
          (-1 : K) ^ k / ((m + 1).choose k : K) * p.coeff k * (X * q).coeff (m + 1 - k) =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ k / ((m + 1).choose k : K) * p.coeff k * q.coeff (m - k) := by
      rw [Finset.sum_range_succ, Nat.sub_self, coeff_X_mul_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hidx : m + 1 - k = (m - k) + 1 := by omega
      rw [hidx, coeff_X_mul]
    have hS2 :
        ∑ k ∈ Finset.range (m + 2),
          (-1 : K) ^ k / ((m + 1).choose k : K) * p.coeff k * (ζ * q.coeff (m + 1 - k)) =
        -∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ k / ((m + 1).choose (k + 1) : K) *
            p.coeff (k + 1) * (ζ * q.coeff (m - k)) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, hq' (m + 1) (by omega), mul_zero, mul_zero,
        add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hidx : m + 1 - (k + 1) = m - k := by omega
      rw [hidx, pow_succ]
      ring
    rw [hS1, hS2, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_polarDeriv]
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcm_ne : (m.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hcm1_ne : ((m + 1).choose k : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ m + 1)).ne'
    have hcm1s_ne : ((m + 1).choose (k + 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k + 1 ≤ m + 1)).ne'
    have hrel1 : ((m + 1 - k : ℕ) : K) * ((m + 1).choose k : K) =
        ((m + 1 : ℕ) : K) * (m.choose k : K) := by
      exact_mod_cast choose_sub_mul_eq m k hkm
    have hrel2 : ((k + 1 : ℕ) : K) * ((m + 1).choose (k + 1) : K) =
        ((m + 1 : ℕ) : K) * (m.choose k : K) := by
      have hnat : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
        rw [mul_comm, ← Nat.add_one_mul_choose_eq m k]
      exact_mod_cast hnat
    have hsub_cast : (((m + 1 : ℕ) : ℤ) - (k : ℤ) : K) = ((m + 1 - k : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : k ≤ m + 1)]
      push_cast
      ring
    rw [hsub_cast]
    have hdiv1 : ((m + 1 - k : ℕ) : K) / (((m + 1 : ℕ) : K) * (m.choose k : K)) =
        1 / ((m + 1).choose k : K) := by
      rw [div_eq_div_iff (mul_ne_zero hm1_ne hcm_ne) hcm1_ne, one_mul, hrel1]
    have hdiv2 : ((k + 1 : ℕ) : K) / (((m + 1 : ℕ) : K) * (m.choose k : K)) =
        1 / ((m + 1).choose (k + 1) : K) := by
      rw [div_eq_div_iff (mul_ne_zero hm1_ne hcm_ne) hcm1s_ne, one_mul, hrel2]
    calc
      (-1 : K) ^ k / ((m + 1).choose k : K) * p.coeff k * q.coeff (m - k) +
          (-1 : K) ^ k / ((m + 1).choose (k + 1) : K) * p.coeff (k + 1) * (ζ * q.coeff (m - k))
        = (-1 : K) ^ k * q.coeff (m - k) *
            (1 / ((m + 1).choose k : K) * p.coeff k +
              1 / ((m + 1).choose (k + 1) : K) * (ζ * p.coeff (k + 1))) := by ring
      _ = (-1 : K) ^ k * q.coeff (m - k) *
            (((m + 1 - k : ℕ) : K) / (((m + 1 : ℕ) : K) * (m.choose k : K)) * p.coeff k +
              ((k + 1 : ℕ) : K) / (((m + 1 : ℕ) : K) * (m.choose k : K)) *
                (ζ * p.coeff (k + 1))) := by rw [← hdiv1, ← hdiv2]
      _ = ((m + 1 : ℕ) : K)⁻¹ * ((-1 : K) ^ k / (m.choose k : K) *
            (((m + 1 - k : ℕ) : K) * p.coeff k + ((k + 1 : ℕ) : K) * ζ * p.coeff (k + 1)) *
            q.coeff (m - k)) := by ring

/-- **Derivative apolarity reduction**: for `1 ≤ n`, if every coefficient of `q : K[X]` above
degree `n - 1` vanishes, then the degree-`n` apolarity pairing reduces to the degree-`(n - 1)`
pairing with `p.derivative`, scaled by `-(n : K)⁻¹`. -/
theorem apolarityPairing_of_coeff_zero_top {n : ℕ} (hn : 1 ≤ n) (p q : K[X])
    (hq : ∀ j > n - 1, q.coeff j = 0) :
    apolarityPairing n p q = -(n : K)⁻¹ * apolarityPairing (n - 1) p.derivative q := by
  cases n with
  | zero => omega
  | succ m =>
    have hq' : ∀ j > m, q.coeff j = 0 := fun j hj ↦ hq j (by omega)
    rw [show m + 1 - 1 = m by omega]
    rw [apolarityPairing_def, apolarityPairing_def, Finset.mul_sum, Finset.sum_range_succ',
      Nat.sub_zero, hq' (m + 1) (by omega), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx : m + 1 - (k + 1) = m - k := by omega
    have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hcm_ne : (m.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hcm1s_ne : ((m + 1).choose (k + 1) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k + 1 ≤ m + 1)).ne'
    have hrel2 : ((k + 1 : ℕ) : K) * ((m + 1).choose (k + 1) : K) =
        ((m + 1 : ℕ) : K) * (m.choose k : K) := by
      have hnat : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
        rw [mul_comm, ← Nat.add_one_mul_choose_eq m k]
      exact_mod_cast hnat
    have hdiv2 : ((k + 1 : ℕ) : K) / (((m + 1 : ℕ) : K) * (m.choose k : K)) =
        1 / ((m + 1).choose (k + 1) : K) := by
      rw [div_eq_div_iff (mul_ne_zero hm1_ne hcm_ne) hcm1s_ne, one_mul, hrel2]
    rw [hidx, coeff_derivative, pow_succ]
    have hcastk : ((k : K) + 1) = ((k + 1 : ℕ) : K) := by push_cast; rfl
    rw [hcastk]
    calc
      (-1 : K) ^ k * (-1) / ((m + 1).choose (k + 1) : K) * p.coeff (k + 1) * q.coeff (m - k)
        = -((-1 : K) ^ k * p.coeff (k + 1) * q.coeff (m - k) *
            (1 / ((m + 1).choose (k + 1) : K))) := by ring
      _ = -((-1 : K) ^ k * p.coeff (k + 1) * q.coeff (m - k) *
            (((k + 1 : ℕ) : K) / (((m + 1 : ℕ) : K) * (m.choose k : K)))) := by
          rw [← hdiv2]
      _ = -((m + 1 : ℕ) : K)⁻¹ * ((-1 : K) ^ k / (m.choose k : K) *
            (p.coeff (k + 1) * ((k + 1 : ℕ) : K)) * q.coeff (m - k)) := by ring

/-- **Iterated derivative apolarity reduction**: for `m ≤ n`, if every coefficient of `q : K[X]`
above degree `n - m` vanishes, then `apolarityPairing n p q` equals
`(-1) ^ m * ((n - m)! / n!) * apolarityPairing (n - m) (derivative^[m] p) q`. -/
theorem apolarityPairing_of_coeff_zero_iter {n m : ℕ} (hm : m ≤ n) (p q : K[X])
    (hq : ∀ j > n - m, q.coeff j = 0) :
    apolarityPairing n p q =
      (-1 : K) ^ m * ((n - m).factorial : K) / (n.factorial : K) *
        apolarityPairing (n - m) (derivative^[m] p) q := by
  induction m generalizing n p with
  | zero =>
    have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hfac]
  | succ m ih =>
    have hn1 : 1 ≤ n := by omega
    have htop : ∀ j > n - 1, q.coeff j = 0 := fun j hj ↦ hq j (by omega)
    rw [apolarityPairing_of_coeff_zero_top hn1 p q htop]
    have hsub : n - 1 - m = n - (m + 1) := by omega
    have hih := ih (n := n - 1) (by omega) p.derivative (fun j hj ↦ hq j (by omega))
    rw [hsub] at hih
    rw [hih, Function.iterate_succ_apply]
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_pred : (n : K) * ((n - 1).factorial : K) = (n.factorial : K) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : n ≠ 0)
    have hpred_ne : ((n - 1).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    rw [pow_succ, ← hfac_pred]
    field_simp [hn_ne, hpred_ne]

end ApolarityReductions

section GraceClosedDisk

private lemma norm_mean_sub_le_of_forall {m : Multiset ℂ} (hm : 1 ≤ m.card) (c : ℂ) {R : ℝ}
    (h : ∀ v ∈ m, ‖v - c‖ ≤ R) :
    ‖((m.card : ℂ))⁻¹ * m.sum - c‖ ≤ R := by
  have hcard_pos : (0 : ℝ) < m.card := by exact_mod_cast (show 0 < m.card by omega)
  have hcard_ne : (m.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrewrite : ((m.card : ℂ))⁻¹ * m.sum - c =
      ((m.card : ℂ))⁻¹ * (m.map fun v ↦ v - c).sum := by
    rw [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
      nsmul_eq_mul]
    field_simp [hcard_ne]
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hcard_pos]
  calc
    ‖(m.map fun v ↦ v - c).sum‖
        ≤ ((m.map fun v ↦ v - c).map fun w ↦ ‖w‖).sum := norm_multiset_sum_le _
    _ = (m.map fun v ↦ ‖v - c‖).sum := by rw [Multiset.map_map]; rfl
    _ ≤ (m.map fun _ ↦ R).sum := Multiset.sum_map_le_sum_map _ _ h
    _ = m.card * R := by rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]

private lemma coeff_polarDeriv_sub_one_ne_zero {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hpdeg : p.natDegree = n) {c ζ : ℂ} {R : ℝ}
    (hroots : ∀ z ∈ p.rootSet ℂ, z ∈ Metric.closedBall c R)
    (hζ : ζ ∉ Metric.closedBall c R) :
    (polarDeriv n ζ p).coeff (n - 1) ≠ 0 := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hpdeg
    omega
  intro hzero
  rw [coeff_polarDeriv, Nat.sub_add_cancel hn] at hzero
  have hsub_one : ((n : ℤ) - ((n - 1 : ℕ) : ℤ) : ℂ) = 1 := by
    have h1 : (n : ℤ) - ((n - 1 : ℕ) : ℤ) = 1 := by omega
    exact_mod_cast h1
  rw [hsub_one, one_mul] at hzero
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hnext : p.coeff (n - 1) = -p.coeff n * p.roots.sum := by
    have h1 := hsplit.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    rw [nextCoeff_of_natDegree_pos (by omega), leadingCoeff, hpdeg] at h1
    exact h1
  have hlead_ne : p.coeff n ≠ 0 := by
    rw [← hpdeg, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hp0
  have hfac : p.coeff n * ((n : ℂ) * ζ - p.roots.sum) = 0 := by
    rw [hnext] at hzero
    linear_combination hzero
  have hsum_eq : (n : ℂ) * ζ = p.roots.sum :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hlead_ne)
  have hcard : p.roots.card = n := by
    rw [← hsplit.natDegree_eq_card_roots, hpdeg]
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_eq : ζ = ((p.roots.card : ℂ))⁻¹ * p.roots.sum := by
    rw [hcard, ← hsum_eq, inv_mul_cancel_left₀ hnc]
  have hmem : ζ ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, hζ_eq]
    refine norm_mean_sub_le_of_forall (by omega) c fun r hr ↦ ?_
    have hr_set : r ∈ p.rootSet ℂ :=
      (mem_rootSet_of_ne hp0).mpr (by simpa using (mem_roots hp0).mp hr)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hroots r hr_set
  exact hζ hmem

/-- **Centroid degree preservation for polar derivatives**: if `p : ℂ[X]` has degree `n ≥ 1`, all
roots of `p` lie in `Metric.closedBall c R`, and `ζ ∉ Metric.closedBall c R`, then
`(polarDeriv n ζ p).natDegree = n - 1`. -/
theorem natDegree_polarDeriv_eq_sub_one {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hpdeg : p.natDegree = n) {c ζ : ℂ} {R : ℝ}
    (hroots : ∀ z ∈ p.rootSet ℂ, z ∈ Metric.closedBall c R)
    (hζ : ζ ∉ Metric.closedBall c R) :
    (polarDeriv n ζ p).natDegree = n - 1 := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hpdeg
    omega
  have hle : (polarDeriv n ζ p).natDegree ≤ n - 1 := by
    refine natDegree_le_of_degree_le (degree_polarDeriv_le hn ζ ?_)
    rw [degree_eq_natDegree hp0, hpdeg]
  have hge : n - 1 ≤ (polarDeriv n ζ p).natDegree :=
    le_natDegree_of_ne_zero (coeff_polarDeriv_sub_one_ne_zero hn hpdeg hroots hζ)
  omega

/-- Iterated Gauss–Lucas root containment on closed disks: if all complex roots of `p : ℂ[X]` lie
in `Metric.closedBall c R`, then for every `k : ℕ` all complex roots of `derivative^[k] p` also
lie in `Metric.closedBall c R`. -/
theorem rootSet_iterate_derivative_subset_closedBall (p : ℂ[X]) (c : ℂ) (R : ℝ)
    (hroots : ∀ z ∈ p.rootSet ℂ, z ∈ Metric.closedBall c R) (k : ℕ) :
    ∀ z ∈ (derivative^[k] p).rootSet ℂ, z ∈ Metric.closedBall c R := by
  induction k with
  | zero => simpa using hroots
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply'] at hz
    set f : ℂ[X] := derivative^[k] p
    by_cases hdeg : 0 < f.degree
    · have hconv : convexHull ℝ (f.rootSet ℂ) ⊆ Metric.closedBall c R :=
        convexHull_min (fun w hw ↦ ih w hw) (convex_closedBall c R)
      exact hconv (rootSet_derivative_subset_convexHull_rootSet hdeg hz)
    · have hndeg : f.natDegree = 0 := by
        by_contra hne
        exact hdeg (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hne))
      have hf' : f.derivative = 0 := derivative_eq_zero.mpr hndeg
      rw [hf', rootSet_zero] at hz
      exact False.elim (Set.notMem_empty z hz)

private lemma iterate_derivative_ne_zero_and_natDegree {K : Type*} [Field K] [CharZero K]
    {p : K[X]} (hp : p ≠ 0) {k : ℕ} (hk : k ≤ p.natDegree) :
    derivative^[k] p ≠ 0 ∧ (derivative^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => simp [hp]
  | succ k ih =>
    obtain ⟨hf0, hfdeg⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set f : K[X] := derivative^[k] p
    have hfpos : 1 ≤ f.natDegree := by omega
    have hcoeff : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
      rw [coeff_derivative, Nat.sub_add_cancel hfpos]
      have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by
        exact_mod_cast Nat.sub_add_cancel hfpos
      rw [hcast]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf0) (Nat.cast_ne_zero.mpr (by omega))
    have hne : f.derivative ≠ 0 := fun h ↦ hcoeff (by simp [h])
    have hle : f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
    have hge : f.natDegree - 1 ≤ f.derivative.natDegree := le_natDegree_of_ne_zero hcoeff
    exact ⟨hne, by omega⟩

/-- **Grace's Apolarity Theorem on Closed Disks (Equal Degrees)**: if `p, q : ℂ[X]` are nonzero
polynomials of common degree `n`, all complex roots of `p` lie in `Metric.closedBall c R`
(`0 ≤ R`), and `apolarityPairing n p q = 0`, then `q` has a complex root in
`Metric.closedBall c R`. -/
theorem exists_isRoot_mem_closedBall_of_apolarityPairing_eq_zero
    {n : ℕ} {p q : ℂ[X]} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hp : p ≠ 0) (hpdeg : p.natDegree = n)
    (hq : q ≠ 0) (hqdeg : q.natDegree = n)
    (hroots : ∀ z ∈ p.rootSet ℂ, z ∈ Metric.closedBall c R)
    (hap : apolarityPairing n p q = 0) :
    ∃ w : ℂ, q.IsRoot w ∧ w ∈ Metric.closedBall c R := by
  induction n generalizing p q with
  | zero =>
    rw [apolarityPairing_zero_degree] at hap
    have hp0 : p.coeff 0 ≠ 0 := by
      rw [← hpdeg, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hp
    have hq0 : q.coeff 0 ≠ 0 := by
      rw [← hqdeg, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hq
    exact False.elim (mul_ne_zero hp0 hq0 hap)
  | succ n ih =>
    by_contra hno
    push Not at hno
    have hq_deg_pos : 0 < q.degree :=
      natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨ζ, hqζ⟩ := IsAlgClosed.exists_root q (ne_of_gt hq_deg_pos)
    have hζ_out : ζ ∉ Metric.closedBall c R := hno ζ hqζ
    have hζ_gt : R < ‖ζ - c‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hζ_out
    obtain ⟨q₁, rfl⟩ := dvd_iff_isRoot.mpr hqζ
    have hq₁_ne : q₁ ≠ 0 := right_ne_zero_of_mul hq
    have hq₁_deg : q₁.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero ζ) hq₁_ne, natDegree_X_sub_C] at hqdeg
      omega
    have hq₁_top : ∀ j > n, q₁.coeff j = 0 := fun j hj ↦
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hap' := apolarityPairing_mul_X_sub_C (by omega : 1 ≤ n + 1) p q₁ ζ
      (by simpa using hq₁_top)
    rw [hap] at hap'
    simp only [Nat.add_sub_cancel] at hap'
    have hinv_ne : ((n + 1 : ℕ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hap₁ : apolarityPairing n (polarDeriv (n + 1) ζ p) q₁ = 0 :=
      (mul_eq_zero.mp hap'.symm).resolve_left hinv_ne
    have hp₁_coeff : (polarDeriv (n + 1) ζ p).coeff n ≠ 0 :=
      coeff_polarDeriv_sub_one_ne_zero (by omega) hpdeg hroots hζ_out
    have hp₁_ne : polarDeriv (n + 1) ζ p ≠ 0 := fun h ↦ hp₁_coeff (by simp [h])
    have hp₁_deg : (polarDeriv (n + 1) ζ p).natDegree = n := by
      simpa using natDegree_polarDeriv_eq_sub_one (by omega) hpdeg hroots hζ_out
    have hp₁_roots : ∀ z ∈ (polarDeriv (n + 1) ζ p).rootSet ℂ, z ∈ Metric.closedBall c R := by
      intro z hz
      rw [← hpdeg] at hz
      exact rootSet_polarDeriv_subset_closedBall hp (by omega) hR (fun r hr ↦ hroots r hr)
        hζ_gt hz
    obtain ⟨w, hq₁w, hw_mem⟩ := ih hp₁_ne hp₁_deg hq₁_ne hq₁_deg hp₁_roots hap₁
    have hqw : ((X - C ζ) * q₁).IsRoot w := by
      rw [IsRoot.def, eval_mul, hq₁w.eq_zero, mul_zero]
    exact hno w hqw hw_mem

/-- **Generalized Grace's Apolarity Theorem on Closed Disks**: if `p, q : ℂ[X]` are nonzero
polynomials with `p.natDegree = n`, `q.natDegree ≤ n`, all complex roots of `p` lie in
`Metric.closedBall c R` (`0 ≤ R`), and `apolarityPairing n p q = 0`, then `q` has a complex root
in `Metric.closedBall c R`. -/
theorem exists_isRoot_mem_closedBall_of_apolarityPairing_eq_zero_of_le
    {n : ℕ} {p q : ℂ[X]} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hp : p ≠ 0) (hpdeg : p.natDegree = n)
    (hq : q ≠ 0) (hqdeg : q.natDegree ≤ n)
    (hroots : ∀ z ∈ p.rootSet ℂ, z ∈ Metric.closedBall c R)
    (hap : apolarityPairing n p q = 0) :
    ∃ w : ℂ, q.IsRoot w ∧ w ∈ Metric.closedBall c R := by
  set m : ℕ := n - q.natDegree
  have hm_le : m ≤ n := Nat.sub_le n q.natDegree
  have hnm : n - m = q.natDegree := Nat.sub_sub_self hqdeg
  have hq_top : ∀ j > n - m, q.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hred := apolarityPairing_of_coeff_zero_iter hm_le p q hq_top
  rw [hap] at hred
  have hscale_ne : (-1 : ℂ) ^ m * ((n - m).factorial : ℂ) / (n.factorial : ℂ) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) ?_) ?_
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hap_m : apolarityPairing (n - m) (derivative^[m] p) q = 0 :=
    (mul_eq_zero.mp hred.symm).resolve_left hscale_ne
  obtain ⟨hpm_ne, hpm_deg⟩ :=
    iterate_derivative_ne_zero_and_natDegree hp (by omega : m ≤ p.natDegree)
  rw [hpdeg] at hpm_deg
  have hpm_roots := rootSet_iterate_derivative_subset_closedBall p c R hroots m
  exact exists_isRoot_mem_closedBall_of_apolarityPairing_eq_zero hR
    hpm_ne hpm_deg hq hnm.symm hpm_roots hap_m

end GraceClosedDisk

section SzegoComposition

variable {K : Type*} [Field K]

/-- The degree-`n` **Szegő (binomial) composition** of two polynomials `p, q : K[X]` over a field
`K`, defined as `∑ k ∈ Finset.range (n + 1), C (p.coeff k * q.coeff k / (n.choose k)) * X ^ k`.
When `p = ∑ k, C (a k * n.choose k) * X ^ k` and `q = ∑ k, C (b k * n.choose k) * X ^ k`, this
yields `∑ k, C (a k * b k * n.choose k) * X ^ k`. -/
noncomputable def szegoComposition (n : ℕ) (p q : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (p.coeff k * q.coeff k / (n.choose k : K)) * X ^ k

/-- Unfolding formula for `Polynomial.szegoComposition`. -/
theorem szegoComposition_def (n : ℕ) (p q : K[X]) :
    szegoComposition n p q =
      ∑ k ∈ Finset.range (n + 1),
        C (p.coeff k * q.coeff k / (n.choose k : K)) * X ^ k := by
  rfl

private lemma coeff_sum_range_C_mul_X_pow (n : ℕ) (f : ℕ → K) (j : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (f k) * X ^ k).coeff j =
      if j ≤ n then f j else 0 := by
  have hsum : (∑ k ∈ Finset.range (n + 1), C (f k) * X ^ k).coeff j =
      ∑ k ∈ Finset.range (n + 1), (C (f k) * X ^ k).coeff j := by
    simpa only [lcoeff_apply] using map_sum (lcoeff K j)
      (fun k ↦ C (f k) * X ^ k) (Finset.range (n + 1))
  rw [hsum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- Coefficient formula for `Polynomial.szegoComposition`. -/
@[simp, grind =]
theorem coeff_szegoComposition (n : ℕ) (p q : K[X]) (k : ℕ) :
    (szegoComposition n p q).coeff k =
      if k ≤ n then p.coeff k * q.coeff k / (n.choose k : K) else 0 := by
  rw [szegoComposition_def]
  exact coeff_sum_range_C_mul_X_pow n (fun j ↦ p.coeff j * q.coeff j / (n.choose j : K)) k

/-- The Szegő composition vanishes when the left polynomial is zero. -/
@[simp, grind =]
theorem szegoComposition_zero_left (n : ℕ) (q : K[X]) :
    szegoComposition n (0 : K[X]) q = 0 := by
  ext k
  simp

/-- The Szegő composition vanishes when the right polynomial is zero. -/
@[simp, grind =]
theorem szegoComposition_zero_right (n : ℕ) (p : K[X]) :
    szegoComposition n p (0 : K[X]) = 0 := by
  ext k
  simp

/-- Commutativity of `Polynomial.szegoComposition`. -/
theorem szegoComposition_comm (n : ℕ) (p q : K[X]) :
    szegoComposition n p q = szegoComposition n q p := by
  ext k
  simp only [coeff_szegoComposition, mul_comm]

/-- Degree bound for `Polynomial.szegoComposition`. -/
theorem natDegree_szegoComposition_le (n : ℕ) (p q : K[X]) :
    (szegoComposition n p q).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_szegoComposition]
  split_ifs <;> [omega; rfl]

/-- Pointwise evaluation formula for `Polynomial.szegoComposition`. -/
theorem eval_szegoComposition (n : ℕ) (p q : K[X]) (z : K) :
    (szegoComposition n p q).eval z =
      ∑ k ∈ Finset.range (n + 1),
        p.coeff k * q.coeff k / (n.choose k : K) * z ^ k := by
  rw [szegoComposition_def]
  have hev : (∑ k ∈ Finset.range (n + 1),
      C (p.coeff k * q.coeff k / (n.choose k : K)) * X ^ k).eval z =
      ∑ k ∈ Finset.range (n + 1),
        (C (p.coeff k * q.coeff k / (n.choose k : K)) * X ^ k).eval z := by
    simpa only [coe_evalRingHom] using map_sum (evalRingHom z)
      (fun k ↦ C (p.coeff k * q.coeff k / (n.choose k : K)) * X ^ k) (Finset.range (n + 1))
  rw [hev]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [eval_mul, eval_C, eval_pow, eval_X]

/-- Explicit binomial-form formula for `Polynomial.szegoComposition` over a characteristic-zero
field `K`. -/
theorem szegoComposition_of_binomial_sum [CharZero K] (n : ℕ) (a b : ℕ → K) :
    szegoComposition n
      (∑ k ∈ Finset.range (n + 1), C (a k * (n.choose k : K)) * X ^ k)
      (∑ k ∈ Finset.range (n + 1), C (b k * (n.choose k : K)) * X ^ k) =
      ∑ k ∈ Finset.range (n + 1), C (a k * b k * (n.choose k : K)) * X ^ k := by
  ext j
  rw [coeff_szegoComposition, coeff_sum_range_C_mul_X_pow, coeff_sum_range_C_mul_X_pow,
    coeff_sum_range_C_mul_X_pow]
  split_ifs with hj
  · have hch : (n.choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
    field_simp [hch]
  · rfl

end SzegoComposition

section SzegoTheorem

/-- **Szegő's Composition Theorem on Closed Disks**: let `p, q : ℂ[X]` be nonzero polynomials of
common degree `n` such that all complex roots of `p` lie in `Metric.closedBall c R` (`0 ≤ R`).
Then every complex root `z` of `szegoComposition n p q` has the form `z = -lam * γ` for some
root `lam` of `q` and some `γ ∈ Metric.closedBall c R`. -/
theorem exists_isRoot_eq_neg_mul_of_isRoot_szegoComposition
    {n : ℕ} {p q : ℂ[X]} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hp : p ≠ 0) (hpdeg : p.natDegree = n)
    (hq : q ≠ 0) (hqdeg : q.natDegree = n)
    (hroots : ∀ w ∈ p.rootSet ℂ, w ∈ Metric.closedBall c R)
    {z : ℂ} (hz : (szegoComposition n p q).IsRoot z) :
    ∃ lam γ : ℂ, q.IsRoot lam ∧ γ ∈ Metric.closedBall c R ∧ z = -lam * γ := by
  by_cases hz0 : z = 0
  · subst hz0
    have hev0 : p.coeff 0 * q.coeff 0 = 0 := by
      have h1 : (szegoComposition n p q).coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero]
        exact hz.eq_zero
      simpa using h1
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hp0 : p.coeff 0 ≠ 0 := by
        rw [← hn0, ← hpdeg, ← leadingCoeff]
        exact leadingCoeff_ne_zero.mpr hp
      have hq0 : q.coeff 0 ≠ 0 := by
        rw [← hn0, ← hqdeg, ← leadingCoeff]
        exact leadingCoeff_ne_zero.mpr hq
      exact mul_ne_zero hp0 hq0 hev0
    rcases mul_eq_zero.mp hev0 with hp0 | hq0
    · have h0_mem : (0 : ℂ) ∈ Metric.closedBall c R := by
        apply hroots 0
        rw [mem_rootSet_of_ne hp]
        simpa [← coeff_zero_eq_eval_zero] using hp0
      obtain ⟨lam, hqlam⟩ :=
        IsAlgClosed.exists_root q (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
      exact ⟨lam, 0, hqlam, h0_mem, by ring⟩
    · have hq0_root : q.IsRoot 0 := by
        rw [IsRoot.def, ← coeff_zero_eq_eval_zero]
        exact hq0
      obtain ⟨γ, hpγ⟩ :=
        IsAlgClosed.exists_root p (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
      have hγ_mem : γ ∈ Metric.closedBall c R := by
        apply hroots γ
        rw [mem_rootSet_of_ne hp]
        simpa using hpγ.eq_zero
      exact ⟨0, γ, hq0_root, hγ_mem, by ring⟩
  · set r : ℂ[X] :=
      ∑ k ∈ Finset.range (n + 1), C (q.coeff k * (-z) ^ k) * X ^ (n - k)
    have hr_coeff : ∀ j : ℕ, r.coeff j =
        if j ≤ n then q.coeff (n - j) * (-z) ^ (n - j) else 0 := by
      intro j
      have hsum : r.coeff j =
          ∑ k ∈ Finset.range (n + 1), (C (q.coeff k * (-z) ^ k) * X ^ (n - k)).coeff j := by
        simpa only [lcoeff_apply] using map_sum (lcoeff ℂ j)
          (fun k ↦ C (q.coeff k * (-z) ^ k) * X ^ (n - k)) (Finset.range (n + 1))
      rw [hsum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs with hj
      · rw [Finset.sum_eq_single (n - j)]
        · have hsub : n - (n - j) = j := Nat.sub_sub_self hj
          simp [hsub]
        · intro k hk hne
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          split_ifs <;> [omega; rfl]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        split_ifs <;> [omega; rfl]
    have hr0_coeff : r.coeff 0 ≠ 0 := by
      have h0 : r.coeff 0 = q.coeff n * (-z) ^ n := by
        rw [hr_coeff 0]
        simp
      rw [h0]
      have hqn : q.coeff n ≠ 0 := by
        rw [← hqdeg, ← leadingCoeff]
        exact leadingCoeff_ne_zero.mpr hq
      exact mul_ne_zero hqn (pow_ne_zero n (neg_ne_zero.mpr hz0))
    have hr_ne : r ≠ 0 := fun h ↦ hr0_coeff (by rw [h, coeff_zero])
    have hr_deg : r.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [hr_coeff j]
      split_ifs <;> [omega; rfl]
    have hap_eq : apolarityPairing n p r = (szegoComposition n p q).eval z := by
      rw [apolarityPairing_def, eval_szegoComposition]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hrk : r.coeff (n - k) = q.coeff k * (-z) ^ k := by
        rw [hr_coeff (n - k)]
        split_ifs with hle
        · rw [Nat.sub_sub_self hkn]
        · omega
      rw [hrk]
      have hneg : (-z) ^ k = (-1 : ℂ) ^ k * z ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hneg]
      calc
        (-1 : ℂ) ^ k / (n.choose k : ℂ) * p.coeff k * (q.coeff k * ((-1 : ℂ) ^ k * z ^ k))
          = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (p.coeff k * q.coeff k / (n.choose k : ℂ) * z ^ k) := by
              ring
        _ = p.coeff k * q.coeff k / (n.choose k : ℂ) * z ^ k := by rw [hsq, one_mul]
    have hap0 : apolarityPairing n p r = 0 := by
      rw [hap_eq]
      exact hz.eq_zero
    obtain ⟨γ, hrγ, hγ_mem⟩ :=
      exists_isRoot_mem_closedBall_of_apolarityPairing_eq_zero_of_le
        hR hp hpdeg hr_ne hr_deg hroots hap0
    have hγ_ne : γ ≠ 0 := by
      rintro rfl
      have h0 : r.coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero]
        exact hrγ.eq_zero
      exact hr0_coeff h0
    have hrev : r.eval γ = γ ^ n * q.eval (-z / γ) := by
      have hev : r.eval γ =
          ∑ k ∈ Finset.range (n + 1), (C (q.coeff k * (-z) ^ k) * X ^ (n - k)).eval γ := by
        simpa only [coe_evalRingHom] using map_sum (evalRingHom γ)
          (fun k ↦ C (q.coeff k * (-z) ^ k) * X ^ (n - k)) (Finset.range (n + 1))
      rw [hev, eval_eq_sum_range, hqdeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [div_pow]
      have hpow : γ ^ n = γ ^ (n - k) * γ ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      have hγk : γ ^ k ≠ 0 := pow_ne_zero k hγ_ne
      rw [hpow]
      field_simp [hγk]
    have hq_root : q.IsRoot (-z / γ) := by
      rw [IsRoot.def]
      have h0 : γ ^ n * q.eval (-z / γ) = 0 := by
        rw [← hrev]
        exact hrγ.eq_zero
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hγ_ne)
    refine ⟨-z / γ, γ, hq_root, hγ_mem, ?_⟩
    field_simp [hγ_ne]

/-- **Szegő's Composition Theorem (Binomial-Sum Form)**: if `a, b : ℕ → ℂ` satisfy `a n ≠ 0` and
`b n ≠ 0`, all complex roots of `∑ k ∈ range (n + 1), C (a k * n.choose k) * X ^ k` lie in
`Metric.closedBall c R` (`0 ≤ R`), and `z` is a root of
`∑ k ∈ range (n + 1), C (a k * b k * n.choose k) * X ^ k`, then `z = -lam * γ` for some root `lam`
of `∑ k ∈ range (n + 1), C (b k * n.choose k) * X ^ k` and some `γ ∈ Metric.closedBall c R`. -/
theorem exists_isRoot_eq_neg_mul_of_binomial_szegoComposition
    {n : ℕ} {a b : ℕ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha : a n ≠ 0) (hb : b n ≠ 0)
    (hroots : ∀ w ∈ (∑ k ∈ Finset.range (n + 1),
      C (a k * (n.choose k : ℂ)) * X ^ k).rootSet ℂ, w ∈ Metric.closedBall c R)
    {z : ℂ}
    (hz : (∑ k ∈ Finset.range (n + 1),
      C (a k * b k * (n.choose k : ℂ)) * X ^ k).IsRoot z) :
    ∃ lam γ : ℂ,
      (∑ k ∈ Finset.range (n + 1), C (b k * (n.choose k : ℂ)) * X ^ k).IsRoot lam ∧
        γ ∈ Metric.closedBall c R ∧ z = -lam * γ := by
  have hdeg_aux : ∀ (f : ℕ → ℂ), f n ≠ 0 →
      (∑ k ∈ Finset.range (n + 1), C (f k * (n.choose k : ℂ)) * X ^ k) ≠ 0 ∧
        (∑ k ∈ Finset.range (n + 1), C (f k * (n.choose k : ℂ)) * X ^ k).natDegree = n := by
    intro f hf
    have hcn : (∑ k ∈ Finset.range (n + 1), C (f k * (n.choose k : ℂ)) * X ^ k).coeff n ≠ 0 := by
      rw [coeff_sum_range_C_mul_X_pow]
      simp [hf]
    refine ⟨fun h0 ↦ hcn (by rw [h0, coeff_zero]), le_antisymm ?_ (le_natDegree_of_ne_zero hcn)⟩
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [coeff_sum_range_C_mul_X_pow]
    split_ifs <;> [omega; rfl]
  obtain ⟨hp_ne, hp_deg⟩ := hdeg_aux a ha
  obtain ⟨hq_ne, hq_deg⟩ := hdeg_aux b hb
  rw [← szegoComposition_of_binomial_sum] at hz
  exact exists_isRoot_eq_neg_mul_of_isRoot_szegoComposition hR hp_ne hp_deg hq_ne hq_deg hroots hz

end SzegoTheorem

section WitnessesAndSharpness

/-- Concrete inhabitation witness for Grace's apolarity theorem on a degenerate closed disk:
`p = (X - 1) ^ 2` and `q = X ^ 2 - 1` are apolar of degree `2`, every root of `p` lies in
`Metric.closedBall (1 : ℂ) 0`, and `q` has root `1 ∈ Metric.closedBall 1 0` while its other root
`-1` lies outside `Metric.closedBall 1 0`. -/
theorem grace_witness_quadratic :
    let p : ℂ[X] := (X - 1) ^ 2
    let q : ℂ[X] := X ^ 2 - 1
    p ≠ 0 ∧ p.natDegree = 2 ∧ q ≠ 0 ∧ q.natDegree = 2 ∧
      (∀ z ∈ p.rootSet ℂ, z ∈ Metric.closedBall (1 : ℂ) 0) ∧
      apolarityPairing 2 p q = 0 ∧
      (q.IsRoot 1 ∧ (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) 0) ∧
      (q.IsRoot (-1) ∧ (-1 : ℂ) ∉ Metric.closedBall (1 : ℂ) 0) := by
  intro p q
  have hp_eq : p = C 1 + C (-2) * X + C 1 * X ^ 2 := by
    simp only [p, map_one, map_neg, map_ofNat, one_mul]
    ring
  have hq_eq : q = C (-1) + C 1 * X ^ 2 := by
    simp only [q, map_one, map_neg, one_mul]
    ring
  have hp_ne : p ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero (1 : ℂ))
  have hp_deg : p.natDegree = 2 := by
    dsimp [p]
    rw [natDegree_pow, show (X - 1 : ℂ[X]) = X - C 1 by simp, natDegree_X_sub_C]
  have hq_coeff2 : q.coeff 2 = 1 := by
    rw [hq_eq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    norm_num
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq_coeff2
  have hq_deg : q.natDegree = 2 := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hq_coeff2]; norm_num))
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [hq_eq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    simp [show j ≠ 0 by omega, show j ≠ 2 by omega]
  have hroots : ∀ z ∈ p.rootSet ℂ, z ∈ Metric.closedBall (1 : ℂ) 0 := by
    intro z hz
    rw [mem_rootSet_of_ne hp_ne, coe_aeval_eq_eval] at hz
    have hz1 : z = 1 := by
      have : (z - 1) ^ 2 = 0 := by simpa [p] using hz
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    subst hz1
    simp
  have hap : apolarityPairing 2 p q = 0 := by
    rw [apolarityPairing_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hp0 : p.coeff 0 = 1 := by
      rw [hp_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hp2 : p.coeff 2 = 1 := by
      rw [hp_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hq0 : q.coeff 0 = -1 := by
      rw [hq_eq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
    have hq1 : q.coeff 1 = 0 := by
      rw [hq_eq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
      norm_num
    rw [hp0, hp2, hq0, hq1, hq_coeff2]
    norm_num
  have hq1 : q.IsRoot 1 := by simp [q, IsRoot.def]
  have hqm1 : q.IsRoot (-1) := by simp [q, IsRoot.def]
  have hm1_out : (-1 : ℂ) ∉ Metric.closedBall (1 : ℂ) 0 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    norm_num
  exact ⟨hp_ne, hp_deg, hq_ne, hq_deg, hroots, hap, ⟨hq1, by simp⟩, ⟨hqm1, hm1_out⟩⟩

/-- Sharpness of the minus sign in Szegő's composition theorem: for `n = 1`, `p = X - C 2`,
`q = X - C 3`, and `Metric.closedBall (2 : ℂ) (1 / 2)`, all roots of `p` lie in the disk and
`szegoComposition 1 p q = X + C 6` has root `-6`, which admits no representation `-6 = lam * γ`
without the minus sign (where `q.IsRoot lam` and `γ ∈ Metric.closedBall 2 (1 / 2)`). -/
theorem szegoComposition_sign_sharp :
    let p : ℂ[X] := X - C 2
    let q : ℂ[X] := X - C 3
    p ≠ 0 ∧ p.natDegree = 1 ∧ q ≠ 0 ∧ q.natDegree = 1 ∧
      (∀ w ∈ p.rootSet ℂ, w ∈ Metric.closedBall (2 : ℂ) (1 / 2)) ∧
      szegoComposition 1 p q = X + C 6 ∧
      (szegoComposition 1 p q).IsRoot (-6) ∧
      (¬ ∃ lam γ : ℂ, q.IsRoot lam ∧ γ ∈ Metric.closedBall (2 : ℂ) (1 / 2) ∧
        (-6 : ℂ) = lam * γ) := by
  intro p q
  have hp_ne : p ≠ 0 := X_sub_C_ne_zero 2
  have hp_deg : p.natDegree = 1 := natDegree_X_sub_C 2
  have hq_ne : q ≠ 0 := X_sub_C_ne_zero 3
  have hq_deg : q.natDegree = 1 := natDegree_X_sub_C 3
  have hroots : ∀ w ∈ p.rootSet ℂ, w ∈ Metric.closedBall (2 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_rootSet_of_ne hp_ne, coe_aeval_eq_eval] at hw
    have hw2 : w = 2 := sub_eq_zero.mp (by simpa [p] using hw)
    subst hw2
    rw [Metric.mem_closedBall, dist_self]
    norm_num
  have hcomp : szegoComposition 1 p q = X + C 6 := by
    ext k
    rw [coeff_szegoComposition, coeff_add, coeff_X, coeff_C]
    rcases k with _ | _ | k
    · simp [p, q]; norm_num
    · simp [p, q]
    · simp
  have hroot : (szegoComposition 1 p q).IsRoot (-6) := by
    rw [hcomp, IsRoot.def]
    simp
  have hno : ¬ ∃ lam γ : ℂ, q.IsRoot lam ∧ γ ∈ Metric.closedBall (2 : ℂ) (1 / 2) ∧
      (-6 : ℂ) = lam * γ := by
    rintro ⟨lam, γ, hqlam, hγ_mem, hmul⟩
    have hlam3 : lam = 3 := sub_eq_zero.mp (by simpa [q, IsRoot.def] using hqlam)
    have hγ2 : γ = -2 := by
      subst hlam3
      linear_combination -(1 / 3 : ℂ) * hmul
    subst hγ2
    rw [Metric.mem_closedBall, dist_eq_norm] at hγ_mem
    have hnorm : ‖(-2 : ℂ) - 2‖ = 4 := by
      rw [show (-2 : ℂ) - 2 = ((-4 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [hnorm] at hγ_mem
    norm_num at hγ_mem
  exact ⟨hp_ne, hp_deg, hq_ne, hq_deg, hroots, hcomp, hroot, hno⟩

end WitnessesAndSharpness

end Polynomial
