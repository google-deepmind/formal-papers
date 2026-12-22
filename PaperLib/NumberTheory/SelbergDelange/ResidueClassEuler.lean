module

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Euler Products and Analytic Cofactors for Primes in Residue Classes

Let $Q \ge 1$ be a modulus and $B \subseteq (\mathbb{Z}/Q\mathbb{Z})^\times$ a set of reduced
residue classes. This module develops the Dirichlet-series, Euler-product, character-orthogonality,
and analytic continuation theory for the set $\mathcal{P}(Q, B)$ of positive integers all of whose
prime factors reduce into $B$ modulo $Q$ (Landau 1908; Montgomery--Vaughan, *Multiplicative Number
Theory I*; Chang--Martin, *Int. J. Number Theory* 16 (2020), 1377--1405):

* **Residue-class smooth integers and Dirichlet series $F_B(s)$**:
  `DirichletCharacter.residuePrimeSet`, its complex and real indicators
  `DirichletCharacter.residuePrimeIndicator` and `DirichletCharacter.residuePrimeIndicatorReal`,
  its Dirichlet series `DirichletCharacter.residuePrimeLSeries`, Euler product, exponential-log
  representation, and nonvanishing on $\mathrm{Re}(s) > 1$.
* **Character sums and orthogonality**: $c_B(\chi) = \sum_{b \in B} \overline{\chi(b)}$
  (`DirichletCharacter.residueCharSum`), inversion symmetry, and the orthogonality identity
  $\sum_\chi c_B(\chi)\,\chi(n) = \varphi(Q)\,\mathbf{1}_{n \bmod Q \in B}$.
* **Analytic Euler correction $A_B(s)$ on $\mathrm{Re}(s) > 1/2$**: the prime-level logarithmic
  correction term `DirichletCharacter.residuePrimeCorrectionLogTerm` whose $p^{-s}$ term cancels
  identically by character orthogonality, yielding absolute convergence, holomorphy, uniform
  half-plane boundedness, Euler product, integer-exponent factorization, $L$-series comparison on
  $\mathrm{Re}(s) > 1$, and real positivity on $(1/2, \infty)$.
* **Selberg--Delange cofactor $G_B(s) = F_B(s)\,\zeta(s)^{-|B|/\varphi(Q)}$ and positive limit
  $G_B(1)$**: `DirichletCharacter.LSeries_eulerLogCoeff_one`, the canonical right-hand limit
  `DirichletCharacter.eulerLogAtOne` of $L(\chi.\mathrm{eulerLogCoeff}, s)$ at $s = 1$,
  `DirichletCharacter.residuePrimeCofactor`, its holomorphic continuation across
  $\mathrm{Re}(s) = 1$, its strictly positive real limit
  `DirichletCharacter.residuePrimeCofactorOne`, and the $\varphi(Q)$-th power factorization
  formulas for $\mathrm{Re}(s) > 1$ and at $s = 1$.

## Main declarations

- `DirichletCharacter.residuePrimeSet`, `DirichletCharacter.residuePrimeIndicator`,
  `DirichletCharacter.residuePrimeIndicatorReal`, `DirichletCharacter.residuePrimeLSeries`,
  `DirichletCharacter.hasProd_residuePrimeLSeries`,
  `DirichletCharacter.residuePrimeLSeries_eq_exp_tsum`,
  `DirichletCharacter.residuePrimeLSeries_ne_zero`
- `DirichletCharacter.residueCharSum`, `DirichletCharacter.residueCharSum_one`,
  `DirichletCharacter.residueCharSum_inv`, `DirichletCharacter.sum_residueCharSum_mul_apply`
- `DirichletCharacter.residuePrimeCorrectionLogTerm`,
  `DirichletCharacter.residuePrimeCorrectionLog`, `DirichletCharacter.residuePrimeCorrection`,
  `DirichletCharacter.summable_residuePrimeCorrectionLogTerm`,
  `DirichletCharacter.differentiableOn_residuePrimeCorrectionLog`,
  `DirichletCharacter.differentiableOn_residuePrimeCorrection`,
  `DirichletCharacter.exists_norm_residuePrimeCorrectionLog_le`,
  `DirichletCharacter.hasProd_residuePrimeCorrection`,
  `DirichletCharacter.exp_residuePrimeCorrectionLogTerm_of_int`,
  `DirichletCharacter.residuePrimeCorrection_eq_of_one_lt_re`,
  `DirichletCharacter.residuePrimeCorrection_eq_zpow_of_one_lt_re`,
  `DirichletCharacter.im_residuePrimeCorrectionLog_ofReal`,
  `DirichletCharacter.re_residuePrimeCorrection_ofReal_pos`,
  `DirichletCharacter.residuePrimeCorrection_ofReal_eq`
- `DirichletCharacter.LSeries_eulerLogCoeff_one`, `DirichletCharacter.eulerLogAtOne`,
  `DirichletCharacter.tendsto_LSeries_eulerLogCoeff_one`, `DirichletCharacter.exp_eulerLogAtOne`,
  `DirichletCharacter.eulerLogAtOne_inv`, `DirichletCharacter.residuePrimeCofactor`,
  `DirichletCharacter.residuePrimeCofactor_eq_exp_of_one_lt_re`,
  `DirichletCharacter.residuePrimeCofactorLogOne`, `DirichletCharacter.residuePrimeCofactorOne`,
  `DirichletCharacter.residuePrimeCofactorOne_pos`,
  `DirichletCharacter.ofReal_residuePrimeCofactorOne`,
  `DirichletCharacter.tendsto_residuePrimeCofactor_one`,
  `DirichletCharacter.eq_residuePrimeCofactorOne_of_continuousAt`,
  `DirichletCharacter.exists_differentiableOn_residuePrimeCofactor`,
  `DirichletCharacter.residuePrimeCofactor_pow_totient_eq_of_one_lt_re`,
  `DirichletCharacter.residuePrimeCofactorOne_pow_totient_eq`,
  `DirichletCharacter.residuePrimeSet_four_one_witness`

## References

* Greg Martin, Chau Nguyen, *The least primary factor of the multiplicative group*,
  arXiv:2403.02548 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace DirichletCharacter

/-! ### 1. Integers with Prime Factors in `B` and Their Dirichlet Series -/

/-- The set of positive integers whose prime divisors all reduce into the set `B` of reduced
residue classes modulo `Q`. -/
def residuePrimeSet (Q : ℕ) (B : Finset (ZMod Q)ˣ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → ∃ u ∈ B, (u : ZMod Q) = (p : ZMod Q)}

/-- Defining formula for `DirichletCharacter.residuePrimeSet`. -/
theorem residuePrimeSet_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    residuePrimeSet Q B =
      {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → ∃ u ∈ B, (u : ZMod Q) = (p : ZMod Q)} := by
  rfl

/-- Membership characterization for `DirichletCharacter.residuePrimeSet`. -/
@[simp, grind =]
theorem mem_residuePrimeSet_iff {Q : ℕ} {B : Finset (ZMod Q)ˣ} {n : ℕ} :
    n ∈ residuePrimeSet Q B ↔
      1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → ∃ u ∈ B, (u : ZMod Q) = (p : ZMod Q) := Iff.rfl

/-- Zero does not belong to `DirichletCharacter.residuePrimeSet`. -/
theorem zero_notMem_residuePrimeSet (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    0 ∉ residuePrimeSet Q B := by simp

/-- Every `DirichletCharacter.residuePrimeSet` contains `1`. -/
theorem one_mem_residuePrimeSet (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    1 ∈ residuePrimeSet Q B :=
  ⟨le_rfl, fun _ hp hdiv ↦ absurd (Nat.le_of_dvd one_pos hdiv) hp.one_lt.not_ge⟩

/-- A prime `p` belongs to `residuePrimeSet Q B` iff its reduction modulo `Q` lies in `B`. -/
theorem prime_mem_residuePrimeSet_iff {Q : ℕ} {B : Finset (ZMod Q)ˣ} {p : ℕ} (hp : p.Prime) :
    p ∈ residuePrimeSet Q B ↔ ∃ u ∈ B, (u : ZMod Q) = (p : ZMod Q) :=
  ⟨fun h ↦ h.2 p hp dvd_rfl, fun h ↦ ⟨hp.one_le, fun _ hq hqp ↦ by
    simpa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp] using h⟩⟩

/-- For positive integers `m, n ≥ 1`, their product lies in `residuePrimeSet Q B` iff both do. -/
theorem mul_mem_residuePrimeSet_iff {Q : ℕ} {B : Finset (ZMod Q)ˣ} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n ∈ residuePrimeSet Q B ↔ m ∈ residuePrimeSet Q B ∧ n ∈ residuePrimeSet Q B := by
  simp only [mem_residuePrimeSet_iff]
  refine ⟨fun h ↦ ⟨⟨hm, fun p hp hpm ↦ h.2 p hp (hpm.trans (dvd_mul_right m n))⟩,
      ⟨hn, fun p hp hpn ↦ h.2 p hp (hpn.trans (dvd_mul_left n m))⟩⟩,
    fun ⟨hm', hn'⟩ ↦ ⟨Nat.mul_pos hm hn, fun p hp hpmn ↦ ?_⟩⟩
  rcases hp.dvd_mul.mp hpmn with hpm | hpn
  · exact hm'.2 p hp hpm
  · exact hn'.2 p hp hpn

/-- Decidability of membership in `DirichletCharacter.residuePrimeSet`. -/
instance instDecidableMemResiduePrimeSet (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    Decidable (n ∈ residuePrimeSet Q B) :=
  decidable_of_iff
    (1 ≤ n ∧ ∀ p ∈ n.primeFactors, ∃ u ∈ B, (u : ZMod Q) = (p : ZMod Q))
    (by
      rw [mem_residuePrimeSet_iff]
      exact and_congr_right fun hn ↦ by
        have hn0 : n ≠ 0 := by omega
        simp [Nat.mem_primeFactors, hn0])

/-- Complex-valued indicator arithmetic function of `DirichletCharacter.residuePrimeSet Q B`. -/
noncomputable def residuePrimeIndicator (Q : ℕ) (B : Finset (ZMod Q)ˣ) : ArithmeticFunction ℂ where
  toFun n := if n ∈ residuePrimeSet Q B then 1 else 0
  map_zero' := by simp

/-- Pointwise evaluation formula for `DirichletCharacter.residuePrimeIndicator`. -/
theorem residuePrimeIndicator_apply (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    residuePrimeIndicator Q B n = if n ∈ residuePrimeSet Q B then 1 else 0 := by rfl

/-- Evaluation of `residuePrimeIndicator` at a member of `residuePrimeSet`. -/
@[simp]
theorem residuePrimeIndicator_apply_of_mem {Q : ℕ} {B : Finset (ZMod Q)ˣ} {n : ℕ}
    (hn : n ∈ residuePrimeSet Q B) : residuePrimeIndicator Q B n = 1 :=
  ite_eq_left hn

/-- Evaluation of `residuePrimeIndicator` outside `residuePrimeSet`. -/
@[simp]
theorem residuePrimeIndicator_apply_of_notMem {Q : ℕ} {B : Finset (ZMod Q)ˣ} {n : ℕ}
    (hn : n ∉ residuePrimeSet Q B) : residuePrimeIndicator Q B n = 0 :=
  ite_eq_right hn

/-- Evaluation of `residuePrimeIndicator` at `1`. -/
@[simp]
theorem residuePrimeIndicator_one (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    residuePrimeIndicator Q B 1 = 1 :=
  residuePrimeIndicator_apply_of_mem (one_mem_residuePrimeSet Q B)

/-- `residuePrimeIndicator Q B` is completely multiplicative on `ℕ`. -/
theorem residuePrimeIndicator_mul (Q : ℕ) (B : Finset (ZMod Q)ˣ) (m n : ℕ) :
    residuePrimeIndicator Q B (m * n) =
      residuePrimeIndicator Q B m * residuePrimeIndicator Q B n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  simp only [residuePrimeIndicator_apply, mul_mem_residuePrimeSet_iff hm hn]
  split_ifs <;> simp_all

/-- `residuePrimeIndicator Q B` is a multiplicative arithmetic function. -/
theorem isMultiplicative_residuePrimeIndicator (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    (residuePrimeIndicator Q B).IsMultiplicative :=
  ⟨residuePrimeIndicator_one Q B, fun {m n} _ ↦ residuePrimeIndicator_mul Q B m n⟩

/-- Real-valued indicator function of `DirichletCharacter.residuePrimeSet Q B`. -/
noncomputable def residuePrimeIndicatorReal (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) : ℝ :=
  if n ∈ residuePrimeSet Q B then 1 else 0

/-- Pointwise evaluation formula for `DirichletCharacter.residuePrimeIndicatorReal`. -/
theorem residuePrimeIndicatorReal_apply (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    residuePrimeIndicatorReal Q B n = if n ∈ residuePrimeSet Q B then 1 else 0 := by rfl

/-- Coercing `residuePrimeIndicatorReal` to `ℂ` recovers `residuePrimeIndicator`. -/
@[simp]
theorem ofReal_residuePrimeIndicatorReal (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    (residuePrimeIndicatorReal Q B n : ℂ) = residuePrimeIndicator Q B n := by
  rw [residuePrimeIndicatorReal_apply, residuePrimeIndicator_apply]; split_ifs <;> simp

/-- `residuePrimeIndicatorReal` is nonnegative. -/
theorem residuePrimeIndicatorReal_nonneg (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    0 ≤ residuePrimeIndicatorReal Q B n := by
  rw [residuePrimeIndicatorReal_apply]; split_ifs <;> norm_num

/-- `residuePrimeIndicatorReal` is bounded above by `1`. -/
theorem residuePrimeIndicatorReal_le_one (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    residuePrimeIndicatorReal Q B n ≤ 1 := by
  rw [residuePrimeIndicatorReal_apply]; split_ifs <;> norm_num

/-- Summing `residuePrimeIndicatorReal Q B` over `[1, ⌊x⌋₊]` counts elements of
`residuePrimeSet Q B` up to `x`. -/
theorem sum_Icc_residuePrimeIndicatorReal_eq_card (Q : ℕ) (B : Finset (ZMod Q)ˣ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, residuePrimeIndicatorReal Q B n =
      (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ residuePrimeSet Q B)).card : ℝ) := by
  simp [residuePrimeIndicatorReal_apply, Finset.sum_boole]

/-- The Dirichlet series $F_B(s) = \sum_{n \in \mathcal{P}(Q, B)} n^{-s}$ of positive integers
whose prime factors all reduce into `B` modulo `Q`. -/
noncomputable def residuePrimeLSeries (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ residuePrimeIndicator Q B n) s

/-- Defining formula for `DirichletCharacter.residuePrimeLSeries`. -/
theorem residuePrimeLSeries_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) :
    residuePrimeLSeries Q B s = LSeries (fun n ↦ residuePrimeIndicator Q B n) s := by rfl

private lemma norm_residuePrimeIndicator_le_one (Q : ℕ) (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    ‖residuePrimeIndicator Q B n‖ ≤ 1 := by
  rw [residuePrimeIndicator_apply]; split_ifs <;> simp

/-- The Dirichlet series of `residuePrimeIndicator Q B` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_residuePrimeIndicator (Q : ℕ) (B : Finset (ZMod Q)ˣ) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (fun n ↦ residuePrimeIndicator Q B n) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
    (fun n _ ↦ norm_residuePrimeIndicator_le_one Q B n) hs

private noncomputable def residuePrimeSummandHom (Q : ℕ) (B : Finset (ZMod Q)ˣ) {s : ℂ}
    (_hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := residuePrimeIndicator Q B n * (n : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    simp only [residuePrimeIndicator_mul, Nat.cast_mul, ← Complex.ofReal_natCast,
      Complex.ofReal_mul_cpow m.cast_nonneg]
    ring

private lemma summable_norm_residuePrimeSummandHom (Q : ℕ) (B : Finset (ZMod Q)ˣ) {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun n ↦ ‖residuePrimeSummandHom Q B (Complex.ne_zero_of_one_lt_re hs) n‖) := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  simp only [residuePrimeSummandHom, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk,
    ZeroHom.coe_mk, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_residuePrimeIndicator_le_one Q B n)

private lemma tsum_residuePrimeSummandHom (Q : ℕ) (B : Finset (ZMod Q)ˣ) {s : ℂ}
    (hs : 1 < s.re) :
    ∑' n : ℕ, residuePrimeSummandHom Q B (Complex.ne_zero_of_one_lt_re hs) n =
      residuePrimeLSeries Q B s := by
  rw [residuePrimeLSeries_def, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [residuePrimeSummandHom]
  · simp [residuePrimeSummandHom, LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]

/-- **Euler product for `residuePrimeLSeries`**: for `1 < s.re`,
$F_B(s) = \prod_{p \bmod Q \in B} (1 - p^{-s})^{-1}$. -/
theorem hasProd_residuePrimeLSeries (Q : ℕ) (B : Finset (ZMod Q)ˣ) {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then (1 - (p : ℂ) ^ (-s))⁻¹ else 1)
      (residuePrimeLSeries Q B s) := by
  rw [← tsum_residuePrimeSummandHom Q B hs]
  refine (EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (summable_norm_residuePrimeSummandHom Q B hs)).congr_fun fun p ↦ ?_
  simp only [residuePrimeSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    residuePrimeIndicator_apply, prime_mem_residuePrimeSet_iff p.prop]
  split_ifs <;> simp

/-- **Exponential-logarithm representation of `residuePrimeLSeries`**: for `1 < s.re`,
$F_B(s) = \exp\!\bigl(\sum_{p \bmod Q \in B} -\log(1 - p^{-s})\bigr)$. -/
theorem residuePrimeLSeries_eq_exp_tsum (Q : ℕ) (B : Finset (ZMod Q)ˣ) {s : ℂ} (hs : 1 < s.re) :
    residuePrimeLSeries Q B s =
      Complex.exp (∑' p : Nat.Primes,
        if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          -Complex.log (1 - (p : ℂ) ^ (-s)) else 0) := by
  rw [← tsum_residuePrimeSummandHom Q B hs,
    ← EulerProduct.exp_tsum_primes_log_eq_tsum (summable_norm_residuePrimeSummandHom Q B hs)]
  congr 1; refine tsum_congr fun p ↦ ?_
  simp only [residuePrimeSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    residuePrimeIndicator_apply, prime_mem_residuePrimeSet_iff p.prop]
  split_ifs <;> simp

/-- `residuePrimeLSeries Q B s` is nonzero throughout the half-plane `1 < s.re`. -/
theorem residuePrimeLSeries_ne_zero (Q : ℕ) (B : Finset (ZMod Q)ˣ) {s : ℂ} (hs : 1 < s.re) :
    residuePrimeLSeries Q B s ≠ 0 := by
  rw [residuePrimeLSeries_eq_exp_tsum Q B hs]; exact Complex.exp_ne_zero _

/-! ### 2. Character Sums `c_B(χ)` and Orthogonality -/

private lemma inv_apply_eq_conj_aux {Q : ℕ} (χ : DirichletCharacter ℂ Q) (a : ZMod Q) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · have hnorm : ‖χ a‖ = 1 := by
      rcases Nat.eq_zero_or_pos Q with rfl | hQ
      · have hsq : χ a ^ 2 = 1 := by
          rcases Int.units_eq_one_or ha.unit with h1 | hneg
          · have ha1 : a = 1 := ha.unit_spec.symm.trans (congrArg Units.val h1)
            rw [ha1, map_one, one_pow]
          · have ha1 : a = -1 := ha.unit_spec.symm.trans (congrArg Units.val hneg)
            rw [ha1, ← map_pow]; simp
        have hsq' : ‖χ a‖ ^ 2 = 1 := by simpa [norm_pow] using congrArg (‖·‖) hsq
        nlinarith [norm_nonneg (χ a)]
      · have : NeZero Q := ⟨hQ.ne'⟩
        simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one ha.unit
    exact (eq_inv_of_mul_eq_one_right <| by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]).symm
  · rw [MulChar.map_nonunit χ ha, map_zero, inv_zero]

/-- The character sum $c_B(\chi) = \sum_{b \in B} \overline{\chi(b)}$ attached to a set `B` of
reduced residue classes modulo `Q`. -/
noncomputable def residueCharSum (Q : ℕ) (B : Finset (ZMod Q)ˣ)
    (χ : DirichletCharacter ℂ Q) : ℂ :=
  ∑ b ∈ B, starRingEnd ℂ (χ (b : ZMod Q))

/-- Defining formula for `DirichletCharacter.residueCharSum`. -/
theorem residueCharSum_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) (χ : DirichletCharacter ℂ Q) :
    residueCharSum Q B χ = ∑ b ∈ B, starRingEnd ℂ (χ (b : ZMod Q)) := by rfl

/-- At the principal character `1`, `residueCharSum Q B 1 = B.card`. -/
@[simp]
theorem residueCharSum_one (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    residueCharSum Q B 1 = (B.card : ℂ) := by
  rw [residueCharSum_def]
  have h1 : ∀ b ∈ B, starRingEnd ℂ ((1 : DirichletCharacter ℂ Q) (b : ZMod Q)) = 1 := fun b _ ↦ by
    rw [MulChar.one_apply b.isUnit, map_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Inverting the character conjugates `residueCharSum`. -/
@[simp]
theorem residueCharSum_inv (Q : ℕ) (B : Finset (ZMod Q)ˣ) (χ : DirichletCharacter ℂ Q) :
    residueCharSum Q B χ⁻¹ = starRingEnd ℂ (residueCharSum Q B χ) := by
  simp only [residueCharSum_def, map_sum, inv_apply_eq_conj_aux]

/-- Trivial triangle-inequality upper bound `‖residueCharSum Q B χ‖ ≤ B.card`. -/
theorem norm_residueCharSum_le (Q : ℕ) (B : Finset (ZMod Q)ˣ) (χ : DirichletCharacter ℂ Q) :
    ‖residueCharSum Q B χ‖ ≤ (B.card : ℝ) := by
  rw [residueCharSum_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ B, ‖starRingEnd ℂ (χ (b : ZMod Q))‖
      ≤ ∑ _b ∈ B, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ by
        rw [Complex.norm_conj]; exact χ.norm_le_one _
    _ = (B.card : ℝ) := by simp

/-- **Character orthogonality for residue-class indicators**:
$\sum_\chi c_B(\chi)\,\chi(n) = \varphi(Q)$ if $n \bmod Q \in B$ and $0$ otherwise. -/
theorem sum_residueCharSum_mul_apply {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ * χ n =
      if ∃ u ∈ B, (u : ZMod Q) = (n : ZMod Q) then (Q.totient : ℂ) else 0 := by
  simp only [residueCharSum_def, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm (b : (ZMod Q)ˣ) :
      ∑ χ : DirichletCharacter ℂ Q, starRingEnd ℂ (χ (b : ZMod Q)) * χ (n : ZMod Q) =
        if (b : ZMod Q) = (n : ZMod Q) then (Q.totient : ℂ) else 0 := by
    have hconj (χ : DirichletCharacter ℂ Q) :
        starRingEnd ℂ (χ (b : ZMod Q)) = χ ((b : ZMod Q)⁻¹) := by
      rw [← inv_apply_eq_conj_aux, MulChar.inv_apply_eq_inv']
      refine (eq_inv_of_mul_eq_one_right ?_).symm
      rw [← map_mul, ZMod.mul_inv_of_unit (b : ZMod Q) b.isUnit, map_one]
    simp_rw [hconj]; exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (n : ZMod Q)
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b]
  split_ifs with h
  · obtain ⟨u, huB, huEq⟩ := h
    rw [Finset.sum_eq_single u]
    · simp [huEq]
    · intro b _ hbu
      have hne : (b : ZMod Q) ≠ (n : ZMod Q) := fun hbn ↦ hbu (Units.ext (hbn.trans huEq.symm))
      simp [hne]
    · intro hu; exact absurd huB hu
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : (b : ZMod Q) ≠ (n : ZMod Q) := fun hbn ↦ h ⟨b, hb, hbn⟩
    simp [hne]

/-! ### 3. Analytic Euler Correction `A_B(s)` on `Re(s) > 1 / 2` -/

/-- Prime-level logarithmic correction term whose $p^{-s}$ linear term cancels identically by
character orthogonality. -/
noncomputable def residuePrimeCorrectionLogTerm (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ)
    (p : Nat.Primes) : ℂ :=
  (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
      -(Q.totient : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)) else 0) +
    ∑ χ : DirichletCharacter ℂ Q,
      residueCharSum Q B χ * Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))

/-- Defining formula for `DirichletCharacter.residuePrimeCorrectionLogTerm`. -/
theorem residuePrimeCorrectionLogTerm_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ)
    (p : Nat.Primes) :
    residuePrimeCorrectionLogTerm Q B s p =
      (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          -(Q.totient : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)) else 0) +
        ∑ χ : DirichletCharacter ℂ Q,
          residueCharSum Q B χ * Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) := by rfl

/-- Logarithm $\log A_B(s) = \sum_p \mathrm{residuePrimeCorrectionLogTerm}(Q, B, s, p)$ of the
analytic Euler correction on $\mathrm{Re}(s) > 1/2$. -/
noncomputable def residuePrimeCorrectionLog (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, residuePrimeCorrectionLogTerm Q B s p

/-- Defining formula for `DirichletCharacter.residuePrimeCorrectionLog`. -/
theorem residuePrimeCorrectionLog_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) :
    residuePrimeCorrectionLog Q B s =
      ∑' p : Nat.Primes, residuePrimeCorrectionLogTerm Q B s p := by rfl

/-- The analytic Euler correction $A_B(s) = \exp(\log A_B(s))$ on $\mathrm{Re}(s) > 1/2$. -/
noncomputable def residuePrimeCorrection (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) : ℂ :=
  Complex.exp (residuePrimeCorrectionLog Q B s)

/-- Defining formula for `DirichletCharacter.residuePrimeCorrection`. -/
theorem residuePrimeCorrection_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) :
    residuePrimeCorrection Q B s = Complex.exp (residuePrimeCorrectionLog Q B s) := by rfl

private lemma norm_prime_cpow_neg_eq (p : Nat.Primes) (s : ℂ) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]

private lemma norm_prime_cpow_neg_le {σ₀ : ℝ} {s : ℂ} (hs : σ₀ ≤ s.re) (p : Nat.Primes) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-σ₀) := by
  rw [norm_prime_cpow_neg_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_le) (neg_le_neg hs)

private lemma rpow_neg_le_two_rpow_neg {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (p : Nat.Primes) :
    (p : ℝ) ^ (-σ₀) ≤ (2 : ℝ) ^ (-σ₀) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast p.prop.two_le) hσ₀.le)

private lemma two_rpow_neg_lt_one {σ₀ : ℝ} (hσ₀ : 0 < σ₀) : (2 : ℝ) ^ (-σ₀) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ₀)

private lemma norm_log_one_sub_add_self_le {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖Complex.log (1 - z) + z‖ ≤ ‖z‖ ^ 2 * (1 - r)⁻¹ / 2 := by
  have hz1 : ‖-z‖ < 1 := by rw [norm_neg]; exact hz.trans_lt hr
  have h1 := Complex.norm_log_one_add_sub_self_le hz1
  rw [← sub_eq_add_neg, sub_neg_eq_add, norm_neg] at h1
  have hinv : (1 - ‖z‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (sub_pos.mpr hr) (by linarith)
  exact h1.trans (by gcongr)

private lemma residuePrimeCorrectionLogTerm_eq_quad {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ)
    (s : ℂ) (p : Nat.Primes) :
    residuePrimeCorrectionLogTerm Q B s p =
      (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          -(Q.totient : ℂ) * (Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s)) else 0) +
        ∑ χ : DirichletCharacter ℂ Q,
          residueCharSum Q B χ *
            (Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) + χ (p : ℕ) * (p : ℂ) ^ (-s)) := by
  have hlin :
      (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          (Q.totient : ℂ) * (p : ℂ) ^ (-s) else 0) -
        ∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ * (χ (p : ℕ) * (p : ℂ) ^ (-s)) = 0 := by
    have h1 :
        (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
            (Q.totient : ℂ) * (p : ℂ) ^ (-s) else 0) =
          (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then (Q.totient : ℂ) else 0) *
            (p : ℂ) ^ (-s) := by split_ifs <;> simp
    have h2 :
        ∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ * (χ (p : ℕ) * (p : ℂ) ^ (-s)) =
          (∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ * χ (p : ℕ)) * (p : ℂ) ^ (-s) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, sum_residueCharSum_mul_apply B (p : ℕ), sub_self]
  have hsum :
      ∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ *
          (Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) + χ (p : ℕ) * (p : ℂ) ^ (-s)) =
        (∑ χ : DirichletCharacter ℂ Q,
          residueCharSum Q B χ * Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))) +
        ∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ * (χ (p : ℕ) * (p : ℂ) ^ (-s)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
  have hite :
      (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          -(Q.totient : ℂ) * (Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s)) else 0) =
        (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
            -(Q.totient : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)) else 0) -
        (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
            (Q.totient : ℂ) * (p : ℂ) ^ (-s) else 0) := by split_ifs <;> ring
  rw [residuePrimeCorrectionLogTerm_def, hsum, hite]; linear_combination hlin

private lemma norm_residuePrimeCorrectionLogTerm_le {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) (p : Nat.Primes) :
    ‖residuePrimeCorrectionLogTerm Q B s p‖ ≤
      ((Q.totient : ℝ) * (1 + (B.card : ℝ)) * (1 - (2 : ℝ) ^ (-σ₀))⁻¹ / 2) *
        (p : ℝ) ^ (-2 * σ₀) := by
  set r : ℝ := (2 : ℝ) ^ (-σ₀)
  have hr : r < 1 := two_rpow_neg_lt_one hσ₀
  have h1r : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
  have hp_r : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ r :=
    (norm_prime_cpow_neg_le hs p).trans (rpow_neg_le_two_rpow_neg hσ₀ p)
  have hsq : ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ (p : ℝ) ^ (-2 * σ₀) := by
    calc ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 ≤ ((p : ℝ) ^ (-σ₀)) ^ 2 := by
            have := norm_prime_cpow_neg_le hs p; gcongr
      _ = (p : ℝ) ^ (-2 * σ₀) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg (p : ℕ))]; congr 1; ring
  have hcard : (Fintype.card (DirichletCharacter ℂ Q) : ℝ) = (Q.totient : ℝ) := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := DirichletCharacter ℂ Q)).symm.trans
      (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q)
  rw [residuePrimeCorrectionLogTerm_eq_quad]
  refine (norm_add_le _ _).trans ?_
  have hterm1 :
      ‖if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          -(Q.totient : ℂ) * (Complex.log (1 - (p : ℂ) ^ (-s)) + (p : ℂ) ^ (-s)) else 0‖ ≤
        (Q.totient : ℝ) * ((p : ℝ) ^ (-2 * σ₀) * (1 - r)⁻¹ / 2) := by
    split_ifs
    · rw [norm_mul, norm_neg, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((norm_log_one_sub_add_self_le hr hp_r).trans (by gcongr))
        (Nat.cast_nonneg _)
    · rw [norm_zero]; positivity
  have hterm2 :
      ‖∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ *
          (Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) + χ (p : ℕ) * (p : ℂ) ^ (-s))‖ ≤
        (Q.totient : ℝ) * (B.card : ℝ) * ((p : ℝ) ^ (-2 * σ₀) * (1 - r)⁻¹ / 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ χ : DirichletCharacter ℂ Q, ‖residueCharSum Q B χ *
            (Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) + χ (p : ℕ) * (p : ℂ) ^ (-s))‖
        ≤ ∑ _χ : DirichletCharacter ℂ Q,
            (B.card : ℝ) * ((p : ℝ) ^ (-2 * σ₀) * (1 - r)⁻¹ / 2) := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          rw [norm_mul]
          have hχp : ‖χ (p : ℕ) * (p : ℂ) ^ (-s)‖ ≤ ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
          have hχsq : ‖χ (p : ℕ) * (p : ℂ) ^ (-s)‖ ^ 2 ≤ (p : ℝ) ^ (-2 * σ₀) :=
            (pow_le_pow_left₀ (norm_nonneg _) hχp 2).trans hsq
          exact mul_le_mul (norm_residueCharSum_le Q B χ)
            ((norm_log_one_sub_add_self_le hr (hχp.trans hp_r)).trans (by gcongr))
            (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (Q.totient : ℝ) * (B.card : ℝ) * ((p : ℝ) ^ (-2 * σ₀) * (1 - r)⁻¹ / 2) := by
          simp [nsmul_eq_mul, hcard]; ring
  calc _ ≤ (Q.totient : ℝ) * ((p : ℝ) ^ (-2 * σ₀) * (1 - r)⁻¹ / 2) +
          (Q.totient : ℝ) * (B.card : ℝ) * ((p : ℝ) ^ (-2 * σ₀) * (1 - r)⁻¹ / 2) :=
        add_le_add hterm1 hterm2
    _ = ((Q.totient : ℝ) * (1 + (B.card : ℝ)) * (1 - r)⁻¹ / 2) * (p : ℝ) ^ (-2 * σ₀) := by ring

private lemma summable_primes_rpow_neg_two_mul {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ₀)) := by
  refine ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ₀)).subtype Nat.Prime).congr
    fun p ↦ ?_
  simp only [Function.comp_apply, ← Real.rpow_neg (Nat.cast_nonneg (p : ℕ)), neg_mul]

/-- The prime series defining `residuePrimeCorrectionLog Q B s` converges absolutely for
`1 / 2 < s.re`. -/
theorem summable_residuePrimeCorrectionLogTerm {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ)
    {s : ℂ} (hs : 1 / 2 < s.re) : Summable (residuePrimeCorrectionLogTerm Q B s) :=
  Summable.of_norm_bounded
    ((summable_primes_rpow_neg_two_mul hs).mul_left
      ((Q.totient : ℝ) * (1 + (B.card : ℝ)) * (1 - (2 : ℝ) ^ (-s.re))⁻¹ / 2))
    fun p ↦ norm_residuePrimeCorrectionLogTerm_le B (by linarith) le_rfl p

private lemma differentiableAt_log_one_sub_mul_cpow (c : ℂ) (hc : ‖c‖ ≤ 1) (p : Nat.Primes)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - c * (p : ℂ) ^ (-w))) s := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - c * (p : ℂ) ^ (-w)) s :=
    (((differentiableAt_id.neg).const_cpow (Or.inl hp0)).const_mul c).const_sub 1
  have hslit : 1 - c * (p : ℂ) ^ (-s) ∈ Complex.slitPlane := by
    have hnorm : ‖-(c * (p : ℂ) ^ (-s))‖ < 1 := by
      rw [norm_neg, norm_mul]
      calc ‖c‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 * (2 : ℝ) ^ (-s.re) :=
            mul_le_mul hc ((norm_prime_cpow_neg_le le_rfl p).trans (rpow_neg_le_two_rpow_neg hs p))
              (norm_nonneg _) zero_le_one
        _ < 1 := by simpa using two_rpow_neg_lt_one hs
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hnorm
  exact (Complex.differentiableAt_log hslit).comp s hcpow

private lemma differentiableOn_residuePrimeCorrectionLogTerm (Q : ℕ) (B : Finset (ZMod Q)ˣ)
    (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    DifferentiableOn ℂ (fun s ↦ residuePrimeCorrectionLogTerm Q B s p) {s : ℂ | σ₀ < s.re} := by
  intro s hs
  have hs0 : 0 < s.re := hσ₀.trans hs
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦
      if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
        -(Q.totient : ℂ) * Complex.log (1 - (p : ℂ) ^ (-w)) else 0) s := by
    split_ifs
    · have hlog : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - (p : ℂ) ^ (-w))) s := by
        simpa only [one_mul] using differentiableAt_log_one_sub_mul_cpow 1 (by simp) p hs0
      exact hlog.const_mul (-(Q.totient : ℂ))
    · exact differentiableAt_const 0
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ χ : DirichletCharacter ℂ Q,
      residueCharSum Q B χ * Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-w))) s :=
    DifferentiableAt.fun_sum fun χ _ ↦
      (differentiableAt_log_one_sub_mul_cpow (χ (p : ℕ)) (χ.norm_le_one _) p hs0).const_mul _
  exact (h1.fun_add h2).differentiableWithinAt

/-- `residuePrimeCorrectionLog Q B` is holomorphic on `{s : ℂ | 1 / 2 < s.re}`. -/
theorem differentiableOn_residuePrimeCorrectionLog {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ) :
    DifferentiableOn ℂ (residuePrimeCorrectionLog Q B) {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  have hs₀' : (1 : ℝ) / 2 < s₀.re := hs₀
  set σ₀ : ℝ := (1 / 2 + s₀.re) / 2 with hσ₀_def
  have hσ₀_half : 1 / 2 < σ₀ := by linarith
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hopen : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiffU := Complex.differentiableOn_tsum_of_summable_norm
    ((summable_primes_rpow_neg_two_mul hσ₀_half).mul_left
      ((Q.totient : ℝ) * (1 + (B.card : ℝ)) * (1 - (2 : ℝ) ^ (-σ₀))⁻¹ / 2))
    (fun p ↦ differentiableOn_residuePrimeCorrectionLogTerm Q B p hσ₀_pos) hopen
    (fun p w hw ↦ norm_residuePrimeCorrectionLogTerm_le B hσ₀_pos (le_of_lt hw) p)
  exact (hdiffU.differentiableAt
    (hopen.mem_nhds (by change σ₀ < s₀.re; linarith))).differentiableWithinAt

/-- `residuePrimeCorrection Q B` is holomorphic on `{s : ℂ | 1 / 2 < s.re}`. -/
theorem differentiableOn_residuePrimeCorrection {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ) :
    DifferentiableOn ℂ (residuePrimeCorrection Q B) {s : ℂ | 1 / 2 < s.re} :=
  (differentiableOn_residuePrimeCorrectionLog B).cexp

/-- `residuePrimeCorrection Q B s` is nonzero everywhere. -/
theorem residuePrimeCorrection_ne_zero (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) :
    residuePrimeCorrection Q B s ≠ 0 := Complex.exp_ne_zero _

/-- Uniform boundedness of `residuePrimeCorrectionLog Q B` on every closed half-plane
`σ₀ ≤ s.re` with `1 / 2 < σ₀`. -/
theorem exists_norm_residuePrimeCorrectionLog_le {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ M > 0, ∀ s : ℂ, σ₀ ≤ s.re → ‖residuePrimeCorrectionLog Q B s‖ ≤ M := by
  set C : ℝ := (Q.totient : ℝ) * (1 + (B.card : ℝ)) * (1 - (2 : ℝ) ^ (-σ₀))⁻¹ / 2
  have hC : 0 ≤ C := by
    have : 0 < 1 - (2 : ℝ) ^ (-σ₀) := sub_pos.mpr (two_rpow_neg_lt_one (by linarith)); positivity
  have hsum : Summable (fun p : Nat.Primes ↦ C * (p : ℝ) ^ (-2 * σ₀)) :=
    (summable_primes_rpow_neg_two_mul hσ₀).mul_left C
  have hnonneg : 0 ≤ ∑' p : Nat.Primes, C * (p : ℝ) ^ (-2 * σ₀) :=
    tsum_nonneg fun _ ↦ mul_nonneg hC (by positivity)
  refine ⟨(∑' p : Nat.Primes, C * (p : ℝ) ^ (-2 * σ₀)) + 1, by linarith, fun s hs ↦ ?_⟩
  have hterm := (summable_residuePrimeCorrectionLogTerm B (hσ₀.trans_le hs)).norm
  calc ‖residuePrimeCorrectionLog Q B s‖
      ≤ ∑' p : Nat.Primes, ‖residuePrimeCorrectionLogTerm Q B s p‖ := norm_tsum_le_tsum_norm hterm
    _ ≤ ∑' p : Nat.Primes, C * (p : ℝ) ^ (-2 * σ₀) :=
        hterm.tsum_le_tsum (fun p ↦ norm_residuePrimeCorrectionLogTerm_le B (by linarith) hs p) hsum
    _ ≤ (∑' p : Nat.Primes, C * (p : ℝ) ^ (-2 * σ₀)) + 1 := by linarith

/-- Infinite product expansion of `residuePrimeCorrection Q B s` on `1 / 2 < s.re`. -/
theorem hasProd_residuePrimeCorrection {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ Complex.exp (residuePrimeCorrectionLogTerm Q B s p))
      (residuePrimeCorrection Q B s) :=
  (summable_residuePrimeCorrectionLogTerm B hs).hasSum.cexp

private lemma one_sub_mul_cpow_ne_zero (c : ℂ) (hc : ‖c‖ ≤ 1) (p : Nat.Primes) {s : ℂ}
    (hs : 0 < s.re) : 1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖c * (p : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  have hlt : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖c‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 * (2 : ℝ) ^ (-s.re) :=
          mul_le_mul hc ((norm_prime_cpow_neg_le le_rfl p).trans (rpow_neg_le_two_rpow_neg hs p))
            (norm_nonneg _) zero_le_one
      _ < 1 := by simpa using two_rpow_neg_lt_one hs
  linarith

/-- **Integer-exponent Euler factor**: whenever all character sums `residueCharSum Q B χ` are
integers `c χ : ℤ`, each local Euler factor of `residuePrimeCorrection` simplifies to an explicit
integer-power product valid for all `0 < s.re`. -/
theorem exp_residuePrimeCorrectionLogTerm_of_int {Q : ℕ} (B : Finset (ZMod Q)ˣ)
    (c : DirichletCharacter ℂ Q → ℤ) (hc : ∀ χ, residueCharSum Q B χ = (c χ : ℂ))
    {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    Complex.exp (residuePrimeCorrectionLogTerm Q B s p) =
      (if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          (1 - (p : ℂ) ^ (-s)) ^ (-(Q.totient : ℤ)) else 1) *
        ∏ χ : DirichletCharacter ℂ Q, (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) ^ (c χ) := by
  rw [residuePrimeCorrectionLogTerm_def, Complex.exp_add, Complex.exp_sum]
  congr 1
  · split_ifs
    · have hne : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
        simpa only [one_mul] using one_sub_mul_cpow_ne_zero 1 (by simp) p hs
      rw [show -(Q.totient : ℂ) = ((-(Q.totient : ℤ) : ℤ) : ℂ) by push_cast; ring,
        Complex.exp_intCast_mul, Complex.exp_log hne]
    · exact Complex.exp_zero
  · refine Finset.prod_congr rfl fun χ _ ↦ ?_
    rw [hc χ, Complex.exp_intCast_mul,
      Complex.exp_log (one_sub_mul_cpow_ne_zero (χ (p : ℕ)) (χ.norm_le_one _) p hs)]

private lemma summable_ite_neg_log_one_sub_prime_cpow (Q : ℕ) (B : Finset (ZMod Q)ˣ)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦
      if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
        -Complex.log (1 - (p : ℂ) ^ (-s)) else 0) := by
  have hnorm : Summable (fun p : Nat.Primes ↦ (3 / 2 : ℝ) * (p : ℝ) ^ (-s.re)) := by
    refine (((Real.summable_nat_rpow_inv.mpr hs).subtype Nat.Prime).mul_left (3 / 2 : ℝ)).congr
      fun p ↦ ?_
    simp only [Function.comp_apply, ← Real.rpow_neg (Nat.cast_nonneg (p : ℕ))]
  refine Summable.of_norm_bounded hnorm fun p ↦ ?_
  split_ifs
  · rw [norm_neg]
    have hp_half : ‖-((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_prime_cpow_neg_eq]
      calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) := rpow_neg_le_two_rpow_neg (by linarith) p
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    simpa only [← sub_eq_add_neg, norm_neg, norm_prime_cpow_neg_eq] using
      Complex.norm_log_one_add_half_le_self hp_half
  · rw [norm_zero]; positivity

private lemma residuePrimeCorrectionLog_eq_of_one_lt_re (Q : ℕ) (B : Finset (ZMod Q)ˣ)
    {s : ℂ} (hs : 1 < s.re) :
    residuePrimeCorrectionLog Q B s =
      (Q.totient : ℂ) * (∑' p : Nat.Primes,
        if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
          -Complex.log (1 - (p : ℂ) ^ (-s)) else 0) -
        ∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ * LSeries χ.eulerLogCoeff s := by
  have hsum1 : Summable (fun p : Nat.Primes ↦
      if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
        -(Q.totient : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)) else 0) :=
    ((summable_ite_neg_log_one_sub_prime_cpow Q B hs).mul_left (Q.totient : ℂ)).congr fun p ↦ by
      split_ifs <;> ring
  have hsumχ (χ : DirichletCharacter ℂ Q) : Summable (fun p : Nat.Primes ↦
      residueCharSum Q B χ * Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))) := by
    have hdir : Summable (fun p : Nat.Primes ↦ χ (p : ℕ) * (p : ℂ) ^ (-s)) :=
      ((summable_dirichletSummand χ hs).of_norm.subtype Nat.Prime).congr fun _ ↦ rfl
    exact hdir.clog_one_sub.mul_left (residueCharSum Q B χ)
  rw [residuePrimeCorrectionLog_def]
  change ∑' p : Nat.Primes,
    ((if ∃ u ∈ B, (u : ZMod Q) = ((p : ℕ) : ZMod Q) then
        -(Q.totient : ℂ) * Complex.log (1 - (p : ℂ) ^ (-s)) else 0) +
      ∑ χ : DirichletCharacter ℂ Q,
        residueCharSum Q B χ * Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))) = _
  rw [hsum1.tsum_add (summable_sum fun χ _ ↦ hsumχ χ),
    Summable.tsum_finsetSum (fun χ _ ↦ hsumχ χ), sub_eq_add_neg]
  congr 1
  · rw [← tsum_mul_left]; exact tsum_congr fun p ↦ by split_ifs <;> ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hχlog : ∑' p : Nat.Primes, Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) =
        -LSeries χ.eulerLogCoeff s := by
      rw [funext χ.eulerLogCoeff_apply, ← DirichletCharacter.eulerProduct_log_eq_LSeries χ hs,
        ← tsum_neg]
      exact tsum_congr fun _ ↦ (neg_neg _).symm
    rw [tsum_mul_left, hχlog, mul_neg]

/-- **Dirichlet $L$-series factorization of `residuePrimeCorrection`** (general `B`, `1 < s.re`):
$A_B(s) = F_B(s)^{\varphi(Q)} \prod_\chi \exp\bigl(-c_B(\chi)\,L(\chi.\mathrm{eulerLogCoeff},
s)\bigr)$. -/
theorem residuePrimeCorrection_eq_of_one_lt_re (Q : ℕ) (B : Finset (ZMod Q)ˣ)
    {s : ℂ} (hs : 1 < s.re) :
    residuePrimeCorrection Q B s =
      residuePrimeLSeries Q B s ^ Q.totient *
        ∏ χ : DirichletCharacter ℂ Q,
          Complex.exp (-residueCharSum Q B χ * LSeries χ.eulerLogCoeff s) := by
  rw [residuePrimeCorrection_def, residuePrimeCorrectionLog_eq_of_one_lt_re Q B hs,
    sub_eq_add_neg, Complex.exp_add, Complex.exp_natCast_mul, ← residuePrimeLSeries_eq_exp_tsum Q
        B hs,
    ← Finset.sum_neg_distrib, Complex.exp_sum]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by rw [neg_mul]

/-- **Integer-exponent Dirichlet $L$-function factorization of `residuePrimeCorrection`**:
when `residueCharSum Q B χ = (c χ : ℂ)` for all `χ`,
$A_B(s) = F_B(s)^{\varphi(Q)} \prod_\chi L(s, \chi)^{-c(\chi)}$ for `1 < s.re`. -/
theorem residuePrimeCorrection_eq_zpow_of_one_lt_re {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ)
    (c : DirichletCharacter ℂ Q → ℤ) (hc : ∀ χ, residueCharSum Q B χ = (c χ : ℂ))
    {s : ℂ} (hs : 1 < s.re) :
    residuePrimeCorrection Q B s =
      residuePrimeLSeries Q B s ^ Q.totient *
        ∏ χ : DirichletCharacter ℂ Q, (χ.LFunction s) ^ (-(c χ)) := by
  rw [residuePrimeCorrection_eq_of_one_lt_re Q B hs]
  congr 1; refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [hc χ, show -((c χ : ℂ)) = ((-(c χ) : ℤ) : ℂ) by push_cast; ring, Complex.exp_intCast_mul,
    χ.exp_LSeries_eulerLogCoeff hs]

private lemma conj_log_one_sub_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    starRingEnd ℂ (Complex.log (1 - z)) = Complex.log (1 - starRingEnd ℂ z) := by
  have hslit : 1 - z ∈ Complex.slitPlane := by
    have hz' : ‖-z‖ < 1 := by rwa [norm_neg]
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hz'
  simpa only [map_sub, map_one] using
    (Complex.log_conj (1 - z) (Complex.slitPlane_arg_ne_pi hslit)).symm

private lemma conj_residuePrimeCorrectionLogTerm_ofReal (Q : ℕ) (B : Finset (ZMod Q)ˣ)
    {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) :
    starRingEnd ℂ (residuePrimeCorrectionLogTerm Q B (σ : ℂ) p) =
      residuePrimeCorrectionLogTerm Q B (σ : ℂ) p := by
  have hp_conj : starRingEnd ℂ (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) = ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Nat.cast_nonneg (p : ℕ)), Complex.conj_ofReal]
  have hp_lt : ‖((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ < 1 :=
    ((norm_prime_cpow_neg_le (σ₀ := σ) (by simp [Complex.ofReal_re]) p).trans
      (rpow_neg_le_two_rpow_neg hσ p)).trans_lt (two_rpow_neg_lt_one hσ)
  rw [residuePrimeCorrectionLogTerm_def, map_add]
  congr 1
  · split_ifs
    · rw [map_mul, map_neg, Complex.conj_natCast, conj_log_one_sub_of_norm_lt_one hp_lt, hp_conj]
    · exact map_zero _
  · rw [map_sum]
    have hrew (χ : DirichletCharacter ℂ Q) :
        starRingEnd ℂ
          (residueCharSum Q B χ * Complex.log (1 - χ (p : ℕ) * (p : ℂ) ^ (-(σ : ℂ)))) =
        residueCharSum Q B χ⁻¹ * Complex.log (1 - χ⁻¹ (p : ℕ) * (p : ℂ) ^ (-(σ : ℂ))) := by
      have hχp_lt : ‖χ (p : ℕ) * (p : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt hp_lt
      rw [map_mul, ← residueCharSum_inv, conj_log_one_sub_of_norm_lt_one hχp_lt, map_mul,
        ← inv_apply_eq_conj_aux, hp_conj]
    simp_rw [hrew]
    exact Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ Q)) _ _ fun _ ↦ rfl

/-- On the real ray `(1 / 2, ∞)`, `residuePrimeCorrectionLog Q B σ` is purely real. -/
theorem im_residuePrimeCorrectionLog_ofReal {Q : ℕ} (B : Finset (ZMod Q)ˣ)
    {σ : ℝ} (hσ : 1 / 2 < σ) : (residuePrimeCorrectionLog Q B (σ : ℂ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [residuePrimeCorrectionLog_def, Complex.conj_tsum]
  exact tsum_congr fun p ↦ conj_residuePrimeCorrectionLogTerm_ofReal Q B (by linarith) p

/-- On the real ray `(1 / 2, ∞)`, `residuePrimeCorrection Q B σ` has strictly positive real
part. -/
theorem re_residuePrimeCorrection_ofReal_pos {Q : ℕ} (B : Finset (ZMod Q)ˣ)
    {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < (residuePrimeCorrection Q B (σ : ℂ)).re := by
  rw [residuePrimeCorrection_def, Complex.exp_re, im_residuePrimeCorrectionLog_ofReal B hσ,
    Real.cos_zero, mul_one]
  exact Real.exp_pos _

/-- On the real ray `(1 / 2, ∞)`, `residuePrimeCorrection Q B σ` is a real number. -/
theorem residuePrimeCorrection_ofReal_eq {Q : ℕ} (B : Finset (ZMod Q)ˣ)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    residuePrimeCorrection Q B (σ : ℂ) = ((residuePrimeCorrection Q B (σ : ℂ)).re : ℂ) := by
  apply Complex.ext
  · simp
  · rw [residuePrimeCorrection_def, Complex.exp_im, im_residuePrimeCorrectionLog_ofReal B hσ,
      Real.sin_zero, mul_zero, Complex.ofReal_im]

/-! ### 4. Cofactor `G_B(s)` and Positive Limit `G_B(1)` -/

/-- For `1 < s.re`, the Euler logarithm of the principal character modulo `Q` differs from
`Complex.logRiemannZeta s` by the finite sum over primes dividing `Q`. -/
theorem LSeries_eulerLogCoeff_one {Q : ℕ} [NeZero Q] {s : ℂ} (hs : 1 < s.re) :
    LSeries (1 : DirichletCharacter ℂ Q).eulerLogCoeff s =
      Complex.logRiemannZeta s + ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s)) := by
  rw [show LSeries (1 : DirichletCharacter ℂ Q).eulerLogCoeff s =
      ∑' p : Nat.Primes, -Complex.log (1 - (1 : DirichletCharacter ℂ Q) (p : ℕ) * (p : ℂ) ^ (-s))
    from by
      rw [DirichletCharacter.eulerProduct_log_eq_LSeries (1 : DirichletCharacter ℂ Q) hs,
        funext (1 : DirichletCharacter ℂ Q).eulerLogCoeff_apply],
    Complex.logRiemannZeta_eq_tsum_primes hs]
  let S : Finset Nat.Primes := Q.primeFactors.attach.map
    ⟨fun p ↦ ⟨p.val, (Nat.mem_primeFactors.mp p.property).1⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hmemS (p : Nat.Primes) : p ∈ S ↔ (p : ℕ) ∈ Q.primeFactors := by
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.property, fun hp ↦ ⟨⟨p.val, hp⟩, rfl⟩⟩
  let g : Nat.Primes → ℂ := fun p ↦
    if (p : ℕ) ∈ Q.primeFactors then Complex.log (1 - (p : ℂ) ^ (-s)) else 0
  have hg_zero : ∀ p ∉ S, g p = 0 := fun p hp ↦ ite_eq_right ((hmemS p).not.mp hp)
  have hpt (p : Nat.Primes) :
      -Complex.log (1 - (1 : DirichletCharacter ℂ Q) (p : ℕ) * (p : ℂ) ^ (-s)) =
        -Complex.log (1 - (p : ℂ) ^ (-s)) + g p := by
    simp only [g]
    by_cases hpQ : (p : ℕ) ∈ Q.primeFactors
    · have hnu : ¬IsUnit ((p : ℕ) : ZMod Q) := by
        rw [ZMod.isUnit_prime_iff_not_dvd p.prop, not_not]
        exact (Nat.mem_primeFactors.mp hpQ).2.1
      rw [ite_eq_left hpQ, MulChar.map_nonunit _ hnu, zero_mul, sub_zero, Complex.log_one,
        neg_zero, neg_add_cancel]
    · have hndvd : ¬(p : ℕ) ∣ Q := fun hd ↦
        hpQ (Nat.mem_primeFactors.mpr ⟨p.prop, hd, NeZero.ne Q⟩)
      have hu : IsUnit ((p : ℕ) : ZMod Q) := (ZMod.isUnit_prime_iff_not_dvd p.prop).mpr hndvd
      rw [ite_eq_right hpQ, MulChar.one_apply hu, one_mul, add_zero]
  rw [tsum_congr hpt,
    (Complex.hasSum_primes_neg_log_logRiemannZeta hs).summable.tsum_add
      (summable_of_ne_finset_zero hg_zero),
    tsum_eq_sum hg_zero]
  congr 1
  rw [Finset.sum_map]
  refine (Finset.sum_congr rfl fun p _ ↦ ite_eq_left p.property).trans ?_
  exact Finset.sum_attach Q.primeFactors fun p ↦ Complex.log (1 - (p : ℂ) ^ (-s))

/-- Canonical Euler-product logarithm value at `s = 1` for a Dirichlet character `χ`, defined as
the right-hand limit $\lim_{\sigma \to 1^+} L(\chi.\mathrm{eulerLogCoeff}, \sigma)$. -/
noncomputable def eulerLogAtOne {Q : ℕ} (χ : DirichletCharacter ℂ Q) : ℂ :=
  limUnder (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (fun σ : ℝ ↦ LSeries χ.eulerLogCoeff (σ : ℂ))

/-- Defining formula for `DirichletCharacter.eulerLogAtOne`. -/
theorem eulerLogAtOne_def {Q : ℕ} (χ : DirichletCharacter ℂ Q) :
    eulerLogAtOne χ =
      limUnder (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (fun σ : ℝ ↦ LSeries χ.eulerLogCoeff (σ : ℂ)) := by
  rfl

private lemma tendsto_comp_ofReal_one {Ω : Set ℂ} (hΩ : IsOpen Ω) (h1 : (1 : ℂ) ∈ Ω)
    {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω) :
    Tendsto (fun σ : ℝ ↦ F (σ : ℂ)) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (F 1)) := by
  have h1' : ((1 : ℝ) : ℂ) ∈ Ω := by simpa using h1
  have hcont : ContinuousAt (fun σ : ℝ ↦ F (σ : ℂ)) (1 : ℝ) :=
    (hFd.continuousOn.continuousAt (hΩ.mem_nhds h1')).comp
      (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
  simpa only [Complex.ofReal_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_LSeries_eulerLogCoeff_of_cont {Q : ℕ} {χ : DirichletCharacter ℂ Q}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (h1 : (1 : ℂ) ∈ Ω) {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω)
    (hFeq : ∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.eulerLogCoeff s (F s)) :
    Tendsto (fun σ : ℝ ↦ LSeries χ.eulerLogCoeff (σ : ℂ))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (F 1)) := by
  refine (tendsto_comp_ofReal_one hΩ h1 hFd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  exact (hFeq (σ : ℂ) (by simpa using hσ)).LSeries_eq.symm

/-- For a nontrivial Dirichlet character `χ`, `LSeries χ.eulerLogCoeff σ` converges to
`eulerLogAtOne χ` as `σ → 1⁺`. -/
theorem tendsto_LSeries_eulerLogCoeff_one {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q}
    (hχ : χ ≠ 1) :
    Tendsto (fun σ : ℝ ↦ LSeries χ.eulerLogCoeff (σ : ℂ))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (eulerLogAtOne χ)) := by
  obtain ⟨Ω, hΩ, hcover, F, hFd, _, hFeq⟩ := χ.exists_differentiableOn_exp_eq_LFunction hχ
  have ht := tendsto_LSeries_eulerLogCoeff_of_cont hΩ (hcover (by simp)) hFd hFeq
  rwa [eulerLogAtOne_def, ht.limUnder_eq]

/-- For a nontrivial Dirichlet character `χ`, `Complex.exp (eulerLogAtOne χ) = χ.LFunction 1`. -/
theorem exp_eulerLogAtOne {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1) :
    Complex.exp (eulerLogAtOne χ) = χ.LFunction 1 := by
  obtain ⟨Ω, hΩ, hcover, F, hFd, hFexp, hFeq⟩ := χ.exists_differentiableOn_exp_eq_LFunction hχ
  have ht := tendsto_LSeries_eulerLogCoeff_of_cont hΩ (hcover (by simp)) hFd hFeq
  rw [eulerLogAtOne_def, ht.limUnder_eq]
  exact hFexp 1 (hcover (by simp))

/-- Conjugation symmetry of the Euler-product logarithm at `s = 1`:
`eulerLogAtOne χ⁻¹ = starRingEnd ℂ (eulerLogAtOne χ)`. -/
theorem eulerLogAtOne_inv {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1) :
    eulerLogAtOne χ⁻¹ = starRingEnd ℂ (eulerLogAtOne χ) := by
  have h1 := tendsto_LSeries_eulerLogCoeff_one (inv_ne_one.mpr hχ)
  have h2 : Tendsto (fun σ : ℝ ↦ LSeries χ⁻¹.eulerLogCoeff (σ : ℂ))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (starRingEnd ℂ (eulerLogAtOne χ))) := by
    refine ((Complex.continuous_conj.tendsto _).comp
      (tendsto_LSeries_eulerLogCoeff_one hχ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ _
    dsimp only [Function.comp_apply]
    rw [LSeries, LSeries, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, eulerLogCoeff_apply, map_div₀, map_mul,
        inv_apply_eq_conj_aux, Complex.conj_ofReal]
      congr 1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.conj_ofReal]
  exact tendsto_nhds_unique h1 h2

/-- The Selberg--Delange cofactor
$G_B(s) = F_B(s)\,\zeta(s)^{-|B|/\varphi(Q)}$ for integers with prime factors in `B`. -/
noncomputable def residuePrimeCofactor (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) : ℂ :=
  residuePrimeLSeries Q B s *
    Complex.riemannZetaPow (-(((B.card : ℝ) / (Q.totient : ℝ) : ℝ) : ℂ)) s

/-- Defining formula for `DirichletCharacter.residuePrimeCofactor`. -/
theorem residuePrimeCofactor_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) (s : ℂ) :
    residuePrimeCofactor Q B s =
      residuePrimeLSeries Q B s *
        Complex.riemannZetaPow (-(((B.card : ℝ) / (Q.totient : ℝ) : ℝ) : ℂ)) s := by rfl

/-- Exponential representation of `residuePrimeCofactor Q B s` on `1 < s.re` separating the
analytic correction $A_B$, the finite prime-divisor factors $p \mid Q$, and the nontrivial
Dirichlet characters $\chi \neq 1$. -/
theorem residuePrimeCofactor_eq_exp_of_one_lt_re {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ) {s : ℂ} (hs : 1 < s.re) :
    residuePrimeCofactor Q B s =
      Complex.exp ((Q.totient : ℂ)⁻¹ *
        (residuePrimeCorrectionLog Q B s +
          (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
            residueCharSum Q B χ * LSeries χ.eulerLogCoeff s)) := by
  have hφ : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  rw [residuePrimeCofactor_def, residuePrimeLSeries_eq_exp_tsum Q B hs, Complex.riemannZetaPow_def,
    ← Complex.exp_add]
  congr 1
  have hlog := residuePrimeCorrectionLog_eq_of_one_lt_re Q B hs
  have hsplit :
      ∑ χ : DirichletCharacter ℂ Q, residueCharSum Q B χ * LSeries χ.eulerLogCoeff s =
        (B.card : ℂ) * (Complex.logRiemannZeta s +
            ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
            residueCharSum Q B χ * LSeries χ.eulerLogCoeff s := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ Q ↦ residueCharSum Q B χ * LSeries χ.eulerLogCoeff s)
      (Finset.mem_univ (1 : DirichletCharacter ℂ Q)),
      residueCharSum_one, LSeries_eulerLogCoeff_one hs]
  rw [hsplit] at hlog; push_cast; field_simp [hφ]; linear_combination -hlog

/-- Logarithm of the Selberg--Delange cofactor at `s = 1`. -/
noncomputable def residuePrimeCofactorLogOne (Q : ℕ) (B : Finset (ZMod Q)ˣ) : ℂ := by
  classical
  exact (Q.totient : ℂ)⁻¹ *
    (residuePrimeCorrectionLog Q B 1 +
      (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ)⁻¹) +
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
        residueCharSum Q B χ * eulerLogAtOne χ)

/-- Explicit expansion of `residuePrimeCofactorLogOne` for any `DecidableEq` instance. -/
theorem residuePrimeCofactorLogOne_def {Q : ℕ} [DecidableEq (DirichletCharacter ℂ Q)]
    (B : Finset (ZMod Q)ˣ) :
    residuePrimeCofactorLogOne Q B =
      (Q.totient : ℂ)⁻¹ *
        (residuePrimeCorrectionLog Q B 1 +
          (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ)⁻¹) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
            residueCharSum Q B χ * eulerLogAtOne χ) := by
  rw [residuePrimeCofactorLogOne]; congr 2
  exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

/-- `residuePrimeCofactorLogOne Q B` is purely real. -/
theorem im_residuePrimeCofactorLogOne {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ) :
    (residuePrimeCofactorLogOne Q B).im = 0 := by
  classical
  rw [residuePrimeCofactorLogOne_def]
  have hconj_corr : starRingEnd ℂ (residuePrimeCorrectionLog Q B 1) =
      residuePrimeCorrectionLog Q B 1 :=
    Complex.conj_eq_iff_im.mpr (by
      simpa only [Complex.ofReal_one] using
        im_residuePrimeCorrectionLog_ofReal B (σ := 1) (by norm_num))
  have hconj_primes :
      starRingEnd ℂ (∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ)⁻¹)) =
        ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ)⁻¹) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lt : ‖((p : ℂ)⁻¹)‖ < 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt)
    rw [conj_log_one_sub_of_norm_lt_one hp_lt, map_inv₀, Complex.conj_natCast]
  have hconj_chars :
      starRingEnd ℂ (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
          residueCharSum Q B χ * eulerLogAtOne χ) =
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
          residueCharSum Q B χ * eulerLogAtOne χ := by
    rw [map_sum]
    refine Finset.sum_bij (fun χ _ ↦ χ⁻¹)
      (fun _ hχ ↦ Finset.mem_erase.mpr
        ⟨inv_ne_one.mpr (Finset.mem_erase.mp hχ).1, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun χ hχ ↦ ⟨χ⁻¹, Finset.mem_erase.mpr
        ⟨inv_ne_one.mpr (Finset.mem_erase.mp hχ).1, Finset.mem_univ _⟩, inv_inv χ⟩)
      fun χ hχ ↦ by
        rw [map_mul, ← residueCharSum_inv, ← eulerLogAtOne_inv (Finset.mem_erase.mp hχ).1]
  refine Complex.conj_eq_iff_im.mp ?_
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_add, map_add, map_mul, Complex.conj_natCast,
    hconj_corr, hconj_primes, hconj_chars]

/-- The positive real limiting value $G_B(1) = \lim_{\sigma \to 1^+} G_B(\sigma)$ of the
Selberg--Delange cofactor for integers with prime factors in `B`. -/
noncomputable def residuePrimeCofactorOne (Q : ℕ) (B : Finset (ZMod Q)ˣ) : ℝ :=
  Real.exp (residuePrimeCofactorLogOne Q B).re

/-- Defining formula for `DirichletCharacter.residuePrimeCofactorOne`. -/
theorem residuePrimeCofactorOne_def (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    residuePrimeCofactorOne Q B = Real.exp (residuePrimeCofactorLogOne Q B).re := by rfl

/-- `residuePrimeCofactorOne Q B` is strictly positive. -/
theorem residuePrimeCofactorOne_pos (Q : ℕ) (B : Finset (ZMod Q)ˣ) :
    0 < residuePrimeCofactorOne Q B := Real.exp_pos _

/-- General-`B` exponential identity `(residuePrimeCofactorOne Q B : ℂ) =
Complex.exp (residuePrimeCofactorLogOne Q B)`. -/
theorem ofReal_residuePrimeCofactorOne {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ) :
    (residuePrimeCofactorOne Q B : ℂ) = Complex.exp (residuePrimeCofactorLogOne Q B) := by
  rw [residuePrimeCofactorOne_def, Complex.ofReal_exp]
  congr 1; apply Complex.ext <;> simp [im_residuePrimeCofactorLogOne B]

private lemma tendsto_finset_sum_aux {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {g : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Right-hand limit of `residuePrimeCofactor Q B σ` as `σ → 1⁺` equals
`residuePrimeCofactorOne Q B`. -/
theorem tendsto_residuePrimeCofactor_one {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ) :
    Tendsto (fun σ : ℝ ↦ residuePrimeCofactor Q B (σ : ℂ))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (residuePrimeCofactorOne Q B : ℂ)) := by
  classical
  rw [ofReal_residuePrimeCofactorOne B, residuePrimeCofactorLogOne_def B]
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcorr := tendsto_comp_ofReal_one hopen (by norm_num : (1 : ℝ) / 2 < (1 : ℂ).re)
    (differentiableOn_residuePrimeCorrectionLog B)
  have hprimes :
      Tendsto (fun σ : ℝ ↦ ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))))
        (nhdsWithin (1 : ℝ) (Set.Ioi 1))
        (nhds (∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ)⁻¹))) := by
    refine tendsto_finset_sum_aux _ fun p hp ↦ ?_
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.log (1 - (p : ℂ) ^ (-w)))
        {s : ℂ | 1 / 2 < s.re} := fun w hw ↦ by
      have hw0 : 0 < w.re := by have : (1 : ℝ) / 2 < w.re := hw; linarith
      simpa only [one_mul] using
        (differentiableAt_log_one_sub_mul_cpow 1 (by simp) ⟨p, (Nat.mem_primeFactors.mp hp).1⟩
          hw0).differentiableWithinAt
    simpa only [Complex.cpow_neg_one] using
      tendsto_comp_ofReal_one hopen (by norm_num : (1 : ℝ) / 2 < (1 : ℂ).re) hdiff
  have hchars :
      Tendsto (fun σ : ℝ ↦ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
          residueCharSum Q B χ * LSeries χ.eulerLogCoeff (σ : ℂ))
        (nhdsWithin (1 : ℝ) (Set.Ioi 1))
        (nhds (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
          residueCharSum Q B χ * eulerLogAtOne χ)) :=
    tendsto_finset_sum_aux _ fun χ hχ ↦
      (tendsto_LSeries_eulerLogCoeff_one (Finset.mem_erase.mp hχ).1).const_mul _
  have hexp :=
    (((hcorr.add (hprimes.const_mul (B.card : ℂ))).add hchars).const_mul (Q.totient : ℂ)⁻¹).cexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  exact (residuePrimeCofactor_eq_exp_of_one_lt_re B (by simpa using hσ)).symm

/-- Any function continuous at `1` that agrees with `residuePrimeCofactor Q B` on `1 < s.re`
evaluates to `(residuePrimeCofactorOne Q B : ℂ)` at `s = 1`. -/
theorem eq_residuePrimeCofactorOne_of_continuousAt {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ)
    {H : ℂ → ℂ} (hcont : ContinuousAt H 1)
    (heq : ∀ s : ℂ, 1 < s.re → H s = residuePrimeCofactor Q B s) :
    H 1 = (residuePrimeCofactorOne Q B : ℂ) := by
  have hcont1 : ContinuousAt H ((1 : ℝ) : ℂ) := by simpa only [Complex.ofReal_one] using hcont
  have hcont' : ContinuousAt (fun σ : ℝ ↦ H (σ : ℂ)) (1 : ℝ) :=
    hcont1.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
  have ht1 : Tendsto (fun σ : ℝ ↦ H (σ : ℂ)) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (H 1)) := by
    simpa only [Complex.ofReal_one] using hcont'.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun σ : ℝ ↦ H (σ : ℂ)) (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      (nhds (residuePrimeCofactorOne Q B : ℂ)) := by
    refine (tendsto_residuePrimeCofactor_one B).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact (heq (σ : ℂ) (by simpa using hσ)).symm
  exact tendsto_nhds_unique ht1 ht2

/-- **Holomorphic continuation of `residuePrimeCofactor Q B` across `Re(s) = 1`**: there exists an
open neighborhood `Ω` of `{s : ℂ | 1 ≤ s.re}` and a nonvanishing holomorphic function `H` on `Ω`
agreeing with `residuePrimeCofactor Q B` on `1 < s.re` and satisfying
`H 1 = (residuePrimeCofactorOne Q B : ℂ)`. -/
theorem exists_differentiableOn_residuePrimeCofactor {Q : ℕ} [NeZero Q] (B : Finset (ZMod Q)ˣ) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ {s : ℂ | 1 ≤ s.re} ⊆ Ω ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H Ω ∧ (∀ s ∈ Ω, H s ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → H s = residuePrimeCofactor Q B s) ∧
      H 1 = (residuePrimeCofactorOne Q B : ℂ) := by
  classical
  let E : Finset (DirichletCharacter ℂ Q) := Finset.univ.erase 1
  have hex (χ : E) : ∃ ΩF : Set ℂ × (ℂ → ℂ),
      IsOpen ΩF.1 ∧ {s : ℂ | 1 ≤ s.re} ⊆ ΩF.1 ∧ DifferentiableOn ℂ ΩF.2 ΩF.1 ∧
      ∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.val.eulerLogCoeff s (ΩF.2 s) := by
    obtain ⟨Ωχ, hΩχ, hcov, Fχ, hFd, _, hFeq⟩ :=
      χ.val.exists_differentiableOn_exp_eq_LFunction (Finset.mem_erase.mp χ.property).1
    exact ⟨⟨Ωχ, Fχ⟩, hΩχ, hcov, hFd, hFeq⟩
  choose ΩF hΩF_open hΩF_cov hΩF_diff hΩF_eq using hex
  let Ω : Set ℂ := {s : ℂ | 1 / 2 < s.re} ∩ ⋂ χ : E, (ΩF χ).1
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_iInter_of_finite fun χ ↦ hΩF_open χ)
  have hΩ_cov : {s : ℂ | 1 ≤ s.re} ⊆ Ω := fun s hs ↦ by
    have hs' : (1 : ℝ) ≤ s.re := hs
    exact ⟨by change (1 : ℝ) / 2 < s.re; linarith, Set.mem_iInter.mpr fun χ ↦ hΩF_cov χ hs⟩
  let H : ℂ → ℂ := fun s ↦ Complex.exp ((Q.totient : ℂ)⁻¹ *
    (residuePrimeCorrectionLog Q B s +
      (B.card : ℂ) * ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s)) +
      ∑ χ : E, residueCharSum Q B χ.val * (ΩF χ).2 s))
  have hH_diff : DifferentiableOn ℂ H Ω := by
    refine DifferentiableOn.cexp (DifferentiableOn.const_mul ?_ _)
    have h1 : DifferentiableOn ℂ (residuePrimeCorrectionLog Q B) Ω :=
      (differentiableOn_residuePrimeCorrectionLog B).mono Set.inter_subset_left
    have h2 : DifferentiableOn ℂ (fun s ↦ (B.card : ℂ) *
        ∑ p ∈ Q.primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))) Ω := by
      refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun p hp s hs ↦ ?_) _
      have hs0 : 0 < s.re := by have : (1 : ℝ) / 2 < s.re := hs.1; linarith
      simpa only [one_mul] using (differentiableAt_log_one_sub_mul_cpow 1 (by simp)
        ⟨p, (Nat.mem_primeFactors.mp hp).1⟩ hs0).differentiableWithinAt
    have h3 : DifferentiableOn ℂ (fun s ↦ ∑ χ : E, residueCharSum Q B χ.val * (ΩF χ).2 s) Ω :=
      DifferentiableOn.fun_sum fun χ _ ↦
        ((hΩF_diff χ).mono (Set.inter_subset_right.trans (Set.iInter_subset _ χ))).const_mul _
    exact (h1.add h2).add h3
  have hH_eq : ∀ s : ℂ, 1 < s.re → H s = residuePrimeCofactor Q B s := fun s hs ↦ by
    rw [residuePrimeCofactor_eq_exp_of_one_lt_re B hs]; dsimp only [H]; congr 3
    rw [← Finset.sum_attach E (fun χ ↦ residueCharSum Q B χ * LSeries χ.eulerLogCoeff s)]
    exact Finset.sum_congr rfl fun χ _ ↦ by rw [(hΩF_eq χ s hs).LSeries_eq]
  have hH_one : H 1 = (residuePrimeCofactorOne Q B : ℂ) :=
    eq_residuePrimeCofactorOne_of_continuousAt B
      (hH_diff.continuousOn.continuousAt (hΩ_open.mem_nhds (hΩ_cov (by simp)))) hH_eq
  exact ⟨Ω, hΩ_open, hΩ_cov, H, hH_diff, fun _ _ ↦ Complex.exp_ne_zero _, hH_eq, hH_one⟩

/-- **Integer-exponent $\varphi(Q)$-th power factorization of `residuePrimeCofactor` on
`1 < s.re`**: when `residueCharSum Q B χ = (c χ : ℂ)` for all `χ`,
$G_B(s)^{\varphi(Q)} = A_B(s) \prod_{p \mid Q} (1 - p^{-s})^{|B|} \prod_{\chi \neq 1}
L(s, \chi)^{c(\chi)}$. -/
theorem residuePrimeCofactor_pow_totient_eq_of_one_lt_re {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ)
    (c : DirichletCharacter ℂ Q → ℤ) (hc : ∀ χ, residueCharSum Q B χ = (c χ : ℂ))
    {s : ℂ} (hs : 1 < s.re) :
    residuePrimeCofactor Q B s ^ Q.totient =
      residuePrimeCorrection Q B s *
        (∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-s)) ^ B.card) *
        ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), (χ.LFunction s) ^ (c χ) := by
  have hφ : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  rw [residuePrimeCofactor_eq_exp_of_one_lt_re B hs, ← Complex.exp_natCast_mul,
    mul_inv_cancel_left₀ hφ, Complex.exp_add, Complex.exp_add, ← residuePrimeCorrection_def,
    Finset.mul_sum, Complex.exp_sum, Complex.exp_sum]
  congr 1
  · congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hne : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
      simpa only [one_mul] using
        one_sub_mul_cpow_ne_zero 1 (by simp) ⟨p, (Nat.mem_primeFactors.mp hp).1⟩ (by linarith)
    rw [Complex.exp_natCast_mul, Complex.exp_log hne]
  · refine Finset.prod_congr rfl fun χ _ ↦ ?_
    rw [hc χ, Complex.exp_intCast_mul, χ.exp_LSeries_eulerLogCoeff hs]

/-- **Integer-exponent $\varphi(Q)$-th power factorization of `residuePrimeCofactorOne`**:
when `residueCharSum Q B χ = (c χ : ℂ)` for all `χ`,
$G_B(1)^{\varphi(Q)} = A_B(1) \prod_{p \mid Q} (1 - p^{-1})^{|B|} \prod_{\chi \neq 1}
L(1, \chi)^{c(\chi)}$. -/
theorem residuePrimeCofactorOne_pow_totient_eq {Q : ℕ} [NeZero Q]
    [DecidableEq (DirichletCharacter ℂ Q)] (B : Finset (ZMod Q)ˣ)
    (c : DirichletCharacter ℂ Q → ℤ) (hc : ∀ χ, residueCharSum Q B χ = (c χ : ℂ)) :
    (residuePrimeCofactorOne Q B : ℂ) ^ Q.totient =
      residuePrimeCorrection Q B 1 *
        (∏ p ∈ Q.primeFactors, (1 - (p : ℂ)⁻¹) ^ B.card) *
        ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), (χ.LFunction 1) ^ (c χ) := by
  have hφ : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  rw [ofReal_residuePrimeCofactorOne B, residuePrimeCofactorLogOne_def B, ← Complex.exp_natCast_mul,
    mul_inv_cancel_left₀ hφ, Complex.exp_add, Complex.exp_add, ← residuePrimeCorrection_def,
    Finset.mul_sum, Complex.exp_sum, Complex.exp_sum]
  congr 1
  · congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hne : 1 - (p : ℂ)⁻¹ ≠ 0 := by
      have hp1 : (p : ℂ) ≠ 1 := by exact_mod_cast hp_prime.one_lt.ne'
      intro h
      have hinv : (p : ℂ)⁻¹ = 1 := (sub_eq_zero.mp h).symm
      exact hp1 (by simpa [hinv] using (inv_inv (p : ℂ)).symm)
    rw [Complex.exp_natCast_mul, Complex.exp_log hne]
  · refine Finset.prod_congr rfl fun χ hχ ↦ ?_
    rw [hc χ, Complex.exp_intCast_mul, exp_eulerLogAtOne (Finset.mem_erase.mp hχ).1]

/-! ### 5. Concrete Non-Vacuity Witness (`Q = 4`, `B = {1}`) -/

/-- Concrete intended-domain non-vacuity check at modulus `Q = 4` and `B = {1}`:
`5 ∈ residuePrimeSet 4 {1}`, `3 ∉ residuePrimeSet 4 {1}`, `residueCharSum 4 {1} χ = 1` for every
character `χ`, `residuePrimeCorrection 4 {1} 1 ≠ 0`, and `0 < residuePrimeCofactorOne 4 {1}`. -/
theorem residuePrimeSet_four_one_witness :
    5 ∈ residuePrimeSet 4 {(1 : (ZMod 4)ˣ)} ∧
      3 ∉ residuePrimeSet 4 {(1 : (ZMod 4)ˣ)} ∧
      (∀ χ : DirichletCharacter ℂ 4, residueCharSum 4 {(1 : (ZMod 4)ˣ)} χ = 1) ∧
      residuePrimeCorrection 4 {(1 : (ZMod 4)ˣ)} 1 ≠ 0 ∧
      0 < residuePrimeCofactorOne 4 {(1 : (ZMod 4)ˣ)} := by
  refine ⟨?_, ?_, ?_, residuePrimeCorrection_ne_zero 4 {1} 1,
    residuePrimeCofactorOne_pos 4 {1}⟩
  · rw [prime_mem_residuePrimeSet_iff (by decide : Nat.Prime 5)]
    exact ⟨1, Finset.mem_singleton_self 1, by decide⟩
  · rw [prime_mem_residuePrimeSet_iff (by decide : Nat.Prime 3)]
    rintro ⟨u, hu, heq⟩
    rw [Finset.mem_singleton.mp hu] at heq
    exact absurd heq (by decide)
  · intro χ; rw [residueCharSum_def, Finset.sum_singleton]; simp

end DirichletCharacter
