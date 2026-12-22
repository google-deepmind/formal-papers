module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanSum

import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Arithmetic and Exponential Ramanujan Sums and Cyclotomic Galois Integrality

This module factors the Möbius-divisor Ramanujan sum `PaperLib.Nat.ramanujanSum` onto the
canonical carrier `ArithmeticFunction.ramanujanSum`, defines the complex exponential sums
`PaperLib.Complex.fullExpSum` and `PaperLib.Complex.ramanujanExpSum`, proves divisor-sum
partitions, gcd-fiber bijections, prime evaluations, and **Kluyver's identity**
`PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum`, and deduces Galois rationality and integrality
criteria for $P \in \mathbb{Z}[X]$ at $(e^{2\pi i / m})^a$.

## Main declarations

- `PaperLib.Nat.ramanujanSum`, `PaperLib.Nat.ramanujanSum_eq_arithmeticFunction`,
  `PaperLib.Nat.sum_divisors_ramanujanSum`: Möbius-divisor Ramanujan sum factored onto
  `ArithmeticFunction.ramanujanSum` and its divisor-sum identity.
- `PaperLib.Nat.bijOn_mul_div_coprime_filter`, `PaperLib.Nat.image_mul_div_coprime_filter`,
  `PaperLib.Complex.exp_two_pi_I_div_pow_mul_div`,
  `PaperLib.Complex.sum_fiber_div_gcd_eq_ramanujanExpSum`: gcd-fiber bijection and exponential
  summand reduction.
- `PaperLib.Complex.fullExpSum`, `PaperLib.Complex.ramanujanExpSum`,
  `PaperLib.Complex.sum_divisors_ramanujanExpSum`, `PaperLib.Complex.ramanujanExpSum_prime`,
  `PaperLib.Complex.ramanujanExpSum_eq_ramanujanSum`,
  `PaperLib.Complex.ramanujanExpSum_mem_range_intCast`: exponential Ramanujan sums and Kluyver's
  identity.
- `PaperLib.IsIntegral.aeval`,
  `PaperLib.RingHom.mem_range_intCast_of_mem_range_ratCast_of_isIntegral`,
  `PaperLib.Complex.isIntegral_exp_two_pi_I_div`,
  `PaperLib.Complex.isIntegral_exp_two_pi_I_div_pow`,
  `PaperLib.Complex.isIntegral_aeval_exp_two_pi_I_div_pow`,
  `PaperLib.Complex.sum_coprime_aeval_exp_pow_eq_sum_support_ramanujanExpSum`,
  `PaperLib.Complex.mem_range_ratCast_of_forall_coprime_aeval_exp_pow_eq`,
  `PaperLib.Complex.mem_range_intCast_of_forall_coprime_aeval_exp_pow_eq`: cyclotomic Galois
  rationality and integrality criteria.

## References

* Ellen Eischen, Stephan Ramon Garcia, *A Gallery of Gaussian Periods*, arXiv:2012.10015 (2020)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section ArithmeticRamanujanSum

open scoped ArithmeticFunction.Moebius

namespace Nat

/-- The **arithmetic Möbius-divisor Ramanujan sum**
$c_m^{\mathrm{div}}(r) = \sum_{d \mid \gcd(m, r)} d\,\mu(m / d) \in \mathbb{Z}$,
defined via the canonical carrier `ArithmeticFunction.ramanujanSum r m`. -/
@[expose] def ramanujanSum (m r : ℕ) : ℤ := ArithmeticFunction.ramanujanSum r m

/-- Definitional unfolding of `Nat.ramanujanSum`. -/
lemma ramanujanSum_def (m r : ℕ) :
    ramanujanSum m r = ∑ d ∈ (m.gcd r).divisors, (d : ℤ) * μ (m / d) :=
  ArithmeticFunction.ramanujanSum_apply r m

/-- Canonical identification of `PaperLib.Nat.ramanujanSum m r` with
`ArithmeticFunction.ramanujanSum r m`. -/
lemma ramanujanSum_eq_arithmeticFunction (m r : ℕ) :
    ramanujanSum m r = ArithmeticFunction.ramanujanSum r m := rfl

/-- At modulus $m = 0$, `Nat.ramanujanSum 0 r = 0`. -/
@[simp, grind =]
theorem ramanujanSum_zero_left (r : ℕ) : ramanujanSum 0 r = 0 :=
  ArithmeticFunction.map_zero

/-- At modulus $m = 1$, `Nat.ramanujanSum 1 r = 1`. -/
@[simp, grind =]
theorem ramanujanSum_one_left (r : ℕ) : ramanujanSum 1 r = 1 :=
  ArithmeticFunction.ramanujanSum_one_left r

/-- At frequency $r = 1$, `Nat.ramanujanSum m 1 = μ m`. -/
@[simp, grind =]
theorem ramanujanSum_one_right (m : ℕ) : ramanujanSum m 1 = μ m :=
  ArithmeticFunction.ramanujanSum_one_right m

/-- **Divisor-sum identity for `Nat.ramanujanSum`**: for $m \ne 0$ and any $r \in \mathbb{N}$,
$\sum_{d \mid m} c_d^{\mathrm{div}}(r)$ equals $m$ if $m \mid r$ and $0$ otherwise. -/
theorem sum_divisors_ramanujanSum {m : ℕ} (hm : m ≠ 0) (r : ℕ) :
    ∑ d ∈ m.divisors, ramanujanSum d r = if m ∣ r then (m : ℤ) else 0 := by
  rcases eq_or_ne m 0 with rfl | _
  · exact absurd rfl hm
  · exact ArithmeticFunction.sum_divisors_ramanujanSum r m

/-- At frequency $0$, `Nat.ramanujanSum` evaluates to Euler's totient $\varphi(m)$ for all
$m \in \mathbb{N}$. -/
@[simp, grind =]
theorem ramanujanSum_zero_right (m : ℕ) : ramanujanSum m 0 = (m.totient : ℤ) :=
  ArithmeticFunction.ramanujanSum_zero_right m

end Nat

end ArithmeticRamanujanSum

section ExponentialRamanujanSums

open Finset Polynomial
open scoped Real ArithmeticFunction.Moebius

namespace IsIntegral

/-- If $z \in R$ is integral over $A$ and $P \in A[X]$, then `Polynomial.aeval z P` is integral
over $A$. -/
theorem aeval {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {z : R}
    (hz : _root_.IsIntegral A z) (P : A[X]) :
    _root_.IsIntegral A (Polynomial.aeval z P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial k _ => rw [aeval_monomial]; exact isIntegral_algebraMap.mul (hz.pow k)

end IsIntegral

namespace RingHom

/-- Any ring homomorphism commutes with `Polynomial.aeval` on $P \in \mathbb{Z}[X]$. -/
theorem map_aeval_int {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : R) (P : ℤ[X]) :
    f (aeval r P) = aeval (f r) P := by
  rw [aeval_def, aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]

/-- In a nontrivial $\mathbb{Q}$-algebra $R$, any $z \in \mathrm{im}(\mathbb{Q} \to R)$ integral
over $\mathbb{Z}$ lies in $\mathrm{im}(\mathbb{Z} \to R)$. -/
theorem mem_range_intCast_of_mem_range_ratCast_of_isIntegral {R : Type*} [CommRing R]
    [Nontrivial R] [Algebra ℚ R] {z : R}
    (hrat : z ∈ (algebraMap ℚ R).range) (hint : _root_.IsIntegral ℤ z) :
    z ∈ (Int.castRingHom R).range := by
  obtain ⟨r, rfl⟩ := hrat
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  rw [← aeval_def] at hp_eval
  have hp_rat : aeval r p = 0 :=
    (algebraMap ℚ R).injective (by rw [map_aeval_int (algebraMap ℚ R), hp_eval, map_zero])
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.integer_of_integral ⟨p, hp_monic, hp_rat⟩
  exact ⟨k, by simp [← hk]⟩

end RingHom

namespace Nat

private lemma mul_mem_filter_div_gcd_eq {m d b : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hb : b ∈ (Icc 1 d).filter (·.Coprime d)) :
    (m / d) * b ∈ (Icc 1 m).filter (fun a ↦ m / a.gcd m = d) := by
  rw [mem_filter, mem_Icc] at hb ⊢
  have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_dvd_of_pos hd hm)
  have hqm : (m / d) * d = m := Nat.div_mul_cancel hd
  have hgcd : ((m / d) * b).gcd m = m / d := by
    calc ((m / d) * b).gcd m = ((m / d) * b).gcd ((m / d) * d) := by rw [hqm]
      _ = (m / d) * b.gcd d := Nat.gcd_mul_left (m / d) b d
      _ = m / d := by rw [hb.2.gcd_eq_one, mul_one]
  exact ⟨⟨(Nat.le_mul_of_pos_left _ hq_pos).trans' hb.1.1,
    (Nat.mul_le_mul_left _ hb.1.2).trans_eq hqm⟩, by rw [hgcd, Nat.div_div_self hd hm.ne']⟩

private lemma mul_div_cancel_of_div_gcd_eq {m d a : ℕ} (hm : 0 < m)
    (ha : a ∈ (Icc 1 m).filter (fun a ↦ m / a.gcd m = d)) :
    (m / d) * (a / (m / d)) = a := by
  rw [mem_filter] at ha
  have hq_eq : m / d = a.gcd m := by rw [← ha.2, Nat.div_div_self (Nat.gcd_dvd_right a m) hm.ne']
  exact Nat.mul_div_cancel' (hq_eq ▸ Nat.gcd_dvd_left a m)

private lemma div_mem_filter_coprime_of_div_gcd_eq {m d a : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (ha : a ∈ (Icc 1 m).filter (fun a ↦ m / a.gcd m = d)) :
    a / (m / d) ∈ (Icc 1 d).filter (·.Coprime d) := by
  have hmul := mul_div_cancel_of_div_gcd_eq hm ha
  rw [mem_filter, mem_Icc] at ha ⊢
  have hg_pos : 0 < a.gcd m := Nat.gcd_pos_of_pos_right a hm
  have hq_eq : m / d = a.gcd m := by rw [← ha.2, Nat.div_div_self (Nat.gcd_dvd_right a m) hm.ne']
  have hqm : (m / d) * d = m := Nat.div_mul_cancel hd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; omega
  · exact Nat.le_of_mul_le_mul_left (by rw [hmul, hqm]; exact ha.1.2) (hq_eq ▸ hg_pos)
  · rw [Nat.coprime_iff_gcd_eq_one, hq_eq, ← ha.2,
      Nat.gcd_div (Nat.gcd_dvd_left a m) (Nat.gcd_dvd_right a m), Nat.div_self hg_pos]

/-- For $m > 0$ and $d \mid m$, multiplication by $m / d$ bijects
$\{b \in [1, d] : \gcd(b, d) = 1\}$ onto $\{a \in [1, m] : m / \gcd(a, m) = d\}$. -/
theorem bijOn_mul_div_coprime_filter {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    Set.BijOn (fun b ↦ (m / d) * b) ↑((Icc 1 d).filter (·.Coprime d))
      ↑((Icc 1 m).filter (fun a ↦ m / a.gcd m = d)) := by
  have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_dvd_of_pos hd hm)
  refine ⟨fun b hb ↦ mem_coe.mpr (mul_mem_filter_div_gcd_eq hm hd (mem_coe.mp hb)),
    fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq_pos h, fun a ha ↦ ?_⟩
  exact ⟨a / (m / d), mem_coe.mpr (div_mem_filter_coprime_of_div_gcd_eq hm hd (mem_coe.mp ha)),
    mul_div_cancel_of_div_gcd_eq hm (mem_coe.mp ha)⟩

/-- For $m > 0$ and $d \mid m$, the image of $\{b \in [1, d] : \gcd(b, d) = 1\}$ under
$b \mapsto (m / d) b$ equals $\{a \in [1, m] : m / \gcd(a, m) = d\}$. -/
theorem image_mul_div_coprime_filter {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    ((Icc 1 d).filter (·.Coprime d)).image ((m / d) * ·) =
      (Icc 1 m).filter (fun a ↦ m / a.gcd m = d) := by
  rw [← coe_inj, coe_image]
  exact (bijOn_mul_div_coprime_filter hm hd).image_eq

end Nat

namespace Complex

open _root_.Complex

/-- The **complete exponential sum** $S_m(r) = \sum_{a=1}^m e^{2\pi i a r / m}$ on $[1, m]$. -/
noncomputable def fullExpSum (m r : ℕ) : ℂ :=
  ∑ a ∈ Icc 1 m, exp (2 * π * I / m) ^ (a * r)

/-- Definitional unfolding of `PaperLib.Complex.fullExpSum`. -/
lemma fullExpSum_def (m r : ℕ) :
    fullExpSum m r = ∑ a ∈ Icc 1 m, exp (2 * π * I / m) ^ (a * r) := by rfl

/-- The **exponential Ramanujan sum**
$c_m(r) = \sum_{a \in [1, m],\, \gcd(a, m) = 1} e^{2\pi i a r / m}$. -/
noncomputable def ramanujanExpSum (m r : ℕ) : ℂ :=
  ∑ a ∈ (Icc 1 m).filter (·.Coprime m), exp (2 * π * I / m) ^ (a * r)

/-- Definitional unfolding of `PaperLib.Complex.ramanujanExpSum`. -/
lemma ramanujanExpSum_def (m r : ℕ) :
    ramanujanExpSum m r =
      ∑ a ∈ (Icc 1 m).filter (·.Coprime m), exp (2 * π * I / m) ^ (a * r) := by rfl

/-- At modulus $m = 0$, `PaperLib.Complex.fullExpSum 0 r = 0`. -/
@[simp, grind =]
theorem fullExpSum_zero_left (r : ℕ) : fullExpSum 0 r = 0 := by simp [fullExpSum_def]

/-- At modulus $m = 1$, `PaperLib.Complex.fullExpSum 1 r = 1`. -/
@[simp, grind =]
theorem fullExpSum_one_left (r : ℕ) : fullExpSum 1 r = 1 := by
  simp [fullExpSum_def, exp_two_pi_mul_I]

/-- At frequency $r = 0$, `PaperLib.Complex.fullExpSum m 0 = m`. -/
@[simp, grind =]
theorem fullExpSum_zero_right (m : ℕ) : fullExpSum m 0 = ↑m := by simp [fullExpSum_def]

/-- At modulus $m = 0$, `PaperLib.Complex.ramanujanExpSum 0 r = 0`. -/
@[simp, grind =]
theorem ramanujanExpSum_zero_left (r : ℕ) : ramanujanExpSum 0 r = 0 := by simp [ramanujanExpSum_def]

/-- At modulus $m = 1$, `PaperLib.Complex.ramanujanExpSum 1 r = 1`. -/
@[simp, grind =]
theorem ramanujanExpSum_one_left (r : ℕ) : ramanujanExpSum 1 r = 1 := by
  simp [ramanujanExpSum_def, exp_two_pi_mul_I]

private lemma exp_two_pi_I_div_pow_self {m : ℕ} (hm : 0 < m) : exp (2 * π * I / m) ^ m = 1 :=
  (isPrimitiveRoot_exp m hm.ne').pow_eq_one

/-- For $m > 0$ and $r \in \mathbb{N}$, $(e^{2\pi i / m})^r = 1$ if and only if $m \mid r$. -/
theorem exp_two_pi_I_div_pow_eq_one_iff {m : ℕ} (hm : 0 < m) (r : ℕ) :
    exp (2 * π * I / m) ^ r = 1 ↔ m ∣ r := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, pow_mul, exp_two_pi_I_div_pow_self hm, one_pow]⟩
  rw [← exp_natCast_mul, exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2piI : (2 : ℂ) * π * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hmul : (r : ℂ) * (2 * π * I) = (m : ℂ) * (k : ℂ) * (2 * π * I) := by
    have hdiv : (r : ℂ) * (2 * π * I / m) * m = (r : ℂ) * (2 * π * I) := by
      rw [mul_assoc, div_mul_cancel₀ _ hmC]
    rw [← hdiv, hk]; ring
  have hZ : ((r : ℤ) : ℂ) = (((m : ℤ) * k : ℤ) : ℂ) := by
    push_cast
    exact mul_right_cancel₀ h2piI hmul
  exact Int.ofNat_dvd_left.mp ⟨k, Int.cast_injective hZ⟩

private lemma exp_two_pi_I_div_pow_mul_add_mul (m a r k : ℕ) :
    exp (2 * π * I / m) ^ (a * (r + k * m)) = exp (2 * π * I / m) ^ (a * r) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have h1 : exp (2 * π * I / m) ^ (a * (k * m)) = 1 := by
    rw [← mul_assoc, mul_comm (a * k) m, pow_mul,
      exp_two_pi_I_div_pow_self (Nat.pos_of_ne_zero hm0), one_pow]
  rw [mul_add, pow_add, h1, mul_one]

/-- Shifting the frequency by $k m$ preserves `Complex.fullExpSum`. -/
@[simp, grind =]
theorem fullExpSum_add_mul_right (m r k : ℕ) : fullExpSum m (r + k * m) = fullExpSum m r := by
  simp only [fullExpSum_def, exp_two_pi_I_div_pow_mul_add_mul]

/-- Shifting the frequency by $m$ preserves `Complex.fullExpSum`. -/
@[simp, grind =]
theorem fullExpSum_add_right (m r : ℕ) : fullExpSum m (r + m) = fullExpSum m r := by
  simpa using fullExpSum_add_mul_right m r 1

/-- The complete exponential sum $r \mapsto S_m(r)$ is $m$-periodic. -/
theorem fullExpSum_periodic (m : ℕ) : Function.Periodic (fullExpSum m) m := fullExpSum_add_right m

/-- Shifting the frequency by $k m$ preserves `Complex.ramanujanExpSum`. -/
@[simp, grind =]
theorem ramanujanExpSum_add_mul_right (m r k : ℕ) :
    ramanujanExpSum m (r + k * m) = ramanujanExpSum m r := by
  simp only [ramanujanExpSum_def, exp_two_pi_I_div_pow_mul_add_mul]

/-- Shifting the frequency by $m$ preserves `Complex.ramanujanExpSum`. -/
@[simp, grind =]
theorem ramanujanExpSum_add_right (m r : ℕ) : ramanujanExpSum m (r + m) = ramanujanExpSum m r := by
  simpa using ramanujanExpSum_add_mul_right m r 1

/-- The exponential Ramanujan sum $r \mapsto c_m(r)$ is $m$-periodic. -/
theorem ramanujanExpSum_periodic (m : ℕ) : Function.Periodic (ramanujanExpSum m) m :=
  ramanujanExpSum_add_right m

private lemma sum_Icc_pow_eq_ite_of_pow_eq_one {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    {ξ : R} (hξ : ξ ^ m = 1) [Decidable (ξ = 1)] :
    ∑ a ∈ Icc 1 m, ξ ^ a = if ξ = 1 then (m : R) else 0 := by
  split_ifs with h1
  · subst h1; simp
  · have hbij : ∑ a ∈ Icc 1 m, ξ ^ a = ξ * ∑ b ∈ range m, ξ ^ b := by
      rw [mul_sum]
      refine sum_bij (fun a _ ↦ a - 1) (fun a ha ↦ mem_range.mpr (by rw [mem_Icc] at ha; omega))
        (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [mem_Icc] at ha₁ ha₂; omega)
        (fun b hb ↦ ⟨b + 1, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hb; omega⟩, by omega⟩)
        (fun a ha ↦ by rw [← pow_succ', Nat.sub_add_cancel (mem_Icc.mp ha).1])
    have hgeom : (∑ b ∈ range m, ξ ^ b) * (ξ - 1) = 0 := by rw [geom_sum_mul, hξ, sub_self]
    rw [hbij, (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr h1), mul_zero]

/-- For $m > 0$ and $r \in \mathbb{N}$, `Complex.fullExpSum` equals $m$ if $m \mid r$ and $0$
otherwise. -/
theorem fullExpSum_eq_ite {m : ℕ} (hm : 0 < m) (r : ℕ) :
    fullExpSum m r = if m ∣ r then (m : ℂ) else 0 := by
  classical
  have hξm : (exp (2 * π * I / m) ^ r) ^ m = 1 := by
    rw [← pow_mul, mul_comm r m, pow_mul, exp_two_pi_I_div_pow_self hm, one_pow]
  have hsum : fullExpSum m r = ∑ a ∈ Icc 1 m, (exp (2 * π * I / m) ^ r) ^ a :=
    sum_congr rfl fun a _ ↦ by rw [← pow_mul, mul_comm r a]
  rw [hsum, sum_Icc_pow_eq_ite_of_pow_eq_one hξm]
  simp [exp_two_pi_I_div_pow_eq_one_iff hm r]

/-- If $m \mid r$, then `Complex.fullExpSum` satisfies $S_m(r) = m$. -/
theorem fullExpSum_of_dvd {m r : ℕ} (h : m ∣ r) : fullExpSum m r = (m : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm0 <;> simp [fullExpSum_eq_ite, Nat.pos_of_ne_zero, *]

/-- If $m \nmid r$, then `Complex.fullExpSum` vanishes: $S_m(r) = 0$. -/
theorem fullExpSum_of_not_dvd {m r : ℕ} (h : ¬ m ∣ r) : fullExpSum m r = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0 <;> simp [fullExpSum_eq_ite, Nat.pos_of_ne_zero, *]

/-- At frequency $r = m$, `Complex.fullExpSum m m = m`. -/
@[simp, grind =]
theorem fullExpSum_self (m : ℕ) : fullExpSum m m = (m : ℂ) := fullExpSum_of_dvd (dvd_refl m)

/-- For every $m, r \in \mathbb{N}$, `Complex.fullExpSum` lies in the range of
$\mathbb{Z} \to \mathbb{C}$. -/
theorem fullExpSum_mem_range_intCast (m r : ℕ) :
    fullExpSum m r ∈ (Int.castRingHom ℂ).range := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, by simp⟩
  rw [fullExpSum_eq_ite (Nat.pos_of_ne_zero hm0) r]
  split_ifs
  · exact ⟨m, by simp⟩
  · exact ⟨0, by simp⟩

/-- When $m \mid r$, `Complex.ramanujanExpSum` equals $\varphi(m)$ (including $m = 0$). -/
theorem ramanujanExpSum_of_dvd {m r : ℕ} (h : m ∣ r) :
    ramanujanExpSum m r = (m.totient : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · simp
  have h1 : exp (2 * π * I / m) ^ r = 1 := (exp_two_pi_I_div_pow_eq_one_iff hm r).mpr h
  have hfilter : (Icc 1 m).filter (·.Coprime m) = (range m).filter m.Coprime := by
    ext a
    simp only [mem_filter, mem_Icc, mem_range, Nat.coprime_comm]
    refine ⟨fun ⟨⟨_, ham⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨ham, hcop⟩ ↦ ⟨⟨?_, by omega⟩, hcop⟩⟩
    · rcases eq_or_lt_of_le ham with rfl | hlt
      · rw [Nat.coprime_self] at hcop; omega
      · exact hlt
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [Nat.coprime_zero_right] at hcop; omega
      · omega
  rw [ramanujanExpSum_def]
  have hsum : ∑ a ∈ (Icc 1 m).filter (·.Coprime m), exp (2 * π * I / m) ^ (a * r) =
      ∑ _a ∈ (Icc 1 m).filter (·.Coprime m), (1 : ℂ) :=
    sum_congr rfl fun a _ ↦ by rw [mul_comm a r, pow_mul, h1, one_pow]
  rw [hsum, sum_const, hfilter, ← Nat.totient_eq_card_coprime, nsmul_eq_mul, mul_one]

/-- At frequency $r = 0$, `Complex.ramanujanExpSum m 0 = m.totient`. -/
@[simp, grind =]
theorem ramanujanExpSum_zero_right (m : ℕ) : ramanujanExpSum m 0 = (m.totient : ℂ) :=
  ramanujanExpSum_of_dvd (dvd_zero m)

/-- At frequency $r = m$, `Complex.ramanujanExpSum m m = m.totient`. -/
@[simp, grind =]
theorem ramanujanExpSum_self (m : ℕ) : ramanujanExpSum m m = (m.totient : ℂ) :=
  ramanujanExpSum_of_dvd (dvd_refl m)

private lemma div_gcd_mem_divisors {m : ℕ} (hm : 0 < m) (a : ℕ) : m / a.gcd m ∈ m.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a m), hm.ne'⟩

/-- For $m > 0$, $d \mid m$, and $b, r \in \mathbb{N}$,
$(e^{2\pi i / m})^{((m / d) b) r} = (e^{2\pi i / d})^{b r}$. -/
theorem exp_two_pi_I_div_pow_mul_div {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (b r : ℕ) :
    exp (2 * π * I / m) ^ (((m / d) * b) * r) = exp (2 * π * I / d) ^ (b * r) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) hd_pos
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hq0 : ((m / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hqmC : ((m / d : ℕ) : ℂ) * (d : ℂ) = (m : ℂ) := by exact_mod_cast Nat.div_mul_cancel hd
  rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1
  rw [← hqmC]; push_cast; field_simp

/-- For $m > 0$, $d \mid m$, and $r \in \mathbb{N}$, summing $(e^{2\pi i / m})^{a r}$ over the
gcd fiber $\{a \in [1, m] : m / \gcd(a, m) = d\}$ equals $c_d(r)$. -/
theorem sum_fiber_div_gcd_eq_ramanujanExpSum {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (r : ℕ) :
    ∑ a ∈ (Icc 1 m).filter (fun a ↦ m / a.gcd m = d), exp (2 * π * I / m) ^ (a * r) =
      ramanujanExpSum d r := by
  have hbij := Nat.bijOn_mul_div_coprime_filter hm hd
  rw [← Nat.image_mul_div_coprime_filter hm hd, sum_image hbij.injOn, ramanujanExpSum_def]
  exact sum_congr rfl fun b _ ↦ exp_two_pi_I_div_pow_mul_div hm hd b r

/-- Divisor-sum decomposition of `Complex.fullExpSum`: for $m > 0$,
$\sum_{d \mid m} c_d(r) = S_m(r)$. -/
theorem sum_divisors_ramanujanExpSum {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ∑ d ∈ m.divisors, ramanujanExpSum d r = fullExpSum m r := by
  have hfib := sum_fiberwise_of_maps_to
    (fun a (_ : a ∈ Icc 1 m) ↦ div_gcd_mem_divisors hm a)
    (fun a ↦ exp (2 * π * I / m) ^ (a * r))
  rw [fullExpSum_def, ← hfib]
  exact sum_congr rfl fun d hd ↦
    (sum_fiber_div_gcd_eq_ramanujanExpSum hm (Nat.dvd_of_mem_divisors hd) r).symm

/-- Recurrence expressing `Complex.ramanujanExpSum` at modulus $m > 0$ in terms of
`Complex.fullExpSum` and the sum over proper divisors of $m$. -/
theorem ramanujanExpSum_eq_sub_sum_properDivisors {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ramanujanExpSum m r = fullExpSum m r - ∑ d ∈ m.properDivisors, ramanujanExpSum d r := by
  have hdiv := sum_divisors_ramanujanExpSum hm r
  rw [← Nat.cons_self_properDivisors hm.ne', sum_cons] at hdiv
  exact eq_sub_of_add_eq hdiv

/-- For a prime $p$ dividing $r$, `Complex.ramanujanExpSum` satisfies $c_p(r) = p - 1$. -/
theorem ramanujanExpSum_prime_of_dvd {p r : ℕ} (hp : p.Prime) (h : p ∣ r) :
    ramanujanExpSum p r = ↑p - 1 := by
  rw [ramanujanExpSum_eq_sub_sum_properDivisors hp.pos r, fullExpSum_of_dvd h,
    Nat.Prime.properDivisors hp, sum_singleton, ramanujanExpSum_one_left]

/-- For a prime $p$ not dividing $r$, `Complex.ramanujanExpSum` satisfies $c_p(r) = -1$. -/
theorem ramanujanExpSum_prime_of_not_dvd {p r : ℕ} (hp : p.Prime) (h : ¬ p ∣ r) :
    ramanujanExpSum p r = -1 := by
  rw [ramanujanExpSum_eq_sub_sum_properDivisors hp.pos r, fullExpSum_of_not_dvd h,
    Nat.Prime.properDivisors hp, sum_singleton, ramanujanExpSum_one_left, zero_sub]

/-- For a prime $p$ and any $r \in \mathbb{N}$, $c_p(r)$ equals $p - 1$ if $p \mid r$ and $-1$
otherwise. -/
theorem ramanujanExpSum_prime {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ramanujanExpSum p r = if p ∣ r then (p : ℂ) - 1 else -1 := by
  split_ifs with h
  · exact ramanujanExpSum_prime_of_dvd hp h
  · exact ramanujanExpSum_prime_of_not_dvd hp h

/-- **Kluyver's identity**: `Complex.ramanujanExpSum` equals `Nat.ramanujanSum` in $\mathbb{C}$ for
all $m, r \in \mathbb{N}$. -/
theorem ramanujanExpSum_eq_ramanujanSum (m r : ℕ) :
    ramanujanExpSum m r = (Nat.ramanujanSum m r : ℂ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [Nat.ramanujanSum_eq_arithmeticFunction, ArithmeticFunction.ramanujanSum_eq_sum_exp hm r,
    ramanujanExpSum_def]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- At frequency $r = 1$, `Complex.ramanujanExpSum m 1 = μ m`. -/
@[simp, grind =]
theorem ramanujanExpSum_one_right (m : ℕ) : ramanujanExpSum m 1 = μ m := by
  rw [ramanujanExpSum_eq_ramanujanSum, Nat.ramanujanSum_one_right]

/-- Every exponential Ramanujan sum $c_m(r)$ lies in the range of $\mathbb{Z} \to \mathbb{C}$. -/
theorem ramanujanExpSum_mem_range_intCast (m r : ℕ) :
    ramanujanExpSum m r ∈ (Int.castRingHom ℂ).range :=
  ⟨Nat.ramanujanSum m r, (ramanujanExpSum_eq_ramanujanSum m r).symm⟩

/-- For any $P \in \mathbb{Z}[X]$ and $m \in \mathbb{N}$, the sum of evaluations over coprime powers
of $e^{2\pi i / m}$ expands as $\sum_{r \in \mathrm{supp}(P)} P_r\,c_m(r)$. -/
theorem sum_coprime_aeval_exp_pow_eq_sum_support_ramanujanExpSum (m : ℕ) (P : ℤ[X]) :
    ∑ a ∈ (Icc 1 m).filter (·.Coprime m), aeval (exp (2 * π * I / m) ^ a) P =
      ∑ r ∈ P.support, (P.coeff r : ℂ) * ramanujanExpSum m r := by
  simp_rw [aeval_def, eval₂_eq_sum, sum_def, eq_intCast, ← pow_mul]
  rw [sum_comm]
  exact sum_congr rfl fun r _ ↦ by rw [← mul_sum, ramanujanExpSum_def]

/-- For any $P \in \mathbb{Z}[X]$ and $m \in \mathbb{N}$, the coprime root-of-unity sum of $P$
lies in $\mathrm{im}(\mathbb{Z} \to \mathbb{C})$. -/
theorem sum_coprime_aeval_exp_pow_mem_range_intCast (m : ℕ) (P : ℤ[X]) :
    (∑ a ∈ (Icc 1 m).filter (·.Coprime m), aeval (exp (2 * π * I / m) ^ a) P) ∈
      (Int.castRingHom ℂ).range := by
  rw [sum_coprime_aeval_exp_pow_eq_sum_support_ramanujanExpSum]
  exact Subring.sum_mem _ fun r _ ↦
    Subring.mul_mem _ ⟨P.coeff r, rfl⟩ (ramanujanExpSum_mem_range_intCast m r)

/-- **Cyclotomic Galois rationality criterion**: if $m \ge 1$ and $P((e^{2\pi i / m})^a) = W$ for
all $a \in [1, m]$ coprime to $m$, then $W \in \mathrm{im}(\mathbb{Q} \to \mathbb{C})$. -/
theorem mem_range_ratCast_of_forall_coprime_aeval_exp_pow_eq {m : ℕ} (hm : 0 < m) {W : ℂ}
    {P : ℤ[X]} (hP : ∀ a ∈ Icc 1 m, a.Coprime m → aeval (exp (2 * π * I / m) ^ a) P = W) :
    W ∈ (algebraMap ℚ ℂ).range := by
  set S := (Icc 1 m).filter (·.Coprime m)
  have h1S : 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hm⟩, Nat.coprime_one_left m⟩
  have hcard_ne : (#S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1, h1S⟩).ne'
  have hsum : ∑ a ∈ S, aeval (exp (2 * π * I / m) ^ a) P = (#S : ℂ) * W := by
    rw [sum_congr rfl (fun a ha ↦ hP a (mem_filter.mp ha).1 (mem_filter.mp ha).2),
      sum_const, nsmul_eq_mul]
  obtain ⟨k, hk⟩ := sum_coprime_aeval_exp_pow_mem_range_intCast m P
  rw [hsum, eq_intCast] at hk
  refine ⟨(k : ℚ) / (#S : ℚ), ?_⟩
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [hk, mul_div_cancel_left₀ W hcard_ne]

/-- For $m \ge 1$, $e^{2\pi i / m}$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_exp_two_pi_I_div {m : ℕ} (hm : 0 < m) :
    _root_.IsIntegral ℤ (exp (2 * π * I / m)) :=
  (isPrimitiveRoot_exp m hm.ne').isIntegral hm

/-- For $m \ge 1$ and $a \in \mathbb{N}$, $(e^{2\pi i / m})^a$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_exp_two_pi_I_div_pow {m : ℕ} (hm : 0 < m) (a : ℕ) :
    _root_.IsIntegral ℤ (exp (2 * π * I / m) ^ a) := (isIntegral_exp_two_pi_I_div hm).pow a

/-- For $m \ge 1$, $a \in \mathbb{N}$, and $P \in \mathbb{Z}[X]$, $P((e^{2\pi i / m})^a)$ is
integral over $\mathbb{Z}$. -/
theorem isIntegral_aeval_exp_two_pi_I_div_pow {m : ℕ} (hm : 0 < m) (a : ℕ) (P : ℤ[X]) :
    _root_.IsIntegral ℤ (aeval (exp (2 * π * I / m) ^ a) P) :=
  PaperLib.IsIntegral.aeval (isIntegral_exp_two_pi_I_div_pow hm a) P

/-- **Cyclotomic Galois integrality criterion**: if $m \ge 1$, $P \in \mathbb{Z}[X]$, and
$P((e^{2\pi i / m})^a) = W$ for all $a \in [1, m]$ coprime to $m$, then
$W \in \mathrm{im}(\mathbb{Z} \to \mathbb{C})$. -/
theorem mem_range_intCast_of_forall_coprime_aeval_exp_pow_eq {m : ℕ} (hm : 0 < m) {W : ℂ}
    {P : ℤ[X]} (hP : ∀ a ∈ Icc 1 m, a.Coprime m → aeval (exp (2 * π * I / m) ^ a) P = W) :
    W ∈ (Int.castRingHom ℂ).range := by
  have h1 := hP 1 (mem_Icc.mpr ⟨le_rfl, hm⟩) (Nat.coprime_one_left m)
  rw [pow_one] at h1
  refine RingHom.mem_range_intCast_of_mem_range_ratCast_of_isIntegral
    (mem_range_ratCast_of_forall_coprime_aeval_exp_pow_eq hm hP) ?_
  rw [← h1]
  exact PaperLib.IsIntegral.aeval (isIntegral_exp_two_pi_I_div hm) P

-- Concrete non-vacuity witness at prime $p = 3$ and coprime frequency $r = 1$: $c_3(1) = -1$.
example : ramanujanExpSum 3 1 = -1 :=
  ramanujanExpSum_prime_of_not_dvd (by decide) (by decide)

-- Concrete non-vacuity witness at prime $p = 3$ and divisible frequency $r = 3$: $c_3(3) = 2$.
example : ramanujanExpSum 3 3 = 2 := by
  rw [ramanujanExpSum_prime_of_dvd (by decide) (dvd_refl 3)]; norm_num

-- Concrete non-vacuity witness for `mem_range_intCast_of_forall_coprime_aeval_exp_pow_eq`
-- at $m = 3$ and $P(X) = X + X^2 \in \mathbb{Z}[X]$: for both coprime exponents $a \in \{1, 2\}$,
-- $P(\zeta_3^a) = -1 \in \mathbb{Z}$.
example :
    ∃ P : ℤ[X], P.natDegree = 2 ∧
      (∀ a ∈ Icc 1 3, a.Coprime 3 → aeval (exp (2 * π * I / 3) ^ a) P = (-1 : ℂ)) ∧
      (-1 : ℂ) ∈ (Int.castRingHom ℂ).range := by
  refine ⟨X + X ^ 2, by compute_degree!, ?_, ⟨-1, by simp⟩⟩
  have hprim := isPrimitiveRoot_exp 3 (by decide)
  have hgeom : 1 + exp (2 * π * I / 3) + exp (2 * π * I / 3) ^ 2 = 0 := by
    simpa [Finset.sum_range_succ, pow_two] using hprim.geom_sum_eq_zero (by decide)
  have hcube : exp (2 * π * I / 3) ^ 3 = 1 := hprim.pow_eq_one
  intro a ha hcop
  rcases mem_Icc.mp ha with ⟨ha1, ha3⟩
  interval_cases a
  · simp only [pow_one, map_add, map_pow, aeval_X]; linear_combination hgeom
  · simp only [map_add, map_pow, aeval_X]
    have h4 : (exp (2 * π * I / 3) ^ 2) ^ 2 = exp (2 * π * I / 3) := by
      calc (exp (2 * π * I / 3) ^ 2) ^ 2
          = exp (2 * π * I / 3) ^ 3 * exp (2 * π * I / 3) := by ring
        _ = exp (2 * π * I / 3) := by rw [hcube, one_mul]
    rw [h4]; linear_combination hgeom
  · exact absurd hcop (by decide)

end Complex

end ExponentialRamanujanSums

end PaperLib

