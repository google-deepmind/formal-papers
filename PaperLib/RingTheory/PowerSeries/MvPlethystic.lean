module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.HahnSeries.EmbDomain
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Adams Operations and Multivariate Plethystic Transforms

This module develops Adams operations on formal Laurent series and $\psi$-twisted multivariate
plethystic divisor transforms, Möbius transforms, exponentials, and logarithms on
`MvPowerSeries`, together with their mutual inversion laws and multiplicative properties.

## Main declarations

- `LaurentSeries.laurentAdamsOp`: Adams operations $q^n \mapsto q^{j n}$ ($j \ge 1$) and
  $\mathrm{id}$ ($j = 0$) on formal Laurent series, with `@[simp]` lemmas
  `LaurentSeries.laurentAdamsOp_single`, `LaurentSeries.coeff_laurentAdamsOp`,
  `LaurentSeries.laurentAdamsOp_one`, and `LaurentSeries.laurentAdamsOp_mul`.
- `MvPowerSeries.divNat`, `MvPowerSeries.mvPlethysticDivisorTransform`,
  `MvPowerSeries.mvPlethysticMoebiusTransform`: multivariate $\psi$-twisted divisor and Möbius
  transforms on `MvPowerSeries` and their mutual inversion identities.
- `MvPowerSeries.mvPlethysticExpWith`, `MvPowerSeries.mvPlethysticLogWith`: multivariate
  $\psi$-twisted plethystic exponential and logarithm, mutual inversion laws
  (`mvPlethysticExpWith_mvPlethysticLogWith`, `mvPlethysticLogWith_mvPlethysticExpWith`), and
  multiplicativity (`mvPlethysticExpWith_add`, `mvPlethysticLogWith_mul`).

## Source correspondence

- T. Bozec, *Quivers with loops and generalized Kac--Moody algebras*, Selecta Math. **22**
  (2016), no. 4, 1993--2026, Section 3, Lemma 3.3.
- T. Bozec, O. Schiffmann, and E. Vasserot, *On the number of points of nilpotent quiver
  varieties over finite fields*, Ann. Sci. Éc. Norm. Supér. **53** (2020), no. 6, 1501--1544.

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace LaurentSeries

open HahnSeries

section AdamsOp

variable {R : Type*} [CommRing R]

/-- The $j$-th Adams operation on formal Laurent series `LaurentSeries R`, sending
$q^n \mapsto q^{j n}$ for $j \ge 1$ and acting as the identity for $j = 0$. -/
noncomputable def laurentAdamsOp (j : ℕ) : LaurentSeries R →+* LaurentSeries R :=
  if hj : j = 0 then RingHom.id (LaurentSeries R)
  else embDomainRingHom (AddMonoidHom.mulLeft (j : ℤ))
    (mul_right_injective₀ (Int.natCast_ne_zero.mpr hj))
    (fun _ _ ↦ mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < j))

/-- Defining equation for `LaurentSeries.laurentAdamsOp`. -/
theorem laurentAdamsOp_def (j : ℕ) :
    laurentAdamsOp (R := R) j =
      if hj : j = 0 then RingHom.id (LaurentSeries R)
      else embDomainRingHom (AddMonoidHom.mulLeft (j : ℤ))
        (mul_right_injective₀ (Int.natCast_ne_zero.mpr hj))
        (fun _ _ ↦ mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < j)) := rfl

/-- The zeroth Adams operation is the identity ring homomorphism. -/
@[simp]
theorem laurentAdamsOp_zero : laurentAdamsOp (R := R) 0 = RingHom.id (LaurentSeries R) :=
  dite_eq_left rfl

/-- The first Adams operation is the identity ring homomorphism. -/
@[simp]
theorem laurentAdamsOp_one : laurentAdamsOp (R := R) 1 = RingHom.id (LaurentSeries R) := by
  ext f n
  simp only [laurentAdamsOp_def, one_ne_zero, ↓reduceDIte, RingHom.id_apply]
  have h1 : n = (1 : ℤ) * n := (one_mul n).symm
  rw [h1]
  calc
    (embDomainRingHom (AddMonoidHom.mulLeft (1 : ℤ))
        (mul_right_injective₀ (Int.natCast_ne_zero.mpr one_ne_zero))
        (fun _ _ ↦ mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < (1 : ℕ))) f).coeff
        ((1 : ℤ) * n)
      = f.coeff n := embDomain_coeff
    _ = f.coeff ((1 : ℤ) * n) := by rw [one_mul]

/-- Applying `laurentAdamsOp 1` to any Laurent series returns the same series. -/
theorem laurentAdamsOp_one_apply (f : LaurentSeries R) : laurentAdamsOp 1 f = f := by
  simp

/-- Action of `laurentAdamsOp j` on a single monomial `single n r`. -/
@[simp]
theorem laurentAdamsOp_single (j : ℕ) (n : ℤ) (r : R) :
    laurentAdamsOp j (single n r) = if j = 0 then single n r else single ((j : ℤ) * n) r := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp only [laurentAdamsOp_def, hj, ↓reduceDIte, ite_false]
    exact embDomain_single

/-- Action of `laurentAdamsOp j` ($j \neq 0$) on a single monomial `single n r`. -/
theorem laurentAdamsOp_single_of_ne_zero {j : ℕ} (hj : j ≠ 0) (n : ℤ) (r : R) :
    laurentAdamsOp j (single n r) = single ((j : ℤ) * n) r := by
  simp [hj]

/-- Coefficient formula for `LaurentSeries.laurentAdamsOp`. -/
@[simp]
theorem coeff_laurentAdamsOp (j : ℕ) (f : LaurentSeries R) (n : ℤ) :
    (laurentAdamsOp j f).coeff n =
      if j = 0 then f.coeff n else if (j : ℤ) ∣ n then f.coeff (n / j) else 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp only [laurentAdamsOp_def, hj, ↓reduceDIte]
    by_cases hdvd : (j : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk : (j : ℤ) * k / (j : ℤ) = k :=
        Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr hj)
      rw [ite_eq_left (dvd_mul_right (j : ℤ) k), hk]
      exact embDomain_coeff
    · rw [ite_eq_right hdvd]
      refine embDomain_of_notMem_range fun ⟨k, hk⟩ ↦ hdvd ?_
      exact ⟨k, by simpa using hk.symm⟩

/-- Coefficient of `laurentAdamsOp j f` at `j * n` for `j ≠ 0`. -/
theorem coeff_laurentAdamsOp_mul_self {j : ℕ} (hj : j ≠ 0) (f : LaurentSeries R) (n : ℤ) :
    (laurentAdamsOp j f).coeff ((j : ℤ) * n) = f.coeff n := by
  simp [hj, Int.mul_ediv_cancel_left n (Int.natCast_ne_zero.mpr hj)]

/-- Multiplicativity of Adams operations in the index:
`laurentAdamsOp (j * k) f = laurentAdamsOp j (laurentAdamsOp k f)` for nonzero indices `j, k`. -/
@[simp]
theorem laurentAdamsOp_mul {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) (f : LaurentSeries R) :
    laurentAdamsOp (j * k) f = laurentAdamsOp j (laurentAdamsOp k f) := by
  have hjk : j * k ≠ 0 := mul_ne_zero hj hk
  ext n
  rw [coeff_laurentAdamsOp, ite_eq_right hjk, coeff_laurentAdamsOp, ite_eq_right hj]
  by_cases hdvd : ((j * k : ℕ) : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    have hjd : (j : ℤ) ∣ ((j * k : ℕ) : ℤ) * m :=
      ⟨(k : ℤ) * m, by push_cast; ring⟩
    have hdiv1 : ((j * k : ℕ) : ℤ) * m / (j : ℤ) = (k : ℤ) * m := by
      rw [Nat.cast_mul, mul_assoc, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hj)]
    rw [ite_eq_left ⟨m, rfl⟩, ite_eq_left hjd, hdiv1, coeff_laurentAdamsOp_mul_self hk,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hjk)]
  · rw [ite_eq_right hdvd]
    by_cases hjd : (j : ℤ) ∣ n
    · obtain ⟨q, rfl⟩ := hjd
      have hkd : ¬ (k : ℤ) ∣ ((j : ℤ) * q / (j : ℤ)) := by
        rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hj)]
        rintro ⟨m, rfl⟩
        exact hdvd ⟨m, by push_cast; ring⟩
      rw [ite_eq_left ⟨q, rfl⟩, coeff_laurentAdamsOp, ite_eq_right hk, ite_eq_right hkd]
    · rw [ite_eq_right hjd]

/-- Composition identity for Adams operations with nonzero indices. -/
theorem laurentAdamsOp_comp {j k : ℕ} (hj : j ≠ 0) (hk : k ≠ 0) :
    (laurentAdamsOp (R := R) j).comp (laurentAdamsOp k) = laurentAdamsOp (j * k) :=
  RingHom.ext fun f ↦ (laurentAdamsOp_mul hj hk f).symm

/-- Adams operations fix constant Laurent series. -/
@[simp]
theorem laurentAdamsOp_algebraMap (j : ℕ) (r : R) :
    laurentAdamsOp j (algebraMap R (LaurentSeries R) r) = algebraMap R (LaurentSeries R) r := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, laurentAdamsOp_single]
  split_ifs <;> simp

/-- Restriction of `laurentAdamsOp j` ($j \neq 0$) to `PowerSeries R` agrees with
`PowerSeries.expand j`. -/
theorem laurentAdamsOp_ofPowerSeries {j : ℕ} (hj : j ≠ 0) (f : PowerSeries R) :
    laurentAdamsOp j (f : LaurentSeries R) =
      ((PowerSeries.expand j hj f : PowerSeries R) : LaurentSeries R) := by
  ext n
  rw [coeff_laurentAdamsOp, ite_eq_right hj]
  rcases lt_or_ge n 0 with hn | hn
  · have hneg : ((PowerSeries.expand j hj f : PowerSeries R) : LaurentSeries R).coeff n = 0 := by
      simp [PowerSeries.coeff_coe, hn]
    rw [hneg]
    split_ifs with hdvd
    · obtain ⟨k, rfl⟩ := hdvd
      have hk_neg : k < 0 := by nlinarith
      rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hj)]
      simp [PowerSeries.coeff_coe, hk_neg]
    · rfl
  · lift n to ℕ using hn
    simp only [coeff_coe_powerSeries, PowerSeries.coeff_expand]
    by_cases hdvd : j ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hzdvd : (j : ℤ) ∣ ((j * k : ℕ) : ℤ) := ⟨(k : ℤ), by push_cast; rfl⟩
      rw [ite_eq_left hzdvd, ite_eq_left (dvd_mul_right j k)]
      have hdiv : ((j * k : ℕ) : ℤ) / (j : ℤ) = (k : ℤ) := by
        push_cast
        exact Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hj)
      rw [hdiv, coeff_coe_powerSeries, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hj)]
    · have hzdvd : ¬ (j : ℤ) ∣ (n : ℤ) := fun h ↦ hdvd (Int.ofNat_dvd.mp h)
      rw [ite_eq_right hzdvd, ite_eq_right hdvd]

end AdamsOp

end LaurentSeries

namespace MvPowerSeries

section DivNat

variable {σ : Type*}

/-- Coordinatewise natural-number division `d / j` of a finitely supported multi-index
`d : σ →₀ ℕ` by `j : ℕ`. -/
noncomputable def divNat (d : σ →₀ ℕ) (j : ℕ) : σ →₀ ℕ :=
  d.mapRange (· / j) (Nat.zero_div j)

/-- Coordinate evaluation of `divNat d j`. -/
@[simp]
theorem divNat_apply (d : σ →₀ ℕ) (j : ℕ) (i : σ) : divNat d j i = d i / j :=
  rfl

/-- Dividing a multi-index by `1` leaves it unchanged. -/
@[simp]
theorem divNat_one (d : σ →₀ ℕ) : divNat d 1 = d := by
  ext i
  simp

/-- Iterated division of a multi-index by `j` and `k` equals division by `j * k`. -/
theorem divNat_divNat (d : σ →₀ ℕ) (j k : ℕ) :
    divNat (divNat d j) k = divNat d (j * k) := by
  ext i
  simp [Nat.div_div_eq_div_mul]

/-- Dividing `0` by any `j` gives `0`. -/
@[simp]
theorem divNat_zero (j : ℕ) : divNat (0 : σ →₀ ℕ) j = 0 := by
  ext i
  simp

private lemma gcd_support_eq_zero_iff (d : σ →₀ ℕ) : d.support.gcd d = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, by rintro rfl; simp⟩
  by_cases hi : i ∈ d.support
  · exact zero_dvd_iff.mp (h ▸ Finset.gcd_dvd hi)
  · exact Finsupp.notMem_support_iff.mp hi

private lemma dvd_apply_of_dvd_gcd {d : σ →₀ ℕ} {j : ℕ} (hj : j ∣ d.support.gcd d) (i : σ) :
    j ∣ d i := by
  by_cases hi : i ∈ d.support
  · exact hj.trans (Finset.gcd_dvd hi)
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact dvd_zero j

private lemma divNat_ne_zero_of_dvd_gcd {d : σ →₀ ℕ} (hd : d ≠ 0) {j : ℕ}
    (hj : j ∣ d.support.gcd d) : divNat d j ≠ 0 := by
  have hg0 : d.support.gcd d ≠ 0 := (gcd_support_eq_zero_iff d).not.mpr hd
  have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hj (Nat.pos_of_ne_zero hg0)
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
  have hdi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hdiv_pos : 0 < d i / j :=
    Nat.div_pos (Nat.le_of_dvd hdi_pos (dvd_apply_of_dvd_gcd hj i)) hj_pos
  intro h0
  have hci := DFunLike.congr_fun h0 i
  simp only [divNat_apply, FunLike.coe_zero, Pi.zero_apply] at hci
  omega

private lemma dvd_gcd_iff_forall (d : σ →₀ ℕ) (c : ℕ) :
    c ∣ d.support.gcd d ↔ ∀ i, c ∣ d i := by
  rw [Finset.dvd_gcd_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  by_cases hi : i ∈ d.support
  · exact h i hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact dvd_zero c

private lemma gcd_divNat_eq_div {d : σ →₀ ℕ} {j : ℕ}
    (hj : j ∣ d.support.gcd d) :
    (divNat d j).support.gcd (divNat d j) = d.support.gcd d / j := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Nat.dvd_div_iff_mul_dvd hj, dvd_gcd_iff_forall]
    intro i
    rw [← Nat.dvd_div_iff_mul_dvd (dvd_apply_of_dvd_gcd hj i)]
    exact (dvd_gcd_iff_forall (divNat d j) _).mp dvd_rfl i
  · rw [dvd_gcd_iff_forall]
    intro i
    rw [divNat_apply, Nat.dvd_div_iff_mul_dvd (dvd_apply_of_dvd_gcd hj i),
      Nat.mul_div_cancel' hj]
    exact (dvd_gcd_iff_forall d _).mp dvd_rfl i

end DivNat

section PlethysticTransforms

variable {σ A : Type*} [CommRing A] [Algebra ℚ A]

/-- The $\psi$-twisted multivariate plethystic divisor transform
$\mathcal{F}_\psi \colon A\llbracket X_\sigma \rrbracket \to A\llbracket X_\sigma \rrbracket$
sending $f$ to the series with zero constant term and $d$-th coefficient ($d \neq 0$) equal to
$\sum_{j \mid \gcd(d)} \frac{1}{j} \psi_j([X^{d/j}] f)$. -/
noncomputable def mvPlethysticDivisorTransform (ψ : ℕ → A →+* A) :
    MvPowerSeries σ A →ₗ[ℚ] MvPowerSeries σ A where
  toFun f := (fun d ↦
    if d.support.gcd d = 0 then 0
    else ∑ j ∈ (d.support.gcd d).divisors,
      algebraMap ℚ A (1 / (j : ℚ)) * ψ j (coeff (divNat d j) f) : MvPowerSeries σ A)
  map_add' f g := by
    ext d
    change (if d.support.gcd d = 0 then (0 : A) else _) =
      (if d.support.gcd d = 0 then (0 : A) else _) + (if d.support.gcd d = 0 then (0 : A) else _)
    split_ifs <;> simp [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' q f := by
    ext d
    change (if d.support.gcd d = 0 then (0 : A) else
      ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A (1 / (j : ℚ)) * ψ j (q • coeff (divNat d j) f)) =
      q • (if d.support.gcd d = 0 then (0 : A) else
        ∑ j ∈ (d.support.gcd d).divisors,
          algebraMap ℚ A (1 / (j : ℚ)) * ψ j (coeff (divNat d j) f))
    split_ifs
    · simp
    · rw [Algebra.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap]
      ring

/-- Defining series formula for `MvPowerSeries.mvPlethysticDivisorTransform`. -/
theorem mvPlethysticDivisorTransform_def (ψ : ℕ → A →+* A) (f : MvPowerSeries σ A) :
    mvPlethysticDivisorTransform ψ f = (fun d ↦
      if d.support.gcd d = 0 then 0
      else ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A (1 / (j : ℚ)) * ψ j (coeff (divNat d j) f) : MvPowerSeries σ A) := rfl

/-- The constant coefficient of `mvPlethysticDivisorTransform ψ f` vanishes. -/
@[simp, grind =]
theorem constantCoeff_mvPlethysticDivisorTransform (ψ : ℕ → A →+* A)
    (f : MvPowerSeries σ A) :
    constantCoeff (mvPlethysticDivisorTransform ψ f) = 0 := by
  change (if (0 : σ →₀ ℕ).support.gcd (0 : σ →₀ ℕ) = 0 then (0 : A) else
    ∑ j ∈ ((0 : σ →₀ ℕ).support.gcd (0 : σ →₀ ℕ)).divisors,
      algebraMap ℚ A (1 / (j : ℚ)) * ψ j (coeff (divNat 0 j) f)) = 0
  rw [Finsupp.support_zero, Finset.gcd_empty]
  exact ite_eq_left rfl

/-- The $0$-th coefficient of `mvPlethysticDivisorTransform ψ f` vanishes. -/
@[simp]
theorem coeff_mvPlethysticDivisorTransform_zero (ψ : ℕ → A →+* A)
    (f : MvPowerSeries σ A) :
    coeff 0 (mvPlethysticDivisorTransform ψ f) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_mvPlethysticDivisorTransform]

/-- Coefficient of `mvPlethysticDivisorTransform ψ f` at a nonzero multi-index `d ≠ 0`. -/
theorem coeff_mvPlethysticDivisorTransform_of_ne_zero (ψ : ℕ → A →+* A)
    (f : MvPowerSeries σ A) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    coeff d (mvPlethysticDivisorTransform ψ f) =
      ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A (1 / (j : ℚ)) * ψ j (coeff (divNat d j) f) := by
  change (if d.support.gcd d = 0 then (0 : A) else _) = _
  rw [ite_eq_right ((gcd_support_eq_zero_iff d).not.mpr hd)]

/-- Coefficient of `mvPlethysticDivisorTransform ψ f` at any multi-index `d`. -/
@[simp, grind =]
theorem coeff_mvPlethysticDivisorTransform [DecidableEq σ] (ψ : ℕ → A →+* A)
    (f : MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (mvPlethysticDivisorTransform ψ f) =
      if d = 0 then 0
      else ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A (1 / (j : ℚ)) * ψ j (coeff (divNat d j) f) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [ite_eq_right hd, coeff_mvPlethysticDivisorTransform_of_ne_zero ψ f hd]

/-- The $\psi$-twisted multivariate Möbius plethystic inverse transform
$\mathcal{M}_\psi \colon A\llbracket X_\sigma \rrbracket \to A\llbracket X_\sigma \rrbracket$
sending $h$ to the series with zero constant term and $d$-th coefficient ($d \neq 0$) equal to
$\sum_{j \mid \gcd(d)} \frac{\mu(j)}{j} \psi_j([X^{d/j}] h)$. -/
noncomputable def mvPlethysticMoebiusTransform (ψ : ℕ → A →+* A) :
    MvPowerSeries σ A →ₗ[ℚ] MvPowerSeries σ A where
  toFun h := (fun d ↦
    if d.support.gcd d = 0 then 0
    else ∑ j ∈ (d.support.gcd d).divisors,
      algebraMap ℚ A ((ArithmeticFunction.moebius j : ℚ) / (j : ℚ)) *
        ψ j (coeff (divNat d j) h) : MvPowerSeries σ A)
  map_add' f g := by
    ext d
    change (if d.support.gcd d = 0 then (0 : A) else _) =
      (if d.support.gcd d = 0 then (0 : A) else _) + (if d.support.gcd d = 0 then (0 : A) else _)
    split_ifs <;> simp [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' q f := by
    ext d
    change (if d.support.gcd d = 0 then (0 : A) else
      ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius j : ℚ) / (j : ℚ)) *
          ψ j (q • coeff (divNat d j) f)) =
      q • (if d.support.gcd d = 0 then (0 : A) else
        ∑ j ∈ (d.support.gcd d).divisors,
          algebraMap ℚ A ((ArithmeticFunction.moebius j : ℚ) / (j : ℚ)) *
            ψ j (coeff (divNat d j) f))
    split_ifs
    · simp
    · rw [Algebra.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap]
      ring

/-- Defining series formula for `MvPowerSeries.mvPlethysticMoebiusTransform`. -/
theorem mvPlethysticMoebiusTransform_def (ψ : ℕ → A →+* A) (h : MvPowerSeries σ A) :
    mvPlethysticMoebiusTransform ψ h = (fun d ↦
      if d.support.gcd d = 0 then 0
      else ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius j : ℚ) / (j : ℚ)) *
          ψ j (coeff (divNat d j) h) : MvPowerSeries σ A) := rfl

/-- The constant coefficient of `mvPlethysticMoebiusTransform ψ h` vanishes. -/
@[simp, grind =]
theorem constantCoeff_mvPlethysticMoebiusTransform (ψ : ℕ → A →+* A)
    (h : MvPowerSeries σ A) :
    constantCoeff (mvPlethysticMoebiusTransform ψ h) = 0 := by
  change (if (0 : σ →₀ ℕ).support.gcd (0 : σ →₀ ℕ) = 0 then (0 : A) else
    ∑ j ∈ ((0 : σ →₀ ℕ).support.gcd (0 : σ →₀ ℕ)).divisors,
      algebraMap ℚ A ((ArithmeticFunction.moebius j : ℚ) / (j : ℚ)) *
        ψ j (coeff (divNat 0 j) h)) = 0
  rw [Finsupp.support_zero, Finset.gcd_empty]
  exact ite_eq_left rfl

/-- The $0$-th coefficient of `mvPlethysticMoebiusTransform ψ h` vanishes. -/
@[simp]
theorem coeff_mvPlethysticMoebiusTransform_zero (ψ : ℕ → A →+* A)
    (h : MvPowerSeries σ A) :
    coeff 0 (mvPlethysticMoebiusTransform ψ h) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_mvPlethysticMoebiusTransform]

/-- Coefficient of `mvPlethysticMoebiusTransform ψ h` at a nonzero multi-index `d ≠ 0`. -/
theorem coeff_mvPlethysticMoebiusTransform_of_ne_zero (ψ : ℕ → A →+* A)
    (h : MvPowerSeries σ A) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    coeff d (mvPlethysticMoebiusTransform ψ h) =
      ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius j : ℚ) / (j : ℚ)) *
          ψ j (coeff (divNat d j) h) := by
  change (if d.support.gcd d = 0 then (0 : A) else _) = _
  rw [ite_eq_right ((gcd_support_eq_zero_iff d).not.mpr hd)]

/-- Coefficient of `mvPlethysticMoebiusTransform ψ h` at any multi-index `d`. -/
@[simp, grind =]
theorem coeff_mvPlethysticMoebiusTransform [DecidableEq σ] (ψ : ℕ → A →+* A)
    (h : MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (mvPlethysticMoebiusTransform ψ h) =
      if d = 0 then 0
      else ∑ j ∈ (d.support.gcd d).divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius j : ℚ) / (j : ℚ)) *
          ψ j (coeff (divNat d j) h) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [ite_eq_right hd, coeff_mvPlethysticMoebiusTransform_of_ne_zero ψ h hd]

private lemma sum_divisors_moebius_rat (c : ℕ) :
    (∑ a ∈ c.divisors, (ArithmeticFunction.moebius a : ℚ)) = if c = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f c : ℚ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at h
  simpa using h

private lemma expand_mvDivisor_double_sum_reindex
    (ψ : ℕ → A →+* A) (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    (w₁ w₂ : ℕ → ℚ) (f : MvPowerSeries σ A) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    (∑ j ∈ (d.support.gcd d).divisors,
      algebraMap ℚ A (w₁ j) * ψ j (coeff (divNat d j) ((fun m ↦
        if m.support.gcd m = 0 then 0
        else ∑ k ∈ (m.support.gcd m).divisors,
          algebraMap ℚ A (w₂ k) * ψ k (coeff (divNat m k) f)) : MvPowerSeries σ A))) =
    ∑ c ∈ (d.support.gcd d).divisors,
      (∑ a ∈ c.divisors, algebraMap ℚ A (w₁ a * w₂ (c / a))) *
        ψ c (coeff (divNat d c) f) := by
  set n := d.support.gcd d
  have hn : n ≠ 0 := (gcd_support_eq_zero_iff d).not.mpr hd
  have hexp :
      (∑ j ∈ n.divisors,
        algebraMap ℚ A (w₁ j) * ψ j (coeff (divNat d j) ((fun m ↦
          if m.support.gcd m = 0 then 0
          else ∑ k ∈ (m.support.gcd m).divisors,
            algebraMap ℚ A (w₂ k) * ψ k (coeff (divNat m k) f)) : MvPowerSeries σ A))) =
      ∑ p ∈ n.divisors.sigma (fun j ↦ (n / j).divisors),
        algebraMap ℚ A (w₁ p.1 * w₂ p.2) * ψ (p.1 * p.2) (coeff (divNat d (p.1 * p.2)) f) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hdj_ne : divNat d j ≠ 0 := divNat_ne_zero_of_dvd_gcd hd (Nat.dvd_of_mem_divisors hj)
    have hgcd_ne : (divNat d j).support.gcd (divNat d j) ≠ 0 :=
      (gcd_support_eq_zero_iff _).not.mpr hdj_ne
    have hgcd_eq : (divNat d j).support.gcd (divNat d j) = n / j :=
      gcd_divNat_eq_div (Nat.dvd_of_mem_divisors hj)
    have hval : coeff (divNat d j) ((fun m ↦
        if m.support.gcd m = 0 then 0
        else ∑ k ∈ (m.support.gcd m).divisors,
          algebraMap ℚ A (w₂ k) * ψ k (coeff (divNat m k) f)) : MvPowerSeries σ A) =
        ∑ k ∈ (n / j).divisors,
          algebraMap ℚ A (w₂ k) * ψ k (coeff (divNat (divNat d j) k) f) := by
      change (if (divNat d j).support.gcd (divNat d j) = 0 then 0 else _) = _
      rw [ite_eq_right hgcd_ne, hgcd_eq]
    rw [hval, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpsi_smul :
        ψ j (algebraMap ℚ A (w₂ k) * ψ k (coeff (divNat (divNat d j) k) f)) =
        algebraMap ℚ A (w₂ k) * ψ j (ψ k (coeff (divNat (divNat d j) k) f)) := by
      rw [map_mul, RingHom.map_rat_algebraMap]
    have hcomp :
        ψ j (ψ k (coeff (divNat (divNat d j) k) f)) =
        ψ (j * k) (coeff (divNat d (j * k)) f) := by
      have hc := DFunLike.congr_fun
        (hψ_mul (Nat.pos_of_mem_divisors hj) (Nat.pos_of_mem_divisors hk))
        (coeff (divNat (divNat d j) k) f)
      simpa [divNat_divNat] using hc
    rw [hpsi_smul, hcomp, ← mul_assoc, ← map_mul]
  rw [hexp]
  have hbij :
      (∑ p ∈ n.divisors.sigma (fun j ↦ (n / j).divisors),
        algebraMap ℚ A (w₁ p.1 * w₂ p.2) * ψ (p.1 * p.2) (coeff (divNat d (p.1 * p.2)) f)) =
      ∑ p ∈ n.divisors.sigma (fun c ↦ c.divisors),
        algebraMap ℚ A (w₁ p.2 * w₂ (p.1 / p.2)) * ψ p.1 (coeff (divNat d p.1) f) := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 * p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hjn, _⟩, ⟨hkj, hnj0⟩⟩ := hp
      exact ⟨⟨Nat.mul_dvd_of_dvd_div hjn hkj, hn⟩, ⟨dvd_mul_right j k,
        mul_ne_zero (fun h ↦ hnj0 (by simp [h]))
          (Nat.pos_of_dvd_of_pos hkj (Nat.pos_of_ne_zero hnj0)).ne'⟩⟩
    · rintro ⟨c, a⟩ hq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hq ⊢
      obtain ⟨⟨hcn, _⟩, ⟨hac, hc0⟩⟩ := hq
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hac (Nat.pos_of_ne_zero hc0)
      obtain ⟨k, rfl⟩ := hac
      obtain ⟨m, hm⟩ := hcn
      have hna : a * k / a = k := Nat.mul_div_cancel_left _ ha0
      have hdiv : n / a = k * m := by
        rw [hm, mul_assoc, Nat.mul_div_cancel_left _ ha0]
      rw [hna, hdiv]
      have hkm0 : k * m ≠ 0 := fun h ↦ hn (by rw [hm, mul_assoc, h, mul_zero])
      exact ⟨⟨⟨k * m, by rw [hm, mul_assoc]⟩, hn⟩, ⟨dvd_mul_right k m, hkm0⟩⟩
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hj0 : 0 < j := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero hn)
      ext <;> simp [Nat.mul_div_cancel_left _ hj0]
    · rintro ⟨c, a⟩ hq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
      ext <;> simp [Nat.mul_div_cancel' hq.2.1]
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hj0 : 0 < j := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero hn)
      dsimp only
      rw [Nat.mul_div_cancel_left _ hj0]
  rw [hbij, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp only; exact (Finset.sum_mul ..).symm

/-- **Multivariate Möbius inversion (left inverse)**: under $\psi_1 = \mathrm{id}_A$ and
$\psi_j \circ \psi_k = \psi_{j k}$ ($j, k \ge 1$), $\mathcal{M}_\psi(\mathcal{F}_\psi(f)) = f$ for
every multivariate power series $f$ with vanishing constant term. -/
theorem mvPlethysticMoebiusTransform_mvPlethysticDivisorTransform
    (ψ : ℕ → A →+* A) (hψ1 : ψ 1 = RingHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    mvPlethysticMoebiusTransform ψ (mvPlethysticDivisorTransform ψ f) = f := by
  ext d
  rcases eq_or_ne d 0 with rfl | hd
  · simpa [coeff_zero_eq_constantCoeff_apply] using hf.symm
  rw [coeff_mvPlethysticMoebiusTransform_of_ne_zero ψ _ hd, mvPlethysticDivisorTransform_def,
    expand_mvDivisor_double_sum_reindex ψ hψ_mul _ _ f hd]
  have hn : d.support.gcd d ≠ 0 := (gcd_support_eq_zero_iff d).not.mpr hd
  have hcollapse : ∀ c ∈ (d.support.gcd d).divisors,
      (∑ a ∈ c.divisors, algebraMap ℚ A
        (((ArithmeticFunction.moebius a : ℚ) / (a : ℚ)) * (1 / ((c / a : ℕ) : ℚ)))) *
        ψ c (coeff (divNat d c) f) = if c = 1 then coeff d f else 0 := fun c _ ↦ by
    have hinner : ∀ a ∈ c.divisors,
        ((ArithmeticFunction.moebius a : ℚ) / (a : ℚ)) * (1 / ((c / a : ℕ) : ℚ)) =
          (ArithmeticFunction.moebius a : ℚ) / (c : ℚ) := fun a ha ↦ by
      have hc_eq : (c : ℚ) = (a : ℚ) * ((c / a : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
      rw [hc_eq]
      ring
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hinner a ha], ← map_sum, ← Finset.sum_div,
      sum_divisors_moebius_rat]
    split_ifs with hc1 <;> simp [hc1, hψ1]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq' (d.support.gcd d).divisors 1]
  simp [Nat.one_mem_divisors.mpr hn]

/-- **Multivariate Möbius inversion (right inverse)**: under $\psi_1 = \mathrm{id}_A$ and
$\psi_j \circ \psi_k = \psi_{j k}$ ($j, k \ge 1$), $\mathcal{F}_\psi(\mathcal{M}_\psi(h)) = h$ for
every multivariate power series $h$ with vanishing constant term. -/
theorem mvPlethysticDivisorTransform_mvPlethysticMoebiusTransform
    (ψ : ℕ → A →+* A) (hψ1 : ψ 1 = RingHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {h : MvPowerSeries σ A} (hh : constantCoeff h = 0) :
    mvPlethysticDivisorTransform ψ (mvPlethysticMoebiusTransform ψ h) = h := by
  ext d
  rcases eq_or_ne d 0 with rfl | hd
  · simpa [coeff_zero_eq_constantCoeff_apply] using hh.symm
  rw [coeff_mvPlethysticDivisorTransform_of_ne_zero ψ _ hd, mvPlethysticMoebiusTransform_def,
    expand_mvDivisor_double_sum_reindex ψ hψ_mul _ _ h hd]
  have hn : d.support.gcd d ≠ 0 := (gcd_support_eq_zero_iff d).not.mpr hd
  have hcollapse : ∀ c ∈ (d.support.gcd d).divisors,
      (∑ a ∈ c.divisors, algebraMap ℚ A
        ((1 / (a : ℚ)) * ((ArithmeticFunction.moebius (c / a) : ℚ) / ((c / a : ℕ) : ℚ)))) *
        ψ c (coeff (divNat d c) h) = if c = 1 then coeff d h else 0 := fun c _ ↦ by
    have hinner : ∀ a ∈ c.divisors,
        (1 / (a : ℚ)) * ((ArithmeticFunction.moebius (c / a) : ℚ) / ((c / a : ℕ) : ℚ)) =
          (ArithmeticFunction.moebius (c / a) : ℚ) / (c : ℚ) := fun a ha ↦ by
      have hc_eq : (c : ℚ) = (a : ℚ) * ((c / a : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
      rw [hc_eq]
      ring
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hinner a ha], ← map_sum, ← Finset.sum_div,
      Nat.sum_div_divisors c (fun b ↦ (ArithmeticFunction.moebius b : ℚ)),
      sum_divisors_moebius_rat]
    split_ifs with hc1 <;> simp [hc1, hψ1]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq' (d.support.gcd d).divisors 1]
  simp [Nat.one_mem_divisors.mpr hn]

/-- The $\psi$-twisted multivariate plethystic exponential $\mathrm{PExp}_\psi(f) :=
\exp_A(\mathcal{F}_\psi(f))$. -/
noncomputable def mvPlethysticExpWith (ψ : ℕ → A →+* A) (f : MvPowerSeries σ A) :
    MvPowerSeries σ A :=
  (PowerSeries.exp A).subst (mvPlethysticDivisorTransform ψ f)

/-- Defining equation for `MvPowerSeries.mvPlethysticExpWith`. -/
theorem mvPlethysticExpWith_def (ψ : ℕ → A →+* A) (f : MvPowerSeries σ A) :
    mvPlethysticExpWith ψ f = (PowerSeries.exp A).subst (mvPlethysticDivisorTransform ψ f) := rfl

/-- The constant coefficient of `mvPlethysticExpWith ψ f` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_mvPlethysticExpWith (ψ : ℕ → A →+* A) (f : MvPowerSeries σ A) :
    constantCoeff (mvPlethysticExpWith ψ f) = 1 := by
  rw [mvPlethysticExpWith_def,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (constantCoeff_mvPlethysticDivisorTransform ψ f),
    PowerSeries.constantCoeff_exp, map_one]

/-- The $\psi$-twisted multivariate plethystic logarithm $\mathrm{PLog}_\psi(g) :=
\mathcal{M}_\psi(\log_A(1 + (g - 1)))$. -/
noncomputable def mvPlethysticLogWith (ψ : ℕ → A →+* A) (g : MvPowerSeries σ A) :
    MvPowerSeries σ A :=
  mvPlethysticMoebiusTransform ψ ((PowerSeries.log A).subst (g - 1))

/-- Defining equation for `MvPowerSeries.mvPlethysticLogWith`. -/
theorem mvPlethysticLogWith_def (ψ : ℕ → A →+* A) (g : MvPowerSeries σ A) :
    mvPlethysticLogWith ψ g =
      mvPlethysticMoebiusTransform ψ ((PowerSeries.log A).subst (g - 1)) := rfl

/-- The constant coefficient of `mvPlethysticLogWith ψ g` vanishes. -/
@[simp, grind =]
theorem constantCoeff_mvPlethysticLogWith (ψ : ℕ → A →+* A) (g : MvPowerSeries σ A) :
    constantCoeff (mvPlethysticLogWith ψ g) = 0 :=
  constantCoeff_mvPlethysticMoebiusTransform ψ _

/-- **Left inverse law for multivariate plethystic exponential and logarithm**:
$\mathrm{PLog}_\psi(\mathrm{PExp}_\psi(f)) = f$ whenever `constantCoeff f = 0`. -/
theorem mvPlethysticLogWith_mvPlethysticExpWith
    (ψ : ℕ → A →+* A) (hψ1 : ψ 1 = RingHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {f : MvPowerSeries σ A} (hf : constantCoeff f = 0) :
    mvPlethysticLogWith ψ (mvPlethysticExpWith ψ f) = f := by
  rw [mvPlethysticLogWith_def, mvPlethysticExpWith_def]
  set u := mvPlethysticDivisorTransform ψ f
  have hu : constantCoeff u = 0 := constantCoeff_mvPlethysticDivisorTransform ψ f
  have hsub_u : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have hsub_one : (PowerSeries.exp A).subst u - 1 = (PowerSeries.exp A - 1).subst u := by
    rw [PowerSeries.subst_sub hsub_u, ← PowerSeries.coe_substAlgHom hsub_u, map_one]
  rw [hsub_one, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hsub_u,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hsub_u]
  exact mvPlethysticMoebiusTransform_mvPlethysticDivisorTransform ψ hψ1 hψ_mul hf

/-- **Right inverse law for multivariate plethystic exponential and logarithm**:
$\mathrm{PExp}_\psi(\mathrm{PLog}_\psi(g)) = g$ whenever `constantCoeff g = 1`. -/
theorem mvPlethysticExpWith_mvPlethysticLogWith
    (ψ : ℕ → A →+* A) (hψ1 : ψ 1 = RingHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {g : MvPowerSeries σ A} (hg : constantCoeff g = 1) :
    mvPlethysticExpWith ψ (mvPlethysticLogWith ψ g) = g := by
  rw [mvPlethysticExpWith_def, mvPlethysticLogWith_def]
  have hg1 : constantCoeff (g - 1) = 0 := by simp [hg]
  have hsub_g : PowerSeries.HasSubst (g - 1) := PowerSeries.HasSubst.of_constantCoeff_zero hg1
  have hlog0 : constantCoeff ((PowerSeries.log A).subst (g - 1)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hg1 _ PowerSeries.constantCoeff_log
  rw [mvPlethysticDivisorTransform_mvPlethysticMoebiusTransform ψ hψ1 hψ_mul hlog0,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub_g,
    PowerSeries.subst_exp_log, PowerSeries.subst_add hsub_g, PowerSeries.subst_X hsub_g,
    ← PowerSeries.coe_substAlgHom hsub_g, map_one]
  ring

omit [Algebra ℚ A] in
private lemma coeff_pow_eq_zero_of_degree_lt {h : MvPowerSeries σ A} (hh : constantCoeff h = 0) :
    ∀ {n : ℕ} {d : σ →₀ ℕ}, d.degree < n → coeff d (h ^ n) = 0
  | 0, _, hd => by omega
  | n + 1, d, hd => by
    classical
    rw [pow_succ, coeff_mul, Finset.sum_eq_zero]
    intro p hp
    rcases p with ⟨u, v⟩
    dsimp only
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases eq_or_ne v 0 with rfl | hv
    · have h0 : coeff 0 h = 0 := by simpa [coeff_zero_eq_constantCoeff_apply] using hh
      rw [h0, mul_zero]
    · have hv_pos : 0 < v.degree := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv
        have hvi : 0 < v i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        exact lt_of_lt_of_le hvi
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
      have hdeg : u.degree + v.degree = d.degree := by
        rw [← hp, map_add]
      rw [coeff_pow_eq_zero_of_degree_lt hh (by omega), zero_mul]

/-- Formal exponential addition law under substitution on zero-constant-term multivariate power
series. -/
private theorem subst_exp_add {h₁ h₂ : MvPowerSeries σ A}
    (hh₁ : constantCoeff h₁ = 0) (hh₂ : constantCoeff h₂ = 0) :
    (PowerSeries.exp A).subst (h₁ + h₂) =
      (PowerSeries.exp A).subst h₁ * (PowerSeries.exp A).subst h₂ := by
  classical
  ext d
  set N := d.degree + 1
  have h12 : constantCoeff (h₁ + h₂) = 0 := by simp [hh₁, hh₂]
  have hsubst_eq : ∀ {h : MvPowerSeries σ A} (hh : constantCoeff h = 0) {e : σ →₀ ℕ},
      e.degree < N →
      coeff e ((PowerSeries.exp A).subst h) =
        ∑ n ∈ Finset.range N,
          algebraMap ℚ A (1 / (Nat.factorial n : ℚ)) * coeff e (h ^ n) := by
    intro h hh e he
    rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hh),
      finsum_eq_sum_of_support_subset (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [PowerSeries.coeff_exp, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    · intro n hn
      simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hn ⊢
      by_contra! hle
      exact hn (by rw [coeff_pow_eq_zero_of_degree_lt hh (lt_of_lt_of_le he hle), smul_zero])
  rw [hsubst_eq h12 (Nat.lt_succ_self d.degree), coeff_mul]
  have hprod_sum :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        coeff p.1 ((PowerSeries.exp A).subst h₁) * coeff p.2 ((PowerSeries.exp A).subst h₂)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (∑ i ∈ Finset.range N,
          algebraMap ℚ A (1 / (Nat.factorial i : ℚ)) * coeff p.1 (h₁ ^ i)) *
        (∑ j ∈ Finset.range N,
          algebraMap ℚ A (1 / (Nat.factorial j : ℚ)) * coeff p.2 (h₂ ^ j)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases p with ⟨u, v⟩
    dsimp only
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have huv_deg : u.degree + v.degree = d.degree := by rw [← hp, map_add]
    rw [hsubst_eq hh₁ (by omega), hsubst_eq hh₂ (by omega)]
  rw [hprod_sum]
  have hswap :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        (∑ i ∈ Finset.range N,
          algebraMap ℚ A (1 / (Nat.factorial i : ℚ)) * coeff p.1 (h₁ ^ i)) *
        (∑ j ∈ Finset.range N,
          algebraMap ℚ A (1 / (Nat.factorial j : ℚ)) * coeff p.2 (h₂ ^ j))) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        algebraMap ℚ A (1 / (Nat.factorial i : ℚ)) *
          algebraMap ℚ A (1 / (Nat.factorial j : ℚ)) * coeff d (h₁ ^ i * h₂ ^ j) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
    ring
  rw [hswap]
  have htrunc_ij :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        algebraMap ℚ A (1 / (Nat.factorial i : ℚ)) *
          algebraMap ℚ A (1 / (Nat.factorial j : ℚ)) * coeff d (h₁ ^ i * h₂ ^ j)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if i + j < N then
          algebraMap ℚ A (1 / (Nat.factorial i : ℚ)) *
            algebraMap ℚ A (1 / (Nat.factorial j : ℚ)) * coeff d (h₁ ^ i * h₂ ^ j)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rfl
    · have hzero : coeff d (h₁ ^ i * h₂ ^ j) = 0 := by
        rw [coeff_mul, Finset.sum_eq_zero]
        intro p hp
        rcases p with ⟨u, v⟩
        dsimp only
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have huv_deg : u.degree + v.degree = d.degree := by rw [← hp, map_add]
        rcases lt_or_ge u.degree i with hu | hu
        · rw [coeff_pow_eq_zero_of_degree_lt hh₁ hu, zero_mul]
        · have hv : v.degree < j := by omega
          rw [coeff_pow_eq_zero_of_degree_lt hh₂ hv, mul_zero]
      rw [hzero, mul_zero]
  rw [htrunc_ij]
  have hanti :
      (∑ n ∈ Finset.range N,
        algebraMap ℚ A (1 / (Nat.factorial n : ℚ)) * coeff d ((h₁ + h₂) ^ n)) =
      ∑ n ∈ Finset.range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        algebraMap ℚ A (1 / (Nat.factorial p.1 : ℚ)) *
          algebraMap ℚ A (1 / (Nat.factorial p.2 : ℚ)) * coeff d (h₁ ^ p.1 * h₂ ^ p.2) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(Commute.all h₁ h₂).add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff_fac :
        algebraMap ℚ A (1 / (Nat.factorial n : ℚ)) * ((n.choose i : ℕ) : A) =
        algebraMap ℚ A (1 / (Nat.factorial i : ℚ)) *
          algebraMap ℚ A (1 / (Nat.factorial (n - i) : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_mul]
      congr 1
      have hfact :
          (n.choose i : ℚ) * (Nat.factorial i : ℚ) * (Nat.factorial (n - i) : ℚ) =
            (Nat.factorial n : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
      have h1 : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h2 : (Nat.factorial (n - i) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
      have h3 : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
      linarith
    have hmul :
        h₁ ^ i * h₂ ^ (n - i) * ((n.choose i : ℕ) : MvPowerSeries σ A) =
        n.choose i • (h₁ ^ i * h₂ ^ (n - i)) := by
      rw [nsmul_eq_mul, mul_comm]
    rw [hmul, map_nsmul, nsmul_eq_mul]
    dsimp only
    calc
      algebraMap ℚ A (1 / (Nat.factorial n : ℚ)) *
          (↑(n.choose i) * coeff d (h₁ ^ i * h₂ ^ (n - i)))
          = (algebraMap ℚ A (1 / (Nat.factorial n : ℚ)) * ↑(n.choose i)) *
              coeff d (h₁ ^ i * h₂ ^ (n - i)) := by ring
      _ = algebraMap ℚ A (1 / (Nat.factorial i : ℚ)) *
            algebraMap ℚ A (1 / (Nat.factorial (n - i) : ℚ)) *
            coeff d (h₁ ^ i * h₂ ^ (n - i)) := by rw [hcoeff_fac]
  rw [hanti]
  symm
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨⟨_, _⟩, hij⟩
      exact ⟨i + j, hij, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hn⟩
  · intro m _ n _ hmn
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hm hn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm hn
    exact hmn (hm.symm.trans hn)

/-- **Exponential addition law for `mvPlethysticExpWith`**:
$\mathrm{PExp}_\psi(f_1 + f_2) = \mathrm{PExp}_\psi(f_1) \cdot \mathrm{PExp}_\psi(f_2)$. -/
theorem mvPlethysticExpWith_add (ψ : ℕ → A →+* A) (f₁ f₂ : MvPowerSeries σ A) :
    mvPlethysticExpWith ψ (f₁ + f₂) = mvPlethysticExpWith ψ f₁ * mvPlethysticExpWith ψ f₂ := by
  rw [mvPlethysticExpWith_def, map_add,
    subst_exp_add (constantCoeff_mvPlethysticDivisorTransform ψ f₁)
      (constantCoeff_mvPlethysticDivisorTransform ψ f₂),
    ← mvPlethysticExpWith_def, ← mvPlethysticExpWith_def]

/-- **Logarithmic multiplication law for `mvPlethysticLogWith`** on principal units. -/
theorem mvPlethysticLogWith_mul (ψ : ℕ → A →+* A) {g₁ g₂ : MvPowerSeries σ A}
    (hg₁ : constantCoeff g₁ = 1) (hg₂ : constantCoeff g₂ = 1) :
    mvPlethysticLogWith ψ (g₁ * g₂) = mvPlethysticLogWith ψ g₁ + mvPlethysticLogWith ψ g₂ := by
  rw [mvPlethysticLogWith_def, mvPlethysticLogWith_def, mvPlethysticLogWith_def, ← map_add]
  congr 1
  set y₁ := (PowerSeries.log A).subst (g₁ - 1)
  set y₂ := (PowerSeries.log A).subst (g₂ - 1)
  have hy₁ : constantCoeff y₁ = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by simp [hg₁]) _ PowerSeries.constantCoeff_log
  have hy₂ : constantCoeff y₂ = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by simp [hg₂]) _ PowerSeries.constantCoeff_log
  have hexp₁ : (PowerSeries.exp A).subst y₁ = g₁ := by
    have hsub : PowerSeries.HasSubst (g₁ - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hg₁])
    rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub,
      PowerSeries.subst_exp_log, PowerSeries.subst_add hsub, PowerSeries.subst_X hsub,
      ← PowerSeries.coe_substAlgHom hsub, map_one]
    ring
  have hexp₂ : (PowerSeries.exp A).subst y₂ = g₂ := by
    have hsub : PowerSeries.HasSubst (g₂ - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hg₂])
    rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub,
      PowerSeries.subst_exp_log, PowerSeries.subst_add hsub, PowerSeries.subst_X hsub,
      ← PowerSeries.coe_substAlgHom hsub, map_one]
    ring
  have hexp₁₂ : (PowerSeries.exp A).subst (y₁ + y₂) = g₁ * g₂ := by
    rw [subst_exp_add hy₁ hy₂, hexp₁, hexp₂]
  have hsub₁₂ : PowerSeries.HasSubst (y₁ + y₂) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hy₁, hy₂])
  have hsub_one : (PowerSeries.exp A).subst (y₁ + y₂) - 1 =
      (PowerSeries.exp A - 1).subst (y₁ + y₂) := by
    rw [PowerSeries.subst_sub hsub₁₂, ← PowerSeries.coe_substAlgHom hsub₁₂, map_one]
  rw [← hexp₁₂, hsub_one,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hsub₁₂,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hsub₁₂]

/-- Multivariate plethystic exponential at `0` equals `1`. -/
@[simp, grind =]
theorem mvPlethysticExpWith_zero (ψ : ℕ → A →+* A) :
    mvPlethysticExpWith ψ (0 : MvPowerSeries σ A) = 1 := by
  rw [mvPlethysticExpWith_def, map_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp]
  simp

/-- Multivariate plethystic logarithm at `1` equals `0`. -/
@[simp, grind =]
theorem mvPlethysticLogWith_one (ψ : ℕ → A →+* A) :
    mvPlethysticLogWith ψ (1 : MvPowerSeries σ A) = 0 := by
  rw [mvPlethysticLogWith_def, sub_self,
    PowerSeries.subst_zero_of_constantCoeff_zero PowerSeries.constantCoeff_log, map_zero]

/-- Multiplicative inverse inside `mvPlethysticLogWith` negates the plethystic logarithm. -/
theorem mvPlethysticLogWith_inv_eq_neg {k : Type*} [Field k] [Algebra ℚ k]
    (ψ : ℕ → k →+* k) {g : MvPowerSeries σ k} (hg : constantCoeff g = 1) :
    mvPlethysticLogWith ψ g⁻¹ = -mvPlethysticLogWith ψ g := by
  have hg_inv : constantCoeff g⁻¹ = 1 := by rw [constantCoeff_inv, hg, inv_one]
  have hmul :
      mvPlethysticLogWith ψ (g⁻¹ * g) = mvPlethysticLogWith ψ g⁻¹ + mvPlethysticLogWith ψ g :=
    mvPlethysticLogWith_mul ψ hg_inv hg
  rw [MvPowerSeries.inv_mul_cancel g (by simp [hg]), mvPlethysticLogWith_one] at hmul
  exact eq_neg_of_add_eq_zero_left hmul.symm

/-- Naturality of `mvPlethysticMoebiusTransform` under a coefficient ring homomorphism commuting
with the Adams operations. -/
theorem map_mvPlethysticMoebiusTransform {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) (ψA : ℕ → A →+* A) (ψB : ℕ → B →+* B)
    (hφ : ∀ j : ℕ, φ.comp (ψA j) = (ψB j).comp φ) (h : MvPowerSeries σ A) :
    (mvPlethysticMoebiusTransform ψA h).map φ = mvPlethysticMoebiusTransform ψB (h.map φ) := by
  ext d
  rw [coeff_map, mvPlethysticMoebiusTransform_def, mvPlethysticMoebiusTransform_def]
  change φ (if d.support.gcd d = 0 then (0 : A) else _) =
    if d.support.gcd d = 0 then (0 : B) else _
  split_ifs
  · simp
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, RingHom.map_rat_algebraMap, coeff_map]
    congr 1
    exact DFunLike.congr_fun (hφ j) (coeff (divNat d j) h)

/-- Naturality of `mvPlethysticLogWith` under a coefficient ring homomorphism commuting with the
Adams operations. -/
theorem map_mvPlethysticLogWith {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) (ψA : ℕ → A →+* A) (ψB : ℕ → B →+* B)
    (hφ : ∀ j : ℕ, φ.comp (ψA j) = (ψB j).comp φ) {g : MvPowerSeries σ A}
    (hg : constantCoeff g = 1) :
    (mvPlethysticLogWith ψA g).map φ = mvPlethysticLogWith ψB (g.map φ) := by
  rw [mvPlethysticLogWith_def, mvPlethysticLogWith_def, map_mvPlethysticMoebiusTransform φ ψA ψB hφ]
  congr 1
  have hsub : PowerSeries.HasSubst (g - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hg])
  rw [PowerSeries.map_subst hsub, PowerSeries.map_log, map_sub, map_one]

end PlethysticTransforms

end MvPowerSeries
