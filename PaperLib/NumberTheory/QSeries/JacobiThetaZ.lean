module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval

import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Bilateral Jacobi Theta Series $\Theta(z, q)$ and Jacobi's $f_1^3$ Identity

This module develops formal Laurent-coefficient extraction in $z$ over
`(LaurentPolynomial R)⟦X⟧`, the bilateral Jacobi theta series $\Theta(z, q)$, Jacobi's triple
product in `(LaurentPolynomial R)⟦X⟧`, and Jacobi's identity for $f_1(q)^3$:

1. **Laurent coefficient extraction (`laurentCoeffZ`, `constantTermZ`, `laurentMulPow`)**:
   extracting $[z^m]$ and the constant term $\mathrm{CT}_z$ from `(LaurentPolynomial R)⟦X⟧`,
   linearity and scalar-series factoring laws, $z \mapsto z^k$ invariance of $\mathrm{CT}_z$, and
   modular residue vanishing `PowerSeries.coeffZ_mul_eq_zero_of_mod`.
2. **Bilateral theta series $\Theta(z, q)$**:
   $\Theta(z, q) = \sum_{r \in \mathbb{Z}} z^r q^{r(r+1)/2}$, its finite truncated product formula
   `PowerSeries.thetaZ_eq_prod_trunc`, and Jacobi's triple product
   $\Theta(z, q) = f_1 (-z q; q)_\infty (-z^{-1}; q)_\infty$ (`PowerSeries.thetaZ_eq_tprod`).
3. **Jacobi's $f_1^3$ identity**:
   $f_1(q)^3 = \sum_{k \ge 0} (-1)^k (2k + 1) q^{k(k+1)/2}$
   (`PowerSeries.pentagonalSeries_cube_eq_sum`, `PowerSeries.pentagonalSeries_cube_eq_tsum`).

## Main declarations

* `PowerSeries.laurentCoeffZ`, `PowerSeries.constantTermZ`, `PowerSeries.laurentMulPow`,
  `PowerSeries.constantTermZ_map_laurentMulPow`, `PowerSeries.coeffZ_mul_eq_zero_of_mod`.
* `PowerSeries.thetaZ`, `PowerSeries.thetaZ_eq_prod_trunc`, `PowerSeries.thetaZ_eq_tprod`.
* `PowerSeries.pentagonalSeries_cube_eq_sum`, `PowerSeries.pentagonalSeries_cube_eq_tsum`.

## References

* Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of $2$*, arXiv:2609.11813
  (2026) (source licensed under CC0 1.0).
-/

public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Laurent Coefficient Extraction and Constant Term in $z$ -/

section LaurentExtraction

private lemma laurent_coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma laurent_coeff_mul_C {R : Type*} [Semiring R] (p : LaurentPolynomial R) (r : R)
    (m : ℤ) : (p * LaurentPolynomial.C r).coeff m = p.coeff m * r := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, AddMonoidAlgebra.coeff_add, hx, hy]
  | single a b =>
    have hC : (LaurentPolynomial.C r : LaurentPolynomial R) = AddMonoidAlgebra.single 0 r := rfl
    rw [hC, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- Extract the coefficient of $z^m$ from a formal $q$-series over `LaurentPolynomial R`. -/
@[expose] noncomputable def laurentCoeffZ {R : Type*} [Semiring R] (m : ℤ)
    (f : (LaurentPolynomial R)⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ (coeff n f).coeff m

lemma laurentCoeffZ_def {R : Type*} [Semiring R] (m : ℤ) (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m f = mk fun n ↦ (coeff n f).coeff m := rfl

/-- Extract the constant term $\mathrm{CT}_z$ in $z$ from `(LaurentPolynomial R)⟦X⟧`. -/
noncomputable abbrev constantTermZ {R : Type*} [Semiring R]
    (f : (LaurentPolynomial R)⟦X⟧) : R⟦X⟧ :=
  laurentCoeffZ 0 f

section SemiringExtraction
variable {R : Type*} [Semiring R]

@[simp, grind =] lemma coeff_coeffZ (m : ℤ) (n : ℕ) (f : (LaurentPolynomial R)⟦X⟧) :
    coeff n (laurentCoeffZ m f) = (coeff n f).coeff m := coeff_mk n _

@[simp, grind =] lemma coeffZ_zero (m : ℤ) :
    laurentCoeffZ m (0 : (LaurentPolynomial R)⟦X⟧) = 0 := by
  ext n; simp

@[simp, grind =] lemma coeffZ_one (m : ℤ) :
    laurentCoeffZ m (1 : (LaurentPolynomial R)⟦X⟧) = if m = 0 then 1 else 0 := by
  ext n; rcases n with _ | n
  · simp only [coeff_coeffZ, coeff_zero_eq_constantCoeff, map_one, LaurentPolynomial.coeff_one]
    split_ifs <;> simp
  · rw [coeff_coeffZ, coeff_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
      FunLike.coe_zero, Pi.zero_apply]
    split_ifs <;> simp [coeff_one]

@[simp, grind =] lemma coeffZ_add (m : ℤ) (f g : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (f + g) = laurentCoeffZ m f + laurentCoeffZ m g := by
  ext n; simp [AddMonoidAlgebra.coeff_add]

lemma coeffZ_nsmul (m : ℤ) (c : ℕ) (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (c • f) = c • laurentCoeffZ m f := by
  ext n; simp

@[simp, grind =] lemma coeffZ_smul (m : ℤ) (c : R) (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (C (LaurentPolynomial.C c) * f) = C c * laurentCoeffZ m f := by
  ext n; simp [LaurentPolynomial.coeff_C_mul]

@[simp, grind =] lemma coeffZ_map_C_mul (m : ℤ) (c : R⟦X⟧) (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (map LaurentPolynomial.C c * f) = c * laurentCoeffZ m f := by
  ext n
  simp only [coeff_coeffZ, coeff_mul, laurent_coeff_finset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_map, LaurentPolynomial.coeff_C_mul]

@[simp, grind =] lemma coeffZ_mul_map_C (m : ℤ) (f : (LaurentPolynomial R)⟦X⟧) (c : R⟦X⟧) :
    laurentCoeffZ m (f * map LaurentPolynomial.C c) = laurentCoeffZ m f * c := by
  ext n
  simp only [coeff_coeffZ, coeff_mul, laurent_coeff_finset_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_map, laurent_coeff_mul_C]

@[simp, grind =] lemma coeffZ_map_C (m : ℤ) (c : R⟦X⟧) :
    laurentCoeffZ m (map LaurentPolynomial.C c) = if m = 0 then c else 0 := by
  have h := coeffZ_map_C_mul (R := R) m c 1
  simp only [mul_one, coeffZ_one] at h
  rw [h]; split_ifs <;> simp

lemma coeffZ_map {S : Type*} [Semiring S] (φ : R →+* S) (m : ℤ)
    (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (map (AddMonoidAlgebra.mapRingHom ℤ φ) f) = map φ (laurentCoeffZ m f) := by
  ext n
  rw [coeff_coeffZ, coeff_map, coeff_map, coeff_coeffZ, AddMonoidAlgebra.coeff_mapRingHom]

lemma coeffZ_X_pow_mul (m : ℤ) (k : ℕ) (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (X ^ k * f) = X ^ k * laurentCoeffZ m f := by
  ext n
  simp only [coeff_coeffZ, coeff_X_pow_mul']
  split_ifs <;> simp

lemma coeffZ_C_T_mul (m d : ℤ) (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (C (LaurentPolynomial.T d) * f) = laurentCoeffZ (m - d) f := by
  ext n
  simp only [coeff_coeffZ, coeff_C_mul, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T]

lemma coeffZ_eq_zero_of_forall {m : ℤ} {f : (LaurentPolynomial R)⟦X⟧}
    (hf : ∀ n : ℕ, (coeff n f).coeff m = 0) : laurentCoeffZ m f = 0 := by
  ext n; simpa using hf n

end SemiringExtraction

/-- Map a Laurent polynomial via $z \mapsto z^k$ (`T m ↦ T (m * k)`). -/
@[expose] noncomputable def laurentMulPow (R : Type*) [CommSemiring R] (k : ℤ) :
    LaurentPolynomial R →+* LaurentPolynomial R :=
  AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulRight k)

lemma laurentMulPow_def (R : Type*) [CommSemiring R] (k : ℤ) :
    laurentMulPow R k = AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.mulRight k) := rfl

@[simp] lemma laurentMulPow_T {R : Type*} [CommSemiring R] (k m : ℤ) :
    laurentMulPow R k (LaurentPolynomial.T m) = LaurentPolynomial.T (m * k) := by
  simp only [laurentMulPow_def, AddMonoidAlgebra.mapDomainRingHom_apply, LaurentPolynomial.T,
    AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp] lemma laurentMulPow_C {R : Type*} [CommSemiring R] (k : ℤ) (r : R) :
    laurentMulPow R k (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  rw [laurentMulPow_def, AddMonoidAlgebra.mapDomainRingHom_apply]
  have hC : (LaurentPolynomial.C r : LaurentPolynomial R) = AddMonoidAlgebra.single (0 : ℤ) r := rfl
  rw [hC, AddMonoidAlgebra.mapDomain_single]; simp

@[simp] lemma coeff_laurentMulPow_zero {R : Type*} [CommSemiring R] {k : ℤ} (hk : k ≠ 0)
    (p : LaurentPolynomial R) : (laurentMulPow R k p).coeff 0 = p.coeff 0 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, AddMonoidAlgebra.coeff_add, hx, hy]
  | single m r =>
    rw [laurentMulPow_def, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hm : m = 0
    · simp [hm]
    · simp [hm, hk, Ne.symm hm]

/-- Scaling $z \mapsto z^k$ for $k \ne 0$ preserves $\mathrm{CT}_z$. -/
theorem constantTermZ_map_laurentMulPow {R : Type*} [CommSemiring R] {k : ℤ} (hk : k ≠ 0)
    (f : (LaurentPolynomial R)⟦X⟧) :
    constantTermZ (map (laurentMulPow R k) f) = constantTermZ f := by
  ext n; simp [coeff_laurentMulPow_zero hk]

@[simp] lemma coeffZ_sub {R : Type*} [Ring R] (m : ℤ) (f g : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (f - g) = laurentCoeffZ m f - laurentCoeffZ m g := by
  ext n; simp [AddMonoidAlgebra.coeff_sub]

@[simp] lemma coeffZ_neg {R : Type*} [Ring R] (m : ℤ) (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (-f) = -laurentCoeffZ m f := by
  ext n; simp [AddMonoidAlgebra.coeff_neg]

lemma coeffZ_expand {R : Type*} [CommRing R] (m : ℤ) {k : ℕ} (hk : k ≠ 0)
    (f : (LaurentPolynomial R)⟦X⟧) :
    laurentCoeffZ m (expand k hk f) = expand k hk (laurentCoeffZ m f) := by
  ext n
  by_cases hd : k ∣ n
  · obtain ⟨q, rfl⟩ := hd; simp [coeff_expand_mul]
  · simp [coeff_expand_of_not_dvd k hk _ hd]

/-- If every $z$-exponent of $f$ has residue $a \bmod m$, every $z$-exponent of $g$ has
residue $b \bmod m$, and $a + b \not\equiv c \pmod{m}$, then $[z^c](f g) = 0$. -/
theorem coeffZ_mul_eq_zero_of_mod {R : Type*} [Semiring R] {m : ℤ}
    (a b c : ℤ) (hmod : (a + b) % m ≠ c % m)
    {f g : (LaurentPolynomial R)⟦X⟧}
    (hf : ∀ n r, (coeff n f).coeff r ≠ 0 → r % m = a % m)
    (hg : ∀ n r, (coeff n g).coeff r ≠ 0 → r % m = b % m) :
    laurentCoeffZ c (f * g) = 0 := by
  ext n
  rw [coeff_coeffZ, coeff_mul, map_zero, laurent_coeff_finset_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  change ((coeff x.1 f) * (coeff x.2 g)).coeff c = 0
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hru := hf x.1 u (Finsupp.mem_support_iff.mp hu)
  have hrv := hg x.2 v (Finsupp.mem_support_iff.mp hv)
  have hne : u + v ≠ c := by
    intro heq
    have hmod_eq : (u + v) % m = c % m := by rw [heq]
    rw [Int.add_emod, hru, hrv, ← Int.add_emod] at hmod_eq
    exact hmod hmod_eq
  simp [hne]

end LaurentExtraction

/-! ### Bilateral Jacobi Theta Series $\Theta(z, q)$ -/

section ThetaZ

/-- Bilateral Jacobi theta series $\Theta(z, q) = \sum_{r \in \mathbb{Z}} z^r q^{r(r+1)/2}$
in `(LaurentPolynomial R)⟦X⟧`. -/
@[expose] noncomputable def thetaZ (R : Type*) [Semiring R] : (LaurentPolynomial R)⟦X⟧ :=
  mk fun n ↦ ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
    if r * (r + 1) / 2 = (n : ℤ) then LaurentPolynomial.T r else 0

lemma thetaZ_def (R : Type*) [Semiring R] :
    thetaZ R = mk fun n ↦ ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
      if r * (r + 1) / 2 = (n : ℤ) then LaurentPolynomial.T r else 0 := rfl

private lemma two_dvd_int_mul_succ (r : ℤ) : 2 ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma two_mul_nat_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma two_mul_int_cast_tri (k : ℕ) :
    2 * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
  exact_mod_cast two_mul_nat_tri k

private lemma tri_injective : Function.Injective fun k : ℕ ↦ k * (k + 1) / 2 :=
  (strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := two_mul_nat_tri k; have h2 := two_mul_nat_tri (k + 1); nlinarith).injective

private lemma int_tri_nonneg (r : ℤ) : 0 ≤ r * (r + 1) / 2 := by
  rcases le_or_gt 0 r with hr | hr
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · have : 0 ≤ r * (r + 1) := by nlinarith
    exact Int.ediv_nonneg this (by omega)

private lemma mem_Icc_of_tri_le {r : ℤ} {n : ℕ} (h : r * (r + 1) / 2 ≤ (n : ℤ)) :
    r ∈ Finset.Icc (-(n : ℤ) - 1) n := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ r)
  have hmul : r * (r + 1) ≤ 2 * (n : ℤ) := by linarith
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor
  · by_contra hlt; have hle : r ≤ -(n : ℤ) - 2 := by omega
    have hge : 2 * (n : ℤ) < (-r) * (-r - 1) := by nlinarith
    linarith
  · by_contra hgt; have hge : (n : ℤ) + 1 ≤ r := by omega
    nlinarith

private lemma coeff_T_apply {R : Type*} [Semiring R] (a b : ℤ) :
    (LaurentPolynomial.T a : LaurentPolynomial R).coeff b = if a = b then 1 else 0 := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp, grind =] lemma coeff_coeff_thetaZ {R : Type*} [Semiring R] (n : ℕ) (r : ℤ) :
    (coeff n (thetaZ R)).coeff r = if r * (r + 1) / 2 = (n : ℤ) then 1 else 0 := by
  rw [thetaZ_def, coeff_mk, laurent_coeff_finset_sum]
  by_cases h : r * (r + 1) / 2 = (n : ℤ)
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp [h]
    · intro b _ hbr; split_ifs with hb
      · simp [hbr.symm]
      · rfl
    · intro hmem; exact False.elim (hmem (mem_Icc_of_tri_le (le_of_eq h)))
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hb
    · rw [coeff_T_apply]; split_ifs with hbr
      · exact False.elim (h (hbr ▸ hb))
      · rfl
    · rfl

lemma coeff_coeffZ_thetaZ {R : Type*} [Semiring R] (r : ℤ) (n : ℕ) :
    coeff n (laurentCoeffZ r (thetaZ R)) = if r * (r + 1) / 2 = (n : ℤ) then 1 else 0 := by
  rw [coeff_coeffZ, coeff_coeff_thetaZ]

@[simp, grind =] lemma coeffZ_thetaZ {R : Type*} [Semiring R] (r : ℤ) :
    laurentCoeffZ r (thetaZ R) = X ^ (r * (r + 1) / 2).toNat := by
  ext n
  rw [coeff_coeffZ_thetaZ, coeff_X_pow]
  have hn := int_tri_nonneg r
  have hiff : r * (r + 1) / 2 = (n : ℤ) ↔ (r * (r + 1) / 2).toNat = n := by omega
  rw [if_congr hiff rfl rfl]; split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · rfl

lemma constantTermZ_thetaZ {R : Type*} [Semiring R] :
    constantTermZ (thetaZ R) = 1 := by
  simp [coeffZ_thetaZ]

lemma map_thetaZ {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map (AddMonoidAlgebra.mapRingHom ℤ φ) (thetaZ R) = thetaZ S := by
  ext n r
  rw [coeff_map, AddMonoidAlgebra.coeff_mapRingHom]
  change φ ((coeff n (thetaZ R)).coeff r) = (coeff n (thetaZ S)).coeff r
  simp only [coeff_coeff_thetaZ]
  split_ifs <;> simp

lemma coeff_thetaZ_eq_add_of_tri {R : Type*} [Semiring R] (k : ℕ) :
    coeff (k * (k + 1) / 2) (thetaZ R) =
      LaurentPolynomial.T (k : ℤ) + LaurentPolynomial.T (-((k : ℤ) + 1)) := by
  ext r
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_T_apply, coeff_T_apply,
    coeff_coeff_thetaZ]
  have h2k := two_mul_int_cast_tri k
  have h2r := Int.mul_ediv_cancel' (two_dvd_int_mul_succ r)
  have hiff : r * (r + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) ↔
      r = (k : ℤ) ∨ r = -((k : ℤ) + 1) := by
    constructor
    · intro h
      have hquad : (2 * r + 1) ^ 2 = (2 * (k : ℤ) + 1) ^ 2 := by nlinarith
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hquad with heq | heq <;> omega
    · rintro (rfl | rfl)
      · linarith
      · have hprod : (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) = (k : ℤ) * ((k : ℤ) + 1) := by
          ring
        have h2q := Int.mul_ediv_cancel' (two_dvd_int_mul_succ (-((k : ℤ) + 1)))
        linarith
  by_cases hk1 : (k : ℤ) = r
  · have htri : r * (r + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := hiff.mpr (Or.inl hk1.symm)
    simp only [htri, hk1, ↓reduceIte]
    have hne : -1 + -r ≠ r := by omega
    simp [hne]
  · by_cases hk2 : -((k : ℤ) + 1) = r
    · have htri : r * (r + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := hiff.mpr (Or.inr hk2.symm)
      simp only [htri, hk1, hk2, ↓reduceIte, zero_add]
    · have htri : ¬ r * (r + 1) / 2 = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
        rw [hiff]; rintro (h | h) <;> [exact hk1 h.symm; exact hk2 h.symm]
      simp only [htri, hk1, hk2, ↓reduceIte, add_zero]

lemma coeff_thetaZ_eq_zero_of_not_tri {R : Type*} [Semiring R] {n : ℕ}
    (hn : ∀ k : ℕ, k * (k + 1) / 2 ≠ n) : coeff n (thetaZ R) = 0 := by
  ext r
  rw [coeff_coeff_thetaZ, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  split_ifs with h
  · exfalso
    rcases le_or_gt 0 r with hr | hr
    · refine hn r.toNat ?_
      have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ r)
      have h2k := two_mul_int_cast_tri r.toNat
      have hrt : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
      rw [hrt] at h2k
      have hsq : ((r.toNat * (r.toNat + 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by linarith
      exact Int.ofNat.inj hsq
    · refine hn (-r - 1).toNat ?_
      have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ r)
      have h2k := two_mul_int_cast_tri (-r - 1).toNat
      have hrt : ((-r - 1).toNat : ℤ) = -r - 1 := Int.toNat_of_nonneg (by omega)
      rw [hrt] at h2k
      have hsq : ((((-r - 1).toNat * ((-r - 1).toNat + 1) / 2 : ℕ) : ℤ)) = (n : ℤ) := by
        nlinarith
      exact Int.ofNat.inj hsq
  · rfl

lemma hasSum_thetaZ (R : Type*) [Semiring R] [TopologicalSpace (LaurentPolynomial R)] :
    HasSum (fun r : ℤ ↦
      C (LaurentPolynomial.T r : LaurentPolynomial R) * (X ^ (r * (r + 1) / 2).toNat))
      (thetaZ R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hfin : (fun r : ℤ ↦ coeff n (C (LaurentPolynomial.T r : LaurentPolynomial R) *
      (X ^ (r * (r + 1) / 2).toNat))) =
      fun r : ℤ ↦ if r * (r + 1) / 2 = (n : ℤ) then (LaurentPolynomial.T r : LaurentPolynomial R)
        else 0 := by
    ext1 r; rw [coeff_C_mul, coeff_X_pow]; have hn := int_tri_nonneg r
    have hiff : r * (r + 1) / 2 = (n : ℤ) ↔ (r * (r + 1) / 2).toNat = n := by omega
    rw [if_congr hiff rfl rfl]; split_ifs with h1 h2 h2
    · simp
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · simp
  rw [hfin, thetaZ_def, coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  split_ifs with heq
  · exact False.elim (hr (mem_Icc_of_tri_le (le_of_eq heq)))
  · rfl

private lemma tri_pred_add_self (n : ℕ) : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
    have h1 := two_mul_nat_tri m; have h2 := two_mul_nat_tri (m + 1)
    exact Nat.mul_left_cancel (by decide : 0 < 2) (by linarith)

private lemma jacobiTerm_zX_zInv {R : Type*} [CommRing R] (r : ℤ) :
    jacobiTerm (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X)
      (C (LaurentPolynomial.T (-1 : ℤ))) r =
      C (LaurentPolynomial.T r) * X ^ (r * (r + 1) / 2).toNat := by
  cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, mul_pow, ← map_pow,
      LaurentPolynomial.T_pow]
    rw [mul_assoc, mul_comm (X ^ (n * (n + 1) / 2)), ← mul_assoc, ← map_mul,
      ← LaurentPolynomial.T_add]
    have htri : (n : ℤ) * ((n : ℤ) + 1) / 2 = (n * (n + 1) / 2 : ℕ) := by
      have h1 := two_mul_int_cast_tri n
      have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ (n : ℤ))
      linarith
    have hdiff : ((n * (n + 1) / 2 : ℕ) : ℤ) * 1 + ((n * (n - 1) / 2 : ℕ) : ℤ) * -1 = n := by
      have hnat := congrArg (Nat.cast : ℕ → ℤ) (tri_pred_add_self n)
      rw [Nat.cast_add] at hnat; linarith
    rw [hdiff, htri, Int.toNat_natCast]
  | negSucc n =>
    simp only [jacobiTerm_negSucc, mul_pow, ← map_pow, LaurentPolynomial.T_pow]
    rw [mul_assoc, mul_comm (X ^ (n * (n + 1) / 2)), ← mul_assoc, ← map_mul,
      ← LaurentPolynomial.T_add]
    have hdiff : ((n * (n + 1) / 2 : ℕ) : ℤ) * 1 +
        (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) * -1 = Int.negSucc n := by
      have hnat := congrArg (Nat.cast : ℕ → ℤ) (tri_pred_add_self (n + 1))
      rw [Nat.add_sub_cancel, Nat.mul_comm (n + 1) n, Nat.cast_add, Nat.cast_succ] at hnat
      change _ = -((n : ℤ) + 1); linarith
    have htri : (Int.negSucc n * (Int.negSucc n + 1) / 2).toNat = n * (n + 1) / 2 := by
      have he : Int.negSucc n * (Int.negSucc n + 1) / 2 = (n * (n + 1) / 2 : ℕ) := by
        change (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) / 2 = _
        have h1 := two_mul_int_cast_tri n
        have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ (-((n : ℤ) + 1)))
        have hsq : (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
        linarith
      rw [he, Int.toNat_natCast]
    rw [hdiff, htri]

private lemma X_pow_dvd_jacobiTerm_zX_zInv {R : Type*} [CommRing R] (r : ℤ) :
    (X : (LaurentPolynomial R)⟦X⟧) ^ (r * (r + 1) / 2).toNat ∣
      jacobiTerm (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X)
        (C (LaurentPolynomial.T (-1 : ℤ))) r := by
  rw [jacobiTerm_zX_zInv]; exact dvd_mul_left _ _

private lemma dvd_qPochhammer_sub_one_ps {R : Type*} [CommRing R] (a q : R) (d : ℕ) :
    a ∣ qPochhammer a q d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [qPochhammer_succ_right, show qPochhammer a q d * (1 - a * q ^ d) - 1 =
      (qPochhammer a q d - 1) - a * (qPochhammer a q d * q ^ d) by ring]
    exact dvd_sub ih (dvd_mul_right a _)

private lemma dvd_qPochhammer_self_sub_self_ps {R : Type*} [CommRing R] (q : R) {M m : ℕ}
    (hMm : M ≤ m) : q ^ (M + 1) ∣ qPochhammer q q m - qPochhammer q q M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
  rw [qPochhammer_add, ← mul_sub_one, ← pow_succ']
  exact dvd_mul_of_dvd_right (dvd_qPochhammer_sub_one_ps (q ^ (M + 1)) q d) _

private lemma dvd_unit_mul_qPoch_qBinom_ps {R : Type*} [CommRing R] (q : R) {M N j : ℕ}
    (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
      (qPochhammer q q N * qBinom q (2 * N) j - 1) := by
  have hmul : (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
        (qPochhammer q q N * qBinom q (2 * N) j - 1) =
      qPochhammer q q N * qPochhammer q q (2 * N) -
        qPochhammer q q j * qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1; rw [← qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := qPochhammer q q M
  rw [show qPochhammer q q N * qPochhammer q q (2 * N) -
      qPochhammer q q j * qPochhammer q q (2 * N - j) =
      (qPochhammer q q N - P) * qPochhammer q q (2 * N) + P * (qPochhammer q q (2 * N) - P) -
      (qPochhammer q q j - P) * qPochhammer q q (2 * N - j) -
      P * (qPochhammer q q (2 * N - j) - P) by ring]
  exact dvd_sub (dvd_sub (dvd_add
    (dvd_mul_of_dvd_left (dvd_qPochhammer_self_sub_self_ps q hMN) _)
    (dvd_mul_of_dvd_right (dvd_qPochhammer_self_sub_self_ps q (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_qPochhammer_self_sub_self_ps q hMj) _))
    (dvd_mul_of_dvd_right (dvd_qPochhammer_self_sub_self_ps q hMj') _)

/-- Finite truncated product formula for $\Theta(z, q)$ (topology-free): for any $N \ge 2n + 2$,
the $q^n$-coefficient of $\Theta(z, q)$ equals that of
$\prod_{i=0}^{N-1} (1 - q^{i+1})(1 + z q^{i+1})(1 + z^{-1} q^i)$. -/
theorem thetaZ_eq_prod_trunc {R : Type*} [CommRing R] {n N : ℕ} (hN : 2 * n + 2 ≤ N) :
    coeff n (thetaZ R) =
      coeff n ((∏ i ∈ Finset.range N, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1) * X ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i))) := by
  let a : (LaurentPolynomial R)⟦X⟧ := C (LaurentPolynomial.T 1) * X
  let b : (LaurentPolynomial R)⟦X⟧ := C (LaurentPolynomial.T (-1 : ℤ))
  have hab : a * b = X := by
    dsimp [a, b]
    rw [mul_assoc, mul_comm X, ← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.T_zero]
  have ha_pow : ∀ i : ℕ, a * (a * b) ^ i = C (LaurentPolynomial.T 1) * X ^ (i + 1) := by
    intro i; rw [hab]; dsimp [a]; rw [mul_assoc, ← pow_succ']
  have hb_pow : ∀ i : ℕ, b * (a * b) ^ i = C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i := by
    intro i; rw [hab]
  have hdvd : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      (∏ i ∈ Finset.range N, (1 - X ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 + a * (a * b) ^ i)) *
          (∏ i ∈ Finset.range N, (1 + b * (a * b) ^ i)) -
        ∑ r ∈ Finset.Icc (-(N : ℤ)) N, jacobiTerm a b r := by
    have hprod_eq :
        (∏ i ∈ Finset.range N, (1 - X ^ (i + 1))) *
            (∏ i ∈ Finset.range N, (1 + a * (a * b) ^ i)) *
            (∏ i ∈ Finset.range N, (1 + b * (a * b) ^ i)) =
          ∑ r ∈ Finset.Icc (-(N : ℤ)) N,
            (qPochhammer X X N * qBinom X (2 * N) (N + r).toNat) * jacobiTerm a b r := by
      rw [mul_assoc, ← Finset.prod_mul_distrib, ← qPochhammer_self_eq_prod_range,
        ← hab, prod_one_add_mul_one_add_eq_sum_Icc a b N, hab, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun r _ ↦ ?_; rw [← sub_one_mul]
    by_cases hrn : r ∈ Finset.Icc (-(n : ℤ) - 1) n
    · set j : ℕ := (N + r).toNat
      have hj_le : j ≤ 2 * N := by rw [Finset.mem_Icc] at hrn; omega
      have hnj : n ≤ j := by rw [Finset.mem_Icc] at hrn; omega
      have hnj' : n ≤ 2 * N - j := by rw [Finset.mem_Icc] at hrn; omega
      have hdvd_X := dvd_unit_mul_qPoch_qBinom_ps (X : (LaurentPolynomial R)⟦X⟧)
        (by omega : n ≤ N) hnj hnj' hj_le
      have hcc : ∀ m : ℕ, constantCoeff (qPochhammer (X : (LaurentPolynomial R)⟦X⟧) X m) = 1 :=
        fun m ↦ by rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp
      obtain ⟨u, hu⟩ : IsUnit (qPochhammer (X : (LaurentPolynomial R)⟦X⟧) X j *
          qPochhammer X X (2 * N - j)) := by
        rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hu] at hdvd_X
      have hdvd_diff : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
          qPochhammer X X N * qBinom X (2 * N) j - 1 := by
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          dvd_mul_of_dvd_right hdvd_X (u⁻¹ : ((LaurentPolynomial R)⟦X⟧)ˣ).val
      exact dvd_mul_of_dvd_left hdvd_diff _
    · have hle : n + 1 ≤ (r * (r + 1) / 2).toNat := by
        by_contra hlt
        have htri : r * (r + 1) / 2 ≤ (n : ℤ) := by omega
        exact hrn (mem_Icc_of_tri_le htri)
      exact dvd_mul_of_dvd_right ((pow_dvd_pow (X : (LaurentPolynomial R)⟦X⟧) hle).trans
        (X_pow_dvd_jacobiTerm_zX_zInv r)) _
  have h0 : coeff n ((∏ i ∈ Finset.range N, (1 - X ^ (i + 1))) *
      (∏ i ∈ Finset.range N, (1 + a * (a * b) ^ i)) *
      (∏ i ∈ Finset.range N, (1 + b * (a * b) ^ i))) =
      coeff n (∑ r ∈ Finset.Icc (-(N : ℤ)) N, jacobiTerm a b r) := by
    have hcoeff := X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at hcoeff
  simp_rw [ha_pow, hb_pow] at h0
  rw [h0, map_sum]
  have hsum_eq : ∑ r ∈ Finset.Icc (-(N : ℤ)) N, coeff n (jacobiTerm a b r) =
      ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
        if r * (r + 1) / 2 = (n : ℤ) then LaurentPolynomial.T r else 0 := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(n : ℤ) - 1) n ⊆ Finset.Icc (-(N : ℤ)) N)]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [jacobiTerm_zX_zInv, coeff_C_mul, coeff_X_pow]
      have hn := int_tri_nonneg r
      have hiff : r * (r + 1) / 2 = (n : ℤ) ↔ (r * (r + 1) / 2).toNat = n := by omega
      rw [if_congr hiff rfl rfl]; split_ifs with h1 h2 h2
      · simp
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · simp
    · intro r _ hr
      rw [jacobiTerm_zX_zInv, coeff_C_mul, coeff_X_pow]
      split_ifs with heq
      · exfalso; apply hr; apply mem_Icc_of_tri_le
        have hn := int_tri_nonneg r; omega
      · simp
  rw [hsum_eq, thetaZ_def, coeff_mk]

private lemma dvd_one_add_X_pow_trunc {R : Type*} [CommRing R] (c : LaurentPolynomial R)
    (n i : ℕ) (hi : n + 1 ≤ i) :
    (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣ (1 + C c * X ^ i) - 1 := by
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (pow_dvd_pow (X : (LaurentPolynomial R)⟦X⟧) hi) _

private lemma map_C_pentagonalSeries {R : Type*} [CommRing R] :
    map LaurentPolynomial.C (pentagonalSeries R) = pentagonalSeries (LaurentPolynomial R) := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp [coeff_pentagonalSeries_pentagonal]
  · rw [coeff_pentagonalSeries_eq_zero R hn,
      coeff_pentagonalSeries_eq_zero (LaurentPolynomial R) hn, map_zero]

/-- **Jacobi's Triple Product Identity for $\Theta(z, q)$** in `(LaurentPolynomial R)⟦X⟧`:
$\Theta(z, q) = f_1 \cdot (-z q; q)_\infty \cdot (-z^{-1}; q)_\infty$. -/
theorem thetaZ_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace (LaurentPolynomial R)]
    [T2Space (LaurentPolynomial R)] :
    thetaZ R = map LaurentPolynomial.C (pentagonalSeries R) *
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) *
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) := by
  have hP0 := hasProd_one_sub_pow_succ (constantCoeff_X (R := LaurentPolynomial R))
  have hP1 := hasProd_one_add_mul_pow (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X)
    (constantCoeff_X (R := LaurentPolynomial R))
  have hP2 := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1))
    (fun d i hi ↦ dvd_one_add_X_pow_trunc (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) d i
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))
  ext n
  have hd0 : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      (∏' i : ℕ, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1))) -
        ∏ i ∈ Finset.range (2 * n + 2), (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1)) := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, hP0.tprod_eq, coeff_mk, sub_eq_zero]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k ≤ 2 * n + 2)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : (LaurentPolynomial R)⟦X⟧) (by omega : k + 1 ≤ i + 1))
  have hd1 : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) -
        ∏ i ∈ Finset.range (2 * n + 2),
          (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)) := by
    have htprod_rw :
        (∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) =
          ∏' i : ℕ, (1 + (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X) * X ^ i) :=
      congrArg tprod (funext fun i ↦ by rw [mul_assoc, ← pow_succ'])
    rw [htprod_rw, X_pow_dvd_iff]; intro k hk
    rw [map_sub, hP1.tprod_eq, coeff_mk, sub_eq_zero]
    have hprod_rw2 : (∏ i ∈ Finset.range (k + 1),
        (1 + (C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X) * X ^ i)) =
        ∏ i ∈ Finset.range (k + 1),
          (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_succ']
    rw [hprod_rw2]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k + 1 ≤ 2 * n + 2)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    exact dvd_one_add_X_pow_trunc _ k (i + 1) (by omega)
  have hd2 : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      (∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)) -
        ∏ i ∈ Finset.range (2 * n + 2),
          (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i) := by
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, hP2.tprod_eq, coeff_mk, sub_eq_zero]
    refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k + 1 ≤ 2 * n + 2)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    exact dvd_one_add_X_pow_trunc _ k i (by omega)
  have hE : map LaurentPolynomial.C (pentagonalSeries R) =
      ∏' i : ℕ, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1)) := by
    rw [map_C_pentagonalSeries, ← WithPiTopology.tprod_one_sub_X_pow (LaurentPolynomial R)]
  rw [hE]
  set P0 : (LaurentPolynomial R)⟦X⟧ := ∏' i : ℕ, (1 - X ^ (i + 1))
  set P1 : (LaurentPolynomial R)⟦X⟧ :=
    ∏' i : ℕ, (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))
  set P2 : (LaurentPolynomial R)⟦X⟧ :=
    ∏' i : ℕ, (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)
  set Q0 : (LaurentPolynomial R)⟦X⟧ := ∏ i ∈ Finset.range (2 * n + 2), (1 - X ^ (i + 1))
  set Q1 : (LaurentPolynomial R)⟦X⟧ :=
    ∏ i ∈ Finset.range (2 * n + 2),
      (1 + C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))
  set Q2 : (LaurentPolynomial R)⟦X⟧ :=
    ∏ i ∈ Finset.range (2 * n + 2),
      (1 + C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i)
  have hd_prod : (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣ P0 * P1 * P2 - Q0 * Q1 * Q2 := by
    rw [show P0 * P1 * P2 - Q0 * Q1 * Q2 =
      (P0 - Q0) * (P1 * P2) + Q0 * ((P1 - Q1) * P2 + Q1 * (P2 - Q2)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd0 _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)) _)
  have hcoeff := X_pow_dvd_iff.mp hd_prod n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hcoeff
  rw [thetaZ_eq_prod_trunc (n := n) (N := 2 * n + 2) le_rfl, ← hcoeff]

end ThetaZ

/-! ### Jacobi's Identity for $f_1^3$ -/

section JacobiCube

private lemma mul_one_sub_T_neg_one_cancel {R : Type*} [Ring R] {p q : LaurentPolynomial R}
    (h : (1 - LaurentPolynomial.T (-1 : ℤ)) * p = (1 - LaurentPolynomial.T (-1 : ℤ)) * q) :
    p = q := by
  have hsub : (1 - LaurentPolynomial.T (-1 : ℤ)) * (p - q) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact h
  rw [← sub_eq_zero]
  by_contra hpq
  have hne : (p - q).coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 ↦ hpq (AddMonoidAlgebra.coeff_eq_zero.mp h0)
  obtain ⟨m, hm_mem, hm_min⟩ := (p - q).coeff.support.exists_min_image id hne
  have hc : ((1 - LaurentPolynomial.T (-1 : ℤ)) * (p - q)).coeff (m - 1) = 0 := by
    rw [hsub]; rfl
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, sub_apply,
    LaurentPolynomial.T_mul, LaurentPolynomial.coeff_mul_T,
    show m - 1 - (-1 : ℤ) = m by omega] at hc
  have hm1_zero : (p - q).coeff (m - 1) = 0 := by
    by_contra hnz
    have hlt : m ≤ m - 1 := hm_min (m - 1) (Finsupp.mem_support_iff.mpr hnz)
    omega
  rw [hm1_zero, zero_sub, neg_eq_zero] at hc
  exact (Finsupp.mem_support_iff.mp hm_mem) hc

/-- Jacobi's $f_1^3$ identity (coefficient form): over any commutative ring $R$,
$f_1(q)^3 = \sum_{k=0}^\infty (-1)^k (2k + 1) q^{k(k+1)/2}$. -/
theorem pentagonalSeries_cube_eq_sum {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (pentagonalSeries R ^ 3) =
      ∑ k ∈ Finset.range (n + 1),
        if k * (k + 1) / 2 = n then (-1 : R) ^ k * ((2 * k + 1 : ℕ) : R) else 0 := by
  set N : ℕ := 2 * n + 2
  have htrunc := congrArg (LaurentPolynomial.rescale R (-1 : Rˣ)).toRingHom
    (thetaZ_eq_prod_trunc (R := R) (n := n) (N := N) le_rfl)
  rw [← coeff_map, ← coeff_map] at htrunc
  have hres1 : (LaurentPolynomial.rescale R (-1 : Rˣ)).toRingHom
      (LaurentPolynomial.T (1 : ℤ)) = -(LaurentPolynomial.T 1) := by
    change LaurentPolynomial.rescale R (-1 : Rˣ) (LaurentPolynomial.T (1 : ℤ)) = _
    rw [LaurentPolynomial.rescale_T]; simp
  have hresm1 : (LaurentPolynomial.rescale R (-1 : Rˣ)).toRingHom
      (LaurentPolynomial.T (-1 : ℤ)) = -(LaurentPolynomial.T (-1 : ℤ)) := by
    change LaurentPolynomial.rescale R (-1 : Rˣ) (LaurentPolynomial.T (-1 : ℤ)) = _
    rw [LaurentPolynomial.rescale_T]; simp
  have hmap_prod :
      map (LaurentPolynomial.rescale R (-1 : Rˣ)).toRingHom
          ((∏ i ∈ Finset.range N, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1))) *
            (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1) * X ^ (i + 1))) *
            (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i))) =
        (1 - C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R)) *
          ((∏ i ∈ Finset.range N, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1))) *
            (∏ i ∈ Finset.range N,
              (1 - C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1))) *
            (∏ i ∈ Finset.Ico 1 N,
              (1 - C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i))) := by
    simp only [map_mul, map_prod, map_sub, map_add, map_one, map_pow, map_X, map_C, hres1, hresm1]
    have hsplit : (∏ i ∈ Finset.range N,
          (1 + C (-(LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R)) *
            (X : (LaurentPolynomial R)⟦X⟧) ^ i)) =
        (1 - C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R)) *
          ∏ i ∈ Finset.Ico 1 N,
            (1 - C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i) := by
      have hN1 : 1 ≤ N := by omega
      have hsub_rw : (fun i : ℕ ↦
            1 + C (-(LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R)) *
              (X : (LaurentPolynomial R)⟦X⟧) ^ i) =
          fun i : ℕ ↦ 1 - C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * X ^ i :=
        funext fun i ↦ by rw [map_neg, neg_mul, sub_eq_add_neg]
      rw [hsub_rw, show Finset.range N = insert 0 (Finset.Ico 1 N) by
          ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.prod_insert (by simp)]
      simp only [pow_zero, mul_one]
    have hsub1 : (fun i : ℕ ↦
          1 + C (-(LaurentPolynomial.T 1 : LaurentPolynomial R)) *
            (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1)) =
        fun i : ℕ ↦ 1 - C (LaurentPolynomial.T 1 : LaurentPolynomial R) * X ^ (i + 1) :=
      funext fun i ↦ by rw [map_neg, neg_mul, sub_eq_add_neg]
    rw [hsplit, hsub1]; ring
  rw [hmap_prod] at htrunc
  have hsplit_lhs : coeff n (map (LaurentPolynomial.rescale R (-1 : Rˣ)).toRingHom (thetaZ R)) =
      (1 - LaurentPolynomial.T (-1 : ℤ)) *
        ∑ k ∈ Finset.range (n + 1), if k * (k + 1) / 2 = n then
          (-1 : R) ^ k • ∑ j ∈ Finset.range (2 * k + 1),
            LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) else 0 := by
    rw [coeff_map]
    by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = n
    · obtain ⟨k, hk⟩ := htri
      have hk_le : k ≤ n := by
        have := two_mul_nat_tri k
        rcases k with _ | m <;> [omega; nlinarith]
      rw [← hk, coeff_thetaZ_eq_add_of_tri, map_add]
      change LaurentPolynomial.rescale R (-1 : Rˣ) (LaurentPolynomial.T (k : ℤ)) +
          LaurentPolynomial.rescale R (-1 : Rˣ) (LaurentPolynomial.T (-((k : ℤ) + 1))) = _
      rw [LaurentPolynomial.rescale_T, LaurentPolynomial.rescale_T]
      have hsign1 : ((((-1 : Rˣ) ^ (k : ℤ) : Rˣ) : R)) = (-1 : R) ^ k := by
        simp [zpow_natCast]
      have hsign2 : ((((-1 : Rˣ) ^ (-((k : ℤ) + 1)) : Rˣ) : R)) = -((-1 : R) ^ k) := by
        rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          ← inv_pow, inv_neg, inv_one]
        simp [pow_succ']
      rw [hsign1, hsign2]
      have hT : LaurentPolynomial.C ((-1 : R) ^ k) * LaurentPolynomial.T (k : ℤ) +
          LaurentPolynomial.C (-(-1 : R) ^ k) * LaurentPolynomial.T (-((k : ℤ) + 1)) =
          (-1 : R) ^ k •
            (LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-((k : ℤ) + 1))) := by
        simp only [LaurentPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, neg_smul, sub_eq_add_neg, smul_add, smul_neg]
        rw [neg_mul, smul_mul_assoc, one_mul]
      have hgeo : LaurentPolynomial.T (k : ℤ) - LaurentPolynomial.T (-((k : ℤ) + 1)) =
          (1 - (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R)) *
            ∑ j ∈ Finset.range (2 * k + 1), LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have hstep : ∀ j : ℕ, (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) *
            (LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) : LaurentPolynomial R) =
            (LaurentPolynomial.T ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) : LaurentPolynomial R) :=
          fun j ↦ by rw [← LaurentPolynomial.T_add]; congr 1; omega
        simp_rw [hstep]
        rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j ↦
          (LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) : LaurentPolynomial R)) (2 * k + 1)]
        congr 1; simp; congr 2; omega
      have hsum_single : (∑ j ∈ Finset.range (n + 1),
          if j * (j + 1) / 2 = k * (k + 1) / 2 then
            (-1 : R) ^ j • ∑ i ∈ Finset.range (2 * j + 1),
              (LaurentPolynomial.T ((j : ℤ) - i) : LaurentPolynomial R)
          else 0) =
          (-1 : R) ^ k • ∑ i ∈ Finset.range (2 * k + 1),
            (LaurentPolynomial.T ((k : ℤ) - i) : LaurentPolynomial R) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; split_ifs with hj
          · exact False.elim (hjk (tri_injective hj))
          · rfl
        · intro hkmem; exact False.elim (hkmem (Finset.mem_range.mpr (by omega)))
      rw [← hk] at hsum_single
      rw [hT, hgeo, ← mul_smul_comm, hsum_single]
    · push Not at htri
      rw [coeff_thetaZ_eq_zero_of_not_tri htri, map_zero]
      symm
      rw [Finset.sum_eq_zero (fun k _ ↦ by simp [htri k]), mul_zero]
  have h1m : (1 - C (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R)) =
      C (1 - LaurentPolynomial.T (-1 : ℤ)) := by simp
  rw [hsplit_lhs, h1m, coeff_C_mul] at htrunc
  have hcancel := mul_one_sub_T_neg_one_cancel htrunc
  have heval := congrArg (TauCeti.laurentEval (1 : Rˣ)) hcancel
  have heval_lhs : TauCeti.laurentEval (1 : Rˣ)
      (∑ k ∈ Finset.range (n + 1), if k * (k + 1) / 2 = n then
        (-1 : R) ^ k • ∑ j ∈ Finset.range (2 * k + 1),
          (LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) : LaurentPolynomial R)
      else 0) =
      ∑ k ∈ Finset.range (n + 1),
        if k * (k + 1) / 2 = n then (-1 : R) ^ k * ((2 * k + 1 : ℕ) : R) else 0 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [map_smul, map_sum]
      have hones : ∑ j ∈ Finset.range (2 * k + 1),
          TauCeti.laurentEval (1 : Rˣ)
            (LaurentPolynomial.T ((k : ℤ) - (j : ℤ)) : LaurentPolynomial R) =
          ((2 * k + 1 : ℕ) : R) := by
        simp [TauCeti.laurentEval_T]
      rw [hones, smul_eq_mul]
    · simp
  rw [heval_lhs] at heval
  have heval_rhs : TauCeti.laurentEval (1 : Rˣ) (coeff n
      ((∏ i ∈ Finset.range N, (1 - (X : (LaurentPolynomial R)⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range N, (1 - C (LaurentPolynomial.T 1) * X ^ (i + 1))) *
        (∏ i ∈ Finset.Ico 1 N, (1 - C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i)))) =
      coeff n (pentagonalSeries R ^ 3) := by
    let ev : (LaurentPolynomial R) →+* R := (TauCeti.laurentEval (1 : Rˣ)).toRingHom
    change ev (coeff n _) = _
    rw [← coeff_map]
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_X, map_C]
    have hevT : ∀ d : ℤ, ev (LaurentPolynomial.T d) = 1 := fun d ↦ by
      simp [ev, TauCeti.laurentEval_T]
    simp only [hevT, one_mul, map_one]
    have hshift : (∏ i ∈ Finset.Ico 1 N, (1 - (X : R⟦X⟧) ^ i)) =
        ∏ i ∈ Finset.range (N - 1), (1 - (X : R⟦X⟧) ^ (i + 1)) := by
      refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Nat.sub_add_cancel hi.1]
    rw [hshift]
    have hp1 : (X : R⟦X⟧) ^ (n + 1) ∣
        pentagonalSeries R - ∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1)) := by
      rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
      let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
      rw [← WithPiTopology.tprod_one_sub_X_pow R,
        (hasProd_one_sub_pow_succ (constantCoeff_X (R := R))).tprod_eq, coeff_mk]
      refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        (Finset.range_mono (by omega : k ≤ N)) fun i hi ↦ ?_).symm
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega : k + 1 ≤ i + 1))
    have hp2 : (X : R⟦X⟧) ^ (n + 1) ∣
        pentagonalSeries R - ∏ i ∈ Finset.range (N - 1), (1 - (X : R⟦X⟧) ^ (i + 1)) := by
      rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
      let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
      rw [← WithPiTopology.tprod_one_sub_X_pow R,
        (hasProd_one_sub_pow_succ (constantCoeff_X (R := R))).tprod_eq, coeff_mk]
      refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
        (Finset.range_mono (by omega : k ≤ N - 1)) fun i hi ↦ ?_).symm
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega : k + 1 ≤ i + 1))
    set A := ∏ i ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (i + 1))
    set B := ∏ i ∈ Finset.range (N - 1), (1 - (X : R⟦X⟧) ^ (i + 1))
    have hd3 : (X : R⟦X⟧) ^ (n + 1) ∣ pentagonalSeries R ^ 3 - A * A * B := by
      rw [show pentagonalSeries R ^ 3 - A * A * B =
        (pentagonalSeries R - A) * (pentagonalSeries R ^ 2) +
          A * ((pentagonalSeries R - A) * pentagonalSeries R + A * (pentagonalSeries R - B)) by
          ring]
      exact dvd_add (dvd_mul_of_dvd_left hp1 _)
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hp1 _) (dvd_mul_of_dvd_right hp2 A)) A)
    have hcf := X_pow_dvd_iff.mp hd3 n (Nat.lt_succ_self n)
    rw [map_sub, sub_eq_zero] at hcf
    exact hcf.symm
  exact (heval.trans heval_rhs).symm

/-- Jacobi's $f_1^3$ identity as a convergent formal series:
$f_1(q)^3 = \sum'_{k : \mathbb{N}} (-1)^k (2k + 1) q^{k(k+1)/2}$. -/
theorem pentagonalSeries_cube_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    pentagonalSeries R ^ 3 =
      ∑' k : ℕ, ((-1 : R) ^ k * ((2 * k + 1 : ℕ) : R)) • (X : R⟦X⟧) ^ (k * (k + 1) / 2) := by
  symm; refine HasSum.tsum_eq ?_
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [pentagonalSeries_cube_eq_sum]
  have hfin : (fun k : ℕ ↦ coeff n
      (((-1 : R) ^ k * ((2 * k + 1 : ℕ) : R)) • (X : R⟦X⟧) ^ (k * (k + 1) / 2))) =
      fun k : ℕ ↦ if k * (k + 1) / 2 = n then (-1 : R) ^ k * ((2 * k + 1 : ℕ) : R) else 0 := by
    ext1 k; rw [coeff_smul, coeff_X_pow, smul_eq_mul]
    by_cases h : k * (k + 1) / 2 = n
    · simp [h]
    · simp [h, ne_comm.mp h]
  rw [hfin]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hne : k * (k + 1) / 2 ≠ n := fun heq ↦ hk <| Finset.mem_range.mpr <| by
    have h2 := two_mul_nat_tri k
    rcases k with _ | m <;> [omega; nlinarith]
  simp [hne]

end JacobiCube

end PowerSeries
