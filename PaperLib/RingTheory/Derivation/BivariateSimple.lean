module

public import PaperLib.RingTheory.Derivation.BivariateSimple.Lemmas
public import PaperLib.RingTheory.Derivation.Simple

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.RingTheory.Derivation.Basic

/-!
# Simplicity of Bivariate Shukla Polynomial Derivations

This module proves that the bivariate Shukla `k`-derivation
`D = (1 + c x^p y^q) ∂_x + x^m ∂_y` yields a simple differential ring on
`MvPolynomial (Fin 2) k` and `Polynomial (Polynomial k)` whenever `k` is a field of characteristic
zero, `c ≠ 0`, and `p, q, m ≥ 1`.

## Main declarations

- `Polynomial.isSimpleDifferentialRing_bivariateShukla`: simplicity on `(k[X])[X]`.
- `MvPolynomial.isSimpleDifferentialRing_bivariateShukla`: simplicity on `MvPolynomial (Fin 2) k`.
- `MvPolynomial.isSimpleDifferentialRing_bivariateShukla_swap`: swapped-variable corollary.
- `MvPolynomial.isSimpleDifferentialRing_bivariateShukla_rat`: concrete `ℚ[X₀, X₁]` witness.
- `MvPolynomial.not_isSimpleDifferentialRing_bivariateShukla_zero_coeff`,
  `MvPolynomial.not_isSimpleDifferentialRing_bivariateShukla_zero_exp`,
  `MvPolynomial.not_isSimpleDifferentialRing_bivariateShukla_zmod_two`: hypothesis-sharpness
  counterexamples.
-/

open scoped Polynomial

/-! ### Main simplicity proof -/

section SimplicityProof

open Polynomial Polynomial.Bivariate Polynomial.BivariateSimple

private lemma eq_zero_of_der_mem {k : Type*} [Field k] [CharZero k]
    {P : Ideal (k[X])[X]} (hP_ne_top : P ≠ ⊤) (hP_prime : P.IsPrime)
    {u : (k[X])[X]} (hu_not : u ∉ P) (emb : k[X] →+* (k[X])[X])
    (hemb_unit : ∀ g : k[X], g.natDegree = 0 → g ≠ 0 → IsUnit (emb g))
    (hstep : ∀ g : k[X], emb g ∈ P → u * emb g.derivative ∈ P) :
    ∀ g : k[X], emb g ∈ P → g = 0 := by
  intro g hgP; by_contra hg0
  have hmin :
      ∀ (n : ℕ) (g : k[X]), g.natDegree ≤ n → g ≠ 0 → emb g ∈ P → False := by
    intro n; induction n with
    | zero =>
      intro g hdeg hg0 hgP
      exact hP_ne_top (Ideal.eq_top_of_isUnit_mem P hgP (hemb_unit g (Nat.le_zero.mp hdeg) hg0))
    | succ n ih =>
      intro g hdeg hg0 hgP
      by_cases hg_deg0 : g.natDegree = 0
      · exact hP_ne_top (Ideal.eq_top_of_isUnit_mem P hgP (hemb_unit g hg_deg0 hg0))
      · have hg'_ne := Polynomial.derivative_ne_zero.mpr hg_deg0
        have hg'_mem := (hP_prime.mem_or_mem (hstep g hgP)).resolve_left hu_not
        have hlt := Polynomial.natDegree_derivative_lt hg_deg0
        exact ih g.derivative (by omega) hg'_ne hg'_mem
  exact hmin g.natDegree g le_rfl hg0 hgP

private lemma step1_exclusions {k : Type*} [Field k] [CharZero k] {c : k} (hc : c ≠ 0)
    {p q m : ℕ} (hp : 0 < p) (hq : 0 < q) {P : Ideal (k[X])[X]}
    (hP_ne_top : P ≠ ⊤) (hP_diff : P.IsDifferential (bivariateShuklaDerivation k c p q m))
    (hP_prime : P.IsPrime) :
    (∀ g : k[X], C g ∈ P → g = 0) ∧ (∀ g : k[X], g.map C ∈ P → g = 0) := by
  let D := bivariateShuklaDerivation k c p q m
  let f₀ : (k[X])[X] := 1 + C (C c) * X ^ p * C X ^ q
  have hx_not : (X : (k[X])[X]) ∉ P := by
    intro hx
    have hDx : D X ∈ P := hP_diff hx
    rw [bivariateShuklaDerivation_X] at hDx
    have hterm : C (C c) * (X : (k[X])[X]) ^ p * C (X : k[X]) ^ q ∈ P :=
      P.mul_mem_right _ (P.mul_mem_left _ (P.pow_mem_of_mem hx p hp))
    exact hP_ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using P.sub_mem hDx hterm) isUnit_one)
  have hy_not : (C (X : k[X]) : (k[X])[X]) ∉ P := by
    intro hy; have hDy : D (C X) ∈ P := hP_diff hy
    rw [bivariateShuklaDerivation_C_X] at hDy
    exact hx_not (hP_prime.mem_of_pow_mem m hDy)
  have hf₀_not : f₀ ∉ P := by
    intro hf₀
    have hDf₀ : D f₀ ∈ P := hP_diff hf₀
    have hc1 : f₀ = 1 + C (C c * X ^ q) * X ^ p := by simp only [f₀, map_mul, map_pow]; ring
    have hder : f₀.derivative = C (C c * (p : k[X])) * X ^ (p - 1) * C X ^ q := by
      rw [hc1, derivative_add, derivative_one, zero_add, derivative_mul, derivative_C,
        zero_mul, zero_add, derivative_X_pow, ← C_eq_natCast]
      simp only [map_mul, map_pow, map_natCast]; ring
    have hcoeff_der : coeffDerivation derivative' f₀ =
        C (C c * (q : k[X])) * X ^ p * C X ^ (q - 1) := by
      rw [hc1, map_add, Derivation.map_one_eq_zero, zero_add,
        (coeffDerivation (derivative' : Derivation k k[X] k[X])).leibniz, smul_eq_mul, smul_eq_mul,
        show coeffDerivation (derivative' : Derivation k k[X] k[X]) (X ^ p) = 0 from by
          ext n; rw [coeffDerivation_coeff, coeff_X_pow]; split_ifs <;> simp,
        mul_zero, zero_add, coeffDerivation_C, derivative'_apply, derivative_mul, derivative_C,
        zero_mul, zero_add, derivative_X_pow, ← C_eq_natCast]
      simp only [map_mul, map_pow, map_natCast]; ring
    have hD_eq : D f₀ = C (C c * (p : k[X])) * X ^ (p - 1) * C X ^ q * f₀ +
        C (C c * (q : k[X])) * X ^ (p + m) * C X ^ (q - 1) := by
      rw [bivariateShuklaDerivation_apply, hder, hcoeff_der]; change f₀ * _ + _ = _
      rw [pow_add]; ring
    rw [hD_eq] at hDf₀
    have hrem : C (C c * (q : k[X])) * (X ^ (p + m) * C X ^ (q - 1)) ∈ P := by
      have hsub := P.sub_mem hDf₀
        (P.mul_mem_left (C (C c * (p : k[X])) * X ^ (p - 1) * C X ^ q) hf₀)
      simpa [mul_assoc] using hsub
    have hcq : IsUnit (C (C c * (q : k[X]))) := by
      rw [← C_eq_natCast, ← C_mul]
      exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit (mul_ne_zero hc (Nat.cast_ne_zero.mpr hq.ne'))))
    have hprod : (X : (k[X])[X]) ^ (p + m) * (C (X : k[X])) ^ (q - 1) ∈ P := by
      have h := P.mul_mem_left (↑hcq.unit⁻¹ : (k[X])[X]) hrem
      rwa [← mul_assoc, hcq.val_inv_mul, one_mul] at h
    rcases hP_prime.mem_or_mem hprod with hxm | hyq
    · exact hx_not (hP_prime.mem_of_pow_mem (p + m) hxm)
    · rcases Nat.eq_zero_or_pos (q - 1) with hq1 | hq1
      · rw [hq1, pow_zero] at hyq; exact hP_ne_top (Ideal.eq_top_of_isUnit_mem P hyq isUnit_one)
      · exact hy_not (hP_prime.mem_of_pow_mem (q - 1) hyq)
  have hCy := eq_zero_of_der_mem hP_ne_top hP_prime (fun h ↦ hx_not (hP_prime.mem_of_pow_mem m h))
    C (fun g hg0 hne ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg0]
      exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit fun hc0 ↦ hne
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, hc0, C_0]))))
    (fun g hgP ↦ by rw [← bivariateShuklaDerivation_C (k := k) c p q m g]; exact hP_diff hgP)
  have hCx := eq_zero_of_der_mem hP_ne_top hP_prime hf₀_not
    (Polynomial.mapRingHom C) (fun g hg0 hne ↦ by
      change IsUnit (g.map C)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, Polynomial.map_C]
      exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit fun hc0 ↦ hne
        (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, hc0, C_0]))))
    (fun g hgP ↦ by
      have h1 : D (g.map C) = f₀ * g.derivative.map C := by
        rw [bivariateShuklaDerivation_apply, coeffDerivation_map_C, mul_zero, add_zero,
          Polynomial.derivative_map]
      change f₀ * g.derivative.map C ∈ P; rw [← h1]; exact hP_diff hgP)
  exact ⟨hCy, hCx⟩

private lemma step2_principal {k : Type*} [Field k] {P : Ideal (k[X])[X]}
    (hP_ne_bot : P ≠ ⊥) (hP_ne_top : P ≠ ⊤) (hP_prime : P.IsPrime)
    (hCy : ∀ g : k[X], C g ∈ P → g = 0) (hCx : ∀ g : k[X], g.map C ∈ P → g = 0) :
    ∃ f : (k[X])[X], Irreducible f ∧ P = Ideal.span {f} ∧ 0 < (swap f).natDegree := by
  classical
  obtain ⟨g₀, hg₀P, hg₀0⟩ := (Submodule.ne_bot_iff P).mp hP_ne_bot
  have hprod_mem : ∀ L : Multiset (k[X])[X],
      L.prod ∈ P → (∀ a ∈ L, Irreducible a) → ∃ f ∈ P, Irreducible f := by
    intro L; induction L using Multiset.induction_on with
    | empty => intro h1 _; exact absurd (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one) hP_ne_top
    | @cons a L ih =>
      intro hprod ha_irr; rw [Multiset.prod_cons] at hprod
      rcases hP_prime.mem_or_mem hprod with haP | hLP
      · exact ⟨a, haP, ha_irr a (Multiset.mem_cons_self a L)⟩
      · exact ih hLP fun b hb ↦ ha_irr b (Multiset.mem_cons_of_mem hb)
  obtain ⟨f, hfP, hf_irr⟩ := hprod_mem (UniqueFactorizationMonoid.factors g₀)
    (by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hg₀0; rw [← hu] at hg₀P
      simpa [mul_assoc] using P.mul_mem_right (↑u⁻¹ : (k[X])[X]) hg₀P)
    (fun a ha ↦ UniqueFactorizationMonoid.irreducible_of_factor a ha)
  have hf_ydeg : 0 < (swap f).natDegree := by
    by_contra h0
    have hsw : swap f = C ((swap f).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hf_eq : f = ((swap f).coeff 0).map C := by
      have h1 := congrArg swap hsw; rwa [swap_swap_apply, swap_C] at h1
    rw [hf_eq] at hfP
    have hc0 := hCx ((swap f).coeff 0) hfP
    rw [hc0, Polynomial.map_zero] at hf_eq
    exact hf_irr.ne_zero hf_eq
  have hf_prim : f.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨f₁, hf₁⟩
    rcases hf_irr.isUnit_or_isUnit hf₁ with hur | huf1
    · exact isUnit_C.mp hur
    · exfalso
      have hr0 : r ≠ 0 := fun h ↦ hf_irr.ne_zero (by rw [hf₁, h, C_0, zero_mul])
      have hdeg0 : f.natDegree = 0 := by
        rw [hf₁, Polynomial.natDegree_C_mul hr0, Polynomial.natDegree_eq_zero_of_isUnit huf1]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hfP
      exact hf_irr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hCy _ hfP, C_0])
  let K := FractionRing k[X]; let φ := algebraMap k[X] K
  have hfK_irr :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K) hf_prim).mp
      hf_irr
  have hP_eq : P = Ideal.span {f} := by
    apply le_antisymm
    · intro g hgP; rw [Ideal.mem_span_singleton]
      have hdvd_K : f.map φ ∣ g.map φ := by
        let d := EuclideanDomain.gcd (f.map φ) (g.map φ)
        by_cases hdu : IsUnit d
        · exfalso; obtain ⟨u_inv, hu_inv⟩ := hdu.exists_right_inv
          have hbez : f.map φ * (EuclideanDomain.gcdA (f.map φ) (g.map φ) * u_inv) +
              g.map φ * (EuclideanDomain.gcdB (f.map φ) (g.map φ) * u_inv) = 1 := by
            linear_combination (congrArg (· * u_inv)
              (EuclideanDomain.gcd_eq_gcd_ab (f.map φ) (g.map φ)).symm) + hu_inv
          let u₀ := IsLocalization.integerNormalization (nonZeroDivisors k[X])
            (EuclideanDomain.gcdA (f.map φ) (g.map φ) * u_inv)
          let v₀ := IsLocalization.integerNormalization (nonZeroDivisors k[X])
            (EuclideanDomain.gcdB (f.map φ) (g.map φ) * u_inv)
          obtain ⟨d₁, hd₁_mem, hu₀⟩ := IsLocalization.integerNormalization_spec
            (nonZeroDivisors k[X]) (EuclideanDomain.gcdA (f.map φ) (g.map φ) * u_inv)
          obtain ⟨d₂, hd₂_mem, hv₀⟩ := IsLocalization.integerNormalization_spec
            (nonZeroDivisors k[X]) (EuclideanDomain.gcdB (f.map φ) (g.map φ) * u_inv)
          have hd₁ : d₁ ≠ 0 := nonZeroDivisors.ne_zero hd₁_mem
          have hd₂ : d₂ ≠ 0 := nonZeroDivisors.ne_zero hd₂_mem
          rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu₀ hv₀
          have hlin : f * (C d₂ * u₀) + g * (C d₁ * v₀) = C (d₁ * d₂) := by
            apply Polynomial.map_injective φ (IsFractionRing.injective k[X] K)
            dsimp only [u₀, v₀, φ, K] at hbez hu₀ hv₀ ⊢
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul, hu₀,
              hv₀]
            linear_combination C (algebraMap k[X] (FractionRing k[X]) d₁) *
              C (algebraMap k[X] (FractionRing k[X]) d₂) * hbez
          exact mul_ne_zero hd₁ hd₂ (hCy (d₁ * d₂)
            (hlin ▸ P.add_mem (P.mul_mem_right _ hfP) (P.mul_mem_right _ hgP)))
        · obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (f.map φ) (g.map φ)
          rcases hfK_irr.isUnit_or_isUnit hq with hdu' | hqu
          · exact absurd hdu' hdu
          · have hfd : f.map φ ∣ d :=
              ⟨↑hqu.unit⁻¹, by rw [hq, mul_assoc, hqu.mul_val_inv, mul_one]⟩
            exact dvd_trans hfd (EuclideanDomain.gcd_dvd_right (f.map φ) (g.map φ))
      exact (hf_prim.dvd_iff_fraction_map_dvd_fraction_map (K := K)).mpr hdvd_K
    · rw [Ideal.span_singleton_le_iff_mem]; exact hfP
  exact ⟨f, hf_irr, hP_eq, hf_ydeg⟩

private lemma step3_ydeg {k : Type*} [Field k] [CharZero k] {c : k} (hc : c ≠ 0)
    {p q m : ℕ} (hp : 0 < p) (hq : 0 < q) {f h : (k[X])[X]}
    (hf0 : f ≠ 0) (hDf : bivariateShuklaDerivation k c p q m f = h * f) :
    let f_sw := swap f
    let h_sw := swap h
    let ℓ := f_sw.natDegree
    let r := (f_sw.coeff ℓ).natDegree
    h_sw.natDegree ≤ q ∧
      h_sw.coeff q = C (c * (r : k)) * X ^ (p - 1) ∧
      (∃ a : k, a ≠ 0 ∧ f_sw.coeff ℓ = C a * X ^ r) := by
  intro f_sw h_sw ℓ r
  have hf_sw0 : f_sw ≠ 0 := fun h0 ↦ hf0 (swap.injective (by simpa [f_sw] using h0))
  have hD_sw : swap (bivariateShuklaDerivation k c p q m f) =
      (1 + C (C c * X ^ p) * X ^ q) * coeffDerivation derivative' f_sw +
        C (X ^ m) * f_sw.derivative := by
    rw [bivariateShuklaDerivation_apply, map_add, map_mul, map_mul, swap_derivative,
      swap_coeffDerivation]
    congr 1
    · congr 1
      simp only [map_add, map_one, map_mul, map_pow, swap_C_C, swap_Y, swap_X]
    · rw [map_pow, swap_Y, ← C_pow]
  have hmul_sw : swap (bivariateShuklaDerivation k c p q m f) = h_sw * f_sw := by
    rw [hDf, map_mul]
  have hcd_deg : (coeffDerivation (derivative' : Derivation k k[X] k[X]) f_sw).natDegree ≤ ℓ :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
      rw [coeffDerivation_coeff, coeff_eq_zero_of_natDegree_lt hN, map_zero]
  have hder_deg : (C (X ^ m : k[X]) * f_sw.derivative).natDegree < ℓ + q := by
    have h1 := Polynomial.natDegree_C_mul_le (X ^ m : k[X]) f_sw.derivative
    have h2 := Polynomial.natDegree_derivative_le (p := f_sw)
    have hq_pos : 0 < q := hq
    omega
  have hlo_deg : ((1 + C (C c * X ^ p) * X ^ q) * coeffDerivation derivative' f_sw).natDegree ≤
      ℓ + q := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hq_deg : (1 + C (C c * X ^ p) * X ^ q : (k[X])[X]).natDegree ≤ q :=
      (Polynomial.natDegree_add_le _ _).trans (by
        rw [natDegree_one, zero_max]; exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    omega
  have hD_deg : (swap (bivariateShuklaDerivation k c p q m f)).natDegree ≤ ℓ + q := by
    rw [hD_sw]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hlo_deg hder_deg.le)
  have hh_deg : h_sw.natDegree ≤ q := by
    by_cases hh0 : h_sw = 0
    · simp [hh0]
    · have hmul_deg := Polynomial.natDegree_mul hh0 hf_sw0; rw [← hmul_sw] at hmul_deg; omega
  have hcoeff_eq : C c * X ^ p * (f_sw.coeff ℓ).derivative = h_sw.coeff q * f_sw.coeff ℓ := by
    have h := congrArg (·.coeff (q + ℓ)) (hD_sw.symm.trans hmul_sw)
    have h_rhs : (h_sw * f_sw).coeff (q + ℓ) = h_sw.coeff q * f_sw.coeff ℓ := by
      rw [coeff_mul, Finset.sum_eq_single (q, ℓ)
        (fun xy hxy hne ↦ by
          have hsum := Finset.mem_antidiagonal.mp hxy
          rcases lt_or_gt_of_ne (fun hq1 ↦ hne (Prod.ext hq1 (by omega))) with hlt | hgt
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ℓ < xy.2), mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h_sw.natDegree < xy.1),
              zero_mul])
        (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr rfl) hn)]
    have h_der0 : (C (X ^ m : k[X]) * f_sw.derivative).coeff (q + ℓ) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h_10 : (coeffDerivation (derivative' : Derivation k k[X] k[X]) f_sw).coeff (q + ℓ) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [add_mul, one_mul, coeff_add, coeff_add, h_der0, add_zero, h_10, zero_add, h_rhs,
      mul_assoc, coeff_C_mul, mul_comm (X ^ q), coeff_mul_X_pow',
      ite_eq_left_iff.mpr (fun hn ↦ absurd (Nat.le_add_right q ℓ) hn), Nat.add_sub_cancel_left,
      coeffDerivation_coeff, derivative'_apply] at h
    exact h
  have hf_l0 : f_sw.coeff ℓ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_sw0
  obtain ⟨s, g, hg, hg_not_X⟩ := exists_nat_pow_dvd (by simp : 0 < (X : k[X]).natDegree) hf_l0
  have hg0 : g ≠ 0 := fun h0 ↦ hf_l0 (by rw [hg, h0, mul_zero])
  have hcop_Xg : IsCoprime (X : k[X]) g := by
    have hg_c0 : g.coeff 0 ≠ 0 := fun h0 ↦ hg_not_X (Polynomial.X_dvd_iff.mpr h0)
    refine ⟨-(g /ₘ X) * C (g.coeff 0)⁻¹, C (g.coeff 0)⁻¹, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div g X
    rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero] at hdiv
    have := congrArg (· * C (g.coeff 0)⁻¹) hdiv
    simp only [add_mul, ← C_mul, mul_inv_cancel₀ hg_c0, C_1] at this
    linear_combination this.symm
  have h_fl_dvd : f_sw.coeff ℓ ∣ X ^ p * (f_sw.coeff ℓ).derivative :=
    ⟨C c⁻¹ * h_sw.coeff q, by
    have := congrArg (C c⁻¹ * ·) hcoeff_eq
    simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at this
    rw [this]; ring⟩
  have hg_dvd_der : g ∣ g.derivative := by
    rw [hg, derivative_mul, derivative_X_pow] at h_fl_dvd
    have h1 : g ∣ X ^ p * ((s : k[X]) * X ^ (s - 1) * g + X ^ s * g.derivative) :=
      dvd_trans (dvd_mul_left g (X ^ s)) h_fl_dvd
    have h2 : g ∣ X ^ (p + s) * g.derivative := by
      have hsum := dvd_sub h1
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left g (X ^ (s - 1))) (s : k[X]))
          (X ^ p))
      convert hsum using 1; rw [pow_add]; ring
    exact (hcop_Xg.pow_left).symm.dvd_of_dvd_mul_left h2
  have hg_deg0 : g.natDegree = 0 := by
    by_contra hpos
    have hle := Polynomial.natDegree_le_of_dvd hg_dvd_der
      (Polynomial.derivative_ne_zero.mpr hpos)
    have hlt := Polynomial.natDegree_derivative_lt hpos
    omega
  set a₀ := g.coeff 0
  have hg_eq : g = C a₀ := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
  have ha0 : a₀ ≠ 0 := fun h0 ↦ hg0 (by rw [hg_eq, h0, C_0])
  have hs_eq : s = r := by
    dsimp only [r]; rw [hg, hg_eq, mul_comm, Polynomial.natDegree_C_mul_X_pow _ _ ha0]
  have h_fl : f_sw.coeff ℓ = C a₀ * X ^ r := by rw [hg, hg_eq, hs_eq, mul_comm]
  have hh_q : h_sw.coeff q = C (c * (r : k)) * X ^ (p - 1) := by
    rw [h_fl, derivative_C_mul_X_pow] at hcoeff_eq
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0, Nat.cast_zero, mul_zero, C_0, zero_mul, pow_zero, mul_one, mul_zero] at hcoeff_eq
      rw [hr0, Nat.cast_zero, mul_zero, C_0, zero_mul]
      exact (mul_eq_zero.mp hcoeff_eq.symm).resolve_right (C_ne_zero.mpr ha0)
    · have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp
      have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hrpos
      have h_lhs : C c * X ^ p * (C (a₀ * (r : k)) * X ^ (r - 1)) =
          (C (c * (r : k)) * X ^ (p - 1)) * (C a₀ * X ^ r) := by
        calc C c * X ^ p * (C (a₀ * (r : k)) * X ^ (r - 1))
            = C (c * (r : k)) * (X ^ ((p - 1) + 1) * X ^ (r - 1)) * C a₀ := by
              rw [hp_eq]; simp only [C_mul]; ring
          _ = (C (c * (r : k)) * X ^ (p - 1)) * (C a₀ * X ^ ((r - 1) + 1)) := by
              rw [pow_succ, pow_succ]; ring
          _ = (C (c * (r : k)) * X ^ (p - 1)) * (C a₀ * X ^ r) := by rw [hr_eq]
      rw [h_lhs] at hcoeff_eq
      exact (mul_right_cancel₀ (mul_ne_zero (C_ne_zero.mpr ha0) (pow_ne_zero r X_ne_zero))
        hcoeff_eq).symm
  exact ⟨hh_deg, hh_q, ⟨a₀, ha0, h_fl⟩⟩

private lemma step4_xdeg {k : Type*} [Field k] {c : k} {p q m : ℕ}
    (hp : 0 < p) (hm : 0 < m) {f h : (k[X])[X]}
    (hf0 : f ≠ 0) (hDf : bivariateShuklaDerivation k c p q m f = h * f) :
    h.natDegree < m + p := by
  have h1 : ((1 + C (C c) * X ^ p * C (X : k[X]) ^ q) * f.derivative).natDegree ≤
      f.natDegree + (p - 1) := by
    by_cases hf_deg0 : f.natDegree = 0
    · have h0 : f.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg0, derivative_C]
      rw [h0, mul_zero, natDegree_zero]; omega
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hf₀_deg : (1 + C (C c) * (X : (k[X])[X]) ^ p * C (X : k[X]) ^ q).natDegree ≤ p := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        rw [natDegree_one, zero_max, mul_assoc, mul_comm (X ^ p), ← mul_assoc, ← C_pow, ← C_mul]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hder_deg := Polynomial.natDegree_derivative_le (p := f)
      omega
  have h2 : (X ^ m * coeffDerivation (derivative' : Derivation k k[X] k[X]) f).natDegree ≤
      f.natDegree + m := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hcd_deg : (coeffDerivation (derivative' : Derivation k k[X] k[X]) f).natDegree ≤
        f.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
      rw [coeffDerivation_coeff, coeff_eq_zero_of_natDegree_lt hN, map_zero]
    rw [Polynomial.natDegree_X_pow]; omega
  have hD_deg : (bivariateShuklaDerivation k c p q m f).natDegree ≤
      f.natDegree + max (p - 1) m := by
    rw [bivariateShuklaDerivation_apply]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le (by omega) (by omega))
  have hD_deg' : (bivariateShuklaDerivation k c p q m f).natDegree < f.natDegree + (m + p) :=
    lt_of_le_of_lt hD_deg (by
      have : max (p - 1) m < m + p := max_lt (by omega) (by omega)
      omega)
  by_cases hh0 : h = 0
  · simp [hh0]; omega
  · have hmul := Polynomial.natDegree_mul hh0 hf0; rw [← hDf] at hmul; omega

private lemma coeff_coeff_X_mul_derivative {k : Type*} [CommRing k] (g : (k[X])[X]) (a b : ℕ) :
    ((X * g.derivative).coeff a).coeff b = (a : k) * (g.coeff a).coeff b := by
  cases a with
  | zero => simp
  | succ a =>
    rw [coeff_X_mul, coeff_derivative]
    have h1 : ((a : k[X]) + 1) = C ((a : k) + 1) := by simp
    rw [h1, coeff_mul_C]; push_cast; ring

private lemma coeff_coeff_C_X_mul_coeffDerivation {k : Type*} [CommRing k] (g : (k[X])[X])
    (a b : ℕ) :
    ((C X * coeffDerivation derivative' g).coeff a).coeff b = (b : k) * (g.coeff a).coeff b := by
  rw [coeff_C_mul]
  cases b with
  | zero => simp
  | succ b =>
    rw [coeff_X_mul, coeffDerivation_coeff, derivative'_apply, coeff_derivative]
    push_cast; ring

private lemma step7_N_identity {k : Type*} [CommRing k]
    {f₀ F₀ F_K F₀_cd H₀ H_K : (k[X])[X]} {p p₀ q₀ b₀ m : ℕ}
    (h_eq0 : f₀ * F₀.derivative = H₀ * F₀)
    (hF0_euler : (p₀ : (k[X])[X]) * C X * F₀_cd =
      ((p₀ * b₀ : ℕ) : (k[X])[X]) * F₀ + (q₀ : (k[X])[X]) * X * F₀.derivative)
    (h_crit : f₀ * F_K.derivative + X ^ m * F₀_cd = H₀ * F_K + H_K * F₀)
    (hf₀_der_id : (p : (k[X])[X]) * f₀ - X * f₀.derivative = (p : (k[X])[X])) :
    let B₀ : (k[X])[X] := -(q₀ : (k[X])[X]) * X ^ (m + 1) * H₀
    let G₀ : (k[X])[X] := (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * H_K -
      ((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m + ((p : (k[X])[X]) - 1) * B₀ -
      X * B₀.derivative
    let N : (k[X])[X] := (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * F_K * f₀ - X * B₀ * F₀
    let D₀ : (k[X])[X] := F₀ * f₀
    (N.derivative * D₀ - N * D₀.derivative) * f₀ = G₀ * D₀ ^ 2 := by
  intro B₀ G₀ N D₀
  have h_pFk : (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * f₀ ^ 2 * F_K.derivative =
      (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * H₀ * f₀ * F_K +
        (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * H_K * f₀ * F₀ -
        ((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m * f₀ * F₀ +
        (p : (k[X])[X]) * B₀ * F₀ := by
    have h1 := congrArg ((p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * f₀ * ·) h_crit
    have h3 : (p : (k[X])[X]) * f₀ * (X * F₀.derivative) =
        (p : (k[X])[X]) * X * (H₀ * F₀) := by rw [← h_eq0]; ring
    have h4 : (p : (k[X])[X]) * (q₀ : (k[X])[X]) * X ^ m * X * H₀ * F₀ =
        -(p : (k[X])[X]) * B₀ * F₀ := by simp only [B₀, pow_succ]; ring
    have h5 : ((p * p₀ * b₀ : ℕ) : (k[X])[X]) =
        (p : (k[X])[X]) * ((p₀ * b₀ : ℕ) : (k[X])[X]) := by push_cast; ring
    rw [h5]
    linear_combination h1 - ((p : (k[X])[X]) * f₀ * X ^ m) * hF0_euler -
      (q₀ : (k[X])[X]) * X ^ m * h3 + h4
  have hN_der : N.derivative = (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X *
      (F_K.derivative * f₀ + F_K * f₀.derivative) -
      (B₀ * F₀ + X * B₀.derivative * F₀ + X * B₀ * F₀.derivative) := by
    simp only [N, derivative_sub, derivative_mul, derivative_C, derivative_natCast, zero_mul,
      zero_add, mul_zero, derivative_X, one_mul]; ring
  have hD_der : D₀.derivative = F₀.derivative * f₀ + F₀ * f₀.derivative := by
    simp only [D₀, derivative_mul]
  rw [hN_der, hD_der]
  linear_combination f₀ * F₀ * h_pFk -
    (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * F_K * f₀ ^ 2 * h_eq0 -
    B₀ * F₀ ^ 2 * f₀ * hf₀_der_id

private theorem isSimpleDifferentialRing_bivariateShukla_aux {k : Type*} [Field k] [CharZero k]
    {c : k} (hc : c ≠ 0) {p q m : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) :
    (bivariateShuklaDerivation k c p q m).IsSimpleDifferentialRing := by
  classical
  by_contra hnot
  let D := bivariateShuklaDerivation k c p q m
  let f₀ : (k[X])[X] := 1 + C (C c) * X ^ p * C X ^ q
  have hnot_all : ¬ ∀ I : Ideal (k[X])[X], I.IsDifferential D → I = ⊥ ∨ I = ⊤ :=
    fun h ↦ hnot ((Derivation.isSimpleDifferentialRing_iff (D := D)).mpr ⟨inferInstance, h⟩)
  push Not at hnot_all
  obtain ⟨I, hI_diff, hI_ne_bot, hI_ne_top⟩ := hnot_all
  obtain ⟨P, hIP, hP⟩ := Ideal.exists_le_isMaximalDifferential hI_ne_top hI_diff
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hI_ne_bot (le_bot_iff.mp (hbot ▸ hIP))
  obtain ⟨hCy, hCx⟩ := step1_exclusions hc hp hq hP.ne_top hP.isDifferential hP.isPrime
  obtain ⟨f, hf_irr, hP_eq, hf_ydeg⟩ :=
    step2_principal hP_ne_bot hP.ne_top hP.isPrime hCy hCx
  have hf0 : f ≠ 0 := hf_irr.ne_zero
  obtain ⟨h, hDf⟩ := Ideal.mem_span_singleton.mp
    (hP_eq ▸ hP.isDifferential (hP_eq ▸ Ideal.subset_span rfl))
  rw [mul_comm] at hDf
  obtain ⟨hh_ydeg, hh_q, ⟨a_lc, ha_lc, h_fl⟩⟩ := step3_ydeg hc hp hq hf0 hDf
  let r := ((swap f).coeff (swap f).natDegree).natDegree
  have hh_xlt := step4_xdeg hp hm hf0 hDf
  let W₀ : ℤ := (weights p q f).min' (weights_nonempty p q hf0)
  let F : ℕ → (k[X])[X] := fun s ↦ weightPart p q f (W₀ + s)
  let H : ℕ → (k[X])[X] := fun s ↦ weightPart p q h (-q + s)
  have hf_min : ∀ w < W₀, weightPart p q f w = 0 :=
    fun w hw ↦ weightPart_eq_zero_of_lt_min p q hf0 hw
  have hF0_ne : F 0 ≠ 0 := by simpa [F] using weightPart_min_ne_zero p q hf0
  have hh_min : ∀ w < -(q : ℤ), weightPart p q h w = 0 := by
    by_cases hh0 : h = 0
    · intro w _; ext a b; simp [hh0, coeff_coeff_weightPart]
    · let Wh : ℤ := (weights p q h).min' (weights_nonempty p q hh0)
      have hh_min_Wh : ∀ w < Wh, weightPart p q h w = 0 :=
        fun w hw ↦ weightPart_eq_zero_of_lt_min p q hh0 hw
      have hH_Wh_ne := weightPart_min_ne_zero p q hh0
      have hWh_ge : -(q : ℤ) ≤ Wh := by
        by_contra hlt
        have hWh_lt : Wh < -(q : ℤ) := by omega
        have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq
        have hqm : (0 : ℤ) < (q : ℤ) * m + p := by positivity
        have h_lt1 : Wh + W₀ + q < W₀ := by linarith
        have h_lt2 : Wh + W₀ - ((q : ℤ) * m + p) < W₀ := by linarith
        have h_lhs : weightPart p q (D f) (Wh + W₀) = 0 := by
          rw [weightPart_bivariateShuklaDerivation, hf_min _ h_lt1, hf_min _ h_lt2,
            derivative_zero, map_zero, mul_zero, mul_zero, add_zero]
        have h_rhs := (weightPart_mul_of_lower p q hh_min_Wh hf_min).1
        rw [← hDf, h_lhs] at h_rhs
        exact mul_ne_zero hH_Wh_ne hF0_ne (by simpa [F] using h_rhs.symm)
      exact fun w hw ↦ hh_min_Wh w (lt_of_lt_of_le hw hWh_ge)
  have h_eq0 : f₀ * (F 0).derivative = H 0 * F 0 := by
    have h_lhs := weightPart_bivariateShuklaDerivation c p q m f (W₀ - q)
    have h_rhs := (weightPart_mul_of_lower p q hh_min hf_min).1
    have hq0 : (0 : ℤ) < q := Int.natCast_pos.mpr hq
    have hqm : (0 : ℤ) < (q : ℤ) * m + p := by positivity
    have h_lt1 : W₀ - (q : ℤ) - ((q : ℤ) * m + p) < W₀ := by linarith
    rw [show (-(q : ℤ)) + W₀ = W₀ - q by ring] at h_rhs
    rw [show W₀ - (q : ℤ) + q = W₀ by ring, hf_min _ h_lt1, map_zero, mul_zero,
      add_zero, hDf] at h_lhs
    simpa [F, H] using h_lhs.symm.trans h_rhs
  have hf₀_c0 : f₀.coeff 0 = 1 := by
    rw [show f₀ = 1 + X ^ p * C (C c * X ^ q) from by simp only [f₀, C_pow, C_mul]; ring,
      coeff_add, ← C_1, coeff_C_zero, coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
  have hF0_c0 : (F 0).coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨s, G, hs_pos, hG, hG_not_X⟩ := exists_exact_pow_dvd
      (by simp : 0 < (X : (k[X])[X]).natDegree) hF0_ne (Polynomial.X_dvd_iff.mpr h0)
    have hG0 : G.coeff 0 ≠ 0 := fun h0 ↦ hG_not_X (Polynomial.X_dvd_iff.mpr h0)
    have hder' : (F 0).derivative = X ^ (s - 1) * ((s : (k[X])[X]) * G + X * G.derivative) := by
      rw [hG, derivative_mul, derivative_X_pow]
      nth_rw 3 [← Nat.sub_add_cancel hs_pos]
      rw [pow_succ']
      simp only [C_eq_natCast]; ring
    have heq_s : X ^ (s - 1) * (f₀ * ((s : (k[X])[X]) * G + X * G.derivative)) =
        X ^ (s - 1) * (X * H 0 * G) := by
      have h := h_eq0; rw [hder', hG] at h
      calc X ^ (s - 1) * (f₀ * ((s : (k[X])[X]) * G + X * G.derivative))
          = H 0 * (X ^ ((s - 1) + 1) * G) := by
            rw [Nat.sub_add_cancel hs_pos]; linear_combination h
        _ = X ^ (s - 1) * (X * H 0 * G) := by rw [pow_succ]; ring
    have hc0 := congrArg (·.coeff 0) (mul_left_cancel₀ (pow_ne_zero (s - 1) X_ne_zero) heq_s)
    simp only [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hf₀_c0, one_mul,
      coeff_add, coeff_X_zero, zero_mul, add_zero, mul_assoc] at hc0
    rw [← C_eq_natCast, coeff_C_zero] at hc0
    exact hG0 ((mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr hs_pos.ne'))
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, ((F 0).coeff 0).coeff b₀ ≠ 0 := by
    obtain ⟨b₀, hb₀⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hF0_c0)
    exact ⟨b₀, mem_support_iff.mp hb₀⟩
  have hW₀_eq : W₀ = -(p : ℤ) * b₀ := by
    have h0 : ((weightPart p q f W₀).coeff 0).coeff b₀ ≠ 0 := by simpa [F] using hb₀
    rw [coeff_coeff_weightPart] at h0; split_ifs at h0 with hw
    · simpa using hw.symm
    · exact absurd rfl h0
  let d₀ := Nat.gcd p q
  have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left q hp
  let p₀ := p / d₀; let q₀ := q / d₀
  have hp_eq : p = d₀ * p₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hq_eq : q = d₀ * q₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have hp₀_pos : 0 < p₀ := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hd₀_pos
  have hq₀_pos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hd₀_pos
  have hF0_euler : (p₀ : (k[X])[X]) * C X * coeffDerivation derivative' (F 0) =
      ((p₀ * b₀ : ℕ) : (k[X])[X]) * F 0 + (q₀ : (k[X])[X]) * X * (F 0).derivative := by
    ext a b; simp only [coeff_add]
    have hL : (((p₀ : (k[X])[X]) * C X * coeffDerivation derivative' (F 0)).coeff a).coeff b =
        (p₀ : k) * (b : k) * ((F 0).coeff a).coeff b := by
      rw [mul_assoc, ← C_eq_natCast, coeff_C_mul, ← C_eq_natCast, coeff_C_mul,
        coeff_coeff_C_X_mul_coeffDerivation]; ring
    have hR1 : ((((p₀ * b₀ : ℕ) : (k[X])[X]) * F 0).coeff a).coeff b =
        (p₀ : k) * (b₀ : k) * ((F 0).coeff a).coeff b := by
      rw [← C_eq_natCast, coeff_C_mul, ← C_eq_natCast, coeff_C_mul]; push_cast; ring
    have hR2 : (((q₀ : (k[X])[X]) * X * (F 0).derivative).coeff a).coeff b =
        (q₀ : k) * (a : k) * ((F 0).coeff a).coeff b := by
      rw [mul_assoc, ← C_eq_natCast, coeff_C_mul, ← C_eq_natCast, coeff_C_mul,
        coeff_coeff_X_mul_derivative]; ring
    rw [hL, hR1, hR2]
    by_cases hab : ((F 0).coeff a).coeff b = 0
    · simp [hab]
    · have hw : (q : ℤ) * a - (p : ℤ) * b = W₀ := by
        have h0 : ((weightPart p q f W₀).coeff a).coeff b ≠ 0 := by simpa [F] using hab
        rw [coeff_coeff_weightPart] at h0; split_ifs at h0 with hw'
        · exact hw'
        · exact absurd rfl h0
      rw [hW₀_eq] at hw
      have hdiv :
          (d₀ : ℤ) * ((q₀ : ℤ) * a - (p₀ : ℤ) * b) =
            (d₀ : ℤ) * (-(p₀ : ℤ) * b₀) := by
        calc (d₀ : ℤ) * ((q₀ : ℤ) * a - (p₀ : ℤ) * b)
            = ((d₀ * q₀ : ℕ) : ℤ) * a - ((d₀ * p₀ : ℕ) : ℤ) * b := by
              push_cast; ring
          _ = (q : ℤ) * a - (p : ℤ) * b := by rw [← hp_eq, ← hq_eq]
          _ = -(p : ℤ) * b₀ := hw
          _ = (d₀ : ℤ) * (-(p₀ : ℤ) * b₀) := by rw [hp_eq]; push_cast; ring
      have hred : (p₀ : ℤ) * b = (p₀ : ℤ) * b₀ + (q₀ : ℤ) * a := by
        have h' := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd₀_pos.ne') hdiv
        linear_combination -h'
      have hk := congrArg (Int.cast : ℤ → k) hred; push_cast at hk; rw [hk]; ring
  have hH0_c0 : ∀ a : ℕ, ((H 0).coeff a).coeff 0 = 0 := by
    intro a; by_contra hne
    have h0 : ((weightPart p q h (-(q : ℤ))).coeff a).coeff 0 ≠ 0 := by simpa [H] using hne
    rw [coeff_coeff_weightPart] at h0; split_ifs at h0 with hw
    · simp at hw; nlinarith [Int.natCast_pos.mpr hq]
    · exact h0 rfl
  have hH0_pq : ((H 0).coeff (p - 1)).coeff q = c * (r : k) := by
    have hp_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hw_pq : (q : ℤ) * (p - 1 : ℕ) - (p : ℤ) * q = -(q : ℤ) := by rw [hp_cast]; ring
    have h1 : ((H 0).coeff (p - 1)).coeff q = (h.coeff (p - 1)).coeff q := by
      simp [H, coeff_coeff_weightPart, hw_pq]
    rw [h1, ← coeff_coeff_swap, hh_q, coeff_C_mul_X_pow]; simp [r]
  have hHs_ydeg :
      ∀ s : ℕ, 1 ≤ s → ∀ a b : ℕ, q ≤ b → ((H s).coeff a).coeff b = 0 := by
    intro s hs a b hb; by_contra hne
    have h0 : ((weightPart p q h (-(q : ℤ) + s)).coeff a).coeff b ≠ 0 := by simpa [H] using hne
    rw [coeff_coeff_weightPart] at h0; split_ifs at h0 with hw
    · have hsw_ne : ((swap h).coeff b).coeff a ≠ 0 := by rwa [coeff_coeff_swap]
      rcases eq_or_lt_of_le hb with rfl | hgt
      · rw [hh_q, coeff_C_mul_X_pow] at hsw_ne; split_ifs at hsw_ne with ha_eq
        · subst ha_eq
          have hp_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
            rw [Int.ofNat_sub hp, Nat.cast_one]
          have h_id : (q : ℤ) * (p - 1 : ℕ) - (p : ℤ) * q = -(q : ℤ) := by
            rw [hp_cast]; ring
          omega
        · exact hsw_ne rfl
      · exact hsw_ne (by
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh_ydeg hgt)])
    · exact absurd rfl h0
  let K := FractionRing k[X]; let φ : k[X] →+* K := algebraMap k[X] K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective k[X] K
  have hf₀_der_id : (p : (k[X])[X]) * f₀ - X * f₀.derivative = (p : (k[X])[X]) := by
    have hc0 : f₀ = 1 + C (C c * X ^ q) * X ^ p := by simp only [f₀, map_mul, map_pow]; ring
    have hder : f₀.derivative = C (C c * X ^ q * (p : k[X])) * X ^ (p - 1) := by
      rw [hc0, derivative_add, derivative_one, zero_add, derivative_mul, derivative_C,
        zero_mul, zero_add, derivative_X_pow, ← C_eq_natCast]
      simp only [map_mul, map_natCast]; ring
    have hp_cast : (p : (k[X])[X]) = C (p : k[X]) := by simp
    rw [hder, hc0, hp_cast]
    have hp_eq1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp
    calc C (p : k[X]) * (1 + C (C c * X ^ q) * X ^ p) -
          X * (C (C c * X ^ q * (p : k[X])) * X ^ (p - 1))
        = C (p : k[X]) + C ((p : k[X]) * (C c * X ^ q)) * X ^ p -
            C ((p : k[X]) * (C c * X ^ q)) * X ^ ((p - 1) + 1) := by
          rw [pow_succ']; simp only [C_mul]; ring
      _ = C (p : k[X]) := by rw [hp_eq1]; ring
  have hf₀_cop : IsCoprime (f₀.map φ) (f₀.map φ).derivative := by
    refine ⟨1, -C (p : K)⁻¹ * X, ?_⟩
    have hmap := congrArg (Polynomial.map φ) hf₀_der_id
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_X]
      at hmap
    rw [← Polynomial.derivative_map] at hmap
    have hC := congrArg (C (p : K)⁻¹ * ·) hmap
    simp only [mul_sub, ← mul_assoc, ← C_eq_natCast, ← C_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero (R := K).mpr hp.ne'), C_1] at hC
    linear_combination hC
  have hF0_K_ne : (F 0).map φ ≠ 0 :=
    fun h0 ↦ hF0_ne (Polynomial.map_injective φ hφ_inj (by simpa using h0))
  have hf₀_sw_deg : (swap f₀).natDegree = q := by
    have hsw : swap f₀ = 1 + C (C c * X ^ p) * X ^ q := by
      simp only [f₀, map_add, map_one, map_mul, map_pow, swap_C_C, swap_Y, swap_X]
    have hnz : C c * X ^ p ≠ (0 : k[X]) :=
      mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero p X_ne_zero)
    rw [hsw, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_one, Polynomial.natDegree_C_mul_X_pow _ _ hnz]; exact hq),
      Polynomial.natDegree_C_mul_X_pow _ _ hnz]
  have hf₀_sw_ne : swap f₀ ≠ 0 := fun h0 ↦ by
    have := hf₀_sw_deg; rw [h0, natDegree_zero] at this; omega
  let K₀ := q * m + p + q
  have hHs_zero : ∀ s : ℕ, 1 ≤ s → s < K₀ → H s = 0 := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs1 hsK
      have h_lhs := weightPart_bivariateShuklaDerivation c p q m f (W₀ - q + s)
      have hs_lt : (s : ℤ) < (q : ℤ) * m + p + q := by
        dsimp [K₀] at hsK; exact_mod_cast hsK
      rw [show W₀ - (q : ℤ) + s + q = W₀ + s by ring,
        hf_min (W₀ - (q : ℤ) + s - ((q : ℤ) * m + p)) (by linarith), map_zero,
        mul_zero, add_zero, hDf] at h_lhs
      have h_rhs := (weightPart_mul_of_lower p q hh_min hf_min).2 s
      rw [show -(q : ℤ) + W₀ + s = W₀ - q + s by ring] at h_rhs
      have hsum : (∑ i ∈ Finset.range (s + 1), H i * F (s - i)) = H 0 * F s + H s * F 0 := by
        obtain ⟨s₁, hs₁⟩ : ∃ s₁, s = s₁ + 1 := ⟨s - 1, by omega⟩
        rw [hs₁, Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_zero, Nat.sub_self]
        have hmid : ∑ i ∈ Finset.range s₁, H (i + 1) * F (s₁ + 1 - (i + 1)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := Finset.mem_range.mp hi
            rw [ih (i + 1) (by omega) (by omega) (by omega), zero_mul]
        rw [hmid, zero_add]
      have h_eqs : f₀ * (F s).derivative = H 0 * F s + H s * F 0 := by
        change weightPart p q (h * f) (W₀ - q + s) = f₀ * (F s).derivative at h_lhs
        change weightPart p q (h * f) (W₀ - q + s) =
          ∑ i ∈ Finset.range (s + 1), H i * F (s - i) at h_rhs
        have h_res : f₀ * (F s).derivative = ∑ i ∈ Finset.range (s + 1), H i * F (s - i) :=
          h_lhs.symm.trans h_rhs
        exact h_res.trans hsum
      have h_diff_eq :
          ((F s).derivative * F 0 - F s * (F 0).derivative) * f₀ = H s * F 0 ^ 2 := by
        linear_combination F 0 * h_eqs - F s * h_eq0
      have hdvd_K : f₀.map φ ∣ (H s).map φ := by
        apply dvd_of_isCoprime_derivative_eq_mul_sq (N := (F s).map φ) hf₀_cop hF0_K_ne
        simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.derivative_map] using congrArg (Polynomial.map φ) h_diff_eq
      obtain ⟨Q, hQ⟩ := dvd_of_map_dvd_of_coeff_zero_eq_one hf₀_c0 hdvd_K
      have hQ_sw0 : swap Q = 0 := by
        by_contra hne
        have hHs_ne : swap (H s) ≠ 0 := fun h0 ↦
          hne ((mul_eq_zero.mp (by rw [← map_mul, ← hQ, h0])).resolve_left hf₀_sw_ne)
        have hdeg_lt : (swap (H s)).natDegree < q := by
          rw [Polynomial.natDegree_lt_iff_degree_lt hHs_ne, Polynomial.degree_lt_iff_coeff_zero]
          intro b hb; ext a; rw [coeff_zero, coeff_coeff_swap]; exact hHs_ydeg s hs1 a b hb
        have hmul := Polynomial.natDegree_mul hf₀_sw_ne hne
        rw [← map_mul, ← hQ, hf₀_sw_deg] at hmul; omega
      have hQ0 : Q = 0 := swap.injective (by simpa using hQ_sw0)
      rw [hQ, hQ0, mul_zero]
  have h_crit : f₀ * (F K₀).derivative + X ^ m * coeffDerivation derivative' (F 0) =
      H 0 * F K₀ + H K₀ * F 0 := by
    have h_lhs := weightPart_bivariateShuklaDerivation c p q m f (W₀ - q + K₀)
    have h_rhs := (weightPart_mul_of_lower p q hh_min hf_min).2 K₀
    rw [show W₀ - (q : ℤ) + K₀ + q = W₀ + K₀ by ring,
      show W₀ - (q : ℤ) + K₀ - ((q : ℤ) * m + p) = W₀ by
        dsimp [K₀]; ring, hDf] at h_lhs
    rw [show -(q : ℤ) + W₀ + K₀ = W₀ - q + K₀ by ring] at h_rhs
    have hsum :
        (∑ i ∈ Finset.range (K₀ + 1), H i * F (K₀ - i)) = H 0 * F K₀ + H K₀ * F 0 := by
      obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₀ = K₁ + 1 := ⟨K₀ - 1, by dsimp [K₀]; omega⟩
      rw [hK₁, Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_zero, Nat.sub_self]
      have hmid : ∑ i ∈ Finset.range K₁, H (i + 1) * F (K₁ + 1 - (i + 1)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have := Finset.mem_range.mp hi
          rw [hHs_zero (i + 1) (by omega) (by omega), zero_mul]
      rw [hmid, zero_add]
    have hF0_eq : weightPart p q f W₀ = F 0 := by simp [F]
    have hFK_eq : weightPart p q f (W₀ + K₀) = F K₀ := rfl
    have hf₀_eq : (1 + C (C c) * X ^ p * C (X : k[X]) ^ q) = f₀ := rfl
    rw [hf₀_eq, hFK_eq, hF0_eq] at h_lhs
    have h_rhs' : weightPart p q (h * f) (W₀ - q + K₀) =
        ∑ i ∈ Finset.range (K₀ + 1), H i * F (K₀ - i) := h_rhs
    have h_res : f₀ * (F K₀).derivative + X ^ m * coeffDerivation derivative' (F 0) =
        ∑ i ∈ Finset.range (K₀ + 1), H i * F (K₀ - i) := h_lhs.symm.trans h_rhs'
    exact h_res.trans hsum
  let B₀ : (k[X])[X] := -(q₀ : (k[X])[X]) * X ^ (m + 1) * H 0
  let G₀ : (k[X])[X] := (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * H K₀ -
    ((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m + ((p : (k[X])[X]) - 1) * B₀ -
    X * B₀.derivative
  let N : (k[X])[X] := (p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * F K₀ * f₀ - X * B₀ * F 0
  let D₀ : (k[X])[X] := F 0 * f₀
  have h_N_id : (N.derivative * D₀ - N * D₀.derivative) * f₀ = G₀ * D₀ ^ 2 :=
    step7_N_identity h_eq0 hF0_euler h_crit hf₀_der_id
  have hD₀_K_ne : D₀.map φ ≠ 0 := by
    have hD₀_ne : D₀ ≠ 0 :=
      mul_ne_zero hF0_ne (fun hf00 ↦ by rw [hf00, coeff_zero] at hf₀_c0; exact zero_ne_one hf₀_c0)
    exact fun h0 ↦ hD₀_ne (Polynomial.map_injective φ hφ_inj (by simpa using h0))
  have hf₀_dvd_G₀ : f₀ ∣ G₀ := by
    apply dvd_of_map_dvd_of_coeff_zero_eq_one (K := K) hf₀_c0
    apply dvd_of_isCoprime_derivative_eq_mul_sq (N := N.map φ) hf₀_cop hD₀_K_ne
    dsimp only [φ, K]
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.derivative_map] using congrArg (Polynomial.map φ) h_N_id
  obtain ⟨Q, hQ⟩ := hf₀_dvd_G₀
  have hQ_deg0 : (swap Q).natDegree = 0 := by
    have hG₀_sw_deg : (swap G₀).natDegree ≤ q := by
      have h_term1 :
          (swap ((p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * H K₀)).natDegree ≤ q := by
        by_cases hHK : swap (H K₀) = 0
        · simp [map_mul, hHK]
        · have hsw_lt : (swap (H K₀)).natDegree < q := by
            rw [Polynomial.natDegree_lt_iff_degree_lt hHK, Polynomial.degree_lt_iff_coeff_zero]
            intro b hb; ext a; rw [coeff_zero, coeff_coeff_swap]
            exact hHs_ydeg K₀ (by dsimp [K₀]; omega) a b hb
          rw [map_mul, map_mul, map_mul, swap_X, map_natCast, map_natCast]
          refine Polynomial.natDegree_mul_le.trans ?_
          have h_const : ((p : (k[X])[X]) * (p₀ : (k[X])[X]) * X).natDegree ≤ 1 :=
            Polynomial.natDegree_mul_le.trans
              (by rw [← Nat.cast_mul, natDegree_natCast, zero_add, natDegree_X])
          omega
      have h_term2 :
          (swap (((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m)).natDegree ≤ q := by
        rw [map_mul, map_natCast, map_pow, swap_Y, ← C_pow, ← C_eq_natCast, ← C_mul,
          natDegree_C]
        exact Nat.zero_le q
      have hH0_sw_deg : (swap (H 0)).natDegree ≤ q := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro b hb; ext a; rw [coeff_zero, coeff_coeff_swap]
        change ((weightPart p q h (-(q : ℤ) + (0 : ℕ))).coeff a).coeff b = 0
        rw [coeff_coeff_weightPart]; split_ifs
        · have h0 : ((swap h).coeff b).coeff a = 0 := by
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh_ydeg hb)]
          rwa [coeff_coeff_swap] at h0
        · rfl
      have hB₀_sw_deg : (swap B₀).natDegree ≤ q := by
        simp only [B₀, map_mul, map_neg, map_natCast, map_pow, swap_Y]
        rw [← C_pow, ← C_eq_natCast, ← C_neg, ← C_mul]
        exact (Polynomial.natDegree_C_mul_le _ _).trans hH0_sw_deg
      have h_term3 : (swap (((p : (k[X])[X]) - 1) * B₀)).natDegree ≤ q := by
        rw [map_mul, map_sub, map_natCast, map_one, ← C_eq_natCast, ← C_1, ← C_sub]
        exact (Polynomial.natDegree_C_mul_le _ _).trans hB₀_sw_deg
      have h_term4 : (swap (X * B₀.derivative)).natDegree ≤ q := by
        rw [map_mul, swap_Y, swap_derivative]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
          rw [coeffDerivation_coeff, coeff_eq_zero_of_natDegree_lt hN, map_zero]).trans hB₀_sw_deg
      dsimp only [G₀]
      rw [map_sub, map_add, map_sub]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le h_term1 h_term2)) h_term3)) h_term4)
    by_cases hQ0 : swap Q = 0
    · simp [hQ0]
    · have hmul := Polynomial.natDegree_mul hf₀_sw_ne hQ0
      rw [← map_mul, ← hQ, hf₀_sw_deg] at hmul; omega
  have hQ_c0 : (swap Q).coeff 0 = -(C ((p * p₀ * b₀ : ℕ) : k) * (X : k[X]) ^ m) := by
    have hsw_mul : (swap G₀).coeff 0 = (swap f₀).coeff 0 * (swap Q).coeff 0 := by
      rw [hQ, map_mul, Polynomial.mul_coeff_zero]
    have hf₀_sw_c0 : (swap f₀).coeff 0 = 1 := by
      have hsw : swap f₀ = 1 + C (C c * X ^ p) * X ^ q := by
        simp only [f₀, map_add, map_one, map_mul, map_pow, swap_C_C, swap_Y, swap_X]
      rw [hsw, coeff_add, ← C_1, coeff_C_zero, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (fun hq0 ↦ absurd hq0.symm hq.ne'), add_zero]
    rw [hf₀_sw_c0, one_mul] at hsw_mul; rw [← hsw_mul]
    ext a; rw [coeff_coeff_swap]
    have hB₀_eq : B₀ = -(X ^ (m + 1) * (C (q₀ : k[X]) * H 0)) := by
      simp only [B₀, ← C_eq_natCast]; ring
    have hB₀_c0 : ∀ u : ℕ, (B₀.coeff u).coeff 0 = 0 := fun u ↦ by
      rw [hB₀_eq, coeff_neg, coeff_X_pow_mul']
      split_ifs <;> simp [hH0_c0]
    have hB₀'_c0 : ∀ u : ℕ, ((X * B₀.derivative).coeff u).coeff 0 = 0 := fun u ↦ by
      cases u with
      | zero => simp
      | succ u =>
        rw [coeff_X_mul, coeff_derivative, ← Nat.cast_succ, ← C_eq_natCast, coeff_mul_C,
          hB₀_c0, zero_mul]
    have hHK_c0 : (((p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * H K₀).coeff a).coeff 0 = 0 := by
      rw [mul_assoc, ← Nat.cast_mul, ← C_eq_natCast, coeff_C_mul, coeff_C_mul,
        ← C_eq_natCast, coeff_C_mul, coeff_X_mul_zero, mul_zero]
    have h_m : ((((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m).coeff a).coeff 0 =
        (C ((p * p₀ * b₀ : ℕ) : k) * (X : k[X]) ^ m).coeff a := by
      simp only [← C_eq_natCast, coeff_C_mul, coeff_X_pow]
      split_ifs <;> simp
    have hp1_c0 : ((((p : (k[X])[X]) - 1) * B₀).coeff a).coeff 0 = 0 := by
      rw [show ((p : (k[X])[X]) - 1) = C ((p : k[X]) - 1) from by simp,
        coeff_C_mul, ← C_1, ← C_eq_natCast, ← C_sub, coeff_C_mul, hB₀_c0, mul_zero]
    simp only [G₀, coeff_sub, coeff_add, hHK_c0, hp1_c0, hB₀'_c0, h_m]
    simp
  have hQ_eq : Q = -(((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m) := by
    have hsw : swap Q = C (-(C ((p * p₀ * b₀ : ℕ) : k) * (X : k[X]) ^ m)) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0, hQ_c0]
    apply swap.injective
    rw [hsw]
    conv_rhs => simp only [map_neg, map_mul, map_natCast, map_pow, swap_Y]
    rw [C_neg, C_mul, C_pow, C_eq_natCast, C_eq_natCast]
  have h_final : c * ((q₀ * r * (m + 1) + p * p₀ * b₀ : ℕ) : k) = 0 := by
    have hcmp := congrArg (fun u : (k[X])[X] ↦ (u.coeff (m + p)).coeff q) hQ
    have h_HK_zero : (H K₀).coeff (m + p) = 0 := by
      ext b; by_contra hne
      have h0 : ((weightPart p q h (-(q : ℤ) + K₀)).coeff (m + p)).coeff b ≠ 0 := by
        simpa [H] using hne
      rw [coeff_coeff_weightPart] at h0
      split_ifs at h0
      · exact h0 (by simp [Polynomial.coeff_eq_zero_of_natDegree_lt hh_xlt])
      · exact h0 rfl
    have hB₀_eq : B₀ = -(X ^ (m + 1) * (C (q₀ : k[X]) * H 0)) := by
      simp only [B₀, ← C_eq_natCast]; ring
    have h_B₀_mp : (B₀.coeff (m + p)).coeff q = -(q₀ : k) * (c * (r : k)) := by
      have hm1 : m + 1 ≤ m + p := by omega
      have hsub : m + p - (m + 1) = p - 1 := by omega
      rw [hB₀_eq, coeff_neg, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h),
        hsub, coeff_C_mul, coeff_neg, ← C_eq_natCast, coeff_C_mul, hH0_pq]
      ring
    have h_B₀'_mp : ((X * B₀.derivative).coeff (m + p)).coeff q =
        ((m + p : ℕ) : k) * (-(q₀ : k) * (c * (r : k))) := by
      have hmp : m + p = (m + p - 1) + 1 := by omega
      rw [hmp, coeff_X_mul, coeff_derivative, ← hmp, ← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega), ← C_eq_natCast, coeff_mul_C, h_B₀_mp]
      ring
    have h_LHS : (G₀.coeff (m + p)).coeff q = c * (q₀ : k) * (r : k) * ((m + 1 : ℕ) : k) := by
      have h1 :
          (((p : (k[X])[X]) * (p₀ : (k[X])[X]) * C X * H K₀).coeff (m + p)).coeff q = 0 := by
        rw [mul_assoc, ← Nat.cast_mul, ← C_eq_natCast, coeff_C_mul, coeff_C_mul, h_HK_zero,
          mul_zero, mul_zero, coeff_zero]
      have h2 : ((((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m).coeff (m + p)).coeff q = 0 := by
        rw [← C_eq_natCast, coeff_C_mul, coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero, coeff_zero]
      have h3 : ((((p : (k[X])[X]) - 1) * B₀).coeff (m + p)).coeff q =
          ((p : k) - 1) * (-(q₀ : k) * (c * (r : k))) := by
        rw [show ((p : (k[X])[X]) - 1) = C ((p : k[X]) - 1) from by simp,
          coeff_C_mul, ← C_1, ← C_eq_natCast, ← C_sub, coeff_C_mul, h_B₀_mp]
      simp only [G₀, coeff_sub, coeff_add, h1, h2, h3, h_B₀'_mp]
      push_cast; ring
    have h_RHS : ((f₀ * Q).coeff (m + p)).coeff q = -(c * (p : k) * (p₀ : k) * (b₀ : k)) := by
      rw [hQ_eq]
      have hf₀_eq : f₀ * -(((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m) =
          -(((p * p₀ * b₀ : ℕ) : (k[X])[X]) * X ^ m) -
            C (C c * ((p * p₀ * b₀ : ℕ) : k[X]) * X ^ q) * X ^ (m + p) := by
        simp only [f₀, map_mul, map_natCast, map_pow]; rw [pow_add]; ring
      rw [hf₀_eq, coeff_sub, coeff_neg, ← C_eq_natCast, coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero, neg_zero, zero_sub,
        coeff_C_mul_X_pow]
      simp only [↓reduceIte, coeff_neg, mul_assoc (C c), coeff_C_mul, ← C_eq_natCast,
        coeff_X_pow, mul_one]
      push_cast; ring
    rw [h_LHS, h_RHS] at hcmp
    have hsum0 : c * (q₀ : k) * (r : k) * ((m + 1 : ℕ) : k) +
        c * (p : k) * (p₀ : k) * (b₀ : k) = 0 := by linear_combination hcmp
    convert hsum0 using 1; push_cast; ring
  have hnat_eq : q₀ * r * (m + 1) + p * p₀ * b₀ = 0 :=
    Nat.cast_eq_zero.mp ((mul_eq_zero.mp h_final).resolve_left hc)
  have hr0 : r = 0 := by
    rcases mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hnat_eq) with h2 | hm1
    · exact (mul_eq_zero.mp h2).resolve_left hq₀_pos.ne'
    · omega
  have hb₀0 : b₀ = 0 :=
    (mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hnat_eq)).resolve_left
      (mul_ne_zero hp.ne' hp₀_pos.ne')
  have hf_0l : (f.coeff 0).coeff (swap f).natDegree ≠ 0 := by
    have hr_eq : ((swap f).coeff (swap f).natDegree).natDegree = r := rfl
    rw [← coeff_coeff_swap, h_fl, hr_eq, hr0, pow_zero, mul_one, coeff_C]
    simpa using ha_lc
  have hW₀_le : W₀ ≤ -(p : ℤ) * (swap f).natDegree := by
    simpa [W₀] using Finset.min'_le _ _ (mem_weights_of_coeff_ne_zero p q hf_0l)
  rw [hW₀_eq, hb₀0, Nat.cast_zero, mul_zero] at hW₀_le
  nlinarith [Int.natCast_pos.mpr hp, Int.natCast_pos.mpr hf_ydeg]

end SimplicityProof

public section

namespace Polynomial

/-- **Bivariate Shukla simplicity theorem (`Polynomial (Polynomial k)` model).**
If `k` is a field of characteristic zero, `c ≠ 0`, and `p, q, m ≥ 1`, then the bivariate Shukla
derivation `(1 + C (C c) * X ^ p * C X ^ q) ∂_x + X ^ m ∂_y` yields a simple differential ring
on `(k[X])[X]`. -/
theorem isSimpleDifferentialRing_bivariateShukla {k : Type*} [Field k] [CharZero k]
    {c : k} (hc : c ≠ 0) {p q m : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) :
    (bivariateShuklaDerivation k c p q m).IsSimpleDifferentialRing :=
  isSimpleDifferentialRing_bivariateShukla_aux hc hp hq hm

end Polynomial

namespace MvPolynomial

/-- **Bivariate Shukla simplicity theorem (`MvPolynomial (Fin 2) k` model).**
If `k` is a field of characteristic zero, `c ≠ 0`, and `p, q, m ≥ 1`, then
`(1 + C c * X 0 ^ p * X 1 ^ q) ∂₀ + X 0 ^ m ∂₁` yields a simple differential ring on
`k[X₀, X₁]`. -/
theorem isSimpleDifferentialRing_bivariateShukla {k : Type*} [Field k] [CharZero k]
    {c : k} (hc : c ≠ 0) {p q m : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) :
    (bivariateShuklaDerivation k c p q m).IsSimpleDifferentialRing :=
  (AlgEquiv.isSimpleDifferentialRing_iff
    ((Polynomial.Bivariate.equivMvPolynomial k).symm.trans Polynomial.Bivariate.swap)
    (swap_equivMvPolynomial_symm_bivariateShuklaDerivation c p q m)).mpr
    (Polynomial.isSimpleDifferentialRing_bivariateShukla hc hp hq hm)

/-- Swapped-variable corollary: `(X 1 ^ m) ∂₀ + (1 + C c * X 0 ^ q * X 1 ^ p) ∂₁` yields a
simple differential ring on `MvPolynomial (Fin 2) k` when `k` is a field of characteristic zero,
`c ≠ 0`, and `0 < p, q, m`. -/
theorem isSimpleDifferentialRing_bivariateShukla_swap {k : Type*} [Field k] [CharZero k]
    {c : k} (hc : c ≠ 0) {p q m : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) :
    (((X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ m) • pderiv 0 +
      (1 + (C c : MvPolynomial (Fin 2) k) * X 0 ^ q * X 1 ^ p) • pderiv 1 :
        Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)).IsSimpleDifferentialRing :=
  by
  let e := renameEquiv k (Equiv.swap (0 : Fin 2) 1)
  let D₂ : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
    ((X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ m) • pderiv 0 +
      (1 + (C c : MvPolynomial (Fin 2) k) * X 0 ^ q * X 1 ^ p) • pderiv 1
  have hD₂ : ∀ f : MvPolynomial (Fin 2) k,
      e (bivariateShuklaDerivation k c p q m f) = D₂ (e f) := by
    have hpull : bivariateShuklaDerivation k c p q m = D₂.conjAlgEquiv e.symm := by
      apply MvPolynomial.derivation_ext; intro i; fin_cases i
      · change bivariateShuklaDerivation k c p q m (X 0) = (D₂.conjAlgEquiv e.symm) (X 0)
        rw [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm]
        have he0 : e (X 0) = (X 1 : MvPolynomial (Fin 2) k) := by simp [e]
        have hD₂_1 : D₂ (X 1) = 1 + C c * X 0 ^ q * X 1 ^ p := by simp [D₂]
        rw [bivariateShuklaDerivation_X_zero, he0, hD₂_1]
        have hsymm0 : e.symm (X 0 : MvPolynomial (Fin 2) k) = X 1 := by simp [e]
        have hsymm1 : e.symm (X 1 : MvPolynomial (Fin 2) k) = X 0 := by simp [e]
        have hsymmc : e.symm (C c) = C c := by
          rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
        simp only [map_add, map_one, map_mul, map_pow, hsymmc, hsymm0, hsymm1]
        ring
      · change bivariateShuklaDerivation k c p q m (X 1) = (D₂.conjAlgEquiv e.symm) (X 1)
        rw [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm]
        have he1 : e (X 1) = (X 0 : MvPolynomial (Fin 2) k) := by simp [e]
        have hD₂_0 : D₂ (X 0) = X 1 ^ m := by simp [D₂]
        rw [bivariateShuklaDerivation_X_one, he1, hD₂_0]; simp [e]
    intro f
    simpa [Derivation.conjAlgEquiv_apply] using congrArg e (DFunLike.congr_fun hpull f)
  exact (AlgEquiv.isSimpleDifferentialRing_iff e hD₂).mp
    (isSimpleDifferentialRing_bivariateShukla hc hp hq hm)

/-! ### Concrete witness and hypothesis-sharpness counterexamples -/

/-- Concrete nontrivial witness: `ℚ[X₀, X₁]` with `(1 + X₀ * X₁) ∂₀ + X₀ ∂₁`
is simple. -/
theorem isSimpleDifferentialRing_bivariateShukla_rat :
    (bivariateShuklaDerivation ℚ 1 1 1 1).IsSimpleDifferentialRing :=
  isSimpleDifferentialRing_bivariateShukla one_ne_zero Nat.one_pos Nat.one_pos Nat.one_pos

private lemma not_isSimple_of_mem_diff_ideal {k : Type*} [CommRing k]
    {D : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)}
    {g : MvPolynomial (Fin 2) k} (hg0 : g ≠ 0)
    (hdiff : (Ideal.span {g}).IsDifferential D)
    (hnot1 : (1 : MvPolynomial (Fin 2) k) ∉ Ideal.span {g}) :
    ¬ D.IsSimpleDifferentialRing := by
  intro hsim
  rcases hsim.eq_bot_or_eq_top hdiff with hbot | htop
  · exact hg0 (Ideal.span_singleton_eq_bot.mp hbot)
  · exact hnot1 (htop ▸ Submodule.mem_top)

/-- Sharpness of `c ≠ 0`: when `c = 0` and `p = q = m = 1`, `2 X₁ - X₀²` generates a
nontrivial proper differential ideal. -/
theorem not_isSimpleDifferentialRing_bivariateShukla_zero_coeff :
    ¬ (bivariateShuklaDerivation ℚ 0 1 1 1).IsSimpleDifferentialRing := by
  let g : MvPolynomial (Fin 2) ℚ := 2 * X 1 - X 0 ^ 2
  refine not_isSimple_of_mem_diff_ideal (g := g) ?_ ?_ ?_
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)) h0
    simp [g] at hev
  · refine Ideal.isDifferential_span_singleton_of_apply_eq_zero ?_
    rw [bivariateShuklaDerivation_apply]
    have hp0 : pderiv 0 g = -2 * X 0 := by simp [g]
    have hp1 : pderiv 1 g = 2 := by simp [g]
    rw [hp0, hp1]; simp only [C_0, zero_mul, add_zero, pow_one, one_mul]; ring
  · rw [Ideal.mem_span_singleton]; rintro ⟨u, hu⟩
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℚ))) hu
    simp [g] at hev

/-- Sharpness of `0 < q`: when `q = 0` and `c = p = m = 1`, `(1 + X₀) ∂₀ + X₀ ∂₁` leaves
`Ideal.span {1 + X₀}` differentially invariant. -/
theorem not_isSimpleDifferentialRing_bivariateShukla_zero_exp :
    ¬ (bivariateShuklaDerivation ℚ 1 1 0 1).IsSimpleDifferentialRing := by
  let g : MvPolynomial (Fin 2) ℚ := 1 + X 0
  refine not_isSimple_of_mem_diff_ideal (g := g) ?_ ?_ ?_
  · intro h0; have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℚ))) h0; simp [g] at hev
  · refine Ideal.isDifferential_span_singleton_of_mem ?_
    rw [bivariateShuklaDerivation_apply,
      show pderiv 0 g = 1 from by simp [g],
      show pderiv 1 g = 0 from by simp [g]]
    simp [g]
  · rw [Ideal.mem_span_singleton]; rintro ⟨u, hu⟩
    have hev := congrArg (MvPolynomial.eval (fun i ↦ if i = 0 then (-1 : ℚ) else 0)) hu
    simp [g] at hev

/-- Sharpness of `CharZero k`: over `ZMod 2`, `Ideal.span {X 0 ^ 2}` is a nontrivial proper
differential ideal for `(1 + X₀ * X₁) ∂₀ + X₀ ∂₁`. -/
theorem not_isSimpleDifferentialRing_bivariateShukla_zmod_two :
    ¬ (bivariateShuklaDerivation (ZMod 2) 1 1 1 1).IsSimpleDifferentialRing := by
  let g : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2
  refine not_isSimple_of_mem_diff_ideal (g := g) ?_ ?_ ?_
  · intro h0; have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ZMod 2))) h0; simp [g] at hev
  · refine Ideal.isDifferential_span_singleton_of_apply_eq_zero ?_
    rw [bivariateShuklaDerivation_apply,
      show pderiv 0 g = 0 from by
        have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
          rw [← Nat.cast_ofNat (R := MvPolynomial (Fin 2) (ZMod 2)), ← map_natCast C,
            show ((2 : ℕ) : ZMod 2) = 0 from by decide, map_zero]
        simp [g, h2],
      show pderiv 1 g = 0 from by simp [g]]
    simp
  · rw [Ideal.mem_span_singleton]; rintro ⟨u, hu⟩
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ZMod 2))) hu
    simp [g] at hev

end MvPolynomial
