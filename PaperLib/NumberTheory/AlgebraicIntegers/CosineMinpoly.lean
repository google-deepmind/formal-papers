module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import PaperLib.NumberTheory.AlgebraicIntegers.TrigonometricLehmer
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank

/-!
# Minimal Polynomials of Algebraic Cosines (Lehmer 1933 & Watkins–Zeitlin 1993)

This module proves Lehmer's 1933 degree and minimal-polynomial theorem and the 1993 Watkins–Zeitlin
complete root characterization for the algebraic integers `2 * Real.cos (2 * Real.pi * k / n)`:
1. **Primitive root and complex cosine bridge**: identification of
   `ζ = Complex.exp (2 * Real.pi * Complex.I * k / n)` as a primitive `n`-th root of unity when
   `n ≠ 0` and `Nat.Coprime k n`, together with Euler's formula
   `((2 * Real.cos θ : ℝ) : ℂ) = e^{iθ} + e^{-iθ}`.
2. **Lehmer's Theorem (1933)**: for `3 ≤ n` and `Nat.Coprime k n`, `ζ ∉ Set.range (algebraMap ℝ ℂ)`
   and `[ℚ⟮ζ⟯ : ℚ⟮ζ + ζ⁻¹⟯] = 2`, yielding `2 ∣ n.totient`,
   `Module.finrank ℚ ℚ⟮2 * Real.cos (2 * Real.pi * k / n)⟯ = n.totient / 2`, exact degree
   `n.totient / 2` for both `minpoly ℚ` and `minpoly ℤ`, monicity and irreducibility of `minpoly ℤ`
   over `ℤ`, and Gauss-lemma compatibility with `minpoly ℚ`.
3. **Watkins–Zeitlin Theorem (1993)**: the half-interval coprime index set
   `Real.coprimeHalfFinset n` of cardinality `n.totient / 2` (`3 ≤ n`), injectivity of
   `k ↦ 2 * Real.cos (2 * Real.pi * k / n)` on `Real.coprimeHalfFinset n`, Galois invariance of
   `minpoly ℚ` and `minpoly ℤ` across coprime numerators, complete linear-factor splitting over
   `ℝ` and `ℂ`, exact `rootSet` characterizations over `ℝ` and `ℂ`, and separability over `ℚ`.
4. **Concrete and sharpness witnesses**: exact minimal polynomials at `n = 3` (`X + 1`), `n = 6`
   (`X - 1`), and `n = 5` (`X ^ 2 + X - 1` of degree `2` with distinct roots `2 * cos (2π/5)` and
   `2 * cos (4π/5)`), together with the non-coprime sharpness witness `(n, k) = (8, 2)` of degree
   `1 ≠ 8.totient / 2 = 2`.

## Main declarations

* `Real.isPrimitiveRoot_exp_two_pi_mul_I_div`, `Real.two_mul_cos_eq_exp_add_inv`,
  `Real.two_mul_cos_two_pi_div_eq_sub_add_inv`: complex exponential primitive root and cosine
  bridge.
* `Real.exp_two_pi_mul_I_div_not_mem_range_ofReal`, `Real.relfinrank_adjoin_two_mul_cos_adjoin_exp`,
  `Real.finrank_adjoin_two_mul_cos`, `Real.natDegree_minpoly_rat_two_mul_cos`,
  `Real.natDegree_minpoly_int_two_mul_cos`, `Real.monic_minpoly_int_two_mul_cos`,
  `Real.irreducible_minpoly_int_two_mul_cos`, `Real.map_minpoly_int_two_mul_cos`: Lehmer's
  degree, integrality, monicity, and irreducibility theorems.
* `Real.coprimeHalfFinset`, `Real.card_coprimeHalfFinset_eq_totient_div_two`,
  `Real.injOn_two_mul_cos_coprimeHalfFinset`, `Real.aeval_minpoly_rat_two_mul_cos_eq_zero`,
  `Real.minpoly_rat_two_mul_cos_eq_of_coprime`, `Real.map_minpoly_rat_two_mul_cos_eq_prod_linear`,
  `Real.mem_rootSet_minpoly_rat_two_mul_cos_iff`, `Real.separable_minpoly_rat_two_mul_cos`:
  Watkins–Zeitlin root characterization and linear factorization.

## References

* Boon Leong Ng, *Independence equivalence classes of cycles*, arXiv:2104.10080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped IntermediateField

namespace Real

section PrimitiveRootAndBridge

/-- For `n ≠ 0` and `Nat.Coprime k n`, `Complex.exp (2 * Real.pi * Complex.I * k / n)` is a
primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_exp_two_pi_mul_I_div {k n : ℕ} (hn : n ≠ 0) (hkn : Nat.Coprime k n) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I * k / n)) n := by
  have h := Complex.isPrimitiveRoot_exp_of_coprime k n hn hkn
  convert h using 2
  ring

/-- Euler's cosine identity in `ℂ`: for every real angle `θ`,
`((2 * Real.cos θ : ℝ) : ℂ) = Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹`. -/
theorem two_mul_cos_eq_exp_add_inv (θ : ℝ) :
    ((2 * Real.cos θ : ℝ) : ℂ) = Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, ← neg_mul]
  push_cast
  rw [Complex.cos]
  ring

/-- For `n ≠ 0`, `((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ) = ζ + ζ⁻¹` where
`ζ = Complex.exp (2 * Real.pi * Complex.I * k / n)`. -/
theorem two_mul_cos_two_pi_div_eq_sub_add_inv {k n : ℕ} (hn : n ≠ 0) :
    ((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * k / n) +
        (Complex.exp (2 * Real.pi * Complex.I * k / n))⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [two_mul_cos_eq_exp_add_inv]
  have harg : ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ) := by
    push_cast
    field_simp [hn0]
  rw [harg]

private lemma isIntegral_two_mul_cos_two_pi_div (k n : ℕ) :
    IsIntegral ℤ (2 * Real.cos (2 * Real.pi * k / n)) := by
  have h := Real.isIntegral_two_mul_cos_two_mul_rat_mul_pi ((k : ℚ) / (n : ℚ))
  have harg : 2 * (((k : ℚ) / (n : ℚ) : ℚ) : ℝ) * Real.pi =
      2 * Real.pi * (k : ℝ) / (n : ℝ) := by
    push_cast
    ring
  rwa [harg] at h

end PrimitiveRootAndBridge

section LehmerTheorem

/-- When `3 ≤ n` and `Nat.Coprime k n`, the primitive `n`-th root of unity
`Complex.exp (2 * Real.pi * Complex.I * k / n)` is non-real (`∉ Set.range (algebraMap ℝ ℂ)`). -/
theorem exp_two_pi_mul_I_div_not_mem_range_ofReal {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) :
    Complex.exp (2 * Real.pi * Complex.I * k / n) ∉ Set.range (algebraMap ℝ ℂ) := by
  rintro ⟨r, hr⟩
  have hn0 : n ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I * k / n)) n :=
    isPrimitiveRoot_exp_two_pi_mul_I_div hn0 hkn
  have hpow : (r : ℂ) ^ n = 1 := by
    change (algebraMap ℝ ℂ r) ^ n = 1
    rw [hr, hζ.pow_eq_one]
  have hpow_real : r ^ n = 1 := Complex.ofReal_injective (by simpa using hpow)
  have habs_pow : |r| ^ n = 1 := by
    rw [← abs_pow, hpow_real, abs_one]
  have habs : |r| = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : |r| ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (abs_nonneg r) hn0
      rw [one_pow, habs_pow] at h1
      exact lt_irrefl 1 h1
    · have h1 : 1 ^ n < |r| ^ n := pow_lt_pow_left₀ hgt zero_le_one hn0
      rw [one_pow, habs_pow] at h1
      exact lt_irrefl 1 h1
  have hsq : r ^ 2 = 1 := by
    rw [← sq_abs, habs, one_pow]
  have hζsq : Complex.exp (2 * Real.pi * Complex.I * k / n) ^ 2 = 1 := by
    rw [← hr, ← map_pow, hsq, map_one]
  have hdvd : n ∣ 2 := hζ.dvd_of_pow_eq_one 2 hζsq
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma adjoin_two_mul_cos_le_adjoin_exp {k n : ℕ} (hn : n ≠ 0) :
    ℚ⟮((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ)⟯ ≤
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I * k / n)⟯ := by
  rw [IntermediateField.adjoin_simple_le_iff, two_mul_cos_two_pi_div_eq_sub_add_inv hn]
  have hmem := IntermediateField.mem_adjoin_simple_self ℚ
    (Complex.exp (2 * Real.pi * Complex.I * k / n))
  exact add_mem hmem (inv_mem hmem)

private lemma finrank_adjoin_eq_two_of_add_inv_mem {K : IntermediateField ℚ ℂ} {ζ : ℂ}
    (hζ_ne : ζ ≠ 0) (hadd : ζ + ζ⁻¹ ∈ K) (hnot : ζ ∉ K) :
    Module.finrank K (IntermediateField.adjoin K {ζ}) = 2 := by
  let a : K := ⟨ζ + ζ⁻¹, hadd⟩
  let tail : K[X] := -C a * X + 1
  let p : K[X] := X ^ 2 + tail
  have htail_deg : tail.degree < (X ^ 2 : K[X]).degree := by
    have hc : (-C a * X : K[X]).degree ≤ 1 := by
      simpa [neg_mul] using (degree_C_mul_X_le (-a))
    have h1 : (1 : K[X]).degree ≤ 1 := degree_one_le.trans (by decide)
    calc tail.degree ≤ max (-C a * X : K[X]).degree (1 : K[X]).degree := degree_add_le _ _
      _ ≤ 1 := max_le hc h1
      _ < (2 : WithBot ℕ) := by decide
      _ = (X ^ 2 : K[X]).degree := by simp
  have hp_monic : p.Monic := (monic_X_pow 2).add_of_left htail_deg
  have htail_natDeg : tail.natDegree < (X ^ 2 : K[X]).natDegree := by
    have hc : (-C a * X : K[X]).natDegree ≤ 1 :=
      (natDegree_mul_le).trans (by simp)
    calc tail.natDegree ≤ max (-C a * X : K[X]).natDegree (1 : K[X]).natDegree :=
          natDegree_add_le _ _
      _ ≤ 1 := max_le hc (by simp)
      _ < 2 := by decide
      _ = (X ^ 2 : K[X]).natDegree := by simp
  have hp_deg : p.natDegree = 2 := by
    rw [show p = X ^ 2 + tail from rfl, natDegree_add_eq_left_of_natDegree_lt htail_natDeg]
    simp
  have haeval : aeval ζ p = 0 := by
    simp only [p, tail, map_add, map_neg, map_mul, map_pow, map_one, aeval_X, aeval_C]
    change ζ ^ 2 + (-(ζ + ζ⁻¹) * ζ + 1) = 0
    field_simp [hζ_ne]
    ring
  have hζ_int : IsIntegral K ζ := ⟨p, hp_monic, haeval⟩
  rw [IntermediateField.adjoin.finrank hζ_int]
  refine le_antisymm ?_ ?_
  · exact (natDegree_le_of_dvd (minpoly.dvd K ζ haeval) hp_monic.ne_zero).trans_eq hp_deg
  · refine (minpoly.two_le_natDegree_iff hζ_int).mpr ?_
    rintro ⟨y, hy⟩
    exact hnot (hy ▸ y.property)

/-- For `3 ≤ n` and `Nat.Coprime k n`, the degree of `ℚ⟮ζ⟯` over `ℚ⟮2 * Real.cos (2 * π * k / n)⟯`
inside `ℂ` equals `2`. -/
theorem relfinrank_adjoin_two_mul_cos_adjoin_exp {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) :
    IntermediateField.relfinrank
      ℚ⟮((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ)⟯
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I * k / n)⟯ = 2 := by
  have hn0 : n ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)
  let c : ℝ := 2 * Real.cos (2 * Real.pi * k / n)
  let K : IntermediateField ℚ ℂ := ℚ⟮(c : ℂ)⟯
  have hc : (c : ℂ) = ζ + ζ⁻¹ := two_mul_cos_two_pi_div_eq_sub_add_inv hn0
  have hle : K ≤ ℚ⟮ζ⟯ := adjoin_two_mul_cos_le_adjoin_exp hn0
  have hres : (IntermediateField.adjoin K {ζ}).restrictScalars ℚ = ℚ⟮ζ⟯ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right.mpr hle]
  let e : IntermediateField.extendScalars hle ≃ₗ[K] IntermediateField.adjoin K {ζ} :=
    { toFun := fun x ↦ ⟨x.val, (SetLike.ext_iff.mp hres x.val).mpr x.property⟩
      invFun := fun x ↦ ⟨x.val, (SetLike.ext_iff.mp hres x.val).mp x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq : K.relfinrank ℚ⟮ζ⟯ = Module.finrank K (IntermediateField.adjoin K {ζ}) := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle, e.finrank_eq]
  rw [heq]
  have hadd : ζ + ζ⁻¹ ∈ K := by
    rw [← hc]
    exact IntermediateField.mem_adjoin_simple_self ℚ (c : ℂ)
  have hnot : ζ ∉ K := by
    intro hmem
    have hK_real : K ≤ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ).fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨c, rfl⟩
    obtain ⟨r, hr⟩ := hK_real hmem
    exact exp_two_pi_mul_I_div_not_mem_range_ofReal hn hkn ⟨r, hr⟩
  exact finrank_adjoin_eq_two_of_add_inv_mem (Complex.exp_ne_zero _) hadd hnot

/-- For `3 ≤ n` and `Nat.Coprime k n`, the degree of `ℚ⟮ζ⟯` over `ℚ⟮(ζ + ζ⁻¹ : ℂ)⟯` inside `ℂ`
equals `2`, where `ζ = Complex.exp (2 * Real.pi * Complex.I * k / n)`. -/
theorem relfinrank_adjoin_exp_add_inv_adjoin_exp {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) :
    IntermediateField.relfinrank
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I * k / n) +
        (Complex.exp (2 * Real.pi * Complex.I * k / n))⁻¹⟯
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I * k / n)⟯ = 2 := by
  rw [← two_mul_cos_two_pi_div_eq_sub_add_inv (by omega)]
  exact relfinrank_adjoin_two_mul_cos_adjoin_exp hn hkn

/-- Twice `[ℚ⟮2 * Real.cos (2 * Real.pi * k / n)⟯ : ℚ]` equals `n.totient` for `3 ≤ n` and
`Nat.Coprime k n`. In particular, `2 ∣ n.totient`. -/
theorem two_mul_finrank_adjoin_two_mul_cos {k n : ℕ} (hn : 3 ≤ n) (hkn : Nat.Coprime k n) :
    2 * Module.finrank ℚ ℚ⟮2 * Real.cos (2 * Real.pi * k / n)⟯ = n.totient := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  let c : ℝ := 2 * Real.cos (2 * Real.pi * k / n)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp_two_pi_mul_I_div hn0 hkn
  have htower := IntermediateField.finrank_bot_mul_relfinrank
    (adjoin_two_mul_cos_le_adjoin_exp (k := k) hn0)
  rw [relfinrank_adjoin_two_mul_cos_adjoin_exp hn hkn, hζ.finrank_adjoin_eq_totient] at htower
  have hc_int : IsIntegral ℚ c := (isIntegral_two_mul_cos_two_pi_div k n).tower_top
  have hc_complex_int : IsIntegral ℚ (c : ℂ) := by
    refine ⟨minpoly ℚ c, minpoly.monic hc_int, ?_⟩
    change aeval (algebraMap ℝ ℂ c) (minpoly ℚ c) = 0
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hmin : minpoly ℚ (c : ℂ) = minpoly ℚ c :=
    minpoly.algHom_eq ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) Complex.ofReal_injective c
  have hfin_eq : Module.finrank ℚ ℚ⟮(c : ℂ)⟯ = Module.finrank ℚ ℚ⟮c⟯ := by
    rw [IntermediateField.adjoin.finrank hc_complex_int,
      IntermediateField.adjoin.finrank hc_int, hmin]
  rw [hfin_eq, mul_comm] at htower
  exact htower

/-- **Lehmer's Theorem (1933), field-degree form**: for `3 ≤ n` and `Nat.Coprime k n`,
`Module.finrank ℚ ℚ⟮2 * Real.cos (2 * Real.pi * k / n)⟯ = n.totient / 2`. -/
theorem finrank_adjoin_two_mul_cos {k n : ℕ} (hn : 3 ≤ n) (hkn : Nat.Coprime k n) :
    Module.finrank ℚ ℚ⟮2 * Real.cos (2 * Real.pi * k / n)⟯ = n.totient / 2 := by
  have h := two_mul_finrank_adjoin_two_mul_cos hn hkn
  omega

/-- **Lehmer's Theorem (1933), rational minimal polynomial degree**: for `3 ≤ n` and
`Nat.Coprime k n`, `(minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).natDegree = n.totient / 2`. -/
theorem natDegree_minpoly_rat_two_mul_cos {k n : ℕ} (hn : 3 ≤ n) (hkn : Nat.Coprime k n) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).natDegree = n.totient / 2 := by
  have hint : IsIntegral ℚ (2 * Real.cos (2 * Real.pi * k / n)) :=
    (isIntegral_two_mul_cos_two_pi_div k n).tower_top
  rw [← IntermediateField.adjoin.finrank hint]
  exact finrank_adjoin_two_mul_cos hn hkn

/-- For every `k, n : ℕ`, the integer minimal polynomial
`minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))` is monic. -/
theorem monic_minpoly_int_two_mul_cos (k n : ℕ) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).Monic :=
  minpoly.monic (isIntegral_two_mul_cos_two_pi_div k n)

/-- For every `k, n : ℕ`, the integer minimal polynomial
`minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))` is irreducible over `ℤ`. -/
theorem irreducible_minpoly_int_two_mul_cos (k n : ℕ) :
    Irreducible (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))) :=
  minpoly.irreducible (isIntegral_two_mul_cos_two_pi_div k n)

/-- For every `k, n : ℕ`, casting the integer minimal polynomial
`minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))` to `ℚ[X]` recovers
`minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))`. -/
theorem map_minpoly_int_two_mul_cos (k n : ℕ) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).map (Int.castRingHom ℚ) =
      minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n)) :=
  (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ
    (isIntegral_two_mul_cos_two_pi_div k n)).symm

/-- **Lehmer's Theorem (1933), integer minimal polynomial degree**: for `3 ≤ n` and
`Nat.Coprime k n`, `(minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).natDegree = n.totient / 2`. -/
theorem natDegree_minpoly_int_two_mul_cos {k n : ℕ} (hn : 3 ≤ n) (hkn : Nat.Coprime k n) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).natDegree = n.totient / 2 := by
  rw [← (monic_minpoly_int_two_mul_cos k n).natDegree_map (Int.castRingHom ℚ),
    map_minpoly_int_two_mul_cos, natDegree_minpoly_rat_two_mul_cos hn hkn]

end LehmerTheorem

section WatkinsZeitlinTheorem

/-- The half-interval coprime index set `{k ∈ {1, ..., ⌊(n-1)/2⌋} | Nat.Coprime k n}`,
indexing the `n.totient / 2` distinct real Galois conjugates `2 * Real.cos (2 * Real.pi * k / n)`
for `3 ≤ n`. -/
def coprimeHalfFinset (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 ((n + 1) / 2)).filter (fun k ↦ Nat.Coprime k n)

/-- Definitional unfolding of `Real.coprimeHalfFinset`. -/
theorem coprimeHalfFinset_def (n : ℕ) :
    coprimeHalfFinset n = (Finset.Ico 1 ((n + 1) / 2)).filter (fun k ↦ Nat.Coprime k n) := by
  rfl

/-- Membership characterization for `Real.coprimeHalfFinset`. -/
@[simp, grind =]
theorem mem_coprimeHalfFinset {k n : ℕ} :
    k ∈ coprimeHalfFinset n ↔ 1 ≤ k ∧ 2 * k < n ∧ Nat.Coprime k n := by
  rw [coprimeHalfFinset_def, Finset.mem_filter, Finset.mem_Ico]
  omega

/-- For `3 ≤ n`, the cardinality of `Real.coprimeHalfFinset n` equals `n.totient / 2`. -/
theorem card_coprimeHalfFinset_eq_totient_div_two {n : ℕ} (hn : 3 ≤ n) :
    (coprimeHalfFinset n).card = n.totient / 2 := by
  let S : Finset ℕ := (Finset.Ico 1 n).filter (fun k ↦ Nat.Coprime k n)
  let R : Finset ℕ := (coprimeHalfFinset n).image (fun k ↦ n - k)
  have hS_card : S.card = n.totient := by
    rw [Nat.totient_eq_card_coprime]
    have hEq : Finset.filter (fun a ↦ Nat.Coprime n a) (Finset.range n) = S := by
      ext a
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.coprime_comm]
      constructor
      · rintro ⟨ha, hcop⟩
        refine ⟨⟨?_, ha⟩, hcop⟩
        by_contra hlt
        have ha0 : a = 0 := by omega
        subst ha0
        rw [Nat.coprime_zero_right] at hcop
        omega
      · rintro ⟨⟨_, ha⟩, hcop⟩
        exact ⟨ha, hcop⟩
    rw [hEq]
  have hdisj : Disjoint (coprimeHalfFinset n) R := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_coprimeHalfFinset] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    rw [mem_coprimeHalfFinset] at hy
    omega
  have hunion : coprimeHalfFinset n ∪ R = S := by
    ext x
    simp only [Finset.mem_union, mem_coprimeHalfFinset, R, Finset.mem_image, S, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro (⟨h1, h2, hcop⟩ | ⟨y, ⟨hy1, hy2, hycop⟩, rfl⟩)
      · exact ⟨⟨h1, by omega⟩, hcop⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        exact (Nat.coprime_self_sub_left (by omega : y ≤ n)).mpr hycop
    · rintro ⟨⟨hx1, hxn⟩, hcop⟩
      have hne : 2 * x ≠ n := by
        intro heq
        have hdvd : x ∣ n := ⟨2, by omega⟩
        have hx_one : x = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd dvd_rfl hdvd)
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx1, hlt, hcop⟩
      · refine Or.inr ⟨n - x, ⟨by omega, by omega, ?_⟩, by omega⟩
        exact (Nat.coprime_self_sub_left (by omega : x ≤ n)).mpr hcop
  have hinj : Set.InjOn (fun k ↦ n - k) (coprimeHalfFinset n) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, mem_coprimeHalfFinset] at ha hb
    dsimp only at hab
    omega
  have hR_card : R.card = (coprimeHalfFinset n).card := Finset.card_image_of_injOn hinj
  have hdouble : 2 * (coprimeHalfFinset n).card = n.totient := by
    rw [two_mul]
    nth_rw 2 [← hR_card]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
  omega

/-- The map `k ↦ 2 * Real.cos (2 * Real.pi * k / n)` is injective on
`Real.coprimeHalfFinset n`. -/
theorem injOn_two_mul_cos_coprimeHalfFinset (n : ℕ) :
    Set.InjOn (fun k : ℕ ↦ 2 * Real.cos (2 * Real.pi * k / n)) (coprimeHalfFinset n) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_coprimeHalfFinset] at ha hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcos : Real.cos (2 * Real.pi * (a : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (b : ℝ) / (n : ℝ)) :=
    mul_left_cancel₀ two_ne_zero hab
  have ha_mem : 2 * Real.pi * (a : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]
    have h2a : (2 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ n)
    calc 2 * Real.pi * (a : ℝ) = Real.pi * (2 * (a : ℝ)) := by ring
      _ ≤ Real.pi * (n : ℝ) := by gcongr
  have hb_mem : 2 * Real.pi * (b : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]
    have h2b : (2 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ n)
    calc 2 * Real.pi * (b : ℝ) = Real.pi * (2 * (b : ℝ)) := by ring
      _ ≤ Real.pi * (n : ℝ) := by gcongr
  have harg : 2 * Real.pi * (a : ℝ) / (n : ℝ) = 2 * Real.pi * (b : ℝ) / (n : ℝ) :=
    Real.injOn_cos ha_mem hb_mem hcos
  have hcast : (a : ℝ) = (b : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact mul_left_cancel₀ h2pi ((div_left_inj₀ hn_pos.ne').mp harg)
  exact Nat.cast_injective hcast

/-- For `n ≠ 0` and coprime `k, k'` to `n`, `2 * Real.cos (2 * Real.pi * k' / n)` is a root of
`minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))`. -/
theorem aeval_minpoly_rat_two_mul_cos_eq_zero {k k' n : ℕ} (hn : n ≠ 0)
    (hkn : Nat.Coprime k n) (hk'n : Nat.Coprime k' n) :
    aeval (2 * Real.cos (2 * Real.pi * k' / n))
      (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))) = 0 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have : NeZero n := ⟨hn⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)
  let ζ' : ℂ := Complex.exp (2 * Real.pi * Complex.I * k' / n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp_two_pi_mul_I_div hn hkn
  have hζ' : IsPrimitiveRoot ζ' n := isPrimitiveRoot_exp_two_pi_mul_I_div hn hk'n
  have : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hζ_gen : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ ζ) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  obtain ⟨ι, hι, -⟩ :=
    hζ_gen.existsUnique_algHom_apply_eq (cyclotomic.irreducible_rat hn_pos) hζ'
  have hc_mem : ((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ) ∈ ℚ⟮ζ⟯ := by
    rw [two_mul_cos_two_pi_div_eq_sub_add_inv hn]
    have hmem := IntermediateField.mem_adjoin_simple_self ℚ ζ
    exact add_mem hmem (inv_mem hmem)
  let y : ℚ⟮ζ⟯ := ⟨((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ), hc_mem⟩
  have hy_eval : aeval y (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))) = 0 := by
    apply Subtype.val_injective
    change (ℚ⟮ζ⟯.val) (aeval y (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n)))) =
      (ℚ⟮ζ⟯.val) 0
    rw [← aeval_algHom_apply, map_zero]
    change aeval (algebraMap ℝ ℂ (2 * Real.cos (2 * Real.pi * k / n)))
      (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))) = 0
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hι_y : ι y = ((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ) := by
    have hy_eq : y = IntermediateField.AdjoinSimple.gen ℚ ζ +
        (IntermediateField.AdjoinSimple.gen ℚ ζ)⁻¹ := by
      apply Subtype.ext
      exact two_mul_cos_two_pi_div_eq_sub_add_inv hn
    rw [hy_eq, map_add, map_inv₀, hι, two_mul_cos_two_pi_div_eq_sub_add_inv hn]
  have hcomplex : aeval ((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ)
      (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))) = 0 := by
    rw [← hι_y, aeval_algHom_apply, hy_eval, map_zero]
  apply Complex.ofReal_injective
  change algebraMap ℝ ℂ (aeval (2 * Real.cos (2 * Real.pi * k' / n))
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n)))) = algebraMap ℝ ℂ 0
  rw [← aeval_algebraMap_apply, map_zero]
  exact hcomplex

/-- For `n ≠ 0` and coprime `k, k'` to `n`, `2 * Real.cos (2 * Real.pi * k' / n)` is a root of
`minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))`. -/
theorem aeval_minpoly_int_two_mul_cos_eq_zero {k k' n : ℕ} (hn : n ≠ 0)
    (hkn : Nat.Coprime k n) (hk'n : Nat.Coprime k' n) :
    aeval (2 * Real.cos (2 * Real.pi * k' / n))
      (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))) = 0 := by
  have h := aeval_minpoly_rat_two_mul_cos_eq_zero hn hkn hk'n
  rw [← map_minpoly_int_two_mul_cos k n] at h
  change aeval _ ((minpoly ℤ _).map (algebraMap ℤ ℚ)) = 0 at h
  rwa [aeval_map_algebraMap] at h

/-- For `n ≠ 0` and coprime `k, k'` to `n`, `2 * Real.cos (2 * Real.pi * k / n)` and
`2 * Real.cos (2 * Real.pi * k' / n)` have the same minimal polynomial over `ℚ`. -/
theorem minpoly_rat_two_mul_cos_eq_of_coprime {k k' n : ℕ} (hn : n ≠ 0)
    (hkn : Nat.Coprime k n) (hk'n : Nat.Coprime k' n) :
    minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n)) =
      minpoly ℚ (2 * Real.cos (2 * Real.pi * k' / n)) := by
  have hint : IsIntegral ℚ (2 * Real.cos (2 * Real.pi * k / n)) :=
    (isIntegral_two_mul_cos_two_pi_div k n).tower_top
  exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint)
    (aeval_minpoly_rat_two_mul_cos_eq_zero hn hkn hk'n) (minpoly.monic hint)

/-- For `n ≠ 0` and coprime `k, k'` to `n`, `2 * Real.cos (2 * Real.pi * k / n)` and
`2 * Real.cos (2 * Real.pi * k' / n)` have the same minimal polynomial over `ℤ`. -/
theorem minpoly_int_two_mul_cos_eq_of_coprime {k k' n : ℕ} (hn : n ≠ 0)
    (hkn : Nat.Coprime k n) (hk'n : Nat.Coprime k' n) :
    minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n)) =
      minpoly ℤ (2 * Real.cos (2 * Real.pi * k' / n)) := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_minpoly_int_two_mul_cos, map_minpoly_int_two_mul_cos]
  exact minpoly_rat_two_mul_cos_eq_of_coprime hn hkn hk'n

/-- **Watkins–Zeitlin Theorem (1993), real linear factorization**: for `3 ≤ n` and
`Nat.Coprime k n`, `(minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℚ ℝ)` splits
into the product of distinct linear factors over `Real.coprimeHalfFinset n`. -/
theorem map_minpoly_rat_two_mul_cos_eq_prod_linear {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℚ ℝ) =
      ∏ k' ∈ coprimeHalfFinset n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * k' / n))) := by
  have hn0 : n ≠ 0 := by omega
  let P : ℝ[X] := ∏ k' ∈ coprimeHalfFinset n,
    (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * k' / n)))
  let Q : ℝ[X] := (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℚ ℝ)
  change Q = P
  have hint : IsIntegral ℚ (2 * Real.cos (2 * Real.pi * k / n)) :=
    (isIntegral_two_mul_cos_two_pi_div k n).tower_top
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_monic : Q.Monic := (minpoly.monic hint).map (algebraMap ℚ ℝ)
  have hP_deg : P.natDegree = n.totient / 2 := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp [card_coprimeHalfFinset_eq_totient_div_two hn]
  have hQ_deg : Q.natDegree = n.totient / 2 := by
    rw [(minpoly.monic hint).natDegree_map, natDegree_minpoly_rat_two_mul_cos hn hkn]
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      have hne : 2 * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ)) ≠
          2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) :=
        fun h ↦ hij (injOn_two_mul_cos_coprimeHalfFinset n hi hj h)
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hne).isUnit
    · intro k' hk'
      rw [mem_coprimeHalfFinset] at hk'
      refine dvd_iff_isRoot.mpr ?_
      rw [IsRoot, eval_map_algebraMap]
      exact aeval_minpoly_rat_two_mul_cos_eq_zero hn0 hkn hk'.2.2
  exact eq_of_monic_of_dvd_of_natDegree_le hP_monic hQ_monic hdvd (by rw [hQ_deg, hP_deg])

/-- **Watkins–Zeitlin Theorem (1993), complex linear factorization**: for `3 ≤ n` and
`Nat.Coprime k n`, `(minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℚ ℂ)` splits
into linear factors over `Real.coprimeHalfFinset n`. -/
theorem map_minpoly_rat_two_mul_cos_complex_eq_prod_linear {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℚ ℂ) =
      ∏ k' ∈ coprimeHalfFinset n,
        (Polynomial.X - Polynomial.C ((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ)) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (map_minpoly_rat_two_mul_cos_eq_prod_linear hn hkn)
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ ℝ ℂ] at h
  simpa [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h

/-- **Watkins–Zeitlin Theorem (1993), integer minimal polynomial real factorization**: for
`3 ≤ n` and `Nat.Coprime k n`,
`(minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℤ ℝ)` splits into linear
factors over `Real.coprimeHalfFinset n`. -/
theorem map_minpoly_int_two_mul_cos_eq_prod_linear {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℤ ℝ) =
      ∏ k' ∈ coprimeHalfFinset n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * k' / n))) := by
  have h := map_minpoly_rat_two_mul_cos_eq_prod_linear hn hkn
  rwa [← map_minpoly_int_two_mul_cos k n, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ] at h

/-- **Watkins–Zeitlin Theorem (1993), integer minimal polynomial complex factorization**: for
`3 ≤ n` and `Nat.Coprime k n`,
`(minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℤ ℂ)` splits into linear
factors over `Real.coprimeHalfFinset n`. -/
theorem map_minpoly_int_two_mul_cos_complex_eq_prod_linear {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) :
    (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).map (algebraMap ℤ ℂ) =
      ∏ k' ∈ coprimeHalfFinset n,
        (Polynomial.X - Polynomial.C ((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ)) := by
  have h := map_minpoly_rat_two_mul_cos_complex_eq_prod_linear hn hkn
  rwa [← map_minpoly_int_two_mul_cos k n, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
    Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at h

/-- **Watkins–Zeitlin Theorem (1993), real root set**: for `3 ≤ n` and `Nat.Coprime k n`, the real
roots of `minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))` are precisely the values
`2 * Real.cos (2 * Real.pi * k' / n)` for `1 ≤ k'`, `2 * k' < n`, and `Nat.Coprime k' n`. -/
theorem mem_rootSet_minpoly_rat_two_mul_cos_iff {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) {x : ℝ} :
    x ∈ (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).rootSet ℝ ↔
      ∃ k' : ℕ, 1 ≤ k' ∧ 2 * k' < n ∧ Nat.Coprime k' n ∧
        x = 2 * Real.cos (2 * Real.pi * k' / n) := by
  have hint : IsIntegral ℚ (2 * Real.cos (2 * Real.pi * k / n)) :=
    (isIntegral_two_mul_cos_two_pi_div k n).tower_top
  rw [(minpoly.monic hint).mem_rootSet, aeval_def, eval₂_eq_eval_map,
    map_minpoly_rat_two_mul_cos_eq_prod_linear hn hkn, eval_prod, Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, mem_coprimeHalfFinset, and_assoc]

/-- **Watkins–Zeitlin Theorem (1993), complex root set**: for `3 ≤ n` and `Nat.Coprime k n`, the
complex roots of `minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))` are precisely the real values
`((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ)` for `1 ≤ k'`, `2 * k' < n`, and
`Nat.Coprime k' n`. -/
theorem mem_rootSet_minpoly_rat_two_mul_cos_complex_iff {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) {z : ℂ} :
    z ∈ (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).rootSet ℂ ↔
      ∃ k' : ℕ, 1 ≤ k' ∧ 2 * k' < n ∧ Nat.Coprime k' n ∧
        z = ((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ) := by
  have hint : IsIntegral ℚ (2 * Real.cos (2 * Real.pi * k / n)) :=
    (isIntegral_two_mul_cos_two_pi_div k n).tower_top
  rw [(minpoly.monic hint).mem_rootSet, aeval_def, eval₂_eq_eval_map,
    map_minpoly_rat_two_mul_cos_complex_eq_prod_linear hn hkn, eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, mem_coprimeHalfFinset, and_assoc]

/-- **Watkins–Zeitlin Theorem (1993), integer minimal polynomial real root set**: for `3 ≤ n` and
`Nat.Coprime k n`, the real roots of `minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))` are
precisely `2 * Real.cos (2 * Real.pi * k' / n)` for `1 ≤ k'`, `2 * k' < n`, and
`Nat.Coprime k' n`. -/
theorem mem_rootSet_minpoly_int_two_mul_cos_iff {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) {x : ℝ} :
    x ∈ (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).rootSet ℝ ↔
      ∃ k' : ℕ, 1 ≤ k' ∧ 2 * k' < n ∧ Nat.Coprime k' n ∧
        x = 2 * Real.cos (2 * Real.pi * k' / n) := by
  rw [← mem_rootSet_minpoly_rat_two_mul_cos_iff hn hkn, ← map_minpoly_int_two_mul_cos k n,
    show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, rootSet_map]

/-- **Watkins–Zeitlin Theorem (1993), integer minimal polynomial complex root set**: for `3 ≤ n`
and `Nat.Coprime k n`, the complex roots of `minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))` are
precisely `((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ)` for `1 ≤ k'`, `2 * k' < n`, and
`Nat.Coprime k' n`. -/
theorem mem_rootSet_minpoly_int_two_mul_cos_complex_iff {k n : ℕ} (hn : 3 ≤ n)
    (hkn : Nat.Coprime k n) {z : ℂ} :
    z ∈ (minpoly ℤ (2 * Real.cos (2 * Real.pi * k / n))).rootSet ℂ ↔
      ∃ k' : ℕ, 1 ≤ k' ∧ 2 * k' < n ∧ Nat.Coprime k' n ∧
        z = ((2 * Real.cos (2 * Real.pi * k' / n) : ℝ) : ℂ) := by
  rw [← mem_rootSet_minpoly_rat_two_mul_cos_complex_iff hn hkn, ← map_minpoly_int_two_mul_cos k n,
    show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, rootSet_map]

/-- For every `k, n : ℕ`, the rational minimal polynomial
`minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))` is separable. -/
theorem separable_minpoly_rat_two_mul_cos (k n : ℕ) :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * k / n))).Separable :=
  (minpoly.irreducible (isIntegral_two_mul_cos_two_pi_div k n).tower_top).separable

end WatkinsZeitlinTheorem

section ConcreteWitnesses

private lemma minpoly_int_eq_of_rat_minpoly {x : ℝ} {p : ℤ[X]} (hx : IsIntegral ℤ x)
    (hp_rat : minpoly ℚ x = p.map (Int.castRingHom ℚ)) :
    minpoly ℤ x = p := by
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  rw [hp_rat] at hmap
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap.symm

private lemma two_mul_cos_two_pi_div_three_eq :
    2 * Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℕ)) = -1 := by
  have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
    norm_num
    ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Concrete witness (`n = 3, k = 1`): `minpoly ℚ (2 * Real.cos (2 * Real.pi * 1 / 3)) = X + 1`. -/
theorem minpoly_rat_two_mul_cos_two_pi_div_three :
    minpoly ℚ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℕ))) = Polynomial.X + 1 := by
  rw [two_mul_cos_two_pi_div_three_eq, show (-1 : ℝ) = algebraMap ℚ ℝ (-1) by simp,
    minpoly.eq_X_sub_C]
  simp [sub_eq_add_neg]

/-- Concrete witness (`n = 3, k = 1`): `minpoly ℤ (2 * Real.cos (2 * Real.pi * 1 / 3)) = X + 1`. -/
theorem minpoly_int_two_mul_cos_two_pi_div_three :
    minpoly ℤ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (3 : ℕ))) = Polynomial.X + 1 :=
  minpoly_int_eq_of_rat_minpoly (isIntegral_two_mul_cos_two_pi_div 1 3)
    (by simpa using minpoly_rat_two_mul_cos_two_pi_div_three)

private lemma two_mul_cos_two_pi_div_six_eq :
    2 * Real.cos (2 * Real.pi * (1 : ℕ) / (6 : ℕ)) = 1 := by
  have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 := by
    norm_num
    ring
  rw [harg, Real.cos_pi_div_three]
  norm_num

/-- Concrete witness (`n = 6, k = 1`): `minpoly ℚ (2 * Real.cos (2 * Real.pi * 1 / 6)) = X - 1`. -/
theorem minpoly_rat_two_mul_cos_two_pi_div_six :
    minpoly ℚ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (6 : ℕ))) = Polynomial.X - 1 := by
  rw [two_mul_cos_two_pi_div_six_eq, show (1 : ℝ) = algebraMap ℚ ℝ 1 by simp,
    minpoly.eq_X_sub_C]
  simp

/-- Concrete witness (`n = 6, k = 1`): `minpoly ℤ (2 * Real.cos (2 * Real.pi * 1 / 6)) = X - 1`. -/
theorem minpoly_int_two_mul_cos_two_pi_div_six :
    minpoly ℤ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (6 : ℕ))) = Polynomial.X - 1 :=
  minpoly_int_eq_of_rat_minpoly (isIntegral_two_mul_cos_two_pi_div 1 6)
    (by simpa using minpoly_rat_two_mul_cos_two_pi_div_six)

/-- Concrete degree-`2` witness (`n = 5, k = 1`):
`(minpoly ℚ (2 * Real.cos (2 * Real.pi * 1 / 5))).natDegree = 2`. -/
theorem natDegree_minpoly_rat_two_mul_cos_two_pi_div_five :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ)))).natDegree = 2 := by
  rw [natDegree_minpoly_rat_two_mul_cos (by decide) (by decide),
    Nat.totient_prime (by decide)]

/-- Concrete quadratic minimal polynomial witness (`n = 5, k = 1`):
`minpoly ℤ (2 * Real.cos (2 * Real.pi * 1 / 5)) = X ^ 2 + X - 1`. -/
theorem minpoly_int_two_mul_cos_two_pi_div_five :
    minpoly ℤ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ))) =
      Polynomial.X ^ 2 + Polynomial.X - 1 := by
  let P : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X - 1
  change minpoly ℤ _ = P
  have hP_monic : P.Monic := by
    have hdeg : (Polynomial.X - 1 : ℤ[X]).degree < (Polynomial.X ^ 2 : ℤ[X]).degree := by
      have h1 : (1 : ℤ[X]).degree ≤ 1 := degree_one_le.trans (by decide)
      calc (Polynomial.X - 1 : ℤ[X]).degree
          ≤ max (Polynomial.X : ℤ[X]).degree (1 : ℤ[X]).degree := degree_sub_le _ _
        _ ≤ 1 := max_le (by simp) h1
        _ < 2 := by decide
        _ = (Polynomial.X ^ 2 : ℤ[X]).degree := by simp
    simpa [P, add_sub_assoc] using (monic_X_pow 2).add_of_left hdeg
  have hP_deg : P.natDegree = 2 := by
    have hlt : (Polynomial.X - 1 : ℤ[X]).natDegree < (Polynomial.X ^ 2 : ℤ[X]).natDegree := by
      calc (Polynomial.X - 1 : ℤ[X]).natDegree
          ≤ max (Polynomial.X : ℤ[X]).natDegree (1 : ℤ[X]).natDegree := natDegree_sub_le _ _
        _ ≤ 1 := max_le (by simp) (by simp)
        _ < 2 := by decide
        _ = (Polynomial.X ^ 2 : ℤ[X]).natDegree := by simp
    simpa [P, add_sub_assoc] using natDegree_add_eq_left_of_natDegree_lt hlt
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (5 : ℕ))) 5 :=
    isPrimitiveRoot_exp_two_pi_mul_I_div (by decide) (by decide)
  have hζ_ne : Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (5 : ℕ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hζ_ne1 : Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (5 : ℕ)) ≠ 1 :=
    hζ.ne_one (by decide)
  have hcyc : ∑ i ∈ Finset.range 5,
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (5 : ℕ)) ^ i = 0 := by
    have hgeom := geom_sum_mul
      (Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (5 : ℕ))) 5
    rw [hζ.pow_eq_one, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have haeval_C : aeval ((2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ)) : ℝ) : ℂ) P = 0 := by
    simp only [P, map_sub, map_add, map_pow, aeval_X, map_one]
    rw [two_mul_cos_two_pi_div_eq_sub_add_inv (by decide)]
    set ζ := Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (5 : ℕ))
    have hsum5 : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
      simpa [Finset.sum_range_succ, pow_zero, pow_one, add_assoc] using hcyc
    have hmul : ζ ^ 2 * ((ζ + ζ⁻¹) ^ 2 + (ζ + ζ⁻¹) - 1) =
        1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 := by
      field_simp [hζ_ne]
      ring
    rw [hsum5] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hζ_ne)
  have haeval : aeval (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ))) P = 0 := by
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (aeval _ P) = algebraMap ℝ ℂ 0
    rw [← aeval_algebraMap_apply, map_zero]
    exact haeval_C
  have hdvd : minpoly ℤ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ))) ∣ P :=
    minpoly.isIntegrallyClosed_dvd (isIntegral_two_mul_cos_two_pi_div 1 5) haeval
  have hdeg_le : P.natDegree ≤
      (minpoly ℤ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ)))).natDegree := by
    rw [hP_deg, natDegree_minpoly_int_two_mul_cos (by decide) (by decide),
      Nat.totient_prime (by decide)]
  exact (eq_of_monic_of_dvd_of_natDegree_le (monic_minpoly_int_two_mul_cos 1 5) hP_monic hdvd
    hdeg_le).symm

/-- Concrete root-set witness (`n = 5`): `minpoly ℚ (2 * Real.cos (2 * Real.pi * 1 / 5))` has two
distinct real roots `2 * Real.cos (2 * Real.pi * 1 / 5)` and
`2 * Real.cos (2 * Real.pi * 2 / 5)`. -/
theorem roots_minpoly_rat_two_mul_cos_two_pi_div_five :
    2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ)) ∈
        (minpoly ℚ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ)))).rootSet ℝ ∧
      2 * Real.cos (2 * Real.pi * (2 : ℕ) / (5 : ℕ)) ∈
        (minpoly ℚ (2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ)))).rootSet ℝ ∧
      2 * Real.cos (2 * Real.pi * (1 : ℕ) / (5 : ℕ)) ≠
        2 * Real.cos (2 * Real.pi * (2 : ℕ) / (5 : ℕ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_rootSet_minpoly_rat_two_mul_cos_iff (by decide) (by decide)]
    exact ⟨1, by decide, by decide, by decide, rfl⟩
  · rw [mem_rootSet_minpoly_rat_two_mul_cos_iff (by decide) (by decide)]
    exact ⟨2, by decide, by decide, by decide, rfl⟩
  · intro heq
    have h1 : (1 : ℕ) ∈ coprimeHalfFinset 5 := mem_coprimeHalfFinset.mpr ⟨by decide, by decide,
      by decide⟩
    have h2 : (2 : ℕ) ∈ coprimeHalfFinset 5 := mem_coprimeHalfFinset.mpr ⟨by decide, by decide,
      by decide⟩
    have h12 : (1 : ℕ) = 2 := injOn_two_mul_cos_coprimeHalfFinset 5 h1 h2 heq
    omega

/-- Non-coprime sharpness witness (`n = 8, k = 2`): `2` and `8` are not coprime. -/
theorem not_coprime_two_eight : ¬ Nat.Coprime 2 8 := by decide

private lemma two_mul_cos_two_pi_mul_two_div_eight_eq :
    2 * Real.cos (2 * Real.pi * (2 : ℕ) / (8 : ℕ)) = 0 := by
  have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = Real.pi / 2 := by
    norm_num
    ring
  rw [harg, Real.cos_pi_div_two, mul_zero]

/-- Non-coprime sharpness witness (`n = 8, k = 2`):
`minpoly ℚ (2 * Real.cos (2 * Real.pi * 2 / 8)) = Polynomial.X`. -/
theorem minpoly_rat_two_mul_cos_two_pi_mul_two_div_eight :
    minpoly ℚ (2 * Real.cos (2 * Real.pi * (2 : ℕ) / (8 : ℕ))) = Polynomial.X := by
  rw [two_mul_cos_two_pi_mul_two_div_eight_eq, show (0 : ℝ) = algebraMap ℚ ℝ 0 by simp,
    minpoly.eq_X_sub_C]
  simp

/-- Non-coprime sharpness witness (`n = 8, k = 2`):
`minpoly ℤ (2 * Real.cos (2 * Real.pi * 2 / 8)) = Polynomial.X`. -/
theorem minpoly_int_two_mul_cos_two_pi_mul_two_div_eight :
    minpoly ℤ (2 * Real.cos (2 * Real.pi * (2 : ℕ) / (8 : ℕ))) = Polynomial.X :=
  minpoly_int_eq_of_rat_minpoly (isIntegral_two_mul_cos_two_pi_div 2 8)
    (by simpa using minpoly_rat_two_mul_cos_two_pi_mul_two_div_eight)

/-- Non-coprime sharpness witness (`n = 8, k = 2`): failing `Nat.Coprime 2 8`, the degree of
`minpoly ℚ (2 * Real.cos (2 * Real.pi * 2 / 8))` is `1`, strictly less than `8.totient / 2 = 2`. -/
theorem natDegree_minpoly_rat_two_mul_cos_two_pi_mul_two_div_eight_ne :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi * (2 : ℕ) / (8 : ℕ)))).natDegree = 1 ∧
      (8 : ℕ).totient / 2 = 2 ∧
      (minpoly ℚ (2 * Real.cos (2 * Real.pi * (2 : ℕ) / (8 : ℕ)))).natDegree ≠
        (8 : ℕ).totient / 2 := by
  rw [minpoly_rat_two_mul_cos_two_pi_mul_two_div_eight, natDegree_X]
  have htot : (8 : ℕ).totient = 4 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.totient_prime_pow (by decide) (by decide)]
    decide
  rw [htot]
  omega

end ConcreteWitnesses

end Real
