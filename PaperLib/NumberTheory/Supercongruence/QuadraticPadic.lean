module

public import PaperLib.Algebra.QuadraticAlgebra.FiniteField
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Quadratic

import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Unramified $p$-adic Quadratic Orders, Rational Congruences, and Local-Field Bridges

Foundational arithmetic, valuation, topological, and modular congruence infrastructure for quadratic
algebras over $\mathbb{Q}$, $\mathbb{Z}$, $\mathbb{Z}/M\mathbb{Z}$, $\mathbb{Q}_p$, and
$\mathbb{Z}_p$:

1. **Inert primes and unramified $p$-adic quadratic fields/orders**: when
   `legendreSym p (discr a b) = -1` (e.g. $a = -1, b = 0$ and $p \equiv 3 \pmod 4$),
   `QuadraticAlgebra (ZMod p) a b` is a finite field (`z ^ p = star z`),
   `QuadraticAlgebra ℚ_[p] a b` is an unramified local field over `ℚ_[p]` with
   `𝒪[QuadraticAlgebra ℚ_[p] a b] ≃ₐ[ℤ_[p]] QuadraticAlgebra ℤ_[p] a b`, units in
   `QuadraticAlgebra ℤ_[p] a b` are detected modulo $p$, $p^r$-divisibility is coordinatewise,
   and `IsDiscreteValuationRing.addVal` is the coordinatewise minimum valuation.
2. **Complete ultrametric topological ring on `QuadraticAlgebra ℤ_[p] a b`**: induced via
   `QuadraticAlgebra.equivProd` (`CompleteSpace`, `T2Space`, `IsTopologicalRing`,
   `IsUltrametricDist`, `cauchySeq_of_pow_p_dvd_sub`, `exists_tendsto_of_pow_p_dvd_sub`).
3. **Rational $M$-integrality and modular congruence on `QuadraticAlgebra ℚ a b`**:
   `QuadraticAlgebra.IsModIntegral`, `QuadraticAlgebra.QModEq`, `QuadraticAlgebra.zmodOf`,
   `QuadraticAlgebra.toPadic`, `QuadraticAlgebra.padicLift`, `QuadraticAlgebra.gaussianIntEquiv`,
   and `QuadraticAlgebra.toComplex`.
4. **General 3rd-order symmetric product expansion**: `Finset.exists_prod_one_add_pow_mul_sub_eq`.
5. **Non-vacuity and sharpness witnesses**: inertness at $p = 7$, non-inertness at $p = 5$ for
   $a = -1, b = 0$, and `QuadraticAlgebra.IsModIntegral` witnesses over `QuadraticAlgebra ℚ (-1) 0`.

## Main declarations

* `QuadraticAlgebra.isField_zmod_of_legendreSym_eq_neg_one`,
  `QuadraticAlgebra.pow_prime_eq_star_zmod_of_isField`,
  `QuadraticAlgebra.pow_prime_eq_star_zmod`, `QuadraticAlgebra.not_isSquare_discr_padic`,
  `QuadraticAlgebra.isField_padic_of_legendreSym_eq_neg_one`,
  `QuadraticAlgebra.isUnramified_padic_of_isField`,
  `QuadraticAlgebra.isUnramified_padic_of_legendreSym_eq_neg_one`,
  `QuadraticAlgebra.padicIntegerRingEquiv`, `QuadraticAlgebra.isUnit_padicInt_iff`,
  `QuadraticAlgebra.pow_p_dvd_padicInt_iff`, `QuadraticAlgebra.addVal_padicInt`,
  `QuadraticAlgebra.addVal_intCast_mk_eq_min`,
  `QuadraticAlgebra.padicInt_eq_pow_p_mul_unit_of_intCast`
* `QuadraticAlgebra.instMetricSpacePadicInt`, `QuadraticAlgebra.dist_padicInt_def`,
  `QuadraticAlgebra.instCompleteSpacePadicInt`, `QuadraticAlgebra.instIsTopologicalRingPadicInt`,
  `QuadraticAlgebra.cauchySeq_of_pow_p_dvd_sub`, `QuadraticAlgebra.exists_tendsto_of_pow_p_dvd_sub`
* `QuadraticAlgebra.IsModIntegral`, `QuadraticAlgebra.QModEq`, `QuadraticAlgebra.zmodOf`,
  `QuadraticAlgebra.qModEq_iff_zmodOf_eq`, `QuadraticAlgebra.toPadic`,
  `QuadraticAlgebra.padicLift`, `QuadraticAlgebra.mem_range_mapRingHom_padicInt_iff`,
  `QuadraticAlgebra.qModEq_prime_pow_iff_dvd_padicLift`, `QuadraticAlgebra.gaussianIntEquiv`,
  `QuadraticAlgebra.toComplex`, `GaussianInt.toComplex_gaussianIntEquiv`
* `Finset.exists_prod_one_add_pow_mul_sub_eq`, `QuadraticAlgebra.inert_seven_neg_one_zero_witness`,
  `QuadraticAlgebra.not_inert_five_neg_one_zero_witness`,
  `QuadraticAlgebra.exists_isModIntegral_and_not_isModIntegral`

## References

* Kevin Calderon, *Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian
  Binomial Coefficients*, arXiv:2608.00347 (2026) (source licensed under CC BY 4.0).
-/

public section

open ValuativeRel IsLocalRing Filter Topology

namespace QuadraticAlgebra

/-! ### 1. Inert Primes, Finite-Field Frobenius, and Unramified $p$-adic Quadratic Orders -/

section InertFields

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `legendreSym p d = -1`, then `p ≠ 2`. -/
theorem ne_two_of_legendreSym_eq_neg_one {d : ℤ} (hleg : legendreSym p d = -1) : p ≠ 2 := by
  rintro rfl
  have hsq : ∀ x : ZMod 2, IsSquare x := fun x ↦ by fin_cases x <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  exact (legendreSym.eq_neg_one_iff 2).mp hleg (hsq (d : ZMod 2))

/-- If `legendreSym p d = -1`, then `(p : ℤ) ∣ d` does not hold. -/
theorem not_dvd_of_legendreSym_eq_neg_one {d : ℤ} (hleg : legendreSym p d = -1) :
    ¬ (p : ℤ) ∣ d := fun hd ↦ (legendreSym.eq_neg_one_iff p).mp hleg
  (by rw [(ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hd]; exact ⟨0, by simp⟩)

/-- For a prime $p \equiv 3 \pmod 4$, `legendreSym p (discr (-1 : ℤ) 0) = -1`. -/
theorem legendreSym_neg_four_of_mod_four_eq_three (hp4 : p % 4 = 3) :
    legendreSym p (discr (-1 : ℤ) 0) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h2z : ((2 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ by
    have hle : p ≤ 2 := by
      exact_mod_cast Int.le_of_dvd (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
    have := hp.out.two_le; omega
  rw [discr_def, show (0 : ℤ) ^ 2 + 4 * (-1) = (-1) * 2 ^ 2 by norm_num,
    legendreSym.mul, legendreSym.at_neg_one hp2, legendreSym.sq_one' p h2z, mul_one]
  exact ZMod.χ₄_nat_three_mod_four hp4

/-- If `legendreSym p (discr a b) = -1`, then `QuadraticAlgebra (ZMod p) a b` is a field. -/
theorem isField_zmod_of_legendreSym_eq_neg_one {a b : ℤ}
    (hleg : legendreSym p (discr a b) = -1) : IsField (QuadraticAlgebra (ZMod p) a b) := by
  have hp2 : p ≠ 2 := ne_two_of_legendreSym_eq_neg_one hleg
  have : NeZero (2 : ZMod p) := ⟨fun h0 ↦ by
    have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.out.two_le; omega⟩
  rw [isField_iff_not_isSquare_discr, discr_intCast]; exact (legendreSym.eq_neg_one_iff p).mp hleg

/-- Specialization: when $p \equiv 3 \pmod 4$, `QuadraticAlgebra (ZMod p) (-1) 0` is a field. -/
theorem isField_zmod_neg_one_zero_of_mod_four_eq_three (hp4 : p % 4 = 3) :
    IsField (QuadraticAlgebra (ZMod p) (-1) 0) := by
  rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by push_cast; rfl,
    show (0 : ZMod p) = ((0 : ℤ) : ZMod p) by push_cast; rfl]
  exact isField_zmod_of_legendreSym_eq_neg_one (legendreSym_neg_four_of_mod_four_eq_three hp4)

/-- Canonical `Field` instance on `QuadraticAlgebra (ZMod p) a b` via `IsField.toField`. -/
@[expose, instance_reducible] noncomputable def fieldZModOfIsField {a b : ZMod p}
    (hf : IsField (QuadraticAlgebra (ZMod p) a b)) : Field (QuadraticAlgebra (ZMod p) a b) :=
  hf.toField

/-- Canonical `Field` instance on `QuadraticAlgebra (ZMod p) a b` when
`legendreSym p (discr a b) = -1`. -/
@[expose, instance_reducible] noncomputable def fieldZModOfLegendreSym {a b : ℤ}
    (hleg : legendreSym p (discr a b) = -1) : Field (QuadraticAlgebra (ZMod p) a b) :=
  fieldZModOfIsField (isField_zmod_of_legendreSym_eq_neg_one hleg)

/-- Frobenius identity on any finite quadratic field `QuadraticAlgebra (ZMod p) a b`. -/
theorem pow_prime_eq_star_zmod_of_isField {a b : ZMod p}
    (hf : IsField (QuadraticAlgebra (ZMod p) a b)) (z : QuadraticAlgebra (ZMod p) a b) :
    z ^ p = star z := by simpa [Nat.card_zmod] using pow_card_eq_star_of_isField hf z

/-- Frobenius identity in `QuadraticAlgebra (ZMod p) a b` under `legendreSym p (discr a b) = -1`.
-/
theorem pow_prime_eq_star_zmod {a b : ℤ} (hleg : legendreSym p (discr a b) = -1)
    (z : QuadraticAlgebra (ZMod p) a b) : z ^ p = star z :=
  pow_prime_eq_star_zmod_of_isField (isField_zmod_of_legendreSym_eq_neg_one hleg) z

/-- If `legendreSym p (discr a b) = -1`, `discr (a : ℚ_[p]) (b : ℚ_[p])` is not a square. -/
theorem not_isSquare_discr_padic {a b : ℤ} (hleg : legendreSym p (discr a b) = -1) :
    ¬ IsSquare (discr (a : ℚ_[p]) (b : ℚ_[p])) := by
  rw [discr_intCast]
  refine Padic.not_isSquare_intCast_of_not_isSquare_zmod (k := 1) ?_
  rw [pow_one]; exact (legendreSym.eq_neg_one_iff p).mp hleg

/-- If `legendreSym p (discr a b) = -1`, then `QuadraticAlgebra ℚ_[p] a b` is a field. -/
theorem isField_padic_of_legendreSym_eq_neg_one {a b : ℤ}
    (hleg : legendreSym p (discr a b) = -1) : IsField (QuadraticAlgebra ℚ_[p] a b) :=
  isField_iff_not_isSquare_discr.mpr (not_isSquare_discr_padic hleg)

/-- Specialization: when $p \equiv 3 \pmod 4$, `QuadraticAlgebra ℚ_[p] (-1) 0` is a field. -/
theorem isField_padic_neg_one_zero_of_mod_four_eq_three (hp4 : p % 4 = 3) :
    IsField (QuadraticAlgebra ℚ_[p] (-1) 0) := by
  rw [show (-1 : ℚ_[p]) = ((-1 : ℤ) : ℚ_[p]) by push_cast; rfl,
    show (0 : ℚ_[p]) = ((0 : ℤ) : ℚ_[p]) by push_cast; rfl]
  exact isField_padic_of_legendreSym_eq_neg_one (legendreSym_neg_four_of_mod_four_eq_three hp4)

end InertFields

section LocalFieldBridge

/-- Canonical `Field` instance on `QuadraticAlgebra ℚ_[p] a b` extracted via `IsField.toField`. -/
@[expose, instance_reducible] noncomputable def padicFieldOfIsField (p : ℕ) [Fact p.Prime]
    {a b : ℚ_[p]} (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    Field (QuadraticAlgebra ℚ_[p] a b) := hf.toField

/-- Canonical `ValuativeRel` on `QuadraticAlgebra ℚ_[p] a b` extending `ℚ_[p]`. -/
@[expose, instance_reducible] noncomputable def padicValuativeRel (p : ℕ) [Fact p.Prime]
    {a b : ℚ_[p]} (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    ValuativeRel (QuadraticAlgebra ℚ_[p] a b) :=
  let _ := padicFieldOfIsField p hf
  TauCeti.algebraicExtensionValuativeRel ℚ_[p] (QuadraticAlgebra ℚ_[p] a b)

/-- Canonical `TopologicalSpace` on `QuadraticAlgebra ℚ_[p] a b` from the spectral norm. -/
@[expose, instance_reducible] noncomputable def padicTopologicalSpace (p : ℕ) [Fact p.Prime]
    {a b : ℚ_[p]} (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    TopologicalSpace (QuadraticAlgebra ℚ_[p] a b) :=
  let _ := padicFieldOfIsField p hf
  TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] (QuadraticAlgebra ℚ_[p] a b)

/-- The spectral-norm `ValuativeRel` on `QuadraticAlgebra ℚ_[p] a b` extends that of `ℚ_[p]`. -/
theorem padicValuativeExtension (p : ℕ) [Fact p.Prime] {a b : ℚ_[p]}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    ValuativeExtension ℚ_[p] (QuadraticAlgebra ℚ_[p] a b) := by
  intro _ _; exact TauCeti.algebraicExtension_valuativeExtension ℚ_[p] _

/-- `QuadraticAlgebra ℚ_[p] a b` with its spectral-norm structures is a nonarchimedean local
field. -/
theorem padicIsNonarchimedeanLocalField (p : ℕ) [Fact p.Prime] {a b : ℚ_[p]}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf
    IsNonarchimedeanLocalField (QuadraticAlgebra ℚ_[p] a b) := by
  intro _ _ _; exact TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] _

/-- The `ℤ_[p]`-algebra structure on `𝒪[QuadraticAlgebra ℚ_[p] a b]` via `Padic.integerRingEquiv`.
-/
@[expose, instance_reducible] noncomputable def padicIntegerRingAlgebra (p : ℕ) [Fact p.Prime]
    {a b : ℚ_[p]} (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf; Algebra ℤ_[p] 𝒪[QuadraticAlgebra ℚ_[p] a b] :=
  let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
  let _ := padicValuativeExtension p hf
  ((algebraMap 𝒪[ℚ_[p]] 𝒪[QuadraticAlgebra ℚ_[p] a b]).comp
    (Padic.integerRingEquiv p).symm.toRingHom).toAlgebra

private theorem omega_mem_integerRing_padic (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf
    (ω : QuadraticAlgebra ℚ_[p] a b) ∈ 𝒪[QuadraticAlgebra ℚ_[p] a b] := by
  intro _ _ _
  have hint : IsIntegral 𝒪[ℚ_[p]] (ω : QuadraticAlgebra ℚ_[p] a b) := by
    refine ⟨Polynomial.X ^ 2 - (Polynomial.C (b : 𝒪[ℚ_[p]]) * Polynomial.X +
      Polynomial.C (a : 𝒪[ℚ_[p]])), Polynomial.monic_X_pow_sub ?_, ?_⟩
    · exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
        ((Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num))
        (Polynomial.degree_C_le.trans_lt (by norm_num)))
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have hmap (n : ℤ) : algebraMap 𝒪[ℚ_[p]] (QuadraticAlgebra ℚ_[p] a b) (n : 𝒪[ℚ_[p]]) =
        algebraMap ℚ_[p] (QuadraticAlgebra ℚ_[p] a b) (n : ℚ_[p]) := by
      rw [IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p], map_intCast, map_intCast]
    rw [hmap b, hmap a, sq, omega_mul_omega_eq_algebraMap, add_comm, sub_self]
  exact (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation ℚ_[p])) _).mp hint

private theorem isUnit_discrim_omega_padic (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf
    IsUnit (Algebra.trace 𝒪[ℚ_[p]] 𝒪[QuadraticAlgebra ℚ_[p] a b]
        ⟨ω, omega_mem_integerRing_padic p hf⟩ ^ 2 -
      4 * Algebra.norm 𝒪[ℚ_[p]] (S := 𝒪[QuadraticAlgebra ℚ_[p] a b])
        ⟨ω, omega_mem_integerRing_padic p hf⟩) := by
  intro _ _ _ _ _
  let ω₀ : 𝒪[QuadraticAlgebra ℚ_[p] a b] := ⟨ω, omega_mem_integerRing_padic p hf⟩
  have htr : Algebra.trace 𝒪[ℚ_[p]] 𝒪[QuadraticAlgebra ℚ_[p] a b] ω₀ = (b : 𝒪[ℚ_[p]]) :=
    Subtype.ext <| by
      rw [TauCeti.coe_trace_integerRing]
      change Algebra.trace ℚ_[p] (QuadraticAlgebra ℚ_[p] a b) ω = (b : ℚ_[p])
      rw [Algebra.trace_quadraticAlgebra_apply, trace_omega]
  have hnm : Algebra.norm 𝒪[ℚ_[p]] (S := 𝒪[QuadraticAlgebra ℚ_[p] a b]) ω₀ = -(a : 𝒪[ℚ_[p]]) :=
    Subtype.ext <| by
      rw [TauCeti.coe_norm_integerRing]
      change Algebra.norm ℚ_[p] (ω : QuadraticAlgebra ℚ_[p] a b) = -(a : ℚ_[p])
      rw [Algebra.norm_quadraticAlgebra_apply]; simp [norm_def]
  have hdisc : Algebra.trace 𝒪[ℚ_[p]] 𝒪[QuadraticAlgebra ℚ_[p] a b] ω₀ ^ 2 -
      4 * Algebra.norm 𝒪[ℚ_[p]] (S := 𝒪[QuadraticAlgebra ℚ_[p] a b]) ω₀ =
      ((discr a b : ℤ) : 𝒪[ℚ_[p]]) := by rw [htr, hnm, discr_def]; push_cast; ring
  change IsUnit (Algebra.trace 𝒪[ℚ_[p]] 𝒪[QuadraticAlgebra ℚ_[p] a b] ω₀ ^ 2 -
    4 * Algebra.norm 𝒪[ℚ_[p]] (S := 𝒪[QuadraticAlgebra ℚ_[p] a b]) ω₀)
  rw [hdisc]; exact Padic.isUnit_intCast_integerRing hpD

/-- If `QuadraticAlgebra ℚ_[p] a b` is a field and `¬ (p : ℤ) ∣ discr a b`, then
`QuadraticAlgebra ℚ_[p] a b` is unramified over `ℚ_[p]`. -/
theorem isUnramified_padic_of_isField (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf
    TauCeti.IsUnramified ℚ_[p] (QuadraticAlgebra ℚ_[p] a b) := by
  intro _ _ _ _ _
  exact TauCeti.isUnramified_of_isUnit_discrim (K := ℚ_[p]) (isUnit_discrim_omega_padic p hf hpD)

/-- If `legendreSym p (discr a b) = -1`, `QuadraticAlgebra ℚ_[p] a b` is unramified over
`ℚ_[p]`. -/
theorem isUnramified_padic_of_legendreSym_eq_neg_one (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hleg : legendreSym p (discr a b) = -1) :
    let hf := isField_padic_of_legendreSym_eq_neg_one hleg
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf
    TauCeti.IsUnramified ℚ_[p] (QuadraticAlgebra ℚ_[p] a b) :=
  isUnramified_padic_of_isField p (isField_padic_of_legendreSym_eq_neg_one hleg)
    (not_dvd_of_legendreSym_eq_neg_one hleg)

private theorem isUnramified_padic_congr {p : ℕ} [Fact p.Prime] {a a' b b' : ℚ_[p]}
    (ha : a = a') (hb : b = b') (hf : IsField (QuadraticAlgebra ℚ_[p] a b))
    (hu : let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
          let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
          let _ := padicIsNonarchimedeanLocalField p hf
          TauCeti.IsUnramified ℚ_[p] (QuadraticAlgebra ℚ_[p] a b)) :
    let hf' : IsField (QuadraticAlgebra ℚ_[p] a' b') := ha ▸ hb ▸ hf
    let _ := padicFieldOfIsField p hf'; let _ := padicValuativeRel p hf'
    let _ := padicTopologicalSpace p hf'; let _ := padicValuativeExtension p hf'
    let _ := padicIsNonarchimedeanLocalField p hf'
    TauCeti.IsUnramified ℚ_[p] (QuadraticAlgebra ℚ_[p] a' b') := by subst ha hb; exact hu

/-- Specialization: for $p \equiv 3 \pmod 4$, `QuadraticAlgebra ℚ_[p] (-1) 0` is unramified over
`ℚ_[p]`. -/
theorem isUnramified_padic_neg_one_zero_of_mod_four_eq_three (p : ℕ) [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    let hf := isField_padic_neg_one_zero_of_mod_four_eq_three hp4
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf
    TauCeti.IsUnramified ℚ_[p] (QuadraticAlgebra ℚ_[p] (-1) 0) :=
  isUnramified_padic_congr (by push_cast; rfl) (by push_cast; rfl)
    (isField_padic_of_legendreSym_eq_neg_one (legendreSym_neg_four_of_mod_four_eq_three hp4))
    (isUnramified_padic_of_legendreSym_eq_neg_one p
      (legendreSym_neg_four_of_mod_four_eq_three hp4))

private lemma coe_algebraMap_padicIntegerRing (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (c : ℤ_[p]) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf; let _ := padicIntegerRingAlgebra p hf
    ((algebraMap ℤ_[p] 𝒪[QuadraticAlgebra ℚ_[p] a b] c : 𝒪[QuadraticAlgebra ℚ_[p] a b]) :
      QuadraticAlgebra ℚ_[p] a b) = algebraMap ℚ_[p] (QuadraticAlgebra ℚ_[p] a b) (c : ℚ_[p]) := by
  intro _ _ _ _
  change ((algebraMap 𝒪[ℚ_[p]] 𝒪[QuadraticAlgebra ℚ_[p] a b]
    ((Padic.integerRingEquiv p).symm c) : 𝒪[QuadraticAlgebra ℚ_[p] a b]) :
      QuadraticAlgebra ℚ_[p] a b) = _
  rw [Valuation.HasExtension.val_algebraMap, Padic.coe_integerRingEquiv_symm_apply]

private noncomputable def padicIntegerRingMap (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf; let _ := padicIntegerRingAlgebra p hf
    QuadraticAlgebra ℤ_[p] a b →ₐ[ℤ_[p]] 𝒪[QuadraticAlgebra ℚ_[p] a b] :=
  let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
  let _ := padicValuativeExtension p hf; let _ := padicIntegerRingAlgebra p hf
  QuadraticAlgebra.lift ⟨⟨ω, omega_mem_integerRing_padic p hf⟩, by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_add, Algebra.smul_def, Algebra.smul_def, Subring.coe_mul,
      Subring.coe_mul, Subring.coe_one, mul_one, coe_algebraMap_padicIntegerRing,
      coe_algebraMap_padicIntegerRing, PadicInt.coe_intCast, PadicInt.coe_intCast,
      omega_mul_omega_eq_algebraMap]⟩

private lemma coe_padicIntegerRingMap (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf; let _ := padicIntegerRingAlgebra p hf
    ∀ z : QuadraticAlgebra ℤ_[p] a b,
      ((padicIntegerRingMap p hf z : 𝒪[QuadraticAlgebra ℚ_[p] a b]) :
        QuadraticAlgebra ℚ_[p] a b) = mapRingHom (algebraMap ℤ_[p] ℚ_[p]) a b z := by
  intro _ _ _ _ z
  conv_lhs => rw [← re_smul_add_im_smul z]
  rw [map_add, map_smul, map_smul, map_one]; dsimp only [padicIntegerRingMap]; rw [lift_apply_apply]
  simp only [re_omega, im_omega, zero_smul, one_smul, zero_add]
  rw [Subring.coe_add, Algebra.smul_def, Algebra.smul_def, Subring.coe_mul, Subring.coe_mul,
    Subring.coe_one, mul_one, coe_algebraMap_padicIntegerRing, coe_algebraMap_padicIntegerRing]
  have hre : (mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (a : ℤ_[p]) (b : ℤ_[p]) z).re =
      (z.re : ℚ_[p]) := rfl
  have him : (mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (a : ℤ_[p]) (b : ℤ_[p]) z).im =
      (z.im : ℚ_[p]) := rfl
  ext <;> [rw [hre]; rw [him]] <;> simp

/-- Canonical `ℤ_[p]`-algebra isomorphism `𝒪[QuadraticAlgebra ℚ_[p] a b] ≃ₐ[ℤ_[p]]
QuadraticAlgebra ℤ_[p] a b` when `QuadraticAlgebra ℚ_[p] a b` is a field and
`¬ (p : ℤ) ∣ discr a b`. -/
noncomputable def padicIntegerRingEquiv (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf; let _ := padicIntegerRingAlgebra p hf
    𝒪[QuadraticAlgebra ℚ_[p] a b] ≃ₐ[ℤ_[p]] QuadraticAlgebra ℤ_[p] a b :=
  let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
  let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
  let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
  have hinj : Function.Injective (padicIntegerRingMap p hf) := fun z w hzw ↦
    mapRingHom_injective _ _ _ Subtype.coe_injective <| by
      rw [← coe_padicIntegerRingMap p hf z, ← coe_padicIntegerRingMap p hf w, hzw]
  have hsurj : Function.Surjective (padicIntegerRingMap p hf) := fun x ↦ by
    let B := TauCeti.unramifiedQuadraticBasis (K := ℚ_[p]) (isUnit_discrim_omega_padic p hf hpD)
    refine ⟨⟨Padic.integerRingEquiv p (B.repr x 0),
      Padic.integerRingEquiv p (B.repr x 1)⟩, Subtype.ext ?_⟩
    rw [coe_padicIntegerRingMap p hf]
    have hsum : x = B.repr x 0 • (1 : 𝒪[QuadraticAlgebra ℚ_[p] a b]) +
        B.repr x 1 • ⟨ω, omega_mem_integerRing_padic p hf⟩ := by
      have hx := (B.sum_repr x).symm
      rw [Fin.sum_univ_two, TauCeti.unramifiedQuadraticBasis_zero,
        TauCeti.unramifiedQuadraticBasis_one] at hx; exact hx
    have hval := congrArg (Subtype.val : 𝒪[QuadraticAlgebra ℚ_[p] a b] →
      QuadraticAlgebra ℚ_[p] a b) hsum
    rw [Subring.coe_add, Algebra.smul_def, Algebra.smul_def, Subring.coe_mul, Subring.coe_mul,
      Valuation.HasExtension.val_algebraMap, Valuation.HasExtension.val_algebraMap,
      Subring.coe_one, mul_one] at hval
    rw [hval]
    have h0 := Padic.coe_integerRingEquiv_apply p (B.repr x 0)
    have h1 := Padic.coe_integerRingEquiv_apply p (B.repr x 1)
    have hmre : (mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (a : ℤ_[p]) (b : ℤ_[p])
        ⟨Padic.integerRingEquiv p (B.repr x 0), Padic.integerRingEquiv p (B.repr x 1)⟩).re =
        ((Padic.integerRingEquiv p (B.repr x 0) : ℤ_[p]) : ℚ_[p]) := rfl
    have hmim : (mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (a : ℤ_[p]) (b : ℤ_[p])
        ⟨Padic.integerRingEquiv p (B.repr x 0), Padic.integerRingEquiv p (B.repr x 1)⟩).im =
        ((Padic.integerRingEquiv p (B.repr x 1) : ℤ_[p]) : ℚ_[p]) := rfl
    ext <;> [rw [hmre, h0]; rw [hmim, h1]] <;> simp
  (AlgEquiv.ofBijective (padicIntegerRingMap p hf) ⟨hinj, hsurj⟩).symm

@[simp] theorem coe_padicIntegerRingEquiv_symm_apply (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf; let _ := padicIntegerRingAlgebra p hf
    ∀ z : QuadraticAlgebra ℤ_[p] a b,
      ((padicIntegerRingEquiv p hf hpD).symm z : QuadraticAlgebra ℚ_[p] a b) =
        mapRingHom (algebraMap ℤ_[p] ℚ_[p]) a b z := by
  intro _ _ _ _ z; exact coe_padicIntegerRingMap p hf z

theorem coe_padicIntegerRingEquiv_apply (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf; let _ := padicIntegerRingAlgebra p hf
    ∀ x : 𝒪[QuadraticAlgebra ℚ_[p] a b],
      mapRingHom (algebraMap ℤ_[p] ℚ_[p]) a b (padicIntegerRingEquiv p hf hpD x) =
        (x : QuadraticAlgebra ℚ_[p] a b) := by
  intro _ _ _ _ x
  rw [← coe_padicIntegerRingEquiv_symm_apply p hf hpD (padicIntegerRingEquiv p hf hpD x),
    AlgEquiv.symm_apply_apply]

end LocalFieldBridge

section DivisibilityAndValuation

/-- For every prime $p$ and any $a, b \in \mathbb{Z}_p$, `(p : QuadraticAlgebra ℤ_[p] a b) ^ r ∣ z`
holds iff `(p : ℤ_[p]) ^ r` divides both coordinates. -/
theorem pow_p_dvd_padicInt_iff {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} (r : ℕ)
    (z : QuadraticAlgebra ℤ_[p] a b) :
    (p : QuadraticAlgebra ℤ_[p] a b) ^ r ∣ z ↔ (p : ℤ_[p]) ^ r ∣ z.re ∧ (p : ℤ_[p]) ^ r ∣ z.im := by
  rw [show (p : QuadraticAlgebra ℤ_[p] a b) ^ r =
    algebraMap ℤ_[p] (QuadraticAlgebra ℤ_[p] a b) ((p : ℤ_[p]) ^ r) by rw [map_pow, map_natCast],
    algebraMap_dvd_iff]

/-- Whenever `QuadraticAlgebra (ZMod p) (PadicInt.toZMod a) (PadicInt.toZMod b)` is a field,
`z : QuadraticAlgebra ℤ_[p] a b` is a unit iff `¬ ((p : ℤ_[p]) ∣ z.re ∧ (p : ℤ_[p]) ∣ z.im)`. -/
theorem isUnit_padicInt_iff_of_isField {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]}
    (hf : IsField (QuadraticAlgebra (ZMod p) (PadicInt.toZMod a) (PadicInt.toZMod b)))
    (z : QuadraticAlgebra ℤ_[p] a b) : IsUnit z ↔ ¬ ((p : ℤ_[p]) ∣ z.re ∧ (p : ℤ_[p]) ∣ z.im) := by
  let _ : Field (QuadraticAlgebra (ZMod p) (PadicInt.toZMod a) (PadicInt.toZMod b)) :=
    fieldZModOfIsField hf
  rw [isUnit_iff_norm_isUnit, ← not_iff_not, not_not, PadicInt.not_isUnit_iff,
    PadicInt.norm_lt_one_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd,
    ← PadicInt.toZMod_eq_zero_iff_dvd, ← PadicInt.toZMod_eq_zero_iff_dvd]
  let φ := mapRingHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p) a b
  have hzero : norm (φ z) = 0 ↔ φ z = 0 := ⟨fun hn ↦ by
    have hmul : φ z * star (φ z) = 0 := by rw [← algebraMap_norm_eq_mul_star, hn, map_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact h1
    · simpa using congrArg star h2, fun hz ↦ by rw [hz, norm_zero]⟩
  rw [(norm_mapRingHom _ _ _ z).symm, hzero, QuadraticAlgebra.ext_iff]; rfl

/-- Under `legendreSym p (discr a b) = -1`, `IsUnit z ↔ ¬ ((p : ℤ_[p]) ∣ z.re ∧ p ∣ z.im)`. -/
theorem isUnit_padicInt_iff {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hleg : legendreSym p (discr a b) = -1) (z : QuadraticAlgebra ℤ_[p] a b) :
    IsUnit z ↔ ¬ ((p : ℤ_[p]) ∣ z.re ∧ (p : ℤ_[p]) ∣ z.im) := by
  refine isUnit_padicInt_iff_of_isField ?_ z
  rw [map_intCast, map_intCast]; exact isField_zmod_of_legendreSym_eq_neg_one hleg

/-- Specialization: for $p \equiv 3 \pmod 4$, units in `QuadraticAlgebra ℤ_[p] (-1) 0` are
characterized by `¬ ((p : ℤ_[p]) ∣ z.re ∧ (p : ℤ_[p]) ∣ z.im)`. -/
theorem isUnit_padicInt_neg_one_zero_iff {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (z : QuadraticAlgebra ℤ_[p] (-1) 0) :
    IsUnit z ↔ ¬ ((p : ℤ_[p]) ∣ z.re ∧ (p : ℤ_[p]) ∣ z.im) := by
  refine isUnit_padicInt_iff_of_isField ?_ z
  rw [map_neg, map_one, map_zero]; exact isField_zmod_neg_one_zero_of_mod_four_eq_three hp4

/-- When `QuadraticAlgebra ℚ_[p] a b` is a field with `¬ (p : ℤ) ∣ discr a b`, an element of
`QuadraticAlgebra ℤ_[p] a b` is a unit iff its coordinates are not both divisible by $p$. -/
theorem isUnit_padicInt_iff_of_isField_padic {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b)
    (z : QuadraticAlgebra ℤ_[p] a b) : IsUnit z ↔ ¬ ((p : ℤ_[p]) ∣ z.re ∧ (p : ℤ_[p]) ∣ z.im) := by
  let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
  let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
  let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
  let e := padicIntegerRingEquiv p hf hpD
  have hUnram := isUnramified_padic_of_isField p hf hpD
  have hirr : Irreducible (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) := by
    simpa only [map_natCast] using TauCeti.IsUnramified.irreducible_algebraMap
      (L := QuadraticAlgebra ℚ_[p] a b) (TauCeti.Padic.irreducible_natCast_self p)
  have hu : IsUnit z ↔ IsUnit (e.symm z) :=
    ⟨fun h ↦ h.map e.symm, fun h ↦ by simpa using h.map e⟩
  rw [hu, ← IsLocalRing.residue_ne_zero_iff_isUnit, ne_eq, hirr.residue_eq_zero_iff_dvd,
    show (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) = e.symm (p : QuadraticAlgebra ℤ_[p] a b) by
      rw [map_natCast],
    map_dvd_iff e.symm, ← pow_one (p : QuadraticAlgebra ℤ_[p] a b), pow_p_dvd_padicInt_iff,
    pow_one]

/-- Every nonzero element $z \in \mathrm{QuadraticAlgebra}\ \mathbb{Z}_p\ a\ b$ (for unramified
parameters) factors as $p^k u$ with $k = \min(v_p(z.\mathrm{re}), v_p(z.\mathrm{im}))$ and $u$ a
unit. -/
theorem padicInt_eq_pow_p_mul_unit {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b)
    {z : QuadraticAlgebra ℤ_[p] a b} (hz : z ≠ 0) :
    ∃ (k : ℕ) (u : (QuadraticAlgebra ℤ_[p] a b)ˣ),
      (k : ℕ∞) = min (IsDiscreteValuationRing.addVal ℤ_[p] z.re)
          (IsDiscreteValuationRing.addVal ℤ_[p] z.im) ∧
        z = (p : QuadraticAlgebra ℤ_[p] a b) ^ k * u := by
  have hmNeTop : min (IsDiscreteValuationRing.addVal ℤ_[p] z.re)
      (IsDiscreteValuationRing.addVal ℤ_[p] z.im) ≠ ⊤ := fun htop ↦ by
    rw [min_eq_top, IsDiscreteValuationRing.addVal_eq_top_iff,
      IsDiscreteValuationRing.addVal_eq_top_iff] at htop
    exact hz (QuadraticAlgebra.ext htop.1 htop.2)
  set m := min (IsDiscreteValuationRing.addVal ℤ_[p] z.re)
    (IsDiscreteValuationRing.addVal ℤ_[p] z.im)
  set k : ℕ := m.toNat
  have hk_eq : (k : ℕ∞) = m := ENat.natCast_toNat hmNeTop
  have hle_re : IsDiscreteValuationRing.addVal ℤ_[p] ((p : ℤ_[p]) ^ k) ≤
      IsDiscreteValuationRing.addVal ℤ_[p] z.re := by
    rw [PadicInt.irreducible_p.addVal_pow k, hk_eq]; exact min_le_left _ _
  have hle_im : IsDiscreteValuationRing.addVal ℤ_[p] ((p : ℤ_[p]) ^ k) ≤
      IsDiscreteValuationRing.addVal ℤ_[p] z.im := by
    rw [PadicInt.irreducible_p.addVal_pow k, hk_eq]; exact min_le_right _ _
  obtain ⟨u₁, hu₁⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp hle_re
  obtain ⟨u₂, hu₂⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp hle_im
  let u₀ : QuadraticAlgebra ℤ_[p] a b := ⟨u₁, u₂⟩
  have hp_pow : (p : QuadraticAlgebra ℤ_[p] a b) ^ k =
      algebraMap ℤ_[p] (QuadraticAlgebra ℤ_[p] a b) ((p : ℤ_[p]) ^ k) := by
    rw [map_pow, map_natCast]
  have hu₀_eq : z = (p : QuadraticAlgebra ℤ_[p] a b) ^ k * u₀ := by
    rw [hp_pow]
    ext <;> simp only [re_mul, im_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero,
      u₀, hu₁, hu₂]
  have hu₀_unit : IsUnit u₀ := by
    rw [isUnit_padicInt_iff_of_isField_padic hf hpD]; rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    dsimp only [u₀] at hv₁ hv₂
    have h1 := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      (⟨v₁, by rw [hu₁, hv₁, pow_succ]; ring⟩ : (p : ℤ_[p]) ^ (k + 1) ∣ z.re)
    have h2 := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
      (⟨v₂, by rw [hu₂, hv₂, pow_succ]; ring⟩ : (p : ℤ_[p]) ^ (k + 1) ∣ z.im)
    rw [PadicInt.irreducible_p.addVal_pow (k + 1)] at h1 h2
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hk_eq ▸ le_min h1 h2
    rw [ENat.natCast_le_natCast] at hle; omega
  obtain ⟨u, hu⟩ := hu₀_unit; exact ⟨k, u, hk_eq, hu ▸ hu₀_eq⟩

/-- In `𝒪[QuadraticAlgebra ℚ_[p] a b]` (for `IsField` and `¬ p ∣ discr a b`),
`IsDiscreteValuationRing.addVal` equals `min (addVal ℤ_[p] z.re) (addVal ℤ_[p] z.im)` in `ℕ∞`. -/
theorem addVal_padicInt (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    ∀ z : QuadraticAlgebra ℤ_[p] a b,
      IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b]
          ((padicIntegerRingEquiv p hf hpD).symm z) =
        min (IsDiscreteValuationRing.addVal ℤ_[p] z.re)
          (IsDiscreteValuationRing.addVal ℤ_[p] z.im) := by
  intro _ _ _ _ _ _ z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  obtain ⟨k, u, hk_eq, rfl⟩ := padicInt_eq_pow_p_mul_unit hf hpD hz
  have hUnram := isUnramified_padic_of_isField p hf hpD
  have hirr : Irreducible (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) := by
    simpa only [map_natCast] using TauCeti.IsUnramified.irreducible_algebraMap
      (L := QuadraticAlgebra ℚ_[p] a b) (TauCeti.Padic.irreducible_natCast_self p)
  let e := padicIntegerRingEquiv p hf hpD
  let u' : 𝒪[QuadraticAlgebra ℚ_[p] a b]ˣ := Units.map e.symm.toMonoidHom u
  have hEq : e.symm ((p : QuadraticAlgebra ℤ_[p] a b) ^ k * u) =
      (u' : 𝒪[QuadraticAlgebra ℚ_[p] a b]) * (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) ^ k := by
    rw [map_mul, map_pow, map_natCast, mul_comm]; rfl
  rw [← hk_eq]; exact IsDiscreteValuationRing.addVal_def _ u' hirr k hEq

private theorem addVal_padicInt_intCast_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ}
    (hx : x ≠ 0) :
    IsDiscreteValuationRing.addVal ℤ_[p] (x : ℤ_[p]) = (padicValInt p x : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr
      (Int.cast_ne_zero.mpr hx)), ENat.natCast_le_natCast]
    set n := (IsDiscreteValuationRing.addVal ℤ_[p] (x : ℤ_[p])).toNat
    have hle : IsDiscreteValuationRing.addVal ℤ_[p] ((p : ℤ_[p]) ^ n) ≤
        IsDiscreteValuationRing.addVal ℤ_[p] (x : ℤ_[p]) := by
      rw [PadicInt.irreducible_p.addVal_pow n, ENat.natCast_toNat]
      exact IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (Int.cast_ne_zero.mpr hx)
    have hdvd : (p : ℤ) ^ n ∣ x := by
      exact_mod_cast (PadicInt.pow_p_dvd_int_iff n x).mp
        (IsDiscreteValuationRing.addVal_le_iff_dvd.mp hle)
    exact ((padicValInt_dvd_iff n x).mp hdvd).resolve_left hx
  · have hdvd : (p : ℤ_[p]) ^ padicValInt p x ∣ (x : ℤ_[p]) :=
      (PadicInt.pow_p_dvd_int_iff _ x).mpr
        (by exact_mod_cast (padicValInt_dvd_iff (padicValInt p x) x).mpr (Or.inr le_rfl))
    simpa [PadicInt.irreducible_p.addVal_pow] using
      IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd

/-- For nonzero integers $x, y \in \mathbb{Z}$, `addVal 𝒪[L]` of `(x, y)` equals
`min (padicValInt p x) (padicValInt p y)` (nonzero hypotheses guard `padicValInt p 0 = 0`). -/
theorem addVal_intCast_mk_eq_min (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b]
        ((padicIntegerRingEquiv p hf hpD).symm ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩) =
      ((min (padicValInt p x) (padicValInt p y) : ℕ) : ℕ∞) := by
  intro _ _ _ _ _ _
  rw [addVal_padicInt p hf hpD, addVal_padicInt_intCast_of_ne_zero hx,
    addVal_padicInt_intCast_of_ne_zero hy]
  exact ((Nat.mono_cast (α := ℕ∞)).map_min).symm

/-- Factorization of `(x : ℤ_[p]) + (y : ℤ_[p]) * ω` for nonzero $x, y \in \mathbb{Z}$ as
$p^{\min(v_p(x), v_p(y))} u$ for a unit $u$. -/
theorem padicInt_eq_pow_p_mul_unit_of_intCast {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ u : (QuadraticAlgebra ℤ_[p] a b)ˣ,
      (⟨(x : ℤ_[p]), (y : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] a b) =
        (p : QuadraticAlgebra ℤ_[p] a b) ^ (min (padicValInt p x) (padicValInt p y)) * u := by
  have hz : (⟨(x : ℤ_[p]), (y : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] a b) ≠ 0 := fun h0 ↦
    hx (Int.cast_injective (α := ℤ_[p]) (congrArg re h0))
  obtain ⟨k, u, hk, hu⟩ := padicInt_eq_pow_p_mul_unit hf hpD hz
  rw [addVal_padicInt_intCast_of_ne_zero hx, addVal_padicInt_intCast_of_ne_zero hy,
    ← (Nat.mono_cast (α := ℕ∞)).map_min, ENat.natCast_inj] at hk
  exact ⟨u, hk ▸ hu⟩

end DivisibilityAndValuation

/-! ### 2. Complete Ultrametric Topological Ring on `QuadraticAlgebra ℤ_[p] a b` -/

section PadicIntTopology

open scoped QuadraticAlgebra

/-- The metric space structure on `QuadraticAlgebra ℤ_[p] a b` induced via
`QuadraticAlgebra.equivProd` from `ℤ_[p] × ℤ_[p]`. -/
noncomputable scoped instance instMetricSpacePadicInt (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    MetricSpace (QuadraticAlgebra ℤ_[p] a b) :=
  MetricSpace.induced (equivProd a b) (equivProd a b).injective inferInstance

/-- Formula for the induced product metric on `QuadraticAlgebra ℤ_[p] a b`. -/
theorem dist_padicInt_def {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]}
    (z w : QuadraticAlgebra ℤ_[p] a b) : dist z w = max (dist z.re w.re) (dist z.im w.im) := rfl

/-- `QuadraticAlgebra.equivProd` as an `IsometryEquiv`. -/
@[expose] noncomputable def equivProdIsometryEquiv {p : ℕ} [Fact p.Prime] (a b : ℤ_[p]) :
    QuadraticAlgebra ℤ_[p] a b ≃ᵢ ℤ_[p] × ℤ_[p] where
  toEquiv := equivProd a b
  isometry_toFun _ _ := rfl

/-- The metric on `QuadraticAlgebra ℤ_[p] a b` is ultrametric. -/
scoped instance instIsUltrametricDistPadicInt (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    IsUltrametricDist (QuadraticAlgebra ℤ_[p] a b) := by
  refine ⟨fun x y z ↦ ?_⟩; simp only [dist_padicInt_def]
  exact max_le
    ((IsUltrametricDist.dist_triangle_max x.re y.re z.re).trans
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))))
    ((IsUltrametricDist.dist_triangle_max x.im y.im z.im).trans
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _))))

/-- `QuadraticAlgebra ℤ_[p] a b` is a complete metric space. -/
scoped instance instCompleteSpacePadicInt (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    CompleteSpace (QuadraticAlgebra ℤ_[p] a b) :=
  (equivProdIsometryEquiv a b).completeSpace_iff.mpr inferInstance

@[scoped fun_prop] theorem continuous_re_padicInt {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} :
    Continuous (re : QuadraticAlgebra ℤ_[p] a b → ℤ_[p]) :=
  continuous_fst.comp (equivProdIsometryEquiv a b).continuous

@[scoped fun_prop] theorem continuous_im_padicInt {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} :
    Continuous (im : QuadraticAlgebra ℤ_[p] a b → ℤ_[p]) :=
  continuous_snd.comp (equivProdIsometryEquiv a b).continuous

@[scoped fun_prop] theorem continuous_mk_padicInt {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]} :
    Continuous (fun q : ℤ_[p] × ℤ_[p] ↦ (⟨q.1, q.2⟩ : QuadraticAlgebra ℤ_[p] a b)) :=
  (equivProdIsometryEquiv a b).symm.continuous

/-- `QuadraticAlgebra ℤ_[p] a b` is a topological ring (and Hausdorff via its metric space). -/
scoped instance instIsTopologicalRingPadicInt (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    IsTopologicalRing (QuadraticAlgebra ℤ_[p] a b) where
  continuous_add := continuous_mk_padicInt.comp
    (((continuous_re_padicInt.comp continuous_fst).add
      (continuous_re_padicInt.comp continuous_snd)).prodMk
     ((continuous_im_padicInt.comp continuous_fst).add
      (continuous_im_padicInt.comp continuous_snd)))
  continuous_neg := continuous_mk_padicInt.comp
    (continuous_re_padicInt.neg.prodMk continuous_im_padicInt.neg)
  continuous_mul := by refine continuous_mk_padicInt.comp (Continuous.prodMk ?_ ?_) <;> fun_prop

/-- If successive differences `z (k + 1) - z k` in `QuadraticAlgebra ℤ_[p] a b` are divisible by
`p ^ (f k)` with `Tendsto f atTop atTop`, then `z` is Cauchy. -/
theorem cauchySeq_of_pow_p_dvd_sub {p : ℕ} [hp : Fact p.Prime] {a b : ℤ_[p]}
    {z : ℕ → QuadraticAlgebra ℤ_[p] a b} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (hdvd : ∀ k, (p : QuadraticAlgebra ℤ_[p] a b) ^ f k ∣ z (k + 1) - z k) : CauchySeq z := by
  have hdist : ∀ k, dist (z (k + 1)) (z k) ≤ (p : ℝ) ^ (-(f k : ℤ)) := fun k ↦ by
    obtain ⟨hre, him⟩ := (pow_p_dvd_padicInt_iff (f k) (z (k + 1) - z k)).mp (hdvd k)
    rw [re_sub] at hre; rw [im_sub] at him; rw [dist_padicInt_def, dist_eq_norm, dist_eq_norm]
    exact max_le
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr hre))
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr him))
  have htend : Tendsto (fun k ↦ (p : ℝ) ^ (-(f k : ℤ))) atTop (nhds 0) := by
    have h : (fun n : ℕ ↦ (p : ℝ) ^ (-(n : ℤ))) = fun n ↦ ((p : ℝ)⁻¹) ^ n := by
      ext n; rw [zpow_neg, zpow_natCast, inv_pow]
    exact (h ▸ tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))).comp hf
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  have hfrom : ∀ m ≥ N, dist (z m) (z N) < ε := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simpa using hε
    | succ m hm ih =>
      exact (IsUltrametricDist.dist_triangle_max (z (m + 1)) (z m) (z N)).trans_lt
        (max_lt ((hdist m).trans_lt (hN m hm)) ih)
  exact ⟨N, fun m hm n hn ↦ (IsUltrametricDist.dist_triangle_max (z m) (z N) (z n)).trans_lt
    (max_lt (hfrom m hm) (by rw [dist_comm]; exact hfrom n hn))⟩

/-- Every sequence in `QuadraticAlgebra ℤ_[p] a b` with `p ^ (f k) ∣ z (k + 1) - z k` and
`Tendsto f atTop atTop` converges in `QuadraticAlgebra ℤ_[p] a b`. -/
theorem exists_tendsto_of_pow_p_dvd_sub {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]}
    {z : ℕ → QuadraticAlgebra ℤ_[p] a b} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (hdvd : ∀ k, (p : QuadraticAlgebra ℤ_[p] a b) ^ f k ∣ z (k + 1) - z k) :
    ∃ L : QuadraticAlgebra ℤ_[p] a b, Tendsto z atTop (nhds L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_pow_p_dvd_sub hf hdvd)

end PadicIntTopology

/-! ### 3. Rational $M$-Integrality, Modular Congruence, $p$-adic Lift, and `GaussianInt` -/

section ModIntegralAndCongruence

variable {a b : ℚ}

/-- An element $z \in \mathrm{QuadraticAlgebra}\ \mathbb{Q}\ a\ b$ is $M$-integral if both
coordinates are $M$-integral rationals (`Rat.IsModIntegral`). -/
@[expose] def IsModIntegral (M : ℕ) (z : QuadraticAlgebra ℚ a b) : Prop :=
  Rat.IsModIntegral M z.re ∧ Rat.IsModIntegral M z.im

instance instDecidableIsModIntegral (M : ℕ) (z : QuadraticAlgebra ℚ a b) :
    Decidable (IsModIntegral M z) :=
  inferInstanceAs (Decidable (Rat.IsModIntegral M z.re ∧ Rat.IsModIntegral M z.im))

theorem isModIntegral_def (M : ℕ) (z : QuadraticAlgebra ℚ a b) :
    IsModIntegral M z = (Rat.IsModIntegral M z.re ∧ Rat.IsModIntegral M z.im) := rfl

@[simp, grind =] theorem isModIntegral_iff {M : ℕ} {z : QuadraticAlgebra ℚ a b} :
    IsModIntegral M z ↔ Rat.IsModIntegral M z.re ∧ Rat.IsModIntegral M z.im := Iff.rfl

theorem isModIntegral_zero (M : ℕ) : IsModIntegral M (0 : QuadraticAlgebra ℚ a b) :=
  ⟨Rat.isModIntegral_zero M, Rat.isModIntegral_zero M⟩

theorem isModIntegral_one (M : ℕ) : IsModIntegral M (1 : QuadraticAlgebra ℚ a b) :=
  ⟨Rat.isModIntegral_one M, Rat.isModIntegral_zero M⟩

theorem isModIntegral_intCast (M : ℕ) (n : ℤ) : IsModIntegral M (n : QuadraticAlgebra ℚ a b) :=
  ⟨Rat.isModIntegral_intCast M n, Rat.isModIntegral_zero M⟩

theorem isModIntegral_natCast (M n : ℕ) : IsModIntegral M (n : QuadraticAlgebra ℚ a b) :=
  ⟨Rat.isModIntegral_natCast M n, Rat.isModIntegral_zero M⟩

theorem isModIntegral_omega (M : ℕ) : IsModIntegral M (ω : QuadraticAlgebra ℚ a b) :=
  ⟨Rat.isModIntegral_zero M, Rat.isModIntegral_one M⟩

theorem IsModIntegral.neg {M : ℕ} {z : QuadraticAlgebra ℚ a b} (hz : IsModIntegral M z) :
    IsModIntegral M (-z) := ⟨hz.1.neg, hz.2.neg⟩

theorem IsModIntegral.add {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (hx : IsModIntegral M x)
    (hy : IsModIntegral M y) : IsModIntegral M (x + y) := ⟨hx.1.add hy.1, hx.2.add hy.2⟩

theorem IsModIntegral.sub {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (hx : IsModIntegral M x)
    (hy : IsModIntegral M y) : IsModIntegral M (x - y) := ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

theorem IsModIntegral.mul {M : ℕ} (ha : Rat.IsModIntegral M a) (hb : Rat.IsModIntegral M b)
    {x y : QuadraticAlgebra ℚ a b} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    IsModIntegral M (x * y) :=
  ⟨(hx.1.mul hy.1).add ((ha.mul hx.2).mul hy.2),
   ((hx.1.mul hy.2).add (hx.2.mul hy.1)).add ((hb.mul hx.2).mul hy.2)⟩

theorem IsModIntegral.pow {M : ℕ} (ha : Rat.IsModIntegral M a) (hb : Rat.IsModIntegral M b)
    {z : QuadraticAlgebra ℚ a b} (hz : IsModIntegral M z) (n : ℕ) : IsModIntegral M (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isModIntegral_one M
  | succ n ih => rw [pow_succ]; exact ih.mul ha hb hz

theorem isModIntegral_sum {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → QuadraticAlgebra ℚ a b)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) : IsModIntegral M (∑ i ∈ s, f i) := by
  rw [isModIntegral_iff, show (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re from map_sum (reₗ a b) f s,
    show (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im from map_sum (imₗ a b) f s]
  exact ⟨Rat.isModIntegral_sum s _ fun i hi ↦ (hf i hi).1,
    Rat.isModIntegral_sum s _ fun i hi ↦ (hf i hi).2⟩

theorem isModIntegral_prod {ι : Type*} {M : ℕ} (ha : Rat.IsModIntegral M a)
    (hb : Rat.IsModIntegral M b) (s : Finset ι) (f : ι → QuadraticAlgebra ℚ a b)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) : IsModIntegral M (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isModIntegral_one M
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul ha hb
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsModIntegral.star {M : ℕ} (hb : Rat.IsModIntegral M b) {z : QuadraticAlgebra ℚ a b}
    (hz : IsModIntegral M z) : IsModIntegral M (star z) := ⟨hz.1.add (hb.mul hz.2), hz.2.neg⟩

/-- If $z \ne 0$ is $M$-integral (with $b$ also $M$-integral) and `norm z` has numerator coprime
to $M$, then $z^{-1}$ is $M$-integral. -/
theorem isModIntegral_inv_of_coprime_norm [Fact (∀ r : ℚ, r ^ 2 ≠ a + b * r)] {M : ℕ}
    (hb : Rat.IsModIntegral M b) {z : QuadraticAlgebra ℚ a b} (hz0 : z ≠ 0)
    (hz : IsModIntegral M z) (hnorm : (norm z).num.natAbs.Coprime M) : IsModIntegral M z⁻¹ := by
  have hinv := Rat.isModIntegral_inv_of_coprime (mt norm_eq_zero_iff_eq_zero.mp hz0) hnorm
  have hstar := hz.star hb; rw [inv_def]; exact ⟨hinv.mul hstar.1, hinv.mul hstar.2⟩

/-- Two elements $x, y \in \mathrm{QuadraticAlgebra}\ \mathbb{Q}\ a\ b$ are congruent modulo $M$
(`QModEq M x y`) if their coordinates are rationally congruent modulo $M$. -/
@[expose] def QModEq (M : ℕ) (x y : QuadraticAlgebra ℚ a b) : Prop :=
  Rat.QModEq M x.re y.re ∧ Rat.QModEq M x.im y.im

instance instDecidableQModEq (M : ℕ) (x y : QuadraticAlgebra ℚ a b) : Decidable (QModEq M x y) :=
  inferInstanceAs (Decidable (Rat.QModEq M x.re y.re ∧ Rat.QModEq M x.im y.im))

theorem qModEq_def (M : ℕ) (x y : QuadraticAlgebra ℚ a b) :
    QModEq M x y = (Rat.QModEq M x.re y.re ∧ Rat.QModEq M x.im y.im) := rfl

@[simp, grind =] theorem qModEq_iff {M : ℕ} {x y : QuadraticAlgebra ℚ a b} :
    QModEq M x y ↔ Rat.QModEq M x.re y.re ∧ Rat.QModEq M x.im y.im := Iff.rfl

@[refl] theorem QModEq.refl (M : ℕ) (x : QuadraticAlgebra ℚ a b) : QModEq M x x :=
  ⟨Rat.QModEq.refl M x.re, Rat.QModEq.refl M x.im⟩

@[symm] theorem QModEq.symm {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (h : QModEq M x y) :
    QModEq M y x := ⟨h.1.symm, h.2.symm⟩

@[trans] theorem QModEq.trans {M : ℕ} {x y z : QuadraticAlgebra ℚ a b}
    (h₁ : QModEq M x y) (h₂ : QModEq M y z) : QModEq M x z := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem QModEq.congr {M : ℕ} {x₁ y₁ x₂ y₂ : QuadraticAlgebra ℚ a b}
    (h : QModEq M x₁ y₁) (hx : x₁ = x₂) (hy : y₁ = y₂) : QModEq M x₂ y₂ := hx ▸ hy ▸ h

theorem QModEq.add {M : ℕ} {x₁ y₁ x₂ y₂ : QuadraticAlgebra ℚ a b}
    (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) : QModEq M (x₁ + x₂) (y₁ + y₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

theorem QModEq.neg {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (h : QModEq M x y) :
    QModEq M (-x) (-y) := ⟨h.1.neg, h.2.neg⟩

theorem QModEq.sub {M : ℕ} {x₁ y₁ x₂ y₂ : QuadraticAlgebra ℚ a b}
    (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) : QModEq M (x₁ - x₂) (y₁ - y₂) :=
  ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩

theorem QModEq.of_dvd {d M : ℕ} (hd : d ∣ M) {x y : QuadraticAlgebra ℚ a b} (h : QModEq M x y) :
    QModEq d x y := ⟨h.1.of_dvd hd, h.2.of_dvd hd⟩

theorem QModEq.isModIntegral_left {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (h : QModEq M x y)
    (hy : IsModIntegral M y) : IsModIntegral M x :=
  ⟨h.1.isModIntegral_left hy.1, h.2.isModIntegral_left hy.2⟩

theorem QModEq.isModIntegral_right {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (h : QModEq M x y)
    (hx : IsModIntegral M x) : IsModIntegral M y :=
  ⟨h.1.isModIntegral_right hx.1, h.2.isModIntegral_right hx.2⟩

theorem QModEq.mul_left {M : ℕ} (ha : Rat.IsModIntegral M a) (hb : Rat.IsModIntegral M b)
    {c x y : QuadraticAlgebra ℚ a b} (hc : IsModIntegral M c) (h : QModEq M x y) :
    QModEq M (c * x) (c * y) :=
  ⟨(h.1.mul_left hc.1).add (h.2.mul_left (ha.mul hc.2)),
   ((h.2.mul_left hc.1).add (h.1.mul_left hc.2)).add (h.2.mul_left (hb.mul hc.2))⟩

theorem QModEq.mul_right {M : ℕ} (ha : Rat.IsModIntegral M a) (hb : Rat.IsModIntegral M b)
    {c x y : QuadraticAlgebra ℚ a b} (hc : IsModIntegral M c) (h : QModEq M x y) :
    QModEq M (x * c) (y * c) := by rw [mul_comm x c, mul_comm y c]; exact h.mul_left ha hb hc

theorem QModEq.mul {M : ℕ} (ha : Rat.IsModIntegral M a) (hb : Rat.IsModIntegral M b)
    {x₁ y₁ x₂ y₂ : QuadraticAlgebra ℚ a b} (hx₁ : IsModIntegral M x₁)
    (hy₂ : IsModIntegral M y₂) (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) :
    QModEq M (x₁ * x₂) (y₁ * y₂) := (h₂.mul_left ha hb hx₁).trans (h₁.mul_right ha hb hy₂)

theorem QModEq.pow {M : ℕ} (ha : Rat.IsModIntegral M a) (hb : Rat.IsModIntegral M b)
    {x y : QuadraticAlgebra ℚ a b} (hx : IsModIntegral M x) (h : QModEq M x y) (n : ℕ) :
    QModEq M (x ^ n) (y ^ n) := by
  have hy := h.isModIntegral_right hx
  induction n with
  | zero => exact QModEq.refl M 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ha hb (hx.pow ha hb n) hy h

theorem QModEq.sum {ι : Type*} {M : ℕ} (s : Finset ι) {f g : ι → QuadraticAlgebra ℚ a b}
    (h : ∀ i ∈ s, QModEq M (f i) (g i)) : QModEq M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [qModEq_iff, show (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re from map_sum (reₗ a b) f s,
    show (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re from map_sum (reₗ a b) g s,
    show (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im from map_sum (imₗ a b) f s,
    show (∑ i ∈ s, g i).im = ∑ i ∈ s, (g i).im from map_sum (imₗ a b) g s]
  exact ⟨Rat.QModEq.sum s fun i hi ↦ (h i hi).1, Rat.QModEq.sum s fun i hi ↦ (h i hi).2⟩

theorem QModEq.prod {ι : Type*} {M : ℕ} (ha : Rat.IsModIntegral M a) (hb : Rat.IsModIntegral M b)
    (s : Finset ι) {f g : ι → QuadraticAlgebra ℚ a b} (hf : ∀ i ∈ s, IsModIntegral M (f i))
    (h : ∀ i ∈ s, QModEq M (f i) (g i)) : QModEq M (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact QModEq.refl M 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hSub : ∀ i ∈ s, i ∈ insert j s := fun i hi ↦ Finset.mem_insert_of_mem hi
    have hgInt := isModIntegral_prod ha hb s g fun i hi ↦
      (h i (hSub i hi)).isModIntegral_right (hf i (hSub i hi))
    exact (h j (Finset.mem_insert_self j s)).mul ha hb (hf j (Finset.mem_insert_self j s)) hgInt
      (ih (fun i hi ↦ hf i (hSub i hi)) (fun i hi ↦ h i (hSub i hi)))

theorem QModEq.mul_prime_pow_modulus {p k m : ℕ} (hm : 1 ≤ m) {x y : QuadraticAlgebra ℚ a b}
    (h : QModEq (p ^ m) x y) :
    QModEq (p ^ (k + m)) ((p : QuadraticAlgebra ℚ a b) ^ k * x)
      ((p : QuadraticAlgebra ℚ a b) ^ k * y) := by
  have hp : (p : QuadraticAlgebra ℚ a b) ^ k = algebraMap ℚ _ ((p : ℚ) ^ k) := by
    rw [map_pow, map_natCast]
  have hr (z : QuadraticAlgebra ℚ a b) : ((p : QuadraticAlgebra ℚ a b) ^ k * z).re =
      (p : ℚ) ^ k * z.re := by
    simp only [hp, re_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero]
  have hi (z : QuadraticAlgebra ℚ a b) : ((p : QuadraticAlgebra ℚ a b) ^ k * z).im =
      (p : ℚ) ^ k * z.im := by
    simp only [hp, im_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero]
  rw [qModEq_iff, hr, hr, hi, hi]
  exact ⟨h.1.mul_prime_pow_modulus (k := k) hm, h.2.mul_prime_pow_modulus (k := k) hm⟩

/-- Cancelling a nonzero natural factor $p$ from both terms and the modulus in
`QuadraticAlgebra.QModEq`. -/
theorem QModEq.cancel_natCast_modulus {p M : ℕ} (hp0 : p ≠ 0) {x y : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral M x) (hy : IsModIntegral M y)
    (h : QModEq (p * M) ((p : QuadraticAlgebra ℚ a b) * x) ((p : QuadraticAlgebra ℚ a b) * y)) :
    QModEq M x y := by
  have h1 : Rat.QModEq (p * M) ((p : ℚ) * x.re) ((p : ℚ) * y.re) := by simpa using h.1
  have h2 : Rat.QModEq (p * M) ((p : ℚ) * x.im) ((p : ℚ) * y.im) := by simpa using h.2
  exact ⟨h1.cancel_natCast_modulus hp0 hx.1 hy.1, h2.cancel_natCast_modulus hp0 hx.2 hy.2⟩

end ModIntegralAndCongruence

section ZModProjection

variable {a b : ℤ}

/-- Totalized projection of `QuadraticAlgebra ℚ a b` to `QuadraticAlgebra (ZMod M) a b`. -/
@[expose] def zmodOf (M : ℕ) (z : QuadraticAlgebra ℚ a b) : QuadraticAlgebra (ZMod M) a b :=
  ⟨Rat.zmodOf M z.re, Rat.zmodOf M z.im⟩

theorem zmodOf_def (M : ℕ) (z : QuadraticAlgebra ℚ a b) :
    zmodOf M z = ⟨Rat.zmodOf M z.re, Rat.zmodOf M z.im⟩ := rfl

@[simp, grind =] theorem re_zmodOf (M : ℕ) (z : QuadraticAlgebra ℚ a b) :
    (zmodOf M z).re = Rat.zmodOf M z.re := rfl

@[simp, grind =] theorem im_zmodOf (M : ℕ) (z : QuadraticAlgebra ℚ a b) :
    (zmodOf M z).im = Rat.zmodOf M z.im := rfl

@[simp] theorem zmodOf_zero (M : ℕ) : zmodOf M (0 : QuadraticAlgebra ℚ a b) = 0 := by
  ext <;> simp [Rat.zmodOf_def]

@[simp] theorem zmodOf_one (M : ℕ) : zmodOf M (1 : QuadraticAlgebra ℚ a b) = 1 := by
  ext <;> simp [Rat.zmodOf_def]

@[simp] theorem zmodOf_intCast (M : ℕ) (n : ℤ) :
    zmodOf M (n : QuadraticAlgebra ℚ a b) = (n : QuadraticAlgebra (ZMod M) a b) := by
  ext <;> simp [Rat.zmodOf_def]

@[simp] theorem zmodOf_natCast (M n : ℕ) :
    zmodOf M (n : QuadraticAlgebra ℚ a b) = (n : QuadraticAlgebra (ZMod M) a b) := by
  ext <;> simp [Rat.zmodOf_def]

@[simp] theorem zmodOf_omega (M : ℕ) : zmodOf M (ω : QuadraticAlgebra ℚ a b) = ω := by
  ext <;> simp [Rat.zmodOf_def]

private lemma rat_zmodOf_mul {M : ℕ} {x y : ℚ} (hx : Rat.IsModIntegral M x)
    (hy : Rat.IsModIntegral M y) : Rat.zmodOf M (x * y) = Rat.zmodOf M x * Rat.zmodOf M y := by
  have hEq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  rw [Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) hEq]
  have huX : IsUnit (x.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime x.den hx]; exact Units.isUnit _
  have huY : IsUnit (y.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime y.den hy]; exact Units.isUnit _
  have hInvMul : ((x.den * y.den : ℕ) : ZMod M)⁻¹ = (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ := by
    apply (huX.mul huY).mul_left_cancel
    have hProd : IsUnit ((x.den * y.den : ℕ) : ZMod M) := by rw [Nat.cast_mul]; exact huX.mul huY
    have hL : (x.den : ZMod M) * (y.den : ZMod M) * ((x.den * y.den : ℕ) : ZMod M)⁻¹ = 1 := by
      simpa only [Nat.cast_mul] using ZMod.mul_inv_of_unit _ hProd
    have hR : (x.den : ZMod M) * (y.den : ZMod M) *
        ((x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹) = 1 := by
      calc (x.den : ZMod M) * (y.den : ZMod M) * ((x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹)
          = ((x.den : ZMod M) * (x.den : ZMod M)⁻¹) *
              ((y.den : ZMod M) * (y.den : ZMod M)⁻¹) := by ring
        _ = 1 := by rw [ZMod.mul_inv_of_unit _ huX, ZMod.mul_inv_of_unit _ huY, mul_one]
    exact hL.trans hR.symm
  rw [hInvMul, Rat.zmodOf_def, Rat.zmodOf_def]; push_cast; ring

theorem zmodOf_add {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (hx : IsModIntegral M x)
    (hy : IsModIntegral M y) : zmodOf M (x + y) = zmodOf M x + zmodOf M y := by
  ext <;> simp [Rat.zmodOf_add hx.1 hy.1, Rat.zmodOf_add hx.2 hy.2]

theorem zmodOf_mul {M : ℕ} {x y : QuadraticAlgebra ℚ a b} (hx : IsModIntegral M x)
    (hy : IsModIntegral M y) : zmodOf M (x * y) = zmodOf M x * zmodOf M y := by
  have ha := Rat.isModIntegral_intCast M a; have hb := Rat.isModIntegral_intCast M b
  ext
  · simp [Rat.zmodOf_add (hx.1.mul hy.1) ((ha.mul hx.2).mul hy.2), rat_zmodOf_mul hx.1 hy.1,
      rat_zmodOf_mul (ha.mul hx.2) hy.2, rat_zmodOf_mul ha hx.2, Rat.zmodOf_intCast]
  · simp [Rat.zmodOf_add ((hx.1.mul hy.2).add (hx.2.mul hy.1)) ((hb.mul hx.2).mul hy.2),
      Rat.zmodOf_add (hx.1.mul hy.2) (hx.2.mul hy.1), rat_zmodOf_mul hx.1 hy.2,
      rat_zmodOf_mul hx.2 hy.1, rat_zmodOf_mul (hb.mul hx.2) hy.2, rat_zmodOf_mul hb hx.2,
      Rat.zmodOf_intCast]

theorem zmodOf_sum {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → QuadraticAlgebra ℚ a b)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) :
    zmodOf M (∑ i ∈ s, f i) = ∑ i ∈ s, zmodOf M (f i) := by
  ext <;> simp [show (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re from map_sum (reₗ _ _) f s,
    show (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im from map_sum (imₗ _ _) f s,
    show (∑ i ∈ s, zmodOf M (f i)).re = ∑ i ∈ s, (zmodOf M (f i)).re from map_sum (reₗ _ _) _ s,
    show (∑ i ∈ s, zmodOf M (f i)).im = ∑ i ∈ s, (zmodOf M (f i)).im from map_sum (imₗ _ _) _ s,
    Rat.zmodOf_sum s _ fun i hi ↦ (hf i hi).1, Rat.zmodOf_sum s _ fun i hi ↦ (hf i hi).2]

theorem zmodOf_prod {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → QuadraticAlgebra ℚ a b)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) :
    zmodOf M (∏ i ∈ s, f i) = ∏ i ∈ s, zmodOf M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      zmodOf_mul (hf j (Finset.mem_insert_self j s))
        (isModIntegral_prod (Rat.isModIntegral_intCast M a) (Rat.isModIntegral_intCast M b)
          s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Two $M$-integral elements of `QuadraticAlgebra ℚ a b` are congruent modulo $M$ iff their
`zmodOf M` reductions agree. -/
theorem qModEq_iff_zmodOf_eq {M : ℕ} {x y : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral M x) (hy : IsModIntegral M y) : QModEq M x y ↔ zmodOf M x = zmodOf M y := by
  rw [qModEq_iff, QuadraticAlgebra.ext_iff, re_zmodOf, re_zmodOf, im_zmodOf, im_zmodOf,
    Rat.qModEq_iff_zmodOf_eq hx.1 hy.1, Rat.qModEq_iff_zmodOf_eq hx.2 hy.2]

end ZModProjection

section PadicLiftAndGaussianBridge

/-- Canonical ring homomorphism `QuadraticAlgebra ℚ a b →+* QuadraticAlgebra ℚ_[p] a b`. -/
@[expose] noncomputable def toPadic (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    QuadraticAlgebra ℚ a b →+* QuadraticAlgebra ℚ_[p] a b where
  toFun z := ⟨(z.re : ℚ_[p]), (z.im : ℚ_[p])⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

theorem toPadic_def (p : ℕ) [Fact p.Prime] (a b : ℤ) (z : QuadraticAlgebra ℚ a b) :
    toPadic p a b z = ⟨(z.re : ℚ_[p]), (z.im : ℚ_[p])⟩ := rfl

@[simp, grind =] theorem re_toPadic (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (z : QuadraticAlgebra ℚ a b) : (toPadic p a b z).re = (z.re : ℚ_[p]) := rfl

@[simp, grind =] theorem im_toPadic (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (z : QuadraticAlgebra ℚ a b) : (toPadic p a b z).im = (z.im : ℚ_[p]) := rfl

/-- Lift of a $p$-integral element $z \in \mathrm{QuadraticAlgebra}\ \mathbb{Q}\ a\ b$ into
`QuadraticAlgebra ℤ_[p] a b`. -/
@[expose] noncomputable def padicLift {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (z : QuadraticAlgebra ℚ a b) (hz : IsModIntegral p z) : QuadraticAlgebra ℤ_[p] a b :=
  ⟨⟨(z.re : ℚ_[p]), Padic.norm_rat_le_one (hp.out.coprime_iff_not_dvd.mp hz.1.symm)⟩,
   ⟨(z.im : ℚ_[p]), Padic.norm_rat_le_one (hp.out.coprime_iff_not_dvd.mp hz.2.symm)⟩⟩

@[simp, grind =] theorem coe_re_padicLift {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (z : QuadraticAlgebra ℚ a b) (hz : IsModIntegral p z) :
    ((padicLift z hz).re : ℚ_[p]) = (z.re : ℚ_[p]) := rfl

@[simp, grind =] theorem coe_im_padicLift {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (z : QuadraticAlgebra ℚ a b) (hz : IsModIntegral p z) :
    ((padicLift z hz).im : ℚ_[p]) = (z.im : ℚ_[p]) := rfl

theorem mapRingHom_padicLift {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (z : QuadraticAlgebra ℚ a b) (hz : IsModIntegral p z) :
    mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (a : ℤ_[p]) (b : ℤ_[p]) (padicLift z hz) =
      toPadic p a b z := by ext <;> rfl

/-- `toPadic p a b z` lies in the image of `QuadraticAlgebra ℤ_[p] a b` iff $z$ is $p$-integral. -/
theorem mem_range_mapRingHom_padicInt_iff {p : ℕ} [hp : Fact p.Prime] {a b : ℤ}
    (z : QuadraticAlgebra ℚ a b) :
    toPadic p a b z ∈
        Set.range (mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (a : ℤ_[p]) (b : ℤ_[p])) ↔
      IsModIntegral p z := by
  constructor
  · rintro ⟨w, hw⟩
    have hre : ((w.re : ℤ_[p]) : ℚ_[p]) = (z.re : ℚ_[p]) := congrArg re hw
    have him : ((w.im : ℤ_[p]) : ℚ_[p]) = (z.im : ℚ_[p]) := congrArg im hw
    exact ⟨(PadicInt.norm_natCast_eq_one_iff.mp (PadicInt.isUnit_iff.mp
        (PadicInt.isUnit_den z.re (by rw [← hre]; exact PadicInt.norm_le_one w.re)))).symm,
      (PadicInt.norm_natCast_eq_one_iff.mp (PadicInt.isUnit_iff.mp
        (PadicInt.isUnit_den z.im (by rw [← him]; exact PadicInt.norm_le_one w.im)))).symm⟩
  · intro hz; exact ⟨padicLift z hz, mapRingHom_padicLift z hz⟩

private lemma rat_qModEq_prime_pow_iff_dvd_padicInt {p r : ℕ} [hp : Fact p.Prime]
    {x y : ℚ} (hx : ‖(x : ℚ_[p])‖ ≤ 1) (hy : ‖(y : ℚ_[p])‖ ≤ 1) :
    Rat.QModEq (p ^ r) x y ↔ (p : ℤ_[p]) ^ r ∣ (⟨(x : ℚ_[p]), hx⟩ - ⟨(y : ℚ_[p]), hy⟩) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [Rat.qModEq_iff]
  · rw [Rat.qModEq_prime_pow_iff_padicValRat (Nat.pos_of_ne_zero hr0),
      ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    have hcoe : ((⟨(x : ℚ_[p]), hx⟩ - ⟨(y : ℚ_[p]), hy⟩ : ℤ_[p]) : ℚ_[p]) =
        ((x - y : ℚ) : ℚ_[p]) := rfl
    rw [PadicInt.norm_def, hcoe]
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have hdP : ((x - y : ℚ) : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
      rw [Padic.norm_eq_zpow_neg_valuation hdP, Padic.valuation_ratCast,
        zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt), neg_le_neg_iff]
      simp [hne]

/-- For $p$-integral $x, y$, `QModEq (p ^ r) x y` holds iff
`(p : QuadraticAlgebra ℤ_[p] a b) ^ r ∣ padicLift x hx - padicLift y hy`. -/
theorem qModEq_prime_pow_iff_dvd_padicLift {p r : ℕ} [Fact p.Prime] {a b : ℤ}
    {x y : QuadraticAlgebra ℚ a b} (hx : IsModIntegral p x) (hy : IsModIntegral p y) :
    QModEq (p ^ r) x y ↔
      (p : QuadraticAlgebra ℤ_[p] a b) ^ r ∣ padicLift x hx - padicLift y hy := by
  rw [qModEq_iff, pow_p_dvd_padicInt_iff, re_sub, im_sub]
  exact and_congr (rat_qModEq_prime_pow_iff_dvd_padicInt _ _)
    (rat_qModEq_prime_pow_iff_dvd_padicInt _ _)

/-- Canonical ring isomorphism `QuadraticAlgebra ℤ (-1) 0 ≃+* GaussianInt`. -/
@[expose] def gaussianIntEquiv : QuadraticAlgebra ℤ (-1) 0 ≃+* GaussianInt where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' z w := Zsqrtd.ext (by simp) (by simp)
  map_add' _ _ := rfl

@[simp, grind =] theorem re_gaussianIntEquiv (z : QuadraticAlgebra ℤ (-1) 0) :
    (gaussianIntEquiv z).re = z.re := rfl

@[simp, grind =] theorem im_gaussianIntEquiv (z : QuadraticAlgebra ℤ (-1) 0) :
    (gaussianIntEquiv z).im = z.im := rfl

@[simp, grind =] theorem re_gaussianIntEquiv_symm (z : GaussianInt) :
    (gaussianIntEquiv.symm z).re = z.re := rfl

@[simp, grind =] theorem im_gaussianIntEquiv_symm (z : GaussianInt) :
    (gaussianIntEquiv.symm z).im = z.im := rfl

@[simp] theorem gaussianIntEquiv_omega :
    gaussianIntEquiv (ω : QuadraticAlgebra ℤ (-1) 0) = ⟨0, 1⟩ := rfl

/-- Canonical ring embedding `QuadraticAlgebra ℚ (-1) 0 →+* ℂ` sending `ω` to `Complex.I`. -/
@[expose] noncomputable def toComplex : QuadraticAlgebra ℚ (-1) 0 →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' z w := by
    apply Complex.ext
    · simp; ring
    · simp
  map_zero' := by simp
  map_add' z w := by apply Complex.ext <;> simp

theorem toComplex_apply (z : QuadraticAlgebra ℚ (-1) 0) :
    toComplex z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := rfl

@[simp, grind =] theorem re_toComplex (z : QuadraticAlgebra ℚ (-1) 0) :
    (toComplex z).re = (z.re : ℝ) := by simp [toComplex_apply]

@[simp, grind =] theorem im_toComplex (z : QuadraticAlgebra ℚ (-1) 0) :
    (toComplex z).im = (z.im : ℝ) := by simp [toComplex_apply]

@[simp] theorem toComplex_omega : toComplex (ω : QuadraticAlgebra ℚ (-1) 0) = Complex.I := by
  simp [toComplex_apply]

/-- Injectivity of the complex embedding `QuadraticAlgebra.toComplex`. -/
theorem toComplex_injective : Function.Injective toComplex := fun x y h ↦ by
  ext
  · exact Rat.cast_injective (α := ℝ) (by simpa using congrArg Complex.re h)
  · exact Rat.cast_injective (α := ℝ) (by simpa using congrArg Complex.im h)

end PadicLiftAndGaussianBridge

end QuadraticAlgebra

namespace GaussianInt

/-- `GaussianInt.toComplex` agrees with `QuadraticAlgebra.toComplex` across
`QuadraticAlgebra.gaussianIntEquiv`. -/
theorem toComplex_gaussianIntEquiv (z : QuadraticAlgebra ℤ (-1) 0) :
    GaussianInt.toComplex (QuadraticAlgebra.gaussianIntEquiv z) =
      QuadraticAlgebra.toComplex (QuadraticAlgebra.mapRingHom (Int.castRingHom ℚ) (-1) 0 z) := by
  have hre : (QuadraticAlgebra.mapRingHom (Int.castRingHom ℚ) (-1) 0 z).re = (z.re : ℚ) := rfl
  have him : (QuadraticAlgebra.mapRingHom (Int.castRingHom ℚ) (-1) 0 z).im = (z.im : ℚ) := rfl
  rw [GaussianInt.toComplex_def]
  dsimp only [QuadraticAlgebra.toComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hre, him]; simp

end GaussianInt

/-! ### 4. General Ring-Theoretic 3rd-Order Symmetric Product Expansion -/

namespace Finset

/-- Third-order symmetric product expansion in any commutative ring $R$ with `Invertible (2 : R)`.
-/
theorem exists_prod_one_add_pow_mul_sub_eq {ι R : Type*} [CommRing R] [Invertible (2 : R)]
    (p : R) (k : ℕ) (t : R) (s : Finset ι) (a : ι → R) :
    ∃ w : R,
      ∏ z ∈ s, (1 + p ^ k * t * a z) -
        (1 + p ^ k * t * (∑ z ∈ s, a z) +
          ⅟2 * p ^ (2 * k) * t ^ 2 * ((∑ z ∈ s, a z) ^ 2 - ∑ z ∈ s, a z ^ 2)) =
        p ^ (3 * k) * w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨w, hw⟩ := ih
    have hprod : ∏ z ∈ s, (1 + p ^ k * t * a z) =
        p ^ (3 * k) * w + (1 + p ^ k * t * (∑ z ∈ s, a z) +
          ⅟2 * p ^ (2 * k) * t ^ 2 * ((∑ z ∈ s, a z) ^ 2 - ∑ z ∈ s, a z ^ 2)) :=
      eq_add_of_sub_eq hw
    have hp2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
    have hp3k : p ^ (3 * k) = p ^ k * p ^ (2 * k) := by
      rw [show 3 * k = k + 2 * k by omega, pow_add]
    have htwo : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
    refine ⟨⅟2 * t ^ 3 * a j * ((∑ z ∈ s, a z) ^ 2 - ∑ z ∈ s, a z ^ 2) +
      (1 + p ^ k * t * a j) * w, ?_⟩
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, hprod, hp3k, hp2k]
    linear_combination (t ^ 2 * a j * (∑ z ∈ s, a z) * p ^ k * p ^ k) * (-htwo)

end Finset

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace QuadraticAlgebra

local instance instFactPrimeFiveWitness : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance instFactPrimeSevenWitness : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Positive inertness witness at $p = 7, a = -1, b = 0$. -/
theorem inert_seven_neg_one_zero_witness :
    IsField (QuadraticAlgebra (ZMod 7) (-1) 0) ∧ IsField (QuadraticAlgebra ℚ_[7] (-1) 0) ∧
    (let hf := isField_padic_neg_one_zero_of_mod_four_eq_three (p := 7) (by decide)
     let _ := padicFieldOfIsField 7 hf; let _ := padicValuativeRel 7 hf
     let _ := padicTopologicalSpace 7 hf; let _ := padicValuativeExtension 7 hf
     let _ := padicIsNonarchimedeanLocalField 7 hf
     TauCeti.IsUnramified ℚ_[7] (QuadraticAlgebra ℚ_[7] (-1) 0)) ∧
    IsUnit (⟨2, 3⟩ : QuadraticAlgebra ℤ_[7] (-1) 0) ∧
    ¬ IsUnit (⟨7, 14⟩ : QuadraticAlgebra ℤ_[7] (-1) 0) := by
  have h7mod : (7 : ℕ) % 4 = 3 := by decide
  refine ⟨isField_zmod_neg_one_zero_of_mod_four_eq_three h7mod,
    isField_padic_neg_one_zero_of_mod_four_eq_three h7mod,
    isUnramified_padic_neg_one_zero_of_mod_four_eq_three 7 h7mod, ?_, ?_⟩
  · rw [isUnit_padicInt_neg_one_zero_iff h7mod]; rintro ⟨h1, _⟩
    have hd : (7 : ℤ) ∣ 2 := by simpa using (PadicInt.pow_p_dvd_int_iff (p := 7) 1 2).mp h1
    omega
  · rw [isUnit_padicInt_neg_one_zero_iff h7mod, not_not]; exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩

/-- Negative non-inert witness at $p = 5, a = -1, b = 0$. -/
theorem not_inert_five_neg_one_zero_witness :
    legendreSym 5 (discr (-1 : ℤ) 0) ≠ -1 ∧
    ¬ IsField (QuadraticAlgebra (ZMod 5) (-1) 0) ∧
    ¬ IsField (QuadraticAlgebra ℚ_[5] (-1) 0) := by
  have h5_discr : IsSquare (discr (-1 : ZMod 5) 0) := ⟨1, by rw [discr_def]; decide⟩
  have h5_padic_neg_one : IsSquare (-1 : ℚ_[5]) := by
    let F : Polynomial ℤ := Polynomial.X ^ 2 + 1
    have hnorm : ‖Polynomial.aeval (2 : ℤ_[5]) F‖ <
        ‖Polynomial.aeval (2 : ℤ_[5]) F.derivative‖ ^ 2 := by
      have hf : Polynomial.aeval (2 : ℤ_[5]) F = ((5 : ℕ) : ℤ_[5]) := by simp [F]; norm_num
      have hdf : Polynomial.aeval (2 : ℤ_[5]) F.derivative = ((4 : ℕ) : ℤ_[5]) := by
        simp [F, map_ofNat]; norm_num
      rw [hf, hdf, PadicInt.norm_p, PadicInt.norm_natCast_eq_one_iff.mpr (by decide)]; norm_num
    obtain ⟨s, hs, -, -⟩ := hensels_lemma hnorm
    refine ⟨(s : ℚ_[5]), ?_⟩
    have hs' : (s : ℚ_[5]) ^ 2 + 1 = 0 := by
      have h1 : Polynomial.aeval s F = s ^ 2 + 1 := by simp [F]
      rw [hs] at h1; simpa using congrArg (PadicInt.Coe.ringHom (p := 5)) h1.symm
    rw [← sq]; linear_combination -hs'
  have h5_padic_discr : IsSquare (discr (-1 : ℚ_[5]) 0) := by
    obtain ⟨s, hs⟩ := h5_padic_neg_one
    refine ⟨2 * s, ?_⟩; rw [discr_def]; linear_combination 4 * hs
  have : NeZero (2 : ZMod 5) := ⟨by decide⟩
  refine ⟨?_, isField_iff_not_isSquare_discr.not.mpr (not_not.mpr h5_discr),
    isField_iff_not_isSquare_discr.not.mpr (not_not.mpr h5_padic_discr)⟩
  rw [ne_eq, legendreSym.eq_neg_one_iff 5, not_not]; simpa [discr_def] using h5_discr

/-- Non-vacuity witness for `QuadraticAlgebra.IsModIntegral` and `QuadraticAlgebra.QModEq` over
`QuadraticAlgebra ℚ (-1) 0`. -/
theorem exists_isModIntegral_and_not_isModIntegral :
    (∃ z : QuadraticAlgebra ℚ (-1) 0, IsModIntegral 7 z ∧
      z.re ∉ Set.range (Int.cast : ℤ → ℚ) ∧ z.im ∉ Set.range (Int.cast : ℤ → ℚ)) ∧
    (∃ w : QuadraticAlgebra ℚ (-1) 0, ¬ IsModIntegral 7 w) ∧
    (∃ x y : QuadraticAlgebra ℚ (-1) 0, x ≠ y ∧ QModEq 49 x y) := by
  refine ⟨⟨⟨1 / 2, 1 / 3⟩, by norm_num [IsModIntegral], ?_, ?_⟩,
    ⟨⟨1 / 7, 1⟩, by norm_num [IsModIntegral]⟩,
    ⟨⟨1 / 2, 1 / 3⟩, ⟨99 / 2, -293 / 3⟩, by norm_num [QuadraticAlgebra.ext_iff],
      by norm_num [QModEq, Rat.qModEq_iff]⟩⟩
  · rintro ⟨n, hn⟩; dsimp only at hn
    have : n * 2 = 1 := by exact_mod_cast (by linarith : (n : ℚ) * 2 = 1)
    omega
  · rintro ⟨n, hn⟩; dsimp only at hn
    have : n * 3 = 1 := by exact_mod_cast (by linarith : (n : ℚ) * 3 = 1)
    omega

end QuadraticAlgebra
