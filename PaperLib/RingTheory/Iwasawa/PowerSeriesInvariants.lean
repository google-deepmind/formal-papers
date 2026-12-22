/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Power-Series Iwasawa Invariants, Divisibility Rigidity, and Congruence Stability

This module develops the module-theoretic power-series $\mu$- and $\lambda$-invariants, divisibility
rigidity and integral descent criteria, and modulo-$(\varpi^m)$ congruence stability of invariants
and characteristic generators over discrete valuation rings $O$ and Iwasawa algebras
$\Lambda = O\llbracket X \rrbracket$:

1. **Power-series $\mu$- and $\lambda$-invariants (`seriesMu`, `seriesLambda`)**:
   Defined directly via `TauCeti`'s canonical module invariants as
   `seriesMu O f := muInvariant O (O⟦X⟧ ⧸ Ideal.span {f})` and
   `seriesLambda O f := lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {f})`, bridged to
   `PowerSeries.muInvariant` and `PowerSeries.lambdaInvariant`, with full multiplicativity,
   associate/ideal invariance, divisibility monotonicity, uniformizer-power divisibility
   `(C ϖ) ^ k ∣ f ↔ k ≤ seriesMu O f`, and—over a complete discrete valuation ring—the fundamental
   factorization `Associated f ((C ϖ) ^ seriesMu O f * (charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧))`
   and unit criterion `IsUnit f ↔ seriesMu O f = 0 ∧ seriesLambda O f = 0`.
2. **Iwasawa divisibility rigidity and integral descent**:
   Product divisibility rigidity (`associated_of_mul_associated_of_dvd`) in cancellative
   commutative monoids with zero, constant-coefficient divisibility rigidity
   (`associated_of_dvd_of_associated_constantCoeff`) over arbitrary integral domains, integral
   descent from $O\llbracket X \rrbracket[1/\varpi]$ (`dvd_of_dvd_C_pow_mul_of_seriesMu_le`) over
   arbitrary discrete valuation rings, and $(\mu, \lambda)$-equality divisibility rigidity
   (`associated_of_dvd_of_seriesMu_eq_of_seriesLambda_eq`) over complete discrete valuation rings,
   each accompanied by `Ideal.span` counterparts.
3. **Congruence stability of $(\mu, \lambda)$ and characteristic generators modulo $(\varpi^m)$**:
   Coefficient-valuation stability (`seriesMu_eq_and_seriesLambda_eq_of_sub_mem_span_C_pow`) when
   `f - g ∈ Ideal.span {(C ϖ) ^ m}` and `seriesMu O f < m`; base change of Fitting ideals to
   `M ⧸ (I • ⊤)` together with local-ring unit lifting for principal ideals congruent modulo `I`;
   and congruence of characteristic ideal generators
   (`exists_charGen_sub_mem_span_C_pow_of_quotSMulTop_equiv`) and $(\mu, \lambda)$-invariance
   (`muInvariant_eq_and_lambdaInvariant_eq_of_quotSMulTop_equiv`) for finitely generated torsion
   pseudo-null-free $O\llbracket X \rrbracket$-modules with isomorphic reductions modulo
   `(C ϖ) ^ m • ⊤`.
4. **Concrete `[Nontrivial]` witnesses and hypothesis-sharpness counterexamples over
   $\mathbb{Z}_p\llbracket X \rrbracket$**:
   Explicit positive witnesses for every theorem family together with sharpness counterexamples at
   `m = seriesMu ℤ_[p] f` (`f = C p`, `g = C p * X`, `m = 1`), at vanishing constant term
   (`f = 1, g = X` and `f = X, g = X ^ 2`), and when the $\mu$-invariant bound in integral descent
   is omitted (`f = C p`, `g = X`, `k = 1`).

## Main declarations

- `TauCeti.Iwasawa.seriesMu`, `TauCeti.Iwasawa.seriesLambda`,
  `TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant`,
  `TauCeti.Iwasawa.C_pow_dvd_iff_le_seriesMu`, `TauCeti.Iwasawa.seriesMu_mul`,
  `TauCeti.Iwasawa.seriesLambda_mul`, `TauCeti.Iwasawa.associated_C_pow_seriesMu_mul_charPoly`,
  `TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant`,
  `TauCeti.Iwasawa.isUnit_iff_seriesMu_eq_zero_and_seriesLambda_eq_zero`.
- `TauCeti.Iwasawa.associated_of_mul_associated_of_dvd`,
  `TauCeti.Iwasawa.span_eq_of_mul_span_eq_of_le`,
  `TauCeti.Iwasawa.associated_of_dvd_of_associated_constantCoeff`,
  `TauCeti.Iwasawa.span_eq_of_dvd_of_associated_constantCoeff`,
  `TauCeti.Iwasawa.dvd_of_dvd_C_pow_mul_of_seriesMu_le`,
  `TauCeti.Iwasawa.associated_of_dvd_of_seriesMu_eq_of_seriesLambda_eq`,
  `TauCeti.Iwasawa.span_eq_of_dvd_of_seriesMu_eq_of_seriesLambda_eq`.
- `TauCeti.Iwasawa.seriesMu_eq_and_seriesLambda_eq_of_sub_mem_span_C_pow`,
  `TauCeti.Iwasawa.fittingIdeal_quotient_smul_top`,
  `TauCeti.Iwasawa.exists_unit_mul_sub_mem_of_span_sup_eq`,
  `TauCeti.Iwasawa.exists_charGen_sub_mem_of_quotient_smul_top_equiv`,
  `TauCeti.Iwasawa.exists_charGen_sub_mem_span_C_pow_of_quotSMulTop_equiv`,
  `TauCeti.Iwasawa.muInvariant_eq_and_lambdaInvariant_eq_of_quotSMulTop_equiv`.
- `TauCeti.Iwasawa.seriesMu_and_seriesLambda_padic_witness`,
  `TauCeti.Iwasawa.associated_of_dvd_of_associated_constantCoeff_padic_witness`,
  `TauCeti.Iwasawa.dvd_of_dvd_C_pow_mul_of_seriesMu_le_padic_witness`,
  `TauCeti.Iwasawa.seriesMu_eq_and_seriesLambda_eq_padic_witness`,
  `TauCeti.Iwasawa.exists_charGen_sub_mem_span_C_pow_padic_witness`,
  `TauCeti.Iwasawa.seriesLambda_ne_of_sub_mem_span_C_pow_counterexample`,
  `TauCeti.Iwasawa.not_associated_one_X_padic`,
  `TauCeti.Iwasawa.not_associated_X_X_sq_padic`,
  `TauCeti.Iwasawa.not_dvd_of_dvd_C_pow_mul_counterexample`.

## References

* Francesc Castella, Giada Grossi, Christopher Skinner, *Mazur's main conjecture at Eisenstein
  primes*, arXiv:2303.04373 (2023) (source licensed under CC BY 4.0).
-/

public section

open IsDiscreteValuationRing IsLocalRing PowerSeries
open scoped Pointwise Polynomial PowerSeries TensorProduct

namespace TauCeti.Iwasawa

/-! ### 1. Power-series $\mu$- and $\lambda$-invariants -/

section Defs

/-- The module-theoretic Iwasawa $\mu$-invariant of a formal power series $f \in O\llbracket X
\rrbracket$ over a discrete valuation ring $O$, defined as the $\mu$-invariant of the cyclic
quotient $O\llbracket X \rrbracket / (f)$. -/
noncomputable def seriesMu (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (f : O⟦X⟧) : ℕ :=
  muInvariant O (O⟦X⟧ ⧸ Ideal.span {f})

/-- The module-theoretic Iwasawa $\lambda$-invariant of a formal power series
$f \in O\llbracket X \rrbracket$ over a local ring $O$, defined as the $\lambda$-invariant of the
cyclic quotient $O\llbracket X \rrbracket / (f)$. -/
noncomputable def seriesLambda (O : Type*) [CommRing O] [IsLocalRing O] (f : O⟦X⟧) : ℕ :=
  lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {f})

end Defs

section SeriesLambdaLocal

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- Definitional expansion of `TauCeti.Iwasawa.seriesLambda`. -/
theorem seriesLambda_def (f : O⟦X⟧) :
    seriesLambda O f = lambdaInvariant O (O⟦X⟧ ⧸ Ideal.span {f}) :=
  (rfl)

/-- Every unit $f \in O\llbracket X \rrbracket^\times$ has $\lambda$-invariant $0$. -/
theorem seriesLambda_of_isUnit {f : O⟦X⟧} (hf : IsUnit f) : seriesLambda O f = 0 := by
  have : Subsingleton (O⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hf)
  rw [seriesLambda_def, lambdaInvariant_of_subsingleton]

@[simp, grind =]
theorem seriesLambda_one : seriesLambda O (1 : O⟦X⟧) = 0 :=
  seriesLambda_of_isUnit isUnit_one

/-- Two power series generating the same principal ideal have equal $\lambda$-invariants. -/
theorem seriesLambda_eq_of_span_eq {f g : O⟦X⟧} (h : Ideal.span {f} = Ideal.span {g}) :
    seriesLambda O f = seriesLambda O g := by
  rw [seriesLambda_def, seriesLambda_def]
  exact (Submodule.quotEquivOfEq _ _ h).lambdaInvariant_eq

/-- Associated power series have equal $\lambda$-invariants. -/
theorem seriesLambda_associated {f g : O⟦X⟧} (h : Associated f g) :
    seriesLambda O f = seriesLambda O g := by
  obtain ⟨u, rfl⟩ := h
  exact seriesLambda_eq_of_span_eq (Ideal.span_singleton_mul_right_unit u.isUnit f).symm

@[simp, grind =]
theorem seriesLambda_zero [IsDomain O] : seriesLambda O (0 : O⟦X⟧) = 0 := by
  rw [seriesLambda_def]
  let e : (O⟦X⟧ ⧸ Ideal.span {(0 : O⟦X⟧)}) ≃ₗ[O⟦X⟧] O⟦X⟧ :=
    (Submodule.quotEquivOfEq _ _ Ideal.span_singleton_zero).trans
      (Submodule.quotEquivOfEqBot ⊥ rfl)
  rw [e.lambdaInvariant_eq, lambdaInvariant_eq_zero_of_isTorsionFree]

/-- Over a Noetherian local integral domain $O$, the characteristic polynomial of
$O\llbracket X \rrbracket / (f g)$ for nonzero $f, g$ equals the product of the characteristic
polynomials of $O\llbracket X \rrbracket / (f)$ and $O\llbracket X \rrbracket / (g)$. -/
theorem charPoly_quotient_span_singleton_mul [IsDomain O] [IsNoetherianRing O] {f g : O⟦X⟧}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    charPoly O (O⟦X⟧ ⧸ Ideal.span {f * g}) =
      charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) * charPoly O (O⟦X⟧ ⧸ Ideal.span {g}) := by
  have hf₀ : f ∈ nonZeroDivisors O⟦X⟧ := mem_nonZeroDivisors_of_ne_zero hf
  have hg₀ : g ∈ nonZeroDivisors O⟦X⟧ := mem_nonZeroDivisors_of_ne_zero hg
  have hfg₀ : f * g ∈ nonZeroDivisors O⟦X⟧ := mul_mem hf₀ hg₀
  have htf : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f) hf₀
  have htg : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self g) hg₀
  have htfg : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f * g}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self (f * g)) hfg₀
  rw [charPoly_eq_prod_charDivisor htfg, charPoly_eq_prod_charDivisor htf,
    charPoly_eq_prod_charDivisor htg, charDivisor_quotient_span_singleton_mul hf₀ hg₀,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _)]

/-- Over a Noetherian local integral domain $O$ (in particular any discrete valuation ring),
`seriesLambda` is additive on products of nonzero formal power series. -/
theorem seriesLambda_mul [IsDomain O] [IsNoetherianRing O] {f g : O⟦X⟧}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    seriesLambda O (f * g) = seriesLambda O f + seriesLambda O g := by
  rw [seriesLambda_def, seriesLambda_def, seriesLambda_def, lambdaInvariant_def,
    lambdaInvariant_def, lambdaInvariant_def, charPoly_quotient_span_singleton_mul hf hg,
    monic_charPoly.natDegree_mul monic_charPoly]

/-- Over a Noetherian local integral domain $O$, if $f \mid g$ and $g \neq 0$, then
`seriesLambda O f ≤ seriesLambda O g`. -/
theorem seriesLambda_le_of_dvd [IsDomain O] [IsNoetherianRing O] {f g : O⟦X⟧}
    (hdvd : f ∣ g) (hg : g ≠ 0) :
    seriesLambda O f ≤ seriesLambda O g := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [seriesLambda_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact Nat.le_add_right _ _

end SeriesLambdaLocal

section SeriesMuDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Definitional expansion of `TauCeti.Iwasawa.seriesMu`. -/
theorem seriesMu_def (f : O⟦X⟧) :
    seriesMu O f = muInvariant O (O⟦X⟧ ⧸ Ideal.span {f}) :=
  (rfl)

@[simp, grind =]
theorem seriesMu_zero : seriesMu O (0 : O⟦X⟧) = 0 := by
  rw [seriesMu_def]
  let e : (O⟦X⟧ ⧸ Ideal.span {(0 : O⟦X⟧)}) ≃ₗ[O⟦X⟧] O⟦X⟧ :=
    (Submodule.quotEquivOfEq _ _ Ideal.span_singleton_zero).trans
      (Submodule.quotEquivOfEqBot ⊥ rfl)
  rw [e.muInvariant_eq, muInvariant_eq_zero_of_isTorsionFree]

/-- Every unit $f \in O\llbracket X \rrbracket^\times$ has $\mu$-invariant $0$. -/
theorem seriesMu_of_isUnit {f : O⟦X⟧} (hf : IsUnit f) : seriesMu O f = 0 := by
  have : Subsingleton (O⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hf)
  rw [seriesMu_def, muInvariant_def, charDivisor_of_subsingleton, FunLike.coe_zero, Pi.zero_apply]

@[simp, grind =]
theorem seriesMu_one : seriesMu O (1 : O⟦X⟧) = 0 :=
  seriesMu_of_isUnit isUnit_one

/-- Two power series generating the same principal ideal have equal $\mu$-invariants. -/
theorem seriesMu_eq_of_span_eq {f g : O⟦X⟧} (h : Ideal.span {f} = Ideal.span {g}) :
    seriesMu O f = seriesMu O g := by
  rw [seriesMu_def, seriesMu_def]
  exact (Submodule.quotEquivOfEq _ _ h).muInvariant_eq

/-- Associated power series have equal $\mu$-invariants. -/
theorem seriesMu_associated {f g : O⟦X⟧} (h : Associated f g) :
    seriesMu O f = seriesMu O g :=
  seriesMu_eq_of_span_eq (Ideal.span_singleton_eq_span_singleton.mpr h)

/-- For a uniformizer $\varpi$ of $O$ and every $m \in \mathbb{N}$,
`seriesMu O ((C ϖ) ^ m) = m`. -/
theorem seriesMu_C_pow {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ) :
    seriesMu O ((C ϖ : O⟦X⟧) ^ m) = m := by
  rw [seriesMu_def, ← map_pow, muInvariant_quotient_span_C_pow hϖ m]

/-- For a uniformizer $\varpi$ of $O$ and every $m \in \mathbb{N}$,
`seriesLambda O ((C ϖ) ^ m) = 0`. -/
theorem seriesLambda_C_pow {ϖ : O} (hϖ : Irreducible ϖ) (m : ℕ) :
    seriesLambda O ((C ϖ : O⟦X⟧) ^ m) = 0 := by
  rw [seriesLambda_def, ← map_pow, lambdaInvariant_quotient_span_C_pow hϖ m]

/-- Over a discrete valuation ring $O$, `seriesMu` is additive on products of nonzero formal power
series. -/
theorem seriesMu_mul {f g : O⟦X⟧} (hf : f ≠ 0) (hg : g ≠ 0) :
    seriesMu O (f * g) = seriesMu O f + seriesMu O g := by
  have hf₀ : f ∈ nonZeroDivisors O⟦X⟧ := mem_nonZeroDivisors_of_ne_zero hf
  have hg₀ : g ∈ nonZeroDivisors O⟦X⟧ := mem_nonZeroDivisors_of_ne_zero hg
  have htf : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f) hf₀
  have htg : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self g) hg₀
  have htfg : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f * g}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self (f * g)) (mul_mem hf₀ hg₀)
  rw [seriesMu_def, seriesMu_def, seriesMu_def, muInvariant_eq_charDivisor htfg,
    muInvariant_eq_charDivisor htf, muInvariant_eq_charDivisor htg,
    charDivisor_quotient_span_singleton_mul hf₀ hg₀, add_apply]

/-- Over a discrete valuation ring $O$, if $f \mid g$ and $g \neq 0$, then
`seriesMu O f ≤ seriesMu O g`. -/
theorem seriesMu_le_of_dvd {f g : O⟦X⟧} (hdvd : f ∣ g) (hg : g ≠ 0) :
    seriesMu O f ≤ seriesMu O g := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [seriesMu_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact Nat.le_add_right _ _

/-- **Bridge between module and coefficient $\mu$-invariants**: for every nonzero
$f \in O\llbracket X \rrbracket$ over a discrete valuation ring $O$, `(seriesMu O f : ℕ∞)` agrees
with `PowerSeries.muInvariant f = ⨅ n, addVal O (coeff n f)`. -/
theorem coe_seriesMu_eq_powerSeries_muInvariant {f : O⟦X⟧} (hf : f ≠ 0) :
    (seriesMu O f : ℕ∞) = f.muInvariant := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨m, g, hfm, hg0, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hf
  have hCm : (C (ϖ ^ m) : O⟦X⟧) ≠ 0 := left_ne_zero_of_mul hf
  have hg : g ≠ 0 := right_ne_zero_of_mul hf
  have hg_not_le : ¬ Ideal.span {g} ≤ (verticalPrime O).asIdeal := fun hle ↦ by
    have hmem := hle (Ideal.mem_span_singleton_self g)
    rw [mem_verticalPrime_iff] at hmem
    refine (PowerSeries.muInvariant_eq_zero_iff.mp hg0) ?_
    ext n
    rw [coeff_map, map_zero, residue_eq_zero_iff]
    exact hmem n
  have hg_mu : seriesMu O g = 0 := muInvariant_quotient_eq_zero hg_not_le
  have h1 : seriesMu O (C (ϖ ^ m) * g) = m := by
    rw [seriesMu_mul hCm hg, map_pow, seriesMu_C_pow hϖ m, hg_mu, add_zero]
  rw [h1, hfm]

/-- For every $f \in O\llbracket X \rrbracket$ (including $f = 0$), `seriesMu O f` equals
`f.muInvariant.toNat`. -/
theorem seriesMu_eq_toNat_powerSeries_muInvariant (f : O⟦X⟧) :
    seriesMu O f = f.muInvariant.toNat := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [← coe_seriesMu_eq_powerSeries_muInvariant hf, ENat.toNat_natCast]

/-- **Uniformizer-power divisibility criterion**: over a discrete valuation ring $O$ with
uniformizer $\varpi$, for every nonzero $f \in O\llbracket X \rrbracket$ and $k \in \mathbb{N}$,
`(C ϖ) ^ k ∣ f` if and only if `k ≤ seriesMu O f`. -/
theorem C_pow_dvd_iff_le_seriesMu {ϖ : O} (hϖ : Irreducible ϖ) {f : O⟦X⟧} (hf : f ≠ 0)
    {k : ℕ} :
    (C ϖ : O⟦X⟧) ^ k ∣ f ↔ k ≤ seriesMu O f := by
  rw [← map_pow, PowerSeries.C_pow_dvd_iff_le_muInvariant hϖ,
    ← coe_seriesMu_eq_powerSeries_muInvariant hf, Nat.cast_le]

end SeriesMuDVR

section CompleteDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- Over a complete discrete valuation ring $O$ with uniformizer $\varpi$, every nonzero
$f \in O\llbracket X \rrbracket$ generates the same principal ideal as
`(C ϖ) ^ seriesMu O f * charPoly O (O⟦X⟧ ⧸ Ideal.span {f})`. -/
theorem span_eq_span_C_pow_seriesMu_mul_charPoly {ϖ : O} (hϖ : Irreducible ϖ) {f : O⟦X⟧}
    (hf : f ≠ 0) :
    Ideal.span {f} =
      Ideal.span {(C ϖ : O⟦X⟧) ^ seriesMu O f * (charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧)} := by
  have hM : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf)
  refine (charIdeal_quotient_span_singleton hf).symm.trans ?_
  rw [charIdeal_eq_span_C_pow_mul_charPoly hϖ hM, map_pow, seriesMu_def]

/-- **Fundamental factorization of a formal power series**: over a complete discrete valuation ring
$O$ with uniformizer $\varpi$, every nonzero $f \in O\llbracket X \rrbracket$ is associated to
`(C ϖ) ^ seriesMu O f * charPoly O (O⟦X⟧ ⧸ Ideal.span {f})`. -/
theorem associated_C_pow_seriesMu_mul_charPoly {ϖ : O} (hϖ : Irreducible ϖ) {f : O⟦X⟧}
    (hf : f ≠ 0) :
    Associated f ((C ϖ : O⟦X⟧) ^ seriesMu O f * (charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧)) :=
  Ideal.span_singleton_eq_span_singleton.mp (span_eq_span_C_pow_seriesMu_mul_charPoly hϖ hf)

/-- **Identification of `charPoly` with the Weierstrass distinguished polynomial**: over a complete
discrete valuation ring $O$ with uniformizer $\varpi$, if
`f = C (ϖ ^ m) * u * P` for $m \in \mathbb{N}$, $u \in O\llbracket X \rrbracket^\times$, and a
polynomial $P \in O[X]$ distinguished at $\mathfrak{m}_O$, then
`charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) = P`. -/
theorem charPoly_quotient_span_singleton_eq_of_weierstrass {ϖ : O} (hϖ : Irreducible ϖ)
    {m : ℕ} {u : O⟦X⟧ˣ} {P : O[X]} (hP : P.IsDistinguishedAt (maximalIdeal O)) :
    charPoly O (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m) * (u : O⟦X⟧) * (P : O⟦X⟧)}) = P := by
  set f : O⟦X⟧ := C (ϖ ^ m) * (u : O⟦X⟧) * (P : O⟦X⟧)
  have hf : f ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero ((map_ne_zero_iff C C_injective).mpr (pow_ne_zero m hϖ.ne_zero)) u.ne_zero)
      (Polynomial.coe_eq_zero_iff.not.mpr hP.monic.ne_zero)
  obtain ⟨v, hv⟩ := (associated_C_pow_seriesMu_mul_charPoly hϖ hf).symm
  have heq : C (ϖ ^ m) * (u : O⟦X⟧) * (P : O⟦X⟧) =
      C (ϖ ^ seriesMu O f) * (v : O⟦X⟧) * (charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧) := by
    calc C (ϖ ^ m) * (u : O⟦X⟧) * (P : O⟦X⟧)
      _ = f := rfl
      _ = (C ϖ : O⟦X⟧) ^ seriesMu O f * (charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧) * v := hv.symm
      _ = C (ϖ ^ seriesMu O f) * (v : O⟦X⟧) * (charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) : O⟦X⟧) := by
          rw [map_pow]; ring
  exact ((PowerSeries.C_pow_mul_unit_mul_inj hϖ hP isDistinguishedAt_charPoly).mp heq).2.2.symm

/-- **Bridge between module and coefficient $\lambda$-invariants**: over a complete discrete
valuation ring $O$, `seriesLambda O f` agrees unconditionally with `PowerSeries.lambdaInvariant f`
for every $f \in O\llbracket X \rrbracket$. -/
theorem seriesLambda_eq_powerSeries_lambdaInvariant (f : O⟦X⟧) :
    seriesLambda O f = f.lambdaInvariant := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
    obtain ⟨m, P, u, -, hdeg, hP, hfac⟩ := PowerSeries.exists_pow_mul_distinguished_mul_unit hϖ hf
    rw [seriesLambda_def, lambdaInvariant_def, hfac,
      charPoly_quotient_span_singleton_eq_of_weierstrass hϖ hP, hdeg, ← hfac]

/-- **Unit criterion via $(\mu, \lambda)$-invariants**: over a complete discrete valuation ring $O$,
a nonzero formal power series $f \in O\llbracket X \rrbracket$ is a unit if and only if
`seriesMu O f = 0` and `seriesLambda O f = 0`. -/
theorem isUnit_iff_seriesMu_eq_zero_and_seriesLambda_eq_zero {f : O⟦X⟧} (hf : f ≠ 0) :
    IsUnit f ↔ seriesMu O f = 0 ∧ seriesLambda O f = 0 := by
  refine ⟨fun hu ↦ ⟨seriesMu_of_isUnit hu, seriesLambda_of_isUnit hu⟩, fun ⟨hμ, hlam⟩ ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  have hassoc := associated_C_pow_seriesMu_mul_charPoly hϖ hf
  rw [seriesLambda_def, lambdaInvariant_def] at hlam
  have hchar : charPoly O (O⟦X⟧ ⧸ Ideal.span {f}) = 1 :=
    monic_charPoly.natDegree_eq_zero.mp hlam
  rw [hμ, pow_zero, one_mul, hchar, Polynomial.coe_one, associated_one_iff_isUnit] at hassoc
  exact hassoc

end CompleteDVR

/-! ### 2. Iwasawa divisibility rigidity and integral descent -/

section DivisibilityRigidity

/-- **Product divisibility rigidity**: in a commutative cancellative monoid with zero, if
$f_1 \mid g_1$, $f_2 \mid g_2$, $g_1 \neq 0$, $g_2 \neq 0$, and $f_1 f_2$ is associated to
$g_1 g_2$, then $f_1$ is associated to $g_1$ and $f_2$ is associated to $g_2$. -/
theorem associated_of_mul_associated_of_dvd {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]
    {f₁ g₁ f₂ g₂ : M} (h₁ : f₁ ∣ g₁) (h₂ : f₂ ∣ g₂) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hmul : Associated (f₁ * f₂) (g₁ * g₂)) :
    Associated f₁ g₁ ∧ Associated f₂ g₂ := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  have hf₁₂ : f₁ * f₂ ≠ 0 := mul_ne_zero (left_ne_zero_of_mul hg₁) (left_ne_zero_of_mul hg₂)
  rw [mul_mul_mul_comm] at hmul
  have hc : IsUnit (c₁ * c₂) := isUnit_of_associated_mul hmul.symm hf₁₂
  exact ⟨associated_mul_unit_right f₁ c₁ (isUnit_of_mul_isUnit_left hc),
    associated_mul_unit_right f₂ c₂ (isUnit_of_mul_isUnit_right hc)⟩

/-- Principal-ideal form of `associated_of_mul_associated_of_dvd` over an integral domain for
`Ideal.span {f₁ * f₂} = Ideal.span {g₁ * g₂}`. -/
theorem span_eq_of_span_mul_eq_of_dvd {R : Type*} [CommRing R] [IsDomain R] {f₁ g₁ f₂ g₂ : R}
    (h₁ : f₁ ∣ g₁) (h₂ : f₂ ∣ g₂) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hspan : Ideal.span {f₁ * f₂} = Ideal.span {g₁ * g₂}) :
    Ideal.span {f₁} = Ideal.span {g₁} ∧ Ideal.span {f₂} = Ideal.span {g₂} := by
  obtain ⟨ha₁, ha₂⟩ := associated_of_mul_associated_of_dvd h₁ h₂ hg₁ hg₂
    (Ideal.span_singleton_eq_span_singleton.mp hspan)
  exact ⟨Ideal.span_singleton_eq_span_singleton.mpr ha₁,
    Ideal.span_singleton_eq_span_singleton.mpr ha₂⟩

/-- Principal-ideal containment form of product divisibility rigidity over an integral domain: if
$(g_1) \le (f_1)$, $(g_2) \le (f_2)$, $g_1 \neq 0$, $g_2 \neq 0$, and
$(f_1)(f_2) = (g_1)(g_2)$, then $(f_1) = (g_1)$ and $(f_2) = (g_2)$. -/
theorem span_eq_of_mul_span_eq_of_le {R : Type*} [CommRing R] [IsDomain R] {f₁ g₁ f₂ g₂ : R}
    (h₁ : Ideal.span {g₁} ≤ Ideal.span {f₁}) (h₂ : Ideal.span {g₂} ≤ Ideal.span {f₂})
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hmul : Ideal.span {f₁} * Ideal.span {f₂} = Ideal.span {g₁} * Ideal.span {g₂}) :
    Ideal.span {f₁} = Ideal.span {g₁} ∧ Ideal.span {f₂} = Ideal.span {g₂} := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton] at hmul
  exact span_eq_of_span_mul_eq_of_dvd (Ideal.span_singleton_le_span_singleton.mp h₁)
    (Ideal.span_singleton_le_span_singleton.mp h₂) hg₁ hg₂ hmul

/-- **Constant-term divisibility rigidity** (Skinner–Urban criterion): over any integral domain $O$,
if $f \mid g$ in $O\llbracket X \rrbracket$, `constantCoeff g ≠ 0`, and `constantCoeff f` is
associated to `constantCoeff g` in $O$, then $f$ and $g$ are associated in
$O\llbracket X \rrbracket$. -/
theorem associated_of_dvd_of_associated_constantCoeff {O : Type*} [CommRing O] [IsDomain O]
    {f g : O⟦X⟧} (hdvd : f ∣ g) (hg : constantCoeff g ≠ 0)
    (hassoc : Associated (constantCoeff f) (constantCoeff g)) :
    Associated f g := by
  obtain ⟨h, rfl⟩ := hdvd
  rw [map_mul] at hg hassoc
  have hf0 : constantCoeff f ≠ 0 := left_ne_zero_of_mul hg
  have hh_unit : IsUnit h :=
    isUnit_iff_constantCoeff.mpr (isUnit_of_associated_mul hassoc.symm hf0)
  exact associated_mul_unit_right f h hh_unit

/-- Principal-ideal form of `associated_of_dvd_of_associated_constantCoeff`: over any integral
domain $O$, if $f \mid g$ in $O\llbracket X \rrbracket$, `constantCoeff g ≠ 0`, and
`Associated (constantCoeff f) (constantCoeff g)`, then `Ideal.span {f} = Ideal.span {g}`. -/
theorem span_eq_of_dvd_of_associated_constantCoeff {O : Type*} [CommRing O] [IsDomain O]
    {f g : O⟦X⟧} (hdvd : f ∣ g) (hg : constantCoeff g ≠ 0)
    (hassoc : Associated (constantCoeff f) (constantCoeff g)) :
    Ideal.span {f} = Ideal.span {g} :=
  Ideal.span_singleton_eq_span_singleton.mpr
    (associated_of_dvd_of_associated_constantCoeff hdvd hg hassoc)

private lemma dvd_of_dvd_prime_pow_mul {R : Type*} [CommRing R] [IsDomain R] {p f₀ g₀ : R}
    (hp : Prime p) (hndvd : ¬ p ∣ f₀) :
    ∀ k : ℕ, f₀ ∣ p ^ k * g₀ → f₀ ∣ g₀
  | 0, h => by simpa only [pow_zero, one_mul] using h
  | k + 1, ⟨q, hq⟩ => by
    have hp_fq : p ∣ f₀ * q := ⟨p ^ k * g₀, by rw [pow_succ'] at hq; linear_combination -hq⟩
    obtain ⟨q', rfl⟩ := (hp.dvd_or_dvd hp_fq).resolve_left hndvd
    have hq' : p ^ k * g₀ = f₀ * q' :=
      mul_left_cancel₀ hp.ne_zero (by rw [pow_succ'] at hq; linear_combination hq)
    exact dvd_of_dvd_prime_pow_mul hp hndvd k ⟨q', hq'⟩

/-- **Integral descent from $O\llbracket X \rrbracket[1/\varpi]$**: over a discrete valuation ring
$O$ with uniformizer $\varpi$, if $f \mid (C \varpi)^k g$ in $O\llbracket X \rrbracket$,
$g \neq 0$, and `seriesMu O f ≤ seriesMu O g`, then $f \mid g$ in $O\llbracket X \rrbracket$. -/
theorem dvd_of_dvd_C_pow_mul_of_seriesMu_le {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {f g : O⟦X⟧} {k : ℕ}
    (hdvd : f ∣ (C ϖ : O⟦X⟧) ^ k * g) (hg : g ≠ 0) (hμ : seriesMu O f ≤ seriesMu O g) :
    f ∣ g := by
  have hCϖ : Prime (C ϖ : O⟦X⟧) := prime_C_iff.mpr hϖ.prime
  have hf : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero k hCϖ.ne_zero) hg (zero_dvd_iff.mp hdvd)
  obtain ⟨m, f₀, hfm, hf₀_mu, hff₀⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hf
  have hm_eq : m = seriesMu O f :=
    Nat.cast_inj (R := ℕ∞) |>.mp (hfm.symm.trans (coe_seriesMu_eq_powerSeries_muInvariant hf).symm)
  obtain ⟨g₀, rfl⟩ := (C_pow_dvd_iff_le_seriesMu hϖ hg).mpr (hm_eq ▸ hμ)
  have hndvd : ¬ (C ϖ : O⟦X⟧) ∣ f₀ := by
    rw [C_dvd_iff_addVal_le_muInvariant, hf₀_mu, addVal_uniformizer hϖ]
    exact not_le_of_gt zero_lt_one
  have hpow_ne : (C ϖ : O⟦X⟧) ^ m ≠ 0 := pow_ne_zero m hCϖ.ne_zero
  have hf_eq : f = (C ϖ : O⟦X⟧) ^ m * f₀ := by rw [hff₀, map_pow]
  have hf₀_dvd : f₀ ∣ (C ϖ : O⟦X⟧) ^ k * g₀ := by
    refine (mul_dvd_mul_iff_left hpow_ne).mp ?_
    have hrew : (C ϖ : O⟦X⟧) ^ m * ((C ϖ : O⟦X⟧) ^ k * g₀) =
        (C ϖ : O⟦X⟧) ^ k * ((C ϖ : O⟦X⟧) ^ m * g₀) := by ring
    rw [hrew, ← hf_eq]
    exact hdvd
  rw [hf_eq]
  exact mul_dvd_mul_left ((C ϖ : O⟦X⟧) ^ m) (dvd_of_dvd_prime_pow_mul hCϖ hndvd k hf₀_dvd)

/-- Principal-ideal form of `dvd_of_dvd_C_pow_mul_of_seriesMu_le`: if
`Ideal.span {(C ϖ) ^ k * g} ≤ Ideal.span {f}`, $g \neq 0$, and `seriesMu O f ≤ seriesMu O g`, then
`Ideal.span {g} ≤ Ideal.span {f}`. -/
theorem span_le_span_of_span_C_pow_mul_le_of_seriesMu_le {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {f g : O⟦X⟧} {k : ℕ}
    (hle : Ideal.span {(C ϖ : O⟦X⟧) ^ k * g} ≤ Ideal.span {f}) (hg : g ≠ 0)
    (hμ : seriesMu O f ≤ seriesMu O g) :
    Ideal.span {g} ≤ Ideal.span {f} :=
  Ideal.span_singleton_le_span_singleton.mpr <|
    dvd_of_dvd_C_pow_mul_of_seriesMu_le hϖ (Ideal.span_singleton_le_span_singleton.mp hle) hg hμ

/-- **Divisibility rigidity from equal $(\mu, \lambda)$-invariants**: over a complete discrete
valuation ring $O$, if $f \mid g$ in $O\llbracket X \rrbracket$, $g \neq 0$,
`seriesMu O f = seriesMu O g`, and `seriesLambda O f = seriesLambda O g`, then $f$ and $g$ are
associated in $O\llbracket X \rrbracket$. -/
theorem associated_of_dvd_of_seriesMu_eq_of_seriesLambda_eq {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {f g : O⟦X⟧}
    (hdvd : f ∣ g) (hg : g ≠ 0) (hμ : seriesMu O f = seriesMu O g)
    (hlam : seriesLambda O f = seriesLambda O g) :
    Associated f g := by
  obtain ⟨h, rfl⟩ := hdvd
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hh : h ≠ 0 := right_ne_zero_of_mul hg
  have hh_mu : seriesMu O h = 0 := by
    have := (seriesMu_mul hf hh).symm.trans hμ.symm
    omega
  have hh_lam : seriesLambda O h = 0 := by
    have := (seriesLambda_mul hf hh).symm.trans hlam.symm
    omega
  exact associated_mul_unit_right f h
    ((isUnit_iff_seriesMu_eq_zero_and_seriesLambda_eq_zero hh).mpr ⟨hh_mu, hh_lam⟩)

/-- Principal-ideal form of `associated_of_dvd_of_seriesMu_eq_of_seriesLambda_eq`. -/
theorem span_eq_of_dvd_of_seriesMu_eq_of_seriesLambda_eq {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {f g : O⟦X⟧}
    (hdvd : f ∣ g) (hg : g ≠ 0) (hμ : seriesMu O f = seriesMu O g)
    (hlam : seriesLambda O f = seriesLambda O g) :
    Ideal.span {f} = Ideal.span {g} :=
  Ideal.span_singleton_eq_span_singleton.mpr
    (associated_of_dvd_of_seriesMu_eq_of_seriesLambda_eq hdvd hg hμ hlam)

/-- Containment form of `span_eq_of_dvd_of_seriesMu_eq_of_seriesLambda_eq`: if
`Ideal.span {g} ≤ Ideal.span {f}`, $g \neq 0$, `seriesMu O f = seriesMu O g`, and
`seriesLambda O f = seriesLambda O g`, then `Ideal.span {f} = Ideal.span {g}`. -/
theorem span_eq_of_le_of_seriesMu_eq_of_seriesLambda_eq {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {f g : O⟦X⟧}
    (hle : Ideal.span {g} ≤ Ideal.span {f}) (hg : g ≠ 0) (hμ : seriesMu O f = seriesMu O g)
    (hlam : seriesLambda O f = seriesLambda O g) :
    Ideal.span {f} = Ideal.span {g} :=
  span_eq_of_dvd_of_seriesMu_eq_of_seriesLambda_eq
    (Ideal.span_singleton_le_span_singleton.mp hle) hg hμ hlam

end DivisibilityRigidity

/-! ### 3. Congruence stability of $\mu$, $\lambda$, and characteristic generators -/

section CongruenceStability

/-- Over an arbitrary discrete valuation ring $O$ with uniformizer $\varpi$, if
$f - g \in ((C \varpi)^m)$ and `f.muInvariant < m`, then $g \neq 0$,
`g.muInvariant = f.muInvariant`, and `g.lambdaInvariant = f.lambdaInvariant`. -/
theorem muInvariant_eq_and_lambdaInvariant_eq_of_sub_mem_span_C_pow {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) {f g : O⟦X⟧} {m : ℕ}
    (hsub : f - g ∈ Ideal.span {(C ϖ : O⟦X⟧) ^ m}) (hμ : f.muInvariant < (m : ℕ∞)) :
    g ≠ 0 ∧ g.muInvariant = f.muInvariant ∧ g.lambdaInvariant = f.lambdaInvariant := by
  have hdvd : C (ϖ ^ m) ∣ f - g := by
    rw [map_pow]
    exact Ideal.mem_span_singleton.mp hsub
  have hdiff (n : ℕ) : (m : ℕ∞) ≤ addVal O (coeff n f - coeff n g) := by
    rw [hϖ.addVal_pow m |>.symm, addVal_le_iff_dvd, ← map_sub]
    exact (PowerSeries.C_dvd_iff_dvd_coeff (ϖ ^ m) (f - g)).mp hdvd n
  have hdiff' (n : ℕ) : (m : ℕ∞) ≤ addVal O (coeff n g - coeff n f) := by
    have hneg : coeff n g - coeff n f = -(coeff n f - coeff n g) := by ring
    rw [hneg, (addVal O).map_neg]
    exact hdiff n
  have hle_mu : f.muInvariant ≤ g.muInvariant := by
    refine PowerSeries.le_muInvariant_iff.mpr fun n ↦ ?_
    have hsum : coeff n g = coeff n f + (coeff n g - coeff n f) := by ring
    rw [hsum]
    exact (le_min (f.muInvariant_le_addVal_coeff n) (hμ.le.trans (hdiff' n))).trans addVal_add
  set n₀ := f.lambdaInvariant
  have hn₀_val : addVal O (coeff n₀ f) = f.muInvariant := f.addVal_coeff_lambdaInvariant
  have hn₀_le : addVal O (coeff n₀ g) ≤ f.muInvariant := by
    have hmin :
        min (addVal O (coeff n₀ g)) (addVal O (coeff n₀ f - coeff n₀ g)) ≤ f.muInvariant := by
      calc min (addVal O (coeff n₀ g)) (addVal O (coeff n₀ f - coeff n₀ g))
        _ ≤ addVal O (coeff n₀ g + (coeff n₀ f - coeff n₀ g)) := addVal_add
        _ = addVal O (coeff n₀ f) := by rw [add_sub_cancel]
        _ = f.muInvariant := hn₀_val
    rcases min_cases (addVal O (coeff n₀ g)) (addVal O (coeff n₀ f - coeff n₀ g)) with
      ⟨heq, -⟩ | ⟨heq, -⟩
    · rw [heq] at hmin
      exact hmin
    · rw [heq] at hmin
      exact absurd (hmin.trans_lt hμ) (not_lt_of_ge (hdiff n₀))
  have hg_mu : g.muInvariant = f.muInvariant :=
    le_antisymm ((g.muInvariant_le_addVal_coeff n₀).trans hn₀_le) hle_mu
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, PowerSeries.muInvariant_zero] at hg_mu
    rw [← hg_mu] at hμ
    exact not_top_lt hμ
  have hn₀_g : addVal O (coeff n₀ g) = g.muInvariant :=
    le_antisymm (hg_mu ▸ hn₀_le) (g.muInvariant_le_addVal_coeff n₀)
  refine ⟨hg_ne, hg_mu, PowerSeries.lambdaInvariant_eq_iff.mpr ⟨hn₀_g, fun i hi ↦ ?_⟩⟩
  have hsum : coeff i g = coeff i f + (coeff i g - coeff i f) := by ring
  rw [hg_mu, hsum]
  exact (lt_min (PowerSeries.muInvariant_lt_addVal_coeff hi) (hμ.trans_le (hdiff' i))).trans_le
    addVal_add

/-- **Congruence stability of `seriesMu` and `seriesLambda` modulo `(C ϖ)^m`**: over a complete
discrete valuation ring $O$ with uniformizer $\varpi$, if $f \neq 0$,
`f - g ∈ Ideal.span {(C ϖ) ^ m}`, and `seriesMu O f < m`, then $g \neq 0$,
`seriesMu O g = seriesMu O f`, and `seriesLambda O g = seriesLambda O f`. -/
theorem seriesMu_eq_and_seriesLambda_eq_of_sub_mem_span_C_pow {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {ϖ : O} (hϖ : Irreducible ϖ)
    {f g : O⟦X⟧} {m : ℕ} (hf : f ≠ 0) (hsub : f - g ∈ Ideal.span {(C ϖ : O⟦X⟧) ^ m})
    (hμ : seriesMu O f < m) :
    g ≠ 0 ∧ seriesMu O g = seriesMu O f ∧ seriesLambda O g = seriesLambda O f := by
  have hμ' : f.muInvariant < (m : ℕ∞) := by
    rw [← coe_seriesMu_eq_powerSeries_muInvariant hf]
    exact Nat.cast_lt.mpr hμ
  obtain ⟨hg, hg_mu, hg_lam⟩ :=
    muInvariant_eq_and_lambdaInvariant_eq_of_sub_mem_span_C_pow hϖ hsub hμ'
  refine ⟨hg, ?_, ?_⟩
  · exact Nat.cast_inj (R := ℕ∞) |>.mp <|
      (coe_seriesMu_eq_powerSeries_muInvariant hg).trans <|
        hg_mu.trans (coe_seriesMu_eq_powerSeries_muInvariant hf).symm
  · rw [seriesLambda_eq_powerSeries_lambdaInvariant, seriesLambda_eq_powerSeries_lambdaInvariant,
      hg_lam]

end CongruenceStability

section FittingQuotientAndLocalLift

/-- **Base change of Fitting ideals to $M / I M$**: for any commutative ring $R$, ideal
$I \trianglelefteq R$, finitely generated $R$-module $M$, and $k \in \mathbb{N}$, the $k$-th
Fitting ideal of $M / I M$ over $R / I$ equals the image of $\mathrm{Fitt}_k^R(M)$ in $R / I$. -/
theorem fittingIdeal_quotient_smul_top {R M : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (k : ℕ) :
    TauCeti.fittingIdeal (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) k =
      (TauCeti.fittingIdeal R M k).map (Ideal.Quotient.mk I) := by
  let eR := TensorProduct.quotTensorEquivQuotSMul M I
  let eQ : ((R ⧸ I) ⊗[R] M) ≃ₗ[R ⧸ I] (M ⧸ (I • (⊤ : Submodule R M))) :=
    { toLinearMap := LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective eR.toLinearMap
      invFun := eR.symm
      left_inv := eR.left_inv
      right_inv := eR.right_inv }
  rw [← TauCeti.fittingIdeal_congr eQ k, TauCeti.fittingIdeal_baseChange]
  rfl

/-- If two finitely generated $R$-modules $M, N$ satisfy an $R$-linear isomorphism
$M / I M \simeq_R N / I N$, then $\mathrm{Fitt}_k^R(M) \sqcup I = \mathrm{Fitt}_k^R(N) \sqcup I$
for every $k \in \mathbb{N}$. -/
theorem fittingIdeal_sup_eq_of_quotient_smul_top_equiv {R M N : Type*} [CommRing R] {I : Ideal R}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (e : (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] (N ⧸ (I • (⊤ : Submodule R N)))) (k : ℕ) :
    TauCeti.fittingIdeal R M k ⊔ I = TauCeti.fittingIdeal R N k ⊔ I := by
  let eQ : (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] (N ⧸ (I • (⊤ : Submodule R N))) :=
    { toLinearMap := LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }
  have hmap : (TauCeti.fittingIdeal R M k).map (Ideal.Quotient.mk I) =
      (TauCeti.fittingIdeal R N k).map (Ideal.Quotient.mk I) := by
    rw [← fittingIdeal_quotient_smul_top I k, ← fittingIdeal_quotient_smul_top I k]
    exact TauCeti.fittingIdeal_congr eQ k
  have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk I)) hmap
  simpa only [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] using hcomap

private lemma isUnit_one_sub_of_not_isUnit {R : Type*} [CommRing R] [IsLocalRing R] {x : R}
    (hx : ¬ IsUnit x) : IsUnit (1 - x) := by
  nontriviality R
  rw [← notMem_maximalIdeal]
  intro hmem
  have hx_mem : x ∈ maximalIdeal R := by rwa [mem_maximalIdeal, mem_nonunits_iff]
  have h1 : (1 : R) ∈ maximalIdeal R := by
    have hsum : (1 - x) + x = 1 := sub_add_cancel 1 x
    exact hsum ▸ add_mem hmem hx_mem
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- **Local-ring unit lifting for principal ideals modulo $I$**: over any commutative local ring
$R$ and ideal $I \trianglelefteq R$, if `(a) ⊔ I = (b) ⊔ I`, then there exists a unit
$u \in R^\times$ such that `a - u * b ∈ I`. -/
theorem exists_unit_mul_sub_mem_of_span_sup_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} {a b : R} (h : Ideal.span {a} ⊔ I = Ideal.span {b} ⊔ I) :
    ∃ u : Rˣ, a - (u : R) * b ∈ I := by
  have ha_mem : a ∈ Ideal.span {b} ⊔ I := h ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
  have hb_mem : b ∈ Ideal.span {a} ⊔ I :=
    h.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self b)
  obtain ⟨c₁, hc₁, i₁, hi₁, hai⟩ := Submodule.mem_sup.mp ha_mem
  obtain ⟨c₂, hc₂, i₂, hi₂, hbi⟩ := Submodule.mem_sup.mp hb_mem
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hc₁
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hc₂
  have ha_sub : a - u * b ∈ I := by
    have : a - u * b = i₁ := by linear_combination -hai
    exact this ▸ hi₁
  have hb_sub : b - v * a ∈ I := by
    have : b - v * a = i₂ := by linear_combination -hbi
    exact this ▸ hi₂
  by_cases hu : IsUnit u
  · exact ⟨hu.unit, by simpa only [IsUnit.unit_spec] using ha_sub⟩
  · by_cases hv : IsUnit v
    · refine ⟨hv.unit⁻¹, ?_⟩
      have hv_inv : (↑hv.unit⁻¹ : R) * v = 1 := by
        simpa only [IsUnit.unit_spec] using Units.inv_mul hv.unit
      have hlin : a - (↑hv.unit⁻¹ : R) * b = -(↑hv.unit⁻¹ : R) * (b - v * a) := by
        linear_combination -a * hv_inv
      rw [hlin]
      exact I.mul_mem_left _ hb_sub
    · have huv_not : ¬ IsUnit (u * v) := fun huv ↦ hu (isUnit_of_mul_isUnit_left huv)
      have h1uv : IsUnit (1 - u * v) := isUnit_one_sub_of_not_isUnit huv_not
      have ha_in : a ∈ I := by
        have hmul : (1 - u * v) * a ∈ I := by
          have hlin : (1 - u * v) * a = (a - u * b) + u * (b - v * a) := by ring
          rw [hlin]
          exact add_mem ha_sub (I.mul_mem_left u hb_sub)
        exact (Ideal.unit_mul_mem_iff_mem I h1uv).mp hmul
      have hb_in : b ∈ I := by
        have hmul : (1 - u * v) * b ∈ I := by
          have hlin : (1 - u * v) * b = (b - v * a) + v * (a - u * b) := by ring
          rw [hlin]
          exact add_mem hb_sub (I.mul_mem_left v ha_sub)
        exact (Ideal.unit_mul_mem_iff_mem I h1uv).mp hmul
      exact ⟨1, by simpa only [Units.val_one, one_mul] using sub_mem ha_in hb_in⟩

/-- Over any commutative local ring $R$, if principal ideals $J_1, J_2 \trianglelefteq R$ satisfy
$J_1 \sqcup I = J_2 \sqcup I$, then for every generator $g_1$ of $J_1$ there exists a generator
$g_2$ of $J_2$ such that $g_1 - g_2 \in I$. -/
theorem exists_eq_span_and_sub_mem_of_isPrincipal_of_sup_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {J₁ J₂ I : Ideal R} {g₁ : R} (hg₁ : J₁ = Ideal.span {g₁}) [J₂.IsPrincipal]
    (hsup : J₁ ⊔ I = J₂ ⊔ I) :
    ∃ g₂ : R, J₂ = Ideal.span {g₂} ∧ g₁ - g₂ ∈ I := by
  obtain ⟨b, hb⟩ := ‹J₂.IsPrincipal›.principal
  rw [Ideal.submodule_span_eq] at hb
  rw [hg₁, hb] at hsup
  obtain ⟨u, hu⟩ := exists_unit_mul_sub_mem_of_span_sup_eq hsup
  refine ⟨(u : R) * b, ?_, hu⟩
  rw [hb]
  exact (Ideal.span_singleton_mul_left_unit u.isUnit b).symm

end FittingQuotientAndLocalLift

section CharGenCongruence

/-- Over a regular local ring $A$ of Krull dimension at most $2$, if $M$ and $N$ are finitely
generated torsion pseudo-null-free $A$-modules with $M / I M \simeq_A N / I N$, then
$\mathrm{char}_A(M) \sqcup I = \mathrm{char}_A(N) \sqcup I$. -/
theorem charIdeal_sup_eq_of_quotient_smul_top_equiv {A M N : Type*} [CommRing A]
    [IsRegularLocalRing A] {I : Ideal A}
    [AddCommGroup M] [Module A M] [Module.Finite A M] [IsPseudoNullFree A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] [IsPseudoNullFree A N]
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) (hN : Module.IsTorsion A N)
    (e : (M ⧸ (I • (⊤ : Submodule A M))) ≃ₗ[A] (N ⧸ (I • (⊤ : Submodule A N)))) :
    charIdeal A M ⊔ I = charIdeal A N ⊔ I := by
  rw [← (fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hM).mpr ‹_›,
    ← (fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree hdim hN).mpr ‹_›]
  exact fittingIdeal_sup_eq_of_quotient_smul_top_equiv e 0

/-- **Characteristic-generator congruence in regular local dimension at most two**: over a regular
local ring $A$ with $\dim(A) \le 2$, if $M$ and $N$ are finitely generated torsion pseudo-null-free
$A$-modules with $M / I M \simeq_A N / I N$, then there exist generators $F_M, F_N \in A$ of
$\mathrm{char}_A(M)$ and $\mathrm{char}_A(N)$ such that $F_M - F_N \in I$. -/
theorem exists_charGen_sub_mem_of_quotient_smul_top_equiv {A M N : Type*} [CommRing A]
    [IsRegularLocalRing A] {I : Ideal A}
    [AddCommGroup M] [Module A M] [Module.Finite A M] [IsPseudoNullFree A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] [IsPseudoNullFree A N]
    (hdim : ringKrullDim A ≤ 2) (hM : Module.IsTorsion A M) (hN : Module.IsTorsion A N)
    (e : (M ⧸ (I • (⊤ : Submodule A M))) ≃ₗ[A] (N ⧸ (I • (⊤ : Submodule A N)))) :
    ∃ F_M F_N : A, charIdeal A M = Ideal.span {F_M} ∧ charIdeal A N = Ideal.span {F_N} ∧
      F_M - F_N ∈ I := by
  obtain ⟨F_M, hFM⟩ := (charIdeal_isPrincipal (A := A) (M := M)).principal
  rw [Ideal.submodule_span_eq] at hFM
  obtain ⟨F_N, hFN, hsub⟩ := exists_eq_span_and_sub_mem_of_isPrincipal_of_sup_eq hFM
    (charIdeal_sup_eq_of_quotient_smul_top_equiv hdim hM hN e)
  exact ⟨F_M, F_N, hFM, hFN, hsub⟩

/-- **Characteristic-generator congruence modulo `(C ϖ)^m` over $O\llbracket X \rrbracket$**: over a
discrete valuation ring $O$, if $M$ and $N$ are finitely generated torsion pseudo-null-free
$O\llbracket X \rrbracket$-modules admitting an $O\llbracket X \rrbracket$-linear equivalence
`(M ⧸ (C ϖ) ^ m • ⊤) ≃ₗ[O⟦X⟧] (N ⧸ (C ϖ) ^ m • ⊤)`, then there exist $F_M, F_N \in O\llbracket X
\rrbracket$ such that `charIdeal O⟦X⟧ M = Ideal.span {F_M}`,
`charIdeal O⟦X⟧ N = Ideal.span {F_N}`, and `F_M - F_N ∈ Ideal.span {(C ϖ) ^ m}`. -/
theorem exists_charGen_sub_mem_span_C_pow_of_quotSMulTop_equiv {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {m : ℕ} {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [IsPseudoNullFree O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N] [IsPseudoNullFree O⟦X⟧ N]
    (hM : Module.IsTorsion O⟦X⟧ M) (hN : Module.IsTorsion O⟦X⟧ N)
    (e : (M ⧸ ((C ϖ : O⟦X⟧) ^ m • (⊤ : Submodule O⟦X⟧ M))) ≃ₗ[O⟦X⟧]
      (N ⧸ ((C ϖ : O⟦X⟧) ^ m • (⊤ : Submodule O⟦X⟧ N)))) :
    ∃ F_M F_N : O⟦X⟧, charIdeal O⟦X⟧ M = Ideal.span {F_M} ∧
      charIdeal O⟦X⟧ N = Ideal.span {F_N} ∧ F_M - F_N ∈ Ideal.span {(C ϖ : O⟦X⟧) ^ m} := by
  let I : Ideal O⟦X⟧ := Ideal.span {(C ϖ : O⟦X⟧) ^ m}
  let eM : (M ⧸ (I • (⊤ : Submodule O⟦X⟧ M))) ≃ₗ[O⟦X⟧]
      (M ⧸ ((C ϖ : O⟦X⟧) ^ m • (⊤ : Submodule O⟦X⟧ M))) :=
    Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul ((C ϖ : O⟦X⟧) ^ m) ⊤)
  let eN : (N ⧸ (I • (⊤ : Submodule O⟦X⟧ N))) ≃ₗ[O⟦X⟧]
      (N ⧸ ((C ϖ : O⟦X⟧) ^ m • (⊤ : Submodule O⟦X⟧ N))) :=
    Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul ((C ϖ : O⟦X⟧) ^ m) ⊤)
  exact exists_charGen_sub_mem_of_quotient_smul_top_equiv
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM hN
    (eM.trans (e.trans eN.symm))

/-- **Congruence invariance of module $(\mu, \lambda)$-invariants for pseudo-null-free torsion
modules**: over a complete discrete valuation ring $O$ with uniformizer $\varpi$, if $M$ and $N$
are finitely generated torsion pseudo-null-free $O\llbracket X \rrbracket$-modules with
`(M ⧸ (C ϖ) ^ m • ⊤) ≃ₗ[O⟦X⟧] (N ⧸ (C ϖ) ^ m • ⊤)` and `muInvariant O M < m`, then
`muInvariant O N = muInvariant O M` and `lambdaInvariant O N = lambdaInvariant O M`. -/
theorem muInvariant_eq_and_lambdaInvariant_eq_of_quotSMulTop_equiv {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) {m : ℕ} {M N : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [IsPseudoNullFree O⟦X⟧ M]
    [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N] [IsPseudoNullFree O⟦X⟧ N]
    (hM : Module.IsTorsion O⟦X⟧ M) (hN : Module.IsTorsion O⟦X⟧ N)
    (e : (M ⧸ ((C ϖ : O⟦X⟧) ^ m • (⊤ : Submodule O⟦X⟧ M))) ≃ₗ[O⟦X⟧]
      (N ⧸ ((C ϖ : O⟦X⟧) ^ m • (⊤ : Submodule O⟦X⟧ N))))
    (hμ : muInvariant O M < m) :
    muInvariant O N = muInvariant O M ∧ lambdaInvariant O N = lambdaInvariant O M := by
  obtain ⟨F_M, F_N, hFM, hFN, hsub⟩ :=
    exists_charGen_sub_mem_span_C_pow_of_quotSMulTop_equiv hM hN e
  have hFM0 : F_M ≠ 0 := by
    rintro rfl
    exact charIdeal_ne_bot (A := O⟦X⟧) (M := M) (by simpa using hFM)
  have hFN0 : F_N ≠ 0 := by
    rintro rfl
    exact charIdeal_ne_bot (A := O⟦X⟧) (M := N) (by simpa using hFN)
  have hGM : charIdeal O⟦X⟧ M = Ideal.span {C (ϖ ^ muInvariant O M) * (charPoly O M : O⟦X⟧)} :=
    charIdeal_eq_span_C_pow_mul_charPoly hϖ hM
  have hGN : charIdeal O⟦X⟧ N = Ideal.span {C (ϖ ^ muInvariant O N) * (charPoly O N : O⟦X⟧)} :=
    charIdeal_eq_span_C_pow_mul_charPoly hϖ hN
  have hCϖm : (C (ϖ ^ muInvariant O M) : O⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff C C_injective).mpr (pow_ne_zero _ hϖ.ne_zero)
  have hCϖn : (C (ϖ ^ muInvariant O N) : O⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff C C_injective).mpr (pow_ne_zero _ hϖ.ne_zero)
  have hcharM_ne : ((charPoly O M : O[X]) : O⟦X⟧) ≠ 0 :=
    Polynomial.coe_eq_zero_iff.not.mpr monic_charPoly.ne_zero
  have hcharN_ne : ((charPoly O N : O[X]) : O⟦X⟧) ≠ 0 :=
    Polynomial.coe_eq_zero_iff.not.mpr monic_charPoly.ne_zero
  have hcharM_mu : seriesMu O (charPoly O M : O⟦X⟧) = 0 :=
    muInvariant_quotient_eq_zero fun hle ↦
      coe_notMem_verticalPrime_of_monic monic_charPoly (hle (Ideal.mem_span_singleton_self _))
  have hcharN_mu : seriesMu O (charPoly O N : O⟦X⟧) = 0 :=
    muInvariant_quotient_eq_zero fun hle ↦
      coe_notMem_verticalPrime_of_monic monic_charPoly (hle (Ideal.mem_span_singleton_self _))
  have hcharM_lam : seriesLambda O (charPoly O M : O⟦X⟧) = lambdaInvariant O M := by
    rw [seriesLambda_eq_powerSeries_lambdaInvariant]
    have H : PowerSeries.IsWeierstrassFactorization ((charPoly O M : O⟦X⟧) * 1) (charPoly O M) 1 :=
      ⟨isDistinguishedAt_charPoly, isUnit_one, rfl⟩
    simpa only [mul_one, lambdaInvariant_def] using H.natDegree_eq_lambdaInvariant.symm
  have hcharN_lam : seriesLambda O (charPoly O N : O⟦X⟧) = lambdaInvariant O N := by
    rw [seriesLambda_eq_powerSeries_lambdaInvariant]
    have H : PowerSeries.IsWeierstrassFactorization ((charPoly O N : O⟦X⟧) * 1) (charPoly O N) 1 :=
      ⟨isDistinguishedAt_charPoly, isUnit_one, rfl⟩
    simpa only [mul_one, lambdaInvariant_def] using H.natDegree_eq_lambdaInvariant.symm
  have hFM_mu : seriesMu O F_M = muInvariant O M := by
    rw [seriesMu_eq_of_span_eq (hFM.symm.trans hGM), seriesMu_mul hCϖm hcharM_ne, map_pow,
      seriesMu_C_pow hϖ, hcharM_mu, add_zero]
  have hFN_mu : seriesMu O F_N = muInvariant O N := by
    rw [seriesMu_eq_of_span_eq (hFN.symm.trans hGN), seriesMu_mul hCϖn hcharN_ne, map_pow,
      seriesMu_C_pow hϖ, hcharN_mu, add_zero]
  have hFM_lam : seriesLambda O F_M = lambdaInvariant O M := by
    rw [seriesLambda_eq_of_span_eq (hFM.symm.trans hGM), seriesLambda_mul hCϖm hcharM_ne, map_pow,
      seriesLambda_C_pow hϖ, zero_add, hcharM_lam]
  have hFN_lam : seriesLambda O F_N = lambdaInvariant O N := by
    rw [seriesLambda_eq_of_span_eq (hFN.symm.trans hGN), seriesLambda_mul hCϖn hcharN_ne, map_pow,
      seriesLambda_C_pow hϖ, zero_add, hcharN_lam]
  obtain ⟨-, hmu_eq, hlam_eq⟩ :=
    seriesMu_eq_and_seriesLambda_eq_of_sub_mem_span_C_pow hϖ hFM0 hsub (hFM_mu ▸ hμ)
  exact ⟨hFN_mu ▸ hFM_mu ▸ hmu_eq, hFN_lam ▸ hFM_lam ▸ hlam_eq⟩

end CharGenCongruence

/-! ### 4. Concrete `[Nontrivial]` witnesses and sharpness counterexamples over `ℤ_[p]⟦X⟧` -/

section PadicWitnesses

private lemma padic_C_p_ne_zero (p : ℕ) [Fact p.Prime] :
    (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
  (map_ne_zero_iff C C_injective).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma padic_isDistinguished_X_add_C_p (p : ℕ) [Fact p.Prime] :
    (Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]).IsDistinguishedAt
      (maximalIdeal ℤ_[p]) := by
  have hmon : (Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]).Monic :=
    Polynomial.monic_X_add_C (p : ℤ_[p])
  refine ⟨⟨fun {i} hi ↦ ?_⟩, hmon⟩
  rw [Polynomial.natDegree_X_add_C] at hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  rw [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add,
    PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self (p : ℤ_[p])

private lemma padic_seriesMu_X (p : ℕ) [Fact p.Prime] :
    seriesMu ℤ_[p] (X : ℤ_[p]⟦X⟧) = 0 := by
  refine muInvariant_quotient_eq_zero fun hle ↦ ?_
  have h1 := mem_verticalPrime_iff.mp (hle (Ideal.mem_span_singleton_self X)) 1
  rw [coeff_one_X] at h1
  exact (maximalIdeal.isMaximal ℤ_[p]).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private lemma padic_seriesLambda_X (p : ℕ) [Fact p.Prime] :
    seriesLambda ℤ_[p] (X : ℤ_[p]⟦X⟧) = 1 := by
  rw [seriesLambda_eq_powerSeries_lambdaInvariant]
  have hP : (Polynomial.X : ℤ_[p][X]).IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    ⟨⟨fun {i} hi ↦ by
        rw [Polynomial.natDegree_X] at hi
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        simp⟩,
      Polynomial.monic_X⟩
  have H : PowerSeries.IsWeierstrassFactorization
      (((Polynomial.X : ℤ_[p][X]) : ℤ_[p]⟦X⟧) * 1) Polynomial.X 1 := ⟨hP, isUnit_one, rfl⟩
  simpa only [Polynomial.coe_X, mul_one, Polynomial.natDegree_X] using
    H.natDegree_eq_lambdaInvariant.symm

/-- Explicit `[Nontrivial]` evaluation of `seriesMu` and `seriesLambda` on `C p * X` and
`X + C p` over $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem seriesMu_and_seriesLambda_padic_witness (p : ℕ) [Fact p.Prime] :
    Nontrivial ℤ_[p]⟦X⟧ ∧
      seriesMu ℤ_[p] (C (p : ℤ_[p]) * X) = 1 ∧
      seriesLambda ℤ_[p] (C (p : ℤ_[p]) * X) = 1 ∧
      seriesMu ℤ_[p] (X + C (p : ℤ_[p])) = 0 ∧
      seriesLambda ℤ_[p] (X + C (p : ℤ_[p])) = 1 := by
  have hCp : (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 := padic_C_p_ne_zero p
  have hP := padic_isDistinguished_X_add_C_p p
  have H : PowerSeries.IsWeierstrassFactorization
      (((Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) * 1)
      (Polynomial.X + Polynomial.C (p : ℤ_[p])) 1 :=
    ⟨hP, isUnit_one, rfl⟩
  have hcoe : ((Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) =
      X + C (p : ℤ_[p]) := by
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [seriesMu_mul hCp X_ne_zero, ← pow_one (C (p : ℤ_[p])),
      seriesMu_C_pow PadicInt.irreducible_p 1, padic_seriesMu_X p, add_zero]
  · rw [seriesLambda_mul hCp X_ne_zero, ← pow_one (C (p : ℤ_[p])),
      seriesLambda_C_pow PadicInt.irreducible_p 1, zero_add, padic_seriesLambda_X p]
  · rw [seriesMu_eq_toNat_powerSeries_muInvariant]
    have hmu0 : (X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧).muInvariant = 0 := by
      simpa only [hcoe, mul_one] using H.muInvariant_eq_zero
    rw [hmu0, ENat.toNat_zero]
  · rw [seriesLambda_eq_powerSeries_lambdaInvariant]
    have hlam1 : (X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧).lambdaInvariant = 1 := by
      simpa only [hcoe, mul_one, Polynomial.natDegree_X_add_C] using
        H.natDegree_eq_lambdaInvariant.symm
    exact hlam1

/-- Explicit `[Nontrivial]` non-unit witness for `associated_of_dvd_of_associated_constantCoeff`
over $\mathbb{Z}_p\llbracket X \rrbracket$: `f = C p + X` and `g = (C p + X) * (1 + X)` are
distinct non-units with `constantCoeff g = p ≠ 0`, `f ∣ g`, and `Associated f g`. -/
theorem associated_of_dvd_of_associated_constantCoeff_padic_witness (p : ℕ) [Fact p.Prime] :
    let f : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) + X
    let g : ℤ_[p]⟦X⟧ := f * (1 + X)
    Nontrivial ℤ_[p]⟦X⟧ ∧ f ≠ g ∧ ¬ IsUnit f ∧ f ∣ g ∧ constantCoeff g ≠ 0 ∧
      Associated (constantCoeff f) (constantCoeff g) ∧ Associated f g := by
  intro f g
  have hcf : constantCoeff f = (p : ℤ_[p]) := by simp [f]
  have hcf0 : constantCoeff f ≠ 0 := by
    rw [hcf]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hf0 : f ≠ 0 := fun h0 ↦ hcf0 (by simp [h0])
  have hne : f ≠ g := fun h ↦ X_ne_zero (by
    have h1 : (1 : ℤ_[p]⟦X⟧) = 1 + X :=
      mul_left_cancel₀ hf0 (by simpa only [g, mul_one] using h)
    linear_combination -h1)
  have hnot_unit : ¬ IsUnit f := by
    rw [isUnit_iff_constantCoeff, hcf]
    exact PadicInt.irreducible_p.not_isUnit
  have hdvd : f ∣ g := ⟨1 + X, rfl⟩
  have hcg : constantCoeff g = (p : ℤ_[p]) := by simp [f, g]
  have hcg0 : constantCoeff g ≠ 0 := by rwa [hcg, ← hcf]
  have hassoc_c : Associated (constantCoeff f) (constantCoeff g) := by rw [hcf, hcg]
  exact ⟨inferInstance, hne, hnot_unit, hdvd, hcg0, hassoc_c,
    associated_of_dvd_of_associated_constantCoeff hdvd hcg0 hassoc_c⟩

/-- Explicit `[Nontrivial]` witness for `dvd_of_dvd_C_pow_mul_of_seriesMu_le` over
$\mathbb{Z}_p\llbracket X \rrbracket$: `f = X` and `g = C p * X * (1 + X)` satisfy
`f ∣ (C p) ^ 1 * g`, `g ≠ 0`, `seriesMu ℤ_[p] f = 0 < 1 = seriesMu ℤ_[p] g`, and `f ∣ g`. -/
theorem dvd_of_dvd_C_pow_mul_of_seriesMu_le_padic_witness (p : ℕ) [Fact p.Prime] :
    let f : ℤ_[p]⟦X⟧ := X
    let g : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) * X * (1 + X)
    Nontrivial ℤ_[p]⟦X⟧ ∧ f ∣ (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 * g ∧ g ≠ 0 ∧
      seriesMu ℤ_[p] f < seriesMu ℤ_[p] g ∧ f ∣ g := by
  intro f g
  have hCp : (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 := padic_C_p_ne_zero p
  have hu : IsUnit (1 + X : ℤ_[p]⟦X⟧) := by
    rw [isUnit_iff_constantCoeff]
    simp
  have hg0 : g ≠ 0 := mul_ne_zero (mul_ne_zero hCp X_ne_zero) hu.ne_zero
  have hdvd_mul : f ∣ (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 * g :=
    ⟨(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 2 * (1 + X), by dsimp [f, g]; ring⟩
  have hmu_lt : seriesMu ℤ_[p] f < seriesMu ℤ_[p] g := by
    have hmu_g : seriesMu ℤ_[p] g = 1 := by
      rw [seriesMu_mul (mul_ne_zero hCp X_ne_zero) hu.ne_zero, seriesMu_of_isUnit hu, add_zero,
        (seriesMu_and_seriesLambda_padic_witness p).2.1]
    rw [padic_seriesMu_X p, hmu_g]
    exact Nat.zero_lt_one
  exact ⟨inferInstance, hdvd_mul, hg0, hmu_lt,
    dvd_of_dvd_C_pow_mul_of_seriesMu_le PadicInt.irreducible_p hdvd_mul hg0 hmu_lt.le⟩

/-- Explicit `[Nontrivial]` witness for `seriesMu_eq_and_seriesLambda_eq_of_sub_mem_span_C_pow`
over $\mathbb{Z}_p\llbracket X \rrbracket$: `f = C p * X` and `g = C p * X + (C p) ^ 2` satisfy
`f ≠ g`, `f - g ∈ Ideal.span {(C p) ^ 2}`, `seriesMu ℤ_[p] f = 1 < 2`, `g ≠ 0`,
`seriesMu ℤ_[p] g = 1`, and `seriesLambda ℤ_[p] g = 1`. -/
theorem seriesMu_eq_and_seriesLambda_eq_padic_witness (p : ℕ) [Fact p.Prime] :
    let f : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) * X
    let g : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) * X + (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 2
    Nontrivial ℤ_[p]⟦X⟧ ∧ f ≠ 0 ∧ f ≠ g ∧
      f - g ∈ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 2} ∧ seriesMu ℤ_[p] f < 2 ∧
      g ≠ 0 ∧ seriesMu ℤ_[p] g = 1 ∧ seriesLambda ℤ_[p] g = 1 := by
  intro f g
  have hCp : (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 := padic_C_p_ne_zero p
  have hf0 : f ≠ 0 := mul_ne_zero hCp X_ne_zero
  have hfg : f ≠ g := fun h ↦
    pow_ne_zero 2 hCp (by linear_combination -h)
  have hsub : f - g ∈ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 2} :=
    Ideal.mem_span_singleton.mpr ⟨-1, by dsimp [f, g]; ring⟩
  obtain ⟨-, hf_mu, hf_lam, -⟩ := seriesMu_and_seriesLambda_padic_witness p
  have hlt : seriesMu ℤ_[p] f < 2 := by
    rw [hf_mu]
    decide
  obtain ⟨hg0, hg_mu, hg_lam⟩ :=
    seriesMu_eq_and_seriesLambda_eq_of_sub_mem_span_C_pow PadicInt.irreducible_p hf0 hsub hlt
  exact ⟨inferInstance, hf0, hfg, hsub, hlt, hg0, hg_mu.trans hf_mu, hg_lam.trans hf_lam⟩

private noncomputable def quotQuotSMulTopEquivQuotSup {R : Type*} [CommRing R] (I : Ideal R)
    (r : R) :
    ((R ⧸ I) ⧸ (r • (⊤ : Submodule R (R ⧸ I)))) ≃ₗ[R] (R ⧸ (I ⊔ Ideal.span {r})) := by
  let q : (R ⧸ I) →ₗ[R] (R ⧸ (I ⊔ Ideal.span {r})) :=
    Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {r})
  have hq_surj : Function.Surjective q := Submodule.factor_surjective le_sup_left
  have hker : LinearMap.ker q = r • (⊤ : Submodule R (R ⧸ I)) := by
    ext z
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I z
    change (Submodule.Quotient.mk a : R ⧸ (I ⊔ Ideal.span {r})) = 0 ↔
      Submodule.Quotient.mk a ∈ r • (⊤ : Submodule R (R ⧸ I))
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · obtain ⟨i, hi, b, hb, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have hmk : (Submodule.Quotient.mk (i + r * c) : R ⧸ I) =
          r • Submodule.Quotient.mk c := by
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero I).mpr hi, zero_add,
          ← smul_eq_mul, Submodule.Quotient.mk_smul]
      rw [hmk]
      exact Submodule.smul_mem_pointwise_smul _ r ⊤ Submodule.mem_top
    · obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ r ⊤).mp ha
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective I w
      change r • (Submodule.Quotient.mk c : R ⧸ I) = Submodule.Quotient.mk a at hw
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq] at hw
      have hrc : r * c ∈ I ⊔ Ideal.span {r} :=
        Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩)
      have ha_eq : a = r * c - (r * c - a) := by ring
      rw [ha_eq]
      exact sub_mem hrc (Ideal.mem_sup_left hw)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hq_surj)

/-- Explicit `[Nontrivial]` witness for `exists_charGen_sub_mem_span_C_pow_of_quotSMulTop_equiv`
over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$: the pseudo-null-free torsion modules
$M = \Lambda / (X)$ and $N = \Lambda / (X + p)$ have distinct characteristic ideals $(X) \neq
(X + p)$, nontrivial isomorphic reductions modulo $p \Lambda$, and characteristic generators
congruent modulo $(p)$. -/
theorem exists_charGen_sub_mem_span_C_pow_padic_witness (p : ℕ) [Fact p.Prime] :
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}
    let N := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)}
    IsPseudoNullFree ℤ_[p]⟦X⟧ M ∧ IsPseudoNullFree ℤ_[p]⟦X⟧ N ∧
      Nontrivial (M ⧸ ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 • (⊤ : Submodule ℤ_[p]⟦X⟧ M))) ∧
      charIdeal ℤ_[p]⟦X⟧ M ≠ charIdeal ℤ_[p]⟦X⟧ N ∧
      Nonempty ((M ⧸ ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 • (⊤ : Submodule ℤ_[p]⟦X⟧ M))) ≃ₗ[ℤ_[p]⟦X⟧]
        (N ⧸ ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 • (⊤ : Submodule ℤ_[p]⟦X⟧ N)))) ∧
      ∃ F_M F_N : ℤ_[p]⟦X⟧, charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {F_M} ∧
        charIdeal ℤ_[p]⟦X⟧ N = Ideal.span {F_N} ∧
        F_M - F_N ∈ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} := by
  intro M N
  have : IsPseudoNullFree ℤ_[p]⟦X⟧ M := isPseudoNullFree_padicPowerSeries_quotient_X p
  have hP := padic_isDistinguished_X_add_C_p p
  have hirr : Irreducible (Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) :=
    hP.monic.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C (p : ℤ_[p]))
  have hprime : Prime (X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) := by
    have hp_coe : Prime ((Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) :=
      hP.prime_coe_iff.mpr hirr.prime
    simpa only [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C] using hp_coe
  have : IsPseudoNullFree ℤ_[p]⟦X⟧ N := by
    have h1 := isPseudoNullFree_quotient_span_prime_pow hprime 1
    rwa [pow_one] at h1
  have hM_tors : Module.IsTorsion ℤ_[p]⟦X⟧ M :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self X)
      (mem_nonZeroDivisors_of_ne_zero X_ne_zero)
  have hN_tors : Module.IsTorsion ℤ_[p]⟦X⟧ N :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hprime.ne_zero)
  have hsup_eq : Ideal.span {(X : ℤ_[p]⟦X⟧)} ⊔ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} =
      Ideal.span {(X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)} ⊔
        Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem : (X + C (p : ℤ_[p])) - (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 ∈
          Ideal.span {(X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)} ⊔
            Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} :=
        sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      convert hmem using 1
      ring
    · rw [Ideal.span_singleton_le_iff_mem]
      have hmem : (X : ℤ_[p]⟦X⟧) + (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 ∈
          Ideal.span {(X : ℤ_[p]⟦X⟧)} ⊔ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} :=
        add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      convert hmem using 1
      ring
  let eM := quotQuotSMulTopEquivQuotSup (Ideal.span {(X : ℤ_[p]⟦X⟧)})
    ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1)
  let eN := quotQuotSMulTopEquivQuotSup (Ideal.span {(X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)})
    ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1)
  let e : (M ⧸ ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 • (⊤ : Submodule ℤ_[p]⟦X⟧ M))) ≃ₗ[ℤ_[p]⟦X⟧]
      (N ⧸ ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 • (⊤ : Submodule ℤ_[p]⟦X⟧ N))) :=
    eM.trans ((Submodule.quotEquivOfEq _ _ hsup_eq).trans eN.symm)
  have hnt : Nontrivial (M ⧸ ((C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 • (⊤ : Submodule ℤ_[p]⟦X⟧ M))) := by
    refine eM.toEquiv.nontrivial_congr.mpr (Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_)
    have hle_max : Ideal.span {(X : ℤ_[p]⟦X⟧)} ⊔ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} ≤
        maximalIdeal ℤ_[p]⟦X⟧ := by
      rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p]
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (by simp)
      · rw [pow_one, Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (by simp)
    exact (maximalIdeal.isMaximal ℤ_[p]⟦X⟧).ne_top (top_le_iff.mp (htop ▸ hle_max))
  have hchar_ne : charIdeal ℤ_[p]⟦X⟧ M ≠ charIdeal ℤ_[p]⟦X⟧ N := by
    rw [charIdeal_quotient_span_singleton X_ne_zero,
      charIdeal_quotient_span_singleton hprime.ne_zero]
    intro heq
    have hmem : (X + C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ∈ Ideal.span {(X : ℤ_[p]⟦X⟧)} :=
      heq ▸ Ideal.mem_span_singleton_self _
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hc := congrArg constantCoeff hq
    simp only [map_add, map_mul, constantCoeff_X, constantCoeff_C, zero_add, zero_mul] at hc
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hc
  exact ⟨‹_›, ‹_›, hnt, hchar_ne, ⟨e⟩,
    exists_charGen_sub_mem_span_C_pow_of_quotSMulTop_equiv hM_tors hN_tors e⟩

/-! ### 5. Hypothesis-sharpness counterexamples over `ℤ_[p]⟦X⟧` -/

/-- **Sharpness counterexample for `seriesMu_eq_and_seriesLambda_eq_of_sub_mem_span_C_pow` at
`m = seriesMu ℤ_[p] f`**: for `f = C p`, `g = C p * X`, and `m = 1`, one has `f ≠ 0`, `g ≠ 0`,
`f - g ∈ Ideal.span {(C p) ^ 1}`, and `seriesMu ℤ_[p] f = 1 = m`, while
`seriesLambda ℤ_[p] f = 0 ≠ 1 = seriesLambda ℤ_[p] g`. -/
theorem seriesLambda_ne_of_sub_mem_span_C_pow_counterexample (p : ℕ) [Fact p.Prime] :
    let f : ℤ_[p]⟦X⟧ := C (p : ℤ_[p])
    let g : ℤ_[p]⟦X⟧ := C (p : ℤ_[p]) * X
    f ≠ 0 ∧ g ≠ 0 ∧ f - g ∈ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} ∧
      seriesMu ℤ_[p] f = 1 ∧ seriesMu ℤ_[p] g = 1 ∧
      seriesLambda ℤ_[p] f = 0 ∧ seriesLambda ℤ_[p] g = 1 ∧
      seriesLambda ℤ_[p] g ≠ seriesLambda ℤ_[p] f := by
  intro f g
  have hf0 : f ≠ 0 := padic_C_p_ne_zero p
  have hg0 : g ≠ 0 := mul_ne_zero hf0 X_ne_zero
  have hsub : f - g ∈ Ideal.span {(C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1} :=
    Ideal.mem_span_singleton.mpr ⟨1 - X, by dsimp [f, g]; ring⟩
  have hf_mu : seriesMu ℤ_[p] f = 1 := by
    simpa only [pow_one] using seriesMu_C_pow PadicInt.irreducible_p 1
  have hf_lam : seriesLambda ℤ_[p] f = 0 := by
    simpa only [pow_one] using seriesLambda_C_pow PadicInt.irreducible_p 1
  obtain ⟨-, hg_mu, hg_lam, -⟩ := seriesMu_and_seriesLambda_padic_witness p
  exact ⟨hf0, hg0, hsub, hf_mu, hg_mu, hf_lam, hg_lam, by rw [hg_lam, hf_lam]; decide⟩

/-- **Sharpness counterexample for constant-term divisibility rigidity (`f = 1, g = X`)**: over
$\mathbb{Z}_p\llbracket X \rrbracket$, `1 ∣ X` and `X ≠ 0`, but `constantCoeff X = 0` and `1` is
not associated to `X`. -/
theorem not_associated_one_X_padic (p : ℕ) [Fact p.Prime] :
    (1 : ℤ_[p]⟦X⟧) ∣ (X : ℤ_[p]⟦X⟧) ∧ (X : ℤ_[p]⟦X⟧) ≠ 0 ∧
      constantCoeff (X : ℤ_[p]⟦X⟧) = 0 ∧ ¬ Associated (1 : ℤ_[p]⟦X⟧) (X : ℤ_[p]⟦X⟧) := by
  refine ⟨one_dvd X, X_ne_zero, constantCoeff_X, fun h ↦ ?_⟩
  have hu : IsUnit (X : ℤ_[p]⟦X⟧) := h.symm.isUnit_iff.mpr isUnit_one
  rw [isUnit_iff_constantCoeff, constantCoeff_X] at hu
  exact not_isUnit_zero hu

/-- **Sharpness counterexample for `associated_of_dvd_of_associated_constantCoeff` satisfying all
remaining hypotheses (`f = X, g = X ^ 2`)**: `X ∣ X ^ 2`, `X ^ 2 ≠ 0`, and
`Associated (constantCoeff X) (constantCoeff (X ^ 2))` all hold while
`constantCoeff (X ^ 2) = 0` and `¬ Associated X (X ^ 2)`. -/
theorem not_associated_X_X_sq_padic (p : ℕ) [Fact p.Prime] :
    (X : ℤ_[p]⟦X⟧) ∣ (X : ℤ_[p]⟦X⟧) ^ 2 ∧ (X : ℤ_[p]⟦X⟧) ^ 2 ≠ 0 ∧
      Associated (constantCoeff (X : ℤ_[p]⟦X⟧)) (constantCoeff ((X : ℤ_[p]⟦X⟧) ^ 2)) ∧
      constantCoeff ((X : ℤ_[p]⟦X⟧) ^ 2) = 0 ∧
      ¬ Associated (X : ℤ_[p]⟦X⟧) ((X : ℤ_[p]⟦X⟧) ^ 2) := by
  have hc2 : constantCoeff ((X : ℤ_[p]⟦X⟧) ^ 2) = 0 := by simp
  refine ⟨⟨X, sq X⟩, pow_ne_zero 2 X_ne_zero, by rw [constantCoeff_X, hc2], hc2, fun h ↦ ?_⟩
  have hmul : Associated ((X : ℤ_[p]⟦X⟧) * X) X := by simpa only [sq] using h.symm
  have hu : IsUnit (X : ℤ_[p]⟦X⟧) := isUnit_of_associated_mul hmul X_ne_zero
  rw [isUnit_iff_constantCoeff, constantCoeff_X] at hu
  exact not_isUnit_zero hu

/-- **Sharpness counterexample for `dvd_of_dvd_C_pow_mul_of_seriesMu_le` when
`seriesMu O f ≤ seriesMu O g` fails**: over $\mathbb{Z}_p\llbracket X \rrbracket$, `C p` divides
`(C p) ^ 1 * X` and `X ≠ 0`, while `seriesMu ℤ_[p] (C p) = 1 > 0 = seriesMu ℤ_[p] X` and
`¬ C p ∣ X`. -/
theorem not_dvd_of_dvd_C_pow_mul_counterexample (p : ℕ) [Fact p.Prime] :
    (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ∣ (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ^ 1 * X ∧
      (X : ℤ_[p]⟦X⟧) ≠ 0 ∧
      seriesMu ℤ_[p] (X : ℤ_[p]⟦X⟧) < seriesMu ℤ_[p] (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ∧
      ¬ (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ∣ (X : ℤ_[p]⟦X⟧) := by
  have hmu_Cp : seriesMu ℤ_[p] (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) = 1 := by
    simpa only [pow_one] using seriesMu_C_pow PadicInt.irreducible_p 1
  refine ⟨⟨X, by ring⟩, X_ne_zero, by rw [padic_seriesMu_X p, hmu_Cp]; exact Nat.zero_lt_one,
    fun hdvd ↦ ?_⟩
  have hle : 1 ≤ seriesMu ℤ_[p] (X : ℤ_[p]⟦X⟧) :=
    (C_pow_dvd_iff_le_seriesMu PadicInt.irreducible_p X_ne_zero (k := 1)).mp (by rwa [pow_one])
  rw [padic_seriesMu_X p] at hle
  exact Nat.not_succ_le_zero 0 hle

end PadicWitnesses

end TauCeti.Iwasawa
