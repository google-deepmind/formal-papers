module

public import PaperLib.RingTheory.NovikovSeries.Residue
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.NovikovSeries.Valuation

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Localization.Ideal

/-!
# Valuation Subrings, Fraction Fields, and Bézout Criteria for Novikov Rings

This module develops the valuation-subring identification, fraction-field presentation,
divisibility, two-way valuation-ring criteria, and zero-period Bézout separation of the nonnegative
Novikov subring `nonnegSubring R N` (`Λ₀(R, H, N)`) and its positive-period ideal `posIdeal R N`
(`Λ₊(R, H, N)`) inside `NovikovSeries R H N`:

1. **Valuation-subring identification and fraction-field presentation**:
   - Whenever `R` is nontrivial and `AddMonoidAlgebra R H` has no zero divisors,
     `(periodValuation N).integer = nonnegSubring R N` and `posIdeal R N` is the open unit ball
     `{a | periodValuation N a < 1}`.
   - Over any ring `R` and additive group `H`, every series `a` is cleared into `nonnegSubring R N`
     on the left by a monomial `single g 1` of nonnegative period `0 ≤ N g`.
   - Over a field `F` and abelian group `H` with injective `N : H →+ ℝ`,
     `NovikovSeries F H N` is a localization of `nonnegSubring F N` at its nonzerodivisors
     (`IsFractionRing`), giving
     `fractionRingNonnegSubringAlgEquiv` and
     `fractionRingNonnegSubringEquiv : FractionRing (nonnegSubring F N) ≃+* NovikovSeries F H N`.
2. **Valuation-domain criteria and separation from Bézout domains**:
   - Over a field `F` with injective `N : H →+ ℝ`, `nonnegSubring F N` is a valuation domain
     (hence local, Bézout, and integrally closed), with `a ∣ b ↔ a.order ≤ b.order` and
     `Associated a b ↔ a.order = b.order` for nonzero `a, b`.
   - Exact two-way criteria: for any field `F`, abelian group `H`, and `N : H →+ ℝ`,
     `IsDomain (nonnegSubring F N) ∧ PreValuationRing (nonnegSubring F N) ↔ Function.Injective N`
     (and `ValuationRing (nonnegSubring F N) ↔ Function.Injective N` when `F[H]` has no zero
     divisors); for any integral domain `R` with injective `N ≠ 0`,
     `ValuationRing (nonnegSubring R N) ↔ IsField R`.
   - At `N = 0` on `H = ℤ` over a field `F`, `nonnegSubring F (0 : ℤ →+ ℝ) ≃+* F[T;T⁻¹]` is an
     integral domain and principal ideal ring (hence Bézout), yet neither local nor a valuation
     ring, witnessed over `ℚ` by coprime incomparable nonunits `1 - e^1` and `1 + e^1`.

For the prime spectrum, Krull dimension `1`, discrete-period power-series isomorphism
`F⟦X⟧ ≃ₐ[F] nonnegSubring F N`, four-way discrete valuation ring equivalence, and dense-period
idempotent maximal ideals, see `PaperLib.RingTheory.NovikovSeries.DiscreteValuation`.

## Main declarations

- `TauCeti.NovikovSeries.periodValuation_integer_eq_nonnegSubring`,
  `TauCeti.NovikovSeries.mem_nonnegSubring_iff_periodValuation_le_one`,
  `TauCeti.NovikovSeries.mem_posIdeal_iff_periodValuation_lt_one`
- `TauCeti.NovikovSeries.exists_nonneg_period_single_mul_mem_nonnegSubring`,
  `TauCeti.NovikovSeries.isFractionRing_nonnegSubring_of_injective`,
  `TauCeti.NovikovSeries.fractionRingNonnegSubringAlgEquiv`,
  `TauCeti.NovikovSeries.fractionRingNonnegSubringEquiv`
- `TauCeti.NovikovSeries.dvd_iff_order_le_of_injective`,
  `TauCeti.NovikovSeries.associated_iff_order_eq_of_injective`,
  `TauCeti.NovikovSeries.preValuationRing_nonnegSubring_of_injective`,
  `TauCeti.NovikovSeries.valuationRing_nonnegSubring_of_injective`,
  `TauCeti.NovikovSeries.isBezout_nonnegSubring_of_injective`,
  `TauCeti.NovikovSeries.isIntegrallyClosed_nonnegSubring_of_injective`,
  `TauCeti.NovikovSeries.isDomain_and_preValuationRing_nonnegSubring_iff`,
  `TauCeti.NovikovSeries.isDomain_and_valuationRing_nonnegSubring_iff`,
  `TauCeti.NovikovSeries.valuationRing_nonnegSubring_iff`,
  `TauCeti.NovikovSeries.valuationRing_nonnegSubring_iff_isField`
- `TauCeti.NovikovSeries.nonnegSubringZeroIntEquivLaurentPolynomial`,
  `TauCeti.NovikovSeries.isPrincipalIdealRing_nonnegSubring_zero_int`,
  `TauCeti.NovikovSeries.not_isLocalRing_nonnegSubring_zero_int`,
  `TauCeti.NovikovSeries.exists_coprime_nonunits_not_dvd_nonnegSubring_rat_zero_int`

## References

* Mohammed Abouzaid, Yohsuke Imagi, *Nearby Special Lagrangians*, arXiv:2112.10385 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped LaurentPolynomial Polynomial

namespace TauCeti.NovikovSeries

/-! ### Valuation-subring identification and fraction-field presentation -/

section ValuationInteger

variable {R H : Type*} [Ring R] [Nontrivial R] [AddMonoid H]
  [NoZeroDivisors (AddMonoidAlgebra R H)]

/-- As subrings of `NovikovSeries R H N`, the valuation integer subring
`(periodValuation N).integer` coincides with the nonnegative Novikov subring `nonnegSubring R N`. -/
@[simp]
theorem periodValuation_integer_eq_nonnegSubring (N : H →+ ℝ) :
    (periodValuation (R := R) N).integer = nonnegSubring R N := by
  ext a
  rw [Valuation.mem_integer_iff, mem_nonnegSubring, ← mem_periodFiltration,
    ← periodValuation_le_iff (R := R) N a 0]
  simp

/-- An element `a : NovikovSeries R H N` lies in `nonnegSubring R N` if and only if
`periodValuation N a ≤ 1`. -/
@[grind =]
theorem mem_nonnegSubring_iff_periodValuation_le_one {N : H →+ ℝ} {a : NovikovSeries R H N} :
    a ∈ nonnegSubring R N ↔ periodValuation N a ≤ 1 := by
  rw [← periodValuation_integer_eq_nonnegSubring, Valuation.mem_integer_iff]

/-- An element `a : nonnegSubring R N` lies in `posIdeal R N` if and only if
`periodValuation N (a : NovikovSeries R H N) < 1`. -/
@[grind =]
theorem mem_posIdeal_iff_periodValuation_lt_one {N : H →+ ℝ} {a : nonnegSubring R N} :
    a ∈ posIdeal R N ↔ periodValuation N (a : NovikovSeries R H N) < 1 := by
  have hlt : periodValuation N (a : NovikovSeries R H N) < 1 ↔
      (a : NovikovSeries R H N) = 0 ∨ 0 < (a : NovikovSeries R H N).order := by
    simpa using periodValuation_lt_iff (R := R) N (a : NovikovSeries R H N) 0
  rw [hlt, mem_posIdeal]
  refine ⟨fun ha ↦ ?_, fun ha h hh ↦ ?_⟩
  · by_cases ha0 : (a : NovikovSeries R H N) = 0
    · exact Or.inl ha0
    · obtain ⟨g, hg, hord⟩ := exists_coeff_ne_zero_and_period_eq_order ha0
      exact Or.inr <| hord ▸ lt_of_not_ge fun hle ↦ hg (ha g hle)
  · rcases ha with ha0 | hord
    · simp [ha0]
    · exact coeff_eq_zero_of_lt_order (hh.trans_lt hord)

end ValuationInteger

section MonomialClearing

variable {R H : Type*} [Ring R] [AddGroup H] {N : H →+ ℝ}

private lemma exists_pos_period_of_ne_zero (hN0 : N ≠ 0) : ∃ γ : H, 0 < N γ := by
  obtain ⟨γ, hγ⟩ := DFunLike.ne_iff.1 hN0
  rw [AddMonoidHom.zero_apply] at hγ
  rcases hγ.lt_or_gt with hlt | hgt
  · exact ⟨-γ, by simpa using hlt⟩
  · exact ⟨γ, hgt⟩

/-- Every Novikov series `a : NovikovSeries R H N` over an additive group `H` can be multiplied into
`nonnegSubring R N` on the left by a monomial `single g 1` of nonnegative period `0 ≤ N g`. -/
theorem exists_nonneg_period_single_mul_mem_nonnegSubring (a : NovikovSeries R H N) :
    ∃ g : H, 0 ≤ N g ∧ single g (1 : R) * a ∈ nonnegSubring R N := by
  obtain ⟨C, haC⟩ := exists_mem_periodFiltration a
  by_cases hN0 : N = 0
  · refine ⟨0, (map_zero N).ge, mem_nonnegSubring.2 fun h hh ↦ ?_⟩
    simp [hN0] at hh
  · obtain ⟨γ₀, hγ₀⟩ := exists_pos_period_of_ne_zero hN0
    obtain ⟨m, hm⟩ := Archimedean.arch (-C) hγ₀
    refine ⟨m • γ₀, (map_nsmul N m γ₀).symm ▸ nsmul_nonneg hγ₀.le m, ?_⟩
    have hprod : single (m • γ₀) (1 : R) * a ∈ periodFiltration R N (N (m • γ₀) + C) :=
      mul_mem_periodFiltration (single_mem_periodFiltration (m • γ₀) 1) haC
    rw [mem_nonnegSubring, ← mem_periodFiltration]
    exact antitone_periodFiltration (by rw [map_nsmul]; linarith) hprod

end MonomialClearing

section FractionRingPresentation

variable {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ}

/-- When `N : H →+ ℝ` is injective on an abelian group `H` over a semiring without zero
divisors, `AddMonoidAlgebra R H` has no zero divisors. -/
theorem noZeroDivisors_addMonoidAlgebra_of_injective {R : Type*} [Semiring R] [NoZeroDivisors R]
    (hN : Function.Injective N) : NoZeroDivisors (AddMonoidAlgebra R H) := by
  have : UniqueSums H := UniqueSums.of_injective_addHom N.toAddHom hN inferInstance
  infer_instance

/-- When `N : H →+ ℝ` is injective on an abelian group `H` over an integral domain `R`,
`nonnegSubring R N` is an integral domain. -/
theorem isDomain_nonnegSubring_of_injective {R : Type*} [CommRing R] [IsDomain R]
    (hN : Function.Injective N) : IsDomain (nonnegSubring R N) := by
  have := noZeroDivisors_addMonoidAlgebra_of_injective hN (R := R)
  infer_instance

private lemma exists_single_mul_one_sub_of_injective (hN : Function.Injective N)
    {a : NovikovSeries F H N} (ha : a ≠ 0) :
    ∃ (h : H) (r : Fˣ) (b : nonnegSubring F N), b ∈ posIdeal F N ∧
      a = single h (r : F) * (1 - (b : NovikovSeries F H N)) := by
  obtain ⟨h, hcoeff, hord⟩ := exists_coeff_ne_zero_and_period_eq_order ha
  let r : Fˣ := Units.mk0 (a.coeff h) hcoeff
  let c : NovikovSeries F H N := 1 - single (-h) (r⁻¹ : F) * a
  have hc_pos : ∀ g : H, N g ≤ 0 → c.coeff g = 0 := by
    intro g hg
    have hmul : (single (-h) (r⁻¹ : F) * a).coeff g = (r⁻¹ : F) * a.coeff (h + g) := by
      conv_lhs => rw [← neg_add_cancel_left h g]
      exact coeff_single_mul_add (-h) (r⁻¹ : F) a (h + g)
    rw [show c.coeff g = (1 : NovikovSeries F H N).coeff g -
      (single (-h) (r⁻¹ : F) * a).coeff g from coeff_sub _ _ g, hmul]
    by_cases hg0 : g = 0
    · subst hg0
      rw [one_def, coeff_single_same, add_zero]
      exact sub_eq_zero.2 (inv_mul_cancel₀ r.ne_zero).symm
    · have hNg : N g < 0 := lt_of_le_of_ne hg fun h0 ↦ hg0 (hN (h0.trans (map_zero N).symm))
      have hlt : N (h + g) < a.order := by rw [map_add, hord]; linarith
      rw [one_def, coeff_single_of_ne hg0, coeff_eq_zero_of_lt_order hlt, mul_zero, sub_zero]
  let b : nonnegSubring F N := ⟨c, mem_nonnegSubring.2 fun g hg ↦ hc_pos g hg.le⟩
  refine ⟨h, r, b, mem_posIdeal.2 hc_pos, ?_⟩
  change a = single h (r : F) * (1 - (1 - single (-h) (r⁻¹ : F) * a))
  rw [sub_sub_cancel, ← mul_assoc, single_mul_single, add_neg_cancel, mul_inv_cancel₀ r.ne_zero,
    ← one_def, one_mul]

private lemma isUnit_of_injective (hN : Function.Injective N)
    {a : NovikovSeries F H N} (ha : a ≠ 0) : IsUnit a := by
  obtain ⟨h, r, b, hb, hab⟩ := exists_single_mul_one_sub_of_injective hN ha
  rw [hab]
  exact (isUnit_single h r.isUnit).mul
    (by simpa using (unitsOneSub hb).isUnit.map (nonnegSubring F N).subtype)

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, the canonical inclusion
exhibits `NovikovSeries F H N` as a localization of `nonnegSubring F N` at its nonzerodivisors
(i.e. as its fraction field). -/
theorem isFractionRing_nonnegSubring_of_injective (hN : Function.Injective N) :
    IsFractionRing (nonnegSubring F N) (NovikovSeries F H N) := by
  let _ : IsDomain (nonnegSubring F N) := isDomain_nonnegSubring_of_injective (R := F) hN
  refine
    { map_units := fun ⟨y, hy⟩ ↦
        isUnit_of_injective hN (Subtype.coe_injective.ne (mem_nonZeroDivisors_iff_ne_zero.1 hy))
      surj := fun z ↦ ?_
      exists_of_eq := fun hxy ↦ ⟨1, by simpa using Subtype.ext hxy⟩ }
  obtain ⟨g, hg, hga⟩ := exists_nonneg_period_single_mul_mem_nonnegSubring z
  let s : nonnegSubring F N := ⟨single g 1, single_mem_nonnegSubring hg 1⟩
  have hs0 : s ≠ 0 := fun hs ↦ one_ne_zero (single_eq_zero_iff.1 (congrArg Subtype.val hs))
  exact ⟨(⟨single g 1 * z, hga⟩, ⟨s, mem_nonZeroDivisors_of_ne_zero hs0⟩), mul_comm z _⟩

/-- Canonical `nonnegSubring F N`-algebra isomorphism
`FractionRing (nonnegSubring F N) ≃ₐ[nonnegSubring F N] NovikovSeries F H N` when `F` is a field
and `N : H →+ ℝ` is injective. -/
def fractionRingNonnegSubringAlgEquiv (hN : Function.Injective N) :
    FractionRing (nonnegSubring F N) ≃ₐ[nonnegSubring F N] NovikovSeries F H N := by
  let _ : IsFractionRing (nonnegSubring F N) (NovikovSeries F H N) :=
    isFractionRing_nonnegSubring_of_injective (F := F) hN
  exact IsLocalization.algEquiv (nonZeroDivisors (nonnegSubring F N))
    (FractionRing (nonnegSubring F N)) (NovikovSeries F H N)

/-- Unfolding characterization of `fractionRingNonnegSubringAlgEquiv`. -/
theorem fractionRingNonnegSubringAlgEquiv_def (hN : Function.Injective N)
    [IsFractionRing (nonnegSubring F N) (NovikovSeries F H N)] :
    fractionRingNonnegSubringAlgEquiv (F := F) hN =
      IsLocalization.algEquiv (nonZeroDivisors (nonnegSubring F N))
        (FractionRing (nonnegSubring F N)) (NovikovSeries F H N) := by rfl

/-- `fractionRingNonnegSubringAlgEquiv` commutes with the canonical localization map. -/
theorem fractionRingNonnegSubringAlgEquiv_algebraMap (hN : Function.Injective N)
    (a : nonnegSubring F N) :
    fractionRingNonnegSubringAlgEquiv (F := F) hN
      (algebraMap (nonnegSubring F N) (FractionRing (nonnegSubring F N)) a) =
      (a : NovikovSeries F H N) :=
  (fractionRingNonnegSubringAlgEquiv (F := F) hN).commutes a

/-- `(fractionRingNonnegSubringAlgEquiv hN).symm` sends `a : nonnegSubring F N` to
`algebraMap (nonnegSubring F N) (FractionRing (nonnegSubring F N)) a`. -/
@[simp]
theorem fractionRingNonnegSubringAlgEquiv_symm_coe (hN : Function.Injective N)
    (a : nonnegSubring F N) :
    (fractionRingNonnegSubringAlgEquiv (F := F) hN).symm (a : NovikovSeries F H N) =
      algebraMap (nonnegSubring F N) (FractionRing (nonnegSubring F N)) a := by
  apply (fractionRingNonnegSubringAlgEquiv (F := F) hN).injective
  rw [AlgEquiv.apply_symm_apply, fractionRingNonnegSubringAlgEquiv_algebraMap]

/-- Canonical ring isomorphism `FractionRing (nonnegSubring F N) ≃+* NovikovSeries F H N` when
`F` is a field and `N : H →+ ℝ` is injective. -/
def fractionRingNonnegSubringEquiv (hN : Function.Injective N) :
    FractionRing (nonnegSubring F N) ≃+* NovikovSeries F H N :=
  (fractionRingNonnegSubringAlgEquiv (F := F) hN).toRingEquiv

/-- Unfolding characterization of `fractionRingNonnegSubringEquiv`. -/
theorem fractionRingNonnegSubringEquiv_def (hN : Function.Injective N) :
    fractionRingNonnegSubringEquiv (F := F) hN =
      (fractionRingNonnegSubringAlgEquiv (F := F) hN).toRingEquiv := by rfl

/-- `fractionRingNonnegSubringEquiv` commutes with the canonical localization map. -/
@[simp]
theorem fractionRingNonnegSubringEquiv_algebraMap (hN : Function.Injective N)
    (a : nonnegSubring F N) :
    fractionRingNonnegSubringEquiv (F := F) hN
      (algebraMap (nonnegSubring F N) (FractionRing (nonnegSubring F N)) a) =
      (a : NovikovSeries F H N) :=
  (fractionRingNonnegSubringAlgEquiv (F := F) hN).commutes a

/-- `(fractionRingNonnegSubringEquiv hN).symm` sends `a : nonnegSubring F N` to
`algebraMap (nonnegSubring F N) (FractionRing (nonnegSubring F N)) a`. -/
@[simp]
theorem fractionRingNonnegSubringEquiv_symm_coe (hN : Function.Injective N)
    (a : nonnegSubring F N) :
    (fractionRingNonnegSubringEquiv (F := F) hN).symm (a : NovikovSeries F H N) =
      algebraMap (nonnegSubring F N) (FractionRing (nonnegSubring F N)) a := by
  apply (fractionRingNonnegSubringEquiv (F := F) hN).injective
  rw [RingEquiv.apply_symm_apply, fractionRingNonnegSubringEquiv_algebraMap]

end FractionRingPresentation

/-! ### Valuation-domain criterion and separation from Bézout domains -/

section OrderNonneg

variable {R H : Type*} [Ring R] [AddMonoid H] {N : H →+ ℝ}

/-- Every nonzero element `a ∈ nonnegSubring R N` has nonnegative order `0 ≤ a.order`. -/
theorem order_nonneg_of_mem_nonnegSubring {a : NovikovSeries R H N}
    (ha : a ∈ nonnegSubring R N) (ha0 : a ≠ 0) :
    0 ≤ a.order := by
  obtain ⟨h, hh, hord⟩ := exists_coeff_ne_zero_and_period_eq_order ha0
  exact hord ▸ le_of_not_gt fun hlt ↦ hh (mem_nonnegSubring.1 ha h hlt)

/-- An element `a : nonnegSubring R N` with `a ≠ 0` belongs to `posIdeal R N` if and only if
`0 < (a : NovikovSeries R H N).order`. -/
theorem mem_posIdeal_iff_order_pos {a : nonnegSubring R N} (ha : a ≠ 0) :
    a ∈ posIdeal R N ↔ 0 < (a : NovikovSeries R H N).order := by
  have ha0 : (a : NovikovSeries R H N) ≠ 0 := Subtype.coe_injective.ne ha
  rw [mem_posIdeal]
  refine ⟨fun hpos ↦ ?_, fun hord h hh ↦ coeff_eq_zero_of_lt_order (hh.trans_lt hord)⟩
  obtain ⟨g, hg, hord⟩ := exists_coeff_ne_zero_and_period_eq_order ha0
  exact hord ▸ lt_of_not_ge fun hle ↦ hg (hpos g hle)

end OrderNonneg

section ValuationDomainInjective

variable {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ}

/-- Every nonzero element `a : nonnegSubring F N` (with `F` a field and `N` injective) is associated
in `nonnegSubring F N` to the least-period monomial `⟨single h 1, ...⟩` where
`N h = a.order`. -/
theorem exists_associated_single_of_injective (hN : Function.Injective N)
    {a : nonnegSubring F N} (ha : a ≠ 0) :
    ∃ h : H, ∃ hh : 0 ≤ N h, N h = (a : NovikovSeries F H N).order ∧
      Associated a (⟨single h 1, single_mem_nonnegSubring hh 1⟩ : nonnegSubring F N) := by
  have ha0 : (a : NovikovSeries F H N) ≠ 0 := Subtype.coe_injective.ne ha
  obtain ⟨h, r, b, hb, hab⟩ := exists_single_mul_one_sub_of_injective hN ha0
  have hord : N h = (a : NovikovSeries F H N).order := by
    have := noZeroDivisors_addMonoidAlgebra_of_injective hN (R := F)
    have h1b : (1 - (b : NovikovSeries F H N)) ≠ 0 := by
      simpa using Subtype.coe_injective.ne (unitsOneSub hb).ne_zero
    have hord1b : (1 - (b : NovikovSeries F H N)).order = 0 := by
      have hc0 : (1 - (b : NovikovSeries F H N)).coeff 0 = 1 := by
        rw [coeff_sub, one_def, coeff_single_same, mem_posIdeal.1 hb 0 (map_zero N).le, sub_zero]
      refine le_antisymm ?_ (order_nonneg_of_mem_nonnegSubring (1 - b).property h1b)
      have hle0 := order_le_of_coeff_ne_zero (hc0.symm ▸ (one_ne_zero : (1 : F) ≠ 0))
      rwa [map_zero] at hle0
    rw [hab, order_mul (single_eq_zero_iff.not.2 r.ne_zero) h1b, order_single r.ne_zero,
      hord1b, add_zero]
  have hh : 0 ≤ N h := hord ▸ order_nonneg_of_mem_nonnegSubring a.property ha0
  let u : (nonnegSubring F N)ˣ :=
    Units.map (constNonnegSubring (R := F) (N := N)).toMonoidHom r * unitsOneSub hb
  refine ⟨h, hh, hord, u⁻¹, Subtype.ext ?_⟩
  have huval : ((u : nonnegSubring F N) : NovikovSeries F H N) =
      single 0 (r : F) * (1 - (b : NovikovSeries F H N)) := by simp [u]
  have hu : (a : NovikovSeries F H N) =
      single h 1 * ((u : nonnegSubring F N) : NovikovSeries F H N) := by
    rw [hab, huval, ← mul_assoc, single_mul_single, add_zero, one_mul]
  change (a : NovikovSeries F H N) *
    ((↑u⁻¹ : nonnegSubring F N) : NovikovSeries F H N) = single h 1
  rw [hu, mul_assoc, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, mul_one]

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, for nonzero
`a b : nonnegSubring F N`, `a` divides `b` in `nonnegSubring F N` if and only if
`a.order ≤ b.order`. -/
theorem dvd_iff_order_le_of_injective (hN : Function.Injective N)
    {a b : nonnegSubring F N} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ (a : NovikovSeries F H N).order ≤ (b : NovikovSeries F H N).order := by
  have := noZeroDivisors_addMonoidAlgebra_of_injective hN (R := F)
  have ha0 : (a : NovikovSeries F H N) ≠ 0 := Subtype.coe_injective.ne ha
  have hb0 : (b : NovikovSeries F H N) ≠ 0 := Subtype.coe_injective.ne hb
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hq0 : (q : NovikovSeries F H N) ≠ 0 := fun h0 ↦ hb0 <| by
      rw [hq, Subring.coe_mul, h0, mul_zero]
    have hord := congrArg order (congrArg Subtype.val hq)
    rw [Subring.coe_mul, order_mul ha0 hq0] at hord
    linarith [order_nonneg_of_mem_nonnegSubring q.property hq0]
  · obtain ⟨h, hh, hord_a, h_assoc_a⟩ := exists_associated_single_of_injective hN ha
    obtain ⟨g, hg, hord_b, h_assoc_b⟩ := exists_associated_single_of_injective hN hb
    have hgh : 0 ≤ N (g - h) := by rw [map_sub]; linarith
    have hdvd_single :
        (⟨single h 1, single_mem_nonnegSubring hh 1⟩ : nonnegSubring F N) ∣
          ⟨single g 1, single_mem_nonnegSubring hg 1⟩ :=
      ⟨⟨single (g - h) 1, single_mem_nonnegSubring hgh 1⟩, Subtype.ext <| by
        change single g (1 : F) = single h 1 * single (g - h) 1
        rw [single_mul_single, add_sub_cancel, one_mul]⟩
    exact h_assoc_a.dvd.trans (hdvd_single.trans h_assoc_b.symm.dvd)

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, nonzero elements
`a b : nonnegSubring F N` are associates if and only if `a.order = b.order`. -/
theorem associated_iff_order_eq_of_injective (hN : Function.Injective N)
    {a b : nonnegSubring F N} (ha : a ≠ 0) (hb : b ≠ 0) :
    Associated a b ↔ (a : NovikovSeries F H N).order = (b : NovikovSeries F H N).order := by
  let _ : IsDomain (nonnegSubring F N) := isDomain_nonnegSubring_of_injective (R := F) hN
  rw [← dvd_dvd_iff_associated, dvd_iff_order_le_of_injective hN ha hb,
    dvd_iff_order_le_of_injective hN hb ha, le_antisymm_iff]

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, `nonnegSubring F N`
satisfies `PreValuationRing` (divisibility is total). -/
theorem preValuationRing_nonnegSubring_of_injective (hN : Function.Injective N) :
    PreValuationRing (nonnegSubring F N) := by
  refine PreValuationRing.iff_dvd_total.2 ⟨fun a b ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; exact Or.inr (dvd_zero b)
  by_cases hb : b = 0
  · subst hb; exact Or.inl (dvd_zero a)
  rcases le_total (a : NovikovSeries F H N).order (b : NovikovSeries F H N).order with hle | hle
  · exact Or.inl ((dvd_iff_order_le_of_injective hN ha hb).2 hle)
  · exact Or.inr ((dvd_iff_order_le_of_injective hN hb ha).2 hle)

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, `nonnegSubring F N` is a
valuation domain (`ValuationRing`). -/
theorem valuationRing_nonnegSubring_of_injective [IsDomain (nonnegSubring F N)]
    (hN : Function.Injective N) :
    ValuationRing (nonnegSubring F N) :=
  have : PreValuationRing (nonnegSubring F N) := preValuationRing_nonnegSubring_of_injective hN
  .mk

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, `nonnegSubring F N` is a
Bézout domain (`IsBezout`). -/
theorem isBezout_nonnegSubring_of_injective (hN : Function.Injective N) :
    IsBezout (nonnegSubring F N) := by
  let _ : IsDomain (nonnegSubring F N) := isDomain_nonnegSubring_of_injective (R := F) hN
  let _ : ValuationRing (nonnegSubring F N) := valuationRing_nonnegSubring_of_injective hN
  infer_instance

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, `nonnegSubring F N` is an
integrally closed domain (`IsIntegrallyClosed`). -/
theorem isIntegrallyClosed_nonnegSubring_of_injective (hN : Function.Injective N) :
    IsIntegrallyClosed (nonnegSubring F N) := by
  let _ : IsDomain (nonnegSubring F N) := isDomain_nonnegSubring_of_injective (R := F) hN
  have : IsBezout (nonnegSubring F N) := isBezout_nonnegSubring_of_injective hN
  have : IsGCDMonoid (nonnegSubring F N) := inferInstance
  exact GCDMonoid.toIsIntegrallyClosed

end ValuationDomainInjective

section TwoWayValuationCriteria

private lemma not_dvd_and_not_dvd_in_laurentPolynomial {F : Type*} [Field F] :
    ¬ ((1 + LaurentPolynomial.T 1 : F[T;T⁻¹]) ∣
        (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2)) ∧
    ¬ ((1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 : F[T;T⁻¹]) ∣
        (1 + LaurentPolynomial.T 1)) := by
  have hclear (q : F[T;T⁻¹]) :
      ∃ (P : F[X]) (m : ℕ), q * LaurentPolynomial.T m = Polynomial.toLaurent P := by
    induction q using LaurentPolynomial.induction_on_mul_T with | _ f n =>
    exact ⟨f, n, by simp [LaurentPolynomial.mul_T_assoc]⟩
  have h1 : Polynomial.toLaurent (1 + Polynomial.X : F[X]) = 1 + LaurentPolynomial.T 1 := by simp
  have h2 : Polynomial.toLaurent (1 + Polynomial.X + Polynomial.X ^ 2 : F[X]) =
      1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 := by
    rw [map_add, map_add, _root_.map_one, Polynomial.toLaurent_X, Polynomial.toLaurent_X_pow]; rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨P, m, hPm⟩ := hclear q
    have hpoly : Polynomial.toLaurent ((1 + Polynomial.X) * P) =
        Polynomial.toLaurent ((1 + Polynomial.X + Polynomial.X ^ 2) * Polynomial.X ^ m) := by
      rw [_root_.map_mul, _root_.map_mul, h1, h2, ← hPm, ← mul_assoc, ← hq,
        Polynomial.toLaurent_X_pow]
    have hev := congrArg (Polynomial.eval (-1 : F)) ((Polynomial.toLaurent_inj _ _).1 hpoly)
    simp at hev
    exact pow_ne_zero m (neg_ne_zero.2 one_ne_zero) hev.symm
  · rintro ⟨q, hq⟩
    obtain ⟨P, m, hPm⟩ := hclear q
    have hpoly : Polynomial.toLaurent ((1 + Polynomial.X + Polynomial.X ^ 2) * P) =
        Polynomial.toLaurent (Polynomial.X ^ m * (1 + Polynomial.X)) := by
      rw [_root_.map_mul, _root_.map_mul, h1, h2, ← hPm, ← mul_assoc, ← hq,
        Polynomial.toLaurent_X_pow, mul_comm]
    have heq := (Polynomial.toLaurent_inj _ _).1 hpoly
    have hcopX : IsCoprime (1 + Polynomial.X + Polynomial.X ^ 2 : F[X]) Polynomial.X :=
      ⟨1, -(1 + Polynomial.X), by ring⟩
    have hdvd : (1 + Polynomial.X + Polynomial.X ^ 2 : F[X]) ∣ (1 + Polynomial.X) :=
      hcopX.pow_right.dvd_of_dvd_mul_left ⟨P, heq.symm⟩
    have h1X_ne : (1 + Polynomial.X : F[X]) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : F[X] ↦ p.coeff 1) h0
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right one_ne_zero, zero_add,
        Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd h1X_ne
    have hd1 : (1 + Polynomial.X : F[X]).natDegree = 1 := by compute_degree!
    have hd2 : (1 + Polynomial.X + Polynomial.X ^ 2 : F[X]).natDegree = 2 := by compute_degree!
    omega

private lemma not_isOfFinAddOrder_of_isDomain_addMonoidAlgebra
    {F G : Type*} [Field F] [AddCommGroup G] [IsDomain (AddMonoidAlgebra F G)]
    {g : G} (hg : g ≠ 0) : ¬ IsOfFinAddOrder g := by
  classical
  intro hfin
  have hpos : 0 < addOrderOf g := IsOfFinAddOrder.addOrderOf_pos hfin
  let s : AddMonoidAlgebra F G :=
    ∑ i ∈ Finset.range (addOrderOf g), (AddMonoidAlgebra.single g (1 : F)) ^ i
  have hprod : s * (AddMonoidAlgebra.single g (1 : F) - 1) = 0 := by
    have hgeom : ∀ n : ℕ,
        (∑ i ∈ Finset.range n, (AddMonoidAlgebra.single g (1 : F)) ^ i) *
          (AddMonoidAlgebra.single g (1 : F) - 1) =
          (AddMonoidAlgebra.single g (1 : F)) ^ n - 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    rw [hgeom, AddMonoidAlgebra.single_pow, one_pow, addOrderOf_nsmul_eq_zero,
      AddMonoidAlgebra.one_def, sub_self]
  have hg1_ne : AddMonoidAlgebra.single g (1 : F) - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : AddMonoidAlgebra F G ↦ x.coeff 0) h0
    rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hg.symm, zero_sub, AddMonoidAlgebra.coeff_zero,
      FunLike.coe_zero, Pi.zero_apply, neg_eq_zero] at hc
    exact one_ne_zero hc
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : AddMonoidAlgebra F G ↦ x.coeff 0) h0
    simp only [s, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.coeff_sum,
      sum_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      FunLike.coe_zero, Pi.zero_apply] at hc
    rw [Finset.sum_eq_single 0] at hc
    · simp at hc
    · intro i hi hi0
      have hig : i • g ≠ 0 := fun hz ↦
        hi0 (Nat.eq_zero_of_dvd_of_lt (addOrderOf_dvd_iff_nsmul_eq_zero.2 hz)
          (Finset.mem_range.1 hi))
      exact Finsupp.single_eq_of_ne hig.symm
    · exact fun h0mem ↦ absurd (Finset.mem_range.2 hpos) h0mem
  exact (mul_eq_zero.1 hprod).elim hs_ne hg1_ne

private lemma subsingleton_of_isDomain_of_preValuationRing_addMonoidAlgebra
    {F G : Type*} [Field F] [AddCommGroup G]
    [IsDomain (AddMonoidAlgebra F G)] [PreValuationRing (AddMonoidAlgebra F G)] :
    Subsingleton G := by
  classical
  refine subsingleton_of_forall_eq 0 fun g ↦ ?_
  by_contra hg
  have hinj : Function.Injective (fun m : ℤ ↦ m • g) :=
    injective_zsmul_iff_not_isOfFinAddOrder.2
      (not_isOfFinAddOrder_of_isDomain_addMonoidAlgebra (F := F) hg)
  have hfin_supp (x : AddMonoidAlgebra F G) :
      (Function.support fun m : ℤ ↦ x.coeff (m • g)).Finite :=
    ((Finsupp.fun_support_eq x.coeff ▸ x.coeff.support.finite_toSet).preimage hinj.injOn).subset
      fun _ hm ↦ hm
  let projFun (x : AddMonoidAlgebra F G) : F[T;T⁻¹] :=
    AddMonoidAlgebra.ofCoeff <|
      Finsupp.ofSupportFinite (fun m : ℤ ↦ x.coeff (m • g)) (hfin_supp x)
  have hproj_coeff (x : AddMonoidAlgebra F G) (m : ℤ) :
      (projFun x).coeff m = x.coeff (m • g) := by
    rw [AddMonoidAlgebra.coeff_ofCoeff]; exact congrFun Finsupp.ofSupportFinite_coe m
  let proj : AddMonoidAlgebra F G →+ F[T;T⁻¹] :=
    { toFun := projFun
      map_zero' := by ext m; simp [hproj_coeff]
      map_add' := fun x y ↦ by ext m; simp [hproj_coeff] }
  have hproj_apply (x : AddMonoidAlgebra F G) (m : ℤ) :
      (proj x).coeff m = x.coeff (m • g) := hproj_coeff x m
  have hproj_one : proj 1 = 1 := by
    ext m
    rw [hproj_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hm : m = 0
    · subst hm; simp
    · have hmg : m • g ≠ 0 := fun h0 ↦ hm (hinj (by simpa using h0))
      rw [ite_eq_right hmg, ite_eq_right hm]
  have hproj_mul_single (n : ℤ) (q : AddMonoidAlgebra F G) :
      proj (AddMonoidAlgebra.single (n • g) (1 : F) * q) = LaurentPolynomial.T n * proj q := by
    ext m
    rw [hproj_apply, LaurentPolynomial.T]
    have h1 : (AddMonoidAlgebra.single (n • g) (1 : F) * q).coeff (m • g) =
        q.coeff ((m - n) • g) := by
      have hm_eq : m • g = n • g + (m - n) • g := by rw [← add_zsmul, add_sub_cancel]
      rw [hm_eq, AddMonoidAlgebra.coeff_single_mul_add, one_mul]
    have h2 : (AddMonoidAlgebra.single n (1 : F) * proj q).coeff m = (proj q).coeff (m - n) := by
      conv_lhs => rw [(add_sub_cancel n m).symm]
      rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul]
    rw [h1, h2, hproj_apply]
  let u : AddMonoidAlgebra F G := 1 + AddMonoidAlgebra.single ((1 : ℤ) • g) 1
  let v : AddMonoidAlgebra F G :=
    1 + AddMonoidAlgebra.single ((1 : ℤ) • g) 1 + AddMonoidAlgebra.single ((2 : ℤ) • g) 1
  have huq (q : AddMonoidAlgebra F G) : proj (u * q) = (1 + LaurentPolynomial.T 1) * proj q := by
    change proj ((1 + AddMonoidAlgebra.single ((1 : ℤ) • g) 1) * q) = _
    rw [add_mul, one_mul, map_add, hproj_mul_single, add_mul, one_mul]
  have hvq (q : AddMonoidAlgebra F G) :
      proj (v * q) = (1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2) * proj q := by
    change proj ((1 + AddMonoidAlgebra.single ((1 : ℤ) • g) 1 +
      AddMonoidAlgebra.single ((2 : ℤ) • g) 1) * q) = _
    rw [add_mul, add_mul, one_mul, map_add, map_add, hproj_mul_single, hproj_mul_single,
      add_mul, add_mul, one_mul]
  have hu : proj u = 1 + LaurentPolynomial.T 1 := by simpa only [mul_one, hproj_one] using huq 1
  have hv : proj v = 1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2 := by
    simpa only [mul_one, hproj_one] using hvq 1
  have hnd := not_dvd_and_not_dvd_in_laurentPolynomial (F := F)
  rcases ValuationRing.dvd_total u v with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact hnd.1 ⟨proj q, (hv.symm.trans (congrArg proj hq)).trans (huq q)⟩
  · exact hnd.2 ⟨proj q, (hu.symm.trans (congrArg proj hq)).trans (hvq q)⟩

/-- **Exact two-way valuation-ring criterion over a field**: for any field `F`, abelian group `H`,
and period homomorphism `N : H →+ ℝ`, `nonnegSubring F N` is an integral domain with total
divisibility (`PreValuationRing`) if and only if `N` is injective. -/
theorem isDomain_and_preValuationRing_nonnegSubring_iff
    {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ} :
    (IsDomain (nonnegSubring F N) ∧ PreValuationRing (nonnegSubring F N)) ↔
      Function.Injective N := by
  refine ⟨fun ⟨hdom, hpre⟩ ↦ ?_, fun hN ↦
    ⟨isDomain_nonnegSubring_of_injective hN, preValuationRing_nonnegSubring_of_injective hN⟩⟩
  let eKer : N.ker ≃+ AddMonoidHom.mker N :=
    { toFun := fun k ↦ ⟨k.val, AddMonoidHom.mem_mker.2 k.property⟩
      invFun := fun k ↦ ⟨k.val, AddMonoidHom.mem_mker.1 k.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eAlg : AddMonoidAlgebra F N.ker ≃+* AddMonoidAlgebra F (AddMonoidHom.mker N) :=
    (AddMonoidAlgebra.domCongr F F eKer).toRingEquiv
  have hinj_emb : Function.Injective
      ((ofPeriodKernel (R := F) (N := N)).comp eAlg.toRingHom) :=
    ofPeriodKernel_injective.comp eAlg.injective
  have : IsDomain (AddMonoidAlgebra F N.ker) := hinj_emb.isDomain
  have : PreValuationRing (AddMonoidAlgebra F N.ker) :=
    Function.Surjective.preValuationRing
      (eAlg.symm.toRingHom.comp (periodZeroSlice (R := F) (N := N))).toMulHom
      (eAlg.symm.surjective.comp periodZeroSlice_surjective)
  have hsub : Subsingleton N.ker :=
    subsingleton_of_isDomain_of_preValuationRing_addMonoidAlgebra (F := F) (G := N.ker)
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  exact fun h hh ↦ congrArg Subtype.val (hsub.elim ⟨h, hh⟩ 0)

/-- Equivalent bundled form of `isDomain_and_preValuationRing_nonnegSubring_iff`: there exists an
`IsDomain` structure making `nonnegSubring F N` a `ValuationRing` if and only if `N` is
injective. -/
theorem isDomain_and_valuationRing_nonnegSubring_iff
    {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ} :
    (∃ hdom : IsDomain (nonnegSubring F N), @ValuationRing (nonnegSubring F N) _ hdom) ↔
      Function.Injective N := by
  rw [← isDomain_and_preValuationRing_nonnegSubring_iff (F := F) (N := N)]
  exact ⟨fun ⟨hdom, hval⟩ ↦ ⟨hdom, hval.toPreValuationRing⟩,
    fun ⟨hdom, hpre⟩ ↦ ⟨hdom, @ValuationRing.mk _ _ hdom hpre⟩⟩

/-- When `AddMonoidAlgebra F H` has no zero divisors (so `nonnegSubring F N` is automatically an
integral domain), `nonnegSubring F N` is a `ValuationRing` if and only if `N` is injective. -/
theorem valuationRing_nonnegSubring_iff
    {F H : Type*} [Field F] [AddCommGroup H] [NoZeroDivisors (AddMonoidAlgebra F H)]
    {N : H →+ ℝ} :
    ValuationRing (nonnegSubring F N) ↔ Function.Injective N := by
  rw [← isDomain_and_preValuationRing_nonnegSubring_iff (F := F) (N := N)]
  exact ⟨fun hval ↦ ⟨inferInstance, hval.toPreValuationRing⟩, fun ⟨_, hpre⟩ ↦ .mk⟩

/-- **Coefficient-field criterion**: for any commutative integral domain `R`, abelian group `H`,
and injective nonzero period homomorphism `N : H →+ ℝ` (`N ≠ 0`), `nonnegSubring R N` is a
valuation ring if and only if `R` is a field. -/
theorem valuationRing_nonnegSubring_iff_isField
    {R H : Type*} [CommRing R] [IsDomain R] [AddCommGroup H] {N : H →+ ℝ}
    [IsDomain (nonnegSubring R N)] (hN : Function.Injective N) (hN0 : N ≠ 0) :
    ValuationRing (nonnegSubring R N) ↔ IsField R := by
  refine ⟨fun hval ↦ ⟨exists_pair_ne R, mul_comm, fun {r} hr ↦ ?_⟩, fun hF ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_pos_period_of_ne_zero hN0
    let cR : nonnegSubring R N := constNonnegSubring r
    let eγ : nonnegSubring R N := ⟨single γ 1, single_mem_nonnegSubring hγ.le 1⟩
    rcases ValuationRing.dvd_total cR eγ with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨(q : NovikovSeries R H N).coeff γ, ?_⟩
      have hc := congrArg (fun x : nonnegSubring R N ↦ (x : NovikovSeries R H N).coeff γ) hq
      rw [Subring.coe_mul, coe_constNonnegSubring, coeff_single_zero_mul] at hc
      simpa [eγ] using hc.symm
    · exfalso
      have hc := congrArg (fun x : nonnegSubring R N ↦ (x : NovikovSeries R H N).coeff 0) hq
      have hprod : ((eγ * q : nonnegSubring R N) : NovikovSeries R H N) ∈
          periodFiltration R N (N γ + 0) :=
        mul_mem_periodFiltration (single_mem_periodFiltration γ 1)
          (mem_periodFiltration.2 (mem_nonnegSubring.1 q.property))
      rw [add_zero] at hprod
      have h0 : ((eγ * q : nonnegSubring R N) : NovikovSeries R H N).coeff 0 = 0 :=
        mem_periodFiltration.1 hprod 0 (by simpa using hγ)
      have hcR0 : (cR : NovikovSeries R H N).coeff 0 = r := by simp [cR]
      exact hr (hcR0 ▸ hc.trans h0)
  · let _ : Field R := hF.toField
    exact valuationRing_nonnegSubring_of_injective (F := R) hN

end TwoWayValuationCriteria

/-! ### Separation from Bézout domains at zero period -/

section ZeroPeriodLaurentPolynomial

/-- Canonical additive equivalence `AddMonoidHom.mker (0 : ℤ →+ ℝ) ≃+ ℤ`. -/
def mkerZeroIntEquiv : AddMonoidHom.mker (0 : ℤ →+ ℝ) ≃+ ℤ where
  toFun x := x.val
  invFun m := ⟨m, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Unfolding evaluation of `mkerZeroIntEquiv` via coercion to `ℤ`. -/
@[simp]
theorem mkerZeroIntEquiv_apply (x : AddMonoidHom.mker (0 : ℤ →+ ℝ)) :
    mkerZeroIntEquiv x = x.val := by rfl

/-- The inverse of `mkerZeroIntEquiv` coerces back to the same integer `m : ℤ`. -/
@[simp]
theorem coe_mkerZeroIntEquiv_symm (m : ℤ) :
    (mkerZeroIntEquiv.symm m : ℤ) = m := by rfl

/-- At `N = 0` on `H = ℤ`, the nonnegative Novikov subring `nonnegSubring R (0 : ℤ →+ ℝ)` is
canonically ring isomorphic to the Laurent polynomial ring `R[T;T⁻¹]`, preserving coefficients at
every integer exponent. -/
def nonnegSubringZeroIntEquivLaurentPolynomial (R : Type*) [CommRing R] :
    nonnegSubring R (0 : ℤ →+ ℝ) ≃+* R[T;T⁻¹] where
  toFun a := AddMonoidAlgebra.domCongr R R mkerZeroIntEquiv (periodZeroSlice a)
  invFun p := ofPeriodKernel (AddMonoidAlgebra.domCongr R R mkerZeroIntEquiv.symm p)
  left_inv a := Subtype.ext <| ext fun m ↦ by
    have hm0 : (0 : ℤ →+ ℝ) m = 0 := rfl
    have hk : (⟨m, hm0⟩ : AddMonoidHom.mker (0 : ℤ →+ ℝ)).val = m := rfl
    rw [← hk, coeff_ofPeriodKernel_coe, AddMonoidAlgebra.coeff_domCongr,
      AddMonoidAlgebra.coeff_domCongr, coeff_periodZeroSlice]
    rfl
  right_inv p := by
    ext m
    rw [AddMonoidAlgebra.coeff_domCongr, coeff_periodZeroSlice, coeff_ofPeriodKernel_coe,
      AddMonoidAlgebra.coeff_domCongr]
    rfl
  map_mul' a b := by simp [_root_.map_mul]
  map_add' a b := by simp [map_add]

/-- Unfolding characterization of `nonnegSubringZeroIntEquivLaurentPolynomial R a`. -/
theorem nonnegSubringZeroIntEquivLaurentPolynomial_def {R : Type*} [CommRing R]
    (a : nonnegSubring R (0 : ℤ →+ ℝ)) :
    nonnegSubringZeroIntEquivLaurentPolynomial R a =
      AddMonoidAlgebra.domCongr R R mkerZeroIntEquiv (periodZeroSlice a) := by rfl

/-- Coefficient of `nonnegSubringZeroIntEquivLaurentPolynomial R a` at `m : ℤ`. -/
@[simp]
theorem coeff_nonnegSubringZeroIntEquivLaurentPolynomial {R : Type*} [CommRing R]
    (a : nonnegSubring R (0 : ℤ →+ ℝ)) (m : ℤ) :
    (nonnegSubringZeroIntEquivLaurentPolynomial R a).coeff m =
      (a : NovikovSeries R ℤ 0).coeff m := by
  rw [nonnegSubringZeroIntEquivLaurentPolynomial_def, AddMonoidAlgebra.coeff_domCongr,
    coeff_periodZeroSlice]
  rfl

/-- Coefficient of `(nonnegSubringZeroIntEquivLaurentPolynomial R).symm p` at `m : ℤ`. -/
@[simp]
theorem coeff_nonnegSubringZeroIntEquivLaurentPolynomial_symm {R : Type*} [CommRing R]
    (p : R[T;T⁻¹]) (m : ℤ) :
    (((nonnegSubringZeroIntEquivLaurentPolynomial R).symm p :
      nonnegSubring R (0 : ℤ →+ ℝ)) : NovikovSeries R ℤ 0).coeff m = p.coeff m := by
  have hm0 : (0 : ℤ →+ ℝ) m = 0 := rfl
  have hk : (⟨m, hm0⟩ : AddMonoidHom.mker (0 : ℤ →+ ℝ)).val = m := rfl
  change (ofPeriodKernel (AddMonoidAlgebra.domCongr R R mkerZeroIntEquiv.symm p) :
    NovikovSeries R ℤ 0).coeff m = p.coeff m
  rw [← hk, coeff_ofPeriodKernel_coe, AddMonoidAlgebra.coeff_domCongr]
  rfl

/-- `nonnegSubringZeroIntEquivLaurentPolynomial R` sends the monomial `single m r` to
`AddMonoidAlgebra.single m r`. -/
@[simp]
theorem nonnegSubringZeroIntEquivLaurentPolynomial_single {R : Type*} [CommRing R]
    (m : ℤ) (r : R) :
    nonnegSubringZeroIntEquivLaurentPolynomial R
      ⟨single m r, single_mem_nonnegSubring le_rfl r⟩ = AddMonoidAlgebra.single m r := by
  classical
  ext n
  rw [coeff_nonnegSubringZeroIntEquivLaurentPolynomial, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [hnm]

/-- Over a field `F`, `nonnegSubring F (0 : ℤ →+ ℝ)` is a principal ideal domain
(`IsPrincipalIdealRing`). -/
theorem isPrincipalIdealRing_nonnegSubring_zero_int (F : Type*) [Field F] :
    IsPrincipalIdealRing (nonnegSubring F (0 : ℤ →+ ℝ)) :=
  have : IsPrincipalIdealRing F[T;T⁻¹] :=
    ⟨fun J ↦ ⟨⟨algebraMap F[X] F[T;T⁻¹]
      (Submodule.IsPrincipal.generator (Ideal.under F[X] J)), by
        change J = Ideal.span _
        rw [← Set.image_singleton, ← Ideal.map_span, Ideal.span_singleton_generator,
          IsLocalization.map_under (Submonoid.powers (Polynomial.X : F[X])) F[T;T⁻¹] J]⟩⟩⟩
  IsPrincipalIdealRing.of_surjective
    (nonnegSubringZeroIntEquivLaurentPolynomial F).symm.toRingHom
    (nonnegSubringZeroIntEquivLaurentPolynomial F).symm.surjective

/-- Over a field `F`, `nonnegSubring F (0 : ℤ →+ ℝ)` is a Bézout domain (`IsBezout`). -/
theorem isBezout_nonnegSubring_zero_int (F : Type*) [Field F] :
    IsBezout (nonnegSubring F (0 : ℤ →+ ℝ)) := by
  have := isPrincipalIdealRing_nonnegSubring_zero_int F
  infer_instance

/-- Over a field `F`, `nonnegSubring F (0 : ℤ →+ ℝ)` is not a valuation ring
(`¬ PreValuationRing`). -/
theorem not_preValuationRing_nonnegSubring_zero_int (F : Type*) [Field F] :
    ¬ PreValuationRing (nonnegSubring F (0 : ℤ →+ ℝ)) := fun hpre ↦
  one_ne_zero <|
    ((isDomain_and_preValuationRing_nonnegSubring_iff (F := F) (N := (0 : ℤ →+ ℝ))).1
      ⟨inferInstance, hpre⟩) (rfl : (0 : ℤ →+ ℝ) 1 = (0 : ℤ →+ ℝ) 0)

/-- Over a field `F`, `nonnegSubring F (0 : ℤ →+ ℝ)` is not a `ValuationRing`. -/
theorem not_valuationRing_nonnegSubring_zero_int (F : Type*) [Field F] :
    ¬ ValuationRing (nonnegSubring F (0 : ℤ →+ ℝ)) :=
  fun hval ↦ not_preValuationRing_nonnegSubring_zero_int F hval.toPreValuationRing

/-- Over a field `F`, `nonnegSubring F (0 : ℤ →+ ℝ)` is not a local ring (`¬ IsLocalRing`),
exhibiting a principal ideal (hence Bézout) Novikov subring that fails to be local or a valuation
ring. -/
theorem not_isLocalRing_nonnegSubring_zero_int (F : Type*) [Field F] :
    ¬ IsLocalRing (nonnegSubring F (0 : ℤ →+ ℝ)) := fun hloc ↦ by
  have := isBezout_nonnegSubring_zero_int F
  exact not_valuationRing_nonnegSubring_zero_int F inferInstance

/-- Over `ℚ` at `N = 0` on `H = ℤ`, the elements `u = 1 - e^1` and `v = 1 + e^1` in
`nonnegSubring ℚ (0 : ℤ →+ ℝ)` are coprime nonunits neither of which divides the other. -/
theorem exists_coprime_nonunits_not_dvd_nonnegSubring_rat_zero_int :
    ∃ u v : nonnegSubring ℚ (0 : ℤ →+ ℝ),
      (u : NovikovSeries ℚ ℤ 0) = 1 - single 1 1 ∧
      (v : NovikovSeries ℚ ℤ 0) = 1 + single 1 1 ∧
      IsCoprime u v ∧ ¬ IsUnit u ∧ ¬ IsUnit v ∧ ¬ (u ∣ v) ∧ ¬ (v ∣ u) := by
  let e₁ : nonnegSubring ℚ (0 : ℤ →+ ℝ) :=
    ⟨single 1 1, single_mem_nonnegSubring le_rfl 1⟩
  let u : nonnegSubring ℚ (0 : ℤ →+ ℝ) := 1 - e₁
  let v : nonnegSubring ℚ (0 : ℤ →+ ℝ) := 1 + e₁
  let φPos : nonnegSubring ℚ (0 : ℤ →+ ℝ) →+* ℚ :=
    (LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)).comp
      (nonnegSubringZeroIntEquivLaurentPolynomial ℚ).toRingHom
  let φNeg : nonnegSubring ℚ (0 : ℤ →+ ℝ) →+* ℚ :=
    (LaurentPolynomial.eval₂ (RingHom.id ℚ) (-1 : ℚˣ)).comp
      (nonnegSubringZeroIntEquivLaurentPolynomial ℚ).toRingHom
  have he₁_laur : nonnegSubringZeroIntEquivLaurentPolynomial ℚ e₁ = LaurentPolynomial.T 1 :=
    nonnegSubringZeroIntEquivLaurentPolynomial_single 1 1
  have hφPos_u : φPos u = 0 := by simp [φPos, u, map_sub, he₁_laur]
  have hφPos_v : φPos v = 2 := by norm_num [φPos, v, map_add, he₁_laur]
  have hφNeg_u : φNeg u = 2 := by norm_num [φNeg, u, map_sub, he₁_laur]
  have hφNeg_v : φNeg v = 0 := by simp [φNeg, v, map_add, he₁_laur]
  have hcop : IsCoprime u v := by
    refine ⟨constNonnegSubring (1 / 2 : ℚ), constNonnegSubring (1 / 2 : ℚ), Subtype.ext ?_⟩
    simp only [u, v, e₁, Subring.coe_add, Subring.coe_mul, AddSubgroupClass.coe_sub,
      Subring.coe_one, coe_constNonnegSubring, one_def]
    rw [mul_sub, mul_add, single_mul_single, add_zero, mul_one, single_mul_single, zero_add,
      mul_one]
    have hsum :
        (single (0 : ℤ) (1 / 2 : ℚ) - single (1 : ℤ) (1 / 2 : ℚ) :
          NovikovSeries ℚ ℤ 0) +
          (single (0 : ℤ) (1 / 2 : ℚ) + single (1 : ℤ) (1 / 2 : ℚ)) =
        single (0 : ℤ) (1 / 2 : ℚ) + single (0 : ℤ) (1 / 2 : ℚ) := by abel
    rw [hsum, ← single_add]; norm_num
  refine ⟨u, v, rfl, rfl, hcop, fun hu ↦ not_isUnit_zero (hφPos_u ▸ hu.map φPos),
    fun hv ↦ not_isUnit_zero (hφNeg_v ▸ hv.map φNeg), ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have h := congrArg φPos hq
    rw [hφPos_v, _root_.map_mul, hφPos_u, zero_mul] at h; norm_num at h
  · rintro ⟨q, hq⟩
    have h := congrArg φNeg hq
    rw [hφNeg_u, _root_.map_mul, hφNeg_v, zero_mul] at h; norm_num at h

end ZeroPeriodLaurentPolynomial

end TauCeti.NovikovSeries
