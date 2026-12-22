module

public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Differential.Pullback

/-!
# Divisors, Orders, Pullbacks, and Prescribed-Pole Existence for Kähler Differentials

Let `F / k` be an algebraic function field of one variable with exact constant field `k`
(`IsIntegrallyClosedIn k F`) over a perfect field `k`. Because `F / k` admits a separating element
(`TauCeti.IsFunctionField.exists_transcendental_and_isSeparable_adjoin_of_perfectField`) and the
Kähler–Weil comparison `TauCeti.kaehlerDifferentialEquivWeilDifferentialOfSeparating` is
independent of the chosen separating parameter, `Ω[F⁄k]` carries a canonical parameter-free
`F`-linear equivalence `KaehlerDifferential.kaehlerToWeil` onto `TauCeti.weilDifferentialSpace k F`.

Transporting divisors, local orders, cotraces, local components, and divisor filtrations across
`KaehlerDifferential.kaehlerToWeil` yields an intrinsic divisor and residue calculus directly on
`Ω[F⁄k]`, culminating in two classical existence theorems for meromorphic differentials with
prescribed singularities at rational places:

1. **Existence of differentials with prescribed simple poles and residues**: for any finite set `S`
   of rational places and any family `c : S → k` whose values sum to zero, there exists `ω : Ω[F⁄k]`
   regular outside `S`, with at most simple poles on `S` (regular where `c P = 0` and of exact order
   `-1` where `c P ≠ 0`), satisfying `res_P(ω) = c P` for every `P ∈ S`.
2. **Existence of a differential with a single double pole**: for every rational place `P`, there
   exists a nonzero differential `ω : Ω[F⁄k]` regular away from `P` with `ord_P(ω) = -2`.

## Main declarations

* `KaehlerDifferential.kaehlerToWeil`: canonical `F`-linear equivalence
  `Ω[F⁄k] ≃ₗ[F] ↥(weilDifferentialSpace k F)` over a perfect exact constant field, with
  `KaehlerDifferential.kaehlerToWeil_eq_of_separating`, `KaehlerDifferential.kaehlerToWeil_D`, and
  `KaehlerDifferential.kaehlerToWeil_map`.
* `KaehlerDifferential.kaehlerDivisor` and `KaehlerDifferential.kaehlerOrder`: canonical divisor
  `div(ω)` and local order `ord_P(ω)` of a nonzero Kähler differential `ω : Ω[F⁄k]`, with
  `KaehlerDifferential.kaehlerDivisor_congr`, `KaehlerDifferential.kaehlerDivisor_smul`,
  `KaehlerDifferential.kaehlerOrder_smul`, `KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D`,
  `KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one`, `KaehlerDifferential.degree_kaehlerDivisor`,
  `KaehlerDifferential.kaehlerDivisor_map`, and `KaehlerDifferential.kaehlerOrder_map_add_one`.
* `TauCeti.Place.kaehlerResidueOfPerfectField_smul_algebraMap`,
  `TauCeti.Place.kaehlerResidueOfPerfectField_add`,
  `TauCeti.Place.kaehlerResidueOfPerfectField_sum`,
  `TauCeti.Place.kaehlerResidueOfPerfectField_eq_zero_of_nonneg_order`,
  `KaehlerDifferential.kaehlerOrder_eq_neg_one_of_kaehlerResidueOfPerfectField_ne_zero`, and
  `TauCeti.Place.kaehlerResidueOfPerfectField_map`: linearity, regularity vanishing, simple-pole
  order detection, and the characteristic-zero pullback formula
  `res_P(f^* η) = e(P ∣ Q) · res_Q(η)` at rational places.
* `KaehlerDifferential.kaehlerOmegaDivisor`: the `k`-subspace
  `Ω(D) = {ω ∈ Ω[F⁄k] | ω = 0 ∨ div(ω) ≥ -D}`, with
  `KaehlerDifferential.mem_kaehlerOmegaDivisor_iff`,
  `KaehlerDifferential.finiteDimensional_kaehlerOmegaDivisor`,
  `KaehlerDifferential.finrank_kaehlerOmegaDivisor`,
  `KaehlerDifferential.exists_kaehlerDifferential_simplePoles_residue`, and
  `KaehlerDifferential.exists_kaehlerDifferential_single_double_pole`.

## References

* Partha Kumbhakar, *New and General Type Meromorphic $1$-forms on Curves*, arXiv:2408.00302
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped IntermediateField WithZero

open TauCeti AlgebraicGeometry KaehlerDifferential Module

namespace KaehlerDifferential

/-! ### Intrinsic Kähler–Weil comparison over a perfect field -/

section Comparison

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Intrinsic Kähler–Weil comparison over a perfect constant field**: for an algebraic function
field `F / k` with exact constant field `k` over a perfect field `k`, the canonical `F`-linear
equivalence `Ω[F⁄k] ≃ₗ[F] ↥(weilDifferentialSpace k F)`, independent of the separating element used
in its construction (`KaehlerDifferential.kaehlerToWeil_eq_of_separating`). -/
def kaehlerToWeil (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [PerfectField k] :
    let _ := weilDifferentialSpaceModule hF
    Ω[F⁄k] ≃ₗ[F] ↥(weilDifferentialSpace k F) :=
  let _ := weilDifferentialSpaceModule hF
  let _ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.2
  kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex
    hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.1

/-- Explicit witness formula for `KaehlerDifferential.kaehlerToWeil`. -/
theorem kaehlerToWeil_def (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] :
    let _ := weilDifferentialSpaceModule hF
    let _ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.2
    kaehlerToWeil hF hex =
      kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex
        hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.1 := by
  rw [kaehlerToWeil]

/-- `KaehlerDifferential.kaehlerToWeil` agrees with the Kähler–Weil comparison built from any
separating element `x` of `F / k`. -/
theorem kaehlerToWeil_eq_of_separating (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    kaehlerToWeil hF hex = kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx := by
  let _ := weilDifferentialSpaceModule hF
  let _ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.2
  exact kaehlerDifferentialEquivWeilDifferentialOfSeparating_eq hF hex
    hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField.choose_spec.1 hx

/-- For any separating element `x` of `F / k`, `KaehlerDifferential.kaehlerToWeil` carries `D k F x`
to its Weil counterpart `TauCeti.weilDifferentialOfSeparating hF hx`. -/
@[simp, grind =]
theorem kaehlerToWeil_D (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    kaehlerToWeil hF hex (D k F x) = weilDifferentialOfSeparating hF hx := by
  let _ := weilDifferentialSpaceModule hF
  rw [kaehlerToWeil_eq_of_separating hF hex hx,
    kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self]

/-- Relative to any separating element `x` of `F / k`, `KaehlerDifferential.kaehlerToWeil` sends
`D k F y` to `(dy / dx) • dx`. -/
theorem kaehlerToWeil_D_eq_derivativeOfSeparating_smul (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (y : F) :
    let _ := weilDifferentialSpaceModule hF
    kaehlerToWeil hF hex (D k F y) =
      derivativeOfSeparating hx y • weilDifferentialOfSeparating hF hx := by
  let _ := weilDifferentialSpaceModule hF
  rw [kaehlerToWeil_eq_of_separating hF hex hx,
    kaehlerDifferentialEquivWeilDifferentialOfSeparating_D]

/-- A nonzero Kähler differential maps to a nonzero Weil differential in `Module.Dual k A_F`. -/
theorem coe_kaehlerToWeil_ne_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    ((kaehlerToWeil hF hex ω : ↥(weilDifferentialSpace k F)) :
      Module.Dual k ↥(repartitionSpace k F)) ≠ 0 := by
  let _ := weilDifferentialSpaceModule hF
  rw [ne_eq, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
  exact hω

end Comparison

end KaehlerDifferential

namespace TauCeti.Place

section ComparisonResidue

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- At a rational place `P`, the residue of `u • ω` equals the local component at `P` of
`kaehlerToWeil hF hex ω` evaluated at `u`. -/
theorem kaehlerResidueOfPerfectField_smul_eq_repartitionDualComponent_kaehlerToWeil
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [PerfectField k]
    {P : Place k F} (hP : P.degree = 1) (ω : Ω[F⁄k]) (u : F) :
    P.kaehlerResidueOfPerfectField hP hF (u • ω) =
      repartitionDualComponent
        ((kaehlerToWeil hF hex ω : ↥(weilDifferentialSpace k F)) :
          Module.Dual k ↥(repartitionSpace k F)) P u := by
  let _ := weilDifferentialSpaceModule hF
  obtain ⟨x, hx, hsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep
  rw [kaehlerToWeil_eq_of_separating hF hex hx,
    P.kaehlerResidueOfPerfectField_smul_eq_repartitionDualComponent hF hex hx hP]

/-- At a rational place `P`, `res_P(ω)` equals the local component at `P` of
`kaehlerToWeil hF hex ω` evaluated at `1`. -/
theorem kaehlerResidueOfPerfectField_eq_repartitionDualComponent_kaehlerToWeil
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [PerfectField k]
    {P : Place k F} (hP : P.degree = 1) (ω : Ω[F⁄k]) :
    P.kaehlerResidueOfPerfectField hP hF ω =
      repartitionDualComponent
        ((kaehlerToWeil hF hex ω : ↥(weilDifferentialSpace k F)) :
          Module.Dual k ↥(repartitionSpace k F)) P 1 := by
  simpa only [one_smul] using
    P.kaehlerResidueOfPerfectField_smul_eq_repartitionDualComponent_kaehlerToWeil hF hex hP ω 1

end ComparisonResidue

end TauCeti.Place

namespace KaehlerDifferential

section ComparisonPullback

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']

/-- Along a finite separable extension `F' / F` of function fields with exact perfect constant
field `k`, `KaehlerDifferential.kaehlerToWeil` intertwines `KaehlerDifferential.map` with
`TauCeti.weilDifferentialCotrace`. -/
theorem kaehlerToWeil_map (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (hex : IsIntegrallyClosedIn k F) (hex' : IsIntegrallyClosedIn k F') [PerfectField k]
    (ω : Ω[F⁄k]) :
    kaehlerToWeil hF' hex' (KaehlerDifferential.map k k F F' ω) =
      weilDifferentialCotrace k F' hF hF' (kaehlerToWeil hF hex ω) := by
  let _ := weilDifferentialSpaceModule hF
  let _ := weilDifferentialSpaceModule hF'
  obtain ⟨x, hx, hsepx⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  obtain ⟨y, hy, hsepy⟩ := hF'.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsepx
  let _ := hsepy
  rw [kaehlerToWeil_eq_of_separating hF hex hx, kaehlerToWeil_eq_of_separating hF' hex' hy,
    kaehlerDifferentialEquivWeilDifferentialOfSeparating_map hF hF' hex hex' hx hy ω]

/-- Pullback of Kähler differentials along a finite separable extension `F' / F` of function fields
with exact perfect constant field `k` is injective, so `map ω = 0 ↔ ω = 0`. -/
theorem kaehlerDifferential_map_eq_zero_iff (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (hex : IsIntegrallyClosedIn k F) (hex' : IsIntegrallyClosedIn k F') [PerfectField k]
    (ω : Ω[F⁄k]) :
    KaehlerDifferential.map k k F F' ω = 0 ↔ ω = 0 := by
  let _ := weilDifferentialSpaceModule hF
  let _ := weilDifferentialSpaceModule hF'
  rw [← (kaehlerToWeil hF' hex').map_eq_zero_iff, kaehlerToWeil_map hF hF' hex hex',
    weilDifferentialCotrace_eq_zero_iff, (kaehlerToWeil hF hex).map_eq_zero_iff]

/-- Pullback of a nonzero Kähler differential along a finite separable extension `F' / F` of
function fields with exact perfect constant field `k` is nonzero. -/
theorem kaehlerDifferential_map_ne_zero (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (hex : IsIntegrallyClosedIn k F) (hex' : IsIntegrallyClosedIn k F') [PerfectField k]
    {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    KaehlerDifferential.map k k F F' ω ≠ 0 :=
  (kaehlerDifferential_map_eq_zero_iff hF hF' hex hex' ω).not.mpr hω

end ComparisonPullback

/-! ### Divisor and valuation order of a nonzero Kähler differential -/

section DivisorAndOrder

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The canonical divisor `div(ω)` of a nonzero Kähler differential** `ω : Ω[F⁄k]` on an
algebraic function field `F / k` with exact perfect constant field `k`, defined as the divisor of
its Weil counterpart `kaehlerToWeil hF hex ω`. -/
def kaehlerDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [PerfectField k]
    {ω : Ω[F⁄k]} (hω : ω ≠ 0) : Divisor k F :=
  weilDifferentialDivisor hF hex (kaehlerToWeil hF hex ω).property
    (coe_kaehlerToWeil_ne_zero hF hex hω)

/-- Definitional formula for `KaehlerDifferential.kaehlerDivisor`. -/
theorem kaehlerDivisor_def (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    kaehlerDivisor hF hex hω =
      weilDifferentialDivisor hF hex (kaehlerToWeil hF hex ω).property
        (coe_kaehlerToWeil_ne_zero hF hex hω) := by
  rw [kaehlerDivisor]

/-- `KaehlerDifferential.kaehlerDivisor` depends only on the Kähler differential `ω`, not on its
nonvanishing proof. -/
theorem kaehlerDivisor_congr (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω₁ ω₂ : Ω[F⁄k]} (h : ω₁ = ω₂) (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    kaehlerDivisor hF hex hω₁ = kaehlerDivisor hF hex hω₂ := by subst h; rfl

/-- **The local order `ord_P(ω)` of a nonzero Kähler differential** `ω : Ω[F⁄k]` at a place `P`:
the coefficient of `P` in `KaehlerDifferential.kaehlerDivisor hF hex hω`. -/
def kaehlerOrder (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [PerfectField k]
    {ω : Ω[F⁄k]} (hω : ω ≠ 0) (P : Place k F) : ℤ := (kaehlerDivisor hF hex hω).coeff P

/-- Definitional formula for `KaehlerDifferential.kaehlerOrder`. -/
theorem kaehlerOrder_def (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) (P : Place k F) :
    kaehlerOrder hF hex hω P = (kaehlerDivisor hF hex hω).coeff P := by rw [kaehlerOrder]

/-- Coefficient of `KaehlerDifferential.kaehlerDivisor` at a place `P`. -/
@[simp, grind =]
theorem coeff_kaehlerDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) (P : Place k F) :
    (kaehlerDivisor hF hex hω).coeff P = kaehlerOrder hF hex hω P := by
  rw [kaehlerOrder_def]

/-- `KaehlerDifferential.kaehlerOrder` equals the Weil differential order of
`kaehlerToWeil hF hex ω`. -/
theorem kaehlerOrder_eq_weilDifferentialOrder (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) (P : Place k F) :
    kaehlerOrder hF hex hω P =
      weilDifferentialOrder hF hex (kaehlerToWeil hF hex ω).property
        (coe_kaehlerToWeil_ne_zero hF hex hω) P := by
  rw [kaehlerOrder_def, kaehlerDivisor_def, coeff_weilDifferentialDivisor]

/-- `KaehlerDifferential.kaehlerOrder` depends only on `ω` and `P`. -/
theorem kaehlerOrder_congr (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω₁ ω₂ : Ω[F⁄k]} (h : ω₁ = ω₂) (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (P : Place k F) : kaehlerOrder hF hex hω₁ P = kaehlerOrder hF hex hω₂ P := by
  rw [kaehlerOrder_def, kaehlerDivisor_congr hF hex h hω₁ hω₂, ← kaehlerOrder_def]

/-- Scaling a nonzero Kähler differential by `z : Fˣ` shifts its divisor by `div(z)`:
`div((z : F) • ω) = div(z) + div(ω)`. -/
@[simp, grind =]
theorem kaehlerDivisor_smul (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) (z : Fˣ) :
    kaehlerDivisor hF hex (smul_ne_zero z.ne_zero hω) =
      Divisor.principal hF z + kaehlerDivisor hF hex hω := by
  let _ := weilDifferentialSpaceModule hF
  have hcoe : ((kaehlerToWeil hF hex ((z : F) • ω)).val : Module.Dual k ↥(repartitionSpace k F)) =
      repartitionDualMul hF (z : F) (kaehlerToWeil hF hex ω) := by
    rw [LinearEquiv.map_smul, coe_weilDifferentialSpaceModule_smul]
  rw [kaehlerDivisor_def, kaehlerDivisor_def,
    weilDifferentialDivisor_congr hF hex hcoe _ _
      (repartitionDualMul_mem_weilDifferentialSpace hF (z : F) (kaehlerToWeil hF hex ω).property)
      (repartitionDualMul_ne_zero hF z.ne_zero (coe_kaehlerToWeil_ne_zero hF hex hω)),
    weilDifferentialDivisor_repartitionDualMul]

/-- Scaling a nonzero Kähler differential by `z : Fˣ` adds `ord_P(z)` to its local order at `P`. -/
@[simp, grind =]
theorem kaehlerOrder_smul (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) (z : Fˣ) (P : Place k F) :
    kaehlerOrder hF hex (smul_ne_zero z.ne_zero hω) P =
      P.ord (z : F) + kaehlerOrder hF hex hω P := by
  rw [← coeff_kaehlerDivisor, kaehlerDivisor_smul, WeilDivisor.coeff_add,
    Divisor.coeff_principal, coeff_kaehlerDivisor]

/-- If a nonzero Kähler differential satisfies `ω = z • D k F x`, then `z ≠ 0`, `D k F x ≠ 0`, and
`ord_P(ω) = ord_P(z) + ord_P(D k F x)` at every place `P`. -/
theorem kaehlerOrder_eq_ord_add_of_smul_D (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) {z x : F}
    (h : ω = z • D k F x) (P : Place k F) :
    kaehlerOrder hF hex hω P =
      P.ord z +
        kaehlerOrder hF hex (fun hDx : D k F x = 0 ↦ hω (by rw [h, hDx, smul_zero])) P := by
  have hz : z ≠ 0 := fun hz0 ↦ hω (by rw [h, hz0, zero_smul])
  have hDx : D k F x ≠ 0 := fun h0 ↦ hω (by rw [h, h0, smul_zero])
  let u : Fˣ := Units.mk0 z hz
  have hu : ω = (u : F) • D k F x := h
  rw [kaehlerOrder_congr hF hex hu hω (smul_ne_zero u.ne_zero hDx) P,
    kaehlerOrder_smul hF hex hDx u P]; rfl

/-- If `t` is a uniformizer at a place `P` (`P.ord t = 1`), then `D k F t` has order `0` at `P`. -/
@[simp, grind =]
theorem kaehlerOrder_D_of_ord_eq_one (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {P : Place k F} {t : F} (ht : P.ord t = 1)
    (hDt : D k F t ≠ 0 :=
      let _ := P.isSeparable_residueField_of_perfectField hF
      P.D_ne_zero_of_ord_eq_one ht) :
    kaehlerOrder hF hex hDt P = 0 := by
  let _ := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨htr, hsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  let _ := hsep
  have hcoe : ((kaehlerToWeil hF hex (D k F t)).val : Module.Dual k ↥(repartitionSpace k F)) =
      weilDifferentialOfSeparating hF htr := congrArg Subtype.val (kaehlerToWeil_D hF hex htr)
  rw [kaehlerOrder_def, kaehlerDivisor_def,
    weilDifferentialDivisor_congr hF hex hcoe _ _ (weilDifferentialOfSeparating hF htr).property
      (coe_weilDifferentialOfSeparating_ne_zero hF htr), coeff_weilDifferentialDivisor]
  exact weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex htr ht

/-- The divisor of any nonzero Kähler differential is a Riemann–Roch canonical divisor for the
genus of `F / k`. -/
theorem isRiemannRochDivisor_kaehlerDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    (kaehlerDivisor hF hex hω).IsRiemannRochDivisor (genus k F) :=
  isRiemannRochDivisor_weilDifferentialDivisor hF hex (kaehlerToWeil hF hex ω).property
    (coe_kaehlerToWeil_ne_zero hF hex hω)

/-- The divisor of any nonzero Kähler differential represents the canonical divisor class. -/
@[simp, grind =]
theorem divisorClass_kaehlerDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    (Place.orderSystem hF).divisorClass (kaehlerDivisor hF hex hω) = canonicalClass hF hex :=
  divisorClass_weilDifferentialDivisor hF hex (kaehlerToWeil hF hex ω).property
    (coe_kaehlerToWeil_ne_zero hF hex hω)

/-- The Riemann–Roch space of `div(ω)` has dimension equal to the genus of `F / k`. -/
@[simp, grind =]
theorem dim_kaehlerDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    Divisor.dim (kaehlerDivisor hF hex hω) = genus k F :=
  dim_weilDifferentialDivisor hF hex (kaehlerToWeil hF hex ω).property
    (coe_kaehlerToWeil_ne_zero hF hex hω)

/-- **Degree of a Kähler differential divisor**: `deg(div(ω)) = 2g - 2` for every nonzero
`ω : Ω[F⁄k]`. -/
@[simp, grind =]
theorem degree_kaehlerDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) :
    Divisor.degree (kaehlerDivisor hF hex hω) = 2 * (genus k F : ℤ) - 2 :=
  degree_weilDifferentialDivisor hF hex (kaehlerToWeil hF hex ω).property
    (coe_kaehlerToWeil_ne_zero hF hex hω)

end DivisorAndOrder

section DivisorPullback

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']

/-- **Riemann–Hurwitz divisor formula for pulled-back Kähler differentials**: along a finite
separable extension `F' / F` of function fields with exact perfect constant field `k`, the divisor
of `KaehlerDifferential.map k k F F' η` is `Con_{F'/F}(div(η)) + Diff(F'/F)`. -/
theorem kaehlerDivisor_map (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (hex : IsIntegrallyClosedIn k F) (hex' : IsIntegrallyClosedIn k F') [PerfectField k]
    {η : Ω[F⁄k]} (hη : η ≠ 0)
    (hmap : KaehlerDifferential.map k k F F' η ≠ 0 :=
      kaehlerDifferential_map_ne_zero hF hF' hex hex' hη) :
    kaehlerDivisor hF' hex' hmap =
      Divisor.conorm k F' (kaehlerDivisor hF hex hη) + Divisor.different k F' hF := by
  let _ := weilDifferentialSpaceModule hF
  have hηW : kaehlerToWeil hF hex η ≠ 0 := (kaehlerToWeil hF hex).map_eq_zero_iff.not.mpr hη
  have hcoe : ((kaehlerToWeil hF' hex' (KaehlerDifferential.map k k F F' η)).val :
      Module.Dual k ↥(repartitionSpace k F')) =
      weilDifferentialCotrace k F' hF hF' (kaehlerToWeil hF hex η) :=
    congrArg Subtype.val (kaehlerToWeil_map hF hF' hex hex' η)
  have hcotr_ne : ((weilDifferentialCotrace k F' hF hF' (kaehlerToWeil hF hex η)).val :
      Module.Dual k ↥(repartitionSpace k F')) ≠ 0 :=
    hcoe ▸ coe_kaehlerToWeil_ne_zero hF' hex' hmap
  rw [kaehlerDivisor_def, kaehlerDivisor_def,
    weilDifferentialDivisor_congr hF' hex' hcoe _ _
      (weilDifferentialCotrace k F' hF hF' (kaehlerToWeil hF hex η)).property hcotr_ne,
    weilDifferentialDivisor_weilDifferentialCotrace hF hF' hex hex'
      (kaehlerToWeil hF hex η) hηW]

/-- **Local order formula for pulled-back Kähler differentials at a tame place**: if `P` is tame
over `F` (which holds automatically when `[CharZero k]`), then
`ord_P(map η) + 1 = e(P ∣ Q) · (ord_Q(η) + 1)`, where `Q = P.restrict k F`. -/
theorem kaehlerOrder_map_add_one (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (hex : IsIntegrallyClosedIn k F) (hex' : IsIntegrallyClosedIn k F') [PerfectField k]
    {η : Ω[F⁄k]} (hη : η ≠ 0) {P : Place k F'} (htame : Place.IsTame k F P)
    (hmap : KaehlerDifferential.map k k F F' η ≠ 0 :=
      kaehlerDifferential_map_ne_zero hF hF' hex hex' hη) :
    kaehlerOrder hF' hex' hmap P + 1 =
      (Place.ramificationIdx F P : ℤ) * (kaehlerOrder hF hex hη (P.restrict k F) + 1) := by
  have hdiff : (Divisor.different k F' hF).coeff P + 1 = (Place.ramificationIdx F P : ℤ) :=
    (Divisor.coeff_different_add_one_eq_ramificationIdx_iff hF P).mpr htame
  rw [← coeff_kaehlerDivisor, kaehlerDivisor_map hF hF' hex hex' hη hmap,
    WeilDivisor.coeff_add, Divisor.coeff_conorm, coeff_kaehlerDivisor]
  linarith

/-- Specialization of `KaehlerDifferential.kaehlerOrder_map_add_one` to characteristic zero, where
every place is automatically tame. -/
theorem kaehlerOrder_map_add_one_of_charZero (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (hex : IsIntegrallyClosedIn k F)
    (hex' : IsIntegrallyClosedIn k F') [CharZero k] {η : Ω[F⁄k]} (hη : η ≠ 0) (P : Place k F')
    (hmap : KaehlerDifferential.map k k F F' η ≠ 0 :=
      kaehlerDifferential_map_ne_zero hF hF' hex hex' hη) :
    kaehlerOrder hF' hex' hmap P + 1 =
      (Place.ramificationIdx F P : ℤ) * (kaehlerOrder hF hex hη (P.restrict k F) + 1) :=
  kaehlerOrder_map_add_one hF hF' hex hex' hη (Place.isTame_of_charZero k F P) hmap

end DivisorPullback

end KaehlerDifferential

/-! ### Residues of Kähler differentials and characteristic-zero pullback formula -/

namespace TauCeti.Place

section ResidueOrder

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Scaling a Kähler differential by an embedded constant `algebraMap k F c` scales its residue at
a rational place `P` by `c`. -/
theorem kaehlerResidueOfPerfectField_smul_algebraMap (P : Place k F) (hP : P.degree = 1)
    [PerfectField k] (hF : IsFunctionField k F) (c : k) (ω : Ω[F⁄k]) :
    P.kaehlerResidueOfPerfectField hP hF (algebraMap k F c • ω) =
      c * P.kaehlerResidueOfPerfectField hP hF ω := by
  rw [algebraMap_smul, map_smul, smul_eq_mul]

/-- Additivity of `TauCeti.Place.kaehlerResidueOfPerfectField` on sums of two differentials. -/
theorem kaehlerResidueOfPerfectField_add (P : Place k F) (hP : P.degree = 1) [PerfectField k]
    (hF : IsFunctionField k F) (ω₁ ω₂ : Ω[F⁄k]) :
    P.kaehlerResidueOfPerfectField hP hF (ω₁ + ω₂) =
      P.kaehlerResidueOfPerfectField hP hF ω₁ + P.kaehlerResidueOfPerfectField hP hF ω₂ :=
  map_add (P.kaehlerResidueOfPerfectField hP hF) ω₁ ω₂

/-- Finite-sum linearity of `TauCeti.Place.kaehlerResidueOfPerfectField`. -/
theorem kaehlerResidueOfPerfectField_sum {ι : Type*} (P : Place k F) (hP : P.degree = 1)
    [PerfectField k] (hF : IsFunctionField k F) (s : Finset ι) (f : ι → Ω[F⁄k]) :
    P.kaehlerResidueOfPerfectField hP hF (∑ i ∈ s, f i) =
      ∑ i ∈ s, P.kaehlerResidueOfPerfectField hP hF (f i) :=
  map_sum (P.kaehlerResidueOfPerfectField hP hF) f s

/-- A nonzero Kähler differential that is regular at a rational place `P` (`0 ≤ ord_P(ω)`) has
residue zero at `P`. -/
theorem kaehlerResidueOfPerfectField_eq_zero_of_nonneg_order {P : Place k F} (hP : P.degree = 1)
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [PerfectField k] {ω : Ω[F⁄k]}
    (hω : ω ≠ 0) (hord : 0 ≤ kaehlerOrder hF hex hω P) :
    P.kaehlerResidueOfPerfectField hP hF ω = 0 := by
  rw [kaehlerOrder_eq_weilDifferentialOrder] at hord
  rw [P.kaehlerResidueOfPerfectField_eq_repartitionDualComponent_kaehlerToWeil hF hex hP ω]
  exact (le_weilDifferentialOrder_iff hF hex (kaehlerToWeil hF hex ω).property
    (coe_kaehlerToWeil_ne_zero hF hex hω) P 0).mp hord 1 (by simp)

/-- At a rational place `P`, a Kähler differential of exact order `-1` has nonzero residue. -/
theorem kaehlerResidueOfPerfectField_ne_zero_of_order_eq_neg_one {P : Place k F}
    (hP : P.degree = 1) (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {ω : Ω[F⁄k]} (hω : ω ≠ 0) (hord : kaehlerOrder hF hex hω P = -1) :
    P.kaehlerResidueOfPerfectField hP hF ω ≠ 0 := by
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have hunif : P.valuation.IsUniformizer t := P.isUniformizer_iff_ord_eq_one.mpr ht
  have hne :=
    repartitionDualComponent_uniformizer_zpow_ne_zero hF hex (kaehlerToWeil hF hex ω).property
    (coe_kaehlerToWeil_ne_zero hF hex hω) hP hunif
  rw [← kaehlerOrder_eq_weilDifferentialOrder hF hex hω P, hord, neg_neg, sub_self, zpow_zero,
    ← P.kaehlerResidueOfPerfectField_eq_repartitionDualComponent_kaehlerToWeil hF hex hP ω] at hne
  exact hne

end ResidueOrder

end TauCeti.Place

namespace KaehlerDifferential

/-- If `-1 ≤ ord_P(ω)` at a rational place `P` and `res_P(ω) ≠ 0`, then `ord_P(ω) = -1`. -/
theorem kaehlerOrder_eq_neg_one_of_kaehlerResidueOfPerfectField_ne_zero {k F : Type*} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {P : Place k F} (hP : P.degree = 1) {ω : Ω[F⁄k]} (hω : ω ≠ 0)
    (hord : -1 ≤ kaehlerOrder hF hex hω P) (hres : P.kaehlerResidueOfPerfectField hP hF ω ≠ 0) :
    kaehlerOrder hF hex hω P = -1 := by
  by_contra hne
  have hnonneg : 0 ≤ kaehlerOrder hF hex hω P := by omega
  exact hres (P.kaehlerResidueOfPerfectField_eq_zero_of_nonneg_order hP hF hex hω hnonneg)

end KaehlerDifferential

namespace TauCeti.Place

section PullbackResidue

private lemma derivativeOfSeparating_zpow {k F : Type*} [Field k] [Field F] [Algebra k F] {t : F}
    (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] (ht0 : t ≠ 0) (n : ℤ) :
    derivativeOfSeparating htr (t ^ n) = (n : F) * t ^ (n - 1) := by
  have h1 : derivativeOfSeparating htr 1 = 0 := by
    rw [← map_one (algebraMap k F), (derivativeOfSeparating htr).map_algebraMap]
  have hnat : ∀ m : ℕ, derivativeOfSeparating htr (t ^ (m : ℤ)) = (m : F) * t ^ ((m : ℤ) - 1) := by
    intro m; induction m with
    | zero => rw [Nat.cast_zero, zpow_zero, h1, Nat.cast_zero, zero_mul]
    | succ m ih =>
      have hsplit : t ^ ((m + 1 : ℕ) : ℤ) = t ^ (m : ℤ) * t := by
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one₀ ht0]
      have hcancel : t * t ^ ((m : ℤ) - 1) = t ^ (m : ℤ) := by
        rw [mul_comm, ← zpow_add_one₀ ht0, sub_add_cancel]
      have hexp : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsplit, hexp, Derivation.leibniz, ih, derivativeOfSeparating_self, smul_eq_mul,
        smul_eq_mul, mul_one, ← mul_assoc, mul_comm t (m : F), mul_assoc, hcancel, Nat.cast_add,
        Nat.cast_one]; ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact mod_cast hnat m
  · have hprod : t ^ (m : ℤ) * t ^ (-(m : ℤ)) = 1 := by
      rw [← zpow_add₀ ht0, add_neg_cancel, zpow_zero]
    have hleib := congrArg (derivativeOfSeparating htr) hprod
    rw [h1, Derivation.leibniz, hnat m, smul_eq_mul, smul_eq_mul] at hleib
    have hpow : t ^ (m : ℤ) * t ^ (-(m : ℤ) - 1) = t ^ (-(m : ℤ)) * t ^ ((m : ℤ) - 1) := by
      rw [← zpow_add₀ ht0, ← zpow_add₀ ht0]; congr 1; omega
    have hrhs : t ^ (m : ℤ) * (((-(m : ℤ) : ℤ) : F) * t ^ (-(m : ℤ) - 1)) =
        -(t ^ (-(m : ℤ)) * ((m : F) * t ^ ((m : ℤ) - 1))) := by
      rw [Int.cast_neg, Int.cast_natCast]
      calc t ^ (m : ℤ) * (-(m : F) * t ^ (-(m : ℤ) - 1))
          = -(m : F) * (t ^ (m : ℤ) * t ^ (-(m : ℤ) - 1)) := by ring
        _ = -(t ^ (-(m : ℤ)) * ((m : F) * t ^ ((m : ℤ) - 1))) := by rw [hpow]; ring
    exact mul_right_injective₀ (zpow_ne_zero (m : ℤ) ht0)
      ((add_eq_zero_iff_eq_neg.mp hleib).trans hrhs.symm)

private lemma zpow_smul_D_eq_D_of_ne_neg_one {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] {t : F} (htr : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] (ht0 : t ≠ 0)
    {j : ℤ} (hj : j ≠ -1) :
    t ^ j • D k F t = D k F (((j + 1 : ℤ) : F)⁻¹ * t ^ (j + 1)) := by
  have hcharF : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hj1 : ((j + 1 : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  rw [← derivativeOfSeparating_smul_D htr (((j + 1 : ℤ) : F)⁻¹ * t ^ (j + 1))]
  have hconst : ((j + 1 : ℤ) : F)⁻¹ = algebraMap k F (((j + 1 : ℤ) : k)⁻¹) := by
    rw [map_inv₀, map_intCast]
  rw [hconst, ← Algebra.smul_def,
    (derivativeOfSeparating htr).map_smul (((j + 1 : ℤ) : k)⁻¹) (t ^ (j + 1)),
    Algebra.smul_def, ← hconst, derivativeOfSeparating_zpow htr ht0 (j + 1), add_sub_cancel_right,
    ← mul_assoc, inv_mul_cancel₀ hj1, one_mul]

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']

private lemma kaehlerResidueOfPerfectField_map_integers_smul_D [PerfectField k]
    (P : Place k F') (hP' : P.degree = 1) (hF' : IsFunctionField k F') {g t : F}
    (hg : g ∈ (P.restrict k F).integers) (ht : t ∈ (P.restrict k F).integers) :
    P.kaehlerResidueOfPerfectField hP' hF'
        (KaehlerDifferential.map k k F F' (g • D k F t)) = 0 := by
  let _ := P.isSeparable_residueField_of_degree_eq_one hP'
  obtain ⟨s, hs, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨hstr, hseps⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF' hs
  let _ := hseps
  have hg' : algebraMap F F' g ∈ P.integers := (P.mem_integers_restrict_iff k F g).mp hg
  have ht' : algebraMap F F' t ∈ P.integers := (P.mem_integers_restrict_iff k F t).mp ht
  have hdt' : derivativeOfSeparating hstr (algebraMap F F' t) ∈ P.integers :=
    P.derivativeOfSeparating_mem_integers hs hstr ht'
  rw [map_smul, map_D, ← algebraMap_smul F',
    ← derivativeOfSeparating_smul_D hstr (algebraMap F F' t), smul_smul,
    P.kaehlerResidueOfPerfectField_smul_D hP' hs hF']
  exact P.residue_eq_zero_of_mem_integers hP' hs (mul_mem hg' hdt')

private lemma kaehlerResidueOfPerfectField_map_inv_smul_D [PerfectField k]
    (P : Place k F') (hP' : P.degree = 1) (hF' : IsFunctionField k F') {t : F}
    (ht : (P.restrict k F).ord t = 1) :
    P.kaehlerResidueOfPerfectField hP' hF'
        (KaehlerDifferential.map k k F F' (t⁻¹ • D k F t)) =
      (Place.ramificationIdx F P : k) := by
  let _ := P.isSeparable_residueField_of_degree_eq_one hP'
  obtain ⟨s, hs, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨hstr, hseps⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF' hs
  let _ := hseps
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hs; exact zero_ne_one hs
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at ht; exact zero_ne_one ht
  set t' : F' := algebraMap F F' t
  have ht'0 : t' ≠ 0 := (map_ne_zero (algebraMap F F')).mpr ht0
  set e : ℕ := Place.ramificationIdx F P
  have hord_t' : P.ord t' = (e : ℤ) := by
    have h := Place.ord_algebraMap_restrict k F P t
    rwa [ht, mul_one] at h
  have hse0 : s ^ (e : ℤ) ≠ 0 := zpow_ne_zero _ hs0
  set u : F' := t' * (s ^ (e : ℤ))⁻¹
  have hu0 : u ≠ 0 := mul_ne_zero ht'0 (inv_ne_zero hse0)
  have ht'_eq : t' = u * s ^ (e : ℤ) := by dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hse0, mul_one]
  have hord_u : P.ord u = 0 := by
    rw [P.ord_mul ht'0 (inv_ne_zero hse0), Place.ord_inv, Place.ord_zpow, hs, mul_one, hord_t',
      add_neg_cancel]
  have hu_int : u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hord_u.ge
  have hu_inv_int : u⁻¹ ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (by rw [Place.ord_inv, hord_u, neg_zero])
  have hdu_int : derivativeOfSeparating hstr u ∈ P.integers :=
    P.derivativeOfSeparating_mem_integers hs hstr hu_int
  have hlog : t'⁻¹ * derivativeOfSeparating hstr t' =
      algebraMap k F' (e : k) * s⁻¹ + u⁻¹ * derivativeOfSeparating hstr u := by
    have hs_cancel : (s ^ (e : ℤ))⁻¹ * s ^ ((e : ℤ) - 1) = s⁻¹ := by
      rw [← zpow_neg, ← zpow_add₀ hs0, neg_add_eq_sub, sub_sub_cancel_left, zpow_neg_one]
    rw [ht'_eq, mul_inv_rev, Derivation.leibniz, derivativeOfSeparating_zpow hstr hs0 (e : ℤ),
      smul_eq_mul, smul_eq_mul, map_natCast, Int.cast_natCast]
    calc (s ^ (e : ℤ))⁻¹ * u⁻¹ * (u * ((e : F') * s ^ ((e : ℤ) - 1)) +
          s ^ (e : ℤ) * derivativeOfSeparating hstr u)
        = (u⁻¹ * u) * ((e : F') * ((s ^ (e : ℤ))⁻¹ * s ^ ((e : ℤ) - 1))) +
            u⁻¹ * ((s ^ (e : ℤ))⁻¹ * s ^ (e : ℤ)) * derivativeOfSeparating hstr u := by ring
      _ = (e : F') * s⁻¹ + u⁻¹ * derivativeOfSeparating hstr u := by
        rw [inv_mul_cancel₀ hu0, one_mul, hs_cancel, inv_mul_cancel₀ hse0, mul_one]
  rw [map_smul, map_D, ← algebraMap_smul F', map_inv₀, ← derivativeOfSeparating_smul_D hstr t',
    smul_smul, hlog, P.kaehlerResidueOfPerfectField_smul_D hP' hs hF', map_add,
    ← Algebra.smul_def, map_smul, smul_eq_mul, P.residue_inv_uniformizer hP' hs, mul_one,
    P.residue_eq_zero_of_mem_integers hP' hs (mul_mem hu_inv_int hdu_int), add_zero]

/-- **Pullback formula for residues of Kähler differentials in characteristic zero**: along a finite
extension `F' / F` of function fields over a constant field `k` of characteristic zero, at a
rational place `P` of `F'` lying over a rational place `Q = P.restrict k F` of `F`,
`res_P(map η) = e(P ∣ Q) · res_Q(η)`. -/
theorem kaehlerResidueOfPerfectField_map [CharZero k] (P : Place k F') (hP' : P.degree = 1)
    (hQ : (P.restrict k F).degree = 1) (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (η : Ω[F⁄k]) :
    P.kaehlerResidueOfPerfectField hP' hF' (KaehlerDifferential.map k k F F' η) =
      (Place.ramificationIdx F P : k) *
        (P.restrict k F).kaehlerResidueOfPerfectField hQ hF η := by
  set Q := P.restrict k F
  obtain ⟨t, ht, -⟩ := Q.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨htr, hsept⟩ := Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  let _ := hsept
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at ht; exact zero_ne_one ht
  have ht_int : t ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by omega)
  obtain ⟨f, rfl⟩ : ∃ f : F, f • D k F t = η :=
    ⟨(kaehlerBasisOfSeparating htr).coord () η,
      by simpa using (kaehlerBasisOfSeparating htr).sum_repr η⟩
  set S : Finset ℤ := Finset.Ico (Q.ord f) 0
  set g : F := f - ∑ j ∈ S, algebraMap k F (Q.laurentCoeff hQ ht j f) * t ^ j
  have hg_int : g ∈ Q.integers :=
    Q.mem_filtration_zero_iff.mp (Q.sub_sum_laurentCoeff_mem_filtration hQ ht 0 f)
  have hf_eq : f = (∑ j ∈ S, algebraMap k F (Q.laurentCoeff hQ ht j f) * t ^ j) + g := by
    dsimp [g]
    abel
  have hterm : ∀ j ∈ S,
      P.kaehlerResidueOfPerfectField hP' hF'
        (KaehlerDifferential.map k k F F'
          ((algebraMap k F (Q.laurentCoeff hQ ht j f) * t ^ j) • D k F t)) =
      if j = -1 then (Place.ramificationIdx F P : k) * Q.laurentCoeff hQ ht (-1) f else 0 := by
    intro j _
    have hsmul :
        KaehlerDifferential.map k k F F'
            ((algebraMap k F (Q.laurentCoeff hQ ht j f) * t ^ j) • D k F t) =
          algebraMap k F' (Q.laurentCoeff hQ ht j f) •
            KaehlerDifferential.map k k F F' (t ^ j • D k F t) := by
      rw [← smul_smul, map_smul, ← algebraMap_smul F', ← IsScalarTower.algebraMap_apply k F F']
    rw [hsmul, P.kaehlerResidueOfPerfectField_smul_algebraMap hP' hF']
    split_ifs with hj
    · subst hj
      rw [zpow_neg_one, P.kaehlerResidueOfPerfectField_map_inv_smul_D hP' hF' ht, mul_comm]
    · rw [zpow_smul_D_eq_D_of_ne_neg_one htr ht0 hj, map_D,
        P.kaehlerResidueOfPerfectField_D hP' hF', mul_zero]
  conv_lhs => rw [hf_eq]
  rw [add_smul, Finset.sum_smul, map_add, map_sum,
    P.kaehlerResidueOfPerfectField_add hP' hF',
    P.kaehlerResidueOfPerfectField_sum hP' hF',
    P.kaehlerResidueOfPerfectField_map_integers_smul_D hP' hF' hg_int ht_int, add_zero,
    Finset.sum_congr rfl hterm, Q.kaehlerResidueOfPerfectField_smul_D hQ ht hF f,
    Q.residue_apply hQ ht f, ← Q.laurentCoeff_apply hQ ht (-1) f]
  by_cases hmem : (-1 : ℤ) ∈ S
  · rw [Finset.sum_eq_single (-1) (fun j _ hj ↦ ite_eq_right hj) (fun h ↦ (h hmem).elim),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j hjS ↦ ite_eq_right (fun hj : j = -1 ↦ hmem (hj ▸ hjS))]
    have hlt : -1 < Q.ord f := by
      rw [Finset.mem_Ico] at hmem
      omega
    rw [Q.laurentCoeff_eq_zero_of_lt_ord hQ ht hlt, mul_zero]

end PullbackResidue

end TauCeti.Place

namespace KaehlerDifferential

/-! ### Divisorial spaces `Ω(D)` of Kähler differentials and prescribed-pole existence -/

section OmegaDivisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The space `Ω(D)` of Kähler differentials with poles bounded by `D`**: the `k`-subspace of
`Ω[F⁄k]` consisting of `0` together with the nonzero differentials satisfying `div(ω) ≥ -D`,
defined by pulling `weilDifferentialFiltration (-D)` back along `kaehlerToWeil hF hex`. -/
def kaehlerOmegaDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] (D : Divisor k F) : Submodule k Ω[F⁄k] :=
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  ((weilDifferentialFiltration (-D)).submoduleOf (weilDifferentialSpace k F)).comap
    ((kaehlerToWeil hF hex).toLinearMap.restrictScalars k)

/-- Definitional formula for `KaehlerDifferential.kaehlerOmegaDivisor`. -/
theorem kaehlerOmegaDivisor_def (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] (D : Divisor k F) :
    let _ := weilDifferentialSpaceModule hF
    let _ := isScalarTower_weilDifferentialSpace hF
    kaehlerOmegaDivisor hF hex D =
      ((weilDifferentialFiltration (-D)).submoduleOf (weilDifferentialSpace k F)).comap
        ((kaehlerToWeil hF hex).toLinearMap.restrictScalars k) := by
  rw [kaehlerOmegaDivisor]

/-- Membership in `KaehlerDifferential.kaehlerOmegaDivisor` in terms of
`TauCeti.weilDifferentialFiltration`: `ω ∈ Ω(D)` iff `kaehlerToWeil hF hex ω` lies in
`weilDifferentialFiltration (-D)`. -/
theorem mem_kaehlerOmegaDivisor_iff_kaehlerToWeil (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] (D : Divisor k F) (ω : Ω[F⁄k]) :
    ω ∈ kaehlerOmegaDivisor hF hex D ↔
      ((kaehlerToWeil hF hex ω : ↥(weilDifferentialSpace k F)) :
        Module.Dual k ↥(repartitionSpace k F)) ∈ weilDifferentialFiltration (-D) :=
  Iff.rfl

/-- **Divisorial characterization of `Ω(D)`**: `ω ∈ kaehlerOmegaDivisor hF hex D` if and only if
`-D ≤ kaehlerDivisor hF hex hω` whenever `ω ≠ 0`. -/
@[simp, grind =]
theorem mem_kaehlerOmegaDivisor_iff (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] {D : Divisor k F} {ω : Ω[F⁄k]} :
    ω ∈ kaehlerOmegaDivisor hF hex D ↔ ∀ hω : ω ≠ 0, -D ≤ kaehlerDivisor hF hex hω := by
  rcases eq_or_ne ω 0 with rfl | hω
  · exact ⟨fun _ h0 ↦ (h0 rfl).elim, fun _ ↦ Submodule.zero_mem _⟩
  · rw [mem_kaehlerOmegaDivisor_iff_kaehlerToWeil,
      mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex
        (kaehlerToWeil hF hex ω).property (coe_kaehlerToWeil_ne_zero hF hex hω) (-D),
      ← kaehlerDivisor_def hF hex hω]
    exact ⟨fun h _ ↦ h, fun h ↦ h hω⟩

/-- Enlarging `D` enlarges `kaehlerOmegaDivisor hF hex D`. -/
theorem kaehlerOmegaDivisor_mono (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] : Monotone (kaehlerOmegaDivisor hF hex) := by
  intro D₁ D₂ hle ω hω
  rw [mem_kaehlerOmegaDivisor_iff_kaehlerToWeil] at hω ⊢
  exact weilDifferentialFiltration_antitone (neg_le_neg hle) hω

/-- Canonical `k`-linear equivalence between `kaehlerOmegaDivisor hF hex D` and
`weilDifferentialFiltration (-D)` induced by `kaehlerToWeil hF hex`. -/
def kaehlerOmegaDivisorEquivWeilDifferentialFiltration (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] (D : Divisor k F) :
    ↥(kaehlerOmegaDivisor hF hex D) ≃ₗ[k] ↥(weilDifferentialFiltration (-D)) := by
  let _ := weilDifferentialSpaceModule hF
  let _ := isScalarTower_weilDifferentialSpace hF
  let e : Ω[F⁄k] ≃ₗ[k] ↥(weilDifferentialSpace k F) := (kaehlerToWeil hF hex).restrictScalars k
  exact
    { toFun := fun ω ↦ ⟨(e ω.val).val, ω.property⟩
      invFun := fun η ↦
        ⟨e.symm ⟨η.val, weilDifferentialFiltration_le_weilDifferentialSpace (-D) η.property⟩, by
          change (e (e.symm ⟨η.val, _⟩)).val ∈ weilDifferentialFiltration (-D)
          rw [e.apply_symm_apply]; exact η.property⟩
      left_inv := fun ω ↦ Subtype.ext (e.symm_apply_apply ω.val)
      right_inv := fun η ↦ Subtype.ext <| by
        change (e (e.symm ⟨η.val, _⟩)).val = η.val; rw [e.apply_symm_apply]
      map_add' := fun ω₁ ω₂ ↦ Subtype.ext <| by
        change (e (ω₁.val + ω₂.val)).val =
          (e ω₁.val).val + (e ω₂.val).val; rw [map_add, Submodule.coe_add]
      map_smul' := fun c ω ↦ Subtype.ext <| by
        change (e (c • ω.val)).val = c • (e ω.val).val; rw [map_smul, Submodule.coe_smul_of_tower] }

@[simp, grind =]
theorem coe_kaehlerOmegaDivisorEquivWeilDifferentialFiltration_apply (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] (D : Divisor k F)
    (ω : ↥(kaehlerOmegaDivisor hF hex D)) :
    ((kaehlerOmegaDivisorEquivWeilDifferentialFiltration hF hex D ω :
        ↥(weilDifferentialFiltration (-D))) :
      Module.Dual k ↥(repartitionSpace k F)) =
      (kaehlerToWeil hF hex ω.val).val := by
  dsimp [kaehlerOmegaDivisorEquivWeilDifferentialFiltration]
  rfl

/-- `kaehlerOmegaDivisor hF hex D` is finite-dimensional over `k`. -/
theorem finiteDimensional_kaehlerOmegaDivisor (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] (D : Divisor k F) :
    FiniteDimensional k ↥(kaehlerOmegaDivisor hF hex D) := by
  let _ := finiteDimensional_weilDifferentialFiltration hF (-D)
  exact Module.Finite.equiv (kaehlerOmegaDivisorEquivWeilDifferentialFiltration hF hex D).symm

/-- **Dimension of `Ω(D)`**: `dim_k Ω(D) = i(-D)`, the index of specialty of `-D`. -/
@[simp]
theorem finrank_kaehlerOmegaDivisor (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [PerfectField k] (D : Divisor k F) :
    (Module.finrank k ↥(kaehlerOmegaDivisor hF hex D) : ℤ) = Divisor.indexOfSpecialty (-D) := by
  rw [(kaehlerOmegaDivisorEquivWeilDifferentialFiltration hF hex D).finrank_eq,
    finrank_weilDifferentialFiltration hF hex (-D)]

/-- The space `Ω(0)` of globally regular Kähler differentials has `k`-dimension equal to `g`. -/
@[simp]
theorem finrank_kaehlerOmegaDivisor_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] :
    Module.finrank k ↥(kaehlerOmegaDivisor hF hex 0) = genus k F := by
  rw [(kaehlerOmegaDivisorEquivWeilDifferentialFiltration hF hex 0).finrank_eq, neg_zero,
    finrank_weilDifferentialFiltration_zero hF hex]

/-- For any strictly positive divisor `D > 0`, `dim_k Ω(D) = deg(D) + g - 1`. -/
theorem finrank_kaehlerOmegaDivisor_of_pos (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] {D : Divisor k F} (hD : 0 < D) :
    (Module.finrank k ↥(kaehlerOmegaDivisor hF hex D) : ℤ) =
      Divisor.degree D + genus k F - 1 := by
  rw [finrank_kaehlerOmegaDivisor hF hex D, Divisor.indexOfSpecialty_def,
    Divisor.dim_eq_zero_of_lt_zero hF (neg_lt_zero.mpr hD), Divisor.degree_neg]
  omega

/-- **Existence of Kähler differentials with prescribed simple poles and residues**: let `F / k` be
an algebraic function field with exact perfect constant field `k`, let `S` be a finite set of
rational places of `F / k`, and let `c : S → k` satisfy `∑ P : S, c P = 0`. Then there exists
`ω : Ω[F⁄k]` regular outside `S`, with at most simple poles on `S` (regular at `P ∈ S` when
`c P = 0` and of exact order `-1` when `c P ≠ 0`), whose residue at every `P ∈ S` equals `c P`, and
which is nonzero whenever `c` is not identically zero. -/
theorem exists_kaehlerDifferential_simplePoles_residue (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] (S : Finset (Place k F))
    (hS : ∀ P ∈ S, P.degree = 1) (c : S → k) (hc : ∑ P : S, c P = 0) :
    ∃ ω : Ω[F⁄k],
      (∀ hω : ω ≠ 0, ∀ Q ∉ S, 0 ≤ kaehlerOrder hF hex hω Q) ∧
      (∀ hω : ω ≠ 0, ∀ P (hP : P ∈ S),
        (c ⟨P, hP⟩ = 0 → 0 ≤ kaehlerOrder hF hex hω P) ∧
        (c ⟨P, hP⟩ ≠ 0 → kaehlerOrder hF hex hω P = -1)) ∧
      (∀ P (hP : P ∈ S), P.kaehlerResidueOfPerfectField (hS P hP) hF ω = c ⟨P, hP⟩) ∧
      ((∃ P : S, c P ≠ 0) → ω ≠ 0) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · refine ⟨0, fun hω ↦ (hω rfl).elim, fun hω ↦ (hω rfl).elim,
      fun P hP ↦ (Finset.notMem_empty P hP).elim,
      fun ⟨⟨P, hP⟩, _⟩ ↦ (Finset.notMem_empty P hP).elim⟩
  set D : Divisor k F := WeilDivisor.ofFinset S with hD_def
  have hD_coeff (Q : Place k F) : D.coeff Q = if Q ∈ S then 1 else 0 := by
    rw [hD_def, WeilDivisor.coeff_ofFinset]
  have hD_nonneg : 0 ≤ D := WeilDivisor.ofFinset_nonneg S
  have hD_deg : Divisor.degree D = (S.card : ℤ) := by
    rw [hD_def, WeilDivisor.ofFinset_eq_sum, map_sum, Finset.sum_congr rfl fun P hP ↦ by
      rw [Divisor.degree_ofPoint, hS P hP, Nat.cast_one]]; simp
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg fun h0 ↦ by
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
    rw [← h0, Divisor.degree_zero] at hD_deg; omega
  let _ := finiteDimensional_kaehlerOmegaDivisor hF hex D
  let _ := finiteDimensional_kaehlerOmegaDivisor hF hex 0
  let resMap : ↥(kaehlerOmegaDivisor hF hex D) →ₗ[k] (S → k) :=
    LinearMap.pi fun P : S ↦
      (P.val.kaehlerResidueOfPerfectField (hS P.val P.property) hF).comp
        (kaehlerOmegaDivisor hF hex D).subtype
  let sumMap : (S → k) →ₗ[k] k :=
    { toFun := fun v ↦ ∑ P : S, v P
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrange_le : LinearMap.range resMap ≤ LinearMap.ker sumMap := by
    rintro _ ⟨ω, rfl⟩
    change ∑ P : S, P.val.kaehlerResidueOfPerfectField (hS P.val P.property) hF ω.val = 0
    have hη_mem : ((kaehlerToWeil hF hex ω.val).val :
        Module.Dual k ↥(repartitionSpace k F)) ∈ weilDifferentialFiltration (-D) := ω.property
    set η : Module.Dual k ↥(repartitionSpace k F) := (kaehlerToWeil hF hex ω.val).val
    have hsupp : (Function.support fun Q : Place k F ↦ repartitionDualComponent η Q 1) ⊆ ↑S := by
      intro Q hQ; rw [Finset.mem_coe]; by_contra hQS
      refine hQ (repartitionDualComponent_apply_eq_zero_of_le hη_mem Q ?_)
      rw [WeilDivisor.coeff_neg, hD_coeff Q, ite_eq_right hQS, neg_zero]; simp
    have hzero := finsum_repartitionDualComponent_eq_zero hF (kaehlerToWeil hF hex ω.val).property 1
    rw [finsum_eq_sum_of_support_subset _ hsupp, ← Finset.sum_attach S] at hzero
    exact (Finset.sum_congr rfl fun P _ ↦
      P.val.kaehlerResidueOfPerfectField_eq_repartitionDualComponent_kaehlerToWeil
        hF hex (hS P.val P.property) ω.val).trans hzero
  have hker_eq : LinearMap.ker resMap =
      (kaehlerOmegaDivisor hF hex 0).submoduleOf (kaehlerOmegaDivisor hF hex D) := by
    ext ω
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      mem_kaehlerOmegaDivisor_iff]
    constructor
    · intro hker hω0
      have hωD := (mem_kaehlerOmegaDivisor_iff hF hex).mp ω.property hω0
      rw [neg_zero]
      refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
      rw [WeilDivisor.coeff_zero, coeff_kaehlerDivisor]
      by_cases hQ : Q ∈ S
      · have hresQ : Q.kaehlerResidueOfPerfectField (hS Q hQ) hF ω.val = 0 := congrFun hker ⟨Q, hQ⟩
        have hge : -1 ≤ kaehlerOrder hF hex hω0 Q := by
          have h1 := WeilDivisor.coeff_le_coeff hωD Q
          rwa [WeilDivisor.coeff_neg, hD_coeff Q, ite_eq_left hQ, coeff_kaehlerDivisor] at h1
        by_contra hlt
        exact Q.kaehlerResidueOfPerfectField_ne_zero_of_order_eq_neg_one (hS Q hQ) hF hex hω0
          (by omega) hresQ
      · have h1 := WeilDivisor.coeff_le_coeff hωD Q
        rwa [WeilDivisor.coeff_neg, hD_coeff Q, ite_eq_right hQ, neg_zero,
          coeff_kaehlerDivisor] at h1
    · intro hω0; ext ⟨P, hP⟩
      change P.kaehlerResidueOfPerfectField (hS P hP) hF ω.val = 0
      rcases eq_or_ne ω.val 0 with h0 | hne
      · rw [h0, map_zero]
      · have hnonneg : 0 ≤ kaehlerOrder hF hex hne P := by
          have h1 := WeilDivisor.coeff_le_coeff (hω0 hne) P
          rwa [neg_zero, WeilDivisor.coeff_zero, coeff_kaehlerDivisor] at h1
        exact P.kaehlerResidueOfPerfectField_eq_zero_of_nonneg_order (hS P hP) hF hex hne hnonneg
  have hker_finrank : Module.finrank k ↥(LinearMap.ker resMap) = genus k F := by
    rw [hker_eq,
      (Submodule.submoduleOfEquivOfLe (kaehlerOmegaDivisor_mono hF hex hD_nonneg)).finrank_eq,
      finrank_kaehlerOmegaDivisor_zero hF hex]
  have hrange_finrank : Module.finrank k ↥(LinearMap.range resMap) = S.card - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resMap
    have htot := finrank_kaehlerOmegaDivisor_of_pos hF hex hD_pos
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
    rw [hD_deg] at htot; rw [hker_finrank] at hrn; omega
  have hsum_surj : Function.Surjective sumMap := fun a ↦ by
    obtain ⟨P₀, hP₀⟩ := hS_ne
    exact ⟨Pi.single ⟨P₀, hP₀⟩ a, by change ∑ P : S, Pi.single ⟨P₀, hP₀⟩ a P = a; simp⟩
  have hkersum_finrank : Module.finrank k ↥(LinearMap.ker sumMap) = S.card - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [LinearMap.range_eq_top.mpr hsum_surj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_coe] at hrn; omega
  have hrange_eq : LinearMap.range resMap = LinearMap.ker sumMap :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (hrange_finrank.trans hkersum_finrank.symm)
  obtain ⟨ω, hωc⟩ : c ∈ LinearMap.range resMap := by rw [hrange_eq, LinearMap.mem_ker]; exact hc
  have hresP : ∀ P (hP : P ∈ S), P.kaehlerResidueOfPerfectField (hS P hP) hF ω.val = c ⟨P, hP⟩ :=
    fun P hP ↦ congrFun hωc ⟨P, hP⟩
  refine ⟨ω.val, ?_, ?_, hresP, ?_⟩
  · intro hω0 Q hQS
    have hle :=
      WeilDivisor.coeff_le_coeff ((mem_kaehlerOmegaDivisor_iff hF hex).mp ω.property hω0) Q
    rwa [WeilDivisor.coeff_neg, hD_coeff Q, ite_eq_right hQS, neg_zero,
      coeff_kaehlerDivisor] at hle
  · intro hω0 P hP
    have hle : -1 ≤ kaehlerOrder hF hex hω0 P := by
      have h1 :=
        WeilDivisor.coeff_le_coeff ((mem_kaehlerOmegaDivisor_iff hF hex).mp ω.property hω0) P
      rwa [WeilDivisor.coeff_neg, hD_coeff P, ite_eq_left hP, coeff_kaehlerDivisor] at h1
    refine ⟨fun hc0 ↦ ?_, fun hcne ↦
      kaehlerOrder_eq_neg_one_of_kaehlerResidueOfPerfectField_ne_zero hF hex (hS P hP) hω0 hle
        ((hresP P hP).symm ▸ hcne)⟩
    by_contra hlt
    exact P.kaehlerResidueOfPerfectField_ne_zero_of_order_eq_neg_one (hS P hP) hF hex hω0
      (by omega) ((hresP P hP).trans hc0)
  · rintro ⟨⟨P, hP⟩, hcne⟩ h0
    have h := hresP P hP; rw [h0, map_zero] at h; exact hcne h.symm

/-- **Existence of a Kähler differential with a single double pole**: for any rational place `P` of
an algebraic function field `F / k` with exact perfect constant field `k`, there exists a nonzero
differential `ω : Ω[F⁄k]` regular away from `P` with `ord_P(ω) = -2`. -/
theorem exists_kaehlerDifferential_single_double_pole (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) [PerfectField k] (P : Place k F) (hP : P.degree = 1) :
    ∃ (ω : Ω[F⁄k]) (hω : ω ≠ 0),
      kaehlerOrder hF hex hω P = -2 ∧ ∀ Q ≠ P, 0 ≤ kaehlerOrder hF hex hω Q := by
  set D₁ : Divisor k F := WeilDivisor.ofPoint P
  set D₂ : Divisor k F := (2 : ℤ) • WeilDivisor.ofPoint P
  have hdeg₁ : Divisor.degree D₁ = 1 := by
    rw [Divisor.degree_ofPoint, hP, Nat.cast_one]
  have hdeg₂ : Divisor.degree D₂ = 2 := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP]
    norm_num
  have hpos₁ : 0 < D₁ :=
    lt_of_le_of_ne (WeilDivisor.ofPoint_nonneg P) fun h0 ↦ by
      rw [← h0, Divisor.degree_zero] at hdeg₁
      omega
  have hpos₂ : 0 < D₂ :=
    lt_of_le_of_ne (zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (by decide : (0 : ℤ) ≤ 2))
      fun h0 ↦ by
        rw [← h0, Divisor.degree_zero] at hdeg₂
        omega
  let _ := finiteDimensional_kaehlerOmegaDivisor hF hex D₁
  let _ := finiteDimensional_kaehlerOmegaDivisor hF hex D₂
  have hfin₁ := finrank_kaehlerOmegaDivisor_of_pos hF hex hpos₁
  have hfin₂ := finrank_kaehlerOmegaDivisor_of_pos hF hex hpos₂
  rw [hdeg₁] at hfin₁
  rw [hdeg₂] at hfin₂
  have hnot_le : ¬ kaehlerOmegaDivisor hF hex D₂ ≤ kaehlerOmegaDivisor hF hex D₁ := by
    intro hle
    have hfr := Submodule.finrank_mono hle
    omega
  rw [not_le_iff_exists_mem_notMem] at hnot_le
  obtain ⟨ω, hω₂, hω₁⟩ := hnot_le
  have hω0 : ω ≠ 0 := fun h0 ↦ hω₁ (h0 ▸ Submodule.zero_mem _)
  have hle₂ : -D₂ ≤ kaehlerDivisor hF hex hω0 :=
    (mem_kaehlerOmegaDivisor_iff hF hex).mp hω₂ hω0
  have hreg : ∀ Q ≠ P, 0 ≤ kaehlerOrder hF hex hω0 Q := by
    intro Q hQP
    have h := WeilDivisor.coeff_le_coeff hle₂ Q
    rwa [WeilDivisor.coeff_neg, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP,
      mul_zero, neg_zero, coeff_kaehlerDivisor] at h
  have hge_neg_two : -2 ≤ kaehlerOrder hF hex hω0 P := by
    have h := WeilDivisor.coeff_le_coeff hle₂ P
    rwa [WeilDivisor.coeff_neg, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
      mul_one, coeff_kaehlerDivisor] at h
  have hlt_neg_one : kaehlerOrder hF hex hω0 P < -1 := by
    by_contra hge
    push Not at hge
    refine hω₁ ((mem_kaehlerOmegaDivisor_iff hF hex).mpr fun _ ↦ WeilDivisor.le_iff.mpr fun Q ↦ ?_)
    rcases eq_or_ne Q P with rfl | hQP
    · rwa [WeilDivisor.coeff_neg, WeilDivisor.coeff_ofPoint_self, coeff_kaehlerDivisor]
    · rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_ofPoint_of_ne hQP, neg_zero,
        coeff_kaehlerDivisor]
      exact hreg Q hQP
  exact ⟨ω, hω0, by omega, hreg⟩

end OmegaDivisor

end KaehlerDifferential
