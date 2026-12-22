module

public import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Denominator
public import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Multiples
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples

import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Reduction of Integral and Torsion Points Modulo Primes of Good Reduction

Let `A` be a Dedekind domain with fraction field `F`, and let `E` be a Weierstrass curve over `A`.
At any height-one prime `u` of `A` where `E` has good reduction (`E.Δ ∉ u.asIdeal`), specialization
modulo `u` defines an additive homomorphism `Affine.Point.reductionHom (u.valuation F)` from
`(E.baseChange F).toAffine.Point` to the reduced point group over the residue field. This module
connects relative coordinate integrality (`E.integralPointSet F`) to modular reduction and derives
sharp divisibility laws for rational torsion orders across both odd primes and `p = 2`:

1. **Kernel avoidance for relative integral points**: Over any valuation bounded by `1` on the base
   ring—and in particular at every height-one prime `u` of a Dedekind domain `A`—points of
   `E.integralPointSet F` have integral `x`-coordinate and never lie in the kernel of reduction.
2. **Rational torsion divisibility modulo odd and dyadic primes**: Specializing to
   `E : WeierstrassCurve ℤ` at a prime `p` with `¬ (p : ℤ) ∣ E.Δ`, both `#E(ℚ)_tors > 0` and
   `#Ẽ_p(𝔽_p) > 0` hold unconditionally, `#E(ℚ)[n] ∣ #Ẽ_p(𝔽_p)` whenever `¬ p ∣ n`, and
   `#E(ℚ)_tors ∣ #Ẽ_p(𝔽_p)` for every odd good prime `p ≠ 2`. At `p = 2` with `¬ (2 : ℤ) ∣ E.Δ`,
   combining kernel avoidance on `E.integralPoints` with uniqueness of non-integral rational
   torsion points yields `#E(ℚ)_tors ∣ 2 * #Ẽ_2(𝔽_2)`, sharpening to `#E(ℚ)_tors ∣ #Ẽ_2(𝔽_2)`
   whenever `Even E.a₁`. Coprime point-count criteria at two primes certify trivial rational torsion
   and infinite additive order of nonzero rational points.
3. **Sharpness of the dyadic factor of two at good reduction**: On `nonIntegralTwoTorsionCurve`
   (`y² + x y + y = x³ + 2 x² - 3 x - 1`, `Δ = 3025 = 5² · 11²`), `#W̃_{0,2}(𝔽_2) = 2`,
   `#W̃_{0,3}(𝔽_3) = 4`, and `#W_0(ℚ)_tors = 4`, showing `W_0` has good reduction at `p = 2` yet
   `#W_0(ℚ)_tors ∤ #W̃_{0,2}(𝔽_2)` and `#W_0(ℚ)_tors = 2 * #W̃_{0,2}(𝔽_2)`.
4. **Worked two-prime torsion triviality on `y² + y = x³ - x`**: On `curve37a1` (`Δ = 37`,
   `Even a₁`), `#Ẽ_{1,2}(𝔽_2) = 5` and `#Ẽ_{1,3}(𝔽_3) = 7` are coprime, certifying
   `AddCommGroup.torsion (curve37a1.baseChange ℚ).toAffine.Point = ⊥`.

## Main results

- `PaperLib.WeierstrassCurve.instIsIntegralValuationSubringBaseChange`,
  `PaperLib.WeierstrassCurve.isElliptic_integralModel_baseChange_of_notMem`: valuation-ring
  integrality and good-reduction ellipticity for `E.baseChange F` at `u : HeightOneSpectrum A`.
- `PaperLib.WeierstrassCurve.reductionHom_ne_zero_of_mem_integralPointSet`,
  `PaperLib.WeierstrassCurve.reductionHom_ne_zero_of_notMem_of_mem_integralPointSet`,
  `PaperLib.WeierstrassCurve.disjoint_ker_reductionHom_integralPointSet`,
  `PaperLib.WeierstrassCurve.disjoint_ker_reductionHom_integralPointSet_of_notMem`: relative
  integral points avoid the kernel of reduction.
- `PaperLib.WeierstrassCurve.natCard_torsion_rat_pos`,
  `PaperLib.WeierstrassCurve.natCard_point_zmod_pos`: positivity guards for `Nat.card` on rational
  torsion and `ZMod p` point groups.
- `PaperLib.WeierstrassCurve.card_torsionBy_dvd_card_point_zmod`,
  `PaperLib.WeierstrassCurve.card_torsion_dvd_card_point_zmod_of_odd_prime`,
  `PaperLib.WeierstrassCurve.card_torsion_dvd_two_mul_card_point_zmod_two`,
  `PaperLib.WeierstrassCurve.card_torsion_dvd_card_point_zmod_two_of_even_a₁`: sharp torsion-order
  divisibility modulo odd and dyadic primes of good reduction.
- `PaperLib.WeierstrassCurve.torsion_eq_bot_of_coprime_card_point_zmod`,
  `PaperLib.WeierstrassCurve.torsion_eq_bot_of_coprime_two_mul_card_point_zmod_two`,
  `PaperLib.WeierstrassCurve.not_isOfFinAddOrder_of_coprime_two_mul_card_point_zmod_two`,
  `PaperLib.WeierstrassCurve.torsion_eq_bot_of_even_a₁_of_coprime_card_point_zmod_two`: two-prime
  coprime point-count criteria for trivial rational torsion and infinite order.
- `PaperLib.WeierstrassCurve.card_point_nonIntegralTwoTorsionCurve_zmod_two`,
  `PaperLib.WeierstrassCurve.card_point_nonIntegralTwoTorsionCurve_zmod_three`,
  `PaperLib.WeierstrassCurve.card_torsion_nonIntegralTwoTorsionCurve`,
  `PaperLib.WeierstrassCurve.not_card_torsion_nonIntegralTwoTorsionCurve_dvd_zmod_two`,
  `PaperLib.WeierstrassCurve.exists_good_reduction_two_not_card_torsion_dvd_card_point_zmod_two`:
  sharpness of the dyadic factor of `2` at good reduction.
- `PaperLib.WeierstrassCurve.card_point_curve37a1_zmod_two`,
  `PaperLib.WeierstrassCurve.card_point_curve37a1_zmod_three`,
  `PaperLib.WeierstrassCurve.torsion_curve37a1_eq_bot`: modular point counts and torsion triviality
  on `y² + y = x³ - x`.

## References

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106,
  Springer, 2009. DOI: `10.1007/978-0-387-09494-6`.
- J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Annals of Mathematics **88**
  (1968), 492–517. DOI: `10.2307/1970722`.
- J. H. Silverman, *A quantitative version of Siegel's theorem: integral points on elliptic curves
  and Catalan curves*, J. Reine Angew. Math. **378** (1987), 60–100.
  DOI: `10.1515/crll.1987.378.60`.
- É. Lutz, *Sur l'équation $y^2 = x^3 - Ax - B$ dans les corps $\mathfrak{p}$-adiques*,
  J. Reine Angew. Math. **177** (1937), 238–247. DOI: `10.1515/crll.1937.177.238`.
- M. Ayad, *Points $S$-entiers des courbes elliptiques*, Manuscripta Math. **76** (1992), 305–324.
  DOI: `10.1007/bf02567763`.
- M. Hindry and J. H. Silverman, *Diophantine Geometry*, Graduate Texts in Mathematics 201,
  Springer, 2000. DOI: `10.1007/978-1-4612-1210-2`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer, 1999. DOI: `10.1007/978-3-662-03983-0`.
- J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973.
  DOI: `10.1007/978-1-4684-9884-4`.
* Nuno Arala, *On the density of a set of primes associated to an elliptic curve*,
  arXiv:2111.02562 (2021) (source licensed under CC BY 4.0).
-/

public section

open IsDedekindDomain IsLocalRing WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Integral Points Avoid the Kernel of Reduction -/

section ValuationReduction

variable {R : Type*} [CommRing R] {F : Type*} [Field F] [Algebra R F]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (E : WeierstrassCurve R)

/-- For any valuation `v` on `F` bounded by `1` on the image of `R`, a point in
`E.integralPointSet F` never reduces to the projective origin `reduction v 0`. -/
theorem reduction_ne_reduction_zero_of_valuation_le_one_of_mem_integralPointSet
    [IsIntegral v.valuationSubring (E.baseChange F)] (hv : ∀ r : R, v (algebraMap R F r) ≤ 1)
    {P : (E.baseChange F).toAffine.Point} (hP : P ∈ integralPointSet E F) :
    Affine.Point.reduction v P ≠
      Affine.Point.reduction v (0 : (E.baseChange F).toAffine.Point) := by
  obtain ⟨x, y, hns, rfl, ⟨x₀, rfl⟩, -⟩ := (mem_integralPointSet_iff E).mp hP
  rw [Affine.Point.reduction_zero, ne_eq, Affine.Point.reduction_eq_zero_iff, not_or]
  exact ⟨Affine.Point.some_ne_zero hns, by rw [Affine.Point.xCoord_some, not_lt]; exact hv x₀⟩

/-- For any valuation `v` on `F` bounded by `1` on the image of `R` at which `E.baseChange F` has
an elliptic integral model, every point in `E.integralPointSet F` maps to a nonzero element under
`Affine.Point.reductionHom v`. -/
theorem reductionHom_ne_zero_of_valuation_le_one_of_mem_integralPointSet
    [IsIntegral v.valuationSubring (E.baseChange F)]
    [(integralModel v.valuationSubring (E.baseChange F)).IsElliptic]
    [DecidableEq F] [DecidableEq (ResidueField v.valuationSubring)]
    (hv : ∀ r : R, v (algebraMap R F r) ≤ 1)
    {P : (E.baseChange F).toAffine.Point} (hP : P ∈ integralPointSet E F) :
    Affine.Point.reductionHom v P ≠ 0 := by
  obtain ⟨x, y, hns, rfl, ⟨x₀, rfl⟩, -⟩ := (mem_integralPointSet_iff E).mp hP
  rw [ne_eq, Affine.Point.reductionHom_eq_zero_iff, not_or]
  exact ⟨Affine.Point.some_ne_zero hns, by rw [Affine.Point.xCoord_some, not_lt]; exact hv x₀⟩

end ValuationReduction

section DedekindReduction

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (E : WeierstrassCurve A) (u : HeightOneSpectrum A)

/-- The base change `E.baseChange F` of a Weierstrass curve over a Dedekind domain `A` to its
fraction field `F` has integral coefficients in `(u.valuation F).valuationSubring` at every
height-one prime `u` of `A`. -/
scoped instance instIsIntegralValuationSubringBaseChange :
    IsIntegral (u.valuation F).valuationSubring (E.baseChange F) := by
  have hlift (r : A) :
      ∃ s : (u.valuation F).valuationSubring, algebraMap _ F s = algebraMap A F r :=
    ⟨⟨algebraMap A F r, ((u.valuation F).mem_valuationSubring_iff _).mpr
      ((u.valuation_of_algebraMap r).trans_le (u.intValuation_le_one r))⟩, rfl⟩
  exact isIntegral_of_exists_lift _ (hlift E.a₁) (hlift E.a₂) (hlift E.a₃)
    (hlift E.a₄) (hlift E.a₆)

/-- If the discriminant `E.Δ` of a Weierstrass curve over a Dedekind domain `A` lies outside a
height-one prime `u`, then the integral model of `E.baseChange F` over
`(u.valuation F).valuationSubring` is elliptic. -/
theorem isElliptic_integralModel_baseChange_of_notMem (hΔ : E.Δ ∉ u.asIdeal) :
    (integralModel (u.valuation F).valuationSubring (E.baseChange F)).IsElliptic := by
  rw [isElliptic_iff, ← notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
  change ¬ u.valuation F
    (algebraMap (u.valuation F).valuationSubring F
      (integralModel (u.valuation F).valuationSubring (E.baseChange F)).Δ) < 1
  rw [integralModel_Δ_eq, _root_.WeierstrassCurve.baseChange, map_Δ, u.valuation_lt_one_iff_mem]
  exact hΔ

/-- Over a Dedekind domain `A` with fraction field `F`, no point in `E.integralPointSet F` reduces
to the projective origin modulo `u : HeightOneSpectrum A`. -/
theorem reduction_ne_reduction_zero_of_mem_integralPointSet
    {P : (E.baseChange F).toAffine.Point} (hP : P ∈ integralPointSet E F) :
    Affine.Point.reduction (u.valuation F) P ≠
      Affine.Point.reduction (u.valuation F) (0 : (E.baseChange F).toAffine.Point) :=
  reduction_ne_reduction_zero_of_valuation_le_one_of_mem_integralPointSet (u.valuation F) E
    (fun r ↦ (u.valuation_of_algebraMap r).trans_le (u.intValuation_le_one r)) hP

/-- **Integral points avoid the kernel of reduction** (`IsElliptic` form): at a height-one prime `u`
where `E.baseChange F` has an elliptic integral model, every point `P ∈ E.integralPointSet F` has
nonzero image under `Affine.Point.reductionHom (u.valuation F)`. -/
theorem reductionHom_ne_zero_of_mem_integralPointSet
    [(integralModel (u.valuation F).valuationSubring (E.baseChange F)).IsElliptic]
    [DecidableEq F] [DecidableEq (ResidueField (u.valuation F).valuationSubring)]
    {P : (E.baseChange F).toAffine.Point} (hP : P ∈ integralPointSet E F) :
    Affine.Point.reductionHom (u.valuation F) P ≠ 0 :=
  reductionHom_ne_zero_of_valuation_le_one_of_mem_integralPointSet (u.valuation F) E
    (fun r ↦ (u.valuation_of_algebraMap r).trans_le (u.intValuation_le_one r)) hP

/-- At a height-one prime `u` where `E.baseChange F` has an elliptic integral model, the kernel of
`Affine.Point.reductionHom (u.valuation F)` is disjoint from `E.integralPointSet F`. -/
theorem disjoint_ker_reductionHom_integralPointSet
    [(integralModel (u.valuation F).valuationSubring (E.baseChange F)).IsElliptic]
    [DecidableEq F] [DecidableEq (ResidueField (u.valuation F).valuationSubring)] :
    Disjoint
      ((Affine.Point.reductionHom (u.valuation F) (W := (E.baseChange F).toAffine)).ker : Set _)
      (integralPointSet E F) :=
  Set.disjoint_left.mpr fun _ hker hP ↦
    reductionHom_ne_zero_of_mem_integralPointSet E u hP (AddMonoidHom.mem_ker.mp hker)

/-- **Integral points avoid the kernel of reduction** (`E.Δ ∉ u.asIdeal` form): if `E` is a
Weierstrass curve over a Dedekind domain `A` with `E.Δ ∉ u.asIdeal`, then every point
`P ∈ E.integralPointSet F` has nonzero image under `Affine.Point.reductionHom (u.valuation F)`. -/
theorem reductionHom_ne_zero_of_notMem_of_mem_integralPointSet
    [DecidableEq F] [DecidableEq (ResidueField (u.valuation F).valuationSubring)]
    (hΔ : E.Δ ∉ u.asIdeal)
    {P : (E.baseChange F).toAffine.Point} (hP : P ∈ integralPointSet E F) :
    @Affine.Point.reductionHom F (WithZero (Multiplicative ℤ)) _ _ (u.valuation F)
      (E.baseChange F).toAffine (instIsIntegralValuationSubringBaseChange E u)
      (isElliptic_integralModel_baseChange_of_notMem (F := F) E u hΔ) _ _ P ≠ 0 := by
  have := isElliptic_integralModel_baseChange_of_notMem (F := F) E u hΔ
  exact reductionHom_ne_zero_of_mem_integralPointSet E u hP

/-- Discriminant-outside-`u` form of `disjoint_ker_reductionHom_integralPointSet`: when
`E.Δ ∉ u.asIdeal`, the kernel of `Affine.Point.reductionHom (u.valuation F)` is disjoint from
`E.integralPointSet F`. -/
theorem disjoint_ker_reductionHom_integralPointSet_of_notMem
    [DecidableEq F] [DecidableEq (ResidueField (u.valuation F).valuationSubring)]
    (hΔ : E.Δ ∉ u.asIdeal) :
    Disjoint
      ((@Affine.Point.reductionHom F (WithZero (Multiplicative ℤ)) _ _ (u.valuation F)
        (E.baseChange F).toAffine (instIsIntegralValuationSubringBaseChange E u)
        (isElliptic_integralModel_baseChange_of_notMem (F := F) E u hΔ) _ _).ker : Set _)
      (integralPointSet E F) := by
  have := isElliptic_integralModel_baseChange_of_notMem (F := F) E u hΔ
  exact disjoint_ker_reductionHom_integralPointSet E u

end DedekindReduction

/-! ### 2. Rational Torsion Order Divisibility Modulo Odd and Dyadic Primes -/

section TorsionDivisibility

private def primeHeightOneSpectrum {p : ℕ} (hp : p.Prime) : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp))

private lemma asIdeal_primeHeightOneSpectrum {p : ℕ} (hp : p.Prime) :
    (primeHeightOneSpectrum hp).asIdeal = Ideal.span {(p : ℤ)} := rfl

private lemma notMem_primeHeightOneSpectrum_iff {p : ℕ} (hp : p.Prime) {m : ℤ} :
    m ∉ (primeHeightOneSpectrum hp).asIdeal ↔ ¬ (p : ℤ) ∣ m := by
  rw [asIdeal_primeHeightOneSpectrum, Ideal.mem_span_singleton]

/-- If an integer `d` does not divide `E.Δ`, then `E.Δ ≠ 0` and `E.baseChange ℚ` is an elliptic
curve over `ℚ`. -/
theorem isElliptic_baseChange_rat_of_not_dvd_Δ (E : WeierstrassCurve ℤ) {d : ℤ}
    (hΔ : ¬ d ∣ E.Δ) : (E.baseChange ℚ).IsElliptic := by
  have hne : E.Δ ≠ 0 := fun h0 ↦ hΔ (h0 ▸ dvd_zero d)
  rw [isElliptic_iff, isUnit_iff_ne_zero, _root_.WeierstrassCurve.baseChange, map_Δ]
  exact (IsFractionRing.to_map_eq_zero_iff (R := ℤ) (K := ℚ)).not.mpr hne

/-- For any integral Weierstrass curve `E : WeierstrassCurve ℤ` whose rational base change is
elliptic, the torsion subgroup of `(E.baseChange ℚ).toAffine.Point` is finite and nonempty, so its
`Nat.card` is strictly positive (`> 0`). -/
theorem natCard_torsion_rat_pos (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic] :
    0 < Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) := by
  have : Finite (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) := Affine.finite_torsion
  exact Nat.card_pos

/-- Non-divisibility `¬ d ∣ E.Δ` implies `0 < Nat.card` of the rational torsion subgroup of `E`
without a separate `IsElliptic` typeclass assumption. -/
theorem natCard_torsion_rat_pos_of_not_dvd_Δ (E : WeierstrassCurve ℤ) {d : ℤ} (hΔ : ¬ d ∣ E.Δ) :
    0 < Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) := by
  have := isElliptic_baseChange_rat_of_not_dvd_Δ E hΔ
  exact natCard_torsion_rat_pos E

/-- For any integral Weierstrass curve `E : WeierstrassCurve ℤ` and any nonzero modulus `p : ℕ`,
the point group `(E.map (Int.castRingHom (ZMod p))).toAffine.Point` is finite and nonempty, so its
`Nat.card` is strictly positive (`> 0`). -/
theorem natCard_point_zmod_pos (E : WeierstrassCurve ℤ) {p : ℕ} [NeZero p] :
    0 < Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point :=
  Nat.card_pos

/-- **Prime-to-`p` rational `n`-torsion divisibility at good reduction**: for any prime `p` with
`¬ (p : ℤ) ∣ E.Δ` and any `n : ℕ` with `¬ p ∣ n`, the cardinality of the rational `n`-torsion
subgroup `(E.baseChange ℚ).toAffine.Point[n]` divides the reduced point count over `ZMod p`. -/
theorem card_torsionBy_dvd_card_point_zmod (E : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime)
    (hΔ : ¬ (p : ℤ) ∣ E.Δ) {n : ℕ} (hn : ¬ p ∣ n) :
    Nat.card (AddSubgroup.torsionBy (E.baseChange ℚ).toAffine.Point n) ∣
      Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  let v := primeHeightOneSpectrum hp
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := asIdeal_primeHeightOneSpectrum hp
  have := isElliptic_integralModel_baseChange_of_notMem (F := ℚ) E v
    ((notMem_primeHeightOneSpectrum_iff hp).mpr hΔ)
  have hnv : (n : ℤ) ∉ v.asIdeal := by
    rw [notMem_primeHeightOneSpectrum_iff hp, Int.natCast_dvd_natCast]; exact hn
  rw [← E.card_point_reduction_baseChange v p hv]
  exact Affine.Point.card_torsionBy_dvd_card_reduction v hnv

/-- **Full rational torsion divisibility at odd primes of good reduction**: for every odd prime
`p ≠ 2` with `¬ (p : ℤ) ∣ E.Δ`, the order of the full rational torsion subgroup of `E.baseChange ℚ`
divides the reduced point count over `ZMod p`. -/
theorem card_torsion_dvd_card_point_zmod_of_odd_prime (E : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hΔ : ¬ (p : ℤ) ∣ E.Δ) :
    Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) ∣
      Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  let v := primeHeightOneSpectrum hp
  have hv : v.asIdeal = Ideal.span {(p : ℤ)} := asIdeal_primeHeightOneSpectrum hp
  have := isElliptic_integralModel_baseChange_of_notMem (F := ℚ) E v
    ((notMem_primeHeightOneSpectrum_iff hp).mpr hΔ)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hu : ∀ q : ℕ, q.Prime → (q : ℤ) ∉ v.asIdeal ^ (q - 1) := by
    intro q hq hmem
    rw [hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    have hdvd : p ^ (q - 1) ∣ q := by exact_mod_cast hmem
    have hq2 := hq.two_le
    have rfl_pq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp ((dvd_pow_self p (by omega)).trans hdvd)
    subst rfl_pq
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos ((Nat.pow_dvd_pow p (by omega)).trans hdvd)
    nlinarith
  rw [← E.card_point_reduction_baseChange v p hv]
  exact Affine.Point.card_torsion_dvd_card_reduction v hu

/-- **Full rational torsion divisibility at `p = 2` of good reduction**: if `¬ (2 : ℤ) ∣ E.Δ`,
then the order of the rational torsion subgroup of `E.baseChange ℚ` divides twice the reduced point
count over `ZMod 2`. -/
theorem card_torsion_dvd_two_mul_card_point_zmod_two (E : WeierstrassCurve ℤ)
    (hΔ : ¬ (2 : ℤ) ∣ E.Δ) :
    Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) ∣
      2 * Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point := by
  classical
  let v₂ := primeHeightOneSpectrum Nat.prime_two
  have hv₂ : v₂.asIdeal = Ideal.span {(2 : ℤ)} := asIdeal_primeHeightOneSpectrum Nat.prime_two
  have := isElliptic_baseChange_rat_of_not_dvd_Δ E hΔ
  have := isElliptic_integralModel_baseChange_of_notMem (F := ℚ) E v₂
    ((notMem_primeHeightOneSpectrum_iff Nat.prime_two).mpr hΔ)
  let T := AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point
  let φ := (Affine.Point.reductionHom (v₂.valuation ℚ) (W := (E.baseChange ℚ).toAffine)).comp
    T.subtype
  have hker_uniq : ∀ a b : φ.ker, a ≠ 0 → b ≠ 0 → a = b := by
    intro a b ha hb
    have hmem (c : φ.ker) (hc : c ≠ 0) :
        (c.val.val : (E.baseChange ℚ).toAffine.Point) ∈
            (T : Set _) \ insert 0 E.integralPoints := by
      refine ⟨c.val.property, fun h ↦ ?_⟩
      rcases h with h0 | hint
      · exact hc (Subtype.ext (Subtype.ext h0))
      · rw [← integralPointSet_rat_eq_integralPoints E] at hint
        exact reductionHom_ne_zero_of_mem_integralPointSet E v₂ hint c.property
    exact Subtype.ext (Subtype.ext
      (subsingleton_torsion_diff_integralPoints E (hmem a ha) (hmem b hb)))
  have hker_dvd : Nat.card φ.ker ∣ 2 := by
    by_cases hex : ∃ Q₀ : φ.ker, Q₀ ≠ 0
    · obtain ⟨Q₀, hQ₀⟩ := hex
      let f : Bool → φ.ker | false => 0 | true => Q₀
      have hbij : Function.Bijective f := by
        refine ⟨?_, fun Q ↦ ?_⟩
        · rintro (_ | _) (_ | _) hEq
          · rfl
          · exact (hQ₀ hEq.symm).elim
          · exact (hQ₀ hEq).elim
          · rfl
        · by_cases h0 : Q = 0
          · exact ⟨false, h0.symm⟩
          · exact ⟨true, (hker_uniq Q Q₀ h0 hQ₀).symm⟩
      rw [Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_eq_fintype_card,
        Fintype.card_bool]
    · push Not at hex
      have : Unique φ.ker := ⟨⟨0⟩, hex⟩
      rw [Nat.card_unique]
      exact one_dvd 2
  change Nat.card T ∣ _
  rw [← AddSubgroup.card_ker_mul_card_range φ, ← E.card_point_reduction_baseChange v₂ 2 hv₂]
  exact mul_dvd_mul hker_dvd φ.range.card_addSubgroup_dvd_card

/-- **Sharpened dyadic rational torsion divisibility when `Even E.a₁`**: if `¬ (2 : ℤ) ∣ E.Δ` and
`E.a₁` is even, every nonzero rational torsion point of `E` is integral, so reduction modulo `2` is
injective on rational torsion and `#E(ℚ)_tors` divides `#Ẽ_2(𝔽_2)` directly. -/
theorem card_torsion_dvd_card_point_zmod_two_of_even_a₁ (E : WeierstrassCurve ℤ)
    (hΔ : ¬ (2 : ℤ) ∣ E.Δ) (ha₁ : Even E.a₁) :
    Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) ∣
      Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point := by
  classical
  let v₂ := primeHeightOneSpectrum Nat.prime_two
  have hv₂ : v₂.asIdeal = Ideal.span {(2 : ℤ)} := asIdeal_primeHeightOneSpectrum Nat.prime_two
  have := isElliptic_baseChange_rat_of_not_dvd_Δ E hΔ
  have := isElliptic_integralModel_baseChange_of_notMem (F := ℚ) E v₂
    ((notMem_primeHeightOneSpectrum_iff Nat.prime_two).mpr hΔ)
  let T := AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point
  let φ := (Affine.Point.reductionHom (v₂.valuation ℚ) (W := (E.baseChange ℚ).toAffine)).comp
    T.subtype
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun Q hQ ↦ ?_
    by_contra hne
    have hne' : (Q : (E.baseChange ℚ).toAffine.Point) ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    have hint : (Q : (E.baseChange ℚ).toAffine.Point) ∈ integralPointSet E ℚ := by
      rw [integralPointSet_rat_eq_integralPoints E]
      exact torsion_mem_integralPoints_of_even_a₁ ha₁ Q.property hne'
    exact reductionHom_ne_zero_of_mem_integralPointSet E v₂ hint hQ
  rw [← E.card_point_reduction_baseChange v₂ 2 hv₂]
  exact AddSubgroup.card_dvd_of_injective φ hinj

private lemma torsion_eq_bot_of_natCard_dvd_one {G : Type*} [AddCommGroup G]
    (h : Nat.card (AddCommGroup.torsion G) ∣ 1) : AddCommGroup.torsion G = ⊥ := by
  have : Subsingleton (AddCommGroup.torsion G) :=
    (Nat.card_eq_one_iff_unique.mp (Nat.dvd_one.mp h)).1
  exact eq_bot_iff.mpr fun P hP ↦ AddSubgroup.mem_bot.mpr
    (congrArg Subtype.val (Subsingleton.elim (⟨P, hP⟩ : AddCommGroup.torsion G) 0))

/-- **Two-odd-prime criterion for trivial rational torsion**: if `p` and `q` are odd primes of good
reduction for `E : WeierstrassCurve ℤ` whose reduced point counts over `ZMod p` and `ZMod q` are
coprime, then the rational torsion subgroup of `E.baseChange ℚ` is trivial. -/
theorem torsion_eq_bot_of_coprime_card_point_zmod (E : WeierstrassCurve ℤ) {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpΔ : ¬ (p : ℤ) ∣ E.Δ) (hqΔ : ¬ (q : ℤ) ∣ E.Δ)
    (hcop : Nat.Coprime
      (Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point)
      (Nat.card (E.map (Int.castRingHom (ZMod q))).toAffine.Point)) :
    AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point = ⊥ :=
  torsion_eq_bot_of_natCard_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (card_torsion_dvd_card_point_zmod_of_odd_prime E hp hp2 hpΔ)
    (card_torsion_dvd_card_point_zmod_of_odd_prime E hq hq2 hqΔ)

/-- Infinite-order companion to `torsion_eq_bot_of_coprime_card_point_zmod`: if two odd primes `p`
and `q` of good reduction have coprime reduced point counts, every nonzero rational point of
`E.baseChange ℚ` has infinite additive order. -/
theorem not_isOfFinAddOrder_of_coprime_card_point_zmod (E : WeierstrassCurve ℤ) {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpΔ : ¬ (p : ℤ) ∣ E.Δ) (hqΔ : ¬ (q : ℤ) ∣ E.Δ)
    (hcop : Nat.Coprime
      (Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point)
      (Nat.card (E.map (Int.castRingHom (ZMod q))).toAffine.Point))
    {P : (E.baseChange ℚ).toAffine.Point} (hP : P ≠ 0) : ¬ IsOfFinAddOrder P := by
  intro hfin
  have hmem : P ∈ AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_eq_bot_of_coprime_card_point_zmod E hp hp2 hq hq2 hpΔ hqΔ hcop,
    AddSubgroup.mem_bot] at hmem
  exact hP hmem

/-- **Dyadic-and-odd-prime criterion for trivial rational torsion**: if `E` has good reduction at
`2` and at an odd prime `q ≠ 2`, and `2 * #Ẽ_2(𝔽_2)` is coprime to `#Ẽ_q(𝔽_q)`, then the rational
torsion subgroup of `E.baseChange ℚ` is trivial. -/
theorem torsion_eq_bot_of_coprime_two_mul_card_point_zmod_two (E : WeierstrassCurve ℤ)
    {q : ℕ} (h2Δ : ¬ (2 : ℤ) ∣ E.Δ) (hq : q.Prime) (hq2 : q ≠ 2) (hqΔ : ¬ (q : ℤ) ∣ E.Δ)
    (hcop : Nat.Coprime
      (2 * Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point)
      (Nat.card (E.map (Int.castRingHom (ZMod q))).toAffine.Point)) :
    AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point = ⊥ :=
  torsion_eq_bot_of_natCard_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (card_torsion_dvd_two_mul_card_point_zmod_two E h2Δ)
    (card_torsion_dvd_card_point_zmod_of_odd_prime E hq hq2 hqΔ)

/-- Infinite-order companion to `torsion_eq_bot_of_coprime_two_mul_card_point_zmod_two`: under the
same coprimality hypothesis `gcd(2 * #Ẽ_2(𝔽_2), #Ẽ_q(𝔽_q)) = 1`, every nonzero rational point of
`E.baseChange ℚ` has infinite additive order. -/
theorem not_isOfFinAddOrder_of_coprime_two_mul_card_point_zmod_two (E : WeierstrassCurve ℤ)
    {q : ℕ} (h2Δ : ¬ (2 : ℤ) ∣ E.Δ) (hq : q.Prime) (hq2 : q ≠ 2) (hqΔ : ¬ (q : ℤ) ∣ E.Δ)
    (hcop : Nat.Coprime
      (2 * Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point)
      (Nat.card (E.map (Int.castRingHom (ZMod q))).toAffine.Point))
    {P : (E.baseChange ℚ).toAffine.Point} (hP : P ≠ 0) : ¬ IsOfFinAddOrder P := by
  intro hfin
  have hmem : P ∈ AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_eq_bot_of_coprime_two_mul_card_point_zmod_two E h2Δ hq hq2 hqΔ hcop,
    AddSubgroup.mem_bot] at hmem
  exact hP hmem

/-- **Even-`a₁` dyadic-and-odd-prime criterion for trivial rational torsion**: if `E` has good
reduction at `2` and at an odd prime `q ≠ 2`, `Even E.a₁`, and `#Ẽ_2(𝔽_2)` is coprime to
`#Ẽ_q(𝔽_q)`, then the rational torsion subgroup of `E.baseChange ℚ` is trivial. -/
theorem torsion_eq_bot_of_even_a₁_of_coprime_card_point_zmod_two (E : WeierstrassCurve ℤ)
    {q : ℕ} (h2Δ : ¬ (2 : ℤ) ∣ E.Δ) (ha₁ : Even E.a₁)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqΔ : ¬ (q : ℤ) ∣ E.Δ)
    (hcop : Nat.Coprime
      (Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point)
      (Nat.card (E.map (Int.castRingHom (ZMod q))).toAffine.Point)) :
    AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point = ⊥ :=
  torsion_eq_bot_of_natCard_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (card_torsion_dvd_card_point_zmod_two_of_even_a₁ E h2Δ ha₁)
    (card_torsion_dvd_card_point_zmod_of_odd_prime E hq hq2 hqΔ)

/-- Infinite-order companion to `torsion_eq_bot_of_even_a₁_of_coprime_card_point_zmod_two`: when
`Even E.a₁`, `2` and odd `q` are primes of good reduction, and `#Ẽ_2(𝔽_2)` is coprime to
`#Ẽ_q(𝔽_q)`, every nonzero rational point of `E.baseChange ℚ` has infinite additive order. -/
theorem not_isOfFinAddOrder_of_even_a₁_of_coprime_card_point_zmod_two (E : WeierstrassCurve ℤ)
    {q : ℕ} (h2Δ : ¬ (2 : ℤ) ∣ E.Δ) (ha₁ : Even E.a₁)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqΔ : ¬ (q : ℤ) ∣ E.Δ)
    (hcop : Nat.Coprime
      (Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point)
      (Nat.card (E.map (Int.castRingHom (ZMod q))).toAffine.Point))
    {P : (E.baseChange ℚ).toAffine.Point} (hP : P ≠ 0) : ¬ IsOfFinAddOrder P := by
  intro hfin
  have hmem : P ∈ AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hfin
  rw [torsion_eq_bot_of_even_a₁_of_coprime_card_point_zmod_two E h2Δ ha₁ hq hq2 hqΔ hcop,
    AddSubgroup.mem_bot] at hmem
  exact hP hmem

end TorsionDivisibility

/-! ### 3. Sharpness of the Dyadic Factor of Two at Good Reduction -/

section DyadicSharpness

private theorem card_point_zmod_eq_fintype_card (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [(E.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card
        {xy : ZMod p × ZMod p //
          xy.2 ^ 2 + (E.a₁ : ZMod p) * xy.1 * xy.2 + (E.a₃ : ZMod p) * xy.2 =
            xy.1 ^ 3 + (E.a₂ : ZMod p) * xy.1 ^ 2 + (E.a₄ : ZMod p) * xy.1 +
              (E.a₆ : ZMod p)} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun xy : ZMod p × ZMod p ↦
        xy.2 ^ 2 + (E.a₁ : ZMod p) * xy.1 * xy.2 + (E.a₃ : ZMod p) * xy.2 =
          xy.1 ^ 3 + (E.a₂ : ZMod p) * xy.1 ^ 2 + (E.a₄ : ZMod p) * xy.1 + (E.a₆ : ZMod p))
      fun xy ↦ by rw [Affine.equation_iff]; simp [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]),
    Nat.card_eq_fintype_card]

private instance instIsEllipticNonIntegralTwoTorsionCurveZModTwo :
    (nonIntegralTwoTorsionCurve.map (Int.castRingHom (ZMod 2))).IsElliptic := by
  rw [isElliptic_iff, map_Δ, Δ_nonIntegralTwoTorsionCurve]; decide

private instance instIsEllipticNonIntegralTwoTorsionCurveZModThree :
    (nonIntegralTwoTorsionCurve.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff, map_Δ, Δ_nonIntegralTwoTorsionCurve]; decide

/-- Modulo `2`, `nonIntegralTwoTorsionCurve` (`y² + x y + y = x³ + 2 x² - 3 x - 1`) has `2` points
over `𝔽_2` (`0` and `(1, 1)`). -/
@[simp]
theorem card_point_nonIntegralTwoTorsionCurve_zmod_two :
    Nat.card (nonIntegralTwoTorsionCurve.map (Int.castRingHom (ZMod 2))).toAffine.Point = 2 := by
  rw [card_point_zmod_eq_fintype_card, nonIntegralTwoTorsionCurve_def]; decide

/-- Modulo `3`, `nonIntegralTwoTorsionCurve` (`y² + x y + y = x³ + 2 x² - 3 x - 1`) has `4` points
over `𝔽_3` (`0`, `(0, 1)`, `(1, 2)`, and `(2, 0)`). -/
@[simp]
theorem card_point_nonIntegralTwoTorsionCurve_zmod_three :
    Nat.card (nonIntegralTwoTorsionCurve.map (Int.castRingHom (ZMod 3))).toAffine.Point = 4 := by
  rw [card_point_zmod_eq_fintype_card, nonIntegralTwoTorsionCurve_def]; decide

private lemma ne_zero_of_addOrderOf_eq_two {G : Type*} [AddCommGroup G] {x : G}
    (hx : addOrderOf x = 2) : x ≠ 0 := by
  rintro rfl; rw [addOrderOf_zero] at hx; omega

private lemma mem_torsion_of_addOrderOf_eq_two {G : Type*} [AddCommGroup G] {x : G}
    (hx : addOrderOf x = 2) : x ∈ AddCommGroup.torsion G := by
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨2, by decide, hx ▸ addOrderOf_nsmul_eq_zero x⟩

/-- The rational torsion subgroup of `nonIntegralTwoTorsionCurve` over `ℚ` has exact cardinality
`4` (consisting of `0`, `(-1/4, -3/8)`, `(1, -1)`, and `(-3, 1)`). -/
@[simp]
theorem card_torsion_nonIntegralTwoTorsionCurve :
    Nat.card (AddCommGroup.torsion (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Point) =
      4 := by
  let T := AddCommGroup.torsion (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Point
  have : Finite T := Affine.finite_torsion
  have hdvd : Nat.card T ∣ 4 := by
    rw [← card_point_nonIntegralTwoTorsionCurve_zmod_three]
    exact card_torsion_dvd_card_point_zmod_of_odd_prime nonIntegralTwoTorsionCurve
      Nat.prime_three (by decide) (by rw [Δ_nonIntegralTwoTorsionCurve]; norm_num)
  let t₀ : T := 0
  let t₁ : T := ⟨nonIntegralTwoTorsionPoint,
    mem_torsion_of_addOrderOf_eq_two addOrderOf_nonIntegralTwoTorsionPoint⟩
  let t₂ : T := ⟨integralTwoTorsionPoint,
    mem_torsion_of_addOrderOf_eq_two addOrderOf_integralTwoTorsionPoint⟩
  let t₃ : T := ⟨secondIntegralTwoTorsionPoint,
    mem_torsion_of_addOrderOf_eq_two addOrderOf_secondIntegralTwoTorsionPoint⟩
  have h01 : t₀ ≠ t₁ := fun h ↦ ne_zero_of_addOrderOf_eq_two
    addOrderOf_nonIntegralTwoTorsionPoint (congrArg Subtype.val h).symm
  have h02 : t₀ ≠ t₂ := fun h ↦ ne_zero_of_addOrderOf_eq_two
    addOrderOf_integralTwoTorsionPoint (congrArg Subtype.val h).symm
  have h03 : t₀ ≠ t₃ := fun h ↦ ne_zero_of_addOrderOf_eq_two
    addOrderOf_secondIntegralTwoTorsionPoint (congrArg Subtype.val h).symm
  have h12 : t₁ ≠ t₂ := fun h ↦
    nonIntegralTwoTorsionPoint_ne_integralTwoTorsionPoint (congrArg Subtype.val h)
  have h13 : t₁ ≠ t₃ := fun h ↦
    nonIntegralTwoTorsionPoint_ne_secondIntegralTwoTorsionPoint (congrArg Subtype.val h)
  have h23 : t₂ ≠ t₃ := fun h ↦
    integralTwoTorsionPoint_ne_secondIntegralTwoTorsionPoint (congrArg Subtype.val h)
  let f : Fin 4 → T := ![t₀, t₁, t₂, t₃]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact (h01 hij).elim | exact (h01 hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim
      | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h12 hij).elim | exact (h12 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim
      | exact (h23 hij).elim | exact (h23 hij.symm).elim
  have hge : 4 ≤ Nat.card T := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Nat.card_le_card_of_injective f hinj
  exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge

/-- Although `nonIntegralTwoTorsionCurve` has good reduction at `p = 2` (`Δ = 3025`), its rational
torsion cardinality `4` does **not** divide its `ZMod 2` point count `2`. -/
theorem not_card_torsion_nonIntegralTwoTorsionCurve_dvd_zmod_two :
    ¬ (Nat.card
        (AddCommGroup.torsion (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Point) ∣
      Nat.card (nonIntegralTwoTorsionCurve.map (Int.castRingHom (ZMod 2))).toAffine.Point) := by
  rw [card_torsion_nonIntegralTwoTorsionCurve, card_point_nonIntegralTwoTorsionCurve_zmod_two]
  decide

/-- Equality attainment in the dyadic bound `#E(ℚ)_tors ∣ 2 * #Ẽ_2(𝔽_2)` on
`nonIntegralTwoTorsionCurve`: `4 = 2 * 2`. -/
theorem card_torsion_nonIntegralTwoTorsionCurve_eq_two_mul_zmod_two :
    Nat.card (AddCommGroup.torsion (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Point) =
      2 * Nat.card (nonIntegralTwoTorsionCurve.map (Int.castRingHom (ZMod 2))).toAffine.Point := by
  rw [card_torsion_nonIntegralTwoTorsionCurve, card_point_nonIntegralTwoTorsionCurve_zmod_two]

/-- **Sharpness of the dyadic factor of `2` at good reduction**: there exists an integral
Weierstrass curve `E : WeierstrassCurve ℤ` with good reduction at `p = 2` (`¬ (2 : ℤ) ∣ E.Δ`) such
that `#E(ℚ)_tors` fails to divide `#Ẽ_2(𝔽_2)` and instead attains `2 * #Ẽ_2(𝔽_2)`. -/
theorem exists_good_reduction_two_not_card_torsion_dvd_card_point_zmod_two :
    ∃ E : WeierstrassCurve ℤ,
      ¬ (2 : ℤ) ∣ E.Δ ∧
      ¬ (Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) ∣
        Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point) ∧
      Nat.card (AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point) =
        2 * Nat.card (E.map (Int.castRingHom (ZMod 2))).toAffine.Point :=
  ⟨nonIntegralTwoTorsionCurve, by rw [Δ_nonIntegralTwoTorsionCurve]; norm_num,
    not_card_torsion_nonIntegralTwoTorsionCurve_dvd_zmod_two,
    card_torsion_nonIntegralTwoTorsionCurve_eq_two_mul_zmod_two⟩

/-- Active separation witness for reduction modulo `(2)` at good reduction: on
`nonIntegralTwoTorsionCurve` at the dyadic height-one prime `u = (2)`, `E.Δ ∉ u.asIdeal`, the
integral `2`-torsion point `(1, -1)` lies in `E.integralPointSet ℚ` (hence reduces to a nonzero
point), whereas the non-integral `2`-torsion point `(-1/4, -3/8)` is nonzero yet reduces to `0`. -/
theorem exists_good_reduction_torsion_mem_ker_and_mem_integralPointSet :
    ∃ (E : WeierstrassCurve ℤ) (u : HeightOneSpectrum ℤ)
      (P Q : (E.baseChange ℚ).toAffine.Point),
      E.Δ ∉ u.asIdeal ∧
      P ∈ AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point ∧ P ≠ 0 ∧
        Affine.Point.reduction (u.valuation ℚ) P =
          Affine.Point.reduction (u.valuation ℚ) (0 : (E.baseChange ℚ).toAffine.Point) ∧
      Q ∈ AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point ∧
        Q ∈ integralPointSet E ℚ ∧
        Affine.Point.reduction (u.valuation ℚ) Q ≠
          Affine.Point.reduction (u.valuation ℚ) (0 : (E.baseChange ℚ).toAffine.Point) := by
  let v₂ := primeHeightOneSpectrum Nat.prime_two
  have hΔv : nonIntegralTwoTorsionCurve.Δ ∉ v₂.asIdeal := by
    rw [notMem_primeHeightOneSpectrum_iff Nat.prime_two, Δ_nonIntegralTwoTorsionCurve]; norm_num
  have hQ_mem : integralTwoTorsionPoint ∈ integralPointSet nonIntegralTwoTorsionCurve ℚ := by
    rw [integralPointSet_rat_eq_integralPoints nonIntegralTwoTorsionCurve]
    exact integralTwoTorsionPoint_mem_integralPoints
  have hval4 : v₂.valuation ℚ (algebraMap ℤ ℚ 4) < 1 := by
    rw [v₂.valuation_lt_one_iff_mem, asIdeal_primeHeightOneSpectrum, Ideal.mem_span_singleton]
    norm_num
  have hval_pole : 1 < v₂.valuation ℚ (-1 / 4 : ℚ) := by
    by_contra! hle
    have h1 : v₂.valuation ℚ (-1 : ℚ) = 1 :=
      ((v₂.valuation ℚ).map_neg 1).trans (v₂.valuation ℚ).map_one
    have hprod : v₂.valuation ℚ ((-1 / 4 : ℚ) * algebraMap ℤ ℚ 4) = 1 := by
      have hmul : (-1 / 4 : ℚ) * algebraMap ℤ ℚ 4 = -1 := by norm_num
      rw [hmul, h1]
    rw [Valuation.map_mul] at hprod
    have hle4 : (1 : WithZero (Multiplicative ℤ)) ≤ v₂.valuation ℚ (algebraMap ℤ ℚ 4) := by
      calc (1 : WithZero (Multiplicative ℤ))
          = v₂.valuation ℚ (-1 / 4 : ℚ) * v₂.valuation ℚ (algebraMap ℤ ℚ 4) := hprod.symm
        _ ≤ 1 * v₂.valuation ℚ (algebraMap ℤ ℚ 4) := mul_le_mul_of_nonneg_right hle zero_le
        _ = v₂.valuation ℚ (algebraMap ℤ ℚ 4) := one_mul _
    exact hle4.not_gt hval4
  refine ⟨nonIntegralTwoTorsionCurve, v₂,
    nonIntegralTwoTorsionPoint, integralTwoTorsionPoint, hΔv,
    mem_torsion_of_addOrderOf_eq_two addOrderOf_nonIntegralTwoTorsionPoint,
    ne_zero_of_addOrderOf_eq_two addOrderOf_nonIntegralTwoTorsionPoint, ?_,
    mem_torsion_of_addOrderOf_eq_two addOrderOf_integralTwoTorsionPoint, hQ_mem,
    reduction_ne_reduction_zero_of_mem_integralPointSet nonIntegralTwoTorsionCurve v₂ hQ_mem⟩
  rw [nonIntegralTwoTorsionPoint_def, Affine.Point.reduction_some_of_one_lt _ _ hval_pole,
    Affine.Point.reduction_zero]

end DyadicSharpness

/-! ### 4. Worked Example: Torsion Triviality on `y² + y = x³ - x` (`curve37a1`) -/

section Curve37a1Example

open TauCeti.WorkedExamples

private instance instIsEllipticCurve37a1ZModTwo :
    (curve37a1.map (Int.castRingHom (ZMod 2))).IsElliptic := by
  rw [isElliptic_iff, map_Δ, Δ_curve37a1]; decide

private instance instIsEllipticCurve37a1ZModThree :
    (curve37a1.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff, map_Δ, Δ_curve37a1]; decide

/-- Modulo `2`, `curve37a1` (`y² + y = x³ - x`) has `5` points over `𝔽_2` (`0` together with all
`4` affine pairs in `𝔽_2 × 𝔽_2`). -/
theorem card_point_curve37a1_zmod_two :
    Nat.card (curve37a1.map (Int.castRingHom (ZMod 2))).toAffine.Point = 5 := by
  rw [card_point_zmod_eq_fintype_card]; decide

/-- Modulo `3`, `curve37a1` (`y² + y = x³ - x`) has `7` points over `𝔽_3` (`0` together with the
`6` affine pairs `(x, y)` with `y ∈ {0, 2}`). -/
theorem card_point_curve37a1_zmod_three :
    Nat.card (curve37a1.map (Int.castRingHom (ZMod 3))).toAffine.Point = 7 := by
  rw [card_point_zmod_eq_fintype_card]; decide

/-- **Rational torsion triviality of `y² + y = x³ - x` (`curve37a1`)**: since `Δ = 37` is coprime
to `2` and `3`, `a₁ = 0` is even, and the reduced point counts `5` and `7` are coprime, the
rational torsion subgroup is trivial (`= ⊥`). -/
theorem torsion_curve37a1_eq_bot :
    AddCommGroup.torsion (curve37a1.baseChange ℚ).toAffine.Point = ⊥ :=
  torsion_eq_bot_of_even_a₁_of_coprime_card_point_zmod_two curve37a1
    (q := 3) (by rw [Δ_curve37a1]; norm_num) ⟨0, rfl⟩ Nat.prime_three (by decide)
    (by rw [Δ_curve37a1]; norm_num)
    (by rw [card_point_curve37a1_zmod_two, card_point_curve37a1_zmod_three]; decide)

end Curve37a1Example

end PaperLib.WeierstrassCurve

end
