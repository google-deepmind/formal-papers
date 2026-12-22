module

public import PaperLib.NumberTheory.ModularForms.HilbertCuspForm
public import PaperLib.NumberTheory.ModularityLifting.EllipticModularity.Basic
public import PaperLib.RepresentationTheory.GaloisDeformation.Modularity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.RationalDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import PaperLib.NumberTheory.NumberField.NormValuation
import PaperLib.NumberTheory.ShimuraVariety.EllipticConductor
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Hilbert Newforms, Residual Modularity, Level Lowering, and Torsion Representations

Foundational interface for Hilbert newforms over totally real number fields, residual modularity
congruences, level-lowering conductor factorizations, and canonical mod-$p$ Galois and inertia
actions on elliptic-curve torsion points:

1. **Hilbert newforms (`HilbertModular.Newform`)**: normalized weight-two cuspidal Hecke
   newforms over a totally real number field $K$ at nonzero level $\mathfrak{n} \subseteq
   \mathcal{O}_K$, wrapping an underlying `HilbertModular.WeightTwoCuspForm` with first Fourier
   coefficient $1$, Hecke eigenform equations at primes $\nmid \mathfrak{n}$, non-membership in the
   oldform subspace, absence of nonzero lower-level eigenforms sharing the same eigenvalues, bad
   prime eigenvalue constraints, cofinite generation of $K_f \subset \mathbb{C}$,
   Ramanujan–Petersson bounds, non-vanishing `HilbertModular.Newform.toCuspForm_ne_zero`, and the
   rational level-one vanishing theorem `HilbertModular.isEmpty_newform_rat_top`.
2. **Residual modularity (`HilbertModular.IsResidualModular`)**: mod-$\omega$ congruence between the
   Hecke eigenvalues of a Hilbert newform and the local Frobenius traces / multiplicative-reduction
   signs of a Weierstrass curve over $K$, with norm-divisibility elimination lemmas
   (`HilbertModular.IsResidualModular.dvd_norm_sub_of_good`,
   `HilbertModular.IsResidualModular.dvd_norm_sub_of_multiplicative`,
   `HilbertModular.IsResidualModular.dvd_norm_sq_sub_of_multiplicative`).
3. **Elliptic curve Hilbert modularity and level lowering (`WeierstrassCurve`)**: the modularity
   predicate `WeierstrassCurve.IsHilbertModular` and the level-lowering ideal decomposition
   `WeierstrassCurve.levelLoweringIdeal` and `WeierstrassCurve.levelLoweringFactor`.
4. **Canonical mod-$p$ Galois and inertia representations (`WeierstrassCurve`)**: the geometric
   $p$-torsion subgroup `WeierstrassCurve.torsionPoints`, the absolute Galois action
   `WeierstrassCurve.modPGaloisRep`, irreducibility `WeierstrassCurve.IsModPIrreducible`,
   local inertia pullback `WeierstrassCurve.restrictInertiaHom`, inertia image
   `WeierstrassCurve.modPInertiaImage`, and isomorphism invariance under prime-to-$p$ isogenies
   and variable changes (`WeierstrassCurve.AreModPTorsionIso`).

## Main declarations

- `HilbertModular.Newform`, `HilbertModular.Newform.instNumberFieldCoeffField`,
  `HilbertModular.Newform.toCuspForm_ne_zero`,
  `HilbertModular.Newform.exists_prime_heckeEigenvalue_notMem_range_int`,
  `HilbertModular.Newform.exists_int_eq_of_coeffField_eq_bot`,
  `HilbertModular.isEmpty_newform_rat_top`
- `HilbertModular.IsResidualModular`, `HilbertModular.isResidualModular_def`,
  `HilbertModular.isResidualModular_iff`,
  `HilbertModular.IsResidualModular.dvd_norm_sub_of_good`,
  `HilbertModular.IsResidualModular.dvd_norm_sub_of_multiplicative`,
  `HilbertModular.IsResidualModular.dvd_norm_sq_sub_of_multiplicative`
- `WeierstrassCurve.IsHilbertModular`, `WeierstrassCurve.isHilbertModular_def`,
  `WeierstrassCurve.isHilbertModular_iff`, `WeierstrassCurve.IsHilbertModular.isResidualModular`
- `WeierstrassCurve.levelLoweringFactor`, `WeierstrassCurve.levelLoweringIdeal`,
  `WeierstrassCurve.levelLoweringIdeal_mul_levelLoweringFactor`,
  `WeierstrassCurve.levelLoweringIdeal_dvd_algorithmicConductor`,
  `WeierstrassCurve.dvd_levelLoweringIdeal_iff`,
  `WeierstrassCurve.not_dvd_levelLoweringIdeal_of_semistable_dvd`,
  `WeierstrassCurve.levelLoweringIdeal_eq_prod_of_semistable_away_from`
- `WeierstrassCurve.torsionPoints`, `WeierstrassCurve.modPGaloisRep`,
  `WeierstrassCurve.IsModPIrreducible`, `WeierstrassCurve.restrictInertiaHom`,
  `WeierstrassCurve.modPInertiaImage`, `WeierstrassCurve.AreModPTorsionIso`,
  `WeierstrassCurve.AreModPTorsionIso.inertia_natCard_eq`,
  `WeierstrassCurve.AreModPTorsionIso.of_isogeny_not_dvd_degree`,
  `WeierstrassCurve.AreModPTorsionIso.of_variableChange`,
  `WeierstrassCurve.not_isModPIrreducible_ofJ0_three`

## References

* Narasimha Kumar, Satyabrat Sahoo, *On the solutions of $x^2= By^p+Cz^p$ and $2x^2= By^p+Cz^p$
  over totally real fields*, arXiv:2301.09263 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped NumberField

universe u

namespace HilbertModular

section Newform

/-- A weight-two Hilbert cuspidal newform over a totally real number field `K` of nonzero level
`n ⊆ 𝓞 K`, wrapping a genuine normalized `HilbertModular.WeightTwoCuspForm K n` that is a Hecke
eigenform at all good primes, lies outside `HilbertModular.oldformSubmodule K n`, shares its good
Hecke eigenvalues with no nonzero lower-level cusp form, and satisfies the standard Atkin–Lehner
eigenvalue constraints at primes dividing `n`. -/
structure Newform (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (n : Ideal (𝓞 K)) : Type u where
  /-- The underlying parallel weight-two Hilbert cusp form of level `n`. -/
  toCuspForm : WeightTwoCuspForm K n
  /-- The coefficient field of the newform inside `ℂ`. -/
  coeffField : IntermediateField ℚ ℂ
  /-- The coefficient field is a number field. -/
  numberField_coeffField : NumberField coeffField
  /-- The Hecke eigenvalue `a_v(f)` at each height-one prime `v` of `𝓞 K`. -/
  heckeEigenvalue : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → 𝓞 coeffField
  /-- The level ideal is nonzero. -/
  level_ne_bot : n ≠ ⊥
  /-- Away from any finite set `S` and primes dividing `n`, the Hecke eigenvalues generate
  `coeffField` over `ℚ`. -/
  coeffField_eq_adjoin_cofinite :
    ∀ S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), S.Finite →
      coeffField = IntermediateField.adjoin ℚ (Set.range fun v :
        {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // ¬ v.asIdeal ∣ n ∧ v ∉ S} ↦
        ((heckeEigenvalue v.val : coeffField) : ℂ))
  /-- Archimedean Ramanujan–Petersson bound at primes not dividing the level. -/
  heckeEigenvalue_bound :
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n →
      ∀ σ : coeffField →+* ℂ,
        ‖σ (heckeEigenvalue v : coeffField)‖ ≤ 2 * Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)
  /-- Normalization: the first Fourier coefficient `a_{(1)}(f)` equals `1`. -/
  fourierCoeffOne_toCuspForm : fourierCoeffOne toCuspForm = 1
  /-- Good-prime Hecke eigenform equations for `toCuspForm`. -/
  isHeckeEigenformAt_toCuspForm :
    ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hvn : ¬ v.asIdeal ∣ n),
      IsHeckeEigenformAt v hvn ((heckeEigenvalue v : coeffField) : ℂ) toCuspForm
  /-- Newform condition: `toCuspForm` does not lie in the oldform subspace. -/
  not_mem_oldformSubmodule : toCuspForm ∉ oldformSubmodule K n
  /-- Strict newness: no nonzero cusp form of strictly smaller level shares the Hecke eigenvalues
  of `f` away from primes dividing `n`. -/
  not_exists_lower_eigenform :
    ∀ (m : Ideal (𝓞 K)) (_hm : m ≠ ⊥), m ∣ n → m ≠ n →
      ∀ g : WeightTwoCuspForm K m, g ≠ 0 →
        ¬ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          ¬ v.asIdeal ∣ n → ∀ (hvm : ¬ v.asIdeal ∣ m),
            IsHeckeEigenformAt v hvm ((heckeEigenvalue v : coeffField) : ℂ) g
  /-- At primes dividing `n`, `a_v(f) = 0` when `v ^ 2 ∣ n` and `a_v(f) ∈ {1, -1}` when `v ∥ n`.
-/
  badPrimeEigenvalue :
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.asIdeal ∣ n →
      (v.asIdeal ^ 2 ∣ n → heckeEigenvalue v = 0) ∧
        (¬ v.asIdeal ^ 2 ∣ n → heckeEigenvalue v = 1 ∨ heckeEigenvalue v = -1)

/-- Every Hilbert newform's coefficient field is a `NumberField`. -/
instance Newform.instNumberFieldCoeffField {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : Newform K n) :
    NumberField f.coeffField :=
  f.numberField_coeffField

/-- Every Hilbert newform has nonzero underlying cusp form. -/
theorem Newform.toCuspForm_ne_zero {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : Newform K n) :
    f.toCuspForm ≠ 0 := by
  intro h0
  have h := congrArg fourierCoeffOne h0
  rw [f.fourierCoeffOne_toCuspForm, fourierCoeffOne_zero] at h
  exact one_ne_zero h

/-- If the coefficient field of a Hilbert newform `f` strictly contains `ℚ`, then outside any finite
set `S` of primes there is a prime `v ∤ n` whose Hecke eigenvalue `a_v(f)` is not an integer. -/
theorem Newform.exists_prime_heckeEigenvalue_notMem_range_int {K : Type u} [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : Newform K n)
    (hne : f.coeffField ≠ ⊥) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n ∧ v ∉ S ∧
      ∀ m : ℤ, (f.heckeEigenvalue v : f.coeffField) ≠ (m : f.coeffField) := by
  by_contra h
  push Not at h
  have hle : f.coeffField ≤ ⊥ := by
    rw [f.coeffField_eq_adjoin_cofinite S S.finite_toSet, IntermediateField.adjoin_le_iff]
    rintro x ⟨⟨v, hvn, hvS⟩, rfl⟩
    obtain ⟨m, hm⟩ := h v hvn hvS
    dsimp only
    simp [hm]
  exact hne (le_bot_iff.mp hle)

/-- If the coefficient field of a Hilbert newform `f` equals `ℚ` (`⊥`), then every Hecke eigenvalue
`a_v(f)` is a rational integer. -/
theorem Newform.exists_int_eq_of_coeffField_eq_bot {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : Newform K n) (hbot : f.coeffField = ⊥)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ m : ℤ, (f.heckeEigenvalue v : f.coeffField) = (m : f.coeffField) := by
  have hmem : ((f.heckeEigenvalue v : f.coeffField) : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
    rw [← hbot]
    exact (f.heckeEigenvalue v : f.coeffField).property
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hintC : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
    rw [hq]
    exact (NumberField.RingOfIntegers.isIntegral_coe (f.heckeEigenvalue v)).map
      (IntermediateField.val f.coeffField)
  have hintQ : IsIntegral ℤ q := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp hintC
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hintQ
  refine ⟨m, Subtype.coe_injective ?_⟩
  simp [← hq, ← hm]

/-- There are no weight-two Hilbert newforms over `ℚ` of full level `⊤`. -/
theorem isEmpty_newform_rat_top : IsEmpty (Newform ℚ ⊤) :=
  ⟨fun f ↦ f.toCuspForm_ne_zero (subsingleton_weightTwoCuspForm_rat_top.elim f.toCuspForm 0)⟩

end Newform

section ResidualModular

/-- A Weierstrass curve `W` over a number field `K` is residually modular at prime `p` and
height-one prime `ω` of `𝓞 f.coeffField` attached to a Hilbert newform `f` of level `n` if `p` is
prime, `p ∈ ω`, and at every prime `v ∤ n` not dividing `p`, the Hecke eigenvalue `a_v(f)` satisfies
the mod-`ω` Eichler–Shimura congruence at good reduction and the `±(Nm(v) + 1)` congruence at
multiplicative reduction. -/
def IsResidualModular (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (W : WeierstrassCurve K) (p : ℕ) (f : Newform K n)
    (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)) : Prop :=
  p.Prime ∧ (p : 𝓞 f.coeffField) ∈ ω.asIdeal ∧
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n → (p : 𝓞 K) ∉ v.asIdeal →
      (((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) →
        (((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField) -
          f.heckeEigenvalue v) ∈ ω.asIdeal) ∧
       ((W.minimal (Localization.AtPrime v.asIdeal)).HasMultiplicativeReduction
          (Localization.AtPrime v.asIdeal) →
        ((((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) - f.heckeEigenvalue v ∈ ω.asIdeal) ∨
         ((-((Ideal.absNorm v.asIdeal : ℤ) + 1) : 𝓞 f.coeffField) - f.heckeEigenvalue v ∈
            ω.asIdeal))))

/-- Definitional formula for `HilbertModular.IsResidualModular`. -/
theorem isResidualModular_def (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (W : WeierstrassCurve K) (p : ℕ) (f : Newform K n)
    (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)) :
    IsResidualModular K W p f ω ↔
      p.Prime ∧ (p : 𝓞 f.coeffField) ∈ ω.asIdeal ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n → (p : 𝓞 K) ∉ v.asIdeal →
          (((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
              (Localization.AtPrime v.asIdeal) →
            (((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField) -
              f.heckeEigenvalue v) ∈ ω.asIdeal) ∧
           ((W.minimal (Localization.AtPrime v.asIdeal)).HasMultiplicativeReduction
              (Localization.AtPrime v.asIdeal) →
            ((((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) - f.heckeEigenvalue v ∈
                ω.asIdeal) ∨
             ((-((Ideal.absNorm v.asIdeal : ℤ) + 1) : 𝓞 f.coeffField) - f.heckeEigenvalue v ∈
                ω.asIdeal)))) :=
  Iff.rfl

/-- Unfolding characterization of `HilbertModular.IsResidualModular`. -/
@[simp, grind =]
theorem isResidualModular_iff (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (W : WeierstrassCurve K) (p : ℕ) (f : Newform K n)
    (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)) :
    IsResidualModular K W p f ω ↔
      p.Prime ∧ (p : 𝓞 f.coeffField) ∈ ω.asIdeal ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n → (p : 𝓞 K) ∉ v.asIdeal →
          (((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
              (Localization.AtPrime v.asIdeal) →
            (((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField) -
              f.heckeEigenvalue v) ∈ ω.asIdeal) ∧
           ((W.minimal (Localization.AtPrime v.asIdeal)).HasMultiplicativeReduction
              (Localization.AtPrime v.asIdeal) →
            ((((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) - f.heckeEigenvalue v ∈
                ω.asIdeal) ∨
             ((-((Ideal.absNorm v.asIdeal : ℤ) + 1) : 𝓞 f.coeffField) - f.heckeEigenvalue v ∈
                ω.asIdeal)))) :=
  Iff.rfl

private lemma prime_dvd_absNorm_of_natCast_mem {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hmem : (p : 𝓞 F) ∈ ω.asIdeal) : p ∣ Ideal.absNorm ω.asIdeal := by
  have hle : Ideal.span {(p : 𝓞 F)} ≤ ω.asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hdvd : Ideal.absNorm ω.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 F) := by
    rw [← Ideal.absNorm_span_natCast p]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hne_one : Ideal.absNorm ω.asIdeal ≠ 1 :=
    (Ideal.absNorm_eq_one_iff.not).mpr ω.isPrime.ne_top
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne_one
  have hqp : p = q :=
    (hp.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow (hq_dvd.trans hdvd))
  exact hqp ▸ hq_dvd

private lemma norm_ne_zero_of_ne_zero {F : Type*} [Field F] [NumberField F] {x : 𝓞 F}
    (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  have hspan : Ideal.span {x} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hx
  have hnz : (Algebra.norm ℤ x).natAbs ≠ 0 := by
    rw [← Ideal.absNorm_span_singleton]
    exact (Ideal.absNorm_eq_zero_iff.not).mpr hspan
  exact Int.natAbs_ne_zero.mp hnz

private lemma dvd_norm_of_mem_of_ne_zero {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (hpω : (p : 𝓞 F) ∈ ω.asIdeal) {x : 𝓞 F} (hxmem : x ∈ ω.asIdeal) (hx : x ≠ 0) :
    p ∣ (Algebra.norm ℤ x).natAbs ∧ Algebra.norm ℤ x ≠ 0 := by
  have hdvdω : Ideal.absNorm ω.asIdeal ∣ (Algebra.norm ℤ x).natAbs :=
    Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem hxmem)
  exact ⟨(prime_dvd_absNorm_of_natCast_mem hp hpω).trans hdvdω, norm_ne_zero_of_ne_zero hx⟩

/-- Good-reduction norm-divisibility criterion: under residual modularity at `p` and `ω`, if `v ∤ n`
and `(p : 𝓞 K) ∉ v`, `W` has good reduction at `v`, and `a_v(f) ≠ a_v(W)`, then `p` divides the
nonzero rational norm `|N_{K_f/ℚ}(a_v(f) - a_v(W))|`. -/
theorem IsResidualModular.dvd_norm_sub_of_good {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} {W : WeierstrassCurve K} {p : ℕ}
    {f : Newform K n} {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hres : IsResidualModular K W p f ω) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hvn : ¬ v.asIdeal ∣ n) (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal))
    (hne : f.heckeEigenvalue v ≠
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField)) :
    p ∣ (Algebra.norm ℤ (f.heckeEigenvalue v -
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField))).natAbs ∧
    Algebra.norm ℤ (f.heckeEigenvalue v -
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField)) ≠ 0 := by
  have hmem : f.heckeEigenvalue v -
      ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField) ∈ ω.asIdeal := by
    simpa only [neg_sub] using ω.asIdeal.neg_mem ((hres.2.2 v hvn hvp).1 hgood)
  exact dvd_norm_of_mem_of_ne_zero hres.1 hres.2.1 hmem (sub_ne_zero.mpr hne)

/-- Multiplicative-reduction norm-divisibility criterion: under residual modularity at `p` and `ω`,
if `v ∤ n`, `(p : 𝓞 K) ∉ v`, `W` has multiplicative reduction at `v`, and `a_v(f) ≠ ±(Nm(v) + 1)`,
then for one of the signs `m ∈ {Nm(v) + 1, -(Nm(v) + 1)}`, `p` divides the nonzero rational norm
`|N_{K_f/ℚ}(a_v(f) - m)|`. -/
theorem IsResidualModular.dvd_norm_sub_of_multiplicative {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} {W : WeierstrassCurve K} {p : ℕ}
    {f : Newform K n} {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hres : IsResidualModular K W p f ω) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hvn : ¬ v.asIdeal ∣ n) (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hmult : (W.minimal (Localization.AtPrime v.asIdeal)).HasMultiplicativeReduction
      (Localization.AtPrime v.asIdeal))
    (hpos : f.heckeEigenvalue v ≠ ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField))
    (hneg : f.heckeEigenvalue v ≠ (-((Ideal.absNorm v.asIdeal : ℤ) + 1) : 𝓞 f.coeffField)) :
    ∃ m : ℤ, (m = (Ideal.absNorm v.asIdeal : ℤ) + 1 ∨ m = -((Ideal.absNorm v.asIdeal : ℤ) + 1)) ∧
      p ∣ (Algebra.norm ℤ (f.heckeEigenvalue v - (m : 𝓞 f.coeffField))).natAbs ∧
      Algebra.norm ℤ (f.heckeEigenvalue v - (m : 𝓞 f.coeffField)) ≠ 0 := by
  rcases (hres.2.2 v hvn hvp).2 hmult with hm | hm
  · refine ⟨(Ideal.absNorm v.asIdeal : ℤ) + 1, Or.inl rfl, ?_⟩
    have hmem : f.heckeEigenvalue v -
        (((Ideal.absNorm v.asIdeal : ℤ) + 1 : ℤ) : 𝓞 f.coeffField) ∈ ω.asIdeal := by
      rw [Int.cast_add, Int.cast_one]
      simpa only [neg_sub] using ω.asIdeal.neg_mem hm
    have hne : f.heckeEigenvalue v -
        (((Ideal.absNorm v.asIdeal : ℤ) + 1 : ℤ) : 𝓞 f.coeffField) ≠ 0 := by
      rw [Int.cast_add, Int.cast_one]
      exact sub_ne_zero.mpr hpos
    exact dvd_norm_of_mem_of_ne_zero hres.1 hres.2.1 hmem hne
  · refine ⟨-((Ideal.absNorm v.asIdeal : ℤ) + 1), Or.inr rfl, ?_⟩
    have hmem : f.heckeEigenvalue v -
        ((-((Ideal.absNorm v.asIdeal : ℤ) + 1) : ℤ) : 𝓞 f.coeffField) ∈ ω.asIdeal := by
      rw [Int.cast_neg, Int.cast_add, Int.cast_one]
      simpa only [neg_sub] using ω.asIdeal.neg_mem hm
    have hne : f.heckeEigenvalue v -
        ((-((Ideal.absNorm v.asIdeal : ℤ) + 1) : ℤ) : 𝓞 f.coeffField) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_add, Int.cast_one]
      exact sub_ne_zero.mpr hneg
    exact dvd_norm_of_mem_of_ne_zero hres.1 hres.2.1 hmem hne

/-- Multiplicative-reduction norm-divisibility criterion in squared difference form: under residual
modularity at `p` and `ω`, if `v ∤ n`, `(p : 𝓞 K) ∉ v`, `W` has multiplicative reduction at `v`,
and `a_v(f) ≠ ±(Nm(v) + 1)`, then `p` divides `|N_{K_f/ℚ}(a_v(f)^2 - (Nm(v) + 1)^2)|` and the norm
is nonzero. -/
theorem IsResidualModular.dvd_norm_sq_sub_of_multiplicative {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} {W : WeierstrassCurve K} {p : ℕ}
    {f : Newform K n} {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hres : IsResidualModular K W p f ω) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hvn : ¬ v.asIdeal ∣ n) (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hmult : (W.minimal (Localization.AtPrime v.asIdeal)).HasMultiplicativeReduction
      (Localization.AtPrime v.asIdeal))
    (hpos : f.heckeEigenvalue v ≠ ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField))
    (hneg : f.heckeEigenvalue v ≠ (-((Ideal.absNorm v.asIdeal : ℤ) + 1) : 𝓞 f.coeffField)) :
    p ∣ (Algebra.norm ℤ (f.heckeEigenvalue v ^ 2 -
      ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2)).natAbs ∧
    Algebra.norm ℤ (f.heckeEigenvalue v ^ 2 -
      ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2) ≠ 0 := by
  have hne : f.heckeEigenvalue v ^ 2 -
      ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2 ≠ 0 := by
    have hfac : f.heckeEigenvalue v ^ 2 -
        ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2 =
        (f.heckeEigenvalue v - ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField)) *
        (f.heckeEigenvalue v - (-((Ideal.absNorm v.asIdeal : ℤ) + 1) : 𝓞 f.coeffField)) := by
      ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hpos) (sub_ne_zero.mpr hneg)
  have hmem : f.heckeEigenvalue v ^ 2 -
      ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2 ∈ ω.asIdeal := by
    rcases (hres.2.2 v hvn hvp).2 hmult with hm | hm
    · have hfac : f.heckeEigenvalue v ^ 2 -
          ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2 =
          (((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) - f.heckeEigenvalue v) *
          (-((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) - f.heckeEigenvalue v) := by
        ring
      rw [hfac]
      exact ω.asIdeal.mul_mem_right _ hm
    · have hfac : f.heckeEigenvalue v ^ 2 -
          ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2 =
          ((-((Ideal.absNorm v.asIdeal : ℤ) + 1) : 𝓞 f.coeffField) - f.heckeEigenvalue v) *
          (((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) - f.heckeEigenvalue v) := by
        ring
      rw [hfac]
      exact ω.asIdeal.mul_mem_right _ (by simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast,
        Int.cast_one] using hm)
  exact dvd_norm_of_mem_of_ne_zero hres.1 hres.2.1 hmem hne

end ResidualModular

end HilbertModular

namespace WeierstrassCurve

section HilbertModularity

/-- An elliptic curve `W` over a totally real number field `K` is Hilbert modular if there
exists a Hilbert newform `f` over `K` of level equal to the algorithmic conductor of `W` with
rational coefficient field `ℚ` (`⊥`) whose Hecke eigenvalues match the local Frobenius traces of
`W` at every prime of good reduction. -/
def IsHilbertModular (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (W : WeierstrassCurve K) [W.IsElliptic] : Prop :=
  ∃ f : HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)),
    f.coeffField = ⊥ ∧
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      ¬ v.asIdeal ∣ W.algorithmicConductor (𝓞 K) →
        ((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
            (Localization.AtPrime v.asIdeal) ∧
          ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
              (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
            (f.heckeEigenvalue v : f.coeffField))

/-- Definitional formula for `WeierstrassCurve.IsHilbertModular`. -/
theorem isHilbertModular_def (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (W : WeierstrassCurve K) [W.IsElliptic] :
    IsHilbertModular K W ↔
      ∃ f : HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)),
        f.coeffField = ⊥ ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          ¬ v.asIdeal ∣ W.algorithmicConductor (𝓞 K) →
            ((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
                (Localization.AtPrime v.asIdeal) ∧
              ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                  (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
                (f.heckeEigenvalue v : f.coeffField)) :=
  Iff.rfl

/-- Unfolding characterization of `WeierstrassCurve.IsHilbertModular`. -/
@[simp, grind =]
theorem isHilbertModular_iff (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (W : WeierstrassCurve K) [W.IsElliptic] :
    IsHilbertModular K W ↔
      ∃ f : HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)),
        f.coeffField = ⊥ ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          ¬ v.asIdeal ∣ W.algorithmicConductor (𝓞 K) →
            ((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
                (Localization.AtPrime v.asIdeal) ∧
              ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                  (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
                (f.heckeEigenvalue v : f.coeffField)) :=
  Iff.rfl

private lemma isResidualModular_of_newform {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {W : WeierstrassCurve K} [W.IsElliptic]
    {f : HilbertModular.Newform K (W.algorithmicConductor (𝓞 K))}
    (hmatch : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      ¬ v.asIdeal ∣ W.algorithmicConductor (𝓞 K) →
        ((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
            (Localization.AtPrime v.asIdeal) ∧
          ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
              (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
            (f.heckeEigenvalue v : f.coeffField)))
    {p : ℕ} (hp : p.Prime) {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hpω : (p : 𝓞 f.coeffField) ∈ ω.asIdeal) :
    HilbertModular.IsResidualModular K W p f ω := by
  refine ⟨hp, hpω, fun v hvn _ ↦ ⟨fun _ ↦ ?_, fun hmult ↦ ?_⟩⟩
  · have htr : (((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : 𝓞 f.coeffField)) =
        f.heckeEigenvalue v :=
      NumberField.RingOfIntegers.coe_injective (by simpa using (hmatch v hvn).2)
    rw [htr, sub_self]
    exact ω.asIdeal.zero_mem
  · exact absurd (hmatch v hvn).1 (hmult.not_hasGoodReduction (Localization.AtPrime v.asIdeal))

/-- Any Hilbert modular elliptic curve `W` over `K` admits a rational Hilbert newform `f` that is
residually modular for `W` at every rational prime `p` and every prime `ω` of `𝓞 f.coeffField`
lying above `p`. -/
theorem IsHilbertModular.exists_newform_forall_isResidualModular {K : Type u} [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] {W : WeierstrassCurve K} [W.IsElliptic]
    (hW : IsHilbertModular K W) :
    ∃ f : HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)),
      f.coeffField = ⊥ ∧
      ∀ (p : ℕ) (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)),
        p.Prime → (p : 𝓞 f.coeffField) ∈ ω.asIdeal →
          HilbertModular.IsResidualModular K W p f ω := by
  obtain ⟨f, hbot, hmatch⟩ := hW
  exact ⟨f, hbot, fun _ _ hp hpω ↦ isResidualModular_of_newform hmatch hp hpω⟩

/-- Any Hilbert modular elliptic curve `W` over `K` is residually modular at every prime `p` for
its associated rational newform `f` and some prime `ω` lying above `p`. -/
theorem IsHilbertModular.isResidualModular {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {W : WeierstrassCurve K} [W.IsElliptic]
    (hW : IsHilbertModular K W) {p : ℕ} (hp : p.Prime) :
    ∃ (f : HilbertModular.Newform K (W.algorithmicConductor (𝓞 K)))
      (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)),
      f.coeffField = ⊥ ∧ (p : 𝓞 f.coeffField) ∈ ω.asIdeal ∧
        HilbertModular.IsResidualModular K W p f ω := by
  obtain ⟨f, hbot, hmatch⟩ := hW
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ω, hω⟩ := NumberField.nonempty_primesOverNat f.coeffField p
  have hpω : (p : 𝓞 f.coeffField) ∈ ω.asIdeal := by
    have hlies := NumberField.mem_primesOverNat_iff.mp hω
    have hover := hlies.over
    have hp_mem : (p : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ) := Ideal.subset_span rfl
    rw [hover, Ideal.mem_comap] at hp_mem
    simpa using hp_mem
  exact ⟨f, ω, hbot, hpω, isResidualModular_of_newform hmatch hp hpω⟩

end HilbertModularity

section LevelLowering

variable (K : Type u) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ)

/-- The level-lowering divisor ideal $\mathfrak{m}_p = \prod_{v \parallel \mathfrak{n},\,
p \mid v(\Delta_v)} v$ of an elliptic curve `W` over `K` at a prime `p`. -/
noncomputable def levelLoweringFactor : Ideal (𝓞 K) :=
  ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    v.asIdeal ^ WeierstrassCurve.levelLoweringDivisorExp p
      (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
      (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal))

/-- Definitional formula for `WeierstrassCurve.levelLoweringFactor`. -/
theorem levelLoweringFactor_def :
    W.levelLoweringFactor K p =
      ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.asIdeal ^ WeierstrassCurve.levelLoweringDivisorExp p
          (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
          (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  rw [levelLoweringFactor]

/-- The level-lowered conductor ideal $\mathfrak{n}_p = \mathfrak{n} / \mathfrak{m}_p$ of an
elliptic curve `W` over `K` at a prime `p`. -/
noncomputable def levelLoweringIdeal : Ideal (𝓞 K) :=
  ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    v.asIdeal ^ WeierstrassCurve.loweredLevelExp p
      (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
      (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal))

/-- Definitional formula for `WeierstrassCurve.levelLoweringIdeal`. -/
theorem levelLoweringIdeal_def :
    W.levelLoweringIdeal K p =
      ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.asIdeal ^ WeierstrassCurve.loweredLevelExp p
          (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
          (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  rw [levelLoweringIdeal]

private lemma hasFiniteMulSupport_levelLoweringFactor :
    Function.HasFiniteMulSupport fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      v.asIdeal ^ WeierstrassCurve.levelLoweringDivisorExp p
        (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
        (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  refine Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count
    (W.algorithmicConductor_ne_bot (𝓞 K)) _ fun v ↦ ?_
  rw [W.count_algorithmicConductor (𝓞 K) v]
  exact WeierstrassCurve.levelLoweringDivisorExp_le _ _ _

private lemma hasFiniteMulSupport_levelLoweringIdeal :
    Function.HasFiniteMulSupport fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      v.asIdeal ^ WeierstrassCurve.loweredLevelExp p
        (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
        (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  refine Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count
    (W.algorithmicConductor_ne_bot (𝓞 K)) _ fun v ↦ ?_
  rw [W.count_algorithmicConductor (𝓞 K) v, WeierstrassCurve.loweredLevelExp_def]
  exact Nat.sub_le _ _

/-- `WeierstrassCurve.levelLoweringFactor` is nonzero. -/
theorem levelLoweringFactor_ne_bot : W.levelLoweringFactor K p ≠ ⊥ := by
  rw [levelLoweringFactor_def]
  exact finprod_ne_zero fun v ↦ pow_ne_zero _ v.ne_bot

/-- `WeierstrassCurve.levelLoweringIdeal` is nonzero. -/
theorem levelLoweringIdeal_ne_bot : W.levelLoweringIdeal K p ≠ ⊥ := by
  rw [levelLoweringIdeal_def]
  exact finprod_ne_zero fun v ↦ pow_ne_zero _ v.ne_bot

/-- The multiplicity of `v` in `W.levelLoweringFactor K p`. -/
@[simp]
theorem count_levelLoweringFactor (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (Associates.mk v.asIdeal).count (Associates.mk (W.levelLoweringFactor K p)).factors =
      WeierstrassCurve.levelLoweringDivisorExp p
        (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
        (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  rw [levelLoweringFactor_def]
  exact Ideal.count_finprod_asIdeal_pow (hasFiniteMulSupport_levelLoweringFactor K W p) v

/-- The multiplicity of `v` in `W.levelLoweringIdeal K p`. -/
@[simp]
theorem count_levelLoweringIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (Associates.mk v.asIdeal).count (Associates.mk (W.levelLoweringIdeal K p)).factors =
      WeierstrassCurve.loweredLevelExp p
        (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
        (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  rw [levelLoweringIdeal_def]
  exact Ideal.count_finprod_asIdeal_pow (hasFiniteMulSupport_levelLoweringIdeal K W p) v

/-- Exact level-lowering factorization: $\mathfrak{n}_p \cdot \mathfrak{m}_p = \mathfrak{n}$. -/
theorem levelLoweringIdeal_mul_levelLoweringFactor :
    W.levelLoweringIdeal K p * W.levelLoweringFactor K p = W.algorithmicConductor (𝓞 K) := by
  rw [levelLoweringIdeal_def, levelLoweringFactor_def,
    ← finprod_mul_distrib (hasFiniteMulSupport_levelLoweringIdeal K W p)
      (hasFiniteMulSupport_levelLoweringFactor K W p),
    W.algorithmicConductor_def (𝓞 K)]
  refine finprod_congr fun v ↦ ?_
  rw [← pow_add, WeierstrassCurve.loweredLevelExp_add_levelLoweringDivisorExp]

/-- The lowered level ideal divides the algorithmic conductor of `W`. -/
theorem levelLoweringIdeal_dvd_algorithmicConductor :
    W.levelLoweringIdeal K p ∣ W.algorithmicConductor (𝓞 K) :=
  ⟨W.levelLoweringFactor K p, (W.levelLoweringIdeal_mul_levelLoweringFactor K p).symm⟩

/-- `v ^ k` divides `W.levelLoweringIdeal K p` if and only if `k ≤ loweredLevelExp ...`. -/
theorem pow_dvd_levelLoweringIdeal_iff
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    v.asIdeal ^ k ∣ W.levelLoweringIdeal K p ↔
      k ≤ WeierstrassCurve.loweredLevelExp p
        (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
        (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  rw [← count_levelLoweringIdeal K W p v,
    IsDedekindDomain.HeightOneSpectrum.le_count_associates_iff_le_pow v
      (levelLoweringIdeal_ne_bot K W p),
    Ideal.dvd_iff_le]

/-- A height-one prime `v` divides `W.levelLoweringIdeal K p` if and only if the lowered level
exponent at `v` is positive. -/
theorem dvd_levelLoweringIdeal_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.asIdeal ∣ W.levelLoweringIdeal K p ↔
      0 < WeierstrassCurve.loweredLevelExp p
        (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
        (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  have h := pow_dvd_levelLoweringIdeal_iff K W p v 1
  rw [pow_one] at h
  exact h.trans Nat.one_le_iff_ne_zero |>.trans Nat.pos_iff_ne_zero.symm

/-- If `W` is semistable at `v` (`algorithmicOggExponent ≤ 1`) and `p ∣ val_v(Δ_v)`, then `v`
does not divide the lowered level ideal `W.levelLoweringIdeal K p`. -/
theorem not_dvd_levelLoweringIdeal_of_semistable_dvd
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hsemi : W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    (hdvd : p ∣ W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) :
    ¬ v.asIdeal ∣ W.levelLoweringIdeal K p := by
  rw [dvd_levelLoweringIdeal_iff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsemi with h0 | h1
  · simp [h0, WeierstrassCurve.loweredLevelExp_def]
  · simp [h1, hdvd]

/-- If outside a finite set `S`, `W` is semistable and `p ∣ val_v(Δ_v)`, then
`W.levelLoweringIdeal K p` equals the finite product of `v ^ loweredLevelExp` over `v ∈ S`. -/
theorem levelLoweringIdeal_eq_prod_of_semistable_away_from
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (haway : ∀ v ∉ S,
      W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1 ∧
        p ∣ W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) :
    W.levelLoweringIdeal K p =
      ∏ v ∈ S, v.asIdeal ^ WeierstrassCurve.loweredLevelExp p
        (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
        (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) := by
  rw [levelLoweringIdeal_def]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
  by_contra hvS
  obtain ⟨hsemi, hdvd⟩ := haway v hvS
  have hexp : WeierstrassCurve.loweredLevelExp p
      (W.algorithmicOggExponent (Localization.AtPrime v.asIdeal))
      (W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal)) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsemi with h0 | h1
    · simp [h0, WeierstrassCurve.loweredLevelExp_def]
    · simp [h1, hdvd]
  simp only [Function.mem_mulSupport, Ideal.one_eq_top, ne_eq] at hv
  exact hv (by rw [hexp, pow_zero, Ideal.one_eq_top])

/-- If outside a finite set `S`, `W` is semistable and `p ∣ val_v(Δ_v)`, then every prime divisor
`v` of `W.levelLoweringIdeal K p` lies in `S`. -/
theorem mem_of_dvd_levelLoweringIdeal_of_semistable_away_from
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (haway : ∀ v ∉ S,
      W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1 ∧
        p ∣ W.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal))
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hdvd : v.asIdeal ∣ W.levelLoweringIdeal K p) : v ∈ S := by
  by_contra hvS
  obtain ⟨hsemi, hp⟩ := haway v hvS
  exact W.not_dvd_levelLoweringIdeal_of_semistable_dvd K p hsemi hp hdvd

/-- The exponent of any height-one prime `v` in `W.levelLoweringIdeal K p` is at most its
algorithmic Ogg exponent. -/
theorem count_levelLoweringIdeal_le_algorithmicOggExponent
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (Associates.mk v.asIdeal).count (Associates.mk (W.levelLoweringIdeal K p)).factors ≤
      W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) := by
  rw [count_levelLoweringIdeal, WeierstrassCurve.loweredLevelExp_def]
  exact Nat.sub_le _ _

end LevelLowering

section TorsionGalois

/-- The geometric `p`-torsion subgroup `E(K^{alg})[p]` of a Weierstrass curve `W` over `K`. -/
abbrev torsionPoints (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) : Type u :=
  AddSubgroup.torsionBy ((W⁄(AlgebraicClosure K)).toAffine.Point) (p : ℤ)

/-- The mod-`p` Galois representation
`Gal(K^{alg}/K) →* Multiplicative (AddAut (E(K^{alg})[p]))` of `W` over `K`. -/
noncomputable def modPGaloisRep (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) :
    Field.absoluteGaloisGroup K →* Multiplicative (AddAut (W.torsionPoints K p)) where
  toFun σ := Multiplicative.ofAdd
    (AddEquiv.torsionByCongr (Affine.Point.mapEquiv W (σ : Gal(AlgebraicClosure K/K))) (p : ℤ))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext P
    rw [toAdd_ofAdd, AddEquiv.torsionByCongr_apply_coe, toAdd_one, AddAut.zero_apply]
    exact DFunLike.congr_fun (Affine.Point.mapEquiv_refl W) P.val
  map_mul' σ τ := by
    apply Multiplicative.toAdd.injective
    ext P
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, AddAut.add_apply,
      AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe,
      AddEquiv.torsionByCongr_apply_coe]
    exact DFunLike.congr_fun (Affine.Point.mapEquiv_trans W τ σ) P.val

/-- Definitional formula for `WeierstrassCurve.modPGaloisRep`. -/
theorem modPGaloisRep_def (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) (σ : Field.absoluteGaloisGroup K) :
    W.modPGaloisRep K p σ = Multiplicative.ofAdd
      (AddEquiv.torsionByCongr (Affine.Point.mapEquiv W (σ : Gal(AlgebraicClosure K/K)))
        (p : ℤ)) := by
  rw [modPGaloisRep]
  rfl

/-- On points, `W.modPGaloisRep K p σ` acts coordinatewise by `σ`. -/
@[simp]
theorem coe_modPGaloisRep_apply (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) (σ : Field.absoluteGaloisGroup K)
    (P : W.torsionPoints K p) :
    ((Multiplicative.toAdd (W.modPGaloisRep K p σ) P : W.torsionPoints K p) :
      (W⁄(AlgebraicClosure K)).toAffine.Point) =
      Affine.Point.map σ.toAlgHom (P : (W⁄(AlgebraicClosure K)).toAffine.Point) := by
  rw [modPGaloisRep_def, toAdd_ofAdd, AddEquiv.torsionByCongr_apply_coe]
  exact Affine.Point.mapEquiv_apply W (σ : Gal(AlgebraicClosure K/K)) P.val

/-- The mod-`p` Galois representation of `W` over `K` is irreducible if `E(K^{alg})[p]` has no
nontrivial proper `Gal(K^{alg}/K)`-invariant additive subgroup. -/
def IsModPIrreducible (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) : Prop :=
  ∀ H : AddSubgroup (W.torsionPoints K p),
    (∀ σ : Field.absoluteGaloisGroup K,
      ∀ P ∈ H, Multiplicative.toAdd (W.modPGaloisRep K p σ) P ∈ H) →
      H = ⊥ ∨ H = ⊤

/-- Definitional formula for `WeierstrassCurve.IsModPIrreducible`. -/
theorem isModPIrreducible_def (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) :
    IsModPIrreducible K W p ↔
      ∀ H : AddSubgroup (W.torsionPoints K p),
        (∀ σ : Field.absoluteGaloisGroup K,
          ∀ P ∈ H, Multiplicative.toAdd (W.modPGaloisRep K p σ) P ∈ H) →
          H = ⊥ ∨ H = ⊤ :=
  Iff.rfl

/-- Unfolding characterization of `WeierstrassCurve.IsModPIrreducible`. -/
@[simp, grind =]
theorem isModPIrreducible_iff (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) :
    IsModPIrreducible K W p ↔
      ∀ H : AddSubgroup (W.torsionPoints K p),
        (∀ σ : Field.absoluteGaloisGroup K,
          ∀ P ∈ H, Multiplicative.toAdd (W.modPGaloisRep K p σ) P ∈ H) →
          H = ⊥ ∨ H = ⊤ :=
  Iff.rfl

/-- Pullback homomorphism from the local inertia subgroup at a height-one prime `v` of `𝓞 K` to
the global absolute Galois group `Field.absoluteGaloisGroup K`, induced by an embedding
`IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)`. -/
noncomputable def restrictInertiaHom (K : Type u) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    TauCeti.inertiaSubgroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K :=
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K)) := ι.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K)) :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  (Field.absoluteGaloisGroup.mapOfAlgebra K (v.adicCompletion K)).toMonoidHom.comp
    (TauCeti.inertiaSubgroup (v.adicCompletion K)).subtype

/-- Definitional characterization of `WeierstrassCurve.restrictInertiaHom`: its action on
`AlgebraicClosure K` intertwines with the local inertia element via `IsAlgClosed.lift`. -/
theorem restrictInertiaHom_commutes (K : Type u) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (σ : TauCeti.inertiaSubgroup (v.adicCompletion K)) (x : AlgebraicClosure K) :
    IsAlgClosed.lift (R := K) (S := AlgebraicClosure K)
      (M := AlgebraicClosure (v.adicCompletion K))
      (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (restrictInertiaHom K v σ) x) =
      DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K)) σ.val
        (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K)
          (M := AlgebraicClosure (v.adicCompletion K)) x) := by
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K)) := ι.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K)) :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  dsimp only [restrictInertiaHom]
  exact ((σ.val : Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K)).restrictScalarsHom
    K).restrictNormal_commutes (AlgebraicClosure K) x

/-- The image of the local inertia group at `v` under the mod-`p` Galois representation of `W`. -/
noncomputable def modPInertiaImage {K : Type u} [Field K] [NumberField K]
    [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (p : ℕ) :
    Subgroup (Multiplicative (AddAut (W.torsionPoints K p))) :=
  ((W.modPGaloisRep K p).comp (restrictInertiaHom K v)).range

/-- Definitional formula for `WeierstrassCurve.modPInertiaImage`. -/
theorem modPInertiaImage_def {K : Type u} [Field K] [NumberField K]
    [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (p : ℕ) :
    W.modPInertiaImage v p = ((W.modPGaloisRep K p).comp (restrictInertiaHom K v)).range := by
  rw [modPInertiaImage]

/-- Two elliptic curves `W₁` and `W₂` over `K` have isomorphic mod-`p` Galois representations if
there is a `Gal(K^{alg}/K)`-equivariant additive equivalence between their `p`-torsion
subgroups. -/
def AreModPTorsionIso (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)] (p : ℕ)
    (W₁ W₂ : WeierstrassCurve K) : Prop :=
  ∃ e : W₁.torsionPoints K p ≃+ W₂.torsionPoints K p,
    ∀ σ : Field.absoluteGaloisGroup K, ∀ P : W₁.torsionPoints K p,
      e (Multiplicative.toAdd (W₁.modPGaloisRep K p σ) P) =
        Multiplicative.toAdd (W₂.modPGaloisRep K p σ) (e P)

/-- Definitional formula for `WeierstrassCurve.AreModPTorsionIso`. -/
theorem areModPTorsionIso_def (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)] (p : ℕ)
    (W₁ W₂ : WeierstrassCurve K) :
    AreModPTorsionIso K p W₁ W₂ ↔
      ∃ e : W₁.torsionPoints K p ≃+ W₂.torsionPoints K p,
        ∀ σ : Field.absoluteGaloisGroup K, ∀ P : W₁.torsionPoints K p,
          e (Multiplicative.toAdd (W₁.modPGaloisRep K p σ) P) =
            Multiplicative.toAdd (W₂.modPGaloisRep K p σ) (e P) :=
  Iff.rfl

/-- Unfolding characterization of `WeierstrassCurve.AreModPTorsionIso`. -/
@[simp, grind =]
theorem areModPTorsionIso_iff (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)] (p : ℕ)
    (W₁ W₂ : WeierstrassCurve K) :
    AreModPTorsionIso K p W₁ W₂ ↔
      ∃ e : W₁.torsionPoints K p ≃+ W₂.torsionPoints K p,
        ∀ σ : Field.absoluteGaloisGroup K, ∀ P : W₁.torsionPoints K p,
          e (Multiplicative.toAdd (W₁.modPGaloisRep K p σ) P) =
            Multiplicative.toAdd (W₂.modPGaloisRep K p σ) (e P) :=
  Iff.rfl

/-- Reflexivity of `WeierstrassCurve.AreModPTorsionIso`. -/
theorem AreModPTorsionIso.refl (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)] (p : ℕ)
    (W : WeierstrassCurve K) :
    AreModPTorsionIso K p W W :=
  ⟨AddEquiv.refl _, fun _ _ ↦ rfl⟩

/-- Symmetry of `WeierstrassCurve.AreModPTorsionIso`. -/
theorem AreModPTorsionIso.symm {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] {p : ℕ}
    {W₁ W₂ : WeierstrassCurve K} (h : AreModPTorsionIso K p W₁ W₂) :
    AreModPTorsionIso K p W₂ W₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun σ Q ↦ ?_⟩
  rw [e.symm_apply_eq, he, e.apply_symm_apply]

/-- Transitivity of `WeierstrassCurve.AreModPTorsionIso`. -/
theorem AreModPTorsionIso.trans {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] {p : ℕ}
    {W₁ W₂ W₃ : WeierstrassCurve K} (h₁₂ : AreModPTorsionIso K p W₁ W₂)
    (h₂₃ : AreModPTorsionIso K p W₂ W₃) : AreModPTorsionIso K p W₁ W₃ := by
  obtain ⟨e₁, he₁⟩ := h₁₂
  obtain ⟨e₂, he₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, fun σ P ↦ ?_⟩
  simp only [AddEquiv.trans_apply, he₁, he₂]

/-- Mod-`p` irreducibility is preserved under `WeierstrassCurve.AreModPTorsionIso`. -/
theorem AreModPTorsionIso.isModPIrreducible_iff {K : Type u} [Field K]
    [DecidableEq (AlgebraicClosure K)] {p : ℕ} {W₁ W₂ : WeierstrassCurve K}
    (h : AreModPTorsionIso K p W₁ W₂) :
    W₁.IsModPIrreducible K p ↔ W₂.IsModPIrreducible K p := by
  obtain ⟨e, he⟩ := h
  constructor
  · intro hirr H hH
    have hinv : ∀ σ, ∀ P ∈ H.comap e.toAddMonoidHom,
        Multiplicative.toAdd (W₁.modPGaloisRep K p σ) P ∈ H.comap e.toAddMonoidHom :=
      fun σ P hP ↦ by simpa [AddSubgroup.mem_comap, he] using hH σ (e P) hP
    rcases hirr (H.comap e.toAddMonoidHom) hinv with hbot | htop
    · left
      ext Q
      have hQ := congrArg (e.symm Q ∈ ·) hbot
      simpa [AddSubgroup.mem_comap] using hQ
    · right
      ext Q
      have hQ := congrArg (e.symm Q ∈ ·) htop
      simpa [AddSubgroup.mem_comap] using hQ
  · intro hirr H hH
    have hinv : ∀ σ, ∀ Q ∈ H.map e.toAddMonoidHom,
        Multiplicative.toAdd (W₂.modPGaloisRep K p σ) Q ∈ H.map e.toAddMonoidHom :=
      fun σ Q hQ ↦ by
        obtain ⟨P, hP, rfl⟩ := hQ
        exact ⟨Multiplicative.toAdd (W₁.modPGaloisRep K p σ) P, hH σ P hP, he σ P⟩
    rcases hirr (H.map e.toAddMonoidHom) hinv with hbot | htop
    · left
      ext P
      have hP := congrArg (e P ∈ ·) hbot
      simpa [AddSubgroup.mem_map] using hP
    · right
      ext P
      have hP := congrArg (e P ∈ ·) htop
      simpa [AddSubgroup.mem_map] using hP

/-- Isomorphic mod-`p` Galois representations have equal local inertia image cardinalities at every
height-one prime `v`. -/
theorem AreModPTorsionIso.inertia_natCard_eq {K : Type u} [Field K] [NumberField K]
    [DecidableEq (AlgebraicClosure K)] {p : ℕ} {W₁ W₂ : WeierstrassCurve K}
    (h : AreModPTorsionIso K p W₁ W₂) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Nat.card (W₁.modPInertiaImage v p) = Nat.card (W₂.modPInertiaImage v p) := by
  obtain ⟨e, he⟩ := h
  let ϕ : Multiplicative (AddAut (W₁.torsionPoints K p)) ≃*
      Multiplicative (AddAut (W₂.torsionPoints K p)) :=
    { toFun := fun ψ ↦ Multiplicative.ofAdd (e.symm.trans ((Multiplicative.toAdd ψ).trans e))
      invFun := fun ψ ↦ Multiplicative.ofAdd (e.trans ((Multiplicative.toAdd ψ).trans e.symm))
      left_inv := fun ψ ↦ by
        apply Multiplicative.toAdd.injective
        ext x
        simp
      right_inv := fun ψ ↦ by
        apply Multiplicative.toAdd.injective
        ext x
        simp
      map_mul' := fun ψ₁ ψ₂ ↦ by
        apply Multiplicative.toAdd.injective
        ext x
        simp [AddAut.add_def] }
  have hr₁ : (((W₁.modPGaloisRep K p).comp (restrictInertiaHom K v)).comp
      (⊤ : Subgroup _).subtype).range = W₁.modPInertiaImage v p := by
    rw [modPInertiaImage_def]
    ext x
    simp
  have hr₂ : (((W₂.modPGaloisRep K p).comp (restrictInertiaHom K v)).comp
      (⊤ : Subgroup _).subtype).range = W₂.modPInertiaImage v p := by
    rw [modPInertiaImage_def]
    ext x
    simp
  rw [← hr₁, ← hr₂]
  refine PaperLib.EllipticGaloisRep.inertia_range_natCard_eq (⊤ : Subgroup _)
    ((W₁.modPGaloisRep K p).comp (restrictInertiaHom K v))
    ((W₂.modPGaloisRep K p).comp (restrictInertiaHom K v)) ϕ fun σ _ ↦ ?_
  apply Multiplicative.toAdd.injective
  apply DFunLike.ext
  intro Q
  dsimp [ϕ]
  rw [he, e.apply_symm_apply]

/-- An isogeny of degree prime to `p` induces a Galois-equivariant isomorphism of mod-`p` torsion
representations over any field of characteristic zero. -/
theorem AreModPTorsionIso.of_isogeny_not_dvd_degree {K : Type u} [Field K] [CharZero K]
    [DecidableEq (AlgebraicClosure K)] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    {p : ℕ} (hp : p.Prime) (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine)
    (hdeg : ¬ p ∣ (TauCeti.Isogeny.Hom.ofIsogeny φ).degree) :
    AreModPTorsionIso K p W₁ W₂ := by
  let h := TauCeti.Isogeny.Hom.ofIsogeny φ
  let Kbar := AlgebraicClosure K
  let hbar : TauCeti.Isogeny.Hom (W₁.toAffine.baseChange Kbar) (W₂.toAffine.baseChange Kbar) :=
    h.map (algebraMap K Kbar)
  let hmap_add : AddMonoidHom (W₁.torsionPoints K p) (W₂.torsionPoints K p) :=
    { toFun := fun P ↦ ⟨hbar.pointMap P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← hbar.pointMapHom_apply, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      map_zero' := Subtype.ext (TauCeti.Isogeny.Hom.pointMap_zero hbar)
      map_add' := fun P Q ↦ Subtype.ext (hbar.pointMap_add P.val Q.val) }
  have hinj : Function.Injective hmap_add := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have hP0 : hbar.pointMap P.val = 0 := congrArg Subtype.val hP
    have hdegP : hbar.degree • P.val = 0 := by
      rw [← hbar.dual_pointMap_pointMap P.val, hP0, TauCeti.Isogeny.Hom.pointMap_zero]
    have hdeg_eq : hbar.degree = h.degree := TauCeti.Isogeny.Hom.degree_map h (algebraMap K Kbar)
    rw [hdeg_eq] at hdegP
    have hdeg' : ¬ p ∣ h.degree := by
      simpa [h, TauCeti.Isogeny.Hom.degree_ofIsogeny] using hdeg
    have hcop : Int.gcd (p : ℤ) (h.degree : ℤ) = 1 := by
      simpa [Int.gcd] using hp.coprime_iff_not_dvd.mpr hdeg'
    have hab : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) (h.degree : ℤ) +
        (h.degree : ℤ) * Int.gcdB (p : ℤ) (h.degree : ℤ) := by
      have hg := Int.gcd_eq_gcd_ab (p : ℤ) (h.degree : ℤ)
      rwa [hcop, Nat.cast_one] at hg
    have hpP : (p : ℤ) • P.val = 0 := by
      rw [natCast_zsmul]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.property
    have hdegPz : (h.degree : ℤ) • P.val = 0 := by simpa using hdegP
    apply Subtype.ext
    calc P.val = (1 : ℤ) • P.val := (one_zsmul P.val).symm
      _ = (Int.gcdA (p : ℤ) (h.degree : ℤ) * (p : ℤ) +
            Int.gcdB (p : ℤ) (h.degree : ℤ) * (h.degree : ℤ)) • P.val := by
            rw [hab]; ring_nf
      _ = Int.gcdA (p : ℤ) (h.degree : ℤ) • ((p : ℤ) • P.val) +
            Int.gcdB (p : ℤ) (h.degree : ℤ) • ((h.degree : ℤ) • P.val) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [hpP, hdegPz, zsmul_zero, zsmul_zero, add_zero]
  have hpKbar : ((p : ℤ) : Kbar) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  have hcard1 : Nat.card (W₁.torsionPoints K p) = p ^ 2 := by
    convert (W₁⁄Kbar).natCard_torsionBy (n := (p : ℤ)) hpKbar
    exact (Int.natAbs_natCast p).symm
  have hcard2 : Nat.card (W₂.torsionPoints K p) = p ^ 2 := by
    convert (W₂⁄Kbar).natCard_torsionBy (n := (p : ℤ)) hpKbar
    exact (Int.natAbs_natCast p).symm
  have hfin1 : Finite (W₁.torsionPoints K p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard1]; exact pow_ne_zero 2 hp.ne_zero)
  have hfin2 : Finite (W₂.torsionPoints K p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard2]; exact pow_ne_zero 2 hp.ne_zero)
  have hbij : Function.Bijective hmap_add :=
    hinj.bijective_of_nat_card_le (by rw [hcard1, hcard2])
  refine ⟨AddEquiv.ofBijective hmap_add hbij, fun σ P ↦ Subtype.ext ?_⟩
  have hlhs : ((AddEquiv.ofBijective hmap_add hbij
      (Multiplicative.toAdd (W₁.modPGaloisRep K p σ) P) : W₂.torsionPoints K p) :
      (W₂⁄Kbar).toAffine.Point) =
      hbar.pointMap ((Multiplicative.toAdd (W₁.modPGaloisRep K p σ) P :
        W₁.torsionPoints K p) : (W₁⁄Kbar).toAffine.Point) := rfl
  have hrhs : ((Multiplicative.toAdd (W₂.modPGaloisRep K p σ)
      (AddEquiv.ofBijective hmap_add hbij P) : W₂.torsionPoints K p) :
      (W₂⁄Kbar).toAffine.Point) =
      Affine.Point.map (σ : Gal(AlgebraicClosure K/K)).toAlgHom (hbar.pointMap P.val) := by
    rw [coe_modPGaloisRep_apply K W₂ p σ (AddEquiv.ofBijective hmap_add hbij P)]
    rfl
  rw [hlhs, hrhs, coe_modPGaloisRep_apply K W₁ p σ P]
  exact TauCeti.Isogeny.Hom.pointMap_map_algebraMap_map h
    (σ : Gal(AlgebraicClosure K/K)).toAlgHom P.val

/-- An admissible change of variables induces a Galois-equivariant isomorphism of mod-`p` torsion
representations. -/
theorem AreModPTorsionIso.of_variableChange {K : Type u} [Field K]
    [DecidableEq (AlgebraicClosure K)] {W : WeierstrassCurve K}
    (D : WeierstrassCurve.VariableChange K) (p : ℕ) :
    AreModPTorsionIso K p W (D • W) := by
  let e0 := (W.pointEquivVariableChange (AlgebraicClosure K) D).symm
  refine ⟨AddEquiv.torsionByCongr e0 (p : ℤ), fun σ P ↦ Subtype.ext ?_⟩
  rw [AddEquiv.torsionByCongr_apply_coe, coe_modPGaloisRep_apply, coe_modPGaloisRep_apply,
    AddEquiv.torsionByCongr_apply_coe]
  exact (W.map_pointEquivVariableChange_symm (AlgebraicClosure K) D σ.toAlgHom P.val).symm

/-- Non-vacuity and sharpness witness for `WeierstrassCurve.IsModPIrreducible`: over any field `K`
of characteristic zero, `Y² + Y = X³` (`WeierstrassCurve.ofJ0 K`) has a `K`-rational 3-torsion
point `(0, 0)`, so its mod-3 Galois representation is reducible. -/
theorem not_isModPIrreducible_ofJ0_three (K : Type u) [Field K] [CharZero K]
    [DecidableEq (AlgebraicClosure K)] :
    ¬ (WeierstrassCurve.ofJ0 K).IsModPIrreducible K 3 := by
  intro hirr
  let E := WeierstrassCurve.ofJ0 K
  let Kbar := AlgebraicClosure K
  have ha1 : (E⁄Kbar).toAffine.a₁ = 0 := by dsimp [E, WeierstrassCurve.ofJ0]; simp
  have ha2 : (E⁄Kbar).toAffine.a₂ = 0 := by dsimp [E, WeierstrassCurve.ofJ0]; simp
  have ha3 : (E⁄Kbar).toAffine.a₃ = 1 := by dsimp [E, WeierstrassCurve.ofJ0]; simp
  have ha4 : (E⁄Kbar).toAffine.a₄ = 0 := by dsimp [E, WeierstrassCurve.ofJ0]; simp
  have ha6 : (E⁄Kbar).toAffine.a₆ = 0 := by dsimp [E, WeierstrassCurve.ofJ0]; simp
  have hns : (E⁄Kbar).toAffine.Nonsingular (0 : Kbar) 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff,
      ha1, ha2, ha3, ha4, ha6]
    simp
  let P0 : (E⁄Kbar).toAffine.Point := WeierstrassCurve.Affine.Point.some 0 0 hns
  have h3P0 : (3 : ℤ) • P0 = 0 := by
    have h2 : (2 : ℤ) • P0 = -P0 := by
      have htwo : (2 : ℤ) • P0 = P0 + P0 := two_zsmul P0
      have hnegY : (E⁄Kbar).toAffine.negY (0 : Kbar) 0 = -1 := by
        rw [WeierstrassCurve.Affine.negY, ha1, ha3]
        simp
      have hxy : ¬ ((0 : Kbar) = 0 ∧ (0 : Kbar) = (E⁄Kbar).toAffine.negY 0 0) := by
        rw [hnegY]
        simp
      have hsl : (E⁄Kbar).toAffine.slope (0 : Kbar) 0 0 0 = 0 := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [hnegY]; simp),
          hnegY, ha1, ha2, ha4]
        simp
      have haddX : (E⁄Kbar).toAffine.addX (0 : Kbar) 0 0 = 0 := by
        rw [WeierstrassCurve.Affine.addX, ha1, ha2]
        simp
      have haddY : (E⁄Kbar).toAffine.addY (0 : Kbar) 0 0 0 = -1 := by
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, haddX, ha1, ha3]
        simp
      rw [htwo]
      dsimp [P0]
      rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.some.injEq]
      rw [hsl, haddX, haddY, ha1, ha3]
      simp
    calc (3 : ℤ) • P0 = ((2 : ℤ) + 1) • P0 := rfl
      _ = (2 : ℤ) • P0 + (1 : ℤ) • P0 := add_zsmul P0 2 1
      _ = -P0 + P0 := by rw [h2, one_zsmul]
      _ = 0 := neg_add_cancel P0
  let P : E.torsionPoints K 3 :=
    ⟨P0, AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← natCast_zsmul]; exact h3P0)⟩
  have hPne : P ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    simp [P, P0] at this
  have hPfix : ∀ σ : Field.absoluteGaloisGroup K,
      Multiplicative.toAdd (E.modPGaloisRep K 3 σ) P = P := by
    intro σ
    apply Subtype.ext
    rw [coe_modPGaloisRep_apply]
    simp [P, P0, WeierstrassCurve.Affine.Point.map_some]
  let H : AddSubgroup (E.torsionPoints K 3) := AddSubgroup.zmultiples P
  have hHinv : ∀ σ : Field.absoluteGaloisGroup K,
      ∀ Q ∈ H, Multiplicative.toAdd (E.modPGaloisRep K 3 σ) Q ∈ H := by
    intro σ Q hQ
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    rw [map_zsmul, hPfix σ]
    exact AddSubgroup.zsmul_mem H (AddSubgroup.mem_zmultiples P) k
  rcases hirr H hHinv with hbot | htop
  · exact hPne ((AddSubgroup.eq_bot_iff_forall H).mp hbot P (AddSubgroup.mem_zmultiples P))
  · have hcardE : Nat.card (E.torsionPoints K 3) = 9 := by
      have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
        norm_num [E, WeierstrassCurve.ofJ0, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩
      convert (E⁄Kbar).natCard_torsionBy (n := ((3 : ℕ) : ℤ)) (by norm_num)
      norm_num
    have hle : Nat.card H ≤ 3 := by
      have hsurj : Function.Surjective (fun k : Fin 3 ↦ (⟨(k : ℤ) • P,
          AddSubgroup.zsmul_mem H (AddSubgroup.mem_zmultiples P) _⟩ : H)) := by
        rintro ⟨Q, hQ⟩
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
        refine ⟨⟨(k % 3).toNat, by omega⟩, Subtype.ext ?_⟩
        have h3P : (3 : ℤ) • P = 0 := by
          change (3 : ℕ) • P = 0
          exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
        have hmod : (((⟨(k % 3).toNat, by omega⟩ : Fin 3) : ℕ) : ℤ) = k % 3 :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
        dsimp only
        rw [hmod]
        have hdiv : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
        conv_rhs => rw [hdiv]
        rw [add_zsmul, mul_zsmul, zsmul_comm, h3P, zsmul_zero, zero_add]
      simpa using Nat.card_le_card_of_surjective _ hsurj
    have htop_card : Nat.card H = Nat.card (E.torsionPoints K 3) := by
      rw [htop]
      exact Nat.card_congr (Equiv.Set.univ (E.torsionPoints K 3))
    omega

end TorsionGalois

end WeierstrassCurve

end
