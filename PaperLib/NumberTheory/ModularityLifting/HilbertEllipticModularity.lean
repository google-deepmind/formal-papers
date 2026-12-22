module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import PaperLib.NumberTheory.ModularForms.HilbertRationalCorrespondence
public import PaperLib.NumberTheory.ModularityLifting.KatzTorsionParity
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
public import TauCeti.NumberTheory.NumberField.Frobenius

import PaperLib.NumberTheory.GaloisDeformation.EllipticTorsionFrobenius
import PaperLib.RepresentationTheory.Algebra.ModularTraceRigidity
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-!
# Hilbert Elliptic Modularity, Level Lowering, and Eichler–Shimura Criteria

This module develops the matching-elliptic-curve predicate and Eichler–Shimura conjecture over
totally real number fields, base-case obstructions proved under standard Lean axioms, canonical
published external modularity-lifting and Eichler–Shimura megatheorems, and their
`@[megatheorem_corollary]` consequences using the Katz $m = 2$ parity criteria in
`KatzTorsionParity`.

## Main declarations

- `HilbertModular.Newform.HasMatchingEllipticCurve`,
  `HilbertModular.Newform.hasMatchingEllipticCurve_def`,
  `HilbertModular.Newform.hasMatchingEllipticCurve_iff`
- `HilbertModular.EichlerShimuraConjecture`, `HilbertModular.eichlerShimuraConjecture_def`,
  `HilbertModular.eichlerShimuraConjecture_iff`
- `HilbertModular.Newform.not_hasMatchingEllipticCurve_of_coeffField_ne_bot`,
  `HilbertModular.eichlerShimuraConjecture_rat_top`
- `PaperLib.HilbertModular.exists_finset_j_not_isStronglyHilbertModular_of_isTotallyReal`,
  `WeierstrassCurve.exists_finset_j_not_isHilbertModular_of_isTotallyReal`,
  `WeierstrassCurve.freitas_siksek_isModPIrreducible_of_isGalois`,
  `HilbertModular.finite_newform_of_isTotallyReal`, `WeierstrassCurve.hilbert_level_lowering`,
  `PaperLib.HilbertModular.hasMatchingEllipticCurve_or_principalSeries_modP`,
  `HilbertModular.Newform.darmon_eichler_shimura`,
  `WeierstrassCurve.freitas_siksek_eichler_shimura_of_potentialMultiplicative`,
  `WeierstrassCurve.areModPTorsionIso_of_isResidualModular_of_matching`
- `HilbertModular.eichlerShimuraConjecture_of_odd_finrank`,
  `WeierstrassCurve.exists_bound_isModPIrreducible_of_semistable_away_from`,
  `WeierstrassCurve.exists_bound_levelLowering_coeffField_eq_bot`,
  `WeierstrassCurve.exists_bound_matchingCurve_with_twoTorsion`

## References

- H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de
  Hilbert*, Ann. Sci. École Norm. Sup. (4) 19 (1986), 409–468, Theorem A,
  DOI `10.24033/asens.1512`.
- R. Taylor, *On Galois representations associated to Hilbert modular forms*, Invent. Math. 98
  (1989), 265–280, Theorem 1, DOI `10.1007/bf01388853`.
- A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) 141 (1995),
  443–551, DOI `10.2307/2118559`.
- R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  141 (1995), 553–572, DOI `10.2307/2118560`.
- C. Breuil, B. Conrad, F. Diamond, and R. Taylor, *On the modularity of elliptic curves over
  $\mathbb{Q}$: wild $3$-adic exercises*, J. Amer. Math. Soc. 14 (2001), 843–939, Theorem A,
  DOI `10.1090/S0894-0347-01-00370-8`.
- S.-W. Zhang, *Heights of Heegner points on Shimura curves*, Ann. of Math. (2) 153 (2001),
  27–147, Theorem 1.2.1, DOI `10.2307/2661372`.
- H. Darmon, *Rational Points on Modular Elliptic Curves*, CBMS 101, AMS, 2004, Theorem 7.7,
  DOI `10.1090/cbms/101`.
- N. Freitas, B. V. Le Hung, and S. Siksek, *Elliptic curves over real quadratic fields are
  modular*, Invent. Math. 201 (2015), 159–206, Theorems 1 and 5,
  DOI `10.1007/s00222-014-0550-z`.
- N. Freitas and S. Siksek, *The asymptotic Fermat's Last Theorem for five-sixths of real
  quadratic fields*, Compos. Math. 151 (2015), 1395–1415, Theorem 2.1 and Corollary 2.2,
  DOI `10.1112/s0010437x14007957`.
- N. Freitas and S. Siksek, *Criteria for irreducibility of mod p representations of Frey
  curves*, J. Théor. Nombres Bordeaux 27 (2015), 67–76, DOI `10.5802/jtnb.894`.
- M. Derickx, F. Najman, and S. Siksek, *Elliptic curves over totally real cubic fields are
  modular*, Ann. of Math. (2) 192 (2020), 1007–1026, Theorem 1,
  DOI `10.4007/annals.2020.192.3.7`.
* Narasimha Kumar, Satyabrat Sahoo, *On the solutions of $x^2= By^p+Cz^p$ and $2x^2= By^p+Cz^p$
  over totally real fields*, arXiv:2301.09263 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped NumberField Polynomial

universe u

namespace HilbertModular

/-! ### 1. Matching Elliptic Curves and Eichler–Shimura Conjecture -/

/-- A weight-two Hilbert newform `f` over a totally real number field `K` of level `n` has a
matching elliptic curve if there exists an elliptic curve `W` over `K` of conductor `n` having
good reduction at every prime `v ∤ n` with local Frobenius trace `a_v(W) = a_v(f)` in
`f.coeffField`. -/
def Newform.HasMatchingEllipticCurve
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (f : Newform K n) : Prop :=
  ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.algorithmicConductor (𝓞 K) = n ∧
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n →
      ((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) ∧
        ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
          (f.heckeEigenvalue v : f.coeffField))

/-- Definitional formula for `HilbertModular.Newform.HasMatchingEllipticCurve`. -/
theorem Newform.hasMatchingEllipticCurve_def
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (f : Newform K n) :
    f.HasMatchingEllipticCurve ↔
      ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.algorithmicConductor (𝓞 K) = n ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n →
          ((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
              (Localization.AtPrime v.asIdeal) ∧
            ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
              (f.heckeEigenvalue v : f.coeffField)) :=
  Iff.rfl

/-- Unfolding characterization of `HilbertModular.Newform.HasMatchingEllipticCurve`. -/
@[simp, grind =]
theorem Newform.hasMatchingEllipticCurve_iff
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (f : Newform K n) :
    f.HasMatchingEllipticCurve ↔
      ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.algorithmicConductor (𝓞 K) = n ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n →
          ((W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
              (Localization.AtPrime v.asIdeal) ∧
            ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
                (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
              (f.heckeEigenvalue v : f.coeffField)) :=
  Iff.rfl

/-- The Eichler–Shimura conjecture over a totally real number field `K`: every weight-two Hilbert
newform over `K` with rational Hecke eigenvalues (`f.coeffField = ⊥`) admits a matching elliptic
curve over `K`. -/
def EichlerShimuraConjecture
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K] : Prop :=
  ∀ (n : Ideal (𝓞 K)) (f : Newform K n), f.coeffField = ⊥ → f.HasMatchingEllipticCurve

/-- Definitional formula for `HilbertModular.EichlerShimuraConjecture`. -/
theorem eichlerShimuraConjecture_def
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    EichlerShimuraConjecture K ↔
      ∀ (n : Ideal (𝓞 K)) (f : Newform K n), f.coeffField = ⊥ → f.HasMatchingEllipticCurve :=
  Iff.rfl

/-- Unfolding characterization of `HilbertModular.EichlerShimuraConjecture`. -/
@[simp, grind =]
theorem eichlerShimuraConjecture_iff
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    EichlerShimuraConjecture K ↔
      ∀ (n : Ideal (𝓞 K)) (f : Newform K n), f.coeffField = ⊥ → f.HasMatchingEllipticCurve :=
  Iff.rfl

/-- **Base-case coefficient-field obstruction**: a Hilbert newform `f` whose coefficient field
strictly contains `ℚ` (`f.coeffField ≠ ⊥`) cannot have a matching elliptic curve over `K`. -/
theorem Newform.not_hasMatchingEllipticCurve_of_coeffField_ne_bot
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (f : Newform K n) (hne : f.coeffField ≠ ⊥) :
    ¬ f.HasMatchingEllipticCurve := by
  intro ⟨W, _, _, hmatch⟩
  obtain ⟨v, hvn, _, hvnot⟩ := f.exists_prime_heckeEigenvalue_notMem_range_int hne ∅
  exact hvnot _ (hmatch v hvn).2.symm

/-- **Level-one Eichler–Shimura case over `ℚ`**: every weight-two rational newform of full level
`⊤` over `ℚ` admits a matching elliptic curve (vacuously, since `Newform ℚ ⊤` is empty). -/
theorem eichlerShimuraConjecture_rat_top :
    ∀ f : Newform ℚ ⊤, f.coeffField = ⊥ → f.HasMatchingEllipticCurve :=
  fun f ↦ isEmpty_newform_rat_top.elim f

end HilbertModular

namespace PaperLib.HilbertModular

/-! ### 2. Canonical Published External Megatheorems -/

/-- **Strong Hilbert modularity of elliptic curves over totally real number fields**
(Carayol 1986, *Ann. Sci. École Norm. Sup.* (4) 19, 409–468, Theorem A,
DOI `10.24033/asens.1512`; Wiles 1995, *Ann. of Math.* (2) 141, 443–551,
DOI `10.2307/2118559`; Taylor–Wiles 1995, *Ann. of Math.* (2) 141, 553–572,
DOI `10.2307/2118560`; Breuil–Conrad–Diamond–Taylor 2001, *J. Amer. Math. Soc.* 14, 843–939,
Theorem A, DOI `10.1090/S0894-0347-01-00370-8`; Freitas–Le Hung–Siksek 2015, *Invent. Math.*
201, 159–206, Theorems 1 and 5, DOI `10.1007/s00222-014-0550-z`; Derickx–Najman–Siksek 2020,
*Ann. of Math.* (2) 192, 1007–1026, Theorem 1, DOI `10.4007/annals.2020.192.3.7`):
over any totally real number field `K`, there exists a finite set `S : Finset K` of exceptional
$j$-invariants — empty whenever `[K : ℚ] ≤ 3` — such that every elliptic curve `W` over `K` with
`W.j ∉ S` is strongly Hilbert modular, admitting a normalized weight-two cuspidal Hilbert newform
of exact level `W.algorithmicConductor (𝓞 K)` with rational coefficient field whose Fourier
coefficients match the local Frobenius traces of minimal models of `W` at all finite places. -/
megatheorem exists_finset_j_not_isStronglyHilbertModular_of_isTotallyReal
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    ∃ S : Finset K, (Module.finrank ℚ K ≤ 3 → S = ∅) ∧
      ∀ (W : WeierstrassCurve K) [W.IsElliptic],
        W.j ∉ S → PaperLib.HilbertModular.IsStronglyHilbertModular K W

private theorem rat_isTotallyReal_and_finrank_le_three :
    NumberField.IsTotallyReal ℚ ∧ Module.finrank ℚ ℚ ≤ 3 :=
  ⟨inferInstance, by rw [Module.finrank_self]; decide⟩

private theorem not_isStronglyHilbertModular_rat_of_conductor_top
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : W.algorithmicConductor (𝓞 ℚ) = ⊤) :
    ¬ PaperLib.HilbertModular.IsStronglyHilbertModular ℚ W := by
  intro hmod
  obtain ⟨f, _, _⟩ := (isStronglyHilbertModular_iff ℚ W).mp hmod
  exact _root_.HilbertModular.isEmpty_newform_rat_top.false (h ▸ f)

private theorem not_isElliptic_singular_zero_rat :
    ¬ (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem not_isTotallyReal_complex : ¬ NumberField.IsTotallyReal ℂ := by
  intro h
  have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal (RingHom.id ℂ)
  have hI : starRingEnd ℂ Complex.I = Complex.I := RingHom.congr_fun hreal Complex.I
  rw [Complex.conj_I] at hI
  exact Complex.I_ne_zero (by linear_combination -hI / 2)

end PaperLib.HilbertModular

namespace WeierstrassCurve

/-- **Uniform Hilbert modularity away from finitely many $j$-invariants**
(Freitas–Le Hung–Siksek 2015, *Invent. Math.* 201, Theorem 5): over any totally real number field
$K$, all elliptic curves over $K$ outside a finite exceptional set of $j$-invariants are Hilbert
modular. -/
@[megatheorem_corollary]
theorem exists_finset_j_not_isHilbertModular_of_isTotallyReal
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    ∃ S : Finset K, ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      W.j ∉ S → W.IsHilbertModular K := by
  obtain ⟨S, _, hmod⟩ :=
    PaperLib.HilbertModular.exists_finset_j_not_isStronglyHilbertModular_of_isTotallyReal K
  exact ⟨S, fun W _ hW ↦ (hmod W hW).isHilbertModular⟩

/-- **Uniform mod-$p$ Galois irreducibility over totally real Galois fields**
(Freitas–Siksek 2015, *J. Théor. Nombres Bordeaux* 27, Theorem 2): over any totally real Galois
number field $K/\mathbb{Q}$, there exists an explicit constant $C$ such that for every prime
$p > C$ and every elliptic curve $W/K$ that is semistable at all primes above $p$, the mod-$p$
Galois representation of $W$ is irreducible. -/
megatheorem freitas_siksek_isModPIrreducible_of_isGalois
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [IsGalois ℚ K] [DecidableEq (AlgebraicClosure K)] :
    ∃ C : ℕ, ∀ (p : ℕ), p.Prime → C < p →
      ∀ (W : WeierstrassCurve K) [W.IsElliptic],
        (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
          W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) →
        W.IsModPIrreducible K p

end WeierstrassCurve

namespace HilbertModular

/-- **Finiteness of Hilbert newforms of fixed level** (Shimura 1978, *Duke Math. J.* 45;
Atkin–Lehner theory): for any totally real number field $K$ and any nonzero ideal
$\mathfrak{n} \subseteq \mathcal{O}_K$, the set of normalized weight-two Hilbert cuspidal newforms
of level $\mathfrak{n}$ is finite. -/
megatheorem finite_newform_of_isTotallyReal
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (n : Ideal (𝓞 K)) :
    Finite (HilbertModular.Newform K n)

end HilbertModular

namespace WeierstrassCurve

/-- **Hilbert modular level lowering** (Freitas–Siksek 2015, *Compos. Math.* 151, Theorem 7;
Jarvis–Rajaei–Fujiwara): if an elliptic curve $W$ over a totally real number field $K$ is Hilbert
modular, $p \ge 5$ is an unramified prime in $K$ at which $W$ is semistable at all primes above
$p$, and the mod-$p$ representation of $W$ is irreducible, then $W$ is residually modular at $p$
attached to a weight-two Hilbert newform at the lowered level `W.levelLoweringIdeal K p`. -/
megatheorem hilbert_level_lowering
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hmod : W.IsHilbertModular K)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hunram : ¬ p ∣ (NumberField.discr K).natAbs)
    (hsemi : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
      W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    (hirr : W.IsModPIrreducible K p) :
    ∃ (f : HilbertModular.Newform K (W.levelLoweringIdeal K p))
      (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)),
      ((p : 𝓞 f.coeffField) ∈ ω.asIdeal ∧ HilbertModular.IsResidualModular K W p f ω)

end WeierstrassCurve

namespace PaperLib.HilbertModular

/-- **Eichler–Shimura dichotomy for rational weight-two Hilbert newforms**
(H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de Hilbert*,
Ann. Sci. École Norm. Sup. (4) 19 (1986), 409–468, Theorem A, DOI `10.24033/asens.1512`;
R. Taylor, *On Galois representations associated to Hilbert modular forms*, Invent. Math. 98
(1989), 265–280, Theorem 1, DOI `10.1007/bf01388853`; S.-W. Zhang, *Heights of Heegner points on
Shimura curves*, Ann. of Math. (2) 153 (2001), 27–147, Theorem 1.2.1, DOI `10.2307/2661372`;
H. Darmon, *Rational Points on Modular Elliptic Curves*, CBMS 101, AMS, 2004, Theorem 7.7,
DOI `10.1090/cbms/101`; N. Freitas and S. Siksek, *The asymptotic Fermat's Last Theorem for
five-sixths of real quadratic fields*, Compos. Math. 151 (2015), 1395–1415, Theorem 2.1,
DOI `10.1112/s0010437x14007957`):
for any weight-two Hilbert cuspidal newform `f` of nonzero level `n ⊆ 𝓞 K` over a totally real
number field `K` with rational coefficient field (`f.coeffField = ⊥`), either `f` admits a matching
elliptic curve over `K`, or `[K : ℚ]` is even and every finite local component of `f` is a
trivial-central-character principal series — whence `n = a ^ 2` for some ideal `a` of `𝓞 K` and,
for every rational prime `p`, `f` admits a mod-`p` Galois representation factoring through a finite
Galois extension `L₀ / K` whose Frobenius traces away from `n p` equal `a_w(f) mod p` and whose
inertia image at every `v ∤ p` has cardinality dividing `(Nm(v) - 1) * Nm(v) ^ m` for some `m`. -/
megatheorem hasMatchingEllipticCurve_or_principalSeries_modP
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (f : _root_.HilbertModular.Newform K n) (hbot : f.coeffField = ⊥) :
    f.HasMatchingEllipticCurve ∨
      (Even (Module.finrank ℚ K) ∧
        (∃ a : Ideal (𝓞 K), n = a ^ 2) ∧
        ∀ (p : ℕ), p.Prime →
          ∃ (ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) (ZMod p))
            (L₀ : IntermediateField K (AlgebraicClosure K))
            (_ : Normal K L₀) (_ : FiniteDimensional K L₀),
            (∀ σ : Field.absoluteGaloisGroup K,
              AlgEquiv.restrictNormalHom L₀ σ = 1 → ρ σ = 1) ∧
            (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
              ¬ w.asIdeal ∣ n → (p : 𝓞 K) ∉ w.asIdeal →
              ∀ (Q : Ideal (𝓞 L₀)) [Q.IsPrime] [Q.LiesOver w.asIdeal]
                (σ : Field.absoluteGaloisGroup K),
                IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom L₀ σ) Q →
                ∀ a : ℤ, (f.heckeEigenvalue w : f.coeffField) = (a : f.coeffField) →
                  Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)) = (a : ZMod p)) ∧
            (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
              (p : 𝓞 K) ∉ v.asIdeal →
              ∃ m : ℕ,
                Nat.card ((ρ.comp (WeierstrassCurve.restrictInertiaHom K v)).range) ∣
                  (Ideal.absNorm v.asIdeal - 1) * Ideal.absNorm v.asIdeal ^ m))

private theorem hasMatchingEllipticCurve_or_principalSeries_modP_rat_top
    (f : _root_.HilbertModular.Newform ℚ ⊤) :
    f.HasMatchingEllipticCurve ∨
      (Even (Module.finrank ℚ ℚ) ∧ ∃ a : Ideal (𝓞 ℚ), (⊤ : Ideal (𝓞 ℚ)) = a ^ 2) :=
  (_root_.HilbertModular.isEmpty_newform_rat_top.false f).elim

private theorem hasMatchingEllipticCurve_sharpness_coeffField_ne_bot
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (f : _root_.HilbertModular.Newform K n) (hne : f.coeffField ≠ ⊥) :
    ¬ f.HasMatchingEllipticCurve :=
  f.not_hasMatchingEllipticCurve_of_coeffField_ne_bot hne

end PaperLib.HilbertModular

namespace HilbertModular

/-- **Darmon–Zhang Eichler–Shimura criterion** (Darmon 2004, *CBMS* 101, Theorem 7.7; Zhang
2001): every weight-two rational Hilbert newform `f` over a totally real number field $K$ admits a
matching elliptic curve over $K$ whenever $[K : \mathbb{Q}]$ is odd or the level of `f` has a
prime factor of multiplicity one. -/
@[megatheorem_corollary]
theorem Newform.darmon_eichler_shimura
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (f : Newform K n) (hbot : f.coeffField = ⊥)
    (hcond : Odd (Module.finrank ℚ K) ∨
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣ n ∧ ¬ v.asIdeal ^ 2 ∣ n) :
    f.HasMatchingEllipticCurve := by
  rcases PaperLib.HilbertModular.hasMatchingEllipticCurve_or_principalSeries_modP f hbot with
    hmatch | ⟨heven, ⟨a, rfl⟩, _⟩
  · exact hmatch
  · rcases hcond with hodd | ⟨v, hvdvd, hvsq⟩
    · exact absurd hodd (Nat.not_odd_iff_even.mpr heven)
    · have hva : v.asIdeal ∣ a :=
        (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_of_dvd_pow hvdvd
      exact absurd (pow_dvd_pow_of_dvd hva 2) hvsq

end HilbertModular

namespace WeierstrassCurve

private noncomputable def esPointCoords {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [DecidableEq F] : W.Point → Finset F
  | .zero => ∅
  | .some x y _ => {x, y}

private lemma mem_esPointCoords_of_some {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [DecidableEq F] {x y : F} (h : W.Nonsingular x y) :
    x ∈ esPointCoords (WeierstrassCurve.Affine.Point.some x y h) ∧
      y ∈ esPointCoords (WeierstrassCurve.Affine.Point.some x y h) := by
  simp [esPointCoords]

private lemma exists_esPoint_baseChange_of_coords_mem
    {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) {L : IntermediateField K (AlgebraicClosure K)} [DecidableEq L]
    (P : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hP : ∀ x ∈ esPointCoords P, x ∈ L) :
    ∃ Q : (W.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y hns =>
    have hx : x ∈ L := hP x (mem_esPointCoords_of_some hns).1
    have hy : y ∈ L := hP y (mem_esPointCoords_of_some hns).2
    have hns_L : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      (WeierstrassCurve.Affine.baseChange_nonsingular W.toAffine
        (f := L.val) Subtype.val_injective ⟨x, hx⟩ ⟨y, hy⟩).mp hns
    exact ⟨WeierstrassCurve.Affine.Point.some ⟨x, hx⟩ ⟨y, hy⟩ hns_L, rfl⟩

private lemma natCast_mem_of_prime_dvd_absNorm {K : Type u} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hdvd : p ∣ Ideal.absNorm v.asIdeal) : (p : 𝓞 K) ∈ v.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  have : v.asIdeal.IsPrime := v.isPrime
  have hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ v.asIdeal) :=
    Nat.finite_of_card_ne_zero (hcard ▸ (Ideal.absNorm_eq_zero_iff.not).mpr v.ne_bot)
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (hcard ▸ hdvd)
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hx; exact hp.ne_one hx.symm
  have hpx : (p : 𝓞 K ⧸ v.asIdeal) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have hp0 : (p : 𝓞 K ⧸ v.asIdeal) = 0 := (mul_eq_zero.mp hpx).resolve_right hx0
  have hmk : Ideal.Quotient.mk v.asIdeal (p : 𝓞 K) = 0 := by simpa using hp0
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmk

/-- **Freitas–Siksek Eichler–Shimura criterion via potential multiplicative reduction**
(Freitas–Siksek 2015, *Compos. Math.* 151, Corollary 2.2): if $W/K$ is residually modular at
$p \ge 5$ with irreducible mod-$p$ representation attached to a rational newform `f`, and at some
prime $v \nmid p$ of potential multiplicative reduction the local inertia image has size divisible
by $p$ while $p \nmid (\mathrm{Nm}(v) \pm 1)$, then `f` admits a matching elliptic curve over $K$.
-/
@[megatheorem_corollary]
theorem freitas_siksek_eichler_shimura_of_potentialMultiplicative
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [DecidableEq (AlgebraicClosure K)]
    {n : Ideal (𝓞 K)} (W : WeierstrassCurve K) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {f : HilbertModular.Newform K n} (hbot : f.coeffField = ⊥)
    {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hres : HilbertModular.IsResidualModular K W p f ω)
    (hirr : W.IsModPIrreducible K p)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hpm : ¬ W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal))
    (hdvd : p ∣ Nat.card (W.modPInertiaImage v p))
    (hsub : ¬ p ∣ Ideal.absNorm v.asIdeal - 1)
    (hadd : ¬ p ∣ Ideal.absNorm v.asIdeal + 1) :
    f.HasMatchingEllipticCurve := by
  classical
  have _ := hp5; have _ := hpm; have _ := hadd
  rcases PaperLib.HilbertModular.hasMatchingEllipticCurve_or_principalSeries_modP f hbot with
    hmatch | ⟨_, _, hmodP⟩
  · exact hmatch
  · exfalso
    obtain ⟨ρ, L₀, hNorm₀, hFin₀, _, htr_ρ, hinert_ρ⟩ := hmodP p hp
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let _ : Module (ZMod p) (W.torsionPoints K p) :=
      PaperLib.NumberTheory.instModuleZModTorsionPoints W p
    let Kbar := AlgebraicClosure K
    have hpK : ((p : ℤ) : Kbar) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hfin_W : Finite (W.torsionPoints K p) := Nat.finite_of_card_ne_zero (by
      convert pow_ne_zero 2 hp.ne_zero
      convert (W.baseChange Kbar).natCard_torsionBy (n := (p : ℤ)) hpK
      exact (Int.natAbs_natCast p).symm)
    let _ : Fintype (W.torsionPoints K p) := Fintype.ofFinite _
    obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Kbar)
      (Polynomial.degree_cyclotomic_pos p Kbar hp.pos).ne'
    have hζ : IsPrimitiveRoot ζ p := (Polynomial.isRoot_cyclotomic_iff).mp hζ_root
    let S_gen : Finset Kbar := {ζ} ∪
      ((Finset.univ : Finset (W.torsionPoints K p)).biUnion fun P ↦ esPointCoords P.val)
    have hS_alg : ∀ x ∈ (S_gen : Set Kbar), _root_.IsIntegral K x :=
      fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    let E₁ : IntermediateField K Kbar := IntermediateField.adjoin K (S_gen : Set Kbar)
    have : FiniteDimensional K E₁ := IntermediateField.finiteDimensional_adjoin hS_alg
    let E₀ : IntermediateField K Kbar := L₀ ⊔ E₁
    have : FiniteDimensional K E₀ := IntermediateField.finiteDimensional_sup L₀ E₁
    let L : IntermediateField K Kbar := IntermediateField.normalClosure K E₀ Kbar
    have hnc : IsNormalClosure K E₀ L :=
      (Algebra.IsAlgebraic.of_finite K E₀).isNormalClosure_normalClosure fun _ ↦
        IsAlgClosed.splits _
    have : Normal K L := hnc.normal
    have : FiniteDimensional K L := inferInstance
    have : FiniteDimensional ℚ L := Module.Finite.trans K L
    have : NumberField L := ⟨⟩
    have : IsGalois K L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
    have hE₀L : E₀ ≤ L := IntermediateField.le_normalClosure E₀
    have hL₀L : L₀ ≤ L := le_sup_left.trans hE₀L
    have hE₁L : E₁ ≤ L := le_sup_right.trans hE₀L
    let _ : Algebra L₀ L := (IntermediateField.inclusion hL₀L).toAlgebra
    have _ : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq' rfl
    have hζ_mem : ζ ∈ L :=
      hE₁L (IntermediateField.subset_adjoin K (S_gen : Set Kbar) (by simp [S_gen]))
    have hμ : ∀ ξ : Kbar, ξ ^ p = 1 → ξ ∈ L := by
      intro ξ hξ
      obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
      exact pow_mem hζ_mem i
    have hL_W : ∀ P : W.torsionPoints K p,
        ∃ Q : (W.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P.val :=
      fun P ↦ exists_esPoint_baseChange_of_coords_mem W P.val fun x hx ↦
        hE₁L (IntermediateField.subset_adjoin K (S_gen : Set Kbar) (by
          simp only [S_gen, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨P, hx⟩))
    have hp_ideal_ne : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact_mod_cast hp.ne_zero
    let S_bad : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
      (Ideal.finite_factors f.level_ne_bot).toFinset ∪
        (Ideal.finite_factors (W.algorithmicConductor_ne_bot (𝓞 K))).toFinset ∪
        (Ideal.finite_factors hp_ideal_ne).toFinset
    let ρEnd : Field.absoluteGaloisGroup K →*
        ((Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p)) :=
      { toFun := fun σ ↦ Matrix.toLin' (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p))
        map_one' := by simp; rfl
        map_mul' := fun σ τ ↦ by simp; rfl }
    have htr : ∀ σ : Field.absoluteGaloisGroup K,
        LinearMap.trace (ZMod p) (W.torsionPoints K p)
          (PaperLib.NumberTheory.modPGaloisRepEnd K W p σ) =
          LinearMap.trace (ZMod p) (Fin 2 → ZMod p) (ρEnd σ) := by
      intro σ
      let σGal : Gal(Kbar/K) := σ
      let g : Gal(L/K) := AlgEquiv.restrictNormalHom L σGal
      have hinf : (NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk g)).Infinite :=
        NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk g)
      obtain ⟨w, hw_mem, hw_not⟩ := (hinf.sdiff (Finset.finite_toSet S_bad)).nonempty
      have hwn : ¬ w.asIdeal ∣ n := fun h ↦ hw_not (Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h)))
      have hwW : ¬ w.asIdeal ∣ W.algorithmicConductor (𝓞 K) := fun h ↦ hw_not
        (Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h)))
      have hwp : (p : 𝓞 K) ∉ w.asIdeal := fun h ↦ hw_not (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr (Ideal.dvd_span_singleton.mpr h)))
      have hgoodW : (W.minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
          (Localization.AtPrime w.asIdeal) := by
        simpa [WeierstrassCurve.dvd_algorithmicConductor_iff] using hwW
      obtain ⟨Q, hQ⟩ :=
        NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_mem
      have : Q.val.IsPrime := Q.property.1
      have : Q.val.LiesOver w.asIdeal := Q.property.2
      have hQ₀_frob : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom L₀ σ)
          (Q.val.under (𝓞 L₀)) := by
        have hres_frob := IsArithFrobAt.restrictNormal (M := L₀) hQ
        have hreq : (AlgEquiv.restrictNormalHom L σ).restrictNormal L₀ =
            AlgEquiv.restrictNormalHom L₀ σ := by
          ext x
          have h1 := (AlgEquiv.restrictNormalHom L σ).restrictNormal_commutes L₀ x
          have h2 : (algebraMap L₀ L
              ((AlgEquiv.restrictNormalHom L σ).restrictNormal L₀ x) : Kbar) =
              ((AlgEquiv.restrictNormalHom L σ) (algebraMap L₀ L x) : Kbar) :=
            congrArg Subtype.val h1
          have h3 := σGal.restrictNormal_commutes L (algebraMap L₀ L x)
          have h4 := σGal.restrictNormal_commutes L₀ x
          calc ((AlgEquiv.restrictNormalHom L σ).restrictNormal L₀ x : Kbar)
              = (algebraMap L₀ L
                  ((AlgEquiv.restrictNormalHom L σ).restrictNormal L₀ x) : Kbar) := rfl
            _ = ((AlgEquiv.restrictNormalHom L σ) (algebraMap L₀ L x) : Kbar) := h2
            _ = σGal (algebraMap L₀ L x : Kbar) := h3
            _ = σGal (x : Kbar) := rfl
            _ = (AlgEquiv.restrictNormalHom L₀ σ x : Kbar) := h4.symm
        rwa [hreq] at hres_frob
      have : (Q.val.under (𝓞 L₀)).IsPrime := Ideal.IsPrime.under (𝓞 L₀) Q.val
      have : (Q.val.under (𝓞 L₀)).LiesOver w.asIdeal := by
        constructor
        rw [Ideal.under_under]
        exact Q.property.2.over
      obtain ⟨a, ha⟩ := f.exists_int_eq_of_coeffField_eq_bot hbot w
      have htr_f : Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)) = (a : ZMod p) :=
        htr_ρ w hwn hwp (Q.val.under (𝓞 L₀)) σ hQ₀_frob a ha
      have htr_W : LinearMap.trace (ZMod p) (W.torsionPoints K p)
          (PaperLib.NumberTheory.modPGaloisRepEnd K W p σ) =
          (((W.minimal (Localization.AtPrime w.asIdeal)).reduction
            (Localization.AtPrime w.asIdeal)).frobeniusTrace : ZMod p) :=
        PaperLib.NumberTheory.trace_modPGaloisRepEnd_eq_frobeniusTrace W hL_W hμ hwp hgoodW σ hQ
      have htr_lin : LinearMap.trace (ZMod p) (Fin 2 → ZMod p) (ρEnd σ) =
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        simp [ρEnd]
      rw [htr_W, htr_lin, htr_f]
      let aW : ℤ := ((W.minimal (Localization.AtPrime w.asIdeal)).reduction
        (Localization.AtPrime w.asIdeal)).frobeniusTrace
      change (aW : ZMod p) = (a : ZMod p)
      by_cases heq : a = aW
      · rw [heq]
      · have heig : f.heckeEigenvalue w = (a : 𝓞 f.coeffField) :=
          NumberField.RingOfIntegers.coe_injective (by
            change ((f.heckeEigenvalue w : 𝓞 f.coeffField) : f.coeffField) =
              ((a : ℤ) : f.coeffField)
            exact ha)
        have hne : f.heckeEigenvalue w ≠ (aW : 𝓞 f.coeffField) := by
          rw [heig]
          exact fun h ↦ heq (by exact_mod_cast h)
        obtain ⟨hdvd_n, _⟩ := hres.dvd_norm_sub_of_good hwn hwp hgoodW hne
        rw [heig, ← Int.cast_sub] at hdvd_n
        have hnorm : Algebra.norm ℤ ((a - aW : ℤ) : 𝓞 f.coeffField) =
            (a - aW) ^ Module.finrank ℤ (𝓞 f.coeffField) := by
          simpa only [eq_intCast] using
            Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 f.coeffField) (a - aW)
        rw [hnorm, Int.natAbs_pow] at hdvd_n
        have hdvd_diff : p ∣ (a - aW).natAbs := hp.dvd_of_dvd_pow hdvd_n
        have hmod : ((a - aW : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (a - aW) p).mpr (Int.natCast_dvd.mpr hdvd_diff)
        rw [Int.cast_sub, sub_eq_zero] at hmod
        exact hmod.symm
    have hMirr : ∀ H : Submodule (ZMod p) (W.torsionPoints K p),
        (∀ σ : Field.absoluteGaloisGroup K,
          ∀ P ∈ H, PaperLib.NumberTheory.modPGaloisRepEnd K W p σ P ∈ H) →
        H = ⊥ ∨ H = ⊤ := by
      intro H hH
      have hirr' := (WeierstrassCurve.isModPIrreducible_iff K W p).mp hirr H.toAddSubgroup
        fun σ P hP ↦ by
          change Multiplicative.toAdd (W.modPGaloisRep K p σ) P ∈ H
          rw [← PaperLib.NumberTheory.modPGaloisRepEnd_apply]
          exact hH σ P hP
      rcases hirr' with hbotH | htopH
      · left; ext x; exact AddSubgroup.ext_iff.mp hbotH x
      · right; ext x; exact AddSubgroup.ext_iff.mp htopH x
    have hdim2 : Module.finrank (ZMod p) (Fin 2 → ZMod p) = 2 := by simp
    obtain ⟨e, he⟩ :=
      PaperLib.RepresentationTheory.nonempty_linearEquiv_of_trace_eq_of_isSimple_finrank_two
        (PaperLib.NumberTheory.torsionPoints_zmod_finrank W) hdim2
        (PaperLib.NumberTheory.modPGaloisRepEnd K W p) ρEnd hMirr htr
    have hcard_eq : Nat.card (W.modPInertiaImage v p) =
        Nat.card ((ρ.comp (WeierstrassCurve.restrictInertiaHom K v)).range) := by
      rw [WeierstrassCurve.modPInertiaImage_def]
      let f₁ := (W.modPGaloisRep K p).comp (WeierstrassCurve.restrictInertiaHom K v)
      let f₂ := ρ.comp (WeierstrassCurve.restrictInertiaHom K v)
      have hker : ∀ τ₁ τ₂, f₁ τ₁ = f₁ τ₂ ↔ f₂ τ₁ = f₂ τ₂ := by
        intro τ₁ τ₂
        constructor
        · intro h12
          apply Units.ext
          apply Matrix.toLin'.injective
          apply LinearMap.ext
          intro x
          have hP : PaperLib.NumberTheory.modPGaloisRepEnd K W p
              (WeierstrassCurve.restrictInertiaHom K v τ₁) (e.symm x) =
              PaperLib.NumberTheory.modPGaloisRepEnd K W p
              (WeierstrassCurve.restrictInertiaHom K v τ₂) (e.symm x) := by
            rw [PaperLib.NumberTheory.modPGaloisRepEnd_apply,
              PaperLib.NumberTheory.modPGaloisRepEnd_apply]
            exact DFunLike.congr_fun (congrArg Multiplicative.toAdd h12) (e.symm x)
          have he1 := he (WeierstrassCurve.restrictInertiaHom K v τ₁) (e.symm x)
          have he2 := he (WeierstrassCurve.restrictInertiaHom K v τ₂) (e.symm x)
          rw [e.apply_symm_apply] at he1 he2
          exact he1.symm.trans ((congrArg e hP).trans he2)
        · intro h12
          apply Multiplicative.toAdd.injective
          apply DFunLike.ext
          intro P
          apply e.injective
          have he1 := he (WeierstrassCurve.restrictInertiaHom K v τ₁) P
          have he2 := he (WeierstrassCurve.restrictInertiaHom K v τ₂) P
          simp only [f₁, MonoidHom.comp_apply, ← PaperLib.NumberTheory.modPGaloisRepEnd_apply,
            he1, he2]
          exact congrArg (fun g : GL (Fin 2) (ZMod p) ↦
            Matrix.toLin' (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (e P)) h12
      refine Nat.card_congr ?_
      exact
        { toFun := fun y ↦ ⟨f₂ y.property.choose, ⟨y.property.choose, rfl⟩⟩
          invFun := fun z ↦ ⟨f₁ z.property.choose, ⟨z.property.choose, rfl⟩⟩
          left_inv := fun y ↦ Subtype.ext (by
            have h1 : f₂ (⟨f₂ y.property.choose, ⟨y.property.choose, rfl⟩⟩ :
                f₂.range).property.choose =
                f₂ y.property.choose :=
              (⟨f₂ y.property.choose, ⟨y.property.choose, rfl⟩⟩ : f₂.range).property.choose_spec
            exact ((hker _ _).mpr h1).trans y.property.choose_spec)
          right_inv := fun z ↦ Subtype.ext (by
            have h1 : f₁ (⟨f₁ z.property.choose, ⟨z.property.choose, rfl⟩⟩ :
                f₁.range).property.choose =
                f₁ z.property.choose :=
              (⟨f₁ z.property.choose, ⟨z.property.choose, rfl⟩⟩ : f₁.range).property.choose_spec
            exact ((hker _ _).mp h1).trans z.property.choose_spec) }
    obtain ⟨m, hm⟩ := hinert_ρ v hvp
    have hdvd' : p ∣ (Ideal.absNorm v.asIdeal - 1) * Ideal.absNorm v.asIdeal ^ m :=
      (hcard_eq ▸ hdvd).trans hm
    rcases hp.dvd_mul.mp hdvd' with h1 | h2
    · exact hsub h1
    · exact hvp (natCast_mem_of_prime_dvd_absNorm hp (hp.dvd_of_dvd_pow h2))

end WeierstrassCurve

/-! ### 3. Standard-Axiom Brauer–Nesbitt Theorem and `@[megatheorem_corollary]` Theorems -/

namespace WeierstrassCurve

/-- **Brauer–Nesbitt mod-$p$ torsion isomorphism**: if $W$ is residually modular at $p$ with
irreducible mod-$p$ representation attached to a rational newform `f`, and $W'$ is an elliptic
curve over $K$ matching `f` everywhere away from the level $n$, then $W[p] \cong W'[p]$ as
$\mathrm{Gal}(\overline{K}/K)$-modules. -/
theorem areModPTorsionIso_of_isResidualModular_of_matching
    {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [DecidableEq (AlgebraicClosure K)]
    {n : Ideal (𝓞 K)} (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    {p : ℕ} (hp : p.Prime)
    {f : HilbertModular.Newform K n} (_hbot : f.coeffField = ⊥)
    {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hres : HilbertModular.IsResidualModular K W p f ω)
    (hirr : W.IsModPIrreducible K p)
    (_hcond : W'.algorithmicConductor (𝓞 K) = n)
    (hmatch : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ n →
      ((W'.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) ∧
        ((((W'.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : f.coeffField) =
          (f.heckeEigenvalue v : f.coeffField))) :
    WeierstrassCurve.AreModPTorsionIso K p W W' := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    (Ideal.finite_factors f.level_ne_bot).toFinset ∪
      (Ideal.finite_factors (W.algorithmicConductor_ne_bot (𝓞 K))).toFinset
  refine PaperLib.NumberTheory.areModPTorsionIso_of_isModPIrreducible_of_frobeniusTrace_modEq
    W W' S hirr fun v hvS hvp ↦ ?_
  have hvn : ¬ v.asIdeal ∣ n := fun h ↦
    hvS (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h))
  have hvW : ¬ v.asIdeal ∣ W.algorithmicConductor (𝓞 K) := fun h ↦
    hvS (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
  have hgoodW : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal) := by
    simpa [WeierstrassCurve.dvd_algorithmicConductor_iff] using hvW
  obtain ⟨hgoodW', hmatch_v⟩ := hmatch v hvn
  refine ⟨hgoodW, hgoodW', ?_⟩
  let aW : ℤ := ((W.minimal (Localization.AtPrime v.asIdeal)).reduction
    (Localization.AtPrime v.asIdeal)).frobeniusTrace
  let aW' : ℤ := ((W'.minimal (Localization.AtPrime v.asIdeal)).reduction
    (Localization.AtPrime v.asIdeal)).frobeniusTrace
  change (aW : ZMod p) = (aW' : ZMod p)
  by_cases heq : aW' = aW
  · rw [heq]
  · have heig : f.heckeEigenvalue v = (aW' : 𝓞 f.coeffField) :=
      NumberField.RingOfIntegers.coe_injective (by
        change ((f.heckeEigenvalue v : 𝓞 f.coeffField) : f.coeffField) =
          ((aW' : ℤ) : f.coeffField)
        exact hmatch_v.symm)
    have hne : f.heckeEigenvalue v ≠ (aW : 𝓞 f.coeffField) := by
      rw [heig]
      exact fun h ↦ heq (by exact_mod_cast h)
    obtain ⟨hdvd, _⟩ := hres.dvd_norm_sub_of_good hvn hvp hgoodW hne
    rw [heig, ← Int.cast_sub] at hdvd
    have hnorm : Algebra.norm ℤ ((aW' - aW : ℤ) : 𝓞 f.coeffField) =
        (aW' - aW) ^ Module.finrank ℤ (𝓞 f.coeffField) := by
      simpa only [eq_intCast] using
        Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 f.coeffField) (aW' - aW)
    rw [hnorm, Int.natAbs_pow] at hdvd
    have hdvd_diff : p ∣ (aW' - aW).natAbs := hp.dvd_of_dvd_pow hdvd
    have hmod : ((aW' - aW : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (aW' - aW) p).mpr (Int.natCast_dvd.mpr hdvd_diff)
    rw [Int.cast_sub, sub_eq_zero] at hmod
    exact hmod.symm

end WeierstrassCurve

namespace HilbertModular

/-- **Eichler–Shimura conjecture in odd degree**: over any totally real number field $K$ of odd
degree $[K : \mathbb{Q}]$, every rational weight-two Hilbert newform admits a matching elliptic
curve. -/
@[megatheorem_corollary]
theorem eichlerShimuraConjecture_of_odd_finrank
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (hodd : Odd (Module.finrank ℚ K)) :
    EichlerShimuraConjecture K :=
  fun _ f hbot ↦ f.darmon_eichler_shimura hbot (Or.inl hodd)

end HilbertModular

namespace WeierstrassCurve

private lemma odd_natCard_of_two_ne_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) : Odd (Nat.card F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hord : orderOf (-1 : Fˣ) = 2 := orderOf_eq_prime (by simp) fun h ↦ h2 (by
    have hv : (-1 : F) = 1 := by simpa using congrArg Units.val h
    linear_combination -hv)
  obtain ⟨k, hk⟩ := hord ▸ orderOf_dvd_natCard (-1 : Fˣ)
  have hpos : 0 < Nat.card F := Nat.card_pos
  have h1 : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  exact ⟨k, by omega⟩

private lemma finite_residueField_atPrime {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) :=
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (Localization.AtPrime v.asIdeal)).toEquiv

private lemma isUnit_of_notMem_atPrime {K : Type u} [Field K]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {x : 𝓞 K} (hx : x ∉ v.asIdeal) :
    IsUnit (algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal) x) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  exact fun h ↦ hx ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.asIdeal x).mp h)

private lemma isUnit_two_atPrime {K : Type u} [Field K]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    IsUnit (2 : Localization.AtPrime v.asIdeal) := by
  simpa only [map_ofNat] using isUnit_of_notMem_atPrime hv2

private lemma localRingHom_comp_algebraMap {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (w : Ideal (𝓞 L)) [w.IsPrime] (hv : v.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w) :
    (algebraMap (Localization.AtPrime w) L).comp
        (Localization.localRingHom v.asIdeal w (algebraMap (𝓞 K) (𝓞 L)) hv) =
      (algebraMap K L).comp (algebraMap (Localization.AtPrime v.asIdeal) K) := by
  refine IsLocalization.ringHom_ext v.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
  simp only [RingHom.comp_apply, Localization.localRingHom_to_map,
    ← IsScalarTower.algebraMap_apply (𝓞 L) (Localization.AtPrime w) L,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (Localization.AtPrime v.asIdeal) K]
  exact IsScalarTower.algebraMap_apply (𝓞 K) K L a

private lemma prime_dvd_absNorm_of_mem {K : Type u} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hmem : (p : 𝓞 K) ∈ v.asIdeal) :
    p ∣ Ideal.absNorm v.asIdeal := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast p]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  obtain ⟨q, hqp, hqd⟩ :=
    Nat.exists_prime_and_dvd ((Ideal.absNorm_eq_one_iff.not).mpr v.isPrime.ne_top)
  exact ((hp.dvd_iff_eq hqp.ne_one).mp (hqp.dvd_of_dvd_pow (hqd.trans hdvd))) ▸ hqd

private lemma notMem_of_absNorm_lt {K : Type u} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hlt : Ideal.absNorm v.asIdeal < p) : (p : 𝓞 K) ∉ v.asIdeal := fun hpv ↦
  not_le.mpr hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))
    (prime_dvd_absNorm_of_mem hp hpv))

private lemma notMem_set_of_absNorm_lt {K : Type u} [Field K] [NumberField K]
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} {p : ℕ} (hp : p.Prime)
    (hS : S.sup (fun v ↦ Ideal.absNorm v.asIdeal) < p)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hpv : (p : 𝓞 K) ∈ v.asIdeal) : v ∉ S :=
  fun hvS ↦ by
    have hle : Ideal.absNorm v.asIdeal ≤ S.sup (fun v ↦ Ideal.absNorm v.asIdeal) :=
      Finset.le_sup (f := fun v ↦ Ideal.absNorm v.asIdeal) hvS
    exact notMem_of_absNorm_lt hp (lt_of_le_of_lt hle hS) hpv

private lemma exists_mapOfAlgebra_comm {K L : Type u} [Field K] [Field L] [Algebra K L]
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    ∃ r : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K,
      ∀ (τ : Field.absoluteGaloisGroup L) (σK : Gal(AlgebraicClosure K/K))
        (τL : Gal(AlgebraicClosure L/L)), (r τ).toAlgHom = σK.toAlgHom →
          τ.toAlgHom = τL.toAlgHom → ∀ x, ι (σK.toAlgHom x) = τL.toAlgHom (ι x) := by
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := ι.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  refine ⟨(Field.absoluteGaloisGroup.mapOfAlgebra K L).toMonoidHom, fun τ σK τL hσ hτ x ↦ ?_⟩
  rw [congrArg (· x) hσ.symm, congrArg (· (ι x)) hτ.symm]
  exact ((τ : Gal(AlgebraicClosure L/L)).restrictScalarsHom K).restrictNormal_commutes
    (AlgebraicClosure K) x

private lemma natCard_residueField_atPrime {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) =
      Ideal.absNorm v.asIdeal :=
  (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (Localization.AtPrime v.asIdeal)).toEquiv).symm.trans
    (Ideal.absNorm_eq_natCard v.asIdeal).symm

private lemma cast_point_some {F : Type*} [Field F] [DecidableEq F] {V₁ V₂ : WeierstrassCurve F}
    (hV : V₁ = V₂) {x y : F} (h₁ : V₁.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hV
      (Affine.Point.some x y h₁) = Affine.Point.some x y (hV ▸ h₁) := by subst hV; rfl

private lemma natCard_torsionPoints_prime {F : Type*} [Field F] [CharZero F]
    [DecidableEq (AlgebraicClosure F)] (V : WeierstrassCurve F) [V.IsElliptic]
    {p : ℕ} (hp : p ≠ 0) : Nat.card (V.torsionPoints F p) = p ^ 2 := by
  convert (V⁄(AlgebraicClosure F)).natCard_torsionBy (n := (p : ℤ)) (by exact_mod_cast hp)
  exact (Int.natAbs_natCast p).symm

private lemma finite_torsionPoints_prime {F : Type*} [Field F] [CharZero F]
    [DecidableEq (AlgebraicClosure F)] (V : WeierstrassCurve F) [V.IsElliptic] {p : ℕ}
    (hp : p ≠ 0) : Finite (V.torsionPoints F p) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_torsionPoints_prime V hp]; exact pow_ne_zero 2 hp)

/-- **Uniform mod-$p$ irreducibility for curves semistable away from `S`**: over any totally real
number field $K$ and finite set of primes $S$, there is a bound $C$ such that for every prime
$p > C$ and every elliptic curve $W/K$ semistable outside $S$, the mod-$p$ Galois
representation of $W$ is irreducible. -/
@[megatheorem_corollary]
theorem exists_bound_isModPIrreducible_of_semistable_away_from
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [DecidableEq (AlgebraicClosure K)] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ C : ℕ, ∀ (p : ℕ), p.Prime → C < p → ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      (∀ v ∉ S, W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) →
      W.IsModPIrreducible K p := by
  classical
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  have hnc : IsNormalClosure ℚ K L :=
    (Algebra.IsAlgebraic.of_finite ℚ K).isNormalClosure_normalClosure fun _ ↦ IsAlgClosed.splits _
  have : Normal ℚ L := hnc.normal
  have : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, this⟩; have : NumberField L := ⟨⟩
  have : NumberField.IsTotallyReal L := by
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    let maxR : IntermediateField ℚ (AlgebraicClosure K) :=
      { NumberField.maximalRealSubfield (AlgebraicClosure K) with
        algebraMap_mem' := fun _ ↦ NumberField.IsTotallyReal.le_maximalRealSubfield
          (⊥ : Subfield (AlgebraicClosure K)) (by simp) }
    have hle : L ≤ maxR := normalClosure_le_iff.mpr fun f ↦
      have : NumberField.IsTotallyReal f.fieldRange :=
        NumberField.IsTotallyReal.ofRingEquiv (AlgEquiv.ofInjectiveField f).toRingEquiv
      NumberField.IsTotallyReal.le_maximalRealSubfield f.fieldRange.toSubfield
    have : NumberField.IsTotallyReal L.toSubfield :=
      NumberField.isTotallyReal_iff_le_maximalRealSubfield.mpr hle
    exact NumberField.IsTotallyReal.ofRingEquiv (F := L.toSubfield) (RingEquiv.refl L)
  obtain ⟨C_L, hC_L⟩ := freitas_siksek_isModPIrreducible_of_isGalois L
  refine ⟨max C_L (S.sup fun v ↦ Ideal.absNorm v.asIdeal), fun p hp hCp W _ hsemi ↦ ?_⟩
  have hirrL : (W⁄L).IsModPIrreducible L p := by
    refine hC_L p hp (lt_of_le_of_lt (le_max_left _ _) hCp) (W⁄L) fun w hpw ↦ ?_
    obtain ⟨v, hv⟩ : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.asIdeal = w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) :=
      ⟨⟨_, w.isPrime.comap _, Ideal.IsIntegral.under_ne_bot (𝓞 K) w.ne_bot⟩, rfl⟩
    have hvS : v ∉ S := notMem_set_of_absNorm_lt hp
      (lt_of_le_of_lt (le_max_right _ _) hCp) (by simpa [hv, Ideal.mem_comap] using hpw)
    let R := Localization.AtPrime v.asIdeal; let Sw := Localization.AtPrime w.asIdeal
    let _ : Algebra R Sw :=
      (Localization.localRingHom v.asIdeal w.asIdeal (algebraMap (𝓞 K) (𝓞 L)) hv).toAlgebra
    have hRS := localRingHom_comp_algebraMap v w.asIdeal hv
    have hno_add : ¬ (W.minimal R).HasAdditiveReduction R := by
      rw [← W.two_le_algorithmicOggExponent_iff (R := R)]
      have hle : W.algorithmicOggExponent R ≤ 1 := hsemi v hvS; omega
    by_contra hlt; push Not at hlt
    exact not_hasAdditiveReduction_minimal_baseChange R Sw hRS hno_add
      (((W⁄L).two_le_algorithmicOggExponent_iff (R := Sw)).mp hlt)
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  have _ : IsScalarTower K K L := ⟨fun a b x ↦ by
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_mul, mul_assoc]⟩
  have hbase_eq : W⁄(AlgebraicClosure L) = (W⁄L)⁄(AlgebraicClosure L) := by
    ext <;> simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      ← IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
  let castPt : (W⁄(AlgebraicClosure L)).toAffine.Point ≃+
      ((W⁄L)⁄(AlgebraicClosure L)).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure L) ↦ V.toAffine.Point) hbase_eq
  let ptMap := castPt.toAddMonoidHom.comp (Affine.Point.map ι)
  let torMap : W.torsionPoints K p →+ (W⁄L).torsionPoints L p :=
    { toFun := fun P ↦ ⟨ptMap P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero ptMap)
      map_add' := fun P Q ↦ Subtype.ext (map_add ptMap P.val Q.val) }
  have hcard1 : Nat.card (W.torsionPoints K p) = p ^ 2 := natCard_torsionPoints_prime W hp.ne_zero
  have hcard2 : Nat.card ((W⁄L).torsionPoints L p) = p ^ 2 :=
    natCard_torsionPoints_prime (W⁄L) hp.ne_zero
  have : Finite (W.torsionPoints K p) := finite_torsionPoints_prime W hp.ne_zero
  have : Finite ((W⁄L).torsionPoints L p) := finite_torsionPoints_prime (W⁄L) hp.ne_zero
  let e : W.torsionPoints K p ≃+ (W⁄L).torsionPoints L p :=
    AddEquiv.ofBijective torMap (Function.Injective.bijective_of_nat_card_le (fun P Q hPQ ↦
      Subtype.ext (Affine.Point.map_injective ι (castPt.injective (congrArg Subtype.val hPQ))))
      (by rw [hcard1, hcard2]))
  obtain ⟨resGal, hcomm⟩ := exists_mapOfAlgebra_comm ι
  have he_comm : ∀ τ : Field.absoluteGaloisGroup L, ∀ P : W.torsionPoints K p,
      e (Multiplicative.toAdd (W.modPGaloisRep K p (resGal τ)) P) =
        Multiplicative.toAdd ((W⁄L).modPGaloisRep L p τ) (e P) := fun τ P ↦ by
    apply Subtype.ext
    obtain ⟨σK, hσK⟩ : ∃ σK : Gal(AlgebraicClosure K/K), (resGal τ).toAlgHom = σK.toAlgHom :=
      ⟨resGal τ, rfl⟩
    obtain ⟨τL, hτL⟩ : ∃ τL : Gal(AlgebraicClosure L/L), τ.toAlgHom = τL.toAlgHom := ⟨τ, rfl⟩
    have hlhs : ((e (Multiplicative.toAdd (W.modPGaloisRep K p (resGal τ)) P) :
        (W⁄L).torsionPoints L p) : ((W⁄L)⁄(AlgebraicClosure L)).toAffine.Point) =
        ptMap (Affine.Point.map σK.toAlgHom P.val) :=
      (congrArg ptMap (coe_modPGaloisRep_apply K W p (resGal τ) P)).trans (by rw [hσK])
    have hrhs : ((Multiplicative.toAdd ((W⁄L).modPGaloisRep L p τ) (e P) :
        (W⁄L).torsionPoints L p) : ((W⁄L)⁄(AlgebraicClosure L)).toAffine.Point) =
        Affine.Point.map τL.toAlgHom (ptMap P.val) :=
      (coe_modPGaloisRep_apply L (W⁄L) p τ (e P)).trans (by rw [hτL]; rfl)
    have hcomm' := hcomm τ σK τL hσK hτL
    rw [hlhs, hrhs]; generalize P.val = Q; cases Q with
    | zero =>
      change ptMap (Affine.Point.map σK.toAlgHom 0) = Affine.Point.map τL.toAlgHom (ptMap 0)
      simp only [map_zero]
    | some x y hns =>
      dsimp only [ptMap, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [Affine.Point.map_some, Affine.Point.map_some, Affine.Point.map_some,
        cast_point_some hbase_eq, cast_point_some hbase_eq, Affine.Point.map_some]
      simp only [hcomm']
  rw [isModPIrreducible_iff] at hirrL ⊢; intro H hH
  have hH_L : ∀ τ : Field.absoluteGaloisGroup L, ∀ Q ∈ H.map e.toAddMonoidHom,
      Multiplicative.toAdd ((W⁄L).modPGaloisRep L p τ) Q ∈ H.map e.toAddMonoidHom := by
    rintro τ _ ⟨P, hP, rfl⟩; change Multiplicative.toAdd ((W⁄L).modPGaloisRep L p τ) (e P) ∈ _
    rw [← he_comm τ P]; exact ⟨_, hH (resGal τ) P hP, rfl⟩
  rcases hirrL (H.map e.toAddMonoidHom) hH_L with hbot | htop
  · left; ext P; simpa [AddSubgroup.mem_map] using congrArg (e P ∈ ·) hbot
  · right; ext P; simpa [AddSubgroup.mem_map] using congrArg (e P ∈ ·) htop

private noncomputable def levelSupBound {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hfin : ∀ m, Finite (HilbertModular.Newform K m))
    (Levels : Finset (Ideal (𝓞 K)))
    (boundOf : ∀ m : Ideal (𝓞 K), HilbertModular.Newform K m → ℕ) : ℕ :=
  let _ := Classical.propDecidable
  Levels.sup fun m ↦
    have : Finite (HilbertModular.Newform K m) := hfin m
    Set.finite_univ.toFinset.sup (boundOf m)

private lemma le_levelSupBound {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hfin : ∀ m, Finite (HilbertModular.Newform K m))
    {Levels : Finset (Ideal (𝓞 K))}
    {boundOf : ∀ m : Ideal (𝓞 K), HilbertModular.Newform K m → ℕ} {m : Ideal (𝓞 K)}
    (hm : m ∈ Levels) (f : HilbertModular.Newform K m) :
    boundOf m f ≤ levelSupBound hfin Levels boundOf := by
  classical
  refine le_trans ?_ (Finset.le_sup (f := fun m ↦ _) hm)
  exact Finset.le_sup (f := boundOf m) ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ f))

private lemma frobeniusTrace_sq_le_four_mul_absNorm {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal)) :
    (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
      (Localization.AtPrime v.asIdeal)).frobeniusTrace) ^ 2 ≤
      4 * (Ideal.absNorm v.asIdeal : ℤ) := by
  let R := Localization.AtPrime v.asIdeal
  have : ((W.minimal R).reduction R).IsElliptic :=
    (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  have : Finite (IsLocalRing.ResidueField R) := finite_residueField_atPrime v
  exact (natCard_residueField_atPrime v) ▸
    ((W.minimal R).reduction R).frobeniusTrace_sq_le_four_mul_card

private lemma not_coeffField_ne_bot_of_residualModular {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {m : Ideal (𝓞 K)} {W : WeierstrassCurve K} [W.IsElliptic]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hsemi_v : W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    {p : ℕ} (hp : p.Prime) {f : HilbertModular.Newform K m} (hvn : ¬ v.asIdeal ∣ m)
    (hvnot : ∀ a : ℤ, (f.heckeEigenvalue v : f.coeffField) ≠ a)
    {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hres : HilbertModular.IsResidualModular K W p f ω)
    (hp_gt : max (Ideal.absNorm v.asIdeal)
      (max (Algebra.norm ℤ (f.heckeEigenvalue v ^ 2 -
          ((Ideal.absNorm v.asIdeal : ℤ) + 1 : 𝓞 f.coeffField) ^ 2)).natAbs
        ((Finset.Icc (-(2 * (Ideal.absNorm v.asIdeal : ℤ)))
          (2 * (Ideal.absNorm v.asIdeal : ℤ))).sup fun a : ℤ ↦
            (Algebra.norm ℤ (f.heckeEigenvalue v - (a : 𝓞 f.coeffField))).natAbs)) < p) :
    False := by
  have hvp : (p : 𝓞 K) ∉ v.asIdeal :=
    notMem_of_absNorm_lt hp (lt_of_le_of_lt (le_max_left _ _) hp_gt)
  let R := Localization.AtPrime v.asIdeal
  have hnot {x : 𝓞 f.coeffField} (z : ℤ) (hz : (x : f.coeffField) = z) :
      f.heckeEigenvalue v ≠ x :=
    fun h ↦ hvnot z (by simpa [hz] using congrArg (algebraMap (𝓞 f.coeffField) f.coeffField) h)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsemi_v with h0 | h1
  · have hgood : (W.minimal R).HasGoodReduction R :=
      (W.algorithmicOggExponent_eq_zero_iff (R := R)).mp h0
    let a := ((W.minimal R).reduction R).frobeniusTrace
    obtain ⟨hdvd, hnz⟩ := hres.dvd_norm_sub_of_good hvn hvp hgood (hnot a rfl)
    change p ∣ (Algebra.norm ℤ (f.heckeEigenvalue v - (a : 𝓞 f.coeffField))).natAbs at hdvd
    change Algebra.norm ℤ (f.heckeEigenvalue v - (a : 𝓞 f.coeffField)) ≠ 0 at hnz
    have ha_sq : a ^ 2 ≤ 4 * (Ideal.absNorm v.asIdeal : ℤ) :=
      frobeniusTrace_sq_le_four_mul_absNorm W hgood
    have ha_mem : a ∈ Finset.Icc (-(2 * (Ideal.absNorm v.asIdeal : ℤ)))
        (2 * (Ideal.absNorm v.asIdeal : ℤ)) := Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    have hle_sup := Finset.le_sup (f := fun b : ℤ ↦
      (Algebra.norm ℤ (f.heckeEigenvalue v - (b : 𝓞 f.coeffField))).natAbs) ha_mem
    have hle_p := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdvd
    have hsup_lt := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hp_gt; omega
  · have hmult : (W.minimal R).HasMultiplicativeReduction R :=
      (W.algorithmicOggExponent_eq_one_iff (R := R)).mp h1
    obtain ⟨hdvd, hnz⟩ := hres.dvd_norm_sq_sub_of_multiplicative hvn hvp hmult
      (hnot ((Ideal.absNorm v.asIdeal : ℤ) + 1) (by push_cast; rfl))
      (hnot (-((Ideal.absNorm v.asIdeal : ℤ) + 1)) (by push_cast; rfl))
    have hle_p := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdvd
    have hmult_lt := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp_gt; omega

/-- **Bounded level lowering with rational coefficient field**: over any totally real number
field $K$, finite prime set $S$, and finite set of levels `Levels`, there is a constant $V$ such
that for every prime $p > V$ and every Hilbert modular elliptic curve $W/K$ semistable outside $S$
whose lowered level lies in `Levels`, the mod-$p$ representation of $W$ is irreducible and
residually modular attached to a rational newform (`f.coeffField = ⊥`). -/
@[megatheorem_corollary]
theorem exists_bound_levelLowering_coeffField_eq_bot
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [DecidableEq (AlgebraicClosure K)] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (Levels : Finset (Ideal (𝓞 K))) :
    ∃ V : ℕ, ∀ (p : ℕ), p.Prime → V < p → ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      W.IsHilbertModular K →
      (∀ v ∉ S, W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) →
      W.levelLoweringIdeal K p ∈ Levels →
      ∃ (f : HilbertModular.Newform K (W.levelLoweringIdeal K p))
        (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)),
        f.coeffField = ⊥ ∧ (p : 𝓞 f.coeffField) ∈ ω.asIdeal ∧
        HilbertModular.IsResidualModular K W p f ω ∧ W.IsModPIrreducible K p := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_bound_isModPIrreducible_of_semistable_away_from K S
  let boundOf : ∀ m : Ideal (𝓞 K), HilbertModular.Newform K m → ℕ := fun m f ↦
    if h : f.coeffField = ⊥ then 0 else
      let v := (f.exists_prime_heckeEigenvalue_notMem_range_int h S).choose
      let q := Ideal.absNorm v.asIdeal
      max q (max (Algebra.norm ℤ (f.heckeEigenvalue v ^ 2 -
          ((q : ℤ) + 1 : 𝓞 f.coeffField) ^ 2)).natAbs
        ((Finset.Icc (-(2 * (q : ℤ))) (2 * (q : ℤ))).sup fun a : ℤ ↦
          (Algebra.norm ℤ (f.heckeEigenvalue v - (a : 𝓞 f.coeffField))).natAbs))
  let hfin : ∀ m, Finite (HilbertModular.Newform K m) :=
    HilbertModular.finite_newform_of_isTotallyReal K
  let V := max (max C₀ 4) (max (max (NumberField.discr K).natAbs
    (S.sup fun v ↦ Ideal.absNorm v.asIdeal)) (levelSupBound hfin Levels boundOf))
  refine ⟨V, fun p hp hVp W _ hmod hsemi hlev ↦ ?_⟩
  have hdiscr_p : (NumberField.discr K).natAbs < p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hVp
  have hunram : ¬ p ∣ (NumberField.discr K).natAbs := fun hdvd ↦
    absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hdvd)
      (not_le.mpr hdiscr_p)
  have hirr := hC₀ p hp (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hVp) W hsemi
  have h4p : 4 < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hVp
  have hSp : (S.sup fun v ↦ Ideal.absNorm v.asIdeal) < p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) hVp
  obtain ⟨f, ω, hpω, hres⟩ := W.hilbert_level_lowering hmod hp (by omega) hunram
    (fun v hpv ↦ hsemi v (notMem_set_of_absNorm_lt hp hSp hpv)) hirr
  by_cases hbot : f.coeffField = ⊥
  · exact ⟨f, ω, hbot, hpω, hres, hirr⟩
  · exfalso
    have hlt_p := lt_of_le_of_lt (le_levelSupBound hfin hlev f)
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hVp)
    dsimp only [boundOf] at hlt_p; split_ifs at hlt_p
    obtain ⟨hvn, hvS, hvnot⟩ :=
      (f.exists_prime_heckeEigenvalue_notMem_range_int hbot S).choose_spec
    exact not_coeffField_ne_bot_of_residualModular (hsemi _ hvS) hp hvn hvnot hres hlt_p

private lemma prime_dvd_natAbs_norm_intCast {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) {z : ℤ} (hdvd : p ∣ (Algebra.norm ℤ (z : 𝓞 F)).natAbs) : p ∣ z.natAbs := by
  have hnorm : Algebra.norm ℤ (z : 𝓞 F) = z ^ Module.finrank ℤ (𝓞 F) := by
    simpa only [eq_intCast] using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) z
  rw [hnorm, Int.natAbs_pow] at hdvd; exact hp.dvd_of_dvd_pow hdvd

private lemma odd_frobeniusTrace_contra_twoTorsion {K : Type u} [Field K] [DecidableEq K]
    [NumberField K] [NumberField.IsTotallyReal K] {m : Ideal (𝓞 K)} {W : WeierstrassCurve K}
    [W.IsElliptic] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hsemi_v : W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1)
    (hW2 : ∃ P : W.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0) {p : ℕ} (hp : p.Prime)
    {f : HilbertModular.Newform K m} {ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)}
    (hres : HilbertModular.IsResidualModular K W p f ω) (hvm : ¬ v.asIdeal ∣ m)
    (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {af : ℤ} (haf_odd : Odd af)
    (heig : f.heckeEigenvalue v = (af : 𝓞 f.coeffField))
    (hspec : max (Ideal.absNorm v.asIdeal) (max (af.natAbs + 2 * Ideal.absNorm v.asIdeal)
      (af.natAbs ^ 2 + (Ideal.absNorm v.asIdeal + 1) ^ 2)) < p) : False := by
  let qf := Ideal.absNorm v.asIdeal
  have hvfp : (p : 𝓞 K) ∉ v.asIdeal :=
    notMem_of_absNorm_lt hp (lt_of_le_of_lt (le_max_left _ _) hspec)
  let R := Localization.AtPrime v.asIdeal
  have : Finite (IsLocalRing.ResidueField R) := finite_residueField_atPrime v
  have hne_even {z : ℤ} (hz : Even z) : af ≠ z :=
    fun h ↦ (Int.not_even_iff_odd.mpr haf_odd) (h ▸ hz)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsemi_v with h0 | h1
  · have hgoodW : (W.minimal R).HasGoodReduction R :=
      (W.algorithmicOggExponent_eq_zero_iff (R := R)).mp h0
    let bW := ((W.minimal R).reduction R).frobeniusTrace
    have hne_int := hne_even (W.even_frobeniusTrace_of_exists_twoTorsion hW2 hv2 hgoodW)
    obtain ⟨hdvd, _⟩ := hres.dvd_norm_sub_of_good hvm hvfp hgoodW
      (by rw [heig]; exact fun h ↦ hne_int (by exact_mod_cast h))
    rw [heig, ← Int.cast_sub] at hdvd
    have hbW_sq : bW ^ 2 ≤ 4 * (qf : ℤ) := frobeniusTrace_sq_le_four_mul_absNorm W hgoodW
    have hqf_pos : 1 ≤ qf := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
    have hbW_bound : bW.natAbs ≤ 2 * qf := by
      have h1 : bW.natAbs ^ 2 ≤ (2 * qf) ^ 2 := Int.ofNat_le.mp (by
        push_cast; rw [sq_abs]; have : 4 * (qf : ℤ) ≤ 4 * (qf : ℤ) ^ 2 := by nlinarith
        nlinarith)
      nlinarith
    have hle_p : p ≤ af.natAbs + 2 * qf :=
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne_int))
        (prime_dvd_natAbs_norm_intCast hp hdvd)).trans
        ((Int.natAbs_sub_le af bW).trans (Nat.add_le_add_left hbW_bound _))
    exact absurd hle_p (not_le_of_gt
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hspec))
  · have hmultW : (W.minimal R).HasMultiplicativeReduction R :=
      (W.algorithmicOggExponent_eq_one_iff (R := R)).mp h1
    have hqp1_even : Even ((qf : ℤ) + 1) := by
      obtain ⟨k, hk⟩ := (natCard_residueField_atPrime v) ▸
        odd_natCard_of_two_ne_zero ((isUnit_two_atPrime hv2).map (IsLocalRing.residue R)).ne_zero
      exact ⟨k + 1, by omega⟩
    have hne_pos := hne_even hqp1_even; have hne_neg := hne_even hqp1_even.neg
    obtain ⟨hdvd, _⟩ := hres.dvd_norm_sq_sub_of_multiplicative hvm hvfp hmultW
      (by rw [heig]; exact fun h ↦ hne_pos (by exact_mod_cast h))
      (by rw [heig]; exact fun h ↦ hne_neg (by exact_mod_cast h))
    rw [heig, show (af : 𝓞 f.coeffField) ^ 2 - ((qf : ℤ) + 1 : 𝓞 f.coeffField) ^ 2 =
      ((af ^ 2 - ((qf : ℤ) + 1) ^ 2 : ℤ) : 𝓞 f.coeffField) by push_cast; ring] at hdvd
    have hnz_int : (af ^ 2 - ((qf : ℤ) + 1) ^ 2).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero, sub_ne_zero]; intro hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> [exact hne_pos h; exact hne_neg h]
    have htri := Int.natAbs_sub_le (af ^ 2) (((qf : ℤ) + 1) ^ 2)
    have hsq_nat : (((qf : ℤ) + 1) ^ 2).natAbs = (qf + 1) ^ 2 := by
      rw [show ((qf : ℤ) + 1) ^ 2 = (((qf + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
    rw [Int.natAbs_pow, hsq_nat] at htri
    have hle_p := (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz_int)
      (prime_dvd_natAbs_norm_intCast hp hdvd)).trans htri
    have hlt_b : af.natAbs ^ 2 + (qf + 1) ^ 2 < p :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hspec
    omega

/-- **Uniform elimination of matching curves lacking $2$-torsion**: over any totally real number
field $K$, finite prime set $S$, and finite set of levels `Levels`, there is a constant $V$ such
that for every prime $p > V$, every curve $W/K$ semistable outside $S$ with a $K$-rational
$2$-torsion point and irreducible mod-$p$ representation that is residually modular attached to a
rational newform `f` of level $m \in \mathrm{Levels}$ admitting a matching curve `W'`, `W'` can be
chosen to also have a $K$-rational $2$-torsion point and have mod-$p$ Galois representation
isomorphic to $W[p]$. -/
@[megatheorem_corollary]
theorem exists_bound_matchingCurve_with_twoTorsion
    (K : Type u) [Field K] [DecidableEq K] [NumberField K] [NumberField.IsTotallyReal K]
    [DecidableEq (AlgebraicClosure K)] (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (Levels : Finset (Ideal (𝓞 K))) :
    ∃ V : ℕ, ∀ (p : ℕ), p.Prime → V < p → ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      (∀ v ∉ S, W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) →
      (∃ P : W.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0) → W.IsModPIrreducible K p →
      ∀ (m : Ideal (𝓞 K)), m ∈ Levels → ∀ (f : HilbertModular.Newform K m)
        (ω : IsDedekindDomain.HeightOneSpectrum (𝓞 f.coeffField)), f.coeffField = ⊥ →
        (p : 𝓞 f.coeffField) ∈ ω.asIdeal → HilbertModular.IsResidualModular K W p f ω →
        f.HasMatchingEllipticCurve → ∃ (W' : WeierstrassCurve K) (_ : W'.IsElliptic),
          W'.algorithmicConductor (𝓞 K) = m ∧ AreModPTorsionIso K p W W' ∧
          ∃ P : W'.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0 := by
  classical
  let boundOf : ∀ m : Ideal (𝓞 K), HilbertModular.Newform K m → ℕ := fun m f ↦
    if h : f.HasMatchingEllipticCurve then
      let Wf := h.choose; let _ := h.choose_spec.choose
      if h2 : ∃ P : Wf.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0 then 0 else
        let vf := (Wf.exists_odd_frobeniusTrace_of_not_exists_twoTorsion h2
          (S ∪ (Ideal.finite_factors f.level_ne_bot).toFinset)).choose
        let qf := Ideal.absNorm vf.asIdeal
        let af := ((Wf.minimal (Localization.AtPrime vf.asIdeal)).reduction
          (Localization.AtPrime vf.asIdeal)).frobeniusTrace
        max qf (max (af.natAbs + 2 * qf) (af.natAbs ^ 2 + (qf + 1) ^ 2))
    else 0
  let hfin : ∀ m, Finite (HilbertModular.Newform K m) :=
    HilbertModular.finite_newform_of_isTotallyReal K
  refine ⟨levelSupBound hfin Levels boundOf,
    fun p hp hVp W _ hsemi hW2 hirr m hm f ω hbot _ hres hf ↦ ?_⟩
  let Wf := hf.choose; have hWf_ell : Wf.IsElliptic := hf.choose_spec.choose
  obtain ⟨hcond, hmatch⟩ := hf.choose_spec.choose_spec
  by_cases h2 : ∃ P : Wf.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0
  · exact ⟨Wf, hWf_ell, hcond,
      areModPTorsionIso_of_isResidualModular_of_matching W Wf hp hbot hres hirr hcond hmatch, h2⟩
  · exfalso
    have hlt_p := lt_of_le_of_lt (le_levelSupBound hfin hm f) hVp
    dsimp only [boundOf] at hlt_p; split_ifs at hlt_p
    let Bad := S ∪ (Ideal.finite_factors f.level_ne_bot).toFinset
    set vf := (Wf.exists_odd_frobeniusTrace_of_not_exists_twoTorsion h2 Bad).choose
    obtain ⟨hvfBad, hvf2, _, haf_odd⟩ :=
      (Wf.exists_odd_frobeniusTrace_of_not_exists_twoTorsion h2 Bad).choose_spec
    have hvfS : vf ∉ S := fun hh ↦ hvfBad (Finset.mem_union_left _ hh)
    have hvfm : ¬ vf.asIdeal ∣ m := fun hh ↦
      hvfBad (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hh))
    set af := ((Wf.minimal (Localization.AtPrime vf.asIdeal)).reduction
      (Localization.AtPrime vf.asIdeal)).frobeniusTrace
    have heig : f.heckeEigenvalue vf = (af : 𝓞 f.coeffField) :=
      NumberField.RingOfIntegers.coe_injective (by
        change ((f.heckeEigenvalue vf : 𝓞 f.coeffField) : f.coeffField) =
          ((af : ℤ) : f.coeffField)
        exact (hmatch vf hvfm).2.symm)
    exact odd_frobeniusTrace_contra_twoTorsion (hsemi vf hvfS) hW2 hp hres hvfm hvf2 haf_odd
      heig hlt_p

end WeierstrassCurve
