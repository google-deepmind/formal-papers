module

public import Mathlib.NumberTheory.RamificationInertia.Galois

import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Prime Ideal Factorization, Galois Uniformity, and Tower Splitting

This module develops prime ideal factorization, the fundamental ramification–inertia identity,
Galois uniformity of ramification and inertia in integral closures, and canonical two-step tower
fiber decompositions and degree-sum identities directly on `Ideal` carriers:

1. **Quotient rank and prime ideal factorization**: for any prime ideal `P` of a `D`-algebra `R`
   lying over an ideal `p` of `D`, the inertia degree `P.inertiaDeg D` equals the quotient rank
   `Module.finrank (D ⧸ p) (R ⧸ P)` (including `p = ⊥`). In an integral torsion-free extension
   `D ⊆ R` from a domain `D` of Krull dimension at most `1` into a Dedekind domain `R`, every prime
   ideal `p` of `D` factors as
   `p.map (algebraMap D R) = ∏ᶠ P ∈ p.primesOver R, P ^ P.ramificationIdx D`.
2. **Fundamental ramification–inertia identity in fraction-field extensions**: for a finite module
   extension `R` over a Dedekind domain `D` with fraction fields `K = Frac(D)` and `F = Frac(R)`,
   `∑ᶠ P ∈ p.primesOver R, P.ramificationIdx D * P.inertiaDeg D = Module.finrank K F` for every
   prime ideal `p` of `D` (including `p = ⊥`), with specializations to the integral closure `R` of
   `D` in a finite separable extension `F / K`, unramified primes, and a non-tautology witness at
   `p = ⊥` in `ℤ` showing that `normalizedFactors` multiplicity counts give `0 ≠ [ℚ: ℚ]`.
3. **Galois uniformity**: when `F / K` is finite Galois and `R` is the integral closure of an
   integrally closed domain `D` in `F`, all primes of `R` above `p` share the common ramification
   index `p.ramificationIdxIn R` and inertia degree `p.inertiaDegIn R`; when `D` is a Dedekind
   domain,
   `p.ramificationIdxIn R * p.inertiaDegIn R * (p.primesOver R).ncard = Module.finrank K F`.
4. **Two-step tower fiber equivalence and ramification–inertia identities**: for any scalar tower
   `A → B → C`, `Ideal.primesOverTowerEquiv` identifies `(Σ q: p.primesOver B, q.1.primesOver C)`
   with `p.primesOver C` via contraction to `B`, yielding fiberwise and global `finsum` tower
   identities culminating in
   `∑ᶠ r ∈ p.primesOver C, r.ramificationIdx A * r.inertiaDeg A =
   Module.finrank A B * Module.finrank B C`.

## Main declarations

- `Ideal.inertiaDeg_eq_finrank_quotient`: `P.inertiaDeg D = Module.finrank (D ⧸ p) (R ⧸ P)` for any
  prime ideal `P` lying over `p`.
- `Ideal.map_algebraMap_eq_finprod_pow_of_isPrime`,
  `Ideal.map_algebraMap_eq_finsetProd_pow_of_isPrime`: prime ideal factorization
  `p.map (algebraMap D R) = ∏ᶠ P ∈ p.primesOver R, P ^ P.ramificationIdx D` (and its `Finset` form)
  for all prime ideals `p` (including `⊥`).
- `Ideal.sum_ramification_inertia_eq_finrank_fractionRing`,
  `Ideal.finsum_ramification_inertia_eq_finrank_fractionRing`: fundamental identity
  `∑ P, e(P/p) f(P/p) = [F: K]` in fraction-field extensions over a Dedekind domain.
- `Ideal.primesOver_finite_of_isIntegralClosure`,
  `Ideal.map_algebraMap_eq_finprod_pow_of_isIntegralClosure`,
  `Ideal.map_algebraMap_eq_finsetProd_pow_of_isIntegralClosure`,
  `Ideal.sum_ramification_inertia_of_isIntegralClosure`,
  `Ideal.finsum_ramification_inertia_of_isIntegralClosure`: finiteness of `primesOver`, prime ideal
  factorization, and the fundamental ramification–inertia identity in the integral closure `R` of a
  Dedekind domain `D` inside a finite separable extension `F / K`.
- `Ideal.finsum_ramification_inertia_of_forall_ramificationIdx_eq_one`: unramified specialization
  reducing `∑ᶠ P ∈ p.primesOver R, e(P/p) f(P/p)` to `∑ᶠ P ∈ p.primesOver R, f(P/p)`.
- `Int.finsum_normalizedFactors_count_mul_inertiaDeg_bot`,
  `Int.finsum_ramification_inertia_bot_ne_finrank`: boundary witness at `⊥: Ideal ℤ` showing that
  `normalizedFactors` multiplicity counts give `0 ≠ Module.finrank ℚ ℚ`.
- `Ideal.ramificationIdx_eq_of_isGalois`, `Ideal.inertiaDeg_eq_of_isGalois`,
  `Ideal.ramificationIdxIn_eq_ramificationIdx_of_isGalois`,
  `Ideal.inertiaDegIn_eq_inertiaDeg_of_isGalois`,
  `Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver`: Galois uniformity of ramification
  indices and inertia degrees in integral closures and the identity `e f g = [F: K]`.
- `Ideal.primesOverTowerEquiv`, `Ideal.primesOverTowerEquiv_def`,
  `Ideal.primesOverTowerEquiv_apply_coe`, `Ideal.primesOverTowerEquiv_symm_apply_fst_coe`,
  `Ideal.primesOverTowerEquiv_symm_apply_snd_coe`: explicit equivalence
  `(Σ q: p.primesOver B, q.1.primesOver C) ≃ p.primesOver C` in a scalar tower `A → B → C`.
- `Ideal.ramificationIdx_mul_inertiaDeg_tower`,
  `Ideal.finsum_ramification_inertia_tower_fiber`,
  `Ideal.finsum_ramification_inertia_tower_fiber_eq_mul_finrank`,
  `Ideal.finsum_ramification_inertia_tower`,
  `Ideal.finsum_primesOver_tower_eq_mul_finrank`: local and global two-step tower multiplicativity
  identities for `e * f` sums.

## Source correspondence

- Section: module overview
- Theorem:
  `Ideal.inertiaDeg_eq_finrank_quotient`,
  `Ideal.map_algebraMap_eq_finprod_pow_of_isPrime`,
  `Ideal.map_algebraMap_eq_finsetProd_pow_of_isPrime`,
  `Ideal.sum_ramification_inertia_eq_finrank_fractionRing`,
  `Ideal.finsum_ramification_inertia_eq_finrank_fractionRing`,
  `Ideal.primesOver_finite_of_isIntegralClosure`,
  `Ideal.map_algebraMap_eq_finprod_pow_of_isIntegralClosure`,
  `Ideal.map_algebraMap_eq_finsetProd_pow_of_isIntegralClosure`,
  `Ideal.sum_ramification_inertia_of_isIntegralClosure`,
  `Ideal.finsum_ramification_inertia_of_isIntegralClosure`,
  `Ideal.finsum_ramification_inertia_of_forall_ramificationIdx_eq_one`,
  `Int.finsum_normalizedFactors_count_mul_inertiaDeg_bot`,
  `Int.finsum_ramification_inertia_bot_ne_finrank`
- Theorem:
  `Ideal.ramificationIdx_eq_of_isGalois`,
  `Ideal.inertiaDeg_eq_of_isGalois`,
  `Ideal.ramificationIdxIn_eq_ramificationIdx_of_isGalois`,
  `Ideal.inertiaDegIn_eq_inertiaDeg_of_isGalois`,
  `Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver`
- Definition:
  `Ideal.primesOverTowerEquiv`,
  `Ideal.primesOverTowerEquiv_def`,
  `Ideal.primesOverTowerEquiv_apply_coe`,
  `Ideal.primesOverTowerEquiv_symm_apply_fst_coe`,
  `Ideal.primesOverTowerEquiv_symm_apply_snd_coe`
- Theorem:
  `Ideal.ramificationIdx_mul_inertiaDeg_tower`,
  `Ideal.finsum_ramification_inertia_tower_fiber`,
  `Ideal.finsum_ramification_inertia_tower_fiber_eq_mul_finrank`,
  `Ideal.finsum_ramification_inertia_tower`,
  `Ideal.finsum_primesOver_tower_eq_mul_finrank`
-/

public section

namespace Ideal

section PrimeFactorizationAndInertia

variable {D R : Type*} [CommRing D] [CommRing R] [Algebra D R]

/-- Let $D \to R$ be a homomorphism of commutative rings, $\wp$ an ideal of $D$, and
$\mathfrak{P}$ a prime ideal of $R$ lying over $\wp$ (so that $\wp$ is automatically prime). Then
the inertia degree $f(\mathfrak{P} / \wp)$ equals $[R / \mathfrak{P} : D / \wp]$. -/
theorem inertiaDeg_eq_finrank_quotient (p : Ideal D) (P : Ideal R) [P.IsPrime] [P.LiesOver p] :
    P.inertiaDeg D = Module.finrank (D ⧸ p) (R ⧸ P) := by
  have : p.IsPrime := isPrime_of_liesOver P p
  let := Localization.AtPrime.algebraOfLiesOver p P
  let : Algebra (D ⧸ p) P.ResidueField :=
    RingHom.toAlgebra ((algebraMap (R ⧸ P) P.ResidueField).comp (algebraMap (D ⧸ p) (R ⧸ P)))
  have : IsScalarTower (D ⧸ p) (R ⧸ P) P.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower D p.ResidueField P.ResidueField := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    simp only [IsScalarTower.algebraMap_apply D (Localization.AtPrime P) P.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq,
      IsScalarTower.algebraMap_apply D (Localization.AtPrime p) p.ResidueField,
      IsLocalRing.ResidueField.algebraMap_residue, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower (D ⧸ p) p.ResidueField P.ResidueField := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact IsScalarTower.algebraMap_apply D p.ResidueField P.ResidueField x
  rw [Ideal.inertiaDeg_eq p P]
  exact IsFractionRing.finrank_eq (D ⧸ p) p.ResidueField (R ⧸ P) P.ResidueField

/-- If every prime ideal $\mathfrak{P} \in \mathcal{P}(\wp, R)$ has ramification index
$e(\mathfrak{P} / \wp) = 1$, then the ramification–inertia `finsum` over $\mathcal{P}(\wp, R)$
reduces to the sum of inertia degrees. -/
theorem finsum_ramification_inertia_of_forall_ramificationIdx_eq_one {p : Ideal D}
    (h : ∀ P ∈ p.primesOver R, P.ramificationIdx D = 1) :
    ∑ᶠ P ∈ p.primesOver R, P.ramificationIdx D * P.inertiaDeg D =
      ∑ᶠ P ∈ p.primesOver R, P.inertiaDeg D :=
  finsum_mem_congr rfl fun P hP ↦ by rw [h P hP, one_mul]

/-- In an integral torsion-free extension of domains $D \to R$ where $\dim D \le 1$ and $R$ is a
Dedekind domain, every prime ideal $\wp \subset D$ (including $\wp = \bot$) factors as
$\wp R = \prod_{\mathfrak{P} \in \mathcal{P}(\wp, R)} \mathfrak{P}^{e(\mathfrak{P}/\wp)}$. -/
theorem map_algebraMap_eq_finprod_pow_of_isPrime [IsDomain D] [Ring.DimensionLEOne D]
    [IsDedekindDomain R] [Algebra.IsIntegral D R] [Module.IsTorsionFree D R]
    (p : Ideal D) [p.IsPrime] :
    p.map (algebraMap D R) = ∏ᶠ P ∈ p.primesOver R, P ^ P.ramificationIdx D := by
  by_cases hp : p = ⊥
  · subst hp
    rw [Ideal.map_bot, Ideal.primesOver_bot D R, finprod_mem_singleton,
      Ideal.ramificationIdx_bot_eq_one, pow_one]
  · have : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp ‹p.IsPrime›
    rw [finprod_mem_eq_toFinset_prod, Ideal.map_algebraMap_eq_finsetProd_pow hp]

/-- `Finset` product formulation of prime ideal factorization
$\wp R = \prod_{\mathfrak{P} \in \mathcal{P}(\wp, R)} \mathfrak{P}^{e(\mathfrak{P}/\wp)}$ for any
prime ideal $\wp \subset D$ (including $\wp = \bot$). -/
theorem map_algebraMap_eq_finsetProd_pow_of_isPrime [IsDomain D] [Ring.DimensionLEOne D]
    [IsDedekindDomain R] [Algebra.IsIntegral D R] [Module.IsTorsionFree D R]
    (p : Ideal D) [p.IsPrime] [Fintype (p.primesOver R)] :
    p.map (algebraMap D R) = ∏ P ∈ p.primesOver R, P ^ P.ramificationIdx D := by
  rw [← finprod_mem_eq_toFinset_prod]
  exact map_algebraMap_eq_finprod_pow_of_isPrime p

end PrimeFactorizationAndInertia

private theorem finsum_ramification_inertia_eq_finrank_aux {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S] (p : Ideal R) [p.IsPrime] :
    ∑ᶠ q ∈ p.primesOver S, q.ramificationIdx R * q.inertiaDeg R = Module.finrank R S := by
  let : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    Ideal.sum_ramification_inertia_eq_finrank p S]

section FractionRingIdentity

variable (D K F R : Type*) [CommRing D] [IsDedekindDomain D] [CommRing R] [Field K] [Field F]
variable [Algebra D K] [IsFractionRing D K]
variable [Algebra K F] [Algebra D F] [IsScalarTower D K F]
variable [Algebra D R] [Algebra R F] [IsScalarTower D R F]

/-- Let $D$ be a Dedekind domain with fraction field $K$, and let $R$ be a finite $D$-algebra with
fraction field $F$. For every prime ideal $\wp \subset D$, the sum of
$e(\mathfrak{P}/\wp) f(\mathfrak{P}/\wp)$ over $\mathfrak{P} \in \mathcal{P}(\wp, R)$ equals
$[F : K]$. -/
theorem sum_ramification_inertia_eq_finrank_fractionRing [IsFractionRing R F] [Module.Finite D R]
    (p : Ideal D) [p.IsPrime] [Fintype (p.primesOver R)] :
    ∑ P : p.primesOver R, P.val.ramificationIdx D * P.val.inertiaDeg D = Module.finrank K F := by
  have : Module.IsTorsionFree D F := .trans_faithfulSMul D K F
  have : Module.IsTorsionFree D R :=
    Function.Injective.moduleIsTorsionFree ((Algebra.linearMap R F).restrictScalars D)
      (IsFractionRing.injective R F) (map_smul _)
  rw [Ideal.sum_ramification_inertia_eq_finrank p R, IsFractionRing.finrank_eq D K R F]

/-- `finsum` formulation of the fundamental ramification–inertia identity
$\sum_{\mathfrak{P} \in \mathcal{P}(\wp, R)} e(\mathfrak{P}/\wp) f(\mathfrak{P}/\wp) = [F : K]$
for a finite $D$-algebra $R$ with fraction field $F$. -/
theorem finsum_ramification_inertia_eq_finrank_fractionRing [IsFractionRing R F] [Module.Finite D R]
    (p : Ideal D) [p.IsPrime] :
    ∑ᶠ P ∈ p.primesOver R, P.ramificationIdx D * P.inertiaDeg D = Module.finrank K F := by
  let : Fintype (p.primesOver R) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype,
    sum_ramification_inertia_eq_finrank_fractionRing D K F R p]

private theorem with_isIntegralClosure_finite [IsIntegralClosure R D F] [FiniteDimensional K F]
    [Algebra.IsSeparable K F] {PropGoal : Prop}
    (h : ∀ [IsDomain R] [Module.Finite D R] [IsFractionRing R F], PropGoal) :
    PropGoal := by
  have : IsDomain R := (IsIntegralClosure.algebraMap_injective R D F).isDomain
  have : Module.Finite D R := IsIntegralClosure.finite D K F R
  have : IsFractionRing R F := IsIntegralClosure.isFractionRing_of_finite_extension D K F R
  exact h

/-- For the integral closure $R$ of a Dedekind domain $D$ in a finite separable extension $F / K$,
the set $\mathcal{P}(\wp, R)$ of prime ideals above $\wp$ is finite for every ideal $\wp \subset D$.
-/
theorem primesOver_finite_of_isIntegralClosure [IsIntegralClosure R D F] [FiniteDimensional K F]
    [Algebra.IsSeparable K F] (p : Ideal D) : (p.primesOver R).Finite := by
  have : Module.Finite D R := IsIntegralClosure.finite D K F R
  exact Algebra.QuasiFinite.finite_primesOver p

/-- For the integral closure $R$ of a Dedekind domain $D$ in a finite separable extension $F / K$,
every prime ideal $\wp \subset D$ (including $\wp = \bot$) factors as
$\wp R = \prod_{\mathfrak{P} \in \mathcal{P}(\wp, R)} \mathfrak{P}^{e(\mathfrak{P}/\wp)}$. -/
theorem map_algebraMap_eq_finprod_pow_of_isIntegralClosure [IsIntegralClosure R D F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (p : Ideal D) [p.IsPrime] :
    p.map (algebraMap D R) = ∏ᶠ P ∈ p.primesOver R, P ^ P.ramificationIdx D := by
  have : IsDomain R := (IsIntegralClosure.algebraMap_injective R D F).isDomain
  have : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain D K F R
  have : Algebra.IsIntegral D R := IsIntegralClosure.isIntegral_algebra D F
  have : Module.IsTorsionFree D F := .trans_faithfulSMul D K F
  have : Module.IsTorsionFree D R := IsIntegralClosure.isTorsionFree D F
  exact map_algebraMap_eq_finprod_pow_of_isPrime p

/-- `Finset` product formulation of prime ideal factorization in the integral closure $R$ of a
Dedekind domain $D$ inside a finite separable extension $F / K$. -/
theorem map_algebraMap_eq_finsetProd_pow_of_isIntegralClosure [IsIntegralClosure R D F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (p : Ideal D) [p.IsPrime]
    [Fintype (p.primesOver R)] :
    p.map (algebraMap D R) = ∏ P ∈ p.primesOver R, P ^ P.ramificationIdx D := by
  rw [← finprod_mem_eq_toFinset_prod]
  exact map_algebraMap_eq_finprod_pow_of_isIntegralClosure D K F R p

/-- `Finset` sum formulation of the fundamental ramification–inertia identity in the integral
closure $R$ of a Dedekind domain $D$ inside a finite separable extension $F / K$. -/
theorem sum_ramification_inertia_of_isIntegralClosure [IsIntegralClosure R D F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (p : Ideal D) [p.IsPrime]
    [Fintype (p.primesOver R)] :
    ∑ P : p.primesOver R, P.val.ramificationIdx D * P.val.inertiaDeg D = Module.finrank K F :=
  with_isIntegralClosure_finite D K F R
    (sum_ramification_inertia_eq_finrank_fractionRing D K F R p)

/-- `finsum` formulation of the fundamental ramification–inertia identity in the integral closure
$R$ of a Dedekind domain $D$ inside a finite separable extension $F / K$. -/
theorem finsum_ramification_inertia_of_isIntegralClosure [IsIntegralClosure R D F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (p : Ideal D) [p.IsPrime] :
    ∑ᶠ P ∈ p.primesOver R, P.ramificationIdx D * P.inertiaDeg D = Module.finrank K F :=
  with_isIntegralClosure_finite D K F R
    (finsum_ramification_inertia_eq_finrank_fractionRing D K F R p)

end FractionRingIdentity

section GaloisRamificationInertia

variable (D K F R : Type*) [CommRing D] [CommRing R] [Field K] [Field F]
variable [Algebra D K] [IsFractionRing D K]
variable [Algebra K F] [Algebra D F] [IsScalarTower D K F]
variable [Algebra D R] [Algebra R F] [IsScalarTower D R F]
variable [IsIntegralClosure R D F] [FiniteDimensional K F] [IsGalois K F]

private theorem with_isGaloisGroup [IsDomain D] [IsIntegrallyClosed D] {PropGoal : Prop}
    (h : ∀ [IsDomain R] [Algebra.IsIntegral D R] [IsFractionRing R F]
      [MulSemiringAction Gal(F/K) R] [IsGaloisGroup Gal(F/K) D R], PropGoal) :
    PropGoal := by
  have : IsDomain R := (IsIntegralClosure.algebraMap_injective R D F).isDomain
  have : Algebra.IsIntegral D R := IsIntegralClosure.isIntegral_algebra D F
  have : IsFractionRing R F := IsIntegralClosure.isFractionRing_of_finite_extension D K F R
  let : MulSemiringAction Gal(F/K) R := IsIntegralClosure.MulSemiringAction D K F R
  have : IsGaloisGroup Gal(F/K) D R := IsGaloisGroup.of_isFractionRing Gal(F/K) D R K F
  exact h

section Uniformity

variable [IsDomain D] [IsIntegrallyClosed D]

include K F in
/-- Let $D$ be an integrally closed domain with fraction field $K$, $F / K$ a finite Galois
extension, and $R$ the integral closure of $D$ in $F$. Any two prime ideals
$\mathfrak{P}, \mathfrak{Q} \subset R$ lying over the same ideal $\wp \subset D$ have equal
ramification indices: $e(\mathfrak{P}/\wp) = e(\mathfrak{Q}/\wp)$. -/
theorem ramificationIdx_eq_of_isGalois (p : Ideal D) (P Q : Ideal R)
    [P.IsPrime] [LiesOver P p] [Q.IsPrime] [LiesOver Q p] :
    P.ramificationIdx D = Q.ramificationIdx D :=
  with_isGaloisGroup D K F R (Ideal.ramificationIdx_eq_of_isGaloisGroup p P Q Gal(F/K))

include K F in
/-- Let $D$ be an integrally closed domain with fraction field $K$, $F / K$ a finite Galois
extension, and $R$ the integral closure of $D$ in $F$. Any two prime ideals
$\mathfrak{P}, \mathfrak{Q} \subset R$ lying over the same ideal $\wp \subset D$ have equal inertia
degrees: $f(\mathfrak{P}/\wp) = f(\mathfrak{Q}/\wp)$. -/
theorem inertiaDeg_eq_of_isGalois (p : Ideal D) (P Q : Ideal R)
    [P.IsPrime] [LiesOver P p] [Q.IsPrime] [LiesOver Q p] :
    P.inertiaDeg D = Q.inertiaDeg D :=
  with_isGaloisGroup D K F R (Ideal.inertiaDeg_eq_of_isGaloisGroup p P Q Gal(F/K))

include K F in
/-- Let $D$ be an integrally closed domain with fraction field $K$, $F / K$ a finite Galois
extension, and $R$ the integral closure of $D$ in $F$. For any prime ideal $\mathfrak{P} \subset R$
lying over $\wp \subset D$, the common ramification index `p.ramificationIdxIn R` equals
`P.ramificationIdx D`. -/
theorem ramificationIdxIn_eq_ramificationIdx_of_isGalois (p : Ideal D) (P : Ideal R)
    [P.IsPrime] [P.LiesOver p] :
    p.ramificationIdxIn R = P.ramificationIdx D :=
  with_isGaloisGroup D K F R (Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(F/K))

include K F in
/-- Let $D$ be an integrally closed domain with fraction field $K$, $F / K$ a finite Galois
extension, and $R$ the integral closure of $D$ in $F$. For any prime ideal $\mathfrak{P} \subset R$
lying over $\wp \subset D$, the common inertia degree `p.inertiaDegIn R` equals `P.inertiaDeg D`.
-/
theorem inertiaDegIn_eq_inertiaDeg_of_isGalois (p : Ideal D) (P : Ideal R)
    [P.IsPrime] [P.LiesOver p] :
    p.inertiaDegIn R = P.inertiaDeg D :=
  with_isGaloisGroup D K F R (Ideal.inertiaDegIn_eq_inertiaDeg p P Gal(F/K))

end Uniformity

/-- Let $D$ be a Dedekind domain with fraction field $K$, $F / K$ a finite Galois extension, and
$R$ the integral closure of $D$ in $F$. For every prime ideal $\wp \subset D$, the product of the
common ramification index, the common inertia degree, and the number of primes of $R$ above $\wp$
equals $[F : K]$. -/
theorem ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver [IsDedekindDomain D]
    (p : Ideal D) [p.IsPrime] :
    p.ramificationIdxIn R * p.inertiaDegIn R * (p.primesOver R).ncard = Module.finrank K F :=
  with_isGaloisGroup D K F R fun {_} {_} {_} {_} {_} ↦ by
    have : Module.Finite D R := IsIntegralClosure.finite D K F R
    have : Module.IsTorsionFree D F := .trans_faithfulSMul D K F
    have : Module.IsTorsionFree D R := IsIntegralClosure.isTorsionFree D F
    rw [mul_comm, Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p R Gal(F/K),
      IsGalois.card_aut_eq_finrank K F]

end GaloisRamificationInertia

section TowerEquiv

variable {A : Type*} [CommSemiring A] (p : Ideal A)
variable (B C : Type*) [CommSemiring B] [Semiring C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- In any scalar tower $A \to B \to C$, the prime ideals of $C$ lying over an ideal $\wp$ of $A$
decompose into fibers over the prime ideals $\mathfrak{q} \in \mathcal{P}(\wp, B)$: the forward map
forgets the intermediate prime $\mathfrak{q}$, and the inverse map contracts $\mathfrak{r}$ to
$\mathfrak{r} \cap B$. -/
def primesOverTowerEquiv : (Σ q : p.primesOver B, q.val.primesOver C) ≃ p.primesOver C where
  toFun qr := ⟨qr.2.val, qr.2.property.1, LiesOver.trans qr.2.val qr.1.val p⟩
  invFun r := ⟨⟨r.val.under B, inferInstance, inferInstance⟩, ⟨r.val, r.property.1, inferInstance⟩⟩
  left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, hr⟩⟩ ↦ by cases hr.over; rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Unfolding characterization of `Ideal.primesOverTowerEquiv`. -/
theorem primesOverTowerEquiv_def :
    p.primesOverTowerEquiv B C =
      { toFun := fun qr ↦ ⟨qr.2.val, qr.2.property.1, LiesOver.trans qr.2.val qr.1.val p⟩
        invFun := fun r ↦
          ⟨⟨r.val.under B, inferInstance, inferInstance⟩, ⟨r.val, r.property.1, inferInstance⟩⟩
        left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, hr⟩⟩ ↦ by cases hr.over; rfl
        right_inv := fun _ ↦ rfl } :=
  (rfl)

variable {p B C}

/-- The underlying prime ideal of `C` returned by `Ideal.primesOverTowerEquiv` is the second
component of the fiber pair. -/
@[simp, grind =]
theorem primesOverTowerEquiv_apply_coe (qr : Σ q : p.primesOver B, q.val.primesOver C) :
    (p.primesOverTowerEquiv B C qr : Ideal C) = qr.2.val :=
  (rfl)

/-- The first component returned by the inverse of `Ideal.primesOverTowerEquiv` is the contraction
`r.1.under B` to `B`. -/
@[simp, grind =]
theorem primesOverTowerEquiv_symm_apply_fst_coe (r : p.primesOver C) :
    (((p.primesOverTowerEquiv B C).symm r).1 : Ideal B) = r.val.under B :=
  (rfl)

/-- The second component returned by the inverse of `Ideal.primesOverTowerEquiv` has the same
underlying prime ideal of `C`. -/
@[simp, grind =]
theorem primesOverTowerEquiv_symm_apply_snd_coe (r : p.primesOver C) :
    (((p.primesOverTowerEquiv B C).symm r).2 : Ideal C) = r.val :=
  (rfl)

end TowerEquiv

section TowerIdentity

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- In a scalar tower $A \to B \to C$ of commutative rings with $C$ flat over $B$, for any ideal
$\mathfrak{r} \subset C$ lying over $\mathfrak{q} \subset B$,
$e(\mathfrak{r}/A) f(\mathfrak{r}/A) =
(e(\mathfrak{q}/A) f(\mathfrak{q}/A)) (e(\mathfrak{r}/B) f(\mathfrak{r}/B))$. -/
theorem ramificationIdx_mul_inertiaDeg_tower (q : Ideal B) (r : Ideal C) [r.LiesOver q]
    [Module.Flat B C] :
    r.ramificationIdx A * r.inertiaDeg A =
      (q.ramificationIdx A * q.inertiaDeg A) * (r.ramificationIdx B * r.inertiaDeg B) := by
  rw [Ideal.ramificationIdx_tower q r, Ideal.inertiaDeg_tower q r]
  ring

/-- In a scalar tower $A \to B \to C$ where $C$ is quasi-finite and flat over $B$, summing
$e(\mathfrak{r}/A) f(\mathfrak{r}/A)$ over $\mathfrak{r} \in \mathcal{P}(\mathfrak{q}, C)$ factors
out $e(\mathfrak{q}/A) f(\mathfrak{q}/A)$. -/
theorem finsum_ramification_inertia_tower_fiber [Algebra.QuasiFinite B C] [Module.Flat B C]
    (q : Ideal B) :
    ∑ᶠ r ∈ q.primesOver C, r.ramificationIdx A * r.inertiaDeg A =
      q.ramificationIdx A * q.inertiaDeg A *
        ∑ᶠ r ∈ q.primesOver C, r.ramificationIdx B * r.inertiaDeg B := by
  rw [mul_finsum_mem' _ _ (Algebra.QuasiFinite.finite_primesOver q)]
  refine finsum_mem_congr rfl fun r hr ↦ ?_
  have : r.LiesOver q := hr.2
  exact ramificationIdx_mul_inertiaDeg_tower q r

/-- In a scalar tower $A \to B \to C$ where $B$ is a domain and $C$ is a finite flat $B$-algebra,
for every prime ideal $\mathfrak{q} \subset B$,
$\sum_{\mathfrak{r} \in \mathcal{P}(\mathfrak{q}, C)} e(\mathfrak{r}/A) f(\mathfrak{r}/A) =
e(\mathfrak{q}/A) f(\mathfrak{q}/A) \cdot \mathrm{finrank}_B(C)$. -/
theorem finsum_ramification_inertia_tower_fiber_eq_mul_finrank [IsDomain B] [Module.Finite B C]
    [Module.Flat B C] (q : Ideal B) [q.IsPrime] :
    ∑ᶠ r ∈ q.primesOver C, r.ramificationIdx A * r.inertiaDeg A =
      q.ramificationIdx A * q.inertiaDeg A * Module.finrank B C := by
  rw [finsum_ramification_inertia_tower_fiber q, finsum_ramification_inertia_eq_finrank_aux q]

/-- In a scalar tower $A \to B \to C$ where $B$ is a quasi-finite $A$-algebra that is an integral
domain and $C$ is a finite flat $B$-algebra, the iterated sum of
$e(\mathfrak{r}/A) f(\mathfrak{r}/A)$ over $\mathfrak{q} \in \mathcal{P}(\wp, B)$ and
$\mathfrak{r} \in \mathcal{P}(\mathfrak{q}, C)$ equals
$(\sum_{\mathfrak{q} \in \mathcal{P}(\wp, B)} e(\mathfrak{q}/A) f(\mathfrak{q}/A)) \cdot
\mathrm{finrank}_B(C)$. -/
theorem finsum_ramification_inertia_tower [IsDomain B] [Algebra.QuasiFinite A B]
    [Module.Finite B C] [Module.Flat B C] (p : Ideal A) :
    ∑ᶠ q ∈ p.primesOver B, ∑ᶠ r ∈ q.primesOver C, r.ramificationIdx A * r.inertiaDeg A =
      (∑ᶠ q ∈ p.primesOver B, q.ramificationIdx A * q.inertiaDeg A) * Module.finrank B C := by
  rw [finsum_mem_mul' _ _ (Algebra.QuasiFinite.finite_primesOver p)]
  refine finsum_mem_congr rfl fun q hq ↦ ?_
  have : q.IsPrime := hq.1
  exact finsum_ramification_inertia_tower_fiber_eq_mul_finrank q

/-- In a scalar tower $A \to B \to C$ where $A$ and $B$ are integral domains, $B$ is finite and
flat over $A$, and $C$ is finite and flat over $B$, reindexing along `Ideal.primesOverTowerEquiv`
gives $\sum_{\mathfrak{r} \in \mathcal{P}(\wp, C)} e(\mathfrak{r}/A) f(\mathfrak{r}/A) =
\mathrm{finrank}_A(B) \cdot \mathrm{finrank}_B(C)$ for every prime ideal $\wp \subset A$. -/
theorem finsum_primesOver_tower_eq_mul_finrank [IsDomain A] [IsDomain B] [Module.Finite A B]
    [Module.Flat A B] [Module.Finite B C] [Module.Flat B C] (p : Ideal A) [p.IsPrime] :
    ∑ᶠ r ∈ p.primesOver C, r.ramificationIdx A * r.inertiaDeg A =
      Module.finrank A B * Module.finrank B C := by
  let : Fintype (p.primesOver B) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  let (q : p.primesOver B) : Fintype (q.val.primesOver C) :=
    (Algebra.QuasiFinite.finite_primesOver q.val).fintype
  calc
    ∑ᶠ r ∈ p.primesOver C, r.ramificationIdx A * r.inertiaDeg A =
        ∑ᶠ r : p.primesOver C, r.val.ramificationIdx A * r.val.inertiaDeg A :=
      (finsum_set_coe_eq_finsum_mem _).symm
    _ = ∑ᶠ qr : (Σ q : p.primesOver B, q.val.primesOver C),
          (p.primesOverTowerEquiv B C qr : Ideal C).ramificationIdx A *
            (p.primesOverTowerEquiv B C qr : Ideal C).inertiaDeg A :=
      (finsum_comp_equiv (p.primesOverTowerEquiv B C)).symm
    _ = ∑ q : p.primesOver B, ∑ r : q.val.primesOver C,
          r.val.ramificationIdx A * r.val.inertiaDeg A := by
      simp_rw [primesOverTowerEquiv_apply_coe, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    _ = ∑ᶠ q ∈ p.primesOver B, ∑ᶠ r ∈ q.primesOver C,
          r.ramificationIdx A * r.inertiaDeg A := by
      symm
      simp_rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    _ = Module.finrank A B * Module.finrank B C := by
      rw [finsum_ramification_inertia_tower p, finsum_ramification_inertia_eq_finrank_aux p]

end TowerIdentity

end Ideal

namespace Int

/-- At the zero ideal $\bot$ of $\mathbb{Z}$, the sum over
$\mathfrak{P} \in \mathcal{P}(\bot, \mathbb{Z})$ of multiplicity counts in
$\mathrm{normalizedFactors}(\bot)$ weighted by inertia degree is $0$. -/
@[simp]
theorem finsum_normalizedFactors_count_mul_inertiaDeg_bot :
    (∑ᶠ P ∈ (⊥ : Ideal ℤ).primesOver ℤ,
      (UniqueFactorizationMonoid.normalizedFactors (⊥ : Ideal ℤ)).count P *
        P.inertiaDeg ℤ) = 0 := by
  rw [← Ideal.zero_eq_bot, UniqueFactorizationMonoid.normalizedFactors_zero]
  simp only [Submodule.zero_eq_bot, Multiset.notMem_zero, not_false_eq_true,
    Multiset.count_eq_zero_of_notMem, zero_mul, finsum_zero]

/-- At the zero prime ideal $\wp = \bot$ of $D = R = \mathbb{Z}$, the sum over
$\mathfrak{P} \in \mathcal{P}(\bot, \mathbb{Z})$ weighted by prime-factorization multiplicity in
$\mathrm{normalizedFactors}(\bot \mathbb{Z})$ equals $0 \ne 1 = [\mathbb{Q} : \mathbb{Q}]$, showing
that replacing `Ideal.ramificationIdx` by `normalizedFactors` multiplicity counts fails at
$\wp = \bot$. -/
theorem finsum_ramification_inertia_bot_ne_finrank :
    (∑ᶠ P ∈ (⊥ : Ideal ℤ).primesOver ℤ,
      (UniqueFactorizationMonoid.normalizedFactors
        ((⊥ : Ideal ℤ).map (algebraMap ℤ ℤ))).count P * P.inertiaDeg ℤ) ≠
      Module.finrank ℚ ℚ := by
  rw [Ideal.map_bot, finsum_normalizedFactors_count_mul_inertiaDeg_bot, Module.finrank_self]
  exact zero_ne_one

end Int
