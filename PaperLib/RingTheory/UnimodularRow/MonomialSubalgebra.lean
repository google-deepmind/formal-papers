module

public import Mathlib.RingTheory.Ideal.Height

import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Ideal.MonicSpan
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Monic Polynomial Height, Semilocal Module-Finite Extensions, and Monomial-Power Subalgebras

This module develops ideal height contraction along integral algebra extensions, Suslin's monic
polynomial height lemma over Noetherian commutative rings, preservation of finite maximal spectrum
under module-finite ring extensions and monic polynomial quotients, and the module-finite,
Noetherian, integral, and semilocal-quotient structure of $R$-subalgebras $B \le R[X]$ containing a
positive monomial power $X^k$ ($k > 0$).

## Main declarations

- `Ideal.height_le_height_under_of_isIntegral_monomial_subalgebra`,
  `Algebra.height_le_comap_of_isIntegral`: along any
  integral algebra extension $R \to S$, the height of an ideal $I \le S$ is bounded above by the
  height of its contraction $I \cap R$.
- `Polynomial.exists_monic_of_ringKrullDim_le_of_le_height`,
  `Ideal.exists_monic_and_natDegree_pos`, `Polynomial.Monic.add_pow_natDegree_succ`: over a
  Noetherian commutative ring $R$ with $\mathrm{ringKrullDim}\,R \le d$, every ideal $J \le R[X]$
  of height at least $d + 1$ contains a monic polynomial (and over a nontrivial ring $R$ a monic
  polynomial of positive degree, whose high powers make arbitrary polynomials monic by addition).
- `Module.Finite.finite_maximalSpectrum`, `Polynomial.Monic.finite_maximalSpectrum_quotient_span`:
  any module-finite algebra over a commutative ring with finite maximal spectrum has finite maximal
  spectrum; in particular $R[X] \⧸ \mathrm{Ideal.span}\,\{g\}$ has finite maximal spectrum for
  every monic polynomial $g \in R[X]$.
- `Polynomial.expandRange`, `Polynomial.subalgebraExpandRangeAlgebra`,
  `Polynomial.subalgebraExpandAlgebra`, `Polynomial.span_pow_image_Iio_expandRange`,
  `Polynomial.span_image_pow_expandRange`, `Polynomial.moduleFinite_expandRange`,
  `Polynomial.expandRange_le_of_X_pow_mem`,
  `Polynomial.span_pow_image_Iio_subalgebra_of_X_pow_mem`,
  `Polynomial.span_image_pow_subalgebra_of_X_pow_mem`,
  `Polynomial.moduleFinite_of_X_pow_mem_subalgebra`,
  `Polynomial.instIsNoetherianRingExpandRange`,
  `Polynomial.moduleFinite_expandRange_of_X_pow_mem`,
  `Polynomial.moduleFinite_subalgebra_of_X_pow_mem`,
  `Polynomial.isNoetherianRing_subalgebra_of_X_pow_mem`,
  `Polynomial.isIntegral_of_X_pow_mem_subalgebra`,
  `Polynomial.finite_maximalSpectrum_quotient_subalgebra_of_monic`,
  `Polynomial.X_sq_mem_expandRange_two_int`, `Polynomial.X_notMem_expandRange_two_int`:
  monomial-power subalgebras $R[X^k] \le B \le R[X]$, explicit monomial spanning sets,
  module-finiteness, Noetherianity, integrality, finiteness of the maximal spectrum of monic
  quotients $B \⧸ \mathrm{Ideal.span}\,\{g\}$, and concrete separation witnesses over $\mathbb{Z}$.
-/

@[expose] public section

section IntegralHeightContraction

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

/-- Along an integral extension of commutative rings $R \to S$, the height of every ideal
$I \le S$ is at most the height of its contraction $I \cap R$. -/
theorem Ideal.height_le_height_under_of_isIntegral_monomial_subalgebra (I : Ideal S) :
    I.height ≤ (I.under R).height := by
  rw [Ideal.height_eq_inf_minimalPrimes (I := I.under R)]
  refine le_iInf₂ fun p hp ↦ ?_
  have : p.IsPrime := hp.1.1
  obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p I hp.1.2
  have hQle : Q.height ≤ (Q.under R).height := by
    have h := Order.height_le_height_apply_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      TauCeti.primeSpectrumComap_strictMono_of_isIntegral ⟨Q, hQ⟩
    rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
  exact (Ideal.height_mono hIQ).trans (hQp ▸ hQle)

/-- Along an integral extension of commutative rings $R \to S$, the height of every ideal
$I \le S$ is at most the height of $\mathrm{Ideal.comap}\,(\mathrm{algebraMap}\,R\,S)\,I$. -/
theorem Algebra.height_le_comap_of_isIntegral (I : Ideal S) :
    I.height ≤ (Ideal.comap (algebraMap R S) I).height :=
  Ideal.height_le_height_under_of_isIntegral_monomial_subalgebra I

end IntegralHeightContraction

section MonicHeightLemma

open Polynomial

section Noetherian

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- **Suslin's Monic Polynomial Height Lemma**: over a Noetherian commutative ring $R$ with
$\mathrm{ringKrullDim}\,R \le d$, every ideal $J \le R[X]$ of height at least $d + 1$ contains a
monic polynomial. -/
theorem Polynomial.exists_monic_of_ringKrullDim_le_of_le_height {d : ℕ} {J : Ideal R[X]}
    (hdim : ringKrullDim R ≤ (d : WithBot ℕ∞)) (hJ : ((d + 1 : ℕ) : ℕ∞) ≤ J.height) :
    ∃ g ∈ J, g.Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact ⟨0, J.zero_mem, Polynomial.leadingCoeff_zero.trans (Subsingleton.elim 0 1)⟩
  by_contra! hno
  let M : Submonoid R[X] :=
    { carrier := {f : R[X] | f.Monic}
      one_mem' := Polynomial.monic_one
      mul_mem' := fun ha hb ↦ ha.mul hb }
  have hdisjJ : Disjoint (M : Set R[X]) (J : Set R[X]) :=
    Set.disjoint_left.mpr fun g hgM hgJ ↦ hno g hgJ hgM
  have hmap_ne_top : J.map (algebraMap R[X] (Localization M)) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint M (Localization M) J).mpr hdisjJ
  obtain ⟨Q, hQmax, hJQ⟩ := Ideal.exists_le_maximal _ hmap_ne_top
  let P : Ideal R[X] := Q.under R[X]
  have ⟨hPprime, hdisjP⟩ :=
    (IsLocalization.isPrime_iff_isPrime_disjoint M (Localization M) Q).mp hQmax.isPrime
  have hJP : J ≤ P := Ideal.le_comap_of_map_le hJQ
  have hPht : ((d + 1 : ℕ) : ℕ∞) ≤ P.height := hJ.trans (Ideal.height_mono hJP)
  have hdimRX : ringKrullDim R[X] ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, Nat.cast_add, Nat.cast_one]
    gcongr
  have hPmax : P.IsMaximal := by
    obtain ⟨N, hNmax, hPN⟩ := P.exists_le_maximal hPprime.ne_top
    rcases eq_or_lt_of_le hPN with rfl | hlt
    · exact hNmax
    have hNht : ((d + 2 : ℕ) : ℕ∞) ≤ N.height := by
      calc ((d + 2 : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) + 1 := by norm_cast
        _ ≤ P.height + 1 := by gcongr
        _ ≤ N.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hle : ((d + 2 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
      (WithBot.coe_le_coe.mpr hNht).trans
        ((Ideal.height_le_ringKrullDim_of_ne_top hNmax.ne_top).trans hdimRX)
    norm_cast at hle
    omega
  let p : Ideal R := P.comap Polynomial.C
  have hp_prime : p.IsPrime := hPprime.comap _
  have hP_lies : P.LiesOver p := ⟨rfl⟩
  have hP_eq : P.height = p.height + 1 := Polynomial.height_eq_height_add_one p P
  have hp_ge : (d : ℕ∞) ≤ p.height := by
    rw [hP_eq, Nat.cast_add, Nat.cast_one] at hPht
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hPht
  have hR_fin : FiniteRingKrullDim R :=
    finiteRingKrullDim_iff_ne_bot_and_top.mpr
      ⟨ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton R),
        (lt_of_le_of_lt hdim (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d))).ne⟩
  have hp_eq_dim : (p.height : WithBot ℕ∞) = ringKrullDim R := by
    refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top hp_prime.ne_top) ?_
    exact hdim.trans (WithBot.coe_le_coe.mpr hp_ge)
  have hp_max : p.IsMaximal := Ideal.isMaximal_of_height_eq_ringKrullDim hp_eq_dim
  have hP_ne : P ≠ p.map Polynomial.C := hPmax.ne_map_C p
  obtain ⟨f, hf_monic, hf_span⟩ := Polynomial.exists_monic_span_sup_map_eq R P hp_max hP_ne
  have hfP : f ∈ P := hf_span ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)
  exact Set.disjoint_left.mp hdisjP hf_monic hfP

end Noetherian

section Nontrivial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring $R$, if an ideal $J \le R[X]$ contains a monic polynomial,
then $J$ contains a monic polynomial of strictly positive degree. -/
lemma Ideal.exists_monic_and_natDegree_pos {J : Ideal R[X]} (hJ : ∃ g ∈ J, g.Monic) :
    ∃ g₁ ∈ J, g₁.Monic ∧ 0 < g₁.natDegree := by
  rcases hJ with ⟨g, hgJ, hg⟩
  refine ⟨g * X, J.mul_mem_right X hgJ, hg.mul Polynomial.monic_X, ?_⟩
  rw [hg.natDegree_mul Polynomial.monic_X]
  simp

/-- For a monic polynomial $g_1 \in R[X]$ of positive degree over a nontrivial commutative ring $R$
and any polynomial $p \in R[X]$, the sum $p + g_1^{p.\mathrm{natDegree} + 1}$ is monic. -/
lemma Polynomial.Monic.add_pow_natDegree_succ {g₁ : R[X]} (hg₁ : g₁.Monic)
    (hdeg : 0 < g₁.natDegree) (p : R[X]) : (p + g₁ ^ (p.natDegree + 1)).Monic := by
  rw [add_comm]
  refine (hg₁.pow (p.natDegree + 1)).add_of_left ?_
  calc p.degree ≤ (p.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
    _ < (((p.natDegree + 1) * g₁.natDegree : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (by nlinarith)
    _ = (g₁ ^ (p.natDegree + 1)).degree := by
      rw [Polynomial.degree_eq_natDegree (hg₁.pow (p.natDegree + 1)).ne_zero, hg₁.natDegree_pow]

end Nontrivial

end MonicHeightLemma

section SemilocalModuleFinite

open Polynomial

/-- If $R$ is a commutative ring with finite maximal spectrum and $S$ is a module-finite commutative
$R$-algebra, then $S$ also has finite maximal spectrum. -/
theorem Module.Finite.finite_maximalSpectrum (R S : Type*) [CommRing R]
    [Finite (MaximalSpectrum R)] [CommRing S] [Algebra R S] [Module.Finite R S] :
    Finite (MaximalSpectrum S) := by
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hfin_map : ∀ m : MaximalSpectrum R,
      {Q : Ideal S | Q.IsMaximal ∧ m.asIdeal.map (algebraMap R S) ≤ Q}.Finite := by
    intro m
    let I := m.asIdeal.map (algebraMap R S)
    let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    let φ : R ⧸ m.asIdeal →+* S ⧸ I :=
      Ideal.quotientMap I (algebraMap R S) Ideal.le_comap_map
    let _ : Algebra (R ⧸ m.asIdeal) (S ⧸ I) := φ.toAlgebra
    have : IsScalarTower R (R ⧸ m.asIdeal) (S ⧸ I) := IsScalarTower.of_algebraMap_eq' rfl
    have : Module.Finite (R ⧸ m.asIdeal) (S ⧸ I) :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ m.asIdeal) (S ⧸ I)
    have : IsArtinianRing (S ⧸ I) := IsArtinianRing.of_finite (R ⧸ m.asIdeal) (S ⧸ I)
    exact Ideal.finite_setOfPred_isMaximal_and_le I
  have hsub : {Q : Ideal S | Q.IsMaximal} ⊆
      ⋃ m : MaximalSpectrum R,
        {Q : Ideal S | Q.IsMaximal ∧ m.asIdeal.map (algebraMap R S) ≤ Q} := by
    intro Q hQ
    have : Q.IsMaximal := hQ
    let m : MaximalSpectrum R := ⟨Q.under R, Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q⟩
    exact Set.mem_iUnion.mpr ⟨m, hQ, Ideal.map_comap_le⟩
  have hfin : Finite {Q : Ideal S // Q.IsMaximal} :=
    ((Set.finite_iUnion hfin_map).subset hsub).to_subtype
  exact Finite.of_equiv _ (MaximalSpectrum.equivSubtype S).symm

/-- Over a commutative ring $R$ with finite maximal spectrum, the quotient
$R[X] \⧸ \mathrm{Ideal.span}\,\{g\}$ by any monic polynomial $g \in R[X]$ has finite maximal
spectrum. -/
theorem Polynomial.Monic.finite_maximalSpectrum_quotient_span {R : Type*} [CommRing R]
    [Finite (MaximalSpectrum R)] {g : R[X]} (hg : g.Monic) :
    Finite (MaximalSpectrum (R[X] ⧸ Ideal.span {g})) := by
  have : Module.Finite R (R[X] ⧸ Ideal.span {g}) := hg.finite_quotient
  exact Module.Finite.finite_maximalSpectrum R (R[X] ⧸ Ideal.span {g})

end SemilocalModuleFinite

namespace Polynomial

section MonomialSubalgebraSemiring

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The $R$-subalgebra $R[X^k] \subseteq R[X]$ defined as the range of `Polynomial.expand` at
exponent $k$. -/
noncomputable def expandRange (k : ℕ) : Subalgebra R R[X] :=
  (Polynomial.expand R k).range

variable (R) in
/-- Defining equality for `Polynomial.expandRange` as the range of `Polynomial.expand`. -/
lemma expandRange_def (k : ℕ) : expandRange R k = (Polynomial.expand R k).range :=
  rfl

/-- Membership characterization for the $R$-subalgebra `Polynomial.expandRange` of polynomials in
$X^k$ over $R$. -/
@[simp, grind =]
lemma mem_expandRange_iff {k : ℕ} {y : R[X]} :
    y ∈ expandRange R k ↔ ∃ p : R[X], Polynomial.expand R k p = y :=
  AlgHom.mem_range (Polynomial.expand R k)

/-- Constant polynomials belong to `Polynomial.expandRange` at every exponent $k$. -/
lemma C_mem_expandRange (k : ℕ) (r : R) : C r ∈ expandRange R k :=
  ⟨C r, expand_C k r⟩

/-- The monomial power $X^k$ belongs to `Polynomial.expandRange` at exponent $k$. -/
lemma X_pow_mem_expandRange (k : ℕ) : X ^ k ∈ expandRange R k :=
  ⟨X, expand_X k⟩

variable (R) in
/-- At exponent $1$, `Polynomial.expandRange` is the entire polynomial ring $R[X]$. -/
@[simp, grind =]
lemma expandRange_one : expandRange R 1 = ⊤ := by
  ext p
  simp [expand_one]

/-- Over any commutative semiring $R$, for $k > 0$, the monomial powers $\{X^r \mid r < k\}$ span
$R[X]$ as a module over `Polynomial.expandRange` at $(R, k)$. -/
theorem span_pow_image_Iio_expandRange {k : ℕ} (hk : 0 < k) :
    Submodule.span (expandRange R k) ((fun r : ℕ ↦ (X ^ r : R[X])) '' Set.Iio k) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | monomial i a =>
    let q₀ : R[X] := C a * X ^ (i / k)
    let q : expandRange R k := ⟨Polynomial.expand R k q₀, mem_expandRange_iff.mpr ⟨q₀, rfl⟩⟩
    have hmem : (X ^ (i % k) : R[X]) ∈ (fun r : ℕ ↦ (X ^ r : R[X])) '' Set.Iio k :=
      ⟨i % k, Nat.mod_lt i hk, rfl⟩
    have hq : (q : R[X]) = Polynomial.expand R k (C a * X ^ (i / k)) := rfl
    have hsmul : q • (X ^ (i % k) : R[X]) = monomial i a := by
      rw [Subalgebra.smul_def, smul_eq_mul, hq, map_mul, Polynomial.expand_C, map_pow,
        Polynomial.expand_X, mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [← hsmul]
    exact Submodule.smul_mem _ q (Submodule.subset_span hmem)

/-- Over any commutative semiring $R$, for $k > 0$, the finite set of monomial powers
$\{1, X, \dots, X^{k-1}\}$ spans $R[X]$ as a module over `Polynomial.expandRange` at $(R, k)$. -/
theorem span_image_pow_expandRange [DecidableEq R[X]] {k : ℕ} (hk : 0 < k) :
    Submodule.span (expandRange R k)
      ((Finset.range k).image (fun r : ℕ ↦ (X ^ r : R[X])) : Set R[X]) = ⊤ := by
  rw [Finset.coe_image, Finset.coe_range]
  exact span_pow_image_Iio_expandRange hk

/-- Over any commutative semiring $R$, for $k > 0$, $R[X]$ is a finitely generated module over
`Polynomial.expandRange` at $(R, k)$. -/
theorem moduleFinite_expandRange {k : ℕ} (hk : 0 < k) :
    Module.Finite (expandRange R k) R[X] := by
  classical
  exact ⟨⟨(Finset.range k).image (fun r : ℕ ↦ (X ^ r : R[X])), span_image_pow_expandRange hk⟩⟩

/-- If $B \le R[X]$ is an $R$-subalgebra containing $X^k$, then `Polynomial.expandRange` at $(R, k)$
is contained in $B$. -/
lemma expandRange_le_of_X_pow_mem {B : Subalgebra R R[X]} {k : ℕ} (hXk : X ^ k ∈ B) :
    expandRange R k ≤ B := by
  intro y hy
  obtain ⟨p, rfl⟩ := mem_expandRange_iff.mp hy
  clear hy
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact B.add_mem hp hq
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.expand_C, map_pow,
      Polynomial.expand_X]
    exact B.mul_mem (B.algebraMap_mem a) (B.pow_mem hXk i)

/-- The `Algebra` structure over `Polynomial.expandRange` on an $R$-subalgebra $B \le R[X]$
containing $X^k$ induced by `Subalgebra.inclusion`. -/
@[instance_reducible]
noncomputable def subalgebraExpandRangeAlgebra {B : Subalgebra R R[X]} {k : ℕ}
    (hXk : X ^ k ∈ B) : Algebra (expandRange R k) B :=
  (Subalgebra.inclusion (expandRange_le_of_X_pow_mem hXk)).toRingHom.toAlgebra

/-- Defining equality for `Polynomial.subalgebraExpandRangeAlgebra`. -/
lemma subalgebraExpandRangeAlgebra_def {B : Subalgebra R R[X]} {k : ℕ} (hXk : X ^ k ∈ B) :
    subalgebraExpandRangeAlgebra hXk =
      (Subalgebra.inclusion (expandRange_le_of_X_pow_mem hXk)).toRingHom.toAlgebra :=
  rfl

/-- Evaluation of the `algebraMap` of `Polynomial.subalgebraExpandRangeAlgebra` as a polynomial in
$R[X]$. -/
lemma coe_algebraMap_subalgebraExpandRangeAlgebra {B : Subalgebra R R[X]} {k : ℕ}
    (hXk : X ^ k ∈ B) (x : expandRange R k) :
    ((@algebraMap (expandRange R k) B _ _ (subalgebraExpandRangeAlgebra hXk) x : B) : R[X]) =
      (x : R[X]) :=
  rfl

/-- The $R[X]$-`Algebra` structure on an $R$-subalgebra $B \le R[X]$ containing $X^k$ induced by
`Polynomial.expand` at exponent $k$. -/
@[instance_reducible]
noncomputable def subalgebraExpandAlgebra {B : Subalgebra R R[X]} {k : ℕ} (hXk : X ^ k ∈ B) :
    Algebra R[X] B :=
  ((Subalgebra.inclusion (expandRange_le_of_X_pow_mem hXk)).comp
    (Polynomial.expand R k).rangeRestrict).toRingHom.toAlgebra

/-- Defining equality for `Polynomial.subalgebraExpandAlgebra`. -/
lemma subalgebraExpandAlgebra_def {B : Subalgebra R R[X]} {k : ℕ} (hXk : X ^ k ∈ B) :
    subalgebraExpandAlgebra hXk =
      ((Subalgebra.inclusion (expandRange_le_of_X_pow_mem hXk)).comp
        (Polynomial.expand R k).rangeRestrict).toRingHom.toAlgebra :=
  rfl

/-- Evaluation of the `algebraMap` of `Polynomial.subalgebraExpandAlgebra` as an expanded
polynomial in $R[X]$. -/
lemma coe_algebraMap_subalgebraExpandAlgebra {B : Subalgebra R R[X]} {k : ℕ}
    (hXk : X ^ k ∈ B) (p : R[X]) :
    ((@algebraMap R[X] B _ _ (subalgebraExpandAlgebra hXk) p : B) : R[X]) =
      Polynomial.expand R k p :=
  rfl

/-- Over any commutative semiring $R$, if $B \le R[X]$ is an $R$-subalgebra containing $X^k$ for
some $k > 0$, then the monomial powers $\{X^r \mid r < k\}$ span $R[X]$ as a $B$-module. -/
theorem span_pow_image_Iio_subalgebra_of_X_pow_mem
    {B : Subalgebra R R[X]} {k : ℕ} (hk : 0 < k) (hXk : X ^ k ∈ B) :
    Submodule.span B ((fun r : ℕ ↦ (X ^ r : R[X])) '' Set.Iio k) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  have hp : p ∈ Submodule.span (expandRange R k) ((fun r : ℕ ↦ (X ^ r : R[X])) '' Set.Iio k) := by
    rw [span_pow_image_Iio_expandRange hk]
    trivial
  induction hp using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    exact Submodule.smul_mem _ ⟨r.val, expandRange_le_of_X_pow_mem hXk r.property⟩ hx

/-- Over any commutative semiring $R$, if $B \le R[X]$ is an $R$-subalgebra containing $X^k$ for
some $k > 0$, then the finite set of monomial powers $\{1, X, \dots, X^{k-1}\}$ spans $R[X]$ as a
$B$-module. -/
theorem span_image_pow_subalgebra_of_X_pow_mem [DecidableEq R[X]]
    {B : Subalgebra R R[X]} {k : ℕ} (hk : 0 < k) (hXk : X ^ k ∈ B) :
    Submodule.span B ((Finset.range k).image (fun r : ℕ ↦ (X ^ r : R[X])) : Set R[X]) = ⊤ := by
  rw [Finset.coe_image, Finset.coe_range]
  exact span_pow_image_Iio_subalgebra_of_X_pow_mem hk hXk

/-- Over any commutative semiring $R$, if $B \le R[X]$ is an $R$-subalgebra containing $X^k$ for
some $k > 0$, then $R[X]$ is a finitely generated $B$-module. -/
theorem moduleFinite_of_X_pow_mem_subalgebra
    {B : Subalgebra R R[X]} {k : ℕ} (hk : 0 < k) (hXk : X ^ k ∈ B) : Module.Finite B R[X] := by
  classical
  exact ⟨⟨(Finset.range k).image (fun r : ℕ ↦ (X ^ r : R[X])),
    span_image_pow_subalgebra_of_X_pow_mem hk hXk⟩⟩

end MonomialSubalgebraSemiring

section MonomialSubalgebraRing

variable {R : Type*} [CommRing R]

/-- Over a Noetherian commutative ring $R$, `Polynomial.expandRange` at exponent $k$ is a
Noetherian ring. -/
instance instIsNoetherianRingExpandRange [IsNoetherianRing R] (k : ℕ) :
    IsNoetherianRing (expandRange R k) :=
  isNoetherianRing_of_surjective R[X] (expandRange R k)
    (Polynomial.expand R k).rangeRestrict.toRingHom (Polynomial.expand R k).rangeRestrict_surjective

/-- Over a Noetherian commutative ring $R$, any $R$-subalgebra $B \le R[X]$ containing $X^k$ for
some $k > 0$ is a finitely generated module over `Polynomial.expandRange` at $(R, k)$ via
`Polynomial.subalgebraExpandRangeAlgebra`. -/
theorem moduleFinite_expandRange_of_X_pow_mem [IsNoetherianRing R]
    {B : Subalgebra R R[X]} {k : ℕ} (hk : 0 < k) (hXk : X ^ k ∈ B) :
    @Module.Finite (expandRange R k) B _ _ (subalgebraExpandRangeAlgebra hXk).toModule := by
  let _ : Algebra (expandRange R k) B := subalgebraExpandRangeAlgebra hXk
  have : Module.Finite (expandRange R k) R[X] := moduleFinite_expandRange hk
  have : IsNoetherian (expandRange R k) R[X] :=
    isNoetherian_of_isNoetherianRing_of_finite (expandRange R k) R[X]
  let ι : B →ₗ[expandRange R k] R[X] :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r b ↦ by rw [Algebra.smul_def, Subalgebra.smul_def, smul_eq_mul]; rfl }
  exact Module.Finite.of_injective ι Subtype.val_injective

/-- Over a Noetherian commutative ring $R$, any $R$-subalgebra $B \le R[X]$ containing $X^k$ for
some $k > 0$ is a finitely generated $R[X]$-module via `Polynomial.subalgebraExpandAlgebra`. -/
theorem moduleFinite_subalgebra_of_X_pow_mem [IsNoetherianRing R]
    {B : Subalgebra R R[X]} {k : ℕ} (hk : 0 < k) (hXk : X ^ k ∈ B) :
    @Module.Finite R[X] B _ _ (subalgebraExpandAlgebra hXk).toModule := by
  classical
  have ⟨s, hgen⟩ : ∃ s : Finset B, ∀ b : B, ∃ f : B → R[X],
      ∑ x ∈ s, ⟨Polynomial.expand R k (f x),
        expandRange_le_of_X_pow_mem hXk (mem_expandRange_iff.mpr ⟨f x, rfl⟩)⟩ * x = b := by
    let _ : Algebra (expandRange R k) B := subalgebraExpandRangeAlgebra hXk
    rcases moduleFinite_expandRange_of_X_pow_mem hk hXk with ⟨⟨s, hs⟩⟩
    refine ⟨s, fun b ↦ ?_⟩
    obtain ⟨g, -, hsum⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top : b ∈ _)
    choose f hf using fun x : B ↦ mem_expandRange_iff.mp (g x).property
    refine ⟨f, hsum ▸ Finset.sum_congr rfl fun x _ ↦ Subtype.ext ?_⟩
    rw [Submonoid.coe_mul, Algebra.smul_def, Submonoid.coe_mul]
    exact congr_arg (· * (x : R[X])) (hf x)
  let _ : Algebra R[X] B := subalgebraExpandAlgebra hXk
  refine ⟨⟨s, eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
  obtain ⟨f, hf⟩ := hgen b
  rw [← hf]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  have hsmul : (⟨Polynomial.expand R k (f x), expandRange_le_of_X_pow_mem hXk
      (mem_expandRange_iff.mpr ⟨f x, rfl⟩)⟩ : B) * x = f x • x := by
    rw [Algebra.smul_def]; rfl
  rw [hsmul]
  exact Submodule.smul_mem _ (f x) (Submodule.subset_span hx)

/-- If $R$ is a Noetherian commutative ring and $B \le R[X]$ is an $R$-subalgebra containing
$X^k$ for some $k > 0$, then $B$ is a Noetherian ring. -/
theorem isNoetherianRing_subalgebra_of_X_pow_mem [IsNoetherianRing R]
    {B : Subalgebra R R[X]} {k : ℕ} (hk : 0 < k) (hXk : X ^ k ∈ B) : IsNoetherianRing B := by
  let _ : Algebra R[X] B := subalgebraExpandAlgebra hXk
  have : Module.Finite R[X] B := moduleFinite_subalgebra_of_X_pow_mem hk hXk
  have hnoeth : IsNoetherian R[X] B := isNoetherian_of_isNoetherianRing_of_finite R[X] B
  rw [isNoetherianRing_iff]
  exact isNoetherian_of_tower R[X] hnoeth

/-- If $B \le R[X]$ is an $R$-subalgebra over a commutative ring $R$ containing $X^k$ for some
$k > 0$, then $R[X]$ is integral over $B$. -/
theorem isIntegral_of_X_pow_mem_subalgebra
    {B : Subalgebra R R[X]} {k : ℕ} (hk : 0 < k) (hXk : X ^ k ∈ B) : Algebra.IsIntegral B R[X] := by
  have : Module.Finite B R[X] := moduleFinite_of_X_pow_mem_subalgebra hk hXk
  exact Algebra.IsIntegral.of_finite B R[X]

/-- Over a commutative ring $R$ with finite maximal spectrum, if $B \le R[X]$ is an $R$-subalgebra
containing $X^k$ ($k > 0$) and $g \in B$ is monic as a polynomial in $R[X]$, then the quotient
ring $B \⧸ \mathrm{Ideal.span}\,\{g\}$ has finite maximal spectrum. -/
theorem finite_maximalSpectrum_quotient_subalgebra_of_monic [Finite (MaximalSpectrum R)]
    {B : Subalgebra R R[X]} {k : ℕ} {g : B} (hk : 0 < k) (hXk : X ^ k ∈ B)
    (hg : (g : R[X]).Monic) : Finite (MaximalSpectrum (B ⧸ Ideal.span {g})) := by
  have : Algebra.IsIntegral B R[X] := isIntegral_of_X_pow_mem_subalgebra hk hXk
  have : Finite (MaximalSpectrum (R[X] ⧸ Ideal.span {(g : R[X])})) :=
    hg.finite_maximalSpectrum_quotient_span
  let πB := Ideal.Quotient.mk (Ideal.span {g})
  let πR := Ideal.Quotient.mk (Ideal.span {(g : R[X])})
  let Φ : MaximalSpectrum (R[X] ⧸ Ideal.span {(g : R[X])}) → Ideal (B ⧸ Ideal.span {g}) :=
    fun Qbar ↦ ((Qbar.asIdeal.comap πR).comap (algebraMap B R[X])).map πB
  have hsub : {Mbar : Ideal (B ⧸ Ideal.span {g}) | Mbar.IsMaximal} ⊆ Set.range Φ := by
    intro Mbar hMbar
    have : Mbar.IsMaximal := hMbar
    let P : Ideal B := Mbar.comap πB
    have hP_max : P.IsMaximal := Ideal.comap_isMaximal_of_surjective πB Ideal.Quotient.mk_surjective
    have hker_le : RingHom.ker (algebraMap B R[X]) ≤ P := fun x hx ↦ by
      rw [RingHom.mem_ker] at hx
      exact (Subtype.ext hx : x = 0) ▸ P.zero_mem
    obtain ⟨Q, hQ_max, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R[X]) P hker_le
    have hgQ : Ideal.span {(g : R[X])} ≤ Q := by
      rw [Ideal.span_singleton_le_iff_mem]
      have hgP : g ∈ P := by
        have hg0 : πB g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [Ideal.mem_comap, hg0]
        exact Mbar.zero_mem
      rwa [← hQP] at hgP
    let Qbar : Ideal (R[X] ⧸ Ideal.span {(g : R[X])}) := Q.map πR
    have hQbar_comap : Qbar.comap πR = Q := Ideal.comap_map_mk hgQ
    have hQbar_max : Qbar.IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (Ideal.mk_ker.trans_le hgQ)
    refine ⟨⟨Qbar, hQbar_max⟩, ?_⟩
    dsimp [Φ]
    rw [hQbar_comap, ← Ideal.under_def, hQP]
    exact Ideal.map_comap_of_surjective πB Ideal.Quotient.mk_surjective Mbar
  have hfin : Finite {Mbar : Ideal (B ⧸ Ideal.span {g}) // Mbar.IsMaximal} :=
    ((Set.finite_range Φ).subset hsub).to_subtype
  exact Finite.of_equiv _ (MaximalSpectrum.equivSubtype _).symm

/-- Positive separation witness over $\mathbb{Z}$: $X^2$ belongs to `Polynomial.expandRange` at
$(\mathbb{Z}, 2)$. -/
theorem X_sq_mem_expandRange_two_int : (X ^ 2 : ℤ[X]) ∈ expandRange ℤ 2 :=
  X_pow_mem_expandRange 2

/-- Negative separation witness over $\mathbb{Z}$: $X$ does not belong to `Polynomial.expandRange`
at $(\mathbb{Z}, 2)$. -/
theorem X_notMem_expandRange_two_int : (X : ℤ[X]) ∉ expandRange ℤ 2 := by
  intro hx
  obtain ⟨p, hp⟩ := mem_expandRange_iff.mp hx
  have h1 := congr_arg (fun q : ℤ[X] ↦ q.coeff 1) hp
  rw [Polynomial.coeff_X_one, Polynomial.coeff_expand two_pos] at h1
  norm_num at h1

end MonomialSubalgebraRing

end Polynomial
