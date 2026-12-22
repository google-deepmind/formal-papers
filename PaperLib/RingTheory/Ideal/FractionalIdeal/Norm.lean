module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.RingTheory.ClassGroup.RelNorm
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Relative Norms of Fractional Ideals, Extension-Norm Duality, and Prime Multiplicities

Let $R \to S$ be a module-finite torsion-free extension of Dedekind domains with fraction fields
$K$ and $L$. Exploiting the semifield structure on fractional ideals over Dedekind domains, this
module extends Mathlib's relative ideal norm `Ideal.relNorm R : Ideal S →*₀ Ideal R` to a bundled
zero-preserving multiplicative homomorphism
`PaperLib.FractionalIdeal.relNorm R K : FractionalIdeal S⁰ L →*₀ FractionalIdeal R⁰ K` by setting
$\mathrm{N}_{S/R}(I) := \mathrm{N}_{S/R}(\mathfrak{n}) \cdot (\mathrm{N}_{S/R}(d) R)^{-1}$
for any nonzero denominator $d \in S^0$ and integral numerator $\mathfrak{n} \subseteq S$ satisfying
$d I = \mathfrak{n}$.

We establish representation independence, agreement with `Ideal.relNorm` on integral ideals,
nonvanishing, inclusion monotonicity and integrality preservation, compatibility with field norms on
principal fractional ideals, invariance under $R$-algebra isomorphisms and fraction-field
equivalences, transitivity in Dedekind towers, the extension-norm identity
$\mathrm{N}_{S/R}(I S) = I^{[S:R]}$, the residue-degree prime-multiplicity formula at height-one
primes under separability of fraction fields, compatibility with `FractionalIdeal.absNorm` over
$\mathbb{Z}$ and `TauCeti`'s `ClassGroup.relNorm`, and explicit Gaussian-integer witnesses on
$\mathbb{Z}[i]$.

## Main declarations

- `PaperLib.FractionalIdeal.relNorm_div_span_intNorm_eq`: independence of
  `(Ideal.relNorm R I₀ : FractionalIdeal R⁰ K) / Ideal.span {Algebra.intNorm R S a}` from the
  choice of denominator `a : S⁰` and integral numerator `I₀ : Ideal S` with `a • I = I₀`.
- `PaperLib.FractionalIdeal.relNorm`: the relative norm
  `FractionalIdeal S⁰ L →*₀ FractionalIdeal R⁰ K` along a finite torsion-free Dedekind extension,
  with `PaperLib.FractionalIdeal.relNorm_def`, `PaperLib.FractionalIdeal.relNorm_eq'`,
  `PaperLib.FractionalIdeal.relNorm_eq_of_spanSingleton_mul`, and
  `PaperLib.FractionalIdeal.relNorm_coeIdeal`.
- `PaperLib.FractionalIdeal.relNorm_coeIdeal_div_coeIdeal`,
  `PaperLib.FractionalIdeal.relNorm_eq_zero_iff`, `PaperLib.FractionalIdeal.relNorm_ne_zero_iff`,
  `PaperLib.FractionalIdeal.relNorm_mono`, `PaperLib.FractionalIdeal.relNorm_le_one_of_le_one`,
  `PaperLib.FractionalIdeal.one_le_relNorm_of_one_le`: integral-quotient evaluation, nonvanishing,
  inclusion monotonicity, and integrality preservation.
- `PaperLib.FractionalIdeal.relNorm_spanSingleton`,
  `PaperLib.FractionalIdeal.map_relNorm_toPrincipalIdeal`,
  `PaperLib.FractionalIdeal.relNorm_ringEquivOfRingEquiv`,
  `PaperLib.FractionalIdeal.canonicalEquiv_relNorm`, `PaperLib.FractionalIdeal.relNorm_relNorm`:
  principal-generator norm compatibility, $R$-algebra isomorphism invariance, fraction-field
  equivalence compatibility, and tower transitivity.
- `PaperLib.FractionalIdeal.relNorm_extended`, `PaperLib.FractionalIdeal.relNorm_extendedHom`,
  `PaperLib.FractionalIdeal.relNorm_comp_extendedHom`:
  extension-norm duality $\mathrm{N}_{S/R}(I S) = I^{[S:R]}$.
- `PaperLib.FractionalIdeal.count_relNorm_prime`, `PaperLib.FractionalIdeal.count_relNorm`,
  `PaperLib.FractionalIdeal.count_relNorm_eq_sum`: prime multiplicity formula weighting height-one
  primes above $\mathfrak{p}$ by their residue inertia degrees $f(\mathfrak{P}/\mathfrak{p})$.
- `PaperLib.FractionalIdeal.absNorm_relNorm`, `PaperLib.FractionalIdeal.relNorm_int`,
  `PaperLib.ClassGroup.mk_units_relNorm`: compatibility with `FractionalIdeal.absNorm` over
  $\mathbb{Z}$ and with `TauCeti`'s `ClassGroup.relNorm` on ideal class groups.
- `PaperLib.GaussianInt.basisInt`, `PaperLib.GaussianInt.instModuleFreeInt`,
  `PaperLib.GaussianInt.instModuleFiniteInt`, `PaperLib.GaussianInt.intNorm_eq_norm`,
  `PaperLib.GaussianInt.relNorm_spanSingleton_one_add_i`,
  `PaperLib.GaussianInt.relNorm_spanSingleton_one_add_i_inv`: canonical $\mathbb{Z}$-basis on
  $\mathbb{Z}[i]$ and explicit relative norms $(1 + i)\mathbb{Z}[i] \mapsto 2\mathbb{Z}$ and
  $((1 + i)\mathbb{Z}[i])^{-1} \mapsto \frac{1}{2}\mathbb{Z}$.
-/

public section

open Module IsDedekindDomain
open scoped Pointwise nonZeroDivisors

namespace PaperLib

namespace FractionalIdeal

open _root_.FractionalIdeal

section Definition

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

/-- For a fractional ideal $I \in \mathcal{F}(S, L)$, the quotient
$\mathrm{N}_{S/R}(\mathfrak{a}) \cdot (\mathrm{N}_{S/R}(a) R)^{-1}$ in $\mathcal{F}(R, K)$ agrees
with $\mathrm{N}_{S/R}(I.\mathrm{num}) \cdot (\mathrm{N}_{S/R}(I.\mathrm{den}) R)^{-1}$ for every
denominator $a \in S^0$ and integral ideal $\mathfrak{a} \subseteq S$ with $a I = \mathfrak{a}$. -/
theorem relNorm_div_span_intNorm_eq {I : FractionalIdeal S⁰ L} (a : S⁰) (I₀ : Ideal S)
    (h : a • (I : Submodule S L) = Submodule.map (Algebra.linearMap S L) I₀) :
    (Ideal.relNorm R I.num : FractionalIdeal R⁰ K) /
        (Ideal.span {Algebra.intNorm R S (I.den : S)} : FractionalIdeal R⁰ K) =
      (Ideal.relNorm R I₀ : FractionalIdeal R⁰ K) /
        (Ideal.span {Algebra.intNorm R S (a : S)} : FractionalIdeal R⁰ K) := by
  let _ := FractionRing.liftAlgebra R (FractionRing S)
  have : FiniteDimensional (FractionRing R) (FractionRing S) :=
    Module.Finite.of_isLocalization R S R⁰
  have hden : (Ideal.span {Algebra.intNorm R S (I.den : S)} : FractionalIdeal R⁰ K) ≠ 0 := by
    simp [Algebra.intNorm_eq_zero, nonZeroDivisors.coe_ne_zero]
  have ha : (Ideal.span {Algebra.intNorm R S (a : S)} : FractionalIdeal R⁰ K) ≠ 0 := by
    simp [Algebra.intNorm_eq_zero, nonZeroDivisors.coe_ne_zero]
  rw [div_eq_div_iff hden ha]
  replace h := congr(I.den • $h)
  have h' := congr(a • $(den_mul_self_eq_num I))
  rw [smul_comm] at h
  rw [h, Submonoid.smul_def, Submonoid.smul_def, ← Submodule.ideal_span_singleton_smul,
    ← Submodule.ideal_span_singleton_smul, ← Submodule.map_smul'', ← Submodule.map_smul'',
    (LinearMap.map_injective (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective S L))).eq_iff,
    smul_eq_mul, smul_eq_mul] at h'
  rw [← coeIdeal_mul, ← coeIdeal_mul, ← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton,
    ← map_mul, ← map_mul, mul_comm I.num, ← h', mul_comm]

variable (R K) in
/-- The relative norm $\mathrm{N}_{S/R} : \mathcal{F}(S, L) \to \mathcal{F}(R, K)$ of fractional
ideals along a module-finite torsion-free extension $R \to S$ of Dedekind domains with fraction
fields $K$ and $L$, extending `Ideal.relNorm R : Ideal S →*₀ Ideal R` by multiplicativity. -/
noncomputable def relNorm : FractionalIdeal S⁰ L →*₀ FractionalIdeal R⁰ K where
  toFun I := (Ideal.relNorm R I.num : FractionalIdeal R⁰ K) /
    (Ideal.span {Algebra.intNorm R S (I.den : S)} : FractionalIdeal R⁰ K)
  map_zero' := by
    rw [num_zero_eq (IsFractionRing.injective S L), Submodule.zero_eq_bot, Ideal.relNorm_bot,
      coeIdeal_bot, zero_div]
  map_one' := by
    rw [relNorm_div_span_intNorm_eq 1 ⊤ (by simp [Submodule.one_eq_range]),
      Ideal.relNorm_top, coeIdeal_top, OneMemClass.coe_one, map_one, Ideal.span_singleton_one,
      coeIdeal_top, _root_.div_one]
  map_mul' I J := by
    rw [relNorm_div_span_intNorm_eq (I.den * J.den) (I.num * J.num) (by
        have hlin : Algebra.linearMap S L = (IsScalarTower.toAlgHom S S L).toLinearMap := rfl
        rw [coeToSubmodule_mul, hlin, Submodule.map_mul, ← hlin, ← den_mul_self_eq_num,
          ← den_mul_self_eq_num]
        exact Submodule.mul_smul_mul_eq_smul_mul_smul _ _ _ _),
      Submonoid.coe_mul, map_mul, map_mul, ← Ideal.span_singleton_mul_span_singleton,
      coeIdeal_mul, coeIdeal_mul, div_mul_div_comm]

/-- Explicit numerator-over-denominator formula for `PaperLib.FractionalIdeal.relNorm`. -/
theorem relNorm_def (I : FractionalIdeal S⁰ L) :
    relNorm R K I = (Ideal.relNorm R I.num : FractionalIdeal R⁰ K) /
      (Ideal.span {Algebra.intNorm R S (I.den : S)} : FractionalIdeal R⁰ K) :=
  (rfl)

/-- Evaluating `(relNorm R K).toMonoidHom` coincides with `relNorm R K`. -/
@[simp]
theorem coe_toMonoidHom_relNorm (I : FractionalIdeal S⁰ L) :
    (relNorm R K).toMonoidHom I = relNorm R K I :=
  (rfl)

/-- Evaluation of `PaperLib.FractionalIdeal.relNorm` from any submodule denominator-clearing
presentation $a \cdot I = \mathfrak{a}$ with $a \in S^0$ and $\mathfrak{a} \subseteq S$. -/
theorem relNorm_eq' {I : FractionalIdeal S⁰ L} (a : S⁰) (I₀ : Ideal S)
    (h : a • (I : Submodule S L) = Submodule.map (Algebra.linearMap S L) I₀) :
    relNorm R K I = (Ideal.relNorm R I₀ : FractionalIdeal R⁰ K) /
      (Ideal.span {Algebra.intNorm R S (a : S)} : FractionalIdeal R⁰ K) := by
  rw [relNorm_def, relNorm_div_span_intNorm_eq a I₀ h]

/-- On integral ideals coerced into $\mathcal{F}(S, L)$, `PaperLib.FractionalIdeal.relNorm` agrees
with Mathlib's `Ideal.relNorm`. -/
@[simp, grind =]
theorem relNorm_coeIdeal (I₀ : Ideal S) :
    relNorm R K (I₀ : FractionalIdeal S⁰ L) = (Ideal.relNorm R I₀ : FractionalIdeal R⁰ K) := by
  rw [relNorm_eq' 1 I₀ (by rw [one_smul]; rfl), OneMemClass.coe_one, map_one,
    Ideal.span_singleton_one, coeIdeal_top, _root_.div_one]

private lemma eq_num_div_span_den (I : FractionalIdeal S⁰ L) :
    I = (I.num : FractionalIdeal S⁰ L) / (Ideal.span {(I.den : S)} : FractionalIdeal S⁰ L) := by
  have hd : spanSingleton S⁰ (algebraMap S L (I.den : S)) ≠ 0 := by
    simp [nonZeroDivisors.coe_ne_zero]
  rw [coeIdeal_span_singleton, eq_div_iff hd, mul_comm, den_mul_self_eq_num']

/-- Evaluation of `PaperLib.FractionalIdeal.relNorm` from a fractional-ideal denominator-clearing
identity $(a S) I = \mathfrak{a}$ with $a \in S^0$ and $\mathfrak{a} \subseteq S$. -/
theorem relNorm_eq_of_spanSingleton_mul {I : FractionalIdeal S⁰ L} (a : S⁰) (I₀ : Ideal S)
    (h : spanSingleton S⁰ (algebraMap S L (a : S)) * I = (I₀ : FractionalIdeal S⁰ L)) :
    relNorm R K I = (Ideal.relNorm R I₀ : FractionalIdeal R⁰ K) /
      (Ideal.span {Algebra.intNorm R S (a : S)} : FractionalIdeal R⁰ K) := by
  have ha : spanSingleton S⁰ (algebraMap S L (a : S)) ≠ 0 := by
    simp [nonZeroDivisors.coe_ne_zero]
  have hdiv : I = (I₀ : FractionalIdeal S⁰ L) / spanSingleton S⁰ (algebraMap S L (a : S)) := by
    rw [eq_div_iff ha, mul_comm, h]
  rw [hdiv, ← coeIdeal_span_singleton, map_div₀, relNorm_coeIdeal, relNorm_coeIdeal,
    Ideal.relNorm_singleton]

/-- Relative norm of a quotient of coerced integral ideals. -/
theorem relNorm_coeIdeal_div_coeIdeal (I₀ J₀ : Ideal S) :
    relNorm R K ((I₀ : FractionalIdeal S⁰ L) / (J₀ : FractionalIdeal S⁰ L)) =
      (Ideal.relNorm R I₀ : FractionalIdeal R⁰ K) /
        (Ideal.relNorm R J₀ : FractionalIdeal R⁰ K) := by
  rw [map_div₀, relNorm_coeIdeal, relNorm_coeIdeal]

/-- The relative norm of a fractional ideal vanishes if and only if the fractional ideal is zero. -/
@[grind =]
theorem relNorm_eq_zero_iff {I : FractionalIdeal S⁰ L} :
    relNorm R K I = 0 ↔ I = 0 :=
  map_eq_zero (relNorm R K)

/-- The relative norm of a fractional ideal is nonzero if and only if the fractional ideal is
nonzero. -/
theorem relNorm_ne_zero_iff {I : FractionalIdeal S⁰ L} :
    relNorm R K I ≠ 0 ↔ I ≠ 0 :=
  relNorm_eq_zero_iff.not

/-- The relative norm of a fractional ideal is strictly positive in the fractional-ideal lattice if
and only if the fractional ideal is strictly positive. -/
@[simp]
theorem relNorm_pos_iff {I : FractionalIdeal S⁰ L} :
    0 < relNorm R K I ↔ 0 < I := by
  rw [pos_iff_ne_zero, pos_iff_ne_zero, relNorm_ne_zero_iff]

/-- Inclusion monotonicity of `PaperLib.FractionalIdeal.relNorm`: if $I \subseteq J$ in
$\mathcal{F}(S, L)$, then $\mathrm{N}_{S/R}(I) \subseteq \mathrm{N}_{S/R}(J)$ in
$\mathcal{F}(R, K)$. -/
@[gcongr, mono]
theorem relNorm_mono {I J : FractionalIdeal S⁰ L} (h : I ≤ J) :
    relNorm R K I ≤ relNorm R K J := by
  let c : FractionalIdeal S⁰ L :=
    spanSingleton S⁰ (algebraMap S L (I.den : S)) *
      spanSingleton S⁰ (algebraMap S L (J.den : S))
  have hcI : c * I = ((Ideal.span {(J.den : S)} * I.num : Ideal S) : FractionalIdeal S⁰ L) := by
    rw [coeIdeal_mul, coeIdeal_span_singleton, show c * I =
      spanSingleton S⁰ (algebraMap S L (J.den : S)) *
        (spanSingleton S⁰ (algebraMap S L (I.den : S)) * I) by ring, den_mul_self_eq_num']
  have hcJ : c * J = ((Ideal.span {(I.den : S)} * J.num : Ideal S) : FractionalIdeal S⁰ L) := by
    rw [coeIdeal_mul, coeIdeal_span_singleton, show c * J =
      spanSingleton S⁰ (algebraMap S L (I.den : S)) *
        (spanSingleton S⁰ (algebraMap S L (J.den : S)) * J) by ring, den_mul_self_eq_num']
  have hle : Ideal.span {(J.den : S)} * I.num ≤ Ideal.span {(I.den : S)} * J.num := by
    rw [← coeIdeal_le_coeIdeal L, ← hcI, ← hcJ]
    exact mul_right_mono h
  have hrel : relNorm R K c * relNorm R K I ≤ relNorm R K c * relNorm R K J := by
    rw [← map_mul, ← map_mul, hcI, hcJ, relNorm_coeIdeal, relNorm_coeIdeal, coeIdeal_le_coeIdeal]
    exact Ideal.relNorm_mono R hle
  have hc0 : relNorm R K c ≠ 0 := by
    rw [ne_eq, relNorm_eq_zero_iff]
    exact mul_ne_zero
      (by simp [nonZeroDivisors.coe_ne_zero]) (by simp [nonZeroDivisors.coe_ne_zero])
  have hinv : (relNorm R K c)⁻¹ * (relNorm R K c * relNorm R K I) ≤
      (relNorm R K c)⁻¹ * (relNorm R K c * relNorm R K J) := mul_right_mono hrel
  rwa [inv_mul_cancel_left₀ hc0, inv_mul_cancel_left₀ hc0] at hinv

/-- Integrality preservation: if $I \subseteq S$ in $\mathcal{F}(S, L)$, then
$\mathrm{N}_{S/R}(I) \subseteq R$ in $\mathcal{F}(R, K)$. -/
theorem relNorm_le_one_of_le_one {I : FractionalIdeal S⁰ L} (hI : I ≤ 1) :
    relNorm R K I ≤ 1 :=
  map_one (relNorm R K (S := S) (L := L)) ▸ relNorm_mono hI

/-- Anti-integrality preservation: if $S \subseteq I$ in $\mathcal{F}(S, L)$, then
$R \subseteq \mathrm{N}_{S/R}(I)$ in $\mathcal{F}(R, K)$. -/
theorem one_le_relNorm_of_one_le {I : FractionalIdeal S⁰ L} (hI : 1 ≤ I) :
    1 ≤ relNorm R K I :=
  map_one (relNorm R K (S := S) (L := L)) ▸ relNorm_mono hI

end Definition

section Principal

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra K L] [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L]

/-- Under a compatible scalar tower $R \to K \to L$ and $R \to S \to L$, the relative norm of a
principal fractional ideal $x S$ is the principal fractional ideal generated by the field norm
$\mathrm{N}_{L/K}(x)$. -/
@[simp, grind =]
theorem relNorm_spanSingleton (x : L) :
    relNorm R K (spanSingleton S⁰ x) = spanSingleton R⁰ (Algebra.norm K x) := by
  have : IsIntegralClosure S R L := IsIntegralClosure.of_isIntegrallyClosed S R L
  have : FiniteDimensional K L := Module.Finite.of_isLocalization R S R⁰
  obtain ⟨d, ⟨s, hs⟩⟩ := IsLocalization.exists_integer_multiple S⁰ x
  have hmul : spanSingleton S⁰ (algebraMap S L (d : S)) * spanSingleton S⁰ x =
      (Ideal.span {s} : FractionalIdeal S⁰ L) := by
    rw [coeIdeal_span_singleton, ← map_mul, ← Algebra.smul_def, ← hs]
  rw [relNorm_eq_of_spanSingleton_mul d (Ideal.span {s}) hmul, Ideal.relNorm_singleton,
    coeIdeal_span_singleton, coeIdeal_span_singleton, spanSingleton_div_spanSingleton,
    Algebra.algebraMap_intNorm (L := L), Algebra.algebraMap_intNorm (L := L), hs,
    Algebra.smul_def, map_mul, mul_div_cancel_left₀]
  rw [ne_eq, Algebra.norm_eq_zero_iff, IsFractionRing.to_map_eq_zero_iff]
  exact nonZeroDivisors.coe_ne_zero d

/-- On invertible principal fractional ideals, the unit map induced by
`PaperLib.FractionalIdeal.relNorm` intertwines `toPrincipalIdeal` with the unit map induced by
`Algebra.norm K`. -/
theorem map_relNorm_toPrincipalIdeal (u : Lˣ) :
    Units.map (relNorm R K).toMonoidHom (toPrincipalIdeal S L u) =
      toPrincipalIdeal R K (Units.map (Algebra.norm K) u) := by
  refine Units.ext ?_
  rw [Units.coe_map, coe_toPrincipalIdeal, coe_toPrincipalIdeal, Units.coe_map]
  exact relNorm_spanSingleton (R := R) (K := K) (u : L)

end Principal

section EquivAndTower

variable {R S S' T : Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  [CommRing S'] [IsDedekindDomain S'] [Algebra R S'] [Module.Finite R S']
  [Module.IsTorsionFree R S']
  [CommRing T] [IsDedekindDomain T] [Algebra R T] [Algebra T S] [IsScalarTower R T S]
  [Module.Finite R T] [Module.Finite T S] [Module.IsTorsionFree R T] [Module.IsTorsionFree T S]
  {K K' M L L' : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field K'] [Algebra R K'] [IsFractionRing R K']
  [Field M] [Algebra T M] [IsFractionRing T M]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Field L'] [Algebra S' L'] [IsFractionRing S' L']

/-- Invariance of `PaperLib.FractionalIdeal.relNorm` under an $R$-algebra isomorphism
$\sigma : S \simeq_R S'$ transported to fraction fields via
`FractionalIdeal.ringEquivOfRingEquiv`. -/
@[simp]
theorem relNorm_ringEquivOfRingEquiv (σ : S ≃ₐ[R] S') (I : FractionalIdeal S⁰ L) :
    relNorm R K (ringEquivOfRingEquiv L L' σ.toRingEquiv I) = relNorm R K I := by
  nth_rw 1 [eq_num_div_span_den I]
  rw [map_div₀, map_div₀, ringEquivOfRingEquiv_coeIdeal, ringEquivOfRingEquiv_coeIdeal,
    relNorm_coeIdeal, relNorm_coeIdeal]
  have hmap (J : Ideal S) :
      Ideal.map (σ.toRingEquiv : S →+* S') J = Ideal.map (σ : S →+* S') J :=
    congrArg (Ideal.map · J) (RingHom.ext fun _ ↦ rfl)
  rw [hmap, hmap, Ideal.relNorm_map_algEquiv, Ideal.relNorm_map_algEquiv,
    ← relNorm_coeIdeal (L := L), ← relNorm_coeIdeal (L := L), ← map_div₀, ← eq_num_div_span_den]

/-- Compatibility of `PaperLib.FractionalIdeal.relNorm` with `FractionalIdeal.canonicalEquiv` when
changing the target fraction field of $R$. -/
@[simp]
theorem canonicalEquiv_relNorm (I : FractionalIdeal S⁰ L) :
    canonicalEquiv R⁰ K K' (relNorm R K I) = relNorm R K' I := by
  rw [eq_num_div_span_den I, map_div₀, map_div₀, map_div₀, relNorm_coeIdeal, relNorm_coeIdeal,
    relNorm_coeIdeal, relNorm_coeIdeal, canonicalEquiv_coeIdeal, canonicalEquiv_coeIdeal]

/-- Transitivity of `PaperLib.FractionalIdeal.relNorm` in a tower $R \to T \to S$ of module-finite
torsion-free extensions of Dedekind domains: $\mathrm{N}_{T/R}(\mathrm{N}_{S/T}(I)) =
\mathrm{N}_{S/R}(I)$. -/
theorem relNorm_relNorm (I : FractionalIdeal S⁰ L) :
    relNorm R K (relNorm T M I) = relNorm R K I := by
  nth_rw 1 [eq_num_div_span_den I]
  rw [map_div₀, map_div₀, relNorm_coeIdeal, relNorm_coeIdeal, relNorm_coeIdeal, relNorm_coeIdeal,
    Ideal.relNorm_relNorm, Ideal.relNorm_relNorm, ← relNorm_coeIdeal (L := L),
    ← relNorm_coeIdeal (L := L), ← map_div₀, ← eq_num_div_span_den]

variable (R) (T) (S) (K) (M) (L) in
/-- Bundled homomorphism form of tower transitivity for `PaperLib.FractionalIdeal.relNorm`. -/
theorem relNorm_comp :
    (relNorm R K (S := T) (L := M)).comp (relNorm T M (S := S) (L := L)) =
      relNorm R K (S := S) (L := L) :=
  MonoidWithZeroHom.ext fun I ↦ relNorm_relNorm (T := T) (M := M) I

end EquivAndTower

section ExtendedAndCount

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

/-- **Extension-norm identity (`extended` form)**: extending a fractional ideal
$I \in \mathcal{F}(R, K)$ to $\mathcal{F}(S, L)$ along `algebraMap R S` and taking its relative norm
down to $\mathcal{F}(R, K)$ raises $I$ to the power $\mathrm{rk}_R(S) = \mathrm{finrank}_R(S)$,
including $I = 0$. -/
@[simp, grind =]
theorem relNorm_extended {hf : R⁰ ≤ Submonoid.comap (algebraMap R S) S⁰}
    (I : FractionalIdeal R⁰ K) :
    relNorm R K (extended L hf I) = I ^ Module.finrank R S := by
  have hrank : Module.finrank R S ≠ 0 := by
    let _ := FractionRing.liftAlgebra R (FractionRing S)
    have : FiniteDimensional (FractionRing R) (FractionRing S) :=
      Module.Finite.of_isLocalization R S R⁰
    rw [← IsFractionRing.finrank_eq R (FractionRing R) S (FractionRing S)]
    exact Module.finrank_pos.ne'
  by_cases hI : I = 0
  · rw [hI, extended_zero, map_zero, zero_pow hrank]
  rw [eq_num_div_span_den I, ← extendedHom'_apply, map_div₀, extendedHom'_apply, extendedHom'_apply,
    extended_coeIdeal_eq_map, extended_coeIdeal_eq_map, map_div₀, relNorm_coeIdeal,
    relNorm_coeIdeal, Ideal.relNorm_algebraMap, Ideal.relNorm_algebraMap, coeIdeal_pow,
    coeIdeal_pow, ← div_pow, ← eq_num_div_span_den]

/-- **Extension-norm identity (`extendedHom` form)**: extending a fractional ideal
$I \in \mathcal{F}(R, K)$ via `extendedHom L S` and taking its relative norm down to
$\mathcal{F}(R, K)$ raises $I$ to the power $\mathrm{finrank}_R(S)$, including $I = 0$. -/
@[grind =]
theorem relNorm_extendedHom (I : FractionalIdeal R⁰ K) :
    relNorm R K (extendedHom L S I) = I ^ Module.finrank R S :=
  relNorm_extended I

variable (R) (S) (K) (L) in
/-- Bundled `MonoidWithZeroHom` form of the extension-norm identity
$\mathrm{N}_{S/R} \circ \mathrm{ext}_{S/R} = (\cdot)^{\mathrm{finrank}_R(S)}$. -/
theorem relNorm_comp_extendedHom :
    (relNorm R K).comp
        (extendedHom L S : FractionalIdeal R⁰ K →+* FractionalIdeal S⁰ L).toMonoidWithZeroHom =
      { toFun := fun I ↦ I ^ Module.finrank R S
        map_zero' := by
          have hrank : Module.finrank R S ≠ 0 := by
            let _ := FractionRing.liftAlgebra R (FractionRing S)
            have : FiniteDimensional (FractionRing R) (FractionRing S) :=
              Module.Finite.of_isLocalization R S R⁰
            rw [← IsFractionRing.finrank_eq R (FractionRing R) S (FractionRing S)]
            exact Module.finrank_pos.ne'
          exact zero_pow hrank
        map_one' := one_pow _
        map_mul' := fun I J ↦ mul_pow I J _ } := by
  refine MonoidWithZeroHom.ext fun I ↦ ?_
  rw [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom,
    MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  exact relNorm_extendedHom (R := R) (S := S) (K := K) (L := L) I

/-- Only finitely many height-one primes of $S$ contract to a given height-one prime $v$ of $R$. -/
theorem finite_under_eq (v : HeightOneSpectrum R) :
    {w : HeightOneSpectrum S | w.under R = v}.Finite := by
  refine (HeightOneSpectrum.primesAbove_finite R S (Set.finite_singleton v)).subset fun w hw ↦ ?_
  rw [HeightOneSpectrum.mem_primesAbove_iff, Set.mem_singleton_iff]
  exact hw

attribute [local instance] FractionRing.liftAlgebra in
/-- For height-one primes $v$ of $R$ and $w$ of $S$ under a separable fraction-field extension, the
multiplicity of $v$ in $\mathrm{N}_{S/R}(w)$ equals the residue inertia degree $f(w/v)$ when $w$
lies over $v$, and $0$ otherwise. -/
theorem count_relNorm_prime [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (v : HeightOneSpectrum R) (w : HeightOneSpectrum S) [Decidable (w.under R = v)] :
    count K v (relNorm R K (w.asIdeal : FractionalIdeal S⁰ L)) =
      if w.under R = v then (w.asIdeal.inertiaDeg R : ℤ) else 0 := by
  classical
  have hmax_w : w.asIdeal.IsMaximal := w.isMaximal
  have hmax_u : (w.under R).asIdeal.IsMaximal := (w.under R).isMaximal
  rw [relNorm_coeIdeal, Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under R).asIdeal,
    coeIdeal_pow, count_pow, count_maximal]
  split_ifs with h <;> simp

attribute [local instance] FractionRing.liftAlgebra in
/-- **Prime multiplicity formula for relative norms (`Finset.sum` form)**: under separability of
fraction fields, for every fractional ideal $I \in \mathcal{F}(S, L)$ (including $I = 0$) and every
height-one prime $v$ of $R$, $\mathrm{ord}_v(\mathrm{N}_{S/R}(I))$ is the finite sum over primes
$w$ above $v$ of $f(w/v)\,\mathrm{ord}_w(I)$. -/
theorem count_relNorm_eq_sum [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (I : FractionalIdeal S⁰ L) (v : HeightOneSpectrum R) :
    count K v (relNorm R K I) =
      ∑ w ∈ (finite_under_eq (S := S) v).toFinset,
        (w.asIdeal.inertiaDeg R : ℤ) * count L w I := by
  classical
  set hfin := finite_under_eq (S := S) v
  by_cases hI0 : I = 0
  · simp [hI0, count_zero]
  obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr hI0
  let N := Units.map (relNorm R K (S := S) (L := L)).toMonoidHom
  have hprime (w : HeightOneSpectrum S) (n : ℤ) :
      count K v (N (w.unitOfPrime L ^ n) : FractionalIdeal R⁰ K) =
        ∑ q ∈ hfin.toFinset,
          (q.asIdeal.inertiaDeg R : ℤ) *
            count L q (w.unitOfPrime L ^ n : (FractionalIdeal S⁰ L)ˣ) := by
    simp only [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map,
      HeightOneSpectrum.coe_unitOfPrime, count_zpow, N]
    change n * count K v (relNorm R K (w.asIdeal : FractionalIdeal S⁰ L)) = _
    rw [count_relNorm_prime]
    simp_rw [count_maximal]
    split_ifs with hw
    · have hmem : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr hw
      rw [Finset.sum_eq_single w (fun q _ hqw ↦ by simp [hqw.symm])
        (fun habs ↦ absurd hmem habs)]
      simp [mul_comm]
    · rw [mul_zero, eq_comm]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqv : q.under R = v := hfin.mem_toFinset.mp hq
      have hqw : w ≠ q := fun heq ↦ hw (heq ▸ hqv)
      simp [hqw]
  have hu := finprod_unitOfPrime_zpow_count u
  have h : count K v (N (∏ᶠ w : HeightOneSpectrum S,
        w.unitOfPrime L ^ count L w (u : FractionalIdeal S⁰ L)) : FractionalIdeal R⁰ K) =
      ∑ q ∈ hfin.toFinset, (q.asIdeal.inertiaDeg R : ℤ) *
        count L q (∏ᶠ w : HeightOneSpectrum S,
          w.unitOfPrime L ^ count L w (u : FractionalIdeal S⁰ L) : (FractionalIdeal S⁰ L)ˣ) := by
    apply finprod_induction (fun J : (FractionalIdeal S⁰ L)ˣ ↦
      count K v (N J : FractionalIdeal R⁰ K) =
        ∑ q ∈ hfin.toFinset, (q.asIdeal.inertiaDeg R : ℤ) *
          count L q (J : FractionalIdeal S⁰ L))
    · simp [count_one]
    · intro a b ha hb
      simp only [map_mul, Units.val_mul, count_mul _ _ (Units.ne_zero _) (Units.ne_zero _),
        ha, hb, ← Finset.sum_add_distrib, mul_add]
    · intro w
      exact hprime w _
  rwa [← hu] at h

attribute [local instance] FractionRing.liftAlgebra in
/-- **Prime multiplicity formula for relative norms (`finsum` form)**: under separability of
fraction fields, for every fractional ideal $I \in \mathcal{F}(S, L)$ (including $I = 0$) and every
height-one prime $v$ of $R$,
$\mathrm{ord}_v(\mathrm{N}_{S/R}(I)) = \sum_{w \cap R = v} f(w/v)\,\mathrm{ord}_w(I)$. -/
theorem count_relNorm [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (I : FractionalIdeal S⁰ L) (v : HeightOneSpectrum R) :
    count K v (relNorm R K I) =
      ∑ᶠ (w : HeightOneSpectrum S) (_ : w.under R = v),
        (w.asIdeal.inertiaDeg R : ℤ) * count L w I := by
  have hsum :
      (∑ᶠ (w : HeightOneSpectrum S) (_ : w.under R = v),
        (w.asIdeal.inertiaDeg R : ℤ) * count L w I) =
      ∑ w ∈ (finite_under_eq (S := S) v).toFinset,
        (w.asIdeal.inertiaDeg R : ℤ) * count L w I :=
    finsum_mem_eq_finite_toFinset_sum
      (fun w : HeightOneSpectrum S ↦ (w.asIdeal.inertiaDeg R : ℤ) * count L w I)
      (finite_under_eq (S := S) v)
  rw [hsum, count_relNorm_eq_sum]

end ExtendedAndCount

section AbsNormAndInt

private lemma absNorm_eq_num_div_span_den {A F : Type*} [CommRing A] [IsDedekindDomain A]
    [Module.Free ℤ A] [Module.Finite ℤ A] [Field F] [Algebra A F] [IsFractionRing A F]
    (I : FractionalIdeal A⁰ F) :
    FractionalIdeal.absNorm I =
      (Ideal.absNorm I.num : ℚ) / (Ideal.absNorm (Ideal.span {(I.den : A)}) : ℚ) := by
  have h := congrArg FractionalIdeal.absNorm (eq_num_div_span_den I)
  rw [map_div₀, coeIdeal_absNorm, coeIdeal_absNorm] at h
  exact h

/-- When $R$ and $S$ are finite free $\mathbb{Z}$-modules, the absolute fractional-ideal norm is
invariant under `PaperLib.FractionalIdeal.relNorm`:
$\mathrm{N}_{\mathrm{abs}}(\mathrm{N}_{S/R}(I)) = \mathrm{N}_{\mathrm{abs}}(I)$. -/
@[simp]
theorem absNorm_relNorm {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra S L] [IsFractionRing S L]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Module.Free ℤ S] [Module.Finite ℤ S]
    (I : FractionalIdeal S⁰ L) :
    FractionalIdeal.absNorm (relNorm R K I) = FractionalIdeal.absNorm I := by
  have h1 : FractionalIdeal.absNorm (relNorm R K I) =
      (Ideal.absNorm I.num : ℚ) / (Ideal.absNorm (Ideal.span {(I.den : S)}) : ℚ) := by
    have hdiv := congrArg (fun J ↦ FractionalIdeal.absNorm (relNorm R K J)) (eq_num_div_span_den I)
    rw [map_div₀, map_div₀, relNorm_coeIdeal, relNorm_coeIdeal,
      coeIdeal_absNorm, coeIdeal_absNorm, Ideal.absNorm_relNorm, Ideal.absNorm_relNorm] at hdiv
    exact hdiv
  exact h1.trans (absNorm_eq_num_div_span_den I).symm

/-- Over $R = \mathbb{Z}$ and $K = \mathbb{Q}$, the relative norm of a fractional ideal $I$ of a
finite free $\mathbb{Z}$-extension $S$ is the principal fractional ideal generated by
`FractionalIdeal.absNorm I`. -/
theorem relNorm_int {S L : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.Free ℤ S] [Module.Finite ℤ S] [Field L] [Algebra S L] [IsFractionRing S L]
    (I : FractionalIdeal S⁰ L) :
    relNorm ℤ ℚ I = spanSingleton ℤ⁰ (FractionalIdeal.absNorm I) := by
  have h1 : relNorm ℤ ℚ I =
      spanSingleton ℤ⁰ ((Ideal.absNorm I.num : ℚ) /
        (Ideal.absNorm (Ideal.span {(I.den : S)}) : ℚ)) := by
    have hdiv := congrArg (relNorm ℤ ℚ) (eq_num_div_span_den I)
    rw [map_div₀, relNorm_coeIdeal, relNorm_coeIdeal, Ideal.relNorm_int, Ideal.relNorm_int,
      coeIdeal_span_singleton, coeIdeal_span_singleton, spanSingleton_div_spanSingleton] at hdiv
    simpa only [algebraMap_int_eq, eq_intCast, Int.cast_natCast] using hdiv
  rw [h1, absNorm_eq_num_div_span_den]

end AbsNormAndInt

end FractionalIdeal

namespace ClassGroup

open _root_.ClassGroup

section Bridge

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

private lemma mk_units_relNorm_fractionRing (uF : (FractionalIdeal S⁰ (FractionRing S))ˣ) :
    ClassGroup.mk (FractionRing R)
      (Units.map (FractionalIdeal.relNorm R (FractionRing R)
        (L := FractionRing S)).toMonoidHom uF) =
      ClassGroup.relNorm R (ClassGroup.mk (FractionRing S) uF) := by
  let d : S⁰ := uF.val.den
  let J : (Ideal S)⁰ :=
    ⟨ClassGroup.integralRep uF.val, ClassGroup.integralRep_mem_nonZeroDivisors uF.ne_zero⟩
  have hd_ne : algebraMap S (FractionRing S) (d : S) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  let ud : (FractionalIdeal S⁰ (FractionRing S))ˣ :=
    toPrincipalIdeal S (FractionRing S) (Units.mk0 _ hd_ne)
  have huF_eq : ud * uF = FractionalIdeal.mk0 (FractionRing S) J := by
    refine Units.ext ?_
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.coe_mk0]
    exact FractionalIdeal.den_mul_self_eq_num' S⁰ (FractionRing S) uF.val
  rw [← ClassGroup.mk0_integralRep uF, ClassGroup.relNorm_mk0,
    ← ClassGroup.mk_mk0 (FractionRing R)]
  let _ := FractionRing.liftAlgebra R (FractionRing S)
  let _ := FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  have hnorm_ud :
      Units.map (FractionalIdeal.relNorm R (FractionRing R)
        (L := FractionRing S)).toMonoidHom ud =
      toPrincipalIdeal R (FractionRing R)
        (Units.map (Algebra.norm (FractionRing R)) (Units.mk0 _ hd_ne)) :=
    FractionalIdeal.map_relNorm_toPrincipalIdeal (Units.mk0 _ hd_ne)
  have hnorm_J :
      Units.map (FractionalIdeal.relNorm R (FractionRing R) (L := FractionRing S)).toMonoidHom
        (FractionalIdeal.mk0 (FractionRing S) J) =
      FractionalIdeal.mk0 (FractionRing R) (Ideal.relNorm0 R J) := by
    refine Units.ext ?_
    rw [Units.coe_map, FractionalIdeal.coe_toMonoidHom_relNorm, FractionalIdeal.coe_mk0,
      FractionalIdeal.coe_mk0, FractionalIdeal.relNorm_coeIdeal, Ideal.coe_relNorm0]
  have hmul_norm := congrArg
    (Units.map (FractionalIdeal.relNorm R (FractionRing R)
      (L := FractionRing S)).toMonoidHom) huF_eq
  rw [map_mul, hnorm_ud, hnorm_J] at hmul_norm
  rw [ClassGroup.mk_eq_mk]
  exact ⟨Units.map (Algebra.norm (FractionRing R)) (Units.mk0 _ hd_ne),
    by rw [mul_comm, hmul_norm]⟩

/-- **Bridge between `PaperLib.FractionalIdeal.relNorm` and `TauCeti`'s `ClassGroup.relNorm`**:
mapping an invertible fractional ideal $u \in \mathcal{F}(S, L)^\times$ by
`PaperLib.FractionalIdeal.relNorm R K` and passing to `ClassGroup R` agrees with applying
`ClassGroup.relNorm R` to `ClassGroup.mk L u`. -/
@[simp]
theorem mk_units_relNorm (u : (FractionalIdeal S⁰ L)ˣ) :
    ClassGroup.mk K (Units.map (FractionalIdeal.relNorm R K (L := L)).toMonoidHom u) =
      ClassGroup.relNorm R (ClassGroup.mk L u) := by
  let uF : (FractionalIdeal S⁰ (FractionRing S))ˣ :=
    Units.map (↑(FractionalIdeal.canonicalEquiv S⁰ L (FractionRing S))) u
  have hrel_uF : Units.map (↑(FractionalIdeal.canonicalEquiv R⁰ K (FractionRing R)))
      (Units.map (FractionalIdeal.relNorm R K (L := L)).toMonoidHom u) =
      Units.map (FractionalIdeal.relNorm R (FractionRing R)
        (L := FractionRing S)).toMonoidHom uF := by
    refine Units.ext ?_
    simp only [Units.coe_map, MonoidHom.coe_ofClass, FractionalIdeal.coe_toMonoidHom_relNorm, uF]
    rw [FractionalIdeal.canonicalEquiv_relNorm,
      FractionalIdeal.canonicalEquiv_eq_ringEquivOfRingEquiv]
    exact (FractionalIdeal.relNorm_ringEquivOfRingEquiv
      (AlgEquiv.refl : S ≃ₐ[R] S) (u : FractionalIdeal S⁰ L)).symm
  calc
    ClassGroup.mk K (Units.map (FractionalIdeal.relNorm R K (L := L)).toMonoidHom u)
      = ClassGroup.mk (FractionRing R)
          (Units.map (↑(FractionalIdeal.canonicalEquiv R⁰ K (FractionRing R)))
            (Units.map (FractionalIdeal.relNorm R K (L := L)).toMonoidHom u)) :=
        (ClassGroup.mk_canonicalEquiv K (FractionRing R) _).symm
    _ = ClassGroup.mk (FractionRing R)
          (Units.map (FractionalIdeal.relNorm R (FractionRing R)
            (L := FractionRing S)).toMonoidHom uF) := by
        rw [hrel_uF]
    _ = ClassGroup.relNorm R (ClassGroup.mk (FractionRing S) uF) :=
        mk_units_relNorm_fractionRing uF
    _ = ClassGroup.relNorm R (ClassGroup.mk L u) := by
        rw [ClassGroup.mk_canonicalEquiv L (FractionRing S) u]

variable (K) in
/-- Symmetric computation rule expressing `ClassGroup.relNorm R (ClassGroup.mk L u)` via
`PaperLib.FractionalIdeal.relNorm R K`. -/
theorem relNorm_mk (u : (FractionalIdeal S⁰ L)ˣ) :
    ClassGroup.relNorm R (ClassGroup.mk L u) =
      ClassGroup.mk K (Units.map (FractionalIdeal.relNorm R K (L := L)).toMonoidHom u) :=
  (mk_units_relNorm u).symm

end Bridge

end ClassGroup

namespace GaussianInt

open _root_.GaussianInt

/-- The canonical $\mathbb{Z}$-basis $(1, i)$ of the Gaussian integers $\mathbb{Z}[i]$. -/
noncomputable def basisInt : Basis (Fin 2) ℤ GaussianInt :=
  Basis.ofEquivFun
    { toFun z := ![z.re, z.im]
      invFun f := ⟨f 0, f 1⟩
      left_inv z := by ext <;> simp
      right_inv f := by ext j; fin_cases j <;> simp
      map_add' x y := by ext j; fin_cases j <;> simp
      map_smul' r x := by ext j; fin_cases j <;> simp }

/-- The zeroth vector of `PaperLib.GaussianInt.basisInt` is $1$. -/
@[simp]
theorem basisInt_zero : basisInt 0 = 1 := by
  ext <;> simp [basisInt]

/-- The first vector of `PaperLib.GaussianInt.basisInt` is $i = \langle 0, 1 \rangle$. -/
@[simp]
theorem basisInt_one : basisInt 1 = ⟨0, 1⟩ := by
  ext <;> simp [basisInt]

/-- The zeroth coordinate of $z \in \mathbb{Z}[i]$ in `PaperLib.GaussianInt.basisInt`
is $z_{\mathrm{re}}$. -/
@[simp]
theorem repr_basisInt_zero (z : GaussianInt) : basisInt.repr z 0 = z.re := by
  simp [basisInt]

/-- The first coordinate of $z \in \mathbb{Z}[i]$ in `PaperLib.GaussianInt.basisInt` is
$z_{\mathrm{im}}$. -/
@[simp]
theorem repr_basisInt_one (z : GaussianInt) : basisInt.repr z 1 = z.im := by
  simp [basisInt]

/-- The Gaussian integers $\mathbb{Z}[i]$ form a free $\mathbb{Z}$-module of rank $2$. -/
scoped instance instModuleFreeInt : Module.Free ℤ GaussianInt :=
  Module.Free.of_basis basisInt

/-- The Gaussian integers $\mathbb{Z}[i]$ form a finitely generated $\mathbb{Z}$-module. -/
scoped instance instModuleFiniteInt : Module.Finite ℤ GaussianInt :=
  Module.Finite.of_basis basisInt

/-- The integral algebra norm $\mathrm{N}_{\mathbb{Z}[i]/\mathbb{Z}}(z)$ coincides with
$z.\mathrm{norm} = z_{\mathrm{re}}^2 + z_{\mathrm{im}}^2$. -/
@[simp]
theorem intNorm_eq_norm (z : GaussianInt) :
    Algebra.intNorm ℤ GaussianInt z = z.norm := by
  rw [Algebra.intNorm_eq_norm, Algebra.norm_eq_matrix_det basisInt, Matrix.det_fin_two]
  have hz1 : z * ⟨0, 1⟩ = ⟨-z.im, z.re⟩ := by ext <;> simp
  simp only [Algebra.leftMulMatrix_eq_repr_mul, basisInt_zero, basisInt_one, mul_one, hz1,
    repr_basisInt_zero, repr_basisInt_one]
  rw [Zsqrtd.norm_def]
  ring

/-- Concrete evaluation on $\mathbb{Z}[i]$: the relative norm down to $\mathcal{F}(\mathbb{Z},
\mathbb{Q})$ of the principal fractional ideal generated by $1 + i$ is $2\mathbb{Z}$. -/
theorem relNorm_spanSingleton_one_add_i :
    FractionalIdeal.relNorm ℤ ℚ
      (FractionalIdeal.spanSingleton GaussianInt⁰
        (algebraMap GaussianInt (FractionRing GaussianInt) ⟨1, 1⟩)) =
      FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ) := by
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.relNorm_coeIdeal,
    Ideal.relNorm_singleton, intNorm_eq_norm,
    show (⟨1, 1⟩ : GaussianInt).norm = 2 by decide, FractionalIdeal.coeIdeal_span_singleton]
  simp

/-- Concrete evaluation on $\mathbb{Z}[i]$: the relative norm of the inverse fractional ideal
$((1 + i)\mathbb{Z}[i])^{-1}$ is the non-integral fractional ideal $\frac{1}{2}\mathbb{Z}$. -/
theorem relNorm_spanSingleton_one_add_i_inv :
    FractionalIdeal.relNorm ℤ ℚ
      ((FractionalIdeal.spanSingleton GaussianInt⁰
        (algebraMap GaussianInt (FractionRing GaussianInt) ⟨1, 1⟩))⁻¹) =
      FractionalIdeal.spanSingleton ℤ⁰ (2⁻¹ : ℚ) := by
  have hx : algebraMap GaussianInt (FractionRing GaussianInt) (⟨1, 1⟩ : GaussianInt) ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff]
    decide
  apply mul_left_cancel₀ (a := FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ)) (by simp)
  rw [← relNorm_spanSingleton_one_add_i, ← map_mul, FractionalIdeal.spanSingleton_inv,
    ← map_mul, mul_inv_cancel₀ hx, map_one, map_one, relNorm_spanSingleton_one_add_i,
    ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]

/-- Concrete evaluation on $\mathbb{Z}[i]$: the relative norm of the principal fractional ideal
generated by $(1 + i)^{-1}$ in $\mathrm{Frac}(\mathbb{Z}[i])$ is $\frac{1}{2}\mathbb{Z}$. -/
theorem relNorm_spanSingleton_inv_one_add_i :
    FractionalIdeal.relNorm ℤ ℚ
      (FractionalIdeal.spanSingleton GaussianInt⁰
        ((algebraMap GaussianInt (FractionRing GaussianInt) ⟨1, 1⟩)⁻¹)) =
      FractionalIdeal.spanSingleton ℤ⁰ (2⁻¹ : ℚ) := by
  rw [← FractionalIdeal.spanSingleton_inv, relNorm_spanSingleton_one_add_i_inv]

/-- The norm $2\mathbb{Z}$ of $(1 + i)\mathbb{Z}[i]$ is a proper nontrivial integral ideal strictly
contained in $\mathbb{Z}$. -/
theorem spanSingleton_two_rat_lt_one :
    FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ) < (1 : FractionalIdeal ℤ⁰ ℚ) := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [FractionalIdeal.spanSingleton_le_iff_mem]
    exact (FractionalIdeal.mem_one_iff ℤ⁰).mpr ⟨2, by simp⟩
  · intro h
    have h1 : (1 : ℚ) ∈ FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ) :=
      h.symm ▸ FractionalIdeal.one_mem_one ℤ⁰
    obtain ⟨n, hn⟩ := (FractionalIdeal.mem_spanSingleton ℤ⁰).mp h1
    have hn' : (n : ℚ) * 2 = 1 := by simpa [Algebra.smul_def] using hn
    have hn_int : n * 2 = 1 := by exact_mod_cast hn'
    omega

/-- The norm $\frac{1}{2}\mathbb{Z}$ of $((1 + i)\mathbb{Z}[i])^{-1}$ strictly contains $\mathbb{Z}$
and is therefore genuinely fractional (non-integral). -/
theorem one_lt_spanSingleton_two_inv_rat :
    (1 : FractionalIdeal ℤ⁰ ℚ) < FractionalIdeal.spanSingleton ℤ⁰ (2⁻¹ : ℚ) := by
  have h2 : FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ) ≠ 0 := by simp
  have hlt := inv_strictAnti₀ (pos_iff_ne_zero.mpr h2) spanSingleton_two_rat_lt_one
  rwa [inv_one, FractionalIdeal.spanSingleton_inv] at hlt

/-- The Gaussian fractional ideals $(1 + i)\mathbb{Z}[i]$ and $((1 + i)\mathbb{Z}[i])^{-1}$ have
distinct, non-unit relative norms in $\mathcal{F}(\mathbb{Z}, \mathbb{Q})$. -/
theorem relNorm_one_add_i_ne_inv :
    FractionalIdeal.relNorm ℤ ℚ
      (FractionalIdeal.spanSingleton GaussianInt⁰
        (algebraMap GaussianInt (FractionRing GaussianInt) ⟨1, 1⟩)) ≠
    FractionalIdeal.relNorm ℤ ℚ
      ((FractionalIdeal.spanSingleton GaussianInt⁰
        (algebraMap GaussianInt (FractionRing GaussianInt) ⟨1, 1⟩))⁻¹) := by
  rw [relNorm_spanSingleton_one_add_i, relNorm_spanSingleton_one_add_i_inv]
  exact (spanSingleton_two_rat_lt_one.trans one_lt_spanSingleton_two_inv_rat).ne

end GaussianInt

end PaperLib
