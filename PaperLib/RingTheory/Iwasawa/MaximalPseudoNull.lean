module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import TauCeti.RingTheory.Iwasawa.Elementary

import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Maximal Pseudo-Null Submodules and Pseudo-Null-Free Modules

This module develops the theory of the maximal pseudo-null submodule $M_{\mathrm{pn}}$ of a module
$M$ over a commutative ring $A$ and the class of pseudo-null-free $A$-modules (modules containing
no nonzero pseudo-null submodule), extending `TauCeti.RingTheory.Iwasawa.PseudoNull`,
`TauCeti.RingTheory.Iwasawa.PseudoIsomorphism`, and `TauCeti.RingTheory.Iwasawa.Elementary`:

1. **Maximal pseudo-null submodule and pseudo-null-free modules**: definition of `maxPseudoNull A M`
   as the supremum of all pseudo-null submodules of $M$, the predicate mixin `IsPseudoNullFree A M`,
   the equivalence `maxPseudoNull A M = ⊥ ↔ IsPseudoNullFree A M`, linear functoriality
   `map_maxPseudoNull_le`, invariance under linear equivalences, product decomposition
   `maxPseudoNull_prod`, automatic pseudo-null-freeness in Krull dimension at most one, and torsion
   containment `maxPseudoNull A M ≤ Submodule.torsion A M` over integral domains.
2. **Noetherian elementwise calculus and canonical pseudo-null-free quotient**: over a Noetherian
   ring $A$, an element $x \in M$ lies in `maxPseudoNull A M` if and only if $A x$ is pseudo-null
   (equivalently, every prime ideal containing $\mathrm{Ann}_A(A x)$ has height at least two); when
   $M$ is finitely generated over $A$, `maxPseudoNull A M` is itself pseudo-null, equals the largest
   pseudo-null submodule of $M$, and its quotient map `M →ₗ[A] M ⧸ maxPseudoNull A M` is a
   pseudo-isomorphism onto a pseudo-null-free target.
3. **Categorical permanence, associated primes, primary cyclic blocks, and elementary modules**:
   permanence of `IsPseudoNullFree` under injective linear maps, submodules, binary and arbitrary
   products, finitely supported functions, linear map modules, and exact extensions; the Noetherian
   characterization `IsPseudoNullFree A M ↔ ∀ 𝔭 ∈ associatedPrimes A M, 𝔭.height ≤ 1`; and
   pseudo-null-freeness of prime quotients $A / \mathfrak{p}$ ($\mathrm{ht}(\mathfrak{p}) \le 1$),
   principal prime-power quotients $A / (\pi^n)$, and elementary Iwasawa modules
   `Elementary O ϖ r m F n` over a complete discrete valuation ring $O$.
4. **Canonical kernel identity, local dimension-two finiteness, and power-series separation
   witnesses**: for any pseudo-isomorphism $f : M \to N$ into a pseudo-null-free module,
   $\ker(f) = M_{\mathrm{pn}}$, so $f$ is injective if and only if $M$ is pseudo-null-free; over a
   two-dimensional Noetherian local ring with finite residue field, pseudo-null-freeness is the
   absence of nonzero finite submodules and `maxPseudoNull A M` is the largest finite submodule; and
   over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, explicit nontrivial positive and negative
   witnesses separate pseudo-null-free modules from modules with nontrivial codimension-two torsion.

## Main declarations

- `TauCeti.Iwasawa.maxPseudoNull`, `TauCeti.Iwasawa.IsPseudoNullFree`,
  `TauCeti.Iwasawa.isPseudoNullFree_iff`, `TauCeti.Iwasawa.maxPseudoNull_eq_bot_iff`,
  `TauCeti.Iwasawa.maxPseudoNull_eq_bot`
- `TauCeti.Iwasawa.map_maxPseudoNull_le`, `LinearEquiv.map_maxPseudoNull`,
  `LinearEquiv.isPseudoNullFree_iff`, `TauCeti.Iwasawa.maxPseudoNull_prod`,
  `TauCeti.Iwasawa.instIsPseudoNullFreeOfKrullDimLEOne`, `TauCeti.Iwasawa.maxPseudoNull_le_torsion`,
  `TauCeti.Iwasawa.instIsPseudoNullFreeOfIsTorsionFree`
- `TauCeti.Iwasawa.mem_maxPseudoNull_iff_span`,
  `TauCeti.Iwasawa.mem_maxPseudoNull_iff_annihilator`,
  `TauCeti.Iwasawa.mem_maxPseudoNull_tfae`, `TauCeti.Iwasawa.isPseudoNull_maxPseudoNull`,
  `TauCeti.Iwasawa.isPseudoNull_submodule_iff_le_maxPseudoNull`,
  `TauCeti.Iwasawa.isPseudoNull_iff_maxPseudoNull_eq_top`,
  `TauCeti.Iwasawa.isPseudoIsomorphism_mkQ_maxPseudoNull`,
  `TauCeti.Iwasawa.instIsPseudoNullFreeQuotientMaxPseudoNull`,
  `TauCeti.Iwasawa.maxPseudoNull_quotient_maxPseudoNull`
- `TauCeti.Iwasawa.IsPseudoNullFree.of_injective`, `TauCeti.Iwasawa.instIsPseudoNullFreeSubmodule`,
  `TauCeti.Iwasawa.instIsPseudoNullFreeProd`, `TauCeti.Iwasawa.instIsPseudoNullFreePi`,
  `TauCeti.Iwasawa.instIsPseudoNullFreeLinearMap`, `TauCeti.Iwasawa.IsPseudoNullFree.of_exact`
- `TauCeti.Iwasawa.isPseudoNullFree_iff_forall_associatedPrimes_height_le_one`,
  `TauCeti.Iwasawa.isPseudoNullFree_quotient_of_height_le_one`,
  `TauCeti.Iwasawa.isPseudoNullFree_quotient_span_singleton_pow`,
  `TauCeti.Iwasawa.isPseudoNullFree_quotient_span_prime_pow`,
  `TauCeti.Iwasawa.isPseudoNullFree_elementary`
- `TauCeti.Iwasawa.IsPseudoIsomorphism.injective_of_isPseudoNullFree`,
  `TauCeti.Iwasawa.IsPseudoIsomorphism.ker_eq_maxPseudoNull`,
  `TauCeti.Iwasawa.IsPseudoIsomorphism.injective_iff_isPseudoNullFree`
- `TauCeti.Iwasawa.isPseudoNullFree_iff_forall_submodule_finite_eq_bot`,
  `TauCeti.Iwasawa.finite_maxPseudoNull`,
  `TauCeti.Iwasawa.finite_submodule_iff_le_maxPseudoNull`
- `TauCeti.Iwasawa.isPseudoNullFree_padicPowerSeries_quotient_X`,
  `TauCeti.Iwasawa.isPseudoNullFree_padicPowerSeries_quotient_C_p`,
  `TauCeti.Iwasawa.isPseudoNullFree_padicPowerSeries_maximalIdeal`,
  `TauCeti.Iwasawa.not_isPseudoNullFree_padicPowerSeries_quotient_C_p_X`,
  `TauCeti.Iwasawa.not_isPseudoNullFree_padicPowerSeries_prod_witness`

## References

* Ming-Lun Hsieh, Bharathwaj Palvannan, *On the congruence ideal associated to $p$-adic families
  of Yoshida lifts*, arXiv:2505.09975 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.Iwasawa

open IsLocalRing

/-! ### Maximal pseudo-null submodule and pseudo-null-free modules -/

section Defs

/-- The *maximal pseudo-null submodule* (or *pseudo-null radical*) $M_{\mathrm{pn}}$ of an
$A$-module $M$, defined as the supremum of all $A$-submodules of $M$ that are pseudo-null over
$A$. -/
def maxPseudoNull (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M] :
    Submodule A M :=
  sSup {N : Submodule A M | IsPseudoNull A N}

/-- An $A$-module $M$ is *pseudo-null-free* if every pseudo-null $A$-submodule of $M$ is trivial
($N = \bot$). -/
class IsPseudoNullFree (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M] :
    Prop where
  /-- Every pseudo-null submodule of a pseudo-null-free module equals `⊥`. -/
  eq_bot_of_isPseudoNull (N : Submodule A M) : IsPseudoNull A N → N = ⊥

end Defs

section BasicCalculus

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Unfolding equation for `maxPseudoNull` as the supremum of pseudo-null submodules. -/
theorem maxPseudoNull_def :
    maxPseudoNull A M = sSup {P : Submodule A M | IsPseudoNull A P} := by
  rw [maxPseudoNull]

/-- Every pseudo-null $A$-submodule of $M$ is contained in `maxPseudoNull A M`. -/
theorem le_maxPseudoNull_of_isPseudoNull {P : Submodule A M} (hP : IsPseudoNull A P) :
    P ≤ maxPseudoNull A M :=
  le_sSup hP

/-- The maximal pseudo-null submodule of a subsingleton module is `⊥`. -/
@[simp]
theorem maxPseudoNull_of_subsingleton [Subsingleton M] :
    maxPseudoNull A M = ⊥ :=
  Subsingleton.elim _ _

/-- Characterization of `IsPseudoNullFree A M` via vanishing of all pseudo-null submodules. -/
@[grind =]
theorem isPseudoNullFree_iff :
    IsPseudoNullFree A M ↔ ∀ P : Submodule A M, IsPseudoNull A P → P = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_isPseudoNull, fun h ↦ ⟨h⟩⟩

/-- The maximal pseudo-null submodule `maxPseudoNull A M` vanishes if and only if $M$ is
pseudo-null-free over $A$. -/
@[simp, grind =]
theorem maxPseudoNull_eq_bot_iff :
    maxPseudoNull A M = ⊥ ↔ IsPseudoNullFree A M := by
  rw [maxPseudoNull_def, sSup_eq_bot, isPseudoNullFree_iff]
  rfl

/-- For a pseudo-null-free $A$-module $M$, `maxPseudoNull A M = ⊥`. -/
theorem maxPseudoNull_eq_bot [IsPseudoNullFree A M] :
    maxPseudoNull A M = ⊥ :=
  maxPseudoNull_eq_bot_iff.mpr ‹_›

/-- Every subsingleton $A$-module is pseudo-null-free. -/
instance instIsPseudoNullFreeOfSubsingleton [Subsingleton M] : IsPseudoNullFree A M :=
  ⟨fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A module that is simultaneously pseudo-null and pseudo-null-free is a subsingleton. -/
theorem subsingleton_of_isPseudoNull_of_isPseudoNullFree (hM : IsPseudoNull A M)
    [IsPseudoNullFree A M] : Subsingleton M := by
  have htop : IsPseudoNull A (⊤ : Submodule A M) :=
    hM.of_surjective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.surjective
  have hbot : (⊤ : Submodule A M) = ⊥ := IsPseudoNullFree.eq_bot_of_isPseudoNull ⊤ htop
  refine ⟨fun x y ↦ ?_⟩
  have hx : x ∈ (⊤ : Submodule A M) := Submodule.mem_top
  have hy : y ∈ (⊤ : Submodule A M) := Submodule.mem_top
  rw [hbot, Submodule.mem_bot] at hx hy
  rw [hx, hy]

private lemma isPseudoNull_map_of_isPseudoNull (P : Submodule A M) (hP : IsPseudoNull A P)
    (f : M →ₗ[A] N) : IsPseudoNull A (P.map f) :=
  hP.of_surjective ((f.domRestrict P).codRestrict (P.map f) fun x ↦
    Submodule.mem_map_of_mem x.property)
    fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private lemma submodule_map_eq_bot_iff {P : Submodule A M} {f : M →ₗ[A] N}
    (hf : Function.Injective f) : P.map f = ⊥ ↔ P = ⊥ :=
  ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ hf <| by
      rw [map_zero, ← Submodule.mem_bot (R := A), ← h]
      exact Submodule.mem_map_of_mem hx,
    fun h ↦ by simp [h]⟩

private lemma annihilator_submodule_eq (P : Submodule A M) :
    Module.annihilator A P = P.annihilator := by
  ext r
  simp [Module.mem_annihilator, Subtype.ext_iff]

/-- Every $A$-linear map carries `maxPseudoNull A M` into `maxPseudoNull A N`. -/
theorem map_maxPseudoNull_le (f : M →ₗ[A] N) :
    (maxPseudoNull A M).map f ≤ maxPseudoNull A N := by
  rw [maxPseudoNull_def, Submodule.map_le_iff_le_comap, sSup_le_iff]
  intro P hP
  rw [← Submodule.map_le_iff_le_comap]
  exact le_maxPseudoNull_of_isPseudoNull (isPseudoNull_map_of_isPseudoNull P hP f)

/-- Every $A$-linear equivalence maps `maxPseudoNull A M` onto `maxPseudoNull A N`. -/
theorem _root_.LinearEquiv.map_maxPseudoNull (e : M ≃ₗ[A] N) :
    (maxPseudoNull A M).map (e : M →ₗ[A] N) = maxPseudoNull A N := by
  refine le_antisymm (map_maxPseudoNull_le (e : M →ₗ[A] N)) ?_
  calc
    maxPseudoNull A N =
        ((maxPseudoNull A N).map (e.symm : N →ₗ[A] M)).map (e : M →ₗ[A] N) := by
      ext y
      simp
    _ ≤ (maxPseudoNull A M).map (e : M →ₗ[A] N) :=
      Submodule.map_mono (map_maxPseudoNull_le (e.symm : N →ₗ[A] M))

/-- Pseudo-null-freeness is invariant under $A$-linear equivalences. -/
theorem _root_.LinearEquiv.isPseudoNullFree_iff (e : M ≃ₗ[A] N) :
    IsPseudoNullFree A M ↔ IsPseudoNullFree A N := by
  rw [← maxPseudoNull_eq_bot_iff, ← maxPseudoNull_eq_bot_iff (M := N), ← e.map_maxPseudoNull,
    submodule_map_eq_bot_iff e.injective]

/-- The maximal pseudo-null submodule of a binary product $M \times N$ is the product of the
maximal pseudo-null submodules of $M$ and $N$. -/
@[simp]
theorem maxPseudoNull_prod :
    maxPseudoNull A (M × N) = (maxPseudoNull A M).prod (maxPseudoNull A N) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [Submodule.mem_prod]
    exact ⟨map_maxPseudoNull_le (LinearMap.fst A M N) (Submodule.mem_map_of_mem hz),
      map_maxPseudoNull_le (LinearMap.snd A M N) (Submodule.mem_map_of_mem hz)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hxy : (x, y) = LinearMap.inl A M N x + LinearMap.inr A M N y := by simp
    rw [hxy]
    exact add_mem
      (map_maxPseudoNull_le (LinearMap.inl A M N) (Submodule.mem_map_of_mem hx))
      (map_maxPseudoNull_le (LinearMap.inr A M N) (Submodule.mem_map_of_mem hy))

/-- The supremum of two pseudo-null submodules of $M$ is pseudo-null over $A$. -/
theorem IsPseudoNull.sup {P Q : Submodule A M} (hP : IsPseudoNull A P)
    (hQ : IsPseudoNull A Q) : IsPseudoNull A ↥(P ⊔ Q) := by
  let φ : P × Q →ₗ[A] ↥(P ⊔ Q) :=
    (P.subtype.coprod Q.subtype).codRestrict (P ⊔ Q) fun z ↦
      Submodule.add_mem_sup z.1.property z.2.property
  refine (hP.prod hQ).of_surjective φ ?_
  rintro ⟨z, hz⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩

private lemma isPseudoNull_span_finset (s : Finset M)
    (hs : ∀ x ∈ s, IsPseudoNull A (Submodule.span A {x})) :
    IsPseudoNull A (Submodule.span A (s : Set M)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty]
    exact .of_subsingleton
  | insert x s _ ih =>
    have hx : IsPseudoNull A (Submodule.span A {x}) := hs x (Finset.mem_insert_self x s)
    have hs' : IsPseudoNull A (Submodule.span A (s : Set M)) :=
      ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy)
    have hsup : Submodule.span A (↑(insert x s) : Set M) =
        Submodule.span A {x} ⊔ Submodule.span A (s : Set M) := by
      rw [Finset.coe_insert, Submodule.span_insert]
    let e := LinearEquiv.ofEq _ _ hsup.symm
    exact (hx.sup hs').of_surjective e.toLinearMap e.surjective

end BasicCalculus

section KrullDimLEOne

variable {A : Type*} [CommRing A] [Ring.KrullDimLE 1 A] {M : Type*} [AddCommGroup M] [Module A M]

/-- Over a commutative ring of Krull dimension at most one, every module is pseudo-null-free. -/
instance instIsPseudoNullFreeOfKrullDimLEOne : IsPseudoNullFree A M :=
  ⟨fun N hN ↦ by
    have : Subsingleton N := isPseudoNull_iff_subsingleton.mp hN
    exact Submodule.subsingleton_iff_eq_bot.mp this⟩

/-- Over a commutative ring of Krull dimension at most one, `maxPseudoNull A M = ⊥`. -/
theorem maxPseudoNull_eq_bot_of_krullDimLE_one :
    maxPseudoNull A M = ⊥ :=
  maxPseudoNull_eq_bot

end KrullDimLEOne

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] {M : Type*} [AddCommGroup M] [Module A M]

/-- Over an integral domain $A$, `maxPseudoNull A M` is contained in the torsion submodule
`Submodule.torsion A M`. -/
theorem maxPseudoNull_le_torsion :
    maxPseudoNull A M ≤ Submodule.torsion A M := by
  rw [maxPseudoNull_def, sSup_le_iff]
  intro P hP x hx
  obtain ⟨a, ha⟩ := hP.isTorsion (x := ⟨x, hx⟩)
  exact (Submodule.mem_torsion_iff x).mpr ⟨a, congrArg Subtype.val ha⟩

/-- Over an integral domain $A$, every torsion-free $A$-module is pseudo-null-free. -/
instance instIsPseudoNullFreeOfIsTorsionFree [Module.IsTorsionFree A M] :
    IsPseudoNullFree A M := by
  rw [← maxPseudoNull_eq_bot_iff, eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp (maxPseudoNull_le_torsion hx)
  rw [Submonoid.smul_def] at ha
  exact (smul_eq_zero.mp ha).resolve_left (nonZeroDivisors.ne_zero a.property)

end Domain

/-! ### Elementwise characterization and canonical quotient over Noetherian rings -/

section NoetherianElementwise

variable {A : Type*} [CommRing A] [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- Over a Noetherian ring $A$, an element $x \in M$ belongs to `maxPseudoNull A M` if and only if
the cyclic submodule $A x$ is pseudo-null over $A$. -/
theorem mem_maxPseudoNull_iff_span {x : M} :
    x ∈ maxPseudoNull A M ↔ IsPseudoNull A (Submodule.span A {x}) := by
  refine ⟨fun hx ↦ ?_,
    fun hx ↦ le_maxPseudoNull_of_isPseudoNull hx (Submodule.mem_span_singleton_self x)⟩
  let S : Submodule A M :=
    { carrier := {y : M | IsPseudoNull A (Submodule.span A {y})}
      zero_mem' := by
        change IsPseudoNull A (Submodule.span A {(0 : M)})
        rw [Submodule.span_zero_singleton]
        exact .of_subsingleton
      add_mem' := fun {y z} hy hz ↦ by
        have hle : Submodule.span A {y + z} ≤ Submodule.span A {y} ⊔ Submodule.span A {z} := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self y)
            (Submodule.mem_span_singleton_self z)
        exact (hy.sup hz).of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      smul_mem' := fun c {y} hy ↦ by
        have hle : Submodule.span A {c • y} ≤ Submodule.span A {y} := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y)
        exact hy.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle) }
  have hle : maxPseudoNull A M ≤ S := by
    rw [maxPseudoNull_def, sSup_le_iff]
    intro P hP y hy
    have hPy : Submodule.span A {y} ≤ P := (Submodule.span_singleton_le_iff_mem y P).mpr hy
    exact hP.of_injective (Submodule.inclusion hPy) (Submodule.inclusion_injective hPy)
  exact hle hx

/-- Over a Noetherian ring $A$, an element $x \in M$ belongs to `maxPseudoNull A M` if and only if
every prime ideal containing the annihilator of $A x$ has height at least two. -/
theorem mem_maxPseudoNull_iff_annihilator {x : M} :
    x ∈ maxPseudoNull A M ↔
      ∀ 𝔭 : PrimeSpectrum A, (Submodule.span A {x}).annihilator ≤ 𝔭.asIdeal →
        1 < 𝔭.asIdeal.height := by
  have : Module.Finite A (Submodule.span A {x}) :=
    Module.Finite.span_of_finite A (Set.finite_singleton x)
  rw [mem_maxPseudoNull_iff_span, isPseudoNull_iff_annihilator, annihilator_submodule_eq]

/-- Over a Noetherian ring $A$, the three elementwise characterizations of $x \in M_{\mathrm{pn}}$
(membership in `maxPseudoNull A M`, pseudo-nullity of $A x$, and height at least two for all primes
above $\mathrm{Ann}_A(A x)$) are equivalent. -/
theorem mem_maxPseudoNull_tfae (x : M) :
    List.TFAE [x ∈ maxPseudoNull A M,
      IsPseudoNull A (Submodule.span A {x}),
      ∀ 𝔭 : PrimeSpectrum A, (Submodule.span A {x}).annihilator ≤ 𝔭.asIdeal →
        1 < 𝔭.asIdeal.height] := by
  tfae_have 1 ↔ 2 := mem_maxPseudoNull_iff_span
  tfae_have 1 ↔ 3 := mem_maxPseudoNull_iff_annihilator
  tfae_finish

/-- Over a Noetherian ring $A$, the preimage of `maxPseudoNull A M` in any submodule $N \subseteq M$
equals `maxPseudoNull A N`. -/
@[simp]
theorem comap_subtype_maxPseudoNull (N : Submodule A M) :
    (maxPseudoNull A M).comap N.subtype = maxPseudoNull A N := by
  refine le_antisymm ?_ fun x hx ↦
    map_maxPseudoNull_le N.subtype (Submodule.mem_map_of_mem hx)
  intro x hx
  rw [Submodule.mem_comap, N.coe_subtype, mem_maxPseudoNull_iff_span] at hx
  rw [mem_maxPseudoNull_iff_span]
  let f : Submodule.span A {x} →ₗ[A] Submodule.span A {(x : M)} :=
    (N.subtype ∘ₗ (Submodule.span A {x}).subtype).codRestrict
      (Submodule.span A {(x : M)}) fun ⟨y, hy⟩ ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  refine hx.of_injective f fun u v huv ↦ ?_
  have huv' : (f u : M) = (f v : M) := congrArg Subtype.val huv
  exact Subtype.ext (Subtype.ext huv')

/-- Over a Noetherian ring $A$, the image of `maxPseudoNull A N` in $M$ for any submodule
$N \subseteq M$ equals `maxPseudoNull A M ⊓ N`. -/
theorem map_subtype_maxPseudoNull (N : Submodule A M) :
    (maxPseudoNull A N).map N.subtype = maxPseudoNull A M ⊓ N := by
  rw [← comap_subtype_maxPseudoNull N, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]

end NoetherianElementwise

section NoetherianFinite

variable {A : Type*} [CommRing A] [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M]
  [Module.Finite A M]

/-- For a finitely generated module $M$ over a Noetherian ring $A$, `maxPseudoNull A M` is itself
pseudo-null over $A$. -/
theorem isPseudoNull_maxPseudoNull :
    IsPseudoNull A (maxPseudoNull A M) := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (maxPseudoNull A M)
  have hspan : IsPseudoNull A (Submodule.span A (s : Set M)) :=
    isPseudoNull_span_finset s fun x hx ↦
      mem_maxPseudoNull_iff_span.mp (hs ▸ Submodule.subset_span hx)
  let e := LinearEquiv.ofEq _ _ hs
  exact hspan.of_surjective e.toLinearMap e.surjective

/-- For a finitely generated module $M$ over a Noetherian ring $A$, a submodule $N \subseteq M$ is
pseudo-null if and only if $N \le M_{\mathrm{pn}}$. -/
theorem isPseudoNull_submodule_iff_le_maxPseudoNull {N : Submodule A M} :
    IsPseudoNull A N ↔ N ≤ maxPseudoNull A M :=
  ⟨le_maxPseudoNull_of_isPseudoNull, fun hle ↦
    isPseudoNull_maxPseudoNull.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)⟩

/-- A finitely generated module $M$ over a Noetherian ring $A$ is pseudo-null if and only if
`maxPseudoNull A M = ⊤`. -/
theorem isPseudoNull_iff_maxPseudoNull_eq_top :
    IsPseudoNull A M ↔ maxPseudoNull A M = ⊤ := by
  refine ⟨fun hM ↦ top_unique (le_maxPseudoNull_of_isPseudoNull ?_), fun htop ↦ ?_⟩
  · exact hM.of_surjective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.surjective
  · let e := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
    exact isPseudoNull_maxPseudoNull.of_surjective e.toLinearMap e.surjective

/-- For a finitely generated module $M$ over a Noetherian ring $A$, the canonical quotient
projection $M \twoheadrightarrow M / M_{\mathrm{pn}}$ is a pseudo-isomorphism. -/
theorem isPseudoIsomorphism_mkQ_maxPseudoNull :
    IsPseudoIsomorphism (maxPseudoNull A M).mkQ := by
  refine ⟨?_, ?_⟩
  · let e := LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (maxPseudoNull A M)).symm
    exact isPseudoNull_maxPseudoNull.of_surjective e.toLinearMap e.surjective
  · have : Subsingleton ((M ⧸ maxPseudoNull A M) ⧸ LinearMap.range (maxPseudoNull A M).mkQ) :=
      Submodule.Quotient.subsingleton_iff.mpr (Submodule.range_mkQ _)
    exact .of_subsingleton

/-- For a finitely generated module $M$ over a Noetherian ring $A$, the quotient
$M / M_{\mathrm{pn}}$ is pseudo-null-free over $A$. -/
instance instIsPseudoNullFreeQuotientMaxPseudoNull :
    IsPseudoNullFree A (M ⧸ maxPseudoNull A M) := by
  refine ⟨fun Q hQ ↦ ?_⟩
  let P : Submodule A M := Q.comap (maxPseudoNull A M).mkQ
  have hle : maxPseudoNull A M ≤ P := by
    intro x hx
    change (maxPseudoNull A M).mkQ x ∈ Q
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Q.zero_mem
  let f : maxPseudoNull A M →ₗ[A] P := Submodule.inclusion hle
  let g : P →ₗ[A] Q :=
    ((maxPseudoNull A M).mkQ ∘ₗ P.subtype).codRestrict Q fun x ↦ x.property
  have hg : Function.Surjective g := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨⟨x, hq⟩, rfl⟩
  have hfg : Function.Exact f g := by
    rintro ⟨x, hx⟩
    rw [Subtype.ext_iff]
    change (maxPseudoNull A M).mkQ x = 0 ↔ ⟨x, hx⟩ ∈ Set.range f
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range]
    refine ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ ↦ ?_⟩
    have hxy : y = x := congrArg Subtype.val h
    exact hxy ▸ hy
  have hP : IsPseudoNull A P :=
    isPseudoNull_maxPseudoNull.of_exact hfg (Submodule.inclusion_injective hle) hg hQ
  have hP_le : P ≤ maxPseudoNull A M := le_maxPseudoNull_of_isPseudoNull hP
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hP_le hq)

/-- Quotienting $M$ by `maxPseudoNull A M` annihilates all pseudo-null submodules in the
quotient. -/
@[simp]
theorem maxPseudoNull_quotient_maxPseudoNull :
    maxPseudoNull A (M ⧸ maxPseudoNull A M) = ⊥ :=
  maxPseudoNull_eq_bot

end NoetherianFinite

/-! ### Categorical permanence of pseudo-null-free modules -/

section Permanence

variable {A : Type*} [CommRing A]

/-- If $f : M \to N$ is an injective $A$-linear map into a pseudo-null-free module $N$, then $M$ is
pseudo-null-free. -/
theorem IsPseudoNullFree.of_injective {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [IsPseudoNullFree A N]
    (f : M →ₗ[A] N) (hf : Function.Injective f) :
    IsPseudoNullFree A M :=
  ⟨fun P hP ↦ (submodule_map_eq_bot_iff hf).mp
    (IsPseudoNullFree.eq_bot_of_isPseudoNull (P.map f)
      (isPseudoNull_map_of_isPseudoNull P hP f))⟩

/-- Every $A$-submodule of a pseudo-null-free module is pseudo-null-free. -/
instance instIsPseudoNullFreeSubmodule {M : Type*} [AddCommGroup M] [Module A M]
    [IsPseudoNullFree A M] (N : Submodule A M) :
    IsPseudoNullFree A N :=
  .of_injective N.subtype N.subtype_injective

/-- A binary product of pseudo-null-free $A$-modules is pseudo-null-free. -/
instance instIsPseudoNullFreeProd {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [IsPseudoNullFree A M] [IsPseudoNullFree A N] :
    IsPseudoNullFree A (M × N) := by
  rw [← maxPseudoNull_eq_bot_iff, maxPseudoNull_prod]
  ext ⟨x, y⟩
  simp [maxPseudoNull_eq_bot]

/-- An arbitrary indexed product of pseudo-null-free $A$-modules is pseudo-null-free. -/
instance instIsPseudoNullFreePi {ι : Type*} {M : ι → Type*}
    [(i : ι) → AddCommGroup (M i)] [(i : ι) → Module A (M i)]
    [(i : ι) → IsPseudoNullFree A (M i)] :
    IsPseudoNullFree A ((i : ι) → M i) := by
  refine ⟨fun P hP ↦ ?_⟩
  rw [eq_bot_iff]
  intro x hx
  ext i
  have hpi : P.map (LinearMap.proj i) = ⊥ :=
    IsPseudoNullFree.eq_bot_of_isPseudoNull _ (isPseudoNull_map_of_isPseudoNull P hP _)
  have hmem : x i ∈ P.map (LinearMap.proj i) := Submodule.mem_map_of_mem hx
  rw [hpi] at hmem
  exact hmem

/-- Finitely supported functions into a pseudo-null-free $A$-module form a pseudo-null-free
$A$-module. -/
instance instIsPseudoNullFreeFinsupp {ι M : Type*} [AddCommGroup M] [Module A M]
    [IsPseudoNullFree A M] :
    IsPseudoNullFree A (ι →₀ M) :=
  .of_injective Finsupp.lcoeFun DFunLike.coe_injective

/-- For any $A$-module $L$ and pseudo-null-free $A$-module $M$, the linear map module
`L →ₗ[A] M` is pseudo-null-free. -/
instance instIsPseudoNullFreeLinearMap {L M : Type*} [AddCommGroup L] [Module A L]
    [AddCommGroup M] [Module A M] [IsPseudoNullFree A M] :
    IsPseudoNullFree A (L →ₗ[A] M) :=
  .of_injective
    { toFun := DFunLike.coe
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    DFunLike.coe_injective

/-- In an exact sequence $0 \to M_1 \xrightarrow{f} M_2 \xrightarrow{g} M_3$ over an arbitrary
commutative ring $A$, if $M_1$ and $M_3$ are pseudo-null-free, then $M_2$ is pseudo-null-free. -/
theorem IsPseudoNullFree.of_exact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
    [IsPseudoNullFree A M₁] [IsPseudoNullFree A M₃]
    {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} (hfg : Function.Exact f g)
    (hf : Function.Injective f) :
    IsPseudoNullFree A M₂ := by
  refine ⟨fun P hP ↦ ?_⟩
  have hgP : P.map g = ⊥ :=
    IsPseudoNullFree.eq_bot_of_isPseudoNull _ (isPseudoNull_map_of_isPseudoNull P hP g)
  have hle : P ≤ LinearMap.range f := by
    intro x hx
    rw [← hfg.linearMap_ker_eq, LinearMap.mem_ker]
    have hmem : g x ∈ P.map g := Submodule.mem_map_of_mem hx
    rwa [hgP, Submodule.mem_bot] at hmem
  have : IsPseudoNullFree A (LinearMap.range f) :=
    (LinearEquiv.ofInjective f hf).isPseudoNullFree_iff.mp ‹_›
  let Q : Submodule A (LinearMap.range f) := (Submodule.inclusion hle).range
  have hQ : IsPseudoNull A Q :=
    hP.of_surjective (Submodule.inclusion hle).rangeRestrict
      (LinearMap.surjective_rangeRestrict _)
  have hQbot : Q = ⊥ := IsPseudoNullFree.eq_bot_of_isPseudoNull Q hQ
  rw [eq_bot_iff]
  intro x hx
  have hxQ : (⟨x, hle hx⟩ : LinearMap.range f) ∈ Q := ⟨⟨x, hx⟩, rfl⟩
  rw [hQbot, Submodule.mem_bot] at hxQ
  exact congrArg Subtype.val hxQ

end Permanence

/-! ### Associated primes, primary cyclic blocks, and elementary Iwasawa modules -/

section AssociatedPrimesAndBlocks

variable {A : Type*} [CommRing A]

/-- Over a Noetherian ring $A$, an $A$-module $M$ is pseudo-null-free if and only if every
associated prime $\mathfrak{p} \in \mathrm{Ass}_A(M)$ has height at most one. -/
theorem isPseudoNullFree_iff_forall_associatedPrimes_height_le_one [IsNoetherianRing A]
    {M : Type*} [AddCommGroup M] [Module A M] :
    IsPseudoNullFree A M ↔ ∀ 𝔭 ∈ associatedPrimes A M, 𝔭.height ≤ 1 := by
  refine ⟨fun h 𝔭 h𝔭 ↦ ?_, fun h ↦ ⟨fun N hN ↦ ?_⟩⟩
  · obtain ⟨hprime, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap 𝔭 M).mp h𝔭
    have : IsPseudoNullFree A (A ⧸ 𝔭) := h.of_injective f hf
    by_contra! hgt
    have hpn : IsPseudoNull A (A ⧸ 𝔭) :=
      (isPseudoNull_quotient_iff 𝔭).mpr fun 𝔮 h𝔮 ↦ lt_of_lt_of_le hgt (Ideal.height_mono h𝔮)
    have : Subsingleton (A ⧸ 𝔭) := subsingleton_of_isPseudoNull_of_isPseudoNullFree hpn
    exact hprime.ne_top (Ideal.Quotient.subsingleton_iff.mp this)
  · by_contra hne
    have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hne
    obtain ⟨𝔭, h𝔭⟩ := associatedPrimes.nonempty A N
    have h𝔭M : 𝔭 ∈ associatedPrimes A M :=
      associatedPrimes.subset_of_injective N.subtype_injective h𝔭
    have : Module.Finite A N := hN.finite
    have hann : Module.annihilator A N ≤ 𝔭 := by
      rw [← Submodule.annihilator_top]
      exact h𝔭.annihilator_le
    exact ((isPseudoNull_iff_annihilator.mp hN) ⟨𝔭, h𝔭.isPrime⟩ hann).not_ge (h 𝔭 h𝔭M)

/-- Over an arbitrary commutative ring $A$, for any prime ideal $\mathfrak{p}$ with
$\mathrm{ht}(\mathfrak{p}) \le 1$, the quotient $A / \mathfrak{p}$ is pseudo-null-free over $A$. -/
theorem isPseudoNullFree_quotient_of_height_le_one {𝔭 : Ideal A} [𝔭.IsPrime]
    (h𝔭 : 𝔭.height ≤ 1) :
    IsPseudoNullFree A (A ⧸ 𝔭) := by
  refine ⟨fun P hP ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∉ 𝔭 := Ideal.Quotient.eq_zero_iff_mem.not.mp hx0
  have : Module.Finite A P := hP.finite
  have hann : Module.annihilator A P ≤ 𝔭 := by
    intro r hr
    have hr0 : r • (⟨Ideal.Quotient.mk 𝔭 a, hxP⟩ : P) = 0 := Module.mem_annihilator.mp hr _
    have hr1 : r • Ideal.Quotient.mk 𝔭 a = 0 := congrArg Subtype.val hr0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at hr1
    exact (Ideal.IsPrime.mem_or_mem ‹_› hr1).resolve_right ha
  exact ((isPseudoNull_iff_annihilator.mp hP) ⟨𝔭, ‹_›⟩ hann).not_ge h𝔭

/-- Over an arbitrary commutative ring $A$, if $\pi \in A^0$ is a non-zero-divisor generating a
prime ideal $(\pi)$ of height at most one, then $A / (\pi^n)$ is pseudo-null-free for every
$n \in \mathbb{N}$. -/
theorem isPseudoNullFree_quotient_span_singleton_pow {π : A} (hπ₀ : π ∈ nonZeroDivisors A)
    [(Ideal.span {π}).IsPrime] (hht : (Ideal.span {π}).height ≤ 1) (n : ℕ) :
    IsPseudoNullFree A (A ⧸ Ideal.span {π ^ n}) := by
  induction n with
  | zero =>
    have : Subsingleton (A ⧸ Ideal.span {π ^ 0}) := by
      rw [Ideal.Quotient.subsingleton_iff, pow_zero, Ideal.span_singleton_one]
    exact inferInstance
  | succ n ih =>
    have : IsPseudoNullFree A (A ⧸ Ideal.span {π}) :=
      isPseudoNullFree_quotient_of_height_le_one hht
    have hle₁ : Ideal.span {π} ≤
        Submodule.comap (LinearMap.lsmul A A (π ^ n)) (Ideal.span {π ^ (n + 1)}) := by
      rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul,
        ← pow_succ, Ideal.mem_span_singleton]
    let f : A ⧸ Ideal.span {π} →ₗ[A] A ⧸ Ideal.span {π ^ (n + 1)} :=
      Submodule.mapQ (Ideal.span {π}) (Ideal.span {π ^ (n + 1)}) (LinearMap.lsmul A A (π ^ n)) hle₁
    have hle₂ : Ideal.span {π ^ (n + 1)} ≤ Ideal.span {π ^ n} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ n))
    let g : A ⧸ Ideal.span {π ^ (n + 1)} →ₗ[A] A ⧸ Ideal.span {π ^ n} := Submodule.factor hle₂
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.lsmul_apply,
        smul_eq_mul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      have hcancel : a = π * c :=
        (mul_cancel_left_mem_nonZeroDivisors (Submonoid.pow_mem _ hπ₀ n)).mp
          (by rw [hc, pow_succ', ← mul_assoc, mul_comm (π ^ n) π, mul_assoc])
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Ideal.mem_span_singleton]
      exact ⟨c, hcancel⟩
    have hfg : Function.Exact f g := by
      intro y
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
      simp only [f, g, Submodule.factor, Submodule.mkQ_apply, Submodule.mapQ_apply,
        LinearMap.id_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
        Set.mem_range]
      refine ⟨fun ⟨a, hb⟩ ↦ ⟨Submodule.Quotient.mk a, ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
      · rw [Submodule.mapQ_apply, LinearMap.lsmul_apply, smul_eq_mul, Submodule.Quotient.eq]
        rw [hb, mul_comm]
        simp
      · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
        rw [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.lsmul_apply, smul_eq_mul,
          Submodule.Quotient.eq] at hz
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle₂ hz)
        exact ⟨a - c, by linear_combination -hc⟩
    exact IsPseudoNullFree.of_exact hfg hf

/-- Over a Noetherian integral domain $A$, for every prime element $\pi \in A$ and
$n \in \mathbb{N}$, the primary cyclic module $A / (\pi^n)$ is pseudo-null-free. -/
theorem isPseudoNullFree_quotient_span_prime_pow [IsDomain A] [IsNoetherianRing A] {π : A}
    (hπ : Prime π) (n : ℕ) :
    IsPseudoNullFree A (A ⧸ Ideal.span {π ^ n}) := by
  have hπ₀ : π ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hht : (Ideal.span {π}).height ≤ 1 :=
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hπ₀ hπ.not_isUnit).le
  exact isPseudoNullFree_quotient_span_singleton_pow hπ₀ hht n

end AssociatedPrimesAndBlocks

section Elementary

open _root_.PowerSeries
open scoped Polynomial _root_.PowerSeries

/-- Over a discrete valuation ring $O$ with uniformizer $\varpi$, complete for its maximal ideal,
every elementary $O\llbracket X \rrbracket$-module `Elementary O ϖ r m F n` whose horizontal
polynomials $F_j$ are irreducible and distinguished at $\mathfrak{m}_O$ is pseudo-null-free. -/
theorem isPseudoNullFree_elementary {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {ϖ : O}
    (hϖ : Irreducible ϖ) (r : ℕ) {a b : ℕ} (m : Fin a → ℕ) {F : Fin b → O[X]} (n : Fin b → ℕ)
    (hFd : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O)) (hFi : ∀ j, Irreducible (F j)) :
    IsPseudoNullFree O⟦X⟧ (Elementary O ϖ r m F n) := by
  have hCϖ : Prime (C ϖ : O⟦X⟧) := prime_C_iff.mpr hϖ.prime
  have hvert (i : Fin a) : IsPseudoNullFree O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) := by
    have hpow := isPseudoNullFree_quotient_span_prime_pow hCϖ (m i)
    exact (Submodule.quotEquivOfEq _ _ (by rw [map_pow])).isPseudoNullFree_iff.mp hpow
  have hhor (j : Fin b) :
      IsPseudoNullFree O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}) := by
    have hFj : Prime ((F j : O[X]) : O⟦X⟧) := (hFd j).prime_coe_iff.mpr (hFi j).prime
    have hpow := isPseudoNullFree_quotient_span_prime_pow hFj (n j)
    exact (Submodule.quotEquivOfEq _ _ (by rw [Polynomial.coe_pow])).isPseudoNullFree_iff.mp hpow
  exact inferInstance

end Elementary

/-! ### Canonical kernel identity for pseudo-isomorphisms -/

section PseudoIsomorphismKernel

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {f : M →ₗ[A] N}

/-- Every pseudo-isomorphism out of a pseudo-null-free $A$-module is injective. -/
theorem IsPseudoIsomorphism.injective_of_isPseudoNullFree [IsPseudoNullFree A M]
    (hf : IsPseudoIsomorphism f) :
    Function.Injective f :=
  LinearMap.ker_eq_bot.mp (IsPseudoNullFree.eq_bot_of_isPseudoNull (LinearMap.ker f)
    hf.isPseudoNull_ker)

/-- For every pseudo-isomorphism $f : M \to N$ into a pseudo-null-free $A$-module $N$, the kernel
of $f$ coincides with `maxPseudoNull A M`. -/
theorem IsPseudoIsomorphism.ker_eq_maxPseudoNull [IsPseudoNullFree A N]
    (hf : IsPseudoIsomorphism f) :
    LinearMap.ker f = maxPseudoNull A M := by
  refine le_antisymm (le_maxPseudoNull_of_isPseudoNull hf.isPseudoNull_ker) ?_
  intro x hx
  have hfx : f x ∈ maxPseudoNull A N := map_maxPseudoNull_le f (Submodule.mem_map_of_mem hx)
  rwa [maxPseudoNull_eq_bot, Submodule.mem_bot, ← LinearMap.mem_ker] at hfx

/-- A pseudo-isomorphism $f : M \to N$ into a pseudo-null-free $A$-module $N$ is injective if and
only if $M$ is pseudo-null-free. -/
theorem IsPseudoIsomorphism.injective_iff_isPseudoNullFree [IsPseudoNullFree A N]
    (hf : IsPseudoIsomorphism f) :
    Function.Injective f ↔ IsPseudoNullFree A M := by
  rw [← LinearMap.ker_eq_bot, hf.ker_eq_maxPseudoNull, maxPseudoNull_eq_bot_iff]

end PseudoIsomorphismKernel

/-! ### Finiteness criterion in local Krull dimension two -/

section LocalDimTwo

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [Finite (ResidueField A)] {M : Type*} [AddCommGroup M] [Module A M]

/-- Over a two-dimensional Noetherian local ring $A$ with finite residue field, an $A$-module $M$
is pseudo-null-free if and only if every finite $A$-submodule of $M$ vanishes. -/
theorem isPseudoNullFree_iff_forall_submodule_finite_eq_bot (hdim : ringKrullDim A = 2) :
    IsPseudoNullFree A M ↔ ∀ N : Submodule A M, Finite N → N = ⊥ := by
  simp_rw [isPseudoNullFree_iff, isPseudoNull_iff_finite hdim]

/-- Over a two-dimensional Noetherian local ring $A$ with finite residue field, the maximal
pseudo-null submodule `maxPseudoNull A M` of any finitely generated $A$-module $M$ is finite. -/
theorem finite_maxPseudoNull [Module.Finite A M] (hdim : ringKrullDim A = 2) :
    Finite (maxPseudoNull A M) :=
  (isPseudoNull_iff_finite hdim).mp isPseudoNull_maxPseudoNull

/-- Over a two-dimensional Noetherian local ring $A$ with finite residue field, an $A$-submodule
$N$ of a finitely generated module $M$ is finite if and only if $N \le M_{\mathrm{pn}}$. -/
theorem finite_submodule_iff_le_maxPseudoNull [Module.Finite A M] (hdim : ringKrullDim A = 2)
    {N : Submodule A M} :
    Finite N ↔ N ≤ maxPseudoNull A M := by
  rw [← isPseudoNull_iff_finite hdim, isPseudoNull_submodule_iff_le_maxPseudoNull]

end LocalDimTwo

/-! ### Nontrivial separation witnesses over $\mathbb{Z}_p\llbracket X \rrbracket$ -/

section PadicPowerSeriesWitnesses

open _root_.PowerSeries
open scoped _root_.PowerSeries

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the horizontal quotient $\Lambda / (X)$
is nontrivial. -/
theorem nontrivial_padicPowerSeries_quotient_X (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) := by
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top,
    isUnit_iff_constantCoeff, constantCoeff_X]
  exact not_isUnit_zero

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the horizontal quotient $\Lambda / (X)$
is pseudo-null-free. -/
theorem isPseudoNullFree_padicPowerSeries_quotient_X (p : ℕ) [Fact p.Prime] :
    IsPseudoNullFree ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) := by
  have hprime : (Ideal.span {(X : ℤ_[p]⟦X⟧)}).IsPrime :=
    PowerSeries.ker_constantCoeff (R := ℤ_[p]) ▸ RingHom.ker_isPrime _
  have hX₀ : (X : ℤ_[p]⟦X⟧) ∈ nonZeroDivisors ℤ_[p]⟦X⟧ :=
    mem_nonZeroDivisors_of_ne_zero X_ne_zero
  have hXu : ¬ IsUnit (X : ℤ_[p]⟦X⟧) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero
  have hht : (Ideal.span {(X : ℤ_[p]⟦X⟧)}).height ≤ 1 :=
    (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hX₀ hXu).le
  exact isPseudoNullFree_quotient_of_height_le_one hht

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the vertical quotient $\Lambda / (p)$
is nontrivial. -/
theorem nontrivial_padicPowerSeries_quotient_C_p (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) :=
  Ideal.Quotient.nontrivial_iff.mpr (PadicInt.isPrime_span_C_p (p := p)).ne_top

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the vertical quotient $\Lambda / (p)$
is pseudo-null-free. -/
theorem isPseudoNullFree_padicPowerSeries_quotient_C_p (p : ℕ) [Fact p.Prime] :
    IsPseudoNullFree ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) := by
  have := PadicInt.isPrime_span_C_p (p := p)
  exact isPseudoNullFree_quotient_of_height_le_one (PadicInt.height_span_C_p (p := p)).le

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the maximal ideal $\mathfrak{m}_\Lambda$
is nontrivial as a $\Lambda$-module. -/
theorem nontrivial_padicPowerSeries_maximalIdeal (p : ℕ) [Fact p.Prime] :
    Nontrivial (maximalIdeal ℤ_[p]⟦X⟧) :=
  ⟨⟨X, TauCeti.PowerSeries.X_mem_maximalIdeal⟩, 0, Subtype.coe_ne_coe.mp X_ne_zero⟩

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the maximal ideal $\mathfrak{m}_\Lambda$
is pseudo-null-free as a $\Lambda$-module. -/
theorem isPseudoNullFree_padicPowerSeries_maximalIdeal (p : ℕ) [Fact p.Prime] :
    IsPseudoNullFree ℤ_[p]⟦X⟧ (maximalIdeal ℤ_[p]⟦X⟧) :=
  inferInstance

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the residue quotient $\Lambda / (p, X)$
is nontrivial. -/
theorem nontrivial_padicPowerSeries_quotient_C_p_X (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}) := by
  rw [Ideal.Quotient.nontrivial_iff,
    ← TauCeti.PowerSeries.maximalIdeal_eq_span_C_X PadicInt.irreducible_p]
  exact (maximalIdeal.isMaximal ℤ_[p]⟦X⟧).ne_top

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the residue quotient $\Lambda / (p, X)$
is not pseudo-null-free. -/
theorem not_isPseudoNullFree_padicPowerSeries_quotient_C_p_X (p : ℕ) [Fact p.Prime] :
    ¬ IsPseudoNullFree ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}) := by
  intro hfree
  have hpn : IsPseudoNull ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}) :=
    (isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
        (h𝔮 (Ideal.subset_span (by simp)))
  have : Subsingleton (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}) :=
    subsingleton_of_isPseudoNull_of_isPseudoNullFree hpn
  have := nontrivial_padicPowerSeries_quotient_C_p_X p
  exact false_of_nontrivial_of_subsingleton (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the mixed module
$\Lambda / (X) \times \Lambda / (p, X)$ is nontrivial. -/
private theorem nontrivial_padicPowerSeries_prod_witness (p : ℕ) [Fact p.Prime] :
    Nontrivial
      ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) := by
  have := nontrivial_padicPowerSeries_quotient_X p
  exact inferInstance

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the mixed module
$\Lambda / (X) \times \Lambda / (p, X)$ is not pseudo-null-free. -/
theorem not_isPseudoNullFree_padicPowerSeries_prod_witness (p : ℕ) [Fact p.Prime] :
    ¬ IsPseudoNullFree ℤ_[p]⟦X⟧
      ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) :=
  fun h ↦ not_isPseudoNullFree_padicPowerSeries_quotient_C_p_X p
    (h.of_injective (LinearMap.inr _ _ _) LinearMap.inr_injective)

/-- Over $\Lambda = \mathbb{Z}_p\llbracket X \rrbracket$, the maximal pseudo-null submodule of
$\Lambda / (X) \times \Lambda / (p, X)$ lies strictly between `⊥` and `⊤`. -/
private theorem bot_lt_maxPseudoNull_and_lt_top_padicPowerSeries_prod_witness (p : ℕ)
    [Fact p.Prime] :
    ⊥ < maxPseudoNull ℤ_[p]⟦X⟧
        ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) ∧
      maxPseudoNull ℤ_[p]⟦X⟧
        ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X})) < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · rw [ne_eq, maxPseudoNull_eq_bot_iff]
    exact not_isPseudoNullFree_padicPowerSeries_prod_witness p
  · rw [ne_eq, ← isPseudoNull_iff_maxPseudoNull_eq_top]
    intro hpn
    have hXpn : IsPseudoNull ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) :=
      hpn.of_surjective (LinearMap.fst _ _ _) LinearMap.fst_surjective
    have := isPseudoNullFree_padicPowerSeries_quotient_X p
    have : Subsingleton (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) :=
      subsingleton_of_isPseudoNull_of_isPseudoNullFree hXpn
    have := nontrivial_padicPowerSeries_quotient_X p
    exact false_of_nontrivial_of_subsingleton (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)})

end PadicPowerSeriesWitnesses

end TauCeti.Iwasawa

end
