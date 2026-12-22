module

public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.Cyclotomic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic

import PaperLib.NumberTheory.LocalField.KummerDiscriminant
import Mathlib.NumberTheory.Wilson
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# Ramification of Prime-Level $p$-adic Cyclotomic Extensions and $\pi$-adic Digit Expansions

For a prime $p$ and any local field extension $K / \mathbb{Q}_p$ satisfying
`IsCyclotomicExtension {p} ℚ_[p] K`, the shifted prime-cyclotomic polynomial
$\Phi_p(X + 1) \in \mathcal{O}_{\mathbb{Q}_p}[X]$ is Eisenstein at $\mathfrak{m}_{\mathbb{Q}_p}$,
so $K / \mathbb{Q}_p$ is totally ramified of degree $e = p - 1$ and residue degree $f = 1$,
with residue field $\kappa_K$ of cardinality $p$ and uniformizer $\zeta_p - 1$. Using Wilson's
theorem modulo $p$ and the $(p - 1)$-st power bijection on principal units $U_K^{(1)}$,
$K$ admits a Dwork uniformizer $\pi \in \mathcal{O}_K$ satisfying $\pi^{p - 1} = -p$ (so
$\pi^p / p = -\pi$).

More generally, for any nonarchimedean local field $K$ with $|\kappa_K| = p$ and any uniformizer
$\pi \in \mathcal{O}_K$, identifying $\kappa_K \simeq \mathbb{Z}/p\mathbb{Z}$ produces canonical
$\mathrm{Fin}\,p$-digit $\pi$-adic series expansions $\sum_{n \ge 0} a_n \pi^n$ giving a topological
homeomorphism $(\mathbb{N} \to \mathrm{Fin}\,p) \simeq_t \mathcal{O}_K$ and exact filtration
criteria for $\mathfrak{m}_K^N$, $U_K^{(1)}$, and $U_K^{(1)} \setminus U_K^{(2)}$.

## Main declarations

* `TauCeti.finite_cyclotomic_prime`, `TauCeti.cyclotomicPrimeFinitePadicExtension`: finiteness
  and canonical `FinitePadicExtension K p` structure for `[IsCyclotomicExtension {p} ℚ_[p] K]`.
* `TauCeti.zeta_mem_integerRing_cyclotomic_prime`, `TauCeti.zetaInteger`,
  `TauCeti.zetaSubOneInteger`, `TauCeti.irreducible_zetaSubOneInteger_cyclotomic_prime`:
  integrality of $\zeta_p$ and uniformizer property of $\zeta_p - 1$.
* `TauCeti.isTotallyRamified_cyclotomic_prime`, `TauCeti.ramificationIndex_cyclotomic_prime`,
  `TauCeti.absoluteRamificationIndex_cyclotomic_prime`, `TauCeti.inertiaDegree_cyclotomic_prime`,
  `TauCeti.natCard_residueField_cyclotomic_prime`,
  `TauCeti.adjoin_uniformizer_eq_top_cyclotomic_prime`,
  `TauCeti.adjoin_zetaInteger_eq_top_cyclotomic_prime`: ramification, residue, and monogenic
  integer-ring invariants of $\mathbb{Q}_p(\zeta_p)$.
* `TauCeti.exists_uniformizer_pow_eq_neg_prime`,
  `TauCeti.coe_pow_div_prime_eq_neg_of_pow_pred_eq_neg_prime`: existence of a Dwork uniformizer
  $\pi^{p - 1} = -p$ and the identity $\pi^p / p = -\pi$.
* `TauCeti.zmodEquivResidueField`, `TauCeti.padicDigitZero`, `TauCeti.padicDigitStep`,
  `TauCeti.padicDigitRem`, `TauCeti.padicDigit`, `TauCeti.padicDigitSeriesEquiv`,
  `TauCeti.padicDigitSeriesHomeomorph`: canonical $\mathrm{Fin}\,p$-digit $\pi$-adic expansions
  for local fields of residue cardinality $p$.
* `TauCeti.mem_maximalIdeal_pow_iff_forall_padicDigit_eq_zero`,
  `TauCeti.mem_unitFiltration_one_iff_padicDigit_zero`,
  `TauCeti.mem_unitFiltration_one_not_two_iff_padicDigit`: $\pi$-adic digit criteria for
  $\mathfrak{m}_K^N$, $U_K^{(1)}$, and $U_K^{(1)} \setminus U_K^{(2)}$.
* `TauCeti.exists_localField_cyclotomicField_prime`,
  `TauCeti.exists_localField_cyclotomicField_three`,
  `TauCeti.exists_localField_cyclotomicField_two`: concrete local-field realizations on
  `CyclotomicField p ℚ_[p]` and witnesses at $p = 3$ and $p = 2$.

## References

* Mabud Ali Sarkar, *On the Image of the $p$-adic Logarithm on Annuli of Principal Units*,
  arXiv:2601.18187 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped IntermediateField Nat

namespace TauCeti

/-! ### 1. Ramification and residue invariants of `ℚ_[p](ζ_p)` -/

section CyclotomicPrime

section BasicInvariants

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
  [IsCyclotomicExtension {p} ℚ_[p] K]

/-- A prime-level cyclotomic extension `K / ℚ_[p]` is finite-dimensional over `ℚ_[p]`. -/
theorem finite_cyclotomic_prime : Module.Finite ℚ_[p] K :=
  IsCyclotomicExtension.finite {p} ℚ_[p] K

variable [ValuativeRel K]

/-- The distinguished primitive `p`-th root of unity in `K` lies in the integer ring `𝒪[K]`. -/
theorem zeta_mem_integerRing_cyclotomic_prime :
    IsCyclotomicExtension.zeta p ℚ_[p] K ∈ 𝒪[K] :=
  mem_integerRing_of_isPrimitiveRoot (Fact.out : p.Prime).pos
    (IsCyclotomicExtension.zeta_spec p ℚ_[p] K)

/-- The distinguished primitive `p`-th root of unity viewed as an element of `𝒪[K]`. -/
noncomputable def zetaInteger : 𝒪[K] :=
  ⟨IsCyclotomicExtension.zeta p ℚ_[p] K, zeta_mem_integerRing_cyclotomic_prime p K⟩

/-- Defining formula for `zetaInteger`. -/
theorem zetaInteger_def :
    zetaInteger p K =
      ⟨IsCyclotomicExtension.zeta p ℚ_[p] K, zeta_mem_integerRing_cyclotomic_prime p K⟩ := rfl

/-- Coercion of `zetaInteger p K` to `K` equals `IsCyclotomicExtension.zeta p ℚ_[p] K`. -/
@[simp, grind =]
theorem coe_zetaInteger : (zetaInteger p K : K) = IsCyclotomicExtension.zeta p ℚ_[p] K := rfl

/-- The integral primitive `p`-th root of unity satisfies `ζ₀ ^ p = 1`. -/
@[simp]
theorem zetaInteger_pow_eq_one : zetaInteger p K ^ p = 1 :=
  Subtype.ext <| by
    simpa using (IsCyclotomicExtension.zeta_spec p ℚ_[p] K).pow_eq_one

/-- The element `ζ_p - 1` viewed in the integer ring `𝒪[K]`. -/
noncomputable def zetaSubOneInteger : 𝒪[K] :=
  zetaInteger p K - 1

/-- Defining formula for `zetaSubOneInteger`. -/
theorem zetaSubOneInteger_def : zetaSubOneInteger p K = zetaInteger p K - 1 := rfl

/-- Coercion of `zetaSubOneInteger p K` to `K` equals `IsCyclotomicExtension.zeta p ℚ_[p] K - 1`.
-/
@[simp, grind =]
theorem coe_zetaSubOneInteger :
    (zetaSubOneInteger p K : K) = IsCyclotomicExtension.zeta p ℚ_[p] K - 1 := rfl

end BasicInvariants

section LocalFieldInvariants

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [IsCyclotomicExtension {p} ℚ_[p] K]

/-- Canonical `FinitePadicExtension K p` structure on a local field model of `ℚ_[p](ζ_p)`. -/
@[instance_reducible]
noncomputable def cyclotomicPrimeFinitePadicExtension : FinitePadicExtension K p :=
  let _ : Module.Finite ℚ_[p] K := finite_cyclotomic_prime p K
  FinitePadicExtension.ofInstances K p

/-- The underlying `ℚ_[p]`-algebra of `cyclotomicPrimeFinitePadicExtension p K` coincides with
the ambient `Algebra ℚ_[p] K` instance. -/
theorem cyclotomicPrimeFinitePadicExtension_algebra :
    (cyclotomicPrimeFinitePadicExtension p K).algebra = ‹Algebra ℚ_[p] K› := rfl

private noncomputable def shiftedCyclotomicPoly : 𝒪[ℚ_[p]][X] :=
  (Polynomial.cyclotomic p 𝒪[ℚ_[p]]).comp (X + 1)

private lemma shiftedCyclotomicPoly_isEisensteinAt :
    (shiftedCyclotomicPoly p).IsEisensteinAt 𝓂[ℚ_[p]] := by
  have hp_irr : Irreducible (p : 𝒪[ℚ_[p]]) := TauCeti.Padic.irreducible_natCast_self p
  have h := Polynomial.cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_of_prime p hp_irr.prime 0
  rw [pow_one, ← hp_irr.maximalIdeal_eq] at h
  exact h

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma shiftedCyclotomicPoly_isRoot_zetaSubOne :
    ((shiftedCyclotomicPoly p).map (algebraMap 𝒪[ℚ_[p]] 𝒪[K])).IsRoot (zetaSubOneInteger p K) := by
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  apply Subtype.ext
  change algebraMap 𝒪[K] K (Polynomial.eval₂ (algebraMap 𝒪[ℚ_[p]] 𝒪[K])
    (zetaSubOneInteger p K) (shiftedCyclotomicPoly p)) = 0
  rw [Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq 𝒪[ℚ_[p]] 𝒪[K] K,
    IsScalarTower.algebraMap_eq 𝒪[ℚ_[p]] ℚ_[p] K]
  change (Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap 𝒪[ℚ_[p]] ℚ_[p]))
    (zetaSubOneInteger p K : K) (shiftedCyclotomicPoly p)) = 0
  rw [← Polynomial.eval₂_map, shiftedCyclotomicPoly, Polynomial.map_comp,
    Polynomial.map_cyclotomic, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_comp, Polynomial.map_cyclotomic,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change (Polynomial.cyclotomic p K).eval
    ((IsCyclotomicExtension.zeta p ℚ_[p] K - 1) + 1) = 0
  rw [sub_add_cancel]
  exact (IsCyclotomicExtension.zeta_spec p ℚ_[p] K).isRoot_cyclotomic (Fact.out : p.Prime).pos

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension ℚ_[p] K] in
private lemma adjoin_zetaSubOne_eq_top :
    ℚ_[p]⟮(zetaSubOneInteger p K : K)⟯ = ⊤ := by
  have hfin : Module.Finite ℚ_[p] K := finite_cyclotomic_prime p K
  have halg : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  have hadj_zeta : Algebra.adjoin ℚ_[p] {IsCyclotomicExtension.zeta p ℚ_[p] K} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top
      (IsCyclotomicExtension.zeta_spec p ℚ_[p] K)
  have htop_zeta : ℚ_[p]⟮IsCyclotomicExtension.zeta p ℚ_[p] K⟯ = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (halg.isAlgebraic _),
      hadj_zeta, IntermediateField.top_toSubalgebra]
  refine top_le_iff.mp (htop_zeta ▸ IntermediateField.adjoin_simple_le_iff.mpr ?_)
  have hz : IsCyclotomicExtension.zeta p ℚ_[p] K = (zetaSubOneInteger p K : K) + 1 := by
    rw [coe_zetaSubOneInteger, sub_add_cancel]
  rw [hz]
  exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] _) (one_mem _)

/-- In any local-field model `K` of `ℚ_[p](ζ_p)`, `ζ_p - 1` is a uniformizer of `𝒪[K]`. -/
theorem irreducible_zetaSubOneInteger_cyclotomic_prime :
    Irreducible (zetaSubOneInteger p K) :=
  irreducible_of_eisenstein_adjoin_eq_top (shiftedCyclotomicPoly p)
    (shiftedCyclotomicPoly_isEisensteinAt p) (zetaSubOneInteger p K)
    (shiftedCyclotomicPoly_isRoot_zetaSubOne p K) (adjoin_zetaSubOne_eq_top p K)

/-- Any local-field model `K` of `ℚ_[p](ζ_p)` is totally ramified over `ℚ_[p]`. -/
theorem isTotallyRamified_cyclotomic_prime : IsTotallyRamified ℚ_[p] K :=
  isTotallyRamified_of_eisenstein_adjoin_eq_top (shiftedCyclotomicPoly_isEisensteinAt p)
    (shiftedCyclotomicPoly_isRoot_zetaSubOne p K) (adjoin_zetaSubOne_eq_top p K)

/-- The relative ramification index `e(K / ℚ_[p])` of `ℚ_[p](ζ_p)` equals `p - 1`. -/
theorem ramificationIndex_cyclotomic_prime : ramificationIndex ℚ_[p] K = p - 1 := by
  have he := ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top
    (shiftedCyclotomicPoly p) (shiftedCyclotomicPoly_isEisensteinAt p) (zetaSubOneInteger p K)
    (shiftedCyclotomicPoly_isRoot_zetaSubOne p K) (adjoin_zetaSubOne_eq_top p K)
  simpa [shiftedCyclotomicPoly, Nat.totient_prime (Fact.out : p.Prime)] using he

/-- The relative inertia degree `f(K / ℚ_[p])` of `ℚ_[p](ζ_p)` equals `1`. -/
theorem inertiaDegree_cyclotomic_prime : inertiaDegree ℚ_[p] K = 1 :=
  inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top (shiftedCyclotomicPoly p)
    (shiftedCyclotomicPoly_isEisensteinAt p) (zetaSubOneInteger p K)
    (shiftedCyclotomicPoly_isRoot_zetaSubOne p K) (adjoin_zetaSubOne_eq_top p K)

/-- The residue field of `ℚ_[p](ζ_p)` has cardinality `p`. -/
theorem natCard_residueField_cyclotomic_prime : Nat.card 𝓀[K] = p := by
  rw [natCard_residueField ℚ_[p] K, inertiaDegree_cyclotomic_prime p K, pow_one,
    Padic.natCard_residueField p]

/-- The integral root `ζ_p` generates `𝒪[K]` as an `𝒪[ℚ_[p]]`-algebra. -/
theorem adjoin_zetaInteger_eq_top_cyclotomic_prime :
    Algebra.adjoin 𝒪[ℚ_[p]] {zetaInteger p K} = ⊤ := by
  refine top_le_iff.mp ?_
  have htop : Algebra.adjoin 𝒪[ℚ_[p]] {zetaSubOneInteger p K} = ⊤ :=
    (isTotallyRamified_cyclotomic_prime p K).adjoin_eq_top_of_irreducible
      (irreducible_zetaSubOneInteger_cyclotomic_prime p K)
  rw [← htop, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  change zetaSubOneInteger p K ∈ Algebra.adjoin 𝒪[ℚ_[p]] {zetaInteger p K}
  rw [zetaSubOneInteger_def]
  exact sub_mem (Algebra.subset_adjoin rfl) (one_mem _)

end LocalFieldInvariants

section AdjoinUniformizer

/-- Every uniformizer `π ∈ 𝒪[K]` generates `𝒪[K]` as an `𝒪[ℚ_[p]]`-algebra. -/
theorem adjoin_uniformizer_eq_top_cyclotomic_prime (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    {π : 𝒪[K]} (hπ : Irreducible π) : Algebra.adjoin 𝒪[ℚ_[p]] {π} = ⊤ :=
  (isTotallyRamified_cyclotomic_prime p K).adjoin_eq_top_of_irreducible hπ

end AdjoinUniformizer

section AbsoluteInvariants

/-- The absolute ramification index of `ℚ_[p](ζ_p)` equals `p - 1`. -/
theorem absoluteRamificationIndex_cyclotomic_prime (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FinitePadicExtension K p] [IsCyclotomicExtension {p} ℚ_[p] K] :
    absoluteRamificationIndex K p = p - 1 := by
  let _ : FinitePadicExtension ℚ_[p] p :=
    { algebra := Algebra.id ℚ_[p]
      toModuleFinite := inferInstance
      toValuativeExtension := inferInstance }
  have : IsScalarTower ℚ_[p] ℚ_[p] K := IsScalarTower.left ℚ_[p]
  have h := absoluteRamificationIndex_tower ℚ_[p] p K
  rw [absoluteRamificationIndex_padic p, mul_one] at h
  exact h.trans (ramificationIndex_cyclotomic_prime p K)

end AbsoluteInvariants

end CyclotomicPrime

/-! ### 2. Dwork's uniformizer (`π ^ (p - 1) = -p`) -/

section DworkUniformizer

/-- **Existence of Dwork's uniformizer**: in any local-field model `K` of `ℚ_[p](ζ_p)`, there
exists a uniformizer `π ∈ 𝒪[K]` satisfying `π ^ (p - 1) = -(p : 𝒪[K])`. -/
theorem exists_uniformizer_pow_eq_neg_prime (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    ∃ π : 𝒪[K], Irreducible π ∧ π ^ (p - 1) = -(p : 𝒪[K]) := by
  have hp : p.Prime := Fact.out
  let ζ₀ : 𝒪[K] := zetaInteger p K
  let ϖ₀ : 𝒪[K] := zetaSubOneInteger p K
  have hϖ₀ : Irreducible ϖ₀ := irreducible_zetaSubOneInteger_cyclotomic_prime p K
  -- Expand `(p : 𝒪[K]) = ∏ j ∈ [1, p), (1 - ζ₀ ^ j)` and factor out `-ϖ₀` from each term.
  have hprod : ∏ j ∈ Finset.Ico 1 p, (1 - ζ₀ ^ j) = (p : 𝒪[K]) := by
    apply Subtype.ext
    push_cast
    simpa [ζ₀] using prod_one_sub_pow_eq_natCast hp.one_lt
      (IsCyclotomicExtension.zeta_spec p ℚ_[p] K)
  have hterm (j : ℕ) : 1 - ζ₀ ^ j = (-ϖ₀) * ∑ k ∈ Finset.range j, ζ₀ ^ k := by
    have hgeom : (∑ k ∈ Finset.range j, ζ₀ ^ k) * (ζ₀ - 1) = ζ₀ ^ j - 1 := geom_sum_mul ζ₀ j
    have hsub : ζ₀ - 1 = ϖ₀ := rfl
    rw [hsub] at hgeom
    linear_combination hgeom
  let P : 𝒪[K] := ∏ j ∈ Finset.Ico 1 p, ∑ k ∈ Finset.range j, ζ₀ ^ k
  have hfac : -(p : 𝒪[K]) = ϖ₀ ^ (p - 1) * ((-1) ^ p * P) := by
    have h1 : (p : 𝒪[K]) = (-ϖ₀) ^ (p - 1) * P := by
      rw [← hprod]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
      rfl
    have hneg : -((-1 : 𝒪[K]) ^ (p - 1)) = (-1) ^ p := by
      rw [neg_eq_neg_one_mul, ← pow_succ', Nat.sub_add_cancel hp.pos]
    rw [h1, neg_eq_neg_one_mul ϖ₀, mul_pow]
    calc
      -(((-1 : 𝒪[K]) ^ (p - 1) * ϖ₀ ^ (p - 1)) * P)
          = ϖ₀ ^ (p - 1) * (-((-1 : 𝒪[K]) ^ (p - 1)) * P) := by ring
      _ = ϖ₀ ^ (p - 1) * ((-1) ^ p * P) := by rw [hneg]
  let u₀ : 𝒪[K] := (-1) ^ p * P
  -- Compute `residue 𝒪[K] u₀ = 1` using `residue 𝒪[K] ζ₀ = 1` and Wilson's lemma.
  have hres_zeta : residue 𝒪[K] ζ₀ = 1 := by
    have hϖ_mem : ϖ₀ ∈ 𝓂[K] := (IsLocalRing.mem_maximalIdeal _).mpr hϖ₀.not_isUnit
    have h0 : residue 𝒪[K] ϖ₀ = 0 := (IsLocalRing.residue_eq_zero_iff ϖ₀).mpr hϖ_mem
    have hsub : ϖ₀ = ζ₀ - 1 := rfl
    rw [hsub, map_sub, map_one, sub_eq_zero] at h0
    exact h0
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  let _ : CharP 𝓀[K] p := charP_residueField K p
  have hfac_mod : (((p - 1)! : ℕ) : 𝓀[K]) = -1 := by
    have hwilson := congrArg (ZMod.castHom (dvd_refl p) 𝓀[K]) (ZMod.wilsons_lemma p)
    simpa only [map_natCast, map_neg, map_one] using hwilson
  have hres_u₀ : residue 𝒪[K] u₀ = 1 := by
    have hres_sum (j : ℕ) : residue 𝒪[K] (∑ k ∈ Finset.range j, ζ₀ ^ k) = (j : 𝓀[K]) := by
      simp [map_sum, hres_zeta]
    have hres_P : residue 𝒪[K] P = (((p - 1)! : ℕ) : 𝓀[K]) := by
      have hIco : ∏ j ∈ Finset.Ico 1 p, (j : 𝓀[K]) = (((p - 1)! : ℕ) : 𝓀[K]) := by
        rw [← Nat.cast_prod, ← Nat.sub_add_cancel hp.pos, Finset.prod_Ico_id_eq_factorial,
          Nat.add_sub_cancel]
      simpa only [P, map_prod, hres_sum] using hIco
    rw [show u₀ = (-1) ^ p * P from rfl, map_mul, map_pow, map_neg, map_one, hres_P, hfac_mod]
    rcases hp.eq_two_or_odd' with rfl | hp_odd
    · have h2 : (2 : 𝓀[K]) = 0 := CharP.cast_eq_zero 𝓀[K] 2
      linear_combination -h2
    · rw [hp_odd.neg_one_pow]
      ring
  -- Lift `u₀` into `U(K, 1)` and extract its `(p - 1)`-st root via `powMonoidHom`.
  have hu₀_unit : IsUnit u₀ :=
    (IsLocalRing.residue_ne_zero_iff_isUnit u₀).mp (by rw [hres_u₀]; exact one_ne_zero)
  let u : 𝒪[K]ˣ := hu₀_unit.unit
  let uK : Kˣ := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u
  have huK : uK ∈ unitFiltration K 1 :=
    (mem_unitFiltration_one_iff_residue_eq_one u).mpr (by simpa [u] using hres_u₀)
  have hpred_unit : IsUnit ((p - 1 : ℕ) : 𝒪[K]) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, Ne,
      CharP.cast_eq_zero_iff 𝓀[K] p (p - 1)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos zero_lt_one)
  obtain ⟨w, hw⟩ :=
    (powMonoidHom_unitFiltration_succ_bijective_of_isUnit (K := K) hpred_unit 0).2 ⟨uK, huK⟩
  let w₀ : 𝒪[K]ˣ := unitFiltrationToIntegerUnits 1 w
  have hw₀_pow : (w₀ : 𝒪[K]) ^ (p - 1) = u₀ := by
    have hmap : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) (w₀ ^ (p - 1)) =
        Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u := by
      rw [map_pow, unitsMap_subtype_unitFiltrationToIntegerUnits]
      exact congrArg Subtype.val hw
    have hu_eq : w₀ ^ (p - 1) = u :=
      Units.map_injective (f := (Subring.subtype 𝒪[K] : 𝒪[K] →* K)) Subtype.coe_injective hmap
    simpa [u] using congrArg Units.val hu_eq
  refine ⟨ϖ₀ * (w₀ : 𝒪[K]), (irreducible_mul_isUnit w₀.isUnit).mpr hϖ₀, ?_⟩
  rw [mul_pow, hw₀_pow, ← hfac]

/-- Field-level identity for a Dwork uniformizer `π ∈ 𝒪[K]` with `π ^ (p - 1) = -(p : 𝒪[K])`:
`(π : K) ^ (p - 1) = -(p : K)` and `(π : K) ^ p / (p : K) = -(π : K)`. -/
theorem coe_pow_div_prime_eq_neg_of_pow_pred_eq_neg_prime {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [ValuativeRel K] {π : 𝒪[K]} (hπ : Irreducible π)
    (hpow : π ^ (p - 1) = -(p : 𝒪[K])) :
    (π : K) ^ (p - 1) = -(p : K) ∧ (π : K) ^ p / (p : K) = -(π : K) := by
  have hp : p.Prime := Fact.out
  have hcoe : (π : K) ^ (p - 1) = -(p : K) := by
    simpa only [SubmonoidClass.coe_pow, Subring.coe_neg, Subring.coe_natCast] using
      congrArg (Subtype.val : 𝒪[K] → K) hpow
  have hπK : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hpK : (p : K) ≠ 0 := by
    intro h0
    have hpow0 : (π : K) ^ (p - 1) = 0 := by rw [hcoe, h0, neg_zero]
    exact pow_ne_zero (p - 1) hπK hpow0
  refine ⟨hcoe, ?_⟩
  have hsplit : (π : K) ^ p = -(p : K) * (π : K) := by
    calc
      (π : K) ^ p = (π : K) ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.pos]
      _ = (π : K) ^ (p - 1) * (π : K) := pow_succ (π : K) (p - 1)
      _ = -(p : K) * (π : K) := by rw [hcoe]
  rw [hsplit, neg_mul, neg_div, mul_div_cancel_left₀ _ hpK]

end DworkUniformizer

/-! ### 3. Canonical `Fin p`-digit `π`-adic expansions when `Nat.card 𝓀[K] = p` -/

section PadicDigitExpansion

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma val_one_fin {q : ℕ} [Fact q.Prime] : ((1 : Fin q) : ℕ) = 1 := by
  simp [Nat.mod_eq_of_lt (Fact.out : q.Prime).one_lt]

/-- If the residue field `𝓀[K]` has prime cardinality `p`, then `𝓀[K]` has characteristic `p`. -/
theorem charP_residueField_of_natCard (hcard : Nat.card 𝓀[K] = p) : CharP 𝓀[K] p := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have hcard' : Fintype.card 𝓀[K] = p := by rwa [← Nat.card_eq_fintype_card]
  exact (CharP.charP_iff_prime_eq_zero Fact.out).2 (hcard' ▸ Nat.cast_card_eq_zero 𝓀[K])

/-- If `Nat.card 𝓀[K] = p` for a prime `p`, then `ringChar 𝓀[K] = p`. -/
theorem ringChar_residueField_eq_of_natCard (hcard : Nat.card 𝓀[K] = p) : ringChar 𝓀[K] = p :=
  @ringChar.eq 𝓀[K] _ p (charP_residueField_of_natCard hcard)

/-- Canonical ring isomorphism `ZMod p ≃+* 𝓀[K]` when `Nat.card 𝓀[K] = p`. -/
noncomputable def zmodEquivResidueField (hcard : Nat.card 𝓀[K] = p) : ZMod p ≃+* 𝓀[K] :=
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  ZMod.ringEquivOfPrime 𝓀[K] Fact.out (by rwa [← Nat.card_eq_fintype_card])

/-- Defining formula for `zmodEquivResidueField`. -/
theorem zmodEquivResidueField_def (hcard : Nat.card 𝓀[K] = p) :
    zmodEquivResidueField hcard =
      (let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
       ZMod.ringEquivOfPrime 𝓀[K] Fact.out (by rwa [← Nat.card_eq_fintype_card])) := rfl

/-- Canonical `0`-th `Fin p`-digit of `x ∈ 𝒪[K]` extracted from `residue 𝒪[K] x` along
`zmodEquivResidueField hcard`. -/
noncomputable def padicDigitZero (hcard : Nat.card 𝓀[K] = p) (x : 𝒪[K]) : Fin p :=
  ⟨((zmodEquivResidueField hcard).symm (residue 𝒪[K] x)).val, ZMod.val_lt _⟩

/-- Defining formula for `padicDigitZero`. -/
theorem padicDigitZero_def (hcard : Nat.card 𝓀[K] = p) (x : 𝒪[K]) :
    padicDigitZero hcard x =
      ⟨((zmodEquivResidueField hcard).symm (residue 𝒪[K] x)).val, ZMod.val_lt _⟩ := rfl

/-- Casting the `0`-th `Fin p`-digit of `x` to `𝓀[K]` recovers `residue 𝒪[K] x`. -/
@[simp]
theorem natCast_padicDigitZero_residue (hcard : Nat.card 𝓀[K] = p) (x : 𝒪[K]) :
    ((padicDigitZero hcard x : ℕ) : 𝓀[K]) = residue 𝒪[K] x := by
  have hval : (padicDigitZero hcard x : ℕ) =
      ((zmodEquivResidueField hcard).symm (residue 𝒪[K] x)).val := rfl
  rw [hval, ← map_natCast (zmodEquivResidueField hcard), ZMod.natCast_zmod_val,
    RingEquiv.apply_symm_apply]

/-- Subtracting the `0`-th `Fin p`-digit from `x ∈ 𝒪[K]` lies in `𝓂[K]`. -/
theorem sub_padicDigitZero_mem_maximalIdeal (hcard : Nat.card 𝓀[K] = p) (x : 𝒪[K]) :
    x - ((padicDigitZero hcard x : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_natCast, natCast_padicDigitZero_residue,
    sub_self]

/-- Uniqueness characterization of `padicDigitZero` modulo `𝓂[K]`. -/
theorem eq_padicDigitZero_iff (hcard : Nat.card 𝓀[K] = p) {x : 𝒪[K]} {a : Fin p} :
    padicDigitZero hcard x = a ↔ x - ((a : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
  refine ⟨fun h ↦ h ▸ sub_padicDigitZero_mem_maximalIdeal hcard x, fun h ↦ ?_⟩
  have hres : residue 𝒪[K] x = ((a : ℕ) : 𝓀[K]) := by
    rw [← sub_eq_zero, ← map_natCast (residue 𝒪[K]), ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    exact h
  apply Fin.ext
  have hval : (padicDigitZero hcard x : ℕ) =
      ((zmodEquivResidueField hcard).symm (residue 𝒪[K] x)).val := rfl
  rw [hval, hres, ← map_natCast (zmodEquivResidueField hcard), RingEquiv.symm_apply_apply,
    ZMod.val_natCast_of_lt a.isLt]

/-- The `0`-th `Fin p`-digit of `0` is `0`. -/
@[simp, grind =]
theorem padicDigitZero_zero (hcard : Nat.card 𝓀[K] = p) : padicDigitZero hcard 0 = 0 :=
  (eq_padicDigitZero_iff hcard).mpr (by simp)

/-- The `0`-th `Fin p`-digit of `1` is `1`. -/
@[simp, grind =]
theorem padicDigitZero_one (hcard : Nat.card 𝓀[K] = p) : padicDigitZero hcard 1 = 1 := by
  refine (eq_padicDigitZero_iff hcard).mpr ?_
  rw [val_one_fin, Nat.cast_one, sub_self]
  exact zero_mem _

/-- The `0`-th `Fin p`-digit of `(a : ℕ)` for `a : Fin p` is `a`. -/
@[simp, grind =]
theorem padicDigitZero_natCast_fin (hcard : Nat.card 𝓀[K] = p) (a : Fin p) :
    padicDigitZero hcard ((a : ℕ) : 𝒪[K]) = a :=
  (eq_padicDigitZero_iff hcard).mpr (by simp)

/-- The `0`-th `Fin p`-digit of `(a : ℕ) + π * y` is `a` for any uniformizer `π`. -/
@[simp, grind =]
theorem padicDigitZero_natCast_add_mul (hcard : Nat.card 𝓀[K] = p) {π : 𝒪[K]}
    (hπ : Irreducible π) (a : Fin p) (y : 𝒪[K]) :
    padicDigitZero hcard (((a : ℕ) : 𝒪[K]) + π * y) = a := by
  refine (eq_padicDigitZero_iff hcard).mpr ?_
  rw [add_sub_cancel_left]
  exact Ideal.mul_mem_right y 𝓂[K] (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)

/-- The `0`-th `Fin p`-digit of `π * y` is `0` for any uniformizer `π`. -/
@[simp, grind =]
theorem padicDigitZero_mul_uniformizer (hcard : Nat.card 𝓀[K] = p) {π : 𝒪[K]}
    (hπ : Irreducible π) (y : 𝒪[K]) :
    padicDigitZero hcard (π * y) = 0 := by
  simpa using padicDigitZero_natCast_add_mul hcard hπ 0 y

variable {π : 𝒪[K]}

/-- For a uniformizer `π ∈ 𝒪[K]` and `x ∈ 𝒪[K]`, there exists a unique `y ∈ 𝒪[K]` such that
`x - (padicDigitZero hcard x : ℕ) = π * y`. -/
theorem existsUnique_mul_eq_sub_padicDigitZero (hcard : Nat.card 𝓀[K] = p)
    (hπ : Irreducible π) (x : 𝒪[K]) :
    ∃! y : 𝒪[K], x - ((padicDigitZero hcard x : ℕ) : 𝒪[K]) = π * y := by
  have hmem : x - ((padicDigitZero hcard x : ℕ) : 𝒪[K]) ∈ Ideal.span {π} :=
    hπ.maximalIdeal_eq ▸ sub_padicDigitZero_mem_maximalIdeal hcard x
  rcases Ideal.mem_span_singleton.mp hmem with ⟨y, hy⟩
  exact ⟨y, hy, fun y' hy' ↦ mul_left_cancel₀ hπ.ne_zero (hy'.symm.trans hy)⟩

/-- One-step `π`-adic quotient `δ_π(x) ∈ 𝒪[K]` satisfying `x - d₀(x) = π * δ_π(x)`. -/
noncomputable def padicDigitStep (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (x : 𝒪[K]) : 𝒪[K] :=
  (existsUnique_mul_eq_sub_padicDigitZero hcard hπ x).choose

/-- Defining formula for `padicDigitStep`. -/
theorem padicDigitStep_def (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    padicDigitStep hcard hπ x =
      (existsUnique_mul_eq_sub_padicDigitZero hcard hπ x).choose := rfl

/-- Defining equation `x - (padicDigitZero hcard x : ℕ) = π * padicDigitStep hcard hπ x`. -/
theorem padicDigitStep_spec (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    x - ((padicDigitZero hcard x : ℕ) : 𝒪[K]) = π * padicDigitStep hcard hπ x :=
  (existsUnique_mul_eq_sub_padicDigitZero hcard hπ x).choose_spec.1

/-- Multiplying `padicDigitStep hcard hπ x` by `π` recovers `x - d₀(x)`. -/
@[simp, grind =]
theorem mul_padicDigitStep (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    π * padicDigitStep hcard hπ x = x - ((padicDigitZero hcard x : ℕ) : 𝒪[K]) :=
  (padicDigitStep_spec hcard hπ x).symm

/-- One-step decomposition `x = (padicDigitZero hcard x : ℕ) + π * padicDigitStep hcard hπ x`. -/
theorem eq_natCast_add_mul_padicDigitStep (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (x : 𝒪[K]) :
    x = ((padicDigitZero hcard x : ℕ) : 𝒪[K]) + π * padicDigitStep hcard hπ x := by simp

/-- Uniqueness characterization of `padicDigitStep`. -/
theorem eq_padicDigitStep_iff (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    {x y : 𝒪[K]} :
    y = padicDigitStep hcard hπ x ↔ x - ((padicDigitZero hcard x : ℕ) : 𝒪[K]) = π * y :=
  ⟨fun hy ↦ hy ▸ padicDigitStep_spec hcard hπ x,
    (existsUnique_mul_eq_sub_padicDigitZero hcard hπ x).choose_spec.2 y⟩

/-- The one-step `π`-adic quotient of `0` is `0`. -/
@[simp, grind =]
theorem padicDigitStep_zero (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) :
    padicDigitStep hcard hπ 0 = 0 :=
  ((eq_padicDigitStep_iff hcard hπ).mpr (by simp)).symm

/-- The one-step `π`-adic quotient of `1` is `0`. -/
@[simp, grind =]
theorem padicDigitStep_one (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) :
    padicDigitStep hcard hπ 1 = 0 := by
  refine ((eq_padicDigitStep_iff hcard hπ).mpr ?_).symm
  rw [padicDigitZero_one, val_one_fin, Nat.cast_one, sub_self, mul_zero]

/-- The one-step `π`-adic quotient of `(a : ℕ)` for `a : Fin p` is `0`. -/
@[simp, grind =]
theorem padicDigitStep_natCast_fin (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (a : Fin p) :
    padicDigitStep hcard hπ ((a : ℕ) : 𝒪[K]) = 0 :=
  ((eq_padicDigitStep_iff hcard hπ).mpr (by simp)).symm

/-- The one-step `π`-adic quotient of `(a : ℕ) + π * y` equals `y`. -/
@[simp, grind =]
theorem padicDigitStep_natCast_add_mul (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (a : Fin p) (y : 𝒪[K]) :
    padicDigitStep hcard hπ (((a : ℕ) : 𝒪[K]) + π * y) = y := by
  symm
  rw [eq_padicDigitStep_iff hcard hπ, padicDigitZero_natCast_add_mul hcard hπ, add_sub_cancel_left]

/-- The one-step `π`-adic quotient of `π * y` equals `y`. -/
@[simp, grind =]
theorem padicDigitStep_mul_uniformizer (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (y : 𝒪[K]) :
    padicDigitStep hcard hπ (π * y) = y := by
  simpa using padicDigitStep_natCast_add_mul hcard hπ 0 y

/-- Iterated `n`-th `π`-adic remainder `r_{π, n}(x) ∈ 𝒪[K]`. -/
noncomputable def padicDigitRem (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) :
    ℕ → 𝒪[K] → 𝒪[K]
  | 0, x => x
  | n + 1, x => padicDigitStep hcard hπ (padicDigitRem hcard hπ n x)

/-- Characterization of `padicDigitRem` as the `n`-th iterate of `padicDigitStep`. -/
theorem padicDigitRem_def (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ)
    (x : 𝒪[K]) :
    padicDigitRem hcard hπ n x = (padicDigitStep hcard hπ)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- The `0`-th `π`-adic remainder of `x` is `x`. -/
@[simp, grind =]
theorem padicDigitRem_zero (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    padicDigitRem hcard hπ 0 x = x := rfl

/-- Recursive step `r_{π, n + 1}(x) = δ_π(r_{π, n}(x))`. -/
@[simp, grind =]
theorem padicDigitRem_succ (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ)
    (x : 𝒪[K]) :
    padicDigitRem hcard hπ (n + 1) x = padicDigitStep hcard hπ (padicDigitRem hcard hπ n x) := rfl

/-- Commuting step identity `r_{π, n + 1}(x) = r_{π, n}(δ_π(x))`. -/
theorem padicDigitRem_succ' (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ)
    (x : 𝒪[K]) :
    padicDigitRem hcard hπ (n + 1) x = padicDigitRem hcard hπ n (padicDigitStep hcard hπ x) := by
  rw [padicDigitRem_def, padicDigitRem_def, Function.iterate_succ_apply]

/-- Every `π`-adic remainder of `0` is `0`. -/
@[simp, grind =]
theorem padicDigitRem_zero_right (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ) :
    padicDigitRem hcard hπ n 0 = 0 := by induction n <;> simp [*]

/-- The `n`-th `Fin p`-digit `a_n(x)` of `x ∈ 𝒪[K]` with respect to a uniformizer `π ∈ 𝒪[K]`. -/
noncomputable def padicDigit (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ)
    (x : 𝒪[K]) : Fin p :=
  padicDigitZero hcard (padicDigitRem hcard hπ n x)

/-- Defining formula for `padicDigit`. -/
theorem padicDigit_def (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ) (x : 𝒪[K]) :
    padicDigit hcard hπ n x = padicDigitZero hcard (padicDigitRem hcard hπ n x) := rfl

/-- The `0`-th `π`-adic digit of `x` is `padicDigitZero hcard x`. -/
@[simp, grind =]
theorem padicDigit_zero (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    padicDigit hcard hπ 0 x = padicDigitZero hcard x := rfl

/-- Shift identity `a_{n + 1}(x) = a_n(δ_π(x))` for `π`-adic digits. -/
theorem padicDigit_succ (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ)
    (x : 𝒪[K]) :
    padicDigit hcard hπ (n + 1) x = padicDigit hcard hπ n (padicDigitStep hcard hπ x) :=
  congrArg (padicDigitZero hcard) (padicDigitRem_succ' hcard hπ n x)

/-- Every `π`-adic digit of `0` is `0`. -/
@[simp, grind =]
theorem padicDigit_zero_right (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ) :
    padicDigit hcard hπ n 0 = 0 := by simp [padicDigit_def]

/-- The `n`-th `π`-adic digit of `1` is `1` at `n = 0` and `0` for `n > 0`. -/
@[simp, grind =]
theorem padicDigit_one (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ) :
    padicDigit hcard hπ n 1 = if n = 0 then 1 else 0 := by
  cases n <;> simp [padicDigit_succ]

/-- The `n`-th `π`-adic digit of `(a : ℕ)` for `a : Fin p` is `a` at `n = 0` and `0` for
`n > 0`. -/
@[simp, grind =]
theorem padicDigit_natCast_fin (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ)
    (a : Fin p) :
    padicDigit hcard hπ n ((a : ℕ) : 𝒪[K]) = if n = 0 then a else 0 := by
  cases n <;> simp [padicDigit_succ]

/-- The `(n + 1)`-st `π`-adic digit of `(a : ℕ) + π * y` equals the `n`-th digit of `y`. -/
@[simp, grind =]
theorem padicDigit_add_mul_succ (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (n : ℕ)
    (a : Fin p) (y : 𝒪[K]) :
    padicDigit hcard hπ (n + 1) (((a : ℕ) : 𝒪[K]) + π * y) = padicDigit hcard hπ n y := by
  rw [padicDigit_succ, padicDigitStep_natCast_add_mul]

/-- Step relation `r_{π, n}(x) = (a_n(x) : ℕ) + π * r_{π, n + 1}(x)` between consecutive
remainders. -/
theorem padicDigitRem_eq_natCast_add_mul_succ (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (n : ℕ) (x : 𝒪[K]) :
    padicDigitRem hcard hπ n x =
      ((padicDigit hcard hπ n x : ℕ) : 𝒪[K]) + π * padicDigitRem hcard hπ (n + 1) x :=
  eq_natCast_add_mul_padicDigitStep hcard hπ (padicDigitRem hcard hπ n x)

/-- Finite truncation identity in `𝒪[K]`: for every `x ∈ 𝒪[K]` and `N ∈ ℕ`,
`x = ∑_{n = 0}^{N - 1} a_n(x) π^n + π^N r_{π, N}(x)`. -/
theorem eq_sum_natCast_mul_pow_add_pow_mul_padicDigitRem (hcard : Nat.card 𝓀[K] = p)
    (hπ : Irreducible π) (x : 𝒪[K]) (N : ℕ) :
    x = (∑ n ∈ Finset.range N, ((padicDigit hcard hπ n x : ℕ) : 𝒪[K]) * π ^ n) +
      π ^ N * padicDigitRem hcard hπ N x := by
  induction N with
  | zero => simp
  | succ N ih =>
    conv_lhs => rw [ih, padicDigitRem_eq_natCast_add_mul_succ hcard hπ N x]
    rw [Finset.sum_range_succ, pow_succ]
    ring

/-- Modulo `𝓂[K] ^ N`, every `x ∈ 𝒪[K]` equals its length-`N` `π`-adic partial sum. -/
theorem sub_sum_natCast_mul_pow_mem_maximalIdeal_pow (hcard : Nat.card 𝓀[K] = p)
    (hπ : Irreducible π) (x : 𝒪[K]) (N : ℕ) :
    x - (∑ n ∈ Finset.range N, ((padicDigit hcard hπ n x : ℕ) : 𝒪[K]) * π ^ n) ∈ 𝓂[K] ^ N := by
  rw [show x - (∑ n ∈ Finset.range N, ((padicDigit hcard hπ n x : ℕ) : 𝒪[K]) * π ^ n) =
      π ^ N * padicDigitRem hcard hπ N x by
    linear_combination eq_sum_natCast_mul_pow_add_pow_mul_padicDigitRem hcard hπ x N]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) N)

end PadicDigitExpansion

section PadicDigitSeries

variable {p : ℕ} {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : 𝒪[K]}

/-- Unconditional summability in `𝒪[K]` of `∑_{n = 0}^∞ c_n π^n` for any `c : ℕ → Fin p`. -/
theorem summable_natCast_mul_pow (hπ : Irreducible π) (c : ℕ → Fin p) :
    Summable (fun n ↦ ((c n : ℕ) : 𝒪[K]) * π ^ n) := by
  have hadic : IsAdic 𝓂[K] := isAdic_maximalIdeal K
  have : NonarchimedeanRing 𝒪[K] := hadic ▸ 𝓂[K].nonarchimedean
  have htop : IsTopologicalAddGroup K := inferInstance
  let _ : UniformSpace K := @IsTopologicalAddGroup.rightUniformSpace K _ _ htop
  have _ : IsUniformAddGroup K := @isUniformAddGroup_of_addCommGroup K _ _ htop
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine IsAdic.tendsto_zero_of_mem_pow hadic (.of_forall fun n ↦ ?_) tendsto_id
  exact Ideal.mul_mem_left _ _
    (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) n)

/-- Unconditional summability in `K` of `∑_{n = 0}^∞ c_n π^n` for any `c : ℕ → Fin p`. -/
theorem summable_coe_natCast_mul_pow (hπ : Irreducible π) (c : ℕ → Fin p) :
    Summable (fun n ↦ ((c n : ℕ) : K) * (π : K) ^ n) := by
  simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow,
    Subring.coe_natCast] using (summable_natCast_mul_pow hπ c).map (Subring.subtype 𝒪[K])
    continuous_subtypeVal

private theorem tsum_sub_sum_natCast_mul_pow_mem_maximalIdeal_pow (hπ : Irreducible π)
    (c : ℕ → Fin p) (N : ℕ) :
    (∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n) -
      (∑ n ∈ Finset.range N, ((c n : ℕ) : 𝒪[K]) * π ^ n) ∈ 𝓂[K] ^ N := by
  rw [← (summable_natCast_mul_pow hπ c).sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine tsum_mem (IsAdic.isClosed_pow (isAdic_maximalIdeal K) N) fun n ↦ ?_
  rw [pow_add, ← mul_assoc]
  exact Ideal.mul_mem_left _ _
    (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) N)

private theorem tsum_natCast_mul_pow_eq_add_mul_shift (hπ : Irreducible π) (c : ℕ → Fin p) :
    (∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n) =
      ((c 0 : ℕ) : 𝒪[K]) + π * ∑' n, ((c (n + 1) : ℕ) : 𝒪[K]) * π ^ n := by
  have hsplit := (summable_natCast_mul_pow hπ c).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, pow_zero, mul_one] at hsplit
  rw [← hsplit]
  congr 1
  have hmul : HasSum (fun n ↦ π * (((c (n + 1) : ℕ) : 𝒪[K]) * π ^ n))
      (π * ∑' n, ((c (n + 1) : ℕ) : 𝒪[K]) * π ^ n) :=
    (summable_natCast_mul_pow hπ (fun n ↦ c (n + 1))).hasSum.mul_left π
  exact (hmul.congr_fun fun n ↦ by rw [pow_succ']; ring).tsum_eq

/-- The residue class of `∑ c_n π^n` equals `((c 0 : ℕ) : 𝓀[K])`. -/
@[simp]
theorem residue_tsum_natCast_mul_pow (hπ : Irreducible π) (c : ℕ → Fin p) :
    residue 𝒪[K] (∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n) = ((c 0 : ℕ) : 𝓀[K]) := by
  rw [tsum_natCast_mul_pow_eq_add_mul_shift hπ c, map_add, map_natCast]
  have hmem : π * (∑' n, ((c (n + 1) : ℕ) : 𝒪[K]) * π ^ n) ∈ 𝓂[K] :=
    Ideal.mul_mem_right _ 𝓂[K] (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)
  rw [(IsLocalRing.residue_eq_zero_iff _).mpr hmem, add_zero]

end PadicDigitSeries

section PadicDigitSeriesExpansion

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : 𝒪[K]}

/-- Every `x ∈ 𝒪[K]` is the unconditional sum in `𝒪[K]` of its `π`-adic series
`∑_{n = 0}^∞ a_n(x) π^n`. -/
theorem hasSum_padicDigit (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    HasSum (fun n ↦ ((padicDigit hcard hπ n x : ℕ) : 𝒪[K]) * π ^ n) x := by
  have hsum := summable_natCast_mul_pow hπ (fun n ↦ padicDigit hcard hπ n x)
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_sub_nhds_zero_iff]
  refine (isAdic_maximalIdeal K).hasBasis_nhds_zero.tendsto_right_iff.mpr fun N _ ↦
    Filter.eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩
  change (∑ i ∈ Finset.range M, ((padicDigit hcard hπ i x : ℕ) : 𝒪[K]) * π ^ i) - x ∈ 𝓂[K] ^ N
  simpa only [neg_sub] using (𝓂[K] ^ N).neg_mem (Ideal.pow_le_pow_right hMN
    (sub_sum_natCast_mul_pow_mem_maximalIdeal_pow hcard hπ x M))

/-- The infinite `π`-adic series of `x ∈ 𝒪[K]` evaluates to `x`. -/
@[simp]
theorem tsum_padicDigit (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    (∑' n, ((padicDigit hcard hπ n x : ℕ) : 𝒪[K]) * π ^ n) = x :=
  (hasSum_padicDigit hcard hπ x).tsum_eq

/-- Every `x ∈ 𝒪[K]` is the unconditional sum in `K` of its coerced `π`-adic series
`∑_{n = 0}^∞ a_n(x) π^n`. -/
theorem hasSum_coe_padicDigit (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    HasSum (fun n ↦ ((padicDigit hcard hπ n x : ℕ) : K) * (π : K) ^ n) (x : K) := by
  simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow,
    Subring.coe_natCast] using (hasSum_padicDigit hcard hπ x).map (Subring.subtype 𝒪[K])
    continuous_subtypeVal

/-- Coerced to `K`, the infinite `π`-adic series of `x ∈ 𝒪[K]` evaluates to `(x : K)`. -/
@[simp]
theorem tsum_coe_padicDigit (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) (x : 𝒪[K]) :
    (∑' n, ((padicDigit hcard hπ n x : ℕ) : K) * (π : K) ^ n) = (x : K) :=
  (hasSum_coe_padicDigit hcard hπ x).tsum_eq

/-- Applying `padicDigitStep hcard hπ` to `∑ c_n π^n` shifts the digit sequence by `1`. -/
@[simp]
theorem padicDigitStep_tsum_natCast_mul_pow (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (c : ℕ → Fin p) :
    padicDigitStep hcard hπ (∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n) =
      ∑' n, ((c (n + 1) : ℕ) : 𝒪[K]) * π ^ n := by
  rw [tsum_natCast_mul_pow_eq_add_mul_shift hπ c, padicDigitStep_natCast_add_mul]

/-- The `n`-th `π`-adic remainder of `∑ c_m π^m` shifts the digit sequence by `n`. -/
@[simp]
theorem padicDigitRem_tsum_natCast_mul_pow (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (n : ℕ) (c : ℕ → Fin p) :
    padicDigitRem hcard hπ n (∑' m, ((c m : ℕ) : 𝒪[K]) * π ^ m) =
      ∑' m, ((c (m + n) : ℕ) : 𝒪[K]) * π ^ m := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [padicDigitRem_succ', padicDigitStep_tsum_natCast_mul_pow hcard hπ c, ih]
    exact tsum_congr fun m ↦ by rw [Nat.add_assoc]

/-- The `n`-th `π`-adic digit of `∑ c_m π^m` recovers `c n`. -/
@[simp]
theorem padicDigit_tsum_natCast_mul_pow (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (n : ℕ) (c : ℕ → Fin p) :
    padicDigit hcard hπ n (∑' m, ((c m : ℕ) : 𝒪[K]) * π ^ m) = c n := by
  rw [padicDigit_def, padicDigitRem_tsum_natCast_mul_pow hcard hπ n c]
  refine (eq_padicDigitZero_iff hcard).mpr ?_
  rw [tsum_natCast_mul_pow_eq_add_mul_shift hπ, Nat.zero_add, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ 𝓂[K] (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)

/-- Uniqueness of `π`-adic digits in `𝒪[K]`: if `∑ c_n π^n` sums to `x ∈ 𝒪[K]`, then
`c n = padicDigit hcard hπ n x` for every `n`. -/
theorem eq_padicDigit_of_hasSum (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    {c : ℕ → Fin p} {x : 𝒪[K]}
    (h : HasSum (fun n ↦ ((c n : ℕ) : 𝒪[K]) * π ^ n) x) (n : ℕ) :
    c n = padicDigit hcard hπ n x := by
  simp [← h.tsum_eq]

/-- Uniqueness of `π`-adic digits in `K`: if `∑ c_n π^n` sums in `K` to `(x : K)`, then
`c n = padicDigit hcard hπ n x` for every `n`. -/
theorem eq_padicDigit_of_hasSum_coe (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    {c : ℕ → Fin p} {x : 𝒪[K]}
    (h : HasSum (fun n ↦ ((c n : ℕ) : K) * (π : K) ^ n) (x : K)) (n : ℕ) :
    c n = padicDigit hcard hπ n x := by
  have hsum_coe : HasSum (fun n ↦ ((c n : ℕ) : K) * (π : K) ^ n)
      ((∑' m, ((c m : ℕ) : 𝒪[K]) * π ^ m : 𝒪[K]) : K) := by
    simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow,
      Subring.coe_natCast] using (summable_natCast_mul_pow hπ c).hasSum.map (Subring.subtype 𝒪[K])
      continuous_subtypeVal
  rw [← Subtype.ext (hsum_coe.unique h), padicDigit_tsum_natCast_mul_pow]

/-- Two `Fin p`-digit sequences have equal `π`-adic series in `𝒪[K]` if and only if they are
equal pointwise. -/
@[simp]
theorem tsum_natCast_mul_pow_eq_iff (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    {c c' : ℕ → Fin p} :
    (∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n) = (∑' n, ((c' n : ℕ) : 𝒪[K]) * π ^ n) ↔ c = c' := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [padicDigit_tsum_natCast_mul_pow] using congrArg (padicDigit hcard hπ n) h

/-- Explicit bijection `(ℕ → Fin p) ≃ 𝒪[K]` given by `π`-adic series summation and `π`-adic
digit extraction. -/
noncomputable def padicDigitSeriesEquiv (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) :
    (ℕ → Fin p) ≃ 𝒪[K] where
  toFun c := ∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n
  invFun x n := padicDigit hcard hπ n x
  left_inv c := funext fun n ↦ padicDigit_tsum_natCast_mul_pow hcard hπ n c
  right_inv x := tsum_padicDigit hcard hπ x

/-- Evaluation of `padicDigitSeriesEquiv` as a `π`-adic series in `𝒪[K]`. -/
@[simp, grind =]
theorem padicDigitSeriesEquiv_apply (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (c : ℕ → Fin p) :
    padicDigitSeriesEquiv hcard hπ c = ∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n := rfl

/-- Evaluation of `(padicDigitSeriesEquiv hcard hπ).symm` as `π`-adic digits. -/
@[simp, grind =]
theorem padicDigitSeriesEquiv_symm_apply (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (x : 𝒪[K]) (n : ℕ) :
    (padicDigitSeriesEquiv hcard hπ).symm x n = padicDigit hcard hπ n x := rfl

/-- Continuity of `padicDigitSeriesEquiv hcard hπ : (ℕ → Fin p) → 𝒪[K]`. -/
theorem continuous_padicDigitSeriesEquiv (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) :
    Continuous (padicDigitSeriesEquiv hcard hπ) := by
  have hadic : IsAdic 𝓂[K] := isAdic_maximalIdeal K
  rw [continuous_iff_continuousAt]
  intro c₀
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine hadic.hasBasis_nhds_zero.tendsto_right_iff.mpr fun N _ ↦ ?_
  have hev : ∀ᶠ c : ℕ → Fin p in 𝓝 c₀, ∀ n ∈ Finset.range N, c n = c₀ n := by
    rw [Filter.eventually_all_finset]
    intro n _
    have ht := (continuous_apply n : Continuous fun c : ℕ → Fin p ↦ c n).continuousAt (x := c₀)
    rwa [ContinuousAt, nhds_discrete (Fin p), tendsto_pure] at ht
  filter_upwards [hev] with c hc
  have hsum_eq : (∑ n ∈ Finset.range N, ((c n : ℕ) : 𝒪[K]) * π ^ n) =
      ∑ n ∈ Finset.range N, ((c₀ n : ℕ) : 𝒪[K]) * π ^ n :=
    Finset.sum_congr rfl fun n hn ↦ by rw [hc n hn]
  have h1 := tsum_sub_sum_natCast_mul_pow_mem_maximalIdeal_pow hπ c N
  have h2 := tsum_sub_sum_natCast_mul_pow_mem_maximalIdeal_pow hπ c₀ N
  rw [hsum_eq] at h1
  have hsub : padicDigitSeriesEquiv hcard hπ c - padicDigitSeriesEquiv hcard hπ c₀ =
      ((∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n) -
        ∑ n ∈ Finset.range N, ((c₀ n : ℕ) : 𝒪[K]) * π ^ n) -
      ((∑' n, ((c₀ n : ℕ) : 𝒪[K]) * π ^ n) -
        ∑ n ∈ Finset.range N, ((c₀ n : ℕ) : 𝒪[K]) * π ^ n) := by
    simp only [padicDigitSeriesEquiv_apply]
    ring
  change padicDigitSeriesEquiv hcard hπ c - padicDigitSeriesEquiv hcard hπ c₀ ∈ 𝓂[K] ^ N
  rw [hsub]
  exact (𝓂[K] ^ N).sub_mem h1 h2

/-- Homeomorphism `(ℕ → Fin p) ≃ₜ 𝒪[K]` induced by `π`-adic `Fin p`-digit series summation. -/
noncomputable def padicDigitSeriesHomeomorph (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) :
    (ℕ → Fin p) ≃ₜ 𝒪[K] :=
  ⟨padicDigitSeriesEquiv hcard hπ, continuous_padicDigitSeriesEquiv hcard hπ,
    (continuous_padicDigitSeriesEquiv hcard hπ).continuous_symm_of_equiv_compact_to_t2⟩

/-- Evaluation of `padicDigitSeriesHomeomorph` as a `π`-adic series in `𝒪[K]`. -/
@[simp, grind =]
theorem padicDigitSeriesHomeomorph_apply (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (c : ℕ → Fin p) :
    padicDigitSeriesHomeomorph hcard hπ c = ∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n := rfl

/-- Evaluation of `(padicDigitSeriesHomeomorph hcard hπ).symm` as `π`-adic digits. -/
@[simp, grind =]
theorem padicDigitSeriesHomeomorph_symm_apply (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π)
    (x : 𝒪[K]) (n : ℕ) :
    (padicDigitSeriesHomeomorph hcard hπ).symm x n = padicDigit hcard hπ n x := rfl

/-- The underlying bijection of `padicDigitSeriesHomeomorph` is `padicDigitSeriesEquiv`. -/
@[simp, grind =]
theorem toEquiv_padicDigitSeriesHomeomorph (hcard : Nat.card 𝓀[K] = p) (hπ : Irreducible π) :
    (padicDigitSeriesHomeomorph hcard hπ).toEquiv = padicDigitSeriesEquiv hcard hπ := rfl

/-! ### 4. Filtration criteria via `π`-adic digits -/

private lemma residue_unitFiltrationToIntegerUnits_one (u : unitFiltration K 1) :
    residue 𝒪[K] ((unitFiltrationToIntegerUnits 1 u : 𝒪[K]ˣ) : 𝒪[K]) = 1 :=
  (mem_unitFiltration_one_iff_residue_eq_one _).mp
    (by rw [unitsMap_subtype_unitFiltrationToIntegerUnits]; exact u.property)

/-- An element `x ∈ 𝒪[K]` lies in `𝓂[K] ^ N` if and only if its first `N` `π`-adic digits vanish.
-/
theorem mem_maximalIdeal_pow_iff_forall_padicDigit_eq_zero (hcard : Nat.card 𝓀[K] = p)
    (hπ : Irreducible π) {x : 𝒪[K]} {N : ℕ} :
    x ∈ 𝓂[K] ^ N ↔ ∀ n < N, padicDigit hcard hπ n x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h0 ↦ ?_⟩
  · induction N generalizing x with
    | zero => intro n hn; omega
    | succ N ih =>
      have hx1 : x ∈ 𝓂[K] := Ideal.pow_le_self (Nat.succ_ne_zero N) hx
      have hx0 : padicDigitZero hcard x = 0 :=
        (eq_padicDigitZero_iff hcard).mpr (by simpa using hx1)
      have hstep_mem : padicDigitStep hcard hπ x ∈ 𝓂[K] ^ N := by
        have hmul : π * padicDigitStep hcard hπ x ∈ 𝓂[K] ^ (N + 1) := by
          simpa [hx0] using hx
        rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ']
          at hmul
        rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact (mul_dvd_mul_iff_left hπ.ne_zero).mp hmul
      intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hx0
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        rw [padicDigit_succ]
        exact ih hstep_mem k (Nat.succ_lt_succ_iff.mp hn)
  · have hsum_zero : (∑ n ∈ Finset.range N, ((padicDigit hcard hπ n x : ℕ) : 𝒪[K]) * π ^ n) =
        0 := Finset.sum_eq_zero fun n hn ↦ by
      rw [h0 n (Finset.mem_range.mp hn)]
      simp
    have hmem := sub_sum_natCast_mul_pow_mem_maximalIdeal_pow hcard hπ x N
    simpa [hsum_zero] using hmem

/-- A unit `u : Kˣ` lies in the principal unit group `U(K, 1)` if and only if `u` is represented
by a convergent `π`-adic series `∑_{n = 0}^∞ a_n π^n` with constant digit `a 0 = 1`. -/
theorem mem_unitFiltration_one_iff_padicDigit_zero (hcard : Nat.card 𝓀[K] = p)
    (hπ : Irreducible π) {u : Kˣ} :
    u ∈ unitFiltration K 1 ↔
      ∃ a : ℕ → Fin p, a 0 = 1 ∧ HasSum (fun n ↦ ((a n : ℕ) : K) * (π : K) ^ n) (u : K) := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · let x₀ : 𝒪[K]ˣ := unitFiltrationToIntegerUnits 1 ⟨u, hu⟩
    let x : 𝒪[K] := (x₀ : 𝒪[K])
    have hx_coe : (x : K) = (u : K) := coe_unitFiltrationToIntegerUnits 1 ⟨u, hu⟩
    have hx_res : residue 𝒪[K] x = 1 := residue_unitFiltrationToIntegerUnits_one ⟨u, hu⟩
    refine ⟨fun n ↦ padicDigit hcard hπ n x, ?_, ?_⟩
    · dsimp only
      rw [padicDigit_zero, eq_padicDigitZero_iff, val_one_fin, Nat.cast_one,
        ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, hx_res, sub_self]
    · rw [← hx_coe]
      exact hasSum_coe_padicDigit hcard hπ x
  · rintro ⟨a, ha0, ha⟩
    let y : 𝒪[K] := ∑' n, ((a n : ℕ) : 𝒪[K]) * π ^ n
    have hy_sum : HasSum (fun n ↦ ((a n : ℕ) : K) * (π : K) ^ n) (y : K) := by
      simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow,
        Subring.coe_natCast] using (summable_natCast_mul_pow hπ a).hasSum.map
        (Subring.subtype 𝒪[K]) continuous_subtypeVal
    have hy_eq : (y : K) = (u : K) := hy_sum.unique ha
    have hy_res : residue 𝒪[K] y = 1 := by
      rw [residue_tsum_natCast_mul_pow hπ a, ha0, val_one_fin, Nat.cast_one]
    have hy_unit : IsUnit y :=
      (IsLocalRing.residue_ne_zero_iff_isUnit y).mp (by rw [hy_res]; exact one_ne_zero)
    have hu_map : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) hy_unit.unit = u :=
      Units.ext (by simpa [IsUnit.unit_spec] using hy_eq)
    rw [← hu_map, mem_unitFiltration_one_iff_residue_eq_one]
    simpa [IsUnit.unit_spec] using hy_res

/-- A principal unit `u ∈ U(K, 1)` fails to lie in `U(K, 2)` if and only if its linear `π`-adic
digit `padicDigit hcard hπ 1 x` is nonzero. -/
theorem mem_unitFiltration_one_not_two_iff_padicDigit (hcard : Nat.card 𝓀[K] = p)
    (hπ : Irreducible π) (u : unitFiltration K 1) :
    (u : Kˣ) ∉ unitFiltration K 2 ↔
      padicDigit hcard hπ 1 ((unitFiltrationToIntegerUnits 1 u : 𝒪[K]ˣ) : 𝒪[K]) ≠ 0 := by
  let x₀ : 𝒪[K]ˣ := unitFiltrationToIntegerUnits 1 u
  let x : 𝒪[K] := (x₀ : 𝒪[K])
  have hx_res : residue 𝒪[K] x = 1 := residue_unitFiltrationToIntegerUnits_one u
  have hx0 : padicDigitZero hcard x = 1 := by
    rw [eq_padicDigitZero_iff, val_one_fin, Nat.cast_one, ← IsLocalRing.residue_eq_zero_iff,
      map_sub, map_one, hx_res, sub_self]
  have hx_step : x - 1 = π * padicDigitStep hcard hπ x := by
    rw [← Nat.cast_one, ← val_one_fin (q := p), ← hx0, padicDigitStep_spec]
  have hmem_iff : (u : Kˣ) ∈ unitFiltration K 2 ↔ padicDigit hcard hπ 1 x = 0 := by
    have hu_eq : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) x₀ = (u : Kˣ) :=
      unitsMap_subtype_unitFiltrationToIntegerUnits 1 u
    rw [← hu_eq, show (2 : ℕ) = 1 + 1 from rfl,
      ← RingHom.toMonoidHom_eq_coe (Subring.subtype 𝒪[K]), mem_unitFiltration_succ_congr 1 x₀,
      show (x₀ : 𝒪[K]) - 1 = x - 1 from rfl, hx_step]
    have hstep_mem : π * padicDigitStep hcard hπ x ∈ 𝓂[K] ^ 2 ↔
        padicDigitStep hcard hπ x ∈ 𝓂[K] ^ 1 := by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, pow_one, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton, pow_two, mul_dvd_mul_iff_left hπ.ne_zero]
    rw [show (1 + 1 : ℕ) = 2 from rfl, hstep_mem,
      mem_maximalIdeal_pow_iff_forall_padicDigit_eq_zero hcard hπ]
    constructor
    · intro h
      rw [padicDigit_succ]
      exact h 0 Nat.zero_lt_one
    · intro h n hn
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      simpa [padicDigit_succ] using h
  exact hmem_iff.not

end PadicDigitSeriesExpansion

/-! ### 5. Concrete `CyclotomicField p ℚ_[p]` realizations and `p = 3`, `p = 2` witnesses -/

section ConcreteWitnesses

private lemma exists_unitFiltration_one_not_two_of_uniformizer {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hcard : Nat.card 𝓀[L] = p) {π : 𝒪[L]} (hπ : Irreducible π) :
    ∃ u : unitFiltration L 1, (u : Lˣ) ∉ unitFiltration L 2 := by
  have h1π_unit : IsUnit (1 + π) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_one,
      (IsLocalRing.residue_eq_zero_iff π).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit),
      add_zero]
    exact one_ne_zero
  let uK : Lˣ := Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) h1π_unit.unit
  have huK1 : uK ∈ unitFiltration L 1 := by
    rw [mem_unitFiltration_one_iff_residue_eq_one]
    simp [IsUnit.unit_spec,
      (IsLocalRing.residue_eq_zero_iff π).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)]
  have huK2 : uK ∉ unitFiltration L 2 := by
    have hdig : padicDigit hcard hπ 1
        ((unitFiltrationToIntegerUnits 1 ⟨uK, huK1⟩ : 𝒪[L]ˣ) : 𝒪[L]) ≠ 0 := by
      have hcoe : ((unitFiltrationToIntegerUnits 1 ⟨uK, huK1⟩ : 𝒪[L]ˣ) : 𝒪[L]) =
          ((1 : Fin p) : ℕ) + π * 1 := by
        apply Subtype.ext
        rw [coe_unitFiltrationToIntegerUnits, val_one_fin]
        simp [uK, IsUnit.unit_spec, add_comm]
      rw [hcoe, padicDigit_add_mul_succ, padicDigit_zero, padicDigitZero_one]
      exact fun h ↦ one_ne_zero (by rw [← val_one_fin (q := p), h, Fin.val_zero])
    exact (mem_unitFiltration_one_not_two_iff_padicDigit hcard hπ ⟨uK, huK1⟩).mpr hdig
  exact ⟨⟨uK, huK1⟩, huK2⟩

/-- Every prime-level cyclotomic field `L := CyclotomicField p ℚ_[p]` carries canonical local-field
and `FinitePadicExtension L p` structures with `e(L / ℚ_[p]) = p - 1`, `f(L / ℚ_[p]) = 1`,
`Nat.card 𝓀[L] = p`, and a Dwork uniformizer `π ∈ 𝒪[L]` satisfying `π ^ (p - 1) = -p`. -/
theorem exists_localField_cyclotomicField_prime (p : ℕ) [Fact p.Prime] :
    ∃ (_ : ValuativeRel (CyclotomicField p ℚ_[p]))
      (_ : TopologicalSpace (CyclotomicField p ℚ_[p]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField p ℚ_[p]))
      (_ : ValuativeExtension ℚ_[p] (CyclotomicField p ℚ_[p]))
      (_ : FinitePadicExtension (CyclotomicField p ℚ_[p]) p),
      Nontrivial (CyclotomicField p ℚ_[p]) ∧
      ramificationIndex ℚ_[p] (CyclotomicField p ℚ_[p]) = p - 1 ∧
      absoluteRamificationIndex (CyclotomicField p ℚ_[p]) p = p - 1 ∧
      inertiaDegree ℚ_[p] (CyclotomicField p ℚ_[p]) = 1 ∧
      Nat.card 𝓀[CyclotomicField p ℚ_[p]] = p ∧
      ∃ π : 𝒪[CyclotomicField p ℚ_[p]],
        Irreducible π ∧ π ^ (p - 1) = -(p : 𝒪[CyclotomicField p ℚ_[p]]) := by
  let _ : Module.Finite ℚ_[p] (CyclotomicField p ℚ_[p]) :=
    finite_cyclotomic_prime p (CyclotomicField p ℚ_[p])
  let _ : ValuativeRel (CyclotomicField p ℚ_[p]) :=
    algebraicExtensionValuativeRel ℚ_[p] (CyclotomicField p ℚ_[p])
  let _ : TopologicalSpace (CyclotomicField p ℚ_[p]) :=
    algebraicExtensionNormedFieldTopology ℚ_[p] (CyclotomicField p ℚ_[p])
  have _ : IsNonarchimedeanLocalField (CyclotomicField p ℚ_[p]) :=
    finiteExtension_isNonarchimedeanLocalField ℚ_[p] (CyclotomicField p ℚ_[p])
  have _ : ValuativeExtension ℚ_[p] (CyclotomicField p ℚ_[p]) :=
    algebraicExtension_valuativeExtension ℚ_[p] (CyclotomicField p ℚ_[p])
  have hcyc : IsCyclotomicExtension {p} ℚ_[p] (CyclotomicField p ℚ_[p]) := inferInstance
  let hFPE : FinitePadicExtension (CyclotomicField p ℚ_[p]) p :=
    cyclotomicPrimeFinitePadicExtension p (CyclotomicField p ℚ_[p])
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hFPE, inferInstance,
    ramificationIndex_cyclotomic_prime p (CyclotomicField p ℚ_[p]), ?_,
    inertiaDegree_cyclotomic_prime p (CyclotomicField p ℚ_[p]),
    natCard_residueField_cyclotomic_prime p (CyclotomicField p ℚ_[p]),
    exists_uniformizer_pow_eq_neg_prime p (CyclotomicField p ℚ_[p])⟩
  let _ := hFPE
  exact @absoluteRamificationIndex_cyclotomic_prime p _ (CyclotomicField p ℚ_[p]) _ _ _ _ hFPE hcyc

/-- Concrete witness at `p = 3`: `CyclotomicField 3 ℚ_[3]` has `e = 2`, `f = 1`, `#𝓀 = 3`, a
Dwork uniformizer `π` with `π ^ 2 = -3` and `(π : L) ^ 3 / 3 = -π`, and `1 + π ∈ U(L, 1) \ U(L, 2)`.
-/
theorem exists_localField_cyclotomicField_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (_ : ValuativeRel (CyclotomicField 3 ℚ_[3]))
      (_ : TopologicalSpace (CyclotomicField 3 ℚ_[3]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 3 ℚ_[3]))
      (_ : ValuativeExtension ℚ_[3] (CyclotomicField 3 ℚ_[3]))
      (_ : FinitePadicExtension (CyclotomicField 3 ℚ_[3]) 3),
      Nontrivial (CyclotomicField 3 ℚ_[3]) ∧
      ramificationIndex ℚ_[3] (CyclotomicField 3 ℚ_[3]) = 2 ∧
      absoluteRamificationIndex (CyclotomicField 3 ℚ_[3]) 3 = 2 ∧
      inertiaDegree ℚ_[3] (CyclotomicField 3 ℚ_[3]) = 1 ∧
      Nat.card 𝓀[CyclotomicField 3 ℚ_[3]] = 3 ∧
      ∃ π : 𝒪[CyclotomicField 3 ℚ_[3]],
        Irreducible π ∧ π ^ 2 = -(3 : 𝒪[CyclotomicField 3 ℚ_[3]]) ∧
        (π : CyclotomicField 3 ℚ_[3]) ^ 3 / (3 : CyclotomicField 3 ℚ_[3]) =
          -(π : CyclotomicField 3 ℚ_[3]) ∧
        ∃ u : unitFiltration (CyclotomicField 3 ℚ_[3]) 1,
          (u : (CyclotomicField 3 ℚ_[3])ˣ) ∉ unitFiltration (CyclotomicField 3 ℚ_[3]) 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨vL, tL, hLF, hVE, hFPE, hnt, he, habs, hf, hcard, π, hπ, hpow⟩ :=
    exists_localField_cyclotomicField_prime 3
  let _ := vL
  let _ := tL
  let _ := hLF
  let _ := hVE
  obtain ⟨_, hdiv⟩ := coe_pow_div_prime_eq_neg_of_pow_pred_eq_neg_prime hπ hpow
  exact ⟨vL, tL, hLF, hVE, hFPE, hnt, he, habs, hf, hcard, π, hπ, hpow,
    by simpa using hdiv, exists_unitFiltration_one_not_two_of_uniformizer hcard hπ⟩

/-- Concrete witness at `p = 2`: `CyclotomicField 2 ℚ_[2]` has `e = 1`, `f = 1`, `#𝓀 = 2`, a
Dwork uniformizer `π = -2`, `(π : L) ^ 2 / 2 = -π`, and `1 + π ∈ U(L, 1) \ U(L, 2)`. -/
theorem exists_localField_cyclotomicField_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (_ : ValuativeRel (CyclotomicField 2 ℚ_[2]))
      (_ : TopologicalSpace (CyclotomicField 2 ℚ_[2]))
      (_ : IsNonarchimedeanLocalField (CyclotomicField 2 ℚ_[2]))
      (_ : ValuativeExtension ℚ_[2] (CyclotomicField 2 ℚ_[2]))
      (_ : FinitePadicExtension (CyclotomicField 2 ℚ_[2]) 2),
      Nontrivial (CyclotomicField 2 ℚ_[2]) ∧
      ramificationIndex ℚ_[2] (CyclotomicField 2 ℚ_[2]) = 1 ∧
      absoluteRamificationIndex (CyclotomicField 2 ℚ_[2]) 2 = 1 ∧
      inertiaDegree ℚ_[2] (CyclotomicField 2 ℚ_[2]) = 1 ∧
      Nat.card 𝓀[CyclotomicField 2 ℚ_[2]] = 2 ∧
      ∃ π : 𝒪[CyclotomicField 2 ℚ_[2]],
        Irreducible π ∧ π = -(2 : 𝒪[CyclotomicField 2 ℚ_[2]]) ∧
        (π : CyclotomicField 2 ℚ_[2]) ^ 2 / (2 : CyclotomicField 2 ℚ_[2]) =
          -(π : CyclotomicField 2 ℚ_[2]) ∧
        ∃ u : unitFiltration (CyclotomicField 2 ℚ_[2]) 1,
          (u : (CyclotomicField 2 ℚ_[2])ˣ) ∉ unitFiltration (CyclotomicField 2 ℚ_[2]) 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨vL, tL, hLF, hVE, hFPE, hnt, he, habs, hf, hcard, π, hπ, hpow⟩ :=
    exists_localField_cyclotomicField_prime 2
  let _ := vL
  let _ := tL
  let _ := hLF
  let _ := hVE
  obtain ⟨_, hdiv⟩ := coe_pow_div_prime_eq_neg_of_pow_pred_eq_neg_prime hπ hpow
  exact ⟨vL, tL, hLF, hVE, hFPE, hnt, he, habs, hf, hcard, π, hπ, by simpa using hpow,
    by simpa using hdiv, exists_unitFiltration_one_not_two_of_uniformizer hcard hπ⟩

end ConcreteWitnesses

end TauCeti
