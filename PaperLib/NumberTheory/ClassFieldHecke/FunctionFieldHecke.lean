/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.AffineClassNumber
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Hecke Characters of Global Function Fields: Places, Coprime Ideals, and Local Characters

Classical affine-model and local-completion foundations for Hecke characters of an algebraic
function field $K / \mathbb{F}_q$ with an affine Dedekind model $\mathcal{O}$ (`IsDedekindDomain`,
`IsFractionRing O K`, `Algebra.FiniteType Fq O`):

1. **Infinite places, product formula, and coprime ideal groups**:
   the finite nonempty set `infinitePlaces` ($S_\infty$), local normalized absolute values
   `placeAbs` / `placeCompletionAbs`, fractional ideal norm `fracIdealAbsNorm`, the product
   formula, the subgroups `coprimeUnits` ($K(\mathfrak{f})$),
   `coprimeFracIdeals` ($I(\mathfrak{f})$), `principalCoprimeFracIdeals` ($P(\mathfrak{f})$),
   multiplicative congruence `mulCongrMod` ($\equiv^* \pmod{\mathfrak{f}}$), Dirichlet character
   extension `extendDirichletChar`, and $I(\mathfrak{f})/P(\mathfrak{f}) \simeq
   \mathrm{Cl}(\mathcal{O})$.
2. **Local completions and continuous characters**:
   the decomposition $K_w^\times \simeq_{\mathrm{top}} \mathbb{Z} \times \mu_{q^{d_w}-1}(K_w)
   \times U_w^{(1)}$, no-small-subgroups for `Circle`, and the
   classification of continuous local characters `K_wˣ →* Circle`.

The idelic correspondence, conductors, extensions from $P(\mathfrak{f})$ to $I(\mathfrak{f})$,
place values, and norm-twist reduction live in `FunctionFieldConductor.lean` and
`FunctionFieldIdelic.lean`.

## Main declarations

* `TauCeti.FunctionField.infinitePlaces`, `TauCeti.FunctionField.infinitePlacesFinset`,
  `TauCeti.FunctionField.placeAbs`, `TauCeti.FunctionField.placeCompletionAbs`,
  `TauCeti.FunctionField.fracIdealAbsNorm`,
  `TauCeti.FunctionField.prod_placeAbs_infinitePlaces_eq_fracIdealAbsNorm`.
* `TauCeti.FunctionField.coprimeUnits`, `TauCeti.FunctionField.coprimeFracIdeals`,
  `TauCeti.FunctionField.principalCoprimeFracIdeals`, `TauCeti.FunctionField.mulCongrMod`,
  `TauCeti.FunctionField.coprimeUnitsToQuotUnits`, `TauCeti.FunctionField.extendDirichletChar`,
  `TauCeti.FunctionField.coprimeFracIdealsQuotEquivClassGroup`,
  `TauCeti.FunctionField.finite_coprimeFracIdealsQuot`.
* `TauCeti.FunctionField.completionUnitsDecomp`, `TauCeti.FunctionField.localSign`,
  `TauCeti.FunctionField.localPrincipalUnit`,
  `TauCeti.FunctionField.subgroup_eq_bot_of_forall_norm_sub_one_lt_one`,
  `TauCeti.FunctionField.exists_unitFiltration_le_ker_of_continuous`,
  `TauCeti.FunctionField.localCharOfData`, `TauCeti.FunctionField.continuous_localCharOfData`,
  `TauCeti.FunctionField.exists_localCharOfData_of_continuous`,
  `TauCeti.FunctionField.localCharOfData_eq_iff`,
  `TauCeti.FunctionField.natCard_principalUnitsQuot_eq`,
  `TauCeti.FunctionField.exists_circle_pow_eq`,
  `TauCeti.FunctionField.exists_monoidHom_extension_of_finite_quotient`,
  `TauCeti.FunctionField.natCard_monoidHom_circle_eq`.
-/

@[expose] public section

open TauCeti IsDedekindDomain Filter Topology
open scoped nonZeroDivisors BigOperators WithZero ValuativeRel RestrictedProduct

namespace TauCeti.FunctionField

private lemma zpow_sum_eq_prod_zpow {ι : Type*} {s : Finset ι} {a : ℝ} (ha : a ≠ 0)
    (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih => rw [Finset.sum_insert hxs, Finset.prod_insert hxs, zpow_add₀ ha, ih]

/-! ### Infinite places, normalized absolute values, and the product formula -/

section InfinitePlaces

variable (Fq K O : Type*) [Field Fq] [Field K] [Algebra Fq K] [CommRing O] [Algebra O K]

/-- The set $S_\infty$ of places of $K / \mathbb{F}_q$ infinite on an affine model $\mathcal{O}$. -/
def infinitePlaces : Set (Place Fq K) :=
  {w : Place Fq K | ∃ r : O, algebraMap O K r ∉ w.integers}

lemma infinitePlaces_def :
    infinitePlaces Fq K O = {w : Place Fq K | ∃ r : O, algebraMap O K r ∉ w.integers} := rfl

@[simp, grind =] lemma mem_infinitePlaces_iff {w : Place Fq K} :
    w ∈ infinitePlaces Fq K O ↔ ∃ r : O, algebraMap O K r ∉ w.integers := Iff.rfl

theorem infinitePlaces_eq_compl_range_ofPrime [IsDedekindDomain O] [Algebra Fq O]
    [IsScalarTower Fq O K] [IsFractionRing O K] :
    infinitePlaces Fq K O = (Set.range (Place.ofPrime (R := O) Fq K))ᶜ :=
  (Place.compl_range_ofPrime Fq K O).symm

theorem infinitePlaces_nonempty (hK : IsFunctionField Fq K) [IsFractionRing O K] :
    (infinitePlaces Fq K O).Nonempty := by
  obtain ⟨w, r, hr⟩ := Place.exists_algebraMap_notMem_integers Fq K O hK; exact ⟨w, r, hr⟩

/-- A finitely generated $\mathbb{F}_q$-algebra model $\mathcal{O} \subseteq K$ has only finitely
many infinite places. -/
theorem infinitePlaces_finite (hK : IsFunctionField Fq K) [Algebra Fq O] [IsScalarTower Fq O K]
    [Algebra.FiniteType Fq O] : (infinitePlaces Fq K O).Finite := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := Fq) (A := O)
  refine (S.finite_toSet.biUnion fun g _ ↦
    Place.finite_setOf_ord_neg hK (algebraMap O K g)).subset fun w ⟨r, hr⟩ ↦ ?_
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
  let B : Subalgebra Fq O :=
    { w.integers.toSubring.comap (algebraMap O K) with
      algebraMap_mem' := fun c ↦ by
        change algebraMap O K (algebraMap Fq O c) ∈ w.integers
        rw [← IsScalarTower.algebraMap_apply Fq O K c]
        exact w.mem_integers_of_mem_algebraicClosure
          (mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap c)) }
  have hSB : Algebra.adjoin Fq (S : Set O) ≤ B :=
    Algebra.adjoin_le fun g hg ↦ w.mem_integers_iff_ord_nonneg.mpr (hnot g hg)
  exact hr (hSB (hS.symm ▸ Algebra.mem_top))

/-- The finite set $S_\infty$ of infinite places of a finitely generated affine model. -/
noncomputable def infinitePlacesFinset (hK : IsFunctionField Fq K) [Algebra Fq O]
    [IsScalarTower Fq O K] [Algebra.FiniteType Fq O] : Finset (Place Fq K) :=
  (infinitePlaces_finite Fq K O hK).toFinset

lemma infinitePlacesFinset_def (hK : IsFunctionField Fq K) [Algebra Fq O]
    [IsScalarTower Fq O K] [Algebra.FiniteType Fq O] :
    infinitePlacesFinset Fq K O hK = (infinitePlaces_finite Fq K O hK).toFinset := rfl

@[simp, grind =] lemma mem_infinitePlacesFinset_iff (hK : IsFunctionField Fq K) [Algebra Fq O]
    [IsScalarTower Fq O K] [Algebra.FiniteType Fq O] {w : Place Fq K} :
    w ∈ infinitePlacesFinset Fq K O hK ↔ w ∈ infinitePlaces Fq K O :=
  Set.Finite.mem_toFinset _

theorem infinitePlacesFinset_nonempty (hK : IsFunctionField Fq K) [Algebra Fq O]
    [IsScalarTower Fq O K] [Algebra.FiniteType Fq O] [IsFractionRing O K] :
    (infinitePlacesFinset Fq K O hK).Nonempty := by
  obtain ⟨w, hw⟩ := infinitePlaces_nonempty Fq K O hK
  exact ⟨w, (mem_infinitePlacesFinset_iff Fq K O hK).mpr hw⟩

end InfinitePlaces

section PlaceAbsAndNorm

variable (Fq : Type*) [Field Fq] {K : Type*} [Field K] [Algebra Fq K]

/-- Normalized absolute value $|x|_w = q^{-d_w v_w(x)}$ at a place $w$ of $K / \mathbb{F}_q$. -/
noncomputable def placeAbs (w : Place Fq K) (x : K) : ℝ :=
  let _ := Classical.dec (x = 0)
  if x = 0 then 0 else (Nat.card Fq : ℝ) ^ (-((w.degree : ℤ) * w.ord x))

lemma placeAbs_def (w : Place Fq K) (x : K) :
    placeAbs Fq w x = let _ := Classical.dec (x = 0)
      if x = 0 then 0 else (Nat.card Fq : ℝ) ^ (-((w.degree : ℤ) * w.ord x)) := rfl

@[simp, grind =] lemma placeAbs_zero (w : Place Fq K) : placeAbs Fq w 0 = 0 := ite_eq_left rfl

@[simp, grind =] lemma placeAbs_one (w : Place Fq K) : placeAbs Fq w 1 = 1 := by
  rw [placeAbs_def, ite_eq_right one_ne_zero, w.ord_one, mul_zero, neg_zero, zpow_zero]

lemma placeAbs_of_ne_zero (w : Place Fq K) {x : K} (hx : x ≠ 0) :
    placeAbs Fq w x = (Nat.card Fq : ℝ) ^ (-((w.degree : ℤ) * w.ord x)) := ite_eq_right hx

lemma placeAbs_pos [Finite Fq] (w : Place Fq K) {x : K} (hx : x ≠ 0) : 0 < placeAbs Fq w x := by
  rw [placeAbs_of_ne_zero Fq w hx]; exact zpow_pos (by exact_mod_cast Nat.card_pos (α := Fq)) _

/-- Normalized absolute value $|x|_w = q^{-d_w \widehat{v}_w(x)}$ on `w.Completion`. -/
noncomputable def placeCompletionAbs (w : Place Fq K) (x : w.Completion) : ℝ :=
  let _ := Classical.dec (x = 0)
  if x = 0 then 0 else (Nat.card Fq : ℝ) ^ (-((w.degree : ℤ) * w.completionPlace.ord x))

lemma placeCompletionAbs_def (w : Place Fq K) (x : w.Completion) :
    placeCompletionAbs Fq w x = let _ := Classical.dec (x = 0)
      if x = 0 then 0 else (Nat.card Fq : ℝ) ^ (-((w.degree : ℤ) * w.completionPlace.ord x)) := rfl

@[simp, grind =] lemma placeCompletionAbs_zero (w : Place Fq K) :
    placeCompletionAbs Fq w 0 = 0 := ite_eq_left rfl

@[simp, grind =] lemma placeCompletionAbs_one (w : Place Fq K) :
    placeCompletionAbs Fq w 1 = 1 := by
  rw [placeCompletionAbs_def, ite_eq_right one_ne_zero, w.completionPlace.ord_one, mul_zero,
    neg_zero, zpow_zero]

lemma placeCompletionAbs_of_ne_zero (w : Place Fq K) {x : w.Completion} (hx : x ≠ 0) :
    placeCompletionAbs Fq w x =
      (Nat.card Fq : ℝ) ^ (-((w.degree : ℤ) * w.completionPlace.ord x)) := ite_eq_right hx

lemma placeCompletionAbs_pos [Finite Fq] (w : Place Fq K) {x : w.Completion} (hx : x ≠ 0) :
    0 < placeCompletionAbs Fq w x := by
  rw [placeCompletionAbs_of_ne_zero Fq w hx]
  exact zpow_pos (by exact_mod_cast Nat.card_pos (α := Fq)) _

@[simp, grind =] lemma placeCompletionAbs_completionEmbedding (w : Place Fq K) (x : K) :
    placeCompletionAbs Fq w (w.completionEmbedding x) = placeAbs Fq w x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [placeCompletionAbs_of_ne_zero Fq w
      ((map_ne_zero_iff w.completionEmbedding w.completionEmbedding.injective).mpr hx),
    placeAbs_of_ne_zero Fq w hx, w.ord_completionEmbedding]

end PlaceAbsAndNorm

section FracIdealNorm

variable (O K : Type*) [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- Multiplicative extension $\mathcal{N}(\mathfrak{a}) = \prod_{\mathfrak{p}}
\mathcal{N}(\mathfrak{p})^{v_\mathfrak{p}(\mathfrak{a})}$ of the ideal absolute norm. -/
noncomputable def fracIdealAbsNorm (I : (FractionalIdeal O⁰ K)ˣ) : ℝ :=
  ∏ᶠ p : HeightOneSpectrum O,
    (Ideal.absNorm p.asIdeal : ℝ) ^ (FractionalIdeal.count K p (I : FractionalIdeal O⁰ K))

lemma fracIdealAbsNorm_def (I : (FractionalIdeal O⁰ K)ˣ) :
    fracIdealAbsNorm O K I = ∏ᶠ p : HeightOneSpectrum O,
      (Ideal.absNorm p.asIdeal : ℝ) ^
        (FractionalIdeal.count K p (I : FractionalIdeal O⁰ K)) := rfl

@[simp, grind =] lemma fracIdealAbsNorm_one : fracIdealAbsNorm O K 1 = 1 :=
  finprod_eq_one_of_forall_eq_one fun p ↦ by
    rw [Units.val_one, FractionalIdeal.count_one, zpow_zero]

lemma absNorm_prime_eq_pow_degree {Fq : Type*} [Field Fq] [Algebra Fq K]
    [Algebra Fq O] [IsScalarTower Fq O K] (hK : IsFunctionField Fq K) (p : HeightOneSpectrum O) :
    Ideal.absNorm p.asIdeal = Nat.card Fq ^ (Place.ofPrime Fq K p).degree := by
  rw [Ideal.absNorm_of_ne_bot p.ne_bot, Submodule.cardQuot_apply]
  have _ := (Place.ofPrime Fq K p).finiteDimensional_residueField hK
  rw [Nat.card_congr (Place.quotientAlgEquivResidueFieldOfPrime Fq K p).toEquiv,
    Place.degree_eq_finrank]
  exact Module.natCard_eq_pow_finrank (K := Fq) (V := (Place.ofPrime Fq K p).ResidueField)

private lemma hasFiniteMulSupport_absNorm_count (I : (FractionalIdeal O⁰ K)ˣ) :
    (Function.mulSupport fun p : HeightOneSpectrum O ↦
      (Ideal.absNorm p.asIdeal : ℝ) ^
        (FractionalIdeal.count K p (I : FractionalIdeal O⁰ K))).Finite :=
  (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I : FractionalIdeal O⁰ K))).subset
    fun _ hp h0 ↦ hp (by dsimp only; rw [h0, zpow_zero])

lemma fracIdealAbsNorm_mul {Fq : Type*} [Field Fq] [Finite Fq] [Algebra Fq K]
    [Algebra Fq O] [IsScalarTower Fq O K] (hK : IsFunctionField Fq K)
    (I J : (FractionalIdeal O⁰ K)ˣ) :
    fracIdealAbsNorm O K (I * J) = fracIdealAbsNorm O K I * fracIdealAbsNorm O K J := by
  rw [fracIdealAbsNorm_def, fracIdealAbsNorm_def, fracIdealAbsNorm_def,
    ← finprod_mul_distrib (hasFiniteMulSupport_absNorm_count O K I)
      (hasFiniteMulSupport_absNorm_count O K J)]
  refine finprod_congr fun p ↦ ?_
  have hp : (Ideal.absNorm p.asIdeal : ℝ) ≠ 0 := by
    rw [absNorm_prime_eq_pow_degree O K hK p]
    exact_mod_cast (pow_pos (Nat.card_pos (α := Fq)) _).ne'
  rw [Units.val_mul, FractionalIdeal.count_mul K p I.ne_zero J.ne_zero, zpow_add₀ hp]

lemma fracIdealAbsNorm_pos {Fq : Type*} [Field Fq] [Finite Fq] [Algebra Fq K]
    [Algebra Fq O] [IsScalarTower Fq O K] (hK : IsFunctionField Fq K)
    (I : (FractionalIdeal O⁰ K)ˣ) : 0 < fracIdealAbsNorm O K I := by
  rw [fracIdealAbsNorm_def, finprod_eq_prod _ (hasFiniteMulSupport_absNorm_count O K I)]
  refine Finset.prod_pos fun p _ ↦ zpow_pos ?_ _
  rw [absNorm_prime_eq_pow_degree O K hK p]; exact_mod_cast pow_pos (Nat.card_pos (α := Fq)) _

/-- On a nonzero integral ideal $\mathfrak{a}$, `fracIdealAbsNorm` equals `Ideal.absNorm`. -/
theorem fracIdealAbsNorm_coeIdeal {a : Ideal O} (ha : a ≠ ⊥) :
    fracIdealAbsNorm O K
        (Units.mk0 (a : FractionalIdeal O⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr ha)) =
      (Ideal.absNorm a : ℝ) := by
  have ha0 : a ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hfin : (Function.mulSupport fun p : HeightOneSpectrum O ↦ p.maxPowDividing a).Finite :=
    Ideal.hasFiniteMulSupport a
  have habs : Ideal.absNorm a = ∏ p ∈ hfin.toFinset,
      Ideal.absNorm p.asIdeal ^ ((Associates.mk p.asIdeal).count (Associates.mk a).factors) := by
    conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization ha0]
    rw [finprod_eq_prod _ hfin, map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [HeightOneSpectrum.maxPowDividing,
        Ideal.count_associates_factors_eq_multiplicity, map_pow]
  rw [fracIdealAbsNorm_def, habs, Nat.cast_prod,
    finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)]
  · exact Finset.prod_congr rfl fun p _ ↦ by
      rw [Units.val_mk0, FractionalIdeal.count_coeIdeal K p ha0, zpow_natCast, Nat.cast_pow]
  · intro p hp; rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h1; apply hp
    have htop : p.asIdeal ^ multiplicity p.asIdeal a = ⊤ := by
      simpa [HeightOneSpectrum.maxPowDividing] using h1
    have hc0 : (Associates.mk p.asIdeal).count (Associates.mk a).factors = 0 := by
      rw [Ideal.count_associates_factors_eq_multiplicity]
      exact by_contra fun hc ↦
        p.isMaximal.ne_top ((Ideal.pow_eq_top_iff.mp htop).resolve_right hc)
    simp only [Units.val_mk0, FractionalIdeal.count_coeIdeal K p ha0, hc0, Int.ofNat_zero,
      zpow_zero]

/-- **Product formula for norms and absolute values at infinity**:
$\prod_{w \in S_\infty} |\alpha|_w = \mathcal{N}((\alpha))$ for all $\alpha \in K^\times$. -/
theorem prod_placeAbs_infinitePlaces_eq_fracIdealAbsNorm {Fq : Type*} [Field Fq] [Finite Fq]
    [Algebra Fq K] [Algebra Fq O] [IsScalarTower Fq O K] [Algebra.FiniteType Fq O]
    (hK : IsFunctionField Fq K) (α : Kˣ) :
    ∏ w ∈ infinitePlacesFinset Fq K O hK, placeAbs Fq w (α : K) =
      fracIdealAbsNorm O K (toPrincipalIdeal O K α) := by
  classical
  have hq0 : (Nat.card Fq : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Fq)).ne'
  have hcount_eq : ∀ p : HeightOneSpectrum O,
      FractionalIdeal.count K p (toPrincipalIdeal O K α : FractionalIdeal O⁰ K) =
        (Place.ofPrime Fq K p).ord (α : K) := fun p ↦ by
    rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K p α, Place.ord_def,
      Place.valuation_ofPrime]
  let Sfin : Finset (HeightOneSpectrum O) := (Filter.eventually_cofinite.mp
    (FractionalIdeal.finite_factors (toPrincipalIdeal O K α : FractionalIdeal O⁰ K))).toFinset
  have hLHS : ∏ w ∈ infinitePlacesFinset Fq K O hK, placeAbs Fq w (α : K) =
      (Nat.card Fq : ℝ) ^ (∑ w ∈ infinitePlacesFinset Fq K O hK,
        -((w.degree : ℤ) * w.ord (α : K))) := by
    rw [Finset.prod_congr rfl fun w _ ↦ placeAbs_of_ne_zero Fq w α.ne_zero,
      zpow_sum_eq_prod_zpow hq0]
  have hRHS : fracIdealAbsNorm O K (toPrincipalIdeal O K α) =
      (Nat.card Fq : ℝ) ^ (∑ p ∈ Sfin,
        ((Place.ofPrime Fq K p).degree : ℤ) * (Place.ofPrime Fq K p).ord (α : K)) := by
    rw [fracIdealAbsNorm_def, finprod_eq_prod_of_mulSupport_subset _ (s := Sfin)]
    · rw [zpow_sum_eq_prod_zpow hq0]
      exact Finset.prod_congr rfl fun p _ ↦ by
        rw [absNorm_prime_eq_pow_degree O K hK p, Nat.cast_pow, ← zpow_natCast, ← zpow_mul,
          hcount_eq p]
    · intro p hp; rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact fun h0 ↦ hp (by dsimp only; rw [h0, zpow_zero])
  rw [hLHS, hRHS]; congr 1
  let S_all := (infinitePlacesFinset Fq K O hK) ∪ (Sfin.image (Place.ofPrime Fq K))
  have hdisj : Disjoint (infinitePlacesFinset Fq K O hK) (Sfin.image (Place.ofPrime Fq K)) := by
    rw [Finset.disjoint_left]; rintro w hw hfim
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hfim
    exact ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
      (mem_infinitePlacesFinset_iff Fq K O hK).mp hw)) ⟨p, rfl⟩
  have hsupp_sub : (Divisor.principal hK α).support ⊆ S_all := fun P hP ↦ by
    rw [Divisor.mem_support_principal_iff hK] at hP
    by_cases hinf : P ∈ infinitePlaces Fq K O
    · exact Finset.mem_union_left _ ((mem_infinitePlacesFinset_iff Fq K O hK).mpr hinf)
    · rw [infinitePlaces_eq_compl_range_ofPrime, Set.mem_compl_iff, not_not] at hinf
      obtain ⟨p, rfl⟩ := hinf
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, by
        rw [Set.Finite.mem_toFinset]; change FractionalIdeal.count K p _ ≠ 0; rwa [hcount_eq p],
        rfl⟩)
  have hsum_all : ∑ P ∈ S_all, (P.degree : ℤ) * P.ord (α : K) = 0 := by
    have h1 : ∑ P ∈ (Divisor.principal hK α).support, (P.degree : ℤ) * P.ord (α : K) = 0 := by
      rw [← Divisor.degree_principal hK α, Divisor.degree_eq_sum_support]
      exact Finset.sum_congr rfl fun P _ ↦ by
        change (P.degree : ℤ) * P.ord (α : K) = (Divisor.principal hK α).coeff P * (P.degree : ℤ)
        rw [Divisor.coeff_principal, mul_comm]
    rw [← h1]; symm
    refine Finset.sum_subset hsupp_sub fun P _ hPn ↦ ?_
    rw [by_contra fun hne ↦ hPn ((Divisor.mem_support_principal_iff hK).mpr hne), mul_zero]
  rw [Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Place.ofPrime_injective Fq K h)] at hsum_all
  rw [Finset.sum_neg_distrib]; linarith

end FracIdealNorm

/-! ### Coprime units, fractional ideals, multiplicative congruence, and ray-class quotient -/

section CoprimeGroupsAndDirichlet

variable (O K : Type*) [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The subgroup $K(\mathfrak{f}) = \{\alpha \in K^\times : v_\mathfrak{p}(\alpha) = 0\
\forall \mathfrak{p} \mid \mathfrak{f}\}$. -/
def coprimeUnits (f : Ideal O) : Subgroup Kˣ where
  carrier := {α : Kˣ | ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal → p.valuation K (α : K) = 1}
  mul_mem' hα hβ p hp := by rw [Units.val_mul, map_mul, hα p hp, hβ p hp, mul_one]
  one_mem' _ _ := by simp
  inv_mem' hα p hp := by rw [Units.val_inv_eq_inv_val, map_inv₀, hα p hp, inv_one]

lemma coprimeUnits_def (f : Ideal O) :
    (coprimeUnits O K f : Set Kˣ) =
      {α : Kˣ | ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal → p.valuation K (α : K) = 1} := rfl

@[simp, grind =] lemma mem_coprimeUnits_iff {f : Ideal O} {α : Kˣ} :
    α ∈ coprimeUnits O K f ↔
      ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal → p.valuation K (α : K) = 1 := Iff.rfl

/-- Every unit of $\mathcal{O}$ lies in $K(\mathfrak{f})$. -/
lemma unitsMap_algebraMap_mem_coprimeUnits (f : Ideal O) (u : Oˣ) :
    Units.map (algebraMap O K).toMonoidHom u ∈ coprimeUnits O K f := fun p _ ↦ by
  have hmul : p.valuation K (algebraMap O K (u : O)) *
      p.valuation K (algebraMap O K ((u⁻¹ : Oˣ) : O)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  exact le_antisymm (p.valuation_le_one (u : O)) (not_lt.mp fun hlt ↦
    ((mul_le_mul_of_nonneg_left (p.valuation_le_one _) zero_le).trans_lt
      (by simpa using hlt)).ne hmul)

/-- The subgroup $I(\mathfrak{f})$ of invertible fractional ideals coprime to $\mathfrak{f}$. -/
def coprimeFracIdeals (f : Ideal O) : Subgroup (FractionalIdeal O⁰ K)ˣ where
  carrier := {I : (FractionalIdeal O⁰ K)ˣ | ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
    FractionalIdeal.count K p (I : FractionalIdeal O⁰ K) = 0}
  mul_mem' {I J} hI hJ p hp := by
    rw [Units.val_mul, FractionalIdeal.count_mul K p I.ne_zero J.ne_zero, hI p hp, hJ p hp,
      add_zero]
  one_mem' _ _ := by rw [Units.val_one, FractionalIdeal.count_one]
  inv_mem' {I} hI p hp := by
    have h0 : FractionalIdeal.count K p (I : FractionalIdeal O⁰ K) +
        FractionalIdeal.count K p ((I⁻¹ : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) = 0 := by
      rw [← FractionalIdeal.count_mul K p I.ne_zero I⁻¹.ne_zero, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, FractionalIdeal.count_one]
    rw [hI p hp, zero_add] at h0; exact h0

lemma coprimeFracIdeals_def (f : Ideal O) :
    (coprimeFracIdeals O K f : Set (FractionalIdeal O⁰ K)ˣ) =
      {I : (FractionalIdeal O⁰ K)ˣ | ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
        FractionalIdeal.count K p (I : FractionalIdeal O⁰ K) = 0} := rfl

@[simp, grind =] lemma mem_coprimeFracIdeals_iff {f : Ideal O} {I : (FractionalIdeal O⁰ K)ˣ} :
    I ∈ coprimeFracIdeals O K f ↔ ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      FractionalIdeal.count K p (I : FractionalIdeal O⁰ K) = 0 := Iff.rfl

/-- The subgroup $P(\mathfrak{f}) = \{(\alpha) : \alpha \in K(\mathfrak{f})\}$. -/
def principalCoprimeFracIdeals (f : Ideal O) : Subgroup (FractionalIdeal O⁰ K)ˣ :=
  (coprimeUnits O K f).map (toPrincipalIdeal O K)

lemma principalCoprimeFracIdeals_def (f : Ideal O) :
    principalCoprimeFracIdeals O K f = (coprimeUnits O K f).map (toPrincipalIdeal O K) := rfl

@[simp, grind =] lemma mem_principalCoprimeFracIdeals_iff {f : Ideal O}
    {I : (FractionalIdeal O⁰ K)ˣ} :
    I ∈ principalCoprimeFracIdeals O K f ↔
      ∃ α ∈ coprimeUnits O K f, toPrincipalIdeal O K α = I := Iff.rfl

lemma toPrincipalIdeal_mem_coprimeFracIdeals_iff {f : Ideal O} {α : Kˣ} :
    toPrincipalIdeal O K α ∈ coprimeFracIdeals O K f ↔ α ∈ coprimeUnits O K f := by
  simp only [mem_coprimeFracIdeals_iff, mem_coprimeUnits_iff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K p α]
  have hne : p.valuation K (α : K) ≠ 0 := (p.valuation K).ne_zero_iff.mpr α.ne_zero
  exact ⟨fun h ↦ by rw [← WithZero.exp_log hne, show WithZero.log (p.valuation K (α : K)) = 0
      by omega, WithZero.exp_zero], fun h ↦ by rw [h, WithZero.log_one, neg_zero]⟩

lemma principalCoprimeFracIdeals_le_coprimeFracIdeals (f : Ideal O) :
    principalCoprimeFracIdeals O K f ≤ coprimeFracIdeals O K f := by
  rintro I ⟨α, hα, rfl⟩; exact (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr hα

lemma principalCoprimeFracIdeals_eq_range_inf (f : Ideal O) :
    principalCoprimeFracIdeals O K f = (toPrincipalIdeal O K).range ⊓ coprimeFracIdeals O K f := by
  refine le_antisymm
    (le_inf (Subgroup.map_le_range _ _) (principalCoprimeFracIdeals_le_coprimeFracIdeals O K f)) ?_
  rintro I ⟨⟨α, rfl⟩, hI⟩; exact ⟨α, (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mp hI, rfl⟩

/-- Multiplicative congruence $\alpha \equiv^* \beta \pmod{\mathfrak{f}}$. -/
def mulCongrMod (f : Ideal O) (α β : K) : Prop :=
  ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
    p.valuation K (α - β) ≤ WithZero.exp (-(FractionalIdeal.count K p (f : FractionalIdeal O⁰ K)))

lemma mulCongrMod_def (f : Ideal O) (α β : K) :
    mulCongrMod O K f α β ↔ ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      p.valuation K (α - β) ≤
        WithZero.exp (-(FractionalIdeal.count K p (f : FractionalIdeal O⁰ K))) := Iff.rfl

@[simp] lemma mulCongrMod_refl (f : Ideal O) (α : K) : mulCongrMod O K f α α := fun _ _ ↦ by simp

/-- Only finitely many height-one primes divide a nonzero ideal `f`. -/
theorem finite_primes_ge {f : Ideal O} (hf : f ≠ ⊥) :
    {p : HeightOneSpectrum O | f ≤ p.asIdeal}.Finite := by
  simpa [Ideal.dvd_iff_le] using Ideal.finite_factors (I := f) (by rwa [Ideal.zero_eq_bot])

private lemma mem_ideal_iff_forall_valuation_le {f : Ideal O} (hf : f ≠ ⊥) {r : O} :
    r ∈ f ↔ ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      p.valuation K (algebraMap O K r) ≤
        WithZero.exp (-(FractionalIdeal.count K p (f : FractionalIdeal O⁰ K))) := by
  have hf0 : f ≠ 0 := by rwa [Ideal.zero_eq_bot]
  rcases eq_or_ne r 0 with rfl | hr; · simp
  have hrK : algebraMap O K r ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hr
  have hspan_ne : Ideal.span ({r} : Set O) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hr
  have hspan0 : Ideal.span ({r} : Set O) ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hval_eq : ∀ p : HeightOneSpectrum O, p.valuation K (algebraMap O K r) =
      WithZero.exp (-((Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span ({r} : Set O))).factors : ℤ)) := fun p ↦ by
    have h1 := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K p (Units.mk0 _ hrK)
    have h2 : (toPrincipalIdeal O K (Units.mk0 _ hrK) : FractionalIdeal O⁰ K) =
        (Ideal.span ({r} : Set O) : FractionalIdeal O⁰ K) := by
      rw [coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.coeIdeal_span_singleton]
    rw [h2, FractionalIdeal.count_coeIdeal K p hspan0] at h1
    rw [← WithZero.exp_log ((p.valuation K).ne_zero_iff.mpr hrK)]
    congr 1; simpa [Units.val_mk0] using congrArg Neg.neg h1.symm
  constructor
  · intro hrf p _
    have hc := (p.le_count_associates_iff_le_pow hspan_ne _).mpr
      ((Ideal.span_singleton_le_iff_mem f |>.mpr hrf).trans
        ((p.le_count_associates_iff_le_pow hf _).mp le_rfl))
    rw [hval_eq p, FractionalIdeal.count_coeIdeal K p hf0, WithZero.exp_le_exp]; omega
  · intro h
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.finprod_heightOneSpectrum_factorization hf0,
      ← Ideal.finprod_heightOneSpectrum_factorization hspan0]
    let d : HeightOneSpectrum O → ℕ := fun p ↦
      (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span ({r} : Set O))).factors -
        (Associates.mk p.asIdeal).count (Associates.mk f).factors
    have hle : ∀ p : HeightOneSpectrum O, (Associates.mk p.asIdeal).count (Associates.mk f).factors
        ≤ (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span ({r} : Set O))).factors := by
      intro p; by_cases hfp : f ≤ p.asIdeal
      · have hpv := h p hfp
        rw [hval_eq p, FractionalIdeal.count_coeIdeal K p hf0, WithZero.exp_le_exp] at hpv; omega
      · have hc0 : (Associates.mk p.asIdeal).count (Associates.mk f).factors = 0 :=
          by_contra fun hc ↦
            hfp (by simpa using (p.le_count_associates_iff_le_pow hf 1).mp (by omega))
        omega
    have hprod : (∏ᶠ p : HeightOneSpectrum O, p.maxPowDividing (Ideal.span {r})) =
        (∏ᶠ p : HeightOneSpectrum O, p.maxPowDividing f) *
          (∏ᶠ p : HeightOneSpectrum O, p.asIdeal ^ d p) := by
      rw [← finprod_mul_distrib (Ideal.hasFiniteMulSupport f)
        (Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count hspan0 d fun _ ↦ Nat.sub_le _ _)]
      refine finprod_congr fun p ↦ ?_
      simp only [HeightOneSpectrum.maxPowDividing,
        ← Ideal.count_associates_factors_eq_multiplicity]
      rw [← pow_add, Nat.add_sub_cancel' (hle p)]
    exact le_trans (le_of_eq hprod) Ideal.mul_le_left

private lemma isUnit_quotientMk_iff {f : Ideal O} (hf : f ≠ ⊥) {a : O} :
    IsUnit (Ideal.Quotient.mk f a) ↔ ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal → a ∉ p.asIdeal := by
  constructor
  · intro hu p hp ha
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk f), Ideal.Quotient.eq] at hb
    exact p.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using p.asIdeal.sub_mem (p.asIdeal.mul_mem_right r ha) (hp hb)) isUnit_one)
  · intro ha
    have hcop : Ideal.span {a} ⊔ f = ⊤ := by
      by_contra hne; obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      exact ha ⟨M, hM.isPrime, fun hbot ↦ hf (le_bot_iff.mp (hbot ▸ (le_sup_right.trans hle)))⟩
        (le_sup_right.trans hle) ((Ideal.span_singleton_le_iff_mem M).mp (le_sup_left.trans hle))
    obtain ⟨_, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hcop.symm ▸ Submodule.mem_top : (1 : O) ∈ _)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk f r, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk f), Ideal.Quotient.eq,
      show a * r - 1 = -y by linear_combination hxy]
    exact f.neg_mem hy

/-- Every element $\alpha \in K(\mathfrak{f})$ can be written as $a / b$ with $a, b \in \mathcal{O}$
whose classes modulo $\mathfrak{f}$ are units. -/
theorem exists_coprime_num_den {f : Ideal O} (hf : f ≠ ⊥) {α : Kˣ}
    (hα : α ∈ coprimeUnits O K f) :
    ∃ a b : O, algebraMap O K b * (α : K) = algebraMap O K a ∧
      IsUnit (Ideal.Quotient.mk f a) ∧ IsUnit (Ideal.Quotient.mk f b) := by
  let D : Ideal O :=
    { carrier := {r : O | ∃ a : O, algebraMap O K r * (α : K) = algebraMap O K a}
      add_mem' := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ ⟨a₁ + a₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c _ ⟨a, ha⟩ ↦ ⟨c * a, by rw [smul_eq_mul, map_mul, mul_assoc, ha, map_mul]⟩ }
  have hnotle : ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal → ¬ (D ≤ p.asIdeal) := by
    intro p hp hle
    have hmem : (α : K) ∈ p.valuationSubringAtPrime K := by
      rw [p.valuationSubringAtPrime_eq_valuationSubring (K := K),
        Valuation.mem_valuationSubring_iff, hα p hp]
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.asIdeal.primeCompl
      (⟨(α : K), hmem⟩ : p.valuationSubringAtPrime K)
    exact s.property (hle ⟨a, by
      have hsub := congrArg Subtype.val hs
      change (α : K) * algebraMap O K (s : O) = algebraMap O K a at hsub; rwa [mul_comm] at hsub⟩)
  let S : Set (HeightOneSpectrum O) := {p | f ≤ p.asIdeal}
  have hnot_sub : ¬ ((D : Set O) ⊆ ⋃ p ∈ S, (p.asIdeal : Set O)) := fun hsub ↦ by
    rcases S.eq_empty_or_nonempty with hEmp | ⟨p₀, _⟩
    · exact (by simpa [hEmp] using hsub D.zero_mem : (0 : O) ∈ (∅ : Set O))
    · obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite (finite_primes_ge O hf) p₀ p₀
        (fun p _ _ _ ↦ p.isPrime)).mp hsub
      exact hnotle p hp hle
  obtain ⟨b, ⟨a, hab⟩, hbnot⟩ := Set.not_subset.mp hnot_sub
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hbnot
  refine ⟨a, b, hab, (isUnit_quotientMk_iff O hf).mpr fun p hp ha ↦ ?_,
    (isUnit_quotientMk_iff O hf).mpr hbnot⟩
  have hbv : p.valuation K (algebraMap O K b) = 1 :=
    le_antisymm (p.valuation_le_one b) (not_lt.mp fun hlt ↦ by
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_dvd] at hlt
      exact hbnot p hp ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hlt)))
  have hav : p.valuation K (algebraMap O K a) < 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_dvd]
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have heq := congrArg (p.valuation K) hab
  rw [map_mul, hbv, hα p hp, one_mul] at heq; exact hav.ne heq.symm

/-- Canonical reduction homomorphism $K(\mathfrak{f}) \to^* (\mathcal{O}/\mathfrak{f})^\times$. -/
noncomputable def coprimeUnitsToQuotUnits {f : Ideal O} (hf : f ≠ ⊥) :
    coprimeUnits O K f →* (O ⧸ f)ˣ where
  toFun α :=
    let h := exists_coprime_num_den O K hf α.property
    h.choose_spec.choose_spec.2.1.unit * (h.choose_spec.choose_spec.2.2.unit)⁻¹
  map_one' := by
    set h := exists_coprime_num_den O K hf (coprimeUnits O K f).one_mem
    have hba : h.choose_spec.choose = h.choose :=
      IsFractionRing.injective O K (by simpa using h.choose_spec.choose_spec.1)
    rw [mul_inv_eq_one]; exact Units.ext (by rw [IsUnit.unit_spec, IsUnit.unit_spec, hba])
  map_mul' α β := by
    obtain ⟨a₁, b₁, ha, hua₁, hub₁⟩ := exists_coprime_num_den O K hf α.property
    obtain ⟨a₂, b₂, hb, hua₂, hub₂⟩ := exists_coprime_num_den O K hf β.property
    obtain ⟨a₃, b₃, hab, hua₃, hub₃⟩ :=
        exists_coprime_num_den O K hf (mul_mem α.property β.property)
    have hsplit : ∀ {γ : Kˣ} (hγ : γ ∈ coprimeUnits O K f) {a b : O}
        (heq : algebraMap O K b * (γ : K) = algebraMap O K a)
        (hua : IsUnit (Ideal.Quotient.mk f a)) (hub : IsUnit (Ideal.Quotient.mk f b)),
        let h := exists_coprime_num_den O K hf hγ
        h.choose_spec.choose_spec.2.1.unit * (h.choose_spec.choose_spec.2.2.unit)⁻¹ =
          hua.unit * hub.unit⁻¹ := by
      intro γ hγ a b heq hua hub
      set h := exists_coprime_num_den O K hf hγ
      set a₀ := h.choose; set b₀ := h.choose_spec.choose
      have h0 : algebraMap O K b₀ * (γ : K) = algebraMap O K a₀ := h.choose_spec.choose_spec.1
      have hrel : a₀ * b = b₀ * a := IsFractionRing.injective O K (by
        rw [map_mul, map_mul, ← h0, ← heq]; ring)
      have hU : h.choose_spec.choose_spec.2.1.unit * hub.unit =
          h.choose_spec.choose_spec.2.2.unit * hua.unit := Units.ext (by
        simpa [IsUnit.unit_spec, map_mul] using congrArg (Ideal.Quotient.mk f) hrel)
      rw [mul_inv_eq_iff_eq_mul]
      refine mul_right_cancel (b := hub.unit) ?_
      rw [hU]
      have h1 : hua.unit * hub.unit⁻¹ * h.choose_spec.choose_spec.2.2.unit * hub.unit =
          h.choose_spec.choose_spec.2.2.unit * (hua.unit * (hub.unit⁻¹ * hub.unit)) := by ac_rfl
      rw [h1, inv_mul_cancel, mul_one]
    have heq : a₃ * (b₁ * b₂) = b₃ * (a₁ * a₂) := IsFractionRing.injective O K (by
      rw [map_mul, map_mul, map_mul, map_mul, ← ha, ← hb, ← hab, Units.val_mul]; ring)
    have hU : hua₃.unit * (hub₁.unit * hub₂.unit) = hub₃.unit * (hua₁.unit * hua₂.unit) :=
      Units.ext (by simpa [IsUnit.unit_spec, map_mul] using congrArg (Ideal.Quotient.mk f) heq)
    rw [hsplit (mul_mem α.property β.property) hab hua₃ hub₃, hsplit α.property ha hua₁ hub₁,
        hsplit β.property hb hua₂ hub₂,
      mul_inv_eq_iff_eq_mul]
    refine mul_right_cancel (b := hub₁.unit * hub₂.unit) ?_
    rw [hU]
    have h1 : hua₁.unit * hub₁.unit⁻¹ * (hua₂.unit * hub₂.unit⁻¹) * hub₃.unit *
        (hub₁.unit * hub₂.unit) =
        hub₃.unit * ((hua₁.unit * (hub₁.unit⁻¹ * hub₁.unit)) *
          (hua₂.unit * (hub₂.unit⁻¹ * hub₂.unit))) := by ac_rfl
    rw [h1, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]

/-- Characterization of `coprimeUnitsToQuotUnits` via $\alpha \equiv^* a \pmod{\mathfrak{f}}$. -/
theorem coprimeUnitsToQuotUnits_eq_iff_mulCongrMod {f : Ideal O} (hf : f ≠ ⊥)
    (α : coprimeUnits O K f) {a : O} (ha : IsUnit (Ideal.Quotient.mk f a)) :
    coprimeUnitsToQuotUnits O K hf α = ha.unit ↔
      mulCongrMod O K f (α.val : K) (algebraMap O K a) := by
  set h := exists_coprime_num_den O K hf α.property
  set a₀ := h.choose; set b₀ := h.choose_spec.choose
  have hab : algebraMap O K b₀ * (α.val : K) = algebraMap O K a₀ := h.choose_spec.choose_spec.1
  have hb_val : ∀ p : HeightOneSpectrum O, f ≤ p.asIdeal →
      p.valuation K (algebraMap O K b₀) = 1 := fun p hp ↦
    le_antisymm (p.valuation_le_one _) (not_lt.mp fun hlt ↦ by
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_dvd] at hlt
      exact (isUnit_quotientMk_iff O hf).mp h.choose_spec.choose_spec.2.2 p hp
        ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hlt)))
  have hstep1 : coprimeUnitsToQuotUnits O K hf α = ha.unit ↔ a₀ - a * b₀ ∈ f := by
    have hdef : coprimeUnitsToQuotUnits O K hf α =
        h.choose_spec.choose_spec.2.1.unit * h.choose_spec.choose_spec.2.2.unit⁻¹ := rfl
    rw [hdef, mul_inv_eq_iff_eq_mul, Units.ext_iff, Units.val_mul, IsUnit.unit_spec,
      IsUnit.unit_spec, IsUnit.unit_spec, ← map_mul, Ideal.Quotient.eq]
  rw [hstep1, mem_ideal_iff_forall_valuation_le O K hf, mulCongrMod_def]
  refine forall₂_congr fun p hp ↦ ?_
  have hdiff : algebraMap O K (a₀ - a * b₀) =
      algebraMap O K b₀ * ((α.val : K) - algebraMap O K a) := by
    rw [map_sub, map_mul, ← hab]; ring
  rw [hdiff, map_mul, hb_val p hp, one_mul]

/-- The reduction map $K(\mathfrak{f}) \to^* (\mathcal{O}/\mathfrak{f})^\times$ is surjective. -/
theorem coprimeUnitsToQuotUnits_surjective {f : Ideal O} (hf : f ≠ ⊥) :
    Function.Surjective (coprimeUnitsToQuotUnits O K hf) := by
  intro u
  by_cases htop : f = ⊤
  · refine ⟨1, Units.ext ?_⟩
    have _ : Subsingleton (O ⧸ f) := by
      rw [htop]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : O ⧸ f)
    have hua : IsUnit (Ideal.Quotient.mk f a) := ha ▸ u.isUnit
    have ha0 : a ≠ 0 := by
      rintro rfl; rw [map_zero] at ha
      obtain ⟨_, hv⟩ := isUnit_iff_exists_inv.mp hua
      exact htop (Ideal.eq_top_of_isUnit_mem f
        (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_one, ← (by simpa using hv : (0 : O ⧸ f) = 1)])
        isUnit_one)
    have haK : algebraMap O K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr ha0
    have hmem : Units.mk0 (algebraMap O K a) haK ∈ coprimeUnits O K f := fun p hp ↦
      le_antisymm (p.valuation_le_one a) (not_lt.mp fun hlt ↦ by
        rw [Units.val_mk0, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_lt_one_iff_dvd] at hlt
        exact (isUnit_quotientMk_iff O hf).mp hua p hp
          ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hlt)))
    refine ⟨⟨Units.mk0 (algebraMap O K a) haK, hmem⟩, ?_⟩
    rw [(coprimeUnitsToQuotUnits_eq_iff_mulCongrMod O K hf _ hua).mpr (by simp)]
    exact Units.ext (hua.unit_spec.trans ha)

/-- Extension of a Dirichlet character $\tilde{\chi} : (\mathcal{O}/\mathfrak{f})^\times \to^*
\mathbb{T}$ to $K(\mathfrak{f}) \to^* \mathbb{T}$. -/
noncomputable def extendDirichletChar {f : Ideal O} (hf : f ≠ ⊥)
    (χ₀ : (O ⧸ f)ˣ →* Circle) : coprimeUnits O K f →* Circle :=
  χ₀.comp (coprimeUnitsToQuotUnits O K hf)

lemma extendDirichletChar_def {f : Ideal O} (hf : f ≠ ⊥) (χ₀ : (O ⧸ f)ˣ →* Circle) :
    extendDirichletChar O K hf χ₀ = χ₀.comp (coprimeUnitsToQuotUnits O K hf) := rfl

@[simp, grind =] lemma extendDirichletChar_apply {f : Ideal O} (hf : f ≠ ⊥)
    (χ₀ : (O ⧸ f)ˣ →* Circle) (α : coprimeUnits O K f) :
    extendDirichletChar O K hf χ₀ α = χ₀ (coprimeUnitsToQuotUnits O K hf α) := rfl

theorem extendDirichletChar_eq_of_mulCongrMod {f : Ideal O} (hf : f ≠ ⊥)
    (χ₀ : (O ⧸ f)ˣ →* Circle) (α : coprimeUnits O K f) {a : O}
    (ha : IsUnit (Ideal.Quotient.mk f a))
    (hcongr : mulCongrMod O K f (α.val : K) (algebraMap O K a)) :
    extendDirichletChar O K hf χ₀ α = χ₀ ha.unit := by
  rw [extendDirichletChar_apply,
    (coprimeUnitsToQuotUnits_eq_iff_mulCongrMod O K hf α ha).mpr hcongr]

/-- **Ray-class quotient isomorphism**:
$I(\mathfrak{f}) / P(\mathfrak{f}) \simeq^* \mathrm{Cl}(\mathcal{O})$. -/
noncomputable def coprimeFracIdealsQuotEquivClassGroup {Fq : Type*} [Field Fq] [Algebra Fq K]
    [Algebra Fq O] [IsScalarTower Fq O K] {f : Ideal O} (hf : f ≠ ⊥) :
    (coprimeFracIdeals O K f ⧸
      (principalCoprimeFracIdeals O K f).subgroupOf (coprimeFracIdeals O K f)) ≃*
      ClassGroup O := by
  classical
  let φ : coprimeFracIdeals O K f →* ClassGroup O :=
    (ClassGroup.mk K).comp (coprimeFracIdeals O K f).subtype
  have hmk_eq : ∀ I : (FractionalIdeal O⁰ K)ˣ, ClassGroup.mk K I =
      (ClassGroup.equiv K).symm (QuotientGroup.mk' (toPrincipalIdeal O K).range I) := fun I ↦ by
    rw [MulEquiv.eq_symm_apply, ClassGroup.equiv_mk]
    congr 1; ext; simp [Units.coe_mapEquiv, FractionalIdeal.canonicalEquiv_self]
  have hker : φ.ker = (principalCoprimeFracIdeals O K f).subgroupOf (coprimeFracIdeals O K f) := by
    ext I
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_subgroupOf, φ]
    rw [principalCoprimeFracIdeals_eq_range_inf O K f, Subgroup.mem_inf, and_iff_left I.property,
      hmk_eq I.val, map_eq_one_iff _ (MulEquiv.injective _)]
    exact QuotientGroup.eq_one_iff _
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨q, rfl⟩ := (ClassGroup.equiv K).symm.surjective c
    obtain ⟨I, rfl⟩ := QuotientGroup.mk'_surjective (toPrincipalIdeal O K).range q
    let Sf : Finset (HeightOneSpectrum O) := (finite_primes_ge O hf).toFinset
    obtain ⟨β, hβ0, hβ⟩ := Place.exists_ne_zero_forall_mem_ord_eq
      (Sf.image (Place.ofPrime Fq K))
      (fun P ↦ if hP : ∃ p : HeightOneSpectrum O, Place.ofPrime Fq K p = P then
        -FractionalIdeal.count K hP.choose (I : FractionalIdeal O⁰ K) else 0)
    let βu : Kˣ := Units.mk0 β hβ0
    have hJ : toPrincipalIdeal O K βu * I ∈ coprimeFracIdeals O K f := fun p hp ↦ by
      rw [Units.val_mul, FractionalIdeal.count_mul K p (toPrincipalIdeal O K βu).ne_zero I.ne_zero]
      have hord := hβ (Place.ofPrime Fq K p)
        (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hp))
      have hex : ∃ q : HeightOneSpectrum O, Place.ofPrime Fq K q = Place.ofPrime Fq K p := ⟨p, rfl⟩
      rw [dite_eq_left hex, Place.ofPrime_injective Fq K hex.choose_spec] at hord
      rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K p βu,
        ← Place.valuation_ofPrime Fq K p, ← Place.ord_def, Units.val_mk0, hord, neg_add_cancel]
    refine ⟨⟨toPrincipalIdeal O K βu * I, hJ⟩, ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, φ, hmk_eq, map_mul]
    have h1 : QuotientGroup.mk' (toPrincipalIdeal O K).range (toPrincipalIdeal O K βu) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨βu, rfl⟩
    rw [h1, map_one, one_mul]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Finiteness of $I(\mathfrak{f}) / P(\mathfrak{f})$ over a finite constant field. -/
theorem finite_coprimeFracIdealsQuot {Fq : Type*} [Field Fq] [Finite Fq] [Algebra Fq K]
    [Algebra Fq O] [IsScalarTower Fq O K] (hK : IsFunctionField Fq K)
    {f : Ideal O} (hf : f ≠ ⊥) :
    Finite (coprimeFracIdeals O K f ⧸
      (principalCoprimeFracIdeals O K f).subgroupOf (coprimeFracIdeals O K f)) := by
  have _ : Finite (ClassGroup O) := Divisor.finite_classGroup_of_finite O hK
  exact Finite.of_equiv (ClassGroup O)
    (coprimeFracIdealsQuotEquivClassGroup O K (Fq := Fq) hf).symm.toEquiv

end CoprimeGroupsAndDirichlet

/-! ### Local completions and continuous characters -/

section LocalCharacters

/-- **No-small-subgroups theorem for `Circle`**: the only subgroup of $\mathbb{T}$ contained in
$\{z \in \mathbb{T} : \|z - 1\| < 1\}$ is $\bot$. -/
theorem subgroup_eq_bot_of_forall_norm_sub_one_lt_one (S : Subgroup Circle)
    (hS : ∀ z ∈ S, ‖(z : ℂ) - 1‖ < 1) : S = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr ?_
  by_contra hne
  let θ : ℝ := Complex.arg (z : ℂ)
  have hz_exp : Circle.exp θ = z := Subtype.ext (by
    rw [Circle.coe_exp]; simpa [Circle.norm_coe z] using Complex.norm_mul_exp_arg_mul_I (z : ℂ))
  have hnorm_formula : ∀ φ : ℝ, ‖(Circle.exp φ : ℂ) - 1‖ = 2 * |Real.sin (φ / 2)| := fun φ ↦ by
    have h1 : (Circle.exp φ : ℂ) - 1 = (Circle.exp (φ / 2) : ℂ) *
        ((Circle.exp (φ / 2) : ℂ) - (Circle.exp (-(φ / 2)) : ℂ)) := by
      rw [mul_sub, ← Circle.coe_mul, ← Circle.coe_mul, ← Circle.exp_add, ← Circle.exp_add]
      simp [add_halves]
    have h2 : (Circle.exp (φ / 2) : ℂ) - (Circle.exp (-(φ / 2)) : ℂ) =
        2 * (Real.sin (φ / 2) : ℂ) * Complex.I := by
      rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
    rw [h1, norm_mul, Circle.norm_coe, one_mul, h2, norm_mul, Complex.norm_I, mul_one, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hθ0 : θ ≠ 0 := fun h0 ↦ hne (by rw [← hz_exp, h0, Circle.exp_zero])
  have hsin_lt : |Real.sin (θ / 2)| < 1 / 2 := by
    have h := hS z hz; rw [← hz_exp, hnorm_formula] at h; linarith
  have hθ_le : |θ| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hsin_abs : ∀ φ : ℝ, |φ| ≤ Real.pi → |Real.sin (φ / 2)| = Real.sin (|φ| / 2) := fun φ hφ ↦ by
    rcases le_or_gt 0 φ with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg hge ▸ hφ]))]
    · rw [abs_of_neg hlt, neg_div, Real.sin_neg, abs_of_nonpos]
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(φ / 2)) (by linarith)
        (by linarith [abs_of_neg hlt ▸ hφ])
      rw [Real.sin_neg] at hpos; linarith
  have habs_lt : |θ| < Real.pi / 3 := by
    by_contra hge; rw [not_lt] at hge
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith : |θ| / 2 ≤ Real.pi / 2) (by linarith : Real.pi / 6 ≤ |θ| / 2)
    rw [Real.sin_pi_div_six, ← hsin_abs θ hθ_le] at hmono; linarith
  have ht_pos : 0 < |θ| := abs_pos.mpr hθ0
  let n : ℕ := Nat.ceil (Real.pi / (3 * |θ|))
  have hnt_ge : Real.pi / 3 ≤ (n : ℝ) * |θ| := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.pi / (3 * |θ|))) ht_pos.le
    have h2 : Real.pi / (3 * |θ|) * |θ| = Real.pi / 3 := by field_simp
    linarith
  have hnt_lt : (n : ℝ) * |θ| < 2 * Real.pi / 3 := by
    have h1 := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (a := Real.pi / (3 * |θ|)) (by positivity)) ht_pos
    have h2 : (Real.pi / (3 * |θ|) + 1) * |θ| = Real.pi / 3 + |θ| := by field_simp
    linarith
  have hnθ_abs : |(n : ℝ) * θ| = (n : ℝ) * |θ| := by rw [abs_mul, Nat.abs_cast]
  have hsin_ge : 1 / 2 ≤ |Real.sin ((n : ℝ) * θ / 2)| := by
    rw [hsin_abs _ (by linarith [hnθ_abs, Real.pi_pos]), hnθ_abs, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith)
  exact absurd (hS (z ^ n) (S.pow_mem hz n)) (not_lt.mpr (by
    rw [← hz_exp, ← Circle.exp_natCast_mul, hnorm_formula]; linarith))

/-- Every continuous character `Lˣ →* Circle` of a nonarchimedean local field is trivial on some
step $U_L^{(m)}$ ($m \ge 1$) of the unit filtration. -/
theorem exists_unitFiltration_le_ker_of_continuous {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {ξ : Lˣ →* Circle}
    (hξ : Continuous ξ) : ∃ m : ℕ, 1 ≤ m ∧ unitFiltration L m ≤ ξ.ker := by
  have hopen : IsOpen {z : Circle | ‖(z : ℂ) - 1‖ < 1} :=
    isOpen_lt ((continuous_subtypeVal.sub continuous_const).norm) continuous_const
  have hpre : ξ ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ < 1} ∈ 𝓝 (1 : Lˣ) := by
    have h1 : Tendsto ξ (𝓝 1) (𝓝 (ξ 1)) := hξ.continuousAt
    rw [map_one] at h1; exact h1 (hopen.mem_nhds (by simp))
  obtain ⟨m₀, -, hm₀⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hpre
  refine ⟨max m₀ 1, le_max_right m₀ 1, ?_⟩
  have hsub : ((unitFiltration L (max m₀ 1)).map ξ : Subgroup Circle) = ⊥ :=
    subgroup_eq_bot_of_forall_norm_sub_one_lt_one _ <| by
      rintro _ ⟨u, hu, rfl⟩; exact hm₀ (unitFiltration_antitone (le_max_left m₀ 1) hu)
  exact fun u hu ↦ Subgroup.mem_bot.mp (hsub ▸ ⟨u, hu, rfl⟩)

section CompletionDecomp

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
variable (w : Place Fq K) [IsNonarchimedeanLocalField w.Completion]

/-- Topological-group decomposition of $K_w^\times$ attached to a uniformizer $\varpi_w$. -/
noncomputable def completionUnitsDecomp (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) :
    w.Completionˣ ≃ₜ* Multiplicative ℤ ×
      (rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion ×
        unitFiltration w.Completion 1) :=
  let hϖ' : TauCeti.normalizedValuation w.Completion ϖ = Multiplicative.ofAdd 1 :=
    Multiplicative.toAdd.injective (by
      rw [toAdd_normalizedValuation_completion w ϖ, toAdd_ofAdd, hϖ])
  let e1 := unitsEquivIntProd w.Completion ϖ hϖ'
  let e2 := unitFiltrationZeroEquivProd w.Completion
  { toMulEquiv := e1.toMulEquiv.trans ((MulEquiv.refl _).prodCongr e2.toMulEquiv)
    continuous_toFun :=
      (continuous_fst.comp e1.continuous_toFun).prodMk
        (e2.continuous_toFun.comp (continuous_snd.comp e1.continuous_toFun))
    continuous_invFun :=
      e1.continuous_invFun.comp
        (continuous_fst.prodMk (e2.continuous_invFun.comp continuous_snd)) }

@[simp] lemma completionUnitsDecomp_apply_fst (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) (x : w.Completionˣ) :
    ((completionUnitsDecomp w ϖ hϖ x).1).toAdd = w.completionPlace.ord (x : w.Completion) := by
  have hϖ' : TauCeti.normalizedValuation w.Completion ϖ = Multiplicative.ofAdd 1 :=
    Multiplicative.toAdd.injective (by
      rw [toAdd_normalizedValuation_completion w ϖ, toAdd_ofAdd, hϖ])
  change ((unitsEquivIntProd w.Completion ϖ hϖ' x).1).toAdd = _
  rw [unitsEquivIntProd_apply_fst, toAdd_normalizedValuation_completion]

@[simp] lemma completionUnitsDecomp_symm_apply (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (n : Multiplicative ℤ) (ζ : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion)
    (u : unitFiltration w.Completion 1) :
    (completionUnitsDecomp w ϖ hϖ).symm (n, (ζ, u)) =
      ϖ ^ n.toAdd * ((ζ : w.Completionˣ) * (u : w.Completionˣ)) := by
  have hϖ' : TauCeti.normalizedValuation w.Completion ϖ = Multiplicative.ofAdd 1 :=
    Multiplicative.toAdd.injective (by
      rw [toAdd_normalizedValuation_completion w ϖ, toAdd_ofAdd, hϖ])
  change (unitsEquivIntProd w.Completion ϖ hϖ').symm
    (n, (unitFiltrationZeroEquivProd w.Completion).symm (ζ, u)) = _
  rw [unitsEquivIntProd_symm_apply, coe_unitFiltrationZeroEquivProd_symm_apply]

/-- Sign (Teichmüller root-of-unity) homomorphism $\mathrm{sgn}_w$. -/
noncomputable def localSign (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) :
    w.Completionˣ →* rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion :=
  (MonoidHom.fst _ _).comp
    ((MonoidHom.snd _ _).comp (completionUnitsDecomp w ϖ hϖ).toMonoidHom)

/-- Principal-unit projection $\langle \cdot \rangle_w : K_w^\times \to^* U_w^{(1)}$. -/
noncomputable def localPrincipalUnit (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) :
    w.Completionˣ →* unitFiltration w.Completion 1 :=
  (MonoidHom.snd _ _).comp
    ((MonoidHom.snd _ _).comp (completionUnitsDecomp w ϖ hϖ).toMonoidHom)

/-- **Canonical local decomposition formula**:
every $x \in K_w^\times$ factors as
$x = \mathrm{sgn}_w(x)\, \varpi_w^{v_w(x)}\, \langle x \rangle_w$. -/
theorem eq_localSign_mul_zpow_mul_localPrincipalUnit (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) (x : w.Completionˣ) :
    x = ((localSign w ϖ hϖ x : rootsOfUnity _ w.Completion) : w.Completionˣ) *
          ϖ ^ w.completionPlace.ord (x : w.Completion) *
          (localPrincipalUnit w ϖ hϖ x : w.Completionˣ) := by
  have hinv := (completionUnitsDecomp w ϖ hϖ).symm_apply_apply x
  rw [completionUnitsDecomp_symm_apply, completionUnitsDecomp_apply_fst] at hinv
  have hre : ϖ ^ w.completionPlace.ord (x : w.Completion) *
      (((completionUnitsDecomp w ϖ hϖ x).2.1 : w.Completionˣ) *
        ((completionUnitsDecomp w ϖ hϖ x).2.2 : w.Completionˣ)) =
      ((completionUnitsDecomp w ϖ hϖ x).2.1 : w.Completionˣ) *
        ϖ ^ w.completionPlace.ord (x : w.Completion) *
        ((completionUnitsDecomp w ϖ hϖ x).2.2 : w.Completionˣ) := by
    rw [mul_left_comm, mul_assoc]
  exact hinv.symm.trans hre

@[simp] lemma localSign_uniformizer (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) : localSign w ϖ hϖ ϖ = 1 := by
  have h := (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (.ofAdd 1, (1, 1))
  rw [completionUnitsDecomp_symm_apply] at h
  change ((completionUnitsDecomp w ϖ hϖ) ϖ).2.1 = 1
  simpa using congrArg (fun p ↦ p.2.1) h

@[simp] lemma localPrincipalUnit_uniformizer (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1) : localPrincipalUnit w ϖ hϖ ϖ = 1 := by
  have h := (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (.ofAdd 1, (1, 1))
  rw [completionUnitsDecomp_symm_apply] at h
  change ((completionUnitsDecomp w ϖ hϖ) ϖ).2.2 = 1
  simpa using congrArg (fun p ↦ p.2.2) h

omit [IsNonarchimedeanLocalField w.Completion] in
/-- Bridge between `Circle.exp` and the complex power $|x|_w^{i v}$. -/
theorem coe_circleExp_eq_placeCompletionAbs_cpow [Finite Fq] (v : ℝ) (x : w.Completionˣ) :
    (Circle.exp (-(v * (w.degree : ℝ) * Real.log (Nat.card Fq) *
        (w.completionPlace.ord (x : w.Completion) : ℝ))) : ℂ) =
      (placeCompletionAbs Fq w (x : w.Completion) : ℂ) ^ (Complex.I * (v : ℂ)) := by
  have habs_pos := placeCompletionAbs_pos Fq w x.ne_zero
  rw [Circle.coe_exp, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr habs_pos.ne'),
    ← Complex.ofReal_log habs_pos.le, placeCompletionAbs_of_ne_zero Fq w x.ne_zero, Real.log_zpow]
  congr 1; push_cast; ring

/-- Local character $\tilde{\chi}_w(x) = \omega_w(\mathrm{sgn}_w(x))\, \eta_w(\langle x \rangle_w)\,
|x|_w^{i v_w}$. -/
noncomputable def localCharOfData (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ω : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion →* Circle)
    (η : unitFiltration w.Completion 1 →* Circle) (v : ℝ) : w.Completionˣ →* Circle where
  toFun x := ω (localSign w ϖ hϖ x) * η (localPrincipalUnit w ϖ hϖ x) *
    Circle.exp (-(v * (w.degree : ℝ) * Real.log (Nat.card Fq) *
      (w.completionPlace.ord (x : w.Completion) : ℝ)))
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul, map_mul, map_mul, Units.val_mul,
      w.completionPlace.ord_mul x.ne_zero y.ne_zero, Int.cast_add, mul_add, neg_add,
      Circle.exp_add]; ac_rfl

@[simp, grind =] lemma localCharOfData_apply (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ω : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion →* Circle)
    (η : unitFiltration w.Completion 1 →* Circle) (v : ℝ) (x : w.Completionˣ) :
    localCharOfData w ϖ hϖ ω η v x =
      ω (localSign w ϖ hϖ x) * η (localPrincipalUnit w ϖ hϖ x) *
        Circle.exp (-(v * (w.degree : ℝ) * Real.log (Nat.card Fq) *
          (w.completionPlace.ord (x : w.Completion) : ℝ))) := rfl

/-- Converse direction of: finite-level data yields a continuous
character. -/
theorem continuous_localCharOfData (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ω : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion →* Circle)
    (η : unitFiltration w.Completion 1 →* Circle) (v : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hη : ∀ u : unitFiltration w.Completion 1,
      (u : w.Completionˣ) ∈ unitFiltration w.Completion m → η u = 1) :
    Continuous (localCharOfData w ϖ hϖ ω η v) := by
  refine continuous_of_continuousAt_one _ <| (continuousAt_const (y := (1 : Circle))).congr ?_
  filter_upwards [unitFiltration_mem_nhds_one (K := w.Completion) m] with u hu
  have hu1 : u ∈ unitFiltration w.Completion 1 := unitFiltration_antitone hm hu
  have hdec' : completionUnitsDecomp w ϖ hϖ u = (1, (1, ⟨u, hu1⟩)) := by
    simpa using (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (1, (1, ⟨u, hu1⟩))
  have hsgn : localSign w ϖ hϖ u = 1 := congrArg (fun p ↦ p.2.1) hdec'
  have hpu : localPrincipalUnit w ϖ hϖ u = ⟨u, hu1⟩ := congrArg (fun p ↦ p.2.2) hdec'
  have hord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero w).mp
    (unitFiltration_antitone (Nat.zero_le m) hu)
  symm; rw [localCharOfData_apply, hsgn, map_one, hpu, hη ⟨u, hu1⟩ hu, hord]; simp

/-- Forward direction of: every continuous local character has the form
`localCharOfData` with $\eta_w$ trivial on some $U_w^{(m)}$ ($m \ge 1$). -/
theorem exists_localCharOfData_of_continuous [Finite Fq] (hK : IsFunctionField Fq K)
    (ϖ : w.Completionˣ) (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ξ : w.Completionˣ →* Circle) (hξ : Continuous ξ) :
    ∃ (ω : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion →* Circle)
      (η : unitFiltration w.Completion 1 →* Circle) (m : ℕ) (v : ℝ),
      1 ≤ m ∧
      (∀ u : unitFiltration w.Completion 1, (u : w.Completionˣ) ∈ unitFiltration w.Completion m →
        η u = 1) ∧
      ξ = localCharOfData w ϖ hϖ ω η v := by
  obtain ⟨m, hm, hker⟩ := exists_unitFiltration_le_ker_of_continuous hξ
  let ω := ξ.comp (rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion).subtype
  let η := ξ.comp (unitFiltration w.Completion 1).subtype
  have hc0 : (w.degree : ℝ) * Real.log (Nat.card Fq) ≠ 0 :=
    (mul_pos (by exact_mod_cast w.one_le_degree_of_isFunctionField hK)
      (Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := Fq)))).ne'
  let v : ℝ := -(Complex.arg (ξ ϖ : ℂ)) / ((w.degree : ℝ) * Real.log (Nat.card Fq))
  have hϖ_val : Circle.exp (-(v * ((w.degree : ℝ) * Real.log (Nat.card Fq)))) = ξ ϖ :=
    Subtype.ext (by
      rw [Circle.coe_exp, show -(v * ((w.degree : ℝ) * Real.log (Nat.card Fq))) =
        Complex.arg (ξ ϖ : ℂ) by
        dsimp only [v]; rw [neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hc0]]
      simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (ξ ϖ : ℂ))
  refine ⟨ω, η, m, v, hm, fun u hu ↦ hker hu, MonoidHom.ext fun x ↦ ?_⟩
  conv_lhs => rw [eq_localSign_mul_zpow_mul_localPrincipalUnit w ϖ hϖ x]
  rw [map_mul, map_mul, map_zpow, localCharOfData_apply]
  have hexp : Circle.exp (-(v * (w.degree : ℝ) * Real.log (Nat.card Fq) *
      (w.completionPlace.ord (x : w.Completion) : ℝ))) =
      (ξ ϖ) ^ w.completionPlace.ord (x : w.Completion) := by
    rw [show -(v * (w.degree : ℝ) * Real.log (Nat.card Fq) *
        (w.completionPlace.ord (x : w.Completion) : ℝ)) =
      (w.completionPlace.ord (x : w.Completion) : ℝ) *
        (-(v * ((w.degree : ℝ) * Real.log (Nat.card Fq)))) by ring,
      Circle.exp_intCast_mul, hϖ_val]
  rw [hexp]; exact mul_right_comm _ _ _

/-- Uniqueness part of: `v` is determined modulo
$\frac{2\pi}{d_w \log q} \mathbb{Z}$. -/
theorem localCharOfData_eq_iff [Finite Fq] (hK : IsFunctionField Fq K) (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ω₁ ω₂ : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion →* Circle)
    (η₁ η₂ : unitFiltration w.Completion 1 →* Circle) (v₁ v₂ : ℝ) :
    localCharOfData w ϖ hϖ ω₁ η₁ v₁ = localCharOfData w ϖ hϖ ω₂ η₂ v₂ ↔
      ω₁ = ω₂ ∧ η₁ = η₂ ∧
        ∃ k : ℤ, v₁ - v₂ = k * (2 * Real.pi / ((w.degree : ℝ) * Real.log (Nat.card Fq))) := by
  let c : ℝ := (w.degree : ℝ) * Real.log (Nat.card Fq)
  have hc0 : c ≠ 0 := (mul_pos (by exact_mod_cast w.one_le_degree_of_isFunctionField hK)
    (Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := Fq)))).ne'
  constructor
  · intro heq
    have hω : ω₁ = ω₂ := MonoidHom.ext fun ζ ↦ by
      have hdec' : completionUnitsDecomp w ϖ hϖ (ζ : w.Completionˣ) = (1, (ζ, 1)) := by
        simpa using (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (1, (ζ, 1))
      have hord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero w).mp
        (rootsOfUnity_le_unitFiltration_zero w.Completion
          (Nat.sub_ne_zero_of_lt Finite.one_lt_card) ζ.property)
      have hs : localSign w ϖ hϖ (ζ : w.Completionˣ) = ζ := congrArg (fun p ↦ p.2.1) hdec'
      have hp : localPrincipalUnit w ϖ hϖ (ζ : w.Completionˣ) = 1 := congrArg (fun p ↦ p.2.2) hdec'
      simpa [localCharOfData_apply, hord, hs, hp] using DFunLike.congr_fun heq (ζ : w.Completionˣ)
    have hη : η₁ = η₂ := MonoidHom.ext fun u ↦ by
      have hdec' : completionUnitsDecomp w ϖ hϖ (u : w.Completionˣ) = (1, (1, u)) := by
        simpa using (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (1, (1, u))
      have hord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero w).mp
        (unitFiltration_antitone (Nat.zero_le 1) u.property)
      have hs : localSign w ϖ hϖ (u : w.Completionˣ) = 1 := congrArg (fun p ↦ p.2.1) hdec'
      have hp : localPrincipalUnit w ϖ hϖ (u : w.Completionˣ) = u := congrArg (fun p ↦ p.2.2) hdec'
      simpa [localCharOfData_apply, hord, hs, hp] using DFunLike.congr_fun heq (u : w.Completionˣ)
    have hv : ∃ k : ℤ, v₁ - v₂ = k * (2 * Real.pi / c) := by
      have hval := DFunLike.congr_fun heq ϖ
      simp only [localCharOfData_apply, localSign_uniformizer, localPrincipalUnit_uniformizer,
        map_one, one_mul, hϖ, Int.cast_one, mul_one] at hval
      have hdiv : Circle.exp (-(v₁ * c) - -(v₂ * c)) = 1 := by
        rw [Circle.exp_sub, div_eq_one]; simpa [c, mul_assoc] using hval
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp
        ((Circle.coe_exp _).symm.trans (congrArg Subtype.val hdiv))
      have him : -(v₁ * c) - -(v₂ * c) = k * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
      refine ⟨-k, ?_⟩; field_simp [hc0]; push_cast; linarith
    exact ⟨hω, hη, hv⟩
  · rintro ⟨rfl, rfl, k, hk⟩
    refine MonoidHom.ext fun x ↦ ?_
    simp only [localCharOfData_apply]; congr 1
    have hdiv : Circle.exp (-(v₁ * (w.degree : ℝ) * Real.log (Nat.card Fq) *
        (w.completionPlace.ord (x : w.Completion) : ℝ)) -
      -(v₂ * (w.degree : ℝ) * Real.log (Nat.card Fq) *
        (w.completionPlace.ord (x : w.Completion) : ℝ))) = 1 := Subtype.ext (by
      rw [show -(v₁ * (w.degree : ℝ) * Real.log (Nat.card Fq) *
            (w.completionPlace.ord (x : w.Completion) : ℝ)) -
          -(v₂ * (w.degree : ℝ) * Real.log (Nat.card Fq) *
            (w.completionPlace.ord (x : w.Completion) : ℝ)) =
          ((-k * w.completionPlace.ord (x : w.Completion) : ℤ) : ℝ) * (2 * Real.pi) by
        rw [show v₁ = v₂ + k * (2 * Real.pi / c) by linarith]; push_cast; field_simp [c, hc0]; ring,
        Circle.coe_exp, Circle.coe_one, Complex.exp_eq_one_iff]
      exact ⟨-k * w.completionPlace.ord (x : w.Completion), by push_cast; ring⟩)
    exact div_eq_one.mp (Circle.exp_sub _ _ ▸ hdiv)

/-- Cardinality of $U_w^{(1)} / U_w^{(m)}$ for $m \ge 1$ ( (2)):
$\#(U_w^{(1)} / U_w^{(m)}) = q^{d_w (m - 1)}$. -/
theorem natCard_principalUnitsQuot_eq (hK : IsFunctionField Fq K) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (unitFiltration w.Completion 1 ⧸
      (unitFiltration w.Completion m).subgroupOf (unitFiltration w.Completion 1)) =
      Nat.card Fq ^ (w.degree * (m - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := natCard_unitFiltration_succ_quotient_add_succ (K := w.Completion) 0 n
  simp only [zero_add] at h
  rw [h, natCard_residueField_completion hK w, ← pow_mul, Nat.add_sub_cancel]

@[simp] lemma localSign_rootsOfUnity (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ζ : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion) :
    localSign w ϖ hϖ (ζ : w.Completionˣ) = ζ := by
  have hdec' : completionUnitsDecomp w ϖ hϖ (ζ : w.Completionˣ) = (1, (ζ, 1)) := by
    simpa using (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (1, (ζ, 1))
  exact congrArg (fun p ↦ p.2.1) hdec'

@[simp] lemma localPrincipalUnit_rootsOfUnity (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (ζ : rootsOfUnity (Nat.card 𝓀[w.Completion] - 1) w.Completion) :
    localPrincipalUnit w ϖ hϖ (ζ : w.Completionˣ) = 1 := by
  have hdec' : completionUnitsDecomp w ϖ hϖ (ζ : w.Completionˣ) = (1, (ζ, 1)) := by
    simpa using (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (1, (ζ, 1))
  exact congrArg (fun p ↦ p.2.2) hdec'

@[simp] lemma localSign_unitFiltration_one (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (u : unitFiltration w.Completion 1) :
    localSign w ϖ hϖ (u : w.Completionˣ) = 1 := by
  have hdec' : completionUnitsDecomp w ϖ hϖ (u : w.Completionˣ) = (1, (1, u)) := by
    simpa using (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (1, (1, u))
  exact congrArg (fun p ↦ p.2.1) hdec'

@[simp] lemma localPrincipalUnit_unitFiltration_one (ϖ : w.Completionˣ)
    (hϖ : w.completionPlace.ord (ϖ : w.Completion) = 1)
    (u : unitFiltration w.Completion 1) :
    localPrincipalUnit w ϖ hϖ (u : w.Completionˣ) = u := by
  have hdec' : completionUnitsDecomp w ϖ hϖ (u : w.Completionˣ) = (1, (1, u)) := by
    simpa using (completionUnitsDecomp w ϖ hϖ).apply_symm_apply (1, (1, u))
  exact congrArg (fun p ↦ p.2.2) hdec'

/-- Positive-depth unit filtration membership on a completion expressed via `Place.filtration`. -/
theorem mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero {m : ℕ} (hm : m ≠ 0)
    {u : w.Completionˣ} :
    u ∈ unitFiltration w.Completion m ↔
      (u : w.Completion) - 1 ∈ w.completionPlace.filtration m := by
  rcases eq_or_ne u 1 with rfl | hu
  · simp
  · have hsub : (u : w.Completion) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Units.ext h)
    rw [mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one hm hu,
      w.completionPlace.mem_filtration_iff_le_ord hsub,
      ← Units.val_mk0 hsub, normalizedValuationWithZero_coe,
      ← ofAdd_toAdd (TauCeti.normalizedValuation w.Completion _), ← WithZero.exp_eq_coe_ofAdd,
      WithZero.log_exp, toAdd_normalizedValuation_completion, Units.val_mk0]

end CompletionDecomp

/-- `Circle` is divisible: every element admits an $n$-th root for $n \ge 1$. -/
theorem exists_circle_pow_eq (z : Circle) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : Circle, w ^ n = z := by
  refine ⟨Circle.exp (Complex.arg (z : ℂ) / n), Subtype.ext ?_⟩
  rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_natCast_mul]
  have harg : (n : ℂ) * (↑(Complex.arg (z : ℂ) / n) * Complex.I) =
      (Complex.arg (z : ℂ) : ℂ) * Complex.I := by
    push_cast; field_simp [Nat.cast_ne_zero.mpr hn]
  rw [harg]; simpa [Circle.norm_coe z] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

/-- Any circle-valued character of a finite-index subgroup of an abelian group extends to the
ambient group. -/
theorem exists_monoidHom_extension_of_finite_quotient {G : Type*} [CommGroup G]
    (H : Subgroup G) [Finite (G ⧸ H)] (φ : H →* Circle) :
    ∃ ψ : G →* Circle, ψ.comp H.subtype = φ := by
  classical
  have hrec : ∀ n : ℕ, ∀ (K : Subgroup G) [Finite (G ⧸ K)] (φK : K →* Circle),
      Nat.card (G ⧸ K) ≤ n → ∃ ψ : G →* Circle, ψ.comp K.subtype = φK := by
    intro n
    induction n with
    | zero =>
      intro K _ _ hle
      exact absurd hle (not_le.mpr (Nat.card_pos (α := G ⧸ K)))
    | succ n ih =>
      intro K _ φK hle
      by_cases htop : K = ⊤
      · refine ⟨{ toFun := fun g ↦ φK ⟨g, htop.symm ▸ Subgroup.mem_top g⟩
                  map_one' := φK.map_one
                  map_mul' := fun a b ↦ φK.map_mul ⟨a, htop.symm ▸ Subgroup.mem_top a⟩
                    ⟨b, htop.symm ▸ Subgroup.mem_top b⟩ }, by ext ⟨x, hx⟩; rfl⟩
      · obtain ⟨g, hg⟩ : ∃ g : G, g ∉ K := by
          by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
        let qg : G ⧸ K := QuotientGroup.mk g
        let m : ℕ := orderOf qg
        have hm_pos : 0 < m := orderOf_pos qg
        have hgm : g ^ m ∈ K := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_orderOf_eq_one qg
        obtain ⟨w, hw⟩ := exists_circle_pow_eq (φK ⟨g ^ m, hgm⟩) hm_pos.ne'
        let K' : Subgroup G := K ⊔ Subgroup.zpowers g
        have hmem_K' : ∀ x : K', ∃ h : K, ∃ k : ℤ, (x : G) = (h : G) * g ^ k := fun x ↦ by
          obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.mp x.property
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
          exact ⟨⟨a, ha⟩, k, hab.symm⟩
        have hwd : ∀ (h₁ h₂ : K) (k₁ k₂ : ℤ),
            (h₁ : G) * g ^ k₁ = (h₂ : G) * g ^ k₂ → φK h₁ * w ^ k₁ = φK h₂ * w ^ k₂ := by
          intro h₁ h₂ k₁ k₂ heq
          have h1 : g ^ (k₁ - k₂) = (h₁ : G)⁻¹ * (h₂ : G) := by
            rw [zpow_sub, mul_inv_eq_iff_eq_mul]
            calc g ^ k₁ = (h₁ : G)⁻¹ * ((h₁ : G) * g ^ k₁) := by simp
              _ = (h₁ : G)⁻¹ * ((h₂ : G) * g ^ k₂) := by rw [heq]
              _ = (h₁ : G)⁻¹ * (h₂ : G) * g ^ k₂ := by rw [mul_assoc]
          have hdiff : g ^ (k₁ - k₂) ∈ K := h1 ▸ K.mul_mem (K.inv_mem h₁.property) h₂.property
          obtain ⟨q, hq⟩ : (m : ℤ) ∣ (k₁ - k₂) :=
            orderOf_dvd_iff_zpow_eq_one.mpr (by
              rw [← QuotientGroup.mk_zpow]; exact (QuotientGroup.eq_one_iff _).mpr hdiff)
          have hKrel : h₁⁻¹ * h₂ = ⟨g ^ m, hgm⟩ ^ q := Subtype.ext (by
            change (h₁ : G)⁻¹ * (h₂ : G) = (g ^ m) ^ q
            rw [← h1, ← zpow_natCast, ← zpow_mul, ← hq])
          have hφrel := congrArg φK hKrel
          rw [map_mul, map_inv, map_zpow, ← hw, ← zpow_natCast, ← zpow_mul, ← hq, zpow_sub] at hφrel
          have hprod : φK h₁ * w ^ k₁ * (φK h₂ * w ^ k₂)⁻¹ = 1 := by
            rw [mul_inv, show φK h₁ * w ^ k₁ * ((φK h₂)⁻¹ * (w ^ k₂)⁻¹) =
              ((φK h₁)⁻¹ * φK h₂)⁻¹ * (w ^ k₁ * (w ^ k₂)⁻¹) by
                rw [mul_inv, inv_inv]; ac_rfl, hφrel, inv_mul_cancel]
          exact mul_inv_eq_one.mp hprod
        let φK' : K' →* Circle :=
          { toFun := fun x ↦ φK (hmem_K' x).choose * w ^ (hmem_K' x).choose_spec.choose
            map_one' :=
              (hwd _ 1 _ 0 (by simpa using (hmem_K' 1).choose_spec.choose_spec.symm)).trans
                (by simp)
            map_mul' := fun x y ↦ by
              set hx := (hmem_K' x).choose; set kx := (hmem_K' x).choose_spec.choose
              set hy := (hmem_K' y).choose; set ky := (hmem_K' y).choose_spec.choose
              have hxy : ((x * y : K') : G) = ((hx * hy : K) : G) * g ^ (kx + ky) := by
                rw [Subgroup.coe_mul, (hmem_K' x).choose_spec.choose_spec,
                  (hmem_K' y).choose_spec.choose_spec, Subgroup.coe_mul, zpow_add]; ac_rfl
              rw [hwd _ (hx * hy) _ (kx + ky)
                ((hmem_K' (x * y)).choose_spec.choose_spec.symm.trans hxy), map_mul, zpow_add]
              ac_rfl }
        have hK_le : K ≤ K' := le_sup_left
        have _ : Finite (G ⧸ K') := Finite.of_surjective
          (QuotientGroup.map K K' (MonoidHom.id G) hK_le)
          (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨QuotientGroup.mk a, rfl⟩)
        have hcard_lt : Nat.card (G ⧸ K') < Nat.card (G ⧸ K) := by
          have _ : Finite (K' ⧸ K.subgroupOf K') := by
            let f : (K' ⧸ K.subgroupOf K') → (G ⧸ K) :=
              QuotientGroup.lift _ ((QuotientGroup.mk' K).comp K'.subtype)
                (fun x hx ↦ (QuotientGroup.eq_one_iff _).mpr hx)
            exact Finite.of_injective f fun a b hab ↦
              Quotient.inductionOn₂ a b (fun x y hxy ↦ by
                rw [QuotientGroup.eq]
                exact (QuotientGroup.eq.mp hxy : (x : G)⁻¹ * (y : G) ∈ K)) hab
          have hmul : Nat.card (G ⧸ K') * Nat.card (K' ⧸ K.subgroupOf K') = Nat.card (G ⧸ K) := by
            simpa [Subgroup.index, Subgroup.relIndex, mul_comm] using
              Subgroup.relIndex_mul_index hK_le
          have hgt1 : 1 < Nat.card (K' ⧸ K.subgroupOf K') := by
            let g' : K' := ⟨g, (le_sup_right : Subgroup.zpowers g ≤ K') (Subgroup.mem_zpowers g)⟩
            have _ : Nontrivial (K' ⧸ K.subgroupOf K') := ⟨⟨QuotientGroup.mk g', 1,
              fun h ↦ hg ((QuotientGroup.eq_one_iff g').mp h)⟩⟩
            exact Finite.one_lt_card
          have hpos : 0 < Nat.card (G ⧸ K') := Nat.card_pos
          nlinarith
        obtain ⟨ψ, hψ⟩ := ih K' φK' (by omega)
        refine ⟨ψ, MonoidHom.ext fun x ↦ ?_⟩
        have hx' := DFunLike.congr_fun hψ ⟨x.val, hK_le x.property⟩
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hx' ⊢
        rw [hx']
        exact (hwd _ x _ 0
          (by simpa using (hmem_K' ⟨x.val, hK_le x.property⟩).choose_spec.choose_spec.symm)).trans
              (by simp)
  exact hrec (Nat.card (G ⧸ H)) H φ le_rfl

/-- For any finite abelian group $G$, the character group $G \to^* \mathbb{T}$ has cardinality
$\# G$. -/
theorem natCard_monoidHom_circle_eq (G : Type*) [CommGroup G] [Finite G] :
    Nat.card (G →* Circle) = Nat.card G := by
  have _ : Fintype G := Fintype.ofFinite G
  have _ : NeZero (Nat.card G) := ⟨(Nat.card_pos (α := G)).ne'⟩
  have _ : Finite (G →* Circle) := by
    let f : (G →* Circle) → (G → rootsOfUnity (Nat.card G) ℂ) := fun φ g ↦
      ⟨Units.mk0 (φ g : ℂ) (Circle.coe_ne_zero _), by
        rw [mem_rootsOfUnity]; apply Units.ext
        change (φ g : ℂ) ^ Nat.card G = 1
        rw [← Circle.coe_pow, ← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one,
          Circle.coe_one]⟩
    exact Finite.of_injective f fun φ₁ φ₂ h ↦ MonoidHom.ext fun g ↦
      Subtype.ext (congrArg (fun u : rootsOfUnity (Nat.card G) ℂ ↦ ((u.val : ℂˣ) : ℂ))
          (congrFun h g))
  let e1 : (G →* Circle) ≃ AddChar (Additive G) Circle :=
    { toFun := fun φ ↦
        { toFun := fun a ↦ φ a.toMul
          map_zero_eq_one' := φ.map_one
          map_add_eq_mul' := fun a b ↦ φ.map_mul a.toMul b.toMul }
      invFun := fun ψ ↦
        { toFun := fun g ↦ ψ (Additive.ofMul g)
          map_one' := ψ.map_zero_eq_one
          map_mul' := fun a b ↦ ψ.map_add_eq_mul a b }
      left_inv := fun _ ↦ MonoidHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }
  have h1 : Nat.card (G →* Circle) = Nat.card (AddChar (Additive G) ℂ) :=
    Nat.card_congr (e1.trans (AddChar.circleEquivComplex (α := Additive G)).toEquiv)
  have _ : Finite (AddChar (Additive G) ℂ) :=
    Finite.of_equiv (G →* Circle) (e1.trans (AddChar.circleEquivComplex).toEquiv)
  have _ : Fintype (AddChar (Additive G) ℂ) := Fintype.ofFinite _
  rw [h1, Nat.card_eq_fintype_card,
    ← Module.finrank_eq_card_basis (AddChar.complexBasis (Additive G)),
    Module.finrank_pi, Nat.card_eq_fintype_card]
  exact Fintype.card_congr Additive.toMul

end LocalCharacters

end TauCeti.FunctionField

