module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.Binomial

/-!
# Formal Alien Calculus, Stokes Automorphisms, and Median Resummation

This module develops the formal algebraic core of Écalle's alien calculus, the Écalle--Voros
Stokes automorphism $\mathfrak{S}^\nu = \exp(\nu \dot{\Delta})$, median resummation, and the
multi-cycle Voros algebra over fields of characteristic zero.

## Main declarations

* `Asymptotics.coeff_neg_smul_log`, `Asymptotics.coeff_binomialSeries_eq_prod`,
  `Asymptotics.binomialSeries_half_sq`, `Asymptotics.binomialSeries_neg_half_sq_mul`:
  alien-calculus coefficient and half-integer square corollaries for `PowerSeries.log` and
  `PowerSeries.binomialSeries`.
* `Asymptotics.medianResumOp`, `Asymptotics.medianResumLinearMap`,
  `Asymptotics.medianResumOp_eq_comp_right`, `Asymptotics.stokes_comp_neg`,
  `Asymptotics.stokes_neg_one_eq_iff`, `Asymptotics.resurgent_invariance`,
  `Asymptotics.resurgent_invariance_of_stokes_one`:
  median resummation $\mathcal{S}^{\mathrm{med}} = \mathcal{S}_+ \circ \mathfrak{S}^{-1/2}$,
  path independence
  $\mathcal{S}_+ \circ \mathfrak{S}^{-1/2} = \mathcal{S}_- \circ \mathfrak{S}^{1/2}$,
  and the Resurgent Invariance Theorem.
* `Asymptotics.VorosCycleAlgebra`, `Asymptotics.vorosPertCycle`,
  `Asymptotics.vorosNonpertCycle`, `Asymptotics.vorosAlienDeriv`,
  `Asymptotics.vorosPointedAlienDeriv`, `Asymptotics.vorosCycleStokesHom`,
  `Asymptotics.vorosCycleStokesEquiv`: concrete $N$-cycle Voros algebra with perturbative and
  non-perturbative cycles, alien derivations, Stokes automorphisms, and non-vacuity witnesses.

## Source correspondence

* Formal alien calculus, Écalle--Voros Stokes automorphism, median resummation, and multi-cycle
  Voros cycle algebras.

## References

* Syo Kamata, Tatsuhiro Misumi, Naohisa Sueishi, Mithat Ünsal, *Exact-WKB analysis for SUSY and
  quantum deformed potentials: Quantum mechanics with Grassmann fields and Wess-Zumino terms*,
  arXiv:2111.05922 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped PowerSeries

namespace Asymptotics

/-! ### Alien-Calculus Corollaries for `PowerSeries.log` and `PowerSeries.binomialSeries` -/

section PowerSeriesCalculus

/-- Coefficient formula for the weighted alien exponent `-ν • PowerSeries.log 𝕜`:
$[X^n](-\nu \log(1 + X)) = \nu \frac{(-1)^n}{n}$ for $n \ge 1$. -/
theorem coeff_neg_smul_log {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (ν : 𝕜) (n : ℕ) :
    PowerSeries.coeff n (-ν • PowerSeries.log 𝕜) =
      if n = 0 then 0 else ν * ((-1 : 𝕜) ^ n / (n : 𝕜)) := by
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_log, smul_eq_mul]
  split_ifs with hn
  · simp
  · simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    rw [pow_succ]
    ring

/-- Product formula for the coefficients of `PowerSeries.binomialSeries` over a field of
characteristic zero:
$[X^k](1 + X)^\alpha = \prod_{j=0}^{k-1} \frac{\alpha - j}{j + 1}$. -/
theorem coeff_binomialSeries_eq_prod {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (α : 𝕜) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.binomialSeries 𝕜 α) =
      ∏ j ∈ Finset.range k, (α - (j : 𝕜)) / ((j : 𝕜) + 1) := by
  have hfac : (∏ j ∈ Finset.range k, ((j : 𝕜) + 1)) = (k.factorial : 𝕜) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  have hpoch : (∏ j ∈ Finset.range k, (α - (j : 𝕜))) = (descPochhammer ℤ k).smeval α := by
    clear hfac
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_eq_smul, smul_eq_mul,
    Finset.prod_div_distrib, hpoch, hfac, div_eq_inv_mul]

/-- Half-integer square law $((1 + X)^{1/2})^2 = 1 + X$ for `PowerSeries.binomialSeries`. -/
theorem binomialSeries_half_sq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    PowerSeries.binomialSeries 𝕜 (1 / 2 : 𝕜) ^ 2 = 1 + PowerSeries.X := by
  rw [sq, ← PowerSeries.binomialSeries_add]
  have hhalf : (1 / 2 : 𝕜) + (1 / 2 : 𝕜) = 1 := by ring
  rw [hhalf, PowerSeries.binomialSeries_one]

/-- Reciprocal half-integer square law $((1 + X)^{-1/2})^2 (1 + X) = 1$ for
`PowerSeries.binomialSeries`. -/
theorem binomialSeries_neg_half_sq_mul (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    PowerSeries.binomialSeries 𝕜 (-(1 / 2 : 𝕜)) ^ 2 * (1 + PowerSeries.X) = 1 := by
  rw [sq, ← PowerSeries.binomialSeries_add, ← PowerSeries.binomialSeries_one (R := 𝕜) (A := 𝕜)]
  have hsum : (-(1 / 2 : 𝕜) + -(1 / 2 : 𝕜)) = -1 := by ring
  rw [hsum, ← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]

end PowerSeriesCalculus

/-! ### Abstract Median Resummation and Resurgent Invariance -/

section MedianResummation

/-- The median resummation operator
$\mathcal{S}^{\mathrm{med}} = \mathcal{S}_+ \circ \mathfrak{S}^{-1/2}$
associated with an upper lateral resummation $\mathcal{S}_+ : M \to V$ and a one-parameter
Stokes group $\mathfrak{S} : \mathbb{Q} \to (M \to M)$. -/
def medianResumOp {M V : Type*} (SPlus : M → V) (𝔖 : ℚ → (M → M)) : M → V :=
  SPlus ∘ 𝔖 (-(1 / 2 : ℚ))

/-- Definitional unfolding of `Asymptotics.medianResumOp`. -/
theorem medianResumOp_def {M V : Type*} :
    medianResumOp (M := M) (V := V) = fun SPlus 𝔖 ↦ SPlus ∘ 𝔖 (-(1 / 2 : ℚ)) := by
  rfl

/-- Evaluation formula for `Asymptotics.medianResumOp`. -/
@[simp, grind =]
theorem medianResumOp_apply {M V : Type*} (SPlus : M → V) (𝔖 : ℚ → (M → M)) (x : M) :
    medianResumOp SPlus 𝔖 x = SPlus (𝔖 (-(1 / 2 : ℚ)) x) := by
  rfl

/-- **Path independence of median resummation**: if $\mathfrak{S}$ is a one-parameter composition
family and $\mathcal{S}_+ = \mathcal{S}_- \circ \mathfrak{S}^1$, then
$\mathcal{S}^{\mathrm{med}} = \mathcal{S}_- \circ \mathfrak{S}^{1/2}$. -/
theorem medianResumOp_eq_comp_right {M V : Type*} {SPlus SMinus : M → V} {𝔖 : ℚ → (M → M)}
    (hadd : ∀ a b : ℚ, 𝔖 (a + b) = 𝔖 a ∘ 𝔖 b)
    (hstokes : SPlus = SMinus ∘ 𝔖 1) :
    medianResumOp SPlus 𝔖 = SMinus ∘ 𝔖 (1 / 2 : ℚ) := by
  rw [medianResumOp_def]
  dsimp only
  rw [hstokes, Function.comp_assoc, ← hadd]
  have hsum : (1 : ℚ) + -(1 / 2 : ℚ) = (1 / 2 : ℚ) := by norm_num
  rw [hsum]

/-- Invertibility of a one-parameter Stokes group:
$\mathfrak{S}^a \circ \mathfrak{S}^{-a} = \mathrm{id}$. -/
theorem stokes_comp_neg {M : Type*} {𝔖 : ℚ → (M → M)}
    (hadd : ∀ a b : ℚ, 𝔖 (a + b) = 𝔖 a ∘ 𝔖 b) (hzero : 𝔖 0 = id) (a : ℚ) :
    𝔖 a ∘ 𝔖 (-a) = id := by
  rw [← hadd, add_neg_cancel, hzero]

/-- Equivalence between the Stokes relations $D_+ = \mathfrak{S}^{-1} D_-$ and
$\mathfrak{S}^1 D_+ = D_-$. -/
theorem stokes_neg_one_eq_iff {M : Type*} {𝔖 : ℚ → (M → M)}
    (hadd : ∀ a b : ℚ, 𝔖 (a + b) = 𝔖 a ∘ 𝔖 b) (hzero : 𝔖 0 = id) (DPlus DMinus : M) :
    DPlus = 𝔖 (-1) DMinus ↔ 𝔖 1 DPlus = DMinus := by
  constructor
  · intro h
    rw [h]
    exact congrFun (stokes_comp_neg hadd hzero 1) DMinus
  · intro h
    rw [← h]
    have hinv : 𝔖 (-1) ∘ 𝔖 1 = id := by
      rw [← hadd, neg_add_cancel, hzero]
    exact (congrFun hinv DPlus).symm

/-- **Resurgent Invariance Theorem**: whenever $\mathfrak{S}$ satisfies the one-parameter group
law, $\mathcal{S}_+ = \mathcal{S}_- \circ \mathfrak{S}^1$,
$D_+ = \mathfrak{S}^{-1/2} D_{\mathrm{ex}}$, and $D_- = \mathfrak{S}^{1/2} D_{\mathrm{ex}}$,
the lateral resummations agree and equal the median resummation:
$\mathcal{S}_+ D_+ = \mathcal{S}_- D_- = \mathcal{S}^{\mathrm{med}} D_{\mathrm{ex}}$. -/
theorem resurgent_invariance {M V : Type*} {SPlus SMinus : M → V} {𝔖 : ℚ → (M → M)}
    (hadd : ∀ a b : ℚ, 𝔖 (a + b) = 𝔖 a ∘ 𝔖 b) (hstokes : SPlus = SMinus ∘ 𝔖 1)
    {DExact DPlus DMinus : M}
    (hDPlus : DPlus = 𝔖 (-(1 / 2 : ℚ)) DExact) (hDMinus : DMinus = 𝔖 (1 / 2 : ℚ) DExact) :
    SPlus DPlus = SMinus DMinus ∧ SPlus DPlus = medianResumOp SPlus 𝔖 DExact := by
  have hmed : SPlus DPlus = medianResumOp SPlus 𝔖 DExact := by
    rw [medianResumOp_apply, hDPlus]
  have hright : medianResumOp SPlus 𝔖 DExact = SMinus DMinus := by
    rw [medianResumOp_eq_comp_right hadd hstokes, Function.comp_apply, ← hDMinus]
  exact ⟨hmed.trans hright, hmed⟩

/-- Characterization of Stokes-conjugated lateral data:
if $\mathcal{S}_+ = \mathcal{S}_- \circ \mathfrak{S}^1$ and $\mathfrak{S}^1 D_+ = D_-$,
then $\mathcal{S}_+ D_+ = \mathcal{S}_- D_-$. -/
theorem resurgent_invariance_of_stokes_one {M V : Type*} {SPlus SMinus : M → V} {𝔖 : ℚ → (M → M)}
    (hstokes : SPlus = SMinus ∘ 𝔖 1) {DPlus DMinus : M} (hrel : 𝔖 1 DPlus = DMinus) :
    SPlus DPlus = SMinus DMinus := by
  rw [hstokes, Function.comp_apply, hrel]

/-- Linear-map median resummation operator
$\mathcal{S}^{\mathrm{med}} = \mathcal{S}_+ \circ \mathfrak{S}^{-1/2}$
for $𝕜$-linear lateral resummation $\mathcal{S}_+ : M \to_𝕜 V$ and linear Stokes operators
$\mathfrak{S} : \mathbb{Q} \to (M \to_𝕜 M)$. -/
def medianResumLinearMap {𝕜 M V : Type*} [Semiring 𝕜] [AddCommMonoid M] [AddCommMonoid V]
    [Module 𝕜 M] [Module 𝕜 V] (SPlus : M →ₗ[𝕜] V) (𝔖 : ℚ → (M →ₗ[𝕜] M)) : M →ₗ[𝕜] V :=
  SPlus.comp (𝔖 (-(1 / 2 : ℚ)))

/-- Definitional unfolding of `Asymptotics.medianResumLinearMap`. -/
theorem medianResumLinearMap_def {𝕜 M V : Type*} [Semiring 𝕜] [AddCommMonoid M]
    [AddCommMonoid V] [Module 𝕜 M] [Module 𝕜 V] (SPlus : M →ₗ[𝕜] V) (𝔖 : ℚ → (M →ₗ[𝕜] M)) :
    medianResumLinearMap SPlus 𝔖 = SPlus.comp (𝔖 (-(1 / 2 : ℚ))) := by
  rfl

/-- Evaluation formula for `Asymptotics.medianResumLinearMap`. -/
@[simp, grind =]
theorem medianResumLinearMap_apply {𝕜 M V : Type*} [Semiring 𝕜] [AddCommMonoid M]
    [AddCommMonoid V] [Module 𝕜 M] [Module 𝕜 V] (SPlus : M →ₗ[𝕜] V)
    (𝔖 : ℚ → (M →ₗ[𝕜] M)) (x : M) :
    medianResumLinearMap SPlus 𝔖 x = SPlus (𝔖 (-(1 / 2 : ℚ)) x) := by
  rfl

/-- Coercion of `Asymptotics.medianResumLinearMap` agrees with `Asymptotics.medianResumOp`. -/
theorem coe_medianResumLinearMap {𝕜 M V : Type*} [Semiring 𝕜] [AddCommMonoid M]
    [AddCommMonoid V] [Module 𝕜 M] [Module 𝕜 V] (SPlus : M →ₗ[𝕜] V)
    (𝔖 : ℚ → (M →ₗ[𝕜] M)) :
    (medianResumLinearMap SPlus 𝔖 : M → V) = medianResumOp SPlus (fun q ↦ 𝔖 q) := by
  rfl

/-- Linear-map path independence of median resummation. -/
theorem medianResumLinearMap_eq_comp_right {𝕜 M V : Type*} [Semiring 𝕜] [AddCommMonoid M]
    [AddCommMonoid V] [Module 𝕜 M] [Module 𝕜 V] {SPlus SMinus : M →ₗ[𝕜] V}
    {𝔖 : ℚ → (M →ₗ[𝕜] M)} (hadd : ∀ a b : ℚ, 𝔖 (a + b) = (𝔖 a).comp (𝔖 b))
    (hstokes : SPlus = SMinus.comp (𝔖 1)) :
    medianResumLinearMap SPlus 𝔖 = SMinus.comp (𝔖 (1 / 2 : ℚ)) := by
  rw [medianResumLinearMap_def, hstokes, LinearMap.comp_assoc, ← hadd]
  have hsum : (1 : ℚ) + -(1 / 2 : ℚ) = (1 / 2 : ℚ) := by norm_num
  rw [hsum]

/-- Linear-map Resurgent Invariance Theorem. -/
theorem medianResumLinearMap_resurgent_invariance {𝕜 M V : Type*} [Semiring 𝕜]
    [AddCommMonoid M] [AddCommMonoid V] [Module 𝕜 M] [Module 𝕜 V]
    {SPlus SMinus : M →ₗ[𝕜] V} {𝔖 : ℚ → (M →ₗ[𝕜] M)}
    (hadd : ∀ a b : ℚ, 𝔖 (a + b) = (𝔖 a).comp (𝔖 b)) (hstokes : SPlus = SMinus.comp (𝔖 1))
    {DExact DPlus DMinus : M}
    (hDPlus : DPlus = 𝔖 (-(1 / 2 : ℚ)) DExact) (hDMinus : DMinus = 𝔖 (1 / 2 : ℚ) DExact) :
    SPlus DPlus = SMinus DMinus ∧ SPlus DPlus = medianResumLinearMap SPlus 𝔖 DExact := by
  refine resurgent_invariance (SPlus := SPlus) (SMinus := SMinus) (𝔖 := fun q ↦ 𝔖 q) ?_ ?_
    hDPlus hDMinus
  · intro a b
    ext x
    exact LinearMap.congr_fun (hadd a b) x
  · ext x
    exact LinearMap.congr_fun hstokes x

end MedianResummation

/-! ### Concrete Multi-Cycle Voros Algebra Witness -/

section VorosCycleAlgebraSection

private lemma derivation_sum_apply {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    {ι : Type*} (s : Finset ι) (D : ι → Derivation 𝕜 R R) (x : R) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- The formal $N$-cycle Voros algebra over `𝕜`, generated by $N$ perturbative cycle symbols
`Sum.inl i` and $N$ non-perturbative Voros multipliers `Sum.inr i`. -/
abbrev VorosCycleAlgebra (𝕜 : Type*) (N : ℕ) :=
  MvPowerSeries (Fin N ⊕ Fin N) 𝕜

/-- The $i$-th perturbative cycle generator $A_i$ in `Asymptotics.VorosCycleAlgebra 𝕜 N`. -/
def vorosPertCycle (𝕜 : Type*) [CommRing 𝕜] {N : ℕ} (i : Fin N) :
    VorosCycleAlgebra 𝕜 N :=
  MvPowerSeries.X (Sum.inl i)

/-- Definitional unfolding of `Asymptotics.vorosPertCycle`. -/
theorem vorosPertCycle_def (𝕜 : Type*) [CommRing 𝕜] {N : ℕ} (i : Fin N) :
    vorosPertCycle 𝕜 i = MvPowerSeries.X (Sum.inl i) := by
  rfl

/-- Constant coefficient of `Asymptotics.vorosPertCycle` vanishes. -/
@[simp]
theorem constantCoeff_vorosPertCycle (𝕜 : Type*) [CommRing 𝕜] {N : ℕ} (i : Fin N) :
    MvPowerSeries.constantCoeff (vorosPertCycle 𝕜 i) = 0 := by
  rw [vorosPertCycle_def, MvPowerSeries.constantCoeff_X]

/-- The $i$-th non-perturbative Voros multiplier $B_i$ in `Asymptotics.VorosCycleAlgebra 𝕜 N`. -/
def vorosNonpertCycle (𝕜 : Type*) [CommRing 𝕜] {N : ℕ} (i : Fin N) :
    VorosCycleAlgebra 𝕜 N :=
  MvPowerSeries.X (Sum.inr i)

/-- Definitional unfolding of `Asymptotics.vorosNonpertCycle`. -/
theorem vorosNonpertCycle_def (𝕜 : Type*) [CommRing 𝕜] {N : ℕ} (i : Fin N) :
    vorosNonpertCycle 𝕜 i = MvPowerSeries.X (Sum.inr i) := by
  rfl

/-- Constant coefficient of `Asymptotics.vorosNonpertCycle` vanishes. -/
@[simp]
theorem constantCoeff_vorosNonpertCycle (𝕜 : Type*) [CommRing 𝕜] {N : ℕ} (i : Fin N) :
    MvPowerSeries.constantCoeff (vorosNonpertCycle 𝕜 i) = 0 := by
  rw [vorosNonpertCycle_def, MvPowerSeries.constantCoeff_X]

/-- The $n$-th alien derivative $\Delta_{i,n}$ along the $i$-th Voros cycle ($n \ge 1$), sending
$A_i \mapsto \frac{(-1)^n}{n} A_i B_i^n$, $A_j \mapsto 0$ ($j \ne i$), and $B_j \mapsto 0$. -/
def vorosAlienDeriv (𝕜 : Type*) [Field 𝕜] {N : ℕ} (i : Fin N) (n : ℕ) :
    Derivation 𝕜 (VorosCycleAlgebra 𝕜 N) (VorosCycleAlgebra 𝕜 N) :=
  if n = 0 then 0
  else (((-1 : 𝕜) ^ n / (n : 𝕜)) • (vorosPertCycle 𝕜 i * vorosNonpertCycle 𝕜 i ^ n)) •
    MvPowerSeries.pderiv (Sum.inl i)

/-- Definitional unfolding of `Asymptotics.vorosAlienDeriv`. -/
theorem vorosAlienDeriv_def (𝕜 : Type*) [Field 𝕜] {N : ℕ} (i : Fin N) (n : ℕ) :
    vorosAlienDeriv 𝕜 i n =
      if n = 0 then 0
      else (((-1 : 𝕜) ^ n / (n : 𝕜)) • (vorosPertCycle 𝕜 i * vorosNonpertCycle 𝕜 i ^ n)) •
        MvPowerSeries.pderiv (Sum.inl i) := by
  rfl

/-- Action of `Asymptotics.vorosAlienDeriv` on a perturbative cycle $A_j$ when $n \ge 1$. -/
theorem vorosAlienDeriv_pertCycle (𝕜 : Type*) [Field 𝕜] {N : ℕ}
    {n : ℕ} (hn : 1 ≤ n) (i j : Fin N) :
    vorosAlienDeriv 𝕜 i n (vorosPertCycle 𝕜 j) =
      if j = i then ((-1 : 𝕜) ^ n / (n : 𝕜)) • (vorosPertCycle 𝕜 i * vorosNonpertCycle 𝕜 i ^ n)
      else 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [vorosAlienDeriv_def, ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim), smul_apply]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hp : MvPowerSeries.pderiv (Sum.inl j) (vorosPertCycle 𝕜 j) = 1 := by
      rw [vorosPertCycle_def, MvPowerSeries.pderiv_X_self]
    rw [hp, smul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hji h).elim)]
    have hp : MvPowerSeries.pderiv (Sum.inl i) (vorosPertCycle 𝕜 j) = 0 := by
      rw [vorosPertCycle_def]
      exact MvPowerSeries.pderiv_X_of_ne (mt Sum.inl.inj hji)
    rw [hp, smul_zero]

/-- Self-action of `Asymptotics.vorosAlienDeriv` on $A_i$ for $n \ge 1$. -/
@[simp]
theorem vorosAlienDeriv_pertCycle_self (𝕜 : Type*) [Field 𝕜] {N : ℕ}
    {n : ℕ} (hn : 1 ≤ n) (i : Fin N) :
    vorosAlienDeriv 𝕜 i n (vorosPertCycle 𝕜 i) =
      ((-1 : 𝕜) ^ n / (n : 𝕜)) • (vorosPertCycle 𝕜 i * vorosNonpertCycle 𝕜 i ^ n) := by
  rw [vorosAlienDeriv_pertCycle 𝕜 hn i i]
  simp

/-- Every non-perturbative Voros multiplier $B_j$ is an alien constant:
$\Delta_{i, n}(B_j) = 0$. -/
@[simp]
theorem vorosAlienDeriv_nonpertCycle (𝕜 : Type*) [Field 𝕜] {N : ℕ}
    (i j : Fin N) (n : ℕ) :
    vorosAlienDeriv 𝕜 i n (vorosNonpertCycle 𝕜 j) = 0 := by
  rw [vorosAlienDeriv_def]
  split_ifs with hn0
  · simp
  · have hp : MvPowerSeries.pderiv (Sum.inl i) (vorosNonpertCycle 𝕜 j) = 0 := by
      rw [vorosNonpertCycle_def]
      exact MvPowerSeries.pderiv_X_of_ne (by simp)
    rw [smul_apply, hp, smul_zero]

/-- The total pointed alien derivation $\dot{\Delta} = -\sum_{i=0}^{N-1} A_i \log(1 + B_i)
\frac{\partial}{\partial A_i}$ on `Asymptotics.VorosCycleAlgebra 𝕜 N`. -/
def vorosPointedAlienDeriv (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} :
    Derivation 𝕜 (VorosCycleAlgebra 𝕜 N) (VorosCycleAlgebra 𝕜 N) :=
  ∑ i : Fin N,
    (-(vorosPertCycle 𝕜 i * (PowerSeries.log 𝕜).subst (vorosNonpertCycle 𝕜 i))) •
      MvPowerSeries.pderiv (Sum.inl i)

/-- Definitional unfolding of `Asymptotics.vorosPointedAlienDeriv`. -/
theorem vorosPointedAlienDeriv_def (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} :
    vorosPointedAlienDeriv 𝕜 (N := N) =
      ∑ i : Fin N,
        (-(vorosPertCycle 𝕜 i * (PowerSeries.log 𝕜).subst (vorosNonpertCycle 𝕜 i))) •
          MvPowerSeries.pderiv (Sum.inl i) := by
  rfl

/-- Action of `Asymptotics.vorosPointedAlienDeriv` on a perturbative cycle $A_j$. -/
@[simp]
theorem vorosPointedAlienDeriv_pertCycle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    (j : Fin N) :
    vorosPointedAlienDeriv 𝕜 (vorosPertCycle 𝕜 j) =
      -(vorosPertCycle 𝕜 j * (PowerSeries.log 𝕜).subst (vorosNonpertCycle 𝕜 j)) := by
  rw [vorosPointedAlienDeriv_def, derivation_sum_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · have hp : MvPowerSeries.pderiv (Sum.inl j) (vorosPertCycle 𝕜 j) = 1 := by
      rw [vorosPertCycle_def, MvPowerSeries.pderiv_X_self]
    rw [smul_apply, hp, smul_eq_mul, mul_one]
  · intro i _ hij
    have hp : MvPowerSeries.pderiv (Sum.inl i) (vorosPertCycle 𝕜 j) = 0 := by
      rw [vorosPertCycle_def]
      exact MvPowerSeries.pderiv_X_of_ne (mt Sum.inl.inj hij.symm)
    rw [smul_apply, hp, smul_zero]

/-- Action of `Asymptotics.vorosPointedAlienDeriv` on a non-perturbative Voros multiplier
$B_j$. -/
@[simp]
theorem vorosPointedAlienDeriv_nonpertCycle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    (j : Fin N) :
    vorosPointedAlienDeriv 𝕜 (vorosNonpertCycle 𝕜 j) = 0 := by
  rw [vorosPointedAlienDeriv_def, derivation_sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hp : MvPowerSeries.pderiv (Sum.inl i) (vorosNonpertCycle 𝕜 j) = 0 := by
    rw [vorosNonpertCycle_def]
    exact MvPowerSeries.pderiv_X_of_ne (by simp)
  rw [smul_apply, hp, smul_zero]

/-- Any univariate power series substituted into $B_j$ lies in the kernel of the partial
derivative with respect to any perturbative variable $A_i$. -/
theorem pderiv_pert_subst_nonpertCycle (𝕜 : Type*) [CommRing 𝕜] {N : ℕ}
    (i j : Fin N) (f : PowerSeries 𝕜) :
    MvPowerSeries.pderiv (Sum.inl i) (f.subst (vorosNonpertCycle 𝕜 j)) = 0 := by
  ext (d : Fin N ⊕ Fin N →₀ ℕ)
  let e : Fin N ⊕ Fin N →₀ ℕ := d + Finsupp.single (Sum.inl i) 1
  rw [MvPowerSeries.coeff_pderiv, vorosNonpertCycle_def,
    PowerSeries.coeff_subst_single (Sum.inr j) f e, MvPowerSeries.coeff_zero]
  have hne : e ≠ Finsupp.single (Sum.inr j) (e (Sum.inr j)) := by
    intro h
    have hval := congrArg (fun g : Fin N ⊕ Fin N →₀ ℕ ↦ g (Sum.inl i)) h
    simp [e] at hval
  rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_mul]

/-- Any univariate power series substituted into $B_j$ lies in the kernel of
`Asymptotics.vorosPointedAlienDeriv`. -/
theorem vorosPointedAlienDeriv_subst_nonpertCycle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    (j : Fin N) (f : PowerSeries 𝕜) :
    vorosPointedAlienDeriv 𝕜 (f.subst (vorosNonpertCycle 𝕜 j)) = 0 := by
  rw [vorosPointedAlienDeriv_def, derivation_sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_apply, pderiv_pert_subst_nonpertCycle, smul_zero]

/-- Iterated action of the scaled pointed alien derivation $\nu \dot{\Delta}$ on $A_i$:
$(\nu \dot{\Delta})^k(A_i) = A_i (-\nu \log(1 + B_i))^k$. -/
theorem iterated_smul_vorosPointedAlienDeriv_pertCycle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {N : ℕ} (ν : 𝕜) (i : Fin N) (k : ℕ) :
    ((ν • (vorosPointedAlienDeriv 𝕜 (N := N)).toLinearMap) ^ k) (vorosPertCycle 𝕜 i) =
      vorosPertCycle 𝕜 i * ((-ν • PowerSeries.log 𝕜).subst (vorosNonpertCycle 𝕜 i)) ^ k := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hsub : PowerSeries.HasSubst (vorosNonpertCycle 𝕜 i) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_vorosNonpertCycle 𝕜 i)
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.smul_apply, Derivation.coeFn_coe,
      Derivation.leibniz, vorosPointedAlienDeriv_pertCycle, smul_eq_mul, smul_eq_mul]
    have hker : vorosPointedAlienDeriv 𝕜
        (((-ν • PowerSeries.log 𝕜).subst (vorosNonpertCycle 𝕜 i)) ^ m) = 0 := by
      rw [← PowerSeries.subst_pow hsub]
      exact vorosPointedAlienDeriv_subst_nonpertCycle 𝕜 i ((-ν • PowerSeries.log 𝕜) ^ m)
    rw [hker, mul_zero, zero_add, PowerSeries.smul_eq_C_mul, PowerSeries.subst_mul hsub,
      PowerSeries.subst_C, MvPowerSeries.smul_eq_C_mul, map_neg, pow_succ]
    ring

/-- The Stokes substitution vector sending $A_i \mapsto A_i (1 + B_i)^{-\nu}$ and
$B_i \mapsto B_i$. -/
def vorosStokesVec (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) :
    (Fin N ⊕ Fin N) → VorosCycleAlgebra 𝕜 N
  | Sum.inl i =>
      vorosPertCycle 𝕜 i * (PowerSeries.binomialSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 i)
  | Sum.inr i => vorosNonpertCycle 𝕜 i

/-- Definitional unfolding of `Asymptotics.vorosStokesVec` on perturbative generators. -/
@[simp]
theorem vorosStokesVec_inl (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) (i : Fin N) :
    vorosStokesVec 𝕜 ν (Sum.inl i) =
      vorosPertCycle 𝕜 i * (PowerSeries.binomialSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 i) := by
  rfl

/-- Definitional unfolding of `Asymptotics.vorosStokesVec` on non-perturbative generators. -/
@[simp]
theorem vorosStokesVec_inr (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) (i : Fin N) :
    vorosStokesVec 𝕜 ν (Sum.inr i) = vorosNonpertCycle 𝕜 i := by
  rfl

/-- Substitutability of `Asymptotics.vorosStokesVec`. -/
theorem hasSubst_vorosStokesVec (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) :
    MvPowerSeries.HasSubst (vorosStokesVec 𝕜 ν : (Fin N ⊕ Fin N) → VorosCycleAlgebra 𝕜 N) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun v ↦ ?_
  cases v with
  | inl i => simp
  | inr i => simp

/-- The multi-cycle Voros Stokes automorphism $\mathfrak{S}^\nu$ on
`Asymptotics.VorosCycleAlgebra 𝕜 N`, acting by $A_i \mapsto A_i (1 + B_i)^{-\nu}$ and
$B_i \mapsto B_i$. -/
def vorosCycleStokesHom (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) :
    VorosCycleAlgebra 𝕜 N →ₐ[𝕜] VorosCycleAlgebra 𝕜 N :=
  MvPowerSeries.substAlgHom (hasSubst_vorosStokesVec 𝕜 ν)

/-- Definitional unfolding of `Asymptotics.vorosCycleStokesHom`. -/
theorem vorosCycleStokesHom_def (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) :
    vorosCycleStokesHom 𝕜 (N := N) ν =
      MvPowerSeries.substAlgHom (hasSubst_vorosStokesVec 𝕜 ν) := by
  rfl

/-- Action of `Asymptotics.vorosCycleStokesHom` on perturbative cycles:
$\mathfrak{S}^\nu(A_i) = A_i (1 + B_i)^{-\nu}$. -/
@[simp]
theorem vorosCycleStokesHom_pertCycle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    (ν : 𝕜) (i : Fin N) :
    vorosCycleStokesHom 𝕜 ν (vorosPertCycle 𝕜 i) =
      vorosPertCycle 𝕜 i * (PowerSeries.binomialSeries 𝕜 (-ν)).subst (vorosNonpertCycle 𝕜 i) := by
  rw [vorosCycleStokesHom_def]
  nth_rw 1 [vorosPertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, vorosStokesVec_inl]

/-- Alien-exponential form of `Asymptotics.vorosCycleStokesHom` on perturbative cycles:
$\mathfrak{S}^\nu(A_i) = A_i \exp(-\nu \log(1 + B_i))$. -/
theorem vorosCycleStokesHom_pertCycle_eq_alienExp (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    (ν : 𝕜) (i : Fin N) :
    vorosCycleStokesHom 𝕜 ν (vorosPertCycle 𝕜 i) =
      vorosPertCycle 𝕜 i *
        PowerSeries.subst (vorosNonpertCycle 𝕜 i)
          ((PowerSeries.exp 𝕜).subst (-ν • PowerSeries.log 𝕜)) := by
  rw [vorosCycleStokesHom_pertCycle, PowerSeries.subst_exp_smul_log]

/-- Non-perturbative Voros multipliers $B_i$ are fixed by `Asymptotics.vorosCycleStokesHom`. -/
@[simp]
theorem vorosCycleStokesHom_nonpertCycle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    (ν : 𝕜) (i : Fin N) :
    vorosCycleStokesHom 𝕜 ν (vorosNonpertCycle 𝕜 i) = vorosNonpertCycle 𝕜 i := by
  rw [vorosCycleStokesHom_def]
  nth_rw 1 [vorosNonpertCycle_def]
  rw [MvPowerSeries.substAlgHom_X, vorosStokesVec_inr]

/-- Any univariate power series substituted into $B_i$ is fixed by
`Asymptotics.vorosCycleStokesHom`. -/
theorem vorosCycleStokesHom_subst_nonpertCycle (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    (ν : 𝕜) (i : Fin N) (f : PowerSeries 𝕜) :
    vorosCycleStokesHom 𝕜 ν (f.subst (vorosNonpertCycle 𝕜 i)) =
      f.subst (vorosNonpertCycle 𝕜 i) := by
  have hunit : MvPowerSeries.HasSubst (fun _ : Unit ↦ vorosNonpertCycle 𝕜 i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_vorosNonpertCycle 𝕜 i
  rw [vorosCycleStokesHom_def, MvPowerSeries.substAlgHom_apply, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply hunit (hasSubst_vorosStokesVec 𝕜 ν)]
  congr 1
  ext _
  rw [← MvPowerSeries.substAlgHom_apply (hasSubst_vorosStokesVec 𝕜 ν), ← vorosCycleStokesHom_def,
    vorosCycleStokesHom_nonpertCycle]

/-- One-parameter composition law
$\mathfrak{S}^\mu \circ \mathfrak{S}^\nu = \mathfrak{S}^{\mu + \nu}$
for `Asymptotics.vorosCycleStokesHom`. -/
theorem vorosCycleStokesHom_comp (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (μ ν : 𝕜) :
    (vorosCycleStokesHom 𝕜 (N := N) μ).comp (vorosCycleStokesHom 𝕜 ν) =
      vorosCycleStokesHom 𝕜 (μ + ν) := by
  ext f
  rw [AlgHom.comp_apply, vorosCycleStokesHom_def, vorosCycleStokesHom_def,
    vorosCycleStokesHom_def, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_vorosStokesVec 𝕜 ν)
      (hasSubst_vorosStokesVec 𝕜 μ)]
  have hvec :
      (fun v ↦ MvPowerSeries.subst (vorosStokesVec 𝕜 μ) (vorosStokesVec 𝕜 (N := N) ν v)) =
        vorosStokesVec 𝕜 (μ + ν) := by
    funext v
    cases v with
    | inl i =>
      rw [← MvPowerSeries.substAlgHom_apply (hasSubst_vorosStokesVec 𝕜 μ),
        ← vorosCycleStokesHom_def, vorosStokesVec_inl, map_mul, vorosCycleStokesHom_pertCycle,
        vorosCycleStokesHom_subst_nonpertCycle, vorosStokesVec_inl, mul_assoc]
      congr 1
      have hsub : PowerSeries.HasSubst (vorosNonpertCycle 𝕜 i) :=
        PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_vorosNonpertCycle 𝕜 i)
      rw [← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add]
      congr 2
      ring
    | inr i =>
      rw [← MvPowerSeries.substAlgHom_apply (hasSubst_vorosStokesVec 𝕜 μ),
        ← vorosCycleStokesHom_def, vorosStokesVec_inr, vorosCycleStokesHom_nonpertCycle,
        vorosStokesVec_inr]
  rw [hvec]

/-- Identity law $\mathfrak{S}^0 = \mathrm{id}$ for `Asymptotics.vorosCycleStokesHom`. -/
@[simp]
theorem vorosCycleStokesHom_zero (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} :
    vorosCycleStokesHom 𝕜 (N := N) 0 = AlgHom.id 𝕜 (VorosCycleAlgebra 𝕜 N) := by
  ext f
  rw [vorosCycleStokesHom_def, MvPowerSeries.substAlgHom_apply, AlgHom.id_apply]
  have hvec : vorosStokesVec 𝕜 (N := N) 0 = MvPowerSeries.X := by
    ext v
    cases v with
    | inl i =>
      rw [vorosStokesVec_inl, neg_zero, PowerSeries.binomialSeries_zero,
        ← (PowerSeries.C : 𝕜 →+* PowerSeries 𝕜).map_one, PowerSeries.subst_C, map_one, mul_one,
        vorosPertCycle_def]
    | inr i =>
      rw [vorosStokesVec_inr, vorosNonpertCycle_def]
  rw [hvec, MvPowerSeries.subst_self, id_eq]

/-- The invertible Stokes algebra automorphism
$\mathfrak{S}^\nu \in \mathrm{Aut}_𝕜(\text{VorosCycleAlgebra})$
on `Asymptotics.VorosCycleAlgebra 𝕜 N`. -/
def vorosCycleStokesEquiv (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) :
    VorosCycleAlgebra 𝕜 N ≃ₐ[𝕜] VorosCycleAlgebra 𝕜 N :=
  AlgEquiv.ofAlgHom (vorosCycleStokesHom 𝕜 ν) (vorosCycleStokesHom 𝕜 (-ν))
    (by rw [vorosCycleStokesHom_comp, add_neg_cancel, vorosCycleStokesHom_zero])
    (by rw [vorosCycleStokesHom_comp, neg_add_cancel, vorosCycleStokesHom_zero])

/-- Underlying algebra homomorphism of `Asymptotics.vorosCycleStokesEquiv`. -/
@[simp, grind =]
theorem coe_vorosCycleStokesEquiv (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ} (ν : 𝕜) :
    (vorosCycleStokesEquiv 𝕜 (N := N) ν : VorosCycleAlgebra 𝕜 N → VorosCycleAlgebra 𝕜 N) =
      vorosCycleStokesHom 𝕜 ν := by
  rfl

/-- Median resummation invariance on the multi-cycle Voros algebra for any lateral resummation
pair `SPlus = SMinus ∘ vorosCycleStokesHom 𝕜 1`. -/
theorem vorosCycle_resurgent_invariance (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {N : ℕ}
    {V : Type*} {SPlus SMinus : VorosCycleAlgebra 𝕜 N → V}
    (hstokes : SPlus = SMinus ∘ vorosCycleStokesHom 𝕜 (1 : 𝕜))
    {DExact DPlus DMinus : VorosCycleAlgebra 𝕜 N}
    (hDPlus : DPlus = vorosCycleStokesHom 𝕜 (-(1 / 2 : 𝕜)) DExact)
    (hDMinus : DMinus = vorosCycleStokesHom 𝕜 (1 / 2 : 𝕜) DExact) :
    SPlus DPlus = SMinus DMinus ∧
      SPlus DPlus =
        medianResumOp SPlus (fun q : ℚ ↦ vorosCycleStokesHom 𝕜 (algebraMap ℚ 𝕜 q)) DExact := by
  refine resurgent_invariance
    (𝔖 := fun q : ℚ ↦ vorosCycleStokesHom 𝕜 (algebraMap ℚ 𝕜 q)) ?_ ?_ ?_ ?_
  · intro a b
    ext f
    rw [Function.comp_apply, map_add, ← vorosCycleStokesHom_comp, AlgHom.comp_apply]
  · simpa using hstokes
  · simpa using hDPlus
  · simpa using hDMinus

/-- Non-vacuity witness: in a nontrivial 2-cycle Voros algebra over $\mathbb{Q}$, the half-step
Stokes automorphism acts nontrivially on $A_0$, while preserving $B_0$ and matching
$\Delta_{0, 1}(A_0) = -A_0 B_0$. -/
theorem exists_vorosCycle_stokes_nontrivial :
    vorosCycleStokesHom ℚ (N := 2) (1 / 2) (vorosPertCycle ℚ 0) ≠ vorosPertCycle ℚ 0 ∧
      vorosCycleStokesHom ℚ (N := 2) (1 / 2) (vorosNonpertCycle ℚ 0) = vorosNonpertCycle ℚ 0 ∧
      vorosAlienDeriv ℚ (N := 2) 0 1 (vorosPertCycle ℚ 0) =
        -(vorosPertCycle ℚ 0 * vorosNonpertCycle ℚ 0) := by
  refine ⟨?_, vorosCycleStokesHom_nonpertCycle ℚ (1 / 2) 0, ?_⟩
  · intro h
    have hcoeff := congrArg
      (MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1)) h
    rw [vorosCycleStokesHom_pertCycle] at hcoeff
    nth_rw 1 [vorosPertCycle_def] at hcoeff
    rw [vorosNonpertCycle_def, MvPowerSeries.X_def (Sum.inl 0),
      MvPowerSeries.coeff_add_monomial_mul, one_mul, PowerSeries.coeff_subst_single,
      vorosPertCycle_def, MvPowerSeries.coeff_X] at hcoeff
    have hne : Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr (0 : Fin 2)) 1 ≠
        Finsupp.single (Sum.inl (0 : Fin 2)) 1 := by
      intro heq
      have h0 := congrArg (fun e : Fin 2 ⊕ Fin 2 →₀ ℕ ↦ e (Sum.inr 0)) heq
      simp at h0
    rw [ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim)] at hcoeff
    simp only [Finsupp.single_eq_same, ↓reduceIte, PowerSeries.binomialSeries_coeff,
      Ring.choose_one_right, smul_eq_mul, mul_one] at hcoeff
    norm_num at hcoeff
  · rw [vorosAlienDeriv_pertCycle_self ℚ le_rfl 0]
    norm_num

end VorosCycleAlgebraSection

end Asymptotics
