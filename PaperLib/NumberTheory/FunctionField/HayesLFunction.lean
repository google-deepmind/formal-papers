module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.HayesCharacter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldL
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldPNT
import PaperLib.NumberTheory.FunctionField.HayesIdelic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Hayes Character $L$-Functions and the Weil–Rhin Riemann Hypothesis

Over a finite field `F`, every Hayes character `χ : Polynomial.HayesCharacter F R ℓ M` modulo the
short-interval and Dirichlet congruence `(ℜ_ℓ, M)` attaches a formal $L$-series
`Polynomial.hayesLSeries χ` summing `χ.evalPoly f` over monic polynomials of each degree, together
with a truncated polynomial `Polynomial.hayesLPoly χ` of degree `< ℓ + M.natDegree`. When `M ≠ 0`
and `χ : Polynomial.HayesCharacter F ℂ ℓ M` is nontrivial (`χ ≠ 1`), degree-slice character
orthogonality forces all coefficients in degree `≥ ℓ + M.natDegree` to vanish, so `hayesLSeries χ`
coincides with `hayesLPoly χ` of degree at most `ℓ + M.natDegree - 1` and constant term `1`.

This module develops the formal $L$-series, polynomial rationality for nontrivial characters,
degree-truncated Euler products, the trivial-character identity, the formal logarithmic derivative
identity relating prime-power character sums to inverse-root power sums, and three unconditional
base-case and hypothesis-sharpness results under standard Lean axioms. It then proves the
Weil–Rhin Riemann Hypothesis (`Polynomial.hayesLPoly_root_norm_inv_eq_one_or_sqrt`) unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by lifting `χ` to an
idelic Hecke character via `PaperLib.Polynomial.idelicHeckeCharOfHayes`, comparing formal
logarithmic derivatives with `TauCeti.FunctionField.heckeCompleteLPoly`, and invoking the
unconditional Weil Riemann Hypothesis for function-field Hecke $L$-polynomials
(`TauCeti.FunctionField.norm_root_heckeCompleteLRecipPoly_eq_sqrt`), together with the resulting
inverse-root factorization and prime-power sum bound.

## Main declarations

* `Polynomial.hayesLSeries`, `Polynomial.hayesLPoly`, `Polynomial.coe_hayesLPoly_eq_hayesLSeries`,
  `Polynomial.eval_zero_hayesLPoly`, `Polynomial.hayesLPoly_ne_zero`,
  `Polynomial.natDegree_hayesLPoly_le`.
* `Polynomial.coeff_hayesLSeries_eq_coeff_eulerProd`,
  `Polynomial.coeff_hayesLSeries_mul_prod_one_sub_eq`,
  `Polynomial.one_sub_card_mul_hayesLSeries_one`,
  `Polynomial.sum_divisors_mul_sum_irreducibles_pow_eq_neg_sum_pow`.
* `Polynomial.gaussHayesCharacter`, `Polynomial.gaussHayesCharacter_ne_one`,
  `Polynomial.hayesLPoly_gaussHayesCharacter`,
  `Polynomial.norm_inv_root_hayesLPoly_gaussHayesCharacter`,
  `Polynomial.quadHayesCharacterZModThree`, `Polynomial.quadHayesCharacterZModThree_ne_one`,
  `Polynomial.hayesLPoly_quadHayesCharacterZModThree`,
  `Polynomial.isRoot_one_hayesLPoly_quadHayesCharacterZModThree`,
  `Polynomial.one_sub_card_mul_hayesLSeries_one_one`,
  `Polynomial.norm_card_ne_one_and_ne_sqrt_card`.
* `Polynomial.hayesLPoly_root_norm_inv_eq_one_or_sqrt`,
  `Polynomial.exists_hayesLPoly_eq_prod_and_norm_mem`,
  `Polynomial.norm_sum_divisors_mul_irreducibles_pow_le`.

## References

* A. Weil, *Basic Number Theory*, 3rd ed., Grundlehren Math. Wiss. 144, Springer, 1974, Thm. 6,
  p. 134.
* G. Rhin, *Répartition modulo 1 dans un corps de séries formelles sur un corps fini*,
  Dissertationes Math. (Rozprawy Mat.) 95 (1972), Thm. 3.
* G. W. Effinger and D. R. Hayes, *Additive Number Theory of Polynomials over a Finite Field*,
  Oxford Mathematical Monographs, Oxford Univ. Press, 1991, Thm. 5.6.
* D. R. Hayes, *The distribution of irreducibles in GF[q, x]*, Trans. Amer. Math. Soc. 117
  (1965), 101–127.
* Ofir Gorodetsky, *Mean values of arithmetic functions in short intervals and in arithmetic
  progressions in the large-degree limit*, arXiv:1810.00483 (2018) (source licensed under CC BY
  4.0).
-/

public section

open scoped PowerSeries

universe u

namespace Polynomial

/-! ### 1. Formal Hayes $L$-Series and Polynomial $L$-Function -/

section SeriesAndPoly

private theorem monicPolysOfNatDegree_zero (F : Type*) [Field F] [Finite F] :
    monicPolysOfNatDegree F 0 = {1} := by
  ext f; rw [mem_monicPolysOfNatDegree, Finset.mem_singleton]
  exact ⟨fun ⟨hf, hd⟩ ↦ eq_one_of_monic_natDegree_zero hf hd,
    fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩

/-- Formal $L$-series attached to a Hayes character `χ : HayesCharacter F R ℓ M`, with `n`-th
coefficient equal to the sum of `χ.evalPoly f` over `monicPolysOfNatDegree F n`. -/
noncomputable def hayesLSeries {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f

/-- Definitional unfolding of `Polynomial.hayesLSeries`. -/
theorem hayesLSeries_def {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M) :
    hayesLSeries χ = PowerSeries.mk fun n ↦ ∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f := by
  unfold hayesLSeries; rfl

@[simp, grind =]
theorem coeff_hayesLSeries {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M) (n : ℕ) :
    PowerSeries.coeff n (hayesLSeries χ) = ∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f := by
  rw [hayesLSeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_hayesLSeries {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M) :
    PowerSeries.constantCoeff (hayesLSeries χ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_hayesLSeries,
    monicPolysOfNatDegree_zero, Finset.sum_singleton, HayesCharacter.evalPoly_one]

/-- Polynomial truncation of the Hayes $L$-series below degree `ℓ + M.natDegree`. -/
noncomputable def hayesLPoly {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M) : R[X] :=
  ∑ n ∈ Finset.range (ℓ + M.natDegree),
    Polynomial.C (∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f) * Polynomial.X ^ n

/-- Definitional unfolding of `Polynomial.hayesLPoly`. -/
theorem hayesLPoly_def {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M) :
    hayesLPoly χ = ∑ n ∈ Finset.range (ℓ + M.natDegree),
      Polynomial.C (∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f) * Polynomial.X ^ n := by
  unfold hayesLPoly; rfl

@[simp, grind =]
theorem coeff_hayesLPoly {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M) (n : ℕ) :
    (hayesLPoly χ).coeff n =
      if n < ℓ + M.natDegree then ∑ f ∈ monicPolysOfNatDegree F n, χ.evalPoly f else 0 := by
  have hsum_coeff : ∀ s : Finset ℕ,
      (∑ m ∈ s, Polynomial.C (∑ f ∈ monicPolysOfNatDegree F m, χ.evalPoly f) *
        Polynomial.X ^ m).coeff n =
      ∑ m ∈ s, (Polynomial.C (∑ f ∈ monicPolysOfNatDegree F m, χ.evalPoly f) *
        Polynomial.X ^ m).coeff n := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, ih]
  rw [hayesLPoly_def, hsum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · exact (Finset.sum_eq_single n (fun m _ hmn ↦ ite_eq_right (Ne.symm hmn))
      (fun hn' ↦ absurd (Finset.mem_range.mpr hn) hn')).trans (ite_eq_left rfl)
  · exact Finset.sum_eq_zero fun m hm ↦
      ite_eq_right fun (h : n = m) ↦ hn (h ▸ Finset.mem_range.mp hm)

/-- For `M ≠ 0` and nontrivial `χ : HayesCharacter F ℂ ℓ M`, the formal $L$-series coincides with
the polynomial `hayesLPoly χ` coerced to `ℂ⟦X⟧`. -/
theorem coe_hayesLPoly_eq_hayesLSeries {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1) :
    (hayesLPoly χ : ℂ⟦X⟧) = hayesLSeries χ := by
  classical
  ext n; rw [coeff_coe, coeff_hayesLPoly, coeff_hayesLSeries]
  split_ifs with hn
  · rfl
  · rw [HayesCharacter.sum_monicPolysOfNatDegree_evalPoly hM (le_of_not_gt hn) χ, ite_eq_right hχ]

/-- For `M ≠ 0` and nontrivial `χ ≠ 1`, `hayesLPoly χ` evaluates to `1` at `0`. -/
theorem eval_zero_hayesLPoly {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F R ℓ M} (hχ : χ ≠ 1) :
    (hayesLPoly χ).eval 0 = 1 := by
  have hpos : 0 < ℓ + M.natDegree := HayesCharacter.one_le_add_natDegree_of_ne_one hM hχ
  rw [← coeff_zero_eq_eval_zero, coeff_hayesLPoly, ite_eq_left hpos,
    monicPolysOfNatDegree_zero, Finset.sum_singleton, HayesCharacter.evalPoly_one]

/-- Over a nontrivial semiring `R`, `hayesLPoly χ` is nonzero whenever `M ≠ 0` and `χ ≠ 1`. -/
theorem hayesLPoly_ne_zero {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    [Nontrivial R] {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F R ℓ M} (hχ : χ ≠ 1) :
    hayesLPoly χ ≠ 0 := fun h0 ↦
  zero_ne_one (α := R) (by simpa [h0] using eval_zero_hayesLPoly hM hχ)

/-- For `M ≠ 0` and nontrivial `χ ≠ 1`, `(hayesLPoly χ).natDegree ≤ ℓ + M.natDegree - 1`. -/
theorem natDegree_hayesLPoly_le {F : Type*} [Field F] [Finite F] {R : Type*} [CommSemiring R]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F R ℓ M} (hχ : χ ≠ 1) :
    (hayesLPoly χ).natDegree ≤ ℓ + M.natDegree - 1 := by
  have hpos := HayesCharacter.one_le_add_natDegree_of_ne_one hM hχ
  exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_hayesLPoly, ite_eq_right (by omega)]

end SeriesAndPoly

/-! ### 2. Truncated Euler Product, Trivial Character Identity, and Logarithmic Derivative -/

section EulerAndLogDeriv

private noncomputable def eulerGeomFactor {R : Type*} [CommSemiring R] (d : ℕ) (c : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ if d ∣ k then c ^ (k / d) else 0

private theorem eulerGeomFactor_mul_one_sub {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (c : R) : eulerGeomFactor d c * (1 - PowerSeries.C c * PowerSeries.X ^ d) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, mul_comm _ (PowerSeries.C c * _), mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  dsimp [eulerGeomFactor]; simp only [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [show ¬ d ≤ 0 by omega]
  · rw [ite_eq_right hn0.ne']
    by_cases hdn : d ≤ n
    · rw [ite_eq_left hdn]
      by_cases hdvd : d ∣ n
      · obtain ⟨_ | q, hq⟩ := hdvd; · omega
        have hsub : n - d = d * q := by rw [hq, Nat.mul_succ, Nat.add_sub_cancel]
        rw [ite_eq_left ⟨q + 1, hq⟩, ite_eq_left ⟨q, hsub⟩, hsub,
          Nat.mul_div_right _ (by omega), hq, Nat.mul_div_right _ (by omega), pow_succ', sub_self]
      · have hnd : ¬ d ∣ (n - d) := fun h ↦
          hdvd (by simpa [Nat.sub_add_cancel hdn] using dvd_add h (dvd_refl d))
        rw [ite_eq_right hdvd, ite_eq_right hnd, mul_zero, sub_zero]
    · rw [ite_eq_right hdn, ite_eq_right fun h ↦ hdn (Nat.le_of_dvd hn0 h), mul_zero, sub_zero]

private theorem coeff_mul_congr_of_le {R : Type*} [Semiring R] {f₁ f₂ g₁ g₂ : R⟦X⟧} {N : ℕ}
    (hf : ∀ k ≤ N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ N, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) {n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (f₁ * g₁) = PowerSeries.coeff n (f₂ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Finset.mem_antidiagonal] at hp; rw [hf p.1 (by omega), hg p.2 (by omega)]

private noncomputable def supportedMonics {F : Type*} [Field F] [Finite F]
    (S : Finset F[X]) (n : ℕ) : Finset F[X] := by
  classical
  exact (monicPolysOfNatDegree F n).filter fun f ↦
    ∀ q : F[X], q.Monic → Irreducible q → q ∣ f → q ∈ S

private theorem mem_supportedMonics {F : Type*} [Field F] [Finite F] {S : Finset F[X]} {n : ℕ}
    {f : F[X]} : f ∈ supportedMonics S n ↔ f.Monic ∧ f.natDegree = n ∧
      ∀ q : F[X], q.Monic → Irreducible q → q ∣ f → q ∈ S := by
  classical rw [supportedMonics, Finset.mem_filter, mem_monicPolysOfNatDegree, and_assoc]

private theorem exists_pow_mul_not_dvd {F : Type*} [Field F] {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) : ∀ {n : ℕ} {f : F[X]}, f.Monic → f.natDegree = n →
      ∃ e : ℕ, ∃ g : F[X], g.Monic ∧ ¬ P ∣ g ∧ f = P ^ e * g := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hfm hfd
    by_cases hdvd : P ∣ f
    · obtain ⟨f₁, hf₁⟩ := hdvd
      have hf₁0 : f₁ ≠ 0 := fun h ↦ hfm.ne_zero (by rw [hf₁, h, mul_zero])
      have hf₁m : f₁.Monic := by
        have hlc := congrArg leadingCoeff hf₁
        rwa [hfm.leadingCoeff, leadingCoeff_mul, hPm.leadingCoeff, one_mul, eq_comm] at hlc
      have hdeg := congrArg natDegree hf₁
      rw [hfd, natDegree_mul hPm.ne_zero hf₁0] at hdeg
      have := hPi.natDegree_pos
      obtain ⟨e, g, hgm, hng, hfg⟩ := ih f₁.natDegree (by omega) hf₁m rfl
      exact ⟨e + 1, g, hgm, hng, by rw [hf₁, hfg, pow_succ', mul_assoc]⟩
    · exact ⟨0, f, hfm, hdvd, by rw [pow_zero, one_mul]⟩

private theorem dvd_of_pow_mul_eq_of_lt {F : Type*} [Field F] {P h₁ h₂ : F[X]} (hPm : P.Monic)
    {u v : ℕ} (huv : u < v) (heq : P ^ u * h₁ = P ^ v * h₂) : P ∣ h₁ := by
  have hpow : P ^ v = P ^ u * (P * P ^ (v - u - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, mul_assoc] at heq
  exact ⟨P ^ (v - u - 1) * h₂, by
    simpa [mul_assoc] using mul_left_cancel₀ (pow_ne_zero u hPm.ne_zero) heq⟩

private theorem coeff_prod_eulerGeomFactor_eq_sum_supportedMonics {F : Type*} [Field F] [Finite F]
    {R : Type*} [CommSemiring R] {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M)
    {S : Finset F[X]} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (n : ℕ) :
    PowerSeries.coeff n (∏ P ∈ S, eulerGeomFactor P.natDegree (χ.evalPoly P)) =
      ∑ f ∈ supportedMonics S n, χ.evalPoly f := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have h0 : supportedMonics (∅ : Finset F[X]) 0 = {1} := by
        ext f; rw [mem_supportedMonics, Finset.mem_singleton]
        exact ⟨fun ⟨hf, hd, _⟩ ↦ eq_one_of_monic_natDegree_zero hf hd, fun h ↦ h ▸
          ⟨monic_one, natDegree_one, fun _ _ hqi hqd ↦
            absurd (isUnit_of_dvd_one hqd) hqi.not_isUnit⟩⟩
      rw [h0, Finset.sum_singleton, HayesCharacter.evalPoly_one, ite_eq_left rfl]
    · have hempty : supportedMonics (∅ : Finset F[X]) n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
        obtain ⟨hfm, hfd, hsupp⟩ := mem_supportedMonics.mp hf
        have hnu : ¬ IsUnit f := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
        obtain ⟨q, hqi, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hfm.ne_zero
        have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqi.ne_zero
        have huq : IsUnit (C q.leadingCoeff⁻¹) := (IsUnit.mk0 _ (inv_ne_zero hlc)).map C
        have hq₀m : (C q.leadingCoeff⁻¹ * q).Monic := by
          rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
        have hassoc : Associated q (C q.leadingCoeff⁻¹ * q) :=
          (associated_unit_mul_left q _ huq).symm
        exact Finset.notMem_empty _
          (hsupp _ hq₀m (hassoc.irreducible hqi) (hassoc.symm.dvd.trans hqd))
      rw [hempty, Finset.sum_empty, ite_eq_right hn0.ne']
  | @insert P S hPS ih =>
    have hP := hS P (Finset.mem_insert_self P S)
    have hS' : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q := fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hPS, PowerSeries.coeff_mul]; simp_rw [ih hS']
    set T := ((Finset.antidiagonal n).filter fun p ↦ P.natDegree ∣ p.1).sigma
      fun p ↦ supportedMonics S p.2
    have hL : ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (eulerGeomFactor P.natDegree (χ.evalPoly P)) *
          ∑ g ∈ supportedMonics S p.2, χ.evalPoly g =
        ∑ x ∈ T, χ.evalPoly (P ^ (x.1.1 / P.natDegree) * x.2) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun p ↦ P.natDegree ∣ p.1) _)
        (fun p _ hnot ↦ by
          rw [Finset.mem_filter] at hnot; push Not at hnot
          simp [eulerGeomFactor, ite_eq_right (hnot ‹_›)]), Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [eulerGeomFactor, PowerSeries.coeff_mk, ite_eq_left (Finset.mem_filter.mp hp).2,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun g hg ↦ by
        rw [HayesCharacter.evalPoly_mul_of_monic χ (hP.1.pow _) (mem_supportedMonics.mp hg).1,
          HayesCharacter.evalPoly_pow_of_monic χ hP.1]
    rw [hL]
    refine Finset.sum_bij (fun x _ ↦ P ^ (x.1.1 / P.natDegree) * x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨⟨a, b⟩, g⟩ hx
      obtain ⟨hp, hg⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hab, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hgm, hgd, hgsupp⟩ := mem_supportedMonics.mp hg
      refine mem_supportedMonics.mpr ⟨(hP.1.pow _).mul hgm, ?_, fun q hqm hqi hqd ↦ ?_⟩
      · rw [natDegree_mul (hP.1.pow _).ne_zero hgm.ne_zero, hP.1.natDegree_pow, hgd,
          Nat.div_mul_cancel hdvd, Finset.mem_antidiagonal.mp hab]
      · rcases hqi.prime.dvd_or_dvd hqd with hqP | hqg
        · exact (eq_of_monic_of_associated hqm hP.1
            (hqi.associated_of_dvd hP.2 (hqi.prime.dvd_of_dvd_pow hqP))) ▸
            Finset.mem_insert_self P S
        · exact Finset.mem_insert_of_mem (hgsupp q hqm hqi hqg)
    · rintro ⟨⟨a₁, b₁⟩, g₁⟩ hx₁ ⟨⟨a₂, b₂⟩, g₂⟩ hx₂ heq
      dsimp only at heq
      obtain ⟨hp₁, hg₁⟩ := Finset.mem_sigma.mp hx₁; obtain ⟨hp₂, hg₂⟩ := Finset.mem_sigma.mp hx₂
      obtain ⟨hab₁, hdvd₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hab₂, hdvd₂⟩ := Finset.mem_filter.mp hp₂
      dsimp only at hab₁ hab₂ hdvd₁ hdvd₂
      rw [Finset.mem_antidiagonal] at hab₁ hab₂
      have hng₁ : ¬ P ∣ g₁ := fun h ↦ hPS ((mem_supportedMonics.mp hg₁).2.2 P hP.1 hP.2 h)
      have hng₂ : ¬ P ∣ g₂ := fun h ↦ hPS ((mem_supportedMonics.mp hg₂).2.2 P hP.1 hP.2 h)
      have he12 : a₁ / P.natDegree = a₂ / P.natDegree := by
        rcases lt_trichotomy (a₁ / P.natDegree) (a₂ / P.natDegree) with hlt | he | hlt
        · exact absurd (dvd_of_pow_mul_eq_of_lt hP.1 hlt heq) hng₁
        · exact he
        · exact absurd (dvd_of_pow_mul_eq_of_lt hP.1 hlt heq.symm) hng₂
      have hg12 : g₁ = g₂ := mul_left_cancel₀ (pow_ne_zero _ hP.1.ne_zero) (he12 ▸ heq)
      have ha12 : a₁ = a₂ := by
        rw [← Nat.div_mul_cancel hdvd₁, ← Nat.div_mul_cancel hdvd₂, he12]
      have hb12 : b₁ = b₂ := by omega
      cases ha12; cases hb12; cases hg12; rfl
    · intro f hf
      obtain ⟨hfm, hfd, hfsupp⟩ := mem_supportedMonics.mp hf
      obtain ⟨e, g, hgm, hng, hfg⟩ := exists_pow_mul_not_dvd hP.1 hP.2 hfm hfd
      have hdeg_eq : e * P.natDegree + g.natDegree = n := by
        rw [← hP.1.natDegree_pow, ← natDegree_mul (hP.1.pow e).ne_zero hgm.ne_zero, ← hfg, hfd]
      have hgs : g ∈ supportedMonics S g.natDegree :=
        mem_supportedMonics.mpr ⟨hgm, rfl, fun q hqm hqi hqg ↦
          (Finset.mem_insert.mp (hfsupp q hqm hqi
            (hfg ▸ dvd_mul_of_dvd_right hqg _))).resolve_left fun hqP ↦ hng (hqP ▸ hqg)⟩
      exact ⟨⟨(e * P.natDegree, g.natDegree), g⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hdeg_eq, ⟨e, mul_comm _ _⟩⟩, hgs⟩,
        by dsimp; rw [Nat.mul_div_left e hP.2.natDegree_pos, hfg]⟩

/-- **Degree-`N` Euler product for Hayes $L$-series**: for all `n ≤ N`, the `n`-th coefficient of
`hayesLSeries χ` agrees with that of the finite Euler product over monic irreducibles of degree
`1 ≤ d ≤ N`. -/
theorem coeff_hayesLSeries_eq_coeff_eulerProd {F : Type*} [Field F] [Finite F]
    {R : Type*} [CommSemiring R] {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M)
    {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (hayesLSeries χ) =
      PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 N, ∏ P ∈ monicIrreduciblesFinset F d,
        PowerSeries.mk fun k ↦ if d ∣ k then χ.evalPoly P ^ (k / d) else 0) := by
  classical
  set S := (Finset.Icc 1 N).biUnion (monicIrreduciblesFinset F)
  have hprod : (∏ d ∈ Finset.Icc 1 N, ∏ P ∈ monicIrreduciblesFinset F d,
      (PowerSeries.mk fun k ↦ if d ∣ k then χ.evalPoly P ^ (k / d) else 0 : R⟦X⟧)) =
      ∏ P ∈ S, eulerGeomFactor P.natDegree (χ.evalPoly P) := by
    rw [Finset.prod_biUnion fun _ _ _ _ hne ↦ disjoint_monicIrreduciblesFinset hne]
    exact Finset.prod_congr rfl fun d _ ↦ Finset.prod_congr rfl fun P hP ↦ by
      rw [(mem_monicIrreduciblesFinset.mp hP).2.2]; rfl
  have hS : ∀ P ∈ S, P.Monic ∧ Irreducible P := fun P hP ↦ by
    obtain ⟨_, _, hPd⟩ := Finset.mem_biUnion.mp hP
    exact ⟨(mem_monicIrreduciblesFinset.mp hPd).1, (mem_monicIrreduciblesFinset.mp hPd).2.1⟩
  have hsupp : supportedMonics S n = monicPolysOfNatDegree F n := by
    ext f; rw [mem_supportedMonics, mem_monicPolysOfNatDegree]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨hfm, hfd⟩ ↦ ⟨hfm, hfd, fun q hqm hqi hqf ↦
      Finset.mem_biUnion.mpr ⟨q.natDegree, Finset.mem_Icc.mpr ⟨hqi.natDegree_pos,
        (natDegree_le_of_dvd hqf hfm.ne_zero).trans (hfd ▸ hn)⟩,
        mem_monicIrreduciblesFinset.mpr ⟨hqm, hqi, rfl⟩⟩⟩⟩
  rw [hprod, coeff_prod_eulerGeomFactor_eq_sum_supportedMonics χ hS, hsupp, coeff_hayesLSeries]

/-- Multiplying `hayesLSeries χ` by the inverse Euler product over monic irreducibles of degree
`1 ≤ d ≤ N` yields `1` in all degrees `n ≤ N`. -/
theorem coeff_hayesLSeries_mul_prod_one_sub_eq {F : Type*} [Field F] [Finite F]
    {R : Type*} [CommRing R] {ℓ : ℕ} {M : F[X]} (χ : HayesCharacter F R ℓ M)
    {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n
      (hayesLSeries χ * ∏ d ∈ Finset.Icc 1 N, ∏ P ∈ monicIrreduciblesFinset F d,
        (1 - PowerSeries.C (χ.evalPoly P) * PowerSeries.X ^ d)) =
      if n = 0 then 1 else 0 := by
  set G : R⟦X⟧ := ∏ d ∈ Finset.Icc 1 N, ∏ P ∈ monicIrreduciblesFinset F d,
    eulerGeomFactor d (χ.evalPoly P)
  set E : R⟦X⟧ := ∏ d ∈ Finset.Icc 1 N, ∏ P ∈ monicIrreduciblesFinset F d,
    (1 - PowerSeries.C (χ.evalPoly P) * PowerSeries.X ^ d)
  have hGE : G * E = 1 := by
    dsimp only [G, E]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun d hd ↦ ?_; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun _ _ ↦ eulerGeomFactor_mul_one_sub (Finset.mem_Icc.mp hd).1 _
  exact (coeff_mul_congr_of_le (fun _ hk ↦ coeff_hayesLSeries_eq_coeff_eulerProd χ hk)
    (fun _ _ ↦ rfl) hn).trans
    (by change PowerSeries.coeff n (G * E) = _; rw [hGE, PowerSeries.coeff_one])

/-- For the trivial Hayes character modulo `(ℜ_ℓ, 1)`, `(1 - |F| X) * hayesLSeries 1 = 1` in
`ℂ⟦X⟧`. -/
theorem one_sub_card_mul_hayesLSeries_one_one {F : Type*} [Field F] [Finite F] (ℓ : ℕ) :
    (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
      hayesLSeries (1 : HayesCharacter F ℂ ℓ 1) = 1 := by
  classical
  have hcoeff : ∀ k : ℕ,
      PowerSeries.coeff k (hayesLSeries (1 : HayesCharacter F ℂ ℓ 1)) = (Nat.card F : ℂ) ^ k := by
    intro k; rw [coeff_hayesLSeries]
    rw [Finset.sum_congr rfl fun f hf ↦ by
      have hfm := ((mem_monicPolysOfNatDegree k).mp hf).1
      rw [HayesCharacter.one_evalPoly_of_monic one_ne_zero hfm, ite_eq_left isCoprime_one_right],
      Finset.sum_const, card_monicPolysOfNatDegree, nsmul_one, Nat.cast_pow]
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, hcoeff 0, pow_zero, ite_eq_left rfl]
  · rw [PowerSeries.coeff_succ_X_mul, hcoeff (n + 1), hcoeff n, pow_succ', sub_self,
      ite_eq_right (Nat.succ_ne_zero n)]

/-- **Trivial Hayes character identity**: for every nonzero modulus `M : F[X]` over a finite field
`F`, multiplying `hayesLSeries (1 : HayesCharacter F ℂ ℓ M)` by `1 - |F| X` yields the finite
product of `1 - X ^ P.natDegree` over all monic irreducible divisors `P` of `M`. -/
theorem one_sub_card_mul_hayesLSeries_one {F : Type*} [Field F] [Finite F] (ℓ : ℕ)
    {M : F[X]} (hM : M ≠ 0) [DecidablePred (Irreducible : F[X] → Prop)] :
    (1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X) *
        hayesLSeries (1 : HayesCharacter F ℂ ℓ M) =
      ((monicDivisors M).filter Irreducible).prod fun P ↦
        (1 - (PowerSeries.X : ℂ⟦X⟧) ^ P.natDegree) := by
  classical
  ext n; set N := max n M.natDegree
  have hnN : n ≤ N := le_max_left n M.natDegree
  have hMN : M.natDegree ≤ N := le_max_right n M.natDegree
  set qX : ℂ⟦X⟧ := 1 - PowerSeries.C (Nat.card F : ℂ) * PowerSeries.X
  set S : Finset F[X] := (Finset.Icc 1 N).biUnion (monicIrreduciblesFinset F)
  set χ₀ : HayesCharacter F ℂ 0 1 := 1
  set χ₁ : HayesCharacter F ℂ ℓ M := 1
  set F_full : ℂ⟦X⟧ := ∏ P ∈ S, (1 - (PowerSeries.X : ℂ⟦X⟧) ^ P.natDegree)
  set F_M : ℂ⟦X⟧ := ∏ d ∈ Finset.Icc 1 N, ∏ P ∈ monicIrreduciblesFinset F d,
    (1 - PowerSeries.C (χ₁.evalPoly P) * PowerSeries.X ^ d)
  set D_M : ℂ⟦X⟧ := ((monicDivisors M).filter Irreducible).prod fun P ↦
    (1 - (PowerSeries.X : ℂ⟦X⟧) ^ P.natDegree)
  have hF0 : (∏ d ∈ Finset.Icc 1 N, ∏ P ∈ monicIrreduciblesFinset F d,
      (1 - PowerSeries.C (χ₀.evalPoly P) * PowerSeries.X ^ d)) = F_full := by
    dsimp only [F_full, S]
    rw [Finset.prod_biUnion fun _ _ _ _ hne ↦ disjoint_monicIrreduciblesFinset hne]
    refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun P hP ↦ ?_
    obtain ⟨hPm, _, hPd⟩ := mem_monicIrreduciblesFinset.mp hP
    rw [HayesCharacter.one_evalPoly_of_monic one_ne_zero hPm, ite_eq_left isCoprime_one_right,
      map_one, one_mul, hPd]
  have hqX_congr : ∀ k ≤ N, PowerSeries.coeff k F_full = PowerSeries.coeff k qX := fun k hk ↦ by
    have hmul1 : qX * (hayesLSeries χ₀ * F_full) = F_full := by
      rw [← mul_assoc, one_sub_card_mul_hayesLSeries_one_one 0, one_mul]
    refine (congrArg (PowerSeries.coeff k) hmul1).symm.trans ?_
    exact (coeff_mul_congr_of_le (g₂ := (1 : ℂ⟦X⟧)) (fun _ _ ↦ rfl) (fun j hj ↦ by
      rw [← hF0, coeff_hayesLSeries_mul_prod_one_sub_eq χ₀ hj, PowerSeries.coeff_one]) hk).trans
      (by rw [mul_one])
  have hdiv_eq : (monicDivisors M).filter (fun P : F[X] ↦ Irreducible P) =
      S.filter (fun P ↦ P ∣ M) := by
    ext P; simp only [Finset.mem_filter, mem_monicDivisors_of_ne_zero hM, S, Finset.mem_biUnion,
      Finset.mem_Icc, mem_monicIrreduciblesFinset]
    exact ⟨fun ⟨⟨hPm, hPM⟩, hPi⟩ ↦ ⟨⟨P.natDegree, ⟨hPi.natDegree_pos,
      (natDegree_le_of_dvd hPM hM).trans hMN⟩, hPm, hPi, rfl⟩, hPM⟩,
      fun ⟨⟨_, _, hPm, hPi, _⟩, hPM⟩ ↦ ⟨⟨hPm, hPM⟩, hPi⟩⟩
  have hDF : D_M * F_M = F_full := by
    have hDM : D_M = ∏ P ∈ S.filter (fun P ↦ P ∣ M),
        (1 - (PowerSeries.X : ℂ⟦X⟧) ^ P.natDegree) := by
      dsimp only [D_M]; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; convert hdiv_eq
    have hFM : F_M = ∏ P ∈ S.filter (fun P ↦ ¬ P ∣ M),
        (1 - (PowerSeries.X : ℂ⟦X⟧) ^ P.natDegree) := by
      have hterm : ∏ P ∈ S, (1 - PowerSeries.C (χ₁.evalPoly P) *
          (PowerSeries.X : ℂ⟦X⟧) ^ P.natDegree) = F_M := by
        dsimp only [F_M, S]
        rw [Finset.prod_biUnion fun _ _ _ _ hne ↦ disjoint_monicIrreduciblesFinset hne]
        exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun P hP ↦ by
          rw [(mem_monicIrreduciblesFinset.mp hP).2.2]
      rw [← hterm, ← Finset.prod_filter_mul_prod_filter_not S (fun P ↦ P ∣ M)]
      have h1 : ∏ P ∈ S.filter (fun P ↦ P ∣ M),
          (1 - PowerSeries.C (χ₁.evalPoly P) * (PowerSeries.X : ℂ⟦X⟧) ^ P.natDegree) = 1 :=
        Finset.prod_eq_one fun P hP ↦ by
          obtain ⟨hPS, hPM⟩ := Finset.mem_filter.mp hP
          obtain ⟨_, _, hPd⟩ := Finset.mem_biUnion.mp hPS
          have hPi := (mem_monicIrreduciblesFinset.mp hPd).2.1
          rw [HayesCharacter.evalPoly_of_not_isCoprime χ₁ hM
            (fun hc ↦ (hPi.coprime_iff_not_dvd.mp hc) hPM), map_zero, zero_mul, sub_zero]
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      obtain ⟨hPS, hnPM⟩ := Finset.mem_filter.mp hP
      obtain ⟨_, _, hPd⟩ := Finset.mem_biUnion.mp hPS
      obtain ⟨hPm, hPi, _⟩ := mem_monicIrreduciblesFinset.mp hPd
      rw [HayesCharacter.one_evalPoly_of_monic hM hPm,
        ite_eq_left (hPi.coprime_iff_not_dvd.mpr hnPM), map_one, one_mul]
    rw [hDM, hFM, Finset.prod_filter_mul_prod_filter_not]
  calc PowerSeries.coeff n (qX * hayesLSeries χ₁)
      = PowerSeries.coeff n (F_full * hayesLSeries χ₁) :=
          coeff_mul_congr_of_le (fun k hk ↦ (hqX_congr k hk).symm) (fun _ _ ↦ rfl) hnN
    _ = PowerSeries.coeff n (D_M * (hayesLSeries χ₁ * F_M)) := by rw [← hDF]; ring_nf
    _ = PowerSeries.coeff n (D_M * (1 : ℂ⟦X⟧)) :=
          coeff_mul_congr_of_le (fun _ _ ↦ rfl) (fun k hk ↦ by
            rw [coeff_hayesLSeries_mul_prod_one_sub_eq χ₁ hk, PowerSeries.coeff_one]) hnN
    _ = PowerSeries.coeff n D_M := by rw [mul_one]

private theorem logDeriv_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.logDeriv (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.logDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, PowerSeries.logDeriv_def, PowerSeries.logOf_one,
      map_zero]
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1 :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, Finset.sum_insert has, PowerSeries.logDeriv_def,
      PowerSeries.logOf_mul ha (by rw [map_prod, Finset.prod_eq_one hs]), map_add,
      ← PowerSeries.logDeriv_def, ← PowerSeries.logDeriv_def, ih hs]

private theorem constantCoeff_one_sub_C_mul_X_pow {d : ℕ} (hd : d ≠ 0) (c : ℂ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X ^ d) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd; simp [pow_succ]

private theorem coeff_logDeriv_one_sub_C_mul_X_pow {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (c : ℂ) :
    PowerSeries.coeff (n - 1)
        (PowerSeries.logDeriv (1 - PowerSeries.C c * PowerSeries.X ^ d)) =
      if d ∣ n then -(d : ℂ) * c ^ (n / d) else 0 := by
  set E : ℂ⟦X⟧ := 1 - PowerSeries.C c * PowerSeries.X ^ d
  have hE0 : PowerSeries.constantCoeff E = 1 := constantCoeff_one_sub_C_mul_X_pow (by omega) c
  have huE : IsUnit E := PowerSeries.isUnit_iff_constantCoeff.mpr (hE0 ▸ isUnit_one)
  set g : ℂ⟦X⟧ := -PowerSeries.C ((d : ℂ) * c) * (PowerSeries.X ^ (d - 1) * eulerGeomFactor d c)
  have hdE : PowerSeries.derivative E =
      -PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ (d - 1) := by
    ext k; rw [PowerSeries.coeff_derivative]
    simp only [E, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, neg_mul, map_neg]
    by_cases hkd : k + 1 = d
    · have hk : k = d - 1 := by omega
      have hd_cast : (d : ℂ) = (k : ℂ) + 1 := by exact_mod_cast hkd.symm
      rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_left hkd, ite_eq_left hk, hd_cast]; ring
    · have hk : k ≠ d - 1 := by omega
      rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hkd, ite_eq_right hk]; ring
  have hgE : g * E = PowerSeries.derivative E := by
    calc g * E = -PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ (d - 1) *
            (eulerGeomFactor d c * E) := by ring
      _ = PowerSeries.derivative E := by rw [eulerGeomFactor_mul_one_sub hd c, mul_one, hdE]
  rw [show PowerSeries.logDeriv E = g from
    huE.mul_right_cancel ((PowerSeries.logDeriv_mul E hE0).trans hgE.symm)]
  dsimp only [g, eulerGeomFactor]
  rw [neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · rw [ite_eq_left (by omega : d - 1 ≤ n - 1), show n - 1 - (d - 1) = n - d by omega,
      PowerSeries.coeff_mk]
    by_cases hdvd : d ∣ n
    · obtain ⟨_ | q, hq⟩ := hdvd; · omega
      have hnd : n - d = d * q := by rw [hq, Nat.mul_succ, Nat.add_sub_cancel]
      rw [ite_eq_left ⟨q, hnd⟩, ite_eq_left ⟨q + 1, hq⟩, hnd, Nat.mul_div_right _ (by omega),
        hq, Nat.mul_div_right _ (by omega), pow_succ']; ring
    · have hnd : ¬ d ∣ (n - d) := fun h ↦
        hdvd (by simpa [Nat.sub_add_cancel hdn] using dvd_add h (dvd_refl d))
      rw [ite_eq_right hnd, ite_eq_right hdvd, mul_zero, neg_zero]
  · rw [ite_eq_right (by omega : ¬ d - 1 ≤ n - 1), ite_eq_right fun h ↦ hdn (Nat.le_of_dvd hn h),
      mul_zero, neg_zero]

private theorem coe_prod_powerSeries {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) :
    ((∏ i ∈ s, p i : ℂ[X]) : ℂ⟦X⟧) = ∏ i ∈ s, (p i : ℂ⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Polynomial.coe_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Polynomial.coe_mul, ih]

/-- **Formal logarithmic derivative identity**: if `M ≠ 0`, `χ ≠ 1`, and `hayesLPoly χ` factors as
`∏ i : Fin m, (1 - C (γ i) * X)`, then for every `n ≥ 1` the degree-weighted sum of prime-power
character values equals `- ∑ i : Fin m, γ i ^ n`. -/
theorem sum_divisors_mul_sum_irreducibles_pow_eq_neg_sum_pow {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1)
    {m : ℕ} {γ : Fin m → ℂ}
    (hprod : hayesLPoly χ = ∏ i : Fin m, (1 - Polynomial.C (γ i) * Polynomial.X))
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ (n / d) =
      -∑ i : Fin m, γ i ^ n := by
  set A : ℂ⟦X⟧ := ∏ i : Fin m, (1 - PowerSeries.C (γ i) * PowerSeries.X)
  set B : ℂ⟦X⟧ := ∏ d ∈ Finset.Icc 1 n, ∏ P ∈ monicIrreduciblesFinset F d,
    (1 - PowerSeries.C (χ.evalPoly P) * PowerSeries.X ^ d)
  have hcoe : hayesLSeries χ = A := by
    rw [← coe_hayesLPoly_eq_hayesLSeries hM hχ, hprod, coe_prod_powerSeries]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [map_prod]; refine Finset.prod_eq_one fun d hd ↦ ?_; rw [map_prod]
    exact Finset.prod_eq_one fun _ _ ↦ constantCoeff_one_sub_C_mul_X_pow
      (by have := (Finset.mem_Icc.mp hd).1; omega) _
  have hAB0 : PowerSeries.constantCoeff (A * B) = 1 := by rw [map_mul, hA0, hB0, mul_one]
  have hAB_coeff : ∀ k ≤ n, PowerSeries.coeff k (A * B) = if k = 0 then 1 else 0 := fun k hk ↦ by
    rw [← hcoe]; exact coeff_hayesLSeries_mul_prod_one_sub_eq χ hk
  have hlogAB : PowerSeries.coeff (n - 1) (PowerSeries.logDeriv (A * B)) = 0 := by
    have hmul := congrArg (PowerSeries.coeff (n - 1)) (PowerSeries.logDeriv_mul (A * B) hAB0)
    rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel hn, hAB_coeff n (le_refl n),
      ite_eq_right (by omega), zero_mul, PowerSeries.coeff_mul] at hmul
    have hsingle : ∑ p ∈ Finset.antidiagonal (n - 1),
        PowerSeries.coeff p.1 (PowerSeries.logDeriv (A * B)) * PowerSeries.coeff p.2 (A * B) =
        PowerSeries.coeff (n - 1) (PowerSeries.logDeriv (A * B)) := by
      rw [Finset.sum_eq_single (n - 1, 0)]
      · rw [hAB_coeff 0 (Nat.zero_le n), ite_eq_left rfl, mul_one]
      · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
        rw [hAB_coeff p.2 (by omega),
          ite_eq_right fun h0 ↦ hne (Prod.ext (by omega) h0), mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero _)) hnot
    exact hsingle.symm.trans hmul
  have hlog_add : PowerSeries.logDeriv (A * B) =
      PowerSeries.logDeriv A + PowerSeries.logDeriv B := by
    rw [PowerSeries.logDeriv_def, PowerSeries.logOf_mul hA0 hB0, map_add,
      ← PowerSeries.logDeriv_def, ← PowerSeries.logDeriv_def]
  have hsplit : PowerSeries.coeff (n - 1) (PowerSeries.logDeriv A) +
      PowerSeries.coeff (n - 1) (PowerSeries.logDeriv B) = 0 := by
    rw [← map_add, ← hlog_add, hlogAB]
  have hcoeffA : PowerSeries.coeff (n - 1) (PowerSeries.logDeriv A) = -∑ i : Fin m, γ i ^ n := by
    dsimp only [A]; rw [logDeriv_prod _ _ (fun _ _ ↦ by simp), map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa using coeff_logDeriv_one_sub_C_mul_X_pow (le_refl 1) hn (γ i)
  have hcoeffB : PowerSeries.coeff (n - 1) (PowerSeries.logDeriv B) =
      -∑ d ∈ n.divisors, (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d,
        χ.evalPoly P ^ (n / d) := by
    dsimp only [B]
    rw [logDeriv_prod _ _ (fun d hd ↦ by
      rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ constantCoeff_one_sub_C_mul_X_pow
        (by have := (Finset.mem_Icc.mp hd).1; omega) _), map_sum]
    have hIcc : ∑ d ∈ Finset.Icc 1 n, PowerSeries.coeff (n - 1) (PowerSeries.logDeriv
        (∏ P ∈ monicIrreduciblesFinset F d, (1 - PowerSeries.C (χ.evalPoly P) *
          PowerSeries.X ^ d))) =
        ∑ d ∈ Finset.Icc 1 n, if d ∣ n then
          -((d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ (n / d)) else 0 := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [logDeriv_prod _ _ (fun _ _ ↦ constantCoeff_one_sub_C_mul_X_pow (by omega) _), map_sum]
      simp_rw [coeff_logDeriv_one_sub_C_mul_X_pow hd1 hn]
      split_ifs <;> [rw [← Finset.mul_sum, neg_mul]; exact Finset.sum_const_zero]
    have hdiv_eq : (Finset.Icc 1 n).filter (fun d ↦ d ∣ n) = n.divisors := by
      ext d; rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hdvd⟩ ↦ ⟨hdvd, by omega⟩,
        fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn, Nat.le_of_dvd hn hdvd⟩, hdvd⟩⟩
    rw [hIcc, ← Finset.sum_filter, hdiv_eq, Finset.sum_neg_distrib]
  rw [hcoeffA, hcoeffB] at hsplit
  linear_combination -hsplit

end EulerAndLogDeriv

/-! ### 3. Unconditional Base Cases and Sharpness Under Standard Lean Axioms -/

section BaseCasesAndSharpness

private theorem sum_monicPolysOfNatDegree_one {F : Type*} [Field F] [Fintype F]
    {R : Type*} [AddCommMonoid R] (g : F[X] → R) :
    ∑ f ∈ monicPolysOfNatDegree F 1, g f = ∑ a : F, g (X + C a) := by
  refine (Finset.sum_bij (fun a _ ↦ X + C a)
    (fun a _ ↦ (mem_monicPolysOfNatDegree 1).mpr ⟨monic_X_add_C a, natDegree_X_add_C a⟩)
    (fun a₁ _ a₂ _ h ↦ by simpa [coeff_X, coeff_C] using congrArg (fun p ↦ p.coeff 0) h)
    (fun f hf ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨hfm, hfd⟩ := (mem_monicPolysOfNatDegree 1).mp hf
  refine ⟨f.coeff 0, Finset.mem_univ _, ?_⟩
  nth_rw 2 [eq_X_add_C_of_natDegree_le_one hfd.le]
  rw [← hfd, ← leadingCoeff, hfm.leadingCoeff, C_1, one_mul]

/-- Explicit Hayes character modulo `(ℜ_1, X)` formed from an additive character `ψ : AddChar F ℂ`
on the first next-to-leading coefficient and a multiplicative character `θ : MulChar F ℂ` on the
constant term `f.eval 0`. -/
noncomputable def gaussHayesCharacter {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (θ : MulChar F ℂ) : HayesCharacter F ℂ 1 X :=
  let φ₀ : monics F →* ℂ :=
    { toFun := fun f ↦ ψ (nextToLeadingCoeff f.val 1) * θ (f.val.eval 0)
      map_one' := by
        change ψ (nextToLeadingCoeff (1 : F[X]) 1) * θ ((1 : F[X]).eval 0) = 1
        rw [nextToLeadingCoeff_of_natDegree_lt (by simp), AddChar.map_zero_eq_one, eval_one,
          MulChar.map_one, mul_one]
      map_mul' := fun f g ↦ by
        change ψ (nextToLeadingCoeff (f.val * g.val) 1) * θ ((f.val * g.val).eval 0) = _
        have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
        have hconv : nextToLeadingCoeff (f.val * g.val) 1 =
            nextToLeadingCoeff f.val 1 + nextToLeadingCoeff g.val 1 := by
          rw [nextToLeadingCoeff_mul_of_monic f.property g.property 1, hant, Finset.sum_pair
              (by decide)]
          simp [nextToLeadingCoeff_zero_right f.property, nextToLeadingCoeff_zero_right
              g.property, add_comm]
        rw [hconv, AddChar.map_add_eq_mul, eval_mul, map_mul, mul_mul_mul_comm] }
  have hcongr : ∀ f g : monics F, hayesCongr F 1 X f g → φ₀ f = φ₀ g := fun f g h ↦ by
    have hmk : hayesQuotMk 1 X f = hayesQuotMk 1 X g := by
      rw [hayesQuotMk_def]; exact (Con.eq (c := hayesCongr F 1 X)).mpr h
    obtain ⟨⟨q, hq⟩, hc⟩ := hayesRel_iff.mp (hayesQuotMk_eq_iff.mp hmk)
    have hev : f.val.eval 0 = g.val.eval 0 := by
      have hsub := congrArg (eval 0) hq
      rwa [eval_sub, eval_mul, eval_X, zero_mul, sub_eq_zero] at hsub
    dsimp [φ₀]; rw [hc 1 (le_refl 1) (le_refl 1), hev]
  { toMonoidHom := (hayesCongr F 1 X).lift φ₀ hcongr
    map_nonunit' := fun c hnu ↦ by
      obtain ⟨f, rfl⟩ := hayesQuotMk_surjective 1 X c
      have hnc : ¬ IsCoprime f.val X := mt (isUnit_hayesQuotMk_iff 1 X_ne_zero f).mpr hnu
      obtain ⟨q, hq⟩ : (X : F[X]) ∣ f.val := by
        by_contra hnd; exact hnc (irreducible_X.coprime_iff_not_dvd.mpr hnd).symm
      change ((hayesCongr F 1 X).lift φ₀ hcongr) (hayesQuotMk 1 X f) = 0
      rw [hayesQuotMk_def]
      change ψ (nextToLeadingCoeff f.val 1) * θ (f.val.eval 0) = 0
      rw [hq, eval_mul, eval_X, zero_mul, MulChar.map_zero, mul_zero] }

/-- Evaluation of `gaussHayesCharacter ψ θ` on a monic polynomial `f : F[X]`. -/
theorem gaussHayesCharacter_evalPoly_of_monic {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (θ : MulChar F ℂ) {f : F[X]} (hf : f.Monic) :
    (gaussHayesCharacter ψ θ).evalPoly f = ψ (nextToLeadingCoeff f 1) * θ (f.eval 0) := by
  rw [HayesCharacter.evalPoly_of_monic _ hf]
  change ((hayesCongr F 1 X).lift _ _) (hayesQuotMk 1 X ⟨f, hf⟩) = _
  rw [hayesQuotMk_def]; rfl

/-- Whenever `ψ ≠ 1`, `gaussHayesCharacter ψ θ` is nontrivial (`≠ 1`). -/
theorem gaussHayesCharacter_ne_one {F : Type*} [Field F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (θ : MulChar F ℂ) : gaussHayesCharacter ψ θ ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp hψ
  rw [one_apply] at ha; intro h1
  set f : F[X] := X ^ 2 + (C a * X + 1)
  have hlt : (C a * X + 1 : F[X]).degree < (X ^ 2 : F[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]; intro m hm
    rcases m with _ | _ | m <;> [omega; omega; simp [coeff_one]]
  have hfm : f.Monic := (monic_X_pow 2).add_of_left hlt
  have hdeg : f.natDegree = 2 := by
    rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]
  have hcop : IsCoprime f X := ⟨1, -(X + C a), by simp [f]; ring⟩
  have hval := congrArg (fun χ : HayesCharacter F ℂ 1 X ↦ χ.evalPoly f) h1
  have hc1 : f.coeff 1 = a := by simp [f, coeff_X_pow, coeff_one]
  rw [gaussHayesCharacter_evalPoly_of_monic ψ θ hfm,
    HayesCharacter.one_evalPoly_of_monic X_ne_zero hfm, ite_eq_left hcop,
    nextToLeadingCoeff_of_le_natDegree (by omega), hdeg, show 2 - 1 = 1 from rfl, hc1,
    show f.eval 0 = 1 by simp [f], MulChar.map_one, mul_one] at hval
  exact ha hval

/-- The polynomial $L$-function of `gaussHayesCharacter ψ θ` is `1 + C (gaussSum θ ψ) * X`. -/
theorem hayesLPoly_gaussHayesCharacter {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (θ : MulChar F ℂ) :
    hayesLPoly (gaussHayesCharacter ψ θ) = 1 + Polynomial.C (gaussSum θ ψ) * Polynomial.X := by
  rw [hayesLPoly_def, natDegree_X, show 1 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, monicPolysOfNatDegree_zero, Finset.sum_singleton,
    HayesCharacter.evalPoly_one, map_one, pow_zero, mul_one, pow_one,
    sum_monicPolysOfNatDegree_one]
  have hsum : ∑ a : F, (gaussHayesCharacter ψ θ).evalPoly (X + C a) = gaussSum θ ψ := by
    rw [gaussSum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc0 : (X + C a : F[X]).coeff 0 = a := by simp [coeff_X, coeff_C]
    rw [gaussHayesCharacter_evalPoly_of_monic ψ θ (monic_X_add_C a),
      nextToLeadingCoeff_of_le_natDegree (by rw [natDegree_X_add_C]), natDegree_X_add_C,
      Nat.sub_self, hc0, eval_add, eval_X, eval_C, zero_add, mul_comm]
  rw [hsum]

/-- **Unconditional base case witnessing `√|F|`**: for nontrivial `ψ : AddChar F ℂ` and nontrivial
`θ : MulChar F ℂ`, every root `z` of `hayesLPoly (gaussHayesCharacter ψ θ)` satisfies
`‖z⁻¹‖ = Real.sqrt (Nat.card F)` under standard Lean axioms. -/
theorem norm_inv_root_hayesLPoly_gaussHayesCharacter {F : Type*} [Field F] [Finite F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {θ : MulChar F ℂ} (hθ : θ ≠ 1) {z : ℂ}
    (hz : (hayesLPoly (gaussHayesCharacter ψ θ)).IsRoot z) :
    ‖z⁻¹‖ = Real.sqrt (Nat.card F) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [IsRoot.def, hayesLPoly_gaussHayesCharacter, eval_add, eval_one, eval_mul, eval_C,
    eval_X] at hz
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, add_zero] at hz; exact one_ne_zero hz
  have hzinv : z⁻¹ = -gaussSum θ ψ := by
    have hmul := congrArg (· * z⁻¹) hz
    rw [zero_mul, add_mul, one_mul, mul_assoc, mul_inv_cancel₀ hz0, mul_one] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hprod := gaussSum_mul_gaussSum_eq_card hθ (AddChar.IsPrimitive.of_ne_one hψ)
  rw [← star_gaussSum_eq] at hprod
  have hn := congrArg norm hprod
  rw [norm_mul, norm_star, ← sq, Complex.norm_natCast, ← Nat.card_eq_fintype_card] at hn
  rw [hzinv, norm_neg, ← Real.sqrt_sq (norm_nonneg _), hn]

private noncomputable def normModXSqAddOne (f : (ZMod 3)[X]) : ZMod 3 :=
  (f %ₘ (X ^ 2 + 1)).coeff 0 ^ 2 + (f %ₘ (X ^ 2 + 1)).coeff 1 ^ 2

private def zmodThreeQuadInt (x : ZMod 3) : ℤ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

private theorem zmodThreeQuadInt_mul :
    ∀ x y : ZMod 3, zmodThreeQuadInt (x * y) = zmodThreeQuadInt x * zmodThreeQuadInt y := by
  decide

private theorem monic_X_sq_add_one_zmod_three : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
  change (X ^ 2 + C (1 : ZMod 3)).Monic; exact monic_X_pow_add_C 1 (by decide)

private theorem natDegree_X_sq_add_one_zmod_three : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
  change (X ^ 2 + C (1 : ZMod 3)).natDegree = 2; exact natDegree_X_pow_add_C

private theorem eq_C_add_C_mul_X_of_mod_X_sq_add_one (f : (ZMod 3)[X]) :
    f %ₘ (X ^ 2 + 1) = C ((f %ₘ (X ^ 2 + 1)).coeff 0) + C ((f %ₘ (X ^ 2 + 1)).coeff 1) * X := by
  set r := f %ₘ (X ^ 2 + 1)
  have hlt : r.degree < ((2 : ℕ) : WithBot ℕ) := by
    have h := degree_modByMonic_lt f monic_X_sq_add_one_zmod_three
    rwa [degree_eq_natDegree monic_X_sq_add_one_zmod_three.ne_zero,
      natDegree_X_sq_add_one_zmod_three] at h
  ext k; rcases k with _ | _ | k
  · simp [coeff_C, coeff_X]
  · simp [coeff_C]
  · have hk : r.coeff (k + 2) = 0 := coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hlt (by exact_mod_cast (show 2 ≤ k + 2 by omega)))
    simp [hk]

private theorem normModXSqAddOne_mul (f g : (ZMod 3)[X]) :
    normModXSqAddOne (f * g) = normModXSqAddOne f * normModXSqAddOne g := by
  have hM := monic_X_sq_add_one_zmod_three
  set rf := f %ₘ (X ^ 2 + 1); set rg := g %ₘ (X ^ 2 + 1)
  set a₁ := rf.coeff 0; set b₁ := rf.coeff 1; set a₂ := rg.coeff 0; set b₂ := rg.coeff 1
  set rem : (ZMod 3)[X] := C (a₁ * a₂ - b₁ * b₂) + C (a₁ * b₂ + b₁ * a₂) * X
  have hrem_deg : rem.degree < (X ^ 2 + 1 : (ZMod 3)[X]).degree := by
    rw [degree_eq_natDegree hM.ne_zero, natDegree_X_sq_add_one_zmod_three,
      degree_lt_iff_coeff_zero]
    intro m hm; rcases m with _ | _ | m <;> [omega; omega; simp [rem]]
  have hprod_eq : rem + (X ^ 2 + 1) *
      (C (b₁ * b₂) + rf * (g /ₘ (X ^ 2 + 1)) + (f /ₘ (X ^ 2 + 1)) * g) = f * g := by
    calc rem + (X ^ 2 + 1) * (C (b₁ * b₂) + rf * (g /ₘ (X ^ 2 + 1)) + (f /ₘ (X ^ 2 + 1)) * g)
        = (C a₁ + C b₁ * X) * (C a₂ + C b₂ * X) +
            (X ^ 2 + 1) * (rf * (g /ₘ (X ^ 2 + 1)) + (f /ₘ (X ^ 2 + 1)) * g) := by
          simp only [rem, C_sub, C_add, C_mul]; ring
      _ = rf * (rg + (X ^ 2 + 1) * (g /ₘ (X ^ 2 + 1))) +
            (X ^ 2 + 1) * ((f /ₘ (X ^ 2 + 1)) * g) := by
          rw [← eq_C_add_C_mul_X_of_mod_X_sq_add_one f,
            ← eq_C_add_C_mul_X_of_mod_X_sq_add_one g]; ring
      _ = (rf + (X ^ 2 + 1) * (f /ₘ (X ^ 2 + 1))) * g := by rw [modByMonic_add_div]; ring
      _ = f * g := by rw [modByMonic_add_div]
  have hmod : (f * g) %ₘ (X ^ 2 + 1) = rem :=
    (div_modByMonic_unique _ rem hM ⟨hprod_eq, hrem_deg⟩).2
  dsimp [normModXSqAddOne]; rw [hmod]
  rw [show rem.coeff 0 = a₁ * a₂ - b₁ * b₂ by simp [rem, coeff_C, coeff_X],
    show rem.coeff 1 = a₁ * b₂ + b₁ * a₂ by simp [rem, coeff_C]]; ring

/-- Quadratic Dirichlet Hayes character modulo `(ℜ_0, X ^ 2 + 1)` over `ZMod 3`, induced by the
quadratic norm character on `(ZMod 3)[X] ⧸ (X ^ 2 + 1)`. -/
noncomputable def quadHayesCharacterZModThree : HayesCharacter (ZMod 3) ℂ 0 (X ^ 2 + 1) :=
  let φ₀ : monics (ZMod 3) →* ℂ :=
    { toFun := fun f ↦ (zmodThreeQuadInt (normModXSqAddOne f.val) : ℂ)
      map_one' := by
        have h1 : (1 : (ZMod 3)[X]) %ₘ (X ^ 2 + 1) = 1 :=
          (modByMonic_eq_self_iff monic_X_sq_add_one_zmod_three).mpr (by
            rw [degree_one, degree_eq_natDegree monic_X_sq_add_one_zmod_three.ne_zero,
              natDegree_X_sq_add_one_zmod_three]; decide)
        change (zmodThreeQuadInt (normModXSqAddOne 1) : ℂ) = 1
        dsimp only [normModXSqAddOne]
        rw [h1, show (1 : (ZMod 3)[X]).coeff 0 = 1 by rw [coeff_one]; decide,
          show (1 : (ZMod 3)[X]).coeff 1 = 0 by rw [coeff_one]; decide]
        exact_mod_cast (by decide : zmodThreeQuadInt (1 ^ 2 + 0 ^ 2) = 1)
      map_mul' := fun f g ↦ by
        change (zmodThreeQuadInt (normModXSqAddOne (f.val * g.val)) : ℂ) = _
        simp only [normModXSqAddOne_mul, zmodThreeQuadInt_mul, Int.cast_mul] }
  have hcongr : ∀ f g : monics (ZMod 3), hayesCongr (ZMod 3) 0 (X ^ 2 + 1) f g → φ₀ f = φ₀ g :=
    fun f g h ↦ by
      have hmk : hayesQuotMk 0 (X ^ 2 + 1) f = hayesQuotMk 0 (X ^ 2 + 1) g := by
        rw [hayesQuotMk_def]; exact (Con.eq (c := hayesCongr (ZMod 3) 0 (X ^ 2 + 1))).mpr h
      have h0 := (modByMonic_eq_zero_iff_dvd monic_X_sq_add_one_zmod_three).mpr
        (hayesRel_iff.mp (hayesQuotMk_eq_iff.mp hmk)).1
      have hmod : f.val %ₘ (X ^ 2 + 1) = g.val %ₘ (X ^ 2 + 1) :=
        sub_eq_zero.mp ((sub_modByMonic f.val g.val (X ^ 2 + 1)).symm.trans h0)
      change (zmodThreeQuadInt (normModXSqAddOne f.val) : ℂ) =
        (zmodThreeQuadInt (normModXSqAddOne g.val) : ℂ)
      dsimp only [normModXSqAddOne]; rw [hmod]
  { toMonoidHom := (hayesCongr (ZMod 3) 0 (X ^ 2 + 1)).lift φ₀ hcongr
    map_nonunit' := fun c hnu ↦ by
      obtain ⟨f, rfl⟩ := hayesQuotMk_surjective 0 (X ^ 2 + 1) c
      have hnc : ¬ IsCoprime f.val (X ^ 2 + 1) :=
        mt (isUnit_hayesQuotMk_iff 0 monic_X_sq_add_one_zmod_three.ne_zero f).mpr hnu
      have hnorm0 : normModXSqAddOne f.val = 0 := by
        by_contra hne
        set r := f.val %ₘ (X ^ 2 + 1); set a := r.coeff 0; set b := r.coeff 1
        have hd : a ^ 2 + b ^ 2 ≠ 0 := hne
        have hr_eq : r = C a + C b * X := eq_C_add_C_mul_X_of_mod_X_sq_add_one f.val
        have hsub_r : f.val - (X ^ 2 + 1) * (f.val /ₘ (X ^ 2 + 1)) = r :=
          (eq_sub_of_add_eq (modByMonic_add_div f.val (X ^ 2 + 1))).symm
        refine hnc ⟨C (a ^ 2 + b ^ 2)⁻¹ * (C a - C b * X),
          C (a ^ 2 + b ^ 2)⁻¹ * (C (b ^ 2) - (C a - C b * X) * (f.val /ₘ (X ^ 2 + 1))), ?_⟩
        have hid : (C a - C b * X) * r + C (b ^ 2) * (X ^ 2 + 1) = C (a ^ 2 + b ^ 2) := by
          rw [hr_eq, C_add, C_pow, C_pow]; ring
        calc C (a ^ 2 + b ^ 2)⁻¹ * (C a - C b * X) * f.val +
              C (a ^ 2 + b ^ 2)⁻¹ * (C (b ^ 2) - (C a - C b * X) * (f.val /ₘ (X ^ 2 + 1))) *
                (X ^ 2 + 1)
            = C (a ^ 2 + b ^ 2)⁻¹ * ((C a - C b * X) *
                (f.val - (X ^ 2 + 1) * (f.val /ₘ (X ^ 2 + 1))) + C (b ^ 2) * (X ^ 2 + 1)) := by ring
          _ = C (a ^ 2 + b ^ 2)⁻¹ * C (a ^ 2 + b ^ 2) := by rw [hsub_r, hid]
          _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hd, C_1]
      change ((hayesCongr (ZMod 3) 0 (X ^ 2 + 1)).lift φ₀ hcongr)
        (hayesQuotMk 0 (X ^ 2 + 1) f) = 0
      rw [hayesQuotMk_def]
      change (zmodThreeQuadInt (normModXSqAddOne f.val) : ℂ) = 0
      rw [hnorm0]; dsimp [zmodThreeQuadInt]; norm_num }

private theorem quadHayesCharacterZModThree_evalPoly_linear (a : ZMod 3) :
    quadHayesCharacterZModThree.evalPoly (X + C a) = (zmodThreeQuadInt (a ^ 2 + 1) : ℂ) := by
  have hm := monic_X_add_C a
  rw [quadHayesCharacterZModThree, HayesCharacter.evalPoly_of_monic _ hm]
  change ((hayesCongr (ZMod 3) 0 (X ^ 2 + 1)).lift _ _)
    (hayesQuotMk 0 (X ^ 2 + 1) ⟨X + C a, hm⟩) = _
  rw [hayesQuotMk_def]
  change (zmodThreeQuadInt (normModXSqAddOne (X + C a)) : ℂ) = _
  have hmod : (X + C a) %ₘ (X ^ 2 + 1) = X + C a :=
    (modByMonic_eq_self_iff monic_X_sq_add_one_zmod_three).mpr (by
      rw [degree_eq_natDegree hm.ne_zero, natDegree_X_add_C,
        degree_eq_natDegree monic_X_sq_add_one_zmod_three.ne_zero,
        natDegree_X_sq_add_one_zmod_three]; decide)
  have hc0 : (X + C a : (ZMod 3)[X]).coeff 0 = a := by simp [coeff_X, coeff_C]
  have hc1 : (X + C a : (ZMod 3)[X]).coeff 1 = 1 := by simp [coeff_X]
  dsimp [normModXSqAddOne]; rw [hmod, hc0, hc1, one_pow]

/-- The quadratic character `quadHayesCharacterZModThree` is nontrivial (`≠ 1`). -/
theorem quadHayesCharacterZModThree_ne_one : quadHayesCharacterZModThree ≠ 1 := by
  classical
  intro h1
  have hval :=
    congrArg (fun χ : HayesCharacter (ZMod 3) ℂ 0 (X ^ 2 + 1) ↦ χ.evalPoly (X + C 1)) h1
  have hcop : IsCoprime (X + C (1 : ZMod 3)) (X ^ 2 + 1) :=
    ⟨X - 1, -1, by
      rw [C_1]
      calc (X - 1) * (X + 1) + -1 * (X ^ 2 + 1 : (ZMod 3)[X])
          = C (-2 : ZMod 3) := by rw [map_neg, C_ofNat]; ring
        _ = 1 := by rw [show (-2 : ZMod 3) = 1 by decide, C_1]⟩
  rw [quadHayesCharacterZModThree_evalPoly_linear 1,
    HayesCharacter.one_evalPoly_of_monic monic_X_sq_add_one_zmod_three.ne_zero (monic_X_add_C 1),
    ite_eq_left hcop, show (zmodThreeQuadInt ((1 : ZMod 3) ^ 2 + 1) : ℂ) = -1 from
      by exact_mod_cast (by decide : zmodThreeQuadInt ((1 : ZMod 3) ^ 2 + 1) = -1)] at hval
  norm_num at hval

/-- Over `ZMod 3`, `hayesLPoly quadHayesCharacterZModThree = 1 - X`. -/
theorem hayesLPoly_quadHayesCharacterZModThree :
    hayesLPoly quadHayesCharacterZModThree = 1 - Polynomial.X := by
  rw [hayesLPoly_def, natDegree_X_sq_add_one_zmod_three, zero_add, Finset.sum_range_succ,
    Finset.sum_range_one, monicPolysOfNatDegree_zero, Finset.sum_singleton,
    HayesCharacter.evalPoly_one, map_one, pow_zero, mul_one, pow_one,
    sum_monicPolysOfNatDegree_one]
  have hsum : ∑ a : ZMod 3, quadHayesCharacterZModThree.evalPoly (X + C a) = -1 := by
    simp_rw [quadHayesCharacterZModThree_evalPoly_linear]; rw [← Int.cast_sum]
    exact_mod_cast (by decide : (∑ a : ZMod 3, zmodThreeQuadInt (a ^ 2 + 1) : ℤ) = -1)
  rw [hsum, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

/-- **Unconditional base case witnessing the unit-circle root `‖z⁻¹‖ = 1 ≠ √|F|`**: `z = 1` is a
root of `hayesLPoly quadHayesCharacterZModThree` with `‖(1 : ℂ)⁻¹‖ = 1` and
`(1 : ℝ) ≠ Real.sqrt (Nat.card (ZMod 3))`, showing unconditionally that the `‖z⁻¹‖ = 1` branch
cannot be omitted from `{1, √|F|}`. -/
theorem isRoot_one_hayesLPoly_quadHayesCharacterZModThree :
    (hayesLPoly quadHayesCharacterZModThree).IsRoot 1 ∧
      ‖(1 : ℂ)⁻¹‖ = 1 ∧ (1 : ℝ) ≠ Real.sqrt (Nat.card (ZMod 3)) := by
  refine ⟨?_, by simp, ?_⟩
  · rw [IsRoot.def, hayesLPoly_quadHayesCharacterZModThree, eval_sub, eval_one, eval_X, sub_self]
  · rw [Nat.card_zmod]; intro h
    have hsq := congrArg (· ^ 2) h
    rw [one_pow, Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-- **Sharpness of `χ ≠ 1`**: for the trivial character `1 : HayesCharacter F ℂ ℓ 1`, the inverse
root `(Nat.card F : ℂ)` of the denominator `1 - C (Nat.card F) * X` of `hayesLSeries 1` has norm
strictly larger than both `1` and `Real.sqrt (Nat.card F)`. -/
theorem norm_card_ne_one_and_ne_sqrt_card (F : Type*) [Field F] [Finite F] :
    (1 - Polynomial.C (Nat.card F : ℂ) * Polynomial.X).IsRoot ((Nat.card F : ℂ)⁻¹) ∧
      ‖(Nat.card F : ℂ)‖ ≠ 1 ∧ ‖(Nat.card F : ℂ)‖ ≠ Real.sqrt (Nat.card F) := by
  have hcard : 2 ≤ Nat.card F := Finite.one_lt_card
  have hcard_real : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hcard
  have hne0 : (Nat.card F : ℂ) ≠ 0 := by exact_mod_cast (by omega : Nat.card F ≠ 0)
  refine ⟨by rw [IsRoot.def, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    mul_inv_cancel₀ hne0, sub_self], by rw [Complex.norm_natCast]; linarith, ?_⟩
  rw [Complex.norm_natCast]; intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith

end BaseCasesAndSharpness

/-! ### 4. The Weil–Rhin Riemann Hypothesis and Prime-Power Consequences -/

section WeilRhinRH

open TauCeti TauCeti.FunctionField PaperLib.Polynomial

private theorem exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one :
    ∀ {m : ℕ} {P : ℂ[X]}, P.natDegree = m → P.eval 0 = 1 →
      ∃ γ : Fin m → ℂ,
        P = (∏ i, (1 - Polynomial.C (γ i) * Polynomial.X)) ∧ ∀ i, P.IsRoot (γ i)⁻¹
  | 0, P, hdeg, hP0 => by
    have hP1 : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero hdeg, coeff_zero_eq_eval_zero, hP0, C_1]
    exact ⟨Fin.elim0, by rw [hP1, Fin.prod_univ_zero], fun i ↦ Fin.elim0 i⟩
  | m + 1, P, hdeg, hP0 => by
    have hPne0 : P ≠ 0 := fun h ↦ by rw [h, eval_zero] at hP0; exact zero_ne_one hP0
    have hpos : 0 < P.degree := by
      rw [degree_eq_natDegree hPne0, hdeg]; exact Nat.cast_pos.mpr (Nat.succ_pos m)
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hpos
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [IsRoot.def, h0, hP0] at hz₀; exact one_ne_zero hz₀
    obtain ⟨Q₀, hPQ₀⟩ := dvd_iff_isRoot.mpr hz₀
    set Q : ℂ[X] := -C z₀ * Q₀
    have hlin : X - C z₀ = (1 - C z₀⁻¹ * X) * (-C z₀) := by
      rw [sub_mul, one_mul, mul_neg, mul_comm (C z₀⁻¹ * X), ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hz₀_ne, C_1, one_mul]; ring
    have hPQ : P = (1 - C z₀⁻¹ * X) * Q := by rw [hPQ₀, hlin, mul_assoc]
    have hQ0 : Q.eval 0 = 1 := by
      have hev := congrArg (eval 0) hPQ
      rwa [hP0, eval_mul, eval_sub, eval_one, eval_mul, eval_X, mul_zero, sub_zero, one_mul,
        eq_comm] at hev
    have hQne0 : Q ≠ 0 := fun h ↦ by rw [h, eval_zero] at hQ0; exact zero_ne_one hQ0
    have hlin_deg : (1 - C z₀⁻¹ * X : ℂ[X]).natDegree = 1 := by
      refine natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) (by simp [coeff_one, hz₀_ne])
      simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
      split_ifs <;> first | omega | ring
    have hlin_ne0 : (1 - C z₀⁻¹ * X : ℂ[X]) ≠ 0 := fun h ↦ by
      rw [h, natDegree_zero] at hlin_deg; exact zero_ne_one hlin_deg
    have hQdeg : Q.natDegree = m := by
      have hd := congrArg natDegree hPQ
      rw [hdeg, natDegree_mul hlin_ne0 hQne0, hlin_deg] at hd; omega
    obtain ⟨γ', hQprod, hγ'⟩ := exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one hQdeg hQ0
    refine ⟨Fin.cons z₀⁻¹ γ', ?_, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
    · rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [← hQprod, ← hPQ]
    · rwa [Fin.cons_zero, inv_inv]
    · rw [Fin.cons_succ, IsRoot.def, hPQ, eval_mul, (hγ' j).eq_zero, mul_zero]

private noncomputable def heckeValAtPoly {F : Type*} [Field F] [Finite F]
    (ξ : FunctionFieldIdeleGroup F (RatFunc F) →* Circle) (P : F[X]) : ℂ := by
  classical
  exact if hP : Irreducible P then
    heckePlaceValue (IsFunctionField.ratFunc F) ξ (Place.adicOfIrreducible hP)
  else 0

private lemma heckeValAtPoly_of_irreducible {F : Type*} [Field F] [Finite F]
    (ξ : FunctionFieldIdeleGroup F (RatFunc F) →* Circle) {P : F[X]} (hP : Irreducible P) :
    heckeValAtPoly ξ P =
      heckePlaceValue (IsFunctionField.ratFunc F) ξ (Place.adicOfIrreducible hP) := by
  classical rw [heckeValAtPoly]; split_ifs; rfl

private lemma eq_of_logDeriv_eq {f g : ℂ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1)
    (h : PowerSeries.logDeriv f = PowerSeries.logDeriv g) : f = g := by
  refine (PowerSeries.logOf_inj hf hg).mp ?_
  ext n; rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_logOf hf, PowerSeries.constantCoeff_logOf hg]
  · have hc := congrArg (PowerSeries.coeff m) h
    rw [PowerSeries.coeff_logDeriv, PowerSeries.coeff_logDeriv] at hc
    exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero m) hc

private lemma coe_multiset_prod_one_sub (T : Multiset ℂ) :
    (((T.map fun α ↦ 1 - C α * X).prod : Polynomial ℂ) : ℂ⟦X⟧) =
      (T.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, coe_mul, ih]
    congr 1; simp [coe_sub, coe_mul, coe_C, coe_X]

private lemma constantCoeff_multiset_prod_one_sub (T : Multiset ℂ) :
    PowerSeries.constantCoeff (T.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod = 1 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma coeff_logDeriv_multiset_prod_one_sub (T : Multiset ℂ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.logDeriv
        (T.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod) =
      -(T.map (· ^ (m + 1))).sum := by
  induction T using Multiset.induction_on with
  | empty => simp [PowerSeries.logDeriv_def]
  | cons a t ih =>
    have hlog : PowerSeries.logDeriv ((1 - PowerSeries.C a * PowerSeries.X) *
        (t.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod) =
        PowerSeries.logDeriv (1 - PowerSeries.C a * PowerSeries.X) +
          PowerSeries.logDeriv (t.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
      rw [PowerSeries.logDeriv_def, PowerSeries.logOf_mul (by simp)
        (constantCoeff_multiset_prod_one_sub t), map_add, ← PowerSeries.logDeriv_def,
        ← PowerSeries.logDeriv_def]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, hlog, map_add, ih]
    have h1 := coeff_logDeriv_one_sub_C_mul_X_pow (le_refl 1) (n := m + 1) (Nat.succ_pos m) a
    simp only [Nat.add_sub_cancel, one_dvd, ↓reduceIte, Nat.cast_one, neg_mul, one_mul,
      Nat.div_one] at h1
    rw [pow_one] at h1; rw [h1]; ring

private lemma heckeWeightedPlaceSum_sub_hayesWeightedPrimeSum {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) {k : ℕ} (hk : 1 ≤ k)
    [DecidablePred (Irreducible : F[X] → Prop)] :
    let hK := IsFunctionField.ratFunc F
    let ξ := idelicHeckeCharOfHayes hM χ
    heckeWeightedPlaceSum hK ξ k -
        (∑ d ∈ k.divisors, (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ (k / d)) =
      heckePlaceValue hK ξ (Place.infty F) ^ k +
        ∑ P ∈ (monicDivisors M).filter Irreducible,
          if P.natDegree ∣ k then
            (P.natDegree : ℂ) * heckeValAtPoly ξ P ^ (k / P.natDegree)
          else 0 := by
  classical
  intro hK ξ
  let S_M := (monicDivisors M).filter Irreducible
  have hmem_SM : ∀ {P : F[X]}, P ∈ S_M ↔ P.Monic ∧ Irreducible P ∧ P ∣ M := fun {P} ↦ by
    simp only [S_M, Finset.mem_filter, mem_monicDivisors_of_ne_zero hM]
    exact ⟨fun ⟨⟨hm, hdvd⟩, hi⟩ ↦ ⟨hm, hi, hdvd⟩, fun ⟨hm, hi, hdvd⟩ ↦ ⟨⟨hm, hdvd⟩, hi⟩⟩
  have hdvd_eq (d : ℕ) :
      ∑ v ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ v ^ (k / d) =
        (if d = 1 then heckePlaceValue hK ξ (Place.infty F) ^ k else 0) +
          ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) := by
    have hbij : ∑ v ∈ (placesOfDegreeFinset hK d).erase (Place.infty F),
        heckePlaceValue hK ξ v ^ (k / d) =
        ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) := by
      refine (Finset.sum_bij (fun P hP ↦ Place.adicOfIrreducible
          (mem_monicIrreduciblesFinset.mp hP).2.1) ?_ ?_ ?_ ?_).symm
      · intro P hP; obtain ⟨_, hPi, hPd⟩ := mem_monicIrreduciblesFinset.mp hP
        exact Finset.mem_erase.mpr
          ⟨by rw [Place.adicOfIrreducible_def]; exact Place.ofPrime_ne_infty F _,
            (mem_placesOfDegreeFinset_iff hK).mpr (by rw [Place.degree_adicOfIrreducible, hPd])⟩
      · intro P₁ hP₁ P₂ hP₂ heq
        obtain ⟨hPm₁, hPi₁, _⟩ := mem_monicIrreduciblesFinset.mp hP₁
        obtain ⟨hPm₂, hPi₂, _⟩ := mem_monicIrreduciblesFinset.mp hP₂
        exact eq_of_monic_of_associated hPm₁ hPm₂
          ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hPi₁ hPi₂).mp heq)
      · intro v hv; obtain ⟨hv_ne, hv_d⟩ := Finset.mem_erase.mp hv
        cases hq : (Place.ratFuncEquivMonicIrreducible F).symm v with
        | none =>
          exact absurd (by simpa using congrArg (Place.ratFuncEquivMonicIrreducible F) hq) hv_ne
        | some q =>
          have hqv : Place.adicOfIrreducible q.property.2 = v := by
            rw [← Place.ratFuncEquivMonicIrreducible_some F q, ← hq, Equiv.apply_symm_apply]
          refine ⟨q.val, mem_monicIrreduciblesFinset.mpr ⟨q.property.1, q.property.2, ?_⟩, hqv⟩
          rw [← Place.degree_adicOfIrreducible q.property.2, hqv,
            (mem_placesOfDegreeFinset_iff hK).mp hv_d]
      · intro P hP
        rw [heckeValAtPoly_of_irreducible ξ (mem_monicIrreduciblesFinset.mp hP).2.1]
    rw [← hbij]; by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl, Nat.div_one,
        ← Finset.add_sum_erase _ _ ((mem_placesOfDegreeFinset_iff hK).mpr (Place.degree_infty F))]
    · rw [ite_eq_right hd1, zero_add, Finset.erase_eq_self.mpr fun hm ↦ by
        have hdeg := (mem_placesOfDegreeFinset_iff hK).mp hm
        rw [Place.degree_infty] at hdeg; exact hd1 hdeg.symm]
  have hsum_deg :
      (∑ d ∈ k.divisors, (d : ℂ) *
          ∑ v ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ v ^ (k / d)) =
        (∑ d ∈ k.divisors, (d : ℂ) *
          (if d = 1 then heckePlaceValue hK ξ (Place.infty F) ^ k else 0)) +
          ∑ d ∈ k.divisors, (d : ℂ) *
            ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [hdvd_eq d, mul_add]
  rw [heckeWeightedPlaceSum_def, hsum_deg]
  have hinf_sum : (∑ d ∈ k.divisors, (d : ℂ) *
      if d = 1 then heckePlaceValue hK ξ (Place.infty F) ^ k else 0) =
      heckePlaceValue hK ξ (Place.infty F) ^ k := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd1; simp [hd1]
    · intro h1; exact absurd (Nat.one_mem_divisors.mpr (by omega : k ≠ 0)) h1
  rw [hinf_sum, add_sub_assoc]; congr 1; rw [← Finset.sum_sub_distrib]
  have hdiff_d (d : ℕ) (hd : d ∈ k.divisors) :
      (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) -
        (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ (k / d) =
      ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∈ S_M),
        (d : ℂ) * heckeValAtPoly ξ P ^ (k / d) := by
    have hd_pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk
    have hkd_ne : k / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hk (Nat.mem_divisors.mp hd).1) hd_pos).ne'
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (monicIrreduciblesFinset F d) (· ∈ S_M)]
    have h1 : ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∈ S_M),
        (d : ℂ) * (heckeValAtPoly ξ P ^ (k / d) - χ.evalPoly P ^ (k / d)) =
        ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∈ S_M),
          (d : ℂ) * heckeValAtPoly ξ P ^ (k / d) := Finset.sum_congr rfl fun P hP ↦ by
      obtain ⟨_, hPi, hPM⟩ := hmem_SM.mp (Finset.mem_filter.mp hP).2
      have h0 : χ.evalPoly P = 0 := HayesCharacter.evalPoly_of_not_isCoprime χ hM fun hcop ↦
        hPi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hPM)
      simp [h0, zero_pow hkd_ne]
    have h2 : ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∉ S_M),
        (d : ℂ) * (heckeValAtPoly ξ P ^ (k / d) - χ.evalPoly P ^ (k / d)) = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by
        obtain ⟨hPm, hPi, _⟩ := mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hP).1
        have hndvd : ¬ P ∣ M := fun hPM ↦
          (Finset.mem_filter.mp hP).2 (hmem_SM.mpr ⟨hPm, hPi, hPM⟩)
        rw [heckeValAtPoly_of_irreducible ξ hPi,
          heckePlaceValue_adicOfIrreducible_idelicHeckeCharOfHayes hM χ hPm hPi hndvd,
          sub_self, mul_zero]
    rw [h1, h2, add_zero]
  rw [Finset.sum_congr rfl fun d hd ↦ hdiff_d d hd]
  conv_lhs => rw [Finset.sum_sigma']
  rw [← Finset.sum_filter (p := fun P : F[X] ↦ P.natDegree ∣ k)]
  refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨d, P⟩ hx
    have hmem := (Finset.mem_sigma.mp hx).2
    have hPd := (mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hmem).1).2.2
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hmem).2, hPd ▸ (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).1).1⟩
  · rintro ⟨d₁, P₁⟩ hx₁ ⟨d₂, P₂⟩ hx₂ (rfl : P₁ = P₂)
    have h1 := (mem_monicIrreduciblesFinset.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).2.2
    have h2 := (mem_monicIrreduciblesFinset.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).2.2
    have hd_eq : d₁ = d₂ := h1.symm.trans h2
    subst hd_eq; rfl
  · intro P hP
    obtain ⟨hPS, hPd⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPm, hPi, _⟩ := hmem_SM.mp hPS
    exact ⟨⟨P.natDegree, P⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hPd, by omega⟩,
      Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩, hPS⟩⟩, rfl⟩
  · rintro ⟨d, P⟩ hx
    have hmem := (Finset.mem_sigma.mp hx).2
    have hPd : P.natDegree = d :=
      (mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hmem).1).2.2
    dsimp only; rw [hPd]

private lemma eval_reverse_eq_pow_mul_eval_inv (P : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le P.reverse_natDegree_le),
    Polynomial.eval_eq_sum_range, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun i ↦ z ^ P.natDegree * (P.coeff i * (z⁻¹) ^ i))
      (P.natDegree + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le hi',
    show P.natDegree + 1 - 1 - i = P.natDegree - i by omega, inv_pow]
  have hpow : z ^ P.natDegree = z ^ i * z ^ (P.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  rw [hpow]; field_simp [hz]

private theorem hayesLPoly_eq_heckeCompleteLPoly_mul_aux {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1)
    [DecidablePred (Irreducible : F[X] → Prop)] :
    let hK := IsFunctionField.ratFunc F
    let ξ := idelicHeckeCharOfHayes hM χ
    hayesLPoly χ =
      heckeCompleteLPoly hK ξ *
        (1 - C (heckePlaceValue hK ξ (Place.infty F)) * X) *
        ∏ P ∈ (monicDivisors M).filter Irreducible,
          (1 - C (heckeValAtPoly ξ P) * X ^ P.natDegree) := by
  classical
  intro hK ξ
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfHayes hM χ
  have hnot := not_isNormTwist_idelicHeckeCharOfHayes hM hχ
  set S_M := (monicDivisors M).filter Irreducible
  set E_fin : Polynomial ℂ := ∏ P ∈ S_M, (1 - C (heckeValAtPoly ξ P) * X ^ P.natDegree)
  set E_inf : Polynomial ℂ := 1 - C (heckePlaceValue hK ξ (Place.infty F)) * X
  set L_hay : ℂ⟦X⟧ := (hayesLPoly χ : ℂ⟦X⟧)
  set L_hec : ℂ⟦X⟧ := (heckeCompleteLPoly hK ξ : ℂ⟦X⟧)
  set E_inf_s : ℂ⟦X⟧ := (E_inf : ℂ⟦X⟧)
  set E_fin_s : ℂ⟦X⟧ := (E_fin : ℂ⟦X⟧)
  have hLhay0 : PowerSeries.constantCoeff L_hay = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coe, coeff_zero_eq_eval_zero,
      eval_zero_hayesLPoly hM hχ]
  have hLhec_prod : L_hec =
      ((heckeCompleteLRecipPoly hK ξ).roots.map fun α ↦
        1 - PowerSeries.C α * PowerSeries.X).prod := by
    dsimp only [L_hec]
    rw [heckeCompleteLPoly_eq_prod_roots hK isIntegrallyClosedIn_ratFunc hξ hnot,
      coe_multiset_prod_one_sub]
  have hLhec0 : PowerSeries.constantCoeff L_hec = 1 := by
    rw [hLhec_prod]; exact constantCoeff_multiset_prod_one_sub _
  have hEinf_eq : E_inf_s = 1 - PowerSeries.C (heckePlaceValue hK ξ (Place.infty F)) *
      PowerSeries.X := by simp [E_inf_s, E_inf, coe_sub, coe_mul, coe_C, coe_X]
  have hEinf0 : PowerSeries.constantCoeff E_inf_s = 1 := by rw [hEinf_eq]; simp
  have hEfin_eq : E_fin_s =
      ∏ P ∈ S_M, (1 - PowerSeries.C (heckeValAtPoly ξ P) * PowerSeries.X ^ P.natDegree) := by
    dsimp only [E_fin_s, E_fin]; rw [coe_prod_powerSeries]
    exact Finset.prod_congr rfl fun P _ ↦ by simp [coe_sub, coe_mul, coe_C, coe_X, coe_pow]
  have hEfin0 : PowerSeries.constantCoeff E_fin_s = 1 := by
    rw [hEfin_eq, map_prod]
    exact Finset.prod_eq_one fun P hP ↦ constantCoeff_one_sub_C_mul_X_pow
      (Finset.mem_filter.mp hP).2.natDegree_pos.ne' _
  have hR0 : PowerSeries.constantCoeff (L_hec * E_inf_s * E_fin_s) = 1 := by
    rw [map_mul, map_mul, hLhec0, hEinf0, hEfin0, mul_one, mul_one]
  have hlog : PowerSeries.logDeriv L_hay = PowerSeries.logDeriv (L_hec * E_inf_s * E_fin_s) := by
    ext m
    obtain ⟨γ, hprod, _⟩ :=
      exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one rfl (eval_zero_hayesLPoly hM hχ)
    have hLhay_eq : L_hay = ∏ i : Fin (hayesLPoly χ).natDegree,
        (1 - PowerSeries.C (γ i) * PowerSeries.X) := by
      dsimp only [L_hay]; conv_lhs => rw [hprod]
      rw [coe_prod_powerSeries]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [coe_sub, coe_mul, coe_C, coe_X]
    have hLHS : PowerSeries.coeff m (PowerSeries.logDeriv L_hay) =
        ∑ d ∈ (m + 1).divisors, (d : ℂ) *
          ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ ((m + 1) / d) := by
      rw [hLhay_eq, logDeriv_prod _ _ (fun _ _ ↦ by simp), map_sum,
        sum_divisors_mul_sum_irreducibles_pow_eq_neg_sum_pow hM hχ hprod (Nat.succ_pos m),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa using coeff_logDeriv_one_sub_C_mul_X_pow (le_refl 1) (Nat.succ_pos m) (γ i)
    have hlog_R : PowerSeries.logDeriv (L_hec * E_inf_s * E_fin_s) =
        PowerSeries.logDeriv L_hec + PowerSeries.logDeriv E_inf_s +
          PowerSeries.logDeriv E_fin_s := by
      rw [PowerSeries.logDeriv_def,
        PowerSeries.logOf_mul (by rw [map_mul, hLhec0, hEinf0, mul_one]) hEfin0,
        PowerSeries.logOf_mul hLhec0 hEinf0, map_add, map_add, ← PowerSeries.logDeriv_def,
        ← PowerSeries.logDeriv_def, ← PowerSeries.logDeriv_def]
    have hc_hec : PowerSeries.coeff m (PowerSeries.logDeriv L_hec) =
        heckeWeightedPlaceSum hK ξ (m + 1) := by
      rw [hLhec_prod, coeff_logDeriv_multiset_prod_one_sub,
        heckeWeightedPlaceSum_eq_neg_sum_roots hK isIntegrallyClosedIn_ratFunc hξ hnot
          (Nat.succ_pos m)]
    have hc_inf : PowerSeries.coeff m (PowerSeries.logDeriv E_inf_s) =
        -(heckePlaceValue hK ξ (Place.infty F) ^ (m + 1)) := by
      rw [hEinf_eq]
      have h1 := coeff_logDeriv_one_sub_C_mul_X_pow (le_refl 1) (Nat.succ_pos m)
        (heckePlaceValue hK ξ (Place.infty F))
      simpa [pow_one] using h1
    have hc_fin : PowerSeries.coeff m (PowerSeries.logDeriv E_fin_s) =
        -∑ P ∈ S_M, if P.natDegree ∣ (m + 1) then
          (P.natDegree : ℂ) * heckeValAtPoly ξ P ^ ((m + 1) / P.natDegree) else 0 := by
      rw [hEfin_eq, logDeriv_prod _ _ (fun P hP ↦ constantCoeff_one_sub_C_mul_X_pow
        (Finset.mem_filter.mp hP).2.natDegree_pos.ne' _), map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      have h1 := coeff_logDeriv_one_sub_C_mul_X_pow (Finset.mem_filter.mp hP).2.natDegree_pos
        (n := m + 1) (Nat.succ_pos m) (heckeValAtPoly ξ P)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1]; split_ifs <;> ring
    rw [hLHS, hlog_R, map_add, map_add, hc_hec, hc_inf, hc_fin]
    have hdiff := heckeWeightedPlaceSum_sub_hayesWeightedPrimeSum hM χ (k := m + 1) (Nat.succ_pos m)
    dsimp only at hdiff; linear_combination -hdiff
  have hser := eq_of_logDeriv_eq hLhay0 hR0 hlog
  exact Polynomial.coe_injective ℂ (by simpa [L_hay, L_hec, E_inf_s, E_fin_s, coe_mul] using hser)

/-- **The Riemann Hypothesis for Hayes character $L$-functions (Weil–Rhin)**: for every
nonzero modulus `M : F[X]` over a finite field `F`, every `ℓ : ℕ`, and every nontrivial Hayes
character `χ : HayesCharacter F ℂ ℓ M`, every complex root `z` of `hayesLPoly χ` satisfies
`‖z⁻¹‖ = 1 ∨ ‖z⁻¹‖ = Real.sqrt (Nat.card F)`. -/
theorem hayesLPoly_root_norm_inv_eq_one_or_sqrt
    {F : Type u} [Field F] [Finite F] {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1) {z : ℂ}
    (hz : (hayesLPoly χ).IsRoot z) :
    ‖z⁻¹‖ = 1 ∨ ‖z⁻¹‖ = Real.sqrt (Nat.card F) := by
  classical
  let hK := IsFunctionField.ratFunc F
  let ξ := idelicHeckeCharOfHayes hM χ
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfHayes hM χ
  have hnot := not_isNormTwist_idelicHeckeCharOfHayes hM hχ
  have hz0 : z ≠ 0 := fun h0 ↦ by
    rw [IsRoot.def, h0, eval_zero_hayesLPoly hM hχ] at hz; exact one_ne_zero hz
  have hL_eval : (hayesLPoly χ).eval z = 0 := hz.eq_zero
  rw [hayesLPoly_eq_heckeCompleteLPoly_mul_aux hM hχ, eval_mul, eval_mul, mul_eq_zero,
    mul_eq_zero] at hL_eval
  rcases hL_eval with (hhec | hinf) | hfin
  · right
    have hrev0 : (heckeCompleteLRecipPoly hK ξ).eval z⁻¹ = 0 := by
      rw [heckeCompleteLRecipPoly_def, eval_reverse_eq_pow_mul_eval_inv _ (inv_ne_zero hz0),
        inv_inv, hhec, mul_zero]
    have hmem : z⁻¹ ∈ (heckeCompleteLRecipPoly hK ξ).roots :=
      (mem_roots (heckeCompleteLRecipPoly_monic_and_degree hK
        isIntegrallyClosedIn_ratFunc hξ hnot).1.ne_zero).mpr hrev0
    exact norm_root_heckeCompleteLRecipPoly_eq_sqrt hK isIntegrallyClosedIn_ratFunc hξ hnot hmem
  · left
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hinf
    have hnorm := congrArg norm hinf.symm
    rw [norm_mul, norm_one] at hnorm
    have hc1 : ‖heckePlaceValue hK ξ (Place.infty F)‖ = 1 := by
      by_contra hne
      have hc0 : heckePlaceValue hK ξ (Place.infty F) = 0 := by
        rw [heckePlaceValue_def] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
      rw [hc0, norm_zero, zero_mul] at hnorm; exact zero_ne_one hnorm
    rw [hc1, one_mul] at hnorm
    rw [norm_inv, hnorm, inv_one]
  · left
    rw [eval_prod, Finset.prod_eq_zero_iff] at hfin
    obtain ⟨P, hPS, hP0⟩ := hfin
    have hPi : Irreducible P := (Finset.mem_filter.mp hPS).2
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hP0
    rw [heckeValAtPoly_of_irreducible _ hPi] at hP0
    have hnorm := congrArg norm hP0.symm
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hc1 : ‖heckePlaceValue hK ξ (Place.adicOfIrreducible hPi)‖ = 1 := by
      by_contra hne
      have hc0 : heckePlaceValue hK ξ (Place.adicOfIrreducible hPi) = 0 := by
        rw [heckePlaceValue_def] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
      rw [hc0, norm_zero, zero_mul] at hnorm; exact zero_ne_one hnorm
    rw [hc1, one_mul] at hnorm
    have hz1 : ‖z‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg z) hPi.natDegree_pos.ne').mp hnorm
    rw [norm_inv, hz1, inv_one]

/-- **Inverse-root factorization of `hayesLPoly χ`**: for every `M ≠ 0` and nontrivial
`χ : HayesCharacter F ℂ ℓ M`, `hayesLPoly χ` factors over `ℂ` into `(hayesLPoly χ).natDegree`
factors `1 - C (γ i) * X` whose inverse roots `γ i` satisfy
`‖γ i‖ = 1 ∨ ‖γ i‖ = Real.sqrt (Nat.card F)`. -/
theorem exists_hayesLPoly_eq_prod_and_norm_mem
    {F : Type u} [Field F] [Finite F] {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1) :
    ∃ γ : Fin (hayesLPoly χ).natDegree → ℂ,
      hayesLPoly χ = (∏ i, (1 - Polynomial.C (γ i) * Polynomial.X)) ∧
        ∀ i, ‖γ i‖ = 1 ∨ ‖γ i‖ = Real.sqrt (Nat.card F) := by
  obtain ⟨γ, hprod, hroots⟩ :=
    exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one rfl (eval_zero_hayesLPoly hM hχ)
  refine ⟨γ, hprod, fun i ↦ ?_⟩
  simpa [inv_inv] using hayesLPoly_root_norm_inv_eq_one_or_sqrt hM hχ (hroots i)

/-- **Prime-power character sum bound**: for every `M ≠ 0`, every nontrivial
`χ : HayesCharacter F ℂ ℓ M`, and every `n ≥ 1`, the degree-weighted prime-power sum over monic
irreducible polynomials is bounded in modulus by `(ℓ + M.natDegree - 1) * |F| ^ (n / 2)`. -/
theorem norm_sum_divisors_mul_irreducibles_pow_le
    {F : Type u} [Field F] [Finite F] {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0)
    {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ d ∈ n.divisors, (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d,
        χ.evalPoly P ^ (n / d)‖ ≤
      ((ℓ + M.natDegree - 1 : ℕ) : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by
  obtain ⟨γ, hprod, hnorm⟩ := exists_hayesLPoly_eq_prod_and_norm_mem hM hχ
  rw [sum_divisors_mul_sum_irreducibles_pow_eq_neg_sum_pow hM hχ hprod hn, norm_neg]
  set q : ℝ := (Nat.card F : ℝ)
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Nat.card_pos
  have hq0 : 0 ≤ q := by linarith
  have hsqrt_pow : Real.sqrt q ^ n = q ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]; congr 1; ring
  have hterm : ∀ i : Fin (hayesLPoly χ).natDegree, ‖γ i ^ n‖ ≤ q ^ ((n : ℝ) / 2) := fun i ↦ by
    rw [norm_pow, ← hsqrt_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
    rcases hnorm i with h1 | hsq <;> [exact h1.le.trans (Real.one_le_sqrt.mpr hq1); exact hsq.le]
  calc ‖∑ i : Fin (hayesLPoly χ).natDegree, γ i ^ n‖
      ≤ ∑ i : Fin (hayesLPoly χ).natDegree, ‖γ i ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (hayesLPoly χ).natDegree, q ^ ((n : ℝ) / 2) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((hayesLPoly χ).natDegree : ℝ) * q ^ ((n : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((ℓ + M.natDegree - 1 : ℕ) : ℝ) * q ^ ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast natDegree_hayesLPoly_le hM hχ)
          (Real.rpow_nonneg hq0 _)

end WeilRhinRH

end Polynomial
