module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Quantitative Prime-Ideal Counting in Dyadic Logarithmic Windows under RH

Foundations (under standard Lean axioms), effective explicit-formula contour bounds, base-case
witnesses, and
sharpness counterexamples for prime-ideal counting in dyadic logarithmic windows under
`NumberField.RiemannHypothesis K`, proving
`|(∑_q π_K^{norm}(q) log q · h_X(log q)) - 1| ≤ C X^2 max(log |d_K|, 1) e^{-X/2}`
for `X > 1` (and `Rat.exists_sum_log_prime_dyadicWindow_le` over `ℚ`), together with
(under standard Lean axioms) evaluations at `q = 2, 3, 4` and sharpness witnesses for `1 < X` and
`max(log |d_K|, 1)`.

## Main declarations

- `NumberField.finite_heightOneSpectrum_absNorm_eq`, `NumberField.primeIdealNormCount`,
  `NumberField.primeIdealNormCount_def`, `NumberField.primeIdealNormCount_eq_card_toFinset`,
  `NumberField.primeIdealNormCount_zero`, `NumberField.primeIdealNormCount_one`,
  `NumberField.primeIdealNormCount_prime_le_finrank`,
  `NumberField.primeIdealNormCount_mul_log_eq_rayClassLogDerivCoeff`.
- `NumberField.dyadicLogWindow`, `NumberField.dyadicLogWindow_def`,
  `NumberField.dyadicLogWindow_of_mem`, `NumberField.dyadicLogWindow_of_notMem`,
  `NumberField.dyadicLogWindow_nonneg`, `NumberField.dyadicLogWindow_le`.
- `NumberField.exists_sum_primeIdealNormCount_dyadicWindow_le`,
  `Rat.exists_sum_log_prime_dyadicWindow_le`.
- `NumberField.primeIdealNormCount_rat`, `NumberField.primeIdealNormCount_rat_two`,
  `NumberField.primeIdealNormCount_rat_three`, `NumberField.primeIdealNormCount_rat_four`,
  `NumberField.abs_sum_primeIdealNormCount_zero_sub_one`,
  `NumberField.exists_pos_not_abs_sum_primeIdealNormCount_rat_le`,
  `NumberField.not_abs_sum_primeIdealNormCount_rat_two_le_log_discr`,
  `NumberField.exists_gt_one_not_abs_sum_primeIdealNormCount_rat_le_log_discr`.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Set TauCeti TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField Topology

namespace NumberField

/-! ### 1. Prime-Ideal Norm Counts and Dyadic Logarithmic Windows -/

/-- The fiber of height-one prime ideals of `𝓞 K` with a fixed absolute norm `n` is finite. -/
theorem finite_heightOneSpectrum_absNorm_eq (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq n).preimage fun _ _ _ _ h ↦ HeightOneSpectrum.ext h

/-- Number of height-one prime ideals of `𝓞 K` whose absolute norm equals `n`. -/
@[expose] def primeIdealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Set.ncard {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}

/-- Definitional expansion of `NumberField.primeIdealNormCount`. -/
theorem primeIdealNormCount_def (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    primeIdealNormCount K n =
      Set.ncard {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} := rfl

/-- Cardinality of the finite norm-fiber `Finset` equals `primeIdealNormCount K n`. -/
theorem primeIdealNormCount_eq_card_toFinset (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    primeIdealNormCount K n = (finite_heightOneSpectrum_absNorm_eq K n).toFinset.card :=
  Set.ncard_eq_toFinset_card _ (finite_heightOneSpectrum_absNorm_eq K n)

/-- No height-one prime ideal has absolute norm `0`. -/
@[simp] theorem primeIdealNormCount_zero (K : Type*) [Field K] [NumberField K] :
    primeIdealNormCount K 0 = 0 := by
  rw [primeIdealNormCount_def, show {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = 0} =
    ∅ from Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      v.ne_bot (Ideal.absNorm_eq_zero_iff.mp hv), Set.ncard_empty]

/-- No height-one prime ideal has absolute norm `1`. -/
@[simp] theorem primeIdealNormCount_one (K : Type*) [Field K] [NumberField K] :
    primeIdealNormCount K 1 = 0 := by
  rw [primeIdealNormCount_def, show {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = 1} =
    ∅ from Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hv), Set.ncard_empty]

/-- At most `[K : ℚ]` height-one prime ideals of `𝓞 K` have absolute norm equal to a rational
prime `q`. -/
theorem primeIdealNormCount_prime_le_finrank (K : Type*) [Field K] [NumberField K]
    {q : ℕ} (hq : Nat.Prime q) : primeIdealNormCount K q ≤ Module.finrank ℚ K := by
  classical
  rw [primeIdealNormCount_eq_card_toFinset]
  set F := (finite_heightOneSpectrum_absNorm_eq K q).toFinset
  rw [← Finset.filter_true_of_mem (p := fun v ↦ TauCeti.rationalPrimeBelow v = q) (s := F)
    fun v hv ↦ ((Nat.dvd_prime hq).mp (((by simpa [F] using hv : Ideal.absNorm v.asIdeal = q) ▸
      TauCeti.absNorm_eq_rationalPrimeBelow_pow v) ▸
        dvd_pow_self _ (Ideal.inertiaDeg_pos v.asIdeal ℤ).ne')).resolve_left
      (TauCeti.prime_rationalPrimeBelow v).ne_one]
  exact TauCeti.card_filter_rationalPrimeBelow_le_finrank F q

private lemma primeVonMangoldtCoeff_univ_prime (K : Type*) [Field K] [NumberField K]
    {q : ℕ} (hq : Nat.Prime q) : TauCeti.primeVonMangoldtCoeff K Set.univ q =
      (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) := by
  classical
  rw [TauCeti.primeVonMangoldtCoeff_apply, primeIdealNormCount_eq_card_toFinset]
  set F := (finite_heightOneSpectrum_absNorm_eq K q).toFinset
  have hbij : ∑ I ∈ Ideal.absNormFiber (𝓞 K) q, TauCeti.primeVonMangoldtWeight K Set.univ I =
      ∑ _v ∈ F, Real.log (q : ℝ) :=
    (Finset.sum_bij (fun v _ ↦ (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ :
        (Ideal (𝓞 K))⁰)) (fun v hv ↦ by rw [Ideal.mem_absNormFiber]; simpa [F] using hv)
        (fun _ _ _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h))
        (fun I hI ↦ ⟨⟨I, Ideal.isPrime_of_irreducible_absNorm
          (Ideal.mem_absNormFiber.mp hI ▸ (Nat.prime_iff.mp hq).irreducible),
          nonZeroDivisors.ne_zero I.property⟩, by simpa [F] using Ideal.mem_absNormFiber.mp hI,
          Subtype.ext rfl⟩)
        (fun v hv ↦ by
          have hvq : Ideal.absNorm v.asIdeal = q := by simpa [F] using hv
          rw [show (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ :
              (Ideal (𝓞 K))⁰) = (TauCeti.IdealPrimePower.ofPrime v : (Ideal (𝓞 K))⁰) from
            Subtype.ext (TauCeti.IdealPrimePower.coe_ofPrime v).symm,
            TauCeti.primeVonMangoldtWeight_idealPrimePower]
          simp [hvq])).symm
  rw [hbij, Finset.sum_const, nsmul_eq_mul]

private lemma rayClassLogDerivCoeff_one_eq_primeVonMangoldtCoeff
    (K : Type) [Field K] [NumberField K] (n : ℕ) : rayClassLogDerivCoeff
      (1 : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K)) n =
      ((TauCeti.primeVonMangoldtCoeff K Set.univ n : ℝ) : ℂ) := by
  rw [rayClassLogDerivCoeff_def, PrimitiveRayClassCharacter.of_one,
    PrimitiveRayClassCharacter.character_one,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one, TauCeti.normCoeff_vonMangoldt]

/-- For a rational prime `q`, `(primeIdealNormCount K q : ℝ) * Real.log q` equals the real part of
the trivial-character ray-class logarithmic-derivative coefficient `rayClassLogDerivCoeff 1 q`. -/
theorem primeIdealNormCount_mul_log_eq_rayClassLogDerivCoeff
    (K : Type) [Field K] [NumberField K] {q : ℕ} (hq : Nat.Prime q) :
    (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) =
      (rayClassLogDerivCoeff
        (1 : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K)) q).re := by
  rw [rayClassLogDerivCoeff_one_eq_primeVonMangoldtCoeff, Complex.ofReal_re,
    primeVonMangoldtCoeff_univ_prime K hq]

/-- Dyadic logarithmic window function `h_X(u) = 2 e^{-X}` for `u ∈ (X - log 2, X]` and `0`
otherwise. -/
@[expose] def dyadicLogWindow (X u : ℝ) : ℝ :=
  if u ∈ Set.Ioc (X - Real.log 2) X then 2 * Real.exp (-X) else 0

/-- Definitional expansion of `NumberField.dyadicLogWindow`. -/
theorem dyadicLogWindow_def (X u : ℝ) : dyadicLogWindow X u =
    if u ∈ Set.Ioc (X - Real.log 2) X then 2 * Real.exp (-X) else 0 := rfl

/-- Evaluation of `dyadicLogWindow X` inside `(X - Real.log 2, X]`. -/
@[simp] theorem dyadicLogWindow_of_mem {X u : ℝ} (hu : u ∈ Set.Ioc (X - Real.log 2) X) :
    dyadicLogWindow X u = 2 * Real.exp (-X) := by rw [dyadicLogWindow_def]; split_ifs; rfl

/-- Evaluation of `dyadicLogWindow X` outside `(X - Real.log 2, X]`. -/
@[simp] theorem dyadicLogWindow_of_notMem {X u : ℝ} (hu : u ∉ Set.Ioc (X - Real.log 2) X) :
    dyadicLogWindow X u = 0 := by rw [dyadicLogWindow_def]; split_ifs; rfl

/-- `dyadicLogWindow X u` is everywhere nonnegative. -/
theorem dyadicLogWindow_nonneg (X u : ℝ) : 0 ≤ dyadicLogWindow X u := by
  rw [dyadicLogWindow_def]; split_ifs <;> positivity

/-- `dyadicLogWindow X u` is bounded above by `2 * Real.exp (-X)`. -/
theorem dyadicLogWindow_le (X u : ℝ) : dyadicLogWindow X u ≤ 2 * Real.exp (-X) := by
  rw [dyadicLogWindow_def]; split_ifs <;> [exact le_rfl; positivity]

end NumberField

/-! ### 2. Trapezoidal Contour Weights and Bilateral Laplace Estimates -/

section TrapezoidContour

private def trapW (a b c d u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - a) / (b - a)) ((d - u) / (d - c))))
private lemma trapW_nonneg (a b c d u : ℝ) : 0 ≤ trapW a b c d u := le_max_left _ _
private lemma trapW_le_one (a b c d u : ℝ) : trapW a b c d u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
private lemma continuous_trapW (a b c d : ℝ) : Continuous (trapW a b c d) := by
  unfold trapW; fun_prop
private lemma trapW_eq_zero_of_le {a b c d : ℝ} (hab : a < b) {u : ℝ} (hu : u ≤ a) :
    trapW a b c d u = 0 := max_eq_left <| (min_le_right _ _).trans <|
  (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
private lemma trapW_eq_zero_of_ge {a b c d : ℝ} (hcd : c < d) {u : ℝ} (hu : d ≤ u) :
    trapW a b c d u = 0 := max_eq_left <| (min_le_right _ _).trans <|
  (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
private lemma trapW_eq_zero_of_notMem {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ} (hu : u ∉ Set.Icc a d) : trapW a b c d u = 0 :=
  (not_and_or.mp hu).elim (fun _ ↦ trapW_eq_zero_of_le hab (by linarith))
    (fun _ ↦ trapW_eq_zero_of_ge hcd (by linarith))
private lemma trapW_eq_one_of_mem {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ} (hu : u ∈ Set.Icc b c) : trapW a b c d u = 1 := by
  rw [trapW, min_eq_left (le_min ((one_le_div (by linarith)).mpr (by linarith [hu.1]))
    ((one_le_div (by linarith)).mpr (by linarith [hu.2]))), max_eq_right zero_le_one]

private lemma intervalIntegral_trapW_linear {a b c d p q : ℝ} (α β : ℝ) {s : ℂ}
    (hs : s ≠ 0) (hpq : p ≤ q) (hlin : ∀ u ∈ Set.Icc p q, trapW a b c d u = α * u + β) :
    ∫ u in p..q, (trapW a b c d u : ℂ) * Complex.exp (-s * (u : ℂ)) =
      (-((α * (q : ℂ) + β) / s + α / s ^ 2) * Complex.exp (-s * (q : ℂ))) -
      (-((α * (p : ℂ) + β) / s + α / s ^ 2) * Complex.exp (-s * (p : ℂ))) := by
  rw [intervalIntegral.integral_congr (g := fun u : ℝ ↦ ((α * u + β : ℝ) : ℂ) *
    Complex.exp (-s * (u : ℂ))) fun u hu ↦ by rw [Set.uIcc_of_le hpq] at hu; rw [hlin u hu]]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦
    -((α * (x : ℂ) + β) / s + α / s ^ 2) * Complex.exp (-s * (x : ℂ))) (fun u _ ↦
      (((((Complex.ofRealCLM.hasDerivAt.const_mul (α : ℂ)).add_const (β : ℂ)).div_const
        s).add_const ((α : ℂ) / s ^ 2)).fun_neg.mul
          ((Complex.ofRealCLM.hasDerivAt.const_mul (-s)).cexp (x := u))).congr_deriv (by
            push_cast; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
            linear_combination Complex.exp (-s * ↑u) *
              (by field_simp [hs]; ring : -(↑α / s) +
                -((↑α * ↑u + ↑β) / s + ↑α / s ^ 2) * (-s) = ↑α * ↑u + ↑β)))
    ((by fun_prop : Continuous fun u : ℝ ↦
      ((α * u + β : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))).intervalIntegrable p q)

private lemma hasCompactSupport_trapW_mul {a b c d : ℝ} {β : Type*} [Zero β] (hab : a < b)
    (hcd : c < d) (g : ℝ → ℝ → β) (hg : ∀ u, g 0 u = 0) :
    HasCompactSupport fun u : ℝ ↦ g (trapW a b c d u) u :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := d)) fun u hu ↦
    by_contra fun hn ↦ Function.mem_support.mp hu (by rw [trapW_eq_zero_of_notMem hab hcd hn, hg])

private lemma bilatLaplace_trapW {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {s : ℂ} (hs : s ≠ 0) : bilatLaplace (trapW a b c d) s =
      ((Complex.exp (-s * (a : ℂ)) - Complex.exp (-s * (b : ℂ))) / ((b - a : ℝ) : ℂ) -
      (Complex.exp (-s * (c : ℂ)) - Complex.exp (-s * (d : ℂ))) / ((d - c : ℝ) : ℂ)) /
        s ^ 2 := by
  have hint : MeasureTheory.Integrable
      fun u : ℝ ↦ (trapW a b c d u : ℂ) * Complex.exp (-s * (u : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_trapW a b c d)).mul (Continuous.cexp
      (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport
      (hasCompactSupport_trapW_mul hab hcd
        (fun x u ↦ (x : ℂ) * Complex.exp (-s * (u : ℂ))) fun _ ↦ by simp)
  have h1 : ((b : ℂ) - a) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith))
  have h2 : ((d : ℂ) - c) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith))
  have hi1 := intervalIntegral_trapW_linear (a := a) (b := b) (c := c) (d := d)
    (1 / (b - a)) (-a / (b - a)) hs hab.le fun u hu ↦ by
      rw [trapW, min_eq_left (((div_le_one (by linarith)).mpr (by linarith [hu.2])).trans
        ((one_le_div (by linarith)).mpr (by linarith [hu.2]))), min_eq_right ((div_le_one
        (by linarith)).mpr (by linarith [hu.2])), max_eq_right (div_nonneg (by linarith [hu.1])
        (by linarith))]; ring
  have hi2 := intervalIntegral_trapW_linear (a := a) (b := b) (c := c) (d := d) 0 1 hs hbc.le
    fun u hu ↦ by rw [trapW_eq_one_of_mem hab hcd hu]; ring
  have hi3 := intervalIntegral_trapW_linear (a := a) (b := b) (c := c) (d := d)
    (-1 / (d - c)) (d / (d - c)) hs hcd.le fun u hu ↦ by
      rw [trapW, min_eq_right (((div_le_one (by linarith)).mpr (by linarith [hu.1])).trans
        ((one_le_div (by linarith)).mpr (by linarith [hu.1]))), min_eq_right ((div_le_one
        (by linarith)).mpr (by linarith [hu.1])), max_eq_right (div_nonneg (by linarith [hu.2])
        (by linarith))]; ring
  rw [bilatLaplace_def, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by simp [trapW_eq_zero_of_notMem hab hcd hu]),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
      a ≤ d), ← intervalIntegral.integral_add_adjacent_intervals hint.intervalIntegrable
      hint.intervalIntegrable, ← intervalIntegral.integral_add_adjacent_intervals
      hint.intervalIntegrable hint.intervalIntegrable, hi1, hi2, hi3]
  push_cast; field_simp [hs, h1, h2]; ring

private lemma norm_exp_neg_mul_le {s : ℂ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖Complex.exp (-s * (u : ℂ))‖ ≤ Real.exp (max (-s).re 0) := by
  rw [Complex.norm_exp, show (-s * (u : ℂ)).re = (-s).re * u by simp]
  exact Real.exp_le_exp.mpr <| (le_total (-s).re 0).elim
    (fun h ↦ (mul_nonpos_of_nonpos_of_nonneg h hu0).trans (le_max_right _ _))
    (fun h ↦ (mul_le_of_le_one_right h hu1).trans (le_max_left _ _))

private lemma norm_bilatLaplace_trapW_of_seg {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) {s : ℂ} (hs : s ≠ 0) (F : ℝ → ℝ → ℝ)
    (hseg : ∀ {p q : ℝ}, 0 ≤ p → p < q → q ≤ 1 →
      ‖(Complex.exp (-s * (p : ℂ)) - Complex.exp (-s * (q : ℂ))) /
        ((q - p : ℝ) : ℂ)‖ ≤ F p q) :
    ‖bilatLaplace (trapW a b c d) s‖ ≤ (F a b + F c d) / ‖s‖ ^ 2 := by
  rw [bilatLaplace_trapW hab hbc hcd hs, norm_div, norm_pow]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    (hseg ha0 hab (by linarith)) (hseg (by linarith) hcd hd1))) (sq_nonneg _)

private lemma norm_bilatLaplace_trapW_le_div {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) {s : ℂ} (hs : s ≠ 0) :
    ‖bilatLaplace (trapW a b c d) s‖ ≤ 2 * Real.exp (max (-s).re 0) / ‖s‖ := by
  set M : ℝ := Real.exp (max (-s).re 0)
  refine (norm_bilatLaplace_trapW_of_seg ha0 hab hbc hcd hd1 hs (fun _ _ ↦ ‖s‖ * M)
    fun {p q} hp0 hpq hq1 ↦ ?_).trans_eq (by field_simp [(norm_pos_iff.mpr hs).ne']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ by
    simpa [mul_comm] using (Complex.ofRealCLM.hasDerivAt.const_mul (-s)).cexp) ((by fun_prop :
      Continuous fun u : ℝ ↦ -s * Complex.exp (-s * (u : ℂ))).intervalIntegrable p q)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hsub : Complex.exp (-s * (p : ℂ)) - Complex.exp (-s * (q : ℂ)) =
      s * ∫ u in p..q, Complex.exp (-s * (u : ℂ)) := by
    rw [neg_mul s, neg_mul s]; linear_combination hftc
  have hint : ‖∫ u in p..q, Complex.exp (-s * (u : ℂ))‖ ≤ M * (q - p) := by
    simpa [abs_of_pos (by linarith : 0 < q - p)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
        (f := fun u : ℝ ↦ Complex.exp (-s * (u : ℂ))) fun u hu ↦ by
          rw [Set.uIoc_of_le hpq.le] at hu
          exact norm_exp_neg_mul_le (hp0.trans hu.1.le) (hu.2.trans hq1)
  rw [hsub, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    div_le_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_left hint (norm_nonneg s)).trans_eq (by ring)

private lemma norm_bilatLaplace_trapW_le_div_sq {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) {s : ℂ} (hs : s ≠ 0) :
    ‖bilatLaplace (trapW a b c d) s‖ ≤
      (2 / (b - a) + 2 / (d - c)) * Real.exp (max (-s).re 0) / ‖s‖ ^ 2 :=
  (norm_bilatLaplace_trapW_of_seg ha0 hab hbc hcd hd1 hs
    (fun p q ↦ 2 / (q - p) * Real.exp (max (-s).re 0)) fun {p q} hp0 hpq hq1 ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
        (norm_exp_neg_mul_le hp0 (hpq.le.trans hq1))
        (norm_exp_neg_mul_le (hp0.trans hpq.le) hq1))) (by linarith)).trans_eq (by ring)).trans_eq
    (by ring)

private lemma norm_bilatLaplace_trapW_le {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hcd : c < d) (hd1 : d ≤ 1) (s : ℂ) :
    ‖bilatLaplace (trapW a b c d) s‖ ≤ Real.exp (max (-s).re 0) := by
  set M : ℝ := Real.exp (max (-s).re 0); rw [bilatLaplace_def]
  refine (MeasureTheory.norm_integral_le_of_norm_le ((ContinuousOn.integrableOn_Icc (by fun_prop :
    ContinuousOn (fun _ : ℝ ↦ M) (Set.Icc 0 1))).integrable_indicator measurableSet_Icc)
    (Eventually.of_forall fun u ↦ ?_)).trans_eq (by
      rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
        smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul])
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (trapW_nonneg _ _ _ _ _)]
    exact (mul_le_mul (trapW_le_one _ _ _ _ _) (norm_exp_neg_mul_le hu.1 hu.2)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  · simp [trapW_eq_zero_of_notMem hab hcd fun h ↦ hu ⟨ha0.trans h.1, h.2.trans hd1⟩, hu]

private lemma isAdmissibleContourWeight_trapW {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) : IsAdmissibleContourWeight (trapW a b c d) := by
  rw [isAdmissibleContourWeight_iff]
  refine ⟨continuous_trapW a b c d, fun _ hu ↦ trapW_eq_zero_of_notMem hab hcd fun h ↦
    hu ⟨ha0.trans h.1, h.2.trans hd1⟩, 4 * (2 / (b - a) + 2 / (d - c) + 1) * Real.exp 2,
    by positivity, fun s hs ↦ ?_⟩
  have hre := abs_le.mp hs
  have hM : Real.exp (max (-s).re 0) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr (max_le (by simp; linarith) (by norm_num))
  by_cases hnorm : 1 ≤ ‖s‖
  · exact (norm_bilatLaplace_trapW_le_div_sq ha0 hab hbc hcd hd1 (fun (h : s = 0) ↦ by
      rw [h, norm_zero] at hnorm; norm_num at hnorm)).trans ((div_le_div₀ (by positivity)
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) hM (Real.exp_nonneg _) (by positivity))
        (by positivity) (by nlinarith : (1 + ‖s‖) ^ 2 / 4 ≤ ‖s‖ ^ 2)).trans_eq (by field_simp))
  · push Not at hnorm
    exact ((norm_bilatLaplace_trapW_le ha0 hab hcd hd1 s).trans hM).trans <|
      (by nlinarith [Real.exp_pos 2, show 0 < 2 / (b - a) + 2 / (d - c) by positivity] :
        Real.exp 2 ≤ (4 * (2 / (b - a) + 2 / (d - c) + 1) * Real.exp 2) / 4).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [norm_nonneg s]))

private lemma integrable_trapW_mul_exp {a b c d L : ℝ} (hab : a < b) (hcd : c < d) :
    MeasureTheory.Integrable fun u : ℝ ↦ trapW a b c d u * Real.exp (L * u) :=
  ((continuous_trapW a b c d).mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (hasCompactSupport_trapW_mul hab hcd (fun x u ↦ x * Real.exp (L * u)) fun _ ↦ by simp)

private lemma re_bilatLaplace_neg_eq_integral {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (L : ℝ) : (bilatLaplace (trapW a b c d) (-(L : ℂ))).re =
      ∫ u : ℝ, trapW a b c d u * Real.exp (L * u) := by
  rw [bilatLaplace_def, show (fun u : ℝ ↦ (trapW a b c d u : ℂ) *
      Complex.exp (-(-(L : ℂ)) * (u : ℂ))) = fun u : ℝ ↦ Complex.ofRealCLM
        (trapW a b c d u * Real.exp (L * u)) by ext u; simp [Complex.ofReal_exp],
    Complex.ofRealCLM.integral_comp_comm (integrable_trapW_mul_exp (L := L) hab hcd),
    Complex.ofRealCLM_apply, Complex.ofReal_re]

private lemma exp_mul_intervalIntegral {p q L : ℝ} (hL : 0 < L) :
    ∫ u in p..q, Real.exp (L * u) = (Real.exp (L * q) - Real.exp (L * p)) / L := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (((hasDerivAt_id u).const_mul
    L).exp.div_const L).congr_deriv (by simp [hL.ne'])) ((by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (L * u)).intervalIntegrable p q)]; simp only [id_eq]; ring

private lemma mul_re_bilatLaplace_trapW_neg_le {a b c d L : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hL : 0 < L) :
    L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re ≤ Real.exp (L * d) - Real.exp (L * a) := by
  rw [re_bilatLaplace_neg_eq_integral hab hcd,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu ↦ by simp [trapW_eq_zero_of_notMem hab hcd hu]),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
      a ≤ d)]
  exact (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on (by linarith)
    (integrable_trapW_mul_exp (L := L) hab hcd).intervalIntegrable
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (L * u)).intervalIntegrable a d)
    fun u _ ↦ mul_le_of_le_one_left (Real.exp_nonneg _) (trapW_le_one _ _ _ _ _)).trans_eq
    (exp_mul_intervalIntegral hL)) hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')

private lemma le_mul_re_bilatLaplace_trapW_neg {a b c d L : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hL : 0 < L) :
    Real.exp (L * c) - Real.exp (L * b) ≤ L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re := by
  have hicc : ∫ u in Set.Icc b c, trapW a b c d u * Real.exp (L * u) =
      ∫ u in b..c, Real.exp (L * u) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbc.le]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hbc.le] at hu; rw [trapW_eq_one_of_mem hab hcd hu, one_mul]
  rw [re_bilatLaplace_neg_eq_integral hab hcd]
  exact (mul_div_cancel₀ _ hL.ne').symm.trans_le (mul_le_mul_of_nonneg_left
    ((exp_mul_intervalIntegral hL) ▸ hicc ▸ MeasureTheory.setIntegral_le_integral
      (s := Set.Icc b c) (integrable_trapW_mul_exp (L := L) hab hcd) (Eventually.of_forall
        fun u ↦ mul_nonneg (trapW_nonneg _ _ _ _ _) (Real.exp_nonneg _))) hL.le)

end TrapezoidContour

/-! ### 3. Elementary Harmonic, Telescoping, and Vertical-Integral Estimates -/

section AnalyticAux

private lemma exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
private lemma exp_one_mul_self : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
  rw [← Real.exp_add]; ring_nf
private lemma abs_int_cast (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
private lemma one_le_log_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) :=
  (Real.log_exp 1).symm.trans_le <|
    Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg t])

private lemma sum_Icc_succ_eq_range (a b : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc (a + 1) b, f m = ∑ i ∈ Finset.range (b - a), f (a + i + 1) :=
  (Finset.sum_bij (fun i _ ↦ a + i + 1)
    (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - (a + 1), Finset.mem_range.mpr (by simp at hm; omega),
      by simp at hm; omega⟩) (fun _ _ ↦ rfl)).symm

private lemma sum_inv_Icc_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  rw [show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by ext m; simp; omega,
    Finset.sum_insert (by simp), Nat.cast_one, div_one, sum_Icc_succ_eq_range 1 M]
  have hterm : ∀ i ∈ Finset.range (M - 1), (1 : ℝ) / ((1 + i + 1 : ℕ) : ℝ) ≤
      Real.log ((i + 2 : ℕ) : ℝ) - Real.log ((i + 1 : ℕ) : ℝ) := fun i _ ↦ by
    set k : ℝ := ((i + 2 : ℕ) : ℝ)
    have hk : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < k - 1) (by linarith))
    rw [Real.log_div (by linarith) (by linarith),
      show (k - 1) / k - 1 = -(1 / k) by field_simp; ring] at hlog
    rw [show ((1 + i + 1 : ℕ) : ℝ) = k by push_cast [k]; ring,
      show ((i + 1 : ℕ) : ℝ) = k - 1 by push_cast [k]; ring]; linarith
  have htele := Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i + 1 : ℕ) : ℝ)) (M - 1)
  simp_rw [add_assoc, one_add_one_eq_two] at htele
  rw [show (M - 1 + 1 : ℕ) = M by omega, Nat.cast_one, Real.log_one, sub_zero] at htele
  linarith [(Finset.sum_le_sum hterm).trans_eq htele]

private lemma log_add_two_div_sq_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2 ≤
      (Real.log ((m : ℝ) - 1) + 4) / ((m : ℝ) - 1) - (Real.log (m : ℝ) + 4) / (m : ℝ) := by
  set x : ℝ := (m : ℝ); have hx2 : (2 : ℝ) ≤ x := Nat.ofNat_le_cast.mpr hm
  have hx0 : 0 < x := (by linarith); have hx1 : 0 < x - 1 := (by linarith)
  have hx_step : x * (Real.log x - Real.log (x - 1)) ≤ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
    rw [Real.log_div hx0.ne' hx1.ne', show x / (x - 1) - 1 = 1 / (x - 1) by field_simp; ring]
      at hlog
    exact (mul_le_mul_of_nonneg_left hlog hx0.le).trans
      (by rw [mul_one_div, div_le_iff₀ hx1]; linarith)
  have hlog2 : Real.log (x + 2) - Real.log x ≤ 1 := by
    rw [← Real.log_div (by linarith) hx0.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos (by linarith) hx0)).trans
      (by rw [div_sub_one hx0.ne', div_le_one hx0]; linarith)
  have hnum : Real.log (x + 2) ≤ x * (Real.log (x - 1) + 4) - (x - 1) * (Real.log x + 4) := by
    linarith [show x * (Real.log (x - 1) + 4) - (x - 1) * (Real.log x + 4) =
      Real.log x + 4 - x * (Real.log x - Real.log (x - 1)) by ring]
  exact ((div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (mul_pos hx0 hx1)
    (by nlinarith)).trans (div_le_div_of_nonneg_right hnum (mul_pos hx0 hx1).le)).trans_eq
    (by field_simp)

private lemma sum_log_add_two_div_sq_le {M₀ M₁ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∑ m ∈ Finset.Icc (M₀ + 1) M₁, Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2 ≤
      (Real.log (M₀ : ℝ) + 4) / (M₀ : ℝ) := by
  by_cases hle : M₀ ≤ M₁
  · rw [sum_Icc_succ_eq_range M₀ M₁]
    let g : ℕ → ℝ := fun i ↦ (Real.log ((M₀ + i : ℕ) : ℝ) + 4) / ((M₀ + i : ℕ) : ℝ)
    have hterm : ∀ i ∈ Finset.range (M₁ - M₀), Real.log (((M₀ + i + 1 : ℕ) : ℝ) + 2) /
        ((M₀ + i + 1 : ℕ) : ℝ) ^ 2 ≤ g i - g (i + 1) := fun i _ ↦ by
      have hlt := log_add_two_div_sq_le (by omega : 2 ≤ M₀ + i + 1)
      rwa [show (((M₀ + i + 1 : ℕ) : ℝ) - 1) = ((M₀ + i : ℕ) : ℝ) by push_cast; ring,
        show ((M₀ + i + 1 : ℕ) : ℝ) = ((M₀ + (i + 1) : ℕ) : ℝ) by push_cast; ring] at hlt
    have hgnn : 0 ≤ g (M₁ - M₀) := div_nonneg
      (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ M₀ + (M₁ - M₀)))])
      (by positivity)
    exact (((Finset.sum_le_sum hterm).trans_eq (Finset.sum_range_sub' g (M₁ - M₀))).trans
      (sub_le_self _ hgnn)).trans_eq (by simp [g])
  · push Not at hle; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hM₀)]) (by positivity)

private lemma log_abs_add_three_div_one_add_sq_le (t : ℝ) :
    Real.log (|t| + 3) / (1 + t ^ 2) ≤ 8 * (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  have h1t2 : 0 < 1 + t ^ 2 := (by positivity)
  have hrpow : (|t| + 3) ^ (1 / 4 : ℝ) ≤ 2 * (1 + t ^ 2) ^ (1 / 4 : ℝ) :=
    ((Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (|t| - 1), sq_abs t] :
      |t| + 3 ≤ 16 * (1 + t ^ 2)) (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) h1t2.le)).trans
      (mul_le_mul_of_nonneg_right (by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4),
          ← Real.rpow_mul (by norm_num)]; norm_num) (by positivity))
  have hlog : Real.log (|t| + 3) ≤ 8 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    rw [show Real.log (|t| + 3) = 4 * Real.log ((|t| + 3) ^ (1 / 4 : ℝ)) by
      rw [Real.log_rpow (by positivity)]; ring]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (|t| + 3) ^ (1 / 4 : ℝ))]
  have hdiv : (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2) =
      (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
    rw [Real.norm_eq_abs, sq_abs]; nth_rw 2 [← Real.rpow_one (1 + t ^ 2)]
    rw [← Real.rpow_sub h1t2]; congr 1; norm_num
  exact (div_le_div_of_nonneg_right hlog h1t2.le).trans_eq (by rw [← hdiv]; ring)

private lemma finrank_le_three_mul_max_log_discr (K : Type*) [Field K] [NumberField K] :
    (Module.finrank ℚ K : ℝ) ≤ 3 * max (Real.log |(NumberField.discr K : ℝ)|) 1 := by
  by_cases hK : Module.finrank ℚ K = 1
  · rw [hK, Nat.cast_one]; linarith [le_max_right (Real.log |(NumberField.discr K : ℝ)|) 1]
  · have hK1 : 1 < Module.finrank ℚ K := by have := Module.finrank_pos (R := ℚ) (M := K); omega
    exact (abs_int_cast _ ▸ TauCeti.ClassFieldTheory.finrank_le_three_mul_log_natAbs_discr
      hK1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

end AnalyticAux

/-! ### 4. Explicit-Formula Bounds Under the Dedekind Riemann Hypothesis -/

section ExplicitFormulaBounds

private abbrev trivChar (K : Type) [Field K] [NumberField K] :
    GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K) := 1
private noncomputable abbrev dLog (K : Type) [Field K] [NumberField K] : ℝ :=
  max (Real.log |(NumberField.discr K : ℝ)|) 1
private lemma dLog_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ dLog K :=
  zero_le_one.trans (le_max_right _ _)

private noncomputable abbrev pTrap (K : Type) [Field K] [NumberField K] (a b c d L : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊Real.exp L⌋₊).filter Nat.Prime,
    (NumberField.primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) *
      trapW a b c d (Real.log (q : ℝ) / L)

private noncomputable abbrev rTrap (K : Type) [Field K] [NumberField K] (a b c d L : ℝ) : ℝ :=
  ∑ᶠ n : ℕ, (rayClassLogDerivCoeff (trivChar K) n).re * trapW a b c d (Real.log (n : ℝ) / L)

private noncomputable abbrev vertTerm (K : Type) [Field K] [NumberField K]
    (a b c d L t : ℝ) : ℂ :=
  (-(deriv (rayClassHeckeL (trivChar K)) (-1 / 2 + (t : ℂ) * Complex.I) /
      rayClassHeckeL (trivChar K) (-1 / 2 + (t : ℂ) * Complex.I))) *
    bilatLaplace (trapW a b c d) (-(-1 / 2 + (t : ℂ) * Complex.I) * (L : ℂ))

private def bandBd (K : Type) [Field K] [NumberField K] (C_LO t : ℝ) : ℝ :=
  C_LO * (Real.log ((NumberField.discr K).natAbs * Ideal.absNorm
    (PrimitiveRayClassCharacter.of (trivChar K)).conductor.finitePart : ℝ) +
    (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))

private lemma bandBd_le {K : Type} [Field K] [NumberField K] {C_LO t : ℝ} (hC : 0 ≤ C_LO) :
    bandBd K C_LO t ≤ 4 * C_LO * dLog K * Real.log (|t| + 3) := by
  rw [bandBd]; simp only [PrimitiveRayClassCharacter.of_one,
    PrimitiveRayClassCharacter.conductor_one, GlobalNumberFields.Modulus.one_finitePart,
    Ideal.absNorm_top, Nat.cast_one, mul_one, ← abs_int_cast]
  have h1 := (le_max_left (Real.log |(NumberField.discr K : ℝ)|) 1).trans
    (le_mul_of_one_le_right (dLog_nonneg K) (one_le_log_add_three t))
  have h2 := mul_le_mul_of_nonneg_right (finrank_le_three_mul_max_log_discr K)
    (by linarith [one_le_log_add_three t])
  nlinarith

private lemma trap_ramp_sum_le {b_sub_a d_sub_c δ : ℝ} (hδ : 0 < δ)
    (h1 : δ / 2 ≤ b_sub_a) (h2 : δ / 2 ≤ d_sub_c) : 2 / b_sub_a + 2 / d_sub_c ≤ 8 / δ := by
  have ha : 2 / b_sub_a ≤ 4 / δ := by rw [div_le_div_iff₀ (by linarith) hδ]; linarith
  have hd : 2 / d_sub_c ≤ 4 / δ := by rw [div_le_div_iff₀ (by linarith) hδ]; linarith
  linarith [show 4 / δ + 4 / δ = 8 / δ by ring]

private lemma mem_Icc_of_trapW_log_div_ne_zero {a b c d L : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hcd : c < d) (hd1 : d ≤ 1) (hL : 0 < L) {n : ℕ}
    (hn : trapW a b c d (Real.log (n : ℝ) / L) ≠ 0) :
    n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊ := by
  have hn_pos : 0 < n :=
    Nat.pos_of_ne_zero fun h ↦ hn (by subst h; simp [trapW_eq_zero_of_le hab ha0.le])
  have hmem : Real.log (n : ℝ) / L ∈ Set.Icc a d :=
    by_contra fun hnot ↦ hn (trapW_eq_zero_of_notMem hab hcd hnot)
  exact Finset.mem_Icc.mpr ⟨hn_pos, Nat.le_floor <| (Real.exp_log (Nat.cast_pos.mpr hn_pos)) ▸
    Real.exp_le_exp.mpr (((div_le_iff₀ hL).mp hmem.2).trans (mul_le_of_le_one_left hL.le hd1))⟩

private lemma finsum_rayClassLogDerivCoeff_mul_trapW_eq {K : Type} [Field K] [NumberField K]
    {a b c d L : ℝ} (ha0 : 0 < a) (hab : a < b) (hcd : c < d) (hd1 : d ≤ 1) (hL : 0 < L) :
    (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
        (trapW a b c d (Real.log (n : ℝ) / L) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊, rayClassLogDerivCoeff (trivChar K) n *
        (trapW a b c d (Real.log (n : ℝ) / L) : ℂ) :=
  finsum_eq_sum_of_support_subset _ fun _ hn ↦ Finset.mem_coe.mpr <|
    mem_Icc_of_trapW_log_div_ne_zero ha0 hab hcd hd1 hL fun h ↦
      Function.mem_support.mp hn (by simp [h])

private lemma finsum_re_rayClassLogDerivCoeff_mul_trapW_eq {K : Type} [Field K] [NumberField K]
    {a b c d L : ℝ} (ha0 : 0 < a) (hab : a < b) (hcd : c < d) (hd1 : d ≤ 1) (hL : 0 < L) :
    rTrap K a b c d L = ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
      (rayClassLogDerivCoeff (trivChar K) n).re * trapW a b c d (Real.log (n : ℝ) / L) :=
  finsum_eq_sum_of_support_subset _ fun _ hn ↦ Finset.mem_coe.mpr <|
    mem_Icc_of_trapW_log_div_ne_zero ha0 hab hcd hd1 hL fun h ↦
      Function.mem_support.mp hn (by simp [h])

private lemma band_zero_term_le {K : Type} [Field K] [NumberField K]
    (hRH : NumberField.RiemannHypothesis K) {a b c d L : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1) (hL : 1 ≤ L) (k : ℤ) {ρ : ℂ}
    (hb_mem : ρ ∈ criticalHorizontalBand (k : ℝ) 1) (hzero : dedekindZetaC K ρ = 0) :
    L * ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖ ≤
      min (12 * Real.exp (L / 2) / ((1 + k.natAbs : ℕ) : ℝ))
        ((72 * (2 / (b - a) + 2 / (d - c))) * Real.exp (L / 2) /
          (L * ((1 + k.natAbs : ℕ) : ℝ) ^ 2)) := by
  set m : ℕ := 1 + k.natAbs; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := (by linarith); have hb := (mem_criticalHorizontalBand_iff _ _ _).mp hb_mem
  have hre_half : ρ.re = 1 / 2 := hRH ρ hb.1 hb.2.1 hzero
  have hM_eq : Real.exp (max (-(-ρ * (L : ℂ))).re 0) = Real.exp (L / 2) := by
    rw [show (-(-ρ * (L : ℂ))).re = L / 2 by simp [hre_half]; ring, max_eq_left (by linarith)]
  have hnorm_ρ : (m : ℝ) / 6 ≤ ‖ρ‖ := by
    rcases le_or_gt k.natAbs 2 with hk2 | hk3
    · have : (m : ℝ) ≤ 3 := Nat.cast_le.mpr (by dsimp [m]; omega)
      linarith [hre_half ▸ (le_abs_self _).trans (Complex.abs_re_le_norm ρ)]
    · have := abs_sub_abs_le_abs_sub (k : ℝ) ρ.im; rw [abs_sub_comm, abs_int_cast] at this
      have : (m : ℝ) = 1 + (k.natAbs : ℝ) := by push_cast [m]; rfl
      have : (3 : ℝ) ≤ (k.natAbs : ℝ) := Nat.ofNat_le_cast.mpr hk3
      exact (by linarith [hb.2.2] : (m : ℝ) / 6 ≤ |ρ.im|).trans (Complex.abs_im_le_norm ρ)
  have hnorm_s : (m : ℝ) * L / 6 ≤ ‖-ρ * (L : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL_pos.le, norm_neg]; nlinarith
  have hmL_pos : 0 < (m : ℝ) * L / 6 := (by positivity)
  have hs_ne : -ρ * (L : ℂ) ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hmL_pos hnorm_s).ne'
  refine le_min ?_ ?_
  · exact (mul_le_mul_of_nonneg_left ((hM_eq ▸ norm_bilatLaplace_trapW_le_div ha0 hab hbc hcd hd1
      hs_ne).trans (div_le_div_of_nonneg_left (by positivity) hmL_pos hnorm_s)) hL_pos.le).trans_eq
      (by field_simp [hL_pos.ne', hm_pos.ne']; ring)
  · refine (mul_le_mul_of_nonneg_left ((hM_eq ▸ norm_bilatLaplace_trapW_le_div_sq ha0 hab hbc hcd
      hd1 hs_ne).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hmL_pos.le hnorm_s 2))) hL_pos.le).trans ?_
    rw [show L * ((2 / (b - a) + 2 / (d - c)) * Real.exp (L / 2) / ((m : ℝ) * L / 6) ^ 2) =
      36 * (2 / (b - a) + 2 / (d - c)) * Real.exp (L / 2) / (L * (m : ℝ) ^ 2) by
      field_simp [hL_pos.ne', hm_pos.ne']; ring]; gcongr; norm_num

private lemma band_zero_sum_le {K : Type} [Field K] [NumberField K]
    (hRH : NumberField.RiemannHypothesis K) {C_LO : ℝ} (hC_LO : 0 < C_LO)
    (hband : ∀ t : ℝ, (rayClassBandZeroCount (trivChar K) t 1 : ℝ) ≤ bandBd K C_LO t)
    {a b c d L : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1)
    (hL : 1 ≤ L) (k : ℤ) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, ρ ∈ criticalHorizontalBand (k : ℝ) 1) :
    L * ∑ ρ ∈ s, (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
        ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖ ≤
      4 * C_LO * dLog K * Real.log (((1 + k.natAbs : ℕ) : ℝ) + 2) *
        min (12 * Real.exp (L / 2) / ((1 + k.natAbs : ℕ) : ℝ))
          ((72 * (2 / (b - a) + 2 / (d - c))) * Real.exp (L / 2) /
            (L * ((1 + k.natAbs : ℕ) : ℝ) ^ 2)) := by
  classical
  set m : ℕ := 1 + k.natAbs; have hL_pos : 0 < L := (by linarith)
  have hmero := (meromorphicNFOn_dedekindZetaC K).meromorphicOn
  have hfin := TauCeti.zeroCount_support_finite (MeromorphicOn.divisor_finite_inter_support
    (f := dedekindZetaC K) (isBounded_zeroBox 0 (|(k : ℝ)| + 1)) (subset_univ _))
  set F := hfin.toFinset.filter (fun ρ ↦ ρ ∈ criticalHorizontalBand (k : ℝ) 1)
  have hana_of :
      ∀ ρ ∈ criticalHorizontalBand (k : ℝ) 1, AnalyticAt ℂ (dedekindZetaC K) ρ :=
    fun ρ hρ ↦ heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.1 K ρ fun h ↦ by
      have := (mem_criticalHorizontalBand_iff _ _ _).mp hρ; rw [h] at this; norm_num at this
  have hbox (ρ : ℂ) (hρ : ρ ∈ criticalHorizontalBand (k : ℝ) 1) : ρ ∈ zeroBox 0 (|(k : ℝ)| + 1) :=
    have hb := (mem_criticalHorizontalBand_iff _ _ _).mp hρ
    (mem_zeroBox_iff _ _ _).mpr ⟨hb.1.le, hb.2.1.le, by linarith [abs_sub_abs_le_abs_sub ρ.im k]⟩
  set s' := s.filter (fun ρ ↦ analyticOrderNatAt (dedekindZetaC K) ρ ≠ 0)
  have hs'_sub : s' ⊆ F := fun ρ hρ ↦ by
    obtain ⟨hρs, hord0⟩ := Finset.mem_filter.mp hρ
    refine Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr ⟨hbox ρ (hs ρ hρs), ?_⟩, hs ρ hρs⟩
    rwa [Function.mem_support, hmero.divisor_eq_analyticOrderNatAt (hana_of ρ (hs ρ hρs))
      (Set.mem_univ ρ), Int.toNat_natCast]
  have hρ_term : ∀ ρ ∈ s', L * ((analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
        ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖) ≤
      (MeromorphicOn.divisor (dedekindZetaC K) Set.univ ρ).toNat *
        min (12 * Real.exp (L / 2) / (m : ℝ))
          ((72 * (2 / (b - a) + 2 / (d - c))) * Real.exp (L / 2) / (L * (m : ℝ) ^ 2)) :=
    fun ρ hρ ↦ by
      obtain ⟨hρs, hord0⟩ := Finset.mem_filter.mp hρ
      rw [hmero.divisor_eq_analyticOrderNatAt (hana_of ρ (hs ρ hρs)) (Set.mem_univ ρ),
        Int.toNat_natCast, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (band_zero_term_le hRH ha0 hab hbc hcd hd1 hL k
        (hs ρ hρs) (apply_eq_zero_of_analyticOrderNatAt_ne_zero hord0)) (Nat.cast_nonneg _)
  have hcount_eq : ∑ ρ ∈ F, ((MeromorphicOn.divisor (dedekindZetaC K) Set.univ ρ).toNat : ℝ) =
      (rayClassBandZeroCount (trivChar K) (k : ℝ) 1 : ℝ) := by
    rw [← Nat.cast_sum, rayClassBandZeroCount_def, rayClassHeckeL_one, TauCeti.zeroCount_def]
    exact congrArg Nat.cast (finsum_mem_eq_sum_of_subset _ (fun ρ hρ ↦ Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr ⟨hbox ρ hρ.1, hρ.2⟩, hρ.1⟩)
      (fun _ hρ ↦ (Finset.mem_filter.mp hρ).2)).symm
  have hcount_bd : (rayClassBandZeroCount (trivChar K) (k : ℝ) 1 : ℝ) ≤
      4 * C_LO * dLog K * Real.log ((m : ℝ) + 2) := by
    have hbd := (hband (k : ℝ)).trans (bandBd_le hC_LO.le)
    rwa [abs_int_cast, show (k.natAbs : ℝ) + 3 = (m : ℝ) + 2 by push_cast [m]; ring] at hbd
  have hs_eq : ∑ ρ ∈ s, (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
        ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖ =
      ∑ ρ ∈ s', (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
        ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ ↦ by
      by_cases hord : analyticOrderNatAt (dedekindZetaC K) ρ = 0 <;> simp [hord]
  exact ((mul_le_mul_of_nonneg_left hs_eq.le hL_pos.le).trans_eq (Finset.mul_sum _ _ _)).trans
    ((Finset.sum_le_sum hρ_term).trans <| (Finset.sum_le_sum_of_subset_of_nonneg hs'_sub
      fun _ _ _ ↦ by positivity).trans <| (Finset.sum_mul _ _ _).symm.trans_le <|
        hcount_eq ▸ mul_le_mul_of_nonneg_right hcount_bd (le_min (by positivity) (by positivity)))

private lemma finset_criticalStrip_zero_le {K : Type} [Field K] [NumberField K]
    (hRH : NumberField.RiemannHypothesis K) {C_LO : ℝ} (hC_LO : 0 < C_LO)
    (hband : ∀ t : ℝ, (rayClassBandZeroCount (trivChar K) t 1 : ℝ) ≤ bandBd K C_LO t)
    {a b c d L δ X : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1)
    (hba : δ / 2 ≤ b - a) (hdc : δ / 2 ≤ d - c) (hδ0 : 0 < δ) (hX : 16 ≤ X)
    (hXL : X ≤ L) (hδ_exp : δ = Real.exp (-X / 2)) (S : Finset ℂ) :
    ∑ ρ ∈ S, criticalStrip.indicator (fun ρ ↦
        L * ((analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
          ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖)) ρ ≤
      15000 * C_LO * X ^ 2 * dLog K * Real.exp (L / 2) := by
  classical
  have hLK_nn := dLog_nonneg K; have hL_pos : 0 < L := (by linarith)
  have hramp := trap_ramp_sum_le hδ0 hba hdc
  set M₀ : ℕ := max 1 ⌊1 / (δ * L)⌋₊; have hM₀_pos : 1 ≤ M₀ := le_max_left 1 _
  have hM₀_exp : (M₀ : ℝ) ≤ Real.exp (X / 2) := by
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (Real.one_le_exp (by linarith)) ((Nat.floor_le (by positivity)).trans ?_)
    rw [hδ_exp, show -X / 2 = -(X / 2) by ring, Real.exp_neg, one_div, mul_inv, inv_inv,
      ← div_eq_mul_inv]; exact div_le_self (Real.exp_nonneg _) (by linarith)
  have hlog_M₀_half : Real.log (M₀ : ℝ) ≤ X / 2 :=
    (Real.log_le_log (by positivity) hM₀_exp).trans_eq (Real.log_exp (X / 2))
  have hlog_M₀ : Real.log ((M₀ : ℝ) + 2) ≤ X := (Real.log_le_log (by positivity) (by
    have h3 : (3 : ℝ) ≤ Real.exp (X / 2) := by linarith [Real.add_one_le_exp (X / 2)]
    rw [show Real.exp X = Real.exp (X / 2) * Real.exp (X / 2) by rw [← Real.exp_add]; ring_nf]
    nlinarith)).trans_eq (Real.log_exp X)
  have hinv_M₀ : 1 / (δ * L * (M₀ : ℝ)) ≤ 2 := by
    have hlt := (Nat.lt_floor_add_one (1 / (δ * L))).trans_le
      (add_le_add_left (Nat.cast_le.mpr (le_max_right 1 _)) 1)
    have : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM₀_pos
    rw [show 1 / (δ * L * (M₀ : ℝ)) = (1 / (δ * L)) / (M₀ : ℝ) by ring,
      div_le_iff₀ (by positivity)]; linarith
  set g : ℂ → ℝ := fun ρ ↦ (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
    ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖
  set S' := S.filter (fun ρ ↦ ρ ∈ criticalStrip); set K_S := S'.image (fun ρ ↦ ⌊ρ.im⌋)
  let φ : ℕ → ℝ := fun m ↦ 4 * C_LO * dLog K * Real.log ((m : ℝ) + 2) * min
    (12 * Real.exp (L / 2) / (m : ℝ)) ((72 * (8 / δ)) * Real.exp (L / 2) / (L * (m : ℝ) ^ 2))
  have hfib : ∑ ρ ∈ S', L * g ρ ≤ ∑ k ∈ K_S, φ (1 + k.natAbs) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := K_S) fun ρ hρ ↦ Finset.mem_image_of_mem _ hρ]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← Finset.mul_sum]
    refine (band_zero_sum_le hRH hC_LO hband ha0 hab hbc hcd hd1 (by linarith : 1 ≤ L) k
      (S'.filter (fun ρ ↦ ⌊ρ.im⌋ = k)) fun ρ hρ ↦ ?_).trans (mul_le_mul_of_nonneg_left
        (min_le_min le_rfl (by gcongr))
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))))
    obtain ⟨hρS', hk_eq⟩ := Finset.mem_filter.mp hρ
    have hcs := (mem_criticalStrip_iff _).mp (Finset.mem_filter.mp hρS').2
    exact (mem_criticalHorizontalBand_iff _ _ _).mpr ⟨hcs.1, hcs.2, hk_eq ▸ abs_le.mpr
      ⟨by linarith [Int.floor_le ρ.im], by linarith [Int.lt_floor_add_one ρ.im]⟩⟩
  set M_max : ℕ := max M₀ (K_S.sup fun k ↦ 1 + k.natAbs)
  have hfib_m : ∑ k ∈ K_S, φ (1 + k.natAbs) ≤ 2 * ∑ m ∈ Finset.Icc 1 M_max, φ m := by
    rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.Icc 1 M_max)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, (Finset.le_sup (f := fun k : ℤ ↦
        1 + k.natAbs) hk).trans (le_max_right _ _)⟩) φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hcard : (K_S.filter (fun k ↦ 1 + k.natAbs = m)).card ≤ 2 := by
      refine (Finset.card_le_card (t := ({((m - 1 : ℕ) : ℤ), -((m - 1 : ℕ) : ℤ)} :
          Finset ℤ)) fun k hk ↦ ?_).trans Finset.card_le_two
      have hk_eq : k.natAbs = m - 1 := by have := (Finset.mem_filter.mp hk).2; omega
      rcases Int.natAbs_eq k with h | h <;> rw [hk_eq] at h <;> simp [h]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg (mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith))) (le_min (by positivity) (by positivity)))
  have hlow : ∑ m ∈ Finset.Icc 1 M₀, φ m ≤ 48 * C_LO * X ^ 2 * dLog K * Real.exp (L / 2) := by
    have hsum1 : ∑ m ∈ Finset.Icc 1 M₀, φ m ≤
        48 * C_LO * dLog K * X * Real.exp (L / 2) * ∑ m ∈ Finset.Icc 1 M₀, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      have hlogm : Real.log ((m : ℝ) + 2) ≤ X :=
        (Real.log_le_log (by linarith : 0 < (m : ℝ) + 2)
          (by linarith [(Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hm).2] :
            (m : ℝ) + 2 ≤ (M₀ : ℝ) + 2)).trans hlog_M₀
      dsimp only [φ]; refine (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))).trans ?_
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogm
        (by positivity : 0 ≤ 4 * C_LO * dLog K))
        (by positivity : 0 ≤ 12 * Real.exp (L / 2) / (m : ℝ))).trans_eq (by ring)
    exact (hsum1.trans (mul_le_mul_of_nonneg_left ((sum_inv_Icc_le_one_add_log hM₀_pos).trans
      (by linarith : 1 + Real.log (M₀ : ℝ) ≤ X)) (by positivity))).trans_eq (by ring)
  have hhigh : ∑ m ∈ Finset.Icc (M₀ + 1) M_max, φ m ≤
      4608 * C_LO * X ^ 2 * dLog K * Real.exp (L / 2) := by
    have hsum2 : ∑ m ∈ Finset.Icc (M₀ + 1) M_max, φ m ≤
        2304 * C_LO * dLog K * Real.exp (L / 2) / (δ * L) *
          ∑ m ∈ Finset.Icc (M₀ + 1) M_max, Real.log ((m : ℝ) + 2) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) :=
        Nat.one_le_cast.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))).trans_eq (by ring)
    have hlog4 : Real.log (M₀ : ℝ) + 4 ≤ X ^ 2 := (by nlinarith)
    have h1 := (hsum2.trans (mul_le_mul_of_nonneg_left (sum_log_add_two_div_sq_le hM₀_pos)
      (by positivity))).trans_eq (by ring :
        2304 * C_LO * dLog K * Real.exp (L / 2) / (δ * L) * ((Real.log (M₀ : ℝ) + 4) / (M₀ : ℝ)) =
          2304 * C_LO * dLog K * Real.exp (L / 2) * (1 / (δ * L * (M₀ : ℝ))) *
            (Real.log (M₀ : ℝ) + 4))
    have h2 : 2304 * C_LO * dLog K * Real.exp (L / 2) * (1 / (δ * L * (M₀ : ℝ))) *
        (Real.log (M₀ : ℝ) + 4) ≤ 2304 * C_LO * dLog K * Real.exp (L / 2) * 2 * X ^ 2 := by gcongr
    exact (h1.trans h2).trans_eq (by ring)
  have hS_eq : ∑ ρ ∈ S, criticalStrip.indicator (fun ρ ↦ L * g ρ) ρ = ∑ ρ ∈ S', L * g ρ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ρ _ ↦ by
      by_cases hcs : ρ ∈ criticalStrip <;> simp [hcs]
  have htot := hS_eq ▸ (hfib.trans hfib_m).trans_eq (by
    rw [show Finset.Icc 1 M_max = Finset.Icc 1 M₀ ∪ Finset.Icc (M₀ + 1) M_max by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)])
  linarith [show 0 ≤ C_LO * X ^ 2 * dLog K * Real.exp (L / 2) by positivity]

private lemma tsum_criticalStrip_zero_le {K : Type} [Field K] [NumberField K]
    (hRH : NumberField.RiemannHypothesis K) {C_LO : ℝ} (hC_LO : 0 < C_LO)
    (hband : ∀ t : ℝ, (rayClassBandZeroCount (trivChar K) t 1 : ℝ) ≤ bandBd K C_LO t)
    {a b c d L δ X : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1)
    (hba : δ / 2 ≤ b - a) (hdc : δ / 2 ≤ d - c) (hδ0 : 0 < δ) (hX : 16 ≤ X)
    (hXL : X ≤ L) (hδ_exp : δ = Real.exp (-X / 2))
    (hsum : Summable (criticalStrip.indicator fun ρ : ℂ ↦
      (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
        bilatLaplace (trapW a b c d) (-ρ * (L : ℂ)))) :
    L * ‖∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
      (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
        bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))) ρ‖ ≤
      15000 * C_LO * X ^ 2 * dLog K * Real.exp (L / 2) := by
  classical
  have hL_pos : 0 < L := (by linarith)
  set g : ℂ → ℝ := fun ρ ↦ (analyticOrderNatAt (dedekindZetaC K) ρ : ℝ) *
    ‖bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))‖
  have hnorm_tsum : ‖∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
      (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
        bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))) ρ‖ ≤
      ∑' ρ : ℂ, criticalStrip.indicator g ρ :=
    (norm_tsum_le_tsum_norm <| hsum.norm.congr fun ρ ↦ by
      by_cases hρ : ρ ∈ criticalStrip <;> simp [hρ, rayClassHeckeL_one]).trans_eq <|
      tsum_congr fun ρ ↦ by
        by_cases hρ : ρ ∈ criticalStrip <;> simp [g, hρ, rayClassHeckeL_one]
  refine ((mul_le_mul_of_nonneg_left hnorm_tsum hL_pos.le).trans_eq ?_).trans
    (Real.tsum_le_of_sum_le (fun ρ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ρ)
      (finset_criticalStrip_zero_le hRH hC_LO hband ha0 hab hbc hcd hd1 hba hdc hδ0 hX hXL
        hδ_exp))
  rw [← tsum_mul_left]; refine tsum_congr fun ρ ↦ ?_
  by_cases hρ : ρ ∈ criticalStrip <;> simp [hρ, g]

private noncomputable def vTail : ℝ := ∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)
private lemma vTail_nonneg : 0 ≤ vTail := MeasureTheory.integral_nonneg fun _ ↦ by positivity

private lemma vertical_line_integral_le {K : Type} [Field K] [NumberField K] {C_LO : ℝ}
    (hC_LO : 0 < C_LO) (hleft : ∀ t : ℝ, ‖-(deriv (rayClassHeckeL (trivChar K))
      (-1 / 2 + (t : ℂ) * Complex.I) / rayClassHeckeL (trivChar K)
      (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤ bandBd K C_LO t)
    {a b c d L δ X : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1)
    (hba : δ / 2 ≤ b - a) (hdc : δ / 2 ≤ d - c) (hδ0 : 0 < δ) (hX : 16 ≤ X)
    (hXL : X ≤ L) (hδ_exp : δ = Real.exp (-X / 2)) :
    L * ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, vertTerm K a b c d L t‖ ≤
      4096 * C_LO * vTail * X ^ 2 * dLog K * Real.exp (L / 2) := by
  have hLK_nn := dLog_nonneg K; have hL_pos : 0 < L := (by linarith)
  have hramp := trap_ramp_sum_le hδ0 hba hdc; have hvt := vTail_nonneg
  have hbd : ∀ t : ℝ, ‖vertTerm K a b c d L t‖ ≤
      1024 * C_LO * dLog K / (δ * L ^ 2) * (1 + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := fun t ↦ by
    set s_t : ℂ := -(-1 / 2 + (t : ℂ) * Complex.I) * (L : ℂ)
    have hs_re : s_t.re = L / 2 := by simp [s_t]; ring
    have hs_im : s_t.im = -(L * t) := by simp [s_t]; ring
    have hlap_bd : ‖bilatLaplace (trapW a b c d) s_t‖ ≤ 32 / (δ * L ^ 2) / (1 + t ^ 2) :=
      (norm_bilatLaplace_trapW_le_div_sq ha0 hab hbc hcd hd1 fun h ↦ by
        simp [h] at hs_re; linarith).trans (by
        rw [show Real.exp (max (-s_t).re 0) = 1 by
          rw [Complex.neg_re, hs_re, max_eq_right (by linarith), Real.exp_zero], mul_one]
        exact (div_le_div₀ (by positivity) hramp (by positivity) (by
          rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]
          nlinarith [sq_nonneg (L * t)] : (L ^ 2 / 4) * (1 + t ^ 2) ≤ ‖s_t‖ ^ 2)).trans_eq
          (by field_simp; ring))
    rw [vertTerm, norm_mul]
    exact ((mul_le_mul ((hleft t).trans (bandBd_le hC_LO.le)) hlap_bd (norm_nonneg _)
      (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg t])))).trans_eq
      (by ring : 4 * C_LO * dLog K * Real.log (|t| + 3) * (32 / (δ * L ^ 2) / (1 + t ^ 2)) =
        128 * C_LO * dLog K / (δ * L ^ 2) * (Real.log (|t| + 3) / (1 + t ^ 2)))).trans
      ((mul_le_mul_of_nonneg_left (log_abs_add_three_div_one_add_sq_le t)
        (by positivity)).trans_eq (by ring))
  have hint_norm : ‖∫ t : ℝ, vertTerm K a b c d L t‖ ≤
      1024 * C_LO * dLog K / (δ * L ^ 2) * vTail :=
    (MeasureTheory.norm_integral_le_of_norm_le ((integrable_rpow_neg_one_add_norm_sq (E := ℝ)
      (μ := MeasureTheory.volume) (by norm_num)).const_mul _)
      (Eventually.of_forall hbd)).trans_eq (MeasureTheory.integral_const_mul _ _)
  have hpi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hinv_δ : 1 / δ ≤ Real.exp (L / 2) := by
    rw [hδ_exp, show -X / 2 = -(X / 2) by ring, Real.exp_neg, one_div, inv_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  have h1L : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le; rw [norm_mul]
  have hstep : L * (‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ * ‖∫ t : ℝ, vertTerm K a b c d L t‖) ≤
      1024 * C_LO * vTail * dLog K * Real.exp (L / 2) * 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hpi hint_norm (norm_nonneg _) zero_le_one)
      hL_pos.le).trans ((by field_simp [hL_pos.ne', hδ0.ne'] :
        L * (1 * (1024 * C_LO * dLog K / (δ * L ^ 2) * vTail)) =
          1024 * C_LO * vTail * dLog K * (1 / δ) * (1 / L)) ▸ by gcongr)
  nlinarith [show 0 ≤ C_LO * vTail * dLog K * Real.exp (L / 2) by positivity,
    show (1 : ℝ) ≤ X ^ 2 by nlinarith]

private lemma explicit_sum_sub_prime_sum_le (K : Type) [Field K] [NumberField K]
    {a b c d L : ℝ} (ha0 : 0 < a) (hab : a < b) (hcd : c < d) (hd1 : d ≤ 1) (hL : 1 ≤ L) :
    0 ≤ rTrap K a b c d L - pTrap K a b c d L ∧ rTrap K a b c d L - pTrap K a b c d L ≤
      3 * (1 + 1 / (2 * Real.log 2)) * L ^ 2 * dLog K * Real.exp (L / 2) := by
  classical
  set x : ℝ := Real.exp L; have hx1 : 1 < x := Real.one_lt_exp_iff.mpr (by linarith)
  let p_fn : ℕ → ℝ := fun n ↦
    if Nat.Prime n then (NumberField.primeIdealNormCount K n : ℝ) * Real.log (n : ℝ) else 0
  have hprime_eq : pTrap K a b c d L =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, p_fn n * trapW a b c d (Real.log (n : ℝ) / L) := by
    rw [pTrap, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp [p_fn]; split_ifs <;> ring
  rw [finsum_re_rayClassLogDerivCoeff_mul_trapW_eq (K := K) (L := L) ha0 hab hcd hd1
    (by linarith), hprime_eq, ← Finset.sum_sub_distrib]
  have hterm_bd : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      0 ≤ (rayClassLogDerivCoeff (trivChar K) n).re * trapW a b c d (Real.log (n : ℝ) / L) -
          p_fn n * trapW a b c d (Real.log (n : ℝ) / L) ∧
      (rayClassLogDerivCoeff (trivChar K) n).re * trapW a b c d (Real.log (n : ℝ) / L) -
          p_fn n * trapW a b c d (Real.log (n : ℝ) / L) ≤
        TauCeti.primeVonMangoldtCoeff K Set.univ n - p_fn n := fun n _ ↦ by
    rw [NumberField.rayClassLogDerivCoeff_one_eq_primeVonMangoldtCoeff, Complex.ofReal_re,
      ← sub_mul]
    have hnn : 0 ≤ TauCeti.primeVonMangoldtCoeff K Set.univ n - p_fn n := by
      refine sub_nonneg.mpr ?_; dsimp only [p_fn]; split_ifs with hn
      · rw [NumberField.primeVonMangoldtCoeff_univ_prime K hn]
      · exact TauCeti.primeVonMangoldtCoeff_nonneg (K := K) Set.univ n
    exact ⟨mul_nonneg hnn (trapW_nonneg _ _ _ _ _),
      mul_le_of_le_one_right hnn (trapW_le_one _ _ _ _ _)⟩
  refine ⟨Finset.sum_nonneg fun n hn ↦ (hterm_bd n hn).1, ?_⟩
  have hpsi_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, TauCeti.primeVonMangoldtCoeff K Set.univ n =
      TauCeti.primePsi K Set.univ x := by
    rw [TauCeti.primePsi_eq_sum_range, Nat.range_succ_eq_Icc_zero,
      ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
      ArithmeticFunction.map_zero, zero_add, zero_add]
  have htheta_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, p_fn n =
      TauCeti.primeTheta K (TauCeti.higherDegreePrimes K)ᶜ x := by
    rw [show ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, p_fn n =
        ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (NumberField.primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) by rw [Finset.sum_filter],
      TauCeti.primeTheta_apply]; simp only [Set.indicator_apply]; rw [← Finset.sum_filter]
    set P := (TauCeti.primesLE K x).filter (fun v ↦ v ∈ (TauCeti.higherDegreePrimes K)ᶜ)
    have hmaps : ∀ v ∈ P,
        Ideal.absNorm v.asIdeal ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := fun v hv ↦ by
      obtain ⟨hvLE, hvc⟩ := Finset.mem_filter.mp hv
      have hp := not_not.mp (TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.not.mp hvc)
      rw [TauCeti.mem_normLE] at hvLE
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hvLE⟩, hp⟩
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun q : ℕ ↦ Real.log (q : ℝ))]
    refine Finset.sum_congr rfl fun q hq ↦ ?_; obtain ⟨hqIcc, hqp⟩ := Finset.mem_filter.mp hq
    have hfib_eq : P.filter (fun v ↦ Ideal.absNorm v.asIdeal = q) =
        (NumberField.finite_heightOneSpectrum_absNorm_eq K q).toFinset := by
      ext v; simp only [Finset.mem_filter, P, TauCeti.mem_normLE, Set.mem_compl_iff,
        TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm, not_not, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun hvq ↦ ⟨⟨hvq ▸ (Nat.cast_le.mpr
        (Finset.mem_Icc.mp hqIcc).2).trans (Nat.floor_le (by positivity)), hvq ▸ hqp⟩, hvq⟩⟩
    rw [Finset.sum_const, nsmul_eq_mul, hfib_eq,
      ← NumberField.primeIdealNormCount_eq_card_toFinset]
  have hsplit : TauCeti.primeTheta K Set.univ x =
      TauCeti.primeTheta K (TauCeti.higherDegreePrimes K)ᶜ x +
        TauCeti.primeTheta K (TauCeti.higherDegreePrimes K) x := by
    rw [← TauCeti.primeTheta_union disjoint_compl_left, compl_union_self]
  have hpp_bd : TauCeti.primePsi K Set.univ x - TauCeti.primeTheta K Set.univ x ≤
      (Module.finrank ℚ K : ℝ) / (2 * Real.log 2) * (Real.sqrt x * Real.log x ^ 2) := by
    simpa [TauCeti.primePsi_sub_primeTheta] using TauCeti.higherPrimePowerTheta_le K hx1.le
  have hhd_bd : TauCeti.primeTheta K (TauCeti.higherDegreePrimes K) x ≤
      (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x :=
    (TauCeti.primeTheta_le_primeCount_mul_log _ x).trans (mul_le_mul_of_nonneg_right
      (TauCeti.primeCount_higherDegreePrimes_le (K := K) x) (Real.log_nonneg hx1.le))
  have hsqrt_x : Real.sqrt x = Real.exp (L / 2) := by
    rw [show x = Real.exp (L / 2) ^ 2 by dsimp [x]; rw [← Real.exp_natCast_mul]; ring_nf,
      Real.sqrt_sq (Real.exp_pos (L / 2)).le]
  have hL_sq : L ≤ L ^ 2 := (by nlinarith); have hdeg := finrank_le_three_mul_max_log_discr K
  have hLK_nn := dLog_nonneg K; have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((rayClassLogDerivCoeff (trivChar K) n).re *
      trapW a b c d (Real.log (n : ℝ) / L) - p_fn n * trapW a b c d (Real.log (n : ℝ) / L)) ≤
      (Module.finrank ℚ K : ℝ) * (1 / (2 * Real.log 2)) * L ^ 2 * Real.exp (L / 2) +
        (Module.finrank ℚ K : ℝ) * L * Real.exp (L / 2) :=
    ((Finset.sum_le_sum fun n hn ↦ (hterm_bd n hn).2).trans_eq (by
      rw [Finset.sum_sub_distrib, hpsi_eq, htheta_eq]; linarith)).trans
      ((add_le_add hpp_bd hhd_bd).trans_eq (by rw [hsqrt_x, Real.log_exp]; ring))
  exact hsum1.trans ((by gcongr : _ ≤ 3 * dLog K * (1 / (2 * Real.log 2)) * L ^ 2 *
    Real.exp (L / 2) + 3 * dLog K * L ^ 2 * Real.exp (L / 2)).trans_eq (by ring))

private lemma prime_sum_trapW_error_le {K : Type} [Field K] [NumberField K]
    (hRH : NumberField.RiemannHypothesis K) {C_LO : ℝ} (hC_LO : 0 < C_LO)
    (hband : ∀ t : ℝ, (rayClassBandZeroCount (trivChar K) t 1 : ℝ) ≤ bandBd K C_LO t)
    (horigin : analyticOrderNatAt (rayClassHeckeL (trivChar K)) 0 ≤ Module.finrank ℚ K)
    (hleft : ∀ t : ℝ, ‖-(deriv (rayClassHeckeL (trivChar K))
      (-1 / 2 + (t : ℂ) * Complex.I) / rayClassHeckeL (trivChar K)
      (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤ bandBd K C_LO t)
    {a b c d L δ X : ℝ} (ha0 : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd1 : d ≤ 1)
    (hba : δ / 2 ≤ b - a) (hdc : δ / 2 ≤ d - c) (hδ0 : 0 < δ) (hX : 16 ≤ X)
    (hXL : X ≤ L) (hLX : L ≤ 2 * X) (hδ_exp : δ = Real.exp (-X / 2)) :
    |pTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| ≤
      (15000 * C_LO + 4096 * C_LO * vTail + 12 * (3 + 1 / (2 * Real.log 2)) + 6) *
        X ^ 2 * dLog K * Real.exp (L / 2) := by
  have hadm := isAdmissibleContourWeight_trapW ha0.le hab hbc hcd hd1
  set x : ℝ := Real.exp L; have hx1 : 1 < x := Real.one_lt_exp_iff.mpr (by linarith)
  have hL_pos : 0 < L := (by linarith); have hLK_nn := dLog_nonneg K
  obtain ⟨hsum, _, heq⟩ := heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.2.2.1
    K (GlobalNumberFields.Modulus.one K) 1 hadm hx1
  rw [Real.log_exp L] at hsum heq
  set z_zero : ℂ := ∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
    (analyticOrderNatAt (rayClassHeckeL (trivChar K)) ρ : ℂ) *
      bilatLaplace (trapW a b c d) (-ρ * (L : ℂ))) ρ
  set z_orig : ℂ := (analyticOrderNatAt (rayClassHeckeL (trivChar K)) 0 : ℂ) *
    bilatLaplace (trapW a b c d) 0
  set z_vert : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, vertTerm K a b c d L t
  have hre_diff : rTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re =
      (-(L : ℂ) * z_zero - (L : ℂ) * z_orig + (L : ℂ) * z_vert).re := by
    have h1 := congrArg (fun z : ℂ ↦ (L : ℂ) * z) heq
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL_pos.ne'), one_mul] at h1
    have hfin_re : (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
          (trapW a b c d (Real.log (n : ℝ) / L) : ℂ)).re = rTrap K a b c d L := by
      rw [finsum_rayClassLogDerivCoeff_mul_trapW_eq (K := K) ha0 hab hcd hd1 hL_pos,
        finsum_re_rayClassLogDerivCoeff_mul_trapW_eq (K := K) ha0 hab hcd hd1 hL_pos,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by simp
    simpa [hfin_re] using congrArg Complex.re (by
      rw [(by simpa [z_zero, z_orig, z_vert] using h1 :
        (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
          (trapW a b c d (Real.log (n : ℝ) / L) : ℂ)) =
          (L : ℂ) * (bilatLaplace (trapW a b c d) (-(L : ℂ)) - z_zero - z_orig + z_vert))]
      ring : (∑ᶠ n : ℕ, rayClassLogDerivCoeff (trivChar K) n *
          (trapW a b c d (Real.log (n : ℝ) / L) : ℂ)) -
        (L : ℂ) * bilatLaplace (trapW a b c d) (-(L : ℂ)) =
        -(L : ℂ) * z_zero - (L : ℂ) * z_orig + (L : ℂ) * z_vert)
  have hzero_bd := tsum_criticalStrip_zero_le hRH hC_LO hband ha0.le hab hbc hcd hd1 hba hdc
    hδ0 hX hXL hδ_exp hsum
  have hvert_bd := vertical_line_integral_le hC_LO hleft ha0.le hab hbc hcd hd1 hba hdc
    hδ0 hX hXL hδ_exp
  have horigin_bd : L * ‖z_orig‖ ≤ 6 * X ^ 2 * dLog K * Real.exp (L / 2) := by
    have hz_norm : ‖z_orig‖ ≤ 3 * dLog K := by
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul ((Nat.cast_le.mpr horigin).trans (finrank_le_three_mul_max_log_discr K))
        (by simpa using norm_bilatLaplace_trapW_le ha0.le hab hcd hd1 0) (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    have h1_exp : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
    have hX_sq : X ≤ X ^ 2 := (by nlinarith)
    exact ((mul_le_mul hLX hz_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
      (by gcongr : 6 * X * dLog K * 1 ≤ 6 * X ^ 2 * dLog K * Real.exp (L / 2))
  have hnorm_re : ∀ z : ℂ, |((L : ℂ) * z).re| ≤ L * ‖z‖ := fun z ↦
    (Complex.abs_re_le_norm _).trans_eq <| by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
  have hexpl_bd : |rTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| ≤
      (15000 * C_LO + 4096 * C_LO * vTail + 6) * X ^ 2 * dLog K * Real.exp (L / 2) := by
    have h12 : |(-(L : ℂ) * z_zero).re - ((L : ℂ) * z_orig).re| ≤
        L * ‖z_zero‖ + L * ‖z_orig‖ := by
      simpa [sub_eq_add_neg, neg_mul] using (abs_add_le _ _).trans
        (add_le_add (by simpa [neg_mul] using hnorm_re z_zero) (by simpa using hnorm_re z_orig))
    have hsum_tri : |rTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| ≤
        L * ‖z_zero‖ + L * ‖z_orig‖ + L * ‖z_vert‖ := by
      rw [hre_diff]; simp only [Complex.sub_re, Complex.add_re]
      exact (abs_add_le _ _).trans (add_le_add h12 (hnorm_re z_vert))
    exact (hsum_tri.trans (add_le_add (add_le_add hzero_bd horigin_bd) hvert_bd)).trans_eq (by ring)
  obtain ⟨hpp_nn, hpp_le⟩ := explicit_sum_sub_prime_sum_le K ha0 hab hcd hd1 (by linarith : 1 ≤ L)
  have hpp_bd' : 3 * (1 + 1 / (2 * Real.log 2)) * L ^ 2 * dLog K * Real.exp (L / 2) ≤
      12 * (3 + 1 / (2 * Real.log 2)) * X ^ 2 * dLog K * Real.exp (L / 2) := by
    have hL2 : L ^ 2 ≤ 4 * X ^ 2 := (by nlinarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
      (by linarith : 3 * (1 + 1 / (2 * Real.log 2)) ≤ 3 * (3 + 1 / (2 * Real.log 2)))
      hL2 (by positivity) (by positivity)) hLK_nn) (Real.exp_pos _).le).trans_eq (by ring)
  have htri : |pTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| ≤
      |rTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| +
        (rTrap K a b c d L - pTrap K a b c d L) :=
    (show |pTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| =
        |(rTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re) +
          -(rTrap K a b c d L - pTrap K a b c d L)| by ring_nf) ▸
      (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg hpp_nn])
  linarith [htri, hexpl_bd, hpp_le, hpp_bd']

end ExplicitFormulaBounds

/-! ### 5. Main Theorems: Quantitative Dyadic Prime-Ideal Window Estimate under RH -/

namespace NumberField

private noncomputable abbrev dSum (K : Type*) [Field K] [NumberField K] (X : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
    (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) * dyadicLogWindow X (Real.log (q : ℝ))

private lemma sum_dWin_trap_cmp {K : Type} [Field K] [NumberField K] (s : Finset ℕ)
    (hs : ∀ q ∈ s, 1 ≤ q) (f g : ℕ → ℝ) (hfg : ∀ q ∈ s, f q ≤ g q) :
    ∑ q ∈ s, (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) * f q ≤
      ∑ q ∈ s, (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) * g q :=
  Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (hfg q hq)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr (hs q hq))))

private lemma two_exp_neg_mul_le {X L C_E L_K : ℝ} (hCE : 0 ≤ C_E) (hLK : 0 ≤ L_K)
    (hLX : L ≤ X + 1) : 2 * Real.exp (-X) * (C_E * X ^ 2 * L_K * Real.exp (L / 2)) ≤
      2 * Real.exp 1 * C_E * X ^ 2 * L_K * Real.exp (-X / 2) :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by linarith :
    L / 2 ≤ 1 + X / 2)).trans_eq (Real.exp_add _ _)) (by positivity)) (by positivity)).trans_eq
    (by rw [← show Real.exp (-X) * Real.exp (X / 2) = Real.exp (-X / 2) by
      rw [← Real.exp_add]; ring_nf]; ring)

private lemma dyadicWindow_small_X_le {K : Type} [Field K] [NumberField K] {X : ℝ} (hX1 : 1 < X)
    (hX16 : X < 16) : |dSum K X - 1| ≤ (96 * Real.exp 16 + 1) * Real.exp 8 *
      X ^ 2 * max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (-X / 2) := by
  let L_K : ℝ := max (Real.log |(NumberField.discr K : ℝ)|) 1
  have hLK1 : 1 ≤ L_K := le_max_right _ _
  have hS_nn : 0 ≤ dSum K X := Finset.sum_nonneg fun q hq ↦ mul_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp
    (Finset.mem_filter.mp hq).1).1))) (dyadicLogWindow_nonneg _ _)
  have hS_le : dSum K X ≤ 96 * Real.exp 16 * L_K := by
    have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
        (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) *
          dyadicLogWindow X (Real.log (q : ℝ)) ≤ 96 * L_K := fun q hq ↦ by
      obtain ⟨hqIcc, hqp⟩ := Finset.mem_filter.mp hq
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hqIcc).1
      have hcnt : (primeIdealNormCount K q : ℝ) ≤ 3 * L_K := (Nat.cast_le.mpr
        (primeIdealNormCount_prime_le_finrank K hqp)).trans (finrank_le_three_mul_max_log_discr K)
      have hlogq : Real.log (q : ℝ) ≤ 16 := ((Real.log_le_log (by linarith) ((Nat.cast_le.mpr
        (Finset.mem_Icc.mp hqIcc).2).trans (Nat.floor_le (Real.exp_pos X).le))).trans_eq
        (Real.log_exp X)).trans hX16.le
      have hwin : dyadicLogWindow X (Real.log (q : ℝ)) ≤ 2 := (dyadicLogWindow_le X _).trans
        (by linarith [Real.exp_le_one_iff.mpr (by linarith : -X ≤ 0)])
      exact (mul_le_mul (mul_le_mul hcnt hlogq (Real.log_nonneg hq1) (by positivity)) hwin
        (dyadicLogWindow_nonneg _ _) (by positivity)).trans_eq (by ring)
    have hcard : (((Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime).card : ℝ) ≤ Real.exp 16 :=
      ((Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))).trans
        (Nat.floor_le (Real.exp_pos X).le)).trans (Real.exp_le_exp.mpr hX16.le)
    refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have habs : |dSum K X - 1| ≤ (96 * Real.exp 16 + 1) * 1 * 1 * L_K := by
    have := Real.exp_pos 16
    simpa using (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ :
      |dSum K X - 1| ≤ (96 * Real.exp 16 + 1) * L_K)
  have hexp8 : 1 ≤ Real.exp 8 * Real.exp (-X / 2) :=
    (Real.exp_add 8 (-X / 2)).symm ▸ Real.one_le_exp (by linarith)
  have hX2 : 1 ≤ X ^ 2 := (by nlinarith)
  have hfac : (96 * Real.exp 16 + 1) * 1 * 1 * L_K ≤
      (96 * Real.exp 16 + 1) * (Real.exp 8 * Real.exp (-X / 2)) * X ^ 2 * L_K := by
    have : 0 ≤ L_K := zero_le_one.trans hLK1; gcongr
  exact (habs.trans hfac).trans_eq (by dsimp [L_K]; ring)

private lemma exp_small_pos_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 7) :
    Real.exp t ≤ 1 + 2 * t := by
  have hlog := Real.log_le_sub_one_of_pos (Real.exp_pos (-t))
  rw [Real.log_exp, Real.exp_neg] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (Real.exp_pos t).le
  rw [mul_sub, mul_inv_cancel₀ (Real.exp_pos t).ne', mul_one] at hmul
  have h2 : Real.exp t ≤ 2 := (Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9] :
    t ≤ Real.log 2)).trans_eq (Real.exp_log zero_lt_two)
  nlinarith

private lemma exp_neg_half_mul_le {X : ℝ} (hX16 : 16 ≤ X) :
    Real.exp (-X / 2) * X ≤ 1 / 7 := by
  have hexp3 : (19 : ℝ) ≤ Real.exp 3 := ((by norm_num : (19 : ℝ) ≤ (2.7 : ℝ) ^ 3).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3 :
      (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3)).trans_eq (by rw [← Real.exp_natCast_mul]; norm_num)
  have h_half : 7 * X ≤ Real.exp (X / 2) :=
    (by linarith : 7 * X ≤ 19 * ((3 / 8 : ℝ) * X)).trans ((mul_le_mul hexp3
      ((by linarith : (3 / 8 : ℝ) * X ≤ X / 2 - 3 + 1).trans (Real.add_one_le_exp _))
      (by positivity) (by positivity)).trans_eq (by rw [← Real.exp_add]; ring_nf))
  rw [show -X / 2 = -(X / 2) by ring, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

private lemma dyadicWindow_large_X_lower {K : Type} [Field K] [NumberField K] {C_E X : ℝ}
    (hCE : 0 ≤ C_E) (hX16 : 16 ≤ X)
    (herr1 : ∀ {a b c d : ℝ}, 0 < a → a < b → b < c → c < d → d ≤ 1 →
      Real.exp (-X / 2) / 2 ≤ b - a → Real.exp (-X / 2) / 2 ≤ d - c →
      |pTrap K a b c d X - X * (bilatLaplace (trapW a b c d) (-(X : ℂ))).re| ≤
        C_E * X ^ 2 * max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (X / 2)) :
    1 - (2 * Real.exp 1 * C_E + 6) * X ^ 2 * max (Real.log |(NumberField.discr K : ℝ)|) 1 *
      Real.exp (-X / 2) ≤ dSum K X := by
  set δ : ℝ := Real.exp (-X / 2); have hδ0 : 0 < δ := Real.exp_pos _
  have hδX := exp_neg_half_mul_le hX16
  let L_K : ℝ := max (Real.log |(NumberField.discr K : ℝ)|) 1
  have hLK1 : 1 ≤ L_K := le_max_right _ _; have hLK_nn : 0 ≤ L_K := zero_le_one.trans hLK1
  set a₁ : ℝ := 1 - Real.log 2 / X; set b₁ : ℝ := a₁ + δ; set c₁ : ℝ := 1 - δ
  have ha1_pos : 0 < a₁ :=
    sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith [Real.log_two_lt_d9]))
  have ha1b1 : a₁ < b₁ := by dsimp [b₁]; linarith
  have hb1c1 : b₁ < c₁ := by
    have := (lt_div_iff₀ (by linarith : 0 < X)).mpr
      (by linarith [Real.log_two_gt_d9] : 2 * δ * X < Real.log 2)
    dsimp [b₁, a₁, c₁]; linarith
  have hc1d1 : c₁ < 1 := by dsimp [c₁]; linarith
  have herr := herr1 ha1_pos ha1b1 hb1c1 hc1d1 le_rfl (by dsimp [b₁, δ]; linarith)
    (by dsimp [c₁, δ]; linarith)
  have hX0 : X ≠ 0 := (by linarith)
  have hmain1 : 1 - 4 * X * δ ≤
      2 * Real.exp (-X) * (X * (bilatLaplace (trapW a₁ b₁ c₁ 1) (-(X : ℂ))).re) := by
    have hle := le_mul_re_bilatLaplace_trapW_neg ha1b1 hb1c1 hc1d1 (by linarith : 0 < X)
    rw [show X * c₁ = X - δ * X by dsimp [c₁]; ring, show X * b₁ = X - Real.log 2 + δ * X by
      dsimp [b₁, a₁]; rw [mul_add, mul_sub, mul_one, mul_div_cancel₀ _ hX0]; ring,
      Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log zero_lt_two] at hle
    have hlo : 1 - δ * X ≤ Real.exp (-δ * X) := by
      rw [show -δ * X = -(δ * X) by ring]; linarith [Real.add_one_le_exp (-(δ * X))]
    have hhi := exp_small_pos_le (by positivity) hδX
    have hcomb : 2 * Real.exp (-X) * (Real.exp X / Real.exp (δ * X) -
        Real.exp X / 2 * Real.exp (δ * X)) = 2 * Real.exp (-δ * X) - Real.exp (δ * X) := by
      rw [show -δ * X = -(δ * X) by ring, Real.exp_neg (δ * X)]
      linear_combination (2 * (Real.exp (δ * X))⁻¹ - Real.exp (δ * X)) * exp_neg_mul_exp X
    linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.exp (-X))]
  have hS_lower : 2 * Real.exp (-X) * pTrap K a₁ b₁ c₁ 1 X ≤ dSum K X := by
    rw [pTrap, Finset.mul_sum]
    simp_rw [show ∀ q : ℕ, 2 * Real.exp (-X) * ((primeIdealNormCount K q : ℝ) *
        Real.log (q : ℝ) * trapW a₁ b₁ c₁ 1 (Real.log (q : ℝ) / X)) =
        (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) *
          (2 * Real.exp (-X) * trapW a₁ b₁ c₁ 1 (Real.log (q : ℝ) / X)) by intro; ring]
    refine sum_dWin_trap_cmp (K := K) ((Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime)
      (fun q hq ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1) _ _ fun q _ ↦ ?_
    by_cases hmem : Real.log (q : ℝ) ∈ Set.Ioc (X - Real.log 2) X
    · rw [dyadicLogWindow_of_mem hmem]
      exact mul_le_of_le_one_right (by positivity) (trapW_le_one _ _ _ _ _)
    · rw [dyadicLogWindow_of_notMem hmem]; rcases not_and_or.mp hmem with hle | hgt
      · push Not at hle; rw [trapW_eq_zero_of_le ha1b1 (by
          rw [div_le_iff₀ (by linarith), show a₁ * X = X - Real.log 2 by
            dsimp [a₁]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hX0]]; exact hle), mul_zero]
      · push Not at hgt; rw [trapW_eq_zero_of_ge hc1d1 (by
          rw [le_div_iff₀ (by linarith)]; linarith), mul_zero]
  have herr1_mul := (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp herr).2 (by
    positivity : 0 ≤ 2 * Real.exp (-X))).trans (two_exp_neg_mul_le hCE hLK_nn (by linarith))
  nlinarith [mul_le_mul (by nlinarith : X ≤ X ^ 2) hLK1 zero_le_one (by positivity)]

private lemma dyadicWindow_large_X_upper {K : Type} [Field K] [NumberField K] {C_E X : ℝ}
    (hCE : 0 ≤ C_E) (hX16 : 16 ≤ X)
    (herr2 : ∀ {a b c d L : ℝ}, 0 < a → a < b → b < c → c < d → d ≤ 1 →
      Real.exp (-X / 2) / 2 ≤ b - a → Real.exp (-X / 2) / 2 ≤ d - c →
      X ≤ L → L ≤ 2 * X →
      |pTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| ≤
        C_E * X ^ 2 * max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (L / 2)) :
    dSum K X ≤ 1 + (2 * Real.exp 1 * C_E + 6) * X ^ 2 *
      max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (-X / 2) := by
  set δ : ℝ := Real.exp (-X / 2); have hδ0 : 0 < δ := Real.exp_pos _
  have hδX := exp_neg_half_mul_le hX16
  have hδ_small : δ ≤ 1 / 112 := by
    have := mul_le_mul_of_nonneg_left hX16 hδ0.le; rw [le_div_iff₀ (by norm_num)]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L_K : ℝ := max (Real.log |(NumberField.discr K : ℝ)|) 1
  have hLK1 : 1 ≤ L_K := le_max_right _ _; have hLK_nn : 0 ≤ L_K := zero_le_one.trans hLK1
  set L₂ : ℝ := X * (1 + δ); set b₂ : ℝ := (X - Real.log 2) / L₂
  set a₂ : ℝ := b₂ - δ; set c₂ : ℝ := 1 / (1 + δ)
  have hL₂_lo : X ≤ L₂ := by dsimp [L₂]; nlinarith
  have hL₂_hi : L₂ ≤ 2 * X := by dsimp [L₂]; nlinarith
  have ha2_pos : 0 < a₂ := by
    have hb2 : (5 / 8 : ℝ) ≤ b₂ :=
      (le_div_iff₀ (by positivity)).mpr (by dsimp [L₂]; nlinarith [Real.log_two_lt_d9])
    linarith
  have ha2b2 : a₂ < b₂ := by dsimp [a₂]; linarith
  have hb2c2 : b₂ < c₂ := by
    dsimp [b₂, c₂, L₂]; exact (div_lt_div_of_pos_right (by linarith) (by positivity)).trans_eq
      ((div_mul_cancel_left₀ (by linarith : X ≠ 0) _).trans (inv_eq_one_div _))
  have hc2d2 : c₂ < 1 := by dsimp [c₂]; rw [div_lt_one (by linarith)]; linarith
  have hdc2 : δ / 2 ≤ 1 - c₂ := by
    dsimp [c₂]; rw [show 1 - 1 / (1 + δ) = δ / (1 + δ) by field_simp; ring]
    exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have herr := herr2 ha2_pos ha2b2 hb2c2 hc2d2 le_rfl (by dsimp [a₂, δ]; linarith) hdc2
    hL₂_lo hL₂_hi
  have hmain2 : 2 * Real.exp (-X) * (L₂ * (bilatLaplace (trapW a₂ b₂ c₂ 1) (-(L₂ : ℂ))).re) ≤
      1 + 6 * X * δ := by
    have hle := mul_re_bilatLaplace_trapW_neg_le ha2b2 hb2c2 hc2d2 (by linarith : 0 < L₂)
    have hL2_a2 : X - Real.log 2 - 2 * (δ * X) ≤ L₂ * a₂ := by
      rw [show L₂ * a₂ = L₂ * b₂ - L₂ * δ by dsimp [a₂]; ring,
        mul_div_cancel₀ _ (by linarith : L₂ ≠ 0)]; nlinarith
    have hexp_lo : Real.exp X / 2 * Real.exp (-2 * (δ * X)) ≤ Real.exp (L₂ * a₂) := by
      rw [show Real.exp X / 2 * Real.exp (-2 * (δ * X)) = Real.exp (X - Real.log 2 - 2 * (δ * X))
        by rw [Real.exp_sub, Real.exp_sub, Real.exp_log zero_lt_two,
          show -2 * (δ * X) = -(2 * (δ * X)) by ring, Real.exp_neg, ← div_eq_mul_inv]]
      exact Real.exp_le_exp.mpr hL2_a2
    have h1 := exp_small_pos_le (by positivity : 0 ≤ δ * X) hδX
    have h2 : 1 - 2 * (δ * X) ≤ Real.exp (-2 * (δ * X)) := by
      linarith [Real.add_one_le_exp (-2 * (δ * X))]
    have hcomb : 2 * Real.exp (-X) * (Real.exp X * Real.exp (δ * X) - Real.exp X / 2 *
        Real.exp (-2 * (δ * X))) = 2 * Real.exp (δ * X) - Real.exp (-2 * (δ * X)) := by
      linear_combination (2 * Real.exp (δ * X) - Real.exp (-2 * (δ * X))) * exp_neg_mul_exp X
    rw [show L₂ * 1 = X + δ * X by dsimp [L₂]; ring, Real.exp_add] at hle
    linarith [mul_le_mul_of_nonneg_left (by linarith :
      L₂ * (bilatLaplace (trapW a₂ b₂ c₂ 1) (-(L₂ : ℂ))).re ≤
        Real.exp X * Real.exp (δ * X) - Real.exp X / 2 * Real.exp (-2 * (δ * X)))
      (by positivity : 0 ≤ 2 * Real.exp (-X))]
  have hS_upper : dSum K X ≤ 2 * Real.exp (-X) * pTrap K a₂ b₂ c₂ 1 L₂ := by
    have hcmp := sum_dWin_trap_cmp (K := K) ((Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime)
      (fun q hq ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
      (fun q ↦ dyadicLogWindow X (Real.log (q : ℝ)))
      (fun q ↦ 2 * Real.exp (-X) * trapW a₂ b₂ c₂ 1 (Real.log (q : ℝ) / L₂))
      fun q _ ↦ by
        by_cases hmem : Real.log (q : ℝ) ∈ Set.Ioc (X - Real.log 2) X
        · rw [dyadicLogWindow_of_mem hmem, trapW_eq_one_of_mem ha2b2 hc2d2
            ⟨div_le_div_of_nonneg_right hmem.1.le (by linarith), by
              dsimp [c₂, L₂]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
              exact (mul_le_mul_of_nonneg_right hmem.2 (by positivity)).trans_eq (by ring)⟩,
            mul_one]
        · rw [dyadicLogWindow_of_notMem hmem]
          exact mul_nonneg (by positivity) (trapW_nonneg _ _ _ _ _)
    refine (hcmp.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_Icc.mp
        (Finset.mem_filter.mp hq).1).2.trans (Nat.floor_mono (Real.exp_le_exp.mpr hL₂_lo))⟩,
        (Finset.mem_filter.mp hq).2⟩) fun q hq _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp
          (Finset.mem_filter.mp hq).1).1))) (mul_nonneg (by positivity)
          (trapW_nonneg _ _ _ _ _)))).trans_eq ?_
    rw [pTrap, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have herr2_mul := (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp herr).1 (by
    positivity : 0 ≤ 2 * Real.exp (-X))).trans (two_exp_neg_mul_le hCE hLK_nn
    (by dsimp [L₂]; linarith))
  nlinarith [mul_le_mul (by nlinarith : X ≤ X ^ 2) hLK1 zero_le_one (by positivity)]

/-- **Quantitative dyadic prime-ideal window estimate under the Dedekind Riemann Hypothesis**:
there exists an absolute constant `C > 0` such that for every number field `K` satisfying
`NumberField.RiemannHypothesis K` and every `X > 1`,
$$\left|\sum_{q} \pi_K^{\mathrm{norm}}(q) \log q \cdot h_X(\log q) - 1\right|
  \le C X^2 \max(\log |d_K|, 1) e^{-X/2}.$$ -/
theorem exists_sum_primeIdealNormCount_dyadicWindow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
      NumberField.RiemannHypothesis K → ∀ X : ℝ, 1 < X →
        |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
            (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) *
              dyadicLogWindow X (Real.log (q : ℝ))) - 1| ≤
          C * X ^ 2 * max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (-X / 2) := by
  obtain ⟨_, _, C_LO, hC_LO, hLO⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.1
  have hvt := vTail_nonneg; have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_small : ℝ := (96 * Real.exp 16 + 1) * Real.exp 8
  let C_E : ℝ := 15000 * C_LO + 4096 * C_LO * vTail + 12 * (3 + 1 / (2 * Real.log 2)) + 6
  have hCE_nn : 0 ≤ C_E := (by positivity); let C_large : ℝ := 2 * Real.exp 1 * C_E + 6
  refine ⟨max C_small C_large, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun K _ _ hRH X hX ↦ ?_⟩
  change |dSum K X - 1| ≤ max C_small C_large * X ^ 2 *
    max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (-X / 2)
  let L_K : ℝ := max (Real.log |(NumberField.discr K : ℝ)|) 1
  have hfac_nn : 0 ≤ X ^ 2 * L_K * Real.exp (-X / 2) := mul_nonneg
    (mul_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_right _ _))) (Real.exp_pos _).le
  rcases lt_or_ge X 16 with hlt | hge
  · refine (dyadicWindow_small_X_le hX hlt).trans ?_
    change C_small * X ^ 2 * L_K * Real.exp (-X / 2) ≤
      max C_small C_large * X ^ 2 * L_K * Real.exp (-X / 2)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C_small C_large) hfac_nn
  · obtain ⟨hband, hleft_all, _⟩ := hLO K (GlobalNumberFields.Modulus.one K)
    obtain ⟨_, horigin, hleft⟩ := hleft_all 1
    have herr_gen : ∀ {a b c d L : ℝ}, 0 < a → a < b → b < c → c < d → d ≤ 1 →
        Real.exp (-X / 2) / 2 ≤ b - a → Real.exp (-X / 2) / 2 ≤ d - c →
        X ≤ L → L ≤ 2 * X →
        |pTrap K a b c d L - L * (bilatLaplace (trapW a b c d) (-(L : ℂ))).re| ≤
          C_E * X ^ 2 * L_K * Real.exp (L / 2) :=
      fun {a b c d L} ha0 hab hbc hcd hd1 hba hdc hXL hLX ↦ prime_sum_trapW_error_le hRH
        hC_LO (hband 1) horigin hleft ha0 hab hbc hcd hd1 hba hdc (Real.exp_pos _) hge hXL hLX rfl
    have hlo := dyadicWindow_large_X_lower (K := K) hCE_nn hge fun hab0 hab hbc hcd hd1 hba hdc ↦
      herr_gen hab0 hab hbc hcd hd1 hba hdc le_rfl (by linarith)
    have hhi := dyadicWindow_large_X_upper (K := K) hCE_nn hge herr_gen
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ : |dSum K X - 1| ≤
      C_large * X ^ 2 * L_K * Real.exp (-X / 2)).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right C_small C_large)
          hfac_nn)

private lemma heightOneSpectrum_rat_eq_singleton {q : ℕ} (hq : Nat.Prime q) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ),
      {w : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm w.asIdeal = q} = {v} := by
  obtain ⟨v, hv⟩ := _root_.Rat.HeightOneSpectrum.exists_absNorm_eq hq
  refine ⟨v, ?_⟩; ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hv⟩
  have hgen : _root_.Rat.HeightOneSpectrum.natGenerator w =
      _root_.Rat.HeightOneSpectrum.natGenerator v := by
    rw [← _root_.Rat.HeightOneSpectrum.absNorm_asIdeal w,
      ← _root_.Rat.HeightOneSpectrum.absNorm_asIdeal v, hw, hv]
  exact _root_.Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hgen)

end NumberField

namespace Rat

/-- **Dyadic rational prime window estimate under RH**: specialization of
`NumberField.exists_sum_primeIdealNormCount_dyadicWindow_le` to `K = ℚ`. -/
theorem exists_sum_log_prime_dyadicWindow_le :
    ∃ C : ℝ, 0 < C ∧ (_root_.RiemannHypothesis → ∀ X : ℝ, 1 < X →
      |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
          Real.log (q : ℝ) * NumberField.dyadicLogWindow X (Real.log (q : ℝ))) - 1| ≤
        C * X ^ 2 * Real.exp (-X / 2)) := by
  obtain ⟨C, hC, hmain⟩ := NumberField.exists_sum_primeIdealNormCount_dyadicWindow_le
  refine ⟨C, hC, fun hRH X hX ↦ ?_⟩
  have hK := hmain ℚ (NumberField.riemannHypothesis_rat_iff.mpr hRH) X hX
  simp only [NumberField.discr_rat, Int.cast_one, abs_one, Real.log_one, max_eq_right zero_le_one,
    mul_one] at hK
  refine le_trans (le_of_eq ?_) hK; congr 2; refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨v, hset⟩ := NumberField.heightOneSpectrum_rat_eq_singleton (Finset.mem_filter.mp hq).2
  rw [NumberField.primeIdealNormCount_def, hset, Set.ncard_singleton, Nat.cast_one, one_mul]

end Rat

/-! ### 6. Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

namespace NumberField

/-- Over `ℚ`, `primeIdealNormCount ℚ q` is `1` if `q` is prime and `0` otherwise. -/
theorem primeIdealNormCount_rat (q : ℕ) :
    primeIdealNormCount ℚ q = if Nat.Prime q then 1 else 0 := by
  split_ifs with hq
  · obtain ⟨v, hset⟩ := heightOneSpectrum_rat_eq_singleton hq
    rw [primeIdealNormCount_def, hset, Set.ncard_singleton]
  · have hset : {w : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm w.asIdeal = q} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hw; have hp := _root_.Rat.HeightOneSpectrum.prime_natGenerator w
      rw [← _root_.Rat.HeightOneSpectrum.absNorm_asIdeal w, hw] at hp; exact hq hp
    rw [primeIdealNormCount_def, hset, Set.ncard_empty]

/-- Base-case witness over `ℚ`: `primeIdealNormCount ℚ 2 = 1`. -/
@[simp] theorem primeIdealNormCount_rat_two : primeIdealNormCount ℚ 2 = 1 := by
  rw [primeIdealNormCount_rat]; decide
/-- Base-case witness over `ℚ`: `primeIdealNormCount ℚ 3 = 1`. -/
@[simp] theorem primeIdealNormCount_rat_three : primeIdealNormCount ℚ 3 = 1 := by
  rw [primeIdealNormCount_rat]; decide
/-- Composite-norm vanishing witness over `ℚ`: `primeIdealNormCount ℚ 4 = 0`. -/
@[simp] theorem primeIdealNormCount_rat_four : primeIdealNormCount ℚ 4 = 0 := by
  rw [primeIdealNormCount_rat]; decide

/-- Boundary sharpness at `X = 0`: for every number field `K`, the dyadic prime sum vanishes at
`X = 0` so `|S(K, 0) - 1| = 1`, whereas the error bound vanishes at `X = 0`. -/
theorem abs_sum_primeIdealNormCount_zero_sub_one (K : Type*) [Field K] [NumberField K] :
    |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp 0⌋₊).filter Nat.Prime,
        (primeIdealNormCount K q : ℝ) * Real.log (q : ℝ) *
          dyadicLogWindow 0 (Real.log (q : ℝ))) - 1| = 1 := by
  rw [show (Finset.Icc 1 ⌊Real.exp 0⌋₊).filter Nat.Prime = ∅ by
    rw [Real.exp_zero, Nat.floor_one, Finset.Icc_self, Finset.filter_singleton]
    simp [Nat.not_prime_one]]; simp

/-- Sharpness of `1 < X`: for every `C : ℝ`, there exists `0 < X` where the dyadic window
inequality fails over `ℚ`. -/
theorem exists_pos_not_abs_sum_primeIdealNormCount_rat_le (C : ℝ) :
    ∃ X : ℝ, 0 < X ∧
      ¬ (|(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
            (primeIdealNormCount ℚ q : ℝ) * Real.log (q : ℝ) *
              dyadicLogWindow X (Real.log (q : ℝ))) - 1| ≤
          C * X ^ 2 * max (Real.log |(NumberField.discr ℚ : ℝ)|) 1 * Real.exp (-X / 2)) := by
  set X : ℝ := 1 / (max |C| 1 + 1); have hX0 : 0 < X := (by positivity)
  refine ⟨X, hX0, fun hle ↦ ?_⟩
  have h1 := Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num)
    (by linarith [le_max_right |C| 1] : 2 ≤ max |C| 1 + 1))
  have hexp_lt : Real.exp X < 2 := by
    have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
  have hfl : ⌊Real.exp X⌋₊ = 1 := (Nat.floor_eq_iff (Real.exp_pos X).le).mpr
    ⟨by simpa using Real.one_le_exp (by positivity), by norm_num; linarith⟩
  rw [show (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime = ∅ by
    rw [hfl, Finset.Icc_self, Finset.filter_singleton]; simp [Nat.not_prime_one],
    Finset.sum_empty, zero_sub, abs_neg, abs_one] at hle
  simp only [discr_rat, Int.cast_one, abs_one, Real.log_one, max_eq_right zero_le_one, mul_one]
    at hle
  have h1' : C * X ^ 2 * Real.exp (-X / 2) ≤ |C| * X ^ 2 := (le_total 0 C).elim
    (fun _ ↦ (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (by linarith))).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg X)))
    fun hC0 ↦ (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0 (sq_nonneg X))
      (Real.exp_nonneg _)).trans (by positivity)
  have h2 : |C| * X ^ 2 < 1 := by
    dsimp [X]; rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    nlinarith [le_max_left |C| 1, le_max_right |C| 1]
  linarith

/-- Quantitative separation witness over `ℚ` at `X = 2`: the dyadic prime sum equals
`2 * Real.log 35 / Real.exp 2 < 1`, so its distance to `1` is strictly positive while
`Real.log |(NumberField.discr ℚ : ℝ)| = 0`. -/
theorem not_abs_sum_primeIdealNormCount_rat_two_le_log_discr (C : ℝ) :
    ¬ (|(∑ q ∈ (Finset.Icc 1 ⌊Real.exp 2⌋₊).filter Nat.Prime,
          (primeIdealNormCount ℚ q : ℝ) * Real.log (q : ℝ) *
            dyadicLogWindow 2 (Real.log (q : ℝ))) - 1| ≤
        C * (2 : ℝ) ^ 2 * Real.log |(NumberField.discr ℚ : ℝ)| * Real.exp (-2 / 2)) := by
  simp only [discr_rat, Int.cast_one, abs_one, Real.log_one, mul_zero, zero_mul]; intro hle
  have hsub1 : (∑ q ∈ (Finset.Icc 1 ⌊Real.exp 2⌋₊).filter Nat.Prime,
      (primeIdealNormCount ℚ q : ℝ) * Real.log (q : ℝ) *
        dyadicLogWindow 2 (Real.log (q : ℝ))) = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  have hexp2_gt : 7.38 < Real.exp 2 := by have := exp_one_mul_self; nlinarith [Real.exp_one_gt_d9]
  have hexp2_hi : Real.exp 2 < 8 := by
    have := exp_one_mul_self; nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hfl : ⌊Real.exp 2⌋₊ = 7 :=
    (Nat.floor_eq_iff (Real.exp_pos 2).le).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hwin_out (q : ℝ) (hq0 : 0 < q) (hq : q ≤ 3) : dyadicLogWindow 2 (Real.log q) = 0 :=
    dyadicLogWindow_of_notMem fun h ↦ by
      have := Real.exp_lt_exp.mpr h.1
      rw [Real.exp_sub, Real.exp_log zero_lt_two, Real.exp_log hq0] at this; linarith
  have hwin_mem : ∀ q : ℝ, 4 ≤ q → q ≤ 7 →
      dyadicLogWindow 2 (Real.log q) = 2 * Real.exp (-2) := fun q hq4 hq7 ↦
    dyadicLogWindow_of_mem ⟨by
      have := Real.log_lt_log (by positivity) (by linarith : Real.exp 2 / 2 < q)
      rwa [Real.log_div (Real.exp_pos 2).ne' two_ne_zero, Real.log_exp] at this,
      (Real.log_le_log (by positivity) (by linarith)).trans_eq (Real.log_exp 2)⟩
  rw [hfl, show (Finset.Icc 1 7).filter Nat.Prime = insert 2 (insert 3 ({5, 7} : Finset ℕ)) by
    decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), primeIdealNormCount_rat_two, primeIdealNormCount_rat_three,
    primeIdealNormCount_rat 5, primeIdealNormCount_rat 7,
    show (if Nat.Prime 5 then (1 : ℕ) else 0) = 1 by decide,
    show (if Nat.Prime 7 then (1 : ℕ) else 0) = 1 by decide] at hsub1
  norm_num only [Nat.cast_one, one_mul] at hsub1
  rw [hwin_out 2 (by norm_num) (by norm_num), hwin_out 3 (by norm_num) (by norm_num),
    hwin_mem 5 (by norm_num) (by norm_num), hwin_mem 7 (by norm_num) (by norm_num)] at hsub1
  have hmul : ∀ u : ℝ, u * (2 * Real.exp (-2)) * Real.exp 2 = 2 * u := fun u ↦ by
    linear_combination 2 * u * exp_neg_mul_exp 2
  have hlog_eq := congrArg (· * Real.exp 2) hsub1
  simp only [add_mul, mul_zero, zero_add, hmul, one_mul] at hlog_eq
  have hlog35 : Real.log 5 + Real.log 7 < 3.6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), show (5 : ℝ) * 7 = 2 ^ 5 * (35 / 32) by
      norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have hrem : Real.log (35 / 32) ≤ 3 / 32 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    push_cast; linarith [Real.log_two_lt_d9]
  linarith

/-- Sharpness of `max (Real.log |(NumberField.discr K : ℝ)|) 1`: without the `max · 1` floor,
for every `C : ℝ` there exists `X > 1` (`X = 2`) where the inequality fails over `ℚ`. -/
theorem exists_gt_one_not_abs_sum_primeIdealNormCount_rat_le_log_discr (C : ℝ) :
    ∃ X : ℝ, 1 < X ∧
      ¬ (|(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
            (primeIdealNormCount ℚ q : ℝ) * Real.log (q : ℝ) *
              dyadicLogWindow X (Real.log (q : ℝ))) - 1| ≤
          C * X ^ 2 * Real.log |(NumberField.discr ℚ : ℝ)| * Real.exp (-X / 2)) :=
  ⟨2, one_lt_two, not_abs_sum_primeIdealNormCount_rat_two_le_log_discr C⟩

end NumberField
