module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
import PaperLib.NumberTheory.LSeries.KlingenSiegel.HilbertEisensteinLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
import TauCeti.NumberTheory.LSeries.Conjugate
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# The Klingen–Siegel Theorem at Positive Even and Negative Odd Integers

This module proves unconditionally under standard Lean axioms the Klingen–Siegel rationality
theorem for Dedekind zeta values of totally real number fields at positive even integers `2m`
(`m ≥ 1`), derives its global meromorphic-continuation counterpart and its functional-equation
consequence that `ζ_K(1 - 2m)` is a nonzero rational number, and establishes Euler's base case over
`ℚ` together with sharpness results at `m = 0` and for fields possessing at least one complex
archimedean place.

## Main declarations

* `NumberField.exists_rat_pos_dedekindZeta_two_mul`: the Klingen–Siegel rationality theorem for a
  totally real number field `K` of degree `d = [K: ℚ]` and integer `m ≥ 1`: there exists `q: ℚ`
  with `0 < q` such that `NumberField.dedekindZeta K (2 * m) = q * π ^ (2 * m * d) / √|discr K|`.
* `NumberField.exists_rat_pos_dedekindZetaC_two_mul`: restatement of the positive-even
  Klingen–Siegel identity for the meromorphic continuation `TauCeti.LFunctions.dedekindZetaC K`.
* `NumberField.exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul`: deduction via the completed
  Dedekind zeta functional equation and Euler's Gamma reflection formula that
  `TauCeti.LFunctions.dedekindZetaC K (1 - 2 * m)` is a nonzero rational number whenever `K` is
  totally real and `1 ≤ m`.
* `NumberField.exists_rat_pos_dedekindZeta_two_mul_rat`: Euler's base case over `ℚ`.
* `NumberField.not_exists_rat_pos_dedekindZetaC_two_mul_zero`,
  `NumberField.dedekindZetaC_one_sub_two_mul_eq_zero_of_nrComplexPlaces_pos`: sharpness results
  showing failure at `m = 0` for every totally real field and vanishing of `ζ_K(1 - 2m)` whenever
  `1 ≤ nrComplexPlaces K`.

*
  (; H. Klingen, *Math. Ann.* 145, 1962, 265–272, Satz 1;
  C. L. Siegel, *Nachr. Akad. Wiss. Göttingen, II. Math.-Phys. Kl.* 1969, no. 10, 87–102;
  J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter VII, Theorem 9.9):
  - `NumberField.exists_rat_pos_dedekindZeta_two_mul`.
  - `NumberField.exists_rat_pos_dedekindZetaC_two_mul`.
  -
    `NumberField.exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul`.
  -
    `NumberField.exists_rat_pos_dedekindZeta_two_mul_rat`.
  -
    `NumberField.not_exists_rat_pos_dedekindZetaC_two_mul_zero`,
    `NumberField.dedekindZetaC_one_sub_two_mul_eq_zero_of_nrComplexPlaces_pos`.

## References

* Diksha Rani Bansal, Bibekananda Maji, *A Number Field Analogue of Ramanujan's identity for
  $ζ(2m+1)$*, arXiv:2407.03660 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NumberField

open Complex Filter Set NumberField.InfinitePlace PaperLib.LSeries TauCeti.LFunctions
  TauCeti.GlobalNumberFields
open scoped ComplexConjugate Topology

/-! ### Internal functional-equation and Gamma helpers -/

private lemma nrReal_add_two_nrComplex_eq (K : Type*) [Field K] [NumberField K] :
    nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K := by
  simpa [nrRealPlaces, nrComplexPlaces, Nat.card_eq_fintype_card] using
    card_add_two_mul_card_eq_rank K

private lemma one_le_nrReal_add_nrComplex_eq (K : Type*) [Field K] [NumberField K] :
    1 ≤ nrRealPlaces K + nrComplexPlaces K := by
  have := nrReal_add_two_nrComplex_eq K
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

private lemma discr_natAbs_pos_real (K : Type*) [Field K] [NumberField K] :
    (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
  Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))

private lemma rayClass_one_lFunction (K : Type*) [Field K] [NumberField K] :
    lFunction (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)) = dedekindZetaC K := by
  rw [rayClassLFunctionData_lFunction_eq_heckeLFunctionC, PrimitiveRayClassCharacter.character_one,
    heckeLFunctionC_def, dedekindZetaC_def, RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

private lemma gammaR_ne_zero_of_ne_neg_even {s : ℂ} (hΓ : ∀ n : ℕ, s ≠ -2 * (n : ℂ)) :
    Gammaℝ s ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  exact hΓ n (by simpa [mul_assoc] using hn)

private lemma gammaC_ne_zero_of_ne_neg_nat {s : ℂ} (hΓ : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
    (Complex.Gamma_ne_zero hΓ)

private lemma rayClass_one_completed_eq_of_ne (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hΓR : ∀ n : ℕ, s ≠ -2 * (n : ℂ))
    (hΓC : nrComplexPlaces K = 0 ∨ ∀ n : ℕ, s ≠ -(n : ℂ)) :
    (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed s =
      ((NumberField.discr K).natAbs : ℂ) ^ (s / 2) *
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZetaC K s := by
  have hgf (z : ℂ) : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).gammaFactor z =
      Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K := by
    rw [rayClassLFunctionData_gammaFactor, PrimitiveRayClassCharacter.conductor_one,
      Modulus.one_infinitePart, Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
  have hcond : ((rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).conductor : ℕ) =
      (NumberField.discr K).natAbs := by
    rw [rayClassLFunctionData_conductor, PrimitiveRayClassCharacter.conductor_one,
      Modulus.one_finitePart, Ideal.absNorm_top, mul_one]
  have hgf_ne : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).gammaFactor s ≠ 0 := by
    rw [hgf]
    refine mul_ne_zero (pow_ne_zero _ (gammaR_ne_zero_of_ne_neg_even hΓR)) ?_
    rcases hΓC with hr₂ | hC
    · rw [hr₂, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (gammaC_ne_zero_of_ne_neg_nat hC)
  rw [PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction
      (rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K))
      (by simp [Ne.symm hs0, Ne.symm hs1]) hgf_ne,
    hcond, hgf, rayClass_one_lFunction]; ring

private lemma rayClass_one_completed_one_sub (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed (1 - s) =
      (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed s := by
  rw [rayClassLFunctionData_completed]
  set P := rayClassFEPair (1 : PrimitiveRayClassCharacter K)
  have hΛ (z : ℂ) (hz : 1 < z.re) : P.Λ z = ((NumberField.discr K).natAbs : ℂ) ^ (z / 2) *
      (Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K) * dedekindZeta K z := by
    have hc := rayClassFEPair_Λ_eq_dirichlet (1 : PrimitiveRayClassCharacter K) hz
    rw [PrimitiveRayClassCharacter.character_one,
      RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      PrimitiveRayClassCharacter.conductor_one, Modulus.one_finitePart, Modulus.one_infinitePart,
      Ideal.absNorm_top, Finset.card_empty, Nat.sub_zero, pow_zero, mul_one, mul_one,
      ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one] at hc; exact hc
  have hEq : Set.EqOn P.symm.Λ P.Λ {w : ℂ | 1 < w.re} := fun w hw ↦ by
    rw [rayClassFEPair_symm_Λ, hΛ (starRingEnd ℂ w) (by simpa using hw), hΛ w hw]
    have hpow := TauCeti.ofReal_cpow_conj
      (Nat.cast_nonneg (NumberField.discr K).natAbs) (starRingEnd ℂ w / 2)
    rw [Complex.ofReal_natCast, map_div₀, Complex.conj_conj, map_ofNat] at hpow
    have hLs := TauCeti.LSeries.LSeries_star (fun n : ℕ ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) w
    rw [show star (fun n : ℕ ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) =
      fun n : ℕ ↦ (TauCeti.dedekindZetaCoeff K n : ℂ) from funext fun _ ↦ by simp] at hLs
    have hζ : starRingEnd ℂ (dedekindZeta K (starRingEnd ℂ w)) = dedekindZeta K w := by
      rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff,
        TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
      exact (congrArg (starRingEnd ℂ) hLs).trans (Complex.conj_conj _)
    simp only [map_mul, map_pow, ← hpow, ← Gammaℝ_conj, ← Gammaℂ_conj, Complex.conj_conj, hζ]
  have hfgε : P.symm.f₀ = P.f₀ ∧ P.symm.g₀ = P.g₀ ∧ P.symm.ε = P.ε := by
    simp [P, WeakFEPair.symm, rayClassFEPair_f₀, rayClassFEPair_g₀, rayClassFEPair_ε,
      rayClassRootNumber_one, PrimitiveRayClassCharacter.inv_one]
  have hΛ₀ : P.symm.Λ₀ = P.Λ₀ := funext fun z ↦ TauCeti.eq_of_meromorphic_of_eqOn_halfPlane
    (fun w ↦ (P.symm.differentiable_Λ₀.analyticAt w).meromorphicAt)
    (fun w ↦ (P.differentiable_Λ₀.analyticAt w).meromorphicAt) (σ := 1)
    (fun _ hw ↦ by rw [WeakFEPair.Λ₀_eq, WeakFEPair.Λ₀_eq, hEq hw, hfgε.1, hfgε.2.1, hfgε.2.2,
      WeakFEPair.symm_k])
    (P.symm.differentiable_Λ₀.analyticAt z) (P.differentiable_Λ₀.analyticAt z)
  have hfe := P.functional_equation s
  rwa [rayClassFEPair_k, rayClassFEPair_ε, rayClassRootNumber_one, one_smul, Complex.ofReal_one,
    WeakFEPair.Λ, WeakFEPair.Λ, hΛ₀, hfgε.1, hfgε.2.1, hfgε.2.2, WeakFEPair.symm_k] at hfe

private lemma exists_rat_pos_real_gamma_add_half (k : ℕ) :
    ∃ c : ℚ, 0 < c ∧ Real.Gamma ((k : ℝ) + 1 / 2) = (c : ℝ) * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    exact ⟨1, one_pos, by
      rw [Nat.cast_zero, zero_add, Rat.cast_one, one_mul, Real.Gamma_one_half_eq]⟩
  | succ n ih =>
    obtain ⟨c, hc_pos, hc_eq⟩ := ih
    refine ⟨((n : ℚ) + 1 / 2) * c, mul_pos (by positivity) hc_pos, ?_⟩
    have hne : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one hne, hc_eq]
    push_cast; ring

private lemma exists_rat_pos_gammaR_one_sub_two_mul (m : ℕ) :
    ∃ c : ℚ, 0 < c ∧
      Gammaℝ (1 - 2 * (m : ℂ)) = (((-1 : ℚ) ^ m / c : ℚ) : ℂ) * (Real.pi : ℂ) ^ m := by
  have h1sub : 1 - (1 / 2 - (m : ℝ)) = (m : ℝ) + 1 / 2 := by ring
  obtain ⟨c', hc'_pos, hc'_eq⟩ := exists_rat_pos_real_gamma_add_half m
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 - (m : ℝ))
  rw [h1sub, hc'_eq, show Real.pi * (1 / 2 - (m : ℝ)) = Real.pi / 2 - (m : ℝ) * Real.pi by ring,
    Real.sin_pi_div_two_sub, Real.cos_nat_mul_pi] at hrefl
  have hpi_div :
      Real.pi / (-1 : ℝ) ^ m = (-1 : ℝ) ^ m * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
    rw [div_eq_mul_inv, ← inv_pow, inv_neg, inv_one, mul_comm,
      Real.mul_self_sqrt Real.pi_pos.le]
  rw [hpi_div] at hrefl
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc'_ne : (c' : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc'_pos.ne'
  have hΓ_neg : Real.Gamma (1 / 2 - (m : ℝ)) = ((-1 : ℝ) ^ m / (c' : ℝ)) * Real.sqrt Real.pi := by
    apply mul_right_cancel₀ (mul_ne_zero hc'_ne hsqrt_ne)
    calc
      Real.Gamma (1 / 2 - (m : ℝ)) * ((c' : ℝ) * Real.sqrt Real.pi)
        = (-1 : ℝ) ^ m * (Real.sqrt Real.pi * Real.sqrt Real.pi) := hrefl
      _ = ((-1 : ℝ) ^ m / (c' : ℝ)) * Real.sqrt Real.pi * ((c' : ℝ) * Real.sqrt Real.pi) := by
        field_simp [hc'_ne]
  refine ⟨c', hc'_pos, ?_⟩
  have harg : (1 - 2 * (m : ℂ)) / 2 = ((1 / 2 - (m : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hexp : -(1 - 2 * (m : ℂ)) / 2 = (((m : ℝ) - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hpi_pow : Real.pi ^ ((m : ℝ) - 1 / 2) * Real.sqrt Real.pi = Real.pi ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos,
      show (m : ℝ) - 1 / 2 + 1 / 2 = (m : ℝ) by ring, Real.rpow_natCast]
  rw [Gammaℝ_def, harg, hexp, ← Complex.ofReal_cpow Real.pi_pos.le, Complex.Gamma_ofReal, hΓ_neg,
    ← Complex.ofReal_mul, show Real.pi ^ ((m : ℝ) - 1 / 2) *
      (((-1 : ℝ) ^ m / (c' : ℝ)) * Real.sqrt Real.pi) =
      ((-1 : ℝ) ^ m / (c' : ℝ)) * (Real.pi ^ ((m : ℝ) - 1 / 2) * Real.sqrt Real.pi) by ring,
    hpi_pow]
  push_cast; rfl

/-! ### Euler's base case over `ℚ` and the Klingen–Siegel theorem -/

/-- **Euler's base case over `ℚ`** (proved unconditionally under standard Lean axioms): for every
`1 ≤ m`, `NumberField.dedekindZeta ℚ (2 * m)` is a strictly positive rational multiple of
`π ^ (2 * m * [ℚ : ℚ]) / √|discr ℚ|`. -/
theorem exists_rat_pos_dedekindZeta_two_mul_rat {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : ℚ, 0 < q ∧
      NumberField.dedekindZeta ℚ (2 * (m : ℂ)) =
        (q : ℂ) * (Real.pi : ℂ) ^ (2 * m * Module.finrank ℚ ℚ) /
          (Real.sqrt ((NumberField.discr ℚ).natAbs : ℝ) : ℂ) := by
  have hre : 1 < (2 * (m : ℂ)).re := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    simp; linarith
  have hne1 : (2 * (m : ℂ)) ≠ 1 := fun h ↦ by rw [h] at hre; norm_num at hre
  have hζ_eq : NumberField.dedekindZeta ℚ (2 * (m : ℂ)) = riemannZeta (2 * (m : ℂ)) := by
    rw [← TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta _ hre,
      TauCeti.LFunctions.dedekindZetaC_rat_eq_riemannZeta hne1]
  set q : ℚ := (-1 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (2 * m - 1) * bernoulli (2 * m) /
    ((2 * m).factorial : ℚ)
  have hq_id : riemannZeta (2 * (m : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * m) := by
    rw [riemannZeta_two_mul_nat (by omega : m ≠ 0)]
    dsimp [q]
    push_cast
    ring
  have hζ_re_pos : 0 < (riemannZeta (2 * (m : ℂ))).re := by
    have hnat : (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) := by push_cast; rfl
    rw [hnat, zeta_nat_eq_tsum_of_gt_one (by omega : 1 < 2 * m)]
    have hsum_re : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) ^ (2 * m)) : ℝ)) := by
      simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * m)
    have hcongr : (∑' n : ℕ, (1 / (n : ℂ) ^ (2 * m))).re =
        ∑' n : ℕ, (1 / ((n : ℝ) ^ (2 * m))) := by
      have hterm : ∀ n : ℕ, (1 / (n : ℂ) ^ (2 * m)) = ((1 / ((n : ℝ) ^ (2 * m)) : ℝ) : ℂ) := by
        intro n; push_cast; rfl
      simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hcongr]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / ((1 : ℕ) : ℝ) ^ (2 * m))
      (hsum_re.le_tsum 1 fun k _ ↦ by positivity)
  have hq_pos : 0 < q := by
    have hre_eq := congrArg Complex.re hq_id
    rw [show (q : ℂ) * (Real.pi : ℂ) ^ (2 * m) = (((q : ℝ) * Real.pi ^ (2 * m) : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re] at hre_eq
    rw [hre_eq] at hζ_re_pos
    have hpi_pos : 0 < Real.pi ^ (2 * m) := pow_pos Real.pi_pos _
    exact Rat.cast_pos (K := ℝ).mp (pos_of_mul_pos_left hζ_re_pos hpi_pos.le)
  refine ⟨q, hq_pos, ?_⟩
  rw [hζ_eq, hq_id, Module.finrank_self, mul_one, NumberField.discr_rat]
  simp

/-- **Klingen–Siegel theorem at positive even integers** (Klingen 1962, *Math. Ann.* 145, 265–272,
Satz 1; Siegel 1969, *Nachr. Akad. Wiss. Göttingen* no. 10, 87–102; Neukirch, *Algebraic Number
Theory*, Chapter VII, Theorem 9.9): for any totally real number field `K` of degree
`d = Module.finrank ℚ K` and any integer `1 ≤ m`, `ζ_K(2m)` is a positive rational multiple of
`π ^ (2 * m * d) / √|discr K|`. Proved unconditionally under standard Lean axioms. -/
theorem exists_rat_pos_dedekindZeta_two_mul
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : ℚ, 0 < q ∧
      NumberField.dedekindZeta K (2 * (m : ℂ)) =
        (q : ℂ) * (Real.pi : ℂ) ^ (2 * m * Module.finrank ℚ K) /
          (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le
      (Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne') with hd1 | hd2
  · have hbij : Function.Bijective (Algebra.ofId ℚ K) := by
      have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
      refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
      rw [Module.finrank_self, hd1]
    let e : ℚ ≃ₐ[ℚ] K := AlgEquiv.ofBijective (Algebra.ofId ℚ K) hbij
    let e₀ : RingOfIntegers ℚ ≃+* RingOfIntegers K :=
      NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
    have hdiscr : NumberField.discr ℚ = NumberField.discr K :=
      NumberField.discr_eq_discr_of_algEquiv ℚ e
    have habs : ∀ I : Ideal (RingOfIntegers ℚ),
        Ideal.absNorm (I.map (e₀ : RingOfIntegers ℚ →+* RingOfIntegers K)) = Ideal.absNorm I :=
      fun I ↦ by
        simp only [Ideal.absNorm_apply, Submodule.cardQuot]
        exact Nat.card_congr
          (Ideal.quotientEquiv I (I.map (e₀ : RingOfIntegers ℚ →+* RingOfIntegers K))
            e₀ rfl).symm.toEquiv
    have h2m : (1 : ℝ) < 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
    have hζ : NumberField.dedekindZeta K (2 * (m : ℂ)) =
        NumberField.dedekindZeta ℚ (2 * (m : ℂ)) := by
      rw [show (2 * (m : ℂ)) = ((2 * (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← (PaperLib.KlingenSiegel.summable_and_tsum_ideals_eq_dedekindZeta K h2m).2,
        ← (PaperLib.KlingenSiegel.summable_and_tsum_ideals_eq_dedekindZeta ℚ h2m).2]
      congr 1
      let mapI : Ideal (RingOfIntegers ℚ) ≃ Ideal (RingOfIntegers K) :=
        { toFun := Ideal.map (e₀ : RingOfIntegers ℚ →+* RingOfIntegers K)
          invFun := Ideal.map (e₀.symm : RingOfIntegers K →+* RingOfIntegers ℚ)
          left_inv := fun I ↦ by
            rw [Ideal.map_map, show (e₀.symm : RingOfIntegers K →+* RingOfIntegers ℚ).comp
              (e₀ : RingOfIntegers ℚ →+* RingOfIntegers K) = RingHom.id _ by ext x; simp,
              Ideal.map_id]
          right_inv := fun I ↦ by
            rw [Ideal.map_map, show (e₀ : RingOfIntegers ℚ →+* RingOfIntegers K).comp
              (e₀.symm : RingOfIntegers K →+* RingOfIntegers ℚ) = RingHom.id _ by ext x; simp,
              Ideal.map_id] }
      let eI : nonZeroDivisors (Ideal (RingOfIntegers ℚ)) ≃
          nonZeroDivisors (Ideal (RingOfIntegers K)) :=
        Equiv.subtypeEquiv mapI fun I ↦ by
          simp only [mem_nonZeroDivisors_iff_ne_zero, ne_eq]
          refine not_congr ⟨fun h ↦ ?_, fun h ↦ mapI.injective ?_⟩
          · rw [h]; exact Ideal.map_bot
          · rw [h]; exact (Ideal.map_bot (f := (e₀ : RingOfIntegers ℚ →+* RingOfIntegers K))).symm
      rw [← eI.tsum_eq (fun 𝔟 : nonZeroDivisors (Ideal (RingOfIntegers K)) ↦
          (Ideal.absNorm 𝔟.val : ℝ) ^ (-(2 * (m : ℝ))))]
      refine tsum_congr fun 𝔟 ↦ ?_
      change (Ideal.absNorm (𝔟.val.map (e₀ : RingOfIntegers ℚ →+* RingOfIntegers K)) : ℝ) ^ _ = _
      rw [habs 𝔟.val]
    obtain ⟨q, hq_pos, hq_eq⟩ := exists_rat_pos_dedekindZeta_two_mul_rat hm
    refine ⟨q, hq_pos, ?_⟩
    rw [hζ, hq_eq, Module.finrank_self, hd1, hdiscr]
  · exact PaperLib.KlingenSiegel.exists_rat_pos_dedekindZeta_two_mul_of_two_le_finrank K hd2 hm

/-- **Klingen–Siegel identity for the meromorphic continuation `dedekindZetaC` at `2m`**: for any
totally real number field `K` and integer `1 ≤ m`, `dedekindZetaC K (2 * m)` is a positive rational
multiple of `π ^ (2 * m * [K : ℚ]) / √|discr K|`. -/
theorem exists_rat_pos_dedekindZetaC_two_mul
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : ℚ, 0 < q ∧
      TauCeti.LFunctions.dedekindZetaC K (2 * (m : ℂ)) =
        (q : ℂ) * (Real.pi : ℂ) ^ (2 * m * Module.finrank ℚ K) /
          (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) := by
  have hre : 1 < (2 * (m : ℂ)).re := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    simp; linarith
  rw [TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta _ hre]
  exact exists_rat_pos_dedekindZeta_two_mul K hm

/-- **Klingen–Siegel nonzero rationality at negative odd integers**: for any totally real number
field `K` and integer `1 ≤ m`, the meromorphically continued Dedekind zeta value
`dedekindZetaC K (1 - 2 * m)` is a nonzero rational number. -/
theorem exists_rat_ne_zero_dedekindZetaC_one_sub_two_mul
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ r : ℚ, r ≠ 0 ∧ TauCeti.LFunctions.dedekindZetaC K (1 - 2 * (m : ℂ)) = (r : ℂ) := by
  obtain ⟨q, hq_pos, hq_eq⟩ := exists_rat_pos_dedekindZetaC_two_mul K hm
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_rat_pos_gammaR_one_sub_two_mul m
  set d := Module.finrank ℚ K
  set D := (NumberField.discr K).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hD_re : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hr₁ : nrRealPlaces K = d := (NumberField.IsTotallyReal.finrank K).symm
  have hr₂ : nrComplexPlaces K = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hs_ne0 : (2 * (m : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; omega
  have hs_ne1 : (2 * (m : ℂ)) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have hs_nneg : ∀ n : ℕ, (2 * (m : ℂ)) ≠ -2 * (n : ℂ) := fun n hn ↦ by
    have := congrArg Complex.re hn; simp at this
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1s_ne0 : (1 - 2 * (m : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have h1s_ne1 : (1 - 2 * (m : ℂ)) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; omega
  have h1s_nneg : ∀ n : ℕ, (1 - 2 * (m : ℂ)) ≠ -2 * (n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [sub_re, one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero, neg_re] at hre
    have hnat : 2 * m = 2 * n + 1 := by
      have : (2 * m : ℝ) = (2 * n + 1 : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hfe := rayClass_one_completed_one_sub K (2 * (m : ℂ))
  rw [rayClass_one_completed_eq_of_ne K h1s_ne0 h1s_ne1 h1s_nneg (Or.inl hr₂),
    rayClass_one_completed_eq_of_ne K hs_ne0 hs_ne1 hs_nneg (Or.inl hr₂)] at hfe
  simp only [hr₁, hr₂, pow_zero, mul_one] at hfe
  have hΓR_pos : Gammaℝ (2 * (m : ℂ)) = (((m - 1).factorial : ℂ) / (Real.pi : ℂ) ^ m) := by
    have hm_succ : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub hm]; push_cast; ring
    rw [Gammaℝ_def, show (2 * (m : ℂ)) / 2 = (m : ℂ) by ring,
      show -(2 * (m : ℂ)) / 2 = -(m : ℂ) by ring, cpow_neg, cpow_natCast,
      hm_succ, Complex.Gamma_nat_eq_factorial, div_eq_inv_mul]
  have hD_pos_pow : (D : ℂ) ^ ((2 * (m : ℂ)) / 2) = (D : ℂ) ^ m := by
    rw [show (2 * (m : ℂ)) / 2 = (m : ℂ) by ring, cpow_natCast]
  have hD_neg_pow : (D : ℂ) ^ ((1 - 2 * (m : ℂ)) / 2) =
      (Real.sqrt (D : ℝ) : ℂ) / (D : ℂ) ^ m := by
    have hexp : (1 - 2 * (m : ℂ)) / 2 = ((1 / 2 - (m : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hrpow : (D : ℝ) ^ (1 / 2 - (m : ℝ)) = Real.sqrt (D : ℝ) / (D : ℝ) ^ m := by
      rw [Real.rpow_sub hD_re, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rw [hexp, show (D : ℂ) = ((D : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hD_re.le, hrpow, Complex.ofReal_div, Complex.ofReal_pow]
  rw [hc_eq, hΓR_pos, hD_neg_pow, hD_pos_pow, hq_eq, mul_pow, div_pow, ← pow_mul] at hfe
  set r : ℚ := ((-1 : ℚ) ^ m) ^ d * c ^ d * ((m - 1).factorial : ℚ) ^ d *
    (D : ℚ) ^ (2 * m - 1) * q
  have hr_ne : r ≠ 0 := by
    dsimp [r]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) hq_pos.ne'
    · exact pow_ne_zero _ (pow_ne_zero _ (by norm_num))
    · exact pow_ne_zero _ hc_pos.ne'
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_pos.ne')
  refine ⟨r, hr_ne, ?_⟩
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrtD_ne : (Real.sqrt (D : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_re).ne'
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hc_ne : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc_pos.ne'
  have hsqrt_sq : (Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ) = (D : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD_re.le, Complex.ofReal_natCast]
  have hpi_split : (Real.pi : ℂ) ^ (2 * m * d) =
      (Real.pi : ℂ) ^ (m * d) * (Real.pi : ℂ) ^ (m * d) := by
    rw [← pow_add, show m * d + m * d = 2 * m * d by ring]
  have hD_pow_eq : (D : ℂ) ^ m * (D : ℂ) ^ m = (D : ℂ) * (D : ℂ) ^ (2 * m - 1) := by
    rw [← pow_add, ← pow_succ', show 2 * m - 1 + 1 = m + m by omega]
  have hsign_sq : (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d = 1 := by
    rw [← mul_pow, ← Rat.cast_mul, ← pow_add, show m + m = 2 * m by ring, pow_mul]
    norm_num
  have hfe' : (Real.sqrt (D : ℝ) : ℂ) * ((((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d) *
      (Real.pi : ℂ) ^ (m * d) * dedekindZetaC K (1 - 2 * (m : ℂ)) =
      (c : ℂ) ^ d * (D : ℂ) ^ m * (D : ℂ) ^ m * (((m - 1).factorial : ℂ) ^ d) *
        (q : ℂ) * (Real.pi : ℂ) ^ (2 * m * d) /
        ((Real.pi : ℂ) ^ (m * d) * (Real.sqrt (D : ℝ) : ℂ)) := by
    have hc_div : ((((-1 : ℚ) ^ m / c : ℚ) : ℂ)) ^ d =
        ((((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d) / (c : ℂ) ^ d := by
      rw [Rat.cast_div, div_pow]
    rw [hc_div] at hfe
    have hcd_ne : (c : ℂ) ^ d ≠ 0 := pow_ne_zero _ hc_ne
    have hDm_ne : (D : ℂ) ^ m ≠ 0 := pow_ne_zero _ hD_ne
    have hpimd_ne : (Real.pi : ℂ) ^ (m * d) ≠ 0 := pow_ne_zero _ hpi_ne
    field_simp [hcd_ne, hDm_ne, hpimd_ne, hsqrtD_ne] at hfe ⊢
    linear_combination hfe
  rw [hpi_split] at hfe'
  have hpimd_ne : (Real.pi : ℂ) ^ (m * d) ≠ 0 := pow_ne_zero _ hpi_ne
  have hmul := congrArg
    (fun z : ℂ ↦ z * (Real.sqrt (D : ℝ) : ℂ) * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d /
      ((D : ℂ) * (Real.pi : ℂ) ^ (m * d))) hfe'
  have hLHS : (Real.sqrt (D : ℝ) : ℂ) * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d *
      (Real.pi : ℂ) ^ (m * d) * dedekindZetaC K (1 - 2 * (m : ℂ)) *
      (Real.sqrt (D : ℝ) : ℂ) * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d /
      ((D : ℂ) * (Real.pi : ℂ) ^ (m * d)) = dedekindZetaC K (1 - 2 * (m : ℂ)) := by
    calc
      (Real.sqrt (D : ℝ) : ℂ) * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d *
          (Real.pi : ℂ) ^ (m * d) * dedekindZetaC K (1 - 2 * (m : ℂ)) *
          (Real.sqrt (D : ℝ) : ℂ) * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d /
          ((D : ℂ) * (Real.pi : ℂ) ^ (m * d))
        = ((Real.sqrt (D : ℝ) : ℂ) * (Real.sqrt (D : ℝ) : ℂ)) *
            (((((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d)) *
            (Real.pi : ℂ) ^ (m * d) * dedekindZetaC K (1 - 2 * (m : ℂ)) /
            ((D : ℂ) * (Real.pi : ℂ) ^ (m * d)) := by ring
      _ = dedekindZetaC K (1 - 2 * (m : ℂ)) := by
        rw [hsqrt_sq, hsign_sq, mul_one]
        field_simp [hD_ne, hpimd_ne]
  rw [hLHS] at hmul
  rw [hmul]
  dsimp [r]
  push_cast
  have hrhs_simp :
      (c : ℂ) ^ d * (D : ℂ) ^ m * (D : ℂ) ^ m * ((m - 1).factorial : ℂ) ^ d * (q : ℂ) *
          ((Real.pi : ℂ) ^ (m * d) * (Real.pi : ℂ) ^ (m * d)) /
          ((Real.pi : ℂ) ^ (m * d) * (Real.sqrt (D : ℝ) : ℂ)) *
          (Real.sqrt (D : ℝ) : ℂ) * (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d /
          ((D : ℂ) * (Real.pi : ℂ) ^ (m * d)) =
        (((-1 : ℚ) ^ m : ℚ) : ℂ) ^ d * (c : ℂ) ^ d * ((m - 1).factorial : ℂ) ^ d *
          ((D : ℂ) ^ m * (D : ℂ) ^ m / (D : ℂ)) * (q : ℂ) := by
    field_simp [hpimd_ne, hsqrtD_ne, hD_ne]
  have hcast_neg : (((-1 : ℚ) ^ m : ℚ) : ℂ) = (-1 : ℂ) ^ m := by push_cast; rfl
  rw [← hcast_neg, hrhs_simp, hD_pow_eq, mul_div_cancel_left₀ _ hD_ne]

/-! ### Hypothesis-sharpness results under standard Lean axioms -/

private lemma countP_replicate_zero_eq {p : ℂ → Prop} [DecidablePred p] (n : ℕ) :
    (Multiset.replicate n (0 : ℂ)).countP p = if p 0 then n else 0 := by
  induction n with
  | zero => simp
  | succ k ih => by_cases h : p 0 <;> simp [Multiset.replicate_succ, h, ih]

/-- **Sharpness at `m = 0`** (proved unconditionally under standard Lean axioms): for every totally
real number field `K`, there is no positive rational `q > 0` satisfying
`dedekindZetaC K (2 * 0) = q * π ^ (2 * 0 * [K : ℚ]) / √|discr K|`. -/
theorem not_exists_rat_pos_dedekindZetaC_two_mul_zero
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    ¬ ∃ q : ℚ, 0 < q ∧
      TauCeti.LFunctions.dedekindZetaC K (2 * (0 : ℂ)) =
        (q : ℂ) * (Real.pi : ℂ) ^ (2 * 0 * Module.finrank ℚ K) /
          (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) := by
  classical
  rintro ⟨q, hq_pos, hq_eq⟩
  simp only [mul_zero, zero_mul, pow_zero, mul_one] at hq_eq
  have hr₁ : nrRealPlaces K = Module.finrank ℚ K := (NumberField.IsTotallyReal.finrank K).symm
  have hr₂ : nrComplexPlaces K = 0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K
  have hpos_rhs : 0 < ((q : ℂ) / (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ)).re := by
    rw [show (q : ℂ) / (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ) =
        (((q : ℝ) / Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    exact div_pos (Rat.cast_pos.mpr hq_pos) (Real.sqrt_pos.mpr (discr_natAbs_pos_real K))
  have hd_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · -- Degree `1`: `dedekindZetaC K 0 = -R_K h_K / w_K < 0`.
    set P := rayClassFEPair (1 : PrimitiveRayClassCharacter K)
    have hD_ne : ((NumberField.discr K).natAbs : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (discr_natAbs_pos_real K).ne'
    have hD0 : Tendsto (fun s : ℂ ↦ ((NumberField.discr K).natAbs : ℂ) ^ (s / 2))
        (𝓝[≠] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℂ ↦ ((NumberField.discr K).natAbs : ℂ) ^ (s / 2)) 0 :=
        (continuousAt_const_cpow hD_ne).comp (f := fun s : ℂ ↦ s / 2) (continuousAt_id.div_const 2)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hdenom : Tendsto (fun s : ℂ ↦ ((NumberField.discr K).natAbs : ℂ) ^ (s / 2) *
        (s * Gammaℝ s)) (𝓝[≠] 0) (𝓝 2) := by
      simpa only [one_mul] using hD0.mul Gammaℝ_residue_zero
    have hlim1 := P.Λ_residue_zero.div hdenom two_ne_zero
    have hcongr : Tendsto (dedekindZetaC K) (𝓝[≠] 0) (𝓝 (-P.f₀ / 2)) := by
      refine hlim1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with s hball (hs0 : s ≠ 0)
      rw [Metric.mem_ball, dist_zero_right] at hball
      have hre : |s.re| < 1 / 2 := (Complex.abs_re_le_norm s).trans_lt hball
      have hΓ : ∀ n : ℕ, s ≠ -2 * (n : ℂ) := fun n hn ↦ by
        rcases n with _ | n
        · exact hs0 (by simpa using hn)
        · have h := congrArg Complex.re hn; simp at h; linarith [neg_abs_le s.re]
      have hΛ : P.Λ s = ((NumberField.discr K).natAbs : ℂ) ^ (s / 2) * Gammaℝ s *
          dedekindZetaC K s := by
        have hc := rayClass_one_completed_eq_of_ne K hs0
          (fun h ↦ by simp [h] at hre; norm_num at hre) hΓ (Or.inl hr₂)
        rwa [rayClassLFunctionData_completed, hr₁, ← hd1, pow_one, hr₂, pow_zero, mul_one] at hc
      dsimp only [Pi.div_apply]
      rw [smul_eq_mul, hΛ]
      have hDp : ((NumberField.discr K).natAbs : ℂ) ^ (s / 2) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl hD_ne)
      field_simp [hs0, hDp, gammaR_ne_zero_of_ne_neg_even hΓ]
    have hlim2 : Tendsto (dedekindZetaC K) (𝓝[≠] 0) (𝓝 (dedekindZetaC K 0)) :=
      (analyticOnNhd_dedekindZetaC_compl_one 0 zero_ne_one).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hval : dedekindZetaC K 0 = -P.f₀ / 2 := tendsto_nhds_unique hlim2 hcongr
    have hcard : Nat.card (RayClassGroup (Modulus.one K)) = classNumber K := by
      rw [Nat.card_congr (oneEquivClassGroup (K := K)).toEquiv, classNumber,
        Nat.card_eq_fintype_card]
    rw [show P.f₀ = 2 * rayClassKernelConst (1 : PrimitiveRayClassCharacter K) from
      rayClassFEPair_f₀ _, rayClassKernelConst_def, ite_eq_left rfl, hcard, hr₁, ← hd1, hr₂]
      at hval
    have hneg_re : (dedekindZetaC K 0).re < 0 := by
      rw [hval]
      simp only [Nat.add_zero, Nat.sub_self, pow_zero, one_mul]
      have hreg := Units.regulator_pos K
      have hcls : (0 : ℝ) < (classNumber K : ℝ) := Nat.cast_pos.mpr (classNumber_pos K)
      have htor : (0 : ℝ) < (Units.torsionOrder K : ℝ) :=
        Nat.cast_pos.mpr (Units.torsionOrder_pos K)
      rw [show -(2 * ((Units.regulator K : ℂ) * (classNumber K : ℂ) /
          (Units.torsionOrder K : ℂ))) / 2 =
          ((-(Units.regulator K * (classNumber K : ℝ) / (Units.torsionOrder K : ℝ)) : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
      exact neg_lt_zero.mpr (div_pos (mul_pos hreg hcls) htor)
    linarith [congrArg Complex.re hq_eq]
  · -- Degree `≥ 2`: `analyticOrderAt (dedekindZetaC K) 0 = d - 1 ≥ 1`, so `dedekindZetaC K 0 = 0`.
    have hord :=
      PaperLib.LSeries.HasMeromorphicContinuation.meromorphicOrderAt_lFunction_of_polarOrder_ne_zero
        (rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K))
        (s := 0) (by simp)
    rw [rayClass_one_lFunction, (analyticOnNhd_dedekindZetaC_compl_one (K := K) 0
      zero_ne_one).meromorphicOrderAt_eq, analyticOrderNatAt,
      (rayClassLFunctionData _).analyticOrderAt_invGammaFactor_eq_count 0,
      rayClassLFunctionData_gammaR, rayClassLFunctionData_gammaC,
      PrimitiveRayClassCharacter.conductor_one, Modulus.one_infinitePart, Finset.card_empty,
      Nat.sub_zero, Multiset.replicate_zero, add_zero, countP_replicate_zero_eq,
      countP_replicate_zero_eq, ite_eq_left ⟨0, by simp⟩, ite_eq_left ⟨0, by simp⟩,
      ENat.toNat_natCast, hr₁, hr₂, add_zero] at hord
    have hp0 : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).polarOrder 0 = 1 := by
      simp
    rw [hp0, show ((Module.finrank ℚ K : ℤ) - (1 : ℕ)) =
      ((Module.finrank ℚ K - 1 : ℕ) : ℤ) by omega] at hord
    have hord_an : analyticOrderAt (dedekindZetaC K) 0 =
        ((Module.finrank ℚ K - 1 : ℕ) : ℕ∞) :=
      ENat.map_natCast_injective (by rw [ENat.map_natCast]; exact hord)
    have hzero : dedekindZetaC K 0 = 0 := by
      by_contra hne
      have h0 := (analyticOnNhd_dedekindZetaC_compl_one 0 zero_ne_one).analyticOrderAt_eq_zero.mpr
        hne
      rw [hord_an] at h0
      norm_cast at h0
      omega
    have h0 := congrArg Complex.re hq_eq
    rw [hzero, zero_re] at h0
    linarith

/-- **Sharpness of `IsTotallyReal` at negative odd integers** (proved unconditionally under
standard Lean axioms): whenever a number field `K` has at least one complex place
(`1 ≤ nrComplexPlaces K`), `dedekindZetaC K (1 - 2 * m) = 0` for every `1 ≤ m`. -/
theorem dedekindZetaC_one_sub_two_mul_eq_zero_of_nrComplexPlaces_pos
    (K : Type*) [Field K] [NumberField K] (hr₂ : 1 ≤ nrComplexPlaces K)
    {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.LFunctions.dedekindZetaC K (1 - 2 * (m : ℂ)) = 0 := by
  classical
  set s : ℂ := -((2 * m - 1 : ℕ) : ℂ)
  have hs_eq : 1 - 2 * (m : ℂ) = s := by
    dsimp [s]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
  rw [hs_eq]
  have h1s : 1 < (1 - s).re := by
    have : (1 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    simp only [s, sub_re, one_re, neg_re, natCast_re]; linarith
  have hcomp_ne : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed s ≠ 0 := by
    have hΓ1 : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n hn ↦ by
      have hre := congrArg Complex.re hn
      rw [hn] at h1s; simp at h1s; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hΓR1 : ∀ n : ℕ, 1 - s ≠ -2 * (n : ℂ) := fun n hn ↦ by
      rw [hn] at h1s; simp at h1s; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hΩ : (rayClassLFunctionData (1 : PrimitiveRayClassCharacter K)).completed (1 - s) ≠ 0 := by
      rw [rayClass_one_completed_eq_of_ne K (fun h ↦ by simp [h] at h1s; linarith)
        (fun h ↦ by simp [h] at h1s) hΓR1 (Or.inr hΓ1), dedekindZetaC_eq_dedekindZeta _ h1s]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (discr_natAbs_pos_real K).ne')))
        (pow_ne_zero _ (gammaR_ne_zero_of_ne_neg_even hΓR1)))
        (pow_ne_zero _ (gammaC_ne_zero_of_ne_neg_nat hΓ1)))
        (TauCeti.dedekindZeta_ne_zero_of_one_lt_re h1s)
    rwa [rayClass_one_completed_one_sub K s] at hΩ
  have hord :=
    PaperLib.LSeries.HasMeromorphicContinuation.analyticOrderAt_lFunction_of_completed_ne_zero
      (rayClassLFunctionData_hasMeromorphicContinuation (1 : PrimitiveRayClassCharacter K))
      (by simp [s, show 2 * m - 1 ≠ 0 by omega, show (-((2 * m - 1 : ℕ) : ℂ)) ≠ 1 from fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith]) hcomp_ne
  rw [rayClass_one_lFunction, (rayClassLFunctionData _).analyticOrderAt_invGammaFactor_eq_count,
    rayClassLFunctionData_gammaR, rayClassLFunctionData_gammaC,
    PrimitiveRayClassCharacter.conductor_one, Modulus.one_infinitePart, Finset.card_empty,
    Nat.sub_zero, Multiset.replicate_zero, add_zero, countP_replicate_zero_eq,
    countP_replicate_zero_eq, ite_eq_left (⟨2 * m - 1, by simp [s]⟩ : ∃ n : ℕ, s + 0 = -(n : ℂ))]
    at hord
  have hnot_even : ¬ ∃ n : ℕ, s + 0 = -(2 * (n : ℂ)) := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [s, add_zero, neg_re, natCast_re, mul_re, re_ofNat, im_ofNat, zero_mul,
      sub_zero] at hre
    have : 2 * m - 1 = 2 * n := by exact_mod_cast (by linarith : ((2 * m - 1 : ℕ) : ℝ) = 2 * n)
    omega
  rw [ite_eq_right hnot_even, zero_add] at hord
  by_contra hne
  have h0 := (analyticOnNhd_dedekindZetaC_compl_one (K := K) s fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith).analyticOrderAt_eq_zero.mpr hne
  rw [hord] at h0
  norm_cast at h0
  omega

end NumberField

end
