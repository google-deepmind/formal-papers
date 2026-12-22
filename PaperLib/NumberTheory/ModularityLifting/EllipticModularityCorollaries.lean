module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularityLifting.EllipticModularity.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Frobenius
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign

import PaperLib.NumberTheory.ModularityLifting.HilbertEllipticModularity
import PaperLib.NumberTheory.ModularForms.HilbertRationalNewform
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.WorkedExamples.Reduced

/-!
# Conductor-Level Modularity, Gross–Zagier–Kolyvagin, and BSD Corollaries

This module develops the arithmetic, analytic, and conditional Birch–Swinnerton-Dyer consequences
of modularity for elliptic curves over $\mathbb{Q}$ on Mathlib's `WeierstrassCurve ℚ` and
TauCeti's conductor, Frobenius, Mordell–Weil, Shafarevich–Tate, newform, and BSD APIs.

## Main declarations

- **Under standard Lean axioms, analytic, Frobenius, Mordell–Weil, modularity-transfer, and
  conductor bridges
  (`WeierstrassCurve`)**:
  `WeierstrassCurve.entireLFunctionOfCompleted`,
  `WeierstrassCurve.entireLFunctionOfCompleted_def`,
  `WeierstrassCurve.differentiable_entireLFunctionOfCompleted`,
  `WeierstrassCurve.completed_eq_entireLFunctionOfCompleted`,
  `WeierstrassCurve.entireLFunctionOfCompleted_frickeCompletedL`,
  `WeierstrassCurve.isContinuationOn_L_of_qExpansion_coeff_eq_LFunction`,
  `WeierstrassCurve.hasEntireExtension_LFunction_of_isModular`,
  `WeierstrassCurve.finite_point_iff_finrank_eq_zero`,
  `WeierstrassCurve.infinite_point_iff_finrank_pos`,
  `WeierstrassCurve.LFunction_primesEquiv_eq_frobeniusTrace`,
  `WeierstrassCurve.tateModule_frobenius_eq_of_newform`,
  `WeierstrassCurve.finite_torsionBy_sha_of_pos`,
  `WeierstrassCurve.absNorm_algorithmicConductor_curve11a2`,
  `WeierstrassCurve.conductor11_dvd_absNorm_algorithmicConductor`,
  `WeierstrassCurve.absNorm_algorithmicConductor_curve37a1`,
  `WeierstrassCurve.curve37a1_dvd_absNorm_algorithmicConductor`.
- **Conductor-level modularity megatheorem and bundled corollaries (`WeierstrassCurve`)**:
  `WeierstrassCurve.isModular_at_conductor`,
  `WeierstrassCurve.isModular_at_conductor_corollaries`.
- **Gross–Zagier–Kolyvagin megatheorem and corollaries (`WeierstrassCurve`)**:
  `WeierstrassCurve.gross_zagier_kolyvagin`,
  `WeierstrassCurve.gross_zagier_kolyvagin_rank_zero`,
  `WeierstrassCurve.gross_zagier_kolyvagin_rank_one`.
- **Under standard Lean axioms, conditional Birch–Swinnerton-Dyer corollaries
  (`WeierstrassCurve.BirchSwinnertonDyer`, `TauCeti.BirchSwinnertonDyerConjecture`)**:
  `finite_point_iff_apply_one_ne_zero`, `finrank_pos_iff_apply_one_eq_zero`,
  `re_apply_one_pos_of_finrank_eq_zero`, `apply_one_mul_torsion_sq_eq`,
  `finrank_pos_of_newform_fricke_rootNumber_neg_one`,
  `exists_entire_continuation_order_eq_finrank`, `finrank_pos_of_fricke_rootNumber_neg_one`,
  `TauCeti.BirchSwinnertonDyerConjecture.finite_point_iff_apply_one_ne_zero`,
  `TauCeti.BirchSwinnertonDyerConjecture.exists_entire_continuation_order_eq_finrank`.
- **Sharpness counterexamples (under standard Lean axioms) (`WeierstrassCurve`)**:
  `WeierstrassCurve.not_analyticOrderAt_eq_finrank_without_isContinuationOn`,
  `WeierstrassCurve.not_isModular_at_conductor_singular`,
  `WeierstrassCurve.not_completed_eq_entireLFunctionOfCompleted_at_zero`.

## References

- H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de Hilbert*,
  Ann. Sci. École Norm. Sup. (4) 19 (1986), 409–468.
- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84
  (1986), 225–320.
- V. A. Kolyvagin, *Euler systems*, in *The Grothendieck Festschrift*, Vol. II, Progr. Math. 87,
  Birkhäuser, 1990, 435–483.
- A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. 141 (1995),
  443–551.
- C. Breuil, B. Conrad, F. Diamond, and R. Taylor, *On the modularity of elliptic curves over
  $\mathbb{Q}$: wild $3$-adic exercises*, J. Amer. Math. Soc. 14 (2001), 843–939.
* Massimo Bertolini, Matteo Longo, Rodolfo Venerucci, *The anticyclotomic main conjectures for
  elliptic curves*, arXiv:2306.17784 (2023) (source licensed under CC BY 4.0).
-/

public section

open UpperHalfPlane ValuativeRel

namespace WeierstrassCurve

/-! ### standard Lean axioms Analytic Bridges -/

/-- Uncompleted `L`-function reconstructed from a completed `L`-function `Λ` of conductor `N`,
defined by `N ^ (-s / 2) * (2π) ^ s * Γ(s)⁻¹ * Λ(s)`. -/
noncomputable def entireLFunctionOfCompleted (N : ℕ) (Λ : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((N : ℂ) ^ (-(s / 2))) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * Λ s

/-- Definitional unfolding of `WeierstrassCurve.entireLFunctionOfCompleted`. -/
theorem entireLFunctionOfCompleted_def (N : ℕ) (Λ : ℂ → ℂ) (s : ℂ) :
    entireLFunctionOfCompleted N Λ s =
      ((N : ℂ) ^ (-(s / 2))) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * Λ s := by rfl

/-- If `Λ` is entire and `N ≠ 0`, then `WeierstrassCurve.entireLFunctionOfCompleted N Λ` is entire
on `ℂ`, since `s ↦ (Complex.Gamma s)⁻¹` is entire. -/
theorem differentiable_entireLFunctionOfCompleted {N : ℕ} (hN : N ≠ 0) {Λ : ℂ → ℂ}
    (hΛ : Differentiable ℂ Λ) :
    Differentiable ℂ (entireLFunctionOfCompleted N Λ) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h1 : Differentiable ℂ (fun s : ℂ ↦ (N : ℂ) ^ (-(s / 2))) :=
    Differentiable.const_cpow (differentiable_id.div_const 2).neg (Or.inl hNc)
  have h2 : Differentiable ℂ (fun s : ℂ ↦ (2 * Real.pi : ℂ) ^ s) :=
    Differentiable.const_cpow differentiable_id (Or.inl h2π)
  exact ((h1.mul h2).mul Complex.differentiable_one_div_Gamma).mul hΛ

/-- Away from the poles of `Complex.Gamma` (nonpositive integers), multiplying
`entireLFunctionOfCompleted N Λ s` by the archimedean and conductor factor
`N ^ (s / 2) * (2π) ^ (-s) * Γ(s)` recovers `Λ s`. -/
theorem completed_eq_entireLFunctionOfCompleted {N : ℕ} (hN : N ≠ 0) (Λ : ℂ → ℂ) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    Λ s = (N : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
      entireLFunctionOfCompleted N Λ s := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  rw [entireLFunctionOfCompleted_def]
  have hNmul : (N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-(s / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ hNc, add_neg_cancel, Complex.cpow_zero]
  have h2πmul : (2 * Real.pi : ℂ) ^ (-s) * (2 * Real.pi : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ h2π, neg_add_cancel, Complex.cpow_zero]
  have hΓmul : Complex.Gamma s * (Complex.Gamma s)⁻¹ = 1 := mul_inv_cancel₀ hΓ
  calc
    Λ s = 1 * 1 * 1 * Λ s := by ring
    _ = ((N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-(s / 2))) *
          ((2 * Real.pi : ℂ) ^ (-s) * (2 * Real.pi : ℂ) ^ s) *
          (Complex.Gamma s * (Complex.Gamma s)⁻¹) * Λ s := by
      rw [hNmul, h2πmul, hΓmul]
    _ = (N : ℂ) ^ (s / 2) * (2 * Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          ((N : ℂ) ^ (-(s / 2)) * (2 * Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * Λ s) := by
      ring

/-- Applying `entireLFunctionOfCompleted` to the level-`N` Fricke completed `L`-function of any
positive-weight cusp form recovers Mathlib's entire modular `L`-function `ModularForm.L` on all
of `ℂ`. -/
theorem entireLFunctionOfCompleted_frickeCompletedL {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ k) (s : ℂ) :
    entireLFunctionOfCompleted N
      (CuspForm.frickeCompletedL f (N.toPNat (NeZero.pos N))) s = ModularForm.L hk f s := by
  have hdiff1 : Differentiable ℂ
      (entireLFunctionOfCompleted N (CuspForm.frickeCompletedL f (N.toPNat (NeZero.pos N)))) :=
    differentiable_entireLFunctionOfCompleted (NeZero.ne N)
      (CuspForm.differentiable_frickeCompletedL f (N.toPNat (NeZero.pos N)))
  have hdiff2 : Differentiable ℂ (ModularForm.L hk f) := CuspForm.differentiable_L hk f
  have heq : entireLFunctionOfCompleted N
      (CuspForm.frickeCompletedL f (N.toPNat (NeZero.pos N))) = ModularForm.L hk f := by
    refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff1).eq_of_eventuallyEq (z₀ := 1)
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff2) ?_
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 0 < z.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 0 < (1 : ℂ).re),
        fun z (hz : 0 < z.re) ↦ ?_⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [entireLFunctionOfCompleted_def,
      CuspForm.frickeCompletedL_eq_cpow_mul_Λ f (N.toPNat (NeZero.pos N)) hk z,
      show ((N.toPNat (NeZero.pos N) : ℕ+) : ℕ) = N from rfl,
      ModularForm.L_apply_of_ne_zero hk f hz0, Complex.Gammaℂ_def]
    have hNmul : (N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ (z / 2) = 1 := by
      rw [← Complex.cpow_add _ _ hNc, neg_add_cancel, Complex.cpow_zero]
    have h2πinv : ((2 * Real.pi : ℂ) ^ (-z))⁻¹ = (2 * Real.pi : ℂ) ^ z := by
      rw [Complex.cpow_neg, inv_inv]
    calc
      (N : ℂ) ^ (-(z / 2)) * (2 * Real.pi : ℂ) ^ z * (Complex.Gamma z)⁻¹ *
          ((N : ℂ) ^ (z / 2) * ModularForm.Λ hk f z)
        = ((N : ℂ) ^ (-(z / 2)) * (N : ℂ) ^ (z / 2)) *
            (ModularForm.Λ hk f z * ((2 * Real.pi : ℂ) ^ z * (Complex.Gamma z)⁻¹)) := by ring
      _ = ModularForm.Λ hk f z * (2 / (2 * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z)) := by
        rw [hNmul, one_mul, mul_assoc (2 : ℂ), div_mul_eq_div_div,
          div_self (by norm_num : (2 : ℂ) ≠ 0), one_div, mul_inv, h2πinv]
  exact congrFun heq s

/-- **Under standard Lean axioms, continuation bridge for a matching newform**: if a weight-`2`
newform `f` of level
`N` has `q`-expansion coefficients equal to `E.LFunction`, then Mathlib's entire modular
`L`-function `ModularForm.L (two_pos) f.toCuspForm` is an analytic continuation of
`LSeries ((↑) ∘ E.LFunction)` to all of `ℂ`. -/
theorem isContinuationOn_L_of_qExpansion_coeff_eq_LFunction {E : WeierstrassCurve ℚ}
    {N : ℕ} [NeZero N] {f : HeckeRing.GL2.Newform N 2}
    (hf : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) :
    LSeries.IsContinuationOn ((↑) ∘ E.LFunction)
      (ModularForm.L (two_pos : (0 : ℤ) < 2) f.toCuspForm) Set.univ := by
  have hcoeff : (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) = ((↑) ∘ E.LFunction) :=
    funext hf
  have hExt := CuspForm.hasEntireExtension_qExpansion_coeff f.toCuspForm
  obtain ⟨G, hG⟩ := hExt.exists_isContinuationOn_univ
  have hGdiff : Differentiable ℂ G :=
    Complex.analyticOnNhd_univ_iff_differentiable.mp hG.analyticOnNhd
  have habsc : LSeries.abscissaOfAbsConv
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤ ((3 / 2 : ℝ) : EReal) := by
    have h := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm
    have h32 : ((2 + 1) / 2 : ℝ) = 3 / 2 := by norm_num
    simpa [h32] using h
  have hGeq : G = ModularForm.L (two_pos : (0 : ℤ) < 2) f.toCuspForm := by
    have h := CuspForm.eq_strictWidthInfty_cpow_mul_L f.toCuspForm (two_pos : (0 : ℤ) < 2)
      hGdiff fun {s} hs ↦ by
        have hs' : LSeries.abscissaOfAbsConv
            (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) < s.re := by
          refine habsc.trans_lt ?_
          have hs2 : (3 / 2 : ℝ) < s.re := by
            have : ((2 : ℤ) : ℝ) / 2 + 1 = 2 := by norm_num
            linarith
          exact_mod_cast hs2
        exact hG.eq_LSeries (Set.mem_univ s) (by simpa using hs')
    simpa using h
  rw [← hGeq]
  simpa [hcoeff] using hG

/-! ### standard Lean axioms Mordell–Weil, Shafarevich–Tate, Frobenius, and Conductor Bridges
-/

/-- **Rank-zero finiteness equivalence (under standard Lean axioms)**: by the Mordell–Weil
theorem, the group
`E(ℚ)` of rational points of an elliptic curve over `ℚ` is finite if and only if its
`ℤ`-rank `Module.finrank ℤ E.toAffine.Point` is `0`. -/
theorem finite_point_iff_finrank_eq_zero (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite E.toAffine.Point ↔ Module.finrank ℤ E.toAffine.Point = 0 := by
  have hfin : Module.Finite ℤ E.toAffine.Point :=
    WeierstrassCurve.Affine.moduleFinite_point_of_numberField
  have htors : Finite (AddCommGroup.torsion E.toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  refine ⟨fun _ ↦ ?_, fun hrank ↦ ?_⟩
  · refine Module.finrank_eq_zero_iff.mpr fun P ↦ ?_
    obtain ⟨n, hn, hP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite P)
    exact ⟨(n : ℤ), Int.natCast_ne_zero.mpr hn.ne', by simpa using hP⟩
  · refine Finite.of_surjective (AddCommGroup.torsion E.toAffine.Point).subtype fun P ↦ ?_
    obtain ⟨a, ha, hP⟩ := Module.finrank_eq_zero_iff.mp hrank P
    refine ⟨⟨P, ?_⟩, rfl⟩
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, ?_⟩
    rcases Int.natAbs_eq a with h | h
    · exact_mod_cast (show (a.natAbs : ℤ) • P = 0 by rw [← h]; exact hP)
    · have hneg : -(a.natAbs : ℤ) • P = 0 := by rw [← h]; exact hP
      have hpos : (a.natAbs : ℤ) • P = 0 := by
        simpa [neg_zsmul] using congrArg Neg.neg hneg
      exact_mod_cast hpos

/-- **Positive-rank infinitude equivalence (under standard Lean axioms)**: the Mordell–Weil group
`E(ℚ)` is infinite
if and only if `0 < Module.finrank ℤ E.toAffine.Point`. -/
theorem infinite_point_iff_finrank_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Infinite E.toAffine.Point ↔ 0 < Module.finrank ℤ E.toAffine.Point := by
  rw [← not_finite_iff_infinite, E.finite_point_iff_finrank_eq_zero, Nat.pos_iff_ne_zero]

/-- **Base case (under standard Lean axioms) for `Sha(E/ℚ)`**: for every elliptic curve `E` over `ℚ`
and every positive
integer `m`, the `m`-torsion subgroup `Sha(E/ℚ)[m]` is finite. -/
theorem finite_torsionBy_sha_of_pos (E : WeierstrassCurve ℚ) [E.IsElliptic] {m : ℕ} (hm : 0 < m) :
    Finite (AddSubgroup.torsionBy E.sha m) := by
  have : NeZero m := ⟨hm.ne'⟩
  exact E.finite_torsionBy_sha m

private lemma natCard_residueField_adicCompletionIntegers_eq
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact (q : ℕ).Prime := ⟨q.prop⟩
  have e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma natCard_residueField_adicCompletion_eq
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Nat.card 𝓀[v.adicCompletion ℚ] = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  have e := IsLocalRing.ResidueField.mapEquiv
    (v.integerEquivAdicCompletionIntegers (K := ℚ))
  rw [Nat.card_congr e.toEquiv, natCard_residueField_adicCompletionIntegers_eq]

private lemma finsetProd_apply_one_and_prime {ι : Type*} (s : Finset ι)
    (g : ι → ArithmeticFunction ℤ) (hg1 : ∀ i, g i 1 = 1) {q : ℕ} (hq : q.Prime) :
    (∏ i ∈ s, g i) 1 = 1 ∧ (∏ i ∈ s, g i) q = ∑ i ∈ s, g i q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ArithmeticFunction.one_apply_ne hq.ne_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
        hg1 a, ih.1, mul_one]
    · rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun d e ↦ g a d * (∏ i ∈ t, g i) e),
        hq.divisors, Finset.sum_pair hq.ne_one.symm, Nat.div_one, Nat.div_self hq.pos,
        hg1 a, ih.1, one_mul, mul_one, ih.2, add_comm]

private lemma coeff_one_localPowerSeries_eq_frobeniusTrace (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localPowerSeries R).coeff 1 = ((W.minimal R).reduction R).frobeniusTrace := by
  have hpoly_coeff0 : (W.localPolynomial R).coeff 0 = 1 := by
    by_cases hgood : (W.minimal R).HasGoodReduction R
    · rw [W.localPolynomial_eq_of_hasGoodReduction R hgood]
      simp
    · rw [W.localPolynomial_eq_of_not_hasGoodReduction R hgood]
      simp
  have hpoly_coeff1 :
      (W.localPolynomial R).coeff 1 = -((W.minimal R).reduction R).frobeniusTrace := by
    by_cases hgood : (W.minimal R).HasGoodReduction R
    · rw [W.localPolynomial_eq_of_hasGoodReduction R hgood]
      simp [Polynomial.coeff_one]
    · rw [W.localPolynomial_eq_of_not_hasGoodReduction R hgood]
      simp [Polynomial.coeff_one]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1
      (by rw [Polynomial.constantCoeff_coe]; exact hpoly_coeff0)
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at hc1
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, hpoly_coeff0, one_mul,
    constantCoeff_localPowerSeries, mul_one, Polynomial.coeff_coe, hpoly_coeff1] at hc1
  linarith

/-- **standard Lean axioms Frobenius trace identification**: at every height-one prime `p` of
`ℤ` (corresponding
to the rational prime `q = Rat.HeightOneSpectrum.primesEquiv p`), the `q`-th coefficient of
`E.LFunction` equals the Frobenius trace of the reduction of a `p`-minimal model of `E`. -/
theorem LFunction_primesEquiv_eq_frobeniusTrace (E : WeierstrassCurve ℚ)
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    E.LFunction (Rat.HeightOneSpectrum.primesEquiv p) =
      (((E.baseChange (p.adicCompletion ℚ)).minimal 𝒪[p.adicCompletion ℚ]).reduction
        𝒪[p.adicCompletion ℚ]).frobeniusTrace := by
  classical
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv p
  have hq : (q : ℕ).Prime := q.prop
  have : Fact (q : ℕ).Prime := ⟨hq⟩
  let qfun : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have hqfun_eq : ∀ v, qfun v = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
    natCard_residueField_adicCompletionIntegers_eq
  have hqfun_inj : Function.Injective qfun := fun v₁ v₂ h ↦ by
    rw [hqfun_eq, hqfun_eq] at h
    exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  have hNorth : Northcott qfun := ⟨fun C ↦ (Set.finite_Iic C).preimage hqfun_inj.injOn⟩
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qfun
    (fun v ↦ (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    (fun v ↦ (E.baseChange (v.adicCompletion ℚ)).constantCoeff_localPowerSeries
      (v.adicCompletionIntegers ℚ))
    (q : ℕ)
  obtain ⟨s, hs_eq, hp_mem⟩ := (htend.and (Filter.eventually_ge_atTop ({p} : Finset _))).exists
  have hprod := (finsetProd_apply_one_and_prime s
    (fun v ↦ (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ))
    (fun v ↦ (E.baseChange (v.adicCompletion ℚ)).isMultiplicative_localEulerFactor
      (v.adicCompletionIntegers ℚ) |>.map_one) hq).2
  have hL : E.LFunction (q : ℕ) =
      ∑ v ∈ s, (E.baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) (q : ℕ) := by
    have hs_eq' :
        (∏ v ∈ s, (E.baseChange (v.adicCompletion ℚ)).localEulerFactor
          (v.adicCompletionIntegers ℚ)) (q : ℕ) = E.LFunction (q : ℕ) := by
      rw [WeierstrassCurve.LFunction]
      simp only [localEulerFactor]
      convert hs_eq using 2
      congr 1
      funext v
      congr 2
      have halg :
          (v.instAlgebraAdicCompletion (K := ℚ)) = DivisionRing.toRatAlgebra :=
        Subsingleton.elim _ _
      rw [halg]
    rw [← hs_eq']
    exact hprod
  have hsum :
      ∑ v ∈ s, (E.baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) (q : ℕ) =
      (E.baseChange (p.adicCompletion ℚ)).localEulerFactor
        (p.adicCompletionIntegers ℚ) (q : ℕ) := by
    refine Finset.sum_eq_single p (fun v _ hvp ↦ ?_) (fun hnp ↦ absurd (hp_mem (by simp)) hnp)
    rw [localEulerFactor]
    have hqv : ((Rat.HeightOneSpectrum.primesEquiv v : ℕ)).Prime :=
      (Rat.HeightOneSpectrum.primesEquiv v).prop
    have hqveq : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
        (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := hqfun_eq v
    rw [hqveq, ArithmeticFunction.ofPowerSeries_apply hqv.one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hq.ne_one hk.symm
      have hdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ (q : ℕ) :=
        hk ▸ dvd_pow_self _ hk0
      have heq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = (q : ℕ) :=
        (Nat.prime_dvd_prime_iff_eq hqv hq).mp hdvd
      exact hvp (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext heq))
  have hfin_res : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)) := by
    have e : IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ) ≃+* ZMod (q : ℕ) :=
      (IsLocalRing.ResidueField.mapEquiv
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p).toRingEquiv).trans
        PadicInt.residueField
    exact Finite.of_equiv (ZMod (q : ℕ)) e.symm.toEquiv
  have hlocal :
      (E.baseChange (p.adicCompletion ℚ)).localEulerFactor (p.adicCompletionIntegers ℚ) (q : ℕ) =
        (((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).reduction
          (p.adicCompletionIntegers ℚ)).frobeniusTrace := by
    rw [localEulerFactor, natCard_residueField_adicCompletionIntegers_eq p]
    simpa [pow_one] using
      (ArithmeticFunction.ofPowerSeries_apply_pow hq.one_lt
        ((E.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)) 1).trans
        (coeff_one_localPowerSeries_eq_frobeniusTrace (p.adicCompletionIntegers ℚ)
          (E.baseChange (p.adicCompletion ℚ)))
  rw [hL, hsum, hlocal]
  have transport (S : Subring (p.adicCompletion ℚ))
      [IsDiscreteValuationRing S] [IsFractionRing S (p.adicCompletion ℚ)]
      [Finite (IsLocalRing.ResidueField S)]
      (hS : S = 𝒪[p.adicCompletion ℚ]) :
      (((E.baseChange (p.adicCompletion ℚ)).minimal S).reduction S).frobeniusTrace =
        (((E.baseChange (p.adicCompletion ℚ)).minimal 𝒪[p.adicCompletion ℚ]).reduction
          𝒪[p.adicCompletion ℚ]).frobeniusTrace := by
    subst S
    rfl
  have : IsDiscreteValuationRing (p.adicCompletionIntegers ℚ).toSubring :=
    inferInstanceAs (IsDiscreteValuationRing (p.adicCompletionIntegers ℚ))
  have : IsFractionRing (p.adicCompletionIntegers ℚ).toSubring (p.adicCompletion ℚ) :=
    inferInstanceAs (IsFractionRing (p.adicCompletionIntegers ℚ) (p.adicCompletion ℚ))
  have : Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ).toSubring) :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ)))
  exact transport (p.adicCompletionIntegers ℚ).toSubring
    (p.integer_eq_adicCompletionIntegers (K := ℚ)).symm

/-- **Concrete (under standard Lean axioms) conductor witness**: the algorithmic conductor of
  `11.a2`
(`y² + y = x³ - x² - 10x - 20`) has absolute norm `11`. -/
theorem absNorm_algorithmicConductor_curve11a2 :
    Ideal.absNorm
      ((TauCeti.WorkedExamples.curve11a2.baseChange ℚ).algorithmicConductor ℤ) = 11 := by
  have hmin := TauCeti.WorkedExamples.isReducedMinimal_curve11a2.isGlobalMinimal
  have h11 : Nat.Prime 11 := by decide
  have hdvd11 : 11 ∣ Ideal.absNorm
      ((TauCeti.WorkedExamples.curve11a2.baseChange ℚ).algorithmicConductor ℤ) := by
    rw [hmin.dvd_absNorm_algorithmicConductor_iff rfl h11, TauCeti.WorkedExamples.Δ_curve11a2]
    norm_num
  have hnot121 : ¬ (11 ^ 2 ∣ Ideal.absNorm
      ((TauCeti.WorkedExamples.curve11a2.baseChange ℚ).algorithmicConductor ℤ)) := by
    rw [hmin.sq_dvd_absNorm_algorithmicConductor_iff rfl h11, TauCeti.WorkedExamples.Δ_curve11a2,
      TauCeti.WorkedExamples.c₄_curve11a2]
    norm_num
  have hdvdΔ : Ideal.absNorm
      ((TauCeti.WorkedExamples.curve11a2.baseChange ℚ).algorithmicConductor ℤ) ∣ 11 ^ 5 := by
    have hI := algorithmicConductor_dvd_minimalDiscriminantIdeal (O := ℤ)
      (TauCeti.WorkedExamples.curve11a2.baseChange ℚ)
    rw [TauCeti.WorkedExamples.minimalDiscriminantIdeal_curve11a2] at hI
    have hN := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hI)
    simpa [Ideal.absNorm_span_singleton] using hN
  obtain ⟨k, hk5, hk⟩ := (Nat.dvd_prime_pow h11).mp hdvdΔ
  rw [hk] at hdvd11 hnot121 ⊢
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num at hdvd11
  have hk2 : k < 2 := by
    by_contra h
    exact hnot121 (Nat.pow_dvd_pow 11 (by omega))
  have : k = 1 := by omega
  simp [this]

/-- **Concrete (under standard Lean axioms) conductor witness**: `11` divides the algorithmic
conductor norm of
`TauCeti.WorkedExamples.curve11a2`. -/
theorem conductor11_dvd_absNorm_algorithmicConductor :
    11 ∣ Ideal.absNorm
      ((TauCeti.WorkedExamples.curve11a2.baseChange ℚ).algorithmicConductor ℤ) := by
  rw [absNorm_algorithmicConductor_curve11a2]

/-- **Concrete (under standard Lean axioms) conductor witness**: the algorithmic conductor of
  `37.a1`
(`y² + y = x³ - x`) has absolute norm `37`. -/
theorem absNorm_algorithmicConductor_curve37a1 :
    Ideal.absNorm
      ((TauCeti.WorkedExamples.curve37a1.baseChange ℚ).algorithmicConductor ℤ) = 37 := by
  have hmin := TauCeti.WorkedExamples.isReducedMinimal_curve37a1.isGlobalMinimal
  have h37 : Nat.Prime 37 := by decide
  have hdvd37 : 37 ∣ Ideal.absNorm
      ((TauCeti.WorkedExamples.curve37a1.baseChange ℚ).algorithmicConductor ℤ) := by
    rw [hmin.dvd_absNorm_algorithmicConductor_iff rfl h37, TauCeti.WorkedExamples.Δ_curve37a1]
    norm_num
  have hdvdΔ : Ideal.absNorm
      ((TauCeti.WorkedExamples.curve37a1.baseChange ℚ).algorithmicConductor ℤ) ∣ 37 := by
    have hI := algorithmicConductor_dvd_minimalDiscriminantIdeal (O := ℤ)
      (TauCeti.WorkedExamples.curve37a1.baseChange ℚ)
    rw [TauCeti.WorkedExamples.minimalDiscriminantIdeal_curve37a1] at hI
    have hN := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hI)
    simpa [Ideal.absNorm_span_singleton] using hN
  exact Nat.dvd_antisymm hdvdΔ hdvd37

/-- **Concrete (under standard Lean axioms) conductor witness**: `37` divides the algorithmic
conductor norm of
`TauCeti.WorkedExamples.curve37a1`. -/
theorem curve37a1_dvd_absNorm_algorithmicConductor :
    37 ∣ Ideal.absNorm
      ((TauCeti.WorkedExamples.curve37a1.baseChange ℚ).algorithmicConductor ℤ) := by
  rw [absNorm_algorithmicConductor_curve37a1]

/-- **standard Lean axioms Frobenius–Hecke compatibility at primes of good reduction**: any
weight-`2`
newform `f` of level `N` matching `E.LFunction` satisfies `a_q(f) = a_q(E)` at every prime `p` of
good reduction (`q = primesEquiv p`), and every arithmetic Frobenius lift `σ ∈ Gal(ℚ_q^{alg}/ℚ_q)`
obeys `σ²(P) = a_q(E) • σ(P) - q • P` on all prime-to-`q` torsion points `P`. -/
theorem tateModule_frobenius_eq_of_newform (E : WeierstrassCurve ℚ)
    {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (hf : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ))
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    let K := p.adicCompletion ℚ
    let W := (E.baseChange K).minimal 𝒪[K]
    W.HasGoodReduction 𝒪[K] →
      let q : ℕ := Rat.HeightOneSpectrum.primesEquiv p
      (qExpansion 1 f.toCuspForm).coeff q = ((W.reduction 𝒪[K]).frobeniusTrace : ℂ) ∧
      ∀ [DecidableEq (AlgebraicClosure K)]
        {σ : Gal(AlgebraicClosure K / K)}, TauCeti.IsArithFrobeniusLift K σ →
        ∀ {n : ℕ}, (n : 𝓀[K]) ≠ 0 →
        ∀ {P : (W⁄(AlgebraicClosure K)).toAffine.Point}, n • P = 0 →
          Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom P) =
            E.LFunction q • Affine.Point.map σ.toAlgHom P - q • P := by
  intro K W hgood
  have htr := E.LFunction_primesEquiv_eq_frobeniusTrace p
  refine ⟨by rw [hf, htr], ?_⟩
  intro _ σ hσ n hn P hP
  have hfrob := Affine.Point.map_map_eq_of_isArithFrobeniusLift
    (W := (E.baseChange (p.adicCompletion ℚ)).minimal 𝒪[p.adicCompletion ℚ]) hgood hσ hn hP
  rw [htr, ← natCard_residueField_adicCompletion_eq p]
  exact hfrob

/-- **Under standard Lean axioms, entire analytic continuation from modularity**: if
`E.IsModular`, then `E.LFunction`
admits an entire continuation to `ℂ`. -/
theorem hasEntireExtension_LFunction_of_isModular (E : WeierstrassCurve ℚ) (hmod : E.IsModular) :
    LSeries.HasEntireExtension ((↑) ∘ E.LFunction) := by
  obtain ⟨N, hN, f, -, hf⟩ := (isModular_iff E).mp hmod
  have hcoeff : (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) = ((↑) ∘ E.LFunction) :=
    funext hf
  have h := CuspForm.hasEntireExtension_qExpansion_coeff f.toCuspForm
  simpa [hcoeff] using h

/-! ### Conductor-Level Modularity Corollary (Carayol; BCDT) -/

/-- **Conductor-level modularity theorem for elliptic curves over `ℚ`** (Carayol 1986; Wiles 1995;
Taylor–Wiles 1995; Breuil–Conrad–Diamond–Taylor 2001): every elliptic curve `E` over `ℚ` admits a
normalized weight-`2` trivial-nebentypus cuspidal newform of exact level equal to the algorithmic
conductor norm `Ideal.absNorm (E.algorithmicConductor ℤ)` whose Fourier coefficients match
`E.LFunction`. -/
@[megatheorem_corollary]
theorem isModular_at_conductor (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (_ : NeZero (Ideal.absNorm (E.algorithmicConductor ℤ)))
      (f : HeckeRing.GL2.Newform (Ideal.absNorm (E.algorithmicConductor ℤ)) 2),
      f.χ = 1 ∧ ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ) :=
  by
    obtain ⟨S, hS_empty, hmod⟩ :=
      PaperLib.HilbertModular.exists_finset_j_not_isStronglyHilbertModular_of_isTotallyReal ℚ
    have hS : S = ∅ := hS_empty (by rw [Module.finrank_self]; decide)
    exact PaperLib.HilbertModular.exists_newform_of_isStronglyHilbertModular_rat E
      (hmod E (by rw [hS]; exact Finset.notMem_empty _))

/-- **Conductor-level modularity consequences (uniqueness, level bound `N_E ≥ 2`, and Fontaine's
bad-reduction prime theorem)**: for every elliptic curve `E` over `ℚ`,
1. every weight-`2` trivial-nebentypus newform `g` of level `M` matching `E.LFunction` has exact
   level `M = Ideal.absNorm (E.algorithmicConductor ℤ)`;
2. `2 ≤ Ideal.absNorm (E.algorithmicConductor ℤ)`; and
3. `E` has bad reduction at some height-one prime of `ℤ`. -/
@[megatheorem_corollary]
theorem isModular_at_conductor_corollaries (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∀ {M : ℕ} [NeZero M] (g : HeckeRing.GL2.Newform M 2), g.χ = 1 →
        (∀ n : ℕ, (qExpansion 1 g.toCuspForm).coeff n = (E.LFunction n : ℂ)) →
        M = Ideal.absNorm (E.algorithmicConductor ℤ)) ∧
      2 ≤ Ideal.absNorm (E.algorithmicConductor ℤ) ∧
      ∃ v : IsDedekindDomain.HeightOneSpectrum ℤ,
        ¬ (E.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) := by
  obtain ⟨hN, f, hfχ, hf⟩ := E.isModular_at_conductor
  have h2 : 2 ≤ Ideal.absNorm (E.algorithmicConductor ℤ) := by
    generalize Ideal.absNorm (E.algorithmicConductor ℤ) = M at hN f ⊢
    rcases M with _ | _ | M
    · exact absurd rfl hN.ne
    · exact (HeckeRing.GL2.isEmpty_newform_one_two.false f).elim
    · omega
  refine ⟨fun g hgχ hg ↦
      (newform_level_eq_and_coe_eq_of_qExpansion_coeff_eq_LFunction hgχ hfχ hg hf).1,
    h2, E.one_lt_absNorm_algorithmicConductor_iff.mp (lt_of_lt_of_le one_lt_two h2)⟩

/-! ### Proved Megatheorem 2: Gross–Zagier–Kolyvagin Theorem -/

/-- **Gross–Zagier–Kolyvagin theorem** (Gross–Zagier 1986; Kolyvagin 1988, 1990; BCDT 2001): if
an analytic continuation `F` of the Hasse–Weil `L`-series of an elliptic curve `E` over `ℚ` to a
connected open set `U ∋ 1` has analytic order of vanishing at most `1` at `s = 1`, then the order
of vanishing equals the Mordell–Weil rank of `E(ℚ)` and the Shafarevich–Tate group `Sha(E/ℚ)` is
finite. -/
megatheorem gross_zagier_kolyvagin (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (hord : analyticOrderAt F 1 ≤ 1) :
    analyticOrderAt F 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) ∧ Finite E.sha

/-- **Analytic rank `0` implies finite `E(ℚ)` and finite `Sha(E/ℚ)`** (Kolyvagin; BCDT). -/
@[megatheorem_corollary]
theorem gross_zagier_kolyvagin_rank_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) (hF1 : F 1 ≠ 0) :
    Module.finrank ℤ E.toAffine.Point = 0 ∧ Finite E.toAffine.Point ∧ Finite E.sha := by
  have hord0 : analyticOrderAt F 1 = 0 := (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero.mpr hF1
  obtain ⟨heq, hsha⟩ := E.gross_zagier_kolyvagin hF h₁ (by rw [hord0]; exact zero_le_one)
  have hrank : Module.finrank ℤ E.toAffine.Point = 0 := by
    rw [hord0] at heq
    exact Nat.cast_eq_zero.mp heq.symm
  exact ⟨hrank, E.finite_point_iff_finrank_eq_zero.mpr hrank, hsha⟩

/-- **Analytic rank `1` implies Mordell–Weil rank `1`, infinite `E(ℚ)`, and finite `Sha(E/ℚ)`**
(Gross–Zagier; Kolyvagin; BCDT). -/
@[megatheorem_corollary]
theorem gross_zagier_kolyvagin_rank_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (hF1 : F 1 = 0) (hF1' : deriv F 1 ≠ 0) :
    Module.finrank ℤ E.toAffine.Point = 1 ∧ Infinite E.toAffine.Point ∧ Finite E.sha := by
  have hord1 : analyticOrderAt F 1 = 1 :=
    (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hF1 hF1'
  obtain ⟨heq, hsha⟩ := E.gross_zagier_kolyvagin hF h₁ hord1.le
  have hrank : Module.finrank ℤ E.toAffine.Point = 1 := by
    rw [hord1] at heq
    exact Nat.cast_inj.mp heq.symm
  refine ⟨hrank, E.infinite_point_iff_finrank_pos.mpr (by omega), hsha⟩

/-! ### standard Lean axioms Conditional Birch–Swinnerton-Dyer Corollaries -/

namespace BirchSwinnertonDyer

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {F : ℂ → ℂ} {U : Set ℂ}

/-- **standard Lean axioms BSD finiteness criterion**: under `E.BirchSwinnertonDyer`, the
Mordell–Weil group
`E(ℚ)` is finite if and only if the `L`-function does not vanish at `s = 1`. -/
theorem finite_point_iff_apply_one_ne_zero (h : E.BirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    Finite E.toAffine.Point ↔ F 1 ≠ 0 :=
  E.finite_point_iff_finrank_eq_zero.trans (h.apply_one_ne_zero_iff hF h₁).symm

/-- **standard Lean axioms BSD positive-rank criterion**: under `E.BirchSwinnertonDyer`, `E(ℚ)`
has positive
rank if and only if the `L`-function vanishes at `s = 1`. -/
theorem finrank_pos_iff_apply_one_eq_zero (h : E.BirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    0 < Module.finrank ℤ E.toAffine.Point ↔ F 1 = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← h.apply_one_ne_zero_iff hF h₁, not_not]

/-- **Under standard Lean axioms, positivity of the central value in rank `0`**: under
`E.BirchSwinnertonDyer`, if
`Sha(E/ℚ)` is finite and `E(ℚ)` has rank `0`, then `0 < (F 1).re`. -/
theorem re_apply_one_pos_of_finrank_eq_zero (h : E.BirchSwinnertonDyer) [Finite E.sha]
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (h₀ : Module.finrank ℤ E.toAffine.Point = 0) :
    0 < (F 1).re := by
  rw [h.apply_one_eq_bsdQuotient hF h₁ h₀, Complex.ofReal_re]
  exact E.bsdQuotient_pos

/-- **Under standard Lean axioms, cleared-denominator BSD formula in rank `0`**: under
`E.BirchSwinnertonDyer`, if
`Sha(E/ℚ)` is finite and `E(ℚ)` has rank `0`, then
`F 1 * (#E(ℚ)_tors)² = Ω(E) * #Sha(E/ℚ) * ∏_p c_p`. -/
theorem apply_one_mul_torsion_sq_eq (h : E.BirchSwinnertonDyer) [Finite E.sha]
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (h₀ : Module.finrank ℤ E.toAffine.Point = 0) :
    F 1 * (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℂ) ^ 2 =
      ((E.minimalRealPeriod * Nat.card E.sha * E.tamagawaProduct (R := ℤ) : ℝ) : ℂ) := by
  have htors_fin : Finite (AddCommGroup.torsion E.toAffine.Point) :=
    WeierstrassCurve.Affine.finite_torsion
  have htors_ne : (Nat.card (AddCommGroup.torsion E.toAffine.Point) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmod_rank : Module.finrank ℤ (Affine.PointModTorsion E.toAffine) = 0 := by
    change Module.finrank ℤ (E.toAffine.Point ⧸ Submodule.torsion ℤ E.toAffine.Point) = 0
    rw [finrank_quotient_eq_of_le_torsion le_rfl, h₀]
  have hreg : E.toAffine.regulator = 1 :=
    Affine.regulator_eq_one_of_finrank_eq_zero E.toAffine hmod_rank
  rw [h.apply_one_eq_bsdQuotient hF h₁ h₀, E.bsdQuotient_def, hreg, mul_one]
  exact_mod_cast div_mul_cancel₀
    (E.minimalRealPeriod * (Nat.card E.sha : ℝ) * (E.tamagawaProduct (R := ℤ) : ℝ))
    (pow_ne_zero 2 htors_ne)

/-- **Under standard Lean axioms, parity consequence for an explicit newform**: under
`E.BirchSwinnertonDyer`, if a
weight-`2` trivial-nebentypus newform `f` matches `E.LFunction` and has root number
`i² * ε_N(f) = -1`, then `E(ℚ)` has positive rank and is infinite. -/
theorem finrank_pos_of_newform_fricke_rootNumber_neg_one (h : E.BirchSwinnertonDyer)
    {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) (hfχ : f.χ = 1)
    (hf : ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ))
    (hw : Complex.I ^ (2 : ℤ) * f.frickeSign hfχ = -1) :
    0 < Module.finrank ℤ E.toAffine.Point ∧ Infinite E.toAffine.Point := by
  have hsign : Complex.I ^ (2 : ℤ) * f.frickePseudoEigenvalue ≠ 1 := by
    rw [f.frickePseudoEigenvalue_eq_frickeSign hfχ, hw]
    norm_num
  have hL0 : ModularForm.L (two_pos : (0 : ℤ) < 2) f.toCuspForm 1 = 0 := by
    have hL := CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul f.toCuspForm
      (two_pos : (0 : ℤ) < 2)
      (f.isSelfDual_of_χ_eq_one hfχ).normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul
      hsign
    simpa using hL
  have hpos : 0 < Module.finrank ℤ E.toAffine.Point :=
    (h.finrank_pos_iff_apply_one_eq_zero
      (isContinuationOn_L_of_qExpansion_coeff_eq_LFunction hf) (Set.mem_univ 1)).mpr hL0
  exact ⟨hpos, E.infinite_point_iff_finrank_pos.mpr hpos⟩

/-- **Under standard Lean axioms, global entire-continuation BSD rank identity**: under
`E.BirchSwinnertonDyer` and
`E.IsModular`, there is a unique entire continuation `F` of `E.LFunction` on `ℂ`, and its order of
vanishing at `s = 1` equals the Mordell–Weil rank of `E(ℚ)`. -/
theorem exists_entire_continuation_order_eq_finrank (h : E.BirchSwinnertonDyer)
    (hmod : E.IsModular) :
    ∃! F : ℂ → ℂ, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ ∧
      analyticOrderAt F 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
  obtain ⟨F, hF⟩ := (E.hasEntireExtension_LFunction_of_isModular hmod).exists_isContinuationOn_univ
  refine ⟨F, ⟨hF, h.analyticOrderAt_eq_finrank hF (Set.mem_univ 1)⟩, ?_⟩
  rintro G ⟨hG, -⟩
  exact funext fun s ↦ hG.eqOn_of_subset hF le_rfl (Set.mem_univ s)

/-- **Under standard Lean axioms, root-number `-1` parity theorem under BSD**: if
`E.BirchSwinnertonDyer` and
`E.IsModular` hold and every weight-`2` trivial-nebentypus newform attached to `E` has Fricke root
number `w = -1`, then `0 < Module.finrank ℤ E.toAffine.Point` and `Infinite E.toAffine.Point`. -/
theorem finrank_pos_of_fricke_rootNumber_neg_one (h : E.BirchSwinnertonDyer) (hmod : E.IsModular)
    (hw : ∀ (N : ℕ) [NeZero N] (f : HeckeRing.GL2.Newform N 2) (hfχ : f.χ = 1),
      (∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) →
      Complex.I ^ (2 : ℤ) * f.frickeSign hfχ = -1) :
    0 < Module.finrank ℤ E.toAffine.Point ∧ Infinite E.toAffine.Point := by
  obtain ⟨N, hN, f, hfχ, hf⟩ := (isModular_iff E).mp hmod
  exact h.finrank_pos_of_newform_fricke_rootNumber_neg_one f hfχ hf (hw N f hfχ hf)

end BirchSwinnertonDyer

/-! ### Sharpness Counterexamples (under standard Lean axioms) -/

/-- **Sharpness of `LSeries.IsContinuationOn` in Gross–Zagier–Kolyvagin and BSD**: dropping the
analytic-continuation hypothesis breaks the order-rank identity for every Weierstrass curve `E`
over `ℚ`, since the entire functions `s ↦ 1` (order `0` at `1`) and `s ↦ s - 1` (order `1` at `1`)
cannot both match `Module.finrank ℤ E.toAffine.Point`. -/
theorem not_analyticOrderAt_eq_finrank_without_isContinuationOn (E : WeierstrassCurve ℚ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ analyticOrderAt F 1 ≤ 1 ∧
      analyticOrderAt F 1 ≠ (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
  by_cases hr : Module.finrank ℤ E.toAffine.Point = 0
  · have hdiff : Differentiable ℂ (fun s : ℂ ↦ s - 1) :=
      differentiable_id.sub (differentiable_const 1)
    have hord : analyticOrderAt (fun s : ℂ ↦ s - 1) 1 = 1 :=
      (hdiff.analyticAt 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by simp)
    exact ⟨fun s ↦ s - 1, hdiff, hord.le, by rw [hord, hr]; simp⟩
  · have hord : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) 1 = 0 :=
      analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
    exact ⟨fun _ ↦ 1, differentiable_const 1, by rw [hord]; exact zero_le_one,
      by rw [hord]; exact fun heq ↦ hr (Nat.cast_eq_zero.mp heq.symm)⟩

/-- **Sharpness of `[E.IsElliptic]` in `isModular_at_conductor`**: the singular cuspidal cubic
`Y² = X³` over `ℚ` fails `IsElliptic` and is not modular. -/
theorem not_isModular_at_conductor_singular :
    ¬ cuspidalCubic.IsElliptic ∧ ¬ cuspidalCubic.IsModular :=
  ⟨not_isElliptic_cuspidalCubic, not_isModular_cuspidalCubic⟩

/-- **Sharpness of the nonpositive-integer guard in `completed_eq_entireLFunctionOfCompleted`**:
at `s = 0`, `Complex.Gamma 0 = 0`, so the inversion identity fails for `Λ = 1`. -/
theorem not_completed_eq_entireLFunctionOfCompleted_at_zero (N : ℕ) :
    (1 : ℂ) ≠ (N : ℂ) ^ ((0 : ℂ) / 2) * (2 * Real.pi : ℂ) ^ (-(0 : ℂ)) *
      Complex.Gamma 0 * entireLFunctionOfCompleted N (fun _ ↦ 1) 0 := by
  simp [Complex.Gamma_zero]

end WeierstrassCurve

namespace TauCeti.BirchSwinnertonDyerConjecture

/-- **Under standard Lean axioms, global BSD finiteness criterion**: under
`TauCeti.BirchSwinnertonDyerConjecture`,
every elliptic curve `E` over `ℚ` has finite Mordell–Weil group if and only if any analytic
continuation of its `L`-series is nonzero at `s = 1`. -/
theorem finite_point_iff_apply_one_ne_zero (h : TauCeti.BirchSwinnertonDyerConjecture)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    Finite E.toAffine.Point ↔ F 1 ≠ 0 :=
  (TauCeti.birchSwinnertonDyerConjecture_iff.mp h E).finite_point_iff_apply_one_ne_zero hF h₁

/-- **Under standard Lean axioms, global entire-continuation BSD rank identity over `ℚ`**: under
`TauCeti.BirchSwinnertonDyerConjecture` and `E.IsModular`, `E` has a unique entire continuation `F`
of `E.LFunction` on `ℂ` with `analyticOrderAt F 1 = rank E(ℚ)`. -/
theorem exists_entire_continuation_order_eq_finrank (h : TauCeti.BirchSwinnertonDyerConjecture)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hmod : E.IsModular) :
    ∃! F : ℂ → ℂ, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ ∧
      analyticOrderAt F 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) :=
  (TauCeti.birchSwinnertonDyerConjecture_iff.mp h E).exists_entire_continuation_order_eq_finrank
    hmod

end TauCeti.BirchSwinnertonDyerConjecture
