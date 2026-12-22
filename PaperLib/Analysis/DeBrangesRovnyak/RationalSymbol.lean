/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DeBrangesRovnyak.NonExtremeModel
public import PaperLib.Analysis.Fourier.FejerRiesz.Scalar

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.EuclideanDomain
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Rational Schur Symbols and Fejér–Riesz Pythagorean Pairs

Polynomial symbols `DeBrangesRovnyak.polyHInfty` in `Complex.HInftyBanachAlg (Metric.ball 0 1)`,
boundary-root factorization of polynomials zero-free on the open unit disc, spectral realization of
coprime rational quotients as rational Pythagorean pairs via the classical outer Fejér–Riesz
theorem, and rationality equivalence across a Pythagorean pair.

## Main declarations

* Polynomial symbols & units: `DeBrangesRovnyak.polyHInfty`,
  `DeBrangesRovnyak.evalHInftyDisc_polyHInfty`, `DeBrangesRovnyak.radialBoundaryValue_polyHInfty`,
  `DeBrangesRovnyak.isUnit_polyHInfty_of_ne_zero_closedBall`,
  `DeBrangesRovnyak.analyticToeplitz_polyHInfty`,
  `DeBrangesRovnyak.isOuterElement_polyHInfty_of_ne_zero_ball`.
* Boundary-root factorization & Fejér–Riesz Pythagorean pairs: `DeBrangesRovnyak.prodPoly`,
  `DeBrangesRovnyak.exists_prodPoly_mul_ne_zero_closedBall`,
  `DeBrangesRovnyak.exists_fejerRiesz_pythagoreanPair`,
  `DeBrangesRovnyak.exists_fejerRiesz_pythagoreanPair_of_ne_zero_ball`,
  `DeBrangesRovnyak.exists_fejerRiesz_triple_of_isRationalHInfty`,
  `DeBrangesRovnyak.isRationalHInfty_mate`,
  `DeBrangesRovnyak.isRationalHInfty_iff_mate_of_isOuterElement`,
  `DeBrangesRovnyak.isRationalHInfty_iff_quotient_rational`.

## References

* Thomas Ransford, *On the coefficient formula for de Branges-Rovnyak norms*, arXiv:2605.30114
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Submodule
open Topology
open scoped PaperLib.AddGroupStarAlgebra ComplexConjugate ENNReal InnerProduct InnerProductSpace
open scoped LaurentPolynomial NNReal Polynomial

namespace DeBrangesRovnyak

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

/-! ### 1. Polynomial symbols and unit criterion in $H^\infty(\mathbb{D})$ -/

section PolynomialSymbols

/-- Embed a complex polynomial $p \in \mathbb{C}[X]$ into the bounded holomorphic Banach algebra
`Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` by evaluating at the coordinate function
`Complex.hInftyCoord`. -/
def polyHInfty (p : ℂ[X]) : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
  Polynomial.aeval Complex.hInftyCoord p

/-- Explicit definition of `DeBrangesRovnyak.polyHInfty`. -/
theorem polyHInfty_def (p : ℂ[X]) :
    polyHInfty p = Polynomial.aeval Complex.hInftyCoord p := by rfl

@[simp] theorem polyHInfty_zero : polyHInfty (0 : ℂ[X]) = 0 := by
  rw [polyHInfty_def, map_zero]

@[simp] theorem polyHInfty_one : polyHInfty (1 : ℂ[X]) = 1 := by
  rw [polyHInfty_def, map_one]

@[simp] theorem polyHInfty_X : polyHInfty Polynomial.X = Complex.hInftyCoord := by
  rw [polyHInfty_def, Polynomial.aeval_X]

@[simp] theorem polyHInfty_C (c : ℂ) :
    polyHInfty (Polynomial.C c) = c • (1 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  rw [polyHInfty_def, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

@[simp] theorem polyHInfty_add (p q : ℂ[X]) :
    polyHInfty (p + q) = polyHInfty p + polyHInfty q := by
  rw [polyHInfty_def, map_add, ← polyHInfty_def, ← polyHInfty_def]

@[simp] theorem polyHInfty_sub (p q : ℂ[X]) :
    polyHInfty (p - q) = polyHInfty p - polyHInfty q := by
  rw [polyHInfty_def, map_sub, ← polyHInfty_def, ← polyHInfty_def]

@[simp] theorem polyHInfty_mul (p q : ℂ[X]) :
    polyHInfty (p * q) = polyHInfty p * polyHInfty q := by
  rw [polyHInfty_def, map_mul, ← polyHInfty_def, ← polyHInfty_def]

@[simp] theorem polyHInfty_smul (c : ℂ) (p : ℂ[X]) :
    polyHInfty (c • p) = c • polyHInfty p := by
  rw [polyHInfty_def, map_smul, ← polyHInfty_def]

@[simp] theorem polyHInfty_pow (p : ℂ[X]) (n : ℕ) :
    polyHInfty (p ^ n) = polyHInfty p ^ n := by
  rw [polyHInfty_def, map_pow, ← polyHInfty_def]

/-- Point evaluation of `polyHInfty p` at $z \in B(0, 1)$ recovers `p.eval z`. -/
@[simp] theorem evalHInftyDisc_polyHInfty (p : ℂ[X]) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.evalHInftyDisc (polyHInfty p) z = p.eval z := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [polyHInfty_add, Complex.evalHInftyDisc_add, Polynomial.eval_add, h₁, h₂]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, polyHInfty_mul, polyHInfty_C, polyHInfty_pow,
      polyHInfty_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Complex.evalHInftyDisc_mul_of_mem _ _ hz, Complex.evalHInftyDisc_smul,
      Complex.evalHInftyDisc_one_of_mem hz, mul_one]
    congr 1
    induction n with
    | zero => simp [Complex.evalHInftyDisc_one_of_mem hz]
    | succ k ih =>
      rw [pow_succ, pow_succ, Complex.evalHInftyDisc_mul_of_mem _ _ hz, ih,
        Complex.evalHInftyDisc_hInftyCoord_of_mem hz]

/-- Every polynomial symbol `polyHInfty p` has radial boundary limit `p.eval (toCircle t)` at
every $t \in \mathbb{T}$. -/
theorem hasRadialBoundaryLimitAt_polyHInfty (p : ℂ[X]) (t : UnitAddCircle) :
    Complex.HasRadialBoundaryLimitAt (polyHInfty p) t
      (p.eval (AddCircle.toCircle t : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [polyHInfty_add, Polynomial.eval_add]
    exact h₁.add h₂
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, polyHInfty_mul, polyHInfty_C, polyHInfty_pow,
      polyHInfty_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hpow : Complex.HasRadialBoundaryLimitAt (Complex.hInftyCoord ^ n) t
        ((AddCircle.toCircle t : ℂ) ^ n) := by
      induction n with
      | zero => simpa using Complex.hasRadialBoundaryLimitAt_one t
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact ih.mul (Complex.hasRadialBoundaryLimitAt_hInftyCoord t)
    simpa only [mul_one] using ((Complex.hasRadialBoundaryLimitAt_one t).smul c).mul hpow

/-- Pointwise radial boundary value of `polyHInfty p` on `UnitAddCircle`. -/
@[simp] theorem radialBoundaryValue_polyHInfty (p : ℂ[X]) (t : UnitAddCircle) :
    Complex.radialBoundaryValue (polyHInfty p) t = p.eval (AddCircle.toCircle t : ℂ) :=
  (hasRadialBoundaryLimitAt_polyHInfty p t).radialBoundaryValue_eq

/-- A polynomial $r \in \mathbb{C}[X]$ having no zeros on $\overline{B}(0, 1)$ defines a unit
`polyHInfty r` in `Complex.HInftyBanachAlg (ball (0 : ℂ) 1)`. -/
theorem isUnit_polyHInfty_of_ne_zero_closedBall {r : ℂ[X]}
    (hr : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0) : IsUnit (polyHInfty r) := by
  have hne : (closedBall (0 : ℂ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖r.eval z‖) (closedBall (0 : ℂ) 1) :=
    (continuous_norm.comp r.continuous).continuousOn
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_isMinOn hne hcont
  have hδ : 0 < ‖r.eval z₀‖ := norm_pos_iff.mpr (hr z₀ hz₀)
  refine (Complex.isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound (polyHInfty r)).mpr
    ⟨‖r.eval z₀‖, hδ, fun z ↦ ?_⟩
  have hval : (polyHInfty r).val z = r.eval z.val := by
    rw [← Complex.bcfZeroExtend_of_mem (polyHInfty r).val z.property, ← Complex.evalHInftyDisc_def,
      evalHInftyDisc_polyHInfty r z.property]
  rw [hval]
  exact hmin (ball_subset_closedBall z.property)

/-- Analytic Toeplitz operator with polynomial symbol `polyHInfty p` coincides with the Laurent
Toeplitz operator
`TauCeti.toeplitz (PaperLib.LaurentPolynomial.laurentToCircleLinf p.toLaurent)`. -/
theorem analyticToeplitz_polyHInfty (p : ℂ[X]) :
    analyticToeplitz (polyHInfty p) =
      toeplitz (PaperLib.LaurentPolynomial.laurentToCircleLinf p.toLaurent) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [polyHInfty_add, analyticToeplitz_add, h₁, h₂, map_add,
      PaperLib.LaurentPolynomial.laurentToCircleLinf_add, map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, polyHInfty_mul, polyHInfty_C, smul_mul_assoc,
      one_mul, polyHInfty_pow, polyHInfty_X, analyticToeplitz_smul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T,
      PaperLib.LaurentPolynomial.laurentToCircleLinf_C_mul_T, map_smul,
      toeplitz_fourierLp_natCast, ← hardyShift_def]
    congr 1
    induction n with
    | zero => rw [pow_zero, pow_zero, analyticToeplitz_one, ContinuousLinearMap.one_def]
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, analyticToeplitz_mul,
        analyticToeplitz_hInftyCoord, ih]

end PolynomialSymbols

/-! ### 2. Boundary-root factorization and outer polynomial symbols -/

section BoundaryRootsAndOuter

/-- Product of linear factors $\prod_{\zeta \in L} (X - C\,\zeta) \in \mathbb{C}[X]$ associated with
a root list $L$. -/
def prodPoly (L : List ℂ) : ℂ[X] :=
  (L.map (fun ζ ↦ Polynomial.X - Polynomial.C ζ)).prod

/-- Explicit definition of `DeBrangesRovnyak.prodPoly`. -/
theorem prodPoly_def (L : List ℂ) :
    prodPoly L = (L.map (fun ζ ↦ Polynomial.X - Polynomial.C ζ)).prod := by rfl

@[simp] theorem prodPoly_nil : prodPoly [] = 1 := by
  rw [prodPoly_def, List.map_nil, List.prod_nil]

@[simp] theorem prodPoly_cons (ζ : ℂ) (L : List ℂ) :
    prodPoly (ζ :: L) = (Polynomial.X - Polynomial.C ζ) * prodPoly L := by
  rw [prodPoly_def, List.map_cons, List.prod_cons, ← prodPoly_def]

@[simp] theorem eval_prodPoly (L : List ℂ) (z : ℂ) :
    (prodPoly L).eval z = (L.map (fun ζ ↦ z - ζ)).prod := by
  rw [prodPoly_def, Polynomial.eval_list_prod, List.map_map]
  congr 1
  ext ζ
  simp

@[simp] theorem prodPoly_ne_zero (L : List ℂ) : prodPoly L ≠ 0 := by
  induction L with
  | nil => simp
  | cons ζ L ih =>
    rw [prodPoly_cons]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero ζ) ih

@[simp] theorem natDegree_prodPoly (L : List ℂ) : (prodPoly L).natDegree = L.length := by
  induction L with
  | nil => simp
  | cons ζ L ih =>
    rw [prodPoly_cons,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ζ) (prodPoly_ne_zero L),
      Polynomial.natDegree_X_sub_C, ih, List.length_cons, add_comm]

private lemma list_perm_filter_eq_append {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter p ++ L.filter (fun x ↦ !p x)) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases h : p a
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact ih.cons a

/-- Every polynomial $q \in \mathbb{C}[X]$ nowhere vanishing on $B(0, 1)$ factors as
$q = \mathrm{prodPoly}(L) \cdot q_{\mathrm{ext}}$, where every entry of $L$ lies on the unit
circle and $q_{\mathrm{ext}}$ is nowhere vanishing on $\overline{B}(0, 1)$. -/
theorem exists_prodPoly_mul_ne_zero_closedBall {q : ℂ[X]}
    (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) :
    ∃ (L : List ℂ) (q_ext : ℂ[X]),
      (∀ ζ ∈ L, ‖ζ‖ = 1) ∧ q = prodPoly L * q_ext ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0) := by
  classical
  have hq_ne : q ≠ 0 := fun h0 ↦
    hq 0 (mem_ball_self zero_lt_one) (by rw [h0, Polynomial.eval_zero])
  have hsplits : q.Splits := IsAlgClosed.splits q
  have hprod :
      q = Polynomial.C q.leadingCoeff * (q.roots.map (Polynomial.X - Polynomial.C ·)).prod :=
    Polynomial.Splits.eq_prod_roots hsplits
  let S : List ℂ := q.roots.toList
  let pBool : ℂ → Bool := fun ζ ↦ decide (‖ζ‖ = 1)
  let L : List ℂ := S.filter pBool
  let Lout : List ℂ := S.filter (fun ζ ↦ !pBool ζ)
  let q_ext : ℂ[X] := Polynomial.C q.leadingCoeff * prodPoly Lout
  have hperm : S.Perm (L ++ Lout) := list_perm_filter_eq_append pBool S
  have hmult : q.roots = (L : Multiset ℂ) + (Lout : Multiset ℂ) := by
    have h1 : (S : Multiset ℂ) = q.roots := Multiset.coe_toList q.roots
    have h2 : (S : Multiset ℂ) = ((L ++ Lout : List ℂ) : Multiset ℂ) :=
      Multiset.coe_eq_coe.mpr hperm
    simpa [Multiset.coe_add] using h1.symm.trans h2
  have hfac : q = prodPoly L * q_ext := by
    rw [hprod, hmult, Multiset.map_add, Multiset.prod_add]
    simp only [Multiset.map_coe, Multiset.prod_coe, ← prodPoly_def, q_ext]
    ring
  refine ⟨L, q_ext, fun ζ hζ ↦ ?_, hfac, fun z hz ↦ ?_⟩
  · have hmem : ζ ∈ S ∧ ‖ζ‖ = 1 := by
      simpa [L, pBool] using List.mem_filter.mp hζ
    exact hmem.2
  · have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hLout_nz : ∀ α ∈ Lout, z - α ≠ 0 := fun α hα hsub ↦ by
      have hmem : α ∈ S ∧ ‖α‖ ≠ 1 := by
        simpa [Lout, pBool] using List.mem_filter.mp hα
      have hroot : q.eval α = 0 := (Polynomial.mem_roots hq_ne).mp
        ((Multiset.mem_toList).mp hmem.1)
      have hge : 1 ≤ ‖α‖ := not_lt.mp fun hlt ↦ hq α (mem_ball_zero_iff.mpr hlt) hroot
      have hgt : 1 < ‖α‖ := lt_of_le_of_ne hge hmem.2.symm
      have hz_eq : z = α := sub_eq_zero.mp hsub
      have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      linarith [hz_eq ▸ hle]
    dsimp only [q_ext]
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_prodPoly]
    refine mul_ne_zero hlead (List.prod_ne_zero ?_)
    intro hx
    rcases List.mem_map.mp hx with ⟨α, hα, h0⟩
    exact hLout_nz α hα h0

private lemma volume_singleton_unitAddCircle (t : UnitAddCircle) :
    volume ({t} : Set UnitAddCircle) = 0 := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← AddCircle.volume_preimage_coe_eq_zero_iff]
  refine measure_mono_null (s := (((↑) : ℝ → UnitAddCircle) ⁻¹' {(x₀ : UnitAddCircle)}))
    (t := Set.range fun n : ℤ ↦ x₀ - (n : ℝ)) (fun x hx ↦ ?_)
    ((Set.countable_range _).measure_zero volume)
  rw [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff] at hx
  rcases hx with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h1 : (n : ℝ) = -x + x₀ := by simpa [zsmul_eq_mul] using hn
  linarith

private lemma integrable_log_norm_poly (P : ℂ[X]) :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖P.eval (toC t)‖) volume := by
  have hci : CircleIntegrable (fun z ↦ Real.log ‖P.eval z‖) 0 1 :=
    ((AnalyticOnNhd.eval_polynomial P).mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have hint1 : IntervalIntegrable (fun x : ℝ ↦
      Real.log ‖P.eval (circleMap 0 1 (2 * Real.pi * x))‖) volume 0 1 := by
    simpa [div_self Real.two_pi_pos.ne'] using hci.comp_mul_left (c := 2 * Real.pi)
  rw [← (AddCircle.measurePreserving_mk 1 0).map_eq]
  refine (integrable_map_measure (Real.measurable_log.comp
    (P.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
      ).norm.measurable).aestronglyMeasurable AddCircle.measurable_mk'.aemeasurable).mpr ?_
  have hfun : (fun x : ℝ ↦ Real.log ‖P.eval (toC (x : UnitAddCircle))‖) =
      fun x : ℝ ↦ Real.log ‖P.eval (circleMap 0 1 (2 * Real.pi * x))‖ := funext fun x ↦ by
    simp [toC, circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  change Integrable (fun x : ℝ ↦ Real.log ‖P.eval (toC (x : UnitAddCircle))‖)
    (volume.restrict (Ioc 0 (0 + 1)))
  rw [zero_add, hfun]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1

private lemma integral_log_norm_poly_eq_circleAverage (P : ℂ[X]) :
    ∫ t : UnitAddCircle, Real.log ‖P.eval (toC t)‖ ∂volume =
      Real.circleAverage (fun z ↦ Real.log ‖P.eval z‖) 0 1 := by
  let h : UnitAddCircle → ℝ := fun t ↦ Real.log ‖P.eval (toC t)‖
  change ∫ t : UnitAddCircle, h t ∂volume = _
  rw [← UnitAddCircle.intervalIntegral_preimage 0 h, zero_add]
  have hsub : ∀ a : ℝ, h (a : UnitAddCircle) =
      Real.log ‖P.eval (circleMap 0 1 (2 * Real.pi * a))‖ := fun a ↦ by
    dsimp [h, toC]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, circleMap_zero,
      Complex.ofReal_one, one_mul]
  simp_rw [hsub]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ Real.log ‖P.eval (circleMap 0 1 θ)‖)
      Real.two_pi_pos.ne', mul_zero, mul_one, Real.circleAverage_def, smul_eq_mul]

private lemma isOuterElement_mul {u v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hu : Complex.IsOuterElement u) (hv : Complex.IsOuterElement v) :
    Complex.IsOuterElement (u * v) := by
  have hrad_mul : ∀ᵐ t : UnitAddCircle ∂volume,
      Complex.HasRadialBoundaryLimitAt (u * v) t
        (Complex.radialBoundaryValue u t * Complex.radialBoundaryValue v t) := by
    filter_upwards [hu.2.1, hv.2.1] with t ⟨Lu, hLu⟩ ⟨Lv, hLv⟩
    rw [hLu.radialBoundaryValue_eq, hLv.radialBoundaryValue_eq]
    exact hLu.mul hLv
  have hae_rv : ∀ᵐ t : UnitAddCircle ∂volume,
      Complex.radialBoundaryValue (u * v) t =
        Complex.radialBoundaryValue u t * Complex.radialBoundaryValue v t :=
    hrad_mul.mono fun t ht ↦ ht.radialBoundaryValue_eq
  have hae_nz : ∀ᵐ t : UnitAddCircle ∂volume, Complex.radialBoundaryValue (u * v) t ≠ 0 := by
    filter_upwards [hae_rv, hu.2.2.1, hv.2.2.1] with t ht hunz hvnz
    rw [ht]
    exact mul_ne_zero hunz hvnz
  have hae_log : (fun t : UnitAddCircle ↦ Real.log ‖Complex.radialBoundaryValue (u * v) t‖)
      =ᵐ[volume] fun t : UnitAddCircle ↦
        Real.log ‖Complex.radialBoundaryValue u t‖ +
          Real.log ‖Complex.radialBoundaryValue v t‖ := by
    filter_upwards [hae_rv, hu.2.2.1, hv.2.2.1] with t ht hunz hvnz
    rw [ht, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hunz) (norm_ne_zero_iff.mpr hvnz)]
  have hint : Integrable (fun t : UnitAddCircle ↦
      Real.log ‖Complex.radialBoundaryValue (u * v) t‖) volume :=
    (hu.2.2.2.1.add hv.2.2.2.1).congr hae_log.symm
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hlog0 : Real.log ‖(u * v).val z0‖ =
      ∫ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue (u * v) t‖ ∂volume := by
    have hmul0 : ‖(u * v).val z0‖ = ‖u.val z0‖ * ‖v.val z0‖ := by
      change ‖u.val z0 * v.val z0‖ = _; exact norm_mul _ _
    rw [hmul0, Real.log_mul (norm_ne_zero_iff.mpr (hu.1 z0)) (norm_ne_zero_iff.mpr (hv.1 z0)),
      hu.2.2.2.2, hv.2.2.2.2, ← integral_add hu.2.2.2.1 hv.2.2.2.1]
    exact integral_congr_ae hae_log.symm
  exact ⟨fun z ↦ mul_ne_zero (hu.1 z) (hv.1 z),
    hrad_mul.mono fun t ht ↦ ⟨_, ht⟩, hae_nz, hint, hlog0⟩

private lemma isOuterElement_polyHInfty_X_sub_C {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Complex.IsOuterElement (polyHInfty (Polynomial.X - Polynomial.C ζ)) := by
  let P : ℂ[X] := Polynomial.X - Polynomial.C ζ
  have hP_ne : P ≠ 0 := Polynomial.X_sub_C_ne_zero ζ
  have hball_nz : ∀ z : ball (0 : ℂ) 1, (polyHInfty P).val z ≠ 0 := fun z h0 ↦ by
    have hval : (polyHInfty P).val z = z.val - ζ := by
      rw [← Complex.bcfZeroExtend_of_mem
          (polyHInfty P).val z.property, ← Complex.evalHInftyDisc_def,
        evalHInftyDisc_polyHInfty P z.property]
      simp [P]
    rw [hval, sub_eq_zero] at h0
    have hz1 : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
    rw [h0, hζ] at hz1
    exact lt_irrefl 1 hz1
  have hrad_all : ∀ᵐ t : UnitAddCircle ∂volume,
      ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt (polyHInfty P) t L :=
    Eventually.of_forall fun t ↦ ⟨P.eval (toC t), hasRadialBoundaryLimitAt_polyHInfty P t⟩
  have hae_nz : ∀ᵐ t : UnitAddCircle ∂volume,
      Complex.radialBoundaryValue (polyHInfty P) t ≠ 0 := by
    rw [ae_iff]
    have hinj : Function.Injective toC :=
      Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
    have hfin : {t : UnitAddCircle | ¬ Complex.radialBoundaryValue (polyHInfty P) t ≠ 0}.Finite :=
      ((P.roots.toFinset.finite_toSet).preimage hinj.injOn).subset fun t ht ↦ by
        change ¬ Complex.radialBoundaryValue (polyHInfty P) t ≠ 0 at ht
        rw [not_not, radialBoundaryValue_polyHInfty] at ht
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ht)
    rw [show {t : UnitAddCircle | ¬ Complex.radialBoundaryValue (polyHInfty P) t ≠ 0} =
      ⋃ t ∈ {t : UnitAddCircle | ¬ Complex.radialBoundaryValue (polyHInfty P) t ≠ 0},
        ({t} : Set UnitAddCircle) by ext x; simp]
    exact (measure_biUnion_null_iff hfin.countable).mpr fun t _ ↦
      volume_singleton_unitAddCircle t
  have hint : Integrable (fun t : UnitAddCircle ↦
      Real.log ‖Complex.radialBoundaryValue (polyHInfty P) t‖) volume := by
    simpa only [radialBoundaryValue_polyHInfty] using integrable_log_norm_poly P
  have h0_eq : Real.log ‖(polyHInfty P).val ⟨0, mem_ball_self zero_lt_one⟩‖ =
      ∫ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue (polyHInfty P) t‖ ∂volume := by
    have hv0 : (polyHInfty P).val ⟨0, mem_ball_self zero_lt_one⟩ = -ζ := by
      rw [← Complex.bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one),
        ← Complex.evalHInftyDisc_def, evalHInftyDisc_polyHInfty P (mem_ball_self zero_lt_one)]
      simp [P]
    rw [hv0, norm_neg, hζ, Real.log_one]
    simp_rw [radialBoundaryValue_polyHInfty]
    rw [integral_log_norm_poly_eq_circleAverage P]
    have hfun : (fun z : ℂ ↦ Real.log ‖P.eval z‖) = fun z : ℂ ↦ Real.log ‖z - ζ‖ := by
      ext z; simp [P]
    rw [hfun, circleAverage_log_norm_sub_const₁ hζ]
  exact ⟨hball_nz, hrad_all, hae_nz, hint, h0_eq⟩

private lemma isOuterElement_polyHInfty_of_ne_zero_closedBall {q_ext : ℂ[X]}
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0) :
    Complex.IsOuterElement (polyHInfty q_ext) := by
  have hball_nz : ∀ z : ball (0 : ℂ) 1, (polyHInfty q_ext).val z ≠ 0 := fun z h0 ↦ by
    have hval : (polyHInfty q_ext).val z = q_ext.eval z.val := by
      rw [← Complex.bcfZeroExtend_of_mem _ z.property, ← Complex.evalHInftyDisc_def,
        evalHInftyDisc_polyHInfty q_ext z.property]
    exact hq z.val (ball_subset_closedBall z.property) (hval ▸ h0)
  have hrad_all : ∀ᵐ t : UnitAddCircle ∂volume,
      ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt (polyHInfty q_ext) t L :=
    Eventually.of_forall fun t ↦
      ⟨q_ext.eval (toC t), hasRadialBoundaryLimitAt_polyHInfty q_ext t⟩
  have hae_nz : ∀ᵐ t : UnitAddCircle ∂volume,
      Complex.radialBoundaryValue (polyHInfty q_ext) t ≠ 0 :=
    Eventually.of_forall fun t ↦ by
      rw [radialBoundaryValue_polyHInfty]
      exact hq (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe])
  have hcont : Continuous fun t : UnitAddCircle ↦ Real.log ‖q_ext.eval (toC t)‖ :=
    Continuous.log (continuous_norm.comp
      (q_ext.continuous.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)))
      fun t ↦ norm_ne_zero_iff.mpr (hq (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe]))
  have hint : Integrable (fun t : UnitAddCircle ↦
      Real.log ‖Complex.radialBoundaryValue (polyHInfty q_ext) t‖) volume := by
    simpa only [radialBoundaryValue_polyHInfty] using
      hcont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have h0_eq : Real.log ‖(polyHInfty q_ext).val ⟨0, mem_ball_self zero_lt_one⟩‖ =
      ∫ t : UnitAddCircle,
        Real.log ‖Complex.radialBoundaryValue (polyHInfty q_ext) t‖ ∂volume := by
    have hv0 : (polyHInfty q_ext).val ⟨0, mem_ball_self zero_lt_one⟩ = q_ext.eval 0 := by
      rw [← Complex.bcfZeroExtend_of_mem _ (mem_ball_self zero_lt_one),
        ← Complex.evalHInftyDisc_def,
        evalHInftyDisc_polyHInfty q_ext (mem_ball_self zero_lt_one)]
    have han : AnalyticOnNhd ℂ (fun z ↦ q_ext.eval z) (closedBall (0 : ℂ) |1|) :=
      (AnalyticOnNhd.eval_polynomial q_ext).mono (subset_univ _)
    have havg := han.circleAverage_log_norm_of_ne_zero (fun z hz ↦ hq z (by simpa using hz))
    rw [hv0]
    simp_rw [radialBoundaryValue_polyHInfty]
    rw [integral_log_norm_poly_eq_circleAverage q_ext, havg]
  exact ⟨hball_nz, hrad_all, hae_nz, hint, h0_eq⟩

/-- Every polynomial $q \in \mathbb{C}[X]$ nowhere vanishing on $B(0, 1)$ defines an outer element
`polyHInfty q` in `Complex.HInftyBanachAlg (ball (0 : ℂ) 1)`. -/
theorem isOuterElement_polyHInfty_of_ne_zero_ball {q : ℂ[X]}
    (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) : Complex.IsOuterElement (polyHInfty q) := by
  obtain ⟨L, q_ext, hL, hfac, hq_ext⟩ := exists_prodPoly_mul_ne_zero_closedBall hq
  rw [hfac, polyHInfty_mul]
  refine isOuterElement_mul ?_ (isOuterElement_polyHInfty_of_ne_zero_closedBall hq_ext)
  clear hfac
  induction L with
  | nil =>
    rw [prodPoly_nil, polyHInfty_one]
    exact Complex.isOuterElement_one
  | cons ζ L ih =>
    rw [prodPoly_cons, polyHInfty_mul]
    exact isOuterElement_mul (isOuterElement_polyHInfty_X_sub_C (hL ζ (by simp)))
      (ih fun ξ hξ ↦ hL ξ (by simp [hξ]))

end BoundaryRootsAndOuter

/-! ### 3. Fejér–Riesz rational Pythagorean pairs and mate rationality -/

section FejerRieszPythagorean

private lemma unitCircleEval_star_mul_self_poly (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    PaperLib.LaurentPolynomial.unitCircleEval (star p.toLaurent * p.toLaurent) z =
      ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) := by
  rw [PaperLib.LaurentPolynomial.unitCircleEval_star_mul_self hz,
    PaperLib.LaurentPolynomial.unitCircleEval_toLaurent, RCLike.star_def, Complex.conj_mul',
    Complex.ofReal_pow]

private lemma toC_surjective_sphere {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : UnitAddCircle, toC t = z := by
  refine ⟨((z.arg / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  dsimp only [toC]
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    show 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg by field_simp [Real.two_pi_pos.ne']]
  simpa [hz, mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I z

private lemma evalHInftyDisc_unit_inv {u : (Complex.HInftyBanachAlg (ball (0 : ℂ) 1))ˣ}
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.evalHInftyDisc (u⁻¹ : _) z = (Complex.evalHInftyDisc (u : _) z)⁻¹ := by
  have h1 : Complex.evalHInftyDisc (u : _) z * Complex.evalHInftyDisc (u⁻¹ : _) z = 1 := by
    rw [← Complex.evalHInftyDisc_mul_of_mem _ _ hz, Units.mul_inv,
      Complex.evalHInftyDisc_one_of_mem hz]
  exact (inv_eq_of_mul_eq_one_right h1).symm

private lemma hasRadialBoundaryLimitAt_unit_inv
    {u : (Complex.HInftyBanachAlg (ball (0 : ℂ) 1))ˣ} {t : UnitAddCircle} {L : ℂ}
    (hL : Complex.HasRadialBoundaryLimitAt (u : _) t L) (hL0 : L ≠ 0) :
    Complex.HasRadialBoundaryLimitAt (u⁻¹ : _) t L⁻¹ := by
  rw [Complex.hasRadialBoundaryLimitAt_iff] at hL ⊢
  refine (hL.inv₀ hL0).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hz : (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [← Complex.evalHInftyDisc_def (u : _), ← Complex.evalHInftyDisc_def (u⁻¹ : _),
    evalHInftyDisc_unit_inv hz]

private lemma fejerRiesz_pythagoreanPair_core {p q : ℂ[X]} (hcop : IsCoprime p q) :
    ∃ (r : ℂ[X]),
      (∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0) ∧
      (r.eval 0).im = 0 ∧ 0 < (r.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2) ∧
      (∀ z : ℂ, ‖z‖ < 1 → r.eval z ≠ 0) ∧
      (star r.toLaurent * r.toLaurent =
        star p.toLaurent * p.toLaurent + star q.toLaurent * q.toLaurent) := by
  let P : ℂ[T;T⁻¹] := star p.toLaurent * p.toLaurent + star q.toLaurent * q.toLaurent
  have hP_eval (z : ℂ) (hz : ‖z‖ = 1) :
      PaperLib.LaurentPolynomial.unitCircleEval P z =
        ((‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [P]
    rw [PaperLib.LaurentPolynomial.unitCircleEval_add, unitCircleEval_star_mul_self_poly p hz,
      unitCircleEval_star_mul_self_poly q hz, Complex.ofReal_add]
  have hcop_nz (z : ℂ) : p.eval z ≠ 0 ∨ q.eval z ≠ 0 := by
    rcases hcop with ⟨u, v, huv⟩
    by_contra hboth
    push Not at hboth
    have h1 := congrArg (Polynomial.eval z) huv
    simp [hboth.1, hboth.2] at h1
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have he := hP_eval 1 norm_one
    rw [h0, PaperLib.LaurentPolynomial.unitCircleEval_zero] at he
    have hre := congrArg Complex.re he
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    rcases hcop_nz 1 with hp1 | hq1
    · have hp_pos : 0 < ‖p.eval 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp1)
      nlinarith [sq_nonneg ‖q.eval 1‖]
    · have hq_pos : 0 < ‖q.eval 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq1)
      nlinarith [sq_nonneg ‖p.eval 1‖]
  have hP_pos : ∀ z : ℂ, ‖z‖ = 1 →
      (PaperLib.LaurentPolynomial.unitCircleEval P z).im = 0 ∧
        0 ≤ (PaperLib.LaurentPolynomial.unitCircleEval P z).re :=
    fun z hz ↦ by
      rw [hP_eval z hz, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, by positivity⟩
  obtain ⟨r, ⟨hr_fac, _, hr_ball, hr_im, hr_re⟩, _⟩ :=
    PaperLib.LaurentPolynomial.existsUnique_outer_fejerRiesz hP_ne hP_pos
  have hr_sph (z : ℂ) (hz : ‖z‖ = 1) : ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2 := by
    have h1 := congrArg (fun x : ℂ[T;T⁻¹] ↦
      (PaperLib.LaurentPolynomial.unitCircleEval x z).re) hr_fac
    rw [unitCircleEval_star_mul_self_poly r hz, hP_eval z hz, Complex.ofReal_re,
      Complex.ofReal_re] at h1
    exact h1.symm
  have hr_closed (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : r.eval z ≠ 0 := by
    rw [mem_closedBall_zero_iff] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact hr_ball z hlt
    · intro hr0
      have hsq := hr_sph z heq
      rw [hr0, norm_zero, zero_pow two_ne_zero] at hsq
      rcases hcop_nz z with hpz | hqz
      · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hpz), sq_nonneg ‖q.eval z‖]
      · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hqz), sq_nonneg ‖p.eval z‖]
  exact ⟨r, hr_closed, hr_im, hr_re, hr_sph, hr_ball, hr_fac⟩

private lemma exists_pythagoreanPair_of_fejerRiesz_data {p q r : ℂ[X]}
    (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0)
    (hq0 : (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re)
    (hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0)
    (hr_im : (r.eval 0).im = 0) (hr_re : 0 < (r.eval 0).re)
    (hr_sph : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2) :
    ∃ a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Complex.IsPythagoreanPair a b ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = q.eval z / r.eval z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z) := by
  have hr_unit := isUnit_polyHInfty_of_ne_zero_closedBall hr_closed
  let ru := hr_unit.unit
  have hru_eq : (ru : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = polyHInfty r :=
    hr_unit.unit_spec
  let r_inv : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := (ru⁻¹ : _)
  let a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := polyHInfty q * r_inv
  let b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := polyHInfty p * r_inv
  have ha_eval (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      Complex.evalHInftyDisc a z = q.eval z / r.eval z := by
    dsimp only [a, r_inv]
    rw [Complex.evalHInftyDisc_mul_of_mem _ _ hz, evalHInftyDisc_polyHInfty q hz,
      evalHInftyDisc_unit_inv hz, hru_eq, evalHInftyDisc_polyHInfty r hz, div_eq_mul_inv]
  have hb_eval (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      Complex.evalHInftyDisc b z = p.eval z / r.eval z := by
    dsimp only [b, r_inv]
    rw [Complex.evalHInftyDisc_mul_of_mem _ _ hz, evalHInftyDisc_polyHInfty p hz,
      evalHInftyDisc_unit_inv hz, hru_eq, evalHInftyDisc_polyHInfty r hz, div_eq_mul_inv]
  have hru_rad (t : UnitAddCircle) :
      Complex.HasRadialBoundaryLimitAt r_inv t (r.eval (toC t))⁻¹ :=
    hasRadialBoundaryLimitAt_unit_inv
      (hru_eq ▸ hasRadialBoundaryLimitAt_polyHInfty r t)
      (hr_closed (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe]))
  have ha_rad (t : UnitAddCircle) :
      Complex.radialBoundaryValue a t = q.eval (toC t) / r.eval (toC t) := by
    rw [div_eq_mul_inv]
    exact ((hasRadialBoundaryLimitAt_polyHInfty q t).mul (hru_rad t)).radialBoundaryValue_eq
  have hb_rad (t : UnitAddCircle) :
      Complex.radialBoundaryValue b t = p.eval (toC t) / r.eval (toC t) := by
    rw [div_eq_mul_inv]
    exact ((hasRadialBoundaryLimitAt_polyHInfty p t).mul (hru_rad t)).radialBoundaryValue_eq
  have hpy_all (t : UnitAddCircle) :
      ‖Complex.radialBoundaryValue a t‖ ^ 2 + ‖Complex.radialBoundaryValue b t‖ ^ 2 = 1 := by
    rw [ha_rad t, hb_rad t, norm_div, norm_div, div_pow, div_pow, ← add_div, add_comm,
      hr_sph (toC t) (Circle.norm_coe _)]
    have hr_nz : ‖r.eval (toC t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 <| norm_ne_zero_iff.mpr <|
      hr_closed (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe])
    exact div_self hr_nz
  have ha_norm : ‖a‖ ≤ 1 :=
    Complex.norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one
      (Eventually.of_forall fun t ↦ by
        have h := hpy_all t
        nlinarith [norm_nonneg (Complex.radialBoundaryValue a t),
          sq_nonneg ‖Complex.radialBoundaryValue b t‖])
  have hb_norm : ‖b‖ ≤ 1 :=
    Complex.norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one
      (Eventually.of_forall fun t ↦ by
        have h := hpy_all t
        nlinarith [norm_nonneg (Complex.radialBoundaryValue b t),
          sq_nonneg ‖Complex.radialBoundaryValue a t‖])
  have ha_out : Complex.IsOuterElement a :=
    isOuterElement_mul (isOuterElement_polyHInfty_of_ne_zero_ball hq)
      (Complex.isOuterElement_of_isUnit (ru⁻¹).isUnit)
  have ha0 : 0 < (Complex.evalHInftyDisc a 0).re ∧ (Complex.evalHInftyDisc a 0).im = 0 := by
    rw [ha_eval 0 (mem_ball_self zero_lt_one)]
    have hq_c : q.eval 0 = ((q.eval 0).re : ℂ) := Complex.ext rfl hq0.1
    have hr_c : r.eval 0 = ((r.eval 0).re : ℂ) := Complex.ext rfl hr_im
    rw [hq_c, hr_c, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_pos hq0.2 hr_re, rfl⟩
  refine ⟨a, b, ?_, ha_eval, hb_eval⟩
  exact Complex.isPythagoreanPair_iff.mpr
    ⟨ha_norm, hb_norm, ha_out, ha0.1, ha0.2, Eventually.of_forall hpy_all⟩

/-- **Fejér–Riesz Rational Pythagorean Pair.** Given coprime polynomials $p, q \in \mathbb{C}[X]$
with $q$ nowhere vanishing on $B(0, 1)$ and $q(0) \in (0, \infty)$, there exist an outer polynomial
$r \in \mathbb{C}[X]$ nonvanishing on $\overline{B}(0, 1)$ with $r(0) \in (0, \infty)$ and
$|p|^2 + |q|^2 = |r|^2$ on $\mathbb{T}$, together with a Pythagorean pair $(a, b) = (q/r, p/r)$.
-/
theorem exists_fejerRiesz_pythagoreanPair {p q : ℂ[X]} (hcop : IsCoprime p q)
    (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) (hq0 : (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re) :
    ∃ (r : ℂ[X]) (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)),
      (∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0) ∧
      (r.eval 0).im = 0 ∧ 0 < (r.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2) ∧
      Complex.IsPythagoreanPair a b ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = q.eval z / r.eval z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z) := by
  obtain ⟨r, hr_closed, hr_im, hr_re, hr_sph, _, _⟩ := fejerRiesz_pythagoreanPair_core hcop
  obtain ⟨a, b, hab, ha_eval, hb_eval⟩ :=
    exists_pythagoreanPair_of_fejerRiesz_data hq hq0 hr_closed hr_im hr_re hr_sph
  exact ⟨r, a, b, hr_closed, hr_im, hr_re, hr_sph, hab, ha_eval, hb_eval⟩

/-- Phase-unrestricted variant of `exists_fejerRiesz_pythagoreanPair`: without requiring $q(0) > 0$,
there exists a unimodular constant $c \in \mathbb{T}$ such that $(a, b) = (c q / r, p / r)$ is a
Pythagorean pair. -/
theorem exists_fejerRiesz_pythagoreanPair_of_ne_zero_ball {p q : ℂ[X]} (hcop : IsCoprime p q)
    (hq : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) :
    ∃ (c : ℂ) (r : ℂ[X]) (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)),
      ‖c‖ = 1 ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0) ∧
      (r.eval 0).im = 0 ∧ 0 < (r.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2) ∧
      Complex.IsPythagoreanPair a b ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = c * q.eval z / r.eval z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z) := by
  have hq0_ne : q.eval 0 ≠ 0 := hq 0 (mem_ball_self zero_lt_one)
  have hqn_pos : 0 < ‖q.eval 0‖ := norm_pos_iff.mpr hq0_ne
  let c : ℂ := starRingEnd ℂ (q.eval 0) / (‖q.eval 0‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hqn_pos.le, div_self hqn_pos.ne']
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  let q' : ℂ[X] := Polynomial.C c * q
  have hcop' : IsCoprime p q' := by
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u, Polynomial.C c⁻¹ * v, ?_⟩
    calc u * p + Polynomial.C c⁻¹ * v * (Polynomial.C c * q)
        = u * p + (Polynomial.C c⁻¹ * Polynomial.C c) * v * q := by ring
      _ = u * p + v * q := by rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      _ = 1 := huv
  have hq' : ∀ z ∈ ball (0 : ℂ) 1, q'.eval z ≠ 0 := fun z hz ↦ by
    dsimp only [q']; rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hc_ne (hq z hz)
  have hq0' : (q'.eval 0).im = 0 ∧ 0 < (q'.eval 0).re := by
    have hev : q'.eval 0 = (‖q.eval 0‖ : ℂ) := by
      dsimp only [q', c]
      rw [Polynomial.eval_mul, Polynomial.eval_C, div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hqn_pos.ne')]
    rw [hev, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hqn_pos⟩
  obtain ⟨r, a, b, hr_closed, hr_im, hr_re, hr_sph, hab, ha_eval, hb_eval⟩ :=
    exists_fejerRiesz_pythagoreanPair hcop' hq' hq0'
  have hr_sph' (z : ℂ) (hz : ‖z‖ = 1) :
      ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2 := by
    have h1 := hr_sph z hz
    dsimp only [q'] at h1
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hc_norm, one_mul] at h1
    exact h1
  refine ⟨c, r, a, b, hc_norm, hr_closed, hr_im, hr_re, hr_sph', hab, fun z hz ↦ ?_, hb_eval⟩
  have h2 := ha_eval z hz
  dsimp only [q'] at h2
  rw [Polynomial.eval_mul, Polynomial.eval_C] at h2
  exact h2

private lemma unitCircleEval_star_toLaurent (q : ℂ[X]) (α : ℂ) :
    PaperLib.LaurentPolynomial.unitCircleEval (star q.toLaurent) α =
      starRingEnd ℂ (q.eval (starRingEnd ℂ α⁻¹)) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, star_add, PaperLib.LaurentPolynomial.unitCircleEval_add, h₁, h₂,
      Polynomial.eval_add, map_add]
  | monomial n c =>
    rw [Polynomial.toLaurent_C_mul_T, star_mul, PaperLib.LaurentPolynomial.star_T,
      PaperLib.LaurentPolynomial.star_C, mul_comm,
      PaperLib.LaurentPolynomial.unitCircleEval_C_mul_T, smul_eq_mul, Polynomial.eval_monomial,
      map_mul, map_pow, starRingEnd_self_apply, zpow_neg, zpow_natCast, mul_comm, RCLike.star_def,
      inv_pow]

private lemma isCoprime_of_forall_eval_ne_zero {p q : ℂ[X]}
    (hno : ∀ α : ℂ, p.eval α = 0 → q.eval α ≠ 0) : IsCoprime p q := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro α
  simp only [Polynomial.aeval_def]
  by_cases hp : p.eval α = 0
  · exact Or.inr (hno α hp)
  · exact Or.inl hp

/-- For any rational Schur function $b \in H^\infty_1$ in a Pythagorean pair $(a, b)$, there exist
coprime polynomials $p, q \in \mathbb{C}[X]$ and an outer polynomial $r \in \mathbb{C}[X]$
nonvanishing on $\overline{B}(0, 1)$ with $q(0) > 0$, $r(0) > 0$, $|p|^2 + |q|^2 = |r|^2$ on
$\mathbb{T}$, $a = q/r$, and $b = p/r$. -/
theorem exists_fejerRiesz_triple_of_isRationalHInfty
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : Complex.IsRationalHInfty b) :
    ∃ p q r : ℂ[X], IsCoprime p q ∧
      (∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0) ∧
      (q.eval 0).im = 0 ∧ 0 < (q.eval 0).re ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0) ∧
      (r.eval 0).im = 0 ∧ 0 < (r.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = q.eval z / r.eval z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z) := by
  obtain ⟨p₀, q₀, hcop₀, hq₀_closed, hb_div⟩ := hb.exists_coprime_ne_zero_closedBall
  have hq₀0_ne : q₀.eval 0 ≠ 0 := hq₀_closed 0 (mem_closedBall_self zero_le_one)
  have hq₀n_pos : 0 < ‖q₀.eval 0‖ := norm_pos_iff.mpr hq₀0_ne
  let ω : ℂ := starRingEnd ℂ (q₀.eval 0) / (‖q₀.eval 0‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hq₀n_pos.le, div_self hq₀n_pos.ne']
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
  let p : ℂ[X] := Polynomial.C ω * p₀
  let r : ℂ[X] := Polynomial.C ω * q₀
  have hcop_pr : IsCoprime p r := by
    rcases hcop₀ with ⟨u, v, huv⟩
    refine ⟨Polynomial.C ω⁻¹ * u, Polynomial.C ω⁻¹ * v, ?_⟩
    calc Polynomial.C ω⁻¹ * u * (Polynomial.C ω * p₀) +
          Polynomial.C ω⁻¹ * v * (Polynomial.C ω * q₀)
        = (Polynomial.C ω⁻¹ * Polynomial.C ω) * (u * p₀ + v * q₀) := by ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hω_ne, map_one, one_mul, huv]
  have hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0 := fun z hz ↦ by
    dsimp only [r]; rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hω_ne (hq₀_closed z hz)
  have hr0 : (r.eval 0).im = 0 ∧ 0 < (r.eval 0).re := by
    have hev : r.eval 0 = (‖q₀.eval 0‖ : ℂ) := by
      dsimp only [r, ω]
      rw [Polynomial.eval_mul, Polynomial.eval_C, div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hq₀n_pos.ne')]
    rw [hev, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hq₀n_pos⟩
  have hb_div' (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      Complex.evalHInftyDisc b z = p.eval z / r.eval z := by
    rw [hb_div z hz]
    dsimp only [p, r]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_div_mul_left _ _ hω_ne]
  have hr_unit := isUnit_polyHInfty_of_ne_zero_closedBall hr_closed
  let ru := hr_unit.unit
  have hru_eq : (ru : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = polyHInfty r :=
    hr_unit.unit_spec
  have hb_eq : b = polyHInfty p * (ru⁻¹ : _) := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro z
    rw [← Complex.bcfZeroExtend_of_mem b.val z.property, ← Complex.bcfZeroExtend_of_mem _
        z.property,
      ← Complex.evalHInftyDisc_def, ← Complex.evalHInftyDisc_def, hb_div' z.val z.property,
      Complex.evalHInftyDisc_mul_of_mem _ _ z.property, evalHInftyDisc_polyHInfty p z.property,
      evalHInftyDisc_unit_inv z.property, hru_eq, evalHInftyDisc_polyHInfty r z.property,
          div_eq_mul_inv]
  have hb_rad (t : UnitAddCircle) :
      Complex.radialBoundaryValue b t = p.eval (toC t) / r.eval (toC t) := by
    have hru := hasRadialBoundaryLimitAt_unit_inv
      (hru_eq ▸ hasRadialBoundaryLimitAt_polyHInfty r t)
      (hr_closed (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe]))
    rw [hb_eq, div_eq_mul_inv]
    exact ((hasRadialBoundaryLimitAt_polyHInfty p t).mul hru).radialBoundaryValue_eq
  let Q₀ : ℂ[T;T⁻¹] := star r.toLaurent * r.toLaurent - star p.toLaurent * p.toLaurent
  have hQ₀_eval (z : ℂ) (hz : ‖z‖ = 1) :
      PaperLib.LaurentPolynomial.unitCircleEval Q₀ z =
        ((‖r.eval z‖ ^ 2 - ‖p.eval z‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [Q₀]
    rw [PaperLib.LaurentPolynomial.unitCircleEval_sub, unitCircleEval_star_mul_self_poly r hz,
      unitCircleEval_star_mul_self_poly p hz, Complex.ofReal_sub]
  have hQ₀_pos : ∀ z : ℂ, ‖z‖ = 1 →
      (PaperLib.LaurentPolynomial.unitCircleEval Q₀ z).im = 0 ∧
        0 ≤ (PaperLib.LaurentPolynomial.unitCircleEval Q₀ z).re :=
    fun z hz ↦ by
      obtain ⟨t, rfl⟩ := toC_surjective_sphere hz
      have hb_le : ‖p.eval (toC t) / r.eval (toC t)‖ ≤ 1 := by
        rw [← hb_rad t]
        exact (Complex.norm_radialBoundaryValue_le_norm b t).trans
          (Complex.isPythagoreanPair_iff.mp hab).2.1
      have hr_pos : 0 < ‖r.eval (toC t)‖ := norm_pos_iff.mpr
        (hr_closed (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe]))
      rw [norm_div, div_le_one hr_pos] at hb_le
      rw [hQ₀_eval (toC t) hz, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hb_le 2)⟩
  have hQ₀_ne : Q₀ ≠ 0 := by
    have ha_nz := (Complex.isPythagoreanPair_iff.mp hab).2.2.1.2.2.1
    have hpy := (Complex.isPythagoreanPair_iff.mp hab).2.2.2.2.2
    obtain ⟨t, hat, hpt⟩ := (ha_nz.and hpy).exists
    have hlt : ‖Complex.radialBoundaryValue b t‖ < 1 := by
      have ha_pos : 0 < ‖Complex.radialBoundaryValue a t‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hat)
      nlinarith [norm_nonneg (Complex.radialBoundaryValue b t)]
    intro h0
    have he := hQ₀_eval (toC t) (Circle.norm_coe _)
    rw [h0, PaperLib.LaurentPolynomial.unitCircleEval_zero] at he
    have hre := congrArg Complex.re he
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    rw [hb_rad t, norm_div] at hlt
    have hr_pos : 0 < ‖r.eval (toC t)‖ := norm_pos_iff.mpr
      (hr_closed (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe]))
    have hlt' : ‖p.eval (toC t)‖ < ‖r.eval (toC t)‖ := (div_lt_one hr_pos).mp hlt
    have hsq : ‖p.eval (toC t)‖ ^ 2 < ‖r.eval (toC t)‖ ^ 2 := by
      nlinarith [norm_nonneg (p.eval (toC t))]
    linarith
  obtain ⟨q, ⟨hq_fac, _, hq_ball, hq0_im, hq0_re⟩, _⟩ :=
    PaperLib.LaurentPolynomial.existsUnique_outer_fejerRiesz hQ₀_ne hQ₀_pos
  have hq_mem_ball : ∀ z ∈ ball (0 : ℂ) 1, q.eval z ≠ 0 :=
    fun z hz ↦ hq_ball z (mem_ball_zero_iff.mp hz)
  have hr_sph (z : ℂ) (hz : ‖z‖ = 1) : ‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2 = ‖r.eval z‖ ^ 2 := by
    have h1 := congrArg (fun x : ℂ[T;T⁻¹] ↦
      (PaperLib.LaurentPolynomial.unitCircleEval x z).re) hq_fac
    rw [unitCircleEval_star_mul_self_poly q hz, hQ₀_eval z hz, Complex.ofReal_re,
      Complex.ofReal_re] at h1
    linarith
  have hcop_pq : IsCoprime p q := by
    refine isCoprime_of_forall_eval_ne_zero fun α hpα hqα ↦ ?_
    have hα0 : α ≠ 0 := fun h0 ↦ hq_mem_ball 0 (mem_ball_self zero_lt_one) (h0 ▸ hqα)
    have hprod_eq : star p.toLaurent * p.toLaurent + star q.toLaurent * q.toLaurent =
        star r.toLaurent * r.toLaurent := by
      dsimp only [Q₀] at hq_fac; rw [hq_fac]; ring
    have hev := congrArg (fun x : ℂ[T;T⁻¹] ↦
      PaperLib.LaurentPolynomial.unitCircleEval x α) hprod_eq
    rw [PaperLib.LaurentPolynomial.unitCircleEval_add,
      PaperLib.LaurentPolynomial.unitCircleEval_mul hα0,
      PaperLib.LaurentPolynomial.unitCircleEval_mul hα0,
      PaperLib.LaurentPolynomial.unitCircleEval_mul hα0,
      PaperLib.LaurentPolynomial.unitCircleEval_toLaurent,
      PaperLib.LaurentPolynomial.unitCircleEval_toLaurent,
      PaperLib.LaurentPolynomial.unitCircleEval_toLaurent,
      hpα, hqα, mul_zero, mul_zero, zero_add] at hev
    rcases mul_eq_zero.mp hev.symm with hr_star | hr_eval
    · rw [unitCircleEval_star_toLaurent r, map_eq_zero] at hr_star
      have hge : 1 ≤ ‖α‖ := not_lt.mp fun hlt ↦ hq_ball α hlt hqα
      have hinv_le : ‖starRingEnd ℂ α⁻¹‖ ≤ 1 := by
        rw [Complex.norm_conj, norm_inv]
        exact inv_le_one_of_one_le₀ hge
      exact hr_closed (starRingEnd ℂ α⁻¹) (mem_closedBall_zero_iff.mpr hinv_le) hr_star
    · have hpr := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p r).mp hcop_pr α
      simp only [Polynomial.aeval_def] at hpr
      exact hpr.resolve_left (not_not.mpr hpα) hr_eval
  obtain ⟨a₁, b₁, ha₁b₁, ha₁_eval, hb₁_eval⟩ :=
    exists_pythagoreanPair_of_fejerRiesz_data hq_mem_ball ⟨hq0_im, hq0_re⟩
      hr_closed hr0.1 hr0.2 hr_sph
  have hb₁_eq_b : b₁ = b := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro z
    rw [← Complex.bcfZeroExtend_of_mem b₁.val z.property, ← Complex.bcfZeroExtend_of_mem b.val
        z.property,
      ← Complex.evalHInftyDisc_def, ← Complex.evalHInftyDisc_def, hb₁_eval z.val z.property,
      hb_div' z.val z.property]
  rw [hb₁_eq_b] at ha₁b₁
  have ha₁_eq_a : a₁ = a :=
    (Complex.eq_pythagoreanMate_of_isPythagoreanPair ha₁b₁).trans
      (Complex.eq_pythagoreanMate_of_isPythagoreanPair hab).symm
  rw [ha₁_eq_a] at ha₁_eval
  exact ⟨p, q, r, hcop_pq, hq_mem_ball, hq0_im, hq0_re, hr_closed, hr0.1, hr0.2, hr_sph,
    ha₁_eval, hb_div'⟩

/-- If $(a, b)$ is a Pythagorean pair and $b$ is rational, then the outer mate $a$ is also
rational. (The converse fails in general when $b$ is non-outer, e.g., $b = \frac{1}{2} S_1$ with
constant rational mate $a = \sqrt{3}/2$.) -/
theorem isRationalHInfty_mate {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb : Complex.IsRationalHInfty b) :
    Complex.IsRationalHInfty a := by
  obtain ⟨_, q, r, _, _, _, _, hr_closed, _, _, _, ha_eval, _⟩ :=
    exists_fejerRiesz_triple_of_isRationalHInfty hab hb
  have hr_ne : r ≠ 0 := fun h0 ↦
    hr_closed 0 (mem_closedBall_self zero_le_one) (by rw [h0, Polynomial.eval_zero])
  refine Complex.isRationalHInfty_iff.mpr ⟨q, r, hr_ne, fun z hz ↦ ?_⟩
  rw [ha_eval z hz, div_mul_cancel₀ _ (hr_closed z (ball_subset_closedBall hz))]

/-- For a Pythagorean pair $(a, b)$ whose second component $b$ is outer, $b$ is rational if and
only if its Pythagorean mate $a$ is rational. -/
theorem isRationalHInfty_iff_mate_of_isOuterElement
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (hb_out : Complex.IsOuterElement b) :
    Complex.IsRationalHInfty b ↔ Complex.IsRationalHInfty a := by
  refine ⟨isRationalHInfty_mate hab, fun ha ↦ ?_⟩
  let z0 : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hb0_ne : Complex.evalHInftyDisc b 0 ≠ 0 := by
    rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem b.val z0.property]
    exact hb_out.apply_ne_zero z0
  have hbn_pos : 0 < ‖Complex.evalHInftyDisc b 0‖ := norm_pos_iff.mpr hb0_ne
  let c : ℂ := starRingEnd ℂ (Complex.evalHInftyDisc b 0) / (‖Complex.evalHInftyDisc b 0‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hbn_pos.le, div_self hbn_pos.ne']
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  let b₁ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := c • b
  have hb₁_out : Complex.IsOuterElement b₁ := by
    have hb₁_rad : ∀ᵐ t : UnitAddCircle ∂volume,
        Complex.HasRadialBoundaryLimitAt b₁ t (c * Complex.radialBoundaryValue b t) :=
      hb_out.2.1.mono fun t ⟨L, hL⟩ ↦ by
        rw [hL.radialBoundaryValue_eq]
        exact hL.smul c
    have hae_rv : ∀ᵐ t : UnitAddCircle ∂volume,
        Complex.radialBoundaryValue b₁ t = c * Complex.radialBoundaryValue b t :=
      hb₁_rad.mono fun t ht ↦ ht.radialBoundaryValue_eq
    have hae_norm : ∀ᵐ t : UnitAddCircle ∂volume,
        ‖Complex.radialBoundaryValue b₁ t‖ = ‖Complex.radialBoundaryValue b t‖ :=
      hae_rv.mono fun t ht ↦ by rw [ht, norm_mul, hc_norm, one_mul]
    have hae_nz : ∀ᵐ t : UnitAddCircle ∂volume, Complex.radialBoundaryValue b₁ t ≠ 0 :=
      (hae_norm.and hb_out.2.2.1).mono fun t ⟨hn, hnz⟩ ↦
        norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr hnz))
    have hint : Integrable (fun t : UnitAddCircle ↦
        Real.log ‖Complex.radialBoundaryValue b₁ t‖) volume :=
      hb_out.2.2.2.1.congr (hae_norm.mono fun _ ht ↦ (congrArg Real.log ht).symm)
    have hlog0 : Real.log ‖b₁.val z0‖ =
        ∫ t : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue b₁ t‖ ∂volume := by
      have h0 : ‖b₁.val z0‖ = ‖b.val z0‖ := by
        change ‖c * b.val z0‖ = _; rw [norm_mul, hc_norm, one_mul]
      rw [h0, hb_out.2.2.2.2]
      exact integral_congr_ae (hae_norm.mono fun _ ht ↦ (congrArg Real.log ht).symm)
    exact ⟨fun z ↦ mul_ne_zero hc_ne (hb_out.apply_ne_zero z),
      hb₁_rad.mono fun t ht ↦ ⟨_, ht⟩, hae_nz, hint, hlog0⟩
  have hb₁_0 : 0 < (Complex.evalHInftyDisc b₁ 0).re ∧ (Complex.evalHInftyDisc b₁ 0).im = 0 := by
    have hev : Complex.evalHInftyDisc b₁ 0 = (‖Complex.evalHInftyDisc b 0‖ : ℂ) := by
      dsimp only [b₁, c]
      rw [Complex.evalHInftyDisc_smul, div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hbn_pos.ne')]
    rw [hev, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hbn_pos, rfl⟩
  have hpy_swap : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue b₁ t‖ ^ 2 + ‖Complex.radialBoundaryValue a t‖ ^ 2 = 1 := by
    filter_upwards [hb_out.2.1, (Complex.isPythagoreanPair_iff.mp hab).2.2.2.2.2]
      with t ⟨L, hL⟩ hpy
    rw [(hL.smul c).radialBoundaryValue_eq, norm_mul, hc_norm, one_mul,
      ← hL.radialBoundaryValue_eq, add_comm]
    exact hpy
  have hb₁a : Complex.IsPythagoreanPair b₁ a := Complex.isPythagoreanPair_iff.mpr
    ⟨by dsimp only [b₁]; rw [norm_smul, hc_norm, one_mul]
        exact (Complex.isPythagoreanPair_iff.mp hab).2.1,
      (Complex.isPythagoreanPair_iff.mp hab).1,
      hb₁_out, hb₁_0.1, hb₁_0.2, hpy_swap⟩
  obtain ⟨p, q, hq_ne, heq⟩ := Complex.isRationalHInfty_iff.mp (isRationalHInfty_mate hb₁a ha)
  refine Complex.isRationalHInfty_iff.mpr ⟨Polynomial.C c⁻¹ * p, q, hq_ne, fun z hz ↦ ?_⟩
  have hz1 := heq z hz
  dsimp only [b₁] at hz1
  rw [Complex.evalHInftyDisc_smul, mul_assoc] at hz1
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← hz1, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

/-- A Schur function $b$ in a Pythagorean pair $(a, b)$ is rational if and only if the quotient
$b / a$ is rational on $B(0, 1)$, i.e., $b(z) q(z) = a(z) p(z)$ for polynomials
$p, q \in \mathbb{C}[X]$ with $q \ne 0$. -/
theorem isRationalHInfty_iff_quotient_rational
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    Complex.IsRationalHInfty b ↔
      ∃ p q : ℂ[X], q ≠ 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          Complex.evalHInftyDisc b z * q.eval z = Complex.evalHInftyDisc a z * p.eval z := by
  classical
  constructor
  · intro hb
    obtain ⟨p, q, _, _, hq_ball, _, _, hr_closed, _, _, _, ha_eval, hb_eval⟩ :=
      exists_fejerRiesz_triple_of_isRationalHInfty hab hb
    have hq_ne : q ≠ 0 := fun h0 ↦
      hq_ball 0 (mem_ball_self zero_lt_one) (by rw [h0, Polynomial.eval_zero])
    refine ⟨p, q, hq_ne, fun z hz ↦ ?_⟩
    rw [hb_eval z hz, ha_eval z hz]
    ring
  · rintro ⟨p, q, hq, heq⟩
    let g : ℂ[X] := GCDMonoid.gcd p q
    have hg_ne : g ≠ 0 := gcd_ne_zero_of_right hq
    let p₀ : ℂ[X] := p / g
    let q₀ : ℂ[X] := q / g
    have hcop : IsCoprime p₀ q₀ := isCoprime_div_gcd_div_gcd hq
    have hp_fac : g * p₀ = p := EuclideanDomain.mul_div_cancel' hg_ne (GCDMonoid.gcd_dvd_left p q)
    have hq_fac : g * q₀ = q := EuclideanDomain.mul_div_cancel' hg_ne (GCDMonoid.gcd_dvd_right p q)
    have heq₀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
        Complex.evalHInftyDisc b z * q₀.eval z = Complex.evalHInftyDisc a z * p₀.eval z := by
      let δ : ℝ := (1 - ‖z‖) / 2
      have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz))
      let zk : ℕ → ℂ := fun k ↦ z + ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)
      have hzk_ball (k : ℕ) : zk k ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have h1 : δ / ((k : ℝ) + 2) ≤ δ := div_le_self hδ.le (by linarith)
        calc ‖zk k‖ ≤ ‖z‖ + ‖((δ / ((k : ℝ) + 2) : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + δ / ((k : ℝ) + 2) := by rw [Complex.norm_of_nonneg (by positivity)]
          _ ≤ ‖z‖ + δ := by linarith
          _ < 1 := by dsimp [δ]; linarith [mem_ball_zero_iff.mp hz]
      have hzk_inj : Function.Injective zk := fun i j hij ↦ by
        have h1 := Complex.ofReal_injective (add_left_cancel hij)
        have h2 := inv_injective
          (mul_left_cancel₀ hδ.ne' (by simpa only [div_eq_mul_inv] using h1))
        exact Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ))
      have hfin : (zk ⁻¹' (g.roots.toFinset : Set ℂ)).Finite :=
        (g.roots.toFinset.finite_toSet).preimage hzk_inj.injOn
      have hev : ∀ᶠ k : ℕ in atTop, g.eval (zk k) ≠ 0 := by
        have hcof : ∀ᶠ k : ℕ in cofinite, g.eval (zk k) ≠ 0 :=
          Filter.Eventually.mono hfin.compl_mem_cofinite fun k hk h0 ↦
            hk (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr h0))
        rwa [← Nat.cofinite_eq_atTop]
      have hzk_lim : Tendsto zk atTop (𝓝 z) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun k ↦ by
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        have h0 : Tendsto (fun k : ℕ ↦ ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (by simpa using tendsto_const_nhds.mul h1 :
              Tendsto (fun k : ℕ ↦ δ * (1 / ((k : ℝ) + 2))) atTop (𝓝 0))).congr fun k ↦ by
            simp only [Function.comp_apply]; ring_nf
        simpa [zk] using tendsto_const_nhds.add h0
      refine tendsto_nhds_unique
        ((((Complex.differentiableOn_evalHInftyDisc b).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hz)).tendsto.comp hzk_lim).mul
          (q₀.continuous.continuousAt.tendsto.comp hzk_lim))
        ((((((Complex.differentiableOn_evalHInftyDisc a).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hz)).tendsto.comp hzk_lim).mul
          (p₀.continuous.continuousAt.tendsto.comp hzk_lim))).congr'
          (hev.mono fun k hgk ↦ ?_))
      have hm := heq (zk k) (hzk_ball k)
      rw [← hp_fac, ← hq_fac, Polynomial.eval_mul, Polynomial.eval_mul] at hm
      dsimp only [Function.comp_apply]
      exact mul_left_cancel₀ hgk (by linear_combination -hm)
    have hq₀_ball : ∀ z ∈ ball (0 : ℂ) 1, q₀.eval z ≠ 0 := fun z hz hqz0 ↦ by
      have hpz0 : Complex.evalHInftyDisc a z * p₀.eval z = 0 := by
        rw [← heq₀ z hz, hqz0, mul_zero]
      have hp0 : p₀.eval z = 0 :=
        (mul_eq_zero.mp hpz0).resolve_left (hab.evalHInftyDisc_ne_zero z hz)
      rcases hcop with ⟨u, v, huv⟩
      have h1 := congrArg (Polynomial.eval z) huv
      simp [hqz0, hp0] at h1
    obtain ⟨c, r, a₁, _, hc_norm, hr_closed, _, _, hr_sph, ha₁b₁, ha₁_eval, _⟩ :=
      exists_fejerRiesz_pythagoreanPair_of_ne_zero_ball hcop hq₀_ball
    have hb_poly_eq : b * polyHInfty q₀ = a * polyHInfty p₀ := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro z
      rw [← Complex.bcfZeroExtend_of_mem _ z.property, ← Complex.bcfZeroExtend_of_mem _ z.property,
        ← Complex.evalHInftyDisc_def, ← Complex.evalHInftyDisc_def,
        Complex.evalHInftyDisc_mul_of_mem _ _ z.property, Complex.evalHInftyDisc_mul_of_mem _ _
            z.property,
        evalHInftyDisc_polyHInfty q₀ z.property, evalHInftyDisc_polyHInfty p₀ z.property, heq₀
            z.val z.property]
    have ha₁_poly_eq : a₁ * polyHInfty r = polyHInfty (Polynomial.C c * q₀) := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro z
      rw [← Complex.bcfZeroExtend_of_mem _ z.property, ← Complex.bcfZeroExtend_of_mem _ z.property,
        ← Complex.evalHInftyDisc_def, ← Complex.evalHInftyDisc_def,
        Complex.evalHInftyDisc_mul_of_mem _ _ z.property, evalHInftyDisc_polyHInfty r z.property,
        evalHInftyDisc_polyHInfty _ z.property, ha₁_eval z.val z.property, Polynomial.eval_mul,
            Polynomial.eval_C,
        div_mul_cancel₀ _ (hr_closed z.val (ball_subset_closedBall z.property))]
    have hae_bq : ∀ᵐ t : UnitAddCircle ∂volume,
        Complex.radialBoundaryValue b t * q₀.eval (toC t) =
          Complex.radialBoundaryValue a t * p₀.eval (toC t) := by
      filter_upwards [Complex.fatouRadialLimitProperty b, Complex.fatouRadialLimitProperty a]
        with t ⟨Lb, hLb⟩ ⟨La, hLa⟩
      have h1 := hLb.mul (hasRadialBoundaryLimitAt_polyHInfty q₀ t)
      have h2 := hLa.mul (hasRadialBoundaryLimitAt_polyHInfty p₀ t)
      rw [hb_poly_eq] at h1
      rw [hLb.radialBoundaryValue_eq, hLa.radialBoundaryValue_eq]
      exact h1.radialBoundaryValue_eq.symm.trans h2.radialBoundaryValue_eq
    have hae_a₁r : ∀ᵐ t : UnitAddCircle ∂volume,
        Complex.radialBoundaryValue a₁ t * r.eval (toC t) = c * q₀.eval (toC t) := by
      filter_upwards [Complex.fatouRadialLimitProperty a₁] with t ⟨La₁, hLa₁⟩
      have h1 := hLa₁.mul (hasRadialBoundaryLimitAt_polyHInfty r t)
      rw [ha₁_poly_eq] at h1
      have h2 := hasRadialBoundaryLimitAt_polyHInfty (Polynomial.C c * q₀) t
      rw [hLa₁.radialBoundaryValue_eq]
      have heq' := h1.radialBoundaryValue_eq.symm.trans h2.radialBoundaryValue_eq
      simpa only [Polynomial.eval_mul, Polynomial.eval_C] using heq'
    have hpy_a₁b : ∀ᵐ t : UnitAddCircle ∂volume,
        ‖Complex.radialBoundaryValue a₁ t‖ ^ 2 + ‖Complex.radialBoundaryValue b t‖ ^ 2 = 1 := by
      filter_upwards [hae_bq, hae_a₁r, (Complex.isPythagoreanPair_iff.mp hab).2.2.2.2.2]
        with t hbq ha₁r hpy
      have hr_nz : ‖r.eval (toC t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 <| norm_ne_zero_iff.mpr <|
        hr_closed (toC t) (by rw [mem_closedBall_zero_iff, Circle.norm_coe])
      have hbq_sq : ‖Complex.radialBoundaryValue b t‖ ^ 2 * ‖q₀.eval (toC t)‖ ^ 2 =
          ‖Complex.radialBoundaryValue a t‖ ^ 2 * ‖p₀.eval (toC t)‖ ^ 2 := by
        have := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hbq
        simpa only [norm_mul, mul_pow] using this
      have hb_r : ‖Complex.radialBoundaryValue b t‖ ^ 2 * ‖r.eval (toC t)‖ ^ 2 =
          ‖p₀.eval (toC t)‖ ^ 2 := by
        rw [← hr_sph (toC t) (Circle.norm_coe _), mul_add, hbq_sq]
        have ha_sq : ‖Complex.radialBoundaryValue a t‖ ^ 2 =
            1 - ‖Complex.radialBoundaryValue b t‖ ^ 2 := by linarith
        rw [ha_sq]
        ring
      have ha₁_r : ‖Complex.radialBoundaryValue a₁ t‖ ^ 2 * ‖r.eval (toC t)‖ ^ 2 =
          ‖q₀.eval (toC t)‖ ^ 2 := by
        have := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ha₁r
        simpa only [norm_mul, mul_pow, hc_norm, one_pow, one_mul] using this
      have hsum : (‖Complex.radialBoundaryValue a₁ t‖ ^ 2 +
            ‖Complex.radialBoundaryValue b t‖ ^ 2) * ‖r.eval (toC t)‖ ^ 2 =
          ‖r.eval (toC t)‖ ^ 2 := by
        linarith [hr_sph (toC t) (Circle.norm_coe _)]
      exact mul_right_cancel₀ hr_nz (by simpa only [one_mul] using hsum)
    have ha₁b : Complex.IsPythagoreanPair a₁ b := by
      have ha₁_p := Complex.isPythagoreanPair_iff.mp ha₁b₁
      have hab_p := Complex.isPythagoreanPair_iff.mp hab
      exact Complex.isPythagoreanPair_iff.mpr
        ⟨ha₁_p.1, hab_p.2.1, ha₁_p.2.2.1, ha₁_p.2.2.2.1, ha₁_p.2.2.2.2.1, hpy_a₁b⟩
    have ha₁_eq_a : a₁ = a :=
      (Complex.eq_pythagoreanMate_of_isPythagoreanPair ha₁b).trans
        (Complex.eq_pythagoreanMate_of_isPythagoreanPair hab).symm
    have hr_ne : r ≠ 0 := fun h0 ↦
      hr_closed 0 (mem_closedBall_self zero_le_one) (by rw [h0, Polynomial.eval_zero])
    refine Complex.isRationalHInfty_iff.mpr ⟨Polynomial.C c * p₀, r, hr_ne, fun z hz ↦ ?_⟩
    have ha_z : Complex.evalHInftyDisc a z = c * q₀.eval z / r.eval z := by
      rw [← ha₁_eq_a]; exact ha₁_eval z hz
    have hmul : Complex.evalHInftyDisc b z * q₀.eval z =
        (c * p₀.eval z / r.eval z) * q₀.eval z := by
      rw [heq₀ z hz, ha_z]; ring
    have hb_z : Complex.evalHInftyDisc b z = c * p₀.eval z / r.eval z :=
      mul_right_cancel₀ (hq₀_ball z hz) hmul
    rw [hb_z, Polynomial.eval_mul, Polynomial.eval_C,
      div_mul_cancel₀ _ (hr_closed z (ball_subset_closedBall hz))]

end FejerRieszPythagorean

end DeBrangesRovnyak
