/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Hyperbolic Genus Power Series, Mehler ODEs, and the Even Exterior Algebra

Provides the formal power-series identities underlying the Mehler heat kernel and the Hirzebruch
`L`-genus factorization, together with the commutative even exterior subalgebra `EvenExterior n`
and exterior-degree grading tools needed to evaluate curvature polynomials in `ExteriorAlgebra`.

## Main declarations

- `TauCeti.coshSeries`, `TauCeti.sinhSeries`: formal hyperbolic power series over any `ℚ`-algebra.
- `TauCeti.hirzebruchLSeries_eq_rescale_two_aHatSeries_mul_coshSeries`:
  `L(X) = Â(2 X) · cosh X`.
- `TauCeti.logOf_hirzebruchLSeries`: `log L(X) = log Â(2 X) + log cosh X`.
- `TauCeti.X_mul_derivative_hirzebruchLSeries_riccati`: Riccati ODE `X L'(X) = L(X) - L(X)² + X²`.
- `TauCeti.X_mul_logDeriv_rescale_two_aHatSeries`: determinant ODE `X (log Â(2X))' = 1 - L(X)`.
- `TauCeti.EvenExterior`: commutative even subalgebra of `ExteriorAlgebra ℝ (Fin n → ℝ)`.
- `TauCeti.topExteriorCoeff_exp_scale_homogeneous`: rescaling degree-`4j` summands by `s^j`
  multiplies the top-degree `4k` exponential coefficient by `s^k`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Finset Module PowerSeries
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

/-! ### 1. Hyperbolic power series, rescaling calculus, and Mehler ODEs -/

section PowerSeriesIdentities

/-- The formal hyperbolic cosine series `cosh X = (e^X + e^{-X}) / 2`. -/
def coshSeries (A : Type*) [CommRing A] [Algebra ℚ A] : A⟦X⟧ :=
  C (algebraMap ℚ A 2⁻¹) * (exp A + rescale (-1) (exp A))

/-- Definitional unfolding of `TauCeti.coshSeries`. -/
theorem coshSeries_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    coshSeries A = C (algebraMap ℚ A 2⁻¹) * (exp A + rescale (-1) (exp A)) := by rfl

/-- The formal hyperbolic sine series `sinh X = (e^X - e^{-X}) / 2`. -/
def sinhSeries (A : Type*) [CommRing A] [Algebra ℚ A] : A⟦X⟧ :=
  C (algebraMap ℚ A 2⁻¹) * (exp A - rescale (-1) (exp A))

/-- Definitional unfolding of `TauCeti.sinhSeries`. -/
theorem sinhSeries_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    sinhSeries A = C (algebraMap ℚ A 2⁻¹) * (exp A - rescale (-1) (exp A)) := by rfl

private lemma two_mul_inv_two (A : Type*) [CommRing A] [Algebra ℚ A] :
    (2 : A) * algebraMap ℚ A 2⁻¹ = 1 := by
  rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
  norm_num

private lemma C_inv_two_mul_two (A : Type*) [CommRing A] [Algebra ℚ A] :
    C (algebraMap ℚ A 2⁻¹) * (2 : A⟦X⟧) = 1 := by
  rw [← map_ofNat C 2, ← map_mul, mul_comm, two_mul_inv_two, map_one]

private lemma rescale_C_eq {A : Type*} [CommRing A] (c r : A) : rescale c (C r) = C r := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

@[simp]
theorem constantCoeff_coshSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    constantCoeff (coshSeries A) = 1 := by
  rw [coshSeries_def, map_mul, constantCoeff_C, map_add, constantCoeff_rescale, constantCoeff_exp,
    one_add_one_eq_two, mul_comm, two_mul_inv_two]

@[simp]
theorem constantCoeff_sinhSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    constantCoeff (sinhSeries A) = 0 := by
  rw [sinhSeries_def, map_mul, constantCoeff_C, map_sub, constantCoeff_rescale, constantCoeff_exp,
    sub_self, mul_zero]

@[simp]
theorem rescale_neg_one_coshSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    rescale (-1) (coshSeries A) = coshSeries A := by
  rw [coshSeries_def, map_mul, rescale_C_eq, map_add, rescale_rescale, neg_mul_neg, one_mul,
    rescale_one, RingHom.id_apply, add_comm]

@[simp]
theorem rescale_neg_one_sinhSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    rescale (-1) (sinhSeries A) = -sinhSeries A := by
  rw [sinhSeries_def, map_mul, rescale_C_eq, map_sub, rescale_rescale, neg_mul_neg, one_mul,
    rescale_one, RingHom.id_apply, ← neg_sub, mul_neg]

theorem coeff_coshSeries (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    coeff n (coshSeries A) =
      algebraMap ℚ A (2⁻¹ * ((1 + (-1 : ℚ) ^ n) * (n.factorial : ℚ)⁻¹)) := by
  rw [coshSeries_def, coeff_C_mul, map_add, coeff_rescale, coeff_exp]
  rw [← map_one (algebraMap ℚ A), ← map_neg, ← map_pow, ← map_mul, ← map_add, ← map_mul]
  congr 1
  ring

@[simp]
theorem coeff_coshSeries_of_odd (A : Type*) [CommRing A] [Algebra ℚ A] {n : ℕ} (hn : Odd n) :
    coeff n (coshSeries A) = 0 := by
  rw [coeff_coshSeries, hn.neg_one_pow]
  norm_num

theorem coeff_coshSeries_even (A : Type*) [CommRing A] [Algebra ℚ A] (j : ℕ) :
    coeff (2 * j) (coshSeries A) = algebraMap ℚ A ((2 * j).factorial : ℚ)⁻¹ := by
  rw [coeff_coshSeries, Even.neg_one_pow ⟨j, by omega⟩]
  congr 1
  ring

@[simp]
theorem derivative_coshSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    d⁄dX (coshSeries A) = sinhSeries A := by
  rw [coshSeries_def, sinhSeries_def, Derivation.leibniz, derivative_C, smul_zero, add_zero,
    smul_eq_mul, map_add, derivative_exp, derivative_rescale, derivative_exp, map_neg, map_one,
    neg_one_mul, ← sub_eq_add_neg]

@[simp]
theorem derivative_sinhSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    d⁄dX (sinhSeries A) = coshSeries A := by
  rw [sinhSeries_def, coshSeries_def, Derivation.leibniz, derivative_C, smul_zero, add_zero,
    smul_eq_mul, map_sub, derivative_exp, derivative_rescale, derivative_exp, map_neg, map_one,
    neg_one_mul, sub_neg_eq_add]

/-- Formal logarithmic derivative under rescaling: `(log f(c X))' = c · (log f)'(c X)`. -/
theorem logDeriv_rescale {A : Type*} [CommRing A] [Algebra ℚ A] (c : A) {f : A⟦X⟧}
    (hf : constantCoeff f = 1) :
    logDeriv (rescale c f) = C c * rescale c (logDeriv f) := by
  rw [logDeriv_def, PowerSeries.logOf_rescale c hf, derivative_rescale, ← logDeriv_def]

/-- All odd coefficients of the formal logarithm of an even series vanish. -/
theorem coeff_logOf_of_even_of_odd {A : Type*} [CommRing A] [Algebra ℚ A] {f : A⟦X⟧}
    (hf : constantCoeff f = 1) (heven : rescale (-1) f = f) {n : ℕ} (hn : Odd n) :
    coeff n (logOf f) = 0 := by
  have hev : rescale (-1) (logOf f) = logOf f := by
    rw [← PowerSeries.logOf_rescale (-1) hf, heven]
  have h := congrArg (coeff n) hev
  rw [coeff_rescale, hn.neg_one_pow, neg_one_mul] at h
  have h2 : (2 : A) * coeff n (logOf f) = 0 := by linear_combination -h
  have h1 := congrArg (algebraMap ℚ A 2⁻¹ * ·) h2
  rw [← mul_assoc, mul_comm (algebraMap ℚ A 2⁻¹) (2 : A), two_mul_inv_two, one_mul, mul_zero] at h1
  exact h1

/-- `Â(2 X) · sinh X = X`. -/
theorem rescale_two_aHatSeries_mul_sinhSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    rescale 2 (aHatSeries A) * sinhSeries A = X := by
  have h := congrArg (rescale (2 : A)) (aHatSeries_mul_sub A)
  simp only [map_mul, map_sub, rescale_rescale, rescale_X, map_ofNat] at h
  have h2 : algebraMap ℚ A 2⁻¹ * (2 : A) = 1 := by rw [mul_comm, two_mul_inv_two]
  have h2neg : -algebraMap ℚ A 2⁻¹ * (2 : A) = -1 := by rw [neg_mul, h2]
  rw [h2, h2neg, rescale_one, RingHom.id_apply] at h
  rw [sinhSeries_def]
  linear_combination C (algebraMap ℚ A 2⁻¹) * h + X * C_inv_two_mul_two A

/-- **Product factorization of the Hirzebruch `L`-series**: `L(X) = Â(2 X) · cosh X`. -/
theorem hirzebruchLSeries_eq_rescale_two_aHatSeries_mul_coshSeries (A : Type*)
    [CommRing A] [Algebra ℚ A] :
    hirzebruchLSeries A = rescale 2 (aHatSeries A) * coshSeries A := by
  rw [eq_comm, eq_hirzebruchLSeries_iff]
  have hsh := rescale_two_aHatSeries_mul_sinhSeries A
  have hsub : exp A - rescale (-1) (exp A) = 2 * sinhSeries A := by
    rw [sinhSeries_def, ← mul_assoc, mul_comm (2 : A⟦X⟧), C_inv_two_mul_two, one_mul]
  have hadd : exp A + rescale (-1) (exp A) = 2 * coshSeries A := by
    rw [coshSeries_def, ← mul_assoc, mul_comm (2 : A⟦X⟧), C_inv_two_mul_two, one_mul]
  rw [hsub, hadd]
  linear_combination 2 * coshSeries A * hsh

/-- **Logarithmic splitting of the `L`-series**: `log L(X) = log Â(2 X) + log cosh X`. -/
theorem logOf_hirzebruchLSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    logOf (hirzebruchLSeries A) =
      logOf (rescale 2 (aHatSeries A)) + logOf (coshSeries A) := by
  rw [hirzebruchLSeries_eq_rescale_two_aHatSeries_mul_coshSeries A, logOf_mul]
  · rw [constantCoeff_rescale, constantCoeff_aHatSeries]
  · exact constantCoeff_coshSeries A

/-- **Mehler Riccati ODE** for the Hirzebruch `L`-series: `X L'(X) = L(X) - L(X)² + X²`. -/
theorem X_mul_derivative_hirzebruchLSeries_riccati (A : Type*) [CommRing A] [Algebra ℚ A] :
    X * d⁄dX (hirzebruchLSeries A) =
      hirzebruchLSeries A - (hirzebruchLSeries A) ^ 2 + X ^ 2 := by
  have hL : hirzebruchLSeries A * sinhSeries A = X * coshSeries A := by
    have h := hirzebruchLSeries_mul_sub A
    have hsub : exp A - rescale (-1) (exp A) = 2 * sinhSeries A := by
      rw [sinhSeries_def, ← mul_assoc, mul_comm (2 : A⟦X⟧), C_inv_two_mul_two, one_mul]
    have hadd : exp A + rescale (-1) (exp A) = 2 * coshSeries A := by
      rw [coshSeries_def, ← mul_assoc, mul_comm (2 : A⟦X⟧), C_inv_two_mul_two, one_mul]
    rw [hsub, hadd] at h
    linear_combination C (algebraMap ℚ A 2⁻¹) * h +
      (X * coshSeries A - hirzebruchLSeries A * sinhSeries A) * C_inv_two_mul_two A
  have hd := congrArg (d⁄dX) hL
  rw [Derivation.leibniz, Derivation.leibniz, derivative_sinhSeries, derivative_coshSeries,
    derivative_X] at hd
  simp only [smul_eq_mul, mul_one] at hd
  have hA := rescale_two_aHatSeries_mul_sinhSeries A
  have hAC := (hirzebruchLSeries_eq_rescale_two_aHatSeries_mul_coshSeries A).symm
  linear_combination rescale 2 (aHatSeries A) * hd +
    (X - d⁄dX (hirzebruchLSeries A)) * hA + (1 - hirzebruchLSeries A) * hAC

/-- **Mehler determinant ODE**: `X (log Â(2 X))' = 1 - L(X)`. -/
theorem X_mul_logDeriv_rescale_two_aHatSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    X * logDeriv (rescale 2 (aHatSeries A)) = 1 - hirzebruchLSeries A := by
  have hA := rescale_two_aHatSeries_mul_sinhSeries A
  have hAC := (hirzebruchLSeries_eq_rescale_two_aHatSeries_mul_coshSeries A).symm
  have hd := congrArg (d⁄dX) hA
  rw [Derivation.leibniz, derivative_sinhSeries, derivative_X] at hd
  simp only [smul_eq_mul] at hd
  have hld : logDeriv (rescale 2 (aHatSeries A)) * rescale 2 (aHatSeries A) =
      d⁄dX (rescale 2 (aHatSeries A)) :=
    logDeriv_mul _ (by rw [constantCoeff_rescale, constantCoeff_aHatSeries])
  linear_combination hd - hAC + sinhSeries A * hld - logDeriv (rescale 2 (aHatSeries A)) * hA

/-- Coefficient recurrence of the Mehler Riccati ODE for `L(X)`:
`n L_n = L_n - (L²)_n + δ_{n,2}`. -/
theorem coeff_hirzebruchLSeries_riccati (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    (n : A) * coeff n (hirzebruchLSeries A) =
      coeff n (hirzebruchLSeries A) - coeff n ((hirzebruchLSeries A) ^ 2) +
        if n = 2 then 1 else 0 := by
  have h := congrArg (coeff n) (X_mul_derivative_hirzebruchLSeries_riccati A)
  rw [map_add, map_sub] at h
  have hX2 : coeff n ((X : A⟦X⟧) ^ 2) = if n = 2 then 1 else 0 := by
    rw [coeff_X_pow]
  rw [hX2] at h
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, coeff_zero_X_mul] at h ⊢
    exact h
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative] at h
    rw [Nat.cast_succ, mul_comm]
    exact h

/-- Coefficient identity of the Mehler determinant ODE: for `n ≥ 1`,
`n · [X^n] log Â(2 X) = -[X^n] L(X)`. -/
theorem coeff_logOf_rescale_two_aHatSeries_eq (A : Type*) [CommRing A] [Algebra ℚ A]
    {n : ℕ} (hn : 1 ≤ n) :
    (n : A) * coeff n (logOf (rescale 2 (aHatSeries A))) =
      -coeff n (hirzebruchLSeries A) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m + 1)) (X_mul_logDeriv_rescale_two_aHatSeries A)
  rw [coeff_succ_X_mul, coeff_logDeriv, map_sub, coeff_one,
    ite_eq_right (Nat.succ_ne_zero m), zero_sub] at h
  rw [Nat.cast_succ, mul_comm]
  exact h

end PowerSeriesIdentities

/-! ### 2. The commutative even exterior subalgebra and exterior degree grading -/

section EvenExteriorAlgebra

/-- Standard generator `θ_i = ι(e_i)` of `ExteriorAlgebra ℝ (Fin n → ℝ)`. -/
def extGen (n : ℕ) (i : Fin n) : ExteriorAlgebra ℝ (Fin n → ℝ) :=
  ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))

/-- Definitional unfolding of `TauCeti.extGen`. -/
theorem extGen_def (n : ℕ) (i : Fin n) :
    extGen n i = ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ)) := by rfl

@[simp]
theorem extGen_mul_self (n : ℕ) (i : Fin n) : extGen n i * extGen n i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem extGen_mul_swap (n : ℕ) (i j : Fin n) :
    extGen n i * extGen n j = -(extGen n j * extGen n i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) _ _)

/-- A product of two degree-`1` exterior generators commutes with every element of
`ExteriorAlgebra ℝ (Fin n → ℝ)`. -/
theorem extGen_mul_commute (n : ℕ) (i j : Fin n) (x : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    (extGen n i * extGen n j) * x = x * (extGen n i * extGen n j) := by
  have hι : ∀ v : Fin n → ℝ,
      (extGen n i * extGen n j) * ExteriorAlgebra.ι ℝ v =
        ExteriorAlgebra.ι ℝ v * (extGen n i * extGen n j) := by
    intro v
    have h1 := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ)
      (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) v)
    have h2 := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ)
      (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)) v)
    change extGen n j * ExteriorAlgebra.ι ℝ v = -(ExteriorAlgebra.ι ℝ v * extGen n j) at h1
    change extGen n i * ExteriorAlgebra.ι ℝ v = -(ExteriorAlgebra.ι ℝ v * extGen n i) at h2
    calc (extGen n i * extGen n j) * ExteriorAlgebra.ι ℝ v
        = extGen n i * (extGen n j * ExteriorAlgebra.ι ℝ v) := mul_assoc _ _ _
      _ = extGen n i * -(ExteriorAlgebra.ι ℝ v * extGen n j) := by rw [h1]
      _ = -((extGen n i * ExteriorAlgebra.ι ℝ v) * extGen n j) := by rw [mul_neg, mul_assoc]
      _ = -(-(ExteriorAlgebra.ι ℝ v * extGen n i) * extGen n j) := by rw [h2]
      _ = ExteriorAlgebra.ι ℝ v * (extGen n i * extGen n j) := by rw [neg_mul, neg_neg, mul_assoc]
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι v => exact hι v
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- The **even exterior subalgebra** generated over `ℝ` by pairwise products `θ_i * θ_j`.
It is a commutative `ℝ`-subalgebra of `ExteriorAlgebra ℝ (Fin n → ℝ)`. -/
def EvenExterior (n : ℕ) : Subalgebra ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) :=
  Algebra.adjoin ℝ {x | ∃ i j : Fin n, x = extGen n i * extGen n j}

/-- Definitional unfolding of `TauCeti.EvenExterior`. -/
theorem EvenExterior_def (n : ℕ) :
    EvenExterior n = Algebra.adjoin ℝ {x | ∃ i j : Fin n, x = extGen n i * extGen n j} := by rfl

theorem extGen_mul_mem_evenExterior (n : ℕ) (i j : Fin n) :
    extGen n i * extGen n j ∈ EvenExterior n :=
  Algebra.subset_adjoin ⟨i, j, rfl⟩

/-- Every element of `EvenExterior n` lies in the center of `ExteriorAlgebra ℝ (Fin n → ℝ)`. -/
theorem commute_of_mem_evenExterior {n : ℕ} {a : ExteriorAlgebra ℝ (Fin n → ℝ)}
    (ha : a ∈ EvenExterior n) (x : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    a * x = x * a := by
  rw [EvenExterior_def] at ha
  refine Algebra.adjoin_induction (p := fun y _ ↦ y * x = x * y) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, j, rfl⟩
    exact extGen_mul_commute n i j x
  · intro r; exact Algebra.commutes r x
  · intro y z _ _ hy hz; rw [add_mul, mul_add, hy, hz]
  · intro y z _ _ hy hz; rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]

instance instCommRingEvenExterior (n : ℕ) : CommRing (EvenExterior n) where
  __ := (EvenExterior n).toSubring.toRing
  mul_comm a b := Subtype.ext (commute_of_mem_evenExterior a.property b.val)

instance instAlgebraRatEvenExterior (n : ℕ) : Algebra ℚ (EvenExterior n) :=
  Algebra.compHom (EvenExterior n) (algebraMap ℚ ℝ)

@[simp]
theorem coe_evenExterior_algebraMap_rat (n : ℕ) (q : ℚ) :
    ((algebraMap ℚ (EvenExterior n) q : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      algebraMap ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) (q : ℝ) := by
  rfl

/-- Every element of `⋀[ℝ]^d (Fin n → ℝ)` has vanishing `topExteriorCoeff n` whenever `d ≠ n`. -/
theorem topExteriorCoeff_eq_zero_of_mem_exteriorPower_ne {n d : ℕ} (hd : d ≠ n)
    {x : ExteriorAlgebra ℝ (Fin n → ℝ)} (hx : x ∈ ⋀[ℝ]^d (Fin n → ℝ)) :
    topExteriorCoeff n x = 0 := by
  let b := Pi.basisFun ℝ (Fin n)
  let y : ⋀[ℝ]^d (Fin n → ℝ) := ⟨x, hx⟩
  have hsum : x = ∑ t : Set.powersetCard (Fin n) d,
      ((b.exteriorPower d).repr y t) • b.ExteriorAlgebra t.val := by
    simpa [y, ExteriorAlgebra.basis_eq_coe_basis] using
      congrArg Subtype.val ((b.exteriorPower d).sum_repr y).symm
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have htne : t.val ≠ Finset.univ := fun h ↦ hd (by simpa [h] using t.property.symm)
  rw [map_smul, topExteriorCoeff_def, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    ite_eq_right htne.symm, smul_zero]

/-- Above degree `n`, the exterior power `⋀[ℝ]^d (Fin n → ℝ)` is zero. -/
theorem eq_zero_of_mem_exteriorPower_gt {n d : ℕ} (hd : n < d)
    {x : ExteriorAlgebra ℝ (Fin n → ℝ)} (hx : x ∈ ⋀[ℝ]^d (Fin n → ℝ)) : x = 0 := by
  let b := Pi.basisFun ℝ (Fin n)
  let y : ⋀[ℝ]^d (Fin n → ℝ) := ⟨x, hx⟩
  have hsum : x = ∑ t : Set.powersetCard (Fin n) d,
      ((b.exteriorPower d).repr y t) • b.ExteriorAlgebra t.val := by
    simpa [y, ExteriorAlgebra.basis_eq_coe_basis] using
      congrArg Subtype.val ((b.exteriorPower d).sum_repr y).symm
  rw [hsum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hle : t.val.card ≤ n := by simpa using Finset.card_le_univ t.val
  have ht : t.val.card = d := t.property
  omega

/-- Every product `extGen n i * extGen n j` lies in the exterior square `⋀[ℝ]^2 (Fin n → ℝ)`. -/
theorem extGen_mul_mem_exteriorPower_two (n : ℕ) (i j : Fin n) :
    extGen n i * extGen n j ∈ ⋀[ℝ]^2 (Fin n → ℝ) := by
  have hi : extGen n i ∈ ⋀[ℝ]^1 (Fin n → ℝ) := by
    change ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ)) ∈
      (LinearMap.range (ExteriorAlgebra.ι ℝ : (Fin n → ℝ) →ₗ[ℝ] _)) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _
  have hj : extGen n j ∈ ⋀[ℝ]^1 (Fin n → ℝ) := by
    change ExteriorAlgebra.ι ℝ (Pi.single j (1 : ℝ)) ∈
      (LinearMap.range (ExteriorAlgebra.ι ℝ : (Fin n → ℝ) →ₗ[ℝ] _)) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _
  exact SetLike.GradedMul.mul_mem hi hj

/-- Powers of a matrix whose entries lie in `⋀[ℝ]^2` have entries in `⋀[ℝ]^(2 * m)`. -/
theorem matrix_pow_mem_exteriorPower {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) (ExteriorAlgebra ℝ (Fin n → ℝ)))
    (hΩ : ∀ p q, Ω p q ∈ ⋀[ℝ]^2 (Fin n → ℝ)) :
    ∀ (m : ℕ) (p q : Fin n), (Ω ^ m) p q ∈ ⋀[ℝ]^(2 * m) (Fin n → ℝ)
  | 0, p, q => by
    rw [pow_zero, Matrix.one_apply, mul_zero]
    split_ifs
    · exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  | m + 1, p, q => by
    rw [pow_succ, Matrix.mul_apply, mul_add, mul_one]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    exact SetLike.GradedMul.mul_mem (matrix_pow_mem_exteriorPower Ω hΩ m p r) (hΩ r q)

/-- The trace of `Ω ^ m` for a matrix `Ω` over `EvenExterior n` with `2`-form entries lies in
`⋀[ℝ]^(2 * m)`. -/
theorem trace_matrix_pow_mem_exteriorPower {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) (EvenExterior n))
    (hΩ : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈ ⋀[ℝ]^2 (Fin n → ℝ)) (m : ℕ) :
    ((Matrix.trace (Ω ^ m) : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈
      ⋀[ℝ]^(2 * m) (Fin n → ℝ) := by
  let f := (EvenExterior n).val
  have hpow : (Ω ^ m).map f = (Ω.map f) ^ m := by
    induction m with
    | zero => simp [Matrix.map_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      exact Matrix.map_mul (f := f.toRingHom)
  have htr : ((Matrix.trace (Ω ^ m) : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      Matrix.trace ((Ω.map f) ^ m) := by
    rw [← hpow, Matrix.trace, Matrix.trace]
    exact map_sum f _ _
  rw [htr]
  exact Submodule.sum_mem _ fun p _ ↦ matrix_pow_mem_exteriorPower (Ω.map f) hΩ m p p

/-- **Homogeneous exponential scaling law**: if `A j ∈ ⋀[ℝ]^(4 * j)` for each `j ∈ Icc 1 k`, then
scaling each `A j` by `s ^ j` multiplies `topExteriorCoeff (4 * k)` of the truncated exponential
by `s ^ k`. -/
theorem topExteriorCoeff_exp_scale_homogeneous (k : ℕ) (s : ℝ)
    (A : ℕ → ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))
    (hA : ∀ j ∈ Finset.Icc 1 k, A j ∈ ⋀[ℝ]^(4 * j) (Fin (4 * k) → ℝ)) :
    topExteriorCoeff (4 * k)
        (∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) •
          (∑ j ∈ Finset.Icc 1 k, (s ^ j) • A j) ^ m) =
      s ^ k * topExteriorCoeff (4 * k)
        (∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) •
          (∑ j ∈ Finset.Icc 1 k, A j) ^ m) := by
  have hpow : ∀ m : ℕ,
      topExteriorCoeff (4 * k) ((∑ j ∈ Finset.Icc 1 k, (s ^ j) • A j) ^ m) =
        s ^ k * topExteriorCoeff (4 * k) ((∑ j ∈ Finset.Icc 1 k, A j) ^ m) := by
    intro m
    have hprod_mem : ∀ (l : List ℕ), (∀ j ∈ l, j ∈ Finset.Icc 1 k) →
        (l.map A).prod ∈ ⋀[ℝ]^(4 * l.sum) (Fin (4 * k) → ℝ) := by
      intro l
      induction l with
      | nil =>
        intro _; simp only [List.map_nil, List.prod_nil, List.sum_nil, mul_zero]
        exact SetLike.GradedOne.one_mem
      | cons j tl ih =>
        intro hmem
        simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add]
        exact SetLike.GradedMul.mul_mem
          (hA j (hmem j List.mem_cons_self))
          (ih fun j' hj' ↦ hmem j' (List.mem_cons_of_mem j hj'))
    have hpow_list : ∀ (B : ℕ → ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)),
        (∑ j ∈ Finset.Icc 1 k, B j) ^ m =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 k),
            ((List.ofFn f).map B).prod := by
      intro B
      induction m with
      | zero =>
        simp
      | succ m ih =>
        rw [pow_succ', ih, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun p _ ↦ Fin.cons p.1 p.2)
          (fun p hp ↦ ?_)
          (fun p₁ _ p₂ _ h ↦ ?_)
          (fun g hg ↦ ?_)
          (fun p _ ↦ ?_)
        · rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_product] at hp
          refine Fin.cases ?_ ?_ i
          · simpa using hp.1
          · intro r; simpa using (Fintype.mem_piFinset.mp hp.2) r
        · have h0 := congrArg (fun f ↦ f 0) h
          have ht : p₁.2 = p₂.2 := funext fun r ↦ by
            simpa using congrArg (fun f ↦ f r.succ) h
          exact Prod.ext (by simpa using h0) ht
        · refine ⟨(g 0, Fin.tail g), ?_, ?_⟩
          · rw [Finset.mem_product, Fintype.mem_piFinset]
            exact ⟨(Fintype.mem_piFinset.mp hg) 0, fun r ↦ (Fintype.mem_piFinset.mp hg) r.succ⟩
          · ext i; exact Fin.cons_self_tail g ▸ rfl
        · simp [List.ofFn_succ]
    rw [hpow_list (fun j ↦ (s ^ j) • A j), hpow_list A, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hsmul : ∀ (l : List ℕ),
        (l.map fun j ↦ (s ^ j) • A j).prod = (s ^ l.sum) • (l.map A).prod := by
      intro l
      induction l with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_smul, pow_add]
        congr 1
        ring
    rw [hsmul, map_smul, smul_eq_mul]
    have hmem : ((List.ofFn f).map A).prod ∈ ⋀[ℝ]^(4 * (List.ofFn f).sum) (Fin (4 * k) → ℝ) :=
      hprod_mem (List.ofFn f) fun j hj ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
        exact Fintype.mem_piFinset.mp hf i
    by_cases hsum : (List.ofFn f).sum = k
    · rw [hsum]
    · have hne : 4 * (List.ofFn f).sum ≠ 4 * k := by omega
      rw [topExteriorCoeff_eq_zero_of_mem_exteriorPower_ne hne hmem, mul_zero, mul_zero]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hpow m]
  ring

end EvenExteriorAlgebra

/-! ### 3. Properties of `curvatureTwoFormMatrix` in `EvenExterior` -/

section CurvatureTwoFormProps

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every entry of `curvatureTwoFormMatrix` lies in the exterior square `⋀[ℝ]^2`. -/
theorem curvatureTwoFormMatrix_mem_exteriorPower_two {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) (p q : Fin n) :
    curvatureTwoFormMatrix I M x e p q ∈ ⋀[ℝ]^2 (Fin n → ℝ) := by
  rw [curvatureTwoFormMatrix_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ ?_)
  exact extGen_mul_mem_exteriorPower_two n a b

/-- Every entry of `curvatureTwoFormMatrix` lies in the commutative even exterior subalgebra. -/
theorem curvatureTwoFormMatrix_mem_evenExterior {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) (p q : Fin n) :
    curvatureTwoFormMatrix I M x e p q ∈ EvenExterior n := by
  rw [curvatureTwoFormMatrix_apply]
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.sum_mem _ fun b _ ↦
    Subalgebra.smul_mem _ ?_ _) _
  exact extGen_mul_mem_evenExterior n a b

/-- The curvature `2`-form matrix in an orthonormal basis is skew-symmetric: `Ω q p = -Ω p q`. -/
theorem curvatureTwoFormMatrix_skew {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) (p q : Fin n) :
    curvatureTwoFormMatrix I M x e q p = -curvatureTwoFormMatrix I M x e p q := by
  rw [curvatureTwoFormMatrix_apply, curvatureTwoFormMatrix_apply, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← neg_smul]
  congr 1
  have hskew := (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    |>.inner_curvatureTensor_eq_neg x (e a) (e b) (e p) (e q)
  rwa [real_inner_comm _ (e p)] at hskew

end CurvatureTwoFormProps

end TauCeti
