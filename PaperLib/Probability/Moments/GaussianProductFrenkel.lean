/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import PaperLib.LinearAlgebra.Matrix.PermanentInequality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Frenkel's Quadratic Gaussian Product Inequality

This module establishes the multivariate Gaussian law characterization in terms of
`ProbabilityTheory.multivariateGaussian` and `TauCeti.covMatrix`, develops the Hermite–monomial
orthogonality and top-chaos projection framework on finite products of standard Gaussian measures,
and proves Frenkel's permanent lower bound and the resulting quadratic Gaussian product inequality
for centered multivariate Gaussian random vectors.

## Main results

- `PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero`: pushforward law
  identification for any centered random vector `X : Ω → EuclideanSpace ℝ ι` with
  `HasGaussianLaw X P`.
- `PaperLib.ProbabilityTheory.integral_hermite_mul_pow_gaussianReal_of_lt` and
  `PaperLib.ProbabilityTheory.integral_hermite_mul_pow_gaussianReal_self`: one-dimensional moments
  of `Polynomial.hermite a` against monomials `x ^ b` under `gaussianReal 0 1`.
- `PaperLib.ProbabilityTheory.integral_prod_hermite_mul_prod_pow_pi_gaussianReal` and
  `PaperLib.ProbabilityTheory.integral_prod_hermite_mul_prod_hermite_pi_gaussianReal`:
  product-measure orthogonality of tensorized probabilists' Hermite polynomials against
  equal-degree monomials and against each other on `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`.
- `PaperLib.ProbabilityTheory.integral_prod_sq_ge_permanent_multivariateGaussian`: Frenkel's
  permanent lower bound `S.permanent ≤ ∫ x, (∏ i, (x i) ^ 2) ∂multivariateGaussian 0 S` for any
  real positive semidefinite matrix `S : Matrix ι ι ℝ`.
- `PaperLib.ProbabilityTheory.integral_prod_sq_ge_prod_integral_sq_multivariateGaussian` and
  `PaperLib.ProbabilityTheory.HasGaussianLaw.integral_prod_sq_ge_prod_integral_sq`: the quadratic
  Gaussian product inequality `(∏ i, E[(X i) ^ 2]) ≤ E[∏ i, (X i) ^ 2]` for centered multivariate
  Gaussian measures and random vectors, obtained by combining Frenkel's permanent bound with
  Marcus's permanent dominance inequality (`PaperLib.Matrix.PosSemidef.permanent_ge_prod_diag`).
- `PaperLib.ProbabilityTheory.exists_posSemidef_fin2_permanent_lt_integral_prod_sq` and
  `PaperLib.ProbabilityTheory.exists_hasGaussianLaw_noncentered_integral_prod_sq_lt_prod`:
  concrete strictness and non-centered sharpness witnesses in dimension `2`.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- P. E. Frenkel, *Pfaffians, Hafnians and products of real linear functionals*, Math. Res. Lett.
  **15** (2008), 351–358.
- D. Malicet, I. Nourdin, G. Peccati, and G. Poly, *Squared chaotic random variables: new moment
  inequalities with applications*, J. Funct. Anal. **270** (2016), 649–670.
- M. Marcus, *The Hadamard theorem for permanents*, Proc. Amer. Math. Soc. **15** (1964), 967–973.

## Tags

Gaussian product inequality, permanent, Hermite polynomials, Wiener chaos, multivariate Gaussian
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Characterization of Multivariate Gaussian Laws -/

section MultivariateLaw

private lemma isGaussian_eq_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] :
    μ = multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ) := by
  have hmem : MemLp id 2 μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).memLp_two
  have hS : (TauCeti.covMatrix μ).PosSemidef := TauCeti.posSemidef_covMatrix μ hmem
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian']
    rfl
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix μ hmem, covarianceBilin_multivariateGaussian hS]
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasGaussianLaw_hasLaw_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) :
    HasLaw X (multivariateGaussian (∫ ω, X ω ∂P) (TauCeti.covMatrix (P.map X))) P := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  refine ⟨hX.aemeasurable, ?_⟩
  have hmean : ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P :=
    integral_map hX.aemeasurable measurable_id.aestronglyMeasurable
  rw [← hmean]
  exact isGaussian_eq_multivariateGaussian (P.map X)

/-- A centered finite-dimensional Gaussian random vector `X : Ω → EuclideanSpace ℝ ι` has
pushforward measure `multivariateGaussian 0 (TauCeti.covMatrix (P.map X))`. -/
theorem HasGaussianLaw.map_eq_multivariateGaussian_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) :
    P.map X = multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
  simpa [hmean] using (hasGaussianLaw_hasLaw_multivariateGaussian hX).map_eq

end MultivariateLaw

/-! ### Section 2: Hermite–Monomial Moments and Product Orthogonality -/

section HermiteOrthogonality

private lemma integrable_aeval_gaussianReal (p : Polynomial ℤ) :
    Integrable (fun x : ℝ ↦ Polynomial.aeval x p) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have h := (TauCeti.integrable_aeval_mul_gaussian p).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
  ring

private lemma integral_pow_mul_hermite_mul_gaussian_of_lt :
    ∀ {a b : ℕ}, b < a →
      (∫ x : ℝ, x ^ b * Polynomial.aeval x (Polynomial.hermite a) *
        Real.exp (-(x ^ 2 / 2))) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | a + 1, 0, _ => by
    have h := TauCeti.integral_aeval_mul_hermite_succ (1 : Polynomial ℤ) a
    simpa using h
  | a + 1, b + 1, h => by
    have hstep := TauCeti.integral_aeval_mul_hermite_succ
      (Polynomial.X ^ (b + 1) : Polynomial ℤ) a
    rw [Polynomial.derivative_X_pow] at hstep
    have h' :
        (∫ x : ℝ, x ^ (b + 1) * Polynomial.aeval x (Polynomial.hermite (a + 1)) *
          Real.exp (-(x ^ 2 / 2))) =
        ((b + 1 : ℕ) : ℝ) *
          (∫ x : ℝ, x ^ b * Polynomial.aeval x (Polynomial.hermite a) *
            Real.exp (-(x ^ 2 / 2))) := by
      simpa only [map_pow, Polynomial.aeval_X, map_mul, map_natCast, mul_assoc,
        add_tsub_cancel_right, integral_const_mul] using hstep
    rw [h', integral_pow_mul_hermite_mul_gaussian_of_lt (Nat.lt_of_succ_lt_succ h), mul_zero]

private lemma integral_pow_mul_hermite_mul_gaussian_self :
    ∀ a : ℕ,
      (∫ x : ℝ, x ^ a * Polynomial.aeval x (Polynomial.hermite a) *
        Real.exp (-(x ^ 2 / 2))) = (a.factorial : ℝ) * Real.sqrt (2 * Real.pi)
  | 0 => by
    have h0 := TauCeti.integral_hermite_mul_hermite_mul_gaussian 0 0
    simpa using h0
  | a + 1 => by
    have hstep := TauCeti.integral_aeval_mul_hermite_succ
      (Polynomial.X ^ (a + 1) : Polynomial ℤ) a
    rw [Polynomial.derivative_X_pow] at hstep
    have h' :
        (∫ x : ℝ, x ^ (a + 1) * Polynomial.aeval x (Polynomial.hermite (a + 1)) *
          Real.exp (-(x ^ 2 / 2))) =
        ((a + 1 : ℕ) : ℝ) *
          (∫ x : ℝ, x ^ a * Polynomial.aeval x (Polynomial.hermite a) *
            Real.exp (-(x ^ 2 / 2))) := by
      simpa only [map_pow, Polynomial.aeval_X, map_mul, map_natCast, mul_assoc,
        add_tsub_cancel_right, integral_const_mul] using hstep
    rw [h', integral_pow_mul_hermite_mul_gaussian_self a, Nat.factorial_succ]
    push_cast
    ring

/-- Every probabilists' Hermite polynomial `Polynomial.hermite a` is orthogonal in
`L²(gaussianReal 0 1)` to all strictly lower-degree monomials `x ^ b` (`b < a`). -/
theorem integral_hermite_mul_pow_gaussianReal_of_lt {a b : ℕ} (h : b < a) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite a) * x ^ b ∂gaussianReal 0 1 = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [show (fun x : ℝ ↦ gaussianPDFReal 0 1 x *
      (Polynomial.aeval x (Polynomial.hermite a) * x ^ b)) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (x ^ b * Polynomial.aeval x (Polynomial.hermite a) * Real.exp (-(x ^ 2 / 2))) from by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    ring]
  rw [integral_const_mul, integral_pow_mul_hermite_mul_gaussian_of_lt h, mul_zero]

/-- The inner product of `Polynomial.hermite a` with the leading monomial `x ^ a` under
`gaussianReal 0 1` equals `a!`. -/
theorem integral_hermite_mul_pow_gaussianReal_self (a : ℕ) :
    ∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite a) * x ^ a ∂gaussianReal 0 1 =
      (a.factorial : ℝ) := by
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [show (fun x : ℝ ↦ gaussianPDFReal 0 1 x *
      (Polynomial.aeval x (Polynomial.hermite a) * x ^ a)) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (x ^ a * Polynomial.aeval x (Polynomial.hermite a) * Real.exp (-(x ^ 2 / 2))) from by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    ring]
  rw [integral_const_mul, integral_pow_mul_hermite_mul_gaussian_self a,
    mul_comm (a.factorial : ℝ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Product-measure orthogonality between a tensorized Hermite polynomial and a monomial of the
same total degree under `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`. -/
theorem integral_prod_hermite_mul_prod_pow_pi_gaussianReal
    {ι : Type*} [Fintype ι] {α₁ α₂ : ι → ℕ}
    (hsum : ∑ r : ι, α₁ r = ∑ r : ι, α₂ r) :
    ∫ g : ι → ℝ,
        (∏ r : ι, Polynomial.aeval (g r) (Polynomial.hermite (α₁ r))) *
        (∏ r : ι, (g r) ^ (α₂ r)) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      if α₁ = α₂ then ∏ r : ι, ((α₁ r).factorial : ℝ) else 0 := by
  have hmul :
      (fun g : ι → ℝ ↦
        (∏ r : ι, Polynomial.aeval (g r) (Polynomial.hermite (α₁ r))) *
        (∏ r : ι, (g r) ^ (α₂ r))) =
      fun g : ι → ℝ ↦
        ∏ r : ι, (Polynomial.aeval (g r) (Polynomial.hermite (α₁ r)) * (g r) ^ (α₂ r)) := by
    ext g
    exact (Finset.prod_mul_distrib).symm
  rw [hmul, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun r x ↦ Polynomial.aeval x (Polynomial.hermite (α₁ r)) * x ^ (α₂ r))]
  split_ifs with h
  · subst h
    refine Finset.prod_congr rfl fun r _ ↦ integral_hermite_mul_pow_gaussianReal_self (α₁ r)
  · have hlt : ∃ r : ι, α₂ r < α₁ r := by
      by_contra hno
      push Not at hno
      have heq : ∀ r ∈ (Finset.univ : Finset ι), α₁ r = α₂ r :=
        (Finset.sum_eq_sum_iff_of_le fun r _ ↦ hno r).mp hsum
      exact h (funext fun r ↦ heq r (Finset.mem_univ r))
    obtain ⟨r₀, hr₀⟩ := hlt
    exact Finset.prod_eq_zero (Finset.mem_univ r₀)
      (integral_hermite_mul_pow_gaussianReal_of_lt hr₀)

/-- Product-measure orthogonality of tensorized probabilists' Hermite polynomials under
`Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`. -/
theorem integral_prod_hermite_mul_prod_hermite_pi_gaussianReal
    {ι : Type*} [Fintype ι] (α₁ α₂ : ι → ℕ) :
    ∫ g : ι → ℝ,
        (∏ r : ι, Polynomial.aeval (g r) (Polynomial.hermite (α₁ r))) *
        (∏ r : ι, Polynomial.aeval (g r) (Polynomial.hermite (α₂ r)))
        ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      if α₁ = α₂ then ∏ r : ι, ((α₁ r).factorial : ℝ) else 0 := by
  have hmul :
      (fun g : ι → ℝ ↦
        (∏ r : ι, Polynomial.aeval (g r) (Polynomial.hermite (α₁ r))) *
        (∏ r : ι, Polynomial.aeval (g r) (Polynomial.hermite (α₂ r)))) =
      fun g : ι → ℝ ↦
        ∏ r : ι,
          (Polynomial.aeval (g r) (Polynomial.hermite (α₁ r)) *
            Polynomial.aeval (g r) (Polynomial.hermite (α₂ r))) := by
    ext g
    exact (Finset.prod_mul_distrib).symm
  rw [hmul, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun r x ↦ Polynomial.aeval x (Polynomial.hermite (α₁ r)) *
      Polynomial.aeval x (Polynomial.hermite (α₂ r)))]
  split_ifs with h
  · subst h
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simpa using TauCeti.integral_hermite_mul_hermite_gaussianReal (α₁ r) (α₁ r)
  · have hne : ∃ r : ι, α₁ r ≠ α₂ r := Function.ne_iff.mp h
    obtain ⟨r₀, hr₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rw [TauCeti.integral_hermite_mul_hermite_gaussianReal, ite_eq_right hr₀]

end HermiteOrthogonality

/-! ### Section 3: Frenkel's Permanent Lower Bound and Quadratic Gaussian Product Inequality -/

section FrenkelInequality

private lemma card_filter_comp_symm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k₁ k₂ : ι → ι) :
    (Finset.univ.filter fun σ : Equiv.Perm ι ↦ k₁ ∘ σ.symm = k₂).card =
      if (fun r : ι ↦ (Finset.univ.filter fun i : ι ↦ k₁ i = r).card) =
          (fun r : ι ↦ (Finset.univ.filter fun i : ι ↦ k₂ i = r).card) then
        ∏ r : ι, ((Finset.univ.filter fun i : ι ↦ k₁ i = r).card).factorial
      else 0 := by
  let α₁ : ι → ℕ := fun r ↦ (Finset.univ.filter fun i : ι ↦ k₁ i = r).card
  let α₂ : ι → ℕ := fun r ↦ (Finset.univ.filter fun i : ι ↦ k₂ i = r).card
  change (Finset.univ.filter fun σ : Equiv.Perm ι ↦ k₁ ∘ σ.symm = k₂).card =
    if α₁ = α₂ then ∏ r : ι, (α₁ r).factorial else 0
  split_ifs with hα
  · have hsub :
        (Finset.univ.filter fun σ : Equiv.Perm ι ↦ k₁ ∘ σ.symm = k₂).card =
          Fintype.card {σ : Equiv.Perm ι // k₁ ∘ σ.symm = k₂} :=
      (Fintype.card_subtype _).symm
    rw [hsub]
    let Φ :
        {σ : Equiv.Perm ι // k₁ ∘ σ.symm = k₂} ≃
          ((r : ι) → {i : ι // k₁ i = r} ≃ {j : ι // k₂ j = r}) :=
      { toFun p r :=
          { toFun i := ⟨p.val i.val, by
              have h' : k₁ i.val = k₂ (p.val i.val) := by
                simpa [Function.comp] using congr_fun p.property (p.val i.val)
              exact h'.symm.trans i.property⟩
            invFun j := ⟨p.val.symm j.val, by
              have h := congr_fun p.property j.val
              simpa [Function.comp] using h.trans j.property⟩
            left_inv i := Subtype.ext (p.val.symm_apply_apply i.val)
            right_inv j := Subtype.ext (p.val.apply_symm_apply j.val) }
        invFun e :=
          ⟨{ toFun i := (e (k₁ i) ⟨i, rfl⟩).val
             invFun j := ((e (k₂ j)).symm ⟨j, rfl⟩).val
             left_inv i := by
               dsimp only
               have hsymm : ∀ (r₁ r₂ : ι), r₁ = r₂ → ∀ (j : ι)
                   (hj₁ : k₂ j = r₁) (hj₂ : k₂ j = r₂),
                   ((e r₁).symm ⟨j, hj₁⟩).val = ((e r₂).symm ⟨j, hj₂⟩).val := by
                 rintro r _ rfl j hj₁ _
                 rfl
               have hy := (e (k₁ i) ⟨i, rfl⟩).property
               rw [hsymm (k₂ (e (k₁ i) ⟨i, rfl⟩).val) (k₁ i) hy _ rfl hy]
               exact congr_arg Subtype.val ((e (k₁ i)).symm_apply_apply ⟨i, rfl⟩)
             right_inv j := by
               dsimp only
               have hfwd : ∀ (r₁ r₂ : ι), r₁ = r₂ → ∀ (i : ι)
                   (hi₁ : k₁ i = r₁) (hi₂ : k₁ i = r₂),
                   (e r₁ ⟨i, hi₁⟩).val = (e r₂ ⟨i, hi₂⟩).val := by
                 rintro r _ rfl i hi₁ _
                 rfl
               have hx := ((e (k₂ j)).symm ⟨j, rfl⟩).property
               rw [hfwd (k₁ ((e (k₂ j)).symm ⟨j, rfl⟩).val) (k₂ j) hx _ rfl hx]
               exact congr_arg Subtype.val ((e (k₂ j)).apply_symm_apply ⟨j, rfl⟩) },
           by
             ext j
             exact ((e (k₂ j)).symm ⟨j, rfl⟩).property⟩
        left_inv p := Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv e := by
          funext r
          ext ⟨i, hi⟩
          cases hi
          rfl }
    rw [Fintype.card_congr Φ, Fintype.card_pi]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hcard_eq : Fintype.card {i : ι // k₁ i = r} = Fintype.card {j : ι // k₂ j = r} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congr_fun hα r
    obtain ⟨e₀⟩ := Fintype.card_eq.mp hcard_eq
    let Ψ : ({i : ι // k₁ i = r} ≃ {j : ι // k₂ j = r}) ≃ Equiv.Perm {i : ι // k₁ i = r} :=
      { toFun e := e.trans e₀.symm
        invFun τ := τ.trans e₀
        left_inv e := by ext x; simp
        right_inv τ := by ext x; simp }
    rw [Fintype.card_congr Ψ, Fintype.card_perm, Fintype.card_subtype]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply hα
    funext r
    have hcard_eq : Fintype.card {i : ι // k₁ i = r} = Fintype.card {j : ι // k₂ j = r} := by
      refine Fintype.card_congr
        { toFun i := ⟨σ i.val, by
            have h' : k₁ i.val = k₂ (σ i.val) := by
              simpa [Function.comp] using congr_fun hσ (σ i.val)
            exact h'.symm.trans i.property⟩
          invFun j := ⟨σ.symm j.val, by
            have h := congr_fun hσ j.val
            simpa [Function.comp] using h.trans j.property⟩
          left_inv i := Subtype.ext (σ.symm_apply_apply i.val)
          right_inv j := Subtype.ext (σ.apply_symm_apply j.val) }
    simpa [α₁, α₂, Fintype.card_subtype] using hcard_eq

private lemma integrable_prod_aeval_mul_prod_aeval_pi_gaussianReal
    {ι : Type*} [Fintype ι] (p₁ p₂ : ι → Polynomial ℤ) :
    Integrable (fun g : ι → ℝ ↦
      (∏ r : ι, Polynomial.aeval (g r) (p₁ r)) *
      (∏ r : ι, Polynomial.aeval (g r) (p₂ r)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hrew :
      (fun g : ι → ℝ ↦
        (∏ r : ι, Polynomial.aeval (g r) (p₁ r)) *
        (∏ r : ι, Polynomial.aeval (g r) (p₂ r))) =
      fun g : ι → ℝ ↦ ∏ r : ι, Polynomial.aeval (g r) (p₁ r * p₂ r) := by
    ext g
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ by simp only [map_mul]
  rw [hrew]
  exact Integrable.fintype_prod fun r ↦ integrable_aeval_gaussianReal _

private lemma integrable_bilin_sum {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
    (c : κ → ℝ) (F₁ F₂ : κ → Ω → ℝ)
    (hF : ∀ k₁ k₂ : κ, Integrable (fun ω ↦ F₁ k₁ ω * F₂ k₂ ω) μ) :
    Integrable (fun ω ↦ (∑ k : κ, c k * F₁ k ω) * (∑ k : κ, c k * F₂ k ω)) μ := by
  have hrew :
      (fun ω ↦ (∑ k : κ, c k * F₁ k ω) * (∑ k : κ, c k * F₂ k ω)) =
      fun ω ↦ ∑ k₁ : κ, ∑ k₂ : κ, (c k₁ * c k₂) * (F₁ k₁ ω * F₂ k₂ ω) := by
    ext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
  rw [hrew]
  exact integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ (hF k₁ k₂).const_mul _

private lemma integral_bilin_sum {κ Ω : Type*} [Fintype κ] [MeasurableSpace Ω] {μ : Measure Ω}
    (c : κ → ℝ) (F₁ F₂ : κ → Ω → ℝ)
    (hF : ∀ k₁ k₂ : κ, Integrable (fun ω ↦ F₁ k₁ ω * F₂ k₂ ω) μ) :
    ∫ ω, (∑ k : κ, c k * F₁ k ω) * (∑ k : κ, c k * F₂ k ω) ∂μ =
      ∑ k₁ : κ, ∑ k₂ : κ, (c k₁ * c k₂) * ∫ ω, F₁ k₁ ω * F₂ k₂ ω ∂μ := by
  have hrew :
      (fun ω ↦ (∑ k : κ, c k * F₁ k ω) * (∑ k : κ, c k * F₂ k ω)) =
      fun ω ↦ ∑ k₁ : κ, ∑ k₂ : κ, (c k₁ * c k₂) * (F₁ k₁ ω * F₂ k₂ ω) := by
    ext ω
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
    (hF k₁ k₂).const_mul _]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [integral_finsetSum _ fun k₂ _ ↦ (hF k₁ k₂).const_mul _]
  refine Finset.sum_congr rfl fun k₂ _ ↦ integral_const_mul _ _

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **Frenkel's permanent lower bound**: for any real positive semidefinite matrix
`S : Matrix ι ι ℝ`, the permanent `S.permanent` is bounded above by the expectation of the
product of squared coordinates under the centered Gaussian law `multivariateGaussian 0 S`. -/
theorem integral_prod_sq_ge_permanent_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    S.permanent ≤
      ∫ x : EuclideanSpace ℝ ι, (∏ i : ι, (x i) ^ 2) ∂multivariateGaussian 0 S := by
  -- Step 1: Identify `multivariateGaussian 0 S` with the pushforward of `γ` along `C = √S`.
  let γ : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let C : Matrix ι ι ℝ := CFC.sqrt S
  have hC : C * Cᵀ = S := hS.sqrt_mul_transpose_sqrt
  let T : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) C (WithLp.toLp 2 g)
  have hT_meas : Measurable T :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.comp
      (PiLp.continuous_toLp 2 fun _ ↦ ℝ)).measurable
  have hmap : multivariateGaussian 0 S = γ.map T := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      ← map_pi_eq_stdGaussian, Measure.map_map (Matrix.toEuclideanCLM (𝕜 := ℝ) C).measurable
        (PiLp.continuous_toLp 2 fun _ ↦ ℝ).measurable]
    rfl
  let f : (ι → ℝ) → ℝ := fun g ↦ ∏ i : ι, ∑ r : ι, C i r * g r
  have hint_eq :
      ∫ x : EuclideanSpace ℝ ι, (∏ i : ι, (x i) ^ 2) ∂multivariateGaussian 0 S =
        ∫ g : ι → ℝ, (f g) ^ 2 ∂γ := by
    have hm_prod : Measurable (fun x : EuclideanSpace ℝ ι ↦ ∏ i : ι, (x i) ^ 2) := by fun_prop
    rw [hmap, integral_map hT_meas.aemeasurable hm_prod.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have hT_apply : ∀ i : ι, T g i = ∑ r : ι, C i r * g r := fun i ↦ by
      simpa [T] using Matrix.toEuclideanCLM_apply_apply C (WithLp.toLp 2 g) i
    simp_rw [hT_apply, f, Finset.prod_pow]
  -- Step 2: Expand `f(g)` in monomials and define its top-chaos Hermite projection `P(g)`.
  let c : (ι → ι) → ℝ := fun k ↦ ∏ i : ι, C i (k i)
  let α : (ι → ι) → ι → ℕ := fun k r ↦ (Finset.univ.filter fun i : ι ↦ k i = r).card
  have hα_sum : ∀ k : ι → ι, ∑ r : ι, α k r = Fintype.card ι := fun k ↦ by
    simpa [α] using (Finset.card_eq_sum_card_fiberwise (f := k) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  let monProd : (ι → ι) → (ι → ℝ) → ℝ := fun k g ↦ ∏ r : ι, (g r) ^ (α k r)
  let hermProd : (ι → ι) → (ι → ℝ) → ℝ :=
    fun k g ↦ ∏ r : ι, Polynomial.aeval (g r) (Polynomial.hermite (α k r))
  have hf_expand : ∀ g : ι → ℝ, f g = ∑ k : ι → ι, c k * monProd k g := by
    intro g
    calc
      f g = ∑ k : ι → ι, ∏ i : ι, (C i (k i) * g (k i)) := Fintype.prod_sum _
      _ = ∑ k : ι → ι, c k * ∏ i : ι, g (k i) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.prod_mul_distrib
      _ = ∑ k : ι → ι, c k * monProd k g := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [← Finset.prod_fiberwise_of_maps_to (g := k) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hconst :
            ∏ i ∈ Finset.univ.filter (fun i : ι ↦ k i = r), g (k i) =
              ∏ _i ∈ Finset.univ.filter (fun i : ι ↦ k i = r), g r :=
          Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
        rw [hconst, Finset.prod_const]
  let P : (ι → ℝ) → ℝ := fun g ↦ ∑ k : ι → ι, c k * hermProd k g
  -- Step 3: Compute `∫ P * f dγ = ∫ P ^ 2 dγ` via Hermite–monomial orthogonality.
  have hint_prod_mon : ∀ k₁ k₂ : ι → ι,
      Integrable (fun g : ι → ℝ ↦ monProd k₁ g * monProd k₂ g) γ := fun k₁ k₂ ↦ by
    simpa only [monProd, map_pow, Polynomial.aeval_X] using
      integrable_prod_aeval_mul_prod_aeval_pi_gaussianReal
        (fun r ↦ Polynomial.X ^ (α k₁ r)) (fun r ↦ Polynomial.X ^ (α k₂ r))
  have hint_prod_hm : ∀ k₁ k₂ : ι → ι,
      Integrable (fun g : ι → ℝ ↦ hermProd k₁ g * monProd k₂ g) γ := fun k₁ k₂ ↦ by
    simpa only [hermProd, monProd, map_pow, Polynomial.aeval_X] using
      integrable_prod_aeval_mul_prod_aeval_pi_gaussianReal
        (fun r ↦ Polynomial.hermite (α k₁ r)) (fun r ↦ Polynomial.X ^ (α k₂ r))
  have hint_prod_hh : ∀ k₁ k₂ : ι → ι,
      Integrable (fun g : ι → ℝ ↦ hermProd k₁ g * hermProd k₂ g) γ := fun k₁ k₂ ↦
    integrable_prod_aeval_mul_prod_aeval_pi_gaussianReal
      (fun r ↦ Polynomial.hermite (α k₁ r)) (fun r ↦ Polynomial.hermite (α k₂ r))
  have hint_f2 : Integrable (fun g : ι → ℝ ↦ (f g) ^ 2) γ := by
    have hrew : (fun g : ι → ℝ ↦ (f g) ^ 2) =
        fun g : ι → ℝ ↦ (∑ k : ι → ι, c k * monProd k g) * (∑ k : ι → ι, c k * monProd k g) := by
      ext g; rw [sq, hf_expand g]
    rw [hrew]
    exact integrable_bilin_sum c monProd monProd hint_prod_mon
  have hint_Pf : Integrable (fun g : ι → ℝ ↦ P g * f g) γ := by
    have hrew : (fun g : ι → ℝ ↦ P g * f g) =
        fun g : ι → ℝ ↦ (∑ k : ι → ι, c k * hermProd k g) * (∑ k : ι → ι, c k * monProd k g) := by
      ext g; rw [hf_expand g]
    rw [hrew]
    exact integrable_bilin_sum c hermProd monProd hint_prod_hm
  have hint_P2 : Integrable (fun g : ι → ℝ ↦ (P g) ^ 2) γ := by
    have hrew : (fun g : ι → ℝ ↦ (P g) ^ 2) =
        fun g : ι → ℝ ↦ (∑ k : ι → ι, c k * hermProd k g) * (∑ k : ι → ι, c k * hermProd k g) := by
      ext g; rw [sq]
    rw [hrew]
    exact integrable_bilin_sum c hermProd hermProd hint_prod_hh
  have hPf_val :
      ∫ g : ι → ℝ, P g * f g ∂γ =
        ∑ k₁ : ι → ι, ∑ k₂ : ι → ι,
          (c k₁ * c k₂) * (if α k₁ = α k₂ then ∏ r : ι, ((α k₁ r).factorial : ℝ) else 0) := by
    have hrew : (fun g : ι → ℝ ↦ P g * f g) =
        fun g : ι → ℝ ↦ (∑ k : ι → ι, c k * hermProd k g) * (∑ k : ι → ι, c k * monProd k g) := by
      ext g; rw [hf_expand g]
    rw [hrew, integral_bilin_sum c hermProd monProd hint_prod_hm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [integral_prod_hermite_mul_prod_pow_pi_gaussianReal ((hα_sum k₁).trans (hα_sum k₂).symm)]
  have hP2_val :
      ∫ g : ι → ℝ, (P g) ^ 2 ∂γ =
        ∑ k₁ : ι → ι, ∑ k₂ : ι → ι,
          (c k₁ * c k₂) * (if α k₁ = α k₂ then ∏ r : ι, ((α k₁ r).factorial : ℝ) else 0) := by
    have hrew : (fun g : ι → ℝ ↦ (P g) ^ 2) =
        fun g : ι → ℝ ↦ (∑ k : ι → ι, c k * hermProd k g) * (∑ k : ι → ι, c k * hermProd k g) := by
      ext g; rw [sq]
    rw [hrew, integral_bilin_sum c hermProd hermProd hint_prod_hh]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [integral_prod_hermite_mul_prod_hermite_pi_gaussianReal]
  -- Step 4: Deduce `∫ P ^ 2 dγ ≤ ∫ f ^ 2 dγ` by `L²` orthogonality.
  have hpyth : ∫ g : ι → ℝ, (P g) ^ 2 ∂γ ≤ ∫ g : ι → ℝ, (f g) ^ 2 ∂γ := by
    have hnonneg : 0 ≤ ∫ g : ι → ℝ, (f g - P g) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    have hint_sub : Integrable (fun g : ι → ℝ ↦ (f g) ^ 2 - 2 * (P g * f g)) γ :=
      hint_f2.sub (hint_Pf.const_mul 2)
    have hsub :
        ∫ g : ι → ℝ, (f g - P g) ^ 2 ∂γ =
          (∫ g : ι → ℝ, (f g) ^ 2 ∂γ) - 2 * (∫ g : ι → ℝ, P g * f g ∂γ) +
            ∫ g : ι → ℝ, (P g) ^ 2 ∂γ := by
      have hpoint :
          (fun g : ι → ℝ ↦ (f g - P g) ^ 2) =
          fun g : ι → ℝ ↦ ((f g) ^ 2 - 2 * (P g * f g)) + (P g) ^ 2 := by
        ext g
        ring
      rw [hpoint, integral_add hint_sub hint_P2,
        integral_sub hint_f2 (hint_Pf.const_mul 2), integral_const_mul]
    linarith
  -- Step 5: Identify `S.permanent` with `∫ P ^ 2 dγ` by fiberwise counting of permutations.
  have hperm_eq :
      S.permanent =
        ∑ k₁ : ι → ι, ∑ k₂ : ι → ι,
          (c k₁ * c k₂) * (if α k₁ = α k₂ then ∏ r : ι, ((α k₁ r).factorial : ℝ) else 0) := by
    calc
      S.permanent = (C * Cᵀ).permanent := by rw [hC]
      _ = ∑ σ : Equiv.Perm ι, ∏ i : ι, ∑ r : ι, C (σ i) r * C i r := by
        change ∑ σ : Equiv.Perm ι, ∏ i : ι, (C * Cᵀ) (σ i) i = _
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ σ : Equiv.Perm ι, ∑ k : ι → ι, ∏ i : ι, (C (σ i) (k i) * C i (k i)) :=
        Finset.sum_congr rfl fun σ _ ↦ Fintype.prod_sum _
      _ = ∑ k₁ : ι → ι, ∑ σ : Equiv.Perm ι, c k₁ * c (k₁ ∘ σ.symm) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.prod_mul_distrib, mul_comm]
        congr 1
        refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
        simp [Function.comp]
      _ = ∑ k₁ : ι → ι, ∑ k₂ : ι → ι,
            (c k₁ * c k₂) *
              ((Finset.univ.filter fun σ : Equiv.Perm ι ↦ k₁ ∘ σ.symm = k₂).card : ℝ) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm ι ↦ k₁ ∘ σ.symm)
          (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        have hconst :
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ k₁ ∘ σ.symm = k₂),
                c k₁ * c (k₁ ∘ σ.symm) =
              ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ k₁ ∘ σ.symm = k₂),
                c k₁ * c k₂ :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ k₁ : ι → ι, ∑ k₂ : ι → ι,
            (c k₁ * c k₂) * (if α k₁ = α k₂ then ∏ r : ι, ((α k₁ r).factorial : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
        congr 1
        rw [card_filter_comp_symm_eq k₁ k₂]
        split_ifs <;> simp [α]
  rw [hint_eq, hperm_eq, ← hP2_val]
  exact hpyth

/-- **Frenkel's quadratic Gaussian product inequality** for centered multivariate Gaussian
measures: for any real positive semidefinite covariance matrix `S : Matrix ι ι ℝ`,
`∏ i, E[X_i²] ≤ E[∏ i, X_i²]`. -/
theorem integral_prod_sq_ge_prod_integral_sq_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (∏ i : ι, ∫ x : EuclideanSpace ℝ ι, (x i) ^ 2 ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ ι, (∏ i : ι, (x i) ^ 2) ∂multivariateGaussian 0 S := by
  have hdiag : ∀ i : ι,
      ∫ x : EuclideanSpace ℝ ι, (x i) ^ 2 ∂multivariateGaussian 0 S = S i i := by
    intro i
    have hvar := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i
    have hmean := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) S i
    rw [variance_eq_integral (by fun_prop)] at hvar
    simpa [hmean] using hvar
  simp_rw [hdiag]
  exact (PaperLib.Matrix.PosSemidef.permanent_ge_prod_diag hS).trans
    (integral_prod_sq_ge_permanent_multivariateGaussian hS)

/-- **Frenkel's quadratic Gaussian product inequality** for centered Gaussian random vectors:
for any `X : Ω → EuclideanSpace ℝ ι` with `HasGaussianLaw X P` and `∫ ω, X ω ∂P = 0`,
`∏ i, ∫ ω, (X ω i) ^ 2 ∂P ≤ ∫ ω, ∏ i, (X ω i) ^ 2 ∂P`. -/
theorem HasGaussianLaw.integral_prod_sq_ge_prod_integral_sq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) :
    (∏ i : ι, ∫ ω, (X ω i) ^ 2 ∂P) ≤ ∫ ω, (∏ i : ι, (X ω i) ^ 2) ∂P := by
  classical
  have : IsGaussian (P.map X) := hX.isGaussian_map
  let S : Matrix ι ι ℝ := TauCeti.covMatrix (P.map X)
  have hS : S.PosSemidef :=
    TauCeti.posSemidef_covMatrix (P.map X) (IsGaussian.hasGaussianLaw_id (μ := P.map X)).memLp_two
  have hmap : P.map X = multivariateGaussian 0 S :=
    HasGaussianLaw.map_eq_multivariateGaussian_zero hX hmean
  have hm_coord : ∀ i : ι, Measurable (fun x : EuclideanSpace ℝ ι ↦ (x i) ^ 2) :=
    fun _ ↦ by fun_prop
  have hm_prod : Measurable (fun x : EuclideanSpace ℝ ι ↦ ∏ i : ι, (x i) ^ 2) := by fun_prop
  have hcoord : ∀ i : ι,
      ∫ ω, (X ω i) ^ 2 ∂P = ∫ x : EuclideanSpace ℝ ι, (x i) ^ 2 ∂(P.map X) := fun i ↦
    (integral_map hX.aemeasurable (hm_coord i).aestronglyMeasurable).symm
  have hprod :
      ∫ ω, (∏ i : ι, (X ω i) ^ 2) ∂P =
        ∫ x : EuclideanSpace ℝ ι, (∏ i : ι, (x i) ^ 2) ∂(P.map X) :=
    (integral_map hX.aemeasurable hm_prod.aestronglyMeasurable).symm
  simp_rw [hcoord, hprod, hmap]
  exact integral_prod_sq_ge_prod_integral_sq_multivariateGaussian hS

end FrenkelInequality

/-! ### Section 4: Concrete Strictness and Mean-Shift Sharpness Witnesses -/

section Witnesses

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) := by
  simpa only [map_pow, Polynomial.aeval_X] using integrable_aeval_gaussianReal (Polynomial.X ^ k)

private lemma integral_pow_one_gaussianReal :
    ∫ z : ℝ, z ∂gaussianReal 0 1 = 0 := by
  simp

private lemma integral_pow_two_gaussianReal :
    ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h02 := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 2
  have h2 : ∀ z : ℝ, Polynomial.aeval z (Polynomial.hermite 2) = z ^ 2 - 1 := by
    intro z
    simp [Polynomial.hermite_succ]
    ring
  have hsub : ∫ z : ℝ, (z ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
    simp only [Polynomial.hermite_zero, map_one, one_mul, h2] at h02
    simpa using h02
  have h1 : ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  rw [integral_sub (integrable_pow_gaussianReal 2) (integrable_const (1 : ℝ)), h1] at hsub
  linarith

private lemma integral_pow_four_gaussianReal :
    ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h04 := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 4
  have h4 : ∀ z : ℝ, Polynomial.aeval z (Polynomial.hermite 4) = z ^ 4 - 6 * z ^ 2 + 3 := by
    intro z
    simp [Polynomial.hermite_succ]
    ring
  have hsum : ∫ z : ℝ, ((z ^ 4 - 6 * z ^ 2) + 3) ∂gaussianReal 0 1 = 0 := by
    simp only [Polynomial.hermite_zero, map_one, one_mul, h4] at h04
    simpa using h04
  have hint4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := integrable_pow_gaussianReal 4
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := integrable_pow_gaussianReal 2
  have hint_sub : Integrable (fun z : ℝ ↦ z ^ 4 - 6 * z ^ 2) (gaussianReal 0 1) :=
    hint4.sub (hint2.const_mul 6)
  have h1 : ∫ _z : ℝ, (3 : ℝ) ∂gaussianReal 0 1 = 3 := by simp
  rw [integral_add hint_sub (integrable_const (3 : ℝ)),
    integral_sub hint4 (hint2.const_mul 6), integral_const_mul,
    integral_pow_two_gaussianReal, h1] at hsum
  linarith

private lemma integral_affine_sq_gaussianReal (a b : ℝ) :
    ∫ z : ℝ, (a + b * z) ^ 2 ∂gaussianReal 0 1 = a ^ 2 + b ^ 2 := by
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := integrable_pow_gaussianReal 2
  have hint1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) := by
    simpa only [pow_one] using integrable_pow_gaussianReal 1
  have hrew : (fun z : ℝ ↦ (a + b * z) ^ 2) =
      fun z : ℝ ↦ (a ^ 2 + (2 * a * b) * z) + b ^ 2 * z ^ 2 := by
    ext z
    ring
  have hint_lin : Integrable (fun z : ℝ ↦ a ^ 2 + (2 * a * b) * z) (gaussianReal 0 1) :=
    (integrable_const (a ^ 2)).add (hint1.const_mul _)
  rw [hrew, integral_add hint_lin (hint2.const_mul _),
    integral_add (integrable_const (a ^ 2)) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, integral_pow_one_gaussianReal,
    integral_pow_two_gaussianReal]
  simp

private lemma posSemidef_rankOne_fin2 (c d : ℝ) :
    (Matrix.of ![![c * c, c * d], ![d * c, d * d]]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  · have hq :
        star x ⬝ᵥ (Matrix.of ![![c * c, c * d], ![d * c, d * d]] *ᵥ x) =
          (c * x 0 + d * x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq]
    exact sq_nonneg _

private lemma map_affine_fin2_gaussianReal (a b c d : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ WithLp.toLp 2 ![a + c * z, b + d * z]) =
      multivariateGaussian (WithLp.toLp 2 ![a, b])
        (Matrix.of ![![c * c, c * d], ![d * c, d * d]]) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c * c, c * d], ![d * c, d * d]]
  have hS : S.PosSemidef := posSemidef_rankOne_fin2 c d
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![a + c * z, b + d * z]
  have hφ : Measurable φ :=
    ((PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable
  have : IsProbabilityMeasure ((gaussianReal 0 1).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hm_char : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)) := by fun_prop
  rw [charFun_multivariateGaussian hS, charFun_apply,
    integral_map hφ.aemeasurable hm_char.aestronglyMeasurable]
  have hinner : ∀ z : ℝ,
      ⟪φ z, t⟫ = (t 0 * a + t 1 * b) + (t 0 * c + t 1 * d) * z := fun z ↦ by
    simp only [φ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hexp :
      (fun z : ℝ ↦ Complex.exp ((⟪φ z, t⟫ : ℝ) * Complex.I)) =
      fun z : ℝ ↦ Complex.exp (((t 0 * a + t 1 * b : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t 0 * c + t 1 * d : ℝ) : ℂ) * (z : ℂ) * Complex.I) := by
    ext z
    rw [hinner z, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, integral_const_mul, ← MeasureTheory.charFun_apply_real (t 0 * c + t 1 * d),
    charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hmu : ⟪t, WithLp.toLp 2 ![a, b]⟫ = t 0 * a + t 1 * b := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hquad : t ⬝ᵥ S *ᵥ t = (t 0 * c + t 1 * d) ^ 2 := by
    simp only [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hmu, hquad]
  push_cast
  ring

/-- Non-vacuity and simultaneous strictness witness: for the rank-1 all-ones `2 × 2` positive
semidefinite matrix `S`, we have `∏ i, S i i = 1 < 2 = S.permanent < 3 = E[X₀² X₁²]` under
`multivariateGaussian 0 S`. -/
theorem exists_posSemidef_fin2_permanent_lt_integral_prod_sq :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ,
      S.PosSemidef ∧
      ∏ i : Fin 2, S i i = 1 ∧
      S.permanent = 2 ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), (∏ i : Fin 2, (x i) ^ 2) ∂multivariateGaussian 0 S) = 3 ∧
      ∏ i : Fin 2, S i i < S.permanent ∧
      S.permanent <
        ∫ x : EuclideanSpace ℝ (Fin 2), (∏ i : Fin 2, (x i) ^ 2) ∂multivariateGaussian 0 S := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hS : S.PosSemidef := by
    simpa only [S, mul_one] using posSemidef_rankOne_fin2 1 1
  have hmap :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S =
        (gaussianReal 0 1).map (fun z : ℝ ↦ WithLp.toLp 2 ![z, z]) := by
    have h := map_affine_fin2_gaussianReal 0 0 1 1
    have hzero : WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext i
      fin_cases i <;> simp
    have hS_eq : Matrix.of ![![(1 : ℝ) * 1, 1 * 1], ![1 * 1, 1 * 1]] = S := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S]
    have hφ_eq : (fun z : ℝ ↦ WithLp.toLp 2 ![(0 : ℝ) + 1 * z, 0 + 1 * z]) =
        fun z : ℝ ↦ WithLp.toLp 2 ![z, z] := by
      ext z i
      fin_cases i <;> simp
    rw [hzero, hS_eq, hφ_eq] at h
    exact h.symm
  have hmeas : Measurable (fun z : ℝ ↦ WithLp.toLp 2 ![z, z]) :=
    ((PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable
  have hint :
      ∫ x : EuclideanSpace ℝ (Fin 2), (∏ i : Fin 2, (x i) ^ 2) ∂multivariateGaussian 0 S = 3 := by
    have hm_prod : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, (x i) ^ 2) := by
      fun_prop
    rw [hmap, integral_map hmeas.aemeasurable hm_prod.aestronglyMeasurable]
    have hrew : (fun z : ℝ ↦ ∏ i : Fin 2, ((WithLp.toLp 2 ![z, z]) i) ^ 2) =
        fun z : ℝ ↦ z ^ 4 := by
      ext z
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hrew, integral_pow_four_gaussianReal]
  have hperm : S.permanent = 2 := by
    rw [PaperLib.Matrix.permanent_fin_two]
    simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdiag : ∏ i : Fin 2, S i i = 1 := by
    simp [S, Fin.prod_univ_two]
  exact ⟨S, hS, hdiag, hperm, hint, by linarith, by linarith⟩

/-- Sharpness of the zero-mean hypothesis in Frenkel's inequality: the non-centered bivariate
Gaussian vector `X z = (1 + z, 1 - z)` under `gaussianReal 0 1` satisfies
`E[(X 0)² (X 1)²] = 2 < 4 = E[(X 0)²] * E[(X 1)²]`. -/
theorem exists_hasGaussianLaw_noncentered_integral_prod_sq_lt_prod :
    ∃ (X : ℝ → EuclideanSpace ℝ (Fin 2)),
      HasGaussianLaw X (gaussianReal 0 1) ∧
      (∫ z, X z ∂gaussianReal 0 1) ≠ 0 ∧
      (∫ z, (∏ i : Fin 2, (X z i) ^ 2) ∂gaussianReal 0 1) = 2 ∧
      (∏ i : Fin 2, ∫ z, (X z i) ^ 2 ∂gaussianReal 0 1) = 4 ∧
      (∫ z, (∏ i : Fin 2, (X z i) ^ 2) ∂gaussianReal 0 1) <
        ∏ i : Fin 2, ∫ z, (X z i) ^ 2 ∂gaussianReal 0 1 := by
  let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![1 + z, 1 - z]
  have hX_meas : Measurable X :=
    ((PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable
  have hmap :
      (gaussianReal 0 1).map X =
        multivariateGaussian (WithLp.toLp 2 ![(1 : ℝ), 1])
          (Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]) := by
    have h := map_affine_fin2_gaussianReal 1 1 1 (-1)
    have hX_eq : (fun z : ℝ ↦ WithLp.toLp 2 ![(1 : ℝ) + 1 * z, 1 + (-1) * z]) = X := by
      ext z i
      fin_cases i <;> simp [X, sub_eq_add_neg]
    have hS_eq :
        Matrix.of ![![(1 : ℝ) * 1, 1 * (-1)], ![(-1) * 1, (-1) * (-1)]] =
          Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    simpa only [hX_eq, hS_eq] using h
  have hGauss : HasGaussianLaw X (gaussianReal 0 1) := by
    have : IsGaussian ((gaussianReal 0 1).map X) := by
      rw [hmap]
      infer_instance
    exact IsGaussian.hasGaussianLaw hX_meas.aemeasurable
  have hmean_ne : (∫ z, X z ∂gaussianReal 0 1) ≠ 0 := by
    intro h0
    have hmean_eq : ∫ z, X z ∂gaussianReal 0 1 = WithLp.toLp 2 ![(1 : ℝ), 1] := by
      have hm := integral_map (μ := gaussianReal 0 1) hX_meas.aemeasurable
        measurable_id.aestronglyMeasurable
      simp only [id_eq] at hm
      rw [hmap, integral_id_multivariateGaussian] at hm
      exact hm.symm
    rw [hmean_eq] at h0
    have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num at h00
  have hint4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := integrable_pow_gaussianReal 4
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := integrable_pow_gaussianReal 2
  have hjoint : ∫ z, (∏ i : Fin 2, (X z i) ^ 2) ∂gaussianReal 0 1 = 2 := by
    have hrew : (fun z : ℝ ↦ ∏ i : Fin 2, (X z i) ^ 2) =
        fun z : ℝ ↦ (1 - 2 * z ^ 2) + z ^ 4 := by
      ext z
      simp only [X, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hint_sub : Integrable (fun z : ℝ ↦ 1 - 2 * z ^ 2) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).sub (hint2.const_mul 2)
    rw [hrew, integral_add hint_sub hint4,
      integral_sub (integrable_const (1 : ℝ)) (hint2.const_mul 2), integral_const_mul,
      integral_pow_two_gaussianReal, integral_pow_four_gaussianReal]
    norm_num
  have h0 : ∫ z, (X z 0) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have hrew : (fun z : ℝ ↦ (X z 0) ^ 2) = fun z : ℝ ↦ (1 + 1 * z) ^ 2 := by
      ext z
      simp [X]
    rw [hrew, integral_affine_sq_gaussianReal]
    norm_num
  have h1 : ∫ z, (X z 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have hrew : (fun z : ℝ ↦ (X z 1) ^ 2) = fun z : ℝ ↦ (1 + (-1) * z) ^ 2 := by
      ext z
      simp [X, sub_eq_add_neg]
    rw [hrew, integral_affine_sq_gaussianReal]
    norm_num
  have hprod : (∏ i : Fin 2, ∫ z, (X z i) ^ 2 ∂gaussianReal 0 1) = 4 := by
    rw [Fin.prod_univ_two, h0, h1]
    norm_num
  exact ⟨X, hGauss, hmean_ne, hjoint, hprod, by linarith⟩

end Witnesses

end PaperLib.ProbabilityTheory
