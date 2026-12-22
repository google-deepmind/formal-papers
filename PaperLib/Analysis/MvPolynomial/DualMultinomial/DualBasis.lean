module

public import PaperLib.Analysis.MvPolynomial.DualMultinomial.HilbertSpace
public import PaperLib.Analysis.Polynomial.DualBernstein.DualBasis

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multivariate Dual Multinomial Polynomials on the Standard Simplex

Constructs the biorthogonal dual multinomial basis `MvPolynomial.dualMultinomialPoly ι K l`
for degree-`K` homogeneous polynomials on the standard simplex `Δ^ι`, proves exact `L²(Δ^ι)`
biorthogonality and uniqueness, proves that each `dualMultinomialPoly ι K l` is a signed simplex
density of integral `1`, establishes the constant pointwise sum `(K + |ι| - 1)! / K!` on `Δ^ι`,
and bridges the `Fin 2` specialization to Jüttler's univariate `Polynomial.dualBernsteinPoly`.

## Main declarations

* `MvPolynomial.dualMultinomialCoeff`, `MvPolynomial.dualMultinomialPoly`,
  `MvPolynomial.isHomogeneous_dualMultinomialPoly`,
  `MvPolynomial.SimplexHomogPoly.ofDualMultinomial`.
* `MvPolynomial.inner_ofMultinomial_ofDualMultinomial`,
  `MvPolynomial.simplexIntegral_multinomialPoly_mul_dualMultinomialPoly`,
  `MvPolynomial.eq_ofDualMultinomial_of_inner_eq`.
* `MvPolynomial.simplexIntegral_dualMultinomialPoly`,
  `MvPolynomial.isSignedSimplexDensity_dualMultinomialPoly`,
  `MvPolynomial.sum_dualMultinomialPoly`, `MvPolynomial.sum_dualMultinomialPoly_eval`.
* `MvPolynomial.finTwoPair`, `MvPolynomial.eval_dualMultinomialPoly_fin_two`.

## References

* Bart Jacobs, Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*,
  arXiv:2312.12453 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped BigOperators Nat RealInnerProductSpace InnerProductSpace Matrix

namespace MvPolynomial

section DualMultinomial

section IndexOps

variable (ι : Type*) [Fintype ι]

/-- Dual-basis expansion coefficient `c_{k, l} = ((2 K + |ι| - 1)! / C_l) · (FS⁻¹)_{k, l}`
in the monomial basis. -/
def dualMultinomialCoeff (K : ℕ) (k l : PiAntidiagIdx ι K) : ℝ :=
  (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) / multinomialCoeff ι l.toFun *
    ((factSumMatrix ι K)⁻¹ k l)

theorem dualMultinomialCoeff_def (K : ℕ) (k l : PiAntidiagIdx ι K) :
    dualMultinomialCoeff ι K k l =
      (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) / multinomialCoeff ι l.toFun *
        ((factSumMatrix ι K)⁻¹ k l) := (rfl)

/-- Dual multinomial polynomial `D_l = ∑_k c_{k, l} x^k : MvPolynomial ι ℝ` for `l ∈ Mlt[K](ι)`. -/
def dualMultinomialPoly (K : ℕ) (l : PiAntidiagIdx ι K) : MvPolynomial ι ℝ :=
  ∑ k : PiAntidiagIdx ι K, C (dualMultinomialCoeff ι K k l) * monomialPoly ι k.toFun

theorem dualMultinomialPoly_def (K : ℕ) (l : PiAntidiagIdx ι K) :
    dualMultinomialPoly ι K l =
      ∑ k : PiAntidiagIdx ι K, C (dualMultinomialCoeff ι K k l) * monomialPoly ι k.toFun := (rfl)

theorem isHomogeneous_dualMultinomialPoly (K : ℕ) (l : PiAntidiagIdx ι K) :
    (dualMultinomialPoly ι K l).IsHomogeneous K := by
  rw [dualMultinomialPoly_def]
  refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
  have hk_hom : (monomialPoly ι k.toFun).IsHomogeneous K := by
    simpa [k.sum_eq] using isHomogeneous_monomialPoly k.toFun
  simpa only [zero_add] using
    (isHomogeneous_C ι (dualMultinomialCoeff ι K k l)).mul hk_hom

end IndexOps


section DualMultinomialMain

variable (ι : Type*) [Fintype ι]

/-- `dualMultinomialPoly ι K l` packaged inside `SimplexHomogPoly ι K`. -/
def SimplexHomogPoly.ofDualMultinomial (K : ℕ) (l : PiAntidiagIdx ι K) : SimplexHomogPoly ι K :=
  ⟨⟨dualMultinomialPoly ι K l, isHomogeneous_dualMultinomialPoly ι K l⟩⟩

@[simp]
theorem SimplexHomogPoly.toSubmodule_ofDualMultinomial (K : ℕ) (l : PiAntidiagIdx ι K) :
    (SimplexHomogPoly.ofDualMultinomial ι K l).toSubmodule.val = dualMultinomialPoly ι K l := (rfl)

theorem SimplexHomogPoly.ofDualMultinomial_eq_sum (K : ℕ) (l : PiAntidiagIdx ι K) :
    SimplexHomogPoly.ofDualMultinomial ι K l =
      ∑ k : PiAntidiagIdx ι K,
        dualMultinomialCoeff ι K k l • SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq := by
  classical
  ext1
  apply Subtype.ext
  rw [SimplexHomogPoly.toSubmodule_ofDualMultinomial, dualMultinomialPoly_def,
    SimplexHomogPoly.toSubmodule_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [SetLike.val_smul, smul_eq_C_mul]

end DualMultinomialMain

section DualMultinomialInner

variable (ι : Type*) [Fintype ι] [Nonempty ι]

/-- **Exact biorthogonality** of multinomial and dual multinomial polynomials on `Δ^ι`:
`∫_{Δ^ι} M_k(r) D_l(r) dr = δ_{k, l}`. -/
theorem inner_ofMultinomial_ofDualMultinomial (K : ℕ) (k l : PiAntidiagIdx ι K) :
    ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq,
      SimplexHomogPoly.ofDualMultinomial ι K l⟫_ℝ = if k = l then 1 else 0 := by
  classical
  rw [SimplexHomogPoly.ofDualMultinomial_eq_sum, inner_sum]
  simp_rw [real_inner_smul_right, show ∀ a : ℝ, ∀ P : SimplexHomogPoly ι K,
      a * ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq, P⟫_ℝ =
        a * (multinomialCoeff ι k.toFun *
          ⟪SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq, P⟫_ℝ) from
    fun a P ↦ by
      congr 1
      have hM : SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq =
          multinomialCoeff ι k.toFun • SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq := by
        ext1
        apply Subtype.ext
        simp [multinomialPoly_def, smul_eq_C_mul]
      rw [hM, real_inner_smul_left]]
  simp_rw [inner_ofMonomial, dualMultinomialCoeff_def]
  have hfac : ∀ m : PiAntidiagIdx ι K,
      (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) / multinomialCoeff ι l.toFun *
          ((factSumMatrix ι K)⁻¹ m l) *
        (multinomialCoeff ι k.toFun *
          (factSumMatrix ι K k m / (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ))) =
        (multinomialCoeff ι k.toFun / multinomialCoeff ι l.toFun) *
          (factSumMatrix ι K k m * (factSumMatrix ι K)⁻¹ m l) := fun m ↦ by
    have hden : (((2 * K + Fintype.card ι - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hden, multinomialCoeff_ne_zero l.toFun]
  simp_rw [hfac, ← Finset.mul_sum]
  have hinv := congrArg (fun M : Matrix (PiAntidiagIdx ι K) (PiAntidiagIdx ι K) ℝ ↦ M k l)
    (Matrix.mul_nonsing_inv (factSumMatrix ι K) (isUnit_factSumMatrix_det ι K))
  change (∑ m : PiAntidiagIdx ι K, factSumMatrix ι K k m * (factSumMatrix ι K)⁻¹ m l) =
    if k = l then 1 else 0 at hinv
  rw [hinv]
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl, div_self (multinomialCoeff_ne_zero k.toFun), mul_one]
  · rw [ite_eq_right hkl, mul_zero]

/-- Integral form of biorthogonality between `multinomialPoly ι k.toFun` and
`dualMultinomialPoly ι K l`. -/
theorem simplexIntegral_multinomialPoly_mul_dualMultinomialPoly (K : ℕ)
    (k l : PiAntidiagIdx ι K) :
    simplexIntegral ι (fun r ↦ eval r (multinomialPoly ι k.toFun) *
      eval r (dualMultinomialPoly ι K l)) = if k = l then 1 else 0 := by
  simpa [SimplexHomogPoly.inner_def] using inner_ofMultinomial_ofDualMultinomial ι K k l

/-- Uniqueness of the dual multinomial polynomial in `SimplexHomogPoly ι K`. -/
theorem eq_ofDualMultinomial_of_inner_eq (K : ℕ) (l : PiAntidiagIdx ι K)
    {P : SimplexHomogPoly ι K}
    (h : ∀ k : PiAntidiagIdx ι K,
      ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq, P⟫_ℝ = if k = l then 1 else 0) :
    P = SimplexHomogPoly.ofDualMultinomial ι K l := by
  classical
  let D : SimplexHomogPoly ι K := P - SimplexHomogPoly.ofDualMultinomial ι K l
  have hD_mon : ∀ k : PiAntidiagIdx ι K,
      ⟪SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq, D⟫_ℝ = 0 := by
    intro k
    have hM : SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq =
        multinomialCoeff ι k.toFun • SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq := by
      ext1
      apply Subtype.ext
      simp [multinomialPoly_def, smul_eq_C_mul]
    have hDM : ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq, D⟫_ℝ = 0 := by
      dsimp only [D]
      rw [inner_sub_right, h k, inner_ofMultinomial_ofDualMultinomial, sub_self]
    rw [hM, real_inner_smul_left] at hDM
    exact (mul_eq_zero.mp hDM).resolve_left (multinomialCoeff_ne_zero k.toFun)
  have hD_span : D.toSubmodule.val =
      ∑ k : PiAntidiagIdx ι K,
        C (D.toSubmodule.val.coeff (expFinsupp k.toFun)) * monomialPoly ι k.toFun := by
    nth_rw 1 [sum_piAntidiag_monomialPoly_eq D.toSubmodule]
    symm
    refine Finset.sum_bij (fun (k : PiAntidiagIdx ι K) _ ↦ k.toFun) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_piAntidiag.mpr ⟨k.sum_eq, fun _ _ ↦ Finset.mem_univ _⟩
    · intro k₁ _ k₂ _ h12
      exact PiAntidiagIdx.ext h12
    · intro k hk
      exact ⟨⟨k, (Finset.mem_piAntidiag.mp hk).1⟩, Finset.mem_univ _, rfl⟩
    · intro k _
      rfl
  have hD_wrap : D = ∑ k : PiAntidiagIdx ι K,
      D.toSubmodule.val.coeff (expFinsupp k.toFun) •
        SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq := by
    ext1
    apply Subtype.ext
    nth_rw 1 [hD_span]
    rw [SimplexHomogPoly.toSubmodule_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [SetLike.val_smul, smul_eq_C_mul]
  have hDD : ⟪D, D⟫_ℝ = 0 := by
    nth_rw 1 [hD_wrap]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [real_inner_smul_left, hD_mon k, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hDD)

/-- Each dual multinomial polynomial `dualMultinomialPoly ι K l` is a continuous signed density
on `Δ^ι`: its simplex integral equals `1`. -/
theorem simplexIntegral_dualMultinomialPoly (K : ℕ) (l : PiAntidiagIdx ι K) :
    simplexIntegral ι (fun r ↦ eval r (dualMultinomialPoly ι K l)) = 1 := by
  classical
  have hae : (fun p : EuclideanSpace ℝ ι ↦ eval p (dualMultinomialPoly ι K l))
      =ᵐ[simplexRefMeasure ι] fun p ↦
        ∑ k : PiAntidiagIdx ι K,
          eval p (multinomialPoly ι k.toFun) *
            eval p (dualMultinomialPoly ι K l) := by
    filter_upwards [ae_openSimplex_simplexRefMeasure ι] with p ⟨_, hp1⟩
    rw [← Finset.sum_mul]
    have hsum1 : ∑ k : PiAntidiagIdx ι K, eval p (multinomialPoly ι k.toFun) = 1 := by
      have h1 := sum_multinomialPoly_eval_eq_one K hp1
      rw [← h1]
      refine Finset.sum_bij (fun (k : PiAntidiagIdx ι K) _ ↦ k.toFun) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_piAntidiag.mpr ⟨k.sum_eq, fun _ _ ↦ Finset.mem_univ _⟩
      · intro _ _ _ _ h; exact PiAntidiagIdx.ext h
      · intro k hk; exact ⟨⟨k, (Finset.mem_piAntidiag.mp hk).1⟩, Finset.mem_univ _, rfl⟩
      · intro k _; rfl
    rw [hsum1, one_mul]
  have hint : ∀ k : PiAntidiagIdx ι K,
      Integrable (fun p : EuclideanSpace ℝ ι ↦
        eval p (multinomialPoly ι k.toFun) *
          eval p (dualMultinomialPoly ι K l)) (simplexRefMeasure ι) :=
    fun k ↦ (SimplexHomogPoly.integrable_eval_simplexRefMeasure
      (multinomialPoly ι k.toFun * dualMultinomialPoly ι K l)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp)
  rw [simplexIntegral_def, integral_congr_ae hae, integral_finsetSum _ fun k _ ↦ hint k]
  have hterm : ∀ k : PiAntidiagIdx ι K,
      ∫ p : EuclideanSpace ℝ ι,
        eval p (multinomialPoly ι k.toFun) *
          eval p (dualMultinomialPoly ι K l) ∂simplexRefMeasure ι =
        if k = l then 1 else 0 := fun k ↦ by
    rw [← simplexIntegral_def (f := fun r ↦ eval r (multinomialPoly ι k.toFun) *
      eval r (dualMultinomialPoly ι K l))]
    exact simplexIntegral_multinomialPoly_mul_dualMultinomialPoly ι K k l
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
    Finset.sum_ite_eq' Finset.univ l (fun _ ↦ (1 : ℝ)), ite_eq_left (Finset.mem_univ l)]

/-- Every `dualMultinomialPoly ι K l` satisfies `IsSignedSimplexDensity ι`. -/
theorem isSignedSimplexDensity_dualMultinomialPoly (K : ℕ) (l : PiAntidiagIdx ι K) :
    IsSignedSimplexDensity ι (fun r ↦ eval r (dualMultinomialPoly ι K l)) :=
  (isSignedSimplexDensity_iff ι _).mpr
    ⟨SimplexHomogPoly.integrable_eval_simplexRefMeasure _,
      simplexIntegral_dualMultinomialPoly ι K l⟩

/-- The pointwise sum of the dual multinomial basis functions over `PiAntidiagIdx ι K` is the
constant polynomial `(K + |ι| - 1)! / K!` on `∑ i, r i = 1` (exact polynomial identity
`(((K + |ι| - 1)! / K!) : ℝ) * (∑ i, X i) ^ K`). -/
theorem sum_dualMultinomialPoly (K : ℕ) :
    ∑ l : PiAntidiagIdx ι K, dualMultinomialPoly ι K l =
      C ((((K + Fintype.card ι - 1)! : ℕ) : ℝ) / (K ! : ℝ)) * (∑ i : ι, X i) ^ K := by
  classical
  let c : ℝ := (K ! : ℝ) / (((K + Fintype.card ι - 1)! : ℕ) : ℝ)
  have hc_pos : 0 < c := by positivity
  let R : MvPolynomial ι ℝ := (∑ i : ι, X i) ^ K
  have hRhom : R.IsHomogeneous K := by
    have heq : R = ∑ k ∈ (Finset.univ : Finset ι).piAntidiag K, multinomialPoly ι k :=
      (sum_multinomialPoly_eq_sum_X_pow K).symm
    rw [heq]
    exact Submodule.sum_mem (homogeneousSubmodule ι ℝ K) fun k hk ↦
      (Finset.mem_piAntidiag.mp hk).1 ▸ isHomogeneous_multinomialPoly k
  let Rw : SimplexHomogPoly ι K := ⟨⟨R, hRhom⟩⟩
  have hRw_inner : ∀ k : PiAntidiagIdx ι K,
      ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq, Rw⟫_ℝ = c := by
    intro k
    rw [SimplexHomogPoly.inner_def, simplexIntegral_def]
    simp only [SimplexHomogPoly.toSubmodule_ofMultinomial]
    have hae : (fun p : EuclideanSpace ℝ ι ↦
        eval p (multinomialPoly ι k.toFun) * eval p Rw.toSubmodule.val)
        =ᵐ[simplexRefMeasure ι] fun p ↦ eval p (multinomialPoly ι k.toFun) := by
      filter_upwards [ae_openSimplex_simplexRefMeasure ι] with p ⟨_, hp1⟩
      have hR1 : eval p Rw.toSubmodule.val = 1 := by
        simp [Rw, R, hp1]
      rw [hR1, mul_one]
    rw [integral_congr_ae hae]
    simp_rw [eval_multinomialPoly]
    rw [integral_const_mul, ← simplexIntegral_def (f := fun r ↦ ∏ i, r i ^ k.toFun i)]
    rw [simplexIntegral_pow, k.sum_eq, multinomialCoeff_def, k.sum_eq]
    have hden1 : (((K + Fintype.card ι - 1)! : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : (∏ i, ((k.toFun i)! : ℝ)) ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hden1, hden2]
  let S : SimplexHomogPoly ι K :=
    c • ∑ l : PiAntidiagIdx ι K, SimplexHomogPoly.ofDualMultinomial ι K l
  have hS_inner : ∀ k : PiAntidiagIdx ι K,
      ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq, S⟫_ℝ = c := by
    intro k
    dsimp only [S]
    rw [real_inner_smul_right, inner_sum]
    simp_rw [inner_ofMultinomial_ofDualMultinomial]
    rw [Finset.sum_ite_eq Finset.univ k (fun _ ↦ (1 : ℝ)), ite_eq_left (Finset.mem_univ k),
      mul_one]
  have hdiff0 : Rw - S = 0 := by
    have hmono : ∀ k : PiAntidiagIdx ι K,
        ⟪SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq, Rw - S⟫_ℝ = 0 := by
      intro k
      have hM : SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq =
          multinomialCoeff ι k.toFun • SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq := by
        ext1
        apply Subtype.ext
        simp [multinomialPoly_def, smul_eq_C_mul]
      have hDM : ⟪SimplexHomogPoly.ofMultinomial ι k.toFun k.sum_eq, Rw - S⟫_ℝ = 0 := by
        rw [inner_sub_right, hRw_inner k, hS_inner k, sub_self]
      rw [hM, real_inner_smul_left] at hDM
      exact (mul_eq_zero.mp hDM).resolve_left (multinomialCoeff_ne_zero k.toFun)
    have hspan : (Rw - S).toSubmodule.val =
        ∑ k : PiAntidiagIdx ι K,
          C ((Rw - S).toSubmodule.val.coeff (expFinsupp k.toFun)) * monomialPoly ι k.toFun := by
      nth_rw 1 [sum_piAntidiag_monomialPoly_eq (Rw - S).toSubmodule]
      symm
      refine Finset.sum_bij (fun (k : PiAntidiagIdx ι K) _ ↦ k.toFun) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_piAntidiag.mpr ⟨k.sum_eq, fun _ _ ↦ Finset.mem_univ _⟩
      · intro _ _ _ _ h; exact PiAntidiagIdx.ext h
      · intro k hk; exact ⟨⟨k, (Finset.mem_piAntidiag.mp hk).1⟩, Finset.mem_univ _, rfl⟩
      · intro k _; rfl
    have hwrap : Rw - S = ∑ k : PiAntidiagIdx ι K,
        (Rw - S).toSubmodule.val.coeff (expFinsupp k.toFun) •
          SimplexHomogPoly.ofMonomial ι k.toFun k.sum_eq := by
      ext1
      apply Subtype.ext
      nth_rw 1 [hspan]
      rw [SimplexHomogPoly.toSubmodule_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [SetLike.val_smul, smul_eq_C_mul]
    have hself : ⟪Rw - S, Rw - S⟫_ℝ = 0 := by
      nth_rw 1 [hwrap]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [real_inner_smul_left, hmono k, mul_zero]
    exact inner_self_eq_zero.mp hself
  have hEq : Rw = c • ∑ l : PiAntidiagIdx ι K, SimplexHomogPoly.ofDualMultinomial ι K l :=
    sub_eq_zero.mp hdiff0
  have hInv : c⁻¹ • Rw = ∑ l : PiAntidiagIdx ι K, SimplexHomogPoly.ofDualMultinomial ι K l := by
    rw [hEq, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hpoly := congrArg (fun P : SimplexHomogPoly ι K ↦ P.toSubmodule.val) hInv.symm
  have hsum : (∑ l : PiAntidiagIdx ι K,
      SimplexHomogPoly.ofDualMultinomial ι K l).toSubmodule.val =
      ∑ l : PiAntidiagIdx ι K, dualMultinomialPoly ι K l := by
    rw [SimplexHomogPoly.toSubmodule_finsetSum]
    refine Finset.sum_congr rfl fun l _ ↦ rfl
  rw [hsum, SimplexHomogPoly.toSubmodule_smul, SetLike.val_smul, smul_eq_C_mul] at hpoly
  rw [hpoly]
  congr 2
  dsimp only [c]
  rw [inv_div]

theorem sum_dualMultinomialPoly_eval (K : ℕ) {r : ι → ℝ} (hr : ∑ i, r i = 1) :
    ∑ l : PiAntidiagIdx ι K, eval r (dualMultinomialPoly ι K l) =
      (((K + Fintype.card ι - 1)! : ℕ) : ℝ) / (K ! : ℝ) := by
  rw [← eval_sum, sum_dualMultinomialPoly ι K, eval_mul, eval_C, map_pow, eval_sum]
  simp only [eval_X]
  rw [hr, one_pow, mul_one]

end DualMultinomialInner

end DualMultinomial

/-! ### `Fin 2` bridge between multivariate dual multinomials and univariate dual Bernstein -/

section FinTwoBridge

/-- Canonical index corresponding to `j : Fin (K + 1)` in `PiAntidiagIdx (Fin 2) K`:
`![j, K - j]`. -/
def finTwoPair {K : ℕ} (j : Fin (K + 1)) : PiAntidiagIdx (Fin 2) K :=
  ⟨![(j : ℕ), K - j], by
    have hjK : (j : ℕ) ≤ K := Nat.lt_succ_iff.mp j.isLt
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega⟩

/-- On `Fin 2`, evaluating `dualMultinomialPoly (Fin 2) K (finTwoPair j)` along `r ↦ ![r, 1 - r]`
equals `Polynomial.dualBernsteinPoly K j` at `r`. -/
theorem eval_dualMultinomialPoly_fin_two (K : ℕ) (j : Fin (K + 1)) (r : ℝ) :
    eval ![r, 1 - r] (dualMultinomialPoly (Fin 2) K (finTwoPair j)) =
      (Polynomial.dualBernsteinPoly K j).eval r := by
  let D : MvPolynomial (Fin 2) ℝ := dualMultinomialPoly (Fin 2) K (finTwoPair j)
  let P₁ : Polynomial ℝ := ∑ k : PiAntidiagIdx (Fin 2) K,
    Polynomial.C (dualMultinomialCoeff (Fin 2) K k (finTwoPair j)) *
      Polynomial.X ^ (k.toFun 0) * (1 - Polynomial.X) ^ (k.toFun 1)
  have hP₁_eval : ∀ x : ℝ, P₁.eval x = eval ![x, 1 - x] D := by
    intro x
    simp only [P₁, D, dualMultinomialPoly_def, Polynomial.eval_finsetSum, eval_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, eval_mul, eval_C, eval_monomialPoly,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hP₁_deg : P₁.natDegree ≤ K := by
    have h1X : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _))
      ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1X))).trans ?_
    have hsum : k.toFun 0 + k.toFun 1 = K := by simpa [Fin.sum_univ_two] using k.sum_eq
    omega
  have hP₁_eq : P₁ = Polynomial.dualBernsteinPoly K j := by
    refine Polynomial.eq_dualBernsteinPoly_of_integral_eq K j hP₁_deg fun i ↦ ?_
    have hcongr : ∀ x : ℝ,
        (bernsteinPolynomial ℝ K i).eval x * P₁.eval x =
          eval ![x, 1 - x] (multinomialPoly (Fin 2) (finTwoPair i).toFun) *
            eval ![x, 1 - x] D := fun x ↦ by
      rw [hP₁_eval x, eval_multinomialPoly, bernsteinPolynomial]
      have hiK : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
      have hmult : multinomialCoeff (Fin 2) (finTwoPair i).toFun = (K.choose (i : ℕ) : ℝ) := by
        rw [multinomialCoeff_eq_natMultinomial]
        have hfin : (finTwoPair i).toFun = ![(i : ℕ), K - i] := rfl
        rw [hfin]
        have hspec : (Nat.multinomial Finset.univ ![(i : ℕ), K - i] : ℝ) *
            (((i : ℕ)! : ℝ) * ((K - i)! : ℝ)) = (K ! : ℝ) := by
          exact_mod_cast (by
            have h1 := Nat.multinomial_spec Finset.univ ![(i : ℕ), K - i]
            simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.add_sub_of_le hiK] at h1
            exact h1.symm ▸ mul_comm _ _)
        have hch : (K.choose (i : ℕ) : ℝ) * (((i : ℕ)! : ℝ) * ((K - i)! : ℝ)) = (K ! : ℝ) := by
          exact_mod_cast (by
            rw [← Nat.mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial hiK :
              K.choose i * (i ! * (K - i)!) = K !)
        have hden : (((i : ℕ)! : ℝ) * ((K - i)! : ℝ)) ≠ 0 := by positivity
        exact mul_right_cancel₀ hden (hspec.trans hch.symm)
      rw [hmult]
      simp only [finTwoPair, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Polynomial.eval_mul, Polynomial.eval_natCast,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
      ← simplexIntegral_fin_two fun r ↦
        eval r (multinomialPoly (Fin 2) (finTwoPair i).toFun) * eval r D,
      simplexIntegral_multinomialPoly_mul_dualMultinomialPoly
        (Fin 2) K (finTwoPair i) (finTwoPair j)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : finTwoPair i ≠ finTwoPair j := fun h ↦ hij <| by
        have h0 := congrArg (fun p : PiAntidiagIdx (Fin 2) K ↦ p.toFun 0) h
        exact Fin.ext h0
      rw [ite_eq_right hne, ite_eq_right hij]
  rw [← hP₁_eval r, hP₁_eq]

end FinTwoBridge

end MvPolynomial
