/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt

import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Pták's Spectral Auxiliary Function and Ford's Square-Root Theorem

On a general Banach `⋆`-algebra `A`, the algebra norm need not be directly tied to the spectrum.
Following J. W. M. Ford (1967) and V. Pták (1970), the spectral theory of Banach `⋆`-algebras is
governed instead by two analytic pillars:

1. **Pták's spectral auxiliary function** (`StarAlgebra.ptakRadius`): for `a : A`,
   `ptakRadius a = √(sSup ((‖·‖) '' quasispectrum ℂ (star a * a)))`. Without assuming continuity of
   the involution, `ptakRadius` satisfies `0 ≤ ptakRadius a`, `ptakRadius 0 = 0`,
   `ptakRadius (star a) = ptakRadius a` (via Jacobson's quasispectrum symmetry),
   `ptakRadius (-a) = ptakRadius a`, `ptakRadius (c • a) = ‖c‖ * ptakRadius a`,
   `ptakRadius a ^ 2 ≤ ‖star a * a‖ ≤ ‖star a‖ * ‖a‖` (hence `ptakRadius a ≤ ‖a‖` when `star` is
   isometric), automatic `C⋆`-representation domination `‖f a‖ ≤ ptakRadius a` for every algebraic
   non-unital `⋆`-homomorphism `f : A → B` into a `NonUnitalCStarAlgebra B`, and unital self-adjoint
   identification `ptakRadius h = sSup ((‖·‖) '' quasispectrum ℂ h)`. On `TrivSqZeroExt ℂ ℂ`, the
   self-adjoint square-zero generator `inr 1` separates `ptakRadius` from the Banach `⋆`-algebra
   norm (`ptakRadius (inr 1) = 0 < 1 = ‖inr 1‖`).
2. **Newton--Ford binomial coefficients** (`StarAlgebra.fordCoeff`): the recursive Taylor sequence
   of `√(1 - t)` defined by `fordCoeff 0 = 1`, `fordCoeff 1 = -1/2`, and
   `fordCoeff (n + 2) = -(1 / 2) * ∑ k ∈ range (n + 1), fordCoeff (k + 1) * fordCoeff (n - k + 1)`.
   Every coefficient `fordCoeff (n + 1)` is strictly negative, the partial sums of
   `-fordCoeff (k + 1)` are bounded above by `1` via an elementary algebraic induction, the Cauchy
   self-convolution vanishes in degrees `m ≥ 2`, and `∑' n, fordCoeff n = 0` (equivalently
   `∑' k, -fordCoeff (k + 1) = 1`).
3. **Ford's self-adjoint square-root theorem** (`StarAlgebra.fordSqrt`): for `x : A` in a unital
   complex Banach algebra with `spectralRadius ℂ x < 1`, the power series
   `fordSqrt x = ∑' n, fordCoeff n • x ^ n` converges absolutely in norm via Gelfand's spectral
   radius formula, satisfies `fordSqrt x * fordSqrt x = 1 - x`, is a two-sided unit, and commutes
   with every element commuting with `x`. When `A` carries a continuous `⋆`-involution, `fordSqrt h`
   is self-adjoint whenever `h` is self-adjoint, and every self-adjoint element `H : A` with
   strictly positive real spectrum admits an invertible self-adjoint square root `w` in the
   bicommutant of `H` (`StarAlgebra.exists_isUnit_isSelfAdjoint_sq_eq_of_spectrum_pos`).

## Main declarations

* `StarAlgebra.ptakRadius`: Pták's spectral auxiliary function
  `√(sSup ((‖·‖) '' quasispectrum ℂ (star a * a)))`.
* `StarAlgebra.sq_ptakRadius`, `StarAlgebra.ennreal_ofReal_sq_ptakRadius`,
  `StarAlgebra.ptakRadius_lt_iff_spectralRadius_lt`, `StarAlgebra.ptakRadius_lt_one_iff`: exact
  bridge between `ptakRadius a ^ 2` and `spectralRadius ℂ (star a * a)`.
* `StarAlgebra.ptakRadius_zero`, `StarAlgebra.ptakRadius_star`, `StarAlgebra.ptakRadius_neg`,
  `StarAlgebra.ptakRadius_smul`, `StarAlgebra.ptakRadius_one`: algebraic symmetry and scaling laws
  of `ptakRadius`.
* `StarAlgebra.sq_ptakRadius_le_norm_star_mul_self`,
  `StarAlgebra.sq_ptakRadius_le_norm_star_mul_norm`, `StarAlgebra.ptakRadius_le_norm`,
  `StarAlgebra.norm_map_le_ptakRadius`, `StarAlgebra.ptakRadius_eq_of_isSelfAdjoint`,
  `StarAlgebra.ennreal_ofReal_ptakRadius_of_isSelfAdjoint`: norm bounds, `C⋆`-homomorphism
  domination without continuity hypotheses, and self-adjoint spectral radius coincidence.
* `StarAlgebra.exists_ne_zero_ptakRadius_eq_zero_lt_norm`: nontrivial Banach `⋆`-algebra separation
  witness on `TrivSqZeroExt ℂ ℂ` with `e ≠ 0`, `IsSelfAdjoint e`, and `ptakRadius e = 0 < ‖e‖`.
* `StarAlgebra.fordCoeff`, `StarAlgebra.fordCoeff_succ_neg`,
  `StarAlgebra.sum_neg_fordCoeff_le_one`, `StarAlgebra.abs_fordCoeff_le_one`,
  `StarAlgebra.sum_antidiagonal_fordCoeff`, `StarAlgebra.summable_fordCoeff`,
  `StarAlgebra.summable_abs_fordCoeff`, `StarAlgebra.tsum_neg_fordCoeff_succ`,
  `StarAlgebra.tsum_fordCoeff`: recursive Newton--Ford sequence, strict negativity, partial-sum
  bound, Cauchy convolution identity, and exact series evaluation.
* `StarAlgebra.fordSqrt`, `StarAlgebra.summable_norm_fordSqrt_term`,
  `StarAlgebra.summable_fordSqrt_term`, `StarAlgebra.fordSqrt_mul_self`,
  `StarAlgebra.isUnit_fordSqrt`, `StarAlgebra.commute_fordSqrt_of_commute`,
  `StarAlgebra.isSelfAdjoint_fordSqrt`, `StarAlgebra.star_fordSqrt_mul_self`: Ford's power-series
  square root of `1 - x` under `spectralRadius ℂ x < 1`.
* `StarAlgebra.exists_isUnit_isSelfAdjoint_sq_eq_of_spectrum_pos`: invertible self-adjoint square
  root of any self-adjoint element with strictly positive real spectrum, commuting with everything
  commuting with `H`.
-/

public section

open scoped ENNReal NNReal Pointwise

/-! ### Coordinatewise `⋆`-algebra structure on `TrivSqZeroExt` -/

namespace TrivSqZeroExt

section Star

variable {R M : Type*}

/-- Coordinatewise `⋆`-operation on the trivial square-zero extension `TrivSqZeroExt R M`. -/
instance instStar [Star R] [Star M] : Star (TrivSqZeroExt R M) :=
  inferInstanceAs <| Star (R × M)

/-- First projection of `star x` in `TrivSqZeroExt R M`. -/
@[simp, grind =]
theorem fst_star [Star R] [Star M] (x : TrivSqZeroExt R M) : (star x).fst = star x.fst := by
  rfl

/-- Second projection of `star x` in `TrivSqZeroExt R M`. -/
@[simp, grind =]
theorem snd_star [Star R] [Star M] (x : TrivSqZeroExt R M) : (star x).snd = star x.snd := by
  rfl

/-- Coordinatewise involutive `⋆`-operation on `TrivSqZeroExt R M`. -/
instance instInvolutiveStar [InvolutiveStar R] [InvolutiveStar M] :
    InvolutiveStar (TrivSqZeroExt R M) :=
  inferInstanceAs <| InvolutiveStar (R × M)

/-- Coordinatewise additive `⋆`-monoid structure on `TrivSqZeroExt R M`. -/
instance instStarAddMonoid [AddMonoid R] [AddMonoid M] [StarAddMonoid R] [StarAddMonoid M] :
    StarAddMonoid (TrivSqZeroExt R M) where
  star_add x y := by ext <;> simp

/-- Over a commutative `⋆`-semiring `R` acting centrally on a `⋆`-module `M`, `TrivSqZeroExt R M`
is a `⋆`-ring under coordinatewise involution. -/
instance instStarRing [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] [StarRing R] [StarAddMonoid M] [StarModule R M] :
    StarRing (TrivSqZeroExt R M) where
  star_add x y := by ext <;> simp
  star_mul x y := by
    ext
    · simp [mul_comm]
    · simp only [snd_star, snd_mul, fst_star, star_add, op_smul_eq_smul, star_smul]
      exact add_comm _ _

/-- Coordinatewise `⋆`-module structure on `TrivSqZeroExt R M`. -/
instance instStarModule {S : Type*} [SMul S R] [SMul S M]
    [Star S] [Star R] [Star M] [StarModule S R] [StarModule S M] :
    StarModule S (TrivSqZeroExt R M) :=
  inferInstanceAs <| StarModule S (R × M)

/-- Isometric `⋆`-group structure for the `ℓ¹`-norm on `TrivSqZeroExt R M`. -/
instance instNormedStarGroup [SeminormedRing R] [SeminormedAddCommGroup M]
    [StarAddMonoid R] [StarAddMonoid M]
    [NormedStarGroup R] [NormedStarGroup M] :
    NormedStarGroup (TrivSqZeroExt R M) where
  norm_star_le x := by simp [TrivSqZeroExt.norm_def]

/-- Action of `star` on the scalar embedding `TrivSqZeroExt.inl`. -/
@[simp, grind =]
theorem star_inl [AddMonoid M] [Star R] [StarAddMonoid M] (r : R) :
    star (inl r : TrivSqZeroExt R M) = inl (star r) := by
  ext <;> simp

/-- Action of `star` on the square-zero embedding `TrivSqZeroExt.inr`. -/
@[simp, grind =]
theorem star_inr [AddMonoid R] [StarAddMonoid R] [Star M] (m : M) :
    star (inr m : TrivSqZeroExt R M) = inr (star m) := by
  ext <;> simp

end Star

end TrivSqZeroExt

namespace StarAlgebra

/-! ### Pták's spectral auxiliary function -/

/-- Pták's spectral auxiliary function `ρ_*(a) = √(sup {‖λ‖ : λ ∈ σ_q(a^* a)})` on a (possibly
non-unital) complex `⋆`-algebra, defined directly as the real square root of the supremum of norms
over the complex quasispectrum of `star a * a`. -/
noncomputable def ptakRadius {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    (a : A) : ℝ :=
  √(sSup ((‖·‖) '' quasispectrum ℂ (star a * a)))

section AlgebraicPtak

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]

/-- Definitional equality unfolding `ptakRadius a`. -/
theorem ptakRadius_def (a : A) :
    ptakRadius a = √(sSup ((‖·‖) '' quasispectrum ℂ (star a * a))) := by
  rfl

/-- Pták's spectral auxiliary function is everywhere nonnegative. -/
theorem ptakRadius_nonneg (a : A) : 0 ≤ ptakRadius a :=
  Real.sqrt_nonneg _

/-- Pták's spectral auxiliary function vanishes at `0`. -/
@[simp, grind =]
theorem ptakRadius_zero : ptakRadius (0 : A) = 0 := by
  simp [ptakRadius]

/-- On a subsingleton algebra, `ptakRadius` vanishes identically. -/
theorem ptakRadius_of_subsingleton [Subsingleton A] (a : A) : ptakRadius a = 0 := by
  simp [ptakRadius]

/-- Pták's spectral auxiliary function is invariant under the `⋆`-involution, purely algebraically
via Jacobson's symmetry `quasispectrum ℂ (a * star a) = quasispectrum ℂ (star a * a)`. -/
@[simp, grind =]
theorem ptakRadius_star [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (a : A) :
    ptakRadius (star a) = ptakRadius a := by
  simp [ptakRadius, quasispectrum.mul_comm]

/-- Pták's spectral auxiliary function is even: `ptakRadius (-a) = ptakRadius a`. -/
@[simp, grind =]
theorem ptakRadius_neg (a : A) : ptakRadius (-a) = ptakRadius a := by
  simp [ptakRadius]

/-- Complex-scalar homogeneity `ρ_*(c • a) = ‖c‖ * ρ_*(a)` of Pták's spectral function. -/
theorem ptakRadius_smul [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    (c : ℂ) (a : A) :
    ptakRadius (c • a) = ‖c‖ * ptakRadius a := by
  have hc : star (c • a) * (c • a) = (star c * c) • (star a * a) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  have himg : (‖·‖) '' quasispectrum ℂ (star (c • a) * (c • a)) =
      ‖c‖ ^ 2 • ((‖·‖) '' quasispectrum ℂ (star a * a)) := by
    rw [hc, quasispectrum_smul]
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨‖z‖, ⟨z, hz, rfl⟩, by simp [sq]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(star c * c) * z, ⟨z, hz, rfl⟩, by simp [sq]⟩
  rw [ptakRadius, himg, Real.sSup_smul_of_nonneg (sq_nonneg ‖c‖), smul_eq_mul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c), ← ptakRadius]

end AlgebraicPtak

section UnitalAlgebraicPtak

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- In any nontrivial unital complex `⋆`-algebra, `ptakRadius 1 = 1`. -/
@[simp, grind =]
theorem ptakRadius_one [Nontrivial A] : ptakRadius (1 : A) = 1 := by
  have hq : quasispectrum ℂ (1 : A) = {1, 0} := by
    rw [quasispectrum_eq_spectrum_union_zero, spectrum.one_eq, Set.singleton_union]
  have himg : (‖·‖) '' ({1, 0} : Set ℂ) = {1, 0} := by
    ext x
    simp
  have hsup : sSup ({1, 0} : Set ℝ) = 1 := by
    refine le_antisymm (csSup_le ⟨1, by simp⟩ ?_) (le_csSup ⟨1, ?_⟩ (by simp))
    · rintro x (rfl | rfl) <;> norm_num
    · rintro x (rfl | rfl) <;> norm_num
  rw [ptakRadius, star_one, one_mul, hq, himg, hsup, Real.sqrt_one]

end UnitalAlgebraicPtak

section NormedNonUnitalPtak

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- In a complete non-unital normed complex algebra, the norms of elements in the quasispectrum of
`x` are bounded above (by `‖x‖`). -/
theorem bddAbove_norm_image_quasispectrum (x : A) :
    BddAbove ((‖·‖) '' quasispectrum ℂ x) :=
  ⟨‖x‖, by rintro _ ⟨k, hk, rfl⟩; exact quasispectrum.norm_le_norm_of_mem hk⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
private lemma sSup_norm_image_quasispectrum_nonneg (x : A) :
    0 ≤ sSup ((‖·‖) '' quasispectrum ℂ x) :=
  le_csSup_of_le (bddAbove_norm_image_quasispectrum x)
    ⟨0, quasispectrum.zero_mem ℂ x, norm_zero⟩ le_rfl

private lemma ennreal_ofReal_sSup_norm_image_quasispectrum (x : A) :
    ENNReal.ofReal (sSup ((‖·‖) '' quasispectrum ℂ x)) = spectralRadius ℂ x := by
  obtain ⟨k, hk, hkr⟩ := exists_eNorm_quasispectrum_eq_spectralRadius (𝕜 := ℂ) x
  rw [← hkr, ← ofReal_norm]
  refine congrArg ENNReal.ofReal (le_antisymm
    (csSup_le ⟨0, ⟨0, quasispectrum.zero_mem ℂ x, norm_zero⟩⟩ ?_)
    (le_csSup (bddAbove_norm_image_quasispectrum x) ⟨k, hk, rfl⟩))
  rintro _ ⟨z, hz, rfl⟩
  have hle : ‖z‖ₑ ≤ ‖k‖ₑ := hkr ▸ le_iSup₂ (f := fun z _ ↦ ‖z‖ₑ) z hz
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm] at hle
  exact_mod_cast ENNReal.coe_le_coe.mp hle

variable [StarRing A]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- In a complete normed complex `⋆`-algebra, `ptakRadius a ^ 2` equals the supremum of norms over
`quasispectrum ℂ (star a * a)`. -/
theorem sq_ptakRadius (a : A) :
    ptakRadius a ^ 2 = sSup ((‖·‖) '' quasispectrum ℂ (star a * a)) :=
  Real.sq_sqrt (sSup_norm_image_quasispectrum_nonneg (star a * a))

/-- Exact `ℝ≥0∞` identification `ENNReal.ofReal (ptakRadius a ^ 2) = spectralRadius ℂ (star a * a)`
on any complete normed complex `⋆`-algebra. -/
theorem ennreal_ofReal_sq_ptakRadius (a : A) :
    ENNReal.ofReal (ptakRadius a ^ 2) = spectralRadius ℂ (star a * a) := by
  rw [sq_ptakRadius, ennreal_ofReal_sSup_norm_image_quasispectrum]

/-- For `r > 0`, `ptakRadius a < r` holds if and only if
`spectralRadius ℂ (star a * a) < ENNReal.ofReal (r ^ 2)`. -/
theorem ptakRadius_lt_iff_spectralRadius_lt {a : A} {r : ℝ} (hr : 0 < r) :
    ptakRadius a < r ↔ spectralRadius ℂ (star a * a) < ENNReal.ofReal (r ^ 2) := by
  rw [← ennreal_ofReal_sq_ptakRadius, ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr),
    ← sq_lt_sq₀ (ptakRadius_nonneg a) hr.le]

/-- `ptakRadius a < 1` holds if and only if `spectralRadius ℂ (star a * a) < 1`. -/
theorem ptakRadius_lt_one_iff {a : A} :
    ptakRadius a < 1 ↔ spectralRadius ℂ (star a * a) < 1 := by
  simpa using ptakRadius_lt_iff_spectralRadius_lt (a := a) zero_lt_one

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Spectral norm bound `ptakRadius a ^ 2 ≤ ‖star a * a‖` on any complete normed complex
`⋆`-algebra (without assuming continuity of `star`). -/
theorem sq_ptakRadius_le_norm_star_mul_self (a : A) :
    ptakRadius a ^ 2 ≤ ‖star a * a‖ := by
  rw [sq_ptakRadius]
  refine csSup_le ⟨0, ⟨0, quasispectrum.zero_mem ℂ (star a * a), norm_zero⟩⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact quasispectrum.norm_le_norm_of_mem hz

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- Submultiplicative bound `ptakRadius a ^ 2 ≤ ‖star a‖ * ‖a‖` on any complete normed complex
`⋆`-algebra. -/
theorem sq_ptakRadius_le_norm_star_mul_norm (a : A) :
    ptakRadius a ^ 2 ≤ ‖star a‖ * ‖a‖ :=
  (sq_ptakRadius_le_norm_star_mul_self a).trans (norm_mul_le (star a) a)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- When the `⋆`-involution on `A` is isometric (`[NormedStarGroup A]`), `ptakRadius a ≤ ‖a‖` for
every `a : A`. -/
theorem ptakRadius_le_norm [NormedStarGroup A] (a : A) :
    ptakRadius a ≤ ‖a‖ := by
  have hsq : ptakRadius a ^ 2 ≤ ‖a‖ ^ 2 :=
    (sq_ptakRadius_le_norm_star_mul_norm a).trans_eq (by rw [norm_star, sq])
  exact (sq_le_sq₀ (ptakRadius_nonneg a) (norm_nonneg a)).mp hsq

/-- Every (not necessarily continuous) non-unital `⋆`-algebra homomorphism `f : A → B` from a
complete normed complex `⋆`-algebra `A` into a non-unital `C⋆`-algebra `B` satisfies
`‖f a‖ ≤ ptakRadius a`, with zero continuity assumption on either `f` or the involution of `A`. -/
theorem norm_map_le_ptakRadius {B F : Type*} [NonUnitalCStarAlgebra B] [FunLike F A B]
    [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) (a : A) :
    ‖f a‖ ≤ ptakRadius a := by
  have h1 : ENNReal.ofReal (‖f a‖ ^ 2) ≤ ENNReal.ofReal (ptakRadius a ^ 2) := by
    let ψ : Unitization ℂ B := f a
    have hspec : spectralRadius ℂ (star ψ * ψ) = (‖ψ‖₊ : ℝ≥0∞) ^ 2 := by
      rw [(IsSelfAdjoint.star_mul_self ψ).spectralRadius_eq_nnNorm, CStarRing.nnNorm_star_mul_self,
        sq, ENNReal.coe_mul]
    rw [ennreal_ofReal_sq_ptakRadius, ENNReal.ofReal_pow (norm_nonneg (f a)),
      ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (f a))]
    calc (‖f a‖₊ : ℝ≥0∞) ^ 2 = (‖ψ‖₊ : ℝ≥0∞) ^ 2 := by simp [ψ, Unitization.nnNorm_inr]
      _ = spectralRadius ℂ (star ψ * ψ) := hspec.symm
      _ = spectralRadius ℂ (star (f a) * f a) := by
          rw [← Unitization.inr_star, ← Unitization.inr_mul, Unitization.spectralRadius_inr]
      _ = spectralRadius ℂ (f (star a * a)) := by rw [← map_star, ← map_mul]
      _ ≤ spectralRadius ℂ (star a * a) := NonUnitalAlgHom.spectralRadius_apply_le f (star a * a)
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg (ptakRadius a))] at h1
  exact (sq_le_sq₀ (norm_nonneg (f a)) (ptakRadius_nonneg a)).mp h1

end NormedNonUnitalPtak

section UnitalBanachPtak

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- On a unital complete normed complex `⋆`-algebra, Pták's spectral function agrees with the
ordinary spectral radius `sSup ((‖·‖) '' quasispectrum ℂ h)` on every self-adjoint element `h`. -/
theorem ptakRadius_eq_of_isSelfAdjoint {h : A} (hh : IsSelfAdjoint h) :
    ptakRadius h = sSup ((‖·‖) '' quasispectrum ℂ h) := by
  have hsq : ENNReal.ofReal (ptakRadius h ^ 2) =
      ENNReal.ofReal (sSup ((‖·‖) '' quasispectrum ℂ h) ^ 2) := by
    rw [ennreal_ofReal_sq_ptakRadius, hh.star_eq, ← sq, spectrum.spectralRadius_eq_gelfandRadius,
      gelfandRadius_pow_of_ne_zero h two_ne_zero, ENNReal.ofReal_pow (gelfandRadius_nonneg h),
      ← spectrum.spectralRadius_eq_gelfandRadius, ← ennreal_ofReal_sSup_norm_image_quasispectrum,
      ← ENNReal.ofReal_pow (sSup_norm_image_quasispectrum_nonneg h)]
  rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _),
    sq_eq_sq₀ (ptakRadius_nonneg h) (sSup_norm_image_quasispectrum_nonneg h)] at hsq
  exact hsq

/-- For a self-adjoint element `h` of a unital complete normed complex `⋆`-algebra,
`ENNReal.ofReal (ptakRadius h) = spectralRadius ℂ h`. -/
theorem ennreal_ofReal_ptakRadius_of_isSelfAdjoint {h : A} (hh : IsSelfAdjoint h) :
    ENNReal.ofReal (ptakRadius h) = spectralRadius ℂ h := by
  rw [ptakRadius_eq_of_isSelfAdjoint hh, ennreal_ofReal_sSup_norm_image_quasispectrum]

end UnitalBanachPtak

section SeparationWitness

/-- Every nilpotent element `TrivSqZeroExt.inr z` in the unital commutative Banach `⋆`-algebra
`TrivSqZeroExt ℂ ℂ` has vanishing Pták spectral radius. -/
theorem ptakRadius_inr_trivSqZeroExt (z : ℂ) :
    ptakRadius (TrivSqZeroExt.inr z : TrivSqZeroExt ℂ ℂ) = 0 := by
  have hmul : star (TrivSqZeroExt.inr z : TrivSqZeroExt ℂ ℂ) * TrivSqZeroExt.inr z = 0 := by
    rw [TrivSqZeroExt.star_inr, TrivSqZeroExt.inr_mul_inr]
  rw [ptakRadius, hmul, quasispectrum.zero_eq]
  simp

/-- Non-vacuity and strict separation witness: in the nontrivial unital commutative Banach
`⋆`-algebra `TrivSqZeroExt ℂ ℂ` with isometric involution, `e = inr 1` is a nonzero self-adjoint
element satisfying `ptakRadius e = 0 < ‖e‖`. -/
theorem exists_ne_zero_ptakRadius_eq_zero_lt_norm :
    ∃ e : TrivSqZeroExt ℂ ℂ,
      e ≠ 0 ∧ IsSelfAdjoint e ∧ ptakRadius e = 0 ∧ ptakRadius e < ‖e‖ := by
  refine ⟨TrivSqZeroExt.inr 1, ?_, ?_, ptakRadius_inr_trivSqZeroExt 1, ?_⟩
  · intro h
    have hs := congrArg TrivSqZeroExt.snd h
    simp at hs
  · rw [IsSelfAdjoint, TrivSqZeroExt.star_inr, star_one]
  · rw [ptakRadius_inr_trivSqZeroExt, TrivSqZeroExt.norm_inr, norm_one]
    exact zero_lt_one

end SeparationWitness

/-! ### Recursive Newton--Ford binomial sequence -/

/-- Recursive Newton--Ford Taylor coefficients `(c_n)_{n ≥ 0}` of `√(1 - t)`:
`fordCoeff 0 = 1`, `fordCoeff 1 = -1/2`, and
`fordCoeff (n + 2) = -(1 / 2) * ∑ k ∈ range (n + 1), fordCoeff (k + 1) * fordCoeff (n - k + 1)`. -/
noncomputable def fordCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => -(1 / 2)
  | n + 2 => -(1 / 2) * ∑ k ∈ (Finset.range (n + 1)).attach,
      fordCoeff (k.val + 1) * fordCoeff (n - k.val + 1)
termination_by n => n
decreasing_by
  · have hk := Finset.mem_range.mp k.property
    omega
  · have hk := Finset.mem_range.mp k.property
    omega

/-- Base value `fordCoeff 0 = 1`. -/
@[simp, grind =]
theorem fordCoeff_zero : fordCoeff 0 = 1 := by
  rw [fordCoeff]

/-- First Taylor coefficient `fordCoeff 1 = -1/2`. -/
@[simp, grind =]
theorem fordCoeff_one : fordCoeff 1 = -(1 / 2) := by
  rw [fordCoeff]

/-- Recurrence relation for `fordCoeff (n + 2)`. -/
@[simp, grind =]
theorem fordCoeff_add_two (n : ℕ) :
    fordCoeff (n + 2) = -(1 / 2) * ∑ k ∈ Finset.range (n + 1),
      fordCoeff (k + 1) * fordCoeff (n - k + 1) := by
  rw [fordCoeff, Finset.sum_attach (Finset.range (n + 1))
    (fun k ↦ fordCoeff (k + 1) * fordCoeff (n - k + 1))]

/-- Every positive-index Newton--Ford coefficient is strictly negative: `fordCoeff (n + 1) < 0`. -/
theorem fordCoeff_succ_neg (n : ℕ) : fordCoeff (n + 1) < 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · norm_num
    · rw [fordCoeff_add_two]
      have hpos : 0 < ∑ k ∈ Finset.range (m + 1), fordCoeff (k + 1) * fordCoeff (m - k + 1) := by
        refine Finset.sum_pos (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
        rw [Finset.mem_range] at hk
        exact mul_pos_of_neg_of_neg (ih k (by omega)) (ih (m - k) (by omega))
      linarith

/-- Elementary algebraic partial-sum bound `∑_{k=0}^{N-1} (-fordCoeff (k + 1)) ≤ 1` for all
`N : ℕ`. -/
theorem sum_neg_fordCoeff_le_one (N : ℕ) :
    (∑ k ∈ Finset.range N, -fordCoeff (k + 1)) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | M
    · norm_num
    · set a : ℕ → ℝ := fun k ↦ -fordCoeff (k + 1)
      have ha_pos : ∀ k, 0 ≤ a k := fun k ↦ (neg_pos.mpr (fordCoeff_succ_neg k)).le
      have hrec : ∀ m, 2 * a (m + 1) = ∑ k ∈ Finset.range (m + 1), a k * a (m - k) := by
        intro m
        simp only [a, fordCoeff_add_two]
        have hsum : (∑ k ∈ Finset.range (m + 1), -fordCoeff (k + 1) * -fordCoeff (m - k + 1)) =
            ∑ k ∈ Finset.range (m + 1), fordCoeff (k + 1) * fordCoeff (m - k + 1) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      have hsplit : 2 * (∑ k ∈ Finset.range (M + 2), a k) - 1 =
          ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (m + 1), a k * a (m - k) := by
        rw [Finset.sum_range_succ' a (M + 1), mul_add, Finset.mul_sum]
        have ha0 : 2 * a 0 = 1 := by
          simp only [a, zero_add, fordCoeff_one]
          norm_num
        simp_rw [hrec]
        linarith
      have hbound : (∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (m + 1), a k * a (m - k)) ≤
          (∑ i ∈ Finset.range (M + 1), a i) ^ 2 := by
        simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * a j)]
        have hdisj : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
          intro m₁ _ m₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
          rw [Finset.mem_antidiagonal] at hp₁ hp₂
          omega
        have hbi : (Finset.range (M + 1)).biUnion Finset.antidiagonal ⊆
            Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by
          intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨m, hm, hp_anti⟩ := hp
          rw [Finset.mem_range] at hm
          rw [Finset.mem_antidiagonal] at hp_anti
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
        rw [← Finset.sum_biUnion hdisj, sq, Finset.sum_mul_sum, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg hbi fun p _ _ ↦
          mul_nonneg (ha_pos p.1) (ha_pos p.2)
      have hsq : (∑ i ∈ Finset.range (M + 1), a i) ^ 2 ≤ 1 := by
        have hnonneg : 0 ≤ ∑ i ∈ Finset.range (M + 1), a i :=
          Finset.sum_nonneg fun i _ ↦ ha_pos i
        nlinarith [ih]
      linarith

/-- Uniform coefficient bound `|fordCoeff n| ≤ 1` for all `n : ℕ`. -/
theorem abs_fordCoeff_le_one (n : ℕ) : |fordCoeff n| ≤ 1 := by
  rcases n with _ | k
  · simp
  · rw [abs_of_neg (fordCoeff_succ_neg k)]
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    calc -fordCoeff (k + 1)
        ≤ ∑ j ∈ Finset.range (k + 1), -fordCoeff (j + 1) :=
          Finset.single_le_sum (fun j _ ↦ (neg_pos.mpr (fordCoeff_succ_neg j)).le) hmem
      _ ≤ 1 := sum_neg_fordCoeff_le_one (k + 1)

/-- Exact finite Cauchy self-convolution identity for `fordCoeff`:
`∑_{i + j = m} fordCoeff i * fordCoeff j` equals `1` at `m = 0`, `-1` at `m = 1`, and `0` for all
`m ≥ 2`. -/
theorem sum_antidiagonal_fordCoeff (m : ℕ) :
    (∑ ij ∈ Finset.antidiagonal m, fordCoeff ij.1 * fordCoeff ij.2) =
      if m = 0 then 1 else if m = 1 then -1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ fordCoeff i * fordCoeff j)]
  rcases m with _ | _ | n
  · simp
  · simp [Finset.sum_range_succ]
    norm_num
  · have hm0 : n + 2 ≠ 0 := by omega
    have hm1 : n + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hm1 h).elim)]
    rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ _ (n + 1)]
    have h1 : n + 2 - 0 = n + 2 := rfl
    have h2 : n + 2 - (n + 1 + 1) = 0 := by omega
    simp only [h1, h2, fordCoeff_zero, one_mul, mul_one]
    have hmid : (∑ k ∈ Finset.range (n + 1), fordCoeff (k + 1) * fordCoeff (n + 2 - (k + 1))) =
        ∑ k ∈ Finset.range (n + 1), fordCoeff (k + 1) * fordCoeff (n - k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      congr 2
      omega
    rw [hmid, fordCoeff_add_two]
    ring

private lemma summable_neg_fordCoeff_succ : Summable (fun k : ℕ ↦ -fordCoeff (k + 1)) :=
  summable_of_sum_range_le (fun k ↦ (neg_pos.mpr (fordCoeff_succ_neg k)).le)
    sum_neg_fordCoeff_le_one

/-- The Newton--Ford binomial sequence is absolutely summable in `ℝ`. -/
theorem summable_abs_fordCoeff : Summable (fun n : ℕ ↦ |fordCoeff n|) := by
  rw [← summable_nat_add_iff 1]
  exact summable_neg_fordCoeff_succ.congr fun k ↦ (abs_of_neg (fordCoeff_succ_neg k)).symm

/-- The Newton--Ford binomial sequence is summable in `ℝ`. -/
theorem summable_fordCoeff : Summable fordCoeff :=
  summable_abs_fordCoeff.of_abs

/-- Total sum identity `∑' n, fordCoeff n = 0`, proved via the Cauchy product of `∑' n, fordCoeff n`
with itself. -/
theorem tsum_fordCoeff : (∑' n : ℕ, fordCoeff n) = 0 := by
  have hnorm : Summable (fun n : ℕ ↦ ‖fordCoeff n‖) := by
    simpa only [Real.norm_eq_abs] using summable_abs_fordCoeff
  have hmul : (∑' n : ℕ, fordCoeff n) * (∑' n : ℕ, fordCoeff n) =
      ∑' m : ℕ, ∑ ij ∈ Finset.antidiagonal m, fordCoeff ij.1 * fordCoeff ij.2 :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm
  simp_rw [sum_antidiagonal_fordCoeff] at hmul
  have hfin : ∀ m ∉ ({0, 1} : Finset ℕ),
      (if m = 0 then (1 : ℝ) else if m = 1 then -1 else 0) = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2]
  have hrhs : (∑' m : ℕ, if m = 0 then (1 : ℝ) else if m = 1 then -1 else 0) = 0 := by
    rw [tsum_eq_sum hfin, Finset.sum_pair zero_ne_one]
    norm_num
  rw [hrhs] at hmul
  exact mul_self_eq_zero.mp hmul

/-- Positive-tail series identity `∑' k, -fordCoeff (k + 1) = 1`. -/
theorem tsum_neg_fordCoeff_succ : (∑' k : ℕ, -fordCoeff (k + 1)) = 1 := by
  have hsplit := summable_fordCoeff.tsum_eq_zero_add
  rw [tsum_fordCoeff, fordCoeff_zero] at hsplit
  have hneg : (∑' k : ℕ, -fordCoeff (k + 1)) = -∑' k : ℕ, fordCoeff (k + 1) := tsum_neg
  linarith

/-! ### Ford's self-adjoint square-root theorem -/

/-- Ford's power-series square root `u(x) = ∑' n, fordCoeff n • x ^ n` of `1 - x` in a topological
ring carrying an `ℝ`-module structure. -/
noncomputable def fordSqrt {A : Type*} [Ring A] [Module ℝ A] [TopologicalSpace A] (x : A) : A :=
  ∑' n : ℕ, fordCoeff n • x ^ n

section FordSqrtGeneral

variable {A : Type*} [Ring A] [Module ℝ A] [TopologicalSpace A]

/-- Definitional equality unfolding `fordSqrt x` as `∑' n, fordCoeff n • x ^ n`. -/
theorem fordSqrt_def (x : A) : fordSqrt x = ∑' n : ℕ, fordCoeff n • x ^ n := by
  rfl

/-- Ford's square-root series evaluates to `1` at `0`. -/
@[simp, grind =]
theorem fordSqrt_zero : fordSqrt (0 : A) = 1 := by
  rw [fordSqrt, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, smul_zero]

end FordSqrtGeneral

section FordSqrtCommute

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- `fordSqrt x` commutes with every element `y : A` that commutes with `x`. -/
theorem commute_fordSqrt_of_commute {x y : A} (hxy : Commute x y) :
    Commute (fordSqrt x) y := by
  by_cases hs : Summable (fun n : ℕ ↦ fordCoeff n • x ^ n)
  · rw [Commute, SemiconjBy, fordSqrt, ← hs.tsum_mul_right y, ← hs.tsum_mul_left y]
    refine tsum_congr fun n ↦ ?_
    rw [← Complex.coe_smul, smul_mul_assoc, mul_smul_comm, (hxy.pow_left n).eq]
  · rw [fordSqrt, tsum_eq_zero_of_not_summable hs]
    exact Commute.zero_left y

/-- When `A` has a continuous `⋆`-involution and `h : A` is self-adjoint, `fordSqrt h` is
self-adjoint. -/
theorem isSelfAdjoint_fordSqrt [StarRing A] [ContinuousStar A] [StarModule ℂ A]
    {h : A} (hh : IsSelfAdjoint h) :
    IsSelfAdjoint (fordSqrt h) := by
  rw [IsSelfAdjoint, fordSqrt, tsum_star]
  refine tsum_congr fun n ↦ ?_
  rw [star_smul, star_trivial, star_pow, hh.star_eq]

end FordSqrtCommute

section FordSqrtBanach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma summable_norm_pow_of_spectralRadius_lt_one {x : A}
    (hx : spectralRadius ℂ x < 1) :
    Summable (fun n : ℕ ↦ ‖x ^ n‖) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hx
  obtain ⟨r, hxr, hr1⟩ := exists_between hx
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt x hxr
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hC
    ((summable_geometric_of_lt_one ((gelfandRadius_nonneg x).trans hxr.le) hr1).mul_left C)

/-- In a unital complex Banach algebra, `spectralRadius ℂ x < 1` implies absolute norm-summability
of the Newton--Ford series `∑' n, fordCoeff n • x ^ n`. -/
theorem summable_norm_fordSqrt_term {x : A} (hx : spectralRadius ℂ x < 1) :
    Summable (fun n : ℕ ↦ ‖fordCoeff n • x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_pow_of_spectralRadius_lt_one hx)
  rw [← Complex.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_fordCoeff_le_one n)

/-- In a unital complex Banach algebra, `spectralRadius ℂ x < 1` implies summability of the
Newton--Ford series `∑' n, fordCoeff n • x ^ n`. -/
theorem summable_fordSqrt_term {x : A} (hx : spectralRadius ℂ x < 1) :
    Summable (fun n : ℕ ↦ fordCoeff n • x ^ n) :=
  (summable_norm_fordSqrt_term hx).of_norm

/-- **Ford's Square-Root Formula**: for any `x : A` in a unital complex Banach algebra with
`spectralRadius ℂ x < 1`, `fordSqrt x * fordSqrt x = 1 - x`. -/
theorem fordSqrt_mul_self {x : A} (hx : spectralRadius ℂ x < 1) :
    fordSqrt x * fordSqrt x = 1 - x := by
  have hnorm := summable_norm_fordSqrt_term hx
  rw [fordSqrt, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
  have hcongr : ∀ m : ℕ,
      (∑ ij ∈ Finset.antidiagonal m, (fordCoeff ij.1 • x ^ ij.1) * (fordCoeff ij.2 • x ^ ij.2)) =
        (∑ ij ∈ Finset.antidiagonal m, fordCoeff ij.1 * fordCoeff ij.2) • x ^ m := by
    intro m
    simp_rw [← Complex.coe_smul]
    push_cast
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hij]
  simp_rw [hcongr, sum_antidiagonal_fordCoeff]
  have hfin : ∀ m ∉ ({0, 1} : Finset ℕ),
      (if m = 0 then (1 : ℝ) else if m = 1 then -1 else 0) • x ^ m = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2]
  rw [tsum_eq_sum hfin, Finset.sum_pair zero_ne_one]
  simp [sub_eq_add_neg]

/-- For `x : A` in a unital complex Banach algebra with `spectralRadius ℂ x < 1`, `fordSqrt x` is a
two-sided unit in `A`. -/
theorem isUnit_fordSqrt {x : A} (hx : spectralRadius ℂ x < 1) :
    IsUnit (fordSqrt x) := by
  have hu : IsUnit (1 - x) := by
    simpa using isUnit_one_sub_smul_of_lt_inv_spectralRadius (𝕜 := ℂ) (a := x) (z := 1) (by simpa)
  rw [← fordSqrt_mul_self hx] at hu
  exact ((Commute.refl (fordSqrt x)).isUnit_mul_iff.mp hu).1

end FordSqrtBanach

section FordSqrtStarBanach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]

/-- **Ford's Self-Adjoint Square-Root Formula**: if `h : A` is self-adjoint in a unital complex
Banach `⋆`-algebra with continuous involution and `spectralRadius ℂ h < 1`, then
`star (fordSqrt h) * fordSqrt h = 1 - h`. -/
theorem star_fordSqrt_mul_self {h : A} (hh : IsSelfAdjoint h) (hr : spectralRadius ℂ h < 1) :
    star (fordSqrt h) * fordSqrt h = 1 - h := by
  rw [(isSelfAdjoint_fordSqrt hh).star_eq, fordSqrt_mul_self hr]

/-- **Ford's Positive-Spectrum Square-Root Theorem**: in a unital complex Banach `⋆`-algebra `A`
with continuous involution, every self-adjoint element `H : A` whose complex spectrum is contained
in `(0, ∞)` admits an invertible self-adjoint square root `w : A` commuting with every element that
commutes with `H` and satisfying `w * w = H` and `star w * w = H`. -/
theorem exists_isUnit_isSelfAdjoint_sq_eq_of_spectrum_pos {H : A} (hH : IsSelfAdjoint H)
    (hsp : ∀ z ∈ spectrum ℂ H, z.im = 0 ∧ 0 < z.re) :
    ∃ w : A, IsSelfAdjoint w ∧ IsUnit w ∧ w * w = H ∧ star w * w = H ∧
      ∀ y : A, Commute H y → Commute w y := by
  by_cases hnt : Nontrivial A
  · obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
      (spectrum.isCompact (𝕜 := ℂ) H).exists_isMinOn (spectrum.nonempty H)
        Complex.continuous_re.continuousOn
    obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
      (spectrum.isCompact (𝕜 := ℂ) H).exists_isMaxOn (spectrum.nonempty H)
        Complex.continuous_re.continuousOn
    set m : ℝ := z_min.re
    set M : ℝ := z_max.re
    have hm_pos : 0 < m := (hsp z_min hz_min_mem).2
    have hM_ge_m : m ≤ M := isMinOn_iff.mp hz_min z_max hz_max_mem
    set C : ℝ := M + 1
    have hC_pos : 0 < C := by linarith
    set h : A := 1 - C⁻¹ • H
    have hh_sa : IsSelfAdjoint h := by
      rw [IsSelfAdjoint, star_sub, star_one, star_smul, star_trivial, hH.star_eq]
    have hr_lt : spectralRadius ℂ h < 1 := by
      have hspec_lt : ∀ μ ∈ spectrum ℂ h, ‖μ‖₊ < (1 : ℝ≥0) := by
        intro μ hμ
        have hp : h = Polynomial.aeval H (1 - Polynomial.C ((C : ℂ)⁻¹) * Polynomial.X) := by
          have hc : C⁻¹ • H = ((C : ℂ)⁻¹) • H := by
            rw [← Complex.ofReal_inv, Complex.coe_smul]
          rw [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
            ← Algebra.smul_def, ← hc]
        rw [hp, spectrum.map_polynomial_aeval] at hμ
        obtain ⟨z, hz, rfl⟩ := hμ
        dsimp only
        rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        obtain ⟨hz_im, hz_re_pos⟩ := hsp z hz
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
        have hz_le_M : z.re ≤ M := isMaxOn_iff.mp hz_max z hz
        have heval : (1 : ℂ) - (C : ℂ)⁻¹ * z = ((1 - C⁻¹ * z.re : ℝ) : ℂ) := by
          nth_rw 1 [hz_eq]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one,
            ← Complex.ofReal_sub]
        rw [← NNReal.coe_lt_coe, NNReal.coe_one, coe_nnNorm, heval, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        have hdiv_pos : 0 < C⁻¹ * z.re := mul_pos (inv_pos.mpr hC_pos) hz_re_pos
        have hdiv_lt : C⁻¹ * z.re < 1 := (inv_mul_lt_one₀ hC_pos).mpr (by linarith)
        constructor <;> linarith
      simpa using spectrum.spectralRadius_lt_of_forall_lt (r := 1) h fun μ hμ ↦
        ENNReal.coe_lt_coe.mpr (hspec_lt μ hμ)
    set w : A := √C • fordSqrt h
    have hw_sa : IsSelfAdjoint w := by
      rw [IsSelfAdjoint, star_smul, star_trivial, (isSelfAdjoint_fordSqrt hh_sa).star_eq]
    have hw_unit : IsUnit w := by
      have hw_c : w = ((√C : ℝ) : ℂ) • fordSqrt h := (Complex.coe_smul _ _).symm
      rw [hw_c]
      have hsqrt_ne : ((√C : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hC_pos).ne'
      exact (isUnit_fordSqrt hr_lt).smul (Units.mk0 _ hsqrt_ne)
    have hw_sq : w * w = H := by
      calc w * w = (√C * √C) • (fordSqrt h * fordSqrt h) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = C • (1 - h) := by rw [Real.mul_self_sqrt hC_pos.le, fordSqrt_mul_self hr_lt]
        _ = C • (C⁻¹ • H) := by simp [h]
        _ = H := by rw [smul_smul, mul_inv_cancel₀ hC_pos.ne', one_smul]
    refine ⟨w, hw_sa, hw_unit, hw_sq, by rw [hw_sa.star_eq, hw_sq], fun y hy ↦ ?_⟩
    have hhy : Commute h y := (Commute.one_left y).sub_left (hy.smul_left C⁻¹)
    exact (commute_fordSqrt_of_commute hhy).smul_left √C
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, IsSelfAdjoint.zero A, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _,
      fun y _ ↦ Commute.zero_left y⟩
    rw [Subsingleton.elim (0 : A) 1]
    exact isUnit_one

end FordSqrtStarBanach

end StarAlgebra
