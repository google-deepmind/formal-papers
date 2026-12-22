/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Analysis.Normed.Operator.Mul

import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Weighted Discrete Semigroup Convolution Algebras $\ell^1(S, \omega)$

This module constructs the Beurling / weighted discrete semigroup Banach algebra
`DiscreteConvolution.WeightedSemigroupAlgebra 𝕜 ω hω` on an arbitrary multiplicative semigroup `S`
(without requiring an identity element, cancellation, or commutativity) over a complete
nontrivially normed field `𝕜`, with respect to a positive submultiplicative weight
`ω : S → ℝ` (`DiscreteConvolution.IsSemigroupWeight ω`).

Wrapping `SequenceSpace.WeightedLp 1 ω hω.pos 𝕜` via `toConv` and `ofConv` prevents instance
collisions with pointwise operations while inheriting the weighted Banach space structure,
coordinatewise point masses, and completeness. Partitioning `S × S` into multiplication fibers
yields fiberwise summability, weighted $\ell^1$ submultiplicativity `‖a * b‖ ≤ ‖a‖ * ‖b‖`,
associativity, point-mass multiplication `single s c₁ * single t c₂ = single (s * t) (c₁ * c₂)`,
dense finite-support approximation, weight-domination homomorphisms `incl`, faithfulness under
right cancellation `[IsRightCancelMul S]`, and an operator-norm characterization of
`RegularNormedAlgebra 𝕜`.

## Main declarations

* `DiscreteConvolution.IsSemigroupWeight`, `DiscreteConvolution.isSemigroupWeight_def`,
  `DiscreteConvolution.isSemigroupWeight_iff`: positive submultiplicative weights on a semigroup.
* `DiscreteConvolution.WeightedSemigroupAlgebra`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.linearIsometryEquiv`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.single`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.hasSum_single`: Banach space carrier, isometric
  identification with `SequenceSpace.WeightedLp 1 ω hω.pos 𝕜`, point masses, and $\ell^1$ sum.
* `DiscreteConvolution.WeightedSemigroupAlgebra.instNonUnitalNormedRing`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.instNormedSpace`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.instNonUnitalNormedCommRing`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.norm_mul_le`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.single_mul_single`: non-unital Banach convolution
  algebra structure on arbitrary semigroups.
* `DiscreteConvolution.WeightedSemigroupAlgebra.ofFinsupp`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.denseRange_ofFinsupp`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.incl`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.mul_right_eq_zero_imp`,
  `DiscreteConvolution.regularNormedAlgebra_iff_opNorm_mul_eq_norm`: finite-support density,
  weight inclusions, right-cancellative faithfulness, and regular norm characterization.
* `DiscreteConvolution.WeightedSemigroupAlgebra.expNegWeight`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.expNegWeight_isSemigroupWeight`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.expNeg_witness_norm_mul_lt`,
  `DiscreteConvolution.WeightedSemigroupAlgebra.constOne_witness_norm_mul_lt`: concrete positive
  and sharpness witnesses on `Multiplicative ℕ+`.

## References

* H. G. Dales, *Banach Algebras and Automatic Continuity*, London Mathematical Society Monographs,
  Oxford University Press, 2000, p. 159.
* H. V. Dedania, J. G. Patel, *The Operator Norm on Weighted Discrete Semigroup Algebras
  $\ell^1(S, \omega)$*, arXiv:2103.14478 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace DiscreteConvolution

/-! ### Semigroup weights -/

/-- A positive real-valued function `ω : S → ℝ` on a multiplicative type `S` is a
*semigroup weight* if `0 < ω s` for all `s` and `ω (s * t) ≤ ω s * ω t` for all `s, t`. -/
def IsSemigroupWeight {S : Type*} [Mul S] (ω : S → ℝ) : Prop :=
  (∀ s, 0 < ω s) ∧ ∀ s t, ω (s * t) ≤ ω s * ω t

/-- Definitional equality for `IsSemigroupWeight`. -/
theorem isSemigroupWeight_def {S : Type*} [Mul S] (ω : S → ℝ) :
    IsSemigroupWeight ω = ((∀ s, 0 < ω s) ∧ ∀ s t, ω (s * t) ≤ ω s * ω t) :=
  rfl

/-- Unfolding characterization of `IsSemigroupWeight`. -/
@[simp, grind =]
theorem isSemigroupWeight_iff {S : Type*} [Mul S] {ω : S → ℝ} :
    IsSemigroupWeight ω ↔ (∀ s, 0 < ω s) ∧ ∀ s t, ω (s * t) ≤ ω s * ω t :=
  Iff.rfl

namespace IsSemigroupWeight

/-- Positivity of a semigroup weight at every point. -/
theorem pos {S : Type*} [Mul S] {ω : S → ℝ} (hω : IsSemigroupWeight ω) (s : S) : 0 < ω s :=
  hω.1 s

/-- Submultiplicativity of a semigroup weight. -/
theorem mul_le {S : Type*} [Mul S] {ω : S → ℝ} (hω : IsSemigroupWeight ω) (s t : S) :
    ω (s * t) ≤ ω s * ω t :=
  hω.2 s t

/-- A constant `c ≥ 1` defines a semigroup weight on any multiplicative type `S`. -/
theorem const (S : Type*) [Mul S] {c : ℝ} (hc : 1 ≤ c) :
    IsSemigroupWeight (fun _ : S ↦ c) :=
  ⟨fun _ ↦ zero_lt_one.trans_le hc, fun _ _ ↦ le_mul_of_one_le_right (zero_le_one.trans hc) hc⟩

/-- The constant unit weight `s ↦ 1` is a semigroup weight. -/
theorem one (S : Type*) [Mul S] : IsSemigroupWeight (fun _ : S ↦ (1 : ℝ)) :=
  const S le_rfl

end IsSemigroupWeight

/-! ### Weighted $\ell^1$ semigroup carrier and Banach space structure -/

/-- The weighted discrete semigroup algebra $\ell^1(S, \omega)$ over a nontrivially normed field
`𝕜`, wrapping `SequenceSpace.WeightedLp 1 ω hω.pos 𝕜` via `toConv` and `ofConv`. -/
@[ext]
structure WeightedSemigroupAlgebra (𝕜 : Type*) {S : Type*} [NontriviallyNormedField 𝕜]
    [Mul S] (ω : S → ℝ) (hω : IsSemigroupWeight ω) where
  /-- Regard a weighted $\ell^1$ family on `S` as an element of the convolution algebra. -/
  toConv ::
  /-- The underlying weighted $\ell^1$ family of an element of the convolution algebra. -/
  ofConv : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜

namespace WeightedSemigroupAlgebra

section BanachSpace

variable {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [Mul S] {ω : S → ℝ}
  {hω : IsSemigroupWeight ω}

/-- Unwrapping `toConv f` recovers `f`. -/
@[simp]
theorem ofConv_toConv (f : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) :
    (toConv f : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv = f :=
  rfl

/-- Wrapping `a.ofConv` via `toConv` recovers `a`. -/
@[simp]
theorem toConv_ofConv (a : WeightedSemigroupAlgebra 𝕜 ω hω) : toConv a.ofConv = a :=
  rfl

/-- `ofConv` is injective on `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
theorem ofConv_injective :
    Function.Injective (ofConv : WeightedSemigroupAlgebra 𝕜 ω hω →
      SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) :=
  fun _ _ ↦ WeightedSemigroupAlgebra.ext

variable (𝕜 ω hω) in
/-- Equivalence between `WeightedSemigroupAlgebra 𝕜 ω hω` and
`SequenceSpace.WeightedLp 1 ω hω.pos 𝕜`. -/
def equiv : WeightedSemigroupAlgebra 𝕜 ω hω ≃ SequenceSpace.WeightedLp 1 ω hω.pos 𝕜 :=
  ⟨ofConv, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `equiv` is `ofConv`. -/
@[simp]
theorem equiv_apply (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    equiv 𝕜 ω hω a = a.ofConv :=
  rfl

/-- Inverse evaluation of `equiv` is `toConv`. -/
@[simp]
theorem equiv_symm_apply (f : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) :
    (equiv 𝕜 ω hω).symm f = toConv f :=
  rfl

/-- Additive commutative group structure on `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
instance instAddCommGroup : AddCommGroup (WeightedSemigroupAlgebra 𝕜 ω hω) :=
  (equiv 𝕜 ω hω).addCommGroup

variable (𝕜 ω hω) in
/-- Additive equivalence between `WeightedSemigroupAlgebra 𝕜 ω hω` and `WeightedLp`. -/
def addEquiv : WeightedSemigroupAlgebra 𝕜 ω hω ≃+ SequenceSpace.WeightedLp 1 ω hω.pos 𝕜 :=
  { equiv 𝕜 ω hω with map_add' _ _ := rfl }

/-- Forward evaluation of `addEquiv` is `ofConv`. -/
@[simp]
theorem addEquiv_apply (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    addEquiv 𝕜 ω hω a = a.ofConv :=
  rfl

/-- Inverse evaluation of `addEquiv` is `toConv`. -/
@[simp]
theorem addEquiv_symm_apply (f : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) :
    (addEquiv 𝕜 ω hω).symm f = toConv f :=
  rfl

/-- Scalar module structure on `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
instance instModule : Module 𝕜 (WeightedSemigroupAlgebra 𝕜 ω hω) :=
  (addEquiv 𝕜 ω hω).module 𝕜

/-- Every coordinate of `0 : WeightedSemigroupAlgebra 𝕜 ω hω` is `0`. -/
@[simp]
theorem ofConv_zero_apply (s : S) : (0 : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv s = 0 :=
  rfl

/-- Addition acts coordinatewise on `ofConv`. -/
@[simp]
theorem ofConv_add_apply (a b : WeightedSemigroupAlgebra 𝕜 ω hω) (s : S) :
    (a + b).ofConv s = a.ofConv s + b.ofConv s :=
  rfl

/-- Negation acts coordinatewise on `ofConv`. -/
@[simp]
theorem ofConv_neg_apply (a : WeightedSemigroupAlgebra 𝕜 ω hω) (s : S) :
    (-a).ofConv s = -a.ofConv s :=
  rfl

/-- Subtraction acts coordinatewise on `ofConv`. -/
@[simp]
theorem ofConv_sub_apply (a b : WeightedSemigroupAlgebra 𝕜 ω hω) (s : S) :
    (a - b).ofConv s = a.ofConv s - b.ofConv s :=
  rfl

/-- Scalar multiplication acts coordinatewise on `ofConv`. -/
@[simp]
theorem ofConv_smul_apply (c : 𝕜) (a : WeightedSemigroupAlgebra 𝕜 ω hω) (s : S) :
    (c • a).ofConv s = c * a.ofConv s :=
  rfl

/-- Finite sums act coordinatewise on `ofConv`. -/
@[simp]
theorem ofConv_sum_apply {ι : Type*} (u : Finset ι)
    (f : ι → WeightedSemigroupAlgebra 𝕜 ω hω) (s : S) :
    (∑ i ∈ u, f i).ofConv s = ∑ i ∈ u, (f i).ofConv s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih => simp [Finset.sum_insert hi, ih]

variable (𝕜 ω hω) in
/-- Linear equivalence between `WeightedSemigroupAlgebra 𝕜 ω hω` and `WeightedLp`. -/
def linearEquiv : WeightedSemigroupAlgebra 𝕜 ω hω ≃ₗ[𝕜] SequenceSpace.WeightedLp 1 ω hω.pos 𝕜 :=
  { addEquiv 𝕜 ω hω with map_smul' _ _ := rfl }

/-- Forward evaluation of `linearEquiv` is `ofConv`. -/
@[simp]
theorem linearEquiv_apply (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    linearEquiv 𝕜 ω hω a = a.ofConv :=
  rfl

/-- Inverse evaluation of `linearEquiv` is `toConv`. -/
@[simp]
theorem linearEquiv_symm_apply (f : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) :
    (linearEquiv 𝕜 ω hω).symm f = toConv f :=
  rfl

/-- Normed additive commutative group structure on `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedSemigroupAlgebra 𝕜 ω hω) :=
  NormedAddCommGroup.induced _ _
    (linearEquiv 𝕜 ω hω : WeightedSemigroupAlgebra 𝕜 ω hω ≃ₗ[𝕜] _)
    (linearEquiv 𝕜 ω hω).injective

/-- Normed vector space structure on `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
instance instNormedSpace : NormedSpace 𝕜 (WeightedSemigroupAlgebra 𝕜 ω hω) :=
  NormedSpace.induced 𝕜 _ _ (linearEquiv 𝕜 ω hω : WeightedSemigroupAlgebra 𝕜 ω hω ≃ₗ[𝕜] _)

/-- Definitional norm formula `‖a‖ = ‖a.ofConv‖`. -/
theorem norm_def (a : WeightedSemigroupAlgebra 𝕜 ω hω) : ‖a‖ = ‖a.ofConv‖ :=
  rfl

/-- The norm of `a.ofConv` equals `‖a‖`. -/
@[simp]
theorem norm_ofConv (a : WeightedSemigroupAlgebra 𝕜 ω hω) : ‖a.ofConv‖ = ‖a‖ :=
  rfl

/-- The norm of `toConv f` equals `‖f‖`. -/
@[simp]
theorem norm_toConv (f : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) :
    ‖(toConv f : WeightedSemigroupAlgebra 𝕜 ω hω)‖ = ‖f‖ :=
  rfl

variable (𝕜 ω hω) in
/-- Linear isometric equivalence between `WeightedSemigroupAlgebra 𝕜 ω hω` and `WeightedLp`. -/
def linearIsometryEquiv :
    WeightedSemigroupAlgebra 𝕜 ω hω ≃ₗᵢ[𝕜] SequenceSpace.WeightedLp 1 ω hω.pos 𝕜 :=
  { linearEquiv 𝕜 ω hω with norm_map' := norm_ofConv }

/-- Forward evaluation of `linearIsometryEquiv` is `ofConv`. -/
@[simp]
theorem linearIsometryEquiv_apply (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    linearIsometryEquiv 𝕜 ω hω a = a.ofConv :=
  rfl

/-- Inverse evaluation of `linearIsometryEquiv` is `toConv`. -/
@[simp]
theorem linearIsometryEquiv_symm_apply (f : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) :
    (linearIsometryEquiv 𝕜 ω hω).symm f = toConv f :=
  rfl

/-- Completeness of `WeightedSemigroupAlgebra 𝕜 ω hω` when `𝕜` is complete. -/
instance instCompleteSpace [CompleteSpace 𝕜] :
    CompleteSpace (WeightedSemigroupAlgebra 𝕜 ω hω) :=
  (linearIsometryEquiv 𝕜 ω hω).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Construct an element of `WeightedSemigroupAlgebra 𝕜 ω hω` from a family `f : S → 𝕜`
with summable weighted norms `ω s * ‖f s‖`. -/
def ofSummable (f : S → 𝕜) (hf : Summable fun s ↦ ω s * ‖f s‖) :
    WeightedSemigroupAlgebra 𝕜 ω hω :=
  toConv (SequenceSpace.WeightedLp.ofSummableOne f hf)

/-- Coordinate evaluation of `ofSummable`. -/
@[simp]
theorem ofConv_ofSummable_apply (f : S → 𝕜) (hf : Summable fun s ↦ ω s * ‖f s‖) (s : S) :
    (ofSummable (hω := hω) f hf : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv s = f s :=
  rfl

/-- Unconditional weighted $\ell^1$ sum formula for the norm. -/
theorem hasSum_norm (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    HasSum (fun s : S ↦ ω s * ‖a.ofConv s‖) ‖a‖ :=
  SequenceSpace.WeightedLp.hasSum_mul_norm_one a.ofConv

/-- The norm of `a` equals `∑' s : S, ω s * ‖a.ofConv s‖`. -/
theorem tsum_mul_norm_ofConv (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    (∑' s : S, ω s * ‖a.ofConv s‖) = ‖a‖ :=
  (hasSum_norm a).tsum_eq

/-- The weighted coordinate norms `s ↦ ω s * ‖a.ofConv s‖` are summable. -/
theorem summable_mul_norm_ofConv (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    Summable fun s : S ↦ ω s * ‖a.ofConv s‖ :=
  (hasSum_norm a).summable

/-- Every weighted coordinate norm `ω s * ‖a.ofConv s‖` is at most `‖a‖`. -/
theorem mul_norm_ofConv_apply_le (a : WeightedSemigroupAlgebra 𝕜 ω hω) (s : S) :
    ω s * ‖a.ofConv s‖ ≤ ‖a‖ :=
  SequenceSpace.WeightedLp.norm_mul_apply_le_norm one_ne_zero a.ofConv s

/-- The point-mass element `c δ_s` in `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
def single (s : S) (c : 𝕜) : WeightedSemigroupAlgebra 𝕜 ω hω :=
  let := Classical.decEq S
  toConv (SequenceSpace.WeightedLp.single 1 s c)

/-- Under `[DecidableEq S]`, `single s c` equals `toConv (WeightedLp.single 1 s c)`. -/
theorem single_def [DecidableEq S] (s : S) (c : 𝕜) :
    (single s c : WeightedSemigroupAlgebra 𝕜 ω hω) =
      toConv (SequenceSpace.WeightedLp.single 1 s c) := by
  ext t
  simp only [single, ofConv_toConv, SequenceSpace.WeightedLp.single_apply, Pi.single_apply]
  congr 1

/-- Under `[DecidableEq S]`, `(single s c).ofConv` equals `WeightedLp.single 1 s c`. -/
@[simp]
theorem ofConv_single [DecidableEq S] (s : S) (c : 𝕜) :
    (single s c : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv =
      SequenceSpace.WeightedLp.single 1 s c := by
  rw [single_def, ofConv_toConv]

/-- Under `[DecidableEq S]`, coordinate evaluation of `single s c`. -/
theorem ofConv_single_apply [DecidableEq S] (s t : S) (c : 𝕜) :
    (single s c : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv t = (Pi.single s c : S → 𝕜) t := by
  rw [ofConv_single, SequenceSpace.WeightedLp.single_apply]

/-- The `s`-coordinate of `single s c` is `c`. -/
@[simp]
theorem ofConv_single_self (s : S) (c : 𝕜) :
    (single s c : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv s = c := by
  classical simp

/-- Every coordinate of `single s c` at `t ≠ s` vanishes. -/
theorem ofConv_single_of_ne {s t : S} (c : 𝕜) (hne : t ≠ s) :
    (single s c : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv t = 0 := by
  classical rw [ofConv_single_apply, Pi.single_eq_of_ne hne]

/-- The point mass with coefficient `0` is `0`. -/
@[simp]
theorem single_zero (s : S) : (single s (0 : 𝕜) : WeightedSemigroupAlgebra 𝕜 ω hω) = 0 := by
  ext t
  by_cases hts : t = s
  · subst hts; simp
  · simp [ofConv_single_of_ne _ hts]

/-- Point masses at the same index add in their coefficient. -/
@[simp]
theorem single_add (s : S) (c₁ c₂ : 𝕜) :
    (single s (c₁ + c₂) : WeightedSemigroupAlgebra 𝕜 ω hω) = single s c₁ + single s c₂ := by
  ext t
  by_cases hts : t = s
  · subst hts; simp
  · simp [ofConv_single_of_ne _ hts]

/-- Negating the coefficient of a point mass negates the point mass. -/
@[simp]
theorem single_neg (s : S) (c : 𝕜) :
    (single s (-c) : WeightedSemigroupAlgebra 𝕜 ω hω) = -single s c := by
  ext t
  by_cases hts : t = s
  · subst hts; simp
  · simp [ofConv_single_of_ne _ hts]

/-- Point masses at the same index subtract in their coefficient. -/
@[simp]
theorem single_sub (s : S) (c₁ c₂ : 𝕜) :
    (single s (c₁ - c₂) : WeightedSemigroupAlgebra 𝕜 ω hω) = single s c₁ - single s c₂ := by
  rw [sub_eq_add_neg, single_add, single_neg, ← sub_eq_add_neg]

/-- Scaling the coefficient of a point mass pulls out as scalar multiplication. -/
@[simp]
theorem single_smul (s : S) (r c : 𝕜) :
    (single s (r * c) : WeightedSemigroupAlgebra 𝕜 ω hω) = r • single s c := by
  ext t
  rw [ofConv_smul_apply]
  by_cases hts : t = s
  · subst hts; simp
  · simp [ofConv_single_of_ne _ hts]

/-- The weighted $\ell^1$ norm of `single s c` is `ω s * ‖c‖`. -/
@[simp]
theorem norm_single (s : S) (c : 𝕜) :
    ‖(single s c : WeightedSemigroupAlgebra 𝕜 ω hω)‖ = ω s * ‖c‖ := by
  classical rw [norm_def, ofConv_single, SequenceSpace.WeightedLp.norm_single zero_lt_one]

/-- Norm of a finite linear combination of point masses over a `Finset`. -/
theorem norm_sum_single (u : Finset S) (c : S → 𝕜) :
    ‖∑ s ∈ u, (single s (c s) : WeightedSemigroupAlgebra 𝕜 ω hω)‖ =
      ∑ s ∈ u, ω s * ‖c s‖ := by
  classical
  rw [← tsum_mul_norm_ofConv]
  have hout : ∀ t ∉ u,
      ω t * ‖(∑ s ∈ u, (single s (c s) : WeightedSemigroupAlgebra 𝕜 ω hω)).ofConv t‖ = 0 := by
    intro t ht
    rw [ofConv_sum_apply,
      Finset.sum_eq_zero (fun s hs ↦ ofConv_single_of_ne _ (fun h ↦ ht (by rw [h]; exact hs))),
      norm_zero, mul_zero]
  rw [tsum_eq_sum hout]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [ofConv_sum_apply, Finset.sum_eq_single t]
  · simp
  · intro s _ hst; exact ofConv_single_of_ne _ hst.symm
  · intro h; exact absurd ht h

/-- Every element of `WeightedSemigroupAlgebra 𝕜 ω hω` is the unconditional norm-convergent sum
of its point masses. -/
theorem hasSum_single (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    HasSum (fun s : S ↦ (single s (a.ofConv s) : WeightedSemigroupAlgebra 𝕜 ω hω)) a := by
  classical
  let e1 := (linearIsometryEquiv 𝕜 ω hω).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let e2 := (SequenceSpace.WeightedLp.toLpEquiv 𝕜 (p := 1) (w := ω) (hw := hω.pos)
    (X := 𝕜)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 := (lp.hasSum_single (p := 1) ENNReal.one_ne_top a.ofConv.toLp).mapL (e1.comp e2)
  refine h1.congr_fun fun s ↦ ?_
  ext t
  change ((SequenceSpace.WeightedLp.mk (lp.single
    (E := fun i ↦ SequenceSpace.ScaledNorm (ω i) (hω.pos i) 𝕜)
    1 s (a.ofConv.toLp s)) : SequenceSpace.WeightedLp 1 ω hω.pos 𝕜) t) =
      (single s (a.ofConv s)).ofConv t
  rw [ofConv_single_apply]
  by_cases hts : t = s
  · subst hts
    rw [Pi.single_eq_same]
    change (lp.single (E := fun i ↦ SequenceSpace.ScaledNorm (ω i) (hω.pos i) 𝕜)
      1 t (a.ofConv.toLp t) t).val = a.ofConv t
    rw [lp.single_apply, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hts]
    change (lp.single (E := fun i ↦ SequenceSpace.ScaledNorm (ω i) (hω.pos i) 𝕜)
      1 s (a.ofConv.toLp s) t).val = 0
    rw [lp.single_apply, Pi.single_eq_of_ne hts, SequenceSpace.ScaledNorm.val_zero]

/-- Whenever `S` is nonempty, `WeightedSemigroupAlgebra 𝕜 ω hω` is nontrivial. -/
instance instNontrivial [Nonempty S] : Nontrivial (WeightedSemigroupAlgebra 𝕜 ω hω) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  refine ⟨⟨single s 1, 0, fun h ↦ one_ne_zero (α := 𝕜) ?_⟩⟩
  simpa using congrArg (fun a : WeightedSemigroupAlgebra 𝕜 ω hω ↦ a.ofConv s) h

end BanachSpace

/-! ### Semigroup convolution algebra structure -/

section SemigroupMul

variable {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [Semigroup S] {ω : S → ℝ}
  {hω : IsSemigroupWeight ω}

private theorem hasSum_weighted_norm_pair (a b : WeightedSemigroupAlgebra 𝕜 ω hω) :
    HasSum (fun p : S × S ↦ (ω p.1 * ‖a.ofConv p.1‖) * (ω p.2 * ‖b.ofConv p.2‖))
      (‖a‖ * ‖b‖) :=
  (hasSum_norm a).mul (hasSum_norm b)
    ((summable_mul_norm_ofConv a).mul_of_nonneg (summable_mul_norm_ofConv b)
      (fun _ ↦ mul_nonneg (hω.pos _).le (norm_nonneg _))
      (fun _ ↦ mul_nonneg (hω.pos _).le (norm_nonneg _)))

private lemma mul_norm_fiber_le (a b : WeightedSemigroupAlgebra 𝕜 ω hω) {m : S}
    (p : {p : S × S // p.1 * p.2 = m}) :
    ω m * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ ≤
      (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖) := by
  have hp : ω m = ω (p.val.1 * p.val.2) := congrArg ω p.property.symm
  rw [norm_mul, hp]
  calc ω (p.val.1 * p.val.2) * (‖a.ofConv p.val.1‖ * ‖b.ofConv p.val.2‖)
      ≤ (ω p.val.1 * ω p.val.2) * (‖a.ofConv p.val.1‖ * ‖b.ofConv p.val.2‖) :=
        mul_le_mul_of_nonneg_right (hω.mul_le p.val.1 p.val.2) (by positivity)
    _ = (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖) := by ring

private theorem hasSum_tsum_weighted_norm_fiber (a b : WeightedSemigroupAlgebra 𝕜 ω hω) :
    HasSum
      (fun m : S ↦ ∑' p : {p : S × S // p.1 * p.2 = m},
        (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖))
      (‖a‖ * ‖b‖) :=
  (hasSum_weighted_norm_pair a b).tsum_fiberwise (fun p : S × S ↦ p.1 * p.2)

/-- On every multiplication fiber `{p : S × S // p.1 * p.2 = m}`, the product norms
`‖a.ofConv p.1.1 * b.ofConv p.1.2‖` are summable. -/
theorem summable_norm_ofConv_mul_fiber (a b : WeightedSemigroupAlgebra 𝕜 ω hω) (m : S) :
    Summable fun p : {p : S × S // p.1 * p.2 = m} ↦ ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ := by
  have hsub : Summable fun p : {p : S × S // p.1 * p.2 = m} ↦
      (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖) :=
    (hasSum_weighted_norm_pair a b).summable.subtype (fun p : S × S ↦ p.1 * p.2 = m)
  have hmul : Summable fun p : {p : S × S // p.1 * p.2 = m} ↦
      ω m * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hω.pos m).le (norm_nonneg _))
      (fun p ↦ mul_norm_fiber_le a b p) hsub
  simpa only [inv_mul_cancel_left₀ (hω.pos m).ne'] using hmul.mul_left (ω m)⁻¹

private theorem memℓp_conv (a b : WeightedSemigroupAlgebra 𝕜 ω hω) :
    Memℓp
      (fun m : S ↦
        ω m * ‖∑' p : {p : S × S // p.1 * p.2 = m}, a.ofConv p.val.1 * b.ofConv p.val.2‖) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg
    (mul_nonneg (hω.pos _).le (norm_nonneg _))]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hω.pos _).le (norm_nonneg _))
    (fun m ↦ ?_) (hasSum_tsum_weighted_norm_fiber a b).summable
  calc ω m * ‖∑' p : {p : S × S // p.1 * p.2 = m}, a.ofConv p.val.1 * b.ofConv p.val.2‖
      ≤ ω m * ∑' p : {p : S × S // p.1 * p.2 = m}, ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ :=
        mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_fiber a b m)) (hω.pos m).le
    _ = ∑' p : {p : S × S // p.1 * p.2 = m}, ω m * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ :=
        tsum_mul_left.symm
    _ ≤ ∑' p : {p : S × S // p.1 * p.2 = m},
          (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖) := by
        have hmul : Summable fun p : {p : S × S // p.1 * p.2 = m} ↦
            ω m * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ :=
          (summable_norm_ofConv_mul_fiber a b m).mul_left (ω m)
        have hsub : Summable fun p : {p : S × S // p.1 * p.2 = m} ↦
            (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖) :=
          (hasSum_weighted_norm_pair a b).summable.subtype (fun p : S × S ↦ p.1 * p.2 = m)
        exact hmul.tsum_le_tsum (fun p ↦ mul_norm_fiber_le a b p) hsub

/-- Discrete weighted semigroup convolution on `WeightedSemigroupAlgebra 𝕜 ω hω`:
`(a * b).ofConv m = ∑' p : {p : S × S // p.1 * p.2 = m}, a.ofConv p.1.1 * b.ofConv p.1.2`. -/
instance instMul : Mul (WeightedSemigroupAlgebra 𝕜 ω hω) where
  mul a b :=
    toConv (SequenceSpace.WeightedLp.ofMemℓp
      (fun m ↦ ∑' p : {p : S × S // p.1 * p.2 = m}, a.ofConv p.val.1 * b.ofConv p.val.2)
      (by exact memℓp_conv a b))

/-- Coordinatewise semigroup convolution formula for `(a * b).ofConv m`. -/
@[simp, grind =]
theorem ofConv_mul_apply (a b : WeightedSemigroupAlgebra 𝕜 ω hω) (m : S) :
    (a * b).ofConv m =
      ∑' p : {p : S × S // p.1 * p.2 = m}, a.ofConv p.val.1 * b.ofConv p.val.2 :=
  rfl

/-- Submultiplicativity of the weighted $\ell^1$ norm under convolution:
`‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : WeightedSemigroupAlgebra 𝕜 ω hω) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  refine hasSum_le (fun m ↦ ?_) (hasSum_norm (a * b)) (hasSum_tsum_weighted_norm_fiber a b)
  rw [ofConv_mul_apply]
  have hmul : Summable fun p : {p : S × S // p.1 * p.2 = m} ↦
      ω m * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ :=
    (summable_norm_ofConv_mul_fiber a b m).mul_left (ω m)
  have hsub : Summable fun p : {p : S × S // p.1 * p.2 = m} ↦
      (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖) :=
    (hasSum_weighted_norm_pair a b).summable.subtype (fun p : S × S ↦ p.1 * p.2 = m)
  calc ω m * ‖∑' p : {p : S × S // p.1 * p.2 = m}, a.ofConv p.val.1 * b.ofConv p.val.2‖
      ≤ ω m * ∑' p : {p : S × S // p.1 * p.2 = m}, ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ :=
        mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_fiber a b m)) (hω.pos m).le
    _ = ∑' p : {p : S × S // p.1 * p.2 = m}, ω m * ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ :=
        tsum_mul_left.symm
    _ ≤ ∑' p : {p : S × S // p.1 * p.2 = m},
          (ω p.val.1 * ‖a.ofConv p.val.1‖) * (ω p.val.2 * ‖b.ofConv p.val.2‖) :=
        hmul.tsum_le_tsum (fun p ↦ mul_norm_fiber_le a b p) hsub

/-- Convolution product of two point masses on any semigroup `S`:
`single s₁ c₁ * single s₂ c₂ = single (s₁ * s₂) (c₁ * c₂)`. -/
@[simp]
theorem single_mul_single (s₁ s₂ : S) (c₁ c₂ : 𝕜) :
    (single s₁ c₁ : WeightedSemigroupAlgebra 𝕜 ω hω) * single s₂ c₂ =
      single (s₁ * s₂) (c₁ * c₂) := by
  ext m
  rw [ofConv_mul_apply]
  by_cases hm : m = s₁ * s₂
  · subst hm
    rw [tsum_eq_single (⟨(s₁, s₂), rfl⟩ : {p : S × S // p.1 * p.2 = s₁ * s₂})]
    · simp
    · rintro ⟨⟨x, y⟩, hxy⟩ hne
      by_cases hx : x = s₁
      · subst hx
        have hy : y ≠ s₂ := fun hy ↦ hne (Subtype.ext (Prod.ext rfl hy))
        rw [ofConv_single_of_ne c₂ hy, mul_zero]
      · rw [ofConv_single_of_ne c₁ hx, zero_mul]
  · rw [ofConv_single_of_ne (c₁ * c₂) hm]
    refine (tsum_congr fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_).trans tsum_zero
    by_cases hx : x = s₁
    · subst hx
      have hy : y ≠ s₂ := fun hy ↦ hm (by rw [← hxy, hy])
      rw [ofConv_single_of_ne c₂ hy, mul_zero]
    · rw [ofConv_single_of_ne c₁ hx, zero_mul]

/-- Right multiplication by a point mass `single t c`: fiberwise coordinate formula. -/
theorem mul_single_ofConv_apply (a : WeightedSemigroupAlgebra 𝕜 ω hω) (t : S) (c : 𝕜)
    (m : S) :
    (a * single t c).ofConv m = ∑' s : {s : S // s * t = m}, a.ofConv s.val * c := by
  rw [ofConv_mul_apply]
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun s ↦ (⟨(s.val.val, t), s.val.property⟩ : {p : S × S // p.1 * p.2 = m})) ?_ ?_ ?_
  · intro s₁ s₂ h
    exact Subtype.ext (Subtype.ext (congrArg (fun r : {p : S × S // p.1 * p.2 = m} ↦ r.val.1) h))
  · intro p hp
    have hpt : p.val.2 = t := by
      by_contra hne
      apply hp
      dsimp only
      rw [ofConv_single_of_ne c hne, mul_zero]
    have hmem : (⟨p.val.1, by simpa [hpt] using p.property⟩ : {s : S // s * t = m}) ∈
        Function.support (fun s : {s : S // s * t = m} ↦ a.ofConv s.val * c) := by
      rw [Function.mem_support]
      intro h0
      apply hp
      change a.ofConv p.val.1 * (single t c).ofConv p.val.2 = 0
      rw [hpt, ofConv_single_self, h0]
    exact ⟨⟨⟨p.val.1, by simpa [hpt] using p.property⟩, hmem⟩, Subtype.ext (Prod.ext rfl hpt.symm)⟩
  · intro s
    simp

/-- Left multiplication by a point mass `single t c`: fiberwise coordinate formula. -/
theorem single_mul_ofConv_apply (t : S) (c : 𝕜) (a : WeightedSemigroupAlgebra 𝕜 ω hω)
    (m : S) :
    (single t c * a).ofConv m = ∑' s : {s : S // t * s = m}, c * a.ofConv s.val := by
  rw [ofConv_mul_apply]
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun s ↦ (⟨(t, s.val.val), s.val.property⟩ : {p : S × S // p.1 * p.2 = m})) ?_ ?_ ?_
  · intro s₁ s₂ h
    exact Subtype.ext (Subtype.ext (congrArg (fun r : {p : S × S // p.1 * p.2 = m} ↦ r.val.2) h))
  · intro p hp
    have hpt : p.val.1 = t := by
      by_contra hne
      apply hp
      dsimp only
      rw [ofConv_single_of_ne c hne, zero_mul]
    have hmem : (⟨p.val.2, by simpa [hpt] using p.property⟩ : {s : S // t * s = m}) ∈
        Function.support (fun s : {s : S // t * s = m} ↦ c * a.ofConv s.val) := by
      rw [Function.mem_support]
      intro h0
      apply hp
      change (single t c).ofConv p.val.1 * a.ofConv p.val.2 = 0
      rw [hpt, ofConv_single_self, h0]
    exact ⟨⟨⟨p.val.2, by simpa [hpt] using p.property⟩, hmem⟩, Subtype.ext (Prod.ext hpt.symm rfl)⟩
  · intro s
    simp

/-- When `S` is right cancellative, `(a * single t c).ofConv (s * t) = a.ofConv s * c`. -/
theorem mul_single_ofConv_apply_of_isRightCancelMul [IsRightCancelMul S]
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) (s t : S) (c : 𝕜) :
    (a * single t c).ofConv (s * t) = a.ofConv s * c := by
  rw [mul_single_ofConv_apply, tsum_eq_single ⟨s, rfl⟩]
  rintro ⟨u, hu⟩ hne
  exact absurd (Subtype.ext (mul_right_cancel hu)) hne

/-- For any semigroup `S`, `(a * single t c).ofConv m = 0` if `m` is not of the form `s * t`. -/
theorem mul_single_ofConv_apply_of_not_exists_mul
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) {t m : S} (c : 𝕜)
    (hm : ¬ ∃ s : S, s * t = m) :
    (a * single t c).ofConv m = 0 := by
  rw [mul_single_ofConv_apply]
  refine (tsum_congr fun ⟨s, hs⟩ ↦ False.elim (hm ⟨s, hs⟩)).trans tsum_zero

end SemigroupMul

section SemigroupConvolution

variable {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Semigroup S]
  {ω : S → ℝ} {hω : IsSemigroupWeight ω}

/-- For `a, b : WeightedSemigroupAlgebra 𝕜 ω hω` and `m : S`, the products
`a.ofConv p.1 * b.ofConv p.2` are summable over `{p : S × S // p.1 * p.2 = m}`. -/
theorem summable_ofConv_mul_fiber (a b : WeightedSemigroupAlgebra 𝕜 ω hω) (m : S) :
    Summable fun p : {p : S × S // p.1 * p.2 = m} ↦ a.ofConv p.val.1 * b.ofConv p.val.2 :=
  (summable_norm_ofConv_mul_fiber a b m).of_norm

private theorem summable_triple_fiber (a b c : WeightedSemigroupAlgebra 𝕜 ω hω) (m : S) :
    Summable fun t : {t : S × S × S // t.1 * t.2.1 * t.2.2 = m} ↦
      a.ofConv t.val.1 * b.ofConv t.val.2.1 * c.ofConv t.val.2.2 := by
  have hab : Summable fun p : S × S ↦
      (ω p.1 * ‖a.ofConv p.1‖) * (ω p.2 * ‖b.ofConv p.2‖) :=
    (hasSum_weighted_norm_pair a b).summable
  have habc : Summable fun q : (S × S) × S ↦
      ((ω q.1.1 * ‖a.ofConv q.1.1‖) * (ω q.1.2 * ‖b.ofConv q.1.2‖)) *
        (ω q.2 * ‖c.ofConv q.2‖) :=
    hab.mul_of_nonneg (summable_mul_norm_ofConv c)
      (fun _ ↦ mul_nonneg (mul_nonneg (hω.pos _).le (norm_nonneg _))
        (mul_nonneg (hω.pos _).le (norm_nonneg _)))
      (fun _ ↦ mul_nonneg (hω.pos _).le (norm_nonneg _))
  have htriple : Summable fun t : S × S × S ↦
      (ω t.1 * ‖a.ofConv t.1‖) * (ω t.2.1 * ‖b.ofConv t.2.1‖) *
        (ω t.2.2 * ‖c.ofConv t.2.2‖) := by
    simpa only [Function.comp_def, Equiv.prodAssoc_symm_apply] using
      (Equiv.prodAssoc S S S).symm.summable_iff.2 habc
  have hsub := htriple.subtype (fun t : S × S × S ↦ t.1 * t.2.1 * t.2.2 = m)
  have hmul : Summable fun t : {t : S × S × S // t.1 * t.2.1 * t.2.2 = m} ↦
      ω m * ‖a.ofConv t.val.1 * b.ofConv t.val.2.1 * c.ofConv t.val.2.2‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hω.pos m).le (norm_nonneg _))
      (fun t ↦ ?_) hsub
    have ht : ω m = ω (t.val.1 * t.val.2.1 * t.val.2.2) := congrArg ω t.property.symm
    rw [norm_mul, norm_mul, ht]
    have hω12 : ω (t.val.1 * t.val.2.1 * t.val.2.2) ≤ ω t.val.1 * ω t.val.2.1 * ω t.val.2.2 :=
      (hω.mul_le (t.val.1 * t.val.2.1) t.val.2.2).trans
        (mul_le_mul_of_nonneg_right (hω.mul_le t.val.1 t.val.2.1) (hω.pos _).le)
    have hnn : 0 ≤ ‖a.ofConv t.val.1‖ * ‖b.ofConv t.val.2.1‖ * ‖c.ofConv t.val.2.2‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    calc ω (t.val.1 * t.val.2.1 * t.val.2.2) *
          (‖a.ofConv t.val.1‖ * ‖b.ofConv t.val.2.1‖ * ‖c.ofConv t.val.2.2‖)
        ≤ (ω t.val.1 * ω t.val.2.1 * ω t.val.2.2) *
            (‖a.ofConv t.val.1‖ * ‖b.ofConv t.val.2.1‖ * ‖c.ofConv t.val.2.2‖) :=
          mul_le_mul_of_nonneg_right hω12 hnn
      _ = (ω t.val.1 * ‖a.ofConv t.val.1‖) * (ω t.val.2.1 * ‖b.ofConv t.val.2.1‖) *
            (ω t.val.2.2 * ‖c.ofConv t.val.2.2‖) := by ring
  have hnorm : Summable fun t : {t : S × S × S // t.1 * t.2.1 * t.2.2 = m} ↦
      ‖a.ofConv t.val.1 * b.ofConv t.val.2.1 * c.ofConv t.val.2.2‖ := by
    simpa only [inv_mul_cancel_left₀ (hω.pos m).ne'] using hmul.mul_left (ω m)⁻¹
  exact hnorm.of_norm

private def leftFiberEquiv (m : S) (q : {q : S × S // q.1 * q.2 = m}) :
    {p : S × S // p.1 * p.2 = q.val.1} ≃
      ((fun t : {t : S × S × S // t.1 * t.2.1 * t.2.2 = m} ↦
          (⟨(t.val.1 * t.val.2.1, t.val.2.2), t.property⟩ : {q : S × S // q.1 * q.2 =
            m})) ⁻¹' {q}) where
  toFun p := ⟨⟨(p.val.1, p.val.2, q.val.2), by rw [p.property, q.property]⟩,
    Subtype.ext (Prod.ext p.property rfl)⟩
  invFun t := ⟨(t.val.val.1, t.val.val.2.1), congrArg (fun r : {q : S × S // q.1 * q.2 =
    m} ↦ r.val.1) t.property⟩
  left_inv _ := rfl
  right_inv t := by
    have h2 : t.val.val.2.2 = q.val.2 :=
      congrArg (fun r : {q : S × S // q.1 * q.2 = m} ↦ r.val.2) t.property
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl h2.symm)))

private def rightFiberEquiv (m : S) (q : {q : S × S // q.1 * q.2 = m}) :
    {p : S × S // p.1 * p.2 = q.val.2} ≃
      ((fun t : {t : S × S × S // t.1 * t.2.1 * t.2.2 = m} ↦
          (⟨(t.val.1, t.val.2.1 * t.val.2.2), by rw [← mul_assoc]; exact t.property⟩ :
            {q : S × S // q.1 * q.2 = m})) ⁻¹' {q}) where
  toFun p :=
    ⟨⟨(q.val.1, p.val.1, p.val.2), by rw [mul_assoc, p.property, q.property]⟩,
      Subtype.ext (Prod.ext rfl p.property)⟩
  invFun t := ⟨(t.val.val.2.1, t.val.val.2.2), congrArg (fun r : {q : S × S // q.1 * q.2 =
    m} ↦ r.val.2) t.property⟩
  left_inv _ := rfl
  right_inv t := by
    have h1 : t.val.val.1 = q.val.1 :=
      congrArg (fun r : {q : S × S // q.1 * q.2 = m} ↦ r.val.1) t.property
    exact Subtype.ext (Subtype.ext (Prod.ext h1.symm rfl))

private theorem mul_assoc_aux (a b c : WeightedSemigroupAlgebra 𝕜 ω hω) :
    a * b * c = a * (b * c) := by
  ext m
  let T := {t : S × S × S // t.1 * t.2.1 * t.2.2 = m}
  let F : T → 𝕜 := fun t ↦ a.ofConv t.val.1 * b.ofConv t.val.2.1 * c.ofConv t.val.2.2
  have hF : Summable F := summable_triple_fiber a b c m
  let gL : T → {q : S × S // q.1 * q.2 = m} :=
    fun t ↦ ⟨(t.val.1 * t.val.2.1, t.val.2.2), t.property⟩
  let gR : T → {q : S × S // q.1 * q.2 = m} :=
    fun t ↦ ⟨(t.val.1, t.val.2.1 * t.val.2.2), by rw [← mul_assoc]; exact t.property⟩
  have hL : (∑' t : T, F t) = (a * b * c).ofConv m := by
    refine (hF.hasSum.tsum_fiberwise gL).tsum_eq.symm.trans (tsum_congr fun q ↦ ?_)
    refine ((leftFiberEquiv m q).tsum_eq fun t ↦ F t.val).symm.trans ?_
    exact (summable_ofConv_mul_fiber a b q.val.1).tsum_mul_right (c.ofConv q.val.2)
  have hR : (∑' t : T, F t) = (a * (b * c)).ofConv m := by
    refine (hF.hasSum.tsum_fiberwise gR).tsum_eq.symm.trans (tsum_congr fun q ↦ ?_)
    refine ((rightFiberEquiv m q).tsum_eq fun t ↦ F t.val).symm.trans ?_
    exact (tsum_congr fun (p : {p : S × S // p.1 * p.2 = q.val.2}) ↦
        mul_assoc (a.ofConv q.val.1) (b.ofConv p.val.1) (c.ofConv p.val.2)).trans
      ((summable_ofConv_mul_fiber b c q.val.2).tsum_mul_left (a.ofConv q.val.1))
  exact hL.symm.trans hR

/-- Non-unital Banach ring structure on `WeightedSemigroupAlgebra 𝕜 ω hω` for any semigroup `S`.
-/
instance instNonUnitalNormedRing : NonUnitalNormedRing (WeightedSemigroupAlgebra 𝕜 ω hω) where
  __ := instNormedAddCommGroup
  __ := instMul
  mul_assoc a b c := by exact mul_assoc_aux a b c
  left_distrib a b c := by
    ext m
    simp only [ofConv_mul_apply, ofConv_add_apply, mul_add]
    exact (summable_ofConv_mul_fiber a b m).tsum_add (summable_ofConv_mul_fiber a c m)
  right_distrib a b c := by
    ext m
    simp only [ofConv_mul_apply, ofConv_add_apply, add_mul]
    exact (summable_ofConv_mul_fiber a c m).tsum_add (summable_ofConv_mul_fiber b c m)
  zero_mul a := by ext m; simp
  mul_zero a := by ext m; simp
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

/-- `𝕜` acts compatibly on the left of products in `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
instance instIsScalarTower :
    IsScalarTower 𝕜 (WeightedSemigroupAlgebra 𝕜 ω hω) (WeightedSemigroupAlgebra 𝕜 ω hω) where
  smul_assoc c a b := by
    ext m
    change ((c • a) * b).ofConv m = (c • (a * b)).ofConv m
    simp only [ofConv_mul_apply, ofConv_smul_apply, mul_assoc]
    exact (summable_ofConv_mul_fiber a b m).tsum_mul_left c

/-- `𝕜` commutes with left multiplication in `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
instance instSMulCommClass :
    SMulCommClass 𝕜 (WeightedSemigroupAlgebra 𝕜 ω hω) (WeightedSemigroupAlgebra 𝕜 ω hω) where
  smul_comm c a b := by
    ext m
    change (c • (a * b)).ofConv m = (a * (c • b)).ofConv m
    simp only [ofConv_mul_apply, ofConv_smul_apply, mul_left_comm]
    exact ((summable_ofConv_mul_fiber a b m).tsum_mul_left c).symm

/-- Faithfulness of `WeightedSemigroupAlgebra 𝕜 ω hω` when `S` is right cancellative:
if `a * x = 0` for all `x`, then `a = 0`. -/
theorem mul_right_eq_zero_imp [IsRightCancelMul S]
    {a : WeightedSemigroupAlgebra 𝕜 ω hω}
    (ha : ∀ x : WeightedSemigroupAlgebra 𝕜 ω hω, a * x = 0) : a = 0 := by
  ext s
  have h := congrArg (fun z : WeightedSemigroupAlgebra 𝕜 ω hω ↦ z.ofConv (s * s)) (ha (single s 1))
  rw [mul_single_ofConv_apply_of_isRightCancelMul, mul_one, ofConv_zero_apply] at h
  exact h

/-- The left regular representation `ContinuousLinearMap.mul 𝕜` is injective on
`WeightedSemigroupAlgebra 𝕜 ω hω` whenever `S` is right cancellative. -/
theorem mul_injective_of_isRightCancelMul [IsRightCancelMul S] :
    Function.Injective (ContinuousLinearMap.mul 𝕜 (WeightedSemigroupAlgebra 𝕜 ω hω)) := by
  intro a b hab
  rw [← sub_eq_zero]
  refine mul_right_eq_zero_imp fun x ↦ ?_
  rw [sub_mul, sub_eq_zero]
  exact DFunLike.congr_fun hab x

end SemigroupConvolution

section CommSemigroupConvolution

variable {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CommSemigroup S]
  {ω : S → ℝ} {hω : IsSemigroupWeight ω}

/-- When `S` is a commutative semigroup, `WeightedSemigroupAlgebra 𝕜 ω hω` is a non-unital
commutative Banach ring. -/
instance instNonUnitalNormedCommRing :
    NonUnitalNormedCommRing (WeightedSemigroupAlgebra 𝕜 ω hω) where
  __ := instNonUnitalNormedRing
  mul_comm a b := by
    ext m
    simp only [ofConv_mul_apply]
    let e : {p : S × S // p.1 * p.2 = m} ≃ {p : S × S // p.1 * p.2 = m} :=
      { toFun p := ⟨(p.val.2, p.val.1), (mul_comm p.val.2 p.val.1).trans p.property⟩
        invFun p := ⟨(p.val.2, p.val.1), (mul_comm p.val.2 p.val.1).trans p.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    exact (e.tsum_eq _).symm.trans (tsum_congr fun p ↦ mul_comm _ _)

end CommSemigroupConvolution

/-! ### Finite-support embedding, weight inclusions, and regularity characterization -/

section FiniteSupportAndIncl

variable {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Semigroup S]
  {ω : S → ℝ} {hω : IsSemigroupWeight ω}

/-- Canonical continuous linear embedding of finitely supported functions `S →₀ 𝕜` into
`WeightedSemigroupAlgebra 𝕜 ω hω`. -/
def ofFinsupp : (S →₀ 𝕜) →ₗ[𝕜] WeightedSemigroupAlgebra 𝕜 ω hω where
  toFun f := ∑ s ∈ f.support, single s (f s)
  map_add' f g := by
    classical
    let u := f.support ∪ g.support
    have hf : (∑ s ∈ f.support, (single s (f s) : WeightedSemigroupAlgebra 𝕜 ω hω)) =
        ∑ s ∈ u, single s (f s) :=
      Finset.sum_subset Finset.subset_union_left fun s _ hs ↦ by
        simp [Finsupp.notMem_support_iff.mp hs]
    have hg : (∑ s ∈ g.support, (single s (g s) : WeightedSemigroupAlgebra 𝕜 ω hω)) =
        ∑ s ∈ u, single s (g s) :=
      Finset.sum_subset Finset.subset_union_right fun s _ hs ↦ by
        simp [Finsupp.notMem_support_iff.mp hs]
    have hfg : (∑ s ∈ (f + g).support, (single s ((f + g) s) : WeightedSemigroupAlgebra 𝕜 ω hω)) =
        ∑ s ∈ u, single s ((f + g) s) :=
      Finset.sum_subset (Finsupp.support_add.trans Finset.Subset.rfl) fun s _ hs ↦ by
        simp [Finsupp.notMem_support_iff.mp hs]
    rw [hfg, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [add_apply]
  map_smul' c f := by
    classical
    let u := f.support
    have hcf : (∑ s ∈ (c • f).support, (single s ((c • f) s) : WeightedSemigroupAlgebra 𝕜 ω hω)) =
        ∑ s ∈ u, single s ((c • f) s) :=
      Finset.sum_subset Finsupp.support_smul fun s _ hs ↦ by
        simp [Finsupp.notMem_support_iff.mp hs]
    rw [hcf, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [smul_apply]

/-- Evaluation of `ofFinsupp` on a single point mass `Finsupp.single s c`. -/
@[simp]
theorem ofFinsupp_single (s : S) (c : 𝕜) :
    (ofFinsupp (Finsupp.single s c) : WeightedSemigroupAlgebra 𝕜 ω hω) = single s c := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [ofFinsupp]
  · simp [ofFinsupp, Finsupp.support_single, hc]

/-- Coordinatewise formula `(ofFinsupp f).ofConv s = f s`. -/
@[simp]
theorem ofConv_ofFinsupp (f : S →₀ 𝕜) (s : S) :
    (ofFinsupp f : WeightedSemigroupAlgebra 𝕜 ω hω).ofConv s = f s := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g ihf ihg => simp [ihf, ihg]
  | single t c =>
    rw [ofFinsupp_single]
    by_cases hst : s = t
    · subst hst; simp
    · rw [ofConv_single_of_ne c hst, Finsupp.single_eq_of_ne hst]

/-- The weighted $\ell^1$ norm of `ofFinsupp f` is `∑ s ∈ f.support, ω s * ‖f s‖`. -/
theorem norm_ofFinsupp (f : S →₀ 𝕜) :
    ‖(ofFinsupp f : WeightedSemigroupAlgebra 𝕜 ω hω)‖ = ∑ s ∈ f.support, ω s * ‖f s‖ := by
  simpa [ofFinsupp] using norm_sum_single (ω := ω) (hω := hω) f.support f

/-- Finitely supported elements are norm-dense in `WeightedSemigroupAlgebra 𝕜 ω hω`. -/
theorem denseRange_ofFinsupp :
    DenseRange (ofFinsupp : (S →₀ 𝕜) → WeightedSemigroupAlgebra 𝕜 ω hω) := by
  intro a
  refine mem_closure_of_tendsto (hasSum_single a) (Filter.Eventually.of_forall fun u ↦ ?_)
  refine ⟨∑ s ∈ u, Finsupp.single s (a.ofConv s), ?_⟩
  simp [map_sum, ofFinsupp_single]

/-- `ofFinsupp` is injective. -/
theorem ofFinsupp_injective :
    Function.Injective (ofFinsupp : (S →₀ 𝕜) → WeightedSemigroupAlgebra 𝕜 ω hω) := by
  intro f g h
  ext s
  have hs := congrArg (fun a : WeightedSemigroupAlgebra 𝕜 ω hω ↦ a.ofConv s) h
  simpa using hs

/-- Weight domination `∀ s, ω₂ s ≤ C * ω₁ s` (`0 ≤ C`) induces a continuous non-unital algebra
homomorphism `WeightedSemigroupAlgebra 𝕜 ω₁ hω₁ →ₙₐ[𝕜] WeightedSemigroupAlgebra 𝕜 ω₂ hω₂`
with operator bound `‖incl a‖ ≤ C * ‖a‖`. -/
def incl {ω₁ ω₂ : S → ℝ} (hω₁ : IsSemigroupWeight ω₁) (hω₂ : IsSemigroupWeight ω₂)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ s, ω₂ s ≤ C * ω₁ s) :
    WeightedSemigroupAlgebra 𝕜 ω₁ hω₁ →ₙₐ[𝕜] WeightedSemigroupAlgebra 𝕜 ω₂ hω₂ where
  toFun a := toConv (SequenceSpace.WeightedLp.changeWeight 𝕜 hω₂.pos hω₁.pos hC hle a.ofConv)
  map_zero' := by ext s; simp
  map_add' _ _ := by ext s; simp
  map_smul' _ _ := by ext s; simp
  map_mul' a b := by
    ext m
    simp only [ofConv_mul_apply, SequenceSpace.WeightedLp.changeWeight_apply]

/-- Coordinatewise evaluation of `incl`: `(incl hω₁ hω₂ hC hle a).ofConv s = a.ofConv s`. -/
@[simp]
theorem ofConv_incl_apply {ω₁ ω₂ : S → ℝ} (hω₁ : IsSemigroupWeight ω₁)
    (hω₂ : IsSemigroupWeight ω₂) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ s, ω₂ s ≤ C * ω₁ s)
    (a : WeightedSemigroupAlgebra 𝕜 ω₁ hω₁) (s : S) :
    (incl (𝕜 := 𝕜) hω₁ hω₂ hC hle a).ofConv s = a.ofConv s :=
  rfl

/-- Weight-domination inclusion maps `single s c` to `single s c`. -/
@[simp]
theorem incl_single {ω₁ ω₂ : S → ℝ} (hω₁ : IsSemigroupWeight ω₁) (hω₂ : IsSemigroupWeight ω₂)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ s, ω₂ s ≤ C * ω₁ s) (s : S) (c : 𝕜) :
    incl (𝕜 := 𝕜) hω₁ hω₂ hC hle (single s c) = single s c := by
  ext t
  by_cases hts : t = s
  · subst hts; simp
  · simp [ofConv_single_of_ne _ hts]

/-- `incl` is injective. -/
theorem incl_injective {ω₁ ω₂ : S → ℝ} (hω₁ : IsSemigroupWeight ω₁)
    (hω₂ : IsSemigroupWeight ω₂) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ s, ω₂ s ≤ C * ω₁ s) :
    Function.Injective (incl (𝕜 := 𝕜) hω₁ hω₂ hC hle) := by
  intro a b h
  ext s
  exact congrArg (fun z : WeightedSemigroupAlgebra 𝕜 ω₂ hω₂ ↦ z.ofConv s) h

/-- Norm bound `‖incl hω₁ hω₂ hC hle a‖ ≤ C * ‖a‖`. -/
theorem norm_incl_le {ω₁ ω₂ : S → ℝ} (hω₁ : IsSemigroupWeight ω₁) (hω₂ : IsSemigroupWeight ω₂)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ s, ω₂ s ≤ C * ω₁ s)
    (a : WeightedSemigroupAlgebra 𝕜 ω₁ hω₁) :
    ‖incl (𝕜 := 𝕜) hω₁ hω₂ hC hle a‖ ≤ C * ‖a‖ := by
  change ‖SequenceSpace.WeightedLp.changeWeight (p := (1 : ℝ≥0∞)) 𝕜
    hω₂.pos hω₁.pos hC hle a.ofConv‖ ≤ C * ‖a‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right
      (SequenceSpace.WeightedLp.norm_changeWeight_le (p := (1 : ℝ≥0∞)) 𝕜
        hω₂.pos hω₁.pos hC hle)
      (norm_nonneg a.ofConv))

/-- Continuity of `incl`. -/
theorem continuous_incl {ω₁ ω₂ : S → ℝ} (hω₁ : IsSemigroupWeight ω₁)
    (hω₂ : IsSemigroupWeight ω₂) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ s, ω₂ s ≤ C * ω₁ s) :
    Continuous (incl (𝕜 := 𝕜) hω₁ hω₂ hC hle) := by
  let L : WeightedSemigroupAlgebra 𝕜 ω₁ hω₁ →ₗ[𝕜] WeightedSemigroupAlgebra 𝕜 ω₂ hω₂ :=
    { toFun := incl (𝕜 := 𝕜) hω₁ hω₂ hC hle
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact (L.mkContinuous C (norm_incl_le hω₁ hω₂ hC hle)).continuous

/-- `incl` has dense range in `WeightedSemigroupAlgebra 𝕜 ω₂ hω₂`. -/
theorem denseRange_incl {ω₁ ω₂ : S → ℝ} (hω₁ : IsSemigroupWeight ω₁)
    (hω₂ : IsSemigroupWeight ω₂) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ s, ω₂ s ≤ C * ω₁ s) :
    DenseRange (incl (𝕜 := 𝕜) hω₁ hω₂ hC hle) := by
  refine denseRange_ofFinsupp.mono ?_
  rintro - ⟨f, rfl⟩
  refine ⟨ofFinsupp f, ?_⟩
  ext s
  simp

end FiniteSupportAndIncl

end WeightedSemigroupAlgebra

/-! ### Operator-norm characterizations of regular normed algebras -/

section RegularNorm

/-- In any non-unital normed `𝕜`-algebra `A` over a densely normed field `𝕜`, the operator norm
of left multiplication by `a` equals `sSup ((fun x ↦ ‖a * x‖) '' Metric.closedBall (0 : A) 1)`.
-/
theorem opNorm_mul_eq_sSup_unitClosedBall {𝕜 A : Type*} [DenselyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (a : A) :
    ‖ContinuousLinearMap.mul 𝕜 A a‖ =
      sSup ((fun x : A ↦ ‖a * x‖) '' Metric.closedBall (0 : A) 1) := by
  simpa only [ContinuousLinearMap.mul_apply'] using
    (ContinuousLinearMap.sSup_unitClosedBall_eq_norm (ContinuousLinearMap.mul 𝕜 A a)).symm

/-- A non-unital normed `𝕜`-algebra `A` satisfies `RegularNormedAlgebra 𝕜 A` if and only if
every element `a : A` satisfies `‖ContinuousLinearMap.mul 𝕜 A a‖ = ‖a‖`. -/
theorem regularNormedAlgebra_iff_opNorm_mul_eq_norm {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    RegularNormedAlgebra 𝕜 A ↔ ∀ a : A, ‖ContinuousLinearMap.mul 𝕜 A a‖ = ‖a‖ := by
  refine ⟨fun h a ↦ ?_, fun h ↦ ?_⟩
  · exact ContinuousLinearMap.opNorm_mul_apply 𝕜 A a
  · exact ⟨AddMonoidHomClass.isometry_of_norm (ContinuousLinearMap.mul 𝕜 A) h⟩

end RegularNorm

/-! ### Concrete witnesses on `Multiplicative ℕ+` -/

namespace WeightedSemigroupAlgebra

/-- Exponentially decaying weight `n ↦ exp (-n)` on `Multiplicative ℕ+`. -/
def expNegWeight (n : Multiplicative ℕ+) : ℝ :=
  Real.exp (-(((Multiplicative.toAdd n : ℕ+) : ℕ) : ℝ))

/-- `expNegWeight` is a semigroup weight on `Multiplicative ℕ+` (with equality
`ω (m * n) = ω m * ω n`). -/
theorem expNegWeight_isSemigroupWeight : IsSemigroupWeight expNegWeight := by
  refine ⟨fun n ↦ Real.exp_pos _, fun m n ↦ ?_⟩
  dsimp only [expNegWeight]
  have hmul : (((Multiplicative.toAdd (m * n) : ℕ+) : ℕ) : ℝ) =
      (((Multiplicative.toAdd m : ℕ+) : ℕ) : ℝ) +
        (((Multiplicative.toAdd n : ℕ+) : ℕ) : ℝ) := by
    simp [toAdd_mul]
  rw [hmul, neg_add, Real.exp_add]

/-- On `Multiplicative ℕ+` with `expNegWeight`, the point mass `single (ofAdd 1) 1` has
norm `exp (-1)` and product norm `‖single 1 1 * single 1 1‖ = exp (-2)`. -/
theorem expNeg_witness_norm_mul_lt :
    let ω := expNegWeight
    let hω := expNegWeight_isSemigroupWeight
    let a : WeightedSemigroupAlgebra ℂ ω hω := single (Multiplicative.ofAdd (1 : ℕ+)) 1
    ‖a‖ = Real.exp (-1) ∧ ‖a * a‖ = Real.exp (-2) ∧ ‖a * a‖ < ‖a‖ := by
  intro ω hω a
  have ha : ‖a‖ = Real.exp (-1) := by
    simp [a, ω, expNegWeight]
  have haa : ‖a * a‖ = Real.exp (-2) := by
    have hmul : a * a = single (Multiplicative.ofAdd (2 : ℕ+)) (1 : ℂ) := by
      have h11 : Multiplicative.ofAdd (1 : ℕ+) * Multiplicative.ofAdd (1 : ℕ+) =
          Multiplicative.ofAdd (2 : ℕ+) := rfl
      simp [a, single_mul_single, h11]
    rw [hmul, norm_single, norm_one, mul_one]
    simp only [ω, expNegWeight, toAdd_ofAdd]
    norm_num
  refine ⟨ha, haa, ?_⟩
  rw [ha, haa]
  exact Real.exp_strictMono (by norm_num)

/-- The unweighted algebra on `Multiplicative ℕ+` is non-unital, yet
`(δ₁ - δ₂) * (δ₁ + δ₂) = δ₂ - δ₄` satisfies `‖a * b‖ = 2 < 4 = ‖a‖ * ‖b‖`. -/
theorem constOne_witness_norm_mul_lt :
    let hω := IsSemigroupWeight.one (Multiplicative ℕ+)
    let e1 : Multiplicative ℕ+ := Multiplicative.ofAdd (1 : ℕ+)
    let e2 : Multiplicative ℕ+ := Multiplicative.ofAdd (2 : ℕ+)
    let e4 : Multiplicative ℕ+ := Multiplicative.ofAdd (4 : ℕ+)
    let a : WeightedSemigroupAlgebra ℂ (fun _ ↦ 1) hω := single e1 1 - single e2 1
    let b : WeightedSemigroupAlgebra ℂ (fun _ ↦ 1) hω := single e1 1 + single e2 1
    a * b = single e2 (1 : ℂ) - single e4 (1 : ℂ) ∧ ‖a * b‖ < ‖a‖ * ‖b‖ := by
  intro hω e1 e2 e4 a b
  have h12 : e1 ≠ e2 := by decide
  have h24 : e2 ≠ e4 := by decide
  have h11 : e1 * e1 = e2 := rfl
  have h12' : e1 * e2 = Multiplicative.ofAdd (3 : ℕ+) := rfl
  have h21 : e2 * e1 = Multiplicative.ofAdd (3 : ℕ+) := rfl
  have h22 : e2 * e2 = e4 := rfl
  have hab : a * b = single e2 (1 : ℂ) - single e4 (1 : ℂ) := by
    simp only [a, b, sub_mul, mul_add, single_mul_single, mul_one, h11, h12', h21, h22]
    abel
  have ha : ‖a‖ = 2 := by
    have ha' : a = ∑ s ∈ ({e1, e2} : Finset (Multiplicative ℕ+)),
        single s (if s = e1 then (1 : ℂ) else -1) := by
      rw [Finset.sum_pair h12]
      simp [a, h12.symm, sub_eq_add_neg]
    rw [ha', norm_sum_single, Finset.sum_pair h12]
    norm_num [h12.symm]
  have hb : ‖b‖ = 2 := by
    have hb' : b = ∑ s ∈ ({e1, e2} : Finset (Multiplicative ℕ+)), single s (1 : ℂ) := by
      rw [Finset.sum_pair h12]
    rw [hb', norm_sum_single, Finset.sum_pair h12]
    norm_num
  have hab_norm : ‖a * b‖ = 2 := by
    have hab' : a * b = ∑ s ∈ ({e2, e4} : Finset (Multiplicative ℕ+)),
        single s (if s = e2 then (1 : ℂ) else -1) := by
      rw [hab, Finset.sum_pair h24]
      simp [h24.symm, sub_eq_add_neg]
    rw [hab', norm_sum_single, Finset.sum_pair h24]
    norm_num [h24.symm]
  refine ⟨hab, ?_⟩
  rw [hab_norm, ha, hb]
  norm_num

end WeightedSemigroupAlgebra

end DiscreteConvolution
