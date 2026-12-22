/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Weighted Discrete $\ell^1_\omega(G)$ Convolution Algebras and Bounded Multipliers

This module constructs the weighted discrete $\ell^1_\omega(G, \mathbb{C})$ convolution Banach
algebra `DiscreteConvolution.WeightedAddLpOneAlgebra G ω` on any additive group `G` equipped with a
positive submultiplicative weight `ω : G → ℝ` (`0 < ω g`, `ω 0 = 1`, `ω (g + h) ≤ ω g * ω h`),
along with bounded diagonal multiplier operators
`DiscreteConvolution.WeightedAddLpOneAlgebra.weightedMultiplier`.

Elements are represented isometrically via `toWeightedConv` / `ofWeightedConv` wrapping
`lp (fun _ : G ↦ ℂ) 1`, with weighted coefficients `a.coeff g := a.ofWeightedConv g / ω g` so that
`‖a‖ = ∑' g : G, ‖a.coeff g‖ * ω g`. When `[AddCommGroup G]` and `[IsSubmultiplicativeWeight ω]`
hold, `WeightedAddLpOneAlgebra G ω` carries `NormedCommRing`, `NormOneClass`, `NormedAlgebra ℂ`,
and `CompleteSpace` instances, point masses `single g c` of norm `‖c‖ * ω g`, unconditional
`HasSum` expansions, and bounded multiplier CLMs `weightedMultiplier m M hM hm` with operator norm
at most `M`.

## Main declarations

* `DiscreteConvolution.IsSubmultiplicativeWeight`: typeclass asserting `0 < ω g`, `ω 0 = 1`, and
  `ω (g + h) ≤ ω g * ω h`.
* `DiscreteConvolution.WeightedAddLpOneAlgebra`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.linearIsometryEquiv`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.coeff`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.ofCoeff`: Banach space carrier, isometric
  identification with `lp (fun _ : G ↦ ℂ) 1`, and weighted coefficient API.
* `DiscreteConvolution.WeightedAddLpOneAlgebra.single`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.hasSum_single`: point masses of norm `‖c‖ * ω g`
  and unconditional `HasSum` expansion.
* `DiscreteConvolution.WeightedAddLpOneAlgebra.coeff_mul_apply`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.norm_mul_le`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.single_mul_single`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.instNormedRing`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.instNormedCommRing`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.instNormedAlgebra`: weighted discrete convolution
  Banach algebra structure.
* `DiscreteConvolution.WeightedAddLpOneAlgebra.weightedMultiplier`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.opNorm_weightedMultiplier_le`: bounded diagonal
  Fourier multipliers on `WeightedAddLpOneAlgebra G ω`.
* `DiscreteConvolution.WeightedAddLpOneAlgebra.expAbsWeight`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.witness_expAbsWeight_two_strict_submul`,
  `DiscreteConvolution.WeightedAddLpOneAlgebra.witness_expAbsWeight_half_not_submul`: exponential
  weight on `ℤ` and non-vacuity / sharpness witnesses.

## References

* Renato Calleja, Carlos García-Azpeitia, Olivier Hénot, Jean-Philippe Lessard, Jason D. Mireles
  James, *From the Lagrange Triangle to the Figure Eight Choreography: Proof of Marchal's
  Conjecture*, arXiv:2406.17564 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace DiscreteConvolution

/-- A positive submultiplicative weight `ω : G → ℝ` on an additive structure with zero, satisfying
`0 < ω g`, `ω 0 = 1`, and `ω (g + h) ≤ ω g * ω h`. -/
class IsSubmultiplicativeWeight {G : Type*} [AddZeroClass G] (ω : G → ℝ) : Prop where
  /-- Every weight value is strictly positive. -/
  pos : ∀ g : G, 0 < ω g
  /-- The weight at `0` is normalized to `1`. -/
  map_zero : ω 0 = 1
  /-- Submultiplicativity of the weight under addition. -/
  submul : ∀ g h : G, ω (g + h) ≤ ω g * ω h

namespace IsSubmultiplicativeWeight

section AddZeroClass
variable {G : Type*} [AddZeroClass G] (ω : G → ℝ) [IsSubmultiplicativeWeight ω]

/-- Every value of a submultiplicative weight is nonnegative. -/
theorem nonneg (g : G) : 0 ≤ ω g := (pos (ω := ω) g).le

/-- Every value of a submultiplicative weight is nonzero. -/
theorem ne_zero (g : G) : ω g ≠ 0 := (pos (ω := ω) g).ne'

end AddZeroClass
end IsSubmultiplicativeWeight

/-- The weighted discrete $\ell^1_\omega(G, \mathbb{C})$ convolution algebra on `G`, wrapping
`lp (fun _ : G ↦ ℂ) 1` via `toWeightedConv` and `ofWeightedConv`. -/
@[ext]
structure WeightedAddLpOneAlgebra (G : Type*) (ω : G → ℝ) where
  /-- Regard an `ℓ¹` weighted family on `G` as an element of `WeightedAddLpOneAlgebra G ω`. -/
  toWeightedConv ::
  /-- The underlying `ℓ¹` family `g ↦ coeff g * ω g`. -/
  ofWeightedConv : lp (fun _ : G ↦ ℂ) 1

namespace WeightedAddLpOneAlgebra

/-! ### Banach space structure and weighted coefficients -/

section BanachSpace
variable {G : Type*} {ω : G → ℝ}

/-- Unwrapping `toWeightedConv f` recovers the underlying `ℓ¹` family `f`. -/
@[simp] theorem ofWeightedConv_toWeightedConv (f : lp (fun _ : G ↦ ℂ) 1) :
    (toWeightedConv f : WeightedAddLpOneAlgebra G ω).ofWeightedConv = f := (rfl)

/-- Wrapping `a.ofWeightedConv` via `toWeightedConv` recovers `a`. -/
@[simp] theorem toWeightedConv_ofWeightedConv (a : WeightedAddLpOneAlgebra G ω) :
    toWeightedConv a.ofWeightedConv = a := (rfl)

/-- `ofWeightedConv` is injective on `WeightedAddLpOneAlgebra G ω`. -/
theorem ofWeightedConv_injective :
    Function.Injective (ofWeightedConv : WeightedAddLpOneAlgebra G ω → lp (fun _ : G ↦ ℂ) 1) :=
  fun _ _ ↦ WeightedAddLpOneAlgebra.ext

variable (G ω) in
/-- Equivalence between `WeightedAddLpOneAlgebra G ω` and `lp (fun _ : G ↦ ℂ) 1`. -/
def equiv : WeightedAddLpOneAlgebra G ω ≃ lp (fun _ : G ↦ ℂ) 1 :=
  ⟨ofWeightedConv, toWeightedConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `equiv G ω` is `ofWeightedConv`. -/
@[simp] theorem equiv_apply (a : WeightedAddLpOneAlgebra G ω) :
    equiv G ω a = a.ofWeightedConv := (rfl)

/-- Inverse evaluation of `equiv G ω` is `toWeightedConv`. -/
@[simp] theorem equiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) :
    (equiv G ω).symm f = toWeightedConv f := (rfl)

/-- Additive commutative group structure on `WeightedAddLpOneAlgebra G ω`. -/
instance instAddCommGroup : AddCommGroup (WeightedAddLpOneAlgebra G ω) :=
  (equiv G ω).addCommGroup

variable (G ω) in
/-- Additive equivalence between `WeightedAddLpOneAlgebra G ω` and `lp (fun _ : G ↦ ℂ) 1`. -/
def addEquiv : WeightedAddLpOneAlgebra G ω ≃+ lp (fun _ : G ↦ ℂ) 1 :=
  { equiv G ω with map_add' _ _ := rfl }

/-- Forward evaluation of `addEquiv G ω` is `ofWeightedConv`. -/
@[simp] theorem addEquiv_apply (a : WeightedAddLpOneAlgebra G ω) :
    addEquiv G ω a = a.ofWeightedConv := (rfl)

/-- Inverse evaluation of `addEquiv G ω` is `toWeightedConv`. -/
@[simp] theorem addEquiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) :
    (addEquiv G ω).symm f = toWeightedConv f := (rfl)

/-- Complex module structure on `WeightedAddLpOneAlgebra G ω`. -/
instance instModule : Module ℂ (WeightedAddLpOneAlgebra G ω) := (addEquiv G ω).module ℂ

/-- Every coordinate of `(0 : WeightedAddLpOneAlgebra G ω).ofWeightedConv` is `0`. -/
@[simp] theorem ofWeightedConv_zero_apply (g : G) :
    (0 : WeightedAddLpOneAlgebra G ω).ofWeightedConv g = 0 := (rfl)

/-- Addition in `WeightedAddLpOneAlgebra G ω` acts coordinatewise on `ofWeightedConv`. -/
@[simp] theorem ofWeightedConv_add_apply (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    (a + b).ofWeightedConv g = a.ofWeightedConv g + b.ofWeightedConv g := (rfl)

/-- Negation in `WeightedAddLpOneAlgebra G ω` acts coordinatewise on `ofWeightedConv`. -/
@[simp] theorem ofWeightedConv_neg_apply (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    (-a).ofWeightedConv g = -a.ofWeightedConv g := (rfl)

/-- Subtraction in `WeightedAddLpOneAlgebra G ω` acts coordinatewise on `ofWeightedConv`. -/
@[simp] theorem ofWeightedConv_sub_apply (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    (a - b).ofWeightedConv g = a.ofWeightedConv g - b.ofWeightedConv g := (rfl)

/-- Complex scalar multiplication acts coordinatewise on `ofWeightedConv`. -/
@[simp] theorem ofWeightedConv_smul_apply (c : ℂ) (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    (c • a).ofWeightedConv g = c * a.ofWeightedConv g := (rfl)

/-- Finite sums in `WeightedAddLpOneAlgebra G ω` act coordinatewise on `ofWeightedConv`. -/
@[simp] theorem ofWeightedConv_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → WeightedAddLpOneAlgebra G ω) (g : G) :
    (∑ i ∈ s, f i).ofWeightedConv g = ∑ i ∈ s, (f i).ofWeightedConv g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

variable (G ω) in
/-- Complex linear equivalence between `WeightedAddLpOneAlgebra G ω` and `lp (fun _ : G ↦ ℂ) 1`. -/
def linearEquiv : WeightedAddLpOneAlgebra G ω ≃ₗ[ℂ] lp (fun _ : G ↦ ℂ) 1 :=
  { addEquiv G ω with map_smul' _ _ := rfl }

/-- Forward evaluation of `linearEquiv G ω` is `ofWeightedConv`. -/
@[simp] theorem linearEquiv_apply (a : WeightedAddLpOneAlgebra G ω) :
    linearEquiv G ω a = a.ofWeightedConv := (rfl)

/-- Inverse evaluation of `linearEquiv G ω` is `toWeightedConv`. -/
@[simp] theorem linearEquiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) :
    (linearEquiv G ω).symm f = toWeightedConv f := (rfl)

/-- Normed additive commutative group structure on `WeightedAddLpOneAlgebra G ω`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedAddLpOneAlgebra G ω) :=
  NormedAddCommGroup.induced _ _ (linearEquiv G ω : WeightedAddLpOneAlgebra G ω ≃ₗ[ℂ] _)
    (linearEquiv G ω).injective

/-- Normed complex vector space structure on `WeightedAddLpOneAlgebra G ω`. -/
instance instNormedSpace : NormedSpace ℂ (WeightedAddLpOneAlgebra G ω) :=
  NormedSpace.induced ℂ _ _ (linearEquiv G ω : WeightedAddLpOneAlgebra G ω ≃ₗ[ℂ] _)

/-- Definitional equation `‖a‖ = ‖a.ofWeightedConv‖` for the weighted $\ell^1_\omega$ norm. -/
theorem norm_def (a : WeightedAddLpOneAlgebra G ω) : ‖a‖ = ‖a.ofWeightedConv‖ := (rfl)

/-- The $\ell^1$ norm of `a.ofWeightedConv` equals `‖a‖`. -/
@[simp] theorem norm_ofWeightedConv (a : WeightedAddLpOneAlgebra G ω) :
    ‖a.ofWeightedConv‖ = ‖a‖ := (rfl)

/-- The norm of `toWeightedConv f` equals `‖f‖`. -/
@[simp] theorem norm_toWeightedConv (f : lp (fun _ : G ↦ ℂ) 1) :
    ‖(toWeightedConv f : WeightedAddLpOneAlgebra G ω)‖ = ‖f‖ := (rfl)

variable (G ω) in
/-- Complex linear isometric equivalence between `WeightedAddLpOneAlgebra G ω` and
`lp (fun _ : G ↦ ℂ) 1`. -/
def linearIsometryEquiv : WeightedAddLpOneAlgebra G ω ≃ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 1 :=
  { linearEquiv G ω with norm_map' := norm_ofWeightedConv }

/-- Forward evaluation of `linearIsometryEquiv G ω` is `ofWeightedConv`. -/
@[simp] theorem linearIsometryEquiv_apply (a : WeightedAddLpOneAlgebra G ω) :
    linearIsometryEquiv G ω a = a.ofWeightedConv := (rfl)

/-- Inverse evaluation of `linearIsometryEquiv G ω` is `toWeightedConv`. -/
@[simp] theorem linearIsometryEquiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) :
    (linearIsometryEquiv G ω).symm f = toWeightedConv f := (rfl)

/-- Completeness of `WeightedAddLpOneAlgebra G ω` inherited isometrically from
`lp (fun _ : G ↦ ℂ) 1`. -/
instance instCompleteSpace : CompleteSpace (WeightedAddLpOneAlgebra G ω) :=
  (linearIsometryEquiv G ω).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- The norm of `a : WeightedAddLpOneAlgebra G ω` is the unconditional sum of
`‖a.ofWeightedConv g‖`. -/
theorem hasSum_norm_ofWeightedConv (a : WeightedAddLpOneAlgebra G ω) :
    HasSum (fun g : G ↦ ‖a.ofWeightedConv g‖) ‖a‖ :=
  lp.hasSum_norm_one a.ofWeightedConv

/-- The norm of `a : WeightedAddLpOneAlgebra G ω` equals `∑' g : G, ‖a.ofWeightedConv g‖`. -/
theorem tsum_norm_ofWeightedConv (a : WeightedAddLpOneAlgebra G ω) :
    (∑' g : G, ‖a.ofWeightedConv g‖) = ‖a‖ :=
  (hasSum_norm_ofWeightedConv a).tsum_eq

/-- The coordinate norms `g ↦ ‖a.ofWeightedConv g‖` are summable. -/
theorem summable_norm_ofWeightedConv (a : WeightedAddLpOneAlgebra G ω) :
    Summable fun g : G ↦ ‖a.ofWeightedConv g‖ :=
  (hasSum_norm_ofWeightedConv a).summable

/-- Every weighted coordinate `a.ofWeightedConv g` has norm at most `‖a‖`. -/
theorem norm_ofWeightedConv_apply_le (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    ‖a.ofWeightedConv g‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm one_ne_zero a.ofWeightedConv g

/-- Whenever `G` is nonempty, `WeightedAddLpOneAlgebra G ω` is nontrivial. -/
instance instNontrivial [Nonempty G] : Nontrivial (WeightedAddLpOneAlgebra G ω) := by
  classical
  obtain ⟨g⟩ := ‹Nonempty G›
  refine ⟨⟨toWeightedConv (lp.single 1 g (1 : ℂ)), 0, fun h ↦ one_ne_zero (α := ℂ) ?_⟩⟩
  simpa using congrArg (fun a : WeightedAddLpOneAlgebra G ω ↦ a.ofWeightedConv g) h

/-- The unweighted coefficient `a.coeff g := a.ofWeightedConv g / ω g`. -/
def coeff (a : WeightedAddLpOneAlgebra G ω) (g : G) : ℂ :=
  a.ofWeightedConv g / (ω g : ℂ)

/-- Definitional equation `a.coeff g = a.ofWeightedConv g / (ω g : ℂ)`. -/
theorem coeff_def (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    a.coeff g = a.ofWeightedConv g / (ω g : ℂ) := (rfl)

/-- Coefficient formula for `toWeightedConv f`. -/
@[simp] theorem coeff_toWeightedConv (f : lp (fun _ : G ↦ ℂ) 1) (g : G) :
    (toWeightedConv f : WeightedAddLpOneAlgebra G ω).coeff g = f g / (ω g : ℂ) := (rfl)

/-- The point-mass element `c δ_g` in `WeightedAddLpOneAlgebra G ω` supported at `g`. -/
def single (g : G) (c : ℂ) : WeightedAddLpOneAlgebra G ω :=
  let := Classical.decEq G
  toWeightedConv (lp.single 1 g (c * (ω g : ℂ)))

/-- Under `[DecidableEq G]`, `single g c` equals `toWeightedConv (lp.single 1 g (c * ω g))`. -/
theorem single_def [DecidableEq G] (g : G) (c : ℂ) :
    single (ω := ω) g c = toWeightedConv (lp.single 1 g (c * (ω g : ℂ))) := by
  ext h
  simp only [single, ofWeightedConv_toWeightedConv, lp.single_apply, Pi.single_apply]
  congr 1

/-- Under `[DecidableEq G]`, `(single g c).ofWeightedConv` equals `lp.single 1 g (c * ω g)`. -/
@[simp] theorem ofWeightedConv_single [DecidableEq G] (g : G) (c : ℂ) :
    (single (ω := ω) g c).ofWeightedConv = lp.single 1 g (c * (ω g : ℂ)) := by
  rw [single_def, ofWeightedConv_toWeightedConv]

/-- The `g`-coordinate of `(single g c).ofWeightedConv` is `c * (ω g : ℂ)`. -/
@[simp] theorem ofWeightedConv_single_self (g : G) (c : ℂ) :
    (single (ω := ω) g c).ofWeightedConv g = c * (ω g : ℂ) := by
  classical simp

/-- Every coordinate of `(single g c).ofWeightedConv` at `h ≠ g` vanishes. -/
theorem ofWeightedConv_single_of_ne {g h : G} (c : ℂ) (hne : h ≠ g) :
    (single (ω := ω) g c).ofWeightedConv h = 0 := by
  classical rw [ofWeightedConv_single, lp.single_apply, Pi.single_eq_of_ne hne]

/-- The point mass with coefficient `0` is `0`. -/
@[simp] theorem single_zero (g : G) : single (ω := ω) g 0 = 0 := by
  ext h
  by_cases hhg : h = g
  · subst hhg; simp
  · simp [ofWeightedConv_single_of_ne _ hhg]

/-- Point masses at the same index are additive in their scalar coefficient. -/
@[simp] theorem single_add (g : G) (c₁ c₂ : ℂ) :
    single (ω := ω) g (c₁ + c₂) = single g c₁ + single g c₂ := by
  ext h
  by_cases hhg : h = g
  · subst hhg; simp [add_mul]
  · simp [ofWeightedConv_single_of_ne _ hhg]

/-- Negating the coefficient of a point mass negates the point mass. -/
@[simp] theorem single_neg (g : G) (c : ℂ) : single (ω := ω) g (-c) = -single g c := by
  ext h
  by_cases hhg : h = g
  · subst hhg; simp
  · simp [ofWeightedConv_single_of_ne _ hhg]

/-- Point masses at the same index preserve subtraction in their scalar coefficient. -/
@[simp] theorem single_sub (g : G) (c₁ c₂ : ℂ) :
    single (ω := ω) g (c₁ - c₂) = single g c₁ - single g c₂ := by
  rw [sub_eq_add_neg, single_add, single_neg, ← sub_eq_add_neg]

/-- Scaling the coefficient of a point mass pulls out as complex scalar multiplication. -/
@[simp] theorem single_smul (g : G) (r c : ℂ) :
    single (ω := ω) g (r * c) = r • single g c := by
  ext h
  rw [ofWeightedConv_smul_apply]
  by_cases hhg : h = g
  · subst hhg; simp [mul_assoc]
  · simp [ofWeightedConv_single_of_ne _ hhg]

/-- Every coefficient of `0 : WeightedAddLpOneAlgebra G ω` is `0`. -/
@[simp] theorem coeff_zero (g : G) : (0 : WeightedAddLpOneAlgebra G ω).coeff g = 0 := by
  simp [coeff_def]

/-- Addition acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_add (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    (a + b).coeff g = a.coeff g + b.coeff g := by
  simp [coeff_def, add_div]

/-- Negation acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_neg (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    (-a).coeff g = -a.coeff g := by
  simp [coeff_def, neg_div]

/-- Subtraction acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_sub (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    (a - b).coeff g = a.coeff g - b.coeff g := by
  simp [coeff_def, sub_div]

/-- Scalar multiplication acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_smul (c : ℂ) (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    (c • a).coeff g = c * a.coeff g := by
  simp [coeff_def, mul_div_assoc]

/-- Finite sums act coordinatewise on `coeff`. -/
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → WeightedAddLpOneAlgebra G ω)
    (g : G) : (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  simp [coeff_def, Finset.sum_div]

/-- Every coefficient of `single g c` at `h ≠ g` vanishes. -/
theorem coeff_single_of_ne {g h : G} (c : ℂ) (hne : h ≠ g) :
    (single (ω := ω) g c).coeff h = 0 := by
  rw [coeff_def, ofWeightedConv_single_of_ne c hne, zero_div]

end BanachSpace

section Zero
variable {G : Type*} [Zero G] {ω : G → ℝ}

/-- The identity element of `WeightedAddLpOneAlgebra G ω` is `single 0 1`. -/
instance instOne : One (WeightedAddLpOneAlgebra G ω) := ⟨single 0 1⟩

/-- Definitional equation `(1 : WeightedAddLpOneAlgebra G ω) = single 0 1`. -/
theorem one_def : (1 : WeightedAddLpOneAlgebra G ω) = single 0 1 := (rfl)

/-- Every coordinate of `(1 : WeightedAddLpOneAlgebra G ω).ofWeightedConv` at `g ≠ 0` vanishes. -/
theorem ofWeightedConv_one_of_ne {g : G} (hg : g ≠ 0) :
    (1 : WeightedAddLpOneAlgebra G ω).ofWeightedConv g = 0 :=
  ofWeightedConv_single_of_ne 1 hg

/-- Every coefficient of `1 : WeightedAddLpOneAlgebra G ω` at `g ≠ 0` vanishes. -/
theorem coeff_one_of_ne {g : G} (hg : g ≠ 0) : (1 : WeightedAddLpOneAlgebra G ω).coeff g = 0 :=
  coeff_single_of_ne 1 hg

end Zero

/-! ### Weighted coefficient API under positive submultiplicative weights -/

section WeightAPI
variable {G : Type*} [AddZeroClass G] {ω : G → ℝ} [IsSubmultiplicativeWeight ω]

private theorem complex_ofReal_weight_ne_zero (g : G) : (ω g : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (IsSubmultiplicativeWeight.ne_zero ω g)

/-- Recover `a.ofWeightedConv g` from `a.coeff g` as `a.coeff g * (ω g : ℂ)`. -/
theorem ofWeightedConv_eq_coeff_mul (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    a.ofWeightedConv g = a.coeff g * (ω g : ℂ) := by
  rw [coeff_def, div_mul_cancel₀ _ (complex_ofReal_weight_ne_zero g)]

/-- Extensionality by coefficients `coeff` when the weight is positive. -/
theorem ext_coeff {a b : WeightedAddLpOneAlgebra G ω} (h : ∀ g : G, a.coeff g = b.coeff g) :
    a = b := by
  ext g; rw [ofWeightedConv_eq_coeff_mul, ofWeightedConv_eq_coeff_mul, h g]

/-- The map `coeff` is injective on `WeightedAddLpOneAlgebra G ω`. -/
theorem coeff_injective : Function.Injective (coeff : WeightedAddLpOneAlgebra G ω → G → ℂ) :=
  fun _ _ h ↦ ext_coeff (congrFun h)

/-- Norm relation `‖a.ofWeightedConv g‖ = ‖a.coeff g‖ * ω g`. -/
theorem norm_ofWeightedConv_apply (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    ‖a.ofWeightedConv g‖ = ‖a.coeff g‖ * ω g := by
  rw [ofWeightedConv_eq_coeff_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (IsSubmultiplicativeWeight.nonneg ω g)]

/-- The weighted $\ell^1_\omega$ norm of `a` is the unconditional sum of `‖a.coeff g‖ * ω g`. -/
theorem hasSum_norm (a : WeightedAddLpOneAlgebra G ω) :
    HasSum (fun g : G ↦ ‖a.coeff g‖ * ω g) ‖a‖ := by
  simpa only [norm_ofWeightedConv_apply] using hasSum_norm_ofWeightedConv a

/-- The weighted $\ell^1_\omega$ norm equals `∑' g : G, ‖a.coeff g‖ * ω g`. -/
theorem tsum_norm_mul_weight (a : WeightedAddLpOneAlgebra G ω) :
    (∑' g : G, ‖a.coeff g‖ * ω g) = ‖a‖ :=
  (hasSum_norm a).tsum_eq

/-- The weighted coefficient norms `g ↦ ‖a.coeff g‖ * ω g` are summable. -/
theorem summable_norm_mul_weight (a : WeightedAddLpOneAlgebra G ω) :
    Summable fun g : G ↦ ‖a.coeff g‖ * ω g :=
  (hasSum_norm a).summable

/-- Every weighted coefficient norm `‖a.coeff g‖ * ω g` is at most `‖a‖`. -/
theorem norm_coeff_mul_weight_le (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    ‖a.coeff g‖ * ω g ≤ ‖a‖ := by
  rw [← norm_ofWeightedConv_apply]; exact norm_ofWeightedConv_apply_le a g

private theorem memℓp_ofCoeff (c : G → ℂ) (hc : Summable fun g : G ↦ ‖c g‖ * ω g) :
    Memℓp (fun g : G ↦ c g * (ω g : ℂ)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  refine hc.congr fun g ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (IsSubmultiplicativeWeight.nonneg ω g)]

/-- Construct an element of `WeightedAddLpOneAlgebra G ω` from a coefficient family `c : G → ℂ`
whose weighted norm `g ↦ ‖c g‖ * ω g` is summable. -/
def ofCoeff (c : G → ℂ) (hc : Summable fun g : G ↦ ‖c g‖ * ω g) :
    WeightedAddLpOneAlgebra G ω :=
  toWeightedConv ⟨fun g ↦ c g * (ω g : ℂ), by exact memℓp_ofCoeff c hc⟩

/-- Definitional characterization of the `g`-th coefficient of `ofCoeff c hc`. -/
@[simp, grind =] theorem coeff_ofCoeff (c : G → ℂ) (hc : Summable fun g : G ↦ ‖c g‖ * ω g)
    (g : G) : (ofCoeff c hc).coeff g = c g := by
  change (c g * (ω g : ℂ)) / (ω g : ℂ) = c g
  exact mul_div_cancel_right₀ _ (complex_ofReal_weight_ne_zero g)

/-- The `g`-th coefficient of the point mass `single g c` is `c`. -/
@[simp] theorem coeff_single_self (g : G) (c : ℂ) : (single (ω := ω) g c).coeff g = c := by
  rw [coeff_def, ofWeightedConv_single_self,
    mul_div_cancel_right₀ _ (complex_ofReal_weight_ne_zero g)]

/-- The weighted $\ell^1_\omega$ norm of `single g c` is `‖c‖ * ω g`. -/
@[simp] theorem norm_single (g : G) (c : ℂ) : ‖single (ω := ω) g c‖ = ‖c‖ * ω g := by
  classical
  rw [← norm_ofWeightedConv, ofWeightedConv_single, lp.norm_single zero_lt_one, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (IsSubmultiplicativeWeight.nonneg ω g)]

/-- The weighted $\ell^1_\omega$ norm of a sum of two point masses at distinct indices is the sum
of their weighted norms. -/
theorem norm_single_add_single_of_ne {g₁ g₂ : G} (hne : g₁ ≠ g₂) (c₁ c₂ : ℂ) :
    ‖single (ω := ω) g₁ c₁ + single g₂ c₂‖ = ‖c₁‖ * ω g₁ + ‖c₂‖ * ω g₂ := by
  classical
  rw [← tsum_norm_mul_weight, tsum_eq_sum (s := ({g₁, g₂} : Finset G))]
  · rw [Finset.sum_pair hne, coeff_add, coeff_add, coeff_single_self, coeff_single_of_ne c₂ hne,
      coeff_single_of_ne c₁ hne.symm, coeff_single_self, add_zero, zero_add]
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    rw [coeff_add, coeff_single_of_ne c₁ hg.1, coeff_single_of_ne c₂ hg.2, add_zero, norm_zero,
      zero_mul]

/-- Unconditional `HasSum` expansion: every `a : WeightedAddLpOneAlgebra G ω` is the weighted
$\ell^1_\omega$-norm sum of its point masses `single g (a.coeff g)`. -/
theorem hasSum_single (a : WeightedAddLpOneAlgebra G ω) :
    HasSum (fun g : G ↦ single (ω := ω) g (a.coeff g)) a := by
  classical
  have hsingle (g : G) :
      (linearIsometryEquiv G ω).symm (lp.single 1 g (a.ofWeightedConv g)) =
        single (ω := ω) g (a.coeff g) := by
    rw [linearIsometryEquiv_symm_apply, single_def, ofWeightedConv_eq_coeff_mul]
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    linearIsometryEquiv_symm_apply, toWeightedConv_ofWeightedConv, hsingle] using
    (lp.hasSum_single (p := 1) ENNReal.one_ne_top a.ofWeightedConv).mapL
      (linearIsometryEquiv G ω).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The `0`-coordinate of `(1 : WeightedAddLpOneAlgebra G ω).ofWeightedConv` is `1`. -/
@[simp] theorem ofWeightedConv_one_zero :
    (1 : WeightedAddLpOneAlgebra G ω).ofWeightedConv 0 = 1 := by
  rw [one_def, ofWeightedConv_single_self, IsSubmultiplicativeWeight.map_zero (ω := ω),
    Complex.ofReal_one, mul_one]

/-- The `0`-coefficient of `1 : WeightedAddLpOneAlgebra G ω` is `1`. -/
@[simp] theorem coeff_one_zero : (1 : WeightedAddLpOneAlgebra G ω).coeff 0 = 1 :=
  coeff_single_self 0 1

/-- The unit `1 = single 0 1` has weighted $\ell^1_\omega$ norm `1`. -/
instance instNormOneClass : NormOneClass (WeightedAddLpOneAlgebra G ω) where
  norm_one := by
    rw [one_def, norm_single, norm_one, IsSubmultiplicativeWeight.map_zero (ω := ω), mul_one]

end WeightAPI

/-! ### Weighted discrete convolution Banach algebra -/

section AddGroupAux
variable {G : Type*} [AddGroup G] {ω : G → ℝ}

private theorem hasSum_tsum_norm_ofWeightedConv_mul_sub (a b : WeightedAddLpOneAlgebra G ω) :
    HasSum (fun g : G ↦ ∑' h : G, ‖a.ofWeightedConv h‖ * ‖b.ofWeightedConv (g - h)‖)
      (‖a‖ * ‖b‖) := by
  have ha : Summable fun h : G ↦ ‖‖a.ofWeightedConv h‖‖ := by
    simpa using summable_norm_ofWeightedConv a
  have hb : Summable fun h : G ↦ ‖‖b.ofWeightedConv h‖‖ := by
    simpa using summable_norm_ofWeightedConv b
  simpa only [tsum_norm_ofWeightedConv] using DiscreteConvolution.hasSum_tsum_mul_sub ha hb

private theorem summable_norm_ofWeightedConv_mul_sub (a b : WeightedAddLpOneAlgebra G ω)
    (g : G) :
    Summable fun h : G ↦ ‖a.ofWeightedConv h‖ * ‖b.ofWeightedConv (g - h)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun h ↦ mul_le_mul_of_nonneg_left (norm_ofWeightedConv_apply_le b (g - h)) (norm_nonneg _))
    ((summable_norm_ofWeightedConv a).mul_right ‖b‖)

end AddGroupAux

section AddGroup
variable {G : Type*} [AddGroup G] {ω : G → ℝ} [IsSubmultiplicativeWeight ω]

private theorem summable_norm_coeff_mul_sub (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    Summable fun h : G ↦ ‖a.coeff h * b.coeff (g - h)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ ?_)
    ((summable_norm_ofWeightedConv_mul_sub a b g).mul_left (ω g)⁻¹)
  have hωpos : 0 < ω g := IsSubmultiplicativeWeight.pos g
  have hsub : ω g ≤ ω (g - h) * ω h := by
    simpa only [sub_add_cancel] using IsSubmultiplicativeWeight.submul (ω := ω) (g - h) h
  calc ‖a.coeff h * b.coeff (g - h)‖
      = (ω g)⁻¹ * (ω g * (‖a.coeff h‖ * ‖b.coeff (g - h)‖)) := by
        rw [norm_mul, inv_mul_cancel_left₀ hωpos.ne']
    _ ≤ (ω g)⁻¹ * ((ω (g - h) * ω h) * (‖a.coeff h‖ * ‖b.coeff (g - h)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub (by positivity))
          (inv_nonneg.2 hωpos.le)
    _ = (ω g)⁻¹ * (‖a.ofWeightedConv h‖ * ‖b.ofWeightedConv (g - h)‖) := by
        rw [norm_ofWeightedConv_apply, norm_ofWeightedConv_apply]; ring

/-- For `a, b : WeightedAddLpOneAlgebra G ω` and `g : G`, `h ↦ a.coeff h * b.coeff (g - h)` is
summable. -/
theorem summable_coeff_mul_sub (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    Summable fun h : G ↦ a.coeff h * b.coeff (g - h) :=
  (summable_norm_coeff_mul_sub a b g).of_norm

private theorem norm_weightedConv_term_le (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    ‖(ω g : ℂ) * ∑' h : G, a.coeff h * b.coeff (g - h)‖ ≤
      ∑' h : G, ‖a.ofWeightedConv h‖ * ‖b.ofWeightedConv (g - h)‖ := by
  have hωpos : 0 ≤ ω g := IsSubmultiplicativeWeight.nonneg ω g
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hωpos]
  calc ω g * ‖∑' h : G, a.coeff h * b.coeff (g - h)‖
      ≤ ω g * ∑' h : G, ‖a.coeff h * b.coeff (g - h)‖ :=
        mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (summable_norm_coeff_mul_sub a b g)) hωpos
    _ = ∑' h : G, ω g * (‖a.coeff h‖ * ‖b.coeff (g - h)‖) := by
        rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by rw [norm_mul]
    _ ≤ ∑' h : G, ‖a.ofWeightedConv h‖ * ‖b.ofWeightedConv (g - h)‖ := by
        refine (((summable_norm_coeff_mul_sub a b g).mul_left (ω g)).congr
          fun _ ↦ by rw [norm_mul]).tsum_le_tsum
          (fun h ↦ ?_) (summable_norm_ofWeightedConv_mul_sub a b g)
        have hsub : ω g ≤ ω (g - h) * ω h := by
          simpa only [sub_add_cancel] using IsSubmultiplicativeWeight.submul (ω := ω) (g - h) h
        calc ω g * (‖a.coeff h‖ * ‖b.coeff (g - h)‖)
            ≤ (ω (g - h) * ω h) * (‖a.coeff h‖ * ‖b.coeff (g - h)‖) :=
              mul_le_mul_of_nonneg_right hsub (by positivity)
          _ = (‖a.coeff h‖ * ω h) * (‖b.coeff (g - h)‖ * ω (g - h)) := by ring
          _ = ‖a.ofWeightedConv h‖ * ‖b.ofWeightedConv (g - h)‖ := by
              rw [norm_ofWeightedConv_apply, norm_ofWeightedConv_apply]

private theorem memℓp_weightedConv (a b : WeightedAddLpOneAlgebra G ω) :
    Memℓp (fun g : G ↦ (ω g : ℂ) * ∑' h : G, a.coeff h * b.coeff (g - h)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_weightedConv_term_le a b) (hasSum_tsum_norm_ofWeightedConv_mul_sub a b).summable

/-- Weighted discrete additive convolution on `WeightedAddLpOneAlgebra G ω`:
`(a * b).coeff g = ∑' h : G, a.coeff h * b.coeff (g - h)`. -/
instance instMul : Mul (WeightedAddLpOneAlgebra G ω) where
  mul a b := toWeightedConv ⟨fun g ↦ (ω g : ℂ) * ∑' h : G, a.coeff h * b.coeff (g - h),
    by exact memℓp_weightedConv a b⟩

/-- Coordinatewise discrete convolution formula for `(a * b).coeff g`. -/
@[simp, grind =] theorem coeff_mul_apply (a b : WeightedAddLpOneAlgebra G ω) (g : G) :
    (a * b).coeff g = ∑' h : G, a.coeff h * b.coeff (g - h) := by
  change ((ω g : ℂ) * ∑' h : G, a.coeff h * b.coeff (g - h)) / (ω g : ℂ) = _
  exact mul_div_cancel_left₀ _ (complex_ofReal_weight_ne_zero g)

/-- Submultiplicativity of the weighted $\ell^1_\omega$ norm under discrete convolution:
`‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : WeightedAddLpOneAlgebra G ω) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  hasSum_le (norm_weightedConv_term_le a b) (hasSum_norm_ofWeightedConv (a * b))
    (hasSum_tsum_norm_ofWeightedConv_mul_sub a b)

/-- Product of point masses on a general additive group with a submultiplicative weight:
`single g₁ c₁ * single g₂ c₂ = single (g₂ + g₁) (c₁ * c₂)`. -/
theorem single_mul_single_rev (g₁ g₂ : G) (c₁ c₂ : ℂ) :
    single (ω := ω) g₁ c₁ * single g₂ c₂ = single (g₂ + g₁) (c₁ * c₂) := by
  apply ext_coeff; intro g; rw [coeff_mul_apply, tsum_eq_single g₁]
  · rw [coeff_single_self]
    by_cases hg : g - g₁ = g₂
    · rw [hg, coeff_single_self, sub_eq_iff_eq_add.mp hg, coeff_single_self]
    · rw [coeff_single_of_ne c₂ hg, mul_zero,
        coeff_single_of_ne (c₁ * c₂) fun h ↦ hg (sub_eq_iff_eq_add.mpr h)]
  · intro h hh; rw [coeff_single_of_ne c₁ hh, zero_mul]

private theorem mul_assoc_aux (a b c : WeightedAddLpOneAlgebra G ω) :
    a * b * c = a * (b * c) := by
  apply ext_coeff; intro g
  let F : G × G → ℂ := fun p ↦ a.coeff p.1 * b.coeff p.2 * c.coeff (g - p.1 - p.2)
  have hF : Summable F := by
    have hωpos : 0 < ω g := IsSubmultiplicativeWeight.pos g
    have hab : Summable fun p : G × G ↦ ‖a.ofWeightedConv p.1‖ * ‖b.ofWeightedConv p.2‖ :=
      (summable_norm_ofWeightedConv a).mul_of_nonneg (summable_norm_ofWeightedConv b)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      ((hab.mul_right ‖c‖).mul_left (ω g)⁻¹)
    have hsub1 : ω g ≤ ω (g - p.1) * ω p.1 := by
      simpa only [sub_add_cancel] using IsSubmultiplicativeWeight.submul (ω := ω) (g - p.1) p.1
    have hsub2 : ω (g - p.1) ≤ ω (g - p.1 - p.2) * ω p.2 := by
      simpa only [sub_add_cancel] using
        IsSubmultiplicativeWeight.submul (ω := ω) (g - p.1 - p.2) p.2
    have hsub : ω g ≤ ω p.1 * ω p.2 * ω (g - p.1 - p.2) := by
      calc ω g ≤ ω (g - p.1) * ω p.1 := hsub1
        _ ≤ (ω (g - p.1 - p.2) * ω p.2) * ω p.1 :=
          mul_le_mul_of_nonneg_right hsub2 (IsSubmultiplicativeWeight.nonneg ω p.1)
        _ = ω p.1 * ω p.2 * ω (g - p.1 - p.2) := by ring
    calc ‖F p‖
        = (ω g)⁻¹ * (ω g * (‖a.coeff p.1‖ * ‖b.coeff p.2‖ * ‖c.coeff (g - p.1 - p.2)‖)) := by
          simp only [F, norm_mul, inv_mul_cancel_left₀ hωpos.ne']
      _ ≤ (ω g)⁻¹ * ((ω p.1 * ω p.2 * ω (g - p.1 - p.2)) *
            (‖a.coeff p.1‖ * ‖b.coeff p.2‖ * ‖c.coeff (g - p.1 - p.2)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub (by positivity))
            (inv_nonneg.2 hωpos.le)
      _ = (ω g)⁻¹ * ((‖a.coeff p.1‖ * ω p.1) * (‖b.coeff p.2‖ * ω p.2) *
            (‖c.coeff (g - p.1 - p.2)‖ * ω (g - p.1 - p.2))) := by ring
      _ ≤ (ω g)⁻¹ * (‖a.ofWeightedConv p.1‖ * ‖b.ofWeightedConv p.2‖ * ‖c‖) := by
          rw [← norm_ofWeightedConv_apply a p.1, ← norm_ofWeightedConv_apply b p.2,
            ← norm_ofWeightedConv_apply c (g - p.1 - p.2)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hωpos.le)
          exact mul_le_mul_of_nonneg_left (norm_ofWeightedConv_apply_le c _) (by positivity)
  have hrhs : (∑' p : G × G, F p) = (a * (b * c)).coeff g := by
    rw [hF.tsum_prod, coeff_mul_apply]
    refine tsum_congr fun u ↦ ?_
    rw [coeff_mul_apply]
    refine (tsum_congr fun v ↦ mul_assoc _ _ _).trans ?_
    exact (summable_coeff_mul_sub b c (g - u)).tsum_mul_left (a.coeff u)
  let e : G × G ≃ G × G :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun p ↦ (p.2 + p.1, p.1), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have he : (∑' p : G × G, F (e p)) = ∑' p : G × G, F p := e.tsum_eq F
  have he_prod : (∑' p : G × G, F (e p)) = ∑' w : G, ∑' u : G, F (e (w, u)) :=
    (e.summable_iff.2 hF).tsum_prod
  have hsub (w u : G) : g - u - (w - u) = g - w := by simp [sub_eq_add_neg, neg_add_rev, add_assoc]
  have hlhs : (∑' p : G × G, F p) = (a * b * c).coeff g := by
    rw [← he, he_prod, coeff_mul_apply]
    refine tsum_congr fun w ↦ ?_
    rw [coeff_mul_apply]
    refine (tsum_congr fun u ↦ ?_).trans
      ((summable_coeff_mul_sub a b w).tsum_mul_right (c.coeff (g - w)))
    exact congrArg (fun x ↦ a.coeff u * b.coeff (w - u) * c.coeff x) (hsub w u)
  exact hlhs.symm.trans hrhs

private theorem one_mul_aux (a : WeightedAddLpOneAlgebra G ω) : 1 * a = a := by
  apply ext_coeff; intro g
  rw [coeff_mul_apply, tsum_eq_single 0 (fun h hh ↦ by rw [coeff_one_of_ne hh, zero_mul])]
  simp

private theorem mul_one_aux (a : WeightedAddLpOneAlgebra G ω) : a * 1 = a := by
  apply ext_coeff; intro g
  rw [coeff_mul_apply, tsum_eq_single g
    (fun h hh ↦ by rw [coeff_one_of_ne (sub_ne_zero.2 hh.symm), mul_zero])]
  simp

/-- Unital Banach ring structure on `WeightedAddLpOneAlgebra G ω` for any additive group `G`
and submultiplicative weight `ω`. -/
instance instNormedRing : NormedRing (WeightedAddLpOneAlgebra G ω) where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by exact one_mul_aux a
  mul_one a := by exact mul_one_aux a
  left_distrib a b c := by
    apply ext_coeff; intro g; simp only [coeff_mul_apply, coeff_add, mul_add]
    exact (summable_coeff_mul_sub a b g).tsum_add (summable_coeff_mul_sub a c g)
  right_distrib a b c := by
    apply ext_coeff; intro g; simp only [coeff_mul_apply, coeff_add, add_mul]
    exact (summable_coeff_mul_sub a c g).tsum_add (summable_coeff_mul_sub b c g)
  zero_mul a := by apply ext_coeff; intro g; simp
  mul_zero a := by apply ext_coeff; intro g; simp
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

/-- Unital complex Banach algebra structure on `WeightedAddLpOneAlgebra G ω`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (WeightedAddLpOneAlgebra G ω) :=
  { Algebra.ofModule
      (fun c a b ↦ by
        apply ext_coeff; intro g; simp only [coeff_mul_apply, coeff_smul, mul_assoc]
        exact (summable_coeff_mul_sub a b g).tsum_mul_left c)
      (fun c a b ↦ by
        apply ext_coeff; intro g; simp only [coeff_mul_apply, coeff_smul, mul_left_comm]
        exact (summable_coeff_mul_sub a b g).tsum_mul_left c) with
    norm_smul_le := norm_smul_le }

/-- The scalar embedding `algebraMap ℂ (WeightedAddLpOneAlgebra G ω) c` equals `single 0 c`. -/
@[simp] theorem algebraMap_eq_single (c : ℂ) :
    algebraMap ℂ (WeightedAddLpOneAlgebra G ω) c = single 0 c := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, mul_one]

end AddGroup

section AddCommGroup
variable {G : Type*} [AddCommGroup G] {ω : G → ℝ} [IsSubmultiplicativeWeight ω]

/-- When `G` is abelian, `WeightedAddLpOneAlgebra G ω` is a commutative Banach algebra. -/
instance instNormedCommRing : NormedCommRing (WeightedAddLpOneAlgebra G ω) where
  __ := instNormedRing
  mul_comm a b := by
    apply ext_coeff; intro g; simp only [coeff_mul_apply]
    exact ((Equiv.subLeft g).tsum_eq _).symm.trans
      (tsum_congr fun k ↦ by simp [Equiv.subLeft_apply, mul_comm])

/-- Product of point masses on an additive commutative group with a submultiplicative weight:
`single g₁ c₁ * single g₂ c₂ = single (g₁ + g₂) (c₁ * c₂)`. -/
@[simp] theorem single_mul_single (g₁ g₂ : G) (c₁ c₂ : ℂ) :
    single (ω := ω) g₁ c₁ * single g₂ c₂ = single (g₁ + g₂) (c₁ * c₂) := by
  rw [single_mul_single_rev, add_comm]

end AddCommGroup

/-! ### Bounded weighted Fourier multipliers -/

section WeightedMultipliers

private theorem memℓp_mul_symbol {G : Type*} (m : G → ℂ) (M : ℝ) (hm : ∀ g, ‖m g‖ ≤ M)
    {ω : G → ℝ} (a : WeightedAddLpOneAlgebra G ω) :
    Memℓp (fun g : G ↦ m g * a.ofWeightedConv g) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun g ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm g) (norm_nonneg _))
    (a.summable_norm_ofWeightedConv.mul_left M)

private theorem norm_toWeightedConv_mul_symbol_le {G : Type*} {ω : G → ℝ}
    (m : G → ℂ) (M : ℝ) (hm : ∀ g, ‖m g‖ ≤ M) (a : WeightedAddLpOneAlgebra G ω) :
    ‖(toWeightedConv ⟨fun g : G ↦ m g * a.ofWeightedConv g, memℓp_mul_symbol m M hm a⟩ :
      WeightedAddLpOneAlgebra G ω)‖ ≤ M * ‖a‖ :=
  hasSum_le
    (fun g ↦ by
      change ‖m g * a.ofWeightedConv g‖ ≤ M * ‖a.ofWeightedConv g‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hm g) (norm_nonneg _))
    (hasSum_norm_ofWeightedConv _) ((hasSum_norm_ofWeightedConv a).mul_left M)

variable {G : Type*} {ω : G → ℝ}

/-- The bounded linear diagonal multiplier on `WeightedAddLpOneAlgebra G ω` multiplying each
coordinate `g` by `m g`, where `‖m g‖ ≤ M` uniformly. -/
def weightedMultiplier (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ g, ‖m g‖ ≤ M) :
    WeightedAddLpOneAlgebra G ω →L[ℂ] WeightedAddLpOneAlgebra G ω where
  toFun a :=
    toWeightedConv ⟨fun g : G ↦ m g * a.ofWeightedConv g, by exact memℓp_mul_symbol m M hm a⟩
  map_add' a b := by ext g; simp [mul_add]
  map_smul' c a := by ext g; simp [mul_left_comm]
  cont := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun a b ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, show
      (toWeightedConv ⟨fun g : G ↦ m g * a.ofWeightedConv g,
          by exact memℓp_mul_symbol m M hm a⟩ :
        WeightedAddLpOneAlgebra G ω) -
        toWeightedConv ⟨fun g : G ↦ m g * b.ofWeightedConv g,
          by exact memℓp_mul_symbol m M hm b⟩ =
        toWeightedConv ⟨fun g : G ↦ m g * (a - b).ofWeightedConv g,
          by exact memℓp_mul_symbol m M hm (a - b)⟩ by
      ext g; simp [mul_sub]]
    exact norm_toWeightedConv_mul_symbol_le m M hm (a - b)

/-- Coordinatewise `ofWeightedConv` action of `weightedMultiplier`. -/
@[simp, grind =] theorem ofWeightedConv_weightedMultiplier_apply (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ g, ‖m g‖ ≤ M) (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    (weightedMultiplier (ω := ω) m M hM hm a).ofWeightedConv g = m g * a.ofWeightedConv g := (rfl)

/-- Coefficient formula for `weightedMultiplier`:
`(weightedMultiplier m ... a).coeff g = m g * a.coeff g`. -/
@[simp, grind =] theorem coeff_weightedMultiplier_apply (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ g, ‖m g‖ ≤ M) (a : WeightedAddLpOneAlgebra G ω) (g : G) :
    (weightedMultiplier (ω := ω) m M hM hm a).coeff g = m g * a.coeff g := by
  rw [coeff_def, ofWeightedConv_weightedMultiplier_apply, mul_div_assoc, coeff_def]

/-- Norm bound for a weighted multiplier acting on `a : WeightedAddLpOneAlgebra G ω`. -/
theorem norm_weightedMultiplier_le (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ g, ‖m g‖ ≤ M)
    (a : WeightedAddLpOneAlgebra G ω) :
    ‖weightedMultiplier (ω := ω) m M hM hm a‖ ≤ M * ‖a‖ :=
  norm_toWeightedConv_mul_symbol_le m M hm a

/-- Operator norm bound for a weighted multiplier on `WeightedAddLpOneAlgebra G ω`. -/
theorem opNorm_weightedMultiplier_le (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M) (hm : ∀ g, ‖m g‖ ≤ M) :
    ‖weightedMultiplier (G := G) (ω := ω) m M hM hm‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (norm_weightedMultiplier_le m M hM hm)

/-- A weighted multiplier with unimodular symbol (`∀ g, ‖m g‖ = 1`) is an isometry. -/
theorem norm_weightedMultiplier_eq_of_norm_eq_one (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ g, ‖m g‖ ≤ M) (h1 : ∀ g, ‖m g‖ = 1) (a : WeightedAddLpOneAlgebra G ω) :
    ‖weightedMultiplier (ω := ω) m M hM hm a‖ = ‖a‖ := by
  rw [← tsum_norm_ofWeightedConv, ← tsum_norm_ofWeightedConv]
  exact tsum_congr fun g ↦ by
    rw [ofWeightedConv_weightedMultiplier_apply, norm_mul, h1 g, one_mul]

/-- Composition of two weighted multipliers multiplies their symbols pointwise. -/
theorem weightedMultiplier_comp (m₁ m₂ : G → ℂ) (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hm₁ : ∀ g, ‖m₁ g‖ ≤ M₁) (hm₂ : ∀ g, ‖m₂ g‖ ≤ M₂) :
    (weightedMultiplier (G := G) (ω := ω) m₁ M₁ hM₁ hm₁).comp
        (weightedMultiplier m₂ M₂ hM₂ hm₂) =
      weightedMultiplier (fun g ↦ m₁ g * m₂ g) (M₁ * M₂) (mul_nonneg hM₁ hM₂)
        (fun g ↦ by rw [norm_mul]; exact mul_le_mul (hm₁ g) (hm₂ g) (norm_nonneg _) hM₁) := by
  ext a g; simp [mul_assoc]

/-- The constant-`1` weighted multiplier is the identity operator. -/
@[simp] theorem weightedMultiplier_one (M : ℝ) (hM : 0 ≤ M) (hm : ∀ _ : G, ‖(1 : ℂ)‖ ≤ M) :
    weightedMultiplier (G := G) (ω := ω) (fun _ ↦ (1 : ℂ)) M hM hm =
      ContinuousLinearMap.id ℂ _ := by
  ext a g; simp

/-- Action of `weightedMultiplier` on a point mass `single g c`. -/
@[simp] theorem weightedMultiplier_single (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ g, ‖m g‖ ≤ M) (g : G) (c : ℂ) :
    weightedMultiplier (ω := ω) m M hM hm (single g c) = single g (m g * c) := by
  ext h
  rw [ofWeightedConv_weightedMultiplier_apply]
  by_cases hhg : h = g
  · subst hhg; simp
  · simp [ofWeightedConv_single_of_ne _ hhg]

section MulHomMultiplier
variable [AddGroup G] [IsSubmultiplicativeWeight ω]

/-- A weighted multiplier whose symbol is multiplicative (`m (g₁ + g₂) = m g₁ * m g₂`) preserves
discrete convolution products. -/
theorem weightedMultiplier_mul_of_isHom (m : G → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ g, ‖m g‖ ≤ M) (hm_mul : ∀ g₁ g₂ : G, m (g₁ + g₂) = m g₁ * m g₂)
    (a b : WeightedAddLpOneAlgebra G ω) :
    weightedMultiplier (ω := ω) m M hM hm (a * b) =
      weightedMultiplier m M hM hm a * weightedMultiplier m M hM hm b := by
  apply ext_coeff; intro g
  simp only [coeff_weightedMultiplier_apply, coeff_mul_apply]
  refine ((summable_coeff_mul_sub a b g).tsum_mul_left (m g)).symm.trans (tsum_congr fun h ↦ ?_)
  have hm_eq : m g = m h * m (g - h) := by
    simpa only [sub_add_cancel] using hm_mul (g - h) h |>.trans (mul_comm _ _)
  rw [hm_eq]; ring

end MulHomMultiplier
end WeightedMultipliers

/-! ### Exponential weights on `ℤ` and sharpness witnesses -/

section ExponentialWitnesses

/-- The symmetric exponential weight `k ↦ ν ^ |k|` on `ℤ`. -/
def expAbsWeight (ν : ℝ) (k : ℤ) : ℝ := ν ^ k.natAbs

/-- Definitional equation for `expAbsWeight`. -/
theorem expAbsWeight_def (ν : ℝ) (k : ℤ) : expAbsWeight ν k = ν ^ k.natAbs := (rfl)

/-- For `1 ≤ ν`, `expAbsWeight ν` is a positive submultiplicative weight on `ℤ`. -/
theorem isSubmultiplicativeWeight_expAbsWeight {ν : ℝ} (hν : 1 ≤ ν) :
    IsSubmultiplicativeWeight (expAbsWeight ν) where
  pos k := pow_pos (lt_of_lt_of_le zero_lt_one hν) _
  map_zero := by simp [expAbsWeight_def]
  submul k l := by
    simp only [expAbsWeight_def, ← pow_add]
    exact pow_le_pow_right₀ hν (Int.natAbs_add_le k l)

/-- On `ℤ` with weight `expAbsWeight 2`, `single 1 1 * single (-1) 1 = 1` has norm `1`, strictly
smaller than `‖single 1 1‖ * ‖single (-1) 1‖ = 4` (strict submultiplicativity witness). -/
theorem witness_expAbsWeight_two_strict_submul :
    let hω : IsSubmultiplicativeWeight (expAbsWeight 2) :=
      isSubmultiplicativeWeight_expAbsWeight (by norm_num)
    let a : WeightedAddLpOneAlgebra ℤ (expAbsWeight 2) := single (1 : ℤ) 1
    let b : WeightedAddLpOneAlgebra ℤ (expAbsWeight 2) := single (-1 : ℤ) 1
    a * b = 1 ∧ ‖a * b‖ = 1 ∧ ‖a‖ * ‖b‖ = 4 ∧ ‖a * b‖ < ‖a‖ * ‖b‖ := by
  intro hω a b
  have hmul : a * b = 1 := by
    simp [a, b, single_mul_single, one_def]
  have ha : ‖a‖ = 2 := by simp [a, expAbsWeight_def]
  have hb : ‖b‖ = 2 := by simp [b, expAbsWeight_def]
  refine ⟨hmul, ?_, ?_, ?_⟩
  · rw [hmul, norm_one]
  · rw [ha, hb]; norm_num
  · rw [hmul, norm_one, ha, hb]; norm_num

/-- For `ν = 1 / 2 < 1`, `expAbsWeight (1 / 2)` is not submultiplicative (sharpness of `1 ≤ ν`). -/
theorem witness_expAbsWeight_half_not_submul :
    ¬ IsSubmultiplicativeWeight (expAbsWeight (1 / 2 : ℝ)) := by
  intro h
  have hsub := h.submul 1 (-1)
  simp [expAbsWeight_def] at hsub
  norm_num at hsub

end ExponentialWitnesses

end WeightedAddLpOneAlgebra
end DiscreteConvolution
