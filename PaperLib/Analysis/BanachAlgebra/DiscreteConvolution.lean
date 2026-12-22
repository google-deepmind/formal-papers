/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Discrete $\ell^1(M, \mathbb{K})$ Monoid Convolution and Causal Disk Wiener Algebras

This module constructs the discrete unital Banach convolution algebra
`DiscreteConvolution.MonoidLpOneAlgebra 𝕜 M` on an arbitrary multiplicative monoid `M` (requiring
neither inverses, cancellation, nor commutativity) over any complete nontrivially normed field `𝕜`,
and specializes it to the causal disk Wiener algebra
`DiscreteConvolution.NatLpOneAlgebra := MonoidLpOneAlgebra ℂ (Multiplicative ℕ)`.

Wrapping `lp (fun _ : M ↦ 𝕜) 1` via `toConv`/`ofConv` prevents collision with Mathlib's pointwise
operations on `lp` while inheriting the Banach space geometry isometrically. Partitioning `M × M`
into the multiplication fibers `{p : M × M // p.1 * p.2 = m}` via `HasSum.tsum_fiberwise`
establishes fiberwise summability, $\ell^1$-membership, submultiplicativity `‖a * b‖ ≤ ‖a‖ * ‖b‖`,
associativity (via `HasSum.tsum_fiberwise` on `M × M × M`), the identity `1 = single 1 1` with
`‖1‖ = 1`, point-mass multiplication `single m₁ c₁ * single m₂ c₂ = single (m₁ * m₂) (c₁ * c₂)`,
and the `NormedRing`, `NormedAlgebra`, and (when `[CommMonoid M]`) `NormedCommRing` instances. We
also construct the canonical dense isometric embedding
`ofMonoidAlgebra : MonoidAlgebra 𝕜 M →ₐ[𝕜] MonoidLpOneAlgebra 𝕜 M` and provide concrete witnesses
on `Equiv.Perm (Fin 3)`, `Multiplicative ℕ`, and `Function.End (Fin 2)`.

Specializing to `NatLpOneAlgebra` yields the finite Cauchy sum formula `ofConv_mul_ofAdd`, the
forward shift generator `shift = single 1 1` with norm-convergent shift-power series, closed-disk
power series evaluation `diskEval` together with continuity on `Metric.closedBall (0 : ℂ) 1`,
holomorphy on `Metric.ball (0 : ℂ) 1`, and Taylor uniqueness, the bijection between Gelfand
characters and `Metric.closedBall (0 : ℂ) 1`, and the causal Wiener--Gelfand closed-disk
invertibility theorem, complex spectrum formula, and separating shift-resolvent witnesses.

## Main declarations

* `DiscreteConvolution.MonoidLpOneAlgebra`,
  `DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv`,
  `DiscreteConvolution.MonoidLpOneAlgebra.single`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_single_add_single_of_ne`,
  `DiscreteConvolution.MonoidLpOneAlgebra.hasSum_single`: Banach space carrier, isometric
  identification with `lp (fun _ : M ↦ 𝕜) 1`, point masses, and unconditional $\ell^1$ expansion.
* `DiscreteConvolution.MonoidLpOneAlgebra.summable_ofConv_mul_fiber`,
  `DiscreteConvolution.MonoidLpOneAlgebra.ofConv_mul_apply`,
  `DiscreteConvolution.MonoidLpOneAlgebra.ofConv_mul_ofAdd`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_mul_le`,
  `DiscreteConvolution.MonoidLpOneAlgebra.single_mul_single`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instNormedRing`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instNormedAlgebra`,
  `DiscreteConvolution.MonoidLpOneAlgebra.instNormedCommRing`: monoid convolution Banach algebra.
* `DiscreteConvolution.MonoidLpOneAlgebra.ofMonoidAlgebra`,
  `DiscreteConvolution.MonoidLpOneAlgebra.ofMonoidAlgebra_single`,
  `DiscreteConvolution.MonoidLpOneAlgebra.ofConv_ofMonoidAlgebra`,
  `DiscreteConvolution.MonoidLpOneAlgebra.ofMonoidAlgebra_eq_sum`,
  `DiscreteConvolution.MonoidLpOneAlgebra.ofMonoidAlgebra_injective`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_ofMonoidAlgebra`,
  `DiscreteConvolution.MonoidLpOneAlgebra.denseRange_ofMonoidAlgebra`,
  `DiscreteConvolution.MonoidLpOneAlgebra.isUnit_ofMonoidAlgebra_of_isUnit`,
  `DiscreteConvolution.MonoidLpOneAlgebra.isUnit_single_units`,
  `DiscreteConvolution.MonoidLpOneAlgebra.isUnit_single_of_isUnit`: dense embedding and units.
* `DiscreteConvolution.MonoidLpOneAlgebra.not_comm_perm_fin_three`,
  `DiscreteConvolution.MonoidLpOneAlgebra.witness_perm_fin_three_unit_and_norm`,
  `DiscreteConvolution.MonoidLpOneAlgebra.witness_multiplicative_nat_mul_norm`,
  `DiscreteConvolution.MonoidLpOneAlgebra.not_isUnit_single_multiplicative_one`,
  `DiscreteConvolution.MonoidLpOneAlgebra.norm_mul_lt_mul_norm_multiplicative_nat`,
  `DiscreteConvolution.MonoidLpOneAlgebra.exists_zero_divisors_end_fin_two`: witnesses over `ℂ`.
* `DiscreteConvolution.NatLpOneAlgebra`, `DiscreteConvolution.NatLpOneAlgebra.toConv`,
  `DiscreteConvolution.NatLpOneAlgebra.linearIsometryEquiv`,
  `DiscreteConvolution.NatLpOneAlgebra.single`, `DiscreteConvolution.NatLpOneAlgebra.shift`,
  `DiscreteConvolution.NatLpOneAlgebra.shift_pow`,
  `DiscreteConvolution.NatLpOneAlgebra.tendsto_sum_range_smul_shift_pow`: causal
  $\ell^1(\mathbb{N}, \mathbb{C})$ specialization, point masses, and shift expansion.
* `DiscreteConvolution.NatLpOneAlgebra.diskEval`,
  `DiscreteConvolution.NatLpOneAlgebra.diskEvalAlgHom`,
  `DiscreteConvolution.NatLpOneAlgebra.norm_diskEval_le`,
  `DiscreteConvolution.NatLpOneAlgebra.continuousOn_diskEval_closedBall`,
  `DiscreteConvolution.NatLpOneAlgebra.hasFPowerSeriesOnBall_diskEval`,
  `DiscreteConvolution.NatLpOneAlgebra.analyticOnNhd_diskEval_ball`,
  `DiscreteConvolution.NatLpOneAlgebra.iteratedDeriv_diskEval_zero`,
  `DiscreteConvolution.NatLpOneAlgebra.diskEval_eqOn_ball_iff`: disk evaluation homomorphism,
  continuity on $\overline{\mathbb{D}}$, holomorphy on $\mathbb{D}$, and Taylor uniqueness.
* `DiscreteConvolution.NatLpOneAlgebra.norm_characterSpace_shift_le`,
  `DiscreteConvolution.NatLpOneAlgebra.characterSpace_apply_eq_diskEval`,
  `DiscreteConvolution.NatLpOneAlgebra.algHom_apply_eq_diskEval`,
  `DiscreteConvolution.NatLpOneAlgebra.characterSpaceEquivClosedBall`,
  `DiscreteConvolution.NatLpOneAlgebra.isUnit_iff_forall_diskEval_ne_zero`,
  `DiscreteConvolution.NatLpOneAlgebra.spectrum_eq_image_closedBall`,
  `DiscreteConvolution.NatLpOneAlgebra.not_isUnit_shift`,
  `DiscreteConvolution.NatLpOneAlgebra.isUnit_algebraMap_sub_shift_iff`: Gelfand character
  classification on $\overline{\mathbb{D}}$, causal Wiener--Gelfand invertibility, spectrum,
  and shift-resolvent witnesses.

## References

* S. Bochner and R. S. Phillips, "Absolutely Convergent Fourier Expansions for Non-Commutative
  Normed Rings", *The Annals of Mathematics*, **43**(3) (1942), 409,
  DOI `10.2307/1968800`.
* F. F. Bonsall and J. Duncan, *Complete Normed Algebras*, Springer, 1973,
  DOI `10.1007/978-3-642-65669-9`.
* A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 1990,
  DOI `10.1007/978-3-662-02652-6`.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  DOI `10.1007/978-1-4757-3828-5`.
* H. G. Dales, *Banach Algebras and Automatic Continuity*, Oxford University Press, 2001,
  DOI `10.1093/oso/9780198500131.001.0001`.
* J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007,
  DOI `10.1007/0-387-49763-3`.
* M. Izumi and S.-I. Izumi, "On absolute convergence of Fourier series", *Arkiv för Matematik*,
  **7**(2) (1967), 177–184, DOI `10.1007/bf02591034`.
* E. Kaniuth, *A Course in Commutative Banach Algebras*, Springer, 2008,
  DOI `10.1007/978-0-387-72476-8`.
* E. Liflyand, S. Samko, and R. Trigub, "The Wiener algebra of absolutely convergent Fourier
  integrals: an overview", *Analysis and Mathematical Physics*, **2**(1) (2012), 1–68,
  DOI `10.1007/s13324-012-0025-6`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal

namespace DiscreteConvolution

/-- The discrete $\ell^1(M, \mathbb{K})$ monoid convolution Banach algebra on a type `M` over a
nontrivially normed field `𝕜`, wrapping `lp (fun _ : M ↦ 𝕜) 1` via `toConv` and `ofConv`. -/
@[ext]
structure MonoidLpOneAlgebra (𝕜 M : Type*) [NontriviallyNormedField 𝕜] where
  /-- Regard an absolutely summable family on `M` as an element of the convolution algebra. -/
  toConv ::
  /-- The underlying `ℓ¹` family of an element of the discrete convolution algebra. -/
  ofConv : lp (fun _ : M ↦ 𝕜) 1

namespace MonoidLpOneAlgebra

/-! ### Banach space structure and point masses -/

section BanachSpace

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜]

/-- Unwrapping `toConv f` recovers the underlying $\ell^1$ family `f`. -/
@[simp] theorem ofConv_toConv (f : lp (fun _ : M ↦ 𝕜) 1) :
    (toConv f : MonoidLpOneAlgebra 𝕜 M).ofConv = f := (rfl)

/-- Wrapping `a.ofConv` via `toConv` recovers `a`. -/
@[simp] theorem toConv_ofConv (a : MonoidLpOneAlgebra 𝕜 M) : toConv a.ofConv = a := (rfl)

/-- `ofConv` is injective on `MonoidLpOneAlgebra 𝕜 M`. -/
theorem ofConv_injective :
    Function.Injective (ofConv : MonoidLpOneAlgebra 𝕜 M → lp (fun _ : M ↦ 𝕜) 1) :=
  fun _ _ ↦ MonoidLpOneAlgebra.ext

variable (𝕜 M) in
/-- Equivalence between `MonoidLpOneAlgebra 𝕜 M` and `lp (fun _ : M ↦ 𝕜) 1`. -/
@[expose] def equiv : MonoidLpOneAlgebra 𝕜 M ≃ lp (fun _ : M ↦ 𝕜) 1 :=
  ⟨ofConv, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `equiv 𝕜 M` is `ofConv`. -/
@[simp] theorem equiv_apply (a : MonoidLpOneAlgebra 𝕜 M) : equiv 𝕜 M a = a.ofConv := (rfl)

/-- Inverse evaluation of `equiv 𝕜 M` is `toConv`. -/
@[simp] theorem equiv_symm_apply (f : lp (fun _ : M ↦ 𝕜) 1) :
    (equiv 𝕜 M).symm f = toConv f := (rfl)

/-- Additive commutative group structure on `MonoidLpOneAlgebra 𝕜 M`. -/
instance instAddCommGroup : AddCommGroup (MonoidLpOneAlgebra 𝕜 M) :=
  (equiv 𝕜 M).addCommGroup

variable (𝕜 M) in
/-- Additive equivalence between `MonoidLpOneAlgebra 𝕜 M` and `lp (fun _ : M ↦ 𝕜) 1`. -/
@[expose] def addEquiv : MonoidLpOneAlgebra 𝕜 M ≃+ lp (fun _ : M ↦ 𝕜) 1 :=
  { equiv 𝕜 M with map_add' _ _ := rfl }

/-- Forward evaluation of `addEquiv 𝕜 M` is `ofConv`. -/
@[simp] theorem addEquiv_apply (a : MonoidLpOneAlgebra 𝕜 M) : addEquiv 𝕜 M a = a.ofConv := (rfl)

/-- Inverse evaluation of `addEquiv 𝕜 M` is `toConv`. -/
@[simp] theorem addEquiv_symm_apply (f : lp (fun _ : M ↦ 𝕜) 1) :
    (addEquiv 𝕜 M).symm f = toConv f := (rfl)

/-- Scalar module structure on `MonoidLpOneAlgebra 𝕜 M`. -/
instance instModule : Module 𝕜 (MonoidLpOneAlgebra 𝕜 M) := (addEquiv 𝕜 M).module 𝕜

/-- Every coordinate of `0 : MonoidLpOneAlgebra 𝕜 M` is `0`. -/
@[simp] theorem ofConv_zero_apply (m : M) : (0 : MonoidLpOneAlgebra 𝕜 M).ofConv m = 0 := (rfl)

/-- Addition in `MonoidLpOneAlgebra 𝕜 M` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_add_apply (a b : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    (a + b).ofConv m = a.ofConv m + b.ofConv m := (rfl)

/-- Negation in `MonoidLpOneAlgebra 𝕜 M` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_neg_apply (a : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    (-a).ofConv m = -a.ofConv m := (rfl)

/-- Subtraction in `MonoidLpOneAlgebra 𝕜 M` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_sub_apply (a b : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    (a - b).ofConv m = a.ofConv m - b.ofConv m := (rfl)

/-- Scalar multiplication in `MonoidLpOneAlgebra 𝕜 M` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_smul_apply (c : 𝕜) (a : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    (c • a).ofConv m = c * a.ofConv m := (rfl)

/-- Finite sums in `MonoidLpOneAlgebra 𝕜 M` act coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_sum_apply {ι : Type*} (s : Finset ι) (f : ι → MonoidLpOneAlgebra 𝕜 M)
    (m : M) : (∑ i ∈ s, f i).ofConv m = ∑ i ∈ s, (f i).ofConv m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

variable (𝕜 M) in
/-- Linear equivalence between `MonoidLpOneAlgebra 𝕜 M` and `lp (fun _ : M ↦ 𝕜) 1`. -/
@[expose] def linearEquiv : MonoidLpOneAlgebra 𝕜 M ≃ₗ[𝕜] lp (fun _ : M ↦ 𝕜) 1 :=
  { addEquiv 𝕜 M with map_smul' _ _ := rfl }

/-- Forward evaluation of `linearEquiv 𝕜 M` is `ofConv`. -/
@[simp] theorem linearEquiv_apply (a : MonoidLpOneAlgebra 𝕜 M) :
    linearEquiv 𝕜 M a = a.ofConv := (rfl)

/-- Inverse evaluation of `linearEquiv 𝕜 M` is `toConv`. -/
@[simp] theorem linearEquiv_symm_apply (f : lp (fun _ : M ↦ 𝕜) 1) :
    (linearEquiv 𝕜 M).symm f = toConv f := (rfl)

/-- Normed additive commutative group structure on `MonoidLpOneAlgebra 𝕜 M` induced by `ofConv`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MonoidLpOneAlgebra 𝕜 M) :=
  NormedAddCommGroup.induced _ _ (linearEquiv 𝕜 M : MonoidLpOneAlgebra 𝕜 M ≃ₗ[𝕜] _)
    (linearEquiv 𝕜 M).injective

/-- Normed vector space structure on `MonoidLpOneAlgebra 𝕜 M` induced by `ofConv`. -/
instance instNormedSpace : NormedSpace 𝕜 (MonoidLpOneAlgebra 𝕜 M) :=
  NormedSpace.induced 𝕜 _ _ (linearEquiv 𝕜 M : MonoidLpOneAlgebra 𝕜 M ≃ₗ[𝕜] _)

/-- Definitional equation `‖a‖ = ‖a.ofConv‖` for the $\ell^1$ norm on `MonoidLpOneAlgebra 𝕜 M`. -/
theorem norm_def (a : MonoidLpOneAlgebra 𝕜 M) : ‖a‖ = ‖a.ofConv‖ := (rfl)

/-- The $\ell^1$ norm of `a.ofConv` equals `‖a‖`. -/
@[simp] theorem norm_ofConv (a : MonoidLpOneAlgebra 𝕜 M) : ‖a.ofConv‖ = ‖a‖ := (rfl)

/-- The norm of `toConv f` in `MonoidLpOneAlgebra 𝕜 M` equals the $\ell^1$ norm of `f`. -/
@[simp] theorem norm_toConv (f : lp (fun _ : M ↦ 𝕜) 1) :
    ‖(toConv f : MonoidLpOneAlgebra 𝕜 M)‖ = ‖f‖ := (rfl)

variable (𝕜 M) in
/-- Linear isometric equivalence between `MonoidLpOneAlgebra 𝕜 M` and `lp (fun _ : M ↦ 𝕜) 1`. -/
@[expose] def linearIsometryEquiv : MonoidLpOneAlgebra 𝕜 M ≃ₗᵢ[𝕜] lp (fun _ : M ↦ 𝕜) 1 :=
  { linearEquiv 𝕜 M with norm_map' := norm_ofConv }

/-- Forward evaluation of `linearIsometryEquiv 𝕜 M` is `ofConv`. -/
@[simp] theorem linearIsometryEquiv_apply (a : MonoidLpOneAlgebra 𝕜 M) :
    linearIsometryEquiv 𝕜 M a = a.ofConv := (rfl)

/-- Inverse evaluation of `linearIsometryEquiv 𝕜 M` is `toConv`. -/
@[simp] theorem linearIsometryEquiv_symm_apply (f : lp (fun _ : M ↦ 𝕜) 1) :
    (linearIsometryEquiv 𝕜 M).symm f = toConv f := (rfl)

/-- Completeness of `MonoidLpOneAlgebra 𝕜 M` inherited isometrically from `lp (fun _ : M ↦ 𝕜) 1`. -/
instance instCompleteSpace [CompleteSpace 𝕜] :
    CompleteSpace (MonoidLpOneAlgebra 𝕜 M) :=
  (linearIsometryEquiv 𝕜 M).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- The $\ell^1$ norm of `a : MonoidLpOneAlgebra 𝕜 M` is the unconditional sum of `‖a.ofConv m‖`.
-/
theorem hasSum_norm (a : MonoidLpOneAlgebra 𝕜 M) : HasSum (fun m : M ↦ ‖a.ofConv m‖) ‖a‖ :=
  lp.hasSum_norm_one a.ofConv

/-- The $\ell^1$ norm of `a : MonoidLpOneAlgebra 𝕜 M` equals `∑' m : M, ‖a.ofConv m‖`. -/
theorem tsum_norm_ofConv (a : MonoidLpOneAlgebra 𝕜 M) : (∑' m : M, ‖a.ofConv m‖) = ‖a‖ :=
  (hasSum_norm a).tsum_eq

/-- The coordinate norms `m ↦ ‖a.ofConv m‖` of `a : MonoidLpOneAlgebra 𝕜 M` are summable. -/
theorem summable_norm_ofConv (a : MonoidLpOneAlgebra 𝕜 M) : Summable fun m : M ↦ ‖a.ofConv m‖ :=
  (hasSum_norm a).summable

/-- Every coordinate of `a : MonoidLpOneAlgebra 𝕜 M` has norm at most `‖a‖`. -/
theorem norm_ofConv_apply_le (a : MonoidLpOneAlgebra 𝕜 M) (m : M) : ‖a.ofConv m‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm one_ne_zero a.ofConv m

/-- The point-mass element `c δ_m` in `MonoidLpOneAlgebra 𝕜 M` supported at `m`. -/
@[expose] def single (m : M) (c : 𝕜) : MonoidLpOneAlgebra 𝕜 M :=
  let := Classical.decEq M
  toConv (lp.single 1 m c)

/-- Under `[DecidableEq M]`, `single m c` equals `toConv (lp.single 1 m c)`. -/
theorem single_def [DecidableEq M] (m : M) (c : 𝕜) : single m c = toConv (lp.single 1 m c) := by
  ext n
  simp only [single, ofConv_toConv, lp.single_apply, Pi.single_apply]
  congr 1

/-- Under `[DecidableEq M]`, `(single m c).ofConv` equals `lp.single 1 m c`. -/
@[simp] theorem ofConv_single [DecidableEq M] (m : M) (c : 𝕜) :
    (single m c).ofConv = lp.single 1 m c := by
  rw [single_def, ofConv_toConv]

/-- Under `[DecidableEq M]`, the `n`-coordinate of `single m c` equals `Pi.single m c n`. -/
theorem ofConv_single_apply [DecidableEq M] (m n : M) (c : 𝕜) :
    (single m c).ofConv n = (Pi.single m c : M → 𝕜) n := by
  rw [ofConv_single, lp.single_apply]

/-- The `m`-coordinate of the point mass `single m c` is `c`. -/
@[simp] theorem ofConv_single_self (m : M) (c : 𝕜) : (single m c).ofConv m = c := by
  classical simp

/-- Every coordinate of `single m c` at `n ≠ m` vanishes. -/
theorem ofConv_single_of_ne {m n : M} (c : 𝕜) (hne : n ≠ m) : (single m c).ofConv n = 0 := by
  classical rw [ofConv_single_apply, Pi.single_eq_of_ne hne]

/-- The point mass with coefficient `0` is `0`. -/
@[simp] theorem single_zero (m : M) : single m (0 : 𝕜) = 0 := by
  ext n
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [ofConv_single_of_ne _ hnm]

/-- Point masses at the same index are additive in their scalar coefficient. -/
@[simp] theorem single_add (m : M) (c₁ c₂ : 𝕜) :
    single m (c₁ + c₂) = single m c₁ + single m c₂ := by
  ext n
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [ofConv_single_of_ne _ hnm]

/-- Negating the coefficient of a point mass negates the point mass. -/
@[simp] theorem single_neg (m : M) (c : 𝕜) : single m (-c) = -single m c := by
  ext n
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [ofConv_single_of_ne _ hnm]

/-- Point masses at the same index preserve subtraction in their scalar coefficient. -/
@[simp] theorem single_sub (m : M) (c₁ c₂ : 𝕜) :
    single m (c₁ - c₂) = single m c₁ - single m c₂ := by
  rw [sub_eq_add_neg, single_add, single_neg, ← sub_eq_add_neg]

/-- Scaling the coefficient of a point mass pulls out as scalar multiplication. -/
@[simp] theorem single_smul (m : M) (r c : 𝕜) : single m (r * c) = r • single m c := by
  ext n
  rw [ofConv_smul_apply]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [ofConv_single_of_ne _ hnm]

/-- The $\ell^1$ norm of the point mass `single m c` is `‖c‖`. -/
@[simp] theorem norm_single (m : M) (c : 𝕜) : ‖single m c‖ = ‖c‖ := by
  classical rw [← norm_ofConv, ofConv_single, lp.norm_single zero_lt_one]

/-- The $\ell^1$ norm of a sum of two point masses at distinct indices is the sum of their norms.
-/
theorem norm_single_add_single_of_ne {m₁ m₂ : M} (hne : m₁ ≠ m₂) (c₁ c₂ : 𝕜) :
    ‖single m₁ c₁ + single m₂ c₂‖ = ‖c₁‖ + ‖c₂‖ := by
  classical
  rw [← tsum_norm_ofConv, tsum_eq_sum (s := ({m₁, m₂} : Finset M))]
  · rw [Finset.sum_pair hne]
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [Pi.single_eq_of_ne hm.1, Pi.single_eq_of_ne hm.2]

/-- Every `a : MonoidLpOneAlgebra 𝕜 M` is the unconditional $\ell^1$-norm sum of its point masses.
-/
theorem hasSum_single (a : MonoidLpOneAlgebra 𝕜 M) :
    HasSum (fun m : M ↦ single m (a.ofConv m)) a := by
  classical
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    linearIsometryEquiv_symm_apply, toConv_ofConv, single_def] using
    (lp.hasSum_single (p := 1) ENNReal.one_ne_top a.ofConv).mapL
      (linearIsometryEquiv 𝕜 M).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Whenever `M` is nonempty, `MonoidLpOneAlgebra 𝕜 M` is nontrivial. -/
instance instNontrivial [Nonempty M] : Nontrivial (MonoidLpOneAlgebra 𝕜 M) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  refine ⟨⟨single m 1, 0, fun h ↦ one_ne_zero (α := 𝕜) ?_⟩⟩
  simpa using congrArg (fun a : MonoidLpOneAlgebra 𝕜 M ↦ a.ofConv m) h

private theorem hasSum_norm_mul_pair (a b : MonoidLpOneAlgebra 𝕜 M) :
    HasSum (fun p : M × M ↦ ‖a.ofConv p.1‖ * ‖b.ofConv p.2‖) (‖a‖ * ‖b‖) :=
  (hasSum_norm a).mul (hasSum_norm b)
    ((summable_norm_ofConv a).mul_of_nonneg (summable_norm_ofConv b)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))

end BanachSpace

section One

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [One M]

/-- The identity element of `MonoidLpOneAlgebra 𝕜 M` is the point mass `single 1 1`. -/
instance instOne : One (MonoidLpOneAlgebra 𝕜 M) := ⟨single 1 1⟩

/-- Definitional equation `(1 : MonoidLpOneAlgebra 𝕜 M) = single 1 1`. -/
theorem one_def : (1 : MonoidLpOneAlgebra 𝕜 M) = single 1 1 := (rfl)

/-- Under `[DecidableEq M]`, the `m`-coordinate of `1` equals `Pi.single 1 1 m`. -/
@[simp] theorem ofConv_one_apply [DecidableEq M] (m : M) :
    (1 : MonoidLpOneAlgebra 𝕜 M).ofConv m = (Pi.single 1 1 : M → 𝕜) m :=
  ofConv_single_apply 1 m 1

/-- The `1`-coordinate of the identity element `1 : MonoidLpOneAlgebra 𝕜 M` is `1`. -/
@[simp] theorem ofConv_one_one : (1 : MonoidLpOneAlgebra 𝕜 M).ofConv 1 = 1 :=
  ofConv_single_self 1 1

/-- Every coordinate of `1 : MonoidLpOneAlgebra 𝕜 M` at `m ≠ 1` vanishes. -/
theorem ofConv_one_of_ne {m : M} (hm : m ≠ 1) : (1 : MonoidLpOneAlgebra 𝕜 M).ofConv m = 0 :=
  ofConv_single_of_ne 1 hm

/-- The unit `1 = single 1 1` in `MonoidLpOneAlgebra 𝕜 M` has $\ell^1$ norm `1`. -/
instance instNormOneClass : NormOneClass (MonoidLpOneAlgebra 𝕜 M) where
  norm_one := by rw [one_def, norm_single, norm_one]

end One

/-! ### General multiplicative monoid convolution -/

section MonoidMul

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [Monoid M]

private theorem hasSum_tsum_norm_mul_fiber (a b : MonoidLpOneAlgebra 𝕜 M) :
    HasSum
      (fun m : M ↦ ∑' p : {p : M × M // p.1 * p.2 = m}, ‖a.ofConv p.val.1‖ * ‖b.ofConv p.val.2‖)
      (‖a‖ * ‖b‖) :=
  (hasSum_norm_mul_pair a b).tsum_fiberwise (fun p : M × M ↦ p.1 * p.2)

/-- For `a, b : MonoidLpOneAlgebra 𝕜 M` and `m : M`, the norms `‖a.ofConv p.1 * b.ofConv p.2‖`
are summable over the multiplication fiber `{p : M × M // p.1 * p.2 = m}`. -/
theorem summable_norm_ofConv_mul_fiber (a b : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    Summable fun p : {p : M × M // p.1 * p.2 = m} ↦ ‖a.ofConv p.val.1 * b.ofConv p.val.2‖ := by
  simpa only [Function.comp_def, norm_mul] using
    (hasSum_norm_mul_pair a b).summable.subtype (fun p : M × M ↦ p.1 * p.2 = m)

private theorem memℓp_conv (a b : MonoidLpOneAlgebra 𝕜 M) :
    Memℓp (fun m : M ↦ ∑' p : {p : M × M // p.1 * p.2 =
      m}, a.ofConv p.val.1 * b.ofConv p.val.2) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ (norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_fiber a b m)).trans_eq
      (tsum_congr fun _ ↦ norm_mul _ _))
    (hasSum_tsum_norm_mul_fiber a b).summable

/-- Discrete multiplicative monoid convolution on `MonoidLpOneAlgebra 𝕜 M`:
`(a * b).ofConv m = ∑' p : {p : M × M // p.1 * p.2 = m}, a.ofConv p.1.1 * b.ofConv p.1.2`. -/
instance instMul : Mul (MonoidLpOneAlgebra 𝕜 M) where
  mul a b :=
    toConv ⟨fun m ↦ ∑' p : {p : M × M // p.1 * p.2 = m}, a.ofConv p.val.1 * b.ofConv p.val.2,
      by exact memℓp_conv a b⟩

/-- Coordinatewise monoid convolution formula for `(a * b).ofConv m`. -/
@[simp, grind =] theorem ofConv_mul_apply (a b : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    (a * b).ofConv m =
      ∑' p : {p : M × M // p.1 * p.2 = m}, a.ofConv p.val.1 * b.ofConv p.val.2 := (rfl)

/-- Submultiplicativity of the $\ell^1$ norm under monoid convolution: `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : MonoidLpOneAlgebra 𝕜 M) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  hasSum_le
    (fun m ↦ (norm_tsum_le_tsum_norm (summable_norm_ofConv_mul_fiber a b m)).trans_eq
      (tsum_congr fun _ ↦ norm_mul _ _))
    (hasSum_norm (a * b))
    (hasSum_tsum_norm_mul_fiber a b)

/-- Product of point masses on any multiplicative monoid `M`:
`single m₁ c₁ * single m₂ c₂ = single (m₁ * m₂) (c₁ * c₂)`. -/
@[simp] theorem single_mul_single (m₁ m₂ : M) (c₁ c₂ : 𝕜) :
    single m₁ c₁ * single m₂ c₂ = single (m₁ * m₂) (c₁ * c₂) := by
  ext m
  rw [ofConv_mul_apply]
  by_cases hm : m = m₁ * m₂
  · subst hm
    rw [tsum_eq_single (⟨(m₁, m₂), rfl⟩ : {p : M × M // p.1 * p.2 = m₁ * m₂})]
    · simp
    · rintro ⟨⟨x, y⟩, hxy⟩ hne
      by_cases hx : x = m₁
      · subst hx
        have hy : y ≠ m₂ := fun hy ↦ hne (Subtype.ext (Prod.ext rfl hy))
        rw [ofConv_single_of_ne c₂ hy, mul_zero]
      · rw [ofConv_single_of_ne c₁ hx, zero_mul]
  · rw [ofConv_single_of_ne (c₁ * c₂) hm]
    refine (tsum_congr fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_).trans tsum_zero
    by_cases hx : x = m₁
    · subst hx
      have hy : y ≠ m₂ := fun hy ↦ hm (by rw [← hxy, hy])
      rw [ofConv_single_of_ne c₂ hy, mul_zero]
    · rw [ofConv_single_of_ne c₁ hx, zero_mul]

private theorem one_mul_aux (a : MonoidLpOneAlgebra 𝕜 M) : 1 * a = a := by
  ext m
  rw [ofConv_mul_apply, tsum_eq_single (⟨(1, m), one_mul m⟩ : {p : M × M // p.1 * p.2 = m})]
  · simp
  · rintro ⟨⟨x, y⟩, hxy⟩ hne
    have hx : x ≠ 1 := by
      intro hx1
      subst hx1
      exact hne (Subtype.ext (Prod.ext rfl (by simpa using hxy)))
    rw [ofConv_one_of_ne hx, zero_mul]

private theorem mul_one_aux (a : MonoidLpOneAlgebra 𝕜 M) : a * 1 = a := by
  ext m
  rw [ofConv_mul_apply, tsum_eq_single (⟨(m, 1), mul_one m⟩ : {p : M × M // p.1 * p.2 = m})]
  · simp
  · rintro ⟨⟨x, y⟩, hxy⟩ hne
    have hy : y ≠ 1 := by
      intro hy1
      subst hy1
      exact hne (Subtype.ext (Prod.ext (by simpa using hxy) rfl))
    rw [ofConv_one_of_ne hy, mul_zero]

end MonoidMul

section MonoidConvolution

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid M]

/-- For `a, b : MonoidLpOneAlgebra 𝕜 M` and `m : M`, the products `a.ofConv p.1 * b.ofConv p.2`
are summable over the multiplication fiber `{p : M × M // p.1 * p.2 = m}`. -/
theorem summable_ofConv_mul_fiber (a b : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    Summable fun p : {p : M × M // p.1 * p.2 = m} ↦ a.ofConv p.val.1 * b.ofConv p.val.2 :=
  (summable_norm_ofConv_mul_fiber a b m).of_norm

private theorem summable_triple_fiber (a b c : MonoidLpOneAlgebra 𝕜 M) (m : M) :
    Summable fun t : {t : M × M × M // t.1 * t.2.1 * t.2.2 = m} ↦
      a.ofConv t.val.1 * b.ofConv t.val.2.1 * c.ofConv t.val.2.2 := by
  have hab : Summable fun p : M × M ↦ ‖a.ofConv p.1‖ * ‖b.ofConv p.2‖ :=
    (hasSum_norm_mul_pair a b).summable
  have habc :
      Summable fun q : (M × M) × M ↦ (‖a.ofConv q.1.1‖ * ‖b.ofConv q.1.2‖) * ‖c.ofConv q.2‖ :=
    hab.mul_of_nonneg (summable_norm_ofConv c) (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)
  have htriple : Summable fun t : M × M × M ↦ ‖a.ofConv t.1 * b.ofConv t.2.1 * c.ofConv t.2.2‖ := by
    simpa only [Function.comp_def, Equiv.prodAssoc_symm_apply, norm_mul] using
      (Equiv.prodAssoc M M M).symm.summable_iff.2 habc
  exact (htriple.subtype _).of_norm

private def leftFiberEquiv (m : M) (q : {q : M × M // q.1 * q.2 = m}) :
    {p : M × M // p.1 * p.2 = q.val.1} ≃
      ((fun t : {t : M × M × M // t.1 * t.2.1 * t.2.2 = m} ↦
          (⟨(t.val.1 * t.val.2.1, t.val.2.2), t.property⟩ : {q : M × M // q.1 * q.2 =
            m})) ⁻¹' {q}) where
  toFun p := ⟨⟨(p.val.1, p.val.2, q.val.2), by rw [p.property, q.property]⟩,
    Subtype.ext (Prod.ext p.property rfl)⟩
  invFun t := ⟨(t.val.val.1, t.val.val.2.1), congrArg (fun r : {q : M × M // q.1 * q.2 =
    m} ↦ r.val.1) t.property⟩
  left_inv _ := rfl
  right_inv t := by
    have h2 : t.val.val.2.2 = q.val.2 :=
      congrArg (fun r : {q : M × M // q.1 * q.2 = m} ↦ r.val.2) t.property
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl h2.symm)))

private def rightFiberEquiv (m : M) (q : {q : M × M // q.1 * q.2 = m}) :
    {p : M × M // p.1 * p.2 = q.val.2} ≃
      ((fun t : {t : M × M × M // t.1 * t.2.1 * t.2.2 = m} ↦
          (⟨(t.val.1, t.val.2.1 * t.val.2.2), by rw [← mul_assoc]; exact t.property⟩ :
            {q : M × M // q.1 * q.2 = m})) ⁻¹' {q}) where
  toFun p :=
    ⟨⟨(q.val.1, p.val.1, p.val.2), by rw [mul_assoc, p.property, q.property]⟩,
      Subtype.ext (Prod.ext rfl p.property)⟩
  invFun t := ⟨(t.val.val.2.1, t.val.val.2.2), congrArg (fun r : {q : M × M // q.1 * q.2 =
    m} ↦ r.val.2) t.property⟩
  left_inv _ := rfl
  right_inv t := by
    have h1 : t.val.val.1 = q.val.1 :=
      congrArg (fun r : {q : M × M // q.1 * q.2 = m} ↦ r.val.1) t.property
    exact Subtype.ext (Subtype.ext (Prod.ext h1.symm rfl))

private theorem mul_assoc_aux (a b c : MonoidLpOneAlgebra 𝕜 M) : a * b * c = a * (b * c) := by
  ext m
  let T := {t : M × M × M // t.1 * t.2.1 * t.2.2 = m}
  let F : T → 𝕜 := fun t ↦ a.ofConv t.val.1 * b.ofConv t.val.2.1 * c.ofConv t.val.2.2
  have hF : Summable F := summable_triple_fiber a b c m
  let gL : T → {q : M × M // q.1 * q.2 = m} :=
    fun t ↦ ⟨(t.val.1 * t.val.2.1, t.val.2.2), t.property⟩
  let gR : T → {q : M × M // q.1 * q.2 = m} :=
    fun t ↦ ⟨(t.val.1, t.val.2.1 * t.val.2.2), by rw [← mul_assoc]; exact t.property⟩
  have hL : (∑' t : T, F t) = (a * b * c).ofConv m := by
    refine (hF.hasSum.tsum_fiberwise gL).tsum_eq.symm.trans (tsum_congr fun q ↦ ?_)
    refine ((leftFiberEquiv m q).tsum_eq fun t ↦ F t.val).symm.trans ?_
    exact (summable_ofConv_mul_fiber a b q.val.1).tsum_mul_right (c.ofConv q.val.2)
  have hR : (∑' t : T, F t) = (a * (b * c)).ofConv m := by
    refine (hF.hasSum.tsum_fiberwise gR).tsum_eq.symm.trans (tsum_congr fun q ↦ ?_)
    refine ((rightFiberEquiv m q).tsum_eq fun t ↦ F t.val).symm.trans ?_
    exact (tsum_congr fun (p : {p : M × M // p.1 * p.2 = q.val.2}) ↦
        mul_assoc (a.ofConv q.val.1) (b.ofConv p.val.1) (c.ofConv p.val.2)).trans
      ((summable_ofConv_mul_fiber b c q.val.2).tsum_mul_left (a.ofConv q.val.1))
  exact hL.symm.trans hR

/-- Unital Banach ring structure on `MonoidLpOneAlgebra 𝕜 M` for any multiplicative monoid `M`. -/
instance instNormedRing : NormedRing (MonoidLpOneAlgebra 𝕜 M) where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by exact one_mul_aux a
  mul_one a := by exact mul_one_aux a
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

/-- Unital Banach `𝕜`-algebra structure on `MonoidLpOneAlgebra 𝕜 M`. -/
instance instNormedAlgebra : NormedAlgebra 𝕜 (MonoidLpOneAlgebra 𝕜 M) :=
  { Algebra.ofModule
      (fun c a b ↦ by
        ext m
        simp only [ofConv_mul_apply, ofConv_smul_apply, mul_assoc]
        exact (summable_ofConv_mul_fiber a b m).tsum_mul_left c)
      (fun c a b ↦ by
        ext m
        simp only [ofConv_mul_apply, ofConv_smul_apply, mul_left_comm]
        exact (summable_ofConv_mul_fiber a b m).tsum_mul_left c) with
    norm_smul_le := norm_smul_le }

/-- The scalar embedding `algebraMap 𝕜 (MonoidLpOneAlgebra 𝕜 M) c` equals `single 1 c`. -/
@[simp] theorem algebraMap_eq_single (c : 𝕜) :
    algebraMap 𝕜 (MonoidLpOneAlgebra 𝕜 M) c = single 1 c := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, mul_one]

/-- Every unit `g : Mˣ` of the underlying monoid induces a unit `single (g : M) 1` in
`MonoidLpOneAlgebra 𝕜 M`. -/
theorem isUnit_single_units (g : Mˣ) : IsUnit (single (g : M) (1 : 𝕜)) := by
  refine ⟨⟨single (g : M) 1, single ((g⁻¹ : Mˣ) : M) 1, ?_, ?_⟩, rfl⟩
  · rw [single_mul_single, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ← one_def]
  · rw [single_mul_single, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, ← one_def]

/-- For a unit `m` of `M` and a nonzero scalar `c : 𝕜`, the point mass `single m c` is a unit in
`MonoidLpOneAlgebra 𝕜 M`. -/
theorem isUnit_single_of_isUnit {m : M} {c : 𝕜} (hm : IsUnit m) (hc : c ≠ 0) :
    IsUnit (single m c) := by
  obtain ⟨g, rfl⟩ := hm
  have hsc : single (g : M) c = algebraMap 𝕜 (MonoidLpOneAlgebra 𝕜 M) c * single (g : M) 1 := by
    rw [algebraMap_eq_single, single_mul_single, one_mul, mul_one]
  rw [hsc]
  exact ((IsUnit.mk0 c hc).map (algebraMap 𝕜 (MonoidLpOneAlgebra 𝕜 M))).mul (isUnit_single_units g)

end MonoidConvolution

section CommMonoidConvolution

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CommMonoid M]

/-- When `M` is a commutative monoid, `MonoidLpOneAlgebra 𝕜 M` is a commutative Banach algebra. -/
instance instNormedCommRing : NormedCommRing (MonoidLpOneAlgebra 𝕜 M) where
  __ := instNormedRing
  mul_comm a b := by
    ext m
    simp only [ofConv_mul_apply]
    let e : {p : M × M // p.1 * p.2 = m} ≃ {p : M × M // p.1 * p.2 = m} :=
      { toFun p := ⟨(p.val.2, p.val.1), (mul_comm p.val.2 p.val.1).trans p.property⟩
        invFun p := ⟨(p.val.2, p.val.1), (mul_comm p.val.2 p.val.1).trans p.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    exact (e.tsum_eq _).symm.trans (tsum_congr fun p ↦ mul_comm _ _)

end CommMonoidConvolution

/-! ### Canonical dense isometric embedding of `MonoidAlgebra 𝕜 M` -/

section MonoidAlgebraEmbedding

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid M]

/-- The canonical unital `𝕜`-algebra homomorphism from the algebraic monoid algebra
`MonoidAlgebra 𝕜 M` into the Banach convolution algebra `MonoidLpOneAlgebra 𝕜 M`, sending
`MonoidAlgebra.single m c` to `single m c`. -/
@[expose] def ofMonoidAlgebra : MonoidAlgebra 𝕜 M →ₐ[𝕜] MonoidLpOneAlgebra 𝕜 M :=
  MonoidAlgebra.lift 𝕜 (MonoidLpOneAlgebra 𝕜 M) M
    { toFun m := single m 1
      map_one' := rfl
      map_mul' m₁ m₂ := by simp }

/-- `ofMonoidAlgebra` sends `MonoidAlgebra.single m c` to `single m c`. -/
@[simp] theorem ofMonoidAlgebra_single (m : M) (c : 𝕜) :
    ofMonoidAlgebra (MonoidAlgebra.single m c) = single m c := by
  rw [ofMonoidAlgebra, MonoidAlgebra.lift_single]
  change c • single m 1 = single m c
  rw [← single_smul, mul_one]

/-- Coordinatewise formula `(ofMonoidAlgebra x).ofConv m = x.coeff m`. -/
@[simp] theorem ofConv_ofMonoidAlgebra (x : MonoidAlgebra 𝕜 M) (m : M) :
    (ofMonoidAlgebra x).ofConv m = x.coeff m := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single n c =>
    rw [ofMonoidAlgebra_single]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [ofConv_single_of_ne c hmn]
      classical simp [MonoidAlgebra.coeff_single, Ne.symm hmn]

/-- Finite-sum expansion of `ofMonoidAlgebra x` into point masses over `x.coeff.support`. -/
theorem ofMonoidAlgebra_eq_sum (x : MonoidAlgebra 𝕜 M) :
    ofMonoidAlgebra x = ∑ m ∈ x.coeff.support, single m (x.coeff m) := by
  ext m
  rw [ofConv_ofMonoidAlgebra, ofConv_sum_apply]
  by_cases hm : m ∈ x.coeff.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm; exact ofConv_single_of_ne _ (Ne.symm hnm)
    · intro h; exact absurd hm h
  · rw [Finsupp.notMem_support_iff.mp hm]
    refine (Finset.sum_eq_zero fun n hn ↦ ?_).symm
    exact ofConv_single_of_ne _ (fun hmn ↦ hm (hmn ▸ hn))

/-- The canonical embedding `ofMonoidAlgebra` is injective. -/
theorem ofMonoidAlgebra_injective :
    Function.Injective (ofMonoidAlgebra (𝕜 := 𝕜) (M := M)) := by
  intro x y hxy
  ext m
  have h := congrArg (fun a : MonoidLpOneAlgebra 𝕜 M ↦ a.ofConv m) hxy
  simpa only [ofConv_ofMonoidAlgebra] using h

/-- The $\ell^1$ norm of `ofMonoidAlgebra x` is the finite sum `∑ m ∈ x.coeff.support, ‖x.coeff m‖`.
-/
theorem norm_ofMonoidAlgebra (x : MonoidAlgebra 𝕜 M) :
    ‖ofMonoidAlgebra x‖ = ∑ m ∈ x.coeff.support, ‖x.coeff m‖ := by
  rw [← tsum_norm_ofConv]
  simp_rw [ofConv_ofMonoidAlgebra]
  exact tsum_eq_sum fun m hm ↦ by rw [Finsupp.notMem_support_iff.mp hm, norm_zero]

/-- The algebraic monoid algebra embeds with dense range in `MonoidLpOneAlgebra 𝕜 M`. -/
theorem denseRange_ofMonoidAlgebra :
    DenseRange (ofMonoidAlgebra (𝕜 := 𝕜) (M := M)) := by
  intro a
  refine mem_closure_of_tendsto (hasSum_single a) (Filter.Eventually.of_forall fun s ↦ ?_)
  exact ⟨∑ m ∈ s, MonoidAlgebra.single m (a.ofConv m), by simp⟩

/-- Every unit in `MonoidAlgebra 𝕜 M` maps to a unit in `MonoidLpOneAlgebra 𝕜 M`. -/
theorem isUnit_ofMonoidAlgebra_of_isUnit {x : MonoidAlgebra 𝕜 M} (hx : IsUnit x) :
    IsUnit (ofMonoidAlgebra x) :=
  hx.map ofMonoidAlgebra

end MonoidAlgebraEmbedding

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- On the noncommutative symmetric group `Equiv.Perm (Fin 3)`, the Banach convolution algebra
`MonoidLpOneAlgebra ℂ (Equiv.Perm (Fin 3))` is noncommutative: point masses at the transpositions
`(0 1)` and `(1 2)` do not commute. -/
theorem not_comm_perm_fin_three :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    single σ (1 : ℂ) * single τ 1 ≠ single τ 1 * single σ 1 := by
  intro σ τ h
  have hne : σ * τ ≠ τ * σ := by
    intro heq
    have h0 := Equiv.congr_fun heq 0
    have hneq : (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 0) ≠
        (Equiv.swap (1 : Fin 3) 2) ((Equiv.swap (0 : Fin 3) 1) 0) := by decide
    exact hneq h0
  have hval := congrArg (fun a : MonoidLpOneAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ a.ofConv (σ * τ)) h
  simp only [single_mul_single, mul_one, ofConv_single_self,
    ofConv_single_of_ne (1 : ℂ) hne] at hval
  exact one_ne_zero hval

/-- On `Equiv.Perm (Fin 3)`, the transposition point mass `single (Equiv.swap 0 1) (1 : ℂ)` is a
unit of norm `1`, and the sum of two distinct transposition point masses has norm `2`. -/
theorem witness_perm_fin_three_unit_and_norm :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    IsUnit (single σ (1 : ℂ)) ∧ ‖single σ (1 : ℂ) + single τ (1 : ℂ)‖ = 2 := by
  intro σ τ
  refine ⟨isUnit_single_units (Units.mkOfMulEqOne σ σ (Equiv.swap_mul_self 0 1)), ?_⟩
  have hne : σ ≠ τ := by
    intro heq
    have h0 := Equiv.congr_fun heq 0
    have hneq : Equiv.swap (0 : Fin 3) 1 0 ≠ Equiv.swap (1 : Fin 3) 2 0 := by decide
    exact hneq h0
  rw [norm_single_add_single_of_ne hne]
  norm_num

/-- On the commutative non-group monoid `Multiplicative ℕ`, point-mass multiplication computes
`single (ofAdd 1) 1 * single (ofAdd 2) 2 = single (ofAdd 3) 2` with norm `2`. -/
theorem witness_multiplicative_nat_mul_norm :
    single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ) *
        single (Multiplicative.ofAdd (2 : ℕ)) (2 : ℂ) =
      single (Multiplicative.ofAdd (3 : ℕ)) (2 : ℂ) ∧
    ‖single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ) *
        single (Multiplicative.ofAdd (2 : ℕ)) (2 : ℂ)‖ = 2 := by
  have hmul : single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ) *
      single (Multiplicative.ofAdd (2 : ℕ)) (2 : ℂ) =
      single (Multiplicative.ofAdd (3 : ℕ)) (2 : ℂ) := by
    rw [single_mul_single, ← ofAdd_add, one_mul]
  refine ⟨hmul, ?_⟩
  rw [hmul, norm_single]
  norm_num

/-- On the non-group monoid `Multiplicative ℕ`, the generator point mass `single (ofAdd 1) (1 : ℂ)`
is not a unit in `MonoidLpOneAlgebra ℂ (Multiplicative ℕ)` (sharpness witness for
`isUnit_single_units`). -/
theorem not_isUnit_single_multiplicative_one :
    ¬ IsUnit (single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ)) := by
  rintro ⟨u, hu⟩
  have hprod : (u⁻¹ : (MonoidLpOneAlgebra ℂ (Multiplicative ℕ))ˣ).val *
      single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ) = 1 := by
    rw [← hu]
    exact Units.inv_mul u
  have h1 := congrArg
    (fun a : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) ↦ a.ofConv (1 : Multiplicative ℕ)) hprod
  rw [ofConv_one_one, ofConv_mul_apply] at h1
  have hzero :
      (∑' p : {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = 1},
        (u⁻¹ : (MonoidLpOneAlgebra ℂ (Multiplicative ℕ))ˣ).val.ofConv p.val.1 *
          (single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ)).ofConv p.val.2) = 0 := by
    refine (tsum_congr fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_).trans tsum_zero
    have hy : y ≠ Multiplicative.ofAdd (1 : ℕ) := by
      intro hy1
      subst hy1
      have hadd : Multiplicative.toAdd x + 1 = 0 := by
        simpa [toAdd_mul, toAdd_one] using congrArg Multiplicative.toAdd hxy
      omega
    rw [ofConv_single_of_ne (1 : ℂ) hy, mul_zero]
  rw [hzero] at h1
  exact zero_ne_one h1

/-- Sharpness of submultiplicativity `norm_mul_le`: on `Multiplicative ℕ`,
`(1 - δ_1)(1 + δ_1) = 1 - δ_2` satisfies `‖a * b‖ = 2 < 4 = ‖a‖ * ‖b‖`. -/
theorem norm_mul_lt_mul_norm_multiplicative_nat :
    let a : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) :=
      1 - single (Multiplicative.ofAdd (1 : ℕ)) 1
    let b : MonoidLpOneAlgebra ℂ (Multiplicative ℕ) :=
      1 + single (Multiplicative.ofAdd (1 : ℕ)) 1
    ‖a * b‖ < ‖a‖ * ‖b‖ := by
  intro a b
  have h01 : (1 : Multiplicative ℕ) ≠ Multiplicative.ofAdd (1 : ℕ) := by
    intro h
    have := congrArg Multiplicative.toAdd h
    simp at this
  have h02 : (1 : Multiplicative ℕ) ≠ Multiplicative.ofAdd (2 : ℕ) := by
    intro h
    have := congrArg Multiplicative.toAdd h
    simp at this
  have hab : a * b = 1 - single (Multiplicative.ofAdd (2 : ℕ)) (1 : ℂ) := by
    simp only [a, b, sub_mul, mul_add, one_mul, mul_one, single_mul_single, ← ofAdd_add]
    abel
  have ha : ‖a‖ = 2 := by
    have ha' : a = single (1 : Multiplicative ℕ) (1 : ℂ) +
        single (Multiplicative.ofAdd (1 : ℕ)) (-1 : ℂ) := by
      rw [show a = 1 - single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ) from rfl, one_def,
        sub_eq_add_neg, single_neg]
    rw [ha', norm_single_add_single_of_ne h01]
    norm_num
  have hb : ‖b‖ = 2 := by
    rw [show b = single (1 : Multiplicative ℕ) (1 : ℂ) +
        single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℂ) from rfl,
      norm_single_add_single_of_ne h01]
    norm_num
  have hab_norm : ‖a * b‖ = 2 := by
    rw [hab, one_def, sub_eq_add_neg, ← single_neg, norm_single_add_single_of_ne h02]
    norm_num
  rw [hab_norm, ha, hb]
  norm_num

/-- On the non-cancellative finite monoid `Function.End (Fin 2)`, `MonoidLpOneAlgebra ℂ
(Function.End (Fin 2))` admits nonzero zero divisors `a, b` with `a * b = 0`. -/
theorem exists_zero_divisors_end_fin_two :
    ∃ a b : MonoidLpOneAlgebra ℂ (Function.End (Fin 2)), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  let f : Function.End (Fin 2) := fun _ ↦ 0
  let g₁ : Function.End (Fin 2) := id
  let g₂ : Function.End (Fin 2) := fun _ ↦ 1
  have hfg₁ : f * g₁ = f := rfl
  have hfg₂ : f * g₂ = f := rfl
  have hne : g₁ ≠ g₂ := fun h ↦ by
    have h0 := congrFun h 0
    simp [g₁, g₂] at h0
  refine ⟨single f 1, single g₁ 1 - single g₂ 1, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun x : MonoidLpOneAlgebra ℂ (Function.End (Fin 2)) ↦ x.ofConv f) h0
    simp at this
  · intro h0
    have := congrArg (fun x : MonoidLpOneAlgebra ℂ (Function.End (Fin 2)) ↦ x.ofConv g₁) h0
    simp [ofConv_single_of_ne (1 : ℂ) hne] at this
  · rw [mul_sub, single_mul_single, single_mul_single, hfg₁, hfg₂, sub_self]

end Witnesses

/-- Coordinatewise causal convolution formula on `Multiplicative ℕ`:
`(a * b).ofConv (Multiplicative.ofAdd n) =
  ∑ k ∈ Finset.range (n + 1),
    a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k))`. -/
theorem ofConv_mul_ofAdd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a b : MonoidLpOneAlgebra 𝕜 (Multiplicative ℕ)) (n : ℕ) :
    (a * b).ofConv (Multiplicative.ofAdd n) =
      ∑ k ∈ Finset.range (n + 1),
        a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k)) := by
  rw [ofConv_mul_apply]
  let e : Fin (n + 1) ≃
      {p : Multiplicative ℕ × Multiplicative ℕ // p.1 * p.2 = Multiplicative.ofAdd n} :=
    { toFun k := ⟨(Multiplicative.ofAdd k.val, Multiplicative.ofAdd (n - k.val)), by
        rw [← ofAdd_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)]⟩
      invFun p := ⟨Multiplicative.toAdd p.val.1, by
        have hsum : Multiplicative.toAdd p.val.1 + Multiplicative.toAdd p.val.2 = n := by
          simpa only [toAdd_mul, toAdd_ofAdd] using congrArg Multiplicative.toAdd p.property
        omega⟩
      left_inv k := Fin.ext (toAdd_ofAdd k.val)
      right_inv p := by
        have hsum : Multiplicative.toAdd p.val.1 + Multiplicative.toAdd p.val.2 = n := by
          simpa only [toAdd_mul, toAdd_ofAdd] using congrArg Multiplicative.toAdd p.property
        have h2 : Multiplicative.ofAdd (n - Multiplicative.toAdd p.val.1) = p.val.2 := by
          rw [show n - Multiplicative.toAdd p.val.1 =
            Multiplicative.toAdd p.val.2 by omega, ofAdd_toAdd]
        exact Subtype.ext (Prod.ext (ofAdd_toAdd p.val.1) h2) }
  rw [← e.tsum_eq, tsum_fintype]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k))) (n + 1)

end MonoidLpOneAlgebra

/-! ### Causal disk Wiener algebra $\ell^1(\mathbb{N}, \mathbb{C})$ -/

/-- The causal discrete $\ell^1(\mathbb{N}, \mathbb{C})$ convolution Banach algebra, realized as
`MonoidLpOneAlgebra ℂ (Multiplicative ℕ)`. -/
abbrev NatLpOneAlgebra := MonoidLpOneAlgebra ℂ (Multiplicative ℕ)

namespace NatLpOneAlgebra

private theorem memℓp_toConv (f : lp (fun _ : ℕ ↦ ℂ) 1) :
    Memℓp (fun m : Multiplicative ℕ ↦ f (Multiplicative.toAdd m)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  let e : Multiplicative ℕ ≃ ℕ :=
    ⟨Multiplicative.toAdd, Multiplicative.ofAdd, ofAdd_toAdd, toAdd_ofAdd⟩
  exact e.summable_iff.2 (lp.hasSum_norm_one f).summable

private theorem memℓp_ofConv_ofAdd (a : NatLpOneAlgebra) :
    Memℓp (fun n : ℕ ↦ a.ofConv (Multiplicative.ofAdd n)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  let e : ℕ ≃ Multiplicative ℕ :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, toAdd_ofAdd, ofAdd_toAdd⟩
  exact e.summable_iff.2 (MonoidLpOneAlgebra.summable_norm_ofConv a)

/-- Regard an absolutely summable complex sequence on `ℕ` as an element of `NatLpOneAlgebra`. -/
@[expose] def toConv (f : lp (fun _ : ℕ ↦ ℂ) 1) : NatLpOneAlgebra :=
  MonoidLpOneAlgebra.toConv ⟨fun m : Multiplicative ℕ ↦ f (Multiplicative.toAdd m),
    by exact memℓp_toConv f⟩

/-- Coordinatewise evaluation of `toConv f` at `m : Multiplicative ℕ`. -/
@[simp] theorem toConv_apply (f : lp (fun _ : ℕ ↦ ℂ) 1) (m : Multiplicative ℕ) :
    (toConv f).ofConv m = f (Multiplicative.toAdd m) := (rfl)

/-- Complex linear isometric equivalence between `NatLpOneAlgebra` and `lp (fun _ : ℕ ↦ ℂ) 1`. -/
@[expose] def linearIsometryEquiv : NatLpOneAlgebra ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 where
  toFun a := ⟨fun n : ℕ ↦ a.ofConv (Multiplicative.ofAdd n), by exact memℓp_ofConv_ofAdd a⟩
  invFun f := toConv f
  left_inv a := by ext m; exact congrArg a.ofConv (ofAdd_toAdd m)
  right_inv f := by ext n; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' a := by
    let e : ℕ ≃ Multiplicative ℕ :=
      ⟨Multiplicative.ofAdd, Multiplicative.toAdd, toAdd_ofAdd, ofAdd_toAdd⟩
    have h1 : HasSum (fun n : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd n)‖)
        ‖(⟨fun n : ℕ ↦ a.ofConv (Multiplicative.ofAdd n), memℓp_ofConv_ofAdd a⟩ :
          lp (fun _ : ℕ ↦ ℂ) 1)‖ := lp.hasSum_norm_one _
    have h2 : HasSum (fun n : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd n)‖) ‖a‖ :=
      (e.hasSum_iff).2 (MonoidLpOneAlgebra.hasSum_norm a)
    exact h1.unique h2

/-- Coordinatewise evaluation of `linearIsometryEquiv a` at `n : ℕ`. -/
@[simp] theorem linearIsometryEquiv_apply_apply (a : NatLpOneAlgebra) (n : ℕ) :
    linearIsometryEquiv a n = a.ofConv (Multiplicative.ofAdd n) := (rfl)

/-- Inverse evaluation of `linearIsometryEquiv` is `toConv`. -/
@[simp] theorem linearIsometryEquiv_symm_apply (f : lp (fun _ : ℕ ↦ ℂ) 1) :
    linearIsometryEquiv.symm f = toConv f := (rfl)

/-- The norm of `toConv f` in `NatLpOneAlgebra` equals the $\ell^1$ norm of `f`. -/
@[simp] theorem norm_toConv (f : lp (fun _ : ℕ ↦ ℂ) 1) : ‖toConv f‖ = ‖f‖ :=
  linearIsometryEquiv.symm.norm_map f

/-- The point-mass element `c δ_n` in `NatLpOneAlgebra` supported at `n : ℕ`. -/
@[expose] def single (n : ℕ) (c : ℂ) : NatLpOneAlgebra :=
  MonoidLpOneAlgebra.single (Multiplicative.ofAdd n) c

/-- Definitional equation `single n c = MonoidLpOneAlgebra.single (Multiplicative.ofAdd n) c`. -/
theorem single_def (n : ℕ) (c : ℂ) :
    single n c = MonoidLpOneAlgebra.single (Multiplicative.ofAdd n) c := (rfl)

/-- Unwrapping `(single n c).ofConv` yields `lp.single 1 (Multiplicative.ofAdd n) c`. -/
@[simp] theorem ofConv_single_ofAdd (n : ℕ) (c : ℂ) :
    (single n c).ofConv = lp.single 1 (Multiplicative.ofAdd n) c :=
  MonoidLpOneAlgebra.ofConv_single (Multiplicative.ofAdd n) c

/-- Coordinate evaluation of `(single n c).ofConv` at `Multiplicative.ofAdd m`. -/
theorem ofConv_single_ofAdd_apply (n m : ℕ) (c : ℂ) :
    (single n c).ofConv (Multiplicative.ofAdd m) = (Pi.single n c : ℕ → ℂ) m := by
  rw [single_def, MonoidLpOneAlgebra.ofConv_single_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hne : Multiplicative.ofAdd m ≠ Multiplicative.ofAdd n :=
      fun h ↦ hmn (Multiplicative.ofAdd.injective h)
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hmn]

/-- The `(Multiplicative.ofAdd n)`-th coordinate of `single n c` is `c`. -/
theorem ofConv_single_ofAdd_self (n : ℕ) (c : ℂ) :
    (single n c).ofConv (Multiplicative.ofAdd n) = c :=
  MonoidLpOneAlgebra.ofConv_single_self (Multiplicative.ofAdd n) c

/-- Every coordinate of `single n c` at `Multiplicative.ofAdd m` for `m ≠ n` vanishes. -/
theorem ofConv_single_ofAdd_of_ne {n m : ℕ} (c : ℂ) (hne : m ≠ n) :
    (single n c).ofConv (Multiplicative.ofAdd m) = 0 :=
  MonoidLpOneAlgebra.ofConv_single_of_ne c (fun h ↦ hne (Multiplicative.ofAdd.injective h))

/-- The zero-valued point mass at `n` is `0`. -/
@[simp] theorem single_zero (n : ℕ) : single n 0 = 0 :=
  MonoidLpOneAlgebra.single_zero (Multiplicative.ofAdd n)

/-- Point masses at the same index add in their scalar values. -/
@[simp] theorem single_add (n : ℕ) (c₁ c₂ : ℂ) :
    single n (c₁ + c₂) = single n c₁ + single n c₂ :=
  MonoidLpOneAlgebra.single_add (Multiplicative.ofAdd n) c₁ c₂

/-- Negating the coefficient of a point mass negates the point mass. -/
@[simp] theorem single_neg (n : ℕ) (c : ℂ) : single n (-c) = -single n c :=
  MonoidLpOneAlgebra.single_neg (Multiplicative.ofAdd n) c

/-- Point masses at the same index preserve subtraction in their scalar coefficient. -/
@[simp] theorem single_sub (n : ℕ) (c₁ c₂ : ℂ) :
    single n (c₁ - c₂) = single n c₁ - single n c₂ :=
  MonoidLpOneAlgebra.single_sub (Multiplicative.ofAdd n) c₁ c₂

/-- Scaling the value of a point mass pulls out as complex scalar multiplication. -/
@[simp] theorem single_smul (n : ℕ) (r c : ℂ) : single n (r * c) = r • single n c :=
  MonoidLpOneAlgebra.single_smul (Multiplicative.ofAdd n) r c

/-- The $\ell^1$ norm of `single n c` equals `‖c‖`. -/
@[simp] theorem norm_single (n : ℕ) (c : ℂ) : ‖single n c‖ = ‖c‖ :=
  MonoidLpOneAlgebra.norm_single (Multiplicative.ofAdd n) c

/-- Every `a : NatLpOneAlgebra` is the unconditional $\ell^1$-norm sum of its point masses. -/
theorem hasSum_single (a : NatLpOneAlgebra) :
    HasSum (fun k : ℕ ↦ single k (a.ofConv (Multiplicative.ofAdd k))) a := by
  let e : ℕ ≃ Multiplicative ℕ :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, toAdd_ofAdd, ofAdd_toAdd⟩
  exact (e.hasSum_iff).2 (MonoidLpOneAlgebra.hasSum_single a)

/-- Definitional equation `(1 : NatLpOneAlgebra) = single 0 1`. -/
theorem one_def : (1 : NatLpOneAlgebra) = single 0 1 := MonoidLpOneAlgebra.one_def

/-- Causal convolution of point masses:
`single m c₁ * single n c₂ = single (m + n) (c₁ * c₂)`. -/
@[simp] theorem single_mul_single (m n : ℕ) (c₁ c₂ : ℂ) :
    single m c₁ * single n c₂ = single (m + n) (c₁ * c₂) := by
  simpa only [single_def, ofAdd_add] using
    MonoidLpOneAlgebra.single_mul_single (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) c₁ c₂

/-- The complex scalar embedding `algebraMap ℂ NatLpOneAlgebra c` equals `single 0 c`. -/
@[grind =] theorem algebraMap_eq_single (c : ℂ) :
    algebraMap ℂ NatLpOneAlgebra c = single 0 c :=
  MonoidLpOneAlgebra.algebraMap_eq_single c

/-- The forward shift generator `S = δ_1` in `NatLpOneAlgebra`. -/
@[expose] def shift : NatLpOneAlgebra := single 1 1

/-- Definitional equation `shift = single 1 1`. -/
theorem shift_def : shift = single 1 1 := (rfl)

/-- The `(Multiplicative.ofAdd 1)`-coordinate of `shift` is `1`. -/
@[simp] theorem ofConv_shift_one : shift.ofConv (Multiplicative.ofAdd 1) = 1 :=
  ofConv_single_ofAdd_self 1 1

/-- Every coordinate of `shift` at `Multiplicative.ofAdd n` for `n ≠ 1` vanishes. -/
theorem ofConv_shift_of_ne {n : ℕ} (hn : n ≠ 1) :
    shift.ofConv (Multiplicative.ofAdd n) = 0 :=
  ofConv_single_ofAdd_of_ne 1 hn

/-- The $\ell^1$ norm of `shift` is `1`. -/
@[simp] theorem norm_shift : ‖shift‖ = 1 := by rw [shift_def, norm_single, norm_one]

/-- The $k$-th causal convolution power of `shift` is the point mass `single k 1`. -/
@[simp] theorem shift_pow (k : ℕ) : shift ^ k = single k 1 := by
  induction k with
  | zero => rw [pow_zero, one_def]
  | succ k ih => rw [pow_succ, ih, shift_def, single_mul_single, mul_one]

/-- Scaling `shift ^ k` by `c : ℂ` produces `single k c`. -/
theorem smul_shift_pow (c : ℂ) (k : ℕ) : c • shift ^ k = single k c := by
  rw [shift_pow, ← single_smul, mul_one]

/-- Unconditional $\ell^1$-norm series representation
`∑' k, a.ofConv (Multiplicative.ofAdd k) • shift ^ k = a`. -/
theorem hasSum_smul_shift_pow (a : NatLpOneAlgebra) :
    HasSum (fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k) • shift ^ k) a := by
  simpa only [smul_shift_pow] using hasSum_single a

/-- Partial shift-power sums `∑ k ∈ Finset.range N, a.ofConv (ofAdd k) • shift ^ k` converge
to `a` in the $\ell^1$ norm as `N → ∞`. -/
theorem tendsto_sum_range_smul_shift_pow (a : NatLpOneAlgebra) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a.ofConv (Multiplicative.ofAdd k) • shift ^ k)
      atTop (𝓝 a) :=
  (hasSum_smul_shift_pow a).tendsto_sum_nat

/-! ### Closed-disk evaluation, continuity, holomorphy, and Taylor uniqueness -/

/-- Generating power-series evaluation `∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * z ^ k` at
`z : ℂ`. -/
@[expose] def diskEval (z : ℂ) (a : NatLpOneAlgebra) : ℂ :=
  ∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * z ^ k

/-- Definitional equation
`diskEval z a = ∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * z ^ k`. -/
theorem diskEval_def (z : ℂ) (a : NatLpOneAlgebra) :
    diskEval z a = ∑' k : ℕ, a.ofConv (Multiplicative.ofAdd k) * z ^ k := (rfl)

/-- On `‖z‖ ≤ 1`, term norms `‖a.ofConv (Multiplicative.ofAdd k) * z ^ k‖` are summable. -/
theorem summable_norm_diskEval_term {z : ℂ} (hz : ‖z‖ ≤ 1) (a : NatLpOneAlgebra) :
    Summable fun k : ℕ ↦ ‖a.ofConv (Multiplicative.ofAdd k) * z ^ k‖ :=
  ((MonoidLpOneAlgebra.summable_norm_ofConv a).comp_injective
      Multiplicative.ofAdd.injective).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- On `‖z‖ ≤ 1`, the series `k ↦ a.ofConv (Multiplicative.ofAdd k) * z ^ k` is summable. -/
theorem summable_diskEval_term {z : ℂ} (hz : ‖z‖ ≤ 1) (a : NatLpOneAlgebra) :
    Summable fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k) * z ^ k :=
  (summable_norm_diskEval_term hz a).of_norm

/-- On `‖z‖ ≤ 1`, `k ↦ a.ofConv (Multiplicative.ofAdd k) * z ^ k` sums to `diskEval z a`. -/
theorem hasSum_diskEval {z : ℂ} (hz : ‖z‖ ≤ 1) (a : NatLpOneAlgebra) :
    HasSum (fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k) * z ^ k) (diskEval z a) :=
  (summable_diskEval_term hz a).hasSum

/-- Evaluating `diskEval z` at `0 : NatLpOneAlgebra` yields `0`. -/
@[simp, grind =] theorem diskEval_zero (z : ℂ) : diskEval z 0 = 0 := by simp [diskEval_def]

/-- Evaluating `diskEval z` on a point mass `single n c` yields `c * z ^ n`. -/
@[simp, grind =] theorem diskEval_single (z : ℂ) (n : ℕ) (c : ℂ) :
    diskEval z (single n c) = c * z ^ n := by
  rw [diskEval_def, tsum_eq_single n
    (fun k hk ↦ by rw [ofConv_single_ofAdd_of_ne c hk, zero_mul]), ofConv_single_ofAdd_self]

/-- Evaluating `diskEval z` on `MonoidLpOneAlgebra.single m c` yields
`c * z ^ Multiplicative.toAdd m`. -/
@[simp] theorem diskEval_monoidSingle (z : ℂ) (m : Multiplicative ℕ) (c : ℂ) :
    diskEval z (MonoidLpOneAlgebra.single m c) = c * z ^ Multiplicative.toAdd m := by
  rw [show MonoidLpOneAlgebra.single m c = single (Multiplicative.toAdd m) c by
    rw [single_def, ofAdd_toAdd]]
  exact diskEval_single z (Multiplicative.toAdd m) c

/-- Evaluating `diskEval z` at `1 : NatLpOneAlgebra` yields `1`. -/
@[simp, grind =] theorem diskEval_one (z : ℂ) : diskEval z 1 = 1 := by simp [one_def]

/-- Evaluating `diskEval z` at `shift` yields `z`. -/
@[simp, grind =] theorem diskEval_shift (z : ℂ) : diskEval z shift = z := by simp [shift_def]

/-- Evaluating `diskEval z` on an embedded scalar `algebraMap ℂ NatLpOneAlgebra c` yields `c`. -/
@[grind =] theorem diskEval_algebraMap (z c : ℂ) :
    diskEval z (algebraMap ℂ NatLpOneAlgebra c) = c := by
  rw [algebraMap_eq_single, diskEval_single, pow_zero, mul_one]

/-- `diskEval z` commutes with negation. -/
@[simp, grind =] theorem diskEval_neg (z : ℂ) (a : NatLpOneAlgebra) :
    diskEval z (-a) = -diskEval z a := by
  simp only [diskEval_def, MonoidLpOneAlgebra.ofConv_neg_apply, neg_mul, tsum_neg]

/-- `diskEval z` commutes with complex scalar multiplication. -/
@[simp, grind =] theorem diskEval_smul (z c : ℂ) (a : NatLpOneAlgebra) :
    diskEval z (c • a) = c * diskEval z a := by
  simp only [diskEval_def, MonoidLpOneAlgebra.ofConv_smul_apply, mul_assoc, tsum_mul_left]

/-- Evaluating `diskEval` at the origin `z = 0` recovers the `1`-coordinate `a.ofConv 1`. -/
@[simp, grind =] theorem diskEval_zero_left (a : NatLpOneAlgebra) :
    diskEval 0 a = a.ofConv 1 := by
  rw [diskEval_def, tsum_eq_single 0 (fun k hk ↦ by simp [hk])]; simp

/-- On `‖z‖ ≤ 1`, `diskEval z` preserves addition. -/
theorem diskEval_add {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : NatLpOneAlgebra) :
    diskEval z (a + b) = diskEval z a + diskEval z b := by
  simp only [diskEval_def, MonoidLpOneAlgebra.ofConv_add_apply, add_mul]
  exact (summable_diskEval_term hz a).tsum_add (summable_diskEval_term hz b)

/-- On `‖z‖ ≤ 1`, `diskEval z` preserves subtraction. -/
theorem diskEval_sub {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : NatLpOneAlgebra) :
    diskEval z (a - b) = diskEval z a - diskEval z b := by
  rw [sub_eq_add_neg, diskEval_add hz, diskEval_neg, sub_eq_add_neg]

private theorem hasSum_cauchy_of_prod {M : Type*} [SeminormedAddCommGroup M]
    (f : ℕ → ℕ → M) {s : M} (hprod : HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) s) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k (n - k)) s := by
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun x := (x.2.val, x.1 - x.2.val)
      invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨n, k, hk⟩ ↦ by
        have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
        exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg (· + 1) hn)).2 rfl)
      right_inv := fun ⟨j, m⟩ ↦ Prod.ext rfl (Nat.add_sub_cancel_left j m) }
  exact (e.hasSum_iff.2 hprod).sigma fun n ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f k (n - k)) (n + 1)]
    exact hasSum_fintype (fun k : Fin (n + 1) ↦ f k.val (n - k.val))

/-- On `‖z‖ ≤ 1`, `diskEval z` intertwines causal convolution with complex multiplication. -/
theorem diskEval_mul {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : NatLpOneAlgebra) :
    diskEval z (a * b) = diskEval z a * diskEval z b := by
  have hcauchy := hasSum_cauchy_of_prod
    (fun j k ↦ (a.ofConv (Multiplicative.ofAdd j) * z ^ j) *
      (b.ofConv (Multiplicative.ofAdd k) * z ^ k)) <|
    (hasSum_diskEval hz a).mul (hasSum_diskEval hz b)
      (summable_mul_of_summable_norm (summable_norm_diskEval_term hz a)
        (summable_norm_diskEval_term hz b))
  refine (hasSum_diskEval hz (a * b)).unique (hcauchy.congr_fun fun n ↦ ?_)
  rw [MonoidLpOneAlgebra.ofConv_mul_ofAdd, Finset.sum_mul]; symm
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    a.ofConv (Multiplicative.ofAdd k) * z ^ k *
        (b.ofConv (Multiplicative.ofAdd (n - k)) * z ^ (n - k))
      = a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k)) *
          (z ^ k * z ^ (n - k)) := by ring
    _ = a.ofConv (Multiplicative.ofAdd k) * b.ofConv (Multiplicative.ofAdd (n - k)) * z ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]

/-- Closed-disk evaluation bundled as a unital $\mathbb{C}$-algebra homomorphism
`NatLpOneAlgebra →ₐ[ℂ] ℂ` for `‖z‖ ≤ 1`. -/
@[expose] def diskEvalAlgHom {z : ℂ} (hz : ‖z‖ ≤ 1) : NatLpOneAlgebra →ₐ[ℂ] ℂ where
  toFun := diskEval z
  map_one' := diskEval_one z
  map_mul' := diskEval_mul hz
  map_zero' := diskEval_zero z
  map_add' := diskEval_add hz
  commutes' := diskEval_algebraMap z

/-- Applying `diskEvalAlgHom hz` agrees with `diskEval z`. -/
@[simp, grind =] theorem diskEvalAlgHom_apply {z : ℂ} (hz : ‖z‖ ≤ 1) (a : NatLpOneAlgebra) :
    diskEvalAlgHom hz a = diskEval z a := (rfl)

/-- On `‖z‖ ≤ 1`, `diskEval z` commutes with natural-number powers. -/
theorem diskEval_pow {z : ℂ} (hz : ‖z‖ ≤ 1) (a : NatLpOneAlgebra) (k : ℕ) :
    diskEval z (a ^ k) = diskEval z a ^ k := map_pow (diskEvalAlgHom hz) a k

/-- Contractivity of closed-disk evaluation: for `‖z‖ ≤ 1`, `‖diskEval z a‖ ≤ ‖a‖`. -/
theorem norm_diskEval_le {z : ℂ} (hz : ‖z‖ ≤ 1) (a : NatLpOneAlgebra) :
    ‖diskEval z a‖ ≤ ‖a‖ := NonUnitalAlgHom.norm_apply_le_self (diskEvalAlgHom hz) a

/-- For `‖z‖ ≤ 1`, `diskEval z : NatLpOneAlgebra → ℂ` is continuous. -/
@[fun_prop] theorem continuous_diskEval {z : ℂ} (hz : ‖z‖ ≤ 1) : Continuous (diskEval z) :=
  ((diskEvalAlgHom hz).toLinearMap.mkContinuous 1 fun a ↦ by
    simpa only [one_mul, AlgHom.toLinearMap_apply, diskEvalAlgHom_apply] using
      norm_diskEval_le hz a).continuous

/-- For every `a : NatLpOneAlgebra`, `z ↦ diskEval z a` is continuous on the closed unit disk
`Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_diskEval_closedBall (a : NatLpOneAlgebra) :
    ContinuousOn (fun z : ℂ ↦ diskEval z a) (Metric.closedBall 0 1) :=
  continuousOn_tsum (fun k ↦ by fun_prop)
    ((MonoidLpOneAlgebra.summable_norm_ofConv a).comp_injective Multiplicative.ofAdd.injective)
    fun k z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz; rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- For every `a : NatLpOneAlgebra`, `z ↦ diskEval z a` has formal power series
`FormalMultilinearSeries.ofScalars ℂ (fun k ↦ a.ofConv (Multiplicative.ofAdd k))` on the open
unit disk of radius `1`. -/
theorem hasFPowerSeriesOnBall_diskEval (a : NatLpOneAlgebra) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ diskEval z a)
      (FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k)))
      0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k : ℕ ↦ a.ofConv (Multiplicative.ofAdd k))
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have h := p.le_radius_of_bound ‖a‖ (r := 1) fun n ↦ by
      rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
      exact MonoidLpOneAlgebra.norm_ofConv_apply_le a (Multiplicative.ofAdd n)
    simpa using h
  have hp := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hsum : p.sum = fun z : ℂ ↦ diskEval z a := by
    funext z; rw [FormalMultilinearSeries.sum, diskEval_def]
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rwa [hsum] at hp

/-- For every `a : NatLpOneAlgebra`, `z ↦ diskEval z a` is complex-analytic on neighborhoods of
every point in `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_diskEval_ball (a : NatLpOneAlgebra) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ diskEval z a) (Metric.ball 0 1) := fun w hw ↦ by
  simpa using (hasFPowerSeriesOnBall_diskEval a).analyticAt_of_mem (y := w)
    (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hw)

/-- The $k$-th complex derivative of `z ↦ diskEval z a` at `0` equals
`k! * a.ofConv (Multiplicative.ofAdd k)`. -/
theorem iteratedDeriv_diskEval_zero (a : NatLpOneAlgebra) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ diskEval z a) 0 =
      (k.factorial : ℂ) * a.ofConv (Multiplicative.ofAdd k) := by
  have h := (hasFPowerSeriesOnBall_diskEval a).factorial_smul 1 (n := k)
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_eq_iteratedFDeriv] at h
  exact h.symm

/-- **Taylor uniqueness on the open unit disk.** Two elements `a, b : NatLpOneAlgebra` have the
same disk evaluation on `Metric.ball (0 : ℂ) 1` if and only if `a = b`. -/
theorem diskEval_eqOn_ball_iff {a b : NatLpOneAlgebra} :
    Set.EqOn (fun z : ℂ ↦ diskEval z a) (fun z : ℂ ↦ diskEval z b) (Metric.ball 0 1) ↔
      a = b := by
  refine ⟨fun heq ↦ ?_, fun h _ _ ↦ by rw [h]⟩
  ext m
  have hev : (fun z : ℂ ↦ diskEval z a) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ diskEval z b) :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1,
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), fun _ hz ↦ heq hz⟩
  have hd := hev.iteratedDeriv_eq (Multiplicative.toAdd m)
  rw [iteratedDeriv_diskEval_zero a, iteratedDeriv_diskEval_zero b, ofAdd_toAdd] at hd
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hd

/-! ### Gelfand characters and causal Wiener--Gelfand disk invertibility -/

/-- Every Gelfand character `χ : WeakDual.characterSpace ℂ NatLpOneAlgebra` sends `shift` to a
complex number of modulus at most `1`. -/
theorem norm_characterSpace_shift_le (χ : WeakDual.characterSpace ℂ NatLpOneAlgebra) :
    ‖χ shift‖ ≤ 1 := by
  have hmem : χ shift ∈ spectrum ℂ shift := WeakDual.CharacterSpace.apply_mem_spectrum χ shift
  have hle : ‖χ shift‖ ≤ ‖shift‖ := by
    simpa [mem_closedBall_zero_iff] using spectrum.subset_closedBall_norm shift hmem
  rwa [norm_shift] at hle

/-- Every Gelfand character `χ` maps `shift` into the closed unit disk `Metric.closedBall 0 1`. -/
theorem characterSpace_shift_mem_closedBall (χ : WeakDual.characterSpace ℂ NatLpOneAlgebra) :
    χ shift ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_characterSpace_shift_le χ)

/-- **Classification of Gelfand characters of `NatLpOneAlgebra`.** Every character
`χ : WeakDual.characterSpace ℂ NatLpOneAlgebra` acts by closed-disk power-series evaluation at
`χ shift ∈ Metric.closedBall 0 1`. -/
theorem characterSpace_apply_eq_diskEval (χ : WeakDual.characterSpace ℂ NatLpOneAlgebra)
    (a : NatLpOneAlgebra) : χ a = diskEval (χ shift) a := by
  have hcont : Continuous (χ : NatLpOneAlgebra → ℂ) := map_continuous χ
  have hlim1 :
      Tendsto (fun N ↦ χ (∑ k ∈ Finset.range N, a.ofConv (Multiplicative.ofAdd k) • shift ^ k))
        atTop (𝓝 (χ a)) :=
    (hcont.tendsto a).comp (tendsto_sum_range_smul_shift_pow a)
  have hpart (N : ℕ) :
      χ (∑ k ∈ Finset.range N, a.ofConv (Multiplicative.ofAdd k) • shift ^ k) =
        ∑ k ∈ Finset.range N, a.ofConv (Multiplicative.ofAdd k) * (χ shift) ^ k := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_pow, smul_eq_mul]
  simp_rw [hpart] at hlim1
  have hlim2 :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a.ofConv (Multiplicative.ofAdd k) * (χ shift) ^ k)
        atTop (𝓝 (diskEval (χ shift) a)) :=
    (hasSum_diskEval (norm_characterSpace_shift_le χ) a).tendsto_sum_nat
  exact tendsto_nhds_unique hlim1 hlim2

/-- Every unital $\mathbb{C}$-algebra homomorphism `φ : NatLpOneAlgebra →ₐ[ℂ] ℂ` acts by
`diskEval (φ shift)` with `‖φ shift‖ ≤ 1`. -/
theorem algHom_apply_eq_diskEval (φ : NatLpOneAlgebra →ₐ[ℂ] ℂ) (a : NatLpOneAlgebra) :
    φ a = diskEval (φ shift) a :=
  characterSpace_apply_eq_diskEval (WeakDual.CharacterSpace.equivAlgHom.symm φ) a

private theorem diskEval_mem_characterSpace {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ({ toLinearMap := (diskEvalAlgHom hz).toLinearMap
       cont := continuous_diskEval hz } : WeakDual ℂ NatLpOneAlgebra) ∈
      WeakDual.characterSpace ℂ NatLpOneAlgebra := by
  refine ⟨fun h0 ↦ one_ne_zero (α := ℂ) ?_, fun a b ↦ diskEval_mul hz a b⟩
  have h1 := DFunLike.congr_fun h0 (1 : NatLpOneAlgebra)
  change diskEval z 1 = 0 at h1
  rwa [diskEval_one] at h1

/-- Equivalence between Gelfand characters `WeakDual.characterSpace ℂ NatLpOneAlgebra` and points
of the closed unit disk `Metric.closedBall (0 : ℂ) 1`, sending `χ` to `χ shift`. -/
@[expose] def characterSpaceEquivClosedBall :
    WeakDual.characterSpace ℂ NatLpOneAlgebra ≃ Metric.closedBall (0 : ℂ) 1 where
  toFun χ := ⟨χ shift, characterSpace_shift_mem_closedBall χ⟩
  invFun z :=
    ⟨{ toLinearMap := (diskEvalAlgHom (mem_closedBall_zero_iff.mp z.property)).toLinearMap
       cont := by exact continuous_diskEval (mem_closedBall_zero_iff.mp z.property) },
     by exact diskEval_mem_characterSpace (mem_closedBall_zero_iff.mp z.property)⟩
  left_inv χ := by ext a; exact (characterSpace_apply_eq_diskEval χ a).symm
  right_inv z := Subtype.ext <| by change diskEval (z : ℂ) shift = (z : ℂ); exact diskEval_shift _

/-- Forward evaluation of `characterSpaceEquivClosedBall` sends `χ` to `χ shift`. -/
@[simp] theorem coe_characterSpaceEquivClosedBall_apply
    (χ : WeakDual.characterSpace ℂ NatLpOneAlgebra) :
    (characterSpaceEquivClosedBall χ : ℂ) = χ shift := (rfl)

/-- Inverse evaluation of `characterSpaceEquivClosedBall` sends `z` to `diskEval z`. -/
@[simp] theorem characterSpaceEquivClosedBall_symm_apply
    (z : Metric.closedBall (0 : ℂ) 1) (a : NatLpOneAlgebra) :
    characterSpaceEquivClosedBall.symm z a = diskEval (z : ℂ) a := (rfl)

/-- **Causal Wiener--Gelfand closed-disk invertibility theorem.** An element
`a : NatLpOneAlgebra` is invertible in `NatLpOneAlgebra` if and only if `diskEval z a ≠ 0` for
every `z ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem isUnit_iff_forall_diskEval_ne_zero {a : NatLpOneAlgebra} :
    IsUnit a ↔ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, diskEval z a ≠ 0 := by
  refine ⟨fun ha z hz ↦ ?_, fun hne ↦ ?_⟩
  · exact (ha.map (diskEvalAlgHom (mem_closedBall_zero_iff.mp hz))).ne_zero
  · by_contra ha
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
    exact hne (χ shift) (characterSpace_shift_mem_closedBall χ)
      ((characterSpace_apply_eq_diskEval χ a).symm.trans hχ)

/-- The complex spectrum of `a : NatLpOneAlgebra` is the image of `Metric.closedBall (0 : ℂ) 1`
under `z ↦ diskEval z a`. -/
theorem spectrum_eq_image_closedBall (a : NatLpOneAlgebra) :
    spectrum ℂ a = (fun z : ℂ ↦ diskEval z a) '' Metric.closedBall (0 : ℂ) 1 := by
  ext w; rw [spectrum.mem_iff, isUnit_iff_forall_diskEval_ne_zero]; push Not
  simp only [Set.mem_image]
  refine ⟨fun ⟨z, hz, hwz⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, hwz⟩ ↦ ⟨z, hz, ?_⟩⟩
  · rw [diskEval_sub (mem_closedBall_zero_iff.mp hz), diskEval_algebraMap, sub_eq_zero] at hwz
    exact hwz.symm
  · rw [diskEval_sub (mem_closedBall_zero_iff.mp hz), diskEval_algebraMap, hwz, sub_self]

/-- **Separating witness (`S` is not causal-invertible).** The forward shift `shift` is not a unit
in `NatLpOneAlgebra` (even though `‖diskEval z shift‖ = ‖z‖ = 1` on the unit circle). -/
theorem not_isUnit_shift : ¬ IsUnit shift := by
  rw [isUnit_iff_forall_diskEval_ne_zero]; push Not
  exact ⟨0, mem_closedBall_self zero_le_one, diskEval_shift 0⟩

/-- **Linear shift-resolvent invertibility threshold.** For `c : ℂ`,
`algebraMap ℂ NatLpOneAlgebra c - shift` is a unit in `NatLpOneAlgebra` if and only if `1 < ‖c‖`. -/
theorem isUnit_algebraMap_sub_shift_iff (c : ℂ) :
    IsUnit (algebraMap ℂ NatLpOneAlgebra c - shift) ↔ 1 < ‖c‖ := by
  rw [isUnit_iff_forall_diskEval_ne_zero]
  refine ⟨fun h ↦ lt_of_not_ge fun hc ↦ ?_, fun hc z hz ↦ ?_⟩
  · refine h c (mem_closedBall_zero_iff.2 hc) ?_
    rw [diskEval_sub hc, diskEval_algebraMap, diskEval_shift, sub_self]
  · rw [diskEval_sub (mem_closedBall_zero_iff.mp hz), diskEval_algebraMap, diskEval_shift,
      sub_ne_zero]
    rintro rfl; exact hc.not_ge (mem_closedBall_zero_iff.mp hz)

end NatLpOneAlgebra

end DiscreteConvolution
