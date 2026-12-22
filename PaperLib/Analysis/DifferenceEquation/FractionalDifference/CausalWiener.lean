/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Causal $\ell^1(\mathbb{N}, \mathbb{C})$ Convolution Algebra and the Analytic Wiener $1/f$ Theorem

This module develops the one-sided (causal) Cauchy convolution algebra on $\mathbb{N}$, connecting
Mathlib's `DiscreteConvolution.addRingConvolution` (`⋆ᵣ₊`) on `ℕ → R` with finite antidiagonal and
range sums, establishing lower-triangular Toeplitz injectivity, constructing the unital commutative
complex Banach algebra `PaperLib.DiscreteConvolution.CausalLpOneAlgebra` wrapping
`lp (fun _ : ℕ ↦ ℂ) 1`, classifying its Gelfand character space as evaluation on
`Metric.closedBall (0 : ℂ) 1`, proving the scalar and matrix causal analytic Wiener $1/f$
invertibility theorems, and proving the $\ell^1 * c_0 \to 0$ and $\ell^1 * c \to (\sum a) \cdot L$
asymptotic convolution lemmas.

## Main declarations

* `PaperLib.DiscreteConvolution.nat_addRingConvolution_apply`,
  `PaperLib.DiscreteConvolution.nat_addRingConvolution_apply_swap`,
  `PaperLib.DiscreteConvolution.nat_addRingConvolution_apply_zero`,
  `PaperLib.DiscreteConvolution.nat_addRingConvolution_add`,
  `PaperLib.DiscreteConvolution.nat_add_addRingConvolution`,
  `PaperLib.DiscreteConvolution.nat_addRingConvolution_assoc`,
  `PaperLib.DiscreteConvolution.nat_addRingConvolution_right_injective`,
  `PaperLib.DiscreteConvolution.nat_addRingConvolution_left_injective`: finite-sum formulas,
  unconditional associativity, and lower-triangular Toeplitz injectivity for `addRingConvolution`
  on `ℕ → R`.
* `PaperLib.DiscreteConvolution.CausalLpOneAlgebra`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.coeff`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.ofCoeff`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.linearIsometryEquiv`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.single`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.single_mul_single`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.single_one_pow`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.hasSum_single`: causal
  $\ell^1(\mathbb{N}, \mathbb{C})$ unital commutative Banach algebra under Cauchy convolution.
* `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.evalDisk`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.continuousOn_evalDisk`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.evalDiskAlgHom`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.algHom_apply_eq_evalDisk`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.algHomEquivClosedBall`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.characterSpace_apply_eq_evalDisk`: closed-disk
  power series evaluation and Gelfand character classification.
* `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.isUnit_iff_forall_evalDisk_ne_zero`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.spectrum_eq_image_evalDisk`,
  `PaperLib.DiscreteConvolution.exists_summable_nat_addRingConvolution_inv_iff`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.isUnit_matrix_iff_forall_det_ne_zero`: scalar
  and matrix causal analytic Wiener $1/f$ invertibility theorems.
* Discrete Cauchy convolution limit lemmas for $\ell^1 * c_0$ and $\ell^1 * c$:
`PaperLib.DiscreteConvolution.tendsto_nat_addRingConvolution_zero_of_summable_norm_of_tendsto_zero`
  and `PaperLib.DiscreteConvolution.tendsto_nat_addRingConvolution_of_summable_norm_of_tendsto`.
* `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.halfGeom`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.isUnit_one_sub_half_shift`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.evalDisk_one_sub_shift_ne_zero_of_mem_ball`,
  `PaperLib.DiscreteConvolution.CausalLpOneAlgebra.not_isUnit_one_sub_shift`: positive geometric
  witness and boundary sharpness witness for `Metric.closedBall (0 : ℂ) 1`.

## References

* Prashant M. Gade, Sachin Bhalekar, Janardhan Chevala, *Analysis of the maps with variable
  fractional order*, arXiv:2502.07290 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped ENNReal DiscreteConvolution

namespace PaperLib.DiscreteConvolution

open _root_.DiscreteConvolution

/-! ### Finite-sum Cauchy convolution on `ℕ` and lower-triangular Toeplitz injectivity -/

section NatConvolution

section NonUnitalNonAssocSemiring
variable {R : Type*} [NonUnitalNonAssocSemiring R] [TopologicalSpace R]

/-- On `ℕ`, additive ring convolution `(f ⋆ᵣ₊ g) n` equals the finite Cauchy sum
`∑ s ∈ Finset.range (n + 1), f s * g (n - s)`. -/
theorem nat_addRingConvolution_apply_swap (f g : ℕ → R) (n : ℕ) :
    (f ⋆ᵣ₊ g) n = ∑ s ∈ Finset.range (n + 1), f s * g (n - s) := by
  rw [addRingConvolution_eq_sum_antidiagonal]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i * g j) n

/-- On `ℕ`, additive ring convolution `(f ⋆ᵣ₊ g) n` equals the finite Cauchy sum
`∑ s ∈ Finset.range (n + 1), f (n - s) * g s`. -/
theorem nat_addRingConvolution_apply (f g : ℕ → R) (n : ℕ) :
    (f ⋆ᵣ₊ g) n = ∑ s ∈ Finset.range (n + 1), f (n - s) * g s := by
  rw [addRingConvolution_eq_sum_antidiagonal, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p ↦ f p.2 * g p.1) n

/-- At `n = 0`, causal convolution on `ℕ` evaluates to `f 0 * g 0`. -/
theorem nat_addRingConvolution_apply_zero (f g : ℕ → R) : (f ⋆ᵣ₊ g) 0 = f 0 * g 0 := by
  rw [nat_addRingConvolution_apply, Finset.sum_range_one, Nat.sub_zero]

/-- Left distributivity of `addRingConvolution` on `ℕ → R` without topological separation or
summability hypotheses, since every fiber is finite. -/
theorem nat_addRingConvolution_add (f g h : ℕ → R) : f ⋆ᵣ₊ (g + h) = f ⋆ᵣ₊ g + f ⋆ᵣ₊ h := by
  ext n; simp only [Pi.add_apply, nat_addRingConvolution_apply, mul_add, Finset.sum_add_distrib]

/-- Right distributivity of `addRingConvolution` on `ℕ → R` without topological separation or
summability hypotheses, since every fiber is finite. -/
theorem nat_add_addRingConvolution (f g h : ℕ → R) : (f + g) ⋆ᵣ₊ h = f ⋆ᵣ₊ h + g ⋆ᵣ₊ h := by
  ext n; simp only [Pi.add_apply, nat_addRingConvolution_apply, add_mul, Finset.sum_add_distrib]
end NonUnitalNonAssocSemiring

section NonUnitalSemiring
variable {R : Type*} [NonUnitalSemiring R] [TopologicalSpace R]

/-- Associativity of `addRingConvolution` on `ℕ → R`. Because every addition fiber of `ℕ` is
finite, no `Summable` or topological semiring assumption is needed. -/
theorem nat_addRingConvolution_assoc (f g h : ℕ → R) :
    (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) := by
  ext n
  simp only [nat_addRingConvolution_apply_swap, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · rintro ⟨i, j⟩ hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
  · rintro ⟨k, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp; rw [show i + (k - i) = k by omega]
  · rintro ⟨i, j⟩ _; dsimp; rw [Nat.add_sub_cancel_left]
  · rintro ⟨k, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp; rw [show n - k = n - i - (k - i) by omega, mul_assoc]

end NonUnitalSemiring

section Ring
variable {R : Type*} [Ring R] [TopologicalSpace R]

/-- Lower-triangular Toeplitz right injectivity on `ℕ → R`: if `f 0` is a unit, then causal
convolution `g ↦ f ⋆ᵣ₊ g` is injective. -/
theorem nat_addRingConvolution_right_injective {f : ℕ → R} (hf : IsUnit (f 0)) :
    Function.Injective fun g : ℕ → R ↦ f ⋆ᵣ₊ g := by
  intro g₁ g₂ hfg; ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : (f ⋆ᵣ₊ g₁) n = (f ⋆ᵣ₊ g₂) n := congrFun hfg n
    rw [nat_addRingConvolution_apply, nat_addRingConvolution_apply,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self] at hn
    have hprev : ∑ s ∈ Finset.range n, f (n - s) * g₁ s =
        ∑ s ∈ Finset.range n, f (n - s) * g₂ s :=
      Finset.sum_congr rfl fun s hs ↦ by rw [ih s (Finset.mem_range.mp hs)]
    rw [hprev] at hn; exact hf.mul_right_inj.mp (add_left_cancel hn)

/-- Lower-triangular Toeplitz left injectivity on `ℕ → R`: if `g 0` is a unit, then causal
convolution `f ↦ f ⋆ᵣ₊ g` is injective. -/
theorem nat_addRingConvolution_left_injective {g : ℕ → R} (hg : IsUnit (g 0)) :
    Function.Injective fun f : ℕ → R ↦ f ⋆ᵣ₊ g := by
  intro f₁ f₂ hfg; ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : (f₁ ⋆ᵣ₊ g) n = (f₂ ⋆ᵣ₊ g) n := congrFun hfg n
    rw [nat_addRingConvolution_apply_swap, nat_addRingConvolution_apply_swap,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self] at hn
    have hprev : ∑ s ∈ Finset.range n, f₁ s * g (n - s) =
        ∑ s ∈ Finset.range n, f₂ s * g (n - s) :=
      Finset.sum_congr rfl fun s hs ↦ by rw [ih s (Finset.mem_range.mp hs)]
    rw [hprev] at hn; exact hg.mul_left_inj.mp (add_left_cancel hn)

end Ring
end NatConvolution

/-! ### The causal $\ell^1(\mathbb{N}, \mathbb{C})$ Banach algebra `CausalLpOneAlgebra` -/

/-- The causal discrete $\ell^1(\mathbb{N}, \mathbb{C})$ Cauchy convolution Banach algebra,
wrapping `lp (fun _ : ℕ ↦ ℂ) 1` via `toCausal` and `ofCausal`. -/
@[ext]
structure CausalLpOneAlgebra where
  /-- Regard an absolutely summable sequence on `ℕ` as an element of `CausalLpOneAlgebra`. -/
  toCausal ::
  /-- The underlying `ℓ¹(ℕ, ℂ)` sequence of an element of `CausalLpOneAlgebra`. -/
  ofCausal : lp (fun _ : ℕ ↦ ℂ) 1

namespace CausalLpOneAlgebra

section BanachSpace

/-- Unwrapping `toCausal f` recovers the underlying $\ell^1$ sequence `f`. -/
@[simp] theorem ofCausal_toCausal (f : lp (fun _ : ℕ ↦ ℂ) 1) : (toCausal f).ofCausal = f := (rfl)

/-- Wrapping `a.ofCausal` via `toCausal` recovers `a`. -/
@[simp] theorem toCausal_ofCausal (a : CausalLpOneAlgebra) : toCausal a.ofCausal = a := (rfl)

/-- `ofCausal` is injective on `CausalLpOneAlgebra`. -/
theorem ofCausal_injective :
    Function.Injective (ofCausal : CausalLpOneAlgebra → lp (fun _ : ℕ ↦ ℂ) 1) :=
  fun _ _ ↦ CausalLpOneAlgebra.ext

/-- Equivalence between `CausalLpOneAlgebra` and `lp (fun _ : ℕ ↦ ℂ) 1`. -/
def equiv : CausalLpOneAlgebra ≃ lp (fun _ : ℕ ↦ ℂ) 1 :=
  ⟨ofCausal, toCausal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `equiv` is `ofCausal`. -/
@[simp] theorem equiv_apply (a : CausalLpOneAlgebra) : equiv a = a.ofCausal := (rfl)

/-- Inverse evaluation of `equiv` is `toCausal`. -/
@[simp] theorem equiv_symm_apply (f : lp (fun _ : ℕ ↦ ℂ) 1) : equiv.symm f = toCausal f := (rfl)

/-- Additive commutative group structure on `CausalLpOneAlgebra`. -/
instance instAddCommGroup : AddCommGroup CausalLpOneAlgebra := equiv.addCommGroup

/-- Additive equivalence between `CausalLpOneAlgebra` and `lp (fun _ : ℕ ↦ ℂ) 1`. -/
def addEquiv : CausalLpOneAlgebra ≃+ lp (fun _ : ℕ ↦ ℂ) 1 := { equiv with map_add' _ _ := rfl }

/-- Forward evaluation of `addEquiv` is `ofCausal`. -/
@[simp] theorem addEquiv_apply (a : CausalLpOneAlgebra) : addEquiv a = a.ofCausal := (rfl)

/-- Inverse evaluation of `addEquiv` is `toCausal`. -/
@[simp] theorem addEquiv_symm_apply (f : lp (fun _ : ℕ ↦ ℂ) 1) :
    addEquiv.symm f = toCausal f := (rfl)

/-- Complex module structure on `CausalLpOneAlgebra`. -/
instance instModule : Module ℂ CausalLpOneAlgebra := addEquiv.module ℂ

/-- Complex linear equivalence between `CausalLpOneAlgebra` and `lp (fun _ : ℕ ↦ ℂ) 1`. -/
def linearEquiv : CausalLpOneAlgebra ≃ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  { addEquiv with map_smul' _ _ := rfl }

/-- Forward evaluation of `linearEquiv` is `ofCausal`. -/
@[simp] theorem linearEquiv_apply (a : CausalLpOneAlgebra) : linearEquiv a = a.ofCausal := (rfl)

/-- Inverse evaluation of `linearEquiv` is `toCausal`. -/
@[simp] theorem linearEquiv_symm_apply (f : lp (fun _ : ℕ ↦ ℂ) 1) :
    linearEquiv.symm f = toCausal f := (rfl)

/-- Normed additive commutative group structure on `CausalLpOneAlgebra` induced by `ofCausal`. -/
instance instNormedAddCommGroup : NormedAddCommGroup CausalLpOneAlgebra :=
  NormedAddCommGroup.induced _ _ (linearEquiv : CausalLpOneAlgebra ≃ₗ[ℂ] _) linearEquiv.injective

/-- Normed complex vector space structure on `CausalLpOneAlgebra` induced by `ofCausal`. -/
instance instNormedSpace : NormedSpace ℂ CausalLpOneAlgebra :=
  NormedSpace.induced ℂ _ _ (linearEquiv : CausalLpOneAlgebra ≃ₗ[ℂ] _)

/-- Definitional equation `‖a‖ = ‖a.ofCausal‖` for the $\ell^1$ norm on `CausalLpOneAlgebra`. -/
theorem norm_def (a : CausalLpOneAlgebra) : ‖a‖ = ‖a.ofCausal‖ := (rfl)

/-- The $\ell^1$ norm of `a.ofCausal` equals `‖a‖`. -/
@[simp] theorem norm_ofCausal (a : CausalLpOneAlgebra) : ‖a.ofCausal‖ = ‖a‖ := (rfl)

/-- The norm of `toCausal f` equals `‖f‖`. -/
@[simp] theorem norm_toCausal (f : lp (fun _ : ℕ ↦ ℂ) 1) : ‖toCausal f‖ = ‖f‖ := (rfl)

/-- Complex linear isometric equivalence between `CausalLpOneAlgebra` and `lp (fun _ : ℕ ↦ ℂ) 1`.
-/
def linearIsometryEquiv : CausalLpOneAlgebra ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
  { linearEquiv with norm_map' := norm_ofCausal }

/-- Forward evaluation of `linearIsometryEquiv` is `ofCausal`. -/
@[simp] theorem linearIsometryEquiv_apply (a : CausalLpOneAlgebra) :
    linearIsometryEquiv a = a.ofCausal := (rfl)

/-- Inverse evaluation of `linearIsometryEquiv` is `toCausal`. -/
@[simp] theorem linearIsometryEquiv_symm_apply (f : lp (fun _ : ℕ ↦ ℂ) 1) :
    linearIsometryEquiv.symm f = toCausal f := (rfl)

/-- Completeness of `CausalLpOneAlgebra` inherited isometrically from `lp (fun _ : ℕ ↦ ℂ) 1`. -/
instance instCompleteSpace : CompleteSpace CausalLpOneAlgebra :=
  linearIsometryEquiv.toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- The $n$-th coefficient `a.ofCausal n` of `a : CausalLpOneAlgebra`. -/
def coeff (a : CausalLpOneAlgebra) (n : ℕ) : ℂ := a.ofCausal n

/-- Definitional equation `a.coeff n = a.ofCausal n`. -/
theorem coeff_def (a : CausalLpOneAlgebra) (n : ℕ) : a.coeff n = a.ofCausal n := (rfl)

/-- Coefficient formula for `toCausal f`. -/
@[simp] theorem coeff_toCausal (f : lp (fun _ : ℕ ↦ ℂ) 1) (n : ℕ) :
    (toCausal f).coeff n = f n := (rfl)

/-- Extensionality of elements in `CausalLpOneAlgebra` via their coefficient sequences. -/
theorem ext_coeff {a b : CausalLpOneAlgebra} (h : ∀ n : ℕ, a.coeff n = b.coeff n) : a = b := by
  ext n; exact h n

/-- The coefficient map `coeff : CausalLpOneAlgebra → ℕ → ℂ` is injective. -/
theorem coeff_injective : Function.Injective coeff := fun _ _ h ↦ ext_coeff (congrFun h)

/-- Every coefficient of `0 : CausalLpOneAlgebra` is `0`. -/
@[simp] theorem coeff_zero (n : ℕ) : (0 : CausalLpOneAlgebra).coeff n = 0 := (rfl)

/-- Addition acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_add (a b : CausalLpOneAlgebra) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n := (rfl)

/-- Negation acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_neg (a : CausalLpOneAlgebra) (n : ℕ) : (-a).coeff n = -a.coeff n := (rfl)

/-- Subtraction acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_sub (a b : CausalLpOneAlgebra) (n : ℕ) :
    (a - b).coeff n = a.coeff n - b.coeff n := (rfl)

/-- Complex scalar multiplication acts coordinatewise on `coeff`. -/
@[simp] theorem coeff_smul (c : ℂ) (a : CausalLpOneAlgebra) (n : ℕ) :
    (c • a).coeff n = c * a.coeff n := (rfl)

/-- Finite sums act coordinatewise on `coeff`. -/
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → CausalLpOneAlgebra) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- The $\ell^1$ norm of `a : CausalLpOneAlgebra` is the unconditional sum of `‖a.coeff n‖`. -/
theorem hasSum_norm_coeff (a : CausalLpOneAlgebra) :
    HasSum (fun n : ℕ ↦ ‖a.coeff n‖) ‖a‖ := lp.hasSum_norm_one a.ofCausal

/-- The $\ell^1$ norm of `a : CausalLpOneAlgebra` equals `∑' n : ℕ, ‖a.coeff n‖`. -/
theorem tsum_norm_coeff (a : CausalLpOneAlgebra) :
    (∑' n : ℕ, ‖a.coeff n‖) = ‖a‖ := (hasSum_norm_coeff a).tsum_eq

/-- The sequence of norms `n ↦ ‖a.coeff n‖` is summable for every `a : CausalLpOneAlgebra`. -/
theorem summable_norm_coeff (a : CausalLpOneAlgebra) :
    Summable fun n : ℕ ↦ ‖a.coeff n‖ := (hasSum_norm_coeff a).summable

/-- The coefficient sequence `a.coeff` is summable in `ℂ` for every `a : CausalLpOneAlgebra`. -/
theorem summable_coeff (a : CausalLpOneAlgebra) : Summable a.coeff :=
  (summable_norm_coeff a).of_norm

/-- Every coefficient of `a : CausalLpOneAlgebra` is bounded in norm by `‖a‖`. -/
theorem norm_coeff_le (a : CausalLpOneAlgebra) (n : ℕ) : ‖a.coeff n‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm one_ne_zero a.ofCausal n

private theorem memℓp_of_summable_norm {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ ‖c n‖) :
    Memℓp c 1 := by
  refine memℓp_gen ?_; simpa only [ENNReal.toReal_one, Real.rpow_one] using hc

/-- Construct an element of `CausalLpOneAlgebra` from an absolutely summable sequence `c : ℕ → ℂ`.
-/
def ofCoeff (c : ℕ → ℂ) (hc : Summable fun n : ℕ ↦ ‖c n‖) : CausalLpOneAlgebra :=
  toCausal ⟨c, by exact memℓp_of_summable_norm hc⟩

/-- Definitional characterization of the `n`-th coefficient of `ofCoeff c hc`. -/
@[simp, grind =] theorem coeff_ofCoeff (c : ℕ → ℂ) (hc : Summable fun n : ℕ ↦ ‖c n‖) (n : ℕ) :
    (ofCoeff c hc).coeff n = c n := (rfl)

/-- Rebuilding `a` from `a.coeff` recovers `a`. -/
@[simp] theorem ofCoeff_coeff (a : CausalLpOneAlgebra) :
    ofCoeff a.coeff a.summable_norm_coeff = a := ext_coeff fun _ ↦ rfl

/-- The $\ell^1$ norm of `ofCoeff c hc` equals `∑' n : ℕ, ‖c n‖`. -/
theorem norm_ofCoeff (c : ℕ → ℂ) (hc : Summable fun n : ℕ ↦ ‖c n‖) :
    ‖ofCoeff c hc‖ = ∑' n : ℕ, ‖c n‖ := (tsum_norm_coeff (ofCoeff c hc)).symm

/-- The point-mass element `c δ_n` in `CausalLpOneAlgebra` supported at index `n : ℕ`. -/
def single (n : ℕ) (c : ℂ) : CausalLpOneAlgebra := toCausal (lp.single 1 n c)

/-- Definitional equation `single n c = toCausal (lp.single 1 n c)`. -/
theorem single_def (n : ℕ) (c : ℂ) : single n c = toCausal (lp.single 1 n c) := (rfl)

/-- Underlying `lp` element of `single n c`. -/
@[simp] theorem ofCausal_single (n : ℕ) (c : ℂ) : (single n c).ofCausal = lp.single 1 n c := (rfl)

/-- The `k`-th coefficient of `single n c` equals `Pi.single n c k`. -/
theorem coeff_single (n k : ℕ) (c : ℂ) : (single n c).coeff k = (Pi.single n c : ℕ → ℂ) k := (rfl)

/-- The `n`-th coefficient of `single n c` is `c`. -/
@[simp] theorem coeff_single_self (n : ℕ) (c : ℂ) : (single n c).coeff n = c := by
  simp [coeff_single]

/-- Every coefficient of `single n c` at `k ≠ n` vanishes. -/
theorem coeff_single_of_ne {n k : ℕ} (c : ℂ) (hne : k ≠ n) : (single n c).coeff k = 0 := by
  rw [coeff_single, Pi.single_eq_of_ne hne]

/-- The point mass with coefficient `0` is `0`. -/
@[simp] theorem single_zero (n : ℕ) : single n 0 = 0 := by
  apply ext_coeff; intro k; rcases eq_or_ne k n with rfl | hkn <;> simp [coeff_single_of_ne, *]

/-- Point masses at the same index preserve addition. -/
@[simp] theorem single_add (n : ℕ) (c₁ c₂ : ℂ) :
    single n (c₁ + c₂) = single n c₁ + single n c₂ := by
  apply ext_coeff; intro k; rcases eq_or_ne k n with rfl | hkn <;> simp [coeff_single_of_ne, *]

/-- Point masses negate in their scalar argument. -/
@[simp] theorem single_neg (n : ℕ) (c : ℂ) : single n (-c) = -single n c := by
  apply ext_coeff; intro k; rcases eq_or_ne k n with rfl | hkn <;> simp [coeff_single_of_ne, *]

/-- Point masses at the same index preserve subtraction. -/
@[simp] theorem single_sub (n : ℕ) (c₁ c₂ : ℂ) :
    single n (c₁ - c₂) = single n c₁ - single n c₂ := by
  rw [sub_eq_add_neg, single_add, single_neg, ← sub_eq_add_neg]

/-- Scaling the value of a point mass pulls out as complex scalar multiplication. -/
@[simp] theorem single_smul (n : ℕ) (r c : ℂ) : single n (r * c) = r • single n c := by
  apply ext_coeff; intro k; rw [coeff_smul]
  rcases eq_or_ne k n with rfl | hkn <;> simp [coeff_single_of_ne, *]

/-- The $\ell^1$ norm of `single n c` is `‖c‖`. -/
@[simp] theorem norm_single (n : ℕ) (c : ℂ) : ‖single n c‖ = ‖c‖ := by
  rw [← norm_ofCausal, ofCausal_single, lp.norm_single zero_lt_one]

/-- The $\ell^1$ norm of a sum of two point masses at distinct indices equals the sum of their
norms. -/
theorem norm_single_add_single_of_ne {m n : ℕ} (hne : m ≠ n) (c₁ c₂ : ℂ) :
    ‖single m c₁ + single n c₂‖ = ‖c₁‖ + ‖c₂‖ := by
  rw [← tsum_norm_coeff, tsum_eq_sum (s := ({m, n} : Finset ℕ))]
  · rw [Finset.sum_pair hne, coeff_add, coeff_add, coeff_single_self, coeff_single_of_ne c₂ hne,
      coeff_single_of_ne c₁ hne.symm, coeff_single_self, add_zero, zero_add]
  · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [coeff_add, coeff_single_of_ne c₁ hk.1, coeff_single_of_ne c₂ hk.2, add_zero, norm_zero]

/-- Every `a : CausalLpOneAlgebra` is the unconditional $\ell^1$-norm sum of its point masses
`single n (a.coeff n)`. -/
theorem hasSum_single (a : CausalLpOneAlgebra) :
    HasSum (fun n : ℕ ↦ single n (a.coeff n)) a := by
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    linearIsometryEquiv_symm_apply, toCausal_ofCausal, single_def, coeff_def] using
    (lp.hasSum_single (p := 1) ENNReal.one_ne_top a.ofCausal).mapL
      linearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

end BanachSpace

/-! ### Cauchy convolution Banach algebra structure -/

section BanachAlgebra

private theorem hasSum_sum_antidiagonal_norm_coeff (a b : CausalLpOneAlgebra) :
    HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, ‖a.coeff p.1‖ * ‖b.coeff p.2‖)
      (‖a‖ * ‖b‖) := by
  have ha' : Summable fun i : ℕ ↦ ‖‖a.coeff i‖‖ := by simpa using summable_norm_coeff a
  have hb' : Summable fun j : ℕ ↦ ‖‖b.coeff j‖‖ := by simpa using summable_norm_coeff b
  have hprod : HasSum (fun p : ℕ × ℕ ↦ ‖a.coeff p.1‖ * ‖b.coeff p.2‖) (‖a‖ * ‖b‖) :=
    (hasSum_norm_coeff a).mul (hasSum_norm_coeff b) (summable_mul_of_summable_norm ha' hb')
  have hsigma :
      HasSum (fun x : Σ n : ℕ, Finset.antidiagonal n ↦ ‖a.coeff x.2.val.1‖ * ‖b.coeff x.2.val.2‖)
        (‖a‖ * ‖b‖) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hprod
  refine hsigma.sigma fun n ↦ ?_
  have hsum := Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ ‖a.coeff p.1‖ * ‖b.coeff p.2‖)
  simpa only [Finset.univ_eq_attach, hsum] using
    hasSum_fintype (fun y : Finset.antidiagonal n ↦ ‖a.coeff y.val.1‖ * ‖b.coeff y.val.2‖)

private theorem norm_conv_coeff_le (a b : CausalLpOneAlgebra) (n : ℕ) :
    ‖(a.coeff ⋆ᵣ₊ b.coeff) n‖ ≤
      ∑ p ∈ Finset.antidiagonal n, ‖a.coeff p.1‖ * ‖b.coeff p.2‖ := by
  rw [addRingConvolution_eq_sum_antidiagonal]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun p _ ↦ (norm_mul _ _).le

private theorem summable_norm_conv_coeff (a b : CausalLpOneAlgebra) :
    Summable fun n : ℕ ↦ ‖(a.coeff ⋆ᵣ₊ b.coeff) n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_conv_coeff_le a b)
    (hasSum_sum_antidiagonal_norm_coeff a b).summable

/-- Multiplication on `CausalLpOneAlgebra` by causal Cauchy convolution of coefficients. -/
instance instMul : Mul CausalLpOneAlgebra where
  mul a b := ofCoeff (a.coeff ⋆ᵣ₊ b.coeff) (by exact summable_norm_conv_coeff a b)

/-- The coefficient sequence of `a * b` is the causal convolution `a.coeff ⋆ᵣ₊ b.coeff`. -/
theorem coeff_mul (a b : CausalLpOneAlgebra) : (a * b).coeff = a.coeff ⋆ᵣ₊ b.coeff := (rfl)

/-- Coordinatewise causal convolution formula for `(a * b).coeff n`. -/
@[simp, grind =] theorem coeff_mul_apply (a b : CausalLpOneAlgebra) (n : ℕ) :
    (a * b).coeff n = (a.coeff ⋆ᵣ₊ b.coeff) n := (rfl)

/-- Finite Cauchy sum formula `(a * b).coeff n = ∑ s ∈ Finset.range (n + 1), a.coeff (n - s) *
b.coeff s`. -/
theorem coeff_mul_eq_sum_range (a b : CausalLpOneAlgebra) (n : ℕ) :
    (a * b).coeff n = ∑ s ∈ Finset.range (n + 1), a.coeff (n - s) * b.coeff s :=
  nat_addRingConvolution_apply a.coeff b.coeff n

/-- Swapped finite Cauchy sum formula `(a * b).coeff n = ∑ s ∈ Finset.range (n + 1), a.coeff s *
b.coeff (n - s)`. -/
theorem coeff_mul_eq_sum_range_swap (a b : CausalLpOneAlgebra) (n : ℕ) :
    (a * b).coeff n = ∑ s ∈ Finset.range (n + 1), a.coeff s * b.coeff (n - s) :=
  nat_addRingConvolution_apply_swap a.coeff b.coeff n

/-- Submultiplicativity of the $\ell^1$ norm under Cauchy convolution: `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : CausalLpOneAlgebra) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  hasSum_le (norm_conv_coeff_le a b) (hasSum_norm_coeff (a * b))
    (hasSum_sum_antidiagonal_norm_coeff a b)

/-- The multiplicative identity of `CausalLpOneAlgebra` is `single 0 1`. -/
instance instOne : One CausalLpOneAlgebra := ⟨single 0 1⟩

/-- Definitional equation `(1 : CausalLpOneAlgebra) = single 0 1`. -/
theorem one_def : (1 : CausalLpOneAlgebra) = single 0 1 := (rfl)

/-- The coefficient sequence of `1 : CausalLpOneAlgebra` is `Pi.single 0 1`. -/
theorem coeff_one : (1 : CausalLpOneAlgebra).coeff = Pi.single 0 1 := (rfl)

/-- Coordinatewise formula for `(1 : CausalLpOneAlgebra).coeff n`. -/
@[simp] theorem coeff_one_apply (n : ℕ) :
    (1 : CausalLpOneAlgebra).coeff n = (Pi.single 0 1 : ℕ → ℂ) n := (rfl)

/-- Every coefficient of `1 : CausalLpOneAlgebra` at `n ≠ 0` vanishes. -/
theorem coeff_one_of_ne {n : ℕ} (hn : n ≠ 0) : (1 : CausalLpOneAlgebra).coeff n = 0 :=
  coeff_single_of_ne 1 hn

/-- `CausalLpOneAlgebra` has unit norm `‖(1 : CausalLpOneAlgebra)‖ = 1`. -/
instance instNormOneClass : NormOneClass CausalLpOneAlgebra where
  norm_one := by rw [one_def, norm_single, norm_one]

/-- Unital Banach ring structure on `CausalLpOneAlgebra`. -/
instance instNormedRing : NormedRing CausalLpOneAlgebra where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  mul_assoc a b c := by exact coeff_injective (nat_addRingConvolution_assoc a.coeff b.coeff c.coeff)
  one_mul a := by exact coeff_injective (single_addRingConvolution a.coeff)
  mul_one a := by exact coeff_injective (addRingConvolution_single a.coeff)
  left_distrib a b c := by
    exact coeff_injective (nat_addRingConvolution_add a.coeff b.coeff c.coeff)
  right_distrib a b c := by
    exact coeff_injective (nat_add_addRingConvolution a.coeff b.coeff c.coeff)
  zero_mul a := by exact coeff_injective (zero_addRingConvolution a.coeff)
  mul_zero a := by exact coeff_injective (addRingConvolution_zero a.coeff)
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

/-- Commutative unital Banach ring structure on `CausalLpOneAlgebra`. -/
instance instNormedCommRing : NormedCommRing CausalLpOneAlgebra where
  __ := instNormedRing
  mul_comm a b := by exact coeff_injective (addRingConvolution_comm a.coeff b.coeff)

/-- Unital complex Banach algebra structure on `CausalLpOneAlgebra`. -/
instance instNormedAlgebra : NormedAlgebra ℂ CausalLpOneAlgebra :=
  { Algebra.ofModule
      (fun c a b ↦ by
        apply ext_coeff; intro n
        rw [coeff_smul, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [coeff_smul, mul_assoc])
      (fun c a b ↦ by
        apply ext_coeff; intro n
        rw [coeff_smul, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [coeff_smul, mul_left_comm]) with
    norm_smul_le := norm_smul_le }

/-- The scalar embedding `algebraMap ℂ CausalLpOneAlgebra c` equals `single 0 c`. -/
@[simp] theorem algebraMap_eq_single (c : ℂ) :
    algebraMap ℂ CausalLpOneAlgebra c = single 0 c := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, mul_one]

/-- Cauchy product of point masses in `CausalLpOneAlgebra`:
`single m c₁ * single n c₂ = single (m + n) (c₁ * c₂)`. -/
@[simp] theorem single_mul_single (m n : ℕ) (c₁ c₂ : ℂ) :
    single m c₁ * single n c₂ = single (m + n) (c₁ * c₂) :=
  coeff_injective (single_addRingConvolution_single m n c₁ c₂)

/-- The $n$-th power of the unit right-shift `single 1 1` is `single n 1`. -/
@[simp] theorem single_one_pow (n : ℕ) : (single 1 1 : CausalLpOneAlgebra) ^ n = single n 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, single_mul_single, mul_one]

/-- Every point mass `single n c` equals `c • (single 1 1) ^ n`. -/
theorem single_eq_smul_single_one_pow (n : ℕ) (c : ℂ) :
    single n c = c • (single 1 1 : CausalLpOneAlgebra) ^ n := by
  rw [single_one_pow, ← single_smul, mul_one]

end BanachAlgebra

/-! ### Closed-disk evaluation, Gelfand characters, and Causal Analytic Wiener $1/f$ theorems -/

section DiskEvaluation

/-- Closed-disk power series evaluation `∑' n : ℕ, a.coeff n * w ^ n` of `a : CausalLpOneAlgebra`
at `w : ℂ`. -/
def evalDisk (a : CausalLpOneAlgebra) (w : ℂ) : ℂ := ∑' n : ℕ, a.coeff n * w ^ n

/-- Definitional equation `a.evalDisk w = ∑' n : ℕ, a.coeff n * w ^ n`. -/
theorem evalDisk_def (a : CausalLpOneAlgebra) (w : ℂ) :
    a.evalDisk w = ∑' n : ℕ, a.coeff n * w ^ n := (rfl)

/-- Absolute summability of the power series terms `n ↦ a.coeff n * w ^ n` on `‖w‖ ≤ 1`. -/
theorem summable_norm_coeff_mul_pow (a : CausalLpOneAlgebra) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable fun n : ℕ ↦ ‖a.coeff n * w ^ n‖ :=
  (summable_norm_coeff a).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw)

/-- Summability of `n ↦ a.coeff n * w ^ n` in `ℂ` whenever `‖w‖ ≤ 1`. -/
theorem summable_coeff_mul_pow (a : CausalLpOneAlgebra) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable fun n : ℕ ↦ a.coeff n * w ^ n := (summable_norm_coeff_mul_pow a hw).of_norm

/-- Unconditional `HasSum` convergence of `n ↦ a.coeff n * w ^ n` to `a.evalDisk w` for `‖w‖ ≤ 1`.
-/
theorem hasSum_evalDisk (a : CausalLpOneAlgebra) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ a.coeff n * w ^ n) (a.evalDisk w) := (summable_coeff_mul_pow a hw).hasSum

/-- Contractivity of closed-disk evaluation: `‖a.evalDisk w‖ ≤ ‖a‖` for `‖w‖ ≤ 1`. -/
theorem norm_evalDisk_le (a : CausalLpOneAlgebra) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖a.evalDisk w‖ ≤ ‖a‖ := by
  calc ‖a.evalDisk w‖
      ≤ ∑' n : ℕ, ‖a.coeff n * w ^ n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_coeff_mul_pow a hw)
    _ ≤ ∑' n : ℕ, ‖a.coeff n‖ :=
        (summable_norm_coeff_mul_pow a hw).tsum_le_tsum
          (fun n ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw))
          (summable_norm_coeff a)
    _ = ‖a‖ := tsum_norm_coeff a

/-- Every `a : CausalLpOneAlgebra` defines a continuous function `a.evalDisk` on the closed unit
disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_evalDisk (a : CausalLpOneAlgebra) :
    ContinuousOn a.evalDisk (closedBall (0 : ℂ) 1) := by
  refine continuousOn_tsum
    (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
    (summable_norm_coeff a) fun n w hw ↦ ?_
  rw [mem_closedBall_zero_iff] at hw; rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw)

/-- Closed-disk evaluation of `0` is `0`. -/
@[simp] theorem evalDisk_zero (w : ℂ) : (0 : CausalLpOneAlgebra).evalDisk w = 0 := by
  simp [evalDisk_def]

/-- Closed-disk evaluation of a point mass `single n c` is `c * w ^ n`. -/
@[simp] theorem evalDisk_single (n : ℕ) (c w : ℂ) : (single n c).evalDisk w = c * w ^ n := by
  rw [evalDisk_def, tsum_eq_single n (fun k hk ↦ by rw [coeff_single_of_ne c hk, zero_mul])]; simp

/-- Closed-disk evaluation of `1` is `1`. -/
@[simp] theorem evalDisk_one (w : ℂ) : (1 : CausalLpOneAlgebra).evalDisk w = 1 := by
  rw [one_def, evalDisk_single, pow_zero, mul_one]

/-- Closed-disk evaluation of `algebraMap ℂ CausalLpOneAlgebra c` is `c`. -/
theorem evalDisk_algebraMap (c w : ℂ) :
    (algebraMap ℂ CausalLpOneAlgebra c).evalDisk w = c := by
  rw [algebraMap_eq_single, evalDisk_single, pow_zero, mul_one]

/-- Evaluating `a.evalDisk` at `0` recovers `a.coeff 0`. -/
@[simp] theorem evalDisk_apply_zero (a : CausalLpOneAlgebra) : a.evalDisk 0 = a.coeff 0 := by
  rw [evalDisk_def, tsum_eq_single 0 (fun k hk ↦ by rw [zero_pow hk, mul_zero])]; simp

/-- Evaluating `a.evalDisk` at `w = 1` gives the sum of all coefficients `∑' n : ℕ, a.coeff n`. -/
theorem evalDisk_apply_one (a : CausalLpOneAlgebra) : a.evalDisk 1 = ∑' n : ℕ, a.coeff n := by
  simp [evalDisk_def]

/-- Closed-disk evaluation is additive on `CausalLpOneAlgebra` for `‖w‖ ≤ 1`. -/
theorem evalDisk_add (a b : CausalLpOneAlgebra) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (a + b).evalDisk w = a.evalDisk w + b.evalDisk w := by
  simp only [evalDisk_def, coeff_add, add_mul]
  exact (summable_coeff_mul_pow a hw).tsum_add (summable_coeff_mul_pow b hw)

/-- Closed-disk evaluation commutes with negation. -/
@[simp] theorem evalDisk_neg (a : CausalLpOneAlgebra) (w : ℂ) :
    (-a).evalDisk w = -a.evalDisk w := by
  simp [evalDisk_def, neg_mul, tsum_neg]

/-- Closed-disk evaluation preserves subtraction on `CausalLpOneAlgebra` for `‖w‖ ≤ 1`. -/
theorem evalDisk_sub (a b : CausalLpOneAlgebra) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (a - b).evalDisk w = a.evalDisk w - b.evalDisk w := by
  rw [sub_eq_add_neg, evalDisk_add _ _ hw, evalDisk_neg, ← sub_eq_add_neg]

/-- Closed-disk evaluation is homogeneous under complex scalar multiplication. -/
@[simp] theorem evalDisk_smul (c : ℂ) (a : CausalLpOneAlgebra) (w : ℂ) :
    (c • a).evalDisk w = c * a.evalDisk w := by
  simp only [evalDisk_def, coeff_smul, mul_assoc, tsum_mul_left]

/-- Cauchy product identity on the closed unit disk: for `‖w‖ ≤ 1`,
`(a * b).evalDisk w = a.evalDisk w * b.evalDisk w`. -/
theorem evalDisk_mul (a b : CausalLpOneAlgebra) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (a * b).evalDisk w = a.evalDisk w * b.evalDisk w := by
  have hprod :
      HasSum (fun p : ℕ × ℕ ↦ (a.coeff p.1 * w ^ p.1) * (b.coeff p.2 * w ^ p.2))
        (a.evalDisk w * b.evalDisk w) :=
    (hasSum_evalDisk a hw).mul (hasSum_evalDisk b hw)
      (summable_mul_of_summable_norm
        (summable_norm_coeff_mul_pow a hw) (summable_norm_coeff_mul_pow b hw))
  have hsigma :
      HasSum (fun x : Σ n : ℕ, Finset.antidiagonal n ↦
          (a.coeff x.2.val.1 * b.coeff x.2.val.2) * w ^ x.1)
        (a.evalDisk w * b.evalDisk w) := by
    refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hprod).congr_fun ?_
    rintro ⟨n, ⟨i, j⟩, hij⟩
    have hpow : w ^ i * w ^ j = w ^ n := by rw [← pow_add, Finset.mem_antidiagonal.mp hij]
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [← hpow]; ring
  have hfiber : HasSum (fun n : ℕ ↦ (a * b).coeff n * w ^ n) (a.evalDisk w * b.evalDisk w) := by
    refine hsigma.sigma fun n ↦ ?_
    have hsum :
        (∑ y : Finset.antidiagonal n, (a.coeff y.val.1 * b.coeff y.val.2) * w ^ n) =
          (a * b).coeff n * w ^ n := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ (a.coeff p.1 * b.coeff p.2) * w ^ n),
        ← Finset.sum_mul, coeff_mul_apply, addRingConvolution_eq_sum_antidiagonal]
    simpa only [hsum] using
      hasSum_fintype (fun y : Finset.antidiagonal n ↦ (a.coeff y.val.1 * b.coeff y.val.2) * w ^ n)
  rw [evalDisk_def]; exact hfiber.tsum_eq

/-- Closed-disk evaluation bundled as a unital complex algebra homomorphism
`CausalLpOneAlgebra →ₐ[ℂ] ℂ` for any `w : ℂ` with `‖w‖ ≤ 1`. -/
def evalDiskAlgHom {w : ℂ} (hw : ‖w‖ ≤ 1) : CausalLpOneAlgebra →ₐ[ℂ] ℂ where
  toFun a := a.evalDisk w
  map_one' := evalDisk_one w
  map_mul' a b := evalDisk_mul a b hw
  map_zero' := evalDisk_zero w
  map_add' a b := evalDisk_add a b hw
  commutes' c := evalDisk_algebraMap c w

/-- Application of `evalDiskAlgHom hw` agrees with `evalDisk`. -/
@[simp, grind =] theorem evalDiskAlgHom_apply {w : ℂ} (hw : ‖w‖ ≤ 1) (a : CausalLpOneAlgebra) :
    evalDiskAlgHom hw a = a.evalDisk w := (rfl)

/-- Every unital complex algebra homomorphism `CausalLpOneAlgebra →ₐ[ℂ] ℂ` is contractive. -/
theorem norm_algHom_le (φ : CausalLpOneAlgebra →ₐ[ℂ] ℂ) (a : CausalLpOneAlgebra) :
    ‖φ a‖ ≤ ‖a‖ := by
  simpa [mem_closedBall] using
    spectrum.subset_closedBall_norm a (AlgHom.apply_mem_spectrum φ a)

/-- Every unital complex algebra homomorphism `φ : CausalLpOneAlgebra →ₐ[ℂ] ℂ` maps the shift
generator `single 1 1` into `‖φ (single 1 1)‖ ≤ 1`. -/
theorem norm_algHom_single_one_le (φ : CausalLpOneAlgebra →ₐ[ℂ] ℂ) : ‖φ (single 1 1)‖ ≤ 1 := by
  simpa using norm_algHom_le φ (single 1 1)

/-- Classification of unital complex algebra homomorphisms on `CausalLpOneAlgebra`: every
`φ : CausalLpOneAlgebra →ₐ[ℂ] ℂ` is closed-disk evaluation at `w = φ (single 1 1)`. -/
theorem algHom_apply_eq_evalDisk (φ : CausalLpOneAlgebra →ₐ[ℂ] ℂ) (a : CausalLpOneAlgebra) :
    φ a = a.evalDisk (φ (single 1 1)) := by
  let φCLM : CausalLpOneAlgebra →L[ℂ] ℂ :=
    φ.toLinearMap.mkContinuous 1 fun b ↦ by simpa using norm_algHom_le φ b
  have hsingle (n : ℕ) (c : ℂ) : φCLM (single n c) = c * φ (single 1 1) ^ n := by
    change φ (single n c) = c * φ (single 1 1) ^ n
    rw [single_eq_smul_single_one_pow, AlgHom.map_smul_of_tower, smul_eq_mul, map_pow]
  have hsum := (hasSum_single a).mapL φCLM
  simp only [hsingle] at hsum; exact hsum.tsum_eq.symm

/-- Bijection between unital complex algebra homomorphisms `CausalLpOneAlgebra →ₐ[ℂ] ℂ` and the
closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
def algHomEquivClosedBall : (CausalLpOneAlgebra →ₐ[ℂ] ℂ) ≃ closedBall (0 : ℂ) 1 where
  toFun φ := ⟨φ (single 1 1), mem_closedBall_zero_iff.mpr (norm_algHom_single_one_le φ)⟩
  invFun w := evalDiskAlgHom (mem_closedBall_zero_iff.mp w.property)
  left_inv φ := AlgHom.ext fun a ↦ by
    change a.evalDisk (φ (single 1 1)) = φ a; exact (algHom_apply_eq_evalDisk φ a).symm
  right_inv w := Subtype.ext <| by change (single 1 1).evalDisk w.val = w.val; simp

/-- The closed-unit-disk point associated to `φ` is `φ (single 1 1)`. -/
@[simp] theorem coe_algHomEquivClosedBall_apply (φ : CausalLpOneAlgebra →ₐ[ℂ] ℂ) :
    (algHomEquivClosedBall φ : ℂ) = φ (single 1 1) := (rfl)

/-- The inverse of `algHomEquivClosedBall` evaluates `a` at `w.1`. -/
@[simp] theorem algHomEquivClosedBall_symm_apply (w : closedBall (0 : ℂ) 1)
    (a : CausalLpOneAlgebra) : algHomEquivClosedBall.symm w a = a.evalDisk w.val := by rfl

/-- For every Gelfand character `φ : WeakDual.characterSpace ℂ CausalLpOneAlgebra`, the image
`w = φ (single 1 1)` of the unit shift satisfies `‖φ (single 1 1)‖ ≤ 1`. -/
theorem norm_characterSpace_single_one_le
    (φ : WeakDual.characterSpace ℂ CausalLpOneAlgebra) : ‖φ (single 1 1)‖ ≤ 1 :=
  norm_algHom_single_one_le (WeakDual.CharacterSpace.equivAlgHom φ)

/-- Every Gelfand character `φ : WeakDual.characterSpace ℂ CausalLpOneAlgebra` sends `single 1 1`
into `Metric.closedBall (0 : ℂ) 1`. -/
theorem characterSpace_single_one_mem_closedBall
    (φ : WeakDual.characterSpace ℂ CausalLpOneAlgebra) :
    φ (single 1 1) ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.mpr (norm_characterSpace_single_one_le φ)

/-- Gelfand character classification on `CausalLpOneAlgebra`: every character
`φ : WeakDual.characterSpace ℂ CausalLpOneAlgebra` agrees with `evalDisk` at `w = φ (single 1 1)`.
-/
theorem characterSpace_apply_eq_evalDisk
    (φ : WeakDual.characterSpace ℂ CausalLpOneAlgebra) (a : CausalLpOneAlgebra) :
    φ a = a.evalDisk (φ (single 1 1)) :=
  algHom_apply_eq_evalDisk (WeakDual.CharacterSpace.equivAlgHom φ) a

/-- **Causal Analytic Wiener $1/f$ Theorem**: an element `a : CausalLpOneAlgebra` is invertible in
`CausalLpOneAlgebra` if and only if its power series `a.evalDisk w` vanishes nowhere on the closed
unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem isUnit_iff_forall_evalDisk_ne_zero (a : CausalLpOneAlgebra) :
    IsUnit a ↔ ∀ w ∈ closedBall (0 : ℂ) 1, a.evalDisk w ≠ 0 := by
  refine ⟨fun ha w hw ↦ ?_, fun h ↦ ?_⟩
  · exact isUnit_iff_ne_zero.mp (ha.map (evalDiskAlgHom (mem_closedBall_zero_iff.mp hw)))
  · by_contra hnu
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
    rw [characterSpace_apply_eq_evalDisk φ a] at hφ
    exact h (φ (single 1 1)) (characterSpace_single_one_mem_closedBall φ) hφ

/-- Norm-inequality formulation of the Causal Analytic Wiener $1/f$ theorem: `IsUnit a` holds if
and only if `a.evalDisk w ≠ 0` for all `w : ℂ` with `‖w‖ ≤ 1`. -/
theorem isUnit_iff_forall_norm_le_one_evalDisk_ne_zero (a : CausalLpOneAlgebra) :
    IsUnit a ↔ ∀ w : ℂ, ‖w‖ ≤ 1 → a.evalDisk w ≠ 0 := by
  simp_rw [isUnit_iff_forall_evalDisk_ne_zero, mem_closedBall_zero_iff]

/-- The complex spectrum of `a : CausalLpOneAlgebra` is the image of `Metric.closedBall (0 : ℂ) 1`
under `a.evalDisk`. -/
theorem spectrum_eq_image_evalDisk (a : CausalLpOneAlgebra) :
    spectrum ℂ a = a.evalDisk '' closedBall (0 : ℂ) 1 := by
  ext z; simp only [spectrum.mem_iff, isUnit_iff_forall_evalDisk_ne_zero, Set.mem_image]
  constructor
  · intro hz; push Not at hz; obtain ⟨w, hw, hwz⟩ := hz
    rw [evalDisk_sub _ _ (mem_closedBall_zero_iff.mp hw), evalDisk_algebraMap, sub_eq_zero] at hwz
    exact ⟨w, hw, hwz.symm⟩
  · rintro ⟨w, hw, rfl⟩ h
    exact h w hw
      (by rw [evalDisk_sub _ _ (mem_closedBall_zero_iff.mp hw), evalDisk_algebraMap, sub_self])

/-- **Matrix Causal Analytic Wiener $1/F$ Theorem**: a square matrix `M` over `CausalLpOneAlgebra`
is invertible in `Matrix ι ι CausalLpOneAlgebra` if and only if the scalar determinant of its
entrywise closed-disk evaluation `(M.map fun a ↦ a.evalDisk w).det` vanishes nowhere on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem isUnit_matrix_iff_forall_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι CausalLpOneAlgebra) :
    IsUnit M ↔ ∀ w ∈ closedBall (0 : ℂ) 1, (M.map fun a ↦ a.evalDisk w).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_forall_evalDisk_ne_zero]
  refine forall₂_congr fun w hw ↦ ?_
  have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  have hmap : ⇑(evalDiskAlgHom hw') = fun a : CausalLpOneAlgebra ↦ a.evalDisk w :=
    funext (evalDiskAlgHom_apply hw')
  have hdet : M.det.evalDisk w = (M.map fun a ↦ a.evalDisk w).det := by
    simpa only [evalDiskAlgHom_apply, AlgHom.mapMatrix_apply, hmap] using
      (evalDiskAlgHom hw').map_det M
  rw [hdet]

end DiskEvaluation
end CausalLpOneAlgebra

/-- Bare-sequence formulation of the Causal Analytic Wiener $1/f$ theorem: an absolutely summable
causal sequence `c : ℕ → ℂ` admits an absolutely summable causal convolution inverse `d : ℕ → ℂ`
(`c ⋆ᵣ₊ d = Pi.single 0 1`) if and only if `∑' n : ℕ, c n * w ^ n ≠ 0` for every `w : ℂ` with
`‖w‖ ≤ 1`. -/
theorem exists_summable_nat_addRingConvolution_inv_iff {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ ↦ ‖c n‖) :
    (∃ d : ℕ → ℂ, (Summable fun n ↦ ‖d n‖) ∧ (c ⋆ᵣ₊ d) = Pi.single 0 1) ↔
      ∀ w : ℂ, ‖w‖ ≤ 1 → ∑' n : ℕ, c n * w ^ n ≠ 0 := by
  let a : CausalLpOneAlgebra := CausalLpOneAlgebra.ofCoeff c hc
  have heval (w : ℂ) : a.evalDisk w = ∑' n : ℕ, c n * w ^ n := rfl
  simp_rw [← heval, ← CausalLpOneAlgebra.isUnit_iff_forall_norm_le_one_evalDisk_ne_zero,
    isUnit_iff_exists_inv]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd, hcd⟩
    refine ⟨CausalLpOneAlgebra.ofCoeff d hd, CausalLpOneAlgebra.ext_coeff fun n ↦ ?_⟩
    change (c ⋆ᵣ₊ d) n = (Pi.single 0 1 : ℕ → ℂ) n; exact congrFun hcd n
  · rintro ⟨b, hab⟩
    exact ⟨b.coeff, b.summable_norm_coeff,
      funext fun n ↦ congrArg (fun x : CausalLpOneAlgebra ↦ x.coeff n) hab⟩

/-! ### Asymptotic convolution limit lemmas: $\ell^1 * c_0 \to 0$ and $\ell^1 * c \to (\sum a) L$ -/

section ConvolutionLimits

/-- Discrete $\ell^1 * c_0 \to 0$ lemma on `ℕ`: over any normed ring `R`, if `a : ℕ → R` is
absolutely summable (`Summable fun n ↦ ‖a n‖`) and `b : ℕ → R` tends to `0` at infinity, then
their causal convolution `a ⋆ᵣ₊ b` tends to `0` at infinity. -/
theorem tendsto_nat_addRingConvolution_zero_of_summable_norm_of_tendsto_zero
    {R : Type*} [NormedRing R] {a b : ℕ → R}
    (ha : Summable fun n : ℕ ↦ ‖a n‖) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (a ⋆ᵣ₊ b) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hb ⊢; simp only [dist_zero_right] at hb ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hb 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range N₀, ‖b k‖
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hb_le (k : ℕ) : ‖b k‖ ≤ M := by
    by_cases hk : k < N₀
    · have hmem : ‖b k‖ ≤ ∑ j ∈ Finset.range N₀, ‖b j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
      linarith
    · have hk' : ‖b k‖ < 1 := hN₀ k (Nat.le_of_not_lt hk)
      have : 0 ≤ ∑ j ∈ Finset.range N₀, ‖b j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  have htail : Tendsto (fun K : ℕ ↦ ∑' i : ℕ, ‖a (i + K)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add fun n : ℕ ↦ ‖a n‖
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2 / M) (div_pos (half_pos hε) hM_pos)
  have hK_tail : (∑' i : ℕ, ‖a (i + K)‖) < ε / 2 / M := by
    have hnn : 0 ≤ ∑' i : ℕ, ‖a (i + K)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    simpa [dist_zero_right, Real.norm_of_nonneg hnn] using hK K le_rfl
  let A : ℝ := 1 + ∑ s ∈ Finset.range K, ‖a s‖
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨N₁, hN₁⟩ := hb (ε / 2 / A) (div_pos (half_pos hε) hA_pos)
  refine ⟨K + N₁, fun n hn ↦ ?_⟩
  rw [nat_addRingConvolution_apply_swap, show n + 1 = K + (n + 1 - K) by omega,
    Finset.sum_range_add]
  have hhead : ‖∑ s ∈ Finset.range K, a s * b (n - s)‖ < ε / 2 := by
    calc ‖∑ s ∈ Finset.range K, a s * b (n - s)‖
        ≤ ∑ s ∈ Finset.range K, ‖a s‖ * (ε / 2 / A) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun s hs ↦
            (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_left
              (hN₁ (n - s) (by have := Finset.mem_range.mp hs; omega)).le (norm_nonneg _)
      _ = (∑ s ∈ Finset.range K, ‖a s‖) * (ε / 2 / A) := (Finset.sum_mul ..).symm
      _ < A * (ε / 2 / A) := mul_lt_mul_of_pos_right (by simp [A]) (div_pos (half_pos hε) hA_pos)
      _ = ε / 2 := mul_div_cancel₀ _ hA_pos.ne'
  have hrem : ‖∑ i ∈ Finset.range (n + 1 - K), a (K + i) * b (n - (K + i))‖ < ε / 2 := by
    have hshift : Summable fun i : ℕ ↦ ‖a (i + K)‖ := (summable_nat_add_iff K).mpr ha
    calc ‖∑ i ∈ Finset.range (n + 1 - K), a (K + i) * b (n - (K + i))‖
        ≤ ∑ i ∈ Finset.range (n + 1 - K), ‖a (i + K)‖ * M :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
            rw [add_comm K i]
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb_le _) (norm_nonneg _))
      _ = (∑ i ∈ Finset.range (n + 1 - K), ‖a (i + K)‖) * M := (Finset.sum_mul ..).symm
      _ ≤ (∑' i : ℕ, ‖a (i + K)‖) * M :=
          mul_le_mul_of_nonneg_right (hshift.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) hM_pos.le
      _ < (ε / 2 / M) * M := mul_lt_mul_of_pos_right hK_tail hM_pos
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
  exact (norm_add_le _ _).trans_lt ((add_lt_add hhead hrem).trans_eq (add_halves ε))

/-- Discrete $\ell^1 * c \to (\sum a) \cdot L$ lemma on `ℕ`: over any complete normed ring `R`
(including `ℝ` and `ℂ`), if `a : ℕ → R` is absolutely summable and `b : ℕ → R` converges to `L`,
then `a ⋆ᵣ₊ b` converges to `(∑' n, a n) * L`. -/
theorem tendsto_nat_addRingConvolution_of_summable_norm_of_tendsto
    {R : Type*} [NormedRing R] [CompleteSpace R] {a b : ℕ → R} {L : R}
    (ha : Summable fun n : ℕ ↦ ‖a n‖) (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto (a ⋆ᵣ₊ b) atTop (𝓝 ((∑' n : ℕ, a n) * L)) := by
  let c : ℕ → R := fun n ↦ b n - L
  have hc : Tendsto c atTop (𝓝 0) := by simpa [c, sub_self] using hb.sub_const L
  have hdecomp : a ⋆ᵣ₊ b = fun n : ℕ ↦ (a ⋆ᵣ₊ c) n + (∑ s ∈ Finset.range (n + 1), a s) * L := by
    ext n
    rw [nat_addRingConvolution_apply_swap, nat_addRingConvolution_apply_swap, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [c, mul_sub]
  have hsum : Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range (n + 1), a s) * L) atTop
      (𝓝 ((∑' n : ℕ, a n) * L)) :=
    (ha.of_norm.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)).mul_const L
  rw [hdecomp]
  simpa only [zero_add] using
    (tendsto_nat_addRingConvolution_zero_of_summable_norm_of_tendsto_zero ha hc).add hsum

end ConvolutionLimits

/-! ### Concrete non-vacuity and boundary sharpness witnesses -/

namespace CausalLpOneAlgebra
section Witnesses

private theorem summable_norm_half_pow : Summable fun n : ℕ ↦ ‖((1 / 2 : ℂ) ^ n)‖ := by
  have h : (fun n : ℕ ↦ ‖((1 / 2 : ℂ) ^ n)‖) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
    ext n; simp [norm_pow]
  rw [h]; exact summable_geometric_of_lt_one (by positivity) (by norm_num)

/-- The geometric causal sequence `n ↦ (1 / 2 : ℂ) ^ n` as an element of `CausalLpOneAlgebra`. -/
def halfGeom : CausalLpOneAlgebra :=
  ofCoeff (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) (by exact summable_norm_half_pow)

/-- Coefficient formula `halfGeom.coeff n = (1 / 2 : ℂ) ^ n`. -/
@[simp, grind =] theorem coeff_halfGeom (n : ℕ) : halfGeom.coeff n = (1 / 2 : ℂ) ^ n := (rfl)

/-- The $\ell^1$ norm of the geometric causal sequence `halfGeom` equals `2`. -/
theorem norm_halfGeom : ‖halfGeom‖ = 2 := by
  rw [← tsum_norm_coeff]
  have h : (fun n : ℕ ↦ ‖halfGeom.coeff n‖) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
    ext n; simp [norm_pow]
  rw [h, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

/-- Explicit right inverse identity `(single 0 1 - single 1 (1 / 2)) * halfGeom = 1` in
`CausalLpOneAlgebra`. -/
theorem one_sub_half_shift_mul_halfGeom :
    (single 0 1 - single 1 (1 / 2 : ℂ)) * halfGeom = 1 := by
  apply ext_coeff; intro n
  cases n with
  | zero =>
    rw [coeff_mul_eq_sum_range, Finset.sum_range_one, Nat.sub_self, coeff_sub, coeff_single_self,
      coeff_single_of_ne _ zero_ne_one, sub_zero, coeff_halfGeom, pow_zero, mul_one,
      coeff_one_apply, Pi.single_eq_same]
  | succ k =>
    rw [coeff_one_of_ne (Nat.succ_ne_zero k), coeff_mul_eq_sum_range_swap,
      Finset.sum_eq_add (0 : ℕ) (1 : ℕ)]
    · rw [coeff_sub, coeff_single_self, coeff_single_of_ne _ zero_ne_one, sub_zero, one_mul,
        coeff_sub, coeff_single_of_ne _ one_ne_zero, coeff_single_self, zero_sub, neg_mul,
        Nat.sub_zero, Nat.add_sub_cancel, coeff_halfGeom, coeff_halfGeom, pow_succ, mul_comm,
        add_neg_cancel]
    · decide
    · intro s _ hs
      rw [coeff_sub, coeff_single_of_ne 1 hs.1, coeff_single_of_ne (1 / 2 : ℂ) hs.2, sub_zero,
        zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ (k + 1))) h0
    · intro h1; exact absurd (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ k))) h1

/-- Explicit left inverse identity `halfGeom * (single 0 1 - single 1 (1 / 2)) = 1` in
`CausalLpOneAlgebra`. -/
theorem halfGeom_mul_one_sub_half_shift :
    halfGeom * (single 0 1 - single 1 (1 / 2 : ℂ)) = 1 := by
  rw [mul_comm, one_sub_half_shift_mul_halfGeom]

/-- On `Metric.closedBall (0 : ℂ) 1`, `(single 0 1 - single 1 (1 / 2)).evalDisk w = 1 - w / 2`
is strictly nonzero. -/
theorem evalDisk_one_sub_half_shift_ne_zero {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    (single 0 1 - single 1 (1 / 2 : ℂ)).evalDisk w ≠ 0 := by
  have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  rw [evalDisk_sub _ _ hw', evalDisk_single, evalDisk_single]; intro h0
  have hw2 : w = 2 := by linear_combination -2 * h0
  rw [hw2] at hw'; norm_num at hw'

/-- Positive witness: `single 0 1 - single 1 (1 / 2 : ℂ)` is a unit in `CausalLpOneAlgebra`. -/
theorem isUnit_one_sub_half_shift : IsUnit (single 0 1 - single 1 (1 / 2 : ℂ)) :=
  ⟨⟨single 0 1 - single 1 (1 / 2 : ℂ), halfGeom,
    one_sub_half_shift_mul_halfGeom, halfGeom_mul_one_sub_half_shift⟩, rfl⟩

/-- Power series evaluation of `single 0 1 - single 1 1` is `1 - w` for every `w : ℂ`. -/
theorem evalDisk_one_sub_shift (w : ℂ) : (single 0 1 - single 1 1).evalDisk w = 1 - w := by
  rw [evalDisk_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair zero_ne_one, coeff_sub, coeff_single_self,
      coeff_single_of_ne _ zero_ne_one, sub_zero, pow_zero, mul_one, coeff_sub,
      coeff_single_of_ne _ one_ne_zero, coeff_single_self, zero_sub, pow_one, neg_one_mul,
      ← sub_eq_add_neg]
  · intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [coeff_sub, coeff_single_of_ne 1 hn.1, coeff_single_of_ne 1 hn.2, sub_zero, zero_mul]

/-- Boundary sharpness witness (interior nonvanishing): `single 0 1 - single 1 1` has `evalDisk w ≠
0` at every point `w` of the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem evalDisk_one_sub_shift_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (single 0 1 - single 1 1).evalDisk w ≠ 0 := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [evalDisk_one_sub_shift w, sub_ne_zero]; rintro rfl; simp at hw_lt

/-- Boundary sharpness witness (boundary zero): `(single 0 1 - single 1 1).evalDisk 1 = 0`. -/
@[simp] theorem evalDisk_one_sub_shift_one : (single 0 1 - single 1 1).evalDisk 1 = 0 := by
  rw [evalDisk_one_sub_shift, sub_self]

/-- Boundary sharpness witness (non-invertibility): although `single 0 1 - single 1 1` vanishes
nowhere on the open unit disk `Metric.ball (0 : ℂ) 1`, its boundary zero at `w = 1` prevents it
from being a unit in `CausalLpOneAlgebra`. -/
theorem not_isUnit_one_sub_shift : ¬ IsUnit (single 0 1 - single 1 1) := by
  rw [isUnit_iff_forall_evalDisk_ne_zero]; push Not
  exact ⟨1, mem_closedBall_zero_iff.mpr (by norm_num), evalDisk_one_sub_shift_one⟩
end Witnesses
end CausalLpOneAlgebra
end PaperLib.DiscreteConvolution
