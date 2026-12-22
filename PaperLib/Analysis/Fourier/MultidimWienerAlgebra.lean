module

public import PaperLib.Analysis.Fourier.WienerAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Multidimensional Wiener Algebra, Wiener $1/f$ Theorem, and Discrete Young Inequality

Extends `DiscreteConvolution.AddLpOneAlgebra` to $\mathbb{Z}^d$ (`Fin d → ℤ`): multidimensional
torus Fourier synthesis, Gelfand character classification, the multidimensional Wiener $1/f$
theorem, Young's $\ell^1 * \ell^2 \to \ell^2$ discrete convolution inequality, and explicit
separating witnesses on `Fin 2 → ℤ`.

## Main declarations

* `DiscreteConvolution.intVec`, `DiscreteConvolution.torusFourierEval`,
  `DiscreteConvolution.torusFourierEvalStarAlgHom`: lattice embedding and multidimensional torus
  Fourier evaluation star-algebra homomorphism.
* `DiscreteConvolution.exists_torusFourierEval_eq_algHom`,
  `DiscreteConvolution.algHom_fin_map_star`:
  classification of all Banach-algebra characters of $\ell^1(\mathbb{Z}^d)$.
* `DiscreteConvolution.isUnit_addLpOneAlgebra_fin_iff`,
  `DiscreteConvolution.spectrum_addLpOneAlgebra_fin_eq_range`: multidimensional Wiener $1/f$ theorem
  and spectrum characterization, with witnesses `isUnit_two_add_single_finTwo` and
  `not_isUnit_one_sub_single_finTwo`.
* `DiscreteConvolution.ell1ConvEll2`, `DiscreteConvolution.norm_ell1ConvEll2_le`,
  `DiscreteConvolution.ell1_conv_ell2_le`: discrete Young $\ell^1 * \ell^2 \to \ell^2$ convolution
  operator and norm bound.
-/

public section
noncomputable section
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace DiscreteConvolution

/-! ### Integer lattice embedding into `EuclideanSpace ℝ (Fin d)` -/

section IntVec
variable {d : ℕ}

/-- Embed an integer lattice vector `k : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ))

/-- Definitional equation for `intVec`. -/
theorem intVec_def (k : Fin d → ℤ) :
    intVec k = WithLp.toLp 2 (fun j : Fin d ↦ (k j : ℝ)) := by rfl

/-- Coordinate evaluation `(intVec k) j = (k j : ℝ)`. -/
@[simp, grind =] theorem intVec_apply (k : Fin d → ℤ) (j : Fin d) : intVec k j = (k j : ℝ) := by
  rfl

/-- `intVec` maps `0` to `0`. -/
@[simp] theorem intVec_zero : intVec (0 : Fin d → ℤ) = 0 := by ext j; simp

/-- `intVec` preserves addition. -/
@[simp] theorem intVec_add (k l : Fin d → ℤ) : intVec (k + l) = intVec k + intVec l := by
  ext j; simp

/-- `intVec` preserves negation. -/
@[simp] theorem intVec_neg (k : Fin d → ℤ) : intVec (-k) = -intVec k := by ext j; simp

/-- `intVec` preserves subtraction. -/
@[simp] theorem intVec_sub (k l : Fin d → ℤ) : intVec (k - l) = intVec k - intVec l := by
  ext j; simp

/-- `intVec` preserves integer scalar multiplication. -/
theorem intVec_zsmul (n : ℤ) (k : Fin d → ℤ) : intVec (n • k) = (n : ℝ) • intVec k := by
  ext j; simp

/-- `intVec` preserves natural-number scalar multiplication. -/
theorem intVec_nsmul (n : ℕ) (k : Fin d → ℤ) : intVec (n • k) = (n : ℝ) • intVec k := by
  ext j; simp

/-- The lattice embedding `intVec : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)` is injective. -/
theorem intVec_injective : Function.Injective (intVec (d := d)) := fun _ _ h ↦ by
  ext j; simpa only [intVec_apply, Int.cast_inj] using
    congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) h

/-- Explicit coordinate expansion of the Euclidean inner product `⟪intVec k, ξ⟫_ℝ`. -/
theorem inner_intVec (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪intVec k, ξ⟫_ℝ = ∑ j : Fin d, (k j : ℝ) * ξ j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [intVec_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Inner product of a coordinate basis vector `intVec (Pi.single j m)` with `ξ`. -/
@[simp] theorem inner_intVec_single (j : Fin d) (m : ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪intVec (Pi.single j m), ξ⟫_ℝ = (m : ℝ) * ξ j := by
  rw [inner_intVec, Finset.sum_eq_single j (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
    (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp

/-- The character `ξ ↦ exp (i ⟪intVec k, ξ⟫)` factorizes as a product of coordinate powers. -/
theorem exp_I_inner_intVec_eq_prod (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) =
      ∏ j : Fin d, Complex.exp (Complex.I * (ξ j : ℂ)) ^ (k j) := by
  rw [inner_intVec, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_intCast_mul, Complex.ofReal_mul, Complex.ofReal_intCast]; congr 1; ring

/-- The character `k ↦ exp (i ⟪intVec k, ξ⟫)` is multiplicative in `k`. -/
theorem exp_I_inner_intVec_add (k l : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Complex.exp (Complex.I * (⟪intVec (k + l), ξ⟫_ℝ : ℂ)) =
      Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) *
        Complex.exp (Complex.I * (⟪intVec l, ξ⟫_ℝ : ℂ)) := by
  rw [intVec_add, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Every character `ξ ↦ exp (i ⟪intVec k, ξ⟫)` has complex modulus `1`. -/
theorem norm_exp_I_inner_intVec (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

end IntVec

/-! ### Multidimensional torus Fourier synthesis on `AddLpOneAlgebra (Fin d → ℤ)` -/

section TorusFourier
variable {d : ℕ}

/-- Multidimensional torus Fourier synthesis of `a : AddLpOneAlgebra (Fin d → ℤ)` at frequency
`ξ : EuclideanSpace ℝ (Fin d)`:
`torusFourierEval a ξ = ∑' k : Fin d → ℤ, a.ofConv k * exp (i ⟪intVec k, ξ⟫)`. -/
def torusFourierEval (a : AddLpOneAlgebra (Fin d → ℤ)) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : Fin d → ℤ, a.ofConv k * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ))

/-- Definitional equation for `torusFourierEval`. -/
theorem torusFourierEval_def (a : AddLpOneAlgebra (Fin d → ℤ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval a ξ =
      ∑' k : Fin d → ℤ, a.ofConv k * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) := by rfl

/-- The terms of `torusFourierEval a ξ` are absolutely summable. -/
theorem summable_torusFourierEval_term (a : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : Fin d → ℤ ↦ a.ofConv k * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) :=
  Summable.of_norm <| by
    simpa only [norm_mul, norm_exp_I_inner_intVec, mul_one] using a.summable_norm_ofConv

/-- Uniform sup-norm contractivity: `‖torusFourierEval a ξ‖ ≤ ‖a‖`. -/
theorem norm_torusFourierEval_le (a : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖torusFourierEval a ξ‖ ≤ ‖a‖ := by
  rw [torusFourierEval_def, ← a.tsum_norm_ofConv]
  exact (norm_tsum_le_tsum_norm (summable_torusFourierEval_term a ξ).norm).trans_eq <|
    tsum_congr fun _ ↦ by rw [norm_mul, norm_exp_I_inner_intVec, mul_one]

/-- `torusFourierEval a` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_torusFourierEval (a : AddLpOneAlgebra (Fin d → ℤ)) :
    Continuous (torusFourierEval a) :=
  continuous_tsum (fun _ ↦ by fun_prop) a.summable_norm_ofConv
    (fun _ _ ↦ by rw [norm_mul, norm_exp_I_inner_intVec, mul_one])

/-- `torusFourierEval a` is $2\pi\mathbb{Z}^d$-periodic. -/
theorem torusFourierEval_periodic (a : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    torusFourierEval a (ξ + (2 * Real.pi) • intVec m) = torusFourierEval a ξ := by
  refine tsum_congr fun k ↦ ?_; congr 1
  rw [inner_add_right, real_inner_smul_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hint : ⟪intVec k, intVec m⟫_ℝ = ((∑ j : Fin d, k j * m j : ℤ) : ℝ) := by
    rw [inner_intVec]; push_cast; rfl
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi * ⟪intVec k, intVec m⟫_ℝ : ℝ) : ℂ)) = 1 := by
    rw [hint, show Complex.I * ((2 * Real.pi * ((∑ j : Fin d, k j * m j : ℤ) : ℝ) : ℝ) : ℂ) =
      ((∑ j : Fin d, k j * m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, mul_one]

/-- Evaluation of `torusFourierEval` at `0`. -/
@[simp] theorem torusFourierEval_zero (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (0 : AddLpOneAlgebra (Fin d → ℤ)) ξ = 0 := by simp [torusFourierEval_def]

/-- Evaluation of `torusFourierEval` at a point mass `single k c`. -/
@[simp] theorem torusFourierEval_single (k : Fin d → ℤ) (c : ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (AddLpOneAlgebra.single k c) ξ =
      c * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) := by
  rw [torusFourierEval_def, tsum_eq_single k
    (fun l hl ↦ by rw [AddLpOneAlgebra.ofConv_single_of_ne c hl, zero_mul]),
    AddLpOneAlgebra.ofConv_single_self]

/-- Evaluation of `torusFourierEval` at `1`. -/
@[simp] theorem torusFourierEval_one (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (1 : AddLpOneAlgebra (Fin d → ℤ)) ξ = 1 := by
  rw [AddLpOneAlgebra.one_def, torusFourierEval_single]; simp

/-- `torusFourierEval` preserves addition. -/
@[simp] theorem torusFourierEval_add (a b : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (a + b) ξ = torusFourierEval a ξ + torusFourierEval b ξ := by
  simp only [torusFourierEval_def, AddLpOneAlgebra.ofConv_add_apply, add_mul]
  exact (summable_torusFourierEval_term a ξ).tsum_add (summable_torusFourierEval_term b ξ)

/-- `torusFourierEval` preserves complex scalar multiplication. -/
@[simp] theorem torusFourierEval_smul (c : ℂ) (a : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (c • a) ξ = c * torusFourierEval a ξ := by
  simp only [torusFourierEval_def, AddLpOneAlgebra.ofConv_smul_apply, mul_assoc]
  exact (summable_torusFourierEval_term a ξ).tsum_mul_left c

/-- `torusFourierEval` turns discrete convolution into pointwise multiplication. -/
@[simp] theorem torusFourierEval_mul (a b : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (a * b) ξ = torusFourierEval a ξ * torusFourierEval b ξ := by
  rw [torusFourierEval_def, torusFourierEval_def, torusFourierEval_def]
  have ha : Summable fun m : Fin d → ℤ ↦
      ‖a.ofConv m * Complex.exp (Complex.I * (⟪intVec m, ξ⟫_ℝ : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_I_inner_intVec, mul_one] using a.summable_norm_ofConv
  have hb : Summable fun l : Fin d → ℤ ↦
      ‖b.ofConv l * Complex.exp (Complex.I * (⟪intVec l, ξ⟫_ℝ : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_I_inner_intVec, mul_one] using b.summable_norm_ofConv
  refine Eq.trans (tsum_congr fun k ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
  rw [AddLpOneAlgebra.ofConv_mul_apply]
  refine ((a.summable_ofConv_mul_sub b k).tsum_mul_right _).symm.trans (tsum_congr fun m ↦ ?_)
  have hexp : Complex.exp (Complex.I * (⟪intVec m, ξ⟫_ℝ : ℂ)) *
      Complex.exp (Complex.I * (⟪intVec (k - m), ξ⟫_ℝ : ℂ)) =
      Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) := by
    rw [← exp_I_inner_intVec_add, add_sub_cancel]
  rw [← hexp]; ring

/-- `torusFourierEval` intertwines the group involution with complex conjugation. -/
@[simp] theorem torusFourierEval_star (a : AddLpOneAlgebra (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    torusFourierEval (star a) ξ = star (torusFourierEval a ξ) := by
  change (∑' k : Fin d → ℤ,
      star (a.ofConv (-k)) * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ))) =
    starRingEnd ℂ (∑' k : Fin d → ℤ,
      a.ofConv k * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)))
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg (Fin d → ℤ)).tsum_eq _).symm.trans (tsum_congr fun k ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, RCLike.star_def]; congr 1
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, intVec_neg,
    inner_neg_left, Complex.ofReal_neg]
  congr 1; ring

/-- Evaluation of `torusFourierEval · ξ` bundled as a unital $\star$-algebra homomorphism
`AddLpOneAlgebra (Fin d → ℤ) →⋆ₐ[ℂ] ℂ`. -/
def torusFourierEvalStarAlgHom (ξ : EuclideanSpace ℝ (Fin d)) :
    AddLpOneAlgebra (Fin d → ℤ) →⋆ₐ[ℂ] ℂ where
  toFun a := torusFourierEval a ξ
  map_one' := torusFourierEval_one ξ
  map_mul' a b := torusFourierEval_mul a b ξ
  map_zero' := torusFourierEval_zero ξ
  map_add' a b := torusFourierEval_add a b ξ
  commutes' c := by rw [AddLpOneAlgebra.algebraMap_eq_single, torusFourierEval_single]; simp
  map_star' a := torusFourierEval_star a ξ

/-- Application of `torusFourierEvalStarAlgHom ξ` equals `torusFourierEval · ξ`. -/
@[simp, grind =] theorem torusFourierEvalStarAlgHom_apply (ξ : EuclideanSpace ℝ (Fin d))
    (a : AddLpOneAlgebra (Fin d → ℤ)) :
    torusFourierEvalStarAlgHom ξ a = torusFourierEval a ξ := by rfl

end TorusFourier

/-! ### Gelfand character classification and multidimensional Wiener $1/f$ theorem -/

section MultidimWiener
variable {d : ℕ}

/-- Every unital $\mathbb{C}$-algebra homomorphism `φ : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ`
maps each lattice generator `single (Pi.single j 1) 1` to the unit circle. -/
theorem norm_algHom_single_basis (φ : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ) (j : Fin d) :
    ‖φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1)‖ = 1 := by
  have h1 : ‖φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1)‖ ≤ 1 := by
    simpa using AddLpOneAlgebra.norm_algHom_le φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1)
  have h2 : ‖φ (AddLpOneAlgebra.single (Pi.single j (-1 : ℤ)) 1)‖ ≤ 1 := by
    simpa using AddLpOneAlgebra.norm_algHom_le φ (AddLpOneAlgebra.single (Pi.single j (-1 : ℤ)) 1)
  have hprod : ‖φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1)‖ *
      ‖φ (AddLpOneAlgebra.single (Pi.single j (-1 : ℤ)) 1)‖ = 1 := by
    rw [← norm_mul, ← map_mul, AddLpOneAlgebra.single_mul_single, ← Pi.single_add,
      add_neg_cancel, Pi.single_zero, mul_one, ← AddLpOneAlgebra.one_def, map_one, norm_one]
  nlinarith [norm_nonneg (φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1)),
    norm_nonneg (φ (AddLpOneAlgebra.single (Pi.single j (-1 : ℤ)) 1))]

private theorem algHom_single_basis_zpow (φ : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ)
    (j : Fin d) (m : ℤ) :
    φ (AddLpOneAlgebra.single (Pi.single j m) 1) =
      φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1) ^ m := by
  have hne : φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1) ≠ 0 := fun h0 ↦ by
    have := norm_algHom_single_basis φ j; simp [h0] at this
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, Pi.single_zero, ← AddLpOneAlgebra.one_def, map_one]
  | succ k ih =>
    have hstep : AddLpOneAlgebra.single (Pi.single j ((k : ℤ) + 1) : Fin d → ℤ) (1 : ℂ) =
        AddLpOneAlgebra.single (Pi.single j (k : ℤ) : Fin d → ℤ) 1 *
          AddLpOneAlgebra.single (Pi.single j (1 : ℤ) : Fin d → ℤ) 1 := by
      rw [AddLpOneAlgebra.single_mul_single, ← Pi.single_add, mul_one]
    rw [hstep, map_mul, ih, zpow_add_one₀ hne]
  | pred k ih =>
    have hstep : AddLpOneAlgebra.single (Pi.single j (-(k : ℤ)) : Fin d → ℤ) (1 : ℂ) =
        AddLpOneAlgebra.single (Pi.single j (-(k : ℤ) - 1) : Fin d → ℤ) 1 *
          AddLpOneAlgebra.single (Pi.single j (1 : ℤ) : Fin d → ℤ) 1 := by
      rw [AddLpOneAlgebra.single_mul_single, ← Pi.single_add, sub_add_cancel, mul_one]
    have h := congrArg φ hstep
    rw [map_mul, ih] at h; rw [zpow_sub_one₀ hne, h, mul_inv_cancel_right₀ hne]

private theorem single_eq_prod_single_basis (k : Fin d → ℤ) :
    AddLpOneAlgebra.single k (1 : ℂ) =
      ∏ j : Fin d, AddLpOneAlgebra.single (Pi.single j (k j)) (1 : ℂ) := by
  have hprod : ∀ s : Finset (Fin d),
      ∏ j ∈ s, AddLpOneAlgebra.single (Pi.single j (k j)) (1 : ℂ) =
        AddLpOneAlgebra.single (∑ j ∈ s, Pi.single j (k j)) (1 : ℂ) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [AddLpOneAlgebra.one_def]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, AddLpOneAlgebra.single_mul_single, mul_one]
  rw [hprod Finset.univ]; congr 1; ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- **Gelfand character classification on `AddLpOneAlgebra (Fin d → ℤ)`**: every unital
$\mathbb{C}$-algebra homomorphism `φ : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ` is given by
`torusFourierEval · ξ` for some `ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem exists_torusFourierEval_eq_algHom (φ : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ) :
    ∃ ξ : EuclideanSpace ℝ (Fin d), ∀ a : AddLpOneAlgebra (Fin d → ℤ),
      φ a = torusFourierEval a ξ := by
  let ξ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ Complex.arg (φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1)))
  have hbasis (j : Fin d) :
      φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1) =
        Complex.exp (Complex.I * (ξ j : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (φ (AddLpOneAlgebra.single (Pi.single j (1 : ℤ)) 1))
    rw [norm_algHom_single_basis φ j, Complex.ofReal_one, one_mul] at h; rw [← h, mul_comm]
  have hsingle (k : Fin d → ℤ) (c : ℂ) :
      φ (AddLpOneAlgebra.single k c) = c * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) := by
    rw [show AddLpOneAlgebra.single k c = c • AddLpOneAlgebra.single k 1 by
      rw [← AddLpOneAlgebra.single_smul, mul_one], AlgHom.map_smul_of_tower, smul_eq_mul,
      single_eq_prod_single_basis k, map_prod, exp_I_inner_intVec_eq_prod]
    exact congrArg (c * ·) <|
      Finset.prod_congr rfl fun j _ ↦ by rw [algHom_single_basis_zpow φ j (k j), hbasis j]
  refine ⟨ξ, fun a ↦ ?_⟩
  let φCLM : AddLpOneAlgebra (Fin d → ℤ) →L[ℂ] ℂ :=
    φ.toLinearMap.mkContinuous 1 fun b ↦ by simpa using AddLpOneAlgebra.norm_algHom_le φ b
  have hsum := (AddLpOneAlgebra.hasSum_single a).mapL φCLM
  have hterm : (fun k : Fin d → ℤ ↦ φCLM (AddLpOneAlgebra.single k (a.ofConv k))) =
      fun k : Fin d → ℤ ↦ a.ofConv k * Complex.exp (Complex.I * (⟪intVec k, ξ⟫_ℝ : ℂ)) :=
    funext fun k ↦ hsingle k (a.ofConv k)
  rw [hterm] at hsum; exact hsum.tsum_eq.symm

/-- Every unital $\mathbb{C}$-algebra homomorphism `AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ`
automatically preserves the group involution `star`. -/
theorem algHom_fin_map_star (φ : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ)
    (a : AddLpOneAlgebra (Fin d → ℤ)) : φ (star a) = star (φ a) := by
  obtain ⟨ξ, hξ⟩ := exists_torusFourierEval_eq_algHom φ
  rw [hξ (star a), hξ a, torusFourierEval_star]

/-- **Multidimensional Wiener $1/f$ Theorem**: an element `a : AddLpOneAlgebra (Fin d → ℤ)` is
invertible in `AddLpOneAlgebra (Fin d → ℤ)` if and only if its torus Fourier transform
`torusFourierEval a ξ` vanishes nowhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem isUnit_addLpOneAlgebra_fin_iff {a : AddLpOneAlgebra (Fin d → ℤ)} :
    IsUnit a ↔ ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval a ξ ≠ 0 := by
  refine ⟨fun ha ξ ↦ (ha.map (torusFourierEvalStarAlgHom ξ).toAlgHom).ne_zero, fun hne ↦ ?_⟩
  by_contra ha
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
  obtain ⟨ξ, hξ⟩ := exists_torusFourierEval_eq_algHom (WeakDual.CharacterSpace.equivAlgHom χ)
  exact hne ξ (by rw [← hξ a]; exact hχ)

/-- The complex spectrum of `a : AddLpOneAlgebra (Fin d → ℤ)` is `Set.range (torusFourierEval a)`.
-/
theorem spectrum_addLpOneAlgebra_fin_eq_range (a : AddLpOneAlgebra (Fin d → ℤ)) :
    spectrum ℂ a = Set.range (torusFourierEval a) := by
  have hmap (z : ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
      torusFourierEval (algebraMap ℂ (AddLpOneAlgebra (Fin d → ℤ)) z - a) ξ =
        z - torusFourierEval a ξ := by
    rw [← torusFourierEvalStarAlgHom_apply, map_sub, AlgHomClass.commutes]; rfl
  ext z; rw [spectrum.mem_iff, isUnit_addLpOneAlgebra_fin_iff]; push Not
  simp only [Set.mem_range, hmap z, sub_eq_zero]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ.symm⟩, fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ.symm⟩⟩

end MultidimWiener

/-! ### Young's $\ell^1 * \ell^2 \to \ell^2$ discrete convolution inequality -/

section YoungInequality
variable {G : Type*} [AddGroup G]

omit [AddGroup G] in
private theorem hasSum_norm_sq_ell2 (a : lp (fun _ : G ↦ ℂ) 2) :
    HasSum (fun k : G ↦ ‖a k‖ ^ 2) (‖a‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using lp.hasSum_norm (p := 2) (by rw [h2]; positivity) a

/-- For `b ∈ ℓ¹(G, ℂ)` and `a ∈ ℓ²(G, ℂ)`, the discrete convolution terms `l ↦ b l * a (k - l)`
are absolutely summable for every `k : G`. -/
theorem summable_ell1_conv_ell2_term (b : lp (fun _ : G ↦ ℂ) 1) (a : lp (fun _ : G ↦ ℂ) 2)
    (k : G) : Summable fun l : G ↦ b l * a (k - l) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun l ↦ (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) a (k - l)) (norm_nonneg _)))
    ((lp.hasSum_norm_one b).summable.mul_right ‖a‖)

private theorem norm_tsum_ell1_conv_ell2_sq_le (b : lp (fun _ : G ↦ ℂ) 1)
    (a : lp (fun _ : G ↦ ℂ) 2) (k : G) :
    ‖∑' l : G, b l * a (k - l)‖ ^ 2 ≤ ‖b‖ * ∑' l : G, ‖b l‖ * ‖a (k - l)‖ ^ 2 := by
  have hb_sum : HasSum (fun l : G ↦ ‖b l‖) ‖b‖ := lp.hasSum_norm_one b
  have hba_sq : Summable fun l : G ↦ ‖b l‖ * ‖a (k - l)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun l ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) a (k - l)) 2)
        (norm_nonneg _))
      (hb_sum.summable.mul_right (‖a‖ ^ 2))
  have hcs (F : Finset G) :
      (∑ l ∈ F, ‖b l‖ * ‖a (k - l)‖) ^ 2 ≤ ‖b‖ * ∑' l : G, ‖b l‖ * ‖a (k - l)‖ ^ 2 := by
    rw [show ∑ l ∈ F, ‖b l‖ * ‖a (k - l)‖ = ∑ l ∈ F, √‖b l‖ * (√‖b l‖ * ‖a (k - l)‖) from
      Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]]
    calc (∑ l ∈ F, √‖b l‖ * (√‖b l‖ * ‖a (k - l)‖)) ^ 2
        ≤ (∑ l ∈ F, (√‖b l‖) ^ 2) * ∑ l ∈ F, (√‖b l‖ * ‖a (k - l)‖) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq F _ _
      _ = (∑ l ∈ F, ‖b l‖) * ∑ l ∈ F, ‖b l‖ * ‖a (k - l)‖ ^ 2 := by
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (norm_nonneg _)
          · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ ≤ ‖b‖ * ∑' l : G, ‖b l‖ * ‖a (k - l)‖ ^ 2 :=
          mul_le_mul
            (hb_sum.summable.sum_le_tsum F (fun _ _ ↦ norm_nonneg _) |>.trans_eq hb_sum.tsum_eq)
            (hba_sq.sum_le_tsum F (fun _ _ ↦ by positivity))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (norm_nonneg b)
  have hnorm_le : ‖∑' l : G, b l * a (k - l)‖ ≤ ∑' l : G, ‖b l‖ * ‖a (k - l)‖ :=
    (norm_tsum_le_tsum_norm (summable_ell1_conv_ell2_term b a k).norm).trans_eq
      (tsum_congr fun _ ↦ norm_mul _ _)
  have hsum_ba : Summable fun l : G ↦ ‖b l‖ * ‖a (k - l)‖ := by
    simpa only [← norm_mul] using (summable_ell1_conv_ell2_term b a k).norm
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
    (le_of_tendsto ((continuous_pow 2).tendsto _ |>.comp hsum_ba.hasSum)
      (Filter.Eventually.of_forall hcs))

private theorem hasSum_ell1_conv_ell2_majorant (b : lp (fun _ : G ↦ ℂ) 1)
    (a : lp (fun _ : G ↦ ℂ) 2) :
    HasSum (fun k : G ↦ ‖b‖ * ∑' l : G, ‖b l‖ * ‖a (k - l)‖ ^ 2) (‖b‖ ^ 2 * ‖a‖ ^ 2) := by
  have hb : Summable fun l : G ↦ ‖‖b l‖‖ := by simpa using (lp.hasSum_norm_one b).summable
  have ha : Summable fun m : G ↦ ‖‖a m‖ ^ 2‖ := by simpa using (hasSum_norm_sq_ell2 a).summable
  have hconv := DiscreteConvolution.hasSum_tsum_mul_sub hb ha
  rw [(lp.hasSum_norm_one b).tsum_eq, (hasSum_norm_sq_ell2 a).tsum_eq] at hconv
  simpa only [sq, mul_assoc] using hconv.mul_left ‖b‖

/-- **Young's $\ell^1 * \ell^2 \to \ell^2$ membership**: the discrete convolution
`k ↦ ∑' l, b l * a (k - l)` of `b ∈ ℓ¹(G, ℂ)` and `a ∈ ℓ²(G, ℂ)` lies in `ℓ²(G, ℂ)`. -/
theorem memℓp_two_ell1_conv_ell2 (b : lp (fun _ : G ↦ ℂ) 1) (a : lp (fun _ : G ↦ ℂ) 2) :
    Memℓp (fun k : G ↦ ∑' l : G, b l * a (k - l)) 2 := by
  refine memℓp_gen ?_; have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simp only [h2, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (norm_tsum_ell1_conv_ell2_sq_le b a)
    (hasSum_ell1_conv_ell2_majorant b a).summable

/-- The discrete convolution `b * a ∈ ℓ²(G, ℂ)` of `b ∈ ℓ¹(G, ℂ)` and `a ∈ ℓ²(G, ℂ)`. -/
def ell1ConvEll2 (b : lp (fun _ : G ↦ ℂ) 1) (a : lp (fun _ : G ↦ ℂ) 2) : lp (fun _ : G ↦ ℂ) 2 :=
  ⟨fun k ↦ ∑' l : G, b l * a (k - l), memℓp_two_ell1_conv_ell2 b a⟩

/-- Definitional coordinate evaluation `(ell1ConvEll2 b a) k = ∑' l, b l * a (k - l)`. -/
@[simp, grind =] theorem ell1ConvEll2_apply (b : lp (fun _ : G ↦ ℂ) 1) (a : lp (fun _ : G ↦ ℂ) 2)
    (k : G) : ell1ConvEll2 b a k = ∑' l : G, b l * a (k - l) := by rfl

/-- **Young's $\ell^1 * \ell^2 \to \ell^2$ `tsum` inequality**:
`∑' k, ‖∑' l, b l * a (k - l)‖ ^ 2 ≤ (∑' l, ‖b l‖) ^ 2 * (∑' k, ‖a k‖ ^ 2)`. -/
theorem ell1_conv_ell2_le (b : lp (fun _ : G ↦ ℂ) 1) (a : lp (fun _ : G ↦ ℂ) 2) :
    (∑' k : G, ‖∑' l : G, b l * a (k - l)‖ ^ 2) ≤
      (∑' l : G, ‖b l‖) ^ 2 * (∑' k : G, ‖a k‖ ^ 2) := by
  have hsum : HasSum (fun k : G ↦ ‖∑' l : G, b l * a (k - l)‖ ^ 2) (‖ell1ConvEll2 b a‖ ^ 2) := by
    simpa only [ell1ConvEll2_apply] using hasSum_norm_sq_ell2 (ell1ConvEll2 b a)
  rw [(lp.hasSum_norm_one b).tsum_eq, (hasSum_norm_sq_ell2 a).tsum_eq, hsum.tsum_eq]
  exact hasSum_le (norm_tsum_ell1_conv_ell2_sq_le b a) hsum (hasSum_ell1_conv_ell2_majorant b a)

/-- **Young's $\ell^1 * \ell^2 \to \ell^2$ norm inequality**: `‖ell1ConvEll2 b a‖ ≤ ‖b‖ * ‖a‖`. -/
theorem norm_ell1ConvEll2_le (b : lp (fun _ : G ↦ ℂ) 1) (a : lp (fun _ : G ↦ ℂ) 2) :
    ‖ell1ConvEll2 b a‖ ≤ ‖b‖ * ‖a‖ := by
  have hsq : ‖ell1ConvEll2 b a‖ ^ 2 ≤ (‖b‖ * ‖a‖) ^ 2 := by
    rw [← (hasSum_norm_sq_ell2 (ell1ConvEll2 b a)).tsum_eq, mul_pow,
      ← (lp.hasSum_norm_one b).tsum_eq, ← (hasSum_norm_sq_ell2 a).tsum_eq]
    exact ell1_conv_ell2_le b a
  nlinarith [norm_nonneg (ell1ConvEll2 b a), mul_nonneg (norm_nonneg b) (norm_nonneg a)]

end YoungInequality

/-! ### Explicit separating witnesses on `Fin 2 → ℤ` -/

section WitnessesFinTwo

/-- Positive witness on `Fin 2 → ℤ`: `2 + single (Pi.single 0 1) 1` is a unit in
`AddLpOneAlgebra (Fin 2 → ℤ)`. -/
theorem isUnit_two_add_single_finTwo :
    IsUnit ((2 : AddLpOneAlgebra (Fin 2 → ℤ)) +
      AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1) := by
  rw [isUnit_addLpOneAlgebra_fin_iff]; intro ξ h0
  have heval : torusFourierEval ((2 : AddLpOneAlgebra (Fin 2 → ℤ)) +
      AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1) ξ =
      2 + Complex.exp (Complex.I * (⟪intVec (Pi.single (0 : Fin 2) (1 : ℤ)), ξ⟫_ℝ : ℂ)) := by
    rw [torusFourierEval_add, show (2 : AddLpOneAlgebra (Fin 2 → ℤ)) = 1 + 1 from
      one_add_one_eq_two.symm, torusFourierEval_add, torusFourierEval_one,
      torusFourierEval_single, one_mul, one_add_one_eq_two]
  rw [heval] at h0
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_neg, norm_exp_I_inner_intVec] at hnorm; norm_num at hnorm

/-- Negative witness on `Fin 2 → ℤ`: `1 - single (Pi.single 0 1) 1` is not a unit in
`AddLpOneAlgebra (Fin 2 → ℤ)` because its torus Fourier transform vanishes at `0`. -/
theorem not_isUnit_one_sub_single_finTwo :
    ¬ IsUnit ((1 : AddLpOneAlgebra (Fin 2 → ℤ)) -
      AddLpOneAlgebra.single (Pi.single (0 : Fin 2) (1 : ℤ)) 1) := by
  rw [isUnit_addLpOneAlgebra_fin_iff]; push Not; refine ⟨0, ?_⟩
  rw [sub_eq_add_neg, ← neg_one_smul ℂ, torusFourierEval_add, torusFourierEval_one,
    torusFourierEval_smul, torusFourierEval_single, inner_zero_right, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]; ring

end WitnessesFinTwo

end DiscreteConvolution
