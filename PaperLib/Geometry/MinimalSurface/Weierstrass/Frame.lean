module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Euclidean--Complex Bridge, Ambient Frame, Dyadic Outer Products, and Tangent Projectors

Foundational Euclidean ambient-space linear algebra for minimal surface theory in $\mathbb{R}^3$
and parameter plane identifications with $\mathbb{C}$:

1. **Euclidean--complex isometric bridge**: `complexEquivEuclidean2`
   (`ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`) with coordinate, basis, and inner-product identities.
2. **Standard orthonormal ambient frame**: `(e1, e2, e3)` in `EuclideanSpace ℝ (Fin 3)`,
   orthonormality (`orthonormal_e1_e2_e3`), oriented cross products (`cross_e1_e2`, etc.), and
   basis expansion identities.
3. **Dyadic outer products and orthogonal tangent projectors**: `dyad`, `tangentProjector`,
   transpose, matrix-vector action, composition, trace, idempotency, and Frobenius norm
   `frobeniusNormSq_tangentProjector`.

## Main declarations

- `WeierstrassMinimalSurface.complexEquivEuclidean2`,
  `WeierstrassMinimalSurface.inner_complexEquivEuclidean2`.
- `WeierstrassMinimalSurface.e1`, `WeierstrassMinimalSurface.e2`,
  `WeierstrassMinimalSurface.e3`, `WeierstrassMinimalSurface.orthonormal_e1_e2_e3`.
- `WeierstrassMinimalSurface.dyad`, `WeierstrassMinimalSurface.dyad_mulVec`,
  `WeierstrassMinimalSurface.dyad_mul_dyad`, `WeierstrassMinimalSurface.trace_dyad`.
- `WeierstrassMinimalSurface.tangentProjector`, `WeierstrassMinimalSurface.tangentProjector_mulVec`,
  `WeierstrassMinimalSurface.tangentProjector_mul_self`,
  `WeierstrassMinimalSurface.trace_tangentProjector`,
  `WeierstrassMinimalSurface.sum_sq_eq_trace_mul_self`,
  `WeierstrassMinimalSurface.frobeniusNormSq_tangentProjector`.

## References

* Ande M. Sonnet, Epifanio G. Virga, *Neutral Deformation Modes of Minimal Surfaces*,
  arXiv:2510.12987 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Matrix WithLp
open scoped ComplexConjugate Matrix RealInnerProductSpace

noncomputable section

namespace WeierstrassMinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Euclidean--Complex Bridge, Ambient Frame, and Dyadic Projectors -/

section BridgeAndFrame

/-- Isometric real-linear equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `w` to
`![w.re, w.im]` and inverse `p ↦ ⟨p 0, p 1⟩`. -/
def complexEquivEuclidean2 : ℂ ≃ₗᵢ[ℝ] ℝ² where
  toFun w := toLp 2 ![w.re, w.im]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c w := by ext i; fin_cases i <;> simp
  invFun p := ⟨p 0, p 1⟩
  left_inv w := Complex.ext rfl rfl
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' w := by
    change ‖(toLp 2 ![w.re, w.im] : ℝ²)‖ = ‖w‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [sq, sq, ← Complex.normSq_apply, Complex.norm_def]

/-- Defining formula for `complexEquivEuclidean2`. -/
theorem complexEquivEuclidean2_def (w : ℂ) :
    complexEquivEuclidean2 w = toLp 2 ![w.re, w.im] := rfl

/-- Defining formula for `complexEquivEuclidean2.symm`. -/
theorem complexEquivEuclidean2_symm_def (p : ℝ²) :
    complexEquivEuclidean2.symm p = ⟨p 0, p 1⟩ := rfl

@[simp, grind =]
theorem complexEquivEuclidean2_apply_zero (w : ℂ) :
    complexEquivEuclidean2 w 0 = w.re := rfl

@[simp, grind =]
theorem complexEquivEuclidean2_apply_one (w : ℂ) :
    complexEquivEuclidean2 w 1 = w.im := rfl

@[simp, grind =]
theorem complexEquivEuclidean2_symm_re (p : ℝ²) :
    (complexEquivEuclidean2.symm p).re = p 0 := rfl

@[simp, grind =]
theorem complexEquivEuclidean2_symm_im (p : ℝ²) :
    (complexEquivEuclidean2.symm p).im = p 1 := rfl

@[simp, grind =]
theorem complexEquivEuclidean2_one :
    complexEquivEuclidean2 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [complexEquivEuclidean2_def, EuclideanSpace.single]

@[simp, grind =]
theorem complexEquivEuclidean2_I :
    complexEquivEuclidean2 Complex.I = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [complexEquivEuclidean2_def, EuclideanSpace.single]

@[simp, grind =]
theorem complexEquivEuclidean2_symm_single_zero :
    complexEquivEuclidean2.symm (EuclideanSpace.single 0 1) = 1 := by
  rw [← complexEquivEuclidean2_one, LinearIsometryEquiv.symm_apply_apply]

@[simp, grind =]
theorem complexEquivEuclidean2_symm_single_one :
    complexEquivEuclidean2.symm (EuclideanSpace.single 1 1) = Complex.I := by
  rw [← complexEquivEuclidean2_I, LinearIsometryEquiv.symm_apply_apply]

/-- Inner product identity for `complexEquivEuclidean2`:
`⟪complexEquivEuclidean2 z, complexEquivEuclidean2 w⟫ = (z * star w).re`. -/
@[grind =]
theorem inner_complexEquivEuclidean2 (z w : ℂ) :
    inner ℝ (complexEquivEuclidean2 z) (complexEquivEuclidean2 w) = (z * star w).re := by
  simp [complexEquivEuclidean2_def, PiLp.inner_apply, Fin.sum_univ_two, Complex.mul_re,
    mul_comm]

/-- First standard ambient basis vector `e1 = (1, 0, 0)` in `ℝ³`. -/
def e1 : ℝ³ := EuclideanSpace.single 0 1

/-- Second standard ambient basis vector `e2 = (0, 1, 0)` in `ℝ³`. -/
def e2 : ℝ³ := EuclideanSpace.single 1 1

/-- Third standard ambient basis vector `e3 = (0, 0, 1)` in `ℝ³`. -/
def e3 : ℝ³ := EuclideanSpace.single 2 1

/-- Defining formula for `e1`. -/
theorem e1_def : e1 = EuclideanSpace.single 0 1 := rfl

/-- Defining formula for `e2`. -/
theorem e2_def : e2 = EuclideanSpace.single 1 1 := rfl

/-- Defining formula for `e3`. -/
theorem e3_def : e3 = EuclideanSpace.single 2 1 := rfl

@[simp, grind =]
theorem e1_apply (i : Fin 3) : e1 i = if i = 0 then 1 else 0 := by
  simp [e1_def, EuclideanSpace.single, PiLp.single_apply]

@[simp, grind =]
theorem e2_apply (i : Fin 3) : e2 i = if i = 1 then 1 else 0 := by
  simp [e2_def, EuclideanSpace.single, PiLp.single_apply]

@[simp, grind =]
theorem e3_apply (i : Fin 3) : e3 i = if i = 2 then 1 else 0 := by
  simp [e3_def, EuclideanSpace.single, PiLp.single_apply]

@[simp, grind =]
theorem norm_e1 : ‖e1‖ = 1 := by simp [e1_def]

@[simp, grind =]
theorem norm_e2 : ‖e2‖ = 1 := by simp [e2_def]

@[simp, grind =]
theorem norm_e3 : ‖e3‖ = 1 := by simp [e3_def]

/-- Self inner product of `e1`. -/
@[grind =]
theorem inner_e1_self : inner ℝ e1 e1 = 1 := by simp

/-- Self inner product of `e2`. -/
@[grind =]
theorem inner_e2_self : inner ℝ e2 e2 = 1 := by simp

/-- Self inner product of `e3`. -/
@[grind =]
theorem inner_e3_self : inner ℝ e3 e3 = 1 := by simp

@[simp, grind =]
theorem inner_e1_e2 : inner ℝ e1 e2 = 0 := by
  simp [PiLp.inner_apply]

@[simp, grind =]
theorem inner_e2_e1 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, inner_e1_e2]

@[simp, grind =]
theorem inner_e1_e3 : inner ℝ e1 e3 = 0 := by
  simp [PiLp.inner_apply]

@[simp, grind =]
theorem inner_e3_e1 : inner ℝ e3 e1 = 0 := by rw [real_inner_comm, inner_e1_e3]

@[simp, grind =]
theorem inner_e2_e3 : inner ℝ e2 e3 = 0 := by
  simp [PiLp.inner_apply]

@[simp, grind =]
theorem inner_e3_e2 : inner ℝ e3 e2 = 0 := by rw [real_inner_comm, inner_e2_e3]

/-- Orthonormality of the standard ambient frame `![e1, e2, e3]` in `ℝ³`. -/
theorem orthonormal_e1_e2_e3 : Orthonormal ℝ ![e1, e2, e3] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem cross_e1_e2 : toLp 2 (ofLp e1 ⨯₃ ofLp e2) = e3 := by
  ext i; fin_cases i <;> simp [cross_apply]

@[simp, grind =]
theorem cross_e2_e3 : toLp 2 (ofLp e2 ⨯₃ ofLp e3) = e1 := by
  ext i; fin_cases i <;> simp [cross_apply]

@[simp, grind =]
theorem cross_e3_e1 : toLp 2 (ofLp e3 ⨯₃ ofLp e1) = e2 := by
  ext i; fin_cases i <;> simp [cross_apply]

@[simp, grind =]
theorem cross_e2_e1 : toLp 2 (ofLp e2 ⨯₃ ofLp e1) = -e3 := by
  ext i; fin_cases i <;> simp [cross_apply]

@[simp, grind =]
theorem cross_e3_e2 : toLp 2 (ofLp e3 ⨯₃ ofLp e2) = -e1 := by
  ext i; fin_cases i <;> simp [cross_apply]

@[simp, grind =]
theorem cross_e1_e3 : toLp 2 (ofLp e1 ⨯₃ ofLp e3) = -e2 := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Ambient coordinate expansion of any `x : ℝ³` in the frame `(e1, e2, e3)`. -/
theorem eq_smul_e1_add_e2_add_e3 (x : ℝ³) :
    x = x 0 • e1 + x 1 • e2 + x 2 • e3 := by
  ext i; fin_cases i <;> simp

/-- Component constructor expansion in `(e1, e2, e3)`. -/
theorem toLp_three_eq_smul_e (a b c : ℝ) :
    (toLp 2 ![a, b, c] : ℝ³) = a • e1 + b • e2 + c • e3 := by
  ext i; fin_cases i <;> simp

/-- Rank-one dyadic outer product `a ⊗ b` as a `3 × 3` matrix `(a ⊗ b) i j = a i * b j`. -/
def dyad (a b : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (ofLp a) (ofLp b)

/-- Defining formula for `dyad`. -/
theorem dyad_def (a b : ℝ³) : dyad a b = Matrix.vecMulVec (ofLp a) (ofLp b) := rfl

@[simp, grind =]
theorem dyad_apply (a b : ℝ³) (i j : Fin 3) : dyad a b i j = a i * b j := rfl

@[simp, grind =]
theorem transpose_dyad (a b : ℝ³) : (dyad a b)ᵀ = dyad b a := by
  ext i j; simp [mul_comm]

/-- A symmetric dyad `a ⊗ a` satisfies `IsSymm`. -/
theorem isSymm_dyad_self (a : ℝ³) : (dyad a a).IsSymm := by
  rw [Matrix.IsSymm, transpose_dyad]

@[simp, grind =]
theorem zero_dyad (b : ℝ³) : dyad 0 b = 0 := by ext i j; simp

@[simp, grind =]
theorem dyad_zero (a : ℝ³) : dyad a 0 = 0 := by ext i j; simp

theorem add_dyad (a₁ a₂ b : ℝ³) : dyad (a₁ + a₂) b = dyad a₁ b + dyad a₂ b := by
  ext i j; simp [add_mul]

theorem dyad_add (a b₁ b₂ : ℝ³) : dyad a (b₁ + b₂) = dyad a b₁ + dyad a b₂ := by
  ext i j; simp [mul_add]

theorem smul_dyad (c : ℝ) (a b : ℝ³) : dyad (c • a) b = c • dyad a b := by
  ext i j; simp [mul_assoc]

theorem dyad_smul (c : ℝ) (a b : ℝ³) : dyad a (c • b) = c • dyad a b := by
  ext i j; simp [mul_left_comm]

theorem neg_dyad (a b : ℝ³) : dyad (-a) b = -dyad a b := by
  ext i j; simp

theorem dyad_neg (a b : ℝ³) : dyad a (-b) = -dyad a b := by
  ext i j; simp

/-- Action of `dyad a b` on an ambient vector `x : ℝ³`: `(a ⊗ b) *ᵥ x = ⟪b, x⟫ a`. -/
@[simp, grind =]
theorem dyad_mulVec (a b x : ℝ³) :
    dyad a b *ᵥ ofLp x = inner ℝ b x • ofLp a := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dyad_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Matrix product of two dyads: `(a ⊗ b) * (c ⊗ d) = ⟪b, c⟫ • (a ⊗ d)`. -/
@[simp, grind =]
theorem dyad_mul_dyad (a b c d : ℝ³) :
    dyad a b * dyad c d = inner ℝ b c • dyad a d := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dyad_apply, PiLp.inner_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [dyad_apply, RCLike.inner_apply, conj_trivial]
  ring

@[simp, grind =]
theorem trace_dyad (a b : ℝ³) : (dyad a b).trace = inner ℝ a b := by
  simp [Matrix.trace, PiLp.inner_apply, mul_comm]

/-- Orthogonal tangent-plane projector `P(n) = I - n ⊗ n` onto the hyperplane orthogonal to `n`. -/
def tangentProjector (n : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - dyad n n

/-- Defining formula for `tangentProjector`. -/
theorem tangentProjector_def (n : ℝ³) : tangentProjector n = 1 - dyad n n := rfl

@[simp, grind =]
theorem tangentProjector_apply (n : ℝ³) (i j : Fin 3) :
    tangentProjector n i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - n i * n j := rfl

@[simp, grind =]
theorem transpose_tangentProjector (n : ℝ³) :
    (tangentProjector n)ᵀ = tangentProjector n := by
  rw [tangentProjector_def, Matrix.transpose_sub, Matrix.transpose_one, transpose_dyad]

/-- `tangentProjector n` is a symmetric `3 × 3` matrix. -/
theorem isSymm_tangentProjector (n : ℝ³) : (tangentProjector n).IsSymm :=
  transpose_tangentProjector n

/-- Action of `tangentProjector n` on an ambient vector `x`. -/
@[simp, grind =]
theorem tangentProjector_mulVec (n x : ℝ³) :
    tangentProjector n *ᵥ ofLp x = ofLp x - inner ℝ n x • ofLp n := by
  rw [tangentProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec, dyad_mulVec]

/-- When `‖n‖ = 1`, `tangentProjector n` annihilates `n`. -/
theorem tangentProjector_mulVec_self {n : ℝ³} (hn : ‖n‖ = 1) :
    tangentProjector n *ᵥ ofLp n = 0 := by
  rw [tangentProjector_mulVec, real_inner_self_eq_norm_sq, hn, one_pow, one_smul, sub_self]

/-- When `‖n‖ = 1`, `tangentProjector n` fixes every vector orthogonal to `n`. -/
theorem tangentProjector_mulVec_of_inner_eq_zero {n x : ℝ³} (hx : inner ℝ n x = 0) :
    tangentProjector n *ᵥ ofLp x = ofLp x := by
  rw [tangentProjector_mulVec, hx, zero_smul, sub_zero]

/-- When `‖n‖ = 1`, `tangentProjector n` is idempotent: `P(n) * P(n) = P(n)`. -/
theorem tangentProjector_mul_self {n : ℝ³} (hn : ‖n‖ = 1) :
    tangentProjector n * tangentProjector n = tangentProjector n := by
  rw [tangentProjector_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    dyad_mul_dyad, real_inner_self_eq_norm_sq, hn, one_pow, one_smul, sub_self, sub_zero]

/-- Trace of `tangentProjector n` equals `3 - ‖n‖ ^ 2`. -/
theorem trace_tangentProjector_eq (n : ℝ³) :
    (tangentProjector n).trace = 3 - ‖n‖ ^ 2 := by
  rw [tangentProjector_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
    trace_dyad, real_inner_self_eq_norm_sq]

/-- When `‖n‖ = 1`, `tangentProjector n` has trace `2`. -/
theorem trace_tangentProjector {n : ℝ³} (hn : ‖n‖ = 1) :
    (tangentProjector n).trace = 2 := by
  rw [trace_tangentProjector_eq, hn]; norm_num

/-- Squared Frobenius norm of a symmetric matrix equals the trace of its square. -/
theorem sum_sq_eq_trace_mul_self {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    (∑ i : Fin 3, ∑ j : Fin 3, M i j ^ 2) = (M * M).trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM.apply j i, sq]

/-- When `‖n‖ = 1`, the squared Frobenius norm of `tangentProjector n` equals `2`. -/
theorem frobeniusNormSq_tangentProjector {n : ℝ³} (hn : ‖n‖ = 1) :
    (∑ i : Fin 3, ∑ j : Fin 3, tangentProjector n i j ^ 2) = 2 := by
  rw [sum_sq_eq_trace_mul_self (isSymm_tangentProjector n), tangentProjector_mul_self hn,
    trace_tangentProjector hn]

end BridgeAndFrame

end WeierstrassMinimalSurface
end
