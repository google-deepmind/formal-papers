module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Orthogonal Projection Rescalings and Euclidean Conditioning

This module develops matrix-analytic infrastructure for boundary element preconditioning and
discrete subspace decompositions under standard Lean axioms:

1. **Normal-equation Moore–Penrose projectors**: over any star-ordered field `R`, the identity
   `(Aᴴ * A).pinv * Aᴴ = A.pinv` identifies `normalProj A = A * (Aᴴ * A).pinv * Aᴴ` with
   `A * A.pinv` and establishes the Hermitian idempotent projector algebra for `normalProj A` and
   `normalProjCompl A = 1 - normalProj A`, together with range and kernel characterizations.
2. **Complementary projection rescalings**: for any idempotent `P` over a commutative ring, field,
   or `RCLike` scalar field, `projRescaling P α = α • P + (1 - P)` forms a multiplicative family
   with inverse `projRescaling P α⁻¹` (`α ≠ 0`), expands similarity transforms into four projector
   blocks via `projRescaling_inv_mul_mul_projRescaling`, obeys exact Pythagorean Euclidean norm
   identities on `EuclideanSpace 𝕜 n` when `P` is Hermitian, attains spectral norm `max ‖α‖ 1` and
   Euclidean condition number `max ‖α‖ ‖α‖⁻¹` when `P ≠ 0` and `1 - P ≠ 0`, and specializes to
   `(ω * c⁻¹ * d)⁻¹` for `α = Complex.I * ω * c⁻¹ * d` with `0 < ω ≤ c / d`.

## Main declarations

- `BoundaryElement.pinv_conjTranspose_mul_self_mul_conjTranspose`,
  `BoundaryElement.normalProj`, `BoundaryElement.normalProj_eq_mul_pinv`,
  `BoundaryElement.normalProjCompl`, `BoundaryElement.range_mulVecLin_normalProj`,
  `BoundaryElement.mulVec_normalProj_eq_zero_iff`,
  `BoundaryElement.range_mulVecLin_normalProjCompl`.
- `BoundaryElement.projRescaling`, `BoundaryElement.inv_projRescaling`,
  `BoundaryElement.projRescaling_mul_mul_projRescaling`,
  `BoundaryElement.projRescaling_inv_mul_mul_projRescaling`,
  `BoundaryElement.norm_sq_eq_proj_add_compl`, `BoundaryElement.norm_projRescaling_sq_eq`,
  `BoundaryElement.opNorm_toEuclideanLin_proj_eq_one`,
  `BoundaryElement.opNorm_toEuclideanLin_projRescaling_eq`,
  `BoundaryElement.l2CondNumber_projRescaling_eq`,
  `BoundaryElement.l2CondNumber_projRescaling_imag_freq`.

## References

* Chien V. Le, Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field
  Computation with the MFIE, Müller, and Multitrace Müller Integral Equations*, arXiv:2608.08314
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BoundaryElement

open Matrix

/-! ### Normal-equation Moore–Penrose projector identity -/

section NormalEquationProjector

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Normal-equation Moore–Penrose identity**: over any star-ordered field `R`, every rectangular
matrix `A : Matrix m n R` satisfies `(Aᴴ * A).pinv * Aᴴ = A.pinv`. -/
theorem pinv_conjTranspose_mul_self_mul_conjTranspose (A : Matrix m n R) :
    (Aᴴ * A).pinv * Aᴴ = A.pinv := by
  let G : Matrix n m R := (Aᴴ * A).pinv * Aᴴ
  have hH : (Aᴴ * A).pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose,
      (Matrix.isHermitian_conjTranspose_mul_self A).eq]
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
  · let E : Matrix m n R := A * G * A - A
    have hAE : Aᴴ * E = 0 := by
      calc Aᴴ * E
          = Aᴴ * (A * ((Aᴴ * A).pinv * Aᴴ) * A) - Aᴴ * A := by
              simp only [E, G, Matrix.mul_sub]
        _ = (Aᴴ * A) * (Aᴴ * A).pinv * (Aᴴ * A) - Aᴴ * A := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self]
    have hEE : Eᴴ * E = 0 := by
      calc Eᴴ * E
          = (Aᴴ * Gᴴ * Aᴴ - Aᴴ) * E := by
              simp only [E, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Aᴴ * Gᴴ * (Aᴴ * E) - Aᴴ * E := by
              simp only [Matrix.sub_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hAE, Matrix.mul_zero, sub_self]
    exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hEE)
  · calc G * A * G
        = ((Aᴴ * A).pinv * (Aᴴ * A) * (Aᴴ * A).pinv) * Aᴴ := by
            simp only [G, Matrix.mul_assoc]
      _ = G := by rw [Matrix.pinv_mul_self_mul_pinv]
  · simpa only [G, Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose A hH
  · simpa only [G, Matrix.mul_assoc] using Matrix.isHermitian_pinv_mul (Aᴴ * A)

/-- The normal-equation range projector `A * (Aᴴ * A).pinv * Aᴴ` associated to a rectangular matrix
`A : Matrix m n R` over a star-ordered field `R`. -/
noncomputable def normalProj (A : Matrix m n R) : Matrix m m R :=
  A * (Aᴴ * A).pinv * Aᴴ

/-- Definitional expansion of `BoundaryElement.normalProj`. -/
theorem normalProj_def (A : Matrix m n R) : normalProj A = A * (Aᴴ * A).pinv * Aᴴ := by rfl

/-- Over any star-ordered field `R`, `normalProj A = A * A.pinv`. -/
theorem normalProj_eq_mul_pinv (A : Matrix m n R) : normalProj A = A * A.pinv := by
  rw [normalProj_def, Matrix.mul_assoc, pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- The normal-equation projector of the zero matrix vanishes. -/
@[simp, grind =] theorem normalProj_zero : normalProj (0 : Matrix m n R) = 0 := by
  rw [normalProj_eq_mul_pinv, Matrix.zero_mul]

/-- The normal-equation projector `normalProj A` is idempotent. -/
@[simp, grind =] theorem normalProj_mul_self (A : Matrix m n R) :
    normalProj A * normalProj A = normalProj A := by
  rw [normalProj_eq_mul_pinv, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- The normal-equation projector `normalProj A` is Hermitian. -/
@[simp] theorem isHermitian_normalProj (A : Matrix m n R) : (normalProj A).IsHermitian := by
  rw [normalProj_eq_mul_pinv]; exact Matrix.isHermitian_mul_pinv A

/-- Left multiplication by `normalProj A` fixes `A`: `normalProj A * A = A`. -/
@[simp, grind =] theorem normalProj_mul_eq (A : Matrix m n R) : normalProj A * A = A := by
  rw [normalProj_eq_mul_pinv, Matrix.mul_pinv_mul_self]

/-- Right multiplication of `Aᴴ` by `normalProj A` fixes `Aᴴ`: `Aᴴ * normalProj A = Aᴴ`. -/
@[simp, grind =] theorem conjTranspose_mul_normalProj (A : Matrix m n R) :
    Aᴴ * normalProj A = Aᴴ := by
  have h := congrArg conjTranspose (normalProj_mul_eq A)
  simpa only [Matrix.conjTranspose_mul, (isHermitian_normalProj A).eq] using h

/-- For every vector `x : m → R`, `normalProj A *ᵥ x` lies in `LinearMap.range A.mulVecLin`. -/
theorem mulVec_normalProj_mem_range (A : Matrix m n R) (x : m → R) :
    normalProj A *ᵥ x ∈ LinearMap.range A.mulVecLin :=
  ⟨A.pinv *ᵥ x, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, normalProj_eq_mul_pinv]⟩

/-- `normalProj A` fixes every vector in `LinearMap.range A.mulVecLin`. -/
theorem mulVec_normalProj_eq_self_of_mem_range {A : Matrix m n R} {x : m → R}
    (hx : x ∈ LinearMap.range A.mulVecLin) : normalProj A *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, normalProj_mul_eq]

/-- The column space of `normalProj A` equals the column space of `A`. -/
theorem range_mulVecLin_normalProj (A : Matrix m n R) :
    LinearMap.range (normalProj A).mulVecLin = LinearMap.range A.mulVecLin := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, mulVec_normalProj_eq_self_of_mem_range hx⟩⟩
  rintro ⟨y, rfl⟩; exact mulVec_normalProj_mem_range A y

/-- A vector `x : m → R` lies in the kernel of `normalProj A` if and only if `Aᴴ *ᵥ x = 0`. -/
theorem mulVec_normalProj_eq_zero_iff (A : Matrix m n R) (x : m → R) :
    normalProj A *ᵥ x = 0 ↔ Aᴴ *ᵥ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · calc Aᴴ *ᵥ x = (Aᴴ * normalProj A) *ᵥ x := by rw [conjTranspose_mul_normalProj]
      _ = Aᴴ *ᵥ (normalProj A *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hx, Matrix.mulVec_zero]
  · rw [normalProj_def, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- The kernel of `(normalProj A).mulVecLin` equals the kernel of `Aᴴ.mulVecLin`. -/
theorem ker_mulVecLin_normalProj (A : Matrix m n R) :
    LinearMap.ker (normalProj A).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  ext x; exact mulVec_normalProj_eq_zero_iff A x

section Complement

variable [DecidableEq m]

/-- The complementary orthogonal projector `1 - normalProj A` onto `ker(Aᴴ)` over a star-ordered
field `R`. -/
noncomputable def normalProjCompl (A : Matrix m n R) : Matrix m m R := 1 - normalProj A

/-- Definitional expansion of `BoundaryElement.normalProjCompl`. -/
theorem normalProjCompl_def (A : Matrix m n R) : normalProjCompl A = 1 - normalProj A := by rfl

/-- The complementary projector of the zero matrix is the identity matrix. -/
@[simp, grind =] theorem normalProjCompl_zero : normalProjCompl (0 : Matrix m n R) = 1 := by
  rw [normalProjCompl_def, normalProj_zero, sub_zero]

/-- The complementary projector `normalProjCompl A` is idempotent. -/
@[simp, grind =] theorem normalProjCompl_mul_self (A : Matrix m n R) :
    normalProjCompl A * normalProjCompl A = normalProjCompl A := by
  rw [normalProjCompl_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    normalProj_mul_self, sub_self, sub_zero]

/-- The complementary projector `normalProjCompl A` is Hermitian. -/
@[simp] theorem isHermitian_normalProjCompl (A : Matrix m n R) :
    (normalProjCompl A).IsHermitian := by
  rw [normalProjCompl_def]; exact Matrix.isHermitian_one.sub (isHermitian_normalProj A)

/-- Orthogonality of `normalProj A` and `normalProjCompl A`. -/
@[simp, grind =] theorem normalProj_mul_normalProjCompl (A : Matrix m n R) :
    normalProj A * normalProjCompl A = 0 := by
  rw [normalProjCompl_def, Matrix.mul_sub, Matrix.mul_one, normalProj_mul_self, sub_self]

/-- Orthogonality of `normalProjCompl A` and `normalProj A`. -/
@[simp, grind =] theorem normalProjCompl_mul_normalProj (A : Matrix m n R) :
    normalProjCompl A * normalProj A = 0 := by
  rw [normalProjCompl_def, Matrix.sub_mul, Matrix.one_mul, normalProj_mul_self, sub_self]

/-- Resolution of the identity: `normalProj A + normalProjCompl A = 1`. -/
@[simp, grind =] theorem normalProj_add_normalProjCompl (A : Matrix m n R) :
    normalProj A + normalProjCompl A = 1 := by
  rw [normalProjCompl_def, add_sub_cancel]

/-- Commuted resolution of the identity: `normalProjCompl A + normalProj A = 1`. -/
@[simp, grind =] theorem normalProjCompl_add_normalProj (A : Matrix m n R) :
    normalProjCompl A + normalProj A = 1 := by
  rw [normalProjCompl_def, sub_add_cancel]

/-- `normalProjCompl A` annihilates `A`: `normalProjCompl A * A = 0`. -/
@[simp, grind =] theorem normalProjCompl_mul_eq (A : Matrix m n R) :
    normalProjCompl A * A = 0 := by
  rw [normalProjCompl_def, Matrix.sub_mul, Matrix.one_mul, normalProj_mul_eq, sub_self]

/-- The range of `(normalProjCompl A).mulVecLin` equals the kernel of `Aᴴ.mulVecLin`. -/
theorem range_mulVecLin_normalProjCompl (A : Matrix m n R) :
    LinearMap.range (normalProjCompl A).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← mulVec_normalProj_eq_zero_iff]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, normalProj_mul_normalProjCompl,
      Matrix.zero_mulVec]
  · rw [Matrix.mulVecLin_apply, normalProjCompl_def, Matrix.sub_mulVec, Matrix.one_mulVec, hx,
      sub_zero]

end Complement

end NormalEquationProjector

/-! ### Complementary projection rescaling algebra and Euclidean conditioning -/

section ProjRescalingAlgebra

/-- The complementary projection rescaling operator `α • P + (1 - P)` scaling the range of `P` by
`α` while fixing the complementary subspace of `1 - P`. -/
def projRescaling {n R : Type*} [Ring R] [DecidableEq n] (P : Matrix n n R) (α : R) :
    Matrix n n R :=
  α • P + (1 - P)

/-- Definitional expansion of `BoundaryElement.projRescaling`. -/
theorem projRescaling_def {n R : Type*} [Ring R] [DecidableEq n] (P : Matrix n n R) (α : R) :
    projRescaling P α = α • P + (1 - P) := by rfl

/-- At unit scale `α = 1`, `projRescaling P 1` equals the identity matrix `1`. -/
@[simp, grind =] theorem projRescaling_one {n R : Type*} [Ring R] [DecidableEq n]
    (P : Matrix n n R) : projRescaling P 1 = 1 := by
  rw [projRescaling_def, one_smul, add_sub_cancel]

/-- Multiplicative law for projection rescalings: for any idempotent `P : Matrix n n R` over a
commutative ring `R`, `projRescaling P α * projRescaling P β = projRescaling P (α * β)`. -/
theorem projRescaling_mul_projRescaling {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {P : Matrix n n R} (hP : P * P = P) (α β : R) :
    projRescaling P α * projRescaling P β = projRescaling P (α * β) := by
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_zero]
  rw [projRescaling_def, projRescaling_def, projRescaling_def,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hP, Matrix.smul_mul, hPQ, smul_zero, add_zero, Matrix.mul_smul, hQP, smul_zero, zero_add, hQQ]

/-- Four-block expansion of `projRescaling P β * A * projRescaling P α` over any commutative ring
`R`. -/
theorem projRescaling_mul_mul_projRescaling {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (P A : Matrix n n R) (β α : R) :
    projRescaling P β * A * projRescaling P α =
      (β * α) • (P * A * P) + β • (P * A * (1 - P)) + α • ((1 - P) * A * P) +
        (1 - P) * A * (1 - P) := by
  rw [projRescaling_def, projRescaling_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    smul_add, smul_smul, mul_comm α β]
  abel

section FieldRescaling

variable {n R : Type*} [Field R] [Fintype n] [DecidableEq n]

/-- Left inverse identity `projRescaling P α⁻¹ * projRescaling P α = 1` for idempotent `P` and
`α ≠ 0`. -/
theorem projRescaling_inv_mul {P : Matrix n n R} (hP : P * P = P) {α : R} (hα : α ≠ 0) :
    projRescaling P α⁻¹ * projRescaling P α = 1 := by
  rw [projRescaling_mul_projRescaling hP, inv_mul_cancel₀ hα, projRescaling_one]

/-- Right inverse identity `projRescaling P α * projRescaling P α⁻¹ = 1` for idempotent `P` and
`α ≠ 0`. -/
theorem projRescaling_mul_inv {P : Matrix n n R} (hP : P * P = P) {α : R} (hα : α ≠ 0) :
    projRescaling P α * projRescaling P α⁻¹ = 1 := by
  rw [projRescaling_mul_projRescaling hP, mul_inv_cancel₀ hα, projRescaling_one]

/-- For any idempotent `P : Matrix n n R` over a field `R` and nonzero scalar `α ≠ 0`,
`projRescaling P α` is a unit. -/
theorem isUnit_projRescaling {P : Matrix n n R} (hP : P * P = P) {α : R} (hα : α ≠ 0) :
    IsUnit (projRescaling P α) :=
  ⟨⟨projRescaling P α, projRescaling P α⁻¹, projRescaling_mul_inv hP hα,
    projRescaling_inv_mul hP hα⟩, rfl⟩

/-- Exact inverse formula `(projRescaling P α)⁻¹ = projRescaling P α⁻¹` for any idempotent
`P : Matrix n n R` over a field `R` and nonzero `α ≠ 0`. -/
theorem inv_projRescaling {P : Matrix n n R} (hP : P * P = P) {α : R} (hα : α ≠ 0) :
    (projRescaling P α)⁻¹ = projRescaling P α⁻¹ :=
  Matrix.inv_eq_right_inv (projRescaling_mul_inv hP hα)

/-- Four-block projector expansion of the similarity rescaling
`(projRescaling P α)⁻¹ * A * projRescaling P α` for any idempotent `P : Matrix n n R` over a field
`R` and nonzero scalar `α ≠ 0`. -/
theorem projRescaling_inv_mul_mul_projRescaling {P : Matrix n n R} (hP : P * P = P) {α : R}
    (hα : α ≠ 0) (A : Matrix n n R) :
    (projRescaling P α)⁻¹ * A * projRescaling P α =
      P * A * P + α⁻¹ • (P * A * (1 - P)) + α • ((1 - P) * A * P) + (1 - P) * A * (1 - P) := by
  rw [inv_projRescaling hP hα, projRescaling_mul_mul_projRescaling, inv_mul_cancel₀ hα, one_smul]

end FieldRescaling

end ProjRescalingAlgebra

section ProjRescalingNorms

open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_mul_apply (A B : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp A B).symm

private lemma inner_proj_compl_eq_zero {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (hP : P * P = P) (x : EuclideanSpace 𝕜 n) :
    ⟪P.toEuclideanLin x, (1 - P).toEuclideanLin x⟫_𝕜 = 0 := by
  have hPQ : Pᴴ * (1 - P) = 0 := by
    rw [hH.eq, Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  calc ⟪P.toEuclideanLin x, (1 - P).toEuclideanLin x⟫_𝕜
      = ⟪x, LinearMap.adjoint P.toEuclideanLin ((1 - P).toEuclideanLin x)⟫_𝕜 :=
          (LinearMap.adjoint_inner_right P.toEuclideanLin x _).symm
    _ = ⟪x, Pᴴ.toEuclideanLin ((1 - P).toEuclideanLin x)⟫_𝕜 := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    _ = ⟪x, (Pᴴ * (1 - P)).toEuclideanLin x⟫_𝕜 := by rw [← toEuclideanLin_mul_apply]
    _ = 0 := by rw [hPQ, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- **Pythagorean decomposition for Hermitian idempotents**: for any Hermitian idempotent
`P : Matrix n n 𝕜` over `[RCLike 𝕜]` and every `x : EuclideanSpace 𝕜 n`,
`‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2`. -/
theorem norm_sq_eq_proj_add_compl {P : Matrix n n 𝕜} (hH : P.IsHermitian) (hP : P * P = P)
    (x : EuclideanSpace 𝕜 n) :
    ‖x‖ ^ 2 = ‖P.toEuclideanLin x‖ ^ 2 + ‖(1 - P).toEuclideanLin x‖ ^ 2 := by
  have hsum : P.toEuclideanLin x + (1 - P).toEuclideanLin x = x := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
    exact WithLp.ofLp_injective 2 (Matrix.one_mulVec x.ofLp)
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_proj_compl_eq_zero hH hP x)
  rw [hsum] at hsq
  simpa only [← sq] using hsq

/-- **Pythagorean norm identity for `projRescaling`**: for any Hermitian idempotent
`P : Matrix n n 𝕜` over `[RCLike 𝕜]`, scalar `α : 𝕜`, and vector `x : EuclideanSpace 𝕜 n`,
`‖(projRescaling P α) x‖ ^ 2 = ‖α‖ ^ 2 * ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2`. -/
theorem norm_projRescaling_sq_eq {P : Matrix n n 𝕜} (hH : P.IsHermitian) (hP : P * P = P)
    (α : 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖(projRescaling P α).toEuclideanLin x‖ ^ 2 =
      ‖α‖ ^ 2 * ‖P.toEuclideanLin x‖ ^ 2 + ‖(1 - P).toEuclideanLin x‖ ^ 2 := by
  have hact : (projRescaling P α).toEuclideanLin x =
      α • P.toEuclideanLin x + (1 - P).toEuclideanLin x := by
    rw [projRescaling_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have horth : ⟪α • P.toEuclideanLin x, (1 - P).toEuclideanLin x⟫_𝕜 = 0 := by
    rw [inner_smul_left, inner_proj_compl_eq_zero hH hP x, mul_zero]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hact]
  simpa only [← sq, norm_smul, mul_pow] using hsq

/-- Every Hermitian idempotent `P : Matrix n n 𝕜` has Euclidean operator norm at most `1`. -/
theorem opNorm_toEuclideanLin_proj_le_one {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (hP : P * P = P) : ‖LinearMap.toContinuousLinearMap P.toEuclideanLin‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [norm_sq_eq_proj_add_compl hH hP x]
  linarith [sq_nonneg ‖(1 - P).toEuclideanLin x‖]

/-- Every complementary Hermitian idempotent `1 - P` has Euclidean operator norm at most `1`. -/
theorem opNorm_toEuclideanLin_projCompl_le_one {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (hP : P * P = P) : ‖LinearMap.toContinuousLinearMap (1 - P).toEuclideanLin‖ ≤ 1 := by
  have hQ_H : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hH
  have hQ_idemp : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
  exact opNorm_toEuclideanLin_proj_le_one hQ_H hQ_idemp

/-- **Upper spectral norm bound for `projRescaling`**: for any Hermitian idempotent `P` and scalar
`α`, the Euclidean operator norm of `projRescaling P α` is at most `max ‖α‖ 1`. -/
theorem opNorm_toEuclideanLin_projRescaling_le {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (hP : P * P = P) (α : 𝕜) :
    ‖LinearMap.toContinuousLinearMap (projRescaling P α).toEuclideanLin‖ ≤ max ‖α‖ 1 := by
  have hM : 0 ≤ max ‖α‖ 1 := le_max_of_le_right zero_le_one
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
  change ‖(projRescaling P α).toEuclideanLin x‖ ^ 2 ≤ (max ‖α‖ 1 * ‖x‖) ^ 2
  rw [norm_projRescaling_sq_eq hH hP α x, mul_pow, norm_sq_eq_proj_add_compl hH hP x, mul_add]
  have hα_sq : ‖α‖ ^ 2 ≤ (max ‖α‖ 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg α) (le_max_left ‖α‖ 1) 2
  have h1_sq : (1 : ℝ) ≤ (max ‖α‖ 1) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (le_max_right ‖α‖ 1) 2
  exact add_le_add
    (mul_le_mul_of_nonneg_right hα_sq (sq_nonneg _))
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_sq (sq_nonneg _))

private lemma exists_nonzero_fixed_of_idemp {P : Matrix n n 𝕜} (hP : P * P = P) (hne : P ≠ 0) :
    ∃ v : EuclideanSpace 𝕜 n, v ≠ 0 ∧ P.toEuclideanLin v = v := by
  have hlin_ne : P.toEuclideanLin ≠ 0 := fun h0 ↦ hne <| by
    apply Matrix.toEuclideanLin.injective; rw [h0, map_zero]
  obtain ⟨x, hx⟩ : ∃ x, P.toEuclideanLin x ≠ 0 := by
    by_contra h; push Not at h; exact hlin_ne (LinearMap.ext h)
  exact ⟨P.toEuclideanLin x, hx, by rw [← toEuclideanLin_mul_apply, hP]⟩

/-- **Exact spectral norm of a nonzero Hermitian idempotent**: if `P ≠ 0` is a Hermitian idempotent
over `[RCLike 𝕜]`, then its Euclidean operator norm equals `1`. -/
theorem opNorm_toEuclideanLin_proj_eq_one {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (hP : P * P = P) (hne : P ≠ 0) :
    ‖LinearMap.toContinuousLinearMap P.toEuclideanLin‖ = 1 := by
  refine le_antisymm (opNorm_toEuclideanLin_proj_le_one hH hP) ?_
  obtain ⟨v, hv_ne, hv_fix⟩ := exists_nonzero_fixed_of_idemp hP hne
  have hle := (LinearMap.toContinuousLinearMap P.toEuclideanLin).le_opNorm v
  change ‖P.toEuclideanLin v‖ ≤ ‖LinearMap.toContinuousLinearMap P.toEuclideanLin‖ * ‖v‖ at hle
  rw [hv_fix] at hle
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hv_ne)).mp (by simpa only [mul_comm] using hle)

/-- **Exact spectral norm of `projRescaling`**: if `P` is a Hermitian idempotent with `P ≠ 0` and
`1 - P ≠ 0`, then the Euclidean operator norm of `projRescaling P α` equals `max ‖α‖ 1`. -/
theorem opNorm_toEuclideanLin_projRescaling_eq {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (hP : P * P = P) (hP0 : P ≠ 0) (hQ0 : 1 - P ≠ 0) (α : 𝕜) :
    ‖LinearMap.toContinuousLinearMap (projRescaling P α).toEuclideanLin‖ = max ‖α‖ 1 := by
  let T := LinearMap.toContinuousLinearMap (projRescaling P α).toEuclideanLin
  refine le_antisymm (opNorm_toEuclideanLin_projRescaling_le hH hP α) (max_le ?_ ?_)
  · obtain ⟨v, hv_ne, hv_fix⟩ := exists_nonzero_fixed_of_idemp hP hP0
    have hQv : (1 - P).toEuclideanLin v = 0 := by
      have h1v : (1 : Matrix n n 𝕜).toEuclideanLin v = v :=
        WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
      rw [map_sub, LinearMap.sub_apply, h1v, hv_fix, sub_self]
    have hTv : T v = α • v := by
      change (projRescaling P α).toEuclideanLin v = α • v
      rw [projRescaling_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hv_fix, hQv, add_zero]
    have hle := T.le_opNorm v
    rw [hTv, norm_smul] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv_ne)
  · have hQ_idemp : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
    obtain ⟨w, hw_ne, hw_fix⟩ := exists_nonzero_fixed_of_idemp hQ_idemp hQ0
    have hPw : P.toEuclideanLin w = 0 := by
      have h1w : (1 : Matrix n n 𝕜).toEuclideanLin w = w :=
        WithLp.ofLp_injective 2 (Matrix.one_mulVec w.ofLp)
      rw [map_sub, LinearMap.sub_apply, h1w] at hw_fix
      exact sub_eq_self.mp hw_fix
    have hTw : T w = w := by
      change (projRescaling P α).toEuclideanLin w = w
      rw [projRescaling_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hPw, smul_zero, zero_add, hw_fix]
    have hle := T.le_opNorm w
    rw [hTw] at hle
    exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hw_ne)).mp
      (by simpa only [mul_comm] using hle)

/-- **Exact Euclidean condition number of `projRescaling`**: for a nontrivial Hermitian idempotent
`P` (`P ≠ 0`, `1 - P ≠ 0`) and nonzero scalar `α ≠ 0`,
`(projRescaling P α).l2CondNumber = max ‖α‖ ‖α‖⁻¹`. -/
theorem l2CondNumber_projRescaling_eq {P : Matrix n n 𝕜} (hH : P.IsHermitian) (hP : P * P = P)
    (hP0 : P ≠ 0) (hQ0 : 1 - P ≠ 0) {α : 𝕜} (hα : α ≠ 0) :
    (projRescaling P α).l2CondNumber = max ‖α‖ ‖α‖⁻¹ := by
  have hnorm : ∀ β : 𝕜, ‖projRescaling P β‖ = max ‖β‖ 1 := fun β ↦ by
    rw [Matrix.l2_opNorm_def]
    exact opNorm_toEuclideanLin_projRescaling_eq hH hP hP0 hQ0 β
  rw [Matrix.l2CondNumber_def, inv_projRescaling hP hα, hnorm α, hnorm α⁻¹, norm_inv]
  have hr_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rcases le_total ‖α‖ 1 with hle | hge
  · have hinv_ge : 1 ≤ ‖α‖⁻¹ := (one_le_inv₀ hr_pos).mpr hle
    rw [max_eq_right hle, max_eq_left hinv_ge, one_mul, max_eq_right (hle.trans hinv_ge)]
  · have hinv_le : ‖α‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    rw [max_eq_left hge, max_eq_right hinv_le, mul_one, max_eq_left (hinv_le.trans hge)]

/-- **Low-frequency imaginary-frequency rescaling condition number**: for a nontrivial Hermitian
idempotent `P : Matrix n n ℂ` (`P ≠ 0`, `1 - P ≠ 0`) and positive real parameters `c, d, ω` with
`0 < ω ≤ c / d`, the rescaling by `α = Complex.I * ω * c⁻¹ * d` has exact Euclidean condition
number `(ω * c⁻¹ * d)⁻¹`. -/
theorem l2CondNumber_projRescaling_imag_freq {P : Matrix n n ℂ} (hH : P.IsHermitian)
    (hP : P * P = P) (hP0 : P ≠ 0) (hQ0 : 1 - P ≠ 0) {c d ω : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hω : 0 < ω) (hω_le : ω ≤ c / d) :
    (projRescaling P (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))).l2CondNumber =
      (ω * c⁻¹ * d)⁻¹ := by
  let α : ℂ := Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ)
  have hnorm_α : ‖α‖ = ω * c⁻¹ * d := by
    simp only [α, norm_mul, norm_inv, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω, abs_of_pos hc, abs_of_pos hd, one_mul]
  have hpos : 0 < ω * c⁻¹ * d := mul_pos (mul_pos hω (inv_pos.mpr hc)) hd
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (hnorm_α.trans_ne hpos.ne')
  have hle_one : ω * c⁻¹ * d ≤ 1 := by
    have h1 : ω * d ≤ c := (le_div_iff₀ hd).mp hω_le
    calc ω * c⁻¹ * d = (ω * d) * c⁻¹ := by ring
      _ ≤ c * c⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hc.le)
      _ = 1 := mul_inv_cancel₀ hc.ne'
  have hge_one : 1 ≤ (ω * c⁻¹ * d)⁻¹ := (one_le_inv₀ hpos).mpr hle_one
  rw [l2CondNumber_projRescaling_eq hH hP hP0 hQ0 hα_ne, hnorm_α,
    max_eq_right (hle_one.trans hge_one)]

end ProjRescalingNorms

end BoundaryElement
