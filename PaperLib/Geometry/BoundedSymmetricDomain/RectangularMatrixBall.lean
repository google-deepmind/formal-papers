module

public import PaperLib.Geometry.BoundedSymmetricDomain.JordanTriple
public import PaperLib.Geometry.BoundedSymmetricDomain.SesquiPolynomial

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.Deriv.Second
/-!
# Rectangular Matrix Ball Bounded Symmetric Domain Model
Classical Type $\mathrm{I}_{p,q}$ contractive matrix ball `Complex.matrixBall p q` on
`EuclideanSpace ℂ (Fin p × Fin q)` (`Matrix (Fin p) (Fin q) ℂ` via `Complex.toMatrix p q`), Jordan
triple `Complex.matrixJordanTriple p q`, generic norm `Complex.matrixGenericNorm p q`, Kähler
potential `Complex.matrixPotential p q`, rank bound `min p q`, frame generic norm, and Peirce spin.

## Main declarations
* `Complex.toMatrix`, `Complex.matrixJordanTriple`: Frobenius matrix isomorphism and Jordan triple.
* `Complex.matrixGenericNorm`, `Complex.det_matrixJordanTriple_bergmanOp`,
  `Complex.isSesquiPolynomial_matrixGenericNorm`: generic norm, Bergman determinant, sesqui-form.
* `Complex.matrixBall`, `Complex.matrixPotential`, `Complex.leviForm_matrixPotential_zero`:
  contractive ball, defect/operator equivalences, convexity, witnesses, potential, origin Levi form.
* `Complex.isUnitTripotent_matrixJordanTriple_iff`, `Complex.matrix_tripotent_rank_le_min`,
  `Complex.matrixGenericNorm_sum_isUnitTripotent`, `Complex.exists_matrixJordanTriple_spin_element`.
-/
public section
open Filter Function Metric Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Topology
namespace Complex
open Matrix (conjTranspose_mul conjTranspose_conjTranspose conjTranspose_sub conjTranspose_add
  conjTranspose_smul conjTranspose_one conjTranspose_sum conjTranspose_apply det_conjTranspose
  det_mul det_one det_diagonal det_one_sub_mul_comm det_fin_one trace_mul_comm trace_sub trace_add
  trace_one trace_zero trace_sum isHermitian_one isHermitian_mul_conjTranspose_self
  isHermitian_conjTranspose_mul_self sub_mulVec one_mulVec mulVec_mulVec star_mulVec
  dotProduct_mulVec toLpLin_apply)
/-! ### Part 1: Rectangular Matrix Carrier and Positive Hermitian Jordan Triple -/
section CarrierAndJordanTriple
local notation "Euc" => EuclideanSpace ℂ
/-- Canonical `ℂ`-linear equivalence between `EuclideanSpace ℂ (Fin p × Fin q)` and
`Matrix (Fin p) (Fin q) ℂ`. -/
noncomputable def toMatrix (p q : ℕ) :
    EuclideanSpace ℂ (Fin p × Fin q) ≃ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ where
  toFun Z := Matrix.of fun i j ↦ Z.ofLp (i, j); invFun M := WithLp.toLp 2 fun x ↦ M x.1 x.2
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  left_inv _ := by ext ⟨i, j⟩; simp
  right_inv _ := by ext i j; simp

@[simp, grind =] theorem toMatrix_apply (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q))
    (i : Fin p) (j : Fin q) : toMatrix p q Z i j = Z.ofLp (i, j) := by rfl

@[simp, grind =] theorem ofLp_toMatrix_symm (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ)
    (x : Fin p × Fin q) : ((toMatrix p q).symm M).ofLp x = M x.1 x.2 := by rfl

/-- Left-inverse identity `(toMatrix p q).symm (toMatrix p q Z) = Z`. -/
theorem toMatrix_symm_toMatrix (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    (toMatrix p q).symm (toMatrix p q Z) = Z := (toMatrix p q).symm_apply_apply Z

/-- Right-inverse identity `toMatrix p q ((toMatrix p q).symm M) = M`. -/
theorem toMatrix_toMatrix_symm (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) :
    toMatrix p q ((toMatrix p q).symm M) = M := (toMatrix p q).apply_symm_apply M

/-- Frobenius inner product formula `⟪A, B⟫_ℂ = ((toMatrix p q A)ᴴ * toMatrix p q B).trace`. -/
theorem inner_eq_trace_conjTranspose_mul_toMatrix (p q : ℕ)
    (A B : EuclideanSpace ℂ (Fin p × Fin q)) :
    inner ℂ A B = ((toMatrix p q A)ᴴ * toMatrix p q B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    conjTranspose_apply, toMatrix_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Squared Frobenius norm as the trace of `(toMatrix p q Z)ᴴ * toMatrix p q Z`. -/
@[simp] theorem trace_conjTranspose_mul_toMatrix_self (p q : ℕ)
    (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    ((toMatrix p q Z)ᴴ * toMatrix p q Z).trace = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_eq_trace_conjTranspose_mul_toMatrix, inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Squared Frobenius norm as the trace of `toMatrix p q Z * (toMatrix p q Z)ᴴ`. -/
@[simp] theorem trace_toMatrix_mul_conjTranspose_self (p q : ℕ)
    (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    (toMatrix p q Z * (toMatrix p q Z)ᴴ).trace = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_comm, trace_conjTranspose_mul_toMatrix_self]

private lemma re_trace_conjTranspose_mul_self {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℂ) :
    (Mᴴ * M).trace.re = ∑ j : Fin s, ∑ i : Fin r, ‖M i j‖ ^ 2 := by
  have htr : (Mᴴ * M).trace = ∑ j : Fin s, ∑ i : Fin r, ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [htr, Complex.re_sum]; simp only [Complex.re_sum, Complex.ofReal_re]

private lemma eq_zero_of_re_trace_conjTranspose_mul_self_eq_zero {r s : ℕ}
    {M : Matrix (Fin r) (Fin s) ℂ} (h : (Mᴴ * M).trace.re = 0) : M = 0 := by
  rw [re_trace_conjTranspose_mul_self] at h; ext i j
  exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        h j (Finset.mem_univ j)) i (Finset.mem_univ i)

private def mkRectTripleMap {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : E → E → E → E)
    (ha₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hs₁ : ∀ (c : ℂ) u v w, f (c • u) v w = c • f u v w)
    (ha₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hs₂ : ∀ (c : ℂ) u v w, f u (c • v) w = starRingEnd ℂ c • f u v w)
    (ha₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hs₃ : ∀ (c : ℂ) u v w, f u v (c • w) = c • f u v w) : E →ₗ[ℂ] E →ₗ⋆[ℂ] E →ₗ[ℂ] E where
  toFun u :=
    { toFun := fun v ↦ { toFun := fun w ↦ f u v w, map_add' := ha₃ u v, map_smul' := (hs₃ · u v) }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun w ↦ ha₂ u v₁ v₂ w
      map_smul' := fun c v ↦ LinearMap.ext fun w ↦ hs₂ c u v w }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ha₁ u₁ u₂ v w
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ hs₁ c u v w

@[simp] private lemma mkRectTripleMap_apply {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (f : E → E → E → E) (ha₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (hs₁ : ∀ (c : ℂ) u v w, f (c • u) v w = c • f u v w)
    (ha₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (hs₂ : ∀ (c : ℂ) u v w, f u (c • v) w = starRingEnd ℂ c • f u v w)
    (ha₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (hs₃ : ∀ (c : ℂ) u v w, f u v (c • w) = c • f u v w) (u v w : E) :
    mkRectTripleMap f ha₁ hs₁ ha₂ hs₂ ha₃ hs₃ u v w = f u v w := rfl

/-- The classical Type $\mathrm{I}_{p,q}$ positive Hermitian Jordan triple on
`EuclideanSpace ℂ (Fin p × Fin q)` with `M({A, B, C}) = M(A) M(B)ᴴ M(C) + M(C) M(B)ᴴ M(A)`. -/
noncomputable def matrixJordanTriple (p q : ℕ) :
    HermitianJordanTriple (EuclideanSpace ℂ (Fin p × Fin q)) where
  triple := mkRectTripleMap
    (fun A B C ↦ (toMatrix p q).symm (toMatrix p q A * (toMatrix p q B)ᴴ * toMatrix p q C +
      toMatrix p q C * (toMatrix p q B)ᴴ * toMatrix p q A))
    (fun _ _ _ _ ↦ (toMatrix p q).injective <| by
      simp only [map_add, toMatrix_toMatrix_symm, Matrix.add_mul, Matrix.mul_add]; abel)
    (fun _ _ _ _ ↦ (toMatrix p q).injective <| by
      simp [smul_add, Matrix.smul_mul, Matrix.mul_smul])
    (fun _ _ _ _ ↦ (toMatrix p q).injective <| by
      simp only [map_add, conjTranspose_add, toMatrix_toMatrix_symm, Matrix.add_mul,
        Matrix.mul_add]; abel)
    (fun _ _ _ _ ↦ (toMatrix p q).injective <| by
      simp [conjTranspose_smul, smul_add, Matrix.smul_mul, Matrix.mul_smul])
    (fun _ _ _ _ ↦ (toMatrix p q).injective <| by
      simp only [map_add, toMatrix_toMatrix_symm, Matrix.add_mul, Matrix.mul_add]; abel)
    (fun _ _ _ _ ↦ (toMatrix p q).injective <| by
      simp [smul_add, Matrix.smul_mul, Matrix.mul_smul])
  triple_symm _ _ _ := by simp only [mkRectTripleMap_apply, add_comm]
  jordan_triple_id U V X Y Z := by
    simp only [mkRectTripleMap_apply, LinearEquiv.apply_symm_apply, ← map_sub, ← map_add]; congr 1
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]; abel
  inner_triple_left U V X Y := by
    simp only [mkRectTripleMap_apply, inner_eq_trace_conjTranspose_mul_toMatrix,
      LinearEquiv.apply_symm_apply, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.mul_assoc]
    congr 1
    simpa only [Matrix.mul_assoc] using trace_mul_comm ((toMatrix p q U)ᴴ * toMatrix p q V)
      ((toMatrix p q X)ᴴ * toMatrix p q Y)
  re_inner_triple_self_nonneg U X := by
    simp only [mkRectTripleMap_apply, inner_eq_trace_conjTranspose_mul_toMatrix,
      LinearEquiv.apply_symm_apply, Matrix.mul_add, trace_add, Complex.add_re]
    set u := toMatrix p q U; set x := toMatrix p q X
    have h1 : (xᴴ * (u * uᴴ * x)).trace = ((uᴴ * x)ᴴ * (uᴴ * x)).trace := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have h2 : (xᴴ * (x * uᴴ * u)).trace = ((x * uᴴ)ᴴ * (x * uᴴ)).trace := by
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
        trace_mul_comm (xᴴ * x * uᴴ) u
    rw [h1, h2, re_trace_conjTranspose_mul_self, re_trace_conjTranspose_mul_self]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  triple_self_eq_zero U hU := by
    let u := toMatrix p q U; let M : Matrix (Fin q) (Fin q) ℂ := uᴴ * u
    have hmat : u * uᴴ * u + u * uᴴ * u = 0 := by
      simpa only [u, mkRectTripleMap_apply, LinearEquiv.apply_symm_apply, map_zero] using
        congrArg (toMatrix p q) hU
    have htwo : (Mᴴ * M + Mᴴ * M).trace.re = 0 := by
      have heq : Mᴴ * M + Mᴴ * M = uᴴ * (u * uᴴ * u + u * uᴴ * u) := by
        simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
          Matrix.mul_assoc]
      rw [heq, hmat, Matrix.mul_zero, trace_zero, Complex.zero_re]
    rw [trace_add, Complex.add_re] at htwo
    have hM0 : M = 0 := eq_zero_of_re_trace_conjTranspose_mul_self_eq_zero (by linarith)
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [inner_eq_trace_conjTranspose_mul_toMatrix]; change M.trace = 0; rw [hM0, trace_zero]

/-- Matrix-level formula for `(matrixJordanTriple p q).triple A B C`. -/
@[simp] theorem toMatrix_matrixJordanTriple_triple (p q : ℕ)
    (A B C : EuclideanSpace ℂ (Fin p × Fin q)) :
    toMatrix p q ((matrixJordanTriple p q).triple A B C) =
      toMatrix p q A * (toMatrix p q B)ᴴ * toMatrix p q C +
        toMatrix p q C * (toMatrix p q B)ᴴ * toMatrix p q A := (toMatrix p q).apply_symm_apply _

/-- Unfolding formula for `(matrixJordanTriple p q).triple A B C`. -/
theorem matrixJordanTriple_triple_def (p q : ℕ) (A B C : EuclideanSpace ℂ (Fin p × Fin q)) :
    (matrixJordanTriple p q).triple A B C = (toMatrix p q).symm
      (toMatrix p q A * (toMatrix p q B)ᴴ * toMatrix p q C +
        toMatrix p q C * (toMatrix p q B)ᴴ * toMatrix p q A) := by rfl

@[simp, grind =] theorem matrixJordanTriple_triple_apply (p q : ℕ)
    (A B C : EuclideanSpace ℂ (Fin p × Fin q)) (x : Fin p × Fin q) :
    ((matrixJordanTriple p q).triple A B C).ofLp x =
      ∑ k : Fin p, ∑ l : Fin q, (A.ofLp (x.1, l) * star (B.ofLp (k, l)) * C.ofLp (k, x.2) +
        C.ofLp (x.1, l) * star (B.ofLp (k, l)) * A.ofLp (k, x.2)) := by
  rw [matrixJordanTriple_triple_def, ofLp_toMatrix_symm]
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, toMatrix_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]

/-- Matrix-level formula for the Bergman operator `B(X, Y) Z = (1 - X Yᴴ) * Z * (1 - Yᴴ X)`. -/
theorem toMatrix_matrixJordanTriple_bergmanOp (p q : ℕ) (X Y Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    toMatrix p q ((matrixJordanTriple p q).bergmanOp X Y Z) =
      (1 - toMatrix p q X * (toMatrix p q Y)ᴴ) * toMatrix p q Z *
        (1 - (toMatrix p q Y)ᴴ * toMatrix p q X) := by
  have hquad (U V : Euc (Fin p × Fin q)) : toMatrix p q ((matrixJordanTriple p q).quadOp U V) =
      toMatrix p q U * (toMatrix p q V)ᴴ * toMatrix p q U := by
    rw [HermitianJordanTriple.quadOp_apply, map_smul, toMatrix_matrixJordanTriple_triple,
      ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [HermitianJordanTriple.bergmanOp_apply, HermitianJordanTriple.boxOp_apply, map_add, map_sub,
    toMatrix_matrixJordanTriple_triple, hquad, hquad]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel

private def mulLeftRightLin {p q : ℕ} (P : Matrix (Fin p) (Fin p) ℂ)
    (Q : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ where
  toFun U := P * U * Q; map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.smul_mul, Matrix.mul_smul]

private lemma det_mulLeft_mulRight {p q : ℕ} (P : Matrix (Fin p) (Fin p) ℂ)
    (Q : Matrix (Fin q) (Fin q) ℂ) :
    LinearMap.det (mulLeftRightLin P Q) = P.det ^ q * Q.det ^ p := by
  let L₁ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ :=
    { toFun := (P * ·), map_add' := Matrix.mul_add P,
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
  let L₂ : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ :=
    { toFun := (· * Q), map_add' := fun U V ↦ Matrix.add_mul U V Q,
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul] }
  have hcomp : mulLeftRightLin P Q = L₂.comp L₁ := by
    ext M i j; simp [mulLeftRightLin, L₁, L₂, Matrix.mul_assoc]
  rw [hcomp, LinearMap.det_comp, mul_comm]; congr 1
  · let colEquiv : Matrix (Fin p) (Fin q) ℂ ≃ₗ[ℂ] (Fin q → Fin p → ℂ) :=
      (Matrix.transposeLinearEquiv (Fin p) (Fin q) ℂ ℂ).trans (Matrix.ofLinearEquiv ℂ).symm
    rw [← LinearMap.det_conj L₁ colEquiv]
    have hpi : colEquiv.toLinearMap.comp (L₁.comp colEquiv.symm.toLinearMap) =
        LinearMap.pi fun j : Fin q ↦ P.mulVecLin.comp (LinearMap.proj j) := by
      ext j i c b; simp [colEquiv, L₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    change (colEquiv.toLinearMap.comp (L₁.comp colEquiv.symm.toLinearMap)).det = _
    rw [hpi, LinearMap.det_pi, Matrix.det_mulVecLin, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · let rowEquiv : Matrix (Fin p) (Fin q) ℂ ≃ₗ[ℂ] (Fin p → Fin q → ℂ) :=
      (Matrix.ofLinearEquiv ℂ).symm
    rw [← LinearMap.det_conj L₂ rowEquiv]
    have hpi : rowEquiv.toLinearMap.comp (L₂.comp rowEquiv.symm.toLinearMap) =
        LinearMap.pi fun i : Fin p ↦ Qᵀ.mulVecLin.comp (LinearMap.proj i) := by
      ext i j r b; simp [rowEquiv, L₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm]
    change (rowEquiv.toLinearMap.comp (L₂.comp rowEquiv.symm.toLinearMap)).det = _
    rw [hpi, LinearMap.det_pi, Matrix.det_mulVecLin, Matrix.det_transpose, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
end CarrierAndJordanTriple
/-! ### Part 2: Generic Norm, Contractive Matrix Ball, and Kähler Potential -/
section GenericNormAndBall
local notation "Euc" => EuclideanSpace ℂ
local notation "LF" => TauCeti.leviForm
/-- Generic norm `N(Z, W) = det(1 - Z Wᴴ)` on `EuclideanSpace ℂ (Fin p × Fin q)`. -/
noncomputable def matrixGenericNorm (p q : ℕ) (Z W : EuclideanSpace ℂ (Fin p × Fin q)) : ℂ :=
  (1 - toMatrix p q Z * (toMatrix p q W)ᴴ).det

/-- Definitional unfolding of `Complex.matrixGenericNorm`. -/
theorem matrixGenericNorm_def (p q : ℕ) (Z W : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixGenericNorm p q Z W = (1 - toMatrix p q Z * (toMatrix p q W)ᴴ).det := by rfl

/-- Sylvester determinant symmetry `matrixGenericNorm p q Z W = det(1 - Wᴴ Z)`. -/
theorem matrixGenericNorm_eq_det_one_sub_conjTranspose_mul (p q : ℕ)
    (Z W : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixGenericNorm p q Z W = (1 - (toMatrix p q W)ᴴ * toMatrix p q Z).det :=
  det_one_sub_mul_comm (toMatrix p q Z) (toMatrix p q W)ᴴ

/-- Determinant of the Bergman operator: `det B(X, Y) = N(X, Y) ^ (p + q)`. -/
theorem det_matrixJordanTriple_bergmanOp (p q : ℕ) (X Y : EuclideanSpace ℂ (Fin p × Fin q)) :
    LinearMap.det ((matrixJordanTriple p q).bergmanOp X Y) =
      matrixGenericNorm p q X Y ^ (p + q) := by
  rw [← LinearMap.det_conj ((matrixJordanTriple p q).bergmanOp X Y) (toMatrix p q)]
  have hconj : (toMatrix p q).toLinearMap.comp
      (((matrixJordanTriple p q).bergmanOp X Y).comp (toMatrix p q).symm.toLinearMap) =
      mulLeftRightLin (1 - toMatrix p q X * (toMatrix p q Y)ᴴ)
        (1 - (toMatrix p q Y)ᴴ * toMatrix p q X) := LinearMap.ext fun M ↦ by
    simpa [mulLeftRightLin, toMatrix_toMatrix_symm] using
      toMatrix_matrixJordanTriple_bergmanOp p q X Y ((toMatrix p q).symm M)
  rw [hconj, det_mulLeft_mulRight, ← matrixGenericNorm_def,
    ← matrixGenericNorm_eq_det_one_sub_conjTranspose_mul, ← pow_add, add_comm]

@[simp] theorem matrixGenericNorm_zero_right (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixGenericNorm p q Z 0 = 1 := by simp [matrixGenericNorm_def]

@[simp] theorem matrixGenericNorm_zero_left (p q : ℕ) (W : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixGenericNorm p q 0 W = 1 := by simp [matrixGenericNorm_def]

/-- Hermitian symmetry `matrixGenericNorm p q W Z = conj (matrixGenericNorm p q Z W)`. -/
theorem matrixGenericNorm_conj_symm (p q : ℕ) (Z W : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixGenericNorm p q W Z = starRingEnd ℂ (matrixGenericNorm p q Z W) := by
  rw [matrixGenericNorm_def, matrixGenericNorm_def, ← Complex.star_def, ← det_conjTranspose,
    conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Evenness of the diagonal generic norm under negation. -/
@[simp] theorem matrixGenericNorm_neg (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixGenericNorm p q (-Z) (-Z) = matrixGenericNorm p q Z Z := by simp [matrixGenericNorm_def]

private def HasSepRank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → E → ℂ) : Prop :=
  ∃ (R : ℕ) (a b : Fin R → E → ℂ), (∀ r, Differentiable ℂ (a r)) ∧ (∀ r, Differentiable ℂ (b r)) ∧
    ∀ z ξ : E, F z ξ = ∑ r, a r z * starRingEnd ℂ (b r ξ)

private lemma hasSepRank_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) :
    HasSepRank (fun _ _ : E ↦ c) :=
  ⟨1, fun _ _ ↦ c, fun _ _ ↦ 1, fun _ ↦ differentiable_const c, fun _ ↦ differentiable_const 1,
    fun _ _ ↦ by simp⟩

private lemma hasSepRank_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F₁ F₂ : E → E → ℂ} (h₁ : HasSepRank F₁) (h₂ : HasSepRank F₂) :
    HasSepRank (fun z ξ ↦ F₁ z ξ + F₂ z ξ) := by
  obtain ⟨R₁, a₁, b₁, ha₁, hb₁, hs₁⟩ := h₁; obtain ⟨R₂, a₂, b₂, ha₂, hb₂, hs₂⟩ := h₂
  let e : Fin R₁ ⊕ Fin R₂ ≃ Fin (R₁ + R₂) := finSumFinEquiv
  refine ⟨R₁ + R₂, fun r ↦ Sum.elim a₁ a₂ (e.symm r), fun r ↦ Sum.elim b₁ b₂ (e.symm r),
    fun r ↦ ?_, fun r ↦ ?_, fun z ξ ↦ ?_⟩
  · dsimp only; rcases e.symm r with i | j <;> [exact ha₁ i; exact ha₂ j]
  · dsimp only; rcases e.symm r with i | j <;> [exact hb₁ i; exact hb₂ j]
  · dsimp only; rw [hs₁ z ξ, hs₂ z ξ, ← e.sum_comp]; simp [Fintype.sum_sum_type]

private lemma hasSepRank_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F₁ F₂ : E → E → ℂ} (h₁ : HasSepRank F₁) (h₂ : HasSepRank F₂) :
    HasSepRank (fun z ξ ↦ F₁ z ξ * F₂ z ξ) := by
  obtain ⟨R₁, a₁, b₁, ha₁, hb₁, hs₁⟩ := h₁; obtain ⟨R₂, a₂, b₂, ha₂, hb₂, hs₂⟩ := h₂
  let e : Fin R₁ × Fin R₂ ≃ Fin (R₁ * R₂) := finProdFinEquiv
  refine ⟨R₁ * R₂, fun r z ↦ a₁ (e.symm r).1 z * a₂ (e.symm r).2 z,
    fun r ξ ↦ b₁ (e.symm r).1 ξ * b₂ (e.symm r).2 ξ,
    fun _ ↦ (ha₁ _).mul (ha₂ _), fun _ ↦ (hb₁ _).mul (hb₂ _), fun z ξ ↦ ?_⟩
  dsimp only; rw [hs₁ z ξ, hs₂ z ξ, ← e.sum_comp]
  simp only [Equiv.symm_apply_apply, map_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasSepRank_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {F : ι → E → E → ℂ} (hF : ∀ i ∈ s, HasSepRank (F i)) :
    HasSepRank (fun z ξ ↦ ∑ i ∈ s, F i z ξ) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using hasSepRank_const 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]; exact hasSepRank_add (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma hasSepRank_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {F : ι → E → E → ℂ} (hF : ∀ i ∈ s, HasSepRank (F i)) :
    HasSepRank (fun z ξ ↦ ∏ i ∈ s, F i z ξ) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using hasSepRank_const 1
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]; exact hasSepRank_mul (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- The rectangular matrix generic norm `matrixGenericNorm p q` is a normalized Hermitian
sesqui-polynomial on `EuclideanSpace ℂ (Fin p × Fin q)`. -/
theorem isSesquiPolynomial_matrixGenericNorm (p q : ℕ) :
    IsSesquiPolynomial (matrixGenericNorm p q) := by
  let pr (x : Fin p × Fin q) : Euc (Fin p × Fin q) →L[ℂ] ℂ := EuclideanSpace.proj x
  let matDiff (Z W : Euc (Fin p × Fin q)) := 1 - toMatrix p q Z * (toMatrix p q W)ᴴ
  have hentry (i j : Fin p) : HasSepRank (fun Z W ↦ matDiff Z W i j) := by
    have heq : (fun Z W ↦ matDiff Z W i j) = fun Z W ↦ (1 : Matrix (Fin p) (Fin p) ℂ) i j +
        ∑ k : Fin q, (-pr (i, k) Z) * starRingEnd ℂ (pr (j, k) W) := by
      ext Z W; dsimp only [matDiff, pr]
      rw [Matrix.sub_apply, Matrix.mul_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [conjTranspose_apply, toMatrix_apply, EuclideanSpace.coe_proj, Complex.star_def,
        neg_mul]
    rw [heq]; refine hasSepRank_add (hasSepRank_const _) (hasSepRank_sum Finset.univ fun k _ ↦ ?_)
    exact ⟨1, fun _ Z ↦ -pr (i, k) Z, fun _ W ↦ pr (j, k) W, fun _ ↦ (pr (i, k)).differentiable.neg,
      fun _ ↦ (pr (j, k)).differentiable, fun _ _ ↦ by simp⟩
  have hdet : HasSepRank (matrixGenericNorm p q) := by
    have heq : matrixGenericNorm p q = fun Z W ↦
        ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, matDiff Z W (σ i) i := by
      ext Z W
      rw [matrixGenericNorm_def, show 1 - toMatrix p q Z * (toMatrix p q W)ᴴ = matDiff Z W from rfl,
        Matrix.det_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [heq]; exact hasSepRank_sum Finset.univ fun σ _ ↦
      hasSepRank_mul (hasSepRank_const _) (hasSepRank_prod Finset.univ fun i _ ↦ hentry (σ i) i)
  obtain ⟨R, a, b, ha, hb, hsum⟩ := hdet; let e : Fin R ⊕ Fin R ≃ Fin (R + R) := finSumFinEquiv
  rw [isSesquiPolynomial_iff]
  refine ⟨matrixGenericNorm_zero_right p q, matrixGenericNorm_zero_left p q,
    matrixGenericNorm_conj_symm p q, R + R,
    fun β ↦ Sum.elim (fun _ ↦ (4 : ℝ)⁻¹) (fun _ ↦ -(4 : ℝ)⁻¹) (e.symm β),
    fun β ↦ Sum.elim (fun r z ↦ a r z + b r z) (fun r z ↦ a r z - b r z) (e.symm β),
    fun β ↦ ?_, fun Z W ↦ ?_⟩
  · dsimp only; rcases e.symm β with r | r <;> [exact (ha r).add (hb r); exact (ha r).sub (hb r)]
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ofReal_inv,
      ofReal_neg, ofReal_ofNat, map_add, map_sub, ← Finset.sum_add_distrib]
    have hpol (r : Fin R) : (4 : ℂ)⁻¹ * (a r Z + b r Z) * (conj (a r W) + conj (b r W)) +
        -(4 : ℂ)⁻¹ * (a r Z - b r Z) * (conj (a r W) - conj (b r W)) =
        (2 : ℂ)⁻¹ * (a r Z * conj (b r W) + b r Z * conj (a r W)) := by ring
    simp_rw [hpol, ← Finset.mul_sum, Finset.sum_add_distrib, ← hsum Z W]
    have hconj : (∑ r : Fin R, b r Z * conj (a r W)) = matrixGenericNorm p q Z W := by
      calc (∑ r : Fin R, b r Z * conj (a r W))
          = conj (∑ r : Fin R, a r W * conj (b r Z)) := by simp [map_sum, mul_comm]
        _ = conj (matrixGenericNorm p q W Z) := by rw [hsum W Z]
        _ = matrixGenericNorm p q Z W := by
            rw [matrixGenericNorm_conj_symm, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hconj]; ring

/-- The contractive rectangular matrix ball
`D^I_{p, q} = {Z | (1 - toMatrix p q Z * (toMatrix p q Z)ᴴ).PosDef}`. -/
def matrixBall (p q : ℕ) : Set (EuclideanSpace ℂ (Fin p × Fin q)) :=
  {Z | (1 - toMatrix p q Z * (toMatrix p q Z)ᴴ).PosDef}

/-- Definitional unfolding of `Complex.matrixBall`. -/
theorem matrixBall_def (p q : ℕ) :
    matrixBall p q = {Z | (1 - toMatrix p q Z * (toMatrix p q Z)ᴴ).PosDef} := by rfl

@[simp, grind =] theorem mem_matrixBall_iff {p q : ℕ} {Z : EuclideanSpace ℂ (Fin p × Fin q)} :
    Z ∈ matrixBall p q ↔ (1 - toMatrix p q Z * (toMatrix p q Z)ᴴ).PosDef := by rfl

/-- The origin `0` belongs to `matrixBall p q` for all `p, q : ℕ`. -/
theorem zero_mem_matrixBall (p q : ℕ) :
    (0 : EuclideanSpace ℂ (Fin p × Fin q)) ∈ matrixBall p q := by simp [Matrix.PosDef.one]

private lemma norm_sq_sub_toEuclideanLin_sq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    (x : Euc (Fin q)) :
    ‖x‖ ^ 2 - ‖M.toEuclideanLin x‖ ^ 2 = (star x.ofLp ⬝ᵥ ((1 - Mᴴ * M) *ᵥ x.ofLp)).re := by
  have hid : ‖x‖ ^ 2 = (star x.ofLp ⬝ᵥ x.ofLp).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]; rfl
  have hMx : ‖M.toEuclideanLin x‖ ^ 2 = (star x.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ x.ofLp)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (M.toEuclideanLin x),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [toLpLin_apply, star_mulVec, dotProduct_mulVec]
  rw [hid, hMx, sub_mulVec, one_mulVec, dotProduct_sub, sub_re]

private lemma posDef_one_sub_conjTranspose_mul_iff {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    (1 - Mᴴ * M).PosDef ↔ ∀ x : Euc (Fin q), x ≠ 0 → ‖M.toEuclideanLin x‖ < ‖x‖ := by
  have hH : (1 - Mᴴ * M).IsHermitian := isHermitian_one.sub (isHermitian_conjTranspose_mul_self M)
  refine ⟨fun hpos x hx ↦ ?_, fun hlt ↦ Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_⟩
  · have hre : 0 < ‖x‖ ^ 2 - ‖M.toEuclideanLin x‖ ^ 2 := by
      rw [norm_sq_sub_toEuclideanLin_sq]
      exact hpos.re_dotProduct_pos fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
    by_contra hge; push Not at hge; nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x]
  · let x : Euc (Fin q) := WithLp.toLp 2 v
    have hlt_x := hlt x fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hre : 0 < (star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v)).re := by
      rw [← norm_sq_sub_toEuclideanLin_sq M x]
      nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x]
    have him : (star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v)).im = 0 :=
      conj_eq_iff_im.mp (by simpa [Complex.star_def] using hH.star_dotProduct_mulVec_comm v v)
    exact RCLike.pos_iff.mpr ⟨hre, him⟩

private lemma forall_norm_toEuclideanLin_lt_comm {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    (h : ∀ x : Euc (Fin q), x ≠ 0 → ‖M.toEuclideanLin x‖ < ‖x‖) :
    ∀ y : Euc (Fin p), y ≠ 0 → ‖Mᴴ.toEuclideanLin y‖ < ‖y‖ := by
  intro y hy; have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy; let x := Mᴴ.toEuclideanLin y
  rcases eq_or_ne x 0 with hx0 | hx
  · simpa [x, hx0] using hy_pos
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hadj : inner ℂ x (Mᴴ.toEuclideanLin y) = inner ℂ (M.toEuclideanLin x) y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm _ (star _)]
      simp only [toLpLin_apply, star_mulVec, dotProduct_mulVec]; exact dotProduct_comm _ _
    have hsq : ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ * ‖y‖ :=
      calc ‖x‖ ^ 2 = (inner ℂ x x).re := (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
        _ = (inner ℂ (M.toEuclideanLin x) y).re := by rw [← hadj]
        _ ≤ ‖inner ℂ (M.toEuclideanLin x) y‖ := re_le_norm _
        _ ≤ ‖M.toEuclideanLin x‖ * ‖y‖ := norm_inner_le_norm _ _
    nlinarith [mul_lt_mul_of_pos_right (h x hx) hy_pos]

/-- Strict operator-contraction characterization of `matrixBall p q` on nonzero vectors. -/
theorem mem_matrixBall_iff_norm_toEuclideanLin_lt {p q : ℕ} {Z : EuclideanSpace ℂ (Fin p × Fin q)} :
    Z ∈ matrixBall p q ↔
      ∀ x : EuclideanSpace ℂ (Fin q), x ≠ 0 → ‖(toMatrix p q Z).toEuclideanLin x‖ < ‖x‖ := by
  let M := toMatrix p q Z
  have hL : (1 - M * Mᴴ).PosDef ↔ ∀ y : Euc (Fin p), y ≠ 0 → ‖Mᴴ.toEuclideanLin y‖ < ‖y‖ := by
    simpa [conjTranspose_conjTranspose] using posDef_one_sub_conjTranspose_mul_iff Mᴴ
  rw [mem_matrixBall_iff, hL]
  exact ⟨fun h ↦ by
      simpa [conjTranspose_conjTranspose] using forall_norm_toEuclideanLin_lt_comm Mᴴ h,
    forall_norm_toEuclideanLin_lt_comm M⟩

/-- Right defect characterization: `Z ∈ matrixBall p q` iff `1 - Zᴴ Z` is positive definite. -/
theorem mem_matrixBall_iff_posDef_conjTranspose_mul {p q : ℕ}
    {Z : EuclideanSpace ℂ (Fin p × Fin q)} :
    Z ∈ matrixBall p q ↔ (1 - (toMatrix p q Z)ᴴ * toMatrix p q Z).PosDef :=
  mem_matrixBall_iff_norm_toEuclideanLin_lt.trans
    (posDef_one_sub_conjTranspose_mul_iff (toMatrix p q Z)).symm

/-- Unit-sphere contraction characterization of `matrixBall p q`. -/
theorem mem_matrixBall_iff_norm_toEuclideanLin_lt_one {p q : ℕ}
    {Z : EuclideanSpace ℂ (Fin p × Fin q)} : Z ∈ matrixBall p q ↔
      ∀ x : EuclideanSpace ℂ (Fin q), ‖x‖ = 1 → ‖(toMatrix p q Z).toEuclideanLin x‖ < 1 := by
  rw [mem_matrixBall_iff_norm_toEuclideanLin_lt]
  refine ⟨fun h x hx ↦ hx ▸ h x (by rw [← norm_pos_iff, hx]; exact zero_lt_one), fun h x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have h1 := h _ hu
  rwa [← coe_smul, map_smul, norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
    inv_mul_lt_iff₀ hx_pos, mul_one] at h1

private noncomputable def toEuclideanCLM (p q : ℕ) :
    Euc (Fin p × Fin q) →L[ℂ] (Euc (Fin q) →L[ℂ] Euc (Fin p)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ (toMatrix p q Z).toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext x i; simp
      map_smul' := fun _ _ ↦ by ext x i; simp }

private lemma mem_matrixBall_iff_opNorm_lt_one {p q : ℕ} {Z : Euc (Fin p × Fin q)} :
    Z ∈ matrixBall p q ↔ ‖toEuclideanCLM p q Z‖ < 1 := by
  rw [mem_matrixBall_iff_norm_toEuclideanLin_lt_one]; refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have h0 : toEuclideanCLM p 0 Z = 0 := by ext x i; simp [Subsingleton.elim x 0]
      rw [h0, norm_zero]; exact zero_lt_one
    · have : NeZero q := ⟨hq.ne'⟩
      obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : Euc (Fin q)) 1).exists_isMaxOn
        ⟨EuclideanSpace.single 0 1, by simp⟩
        (continuous_norm.comp (toEuclideanCLM p q Z).continuous).continuousOn
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_).trans_lt
        (h x₀ (mem_sphere_zero_iff_norm.mp hx₀))
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hu : (‖x‖⁻¹ : ℝ) • x ∈ sphere (0 : Euc (Fin q)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le),
            inv_mul_cancel₀ hxp.ne']
        have hm : ‖toEuclideanCLM p q Z ((‖x‖⁻¹ : ℝ) • x)‖ ≤ ‖toEuclideanCLM p q Z x₀‖ := hmax hu
        rwa [← coe_smul, map_smul, norm_smul, norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_le_iff₀ hxp, mul_comm] at hm
  · exact ((toEuclideanCLM p q Z).le_opNorm x).trans_lt (by rw [hx, mul_one]; exact h)

/-- `matrixBall p q` is open in `EuclideanSpace ℂ (Fin p × Fin q)`. -/
theorem isOpen_matrixBall (p q : ℕ) : IsOpen (matrixBall p q) := by
  rw [show matrixBall p q = {Z | ‖toEuclideanCLM p q Z‖ < 1} from
    Set.ext fun _ ↦ mem_matrixBall_iff_opNorm_lt_one]
  exact isOpen_lt (continuous_norm.comp (toEuclideanCLM p q).continuous) continuous_const

/-- `matrixBall p q` is bounded in `EuclideanSpace ℂ (Fin p × Fin q)`. -/
theorem isBounded_matrixBall (p q : ℕ) : Bornology.IsBounded (matrixBall p q) := by
  refine (isBounded_ball (x := (0 : Euc (Fin p × Fin q))) (r := q + 1)).subset fun Z hZ ↦ ?_
  rw [mem_ball_zero_iff]
  have hle (j : Fin q) : ‖(toMatrix p q Z).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 ≤ 1 := by
    have h1 := mem_matrixBall_iff_norm_toEuclideanLin_lt_one.mp hZ (EuclideanSpace.single j 1)
      (by simp)
    nlinarith [norm_nonneg ((toMatrix p q Z).toEuclideanLin (EuclideanSpace.single j 1))]
  have hsum : ‖Z‖ ^ 2 ≤ q := by
    have hnorm : ‖Z‖ ^ 2 =
        ∑ j : Fin q, ‖(toMatrix p q Z).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [toLpLin_apply]
    rw [hnorm]; exact (Finset.sum_le_sum fun j _ ↦ hle j).trans_eq (by simp)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q; by_contra hge; push Not at hge; nlinarith

/-- `matrixBall p q` is convex over `ℝ`. -/
theorem convex_matrixBall (p q : ℕ) : Convex ℝ (matrixBall p q) := by
  have heq : matrixBall p q = (toEuclideanCLM p q) ⁻¹' Metric.ball 0 1 := by
    ext Z; simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      mem_matrixBall_iff_opNorm_lt_one]
  rw [heq]
  exact (convex_ball 0 1).linear_preimage ((toEuclideanCLM p q).toLinearMap.restrictScalars ℝ)

/-- `matrixBall p q` is balanced over `ℂ`. -/
theorem balanced_matrixBall (p q : ℕ) : Balanced ℂ (matrixBall p q) := by
  rintro c hc _ ⟨Z, hZ, rfl⟩
  rw [mem_matrixBall_iff_opNorm_lt_one] at hZ ⊢; rw [map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt (by linarith)

/-- For every `Z ∈ matrixBall p q`, `(matrixGenericNorm p q Z Z).re > 0`. -/
theorem re_matrixGenericNorm_pos {p q : ℕ} {Z : EuclideanSpace ℂ (Fin p × Fin q)}
    (hZ : Z ∈ matrixBall p q) : 0 < (matrixGenericNorm p q Z Z).re :=
  (RCLike.pos_iff.mp hZ.det_pos).1

/-- Compactness of `{Z ∈ matrixBall p q | ε ≤ Re N(Z, Z)}` for `0 < ε`. -/
theorem isCompact_matrixBall_sublevel (p q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {Z ∈ matrixBall p q | ε ≤ (matrixGenericNorm p q Z Z).re} := by
  have heq : {Z ∈ matrixBall p q | ε ≤ (matrixGenericNorm p q Z Z).re} =
      {Z | ‖toEuclideanCLM p q Z‖ ≤ 1 ∧ ε ≤ (matrixGenericNorm p q Z Z).re} := by
    ext Z; simp only [Set.mem_ofPred_eq, mem_matrixBall_iff_opNorm_lt_one]
    refine ⟨fun ⟨hlt, hge⟩ ↦ ⟨hlt.le, hge⟩, fun ⟨hle, hge⟩ ↦ ⟨?_, hge⟩⟩
    rw [← mem_matrixBall_iff_opNorm_lt_one, mem_matrixBall_iff_posDef_conjTranspose_mul]
    let M := toMatrix p q Z
    have hH : (1 - Mᴴ * M).IsHermitian := isHermitian_one.sub (isHermitian_conjTranspose_mul_self M)
    have hpsd : (1 - Mᴴ * M).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
      let x : Euc (Fin q) := WithLp.toLp 2 v
      have hop : ‖M.toEuclideanLin x‖ ≤ ‖x‖ :=
        ((toEuclideanCLM p q Z).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hle)
      have hre : 0 ≤ (star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v)).re := by
        rw [← norm_sq_sub_toEuclideanLin_sq M x]
        nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x]
      have him : (star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v)).im = 0 :=
        conj_eq_iff_im.mp (by simpa [Complex.star_def] using hH.star_dotProduct_mulVec_comm v v)
      exact RCLike.nonneg_iff.mpr ⟨hre, him⟩
    rw [hpsd.posDef_iff_det_ne_zero, ← matrixGenericNorm_eq_det_one_sub_conjTranspose_mul]
    intro h0; rw [h0, zero_re] at hge; linarith
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((isBounded_matrixBall p q).subset fun _ h ↦ h.1)
  rw [heq]; exact (isClosed_le (continuous_norm.comp (toEuclideanCLM p q).continuous)
    continuous_const).inter (isClosed_le continuous_const
      (isSesquiPolynomial_matrixGenericNorm p q).contDiff_diag.continuous)

private lemma norm_sq_single_toEuclideanLin {p q : ℕ} [NeZero p] [NeZero q] (c : ℂ)
    (x : Euc (Fin q)) : ‖(Matrix.single (0 : Fin p) (0 : Fin q) c).toEuclideanLin x‖ ^ 2 =
      ‖c‖ ^ 2 * ‖x.ofLp 0‖ ^ 2 := by
  have hmul (i : Fin p) : (Matrix.single (0 : Fin p) (0 : Fin q) c *ᵥ x.ofLp) i =
      if i = 0 then c * x.ofLp 0 else 0 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin q)]
    · by_cases hi : i = 0 <;> simp [Matrix.single, hi, Ne.symm]
    · exact fun j _ hj ↦ by simp [Matrix.single, Ne.symm hj]
    · simp
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin p)]
  · simp [toLpLin_apply, hmul, mul_pow]
  · intro i _ hi; simp [toLpLin_apply, hmul, hi]
  · simp

/-- Non-vacuity positive witness: for positive `p, q`, `matrixBall p q` contains a nonzero
matrix. -/
theorem exists_ne_zero_mem_matrixBall (p q : ℕ) [NeZero p] [NeZero q] :
    ∃ Z : EuclideanSpace ℂ (Fin p × Fin q), Z ≠ 0 ∧ Z ∈ matrixBall p q := by
  let Z := (toMatrix p q).symm (Matrix.single 0 0 (2 : ℂ)⁻¹)
  refine ⟨Z, fun h0 ↦ by simpa [Z, Matrix.single] using congrArg (fun W ↦ W.ofLp (0, 0)) h0, ?_⟩
  rw [mem_matrixBall_iff_norm_toEuclideanLin_lt]; intro x hx; have hx_pos := norm_pos_iff.mpr hx
  have hsq : ‖(toMatrix p q Z).toEuclideanLin x‖ ^ 2 = 4⁻¹ * ‖x.ofLp 0‖ ^ 2 := by
    rw [show toMatrix p q Z = Matrix.single 0 0 (2 : ℂ)⁻¹ from toMatrix_toMatrix_symm _ _ _,
      norm_sq_single_toEuclideanLin]; norm_num
  have hx0 : ‖x.ofLp 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun j : Fin q ↦ ‖x.ofLp j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ 0)
  nlinarith [norm_nonneg ((toMatrix p q Z).toEuclideanLin x)]

/-- Non-tautology negative witness: for positive `p, q`, there exists a matrix outside
`matrixBall p q`. -/
theorem exists_notMem_matrixBall (p q : ℕ) [NeZero p] [NeZero q] :
    ∃ Z : EuclideanSpace ℂ (Fin p × Fin q), Z ∉ matrixBall p q := by
  let Z := (toMatrix p q).symm (Matrix.single 0 0 (1 : ℂ)); refine ⟨Z, fun hZ ↦ ?_⟩
  let x : Euc (Fin q) := WithLp.toLp 2 (Pi.single 0 (1 : ℂ))
  have hx_ne : x ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simpa [x] using congrArg (fun y ↦ y.ofLp 0) h0)
  have hlt := mem_matrixBall_iff_norm_toEuclideanLin_lt.mp hZ x hx_ne
  have hx1 : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin q)]
    · simp [x]
    · exact fun j _ hj ↦ by simp [x, hj]
    · simp
  have hZ1 : ‖(toMatrix p q Z).toEuclideanLin x‖ ^ 2 = 1 := by
    rw [show toMatrix p q Z = Matrix.single 0 0 (1 : ℂ) from toMatrix_toMatrix_symm _ _ _,
      norm_sq_single_toEuclideanLin]; simp [x]
  nlinarith [norm_nonneg ((toMatrix p q Z).toEuclideanLin x), norm_nonneg x]

/-- Canonical Bergman–Kähler potential `-log Re N(Z, Z)` on `matrixBall p q`. -/
noncomputable def matrixPotential (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q)) : ℝ :=
  -Real.log (matrixGenericNorm p q Z Z).re

/-- Definitional unfolding of `Complex.matrixPotential`. -/
theorem matrixPotential_def (p q : ℕ) (Z : EuclideanSpace ℂ (Fin p × Fin q)) :
    matrixPotential p q Z = -Real.log (matrixGenericNorm p q Z Z).re := by rfl

/-- `matrixPotential p q` is smooth (`C^∞`) on `matrixBall p q`. -/
theorem contDiffOn_matrixPotential (p q : ℕ) :
    ContDiffOn ℝ ⊤ (matrixPotential p q) (matrixBall p q) := fun _ hZ ↦
  (((isSesquiPolynomial_matrixGenericNorm p q).contDiff_diag.contDiffAt.log
    (re_matrixGenericNorm_pos hZ).ne').neg).contDiffWithinAt

private lemma re_lf_ray_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {g : X → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) {Φ : X → ℝ → ℝ} {c : X → ℝ} (hΦ : ∀ W, ContDiffAt ℝ 2 (Φ W) 0)
    (hd : ∀ W, HasDerivAt (Φ W) (c W) 0) (hray : ∀ W (t : ℝ), g (t • W) = Φ W (t ^ 2)) (U : X) :
    (LF g 0 U U).re = (c U + c (I • U)) / 2 := by
  have hdir (W : X) : fderiv ℝ (fderiv ℝ g) 0 W W = 2 * c W := by
    let γ : ℝ → X := fun t ↦ (0 : X) + t • W; have hγ0 : γ 0 = 0 := by simp [γ]
    have h1 := TauCeti.iteratedDeriv_two_comp (f := g) (γ := γ) (t := 0) (hγ0 ▸ hg)
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    rw [hγ0, TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul] at h1
    simp only [Pi.zero_apply, map_zero, add_zero] at h1
    have hcomp : g ∘ γ = (Φ W) ∘ fun t : ℝ ↦ t ^ 2 := by ext t; simpa [γ] using hray W t
    have h2 := TauCeti.iteratedDeriv_two_comp (f := Φ W) (γ := fun t : ℝ ↦ t ^ 2) (t := 0)
      (by simpa using hΦ W) (contDiffAt_id.pow 2)
    rw [zero_pow two_ne_zero, show deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 by simp,
      show iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 0 = 2 by simp, (hd W).hasFDerivAt.fderiv] at h2
    simp only [map_zero, zero_add, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
    linarith [h1.symm.trans (congrArg (fun k ↦ iteratedDeriv 2 k 0) hcomp |>.trans h2)]
  rw [TauCeti.re_leviForm_apply, hdir U, hdir (I • U)]; ring

/-- At `0`, the Levi form of `matrixPotential p q` equals the Frobenius inner product `⟪U, V⟫_ℂ`. -/
@[simp] theorem leviForm_matrixPotential_zero (p q : ℕ) (U V : EuclideanSpace ℂ (Fin p × Fin q)) :
    TauCeti.leviForm (matrixPotential p q) 0 U V = inner ℂ U V := by
  have hpot0 : ContDiffAt ℝ 2 (matrixPotential p q) 0 :=
    ((contDiffOn_matrixPotential p q).contDiffAt
      ((isOpen_matrixBall p q).mem_nhds (zero_mem_matrixBall p q))).of_le (by simp)
  have hdiag (W : Euc (Fin p × Fin q)) : (LF (matrixPotential p q) 0 W W).re = ‖W‖ ^ 2 := by
    let H (Y : Euc (Fin p × Fin q)) := toMatrix p q Y * (toMatrix p q Y)ᴴ
    have hH (Y : Euc (Fin p × Fin q)) : (H Y).IsHermitian := isHermitian_mul_conjTranspose_self _
    let Φ (Y : Euc (Fin p × Fin q)) (s : ℝ) : ℝ :=
      -Real.log (∏ i : Fin p, (1 - s * (hH Y).eigenvalues i))
    have hray (Y : Euc (Fin p × Fin q)) (t : ℝ) : matrixPotential p q (t • Y) = Φ Y (t ^ 2) := by
      let ev := (hH Y).eigenvalues; let Umat : Matrix (Fin p) (Fin p) ℂ := (hH Y).eigenvectorUnitary
      have hU1 : Umat * Umatᴴ = 1 := Unitary.coe_mul_star_self (hH Y).eigenvectorUnitary
      have hspec : H Y = Umat * Matrix.diagonal (RCLike.ofReal ∘ ev) * Umatᴴ := by
        simpa [Umat, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          (hH Y).spectral_theorem
      have hsmul : toMatrix p q (t • Y) * (toMatrix p q (t • Y))ᴴ = ((t ^ 2 : ℝ) : ℂ) • H Y := by
        rw [← coe_smul, map_smul, conjTranspose_smul, Complex.star_def, conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← ofReal_mul, sq]
      have h1sub : 1 - ((t ^ 2 : ℝ) : ℂ) • H Y =
          Umat * Matrix.diagonal (fun i ↦ (1 : ℂ) - ((t ^ 2 : ℝ) : ℂ) * (ev i : ℂ)) * Umatᴴ := by
        calc 1 - ((t ^ 2 : ℝ) : ℂ) • H Y = Umat * Umatᴴ - ((t ^ 2 : ℝ) : ℂ) •
                (Umat * Matrix.diagonal (RCLike.ofReal ∘ ev) * Umatᴴ) := by rw [hU1, hspec]
          _ = Umat * (1 - ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ ev)) * Umatᴴ := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
                  Matrix.smul_mul]
          _ = _ := by congr 2; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      have hUdet : Umat.det * Umatᴴ.det = 1 := by rw [← det_mul, hU1, det_one]
      have hdet : (1 - toMatrix p q (t • Y) * (toMatrix p q (t • Y))ᴴ).det =
          ((∏ i : Fin p, (1 - t ^ 2 * ev i) : ℝ) : ℂ) := by
        rw [hsmul, h1sub, det_mul, det_mul, mul_right_comm Umat.det, hUdet, one_mul, det_diagonal,
          Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
      rw [matrixPotential_def, matrixGenericNorm_def, hdet, ofReal_re]
    have hΦ_cd (Y : Euc (Fin p × Fin q)) : ContDiffAt ℝ 2 (Φ Y) 0 :=
      (((contDiff_prod (t := Finset.univ) fun i _ ↦
        contDiff_const.sub (contDiff_id.mul contDiff_const)).contDiffAt).log (by simp)).neg
    have hΦ_d (Y : Euc (Fin p × Fin q)) : HasDerivAt (Φ Y) (‖Y‖ ^ 2) 0 := by
      let ev := (hH Y).eigenvalues
      have hc (i : Fin p) : Continuous fun s : ℝ ↦ 1 - s * ev i :=
        continuous_const.sub (continuous_id'.mul continuous_const)
      have hev : Φ Y =ᶠ[𝓝 0] fun s ↦ ∑ i : Fin p, -Real.log (1 - s * ev i) := by
        filter_upwards [Filter.eventually_all.mpr fun i : Fin p ↦
          ((hc i).tendsto 0).eventually (Ioi_mem_nhds (by simp : (0 : ℝ) < 1 - 0 * ev i))] with s hs
        dsimp only [Φ, ev]; rw [Real.log_prod fun i _ ↦ (hs i).ne', Finset.sum_neg_distrib]
      have hd_sum : HasDerivAt (fun s ↦ ∑ i : Fin p, -Real.log (1 - s * ev i)) (∑ i, ev i) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ by
          simpa [Pi.neg_def] using
            ((((hasDerivAt_id (0 : ℝ)).mul_const (ev i)).const_sub 1).log (by simp)).neg
      have htr : ∑ i : Fin p, ev i = ‖Y‖ ^ 2 := by
        have h1 : (H Y).trace.re = ∑ i : Fin p, ev i := by
          simpa [ev] using congrArg Complex.re (hH Y).trace_eq_sum_eigenvalues
        have h2 : (H Y).trace.re = ‖Y‖ ^ 2 := by
          rw [show H Y = toMatrix p q Y * (toMatrix p q Y)ᴴ from rfl,
            trace_toMatrix_mul_conjTranspose_self, ofReal_re]
        exact h1.symm.trans h2
      exact (htr ▸ hd_sum).congr_of_eventuallyEq hev
    rw [re_lf_ray_sq hpot0 hΦ_cd hΦ_d hray, norm_smul, norm_I, one_mul]; ring
  let D := LF (matrixPotential p q) 0 - innerₛₗ ℂ
  have hD_symm (x y : Euc (Fin p × Fin q)) : D y x = conj (D x y) := by
    have hL : LF (matrixPotential p q) 0 y x = conj (LF (matrixPotential p q) 0 x y) :=
      ((TauCeti.isSymm_leviForm hpot0).eq x y).symm
    simp only [D, LinearMap.sub_apply, innerₛₗ_apply_apply, map_sub, hL, inner_conj_symm]
  have hD_diag (W : Euc (Fin p × Fin q)) : D W W = 0 := by
    refine Complex.ext ?_ (conj_eq_iff_im.mp (hD_symm W W).symm)
    simp only [D, LinearMap.sub_apply, innerₛₗ_apply_apply, sub_re, hdiag W,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ofReal_re,
      sub_self, zero_re]
  have hpol1 : D (U + V) (U + V) - D U U - D V V = D U V + D V U := by
    simp only [map_add, LinearMap.add_apply]; ring
  have hpol2 : D (U + I • V) (U + I • V) - D U U - D (I • V) (I • V) = I * (D U V - D V U) := by
    simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, RingHom.id_apply,
      conj_I, smul_eq_mul]; ring
  rw [hD_diag, hD_diag, hD_diag, sub_zero, sub_self] at hpol1 hpol2
  have hsub : D U V - D V U = 0 := (mul_eq_zero.mp hpol2.symm).resolve_left I_ne_zero
  have h2 : (2 : ℂ) * D U V = 0 := by linear_combination hpol1.symm + hsub
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
end GenericNormAndBall
/-! ### Part 3: Unit Tripotents, Rank Bound, Diagonalized Norm, and Peirce Spin -/
section TripotentsAndSpin
local notation "Euc" => EuclideanSpace ℂ
private def rankOne {p q : ℕ} (u : Euc (Fin p)) (v : Euc (Fin q)) : Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun i j ↦ u.ofLp i * conj (v.ofLp j)

private lemma rankOne_conjTranspose {p q : ℕ} (u : Euc (Fin p)) (v : Euc (Fin q)) :
    (rankOne u v)ᴴ = rankOne v u := by ext j i; simp [rankOne, conjTranspose_apply, mul_comm]

private lemma rankOne_mul_conjTranspose {p q r : ℕ} (u₁ : Euc (Fin p)) (v₁ : Euc (Fin q))
    (u₂ : Euc (Fin r)) (v₂ : Euc (Fin q)) :
    rankOne u₁ v₁ * (rankOne u₂ v₂)ᴴ = inner ℂ v₁ v₂ • rankOne u₁ u₂ := by
  ext i k
  simp only [rankOne, conjTranspose_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, map_mul, conj_conj, PiLp.inner_apply, RCLike.inner_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rankOne_triple_mul {p q : ℕ} (u₁ u₂ u₃ : Euc (Fin p)) (v₁ v₂ v₃ : Euc (Fin q)) :
    rankOne u₁ v₁ * (rankOne u₂ v₂)ᴴ * rankOne u₃ v₃ =
      (inner ℂ v₁ v₂ * inner ℂ u₂ u₃) • rankOne u₁ v₃ := by
  have hr : rankOne u₃ v₃ = (rankOne v₃ u₃)ᴴ := (rankOne_conjTranspose v₃ u₃).symm
  rw [rankOne_mul_conjTranspose, Matrix.smul_mul, hr, rankOne_mul_conjTranspose, smul_smul]

private lemma toEuclideanLin_rankOne {p q : ℕ} (u : Euc (Fin p)) (v x : Euc (Fin q)) :
    (rankOne u v).toEuclideanLin x = inner ℂ v x • u := by
  ext i
  simp only [toLpLin_apply, Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_toMatrix_symm_rankOne {p q : ℕ} (u : Euc (Fin p)) (v : Euc (Fin q)) :
    ‖(toMatrix p q).symm (rankOne u v)‖ = ‖u‖ * ‖v‖ := by
  have htr : ((rankOne u v)ᴴ * rankOne u v).trace = ((‖u‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [rankOne_conjTranspose, ← rankOne_conjTranspose v u, rankOne_mul_conjTranspose,
      Matrix.trace_smul, smul_eq_mul]
    have htrv : (rankOne v v).trace = inner ℂ v v := by
      rw [PiLp.inner_apply, Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.diag_apply, rankOne, Matrix.of_apply, RCLike.inner_apply]
    rw [htrv, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h := trace_conjTranspose_mul_toMatrix_self p q ((toMatrix p q).symm (rankOne u v))
  rw [toMatrix_toMatrix_symm, htr] at h
  have hsq : ‖(toMatrix p q).symm (rankOne u v)‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    linear_combination -(ofReal_injective h)
  nlinarith [norm_nonneg ((toMatrix p q).symm (rankOne u v)), mul_nonneg (norm_nonneg u)
    (norm_nonneg v)]

/-- Unit-tripotent characterization in `matrixJordanTriple p q`: `‖E‖ = 1` and
`M(E) * M(E)ᴴ * M(E) = M(E)`. -/
theorem isUnitTripotent_matrixJordanTriple_iff {p q : ℕ} {E : EuclideanSpace ℂ (Fin p × Fin q)} :
    (matrixJordanTriple p q).IsUnitTripotent E ↔
      ‖E‖ = 1 ∧ toMatrix p q E * (toMatrix p q E)ᴴ * toMatrix p q E = toMatrix p q E := by
  rw [HermitianJordanTriple.isUnitTripotent_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := congrArg (toMatrix p q) h
    rw [toMatrix_matrixJordanTriple_triple, map_smul, ← two_smul ℂ] at hm
    exact smul_right_inj two_ne_zero |>.mp hm
  · apply (toMatrix p q).injective; rw [toMatrix_matrixJordanTriple_triple, map_smul, h, two_smul]

private lemma conjTranspose_mul_sq_of_triple {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℂ}
    (htrip : A * Aᴴ * A = A) : (Aᴴ * A) * (Aᴴ * A) = Aᴴ * A := by
  have hH : Aᴴ * (A * Aᴴ) = Aᴴ := by
    simpa [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose htrip
  rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ, hH]

private lemma mul_eq_zero_of_isUnitTripotent_of_isBoxOrthogonal {p q : ℕ}
    {E F : Euc (Fin p × Fin q)} (hE : (matrixJordanTriple p q).IsUnitTripotent E)
    (horth : (matrixJordanTriple p q).IsBoxOrthogonal E F) :
    (toMatrix p q E)ᴴ * toMatrix p q F = 0 ∧ toMatrix p q E * (toMatrix p q F)ᴴ = 0 := by
  have htrip := (isUnitTripotent_matrixJordanTriple_iff.mp hE).2
  set A := toMatrix p q E; set B := toMatrix p q F
  let P : Matrix (Fin p) (Fin p) ℂ := A * Aᴴ; let Q : Matrix (Fin q) (Fin q) ℂ := Aᴴ * A
  have hP_sq : P * P = P := by dsimp only [P]; rw [← Matrix.mul_assoc, htrip]
  have hQ_sq : Q * Q = Q := conjTranspose_mul_sq_of_triple htrip
  have hPBQ : P * B + B * Q = 0 := by
    rw [HermitianJordanTriple.isBoxOrthogonal_iff] at horth
    have hm := congrArg (toMatrix p q) horth
    rwa [toMatrix_matrixJordanTriple_triple, map_zero, Matrix.mul_assoc (toMatrix p q F)] at hm
  have h1 : (P * B) * (1 + Q) = 0 := by
    have hp := congrArg (P * ·) hPBQ
    rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc P P, hP_sq,
      ← Matrix.mul_assoc P B] at hp
    rw [Matrix.mul_add, Matrix.mul_one, hp]
  have hQinv : (1 + Q) * (1 - (2⁻¹ : ℂ) • Q) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hQ_sq]
    ext r s; simp; ring
  have hPB : P * B = 0 := by
    rw [← Matrix.mul_one (P * B), ← hQinv, ← Matrix.mul_assoc (P * B), h1, Matrix.zero_mul]
  have hBQ : B * Q = 0 := by rwa [hPB, zero_add] at hPBQ
  refine ⟨eq_zero_of_re_trace_conjTranspose_mul_self_eq_zero ?_,
    eq_zero_of_re_trace_conjTranspose_mul_self_eq_zero ?_⟩
  · have hz : (Aᴴ * B)ᴴ * (Aᴴ * B) = Bᴴ * (P * B) := by
      simp [P, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hz, hPB, Matrix.mul_zero, trace_zero, zero_re]
  · have hz : (A * Bᴴ)ᴴ * (A * Bᴴ) = (B * Q) * Bᴴ := by
      simp [Q, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hz, hBQ, Matrix.zero_mul, trace_zero, zero_re]

private lemma card_le_of_orth_proj {m n : ℕ} (P : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (P i)ᴴ = P i) (hsq : ∀ i, P i * P i = P i) (htr : ∀ i, (P i).trace = 1)
    (horth : ∀ i j, i ≠ j → P i * P j = 0) : m ≤ n := by
  let S : Matrix (Fin n) (Fin n) ℂ := ∑ i, P i
  have hS_H : Sᴴ = S := by simp [S, conjTranspose_sum, hH]
  have hS_sq : S * S = S := by
    dsimp only [S]; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm) (by simp), hsq i]
  have h1S : (1 - S)ᴴ * (1 - S) = 1 - S := by
    rw [conjTranspose_sub, conjTranspose_one, hS_H, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hS_sq]; abel
  have hnonneg : 0 ≤ (1 - S).trace.re := by
    rw [← h1S, re_trace_conjTranspose_mul_self]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [trace_sub, trace_one, Fintype.card_fin, trace_sum] at hnonneg; simpa [htr] using hnonneg

/-- Any pairwise box-orthogonal family of unit tripotents in `matrixJordanTriple p q` has
cardinality at most `min p q`. -/
theorem matrix_tripotent_rank_le_min {p q m : ℕ} (e : Fin m → EuclideanSpace ℂ (Fin p × Fin q))
    (he : ∀ i, (matrixJordanTriple p q).IsUnitTripotent (e i))
    (horth : ∀ i j, i ≠ j → (matrixJordanTriple p q).IsBoxOrthogonal (e i) (e j)) :
    m ≤ min p q := by
  let A (i : Fin m) := toMatrix p q (e i); let P (i : Fin m) := A i * (A i)ᴴ
  let Q (i : Fin m) := (A i)ᴴ * A i; have hnorm (i : Fin m) := (he i).norm_eq_one
  have htrip (i : Fin m) := (isUnitTripotent_matrixJordanTriple_iff.mp (he i)).2
  refine le_min (card_le_of_orth_proj P (fun i ↦ by simp [P])
    (fun i ↦ by dsimp only [P, A]; rw [← Matrix.mul_assoc, htrip i])
    (fun i ↦ by dsimp only [P, A]; rw [trace_toMatrix_mul_conjTranspose_self, hnorm i]; simp)
    fun i j hij ↦ ?_) (card_le_of_orth_proj Q (fun i ↦ by simp [Q])
    (fun i ↦ conjTranspose_mul_sq_of_triple (htrip i))
    (fun i ↦ by dsimp only [Q, A]; rw [trace_conjTranspose_mul_toMatrix_self, hnorm i]; simp)
    fun i j hij ↦ ?_)
  · have hz := (mul_eq_zero_of_isUnitTripotent_of_isBoxOrthogonal (he i) (horth i j hij)).1
    dsimp only [P, A]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A i)ᴴ, hz, Matrix.zero_mul,
      Matrix.mul_zero]
  · have hz := (mul_eq_zero_of_isUnitTripotent_of_isBoxOrthogonal (he i) (horth i j hij)).2
    dsimp only [Q, A]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A i), hz, Matrix.zero_mul,
      Matrix.mul_zero]

private lemma exists_rankOne_of_isUnitTripotent {p q : ℕ} {E : Euc (Fin p × Fin q)}
    (hE : (matrixJordanTriple p q).IsUnitTripotent E) : ∃ (u : Euc (Fin p)) (v : Euc (Fin q)),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ toMatrix p q E = rankOne u v := by
  obtain ⟨hnorm, htrip⟩ := isUnitTripotent_matrixJordanTriple_iff.mp hE
  set A := toMatrix p q E; set Q : Matrix (Fin q) (Fin q) ℂ := Aᴴ * A
  have hQ : Q.IsHermitian := isHermitian_conjTranspose_mul_self A
  have hQ_psd : Q.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hQ_sq : Q * Q = Q := conjTranspose_mul_sq_of_triple htrip
  let ev := hQ.eigenvalues; let b := hQ.eigenvectorBasis
  have hev_nonneg (k : Fin q) : 0 ≤ ev k := hQ_psd.eigenvalues_nonneg k
  have hev_norm_sq (k : Fin q) : ‖A.toEuclideanLin (b k)‖ ^ 2 = ev k := by
    have hMx : ‖A.toEuclideanLin (b k)‖ ^ 2 = (star (b k).ofLp ⬝ᵥ (Q *ᵥ (b k).ofLp)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (A.toEuclideanLin (b k)),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [Q, toLpLin_apply, star_mulVec, dotProduct_mulVec]
    rw [hMx, hQ.mulVec_eigenvectorBasis k, dotProduct_smul, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp [ev]
  have hev_idemp (k : Fin q) : ev k = 0 ∨ ev k = 1 := by
    have h1 : Q *ᵥ (b k).ofLp = (ev k : ℂ) • (b k).ofLp := by
      simpa [ev, b, coe_smul] using hQ.mulVec_eigenvectorBasis k
    have h2 : (Q * Q) *ᵥ (b k).ofLp = ((ev k : ℂ) ^ 2) • (b k).ofLp := by
      rw [← mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, sq]
    rw [hQ_sq, h1] at h2
    have h3 : ((ev k : ℂ) ^ 2 - (ev k : ℂ)) • (b k) = 0 := by
      ext j; simp only [PiLp.zero_apply, sub_smul]
      exact sub_eq_zero.mpr (by simpa [Pi.smul_apply] using (congrFun h2 j).symm)
    have hb_ne : b k ≠ 0 := by
      have hn := b.orthonormal.1 k; intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hc : (ev k : ℂ) * ((ev k : ℂ) - 1) = 0 := by
      linear_combination (smul_eq_zero.mp h3).resolve_right hb_ne
    exact (mul_eq_zero.mp hc).imp ofReal_eq_zero.mp fun h1' ↦ ofReal_injective (sub_eq_zero.mp h1')
  have hsum : ∑ k : Fin q, ev k = 1 := by
    have h1 : Q.trace.re = ∑ k : Fin q, ev k := by
      simpa [ev] using congrArg Complex.re hQ.trace_eq_sum_eigenvalues
    have h2 : Q.trace.re = 1 := by
      dsimp only [Q, A]; rw [trace_conjTranspose_mul_toMatrix_self, hnorm]; simp
    exact h1.symm.trans h2
  obtain ⟨k₀, hk₀_ne⟩ : ∃ k₀ : Fin q, ev k₀ ≠ 0 := by by_contra! hall; simp [hall] at hsum
  have hk₀_eq : ev k₀ = 1 := (hev_idemp k₀).resolve_left hk₀_ne
  have herase : ∀ k : Fin q, k ≠ k₀ → ev k = 0 := by
    have hs : ∑ k ∈ Finset.univ.erase k₀, ev k = 0 := by
      linarith [Finset.add_sum_erase Finset.univ ev (Finset.mem_univ k₀)]
    exact fun k hk ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hev_nonneg _).mp hs k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  let v := b k₀; let u := A.toEuclideanLin v; have hv1 : ‖v‖ = 1 := b.orthonormal.1 k₀
  have hu1 : ‖u‖ = 1 := by have hsq := hev_norm_sq k₀; rw [hk₀_eq] at hsq; nlinarith [norm_nonneg u]
  refine ⟨u, v, hu1, hv1, ?_⟩
  have hlin : A.toEuclideanLin = (rankOne u v).toEuclideanLin := b.toBasis.ext fun k ↦ by
      rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_rankOne]
      by_cases hk : k = k₀
      · subst hk; rw [inner_self_eq_norm_sq_to_K, hv1]; simp [u, v]
      · have horth_k : inner ℂ v (b k) = 0 := b.orthonormal.2 (Ne.symm hk)
        have h0 : ‖A.toEuclideanLin (b k)‖ ^ 2 = 0 := by rw [hev_norm_sq, herase k hk]
        rw [horth_k, zero_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp h0)]
  ext i j
  have hij := congrArg (fun w : Euc (Fin p) ↦ w.ofLp i)
    (LinearMap.congr_fun hlin (EuclideanSpace.single j 1))
  simpa [toLpLin_apply, Matrix.mulVec, dotProduct] using hij

/-- Along any pairwise box-orthogonal frame of unit tripotents in `matrixJordanTriple p q`, the
generic norm diagonalizes as `∏ i, (1 - ζ i * conj (η i))`. -/
theorem matrixGenericNorm_sum_isUnitTripotent {p q m : ℕ}
    (e : Fin m → EuclideanSpace ℂ (Fin p × Fin q))
    (he : ∀ i, (matrixJordanTriple p q).IsUnitTripotent (e i))
    (horth : ∀ i j, i ≠ j → (matrixJordanTriple p q).IsBoxOrthogonal (e i) (e j))
    (ζ η : Fin m → ℂ) : matrixGenericNorm p q (∑ i, ζ i • e i) (∑ i, η i • e i) =
      ∏ i, (1 - ζ i * starRingEnd ℂ (η i)) := by
  let A (i : Fin m) := toMatrix p q (e i); let P (i : Fin m) := A i * (A i)ᴴ
  have hP_orth {i j : Fin m} (hij : i ≠ j) : P i * P j = 0 := by
    have hz := (mul_eq_zero_of_isUnitTripotent_of_isBoxOrthogonal (he i) (horth i j hij)).1
    dsimp only [P, A]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A i)ᴴ, hz, Matrix.zero_mul,
      Matrix.mul_zero]
  have hP_det (i : Fin m) (c : ℂ) : (1 - c • P i).det = 1 - c := by
    obtain ⟨u, v, hu1, hv1, hAi⟩ := exists_rankOne_of_isUnitTripotent (he i)
    let col : Matrix (Fin p) (Fin 1) ℂ := Matrix.of fun a _ ↦ u.ofLp a
    have hPi : P i = col * colᴴ := by
      dsimp only [P, A]; rw [hAi, rankOne_mul_conjTranspose, inner_self_eq_norm_sq_to_K, hv1]
      ext a b; simp [rankOne, col, Matrix.mul_apply, conjTranspose_apply]
    rw [hPi, ← Matrix.mul_smul, det_one_sub_mul_comm, det_fin_one]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.smul_apply,
      conjTranspose_apply, col, Matrix.of_apply, smul_eq_mul, Complex.star_def]
    have hu_sum : (∑ x : Fin p, c * conj (u.ofLp x) * u.ofLp x) = c := by
      have h1 : (∑ x : Fin p, c * conj (u.ofLp x) * u.ofLp x) = c * inner ℂ u u := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [RCLike.inner_apply]; ring
      rw [h1, inner_self_eq_norm_sq_to_K, hu1]; simp
    rw [hu_sum]
  let c (i : Fin m) : ℂ := ζ i * conj (η i)
  have hprod : toMatrix p q (∑ i, ζ i • e i) * (toMatrix p q (∑ j, η j • e j))ᴴ =
      ∑ i, c i • P i := by
    rw [map_sum, map_sum, conjTranspose_sum, Matrix.sum_mul]; simp_rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
    · simp [A, P, c, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    · intro j _ hji
      have hz := (mul_eq_zero_of_isUnitTripotent_of_isBoxOrthogonal (he i) (horth i j hji.symm)).2
      simp [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hz]
    · simp
  have hind : ∀ s : Finset (Fin m), (1 - ∑ i ∈ s, c i • P i).det = ∏ i ∈ s, (1 - c i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hmul : (1 - c i • P i) * (1 - ∑ j ∈ s, c j • P j) =
          1 - ∑ j ∈ insert i s, c j • P j := by
        have hzero : P i * ∑ j ∈ s, c j • P j = 0 := by
          rw [Matrix.mul_sum]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [Matrix.mul_smul, hP_orth (ne_of_mem_of_not_mem hj hi).symm, smul_zero]
        rw [Finset.sum_insert hi, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.smul_mul, hzero, smul_zero, sub_zero]; abel
      rw [← hmul, det_mul, hP_det, ih, Finset.prod_insert hi]
  rw [matrixGenericNorm_def, hprod, hind Finset.univ]

/-- Joint-Peirce spin connectivity: for any distinct indices `i ≠ k` in a pairwise box-orthogonal
unit-tripotent frame `e` of `matrixJordanTriple p q`, there exists a joint Peirce-one spin element
`u` satisfying all eight Peirce–Jordan spin relations between `e i` and `e k`. -/
theorem exists_matrixJordanTriple_spin_element {p q m : ℕ}
    (e : Fin m → EuclideanSpace ℂ (Fin p × Fin q))
    (he : ∀ r, (matrixJordanTriple p q).IsUnitTripotent (e r))
    (horth : ∀ r s, r ≠ s → (matrixJordanTriple p q).IsBoxOrthogonal (e r) (e s))
    {i k : Fin m} (hik : i ≠ k) : ∃ u : EuclideanSpace ℂ (Fin p × Fin q),
      (matrixJordanTriple p q).triple (e i) (e i) u = u ∧
      (matrixJordanTriple p q).triple (e k) (e k) u = u ∧
      (matrixJordanTriple p q).triple (e i) u (e k) = u ∧
      (matrixJordanTriple p q).triple (e i) u (e i) = 0 ∧
      (matrixJordanTriple p q).triple (e k) u (e k) = 0 ∧
      (matrixJordanTriple p q).triple u u u = (2 : ℂ) • u ∧
      (matrixJordanTriple p q).triple u (e i) u = (2 : ℂ) • e k ∧
      (matrixJordanTriple p q).triple u (e k) u = (2 : ℂ) • e i := by
  obtain ⟨ui, vi, hui, hvi, hEi⟩ := exists_rankOne_of_isUnitTripotent (he i)
  obtain ⟨uk, vk, huk, hvk, hEk⟩ := exists_rankOne_of_isUnitTripotent (he k)
  obtain ⟨hz1, hz2⟩ := mul_eq_zero_of_isUnitTripotent_of_isBoxOrthogonal (he i) (horth i k hik)
  have hsmul0 {r : ℕ} {c : ℂ} {a b : Euc (Fin r)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
      (h0 : c • rankOne a b = 0) : c = 0 := (smul_eq_zero.mp h0).resolve_right fun hr ↦
    (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [hr, ha, hb] using norm_toMatrix_symm_rankOne a b)
  rw [hEi, hEk, rankOne_conjTranspose, ← rankOne_conjTranspose vk uk,
    rankOne_mul_conjTranspose] at hz1
  rw [hEi, hEk, rankOne_mul_conjTranspose] at hz2
  have huik : inner ℂ ui uk = 0 := hsmul0 hvi hvk hz1
  have huki : inner ℂ uk ui = 0 := by rw [← inner_conj_symm, huik, map_zero]
  have hvik : inner ℂ vi vk = 0 := hsmul0 hui huk hz2
  have hvki : inner ℂ vk vi = 0 := by rw [← inner_conj_symm, hvik, map_zero]
  have hn1 {r : ℕ} {w : Euc (Fin r)} (hw : ‖w‖ = 1) : inner ℂ w w = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw]; simp
  let U : Matrix (Fin p) (Fin q) ℂ := rankOne ui vk + rankOne uk vi
  refine ⟨(toMatrix p q).symm U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply (toMatrix p q).injective <;>
    simp only [toMatrix_matrixJordanTriple_triple, map_zero, toMatrix_toMatrix_symm, hEi, hEk, U,
      conjTranspose_add, Matrix.add_mul, Matrix.mul_add, rankOne_triple_mul, hn1 hui, hn1 huk,
      hn1 hvi, hn1 hvk, huik, huki, hvik, hvki, mul_zero, zero_mul, one_mul, zero_smul, one_smul,
      add_zero, zero_add] <;>
    (try simp only [two_smul, map_add, toMatrix_toMatrix_symm, hEi, hEk]); abel_nf
end TripotentsAndSpin
end Complex
end
