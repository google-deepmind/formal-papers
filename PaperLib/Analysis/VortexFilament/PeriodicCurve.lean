module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Laurent
public import TauCeti.Analysis.Sobolev.Circle.Rotation

import PaperLib.Analysis.VortexFilament.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# 3D Euclidean Algebra and Real Periodic Sobolev Curves on $\mathbb{T}_L$

Complexified 3D Euclidean algebra (`conjVec3`, `ofRealE3`, `reE3`, `imE3`, `e3Basis`, `e3CBasis`,
`crossC3`, `crossR3`, `matMulR3`, `matMulC3`, `rotZ`, `rotY`) and real-valued periodic Sobolev
curves $u \in H^s(\mathbb{T}_L, \mathbb{R}^3)$ via `TauCeti.CircleSobolev` on
`EuclideanSpace ℂ (Fin 3)` (`IsRealPeriodic`, `realRep`, `matMulSobolevC3`), together with
normalized $L^2(\mathbb{T}_L)$ and $H^m(\mathbb{T}_L)$ norms, iterated derivatives `derivIter`,
and frequency projections `projSet`, `projZero`, `projPm1`, `projHigh`, `projLe1`.

## Main declarations

- **3D real/complex Euclidean algebra**:
  `VortexFilament.conjVec3`, `VortexFilament.ofRealE3`, `VortexFilament.reE3`,
  `VortexFilament.imE3`, `VortexFilament.e3Basis`, `VortexFilament.e3CBasis`,
  `VortexFilament.crossC3`, `VortexFilament.crossR3`, `VortexFilament.hermitian_lagrange_crossC3`,
  `VortexFilament.matMulR3`, `VortexFilament.matMulC3`, `VortexFilament.rotZ`,
  `VortexFilament.rotY`.
- **Real periodic Sobolev curves**:
  `VortexFilament.IsRealPeriodic`, `VortexFilament.isRealPeriodic_iff_forall_im_eq_zero`,
  `VortexFilament.realRep`, `VortexFilament.matMulSobolevC3`.
- **Normalized $L^2(\mathbb{T}_L)$ / $H^m(\mathbb{T}_L)$ norms and frequency projections**:
  `VortexFilament.l2Norm`, `VortexFilament.l2Inner`, `VortexFilament.l2Inner_derivative_right`,
  `VortexFilament.derivIter`, `VortexFilament.sobolevJet`, `VortexFilament.hmNorm`,
  `VortexFilament.hmInner`, `VortexFilament.norm_le_mul_hmNorm`,
  `VortexFilament.hmNorm_le_mul_norm`, `VortexFilament.projSet`, `VortexFilament.projMode`,
  `VortexFilament.projZero`, `VortexFilament.projPm1`, `VortexFilament.projHigh`,
  `VortexFilament.projLe1`, `VortexFilament.hmNorm_sq_eq_projZero_add_projPm1_add_projHigh_two`.

## References

* Masashi Aiki, Mitsuo Higaki, *Stability of the Shape for Circular Vortex Filaments under
  Non-Symmetric Perturbations*, arXiv:2602.18155 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Real and Complex 3D Euclidean Algebra -/

section Euclidean3D

/-- Componentwise complex conjugation on $\mathbb{C}^3$. -/
noncomputable def conjVec3 : E₃ ≃L[ℝ] E₃ where
  toFun x := WithLp.toLp 2 (fun i ↦ starRingEnd ℂ (x i))
  invFun x := WithLp.toLp 2 (fun i ↦ starRingEnd ℂ (x i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [Complex.real_smul]
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem conjVec3_apply (x : E₃) (i : Fin 3) : conjVec3 x i = starRingEnd ℂ (x i) := rfl

@[simp] theorem conjVec3_conjVec3 (x : E₃) : conjVec3 (conjVec3 x) = x := by ext i; simp

@[simp] theorem norm_conjVec3 (x : E₃) : ‖conjVec3 x‖ = ‖x‖ := by simp [EuclideanSpace.norm_eq]

@[simp] theorem conjVec3_smul (c : ℂ) (x : E₃) :
    conjVec3 (c • x) = starRingEnd ℂ c • conjVec3 x := by ext i; simp

/-- Canonical real-linear isometric embedding $\mathbb{R}^3 \hookrightarrow \mathbb{C}^3$. -/
noncomputable def ofRealE3 : R₃ →L[ℝ] E₃ :=
  LinearMap.mkContinuous
    { toFun v := WithLp.toLp 2 (fun i ↦ (v i : ℂ))
      map_add' _ _ := by ext i; simp
      map_smul' _ _ := by ext i; simp [Complex.real_smul] }
    1 fun _ ↦ by simp [EuclideanSpace.norm_eq]

@[simp] theorem ofRealE3_apply (v : R₃) (i : Fin 3) : ofRealE3 v i = (v i : ℂ) := rfl

@[simp] theorem norm_ofRealE3 (v : R₃) : ‖ofRealE3 v‖ = ‖v‖ := by simp [EuclideanSpace.norm_eq]

@[simp] theorem conjVec3_ofRealE3 (v : R₃) : conjVec3 (ofRealE3 v) = ofRealE3 v := by ext i; simp

theorem ofRealE3_injective : Function.Injective ofRealE3 := fun _ _ h ↦ by
  ext i; exact Complex.ofReal_injective (congrArg (fun x : E₃ ↦ x i) h)

@[simp] theorem inner_ofRealE3 (u v : R₃) :
    inner ℂ (ofRealE3 u) (ofRealE3 v) = (inner ℝ u v : ℂ) := by simp [PiLp.inner_apply, mul_comm]

/-- Componentwise real part on $\mathbb{C}^3$ into $\mathbb{R}^3$. -/
noncomputable def reE3 : E₃ →L[ℝ] R₃ where
  toFun x := WithLp.toLp 2 (fun i ↦ (x i).re)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [Complex.real_smul]
  cont := by fun_prop

/-- Componentwise imaginary part on $\mathbb{C}^3$ into $\mathbb{R}^3$. -/
noncomputable def imE3 : E₃ →L[ℝ] R₃ where
  toFun x := WithLp.toLp 2 (fun i ↦ (x i).im)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [Complex.real_smul]
  cont := by fun_prop

@[simp] theorem reE3_apply (x : E₃) (i : Fin 3) : reE3 x i = (x i).re := rfl

@[simp] theorem imE3_apply (x : E₃) (i : Fin 3) : imE3 x i = (x i).im := rfl

@[simp] theorem reE3_ofRealE3 (v : R₃) : reE3 (ofRealE3 v) = v := by ext i; simp

@[simp] theorem imE3_ofRealE3 (v : R₃) : imE3 (ofRealE3 v) = 0 := by ext i; simp

@[simp] theorem reE3_conjVec3 (x : E₃) : reE3 (conjVec3 x) = reE3 x := by ext i; simp

@[simp] theorem imE3_conjVec3 (x : E₃) : imE3 (conjVec3 x) = -imE3 x := by ext i; simp

theorem norm_reE3_le (x : E₃) : ‖reE3 x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [reE3_apply, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith [sq_nonneg (x i).im]

theorem eq_ofRealE3_iff_conjVec3_eq {x : E₃} : x = ofRealE3 (reE3 x) ↔ conjVec3 x = x := by
  refine ⟨fun hx ↦ by rw [hx]; exact conjVec3_ofRealE3 _, fun hx ↦ ?_⟩
  ext i; exact (Complex.conj_eq_iff_re.mp (congrArg (fun y : E₃ ↦ y i) hx)).symm

theorem norm_reE3_eq_of_conjVec3_eq {x : E₃} (hx : conjVec3 x = x) : ‖reE3 x‖ = ‖x‖ := by
  (conv_rhs => rw [eq_ofRealE3_iff_conjVec3_eq.mpr hx]); exact (norm_ofRealE3 (reE3 x)).symm

theorem ofRealE3_reE3_add_I_smul_imE3 (x : E₃) :
    ofRealE3 (reE3 x) + Complex.I • ofRealE3 (imE3 x) = x := by
  ext i; simp [Complex.re_add_im, mul_comm Complex.I]

/-- Standard orthonormal basis vector $e_i \in \mathbb{R}^3$. -/
noncomputable def e3Basis (i : Fin 3) : R₃ := EuclideanSpace.single i 1

/-- Standard orthonormal basis vector $e_i \in \mathbb{C}^3$. -/
noncomputable def e3CBasis (i : Fin 3) : E₃ := EuclideanSpace.single i 1

theorem e3Basis_def (i : Fin 3) : e3Basis i = EuclideanSpace.single i 1 := rfl

theorem e3CBasis_def (i : Fin 3) : e3CBasis i = EuclideanSpace.single i 1 := rfl

@[simp] theorem e3Basis_apply (i j : Fin 3) : e3Basis i j = if i = j then 1 else 0 := by
  simp [e3Basis, PiLp.single_apply, eq_comm]

@[simp] theorem e3CBasis_apply (i j : Fin 3) : e3CBasis i j = if i = j then 1 else 0 := by
  simp [e3CBasis, PiLp.single_apply, eq_comm]

@[simp] theorem ofRealE3_e3Basis (i : Fin 3) : ofRealE3 (e3Basis i) = e3CBasis i := by
  ext j; simp [apply_ite Complex.ofReal]

@[simp] theorem norm_e3Basis (i : Fin 3) : ‖e3Basis i‖ = 1 := by simp [e3Basis]

@[simp] theorem norm_e3CBasis (i : Fin 3) : ‖e3CBasis i‖ = 1 := by simp [e3CBasis]

@[simp] theorem inner_e3Basis (i j : Fin 3) :
    inner ℝ (e3Basis i) (e3Basis j) = if i = j then (1 : ℝ) else 0 := by
  simp only [e3Basis, EuclideanSpace.inner_single_left, PiLp.single_apply]; split_ifs <;> simp_all

@[simp] theorem inner_e3CBasis (i j : Fin 3) :
    inner ℂ (e3CBasis i) (e3CBasis j) = if i = j then (1 : ℂ) else 0 := by
  simp only [e3CBasis, EuclideanSpace.inner_single_left, PiLp.single_apply]; split_ifs <;> simp_all

private lemma lagrange_cross_raw_C (a b : E₃) :
    ‖WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)‖ ^ 2 + ‖inner ℂ b a‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, ← Complex.normSq_eq_norm_sq]
  simp only [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, cross_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, RCLike.inner_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]; ring

private lemma norm_cross_raw_le_C (a b : E₃) :
    ‖WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)‖ ≤ 1 * ‖a‖ * ‖b‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (by nlinarith [lagrange_cross_raw_C a b, sq_nonneg ‖inner ℂ b a‖])

private lemma norm_cross_raw_le_R (a b : R₃) :
    ‖WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)‖ ≤ 1 * ‖a‖ * ‖b‖ := by
  have hid : ‖WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)‖ ^ 2 + (inner ℝ a b) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, cross_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      RCLike.inner_apply, conj_trivial]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (by nlinarith [sq_nonneg (inner ℝ a b)])

/-- Complex bilinear cross product on $\mathbb{C}^3$. -/
noncomputable def crossC3 : E₃ →L[ℂ] E₃ →L[ℂ] E₃ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (fun a b ↦ WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp))
    (fun _ _ _ ↦ by ext i; simp) (fun _ _ _ ↦ by ext i; simp)
    (fun _ _ _ ↦ by ext i; simp) (fun _ _ _ ↦ by ext i; simp)) 1 (by exact norm_cross_raw_le_C)

/-- Real Euclidean cross product on $\mathbb{R}^3$. -/
noncomputable def crossR3 : R₃ →L[ℝ] R₃ →L[ℝ] R₃ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun a b ↦ WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp))
    (fun _ _ _ ↦ by ext i; simp) (fun _ _ _ ↦ by ext i; simp)
    (fun _ _ _ ↦ by ext i; simp) (fun _ _ _ ↦ by ext i; simp)) 1 (by exact norm_cross_raw_le_R)

@[simp] theorem crossC3_apply (a b : E₃) (i : Fin 3) : crossC3 a b i = (a.ofLp ⨯₃ b.ofLp) i := rfl

@[simp] theorem crossR3_apply (a b : R₃) (i : Fin 3) : crossR3 a b i = (a.ofLp ⨯₃ b.ofLp) i := rfl

theorem hermitian_lagrange_crossC3 (a b : E₃) :
    ‖crossC3 a b‖ ^ 2 + ‖inner ℂ b a‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := lagrange_cross_raw_C a b

theorem norm_crossC3_le (a b : E₃) : ‖crossC3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  simpa [crossC3] using norm_cross_raw_le_C a b

theorem opNorm_crossC3_le : ‖crossC3‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one norm_cross_raw_le_C

theorem norm_crossR3_le (a b : R₃) : ‖crossR3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  simpa [crossR3] using norm_cross_raw_le_R a b

theorem opNorm_crossR3_le : ‖crossR3‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one norm_cross_raw_le_R

theorem crossC3_anticomm (a b : E₃) : crossC3 a b = -crossC3 b a := by
  ext i; exact neg_eq_iff_eq_neg.mp (congrArg (fun x : Fin 3 → ℂ ↦ x i) (cross_anticomm _ _))

theorem crossR3_anticomm (a b : R₃) : crossR3 a b = -crossR3 b a := by
  ext i; exact neg_eq_iff_eq_neg.mp (congrArg (fun x : Fin 3 → ℝ ↦ x i) (cross_anticomm _ _))

@[simp] theorem crossC3_self (a : E₃) : crossC3 a a = 0 := by ext i; simp

@[simp] theorem crossR3_self (a : R₃) : crossR3 a a = 0 := by ext i; simp

@[simp] theorem conjVec3_crossC3 (a b : E₃) :
    conjVec3 (crossC3 a b) = crossC3 (conjVec3 a) (conjVec3 b) := by
  ext i; fin_cases i <;> simp [cross_apply]

@[simp] theorem crossC3_ofRealE3 (u v : R₃) :
    crossC3 (ofRealE3 u) (ofRealE3 v) = ofRealE3 (crossR3 u v) := by
  ext i; fin_cases i <;> simp [cross_apply]

theorem crossC3_crossC3_self (a b : E₃) :
    crossC3 (crossC3 a b) a = inner ℂ (conjVec3 a) a • b - inner ℂ (conjVec3 a) b • a := by
  ext i; fin_cases i <;> · simp [cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem crossR3_crossR3_self (a b : R₃) :
    crossR3 (crossR3 a b) a = (‖a‖ ^ 2) • b - inner ℝ a b • a := by
  ext i; rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> · simp [cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring

@[simp] theorem inner_crossR3_self_left (a b : R₃) : inner ℝ (crossR3 a b) a = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply]; ring

@[simp] theorem inner_crossR3_self_right (a b : R₃) : inner ℝ (crossR3 a b) b = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply]; ring

@[simp] theorem inner_self_crossR3_left (a b : R₃) : inner ℝ a (crossR3 a b) = 0 := by
  rw [real_inner_comm, inner_crossR3_self_left]

@[simp] theorem inner_self_crossR3_right (a b : R₃) : inner ℝ b (crossR3 a b) = 0 := by
  rw [real_inner_comm, inner_crossR3_self_right]

/-- Action of a $3 \times 3$ real matrix on $\mathbb{R}^3$. -/
noncomputable def matMulR3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : R₃ →L[ℝ] R₃ where
  toFun v := WithLp.toLp 2 (Q.mulVec v.ofLp)
  map_add' _ _ := by ext i; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_smul]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi_iff.mpr fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      (by fun_prop : Continuous fun v : R₃ ↦ Q i 0 * v 0 + Q i 1 * v 1 + Q i 2 * v 2))

/-- Action of a $3 \times 3$ real matrix on $\mathbb{C}^3$. -/
noncomputable def matMulC3 (Q : Matrix (Fin 3) (Fin 3) ℝ) : E₃ →L[ℂ] E₃ where
  toFun v := WithLp.toLp 2 ((Q.map Complex.ofReal).mulVec v.ofLp)
  map_add' _ _ := by ext i; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_smul]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp (continuous_pi_iff.mpr fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      (by fun_prop : Continuous fun v : E₃ ↦
        (Q i 0 : ℂ) * v 0 + (Q i 1 : ℂ) * v 1 + (Q i 2 : ℂ) * v 2))

@[simp] theorem matMulR3_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : R₃) (i : Fin 3) :
    matMulR3 Q v i = ∑ j : Fin 3, Q i j * v j := rfl

@[simp] theorem matMulC3_apply (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : E₃) (i : Fin 3) :
    matMulC3 Q v i = ∑ j : Fin 3, (Q i j : ℂ) * v j := rfl

@[simp] theorem matMulR3_one : matMulR3 1 = ContinuousLinearMap.id ℝ R₃ := by
  ext v i; simp only [matMulR3_apply, ContinuousLinearMap.id_apply, Matrix.one_apply,
    Fin.sum_univ_three]; fin_cases i <;> simp

theorem matMulR3_mul (P Q : Matrix (Fin 3) (Fin 3) ℝ) :
    matMulR3 (P * Q) = (matMulR3 P).comp (matMulR3 Q) := by
  ext v i; exact congrArg (fun f : Fin 3 → ℝ ↦ f i) (Matrix.mulVec_mulVec v.ofLp P Q).symm

@[simp] theorem matMulC3_one : matMulC3 1 = ContinuousLinearMap.id ℂ E₃ := by
  ext v i; simp only [matMulC3_apply, ContinuousLinearMap.id_apply, Matrix.one_apply,
    Fin.sum_univ_three]; fin_cases i <;> simp

theorem matMulC3_mul (P Q : Matrix (Fin 3) (Fin 3) ℝ) :
    matMulC3 (P * Q) = (matMulC3 P).comp (matMulC3 Q) := by
  ext v i
  have hmap : (P * Q).map Complex.ofReal = P.map Complex.ofReal * Q.map Complex.ofReal := by
    ext a b; simp [Matrix.mul_apply]
  have hmv := congrArg (fun f : Fin 3 → ℂ ↦ f i)
    (Matrix.mulVec_mulVec v.ofLp (P.map Complex.ofReal) (Q.map Complex.ofReal))
  simp only [ContinuousLinearMap.comp_apply, matMulC3_apply]; rw [← hmap] at hmv; exact hmv.symm

@[simp] theorem matMulC3_ofRealE3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : R₃) :
    matMulC3 Q (ofRealE3 v) = ofRealE3 (matMulR3 Q v) := by ext i; simp

@[simp] theorem reE3_matMulC3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : E₃) :
    reE3 (matMulC3 Q v) = matMulR3 Q (reE3 v) := by ext i; simp

@[simp] theorem imE3_matMulC3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : E₃) :
    imE3 (matMulC3 Q v) = matMulR3 Q (imE3 v) := by ext i; simp

@[simp] theorem conjVec3_matMulC3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : E₃) :
    conjVec3 (matMulC3 Q v) = matMulC3 Q (conjVec3 v) := by ext i; simp

theorem norm_matMulR3_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : R₃) : ‖matMulR3 Q v‖ = ‖v‖ := by
  simpa [matMulR3] using norm_toLp_mulVec_of_mem_orthogonalGroup hQ v.ofLp

theorem norm_matMulC3_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : E₃) : ‖matMulC3 Q v‖ = ‖v‖ := by
  have heq : (matMulC3 Q v).ofLp = mulVecComplex Q v.ofLp := by
    ext i; simp [mulVecComplex_apply]
  rw [← norm_toLp_mulVecComplex_of_mem_orthogonalGroup hQ v.ofLp, ← heq]

theorem crossR3_matMulR3_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : R₃) :
    crossR3 (matMulR3 Q u) (matMulR3 Q v) = Q.det • matMulR3 Q (crossR3 u v) := by
  have htriple : ∀ w : Fin 3 → ℝ,
      (Q.mulVec u.ofLp ⨯₃ Q.mulVec v.ofLp) ⬝ᵥ Q.mulVec w = Q.det * ((u.ofLp ⨯₃ v.ofLp) ⬝ᵥ w) :=
    fun w ↦ by
      simp only [Matrix.mulVec, dotProduct, cross_apply, Matrix.det_fin_three, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]; ring
  set d : Fin 3 → ℝ := Q.mulVec u.ofLp ⨯₃ Q.mulVec v.ofLp - Q.det • Q.mulVec (u.ofLp ⨯₃ v.ofLp)
  have hQQt : Q * Qᵀ = 1 := hQ.2
  have hd_mul : Q.mulVec (Qᵀ.mulVec d) = d := by rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
  have hd_dot : d ⬝ᵥ d = 0 := by
    calc d ⬝ᵥ d = (Q.mulVec u.ofLp ⨯₃ Q.mulVec v.ofLp) ⬝ᵥ Q.mulVec (Qᵀ.mulVec d) -
          Q.det * (Q.mulVec (u.ofLp ⨯₃ v.ofLp) ⬝ᵥ Q.mulVec (Qᵀ.mulVec d)) := by
            conv_lhs => rhs; rw [← hd_mul]
            simp only [d, sub_dotProduct, smul_dotProduct, smul_eq_mul, hd_mul]
      _ = 0 := by
        rw [htriple, dotProduct_mulVec_of_mem_orthogonalGroup hQ, sub_self]
  have hnorm : ‖WithLp.toLp 2 d‖ = 0 := by rw [norm_toLp_real, hd_dot, Real.sqrt_zero]
  ext i; exact sub_eq_zero.mp (congrArg (fun x : Fin 3 → ℝ ↦ x i)
    (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm)))

theorem crossR3_matMulR3_of_mem_specialOrthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : R₃) :
    crossR3 (matMulR3 Q u) (matMulR3 Q v) = matMulR3 Q (crossR3 u v) := by
  ext i; exact congrArg (fun f : Fin 3 → ℝ ↦ f i)
    (cross_mulVec_of_mem_specialOrthogonalGroup hQ u.ofLp v.ofLp)

theorem crossC3_matMulC3_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (a b : E₃) :
    crossC3 (matMulC3 Q a) (matMulC3 Q b) = (Q.det : ℂ) • matMulC3 Q (crossC3 a b) := by
  conv_lhs => rw [← ofRealE3_reE3_add_I_smul_imE3 a, ← ofRealE3_reE3_add_I_smul_imE3 b]
  conv_rhs => rw [← ofRealE3_reE3_add_I_smul_imE3 a, ← ofRealE3_reE3_add_I_smul_imE3 b]
  simp only [map_add, map_smul, add_apply, smul_apply, matMulC3_ofRealE3, crossC3_ofRealE3,
    crossR3_matMulR3_of_mem_orthogonalGroup hQ, ← Complex.coe_smul, smul_add, smul_smul]
  rw [mul_comm (Q.det : ℂ) Complex.I, mul_comm (Q.det : ℂ) (Complex.I * Complex.I), mul_assoc]

theorem crossC3_matMulC3_of_mem_specialOrthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : E₃) :
    crossC3 (matMulC3 Q a) (matMulC3 Q b) = matMulC3 Q (crossC3 a b) := by
  have hdet : Q.det = 1 := hQ.2
  rw [crossC3_matMulC3_of_mem_orthogonalGroup hQ.1, hdet, Complex.ofReal_one, one_smul]

/-- Rotation matrix by angle $\alpha$ about the $z$-axis ($e_2$). -/
noncomputable def rotZ (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos α | 0, 1 => -Real.sin α | 1, 0 => Real.sin α
    | 1, 1 => Real.cos α | 2, 2 => 1            | _, _ => 0

theorem rotZ_def (α : ℝ) : rotZ α = Matrix.of (fun i j ↦ match i, j with
    | 0, 0 => Real.cos α | 0, 1 => -Real.sin α | 1, 0 => Real.sin α
    | 1, 1 => Real.cos α | 2, 2 => 1            | _, _ => 0) := rfl

@[simp] theorem rotZ_apply (α : ℝ) (i j : Fin 3) :
    rotZ α i j = match i, j with
      | 0, 0 => Real.cos α | 0, 1 => -Real.sin α | 1, 0 => Real.sin α
      | 1, 1 => Real.cos α | 2, 2 => 1            | _, _ => 0 := rfl

/-- Rotation matrix by angle $\alpha$ about the $y$-axis ($e_1$). -/
noncomputable def rotY (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos α | 0, 2 => Real.sin α | 1, 1 => 1
    | 2, 0 => -Real.sin α | 2, 2 => Real.cos α | _, _ => 0

theorem rotY_def (α : ℝ) : rotY α = Matrix.of (fun i j ↦ match i, j with
    | 0, 0 => Real.cos α | 0, 2 => Real.sin α | 1, 1 => 1
    | 2, 0 => -Real.sin α | 2, 2 => Real.cos α | _, _ => 0) := rfl

@[simp] theorem rotY_apply (α : ℝ) (i j : Fin 3) :
    rotY α i j = match i, j with
      | 0, 0 => Real.cos α | 0, 2 => Real.sin α | 1, 1 => 1
      | 2, 0 => -Real.sin α | 2, 2 => Real.cos α | _, _ => 0 := rfl

theorem rotZ_mem_specialOrthogonalGroup (α : ℝ) :
    rotZ α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]; refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.cos_sq_add_sin_sq α]
  · simp [Matrix.det_fin_three, rotZ]; nlinarith [Real.cos_sq_add_sin_sq α]

theorem rotY_mem_specialOrthogonalGroup (α : ℝ) :
    rotY α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]; refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.cos_sq_add_sin_sq α]
  · simp [Matrix.det_fin_three, rotY]; nlinarith [Real.cos_sq_add_sin_sq α]

@[simp] theorem rotZ_zero : rotZ 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ]

theorem rotZ_add (α β : ℝ) : rotZ (α + β) = rotZ α * rotZ β := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

theorem rotZ_e3Basis_two (α : ℝ) : matMulR3 (rotZ α) (e3Basis 2) = e3Basis 2 := by
  ext i; fin_cases i <;> simp [rotZ]

theorem rotY_e3Basis_two (α : ℝ) :
    matMulR3 (rotY α) (e3Basis 2) = Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2 := by
  ext i; fin_cases i <;> simp [rotY]

end Euclidean3D

/-! ### 2. Real Periodic Sobolev Curves and Orthogonal Matrix Action -/

section IsRealPeriodic

/-- Conjugate-symmetry predicate characterizing real-valued periodic Sobolev curves in
`CircleSobolev s (EuclideanSpace ℂ (Fin 3))`: $u_{-n} = \overline{u_n}$. -/
def IsRealPeriodic {s : ℝ} (u : CircleSobolev s E₃) : Prop :=
  ∀ (n : ℤ) (i : Fin 3), u.coeff (-n) i = starRingEnd ℂ (u.coeff n i)

theorem isRealPeriodic_def {s : ℝ} (u : CircleSobolev s E₃) : IsRealPeriodic u ↔
    ∀ (n : ℤ) (i : Fin 3), u.coeff (-n) i = starRingEnd ℂ (u.coeff n i) := Iff.rfl

@[simp] theorem isRealPeriodic_iff {s : ℝ} {u : CircleSobolev s E₃} : IsRealPeriodic u ↔
    ∀ (n : ℤ) (i : Fin 3), u.coeff (-n) i = starRingEnd ℂ (u.coeff n i) := Iff.rfl

theorem isRealPeriodic_iff_conjVec3 {s : ℝ} {u : CircleSobolev s E₃} :
    IsRealPeriodic u ↔ ∀ n : ℤ, u.coeff (-n) = conjVec3 (u.coeff n) := by
  simp only [isRealPeriodic_iff]
  exact ⟨fun h n ↦ by ext i; exact h n i, fun h n i ↦ congrArg (fun x ↦ x i) (h n)⟩

theorem isRealPeriodic_zero {s : ℝ} : IsRealPeriodic (0 : CircleSobolev s E₃) :=
  fun _ _ ↦ by simp

theorem IsRealPeriodic.add {s : ℝ} {u v : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (hv : IsRealPeriodic v) : IsRealPeriodic (u + v) := fun n i ↦ by simp [hu n i, hv n i]

theorem IsRealPeriodic.sub {s : ℝ} {u v : CircleSobolev s E₃} (hu : IsRealPeriodic u)
    (hv : IsRealPeriodic v) : IsRealPeriodic (u - v) := fun n i ↦ by simp [hu n i, hv n i]

theorem IsRealPeriodic.neg {s : ℝ} {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) :
    IsRealPeriodic (-u) := fun n i ↦ by simp [hu n i]

theorem IsRealPeriodic.smul_real {s : ℝ} (r : ℝ) {u : CircleSobolev s E₃}
    (hu : IsRealPeriodic u) : IsRealPeriodic (r • u) :=
  fun n i ↦ by simp [hu n i, Complex.real_smul]

theorem isRealPeriodic_sum {s : ℝ} {ι : Type*} (S : Finset ι) (u : ι → CircleSobolev s E₃)
    (hu : ∀ j ∈ S, IsRealPeriodic (u j)) : IsRealPeriodic (∑ j ∈ S, u j) := fun n i ↦ by
  simp only [coeff_sum, Finset.sum_apply, WithLp.ofLp_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj ↦ hu j hj n i

theorem IsRealPeriodic.inclusion {s t : ℝ} (h : t ≤ s) {u : CircleSobolev s E₃}
    (hu : IsRealPeriodic u) : IsRealPeriodic (CircleSobolev.inclusion h u) :=
  fun n i ↦ by simp [hu n i]

theorem IsRealPeriodic.derivative (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + 1 ≤ t)
    {u : CircleSobolev t E₃} (hu : IsRealPeriodic u) :
    IsRealPeriodic (CircleSobolev.derivative L h u) := fun n i ↦ by
  simp only [coeff_derivative, PiLp.smul_apply, smul_eq_mul, map_mul, map_div₀, map_intCast,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg, hu n i]; ring

theorem IsRealPeriodic.rotate {L s : ℝ} (θ : AddCircle L) {u : CircleSobolev s E₃}
    (hu : IsRealPeriodic u) : IsRealPeriodic (CircleSobolev.rotate θ u) := fun n i ↦ by
  simp only [coeff_rotate, PiLp.smul_apply, smul_eq_mul, map_mul, hu n i, AddCircle.fourier_neg]

theorem isRealPeriodic_single_zero_ofRealE3 {s : ℝ} (v : R₃) :
    IsRealPeriodic (single (s := s) 0 (ofRealE3 v)) := fun n i ↦ by
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

theorem isRealPeriodic_single_add_neg {s : ℝ} (n : ℤ) (v : E₃) :
    IsRealPeriodic (single (s := s) n v + single (-n) (conjVec3 v)) := fun m i ↦ by
  simp only [coeff_add, Pi.add_apply, coeff_single, PiLp.add_apply, Pi.single_apply,
    conjVec3_apply, map_add, apply_ite (fun x : E₃ ↦ x i), PiLp.zero_apply]
  split_ifs <;> simp [add_comm] <;> omega

theorem isClosed_isRealPeriodic (s : ℝ) : IsClosed {u : CircleSobolev s E₃ | IsRealPeriodic u} := by
  have heq : {u : CircleSobolev s E₃ | IsRealPeriodic u} = ⋂ (n : ℤ) (i : Fin 3),
      {u | (coeffCLM (-n) u : E₃) i = starRingEnd ℂ ((coeffCLM n u : E₃) i)} := by
    ext u; simp [isRealPeriodic_iff]
  rw [heq]; refine isClosed_iInter fun n ↦ isClosed_iInter fun i ↦ ?_
  have hc (k : ℤ) : Continuous fun u : CircleSobolev s E₃ ↦ (coeffCLM k u : E₃) i :=
    (PiLp.continuous_apply 2 _ i).comp (coeffCLM k).continuous
  exact isClosed_eq (hc (-n)) (Complex.conjCLE.continuous.comp (hc n))

/-- For $s > 1/2$, $u$ is real periodic iff every component of `toContinuousMap` is real-valued. -/
theorem isRealPeriodic_iff_forall_im_eq_zero (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s E₃) :
    IsRealPeriodic u ↔ ∀ (θ : AddCircle L) (i : Fin 3), (toContinuousMap L hs u θ i).im = 0 := by
  refine ⟨fun hu θ i ↦ ?_, fun him ↦ isRealPeriodic_iff_conjVec3.mpr fun n ↦ ?_⟩
  · have hsum : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • u.coeff n) (toContinuousMap L hs u θ)
    := by
      simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
        ContinuousMap.const_apply] using
        (hasSum_toContinuousMap L hs u).mapL (ContinuousMap.evalCLM ℂ θ)
    have hconj := hsum.mapL conjVec3.toContinuousLinearMap
    have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hsum
    have hterm (n : ℤ) : conjVec3 (AddCircle.fourier n θ • u.coeff n) =
      AddCircle.fourier (-n) θ • u.coeff (-n) := by
      rw [conjVec3_smul, isRealPeriodic_iff_conjVec3.mp hu n, ← AddCircle.fourier_neg]
    simp only [Function.comp_def, Equiv.neg_apply] at hneg
    simp_rw [ContinuousLinearEquiv.coe_coe, hterm] at hconj
    exact Complex.conj_eq_iff_im.mp (congrArg (fun x : E₃ ↦ x i) (hconj.unique hneg))
  · have hfix (θ : AddCircle L) : conjVec3 (toContinuousMap L hs u θ) = toContinuousMap L hs u θ :=
      by ext i; exact Complex.conj_eq_iff_im.mpr (him θ i)
    have hint : MeasureTheory.Integrable (fun θ : AddCircle L ↦
        AddCircle.fourier (-n) θ • toContinuousMap L hs u θ) AddCircle.haarAddCircle :=
      ((map_continuous (AddCircle.fourier (-n))).smul
        (toContinuousMap L hs u).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [← fourierCoeff_toContinuousMap L hs u (-n), ← fourierCoeff_toContinuousMap L hs u n,
      AddCircle.fourierCoeff, AddCircle.fourierCoeff, neg_neg]
    have hc : conjVec3 (∫ θ : AddCircle L, AddCircle.fourier (-n) θ • toContinuousMap L hs u θ
          ∂AddCircle.haarAddCircle) =
        ∫ θ : AddCircle L, conjVec3 (AddCircle.fourier (-n) θ • toContinuousMap L hs u θ)
          ∂AddCircle.haarAddCircle := (conjVec3.toContinuousLinearMap.integral_comp_comm hint).symm
    rw [hc]; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [conjVec3_smul, hfix θ, ← AddCircle.fourier_neg, neg_neg]

/-- Real continuous representative $\theta \mapsto \mathrm{Re}(u(\theta)) \in \mathbb{R}^3$. -/
noncomputable def realRep (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s E₃) : C(AddCircle L, R₃) :=
  ⟨fun θ ↦ reE3 (toContinuousMap L hs u θ),
    reE3.continuous.comp (toContinuousMap L hs u).continuous⟩

@[simp] theorem realRep_apply (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s E₃) (θ : AddCircle L) :
    realRep L hs u θ = reE3 (toContinuousMap L hs u θ) := rfl

theorem toContinuousMap_eq_ofRealE3_realRep (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) (θ : AddCircle L) :
    toContinuousMap L hs u θ = ofRealE3 (realRep L hs u θ) := by
  ext i; exact Complex.ext rfl ((isRealPeriodic_iff_forall_im_eq_zero L hs u).mp hu θ i)

theorem weight_mul_norm_matMulC3_le {s : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (n : ℤ) (x : E₃) :
    weight s n * ‖matMulC3 Q x‖ ≤ ‖matMulC3 Q‖ * (weight s n * ‖x‖) := calc
  weight s n * ‖matMulC3 Q x‖ ≤ weight s n * (‖matMulC3 Q‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left ((matMulC3 Q).le_opNorm _) (weight_nonneg s n)
  _ = ‖matMulC3 Q‖ * (weight s n * ‖x‖) := by ring

/-- Action of a $3 \times 3$ real matrix $Q$ on `CircleSobolev s (EuclideanSpace ℂ (Fin 3))`. -/
noncomputable def matMulSobolevC3 {s : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    CircleSobolev s E₃ →L[ℂ] CircleSobolev s E₃ :=
  LinearMap.mkContinuous
    { toFun u := ⟨fun n ↦ matMulC3 Q (u.coeff n),
        memℓp_of_forall_le fun n ↦ weight_mul_norm_matMulC3_le Q n (u.coeff n)⟩
      map_add' _ _ := CircleSobolev.ext (funext fun _ ↦ map_add (matMulC3 Q) _ _)
      map_smul' _ _ := CircleSobolev.ext (funext fun _ ↦ map_smul (matMulC3 Q) _ _) }
    ‖matMulC3 Q‖ fun u ↦ norm_le_of_forall_le (C := ‖matMulC3 Q‖)
      fun n ↦ weight_mul_norm_matMulC3_le Q n (u.coeff n)

@[simp] theorem coeff_matMulSobolevC3 {s : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (u : CircleSobolev s E₃) (n : ℤ) : (matMulSobolevC3 Q u).coeff n = matMulC3 Q (u.coeff n) :=
  rfl

@[simp] theorem matMulSobolevC3_one {s : ℝ} :
    (matMulSobolevC3 1 : CircleSobolev s E₃ →L[ℂ] _) = ContinuousLinearMap.id ℂ _ := by
  ext u n i; simp

theorem matMulSobolevC3_mul {s : ℝ} (P Q : Matrix (Fin 3) (Fin 3) ℝ) (u : CircleSobolev s E₃) :
    matMulSobolevC3 (P * Q) u = matMulSobolevC3 P (matMulSobolevC3 Q u) :=
  CircleSobolev.ext (funext fun n ↦ by simp [matMulC3_mul])

@[simp] theorem inclusion_matMulSobolevC3 {s t : ℝ} (h : t ≤ s) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (u : CircleSobolev s E₃) : CircleSobolev.inclusion h (matMulSobolevC3 Q u) =
      matMulSobolevC3 Q (CircleSobolev.inclusion h u) := CircleSobolev.ext (funext fun n ↦ by simp)

@[simp] theorem derivative_matMulSobolevC3 (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + 1 ≤ t)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : CircleSobolev t E₃) :
    CircleSobolev.derivative L h (matMulSobolevC3 Q u) =
      matMulSobolevC3 Q (CircleSobolev.derivative L h u) :=
  CircleSobolev.ext (funext fun n ↦ by simp)

@[simp] theorem rotate_matMulSobolevC3 {L s : ℝ} (θ : AddCircle L)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : CircleSobolev s E₃) :
    CircleSobolev.rotate θ (matMulSobolevC3 Q u) =
      matMulSobolevC3 Q (CircleSobolev.rotate θ u) := CircleSobolev.ext (funext fun n ↦ by simp)

@[simp] theorem toContinuousMap_matMulSobolevC3 (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : CircleSobolev s E₃) (θ : AddCircle L) :
    toContinuousMap L hs (matMulSobolevC3 Q u) θ = matMulC3 Q (toContinuousMap L hs u θ) := by
  have hsum : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • u.coeff n) (toContinuousMap L hs u θ)
    := by
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply] using
      (hasSum_toContinuousMap L hs u).mapL (ContinuousMap.evalCLM ℂ θ)
  have hsumQ : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • (matMulSobolevC3 Q u).coeff n)
      (toContinuousMap L hs (matMulSobolevC3 Q u) θ) := by
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply] using
      (hasSum_toContinuousMap L hs (matMulSobolevC3 Q u)).mapL (ContinuousMap.evalCLM ℂ θ)
  exact hsumQ.unique (by simpa [map_smul] using hsum.mapL (matMulC3 Q))

theorem IsRealPeriodic.matMulSobolevC3 {s : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) : IsRealPeriodic (matMulSobolevC3 Q u) := by
  rw [isRealPeriodic_iff_conjVec3] at hu ⊢; intro n; simp [hu n]

theorem realRep_matMulSobolevC3 (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : CircleSobolev s E₃) (θ : AddCircle L) :
    realRep L hs (matMulSobolevC3 Q u) θ = matMulR3 Q (realRep L hs u θ) := by simp

theorem norm_matMulSobolevC3_of_mem_orthogonalGroup {s : ℝ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u : CircleSobolev s E₃) :
    ‖matMulSobolevC3 Q u‖ = ‖u‖ := by
  have h1 : ‖matMulSobolevC3 Q u‖ ≤ 1 * ‖u‖ := norm_le_of_forall_le fun n ↦ by
    rw [one_mul, coeff_matMulSobolevC3, norm_matMulC3_of_mem_orthogonalGroup hQ]
  have h2 : ‖u‖ ≤ 1 * ‖matMulSobolevC3 Q u‖ := norm_le_of_forall_le fun n ↦ by
    rw [one_mul, coeff_matMulSobolevC3, norm_matMulC3_of_mem_orthogonalGroup hQ]
  linarith

end IsRealPeriodic

/-! ### 3. Normalized $L^2(\mathbb{T}_L)$ and $H^m(\mathbb{T}_L)$ Norms and Mode Projections -/

section SobolevNormsAndProjections

section GeneralSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Normalized $L^2(\mathbb{T}_L)$ norm $\sqrt{L}\,\|u\|_{H^0}$. -/
noncomputable def l2Norm (L : ℝ) (u : CircleSobolev 0 E) : ℝ := Real.sqrt L * ‖u‖

theorem l2Norm_def (L : ℝ) (u : CircleSobolev 0 E) : l2Norm L u = Real.sqrt L * ‖u‖ := rfl

@[simp] theorem l2Norm_zero (L : ℝ) : l2Norm L (0 : CircleSobolev 0 E) = 0 := by simp [l2Norm]

theorem l2Norm_sq {L : ℝ} (hL : 0 ≤ L) (u : CircleSobolev 0 E) :
    l2Norm L u ^ 2 = L * ‖u‖ ^ 2 := by rw [l2Norm_def, mul_pow, Real.sq_sqrt hL]

@[simp] theorem l2Norm_rotate {L : ℝ} (θ : AddCircle L) (u : CircleSobolev 0 E) :
    l2Norm L (CircleSobolev.rotate θ u) = l2Norm L u := by simp [l2Norm_def]

theorem weight_mul_norm_derivIter_le (L : ℝ) [hL : Fact (0 < L)] (j : ℕ) {s t : ℝ}
    (h : s + j ≤ t) (n : ℤ) (x : E) :
    weight s n * ‖((2 * π * I * n / L : ℂ) ^ j) • x‖ ≤
      (2 * π / L) ^ j * (weight t n * ‖x‖) := by
  have hw : weight s n * |(n : ℝ)| ^ j ≤ weight t n := calc
    weight s n * |(n : ℝ)| ^ j ≤ weight s n * (1 + |(n : ℝ)|) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (le_add_of_nonneg_left zero_le_one) j) (weight_nonneg s n)
    _ = weight s n * weight (j : ℝ) n := by rw [weight_def (j : ℝ), Real.rpow_natCast]
    _ = weight (s + j) n := (weight_add s j n).symm
    _ ≤ weight t n := weight_le_weight h n
  have hpi : 0 ≤ 2 * π / L := div_nonneg (by positivity) hL.out.le
  rw [norm_smul, norm_pow, norm_two_pi_I_mul_intCast_div hL.out, mul_pow]
  calc weight s n * ((2 * π / L) ^ j * |(n : ℝ)| ^ j * ‖x‖)
      = (2 * π / L) ^ j * (weight s n * |(n : ℝ)| ^ j * ‖x‖) := by ring
    _ ≤ (2 * π / L) ^ j * (weight t n * ‖x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg x)) (pow_nonneg hpi j)

/-- Iterated $j$-th spatial derivative $\partial_x^j : H^t(\mathbb{T}_L) \to H^s(\mathbb{T}_L)$
for $s + j \le t$. -/
noncomputable def derivIter (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t) :
    CircleSobolev t E →L[ℂ] CircleSobolev s E :=
  LinearMap.mkContinuous
    { toFun u := ⟨fun n ↦ ((2 * π * I * n / L : ℂ) ^ j) • u.coeff n,
        memℓp_of_forall_le fun n ↦ weight_mul_norm_derivIter_le L j h n (u.coeff n)⟩
      map_add' _ _ := CircleSobolev.ext (funext fun _ ↦ smul_add _ _ _)
      map_smul' c _ := CircleSobolev.ext (funext fun _ ↦ smul_comm _ c _) }
    ((2 * π / L) ^ j) fun u ↦ norm_le_of_forall_le (C := (2 * π / L) ^ j)
      fun n ↦ weight_mul_norm_derivIter_le L j h n (u.coeff n)

@[simp] theorem coeff_derivIter (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    (u : CircleSobolev t E) (n : ℤ) :
    (derivIter L j h u).coeff n = ((2 * π * I * n / L : ℂ) ^ j) • u.coeff n := rfl

theorem norm_derivIter_le (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    (u : CircleSobolev t E) : ‖derivIter L j h u‖ ≤ (2 * π / L) ^ j * ‖u‖ :=
  norm_le_of_forall_le (C := (2 * π / L) ^ j) fun n ↦
    weight_mul_norm_derivIter_le L j h n (u.coeff n)

@[simp] theorem derivIter_zero (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + (0 : ℕ) ≤ t) :
    (derivIter L 0 h : CircleSobolev t E →L[ℂ] CircleSobolev s E) =
      CircleSobolev.inclusion (by simpa using h) := by ext u n; simp

@[simp] theorem derivIter_one (L : ℝ) [Fact (0 < L)] {s t : ℝ} (h : s + (1 : ℕ) ≤ t) :
    (derivIter L 1 h : CircleSobolev t E →L[ℂ] CircleSobolev s E) =
      CircleSobolev.derivative L (by simpa using h) := by ext u n; simp

theorem derivIter_succ (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + (j + 1 : ℕ) ≤ t)
    (u : CircleSobolev t E) :
    derivIter L (j + 1) h u = CircleSobolev.derivative L (show s + 1 ≤ s + 1 by linarith)
      (derivIter L j (by push_cast at h ⊢; linarith) u) :=
  CircleSobolev.ext (funext fun n ↦ by simp [pow_succ', mul_smul])

@[simp] theorem derivIter_rotate (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    (θ : AddCircle L) (u : CircleSobolev t E) :
    derivIter L j h (CircleSobolev.rotate θ u) = CircleSobolev.rotate θ (derivIter L j h u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_); simp only [coeff_derivIter, coeff_rotate]
  rw [smul_comm]

@[simp] theorem derivIter_inclusion (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t r : ℝ} (h : s + j ≤ t)
    (htr : t ≤ r) (u : CircleSobolev r E) :
    derivIter L j h (CircleSobolev.inclusion htr u) = derivIter L j (h.trans htr) u :=
  CircleSobolev.ext (funext fun n ↦ by simp)

theorem inclusion_derivIter (L : ℝ) [Fact (0 < L)] (j : ℕ) {r s t : ℝ} (hrs : r ≤ s)
    (h : s + j ≤ t) (u : CircleSobolev t E) :
    CircleSobolev.inclusion hrs (derivIter L j h u) = derivIter L j (by linarith) u :=
  CircleSobolev.ext (funext fun n ↦ by simp)

theorem derivIter_isRealPeriodic (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    {u : CircleSobolev t E₃} (hu : IsRealPeriodic u) : IsRealPeriodic (derivIter L j h u) :=
  fun n i ↦ by
    simp only [coeff_derivIter, PiLp.smul_apply, smul_eq_mul, map_pow, map_div₀, map_mul,
      map_intCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg, hu n i]
    congr 1; ring

@[simp] theorem derivIter_matMulSobolevC3 (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (u : CircleSobolev t E₃) :
    derivIter L j h (matMulSobolevC3 Q u) = matMulSobolevC3 Q (derivIter L j h u) :=
  CircleSobolev.ext (funext fun n ↦ by simp [map_smul])

/-- The $L^2$-weighted $m$-jet embedding $u \mapsto (\sqrt{L}\,\partial_x^j u)_{j=0}^m$. -/
noncomputable def sobolevJet (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    CircleSobolev (m : ℝ) E →L[ℂ] PiLp 2 (fun _ : Fin (m + 1) ↦ CircleSobolev 0 E) where
  toFun u := WithLp.toLp 2 (fun j : Fin (m + 1) ↦
    (Real.sqrt L : ℂ) • derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
      (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) u)
  map_add' _ _ := by ext j n; simp
  map_smul' c _ := by
    ext j n; simp only [PiLp.smul_apply, coeff_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [smul_comm]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ CircleSobolev 0 E)).comp
    (continuous_pi fun j ↦ (derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
      (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt))).continuous.const_smul
      (Real.sqrt L : ℂ))

@[simp] theorem sobolevJet_apply (L : ℝ) [Fact (0 < L)] (m : ℕ) (u : CircleSobolev (m : ℝ) E)
    (j : Fin (m + 1)) : sobolevJet L m u j = (Real.sqrt L : ℂ) •
      derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) u := rfl

/-- Physical $H^m(\mathbb{T}_L)$ norm $(\sum_{j=0}^m L \|\partial_x^j u\|_{H^0}^2)^{1/2}$. -/
noncomputable def hmNorm (L : ℝ) [Fact (0 < L)] (m : ℕ) (u : CircleSobolev (m : ℝ) E) : ℝ :=
  ‖sobolevJet L m u‖

theorem hmNorm_def (L : ℝ) [Fact (0 < L)] (m : ℕ) (u : CircleSobolev (m : ℝ) E) :
    hmNorm L m u = ‖sobolevJet L m u‖ := rfl

@[simp] theorem hmNorm_zero (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    hmNorm L m (0 : CircleSobolev (m : ℝ) E) = 0 := by simp [hmNorm]

theorem hmNorm_nonneg (L : ℝ) [Fact (0 < L)] (m : ℕ) (u : CircleSobolev (m : ℝ) E) :
    0 ≤ hmNorm L m u := norm_nonneg _

theorem hmNorm_sq_eq_sum (L : ℝ) [Fact (0 < L)] (m : ℕ) (u : CircleSobolev (m : ℝ) E) :
    hmNorm L m u ^ 2 = ∑ j : Fin (m + 1),
      l2Norm L (derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) u) ^ 2 := by
  rw [hmNorm_def, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevJet_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L),
    l2Norm_def]

theorem hasSum_hmNorm_sq (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (u : CircleSobolev (m : ℝ) E) :
    HasSum (fun n : ℤ ↦
        L * (∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / L) ^ (2 * j.val)) * ‖u.coeff n‖ ^ 2)
      (hmNorm L m u ^ 2) := by
  have hterm (j : Fin (m + 1)) :
      HasSum (fun n : ℤ ↦ L * (2 * π * |(n : ℝ)| / L) ^ (2 * j.val) * ‖u.coeff n‖ ^ 2)
        (l2Norm L (derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
          (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) u) ^ 2) := by
    have h0 := (hasSum_norm_sq (derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
      (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) u)).mul_left L
    rw [← l2Norm_sq hL.out.le] at h0; refine h0.congr_fun fun n ↦ ?_
    simp only [mul_zero, weight_zero_left, one_mul, coeff_derivIter, norm_smul, norm_pow,
      norm_two_pi_I_mul_intCast_div hL.out, mul_pow, ← pow_mul]; ring
  have hsum := hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (m + 1)))) ↦ hterm j
  rw [← hmNorm_sq_eq_sum] at hsum
  exact hsum.congr_fun fun n ↦ by simp only [Finset.sum_mul, Finset.mul_sum]

@[simp] theorem hmNorm_rotate (L : ℝ) [Fact (0 < L)] (m : ℕ) (θ : AddCircle L)
    (u : CircleSobolev (m : ℝ) E) : hmNorm L m (CircleSobolev.rotate θ u) = hmNorm L m u := by
  rw [← sq_eq_sq₀ (hmNorm_nonneg L m _) (hmNorm_nonneg L m u), hmNorm_sq_eq_sum, hmNorm_sq_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [derivIter_rotate, l2Norm_rotate]

theorem hmNorm_matMulSobolevC3 (L : ℝ) [Fact (0 < L)] (m : ℕ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u : CircleSobolev (m : ℝ) E₃) :
    hmNorm L m (matMulSobolevC3 Q u) = hmNorm L m u := by
  rw [← sq_eq_sq₀ (hmNorm_nonneg L m _) (hmNorm_nonneg L m u), hmNorm_sq_eq_sum, hmNorm_sq_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [derivIter_matMulSobolevC3, l2Norm_def, l2Norm_def,
      norm_matMulSobolevC3_of_mem_orthogonalGroup hQ]

private lemma weight_two_nat (m : ℕ) (n : ℤ) :
    weight (2 * (m : ℝ)) n = (1 + |(n : ℝ)|) ^ (2 * m) := by
  rw [weight_def, ← Real.rpow_natCast]; congr 1; push_cast; ring

/-- The `CircleSobolev m` norm is bounded by a positive constant times `hmNorm L m`. -/
theorem norm_le_mul_hmNorm (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    ∃ C > 0, ∀ u : CircleSobolev (m : ℝ) E, ‖u‖ ≤ C * hmNorm L m u := by
  have hL0 : 0 < L := hL.out
  let Csq : ℝ := 2 ^ (2 * m) * (1 + (L / (2 * π)) ^ (2 * m)) / L
  have hCsq : 0 < Csq := by dsimp [Csq]; positivity
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq, fun u ↦ ?_⟩
  have hpt (n : ℤ) : weight (2 * (m : ℝ)) n * ‖u.coeff n‖ ^ 2 ≤ Csq * (L *
      (∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / L) ^ (2 * j.val)) * ‖u.coeff n‖ ^ 2) := by
    let S := ∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / L) ^ (2 * j.val)
    have hsum1 : (1 : ℝ) ≤ S := by
      simpa [S] using Finset.single_le_sum (f := fun j : Fin (m + 1) ↦
        (2 * π * |(n : ℝ)| / L) ^ (2 * j.val)) (fun _ _ ↦ by positivity) (Finset.mem_univ 0)
    have hsumm : |(n : ℝ)| ^ (2 * m) ≤ (L / (2 * π)) ^ (2 * m) * S := by
      have hsingle := Finset.single_le_sum (f := fun j : Fin (m + 1) ↦
        (2 * π * |(n : ℝ)| / L) ^ (2 * j.val)) (fun _ _ ↦ by positivity)
        (Finset.mem_univ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)))
      rw [show |(n : ℝ)| ^ (2 * m) = (L / (2 * π)) ^ (2 * m) * (2 * π * |(n : ℝ)| / L) ^ (2 * m) by
        rw [← mul_pow]; congr 1; field_simp [hL0.ne', Real.pi_ne_zero]]
      exact mul_le_mul_of_nonneg_left hsingle (by positivity)
    have h1n : (1 + |(n : ℝ)|) ^ (2 * m) ≤ 2 ^ (2 * m) * (1 + |(n : ℝ)| ^ (2 * m)) := by
      calc (1 + |(n : ℝ)|) ^ (2 * m) ≤ (2 * max 1 |(n : ℝ)|) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [le_max_left 1 |(n : ℝ)|, le_max_right 1 |(n : ℝ)|]) _
        _ = 2 ^ (2 * m) * (max 1 |(n : ℝ)|) ^ (2 * m) := mul_pow _ _ _
        _ ≤ 2 ^ (2 * m) * (1 + |(n : ℝ)| ^ (2 * m)) := by
            gcongr; rcases le_total 1 |(n : ℝ)| with h1 | h1
            · rw [max_eq_right h1]; linarith
            · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (abs_nonneg (n : ℝ)) (2 * m)]
    have hCL : Csq * L = 2 ^ (2 * m) * (1 + (L / (2 * π)) ^ (2 * m)) := by
      dsimp [Csq]; field_simp [hL0.ne']
    rw [weight_two_nat]
    have hcomb : (1 + |(n : ℝ)|) ^ (2 * m) ≤ Csq * L * S := by
      rw [hCL]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * m)]
    calc (1 + |(n : ℝ)|) ^ (2 * m) * ‖u.coeff n‖ ^ 2 ≤ (Csq * L * S) * ‖u.coeff n‖ ^ 2 := by gcongr
      _ = Csq * (L * S * ‖u.coeff n‖ ^ 2) := by ring
  have hle := hasSum_le hpt (hasSum_norm_sq u) ((hasSum_hmNorm_sq L m u).mul_left Csq)
  rw [← Real.sq_sqrt hCsq.le, ← mul_pow] at hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg u)
    (mul_nonneg (Real.sqrt_nonneg _) (hmNorm_nonneg L m u)) two_ne_zero).1 hle

/-- `hmNorm L m` is bounded by a positive constant times the `CircleSobolev m` norm. -/
theorem hmNorm_le_mul_norm (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) :
    ∃ C > 0, ∀ u : CircleSobolev (m : ℝ) E, hmNorm L m u ≤ C * ‖u‖ := by
  have hL0 : 0 < L := hL.out
  let Csq : ℝ := L * ∑ j : Fin (m + 1), (2 * π / L) ^ (2 * j.val)
  have hCsq : 0 < Csq := by
    have h0 := Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ (2 * π / L) ^ (2 * j.val))
      (fun _ _ ↦ by positivity) (Finset.mem_univ (0 : Fin (m + 1)))
    simp only [Fin.val_zero, mul_zero, pow_zero] at h0
    exact mul_pos hL0 (lt_of_lt_of_le zero_lt_one h0)
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq, fun u ↦ ?_⟩
  have hpt (n : ℤ) :
      L * (∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / L) ^ (2 * j.val)) * ‖u.coeff n‖ ^ 2 ≤
        Csq * (weight (2 * (m : ℝ)) n * ‖u.coeff n‖ ^ 2) := by
    have hsum : ∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / L) ^ (2 * j.val) ≤
        (∑ j : Fin (m + 1), (2 * π / L) ^ (2 * j.val)) * weight (2 * (m : ℝ)) n := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show 2 * π * |(n : ℝ)| / L = (2 * π / L) * |(n : ℝ)| by ring, mul_pow, weight_two_nat]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _)
        (le_add_of_nonneg_left zero_le_one) _).trans (pow_le_pow_right₀
          (le_add_of_nonneg_right (abs_nonneg _)) (by omega))) (by positivity)
    calc L * (∑ j : Fin (m + 1), (2 * π * |(n : ℝ)| / L) ^ (2 * j.val)) * ‖u.coeff n‖ ^ 2
        ≤ L * ((∑ j : Fin (m + 1), (2 * π / L) ^ (2 * j.val)) * weight (2 * (m : ℝ)) n) *
            ‖u.coeff n‖ ^ 2 := by gcongr
      _ = Csq * (weight (2 * (m : ℝ)) n * ‖u.coeff n‖ ^ 2) := by dsimp [Csq]; ring
  have hle := hasSum_le hpt (hasSum_hmNorm_sq L m u) ((hasSum_norm_sq u).mul_left Csq)
  rw [← Real.sq_sqrt hCsq.le, ← mul_pow] at hle
  exact (pow_le_pow_iff_left₀ (hmNorm_nonneg L m u)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) two_ne_zero).1 hle

theorem hmNorm_add_sq_of_disjoint (L : ℝ) [Fact (0 < L)] (m : ℕ) {u v : CircleSobolev (m : ℝ) E}
    (hdisj : Disjoint (Function.support u.coeff) (Function.support v.coeff)) :
    hmNorm L m (u + v) ^ 2 = hmNorm L m u ^ 2 + hmNorm L m v ^ 2 := by
  have hsum := (hasSum_hmNorm_sq L m u).add (hasSum_hmNorm_sq L m v)
  refine (hasSum_hmNorm_sq L m (u + v)).unique (hsum.congr_fun fun n ↦ ?_)
  by_cases hu : u.coeff n = 0
  · simp [hu]
  · have hv : v.coeff n = 0 := by
      by_contra hvn; exact (Set.disjoint_left.mp hdisj) (Function.mem_support.mpr hu)
        (Function.mem_support.mpr hvn)
    simp [hv]

/-- Frequency projection onto a set $S \subseteq \mathbb{Z}$ of Fourier modes. -/
noncomputable def projSet {s : ℝ} (S : Set ℤ) : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  CircleSobolev.indicator S

theorem projSet_def {s : ℝ} (S : Set ℤ) :
    (projSet S : CircleSobolev s E →L[ℂ] CircleSobolev s E) = CircleSobolev.indicator S := rfl

/-- Single-mode Fourier projection onto `{n}` in `CircleSobolev s E`. -/
noncomputable def projMode {s : ℝ} (n : ℤ) : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  projSet {n}

/-- Zero-mode (mean) Fourier projection onto `{0}` in `CircleSobolev s E`. -/
noncomputable def projZero {s : ℝ} : CircleSobolev s E →L[ℂ] CircleSobolev s E := projSet {0}

/-- First-harmonic Fourier projection onto `{-1, 1}` in `CircleSobolev s E`. -/
noncomputable def projPm1 {s : ℝ} : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  projSet ({-1, 1} : Set ℤ)

/-- High-frequency tail Fourier projection onto `{n : ℤ | m ≤ n.natAbs}` in `CircleSobolev s E`. -/
noncomputable def projHigh {s : ℝ} (m : ℕ) : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  projSet {n : ℤ | m ≤ n.natAbs}

/-- Low-mode Fourier projection onto `{n : ℤ | n.natAbs ≤ 1}` in `CircleSobolev s E`. -/
noncomputable def projLe1 {s : ℝ} : CircleSobolev s E →L[ℂ] CircleSobolev s E :=
  projSet {n : ℤ | n.natAbs ≤ 1}

@[simp] theorem coeff_projSet {s : ℝ} (S : Set ℤ) (u : CircleSobolev s E) :
    (projSet S u).coeff = S.indicator u.coeff := coeff_indicator S u

@[simp] theorem coeff_projMode {s : ℝ} (n : ℤ) (u : CircleSobolev s E) :
    (projMode n u).coeff = ({n} : Set ℤ).indicator u.coeff := coeff_indicator {n} u

@[simp] theorem coeff_projZero {s : ℝ} (u : CircleSobolev s E) :
    (projZero u).coeff = ({0} : Set ℤ).indicator u.coeff := coeff_indicator {0} u

@[simp] theorem coeff_projPm1 {s : ℝ} (u : CircleSobolev s E) :
    (projPm1 u).coeff = ({-1, 1} : Set ℤ).indicator u.coeff := coeff_indicator {-1, 1} u

@[simp] theorem coeff_projHigh {s : ℝ} (m : ℕ) (u : CircleSobolev s E) :
    (projHigh m u).coeff = ({n : ℤ | m ≤ n.natAbs} : Set ℤ).indicator u.coeff :=
  coeff_indicator _ u

@[simp] theorem coeff_projLe1 {s : ℝ} (u : CircleSobolev s E) :
    (projLe1 u).coeff = ({n : ℤ | n.natAbs ≤ 1} : Set ℤ).indicator u.coeff := coeff_indicator _ u

theorem opNorm_projSet_le {s : ℝ} (S : Set ℤ) :
    ‖(projSet S : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 := opNorm_indicator_le S

theorem opNorm_projMode_le {s : ℝ} (n : ℤ) :
    ‖(projMode n : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 := opNorm_indicator_le {n}

theorem opNorm_projZero_le {s : ℝ} :
    ‖(projZero : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 := opNorm_indicator_le {0}

theorem opNorm_projPm1_le {s : ℝ} :
    ‖(projPm1 : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 := opNorm_indicator_le {-1, 1}

theorem opNorm_projHigh_le {s : ℝ} (m : ℕ) :
    ‖(projHigh m : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 := opNorm_indicator_le _

theorem opNorm_projLe1_le {s : ℝ} :
    ‖(projLe1 : CircleSobolev s E →L[ℂ] CircleSobolev s E)‖ ≤ 1 := opNorm_indicator_le _

@[simp] theorem projSet_projSet {s : ℝ} (S S' : Set ℤ) (u : CircleSobolev s E) :
    projSet S (projSet S' u) = projSet (S ∩ S') u := indicator_indicator S S' u

theorem projSet_idem {s : ℝ} (S : Set ℤ) (u : CircleSobolev s E) :
    projSet S (projSet S u) = projSet S u := by simp

@[simp] theorem projMode_idem {s : ℝ} (n : ℤ) (u : CircleSobolev s E) :
    projMode n (projMode n u) = projMode n u := projSet_idem {n} u

@[simp] theorem projZero_idem {s : ℝ} (u : CircleSobolev s E) :
    projZero (projZero u) = projZero u := projSet_idem {0} u

@[simp] theorem projPm1_idem {s : ℝ} (u : CircleSobolev s E) :
    projPm1 (projPm1 u) = projPm1 u := projSet_idem {-1, 1} u

@[simp] theorem projHigh_idem {s : ℝ} (m : ℕ) (u : CircleSobolev s E) :
    projHigh m (projHigh m u) = projHigh m u := projSet_idem _ u

@[simp] theorem projLe1_idem {s : ℝ} (u : CircleSobolev s E) :
    projLe1 (projLe1 u) = projLe1 u := projSet_idem _ u

theorem projLe1_eq_projZero_add_projPm1 {s : ℝ} (u : CircleSobolev s E) :
    projLe1 u = projZero u + projPm1 u := by
  refine CircleSobolev.ext (funext fun n ↦ ?_); classical
  simp only [coeff_projLe1, coeff_add, Pi.add_apply, coeff_projZero, coeff_projPm1,
    Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  rcases eq_or_ne n 0 with rfl | h0; · simp
  rcases eq_or_ne n 1 with rfl | h1; · simp
  rcases eq_or_ne n (-1) with rfl | hm1; · simp
  have hgt : ¬ n.natAbs ≤ 1 := by omega
  simp [h0, h1, hm1, hgt]

theorem projZero_add_projPm1_add_projHigh_two {s : ℝ} (u : CircleSobolev s E) :
    projZero u + projPm1 u + projHigh 2 u = u := by
  rw [← projLe1_eq_projZero_add_projPm1]
  have hcompl : ({n : ℤ | n.natAbs ≤ 1} : Set ℤ)ᶜ = {n : ℤ | 2 ≤ n.natAbs} := by
    ext n; simp; omega
  rw [projLe1, projHigh, projSet_def, projSet_def, ← hcompl]
  exact indicator_add_indicator_compl {n : ℤ | n.natAbs ≤ 1} u

theorem projLe1_add_projHigh_two {s : ℝ} (u : CircleSobolev s E) :
    projLe1 u + projHigh 2 u = u := by
  rw [projLe1_eq_projZero_add_projPm1]; exact projZero_add_projPm1_add_projHigh_two u

@[simp] theorem inclusion_projSet {s t : ℝ} (h : t ≤ s) (S : Set ℤ) (u : CircleSobolev s E) :
    CircleSobolev.inclusion h (projSet S u) = projSet S (CircleSobolev.inclusion h u) :=
  inclusion_indicator h S u

@[simp] theorem derivIter_projSet (L : ℝ) [Fact (0 < L)] (j : ℕ) {s t : ℝ} (h : s + j ≤ t)
    (S : Set ℤ) (u : CircleSobolev t E) :
    derivIter L j h (projSet S u) = projSet S (derivIter L j h u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_); classical
  simp only [coeff_derivIter, coeff_projSet, Set.indicator_apply]; split_ifs <;> simp

@[simp] theorem rotate_projSet {L s : ℝ} (θ : AddCircle L) (S : Set ℤ) (u : CircleSobolev s E) :
    CircleSobolev.rotate θ (projSet S u) = projSet S (CircleSobolev.rotate θ u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_); classical
  simp only [coeff_rotate, coeff_projSet, Set.indicator_apply]; split_ifs <;> simp

@[simp] theorem matMulSobolevC3_projSet {s : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (S : Set ℤ)
    (u : CircleSobolev s E₃) :
    matMulSobolevC3 Q (projSet S u) = projSet S (matMulSobolevC3 Q u) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_); classical
  simp only [coeff_matMulSobolevC3, coeff_projSet, Set.indicator_apply]; split_ifs <;> simp

theorem IsRealPeriodic.projSet {s : ℝ} {S : Set ℤ} (hS : ∀ n, n ∈ S → -n ∈ S)
    {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) : IsRealPeriodic (projSet S u) := by
  classical
  intro n i; simp only [coeff_projSet, Set.indicator_apply]
  by_cases hn : n ∈ S
  · simp [hn, hS n hn, hu n i]
  · simp [hn, show -n ∉ S from fun h ↦ hn (by simpa using hS (-n) h)]

theorem IsRealPeriodic.projZero {s : ℝ} {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) :
    IsRealPeriodic (projZero u) := hu.projSet fun n hn ↦ by simpa using hn

theorem IsRealPeriodic.projPm1 {s : ℝ} {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) :
    IsRealPeriodic (projPm1 u) := hu.projSet fun n hn ↦ by rcases hn with rfl | rfl <;> simp

theorem IsRealPeriodic.projHigh {s : ℝ} (m : ℕ) {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) :
    IsRealPeriodic (projHigh m u) := hu.projSet fun n hn ↦ by simpa using hn

theorem IsRealPeriodic.projLe1 {s : ℝ} {u : CircleSobolev s E₃} (hu : IsRealPeriodic u) :
    IsRealPeriodic (projLe1 u) := hu.projSet fun n hn ↦ by simpa using hn

theorem hmNorm_sq_eq_projZero_add_projPm1_add_projHigh_two (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : CircleSobolev (m : ℝ) E) :
    hmNorm L m u ^ 2 =
      hmNorm L m (projZero u) ^ 2 + hmNorm L m (projPm1 u) ^ 2 + hmNorm L m (projHigh 2 u) ^ 2 := by
  have h1 : Disjoint (Function.support (projZero u).coeff)
      (Function.support (projPm1 u).coeff) := Set.disjoint_left.mpr fun n h0 h1 ↦ by
    rw [coeff_projZero] at h0; rw [coeff_projPm1] at h1
    have hn0 : n ∈ ({0} : Set ℤ) := Set.support_indicator_subset h0
    have hn1 : n ∈ ({-1, 1} : Set ℤ) := Set.support_indicator_subset h1
    simp only [Set.mem_singleton_iff] at hn0; subst hn0; simp at hn1
  have h2 : Disjoint (Function.support (projLe1 u).coeff)
      (Function.support (projHigh 2 u).coeff) := Set.disjoint_left.mpr fun n hle hhi ↦ by
    rw [coeff_projLe1] at hle; rw [coeff_projHigh] at hhi
    have hnle : n ∈ ({n : ℤ | n.natAbs ≤ 1} : Set ℤ) := Set.support_indicator_subset hle
    have hnhi : n ∈ ({n : ℤ | 2 ≤ n.natAbs} : Set ℤ) := Set.support_indicator_subset hhi
    simp only [Set.mem_ofPred_eq] at hnle hnhi; omega
  conv_lhs => rw [← projLe1_add_projHigh_two u]
  rw [hmNorm_add_sq_of_disjoint L m h2, projLe1_eq_projZero_add_projPm1,
    hmNorm_add_sq_of_disjoint L m h1]

end GeneralSpace

section InnerSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Normalized $L^2(\mathbb{T}_L)$ inner product $L\,\langle u, v \rangle_{H^0}$. -/
noncomputable def l2Inner (L : ℝ) (u v : CircleSobolev 0 F) : ℂ := (L : ℂ) * inner ℂ u v

theorem l2Inner_def (L : ℝ) (u v : CircleSobolev 0 F) :
    l2Inner L u v = (L : ℂ) * inner ℂ u v := rfl

theorem l2Inner_derivative_right (L : ℝ) [Fact (0 < L)] (u v : CircleSobolev 1 F) :
    l2Inner L (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
        (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v) =
      -l2Inner L (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) u)
        (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) v) := by
  have h1 := CircleSobolev.hasSum_inner (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) u)
    (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) v)
  have h2 := (CircleSobolev.hasSum_inner
    (CircleSobolev.derivative L (show (0 : ℝ) + 1 ≤ 1 by norm_num) u)
    (CircleSobolev.inclusion (show (0 : ℝ) ≤ 1 by norm_num) v)).neg
  have heq := h1.unique (h2.congr_fun fun n ↦ by
    simp only [mul_zero, weight_zero_left, Complex.ofReal_one, one_mul, coeff_inclusion,
      coeff_derivative, inner_smul_right, inner_smul_left, map_div₀, map_mul, map_intCast,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring)
  simp only [l2Inner_def, heq, mul_neg]

/-- Physical $H^m(\mathbb{T}_L)$ inner product induced by `sobolevJet L m`. -/
noncomputable def hmInner (L : ℝ) [Fact (0 < L)] (m : ℕ) (u v : CircleSobolev (m : ℝ) F) : ℂ :=
  inner ℂ (sobolevJet L m u) (sobolevJet L m v)

theorem hmInner_def (L : ℝ) [Fact (0 < L)] (m : ℕ) (u v : CircleSobolev (m : ℝ) F) :
    hmInner L m u v = inner ℂ (sobolevJet L m u) (sobolevJet L m v) := rfl

theorem hmInner_eq_zero_of_disjoint (L : ℝ) [Fact (0 < L)] (m : ℕ) {u v : CircleSobolev (m : ℝ) F}
    (hdisj : Disjoint (Function.support u.coeff) (Function.support v.coeff)) :
    hmInner L m u v = 0 := by
  rw [hmInner_def, PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [sobolevJet_apply, sobolevJet_apply, inner_smul_left, inner_smul_right]
  have hin : inner ℂ (derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
      (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) u)
      (derivIter (s := (0 : ℝ)) (t := (m : ℝ)) L j.val
        (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)) v) = 0 := by
    rw [inner_eq_tsum]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    by_cases hu : u.coeff n = 0
    · simp [hu]
    · have hv : v.coeff n = 0 := by
        by_contra hvn; exact (Set.disjoint_left.mp hdisj) (Function.mem_support.mpr hu)
          (Function.mem_support.mpr hvn)
      simp [hv]
  simp [hin]

end InnerSpace

end SobolevNormsAndProjections

end VortexFilament

end
