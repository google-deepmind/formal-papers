module

public import PaperLib.Algebra.QuadraticAlgebra.Bicomplex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Tactic.Positivity

/-!
# Real Bicomplex Algebra, Euclidean Geometry, and Series

This module specializes `PaperLib.Bicomplex R` to `R = ℝ` (`ℂ₂(ℝ)`), equipping it with its canonical
complete Euclidean inner product structure, real tensor and Peirce idempotent splittings into `ℂ`,
sharp `√2`-boundedness (and failure of strict submultiplicativity) of multiplication,
coordinatewise unconditional summability, real exponential scalar-multiple series, and the
bicomplex exponential `PaperLib.Bicomplex.exp`.

## Main declarations

* `PaperLib.Bicomplex.instInnerReal`, `PaperLib.Bicomplex.inner_def`,
  `PaperLib.Bicomplex.inner_eq_sum`, `PaperLib.Bicomplex.instNormedAddCommGroupReal`,
  `PaperLib.Bicomplex.instInnerProductSpaceReal`, `PaperLib.Bicomplex.norm_sq_eq_sum_sq`,
  `PaperLib.Bicomplex.linearIsometryEquivTuple`, `PaperLib.Bicomplex.orthonormal_basisOneIJIJ`,
  `PaperLib.Bicomplex.instCompleteSpaceReal`:
  complete Euclidean inner product space `Bicomplex ℝ` isometric to `EuclideanSpace ℝ (Fin 4)`.
* `PaperLib.Bicomplex.complexEquiv`, `PaperLib.Bicomplex.ofComplexIReal`,
  `PaperLib.Bicomplex.ofComplexJReal`, `PaperLib.Bicomplex.tensorProductComplexEquiv`,
  `PaperLib.Bicomplex.peirceComplexAlgEquiv`,
  `PaperLib.Bicomplex.peirceComplexContinuousLinearEquiv`, `PaperLib.Bicomplex.norm_sq_eq_peirce`,
  `PaperLib.Bicomplex.detNorm_eq_normSq_peirce`,
  `PaperLib.Bicomplex.detNorm_eq_norm_pow_four_sub`,
  `PaperLib.Bicomplex.isUnit_iff_peirce_ne_zero`: real quadratic, tensor, and Peirce idempotent
  splittings (`ℂ ⊗[ℝ] ℂ ≃ₐ[ℝ] Bicomplex ℝ` and `Bicomplex ℝ ≃ₐ[ℝ] ℂ × ℂ`).
* `PaperLib.Bicomplex.norm_mul_le`, `PaperLib.Bicomplex.instContinuousMulReal`,
  `PaperLib.Bicomplex.peirceSpectralNorm`, `PaperLib.Bicomplex.peirceSpectralNorm_mul_le`,
  `PaperLib.Bicomplex.norm_le_peirceSpectralNorm`,
  `PaperLib.Bicomplex.peirceSpectralNorm_le_sqrt_two_mul_norm`:
  sharp `√2`-boundedness of multiplication, failure of strict submultiplicativity at `1 + ij`, and
  the submultiplicative Peirce spectral norm.
* `PaperLib.Bicomplex.hasSum_iff_coords`, `PaperLib.Bicomplex.summable_iff_coords`,
  `PaperLib.Bicomplex.tsum_eq_mk_tsum`, `PaperLib.Bicomplex.tsum_eq_basis_sum`,
  `PaperLib.Bicomplex.tendsto_sum_range_tsum`, `PaperLib.Bicomplex.hasSum_smul_real`,
  `PaperLib.Bicomplex.tsum_smul_real`, `PaperLib.Bicomplex.hasSum_exp_smul`,
  `PaperLib.Bicomplex.tsum_exp_smul`:
  coordinatewise unconditional summability and real exponential scalar-multiple series.
* `PaperLib.Bicomplex.exp`, `PaperLib.Bicomplex.hasSum_exp`, `PaperLib.Bicomplex.summable_exp`,
  `PaperLib.Bicomplex.peirceComplexAlgEquiv_exp`, `PaperLib.Bicomplex.exp_eq_peirce_idempotent`,
  `PaperLib.Bicomplex.exp_add`, `PaperLib.Bicomplex.exp_zero`, `PaperLib.Bicomplex.exp_coe`:
  the bicomplex exponential series and its Peirce idempotent splitting.

## References

* G. B. Price, *An Introduction to Multicomplex Spaces and Functions*, Routledge, 2018.
* M. E. Luna-Elizarrarás, M. Shapiro, D. C. Struppa, A. Vajiac, *Bicomplex Holomorphic Functions*,
  Springer, 2015.
* Fügen Torunbalci Aydin, *q-Fibonacci bicomplex quaternions*, arXiv:2108.06351 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace Nat TensorProduct

namespace PaperLib.Bicomplex

/-! ### 1. Complete real Euclidean inner product structure -/

private noncomputable def coordSumSq (x : Bicomplex ℝ) : ℝ :=
  x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imIJ ^ 2

private lemma coordSumSq_nonneg (x : Bicomplex ℝ) : 0 ≤ coordSumSq x := by
  unfold coordSumSq; positivity

private lemma coordSumSq_eq_zero {x : Bicomplex ℝ} : coordSumSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold coordSumSq at h
    have h0 : x.re ^ 2 = 0 := by
      linarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imIJ]
    have h1 : x.imI ^ 2 = 0 := by
      linarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imIJ]
    have h2 : x.imJ ^ 2 = 0 := by
      linarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imIJ]
    have h3 : x.imIJ ^ 2 = 0 := by
      linarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imIJ]
    exact Bicomplex.ext (sq_eq_zero_iff.mp h0) (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
      (sq_eq_zero_iff.mp h3)
  · rintro rfl; simp [coordSumSq]

/-- Canonical Euclidean inner product on `Bicomplex ℝ`, defined by `⟪x, y⟫ = (x * conjIJ y).re`. -/
noncomputable instance instInnerReal : Inner ℝ (Bicomplex ℝ) :=
  ⟨fun x y ↦ (x * conjIJ y).re⟩

/-- Formula `⟪x, y⟫ = (x * conjIJ y).re` for the inner product on `Bicomplex ℝ`. -/
theorem inner_def (x y : Bicomplex ℝ) : ⟪x, y⟫ = (x * conjIJ y).re := by
  rfl

/-- Explicit coordinate formula `⟪x, y⟫ = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ +
x.imIJ * y.imIJ` for `x, y : Bicomplex ℝ`. -/
theorem inner_eq_sum (x y : Bicomplex ℝ) :
    ⟪x, y⟫ = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imIJ * y.imIJ := by
  rw [inner_def, re_mul, re_conjIJ, imI_conjIJ, imJ_conjIJ, imIJ_conjIJ]
  ring

private lemma inner_self_eq_coordSumSq (x : Bicomplex ℝ) : ⟪x, x⟫ = coordSumSq x := by
  rw [inner_eq_sum, coordSumSq]; ring

/-- Normed additive commutative group structure on `Bicomplex ℝ` induced by its Euclidean inner
product. -/
noncomputable instance instNormedAddCommGroupReal : NormedAddCommGroup (Bicomplex ℝ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Bicomplex ℝ) _ _ _
    { toInner := inferInstance
      conj_inner_symm := fun x y ↦ by
        simp only [inner_eq_sum, starRingEnd_apply, star_trivial]; ring
      re_inner_nonneg := fun x ↦ by
        simp only [RCLike.re_to_real, inner_self_eq_coordSumSq]
        exact coordSumSq_nonneg x
      definite := fun x hx ↦ by
        rw [inner_self_eq_coordSumSq] at hx
        exact coordSumSq_eq_zero.mp hx
      add_left := fun x y z ↦ by simp only [inner_eq_sum, re_add, imI_add, imJ_add, imIJ_add]; ring
      smul_left := fun x y r ↦ by
        simp only [inner_eq_sum, re_smul, imI_smul, imJ_smul, imIJ_smul, smul_eq_mul,
          starRingEnd_apply, star_trivial]
        ring }

/-- Inner product space structure on `Bicomplex ℝ` over `ℝ`. -/
noncomputable instance instInnerProductSpaceReal : InnerProductSpace ℝ (Bicomplex ℝ) :=
  InnerProductSpace.ofCore _

/-- Squared Euclidean norm `‖x‖ ^ 2 = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imIJ ^ 2` on
`Bicomplex ℝ`. -/
theorem norm_sq_eq_sum_sq (x : Bicomplex ℝ) :
    ‖x‖ ^ 2 = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imIJ ^ 2 := by
  rw [sq, ← real_inner_self_eq_norm_mul_norm, inner_eq_sum]
  ring

/-- Explicit square-root formula for the Euclidean norm on `Bicomplex ℝ`. -/
theorem norm_def (x : Bicomplex ℝ) :
    ‖x‖ = √(x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imIJ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_eq_sum]
  simp only [sq]

instance instNormOneClassReal : NormOneClass (Bicomplex ℝ) :=
  ⟨by rw [norm_def]; simp⟩

@[simp, norm_cast]
theorem norm_coe (r : ℝ) : ‖(r : Bicomplex ℝ)‖ = ‖r‖ := by
  rw [norm_def, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  simp

@[simp]
theorem norm_i : ‖(i : Bicomplex ℝ)‖ = 1 := by
  rw [norm_def]; simp

@[simp]
theorem norm_j : ‖(j : Bicomplex ℝ)‖ = 1 := by
  rw [norm_def]; simp

@[simp]
theorem norm_ij : ‖(ij : Bicomplex ℝ)‖ = 1 := by
  rw [norm_def]; simp

@[simp]
theorem norm_conjI (x : Bicomplex ℝ) : ‖conjI x‖ = ‖x‖ := by
  rw [norm_def, norm_def]; simp

@[simp]
theorem norm_conjJ (x : Bicomplex ℝ) : ‖conjJ x‖ = ‖x‖ := by
  rw [norm_def, norm_def]; simp

@[simp]
theorem norm_conjIJ (x : Bicomplex ℝ) : ‖conjIJ x‖ = ‖x‖ := by
  rw [norm_def, norm_def]; simp

/-- Isometric `ℝ`-linear equivalence `Bicomplex ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)` sending
`x₀ + x₁ i + x₂ j + x₃ ij ↦ (x₀, x₁, x₂, x₃)`. -/
@[expose, simps! apply symm_apply]
noncomputable def linearIsometryEquivTuple : Bicomplex ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x.re, x.imI, x.imJ, x.imIJ]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv _ := rfl
  right_inv v := by
    ext k
    fin_cases k <;> rfl
  map_add' x y := by
    ext k
    fin_cases k <;> rfl
  map_smul' r x := by
    ext k
    fin_cases k <;> rfl
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_four,
      inner_eq_sum]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    change √(x.re * x.re + x.imI * x.imI + x.imJ * x.imJ + x.imIJ * x.imIJ) = _
    rfl

/-- The standard basis `(1, i, j, ij)` of `Bicomplex ℝ` is orthonormal. -/
theorem orthonormal_basisOneIJIJ : Orthonormal ℝ (basisOneIJIJ ℝ) := by
  rw [orthonormal_iff_ite]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [inner_eq_sum]

/-- `Bicomplex ℝ` is a complete normed space over `ℝ`. -/
noncomputable instance instCompleteSpaceReal : CompleteSpace (Bicomplex ℝ) :=
  have : IsUniformEmbedding linearIsometryEquivTuple.toLinearEquiv.toEquiv.symm :=
    linearIsometryEquivTuple.toContinuousLinearEquiv.symm.isUniformEmbedding
  (completeSpace_congr this).1 inferInstance

theorem abs_re_le_norm (x : Bicomplex ℝ) : |x.re| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, norm_def]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imIJ])

theorem abs_imI_le_norm (x : Bicomplex ℝ) : |x.imI| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, norm_def]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.re, sq_nonneg x.imJ, sq_nonneg x.imIJ])

theorem abs_imJ_le_norm (x : Bicomplex ℝ) : |x.imJ| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, norm_def]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imIJ])

theorem abs_imIJ_le_norm (x : Bicomplex ℝ) : |x.imIJ| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, norm_def]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ])

@[continuity]
theorem continuous_coe : Continuous (coe : ℝ → Bicomplex ℝ) :=
  continuous_algebraMap ℝ (Bicomplex ℝ)

@[continuity]
theorem continuous_re : Continuous fun x : Bicomplex ℝ ↦ x.re :=
  (PiLp.continuous_apply 2 _ 0).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_imI : Continuous fun x : Bicomplex ℝ ↦ x.imI :=
  (PiLp.continuous_apply 2 _ 1).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_imJ : Continuous fun x : Bicomplex ℝ ↦ x.imJ :=
  (PiLp.continuous_apply 2 _ 2).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_imIJ : Continuous fun x : Bicomplex ℝ ↦ x.imIJ :=
  (PiLp.continuous_apply 2 _ 3).comp linearIsometryEquivTuple.continuous

@[continuity]
theorem continuous_im : Continuous fun x : Bicomplex ℝ ↦ x.im :=
  continuous_id.sub (continuous_coe.comp continuous_re) |>.congr fun x ↦ by
    ext <;> simp

private lemma continuous_mk {X : Type*} [TopologicalSpace X]
    {f₀ f₁ f₂ f₃ : X → ℝ} (h₀ : Continuous f₀) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun x ↦ (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : Bicomplex ℝ)) := by
  have hfun : (fun x ↦ (⟨f₀ x, f₁ x, f₂ x, f₃ x⟩ : Bicomplex ℝ)) =
      fun x ↦ linearIsometryEquivTuple.symm (!₂[f₀ x, f₁ x, f₂ x, f₃ x]) := by
    funext x; rfl
  rw [hfun]
  refine linearIsometryEquivTuple.symm.continuous.comp ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

@[continuity]
theorem continuous_conjI : Continuous (conjI (R := ℝ)) := by
  change Continuous fun x : Bicomplex ℝ ↦ (⟨x.re, -x.imI, x.imJ, -x.imIJ⟩ : Bicomplex ℝ)
  exact continuous_mk continuous_re continuous_imI.neg continuous_imJ continuous_imIJ.neg

@[continuity]
theorem continuous_conjJ : Continuous (conjJ (R := ℝ)) := by
  change Continuous fun x : Bicomplex ℝ ↦ (⟨x.re, x.imI, -x.imJ, -x.imIJ⟩ : Bicomplex ℝ)
  exact continuous_mk continuous_re continuous_imI continuous_imJ.neg continuous_imIJ.neg

@[continuity]
theorem continuous_conjIJ : Continuous (conjIJ (R := ℝ)) := by
  change Continuous fun x : Bicomplex ℝ ↦ (⟨x.re, -x.imI, -x.imJ, x.imIJ⟩ : Bicomplex ℝ)
  exact continuous_mk continuous_re continuous_imI.neg continuous_imJ.neg continuous_imIJ

/-! ### 2. Real quadratic, tensor, and Peirce idempotent splittings -/

/-- Canonical `ℝ`-algebra isomorphism `QuadraticAlgebra ℝ (-1) 0 ≃ₐ[ℝ] ℂ` identifying `ω ↦ I`. -/
@[expose] def complexEquiv : QuadraticAlgebra ℝ (-1) 0 ≃ₐ[ℝ] ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' z w := by apply Complex.ext <;> simp; ring
  map_add' z w := by apply Complex.ext <;> simp
  map_smul' r z := by apply Complex.ext <;> simp

@[simp, grind =]
theorem complexEquiv_apply (z : QuadraticAlgebra ℝ (-1) 0) :
    complexEquiv z = ⟨z.re, z.im⟩ := by rfl

@[simp, grind =]
theorem complexEquiv_symm_apply (z : ℂ) :
    complexEquiv.symm z = ⟨z.re, z.im⟩ := by rfl

/-- Complex squared modulus `Complex.normSq (complexEquiv z)` agrees with `QuadraticAlgebra.norm z`.
-/
theorem normSq_complexEquiv (z : QuadraticAlgebra ℝ (-1) 0) :
    Complex.normSq (complexEquiv z) = QuadraticAlgebra.norm z := by
  rw [Complex.normSq_apply, QuadraticAlgebra.norm_def]; simp

/-- Canonical `ℝ`-algebra embedding `ℂ →ₐ[ℝ] Bicomplex ℝ` sending `a + b I ↦ a + b i`. -/
noncomputable def ofComplexIReal : ℂ →ₐ[ℝ] Bicomplex ℝ :=
  ofComplexI.comp complexEquiv.symm.toAlgHom

/-- Canonical `ℝ`-algebra embedding `ℂ →ₐ[ℝ] Bicomplex ℝ` sending `a + b I ↦ a + b j`. -/
noncomputable def ofComplexJReal : ℂ →ₐ[ℝ] Bicomplex ℝ :=
  ofComplexJ.comp complexEquiv.symm.toAlgHom

@[simp, grind =]
theorem ofComplexIReal_apply (z : ℂ) :
    ofComplexIReal z = ⟨z.re, z.im, 0, 0⟩ := by rfl

@[simp, grind =]
theorem ofComplexJReal_apply (z : ℂ) :
    ofComplexJReal z = ⟨z.re, 0, z.im, 0⟩ := by rfl

/-- Canonical `ℝ`-algebra isomorphism `(ℂ ⊗[ℝ] ℂ) ≃ₐ[ℝ] Bicomplex ℝ` sending
`(a + b I) ⊗ₜ (c + d I) ↦ ac + bc i + ad j + bd ij`. -/
noncomputable def tensorProductComplexEquiv : (ℂ ⊗[ℝ] ℂ) ≃ₐ[ℝ] Bicomplex ℝ :=
  (Algebra.TensorProduct.congr complexEquiv.symm complexEquiv.symm).trans tensorProductEquiv

@[simp, grind =]
theorem tensorProductComplexEquiv_tmul (z w : ℂ) :
    tensorProductComplexEquiv (z ⊗ₜ[ℝ] w) = ofComplexIReal z * ofComplexJReal w := by
  simp [tensorProductComplexEquiv, ofComplexIReal, ofComplexJReal]

/-- Canonical `ℝ`-algebra isomorphism `Bicomplex ℝ ≃ₐ[ℝ] ℂ × ℂ` induced by the Peirce idempotents
`ePlus = (1 + ij)/2` and `eMinus = (1 - ij)/2`. -/
@[expose] noncomputable def peirceComplexAlgEquiv : Bicomplex ℝ ≃ₐ[ℝ] ℂ × ℂ :=
  (peirceAlgEquiv (R := ℝ)).trans (AlgEquiv.prodCongr complexEquiv complexEquiv)

@[simp, grind =]
theorem peirceComplexAlgEquiv_apply (x : Bicomplex ℝ) :
    peirceComplexAlgEquiv x =
      (⟨x.re + x.imIJ, x.imI - x.imJ⟩, ⟨x.re - x.imIJ, x.imI + x.imJ⟩) := by rfl

@[simp, grind =]
theorem peirceComplexAlgEquiv_symm_apply (p : ℂ × ℂ) :
    peirceComplexAlgEquiv.symm p =
      ⟨(2 : ℝ)⁻¹ * (p.1.re + p.2.re), (2 : ℝ)⁻¹ * (p.1.im + p.2.im),
        (2 : ℝ)⁻¹ * (p.2.im - p.1.im), (2 : ℝ)⁻¹ * (p.1.re - p.2.re)⟩ := by
  simp [peirceComplexAlgEquiv, invOf_eq_inv]

/-- Inverse Peirce map expressed in terms of `ofComplexIReal` and `ePlus`, `eMinus`. -/
theorem peirceComplexAlgEquiv_symm_eq_idempotent_sum (p : ℂ × ℂ) :
    peirceComplexAlgEquiv.symm p =
      ofComplexIReal p.1 * (ePlus : Bicomplex ℝ) + ofComplexIReal p.2 * (eMinus : Bicomplex ℝ) := by
  ext <;> simp [invOf_eq_inv] <;> ring

/-- Peirce norm-averaging formula `‖x‖ ^ 2 = (‖z₊‖ ^ 2 + ‖z₋‖ ^ 2) / 2` for
`peirceComplexAlgEquiv x = (z₊, z₋)`. -/
theorem norm_sq_eq_peirce (x : Bicomplex ℝ) :
    ‖x‖ ^ 2 =
      (‖(peirceComplexAlgEquiv x).1‖ ^ 2 + ‖(peirceComplexAlgEquiv x).2‖ ^ 2) / 2 := by
  rw [norm_sq_eq_sum_sq, Complex.sq_norm, Complex.sq_norm, peirceComplexAlgEquiv_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  dsimp only
  ring

/-- Determinant norm factors as `detNorm x = ‖z₊‖ ^ 2 * ‖z₋‖ ^ 2` under
`peirceComplexAlgEquiv`. -/
theorem detNorm_eq_normSq_peirce (x : Bicomplex ℝ) :
    detNorm x = ‖(peirceComplexAlgEquiv x).1‖ ^ 2 * ‖(peirceComplexAlgEquiv x).2‖ ^ 2 := by
  rw [detNorm_eq_factor, Complex.sq_norm, Complex.sq_norm, peirceComplexAlgEquiv_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  dsimp only
  ring

/-- Determinant norm in terms of Euclidean norm:
`detNorm x = ‖x‖ ^ 4 - 4 * (x.re * x.imIJ - x.imI * x.imJ) ^ 2`. -/
theorem detNorm_eq_norm_pow_four_sub (x : Bicomplex ℝ) :
    detNorm x = ‖x‖ ^ 4 - 4 * (x.re * x.imIJ - x.imI * x.imJ) ^ 2 := by
  have h4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
  rw [detNorm_def, h4, norm_sq_eq_sum_sq]
  ring

/-- A real bicomplex number `x : Bicomplex ℝ` is a unit if and only if both Peirce components are
nonzero. -/
theorem isUnit_iff_peirce_ne_zero {x : Bicomplex ℝ} :
    IsUnit x ↔ (peirceComplexAlgEquiv x).1 ≠ 0 ∧ (peirceComplexAlgEquiv x).2 ≠ 0 := by
  rw [isUnit_iff_isUnit_detNorm, isUnit_iff_ne_zero, detNorm_eq_normSq_peirce, mul_ne_zero_iff,
    pow_ne_zero_iff two_ne_zero, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff, norm_ne_zero_iff]

/-! ### 3. Continuity, sharp `√2`-boundedness, and Peirce spectral norm -/

/-- Sharp `√2`-boundedness of bicomplex multiplication:
`‖x * y‖ ≤ √2 * ‖x‖ * ‖y‖` for all `x, y : Bicomplex ℝ`. -/
theorem norm_mul_le (x y : Bicomplex ℝ) : ‖x * y‖ ≤ √2 * ‖x‖ * ‖y‖ := by
  have hsq : ‖x * y‖ ^ 2 ≤ (√2 * ‖x‖ * ‖y‖) ^ 2 := by
    have hmul : (√2 * ‖x‖ * ‖y‖) ^ 2 = 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hmul, norm_sq_eq_peirce (x * y), norm_sq_eq_peirce x, norm_sq_eq_peirce y]
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, norm_mul]
    have h1 : 0 ≤ ‖(peirceComplexAlgEquiv x).1‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖(peirceComplexAlgEquiv x).2‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖(peirceComplexAlgEquiv y).1‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖(peirceComplexAlgEquiv y).2‖ ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg h1 h4, mul_nonneg h2 h3]
  have hnonneg : 0 ≤ √2 * ‖x‖ * ‖y‖ := by positivity
  exact le_of_sq_le_sq hsq hnonneg

/-- Multiplication on `Bicomplex ℝ` is jointly continuous. -/
noncomputable instance instContinuousMulReal : ContinuousMul (Bicomplex ℝ) := by
  let f : Bicomplex ℝ →ₗ[ℝ] Bicomplex ℝ →ₗ[ℝ] Bicomplex ℝ :=
    LinearMap.mk₂ ℝ (· * ·) add_mul smul_mul_assoc mul_add mul_smul_comm
  have hf : IsBoundedBilinearMap ℝ fun p : Bicomplex ℝ × Bicomplex ℝ ↦ f p.1 p.2 :=
    { add_left := f.map_add₂
      smul_left := f.map_smul₂
      add_right := fun x ↦ (f x).map_add
      smul_right := fun c x y ↦ (f x).map_smul c y
      bound := ⟨√2, Real.sqrt_pos.mpr zero_lt_two, fun x y ↦ by
        simpa [f, mul_assoc] using norm_mul_le x y⟩ }
  exact ⟨hf.continuous⟩

/-- Topological ring instance on `Bicomplex ℝ`. -/
noncomputable instance instIsTopologicalRingReal : IsTopologicalRing (Bicomplex ℝ) where

/-- Strict submultiplicativity fails on `Bicomplex ℝ` at `1 + ij`, where
`‖(1 + ij) ^ 2‖ = 2 * √2 > 2 = ‖1 + ij‖ ^ 2`. -/
private theorem not_submultiplicative_witness :
    ‖((1 + ij : Bicomplex ℝ) ^ 2)‖ = 2 * √2 ∧
      ‖(1 + ij : Bicomplex ℝ)‖ ^ 2 = 2 ∧
      ‖(1 + ij : Bicomplex ℝ)‖ ^ 2 < ‖((1 + ij : Bicomplex ℝ) ^ 2)‖ := by
  have h1 : ‖(1 + ij : Bicomplex ℝ)‖ ^ 2 = 2 := by
    rw [norm_sq_eq_sum_sq]; simp; norm_num
  have h2 : ‖((1 + ij : Bicomplex ℝ) ^ 2)‖ = 2 * √2 := by
    have hsq : (1 + ij : Bicomplex ℝ) ^ 2 = 2 • (1 + ij) := by
      rw [sq]; ext <;> simp <;> ring
    have hnorm : ‖(2 • (1 + ij : Bicomplex ℝ))‖ = √((2 : ℝ) ^ 2 + 2 ^ 2) := by
      rw [norm_def]; simp
    have h42 : (2 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * 2 := by norm_num
    rw [hsq, hnorm, h42, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨h2, h1, ?_⟩
  rw [h1, h2]
  have hlt : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- The Peirce spectral norm `max ‖z₊‖ ‖z₋‖` on `Bicomplex ℝ`, which is an equivalent
submultiplicative algebra norm with `‖1‖ = 1`. -/
noncomputable def peirceSpectralNorm (x : Bicomplex ℝ) : ℝ :=
  max ‖(peirceComplexAlgEquiv x).1‖ ‖(peirceComplexAlgEquiv x).2‖

/-- Explicit formula for `Bicomplex.peirceSpectralNorm`. -/
theorem peirceSpectralNorm_def (x : Bicomplex ℝ) :
    peirceSpectralNorm x = max ‖(peirceComplexAlgEquiv x).1‖ ‖(peirceComplexAlgEquiv x).2‖ := by
  rfl

@[simp]
theorem peirceSpectralNorm_one : peirceSpectralNorm 1 = 1 := by
  rw [peirceSpectralNorm_def]
  simp [show ({ re := 1, im := 0 } : ℂ) = 1 from rfl]

/-- Submultiplicativity of `Bicomplex.peirceSpectralNorm`. -/
theorem peirceSpectralNorm_mul_le (x y : Bicomplex ℝ) :
    peirceSpectralNorm (x * y) ≤ peirceSpectralNorm x * peirceSpectralNorm y := by
  rw [peirceSpectralNorm_def, peirceSpectralNorm_def, peirceSpectralNorm_def]
  simp only [map_mul, Prod.fst_mul, Prod.snd_mul, norm_mul, max_le_iff]
  refine ⟨?_, ?_⟩
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)

/-- Comparison `‖x‖ ≤ peirceSpectralNorm x`. -/
theorem norm_le_peirceSpectralNorm (x : Bicomplex ℝ) : ‖x‖ ≤ peirceSpectralNorm x := by
  have hsq : ‖x‖ ^ 2 ≤ (peirceSpectralNorm x) ^ 2 := by
    rw [norm_sq_eq_peirce, peirceSpectralNorm_def]
    have h1 : ‖(peirceComplexAlgEquiv x).1‖ ^ 2 ≤
        (max ‖(peirceComplexAlgEquiv x).1‖ ‖(peirceComplexAlgEquiv x).2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
    have h2 : ‖(peirceComplexAlgEquiv x).2‖ ^ 2 ≤
        (max ‖(peirceComplexAlgEquiv x).1‖ ‖(peirceComplexAlgEquiv x).2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
    linarith
  exact le_of_sq_le_sq hsq (by unfold peirceSpectralNorm; positivity)

/-- Comparison `peirceSpectralNorm x ≤ √2 * ‖x‖`. -/
theorem peirceSpectralNorm_le_sqrt_two_mul_norm (x : Bicomplex ℝ) :
    peirceSpectralNorm x ≤ √2 * ‖x‖ := by
  have hsq : (peirceSpectralNorm x) ^ 2 ≤ (√2 * ‖x‖) ^ 2 := by
    have hrhs : (√2 * ‖x‖) ^ 2 = 2 * ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [hrhs, norm_sq_eq_peirce, peirceSpectralNorm_def]
    have h2div : 2 * ((‖(peirceComplexAlgEquiv x).1‖ ^ 2 +
        ‖(peirceComplexAlgEquiv x).2‖ ^ 2) / 2) =
        ‖(peirceComplexAlgEquiv x).1‖ ^ 2 + ‖(peirceComplexAlgEquiv x).2‖ ^ 2 := by ring
    rw [h2div]
    rcases le_total ‖(peirceComplexAlgEquiv x).1‖ ‖(peirceComplexAlgEquiv x).2‖ with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖(peirceComplexAlgEquiv x).1‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖(peirceComplexAlgEquiv x).2‖]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Continuous `ℝ`-linear equivalence `Bicomplex ℝ ≃L[ℝ] ℂ × ℂ` induced by
`peirceComplexAlgEquiv`. -/
@[expose] noncomputable def peirceComplexContinuousLinearEquiv : Bicomplex ℝ ≃L[ℝ] ℂ × ℂ where
  __ := peirceComplexAlgEquiv.toLinearEquiv
  continuous_toFun := by
    change Continuous ⇑peirceComplexAlgEquiv
    have hto : ⇑peirceComplexAlgEquiv = fun x ↦
        (Complex.ofReal (x.re + x.imIJ) + Complex.ofReal (x.imI - x.imJ) * Complex.I,
         Complex.ofReal (x.re - x.imIJ) + Complex.ofReal (x.imI + x.imJ) * Complex.I) := by
      funext x
      apply Prod.ext <;> apply Complex.ext <;> simp
    rw [hto]
    refine Continuous.prodMk ?_ ?_
    · exact (Complex.continuous_ofReal.comp (continuous_re.add continuous_imIJ)).add
        ((Complex.continuous_ofReal.comp (continuous_imI.sub continuous_imJ)).mul continuous_const)
    · exact (Complex.continuous_ofReal.comp (continuous_re.sub continuous_imIJ)).add
        ((Complex.continuous_ofReal.comp (continuous_imI.add continuous_imJ)).mul continuous_const)
  continuous_invFun := by
    change Continuous ⇑peirceComplexAlgEquiv.symm
    have hinv : ⇑peirceComplexAlgEquiv.symm = fun p : ℂ × ℂ ↦
        (⟨(2 : ℝ)⁻¹ * (p.1.re + p.2.re), (2 : ℝ)⁻¹ * (p.1.im + p.2.im),
         (2 : ℝ)⁻¹ * (p.2.im - p.1.im), (2 : ℝ)⁻¹ * (p.1.re - p.2.re)⟩ : Bicomplex ℝ) :=
      funext fun p ↦ peirceComplexAlgEquiv_symm_apply p
    rw [hinv]
    refine continuous_mk ?_ ?_ ?_ ?_
    · exact continuous_const.mul
        ((Complex.continuous_re.comp continuous_fst).add
          (Complex.continuous_re.comp continuous_snd))
    · exact continuous_const.mul
        ((Complex.continuous_im.comp continuous_fst).add
          (Complex.continuous_im.comp continuous_snd))
    · exact continuous_const.mul
        ((Complex.continuous_im.comp continuous_snd).sub
          (Complex.continuous_im.comp continuous_fst))
    · exact continuous_const.mul
        ((Complex.continuous_re.comp continuous_fst).sub
          (Complex.continuous_re.comp continuous_snd))

/-! ### 4. Coordinatewise unconditional summability and real exponential series -/

section Series

variable {α : Type*} {L : SummationFilter α}

private noncomputable def coordLinearEquiv : Bicomplex ℝ ≃L[ℝ] ℝ × ℝ × ℝ × ℝ where
  toFun x := (x.re, x.imI, x.imJ, x.imIJ)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_re.prodMk (continuous_imI.prodMk
    (continuous_imJ.prodMk continuous_imIJ))
  continuous_invFun := continuous_mk continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_snd))

private def reAddHom : Bicomplex ℝ →+ ℝ where
  toFun := Bicomplex.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def imIAddHom : Bicomplex ℝ →+ ℝ where
  toFun := Bicomplex.imI
  map_zero' := rfl
  map_add' _ _ := rfl

private def imJAddHom : Bicomplex ℝ →+ ℝ where
  toFun := Bicomplex.imJ
  map_zero' := rfl
  map_add' _ _ := rfl

private def imIJAddHom : Bicomplex ℝ →+ ℝ where
  toFun := Bicomplex.imIJ
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A family `f : α → Bicomplex ℝ` has sum `s` if and only if each of its four real coordinates
has the corresponding coordinate sum. -/
theorem hasSum_iff_coords {f : α → Bicomplex ℝ} {s : Bicomplex ℝ} :
    HasSum f s L ↔
      HasSum (fun a ↦ (f a).re) s.re L ∧
      HasSum (fun a ↦ (f a).imI) s.imI L ∧
      HasSum (fun a ↦ (f a).imJ) s.imJ L ∧
      HasSum (fun a ↦ (f a).imIJ) s.imIJ L := by
  constructor
  · intro hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Function.comp_def, reAddHom] using hf.map reAddHom continuous_re
    · simpa [Function.comp_def, imIAddHom] using hf.map imIAddHom continuous_imI
    · simpa [Function.comp_def, imJAddHom] using hf.map imJAddHom continuous_imJ
    · simpa [Function.comp_def, imIJAddHom] using hf.map imIJAddHom continuous_imIJ
  · rintro ⟨h0, h1, h2, h3⟩
    have hprod : HasSum (fun a ↦ coordLinearEquiv (f a)) (coordLinearEquiv s) L := by
      simpa [coordLinearEquiv] using h0.prodMk (h1.prodMk (h2.prodMk h3))
    simpa [Function.comp_def, coordLinearEquiv] using
      hprod.map coordLinearEquiv.symm.toLinearMap coordLinearEquiv.symm.continuous

/-- A family `f : α → Bicomplex ℝ` is unconditionally summable if and only if all four real
coordinate families are summable. -/
theorem summable_iff_coords {f : α → Bicomplex ℝ} :
    Summable f L ↔
      Summable (fun a ↦ (f a).re) L ∧
      Summable (fun a ↦ (f a).imI) L ∧
      Summable (fun a ↦ (f a).imJ) L ∧
      Summable (fun a ↦ (f a).imIJ) L := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h0, h1, h2, h3⟩ := hasSum_iff_coords.mp hs
    exact ⟨⟨s.re, h0⟩, ⟨s.imI, h1⟩, ⟨s.imJ, h2⟩, ⟨s.imIJ, h3⟩⟩
  · rintro ⟨⟨s0, h0⟩, ⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩
    exact ⟨⟨s0, s1, s2, s3⟩, hasSum_iff_coords.mpr ⟨h0, h1, h2, h3⟩⟩

/-- Coordinatewise `tsum` formula for a summable family `f : α → Bicomplex ℝ`. -/
theorem tsum_eq_mk_tsum [L.NeBot] {f : α → Bicomplex ℝ} (hf : Summable f L) :
    (∑'[L] a, f a) =
      ⟨∑'[L] a, (f a).re, ∑'[L] a, (f a).imI, ∑'[L] a, (f a).imJ, ∑'[L] a, (f a).imIJ⟩ := by
  obtain ⟨h0, h1, h2, h3⟩ := hasSum_iff_coords.mp hf.hasSum
  exact Bicomplex.ext h0.tsum_eq.symm h1.tsum_eq.symm h2.tsum_eq.symm h3.tsum_eq.symm

/-- Basis-expansion `tsum` formula for a summable family `f : α → Bicomplex ℝ`. -/
theorem tsum_eq_basis_sum [L.NeBot] {f : α → Bicomplex ℝ} (hf : Summable f L) :
    (∑'[L] a, f a) =
      (∑'[L] a, (f a).re : ℝ) • (1 : Bicomplex ℝ) +
      (∑'[L] a, (f a).imI : ℝ) • i +
      (∑'[L] a, (f a).imJ : ℝ) • j +
      (∑'[L] a, (f a).imIJ : ℝ) • ij := by
  rw [tsum_eq_mk_tsum hf]
  ext <;> simp

/-- For a summable sequence `f : ℕ → Bicomplex ℝ`, the finite partial sums converge sequentially
to `∑' n, f n`. -/
theorem tendsto_sum_range_tsum {f : ℕ → Bicomplex ℝ} (hf : Summable f) :
    Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds (∑' n, f n)) :=
  hf.hasSum.tendsto_sum_nat

@[simp, norm_cast]
theorem hasSum_coe {f : α → ℝ} {r : ℝ} :
    HasSum (fun a ↦ (f a : Bicomplex ℝ)) (r : Bicomplex ℝ) L ↔ HasSum f r L := by
  rw [hasSum_iff_coords]
  simp [hasSum_zero]

@[simp, norm_cast]
theorem summable_coe {f : α → ℝ} :
    Summable (fun a ↦ (f a : Bicomplex ℝ)) L ↔ Summable f L := by
  rw [summable_iff_coords]
  simp [summable_zero]

@[norm_cast]
theorem tsum_coe [L.NeBot] (f : α → ℝ) :
    (∑'[L] a, (f a : Bicomplex ℝ)) = (∑'[L] a, f a : ℝ) := by
  by_cases hf : Summable f L
  · exact (hasSum_coe.mpr hf.hasSum).tsum_eq
  · have hf' : ¬ Summable (fun a ↦ (f a : Bicomplex ℝ)) L := by rwa [summable_coe]
    simp [tsum_eq_zero_of_not_summable, hf, hf']

/-- Scalar-multiple sum preservation: if `HasSum f s L` in `ℝ`, then
`HasSum (fun a ↦ f a • z) (s • z) L` in `Bicomplex ℝ`. -/
theorem hasSum_smul_real {f : α → ℝ} {s : ℝ} (hf : HasSum f s L) (z : Bicomplex ℝ) :
    HasSum (fun a ↦ f a • z) (s • z) L :=
  hf.smul_const z

/-- Scalar-multiple `tsum` formula in `Bicomplex ℝ`. -/
theorem tsum_smul_real [L.NeBot] {f : α → ℝ} (hf : Summable f L) (z : Bicomplex ℝ) :
    (∑'[L] a, f a • z) = (∑'[L] a, f a) • z :=
  (hasSum_smul_real hf.hasSum z).tsum_eq

/-- Unconditional real exponential series in `Bicomplex ℝ`:
`HasSum (fun n ↦ ((c * t) ^ n / n!) • z) (Real.exp (c * t) • z)`. -/
theorem hasSum_exp_smul (c t : ℝ) (z : Bicomplex ℝ) :
    HasSum (fun n : ℕ ↦ ((c * t) ^ n / (n ! : ℝ)) • z) (Real.exp (c * t) • z) := by
  have hexp : HasSum (fun n : ℕ ↦ (c * t) ^ n / (n ! : ℝ)) (Real.exp (c * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * t)
  exact hasSum_smul_real hexp z

/-- Exponential scalar-multiple `tsum` formula in `Bicomplex ℝ`:
`∑' n, ((c * t) ^ n / n!) • z = Real.exp (c * t) • z`. -/
theorem tsum_exp_smul (c t : ℝ) (z : Bicomplex ℝ) :
    (∑' n : ℕ, ((c * t) ^ n / (n ! : ℝ)) • z) = Real.exp (c * t) • z :=
  (hasSum_exp_smul c t z).tsum_eq

end Series

/-! ### 5. Bicomplex exponential via idempotent splitting -/

section Exponential

/-- The bicomplex exponential `exp w = ∑' n : ℕ, (n!)⁻¹ • w ^ n` on `Bicomplex ℝ`. -/
noncomputable def exp (w : Bicomplex ℝ) : Bicomplex ℝ :=
  ∑' n : ℕ, (n ! : ℝ)⁻¹ • w ^ n

/-- Explicit series definition of `Bicomplex.exp`. -/
theorem exp_def (w : Bicomplex ℝ) : exp w = ∑' n : ℕ, (n ! : ℝ)⁻¹ • w ^ n := by
  rfl

private lemma hasSum_exp_peirce (w : Bicomplex ℝ) :
    HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ • w ^ n)
      (peirceComplexAlgEquiv.symm
        (Complex.exp (peirceComplexAlgEquiv w).1, Complex.exp (peirceComplexAlgEquiv w).2)) := by
  have h1 : HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ • (peirceComplexAlgEquiv w).1 ^ n)
      (Complex.exp (peirceComplexAlgEquiv w).1) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [Complex.real_smul, div_eq_inv_mul, mul_comm] using
      NormedSpace.expSeries_div_hasSum_exp (peirceComplexAlgEquiv w).1
  have h2 : HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ • (peirceComplexAlgEquiv w).2 ^ n)
      (Complex.exp (peirceComplexAlgEquiv w).2) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [Complex.real_smul, div_eq_inv_mul, mul_comm] using
      NormedSpace.expSeries_div_hasSum_exp (peirceComplexAlgEquiv w).2
  have hprod := h1.prodMk h2
  have hback := hprod.map peirceComplexContinuousLinearEquiv.symm.toLinearMap
    peirceComplexContinuousLinearEquiv.symm.continuous
  convert hback using 1
  · funext n
    have hsmul : (peirceComplexAlgEquiv.symm
        ((n ! : ℝ)⁻¹ • (peirceComplexAlgEquiv w).1 ^ n,
          (n ! : ℝ)⁻¹ • (peirceComplexAlgEquiv w).2 ^ n)) = (n ! : ℝ)⁻¹ • w ^ n := by
      apply peirceComplexAlgEquiv.injective
      rw [AlgEquiv.apply_symm_apply, map_smul, map_pow]
      rfl
    exact hsmul.symm
  · rfl

/-- The power series `(n!)⁻¹ • w ^ n` is unconditionally summable with sum `Bicomplex.exp w`. -/
theorem hasSum_exp (w : Bicomplex ℝ) :
    HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ • w ^ n) (exp w) := by
  have h := hasSum_exp_peirce w
  simpa only [exp, h.tsum_eq] using h

/-- Summability of the bicomplex exponential series. -/
theorem summable_exp (w : Bicomplex ℝ) : Summable (fun n : ℕ ↦ (n ! : ℝ)⁻¹ • w ^ n) :=
  (hasSum_exp w).summable

/-- Peirce idempotent image of `Bicomplex.exp w`. -/
theorem peirceComplexAlgEquiv_exp (w : Bicomplex ℝ) :
    peirceComplexAlgEquiv (exp w) =
      (Complex.exp (peirceComplexAlgEquiv w).1, Complex.exp (peirceComplexAlgEquiv w).2) := by
  have h := hasSum_exp_peirce w
  rw [exp, h.tsum_eq, AlgEquiv.apply_symm_apply]

/-- Idempotent splitting formula for `Bicomplex.exp w`:
`exp w = ofComplexIReal (Complex.exp z₊) * ePlus + ofComplexIReal (Complex.exp z₋) * eMinus`. -/
theorem exp_eq_peirce_idempotent (w : Bicomplex ℝ) :
    exp w =
      ofComplexIReal (Complex.exp (peirceComplexAlgEquiv w).1) * (ePlus : Bicomplex ℝ) +
      ofComplexIReal (Complex.exp (peirceComplexAlgEquiv w).2) * (eMinus : Bicomplex ℝ) := by
  rw [← peirceComplexAlgEquiv_symm_eq_idempotent_sum
    (Complex.exp (peirceComplexAlgEquiv w).1, Complex.exp (peirceComplexAlgEquiv w).2)]
  apply peirceComplexAlgEquiv.injective
  rw [peirceComplexAlgEquiv_exp, AlgEquiv.apply_symm_apply]

/-- Functional equation `exp (w₁ + w₂) = exp w₁ * exp w₂` for `Bicomplex.exp`. -/
theorem exp_add (w₁ w₂ : Bicomplex ℝ) : exp (w₁ + w₂) = exp w₁ * exp w₂ := by
  apply peirceComplexAlgEquiv.injective
  rw [map_mul, peirceComplexAlgEquiv_exp, peirceComplexAlgEquiv_exp, peirceComplexAlgEquiv_exp,
    map_add, Prod.fst_add, Prod.snd_add, Prod.mk_mul_mk, Complex.exp_add, Complex.exp_add]

@[simp]
theorem exp_zero : exp 0 = 1 := by
  apply peirceComplexAlgEquiv.injective
  rw [peirceComplexAlgEquiv_exp, map_zero, Prod.fst_zero, Prod.snd_zero, Complex.exp_zero, map_one]
  rfl

@[simp, norm_cast]
theorem exp_coe (r : ℝ) : exp (r : Bicomplex ℝ) = (Real.exp r : Bicomplex ℝ) := by
  apply peirceComplexAlgEquiv.injective
  have hpe (s : ℝ) : peirceComplexAlgEquiv (s : Bicomplex ℝ) = ((s : ℂ), (s : ℂ)) := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  rw [peirceComplexAlgEquiv_exp, hpe r, hpe (Real.exp r)]
  apply Prod.ext <;> exact (Complex.ofReal_exp r).symm

end Exponential

/-! ### 6. Non-vacuity and analytic sharpness witnesses -/

/-- Real bicomplex witness exercising orthonormal basis norm, unit criterion via Peirce splitting,
multiplicative bound vs failure of strict submultiplicativity at `1 + ij`, and exponential
additivity `exp (i + j) = exp i * exp j`. -/
private theorem real_norm_and_exp_witness :
    ‖(1 + i : Bicomplex ℝ)‖ = √2 ∧
      IsUnit (1 + i : Bicomplex ℝ) ∧
      ¬ IsUnit (1 + ij : Bicomplex ℝ) ∧
      ‖((1 + ij : Bicomplex ℝ) ^ 2)‖ > ‖(1 + ij : Bicomplex ℝ)‖ ^ 2 ∧
      exp (i + j) = exp i * exp j := by
  refine ⟨?_, ?_, ?_, not_submultiplicative_witness.2.2, exp_add i j⟩
  · rw [norm_def]; simp; norm_num
  · rw [isUnit_iff_peirce_ne_zero]
    constructor <;> intro h <;> have hre := congrArg Complex.re h <;> simp at hre
  · rw [isUnit_iff_peirce_ne_zero]
    intro ⟨_, h2⟩
    exact h2 (by apply Complex.ext <;> simp)

end PaperLib.Bicomplex
