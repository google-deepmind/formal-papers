module

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Real Split-Complex Numbers: Euclidean Hilbert Space, Polar Decomposition, and Hyperbolic Annuli

This module equips the real split-complex algebra `SplitComplex ℝ := QuadraticAlgebra ℝ 1 0` with
its canonical two-dimensional Euclidean inner-product and topological-ring structures (without
creating any additive-group or `ℝ`-module diamond with `QuadraticAlgebra`), proves the sharp
norm-multiplication bound `‖z * w‖ ≤ √2 * ‖z‖ * ‖w‖` and continuous linear/null-coordinate APIs,
and develops the split-exponential map, the right unit hyperbola, the right wedge polar
decomposition, and the topological characterization of hyperbolic annuli.

## Main declarations

- `PaperLib.SplitComplex.instInnerReal`, `PaperLib.SplitComplex.instNormedAddCommGroupReal`,
  `PaperLib.SplitComplex.instInnerProductSpaceReal`, `PaperLib.SplitComplex.equivWithLp2LIE`,
  `PaperLib.SplitComplex.finrank_real`: two-dimensional real Hilbert-space structure on
  `SplitComplex ℝ` isometrically isomorphic to `WithLp 2 (ℝ × ℝ)`.
- `PaperLib.SplitComplex.equivRealProdCLM`, `PaperLib.SplitComplex.reCLM`,
  `PaperLib.SplitComplex.imCLM`, `PaperLib.SplitComplex.ofRealLI`,
  `PaperLib.SplitComplex.ofRealCLM`, `PaperLib.SplitComplex.conjLIE`,
  `PaperLib.SplitComplex.toNullCoordsCLE`, `PaperLib.SplitComplex.mulBilinear`,
  `PaperLib.SplitComplex.norm_mul_le`: continuous linear maps, null-coordinate continuous linear
  equivalence, sharp submultiplicative constant `√2` (attained at `1 + ω`), and
  topological-algebra instances.
- `PaperLib.SplitComplex.splitModSq`, `PaperLib.SplitComplex.splitMod`: indefinite split modulus
  squared `z.im ^ 2 - z.re ^ 2 = -QuadraticAlgebra.norm z` and non-negative split modulus.
- `PaperLib.SplitComplex.exp`, `PaperLib.SplitComplex.expImag`,
  `PaperLib.SplitComplex.expImagUnit`: split-exponential map, hyperbolic-angle parametrization
  `cosh θ + ω sinh θ`, and unit-group lifting with integer-power addition formula.
- `PaperLib.SplitComplex.rightUnitHyperbola`, `PaperLib.SplitComplex.rightWedge`,
  `PaperLib.SplitComplex.polarRadius`, `PaperLib.SplitComplex.polarAngle`,
  `PaperLib.SplitComplex.polarRadius_smul_expImag_polarAngle`,
  `PaperLib.SplitComplex.eq_polarRadius_and_polarAngle_of_smul_expImag`: hyperbolic polar
  decomposition and smoothness on the right wedge.
- `PaperLib.SplitComplex.hyperbolicAnnulus`,
  `PaperLib.SplitComplex.isSimplyConnected_hyperbolicAnnulus_iff`: openness, polar membership, and
  sharp simple-connectivity criterion (`a < b ∧ 0 < b`) for hyperbolic annuli.

## References

* Sreedev Manikoth, *Split-harmonic maps and the interpolation problem for timelike minimal
  surfaces*, arXiv:2210.17137 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SplitComplex

open _root_.SplitComplex
open scoped QuadraticAlgebra RealInnerProductSpace

/-! ### 1. Euclidean Hilbert-space structure on `SplitComplex ℝ` -/

/-- Euclidean real inner product on `SplitComplex ℝ`, given on coordinates by
$\langle z, w \rangle = z.\mathrm{re}\,w.\mathrm{re} + z.\mathrm{im}\,w.\mathrm{im}$. -/
instance instInnerReal : Inner ℝ (SplitComplex ℝ) where
  inner z w := z.re * w.re + z.im * w.im

/-- Coordinate formula for the Euclidean inner product on `SplitComplex ℝ`. -/
@[simp, grind =]
lemma real_inner_apply (z w : SplitComplex ℝ) :
    inner ℝ z w = z.re * w.re + z.im * w.im := rfl

/-- Two-dimensional Euclidean `NormedAddCommGroup` structure on `SplitComplex ℝ`, built via
`InnerProductSpace.Core.toNormedAddCommGroup` so its `AddCommGroup` matches `QuadraticAlgebra`. -/
noncomputable instance instNormedAddCommGroupReal :
    NormedAddCommGroup (SplitComplex ℝ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SplitComplex ℝ) _ _ _
    { toInner := inferInstance
      conj_inner_symm := fun z w ↦ by simp [mul_comm]
      re_inner_nonneg := fun z ↦ add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)
      definite := fun z hz ↦ by
        change z.re * z.re + z.im * z.im = 0 at hz
        exact QuadraticAlgebra.ext
          (by simp only [QuadraticAlgebra.re_zero]
              nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im])
          (by simp only [QuadraticAlgebra.im_zero]
              nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im])
      add_left := fun x y z ↦ by
        simp only [real_inner_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
      smul_left := fun x y r ↦ by
        simp only [real_inner_apply, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
          smul_eq_mul, RCLike.conj_to_real]; ring }

/-- Two-dimensional real `InnerProductSpace` structure on `SplitComplex ℝ`, built via
`InnerProductSpace.ofCore` so its `Module ℝ` action matches `QuadraticAlgebra`. -/
noncomputable instance instInnerProductSpaceReal :
    InnerProductSpace ℝ (SplitComplex ℝ) :=
  InnerProductSpace.ofCore _

private lemma smul_defeq_check (r : ℝ) (z : SplitComplex ℝ) :
    @SMul.smul ℝ (SplitComplex ℝ) NormedSpace.toModule.toSMul r z = r • z := rfl

/-- Explicit Euclidean norm formula `‖z‖ = √(z.re ^ 2 + z.im ^ 2)` on `SplitComplex ℝ`. -/
@[grind =]
lemma norm_def (z : SplitComplex ℝ) : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := by
  rw [norm_eq_sqrt_real_inner, real_inner_apply]; simp [sq]

/-- Squared Euclidean norm `‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2` on `SplitComplex ℝ`. -/
@[simp, grind =]
lemma norm_sq_eq (z : SplitComplex ℝ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [norm_def, Real.sq_sqrt (by positivity)]

/-- Explicit Euclidean distance formula on `SplitComplex ℝ`. -/
@[grind =]
lemma dist_eq_sqrt (z w : SplitComplex ℝ) :
    dist z w = √((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) := by
  rw [dist_eq_norm, norm_def]; simp

/-- The multiplicative identity `1 : SplitComplex ℝ` has Euclidean norm `1`. -/
@[grind =]
lemma norm_one : ‖(1 : SplitComplex ℝ)‖ = 1 := by rw [norm_def]; simp

/-- `SplitComplex ℝ` satisfies `‖(1 : SplitComplex ℝ)‖ = 1`. -/
@[expose] noncomputable instance instNormOneClassReal : NormOneClass (SplitComplex ℝ) :=
  ⟨norm_one⟩

/-- The split-imaginary unit `ω : SplitComplex ℝ` has Euclidean norm `1`. -/
@[simp, grind =]
lemma norm_omega_real : ‖(QuadraticAlgebra.omega : SplitComplex ℝ)‖ = 1 := by
  rw [norm_def]; simp

/-- Embedding a real scalar via `algebraMap ℝ (SplitComplex ℝ)` preserves the norm. -/
@[simp, grind =]
lemma norm_ofReal (r : ℝ) : ‖algebraMap ℝ (SplitComplex ℝ) r‖ = |r| := by
  rw [norm_def]; simp [Real.sqrt_sq_eq_abs]

/-- Split-complex conjugation `star` is a Euclidean isometry: `‖star z‖ = ‖z‖`. -/
@[simp, grind =]
lemma norm_star (z : SplitComplex ℝ) : ‖star z‖ = ‖z‖ := by rw [norm_def, norm_def]; simp

/-- The negative null idempotent `e_- = (1 - ω) / 2` has Euclidean norm `√2 / 2`. -/
@[simp, grind =]
lemma norm_eMinus : ‖(eMinus : SplitComplex ℝ)‖ = √2 / 2 := by
  rw [norm_def, re_eMinus, im_eMinus]
  have h1 : (⅟(2 : ℝ)) ^ 2 + (-⅟(2 : ℝ)) ^ 2 = (√2 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  rw [h1, Real.sqrt_sq (by positivity)]

/-- The positive null idempotent `e_+ = (1 + ω) / 2` has Euclidean norm `√2 / 2`. -/
@[simp, grind =]
lemma norm_ePlus : ‖(ePlus : SplitComplex ℝ)‖ = √2 / 2 := by
  rw [← star_eMinus, norm_star, norm_eMinus]

/-- Linear isometric equivalence between `SplitComplex ℝ` and `WithLp 2 (ℝ × ℝ)`. -/
@[expose] noncomputable def equivWithLp2LIE : SplitComplex ℝ ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun z := WithLp.toLp 2 (z.re, z.im)
  invFun p := ⟨(WithLp.ofLp p).1, (WithLp.ofLp p).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    change ‖WithLp.toLp 2 (z.re, z.im)‖ = ‖z‖
    rw [WithLp.prod_norm_eq_of_L2, norm_def]; simp [Real.norm_eq_abs, sq_abs]

/-- Coordinate definition of `PaperLib.SplitComplex.equivWithLp2LIE`. -/
lemma equivWithLp2LIE_def (z : SplitComplex ℝ) :
    equivWithLp2LIE z = WithLp.toLp 2 (z.re, z.im) := rfl

@[simp, grind =]
lemma equivWithLp2LIE_apply (z : SplitComplex ℝ) :
    equivWithLp2LIE z = WithLp.toLp 2 (z.re, z.im) := rfl

@[simp, grind =]
lemma equivWithLp2LIE_symm_apply (p : WithLp 2 (ℝ × ℝ)) :
    equivWithLp2LIE.symm p = ⟨(WithLp.ofLp p).1, (WithLp.ofLp p).2⟩ := rfl

/-- `SplitComplex ℝ` is finite-dimensional over `ℝ`. -/
@[expose] instance instFiniteDimensionalReal : FiniteDimensional ℝ (SplitComplex ℝ) :=
  inferInstance

/-- The real vector-space dimension of `SplitComplex ℝ` is `2`. -/
@[simp, grind =]
theorem finrank_real : Module.finrank ℝ (SplitComplex ℝ) = 2 :=
  QuadraticAlgebra.finrank_eq_two 1 0

/-- `SplitComplex ℝ` is a complete metric space under its Euclidean norm. -/
@[expose] noncomputable instance instCompleteSpaceReal : CompleteSpace (SplitComplex ℝ) :=
  have h : IsUniformEmbedding equivWithLp2LIE.toLinearEquiv.toEquiv.symm :=
    equivWithLp2LIE.toContinuousLinearEquiv.symm.isUniformEmbedding
  (completeSpace_congr h).1 inferInstance

/-- `SplitComplex ℝ` is a proper metric space (closed bounded subsets are compact). -/
@[expose] noncomputable instance instProperSpaceReal : ProperSpace (SplitComplex ℝ) :=
  FiniteDimensional.proper ℝ (SplitComplex ℝ)

/-! ### 2. Continuous linear maps, null coordinates, topological algebra, and split modulus -/

/-- Continuous `ℝ`-linear equivalence `SplitComplex ℝ ≃L[ℝ] ℝ × ℝ` sending `z ↦ (z.re, z.im)`. -/
@[expose] noncomputable def equivRealProdCLM : SplitComplex ℝ ≃L[ℝ] ℝ × ℝ :=
  equivWithLp2LIE.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)

/-- Definitional presentation of `PaperLib.SplitComplex.equivRealProdCLM`. -/
lemma equivRealProdCLM_def :
    equivRealProdCLM =
      equivWithLp2LIE.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) :=
  rfl

@[simp, grind =]
lemma equivRealProdCLM_apply (z : SplitComplex ℝ) : equivRealProdCLM z = (z.re, z.im) := rfl

@[simp, grind =]
lemma equivRealProdCLM_symm_apply (p : ℝ × ℝ) : equivRealProdCLM.symm p = ⟨p.1, p.2⟩ := rfl

/-- Continuous `ℝ`-linear projection onto the real part `z ↦ z.re`. -/
@[expose] noncomputable def reCLM : SplitComplex ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp equivRealProdCLM.toContinuousLinearMap

/-- Definitional presentation of `PaperLib.SplitComplex.reCLM`. -/
lemma reCLM_def :
    reCLM = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp equivRealProdCLM.toContinuousLinearMap := rfl

@[simp, grind =]
lemma reCLM_apply (z : SplitComplex ℝ) : reCLM z = z.re := rfl

/-- Continuous `ℝ`-linear projection onto the split-imaginary part `z ↦ z.im`. -/
@[expose] noncomputable def imCLM : SplitComplex ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp equivRealProdCLM.toContinuousLinearMap

/-- Definitional presentation of `PaperLib.SplitComplex.imCLM`. -/
lemma imCLM_def :
    imCLM = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp equivRealProdCLM.toContinuousLinearMap := rfl

@[simp, grind =]
lemma imCLM_apply (z : SplitComplex ℝ) : imCLM z = z.im := rfl

/-- Linear isometric embedding of `ℝ` into `SplitComplex ℝ` via `algebraMap`. -/
@[expose] noncomputable def ofRealLI : ℝ →ₗᵢ[ℝ] SplitComplex ℝ where
  toLinearMap := Algebra.linearMap ℝ (SplitComplex ℝ)
  norm_map' r := by simp [Real.norm_eq_abs]

/-- Definitional formula for `PaperLib.SplitComplex.ofRealLI`. -/
lemma ofRealLI_def (r : ℝ) : ofRealLI r = algebraMap ℝ (SplitComplex ℝ) r := rfl

@[simp, grind =]
lemma ofRealLI_apply (r : ℝ) : ofRealLI r = algebraMap ℝ (SplitComplex ℝ) r := rfl

/-- Continuous `ℝ`-linear map embedding `ℝ` into `SplitComplex ℝ`. -/
@[expose] noncomputable def ofRealCLM : ℝ →L[ℝ] SplitComplex ℝ := ofRealLI.toContinuousLinearMap

/-- Definitional presentation of `PaperLib.SplitComplex.ofRealCLM`. -/
lemma ofRealCLM_def : ofRealCLM = ofRealLI.toContinuousLinearMap := rfl

@[simp, grind =]
lemma ofRealCLM_apply (r : ℝ) : ofRealCLM r = algebraMap ℝ (SplitComplex ℝ) r := rfl

/-- Split-complex conjugation `star` as an `ℝ`-linear isometric equivalence. -/
@[expose] noncomputable def conjLIE : SplitComplex ℝ ≃ₗᵢ[ℝ] SplitComplex ℝ where
  toLinearEquiv := (QuadraticAlgebra.starAlgEquiv (R := ℝ) (a := 1) (b := 0)).toLinearEquiv
  norm_map' := norm_star

/-- Definitional formula for `PaperLib.SplitComplex.conjLIE`. -/
lemma conjLIE_def (z : SplitComplex ℝ) : conjLIE z = star z := rfl

@[simp, grind =]
lemma conjLIE_apply (z : SplitComplex ℝ) : conjLIE z = star z := rfl

@[simp, grind =]
lemma conjLIE_symm_apply (z : SplitComplex ℝ) : conjLIE.symm z = star z := rfl

/-- Continuous `ℝ`-linear equivalence to null coordinates `z ↦ (z.re - z.im, z.re + z.im)` with
inverse `(u, v) ↦ ⟨(v + u) / 2, (v - u) / 2⟩`. -/
@[expose] noncomputable def toNullCoordsCLE : SplitComplex ℝ ≃L[ℝ] ℝ × ℝ :=
  (toNullCoordsFieldAlgEquiv (K := ℝ)).toLinearEquiv.toContinuousLinearEquiv

/-- Definitional presentation of `PaperLib.SplitComplex.toNullCoordsCLE`. -/
lemma toNullCoordsCLE_def :
    toNullCoordsCLE =
      (toNullCoordsFieldAlgEquiv (K := ℝ)).toLinearEquiv.toContinuousLinearEquiv := rfl

@[simp, grind =]
lemma toNullCoordsCLE_apply (z : SplitComplex ℝ) :
    toNullCoordsCLE z = (z.re - z.im, z.re + z.im) := rfl

@[simp, grind =]
lemma toNullCoordsCLE_symm_apply (p : ℝ × ℝ) :
    toNullCoordsCLE.symm p = ⟨(p.2 + p.1) / 2, (p.2 - p.1) / 2⟩ := rfl

/-- Continuity of the real-part projection `z ↦ z.re` on `SplitComplex ℝ`. -/
@[continuity, fun_prop]
lemma continuous_re : Continuous (QuadraticAlgebra.re : SplitComplex ℝ → ℝ) := reCLM.continuous

/-- Continuity of the split-imaginary projection `z ↦ z.im` on `SplitComplex ℝ`. -/
@[continuity, fun_prop]
lemma continuous_im : Continuous (QuadraticAlgebra.im : SplitComplex ℝ → ℝ) := imCLM.continuous

/-- Smoothness (`C^∞`) of the real-part projection `z ↦ z.re` on `SplitComplex ℝ`. -/
lemma contDiff_re : ContDiff ℝ ⊤ (QuadraticAlgebra.re : SplitComplex ℝ → ℝ) := reCLM.contDiff

/-- Smoothness (`C^∞`) of the split-imaginary projection `z ↦ z.im` on `SplitComplex ℝ`. -/
lemma contDiff_im : ContDiff ℝ ⊤ (QuadraticAlgebra.im : SplitComplex ℝ → ℝ) := imCLM.contDiff

/-- Split-complex conjugation `star` is continuous on `SplitComplex ℝ`. -/
@[expose] noncomputable instance instContinuousStarReal : ContinuousStar (SplitComplex ℝ) :=
  ⟨conjLIE.continuous⟩

/-- Smoothness (`C^∞`) of split-complex conjugation `star` on `SplitComplex ℝ`. -/
lemma contDiff_star : ContDiff ℝ ⊤ (star : SplitComplex ℝ → SplitComplex ℝ) := conjLIE.contDiff

/-- Continuity of the null-coordinate equivalence `toNullCoordsCLE`. -/
@[continuity, fun_prop]
lemma continuous_toNullCoordsCLE : Continuous (toNullCoordsCLE : SplitComplex ℝ → ℝ × ℝ) :=
  toNullCoordsCLE.continuous

/-- Smoothness (`C^∞`) of the null-coordinate equivalence `toNullCoordsCLE`. -/
lemma contDiff_toNullCoordsCLE : ContDiff ℝ ⊤ (toNullCoordsCLE : SplitComplex ℝ → ℝ × ℝ) :=
  toNullCoordsCLE.contDiff

/-- Smoothness (`C^∞`) of the inverse null-coordinate equivalence `toNullCoordsCLE.symm`. -/
lemma contDiff_toNullCoordsCLE_symm :
    ContDiff ℝ ⊤ (toNullCoordsCLE.symm : ℝ × ℝ → SplitComplex ℝ) :=
  toNullCoordsCLE.symm.contDiff

/-- Sharp Euclidean norm bound for split-complex multiplication:
`‖z * w‖ ≤ √2 * ‖z‖ * ‖w‖` for all `z, w : SplitComplex ℝ`. -/
theorem norm_mul_le (z w : SplitComplex ℝ) : ‖z * w‖ ≤ √2 * ‖z‖ * ‖w‖ := by
  have hsq : ‖z * w‖ ^ 2 ≤ (√2 * ‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), norm_sq_eq, norm_sq_eq, norm_sq_eq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul, zero_mul, add_zero]
    have hdiff :
        2 * (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) -
            ((z.re * w.re + z.im * w.im) ^ 2 + (z.re * w.im + z.im * w.re) ^ 2) =
          (z.re * w.re - z.im * w.im) ^ 2 + (z.re * w.im - z.im * w.re) ^ 2 := by ring
    linarith [hdiff, sq_nonneg (z.re * w.re - z.im * w.im), sq_nonneg (z.re * w.im - z.im * w.re)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Attainment of the sharp constant `√2` in `norm_mul_le` at the nonzero element
`1 + ω : SplitComplex ℝ`. -/
theorem norm_mul_one_add_omega_self :
    (1 + QuadraticAlgebra.omega : SplitComplex ℝ) ≠ 0 ∧
      ‖(1 + QuadraticAlgebra.omega : SplitComplex ℝ) * (1 + QuadraticAlgebra.omega)‖ =
        √2 * ‖(1 + QuadraticAlgebra.omega : SplitComplex ℝ)‖ *
          ‖(1 + QuadraticAlgebra.omega : SplitComplex ℝ)‖ := by
  refine ⟨fun h ↦ by simpa using congrArg QuadraticAlgebra.re h, ?_⟩
  rw [norm_def, norm_def]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, one_mul, zero_mul, add_zero, zero_add]
  have h8 : ((1 + 1) ^ 2 + (1 + 1) ^ 2 : ℝ) = (2 * √2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have h2 : ((1 : ℝ) ^ 2 + 1 ^ 2) = 2 := by norm_num
  rw [h8, h2, Real.sqrt_sq (by positivity)]
  calc
    2 * √2 = (√2 * √2) * √2 := by rw [Real.mul_self_sqrt (by positivity)]
    _ = √2 * √2 * √2 := rfl

/-- Multiplication on `SplitComplex ℝ` bundled as a continuous `ℝ`-bilinear map. -/
@[expose] noncomputable def mulBilinear :
    SplitComplex ℝ →L[ℝ] SplitComplex ℝ →L[ℝ] SplitComplex ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mul ℝ (SplitComplex ℝ)) (√2) norm_mul_le

/-- Definitional presentation of `PaperLib.SplitComplex.mulBilinear`. -/
lemma mulBilinear_def :
    mulBilinear = LinearMap.mkContinuous₂ (LinearMap.mul ℝ (SplitComplex ℝ)) (√2) norm_mul_le :=
  rfl

@[simp, grind =]
lemma mulBilinear_apply (z w : SplitComplex ℝ) : mulBilinear z w = z * w := rfl

/-- Split-complex multiplication is a bounded `ℝ`-bilinear map on `SplitComplex ℝ × SplitComplex ℝ`.
-/
theorem isBoundedBilinearMap_mul :
    IsBoundedBilinearMap ℝ (fun p : SplitComplex ℝ × SplitComplex ℝ ↦ p.1 * p.2) :=
  mulBilinear.isBoundedBilinearMap

/-- Split-complex multiplication is smooth (`C^∞`) on `SplitComplex ℝ × SplitComplex ℝ`. -/
theorem contDiff_mul :
    ContDiff ℝ ⊤ (fun p : SplitComplex ℝ × SplitComplex ℝ ↦ p.1 * p.2) :=
  isBoundedBilinearMap_mul.contDiff

/-- Continuity of multiplication on `SplitComplex ℝ`. -/
@[expose] noncomputable instance instContinuousMulReal : ContinuousMul (SplitComplex ℝ) :=
  ⟨isBoundedBilinearMap_mul.continuous⟩

/-- `SplitComplex ℝ` is a topological ring under its Euclidean topology. -/
@[expose] noncomputable instance instIsTopologicalRingReal : IsTopologicalRing (SplitComplex ℝ)
    where

/-- Indefinite split modulus squared `splitModSq z = z.im ^ 2 - z.re ^ 2`
(`= -QuadraticAlgebra.norm z`). -/
@[expose] def splitModSq (z : SplitComplex ℝ) : ℝ := z.im ^ 2 - z.re ^ 2

/-- Coordinate definition of `PaperLib.SplitComplex.splitModSq`. -/
lemma splitModSq_def (z : SplitComplex ℝ) : splitModSq z = z.im ^ 2 - z.re ^ 2 := rfl

@[grind =]
lemma splitModSq_apply (z : SplitComplex ℝ) : splitModSq z = z.im ^ 2 - z.re ^ 2 := rfl

/-- `PaperLib.SplitComplex.splitModSq` equals the negative of the algebraic quadratic norm. -/
lemma splitModSq_eq_neg_norm (z : SplitComplex ℝ) :
    splitModSq z = -QuadraticAlgebra.norm z := by
  rw [splitModSq_apply, norm_eq_re_sq_sub_im_sq]; ring

/-- Non-negative split modulus `splitMod z = √|z.im ^ 2 - z.re ^ 2|`. -/
@[expose] noncomputable def splitMod (z : SplitComplex ℝ) : ℝ := √|z.im ^ 2 - z.re ^ 2|

/-- Coordinate definition of `PaperLib.SplitComplex.splitMod`. -/
lemma splitMod_def (z : SplitComplex ℝ) : splitMod z = √|z.im ^ 2 - z.re ^ 2| := rfl

@[grind =]
lemma splitMod_apply (z : SplitComplex ℝ) : splitMod z = √|z.im ^ 2 - z.re ^ 2| := rfl

/-- `splitModSq` is invariant under split-complex conjugation `star`. -/
lemma splitModSq_star (z : SplitComplex ℝ) : splitModSq (star z) = splitModSq z := by
  simp [splitModSq_apply]

/-- `splitMod` is invariant under split-complex conjugation `star`. -/
lemma splitMod_star (z : SplitComplex ℝ) : splitMod (star z) = splitMod z := by
  simp [splitMod_apply]

/-- Anti-multiplicativity of `splitModSq`:
`splitModSq (z * w) = -(splitModSq z * splitModSq w)`. -/
theorem splitModSq_mul (z w : SplitComplex ℝ) :
    splitModSq (z * w) = -(splitModSq z * splitModSq w) := by
  rw [splitModSq_eq_neg_norm, splitModSq_eq_neg_norm, splitModSq_eq_neg_norm, map_mul]; ring

/-- Multiplicativity of the non-negative split modulus:
`splitMod (z * w) = splitMod z * splitMod w`. -/
theorem splitMod_mul (z w : SplitComplex ℝ) :
    splitMod (z * w) = splitMod z * splitMod w := by
  have h : |(z * w).im ^ 2 - (z * w).re ^ 2| =
      |z.im ^ 2 - z.re ^ 2| * |w.im ^ 2 - w.re ^ 2| := by
    rw [← splitModSq_apply, ← splitModSq_apply, ← splitModSq_apply, splitModSq_mul, abs_neg,
      abs_mul]
  rw [splitMod_apply, splitMod_apply, splitMod_apply, h, Real.sqrt_mul (abs_nonneg _)]

/-- Smoothness (`C^∞`) of `PaperLib.SplitComplex.splitModSq`. -/
theorem contDiff_splitModSq : ContDiff ℝ ⊤ splitModSq :=
  (contDiff_im.pow 2).sub (contDiff_re.pow 2)

/-! ### 3. Split-exponential map and hyperbolic-angle parametrization -/

/-- The split-exponential map
$\exp(\psi + \omega s) = e^\psi \cosh s + \omega \, e^\psi \sinh s$ on `SplitComplex ℝ`. -/
@[expose] noncomputable def exp (z : SplitComplex ℝ) : SplitComplex ℝ :=
  ⟨Real.exp z.re * Real.cosh z.im, Real.exp z.re * Real.sinh z.im⟩

/-- Coordinate definition of `PaperLib.SplitComplex.exp`. -/
lemma exp_def (z : SplitComplex ℝ) :
    exp z = ⟨Real.exp z.re * Real.cosh z.im, Real.exp z.re * Real.sinh z.im⟩ := rfl

@[simp, grind =]
lemma re_exp (z : SplitComplex ℝ) : (exp z).re = Real.exp z.re * Real.cosh z.im := rfl

@[simp, grind =]
lemma im_exp (z : SplitComplex ℝ) : (exp z).im = Real.exp z.re * Real.sinh z.im := rfl

/-- Hyperbolic-angle parametrization $\exp(\omega\theta) = \cosh\theta + \omega\sinh\theta$. -/
@[expose] noncomputable def expImag (θ : ℝ) : SplitComplex ℝ := ⟨Real.cosh θ, Real.sinh θ⟩

/-- Coordinate definition of `PaperLib.SplitComplex.expImag`. -/
lemma expImag_def (θ : ℝ) : expImag θ = ⟨Real.cosh θ, Real.sinh θ⟩ := rfl

@[simp, grind =]
lemma re_expImag (θ : ℝ) : (expImag θ).re = Real.cosh θ := rfl

@[simp, grind =]
lemma im_expImag (θ : ℝ) : (expImag θ).im = Real.sinh θ := rfl

/-- In null coordinates, `exp z` acts componentwise as `(exp (z.re - z.im), exp (z.re + z.im))`. -/
theorem toNullCoordsAlgEquiv_exp (z : SplitComplex ℝ) :
    toNullCoordsAlgEquiv (exp z) = (Real.exp (z.re - z.im), Real.exp (z.re + z.im)) := by
  ext
  · simp only [toNullCoordsAlgEquiv_apply, re_exp, im_exp]
    rw [← mul_sub, Real.cosh_sub_sinh, ← Real.exp_add, sub_eq_add_neg]
  · simp only [toNullCoordsAlgEquiv_apply, re_exp, im_exp]
    rw [← mul_add, Real.cosh_add_sinh, ← Real.exp_add]

/-- In null coordinates, `expImag θ` maps to `(exp (-θ), exp θ)`. -/
theorem toNullCoordsAlgEquiv_expImag (θ : ℝ) :
    toNullCoordsAlgEquiv (expImag θ) = (Real.exp (-θ), Real.exp θ) := by
  ext <;> simp [Real.cosh_sub_sinh, Real.cosh_add_sinh]

/-- Peirce decomposition of `exp z` along the orthogonal idempotents `e_-` and `e_+`. -/
theorem exp_eq_smul_eMinus_add_smul_ePlus (z : SplitComplex ℝ) :
    exp z = Real.exp (z.re - z.im) • eMinus + Real.exp (z.re + z.im) • ePlus := by
  apply toNullCoordsAlgEquiv.injective
  rw [toNullCoordsAlgEquiv_exp, toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus]

/-- Peirce decomposition of `expImag θ` along `e_-` and `e_+`:
`expImag θ = exp (-θ) • e_- + exp θ • e_+`. -/
theorem expImag_eq_smul_eMinus_add_smul_ePlus (θ : ℝ) :
    expImag θ = Real.exp (-θ) • eMinus + Real.exp θ • ePlus := by
  apply toNullCoordsAlgEquiv.injective
  rw [toNullCoordsAlgEquiv_expImag, toNullCoordsAlgEquiv_smul_eMinus_add_smul_ePlus]

/-- `expImag θ` coincides with `exp (θ • ω)`. -/
theorem expImag_eq_exp_smul_omega (θ : ℝ) :
    expImag θ = exp (θ • QuadraticAlgebra.omega) := by ext <;> simp

/-- `exp 0 = 1` in `SplitComplex ℝ`. -/
@[simp, grind =]
lemma exp_zero : exp 0 = 1 := by ext <;> simp

/-- Addition law for the split-exponential map: `exp (z + w) = exp z * exp w`. -/
theorem exp_add (z w : SplitComplex ℝ) : exp (z + w) = exp z * exp w := by
  apply toNullCoordsAlgEquiv.injective
  rw [map_mul, toNullCoordsAlgEquiv_exp, toNullCoordsAlgEquiv_exp, toNullCoordsAlgEquiv_exp]
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Prod.fst_mul]
    rw [← Real.exp_add]; congr 1; ring
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Prod.snd_mul]
    rw [← Real.exp_add]; congr 1; ring

/-- `expImag 0 = 1` in `SplitComplex ℝ`. -/
@[simp, grind =]
lemma expImag_zero : expImag 0 = 1 := by ext <;> simp

/-- Hyperbolic addition law: `expImag (θ + φ) = expImag θ * expImag φ`. -/
theorem expImag_add (θ φ : ℝ) : expImag (θ + φ) = expImag θ * expImag φ := by
  rw [expImag_eq_exp_smul_omega, expImag_eq_exp_smul_omega, expImag_eq_exp_smul_omega,
    add_smul, exp_add]

/-- Negating the hyperbolic angle conjugates `expImag`: `expImag (-θ) = star (expImag θ)`. -/
lemma expImag_neg (θ : ℝ) : expImag (-θ) = star (expImag θ) := by ext <;> simp

/-- Natural-number power formula for `expImag`: `expImag θ ^ n = expImag (n * θ)`. -/
lemma expImag_pow (θ : ℝ) (n : ℕ) : expImag θ ^ n = expImag (n * θ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← expImag_add]; congr 1; push_cast; ring

/-- Unit in `(SplitComplex ℝ)ˣ` corresponding to `expImag θ`, with explicit inverse `expImag (-θ)`.
-/
@[expose] noncomputable def expImagUnit (θ : ℝ) : (SplitComplex ℝ)ˣ where
  val := expImag θ
  inv := expImag (-θ)
  val_inv := by rw [← expImag_add, add_neg_cancel, expImag_zero]
  inv_val := by rw [← expImag_add, neg_add_cancel, expImag_zero]

/-- Underlying split-complex value of `PaperLib.SplitComplex.expImagUnit`. -/
lemma expImagUnit_def (θ : ℝ) : (expImagUnit θ : SplitComplex ℝ) = expImag θ := rfl

@[simp, grind =]
lemma val_expImagUnit (θ : ℝ) : (expImagUnit θ : SplitComplex ℝ) = expImag θ := rfl

@[simp, grind =]
lemma val_inv_expImagUnit (θ : ℝ) :
    (((expImagUnit θ)⁻¹ : (SplitComplex ℝ)ˣ) : SplitComplex ℝ) = expImag (-θ) := rfl

/-- Integer-power formula for `expImagUnit`:
`((expImagUnit θ ^ n : (SplitComplex ℝ)ˣ) : SplitComplex ℝ) = expImag (n * θ)` for all `n : ℤ`. -/
theorem coe_expImagUnit_zpow (θ : ℝ) (n : ℤ) :
    ((expImagUnit θ ^ n : (SplitComplex ℝ)ˣ) : SplitComplex ℝ) = expImag (n * θ) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_expImagUnit,
      expImag_pow, Int.cast_natCast]
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_expImagUnit, expImag_pow]
    congr 1; push_cast; ring

/-- Euclidean norm of `expImag θ`: `‖expImag θ‖ = √(Real.cosh (2 * θ))`. -/
lemma norm_expImag (θ : ℝ) : ‖expImag θ‖ = √(Real.cosh (2 * θ)) := by
  rw [norm_def, re_expImag, im_expImag, ← Real.cosh_two_mul]

/-- Every point `expImag θ` has `splitModSq` equal to `-1`. -/
lemma splitModSq_expImag (θ : ℝ) : splitModSq (expImag θ) = -1 := by
  rw [splitModSq_apply, re_expImag, im_expImag]; linarith [Real.cosh_sq_sub_sinh_sq θ]

/-- Smoothness (`C^∞`) of the split-exponential map `PaperLib.SplitComplex.exp`. -/
theorem contDiff_exp : ContDiff ℝ ⊤ exp := by
  have heq : exp = fun z : SplitComplex ℝ ↦
      (Real.exp z.re * Real.cosh z.im) • (1 : SplitComplex ℝ) +
        (Real.exp z.re * Real.sinh z.im) • QuadraticAlgebra.omega := by
    funext z; ext <;> simp
  rw [heq]
  exact (((contDiff_re.exp.mul contDiff_im.cosh).smul contDiff_const).add
    ((contDiff_re.exp.mul contDiff_im.sinh).smul contDiff_const))

/-- Smoothness (`C^∞`) of the hyperbolic-angle map `PaperLib.SplitComplex.expImag`. -/
theorem contDiff_expImag : ContDiff ℝ ⊤ expImag := by
  have heq : expImag = fun θ : ℝ ↦ exp (θ • QuadraticAlgebra.omega) :=
    funext expImag_eq_exp_smul_omega
  rw [heq]
  exact contDiff_exp.comp (contDiff_id.smul contDiff_const)

/-- Derivative of `expImag`: `d/dθ (expImag θ) = ω * expImag θ`. -/
theorem hasDerivAt_expImag (θ : ℝ) :
    HasDerivAt expImag (QuadraticAlgebra.omega * expImag θ) θ := by
  have heq : expImag = fun x : ℝ ↦
      Real.cosh x • (1 : SplitComplex ℝ) + Real.sinh x • QuadraticAlgebra.omega := by
    funext x; ext <;> simp
  have hval : Real.sinh θ • (1 : SplitComplex ℝ) + Real.cosh θ • QuadraticAlgebra.omega =
      QuadraticAlgebra.omega * expImag θ := by ext <;> simp
  rw [← hval, heq]
  exact ((Real.hasDerivAt_cosh θ).smul_const (1 : SplitComplex ℝ)).add
    ((Real.hasDerivAt_sinh θ).smul_const QuadraticAlgebra.omega)

/-! ### 4. Right unit hyperbola, right wedge, and hyperbolic polar decomposition -/

/-- Right branch of the unit split-complex hyperbola
$\mathbb{H}^1 = \{z \mid 0 < z.\mathrm{re} \land z.\mathrm{re}^2 - z.\mathrm{im}^2 = 1\}$. -/
@[expose] def rightUnitHyperbola : Set (SplitComplex ℝ) :=
  {z | 0 < z.re ∧ z.re ^ 2 - z.im ^ 2 = 1}

/-- Definitional presentation of `PaperLib.SplitComplex.rightUnitHyperbola`. -/
lemma rightUnitHyperbola_def :
    rightUnitHyperbola = {z : SplitComplex ℝ | 0 < z.re ∧ z.re ^ 2 - z.im ^ 2 = 1} := rfl

@[grind =]
lemma mem_rightUnitHyperbola_iff (z : SplitComplex ℝ) :
    z ∈ rightUnitHyperbola ↔ 0 < z.re ∧ z.re ^ 2 - z.im ^ 2 = 1 := Iff.rfl

/-- Open right spacelike wedge
$W_+ = \{z \mid 0 < z.\mathrm{re} \land 0 < z.\mathrm{re}^2 - z.\mathrm{im}^2\}$. -/
@[expose] def rightWedge : Set (SplitComplex ℝ) :=
  {z | 0 < z.re ∧ 0 < z.re ^ 2 - z.im ^ 2}

/-- Definitional presentation of `PaperLib.SplitComplex.rightWedge`. -/
lemma rightWedge_def :
    rightWedge = {z : SplitComplex ℝ | 0 < z.re ∧ 0 < z.re ^ 2 - z.im ^ 2} := rfl

@[grind =]
lemma mem_rightWedge_iff (z : SplitComplex ℝ) :
    z ∈ rightWedge ↔ 0 < z.re ∧ 0 < z.re ^ 2 - z.im ^ 2 := Iff.rfl

/-- Hyperbolic polar radius $\rho(z) = \sqrt{z.\mathrm{re}^2 - z.\mathrm{im}^2}$. -/
@[expose] noncomputable def polarRadius (z : SplitComplex ℝ) : ℝ := √(z.re ^ 2 - z.im ^ 2)

/-- Definitional formula for `PaperLib.SplitComplex.polarRadius`. -/
lemma polarRadius_def (z : SplitComplex ℝ) : polarRadius z = √(z.re ^ 2 - z.im ^ 2) := rfl

/-- Hyperbolic polar angle
$\theta(z) = \frac{1}{2}(\log(z.\mathrm{re} + z.\mathrm{im}) -
\log(z.\mathrm{re} - z.\mathrm{im}))$. -/
@[expose] noncomputable def polarAngle (z : SplitComplex ℝ) : ℝ :=
  (Real.log (z.re + z.im) - Real.log (z.re - z.im)) / 2

/-- Definitional formula for `PaperLib.SplitComplex.polarAngle`. -/
lemma polarAngle_def (z : SplitComplex ℝ) :
    polarAngle z = (Real.log (z.re + z.im) - Real.log (z.re - z.im)) / 2 := rfl

/-- Characterization of `rightWedge` via positivity of both null coordinates:
`z ∈ rightWedge ↔ 0 < z.re - z.im ∧ 0 < z.re + z.im`. -/
theorem mem_rightWedge_iff_null_pos (z : SplitComplex ℝ) :
    z ∈ rightWedge ↔ 0 < z.re - z.im ∧ 0 < z.re + z.im := by
  rw [mem_rightWedge_iff]
  constructor
  · rintro ⟨hre, hsq⟩
    rcases mul_pos_iff.mp (show 0 < (z.re - z.im) * (z.re + z.im) by linarith) with h | h
    · exact h
    · linarith [h.1, h.2]
  · exact fun ⟨hu, hv⟩ ↦ ⟨by linarith [hu, hv], by nlinarith [hu, hv]⟩

/-- The right wedge `PaperLib.SplitComplex.rightWedge` is open in `SplitComplex ℝ`. -/
theorem isOpen_rightWedge : IsOpen rightWedge :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const ((continuous_re.pow 2).sub (continuous_im.pow 2)))

/-- The right unit hyperbola is contained in the right wedge. -/
lemma rightUnitHyperbola_subset_rightWedge : rightUnitHyperbola ⊆ rightWedge :=
  fun _ ⟨hre, hsq⟩ ↦ ⟨hre, by linarith⟩

/-- Every point `expImag θ` lies on `rightUnitHyperbola`. -/
lemma expImag_mem_rightUnitHyperbola (θ : ℝ) : expImag θ ∈ rightUnitHyperbola :=
  ⟨Real.cosh_pos θ, Real.cosh_sq_sub_sinh_sq θ⟩

/-- `polarAngle` is a left inverse to `expImag`: `polarAngle (expImag θ) = θ`. -/
@[simp, grind =]
theorem polarAngle_expImag (θ : ℝ) : polarAngle (expImag θ) = θ := by
  rw [polarAngle_def, re_expImag, im_expImag, Real.cosh_add_sinh, Real.cosh_sub_sinh,
    Real.log_exp, Real.log_exp]; ring

/-- Every point `expImag θ` has polar radius `1`. -/
@[simp, grind =]
theorem polarRadius_expImag (θ : ℝ) : polarRadius (expImag θ) = 1 := by
  rw [polarRadius_def, re_expImag, im_expImag, Real.cosh_sq_sub_sinh_sq, Real.sqrt_one]

/-- The hyperbolic-angle parametrization `expImag` is injective on `ℝ`. -/
theorem expImag_injective : Function.Injective expImag :=
  Function.LeftInverse.injective polarAngle_expImag

/-- Hyperbolic polar reconstruction on `rightWedge`: every `z ∈ rightWedge` satisfies
`polarRadius z • expImag (polarAngle z) = z`. -/
theorem polarRadius_smul_expImag_polarAngle {z : SplitComplex ℝ} (hz : z ∈ rightWedge) :
    polarRadius z • expImag (polarAngle z) = z := by
  obtain ⟨hu, hv⟩ := (mem_rightWedge_iff_null_pos z).mp hz
  have hsu : 0 < √(z.re - z.im) := Real.sqrt_pos.mpr hu
  have hsv : 0 < √(z.re + z.im) := Real.sqrt_pos.mpr hv
  have hrad : polarRadius z = √(z.re - z.im) * √(z.re + z.im) := by
    rw [polarRadius_def, show z.re ^ 2 - z.im ^ 2 = (z.re - z.im) * (z.re + z.im) by ring,
      Real.sqrt_mul hu.le]
  have hang : polarAngle z = Real.log (√(z.re + z.im) / √(z.re - z.im)) := by
    rw [Real.log_div hsv.ne' hsu.ne', Real.log_sqrt hv.le, Real.log_sqrt hu.le, polarAngle_def]
    ring
  have hexp_pos : Real.exp (polarAngle z) = √(z.re + z.im) / √(z.re - z.im) := by
    rw [hang, Real.exp_log (div_pos hsv hsu)]
  have hexp_neg : Real.exp (-polarAngle z) = √(z.re - z.im) / √(z.re + z.im) := by
    rw [Real.exp_neg, hexp_pos, inv_div]
  apply toNullCoordsAlgEquiv.injective
  rw [map_smul, toNullCoordsAlgEquiv_expImag, toNullCoordsAlgEquiv_apply]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, hrad, hexp_neg]
    rw [mul_assoc, mul_div_cancel₀ _ hsv.ne', Real.mul_self_sqrt hu.le]
  · simp only [Prod.smul_snd, smul_eq_mul, hrad, hexp_pos]
    rw [mul_comm (√(z.re - z.im)), mul_assoc, mul_div_cancel₀ _ hsu.ne',
      Real.mul_self_sqrt hv.le]

/-- The range of `expImag` is precisely `rightUnitHyperbola`. -/
theorem range_expImag : Set.range expImag = rightUnitHyperbola := by
  ext z; constructor
  · rintro ⟨θ, rfl⟩; exact expImag_mem_rightUnitHyperbola θ
  · intro hz
    have hrad : polarRadius z = 1 := by rw [polarRadius_def, hz.2, Real.sqrt_one]
    exact ⟨polarAngle z, by
      simpa [hrad] using
        polarRadius_smul_expImag_polarAngle (rightUnitHyperbola_subset_rightWedge hz)⟩

/-- Uniqueness of hyperbolic polar coordinates on `rightWedge`: if `0 < ρ` and
`ρ • expImag θ = z`, then `ρ = polarRadius z` and `θ = polarAngle z`. -/
theorem eq_polarRadius_and_polarAngle_of_smul_expImag {z : SplitComplex ℝ} {ρ θ : ℝ}
    (hρ : 0 < ρ) (hz : ρ • expImag θ = z) :
    ρ = polarRadius z ∧ θ = polarAngle z := by
  subst hz; refine ⟨?_, ?_⟩
  · rw [polarRadius_def]
    simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, re_expImag, im_expImag,
      smul_eq_mul]
    have hsq : (ρ * Real.cosh θ) ^ 2 - (ρ * Real.sinh θ) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cosh_sq_sub_sinh_sq θ
    rw [hsq, Real.sqrt_sq hρ.le]
  · rw [polarAngle_def]
    simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, re_expImag, im_expImag,
      smul_eq_mul]
    rw [← mul_add, ← mul_sub, Real.cosh_add_sinh, Real.cosh_sub_sinh,
      Real.log_mul hρ.ne' (Real.exp_pos θ).ne', Real.log_mul hρ.ne' (Real.exp_pos (-θ)).ne',
      Real.log_exp, Real.log_exp]; ring

/-- `polarRadius` is smooth (`C^∞`) on `rightWedge`. -/
theorem contDiffOn_polarRadius : ContDiffOn ℝ ⊤ polarRadius rightWedge :=
  (((contDiff_re.pow 2).sub (contDiff_im.pow 2)).contDiffOn).sqrt fun _ hz ↦ ne_of_gt hz.2

/-- `polarAngle` is smooth (`C^∞`) on `rightWedge`. -/
theorem contDiffOn_polarAngle : ContDiffOn ℝ ⊤ polarAngle rightWedge :=
  ((((contDiff_re.add contDiff_im).contDiffOn).log fun z hz ↦
      ne_of_gt ((mem_rightWedge_iff_null_pos z).mp hz).2).sub
    (((contDiff_re.sub contDiff_im).contDiffOn).log fun z hz ↦
      ne_of_gt ((mem_rightWedge_iff_null_pos z).mp hz).1)).div_const 2

/-! ### 5. Hyperbolic annuli and sharp simple-connectivity characterization -/

/-- Open hyperbolic annulus in the right half-plane of `SplitComplex ℝ`:
`hyperbolicAnnulus a b = {z | 0 < z.re ∧ a < z.re ^ 2 - z.im ^ 2 ∧ z.re ^ 2 - z.im ^ 2 < b}`. -/
@[expose] def hyperbolicAnnulus (a b : ℝ) : Set (SplitComplex ℝ) :=
  {z | 0 < z.re ∧ a < z.re ^ 2 - z.im ^ 2 ∧ z.re ^ 2 - z.im ^ 2 < b}

/-- Definitional presentation of `PaperLib.SplitComplex.hyperbolicAnnulus`. -/
lemma hyperbolicAnnulus_def (a b : ℝ) :
    hyperbolicAnnulus a b =
      {z : SplitComplex ℝ | 0 < z.re ∧ a < z.re ^ 2 - z.im ^ 2 ∧ z.re ^ 2 - z.im ^ 2 < b} := rfl

@[grind =]
lemma mem_hyperbolicAnnulus_iff (a b : ℝ) (z : SplitComplex ℝ) :
    z ∈ hyperbolicAnnulus a b ↔
      0 < z.re ∧ a < z.re ^ 2 - z.im ^ 2 ∧ z.re ^ 2 - z.im ^ 2 < b := Iff.rfl

/-- Every `hyperbolicAnnulus a b` is open in `SplitComplex ℝ`. -/
theorem isOpen_hyperbolicAnnulus (a b : ℝ) : IsOpen (hyperbolicAnnulus a b) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const ((continuous_re.pow 2).sub (continuous_im.pow 2))).inter
      (isOpen_lt ((continuous_re.pow 2).sub (continuous_im.pow 2)) continuous_const))

/-- When `0 ≤ a`, `hyperbolicAnnulus a b` lies inside `rightWedge`. -/
lemma hyperbolicAnnulus_subset_rightWedge {a b : ℝ} (ha : 0 ≤ a) :
    hyperbolicAnnulus a b ⊆ rightWedge :=
  fun _ ⟨hre, ha', _⟩ ↦ ⟨hre, lt_of_le_of_lt ha ha'⟩

/-- Whenever `r < 1` and `1 < R`, the right unit hyperbola lies inside `hyperbolicAnnulus r R`. -/
lemma rightUnitHyperbola_subset_hyperbolicAnnulus {r R : ℝ} (hr : r < 1) (hR : 1 < R) :
    rightUnitHyperbola ⊆ hyperbolicAnnulus r R :=
  fun _ ⟨hre, hsq⟩ ↦ ⟨hre, by linarith, by linarith⟩

/-- Polar membership criterion for `hyperbolicAnnulus`: for `0 < ρ`,
`ρ • expImag θ ∈ hyperbolicAnnulus a b ↔ a < ρ ^ 2 ∧ ρ ^ 2 < b`. -/
theorem smul_expImag_mem_hyperbolicAnnulus_iff {ρ : ℝ} (hρ : 0 < ρ) (θ a b : ℝ) :
    ρ • expImag θ ∈ hyperbolicAnnulus a b ↔ a < ρ ^ 2 ∧ ρ ^ 2 < b := by
  rw [mem_hyperbolicAnnulus_iff]
  simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, re_expImag, im_expImag,
    smul_eq_mul]
  have hre : 0 < ρ * Real.cosh θ := mul_pos hρ (Real.cosh_pos θ)
  have hsq : (ρ * Real.cosh θ) ^ 2 - (ρ * Real.sinh θ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cosh_sq_sub_sinh_sq θ
  rw [hsq]
  exact ⟨fun ⟨_, ha', hb'⟩ ↦ ⟨ha', hb'⟩, fun ⟨ha', hb'⟩ ↦ ⟨hre, ha', hb'⟩⟩

private lemma not_isConnected_hyperbolicAnnulus_of_nonpos {a b : ℝ} (hb : b ≤ 0) :
    ¬ IsConnected (hyperbolicAnnulus a b) := by
  intro hconn
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  have hab : a < b := lt_trans hz₀.2.1 hz₀.2.2
  set t : ℝ := (max a (b - 1) + b) / 2 with ht
  have hat : a < t := by
    linarith [ht, le_max_left a (b - 1), max_lt hab (sub_lt_self b zero_lt_one)]
  have htb : t < b := by linarith [ht, max_lt hab (sub_lt_self b zero_lt_one)]
  have ht_pos : 0 < 1 - t := by linarith
  set y : ℝ := √(1 - t)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr ht_pos
  have hy_sq : y ^ 2 = 1 - t := Real.sq_sqrt ht_pos.le
  have hz_pos : (⟨1, y⟩ : SplitComplex ℝ) ∈ hyperbolicAnnulus a b := by
    refine ⟨by norm_num, ?_, ?_⟩ <;> simp only [hy_sq] <;> linarith
  have hz_neg : (⟨1, -y⟩ : SplitComplex ℝ) ∈ hyperbolicAnnulus a b := by
    refine ⟨by norm_num, ?_, ?_⟩ <;> simp only [even_two.neg_pow, hy_sq] <;> linarith
  have hcov : hyperbolicAnnulus a b ⊆
      {z : SplitComplex ℝ | z.im < 0} ∪ {z : SplitComplex ℝ | 0 < z.im} := by
    intro z hz
    change z.im < 0 ∨ 0 < z.im
    refine lt_or_gt_of_ne fun him ↦ ?_
    have hlt : z.re ^ 2 - z.im ^ 2 < 0 := lt_of_lt_of_le hz.2.2 hb
    rw [him] at hlt
    nlinarith [sq_pos_of_pos hz.1]
  obtain ⟨w, _, hw_lt, hw_gt⟩ := hconn.isPreconnected
    {z : SplitComplex ℝ | z.im < 0} {z : SplitComplex ℝ | 0 < z.im}
    (isOpen_lt continuous_im continuous_const) (isOpen_lt continuous_const continuous_im)
    hcov ⟨⟨1, -y⟩, hz_neg, by simp [hy_pos]⟩ ⟨⟨1, y⟩, hz_pos, by simp [hy_pos]⟩
  change w.im < 0 at hw_lt
  change 0 < w.im at hw_gt
  linarith

private lemma isSimplyConnected_hyperbolicAnnulus_of_lt_of_pos {a b : ℝ}
    (hab : a < b) (hb : 0 < b) :
    IsSimplyConnected (hyperbolicAnnulus a b) := by
  let L : ℝ → ℝ := fun y ↦ √(max 0 (a + y ^ 2))
  let U : ℝ → ℝ := fun y ↦ √(b + y ^ 2)
  have hL_nonneg : ∀ y, 0 ≤ L y := fun _ ↦ Real.sqrt_nonneg _
  have hLU : ∀ y, L y < U y := fun y ↦
    Real.sqrt_lt_sqrt (le_max_left 0 _) (max_lt (by positivity) (by linarith))
  have hsub_pos : ∀ y, 0 < U y - L y := fun y ↦ sub_pos.mpr (hLU y)
  have hL_cont : Continuous L :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.add (continuous_id.pow 2)))
  have hU_cont : Continuous U :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  let fwd : SplitComplex ℝ → SplitComplex ℝ :=
    fun w ↦ ⟨L w.im + w.re * (U w.im - L w.im), w.im⟩
  let inv : SplitComplex ℝ → SplitComplex ℝ :=
    fun z ↦ ⟨(z.re - L z.im) / (U z.im - L z.im), z.im⟩
  have hfwd_cont : Continuous fwd := by
    have heq : fwd = fun w : SplitComplex ℝ ↦
        (L w.im + w.re * (U w.im - L w.im)) • (1 : SplitComplex ℝ) +
          w.im • QuadraticAlgebra.omega := by funext w; ext <;> simp [fwd]
    rw [heq]
    exact (((hL_cont.comp continuous_im).add
      (continuous_re.mul ((hU_cont.comp continuous_im).sub (hL_cont.comp continuous_im)))).smul
        continuous_const).add (continuous_im.smul continuous_const)
  have hinv_cont : Continuous inv := by
    have heq : inv = fun z : SplitComplex ℝ ↦
        ((z.re - L z.im) / (U z.im - L z.im)) • (1 : SplitComplex ℝ) +
          z.im • QuadraticAlgebra.omega := by funext z; ext <;> simp [inv]
    rw [heq]
    exact (((continuous_re.sub (hL_cont.comp continuous_im)).div
      ((hU_cont.comp continuous_im).sub (hL_cont.comp continuous_im))
      (fun z ↦ (hsub_pos z.im).ne')).smul continuous_const).add
        (continuous_im.smul continuous_const)
  let e : SplitComplex ℝ ≃ₜ SplitComplex ℝ :=
    { toFun := fwd
      invFun := inv
      left_inv := fun w ↦ by
        ext
        · dsimp [fwd, inv]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (hsub_pos w.im).ne']
        · rfl
      right_inv := fun z ↦ by
        ext
        · dsimp [fwd, inv]; rw [div_mul_cancel₀ _ (hsub_pos z.im).ne', add_sub_cancel]
        · rfl
      continuous_toFun := hfwd_cont
      continuous_invFun := hinv_cont }
  let S : Set (SplitComplex ℝ) := {w | 0 < w.re ∧ w.re < 1}
  have hS_conv : Convex ℝ S := by
    rintro w₁ ⟨hw₁0, hw₁1⟩ w₂ ⟨hw₂0, hw₂1⟩ u v hu hv huv
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1
      exact ⟨by simp [hw₂0], by simp [hw₂1]⟩
    · refine ⟨?_, ?_⟩ <;>
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
      · linarith [mul_pos hu' hw₁0, mul_nonneg hv hw₂0.le]
      · linarith [mul_lt_mul_of_pos_left hw₁1 hu', mul_le_mul_of_nonneg_left hw₂1.le hv]
  have hS_ne : S.Nonempty := ⟨⟨1 / 2, 0⟩, by change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num⟩
  have hS_sc : IsSimplyConnected S := hS_conv.isSimplyConnected hS_ne
  have himg : e '' S = hyperbolicAnnulus a b := by
    ext z; constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      have hre_gt : L w.im < (e w).re := by
        change L w.im < L w.im + w.re * (U w.im - L w.im)
        linarith [mul_pos hw0 (hsub_pos w.im)]
      have hre_pos : 0 < (e w).re := lt_of_le_of_lt (hL_nonneg w.im) hre_gt
      have hre_lt : (e w).re < U w.im := by
        change L w.im + w.re * (U w.im - L w.im) < U w.im
        nlinarith [hsub_pos w.im]
      have hsq_gt : max 0 (a + w.im ^ 2) < (e w).re ^ 2 := by
        have h1 := pow_lt_pow_left₀ hre_gt (hL_nonneg w.im) two_ne_zero
        rwa [Real.sq_sqrt (le_max_left 0 _)] at h1
      have hsq_lt : (e w).re ^ 2 < b + w.im ^ 2 := by
        have h1 := pow_lt_pow_left₀ hre_lt hre_pos.le two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at h1
      have him_eq : (e w).im = w.im := rfl
      exact ⟨hre_pos, by rw [him_eq]; linarith [le_max_right 0 (a + w.im ^ 2)],
        by rw [him_eq]; linarith⟩
    · intro ⟨hre_pos, ha', hb'⟩
      have hLz : L z.im < z.re := by
        rw [← Real.sqrt_sq hre_pos.le]
        exact Real.sqrt_lt_sqrt (le_max_left 0 _) (max_lt (sq_pos_of_pos hre_pos) (by linarith))
      have hzU : z.re < U z.im := by
        rw [← Real.sqrt_sq hre_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      refine ⟨e.symm z, ⟨?_, ?_⟩, e.apply_symm_apply z⟩
      · change 0 < (z.re - L z.im) / (U z.im - L z.im)
        exact div_pos (sub_pos.mpr hLz) (hsub_pos z.im)
      · change (z.re - L z.im) / (U z.im - L z.im) < 1
        exact (div_lt_one (hsub_pos z.im)).mpr (by linarith)
  rw [← himg]
  exact e.isSimplyConnected_image.mpr hS_sc

/-- Sharp characterization of simple connectivity for hyperbolic annuli:
`hyperbolicAnnulus a b` is simply connected if and only if `a < b` and `0 < b`. -/
theorem isSimplyConnected_hyperbolicAnnulus_iff (a b : ℝ) :
    IsSimplyConnected (hyperbolicAnnulus a b) ↔ a < b ∧ 0 < b := by
  constructor
  · intro hsc
    obtain ⟨z, hz⟩ := hsc.nonempty
    refine ⟨lt_trans hz.2.1 hz.2.2, ?_⟩
    by_contra hb
    push Not at hb
    exact not_isConnected_hyperbolicAnnulus_of_nonpos hb hsc.isPathConnected.isConnected
  · rintro ⟨hab, hb⟩
    exact isSimplyConnected_hyperbolicAnnulus_of_lt_of_pos hab hb

private theorem isSimplyConnected_hyperbolicAnnulus_pos_witness :
    IsSimplyConnected (hyperbolicAnnulus 1 2) :=
  (isSimplyConnected_hyperbolicAnnulus_iff 1 2).mpr ⟨by norm_num, by norm_num⟩

private theorem not_isConnected_hyperbolicAnnulus_neg_witness :
    ¬ IsConnected (hyperbolicAnnulus (-2) (-1)) :=
  not_isConnected_hyperbolicAnnulus_of_nonpos (by norm_num)

end PaperLib.SplitComplex
