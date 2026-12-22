module

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multivariate Fourier Series, Plancherel Identity, and Rectangular Partial Sums on the Torus

This module develops multivariate Fourier analysis on the arbitrary-period `ι`-torus
`ι → AddCircle T` (`{ι : Type*} [Fintype ι]`, `{T : ℝ} [Fact (0 < T)]`) equipped with the
normalized Haar probability measure `AddCircle.haarTorus T ι`:

* Product Fourier characters `AddCircle.mFourier`, Fourier coefficients
  `AddCircle.mFourierCoeff`, translation covariance, and character orthogonality.
* Plancherel and Parseval identities (`AddCircle.hasSum_sq_mFourierCoeff`,
  `AddCircle.hasSum_prod_mFourierCoeff`, `AddCircle.summable_sq_mFourierCoeff`) transferred from
  `UnitAddTorus` via period rescaling.
* Rectangular index boxes `AddCircle.rectBox` and rectangular Fourier partial sums
  `AddCircle.rectPartialSum`, including linearity, projection idempotence, exact reproduction of
  trigonometric polynomials, and the product Dirichlet kernel integral representation
  `AddCircle.rectPartialSum_eq_integral_prod_dirichlet`.
* Pringsheim convergence equivalence `AddCircle.tendsto_atTop_pi_nat_iff_min_ge`, $L^2$ Pringsheim
  convergence of rectangular partial sums, and unit-period bridges to `UnitAddTorus`.

## Main declarations

* `AddCircle.haarTorus`, `AddCircle.haarTorus_def`,
  `AddCircle.instIsProbabilityMeasureHaarTorus`, `AddCircle.instIsAddRightInvariantHaarTorus`:
  normalized product Haar probability measure on `ι → AddCircle T`.
* `AddCircle.mFourier`, `AddCircle.mFourier_def`, `AddCircle.mFourier_apply`,
  `AddCircle.mFourier_zero`, `AddCircle.mFourier_neg`, `AddCircle.mFourier_add`,
  `AddCircle.norm_mFourier_apply`: multivariate exponential characters on `ι → AddCircle T`.
* `AddCircle.mFourierCoeff`, `AddCircle.mFourierCoeff_def`, `AddCircle.mFourierCoeff_add`,
  `AddCircle.mFourierCoeff_smul`, `AddCircle.mFourierCoeff_congr_ae`,
  `AddCircle.mFourierCoeff_comp_add_right`, `AddCircle.mFourierCoeff_mFourier`:
  multivariate Fourier coefficients and orthogonality.
* `AddCircle.hasSum_sq_mFourierCoeff`, `AddCircle.hasSum_prod_mFourierCoeff`,
  `AddCircle.summable_sq_mFourierCoeff`: Plancherel and Parseval identities on `ι → AddCircle T`.
* `AddCircle.rectBox`, `AddCircle.rectBox_def`, `AddCircle.mem_rectBox_iff`,
  `AddCircle.rectPartialSum`, `AddCircle.rectPartialSum_def`, `AddCircle.rectPartialSum_apply`,
  `AddCircle.continuous_rectPartialSum`, `AddCircle.rectPartialSum_add`,
  `AddCircle.rectPartialSum_smul`, `AddCircle.rectPartialSum_congr_ae`,
  `AddCircle.mFourierCoeff_rectPartialSum`, `AddCircle.rectPartialSum_rectPartialSum`,
  `AddCircle.rectPartialSum_eq_self_of_finset_sum`,
  `AddCircle.rectPartialSum_eq_integral_prod_dirichlet`: rectangular partial sums and Dirichlet
  kernel representation.
* `AddCircle.tendsto_atTop_pi_nat_iff_min_ge`,
  `AddCircle.sum_sq_mFourierCoeff_add_integral_sq_norm_sub`,
  `AddCircle.tendsto_integral_sq_norm_sub_rectPartialSum`: Pringsheim convergence filter
  characterization and $L^2$ Pringsheim convergence of rectangular Fourier partial sums.
* `AddCircle.haarTorus_one_eq_volume`, `AddCircle.mFourier_one_eq`,
  `AddCircle.mFourierCoeff_one_eq`: unit-period (`T = 1`) bridges to `UnitAddTorus`.

## References

* Ushangi Goginava, *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular
  Fourier Series*, arXiv:2606.21637 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace AddCircle

open Filter MeasureTheory
open scoped ComplexConjugate Finset Topology

/-! ### 1. Normalized Haar Measure and Multivariate Characters on `ι → AddCircle T` -/

section TorusMeasureAndCharacters

/-- Normalized Haar probability measure on the `ι`-dimensional torus `ι → AddCircle T`. -/
def haarTorus (T : ℝ) [Fact (0 < T)] (ι : Type*) [Fintype ι] : Measure (ι → AddCircle T) :=
  Measure.pi fun _ : ι ↦ haarAddCircle (T := T)

/-- Definitional formula for `AddCircle.haarTorus`. -/
theorem haarTorus_def (T : ℝ) [Fact (0 < T)] (ι : Type*) [Fintype ι] :
    haarTorus T ι = Measure.pi fun _ : ι ↦ haarAddCircle (T := T) := by
  rfl

/-- `AddCircle.haarTorus T ι` is a probability measure. -/
instance instIsProbabilityMeasureHaarTorus (T : ℝ) [Fact (0 < T)] (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (haarTorus T ι) :=
  Measure.pi.instIsProbabilityMeasure _

/-- `AddCircle.haarTorus T ι` is right-translation invariant. -/
instance instIsAddRightInvariantHaarTorus (T : ℝ) [Fact (0 < T)] (ι : Type*) [Fintype ι] :
    (haarTorus T ι).IsAddRightInvariant :=
  Measure.pi.isAddRightInvariant _

/-- Multivariate Fourier character `x ↦ ∏ i, fourier (n i) (x i)` on `ι → AddCircle T`. -/
def mFourier {T : ℝ} {ι : Type*} [Fintype ι] (n : ι → ℤ) : C(ι → AddCircle T, ℂ) where
  toFun x := ∏ i : ι, fourier (n i) (x i)
  continuous_toFun := by fun_prop

/-- Function-level definitional formula for `AddCircle.mFourier`. -/
theorem mFourier_def {T : ℝ} {ι : Type*} [Fintype ι] (n : ι → ℤ) :
    ⇑(mFourier (T := T) n) = fun x ↦ ∏ i : ι, fourier (n i) (x i) := by
  rfl

/-- Pointwise evaluation formula for `AddCircle.mFourier`. -/
@[simp, grind =] theorem mFourier_apply {T : ℝ} {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (x : ι → AddCircle T) : mFourier n x = ∏ i : ι, fourier (n i) (x i) := by
  rfl

/-- The `0`-frequency multivariate Fourier character is the constant map `1`. -/
@[simp] theorem mFourier_zero {T : ℝ} {ι : Type*} [Fintype ι] :
    mFourier (T := T) (0 : ι → ℤ) = 1 := by
  ext x
  simp

/-- Negating the frequency conjugates `AddCircle.mFourier`. -/
@[simp] theorem mFourier_neg {T : ℝ} {ι : Type*} [Fintype ι] (n : ι → ℤ) :
    mFourier (T := T) (-n) = star (mFourier (T := T) n) := by
  ext x
  simp

/-- `AddCircle.mFourier` turns frequency addition into pointwise multiplication. -/
theorem mFourier_add {T : ℝ} {ι : Type*} [Fintype ι] (m n : ι → ℤ) (x : ι → AddCircle T) :
    mFourier (m + n) x = mFourier m x * mFourier n x := by
  simp [Finset.prod_mul_distrib]

/-- Pointwise complex norm of `AddCircle.mFourier n x` equals `1`. -/
theorem norm_mFourier_apply {T : ℝ} {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (x : ι → AddCircle T) : ‖mFourier n x‖ = 1 := by
  simp [fourier_apply]

private lemma fourier_apply_add_eq {T : ℝ} (k : ℤ) (x y : AddCircle T) :
    fourier k (x + y) = fourier k x * fourier k y := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

private lemma mFourier_apply_add {T : ℝ} {ι : Type*} [Fintype ι] (k : ι → ℤ)
    (x y : ι → AddCircle T) : mFourier k (x + y) = mFourier k x * mFourier k y := by
  rw [mFourier_apply, mFourier_apply, mFourier_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_apply_add_eq (k i) (x i) (y i)

private lemma mFourier_neg_apply_neg {T : ℝ} {ι : Type*} [Fintype ι] (k : ι → ℤ)
    (v : ι → AddCircle T) : mFourier (-k) (-v) = mFourier k v := by
  simp [fourier_apply]

end TorusMeasureAndCharacters

/-! ### 2. Multivariate Fourier Coefficients and Orthogonality -/

section FourierCoefficients

variable {T : ℝ} [hT : Fact (0 < T)] {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multivariate `n`-th Fourier coefficient `∫ x, mFourier (-n) x • f x ∂(haarTorus T ι)`. -/
def mFourierCoeff (f : (ι → AddCircle T) → E) (n : ι → ℤ) : E :=
  ∫ x : ι → AddCircle T, mFourier (-n) x • f x ∂(haarTorus T ι)

/-- Definitional formula for `AddCircle.mFourierCoeff`. -/
theorem mFourierCoeff_def (f : (ι → AddCircle T) → E) (n : ι → ℤ) :
    mFourierCoeff f n = ∫ x : ι → AddCircle T, mFourier (-n) x • f x ∂(haarTorus T ι) := by
  rfl

private lemma integrable_mFourier_smul {f : (ι → AddCircle T) → E}
    (hf : Integrable f (haarTorus T ι)) (n : ι → ℤ) :
    Integrable (fun x ↦ mFourier n x • f x) (haarTorus T ι) := by
  refine hf.bdd_smul 1 (mFourier n).continuous.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ (norm_mFourier_apply n x).le

/-- Additivity of `AddCircle.mFourierCoeff` on Haar-integrable functions. -/
theorem mFourierCoeff_add {f g : (ι → AddCircle T) → E}
    (hf : Integrable f (haarTorus T ι)) (hg : Integrable g (haarTorus T ι)) (n : ι → ℤ) :
    mFourierCoeff (f + g) n = mFourierCoeff f n + mFourierCoeff g n := by
  simp only [mFourierCoeff_def, Pi.add_apply, smul_add]
  exact integral_add (integrable_mFourier_smul hf (-n)) (integrable_mFourier_smul hg (-n))

/-- Scalar-multiplication homogeneity of `AddCircle.mFourierCoeff`. -/
theorem mFourierCoeff_smul (c : ℂ) (f : (ι → AddCircle T) → E) (n : ι → ℤ) :
    mFourierCoeff (c • f) n = c • mFourierCoeff f n := by
  simp only [mFourierCoeff_def, Pi.smul_apply, smul_comm (mFourier (-n) _) c, integral_smul]

/-- Almost-everywhere congruence of `AddCircle.mFourierCoeff` wrt `haarTorus T ι`. -/
theorem mFourierCoeff_congr_ae {f g : (ι → AddCircle T) → E}
    (h : f =ᵐ[haarTorus T ι] g) (n : ι → ℤ) :
    mFourierCoeff f n = mFourierCoeff g n := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp [hx]

/-- Translation covariance of `AddCircle.mFourierCoeff` under right shifts `x ↦ f (x + v)`. -/
theorem mFourierCoeff_comp_add_right (f : (ι → AddCircle T) → E) (v : ι → AddCircle T)
    (k : ι → ℤ) : mFourierCoeff (fun x ↦ f (x + v)) k = mFourier k v • mFourierCoeff f k := by
  rw [mFourierCoeff_def, mFourierCoeff_def,
    ← integral_add_right_eq_self (μ := haarTorus T ι) _ (-v), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hchar : mFourier (-k) (x + -v) = mFourier k v * mFourier (-k) x := by
    rw [mFourier_apply_add, mFourier_neg_apply_neg, mul_comm]
  rw [add_assoc, neg_add_cancel, add_zero, hchar, mul_smul]

/-- Character orthogonality: `mFourierCoeff (mFourier k) n = Pi.single k 1 n`. -/
theorem mFourierCoeff_mFourier {k n : ι → ℤ} [Decidable (n = k)] :
    mFourierCoeff (mFourier (T := T) k) n = if n = k then (1 : ℂ) else 0 := by
  classical
  rw [mFourierCoeff_def, haarTorus_def]
  have hfn : (fun x : ι → AddCircle T ↦ mFourier (-n) x • mFourier k x) =
      fun x ↦ ∏ i : ι, (fun z : AddCircle T ↦ fourier (-(n i)) z * fourier (k i) z) (x i) := by
    ext x
    simp [smul_eq_mul, Finset.prod_mul_distrib]
  rw [hfn, MeasureTheory.integral_fintype_prod_eq_prod
    (fun i : ι ↦ fun z : AddCircle T ↦ fourier (-(n i)) z * fourier (k i) z)]
  have hcoord (i : ι) :
      ∫ x : AddCircle T, fourier (-(n i)) x * fourier (k i) x ∂haarAddCircle =
        @Pi.single ℤ (fun _ ↦ ℂ) _ _ (k i) (1 : ℂ) (n i) := by
    simpa [fourierCoeff] using congrFun (fourierCoeff_fourier (T := T) (k i)) (n i)
  simp_rw [hcoord]
  by_cases h : n = k
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hi])

end FourierCoefficients

/-! ### 3. Plancherel and Parseval Identities via Period Rescaling -/

section PlancherelAndParseval

variable {T : ℝ} [hT : Fact (0 < T)] {ι : Type*} [Fintype ι]

private def rescaleCircleHomeomorph :
    AddCircle T ≃ₜ AddCircle (1 : ℝ) :=
  homeomorphAddCircle T 1 hT.out.ne' one_ne_zero

private lemma measurePreserving_rescaleCircleHomeomorph :
    MeasurePreserving (rescaleCircleHomeomorph (T := T))
      (haarAddCircle (T := T)) (haarAddCircle (T := 1)) := by
  let e : AddCircle T →+ AddCircle (1 : ℝ) :=
    (equivAddCircle T 1 hT.out.ne' one_ne_zero).toAddMonoidHom
  exact AddMonoidHom.measurePreserving
    (continuous_equivAddCircle T 1 hT.out.ne' one_ne_zero)
    (equivAddCircle T 1 hT.out.ne' one_ne_zero).surjective
    (by simp)

private def rescaleTorusHomeomorph (ι : Type*) :
    (ι → AddCircle T) ≃ₜ UnitAddTorus ι :=
  Homeomorph.piCongrRight fun _ ↦ rescaleCircleHomeomorph (T := T)

private lemma measurePreserving_rescaleTorusHomeomorph :
    MeasurePreserving (rescaleTorusHomeomorph (T := T) ι) (haarTorus T ι)
      (Measure.pi fun _ : ι ↦ haarAddCircle (T := 1)) :=
  MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_rescaleCircleHomeomorph

private lemma fourier_rescaleCircleHomeomorph (m : ℤ) (y : AddCircle T) :
    fourier (T := 1) m (rescaleCircleHomeomorph (T := T) y) = fourier (T := T) m y := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  change fourier (T := 1) m (homeomorphAddCircle T 1 hT.out.ne' one_ne_zero (t : AddCircle T)) =
    fourier (T := T) m (t : AddCircle T)
  rw [homeomorphAddCircle_apply_mk, fourier_coe_apply, fourier_coe_apply]
  congr 1
  have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  push_cast
  field_simp

private lemma unitAddTorus_mFourier_rescale (k : ι → ℤ) (x : ι → AddCircle T) :
    UnitAddTorus.mFourier k (rescaleTorusHomeomorph (T := T) ι x) = mFourier (T := T) k x := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, mFourier_apply]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_rescaleCircleHomeomorph (k i) (x i)

private lemma unitAddTorus_mFourierCoeff_comp_symm {f : (ι → AddCircle T) → ℂ} (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (f ∘ (rescaleTorusHomeomorph (T := T) ι).symm) k =
      mFourierCoeff f k := by
  let e := rescaleTorusHomeomorph (T := T) ι
  have hmp := measurePreserving_rescaleTorusHomeomorph (T := T) (ι := ι)
  have hcomp : UnitAddTorus.mFourierCoeff (f ∘ e.symm) k =
      ∫ y : UnitAddTorus ι,
        UnitAddTorus.mFourier (-k) y • (f ∘ e.symm) y
        ∂(Measure.pi fun _ : ι ↦ haarAddCircle (T := 1)) := by
    rfl
  rw [hcomp, ← hmp.integral_comp e.measurableEmbedding, mFourierCoeff_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Homeomorph.symm_apply_apply, unitAddTorus_mFourier_rescale]

/-- **Parseval's identity** for inner products on the arbitrary-period torus `ι → AddCircle T`. -/
theorem hasSum_prod_mFourierCoeff {f g : (ι → AddCircle T) → ℂ}
    (hf : MemLp f 2 (haarTorus T ι)) (hg : MemLp g 2 (haarTorus T ι)) :
    HasSum (fun k : ι → ℤ ↦ starRingEnd ℂ (mFourierCoeff f k) * mFourierCoeff g k)
      (∫ x : ι → AddCircle T, starRingEnd ℂ (f x) * g x ∂(haarTorus T ι)) := by
  let e := rescaleTorusHomeomorph (T := T) ι
  let μ₁ : Measure (UnitAddTorus ι) := Measure.pi fun _ : ι ↦ haarAddCircle (T := 1)
  have hmp : MeasurePreserving e (haarTorus T ι) μ₁ :=
    measurePreserving_rescaleTorusHomeomorph
  have hmp_symm : MeasurePreserving e.symm μ₁ (haarTorus T ι) := by
    simpa using (MeasurePreserving.symm e.toMeasurableEquiv hmp)
  have hF : MemLp (f ∘ e.symm) 2 μ₁ := hf.comp_measurePreserving hmp_symm
  have hG : MemLp (g ∘ e.symm) 2 μ₁ := hg.comp_measurePreserving hmp_symm
  let F := hF.toLp (f ∘ e.symm)
  let G := hG.toLp (g ∘ e.symm)
  have hparseval : HasSum (fun k : ι → ℤ ↦
        starRingEnd ℂ (UnitAddTorus.mFourierCoeff F k) * UnitAddTorus.mFourierCoeff G k)
      (∫ y : UnitAddTorus ι, starRingEnd ℂ (F y) * G y ∂μ₁) :=
    UnitAddTorus.hasSum_prod_mFourierCoeff F G
  have hcoeffF (k : ι → ℤ) : UnitAddTorus.mFourierCoeff F k = mFourierCoeff f k := by
    have hae : UnitAddTorus.mFourierCoeff F k = UnitAddTorus.mFourierCoeff (f ∘ e.symm) k := by
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with y hy
      rw [hy]
    exact hae.trans (unitAddTorus_mFourierCoeff_comp_symm k)
  have hcoeffG (k : ι → ℤ) : UnitAddTorus.mFourierCoeff G k = mFourierCoeff g k := by
    have hae : UnitAddTorus.mFourierCoeff G k = UnitAddTorus.mFourierCoeff (g ∘ e.symm) k := by
      refine integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp] with y hy
      rw [hy]
    exact hae.trans (unitAddTorus_mFourierCoeff_comp_symm k)
  have hint :
      ∫ y : UnitAddTorus ι, starRingEnd ℂ (F y) * G y ∂μ₁ =
        ∫ x : ι → AddCircle T, starRingEnd ℂ (f x) * g x ∂(haarTorus T ι) := by
    calc
      ∫ y : UnitAddTorus ι, starRingEnd ℂ (F y) * G y ∂μ₁
          = ∫ y : UnitAddTorus ι, starRingEnd ℂ (f (e.symm y)) * g (e.symm y) ∂μ₁ := by
            refine integral_congr_ae ?_
            filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with y hyF hyG
            rw [hyF, hyG]
            rfl
      _ = ∫ x : ι → AddCircle T, starRingEnd ℂ (f x) * g x ∂(haarTorus T ι) := by
            rw [← hmp.integral_comp e.measurableEmbedding]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only [Function.comp_apply]
            rw [Homeomorph.symm_apply_apply]
  have hparseval' : HasSum (fun k : ι → ℤ ↦ starRingEnd ℂ (mFourierCoeff f k) * mFourierCoeff g k)
      (∫ y : UnitAddTorus ι, starRingEnd ℂ (F y) * G y ∂μ₁) := by
    simpa only [hcoeffF, hcoeffG] using hparseval
  exact hint ▸ hparseval'

/-- **Plancherel's identity** on the arbitrary-period torus `ι → AddCircle T`. -/
theorem hasSum_sq_mFourierCoeff {f : (ι → AddCircle T) → ℂ}
    (hf : MemLp f 2 (haarTorus T ι)) :
    HasSum (fun k : ι → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2)
      (∫ x : ι → AddCircle T, ‖f x‖ ^ 2 ∂(haarTorus T ι)) := by
  have hre := RCLike.hasSum_re ℂ (hasSum_prod_mFourierCoeff hf hf)
  have hterm : (fun k : ι → ℤ ↦ RCLike.re (starRingEnd ℂ (mFourierCoeff f k) *
      mFourierCoeff f k)) = fun k ↦ ‖mFourierCoeff f k‖ ^ 2 := by
    ext k
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq]
  have h1 : Integrable (fun x ↦ starRingEnd ℂ (f x) * f x) (haarTorus T ι) := by
    have heq : (fun x ↦ starRingEnd ℂ (f x) * f x) = fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp hf.norm.integrable_sq
  have hint : RCLike.re (∫ x : ι → AddCircle T, starRingEnd ℂ (f x) * f x ∂(haarTorus T ι)) =
      ∫ x : ι → AddCircle T, ‖f x‖ ^ 2 ∂(haarTorus T ι) := by
    rw [← integral_re h1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq]
  simpa only [hterm, hint] using hre

/-- Square-summability of multivariate Fourier coefficients for `MemLp f 2 (haarTorus T ι)`. -/
theorem summable_sq_mFourierCoeff {f : (ι → AddCircle T) → ℂ}
    (hf : MemLp f 2 (haarTorus T ι)) :
    Summable fun k : ι → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2 :=
  (hasSum_sq_mFourierCoeff hf).summable

end PlancherelAndParseval

/-! ### 4. Rectangular Boxes and Rectangular Fourier Partial Sums -/

section RectangularPartialSums

/-- Rectangular integer frequency box `∏ j, [-n j, n j]` in `ι → ℤ`. -/
def rectBox {ι : Type*} [Fintype ι] (n : ι → ℕ) : Finset (ι → ℤ) := by
  classical
  exact Fintype.piFinset fun j ↦ Finset.Icc (-(n j : ℤ)) (n j)

/-- Definitional characterization of `AddCircle.rectBox`. -/
theorem rectBox_def {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    rectBox n = Fintype.piFinset fun j ↦ Finset.Icc (-(n j : ℤ)) (n j) := by
  classical
  ext k
  simp [rectBox, Fintype.mem_piFinset]

/-- Membership criterion for `AddCircle.rectBox`. -/
@[simp, grind =] theorem mem_rectBox_iff {ι : Type*} [Fintype ι] (n : ι → ℕ) (k : ι → ℤ) :
    k ∈ rectBox n ↔ ∀ j : ι, -(n j : ℤ) ≤ k j ∧ k j ≤ n j := by
  classical
  simp [rectBox, Fintype.mem_piFinset]

section PartialSumAPI

variable {T : ℝ} [hT : Fact (0 < T)] {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Rectangular Fourier partial sum `∑ k ∈ rectBox n, mFourier k x • mFourierCoeff f k`. -/
def rectPartialSum (n : ι → ℕ) (f : (ι → AddCircle T) → E) (x : ι → AddCircle T) : E :=
  ∑ k ∈ rectBox n, mFourier k x • mFourierCoeff f k

/-- Function-level definitional formula for `AddCircle.rectPartialSum`. -/
theorem rectPartialSum_def (n : ι → ℕ) (f : (ι → AddCircle T) → E) :
    rectPartialSum (T := T) n f =
      fun x ↦ ∑ k ∈ rectBox n, mFourier k x • mFourierCoeff f k := by
  rfl

/-- Pointwise evaluation formula for `AddCircle.rectPartialSum`. -/
@[simp, grind =] theorem rectPartialSum_apply (n : ι → ℕ) (f : (ι → AddCircle T) → E)
    (x : ι → AddCircle T) :
    rectPartialSum (T := T) n f x = ∑ k ∈ rectBox n, mFourier k x • mFourierCoeff f k := by
  rfl

/-- Continuity of `AddCircle.rectPartialSum n f` for any `f : (ι → AddCircle T) → E`. -/
@[fun_prop] theorem continuous_rectPartialSum (n : ι → ℕ) (f : (ι → AddCircle T) → E) :
    Continuous (rectPartialSum (T := T) n f) := by
  rw [rectPartialSum_def]
  fun_prop

/-- Additivity of `AddCircle.rectPartialSum` on Haar-integrable functions. -/
theorem rectPartialSum_add (n : ι → ℕ) {f g : (ι → AddCircle T) → E}
    (hf : Integrable f (haarTorus T ι)) (hg : Integrable g (haarTorus T ι)) :
    rectPartialSum (T := T) n (f + g) = rectPartialSum n f + rectPartialSum n g := by
  ext x
  simp only [rectPartialSum_apply, Pi.add_apply, mFourierCoeff_add hf hg, smul_add,
    Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `AddCircle.rectPartialSum`. -/
theorem rectPartialSum_smul (n : ι → ℕ) (c : ℂ) (f : (ι → AddCircle T) → E) :
    rectPartialSum (T := T) n (c • f) = c • rectPartialSum n f := by
  ext x
  simp only [rectPartialSum_apply, Pi.smul_apply, mFourierCoeff_smul, smul_comm _ c,
    Finset.smul_sum]

/-- Almost-everywhere congruence of `AddCircle.rectPartialSum` wrt `haarTorus T ι`. -/
theorem rectPartialSum_congr_ae (n : ι → ℕ) {f g : (ι → AddCircle T) → E}
    (h : f =ᵐ[haarTorus T ι] g) :
    rectPartialSum (T := T) n f = rectPartialSum n g := by
  ext x
  simp only [rectPartialSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mFourierCoeff_congr_ae h k]

private lemma mFourierCoeff_mFourier_smul [CompleteSpace E]
    (m : ι → ℤ) (c : E) (k : ι → ℤ) [Decidable (k = m)] :
    mFourierCoeff (fun x ↦ mFourier (T := T) m x • c) k =
      if k = m then c else 0 := by
  classical
  rw [mFourierCoeff_def]
  have hsmul (x : ι → AddCircle T) :
      mFourier (-k) x • (mFourier m x • c) = (mFourier (-k) x * mFourier m x) • c := by
    rw [smul_smul]
  simp_rw [hsmul, integral_smul_const]
  have hsc : ∫ x : ι → AddCircle T, mFourier (-k) x * mFourier m x ∂(haarTorus T ι) =
      if k = m then (1 : ℂ) else 0 := by
    simpa [mFourierCoeff_def, smul_eq_mul] using mFourierCoeff_mFourier (T := T) (k := m) (n := k)
  rw [hsc]
  split_ifs <;> simp

/-- Exact Fourier coefficients of a rectangular partial sum. -/
theorem mFourierCoeff_rectPartialSum (n : ι → ℕ)
    (f : (ι → AddCircle T) → E) (k : ι → ℤ) [Decidable (k ∈ rectBox n)] :
    mFourierCoeff (rectPartialSum (T := T) n f) k =
      if k ∈ rectBox n then mFourierCoeff f k else 0 := by
  classical
  by_cases hE : CompleteSpace E
  · have hfun : rectPartialSum (T := T) n f =
        ∑ m ∈ rectBox n, fun x ↦ mFourier m x • mFourierCoeff f m := by
      ext x
      simp [rectPartialSum_apply]
    have hint : ∀ m ∈ rectBox n,
        Integrable (fun x : ι → AddCircle T ↦
          mFourier (-k) x • (mFourier m x • mFourierCoeff f m)) (haarTorus T ι) :=
      fun m _ ↦ (by fun_prop : Continuous fun x : ι → AddCircle T ↦
        mFourier (-k) x • (mFourier m x • mFourierCoeff f m)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    rw [hfun, mFourierCoeff_def]
    simp_rw [Finset.sum_apply, Finset.smul_sum]
    rw [integral_finsetSum _ hint]
    simp_rw [← mFourierCoeff_def, mFourierCoeff_mFourier_smul (T := T)]
    by_cases hk : k ∈ rectBox n
    · rw [Finset.sum_eq_single k (fun m _ hmk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmk)
        (fun h ↦ absurd hk h)]
      simp [hk]
    · rw [Finset.sum_eq_zero fun m hm ↦
        ite_eq_right_iff.mpr fun (h : k = m) ↦ False.elim (hk (h ▸ hm))]
      simp [hk]
  · simp only [mFourierCoeff_def, integral_of_not_completeSpace hE, ite_self]

/-- Projection idempotence: `rectPartialSum m (rectPartialSum n f) = rectPartialSum (min m n) f`. -/
theorem rectPartialSum_rectPartialSum (m n : ι → ℕ) (f : (ι → AddCircle T) → E) :
    rectPartialSum (T := T) m (rectPartialSum (T := T) n f) =
      rectPartialSum (fun j ↦ min (m j) (n j)) f := by
  classical
  ext x
  simp only [rectPartialSum_apply, mFourierCoeff_rectPartialSum]
  have hsum : ∑ k ∈ rectBox m, mFourier k x • (if k ∈ rectBox n then mFourierCoeff f k else 0) =
      ∑ k ∈ rectBox m ∩ rectBox n, mFourier k x • mFourierCoeff f k := by
    rw [← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have hinter : rectBox m ∩ rectBox n = rectBox (fun j ↦ min (m j) (n j)) := by
    ext k
    simp only [Finset.mem_inter, mem_rectBox_iff]
    constructor
    · rintro ⟨hm, hn⟩ j
      have := hm j
      have := hn j
      omega
    · intro h
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> have := h j <;> omega
  rw [hsum, hinter]

/-- Exact reproduction of trigonometric polynomials supported inside `rectBox n`. -/
theorem rectPartialSum_eq_self_of_finset_sum [CompleteSpace E] {n : ι → ℕ}
    {s : Finset (ι → ℤ)} (hs : s ⊆ rectBox n) (c : (ι → ℤ) → E) :
    rectPartialSum (T := T) n (fun x ↦ ∑ m ∈ s, mFourier m x • c m) =
      fun x ↦ ∑ m ∈ s, mFourier m x • c m := by
  classical
  ext x
  rw [rectPartialSum_apply]
  have hcoeff (k : ι → ℤ) :
      mFourierCoeff (fun y : ι → AddCircle T ↦ ∑ m ∈ s, mFourier m y • c m) k =
        if k ∈ s then c k else 0 := by
    have hint : ∀ m ∈ s,
        Integrable (fun y : ι → AddCircle T ↦ mFourier (-k) y • (mFourier m y • c m))
          (haarTorus T ι) :=
      fun m _ ↦ (by fun_prop : Continuous fun y : ι → AddCircle T ↦
        mFourier (-k) y • (mFourier m y • c m)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    rw [mFourierCoeff_def]
    simp_rw [Finset.smul_sum]
    rw [integral_finsetSum _ hint]
    simp_rw [← mFourierCoeff_def, mFourierCoeff_mFourier_smul (T := T)]
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single k (fun m _ hmk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmk)
        (fun h ↦ absurd hk h)]
      simp [hk]
    · rw [Finset.sum_eq_zero fun m hm ↦
        ite_eq_right_iff.mpr fun (h : k = m) ↦ False.elim (hk (h ▸ hm))]
      simp [hk]
  simp_rw [hcoeff]
  have hite : ∑ k ∈ rectBox n, mFourier k x • (if k ∈ s then c k else 0) =
      ∑ k ∈ rectBox n ∩ s, mFourier k x • c k := by
    rw [← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hite, Finset.inter_eq_right.mpr hs]

/-- **Product Dirichlet kernel representation** of `AddCircle.rectPartialSum n f` for
Haar-integrable `f : (ι → AddCircle T) → E`. -/
theorem rectPartialSum_eq_integral_prod_dirichlet (n : ι → ℕ) {f : (ι → AddCircle T) → E}
    (hf : Integrable f (haarTorus T ι)) (x : ι → AddCircle T) :
    rectPartialSum (T := T) n f x =
      ∫ y : ι → AddCircle T,
        (∏ j : ι, circleDirichletKernel (n j) (x j - y j)) • f y ∂(haarTorus T ι) := by
  classical
  have hker (y : ι → AddCircle T) :
      (∏ j : ι, circleDirichletKernel (n j) (x j - y j)) =
        ∑ k ∈ rectBox n, mFourier k x * mFourier (-k) y := by
    simp_rw [circleDirichletKernel_def, Finset.prod_univ_sum]
    rw [← rectBox_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mFourier_apply, mFourier_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sub_eq_add_neg, fourier_apply_add_eq, fourier_apply (x := -y j), smul_neg, ← neg_smul,
      ← fourier_apply, Pi.neg_apply]
  have hint (k : ι → ℤ) :
      Integrable (fun y : ι → AddCircle T ↦ mFourier k x • (mFourier (-k) y • f y))
        (haarTorus T ι) :=
    (integrable_mFourier_smul hf (-k)).smul (mFourier k x)
  calc
    rectPartialSum (T := T) n f x
        = ∑ k ∈ rectBox n, mFourier k x • ∫ y : ι → AddCircle T,
            mFourier (-k) y • f y ∂(haarTorus T ι) := by
          simp [rectPartialSum_apply, mFourierCoeff_def]
    _ = ∑ k ∈ rectBox n, ∫ y : ι → AddCircle T,
            mFourier k x • (mFourier (-k) y • f y) ∂(haarTorus T ι) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_smul]
    _ = ∫ y : ι → AddCircle T,
            ∑ k ∈ rectBox n, mFourier k x • (mFourier (-k) y • f y) ∂(haarTorus T ι) :=
          (integral_finsetSum _ fun k _ ↦ hint k).symm
    _ = ∫ y : ι → AddCircle T,
            (∏ j : ι, circleDirichletKernel (n j) (x j - y j)) • f y ∂(haarTorus T ι) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [hker y, Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_smul]

end PartialSumAPI

end RectangularPartialSums

/-! ### 5. Pringsheim Convergence and $L^2$ Convergence of Rectangular Partial Sums -/

section PringsheimConvergence

/-- **Pringsheim convergence equivalence**: convergence along the product filter
`Filter.atTop : Filter (ι → ℕ)` on a finite index set `ι` is equivalent to uniform threshold
convergence in `min_j (n j)`. -/
theorem tendsto_atTop_pi_nat_iff_min_ge {ι : Type*} [Finite ι] {E : Type*}
    [PseudoMetricSpace E] (S : (ι → ℕ) → E) (L : E) :
    Filter.Tendsto S Filter.atTop (𝓝 L) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n : ι → ℕ, (∀ j : ι, N ≤ n j) → dist (S n) L < ε := by
  have := Fintype.ofFinite ι
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨a, ha⟩ := h ε hε
    refine ⟨Finset.univ.sup a, fun n hn ↦ ha n fun j ↦ ?_⟩
    exact (Finset.le_sup (Finset.mem_univ j)).trans (hn j)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨fun _ ↦ N, fun n hn ↦ hN n hn⟩

/-- **Bessel–Pythagorean identity** for rectangular partial sums in `L²(ι → AddCircle T)`. -/
theorem sum_sq_mFourierCoeff_add_integral_sq_norm_sub {T : ℝ} [Fact (0 < T)] {ι : Type*}
    [Fintype ι] {f : (ι → AddCircle T) → ℂ} (hf : MemLp f 2 (haarTorus T ι)) (n : ι → ℕ) :
    (∑ k ∈ rectBox n, ‖mFourierCoeff f k‖ ^ 2) +
        ∫ x : ι → AddCircle T, ‖f x - rectPartialSum n f x‖ ^ 2 ∂(haarTorus T ι) =
      ∫ x : ι → AddCircle T, ‖f x‖ ^ 2 ∂(haarTorus T ι) := by
  classical
  have hS_mem : MemLp (rectPartialSum (T := T) n f) 2 (haarTorus T ι) :=
    (continuous_rectPartialSum n f).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hdiff_mem : MemLp (f - rectPartialSum (T := T) n f) 2 (haarTorus T ι) := hf.sub hS_mem
  have hf_int : Integrable f (haarTorus T ι) := hf.integrable one_le_two
  have hS_int : Integrable (rectPartialSum (T := T) n f) (haarTorus T ι) :=
    (continuous_rectPartialSum n f).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcoeff (k : ι → ℤ) :
      mFourierCoeff (f - rectPartialSum (T := T) n f) k =
        if k ∈ rectBox n then 0 else mFourierCoeff f k := by
    have hadd := mFourierCoeff_add hf_int hS_int.neg k
    have hneg : mFourierCoeff (-rectPartialSum (T := T) n f) k =
        -mFourierCoeff (rectPartialSum (T := T) n f) k := by
      simpa only [neg_one_smul] using mFourierCoeff_smul (-1) (rectPartialSum (T := T) n f) k
    rw [sub_eq_add_neg, hadd, hneg, mFourierCoeff_rectPartialSum]
    split_ifs <;> simp
  have hsum_diff := hasSum_sq_mFourierCoeff hdiff_mem
  have hsum_f := hasSum_sq_mFourierCoeff hf
  have hsumm := hsum_f.summable
  have hsumm1 : Summable fun k : ι → ℤ ↦
      if k ∈ rectBox n then ‖mFourierCoeff f k‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> simp) hsumm
  have hsumm2 : Summable fun k : ι → ℤ ↦
      if k ∈ rectBox n then 0 else ‖mFourierCoeff f k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> simp) hsumm
  have htsum1 : (∑' k : ι → ℤ, if k ∈ rectBox n then ‖mFourierCoeff f k‖ ^ 2 else 0) =
      ∑ k ∈ rectBox n, ‖mFourierCoeff f k‖ ^ 2 := by
    rw [tsum_eq_sum (s := rectBox n) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    refine Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
  have htsum2 : (∑' k : ι → ℤ, if k ∈ rectBox n then 0 else ‖mFourierCoeff f k‖ ^ 2) =
      ∫ x : ι → AddCircle T, ‖f x - rectPartialSum n f x‖ ^ 2 ∂(haarTorus T ι) := by
    have heq : (fun k : ι → ℤ ↦ ‖mFourierCoeff (f - rectPartialSum (T := T) n f) k‖ ^ 2) =
        fun k ↦ if k ∈ rectBox n then 0 else ‖mFourierCoeff f k‖ ^ 2 := by
      ext k
      rw [hcoeff k]
      split_ifs <;> simp
    rw [← heq]
    exact hsum_diff.tsum_eq
  rw [← htsum1, ← htsum2, ← hsumm1.tsum_add hsumm2]
  have hsplit : (fun k : ι → ℤ ↦ (if k ∈ rectBox n then ‖mFourierCoeff f k‖ ^ 2 else 0) +
      (if k ∈ rectBox n then 0 else ‖mFourierCoeff f k‖ ^ 2)) =
      fun k ↦ ‖mFourierCoeff f k‖ ^ 2 := by
    ext k
    split_ifs <;> simp
  rw [hsplit]
  exact hsum_f.tsum_eq

/-- **$L^2$ Pringsheim convergence** of rectangular Fourier partial sums on `ι → AddCircle T`. -/
theorem tendsto_integral_sq_norm_sub_rectPartialSum {T : ℝ} [Fact (0 < T)] {ι : Type*}
    [Fintype ι] {f : (ι → AddCircle T) → ℂ} (hf : MemLp f 2 (haarTorus T ι)) :
    Filter.Tendsto
      (fun n : ι → ℕ ↦ ∫ x : ι → AddCircle T, ‖f x - rectPartialSum n f x‖ ^ 2 ∂(haarTorus T ι))
      Filter.atTop (𝓝 0) := by
  classical
  rw [tendsto_atTop_pi_nat_iff_min_ge]
  intro ε hε
  have hsum := hasSum_sq_mFourierCoeff hf
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsum
  obtain ⟨s, hs⟩ := hsum ε hε
  refine ⟨s.sup fun k ↦ Finset.univ.sup fun j ↦ (k j).natAbs, fun n hn ↦ ?_⟩
  have hs_sub : s ⊆ rectBox n := by
    intro k hk
    rw [mem_rectBox_iff]
    intro j
    have hkj : (k j).natAbs ≤ n j := by
      have h1 : (k j).natAbs ≤ Finset.univ.sup fun i ↦ (k i).natAbs :=
        Finset.le_sup (f := fun i : ι ↦ (k i).natAbs) (Finset.mem_univ j)
      have h2 : (Finset.univ.sup fun i ↦ (k i).natAbs) ≤
          s.sup fun m ↦ Finset.univ.sup fun i ↦ (m i).natAbs :=
        Finset.le_sup (f := fun m : ι → ℤ ↦ Finset.univ.sup fun i ↦ (m i).natAbs) hk
      exact (h1.trans h2).trans (hn j)
    omega
  have hbox := hs (rectBox n) hs_sub
  have hpyth := sum_sq_mFourierCoeff_add_integral_sq_norm_sub hf n
  have hnonneg : 0 ≤ ∫ x : ι → AddCircle T, ‖f x - rectPartialSum n f x‖ ^ 2 ∂(haarTorus T ι) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  rw [Real.dist_eq] at hbox
  linarith [(abs_lt.mp hbox).1]

end PringsheimConvergence

/-! ### 6. Unit-Period (`T = 1`) Bridges to `UnitAddTorus` -/

section UnitPeriodBridges

/-- At period `T = 1`, `AddCircle.haarTorus 1 ι` coincides with `volume` on `UnitAddTorus ι`. -/
theorem haarTorus_one_eq_volume (ι : Type*) [Fintype ι] :
    haarTorus (1 : ℝ) ι = (volume : Measure (UnitAddTorus ι)) := by
  rw [haarTorus_def, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]

/-- At period `T = 1`, `AddCircle.mFourier` coincides with `UnitAddTorus.mFourier`. -/
theorem mFourier_one_eq {ι : Type*} [Fintype ι] :
    mFourier (T := 1) (ι := ι) = UnitAddTorus.mFourier := by
  ext n x
  rfl

/-- At period `T = 1`, `AddCircle.mFourierCoeff` coincides with `UnitAddTorus.mFourierCoeff`. -/
theorem mFourierCoeff_one_eq {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] :
    mFourierCoeff (T := 1) (ι := ι) (E := E) = UnitAddTorus.mFourierCoeff := by
  ext f n
  rfl

end UnitPeriodBridges

end AddCircle
