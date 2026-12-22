module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PDE.PeriodicHolder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Fourier Coefficients and the Periodic Poisson Inverse on `T^d`

Fourier-analytic periodic Poisson inversion (`poissonInvC`, `poissonInv`, `poissonInvVec`) and
parametric space-time smoothness and time-derivative commutation on `Torus d × [a, b]` for the
canonical $2\pi$-periodic torus `Torus d = Fin d → AddCircle (2 * Real.pi)`. All results are
proved under standard Lean axioms.

## Main declarations

- **Torus Fourier coefficients**: `PeriodicPDE.torusFourierCoeff`,
  `PeriodicPDE.torusFourierCoeff_eq_torusAvg_mul_oscExp`, `PeriodicPDE.torusFourierCoeff_zero`,
  `PeriodicPDE.torusFourierCoeff_oscExp`, `PeriodicPDE.torusFourierCoeff_pDeriv`,
  `PeriodicPDE.torusFourierCoeff_pLaplacian`, `PeriodicPDE.summable_torusFourierCoeff_mul_pow`,
  `PeriodicPDE.hasSum_torusFourierCoeff_mul_oscExp`, `PeriodicPDE.eq_of_torusFourierCoeff_eq`.
- **Periodic Poisson inverse**: `PeriodicPDE.poissonInvC`,
  `PeriodicPDE.isPeriodicSmooth_poissonInvC`, `PeriodicPDE.torusFourierCoeff_poissonInvC`,
  `PeriodicPDE.pLaplacian_poissonInvC`, `PeriodicPDE.poissonInvC_unique`,
  `PeriodicPDE.poissonInvC_pDeriv`, `PeriodicPDE.poissonInvC_oscExp`,
  `PeriodicPDE.poissonInvC_conj`, `PeriodicPDE.poissonInv`, `PeriodicPDE.poissonInv_ofReal`,
  `PeriodicPDE.isPeriodicSmooth_poissonInv`, `PeriodicPDE.pLaplacian_poissonInv`,
  `PeriodicPDE.poissonInv_unique`, `PeriodicPDE.poissonInv_pDeriv`, `PeriodicPDE.poissonInvVec`,
  `PeriodicPDE.isPeriodicSmooth_poissonInvVec`, `PeriodicPDE.torusAvg_poissonInvVec`,
  `PeriodicPDE.pLaplacian_poissonInvVec`, `PeriodicPDE.poissonInvVec_pDeriv`.
- **Parametric smoothness and time differentiation**: `PeriodicPDE.contDiffOn_poissonInv_param`,
  `PeriodicPDE.derivWithin_poissonInv_param`, `PeriodicPDE.contDiffOn_poissonInvVec_param`,
  `PeriodicPDE.derivWithin_poissonInvVec_param`.

## References

* Tao Tao, Liqun Zhang, *On The Continuous Periodic Weak Solutions Of Boussinesq Equations*,
  arXiv:1511.03448 (2015) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ContDiff NNReal ENNReal InnerProductSpace Gradient Laplacian Pointwise
open MeasureTheory Set Filter Topology

namespace PeriodicPDE

section FourierAndPoisson
variable {d : ℕ}

/-- The `k`-th Fourier coefficient of a complex-valued function on `Torus d`. -/
def torusFourierCoeff (f : Torus d → ℂ) (k : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (f ∘ (torusEquivUnitAddTorus d).symm) k

theorem torusFourierCoeff_def (f : Torus d → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff f k =
      UnitAddTorus.mFourierCoeff (f ∘ (torusEquivUnitAddTorus d).symm) k := by rfl

private lemma toUnitTorus_mem_smoothFunctions {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) :
    (f ∘ (torusEquivUnitAddTorus d).symm) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have hcomp : (fun x : Fin d → ℝ ↦ (f ∘ (torusEquivUnitAddTorus d).symm)
        fun i ↦ (x i : UnitAddCircle)) =
      lift f ∘ ((2 * Real.pi : ℝ) •
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap) := by
    ext x; simp only [Function.comp_apply, lift_apply, smul_apply]
    have hcoe : (fun i : Fin d ↦ (x i : UnitAddCircle)) =
        UnitAddTorus.ofEuclidean d ((EuclideanSpace.equiv (Fin d) ℝ).symm x) := by
      ext i; simp [UnitAddTorus.ofEuclidean_apply]
    rw [hcoe, torusEquivUnitAddTorus_symm_ofEuclidean]; rfl
  rw [hcomp]; exact (isPeriodicSmooth_iff f).mp hf |>.comp (ContinuousLinearMap.contDiff _)

private lemma isPeriodicSmooth_of_toUnitTorus_mem {f : Torus d → ℂ}
    (hf : (f ∘ (torusEquivUnitAddTorus d).symm) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    IsPeriodicSmooth f := by
  rw [isPeriodicSmooth_iff]
  have hcomp : lift f =
      (fun y : Fin d → ℝ ↦ (f ∘ (torusEquivUnitAddTorus d).symm)
        fun i ↦ (y i : UnitAddCircle)) ∘
        ((2 * Real.pi)⁻¹ • (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) := by
    ext x; simp only [Function.comp_apply, lift_apply, smul_apply]
    have hcoe : (fun i : Fin d ↦
          (((2 * Real.pi)⁻¹ • ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap x)) i :
            UnitAddCircle)) =
        UnitAddTorus.ofEuclidean d ((2 * Real.pi)⁻¹ • x) := by
      ext i; simp [UnitAddTorus.ofEuclidean_apply]
    rw [hcoe, ← torusEquivUnitAddTorus_toTorus, AddEquiv.symm_apply_apply]
  rw [hcomp]
  exact (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf).comp (ContinuousLinearMap.contDiff _)

private lemma continuous_toUnitTorus {G : Type*} [TopologicalSpace G] {f : Torus d → G}
    (hf : Continuous f) : Continuous (f ∘ (torusEquivUnitAddTorus d).symm) := by
  have hsymm : ⇑(torusEquivUnitAddTorus d).symm = ⇑(torusHomeomorphUnitAddTorus d).symm := by
    funext y; apply (torusEquivUnitAddTorus d).injective
    rw [AddEquiv.apply_symm_apply]
    have hfwd : ∀ x : Torus d, torusEquivUnitAddTorus d x = torusHomeomorphUnitAddTorus d x :=
      fun x ↦ by ext i; rw [torusEquivUnitAddTorus_apply, torusHomeomorphUnitAddTorus_apply]; rfl
    rw [hfwd, Homeomorph.apply_symm_apply]
  rw [hsymm]; exact hf.comp (torusHomeomorphUnitAddTorus d).symm.continuous

private lemma integrable_toUnitTorus {f : Torus d → ℂ} (hf : Continuous f) :
    Integrable (f ∘ (torusEquivUnitAddTorus d).symm) :=
  (continuous_toUnitTorus hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_unitAddTorus_eq_box {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : UnitAddTorus (Fin d) → F) :
    ∫ t : UnitAddTorus (Fin d), g t =
      ∫ (x : Fin d → ℝ) in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 1},
        g (fun i ↦ (x i : UnitAddCircle)) := by
  have h := integral_torus_eq_unitAddTorus (fun z : Torus d ↦ g (torusEquivUnitAddTorus d z))
  simp only [AddEquiv.apply_symm_apply] at h
  have h2 := integral_torus_eq_Ioc (fun z : Torus d ↦ g (torusEquivUnitAddTorus d z))
  have hsmul := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (Fin d → ℝ)))
    (fun x : Fin d → ℝ ↦ g (torusEquivUnitAddTorus d fun i ↦ (x i : AddCircle (2 * Real.pi))))
    (s := {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1}) (R := 2 * Real.pi) Real.two_pi_pos
  have hset : (2 * Real.pi) • {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1} =
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 (2 * Real.pi)} := by
    ext x; simp only [Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_Ioc]
    refine ⟨fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ ⟨mul_pos Real.two_pi_pos (hy i).1,
        by rw [Pi.smul_apply, smul_eq_mul]; nlinarith [(hy i).2, Real.two_pi_pos]⟩,
      fun hx ↦ ⟨(2 * Real.pi)⁻¹ • x, fun i ↦ ⟨mul_pos (inv_pos.mpr Real.two_pi_pos) (hx i).1, by
        rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ Real.two_pi_pos]; simpa using (hx i).2⟩,
        by rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]⟩⟩
  rw [hset, Module.finrank_fin_fun] at hsmul
  have hsmul' := congrArg ((2 * Real.pi) ^ d • ·) hsmul.symm
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at hsmul'
  have hmeas : MeasurableSet {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1} := by
    rw [show {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1} = Set.univ.pi fun _ ↦ Set.Ioc 0 1 by
      ext y; simp [Set.mem_ofPred_eq]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  refine smul_right_injective F (by positivity : (2 * Real.pi) ^ d ≠ 0) (h.symm.trans (h2.trans ?_))
  rw [hsmul']; congr 1
  refine setIntegral_congr_fun hmeas fun y _ ↦ congrArg g (funext fun i ↦ ?_)
  rw [torusEquivUnitAddTorus_apply, AddCircle.equivAddCircle_apply_mk]
  exact congrArg ((↑) : ℝ → UnitAddCircle)
    (by simp only [Pi.smul_apply, smul_eq_mul]; field_simp [Real.two_pi_pos.ne'])

theorem torusFourierCoeff_eq_torusAvg_mul_oscExp (f : Torus d → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff f k = torusAvg (fun x ↦ oscExp (-k) x * f x) := by
  rw [torusFourierCoeff_def, UnitAddTorus.mFourierCoeff_eq_integral _ k 0, torusAvg_def,
    integral_torus_eq_unitAddTorus, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
    integral_unitAddTorus_eq_box]
  rw [show {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)} =
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 1} by ext x; simp]
  refine setIntegral_congr_fun
    (by rw [show {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc 0 1} = Set.univ.pi fun _ ↦ Set.Ioc 0 1 by
          ext y; simp [Set.mem_ofPred_eq]]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    fun y _ ↦ by
      simp only [Function.comp_apply, oscExp_apply, AddEquiv.apply_symm_apply, smul_eq_mul]

theorem torusFourierCoeff_zero (f : Torus d → ℂ) : torusFourierCoeff f 0 = torusAvg f := by
  rw [torusFourierCoeff_eq_torusAvg_mul_oscExp]
  congr 1; ext x; rw [neg_zero, oscExp_apply, UnitAddTorus.mFourier_zero]; simp

theorem torusFourierCoeff_add {f g : Torus d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (k : Fin d → ℤ) :
    torusFourierCoeff (f + g) k = torusFourierCoeff f k + torusFourierCoeff g k :=
  UnitAddTorus.mFourierCoeff_add (integrable_toUnitTorus hf) (integrable_toUnitTorus hg) k

theorem torusFourierCoeff_smul (c : ℂ) (f : Torus d → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff (c • f) k = c * torusFourierCoeff f k :=
  UnitAddTorus.mFourierCoeff_smul c (f ∘ (torusEquivUnitAddTorus d).symm) k

theorem torusFourierCoeff_sub {f g : Torus d → ℂ} (hf : Continuous f) (hg : Continuous g)
    (k : Fin d → ℤ) :
    torusFourierCoeff (f - g) k = torusFourierCoeff f k - torusFourierCoeff g k := by
  rw [sub_eq_add_neg, torusFourierCoeff_add hf hg.neg, show -g = (-1 : ℂ) • g by ext x; simp,
    torusFourierCoeff_smul]; ring

theorem torusFourierCoeff_const (c : ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff (fun _ : Torus d ↦ c) k = if k = 0 then c else 0 := by
  by_cases hk : k = 0
  · subst hk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, torusFourierCoeff_zero, torusAvg_const]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, torusFourierCoeff_eq_torusAvg_mul_oscExp,
      torusAvg_def, integral_mul_const, integral_oscExp_eq_zero (neg_ne_zero.mpr hk), zero_mul,
      smul_zero]

theorem torusFourierCoeff_oscExp (k m : Fin d → ℤ) :
    torusFourierCoeff (oscExp k) m = (Pi.single k 1 : (Fin d → ℤ) → ℂ) m := by
  rw [torusFourierCoeff_def, show (oscExp k ∘ (torusEquivUnitAddTorus d).symm) =
      ⇑(UnitAddTorus.mFourier k) by ext y; simp [oscExp_apply]]
  exact TauCeti.UnitAddTorus.mFourierCoeff_mFourier k m

theorem torusFourierCoeff_conj (f : Torus d → ℂ) (k : Fin d → ℤ) :
    torusFourierCoeff (fun x ↦ starRingEnd ℂ (f x)) k =
      starRingEnd ℂ (torusFourierCoeff f (-k)) := by
  rw [torusFourierCoeff_eq_torusAvg_mul_oscExp, torusFourierCoeff_eq_torusAvg_mul_oscExp,
    torusAvg_def, torusAvg_def, neg_neg, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [map_mul, oscExp_apply, oscExp_apply, UnitAddTorus.mFourier_neg]

theorem torusFourierCoeff_pDeriv (j : Fin d) {f : Torus d → ℂ} (hf : IsPeriodicSmooth f)
    (k : Fin d → ℤ) :
    torusFourierCoeff (pDeriv j f) k = (Complex.I * (k j : ℂ)) * torusFourierCoeff f k := by
  rw [torusFourierCoeff_eq_torusAvg_mul_oscExp, torusFourierCoeff_eq_torusAvg_mul_oscExp,
    torusAvg_def, torusAvg_def,
    integral_mul_pDeriv_eq_neg j ((isPeriodicSmooth_oscExp (-k)).contDiff 1) (hf.contDiff 1),
    show (fun x ↦ pDeriv j (oscExp (-k)) x * f x) =
      fun x ↦ (-(Complex.I * (k j : ℂ))) * (oscExp (-k) x * f x) by
        ext x; rw [pDeriv_oscExp]; simp [Pi.neg_apply]; ring,
    integral_const_mul, Complex.real_smul, Complex.real_smul]; ring

theorem torusFourierCoeff_pLaplacian {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) (k : Fin d → ℤ) :
    torusFourierCoeff (pLaplacian f) k = -((‖freqVec k‖ ^ 2 : ℝ) : ℂ) * torusFourierCoeff f k := by
  rw [torusFourierCoeff_eq_torusAvg_mul_oscExp, torusAvg_def]
  simp_rw [pLaplacian_apply, Finset.mul_sum]
  rw [integral_finsetSum (f := fun j x ↦ oscExp (-k) x * pDeriv j (pDeriv j f) x) _ fun j _ ↦
    ((isPeriodicSmooth_oscExp (-k)).continuous.mul
      ((hf.pDeriv j).pDeriv j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), Finset.smul_sum]
  have hterm : ∀ j : Fin d,
      ((2 * Real.pi) ^ d)⁻¹ • ∫ x : Torus d, oscExp (-k) x * pDeriv j (pDeriv j f) x =
        -((k j : ℂ) ^ 2) * torusFourierCoeff f k := fun j ↦ by
    have h1 := torusFourierCoeff_pDeriv j (hf.pDeriv j) k
    rw [torusFourierCoeff_pDeriv j hf k, torusFourierCoeff_eq_torusAvg_mul_oscExp, torusAvg_def]
      at h1
    rw [h1, show Complex.I * (k j : ℂ) * (Complex.I * (k j : ℂ) * torusFourierCoeff f k) =
      Complex.I ^ 2 * (k j : ℂ) ^ 2 * torusFourierCoeff f k by ring, Complex.I_sq]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
  congr 1; rw [EuclideanSpace.norm_sq_eq]
  simp only [freqVec_apply, Real.norm_eq_abs, sq_abs, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_intCast]

private lemma norm_freqVec_le_sqrt_mul_norm (k : Fin d → ℤ) :
    ‖freqVec k‖ ≤ Real.sqrt d * ‖k‖ := by
  have hsq : ‖freqVec k‖ ^ 2 ≤ (Real.sqrt d * ‖k‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖freqVec k i‖ ^ 2
        ≤ ∑ _i : Fin d, ‖k‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [show ‖freqVec k i‖ = ‖k i‖ by rw [freqVec_apply, Real.norm_eq_abs, Int.norm_eq_abs]]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm k i) 2
      _ = (d : ℝ) * ‖k‖ ^ 2 := by simp
  nlinarith [norm_nonneg (freqVec k), mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg k)]

private lemma norm_le_norm_freqVec (k : Fin d → ℤ) : ‖k‖ ≤ ‖freqVec k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (freqVec k))).mpr fun i ↦ by
    rw [Int.norm_eq_abs]
    simpa [freqVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (freqVec k) i

theorem summable_torusFourierCoeff_mul_pow {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) (N : ℕ) :
    Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff f k‖ * (1 + ‖freqVec k‖) ^ N := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
      (toUnitTorus_mem_smoothFunctions hf) (R := Real.sqrt d) (Real.sqrt_nonneg d) N)
  rw [torusFourierCoeff_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [norm_freqVec_le_sqrt_mul_norm k]) N)
    (norm_nonneg _)

theorem hasSum_torusFourierCoeff_mul_oscExp {f : Torus d → ℂ} (hf : IsPeriodicSmooth f)
    (x : Torus d) :
    HasSum (fun k : Fin d → ℤ ↦ torusFourierCoeff f k * oscExp k x) (f x) := by
  have hpt := (Pi.hasSum.mp (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
    (toUnitTorus_mem_smoothFunctions hf))) (torusEquivUnitAddTorus d x)
  simpa only [Function.comp_apply, AddEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul,
    torusFourierCoeff_def, oscExp_apply] using hpt

theorem eq_of_torusFourierCoeff_eq {f g : Torus d → ℂ} (hf : IsPeriodicSmooth f)
    (hg : IsPeriodicSmooth g) (h : ∀ k : Fin d → ℤ, torusFourierCoeff f k = torusFourierCoeff g k) :
    f = g :=
  funext fun x ↦ (hasSum_torusFourierCoeff_mul_oscExp hf x).unique
    (by simpa only [h] using hasSum_torusFourierCoeff_mul_oscExp hg x)

/-! ### Complex, real scalar, and vector-valued periodic Poisson inverse -/

/-- Periodic inverse Laplacian `(-Δ)⁻¹` with sign convention `Δ (poissonInvC f) = f - torusAvg f`
on complex-valued functions on `Torus d`. -/
def poissonInvC (f : Torus d → ℂ) (x : Torus d) : ℂ :=
  ∑' k : Fin d → ℤ,
    if k = 0 then (0 : ℂ)
    else -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusFourierCoeff f k * oscExp k x

theorem poissonInvC_def (f : Torus d → ℂ) :
    poissonInvC f = fun x ↦ ∑' k : Fin d → ℤ,
      if k = 0 then (0 : ℂ)
      else -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusFourierCoeff f k * oscExp k x := by rfl

private def poissonCoeff (f : Torus d → ℂ) (k : Fin d → ℤ) : ℂ :=
  if k = 0 then (0 : ℂ) else -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusFourierCoeff f k

private lemma norm_poissonCoeff_le (f : Torus d → ℂ) (k : Fin d → ℤ) :
    ‖poissonCoeff f k‖ ≤ ‖torusFourierCoeff f k‖ := by
  unfold poissonCoeff; split_ifs with hk
  · simp
  · rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by nlinarith [one_le_norm_freqVec hk]))

private lemma poissonInvC_eq_tsum_poissonCoeff (f : Torus d → ℂ) (x : Torus d) :
    poissonInvC f x = ∑' k : Fin d → ℤ, poissonCoeff f k * oscExp k x := by
  change (∑' k : Fin d → ℤ, if k = 0 then (0 : ℂ)
    else -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusFourierCoeff f k * oscExp k x) = _
  congr 1; funext k; unfold poissonCoeff; split_ifs <;> simp

private lemma poissonInvC_comp_symm (f : Torus d → ℂ) :
    (poissonInvC f ∘ (torusEquivUnitAddTorus d).symm) =
      fun z ↦ ∑' k : Fin d → ℤ, poissonCoeff f k • UnitAddTorus.mFourier k z := by
  ext z; simp only [Function.comp_apply, poissonInvC_eq_tsum_poissonCoeff, smul_eq_mul]
  congr 1; funext k; rw [oscExp_apply, AddEquiv.apply_symm_apply]

theorem isPeriodicSmooth_poissonInvC {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (poissonInvC f) := by
  refine isPeriodicSmooth_of_toUnitTorus_mem ?_
  rw [poissonInvC_comp_symm]
  refine TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions fun N ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      mul_le_mul (norm_poissonCoeff_le f k)
        (pow_le_pow_left₀ (norm_nonneg k) (by linarith [norm_le_norm_freqVec k]) N)
        (by positivity) (norm_nonneg _)) (summable_torusFourierCoeff_mul_pow hf N)

theorem torusFourierCoeff_poissonInvC {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) (k : Fin d → ℤ) :
    torusFourierCoeff (poissonInvC f) k =
      if k = 0 then (0 : ℂ) else -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusFourierCoeff f k := by
  rw [torusFourierCoeff_def, poissonInvC_comp_symm]
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_poissonCoeff_le f)
      (by simpa using summable_torusFourierCoeff_mul_pow hf 0)) k

theorem torusAvg_poissonInvC {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) :
    torusAvg (poissonInvC f) = 0 := by
  rw [← torusFourierCoeff_zero, torusFourierCoeff_poissonInvC hf 0]; simp

theorem integral_poissonInvC {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) :
    ∫ x : Torus d, poissonInvC f x = 0 := by
  have h := torusAvg_poissonInvC hf; rw [torusAvg_def] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (by positivity))

theorem pLaplacian_poissonInvC {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) :
    pLaplacian (poissonInvC f) = fun x ↦ f x - torusAvg f := by
  refine eq_of_torusFourierCoeff_eq (isPeriodicSmooth_poissonInvC hf).pLaplacian
    (hf.sub (IsPeriodicSmooth.const _)) fun k ↦ ?_
  rw [torusFourierCoeff_pLaplacian (isPeriodicSmooth_poissonInvC hf) k,
    torusFourierCoeff_poissonInvC hf k,
    show (fun x ↦ f x - torusAvg f) = f - fun _ ↦ torusAvg f from rfl,
    torusFourierCoeff_sub hf.continuous continuous_const k, torusFourierCoeff_const]
  split_ifs with hk
  · subst hk; simp [torusFourierCoeff_zero]
  · have hpos : ((‖freqVec k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_freqVec_pos hk)).ne'
    field_simp [hpos]; ring

theorem poissonInvC_unique {u f : Torus d → ℂ} (hu : IsPeriodicSmooth u)
    (hLap : pLaplacian u = fun x ↦ f x - torusAvg f) (hAvg : torusAvg u = 0) :
    u = poissonInvC f := by
  have hf : IsPeriodicSmooth f := by
    rw [show f = pLaplacian u + fun _ ↦ torusAvg f by
      ext x; rw [Pi.add_apply, congrFun hLap x]; ring]
    exact hu.pLaplacian.add (IsPeriodicSmooth.const _)
  refine eq_of_torusFourierCoeff_eq hu (isPeriodicSmooth_poissonInvC hf) fun k ↦ ?_
  rw [torusFourierCoeff_poissonInvC hf k]; split_ifs with hk
  · subst hk; rw [torusFourierCoeff_zero, hAvg]
  · have hcf : torusFourierCoeff (pLaplacian u) k = torusFourierCoeff f k := by
      rw [hLap, show (fun x ↦ f x - torusAvg f) = f - fun _ ↦ torusAvg f from rfl,
        torusFourierCoeff_sub hf.continuous continuous_const k, torusFourierCoeff_const,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, sub_zero]
    rw [torusFourierCoeff_pLaplacian hu k] at hcf
    have hpos : ((‖freqVec k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_freqVec_pos hk)).ne'
    calc torusFourierCoeff u k
        = -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ *
            (-((‖freqVec k‖ ^ 2 : ℝ) : ℂ) * torusFourierCoeff u k) := by field_simp [hpos]
      _ = -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusFourierCoeff f k := by rw [hcf]

theorem poissonInvC_const (c : ℂ) : poissonInvC (fun _ : Torus d ↦ c) = 0 := by
  ext x; rw [poissonInvC_def]
  have hterm : ∀ k : Fin d → ℤ,
      (if k = 0 then (0 : ℂ) else -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        torusFourierCoeff (fun _ ↦ c) k * oscExp k x) = 0 := fun k ↦ by
    split_ifs with hk
    · rfl
    · rw [torusFourierCoeff_const, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; simp
  simp_rw [hterm]; simp

@[simp] theorem poissonInvC_zero : poissonInvC (0 : Torus d → ℂ) = 0 :=
  poissonInvC_const (0 : ℂ)

theorem poissonInvC_add {f g : Torus d → ℂ} (hf : IsPeriodicSmooth f) (hg : IsPeriodicSmooth g) :
    poissonInvC (f + g) = poissonInvC f + poissonInvC g :=
  eq_of_torusFourierCoeff_eq (isPeriodicSmooth_poissonInvC (hf.add hg))
    ((isPeriodicSmooth_poissonInvC hf).add (isPeriodicSmooth_poissonInvC hg)) fun k ↦ by
      rw [torusFourierCoeff_add (isPeriodicSmooth_poissonInvC hf).continuous
          (isPeriodicSmooth_poissonInvC hg).continuous,
        torusFourierCoeff_poissonInvC (hf.add hg), torusFourierCoeff_poissonInvC hf,
        torusFourierCoeff_poissonInvC hg, torusFourierCoeff_add hf.continuous hg.continuous]
      split_ifs <;> ring

theorem poissonInvC_sub {f g : Torus d → ℂ} (hf : IsPeriodicSmooth f) (hg : IsPeriodicSmooth g) :
    poissonInvC (f - g) = poissonInvC f - poissonInvC g :=
  eq_of_torusFourierCoeff_eq (isPeriodicSmooth_poissonInvC (hf.sub hg))
    ((isPeriodicSmooth_poissonInvC hf).sub (isPeriodicSmooth_poissonInvC hg)) fun k ↦ by
      rw [torusFourierCoeff_sub (isPeriodicSmooth_poissonInvC hf).continuous
          (isPeriodicSmooth_poissonInvC hg).continuous,
        torusFourierCoeff_poissonInvC (hf.sub hg), torusFourierCoeff_poissonInvC hf,
        torusFourierCoeff_poissonInvC hg, torusFourierCoeff_sub hf.continuous hg.continuous]
      split_ifs <;> ring

theorem poissonInvC_smul (c : ℂ) (f : Torus d → ℂ) :
    poissonInvC (c • f) = c • poissonInvC f := by
  ext x; rw [Pi.smul_apply, smul_eq_mul, poissonInvC_eq_tsum_poissonCoeff,
    poissonInvC_eq_tsum_poissonCoeff, ← tsum_mul_left]
  congr 1; funext k; unfold poissonCoeff; rw [torusFourierCoeff_smul]; split_ifs <;> ring

theorem poissonInvC_pDeriv (j : Fin d) {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) :
    poissonInvC (pDeriv j f) = pDeriv j (poissonInvC f) :=
  eq_of_torusFourierCoeff_eq (isPeriodicSmooth_poissonInvC (hf.pDeriv j))
    ((isPeriodicSmooth_poissonInvC hf).pDeriv j) fun k ↦ by
      rw [torusFourierCoeff_poissonInvC (hf.pDeriv j), torusFourierCoeff_pDeriv j hf,
        torusFourierCoeff_pDeriv j (isPeriodicSmooth_poissonInvC hf),
        torusFourierCoeff_poissonInvC hf]
      split_ifs <;> ring

theorem poissonInvC_oscExp {k : Fin d → ℤ} (hk : k ≠ 0) :
    poissonInvC (oscExp k) = -((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ • oscExp k :=
  eq_of_torusFourierCoeff_eq (isPeriodicSmooth_poissonInvC (isPeriodicSmooth_oscExp k))
    ((isPeriodicSmooth_oscExp k).smul _) fun m ↦ by
      rw [torusFourierCoeff_poissonInvC (isPeriodicSmooth_oscExp k), torusFourierCoeff_smul,
        torusFourierCoeff_oscExp]
      by_cases hmk : m = k
      · subst hmk; simp [hk]
      · simp [Pi.single_eq_of_ne hmk]

theorem poissonInvC_conj {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) (x : Torus d) :
    poissonInvC (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (poissonInvC f x) := by
  have hfc : IsPeriodicSmooth (fun y ↦ starRingEnd ℂ (f y)) :=
    hf.comp_smooth Complex.conjCLE.contDiff
  have huc : IsPeriodicSmooth (fun y ↦ starRingEnd ℂ (poissonInvC f y)) :=
    (isPeriodicSmooth_poissonInvC hf).comp_smooth Complex.conjCLE.contDiff
  refine congrFun (eq_of_torusFourierCoeff_eq (isPeriodicSmooth_poissonInvC hfc) huc fun k ↦ ?_) x
  rw [torusFourierCoeff_poissonInvC hfc k, torusFourierCoeff_conj, torusFourierCoeff_conj,
    torusFourierCoeff_poissonInvC hf (-k)]
  by_cases hk : k = 0
  · subst hk; simp
  · have hneg : ‖freqVec (-k)‖ = ‖freqVec k‖ := by
      rw [show freqVec (-k) = -freqVec k by ext i; simp [freqVec_apply], norm_neg]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr hk),
      hneg, map_mul, map_neg, map_inv₀, Complex.conj_ofReal]

private lemma isPeriodicSmooth_ofReal {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (fun y ↦ (f y : ℂ)) :=
  hf.comp_smooth Complex.ofRealCLM.contDiff

private lemma pDeriv_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (j : Fin d) {f : Torus d → E}
    (hf : Differentiable ℝ (lift f)) (x : Torus d) :
    pDeriv j (L ∘ f) x = L (pDeriv j f x) := by
  rw [pDeriv_apply, pDeriv_apply, show lift (L ∘ f) = L ∘ lift f by ext y; simp [lift_apply],
    (L.hasFDerivAt.comp (torusRepr x) (hf (torusRepr x)).hasFDerivAt).fderiv]; rfl

private lemma pLaplacian_ofReal {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) (x : Torus d) :
    pLaplacian (fun y ↦ (f y : ℂ)) x = ((pLaplacian f x : ℝ) : ℂ) := by
  simp only [pLaplacian_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show pDeriv j (fun y ↦ (f y : ℂ)) = Complex.ofRealCLM ∘ pDeriv j f from
      funext fun y ↦ pDeriv_clm Complex.ofRealCLM j hf.differentiable y]
  exact pDeriv_clm Complex.ofRealCLM j (hf.pDeriv j).differentiable x

private lemma torusAvg_ofReal {f : Torus d → ℝ} (hf : Continuous f) :
    torusAvg (fun y ↦ (f y : ℂ)) = ((torusAvg f : ℝ) : ℂ) := by
  rw [torusAvg_def, torusAvg_def, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  exact Complex.ofRealCLM.integral_comp_comm
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Real scalar periodic inverse Laplacian on `Torus d`, satisfying
`pLaplacian (poissonInv f) = f - torusAvg f`. -/
def poissonInv (f : Torus d → ℝ) (x : Torus d) : ℝ :=
  (poissonInvC (fun y ↦ (f y : ℂ)) x).re

theorem poissonInv_def (f : Torus d → ℝ) :
    poissonInv f = fun x ↦ (poissonInvC (fun y ↦ (f y : ℂ)) x).re := by rfl

@[simp] theorem poissonInv_apply (f : Torus d → ℝ) (x : Torus d) :
    poissonInv f x = (poissonInvC (fun y ↦ (f y : ℂ)) x).re := by rfl

theorem poissonInv_ofReal {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) (x : Torus d) :
    (poissonInv f x : ℂ) = poissonInvC (fun y ↦ (f y : ℂ)) x := by
  have hconj := poissonInvC_conj (isPeriodicSmooth_ofReal hf) x
  rw [show (fun y : Torus d ↦ starRingEnd ℂ (f y : ℂ)) = fun y ↦ (f y : ℂ) by
    ext y; exact Complex.conj_ofReal (f y)] at hconj
  apply Complex.ext
  · simp [poissonInv_apply]
  · have him := congrArg Complex.im hconj; simp only [Complex.conj_im] at him
    simp only [Complex.ofReal_im]; linarith

theorem poissonInv_re {f : Torus d → ℂ} (hf : IsPeriodicSmooth f) (x : Torus d) :
    poissonInv (fun y ↦ (f y).re) x = (poissonInvC f x).re := by
  have hfr : IsPeriodicSmooth (fun y ↦ (f y).re) := hf.comp_smooth Complex.reCLM.contDiff
  have hfi : IsPeriodicSmooth (fun y ↦ (f y).im) := hf.comp_smooth Complex.imCLM.contDiff
  have hdecomp : f = (fun y ↦ ((f y).re : ℂ)) + Complex.I • (fun y ↦ ((f y).im : ℂ)) := by
    ext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
  conv_rhs => rw [hdecomp]
  rw [poissonInvC_add (isPeriodicSmooth_ofReal hfr) ((isPeriodicSmooth_ofReal hfi).smul Complex.I),
    poissonInvC_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← poissonInv_ofReal hfr x, ← poissonInv_ofReal hfi x]; simp

theorem isPeriodicSmooth_poissonInv {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    IsPeriodicSmooth (poissonInv f) :=
  (isPeriodicSmooth_poissonInvC (isPeriodicSmooth_ofReal hf)).comp_smooth Complex.reCLM.contDiff

theorem torusAvg_poissonInv {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    torusAvg (poissonInv f) = 0 := by
  apply Complex.ofReal_injective
  rw [← torusAvg_ofReal (isPeriodicSmooth_poissonInv hf).continuous, Complex.ofReal_zero]
  simpa only [poissonInv_ofReal hf] using torusAvg_poissonInvC (isPeriodicSmooth_ofReal hf)

theorem integral_poissonInv {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    ∫ x : Torus d, poissonInv f x = 0 := by
  have h := torusAvg_poissonInv hf; rw [torusAvg_def] at h
  exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (by positivity))

theorem pLaplacian_poissonInv {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    pLaplacian (poissonInv f) = fun x ↦ f x - torusAvg f := by
  ext x; apply Complex.ofReal_injective
  rw [← pLaplacian_ofReal (isPeriodicSmooth_poissonInv hf) x,
    show (fun y ↦ (poissonInv f y : ℂ)) = poissonInvC (fun y ↦ (f y : ℂ)) from
      funext (poissonInv_ofReal hf),
    pLaplacian_poissonInvC (isPeriodicSmooth_ofReal hf), torusAvg_ofReal hf.continuous]; simp

theorem poissonInv_unique {u f : Torus d → ℝ} (hu : IsPeriodicSmooth u)
    (hLap : pLaplacian u = fun x ↦ f x - torusAvg f) (hAvg : torusAvg u = 0) :
    u = poissonInv f := by
  have hf : IsPeriodicSmooth f := by
    rw [show f = pLaplacian u + fun _ ↦ torusAvg f by
      ext x; rw [Pi.add_apply, congrFun hLap x]; ring]
    exact hu.pLaplacian.add (IsPeriodicSmooth.const _)
  have hC := poissonInvC_unique (isPeriodicSmooth_ofReal hu) (f := fun y ↦ (f y : ℂ))
    (by ext x; rw [pLaplacian_ofReal hu x, congrFun hLap x, torusAvg_ofReal hf.continuous]; simp)
    (by rw [torusAvg_ofReal hu.continuous, hAvg, Complex.ofReal_zero])
  ext x; exact Complex.ofReal_injective (by rw [congrFun hC x, poissonInv_ofReal hf x])

theorem poissonInv_const (c : ℝ) : poissonInv (fun _ : Torus d ↦ c) = 0 := by
  ext x; rw [poissonInv_apply, poissonInvC_const]; rfl

@[simp] theorem poissonInv_zero : poissonInv (0 : Torus d → ℝ) = 0 :=
  poissonInv_const 0

theorem poissonInv_add {f g : Torus d → ℝ} (hf : IsPeriodicSmooth f) (hg : IsPeriodicSmooth g) :
    poissonInv (f + g) = poissonInv f + poissonInv g := by
  ext x; simp only [poissonInv_apply, Pi.add_apply, Complex.ofReal_add]
  exact congrArg Complex.re
    (congrFun (poissonInvC_add (isPeriodicSmooth_ofReal hf) (isPeriodicSmooth_ofReal hg)) x)

theorem poissonInv_sub {f g : Torus d → ℝ} (hf : IsPeriodicSmooth f) (hg : IsPeriodicSmooth g) :
    poissonInv (f - g) = poissonInv f - poissonInv g := by
  ext x; simp only [poissonInv_apply, Pi.sub_apply, Complex.ofReal_sub]
  exact congrArg Complex.re
    (congrFun (poissonInvC_sub (isPeriodicSmooth_ofReal hf) (isPeriodicSmooth_ofReal hg)) x)

theorem poissonInv_neg (f : Torus d → ℝ) : poissonInv (-f) = -poissonInv f := by
  ext x; simp only [poissonInv_apply, Pi.neg_apply, Complex.ofReal_neg]
  rw [show (fun y : Torus d ↦ -(f y : ℂ)) = (-1 : ℂ) • (fun y ↦ (f y : ℂ)) by ext y; simp,
    poissonInvC_smul]; simp

theorem poissonInv_smul (c : ℝ) (f : Torus d → ℝ) : poissonInv (c • f) = c • poissonInv f := by
  ext x; simp only [poissonInv_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (fun y : Torus d ↦ (c : ℂ) * (f y : ℂ)) = (c : ℂ) • (fun y ↦ (f y : ℂ)) from rfl,
    poissonInvC_smul]; simp

theorem poissonInv_pDeriv (j : Fin d) {f : Torus d → ℝ} (hf : IsPeriodicSmooth f) :
    poissonInv (pDeriv j f) = pDeriv j (poissonInv f) := by
  ext x; apply Complex.ofReal_injective
  have hL : pDeriv j (fun y ↦ (f y : ℂ)) = fun y ↦ ((pDeriv j f y : ℝ) : ℂ) :=
    funext fun y ↦ pDeriv_clm Complex.ofRealCLM j hf.differentiable y
  have hR : pDeriv j (fun y ↦ (poissonInv f y : ℂ)) x = ((pDeriv j (poissonInv f) x : ℝ) : ℂ) :=
    pDeriv_clm Complex.ofRealCLM j (isPeriodicSmooth_poissonInv hf).differentiable x
  rw [poissonInv_ofReal (hf.pDeriv j) x, ← hL, poissonInvC_pDeriv j (isPeriodicSmooth_ofReal hf),
    ← hR, show (fun y ↦ (poissonInv f y : ℂ)) = poissonInvC (fun y ↦ (f y : ℂ)) from
      funext (poissonInv_ofReal hf)]

/-- Componentwise periodic inverse Laplacian on vector fields on `Torus d`. -/
def poissonInvVec (v : Torus d → EuclideanSpace ℝ (Fin d)) (x : Torus d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ poissonInv (fun y ↦ v y i) x)

theorem poissonInvVec_def (v : Torus d → EuclideanSpace ℝ (Fin d)) :
    poissonInvVec v = fun x ↦ WithLp.toLp 2 (fun i ↦ poissonInv (fun y ↦ v y i) x) := by rfl

@[simp] theorem poissonInvVec_apply (v : Torus d → EuclideanSpace ℝ (Fin d)) (x : Torus d)
    (i : Fin d) : poissonInvVec v x i = poissonInv (fun y ↦ v y i) x := by rfl

private lemma isPeriodicSmooth_coord {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodicSmooth v) (i : Fin d) : IsPeriodicSmooth (fun y ↦ v y i) :=
  hv.comp_smooth (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

theorem isPeriodicSmooth_poissonInvVec {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodicSmooth v) : IsPeriodicSmooth (poissonInvVec v) := by
  rw [isPeriodicSmooth_iff, show lift (poissonInvVec v) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ fun x i ↦ lift (poissonInv (fun y ↦ v y i)) x by
    ext x i; simp [lift_apply]]
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff).comp
    (contDiff_pi.mpr fun i ↦ (isPeriodicSmooth_iff _).mp
      (isPeriodicSmooth_poissonInv (isPeriodicSmooth_coord hv i)))

theorem torusAvg_poissonInvVec {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodicSmooth v) : torusAvg (poissonInvVec v) = 0 := by
  ext i
  change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (torusAvg (poissonInvVec v)) = 0
  rw [torusAvg_def, map_smul,
    ← (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      ((isPeriodicSmooth_poissonInvVec hv).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    show (fun x ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (poissonInvVec v x)) =
      poissonInv (fun y ↦ v y i) from rfl, ← torusAvg_def]
  exact torusAvg_poissonInv (isPeriodicSmooth_coord hv i)

theorem pLaplacian_poissonInvVec {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodicSmooth v) :
    pLaplacian (poissonInvVec v) = fun x ↦ v x - torusAvg v := by
  have hu := isPeriodicSmooth_poissonInvVec hv
  ext x i; rw [pLaplacian_apply, PiLp.sub_apply]
  have hsum : (∑ j : Fin d, pDeriv j (pDeriv j (poissonInvVec v)) x) i =
      pLaplacian (poissonInv (fun y ↦ v y i)) x := by
    rw [pLaplacian_apply]
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (∑ j : Fin d, pDeriv j (pDeriv j (poissonInvVec v)) x) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pDeriv_clm (EuclideanSpace.proj i) j (hu.pDeriv j).differentiable x]
    congr 1; ext y
    exact (pDeriv_clm (EuclideanSpace.proj i) j hu.differentiable y).symm
  have havg : torusAvg v i = torusAvg (fun y ↦ v y i) := by
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (torusAvg v) = _
    rw [torusAvg_def, torusAvg_def, map_smul,
      ← (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
        (hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]; rfl
  rw [hsum, havg]; exact congrFun (pLaplacian_poissonInv (isPeriodicSmooth_coord hv i)) x

theorem poissonInvVec_const (c : EuclideanSpace ℝ (Fin d)) :
    poissonInvVec (fun _ : Torus d ↦ c) = 0 := by
  ext x i; exact congrFun (poissonInv_const (c i)) x

theorem poissonInvVec_add {v w : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodicSmooth v) (hw : IsPeriodicSmooth w) :
    poissonInvVec (v + w) = poissonInvVec v + poissonInvVec w := by
  ext x i
  exact congrFun (poissonInv_add (isPeriodicSmooth_coord hv i) (isPeriodicSmooth_coord hw i)) x

theorem poissonInvVec_smul (c : ℝ) (v : Torus d → EuclideanSpace ℝ (Fin d)) :
    poissonInvVec (c • v) = c • poissonInvVec v := by
  ext x i; exact congrFun (poissonInv_smul c (fun y ↦ v y i)) x

theorem poissonInvVec_pDeriv (j : Fin d) {v : Torus d → EuclideanSpace ℝ (Fin d)}
    (hv : IsPeriodicSmooth v) :
    poissonInvVec (pDeriv j v) = pDeriv j (poissonInvVec v) := by
  ext x i
  rw [poissonInvVec_apply,
    show (pDeriv j (poissonInvVec v) x).ofLp i =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (pDeriv j (poissonInvVec v) x)
      from rfl,
    ← pDeriv_clm (EuclideanSpace.proj i) j (isPeriodicSmooth_poissonInvVec hv).differentiable x,
    show (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘ poissonInvVec v =
      poissonInv (fun y ↦ v y i) from rfl, ← poissonInv_pDeriv j (isPeriodicSmooth_coord hv i)]
  congr 1; ext y; exact (pDeriv_clm (EuclideanSpace.proj i) j hv.differentiable y).symm

/-! ### Parametric space-time smoothness of `poissonInv` on `Torus d × [a, b]` -/

private lemma hasFDerivWithinAt_tsum_convex {α E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {s : Set E} (hs : Convex ℝ s) {f : α → E → G} {f' : α → E → E →L[ℝ] G}
    {u : α → ℝ} (hu : Summable u)
    (hf : ∀ i, ∀ x ∈ s, HasFDerivWithinAt (f i) (f' i x) s x)
    (hf' : ∀ i, ∀ x ∈ s, ‖f' i x‖ ≤ u i)
    {x₀ : E} (hx₀ : x₀ ∈ s) (hf0 : Summable fun i ↦ f i x₀)
    (hsum : ∀ x ∈ s, Summable fun i ↦ f i x) :
    HasFDerivWithinAt (fun x ↦ ∑' i, f i x) (∑' i, f' i x₀) s x₀ := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ (norm_nonneg (f' i x₀)).trans (hf' i x₀ hx₀)
  have hsum' : Summable fun i ↦ f' i x₀ := Summable.of_norm_bounded hu fun i ↦ hf' i x₀ hx₀
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨S, hS⟩ : ∃ S : Finset α, ∑' i : {i // i ∉ S}, u i.val < c / 4 := by
    obtain ⟨S, hS⟩ := hu.vanishing (Metric.ball_mem_nhds (0 : ℝ) (show 0 < c / 8 by positivity))
    refine ⟨S, (Real.tsum_le_of_sum_le (fun i : {i // i ∉ S} ↦ hu_nn i.val) fun T ↦ ?_).trans_lt
      (by linarith : c / 8 < c / 4)⟩
    have hdisj : Disjoint (T.map ⟨Subtype.val, Subtype.val_injective⟩) S :=
      Finset.disjoint_left.mpr fun a ha ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha; exact b.property
    have hball := hS _ hdisj
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg
        (Finset.sum_nonneg fun a _ ↦ hu_nn a), Finset.sum_map] at hball
    exact hball.le
  have hS_o : ∀ᶠ x in 𝓝[s] x₀,
      ‖∑ i ∈ S, f i x - ∑ i ∈ S, f i x₀ - (∑ i ∈ S, f' i x₀) (x - x₀)‖ ≤ c / 2 * ‖x - x₀‖ :=
    (hasFDerivWithinAt_iff_isLittleO.mp
      (HasFDerivWithinAt.fun_sum (u := S) fun i _ ↦ hf i x₀ hx₀)).bound
      (show 0 < c / 2 by positivity)
  filter_upwards [self_mem_nhdsWithin, hS_o] with x hx hxS
  let R : α → G := fun i ↦ f i x - f i x₀ - f' i x₀ (x - x₀)
  have hR_sum : HasSum R ((∑' i, f i x) - (∑' i, f i x₀) - (∑' i, f' i x₀) (x - x₀)) :=
    ((hsum x hx).hasSum.sub hf0.hasSum).sub
      ((ContinuousLinearMap.apply ℝ G (x - x₀)).hasSum hsum'.hasSum)
  have hS_eq : ∑ i ∈ S, R i =
      (∑ i ∈ S, f i x) - (∑ i ∈ S, f i x₀) - (∑ i ∈ S, f' i x₀) (x - x₀) := by
    simp only [R, FunLike.coe_sum, Finset.sum_apply, Finset.sum_sub_distrib]
  have hR_le : ∀ i, ‖R i‖ ≤ 2 * u i * ‖x - x₀‖ := fun i ↦
    (norm_sub_le _ _).trans ((add_le_add
      (hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hf i) (hf' i) hx₀ hx)
      (((f' i x₀).le_opNorm (x - x₀)).trans
        (mul_le_mul_of_nonneg_right (hf' i x₀ hx₀) (norm_nonneg _)))).trans_eq (by ring))
  have htail_u : Summable (fun i : {i // i ∉ S} ↦ 2 * u i.val * ‖x - x₀‖) :=
    ((hu.subtype _).mul_left 2).mul_right ‖x - x₀‖
  have htail_n : Summable (fun i : {i // i ∉ S} ↦ ‖R i.val‖) :=
    htail_u.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ hR_le i.val
  have htail_le : ‖∑' i : {i // i ∉ S}, R i.val‖ ≤ c / 2 * ‖x - x₀‖ := by
    refine (norm_tsum_le_tsum_norm htail_n).trans ?_
    have h1 : ∑' i : {i // i ∉ S}, ‖R i.val‖ ≤ ∑' i : {i // i ∉ S}, 2 * u i.val * ‖x - x₀‖ :=
      htail_n.tsum_le_tsum (fun i ↦ hR_le i.val) htail_u
    have h2 : ∑' i : {i // i ∉ S}, 2 * u i.val * ‖x - x₀‖ =
        (2 * ∑' i : {i // i ∉ S}, u i.val) * ‖x - x₀‖ := by
      rw [tsum_mul_right, tsum_mul_left]
    have h3 : (2 * ∑' i : {i // i ∉ S}, u i.val) * ‖x - x₀‖ ≤ c / 2 * ‖x - x₀‖ := by
      gcongr; linarith
    exact h1.trans (h2 ▸ h3)
  have hsum_R := hR_sum.summable.sum_add_tsum_subtype_compl S
  have hdiff_eq : (∑' i, f i x) - (∑' i, f i x₀) - (∑' i, f' i x₀) (x - x₀) =
      ((∑ i ∈ S, f i x) - (∑ i ∈ S, f i x₀) - (∑ i ∈ S, f' i x₀) (x - x₀)) +
        ∑' i : {i // i ∉ S}, R i.val := by
    rw [← hR_sum.tsum_eq, ← hS_eq]; exact hsum_R.symm
  rw [hdiff_eq]
  exact (norm_add_le _ _).trans ((add_le_add hxS htail_le).trans_eq (by ring))

private lemma iteratedFDerivWithin_tsum_convex {α E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {s : Set E} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    {f : α → E → G} {v : ℕ → α → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s)
    (hv : ∀ k : ℕ, Summable (v k))
    (h'f : ∀ (k : ℕ) (i : α), ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (f i) s x‖ ≤ v k i)
    (k : ℕ) {x : E} (hx : x ∈ s) :
    iteratedFDerivWithin ℝ k (fun y ↦ ∑' i, f i y) s x =
      ∑' i, iteratedFDerivWithin ℝ k (f i) s x := by
  induction k generalizing x with
  | zero =>
    simp_rw [iteratedFDerivWithin_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    have hsum_k : ∀ y ∈ s, Summable fun i ↦ iteratedFDerivWithin ℝ k (f i) s y := fun y hy ↦
      Summable.of_norm_bounded (hv k) fun i ↦ h'f k i y hy
    have hfd := ((hasFDerivWithinAt_tsum_convex hs (hv (k + 1))
      (fun i y hy ↦ ((hf i).differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast WithTop.coe_lt_top k) hsu y hy).hasFDerivWithinAt)
      (fun i y hy ↦ by
        rw [← LinearIsometryEquiv.norm_map
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G).symm]
        simpa only [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply] using
          h'f (k + 1) i y hy)
      hx (hsum_k x hx) hsum_k).congr (fun _ hy ↦ ih hy) (ih hx)).fderivWithin (hsu x hx)
    simp_rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply]; rw [hfd]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G).symm
      |>.toContinuousLinearEquiv.map_tsum

private lemma contDiffOn_tsum_convex {α E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {s : Set E} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    {f : α → E → G} {v : ℕ → α → ℝ} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s)
    (hv : ∀ k : ℕ, Summable (v k))
    (h'f : ∀ (k : ℕ) (i : α), ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (f i) s x‖ ≤ v k i) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑' i, f i x) s := by
  rw [contDiffOn_iff_continuousOn_differentiableOn hsu]
  refine ⟨fun m _ ↦ (continuousOn_tsum
      (fun i ↦ (hf i).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hsu)
      (hv m) (fun i x hx ↦ h'f m i x hx)).congr fun x hx ↦
      iteratedFDerivWithin_tsum_convex hs hsu hf hv h'f m hx,
    fun m _ x hx ↦ ?_⟩
  have hsum_m : ∀ y ∈ s, Summable fun i ↦ iteratedFDerivWithin ℝ m (f i) s y := fun y hy ↦
    Summable.of_norm_bounded (hv m) fun i ↦ h'f m i y hy
  exact ((hasFDerivWithinAt_tsum_convex hs (hv (m + 1))
    (fun i y hy ↦ ((hf i).differentiableOn_iteratedFDerivWithin
      (by exact_mod_cast WithTop.coe_lt_top m) hsu y hy).hasFDerivWithinAt)
    (fun i y hy ↦ by
      rw [← LinearIsometryEquiv.norm_map
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) G).symm]
      simpa only [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply] using
        h'f (m + 1) i y hy)
    hx (hsum_m x hx) hsum_m).congr
    (fun _ hy ↦ iteratedFDerivWithin_tsum_convex hs hsu hf hv h'f m hy)
    (iteratedFDerivWithin_tsum_convex hs hsu hf hv h'f m hx)).differentiableWithinAt

private lemma contDiffOn_integral_torus_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x : Torus d, F x t) (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b,
        derivWithin (fun s ↦ ∫ x : Torus d, F x s) (Set.Icc a b) t =
          ∫ x : Torus d, derivWithin (fun s ↦ F x s) (Set.Icc a b) t := by
  let S : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 (2 * Real.pi)
  have hS_eq : {y : Fin d → ℝ | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)} = S := by
    ext y; simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi]
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have hCompS : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  let μS : Measure S := Measure.comap (Subtype.val : S → Fin d → ℝ) volume
  have hFinS : IsFiniteMeasure μS := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ (MeasurableEmbedding.subtypeVal hS_meas).measurableSet_image.mpr ht)
      volume MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    exact hS_comp.measure_lt_top⟩
  let ιS : S → EuclideanSpace ℝ (Fin d) := fun y ↦ WithLp.toLp 2 y.val
  have hιS : Continuous ιS :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp continuous_subtypeVal
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦ F (toTorus d p.2) p.1
  have hG : ContDiffOn ℝ ∞ G (Set.Icc a b ×ˢ Set.univ) :=
    hF.comp (ContDiff.contDiffOn (contDiff_snd.prodMk contDiff_fst))
      fun _ hp ↦ ⟨Set.mem_univ _, hp.1⟩
  have hIcc_eq : ∀ g : Torus d → ℂ, ∫ x : Torus d, g x =
      ∫ y : S, (1 : ℝ) • g (toTorus d (ιS y)) ∂μS := fun g ↦ by
    rw [integral_torus_eq_Icc, hS_eq, ← MeasureTheory.integral_subtype_comap hS_meas]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [ιS, toTorus_def])
  have hFun : (fun t ↦ ∫ x : Torus d, F x t) = fun t ↦ ∫ y : S, (1 : ℝ) • G (t, ιS y) ∂μS :=
    funext fun t ↦ hIcc_eq (fun x ↦ F x t)
  refine ⟨hFun ▸ (convex_Icc a b).contDiffOn_integral_smul_of_contDiffOn
      (integrable_const (μ := μS) (1 : ℝ)) hιS (uniqueDiffOn_Icc hab)
      ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) hG fun _ ht _ ↦ ⟨ht, Set.mem_univ _⟩,
    fun t ht ↦ ?_⟩
  have hfd := (convex_Icc a b).hasFDerivWithinAt_integral_smul_of_contDiffOn
    (integrable_const (μ := μS) (1 : ℝ)) hιS ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
    (hG.of_le (by exact_mod_cast le_top)) (fun _ hs _ ↦ ⟨hs, Set.mem_univ _⟩) ht
    (uniqueDiffOn_Icc hab t ht)
  rw [hFun, ← fderivWithin_derivWithin (f := fun s ↦ ∫ y : S, (1 : ℝ) • G (s, ιS y) ∂μS),
    hfd.fderivWithin (uniqueDiffOn_Icc hab t ht), hIcc_eq]
  have hcont : Continuous fun y : S ↦
      (1 : ℝ) • fderivWithin ℝ (fun s ↦ G (s, ιS y)) (Set.Icc a b) t := by
    have hEqD : (fun y : S ↦ (1 : ℝ) • fderivWithin ℝ (fun s ↦ G (s, ιS y)) (Set.Icc a b) t) =
        fun y : S ↦ (fderivWithin ℝ G (Set.Icc a b ×ˢ Set.univ) (t, ιS y)).comp
          (.inl ℝ ℝ (EuclideanSpace ℝ (Fin d))) := funext fun y ↦ by
      simp only [one_smul]
      exact (((hG.of_le (by exact_mod_cast le_top)).differentiableOn one_ne_zero _
        ⟨ht, Set.mem_univ _⟩).hasFDerivWithinAt.comp t
        (hasFDerivAt_prodMk_left t (ιS y)).hasFDerivWithinAt
        fun _ hs ↦ ⟨hs, Set.mem_univ _⟩).fderivWithin (uniqueDiffOn_Icc hab t ht)
    rw [hEqD]
    exact ((ContinuousLinearMap.precomp ℂ (.inl ℝ ℝ (EuclideanSpace ℝ (Fin d)))).continuous
      |>.comp_continuousOn ((hG.of_le (by exact_mod_cast le_top)).continuousOn_fderivWithin
        ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) le_rfl)).comp_continuous
      (continuous_const.prodMk hιS) fun _ ↦ ⟨ht, Set.mem_univ _⟩
  have happ := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).integral_comp_comm
    (hcont.integrable_of_hasCompactSupport (μ := μS) (HasCompactSupport.of_compactSpace _))
  change (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) _ = _
  rw [← happ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [G, derivWithin])

private lemma contDiffOn_torusFourierCoeff_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) (k : Fin d → ℤ) :
    ContDiffOn ℝ ∞ (fun t ↦ torusFourierCoeff (fun y ↦ F y t) k) (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b,
        derivWithin (fun s ↦ torusFourierCoeff (fun y ↦ F y s) k) (Set.Icc a b) t =
          torusFourierCoeff (fun y ↦ derivWithin (fun s ↦ F y s) (Set.Icc a b) t) k := by
  let H : Torus d → ℝ → ℂ := fun y s ↦ oscExp (-k) y * F y s
  have hH : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ H (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b) := by
    have hosc : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ oscExp (-k) (toTorus d q.1))
        (Set.univ ×ˢ Set.Icc a b) := by
      rw [show (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ oscExp (-k) (toTorus d q.1)) =
          lift (oscExp (-k)) ∘ Prod.fst by ext q; simp [lift_apply]]
      exact (((isPeriodicSmooth_iff _).mp
        (isPeriodicSmooth_oscExp (-k))).comp contDiff_fst).contDiffOn
    exact hosc.mul hF
  obtain ⟨hcd, hdw⟩ := contDiffOn_integral_torus_param hab hH
  have hEq : (fun s ↦ torusFourierCoeff (fun y ↦ F y s) k) =
      fun s ↦ ((2 * Real.pi) ^ d)⁻¹ • ∫ y : Torus d, H y s :=
    funext fun s ↦ by rw [torusFourierCoeff_eq_torusAvg_mul_oscExp, torusAvg_def]
  refine ⟨hEq ▸ hcd.const_smul _, fun t ht ↦ ?_⟩
  rw [hEq, derivWithin_fun_const_smul _ (hcd.differentiableOn (by simp) t ht), hdw t ht,
    torusFourierCoeff_eq_torusAvg_mul_oscExp, torusAvg_def]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := surjective_toTorus d y
  exact derivWithin_const_mul (oscExp (-k) (toTorus d z))
    ((hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hu ↦ ⟨Set.mem_univ _, hu⟩).differentiableOn (by simp) t ht)

private lemma contDiffOn_time_derivWithin {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      derivWithin (fun s ↦ F (toTorus d q.1) s) (Set.Icc a b) q.2) (Set.univ ×ˢ Set.Icc a b) := by
  have hsu : UniqueDiffOn ℝ (Set.univ ×ˢ Set.Icc a b : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  let G : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p ↦ F (toTorus d p.1) p.2
  have hEq : (Set.univ ×ˢ Set.Icc a b).EqOn
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        derivWithin (fun s ↦ F (toTorus d q.1) s) (Set.Icc a b) q.2)
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        fderivWithin ℝ G (Set.univ ×ˢ Set.Icc a b) q (0, 1)) := fun q hq ↦ by
    dsimp only
    have hdiff : HasFDerivWithinAt G (fderivWithin ℝ G (Set.univ ×ˢ Set.Icc a b) q)
        (Set.univ ×ˢ Set.Icc a b) (q.1, q.2) :=
      ((hF.of_le (by exact_mod_cast le_top)).differentiableOn one_ne_zero q hq).hasFDerivWithinAt
    have hfd := (hdiff.comp q.2 ((hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt
      (s := Set.Icc a b)) (fun s hs ↦ ⟨Set.mem_univ _, hs⟩)).fderivWithin
      (uniqueDiffOn_Icc hab q.2 hq.2)
    rw [show (fun s ↦ F (toTorus d q.1) s) = G ∘ Prod.mk q.1 from rfl,
      ← fderivWithin_derivWithin (f := G ∘ Prod.mk q.1), hfd]; rfl
  exact ((ContinuousLinearMap.apply ℝ ℂ ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))).contDiff
    |>.comp_contDiffOn (hF.fderivWithin hsu (by simp))).congr hEq

private lemma contDiffOn_space_pDeriv {a b : ℝ} (hab : a < b) (i : Fin d) {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      pDeriv i (fun y ↦ F y q.2) (toTorus d q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  have hsu : UniqueDiffOn ℝ (Set.univ ×ˢ Set.Icc a b : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  let G : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p ↦ F (toTorus d p.1) p.2
  have hEq : (Set.univ ×ˢ Set.Icc a b).EqOn
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ pDeriv i (fun y ↦ F y q.2) (toTorus d q.1))
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        fderivWithin ℝ G (Set.univ ×ˢ Set.Icc a b) q (EuclideanSpace.single i 1, 0)) :=
    fun q hq ↦ by
      dsimp only
      have h1 := congrFun (lift_pDeriv i (fun y ↦ F y q.2)) q.1; rw [lift_apply] at h1; rw [h1]
      have hdiff : HasFDerivWithinAt G (fderivWithin ℝ G (Set.univ ×ˢ Set.Icc a b) q)
          (Set.univ ×ˢ Set.Icc a b) (q.1, q.2) :=
        ((hF.of_le (by exact_mod_cast le_top)).differentiableOn one_ne_zero q hq).hasFDerivWithinAt
      have hlin : HasFDerivWithinAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, q.2))
          (.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) Set.univ q.1 :=
        (hasFDerivAt_prodMk_left q.1 q.2).hasFDerivWithinAt
      have hmap : Set.MapsTo (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, q.2)) Set.univ
          (Set.univ ×ˢ Set.Icc a b) := fun x _ ↦ ⟨Set.mem_univ x, hq.2⟩
      have hpart := hasFDerivWithinAt_univ.mp (hdiff.comp q.1 hlin hmap)
      rw [show lift (fun y ↦ F y q.2) = G ∘ (fun x ↦ (x, q.2)) from by ext x; simp [G, lift_apply],
        hpart.fderiv]; rfl
  exact ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).contDiff
    |>.comp_contDiffOn (hF.fderivWithin hsu (by simp))).congr hEq

private lemma exists_sup_bound_param {a b : ℝ} {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ∃ M ≥ 0, ∀ x : Torus d, ∀ t ∈ Set.Icc a b, ‖F x t‖ ≤ M := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm '' (Set.univ.pi fun _ ↦ Set.Icc 0 (2 * Real.pi))
  obtain ⟨M, hM⟩ := (((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).prod
      isCompact_Icc).exists_bound_of_continuousOn
    (hF.continuousOn.mono fun (q : EuclideanSpace ℝ (Fin d) × ℝ) (hq : q ∈ S ×ˢ Set.Icc a b) ↦
      ⟨Set.mem_univ _, hq.2⟩).norm
  refine ⟨max M 0, le_max_right _ _, fun x t ht ↦ ?_⟩
  have hxS : torusRepr x ∈ S := ⟨fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ),
    fun i _ ↦ by
      have hm := (AddCircle.equivIco (2 * Real.pi) 0 (x i)).property
      simp only [Set.mem_Ico, zero_add] at hm; exact ⟨hm.1, hm.2.le⟩,
    by ext i; simp [torusRepr_apply]⟩
  have hb := hM (torusRepr x, t) ⟨hxS, ht⟩
  rw [toTorus_torusRepr, Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact hb.trans (le_max_left _ _)

private lemma norm_iteratedDerivWithin_torusFourierCoeff_le {a b : ℝ} (hab : a < b)
    {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) (j N : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ k : Fin d → ℤ,
      ‖iteratedDerivWithin j (fun s ↦ torusFourierCoeff (fun y ↦ F y s) k) (Set.Icc a b) t‖ *
        ‖k‖ ^ N ≤ C := by
  induction j generalizing F with
  | zero =>
    suffices hN : ∀ (M : ℕ) (G : Torus d → ℝ → ℂ),
        ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2)
          (Set.univ ×ˢ Set.Icc a b) →
        ∃ C ≥ 0, ∀ t ∈ Set.Icc a b, ∀ k : Fin d → ℤ,
          ‖torusFourierCoeff (fun y ↦ G y t) k‖ * ‖k‖ ^ M ≤ C by
      obtain ⟨C, hC, h⟩ := hN N F hF
      exact ⟨C, hC, fun t ht k ↦ by simpa [iteratedDerivWithin_zero] using h t ht k⟩
    intro M; induction M with
    | zero =>
      intro G hG; obtain ⟨B, hB, hbound⟩ := exists_sup_bound_param hG
      refine ⟨B, hB, fun t ht k ↦ ?_⟩
      rw [pow_zero, mul_one, torusFourierCoeff_eq_torusAvg_mul_oscExp]
      exact norm_torusAvg_le fun x ↦ by rw [norm_mul, norm_oscExp, one_mul]; exact hbound x t ht
    | succ M ihM =>
      intro G hG
      choose C hC_nn hC using fun i : Fin d ↦
        ihM (fun y s ↦ pDeriv i (fun z ↦ G z s) y) (contDiffOn_space_pDeriv hab i hG)
      refine ⟨∑ i : Fin d, C i, Finset.sum_nonneg fun i _ ↦ hC_nn i, fun t ht k ↦ ?_⟩
      by_cases hk : k = 0
      · subst hk; simp only [norm_zero, zero_pow (Nat.succ_ne_zero M), mul_zero]
        exact Finset.sum_nonneg fun i _ ↦ hC_nn i
      · have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
          exact hk (funext fun i ↦ absurd (Finset.mem_univ i) (he ▸ Finset.notMem_empty i))
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖k i‖) hne
        have hkn : ‖k‖ = ‖k i₀‖ := le_antisymm
          ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ hi₀ i (Finset.mem_univ i))
          (norm_le_pi_norm k i₀)
        have hslice : IsPeriodicSmooth (fun y ↦ G y t) := by
          rw [isPeriodicSmooth_iff, show lift (fun y ↦ G y t) =
              (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (toTorus d q.1) q.2) ∘ fun x ↦ (x, t) by
            ext x; simp [lift_apply]]
          exact contDiffOn_univ.mp (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
            fun x _ ↦ ⟨Set.mem_univ _, ht⟩)
        have hnorm_pd : ‖torusFourierCoeff (pDeriv i₀ (fun y ↦ G y t)) k‖ =
            ‖k i₀‖ * ‖torusFourierCoeff (fun y ↦ G y t) k‖ := by
          rw [torusFourierCoeff_pDeriv i₀ hslice k, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_intCast, Int.norm_eq_abs]
        have hstep : ‖torusFourierCoeff (fun y ↦ G y t) k‖ * ‖k‖ ^ (M + 1) =
            ‖torusFourierCoeff (fun y ↦ pDeriv i₀ (fun z ↦ G z t) y) k‖ * ‖k‖ ^ M := by
          rw [pow_succ, hkn, show ‖torusFourierCoeff (fun y ↦ G y t) k‖ * (‖k i₀‖ ^ M * ‖k i₀‖) =
            (‖k i₀‖ * ‖torusFourierCoeff (fun y ↦ G y t) k‖) * ‖k i₀‖ ^ M by ring, ← hnorm_pd]
        rw [hstep]
        exact (hC i₀ t ht k).trans (Finset.single_le_sum (fun i _ ↦ hC_nn i) (Finset.mem_univ i₀))
  | succ j ih =>
    obtain ⟨C, hC, hbound⟩ := ih (F := fun y s ↦ derivWithin (fun u ↦ F y u) (Set.Icc a b) s)
      (contDiffOn_time_derivWithin hab hF)
    refine ⟨C, hC, fun t ht k ↦ ?_⟩
    rw [iteratedDerivWithin_succ',
      iteratedDerivWithin_congr
        (fun s hs ↦ (contDiffOn_torusFourierCoeff_param hab hF k).2 s hs) ht]
    exact hbound t ht k

private lemma norm_iteratedDerivWithin_poissonCoeff_le {a b : ℝ} (hab : a < b)
    {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) (j K : ℕ) :
    ∃ B ≥ 0, ∀ k : Fin d → ℤ, ∀ t ∈ Set.Icc a b,
      ‖iteratedFDerivWithin ℝ j (fun s ↦ poissonCoeff (fun y ↦ F y s) k) (Set.Icc a b) t‖ *
        (1 + ‖k‖) ^ K ≤ B := by
  obtain ⟨C₀, _, h0⟩ := norm_iteratedDerivWithin_torusFourierCoeff_le hab hF j 0
  obtain ⟨CK, _, hK⟩ := norm_iteratedDerivWithin_torusFourierCoeff_le hab hF j K
  refine ⟨2 ^ K * (C₀ + CK), by positivity, fun k t ht ↦ ?_⟩
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have hck_le : ‖iteratedDerivWithin j (fun s ↦ poissonCoeff (fun y ↦ F y s) k) (Set.Icc a b) t‖ ≤
      ‖iteratedDerivWithin j (fun s ↦ torusFourierCoeff (fun y ↦ F y s) k) (Set.Icc a b) t‖ := by
    unfold poissonCoeff; split_ifs with hk
    · rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
      change ‖(iteratedFDerivWithin ℝ j (0 : ℝ → ℂ) (Set.Icc a b) t) _‖ ≤ _; simp
    · rw [iteratedDerivWithin_const_mul ht (uniqueDiffOn_Icc hab) _
        (((contDiffOn_torusFourierCoeff_param hab hF k).1 t ht).of_le (by exact_mod_cast le_top)),
        norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (by nlinarith [one_le_norm_freqVec hk]))
  have hpow : (1 + ‖k‖) ^ K ≤ 2 ^ K * (1 + ‖k‖ ^ K) :=
    (add_pow_le zero_le_one (norm_nonneg k) K).trans (by
      rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le K 1])
  have h0' := h0 t ht k; rw [pow_zero, mul_one] at h0'
  set nC := ‖iteratedDerivWithin j (fun s ↦ torusFourierCoeff (fun y ↦ F y s) k) (Set.Icc a b) t‖
  calc _ ≤ nC * (2 ^ K * (1 + ‖k‖ ^ K)) := mul_le_mul hck_le hpow (by positivity) (norm_nonneg _)
    _ = 2 ^ K * (nC + nC * ‖k‖ ^ K) := by ring
    _ ≤ 2 ^ K * (C₀ + CK) := by gcongr; exact hK t ht k

private lemma contDiffOn_poissonCoeff_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) (k : Fin d → ℤ) :
    ContDiffOn ℝ ∞ (fun s ↦ poissonCoeff (fun y ↦ F y s) k) (Set.Icc a b) := by
  unfold poissonCoeff; split_ifs
  · exact contDiffOn_const
  · exact contDiffOn_const.mul (contDiffOn_torusFourierCoeff_param hab hF k).1

private lemma contDiffOn_poissonInvC_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      poissonInvC (fun y ↦ F y q.2) (toTorus d q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  have hsu : UniqueDiffOn ℝ (Set.univ ×ˢ Set.Icc a b : Set (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  let c : (Fin d → ℤ) → ℝ → ℂ := fun k t ↦ poissonCoeff (fun y ↦ F y t) k
  rw [show (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ poissonInvC (fun y ↦ F y q.2) (toTorus d q.1)) =
      fun q ↦ ∑' k : Fin d → ℤ, c k q.2 * lift (oscExp k) q.1 from funext fun q ↦ by
    rw [poissonInvC_eq_tsum_poissonCoeff]; congr 1; funext k; simp [c, lift_apply]]
  have hdec : ∀ m : ℕ, ∃ C ≥ 0, ∀ k : Fin d → ℤ, ∀ q ∈ (Set.univ ×ˢ Set.Icc a b),
      ‖iteratedFDerivWithin ℝ m (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        c k p.2 * lift (oscExp k) p.1) (Set.univ ×ˢ Set.Icc a b) q‖ ≤
        C * ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹ := fun m ↦ by
    let K := m + Fintype.card (Fin d) + 1
    choose B hB_nn hB using fun j : Fin (m + 1) ↦
      norm_iteratedDerivWithin_poissonCoeff_le hab hF j.val K
    let Mmax : ℝ := ∑ j : Fin (m + 1), B j
    have hMmax_nn : 0 ≤ Mmax := Finset.sum_nonneg fun j _ ↦ hB_nn j
    refine ⟨(2 ^ m : ℝ) * Mmax * (1 + Real.sqrt d) ^ m, by positivity, fun k q hq ↦ ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ c k p.2)
        (Set.univ ×ˢ Set.Icc a b) :=
      (contDiffOn_poissonCoeff_param hab hF k).comp contDiff_snd.contDiffOn
        fun _ (hp : _ ∈ Set.univ ×ˢ Set.Icc a b) ↦ hp.2
    have h2 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ lift (oscExp k) p.1)
        (Set.univ ×ˢ Set.Icc a b) :=
      (((isPeriodicSmooth_iff _).mp (isPeriodicSmooth_oscExp k)).comp contDiff_fst).contDiffOn
    have hfactor1 : ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ c k p.2) (Set.univ ×ˢ Set.Icc a b) q‖ ≤
        Mmax * ((1 + ‖k‖) ^ K)⁻¹ := fun i hi ↦ by
      have hpre : (⇑(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) ⁻¹' Set.Icc a b =
          (Set.univ ×ˢ Set.Icc a b : Set (EuclideanSpace ℝ (Fin d) × ℝ)) := by ext p; simp
      have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ)
        |>.iteratedFDerivWithin_comp_right (contDiffOn_poissonCoeff_param hab hF k)
        (uniqueDiffOn_Icc hab) (hpre ▸ hsu) hq.2 (i := i) (by exact_mod_cast le_top)
      rw [hpre] at hsnd
      have hnorm_le : ‖iteratedFDerivWithin ℝ i (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ c k p.2)
            (Set.univ ×ˢ Set.Icc a b) q‖ ≤
          ‖iteratedFDerivWithin ℝ i (c k) (Set.Icc a b) q.2‖ := by
        change ‖iteratedFDerivWithin ℝ i
          (c k ∘ ⇑(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ))
          (Set.univ ×ˢ Set.Icc a b) q‖ ≤ _
        rw [hsnd]
        refine ((iteratedFDerivWithin ℝ i (c k) (Set.Icc a b) q.2).norm_compContinuousLinearMap_le
          _).trans (mul_le_of_le_one_right (norm_nonneg _)
            ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one
                fun p ↦ by simpa using norm_snd_le p).trans_eq (by simp)))
      refine hnorm_le.trans ((?_: _ ≤ B ⟨i, Nat.lt_succ_of_le hi⟩ * ((1 + ‖k‖) ^ K)⁻¹).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hB_nn j) (Finset.mem_univ _)) (by positivity)))
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hB ⟨i, Nat.lt_succ_of_le hi⟩ k q.2 hq.2
    have hfactor2 : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ lift (oscExp k) p.1) (Set.univ ×ˢ Set.Icc a b) q‖ ≤
        (1 + Real.sqrt d) ^ m * (1 + ‖k‖) ^ m := fun j hj ↦ by
      change ‖iteratedFDerivWithin ℝ j (lift (oscExp k) ∘ Prod.fst)
        (Set.univ ×ˢ Set.Icc a b) q‖ ≤ _
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hsu
        ((((isPeriodicSmooth_iff _).mp
          (isPeriodicSmooth_oscExp k)).comp contDiff_fst).contDiffAt.of_le
          (by exact_mod_cast le_top)) hq]
      calc ‖iteratedFDeriv ℝ j (lift (oscExp k) ∘ Prod.fst) q‖
          = ‖iteratedFDeriv ℝ j (lift (oscExp k)) q.1‖ := Prod.norm_iteratedFDeriv_comp_fst q
        _ ≤ derivSeminorm j (oscExp k) :=
            norm_iteratedFDeriv_le_derivSeminorm ((isPeriodicSmooth_oscExp k).contDiff j) q.1
        _ ≤ ‖freqVec k‖ ^ j := derivSeminorm_oscExp_le k j
        _ ≤ ((1 + Real.sqrt d) * (1 + ‖k‖)) ^ j := pow_le_pow_left₀ (norm_nonneg _)
            (by nlinarith [norm_freqVec_le_sqrt_mul_norm k, Real.sqrt_nonneg d, norm_nonneg k]) j
        _ ≤ ((1 + Real.sqrt d) * (1 + ‖k‖)) ^ m :=
            pow_le_pow_right₀ (by nlinarith [Real.sqrt_nonneg d, norm_nonneg k]) hj
        _ = (1 + Real.sqrt d) ^ m * (1 + ‖k‖) ^ m := mul_pow _ _ _
    have hpow_inv : ((1 + ‖k‖) ^ K)⁻¹ * (1 + ‖k‖) ^ m =
        ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹ := by
      have hpos : (0 : ℝ) < 1 + ‖k‖ := by positivity
      rw [show K = m + (Fintype.card (Fin d) + 1) by omega, pow_add, mul_inv]; field_simp [hpos.ne']
    set R : ℝ := (Mmax * ((1 + ‖k‖) ^ K)⁻¹) * ((1 + Real.sqrt d) ^ m * (1 + ‖k‖) ^ m)
    refine (norm_iteratedFDerivWithin_mul_le h1 h2 hsu hq (n := m) (by exact_mod_cast le_top)).trans
      ?_
    calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun p ↦ c k p.2) (Set.univ ×ˢ Set.Icc a b) q‖ *
            ‖iteratedFDerivWithin ℝ (m - i) (fun p ↦ lift (oscExp k) p.1)
              (Set.univ ×ˢ Set.Icc a b) q‖
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * R := Finset.sum_le_sum fun i hi ↦ by
          have him := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [show (m.choose i : ℝ) * R = ((m.choose i : ℝ) * (Mmax * ((1 + ‖k‖) ^ K)⁻¹)) *
            ((1 + Real.sqrt d) ^ m * (1 + ‖k‖) ^ m) by simp only [R]; ring]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hfactor1 i him) (Nat.cast_nonneg _))
            (hfactor2 (m - i) (Nat.sub_le m i)) (norm_nonneg _) (by positivity)
      _ = (2 ^ m : ℝ) * R := by
          rw [← Finset.sum_mul, show ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 ^ m : ℝ) by
            exact_mod_cast Nat.sum_range_choose m]
      _ = (2 ^ m : ℝ) * Mmax * (1 + Real.sqrt d) ^ m *
            ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹ := by
          rw [← hpow_inv]; simp only [R]; ring
  choose C _ hC using hdec
  exact contDiffOn_tsum_convex (convex_univ.prod (convex_Icc a b)) hsu
    (fun k ↦ ((contDiffOn_poissonCoeff_param hab hF k).comp contDiff_snd.contDiffOn
      fun _ (hq : _ ∈ Set.univ ×ˢ Set.Icc a b) ↦ hq.2).mul
      ((((isPeriodicSmooth_iff _).mp (isPeriodicSmooth_oscExp k)).comp contDiff_fst).contDiffOn))
    (fun m ↦
      (TauCeti.summable_pi_int_one_add_norm_pow_inv (Nat.lt_succ_self _)).mul_left (C m)) hC

/-- Smoothness on `Torus d × [a, b]` is preserved by the periodic Poisson inverse `poissonInv`. -/
theorem contDiffOn_poissonInv_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      poissonInv (fun y ↦ F y q.2) (toTorus d q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  let Fc : Torus d → ℝ → ℂ := fun y s ↦ (F y s : ℂ)
  have hFc : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ Fc (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b) := Complex.ofRealCLM.contDiff.comp_contDiffOn hF
  exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_poissonInvC_param hab hFc)

/-- Time differentiation commutes with `poissonInv` on `Torus d × [a, b]`. -/
theorem derivWithin_poissonInv_param {a b : ℝ} (hab : a < b) {F : Torus d → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b))
    (x : Torus d) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun s ↦ poissonInv (fun y ↦ F y s) x) (Set.Icc a b) t =
      poissonInv (fun y ↦ derivWithin (fun s ↦ F y s) (Set.Icc a b) t) x := by
  let Fc : Torus d → ℝ → ℂ := fun y s ↦ (F y s : ℂ)
  have hFc : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ Fc (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b) := Complex.ofRealCLM.contDiff.comp_contDiffOn hF
  let g : (Fin d → ℤ) → ℝ → ℂ := fun k s ↦ poissonCoeff (fun y ↦ Fc y s) k * oscExp k x
  have hdec : ∀ m : ℕ, ∃ C ≥ 0, ∀ k : Fin d → ℤ, ∀ s ∈ Set.Icc a b,
      ‖iteratedFDerivWithin ℝ m (g k) (Set.Icc a b) s‖ ≤
        C * ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹ := fun m ↦ by
    obtain ⟨B, hB, hbd⟩ :=
      norm_iteratedDerivWithin_poissonCoeff_le hab hFc m (Fintype.card (Fin d) + 1)
    refine ⟨B, hB, fun k s hs ↦ ?_⟩
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      show g k = fun u ↦ oscExp k x * poissonCoeff (fun y ↦ Fc y u) k by ext u; simp [g, mul_comm],
      iteratedDerivWithin_const_mul hs (uniqueDiffOn_Icc hab) _
        ((contDiffOn_poissonCoeff_param hab hFc k s hs).of_le (by exact_mod_cast le_top)),
      norm_mul, norm_oscExp, one_mul, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hbd k s hs
  choose C _ hC using hdec
  have hit1 := iteratedFDerivWithin_tsum_convex (convex_Icc a b) (uniqueDiffOn_Icc hab)
    (fun k ↦ (contDiffOn_poissonCoeff_param hab hFc k).mul contDiffOn_const)
    (fun m ↦
      (TauCeti.summable_pi_int_one_add_norm_pow_inv (Nat.lt_succ_self _)).mul_left (C m)) hC 1 ht
  have hsum1 : Summable fun k : Fin d → ℤ ↦ iteratedFDerivWithin ℝ 1 (g k) (Set.Icc a b) t :=
    Summable.of_norm_bounded
      ((TauCeti.summable_pi_int_one_add_norm_pow_inv (Nat.lt_succ_self _)).mul_left (C 1))
      fun k ↦ hC 1 k t ht
  have hdw_C : derivWithin (fun s ↦ poissonInvC (fun y ↦ Fc y s) x) (Set.Icc a b) t =
      ∑' k : Fin d → ℤ, derivWithin (g k) (Set.Icc a b) t := by
    rw [show derivWithin (fun s ↦ poissonInvC (fun y ↦ Fc y s) x) (Set.Icc a b) t =
        iteratedDerivWithin 1 (fun s ↦ ∑' k, g k s) (Set.Icc a b) t by
      rw [iteratedDerivWithin_one]
      exact derivWithin_congr (fun s _ ↦ poissonInvC_eq_tsum_poissonCoeff _ x)
        (poissonInvC_eq_tsum_poissonCoeff _ x),
      iteratedDerivWithin_eq_iteratedFDerivWithin, hit1]
    have heval :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℂ (fun _ ↦ (1 : ℝ))).map_tsum hsum1
    refine heval.trans (congrArg tsum (funext fun k ↦ ?_))
    change iteratedFDerivWithin ℝ 1 (g k) (Set.Icc a b) t (fun _ ↦ 1) =
      derivWithin (g k) (Set.Icc a b) t
    rw [← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_one]
  have hFc_dw : ∀ y : Torus d, derivWithin (fun u ↦ Fc y u) (Set.Icc a b) t =
      ((derivWithin (fun u ↦ F y u) (Set.Icc a b) t : ℝ) : ℂ) := fun y ↦ by
    obtain ⟨z, rfl⟩ := surjective_toTorus d y
    have hd : DifferentiableWithinAt ℝ (fun u ↦ F (toTorus d z) u) (Set.Icc a b) t :=
      (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun u hu ↦ ⟨Set.mem_univ _, hu⟩).differentiableOn (by simp) t ht
    simpa only [Function.comp_def, fderivWithin_derivWithin, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply] using congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1)
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt t hd.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Icc hab t ht))
  have hre_dw : derivWithin (fun s ↦ poissonInv (fun y ↦ F y s) x) (Set.Icc a b) t =
      (derivWithin (fun s ↦ poissonInvC (fun y ↦ Fc y s) x) (Set.Icc a b) t).re := by
    obtain ⟨z, rfl⟩ := surjective_toTorus d x
    have hdiff : DifferentiableWithinAt ℝ (fun s ↦ poissonInvC (fun y ↦ Fc y s) (toTorus d z))
        (Set.Icc a b) t :=
      ((contDiffOn_poissonInvC_param hab hFc).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun u hu ↦ ⟨Set.mem_univ _, hu⟩).differentiableOn (by simp) t ht
    simpa only [Function.comp_def, poissonInv_apply, fderivWithin_derivWithin,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt t hdiff.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Icc hab t ht))
  rw [hre_dw, hdw_C, poissonInv_apply, poissonInvC_eq_tsum_poissonCoeff]
  congr 1; congr 1; funext k; simp only [g, poissonCoeff]; split_ifs with hk
  · simp
  · rw [show (fun s ↦ (-((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * torusFourierCoeff (fun y ↦ Fc y s) k) *
          oscExp k x) = fun s ↦ (-((‖freqVec k‖ ^ 2 : ℝ) : ℂ)⁻¹ * oscExp k x) *
          torusFourierCoeff (fun y ↦ Fc y s) k by ext s; ring,
      derivWithin_const_mul _ ((contDiffOn_torusFourierCoeff_param hab hFc k).1.differentiableOn
        (by simp) t ht), (contDiffOn_torusFourierCoeff_param hab hFc k).2 t ht,
      show (fun y ↦ derivWithin (fun s ↦ Fc y s) (Set.Icc a b) t) =
        fun y ↦ ((derivWithin (fun s ↦ F y s) (Set.Icc a b) t : ℝ) : ℂ) from funext hFc_dw]; ring


/-- Smoothness on `Torus d × [a, b]` is preserved by the componentwise periodic Poisson inverse
`poissonInvVec`. -/
theorem contDiffOn_poissonInvVec_param {a b : ℝ} (hab : a < b)
    {F : Torus d → ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      poissonInvVec (fun y ↦ F y q.2) (toTorus d q.1)) (Set.univ ×ˢ Set.Icc a b) := by
  have hcomp : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        poissonInvVec (fun y ↦ F y q.2) (toTorus d q.1)) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘
        fun q i ↦ poissonInv (fun y ↦ F y q.2 i) (toTorus d q.1) := by
    ext q i; simp [poissonInvVec_apply]
  rw [hcomp]
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff).comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_poissonInv_param hab (F := fun y s ↦ F y s i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp_contDiffOn hF))

/-- Time differentiation commutes with `poissonInvVec` on `Torus d × [a, b]`. -/
theorem derivWithin_poissonInvVec_param {a b : ℝ} (hab : a < b)
    {F : Torus d → ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2)
      (Set.univ ×ˢ Set.Icc a b))
    (x : Torus d) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivWithin (fun s ↦ poissonInvVec (fun y ↦ F y s) x) (Set.Icc a b) t =
      poissonInvVec (fun y ↦ derivWithin (fun s ↦ F y s) (Set.Icc a b) t) x := by
  ext i
  obtain ⟨z, rfl⟩ := surjective_toTorus d x
  have hcoord : ∀ j : Fin d, ContDiffOn ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ F (toTorus d q.1) q.2 j)
      (Set.univ ×ˢ Set.Icc a b) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp_contDiffOn hF
  have hdiff_u : DifferentiableWithinAt ℝ
      (fun s ↦ poissonInvVec (fun y ↦ F y s) (toTorus d z)) (Set.Icc a b) t :=
    ((contDiffOn_poissonInvVec_param hab hF).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hs ↦ ⟨Set.mem_univ _, hs⟩).differentiableOn (by simp) t ht
  have hproj_u : (derivWithin (fun s ↦ poissonInvVec (fun y ↦ F y s) (toTorus d z))
        (Set.Icc a b) t) i =
      derivWithin (fun s ↦ poissonInv (fun y ↦ F y s i) (toTorus d z)) (Set.Icc a b) t := by
    let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((P.hasFDerivAt.comp_hasFDerivWithinAt t hdiff_u.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Icc hab t ht)).symm
    simpa only [P, Function.comp_def, fderivWithin_derivWithin, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, poissonInvVec_apply] using h
  have hproj_F : ∀ y : Torus d,
      (derivWithin (fun s ↦ F y s) (Set.Icc a b) t) i =
        derivWithin (fun s ↦ F y s i) (Set.Icc a b) t := fun y ↦ by
    obtain ⟨w, rfl⟩ := surjective_toTorus d y
    have hdiff_F : DifferentiableWithinAt ℝ (fun s ↦ F (toTorus d w) s) (Set.Icc a b) t :=
      (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ hs ↦ ⟨Set.mem_univ _, hs⟩).differentiableOn (by simp) t ht
    let P : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((P.hasFDerivAt.comp_hasFDerivWithinAt t hdiff_F.hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_Icc hab t ht)).symm
    simpa only [P, Function.comp_def, fderivWithin_derivWithin, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply] using h
  rw [poissonInvVec_apply, hproj_u, derivWithin_poissonInv_param hab (hcoord i) (toTorus d z) ht]
  congr 1; exact (funext hproj_F).symm

end FourierAndPoisson

end PeriodicPDE
