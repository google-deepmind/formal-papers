module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.Controllability.Steering
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Matrix.DotProduct

/-!
# Continuous-Time Linear Variation of Constants and Weighted Controllability Gramians

This module develops continuous-time linear ODE variation of constants and weighted continuous-time
controllability Gramians over $\mathbb{R}$ for finite-dimensional state and input spaces:

1. **Continuous-time linear variation of constants**: the Duhamel / variation-of-constants formula
   `Matrix.linearVariationOfConstants`, matrix-exponential vector derivatives
   `Matrix.hasDerivAt_exp_smul_mulVec` and `Matrix.hasDerivAt_exp_smul_mulVec_right`, continuity on
   compact intervals for merely `IntervalIntegrable` forcing, integral-equation verification
   `Matrix.integralEq_linearVariationOfConstants` via Fubini's theorem, uniqueness for integral and
   differential solutions (`Matrix.eq_linearVariationOfConstants_of_integralEq` and
   `Matrix.eq_linearVariationOfConstants_of_hasDerivAt`) via iterated Picard norm bounds, and
   homogeneous corollaries.
2. **Weighted continuous-time controllability Gramians**: the weighted Gramian
   `Matrix.weightedControllabilityGramian` on `[a, b]` with scalar weight `S : ℝ → ℝ`,
   unconditional symmetry via the `L2Operator` transpose linear isometry, the exact quadratic-form
   integral identity `Matrix.dotProduct_weightedControllabilityGramian_mulVec`, positive
   semidefiniteness for nonnegative continuous weights, and the full Kalman controllability
   characterization `Matrix.isControllable_iff_posDef_weightedControllabilityGramian` (together
   with invertibility `Matrix.isUnit_weightedControllabilityGramian_of_isControllable`).
3. **Concrete `Fin 2` separation witness**:
   `Matrix.exists_posDef_and_not_posDef_weightedControllabilityGramian_fin_two` exhibiting both a
   controllable pair with positive definite continuous Gramian and an uncontrollable pair whose
   continuous Gramian fails to be positive definite.
4. **Nilpotent exponential annihilation**: for $A^k = 0$,
   `Matrix.one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero` and
   `Matrix.exp_smul_mul_one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero`.

## Main declarations

- `Matrix.linearVariationOfConstants`, `Matrix.linearVariationOfConstants_def`,
  `Matrix.linearVariationOfConstants_self`, `Matrix.hasDerivAt_exp_smul_mulVec`,
  `Matrix.hasDerivAt_exp_smul_mulVec_right`, `Matrix.continuousOn_linearVariationOfConstants`,
  `Matrix.integralEq_linearVariationOfConstants`,
  `Matrix.eq_linearVariationOfConstants_of_integralEq`,
  `Matrix.eq_linearVariationOfConstants_of_hasDerivAt`,
  `Matrix.eq_exp_smul_mulVec_of_integralEq_zero`,
  `Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero`.
- `Matrix.weightedControllabilityGramian`, `Matrix.weightedControllabilityGramian_def`,
  `Matrix.weightedControllabilityGramian_self`, `Matrix.transpose_weightedControllabilityGramian`,
  `Matrix.isSymm_weightedControllabilityGramian`,
  `Matrix.dotProduct_weightedControllabilityGramian_mulVec`,
  `Matrix.posSemidef_weightedControllabilityGramian`,
  `Matrix.posDef_weightedControllabilityGramian_of_isControllable`,
  `Matrix.isControllable_of_posDef_weightedControllabilityGramian`,
  `Matrix.isControllable_iff_posDef_weightedControllabilityGramian`,
  `Matrix.isUnit_weightedControllabilityGramian_of_isControllable`.
- `Matrix.exists_posDef_and_not_posDef_weightedControllabilityGramian_fin_two`.
- `Matrix.one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero`,
  `Matrix.exp_smul_mul_one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero`.

## References

* Getachew K Befekadu, *On a connection between the reliability of multi-channel systems and the
  notion of controlled-invariance entropy*, arXiv:1302.2386 (2013) (source licensed under CC BY
  3.0).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### Continuous-time linear ODE variation of constants -/

section LinearVariationOfConstants
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-time linear ODE variation-of-constants (Duhamel) formula
$x(t) = e^{(t - a) A} x_0 + \int_a^t e^{(t - s) A} f(s)\,ds$. -/
noncomputable def linearVariationOfConstants (A : Matrix n n ℝ) (f : ℝ → n → ℝ) (a : ℝ)
    (x₀ : n → ℝ) (t : ℝ) : n → ℝ :=
  NormedSpace.exp ((t - a) • A) *ᵥ x₀ +
    ∫ s in a..t, NormedSpace.exp ((t - s) • A) *ᵥ f s

/-- Defining integral formula for `Matrix.linearVariationOfConstants`. -/
theorem linearVariationOfConstants_def (A : Matrix n n ℝ) (f : ℝ → n → ℝ) (a : ℝ) (x₀ : n → ℝ)
    (t : ℝ) :
    linearVariationOfConstants A f a x₀ t =
      NormedSpace.exp ((t - a) • A) *ᵥ x₀ +
        ∫ s in a..t, NormedSpace.exp ((t - s) • A) *ᵥ f s := rfl

/-- At the initial time $t = a$, `Matrix.linearVariationOfConstants` returns the initial state
$x_0$. -/
@[simp, grind =]
lemma linearVariationOfConstants_self (A : Matrix n n ℝ) (f : ℝ → n → ℝ) (a : ℝ) (x₀ : n → ℝ) :
    linearVariationOfConstants A f a x₀ a = x₀ := by
  simp [linearVariationOfConstants]

/-- Under identically zero forcing $f = 0$, `Matrix.linearVariationOfConstants` reduces to the
homogeneous flow $e^{(t - a) A} x_0$. -/
@[simp, grind =]
lemma linearVariationOfConstants_zero_forcing (A : Matrix n n ℝ) (a : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    linearVariationOfConstants A 0 a x₀ t = NormedSpace.exp ((t - a) • A) *ᵥ x₀ := by
  simp [linearVariationOfConstants]

private lemma exp_smul_add_mul (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_sub_mul (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s - t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp ((-t) • A) := by
  rw [sub_eq_add_neg, exp_smul_add_mul]

private lemma exp_smul_mul_exp_neg_smul (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_smul_add_mul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma continuous_exp_smul (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private noncomputable def evalMulVecCLM (v : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  (LinearMap.mk₂ ℝ (fun (M : Matrix n n ℝ) (w : n → ℝ) ↦ M *ᵥ w)
    (fun _ _ _ ↦ add_mulVec _ _ _) (fun _ _ _ ↦ smul_mulVec _ _ _)
    (fun _ _ _ ↦ mulVec_add _ _ _) (fun _ _ _ ↦ mulVec_smul _ _ _)).flip v |>.toContinuousLinearMap

omit [DecidableEq n] in
private lemma continuous_mulVec_uncurry :
    Continuous fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1 *ᵥ p.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun p : Matrix n n ℝ × (n → ℝ) ↦ ∑ j : n, p.1 i j * p.2 j
  fun_prop

/-- Left-factor derivative of the matrix-exponential vector flow:
$\frac{d}{dt}(e^{t A} v) = (A e^{t A}) v$. -/
theorem hasDerivAt_exp_smul_mulVec (A : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
      ((A * NormedSpace.exp (t • A)) *ᵥ v) t := by
  simpa [Function.comp_def, evalMulVecCLM] using
    (evalMulVecCLM v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

/-- Right-factor derivative of the matrix-exponential vector flow:
$\frac{d}{dt}(e^{t A} v) = (e^{t A} A) v$. -/
theorem hasDerivAt_exp_smul_mulVec_right (A : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
      ((NormedSpace.exp (t • A) * A) *ᵥ v) t := by
  simpa [Function.comp_def, evalMulVecCLM] using
    (evalMulVecCLM v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

omit [DecidableEq n] in
private lemma intervalIntegrable_continuousOn_mulVec {M : ℝ → Matrix n n ℝ} {f : ℝ → n → ℝ}
    {a b : ℝ} (hM : ContinuousOn M (Set.uIcc a b)) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ M s *ᵥ f s) volume a b := by
  classical
  have heq : (fun s ↦ M s *ᵥ f s) =
      ∑ i : n, ∑ j : n, fun s ↦ M s i j • Pi.single i (f s j) := by
    ext s i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ M s i j) (Set.uIcc a b) :=
    ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i))
      |>.comp_continuousOn hM
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hfij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i (f s j)) volume a b :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hfij.continuousOn_smul hMij

private lemma intervalIntegrable_exp_neg_mulVec (A : Matrix n n ℝ) {f : ℝ → n → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s) volume a b := by
  refine intervalIntegrable_continuousOn_mulVec ?_ hf
  exact ((continuous_exp_smul A).comp continuous_neg).continuousOn

private lemma linearVariationOfConstants_eq_exp_mulVec_add_integral (A : Matrix n n ℝ)
    {f : ℝ → n → ℝ} {a b t : ℝ} (x₀ : n → ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (ht : t ∈ Set.Icc a b) :
    linearVariationOfConstants A f a x₀ t =
      NormedSpace.exp (t • A) *ᵥ
        (NormedSpace.exp ((-a) • A) *ᵥ x₀ +
          ∫ s in a..t, NormedSpace.exp ((-s) • A) *ᵥ f s) := by
  have hg : IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s) volume a t :=
    (intervalIntegrable_exp_neg_mulVec A hf).mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hcomm : (∫ s in a..t, NormedSpace.exp (t • A) *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ f s)) =
      NormedSpace.exp (t • A) *ᵥ (∫ s in a..t, NormedSpace.exp ((-s) • A) *ᵥ f s) :=
    (NormedSpace.exp (t • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hg
  rw [linearVariationOfConstants_def, mulVec_add, mulVec_mulVec, ← exp_smul_sub_mul, ← hcomm]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [mulVec_mulVec, exp_smul_sub_mul]

/-- Continuity of `Matrix.linearVariationOfConstants` on `[a, b]` whenever $a \le b$ and the
forcing function $f$ is interval integrable on $a..b$. -/
theorem continuousOn_linearVariationOfConstants (A : Matrix n n ℝ) {f : ℝ → n → ℝ} {a b : ℝ}
    (x₀ : n → ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (linearVariationOfConstants A f a x₀) (Set.Icc a b) := by
  set g : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s
  have hg : IntervalIntegrable g volume a b := intervalIntegrable_exp_neg_mulVec A hf
  have hg_on : IntegrableOn g (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hg_on
  have hG : ContinuousOn (fun t ↦ NormedSpace.exp ((-a) • A) *ᵥ x₀ +
      ∫ s in a..t, g s) (Set.Icc a b) :=
    continuousOn_const.add hprim
  have hprod : ContinuousOn (fun t ↦ NormedSpace.exp (t • A) *ᵥ
      (NormedSpace.exp ((-a) • A) *ᵥ x₀ + ∫ s in a..t, g s))
      (Set.Icc a b) :=
    continuous_mulVec_uncurry.comp_continuousOn ((continuous_exp_smul A).continuousOn.prodMk hG)
  exact hprod.congr fun t ht ↦
    linearVariationOfConstants_eq_exp_mulVec_add_integral A x₀ hab hf ht

private lemma integralEq_forced_part (A : Matrix n n ℝ) {f : ℝ → n → ℝ} {a t : ℝ}
    (hat : a ≤ t) (hft : IntervalIntegrable f volume a t) :
    ∫ s in a..t, A *ᵥ (∫ u in a..s, NormedSpace.exp ((s - u) • A) *ᵥ f u) =
      (∫ u in a..t, NormedSpace.exp ((t - u) • A) *ᵥ f u) - ∫ u in a..t, f u := by
  set g : ℝ → n → ℝ := fun u ↦ NormedSpace.exp ((-u) • A) *ᵥ f u
  have hgt : IntervalIntegrable g volume a t := intervalIntegrable_exp_neg_mulVec A hft
  let μ := volume.restrict (Set.Ioc a t)
  let K : ℝ → ℝ → n → ℝ := fun s u ↦
    if u ≤ s then (A * NormedSpace.exp (s • A)) *ᵥ g u else 0
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hg_intOn : Integrable g μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hgt
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hM_cont : Continuous fun s : ℝ ↦ A * NormedSpace.exp (s • A) :=
      continuous_const.mul (continuous_exp_smul A)
    let φ : Matrix n n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
      { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
        map_add' := fun M₁ M₂ ↦ by ext v i; simp
        map_smul' := fun c M ↦ by ext v i; simp }
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun s : ℝ ↦ φ (A * NormedSpace.exp (s • A)))
      ((φ.continuous_of_finiteDimensional.comp hM_cont).continuousOn)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ max C 0 * ‖g p.2‖) (μ.prod μ) :=
      (integrable_const (max C 0)).mul_prod hg_intOn.norm
    have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
      have hbase : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (A * NormedSpace.exp (p.1 • A)) *ᵥ g p.2) (μ.prod μ) :=
        continuous_mulVec_uncurry.comp_aestronglyMeasurable
          ((hM_cont.comp continuous_fst).aestronglyMeasurable.prodMk
            (hg_intOn.aestronglyMeasurable.comp_snd))
      exact hbase.indicator hmeas_set
    refine hdom.mono' hK_meas ?_
    have hfst : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Set.Ioc a t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hfst] with p hp
    by_cases hle : p.2 ≤ p.1
    · simp only [Function.uncurry, K, hle, ↓reduceIte]
      have hbound := (φ (A * NormedSpace.exp (p.1 • A))).le_opNorm (g p.2)
      have hC1 : ‖φ (A * NormedSpace.exp (p.1 • A))‖ ≤ max C 0 :=
        (hC p.1 (Set.Ioc_subset_Icc_self hp)).trans (le_max_left C 0)
      exact hbound.trans (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
    · simp only [Function.uncurry, K, hle, ↓reduceIte, norm_zero]
      exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ s, (∫ u, K s u ∂μ) ∂μ) =
      ∫ s in a..t, A *ᵥ (∫ u in a..s, NormedSpace.exp ((s - u) • A) *ᵥ f u) := by
    rw [intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinner : (∫ u, K s u ∂μ) =
        ∫ u in Set.Ioc a s, (A * NormedSpace.exp (s • A)) *ᵥ g u := by
      have hI : Set.Iic s ∩ Set.Ioc a t = Set.Ioc a s := Set.Iic_inter_Ioc_of_le hs.2
      change ∫ u in Set.Ioc a t, Set.indicator (Set.Iic s)
        (fun u ↦ (A * NormedSpace.exp (s • A)) *ᵥ g u) u = _
      rw [setIntegral_indicator measurableSet_Iic, Set.inter_comm, hI]
    rw [hinner, ← intervalIntegral.integral_of_le hs.1.le]
    have hgs : IntervalIntegrable g volume a s :=
      hgt.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hat]; exact Set.Ioc_subset_Icc_self hs))
    have hcomm1 : (∫ u in a..s, (A * NormedSpace.exp (s • A)) *ᵥ g u) =
        (A * NormedSpace.exp (s • A)) *ᵥ ∫ u in a..s, g u :=
      (A * NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hgs
    have hcomm2 : (∫ u in a..s, NormedSpace.exp (s • A) *ᵥ g u) =
        NormedSpace.exp (s • A) *ᵥ ∫ u in a..s, g u :=
      (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hgs
    rw [hcomm1, ← mulVec_mulVec, ← hcomm2]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [g, mulVec_mulVec, ← exp_smul_sub_mul]
  have hrhs : (∫ u, (∫ s, K s u ∂μ) ∂μ) =
      (∫ u in a..t, NormedSpace.exp ((t - u) • A) *ᵥ f u) - ∫ u in a..t, f u := by
    have hinner : ∀ u ∈ Set.Ioc a t, (∫ s, K s u ∂μ) =
        NormedSpace.exp ((t - u) • A) *ᵥ f u - f u := by
      intro u hu
      have hI : Set.Ici u ∩ Set.Ioc a t = Set.Icc u t := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans_le h1, h2⟩⟩
      have hstep : (∫ s, K s u ∂μ) =
          ∫ s in Set.Ioc u t, (A * NormedSpace.exp (s • A)) *ᵥ g u := by
        change ∫ s in Set.Ioc a t, Set.indicator (Set.Ici u)
          (fun s ↦ (A * NormedSpace.exp (s • A)) *ᵥ g u) s = _
        rw [setIntegral_indicator measurableSet_Ici, Set.inter_comm, hI,
          setIntegral_congr_set Ioc_ae_eq_Icc.symm]
      rw [hstep, ← intervalIntegral.integral_of_le hu.2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ NormedSpace.exp (s • A) *ᵥ g u)
        (f' := fun s ↦ (A * NormedSpace.exp (s • A)) *ᵥ g u)
        (fun s _ ↦ hasDerivAt_exp_smul_mulVec A (g u) s)
        (Continuous.intervalIntegrable
          ((evalMulVecCLM (g u)).continuous.comp
            (continuous_const.mul (continuous_exp_smul A))) u t)
      rw [hftc]
      simp only [g, mulVec_mulVec, ← exp_smul_sub_mul, sub_self, zero_smul,
        NormedSpace.exp_zero, one_mulVec]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hat]
    have h1 : IntervalIntegrable (fun u ↦ NormedSpace.exp ((t - u) • A) *ᵥ f u) volume a t := by
      refine intervalIntegrable_continuousOn_mulVec ?_ hft
      exact ((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).continuousOn
    exact intervalIntegral.integral_sub h1 hft
  rw [← hlhs, hswap, hrhs]

/-- Integral-equation characterization of `Matrix.linearVariationOfConstants`: whenever $a \le b$
and $f$ is interval integrable on $a..b$, the variation-of-constants function $x$ satisfies
$x(t) = x_0 + \int_a^t (A x(s) + f(s))\,ds$ for every $t \in [a, b]$. -/
theorem integralEq_linearVariationOfConstants (A : Matrix n n ℝ) {f : ℝ → n → ℝ} {a b : ℝ}
    (x₀ : n → ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ∀ t ∈ Set.Icc a b,
      linearVariationOfConstants A f a x₀ t =
        x₀ + ∫ s in a..t, (A *ᵥ linearVariationOfConstants A f a x₀ s + f s) := by
  intro t ht
  have hft : IntervalIntegrable f volume a t :=
    hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hxcont : ContinuousOn (linearVariationOfConstants A f a x₀) (Set.Icc a t) :=
    (continuousOn_linearVariationOfConstants A x₀ hab hf).mono (Set.Icc_subset_Icc_right ht.2)
  have hAx_int : IntervalIntegrable
      (fun s ↦ A *ᵥ linearVariationOfConstants A f a x₀ s) volume a t := by
    have hcont : ContinuousOn (fun s ↦ A *ᵥ linearVariationOfConstants A f a x₀ s)
        (Set.uIcc a t) := by
      rw [Set.uIcc_of_le ht.1]
      exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hxcont
    exact hcont.intervalIntegrable
  -- Step 1: Homogeneous integral via FTC-2.
  have hhom : ∫ s in a..t, A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ x₀) =
      NormedSpace.exp ((t - a) • A) *ᵥ x₀ - x₀ := by
    have hderiv : ∀ s ∈ Set.uIcc a t,
        HasDerivAt (fun r ↦ NormedSpace.exp ((r - a) • A) *ᵥ x₀)
          (A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ x₀)) s := by
      intro s _
      have hd := (hasDerivAt_exp_smul_mulVec A x₀ (s - a)).scomp s
        ((hasDerivAt_id s).sub_const a)
      simpa [Function.comp_def, mulVec_mulVec] using hd
    have hint : IntervalIntegrable
        (fun s ↦ A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ x₀)) volume a t := by
      refine Continuous.intervalIntegrable ?_ a t
      exact A.mulVecLin.toContinuousLinearMap.continuous.comp
        ((evalMulVecCLM x₀).continuous.comp
          ((continuous_exp_smul A).comp (continuous_id.sub continuous_const)))
    simpa [sub_self, zero_smul, NormedSpace.exp_zero, one_mulVec] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hforced := integralEq_forced_part A ht.1 hft
  -- Step 3: Combine homogeneous and forced parts.
  have hsplit : (∫ s in a..t, (A *ᵥ linearVariationOfConstants A f a x₀ s + f s)) =
      (∫ s in a..t, A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ x₀)) +
        (∫ s in a..t, A *ᵥ (∫ u in a..s, NormedSpace.exp ((s - u) • A) *ᵥ f u)) +
        ∫ s in a..t, f s := by
    rw [intervalIntegral.integral_add hAx_int hft]
    congr 1
    have h1 : IntervalIntegrable (fun s ↦ A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ x₀)) volume a t :=
      Continuous.intervalIntegrable
        (A.mulVecLin.toContinuousLinearMap.continuous.comp
          ((evalMulVecCLM x₀).continuous.comp
            ((continuous_exp_smul A).comp (continuous_id.sub continuous_const)))) a t
    have h2 : IntervalIntegrable
        (fun s ↦ A *ᵥ (∫ u in a..s, NormedSpace.exp ((s - u) • A) *ᵥ f u)) volume a t := by
      have heq : (fun s ↦ A *ᵥ (∫ u in a..s, NormedSpace.exp ((s - u) • A) *ᵥ f u)) =
          fun s ↦ A *ᵥ linearVariationOfConstants A f a x₀ s -
            A *ᵥ (NormedSpace.exp ((s - a) • A) *ᵥ x₀) := by
        ext s i
        simp [linearVariationOfConstants_def, mulVec_add]
      rw [heq]
      exact hAx_int.sub h1
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [linearVariationOfConstants_def, mulVec_add]
  rw [hsplit, hhom, hforced, linearVariationOfConstants_def]
  abel

/-- Uniqueness of integral-equation solutions for continuous-time linear ODEs: if $a \le b$,
$x$ is continuous on $[a, b]$, $f$ is interval integrable on $a..b$, and
$x(t) = x(a) + \int_a^t (A x(s) + f(s))\,ds$ for all $t \in [a, b]$, then $x$ coincides with
`Matrix.linearVariationOfConstants A f a (x a)` on $[a, b]$. -/
theorem eq_linearVariationOfConstants_of_integralEq {A : Matrix n n ℝ} {f : ℝ → n → ℝ}
    {x : ℝ → n → ℝ} {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hint : ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, (A *ᵥ x s + f s)) :
    ∀ t ∈ Set.Icc a b, x t = linearVariationOfConstants A f a (x a) t := by
  set z : ℝ → n → ℝ := linearVariationOfConstants A f a (x a)
  set e : ℝ → n → ℝ := fun t ↦ x t - z t
  have hz_cont : ContinuousOn z (Set.Icc a b) :=
    continuousOn_linearVariationOfConstants A (x a) hab hf
  have he_cont : ContinuousOn e (Set.Icc a b) := hx.sub hz_cont
  have hz_int : ∀ t ∈ Set.Icc a b, z t = x a + ∫ s in a..t, (A *ᵥ z s + f s) :=
    integralEq_linearVariationOfConstants A (x a) hab hf
  have he_eq : ∀ t ∈ Set.Icc a b, e t = ∫ s in a..t, A *ᵥ e s := by
    intro t ht
    have hft : IntervalIntegrable f volume a t :=
      hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
    have hAx : IntervalIntegrable (fun s ↦ A *ᵥ x s) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.1]
      exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hx.mono (Set.Icc_subset_Icc_right ht.2))
    have hAz : IntervalIntegrable (fun s ↦ A *ᵥ z s) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.1]
      exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hz_cont.mono (Set.Icc_subset_Icc_right ht.2))
    calc
      e t = (x a + ∫ s in a..t, (A *ᵥ x s + f s)) - (x a + ∫ s in a..t, (A *ᵥ z s + f s)) := by
        rw [← hint t ht, ← hz_int t ht]
      _ = (∫ s in a..t, (A *ᵥ x s + f s)) - ∫ s in a..t, (A *ᵥ z s + f s) :=
        add_sub_add_left_eq_sub _ _ _
      _ = ∫ s in a..t, ((A *ᵥ x s + f s) - (A *ᵥ z s + f s)) :=
        (intervalIntegral.integral_sub (hAx.add hft) (hAz.add hft)).symm
      _ = ∫ s in a..t, A *ᵥ e s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [e, mulVec_sub]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn he_cont
  set M : ℝ := max M₀ 0
  have hM : ∀ t ∈ Set.Icc a b, ‖e t‖ ≤ M := fun t ht ↦ (hM₀ t ht).trans (le_max_left _ _)
  set C : ℝ := ‖A.mulVecLin.toContinuousLinearMap‖
  have hC_nonneg : 0 ≤ C := norm_nonneg _
  have hiter : ∀ k : ℕ, ∀ t ∈ Set.Icc a b,
      ‖e t‖ ≤ M * (C * (t - a)) ^ k / (Nat.factorial k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa using hM t ht
    | succ k ih =>
      intro t ht
      rw [he_eq t ht]
      have hAe_int : IntervalIntegrable (fun s ↦ ‖A *ᵥ e s‖) volume a t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.1]
        exact (A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
          (he_cont.mono (Set.Icc_subset_Icc_right ht.2))).norm
      have hbound_int : IntervalIntegrable
          (fun s ↦ C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ))) volume a t := by
        refine Continuous.intervalIntegrable ?_ a t
        exact continuous_const.mul ((continuous_const.mul
          ((continuous_const.mul (continuous_id.sub continuous_const)).pow k)).div_const _)
      have h1 : ‖∫ s in a..t, A *ᵥ e s‖ ≤ ∫ s in a..t, ‖A *ᵥ e s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      have h2 : (∫ s in a..t, ‖A *ᵥ e s‖) ≤
          ∫ s in a..t, C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ)) := by
        refine intervalIntegral.integral_mono_on ht.1 hAe_int hbound_int fun s hs ↦ ?_
        have hs' : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
        calc
          ‖A *ᵥ e s‖ ≤ C * ‖e s‖ := A.mulVecLin.toContinuousLinearMap.le_opNorm (e s)
          _ ≤ C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih s hs') hC_nonneg
      have h3 : (∫ s in a..t, C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ))) =
          M * (C * (t - a)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        have hfactor : ∀ s : ℝ, C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ)) =
            (M * C ^ (k + 1) / (Nat.factorial k : ℝ)) * (s - a) ^ k := fun s ↦ by
          rw [mul_pow, pow_succ]
          ring
        simp_rw [hfactor, intervalIntegral.integral_const_mul]
        have hpow : (∫ s in a..t, (s - a) ^ k) = (t - a) ^ (k + 1) / ((k : ℝ) + 1) := by
          have hd : ∀ s ∈ Set.uIcc a t,
              HasDerivAt (fun r : ℝ ↦ (r - a) ^ (k + 1) / ((k : ℝ) + 1)) ((s - a) ^ k) s := by
            intro s _
            have h1 := HasDerivAt.div_const
              ((hasDerivAt_pow (k + 1) (s - a)).scomp s ((hasDerivAt_id s).sub_const a))
              ((k : ℝ) + 1)
            have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
            refine h1.congr_deriv ?_
            push_cast
            rw [one_smul]
            field_simp [hne]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable ((continuous_id.sub continuous_const).pow k) a t)
          simpa [sub_self, zero_pow (Nat.succ_ne_zero k)] using hftc
        rw [hpow, Nat.factorial_succ]
        push_cast
        rw [mul_pow]
        field_simp
      exact (h1.trans h2).trans_eq h3
  intro t ht
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ M * (C * (t - a)) ^ k / (Nat.factorial k : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun k : ℕ ↦ (C * (t - a)) ^ k / (Nat.factorial k : ℝ)) Filter.atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (C * (t - a))).tendsto_atTop_zero
    simpa [mul_div_assoc] using h0.const_mul M
  have hle0 : ‖e t‖ ≤ 0 := ge_of_tendsto' htend fun k ↦ hiter k t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Variation-of-constants theorem for differential solutions: if $a \le b$, $x$ is continuous on
$[a, b]$, $f$ is interval integrable on $a..b$, and $x'(t) = A x(t) + f(t)$ for all
$t \in (a, b)$, then $x(t) = e^{(t - a) A} x(a) + \int_a^t e^{(t - s) A} f(s)\,ds$ for all
$t \in [a, b]$. -/
theorem eq_linearVariationOfConstants_of_hasDerivAt {A : Matrix n n ℝ} {f : ℝ → n → ℝ}
    {x : ℝ → n → ℝ} {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t + f t) t) :
    ∀ t ∈ Set.Icc a b, x t = linearVariationOfConstants A f a (x a) t := by
  refine eq_linearVariationOfConstants_of_integralEq hab hx hf fun t ht ↦ ?_
  have hft : IntervalIntegrable f volume a t :=
    hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hAx : IntervalIntegrable (fun s ↦ A *ᵥ x s) volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
      (hx.mono (Set.Icc_subset_Icc_right ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx.mono (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hAx.add hft)
  rw [hftc, add_sub_cancel]

/-- Homogeneous integral-equation uniqueness: if $a \le b$, $x$ is continuous on $[a, b]$, and
$x(t) = x(a) + \int_a^t A x(s)\,ds$ on $[a, b]$, then $x(t) = e^{(t - a) A} x(a)$ for all
$t \in [a, b]$. -/
theorem eq_exp_smul_mulVec_of_integralEq_zero {A : Matrix n n ℝ} {x : ℝ → n → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hint : ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, A *ᵥ x s) :
    ∀ t ∈ Set.Icc a b, x t = NormedSpace.exp ((t - a) • A) *ᵥ x a := by
  intro t ht
  have h := eq_linearVariationOfConstants_of_integralEq hab hx
    (intervalIntegrable_const (c := (0 : n → ℝ)))
    (fun s hs ↦ by simpa using hint s hs) t ht
  rw [show (fun _ : ℝ ↦ (0 : n → ℝ)) = 0 from rfl, linearVariationOfConstants_zero_forcing] at h
  exact h

/-- Homogeneous linear ODE uniqueness: if $a \le b$, $x$ is continuous on $[a, b]$, and
$x'(t) = A x(t)$ on $(a, b)$, then $x(t) = e^{(t - a) A} x(a)$ for all $t \in [a, b]$. -/
theorem eq_exp_smul_mulVec_of_hasDerivAt_zero {A : Matrix n n ℝ} {x : ℝ → n → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t) t) :
    ∀ t ∈ Set.Icc a b, x t = NormedSpace.exp ((t - a) • A) *ᵥ x a := by
  intro t ht
  have h := eq_linearVariationOfConstants_of_hasDerivAt hab hx
    (intervalIntegrable_const (c := (0 : n → ℝ)))
    (fun s hs ↦ by simpa using hderiv s hs) t ht
  rw [show (fun _ : ℝ ↦ (0 : n → ℝ)) = 0 from rfl, linearVariationOfConstants_zero_forcing] at h
  exact h

end LinearVariationOfConstants

/-! ### Weighted continuous-time controllability Gramian -/

section WeightedControllabilityGramian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The weighted continuous-time controllability Gramian on $[a, b]$ with weight $S : \mathbb{R}
\to \mathbb{R}$:
$W_c^S(A, B; a, b) = \int_a^b S(s)\, e^{-s A} B B^\top e^{-s A^\top}\,ds$. -/
noncomputable def weightedControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S : ℝ → ℝ) (a b : ℝ) : Matrix n n ℝ :=
  ∫ s in a..b, S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))

/-- Defining integral formula for `Matrix.weightedControllabilityGramian`. -/
theorem weightedControllabilityGramian_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : ℝ → ℝ)
    (a b : ℝ) :
    weightedControllabilityGramian A B S a b =
      ∫ s in a..b, S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)) :=
  rfl

/-- On a degenerate interval $[a, a]$, `Matrix.weightedControllabilityGramian` vanishes. -/
@[simp, grind =]
lemma weightedControllabilityGramian_self (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : ℝ → ℝ)
    (a : ℝ) :
    weightedControllabilityGramian A B S a a = 0 := by
  simp [weightedControllabilityGramian]

/-- With identically zero weight $S = 0$, `Matrix.weightedControllabilityGramian` vanishes. -/
@[simp]
lemma weightedControllabilityGramian_zero_weight (A : Matrix n n ℝ) (B : Matrix n m ℝ) (a b : ℝ) :
    weightedControllabilityGramian A B 0 a b = 0 := by
  simp [weightedControllabilityGramian]

private noncomputable def transposeLinearIsometry : Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Transposing `Matrix.weightedControllabilityGramian` leaves it unchanged, for arbitrary weight
functions $S$ and endpoints $a, b$. -/
@[simp]
lemma transpose_weightedControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : ℝ → ℝ)
    (a b : ℝ) :
    (weightedControllabilityGramian A B S a b)ᵀ = weightedControllabilityGramian A B S a b := by
  change transposeLinearIsometry (weightedControllabilityGramian A B S a b) = _
  rw [weightedControllabilityGramian_def, ← transposeLinearIsometry.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.exp_transpose, ← Matrix.exp_transpose,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- The weighted continuous-time controllability Gramian is symmetric. -/
theorem isSymm_weightedControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : ℝ → ℝ)
    (a b : ℝ) :
    (weightedControllabilityGramian A B S a b).IsSymm :=
  transpose_weightedControllabilityGramian A B S a b

private lemma continuousOn_weightedGramianIntegrand (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {S : ℝ → ℝ} {a b : ℝ} (hS : ContinuousOn S (Set.Icc a b)) :
    ContinuousOn
      (fun s : ℝ ↦ S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))
      (Set.Icc a b) := by
  have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) :=
    (continuous_exp_smul A).comp continuous_neg
  have h2 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ) :=
    (continuous_exp_smul Aᵀ).comp continuous_neg
  have hmul : Continuous fun s : ℝ ↦
      NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ) :=
    (h1.mul continuous_const).mul h2
  have heq : (fun s : ℝ ↦
      S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) =
      fun s : ℝ ↦ S s • (NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ)) := by
    funext s
    rw [Matrix.mul_assoc (NormedSpace.exp ((-s) • A)) B Bᵀ]
  rw [heq]
  exact hS.smul hmul.continuousOn

/-- Quadratic form identity for `Matrix.weightedControllabilityGramian`: for $a \le b$ and
continuous weight $S$ on $[a, b]$,
$x \cdot (W_c^S(A, B; a, b) x) = \int_a^b S(s)\,\|B^\top e^{-s A^\top} x\|_2^2\,ds$. -/
theorem dotProduct_weightedControllabilityGramian_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {S : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hS : ContinuousOn S (Set.Icc a b)) (x : n → ℝ) :
    x ⬝ᵥ (weightedControllabilityGramian A B S a b *ᵥ x) =
      ∫ s in a..b,
        S s * ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x))) := by
  let q : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
      map_add' := fun M₁ M₂ ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_weightedGramianIntegrand A B hS
  have hcomm := q.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change q.toContinuousLinearMap (weightedControllabilityGramian A B S a b) = _
  rw [weightedControllabilityGramian_def, ← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change x ⬝ᵥ ((S s • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) *ᵥ x) = _
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc (NormedSpace.exp ((-s) • A) * B) Bᵀ (NormedSpace.exp ((-s) • Aᵀ)),
    ← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm, Matrix.transpose_mul,
    ← Matrix.exp_transpose, Matrix.transpose_smul, ← mulVec_mulVec]

/-- For $a \le b$ and a nonnegative continuous weight $S$ on $[a, b]$, the weighted continuous-time
controllability Gramian is positive semidefinite. -/
theorem posSemidef_weightedControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {S : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hS : ContinuousOn S (Set.Icc a b))
    (hS_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ S s) :
    (weightedControllabilityGramian A B S a b).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_weightedControllabilityGramian A B S a b, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_weightedControllabilityGramian_mulVec A B hab hS x]
  exact intervalIntegral.integral_nonneg hab fun s hs ↦
    mul_nonneg (hS_nonneg s hs) (dotProduct_self_nonneg _)

/-- Kalman controllability implies positive definiteness of every weighted continuous-time
controllability Gramian on a nontrivial interval $[a, b]$ ($a < b$) with continuous nonnegative
weight $S$ strictly positive at some interior point $s_0 \in (a, b)$. -/
theorem posDef_weightedControllabilityGramian_of_isControllable {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {S : ℝ → ℝ} {a b : ℝ} (hctrl : IsControllable A B)
    (hab : a < b) (hS : ContinuousOn S (Set.Icc a b))
    (hS_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ S s)
    (hS_pos : ∃ s₀ ∈ Set.Ioo a b, 0 < S s₀) :
    (weightedControllabilityGramian A B S a b).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_weightedControllabilityGramian A B S a b, fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct_weightedControllabilityGramian_mulVec A B hab.le hS x]
  set g : ℝ → ℝ := fun s ↦
    S s * ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) ⬝ᵥ
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)))
  have hv_cont : Continuous fun s : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x) :=
    Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp
      ((evalMulVecCLM x).continuous.comp ((continuous_exp_smul Aᵀ).comp continuous_neg))
  have hnorm_cont : Continuous fun s : ℝ ↦
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) := by
    change Continuous fun s : ℝ ↦
      ∑ j : m, (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) j *
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) j
    fun_prop
  have hg_cont : ContinuousOn g (Set.Icc a b) := hS.mul hnorm_cont.continuousOn
  have hg_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ g s := fun s hs ↦
    mul_nonneg (hS_nonneg s hs) (dotProduct_self_nonneg _)
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
  have hnonneg : 0 ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_nonneg hab.le hg_nonneg
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hint_zero : ∫ s in a..b, g s = 0 := hzero.symm
  -- Step 1: Every interior point has `g s = 0`.
  have hg_eq_zero : ∀ s ∈ Set.Ioo a b, g s = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < g s := lt_of_le_of_ne (hg_nonneg s (Set.Ioo_subset_Icc_self hs)) (Ne.symm hne)
    have hcontAt : ContinuousAt g s := hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hev : ∀ᶠ r in nhds s, 0 < g r ∧ r ∈ Set.Ioo a b :=
      (hcontAt.eventually (Ioi_mem_nhds hpos)).and (Ioo_mem_nhds hs.1 hs.2)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hsub : Set.Ioo (s - δ) (s + δ) ⊆ Function.support g ∩ Set.Ioc a b := by
      intro r hr
      have hdist : dist r s < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨hgr, hrIoo⟩ := hδ hdist
      exact ⟨Function.mem_support.mpr hgr.ne', Set.Ioo_subset_Ioc_self hrIoo⟩
    have h0ae : 0 ≤ᵐ[volume.restrict (Set.uIoc a b)] g := by
      rw [Filter.EventuallyLE, Set.uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun r hr ↦ hg_nonneg r (Set.Ioc_subset_Icc_self hr)
    have hmeas_pos : 0 < volume (Function.support g ∩ Set.Ioc a b) := by
      have hIoo_pos : 0 < volume (Set.Ioo (s - δ) (s + δ)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hIoo_pos.trans_le (measure_mono hsub)
    have hpos_int : 0 < ∫ r in a..b, g r :=
      (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0ae hg_int).mpr ⟨hab, hmeas_pos⟩
    linarith
  -- Step 2: Obtain a neighborhood of `s₀` where `S > 0`, hence `Bᵀ *ᵥ (e^{-s Aᵀ} *ᵥ x) = 0`.
  obtain ⟨s₀, hs₀, hSs₀⟩ := hS_pos
  have hScontAt : ContinuousAt S s₀ := hS.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
  have hevS : ∀ᶠ s in nhds s₀, 0 < S s ∧ s ∈ Set.Ioo a b :=
    (hScontAt.eventually (Ioi_mem_nhds hSs₀)).and (Ioo_mem_nhds hs₀.1 hs₀.2)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hevS
  have hbase : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
      Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x) = 0 := by
    intro s hs
    have hdist : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hSs, hsIoo⟩ := hδ hdist
    have hgs : g s = 0 := hg_eq_zero s hsIoo
    have hdot : (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x)) = 0 :=
      (mul_eq_zero.mp hgs).resolve_left hSs.ne'
    exact dotProduct_self_eq_zero.mp hdot
  -- Step 3: Differentiate repeatedly on `(s₀ - δ, s₀ + δ)`.
  have hiter : ∀ k : ℕ, ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ),
      (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x) = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simpa using hbase s hs
    | succ k ih =>
      intro s hs
      have hderiv0 : HasDerivAt
          (fun r : ℝ ↦ (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-r) • Aᵀ) *ᵥ x)) 0 s := by
        refine (hasDerivAt_const s (0 : m → ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact ih r hr
      have hderiv1 : HasDerivAt
          (fun r : ℝ ↦ (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((-r) • Aᵀ) *ᵥ x))
          (-((Bᵀ * Aᵀ ^ (k + 1)) *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x))) s := by
        have hexp := (hasDerivAt_exp_smul_mulVec Aᵀ x (-s)).scomp s (hasDerivAt_neg s)
        have hlin := (Bᵀ * Aᵀ ^ k).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          s hexp
        refine hlin.congr_deriv ?_
        change (Bᵀ * Aᵀ ^ k) *ᵥ ((-1 : ℝ) • ((Aᵀ * NormedSpace.exp ((-s) • Aᵀ)) *ᵥ x)) = _
        rw [neg_one_smul, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_assoc Bᵀ, ← pow_succ]
      have hneg := hderiv1.unique hderiv0
      exact neg_eq_zero.mp hneg
  -- Step 4: Evaluate at `s₀`, apply Kalman duality, and invert `e^{-s₀ Aᵀ}`.
  have hs₀_mem : s₀ ∈ Set.Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hobs : IsObservable Aᵀ Bᵀ := isControllable_iff_isObservable_transpose.mp hctrl
  have hy0 : NormedSpace.exp ((-s₀) • Aᵀ) *ᵥ x = 0 :=
    isObservable_iff_forall_eq_zero.mp hobs _ fun k ↦ hiter k s₀ hs₀_mem
  have hx0 : x = 0 := by
    calc
      x = (1 : Matrix n n ℝ) *ᵥ x := (one_mulVec x).symm
      _ = (NormedSpace.exp (s₀ • Aᵀ) * NormedSpace.exp ((-s₀) • Aᵀ)) *ᵥ x := by
        rw [exp_smul_mul_exp_neg_smul]
      _ = NormedSpace.exp (s₀ • Aᵀ) *ᵥ (NormedSpace.exp ((-s₀) • Aᵀ) *ᵥ x) := by
        rw [mulVec_mulVec]
      _ = 0 := by rw [hy0, mulVec_zero]
  exact hx hx0

/-- Conversely, positive definiteness of any weighted continuous-time controllability Gramian on
$[a, b]$ ($a \le b$) with continuous weight $S$ implies Kalman controllability of $(A, B)$. -/
theorem isControllable_of_posDef_weightedControllabilityGramian {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {S : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hS : ContinuousOn S (Set.Icc a b))
    (hW : (weightedControllabilityGramian A B S a b).PosDef) :
    IsControllable A B := by
  rw [isControllable_iff_isObservable_transpose, isObservable_iff_forall_eq_zero]
  intro x hx
  by_contra hne
  have hBexp : ∀ s : ℝ, Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ x) = 0 := by
    intro s
    let L : Matrix n n ℝ →L[ℝ] (m → ℝ) :=
      Bᵀ.mulVecLin.toContinuousLinearMap.comp (evalMulVecCLM x)
    have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • ((-s) • Aᵀ) ^ k)
        (NormedSpace.exp ((-s) • Aᵀ)) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) ((-s) • Aᵀ)).congr
        fun k ↦ NormedSpace.expSeries_apply_eq ((-s) • Aᵀ) k).hasSum
    have hmap : HasSum (fun _ : ℕ ↦ (0 : m → ℝ)) (L (NormedSpace.exp ((-s) • Aᵀ))) := by
      refine (hsum.map L.toAddMonoidHom L.continuous).congr_fun fun k ↦ Eq.symm ?_
      change L ((Nat.factorial k : ℝ)⁻¹ • ((-s) • Aᵀ) ^ k) = 0
      rw [map_smul, smul_pow, map_smul]
      change (Nat.factorial k : ℝ)⁻¹ • ((-s) ^ k • (Bᵀ *ᵥ ((Aᵀ ^ k) *ᵥ x))) = 0
      rw [mulVec_mulVec, hx k, smul_zero, smul_zero]
    exact (hasSum_zero.unique hmap).symm
  have hquad : x ⬝ᵥ (weightedControllabilityGramian A B S a b *ᵥ x) = 0 := by
    rw [dotProduct_weightedControllabilityGramian_mulVec A B hab hS x]
    simp only [hBexp, dotProduct_zero, mul_zero, intervalIntegral.integral_zero]
  have hpos : 0 < x ⬝ᵥ (weightedControllabilityGramian A B S a b *ᵥ x) := by
    simpa [star_trivial] using hW.dotProduct_mulVec_pos hne
  linarith

/-- Full continuous-time Kalman Gramian criterion: for $a < b$ and a continuous nonnegative weight
$S$ on $[a, b]$ strictly positive at some interior point $s_0 \in (a, b)$, $(A, B)$ is controllable
if and only if `Matrix.weightedControllabilityGramian A B S a b` is positive definite. -/
theorem isControllable_iff_posDef_weightedControllabilityGramian {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {S : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hS : ContinuousOn S (Set.Icc a b)) (hS_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ S s)
    (hS_pos : ∃ s₀ ∈ Set.Ioo a b, 0 < S s₀) :
    IsControllable A B ↔ (weightedControllabilityGramian A B S a b).PosDef :=
  ⟨fun h ↦ posDef_weightedControllabilityGramian_of_isControllable h hab hS hS_nonneg hS_pos,
    isControllable_of_posDef_weightedControllabilityGramian hab.le hS⟩

/-- Under Kalman controllability, every weighted continuous-time controllability Gramian with
continuous nonnegative weight strictly positive at an interior point is invertible (`IsUnit`). -/
theorem isUnit_weightedControllabilityGramian_of_isControllable {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {S : ℝ → ℝ} {a b : ℝ} (hctrl : IsControllable A B)
    (hab : a < b) (hS : ContinuousOn S (Set.Icc a b))
    (hS_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ S s)
    (hS_pos : ∃ s₀ ∈ Set.Ioo a b, 0 < S s₀) :
    IsUnit (weightedControllabilityGramian A B S a b) :=
  (posDef_weightedControllabilityGramian_of_isControllable hctrl hab hS hS_nonneg hS_pos).isUnit

end WeightedControllabilityGramian

/-! ### Concrete `Fin 2` separation witness -/

section FinTwoWitness

/-- Concrete `Fin 2` non-vacuity and separation witness for
`Matrix.weightedControllabilityGramian`: on $[0, 1]$ with constant weight $S \equiv 1$, the
two-dimensional shift integrator has a positive definite continuous controllability Gramian,
whereas the uncontrollable pair $(I_2, B_{\mathrm{shift}})$ does not. -/
theorem exists_posDef_and_not_posDef_weightedControllabilityGramian_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      IsControllable A B ∧
        (weightedControllabilityGramian A B (fun _ ↦ 1) 0 1).PosDef) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ IsControllable A B ∧
        ¬ (weightedControllabilityGramian A B (fun _ ↦ 1) 0 1).PosDef) := by
  refine ⟨⟨shiftMatrixFinTwo, singleInputFinTwo, isControllable_shiftMatrixFinTwo, ?_⟩,
    ⟨1, singleInputFinTwo, not_isControllable_one_singleInputFinTwo, ?_⟩⟩
  · exact posDef_weightedControllabilityGramian_of_isControllable
      isControllable_shiftMatrixFinTwo zero_lt_one continuousOn_const
      (fun _ _ ↦ zero_le_one) ⟨1 / 2, by norm_num, zero_lt_one⟩
  · exact mt
      (isControllable_of_posDef_weightedControllabilityGramian zero_le_one continuousOn_const)
      not_isControllable_one_singleInputFinTwo

end FinTwoWitness

/-! ### Nilpotent exponential annihilation -/

section NilpotentExponential
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If $A \in M_n(\mathbb{R})$ satisfies $A^k = 0$, then $(I - e^{c A})^k = 0$ for every scalar
$c \in \mathbb{R}$. -/
theorem one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero {A : Matrix n n ℝ} {k : ℕ}
    (hA : A ^ k = 0) (c : ℝ) :
    (1 - NormedSpace.exp (c • A)) ^ k = 0 := by
  cases k with
  | zero =>
    simpa using hA
  | succ m =>
    have hvanish : ∀ i : ℕ, i ∉ Finset.range (m + 1) →
        (Nat.factorial i : ℝ)⁻¹ • (c • A) ^ i = 0 := by
      intro i hi
      have hle : m + 1 ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
      have hpow : (c • A) ^ i = 0 := by
        rw [smul_pow, ← Nat.sub_add_cancel hle, pow_add A, hA, mul_zero, smul_zero]
      rw [hpow, smul_zero]
    have hexp : NormedSpace.exp (c • A) =
        ∑ i ∈ Finset.range (m + 1), (Nat.factorial i : ℝ)⁻¹ • (c • A) ^ i := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      refine tsum_eq_sum ?_
      intro i hi
      simpa [NormedSpace.expSeries_apply_eq] using hvanish i hi
    let P : Matrix n n ℝ :=
      ∑ i ∈ Finset.range m, ((Nat.factorial (i + 1) : ℝ)⁻¹ * c ^ (i + 1)) • A ^ i
    have hsplit : NormedSpace.exp (c • A) = 1 + A * P := by
      rw [hexp, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
      rw [add_comm]
      congr 1
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, smul_pow, smul_smul, pow_succ' A]
    have hcomm : Commute A P := by
      refine Commute.sum_right _ _ _ fun i _ ↦ ?_
      exact ((Commute.refl A).pow_right i).smul_right _
    have hsub : 1 - NormedSpace.exp (c • A) = (-1 : Matrix n n ℝ) * (A * P) := by
      rw [hsplit, sub_add_cancel_left, neg_one_mul]
    rw [hsub, (Commute.neg_one_left (A * P)).mul_pow, hcomm.mul_pow, hA, zero_mul, mul_zero]

/-- If $A \in M_n(\mathbb{R})$ satisfies $A^k = 0$, then $(e^{t A} (I - e^{c A}))^k = 0$ for
every $t, c \in \mathbb{R}$. -/
theorem exp_smul_mul_one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero {A : Matrix n n ℝ} {k : ℕ}
    (hA : A ^ k = 0) (t c : ℝ) :
    (NormedSpace.exp (t • A) * (1 - NormedSpace.exp (c • A))) ^ k = 0 := by
  have hcomm : Commute (NormedSpace.exp (t • A)) (1 - NormedSpace.exp (c • A)) := by
    refine (Commute.one_right _).sub_right ?_
    rw [Commute, SemiconjBy, ← exp_smul_add_mul, add_comm, exp_smul_add_mul]
  rw [hcomm.mul_pow, one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero hA c, mul_zero]

end NilpotentExponential

end Matrix
