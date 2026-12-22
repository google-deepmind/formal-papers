module

public import PaperLib.Geometry.Lorentzian.KerrPrincipalPlane
public import PaperLib.Geometry.Lorentzian.KerrWeyl
public import PaperLib.Geometry.Lorentzian.EhlersKundtMetric

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Conformal Kerr Invariants and Ehlers--Kundt Type B1 Non-Embedding Obstructions

Closed-form conformal Kerr--NUT and Ehlers--Kundt type B1 invariants (`gradWeylScalarW`,
`conformalWeylOneForm`, `weylGradSqScalar`, `conformalKerrGradSqScalar`, `kerrWeylGradBilin`,
`IsComplexSymmetricRankOne`, `kerrNutScalar`, `kerrDenomScalar`, `kerrSignCondition`), verification
that `IsAnnihilatingPrincipalVMinus` fails everywhere on non-flat ingoing Kerr--NUT spacetimes and
holds identically on Ehlers--Kundt type B1 spacetimes, and the resulting non-existence of local
isometric or local conformal embeddings from any nonempty open subset of Ehlers--Kundt type B1 into
any ingoing Kerr--NUT spacetime.

## References

* A. García-Parrado, *An ideal conformally covariant characterization of the Kerr conformal
  structure*, arXiv:2308.04783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Manifold TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Lorentzian

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Private Helpers -/

section Helpers

private def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private lemma sum2_congr {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [AddCommMonoid α]
    {f g : ι₁ → ι₂ → α} (h : ∀ i j, f i j = g i j) : ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j

private def delta4Z (i j k l r c : Fin 4) : ℤ := if ![i, j, k, l] c = r then 1 else 0

private lemma basis_det_eq_delta {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (i j k l : Fin 4) :
    e.det ![e i, e j, e k, e l] = ((Matrix.of (delta4Z i j k l)).det : ℝ) := by
  rw [e.det_apply, show e.toMatrix ![e i, e j, e k, e l] =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of (delta4Z i j k l)) by
    ext r c; have hv : ![e i, e j, e k, e l] c = e (![i, j, k, l] c) := by fin_cases c <;> rfl
    simp [Module.Basis.toMatrix_apply, hv, delta4Z, Finsupp.single_apply, eq_comm],
    ← RingHom.map_det (Int.castRingHom ℝ)]; rfl

private def dualClosedC (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℂ) (c d : Fin 4) : ℂ :=
  match c, d with
  | 0, 1 => (ε 2 : ℂ) * (ε 3 : ℂ) * f 2 3 | 1, 0 => -((ε 2 : ℂ) * (ε 3 : ℂ) * f 2 3)
  | 0, 2 => -((ε 1 : ℂ) * (ε 3 : ℂ) * f 1 3) | 2, 0 => (ε 1 : ℂ) * (ε 3 : ℂ) * f 1 3
  | 0, 3 => (ε 1 : ℂ) * (ε 2 : ℂ) * f 1 2 | 3, 0 => -((ε 1 : ℂ) * (ε 2 : ℂ) * f 1 2)
  | 1, 2 => (ε 0 : ℂ) * (ε 3 : ℂ) * f 0 3 | 2, 1 => -((ε 0 : ℂ) * (ε 3 : ℂ) * f 0 3)
  | 1, 3 => -((ε 0 : ℂ) * (ε 2 : ℂ) * f 0 2) | 3, 1 => (ε 0 : ℂ) * (ε 2 : ℂ) * f 0 2
  | 2, 3 => (ε 0 : ℂ) * (ε 1 : ℂ) * f 0 1 | 3, 2 => -((ε 0 : ℂ) * (ε 1 : ℂ) * f 0 1)
  | _, _ => 0

private lemma dualSumC_eq_dualClosedC (ε : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℂ)
    (hf : ∀ p q, f p q = -f q p) (c d : Fin 4) :
    (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (ε p : ℂ) * (ε q : ℂ) *
        ((Matrix.of (delta4Z c d p q)).det : ℂ) * f p q = dualClosedC ε f c d := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, Fin.isValue, dualClosedC, Matrix.det_fin_four, Matrix.of_apply,
      delta4Z, hf 3 2, hf 3 1, hf 2 1, hf 3 0, hf 2 0, hf 1 0] <;> norm_num <;> ring

private def lorentz01Val (p q : Fin 4) : ℂ :=
  if p = 0 ∧ q = 1 then -(1 / 2 : ℂ)
  else if p = 1 ∧ q = 0 then (1 / 2 : ℂ)
  else if p = 2 ∧ q = 3 then -(Complex.I / 2)
  else if p = 3 ∧ q = 2 then Complex.I / 2 else 0

private lemma signature_isLocalIsometry {E H M F H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
    (hf : g.IsLocalIsometry g' f) (x : M) : g.signature x = g'.signature (f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  have heq : QuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap
      (g' (f x)).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := e.toLinearEquiv
       map_app' := fun v ↦ by
         have hv : e.toLinearEquiv v = mfderiv I J f x v := by
           change (e : TangentSpace I x →L[ℝ] TangentSpace J (f x)) v = mfderiv I J f x v; rw [he]
         change g' (f x) (e.toLinearEquiv v) (e.toLinearEquiv v) = g x v v
         rw [hv, hf.apply_mfderiv] }⟩
  exact Prod.ext (by rw [g.signature_fst, g'.signature_fst]; exact heq.sigPos_eq)
    (by rw [g.signature_snd, g'.signature_snd]; exact heq.sigNeg_eq)
end Helpers

/-! ### 1. Closed-Form Ingoing Kerr--NUT Conformal Invariants and Obstruction -/

section KerrNUTInvariants

private lemma kerrNUT_zeta_ne_zero {a₀ n₀ : ℝ} (x : kerrNUTDomain a₀ n₀) :
    (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ) ≠ 0 := by
  intro h; have hs := kerrNUTSigma_pos x.property
  rw [kerrNUTSigma_def, show x.val 1 = 0 by simpa using congrArg Complex.re h,
    show kerrNUTRho a₀ n₀ x.val = 0 by simpa using congrArg Complex.im h] at hs; norm_num at hs

/-- For all `(M₀, a₀, n₀)`, `weylScalarW` of `ingoingKerrNUTMetric` equals `kerrNUTWeylW`. -/
theorem weylScalarW_ingoingKerrNUTMetric_eq_kerrNUTWeylW (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) :
    weylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      kerrNUTWeylW M₀ a₀ n₀ x.val := by
  rw [weylScalarW_ingoingKerrNUTMetric]; split_ifs with h
  · simp [h.1, h.2, kerrNUTWeylW_def]
  · rfl

private lemma hasFDerivAt_kerrNUTWeylW (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    HasFDerivAt (kerrNUTWeylW M₀ a₀ n₀)
      ((3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
        ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4) •
        (Complex.ofRealCLM.comp (proj4 1) +
          (Complex.I * (a₀ : ℂ)) • Complex.ofRealCLM.comp (proj4 2))) x.val := by
  let ζ : E4 → ℂ := fun z ↦ (z 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ z : ℂ)
  let Lζ : E4 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (proj4 1) + (Complex.I * (a₀ : ℂ)) • Complex.ofRealCLM.comp (proj4 2)
  have hζ : HasFDerivAt ζ Lζ x.val := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp x.val (proj4 1).hasFDerivAt
    have hrho : HasFDerivAt (kerrNUTRho a₀ n₀) (a₀ • proj4 2) x.val :=
      (((hasFDerivAt_const n₀ x.val).add ((proj4 2).hasFDerivAt.const_mul a₀)).congr_fderiv
        (by ext v; simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [kerrNUTRho_def, proj4])
    have h2 : HasFDerivAt (fun z : E4 ↦ (kerrNUTRho a₀ n₀ z : ℂ))
        ((a₀ : ℂ) • Complex.ofRealCLM.comp (proj4 2)) x.val :=
      (Complex.ofRealCLM.hasFDerivAt.comp x.val hrho).congr_fderiv (by ext v; simp)
    exact ((h1.add (h2.const_smul Complex.I)).congr_fderiv
      (by ext v; simp [Lζ, mul_assoc])).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [ζ, proj4])
  have hζne : ζ x.val ≠ 0 := kerrNUT_zeta_ne_zero x
  have hpow : HasDerivAt (fun w : ℂ ↦ -((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) * (w ^ 3)⁻¹)
      (3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) / ζ x.val ^ 4) (ζ x.val) := by
    have h3 : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * ζ x.val ^ 2) (ζ x.val) := by
      simpa using hasDerivAt_pow 3 (ζ x.val)
    convert (h3.inv (pow_ne_zero 3 hζne)).const_mul (-((M₀ : ℂ) + Complex.I * (n₀ : ℂ))) using 1
    field_simp [hζne]
  refine (((hpow.hasFDerivAt.restrictScalars ℝ).comp x.val hζ).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by
      simp only [Function.comp_def, kerrNUTWeylW_def, ζ, div_eq_mul_inv])).congr_fderiv ?_
  ext v; simp [Lζ, ζ, mul_comm]

/-- Closed-form exterior differential `gradWeylScalarW` of `ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem gradWeylScalarW_ingoingKerrNUTMetric_apply (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (u : TangentSpace 𝓘(ℝ, E4) x) :
    gradWeylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x u =
      3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
        ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4 *
        ((mvfderiv 𝓘(ℝ, E4) Subtype.val x u 1 : ℂ) +
          Complex.I * (a₀ : ℂ) * (mvfderiv 𝓘(ℝ, E4) Subtype.val x u 2 : ℂ)) := by
  have hd := hasFDerivAt_kerrNUTWeylW M₀ a₀ n₀ x
  have hsub : MDiffAt (Subtype.val : kerrNUTDomain a₀ n₀ → E4) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, E4)) (U := kerrNUTDomain a₀ n₀) (n := ∞)).mdifferentiableAt
      (by simp)
  have hre : (fun y : kerrNUTDomain a₀ n₀ ↦
      (weylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) y).re) =
      (Complex.reCLM ∘ kerrNUTWeylW M₀ a₀ n₀) ∘ Subtype.val :=
    funext fun y ↦ congrArg Complex.re (weylScalarW_ingoingKerrNUTMetric_eq_kerrNUTWeylW M₀ a₀ n₀ y)
  have him : (fun y : kerrNUTDomain a₀ n₀ ↦
      (weylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) y).im) =
      (Complex.imCLM ∘ kerrNUTWeylW M₀ a₀ n₀) ∘ Subtype.val :=
    funext fun y ↦ congrArg Complex.im (weylScalarW_ingoingKerrNUTMetric_eq_kerrNUTWeylW M₀ a₀ n₀ y)
  have hdre := Complex.reCLM.hasFDerivAt.comp x.val hd
  have hdim := Complex.imCLM.hasFDerivAt.comp x.val hd
  rw [gradWeylScalarW_apply, hre, him,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hdre.differentiableAt hsub,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hdim.differentiableAt hsub,
    hdre.fderiv, hdim.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  have hadd (z : ℂ) : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm, Complex.re_add_im]
  rw [hadd]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, proj4, EuclideanSpace.coe_proj, smul_eq_mul]

/-- Closed-form evaluation of `gradWeylScalarW` on `kerrNUTRationalFrame a₀ n₀`. -/
theorem gradWeylScalarW_kerrNUTRationalFrame (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i : Fin 4) :
    gradWeylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTRationalFrame a₀ n₀ i x) =
      match i with
      | 1 => 3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
          ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4
      | 2 => 3 * Complex.I * (a₀ : ℂ) * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
          ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4 | _ => 0 := by
  rw [gradWeylScalarW_ingoingKerrNUTMetric_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [mvfderiv_subtype_val_kerrNUTRationalFrame, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
      Complex.ofReal_zero, Complex.ofReal_one] <;> ring

/-- Closed-form evaluation of `gradWeylScalarW` on `kerrNUTLorentzBasis M₀ a₀ n₀`. -/
theorem gradWeylScalarW_kerrNUTLorentzBasis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (i : Fin 4) :
    gradWeylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTLorentzBasis M₀ a₀ n₀ x i) =
      let lam := 3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
        ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4
      match i with
      | 0 => ((1 / Real.sqrt 2 * (kerrNUTDelta M₀ a₀ n₀ x.val / (2 * kerrNUTSigma a₀ n₀ x.val) - 1)
          : ℝ) : ℂ) * lam
      | 1 => ((1 / Real.sqrt 2 * (kerrNUTDelta M₀ a₀ n₀ x.val / (2 * kerrNUTSigma a₀ n₀ x.val) + 1)
          : ℝ) : ℂ) * lam
      | 2 => ((Real.sqrt (kerrNUTP x.val / kerrNUTSigma a₀ n₀ x.val) : ℝ) : ℂ) *
          (Complex.I * (a₀ : ℂ) * lam) | 3 => 0 := by
  rw [kerrNUTLorentzBasis_apply, kerrNUTLorentzFrame_def]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [map_smul, map_add, Complex.real_smul, gradWeylScalarW_kerrNUTRationalFrame,
      Complex.ofReal_mul, mul_zero, zero_add] <;> ring

/-- On `ingoingKerrNUTMetric M₀ a₀ n₀`, `conformalWeylOneForm` equals `gradWeylScalarW`. -/
theorem conformalWeylOneForm_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    conformalWeylOneForm (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      gradWeylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x :=
  conformalWeylOneForm_eq_gradWeylScalarW_of_isEinstein (isEinstein_ingoingKerrNUTMetric M₀ a₀ n₀)
    (kerrNUTOrientation a₀ n₀) x

/-- Closed-form quadratic gradient scalar `Z` of `ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem weylGradSqScalar_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    weylGradSqScalar (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      9 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) ^ 2 *
        ((kerrNUTDelta M₀ a₀ n₀ x.val - a₀ ^ 2 * kerrNUTP x.val : ℝ) : ℂ) /
        ((kerrNUTSigma a₀ n₀ x.val : ℂ) *
          ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 8) := by
  rw [weylGradSqScalar_def, covectorContraction_eq_sum_dualBasis _ _ (kerrNUTRationalBasis a₀ n₀ x)]
  simp only [Fin.sum_univ_four, Fin.isValue, dualBasis_kerrNUTRationalBasis,
    kerrNUTRationalBasis_apply, map_add, map_smul, Complex.real_smul,
    gradWeylScalarW_kerrNUTRationalFrame, mul_zero, add_zero, zero_add]
  have hs : (kerrNUTSigma a₀ n₀ x.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kerrNUTSigma_ne_zero x.property)
  have hz : ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ≠ 0 := kerrNUT_zeta_ne_zero x
  set c : ℂ := (M₀ : ℂ) + Complex.I * (n₀ : ℂ)
  set ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)
  push_cast; field_simp [hs, hz]; ring_nf; simp only [Complex.I_sq]; ring

/-- Closed-form conformal Kerr gradient square scalar `z` of `ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem conformalKerrGradSqScalar_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) :
    conformalKerrGradSqScalar (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x =
      9 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) ^ 2 *
        ((kerrNUTDelta M₀ a₀ n₀ x.val - a₀ ^ 2 * kerrNUTP x.val : ℝ) : ℂ) /
        ((kerrNUTSigma a₀ n₀ x.val : ℂ) *
          ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 8) := by
  rw [conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein
    (isEinstein_ingoingKerrNUTMetric M₀ a₀ n₀), weylGradSqScalar_ingoingKerrNUTMetric]

private lemma kerrNUTRationalFrame_eq_lorentz (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀) (k : Fin 4) :
    let e := kerrNUTLorentzBasis M₀ a₀ n₀ x
    let S := kerrNUTSigma a₀ n₀ x.val; let D := kerrNUTDelta M₀ a₀ n₀ x.val; let P := kerrNUTP x.val
    kerrNUTRationalFrame a₀ n₀ k x = match k with
      | 0 => (S / Real.sqrt 2 * (D / (2 * S) + 1)) • e 0 -
          (S / Real.sqrt 2 * (D / (2 * S) - 1)) • e 1
      | 1 => (1 / Real.sqrt 2) • (e 1 - e 0)
      | 2 => Real.sqrt (S / P) • e 2 | 3 => Real.sqrt (P * S) • e 3 := by
  have hS := kerrNUTSigma_pos x.property; have hP := kerrNUTP_pos x.property
  have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set S := kerrNUTSigma a₀ n₀ x.val; set D := kerrNUTDelta M₀ a₀ n₀ x.val; set P := kerrNUTP x.val
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp only [kerrNUTLorentzBasis_apply, kerrNUTLorentzFrame_def, smul_add, smul_smul]
    rw [sub_eq_add_neg, neg_add, ← neg_smul, ← neg_smul, add_add_add_comm, ← add_smul, ← add_smul,
      show S / Real.sqrt 2 * (D / (2 * S) + 1) * (1 / Real.sqrt 2 * S⁻¹) +
          -(S / Real.sqrt 2 * (D / (2 * S) - 1) * (1 / Real.sqrt 2 * S⁻¹)) = 1 by
        field_simp [hS.ne', hrt2]; rw [h2]; ring,
      show S / Real.sqrt 2 * (D / (2 * S) + 1) * (1 / Real.sqrt 2 * (D / (2 * S) - 1)) +
          -(S / Real.sqrt 2 * (D / (2 * S) - 1) * (1 / Real.sqrt 2 * (D / (2 * S) + 1))) = 0 by
        ring, one_smul, zero_smul, add_zero]
  · simp only [kerrNUTLorentzBasis_apply, kerrNUTLorentzFrame_def]
    rw [← smul_sub, smul_smul, add_sub_add_left_eq_sub, ← sub_smul, smul_smul,
      show (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * ((D / (2 * S) + 1) - (D / (2 * S) - 1)) = 1 by
        field_simp [hrt2]; rw [h2]; ring, one_smul]
  · simp only [kerrNUTLorentzBasis_apply, kerrNUTLorentzFrame_def, smul_smul]
    rw [← Real.sqrt_mul (div_pos hS hP).le,
      show S / P * (P / S) = 1 by field_simp [hS.ne', hP.ne'], Real.sqrt_one, one_smul]
  · simp only [kerrNUTLorentzBasis_apply, kerrNUTLorentzFrame_def, smul_smul]
    rw [mul_one_div_cancel (Real.sqrt_pos.mpr (mul_pos hP hS)).ne', one_smul]

private lemma selfDualMetricG_kerrNUTRationalFrame_01_eval (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) (k l : Fin 4) :
    selfDualMetricG (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTRationalFrame a₀ n₀ 0 x) (kerrNUTRationalFrame a₀ n₀ 1 x)
        (kerrNUTRationalFrame a₀ n₀ k x) (kerrNUTRationalFrame a₀ n₀ l x) =
      (kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 2 * lorentz01Val k l := by
  have hS := kerrNUTSigma_pos x.property; have hP := kerrNUTP_pos x.property
  have hSC : (kerrNUTSigma a₀ n₀ x.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  rw [show selfDualMetricG (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
      (kerrNUTRationalFrame a₀ n₀ 0 x) (kerrNUTRationalFrame a₀ n₀ 1 x)
      (kerrNUTRationalFrame a₀ n₀ k x) (kerrNUTRationalFrame a₀ n₀ l x) =
      (kerrNUTSigma a₀ n₀ x.val : ℂ) *
        selfDualMetricG (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
          (kerrNUTLorentzBasis M₀ a₀ n₀ x 0) (kerrNUTLorentzBasis M₀ a₀ n₀ x 1)
          (kerrNUTRationalFrame a₀ n₀ k x) (kerrNUTRationalFrame a₀ n₀ l x) by
    rw [selfDualMetricG_kerrNUTRationalFrame_01, ← mul_assoc, mul_inv_cancel₀ hSC, one_mul],
    kerrNUTRationalFrame_eq_lorentz M₀ a₀ n₀ x k, kerrNUTRationalFrame_eq_lorentz M₀ a₀ n₀ x l]
  have hG01 := selfDualMetricG_lorentz01_eval (ingoingKerrNUTMetric M₀ a₀ n₀)
    (kerrNUTOrientation a₀ n₀) x (kerrNUTLorentzBasis M₀ a₀ n₀ x)
    (kerrNUTLorentzBasis_orientation M₀ a₀ n₀ x) (ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x)
  have hrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hSP : (Real.sqrt (kerrNUTSigma a₀ n₀ x.val / kerrNUTP x.val) : ℂ) *
      (Real.sqrt (kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val) : ℂ) =
          (kerrNUTSigma a₀ n₀ x.val : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_pos hS hP).le,
      show kerrNUTSigma a₀ n₀ x.val / kerrNUTP x.val * (kerrNUTP x.val * kerrNUTSigma a₀ n₀ x.val) =
        kerrNUTSigma a₀ n₀ x.val ^ 2 by field_simp [hP.ne'], Real.sqrt_sq hS.le]
  have hrt2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    field_simp [hrt2ne]; rw [hrt2]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases l with rfl | rfl | rfl | rfl <;>
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Complex.real_smul,
      hG01, lorentz01Val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
    try ring1
  · push_cast; linear_combination -(kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 2 * hinv2
  · push_cast; linear_combination (kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 2 * hinv2
  · linear_combination -Complex.I / 2 * (kerrNUTSigma a₀ n₀ x.val : ℂ) * hSP
  · linear_combination Complex.I / 2 * (kerrNUTSigma a₀ n₀ x.val : ℂ) * hSP

private lemma kerrNUT_selfDual01_contract_gradW_basis (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (k : Fin 4) :
    (∑ p : Fin 4,
      selfDualMetricG (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTRationalFrame a₀ n₀ 0 x) (kerrNUTRationalFrame a₀ n₀ 1 x)
        (kerrNUTRationalFrame a₀ n₀ k x)
        (((ingoingKerrNUTMetric M₀ a₀ n₀ x).toBilinForm.dualBasis
          ((ingoingKerrNUTMetric M₀ a₀ n₀).nondegenerate x) (kerrNUTRationalBasis a₀ n₀ x)) p) *
      gradWeylScalarW (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (kerrNUTRationalBasis a₀ n₀ x p)) =
      ((kerrNUTSigma a₀ n₀ x.val : ℂ) *
        (3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
          ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4) / 2) *
        (((kerrNUTSigma a₀ n₀ x.val)⁻¹ * ingoingKerrNUTMetric M₀ a₀ n₀ x
          (kerrNUTRationalFrame a₀ n₀ 0 x - a₀ • kerrNUTRationalFrame a₀ n₀ 3 x)
          (kerrNUTRationalFrame a₀ n₀ k x) : ℝ) : ℂ) := by
  have hsig : (kerrNUTSigma a₀ n₀ x.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kerrNUTSigma_ne_zero x.property)
  have hz : ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ≠ 0 := kerrNUT_zeta_ne_zero x
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, kerrNUTRationalBasis_apply, gradWeylScalarW_kerrNUTRationalFrame,
    mul_zero, add_zero, zero_add, dualBasis_kerrNUTRationalBasis, map_add, map_smul,
    Complex.real_smul, selfDualMetricG_kerrNUTRationalFrame_01_eval, map_sub, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, ingoingKerrNUTMetric_rationalFrame]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [lorentz01Val, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  · set c0 : ℂ := (M₀ : ℂ) + Complex.I * (n₀ : ℂ)
    set ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)
    push_cast; field_simp [hsig, hz]; ring
  · set c0 : ℂ := (M₀ : ℂ) + Complex.I * (n₀ : ℂ)
    set ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)
    push_cast; field_simp [hsig, hz]; ring
  · set c0 : ℂ := (M₀ : ℂ) + Complex.I * (n₀ : ℂ)
    set ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)
    push_cast; field_simp [hsig, hz]; ring
  · set c0 : ℂ := (M₀ : ℂ) + Complex.I * (n₀ : ℂ)
    set ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)
    push_cast; field_simp [hsig, hz]
    linear_combination (kerrNUTSigma a₀ n₀ x.val : ℂ) * c0 * (kerrNUTP x.val : ℂ) * (a₀ : ℂ) *
      Complex.I_sq

/-- Closed-form rank-one formula for `kerrWeylGradBilin` on `ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem kerrWeylGradBilin_ingoingKerrNUTMetric_apply (M₀ a₀ n₀ : ℝ) (x : kerrNUTDomain a₀ n₀)
    (a c : TangentSpace 𝓘(ℝ, E4) x) :
    let φ : TangentSpace 𝓘(ℝ, E4) x → ℝ := fun u ↦
      (kerrNUTSigma a₀ n₀ x.val)⁻¹ * ingoingKerrNUTMetric M₀ a₀ n₀ x
        (kerrNUTRationalFrame a₀ n₀ 0 x - a₀ • kerrNUTRationalFrame a₀ n₀ 3 x) u
    kerrWeylGradBilin (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x a c =
      -(27 / 2 : ℂ) * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) ^ 3 /
        ((x.val 1 : ℂ) +
            Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 11 * ((φ a * φ c : ℝ) : ℂ) := by
  let g := ingoingKerrNUTMetric M₀ a₀ n₀; let o := kerrNUTOrientation a₀ n₀
  let B := kerrNUTRationalBasis a₀ n₀ x; let U := fun k ↦ kerrNUTRationalFrame a₀ n₀ k x
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) B
  let lam : ℂ := 3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
    ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4
  let φ : TangentSpace 𝓘(ℝ, E4) x →ₗ[ℝ] ℝ :=
    (kerrNUTSigma a₀ n₀ x.val)⁻¹ • (g x (U 0 - a₀ • U 3)).toLinearMap
  have hsig : (kerrNUTSigma a₀ n₀ x.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kerrNUTSigma_ne_zero x.property)
  have hz : ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ≠ 0 := kerrNUT_zeta_ne_zero x
  have hψ (u : TangentSpace 𝓘(ℝ, E4) x) :
      (∑ p : Fin 4, selfDualMetricG g o x (U 0) (U 1) u (d p) * gradWeylScalarW g o x (B p)) =
        ((kerrNUTSigma a₀ n₀ x.val : ℂ) * lam / 2) * (φ u : ℂ) := by
    let LHS : TangentSpace 𝓘(ℝ, E4) x →ₗ[ℝ] ℂ :=
      ∑ p : Fin 4, gradWeylScalarW g o x (B p) • (selfDualMetricG g o x (U 0) (U 1)).flip (d p)
    let RHS : TangentSpace 𝓘(ℝ, E4) x →ₗ[ℝ] ℂ :=
      ((kerrNUTSigma a₀ n₀ x.val : ℂ) * lam / 2) • (Complex.ofRealCLM.toLinearMap.comp φ)
    have hLR : LHS = RHS := B.ext fun k ↦ by
      have hk := kerrNUT_selfDual01_contract_gradW_basis M₀ a₀ n₀ x k
      simp only [LHS, RHS, φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, smul_eq_mul]
      rw [show B k = U k from kerrNUTRationalBasis_apply a₀ n₀ x k]
      simpa only [mul_comm (gradWeylScalarW g o x _)] using hk
    simpa only [LHS, RHS, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, smul_eq_mul,
      mul_comm (gradWeylScalarW g o x _)] using
      congrArg (fun L : TangentSpace 𝓘(ℝ, E4) x →ₗ[ℝ] ℂ ↦ L u) hLR
  rw [kerrWeylGradBilin_def, weylContractionBilin_eq_sum_dualBasis g o x B]
  have hdiff (p q : Fin 4) :
      selfDualWeyl g o x a (d p) c (d q) -
        weylScalarW g o x * selfDualMetricG g o x a (d p) c (d q) =
        (6 * kerrNUTWeylW M₀ a₀ n₀ x.val / (kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 2) *
          selfDualMetricG g o x (U 0) (U 1) a (d p) * selfDualMetricG g o x (U 0) (U 1) c (d q)
            := by
    rw [weylScalarW_ingoingKerrNUTMetric_eq_kerrNUTWeylW,
      selfDualWeyl_ingoingKerrNUTMetric_eq M₀ a₀ n₀ x a (d p) c (d q)]; ring
  change (∑ p : Fin 4, ∑ q : Fin 4,
      (selfDualWeyl g o x a (d p) c (d q) -
        weylScalarW g o x * selfDualMetricG g o x a (d p) c (d q)) *
      gradWeylScalarW g o x (B p) * gradWeylScalarW g o x (B q)) = _
  simp_rw [hdiff]
  rw [show (∑ p : Fin 4, ∑ q : Fin 4,
        (6 * kerrNUTWeylW M₀ a₀ n₀ x.val / (kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 2) *
          selfDualMetricG g o x (U 0) (U 1) a (d p) * selfDualMetricG g o x (U 0) (U 1) c (d q) *
          gradWeylScalarW g o x (B p) * gradWeylScalarW g o x (B q)) =
      (6 * kerrNUTWeylW M₀ a₀ n₀ x.val / (kerrNUTSigma a₀ n₀ x.val : ℂ) ^ 2) *
        (∑ p : Fin 4, selfDualMetricG g o x (U 0) (U 1) a (d p) * gradWeylScalarW g o x (B p)) *
        (∑ q : Fin 4, selfDualMetricG g o x (U 0) (U 1) c (d q) * gradWeylScalarW g o x (B q)) by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact sum2_congr fun _ _ ↦ by ring,
    hψ a, hψ c, kerrNUTWeylW_def]
  simp only [φ, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    Complex.ofReal_mul, lam]
  field_simp [hsig, hz]; ring

/-- For all `(M₀, a₀, n₀)`, `kerrWeylGradBilin` of `ingoingKerrNUTMetric` is rank-one. -/
theorem isComplexSymmetricRankOne_kerrWeylGradBilin_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) :
    IsComplexSymmetricRankOne
      (kerrWeylGradBilin (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x) :=
  isComplexSymmetricRankOne_of_eq_mul_real_prod
    (-(27 / 2 : ℂ) * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) ^ 3 /
      ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 11)
    (fun u ↦ (kerrNUTSigma a₀ n₀ x.val)⁻¹ * ingoingKerrNUTMetric M₀ a₀ n₀ x
      (kerrNUTRationalFrame a₀ n₀ 0 x - a₀ • kerrNUTRationalFrame a₀ n₀ 3 x) u)
    (kerrWeylGradBilin_ingoingKerrNUTMetric_apply M₀ a₀ n₀ x)

/-- For all `(M₀, a₀, n₀)`, `conformalKerrBilin` of `ingoingKerrNUTMetric` is rank-one. -/
theorem isComplexSymmetricRankOne_conformalKerrBilin_ingoingKerrNUTMetric (M₀ a₀ n₀ : ℝ)
    (x : kerrNUTDomain a₀ n₀) :
    IsComplexSymmetricRankOne
      (conformalKerrBilin (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x) := by
  rw [conformalKerrBilin_eq_kerrWeylGradBilin_of_isEinstein
    (isEinstein_ingoingKerrNUTMetric M₀ a₀ n₀)]
  exact isComplexSymmetricRankOne_kerrWeylGradBilin_ingoingKerrNUTMetric M₀ a₀ n₀ x

private lemma kerr_zeta_star_eq (a₀ : ℝ) (x : kerrNUTDomain a₀ 0) :
    let ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ 0 x.val : ℂ)
    ζ * star ζ = (kerrNUTSigma a₀ 0 x.val : ℂ) ∧ Complex.normSq ζ = kerrNUTSigma a₀ 0 x.val := by
  refine ⟨?_, ?_⟩
  · simp only [kerrNUTSigma_def, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [kerrNUTSigma_def, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im]; ring

private lemma kerrNutScalar_ingoingKerrMetric_eq (M₀ a₀ : ℝ) (x : kerrNUTDomain a₀ 0) :
    kerrNutScalar
      (weylScalarW (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x)
      (weylGradSqScalar (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x) =
    ((729 * M₀ ^ 14 * (kerrNUTDelta M₀ a₀ 0 x.val - a₀ ^ 2 * kerrNUTP x.val) ^ 3 /
      kerrNUTSigma a₀ 0 x.val ^ 27 : ℝ) : ℂ) := by
  rw [kerrNutScalar_def, weylScalarW_ingoingKerrNUTMetric_eq_kerrNUTWeylW,
    weylGradSqScalar_ingoingKerrNUTMetric, kerrNUTWeylW_def]
  set S := kerrNUTSigma a₀ 0 x.val; set D := kerrNUTDelta M₀ a₀ 0 x.val - a₀ ^ 2 * kerrNUTP x.val
  set ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ 0 x.val : ℂ)
  have hζ : ζ ≠ 0 := kerrNUT_zeta_ne_zero x
  have hζs : (starRingEnd ℂ) ζ ≠ 0 := star_ne_zero.mpr hζ
  have hS : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kerrNUTSigma_ne_zero x.property)
  have hζstar : ζ * (starRingEnd ℂ) ζ = (S : ℂ) := (kerr_zeta_star_eq a₀ x).1
  have h24 : (ζ ^ 8) ^ 3 * ((starRingEnd ℂ) ζ ^ 3) ^ 8 = (S : ℂ) ^ 24 := by
    rw [← hζstar, mul_pow]; ring
  simp only [Complex.star_def, map_div₀, map_neg, map_pow, Complex.conj_ofReal,
    Complex.ofReal_zero, mul_zero, add_zero]; push_cast
  rw [div_pow, div_pow, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero hS (pow_ne_zero 8 hζ)))
      (pow_ne_zero 8 (pow_ne_zero 3 hζs))) (pow_ne_zero 27 hS)]
  calc (9 * (M₀ : ℂ) ^ 2 * (D : ℂ)) ^ 3 * (-(M₀ : ℂ)) ^ 8 * (S : ℂ) ^ 27
      = 729 * (M₀ : ℂ) ^ 14 * (D : ℂ) ^ 3 * ((S : ℂ) ^ 3 * (S : ℂ) ^ 24) := by ring
    _ = _ := by rw [← h24]; ring

/-- On the ingoing Kerr family (`n₀ = 0`), `kerrNutScalar w Z` is purely real. -/
theorem kerrNutScalar_ingoingKerrMetric_im_eq_zero (M₀ a₀ : ℝ) (x : kerrNUTDomain a₀ 0) :
    (kerrNutScalar
      (weylScalarW (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x)
      (weylGradSqScalar (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x)).im = 0 := by
  rw [kerrNutScalar_ingoingKerrMetric_eq, Complex.ofReal_im]

/-- On the non-flat ingoing Kerr family (`n₀ = 0, M₀ ≠ 0`), `kerrSignCondition w Z` holds
everywhere (both off and on the ergosphere `Σ = 2 M₀ r`). -/
theorem kerrSignCondition_ingoingKerrMetric {M₀ : ℝ} (hM : M₀ ≠ 0) (a₀ : ℝ)
    (x : kerrNUTDomain a₀ 0) :
    kerrSignCondition
      (weylScalarW (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x)
      (weylGradSqScalar (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x) := by
  set S := kerrNUTSigma a₀ 0 x.val; set D := kerrNUTDelta M₀ a₀ 0 x.val - a₀ ^ 2 * kerrNUTP x.val
  set ζ : ℂ := (x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ 0 x.val : ℂ)
  have hS : S ≠ 0 := (kerrNUTSigma_pos x.property).ne'
  have hSC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
  have hζ : ζ ≠ 0 := kerrNUT_zeta_ne_zero x
  have hζs : (starRingEnd ℂ) ζ ≠ 0 := star_ne_zero.mpr hζ
  have hζstar : ζ * (starRingEnd ℂ) ζ = (S : ℂ) := (kerr_zeta_star_eq a₀ x).1
  have hnormζ : Complex.normSq ζ = S := (kerr_zeta_star_eq a₀ x).2
  have hD : D = S - 2 * M₀ * x.val 1 := by
    simp only [D, S, kerrNUTDelta_def, kerrNUTP_def, kerrNUTSigma_def, kerrNUTRho_def]; ring
  have hden : kerrDenomScalar
      (weylScalarW (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x)
      (weylGradSqScalar (ingoingKerrNUTMetric M₀ a₀ 0) (kerrNUTOrientation a₀ 0) x) =
      -81 * M₀ ^ 4 * D / S ^ 9 := by
    rw [kerrDenomScalar_def, weylScalarW_ingoingKerrNUTMetric_eq_kerrNUTWeylW,
      weylGradSqScalar_ingoingKerrNUTMetric, kerrNUTWeylW_def]
    have hc : (-((M₀ : ℂ) + Complex.I * (0 : ℝ)) / ζ ^ 3) ^ 3 *
        star (9 * ((M₀ : ℂ) + Complex.I * (0 : ℝ)) ^ 2 * (D : ℂ) / ((S : ℂ) * ζ ^ 8)) =
        ((-9 * M₀ ^ 5 * D / S ^ 10 : ℝ) : ℂ) * star ζ := by
      simp only [Complex.star_def, map_div₀, map_mul, map_pow, map_ofNat,
        Complex.conj_ofReal, Complex.ofReal_zero, mul_zero, add_zero]; push_cast
      rw [div_pow, div_mul_div_comm, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 (pow_ne_zero 3 hζ))
          (mul_ne_zero hSC (pow_ne_zero 8 hζs))) (pow_ne_zero 10 hSC)]
      have h9 : (ζ ^ 3) ^ 3 * ((starRingEnd ℂ) ζ) ^ 8 = (S : ℂ) ^ 8 * ζ := by
        rw [← hζstar, mul_pow]; ring
      calc (-(M₀ : ℂ)) ^ 3 * (9 * (M₀ : ℂ) ^ 2 * (D : ℂ)) * (S : ℂ) ^ 10
          = -9 * (M₀ : ℂ) ^ 5 * (D : ℂ) * (starRingEnd ℂ) ζ *
              ((S : ℂ) * ((S : ℂ) ^ 8 * ζ)) := by rw [← hζstar]; ring
        _ = _ := by rw [← h9]; ring
    have hre1 : ((-((M₀ : ℂ) + Complex.I * (0 : ℝ)) / ζ ^ 3) ^ 3 *
        star (9 * ((M₀ : ℂ) + Complex.I * (0 : ℝ)) ^ 2 * (D : ℂ) / ((S : ℂ) * ζ ^ 8))).re =
        -9 * M₀ ^ 5 * D * x.val 1 / S ^ 10 := by
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.star_def, Complex.conj_re]
      simp only [ζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring
    have hns : Complex.normSq (9 * ((M₀ : ℂ) + Complex.I * (0 : ℝ)) ^ 2 * (D : ℂ) /
        ((S : ℂ) * ζ ^ 8)) = 81 * M₀ ^ 4 * D ^ 2 / S ^ 10 := by
      simp only [Complex.ofReal_zero, mul_zero, add_zero, map_div₀, map_mul, map_pow,
        Complex.normSq_ofReal, show Complex.normSq (9 : ℂ) = 81 by norm_num]
      rw [hnormζ]; field_simp [hS]
    rw [hre1, hns, hD]; field_simp [hS]; ring
  rw [kerrSignCondition_iff, kerrNutScalar_ingoingKerrMetric_eq, Complex.ofReal_re, hden]
  refine ⟨fun hne ↦ ?_, fun h0 ↦ ?_⟩
  · have hDne : D ≠ 0 := fun hD0 ↦ hne (by simp [hD0])
    rw [show (729 * M₀ ^ 14 * D ^ 3 / S ^ 27) / (-81 * M₀ ^ 4 * D / S ^ 9) ^ 3 =
      -(M₀ ^ 2 / 729) by field_simp [hM, hDne, hS]; ring]
    exact neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hM) (by norm_num))
  · have hD0 : D = 0 := ((mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
      (pow_ne_zero 9 hS))).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hM)))
    change 729 * M₀ ^ 14 * D ^ 3 / S ^ 27 = 0; simp [hD0]

/-- Non-annihilation of the principal timelike 2-plane on ingoing Kerr--NUT whenever
`M₀ ≠ 0 ∨ n₀ ≠ 0`. -/
theorem not_isAnnihilatingPrincipalVMinus_ingoingKerrNUTMetric {M₀ a₀ n₀ : ℝ}
    (hMn : M₀ ≠ 0 ∨ n₀ ≠ 0) (x : kerrNUTDomain a₀ n₀) :
    ¬ IsAnnihilatingPrincipalVMinus (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x
        (conformalWeylOneForm (ingoingKerrNUTMetric M₀ a₀ n₀) (kerrNUTOrientation a₀ n₀) x) := by
  let g := ingoingKerrNUTMetric M₀ a₀ n₀; let o := kerrNUTOrientation a₀ n₀
  let e := kerrNUTLorentzBasis M₀ a₀ n₀ x; let U1 := kerrNUTRationalFrame a₀ n₀ 1 x
  have hgx : g.signature x = (3, 1) :=
    (isLorentzianMetric_iff 3 g).mp (isLorentzianMetric_ingoingKerrNUTMetric M₀ a₀ n₀) x
  have he := ingoingKerrNUTMetric_lorentzBasis M₀ a₀ n₀ x
  have hori := kerrNUTLorentzBasis_orientation M₀ a₀ n₀ x
  let Φ₀ : SelfDualBivector g o x :=
    ⟨selfDualMetricG g o x (e 0) (e 1), selfDualMetricG_mem_selfDualBivector g o hgx (e 0) (e 1)⟩
  have hker : Φ₀ ∈ LinearMap.ker (selfDualWeylEndo g o x +
      (2 * weylScalarW g o x) • (1 : Module.End ℂ (SelfDualBivector g o x))) := by
    have hsq : ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
        selfDualMetricG g o x (e 0) (e 1) (e p) (e q) *
          selfDualMetricG g o x (e 0) (e 1) (e p) (e q) = -1 := by
      simp only [Fin.sum_univ_four, Fin.isValue, selfDualMetricG_lorentz01_eval g o x e hori he,
        lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
      norm_num; ring_nf; simp only [Complex.I_sq]; ring
    rw [LinearMap.mem_ker]; refine Subtype.ext (e.ext fun a ↦ e.ext fun b ↦ ?_)
    change (selfDualWeylEndo g o x Φ₀).val (e a) (e b) +
      2 * weylScalarW g o x * selfDualMetricG g o x (e 0) (e 1) (e a) (e b) = 0
    rw [selfDualWeylEndo_eq_sum_lorentzBasis g o hgx e he,
      weylScalarW_ingoingKerrNUTMetric_eq_kerrNUTWeylW]
    have hW (p q : Fin 4) : selfDualWeyl g o x (e a) (e b) (e p) (e q) =
        kerrNUTWeylW M₀ a₀ n₀ x.val * (selfDualMetricG g o x (e a) (e b) (e p) (e q) +
          6 * selfDualMetricG g o x (e 0) (e 1) (e a) (e b) *
            selfDualMetricG g o x (e 0) (e 1) (e p) (e q)) :=
      selfDualWeyl_ingoingKerrNUTMetric_lorentz_eq M₀ a₀ n₀ x (e a) (e b) (e p) (e q)
    dsimp only [Φ₀]; simp_rw [hW]
    rw [show (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
          (kerrNUTWeylW M₀ a₀ n₀ x.val * (selfDualMetricG g o x (e a) (e b) (e p) (e q) +
            6 * selfDualMetricG g o x (e 0) (e 1) (e a) (e b) *
              selfDualMetricG g o x (e 0) (e 1) (e p) (e q))) *
          selfDualMetricG g o x (e 0) (e 1) (e p) (e q) =
        kerrNUTWeylW M₀ a₀ n₀ x.val * ((1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4,
            (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
            selfDualMetricG g o x (e a) (e b) (e p) (e q) * Φ₀.val (e p) (e q)) +
        3 * kerrNUTWeylW M₀ a₀ n₀ x.val * selfDualMetricG g o x (e 0) (e 1) (e a) (e b) *
          (∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
            selfDualMetricG g o x (e 0) (e 1) (e p) (e q) *
              selfDualMetricG g o x (e 0) (e 1) (e p) (e q)) by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact sum2_congr fun _ _ ↦ by ring,
      selfDualMetricG_contract_mem_selfDual g o e he Φ₀ a b, hsq]; dsimp only [Φ₀]; ring
  have hcontr := principalVMinusContraction_selfDualMetricG_lorentz01 g o x e hori he
    (gradWeylScalarW g o x)
  have hU1 : U1 = (1 / Real.sqrt 2) • (e 1 - e 0) := kerrNUTRationalFrame_eq_lorentz M₀ a₀ n₀ x 1
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hlin : gradWeylScalarW g o x (e 1) - gradWeylScalarW g o x (e 0) =
      (Real.sqrt 2 : ℂ) * gradWeylScalarW g o x U1 := by
    have h1 := congrArg (gradWeylScalarW g o x) hU1
    rw [map_smul, map_sub, Complex.real_smul] at h1; rw [h1]; push_cast; field_simp [hrt2]
  intro hAnn
  have h0 := (isAnnihilatingPrincipalVMinus_def g o x (conformalWeylOneForm g o x)).mp hAnn Φ₀ hker
    U1
  have hval : principalVMinusContraction g x Φ₀.val (conformalWeylOneForm g o x) U1 =
      2 * gradWeylScalarW g o x U1 := by
    rw [conformalWeylOneForm_ingoingKerrNUTMetric, hU1, principalVMinusContraction_smul_vec,
      sub_eq_add_neg, principalVMinusContraction_add_vec, ← neg_one_smul ℝ (e 0),
      principalVMinusContraction_smul_vec]
    dsimp only [Φ₀]
    rw [show principalVMinusContraction g x (selfDualMetricG g o x (e 0) (e 1))
        (gradWeylScalarW g o x) (e 1) = 2 * gradWeylScalarW g o x (e 1) by simpa using hcontr 1,
      show principalVMinusContraction g x (selfDualMetricG g o x (e 0) (e 1))
        (gradWeylScalarW g o x) (e 0) = 2 * gradWeylScalarW g o x (e 0) by simpa using hcontr 0,
      show ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (2 * gradWeylScalarW g o x (e 1) + ((-1 : ℝ) : ℂ) * (2 * gradWeylScalarW g o x (e 0))) =
      2 * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (gradWeylScalarW g o x (e 1) - gradWeylScalarW g o x (e 0)) by push_cast; ring, hlin,
      neg_one_smul, ← sub_eq_add_neg, ← hU1]
    push_cast; field_simp [hrt2]
  rw [hval, show gradWeylScalarW g o x U1 = 3 * ((M₀ : ℂ) + Complex.I * (n₀ : ℂ)) /
    ((x.val 1 : ℂ) + Complex.I * (kerrNUTRho a₀ n₀ x.val : ℂ)) ^ 4 from
    gradWeylScalarW_kerrNUTRationalFrame M₀ a₀ n₀ x 1] at h0
  have hMnC : (M₀ : ℂ) + Complex.I * (n₀ : ℂ) ≠ 0 := fun hc ↦
    hMn.elim (fun h ↦ h (by simpa using congrArg Complex.re hc))
      (fun h ↦ h (by simpa using congrArg Complex.im hc))
  exact mul_ne_zero two_ne_zero
    (div_ne_zero (mul_ne_zero (by norm_num) hMnC) (pow_ne_zero 4 (kerrNUT_zeta_ne_zero x))) h0

end KerrNUTInvariants

/-! ### 2. Closed-Form Ehlers--Kundt Type B1 Invariants and Non-Embedding Obstructions -/

section EhlersKundtB1Invariants

private lemma ek_r_gt {m : ℝ} (x : ehlersKundtB1Domain m) : 2 * m < x.val 1 :=
  (mem_ehlersKundtB1Domain_iff m x.val).mp x.property

private lemma ek_r_pos {m : ℝ} (hm : 0 < m) (x : ehlersKundtB1Domain m) : 0 < x.val 1 :=
  lt_trans (by positivity) (ek_r_gt x)

private lemma ek_f_pos {m : ℝ} (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    0 < 1 - 2 * m / x.val 1 := sub_pos.mpr ((div_lt_one (ek_r_pos hm x)).mpr (ek_r_gt x))

/-- Closed-form exterior differential `gradWeylScalarW` of `ehlersKundtB1Metric m hm`. -/
theorem gradWeylScalarW_ehlersKundtB1Metric_apply (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) (v : TangentSpace 𝓘(ℝ, E4) x) :
    gradWeylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x v =
      ((3 * m / x.val 1 ^ 4 * mvfderiv 𝓘(ℝ, E4) Subtype.val x v 1 : ℝ) : ℂ) := by
  have hr : x.val 1 ≠ 0 := (ek_r_pos hm x).ne'
  have hre : (fun y : ehlersKundtB1Domain m ↦
      (weylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) y).re) =
      (fun z : E4 ↦ -(m / z 1 ^ 3)) ∘ Subtype.val :=
    funext fun y ↦ by rw [weylScalarW_ehlersKundtB1Metric m hm y]; norm_cast
  have him : (fun y : ehlersKundtB1Domain m ↦
      (weylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) y).im) = fun _ ↦ 0 :=
    funext fun y ↦ by rw [weylScalarW_ehlersKundtB1Metric m hm y]; norm_cast
  have hd : HasFDerivAt (fun z : E4 ↦ -(m / z 1 ^ 3)) ((3 * m / x.val 1 ^ 4) • proj4 1) x.val := by
    have hpow : HasDerivAt (fun t : ℝ ↦ -(m * (t ^ 3)⁻¹)) (3 * m / x.val 1 ^ 4) (x.val 1) := by
      have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x.val 1 ^ 2) (x.val 1) := by
        simpa using hasDerivAt_pow 3 (x.val 1)
      convert ((h3.inv (pow_ne_zero 3 hr)).const_mul m).neg using 1; field_simp [hr]
    exact (hpow.comp_hasFDerivAt x.val (proj4 1).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [proj4, div_eq_mul_inv])
  have hsub : MDiffAt (Subtype.val : ehlersKundtB1Domain m → E4) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, E4)) (U := ehlersKundtB1Domain m) (n := ∞)).mdifferentiableAt
      (by simp)
  rw [gradWeylScalarW_apply, hre, him, mvfderiv_const, _root_.zero_apply, Complex.ofReal_zero,
    mul_zero, add_zero, TauCeti.mvfderiv_comp_apply_of_differentiableAt hd.differentiableAt hsub,
    hd.fderiv]
  simp only [_root_.smul_apply, proj4, EuclideanSpace.coe_proj, smul_eq_mul]

/-- Closed-form evaluation of `gradWeylScalarW` on `ehlersKundtB1Frame m hm`. -/
theorem gradWeylScalarW_ehlersKundtB1Frame (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m)
    (i : Fin 4) :
    gradWeylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x
        (ehlersKundtB1Frame m hm i x) =
      if i = 1 then ((3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1) : ℝ) : ℂ) else 0 := by
  rw [gradWeylScalarW_ehlersKundtB1Metric_apply, ehlersKundtB1Frame_def, map_smul,
    TauCeti.Manifold.mvfderiv_subtype_val_apply]
  have hsingle (k : Fin 4) :
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).symm (EuclideanSpace.single k 1)) : E4) =
      EuclideanSpace.single k 1 := by
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [hsingle, PiLp.smul_apply, smul_eq_mul]

/-- On `ehlersKundtB1Metric m hm`, `conformalWeylOneForm` equals `gradWeylScalarW`. -/
theorem conformalWeylOneForm_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    conformalWeylOneForm (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x =
      gradWeylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x :=
  conformalWeylOneForm_eq_gradWeylScalarW_of_isEinstein (isEinstein_ehlersKundtB1Metric m hm)
    (ehlersKundtB1Orientation m) x

/-- Closed-form quadratic gradient scalar `Z = 9 m^2 (r - 2m) / r^9` of `ehlersKundtB1Metric`. -/
theorem weylGradSqScalar_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    weylGradSqScalar (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x =
      ((9 * m ^ 2 * (x.val 1 - 2 * m) / x.val 1 ^ 9 : ℝ) : ℂ) := by
  have hr := (ek_r_pos hm x).ne'; have hf := (ek_f_pos hm x).le
  rw [weylGradSqScalar_def, covectorContraction_eq_sum_lorentzBasis _ _ (ehlersKundtB1Basis m hm x)
    (ehlersKundtB1Metric_basis m hm x)]
  simp only [Fin.sum_univ_four, Fin.isValue, ehlersKundtB1Basis_apply,
    gradWeylScalarW_ehlersKundtB1Frame, Fin.reduceEq, ↓reduceIte, lorentzSign4_one, mul_zero,
    add_zero, zero_add, Complex.ofReal_one, one_mul, ← Complex.ofReal_mul]
  refine congrArg ((↑) : ℝ → ℂ) ?_
  rw [show (3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1)) *
      (3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1)) =
    (3 * m / x.val 1 ^ 4) ^ 2 * Real.sqrt (1 - 2 * m / x.val 1) ^ 2 by ring, Real.sq_sqrt hf]
  field_simp [hr]; ring

/-- Closed-form conformal Kerr gradient square scalar `z` of `ehlersKundtB1Metric m hm`. -/
theorem conformalKerrGradSqScalar_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) :
    conformalKerrGradSqScalar (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x =
      ((9 * m ^ 2 * (x.val 1 - 2 * m) / x.val 1 ^ 9 : ℝ) : ℂ) := by
  rw [conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein
    (isEinstein_ehlersKundtB1Metric m hm), weylGradSqScalar_ehlersKundtB1Metric]

/-- Closed-form rank-one formula for `kerrWeylGradBilin` on `ehlersKundtB1Metric m hm`. -/
theorem kerrWeylGradBilin_ehlersKundtB1Metric_apply (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) (a c : TangentSpace 𝓘(ℝ, E4) x) :
    kerrWeylGradBilin (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x a c =
      ((27 * m ^ 3 * (x.val 1 - 2 * m) / (2 * x.val 1 ^ 12) : ℝ) : ℂ) *
        ((ehlersKundtB1Metric m hm x (ehlersKundtB1Frame m hm 2 x) a *
          ehlersKundtB1Metric m hm x (ehlersKundtB1Frame m hm 2 x) c : ℝ) : ℂ) := by
  let g := ehlersKundtB1Metric m hm; let o := ehlersKundtB1Orientation m
  let f := ehlersKundtB1Frame m hm
  have hr := (ek_r_pos hm x).ne'; have hf := (ek_f_pos hm x).le
  rw [kerrWeylGradBilin_def, weylContractionBilin_eq_sum_lorentzBasis g o x
    (ehlersKundtB1Basis m hm x) (ehlersKundtB1Metric_basis m hm x)]
  simp only [Fin.sum_univ_four, Fin.isValue, ehlersKundtB1Basis_apply,
    gradWeylScalarW_ehlersKundtB1Frame, Fin.reduceEq, ↓reduceIte, lorentzSign4_one, mul_zero,
    zero_mul, add_zero, zero_add, Complex.ofReal_one, one_mul]
  rw [selfDualWeyl_ehlersKundtB1Metric_apply m hm x a (f 1 x) c (f 1 x),
    weylScalarW_ehlersKundtB1Metric m hm x]
  dsimp only [g, f]
  simp only [ehlersKundtB1Metric_frame, Fin.reduceEq, ↓reduceIte, lorentzSign4_one, mul_zero,
    mul_one, zero_sub, sub_self, Complex.ofReal_zero, add_zero, Complex.ofReal_neg]
  have hsq : ((3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1) : ℝ) : ℂ) *
      ((3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1) : ℝ) : ℂ) =
      ((9 * m ^ 2 * (x.val 1 - 2 * m) / x.val 1 ^ 9 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; refine congrArg ((↑) : ℝ → ℂ) ?_
    rw [show (3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1)) *
        (3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1)) =
      (3 * m / x.val 1 ^ 4) ^ 2 * Real.sqrt (1 - 2 * m / x.val 1) ^ 2 by ring, Real.sq_sqrt hf]
    field_simp [hr]; ring
  rw [show (((m / x.val 1 ^ 3 : ℝ) : ℂ) * ((3 / 2 : ℂ) * -(g x (f 2 x) a : ℂ) * -(g x (f 2 x) c : ℂ)
          - selfDualMetricG g o x a (f 1 x) c (f 1 x)) -
        -((m / x.val 1 ^ 3 : ℝ) : ℂ) * selfDualMetricG g o x a (f 1 x) c (f 1 x)) *
      ((3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1) : ℝ) : ℂ) *
      ((3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1) : ℝ) : ℂ) =
      ((3 / 2 : ℂ) * ((m / x.val 1 ^ 3 : ℝ) : ℂ) *
        (((3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1) : ℝ) : ℂ) *
          ((3 * m / x.val 1 ^ 4 * Real.sqrt (1 - 2 * m / x.val 1) : ℝ) : ℂ))) *
        ((g x (f 2 x) a * g x (f 2 x) c : ℝ) : ℂ) by simp only [Complex.ofReal_mul]; ring, hsq]
  push_cast; have hrC : (x.val 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  congr 1; field_simp [hrC]; ring

/-- `kerrWeylGradBilin` of `ehlersKundtB1Metric m hm` satisfies `IsComplexSymmetricRankOne`. -/
theorem isComplexSymmetricRankOne_kerrWeylGradBilin_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) :
    IsComplexSymmetricRankOne
      (kerrWeylGradBilin (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x) :=
  isComplexSymmetricRankOne_of_eq_mul_real_prod
    ((27 * m ^ 3 * (x.val 1 - 2 * m) / (2 * x.val 1 ^ 12) : ℝ) : ℂ)
    (fun u ↦ ehlersKundtB1Metric m hm x (ehlersKundtB1Frame m hm 2 x) u)
    (kerrWeylGradBilin_ehlersKundtB1Metric_apply m hm x)

/-- `conformalKerrBilin` of `ehlersKundtB1Metric m hm` satisfies `IsComplexSymmetricRankOne`. -/
theorem isComplexSymmetricRankOne_conformalKerrBilin_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) :
    IsComplexSymmetricRankOne
      (conformalKerrBilin (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x) := by
  rw [conformalKerrBilin_eq_kerrWeylGradBilin_of_isEinstein (isEinstein_ehlersKundtB1Metric m hm)]
  exact isComplexSymmetricRankOne_kerrWeylGradBilin_ehlersKundtB1Metric m hm x

/-- On `ehlersKundtB1Metric m hm`, `kerrNutScalar w Z` is purely real. -/
theorem kerrNutScalar_ehlersKundtB1Metric_im_eq_zero (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) :
    (kerrNutScalar
      (weylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x)
      (weylGradSqScalar (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x)).im = 0 := by
  rw [kerrNutScalar_def, weylScalarW_ehlersKundtB1Metric m hm x,
    weylGradSqScalar_ehlersKundtB1Metric m hm x]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Exact Ferrando--Sáez denominator `kerrDenomScalar w Z = -81 m^4 (r - 2m) / r^{17}`. -/
theorem kerrDenomScalar_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    kerrDenomScalar
      (weylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x)
      (weylGradSqScalar (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x) =
      -81 * m ^ 4 * (x.val 1 - 2 * m) / x.val 1 ^ 17 := by
  have hr := (ek_r_pos hm x).ne'
  rw [kerrDenomScalar_def, weylScalarW_ehlersKundtB1Metric m hm x,
    weylGradSqScalar_ehlersKundtB1Metric m hm x]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_ofReal]
  field_simp [hr]; ring

/-- On `ehlersKundtB1Metric m hm`, `kerrDenomScalar w Z < 0` everywhere. -/
theorem kerrDenomScalar_ehlersKundtB1Metric_neg (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    kerrDenomScalar
      (weylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x)
      (weylGradSqScalar (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x) < 0 := by
  rw [kerrDenomScalar_ehlersKundtB1Metric m hm x]
  have hr := ek_r_pos hm x; have hrm := sub_pos.mpr (ek_r_gt x)
  rw [show -81 * m ^ 4 * (x.val 1 - 2 * m) / x.val 1 ^ 17 =
    -(81 * m ^ 4 * (x.val 1 - 2 * m) / x.val 1 ^ 17) by ring]
  exact neg_lt_zero.mpr (by positivity)

/-- On `ehlersKundtB1Metric m hm`, `kerrSignCondition w Z` holds identically. -/
theorem kerrSignCondition_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) (x : ehlersKundtB1Domain m) :
    kerrSignCondition
      (weylScalarW (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x)
      (weylGradSqScalar (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x) := by
  have hr := (ek_r_pos hm x).ne'; have hrm : x.val 1 - 2 * m ≠ 0 := (sub_pos.mpr (ek_r_gt x)).ne'
  rw [kerrSignCondition_iff]
  refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (kerrDenomScalar_ehlersKundtB1Metric_neg m hm x).ne⟩
  rw [kerrDenomScalar_ehlersKundtB1Metric m hm x, kerrNutScalar_def,
    weylScalarW_ehlersKundtB1Metric m hm x, weylGradSqScalar_ehlersKundtB1Metric m hm x]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  have hden_ne : (-81 * m ^ 4 * (x.val 1 - 2 * m) / x.val 1 ^ 17) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hm.ne')) hrm)
      (pow_ne_zero 17 hr))
  rw [show (9 * m ^ 2 * (x.val 1 - 2 * m) / x.val 1 ^ 9) ^ 3 * (-(m / x.val 1 ^ 3)) ^ 8 /
      (-81 * m ^ 4 * (x.val 1 - 2 * m) / x.val 1 ^ 17) ^ 3 = -(m ^ 2 / 729) by
    rw [div_eq_iff hden_ne]; field_simp [hr]; ring]
  exact neg_lt_zero.mpr (by positivity)

/-- Principal timelike two-plane annihilation holds identically on `ehlersKundtB1Metric m hm`. -/
theorem isAnnihilatingPrincipalVMinus_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) :
    IsAnnihilatingPrincipalVMinus (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x
      (conformalWeylOneForm (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) x) := by
  let g := ehlersKundtB1Metric m hm; let o := ehlersKundtB1Orientation m
  let e := ehlersKundtB1Basis m hm x
  have hgx : g.signature x = (3, 1) :=
    (isLorentzianMetric_iff 3 g).mp (isLorentzianMetric_ehlersKundtB1Metric m hm) x
  have he := ehlersKundtB1Metric_basis m hm x; have hori := ehlersKundtB1Basis_orientation m hm x
  have hw0 : ((m / x.val 1 ^ 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hm.ne' (pow_ne_zero 3 (ek_r_pos hm x).ne'))
  rw [isAnnihilatingPrincipalVMinus_def]
  intro Φ hΦ u; obtain ⟨hΦ0, hΦs⟩ := (mem_selfDualBivector_iff g o x Φ.val).mp Φ.property
  have hanti (p q : Fin 4) : Φ.val (e p) (e q) = -Φ.val (e q) (e p) :=
    eq_neg_of_add_eq_zero_left (by simpa [hΦ0] using hΦ0 (e p + e q))
  have hsd (p q : Fin 4) :
      dualClosedC lorentzSign4 (fun i j ↦ Φ.val (e i) (e j)) p q =
          Complex.I * Φ.val (e p) (e q) := by
    have h1 := congrArg (fun Ψ : _ →ₗ[ℝ] _ →ₗ[ℝ] ℂ ↦ Ψ (e p) (e q)) hΦs
    rw [bivectorHodgeStar_eq_sum_lorentzBasis g o x e he,
      lorentzianVolumeForm_eq_det_of_lorentzBasis g o x e hori he] at h1
    simp only [LinearMap.smul_apply, smul_eq_mul] at h1
    rw [← h1, ← dualSumC_eq_dualClosedC lorentzSign4 _ hanti]
    congr 1; exact sum2_congr fun i j ↦ by rw [basis_det_eq_delta e, Complex.ofReal_intCast]
  have h23 : Φ.val (e 2) (e 3) = Complex.I * Φ.val (e 0) (e 1) := by
    simpa [dualClosedC, lorentzSign4_two, lorentzSign4_three] using hsd 0 1
  have h13 : Φ.val (e 1) (e 3) = -(Complex.I * Φ.val (e 0) (e 2)) := by
    have h := hsd 0 2; simp [dualClosedC, lorentzSign4_one, lorentzSign4_three] at h
    linear_combination -h
  have h12 : Φ.val (e 1) (e 2) = Complex.I * Φ.val (e 0) (e 3) := by
    simpa [dualClosedC, lorentzSign4_one, lorentzSign4_two] using hsd 0 3
  have hv {k : Fin 4} (hk : k = 1 ∨ k = 2) : Φ.val (e 0) (e k) = 0 := by
    have heig : (selfDualWeylEndo g o x Φ).val (e 0) (e k) +
        2 * weylScalarW g o x * Φ.val (e 0) (e k) = 0 := by
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, SetLike.val_smul,
        one_apply_eq_self, Submodule.coe_zero, LinearMap.zero_apply, smul_eq_mul] using
        congrArg (fun Ψ : SelfDualBivector g o x ↦ Ψ.val (e 0) (e k)) (LinearMap.mem_ker.mp hΦ)
    have hW (p q : Fin 4) : selfDualWeyl g o x (e 0) (e k) (e p) (e q) =
        -((m / x.val 1 ^ 3 : ℝ) : ℂ) * selfDualMetricG g o x (e 0) (e k) (e p) (e q) := by
      dsimp only [g, o, e]
      rw [selfDualWeyl_ehlersKundtB1Metric_apply m hm x]
      rcases hk with rfl | rfl <;>
        simp only [ehlersKundtB1Basis_apply, ehlersKundtB1Metric_frame, Fin.reduceEq, ↓reduceIte,
          mul_zero, zero_mul, sub_self, Complex.ofReal_zero, add_zero, zero_sub, mul_neg, neg_mul]
    have heval : (selfDualWeylEndo g o x Φ).val (e 0) (e k) =
        -((m / x.val 1 ^ 3 : ℝ) : ℂ) * Φ.val (e 0) (e k) := by
      rw [selfDualWeylEndo_eq_sum_lorentzBasis g o hgx e he]
      simp_rw [hW]
      rw [show (1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4, (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
            (-((m / x.val 1 ^ 3 : ℝ) : ℂ) * selfDualMetricG g o x (e 0) (e k) (e p) (e q)) *
            Φ.val (e p) (e q) =
          -((m / x.val 1 ^ 3 : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∑ p : Fin 4, ∑ q : Fin 4,
            (lorentzSign4 p : ℂ) * (lorentzSign4 q : ℂ) *
            selfDualMetricG g o x (e 0) (e k) (e p) (e q) * Φ.val (e p) (e q)) by
        simp only [Finset.mul_sum]; exact sum2_congr fun _ _ ↦ by ring,
        selfDualMetricG_contract_mem_selfDual g o e he Φ 0 k]
    rw [heval, weylScalarW_ehlersKundtB1Metric m hm x] at heig
    exact (mul_eq_zero.mp (by linear_combination -heig / 3 :
      ((m / x.val 1 ^ 3 : ℝ) : ℂ) * _ = 0)).resolve_left hw0
  set c : ℂ := Φ.val (e 0) (e 3)
  have hΦmat (p q : Fin 4) : Φ.val (e p) (e q) =
      match p, q with
      | 0, 3 => c | 3, 0 => -c
      | 1, 2 => Complex.I * c | 2, 1 => -(Complex.I * c) | _, _ => 0 := by
    have hv0 := hv (Or.inl rfl); have hv1 := hv (Or.inr rfl)
    rcases fin4_cases p with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases q with rfl | rfl | rfl | rfl <;>
      simp [hΦ0, hanti 1 0, hanti 2 0, hanti 3 0, hanti 2 1, hanti 3 1, hanti 3 2,
        h23, h13, h12, hv0, hv1, c]
  have hnorm : principalBivectorNormSq g x Φ.val = 4 * ‖c‖ ^ 2 := by
    rw [principalBivectorNormSq_eq_sum_lorentzBasis g x e he Φ.val,
      show (∑ i : Fin 4, ∑ j : Fin 4, (lorentzSign4 i : ℂ) * (lorentzSign4 j : ℂ) *
        Φ.val (e i) (e j) ^ 2) = -4 * c ^ 2 by
        simp only [Fin.sum_univ_four, Fin.isValue, hΦmat, lorentzSign4_zero, lorentzSign4_one,
          lorentzSign4_two, lorentzSign4_three]; push_cast; ring_nf; simp only [Complex.I_sq]; ring,
      norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
  have hform1 (a : Fin 4) : principalVMinusForm g x Φ.val (e a) (e 1) = 0 := by
    rw [principalVMinusForm_def, hnorm,
      principalBivectorHermitian_eq_sum_lorentzBasis g x e he, he]
    rcases fin4_cases a with rfl | rfl | rfl | rfl
    · simp [Fin.sum_univ_four, hΦmat]
    · simp only [Fin.sum_univ_four, Fin.isValue, hΦmat, ↓reduceIte, lorentzSign4_zero,
        lorentzSign4_one, lorentzSign4_two, lorentzSign4_three, mul_zero, zero_mul, add_zero,
        zero_add, Complex.ofReal_one, Complex.star_def, map_neg, map_mul, Complex.conj_I]
      have hcc : c * starRingEnd ℂ c = (‖c‖ ^ 2 : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      push_cast; linear_combination -4 * hcc + 4 * c * starRingEnd ℂ c * Complex.I_sq
    · simp [Fin.sum_univ_four, hΦmat]
    · simp [Fin.sum_univ_four, hΦmat]
  have hform1_all := principalVMinusForm_eq_zero_of_basis g x e Φ.val (e 1) hform1 u
  rw [conformalWeylOneForm_ehlersKundtB1Metric,
    principalVMinusContraction_eq_sum_lorentzBasis g x e he]
  simp only [Fin.sum_univ_four, Fin.isValue, e, ehlersKundtB1Basis_apply,
    gradWeylScalarW_ehlersKundtB1Frame, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add]
  rw [← ehlersKundtB1Basis_apply m hm x 1, hform1_all, mul_zero, zero_mul]

/-- The real quadratic Weyl scalar `g.weylScalar x` is nowhere vanishing on `U_m`. -/
theorem weylQuadScalar_ehlersKundtB1Metric_ne_zero (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) : (ehlersKundtB1Metric m hm).weylScalar x ≠ 0 := by
  rw [weylScalar_def, weylQuadScalar_ehlersKundtB1Metric m hm x]
  have hr := ek_r_pos hm x; positivity

/-- The Gover--Nurowski tensor vanishes identically on `ehlersKundtB1Metric m hm`. -/
theorem goverNurowskiTensor_ehlersKundtB1Metric_eq_zero (m : ℝ) (hm : 0 < m)
    (x : ehlersKundtB1Domain m) : (ehlersKundtB1Metric m hm).goverNurowskiTensor x = 0 :=
  (isEinstein_ehlersKundtB1Metric m hm).goverNurowskiTensor_eq_zero
    (by simp [finrank_euclideanSpace]) x

/-- `ehlersKundtB1Metric m hm` is globally locally conformal to Einstein. -/
theorem isLocallyConformalToEinstein_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) :
    (ehlersKundtB1Metric m hm).IsLocallyConformalToEinstein :=
  (isEinstein_ehlersKundtB1Metric m hm).isLocallyConformalToEinstein

/-- `ehlersKundtB1Metric m hm` is globally of Petrov type D on `ehlersKundtB1Domain m`. -/
theorem isPetrovTypeD_ehlersKundtB1Metric (m : ℝ) (hm : 0 < m) :
    IsPetrovTypeD (ehlersKundtB1Metric m hm) (ehlersKundtB1Orientation m) :=
  (isPetrovTypeD_iff _ _ (isLorentzianMetric_ehlersKundtB1Metric m hm)).mpr fun x ↦
    ⟨weylScalarA_ehlersKundtB1Metric_ne_zero m hm x,
      petrovTensorD_ehlersKundtB1Metric_eq_zero m hm x⟩

/-- No local conformal embedding from any nonempty open subset of `ehlersKundtB1Domain m` into
`(ingoingKerrNUTMetric M₀ a₀ n₀).conformalScaleNeZero Θ`. -/
theorem not_locallyConformal_ehlersKundtB1_ingoingKerrNUT {m : ℝ} (hm : 0 < m)
    (M₀ a₀ n₀ : ℝ) (U : Opens (ehlersKundtB1Domain m))
    (hU : (U : Set (ehlersKundtB1Domain m)).Nonempty)
    (Θ : kerrNUTDomain a₀ n₀ → ℝ) (hΘ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y, Θ y ≠ 0)
    (f : U → kerrNUTDomain a₀ n₀) :
    ¬ ((ehlersKundtB1Metric m hm).restrictOpenTangentSpace U).IsLocalIsometry
        ((ingoingKerrNUTMetric M₀ a₀ n₀).conformalScaleNeZero Θ hΘ hΘ_ne) f := by
  intro hf; obtain ⟨x, hxU⟩ := hU; let xU : U := ⟨x, hxU⟩
  by_cases hMn : M₀ ≠ 0 ∨ n₀ ≠ 0
  · have ha : weylScalarA ((ehlersKundtB1Metric m hm).restrictOpenTangentSpace U)
        ((ehlersKundtB1Orientation m).restrict U) xU ≠ 0 := by
      rw [weylScalarA_restrictOpenTangentSpace]
      exact weylScalarA_ehlersKundtB1Metric_ne_zero m hm x
    have hWkn : (ingoingKerrNUTMetric M₀ a₀ n₀).weylScalar (f xU) ≠ 0 := by
      rw [weylScalar_conformalScaleNeZero _ Θ hΘ hΘ_ne (by simp [finrank_euclideanSpace]) (f xU),
        ← weylScalar_isLocalIsometry hf xU, weylScalar_restrictOpenTangentSpace]
      exact mul_ne_zero (pow_ne_zero 4 (hΘ_ne (f xU)))
        (weylQuadScalar_ehlersKundtB1Metric_ne_zero m hm x)
    have hiff1 := isAnnihilatingPrincipalVMinus_conformalWeylOneForm_isLocalIsometry_iff hf
      ((ehlersKundtB1Orientation m).restrict U) (kerrNUTOrientation a₀ n₀) ha
    rw [isAnnihilatingPrincipalVMinus_conformalWeylOneForm_restrictOpenTangentSpace_iff] at hiff1
    have hiff2 :=
      isAnnihilatingPrincipalVMinus_conformalWeylOneForm_conformalScaleNeZero_of_isLorentzianMetric
        (ingoingKerrNUTMetric M₀ a₀ n₀) Θ hΘ hΘ_ne (kerrNUTOrientation a₀ n₀)
        (isLorentzianMetric_ingoingKerrNUTMetric M₀ a₀ n₀) hWkn
    exact not_isAnnihilatingPrincipalVMinus_ingoingKerrNUTMetric hMn (f xU)
      (hiff2.mpr (hiff1.mp (isAnnihilatingPrincipalVMinus_ehlersKundtB1Metric m hm x)))
  · exact hMn ((isPetrovTypeDAt_ingoingKerrNUTMetric_iff M₀ a₀ n₀ (f xU)).mp
      ((isPetrovTypeDAt_conformalScaleNeZero_iff _ Θ hΘ hΘ_ne (kerrNUTOrientation a₀ n₀)
        (f xU)).mp ((isPetrovTypeDAt_isLocalIsometry_iff hf
          ((ehlersKundtB1Orientation m).restrict U) (kerrNUTOrientation a₀ n₀) xU).mp
          ((isPetrovTypeDAt_restrictOpenTangentSpace_iff _ _ U xU).mpr
            ((isPetrovTypeD_def _ _).mp (isPetrovTypeD_ehlersKundtB1Metric m hm) x)))))

/-- No local isometric embedding from any nonempty open subset of `ehlersKundtB1Domain m` into
`ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem not_isLocalIsometry_ehlersKundtB1_ingoingKerrNUT {m : ℝ} (hm : 0 < m)
    (M₀ a₀ n₀ : ℝ) (U : Opens (ehlersKundtB1Domain m))
    (hU : (U : Set (ehlersKundtB1Domain m)).Nonempty) (f : U → kerrNUTDomain a₀ n₀) :
    ¬ ((ehlersKundtB1Metric m hm).restrictOpenTangentSpace U).IsLocalIsometry
        (ingoingKerrNUTMetric M₀ a₀ n₀) f := fun hf ↦
  not_locallyConformal_ehlersKundtB1_ingoingKerrNUT hm M₀ a₀ n₀ U hU (fun _ ↦ 1) contMDiff_const
    (fun _ ↦ one_ne_zero) f
    ⟨hf.contMDiff, hf.isInvertible_mfderiv, fun x u v ↦ by
      simpa [conformalScaleNeZero_apply] using hf.apply_mfderiv x u v⟩

/-- No local conformal embedding from `((ehlersKundtB1Metric m hm)|_U).conformalScaleNeZero Θ` into
`ingoingKerrNUTMetric M₀ a₀ n₀`. -/
theorem not_locallyConformal_ehlersKundtB1_ingoingKerrNUT' {m : ℝ} (hm : 0 < m)
    (M₀ a₀ n₀ : ℝ) (U : Opens (ehlersKundtB1Domain m))
    (hU : (U : Set (ehlersKundtB1Domain m)).Nonempty)
    (Θ : U → ℝ) (hΘ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ y, Θ y ≠ 0)
    (f : U → kerrNUTDomain a₀ n₀) :
    ¬ (((ehlersKundtB1Metric m hm).restrictOpenTangentSpace U).conformalScaleNeZero
        Θ hΘ hΘ_ne).IsLocalIsometry (ingoingKerrNUTMetric M₀ a₀ n₀) f := by
  intro hf; obtain ⟨x, hxU⟩ := hU; let xU : U := ⟨x, hxU⟩
  let gU := (ehlersKundtB1Metric m hm).restrictOpenTangentSpace U
  let oU := (ehlersKundtB1Orientation m).restrict U
  have hgU_lor : IsLorentzianMetric 3 gU := (isLorentzianMetric_iff 3 gU).mpr fun y ↦
    (signature_isLocalIsometry ((ehlersKundtB1Metric m hm).isLocalIsometry_subtype_val U) y).trans
      ((isLorentzianMetric_iff 3 (ehlersKundtB1Metric m hm)).mp
        (isLorentzianMetric_ehlersKundtB1Metric m hm) y.val)
  by_cases hMn : M₀ ≠ 0 ∨ n₀ ≠ 0
  · have hW : gU.weylScalar xU ≠ 0 := by
      rw [weylScalar_restrictOpenTangentSpace]
      exact weylQuadScalar_ehlersKundtB1Metric_ne_zero m hm x
    have haU : weylScalarA (gU.conformalScaleNeZero Θ hΘ hΘ_ne) oU xU ≠ 0 := fun h0 ↦ by
      have hA := weylScalarA_conformalScaleNeZero gU Θ hΘ hΘ_ne oU xU
      rw [h0, mul_zero, weylScalarA_restrictOpenTangentSpace] at hA
      exact weylScalarA_ehlersKundtB1Metric_ne_zero m hm x hA
    have hiff1 :=
      isAnnihilatingPrincipalVMinus_conformalWeylOneForm_conformalScaleNeZero_of_isLorentzianMetric
        gU Θ hΘ hΘ_ne oU hgU_lor hW
    rw [isAnnihilatingPrincipalVMinus_conformalWeylOneForm_restrictOpenTangentSpace_iff] at hiff1
    have hiff2 := isAnnihilatingPrincipalVMinus_conformalWeylOneForm_isLocalIsometry_iff hf
      oU (kerrNUTOrientation a₀ n₀) haU
    exact not_isAnnihilatingPrincipalVMinus_ingoingKerrNUTMetric hMn (f xU)
      (hiff2.mp (hiff1.mp (isAnnihilatingPrincipalVMinus_ehlersKundtB1Metric m hm x)))
  · exact hMn ((isPetrovTypeDAt_ingoingKerrNUTMetric_iff M₀ a₀ n₀ (f xU)).mp
      ((isPetrovTypeDAt_isLocalIsometry_iff hf oU (kerrNUTOrientation a₀ n₀) xU).mp
        ((isPetrovTypeDAt_conformalScaleNeZero_iff gU Θ hΘ hΘ_ne oU xU).mpr
          ((isPetrovTypeDAt_restrictOpenTangentSpace_iff _ _ U xU).mpr
            ((isPetrovTypeD_def _ _).mp (isPetrovTypeD_ehlersKundtB1Metric m hm) x)))))

end EhlersKundtB1Invariants

end Lorentzian

end
