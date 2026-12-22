module

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

/-!
# Canonical Wiener Space, Isonormal Gaussian Process, and Multi-Index Hermite Basis

This module constructs the canonical sequence-model Wiener space `(WienerOmega, wienerSeqMeasure)`
as the countable product of standard Gaussian measures on `ℕ → ℝ`, the tangent Hilbert space
`WienerH = L²(ℝ)`, the canonical isonormal Gaussian process `wienerIso`, and the canonical infinite-
dimensional multi-index Hermite Hilbert basis `wienerHermiteBasis` of `L²(wienerSeqMeasure)`:

1. **Canonical Wiener space and tangent Hilbert space**: `PaperLib.ProbabilityTheory.WienerOmega`,
   `PaperLib.ProbabilityTheory.wienerSeqMeasure`, and `PaperLib.ProbabilityTheory.WienerH`.
2. **Coordinate Gaussians and isonormal linear isometry**: finite coordinate projections
   `PaperLib.ProbabilityTheory.wienerResN`, orthonormal coordinate variables
   `PaperLib.ProbabilityTheory.wienerCoordLp`, the Hilbert-space `L²`-isometry
   `PaperLib.ProbabilityTheory.wienerL2Iso`, and the everywhere-measurable linear isonormal Gaussian
   process `PaperLib.ProbabilityTheory.wienerIso`.
3. **Joint Gaussian law and linear-isometry invariance**:
   `PaperLib.ProbabilityTheory.map_wienerIso_eq_of_inner_eq`,
   `PaperLib.ProbabilityTheory.hasLaw_wienerIso_of_orthonormal`,
   `PaperLib.ProbabilityTheory.map_wienerIso_comp_linearIsometry`, and
   `PaperLib.ProbabilityTheory.map_wienerIso_comp_linearIsometry_self`.
4. **Canonical infinite-dimensional multi-index Hermite basis**:
   `PaperLib.ProbabilityTheory.wienerHermitePoly`, `PaperLib.ProbabilityTheory.wienerHermiteLp`, and
   `PaperLib.ProbabilityTheory.wienerHermiteBasis`.

## Main declarations

* `PaperLib.ProbabilityTheory.WienerOmega`, `PaperLib.ProbabilityTheory.wienerSeqMeasure`,
  `PaperLib.ProbabilityTheory.WienerH`.
* `PaperLib.ProbabilityTheory.wienerResN`,
  `PaperLib.ProbabilityTheory.measurePreserving_wienerResN`,
  `PaperLib.ProbabilityTheory.wienerCoordLp`,
  `PaperLib.ProbabilityTheory.orthonormal_wienerCoordLp`,
  `PaperLib.ProbabilityTheory.wienerL2Iso`,
  `PaperLib.ProbabilityTheory.wienerL2Iso_hermiteFunctionLp`,
  `PaperLib.ProbabilityTheory.wienerIso`,
  `PaperLib.ProbabilityTheory.isIsonormalProcess_wienerIso`,
  `PaperLib.ProbabilityTheory.toL2Isometry_isIsonormalProcess_wienerIso`.
* `PaperLib.ProbabilityTheory.map_wienerIso_eq_of_inner_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_wienerIso_of_orthonormal`,
  `PaperLib.ProbabilityTheory.map_wienerIso_comp_linearIsometry`,
  `PaperLib.ProbabilityTheory.map_wienerIso_comp_linearIsometry_self`.
* `PaperLib.ProbabilityTheory.wienerHermitePoly`, `PaperLib.ProbabilityTheory.wienerHermiteLp`,
  `PaperLib.ProbabilityTheory.orthonormal_wienerHermiteLp`,
  `PaperLib.ProbabilityTheory.orthogonal_span_range_wienerHermiteLp_eq_bot`,
  `PaperLib.ProbabilityTheory.wienerHermiteBasis`,
  `PaperLib.ProbabilityTheory.coeFn_wienerHermiteBasis`.

## References

* Laurent Loosveldt, Yassine Nachit, Ivan Nourdin, Ciprian Tudor, *Absolute continuity of
  finite-dimensional distributions of Hermite processes via Malliavin calculus*,
  arXiv:2509.21169 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory _root_.ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Wiener Space and Tangent Hilbert Space -/

section WienerSpaceDefs

/-- The canonical sequence-model Wiener configuration space `ℕ → ℝ`. -/
abbrev WienerOmega : Type := ℕ → ℝ

/-- The canonical Wiener product measure `⨂_{k ∈ ℕ} N(0, 1)` on `WienerOmega = ℕ → ℝ`. -/
def wienerSeqMeasure : Measure WienerOmega :=
  Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)

/-- Definitional expansion of `wienerSeqMeasure`. -/
lemma wienerSeqMeasure_def :
    wienerSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ) := by rfl

/-- `wienerSeqMeasure` is a probability measure on `WienerOmega`. -/
instance instIsProbabilityMeasureWienerSeqMeasure : IsProbabilityMeasure wienerSeqMeasure := by
  rw [wienerSeqMeasure_def]; infer_instance

/-- Pushing `wienerSeqMeasure` forward by the `k`-th coordinate projection yields `N(0, 1)`. -/
@[simp]
theorem wienerSeqMeasure_map_eval (k : ℕ) :
    wienerSeqMeasure.map (fun ω : WienerOmega ↦ ω k) = gaussianReal 0 1 := by
  rw [wienerSeqMeasure_def, Measure.infinitePi_map_eval]

/-- The tangent Hilbert space `L²(ℝ)` of square-integrable real functions. -/
abbrev WienerH : Type := Lp ℝ 2 (volume : Measure ℝ)

end WienerSpaceDefs

/-! ### 2. Coordinate Gaussians and Isonormal Linear Isometry -/

section IsonormalRealization

/-- Restriction of a Wiener sequence `ω : ℕ → ℝ` to the first `N` coordinates `Fin N → ℝ`. -/
def wienerResN (N : ℕ) (ω : WienerOmega) : Fin N → ℝ := fun i ↦ ω i.val

/-- Definitional expansion of `wienerResN`. -/
lemma wienerResN_def (N : ℕ) : wienerResN N = fun ω (i : Fin N) ↦ ω i.val := by rfl

/-- Pointwise evaluation of `wienerResN`. -/
@[simp, grind =]
lemma wienerResN_apply (N : ℕ) (ω : WienerOmega) (i : Fin N) : wienerResN N ω i = ω i.val := by rfl

/-- `wienerResN N : WienerOmega → (Fin N → ℝ)` is measurable. -/
@[fun_prop]
theorem measurable_wienerResN (N : ℕ) : Measurable (wienerResN N) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val

/-- Pushing `wienerSeqMeasure` forward along `wienerResN N` gives the `N`-fold standard Gaussian
product measure `γ^{Fin N}`. -/
theorem measurePreserving_wienerResN (N : ℕ) :
    MeasurePreserving (wienerResN N) wienerSeqMeasure
      (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)) where
  measurable := measurable_wienerResN N
  map_eq := by
    rw [wienerSeqMeasure_def, wienerResN_def,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

/-- Each coordinate evaluation `ω ↦ ω k` belongs to `L²(wienerSeqMeasure)`. -/
theorem memLp_wienerCoord (k : ℕ) : MemLp (fun ω : WienerOmega ↦ ω k) 2 wienerSeqMeasure := by
  have hm : MeasurePreserving (fun ω : WienerOmega ↦ ω k) wienerSeqMeasure (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) k
  exact (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving hm

/-- The `k`-th coordinate Gaussian `ω ↦ ω k` as an element of `L²(wienerSeqMeasure)`. -/
def wienerCoordLp (k : ℕ) : Lp ℝ 2 wienerSeqMeasure :=
  (memLp_wienerCoord k).toLp (fun ω ↦ ω k)

/-- Definitional expansion of `wienerCoordLp`. -/
lemma wienerCoordLp_def (k : ℕ) :
    wienerCoordLp k = (memLp_wienerCoord k).toLp (fun ω ↦ ω k) := by rfl

/-- Almost-everywhere representative of `wienerCoordLp k`. -/
theorem coeFn_wienerCoordLp (k : ℕ) :
    ⇑(wienerCoordLp k) =ᵐ[wienerSeqMeasure] fun ω : WienerOmega ↦ ω k :=
  (memLp_wienerCoord k).coeFn_toLp

/-- The coordinate Gaussian family `(wienerCoordLp k)_{k ∈ ℕ}` is orthonormal in
`L²(wienerSeqMeasure)`. -/
theorem orthonormal_wienerCoordLp : Orthonormal ℝ wienerCoordLp := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def]
  have hcongr : (fun ω : WienerOmega ↦ inner ℝ (wienerCoordLp j ω) (wienerCoordLp k ω))
      =ᵐ[wienerSeqMeasure] fun ω ↦ ω j * ω k := by
    filter_upwards [coeFn_wienerCoordLp j, coeFn_wienerCoordLp k] with ω hj hk
    simp [hj, hk, mul_comm]
  rw [integral_congr_ae hcongr]
  rcases eq_or_ne j k with rfl | hjk
  · rw [ite_eq_left rfl]
    have hm : MeasurePreserving (fun ω : WienerOmega ↦ ω j) wienerSeqMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) j
    have heq : (∫ ω : WienerOmega, ω j * ω j ∂wienerSeqMeasure) =
        ∫ x : ℝ, x * x ∂(gaussianReal 0 1) := by
      rw [← hm.map_eq, integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
    rw [heq]
    have hvar : Var[id; (gaussianReal 0 1 : Measure ℝ)] = 1 := by
      rw [variance_id_gaussianReal]; simp
    have hint : ∫ x : ℝ, x * x ∂(gaussianReal 0 1) = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      congr 1 with x; ring
    have hzero : ∫ x : ℝ, id x ∂(gaussianReal 0 1) = 0 := by simp
    rw [hint, ← hvar, variance_eq_sub (memLp_id_gaussianReal' 2 (by simp)), hzero]
    simp
  · rw [ite_eq_right hjk]
    have hindep : IndepFun (fun ω : WienerOmega ↦ ω j) (fun ω : WienerOmega ↦ ω k)
        wienerSeqMeasure :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ))
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).indepFun hjk
    have hint_j : Integrable (fun ω : WienerOmega ↦ ω j) wienerSeqMeasure :=
      (memLp_wienerCoord j).integrable one_le_two
    have hint_k : Integrable (fun ω : WienerOmega ↦ ω k) wienerSeqMeasure :=
      (memLp_wienerCoord k).integrable one_le_two
    rw [hindep.integral_fun_mul_eq_mul_integral hint_j.aestronglyMeasurable
      hint_k.aestronglyMeasurable]
    have hm_j : MeasurePreserving (fun ω : WienerOmega ↦ ω j) wienerSeqMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (gaussianReal 0 1 : Measure ℝ)) j
    have hmean_j : ∫ ω : WienerOmega, ω j ∂wienerSeqMeasure = 0 := by
      have hmap : (∫ ω : WienerOmega, ω j ∂wienerSeqMeasure) =
          ∫ x : ℝ, id x ∂(gaussianReal 0 1) := by
        rw [← hm_j.map_eq, integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
        rfl
      rw [hmap]
      simp
    rw [hmean_j, zero_mul]

/-- The canonical `L²`-isometry `WienerH →ₗᵢ[ℝ] L²(wienerSeqMeasure)` mapping the `k`-th Hermite
function `TauCeti.hermiteHilbertBasis ℝ k` to the `k`-th coordinate Gaussian `wienerCoordLp k`. -/
def wienerL2Iso : WienerH →ₗᵢ[ℝ] Lp ℝ 2 wienerSeqMeasure :=
  orthonormal_wienerCoordLp.orthogonalFamily.linearIsometry.comp
    (TauCeti.hermiteHilbertBasis ℝ).repr.toLinearIsometry

/-- `wienerL2Iso` maps the `k`-th Hermite function `TauCeti.hermiteHilbertBasis ℝ k` to
`wienerCoordLp k`. -/
theorem wienerL2Iso_hermiteHilbertBasis (k : ℕ) :
    wienerL2Iso (TauCeti.hermiteHilbertBasis ℝ k) = wienerCoordLp k := by
  change orthonormal_wienerCoordLp.orthogonalFamily.linearIsometry
    ((TauCeti.hermiteHilbertBasis ℝ).repr (TauCeti.hermiteHilbertBasis ℝ k)) = wienerCoordLp k
  rw [HilbertBasis.repr_self, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]

/-- `wienerL2Iso` maps `TauCeti.hermiteFunctionLp ℝ k` to `wienerCoordLp k`. -/
@[simp]
theorem wienerL2Iso_hermiteFunctionLp (k : ℕ) :
    wienerL2Iso (TauCeti.hermiteFunctionLp ℝ k) = wienerCoordLp k := by
  rw [← TauCeti.coe_hermiteHilbertBasis ℝ]
  exact wienerL2Iso_hermiteHilbertBasis k

/-- `HasSum` expansion of `wienerL2Iso h` along the coordinate Gaussians `wienerCoordLp k`. -/
theorem hasSum_wienerL2Iso (h : WienerH) :
    HasSum (fun k : ℕ ↦ (TauCeti.hermiteHilbertBasis ℝ).repr h k • wienerCoordLp k)
      (wienerL2Iso h) := by
  have hsum := orthonormal_wienerCoordLp.orthogonalFamily.hasSum_linearIsometry
    ((TauCeti.hermiteHilbertBasis ℝ).repr h)
  simp only [LinearIsometry.toSpanSingleton_apply] at hsum
  change HasSum (fun k : ℕ ↦ (TauCeti.hermiteHilbertBasis ℝ).repr h k • wienerCoordLp k)
    (orthonormal_wienerCoordLp.orthogonalFamily.linearIsometry
      ((TauCeti.hermiteHilbertBasis ℝ).repr h))
  convert hsum

/-- Unconditional `L²` series expansion of `wienerL2Iso h`. -/
theorem wienerL2Iso_apply (h : WienerH) :
    wienerL2Iso h = ∑' k : ℕ, (TauCeti.hermiteHilbertBasis ℝ).repr h k • wienerCoordLp k :=
  (hasSum_wienerL2Iso h).tsum_eq.symm

/-- The canonical everywhere-measurable linear isonormal Gaussian process
`wienerIso : WienerH →ₗ[ℝ] (WienerOmega → ℝ)`, constructed by picking measurable representatives on
a Hamel basis of `WienerH` and extending linearly. -/
def wienerIso : WienerH →ₗ[ℝ] (WienerOmega → ℝ) :=
  (Module.Basis.ofVectorSpace ℝ WienerH).constr ℝ fun b ↦
    (Lp.aestronglyMeasurable
      (wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b))).mk
      ⇑(wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b))

/-- Definitional expansion of `wienerIso`. -/
lemma wienerIso_def :
    wienerIso = (Module.Basis.ofVectorSpace ℝ WienerH).constr ℝ fun b ↦
      (Lp.aestronglyMeasurable
        (wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b))).mk
        ⇑(wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b)) := by rfl

private lemma measurable_wienerIsoBasisRep
    (b : Module.Basis.ofVectorSpaceIndex ℝ WienerH) :
    Measurable ((Lp.aestronglyMeasurable
      (wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b))).mk
      ⇑(wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b))) :=
  (Lp.aestronglyMeasurable _).measurable_mk

private lemma ae_eq_wienerIsoBasisRep
    (b : Module.Basis.ofVectorSpaceIndex ℝ WienerH) :
    ⇑(wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b)) =ᵐ[wienerSeqMeasure]
      (Lp.aestronglyMeasurable
        (wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b))).mk
        ⇑(wienerL2Iso ((Module.Basis.ofVectorSpace ℝ WienerH) b)) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk

/-- For every `h : WienerH`, `wienerIso h : WienerOmega → ℝ` is everywhere measurable. -/
@[fun_prop]
theorem measurable_wienerIso (h : WienerH) : Measurable (wienerIso h) := by
  let B := Module.Basis.ofVectorSpace ℝ WienerH
  rw [wienerIso_def, Module.Basis.constr_apply, Finsupp.sum]
  have hfn : (∑ b ∈ (B.repr h).support, (B.repr h b) •
      (Lp.aestronglyMeasurable (wienerL2Iso (B b))).mk ⇑(wienerL2Iso (B b))) =
      fun ω ↦ ∑ b ∈ (B.repr h).support, (B.repr h b) *
        ((Lp.aestronglyMeasurable (wienerL2Iso (B b))).mk ⇑(wienerL2Iso (B b))) ω := by
    ext ω; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfn]
  exact Finset.measurable_sum _ fun b _ ↦ (measurable_wienerIsoBasisRep b).const_mul (B.repr h b)

private lemma coeFn_sum_smul_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℝ 2 μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert ha]

/-- For every `h : WienerH`, `wienerIso h` agrees `wienerSeqMeasure`-almost everywhere with the `L²`
class `wienerL2Iso h`. -/
theorem wienerIso_ae_eq_coeFn_wienerL2Iso (h : WienerH) :
    wienerIso h =ᵐ[wienerSeqMeasure] ⇑(wienerL2Iso h) := by
  let B := Module.Basis.ofVectorSpace ℝ WienerH
  let s := (B.repr h).support
  have h1 : wienerIso h = ∑ b ∈ s, (B.repr h b) •
      ((Lp.aestronglyMeasurable (wienerL2Iso (B b))).mk ⇑(wienerL2Iso (B b))) := by
    rw [wienerIso_def, Module.Basis.constr_apply]; rfl
  have h2 : wienerL2Iso h = ∑ b ∈ s, (B.repr h b) • wienerL2Iso (B b) := by
    conv_lhs => rw [← B.linearCombination_repr h, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _
  have hae : ∀ᵐ ω ∂wienerSeqMeasure, ∀ b ∈ (s : Set _),
      ((Lp.aestronglyMeasurable (wienerL2Iso (B b))).mk ⇑(wienerL2Iso (B b))) ω =
        wienerL2Iso (B b) ω :=
    (ae_ball_iff s.countable_toSet).mpr fun b _ ↦ (ae_eq_wienerIsoBasisRep b).symm
  filter_upwards [hae, coeFn_sum_smul_lp s (fun b ↦ B.repr h b) (fun b ↦ wienerL2Iso (B b))]
    with ω hω hlp
  rw [h2, hlp, h1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b hb ↦ by rw [hω b hb]

private lemma norm_cexp_mul_I_sub_le (t x y : ℝ) :
    ‖Complex.exp (↑t * ↑x * Complex.I) - Complex.exp (↑t * ↑y * Complex.I)‖ ≤ |t| * |x - y| := by
  let f : ℝ → ℂ := fun z ↦ Complex.exp (↑t * ↑z * Complex.I)
  have hf_deriv : ∀ z ∈ Set.univ, HasDerivAt f (↑t * Complex.I * f z) z := fun z _ ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ ↑t * (w : ℂ) * Complex.I)
        (↑t * (1 : ℂ) * Complex.I) z := by
      simpa using
        (((Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (t : ℂ)).mul_const Complex.I)
    simpa [f, mul_comm (↑t * Complex.I)] using hlin.cexp
  have hbound : ∀ z ∈ Set.univ, ‖deriv f z‖ ≤ |t| := fun z hz ↦ by
    have hnorm : ‖f z‖ = 1 := by
      simp [f, ← Complex.ofReal_mul]
    rw [(hf_deriv z hz).deriv]
    simp [hnorm]
  have hdiff : ∀ z ∈ Set.univ, DifferentiableAt ℝ f z := fun z hz ↦
    (hf_deriv z hz).differentiableAt
  simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    hdiff hbound convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- **Canonical isonormal Gaussian process**: `wienerIso` is an isonormal Gaussian process over
`WienerH` on `(WienerOmega, wienerSeqMeasure)`. -/
theorem isIsonormalProcess_wienerIso : IsIsonormalProcess wienerIso wienerSeqMeasure := by
  refine ⟨inferInstance, fun h ↦
    ⟨measurable_wienerIso h, (measurable_wienerIso h).aemeasurable, ?_⟩⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, integral_map (measurable_wienerIso h).aemeasurable (by fun_prop),
    charFun_gaussianReal]
  have hlhs_congr :
      (∫ ω : WienerOmega, Complex.exp (↑t * ↑(wienerIso h ω) * Complex.I) ∂wienerSeqMeasure) =
      ∫ ω : WienerOmega, Complex.exp (↑t * ↑(wienerL2Iso h ω) * Complex.I) ∂wienerSeqMeasure :=
    integral_congr_ae <| (wienerIso_ae_eq_coeFn_wienerL2Iso h).mono fun ω hω ↦ by simp [hω]
  rw [hlhs_congr]
  let c : ℕ → ℝ := fun k ↦ (TauCeti.hermiteHilbertBasis ℝ).repr h k
  let S : ℕ → Lp ℝ 2 wienerSeqMeasure := fun N ↦ ∑ k ∈ Finset.range N, c k • wienerCoordLp k
  let s : ℕ → WienerOmega → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, c k * ω k
  have hS_tendsto : Tendsto S atTop (𝓝 (wienerL2Iso h)) :=
    (hasSum_wienerL2Iso h).tendsto_sum_nat
  have hS_ae : ∀ N : ℕ, ⇑(S N) =ᵐ[wienerSeqMeasure] s N := fun N ↦ by
    filter_upwards [coeFn_sum_smul_lp (Finset.range N) c wienerCoordLp,
      ae_all_iff.mpr coeFn_wienerCoordLp] with ω hsum hcoord
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoord k]
  have hS_charFun : ∀ N : ℕ,
      (∫ ω : WienerOmega, Complex.exp (↑t * ↑(S N ω) * Complex.I) ∂wienerSeqMeasure) =
      Complex.exp (-((∑ k ∈ Finset.range N, c k ^ 2 : ℝ) * t ^ 2 / 2)) := fun N ↦ by
    have hcongr :
        (∫ ω : WienerOmega, Complex.exp (↑t * ↑(S N ω) * Complex.I) ∂wienerSeqMeasure) =
        ∫ ω : WienerOmega, Complex.exp (↑t * ↑(s N ω) * Complex.I) ∂wienerSeqMeasure :=
      integral_congr_ae <| (hS_ae N).mono fun ω hω ↦ by simp [hω]
    rw [hcongr]
    let uN : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ c i.val)
    have hs_eq : s N = fun ω ↦ piGaussianLinearObservable (Fin N) uN (wienerResN N ω) := by
      ext ω
      simp only [s, uN, piGaussianLinearObservable_apply, wienerResN_apply, mul_comm]
      exact (Fin.sum_univ_eq_sum_range (fun k ↦ ω k * c k) N).symm
    have hlaw_obs : HasLaw (piGaussianLinearObservable (Fin N) uN)
        (gaussianReal 0 (‖uN‖₊ ^ 2)) (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)) :=
      (isIsonormalProcess_pi_gaussianReal (Fin N)).hasLaw uN
    have hlaw_s : HasLaw (s N) (gaussianReal 0 (‖uN‖₊ ^ 2)) wienerSeqMeasure := by
      rw [hs_eq]
      exact hlaw_obs.comp
        ⟨(measurable_wienerResN N).aemeasurable, (measurePreserving_wienerResN N).map_eq⟩
    have hcf := congrArg (fun μ : Measure ℝ ↦ charFun μ t) hlaw_s.map_eq
    rw [charFun_apply_real, integral_map hlaw_s.aemeasurable (by fun_prop),
      charFun_gaussianReal] at hcf
    have hnorm_uN : (‖uN‖₊ : ℝ) ^ 2 = ∑ k ∈ Finset.range N, c k ^ 2 := by
      simp only [coe_nnNorm, EuclideanSpace.norm_sq_eq, uN, Real.norm_eq_abs, sq_abs]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ c k ^ 2) N
    rw [hcf]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [show ((‖uN‖₊ ^ 2 : ℝ≥0) : ℝ) = (‖uN‖₊ : ℝ) ^ 2 by push_cast; rfl, hnorm_uN]
  have hLHS_tendsto : Tendsto
      (fun N ↦ ∫ ω : WienerOmega, Complex.exp (↑t * ↑(S N ω) * Complex.I) ∂wienerSeqMeasure)
      atTop
      (𝓝 (∫ ω : WienerOmega, Complex.exp (↑t * ↑(wienerL2Iso h ω) * Complex.I)
        ∂wienerSeqMeasure)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnorm_tend : Tendsto (fun N ↦ ‖wienerL2Iso h - S N‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm, norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp hS_tendsto)
    have hδ : 0 < ε / (|t| + 1) := div_pos hε (by positivity)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hnorm_tend) (ε / (|t| + 1)) hδ
    refine ⟨M, fun N hN ↦ ?_⟩
    have hdistN : ‖wienerL2Iso h - S N‖ < ε / (|t| + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM N hN
    let g1 : WienerOmega → ℂ := fun ω ↦ Complex.exp (↑t * ↑(wienerL2Iso h ω) * Complex.I)
    let g2 : WienerOmega → ℂ := fun ω ↦ Complex.exp (↑t * ↑(S N ω) * Complex.I)
    have hc_exp : Continuous (fun r : ℝ ↦ Complex.exp (↑t * ↑r * Complex.I)) := by fun_prop
    have hg1_int : Integrable g1 wienerSeqMeasure := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
      · exact hc_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (wienerL2Iso h))
      · simp [g1, ← Complex.ofReal_mul]
    have hg2_int : Integrable g2 wienerSeqMeasure := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
      · exact hc_exp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (S N))
      · simp [g2, ← Complex.ofReal_mul]
    have hdiff_le : ‖∫ ω, g1 ω ∂wienerSeqMeasure - ∫ ω, g2 ω ∂wienerSeqMeasure‖ ≤
        |t| * ∫ ω, ‖(wienerL2Iso h - S N) ω‖ ∂wienerSeqMeasure := by
      rw [← integral_sub hg1_int hg2_int]
      calc ‖∫ ω, (g1 ω - g2 ω) ∂wienerSeqMeasure‖
          ≤ ∫ ω, ‖g1 ω - g2 ω‖ ∂wienerSeqMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, |t| * ‖(wienerL2Iso h - S N) ω‖ ∂wienerSeqMeasure := by
            refine integral_mono_ae (hg1_int.sub hg2_int).norm
              (((Lp.memLp (wienerL2Iso h - S N)).integrable one_le_two).norm.const_mul |t|) ?_
            filter_upwards [Lp.coeFn_sub (wienerL2Iso h) (S N)] with ω hsub
            calc ‖g1 ω - g2 ω‖ ≤ |t| * |wienerL2Iso h ω - S N ω| :=
                  norm_cexp_mul_I_sub_le t _ _
              _ = |t| * ‖(wienerL2Iso h - S N) ω‖ := by
                  rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
        _ = |t| * ∫ ω, ‖(wienerL2Iso h - S N) ω‖ ∂wienerSeqMeasure := integral_const_mul _ _
    have hL1_le_L2 : ∫ ω, ‖(wienerL2Iso h - S N) ω‖ ∂wienerSeqMeasure ≤ ‖wienerL2Iso h - S N‖ := by
      have h12 := eLpNorm_le_eLpNorm_of_exponent_le (μ := wienerSeqMeasure)
        (f := ⇑(wienerL2Iso h - S N)) one_le_two
      have h1 : (∫ ω, ‖(wienerL2Iso h - S N) ω‖ ∂wienerSeqMeasure) =
          (eLpNorm ⇑(wienerL2Iso h - S N) 1 wienerSeqMeasure).toReal := by
        rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      rw [h1, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne h12
    rw [dist_comm, dist_eq_norm]
    calc ‖∫ ω, g1 ω ∂wienerSeqMeasure - ∫ ω, g2 ω ∂wienerSeqMeasure‖
        ≤ |t| * ‖wienerL2Iso h - S N‖ :=
          hdiff_le.trans (mul_le_mul_of_nonneg_left hL1_le_L2 (abs_nonneg t))
      _ ≤ |t| * (ε / (|t| + 1)) := by gcongr
      _ < (|t| + 1) * (ε / (|t| + 1)) := by gcongr; linarith [abs_nonneg t]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hRHS_tendsto : Tendsto
      (fun N ↦ Complex.exp (-((∑ k ∈ Finset.range N, c k ^ 2 : ℝ) * t ^ 2 / 2)))
      atTop (𝓝 (Complex.exp (-(↑(‖h‖ ^ 2) * ↑t ^ 2 / 2)))) := by
    have hpars : HasSum (fun k : ℕ ↦ c k ^ 2) (‖h‖ ^ 2) := by
      simpa only [c, (TauCeti.hermiteHilbertBasis ℝ).repr_apply_apply, Real.norm_eq_abs, sq_abs]
        using (TauCeti.hermiteHilbertBasis ℝ).hasSum_norm_inner_sq h
    have hsum_tend := hpars.tendsto_sum_nat
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp (-(↑r * ↑t ^ 2 / 2))) := by fun_prop
    refine (hcont.continuousAt.tendsto.comp hsum_tend).congr fun N ↦ ?_
    dsimp only [Function.comp_def]
  have h_eq_lim := tendsto_nhds_unique hLHS_tendsto (hRHS_tendsto.congr fun N ↦ (hS_charFun N).symm)
  rw [h_eq_lim]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [show ((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖h‖ ^ 2 by push_cast; rfl]

/-- The canonical `L²`-isometry induced by `isIsonormalProcess_wienerIso` coincides with
`wienerL2Iso`. -/
theorem toL2Isometry_isIsonormalProcess_wienerIso :
    isIsonormalProcess_wienerIso.toL2Isometry = wienerL2Iso := by
  ext1 h
  apply Lp.ext
  exact (isIsonormalProcess_wienerIso.coeFn_toL2Isometry h).trans
    (wienerIso_ae_eq_coeFn_wienerL2Iso h)

end IsonormalRealization

/-! ### 3. Joint Gaussian Law and Linear-Isometry Invariance -/

section JointGaussianLaw

private lemma charFunDual_map_wienerIso_euclid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → WienerH) (L : StrongDual ℝ (EuclideanSpace ℝ ι)) :
    charFunDual (wienerSeqMeasure.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ wienerIso (h i) ω))) L =
      Complex.exp (-((∑ i : ι, ∑ j : ι,
        L (EuclideanSpace.single i 1) * L (EuclideanSpace.single j 1) *
          inner ℝ (h i) (h j) : ℝ) / 2)) := by
  have hm : Measurable (fun ω : WienerOmega ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (h i) ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_wienerIso (h i))
  rw [charFunDual_apply, integral_map hm.aemeasurable (by fun_prop)]
  let c : ι → ℝ := fun i ↦ L (EuclideanSpace.single i 1)
  have hL_eq : ∀ x : EuclideanSpace ℝ ι, L x = ∑ i : ι, c i * x i := fun x ↦ by
    have hx : x = ∑ i : ι, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let v : WienerH := ∑ i : ι, c i • h i
  have hpt : ∀ ω : WienerOmega,
      L (WithLp.toLp 2 (fun i ↦ wienerIso (h i) ω)) = wienerIso v ω := fun ω ↦ by
    rw [hL_eq]
    simp only [v, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hpt]
  have hcf := congrArg (fun μ : Measure ℝ ↦ charFun μ 1)
    (isIsonormalProcess_wienerIso.hasLaw v).map_eq
  rw [charFun_apply_real, integral_map (measurable_wienerIso v).aemeasurable (by fun_prop),
    charFun_gaussianReal] at hcf
  simp only [Complex.ofReal_one, one_mul] at hcf ⊢
  rw [hcf]
  have hnorm_v : ‖v‖ ^ 2 = ∑ i : ι, ∑ j : ι, c i * c j * inner ℝ (h i) (h j) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]
  congr 1
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  rw [show ((‖v‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖v‖ ^ 2 by push_cast; rfl, hnorm_v]
  simp only [c]
  push_cast
  ring

private lemma map_wienerIso_eq_of_inner_eq_finite {ι : Type*} [Finite ι] {h₁ h₂ : ι → WienerH}
    (hinner : ∀ i j : ι, inner ℝ (h₁ i) (h₁ j) = inner ℝ (h₂ i) (h₂ j)) :
    wienerSeqMeasure.map (fun ω i ↦ wienerIso (h₁ i) ω) =
      wienerSeqMeasure.map (fun ω i ↦ wienerIso (h₂ i) ω) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hm1 : Measurable (fun ω : WienerOmega ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (h₁ i) ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_wienerIso (h₁ i))
  have hm2 : Measurable (fun ω : WienerOmega ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (h₂ i) ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_wienerIso (h₂ i))
  have heuclid :
      wienerSeqMeasure.map (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (h₁ i) ω)) =
      wienerSeqMeasure.map (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (h₂ i) ω)) := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_map_wienerIso_euclid h₁ L, charFunDual_map_wienerIso_euclid h₂ L]
    simp_rw [hinner]
  have hof : (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) ∘
        (fun ω : WienerOmega ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (h₁ i) ω)) =
      fun ω i ↦ wienerIso (h₁ i) ω := rfl
  have hof2 : (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) ∘
        (fun ω : WienerOmega ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (h₂ i) ω)) =
      fun ω i ↦ wienerIso (h₂ i) ω := rfl
  rw [← hof, ← hof2, ← Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable hm1,
    ← Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable hm2, heuclid]

/-- **Joint Gaussian law determinacy**: two families `(h₁ i)_{i ∈ ι}` and `(h₂ i)_{i ∈ ι}` in
`WienerH` with identical Gram inner products `inner ℝ (h₁ i) (h₁ j) = inner ℝ (h₂ i) (h₂ j)`
generate identical joint laws under `(wienerIso, wienerSeqMeasure)`. -/
theorem map_wienerIso_eq_of_inner_eq {ι : Type*} {h₁ h₂ : ι → WienerH}
    (hinner : ∀ i j : ι, inner ℝ (h₁ i) (h₁ j) = inner ℝ (h₂ i) (h₂ j)) :
    wienerSeqMeasure.map (fun ω i ↦ wienerIso (h₁ i) ω) =
      wienerSeqMeasure.map (fun ω i ↦ wienerIso (h₂ i) ω) := by
  have hm1 : Measurable (fun ω : WienerOmega ↦ fun i : ι ↦ wienerIso (h₁ i) ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_wienerIso (h₁ i)
  have hm2 : Measurable (fun ω : WienerOmega ↦ fun i : ι ↦ wienerIso (h₂ i) ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_wienerIso (h₂ i)
  refine ext_of_generate_finite (measurableCylinders (fun _ : ι ↦ ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_) (by simp)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict I) hS,
    ← Measure.map_apply (Finset.measurable_restrict I) hS,
    Measure.map_map (Finset.measurable_restrict I) hm1,
    Measure.map_map (Finset.measurable_restrict I) hm2]
  have hfin := map_wienerIso_eq_of_inner_eq_finite (h₁ := fun i : I ↦ h₁ i.val)
    (h₂ := fun i : I ↦ h₂ i.val) (fun i j ↦ hinner i.val j.val)
  exact congrArg (fun μ ↦ μ S) hfin

/-- Any finite orthonormal family `e : ι → WienerH` pushes `wienerSeqMeasure` under
`ω ↦ (wienerIso (e i) ω)_i` to the product standard Gaussian measure `γ^ι`. -/
theorem hasLaw_wienerIso_of_orthonormal {ι : Type*} [Fintype ι] {e : ι → WienerH}
    (he : Orthonormal ℝ e) :
    HasLaw (fun ω i ↦ wienerIso (e i) ω)
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)) wienerSeqMeasure := by
  classical
  have hm : Measurable (fun ω : WienerOmega ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (e i) ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_wienerIso (e i))
  have heuclid :
      wienerSeqMeasure.map (fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (e i) ω)) =
      stdGaussian (EuclideanSpace ℝ ι) := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    rw [charFunDual_map_wienerIso_euclid e L]
    have hnorm : (∑ i : ι, ∑ j : ι,
        L (EuclideanSpace.single i 1) * L (EuclideanSpace.single j 1) * inner ℝ (e i) (e j)) =
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L‖ ^ 2 := by
      simp_rw [orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      have hcoord : ∀ i : ι,
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L) i =
            L (EuclideanSpace.single i 1) := fun i ↦ by
        have h1 : inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L)
            (EuclideanSpace.single i 1) = L (EuclideanSpace.single i 1) :=
          InnerProductSpace.toDual_symm_apply
        rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h1
        exact h1
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hcoord, Real.norm_eq_abs, sq_abs]
      simp only [sq]
    rw [← charFun_toDual_symm_eq_charFunDual, charFun_stdGaussian, hnorm]
    congr 1
    simp [neg_div]
  have hpi : stdGaussian (EuclideanSpace ℝ ι) =
      (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)).map (WithLp.toLp 2) :=
    map_pi_eq_stdGaussian.symm
  have hof1 : (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) ∘
        (fun ω : WienerOmega ↦ WithLp.toLp 2 (fun i : ι ↦ wienerIso (e i) ω)) =
      fun ω i ↦ wienerIso (e i) ω := rfl
  have hof2 : (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) ∘ (WithLp.toLp 2 : (ι → ℝ) → _) = id := rfl
  refine ⟨(measurable_pi_iff.mpr fun i ↦ measurable_wienerIso (e i)).aemeasurable, ?_⟩
  rw [← hof1, ← Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable hm, heuclid,
    hpi, Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable, hof2, Measure.map_id]

/-- **Linear-isometry invariance of joint laws**: any linear isometry `U : WienerH →ₗᵢ[ℝ] WienerH`
preserves the joint distribution of `(wienerIso (h i))_{i ∈ ι}` for any index family `h`. -/
theorem map_wienerIso_comp_linearIsometry (U : WienerH →ₗᵢ[ℝ] WienerH) {ι : Type*}
    (h : ι → WienerH) :
    wienerSeqMeasure.map (fun ω i ↦ wienerIso (U (h i)) ω) =
      wienerSeqMeasure.map (fun ω i ↦ wienerIso (h i) ω) :=
  map_wienerIso_eq_of_inner_eq fun i j ↦ U.inner_map_map (h i) (h j)

/-- **Full-process linear-isometry invariance**: any linear isometry `U : WienerH →ₗᵢ[ℝ] WienerH`
preserves the law of the entire isonormal process `(wienerIso h)_{h ∈ WienerH}`. -/
theorem map_wienerIso_comp_linearIsometry_self (U : WienerH →ₗᵢ[ℝ] WienerH) :
    wienerSeqMeasure.map (fun ω (h : WienerH) ↦ wienerIso (U h) ω) =
      wienerSeqMeasure.map (fun ω (h : WienerH) ↦ wienerIso h ω) :=
  map_wienerIso_comp_linearIsometry U id

end JointGaussianLaw

/-! ### 4. Canonical Infinite-Dimensional Multi-Index Hermite Basis -/

section WienerHermiteBasis

/-- The normalized multi-index Hermite polynomial
`wienerHermitePoly α ω = ∏ k ∈ α.support, H_{α k}(ω k) / √((α k)!)`. -/
def wienerHermitePoly (α : ℕ →₀ ℕ) (ω : WienerOmega) : ℝ :=
  ∏ k ∈ α.support,
    (aeval (ω k) (hermite (α k)) / Real.sqrt (((α k).factorial : ℝ)))

/-- Definitional expansion of `wienerHermitePoly`. -/
lemma wienerHermitePoly_def (α : ℕ →₀ ℕ) :
    wienerHermitePoly α = fun ω ↦
      ∏ k ∈ α.support,
        (aeval (ω k) (hermite (α k)) / Real.sqrt (((α k).factorial : ℝ))) := by rfl

/-- Pointwise evaluation of `wienerHermitePoly`. -/
@[simp, grind =]
lemma wienerHermitePoly_apply (α : ℕ →₀ ℕ) (ω : WienerOmega) :
    wienerHermitePoly α ω =
      ∏ k ∈ α.support,
        (aeval (ω k) (hermite (α k)) / Real.sqrt (((α k).factorial : ℝ))) := by rfl

/-- Every multi-index Hermite polynomial `wienerHermitePoly α` is measurable on `WienerOmega`. -/
@[fun_prop]
theorem measurable_wienerHermitePoly (α : ℕ →₀ ℕ) : Measurable (wienerHermitePoly α) := by
  refine Finset.measurable_prod _ fun k _ ↦ ?_
  have hpoly : Measurable (fun ω : WienerOmega ↦ aeval (ω k) (hermite (α k))) := by
    have : (fun ω : WienerOmega ↦ aeval (ω k) (hermite (α k))) =
        (fun x : ℝ ↦ (Polynomial.map (algebraMap ℤ ℝ) (hermite (α k))).eval x) ∘
          (fun ω : WienerOmega ↦ ω k) := by
      ext ω; simp [Polynomial.aeval_def, Polynomial.eval_map]
    rw [this]
    exact (Polynomial.map (algebraMap ℤ ℝ) (hermite (α k))).continuous.measurable.comp
      (measurable_pi_apply k)
  exact hpoly.div_const _

/-- The zero multi-index Hermite polynomial is identically `1`. -/
theorem wienerHermitePoly_zero (ω : WienerOmega) : wienerHermitePoly 0 ω = 1 := by
  simp [wienerHermitePoly]

/-- At the unit multi-index `Finsupp.single k 1`, `wienerHermitePoly` evaluates to `ω k`. -/
theorem wienerHermitePoly_single_one (k : ℕ) (ω : WienerOmega) :
    wienerHermitePoly (Finsupp.single k 1) ω = ω k := by
  rw [wienerHermitePoly_apply, Finsupp.support_single] <;> simp

private def hermiteProdFin (N : ℕ) (a : Fin N → ℕ) (x : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, (aeval (x i) (hermite (a i)) / Real.sqrt (((a i).factorial : ℝ)))

private lemma hermiteProdFin_ae_eq_basis (N : ℕ) (a : Fin N → ℕ) :
    hermiteProdFin N a =ᵐ[Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)]
      ⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin N) a) := by
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin N) a] with x hx
  rw [hx]
  simp [hermiteProdFin]

private lemma wienerHermitePoly_eq_comp_resN {α : ℕ →₀ ℕ} {N : ℕ}
    (hN : ∀ k ∈ α.support, k < N) (ω : WienerOmega) :
    wienerHermitePoly α ω = hermiteProdFin N (fun i ↦ α i.val) (wienerResN N ω) := by
  have hsub : α.support ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr (hN k hk)
  have hprod : wienerHermitePoly α ω = ∏ k ∈ Finset.range N,
      (aeval (ω k) (hermite (α k)) / Real.sqrt (((α k).factorial : ℝ))) := by
    rw [wienerHermitePoly_apply]
    refine Finset.prod_subset hsub fun k _ hk ↦ ?_
    have hk0 : α k = 0 := Finsupp.notMem_support_iff.mp hk
    simp [hk0]
  rw [hprod, hermiteProdFin]
  simp only [wienerResN_apply]
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ aeval (ω k) (hermite (α k)) / √↑(α k).factorial)]

/-- Every multi-index Hermite polynomial `wienerHermitePoly α` belongs to `L²(wienerSeqMeasure)`. -/
theorem memLp_wienerHermitePoly (α : ℕ →₀ ℕ) :
    MemLp (wienerHermitePoly α) 2 wienerSeqMeasure := by
  let N := α.support.sup (· + 1)
  have hN : ∀ k ∈ α.support, k < N := fun k hk ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup (f := (· + 1)) hk)
  have hmem_fin : MemLp (hermiteProdFin N fun i ↦ α i.val) 2
      (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (Lp.memLp (TauCeti.gaussianHermitePiBasis ℝ (Fin N) fun i ↦ α i.val)).ae_eq
      (hermiteProdFin_ae_eq_basis N _).symm
  have heq : wienerHermitePoly α = (hermiteProdFin N fun i ↦ α i.val) ∘ wienerResN N :=
    funext (wienerHermitePoly_eq_comp_resN hN)
  rw [heq]
  exact hmem_fin.comp_measurePreserving (measurePreserving_wienerResN N)

/-- The canonical `L²(wienerSeqMeasure)` multi-index Hermite vector `wienerHermiteLp α`. -/
def wienerHermiteLp (α : ℕ →₀ ℕ) : Lp ℝ 2 wienerSeqMeasure :=
  (memLp_wienerHermitePoly α).toLp (wienerHermitePoly α)

/-- Definitional expansion of `wienerHermiteLp`. -/
lemma wienerHermiteLp_def (α : ℕ →₀ ℕ) :
    wienerHermiteLp α = (memLp_wienerHermitePoly α).toLp (wienerHermitePoly α) := by rfl

/-- Almost-everywhere representative of `wienerHermiteLp α`. -/
theorem coeFn_wienerHermiteLp (α : ℕ →₀ ℕ) :
    ⇑(wienerHermiteLp α) =ᵐ[wienerSeqMeasure] wienerHermitePoly α :=
  (memLp_wienerHermitePoly α).coeFn_toLp

private lemma wienerHermiteLp_eq_compMeasurePreserving {α : ℕ →₀ ℕ} {N : ℕ}
    (hN : ∀ k ∈ α.support, k < N) :
    wienerHermiteLp α =
      Lp.compMeasurePreserving (wienerResN N) (measurePreserving_wienerResN N)
        (TauCeti.gaussianHermitePiBasis ℝ (Fin N) fun i ↦ α i.val) := by
  apply Lp.ext
  have hcomp := Lp.coeFn_compMeasurePreserving
    (TauCeti.gaussianHermitePiBasis ℝ (Fin N) fun i ↦ α i.val) (measurePreserving_wienerResN N)
  have hres := (measurePreserving_wienerResN N).quasiMeasurePreserving.tendsto_ae.eventually
    (hermiteProdFin_ae_eq_basis N (fun i ↦ α i.val))
  filter_upwards [coeFn_wienerHermiteLp α, hcomp, hres] with ω h1 h2 h3
  rw [h1, wienerHermitePoly_eq_comp_resN hN, h2, Function.comp_apply, h3]

/-- At `Finsupp.single k 1`, `wienerHermiteLp` coincides with `wienerCoordLp k`. -/
theorem wienerHermiteLp_single_one (k : ℕ) :
    wienerHermiteLp (Finsupp.single k 1) = wienerCoordLp k := by
  apply Lp.ext
  filter_upwards [coeFn_wienerHermiteLp (Finsupp.single k 1), coeFn_wienerCoordLp k]
    with ω h1 h2
  rw [h1, wienerHermitePoly_single_one, h2]

/-- The multi-index Hermite family `(wienerHermiteLp α)_{α : ℕ →₀ ℕ}` is orthonormal in
`L²(wienerSeqMeasure)`. -/
theorem orthonormal_wienerHermiteLp : Orthonormal ℝ wienerHermiteLp := by
  rw [orthonormal_iff_ite]
  intro α β
  let N := max (α.support.sup (· + 1)) (β.support.sup (· + 1))
  have hNα : ∀ k ∈ α.support, k < N := fun k hk ↦
    lt_of_lt_of_le (Nat.lt_succ_self k)
      ((Finset.le_sup (f := (· + 1)) hk).trans (le_max_left _ _))
  have hNβ : ∀ k ∈ β.support, k < N := fun k hk ↦
    lt_of_lt_of_le (Nat.lt_succ_self k)
      ((Finset.le_sup (f := (· + 1)) hk).trans (le_max_right _ _))
  rw [wienerHermiteLp_eq_compMeasurePreserving hNα,
    wienerHermiteLp_eq_compMeasurePreserving hNβ]
  let J : Lp ℝ 2 (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)) →ₗᵢ[ℝ]
      Lp ℝ 2 wienerSeqMeasure :=
    Lp.compMeasurePreservingₗᵢ ℝ (wienerResN N) (measurePreserving_wienerResN N)
  change inner ℝ (J (TauCeti.gaussianHermitePiBasis ℝ (Fin N) fun i ↦ α i.val))
    (J (TauCeti.gaussianHermitePiBasis ℝ (Fin N) fun i ↦ β i.val)) = if α = β then 1 else 0
  rw [J.inner_map_map, orthonormal_iff_ite.mp
    (TauCeti.gaussianHermitePiBasis ℝ (Fin N)).orthonormal]
  congr 1
  apply propext
  constructor
  · intro hab
    ext k
    by_cases hk : k < N
    · exact congrFun hab ⟨k, hk⟩
    · have hkα : α k = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hk (hNα k hmem)
      have hkβ : β k = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hk (hNβ k hmem)
      rw [hkα, hkβ]
  · intro h; subst h; rfl

/-- **Completeness of `wienerHermiteLp`**: the orthogonal complement of its linear span in
`L²(wienerSeqMeasure)` is trivial. -/
theorem orthogonal_span_range_wienerHermiteLp_eq_bot :
    (Submodule.span ℝ (Set.range wienerHermiteLp))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun F hF ↦ ?_
  rw [Submodule.mem_orthogonal] at hF
  have hortho : ∀ α : ℕ →₀ ℕ, inner ℝ (wienerHermiteLp α) F = 0 := fun α ↦
    hF _ (Submodule.subset_span ⟨α, rfl⟩)
  have hres_zero : ∀ (N : ℕ) (B : Set (Fin N → ℝ)), MeasurableSet B →
      ∫ ω in wienerResN N ⁻¹' B, F ω ∂wienerSeqMeasure = 0 := by
    intro N B hB
    let J : Lp ℝ 2 (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)) →ₗᵢ[ℝ]
        Lp ℝ 2 wienerSeqMeasure :=
      Lp.compMeasurePreservingₗᵢ ℝ (wienerResN N) (measurePreserving_wienerResN N)
    let φ : StrongDual ℝ (Lp ℝ 2 (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ))) :=
      (innerSL ℝ F).comp J.toContinuousLinearMap
    let FN := (InnerProductSpace.toDual ℝ _).symm φ
    have hFN_eq : ∀ g : Lp ℝ 2 (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)),
        inner ℝ (J g) F = inner ℝ g FN := fun g ↦
      calc inner ℝ (J g) F = inner ℝ F (J g) := real_inner_comm _ _
        _ = φ g := rfl
        _ = inner ℝ FN g := (InnerProductSpace.toDual_symm_apply (x := g) (y := φ)).symm
        _ = inner ℝ g FN := real_inner_comm _ _
    have hFN_zero : FN = 0 := by
      have hrepr : ∀ a : Fin N → ℕ, (TauCeti.gaussianHermitePiBasis ℝ (Fin N)).repr FN a = 0 := by
        intro a
        let α : ℕ →₀ ℕ := ∑ i : Fin N, Finsupp.single i.val (a i)
        have hα_apply : ∀ k : ℕ, α k = if hk : k < N then a ⟨k, hk⟩ else 0 := fun k ↦ by
          have hsum_k : ∀ s : Finset (Fin N), (∑ i ∈ s, Finsupp.single i.val (a i)) k =
              ∑ i ∈ s, (Finsupp.single i.val (a i) : ℕ →₀ ℕ) k := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert j s hj ih => simp [hj]
          dsimp only [α]
          rw [hsum_k]
          by_cases hk : k < N
          · simp only [hk, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro j _ hj
              rw [Finsupp.single_apply, ite_eq_right]
              intro hjk; exact False.elim (hj (Fin.ext hjk.symm))
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          · simp only [hk, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [Finsupp.single_apply, ite_eq_right]
            intro hjk; exact False.elim (hk (hjk ▸ j.isLt))
        have hα_lt : ∀ k ∈ α.support, k < N := fun k hk ↦ by
          by_contra hnot
          have h0 : α k = 0 := by simp only [hα_apply, hnot, ↓reduceDIte]
          exact Finsupp.mem_support_iff.mp hk h0
        have hα_fin : (fun i : Fin N ↦ α i.val) = a := funext fun i ↦ by
          simp only [hα_apply, i.isLt, ↓reduceDIte]
        have hJ_eq : J (TauCeti.gaussianHermitePiBasis ℝ (Fin N) a) = wienerHermiteLp α := by
          have hw := wienerHermiteLp_eq_compMeasurePreserving hα_lt
          rw [hα_fin] at hw
          exact hw.symm
        rw [(TauCeti.gaussianHermitePiBasis ℝ (Fin N)).repr_apply_apply, ← hFN_eq, hJ_eq, hortho α]
      exact (TauCeti.gaussianHermitePiBasis ℝ (Fin N)).repr.injective (by ext a; simp [hrepr a])
    have hG := hFN_eq (indicatorConstLp 2 hB (measure_ne_top _ B) (1 : ℝ))
    rw [hFN_zero, inner_zero_right] at hG
    have hJ_ind : J (indicatorConstLp 2 hB (measure_ne_top _ B) (1 : ℝ)) =
        indicatorConstLp 2 (hB.preimage (measurable_wienerResN N)) (measure_ne_top _ _) (1 : ℝ) :=
      Lp.indicatorConstLp_compMeasurePreserving hB (measure_ne_top _ B) (1 : ℝ)
        (measurePreserving_wienerResN N)
    change inner ℝ (J (indicatorConstLp 2 hB (measure_ne_top _ B) (1 : ℝ))) F = 0 at hG
    rw [hJ_ind, L2.inner_indicatorConstLp_one] at hG
    simpa using hG
  have hae : F =ᵐ[wienerSeqMeasure] 0 := by
    have hintF : Integrable F wienerSeqMeasure := (Lp.memLp F).integrable one_le_two
    refine Lp.ae_eq_zero_of_forall_setIntegral_eq_zero F (by norm_num)
      (fun s _ _ ↦ hintF.integrableOn) (fun u hu _ ↦ ?_)
    have huniv : ∫ ω, F ω ∂wienerSeqMeasure = 0 := by
      simpa using hres_zero 0 Set.univ MeasurableSet.univ
    refine TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders hintF
      huniv (fun s hs ↦ ?_) u hu
    obtain ⟨t, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
    let N := t.sup (· + 1)
    have htN : ∀ k ∈ t, k < N := fun k hk ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup (f := (· + 1)) hk)
    let res : (Fin N → ℝ) → (t → ℝ) := fun x k ↦ x ⟨k.val, htN k.val k.property⟩
    have hres_meas : Measurable res := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
    have hcyl_eq : cylinder t S = wienerResN N ⁻¹' (res ⁻¹' S) := by
      ext ω; rfl
    rw [hcyl_eq]
    exact hres_zero N (res ⁻¹' S) (hS.preimage hres_meas)
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 wienerSeqMeasure).symm)

/-- The canonical infinite-dimensional multi-index Hermite Hilbert basis
`wienerHermiteBasis : HilbertBasis (ℕ →₀ ℕ) ℝ (Lp ℝ 2 wienerSeqMeasure)`. -/
def wienerHermiteBasis : HilbertBasis (ℕ →₀ ℕ) ℝ (Lp ℝ 2 wienerSeqMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_wienerHermiteLp
    orthogonal_span_range_wienerHermiteLp_eq_bot

/-- The `α`-th vector of `wienerHermiteBasis` is `wienerHermiteLp α`. -/
@[simp]
theorem coe_wienerHermiteBasis : ⇑wienerHermiteBasis = wienerHermiteLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_wienerHermiteLp
    orthogonal_span_range_wienerHermiteLp_eq_bot

/-- Almost-everywhere representative of `wienerHermiteBasis α` is `wienerHermitePoly α`. -/
theorem coeFn_wienerHermiteBasis (α : ℕ →₀ ℕ) :
    ⇑(wienerHermiteBasis α) =ᵐ[wienerSeqMeasure] wienerHermitePoly α := by
  rw [coe_wienerHermiteBasis]
  exact coeFn_wienerHermiteLp α

end WienerHermiteBasis

end PaperLib.ProbabilityTheory
