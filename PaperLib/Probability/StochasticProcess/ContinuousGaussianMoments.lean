module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.ProdApproximation

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Fernique Integrability and Moments of Continuous-Path Gaussian Processes

This module develops path-space measurability, rotational invariance, Fernique exponential
integrability, finiteness of all `L^p` moments (`1 ≤ p < ∞`, and more generally `0 ≤ p < ∞`),
continuity of the mean and covariance functions, and `L^p` integrability of the tensor-product
process `(s, t) ↦ f(s) f(t)` for continuous-path real-valued Gaussian processes indexed by a
compact second-countable locally compact space (in particular, any compact metric space).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.IsGaussianProcess.measurable_continuousMap`,
  `ProbabilityTheory.IsGaussianProcess.aemeasurable_continuousMap`,
  `ProbabilityTheory.IsGaussianProcess.aestronglyMeasurable_continuousMap`: Borel measurability
  and strong measurability of continuous-path Gaussian processes valued in `C(T, ℝ)`.
* `ProbabilityTheory.IsGaussianProcess.map_prod_rotation_eq_self`: rotational invariance of
  `(P.map f).prod (P.map f)` on `C(T, ℝ) × C(T, ℝ)` for centered continuous-path Gaussian
  processes.
* `ProbabilityTheory.IsGaussianProcess.exists_integrable_exp_sq_continuousMap`,
  `ProbabilityTheory.IsGaussianProcess.zero_mem_interior_integrableExpSet_sq_norm`: Fernique's
  theorem on `C(T, ℝ)` for arbitrary (not necessarily centered) continuous-path Gaussian processes,
  proved via symmetrization and Fubini's theorem.
* `ProbabilityTheory.IsGaussianProcess.memLp_continuousMap`,
  `ProbabilityTheory.IsGaussianProcess.integrable_continuousMap`,
  `ProbabilityTheory.IsGaussianProcess.integrable_norm_rpow_continuousMap`,
  `ProbabilityTheory.IsGaussianProcess.integrable_norm_pow_continuousMap`: finiteness of all
  `L^p` moments (`p ≠ ∞`) and all real/natural powers of the uniform norm `‖f ω‖`.
* `ProbabilityTheory.IsGaussianProcess.memLp_prod_continuousMap`,
  `ProbabilityTheory.IsGaussianProcess.integrable_prod_continuousMap`: `L^p` integrability of the
  product process `ω ↦ (f ω).prodMul (f ω) : C(T × T, ℝ)` for all `p ≠ ∞`.
* `ProbabilityTheory.IsGaussianProcess.integral_continuousMap_apply`,
  `ProbabilityTheory.IsGaussianProcess.integral_prod_continuousMap_apply`,
  `ProbabilityTheory.IsGaussianProcess.continuous_mean`,
  `ProbabilityTheory.IsGaussianProcess.meanContinuousMap`,
  `ProbabilityTheory.IsGaussianProcess.meanContinuousMap_eq_integral`,
  `ProbabilityTheory.IsGaussianProcess.continuous_covariance`,
  `ProbabilityTheory.IsGaussianProcess.covarianceContinuousMap`,
  `ProbabilityTheory.IsGaussianProcess.covarianceContinuousMap_eq_sub`,
  `ProbabilityTheory.IsGaussianProcess.continuous_variance`: continuity of the mean, covariance,
  and variance functions and Bochner-integral identification on `C(T, ℝ)` and `C(T × T, ℝ)`.

## References

* X. Fernique, *Intégrabilité des vecteurs gaussiens*, C. R. Acad. Sci. Paris Sér. A-B 270 (1970),
  A1698–A1699.
* J.-M. Azaïs and M. Wschebor, *Level Sets and Extrema of Random Processes and Fields*, Wiley,
  2009, Theorem 2.9 and Eq. (2.34).
* Jack M. Buckingham, Ivo Couckuyt, Juergen Branke, *Bayesian Optimization for Non-Convex
  Two-Stage Stochastic Optimization Problems*, arXiv:2408.17387 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Real Topology ProbabilityTheory

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω}

section Measurability

variable [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
  {P : Measure Ω} {f : Ω → C(T, ℝ)}

/-- A continuous-path process `f : Ω → C(T, ℝ)` is Borel measurable if every coordinate evaluation
`ω ↦ f ω t` is measurable. -/
theorem measurable_continuousMap (hmeas : ∀ t : T, Measurable (fun ω ↦ f ω t)) :
    Measurable f :=
  ContinuousMap.measurable_iff_eval.mpr hmeas

/-- Any continuous-path real-valued Gaussian process on a second-countable locally compact space is
`P`-a.e. measurable as a `C(T, ℝ)`-valued random variable. -/
theorem aemeasurable_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    AEMeasurable f P := by
  classical
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hD_count.to_subtype
  let g : D → Ω → ℝ := fun t ↦ (hf.aemeasurable t.val).mk (fun ω ↦ f ω t.val)
  have hg_meas : ∀ t : D, Measurable (g t) := fun t ↦ (hf.aemeasurable t.val).measurable_mk
  have hg_ae : ∀ t : D, (fun ω ↦ f ω t.val) =ᵐ[P] g t := fun t ↦ (hf.aemeasurable t.val).ae_eq_mk
  have h_all : ∀ᵐ ω ∂P, ∀ t : D, f ω t.val = g t ω := ae_all_iff.mpr hg_ae
  let s : Set Ω := {ω | ∀ t : D, f ω t.val = g t ω}
  have hs_compl : P sᶜ = 0 := ae_iff.mp h_all
  obtain ⟨N, hsN, hN_meas, hPN⟩ := exists_measurable_superset_of_null hs_compl
  let f' : Ω → C(T, ℝ) := fun ω ↦ if ω ∈ N then 0 else f ω
  have hf'_meas : Measurable f' := by
    rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := C(T, ℝ)),
      ContinuousMap.borel_eq_iSup_comap_eval_of_dense hD_dense, MeasurableSpace.comap_iSup]
    refine iSup_le fun t ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun ht ↦ ?_
    rw [MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
    have heq : (fun ω ↦ f' ω t) = fun ω ↦ if ω ∈ N then (0 : ℝ) else g ⟨t, ht⟩ ω := by
      ext ω
      by_cases hω : ω ∈ N
      · simp [f', hω]
      · have hωs : ω ∈ s := by
          by_contra hns
          exact hω (hsN hns)
        simp [f', hω, hωs ⟨t, ht⟩]
    change Measurable (fun ω ↦ f' ω t)
    rw [heq]
    exact Measurable.ite hN_meas measurable_const (hg_meas ⟨t, ht⟩)
  have hf_ae : f =ᵐ[P] f' := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hPN
    by_contra hN
    exact hω (by simp [f', hN])
  exact ⟨f', hf'_meas, hf_ae⟩

/-- Any continuous-path real-valued Gaussian process on a compact second-countable locally compact
space is `P`-a.e. strongly measurable into `C(T, ℝ)`. -/
theorem aestronglyMeasurable_continuousMap [CompactSpace T]
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    AEStronglyMeasurable f P :=
  hf.aemeasurable_continuousMap.aestronglyMeasurable

end Measurability

section RotationAndFernique

variable [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
  [LocallyCompactSpace T] {P : Measure Ω} {f : Ω → C(T, ℝ)}

omit [CompactSpace T] in
private lemma comap_prodEval_eq_prod :
    (inferInstance : MeasurableSpace (T → ℝ × ℝ)).comap
        (fun p : C(T, ℝ) × C(T, ℝ) ↦ fun t : T ↦ (p.1 t, p.2 t)) =
      (inferInstance : MeasurableSpace (C(T, ℝ) × C(T, ℝ))) := by
  change (⨆ t : T, (inferInstance : MeasurableSpace (ℝ × ℝ)).comap
      (fun q : T → ℝ × ℝ ↦ q t)).comap
      (fun p : C(T, ℝ) × C(T, ℝ) ↦ fun t : T ↦ (p.1 t, p.2 t)) =
    (ContinuousMap.measurableSpace.comap Prod.fst) ⊔
      (ContinuousMap.measurableSpace.comap Prod.snd)
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, Function.comp_def]
  have hterm : ∀ t : T,
      (inferInstance : MeasurableSpace (ℝ × ℝ)).comap
          (fun p : C(T, ℝ) × C(T, ℝ) ↦ (p.1 t, p.2 t)) =
        ((inferInstance : MeasurableSpace ℝ).comap (fun p : C(T, ℝ) × C(T, ℝ) ↦ p.1 t)) ⊔
        ((inferInstance : MeasurableSpace ℝ).comap (fun p : C(T, ℝ) × C(T, ℝ) ↦ p.2 t)) := by
    intro t
    change (((inferInstance : MeasurableSpace ℝ).comap Prod.fst) ⊔
        ((inferInstance : MeasurableSpace ℝ).comap Prod.snd)).comap
        (fun p : C(T, ℝ) × C(T, ℝ) ↦ (p.1 t, p.2 t)) = _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  simp_rw [hterm, iSup_sup_eq]
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, Function.comp_def]

omit [CompactSpace T] [SecondCountableTopology T] [LocallyCompactSpace T] in
private lemma measurable_prodEval :
    Measurable (fun p : C(T, ℝ) × C(T, ℝ) ↦ fun t : T ↦ (p.1 t, p.2 t)) :=
  Measurable.of_eval fun t ↦
    ((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
      ((ContinuousMap.measurable_eval t).comp measurable_snd)

omit [CompactSpace T] in
private lemma measure_ext_of_map_prodEval {ν₁ ν₂ : Measure (C(T, ℝ) × C(T, ℝ))}
    (h : ν₁.map (fun p : C(T, ℝ) × C(T, ℝ) ↦ fun t : T ↦ (p.1 t, p.2 t)) =
      ν₂.map (fun p : C(T, ℝ) × C(T, ℝ) ↦ fun t : T ↦ (p.1 t, p.2 t))) :
    ν₁ = ν₂ := by
  ext s hs
  have hs' : MeasurableSet[(inferInstance : MeasurableSpace (T → ℝ × ℝ)).comap
      (fun p : C(T, ℝ) × C(T, ℝ) ↦ fun t : T ↦ (p.1 t, p.2 t))] s := by
    rwa [comap_prodEval_eq_prod]
  rcases hs' with ⟨t, ht, rfl⟩
  rw [← Measure.map_apply measurable_prodEval ht, ← Measure.map_apply measurable_prodEval ht, h]

omit [CompactSpace T] [SecondCountableTopology T] [LocallyCompactSpace T] in
private lemma measurable_finsetRestrict (I : Finset T) :
    Measurable (fun g : C(T, ℝ) ↦ fun i : I ↦ g i.val) :=
  Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval i.val

/-- For a centered continuous-path real-valued Gaussian process `f : Ω → C(T, ℝ)` on a compact
second-countable locally compact space, the product law `(P.map f).prod (P.map f)` on
`C(T, ℝ) × C(T, ℝ)` is invariant under every planar rotation `ContinuousLinearMap.rotation θ`. -/
theorem map_prod_rotation_eq_self (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    (hmean : ∀ t : T, ∫ ω, f ω t ∂P = 0) (θ : ℝ) :
    ((P.map f).prod (P.map f)).map (ContinuousLinearMap.rotation θ) =
      (P.map f).prod (P.map f) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hf_ae : AEMeasurable f P := hf.aemeasurable_continuousMap
  let μ : Measure C(T, ℝ) := P.map f
  have : IsProbabilityMeasure μ := inferInstance
  refine measure_ext_of_map_prodEval ?_
  have hrot_meas : Measurable (ContinuousLinearMap.rotation θ :
      C(T, ℝ) × C(T, ℝ) → C(T, ℝ) × C(T, ℝ)) :=
    (ContinuousLinearMap.rotation θ).continuous.measurable
  rw [Measure.map_map measurable_prodEval hrot_meas]
  let X₁ : T → C(T, ℝ) × C(T, ℝ) → ℝ × ℝ :=
    fun t p ↦ ((ContinuousLinearMap.rotation θ p).1 t, (ContinuousLinearMap.rotation θ p).2 t)
  let X₂ : T → C(T, ℝ) × C(T, ℝ) → ℝ × ℝ := fun t p ↦ (p.1 t, p.2 t)
  have hX₁ : AEMeasurable (fun p ↦ (X₁ · p)) (μ.prod μ) :=
    (measurable_prodEval.comp hrot_meas).aemeasurable
  have hX₂ : AEMeasurable (fun p ↦ (X₂ · p)) (μ.prod μ) := measurable_prodEval.aemeasurable
  change (μ.prod μ).map (fun p ↦ (X₁ · p)) = (μ.prod μ).map (fun p ↦ (X₂ · p))
  rw [map_eq_iff_forall_finset_map_restrict_eq hX₁ hX₂]
  intro I
  let rI : C(T, ℝ) → I → ℝ := fun g i ↦ g i.val
  have hrI : Measurable rI := measurable_finsetRestrict I
  let νI : Measure (I → ℝ) := P.map (fun ω ↦ I.restrict (fun t ↦ f ω t))
  have hgauss_I : HasGaussianLaw (fun ω ↦ I.restrict (fun t ↦ f ω t)) P := hf.hasGaussianLaw I
  have : IsGaussian νI := hgauss_I.isGaussian_map
  have hμ_rI : μ.map rI = νI := by
    rw [AEMeasurable.map_map_of_aemeasurable hrI.aemeasurable hf_ae]
    rfl
  have hνI_mean : νI[id] = 0 := by
    ext i
    simp only [Pi.zero_apply]
    have hint_id : Integrable (id : (I → ℝ) → (I → ℝ)) νI := IsGaussian.integrable_id
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).integral_comp_comm
      hint_id
    change (∫ x, x ∂νI) i = 0
    rw [show (∫ x, x ∂νI) i = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i
        (∫ x, id x ∂νI) from rfl, ← hproj]
    simp only [ContinuousLinearMap.proj_apply, id_eq]
    rw [integral_map hgauss_I.aemeasurable (continuous_apply i).aestronglyMeasurable]
    exact hmean i.val
  have hrot_I : (νI.prod νI).map (ContinuousLinearMap.rotation θ) = νI.prod νI :=
    IsGaussian.map_rotation_eq_self hνI_mean θ
  let eI : (I → ℝ) × (I → ℝ) → I → ℝ × ℝ := fun q i ↦ (q.1 i, q.2 i)
  have heI : Measurable eI :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hprod_map : (μ.prod μ).map (Prod.map rI rI) = νI.prod νI := by
    rw [← Measure.map_prod_map μ μ hrI hrI, hμ_rI]
  have hrot_I_meas : Measurable (ContinuousLinearMap.rotation θ :
      (I → ℝ) × (I → ℝ) → (I → ℝ) × (I → ℝ)) :=
    (ContinuousLinearMap.rotation θ).continuous.measurable
  have hL : (fun p : C(T, ℝ) × C(T, ℝ) ↦ I.restrict (X₁ · p)) =
      eI ∘ (ContinuousLinearMap.rotation θ) ∘ Prod.map rI rI := by
    ext p i <;> simp [X₁, eI, rI, ContinuousLinearMap.rotation_apply]
  have hR : (fun p : C(T, ℝ) × C(T, ℝ) ↦ I.restrict (X₂ · p)) =
      eI ∘ Prod.map rI rI := by
    ext p i <;> simp [X₂, eI, rI]
  rw [hL, hR, ← Measure.map_map heI (hrot_I_meas.comp (hrI.prodMap hrI)),
    ← Measure.map_map hrot_I_meas (hrI.prodMap hrI), hprod_map, hrot_I,
    ← Measure.map_map heI (hrI.prodMap hrI), hprod_map]

omit [CompactSpace T] in
private lemma isGaussianProcess_prod_sub (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    IsGaussianProcess (fun t (p : C(T, ℝ) × C(T, ℝ)) ↦ (p.1 - p.2) t)
      ((P.map f).prod (P.map f)) where
  hasGaussianLaw I := by
    have : IsProbabilityMeasure P := hf.isProbabilityMeasure
    have hf_ae : AEMeasurable f P := hf.aemeasurable_continuousMap
    let μ : Measure C(T, ℝ) := P.map f
    have : IsProbabilityMeasure μ := inferInstance
    let rI : C(T, ℝ) → I → ℝ := fun g i ↦ g i.val
    have hrI : Measurable rI := measurable_finsetRestrict I
    let νI : Measure (I → ℝ) := P.map (fun ω ↦ I.restrict (fun t ↦ f ω t))
    have : IsGaussian νI := (hf.hasGaussianLaw I).isGaussian_map
    have hμ_rI : μ.map rI = νI := by
      rw [AEMeasurable.map_map_of_aemeasurable hrI.aemeasurable hf_ae]
      rfl
    let subL : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) - ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)
    have hcomp : (fun p : C(T, ℝ) × C(T, ℝ) ↦ I.restrict (fun t ↦ (p.1 - p.2) t)) =
        subL ∘ Prod.map rI rI := by
      ext p i
      simp [subL, rI]
    have hmeas : Measurable (fun p : C(T, ℝ) × C(T, ℝ) ↦ I.restrict (fun t ↦ (p.1 - p.2) t)) := by
      rw [hcomp]
      exact subL.continuous.measurable.comp (hrI.prodMap hrI)
    refine ⟨hmeas.aemeasurable, ?_⟩
    change IsGaussian ((μ.prod μ).map (fun p : C(T, ℝ) × C(T, ℝ) ↦
      I.restrict (fun t ↦ (p.1 - p.2) t)))
    rw [hcomp, ← Measure.map_map subL.continuous.measurable (hrI.prodMap hrI),
      ← Measure.map_prod_map μ μ hrI hrI, hμ_rI]
    infer_instance

omit [CompactSpace T] in
private lemma integral_prod_sub_eq_zero (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (t : T) :
    ∫ p : C(T, ℝ) × C(T, ℝ), (p.1 - p.2) t ∂((P.map f).prod (P.map f)) = 0 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hf_ae : AEMeasurable f P := hf.aemeasurable_continuousMap
  let μ : Measure C(T, ℝ) := P.map f
  have : IsProbabilityMeasure μ := inferInstance
  have heval_int : Integrable (fun g : C(T, ℝ) ↦ g t) μ := by
    rw [integrable_map_measure (ContinuousMap.measurable_eval t).aestronglyMeasurable hf_ae]
    exact (hf.hasGaussianLaw_eval t).integrable
  have h1 : Integrable (fun p : C(T, ℝ) × C(T, ℝ) ↦ p.1 t) (μ.prod μ) :=
    heval_int.comp_fst μ
  have h2 : Integrable (fun p : C(T, ℝ) × C(T, ℝ) ↦ p.2 t) (μ.prod μ) :=
    heval_int.comp_snd μ
  change ∫ p, (p.1 t - p.2 t) ∂(μ.prod μ) = 0
  rw [integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp [integral_const]

/-- **Fernique's theorem for continuous-path Gaussian processes**: for any (not necessarily
centered) continuous-path real-valued Gaussian process `f : Ω → C(T, ℝ)` on a compact
second-countable locally compact space, there exists `C > 0` such that
`ω ↦ Real.exp (C * ‖f ω‖ ^ 2)` is `P`-integrable. -/
theorem exists_integrable_exp_sq_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    ∃ C : ℝ, 0 < C ∧ Integrable (fun ω ↦ Real.exp (C * ‖f ω‖ ^ 2)) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hf_ae : AEMeasurable f P := hf.aemeasurable_continuousMap
  let μ : Measure C(T, ℝ) := P.map f
  have : IsProbabilityMeasure μ := inferInstance
  let g : C(T, ℝ) × C(T, ℝ) → C(T, ℝ) := fun p ↦ p.1 - p.2
  have hg_cont : Continuous g := continuous_fst.sub continuous_snd
  have hg_gp : IsGaussianProcess (fun t p ↦ g p t) (μ.prod μ) := isGaussianProcess_prod_sub hf
  have hg_mean : ∀ t : T, ∫ p, g p t ∂(μ.prod μ) = 0 := integral_prod_sub_eq_zero hf
  let ν : Measure C(T, ℝ) := (μ.prod μ).map g
  have : IsProbabilityMeasure ν := inferInstance
  have hrot : (ν.prod ν).map (ContinuousLinearMap.rotation (-(π / 4))) = ν.prod ν :=
    hg_gp.map_prod_rotation_eq_self hg_mean (-(π / 4))
  obtain ⟨C, hC_pos, hC_ν⟩ := exists_integrable_exp_sq_of_map_rotation_eq_self hrot
  have hC_prod : Integrable (fun p : C(T, ℝ) × C(T, ℝ) ↦ Real.exp (C * ‖p.1 - p.2‖ ^ 2))
      (μ.prod μ) := by
    have hcont : Continuous (fun z : C(T, ℝ) ↦ Real.exp (C * ‖z‖ ^ 2)) := by fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable hg_cont.aemeasurable).mp hC_ν
  obtain ⟨y₀, hy₀⟩ :
      ∃ y₀ : C(T, ℝ), Integrable (fun x : C(T, ℝ) ↦ Real.exp (C * ‖x - y₀‖ ^ 2)) μ :=
    hC_prod.prod_left_ae.exists
  have hμ_int : Integrable (fun x : C(T, ℝ) ↦ Real.exp ((C / 2) * ‖x‖ ^ 2)) μ := by
    have hle : ∀ x : C(T, ℝ),
        Real.exp ((C / 2) * ‖x‖ ^ 2) ≤
          Real.exp (C * ‖y₀‖ ^ 2) * Real.exp (C * ‖x - y₀‖ ^ 2) := by
      intro x
      rw [← Real.exp_add]
      gcongr
      have hnorm : ‖x‖ ^ 2 ≤ 2 * ‖x - y₀‖ ^ 2 + 2 * ‖y₀‖ ^ 2 := by
        have htri : ‖x‖ ≤ ‖x - y₀‖ + ‖y₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - y₀) y₀
        have hsq : ‖x‖ ^ 2 ≤ (‖x - y₀‖ + ‖y₀‖) ^ 2 := by
          gcongr
        nlinarith [sq_nonneg (‖x - y₀‖ - ‖y₀‖)]
      nlinarith
    refine integrable_of_le_of_le (g₁ := 0)
      (g₂ := fun x ↦ Real.exp (C * ‖y₀‖ ^ 2) * Real.exp (C * ‖x - y₀‖ ^ 2))
      (by fun_prop) (ae_of_all _ fun _ ↦ by positivity) (ae_of_all _ hle)
      (integrable_const _) (hy₀.const_mul _)
  refine ⟨C / 2, by positivity, ?_⟩
  have hcont' : Continuous (fun x : C(T, ℝ) ↦ Real.exp ((C / 2) * ‖x‖ ^ 2)) := by fun_prop
  exact (integrable_map_measure hcont'.aestronglyMeasurable hf_ae).mp hμ_int

end RotationAndFernique

section MomentsAndRegularity

variable [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
  [LocallyCompactSpace T] {P : Measure Ω} {f : Ω → C(T, ℝ)}

/-- For a continuous-path Gaussian process `f : Ω → C(T, ℝ)`, zero lies in the interior of the
exponential integrability set of `ω ↦ ‖f ω‖ ^ 2`. -/
theorem zero_mem_interior_integrableExpSet_sq_norm
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    0 ∈ interior (integrableExpSet (fun ω ↦ ‖f ω‖ ^ 2) P) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  obtain ⟨C, hC_pos, hC⟩ := hf.exists_integrable_exp_sq_continuousMap
  have hcont : Continuous (fun g : C(T, ℝ) ↦ Real.exp (-C * ‖g‖ ^ 2)) := by fun_prop
  have h_aesm : AEStronglyMeasurable (fun ω ↦ Real.exp (-C * ‖f ω‖ ^ 2)) P :=
    hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable_continuousMap
  have hC_neg : Integrable (fun ω ↦ Real.exp (-C * ‖f ω‖ ^ 2)) P := by
    refine integrable_of_le_of_le (g₁ := 0) (g₂ := 1) h_aesm
      (ae_of_all _ fun _ ↦ by positivity) ?_ (integrable_const _) (integrable_const _)
    filter_upwards with ω
    simp only [neg_mul, Pi.one_apply, Real.exp_le_one_iff, Left.neg_nonpos_iff]
    positivity
  have h_subset : Set.Ioo (-C) C ⊆ interior (integrableExpSet (fun ω ↦ ‖f ω‖ ^ 2) P) := by
    rw [IsOpen.subset_interior_iff isOpen_Ioo]
    exact fun x hx ↦ integrable_exp_mul_of_le_of_le hC_neg hC hx.1.le hx.2.le
  exact h_subset ⟨by linarith, hC_pos⟩

/-- A continuous-path real-valued Gaussian process `f : Ω → C(T, ℝ)` belongs to `ℒ^p(P)` for every
finite exponent `p ≠ ∞`. -/
theorem memLp_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp f p P := by
  suffices MemLp (fun ω ↦ ‖f ω‖ ^ 2) (p / 2) P by
    rw [← memLp_norm_rpow_iff (q := 2) hf.aestronglyMeasurable_continuousMap (by simp) (by simp)]
    simpa using this
  lift p to ℝ≥0 using hp
  convert memLp_of_mem_interior_integrableExpSet
    hf.zero_mem_interior_integrableExpSet_sq_norm (p / 2)
  simp

/-- A continuous-path real-valued Gaussian process `f : Ω → C(T, ℝ)` is Bochner integrable. -/
theorem integrable_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    Integrable f P :=
  memLp_one_iff_integrable.mp (hf.memLp_continuousMap (by simp))

/-- Every nonnegative real power `‖f ω‖ ^ p` of the uniform norm of a continuous-path Gaussian
process is `P`-integrable. -/
theorem integrable_norm_rpow_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
  have h := integrable_rpow_of_mem_interior_integrableExpSet
    hf.zero_mem_interior_integrableExpSet_sq_norm (p := p / 2) (by positivity)
  convert h using 1
  ext ω
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

/-- Every natural power `‖f ω‖ ^ n` of the uniform norm of a continuous-path Gaussian process is
`P`-integrable. -/
theorem integrable_norm_pow_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (n : ℕ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ n) P := by
  simpa [Real.rpow_natCast] using
    hf.integrable_norm_rpow_continuousMap (p := (n : ℝ)) (by positivity)

omit [SecondCountableTopology T] [LocallyCompactSpace T] in
private lemma norm_prodMul_le (g h : C(T, ℝ)) :
    ‖g.prodMul h‖ ≤ ‖g‖ * ‖h‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro p
  rw [ContinuousMap.prodMul_apply, norm_mul]
  exact mul_le_mul (g.norm_coe_le_norm p.1) (h.norm_coe_le_norm p.2)
    (norm_nonneg _) (norm_nonneg _)

omit [SecondCountableTopology T] [LocallyCompactSpace T] in
private lemma continuous_prodMul_self :
    Continuous (fun g : C(T, ℝ) ↦ g.prodMul g) := by
  have hfst : Continuous (fun g : C(T, ℝ) ↦ g.comp (ContinuousMap.fst : C(T × T, T))) := by
    refine LipschitzWith.continuous (K := 1) fun g₁ g₂ ↦ ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro p
    simpa using (g₁ - g₂).norm_coe_le_norm p.1
  have hsnd : Continuous (fun g : C(T, ℝ) ↦ g.comp (ContinuousMap.snd : C(T × T, T))) := by
    refine LipschitzWith.continuous (K := 1) fun g₁ g₂ ↦ ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro p
    simpa using (g₁ - g₂).norm_coe_le_norm p.2
  simpa only [ContinuousMap.prodMul_def, Pi.mul_def] using hfst.mul hsnd

/-- The tensor-product process `ω ↦ (f ω).prodMul (f ω)` in `C(T × T, ℝ)`, given pointwise by
`(s, t) ↦ f ω s * f ω t`, belongs to `ℒ^p(P)` for every finite exponent `p ≠ ∞`. -/
theorem memLp_prod_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (f ω).prodMul (f ω)) p P := by
  lift p to ℝ≥0 using hp
  have hsq : MemLp (fun ω ↦ ‖f ω‖ ^ 2) p P :=
    memLp_of_mem_interior_integrableExpSet hf.zero_mem_interior_integrableExpSet_sq_norm p
  have haesm : AEStronglyMeasurable (fun ω ↦ (f ω).prodMul (f ω)) P :=
    continuous_prodMul_self.comp_aestronglyMeasurable hf.aestronglyMeasurable_continuousMap
  refine hsq.mono' haesm (ae_of_all P fun ω ↦ ?_)
  simpa [sq] using norm_prodMul_le (f ω) (f ω)

/-- The tensor-product process `ω ↦ (f ω).prodMul (f ω)` in `C(T × T, ℝ)` is Bochner integrable. -/
theorem integrable_prod_continuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    Integrable (fun ω ↦ (f ω).prodMul (f ω)) P :=
  memLp_one_iff_integrable.mp (hf.memLp_prod_continuousMap (by simp))

/-- Pointwise evaluation commutes with the `C(T, ℝ)`-valued Bochner integral of a continuous-path
Gaussian process. -/
theorem integral_continuousMap_apply (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (t : T) :
    (∫ ω, f ω ∂P) t = ∫ ω, f ω t ∂P :=
  ((ContinuousMap.evalCLM ℝ t).integral_comp_comm hf.integrable_continuousMap).symm

/-- Pointwise evaluation commutes with the `C(T × T, ℝ)`-valued Bochner integral of the
tensor-product process `ω ↦ (f ω).prodMul (f ω)`. -/
theorem integral_prod_continuousMap_apply (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    (p : T × T) :
    (∫ ω, (f ω).prodMul (f ω) ∂P) p = ∫ ω, f ω p.1 * f ω p.2 ∂P := by
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.prodMul_apply] using
    ((ContinuousMap.evalCLM ℝ p).integral_comp_comm hf.integrable_prod_continuousMap).symm

/-- The mean function `t ↦ ∫ ω, f ω t ∂P` of a continuous-path Gaussian process on a compact
second-countable locally compact space is continuous. -/
theorem continuous_mean (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    Continuous (fun t : T ↦ ∫ ω, f ω t ∂P) := by
  have heq : (fun t : T ↦ ∫ ω, f ω t ∂P) = ⇑(∫ ω, f ω ∂P) := by
    ext t
    exact (hf.integral_continuousMap_apply t).symm
  rw [heq]
  exact (∫ ω, f ω ∂P).continuous

/-- The mean function of a continuous-path Gaussian process packaged as an element of `C(T, ℝ)`. -/
noncomputable def meanContinuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) : C(T, ℝ) :=
  ⟨fun t ↦ ∫ ω, f ω t ∂P, hf.continuous_mean⟩

/-- Pointwise evaluation of `meanContinuousMap`. -/
@[simp, grind =]
theorem meanContinuousMap_apply (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (t : T) :
    hf.meanContinuousMap t = ∫ ω, f ω t ∂P := by
  rfl

/-- The packaged continuous mean function equals the `C(T, ℝ)`-valued Bochner integral of `f`. -/
theorem meanContinuousMap_eq_integral (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    hf.meanContinuousMap = ∫ ω, f ω ∂P := by
  ext t
  exact (hf.integral_continuousMap_apply t).symm

/-- The covariance function `(s, t) ↦ cov[f · s, f · t; P]` of a continuous-path Gaussian process
on a compact second-countable locally compact space is jointly continuous on `T × T`. -/
theorem continuous_covariance (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    Continuous (fun p : T × T ↦ cov[fun ω ↦ f ω p.1, fun ω ↦ f ω p.2; P]) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have heq : (fun p : T × T ↦ cov[fun ω ↦ f ω p.1, fun ω ↦ f ω p.2; P]) =
      fun p : T × T ↦ (∫ ω, (f ω).prodMul (f ω) ∂P) p -
        (∫ ω, f ω ∂P) p.1 * (∫ ω, f ω ∂P) p.2 := by
    ext p
    rw [covariance_eq_sub (hf.hasGaussianLaw_eval p.1).memLp_two
      (hf.hasGaussianLaw_eval p.2).memLp_two,
      hf.integral_prod_continuousMap_apply p,
      hf.integral_continuousMap_apply p.1, hf.integral_continuousMap_apply p.2]
    rfl
  rw [heq]
  exact (∫ ω, (f ω).prodMul (f ω) ∂P).continuous.sub
    (((∫ ω, f ω ∂P).continuous.comp continuous_fst).mul
      ((∫ ω, f ω ∂P).continuous.comp continuous_snd))

/-- The covariance function of a continuous-path Gaussian process packaged as an element of
`C(T × T, ℝ)`. -/
noncomputable def covarianceContinuousMap (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    C(T × T, ℝ) :=
  ⟨fun p ↦ cov[fun ω ↦ f ω p.1, fun ω ↦ f ω p.2; P], hf.continuous_covariance⟩

/-- Pointwise evaluation of `covarianceContinuousMap`. -/
@[simp, grind =]
theorem covarianceContinuousMap_apply (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (p : T × T) :
    hf.covarianceContinuousMap p = cov[fun ω ↦ f ω p.1, fun ω ↦ f ω p.2; P] := by
  rfl

/-- The packaged continuous covariance kernel equals the Bochner integral of the tensor-product
process minus the tensor square of the continuous mean function. -/
theorem covarianceContinuousMap_eq_sub (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    hf.covarianceContinuousMap =
      (∫ ω, (f ω).prodMul (f ω) ∂P) - hf.meanContinuousMap.prodMul hf.meanContinuousMap := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  ext p
  simp only [covarianceContinuousMap_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousMap.prodMul_apply, meanContinuousMap_apply]
  rw [covariance_eq_sub (hf.hasGaussianLaw_eval p.1).memLp_two
    (hf.hasGaussianLaw_eval p.2).memLp_two, hf.integral_prod_continuousMap_apply p]
  rfl

/-- The variance function `t ↦ Var[f · t; P]` of a continuous-path Gaussian process on a compact
second-countable locally compact space is continuous. -/
theorem continuous_variance (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    Continuous (fun t : T ↦ Var[fun ω ↦ f ω t; P]) := by
  have heq : (fun t : T ↦ Var[fun ω ↦ f ω t; P]) =
      fun t : T ↦ cov[fun ω ↦ f ω t, fun ω ↦ f ω t; P] := by
    ext t
    exact (covariance_self (hf.aemeasurable t)).symm
  rw [heq]
  exact hf.continuous_covariance.comp (continuous_id.prodMk continuous_id)

end MomentsAndRegularity

end ProbabilityTheory.IsGaussianProcess
