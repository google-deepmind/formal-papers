module

public import PaperLib.Analysis.Sobolev.TorusChannel
public import PaperLib.Probability.LogSobolev.Circle

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Tensorized Logarithmic Sobolev Inequalities on Flat Tori and Circle Products

This module tensorizes the compact-circle logarithmic Sobolev and Fisher-information inequalities
from `PaperLib.Probability.LogSobolev.Circle` across finite flat unit tori
`UnitAddTorus (Fin k)` (`MeasureTheory.Measure.entropy_pi_le`) and product manifolds
`UnitAddTorus (Fin k) × AddCircle T` (`MeasureTheory.Measure.entropy_prod_le`), both for normalized
Haar probability measures and for unnormalized Haar `volume` of total mass `T`.

## Main declarations

* `MeasureTheory.Measure.entropy_unitAddTorus_sq_le`,
  `MeasureTheory.Measure.entropy_unitAddTorus_le_fisher`: tensorized quadratic and
  Fisher-information logarithmic Sobolev inequalities on `UnitAddTorus (Fin k)`.
* `MeasureTheory.Measure.entropy_unitAddTorus_prod_haarAddCircle_sq_le`,
  `MeasureTheory.Measure.entropy_unitAddTorus_prod_haarAddCircle_le_fisher`,
  `MeasureTheory.Measure.entropy_unitAddTorus_prod_addCircle_sq_add_log_mul_integral_le`,
  `MeasureTheory.Measure.entropy_unitAddTorus_prod_addCircle_add_log_mul_integral_le_fisher`,
  `MeasureTheory.Measure.entropy_unitAddTorus_prod_addCircle_sq_le`,
  `MeasureTheory.Measure.entropy_unitAddTorus_prod_addCircle_le_fisher`: tensorized quadratic and
  Fisher-information logarithmic Sobolev inequalities on `UnitAddTorus (Fin k) × AddCircle T`.
* `MeasureTheory.Measure.torusCircleCosineDensity`,
  `MeasureTheory.Measure.exists_unitAddTorus_prod_addCircle_fisher_pos`: explicit positive- and
  zero-entropy densities on `UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)`.

## References

* M. Bruna, M. Burger, A. Esposito, S. M. Schulz, *Phase Separation in Systems of Interacting
  Active Brownian Particles*, arXiv:2110.07054 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory.Measure

open AddCircle TauCeti.UnitAddTorus

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma entropy_smul_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : ℝ} (hT : 0 < T) (f : X → ℝ) :
    (ENNReal.ofReal T • μ).entropy f + Real.log T * ∫ x, f x ∂(ENNReal.ofReal T • μ) =
      T * μ.entropy f := by
  rw [entropy_smul_measure μ (ENNReal.ofReal T) f, integral_smul_measure,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul]
  ring

/-! ### Tensorized logarithmic Sobolev inequalities on `UnitAddTorus (Fin k)` -/

section FlatTorusLSI

/-- **Logarithmic Sobolev inequality on the flat unit torus `UnitAddTorus (Fin k)`**: for every
`k : ℕ` and every `u : UnitAddTorus (Fin k) → ℝ` with `C¹` periodic lift `torusLift u`,
`volume.entropy (u²) ≤ 10 * ∫ ∑ i, (torusPartDeriv u i)²`. -/
theorem entropy_unitAddTorus_sq_le {k : ℕ} {u : UnitAddTorus (Fin k) → ℝ}
    (hu : ContDiff ℝ 1 (torusLift u)) :
    (volume : Measure (UnitAddTorus (Fin k))).entropy (fun x ↦ u x ^ 2) ≤
      10 * ∫ x : UnitAddTorus (Fin k), ∑ i : Fin k, torusPartDeriv u i x ^ 2 := by
  let μ : Fin k → Measure UnitAddCircle := fun _ ↦ (volume : Measure UnitAddCircle)
  have hvol : (volume : Measure (UnitAddTorus (Fin k))) = Measure.pi μ := volume_pi
  have hu_cont : Continuous u := continuous_of_contDiff_torusLift hu
  have hu2_int : Integrable (fun x ↦ u x ^ 2) (Measure.pi μ) := by
    rw [← hvol]; exact integrable_of_continuous_compact (hu_cont.pow 2)
  have hu2log_int : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) (Measure.pi μ) := by
    rw [← hvol]
    exact integrable_of_continuous_compact (Real.continuous_mul_log.comp (hu_cont.pow 2))
  have hpi : (Measure.pi μ).entropy (fun x ↦ u x ^ 2) ≤
      ∑ i : Fin k, ∫ x, (μ i).entropy (fun y ↦ u (Function.update x i y) ^ 2) ∂Measure.pi μ := by
    simpa only [TauCeti.entropyAlong_def] using
      TauCeti.entropy_pi_le_sum_integral μ (Eventually.of_forall fun x ↦ sq_nonneg (u x))
        hu2_int.aestronglyMeasurable hu2log_int
  have hslice : ∀ (i : Fin k) (x : UnitAddTorus (Fin k)),
      (μ i).entropy (fun y ↦ u (Function.update x i y) ^ 2) ≤
        10 * ∫ y : UnitAddCircle, torusPartDeriv u i (Function.update x i y) ^ 2 := by
    intro i x
    obtain ⟨w, rfl⟩ := surjective_coe x
    let sliceFun : UnitAddCircle → ℝ :=
      fun z ↦ u (Function.update (fun j ↦ (w j : UnitAddCircle)) i z)
    have hcd : ContDiff ℝ 1 fun s : ℝ ↦ sliceFun (s : UnitAddCircle) := by
      have heq : (fun s : ℝ ↦ sliceFun (s : UnitAddCircle)) =
          fun s : ℝ ↦ torusLift u (Function.update w i s) := funext fun s ↦ by
        dsimp only [sliceFun]
        rw [torusLift_apply]; congr 1; ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [heq]
      refine hu.comp (contDiff_pi.2 fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne hj]
        exact contDiff_const
    have hder : ∀ y : UnitAddCircle,
        addCircleDeriv sliceFun y =
          torusPartDeriv u i (Function.update (fun j ↦ (w j : UnitAddCircle)) i y) := fun y ↦ by
      dsimp only [sliceFun]
      rw [addCircleDeriv_apply, torusPartDeriv_apply]; congr 1; funext s; congr 1; ext j
      by_cases hj : j = i
      · subst hj; simp [Pi.single_eq_same]
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have hlsi := entropy_unitAddCircle_sq_le (u := sliceFun) hcd
    simpa only [μ, sliceFun, hder] using hlsi
  have hcoord : ∀ i : Fin k,
      ∫ x, (μ i).entropy (fun y ↦ u (Function.update x i y) ^ 2) ∂Measure.pi μ ≤
        10 * ∫ x : UnitAddTorus (Fin k), torusPartDeriv u i x ^ 2 := fun i ↦ by
    have hpd_cont : Continuous fun z : UnitAddTorus (Fin k) ↦ torusPartDeriv u i z ^ 2 :=
      (continuous_torusPartDeriv hu i).pow 2
    have hpd_int : Integrable (fun z ↦ torusPartDeriv u i z ^ 2) (Measure.pi μ) := by
      rw [← hvol]; exact integrable_of_continuous_compact hpd_cont
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    have hrhs_int : Integrable
        (fun x ↦ 10 * ∫ y : UnitAddCircle, torusPartDeriv u i (Function.update x i y) ^ 2)
        (Measure.pi μ) :=
      ((hmp.integrable_comp_of_integrable hpd_int).integral_prod_left).const_mul 10
    have hent_int : Integrable
        (fun x ↦ (μ i).entropy (fun y ↦ u (Function.update x i y) ^ 2)) (Measure.pi μ) :=
      (TauCeti.integrable_entropyAlong μ hu2_int.aestronglyMeasurable hu2log_int i).congr
        (Eventually.of_forall fun x ↦ TauCeti.entropyAlong_def μ (fun x ↦ u x ^ 2) i x)
    calc ∫ x, (μ i).entropy (fun y ↦ u (Function.update x i y) ^ 2) ∂Measure.pi μ
        ≤ ∫ x, (10 * ∫ y, torusPartDeriv u i (Function.update x i y) ^ 2 ∂μ i) ∂Measure.pi μ :=
          integral_mono hent_int hrhs_int (fun x ↦ hslice i x)
      _ = 10 * ∫ x, ∫ y, torusPartDeriv u i (Function.update x i y) ^ 2 ∂μ i ∂Measure.pi μ :=
          integral_const_mul _ _
      _ = 10 * ∫ x, torusPartDeriv u i x ^ 2 ∂Measure.pi μ := by
          rw [TauCeti.integral_integral_update_pi μ i hpd_int]
      _ = 10 * ∫ x : UnitAddTorus (Fin k), torusPartDeriv u i x ^ 2 := by rw [hvol]
  rw [hvol]
  calc (Measure.pi μ).entropy (fun x ↦ u x ^ 2)
      ≤ ∑ i : Fin k, ∫ x, (μ i).entropy (fun y ↦ u (Function.update x i y) ^ 2) ∂Measure.pi μ :=
        hpi
    _ ≤ ∑ i : Fin k, 10 * ∫ x : UnitAddTorus (Fin k), torusPartDeriv u i x ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 10 * ∑ i : Fin k, ∫ x : UnitAddTorus (Fin k), torusPartDeriv u i x ^ 2 := by
        rw [Finset.mul_sum]
    _ = 10 * ∫ x : UnitAddTorus (Fin k), ∑ i : Fin k, torusPartDeriv u i x ^ 2 := by
        rw [← integral_finsetSum (f := fun i x ↦ torusPartDeriv u i x ^ 2) Finset.univ fun i _ ↦
          integrable_of_continuous_compact ((continuous_torusPartDeriv hu i).pow 2)]

/-- **Fisher-information logarithmic Sobolev inequality on `UnitAddTorus (Fin k)`**: for every
`k : ℕ` and every strictly positive `g : UnitAddTorus (Fin k) → ℝ` with `C¹` lift `torusLift g`,
`volume.entropy g ≤ (5 / 2) * ∫ (∑ i, (torusPartDeriv g i)²) / g`. -/
theorem entropy_unitAddTorus_le_fisher {k : ℕ} {g : UnitAddTorus (Fin k) → ℝ}
    (hg : ContDiff ℝ 1 (torusLift g)) (hg_pos : ∀ x, 0 < g x) :
    (volume : Measure (UnitAddTorus (Fin k))).entropy g ≤
      (5 / 2) * ∫ x : UnitAddTorus (Fin k), (∑ i : Fin k, torusPartDeriv g i x ^ 2) / g x := by
  let u : UnitAddTorus (Fin k) → ℝ := fun x ↦ Real.sqrt (g x)
  have hu : ContDiff ℝ 1 (torusLift u) := by
    rw [show torusLift u = fun y ↦ Real.sqrt (torusLift g y) from
      funext fun y ↦ by simp [u, torusLift_apply]]
    exact hg.sqrt fun y ↦ by rw [torusLift_apply]; exact (hg_pos _).ne'
  have hu2 : (fun x ↦ u x ^ 2) = g := funext fun x ↦ Real.sq_sqrt (hg_pos x).le
  have hderiv : ∀ (i : Fin k) (x : UnitAddTorus (Fin k)),
      torusPartDeriv u i x ^ 2 = torusPartDeriv g i x ^ 2 / (4 * g x) := fun i x ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ g (x + Pi.single i (s : UnitAddCircle)))
        (torusPartDeriv g i x) 0 := by
      simpa using hasDerivAt_torus_single hg i x 0
    have hsq : torusPartDeriv u i x = torusPartDeriv g i x / (2 * Real.sqrt (g x)) := by
      have hd := (h0.sqrt (by simpa using (hg_pos x).ne')).deriv
      simpa [u, torusPartDeriv_apply] using hd
    rw [hsq, div_pow, mul_pow, Real.sq_sqrt (hg_pos x).le]
    ring
  have hsum : ∀ x : UnitAddTorus (Fin k),
      (∑ i : Fin k, torusPartDeriv u i x ^ 2) =
        (1 / 4 : ℝ) * ((∑ i : Fin k, torusPartDeriv g i x ^ 2) / g x) := fun x ↦ by
    simp_rw [hderiv, ← Finset.sum_div]
    ring
  calc (volume : Measure (UnitAddTorus (Fin k))).entropy g
      = (volume : Measure (UnitAddTorus (Fin k))).entropy (fun x ↦ u x ^ 2) := by rw [hu2]
    _ ≤ 10 * ∫ x : UnitAddTorus (Fin k), ∑ i : Fin k, torusPartDeriv u i x ^ 2 :=
        entropy_unitAddTorus_sq_le hu
    _ = (5 / 2) * ∫ x : UnitAddTorus (Fin k),
          (∑ i : Fin k, torusPartDeriv g i x ^ 2) / g x := by
        simp_rw [hsum]; rw [integral_const_mul]; ring

end FlatTorusLSI

/-! ### Tensorized logarithmic Sobolev inequalities on `UnitAddTorus (Fin k) × AddCircle T` -/

section ProductTorusCircleLift

variable {k : ℕ} {T : ℝ}

private lemma isOpenQuotientMap_prod_coe :
    IsOpenQuotientMap (fun q : (Fin k → ℝ) × ℝ ↦
      (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AddCircle T))) :=
  isOpenQuotientMap_coe.prodMap QuotientAddGroup.isOpenQuotientMap_mk

private lemma continuous_prod_of_lift {v : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hv : Continuous fun q : (Fin k → ℝ) × ℝ ↦
      v (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AddCircle T))) :
    Continuous v :=
  (isOpenQuotientMap_prod_coe (k := k) (T := T)).isQuotientMap.continuous_iff.2 hv

private lemma continuous_prod_torusPartDeriv {u : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 (fun q : (Fin k → ℝ) × ℝ ↦
      u (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AddCircle T))))
    (i : Fin k) :
    Continuous fun p : UnitAddTorus (Fin k) × AddCircle T ↦
      torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 := by
  let U : (Fin k → ℝ) × ℝ → ℝ :=
    fun q ↦ u (fun j ↦ (q.1 j : UnitAddCircle), (q.2 : AddCircle T))
  refine continuous_prod_of_lift ?_
  dsimp only
  have heq : (fun q : (Fin k → ℝ) × ℝ ↦
      torusPartDeriv (fun x ↦ u (x, (q.2 : AddCircle T))) i (fun j ↦ (q.1 j : UnitAddCircle))) =
      fun q ↦ fderiv ℝ U q (Pi.single i 1, 0) := funext fun q ↦ by
    rw [torusPartDeriv_coe]
    have hdiff : DifferentiableAt ℝ U q := hu.differentiable one_ne_zero q
    have hupd : ∀ r : ℝ, Function.update q.1 i r = q.1 + (r - q.1 i) • Pi.single i (1 : ℝ) :=
      fun r ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Pi.single_eq_same]
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have h1 : HasDerivAt (fun r : ℝ ↦ (q.1 + (r - q.1 i) • Pi.single i (1 : ℝ), q.2))
        (Pi.single i (1 : ℝ), (0 : ℝ)) (q.1 i) := by
      have hx : HasDerivAt (fun r : ℝ ↦ q.1 + (r - q.1 i) • Pi.single i (1 : ℝ))
          (Pi.single i (1 : ℝ)) (q.1 i) := by
        simpa using (((hasDerivAt_id (q.1 i)).sub_const (q.1 i)).smul_const
          (Pi.single i (1 : ℝ))).const_add q.1
      exact hx.prodMk (hasDerivAt_const (q.1 i) q.2)
    have hfun : (fun r : ℝ ↦ torusLift (fun x ↦ u (x, (q.2 : AddCircle T)))
        (Function.update q.1 i r)) =
        U ∘ fun r : ℝ ↦ (q.1 + (r - q.1 i) • Pi.single i (1 : ℝ), q.2) :=
      funext fun r ↦ by rw [torusLift_apply, hupd r, Function.comp_apply]
    have hdf : HasFDerivAt U (fderiv ℝ U q)
        (q.1 + (q.1 i - q.1 i) • Pi.single i (1 : ℝ), q.2) := by
      rw [show (q.1 + (q.1 i - q.1 i) • Pi.single i (1 : ℝ), q.2) = q by simp]
      exact hdiff.hasFDerivAt
    rw [hfun]
    exact (hdf.comp_hasDerivAt (q.1 i) h1).deriv
  rw [heq]
  exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_prod_addCircleDeriv {u : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 (fun q : (Fin k → ℝ) × ℝ ↦
      u (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AddCircle T)))) :
    Continuous fun p : UnitAddTorus (Fin k) × AddCircle T ↦
      addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 := by
  let U : (Fin k → ℝ) × ℝ → ℝ :=
    fun q ↦ u (fun j ↦ (q.1 j : UnitAddCircle), (q.2 : AddCircle T))
  refine continuous_prod_of_lift ?_
  have heq : (fun q : (Fin k → ℝ) × ℝ ↦
      addCircleDeriv (fun θ ↦ u (fun j ↦ (q.1 j : UnitAddCircle), θ)) (q.2 : AddCircle T)) =
      fun q ↦ fderiv ℝ U q (0, 1) := funext fun q ↦ by
    rw [addCircleDeriv_coe]
    have hdiff : DifferentiableAt ℝ U q := hu.differentiable one_ne_zero q
    have h1 : HasDerivAt (fun s : ℝ ↦ (q.1, s)) (0, (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2 h1).deriv
  rw [heq]
  exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

end ProductTorusCircleLift

section ProductTorusCircleLSI

variable {k : ℕ} {T : ℝ} [hT : Fact (0 < T)]

/-- **Logarithmic Sobolev inequality on `UnitAddTorus (Fin k) × AddCircle T` (normalized product
probability measure)**: for every `T > 0` and every `u` with `C¹` lift on `(Fin k → ℝ) × ℝ`,
`(volume.prod haarAddCircle).entropy (u²) ≤ max 10 (10 * T²) * ∫ (∑ i, (∂_i u)² + (∂_θ u)²)`. -/
theorem entropy_unitAddTorus_prod_haarAddCircle_sq_le
    {u : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 (fun p : (Fin k → ℝ) × ℝ ↦
      u (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AddCircle T)))) :
    ((volume : Measure (UnitAddTorus (Fin k))).prod (AddCircle.haarAddCircle (T := T))).entropy
        (fun p ↦ u p ^ 2) ≤
      max 10 (10 * T ^ 2) * ∫ p : UnitAddTorus (Fin k) × AddCircle T,
        ((∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2)
        ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle) := by
  let μ : Measure (UnitAddTorus (Fin k)) := volume
  let ν : Measure (AddCircle T) := AddCircle.haarAddCircle
  have : IsProbabilityMeasure μ := by dsimp [μ]; rw [volume_pi]; infer_instance
  have hu_cont : Continuous u := continuous_prod_of_lift hu.continuous
  have hu2_int : Integrable (fun p ↦ u p ^ 2) (μ.prod ν) :=
    integrable_of_continuous_compact (hu_cont.pow 2)
  have hu2log_int : Integrable (fun p ↦ u p ^ 2 * Real.log (u p ^ 2)) (μ.prod ν) :=
    integrable_of_continuous_compact (Real.continuous_mul_log.comp (hu_cont.pow 2))
  have hcA : Continuous fun p : UnitAddTorus (Fin k) × AddCircle T ↦
      ∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2 :=
    continuous_finsetSum _ fun i _ ↦ (continuous_prod_torusPartDeriv hu i).pow 2
  have hcB : Continuous fun p : UnitAddTorus (Fin k) × AddCircle T ↦
      addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2 :=
    (continuous_prod_addCircleDeriv hu).pow 2
  have hiA : Integrable (fun p : UnitAddTorus (Fin k) × AddCircle T ↦
      ∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) (μ.prod ν) :=
    integrable_of_continuous_compact hcA
  have hiB : Integrable (fun p : UnitAddTorus (Fin k) × AddCircle T ↦
      addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2) (μ.prod ν) :=
    integrable_of_continuous_compact hcB
  have h1 : ∫ x, ν.entropy (fun θ ↦ u (x, θ) ^ 2) ∂μ ≤
      max 10 (10 * T ^ 2) * ∫ p, addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2 ∂(μ.prod ν) := by
    have hslice : ∀ x : UnitAddTorus (Fin k),
        ν.entropy (fun θ ↦ u (x, θ) ^ 2) ≤
          max 10 (10 * T ^ 2) * ∫ θ, addCircleDeriv (fun θ ↦ u (x, θ)) θ ^ 2 ∂ν := fun x ↦ by
      obtain ⟨y, rfl⟩ := surjective_coe x
      have hcd : ContDiff ℝ 1 fun s : ℝ ↦
          u (fun i ↦ (y i : UnitAddCircle), (s : AddCircle T)) :=
        hu.comp (contDiff_const.prodMk contDiff_id)
      exact (entropy_haarAddCircle_sq_le hcd).trans
        (mul_le_mul_of_nonneg_right (le_max_right 10 (10 * T ^ 2))
          (integral_nonneg fun _ ↦ sq_nonneg _))
    calc ∫ x, ν.entropy (fun θ ↦ u (x, θ) ^ 2) ∂μ
        ≤ ∫ x, (max 10 (10 * T ^ 2) * ∫ θ, addCircleDeriv (fun θ ↦ u (x, θ)) θ ^ 2 ∂ν) ∂μ :=
          integral_mono
            (integrable_entropy_prod_left μ ν (fun p ↦ u p ^ 2) hu2log_int
              (integrable_marginal_mul_log_left μ ν hu2_int hu2log_int))
            (hiB.integral_prod_left.const_mul _) hslice
      _ = max 10 (10 * T ^ 2) * ∫ x, ∫ θ, addCircleDeriv (fun θ ↦ u (x, θ)) θ ^ 2 ∂ν ∂μ :=
          integral_const_mul _ _
      _ = max 10 (10 * T ^ 2) * ∫ p, addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2 ∂(μ.prod ν) := by
          rw [← integral_prod _ hiB]
  have h2 : ∫ θ, μ.entropy (fun x ↦ u (x, θ) ^ 2) ∂ν ≤
      max 10 (10 * T ^ 2) *
        ∫ p, (∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) ∂(μ.prod ν) := by
    have hslice : ∀ θ : AddCircle T,
        μ.entropy (fun x ↦ u (x, θ) ^ 2) ≤
          max 10 (10 * T ^ 2) *
            ∫ x, (∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, θ)) i x ^ 2) ∂μ := fun θ ↦ by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hcd : ContDiff ℝ 1 (torusLift (fun x ↦ u (x, (s : AddCircle T)))) := by
        rw [torusLift_def]
        exact hu.comp (contDiff_id.prodMk contDiff_const)
      exact (entropy_unitAddTorus_sq_le hcd).trans
        (mul_le_mul_of_nonneg_right (le_max_left 10 (10 * T ^ 2))
          (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    calc ∫ θ, μ.entropy (fun x ↦ u (x, θ) ^ 2) ∂ν
        ≤ ∫ θ, (max 10 (10 * T ^ 2) *
            ∫ x, (∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, θ)) i x ^ 2) ∂μ) ∂ν :=
          integral_mono
            (integrable_entropy_prod_right μ ν (fun p ↦ u p ^ 2) hu2log_int
              (integrable_marginal_mul_log_right μ ν hu2_int hu2log_int))
            (hiA.integral_prod_right.const_mul _) hslice
      _ = max 10 (10 * T ^ 2) *
            ∫ θ, ∫ x, (∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, θ)) i x ^ 2) ∂μ ∂ν :=
          integral_const_mul _ _
      _ = max 10 (10 * T ^ 2) *
            ∫ p, (∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) ∂(μ.prod ν) := by
          rw [← integral_prod_symm _ hiA]
  calc (μ.prod ν).entropy (fun p ↦ u p ^ 2)
      ≤ (∫ x, ν.entropy (fun θ ↦ u (x, θ) ^ 2) ∂μ) +
          ∫ θ, μ.entropy (fun x ↦ u (x, θ) ^ 2) ∂ν :=
        entropy_prod_le μ ν (fun p ↦ u p ^ 2) (Eventually.of_forall fun p ↦ sq_nonneg (u p))
          hu2_int hu2log_int
    _ ≤ max 10 (10 * T ^ 2) * ∫ p, addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2 ∂(μ.prod ν) +
          max 10 (10 * T ^ 2) *
            ∫ p, (∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) ∂(μ.prod ν) :=
        add_le_add h1 h2
    _ = max 10 (10 * T ^ 2) * ∫ p,
          ((∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
            addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2) ∂(μ.prod ν) := by
        rw [integral_add hiA hiB]; ring

/-- **Fisher-information inequality on `UnitAddTorus (Fin k) × AddCircle T` (normalized product
probability measure)**: for every `T > 0` and every strictly positive `g` with `C¹` lift,
`(volume.prod haarAddCircle).entropy g ≤ (max 10 (10 * T²) / 4) * ∫ (|∇_x g|² + |∂_θ g|²) / g`. -/
theorem entropy_unitAddTorus_prod_haarAddCircle_le_fisher
    {g : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 (fun p : (Fin k → ℝ) × ℝ ↦
      g (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AddCircle T))))
    (hg_pos : ∀ p, 0 < g p) :
    ((volume : Measure (UnitAddTorus (Fin k))).prod (AddCircle.haarAddCircle (T := T))).entropy g ≤
      (max 10 (10 * T ^ 2) / 4) * ∫ p : UnitAddTorus (Fin k) × AddCircle T,
        ((∑ i : Fin k, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p
        ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle) := by
  let u : UnitAddTorus (Fin k) × AddCircle T → ℝ := fun p ↦ Real.sqrt (g p)
  have hu : ContDiff ℝ 1 (fun p : (Fin k → ℝ) × ℝ ↦
      u (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AddCircle T))) :=
    hg.sqrt fun p ↦ (hg_pos _).ne'
  have hu2 : (fun p ↦ u p ^ 2) = g := funext fun p ↦ Real.sq_sqrt (hg_pos p).le
  have hpoint : ∀ p : UnitAddTorus (Fin k) × AddCircle T,
      (∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
        addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2 =
        (1 / 4 : ℝ) * (((∑ i : Fin k, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p) := fun p ↦ by
    obtain ⟨y, hy⟩ := surjective_coe p.1
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective p.2
    have hgx : ContDiff ℝ 1 (torusLift (fun x ↦ g (x, p.2))) := by
      rw [← hs, torusLift_def]
      exact hg.comp (contDiff_id.prodMk contDiff_const)
    have hgθ : ContDiff ℝ 1 (fun r : ℝ ↦ g (p.1, (r : AddCircle T))) := by
      rw [← hy]
      exact hg.comp (contDiff_const.prodMk contDiff_id)
    have htx : ∀ i : Fin k,
        torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2 =
          torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2 / (4 * g p) := fun i ↦ by
      have h0 : HasDerivAt (fun r : ℝ ↦ g (p.1 + Pi.single i (r : UnitAddCircle), p.2))
          (torusPartDeriv (fun x ↦ g (x, p.2)) i p.1) 0 := by
        simpa using hasDerivAt_torus_single hgx i p.1 0
      have hsq : torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 =
          torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 / (2 * Real.sqrt (g p)) := by
        have hd := (h0.sqrt (by simpa using (hg_pos p).ne')).deriv
        simpa [u, torusPartDeriv_apply] using hd
      rw [hsq, div_pow, mul_pow, Real.sq_sqrt (hg_pos p).le]
      ring
    have htθ : addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2 =
        addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2 / (4 * g p) := by
      rw [addCircleDeriv_sqrt hgθ (fun θ ↦ hg_pos (p.1, θ)) p.2, div_pow, mul_pow,
        Real.sq_sqrt (hg_pos p).le]
      ring
    simp_rw [htx, htθ, ← Finset.sum_div]
    ring
  calc ((volume : Measure (UnitAddTorus (Fin k))).prod (AddCircle.haarAddCircle (T := T))).entropy g
      = ((volume : Measure (UnitAddTorus (Fin k))).prod
          (AddCircle.haarAddCircle (T := T))).entropy (fun p ↦ u p ^ 2) := by rw [hu2]
    _ ≤ max 10 (10 * T ^ 2) * ∫ p,
          ((∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
            addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2)
          ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle) :=
        entropy_unitAddTorus_prod_haarAddCircle_sq_le hu
    _ = (max 10 (10 * T ^ 2) / 4) * ∫ p,
          (((∑ i : Fin k, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
            addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p)
          ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle) := by
        simp_rw [hpoint]; rw [integral_const_mul]; ring

private lemma volume_prod_addCircle_eq_smul :
    (volume : Measure (UnitAddTorus (Fin k) × AddCircle T)) =
      ENNReal.ofReal T •
        ((volume : Measure (UnitAddTorus (Fin k))).prod (AddCircle.haarAddCircle (T := T))) := by
  change (volume : Measure (UnitAddTorus (Fin k))).prod (volume : Measure (AddCircle T)) = _
  rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.prod_smul_right]

/-- **Mass-rescaled logarithmic Sobolev inequality on `UnitAddTorus (Fin k) × AddCircle T`
(Haar `volume`, all `T > 0`)**: for every `T > 0` and every `u` with `C¹` lift,
`volume.entropy (u²) + log T * ∫ u² ≤ max 10 (10 * T²) * ∫ (∑ i, (∂_i u)² + (∂_θ u)²)`. -/
theorem entropy_unitAddTorus_prod_addCircle_sq_add_log_mul_integral_le
    {u : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 (fun p : (Fin k → ℝ) × ℝ ↦
      u (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AddCircle T)))) :
    (volume : Measure (UnitAddTorus (Fin k) × AddCircle T)).entropy (fun p ↦ u p ^ 2) +
        Real.log T * ∫ p : UnitAddTorus (Fin k) × AddCircle T, u p ^ 2 ≤
      max 10 (10 * T ^ 2) * ∫ p : UnitAddTorus (Fin k) × AddCircle T,
        ((∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2) := by
  have hTpos : 0 < T := hT.out
  rw [volume_prod_addCircle_eq_smul, entropy_smul_ofReal hTpos, integral_smul_measure,
    ENNReal.toReal_ofReal hTpos.le, smul_eq_mul]
  calc T * ((volume : Measure (UnitAddTorus (Fin k))).prod
          (AddCircle.haarAddCircle (T := T))).entropy (fun p ↦ u p ^ 2)
      ≤ T * (max 10 (10 * T ^ 2) * ∫ p,
          ((∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
            addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2)
          ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle)) :=
        mul_le_mul_of_nonneg_left (entropy_unitAddTorus_prod_haarAddCircle_sq_le hu) hTpos.le
    _ = max 10 (10 * T ^ 2) * (T * ∫ p,
          ((∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
            addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2)
          ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle)) := by ring

/-- **Mass-rescaled Fisher-information inequality on `UnitAddTorus (Fin k) × AddCircle T`
(Haar `volume`, all `T > 0`)**: for every `T > 0` and every strictly positive `g` with `C¹` lift,
`volume.entropy g + log T * ∫ g ≤ (max 10 (10 * T²) / 4) * ∫ (∑ i, (∂_i g)² + (∂_θ g)²) / g`. -/
theorem entropy_unitAddTorus_prod_addCircle_add_log_mul_integral_le_fisher
    {g : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 (fun p : (Fin k → ℝ) × ℝ ↦
      g (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AddCircle T))))
    (hg_pos : ∀ p, 0 < g p) :
    (volume : Measure (UnitAddTorus (Fin k) × AddCircle T)).entropy g +
        Real.log T * ∫ p : UnitAddTorus (Fin k) × AddCircle T, g p ≤
      (max 10 (10 * T ^ 2) / 4) * ∫ p : UnitAddTorus (Fin k) × AddCircle T,
        ((∑ i : Fin k, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p := by
  have hTpos : 0 < T := hT.out
  rw [volume_prod_addCircle_eq_smul, entropy_smul_ofReal hTpos, integral_smul_measure,
    ENNReal.toReal_ofReal hTpos.le, smul_eq_mul]
  calc T * ((volume : Measure (UnitAddTorus (Fin k))).prod
          (AddCircle.haarAddCircle (T := T))).entropy g
      ≤ T * ((max 10 (10 * T ^ 2) / 4) * ∫ p,
          (((∑ i : Fin k, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
            addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p)
          ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle)) :=
        mul_le_mul_of_nonneg_left
          (entropy_unitAddTorus_prod_haarAddCircle_le_fisher hg hg_pos) hTpos.le
    _ = (max 10 (10 * T ^ 2) / 4) * (T * ∫ p,
          (((∑ i : Fin k, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
            addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p)
          ∂((volume : Measure (UnitAddTorus (Fin k))).prod AddCircle.haarAddCircle)) := by ring

/-- **Logarithmic Sobolev inequality on `UnitAddTorus (Fin k) × AddCircle T` (Haar `volume`,
`T ≥ 1`)**: when `1 ≤ T`, `volume.entropy (u²) ≤ max 10 (10 * T²) * ∫ (∑ i, (∂_i u)² + (∂_θ u)²)`
for every `u` with `C¹` lift on `(Fin k → ℝ) × ℝ`. -/
theorem entropy_unitAddTorus_prod_addCircle_sq_le (hT1 : 1 ≤ T)
    {u : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hu : ContDiff ℝ 1 (fun p : (Fin k → ℝ) × ℝ ↦
      u (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AddCircle T)))) :
    (volume : Measure (UnitAddTorus (Fin k) × AddCircle T)).entropy (fun p ↦ u p ^ 2) ≤
      max 10 (10 * T ^ 2) * ∫ p : UnitAddTorus (Fin k) × AddCircle T,
        ((∑ i : Fin k, torusPartDeriv (fun x ↦ u (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ u (p.1, θ)) p.2 ^ 2) := by
  have hshift := entropy_unitAddTorus_prod_addCircle_sq_add_log_mul_integral_le hu
  have hnn : 0 ≤ Real.log T * ∫ p : UnitAddTorus (Fin k) × AddCircle T, u p ^ 2 :=
    mul_nonneg (Real.log_nonneg hT1) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- **Fisher-information logarithmic Sobolev inequality on `UnitAddTorus (Fin k) × AddCircle T`
(Haar `volume`, `T ≥ 1`)**: when `1 ≤ T`,
`volume.entropy g ≤ (max 10 (10 * T²) / 4) * ∫ (∑ i, (∂_i g)² + (∂_θ g)²) / g` for every strictly
positive `g` with `C¹` lift. -/
theorem entropy_unitAddTorus_prod_addCircle_le_fisher (hT1 : 1 ≤ T)
    {g : UnitAddTorus (Fin k) × AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 (fun p : (Fin k → ℝ) × ℝ ↦
      g (fun i ↦ (p.1 i : UnitAddCircle), (p.2 : AddCircle T))))
    (hg_pos : ∀ p, 0 < g p) :
    (volume : Measure (UnitAddTorus (Fin k) × AddCircle T)).entropy g ≤
      (max 10 (10 * T ^ 2) / 4) * ∫ p : UnitAddTorus (Fin k) × AddCircle T,
        ((∑ i : Fin k, torusPartDeriv (fun x ↦ g (x, p.2)) i p.1 ^ 2) +
          addCircleDeriv (fun θ ↦ g (p.1, θ)) p.2 ^ 2) / g p := by
  have hshift := entropy_unitAddTorus_prod_addCircle_add_log_mul_integral_le_fisher hg hg_pos
  have hnn : 0 ≤ Real.log T * ∫ p : UnitAddTorus (Fin k) × AddCircle T, g p :=
    mul_nonneg (Real.log_nonneg hT1) (integral_nonneg fun p ↦ (hg_pos p).le)
  linarith

end ProductTorusCircleLSI

/-! ### Explicit positive-entropy densities on `UnitAddTorus (Fin 2) × AddCircle (2 * π)` -/

section TorusExamples

local instance instFactTwoPiPosLSI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma toCircle_coe_re_eq_cos (s : ℝ) :
    (AddCircle.toCircle (s : UnitAddCircle) : ℂ).re = Real.cos (2 * Real.pi * s) := by
  have h := AddCircle.fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := s)
  rw [AddCircle.fourier_one] at h
  rw [show (AddCircle.toCircle (s : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Smooth positive density `(x, θ) ↦ 2 + cos(2π x₀)` on
`UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)`. -/
def torusCircleCosineDensity (p : UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)) : ℝ :=
  circleCosineDensity (p.1 0)

/-- Function-level unfolding of `MeasureTheory.Measure.torusCircleCosineDensity`. -/
theorem torusCircleCosineDensity_def :
    torusCircleCosineDensity = fun p ↦ circleCosineDensity (p.1 0) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.Measure.torusCircleCosineDensity`. -/
@[simp, grind =]
theorem torusCircleCosineDensity_apply (p : UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)) :
    torusCircleCosineDensity p = circleCosineDensity (p.1 0) := by
  rfl

private lemma volume_restrict_Ioc_real_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2))).real (Icc (-r) r) = 2 * r := by
  rw [Measure.real_def, Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Ioc_iff (by linarith) |>.2 ⟨by linarith, by linarith⟩),
    ← Measure.real_def, Real.volume_real_Icc_of_le (by linarith)]
  ring

private lemma exists_unitAddCircle_peaked_entropy_gt_log_two_pi :
    ∃ f : UnitAddCircle → ℝ, (∀ t, 0 < f t) ∧
      (ContDiff ℝ 1 fun s : ℝ ↦ f (s : UnitAddCircle)) ∧
      Real.log (2 * Real.pi) * ∫ t : UnitAddCircle, f t <
        (volume : Measure UnitAddCircle).entropy f := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have h8pi_pos : 0 < 8 * Real.pi := by positivity
  have h16pi_pos : 0 < 16 * Real.pi := by positivity
  have hδ_pos : 0 < Real.cos (1 / 16 : ℝ) - Real.cos (1 / 8 : ℝ) :=
    sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num))
  set δ : ℝ := Real.cos (1 / 16 : ℝ) - Real.cos (1 / 8 : ℝ)
  set c₀ : ℝ := Real.cos (1 / 8 : ℝ)
  set α : ℝ := Real.log (2 * Real.pi) + Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα_pos : 0 < α := add_pos (Real.log_pos (by linarith)) hlog2_pos
  set K : ℝ := 16 * Real.pi * α / (δ * Real.log 2)
  have hK_pos : 0 < K := div_pos (by positivity) (mul_pos hδ_pos hlog2_pos)
  let f : UnitAddCircle → ℝ := fun t ↦ Real.exp (K * ((AddCircle.toCircle t : ℂ).re - c₀))
  have hf_pos : ∀ t, 0 < f t := fun _ ↦ Real.exp_pos _
  have hf_cd : ContDiff ℝ 1 fun s : ℝ ↦ f (s : UnitAddCircle) := by
    rw [show (fun s : ℝ ↦ f (s : UnitAddCircle)) =
        fun s : ℝ ↦ Real.exp (K * (Real.cos (2 * Real.pi * s) - c₀)) from
        funext fun s ↦ by simp [f, toCircle_coe_re_eq_cos]]
    exact Real.contDiff_exp.comp (contDiff_const.mul
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const))
  refine ⟨f, hf_pos, hf_cd, ?_⟩
  have hf_cont : Continuous f :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hf_cd.continuous
  have hf_int : Integrable f volume := integrable_of_continuous_compact hf_cont
  have hflog_int : Integrable (fun t ↦ f t * Real.log (f t)) volume :=
    integrable_of_continuous_compact (Real.continuous_mul_log.comp hf_cont)
  have hf0 : 0 ≤ᵐ[volume] f := Eventually.of_forall fun t ↦ (hf_pos t).le
  let a : ℝ := 1 / (16 * Real.pi)
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 1 / 4 := by
    dsimp only [a]; rw [div_lt_div_iff₀ h16pi_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  let S : Set UnitAddCircle := (↑) '' Icc (-a) a
  have hS_closed : IsClosed S := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  let v : UnitAddCircle → ℝ := S.indicator fun _ ↦ Real.log (8 * Real.pi)
  have hv_meas : Measurable v := measurable_const.indicator hS_closed.measurableSet
  have hlog8pi_pos : 0 < Real.log (8 * Real.pi) := Real.log_pos (by linarith)
  have hfv_int : Integrable (fun t ↦ f t * v t) volume :=
    (hf_int.const_mul (Real.log (8 * Real.pi))).mono'
      (hf_int.aestronglyMeasurable.mul hv_meas.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        by_cases htS : t ∈ S
        · simp only [v, htS, indicator_of_mem, Real.norm_eq_abs, abs_mul,
            abs_of_pos (hf_pos t), abs_of_pos hlog8pi_pos]
          exact (mul_comm _ _).le
        · simp only [v, htS, not_false_eq_true, indicator_of_notMem, mul_zero, norm_zero]
          exact mul_nonneg hlog8pi_pos.le (hf_pos t).le)
  have hvexp_int : Integrable (fun t ↦ Real.exp (v t)) volume :=
    (integrable_const (8 * Real.pi)).mono' hv_meas.exp.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        by_cases htS : t ∈ S
        · simp only [v, htS, indicator_of_mem, Real.exp_log h8pi_pos, Real.norm_eq_abs,
            abs_of_pos h8pi_pos, le_rfl]
        · simp only [v, htS, not_false_eq_true, indicator_of_notMem, Real.exp_zero,
            Real.norm_eq_abs, abs_one]; linarith)
  have hdv : ∫ t : UnitAddCircle, f t * v t ≤
      (volume : Measure UnitAddCircle).entropy f +
        (∫ t : UnitAddCircle, f t) * Real.log (∫ t : UnitAddCircle, Real.exp (v t)) := by
    have hvf_int : Integrable (fun t ↦ v t * f t) volume := by
      simpa only [mul_comm] using hfv_int
    simpa only [mul_comm (v _) (f _)] using
      integral_mul_le_entropy_add_mul_log_integral_exp (volume : Measure UnitAddCircle)
        hf0 hf_int hflog_int hvexp_int hvf_int
  have hmem_S_iff : ∀ s ∈ Ioc (-1 / 2 : ℝ) (1 / 2), (s : UnitAddCircle) ∈ S ↔ s ∈ Icc (-a) a := by
    intro s ⟨hs1, hs2⟩
    refine ⟨fun hsS ↦ ?_, fun hsI ↦ ⟨s, hsI, rfl⟩⟩
    rcases hsS with ⟨r, ⟨hr1, hr2⟩, hrs⟩
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (sub_eq_zero.mpr hrs)
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk0 : k = 0 := Int.le_antisymm
      (Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < 1)))
      (Int.add_one_le_iff.mp (by exact_mod_cast (by linarith : (-1 : ℝ) < k)))
    subst hk0; simp only [Int.cast_zero] at hk; exact ⟨by linarith, by linarith⟩
  have hexp_v_lt2 : ∫ t : UnitAddCircle, Real.exp (v t) < 2 := by
    rw [← UnitAddCircle.intervalIntegral_preimage (-1 / 2 : ℝ),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, intervalIntegral.integral_of_le (by norm_num)]
    have hcongr : ∀ s ∈ Ioc (-1 / 2 : ℝ) (1 / 2), Real.exp (v (s : UnitAddCircle)) =
        (Icc (-a) a).indicator (fun _ ↦ 8 * Real.pi - 1) s + 1 := fun s hs ↦ by
      by_cases hmem : s ∈ Icc (-a) a
      · simp [v, (hmem_S_iff s hs).2 hmem, hmem, Real.exp_log h8pi_pos]
      · have hsS : (s : UnitAddCircle) ∉ S := fun h ↦ hmem ((hmem_S_iff s hs).1 h)
        simp [v, hsS, hmem]
    have hc1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (-1 / 2) (1 / 2)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_lt_top.ne)
    have hind_int : IntegrableOn
        (fun s : ℝ ↦ (Icc (-a) a).indicator (fun _ ↦ 8 * Real.pi - 1) s) (Ioc (-1 / 2) (1 / 2)) :=
      (integrableOn_const (C := 8 * Real.pi - 1)
        (hs := measure_Ioc_lt_top.ne) (hC := eNorm_lt_top.ne)).indicator measurableSet_Icc
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_add hind_int hc1,
      integral_indicator measurableSet_Icc, setIntegral_const, setIntegral_const,
      volume_restrict_Ioc_real_Icc ha_pos.le (by linarith),
      Real.volume_real_Ioc_of_le (by norm_num)]
    simp only [smul_eq_mul]
    have hmul : 2 * a * (8 * Real.pi - 1) = 1 - 1 / (8 * Real.pi) := by
      dsimp only [a]; field_simp; ring
    linarith [div_pos zero_lt_one h8pi_pos]
  have hlog_exp_lt : Real.log (∫ t : UnitAddCircle, Real.exp (v t)) < Real.log 2 :=
    Real.log_lt_log (integral_exp_pos hvexp_int) hexp_v_lt2
  have hint_f_pos : 0 < ∫ t : UnitAddCircle, f t := by
    rw [← UnitAddCircle.intervalIntegral_preimage (-1 / 2 : ℝ),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    exact intervalIntegral.integral_pos (by norm_num)
      hf_cd.continuous.continuousOn (fun _ _ ↦ (hf_pos _).le) ⟨0, by norm_num, hf_pos _⟩
  have hdiff_lb : 0 < ∫ t : UnitAddCircle, f t * (v t - α) := by
    rw [← UnitAddCircle.intervalIntegral_preimage (-1 / 2 : ℝ),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, intervalIntegral.integral_of_le (by norm_num)]
    let b : ℝ := 1 / (32 * Real.pi)
    have hb_pos : 0 < b := by positivity
    have hba : b < a := div_lt_div_of_pos_left zero_lt_one h16pi_pos (by linarith)
    have hlog8_sub : Real.log (8 * Real.pi) - α = Real.log 2 := by
      dsimp only [α]
      rw [show (8 * Real.pi : ℝ) = (2 * Real.pi) * (2 * 2) by ring,
        Real.log_mul h2pi_pos.ne' (by norm_num), Real.log_mul two_ne_zero two_ne_zero]; ring
    let lowerFun : ℝ → ℝ :=
      fun s ↦ (Icc (-b) b).indicator (fun _ ↦ Real.log 2 * (1 + K * δ) + α) s - α
    have hpt : ∀ s ∈ Ioc (-1 / 2 : ℝ) (1 / 2),
        lowerFun s ≤ f (s : UnitAddCircle) * (v (s : UnitAddCircle) - α) := fun s hs ↦ by
      by_cases hsb : s ∈ Icc (-b) b
      · have hsa : s ∈ Icc (-a) a := ⟨(neg_lt_neg hba).le.trans hsb.1, hsb.2.trans hba.le⟩
        have hsS : (s : UnitAddCircle) ∈ S := (hmem_S_iff s hs).2 hsa
        have h2pis : |2 * Real.pi * s| ≤ 1 / 16 := by
          rw [abs_mul, abs_of_pos h2pi_pos]
          calc 2 * Real.pi * |s| ≤ 2 * Real.pi * b :=
                mul_le_mul_of_nonneg_left (abs_le.2 hsb) h2pi_pos.le
            _ = 1 / 16 := by dsimp only [b]; field_simp; ring
        have hcos_ge : c₀ + δ ≤ Real.cos (2 * Real.pi * s) := by
          have : Real.cos (1 / 16 : ℝ) ≤ Real.cos (2 * Real.pi * s) := by
            rw [← Real.cos_abs (2 * Real.pi * s)]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h2pis
          dsimp only [c₀, δ]; linarith
        have hf_ge : 1 + K * δ ≤ f (s : UnitAddCircle) := by
          have hexp_ge : Real.exp (K * δ) ≤ f (s : UnitAddCircle) := by
            dsimp only [f]; rw [toCircle_coe_re_eq_cos]
            exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hK_pos.le)
          linarith [Real.add_one_le_exp (K * δ)]
        simp only [lowerFun, hsb, indicator_of_mem, v, hsS, hlog8_sub]; nlinarith
      · simp only [lowerFun, hsb, not_false_eq_true, indicator_of_notMem, zero_sub]
        by_cases hsa : s ∈ Icc (-a) a
        · simp only [v, (hmem_S_iff s hs).2 hsa, indicator_of_mem, hlog8_sub]
          linarith [mul_nonneg (hf_pos (s : UnitAddCircle)).le hlog2_pos.le]
        · have hsS : (s : UnitAddCircle) ∉ S := fun h ↦ hsa ((hmem_S_iff s hs).1 h)
          simp only [v, hsS, not_false_eq_true, indicator_of_notMem, zero_sub, mul_neg,
            neg_le_neg_iff]
          have habs_gt : a < |s| := by by_contra hle; push Not at hle; exact hsa (abs_le.mp hle)
          have h2pis_lo : 1 / 8 ≤ |2 * Real.pi * s| := by
            rw [abs_mul, abs_of_pos h2pi_pos]
            calc (1 / 8 : ℝ) = 2 * Real.pi * a := by dsimp only [a]; field_simp; ring
              _ ≤ 2 * Real.pi * |s| := mul_le_mul_of_nonneg_left habs_gt.le h2pi_pos.le
          have h2pis_hi : |2 * Real.pi * s| ≤ Real.pi := by
            rw [abs_mul, abs_of_pos h2pi_pos]; nlinarith [abs_le.2 ⟨by linarith [hs.1], hs.2⟩]
          have hcos_le : Real.cos (2 * Real.pi * s) ≤ c₀ := by
            rw [← Real.cos_abs (2 * Real.pi * s)]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) h2pis_hi h2pis_lo
          have hf_le1 : f (s : UnitAddCircle) ≤ 1 := by
            dsimp only [f]; rw [toCircle_coe_re_eq_cos]
            exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hK_pos.le (by linarith))
          nlinarith
    have hcα : IntegrableOn (fun _ : ℝ ↦ α) (Ioc (-1 / 2) (1 / 2)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_lt_top.ne)
    have hind_b : IntegrableOn
        (fun s : ℝ ↦ (Icc (-b) b).indicator (fun _ ↦ Real.log 2 * (1 + K * δ) + α) s)
        (Ioc (-1 / 2) (1 / 2)) :=
      (integrableOn_const (C := Real.log 2 * (1 + K * δ) + α)
        (hs := measure_Ioc_lt_top.ne) (hC := eNorm_lt_top.ne)).indicator measurableSet_Icc
    have hlow_int : IntegrableOn lowerFun (Ioc (-1 / 2) (1 / 2)) := hind_b.sub hcα
    have hhigh_int : IntegrableOn
        (fun s : ℝ ↦ f (s : UnitAddCircle) * (v (s : UnitAddCircle) - α))
        (Ioc (-1 / 2) (1 / 2)) := by
      have htot : Integrable (fun t : UnitAddCircle ↦ f t * (v t - α)) volume := by
        rw [show (fun t : UnitAddCircle ↦ f t * (v t - α)) =
            fun t ↦ f t * v t - f t * α from funext fun _ ↦ mul_sub _ _ _]
        exact hfv_int.sub (hf_int.mul_const α)
      have hm := (UnitAddCircle.measurePreserving_mk (-1 / 2)).integrable_comp_of_integrable htot
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hm
      exact hm
    have hmono := setIntegral_mono_on hlow_int hhigh_int measurableSet_Ioc hpt
    have hlow_val : ∫ s in Ioc (-1 / 2 : ℝ) (1 / 2), lowerFun s > 0 := by
      dsimp only [lowerFun]
      rw [integral_sub hind_b hcα, integral_indicator measurableSet_Icc, setIntegral_const,
        setIntegral_const, volume_restrict_Ioc_real_Icc hb_pos.le (by linarith [ha_lt, hba]),
        Real.volume_real_Ioc_of_le (by norm_num)]
      simp only [smul_eq_mul]
      have hKδ : K * δ * Real.log 2 = 16 * Real.pi * α := by dsimp only [K]; field_simp
      have hexpand : 2 * b * (Real.log 2 * (1 + K * δ) + α) - (1 / 2 - (-1 / 2)) * α =
          (Real.log 2 + α) / (16 * Real.pi) := by
        dsimp only [b]; have h16ne : (16 * Real.pi : ℝ) ≠ 0 := h16pi_pos.ne'
        field_simp; nlinarith [hKδ]
      rw [hexpand]; positivity
    linarith
  have hsplit : ∫ t : UnitAddCircle, f t * (v t - α) =
      (∫ t : UnitAddCircle, f t * v t) - (∫ t : UnitAddCircle, f t) * α := by
    rw [show (fun t : UnitAddCircle ↦ f t * (v t - α)) =
        fun t ↦ f t * v t - f t * α from funext fun _ ↦ mul_sub _ _ _,
      integral_sub hfv_int (hf_int.mul_const α), integral_mul_const]
  have hstrict : (∫ t : UnitAddCircle, f t) * Real.log (2 * Real.pi) +
      (∫ t : UnitAddCircle, f t) * Real.log (∫ t : UnitAddCircle, Real.exp (v t)) <
      (∫ t : UnitAddCircle, f t) * α := by
    dsimp only [α]; rw [mul_add]; linarith [mul_lt_mul_of_pos_left hlog_exp_lt hint_f_pos]
  linarith

/-- Explicit entropy examples on `UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)`:
1. `torusCircleCosineDensity` (`2 + cos(2π x₀)`) has strictly positive normalized product-Haar
   entropy while the constant density `1` has zero normalized product-Haar entropy;
2. there exists a smooth strictly positive density `gPos` on
   `UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)` with strictly positive unnormalized `volume`
   entropy (`0 < volume.entropy gPos`) satisfying `entropy_unitAddTorus_prod_addCircle_le_fisher`.
-/
theorem exists_unitAddTorus_prod_addCircle_fisher_pos :
    Nontrivial (UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)) ∧
      (0 < ((volume : Measure (UnitAddTorus (Fin 2))).prod
          (AddCircle.haarAddCircle (T := 2 * Real.pi))).entropy torusCircleCosineDensity ∧
        ((volume : Measure (UnitAddTorus (Fin 2))).prod
          (AddCircle.haarAddCircle (T := 2 * Real.pi))).entropy (fun _ ↦ (1 : ℝ)) = 0) ∧
      ∃ gPos : UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi) → ℝ,
        (∀ p, 0 < gPos p) ∧
        (ContDiff ℝ 1 fun q : (Fin 2 → ℝ) × ℝ ↦
          gPos (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AddCircle (2 * Real.pi)))) ∧
        0 < (volume : Measure (UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi))).entropy gPos ∧
        (volume : Measure (UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi))).entropy gPos ≤
          (max 10 (10 * (2 * Real.pi) ^ 2) / 4) *
            ∫ p : UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi),
              ((∑ i : Fin 2, torusPartDeriv (fun x ↦ gPos (x, p.2)) i p.1 ^ 2) +
                addCircleDeriv (fun θ ↦ gPos (p.1, θ)) p.2 ^ 2) / gPos p := by
  let P : Measure (UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi)) :=
    (volume : Measure (UnitAddTorus (Fin 2))).prod (AddCircle.haarAddCircle (T := 2 * Real.pi))
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) := by
    rw [volume_pi]; infer_instance
  have : IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 2))) := by
    rw [volume_pi]; infer_instance
  have hp0 : ((fun _ : Fin 2 ↦ ((0 : ℝ) : UnitAddCircle)), (0 : AddCircle (2 * Real.pi))) ≠
      ((fun _ : Fin 2 ↦ ((1 / 2 : ℝ) : UnitAddCircle)), (0 : AddCircle (2 * Real.pi))) := fun h ↦ by
    have hval := congrArg torusCircleCosineDensity h
    simp only [torusCircleCosineDensity_apply] at hval
    linarith [circleCosineDensity_zero, circleCosineDensity_one_half]
  have hcos_cd : ContDiff ℝ 1 (fun q : (Fin 2 → ℝ) × ℝ ↦
      torusCircleCosineDensity
        (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AddCircle (2 * Real.pi)))) :=
    contDiff_circleCosineDensity_coe.comp ((contDiff_apply ℝ _ (0 : Fin 2)).comp contDiff_fst)
  have hcos_cont : Continuous torusCircleCosineDensity := continuous_prod_of_lift hcos_cd.continuous
  have hcos_int : Integrable torusCircleCosineDensity P :=
    integrable_of_continuous_compact hcos_cont
  have hcos_log_int : Integrable
      (fun p ↦ torusCircleCosineDensity p * Real.log (torusCircleCosineDensity p)) P :=
    integrable_of_continuous_compact (Real.continuous_mul_log.comp hcos_cont)
  have hcos0 : 0 ≤ᵐ[P] torusCircleCosineDensity :=
    Eventually.of_forall fun p ↦ (circleCosineDensity_pos (p.1 0)).le
  have hcos_ent_pos : 0 < P.entropy torusCircleCosineDensity := by
    refine lt_of_le_of_ne (entropy_nonneg P hcos0 hcos_int hcos_log_int) fun hz ↦ ?_
    have hae := (entropy_eq_zero_iff P hcos0 hcos_int hcos_log_int).mp hz.symm
    have heq := hcos_cont.ae_eq_iff_eq P continuous_const |>.mp hae
    have hsame : torusCircleCosineDensity
        ((fun _ ↦ ((0 : ℝ) : UnitAddCircle)), (0 : AddCircle (2 * Real.pi))) =
        torusCircleCosineDensity
        ((fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)), (0 : AddCircle (2 * Real.pi))) := by
      rw [congrFun heq, congrFun heq]
    simp only [torusCircleCosineDensity_apply] at hsame
    linarith [circleCosineDensity_zero, circleCosineDensity_one_half]
  obtain ⟨f1, hf1_pos, hf1_cd, hf1_gt⟩ := exists_unitAddCircle_peaked_entropy_gt_log_two_pi
  let gPos : UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi) → ℝ := fun p ↦ f1 (p.1 0)
  have hgPos_pos : ∀ p, 0 < gPos p := fun p ↦ hf1_pos (p.1 0)
  have hgPos_cd : ContDiff ℝ 1 (fun q : (Fin 2 → ℝ) × ℝ ↦
      gPos (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AddCircle (2 * Real.pi)))) :=
    hf1_cd.comp ((contDiff_apply ℝ _ (0 : Fin 2)).comp contDiff_fst)
  have hT1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hf1_cont : Continuous f1 :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hf1_cd.continuous
  have hmp0 : MeasurePreserving (fun p : UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi) ↦ p.1 0)
      P (volume : Measure UnitAddCircle) := by
    have heval : MeasurePreserving (Function.eval (0 : Fin 2))
        (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure UnitAddCircle) := by
      rw [volume_pi]; exact measurePreserving_eval (fun _ : Fin 2 ↦ volume) 0
    exact heval.comp measurePreserving_fst
  have hentP_eq : P.entropy gPos = (volume : Measure UnitAddCircle).entropy f1 :=
    hmp0.entropy_comp hf1_cont.aemeasurable
  have hintP_eq : ∫ p, gPos p ∂P = ∫ t : UnitAddCircle, f1 t := by
    rw [← hmp0.map_eq, integral_map hmp0.measurable.aemeasurable hf1_cont.aestronglyMeasurable]
  have hgPos_vol_pos :
      0 < (volume : Measure (UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi))).entropy gPos := by
    have hid := entropy_smul_ofReal Real.two_pi_pos gPos (μ := P)
    rw [← volume_prod_addCircle_eq_smul (k := 2) (T := 2 * Real.pi)] at hid
    have hvol_int : ∫ p : UnitAddTorus (Fin 2) × AddCircle (2 * Real.pi), gPos p =
        (2 * Real.pi) * ∫ t : UnitAddCircle, f1 t := by
      rw [volume_prod_addCircle_eq_smul, integral_smul_measure,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, hintP_eq]
    rw [hentP_eq, hvol_int] at hid
    nlinarith [Real.two_pi_pos, hf1_gt]
  exact ⟨⟨_, _, hp0⟩, ⟨hcos_ent_pos, entropy_const_of_isProbabilityMeasure P 1⟩, gPos, hgPos_pos,
    hgPos_cd, hgPos_vol_pos,
    entropy_unitAddTorus_prod_addCircle_le_fisher hT1 hgPos_cd hgPos_pos⟩

end TorusExamples

end MeasureTheory.Measure
