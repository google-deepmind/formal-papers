module

public import PaperLib.Probability.MarkovProcess.PathStopping
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Topology.CompactOpen

import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Probability.Process.HittingTime

/-!
# Feller Continuous-Path Families, First Hitting Times, and Strong Markov Coupling

This module develops continuous-path restriction and translation operators, Feller continuous-path
law families (`IsFellerPathLawFamily`) and their product closure, parameter-dependent weak
convergence of integrals (Billingsley's mapping lemma for jointly continuous bounded functionals),
compact-open closedness, measurability, and stopped-path invariance of `Function.hittingAfter` on
`C(ℝ≥0, S)`, the strong Markov theorem for Feller path-law families at first hitting times via
dyadic right-approximation, and the diagonal path-switching coupling.

## Main declarations

* `ProbabilityTheory.pathRestrict`, `ProbabilityTheory.pathAddConst`, and their continuity,
  measurability, and algebraic API.
* `ProbabilityTheory.IsFellerPathLawFamily`, `ProbabilityTheory.isFellerPathLawFamily_iff`,
  `ProbabilityTheory.prodPathLaw`, and `ProbabilityTheory.IsFellerPathLawFamily.prod`.
* `ProbabilityTheory.tendsto_integral_of_tendsto_probMeasure_of_continuous`.
* `ProbabilityTheory.isClosed_hittingAfter_le`,
  `ProbabilityTheory.measurable_hittingAfter_continuousMap`, and
  `ProbabilityTheory.hittingAfter_le_iff_pathStop`.
* `ProbabilityTheory.IsFellerPathLawFamily.strongMarkov_hittingAfter_integral_continuous` and
  `ProbabilityTheory.IsFellerPathLawFamily.hasStrongMarkovAt_clamped_hittingAfter_continuous`.
* `ProbabilityTheory.meetingTime`, `ProbabilityTheory.switchedPath`,
  `ProbabilityTheory.measurable_uncurry_switchedPath`,
  `ProbabilityTheory.IsFellerPathLawFamily.map_switchedPath_eq`, and
  `ProbabilityTheory.le_switchedPath_of_lt`.
* `ProbabilityTheory.isFellerPathLawFamily_wienerPathLaw`,
  `ProbabilityTheory.isFellerPathLawFamily_constPathLaw`, and
  `ProbabilityTheory.exists_not_isFellerPathLawFamily_real`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ a, |f a| ≤ M) :
    Integrable f μ :=
  Integrable.mono' (integrable_const M) hf.aestronglyMeasurable
    (.of_forall fun a ↦ (Real.norm_eq_abs _).trans_le (hb a))

private lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hb : ∀ a, |f a| ≤ M) :
    |∫ a, f a ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := M)
    (.of_forall fun a ↦ (Real.norm_eq_abs _).trans_le (hb a))).trans_eq (by simp)

private lemma abs_mul_le_mul {a b M₁ M₂ : ℝ} (ha : |a| ≤ M₁) (hb : |b| ≤ M₂) :
    |a * b| ≤ M₁ * M₂ := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-! ### Finite-horizon path restriction and translation -/

section PathRestrictAndTranslate

variable {S : Type*} [TopologicalSpace S]

/-- Restrict a continuous path `ω : C(ℝ≥0, S)` to `Set.Icc (0 : ℝ) T` via `t ↦ ω t.1.toNNReal`. -/
def pathRestrict (T : ℝ) (ω : C(ℝ≥0, S)) : C(Set.Icc (0 : ℝ) T, S) :=
  ⟨fun t ↦ ω t.val.toNNReal, by fun_prop⟩

/-- Definitional equality for `ProbabilityTheory.pathRestrict`. -/
theorem pathRestrict_def (T : ℝ) (ω : C(ℝ≥0, S)) :
    pathRestrict T ω = ⟨fun t ↦ ω t.val.toNNReal, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathRestrict`. -/
@[simp, grind =]
theorem pathRestrict_apply (T : ℝ) (ω : C(ℝ≥0, S)) (t : Set.Icc (0 : ℝ) T) :
    pathRestrict T ω t = ω t.val.toNNReal := rfl

/-- Restricting continuous paths to `Set.Icc (0 : ℝ) T` is continuous in the compact-open
topology. -/
theorem continuous_pathRestrict (T : ℝ) : Continuous (pathRestrict (S := S) T) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval.comp (by fun_prop : Continuous
      fun q : C(ℝ≥0, S) × Set.Icc (0 : ℝ) T ↦ (q.1, q.2.val.toNNReal)))

/-- Restricting continuous paths to `Set.Icc (0 : ℝ) T` is Borel measurable. -/
theorem measurable_pathRestrict (T : ℝ) : Measurable (pathRestrict (S := S) T) :=
  (continuous_pathRestrict T).measurable

/-- Translate a real-valued continuous path `ω : C(ℝ≥0, ℝ)` vertically by a constant `c : ℝ`. -/
def pathAddConst (c : ℝ) (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ ω t + c, by fun_prop⟩

/-- Definitional equality for `ProbabilityTheory.pathAddConst`. -/
theorem pathAddConst_def (c : ℝ) (ω : C(ℝ≥0, ℝ)) :
    pathAddConst c ω = ⟨fun t ↦ ω t + c, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pathAddConst`. -/
@[simp, grind =]
theorem pathAddConst_apply (c : ℝ) (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    pathAddConst c ω t = ω t + c := rfl

/-- Translating a continuous path by `0` leaves it unchanged. -/
@[simp, grind =]
theorem pathAddConst_zero (ω : C(ℝ≥0, ℝ)) : pathAddConst 0 ω = ω := by ext t; simp

/-- Composing two vertical path translations adds their shifts. -/
theorem pathAddConst_add (c₁ c₂ : ℝ) (ω : C(ℝ≥0, ℝ)) :
    pathAddConst c₁ (pathAddConst c₂ ω) = pathAddConst (c₁ + c₂) ω := by
  ext t; simp [add_assoc, add_comm]

/-- For every `c : ℝ`, `pathAddConst c` is continuous on `C(ℝ≥0, ℝ)`. -/
theorem continuous_pathAddConst (c : ℝ) : Continuous (pathAddConst c) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.add continuous_const)

/-- For every `c : ℝ`, `pathAddConst c` is Borel measurable on `C(ℝ≥0, ℝ)`. -/
theorem measurable_pathAddConst (c : ℝ) : Measurable (pathAddConst c) :=
  (continuous_pathAddConst c).measurable

end PathRestrictAndTranslate

/-! ### Jointly continuous weak-convergence mapping -/

section JointlyContinuousWeakMapping

/-- **Parameter-dependent weak-convergence mapping (Billingsley's mapping lemma)**: if `tSeq → t₀`
in a second-countable pseudometrizable Borel space `T`, `μSeq → μ₀` weakly in
`ProbabilityMeasure X` on a second-countable pseudometrizable Borel space `X`, and
`Θ : T × X → ℝ` is jointly continuous and uniformly bounded, then
`∫ x, Θ (tSeq k, x) ∂μSeq k → ∫ x, Θ (t₀, x) ∂μ₀`. -/
theorem tendsto_integral_of_tendsto_probMeasure_of_continuous
    {ι T X : Type*} [TopologicalSpace T] [SecondCountableTopology T] [PseudoMetrizableSpace T]
    [MeasurableSpace T] [BorelSpace T]
    [TopologicalSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {L : Filter ι} {tSeq : ι → T} {t₀ : T} {μSeq : ι → ProbabilityMeasure X}
    {μ₀ : ProbabilityMeasure X} {Θ : T × X → ℝ} {M : ℝ}
    (ht : Tendsto tSeq L (𝓝 t₀)) (hμ : Tendsto μSeq L (𝓝 μ₀))
    (hΘ_cont : Continuous Θ) (hΘ_bdd : ∀ p, |Θ p| ≤ M) :
    Tendsto (fun k ↦ ∫ x, Θ (tSeq k, x) ∂(μSeq k : Measure X)) L
      (𝓝 (∫ x, Θ (t₀, x) ∂(μ₀ : Measure X))) := by
  let f : (T × X) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup Θ hΘ_cont M
    fun p ↦ (Real.norm_eq_abs _).trans_le (hΘ_bdd p)
  have hprod : Tendsto (fun k ↦ (diracProba (tSeq k)).prod (μSeq k)) L
      (𝓝 ((diracProba t₀).prod μ₀)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto t₀).comp ht).prodMk_nhds hμ)
  have hint := ((ProbabilityMeasure.continuous_integral f).tendsto
    ((diracProba t₀).prod μ₀)).comp hprod
  have heval (t : T) (ν : ProbabilityMeasure X) :
      ∫ p, f p ∂(((diracProba t).prod ν : ProbabilityMeasure (T × X)) :
        Measure (T × X)) = ∫ x, Θ (t, x) ∂(ν : Measure X) := by
    have hdir : (((diracProba t).prod ν : ProbabilityMeasure (T × X)) : Measure (T × X)) =
        (ν : Measure X).map (Prod.mk t) := Measure.dirac_prod t (ν := (ν : Measure X))
    rw [hdir, integral_map measurable_prodMk_left.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    rfl
  simpa only [Function.comp_def, heval] using hint

end JointlyContinuousWeakMapping

/-! ### Feller continuous-path law families and product closure -/

section FellerPathLawFamilies

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- On a topological space `S` equipped with a measurable structure, a family
`P : S → Measure C(ℝ≥0, S)` is a Feller path law family if it is a Markov path law family and
`x ↦ ∫ ω, f ω ∂P x` is continuous on `S` for every bounded continuous functional
`f : C(ℝ≥0, S) →ᵇ ℝ`. -/
def IsFellerPathLawFamily (P : S → Measure C(ℝ≥0, S)) : Prop :=
  IsMarkovPathLawFamily P ∧
    ∀ f : BoundedContinuousFunction C(ℝ≥0, S) ℝ, Continuous (fun x ↦ ∫ ω, f ω ∂P x)

/-- Unfolding equivalence for `ProbabilityTheory.IsFellerPathLawFamily`. -/
@[simp, grind =]
theorem isFellerPathLawFamily_iff (P : S → Measure C(ℝ≥0, S)) :
    IsFellerPathLawFamily P ↔
      IsMarkovPathLawFamily P ∧
        ∀ f : BoundedContinuousFunction C(ℝ≥0, S) ℝ, Continuous (fun x ↦ ∫ ω, f ω ∂P x) :=
  Iff.rfl

/-- Every Feller path law family is a Markov path law family. -/
theorem IsFellerPathLawFamily.isMarkovPathLawFamily {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) : IsMarkovPathLawFamily P := hP.1

/-- Every member `P x` of a Feller path law family is a probability measure. -/
theorem IsFellerPathLawFamily.isProbabilityMeasure {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) (x : S) : IsProbabilityMeasure (P x) :=
  hP.1.isProbabilityMeasure x

/-- Under `P x` for a Feller path law family `P`, sample paths start at `x` almost surely. -/
theorem IsFellerPathLawFamily.ae_eval_zero_eq {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) (x : S) : ∀ᵐ ω ∂P x, ω 0 = x :=
  hP.1.ae_eval_zero_eq x

/-- For a Feller path law family `P`, the map `x ↦ P x` is measurable. -/
theorem IsFellerPathLawFamily.measurable {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) : Measurable P := hP.1.measurable

/-- Deterministic-time Markov integral factorization for a Feller path law family. -/
theorem IsFellerPathLawFamily.markov_integral {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) (s : ℝ≥0) (x : S) {G H : C(ℝ≥0, S) → ℝ} {M₁ M₂ : ℝ}
    (hG : Measurable G) (hH : Measurable H)
    (hG_bdd : ∀ ω, |G ω| ≤ M₁) (hH_bdd : ∀ ω, |H ω| ≤ M₂) :
    ∫ ω, G (pathStop s ω) * H (pathShift s ω) ∂P x =
      ∫ ω, G (pathStop s ω) * (∫ ω', H ω' ∂P (ω s)) ∂P x :=
  hP.1.markov_integral s x hG hH hG_bdd hH_bdd

/-- For a Feller path law family `P` and any bounded continuous path functional `f : C(ℝ≥0, S) → ℝ`,
the expectation `x ↦ ∫ ω, f ω ∂P x` is continuous on `S`. -/
theorem IsFellerPathLawFamily.continuous_integral {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) {f : C(ℝ≥0, S) → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∀ ω, |f ω| ≤ M) :
    Continuous (fun x ↦ ∫ ω, f ω ∂P x) :=
  hP.2 (BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont M
    fun ω ↦ (Real.norm_eq_abs _).trans_le (hf_bdd ω))

/-- A Feller path law family defines a weakly continuous map `S → ProbabilityMeasure C(ℝ≥0, S)`. -/
theorem IsFellerPathLawFamily.continuous_toProbabilityMeasure {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) :
    Continuous (fun x ↦ @Measure.toProbabilityMeasure _ _ (P x) (hP.isProbabilityMeasure x)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  exact fun f ↦ hP.2 f

/-- For a Feller path law family `P` and any horizon `T : ℝ`, the restricted-path law map
`x ↦ (P x).map (pathRestrict T)` is weakly continuous into
`ProbabilityMeasure C(Set.Icc (0 : ℝ) T, S)`. -/
theorem IsFellerPathLawFamily.continuous_map_pathRestrict {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) (T : ℝ) :
    Continuous (fun x ↦ (@Measure.toProbabilityMeasure _ _ (P x)
      (hP.isProbabilityMeasure x)).map (pathRestrict T)) :=
  (ProbabilityMeasure.continuous_map (continuous_pathRestrict T)).comp
    hP.continuous_toProbabilityMeasure

/-- Independent product path law family on `S₁ × S₂`, assigning to `(x₁, x₂)` the pushforward of
`(P x₁).prod (Q x₂)` under `(ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm`. -/
noncomputable def prodPathLaw {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (P : S₁ → Measure C(ℝ≥0, S₁)) (Q : S₂ → Measure C(ℝ≥0, S₂)) (p : S₁ × S₂) :
    Measure C(ℝ≥0, S₁ × S₂) :=
  ((P p.1).prod (Q p.2)).map (ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm

/-- Definitional equality for `ProbabilityTheory.prodPathLaw`. -/
theorem prodPathLaw_def {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (P : S₁ → Measure C(ℝ≥0, S₁)) (Q : S₂ → Measure C(ℝ≥0, S₂)) (p : S₁ × S₂) :
    prodPathLaw P Q p =
      ((P p.1).prod (Q p.2)).map (ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm := rfl

private lemma pathStop_prodHomeomorph_symm {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] (s : ℝ≥0) (p : C(ℝ≥0, S₁) × C(ℝ≥0, S₂)) :
    pathStop s ((ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm p) =
      (ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm (pathStop s p.1, pathStop s p.2) := by
  ext t <;> rfl

private lemma pathShift_prodHomeomorph_symm {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] (s : ℝ≥0) (p : C(ℝ≥0, S₁) × C(ℝ≥0, S₂)) :
    pathShift s ((ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm p) =
      (ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm (pathShift s p.1, pathShift s p.2) := by
  ext t <;> rfl

private lemma measurable_prodPathLaw {S₁ S₂ : Type*}
    [TopologicalSpace S₁] [MeasurableSpace S₁]
    [TopologicalSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂]
    {P : S₁ → Measure C(ℝ≥0, S₁)} {Q : S₂ → Measure C(ℝ≥0, S₂)}
    (hP : IsMarkovPathLawFamily P) (hQ : IsMarkovPathLawFamily Q) :
    Measurable (prodPathLaw P Q) := by
  let e := (ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm
  have hpm : Measurable e := e.continuous.measurable
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun p : S₁ × S₂ ↦ prodPathLaw P Q p A) =
      fun p ↦ ((P p.1).prod (Q p.2)) (e ⁻¹' A) := by
    ext p; rw [prodPathLaw_def, Measure.map_apply hpm hA]
  rw [heq]
  have : ∀ p : S₁ × S₂, IsProbabilityMeasure ((P p.1).prod (Q p.2)) := fun p ↦ by
    have := hP.isProbabilityMeasure p.1; have := hQ.isProbabilityMeasure p.2; infer_instance
  have hmp : Measurable (fun p : S₁ × S₂ ↦ (P p.1).prod (Q p.2)) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (μ := fun p : S₁ × S₂ ↦ (P p.1).prod (Q p.2)) generateFrom_prod.symm isPiSystem_prod ?_
    rintro - ⟨s, hs, t, ht, rfl⟩
    have hpr : (fun p : S₁ × S₂ ↦ ((P p.1).prod (Q p.2)) (s ×ˢ t)) =
        fun p ↦ P p.1 s * Q p.2 t := by
      ext p; have := hP.isProbabilityMeasure p.1; have := hQ.isProbabilityMeasure p.2
      exact Measure.prod_prod s t
    rw [hpr]
    exact ((Measure.measurable_coe hs).comp (hP.measurable.comp measurable_fst)).mul
      ((Measure.measurable_coe ht).comp (hQ.measurable.comp measurable_snd))
  exact (Measure.measurable_coe (hpm hA)).comp hmp

private lemma prodPathLaw_markov_integral {S₁ S₂ : Type*}
    [TopologicalSpace S₁] [SecondCountableTopology S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [TopologicalSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    {P : S₁ → Measure C(ℝ≥0, S₁)} {Q : S₂ → Measure C(ℝ≥0, S₂)}
    (hP : IsMarkovPathLawFamily P) (hQ : IsMarkovPathLawFamily Q)
    (s : ℝ≥0) (p : S₁ × S₂) {G H : C(ℝ≥0, S₁ × S₂) → ℝ} {M₁ M₂ : ℝ}
    (hG : Measurable G) (hH : Measurable H)
    (hG_bdd : ∀ ω, |G ω| ≤ M₁) (hH_bdd : ∀ ω, |H ω| ≤ M₂) :
    ∫ ω, G (pathStop s ω) * H (pathShift s ω) ∂prodPathLaw P Q p =
      ∫ ω, G (pathStop s ω) * (∫ ω', H ω' ∂prodPathLaw P Q (ω s)) ∂prodPathLaw P Q p := by
  let e := (ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm
  have hpm : Measurable e := e.continuous.measurable
  have hprob (q : S₁ × S₂) : IsProbabilityMeasure (prodPathLaw P Q q) := by
    have := hP.isProbabilityMeasure q.1; have := hQ.isProbabilityMeasure q.2
    rw [prodPathLaw_def]
    exact ⟨by rw [Measure.map_apply hpm .univ, preimage_univ, measure_univ]⟩
  have := hP.isProbabilityMeasure p.1; have := hQ.isProbabilityMeasure p.2
  have hL_meas : Measurable (fun ω : C(ℝ≥0, S₁ × S₂) ↦ G (pathStop s ω) * H (pathShift s ω)) :=
    (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
  let κ : Kernel (S₁ × S₂) C(ℝ≥0, S₁ × S₂) := ⟨prodPathLaw P Q, measurable_prodPathLaw hP hQ⟩
  have : IsMarkovKernel κ := ⟨hprob⟩
  have hR_meas : Measurable (fun ω : C(ℝ≥0, S₁ × S₂) ↦
      G (pathStop s ω) * ∫ ω', H ω' ∂prodPathLaw P Q (ω s)) :=
    (hG.comp (measurable_pathStop s)).mul
      ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
        (ContinuousMap.measurable_eval s))
  rw [prodPathLaw_def, integral_map hpm.aemeasurable hL_meas.aestronglyMeasurable,
    integral_map hpm.aemeasurable hR_meas.aestronglyMeasurable]
  have hL_int : Integrable (fun q : C(ℝ≥0, S₁) × C(ℝ≥0, S₂) ↦
      G (pathStop s (e q)) * H (pathShift s (e q)))
      ((P p.1).prod (Q p.2)) :=
    integrable_of_abs_le (hL_meas.comp hpm) fun _ ↦ abs_mul_le_mul (hG_bdd _) (hH_bdd _)
  have hR_int : Integrable (fun q : C(ℝ≥0, S₁) × C(ℝ≥0, S₂) ↦
      G (pathStop s (e q)) * ∫ ω', H ω' ∂prodPathLaw P Q (e q s))
      ((P p.1).prod (Q p.2)) :=
    integrable_of_abs_le (hR_meas.comp hpm) fun q ↦
      have := hprob (e q s)
      abs_mul_le_mul (hG_bdd _) (abs_integral_le_of_abs_le hH_bdd)
  rw [integral_prod _ hL_int, integral_prod _ hR_int]
  have hstep1 (ω₁ : C(ℝ≥0, S₁)) :
      ∫ ω₂, G (pathStop s (e (ω₁, ω₂))) * H (pathShift s (e (ω₁, ω₂))) ∂Q p.2 =
        ∫ ω₂, G (pathStop s (e (ω₁, ω₂))) *
          (∫ ω₂', H (e (pathShift s ω₁, ω₂')) ∂Q (ω₂ s)) ∂Q p.2 := by
    simpa only [e, pathStop_prodHomeomorph_symm, pathShift_prodHomeomorph_symm] using
      hQ.markov_integral s p.2
        (G := fun w ↦ G (e (pathStop s ω₁, w)))
        (H := fun w ↦ H (e (pathShift s ω₁, w)))
        (hG.comp (hpm.comp (measurable_const.prodMk measurable_id)))
        (hH.comp (hpm.comp (measurable_const.prodMk measurable_id)))
        (fun _ ↦ hG_bdd _) (fun _ ↦ hH_bdd _)
  simp_rw [hstep1]
  let K₂ (y : S₂) (w₁ : C(ℝ≥0, S₁)) : ℝ := ∫ ω₂', H (e (w₁, ω₂')) ∂Q y
  let κ₂ : Kernel (S₂ × C(ℝ≥0, S₁)) C(ℝ≥0, S₂) := ⟨fun r ↦ Q r.1, hQ.measurable.comp measurable_fst⟩
  have : IsMarkovKernel κ₂ := ⟨fun r ↦ hQ.isProbabilityMeasure r.1⟩
  have hK₂_meas : Measurable (Function.uncurry K₂) :=
    ((hH.comp (hpm.comp (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := κ₂)).measurable
  have hK₂_bdd (y : S₂) (w₁ : C(ℝ≥0, S₁)) : |K₂ y w₁| ≤ M₂ :=
    have := hQ.isProbabilityMeasure y; abs_integral_le_of_abs_le fun _ ↦ hH_bdd _
  have hmid_int : Integrable (fun q : C(ℝ≥0, S₁) × C(ℝ≥0, S₂) ↦
      G (pathStop s (e q)) * K₂ (q.2 s) (pathShift s q.1))
      ((P p.1).prod (Q p.2)) :=
    integrable_of_abs_le
      ((hG.comp ((measurable_pathStop s).comp hpm)).mul
        (hK₂_meas.comp (((ContinuousMap.measurable_eval s).comp measurable_snd).prodMk
          ((measurable_pathShift s).comp measurable_fst))))
      fun _ ↦ abs_mul_le_mul (hG_bdd _) (hK₂_bdd _ _)
  rw [← integral_prod _ hmid_int, integral_prod_symm _ hmid_int]
  have hstep2 (ω₂ : C(ℝ≥0, S₂)) :
      ∫ ω₁, G (pathStop s (e (ω₁, ω₂))) * K₂ (ω₂ s) (pathShift s ω₁) ∂P p.1 =
        ∫ ω₁, G (pathStop s (e (ω₁, ω₂))) * (∫ ω₁', K₂ (ω₂ s) ω₁' ∂P (ω₁ s)) ∂P p.1 := by
    simpa only [e, pathStop_prodHomeomorph_symm] using hP.markov_integral s p.1
      (G := fun w ↦ G (e (w, pathStop s ω₂))) (H := fun w ↦ K₂ (ω₂ s) w)
      (hG.comp (hpm.comp (measurable_id.prodMk measurable_const)))
      (hK₂_meas.comp (measurable_const.prodMk measurable_id))
      (fun _ ↦ hG_bdd _) (fun w ↦ hK₂_bdd _ w)
  simp_rw [hstep2]
  have hcomb (ω₁ : C(ℝ≥0, S₁)) (ω₂ : C(ℝ≥0, S₂)) :
      ∫ ω₁', K₂ (ω₂ s) ω₁' ∂P (ω₁ s) = ∫ ω', H ω' ∂prodPathLaw P Q (e (ω₁, ω₂) s) := by
    have := hP.isProbabilityMeasure (ω₁ s); have := hQ.isProbabilityMeasure (ω₂ s)
    have hev : e (ω₁, ω₂) s = (ω₁ s, ω₂ s) := rfl
    rw [prodPathLaw_def, hev, integral_map hpm.aemeasurable hH.aestronglyMeasurable]
    exact (integral_prod (fun q : C(ℝ≥0, S₁) × C(ℝ≥0, S₂) ↦ H (e q))
      (integrable_of_abs_le (hH.comp hpm) fun _ ↦ hH_bdd _)).symm
  simp_rw [hcomb]
  rw [← integral_prod_symm _ hR_int, integral_prod _ hR_int]

/-- Independent product of two Feller continuous-path law families on second-countable
pseudometrizable Borel spaces `S₁, S₂` is a Feller path law family on `S₁ × S₂`. -/
theorem IsFellerPathLawFamily.prod {S₁ S₂ : Type*}
    [TopologicalSpace S₁] [SecondCountableTopology S₁] [PseudoMetrizableSpace S₁]
    [MeasurableSpace S₁] [BorelSpace S₁]
    [TopologicalSpace S₂] [SecondCountableTopology S₂] [PseudoMetrizableSpace S₂]
    [MeasurableSpace S₂] [BorelSpace S₂]
    {P : S₁ → Measure C(ℝ≥0, S₁)} {Q : S₂ → Measure C(ℝ≥0, S₂)}
    (hP : IsFellerPathLawFamily P) (hQ : IsFellerPathLawFamily Q) :
    IsFellerPathLawFamily (prodPathLaw P Q) := by
  let e := (ContinuousMap.prodHomeomorph' ℝ≥0 S₁ S₂).symm
  have hpm : Measurable e := e.continuous.measurable
  have hprob (p : S₁ × S₂) : IsProbabilityMeasure (prodPathLaw P Q p) := by
    have := hP.isProbabilityMeasure p.1; have := hQ.isProbabilityMeasure p.2
    rw [prodPathLaw_def]
    exact ⟨by rw [Measure.map_apply hpm .univ, preimage_univ, measure_univ]⟩
  have hcont_prob : Continuous (fun p : S₁ × S₂ ↦
      @Measure.toProbabilityMeasure _ _ (prodPathLaw P Q p) (hprob p)) :=
    ((ProbabilityMeasure.continuous_map e.continuous).comp
      (ProbabilityMeasure.continuous_prod.comp
        ((hP.continuous_toProbabilityMeasure.comp continuous_fst).prodMk
          (hQ.continuous_toProbabilityMeasure.comp continuous_snd)))).congr fun _ ↦
      ProbabilityMeasure.toMeasure_injective rfl
  refine ⟨IsMarkovPathLawFamily.mk hprob (fun p ↦ ?_)
    (measurable_prodPathLaw hP.1 hQ.1) (prodPathLaw_markov_integral hP.1 hQ.1),
    fun f ↦ (ProbabilityMeasure.continuous_integral f).comp hcont_prob⟩
  have := hP.isProbabilityMeasure p.1; have := hQ.isProbabilityMeasure p.2
  rw [prodPathLaw_def]
  let μ := (P p.1).prod (Q p.2)
  have hmem : ∀ᵐ q ∂μ, e q 0 = p := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (hP.ae_eval_zero_eq p.1)).and
      (Measure.quasiMeasurePreserving_snd.ae (hQ.ae_eval_zero_eq p.2))] with q ⟨hq1, hq2⟩
    exact Prod.ext hq1 hq2
  let N := toMeasurable μ {q | ¬ e q 0 = p}
  rw [ae_iff]
  refine measure_mono_null (t := e.symm ⁻¹' N)
    (fun ω hω ↦ subset_toMeasurable μ _ (by simpa using hω)) ?_
  rw [Measure.map_apply hpm
    ((measurableSet_toMeasurable μ _).preimage e.symm.continuous.measurable)]
  have hpre : e ⁻¹' (e.symm ⁻¹' N) = N := by ext q; simp
  rw [hpre, measure_toMeasurable, ae_iff.mp hmem]

end FellerPathLawFamilies

/-! ### First hitting time of a closed set on `C(ℝ≥0, S)` -/

section FirstHittingTime

variable {S : Type*} [TopologicalSpace S]

private lemma hittingAfter_le_iff_continuousMap {F : Set S} (hF : IsClosed F) (ω : C(ℝ≥0, S))
    (t : ℝ≥0) :
    Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔ ∃ s ≤ t, ω s ∈ F := by
  have h := IsClosed.hittingAfter_le_iff_of_isRightContinuous (X := fun s (_ : Unit) ↦ ω s)
    (a := (0 : ℝ≥0)) (t := t) (ω := ()) hF ω.continuous.isRightContinuous
  simpa using h

private lemma eval_hittingAfter_mem_continuousMap {F : Set S} (hF : IsClosed F) {ω : C(ℝ≥0, S)}
    (hfin : Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤) :
    ω (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) ∈ F := by
  have h := IsClosed.hittingAfter_mem_set_of_isRightContinuous_of_ne_top
    (X := fun s (_ : Unit) ↦ ω s) (a := (0 : ℝ≥0)) (ω := ()) hF ω.continuous.isRightContinuous hfin
  have huntop : (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)).untopA =
      ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)) := by
    generalize Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) = x at hfin ⊢
    cases x with
    | top => exact absurd rfl hfin
    | coe a => rfl
  rwa [huntop] at h

/-- For a closed set `F ⊆ S` and `t : ℝ≥0`, the sublevel set
`{ω : C(ℝ≥0, S) | Function.hittingAfter (ω : ℝ≥0 → S) F 0 ≤ (t : WithTop ℝ≥0)}` is closed in the
compact-open topology. -/
theorem isClosed_hittingAfter_le {F : Set S} (hF : IsClosed F) (t : ℝ≥0) :
    IsClosed {ω : C(ℝ≥0, S) | Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤
      (t : WithTop ℝ≥0)} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun ω hω ↦ ?_
  refine ⟨{γ : C(ℝ≥0, S) | MapsTo γ (Icc (0 : ℝ≥0) t) Fᶜ}, fun γ hγ hle ↦ ?_,
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hF.isOpen_compl,
    fun s ⟨_, hst⟩ hsF ↦ hω ((hittingAfter_le_iff_continuousMap hF ω t).mpr ⟨s, hst, hsF⟩)⟩
  obtain ⟨s, hst, hsF⟩ := (hittingAfter_le_iff_continuousMap hF γ t).mp hle
  exact hγ ⟨zero_le, hst⟩ hsF

/-- For a closed set `F ⊆ S`, `ω ↦ Function.hittingAfter (ω : ℝ≥0 → S) F 0` is Borel measurable
on `C(ℝ≥0, S)` for any topological space `S` (requiring no pseudometrizability or Borel structure
on `S`). -/
theorem measurable_hittingAfter_continuousMap {F : Set S} (hF : IsClosed F) :
    Measurable (fun ω : C(ℝ≥0, S) ↦ Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)) := by
  refine measurable_of_Iic fun r ↦ ?_
  cases r with
  | top =>
    have : (fun ω : C(ℝ≥0, S) ↦ Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)) ⁻¹'
        Iic (⊤ : WithTop ℝ≥0) = univ := by ext ω; simp
    rw [this]; exact MeasurableSet.univ
  | coe t => exact (isClosed_hittingAfter_le hF t).measurableSet

/-- For a closed set `F ⊆ S` and `t : ℝ≥0`, the event
`Function.hittingAfter (ω : ℝ≥0 → S) F 0 ≤ (t : WithTop ℝ≥0)` depends only on the stopped path
`pathStop t ω`. -/
theorem hittingAfter_le_iff_pathStop {F : Set S} (hF : IsClosed F) (ω : C(ℝ≥0, S)) (t : ℝ≥0) :
    Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔
      Function.hittingAfter (pathStop t ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
  rw [hittingAfter_le_iff_continuousMap hF ω t,
    hittingAfter_le_iff_continuousMap hF (pathStop t ω) t]
  exact ⟨fun ⟨s, hst, hsF⟩ ↦ ⟨s, hst, by simpa [min_eq_left hst] using hsF⟩,
    fun ⟨s, hst, hsF⟩ ↦ ⟨s, hst, by simpa [min_eq_left hst] using hsF⟩⟩

end FirstHittingTime

/-! ### Strong Markov theorem for Feller path-law families at first hitting times -/

section DyadicAndBumpHelpers

private noncomputable def dyadicGrid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n

private lemma dyadicGrid_strictMono (n : ℕ) : StrictMono (dyadicGrid n) := fun _ _ hab ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private noncomputable def dyadicCeil (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  dyadicGrid n ⌈t * (2 : ℝ≥0) ^ n⌉₊

private lemma tendsto_dyadicCeil (t : ℝ≥0) : Tendsto (fun n ↦ dyadicCeil n t) atTop (𝓝 t) := by
  have hlt (n : ℕ) : dyadicCeil n t < t + ((2 : ℝ≥0) ^ n)⁻¹ := by
    dsimp only [dyadicCeil, dyadicGrid]
    rw [div_lt_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
    exact Nat.ceil_lt_add_one (by positivity)
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ NNReal.coe_le_coe.mpr ((le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)))
    (fun n ↦ (NNReal.coe_lt_coe.mpr (hlt n)).le)
  have hinv : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  simpa using (tendsto_const_nhds (x := (t : ℝ))).add hinv

private lemma dyadicCeil_eq_dyadicGrid_iff (n k : ℕ) (t : ℝ≥0) :
    dyadicCeil n t = dyadicGrid n k ↔
      (if k = 0 then t ≤ 0 else dyadicGrid n (k - 1) < t ∧ t ≤ dyadicGrid n k) := by
  dsimp only [dyadicCeil, dyadicGrid]
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  rw [div_left_inj₀ hpos.ne', Nat.cast_inj]
  cases k with
  | zero =>
    simp only [↓reduceIte, Nat.ceil_eq_zero, nonpos_iff_eq_zero, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hpos.ne', Or.inl⟩
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [div_lt_iff₀ hpos, le_div_iff₀ hpos]
    refine ⟨fun h ↦ ⟨by by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega,
      by rw [← h]; exact Nat.le_ceil _⟩, fun ⟨hgt, hle⟩ ↦ ?_⟩
    have h1 : ⌈t * (2 : ℝ≥0) ^ n⌉₊ ≤ m + 1 := Nat.ceil_le.mpr hle
    have h2 : m < ⌈t * (2 : ℝ≥0) ^ n⌉₊ := by
      by_contra hc; push Not at hc
      exact not_le_of_gt hgt ((Nat.le_ceil _).trans (by exact_mod_cast hc))
    omega

private lemma measurable_dyadicCeil (n : ℕ) : Measurable (dyadicCeil n) :=
  (show Monotone (dyadicCeil n) from fun _ _ hab ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right hab (by positivity))))
    (by positivity)).measurable

private lemma dyadicCeil_hittingAfter_event {S : Type*} [TopologicalSpace S]
    {F : Set S} (hF : IsClosed F) (n k : ℕ) :
    ∃ B : Set C(ℝ≥0, S), MeasurableSet B ∧
      {ω : C(ℝ≥0, S) | Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤ ∧
        dyadicCeil n (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) =
          dyadicGrid n k} =
        pathStop (dyadicGrid n k) ⁻¹' B := by
  let s := dyadicGrid n k
  cases k with
  | zero =>
    refine ⟨{w | Function.hittingAfter (w : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (s : WithTop ℝ≥0)},
      (isClosed_hittingAfter_le hF s).measurableSet, ?_⟩
    ext ω
    change (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤ ∧
        dyadicCeil n (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) = s) ↔
      Function.hittingAfter (pathStop s ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (s : WithTop ℝ≥0)
    rw [← hittingAfter_le_iff_pathStop hF ω s, dyadicCeil_eq_dyadicGrid_iff]
    have hs0 : s = 0 := by simp [s, dyadicGrid]
    simp only [↓reduceIte, hs0]
    cases Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) with
    | top =>
      exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ absurd (le_antisymm le_top h) WithTop.coe_ne_top⟩
    | coe r =>
      change ((r : WithTop ℝ≥0) ≠ ⊤ ∧ r ≤ 0) ↔ (r : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)
      exact ⟨fun ⟨_, hle⟩ ↦ WithTop.coe_le_coe.mpr hle,
        fun hle ↦ ⟨WithTop.coe_ne_top, WithTop.coe_le_coe.mp hle⟩⟩
  | succ m =>
    let sPrev := dyadicGrid n m
    have hlt : sPrev < s := dyadicGrid_strictMono n (Nat.lt_succ_self m)
    refine ⟨{w | Function.hittingAfter (w : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (s : WithTop ℝ≥0) ∧
        ¬ Function.hittingAfter (w : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (sPrev : WithTop ℝ≥0)},
      (isClosed_hittingAfter_le hF s).measurableSet.inter
        (isClosed_hittingAfter_le hF sPrev).measurableSet.compl, ?_⟩
    ext ω
    change (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤ ∧
        dyadicCeil n (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) = s) ↔
      Function.hittingAfter (pathStop s ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (s : WithTop ℝ≥0) ∧
        ¬ Function.hittingAfter (pathStop s ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (sPrev : WithTop ℝ≥0)
    have hstopPrev :
        Function.hittingAfter (pathStop s ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (sPrev : WithTop ℝ≥0) ↔
        Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≤ (sPrev : WithTop ℝ≥0) := by
      rw [hittingAfter_le_iff_pathStop hF (pathStop s ω) sPrev, pathStop_pathStop,
        min_eq_left hlt.le, ← hittingAfter_le_iff_pathStop hF ω sPrev]
    rw [← hittingAfter_le_iff_pathStop hF ω s, hstopPrev, dyadicCeil_eq_dyadicGrid_iff]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    cases Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) with
    | top =>
      exact ⟨fun h ↦ absurd rfl h.1, fun h ↦ absurd (le_antisymm le_top h.1) WithTop.coe_ne_top⟩
    | coe r =>
      change ((r : WithTop ℝ≥0) ≠ ⊤ ∧ sPrev < r ∧ r ≤ s) ↔
        (r : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) ∧ ¬ (r : WithTop ℝ≥0) ≤ (sPrev : WithTop ℝ≥0)
      exact ⟨fun ⟨_, hgt, hle⟩ ↦
          ⟨WithTop.coe_le_coe.mpr hle, mt WithTop.coe_le_coe.mp (not_le_of_gt hgt)⟩,
        fun ⟨hle, hnot⟩ ↦
          ⟨WithTop.coe_ne_top, lt_of_not_ge (mt WithTop.coe_le_coe.mpr hnot),
            WithTop.coe_le_coe.mp hle⟩⟩

private def bumpLe (m : ℕ) (r s : ℝ≥0) : ℝ :=
  max 0 (min 1 (1 - ((m + 1 : ℝ)) * ((s : ℝ) - (r : ℝ))))

private lemma continuous_bumpLe (m : ℕ) (r : ℝ≥0) : Continuous (bumpLe m r) :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.mul (NNReal.continuous_coe.sub continuous_const))))

private lemma bumpLe_mem_Icc (m : ℕ) (r s : ℝ≥0) : 0 ≤ bumpLe m r s ∧ bumpLe m r s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma tendsto_bumpLe (r s : ℝ≥0) :
    Tendsto (fun m ↦ bumpLe m r s) atTop (𝓝 (if s ≤ r then (1 : ℝ) else 0)) := by
  by_cases hsr : s ≤ r
  · simp only [hsr, ↓reduceIte]
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hle : (s : ℝ) - (r : ℝ) ≤ 0 := sub_nonpos.mpr (NNReal.coe_le_coe.mpr hsr)
    simp [bumpLe, min_eq_left (show 1 ≤ 1 - ((m + 1 : ℝ)) * ((s : ℝ) - (r : ℝ)) by nlinarith)]
  · simp only [hsr, ↓reduceIte]
    have hpos : (0 : ℝ) < (s : ℝ) - (r : ℝ) :=
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_not_ge hsr))
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((s : ℝ) - (r : ℝ)))
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : 1 / ((s : ℝ) - (r : ℝ)) < (m : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
    have hle0 : 1 - ((m + 1 : ℝ)) * ((s : ℝ) - (r : ℝ)) ≤ 0 := by
      have := ((div_lt_iff₀ hpos).mp hm').le; linarith
    simp [bumpLe, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

end DyadicAndBumpHelpers

section FellerStrongMarkov

variable {S : Type*} [TopologicalSpace S] [SecondCountableTopology S] [PseudoMetrizableSpace S]
  [MeasurableSpace S] [BorelSpace S]

omit [PseudoMetrizableSpace S] in
private lemma markov_integral_joint {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (s : ℝ≥0) (x : S)
    {Φ : C(ℝ≥0, S) × C(ℝ≥0, S) → ℝ} {M : ℝ}
    (hΦ : Measurable Φ) (hΦ_bdd : ∀ p, |Φ p| ≤ M) :
    ∫ ω, Φ (pathStop s ω, pathShift s ω) ∂P x =
      ∫ ω, (∫ ω', Φ (pathStop s ω, ω') ∂P (ω s)) ∂P x := by
  have := hP.isProbabilityMeasure x
  let κ : Kernel C(ℝ≥0, S) C(ℝ≥0, S) :=
    ⟨fun w ↦ P (w s), hP.measurable.comp (ContinuousMap.measurable_eval s)⟩
  have : IsMarkovKernel κ := ⟨fun w ↦ hP.isProbabilityMeasure (w s)⟩
  let φ : C(ℝ≥0, S) → C(ℝ≥0, S) × C(ℝ≥0, S) := fun ω ↦ (pathStop s ω, pathShift s ω)
  have hφ : Measurable φ := (measurable_pathStop s).prodMk (measurable_pathShift s)
  let μ₁ := (P x).map φ; let μ₂ := ((P x).map (pathStop s)).compProd κ
  have : IsProbabilityMeasure ((P x).map (pathStop s)) :=
    ⟨by rw [Measure.map_apply (measurable_pathStop s) .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hφ .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ₂ := ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  have hμ_eq : μ₁ = μ₂ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ (by simp)
    rintro - ⟨A, hA, B, hB, rfl⟩
    rw [Measure.map_apply hφ (hA.prod hB), Measure.compProd_apply_prod hA hB]
    have hm := hP.markov_integral s x (G := A.indicator (1 : C(ℝ≥0, S) → ℝ))
      (H := B.indicator (1 : C(ℝ≥0, S) → ℝ)) (M₁ := 1) (M₂ := 1)
      (measurable_const.indicator hA) (measurable_const.indicator hB)
      (fun w ↦ by by_cases hw : w ∈ A <;> simp [hw])
      (fun w ↦ by by_cases hw : w ∈ B <;> simp [hw])
    have hL : ∫ ω, A.indicator (1 : C(ℝ≥0, S) → ℝ) (pathStop s ω) *
        B.indicator (1 : C(ℝ≥0, S) → ℝ) (pathShift s ω) ∂P x = ((P x) (φ ⁻¹' (A ×ˢ B))).toReal := by
      have hind : (fun ω ↦ A.indicator (1 : C(ℝ≥0, S) → ℝ) (pathStop s ω) *
          B.indicator (1 : C(ℝ≥0, S) → ℝ) (pathShift s ω)) = (φ ⁻¹' (A ×ˢ B)).indicator 1 := by
        ext ω; by_cases h1 : pathStop s ω ∈ A <;> by_cases h2 : pathShift s ω ∈ B <;>
          simp [φ, h1, h2, mem_prod]
      rw [hind, integral_indicator_one (hφ (hA.prod hB)), measureReal_def]
    have hR : ∫ ω, A.indicator (1 : C(ℝ≥0, S) → ℝ) (pathStop s ω) *
        (∫ ω', B.indicator (1 : C(ℝ≥0, S) → ℝ) ω' ∂P (ω s)) ∂P x =
        (∫⁻ w in A, κ w B ∂(P x).map (pathStop s)).toReal := by
      have hinner (ω : C(ℝ≥0, S)) :
          ∫ ω', B.indicator (1 : C(ℝ≥0, S) → ℝ) ω' ∂P (ω s) = (κ (pathStop s ω) B).toReal := by
        rw [integral_indicator_one hB, measureReal_def]; simp [κ, pathStop_apply]
      simp_rw [hinner]
      have hind2 : (fun ω ↦ A.indicator (1 : C(ℝ≥0, S) → ℝ) (pathStop s ω) *
          (κ (pathStop s ω) B).toReal) =
          fun ω ↦ A.indicator (fun w' ↦ (κ w' B).toReal) (pathStop s ω) := by
        ext ω; by_cases hw : pathStop s ω ∈ A <;> simp [hw]
      rw [hind2, ← integral_map (measurable_pathStop s).aemeasurable
        (((Kernel.measurable_coe κ hB).ennreal_toReal).indicator hA).aestronglyMeasurable,
        integral_indicator hA, integral_toReal (Kernel.measurable_coe κ hB).aemeasurable
          (.of_forall fun w ↦ measure_lt_top (κ w) B)]
    rw [hL, hR] at hm
    have hfin2 : ∫⁻ w in A, κ w B ∂(P x).map (pathStop s) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp)
        (lintegral_mono fun w ↦ (measure_mono (subset_univ B)).trans_eq measure_univ)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin2).mp hm
  calc ∫ ω, Φ (pathStop s ω, pathShift s ω) ∂P x
      = ∫ p, Φ p ∂μ₁ := (integral_map hφ.aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂μ₂ := by rw [hμ_eq]
    _ = ∫ w, (∫ ω', Φ (w, ω') ∂κ w) ∂(P x).map (pathStop s) :=
        Measure.integral_compProd (integrable_of_abs_le hΦ hΦ_bdd)
    _ = ∫ ω, (∫ ω', Φ (pathStop s ω, ω') ∂κ (pathStop s ω)) ∂P x :=
        integral_map (measurable_pathStop s).aemeasurable
          (hΦ.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
    _ = ∫ ω, (∫ ω', Φ (pathStop s ω, ω') ∂P (ω s)) ∂P x := by
        congr 1; ext ω; simp [κ, pathStop_apply]

omit [BorelSpace S] in
private lemma continuous_integral_param_triple {P : S → Measure C(ℝ≥0, S)}
    (hP : IsFellerPathLawFamily P) {Φ : ℝ≥0 × C(ℝ≥0, S) × C(ℝ≥0, S) → ℝ} {M : ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_bdd : ∀ p, |Φ p| ≤ M) :
    Continuous (fun q : (ℝ≥0 × C(ℝ≥0, S)) × S ↦ ∫ ω', Φ (q.1.1, q.1.2, ω') ∂P q.2) := by
  rw [continuous_iff_continuousAt]; intro q₀
  exact tendsto_integral_of_tendsto_probMeasure_of_continuous
    (continuous_fst.continuousAt (x := q₀))
    ((hP.continuous_toProbabilityMeasure.comp continuous_snd).continuousAt (x := q₀))
    (hΦ_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
    (fun _ ↦ hΦ_bdd _)

private lemma strongMarkov_hittingAfter_integral_joint_continuous
    {P : S → Measure C(ℝ≥0, S)} (hP : IsFellerPathLawFamily P) {F : Set S} (hF : IsClosed F)
    (x : S) {Φ : ℝ≥0 × C(ℝ≥0, S) × C(ℝ≥0, S) → ℝ} {M : ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_bdd : ∀ p, |Φ p| ≤ M) :
    ∫ ω in {ω : C(ℝ≥0, S) | Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤},
        Φ (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)),
          pathStop (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) ω,
          pathShift (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) ω) ∂P x =
      ∫ ω in {ω : C(ℝ≥0, S) | Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤},
        (∫ ω', Φ (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)),
          pathStop (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) ω, ω')
          ∂P (ω (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)))))
        ∂P x := by
  have := hP.isProbabilityMeasure x
  let τ : C(ℝ≥0, S) → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)
  let τN (ω : C(ℝ≥0, S)) : ℝ≥0 := ENNReal.toNNReal (τ ω)
  let E : Set C(ℝ≥0, S) := {ω | τ ω ≠ ⊤}
  have hτ_meas : Measurable τ := measurable_hittingAfter_continuousMap hF
  have hE_meas : MeasurableSet E :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hτ_meas).compl
  have hτN_meas : Measurable τN := ENNReal.measurable_toNNReal.comp hτ_meas
  let ω₀ : C(ℝ≥0, S) := ContinuousMap.const ℝ≥0 x
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ_bdd (0, ω₀, ω₀))
  let Ψ (q : (ℝ≥0 × C(ℝ≥0, S)) × S) : ℝ := ∫ ω', Φ (q.1.1, q.1.2, ω') ∂P q.2
  have hΨ_cont : Continuous Ψ := continuous_integral_param_triple hP hΦ_cont hΦ_bdd
  have hΨ_bdd (q : (ℝ≥0 × C(ℝ≥0, S)) × S) : |Ψ q| ≤ M :=
    have := hP.isProbabilityMeasure q.2; abs_integral_le_of_abs_le fun _ ↦ hΦ_bdd _
  let Lfun (t : C(ℝ≥0, S) → ℝ≥0) (ω : C(ℝ≥0, S)) : ℝ :=
    Φ (t ω, pathStop (t ω) ω, pathShift (t ω) ω)
  let Rfun (t : C(ℝ≥0, S) → ℝ≥0) (ω : C(ℝ≥0, S)) : ℝ := Ψ ((t ω, pathStop (t ω) ω), ω (t ω))
  let τn (n : ℕ) (ω : C(ℝ≥0, S)) : ℝ≥0 := dyadicCeil n (τN ω)
  have hτn_meas (n : ℕ) : Measurable (τn n) := (measurable_dyadicCeil n).comp hτN_meas
  have hL_meas (t : C(ℝ≥0, S) → ℝ≥0) (ht : Measurable t) : Measurable (Lfun t) :=
    hΦ_cont.measurable.comp (ht.prodMk
      ((measurable_uncurry_pathStop.comp (ht.prodMk measurable_id)).prodMk
        (measurable_uncurry_pathShift.comp (ht.prodMk measurable_id))))
  have hR_meas (t : C(ℝ≥0, S) → ℝ≥0) (ht : Measurable t) : Measurable (Rfun t) :=
    hΨ_cont.measurable.comp ((ht.prodMk
      (measurable_uncurry_pathStop.comp (ht.prodMk measurable_id))).prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp (ht.prodMk measurable_id)))
  have hstep (n : ℕ) : ∫ ω in E, Lfun (τn n) ω ∂P x = ∫ ω in E, Rfun (τn n) ω ∂P x := by
    let A (k : ℕ) : Set C(ℝ≥0, S) := {ω | τ ω ≠ ⊤ ∧ τn n ω = dyadicGrid n k}
    have hA_meas (k : ℕ) : MeasurableSet (A k) :=
      hE_meas.inter ((measurableSet_singleton _).preimage (hτn_meas n))
    have hA_disj : Pairwise (Function.onFun Disjoint A) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((dyadicGrid_strictMono n).injective (h₁.2.symm.trans h₂.2))
    have hE_eq : E = ⋃ k : ℕ, A k := by
      ext ω; simp only [E, A, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun hfin ↦ ⟨⌈τN ω * (2 : ℝ≥0) ^ n⌉₊, hfin, rfl⟩, fun ⟨_, hfin, _⟩ ↦ hfin⟩
    rw [hE_eq,
      integral_iUnion hA_meas hA_disj
        (integrable_of_abs_le (hL_meas _ (hτn_meas n)) fun _ ↦ hΦ_bdd _).integrableOn,
      integral_iUnion hA_meas hA_disj
        (integrable_of_abs_le (hR_meas _ (hτn_meas n)) fun _ ↦ hΨ_bdd _).integrableOn]
    congr 1; ext k
    obtain ⟨B, hB_meas, hB_eq⟩ := dyadicCeil_hittingAfter_event hF n k
    let s := dyadicGrid n k
    let Φk (p : C(ℝ≥0, S) × C(ℝ≥0, S)) : ℝ :=
      (B ×ˢ (univ : Set C(ℝ≥0, S))).indicator (fun q ↦ Φ (s, q.1, q.2)) p
    have hΦk_meas : Measurable Φk :=
      (hΦ_cont.measurable.comp (measurable_const.prodMk measurable_id)).indicator
        (hB_meas.prod MeasurableSet.univ)
    have hΦk_bdd (p : C(ℝ≥0, S) × C(ℝ≥0, S)) : |Φk p| ≤ M := by
      by_cases hp : p ∈ B ×ˢ (univ : Set C(ℝ≥0, S)) <;> simp [Φk, hp, hM, hΦ_bdd _]
    rw [← integral_indicator (hA_meas k), ← integral_indicator (hA_meas k)]
    have hL_ind : (A k).indicator (Lfun (τn n)) = fun ω ↦ Φk (pathStop s ω, pathShift s ω) := by
      ext ω; by_cases hω : ω ∈ A k
      · have hBω : pathStop s ω ∈ B := by rwa [← mem_preimage, ← hB_eq]
        simp [hω, hBω, Lfun, Φk, hω.2, s]
      · have hBω : pathStop s ω ∉ B := by rwa [← mem_preimage, ← hB_eq]
        simp [hω, hBω, Φk]
    have hR_ind : (A k).indicator (Rfun (τn n)) =
        fun ω ↦ ∫ ω', Φk (pathStop s ω, ω') ∂P (ω s) := by
      ext ω; by_cases hω : ω ∈ A k
      · have hBω : pathStop s ω ∈ B := by rwa [← mem_preimage, ← hB_eq]
        simp [hω, hBω, Rfun, Ψ, Φk, hω.2, s]
      · have hBω : pathStop s ω ∉ B := by rwa [← mem_preimage, ← hB_eq]
        simp [hω, hBω, Φk]
    rw [hL_ind, hR_ind]
    exact markov_integral_joint hP.1 s x hΦk_meas hΦk_bdd
  have hL_lim : Tendsto (fun n ↦ ∫ ω in E, Lfun (τn n) ω ∂P x) atTop
      (𝓝 (∫ ω in E, Lfun τN ω ∂P x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hL_meas _ (hτn_meas n)).aestronglyMeasurable) (integrable_const _)
      (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hΦ_bdd _)) (.of_forall fun ω ↦ ?_)
    have htn := tendsto_dyadicCeil (τN ω)
    exact (hΦ_cont.tendsto _).comp (htn.prodMk_nhds
      (((continuous_uncurry_pathStop.tendsto _).comp
        (htn.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
        ((continuous_uncurry_pathShift.tendsto _).comp (htn.prodMk_nhds tendsto_const_nhds))))
  have hR_lim : Tendsto (fun n ↦ ∫ ω in E, Rfun (τn n) ω ∂P x) atTop
      (𝓝 (∫ ω in E, Rfun τN ω ∂P x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hR_meas _ (hτn_meas n)).aestronglyMeasurable) (integrable_const _)
      (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hΨ_bdd _)) (.of_forall fun ω ↦ ?_)
    have htn := tendsto_dyadicCeil (τN ω)
    exact (hΨ_cont.tendsto _).comp ((htn.prodMk_nhds
      ((continuous_uncurry_pathStop.tendsto _).comp
        (htn.prodMk_nhds tendsto_const_nhds))).prodMk_nhds ((ω.continuous.tendsto _).comp htn))
  exact tendsto_nhds_unique (by simpa only [hstep] using hL_lim) hR_lim

/-- **Strong Markov theorem for Feller path-law families at first hitting times (bounded continuous
functionals)**: for a Feller path-law family `P` on a second-countable pseudometrizable Borel space
`S`, a closed set `F ⊆ S`, and bounded jointly continuous functionals `G, H : ℝ≥0 × C(ℝ≥0, S) → ℝ`,
the integral over `{ω | Function.hittingAfter (ω : ℝ≥0 → S) F 0 ≠ ⊤}` factorizes at
`τ ω = Function.hittingAfter (ω : ℝ≥0 → S) F 0`. -/
theorem IsFellerPathLawFamily.strongMarkov_hittingAfter_integral_continuous
    {P : S → Measure C(ℝ≥0, S)} (hP : IsFellerPathLawFamily P) {F : Set S} (hF : IsClosed F)
    (x : S) {G H : ℝ≥0 × C(ℝ≥0, S) → ℝ} {M₁ M₂ : ℝ}
    (hG_cont : Continuous G) (hH_cont : Continuous H)
    (hG_bdd : ∀ p, |G p| ≤ M₁) (hH_bdd : ∀ p, |H p| ≤ M₂) :
    ∫ ω in {ω : C(ℝ≥0, S) | Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤},
        G (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)),
            pathStop (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) ω) *
          H (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)),
            pathShift (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) ω)
        ∂P x =
      ∫ ω in {ω : C(ℝ≥0, S) | Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0) ≠ ⊤},
        G (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)),
            pathStop (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0))) ω) *
          (∫ ω', H (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)), ω')
            ∂P (ω (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)))))
        ∂P x := by
  let Φ : ℝ≥0 × C(ℝ≥0, S) × C(ℝ≥0, S) → ℝ := fun p ↦ G (p.1, p.2.1) * H (p.1, p.2.2)
  have hΦ_cont : Continuous Φ :=
    (hG_cont.comp (continuous_fst.prodMk continuous_snd.fst)).mul
      (hH_cont.comp (continuous_fst.prodMk continuous_snd.snd))
  simpa only [Φ, integral_const_mul] using
    strongMarkov_hittingAfter_integral_joint_continuous hP hF x hΦ_cont
      (fun _ ↦ abs_mul_le_mul (hG_bdd _) (hH_bdd _))

/-- **Clamped strong Markov theorem for Feller path-law families at first hitting times (bounded
continuous functionals)**: for a Feller path-law family `P` on a second-countable pseudometrizable
Borel space `S`, a closed set `F ⊆ S`, horizon `t : ℝ≥0`, and bounded jointly continuous
`G, H : ℝ≥0 × C(ℝ≥0, S) → ℝ`, the integral over `C(ℝ≥0, S)` factorizes at the clamped hitting time
`σ = clampedStopTime t (fun ω ↦ Function.hittingAfter (ω : ℝ≥0 → S) F 0)`. -/
theorem IsFellerPathLawFamily.hasStrongMarkovAt_clamped_hittingAfter_continuous
    {P : S → Measure C(ℝ≥0, S)} (hP : IsFellerPathLawFamily P) {F : Set S} (hF : IsClosed F)
    (t : ℝ≥0) (x : S) {G H : ℝ≥0 × C(ℝ≥0, S) → ℝ} {M₁ M₂ : ℝ}
    (hG_cont : Continuous G) (hH_cont : Continuous H)
    (hG_bdd : ∀ p, |G p| ≤ M₁) (hH_bdd : ∀ p, |H p| ≤ M₂) :
    let σ := clampedStopTime t (fun ω : C(ℝ≥0, S) ↦ Function.hittingAfter (ω : ℝ≥0 → S) F 0)
    ∫ ω, G (σ ω, pathStop (σ ω) ω) * H (σ ω, pathShift (σ ω) ω) ∂P x =
      ∫ ω, G (σ ω, pathStop (σ ω) ω) * (∫ ω', H (σ ω, ω') ∂P (ω (σ ω))) ∂P x := by
  intro σ; have := hP.isProbabilityMeasure x
  let τ : C(ℝ≥0, S) → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (ω : ℝ≥0 → S) F (0 : ℝ≥0)
  let τN (ω : C(ℝ≥0, S)) : ℝ≥0 := ENNReal.toNNReal (τ ω)
  let E : Set C(ℝ≥0, S) := {ω | τ ω ≤ (t : WithTop ℝ≥0)}
  let Efin : Set C(ℝ≥0, S) := {ω | τ ω ≠ ⊤}
  let ω₀ : C(ℝ≥0, S) := ContinuousMap.const ℝ≥0 x
  have hτ_meas : Measurable τ := measurable_hittingAfter_continuousMap hF
  have hτN_meas : Measurable τN := ENNReal.measurable_toNNReal.comp hτ_meas
  have hE_meas : MeasurableSet E := (isClosed_hittingAfter_le hF t).measurableSet
  have hEfin_meas : MeasurableSet Efin :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hτ_meas).compl
  have hσ_meas : Measurable σ := measurable_clampedStopTime hτ_meas t
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd (0, ω₀))
  let Φ (s : ℝ≥0) (y : S) : ℝ := ∫ ω', H (s, ω') ∂P y
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    (continuous_integral_param_triple hP
      (Φ := fun p : ℝ≥0 × C(ℝ≥0, S) × C(ℝ≥0, S) ↦ H (p.1, p.2.2))
      (hH_cont.comp (continuous_fst.prodMk continuous_snd.snd)) (fun _ ↦ hH_bdd _)).comp
      ((continuous_fst.prodMk (continuous_const (y := ω₀))).prodMk continuous_snd)
  have hΦ_bdd (s : ℝ≥0) (y : S) : |Φ s y| ≤ M₂ :=
    have := hP.isProbabilityMeasure y; abs_integral_le_of_abs_le fun ω' ↦ hH_bdd (s, ω')
  let Lfun (r : C(ℝ≥0, S) → ℝ≥0) (ω : C(ℝ≥0, S)) : ℝ :=
    G (r ω, pathStop (r ω) ω) * H (r ω, pathShift (r ω) ω)
  let Rfun (r : C(ℝ≥0, S) → ℝ≥0) (ω : C(ℝ≥0, S)) : ℝ :=
    G (r ω, pathStop (r ω) ω) * Φ (r ω) (ω (r ω))
  have hL_meas (r : C(ℝ≥0, S) → ℝ≥0) (hr : Measurable r) : Measurable (Lfun r) :=
    (hG_cont.measurable.comp (hr.prodMk
      (measurable_uncurry_pathStop.comp (hr.prodMk measurable_id)))).mul
      (hH_cont.measurable.comp (hr.prodMk
        (measurable_uncurry_pathShift.comp (hr.prodMk measurable_id))))
  have hR_meas (r : C(ℝ≥0, S) → ℝ≥0) (hr : Measurable r) : Measurable (Rfun r) :=
    (hG_cont.measurable.comp (hr.prodMk
      (measurable_uncurry_pathStop.comp (hr.prodMk measurable_id)))).mul
      (hΦ_cont.measurable.comp (hr.prodMk
        ((continuous_eval.comp continuous_swap).measurable.comp (hr.prodMk measurable_id))))
  change ∫ ω, Lfun σ ω ∂P x = ∫ ω, Rfun σ ω ∂P x
  rw [← integral_add_compl hE_meas (integrable_of_abs_le (hL_meas σ hσ_meas)
      fun _ ↦ abs_mul_le_mul (hG_bdd _) (hH_bdd _)),
    ← integral_add_compl hE_meas (integrable_of_abs_le (hR_meas σ hσ_meas)
      fun _ ↦ abs_mul_le_mul (hG_bdd _) (hΦ_bdd _ _))]
  have hpart2 : ∫ ω in Eᶜ, Lfun σ ω ∂P x = ∫ ω in Eᶜ, Rfun σ ω ∂P x := by
    let Gc (w : C(ℝ≥0, S)) : ℝ := Eᶜ.indicator (fun w' ↦ G (t, w')) w
    have hGc_meas : Measurable Gc :=
      (hG_cont.measurable.comp (measurable_const.prodMk measurable_id)).indicator hE_meas.compl
    have hGc_bdd (w : C(ℝ≥0, S)) : |Gc w| ≤ M₁ := by
      by_cases hw : w ∈ Eᶜ <;> simp [Gc, hw, hM₁, hG_bdd (t, w)]
    rw [← integral_indicator hE_meas.compl, ← integral_indicator hE_meas.compl]
    have hσ_compl {ω : C(ℝ≥0, S)} (hω : ω ∈ Eᶜ) : σ ω = t := by
      let x : ℝ≥0∞ := τ ω
      have hω' : ¬ x ≤ (t : ℝ≥0∞) := hω
      change (min (t : ℝ≥0∞) x).toNNReal = t
      rw [min_eq_left (lt_of_not_ge hω').le, ENNReal.toNNReal_coe]
    have hmem_stop (ω : C(ℝ≥0, S)) : pathStop t ω ∈ Eᶜ ↔ ω ∈ Eᶜ :=
      not_congr (hittingAfter_le_iff_pathStop hF ω t).symm
    have hL_eq : Eᶜ.indicator (Lfun σ) = fun ω ↦ Gc (pathStop t ω) * H (t, pathShift t ω) := by
      ext ω; by_cases hω : ω ∈ Eᶜ
      · simp [hω, (hmem_stop ω).mpr hω, hσ_compl hω, Lfun, Gc]
      · simp [hω, mt (hmem_stop ω).mp hω, Gc]
    have hR_eq : Eᶜ.indicator (Rfun σ) =
        fun ω ↦ Gc (pathStop t ω) * ∫ ω', H (t, ω') ∂P (ω t) := by
      ext ω; by_cases hω : ω ∈ Eᶜ
      · simp [hω, (hmem_stop ω).mpr hω, hσ_compl hω, Rfun, Φ, Gc]
      · simp [hω, mt (hmem_stop ω).mp hω, Gc]
    rw [hL_eq, hR_eq]
    exact hP.markov_integral t x hGc_meas (hH_cont.measurable.comp (measurable_const.prodMk
      measurable_id)) hGc_bdd (fun w ↦ hH_bdd (t, w))
  have hpart1 : ∫ ω in E, Lfun σ ω ∂P x = ∫ ω in E, Rfun σ ω ∂P x := by
    have hsm_m (m : ℕ) :
        ∫ ω in Efin, bumpLe m t (τN ω) * Lfun τN ω ∂P x =
          ∫ ω in Efin, bumpLe m t (τN ω) * Rfun τN ω ∂P x := by
      let Gm (p : ℝ≥0 × C(ℝ≥0, S)) : ℝ := bumpLe m t p.1 * G p
      have hGm_cont : Continuous Gm := ((continuous_bumpLe m t).comp continuous_fst).mul hG_cont
      have hGm_bdd (p : ℝ≥0 × C(ℝ≥0, S)) : |Gm p| ≤ M₁ := by
        simpa only [one_mul] using abs_mul_le_mul (abs_le.mpr
          ⟨by linarith [(bumpLe_mem_Icc m t p.1).1], (bumpLe_mem_Icc m t p.1).2⟩) (hG_bdd p)
      simpa only [Gm, Lfun, Rfun, Φ, mul_assoc] using
        hP.strongMarkov_hittingAfter_integral_continuous hF x hGm_cont hH_cont hGm_bdd hH_bdd
    have hdct (f : C(ℝ≥0, S) → ℝ) (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ M₁ * M₂) :
        Tendsto (fun m ↦ ∫ ω in Efin, bumpLe m t (τN ω) * f ω ∂P x) atTop
          (𝓝 (∫ ω in Efin, (if τN ω ≤ t then (1 : ℝ) else 0) * f ω ∂P x)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M₁ * M₂)
        (fun m ↦ (((continuous_bumpLe m t).measurable.comp hτN_meas).mul hf).aestronglyMeasurable)
        (integrable_const _)
        (fun m ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (by
          simpa only [one_mul] using abs_mul_le_mul (abs_le.mpr
            ⟨by linarith [(bumpLe_mem_Icc m t (τN ω)).1], (bumpLe_mem_Icc m t (τN ω)).2⟩) (hb ω)))
        (.of_forall fun ω ↦ (tendsto_bumpLe t (τN ω)).mul tendsto_const_nhds)
    have hlim_eq := tendsto_nhds_unique
      (by simpa only [hsm_m] using hdct (Lfun τN) (hL_meas τN hτN_meas)
            (fun _ ↦ abs_mul_le_mul (hG_bdd _) (hH_bdd _)))
      (hdct (Rfun τN) (hR_meas τN hτN_meas) (fun _ ↦ abs_mul_le_mul (hG_bdd _) (hΦ_bdd _ _)))
    have hred (f g : C(ℝ≥0, S) → ℝ) (hfg : ∀ ω ∈ E, f ω = g ω) :
        ∫ ω in Efin, (if τN ω ≤ t then (1 : ℝ) else 0) * g ω ∂P x = ∫ ω in E, f ω ∂P x := by
      rw [← integral_indicator hEfin_meas, ← integral_indicator hE_meas]; congr 1; ext ω
      cases h : τ ω with
      | top =>
        have h1 : ω ∉ Efin := fun hc ↦ hc h
        have h2 : ω ∉ E := by
          change ¬ τ ω ≤ (t : WithTop ℝ≥0); rw [h]
          exact fun hc ↦ WithTop.coe_ne_top (le_antisymm le_top hc)
        simp [h1, h2]
      | coe r =>
        have hfin : ω ∈ Efin := by change τ ω ≠ ⊤; rw [h]; exact WithTop.coe_ne_top
        have hτN : τN ω = r := by change ENNReal.toNNReal (τ ω) = r; rw [h]; rfl
        by_cases hle : r ≤ t
        · have hωE : ω ∈ E := by
            change τ ω ≤ (t : WithTop ℝ≥0); rw [h]; exact WithTop.coe_le_coe.mpr hle
          simp [hfin, hωE, hτN, hle, hfg ω hωE]
        · have hωE : ω ∉ E := by
            change ¬ τ ω ≤ (t : WithTop ℝ≥0); rw [h]; exact mt WithTop.coe_le_coe.mp hle
          simp [hfin, hωE, hτN, hle]
    have hσ_E {ω : C(ℝ≥0, S)} (hω : ω ∈ E) : σ ω = τN ω := by
      let x : ℝ≥0∞ := τ ω
      have hω' : x ≤ (t : ℝ≥0∞) := hω
      change (min (t : ℝ≥0∞) x).toNNReal = x.toNNReal
      rw [min_eq_right hω']
    rw [← hred (Lfun σ) (Lfun τN) (fun _ hω ↦ by simp [Lfun, hσ_E hω]),
      ← hred (Rfun σ) (Rfun τN) (fun _ hω ↦ by simp [Rfun, hσ_E hω])]
    exact hlim_eq
  rw [hpart1, hpart2]

end FellerStrongMarkov

/-! ### Diagonal meeting time and path-switching coupling -/

section DiagonalPathSwitching

/-- First meeting time of two continuous trajectories `ω₁ ω₂ : C(ℝ≥0, S)`, defined as the first
hitting time of `Set.diagonal S` by `t ↦ (ω₁ t, ω₂ t)`. -/
noncomputable def meetingTime {S : Type*} [TopologicalSpace S] (ω₁ ω₂ : C(ℝ≥0, S)) : ℝ≥0∞ :=
  Function.hittingAfter (fun t : ℝ≥0 ↦ (ω₁ t, ω₂ t)) (Set.diagonal S) (0 : ℝ≥0)

/-- Definitional equality for `ProbabilityTheory.meetingTime`. -/
theorem meetingTime_def {S : Type*} [TopologicalSpace S] (ω₁ ω₂ : C(ℝ≥0, S)) :
    meetingTime ω₁ ω₂ =
      Function.hittingAfter (fun t : ℝ≥0 ↦ (ω₁ t, ω₂ t)) (Set.diagonal S) (0 : ℝ≥0) := rfl

/-- Switched continuous path on a Hausdorff space `S`: follows `ω₂` strictly before
`meetingTime ω₁ ω₂` and switches to `ω₁` at and after `meetingTime ω₁ ω₂`. -/
noncomputable def switchedPath {S : Type*} [TopologicalSpace S] [T2Space S]
    (ω₁ ω₂ : C(ℝ≥0, S)) : C(ℝ≥0, S) :=
  ⟨fun t ↦ if (t : ℝ≥0∞) < meetingTime ω₁ ω₂ then ω₂ t else ω₁ t, by
    have hdiag : IsClosed (Set.diagonal S) := isClosed_diagonal
    cases hτ : meetingTime ω₁ ω₂ with
    | top =>
      simpa only [ENNReal.coe_lt_top, ↓reduceIte] using ω₂.continuous
    | coe t₀ =>
      have heq_t0 : ω₁ t₀ = ω₂ t₀ := by
        let ωp : C(ℝ≥0, S × S) := (ContinuousMap.prodHomeomorph' ℝ≥0 S S).symm (ω₁, ω₂)
        have hfin : Function.hittingAfter (ωp : ℝ≥0 → S × S) (Set.diagonal S) (0 : ℝ≥0) ≠ ⊤ := by
          change meetingTime ω₁ ω₂ ≠ ⊤
          rw [hτ]; exact ENNReal.coe_ne_top
        have hmem := eval_hittingAfter_mem_continuousMap hdiag hfin
        change (ω₁ (meetingTime ω₁ ω₂).toNNReal, ω₂ (meetingTime ω₁ ω₂).toNNReal) ∈
          Set.diagonal S at hmem
        simpa [hτ] using hmem
      refine continuous_if (fun t ht ↦ ?_) ω₂.continuous.continuousOn ω₁.continuous.continuousOn
      have hset : {t : ℝ≥0 | (t : ℝ≥0∞) < (t₀ : ℝ≥0∞)} = Iio t₀ := by ext r; simp
      rw [hset] at ht
      have hcl : t ≤ t₀ :=
        closure_minimal (Iio_subset_Iic_self (a := t₀)) (isClosed_Iic (a := t₀)) ht.1
      have hnot : ¬ t < t₀ := fun hlt ↦ ht.2 ((isOpen_Iio (a := t₀)).interior_eq.symm ▸ hlt)
      rw [le_antisymm hcl (le_of_not_gt hnot), heq_t0]⟩

/-- Definitional equality for `ProbabilityTheory.switchedPath`. -/
theorem switchedPath_def {S : Type*} [TopologicalSpace S] [T2Space S] (ω₁ ω₂ : C(ℝ≥0, S)) :
    switchedPath ω₁ ω₂ =
      ⟨fun t ↦ if (t : ℝ≥0∞) < meetingTime ω₁ ω₂ then ω₂ t else ω₁ t,
        (switchedPath ω₁ ω₂).continuous⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.switchedPath`. -/
@[simp, grind =]
theorem switchedPath_apply {S : Type*} [TopologicalSpace S] [T2Space S]
    (ω₁ ω₂ : C(ℝ≥0, S)) (t : ℝ≥0) :
    switchedPath ω₁ ω₂ t = if (t : ℝ≥0∞) < meetingTime ω₁ ω₂ then ω₂ t else ω₁ t := rfl

/-- On a second-countable regular Hausdorff Borel space `S`, the uncurried path-switching map
`(ω₁, ω₂) ↦ switchedPath ω₁ ω₂` is Borel measurable from `C(ℝ≥0, S) × C(ℝ≥0, S)` to
`C(ℝ≥0, S)`. -/
theorem measurable_uncurry_switchedPath {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [RegularSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable (Function.uncurry (switchedPath (S := S))) := by
  have hdiag : IsClosed (Set.diagonal S) := isClosed_diagonal
  have hmeet_meas : Measurable (fun p : C(ℝ≥0, S) × C(ℝ≥0, S) ↦ meetingTime p.1 p.2) :=
    (measurable_hittingAfter_continuousMap hdiag).comp
      (ContinuousMap.prodHomeomorph' ℝ≥0 S S).symm.continuous.measurable
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  exact Measurable.ite (measurableSet_lt measurable_const hmeet_meas)
    ((ContinuousMap.measurable_eval t).comp measurable_snd)
    ((ContinuousMap.measurable_eval t).comp measurable_fst)

private lemma prodPathLaw_swap_integral {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsMarkovPathLawFamily P)
    (y : S) {F : C(ℝ≥0, S × S) → ℝ} (hF : Measurable F) :
    ∫ ω', F (⟨fun t ↦ ((ω' t).2, (ω' t).1),
      (continuous_snd.comp ω'.continuous).prodMk (continuous_fst.comp ω'.continuous)⟩)
      ∂prodPathLaw P P (y, y) = ∫ ω', F ω' ∂prodPathLaw P P (y, y) := by
  have := hP.isProbabilityMeasure y
  let e := (ContinuousMap.prodHomeomorph' ℝ≥0 S S).symm
  let sw : C(ℝ≥0, S × S) → C(ℝ≥0, S × S) := fun ω' ↦
    ⟨fun t ↦ ((ω' t).2, (ω' t).1),
      (continuous_snd.comp ω'.continuous).prodMk (continuous_fst.comp ω'.continuous)⟩
  have hsw_cont : Continuous sw := ContinuousMap.continuous_of_continuous_uncurry _
    ((continuous_snd.comp continuous_eval).prodMk (continuous_fst.comp continuous_eval))
  have hpm : Measurable e := e.continuous.measurable
  have hmap_eq : (prodPathLaw P P (y, y)).map sw = prodPathLaw P P (y, y) := by
    rw [prodPathLaw_def, Measure.map_map hsw_cont.measurable hpm]
    have hcomp : sw ∘ e = e ∘ Prod.swap := by ext p t <;> rfl
    rw [hcomp, ← Measure.map_map hpm measurable_swap, Measure.prod_swap]
  rw [← integral_map hsw_cont.measurable.aemeasurable hF.aestronglyMeasurable, hmap_eq]

private noncomputable def regionBump {I : Finset ℝ≥0} (J : Finset I) (m : ℕ) (s : ℝ≥0) : ℝ :=
  ∏ i : I, if i ∈ J then 1 - bumpLe m i s else bumpLe m i s

private lemma continuous_regionBump {I : Finset ℝ≥0} (J : Finset I) (m : ℕ) :
    Continuous (regionBump J m) :=
  continuous_finsetProd _ fun i _ ↦ by
    by_cases hi : i ∈ J
    · have hc : Continuous (fun s : ℝ≥0 ↦ (1 : ℝ) - bumpLe m i s) :=
        continuous_const.sub (continuous_bumpLe m i)
      simpa only [hi, ↓reduceIte] using hc
    · simpa only [hi, ↓reduceIte] using continuous_bumpLe m i

private lemma abs_regionBump_le_one {I : Finset ℝ≥0} (J : Finset I) (m : ℕ) (s : ℝ≥0) :
    |regionBump J m s| ≤ 1 := by
  have h0 (i : I) : 0 ≤ if i ∈ J then 1 - bumpLe m i s else bumpLe m i s := by
    by_cases hi : i ∈ J <;> simp only [hi, ↓reduceIte] <;> linarith [bumpLe_mem_Icc m i s]
  rw [regionBump, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ h0 i)]
  exact Finset.prod_le_one₀ (fun i _ ↦ h0 i) fun i _ ↦ by
    by_cases hi : i ∈ J <;> simp only [hi, ↓reduceIte] <;> linarith [bumpLe_mem_Icc m i s]

private lemma tendsto_regionBump {I : Finset ℝ≥0} (J : Finset I) (s : ℝ≥0) :
    Tendsto (fun m ↦ regionBump J m s) atTop
      (𝓝 (if ∀ i : I, (i : ℝ≥0) < s ↔ i ∈ J then (1 : ℝ) else 0)) := by
  have hfac (i : I) : Tendsto (fun m ↦ if i ∈ J then 1 - bumpLe m i s else bumpLe m i s) atTop
      (𝓝 (if ((i : ℝ≥0) < s ↔ i ∈ J) then (1 : ℝ) else 0)) := by
    by_cases hi : i ∈ J
    · have heq : (1 : ℝ) - (if s ≤ (i : ℝ≥0) then (1 : ℝ) else 0) =
          if ((i : ℝ≥0) < s ↔ i ∈ J) then (1 : ℝ) else 0 := by
        by_cases hle : s ≤ (i : ℝ≥0) <;> simp [hi, hle, not_lt_of_ge, lt_of_not_ge]
      simpa only [hi, ↓reduceIte, heq] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_bumpLe (i : ℝ≥0) s)
    · have heq : (if s ≤ (i : ℝ≥0) then (1 : ℝ) else 0) =
          if ((i : ℝ≥0) < s ↔ i ∈ J) then (1 : ℝ) else 0 := by
        by_cases hle : s ≤ (i : ℝ≥0) <;> simp [hi, hle, not_lt_of_ge, lt_of_not_ge]
      simpa only [hi, ↓reduceIte, heq] using tendsto_bumpLe (i : ℝ≥0) s
  have hval : (∏ i : I, if ((i : ℝ≥0) < s ↔ i ∈ J) then (1 : ℝ) else 0) =
      if ∀ i : I, (i : ℝ≥0) < s ↔ i ∈ J then (1 : ℝ) else 0 := by
    by_cases hall : ∀ i : I, (i : ℝ≥0) < s ↔ i ∈ J
    · simp [hall]
    · simp only [hall, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simpa only [regionBump, hval] using tendsto_finsetProd (Finset.univ : Finset I) fun i _ ↦ hfac i

private lemma measurableSet_hittingTime_region {S : Type*} [TopologicalSpace S]
    [T2Space S] (I : Finset ℝ≥0) (J : Finset I) :
    let τ : C(ℝ≥0, S × S) → ℝ≥0∞ :=
      fun ω ↦ Function.hittingAfter (ω : ℝ≥0 → S × S) (Set.diagonal S) (0 : ℝ≥0)
    MeasurableSet ({ω | τ ω ≠ ⊤} ∩ {ω | ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J}) := by
  intro τ
  have hτ : Measurable τ := measurable_hittingAfter_continuousMap isClosed_diagonal
  have hτN : Measurable (fun ω ↦ (τ ω).toNNReal) := ENNReal.measurable_toNNReal.comp hτ
  refine ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage hτ).compl.inter ?_
  have heq : {ω : C(ℝ≥0, S × S) | ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J} =
      ⋂ i : I, if i ∈ J then {ω | (i : ℝ≥0) < (τ ω).toNNReal}
        else {ω | (i : ℝ≥0) < (τ ω).toNNReal}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    exact forall_congr' fun i ↦ by by_cases hi : i ∈ J <;> simp [hi]
  rw [heq]; refine MeasurableSet.iInter fun i ↦ ?_
  by_cases hi : i ∈ J
  · simpa only [hi, ↓reduceIte] using measurableSet_lt measurable_const hτN
  · simpa only [hi, ↓reduceIte] using (measurableSet_lt measurable_const hτN).compl

private lemma map_switchedPath_finset_region_eq {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsFellerPathLawFamily P) (x₁ x₂ : S)
    (I : Finset ℝ≥0) (φ : (I → S) →ᵇ ℝ) (J : Finset I) :
    let τ : C(ℝ≥0, S × S) → ℝ≥0∞ :=
      fun ω ↦ Function.hittingAfter (ω : ℝ≥0 → S × S) (Set.diagonal S) (0 : ℝ≥0)
    let EJ : Set C(ℝ≥0, S × S) := {ω | τ ω ≠ ⊤} ∩ {ω | ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J}
    let e := ContinuousMap.prodHomeomorph' ℝ≥0 S S
    ∫ ω in EJ, φ (ContinuousMap.evalFinset I (switchedPath (e ω).1 (e ω).2))
        ∂prodPathLaw P P (x₁, x₂) =
      ∫ ω in EJ, φ (ContinuousMap.evalFinset I (e ω).2)
        ∂prodPathLaw P P (x₁, x₂) := by
  classical
  intro τ EJ e
  have hΔ : IsClosed (Set.diagonal S) := isClosed_diagonal
  have hQ : IsFellerPathLawFamily (prodPathLaw P P) := hP.prod hP
  have := hQ.isProbabilityMeasure (x₁, x₂)
  let E : Set C(ℝ≥0, S × S) := {ω | τ ω ≠ ⊤}
  have hτ_meas : Measurable τ := measurable_hittingAfter_continuousMap hΔ
  have hE_meas : MeasurableSet E := ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage hτ_meas).compl
  have hτN_meas : Measurable (fun ω ↦ (τ ω).toNNReal) := ENNReal.measurable_toNNReal.comp hτ_meas
  let Φ₁ (p : ℝ≥0 × C(ℝ≥0, S × S) × C(ℝ≥0, S × S)) : ℝ :=
    φ (fun i : I ↦ if i ∈ J then (p.2.1 i).2 else (p.2.2 ((i : ℝ≥0) - p.1)).1)
  let Φ₂ (p : ℝ≥0 × C(ℝ≥0, S × S) × C(ℝ≥0, S × S)) : ℝ :=
    φ (fun i : I ↦ if i ∈ J then (p.2.1 i).2 else (p.2.2 ((i : ℝ≥0) - p.1)).2)
  have hΦ₁_cont : Continuous Φ₁ := φ.continuous.comp (continuous_pi fun i ↦ by
    by_cases hi : i ∈ J <;> simp only [hi, ↓reduceIte]
    · exact continuous_snd.comp ((continuous_eval_const (i : ℝ≥0)).comp continuous_snd.fst)
    · exact continuous_fst.comp (continuous_eval.comp
        (continuous_snd.snd.prodMk (continuous_const.sub continuous_fst))))
  have hΦ₂_cont : Continuous Φ₂ := φ.continuous.comp (continuous_pi fun i ↦ by
    by_cases hi : i ∈ J <;> simp only [hi, ↓reduceIte]
    · exact continuous_snd.comp ((continuous_eval_const (i : ℝ≥0)).comp continuous_snd.fst)
    · exact continuous_snd.comp (continuous_eval.comp
        (continuous_snd.snd.prodMk (continuous_const.sub continuous_fst))))
  have hΦ₁_bdd (p : ℝ≥0 × C(ℝ≥0, S × S) × C(ℝ≥0, S × S)) : |Φ₁ p| ≤ ‖φ‖ :=
    (Real.norm_eq_abs _).symm.trans_le (φ.norm_coe_le_norm _)
  have hΦ₂_bdd (p : ℝ≥0 × C(ℝ≥0, S × S) × C(ℝ≥0, S × S)) : |Φ₂ p| ≤ ‖φ‖ :=
    (Real.norm_eq_abs _).symm.trans_le (φ.norm_coe_le_norm _)
  let g₁ (ω : C(ℝ≥0, S × S)) : ℝ :=
    Φ₁ ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, pathShift (τ ω).toNNReal ω)
  let g₂ (ω : C(ℝ≥0, S × S)) : ℝ :=
    Φ₂ ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, pathShift (τ ω).toNNReal ω)
  have hsm_eq (m : ℕ) :
      ∫ ω in E, regionBump J m (τ ω).toNNReal * g₁ ω ∂prodPathLaw P P (x₁, x₂) =
        ∫ ω in E, regionBump J m (τ ω).toNNReal * g₂ ω ∂prodPathLaw P P (x₁, x₂) := by
    let Ψ₁ (p : ℝ≥0 × C(ℝ≥0, S × S) × C(ℝ≥0, S × S)) : ℝ := regionBump J m p.1 * Φ₁ p
    let Ψ₂ (p : ℝ≥0 × C(ℝ≥0, S × S) × C(ℝ≥0, S × S)) : ℝ := regionBump J m p.1 * Φ₂ p
    have h1 := strongMarkov_hittingAfter_integral_joint_continuous hQ hΔ (x₁, x₂)
      (Φ := Ψ₁) (((continuous_regionBump J m).comp continuous_fst).mul hΦ₁_cont)
      (fun p ↦ by
        simpa only [one_mul] using abs_mul_le_mul (abs_regionBump_le_one J m p.1) (hΦ₁_bdd p))
    have h2 := strongMarkov_hittingAfter_integral_joint_continuous hQ hΔ (x₁, x₂)
      (Φ := Ψ₂) (((continuous_regionBump J m).comp continuous_fst).mul hΦ₂_cont)
      (fun p ↦ by
        simpa only [one_mul] using abs_mul_le_mul (abs_regionBump_le_one J m p.1) (hΦ₂_bdd p))
    have hE_eq : E = {ω : C(ℝ≥0, S × S) |
        Function.hittingAfter (ω : ℝ≥0 → S × S) (Set.diagonal S) (0 : ℝ≥0) ≠ ⊤} := rfl
    change ∫ ω in E, Ψ₁ (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S × S)
          (Set.diagonal S) (0 : ℝ≥0)),
        pathStop (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S × S)
          (Set.diagonal S) (0 : ℝ≥0))) ω,
        pathShift (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S × S)
          (Set.diagonal S) (0 : ℝ≥0))) ω) ∂prodPathLaw P P (x₁, x₂) =
      ∫ ω in E, Ψ₂ (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S × S)
          (Set.diagonal S) (0 : ℝ≥0)),
        pathStop (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S × S)
          (Set.diagonal S) (0 : ℝ≥0))) ω,
        pathShift (ENNReal.toNNReal (Function.hittingAfter (ω : ℝ≥0 → S × S)
          (Set.diagonal S) (0 : ℝ≥0))) ω) ∂prodPathLaw P P (x₁, x₂)
    rw [hE_eq, h1, h2]
    refine setIntegral_congr_fun (hE_eq ▸ hE_meas) fun ω hω ↦ ?_
    change ∫ ω', Ψ₁ ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, ω')
        ∂prodPathLaw P P (ω (τ ω).toNNReal) =
      ∫ ω', Ψ₂ ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, ω')
        ∂prodPathLaw P P (ω (τ ω).toNNReal)
    have hpair_eq : ω (τ ω).toNNReal = ((ω (τ ω).toNNReal).1, (ω (τ ω).toNNReal).1) :=
      Prod.ext rfl (eval_hittingAfter_mem_continuousMap hΔ hω).symm
    dsimp only [Ψ₁, Ψ₂]; rw [integral_const_mul, integral_const_mul]; congr 1; rw [hpair_eq]
    have hF_meas : Measurable (fun ω' : C(ℝ≥0, S × S) ↦
        Φ₂ ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, ω')) :=
      hΦ₂_cont.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    simpa only [Φ₁, Φ₂, ContinuousMap.coe_mk] using
      prodPathLaw_swap_integral hP.1 (ω (τ ω).toNNReal).1 hF_meas
  have htriple_meas : Measurable (fun ω : C(ℝ≥0, S × S) ↦
      ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, pathShift (τ ω).toNNReal ω)) :=
    hτN_meas.prodMk ((measurable_uncurry_pathStop.comp (hτN_meas.prodMk measurable_id)).prodMk
      (measurable_uncurry_pathShift.comp (hτN_meas.prodMk measurable_id)))
  have hdct {Φ : ℝ≥0 × C(ℝ≥0, S × S) × C(ℝ≥0, S × S) → ℝ} (hΦc : Continuous Φ)
      (hΦb : ∀ p, |Φ p| ≤ ‖φ‖) :
      Tendsto (fun m ↦ ∫ ω in E, regionBump J m (τ ω).toNNReal *
          Φ ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, pathShift (τ ω).toNNReal ω)
          ∂prodPathLaw P P (x₁, x₂)) atTop
        (𝓝 (∫ ω in E, (if ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J then (1 : ℝ) else 0) *
          Φ ((τ ω).toNNReal, pathStop (τ ω).toNNReal ω, pathShift (τ ω).toNNReal ω)
          ∂prodPathLaw P P (x₁, x₂))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun m ↦ (((continuous_regionBump J m).measurable.comp hτN_meas).mul
        (hΦc.measurable.comp htriple_meas)).aestronglyMeasurable)
      (integrable_const _)
      (fun m ↦ .of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
        (by simpa only [one_mul] using abs_mul_le_mul (abs_regionBump_le_one J m _) (hΦb _)))
      (.of_forall fun ω ↦ (tendsto_regionBump J (τ ω).toNNReal).mul tendsto_const_nhds)
  have hlim_eq :
      ∫ ω in E, (if ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J then (1 : ℝ) else 0) * g₁ ω
          ∂prodPathLaw P P (x₁, x₂) =
        ∫ ω in E, (if ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J then (1 : ℝ) else 0) * g₂ ω
          ∂prodPathLaw P P (x₁, x₂) :=
    tendsto_nhds_unique (by
      have h1 : Tendsto (fun m ↦ ∫ ω in E, regionBump J m (τ ω).toNNReal * g₁ ω
            ∂prodPathLaw P P (x₁, x₂))
          atTop (𝓝 (∫ ω in E, (if ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J then (1 : ℝ) else 0) *
            g₁ ω ∂prodPathLaw P P (x₁, x₂))) := hdct hΦ₁_cont hΦ₁_bdd
      simpa only [hsm_eq] using h1) (hdct hΦ₂_cont hΦ₂_bdd)
  have hred (f g : C(ℝ≥0, S × S) → ℝ) (hfg : ∀ ω ∈ EJ, f ω = g ω) :
      ∫ ω in E, (if ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J then (1 : ℝ) else 0) *
          g ω ∂prodPathLaw P P (x₁, x₂) = ∫ ω in EJ, f ω ∂prodPathLaw P P (x₁, x₂) := by
    rw [← integral_indicator hE_meas, ← integral_indicator (measurableSet_hittingTime_region I J)]
    congr 1; ext ω; by_cases hωE : ω ∈ E
    · by_cases hJ : ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J
      · have hωJ : ω ∈ EJ := ⟨hωE, hJ⟩
        rw [indicator_of_mem hωE, indicator_of_mem hωJ, hfg ω hωJ]; split_ifs; rw [one_mul]
      · have hωJ : ω ∉ EJ := fun h ↦ hJ h.2
        rw [indicator_of_mem hωE, indicator_of_notMem hωJ]; split_ifs; rw [zero_mul]
    · have hωJ : ω ∉ EJ := fun h ↦ hωE h.1
      rw [indicator_of_notMem hωE, indicator_of_notMem hωJ]
  rw [← hred _ g₁ (fun ω ⟨hfin, hJ⟩ ↦ by
      dsimp only [g₁, Φ₁]; congr 1; ext i
      have hmt : meetingTime (e ω).1 (e ω).2 = τ ω := rfl
      rw [ContinuousMap.evalFinset_apply, switchedPath_apply, hmt]
      by_cases hi : i ∈ J
      · have hlt : (i : ℝ≥0) < (τ ω).toNNReal := (hJ i).mpr hi
        have hltE : ((i : ℝ≥0) : ℝ≥0∞) < τ ω := by
          rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_lt_coe.mpr hlt
        simp [hi, hltE, min_eq_left hlt.le, e]
      · have hge : (τ ω).toNNReal ≤ (i : ℝ≥0) := le_of_not_gt (mt (hJ i).mp hi)
        have hnotE : ¬ ((i : ℝ≥0) : ℝ≥0∞) < τ ω := by
          rw [← ENNReal.coe_toNNReal hfin]; exact not_lt_of_ge (ENNReal.coe_le_coe.mpr hge)
        simp [hi, hnotE, tsub_add_cancel_of_le hge, e]),
    ← hred _ g₂ (fun ω ⟨_, hJ⟩ ↦ by
      dsimp only [g₂, Φ₂]; congr 1; ext i; rw [ContinuousMap.evalFinset_apply]
      by_cases hi : i ∈ J
      · simp [hi, min_eq_left ((hJ i).mpr hi).le, e]
      · simp [hi, tsub_add_cancel_of_le (le_of_not_gt (mt (hJ i).mp hi)), e])]
  exact hlim_eq

/-- **Diagonal path-switching law preservation**: for a Feller path-law family `P` on a
second-countable metrizable Borel space `S`, pushing `(P x₁).prod (P x₂)` forward along
`Function.uncurry switchedPath` recovers `P x₂`. -/
theorem IsFellerPathLawFamily.map_switchedPath_eq {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : S → Measure C(ℝ≥0, S)} (hP : IsFellerPathLawFamily P) (x₁ x₂ : S) :
    ((P x₁).prod (P x₂)).map (Function.uncurry switchedPath) = P x₂ := by
  classical
  have := hP.isProbabilityMeasure x₁; have := hP.isProbabilityMeasure x₂
  have hsw_meas : Measurable (Function.uncurry (switchedPath (S := S))) :=
    measurable_uncurry_switchedPath
  have : IsProbabilityMeasure (((P x₁).prod (P x₂)).map (Function.uncurry switchedPath)) :=
    ⟨by rw [Measure.map_apply hsw_meas .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  have : IsProbabilityMeasure
      ((((P x₁).prod (P x₂)).map (Function.uncurry switchedPath)).map
        (ContinuousMap.evalFinset I)) :=
    ⟨by rw [Measure.map_apply (ContinuousMap.measurable_evalFinset I) .univ, preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure ((P x₂).map (ContinuousMap.evalFinset I)) :=
    ⟨by rw [Measure.map_apply (ContinuousMap.measurable_evalFinset I) .univ, preimage_univ,
      measure_univ]⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  let h : C(ℝ≥0, S) → ℝ := fun ω ↦ φ (ContinuousMap.evalFinset I ω)
  have hh_cont : Continuous h := φ.continuous.comp (ContinuousMap.continuous_evalFinset I)
  have hh_bdd (ω : C(ℝ≥0, S)) : |h ω| ≤ ‖φ‖ :=
    (Real.norm_eq_abs _).symm.trans_le (φ.norm_coe_le_norm _)
  rw [integral_map (ContinuousMap.measurable_evalFinset I).aemeasurable
      φ.continuous.measurable.aestronglyMeasurable,
    integral_map hsw_meas.aemeasurable hh_cont.measurable.aestronglyMeasurable,
    integral_map (ContinuousMap.measurable_evalFinset I).aemeasurable
      φ.continuous.measurable.aestronglyMeasurable]
  change ∫ p, h (switchedPath p.1 p.2) ∂((P x₁).prod (P x₂)) = ∫ ω, h ω ∂P x₂
  rw [show ∫ ω, h ω ∂P x₂ = ∫ p, h p.2 ∂((P x₁).prod (P x₂)) from by
    rw [← integral_map measurable_snd.aemeasurable hh_cont.measurable.aestronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]]
  let τ : C(ℝ≥0, S × S) → ℝ≥0∞ :=
    fun ω ↦ Function.hittingAfter (ω : ℝ≥0 → S × S) (Set.diagonal S) (0 : ℝ≥0)
  let E : Set C(ℝ≥0, S × S) := {ω | τ ω ≠ ⊤}
  have hE_meas : MeasurableSet E :=
    ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
      (measurable_hittingAfter_continuousMap isClosed_diagonal)).compl
  have := (hP.prod hP).isProbabilityMeasure (x₁, x₂)
  let e := ContinuousMap.prodHomeomorph' ℝ≥0 S S
  have hpm : Measurable e.symm := e.symm.continuous.measurable
  let f₁ (ω : C(ℝ≥0, S × S)) : ℝ := h (switchedPath (e ω).1 (e ω).2)
  let f₂ (ω : C(ℝ≥0, S × S)) : ℝ := h (e ω).2
  have hf₁_meas : Measurable f₁ := hh_cont.measurable.comp (hsw_meas.comp e.continuous.measurable)
  have hf₂_meas : Measurable f₂ :=
    hh_cont.measurable.comp (measurable_snd.comp e.continuous.measurable)
  have htoQ₁ : ∫ p, h (switchedPath p.1 p.2) ∂((P x₁).prod (P x₂)) =
      ∫ ω, f₁ ω ∂prodPathLaw P P (x₁, x₂) := by
    rw [prodPathLaw_def, integral_map hpm.aemeasurable hf₁_meas.aestronglyMeasurable]; congr 1
  have htoQ₂ : ∫ p, h p.2 ∂((P x₁).prod (P x₂)) = ∫ ω, f₂ ω ∂prodPathLaw P P (x₁, x₂) := by
    rw [prodPathLaw_def, integral_map hpm.aemeasurable hf₂_meas.aestronglyMeasurable]; congr 1
  rw [htoQ₁, htoQ₂,
    ← integral_add_compl hE_meas (integrable_of_abs_le hf₁_meas fun _ ↦ hh_bdd _),
    ← integral_add_compl hE_meas (integrable_of_abs_le hf₂_meas fun _ ↦ hh_bdd _)]
  have hcompl : ∫ ω in Eᶜ, f₁ ω ∂prodPathLaw P P (x₁, x₂) =
      ∫ ω in Eᶜ, f₂ ω ∂prodPathLaw P P (x₁, x₂) := by
    refine setIntegral_congr_fun hE_meas.compl fun ω hω ↦ ?_
    have hsw : switchedPath (e ω).1 (e ω).2 = (e ω).2 := by
      ext t
      have hmt : meetingTime (e ω).1 (e ω).2 = ⊤ := not_ne_iff.mp hω
      rw [switchedPath_apply, hmt]; simp only [ENNReal.coe_lt_top, ↓reduceIte]
    dsimp only [f₁, f₂]; rw [hsw]
  rw [hcompl]; congr 1
  let EJ (J : Finset I) : Set C(ℝ≥0, S × S) :=
    E ∩ {ω | ∀ i : I, (i : ℝ≥0) < (τ ω).toNNReal ↔ i ∈ J}
  have hEJ_disj : Pairwise (Function.onFun Disjoint EJ) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (by ext i; rw [← h₁.2 i, h₂.2 i])
  have hE_union : E = ⋃ J ∈ (Finset.univ : Finset (Finset I)), EJ J := by
    ext ω; simp only [EJ, Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hω ↦ ⟨Finset.univ.filter (fun i : I ↦ (i : ℝ≥0) < (τ ω).toNNReal),
      hω, fun _ ↦ by simp⟩, fun ⟨_, hω, _⟩ ↦ hω⟩
  rw [hE_union,
    integral_biUnion_finset Finset.univ (fun J _ ↦ measurableSet_hittingTime_region I J)
      (fun _ _ _ _ hne ↦ hEJ_disj hne)
      (fun _ _ ↦ (integrable_of_abs_le hf₁_meas fun _ ↦ hh_bdd _).integrableOn),
    integral_biUnion_finset Finset.univ (fun J _ ↦ measurableSet_hittingTime_region I J)
      (fun _ _ _ _ hne ↦ hEJ_disj hne)
      (fun _ _ ↦ (integrable_of_abs_le hf₂_meas fun _ ↦ hh_bdd _).integrableOn)]
  exact Finset.sum_congr rfl fun J _ ↦ map_switchedPath_finset_region_eq hP x₁ x₂ I φ J

/-- **Order dominance of diagonal switched paths on `ℝ`**: if `ω₁ 0 < ω₂ 0`, then
`ω₁ t ≤ switchedPath ω₁ ω₂ t` for every `t : ℝ≥0`. -/
theorem le_switchedPath_of_lt {ω₁ ω₂ : C(ℝ≥0, ℝ)} (h0 : ω₁ 0 < ω₂ 0) (t : ℝ≥0) :
    ω₁ t ≤ switchedPath ω₁ ω₂ t := by
  rw [switchedPath_apply]
  split_ifs with hlt
  · by_contra hgt; push Not at hgt
    obtain ⟨s, ⟨_, hst⟩, hs0⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t)
      (ω₁.continuous.sub ω₂.continuous).continuousOn
      ⟨show ω₁ 0 - ω₂ 0 ≤ 0 by linarith, show (0 : ℝ) ≤ ω₁ t - ω₂ t by linarith⟩
    have hle : meetingTime ω₁ ω₂ ≤ (s : ℝ≥0∞) :=
      Function.hittingAfter_le_of_mem (t := s) zero_le (sub_eq_zero.mp hs0)
    exact not_lt_of_ge (hle.trans (ENNReal.coe_le_coe.mpr hst)) hlt
  · exact le_rfl

end DiagonalPathSwitching

/-! ### Positive and negative witnesses on `ℝ` -/

section FellerWitnesses

/-- The translated standard Wiener path law family `wienerPathLaw` on `ℝ` is a Feller path law
family. -/
theorem isFellerPathLawFamily_wienerPathLaw : IsFellerPathLawFamily wienerPathLaw := by
  refine ⟨isMarkovPathLawFamily_wienerPathLaw, fun f ↦ ?_⟩
  have hc : Continuous (ContinuousMap.const ℝ≥0 : ℝ → C(ℝ≥0, ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  have htr : Continuous (fun p : ℝ × C(ℝ≥0, ℝ) ↦ ContinuousMap.const ℝ≥0 p.1 + p.2) :=
    (hc.comp continuous_fst).add continuous_snd
  have heq : (fun x : ℝ ↦ ∫ ω, f ω ∂wienerPathLaw x) =
      fun x ↦ ∫ ω, f (ContinuousMap.const ℝ≥0 x + ω) ∂canonicalWienerMeasure := by
    ext x
    rw [wienerPathLaw_def, integral_map (by fun_prop) f.continuous.measurable.aestronglyMeasurable]
  rw [heq, continuous_iff_continuousAt]; intro x₀
  exact continuousAt_of_dominated (bound := fun _ ↦ ‖f‖)
    (.of_forall fun x ↦
      (f.continuous.comp (htr.comp (.prodMk_right x))).measurable.aestronglyMeasurable)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _) (integrable_const _)
    (.of_forall fun ω ↦ (f.continuous.comp (htr.comp (.prodMk_left ω))).continuousAt)

/-- On any `T₁` Borel topological space `S`, the deterministic constant-path law family
`constPathLaw` is a Feller path law family. -/
theorem isFellerPathLawFamily_constPathLaw {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [T1Space S] : IsFellerPathLawFamily (constPathLaw (S := S)) := by
  refine ⟨isMarkovPathLawFamily_constPathLaw, fun f ↦ ?_⟩
  have heq : (fun x : S ↦ ∫ ω, f ω ∂constPathLaw x) = fun x ↦ f (ContinuousMap.const ℝ≥0 x) := by
    ext x; rw [constPathLaw_def, integral_dirac' _ _ f.continuous.measurable.stronglyMeasurable]
  rw [heq]
  exact f.continuous.comp (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst)

/-- Negative witness on `ℝ`: there exists a Markov path law family `P : ℝ → Measure C(ℝ≥0, ℝ)`
that fails to be a Feller path law family. -/
theorem exists_not_isFellerPathLawFamily_real :
    ∃ P : ℝ → Measure C(ℝ≥0, ℝ), IsMarkovPathLawFamily P ∧ ¬ IsFellerPathLawFamily P := by
  classical
  let drift (x : ℝ) : C(ℝ≥0, ℝ) := ⟨fun t ↦ x + (t : ℝ), by fun_prop⟩
  let γ (x : ℝ) : C(ℝ≥0, ℝ) := if 0 ≤ x then drift x else ContinuousMap.const ℝ≥0 x
  let P : ℝ → Measure C(ℝ≥0, ℝ) := fun x ↦ Measure.dirac (γ x)
  have hP_meas : Measurable P := Measure.measurable_dirac.comp (Measurable.ite measurableSet_Ici
    (ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_fst.add (NNReal.continuous_coe.comp continuous_snd))).measurable
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst).measurable)
  have hMarkov : IsMarkovPathLawFamily P := by
    refine IsMarkovPathLawFamily.mk (fun _ ↦ inferInstance) (fun x ↦ ?_) hP_meas
      (fun s x G H _ _ hG hH _ _ ↦ ?_)
    · rw [ae_dirac_iff (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
      by_cases hx : 0 ≤ x <;> simp [γ, drift, hx]
    · have hsmL : StronglyMeasurable
          (fun ω : C(ℝ≥0, ℝ) ↦ G (pathStop s ω) * H (pathShift s ω)) :=
        ((hG.comp (measurable_pathStop s)).mul
          (hH.comp (measurable_pathShift s))).stronglyMeasurable
      let κ : Kernel ℝ C(ℝ≥0, ℝ) := ⟨P, hP_meas⟩
      have : IsMarkovKernel κ := ⟨fun x ↦ by dsimp [κ, P]; infer_instance⟩
      have hsmR : StronglyMeasurable
          (fun ω : C(ℝ≥0, ℝ) ↦ G (pathStop s ω) * ∫ ω', H ω' ∂P (ω s)) :=
        (hG.comp (measurable_pathStop s)).stronglyMeasurable.mul
          ((hH.stronglyMeasurable.integral_kernel (κ := κ)).comp_measurable
            (ContinuousMap.measurable_eval s))
      rw [integral_dirac' _ _ hsmL, integral_dirac' _ _ hsmR,
        integral_dirac' _ _ hH.stronglyMeasurable]
      congr 2; by_cases hx : 0 ≤ x
      · have hxs : 0 ≤ x + (s : ℝ) := add_nonneg hx (NNReal.coe_nonneg s)
        ext t; simp [γ, drift, hx, hxs]; ring
      · ext t; simp [γ, hx]
  refine ⟨P, hMarkov, fun hF ↦ ?_⟩
  let f : BoundedContinuousFunction C(ℝ≥0, ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ω : C(ℝ≥0, ℝ) ↦ max (-1) (min 1 (ω 1)))
      (continuous_const.max (continuous_const.min (continuous_eval_const (1 : ℝ≥0)))) 1
      fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcont := hF.2 f
  simp_rw [show ∀ x : ℝ, ∫ ω, f ω ∂P x = f (γ x) from fun x ↦
    integral_dirac' _ _ f.continuous.measurable.stronglyMeasurable] at hcont
  have h0 : f (γ 0) = 1 := by simp [f, γ, drift]
  have hneg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hlim1 : Tendsto (fun n : ℕ ↦ f (γ (-(1 / ((n : ℝ) + 1))))) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, h0] using hcont.continuousAt.tendsto.comp hneg
  have hlim0 : Tendsto (fun n : ℕ ↦ f (γ (-(1 / ((n : ℝ) + 1))))) atTop (𝓝 (0 : ℝ)) :=
    hneg.congr fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hlt0 : ¬ (0 : ℝ) ≤ -(1 / ((n : ℝ) + 1)) := by linarith
      change -(1 / ((n : ℝ) + 1)) = max (-1) (min 1 ((γ (-(1 / ((n : ℝ) + 1)))) 1))
      simp only [γ, hlt0, ↓reduceIte, ContinuousMap.const_apply]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end FellerWitnesses

end ProbabilityTheory
