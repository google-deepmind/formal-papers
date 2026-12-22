module

public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import PaperLib.Probability.SkorokhodSpace.HalfLine

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Half-Line Continuous-Path Convergence, Varying-Space Skorokhod Transfer, and the Duhamel Map

This module develops three reusable domain-agnostic path-space pillars on `[0, ∞)`:

1. **Half-line continuous-path Polish structure and compact-interval restriction criterion**
   (`ContinuousMap.instPolishSpaceOfLocallyCompact`, `ContinuousMap.restrictIccReal`,
   `MeasureTheory.isTightMeasureSet_continuousMap_nnreal_of_restrict_Icc`,
   `MeasureTheory.tendstoInDistribution_continuousMap_nnreal_iff_restrict_Icc`,
   `MeasureTheory.tendstoInDistribution_continuousMap_nnreal_of_restrict_Icc`,
   `MeasureTheory.tendstoInDistribution_continuousMap_nnreal_of_restrictIccReal`).
2. **Varying-space Skorokhod cutoff and continuous approximation transfer**
   (`ProbabilityTheory.SkorokhodSpace.stepPath`,
   `ProbabilityTheory.SkorokhodSpace.continuous_stepPath`,
   `ProbabilityTheory.SkorokhodSpace.measurable_stepPath`,
   `ProbabilityTheory.uniformThickeningVarying`,
   `ProbabilityTheory.stopContinuousMap`, `ProbabilityTheory.truncStepPath`,
   `ProbabilityTheory.skorokhodExitClosure`,
   `ProbabilityTheory.tendstoInDistribution_skorokhod_of_cutoff_approx_varying`,
   `ProbabilityTheory.tendstoInDistribution_skorokhod_of_continuous_approx_varying`).
3. **Continuous Ornstein–Uhlenbeck Duhamel pathwise map**
   (`ProbabilityTheory.ouDuhamelMap`, `ProbabilityTheory.continuous_ouDuhamelMap`,
   `ProbabilityTheory.abs_ouDuhamelMap_sub_le_of_le`,
   `ProbabilityTheory.ouDuhamelMap_eq_ornsteinUhlenbeckPathwise`,
   `ProbabilityTheory.ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise`,
   `ProbabilityTheory.eq_ouDuhamelMap_of_langevin_perturbation`).

## Main declarations

* `ContinuousMap.instPolishSpaceOfLocallyCompact`, `ContinuousMap.restrictIccReal`,
  `MeasureTheory.isTightMeasureSet_continuousMap_nnreal_of_restrict_Icc`,
  `MeasureTheory.tendstoInDistribution_continuousMap_nnreal_iff_restrict_Icc`,
  `MeasureTheory.tendstoInDistribution_continuousMap_nnreal_of_restrict_Icc`,
  `MeasureTheory.tendstoInDistribution_continuousMap_nnreal_of_restrictIccReal`.
* `ProbabilityTheory.SkorokhodSpace.stepPath`,
  `ProbabilityTheory.SkorokhodSpace.continuous_stepPath`,
  `ProbabilityTheory.SkorokhodSpace.measurable_stepPath`,
  `ProbabilityTheory.uniformThickeningVarying`,
  `ProbabilityTheory.stopContinuousMap`, `ProbabilityTheory.truncStepPath`,
  `ProbabilityTheory.skorokhodExitClosure`,
  `ProbabilityTheory.tendstoInDistribution_skorokhod_of_cutoff_approx_varying`,
  `ProbabilityTheory.tendstoInDistribution_skorokhod_of_continuous_approx_varying`.
* `ProbabilityTheory.ouDuhamelMap`, `ProbabilityTheory.continuous_ouDuhamelMap`,
  `ProbabilityTheory.abs_ouDuhamelMap_sub_le_of_le`,
  `ProbabilityTheory.ouDuhamelMap_eq_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise`,
  `ProbabilityTheory.eq_ouDuhamelMap_of_langevin_perturbation`,
  `ProbabilityTheory.exists_ouDuhamelMap_witness`.

## References

* Nayef Shkeir, Tobias Grafke, *Optimal scaling and curvature correction for constrained MCMC on
  spheres*, arXiv:2610.17946 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology

/-! ### Polish structure and compact-interval restriction convergence on `C(ℝ≥0, E)` -/

namespace ContinuousMap

/-- When `T` is second-countable, locally compact, and σ-compact and `E` is Polish, `C(T, E)` with
the compact-open topology is a Polish space. -/
instance instPolishSpaceOfLocallyCompact {T E : Type*}
    [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T] [SigmaCompactSpace T]
    [TopologicalSpace E] [PolishSpace E] : PolishSpace C(T, E) := by
  let := upgradeIsCompletelyMetrizable E
  have : CompleteSpace C(T, E) := inferInstance
  have : MetrizableSpace C(T, E) := inferInstance
  let := UniformSpace.metricSpace C(T, E)
  infer_instance

/-- Restrict a half-line continuous path `γ : C(ℝ≥0, E)` to `Set.Icc (0 : ℝ) N`. -/
def restrictIccReal {E : Type*} [TopologicalSpace E] (N : ℕ) (γ : C(ℝ≥0, E)) :
    C(Set.Icc (0 : ℝ) (N : ℝ), E) :=
  ⟨fun t ↦ γ ⟨t.val, t.property.1⟩, γ.continuous.comp
      (Continuous.nonnegMk continuous_subtypeVal _)⟩

/-- Definitional expansion of `ContinuousMap.restrictIccReal`. -/
theorem restrictIccReal_def {E : Type*} [TopologicalSpace E] (N : ℕ) (γ : C(ℝ≥0, E)) :
    restrictIccReal N γ =
      ⟨fun t ↦ γ ⟨t.val, t.property.1⟩,
        γ.continuous.comp (Continuous.nonnegMk continuous_subtypeVal _)⟩ := rfl

/-- Pointwise evaluation of `ContinuousMap.restrictIccReal`. -/
@[simp, grind =]
theorem restrictIccReal_apply {E : Type*} [TopologicalSpace E] (N : ℕ) (γ : C(ℝ≥0, E))
    (t : Set.Icc (0 : ℝ) (N : ℝ)) : restrictIccReal N γ t = γ ⟨t.val, t.property.1⟩ := rfl

/-- Continuity of `ContinuousMap.restrictIccReal N` in the compact-open topology. -/
@[fun_prop]
theorem continuous_restrictIccReal {E : Type*} [TopologicalSpace E] (N : ℕ) :
    Continuous (restrictIccReal (E := E) N) :=
  continuous_of_continuous_uncurry _ <|
    continuous_eval.comp (continuous_fst.prodMk
      (Continuous.nonnegMk (continuous_subtypeVal.comp continuous_snd) _))

/-- Homeomorphism between `C(Set.Icc (0 : ℝ≥0) N, E)` and `C(Set.Icc (0 : ℝ) N, E)`. -/
def homeomorphIccNNRealReal {E : Type*} [TopologicalSpace E] (N : ℕ) :
    C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E) ≃ₜ C(Set.Icc (0 : ℝ) (N : ℝ), E) :=
  let toIcc : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), Set.Icc (0 : ℝ) (N : ℝ)) :=
    ⟨fun t ↦ ⟨(t.val : ℝ), t.val.val_nonneg, t.property.2⟩,
      Continuous.subtype_mk (NNReal.continuous_coe.comp continuous_subtypeVal) _⟩
  let ofIcc : C(Set.Icc (0 : ℝ) (N : ℝ), Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :=
    ⟨fun t ↦ ⟨⟨t.val, t.property.1⟩, ⟨zero_le, t.property.2⟩⟩,
      Continuous.subtype_mk (Continuous.nonnegMk continuous_subtypeVal _) _⟩
  { toFun := fun γ ↦ γ.comp ofIcc
    invFun := fun γ ↦ γ.comp toIcc
    left_inv := fun γ ↦ by ext t; rfl
    right_inv := fun γ ↦ by ext t; rfl
    continuous_toFun := continuous_precomp ofIcc
    continuous_invFun := continuous_precomp toIcc }

@[simp]
theorem homeomorphIccNNRealReal_restrict_eq {E : Type*} [TopologicalSpace E] (N : ℕ)
    (γ : C(ℝ≥0, E)) :
    homeomorphIccNNRealReal N (γ.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) =
      restrictIccReal N γ := by
  ext t; rfl

end ContinuousMap

namespace MeasureTheory

section HalfLineContinuousConvergence

private lemma isCompact_of_forall_restrict_mem_compact {E : Type*} [TopologicalSpace E]
    [T2Space E] (K : ∀ N : ℕ, Set C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E)) (hK : ∀ N, IsCompact (K N)) :
    IsCompact {γ : C(ℝ≥0, E) | ∀ N : ℕ, γ.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) ∈ K N} := by
  let Φ : C(ℝ≥0, E) → ∀ N : ℕ, C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E) :=
    fun γ N ↦ γ.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))
  have hΦ_cont : Continuous Φ := continuous_pi fun N ↦ ContinuousMap.continuous_restrict _
  have hΦ_inj : Function.Injective Φ := fun γ₁ γ₂ h ↦ by
    ext t; obtain ⟨N, hN⟩ := exists_nat_ge t
    exact DFunLike.congr_fun (congrFun h N) ⟨t, ⟨zero_le, hN⟩⟩
  have hΦ_ind : IsInducing Φ := by
    rw [isInducing_iff_nhds]; intro γ
    refine le_antisymm (hΦ_cont.continuousAt.tendsto.le_comap) ?_
    rw [ContinuousMap.nhds_compactOpen_eq_iInf_nhds_induced]
    refine le_iInf₂ fun K₀ (hK₀ : IsCompact K₀) ↦ ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, K₀ ⊆ Set.Icc (0 : ℝ≥0) (N : ℝ≥0) := by
      obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall (0 : ℝ≥0)
      refine ⟨⌈max R 0⌉₊, fun t ht ↦ ⟨zero_le, ?_⟩⟩
      rw [← NNReal.coe_le_coe]
      have hd : (t : ℝ) ≤ R := by
        simpa [NNReal.dist_eq, Real.dist_eq, abs_of_nonneg t.coe_nonneg] using
          Metric.mem_closedBall.mp (hR ht)
      exact hd.trans ((le_max_left R 0).trans (Nat.le_ceil _))
    let incl : C(K₀, Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :=
      ⟨fun t ↦ ⟨t.val, hN t.property⟩, Continuous.subtype_mk continuous_subtypeVal _⟩
    let resN : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E) → C(K₀, E) := fun f ↦ f.comp incl
    have hresN_cont : Continuous resN := ContinuousMap.continuous_precomp incl
    have hcomp : ContinuousMap.restrict K₀ = (resN ∘ fun f : ∀ n : ℕ,
        C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), E) ↦ f N) ∘ Φ := by ext g t; rfl
    rw [hcomp, ← Filter.comap_comap]
    exact Filter.comap_mono ((hresN_cont.comp (continuous_apply N)).continuousAt.tendsto.le_comap)
  have hΦ_closed : IsClosed (Set.range Φ) := by
    rw [← closure_subset_iff_isClosed]; intro f hf
    have hcompat : ∀ (M N : ℕ) (t : ℝ≥0) (htM : t ∈ Set.Icc (0 : ℝ≥0) (M : ℝ≥0))
        (htN : t ∈ Set.Icc (0 : ℝ≥0) (N : ℝ≥0)), f M ⟨t, htM⟩ = f N ⟨t, htN⟩ := by
      intro M N t htM htN
      let p : (∀ n : ℕ, C(Set.Icc (0 : ℝ≥0) (n : ℝ≥0), E)) → E × E :=
        fun g ↦ (g M ⟨t, htM⟩, g N ⟨t, htN⟩)
      have hp_cont : Continuous p :=
        ((continuous_eval_const _).comp (continuous_apply M)).prodMk
          ((continuous_eval_const _).comp (continuous_apply N))
      exact (isClosed_diagonal.preimage hp_cont).closure_subset_iff.mpr
        (by rintro _ ⟨γ, rfl⟩; rfl) hf
    let gFun : ℝ≥0 → E := fun t ↦ f ⌈(t : ℝ)⌉₊ ⟨t, ⟨zero_le, by
      rw [← NNReal.coe_le_coe]; exact Nat.le_ceil _⟩⟩
    have hg_cont : Continuous gFun := by
      rw [continuous_iff_continuousAt]; intro t₀
      obtain ⟨N, hN⟩ := exists_nat_gt t₀
      let eN : ℝ≥0 → Set.Icc (0 : ℝ≥0) (N : ℝ≥0) :=
        fun t ↦ ⟨min t (N : ℝ≥0), ⟨zero_le, min_le_right _ _⟩⟩
      have heN_cont : Continuous eN :=
        Continuous.subtype_mk (continuous_id.min continuous_const) _
      refine ((f N).continuous.comp heN_cont).continuousAt.congr ?_
      filter_upwards [Iio_mem_nhds hN] with t (ht : t < (N : ℝ≥0))
      have hmin : min t (N : ℝ≥0) = t := min_eq_left ht.le
      change f N ⟨min t (N : ℝ≥0), _⟩ = gFun t
      rw [hcompat N ⌈(t : ℝ)⌉₊ (min t (N : ℝ≥0)) ⟨zero_le, min_le_right _ _⟩
        ⟨zero_le, by rw [hmin, ← NNReal.coe_le_coe]; exact Nat.le_ceil _⟩]
      congr 1; exact Subtype.ext hmin
    refine ⟨⟨gFun, hg_cont⟩, funext fun N ↦ ?_⟩
    ext ⟨t, ht⟩; exact hcompat ⌈(t : ℝ)⌉₊ N t _ ht
  have heq : {γ : C(ℝ≥0, E) | ∀ N : ℕ, γ.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) ∈ K N} =
      Φ ⁻¹' Set.univ.pi K := by ext γ; simp [Φ]
  rw [heq]
  exact (IsClosedEmbedding.mk ⟨hΦ_ind, hΦ_inj⟩ hΦ_closed).isCompact_preimage (isCompact_univ_pi hK)

/-- Tightness on `C(ℝ≥0, E)` follows from tightness of the compact-interval restrictions to
`Set.Icc (0 : ℝ≥0) N` for every `N : ℕ`. -/
theorem isTightMeasureSet_continuousMap_nnreal_of_restrict_Icc {E : Type*}
    [TopologicalSpace E] [PolishSpace E]
    {S : Set (Measure C(ℝ≥0, E))}
    (hS : ∀ N : ℕ, IsTightMeasureSet
      ((fun P : Measure C(ℝ≥0, E) ↦
        P.map (ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)))) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose K hK hKS using fun N : ℕ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hS N) (ε' N)
      (by exact_mod_cast hε'pos N)
  let A : Set C(ℝ≥0, E) := {γ | ∀ N : ℕ, γ.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) ∈ K N}
  refine ⟨A, isCompact_of_forall_restrict_mem_compact K hK, fun P hP ↦ ?_⟩
  have hcompl : Aᶜ ⊆
      ⋃ N : ℕ, (ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) ⁻¹' (K N)ᶜ := fun γ hγ ↦ by
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hγ
    obtain ⟨N, hN⟩ := hγ; exact Set.mem_iUnion.mpr ⟨N, hN⟩
  calc P Aᶜ
      ≤ P (⋃ N : ℕ, (ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) ⁻¹' (K N)ᶜ) :=
        measure_mono hcompl
    _ ≤ ∑' N : ℕ, P ((ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) ⁻¹' (K N)ᶜ) :=
        measure_iUnion_le _
    _ ≤ ∑' N : ℕ, (ε' N : ℝ≥0∞) := tsum_le_tsum fun N ↦ by
        rw [← Measure.map_apply (ContinuousMap.continuous_restrict _).measurable
          (hK N).isClosed.measurableSet.compl]
        exact hKS N _ ⟨P, hP, rfl⟩
    _ ≤ ε := hε'sum.le

/-- **Compact-interval restriction characterization of weak convergence on `C(ℝ≥0, E)`**:
for a Polish Borel space `E`, `Y n : Ω n → C(ℝ≥0, E)` converges in distribution to
`Z : Ω' → C(ℝ≥0, E)` if and only if for every `N : ℕ` the restrictions to `Set.Icc (0 : ℝ≥0) N`
converge in distribution in `C(Set.Icc (0 : ℝ≥0) N, E)`. -/
theorem tendstoInDistribution_continuousMap_nnreal_iff_restrict_Icc
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y : (n : ℕ) → Ω n → C(ℝ≥0, E)} {Z : Ω' → C(ℝ≥0, E)} :
    TendstoInDistribution Y atTop Z P P' ↔
      ∀ N : ℕ, TendstoInDistribution
        (fun n ω ↦ (Y n ω).restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) atTop
        (fun ω' ↦ (Z ω').restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) P P' := by
  refine ⟨fun h N ↦ h.continuous_comp (ContinuousMap.continuous_restrict _), fun h ↦ ?_⟩
  have hY_ae (n : ℕ) : AEMeasurable (Y n) (P n) := by
    rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]; intro t _
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact (ContinuousMap.measurable_eval ⟨t, ⟨zero_le, hN⟩⟩).comp_aemeasurable
      ((h N).forall_aemeasurable n)
  have hZ_ae : AEMeasurable Z P' := by
    rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]; intro t _
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact (ContinuousMap.measurable_eval ⟨t, ⟨zero_le, hN⟩⟩).comp_aemeasurable
      (h N).aemeasurable_limit
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y n)) := by
    refine isTightMeasureSet_continuousMap_nnreal_of_restrict_Icc fun N ↦ ?_
    refine (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp
      (h N).tendsto).1.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; refine ⟨n, ?_⟩
    simpa [Function.comp_def] using (AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.continuous_restrict _).measurable.aemeasurable (hY_ae n)).symm
  refine tendstoInDistribution_of_isTightMeasureSet_of_subseq hY_ae hZ_ae hTight
    fun φ ν hφ hν ↦ ?_
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]; intro I
  obtain ⟨N, hN⟩ := exists_nat_ge (I.sup id)
  let πI : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E) → (I → E) :=
    fun γ i ↦ γ ⟨i.val, ⟨zero_le, (Finset.le_sup (f := id) i.property).trans hN⟩⟩
  have hπI_cont : Continuous πI := continuous_pi fun _ ↦ continuous_eval_const _
  let ρN : C(ℝ≥0, E) → C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E) :=
    ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))
  let := upgradeIsCompletelyMetrizable E
  have hcomp : ContinuousMap.evalFinset I = πI ∘ ρN := by
    ext γ i; simp [ContinuousMap.evalFinset_apply, πI, ρN]
  have hsub_eval :=
    ((ProbabilityMeasure.continuous_map (ContinuousMap.continuous_evalFinset I)).tendsto ν).comp hν
  have hN_eval : Tendsto (fun k ↦ (((P (φ k)).map (Y (φ k))).toProbabilityMeasure.map
      (ContinuousMap.evalFinset I))) atTop
      (𝓝 (((P'.map Z).toProbabilityMeasure).map (ContinuousMap.evalFinset I))) := by
    have hN_sub := ((h N).continuous_comp hπI_cont).tendsto.comp hφ.tendsto_atTop
    have hlim_eq : ((P'.map (πI ∘ fun ω' ↦ ρN (Z ω'))).toProbabilityMeasure) =
        ((P'.map Z).toProbabilityMeasure).map (ContinuousMap.evalFinset I) := by
      apply ProbabilityMeasure.toMeasure_injective
      change P'.map ((πI ∘ ρN) ∘ Z) =
        (((P'.map Z).toProbabilityMeasure : Measure C(ℝ≥0, E))).map (ContinuousMap.evalFinset I)
      rw [Measure.coe_toProbabilityMeasure, ← hcomp]
      exact (AEMeasurable.map_map_of_aemeasurable
        (ContinuousMap.measurable_evalFinset I).aemeasurable hZ_ae).symm
    rw [← hlim_eq]
    refine hN_sub.congr fun k ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (P (φ k)).map ((πI ∘ ρN) ∘ Y (φ k)) =
      (((P (φ k)).map (Y (φ k))).toProbabilityMeasure : Measure C(ℝ≥0, E)).map
        (ContinuousMap.evalFinset I)
    rw [Measure.coe_toProbabilityMeasure, ← hcomp]
    exact (AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_evalFinset I).aemeasurable (hY_ae (φ k))).symm
  simpa using congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hsub_eval hN_eval)

/-- Sufficiency form of `tendstoInDistribution_continuousMap_nnreal_iff_restrict_Icc`. -/
theorem tendstoInDistribution_continuousMap_nnreal_of_restrict_Icc
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y : (n : ℕ) → Ω n → C(ℝ≥0, E)} {Z : Ω' → C(ℝ≥0, E)}
    (h : ∀ N : ℕ, TendstoInDistribution
      (fun n ω ↦ (Y n ω).restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) atTop
      (fun ω' ↦ (Z ω').restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) P P') :
    TendstoInDistribution Y atTop Z P P' :=
  tendstoInDistribution_continuousMap_nnreal_iff_restrict_Icc.mpr h

/-- Real-interval form of half-line continuous-path weak convergence. -/
theorem tendstoInDistribution_continuousMap_nnreal_of_restrictIccReal
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y : (n : ℕ) → Ω n → C(ℝ≥0, E)} {Z : Ω' → C(ℝ≥0, E)}
    (h : ∀ N : ℕ, TendstoInDistribution
      (fun n ω ↦ ContinuousMap.restrictIccReal N (Y n ω)) atTop
      (fun ω' ↦ ContinuousMap.restrictIccReal N (Z ω')) P P') :
    TendstoInDistribution Y atTop Z P P' := by
  refine tendstoInDistribution_continuousMap_nnreal_of_restrict_Icc fun N ↦ ?_
  have hcomp := (h N).continuous_comp (ContinuousMap.homeomorphIccNNRealReal N).symm.continuous
  convert hcomp using 1 <;> [ext n ω t; ext ω' t] <;> rfl

end HalfLineContinuousConvergence

end MeasureTheory

/-! ### Varying-space Skorokhod weak-convergence transfer and step-path continuity -/

namespace ProbabilityTheory

namespace SkorokhodSpace

/-- Accelerated discrete-time step path `u ↦ x ⌊c * (u : ℝ)⌋₊` in `SkorokhodSpace E` (with junk
guard `max c 0` so `stepPath c x` is càdlàg for every `c : ℝ`, reducing to `x ⌊c * u⌋₊` when
`0 ≤ c`). -/
noncomputable def stepPath {E : Type*} [TopologicalSpace E] (c : ℝ) (x : ℕ → E) :
    SkorokhodSpace E :=
  ⟨fun t : ℝ≥0 ↦ x ⌊max c 0 * (t : ℝ)⌋₊, isCadlag_floor_mul x (le_max_right c 0)⟩

/-- Definitional expansion of `ProbabilityTheory.SkorokhodSpace.stepPath`. -/
theorem stepPath_def {E : Type*} [TopologicalSpace E] (c : ℝ) (x : ℕ → E) :
    stepPath c x =
      ⟨fun t : ℝ≥0 ↦ x ⌊max c 0 * (t : ℝ)⌋₊, isCadlag_floor_mul x (le_max_right c 0)⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.SkorokhodSpace.stepPath` for `0 ≤ c`. -/
@[simp, grind =]
theorem stepPath_apply_of_nonneg {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 ≤ c)
    (x : ℕ → E) (t : ℝ≥0) : stepPath c x t = x ⌊c * (t : ℝ)⌋₊ := by
  simp [stepPath, max_eq_left hc]

/-- At `t = 0`, `stepPath c x 0 = x 0`. -/
@[simp, grind =]
theorem stepPath_zero {E : Type*} [TopologicalSpace E] (c : ℝ) (x : ℕ → E) :
    stepPath c x 0 = x 0 := by simp [stepPath]

/-- Continuity of `stepPath c : (ℕ → E) → SkorokhodSpace E` from the product topology on `ℕ → E`
to the Skorokhod $J_1$ topology on `SkorokhodSpace E`. -/
@[fun_prop]
theorem continuous_stepPath {E : Type*} [PseudoMetricSpace E] (c : ℝ) :
    Continuous (stepPath c : (ℕ → E) → SkorokhodSpace E) := by
  rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt]
  refine tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
  let K : ℕ := ⌊max c 0 * (T : ℝ)⌋₊
  have h_nhds : {y : ℕ → E | ∀ k ≤ K, dist (y k) (x k) < ε} ∈ 𝓝 x := by
    have heq : {y : ℕ → E | ∀ k ≤ K, dist (y k) (x k) < ε} =
        ⋂ k ∈ Finset.Iic K, (fun y : ℕ → E ↦ y k) ⁻¹' Metric.ball (x k) ε := by
      ext y; simp [Metric.mem_ball]
    rw [heq]
    exact (Finset.iInter_mem_sets (Finset.Iic K)).mpr fun k _ ↦
      (continuous_apply k).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  filter_upwards [h_nhds] with y hy t ht
  exact hy _ (Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
    (le_max_right c 0)))

/-- Borel measurability of `stepPath c : (ℕ → E) → SkorokhodSpace E`. -/
@[fun_prop]
theorem measurable_stepPath {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) :
    Measurable (stepPath c : (ℕ → E) → SkorokhodSpace E) :=
  (continuous_stepPath c).measurable

end SkorokhodSpace

section VaryingSkorokhodTransfer

open SkorokhodSpace

/-- Closed `(k, 1/(k + 1))`-uniform Skorokhod thickening of `F : Set (SkorokhodSpace E)`. -/
noncomputable def uniformThickeningVarying {E : Type*} [PseudoMetricSpace E]
    (F : Set (SkorokhodSpace E)) (k : ℕ) : Set (SkorokhodSpace E) :=
  closure {z : SkorokhodSpace E | ∃ y ∈ F, ∀ t ≤ (k : ℝ≥0), dist (y t) (z t) < 1 / ((k : ℝ) + 1)}

/-- Monotonicity (antitone) of `uniformThickeningVarying F`. -/
theorem antitone_uniformThickeningVarying {E : Type*} [PseudoMetricSpace E]
    (F : Set (SkorokhodSpace E)) : Antitone (uniformThickeningVarying F) := fun _ _ hk ↦
  closure_mono fun _ ⟨y, hyF, hyz⟩ ↦ ⟨y, hyF, fun t ht ↦
    (hyz t (ht.trans (by exact_mod_cast hk))).trans_le
      (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩

/-- Every closed set `F` in `SkorokhodSpace E` is the intersection of its
`uniformThickeningVarying F k` thickenings. -/
theorem iInter_uniformThickeningVarying_eq {E : Type*} [PseudoMetricSpace E]
    {F : Set (SkorokhodSpace E)} (hF : IsClosed F) :
    (⋂ k : ℕ, uniformThickeningVarying F k) = F := by
  refine Subset.antisymm (fun z hz ↦ ?_) (subset_iInter fun k y hyF ↦ subset_closure
    ⟨y, hyF, fun _ _ ↦ by rw [dist_self]; exact one_div_pos.mpr (by positivity)⟩)
  rw [← hF.closure_eq, mem_closure_iff_nhds_basis (nhds_hasBasis z)]
  rintro ⟨T, ε⟩ hε; obtain ⟨k₁, hk₁⟩ := exists_nat_ge T
  obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (half_pos hε)
  let k : ℕ := max k₁ k₂
  have hTk : T ≤ (k : ℝ≥0) := hk₁.trans (Nat.cast_le.mpr (le_max_left k₁ k₂))
  have hkε : 1 / ((k : ℝ) + 1) < ε / 2 :=
    (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right k₁ k₂)).trans_lt hk₂
  have hzk : z ∈ uniformThickeningVarying F k := mem_iInter.mp hz k
  rw [uniformThickeningVarying, mem_closure_iff_nhds_basis (nhds_hasBasis z)] at hzk
  obtain ⟨w, ⟨y, hyF, hyw⟩, ⟨γ, hγ⟩⟩ := hzk ((k : ℝ≥0), 1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨y, hyF, ⟨γ, max_lt ?_ ?_⟩⟩
  · exact ((ciSup_le fun t ↦ abs_coe_sub_le_timeDistortion γ (t.property.trans hTk)).trans
      (le_max_left _ _)).trans_lt (hγ.trans (hkε.trans (half_lt_self hε)))
  · have hds : distSupAt z y γ T ≤ distSupAt z w γ (k : ℝ≥0) + 1 / ((k : ℝ) + 1) :=
      ciSup_le fun t ↦ (dist_triangle _ (w t.val) _).trans
        (add_le_add (dist_le_distSupAt z w γ (t.property.trans hTk))
          (by rw [dist_comm]; exact (hyw t.val (t.property.trans hTk)).le))
    have hzw : distSupAt z w γ (k : ℝ≥0) < 1 / ((k : ℝ) + 1) := (le_max_right _ _).trans_lt hγ
    linarith

/-- Continuous time-stopping map `t ↦ f (min t T)` on `C(ℝ≥0, E)`. -/
noncomputable def stopContinuousMap {E : Type*} [TopologicalSpace E] (T : ℕ)
    (f : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun t ↦ f (min t (T : ℝ≥0)), f.continuous.comp (continuous_id.min continuous_const)⟩

/-- Pointwise evaluation of `stopContinuousMap T f`. -/
@[simp]
theorem stopContinuousMap_apply {E : Type*} [TopologicalSpace E] (T : ℕ)
    (f : C(ℝ≥0, E)) (t : ℝ≥0) :
    stopContinuousMap T f t = f (min t (T : ℝ≥0)) := rfl

/-- Compact-open continuity of `stopContinuousMap T : C(ℝ≥0, E) → C(ℝ≥0, E)`. -/
@[fun_prop]
theorem continuous_stopContinuousMap {E : Type*} [TopologicalSpace E] (T : ℕ) :
    Continuous (stopContinuousMap T : C(ℝ≥0, E) → C(ℝ≥0, E)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.min continuous_const))

/-- As `T → ∞`, `stopContinuousMap T f` converges to `f` in `C(ℝ≥0, E)`. -/
theorem tendsto_stopContinuousMap_atTop {E : Type*} [TopologicalSpace E] (f : C(ℝ≥0, E)) :
    Tendsto (fun T : ℕ ↦ stopContinuousMap T f) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U _ hfU
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ≥0)
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (max R 0)
  filter_upwards [Filter.eventually_ge_atTop T₀] with T hT t ht
  have htR : (t : ℝ) ≤ R := by
    simpa [NNReal.dist_eq, Real.dist_eq, abs_of_nonneg t.coe_nonneg] using
      Metric.mem_closedBall.mp (hR ht)
  have htT : t ≤ (T : ℝ≥0) := NNReal.coe_le_coe.mp <|
    htR.trans ((le_max_left R 0).trans (hT₀.trans (by exact_mod_cast hT)))
  rw [stopContinuousMap_apply, min_eq_left htT]; exact hfU ht

/-- Step path stopped at discrete step `⌊max c 0 * T⌋₊`. -/
noncomputable def truncStepPath {E : Type*} [TopologicalSpace E] (c : ℝ) (T : ℕ)
    (ω : ℕ → E) : SkorokhodSpace E :=
  stepPath c (fun j ↦ ω (min j ⌊max c 0 * (T : ℝ)⌋₊))

/-- Unfolding identity for `truncStepPath` in terms of `stepPath`. -/
@[simp]
theorem truncStepPath_eq_stepPath {E : Type*} [TopologicalSpace E] (c : ℝ) (T : ℕ) (ω : ℕ → E) :
    truncStepPath c T ω = stepPath c (fun j ↦ ω (min j ⌊max c 0 * (T : ℝ)⌋₊)) := rfl

/-- On `[0, T]`, `truncStepPath c T ω` (`0 ≤ c`) agrees pointwise with `stepPath c ω`. -/
theorem truncStepPath_apply_of_le {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 ≤ c) {T : ℕ}
    {t : ℝ≥0} (ht : t ≤ (T : ℝ≥0)) (ω : ℕ → E) :
    truncStepPath c T ω t = stepPath c ω t := by
  have hfl : ⌊c * (t : ℝ)⌋₊ ≤ ⌊c * (T : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hc)
  rw [truncStepPath_eq_stepPath, stepPath_apply_of_nonneg hc, stepPath_apply_of_nonneg hc,
    max_eq_left hc, min_eq_left hfl]

/-- For `t ≥ T`, `truncStepPath c T ω t` (`0 ≤ c`) stays frozen at `stepPath c ω T`. -/
theorem truncStepPath_apply_of_ge {E : Type*} [TopologicalSpace E] {c : ℝ} (hc : 0 ≤ c) {T : ℕ}
    {t : ℝ≥0} (ht : (T : ℝ≥0) ≤ t) (ω : ℕ → E) :
    truncStepPath c T ω t = stepPath c ω (T : ℝ≥0) := by
  have hfl : ⌊c * (T : ℝ)⌋₊ ≤ ⌊c * (t : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hc)
  rw [truncStepPath_eq_stepPath, stepPath_apply_of_nonneg hc, stepPath_apply_of_nonneg hc,
    max_eq_left hc, min_eq_right hfl]; rfl

/-- Closed Skorokhod exit set of paths exceeding norm `R` on `[0, T]`. -/
noncomputable def skorokhodExitClosure {E : Type*} [SeminormedAddCommGroup E] (T : ℕ) (R : ℝ) :
    Set (SkorokhodSpace E) :=
  closure {w : SkorokhodSpace E | ∃ t ≤ (T : ℝ≥0), R ≤ ‖w t‖}

/-- Any trajectory `ω` with `R ≤ ‖ω j‖` for some `j ≤ ⌊c * T⌋₊` (`0 < c`) has its rate-`c`
step path inside `skorokhodExitClosure T R`. -/
theorem stepPath_mem_skorokhodExitClosure {E : Type*} [SeminormedAddCommGroup E]
    {c R : ℝ} (hc : 0 < c) {T : ℕ} {ω : ℕ → E} {j : ℕ} (hj : j ≤ ⌊c * (T : ℝ)⌋₊)
    (hout : R ≤ ‖ω j‖) :
    stepPath c ω ∈ skorokhodExitClosure T R := by
  let tj : ℝ≥0 := Real.toNNReal ((j : ℝ) / c)
  have hcoe : (tj : ℝ) = (j : ℝ) / c := Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg j) hc.le)
  have htj : tj ≤ (T : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_natCast, div_le_iff₀ hc, mul_comm]
    exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg T)))
  have hfl : ⌊c * (tj : ℝ)⌋₊ = j := by
    rw [hcoe, mul_div_cancel₀ _ hc.ne']; exact Nat.floor_natCast j
  refine subset_closure ⟨tj, htj, ?_⟩
  rw [stepPath_apply_of_nonneg hc.le, hfl]; exact hout

/-- If `ofContinuous z ∈ skorokhodExitClosure T R`, then the uniform norm of `z` on
`[0, T + 1]` is at least `R - 1`. -/
theorem norm_restrictIccReal_ge_of_ofContinuous_mem_skorokhodExitClosure
    {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} {R : ℝ} {z : C(ℝ≥0, E)}
    (hz : ofContinuous z ∈ skorokhodExitClosure T R) :
    R - 1 ≤ ‖ContinuousMap.restrictIccReal (T + 1) z‖ := by
  rw [skorokhodExitClosure, mem_closure_iff_nhds_basis (nhds_hasBasis _)] at hz
  obtain ⟨w, ⟨t₀, ht₀, hw_norm⟩, ⟨γ, hγ⟩⟩ := hz ((T : ℝ≥0), 1) zero_lt_one
  have htd : |(γ t₀ : ℝ) - (t₀ : ℝ)| < 1 :=
    (abs_coe_sub_le_timeDistortion γ ht₀).trans_lt ((le_max_left _ _).trans_lt hγ)
  have ht₀_le : (t₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht₀
  have hγt₀ : (γ t₀ : ℝ) ∈ Set.Icc (0 : ℝ) ((T + 1 : ℕ) : ℝ) :=
    ⟨(γ t₀).coe_nonneg, by push_cast; linarith [(abs_lt.mp htd).2, ht₀_le]⟩
  have hdist : dist (z (γ t₀)) (w t₀) < 1 :=
    (dist_le_distSupAt (ofContinuous z) w γ ht₀).trans_lt ((le_max_right _ _).trans_lt hγ)
  have hnorm_ge : R - 1 ≤ ‖z (γ t₀)‖ := by
    have htri : ‖w t₀‖ ≤ ‖z (γ t₀)‖ + dist (z (γ t₀)) (w t₀) := by
      rw [dist_comm, dist_eq_norm]; exact norm_le_norm_add_norm_sub' (w t₀) (z (γ t₀))
    linarith
  have heval : ContinuousMap.restrictIccReal (T + 1) z ⟨(γ t₀ : ℝ), hγt₀⟩ = z (γ t₀) := rfl
  rw [← heval] at hnorm_ge
  exact hnorm_ge.trans (ContinuousMap.norm_coe_le_norm
    (ContinuousMap.restrictIccReal (T + 1) z) ⟨(γ t₀ : ℝ), hγt₀⟩)

private lemma limsup_add_coe_varying (f : ℕ → ℝ≥0∞) (c : ℝ≥0) :
    limsup (fun n ↦ f n + (c : ℝ≥0∞)) atTop = limsup f atTop + (c : ℝ≥0∞) :=
  (Monotone.map_limsup_of_continuousAt (F := atTop) (fun _ _ h ↦ add_le_add h le_rfl) f
    (continuous_id.add continuous_const).continuousAt).symm

/-- **Varying-space Portmanteau Skorokhod cutoff transfer**: generalizes
`tendstoInDistribution_skorokhod_of_cutoff_approx` to varying probability spaces `(Ω n, P n)`. -/
theorem tendstoInDistribution_skorokhod_of_cutoff_approx_varying
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace C(ℝ≥0, E)] [OpensMeasurableSpace C(ℝ≥0, E)]
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : ℕ → (n : ℕ) → Ω n → C(ℝ≥0, E)}
    {Zseq : ℕ → Ω' → C(ℝ≥0, E)} {Z : Ω' → C(ℝ≥0, E)}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hY : ∀ m, TendstoInDistribution (Y m) atTop (Zseq m) P P')
    (hZ : TendstoInDistribution Zseq atTop Z (fun _ ↦ P') P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ (η : ℝ≥0∞), 0 < η →
      ∃ m₀, ∀ m ≥ m₀, ∀ᶠ n in atTop,
        P n {ω | ∃ t ≤ T, ε ≤ dist (X n ω t) (Y m n ω t)} < η) :
    TendstoInDistribution X atTop (ofContinuous ∘ Z) P P' := by
  have hY' : ∀ m, TendstoInDistribution (fun n ↦ ofContinuous ∘ Y m n) atTop
      (ofContinuous ∘ Zseq m) P P' := fun m ↦ (hY m).continuous_comp continuous_ofContinuous
  have hZ' : TendstoInDistribution (fun m ↦ ofContinuous ∘ Zseq m) atTop
      (ofContinuous ∘ Z) (fun _ ↦ P') P' := hZ.continuous_comp continuous_ofContinuous
  refine ⟨hX, hZ'.aemeasurable_limit, tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_⟩
  have hAk_closed : ∀ k, IsClosed (uniformThickeningVarying F k) := fun _ ↦ isClosed_closure
  have hAk_tendsto : Tendsto (fun k ↦ (P'.map (ofContinuous ∘ Z)) (uniformThickeningVarying F k))
      atTop (𝓝 ((P'.map (ofContinuous ∘ Z)) F)) := by
    simpa only [iInter_uniformThickeningVarying_eq hF, Function.comp_def] using
      tendsto_measure_iInter_atTop (fun k ↦ (hAk_closed k).measurableSet.nullMeasurableSet)
        (antitone_uniformThickeningVarying F) ⟨0, measure_ne_top (P'.map (ofContinuous ∘ Z)) _⟩
  refine ge_of_tendsto hAk_tendsto (Eventually.of_forall fun k ↦
    ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_)
  obtain ⟨m₀, hm₀⟩ := happrox (k : ℝ≥0) (1 / ((k : ℝ) + 1)) (by positivity) (δ : ℝ≥0∞)
    (ENNReal.coe_pos.mpr hδ)
  have h_ev_m : ∀ m ≥ m₀, limsup (fun n ↦ ((P n).map (X n)) F) atTop ≤
      (P'.map (ofContinuous ∘ Zseq m)) (uniformThickeningVarying F k) + (δ : ℝ≥0∞) :=
    fun m hm ↦ by
      have h_ev_n : ∀ᶠ n in atTop, ((P n).map (X n)) F ≤
          ((P n).map (ofContinuous ∘ Y m n)) (uniformThickeningVarying F k) + (δ : ℝ≥0∞) := by
        filter_upwards [hm₀ m hm] with n hn
        rw [Measure.map_apply_of_aemeasurable (hX n) hF.measurableSet,
          Measure.map_apply_of_aemeasurable ((hY' m).forall_aemeasurable n)
            (hAk_closed k).measurableSet]
        have hsub : X n ⁻¹' F ⊆ (ofContinuous ∘ Y m n) ⁻¹' uniformThickeningVarying F k ∪
            {ω | ∃ t ≤ (k : ℝ≥0), 1 / ((k : ℝ) + 1) ≤ dist (X n ω t) (Y m n ω t)} :=
          fun ω hω ↦ by
            by_cases hbad : ∃ t ≤ (k : ℝ≥0), 1 / ((k : ℝ) + 1) ≤ dist (X n ω t) (Y m n ω t)
            · exact Or.inr hbad
            · push Not at hbad
              exact Or.inl (subset_closure ⟨X n ω, hω, fun t ht ↦ hbad t ht⟩)
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))
      exact (limsup_le_limsup h_ev_n).trans ((limsup_add_coe_varying _ δ).trans_le (by
        gcongr; exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hY' m).tendsto
          (hAk_closed k)))
  calc limsup (fun n ↦ ((P n).map (X n)) F) atTop
    _ = limsup (fun _ : ℕ ↦ limsup (fun n ↦ ((P n).map (X n)) F) atTop) atTop :=
      (limsup_const (f := atTop) _).symm
    _ ≤ limsup (fun m ↦ (P'.map (ofContinuous ∘ Zseq m)) (uniformThickeningVarying F k)) atTop +
          (δ : ℝ≥0∞) :=
      (limsup_le_limsup (eventually_atTop.mpr ⟨m₀, h_ev_m⟩)).trans_eq (limsup_add_coe_varying _ δ)
    _ ≤ (P'.map (ofContinuous ∘ Z)) (uniformThickeningVarying F k) + (δ : ℝ≥0∞) := by
      gcongr; exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hZ'.tendsto
        (hAk_closed k)

/-- **Varying-space Skorokhod single-sequence continuous approximation transfer**. -/
theorem tendstoInDistribution_skorokhod_of_continuous_approx_varying
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace C(ℝ≥0, E)] [OpensMeasurableSpace C(ℝ≥0, E)]
    {X : (n : ℕ) → Ω n → SkorokhodSpace E} {Y : (n : ℕ) → Ω n → C(ℝ≥0, E)}
    {Z : Ω' → C(ℝ≥0, E)}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hY : TendstoInDistribution Y atTop Z P P')
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P n {ω | ∃ t ≤ T, ε ≤ dist (X n ω t) (Y n ω t)}) atTop (𝓝 0)) :
    TendstoInDistribution X atTop (ofContinuous ∘ Z) P P' :=
  tendstoInDistribution_skorokhod_of_cutoff_approx_varying (Y := fun _ ↦ Y) (Zseq := fun _ ↦ Z)
    hX (fun _ ↦ hY) (tendstoInDistribution_const hY.aemeasurable_limit)
    fun T ε hε _ hη ↦ ⟨0, fun _ _ ↦ (happrox T ε hε).eventually (Iio_mem_nhds hη)⟩

end VaryingSkorokhodTransfer

/-! ### Continuous Ornstein–Uhlenbeck Duhamel pathwise map -/

section OUDuhamelMap

/-- Continuity of the Duhamel path `u ↦ exp (-α u) y₀ + w u - α ∫_0^u exp (-α (u - s)) w s ds`. -/
theorem continuous_ouDuhamelMap_path (α y₀ : ℝ) (w : C(ℝ≥0, ℝ)) :
    Continuous fun u : ℝ≥0 ↦
      Real.exp (-α * (u : ℝ)) * y₀ + w u -
        α * ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * w s.toNNReal := by
  have heq : (fun u : ℝ≥0 ↦
      Real.exp (-α * (u : ℝ)) * y₀ + w u -
        α * ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * w s.toNNReal) =
      fun u : ℝ≥0 ↦ Real.exp (-α * (u : ℝ)) * y₀ + w u -
        α * (Real.exp (-α * (u : ℝ)) *
          ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (α * s) * w s.toNNReal) := by
    ext u; congr 2; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show Real.exp (-α * ((u : ℝ) - s)) = Real.exp (-α * (u : ℝ)) * Real.exp (α * s) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]
  rw [heq]
  have hprim : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, Real.exp (α * s) * w s.toNNReal :=
    intervalIntegral.continuous_primitive (fun a b ↦
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s) * w s.toNNReal).intervalIntegrable
        a b) 0
  have hcomp : Continuous fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (α * s) * w s.toNNReal :=
    hprim.comp NNReal.continuous_coe
  fun_prop

/-- **Ornstein–Uhlenbeck Duhamel pathwise map** `ouDuhamelMap α : ℝ × C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)`
sending `(y₀, w)` to
`u ↦ exp (-α * u) * y₀ + w u - α * ∫ s in 0..u, exp (-α * (u - s)) * w s`. -/
noncomputable def ouDuhamelMap (α : ℝ) (p : ℝ × C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u : ℝ≥0 ↦ Real.exp (-α * (u : ℝ)) * p.1 + p.2 u -
      α * ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * p.2 s.toNNReal,
    continuous_ouDuhamelMap_path α p.1 p.2⟩

/-- Definitional expansion of `ProbabilityTheory.ouDuhamelMap`. -/
theorem ouDuhamelMap_def (α : ℝ) (p : ℝ × C(ℝ≥0, ℝ)) :
    ⇑(ouDuhamelMap α p) = fun u : ℝ≥0 ↦
      Real.exp (-α * (u : ℝ)) * p.1 + p.2 u -
        α * ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * p.2 s.toNNReal := rfl

/-- Pointwise evaluation of `ProbabilityTheory.ouDuhamelMap`. -/
@[simp, grind =]
theorem ouDuhamelMap_apply (α : ℝ) (p : ℝ × C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    ouDuhamelMap α p u =
      Real.exp (-α * (u : ℝ)) * p.1 + p.2 u -
        α * ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * p.2 s.toNNReal := rfl

/-- At `u = 0`, `ouDuhamelMap α (y₀, w) 0 = y₀ + w 0`. -/
@[grind =]
theorem ouDuhamelMap_apply_zero (α : ℝ) (p : ℝ × C(ℝ≥0, ℝ)) :
    ouDuhamelMap α p 0 = p.1 + p.2 0 := by simp [ouDuhamelMap_apply]

/-- Quantitative compact-horizon perturbation bound for `ouDuhamelMap α`. -/
theorem abs_ouDuhamelMap_sub_le_of_le (α : ℝ) {y₁ y₂ : ℝ} {w₁ w₂ : C(ℝ≥0, ℝ)}
    {T : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ) (hw : ∀ s ≤ T, |w₁ s - w₂ s| ≤ δ) {u : ℝ≥0} (hu : u ≤ T) :
    |ouDuhamelMap α (y₁, w₁) u - ouDuhamelMap α (y₂, w₂) u| ≤
      Real.exp (|α| * (T : ℝ)) * |y₁ - y₂| +
        (1 + |α| * (T : ℝ) * Real.exp (|α| * (T : ℝ))) * δ := by
  have hint_sub :
      (∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * w₁ s.toNNReal) -
        (∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * w₂ s.toNNReal) =
      ∫ s in (0 : ℝ)..(u : ℝ),
        Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal) := by
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp (-α * ((u : ℝ) - s)) * w₁ s.toNNReal).intervalIntegrable 0 (u : ℝ))
      ((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp (-α * ((u : ℝ) - s)) * w₂ s.toNNReal).intervalIntegrable 0 (u : ℝ))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hdiff : ouDuhamelMap α (y₁, w₁) u - ouDuhamelMap α (y₂, w₂) u =
      Real.exp (-α * (u : ℝ)) * (y₁ - y₂) + (w₁ u - w₂ u) -
        α * ∫ s in (0 : ℝ)..(u : ℝ),
          Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal) := by
    simp only [ouDuhamelMap_apply]; linear_combination -α * hint_sub
  have hexp_u : Real.exp (-α * (u : ℝ)) ≤ Real.exp (|α| * (T : ℝ)) := Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_right (neg_le_abs α) u.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (abs_nonneg α))
  have hint_bd :
      |∫ s in (0 : ℝ)..(u : ℝ),
          Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal)| ≤
        (T : ℝ) * (Real.exp (|α| * (T : ℝ)) * δ) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (u : ℝ))
      (f := fun s : ℝ ↦ Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal))
      (C := Real.exp (|α| * (T : ℝ)) * δ) fun s hs ↦ by
        rw [Set.uIoc_of_le u.coe_nonneg] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsT : s.toNNReal ≤ T := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
          exact hs.2.trans (NNReal.coe_le_coe.mpr hu)
        have hexp_s : Real.exp (-α * ((u : ℝ) - s)) ≤ Real.exp (|α| * (T : ℝ)) :=
          Real.exp_le_exp.mpr <|
            (mul_le_mul_of_nonneg_right (neg_le_abs α) (sub_nonneg.mpr hs.2)).trans
              (mul_le_mul_of_nonneg_left (by linarith [hs.1, NNReal.coe_le_coe.mpr hu])
                (abs_nonneg α))
        exact mul_le_mul hexp_s (hw s.toNNReal hsT) (abs_nonneg _) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.coe_nonneg] at hnorm
    calc |∫ s in (0 : ℝ)..(u : ℝ),
            Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal)|
        ≤ Real.exp (|α| * (T : ℝ)) * δ * (u : ℝ) := hnorm
      _ ≤ Real.exp (|α| * (T : ℝ)) * δ * (T : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (by positivity)
      _ = (T : ℝ) * (Real.exp (|α| * (T : ℝ)) * δ) := by ring
  rw [hdiff]
  have h1 : |Real.exp (-α * (u : ℝ)) * (y₁ - y₂)| ≤ Real.exp (|α| * (T : ℝ)) * |y₁ - y₂| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hexp_u (abs_nonneg _)
  have h2 : |w₁ u - w₂ u| ≤ δ := hw u hu
  have h3 : |α * ∫ s in (0 : ℝ)..(u : ℝ),
      Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal)| ≤
      |α| * (T : ℝ) * Real.exp (|α| * (T : ℝ)) * δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hint_bd (abs_nonneg α)).trans_eq (by ring)
  calc |Real.exp (-α * (u : ℝ)) * (y₁ - y₂) + (w₁ u - w₂ u) -
          α * ∫ s in (0 : ℝ)..(u : ℝ),
            Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal)|
      ≤ |Real.exp (-α * (u : ℝ)) * (y₁ - y₂) + (w₁ u - w₂ u)| +
          |α * ∫ s in (0 : ℝ)..(u : ℝ),
            Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal)| := abs_sub _ _
    _ ≤ (|Real.exp (-α * (u : ℝ)) * (y₁ - y₂)| + |w₁ u - w₂ u|) +
          |α * ∫ s in (0 : ℝ)..(u : ℝ),
            Real.exp (-α * ((u : ℝ) - s)) * (w₁ s.toNNReal - w₂ s.toNNReal)| :=
        add_le_add_left (abs_add_le _ _) _
    _ ≤ Real.exp (|α| * (T : ℝ)) * |y₁ - y₂| +
          (1 + |α| * (T : ℝ) * Real.exp (|α| * (T : ℝ))) * δ := by linarith

/-- Joint continuity of `ouDuhamelMap α : ℝ × C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ)` in the compact-open
topology. -/
@[fun_prop]
theorem continuous_ouDuhamelMap (α : ℝ) : Continuous (ouDuhamelMap α) := by
  rw [continuous_iff_continuousAt]; intro ⟨y₀, w₀⟩
  rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, K ⊆ Set.Iic T := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ≥0)
    refine ⟨Real.toNNReal (max R 0), fun t ht ↦ ?_⟩
    have hd : (t : ℝ) ≤ R := by
      simpa [NNReal.dist_eq, Real.dist_eq, abs_of_nonneg t.coe_nonneg] using
        Metric.mem_closedBall.mp (hR ht)
    exact NNReal.coe_le_coe.mp (hd.trans ((le_max_left R 0).trans (Real.le_coe_toNNReal _)))
  let C₁ : ℝ := Real.exp (|α| * (T : ℝ))
  let C₂ : ℝ := 1 + |α| * (T : ℝ) * Real.exp (|α| * (T : ℝ))
  have hC₁_pos : 0 < C₁ := Real.exp_pos _; have hC₂_pos : 0 < C₂ := by positivity
  let δ₁ : ℝ := (ε / 2) / C₁; let δ₂ : ℝ := (ε / 2) / (2 * C₂)
  have hδ₁_pos : 0 < δ₁ := div_pos (half_pos hε) hC₁_pos
  have hδ₂_pos : 0 < δ₂ := div_pos (half_pos hε) (by positivity)
  have hU₂ : {w : C(ℝ≥0, ℝ) | ∀ s ∈ Set.Icc (0 : ℝ≥0) T, dist (w₀ s) (w s) < δ₂} ∈ 𝓝 w₀ :=
    (Metric.tendstoUniformlyOn_iff.mp
      ((ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp tendsto_id)
        (Set.Icc (0 : ℝ≥0) T) isCompact_Icc)) δ₂ hδ₂_pos
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds y₀ hδ₁_pos) hU₂] with ⟨y, w⟩ ⟨hy, hw⟩ t ht
  have hw_bd : ∀ s ≤ T, |w₀ s - w s| ≤ δ₂ := fun s hs ↦ by
    have hlt := hw s ⟨zero_le, hs⟩; rw [Real.dist_eq] at hlt; exact hlt.le
  have hy_bd : |y₀ - y| < δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy; exact hy
  have hbd := abs_ouDuhamelMap_sub_le_of_le α (y₁ := y₀) (y₂ := y) hδ₂_pos.le hw_bd (hT ht)
  rw [Real.dist_eq]
  have h1 : C₁ * |y₀ - y| < ε / 2 :=
    (mul_lt_mul_of_pos_left hy_bd hC₁_pos).trans_eq (mul_div_cancel₀ _ hC₁_pos.ne')
  have h2 : C₂ * δ₂ < ε / 2 := by
    calc C₂ * δ₂ = (ε / 2) / 2 := by dsimp [δ₂]; field_simp [hC₂_pos.ne']
      _ < ε / 2 := half_lt_self (half_pos hε)
  linarith

/-- Agreement of `ouDuhamelMap α` with `ornsteinUhlenbeckPathwise α 0 1 y₀`. -/
theorem ouDuhamelMap_eq_ornsteinUhlenbeckPathwise (α y₀ : ℝ) {w : C(ℝ≥0, ℝ)} (hw0 : w 0 = 0)
    (u : ℝ≥0) :
    ouDuhamelMap α (y₀, w) u =
      ornsteinUhlenbeckPathwise α 0 1 y₀ (fun t (_ : Unit) ↦ w t) u () := by
  simp [ouDuhamelMap_apply, ornsteinUhlenbeckPathwise_apply, hw0]

/-- Agreement with `ornsteinUhlenbeckPathwise α 0 σ y₀ W` for any continuous driving path `W · ω₀`
starting at `W 0 ω₀ = 0`. -/
theorem ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise {Ω₀ : Type*} (α σ y₀ : ℝ)
    {W : ℝ≥0 → Ω₀ → ℝ} {ω₀ : Ω₀} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω₀) (hW0 : W 0 ω₀ = 0)
    (u : ℝ≥0) :
    ouDuhamelMap α (y₀, ⟨fun t ↦ σ * W t ω₀, continuous_const.mul hWc⟩) u =
      ornsteinUhlenbeckPathwise α 0 σ y₀ W u ω₀ := by
  simp only [ouDuhamelMap_apply, ContinuousMap.coe_mk, ornsteinUhlenbeckPathwise_apply, zero_add,
    sub_zero, hW0]
  have hint :
      (∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * (σ * W s.toNNReal ω₀)) =
        σ * ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (-α * ((u : ℝ) - s)) * W s.toNNReal ω₀ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hint]; ring

/-- **Integral Langevin reconstruction**: any continuous path `Z : C(ℝ≥0, ℝ)` satisfies
`Z = ouDuhamelMap α (Z 0, W)` where `W u = Z u - Z 0 + α * ∫ s in 0..u, Z s`. -/
theorem eq_ouDuhamelMap_of_langevin_perturbation (α : ℝ) (Z : C(ℝ≥0, ℝ)) :
    let W : C(ℝ≥0, ℝ) :=
      ⟨fun u ↦ Z u - Z 0 + α * ∫ s in (0 : ℝ)..(u : ℝ), Z s.toNNReal,
        (Z.continuous.sub continuous_const).add (continuous_const.mul <|
          (intervalIntegral.continuous_primitive (fun a b ↦
            (Z.continuous.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp
            NNReal.continuous_coe)⟩
    Z = ouDuhamelMap α (Z 0, W) := by
  intro W; have hW0 : W 0 = 0 := by simp [W]
  have huniq := eq_ornsteinUhlenbeckPathwise_of_integral_eq α 0 1 (Z 0)
    (W := fun t (_ : Unit) ↦ W t) (ω₀ := ()) W.continuous Z.continuous fun t ↦ by
      simp only [hW0, sub_zero, one_mul, W, ContinuousMap.coe_mk]; ring
  ext u; rw [congrFun huniq u, ouDuhamelMap_eq_ornsteinUhlenbeckPathwise α (Z 0) hW0 u]

/-- **Non-vacuity witness** for `ouDuhamelMap`: `ouDuhamelMap 1` sends `(1, 0)` to the
exponentially decaying trajectory `t ↦ exp (-t)` with value `exp (-1) ≠ 1` at `t = 1`. -/
theorem exists_ouDuhamelMap_witness :
    ∃ (y₀ : ℝ), y₀ ≠ 0 ∧
      ouDuhamelMap 1 (y₀, 0) 1 = Real.exp (-1) * y₀ ∧
      ouDuhamelMap 1 (y₀, 0) 1 ≠ y₀ := by
  refine ⟨1, one_ne_zero, by simp [ouDuhamelMap_apply], ?_⟩
  simp only [ouDuhamelMap_apply, NNReal.coe_one, zero_apply, mul_zero,
    intervalIntegral.integral_zero, sub_zero, add_zero, mul_one, neg_mul, one_mul]
  exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne

end OUDuhamelMap

end ProbabilityTheory
