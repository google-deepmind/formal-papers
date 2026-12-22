module

public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.LocalFiniteness

/-!
# Poisson Random Measure Convergence via Joint Falling-Factorial Moments

This module bridges multivariate falling-factorial moment Poisson convergence
(`PaperLib.Probability.Distributions.PoissonFactorialLimit`), Kallenberg's Laplace vague
convergence theorem (`PaperLib.Probability.RandomMeasure.VagueConvergence`), and `TauCeti`'s
Poisson random measure law (`MeasureTheory.Measure.poissonLaw`).

## Main declarations

* `MeasureTheory.Measure.toLocallyFiniteMeasure` (`_def`, `_of_isLocallyFiniteMeasure`,
  `toMeasure_toLocallyFiniteMeasure`, `_eq_zero`, `measurable_toLocallyFiniteMeasure`).
* `MeasureTheory.Measure.poissonLocallyFiniteLaw`, `ae_isLocallyFiniteMeasure_poissonLaw`,
  `map_toMeasure_poissonLocallyFiniteLaw`, `isPoissonRandomMeasure_poissonLocallyFiniteLaw`,
  `laplaceFunctional_poissonLocallyFiniteLaw`, `integral_exp_neg_poissonLocallyFiniteLaw`.
* `ProbabilityTheory.tendsto_integral_exp_neg_sum_of_tendsto_joint_factorialMoment`,
  `ProbabilityTheory.tendsto_laplace_poisson_of_tendsto_joint_factorialMoment`, and
  `tendsto_poissonLocallyFiniteLaw_of_tendsto_joint_factorialMoment`
  (in `ProbabilityTheory`).
* `MeasureTheory.exists_disjoint_rect_partition_of_compact`.
* `ProbabilityTheory.tendsto_binomial_dirac_poissonLocallyFiniteLaw`.

## References

* Renjie Feng, Dong Yao, *Smallest distances between zeros of Gaussian analytic functions*,
  arXiv:2604.26316 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace MeasureTheory

namespace Measure

/-! ### Projection to `LocallyFiniteMeasure` and the canonical Poisson law -/

section ToLocallyFinite

variable (X : Type*) [TopologicalSpace X] [MeasurableSpace X]

/-- Projection from `Measure X` to `LocallyFiniteMeasure X`, preserving locally finite measures
and sending non-locally-finite measures to `0`. -/
def toLocallyFiniteMeasure (μ : Measure X) : LocallyFiniteMeasure X :=
  @dite _ (IsLocallyFiniteMeasure μ) (Classical.propDecidable _) (fun h ↦ ⟨μ, h⟩) (fun _ ↦ 0)

/-- Definitional characterization of `Measure.toLocallyFiniteMeasure`. -/
theorem toLocallyFiniteMeasure_def (μ : Measure X) [Decidable (IsLocallyFiniteMeasure μ)] :
    toLocallyFiniteMeasure X μ = if h : IsLocallyFiniteMeasure μ then ⟨μ, h⟩ else 0 := by
  by_cases h : IsLocallyFiniteMeasure μ
  · simp [toLocallyFiniteMeasure, h]; rfl
  · simp [toLocallyFiniteMeasure, h]

/-- On a locally finite measure `μ`, `toLocallyFiniteMeasure` returns `⟨μ, h⟩`. -/
@[simp]
theorem toLocallyFiniteMeasure_of_isLocallyFiniteMeasure (μ : Measure X)
    [h : IsLocallyFiniteMeasure μ] : toLocallyFiniteMeasure X μ = ⟨μ, h⟩ := by
  simp [toLocallyFiniteMeasure, h]; rfl

/-- Coercing `toLocallyFiniteMeasure X μ` back to `Measure X` recovers `μ` when locally finite. -/
@[norm_cast]
theorem toMeasure_toLocallyFiniteMeasure (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    ((toLocallyFiniteMeasure X μ : LocallyFiniteMeasure X) : Measure X) = μ := by simp; rfl

/-- A non-locally-finite measure is sent to `0` by `toLocallyFiniteMeasure`. -/
theorem toLocallyFiniteMeasure_eq_zero {μ : Measure X} (h : ¬ IsLocallyFiniteMeasure μ) :
    toLocallyFiniteMeasure X μ = 0 := by simp [toLocallyFiniteMeasure, h]

/-- On an LCSC Hausdorff Borel space `X`, `Measure.toLocallyFiniteMeasure X` is measurable. -/
@[fun_prop]
theorem measurable_toLocallyFiniteMeasure [SecondCountableTopology X] [LocallyCompactSpace X]
    [T2Space X] [BorelSpace X] : Measurable (toLocallyFiniteMeasure X) := by
  classical
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure, show (fun μ : Measure X ↦
      ((toLocallyFiniteMeasure X μ : LocallyFiniteMeasure X) : Measure X)) =
      fun μ : Measure X ↦ if IsLocallyFiniteMeasure μ then μ else 0 from funext fun μ ↦ by
    by_cases h : IsLocallyFiniteMeasure μ
    · simp [h]; rfl
    · simp [toLocallyFiniteMeasure_eq_zero X h, h]]
  exact Measurable.ite measurableSet_isLocallyFiniteMeasure measurable_id measurable_const

end ToLocallyFinite

section PoissonLocallyFiniteDef

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]

/-- Canonical Poisson random measure law on `LocallyFiniteMeasure X` with intensity `Λ`. -/
def poissonLocallyFiniteLaw (Λ : Measure X) [IsLocallyFiniteMeasure Λ] :
    ProbabilityMeasure (LocallyFiniteMeasure X) :=
  ProbabilityMeasure.map (⟨Λ.poissonLaw, inferInstance⟩ : ProbabilityMeasure (Measure X))
    (toLocallyFiniteMeasure X)

/-- Definitional unfolding of `Measure.poissonLocallyFiniteLaw`. -/
theorem poissonLocallyFiniteLaw_def (Λ : Measure X) [IsLocallyFiniteMeasure Λ] :
    Λ.poissonLocallyFiniteLaw =
      ProbabilityMeasure.map (⟨Λ.poissonLaw, inferInstance⟩ : ProbabilityMeasure (Measure X))
        (toLocallyFiniteMeasure X) := rfl

end PoissonLocallyFiniteDef

section PoissonLocallyFinite

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Almost every realization under `Λ.poissonLaw` is locally finite when `Λ` is locally finite. -/
theorem ae_isLocallyFiniteMeasure_poissonLaw (Λ : Measure X) [IsLocallyFiniteMeasure Λ] :
    ∀ᵐ μ ∂Λ.poissonLaw, IsLocallyFiniteMeasure μ := by
  have : IsFiniteMeasureOnCompacts (Λ.poissonLaw.bind (id : Measure X → Measure X)) := by
    rw [Measure.bind, Measure.map_id, join_poissonLaw]; infer_instance
  exact Λ.poissonLaw.ae_isLocallyFiniteMeasure_of_bind (N := id) aemeasurable_id

/-- Pushing `Λ.poissonLocallyFiniteLaw` forward recovers `Λ.poissonLaw`. -/
theorem map_toMeasure_poissonLocallyFiniteLaw (Λ : Measure X) [IsLocallyFiniteMeasure Λ] :
    (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)).map
        LocallyFiniteMeasure.toMeasure = Λ.poissonLaw := by
  have hdef : (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)) =
      Λ.poissonLaw.map (toLocallyFiniteMeasure X) := rfl
  rw [hdef, Measure.map_map LocallyFiniteMeasure.measurable_toMeasure
    (measurable_toLocallyFiniteMeasure X)]
  have hae : (LocallyFiniteMeasure.toMeasure ∘ toLocallyFiniteMeasure X) =ᵐ[Λ.poissonLaw] id :=
    (ae_isLocallyFiniteMeasure_poissonLaw Λ).mono fun μ _ ↦ by simp; rfl
  rw [Measure.map_congr hae, Measure.map_id]

/-- Tautological random measure under `Λ.poissonLocallyFiniteLaw` is Poisson with intensity `Λ`.
-/
theorem isPoissonRandomMeasure_poissonLocallyFiniteLaw (Λ : Measure X)
    [IsLocallyFiniteMeasure Λ] :
    TauCeti.Probability.IsPoissonRandomMeasure
      (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X))
      LocallyFiniteMeasure.toMeasure Λ := by
  refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
    LocallyFiniteMeasure.measurable_toMeasure fun f hf ↦ ?_
  have h := Measure.laplaceFunctional_map
    (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X))
    LocallyFiniteMeasure.measurable_toMeasure measurable_id hf
  simp only [Function.id_comp, map_toMeasure_poissonLocallyFiniteLaw] at h
  exact h.symm.trans (Λ.laplaceFunctional_poissonLaw hf)

/-- Extended-valued Laplace functional of `Λ.poissonLocallyFiniteLaw`. -/
theorem laplaceFunctional_poissonLocallyFiniteLaw (Λ : Measure X) [IsLocallyFiniteMeasure Λ]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)).laplaceFunctional
        LocallyFiniteMeasure.toMeasure f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) :=
  (isPoissonRandomMeasure_poissonLocallyFiniteLaw Λ).laplaceFunctional_eq_expNeg hf

private lemma integrable_exp_neg_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Integrable (fun x ↦ Real.exp (- f x)) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp_aemeasurable hf_meas.neg
    ).aestronglyMeasurable 1 (hf_nn.mono fun _ hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

/-- Real-valued Laplace functional of `Λ.poissonLocallyFiniteLaw` on nonnegative `f : C_c(X, ℝ)`.
-/
theorem integral_exp_neg_poissonLocallyFiniteLaw (Λ : Measure X) [IsLocallyFiniteMeasure Λ]
    {f : C_c(X, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    ∫ μ : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(μ : Measure X))
        ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)) =
      Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂Λ) := by
  let g : X → ℝ := fun x ↦ 1 - Real.exp (- f x)
  have hg_int : Integrable g Λ := (by fun_prop : Continuous g).integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_left (g := fun t : ℝ ↦ 1 - Real.exp (-t)) (by simp))
  have hg_nn (x : X) : 0 ≤ g x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x)))
  have hexp_nn {t : ℝ} (ht : 0 ≤ t) :
      (ENNReal.expNeg (ENNReal.ofReal t) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht, ENNReal.expNeg_coe,
      ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
    congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hLHS_int : Integrable (fun μ : LocallyFiniteMeasure X ↦
      Real.exp (- ∫ x, f x ∂(μ : Measure X)))
      (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)) :=
    Integrable.of_bound
      (LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
  have hLHS_eq : ENNReal.ofReal (∫ μ : LocallyFiniteMeasure X,
        Real.exp (- ∫ x, f x ∂(μ : Measure X))
        ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X))) =
      (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)).laplaceFunctional
        LocallyFiniteMeasure.toMeasure (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hLHS_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      Measure.laplaceFunctional_def]
    refine lintegral_congr fun μ ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ hf),
      hexp_nn (integral_nonneg hf)]
  have hRHS_eq :
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (- ∫ x, g x ∂Λ)) := by
    have hpt (x : X) :
        1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞) = ENNReal.ofReal (g x) := by
      rw [hexp_nn (hf x), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    simp_rw [hpt]; rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
      hexp_nn (integral_nonneg hg_nn)]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp (hLHS_eq.trans
      ((laplaceFunctional_poissonLocallyFiniteLaw Λ f.continuous.measurable.ennreal_ofReal).trans
        hRHS_eq))

end PoissonLocallyFinite

end Measure

/-! ### Compact metric and product-space rectangle partitions -/

section RectPartition

private lemma exists_disjoint_ball_partition_of_compact {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {K : Set Y} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (U : Fin m → Set Y),
      Pairwise (Disjoint on U) ∧ (∀ j, MeasurableSet (U j) ∧ U j ⊆ K) ∧
      (⋃ j, U j = K) ∧ (∀ j, ∀ y₁ ∈ U j, ∀ y₂ ∈ U j, dist y₁ y₂ < δ) := by
  classical
  obtain ⟨s, _, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image (fun y _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self (by positivity : 0 < δ / 2)))
  let e := hs_fin.toFinset.equivFin
  let M := hs_fin.toFinset.card
  let S : ℕ → Set Y := fun r ↦
    if hr : r < M then K ∩ Metric.ball (e.symm ⟨r, hr⟩ : Y) (δ / 2) else ∅
  let U : Fin M → Set Y := fun j ↦ disjointed S j.val
  have hS_meas (r : ℕ) : MeasurableSet (S r) := by
    dsimp only [S]; split_ifs
    exacts [hK.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet, MeasurableSet.empty]
  have hU_sub (j : Fin M) : U j ⊆ K ∩ Metric.ball (e.symm j : Y) (δ / 2) := by
    simpa [S, j.isLt] using disjointed_subset S j.val
  refine ⟨M, U, fun i j hij ↦ disjoint_disjointed S (Fin.val_ne_of_ne hij),
    fun j ↦ ⟨MeasurableSet.disjointed hS_meas j.val,
        (hU_sub j).trans Set.inter_subset_left⟩, ?_, ?_⟩
  · apply Set.Subset.antisymm (iUnion_subset fun j ↦ (hU_sub j).trans Set.inter_subset_left)
    intro y hyK
    have hy_union : y ∈ ⋃ r : ℕ, S r := by
      obtain ⟨c, hcs, hyc⟩ := Set.mem_iUnion₂.mp (hs_cov hyK)
      let i := e ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
      refine Set.mem_iUnion.mpr ⟨i.val, ?_⟩
      dsimp only [S]; split_ifs with hi
      · exact ⟨hyK, by simpa [show (e.symm i : Y) = c by simp [i]] using hyc⟩
      · exact absurd i.isLt hi
    rw [← iUnion_disjointed] at hy_union; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy_union
    have hrM : r < M := by
      by_contra hge
      have hsub := disjointed_subset S r
      rw [show S r = ∅ by simp [S, hge]] at hsub; exact hsub hr
    exact Set.mem_iUnion.mpr ⟨⟨r, hrM⟩, hr⟩
  · intro j y₁ hy₁ y₂ hy₂
    have h1 : dist y₁ (e.symm j : Y) < δ / 2 := (hU_sub j hy₁).2
    have h2 : dist y₂ (e.symm j : Y) < δ / 2 := (hU_sub j hy₂).2
    linarith [dist_triangle y₁ (e.symm j : Y) y₂, dist_comm (e.symm j : Y) y₂]

private lemma exists_disjoint_measurable_partition_of_compact {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : C_c(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (B : Fin m → Set X),
      Pairwise (Disjoint on B) ∧ (∀ j, MeasurableSet (B j) ∧ B j ⊆ tsupport f) ∧
      (⋃ j, B j = tsupport f) ∧ (∀ j, ∀ x ∈ B j, ∀ y ∈ B j, |f x - f y| ≤ ε) := by
  have hK : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε hε
  obtain ⟨m, B, hdisj, hB, hunion, hdist⟩ := exists_disjoint_ball_partition_of_compact hK hδ
  exact ⟨m, B, hdisj, hB, hunion,
    fun j x hx y hy ↦ (huc x ((hB j).2 hx) y ((hB j).2 hy) (hdist j x hx y hy)).le⟩

/-- Disjoint Borel rectangle partition of `[0, a] × K_Y ⊇ tsupport f` on `Set.Ici (0 : ℝ) × Y`
for any metric space `Y` and `f : C_c(Set.Ici (0 : ℝ) × Y, ℝ)`. -/
theorem exists_disjoint_rect_partition_of_compact {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (f : C_c(Set.Ici (0 : ℝ) × Y, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Set.Ici (0 : ℝ)) (K_Y : Set Y) (m : ℕ)
      (A : Fin m → Set (Set.Ici (0 : ℝ))) (U : Fin m → Set Y),
      (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) < a ∧ IsCompact K_Y ∧
      tsupport f ⊆ Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) a ×ˢ K_Y ∧
      (⋃ j, A j ×ˢ U j = Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) a ×ˢ K_Y) ∧
      Pairwise (Disjoint on fun j ↦ A j ×ˢ U j) ∧
      (∀ j, ((∃ b : Set.Ici (0 : ℝ), (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) < b ∧
          A j = Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) b) ∨
        (∃ a' b' : Set.Ici (0 : ℝ), a' < b' ∧ A j = Set.Ioc a' b')) ∧
        MeasurableSet (U j)) ∧
      (∀ j, ∀ x ∈ A j ×ˢ U j, ∀ y ∈ A j ×ˢ U j, |f x - f y| ≤ ε) := by
  classical
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  let K₁ : Set ℝ := (fun p : Set.Ici (0 : ℝ) × Y ↦ (p.1 : ℝ)) '' K
  have hK₁ : IsCompact K₁ := hK.image (continuous_subtypeVal.comp continuous_fst)
  let aR : ℝ := if K₁.Nonempty then max (sSup K₁) 0 + 1 else 1
  have haR_pos : 0 < aR := by
    dsimp only [aR]; split_ifs; exacts [by linarith [le_max_right (sSup K₁) 0], zero_lt_one]
  let a : Set.Ici (0 : ℝ) := ⟨aR, haR_pos.le⟩
  let K_Y : Set Y := Prod.snd '' K
  have hK_Y : IsCompact K_Y := hK.image continuous_snd
  have hK_sub : K ⊆ Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) a ×ˢ K_Y := by
    rintro ⟨t, y⟩ hty; refine ⟨⟨t.property, ?_⟩, ⟨(t, y), hty, rfl⟩⟩
    change (t : ℝ) ≤ aR; have hmem : (t : ℝ) ∈ K₁ := ⟨(t, y), hty, rfl⟩
    dsimp only [aR]; split_ifs with hne
    · linarith [le_csSup hK₁.bddAbove hmem, le_max_left (sSup K₁) 0]
    · exact absurd ⟨(t : ℝ), hmem⟩ hne
  have hIcc_comp : IsCompact (Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) a) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hIcc_comp.prod hK_Y).uniformContinuousOn_of_continuous f.continuous.continuousOn) ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (show 0 < δ / (aR + 1) by positivity)
  let N := N0 + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_lt : aR / N < δ := by
    have h1 : 1 / (N : ℝ) < δ / (aR + 1) := by simpa [N] using hN0
    calc aR / N = aR * (1 / (N : ℝ)) := by ring
      _ ≤ (aR + 1) * (1 / (N : ℝ)) := by gcongr; linarith
      _ < (aR + 1) * (δ / (aR + 1)) := by gcongr
      _ = δ := by field_simp
  let pt (k : ℕ) : Set.Ici (0 : ℝ) :=
    ⟨(k : ℝ) * (aR / N), mul_nonneg (Nat.cast_nonneg k) (div_nonneg haR_pos.le hN_pos.le)⟩
  have hpt_strict : StrictMono pt := fun i j hij ↦
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos haR_pos hN_pos)
  have hpt0 : pt 0 = ⟨0, le_rfl⟩ := by ext; simp [pt]
  have hptN : pt N = a := by ext; change (N : ℝ) * (aR / N) = aR; field_simp
  let I : Fin N → Set (Set.Ici (0 : ℝ)) := fun i ↦
    if i.val = 0 then Set.Icc (pt 0) (pt 1) else Set.Ioc (pt i.val) (pt (i.val + 1))
  have hI_form (i : Fin N) : (∃ b, (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) < b ∧
        I i = Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) b) ∨
      (∃ a' b', a' < b' ∧ I i = Set.Ioc a' b') := by
    dsimp only [I]; split_ifs with h0
    · exact Or.inl ⟨pt 1, hpt0 ▸ hpt_strict zero_lt_one, by rw [hpt0]⟩
    · exact Or.inr ⟨pt i.val, pt (i.val + 1), hpt_strict (Nat.lt_succ_self _), rfl⟩
  have hI_sub (i : Fin N) : I i ⊆ Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) a := by
    intro t ht; dsimp only [I] at ht; rw [← hpt0, ← hptN]; split_ifs at ht
    · exact ⟨ht.1, ht.2.trans (hpt_strict.monotone (by omega : 1 ≤ N))⟩
    · exact ⟨(hpt_strict.monotone (Nat.zero_le _)).trans ht.1.le,
        ht.2.trans (hpt_strict.monotone (Nat.succ_le_of_lt i.isLt))⟩
  have hI_union : ⋃ i : Fin N, I i = Set.Icc (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) a := by
    apply Set.Subset.antisymm (iUnion_subset hI_sub)
    intro t ht; rw [← hpt0, ← hptN] at ht
    have hrec : ∀ k : ℕ, k < N → t ≤ pt (k + 1) → ∃ i : Fin N, t ∈ I i := by
      intro k; induction k with
      | zero => intro hk hle; exact ⟨⟨0, hk⟩, by simp [I, ht.1, hle]⟩
      | succ k ih =>
        intro hk hle; by_cases hle' : t ≤ pt (k + 1)
        · exact ih (Nat.lt_of_succ_lt hk) hle'
        · exact ⟨⟨k + 1, hk⟩, by simp [I, lt_of_not_ge hle', hle]⟩
    obtain ⟨i, hi⟩ := hrec N0 (by omega) (by simpa [N] using ht.2)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hI_disj : Pairwise (Disjoint on I) := by
    have haux {i j : Fin N} (hlt : i.val < j.val) : Disjoint (I i) (I j) := by
      rw [Set.disjoint_left]; intro t hti htj
      have hti_le : t ≤ pt (i.val + 1) := by
        dsimp only [I] at hti; split_ifs at hti with h0; exacts [by simpa [h0] using hti.2, hti.2]
      have htj_gt : pt j.val < t := by
        dsimp only [I] at htj; split_ifs at htj with h0; exacts [by omega, htj.1]
      exact (not_le_of_gt htj_gt) (hti_le.trans (hpt_strict.monotone hlt))
    intro i j hij; rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    exacts [haux hlt, False.elim (hij (Fin.ext heq)), (haux hgt).symm]
  have hI_dist (i : Fin N) (t₁ t₂ : Set.Ici (0 : ℝ)) (ht₁ : t₁ ∈ I i) (ht₂ : t₂ ∈ I i) :
      dist t₁ t₂ < δ := by
    have hb (t : Set.Ici (0 : ℝ)) (ht : t ∈ I i) :
        (pt i.val : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (pt (i.val + 1) : ℝ) := by
      dsimp only [I] at ht; split_ifs at ht with h0
      · simpa [h0] using ht
      · exact ⟨ht.1.le, ht.2⟩
    have hsub : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ (pt (i.val + 1) : ℝ) - (pt i.val : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith [(hb t₁ ht₁).2, (hb t₂ ht₂).1],
        by linarith [(hb t₂ ht₂).2, (hb t₁ ht₁).1]⟩
    have hgap : (pt (i.val + 1) : ℝ) - (pt i.val : ℝ) = aR / N := by
      change ((i.val + 1 : ℕ) : ℝ) * (aR / N) - (i.val : ℝ) * (aR / N) = aR / N; push_cast; ring
    rw [Subtype.dist_eq, Real.dist_eq]; linarith
  obtain ⟨M, V, hV_disj, hV_prop, hV_union, hV_dist⟩ :=
    exists_disjoint_ball_partition_of_compact hK_Y hδ
  let e := finProdFinEquiv (m := N) (n := M)
  refine ⟨a, K_Y, N * M, fun j ↦ I (e.symm j).1, fun j ↦ V (e.symm j).2,
    haR_pos, hK_Y, hK_sub, ?_, ?_, fun j ↦ ⟨hI_form _, (hV_prop _).1⟩, ?_⟩
  · apply Set.Subset.antisymm (iUnion_subset fun j ↦ Set.prod_mono (hI_sub _) (hV_prop _).2)
    rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [← hI_union] at ht; rw [← hV_union] at hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨e (i, r), by simp [hi, hr]⟩
  · intro j₁ j₂ hj; have hne : e.symm j₁ ≠ e.symm j₂ := e.symm.injective.ne hj
    by_cases h1 : (e.symm j₁).1 = (e.symm j₂).1
    · exact Set.disjoint_prod.mpr (Or.inr (hV_disj fun h ↦ hne (Prod.ext h1 h)))
    · exact Set.disjoint_prod.mpr (Or.inl (hI_disj h1))
  · intro j x hx y hy
    have hdist : dist x y < δ := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨hI_dist _ _ _ hx.1 hy.1, hV_dist _ _ hx.2 _ hy.2⟩
    exact (huc x (Set.prod_mono (hI_sub _) (hV_prop _).2 hx)
      y (Set.prod_mono (hI_sub _) (hV_prop _).2 hy) hdist).le

end RectPartition

end MeasureTheory

/-! ### Joint Laplace convergence and vague Poisson convergence -/

namespace ProbabilityTheory

section JointLaplace

private lemma integrable_and_integral_indicator_const_nullMeasurableSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : Set Ω} (hE : NullMeasurableSet E P) (c : ℝ) :
    Integrable (E.indicator (fun _ ↦ c)) P ∧ ∫ ω, E.indicator (fun _ ↦ c) ω ∂P = c * P.real E := by
  obtain ⟨t, ht_meas, ht_ae⟩ := hE
  have hind : E.indicator (fun _ ↦ c) =ᵐ[P] t.indicator (fun _ ↦ c) :=
    ht_ae.mono fun ω hω ↦ by by_cases h : ω ∈ t <;> simp [hω, h]
  refine ⟨((integrable_const c).indicator ht_meas).congr hind.symm, ?_⟩
  rw [integral_congr_ae hind, integral_indicator ht_meas, setIntegral_const, smul_eq_mul,
    mul_comm, Measure.real, Measure.real, measure_congr ht_ae]

private lemma tendsto_sum_poissonMeasure_real_mul_exp (y : ℝ≥0) (c : ℝ) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        (poissonMeasure y).real {k} * Real.exp (-c * (k : ℝ)))
      atTop (𝓝 (Real.exp (-(y : ℝ) * (1 - Real.exp (-c))))) := by
  have hsum := NormedSpace.expSeries_div_hasSum_exp ((y : ℝ) * Real.exp (-c))
  rw [← Real.exp_eq_exp_ℝ] at hsum
  have hlim := hsum.tendsto_sum_nat.const_mul (Real.exp (-(y : ℝ)))
  rw [← Real.exp_add, show -(y : ℝ) + (y : ℝ) * Real.exp (-c) = -(y : ℝ) * (1 - Real.exp (-c)) by
    ring] at hlim
  refine hlim.congr fun K ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [poissonMeasure_real_singleton, mul_pow, show Real.exp (-c) ^ k = Real.exp (-c * (k : ℝ)) by
    rw [← Real.exp_natCast_mul]; ring_nf]; ring

/-- **Joint Laplace transform convergence from joint falling-factorial moments** over an arbitrary
filter `l` and varying probability spaces `(Ω i, P i)`. -/
theorem tendsto_integral_exp_neg_sum_of_tendsto_joint_factorialMoment
    {ι : Type*} {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {l : Filter ι}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {m : ℕ} {Z : ∀ i, Fin m → Ω i → ℕ} {y : Fin m → ℝ≥0} {c : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hZ : ∀ i j, AEMeasurable (Z i j) (P i))
    (hint : ∀ r : Fin m → ℕ, ∀ᶠ i in l,
      Integrable (fun ω ↦ ∏ j : Fin m, (descPochhammer ℝ (r j)).eval (Z i j ω : ℝ)) (P i))
    (hfac : ∀ r : Fin m → ℕ, Tendsto
      (fun i ↦ ∫ ω, (∏ j : Fin m, (descPochhammer ℝ (r j)).eval (Z i j ω : ℝ)) ∂(P i))
      l (𝓝 (∏ j : Fin m, (y j : ℝ) ^ (r j)))) :
    Tendsto (fun i ↦ ∫ ω, Real.exp (- ∑ j : Fin m, c j * (Z i j ω : ℝ)) ∂(P i)) l
      (𝓝 (∏ j : Fin m, Real.exp (- (y j : ℝ) * (1 - Real.exp (- c j))))) := by
  classical
  let L : ℝ := ∏ j : Fin m, Real.exp (- (y j : ℝ) * (1 - Real.exp (- c j)))
  let g (q : Fin m → ℕ) : ℝ := Real.exp (- ∑ j : Fin m, c j * (q j : ℝ))
  have hg_nn (q : Fin m → ℕ) : 0 ≤ g q := (Real.exp_pos _).le
  have hg_le1 (q : Fin m → ℕ) : g q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (Nat.cast_nonneg _)))
  have hL_trunc : Tendsto (fun K : ℕ ↦ ∑ q : Fin m → Fin K,
      g (fun j ↦ (q j : ℕ)) * ∏ j : Fin m, (poissonMeasure (y j)).real {(q j : ℕ)})
      atTop (𝓝 L) := by
    refine (tendsto_finsetProd Finset.univ fun j _ ↦
      tendsto_sum_poissonMeasure_real_mul_exp (y j) (c j)).congr fun K ↦ ?_
    simp_rw [← Fin.sum_univ_eq_sum_range]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [g, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [neg_mul]; ring
  have hsum_lim := fun R ↦ tendsto_factorialMoment_sum_of_tendsto_joint_factorialMoment
    Finset.univ (fun r _ ↦ hint r) (fun r _ ↦ hfac r) R
  have hW_meas (i : ι) : AEMeasurable (fun ω ↦ ∑ j : Fin m, Z i j ω) (P i) :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hZ i j
  have hW_dist := tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment hW_meas
    (fun R ↦ (hsum_lim R).1) (fun R ↦ (hsum_lim R).2)
  have htail_lim : Tendsto (fun K : ℕ ↦ (poissonMeasure (∑ j : Fin m, y j)).real (Set.Ici K))
      atTop (𝓝 0) := by
    have hcomp (K : ℕ) : (poissonMeasure (∑ j : Fin m, y j)).real (Set.Ici K) =
        1 - ∑ n ∈ Finset.range K, (poissonMeasure (∑ j : Fin m, y j)).real {n} := by
      have hadd := measureReal_add_measureReal_compl
        (μ := poissonMeasure (∑ j : Fin m, y j)) (Finset.measurableSet (Finset.range K))
      rw [probReal_univ, show (Finset.range K : Set ℕ)ᶜ = Set.Ici K by ext n; simp,
        ← sum_measureReal_singleton] at hadd; linarith
    have hhas : HasSum (fun n : ℕ ↦ (poissonMeasure (∑ j : Fin m, y j)).real {n}) 1 := by
      simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure (∑ j : Fin m, y j)
    simpa only [hcomp, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hhas.tendsto_sum_nat
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨K, hK1, hK_tail, hK_trunc⟩ := ((eventually_ge_atTop 1).and
    ((htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).and
      (Metric.tendsto_nhds.mp hL_trunc (δ / 4) (by positivity)))).exists
  have hW_tail := (tendstoInDistribution_nat_iff_forall_tendsto_probReal_Ici hW_meas
    aemeasurable_id).mp hW_dist K
  let Nbox : ℝ := (Fintype.card (Fin m → Fin K) : ℝ)
  have hNbox_pos : 0 < Nbox := Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨fun _ ↦ ⟨0, hK1⟩⟩)
  have hbox_ev : ∀ᶠ i in l, ∀ q : Fin m → Fin K,
      |(P i).real {ω | ∀ j : Fin m, Z i j ω = (q j : ℕ)} -
          ∏ j : Fin m, (poissonMeasure (y j)).real {(q j : ℕ)}| < δ / (4 * Nbox) :=
    eventually_all.mpr fun q ↦ Metric.tendsto_nhds.mp (by
      simpa using tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment Finset.univ
        (fun i j _ ↦ hZ i j) (fun r _ ↦ hint r) (fun r _ ↦ hfac r) (fun j ↦ (q j : ℕ)))
      (δ / (4 * Nbox)) (by positivity)
  filter_upwards [hbox_ev, hW_tail.eventually (gt_mem_nhds hK_tail)] with i hi_box hi_tail
  let F : Ω i → ℝ := fun ω ↦ Real.exp (- ∑ j : Fin m, c j * (Z i j ω : ℝ))
  have hF_le1 (ω : Ω i) : F ω ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (Nat.cast_nonneg _)))
  have hF_int : Integrable F (P i) := Measure.integrable_exp_neg_of_nonneg
    (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      aemeasurable_const.mul (Measurable.of_discrete.comp_aemeasurable (hZ i j)))
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (Nat.cast_nonneg _))
  let A (q : Fin m → Fin K) : Set (Ω i) := {ω | ∀ j : Fin m, Z i j ω = (q j : ℕ)}
  have hA_nm (q : Fin m → Fin K) : NullMeasurableSet (A q) (P i) := by
    rw [show A q = ⋂ j : Fin m, Z i j ⁻¹' {(q j : ℕ)} by ext ω; simp [A]]
    exact NullMeasurableSet.iInter fun j ↦ (hZ i j).nullMeasurable (measurableSet_singleton _)
  let E : Set (Ω i) := {ω | ∀ j : Fin m, Z i j ω < K}
  have hE_eq : E = ⋃ q : Fin m → Fin K, A q := by
    ext ω; simp only [E, A, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun j ↦ ⟨Z i j ω, h j⟩, fun _ ↦ rfl⟩, fun ⟨q, hq⟩ j ↦ by simp [hq j]⟩
  have hA_disj : Pairwise (Disjoint on A) := fun q₁ q₂ hq ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    exact hq (funext fun j ↦ Fin.ext ((h1 j).symm.trans (h2 j)))
  let Fbox : Ω i → ℝ := fun ω ↦
    ∑ q : Fin m → Fin K, (A q).indicator (fun _ ↦ g (fun j ↦ (q j : ℕ))) ω
  let Ftail : Ω i → ℝ := Eᶜ.indicator F
  have hF_split : F = fun ω ↦ Fbox ω + Ftail ω := funext fun ω ↦ by
    by_cases hω : ω ∈ E
    · obtain ⟨q₀, hq₀⟩ := Set.mem_iUnion.mp (hE_eq ▸ hω)
      have hsum : Fbox ω = g (fun j ↦ (q₀ j : ℕ)) := by
        dsimp only [Fbox]
        rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ by
          simp [show ω ∉ A q from fun hq ↦ Set.disjoint_left.mp (hA_disj hne) hq hq₀]) (by simp)]
        simp [hq₀]
      have hFq₀ : F ω = g (fun j ↦ (q₀ j : ℕ)) := by
        simp only [F, g]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by simp [hq₀ j]
      simp [Ftail, hω, hsum, hFq₀]
    · have hbox0 : Fbox ω = 0 := Finset.sum_eq_zero fun q _ ↦ by
        simp [show ω ∉ A q from fun hq ↦ hω (hE_eq ▸ Set.mem_iUnion.mpr ⟨q, hq⟩)]
      simp [Ftail, hω, hbox0]
  have hbox_each (q : Fin m → Fin K) :=
    integrable_and_integral_indicator_const_nullMeasurableSet (hA_nm q) (g (fun j ↦ (q j : ℕ)))
  have hbox_int : Integrable Fbox (P i) :=
    integrable_finsetSum Finset.univ fun q _ ↦ (hbox_each q).1
  have htail_int : Integrable Ftail (P i) :=
    (hF_int.sub hbox_int).congr (ae_of_all _ fun ω ↦ by simp [hF_split])
  have hbox_eq : ∫ ω, Fbox ω ∂(P i) =
      ∑ q : Fin m → Fin K, g (fun j ↦ (q j : ℕ)) * (P i).real (A q) := by
    rw [integral_finsetSum Finset.univ fun q _ ↦ (hbox_each q).1]
    exact Finset.sum_congr rfl fun q _ ↦ (hbox_each q).2
  have htail_bound : ∫ ω, Ftail ω ∂(P i) ≤ (P i).real {ω | K ≤ ∑ j : Fin m, Z i j ω} := by
    have hEc := integrable_and_integral_indicator_const_nullMeasurableSet
      (hE_eq ▸ NullMeasurableSet.iUnion hA_nm).compl (1 : ℝ)
    calc ∫ ω, Ftail ω ∂(P i) ≤ ∫ ω, Eᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P i) :=
          integral_mono htail_int hEc.1 fun ω ↦ by
            by_cases hω : ω ∈ Eᶜ <;> simp [Ftail, hω, hF_le1 ω]
      _ = (P i).real Eᶜ := by rw [hEc.2, one_mul]
      _ ≤ (P i).real {ω | K ≤ ∑ j : Fin m, Z i j ω} := measureReal_mono fun ω hω ↦ by
          simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
          obtain ⟨j, hj⟩ := hω
          exact hj.trans (Finset.single_le_sum (f := fun j ↦ Z i j ω)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  have herr_box : |∫ ω, Fbox ω ∂(P i) - ∑ q : Fin m → Fin K,
      g (fun j ↦ (q j : ℕ)) * ∏ j : Fin m, (poissonMeasure (y j)).real {(q j : ℕ)}| ≤ δ / 4 := by
    rw [hbox_eq, ← Finset.sum_sub_distrib]
    calc |∑ q : Fin m → Fin K, (g (fun j ↦ (q j : ℕ)) * (P i).real (A q) -
            g (fun j ↦ (q j : ℕ)) * ∏ j : Fin m, (poissonMeasure (y j)).real {(q j : ℕ)})|
        ≤ ∑ q : Fin m → Fin K, |g (fun j ↦ (q j : ℕ)) *
            ((P i).real (A q) - ∏ j : Fin m, (poissonMeasure (y j)).real {(q j : ℕ)})| := by
          simpa only [mul_sub] using Finset.abs_sum_le_sum_abs _ Finset.univ
      _ ≤ ∑ _q : Fin m → Fin K, (δ / (4 * Nbox)) := Finset.sum_le_sum fun q _ ↦ by
          rw [abs_mul, abs_of_nonneg (hg_nn _)]
          exact (mul_le_mul (hg_le1 _) (hi_box q).le (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)
      _ = δ / 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change Nbox * (δ / (4 * Nbox)) = δ / 4; field_simp [hNbox_pos.ne']
  rw [Real.dist_eq] at hK_trunc ⊢; change |∫ ω, F ω ∂(P i) - L| < δ
  rw [hF_split, integral_add hbox_int htail_int]
  have h1 : |∫ ω, Fbox ω ∂(P i) - L| < δ / 2 := (abs_sub_le _ (∑ q : Fin m → Fin K,
    g (fun j ↦ (q j : ℕ)) * ∏ j : Fin m, (poissonMeasure (y j)).real {(q j : ℕ)}) L).trans_lt
    (by linarith)
  have htri : |∫ ω, Fbox ω ∂(P i) + ∫ ω, Ftail ω ∂(P i) - L| ≤
      |∫ ω, Fbox ω ∂(P i) - L| + ∫ ω, Ftail ω ∂(P i) := by
    have hnn : 0 ≤ ∫ ω, Ftail ω ∂(P i) :=
      integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
    simpa only [add_sub_right_comm, abs_of_nonneg hnn] using
      abs_add_le (∫ ω, Fbox ω ∂(P i) - L) (∫ ω, Ftail ω ∂(P i))
  linarith

end JointLaplace

section VaguePoisson

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    have hpos : 0 ≤ v - u := sub_nonneg.mpr huv
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
    rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]]
    nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact h1 b a hb hba

private lemma exists_step_approx_of_partition {X : Type*} [TopologicalSpace X] {f : C_c(X, ℝ)}
    (hf : ∀ x, 0 ≤ f x) {m : ℕ} {B : Fin m → Set X} (hB_disj : Pairwise (Disjoint on B))
    (hB_cov : tsupport f ⊆ ⋃ j, B j) {ε : ℝ}
    (hB_osc : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, |f x - f y| ≤ ε) :
    ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j) ∧
      (∀ x : X, |f x - ∑ j : Fin m, (B j).indicator (fun _ ↦ c j) x| ≤
        (tsupport f).indicator (fun _ ↦ ε) x) ∧
      (∀ x : X, |(1 - Real.exp (-f x)) -
          ∑ j : Fin m, (B j).indicator (fun _ ↦ 1 - Real.exp (-c j)) x| ≤
        (tsupport f).indicator (fun _ ↦ ε) x) := by
  classical
  let c : Fin m → ℝ := fun j ↦
    if B j ⊆ tsupport f then if hne : (B j).Nonempty then f hne.some else 0 else 0
  have hc_nn (j : Fin m) : 0 ≤ c j := by
    dsimp only [c]; split_ifs with h1 h2; exacts [hf h2.some, le_rfl, le_rfl]
  have hgen {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0)
      (hψ_lip : ∀ a b, 0 ≤ a → 0 ≤ b → |ψ a - ψ b| ≤ |a - b|) (x : X) :
      |ψ (f x) - ∑ j : Fin m, (B j).indicator (fun _ ↦ ψ (c j)) x| ≤
        (tsupport f).indicator (fun _ ↦ ε) x := by
    by_cases hx : x ∈ tsupport f
    · rw [Set.indicator_of_mem hx]; obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hB_cov hx)
      have hsum : (∑ j : Fin m, (B j).indicator (fun _ ↦ ψ (c j)) x) = ψ (c j₀) := by
        rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
          simp [show x ∉ B j from fun hj ↦ Set.disjoint_left.mp (hB_disj hne) hj hj₀]) (by simp)]
        simp [hj₀]
      rw [hsum]; refine (hψ_lip (f x) (c j₀) (hf x) (hc_nn j₀)).trans ?_
      dsimp only [c]; split_ifs with hsub hne
      · exact hB_osc j₀ x hj₀ hne.some hne.some_mem
      · exact False.elim (hne ⟨x, hj₀⟩)
      · obtain ⟨y₀, hy₀B, hy₀n⟩ := Set.not_subset.mp hsub
        simpa [image_eq_zero_of_notMem_tsupport hy₀n] using hB_osc j₀ x hj₀ y₀ hy₀B
    · rw [Set.indicator_of_notMem hx]
      have hsum0 : (∑ j : Fin m, (B j).indicator (fun _ ↦ ψ (c j)) x) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hxj : x ∈ B j
          · have hnsub : ¬ (B j ⊆ tsupport f) := fun hsub ↦ hx (hsub hxj)
            have hcj0 : c j = 0 := by simp [c, show (B j ⊆ tsupport f) = False from eq_false hnsub]
            simp [hxj, hcj0, hψ0]
          · simp [hxj]
      simp [image_eq_zero_of_notMem_tsupport hx, hψ0, hsum0]
  refine ⟨c, hc_nn, hgen (ψ := id) rfl (fun _ _ _ _ ↦ le_rfl),
    hgen (ψ := fun t : ℝ ↦ 1 - Real.exp (-t)) (by simp) fun a b ha hb ↦ ?_⟩
  rw [show (1 - Real.exp (-a)) - (1 - Real.exp (-b)) =
    -(Real.exp (-a) - Real.exp (-b)) by ring, abs_neg]
  exact abs_exp_neg_sub_exp_neg_le ha hb

private lemma abs_exp_neg_integral_sub_sum_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ψ : X → ℝ} (hψ_int : Integrable ψ μ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    {m : ℕ} {B : Fin m → Set X} (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_fin : ∀ j, μ (B j) ≠ ∞) {a : Fin m → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    {K : Set X} (hK_meas : MeasurableSet K) (hK_fin : μ K ≠ ∞) {ε : ℝ}
    (herr : ∀ x, |ψ x - ∑ j, (B j).indicator (fun _ ↦ a j) x| ≤ K.indicator (fun _ ↦ ε) x) :
    |Real.exp (- ∫ x, ψ x ∂μ) - ∏ j, Real.exp (- μ.real (B j) * a j)| ≤ ε * μ.real K := by
  let g : X → ℝ := fun x ↦ ∑ j, (B j).indicator (fun _ ↦ a j) x
  have hg_int : Integrable g μ := integrable_finsetSum Finset.univ fun j _ ↦
    (integrableOn_const (hs := hB_fin j)).integrable_indicator (hB_meas j)
  have hg_eq : ∫ x, g x ∂μ = ∑ j, μ.real (B j) * a j := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrableOn_const (hs := hB_fin j)).integrable_indicator (hB_meas j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_indicator (hB_meas j), setIntegral_const, smul_eq_mul]
  have hg_nn : 0 ≤ ∫ x, g x ∂μ := by
    rw [hg_eq]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg measureReal_nonneg (ha_nn j)
  have hprod : ∏ j, Real.exp (- μ.real (B j) * a j) = Real.exp (- ∫ x, g x ∂μ) := by
    rw [hg_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [neg_mul]
  rw [hprod]
  calc |Real.exp (- ∫ x, ψ x ∂μ) - Real.exp (- ∫ x, g x ∂μ)|
      ≤ |∫ x, ψ x ∂μ - ∫ x, g x ∂μ| := abs_exp_neg_sub_exp_neg_le (integral_nonneg hψ_nn) hg_nn
    _ = |∫ x, (ψ x - g x) ∂μ| := by rw [integral_sub hψ_int hg_int]
    _ ≤ ∫ x, |ψ x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, K.indicator (fun _ ↦ ε) x ∂μ := integral_mono (hψ_int.sub hg_int).norm
        ((integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas) herr
    _ = ε * μ.real K := by rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Laplace functional convergence to a Poisson random measure via joint falling-factorial
moments**: on an LCSC Hausdorff Borel space `X`, if measurable random locally finite measures `ξ n`
have a.s. integer counts on finite-`Λ` `Good` sets, every nonnegative `f : C_c(X, ℝ)` admits
finite disjoint `Good` covers of `tsupport f` with oscillation `≤ ε`, and joint falling-factorial
moments on disjoint finite `Good` families converge to those of `Λ`, then the Laplace functionals
converge to `Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂Λ)`. -/
theorem tendsto_laplace_poisson_of_tendsto_joint_factorialMoment
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {Λ : Measure X} [IsLocallyFiniteMeasure Λ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} (hξ : ∀ n, Measurable (ξ n))
    {Good : Set X → Prop} (hGood_meas : ∀ B, Good B → MeasurableSet B)
    (hInt : ∀ B, Good B → Λ B < ∞ → ∀ n, ∀ᵐ ω ∂(P n), ∃ k : ℕ, (ξ n ω : Measure X) B = k)
    (hPart : ∀ (f : C_c(X, ℝ)), (∀ x, 0 ≤ f x) → ∀ ε > 0,
      ∃ (m : ℕ) (B : Fin m → Set X), Pairwise (Disjoint on B) ∧
        (∀ j, Good (B j) ∧ Λ (B j) < ∞) ∧ tsupport f ⊆ ⋃ j, B j ∧
        ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, |f x - f y| ≤ ε)
    (hFac_int : ∀ (m : ℕ) (B : Fin m → Set X), Pairwise (Disjoint on B) →
      (∀ j, Good (B j) ∧ Λ (B j) < ∞) → ∀ r : Fin m → ℕ, ∀ᶠ n in atTop,
        Integrable (fun ω ↦ ∏ j : Fin m, (descPochhammer ℝ (r j)).eval
          ((⌊((ξ n ω : Measure X) (B j)).toReal⌋₊ : ℕ) : ℝ)) (P n))
    (hFac_lim : ∀ (m : ℕ) (B : Fin m → Set X), Pairwise (Disjoint on B) →
      (∀ j, Good (B j) ∧ Λ (B j) < ∞) → ∀ r : Fin m → ℕ,
        Tendsto (fun n ↦ ∫ ω, (∏ j : Fin m, (descPochhammer ℝ (r j)).eval
          ((⌊((ξ n ω : Measure X) (B j)).toReal⌋₊ : ℕ) : ℝ)) ∂(P n))
          atTop (𝓝 (∏ j : Fin m, (Λ.real (B j)) ^ (r j))))
    (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n)) atTop
      (𝓝 (Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂Λ))) := by
  classical
  have hK_meas : MeasurableSet (tsupport f) := f.hasCompactSupport.isClosed.measurableSet
  have hK_fin : Λ (tsupport f) < ∞ := f.hasCompactSupport.measure_lt_top
  obtain ⟨m₀, B₀, hB₀_disj, hB₀_good, hB₀_cov, -⟩ := hPart f hf 1 zero_lt_one
  let Z₀ (n : ℕ) (j : Fin m₀) (ω : Ω n) : ℕ := ⌊((ξ n ω : Measure X) (B₀ j)).toReal⌋₊
  have hZ₀_one (j : Fin m₀) : (∀ᶠ n in atTop, Integrable (fun ω ↦ (Z₀ n j ω : ℝ)) (P n)) ∧
      Tendsto (fun n ↦ ∫ ω, (Z₀ n j ω : ℝ) ∂(P n)) atTop (𝓝 (Λ.real (B₀ j))) := by
    let r : Fin m₀ → ℕ := Pi.single j 1
    have hprod (n : ℕ) (ω : Ω n) :
        (∏ k : Fin m₀, (descPochhammer ℝ (r k)).eval (Z₀ n k ω : ℝ)) = (Z₀ n j ω : ℝ) := by
      rw [Finset.prod_eq_single j (fun k _ hkj ↦ by simp [r, hkj]) (by simp)]; simp [r]
    have hlim_prod : (∏ k : Fin m₀, (Λ.real (B₀ k)) ^ (r k)) = Λ.real (B₀ j) := by
      rw [Finset.prod_eq_single j (fun k _ hkj ↦ by simp [r, hkj]) (by simp)]; simp [r]
    dsimp only [Z₀] at hprod
    exact ⟨by simpa only [hprod] using hFac_int m₀ B₀ hB₀_disj hB₀_good r,
      by simpa only [hprod, hlim_prod] using hFac_lim m₀ B₀ hB₀_disj hB₀_good r⟩
  have hK_bound_ev : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ (ξ n ω : Measure X).real (tsupport f)) (P n) ∧
      ∫ ω, (ξ n ω : Measure X).real (tsupport f) ∂(P n) ≤ (∑ j : Fin m₀, Λ.real (B₀ j)) + 1 := by
    filter_upwards [eventually_all.mpr fun j ↦ (hZ₀_one j).1, (tendsto_finsetSum Finset.univ
      fun j _ ↦ (hZ₀_one j).2).eventually (Iio_mem_nhds
        (lt_add_one (∑ j : Fin m₀, Λ.real (B₀ j))))] with n hn_int hn_lt
    have hae_Z : ∀ᵐ ω ∂(P n), ∀ j : Fin m₀, (ξ n ω : Measure X) (B₀ j) = (Z₀ n j ω : ℝ≥0∞) :=
      ae_all_iff.mpr fun j ↦ (hInt (B₀ j) (hB₀_good j).1 (hB₀_good j).2 n).mono fun ω ⟨k, hk⟩ ↦
        by simp [Z₀, hk]
    have hae_le : ∀ᵐ ω ∂(P n),
        (ξ n ω : Measure X).real (tsupport f) ≤ ∑ j : Fin m₀, (Z₀ n j ω : ℝ) := by
      filter_upwards [hae_Z] with ω hω
      have hfin_u : (ξ n ω : Measure X) (⋃ j : Fin m₀, B₀ j) < ∞ := by
        rw [measure_iUnion hB₀_disj (fun j ↦ hGood_meas _ (hB₀_good j).1), tsum_fintype]
        exact ENNReal.sum_lt_top.mpr fun j _ ↦ by simp [hω j]
      calc (ξ n ω : Measure X).real (tsupport f)
          ≤ (ξ n ω : Measure X).real (⋃ j : Fin m₀, B₀ j) := measureReal_mono hB₀_cov hfin_u.ne
        _ = ∑ j : Fin m₀, (Z₀ n j ω : ℝ) := by
            simp only [Measure.real, measure_iUnion hB₀_disj
              (fun j ↦ hGood_meas _ (hB₀_good j).1), tsum_fintype, hω,
              ENNReal.toReal_sum (fun _ _ ↦ ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
    have hK_int : Integrable (fun ω ↦ (ξ n ω : Measure X).real (tsupport f)) (P n) :=
      Integrable.mono' (integrable_finsetSum Finset.univ fun j _ ↦ hn_int j)
        (((Measure.measurable_coe hK_meas).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))).ennreal_toReal
          ).aestronglyMeasurable (hae_le.mono fun _ _ ↦ by
            rwa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg])
    refine ⟨hK_int, (integral_mono_ae hK_int
      (integrable_finsetSum Finset.univ fun j _ ↦ hn_int j) hae_le).trans ?_⟩
    rw [integral_finsetSum Finset.univ fun j _ ↦ hn_int j]; exact hn_lt.le
  let M : ℝ := max (Λ.real (tsupport f)) ((∑ j : Fin m₀, Λ.real (B₀ j)) + 1) + 1
  have hM_pos : 0 < M := by positivity
  have hK_le_M : Λ.real (tsupport f) ≤ M :=
    (le_max_left _ ((∑ j : Fin m₀, Λ.real (B₀ j)) + 1)).trans (lt_add_one _).le
  rw [Metric.tendsto_nhds]; intro δ hδ
  let ε : ℝ := δ / (3 * M)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨m, B, hB_disj, hB_good, hB_cov, hB_osc⟩ := hPart f hf ε hε_pos
  obtain ⟨c, hc_nonneg, hc_err, hc_exp_err⟩ :=
    exists_step_approx_of_partition hf hB_disj hB_cov hB_osc
  have hRHS_err : |Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂Λ) -
      ∏ j : Fin m, Real.exp (- Λ.real (B j) * (1 - Real.exp (- c j)))| ≤ ε * M :=
    (abs_exp_neg_integral_sub_sum_le Λ
      ((by fun_prop : Continuous fun x ↦ 1 - Real.exp (- f x)).integrable_of_hasCompactSupport
        (f.hasCompactSupport.comp_left (g := fun t : ℝ ↦ 1 - Real.exp (-t)) (by simp)))
      (fun x ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x))))
      (fun j ↦ hGood_meas _ (hB_good j).1) (fun j ↦ (hB_good j).2.ne)
      (fun j ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hc_nonneg j))))
      hK_meas hK_fin.ne hc_exp_err).trans (mul_le_mul_of_nonneg_left hK_le_M hε_pos.le)
  let Z (n : ℕ) (j : Fin m) (ω : Ω n) : ℕ := ⌊((ξ n ω : Measure X) (B j)).toReal⌋₊
  let y : Fin m → ℝ≥0 := fun j ↦ (Λ (B j)).toNNReal
  have hy_real (j : Fin m) : ((Λ (B j)).toNNReal : ℝ) = Λ.real (B j) := by
    conv_rhs => rw [Measure.real, ← ENNReal.coe_toNNReal (hB_good j).2.ne, ENNReal.coe_toReal]
  have hZ_meas (n : ℕ) (j : Fin m) : AEMeasurable (Z n j) (P n) :=
    (Nat.measurable_floor.comp ((Measure.measurable_coe (hGood_meas _ (hB_good j).1)).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))).ennreal_toReal).aemeasurable
  have hjoint := tendsto_integral_exp_neg_sum_of_tendsto_joint_factorialMoment (Z := Z) (y := y)
    hc_nonneg hZ_meas (hFac_int m B hB_disj hB_good)
    (fun r ↦ by simpa only [Z, y, hy_real] using hFac_lim m B hB_disj hB_good r)
  filter_upwards [hK_bound_ev, Metric.tendsto_nhds.mp hjoint (δ / 3) (by positivity)] with
    n ⟨hK_int, hK_le⟩ hjn
  have hae_Z : ∀ᵐ ω ∂(P n), ∀ j : Fin m, (ξ n ω : Measure X) (B j) = (Z n j ω : ℝ≥0∞) :=
    ae_all_iff.mpr fun j ↦ (hInt (B j) (hB_good j).1 (hB_good j).2 n).mono fun ω ⟨k, hk⟩ ↦
      by simp [Z, hk]
  have hf_int_p : Integrable (fun ω ↦ Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X))) (P n) :=
    Integrable.of_bound ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp
      (hξ n)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
  have hZ_int_p : Integrable (fun ω ↦ Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ))) (P n) :=
    Measure.integrable_exp_neg_of_nonneg
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        aemeasurable_const.mul (Measurable.of_discrete.comp_aemeasurable (hZ_meas n j)))
      (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_nonneg j) (Nat.cast_nonneg _))
  have hae_diff : ∀ᵐ ω ∂(P n), |Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) -
      Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ))| ≤
      ε * (ξ n ω : Measure X).real (tsupport f) := by
    filter_upwards [hae_Z] with ω hω
    have hpt := abs_exp_neg_integral_sub_sum_le (ξ n ω : Measure X) f.integrable hf
      (fun j ↦ hGood_meas _ (hB_good j).1) (fun j ↦ by simp [hω j]) hc_nonneg hK_meas
      f.hasCompactSupport.measure_lt_top.ne hc_err
    have hprod_eq : ∏ j : Fin m, Real.exp (- (ξ n ω : Measure X).real (B j) * c j) =
        Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ)) := by
      rw [← Real.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Measure.real, hω j, mul_comm]
    rwa [hprod_eq] at hpt
  have hLHS_err : |∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n) -
      ∫ ω, Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ)) ∂(P n)| ≤ ε * M := calc
    |∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n) -
        ∫ ω, Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ)) ∂(P n)|
      = |∫ ω, (Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) -
          Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ))) ∂(P n)| := by
        rw [integral_sub hf_int_p hZ_int_p]
    _ ≤ ∫ ω, |Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) -
          Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ))| ∂(P n) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ε * (ξ n ω : Measure X).real (tsupport f) ∂(P n) :=
        integral_mono_ae (hf_int_p.sub hZ_int_p).norm (hK_int.const_mul ε) hae_diff
    _ = ε * ∫ ω, (ξ n ω : Measure X).real (tsupport f) ∂(P n) := integral_const_mul _ _
    _ ≤ ε * M := mul_le_mul_of_nonneg_left
        (hK_le.trans ((le_max_right _ _).trans (lt_add_one _).le)) hε_pos.le
  have hεM : ε * M = δ / 3 := by dsimp only [ε]; field_simp
  rw [Real.dist_eq] at hjn ⊢; dsimp only [y] at hjn; simp only [hy_real] at hjn
  have htri1 := abs_sub_le (∫ ω, Real.exp (- ∫ x, f x ∂(ξ n ω : Measure X)) ∂(P n))
    (∫ ω, Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ)) ∂(P n))
    (Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂Λ))
  have htri2 := abs_sub_le (∫ ω, Real.exp (- ∑ j : Fin m, c j * (Z n j ω : ℝ)) ∂(P n))
    (∏ j : Fin m, Real.exp (- Λ.real (B j) * (1 - Real.exp (- c j))))
    (Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂Λ))
  rw [abs_sub_comm (∏ j : Fin m, Real.exp (- Λ.real (B j) * (1 - Real.exp (- c j))))] at htri2
  linarith

/-- **Vague convergence to a Poisson random measure via joint falling-factorial moments**:
under the hypotheses of `tendsto_laplace_poisson_of_tendsto_joint_factorialMoment`, the pushforward
laws of `ξ n` converge weakly in `ProbabilityMeasure (LocallyFiniteMeasure X)` to
`Λ.poissonLocallyFiniteLaw`. -/
theorem tendsto_poissonLocallyFiniteLaw_of_tendsto_joint_factorialMoment
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {Λ : Measure X} [IsLocallyFiniteMeasure Λ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure X} (hξ : ∀ n, Measurable (ξ n))
    {Good : Set X → Prop} (hGood_meas : ∀ B, Good B → MeasurableSet B)
    (hInt : ∀ B, Good B → Λ B < ∞ → ∀ n, ∀ᵐ ω ∂(P n), ∃ k : ℕ, (ξ n ω : Measure X) B = k)
    (hPart : ∀ (f : C_c(X, ℝ)), (∀ x, 0 ≤ f x) → ∀ ε > 0,
      ∃ (m : ℕ) (B : Fin m → Set X), Pairwise (Disjoint on B) ∧
        (∀ j, Good (B j) ∧ Λ (B j) < ∞) ∧ tsupport f ⊆ ⋃ j, B j ∧
        ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, |f x - f y| ≤ ε)
    (hFac_int : ∀ (m : ℕ) (B : Fin m → Set X), Pairwise (Disjoint on B) →
      (∀ j, Good (B j) ∧ Λ (B j) < ∞) → ∀ r : Fin m → ℕ, ∀ᶠ n in atTop,
        Integrable (fun ω ↦ ∏ j : Fin m, (descPochhammer ℝ (r j)).eval
          ((⌊((ξ n ω : Measure X) (B j)).toReal⌋₊ : ℕ) : ℝ)) (P n))
    (hFac_lim : ∀ (m : ℕ) (B : Fin m → Set X), Pairwise (Disjoint on B) →
      (∀ j, Good (B j) ∧ Λ (B j) < ∞) → ∀ r : Fin m → ℕ,
        Tendsto (fun n ↦ ∫ ω, (∏ j : Fin m, (descPochhammer ℝ (r j)).eval
          ((⌊((ξ n ω : Measure X) (B j)).toReal⌋₊ : ℕ) : ℝ)) ∂(P n))
          atTop (𝓝 (∏ j : Fin m, (Λ.real (B j)) ^ (r j)))) :
    Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
        ProbabilityMeasure (LocallyFiniteMeasure X)))
      atTop (𝓝 (Λ.poissonLocallyFiniteLaw)) := by
  have hlim_eq : Λ.poissonLocallyFiniteLaw =
      ProbabilityMeasure.map ⟨(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)),
        inferInstance⟩ id := ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  rw [hlim_eq]
  refine (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    hξ measurable_id).mpr fun f hf ↦ ?_
  simpa only [id_eq, Measure.integral_exp_neg_poissonLocallyFiniteLaw Λ hf] using
    tendsto_laplace_poisson_of_tendsto_joint_factorialMoment hξ hGood_meas hInt hPart hFac_int
      hFac_lim f hf

end VaguePoisson

section Witness

private lemma tendsto_factorialMoment_binomial_succ {r : ℝ≥0} (s : ℕ) :
    let p : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one ((r : ℝ) / ((n + 1 : ℕ) : ℝ))
    Tendsto (fun n : ℕ ↦ factorialMoment (fun k : ℕ ↦ (k : ℝ)) s (binomial (n + 1) (p n)))
      atTop (𝓝 ((r : ℝ) ^ s)) := by
  intro p
  let q : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one ((r : ℝ) / (n : ℝ))
  have hq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ)) atTop (𝓝 (r : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
    have hnr : (r : ℝ) ≤ (n : ℝ) := hN.le.trans (mod_cast (le_max_left N 1).trans hn)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr
      (lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans hn))
    dsimp only; rw [show (q n : ℝ) = (r : ℝ) / (n : ℝ) by
      simp [q, Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hn0).mpr hnr⟩],
      mul_div_cancel₀ _ hn0.ne']
  have hq0 : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 0) := by
    have hmul := hq.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine (mul_zero (r : ℝ) ▸ hmul).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; have hn0 : (n : ℝ) ≠ 0 := by positivity
    change (n : ℝ) * (q n : ℝ) * (n : ℝ)⁻¹ = (q n : ℝ); field_simp [hn0]
  have hprod : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range s, (((n : ℝ) - (j : ℝ)) * (q n : ℝ)))
      atTop (𝓝 ((r : ℝ) ^ s)) := by
    rw [show (r : ℝ) ^ s = ∏ _j ∈ Finset.range s, (r : ℝ) by simp]
    exact tendsto_finsetProd (Finset.range s) fun j _ ↦ by
      simpa only [mul_zero, sub_zero] using (hq.sub (hq0.const_mul (j : ℝ))).congr fun n : ℕ ↦ by
        ring
  have hq_fac : Tendsto (fun n : ℕ ↦ factorialMoment (fun k : ℕ ↦ (k : ℝ)) s (binomial n (q n)))
      atTop (𝓝 ((r : ℝ) ^ s)) :=
    hprod.congr' (eventually_atTop.mpr ⟨s, fun n _ ↦ by
      dsimp only; rw [factorialMoment_natCast_binomial, ← descPochhammer_eval_eq_descFactorial,
        descPochhammer_eval_eq_prod_range,
        show (q n : ℝ) ^ s = ∏ _j ∈ Finset.range s, (q n : ℝ) by simp, ← Finset.prod_mul_distrib]⟩)
  exact hq_fac.comp (tendsto_add_atTop_nat 1)

/-- Active non-vacuity witness on `ℝ`: a `Bin(n + 1, min(r / (n + 1), 1))`-weighted Dirac mass
at `0 : ℝ` converges vaguely in law to `(r • Measure.dirac (0 : ℝ)).poissonLocallyFiniteLaw`. -/
theorem tendsto_binomial_dirac_poissonLocallyFiniteLaw (r : ℝ≥0) :
    let p : ℕ → unitInterval := fun n ↦ Set.projIcc 0 1 zero_le_one ((r : ℝ) / ((n + 1 : ℕ) : ℝ))
    Tendsto (fun n : ℕ ↦ (ProbabilityMeasure.map ⟨binomial (n + 1) (p n), inferInstance⟩
        (fun k : ℕ ↦ k • LocallyFiniteMeasure.dirac (0 : ℝ)) :
        ProbabilityMeasure (LocallyFiniteMeasure ℝ)))
      atTop (𝓝 ((r • Measure.dirac (0 : ℝ)).poissonLocallyFiniteLaw)) := by
  classical
  intro p; let Λ : Measure ℝ := r • Measure.dirac (0 : ℝ); have : IsFiniteMeasure Λ := ⟨by simp [Λ]⟩
  refine tendsto_poissonLocallyFiniteLaw_of_tendsto_joint_factorialMoment
    (Λ := Λ) (P := fun n ↦ binomial (n + 1) (p n))
    (ξ := fun _ k ↦ k • LocallyFiniteMeasure.dirac (0 : ℝ))
    (fun _ ↦ Measurable.of_discrete) (Good := MeasurableSet) (fun _ h ↦ h)
    (fun B hB _ _ ↦ ae_of_all _ fun k ↦ by
      by_cases h0 : (0 : ℝ) ∈ B
      · exact ⟨k, by simp [LocallyFiniteMeasure.toMeasure_nsmul, Measure.dirac_apply' _ hB, h0]⟩
      · exact ⟨0, by simp [LocallyFiniteMeasure.toMeasure_nsmul, Measure.dirac_apply' _ hB, h0]⟩)
    (fun f _ ε hε ↦ by
      obtain ⟨m, B, hdisj, hB, hunion, hosc⟩ :=
        MeasureTheory.exists_disjoint_measurable_partition_of_compact f hε
      exact ⟨m, B, hdisj, fun j ↦ ⟨(hB j).1, measure_lt_top Λ _⟩, hunion ▸ le_rfl, hosc⟩)
    (fun _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ integrable_binomial _)
    (fun m B hB_disj hB_good s ↦ ?_)
  have hΛ_real (j : Fin m) : Λ.real (B j) = if (0 : ℝ) ∈ B j then (r : ℝ) else 0 := by
    by_cases h0 : (0 : ℝ) ∈ B j <;> simp [Λ, Measure.real, Measure.dirac_apply' _ (hB_good j).1, h0]
  have hdesc_zero (n : ℕ) : (descPochhammer ℝ n).eval (0 : ℝ) = (0 : ℝ) ^ n := by cases n <;> simp
  by_cases hex : ∃ j₀ : Fin m, (0 : ℝ) ∈ B j₀
  · obtain ⟨j₀, hj₀⟩ := hex
    have hnot (j : Fin m) (hj : j ≠ j₀) : (0 : ℝ) ∉ B j :=
      fun hmem ↦ Set.disjoint_left.mp (hB_disj hj) hmem hj₀
    have hprod_eq (k : ℕ) : (∏ j : Fin m, (descPochhammer ℝ (s j)).eval ((⌊(((k •
        LocallyFiniteMeasure.dirac (0 : ℝ) : LocallyFiniteMeasure ℝ) : Measure ℝ)
        (B j)).toReal⌋₊ : ℕ) : ℝ)) = (∏ j ∈ Finset.univ.erase j₀, (0 : ℝ) ^ (s j)) *
        (descPochhammer ℝ (s j₀)).eval (k : ℝ) := by
      simp only [LocallyFiniteMeasure.toMeasure_nsmul, LocallyFiniteMeasure.toMeasure_dirac]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ by
        simp [Measure.dirac_apply' _ (hB_good j).1, hnot j (Finset.mem_erase.mp hj).1, hdesc_zero])
        (by simp [Measure.dirac_apply' _ (hB_good j₀).1, hj₀])
    have hlim_eq : (∏ j : Fin m, (Λ.real (B j)) ^ (s j)) =
        (∏ j ∈ Finset.univ.erase j₀, (0 : ℝ) ^ (s j)) * (r : ℝ) ^ (s j₀) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ by
        simp [hΛ_real j, hnot j (Finset.mem_erase.mp hj).1]) (by simp [hΛ_real j₀, hj₀])
    simp_rw [hprod_eq, integral_const_mul, hlim_eq]
    exact (tendsto_factorialMoment_binomial_succ (r := r) (s j₀)).const_mul _
  · push Not at hex
    have hprod_eq (k : ℕ) : (∏ j : Fin m, (descPochhammer ℝ (s j)).eval ((⌊(((k •
        LocallyFiniteMeasure.dirac (0 : ℝ) : LocallyFiniteMeasure ℝ) : Measure ℝ)
        (B j)).toReal⌋₊ : ℕ) : ℝ)) = ∏ j : Fin m, (0 : ℝ) ^ (s j) := by
      simp only [LocallyFiniteMeasure.toMeasure_nsmul, LocallyFiniteMeasure.toMeasure_dirac]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simp [Measure.dirac_apply' _ (hB_good j).1, hex j, hdesc_zero]
    have hlim_eq : (∏ j : Fin m, (Λ.real (B j)) ^ (s j)) = ∏ j : Fin m, (0 : ℝ) ^ (s j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [hΛ_real j, hex j]
    simp_rw [hprod_eq, hlim_eq, integral_const, probReal_univ, one_smul]; exact tendsto_const_nhds

end Witness

end ProbabilityTheory
