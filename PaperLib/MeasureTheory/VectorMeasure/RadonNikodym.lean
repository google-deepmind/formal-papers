module

public import PaperLib.MeasureTheory.Function.BochnerMartingale
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# The Radon–Nikodým Property, Phillips's Theorem, and Bochner Duality

This module develops the Radon–Nikodým Property (RNP) for normed and Banach spaces over `ℝ` or `ℂ`,
following Diestel and Uhl (*Vector Measures*, Chapters III–IV):

1. **The Radon–Nikodým Property (`MeasureTheory.HasRadonNikodymProperty`)**:
   characterizes spaces `E` in which every `μ`-absolutely continuous countably additive
   `E`-valued vector measure of bounded total variation on a finite measure space admits a
   Bochner-integrable density, proves invariance under `ContinuousLinearEquiv` and
   `LinearIsometryEquiv`, and establishes RNP for `ℝ` and `𝕜` (`RCLike 𝕜`).
2. **Phillips's Reflexive RNP Theorem
   (`MeasureTheory.HasRadonNikodymProperty.of_surjective_inclusionInDoubleDual`)**:
   every reflexive real Banach space has the Radon–Nikodým Property via total-variation reduction,
   separable reflexive subspaces, weak ball compactness, and upward Bochner martingale convergence.
3. **Bochner $L^1$–$L^\infty$ Duality (`MeasureTheory.bochnerDualLinearIsometryEquiv`)**:
   when `StrongDual ℝ E` has RNP on `(Ω, Σ, μ)`, `g ↦ (f ↦ ∫ ω, g ω (f ω) ∂μ)` gives a linear
   isometry equivalence `Lp (StrongDual ℝ E) ⊤ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp E 1 μ)`.

## Main declarations

* `MeasureTheory.HasRadonNikodymProperty`, `MeasureTheory.hasRadonNikodymProperty_def`,
  `MeasureTheory.hasRadonNikodymProperty_iff`,
  `MeasureTheory.HasRadonNikodymProperty.exists_integrable_eq_setIntegral`,
  `MeasureTheory.HasRadonNikodymProperty.continuousLinearEquiv_iff`,
  `MeasureTheory.HasRadonNikodymProperty.linearIsometryEquiv_iff`,
  `MeasureTheory.hasRadonNikodymProperty_real`, `MeasureTheory.hasRadonNikodymProperty_self`
* `MeasureTheory.HasRadonNikodymProperty.of_surjective_inclusionInDoubleDual`,
  `MeasureTheory.HasRadonNikodymProperty.of_finiteDimensional`
* `MeasureTheory.bochnerDualLinearIsometryEquiv`,
  `MeasureTheory.bochnerDualLinearIsometryEquiv_apply`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### Definition of the Radon–Nikodým Property and Basic Invariance -/

namespace MeasureTheory

section Defs

universe u₁ u₂ u₃

/-- A normed space `E` over `𝕜` (`ℝ` or `ℂ`) has the **Radon–Nikodým Property** (RNP) at measure
universe level `u₃` if for every finite measure space `(Ω, Σ, μ)` with `Ω : Type u₃` and every
countably additive `E`-valued vector measure `ν : MeasureTheory.VectorMeasure Ω E` of bounded total
variation (`ν.ennrealVariation Set.univ < ⊤`) such that
`∀ A, MeasurableSet A → μ A = 0 → ν A = 0`, there exists a Bochner-integrable function `f : Ω → E`
(`MeasureTheory.Integrable f μ`) satisfying `ν A = ∫ ω in A, f ω ∂μ` for every measurable set `A`.

Universe parameters: `HasRadonNikodymProperty.{u₁, u₂, u₃} 𝕜 E` is polymorphic in the scalar
universe `u₁` (`𝕜 : Type u₁`), the normed space universe `u₂` (`E : Type u₂`), and the underlying
measure-space universe `u₃` (`Ω : Type u₃`). -/
@[nolint unusedArguments]
def HasRadonNikodymProperty (𝕜 : Type u₁) (E : Type u₂) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] : Prop :=
  ∀ {Ω : Type u₃} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : MeasureTheory.VectorMeasure Ω E),
    ν.ennrealVariation Set.univ < ⊤ →
    (∀ A : Set Ω, MeasurableSet A → μ A = 0 → ν A = 0) →
    ∃ f : Ω → E, MeasureTheory.Integrable f μ ∧
      ∀ A : Set Ω, MeasurableSet A → ν A = ∫ ω in A, f ω ∂μ

variable (𝕜 : Type u₁) (E : Type u₂) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Definitional unfolding of `MeasureTheory.HasRadonNikodymProperty`. -/
theorem hasRadonNikodymProperty_def :
    HasRadonNikodymProperty.{u₁, u₂, u₃} 𝕜 E ↔
      ∀ {Ω : Type u₃} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (ν : MeasureTheory.VectorMeasure Ω E),
        ν.ennrealVariation Set.univ < ⊤ →
        (∀ A : Set Ω, MeasurableSet A → μ A = 0 → ν A = 0) →
        ∃ f : Ω → E, MeasureTheory.Integrable f μ ∧
          ∀ A : Set Ω, MeasurableSet A → ν A = ∫ ω in A, f ω ∂μ :=
  Iff.rfl

/-- Characterization of `MeasureTheory.HasRadonNikodymProperty`. -/
theorem hasRadonNikodymProperty_iff :
    HasRadonNikodymProperty.{u₁, u₂, u₃} 𝕜 E ↔
      ∀ {Ω : Type u₃} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        (ν : MeasureTheory.VectorMeasure Ω E),
        ν.ennrealVariation Set.univ < ⊤ →
        (∀ A : Set Ω, MeasurableSet A → μ A = 0 → ν A = 0) →
        ∃ f : Ω → E, MeasureTheory.Integrable f μ ∧
          ∀ A : Set Ω, MeasurableSet A → ν A = ∫ ω in A, f ω ∂μ :=
  Iff.rfl

variable {𝕜 E}

/-- Extract a Bochner-integrable Radon–Nikodým density for a `μ`-absolutely continuous vector
measure of bounded variation into a space with the Radon–Nikodým Property. -/
theorem HasRadonNikodymProperty.exists_integrable_eq_setIntegral
    (hE : HasRadonNikodymProperty.{u₁, u₂, u₃} 𝕜 E)
    {Ω : Type u₃} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : MeasureTheory.VectorMeasure Ω E)
    (hvar : ν.ennrealVariation Set.univ < ⊤)
    (hac : ∀ A : Set Ω, MeasurableSet A → μ A = 0 → ν A = 0) :
    ∃ f : Ω → E, MeasureTheory.Integrable f μ ∧
      ∀ A : Set Ω, MeasurableSet A → ν A = ∫ ω in A, f ω ∂μ :=
  hE μ ν hvar hac

end Defs

end MeasureTheory

private lemma ennrealVariation_mapRange_le {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : MeasureTheory.VectorMeasure Ω E) (T : E →L[ℝ] F) {s : Set Ω} (hs : MeasurableSet s) :
    (ν.mapRange T.toAddMonoidHom T.continuous).ennrealVariation s ≤
      ENNReal.ofReal ‖T‖ * ν.ennrealVariation s := by
  simp only [MeasureTheory.VectorMeasure.ennrealVariation_apply _ hs,
    MeasureTheory.VectorMeasure.variation_apply, preVariation_apply,
    MeasureTheory.VectorMeasure.ennrealToMeasure_apply hs, ennrealPreVariation_apply,
    preVariationFun_apply _ hs]
  refine iSup_le fun P ↦ ?_
  calc ∑ p ∈ P.parts, ‖T (ν p.val)‖ₑ
      ≤ ∑ p ∈ P.parts, ENNReal.ofReal ‖T‖ * ‖ν p.val‖ₑ := Finset.sum_le_sum fun p _ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg T)]
        exact ENNReal.ofReal_le_ofReal (T.le_opNorm _)
    _ = ENNReal.ofReal ‖T‖ * ∑ p ∈ P.parts, ‖ν p.val‖ₑ := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal ‖T‖ *
          ⨆ Q : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet), ∑ q ∈ Q.parts, ‖ν q.val‖ₑ :=
        mul_le_mul_of_nonneg_left (le_iSup (fun Q : Finpartition (⟨s, hs⟩ : Subtype MeasurableSet) ↦
          ∑ q ∈ Q.parts, ‖ν q.val‖ₑ) P) zero_le

private lemma hasRadonNikodymProperty_of_continuousLinearEquiv.{u}
    {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
    (e : E ≃L[𝕜] F) (hE : MeasureTheory.HasRadonNikodymProperty.{_, _, u} 𝕜 E) :
    MeasureTheory.HasRadonNikodymProperty.{_, _, u} 𝕜 F := by
  intro (Ω : Type u) _ μ _ ν hvar hac
  let eInv : F →L[ℝ] E := (e.symm : F →L[𝕜] E).restrictScalars ℝ
  let eFwd : E ≃L[ℝ] F :=
    { e.toLinearEquiv.restrictScalars ℝ with
      continuous_toFun := e.continuous, continuous_invFun := e.symm.continuous }
  obtain ⟨g, hg_int, hg_eq⟩ := hE μ (ν.mapRange eInv.toAddMonoidHom eInv.continuous)
    ((ennrealVariation_mapRange_le ν eInv MeasurableSet.univ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvar))
    fun A hA hμA ↦ by change eInv (ν A) = 0; rw [hac A hA hμA, map_zero]
  refine ⟨fun ω ↦ eFwd (g ω), eFwd.toContinuousLinearMap.integrable_comp hg_int, fun A hA ↦ ?_⟩
  dsimp only; rw [eFwd.integral_comp_comm, ← hg_eq A hA]; exact (e.apply_symm_apply (ν A)).symm

namespace MeasureTheory

/-- Being Radon–Nikodým is invariant under bounded linear equivalences (`ContinuousLinearEquiv`). -/
theorem HasRadonNikodymProperty.continuousLinearEquiv_iff.{u}
    {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] (e : E ≃L[𝕜] F) :
    HasRadonNikodymProperty.{_, _, u} 𝕜 E ↔ HasRadonNikodymProperty.{_, _, u} 𝕜 F :=
  ⟨hasRadonNikodymProperty_of_continuousLinearEquiv e,
    hasRadonNikodymProperty_of_continuousLinearEquiv e.symm⟩

/-- Being Radon–Nikodým is invariant under surjective linear isometries (`LinearIsometryEquiv`). -/
theorem HasRadonNikodymProperty.linearIsometryEquiv_iff.{u}
    {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) :
    HasRadonNikodymProperty.{_, _, u} 𝕜 E ↔ HasRadonNikodymProperty.{_, _, u} 𝕜 F :=
  HasRadonNikodymProperty.continuousLinearEquiv_iff e.toContinuousLinearEquiv

/-- The real line `ℝ` has the Radon–Nikodým Property by the classical signed-measure
Radon–Nikodým theorem (`MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq`). -/
theorem hasRadonNikodymProperty_real : HasRadonNikodymProperty ℝ ℝ := by
  intro Ω _ μ _ ν _ hac
  let s : MeasureTheory.SignedMeasure Ω := ν
  have hac' : s ≪ᵥ μ.toENNRealVectorMeasure :=
    MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA; exact hac A hA hμA
  refine ⟨s.rnDeriv μ, MeasureTheory.SignedMeasure.integrable_rnDeriv s μ, fun A hA ↦ ?_⟩
  rw [← MeasureTheory.withDensityᵥ_apply (MeasureTheory.SignedMeasure.integrable_rnDeriv s μ) hA,
    MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq s μ hac']

end MeasureTheory

/-! ### Phillips's Reflexive Radon–Nikodým Theorem -/

private structure FinMeasPartition {Ω : Type*} (m0 : MeasurableSpace Ω) where
  n : ℕ
  sets : Fin n → Set Ω
  measurable : ∀ i, MeasurableSet[m0] (sets i)
  disjoint : Pairwise (Disjoint on sets)
  iUnion_eq : ⋃ i, sets i = Set.univ

@[instance_reducible]
private def FinMeasPartition.sigma {Ω : Type*} {m0 : MeasurableSpace Ω}
    (π : FinMeasPartition m0) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (Set.range π.sets)

private lemma FinMeasPartition.sigma_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    (π : FinMeasPartition m0) : π.sigma ≤ m0 :=
  MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ hi ▸ π.measurable i

private lemma FinMeasPartition.measurableSet_sigma_iff {Ω : Type*} {m0 : MeasurableSpace Ω}
    (π : FinMeasPartition m0) (B : Set Ω) :
    MeasurableSet[π.sigma] B ↔ ∃ S : Finset (Fin π.n), B = ⋃ i ∈ S, π.sets i := by
  refine ⟨fun hB ↦ ?_, fun ⟨S, hS⟩ ↦ hS ▸ Finset.measurableSet_biUnion S fun i _ ↦
    MeasurableSpace.measurableSet_generateFrom (s := Set.range π.sets) ⟨i, rfl⟩⟩
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' C := ∃ S : Finset (Fin π.n), C = ⋃ i ∈ S, π.sets i
      measurableSet_empty := ⟨∅, by simp⟩
      measurableSet_compl := fun C ⟨S, hC⟩ ↦ ⟨Sᶜ, by
        ext ω; simp only [hC, mem_compl_iff, mem_iUnion, Finset.mem_compl]
        refine ⟨fun hnot ↦ ?_, fun ⟨i, hiS, hi⟩ ⟨j, hjS, hj⟩ ↦
          Set.disjoint_left.mp (π.disjoint (ne_of_mem_of_not_mem hjS hiS).symm) hi hj⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (π.iUnion_eq.symm ▸ mem_univ ω)
        exact ⟨i, fun hiS ↦ hnot ⟨i, hiS, hi⟩, hi⟩⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose S hS using hf; classical
        refine ⟨Finset.univ.filter fun i ↦ ∃ k : ℕ, i ∈ S k, ?_⟩
        ext ω; simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hω⟩ ↦ by
          rw [hS k, mem_iUnion] at hω; obtain ⟨i, hi⟩ := hω
          rw [mem_iUnion] at hi; exact ⟨i, ⟨k, hi.1⟩, hi.2⟩,
          fun ⟨i, ⟨k, hiS⟩, hωi⟩ ↦
            ⟨k, by rw [hS k]; exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiS, hωi⟩⟩⟩⟩ }
  exact (MeasurableSpace.generateFrom_le (m := m') (s := Set.range π.sets)
    fun _ ⟨i, hi⟩ ↦ ⟨{i}, by simp [hi]⟩) B hB

private noncomputable def FinMeasPartition.refine {Ω : Type*} {m0 : MeasurableSpace Ω}
    (π₁ π₂ : FinMeasPartition m0) : FinMeasPartition m0 where
  n := π₁.n * π₂.n
  sets k := π₁.sets (finProdFinEquiv.symm k).1 ∩ π₂.sets (finProdFinEquiv.symm k).2
  measurable k := (π₁.measurable _).inter (π₂.measurable _)
  disjoint k₁ k₂ hne := by
    have hpair : finProdFinEquiv.symm k₁ ≠ finProdFinEquiv.symm k₂ :=
      fun h ↦ hne (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1
    · exact (π₂.disjoint fun h ↦ hpair (Prod.ext h1 h)).mono inter_subset_right inter_subset_right
    · exact (π₁.disjoint h1).mono inter_subset_left inter_subset_left
  iUnion_eq := by
    ext ω; simp only [mem_iUnion, mem_inter_iff, mem_univ, iff_true]
    obtain ⟨i, hi⟩ := mem_iUnion.mp (π₁.iUnion_eq.symm ▸ mem_univ ω)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (π₂.iUnion_eq.symm ▸ mem_univ ω)
    exact ⟨finProdFinEquiv (i, j), by simpa using ⟨hi, hj⟩⟩

private lemma FinMeasPartition.sigma_le_refine_left {Ω : Type*} {m0 : MeasurableSpace Ω}
    (π₁ π₂ : FinMeasPartition m0) : π₁.sigma ≤ (π₁.refine π₂).sigma := by
  refine MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ ?_
  rw [← hi, (π₁.refine π₂).measurableSet_sigma_iff]
  refine ⟨Finset.univ.image fun j : Fin π₂.n ↦ finProdFinEquiv (i, j), ?_⟩
  ext ω; simp only [FinMeasPartition.refine, mem_iUnion, mem_inter_iff]
  refine ⟨fun hωi ↦ ?_, fun ⟨_, hk, hω⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp (π₂.iUnion_eq.symm ▸ mem_univ ω)
    exact ⟨finProdFinEquiv (i, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩,
      by simpa using ⟨hωi, hj⟩⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk; simpa using hω.1

private lemma FinMeasPartition.sigma_le_refine_right {Ω : Type*} {m0 : MeasurableSpace Ω}
    (π₁ π₂ : FinMeasPartition m0) : π₂.sigma ≤ (π₁.refine π₂).sigma := by
  refine MeasurableSpace.generateFrom_le fun _ ⟨j, hj⟩ ↦ ?_
  rw [← hj, (π₁.refine π₂).measurableSet_sigma_iff]
  refine ⟨Finset.univ.image fun i : Fin π₁.n ↦ finProdFinEquiv (i, j), ?_⟩
  ext ω; simp only [FinMeasPartition.refine, mem_iUnion, mem_inter_iff]
  refine ⟨fun hωj ↦ ?_, fun ⟨_, hk, hω⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (π₁.iUnion_eq.symm ▸ mem_univ ω)
    exact ⟨finProdFinEquiv (i, j), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
      by simpa using ⟨hi, hωj⟩⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk; simpa using hω.2

private noncomputable def FinMeasPartition.twoSet {Ω : Type*} {m0 : MeasurableSpace Ω}
    {A : Set Ω} (hA : MeasurableSet[m0] A) : FinMeasPartition m0 where
  n := 2; sets i := if i = 0 then A else Aᶜ
  measurable i := by split_ifs; exacts [hA, hA.compl]
  disjoint i j hij := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, disjoint_compl_right, disjoint_compl_left, absurd rfl hij]
  iUnion_eq := by
    ext ω; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : ω ∈ A; exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]

private lemma tendsto_ae_of_sum_integral_abs_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : ℕ → Ω → ℝ) (f : Ω → ℝ) (hu_int : ∀ n, Integrable (u n) μ) (hf_int : Integrable f μ)
    (c : ℝ) (hc : 0 ≤ c) (h_le : ∀ K : ℕ, ∫ ω, |u K ω - f ω| ∂μ ≤ c * (1 / 2 : ℝ) ^ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun K ↦ u K ω) atTop (𝓝 (f ω)) := by
  let term : ℕ → Ω → ℝ := fun K ω ↦ |u K ω - f ω|
  have hterm_int (K : ℕ) : Integrable (term K) μ := ((hu_int K).sub hf_int).norm
  have hlint_lt : (∫⁻ ω, ∑' K, ‖term K ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun K ↦ (hterm_int K).aemeasurable.eNorm]
    refine ne_of_lt ((tsum_le_tsum fun K ↦ ?_).trans_lt
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_two.mul_left c) ▸ ENNReal.ofReal_lt_top))
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int K)]
    exact ENNReal.ofReal_le_ofReal (by simpa [term, Real.norm_eq_abs, abs_abs] using h_le K)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun K ↦
    (hterm_int K).aemeasurable.eNorm) hlint_lt] with ω hω_lt
  have h0 : Tendsto (fun K ↦ (‖term K ω‖ₑ).toReal) atTop (𝓝 0) :=
    (ENNReal.summable_toReal hω_lt.ne).tendsto_atTop_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact Filter.Tendsto.congr (fun K ↦ by
    dsimp only [term]; rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]) h0

private lemma phillips_countably_generated
    {Ω E : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (ν : MeasureTheory.VectorMeasure Ω E)
    (hdom : ∀ A : Set Ω, MeasurableSet[m0] A → ‖ν A‖ ≤ μ.real A)
    (P : ℕ → FinMeasPartition m0) :
    ∃ g : Ω → E, AEStronglyMeasurable[⨆ k, (P k).sigma] g μ ∧ (∀ ω, ‖g ω‖ ≤ 1) ∧
      ∀ B : Set Ω, MeasurableSet[⨆ k, (P k).sigma] B → ν B = ∫ ω in B, g ω ∂μ := by
  classical
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  let Q : ℕ → FinMeasPartition m0 := Nat.rec (P 0) fun k Qk ↦ Qk.refine (P (k + 1))
  have hQ_mono : Monotone fun k ↦ (Q k).sigma :=
    monotone_nat_of_le_succ fun k ↦ (Q k).sigma_le_refine_left (P (k + 1))
  have hmSup_eq : (⨆ k, (Q k).sigma) = ⨆ k, (P k).sigma :=
    le_antisymm (iSup_le fun k ↦ by
      induction k with
      | zero => exact le_iSup (fun j ↦ (P j).sigma) 0
      | succ k ih =>
        refine MeasurableSpace.generateFrom_le fun _ ⟨_, hidx⟩ ↦ ?_; rw [← hidx]
        exact MeasurableSet.inter
          (ih _ (MeasurableSpace.measurableSet_generateFrom (s := Set.range (Q k).sets) ⟨_, rfl⟩))
          ((le_iSup (fun j ↦ (P j).sigma) (k + 1)) _
            (MeasurableSpace.measurableSet_generateFrom
              (s := Set.range (P (k + 1)).sets) ⟨_, rfl⟩)))
      (iSup_le fun k ↦ (by cases k with
        | zero => exact le_rfl | succ k => exact (Q k).sigma_le_refine_right (P (k + 1)) :
          (P k).sigma ≤ (Q k).sigma).trans (le_iSup (fun j ↦ (Q j).sigma) k))
  have hmSup_le : (⨆ k, (Q k).sigma) ≤ m0 := iSup_le fun k ↦ (Q k).sigma_le
  let E0_raw : Submodule ℝ E :=
    Submodule.span ℝ {x : E | ∃ k : ℕ, ∃ i : Fin (Q k).n, x = ν ((Q k).sets i)}
  let E0 : Submodule ℝ E := E0_raw.topologicalClosure
  have hE0_sep : TopologicalSpace.SeparableSpace E0 := by
    have hcount : Set.Countable {x : E | ∃ k : ℕ, ∃ i : Fin (Q k).n, x = ν ((Q k).sets i)} := by
      have : {x : E | ∃ k : ℕ, ∃ i : Fin (Q k).n, x = ν ((Q k).sets i)} =
          ⋃ k : ℕ, Set.range fun i : Fin (Q k).n ↦ ν ((Q k).sets i) := by ext x; simp [eq_comm]
      rw [this]; exact Set.countable_iUnion fun k ↦ Set.countable_range _
    exact ((TopologicalSpace.IsSeparable.span hcount.isSeparable).closure).separableSpace
  have hE0_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E0) :=
    E0.surjective_inclusionInDoubleDual E0_raw.isClosed_topologicalClosure hE
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E0
  have hex_dual (n : ℕ) : ∃ ℓ : StrongDual ℝ E0, ‖ℓ‖ ≤ 1 ∧ ℓ (d n) = ‖d n‖ := by
    by_cases h0 : ‖d n‖ = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨ℓ, h1, h2⟩ := exists_dual_vector ℝ (d n) h0; exact ⟨ℓ, h1.le, h2⟩
  choose φ hφ_norm hφ_eq using hex_dual
  have hφ_le (j : ℕ) (y : E0) : |φ j y| ≤ ‖y‖ :=
    ((φ j).le_opNorm y).trans
      ((mul_le_mul_of_nonneg_right (hφ_norm j) (norm_nonneg y)).trans_eq (one_mul _))
  have hnorm_E0 (y : E0) : ‖y‖ = ⨆ n : ℕ, |φ n y| := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (ciSup_le fun n ↦ hφ_le n y)
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hd_dense y) (ε / 2) (half_pos hε)
    rw [dist_eq_norm, norm_sub_rev] at hn
    have h1 : ‖y‖ ≤ ‖d n‖ + ‖d n - y‖ := by
      simpa [norm_sub_rev] using norm_add_le (d n) (y - d n)
    have h2 : ‖d n‖ ≤ |φ n y| + ‖d n - y‖ := by
      rw [← hφ_eq n]; have := hφ_le n (d n - y); rw [map_sub] at this
      linarith [le_abs_self (φ n (d n)), abs_sub_abs_le_abs_sub (φ n (d n)) (φ n y)]
    linarith [le_ciSup ⟨‖y‖, forall_mem_range.mpr fun k ↦ hφ_le k y⟩ n]
  have hball_compact : IsCompact (toWeakSpace ℝ E0 '' Metric.closedBall (0 : E0) 1) := by
    let B_wd : Set (WeakDual ℝ (StrongDual ℝ E0)) :=
      ⋂ f : StrongDual ℝ E0, {ψ | ‖ψ f‖ ≤ ‖f‖}
    have hB_closed : IsClosed B_wd := isClosed_iInter fun f ↦
      isClosed_le (WeakDual.continuous_eval continuous_id f).norm continuous_const
    have hB_eq : NormedSpace.inclusionInDoubleDualWeak ℝ E0 ''
        (toWeakSpace ℝ E0 '' Metric.closedBall (0 : E0) 1) = B_wd := by
      ext ψ; simp only [mem_image, exists_exists_and_eq_and, mem_closedBall_zero_iff, B_wd,
        mem_iInter, mem_ofPred_eq, NormedSpace.inclusionInDoubleDualWeak_apply]
      refine ⟨fun ⟨x, hx, hψ⟩ f ↦ hψ ▸ ((f.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_left hx (norm_nonneg f)).trans_eq (mul_one _))), fun hψ ↦ ?_⟩
      obtain ⟨x, hx⟩ := hE0_refl (WeakDual.toStrongDual ψ)
      refine ⟨x, ?_, LinearEquiv.injective WeakDual.toStrongDual hx⟩
      rw [hnorm_E0 x]; refine ciSup_le fun n ↦ ?_
      have h1 := hψ (φ n); rw [Real.norm_eq_abs] at h1
      have h2 : φ n x = ψ (φ n) := congr_arg (fun Φ ↦ Φ (φ n)) hx
      rw [h2]; exact h1.trans (hφ_norm n)
    apply (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E0).isCompact_iff.mpr
    rw [hB_eq]
    have hcomp_ball :
        IsCompact (WeakDual.toStrongDual ⁻¹'
          Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E0)) 1) :=
      WeakDual.isCompact_of_bounded_of_closed
        (WeakDual.isBounded_closedBall (0 : StrongDual ℝ (StrongDual ℝ E0)) 1)
        (WeakDual.isClosed_closedBall (0 : StrongDual ℝ (StrongDual ℝ E0)) 1)
    refine IsCompact.of_isClosed_subset hcomp_ball hB_closed ?_
    intro ψ hψ
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound (WeakDual.toStrongDual ψ) zero_le_one fun f ↦ ?_
    simpa [one_mul] using (mem_iInter.mp hψ f : ‖ψ f‖ ≤ ‖f‖)
  let c_cell (k : ℕ) (i : Fin (Q k).n) : E0 :=
    if μ ((Q k).sets i) = 0 then 0
    else (μ.real ((Q k).sets i))⁻¹ • ⟨ν ((Q k).sets i),
      E0_raw.le_topologicalClosure (Submodule.subset_span ⟨k, i, rfl⟩)⟩
  let h : ℕ → Ω → E0 := fun k ω ↦ ∑ i : Fin (Q k).n, ((Q k).sets i).indicator (fun _ ↦ c_cell k i) ω
  have hh_apply {k : ℕ} {i : Fin (Q k).n} {ω : Ω} (hω : ω ∈ (Q k).sets i) : h k ω = c_cell k i := by
    dsimp [h]; rw [Finset.sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem
      (fun hj ↦ Set.disjoint_left.mp ((Q k).disjoint hji) hj hω) _)
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot), Set.indicator_of_mem hω]
  have hh_meas (k : ℕ) : StronglyMeasurable[(Q k).sigma] (h k) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ stronglyMeasurable_const.indicator
      (MeasurableSpace.measurableSet_generateFrom (s := Set.range (Q k).sets) ⟨i, rfl⟩)
  have hh_norm (k : ℕ) (ω : Ω) : ‖h k ω‖ ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp ((Q k).iUnion_eq.symm ▸ mem_univ ω)
    rw [hh_apply hi₀]; dsimp [c_cell]; split_ifs with h0
    · simp
    · have hpos : 0 < μ.real ((Q k).sets i₀) := ENNReal.toReal_pos h0 (measure_ne_top μ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
      exact hdom ((Q k).sets i₀) ((Q k).measurable i₀)
  have hh_int_m0 (k : ℕ) : Integrable (h k) μ :=
    Integrable.of_bound ((hh_meas k).mono ((Q k).sigma_le)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ hh_norm k ω)
  have hh_setInt (k : ℕ) {B : Set Ω} (hB : MeasurableSet[(Q k).sigma] B) :
      ((∫ ω in B, h k ω ∂μ : E0) : E) = ν B := by
    obtain ⟨S, rfl⟩ := ((Q k).measurableSet_sigma_iff B).mp hB
    have hdisj_S : (S : Set (Fin (Q k).n)).PairwiseDisjoint (Q k).sets :=
      fun _ _ _ _ hij ↦ (Q k).disjoint hij
    change E0.subtypeL (∫ ω in ⋃ i ∈ S, (Q k).sets i, h k ω ∂μ) = ν (⋃ i ∈ S, (Q k).sets i)
    rw [← E0.subtypeL.integral_comp_comm (hh_int_m0 k).integrableOn,
      integral_biUnion_finset S (fun i _ ↦ (Q k).measurable i) hdisj_S
        (fun _ _ ↦ (E0.subtypeL.integrable_comp (hh_int_m0 k)).integrableOn),
      ν.of_biUnion_finset hdisj_S (fun i _ ↦ (Q k).measurable i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hae : ∀ᵐ ω ∂(μ.restrict ((Q k).sets i)), E0.subtypeL (h k ω) = (c_cell k i : E) := by
      rw [ae_restrict_iff' ((Q k).measurable i)]
      exact Eventually.of_forall fun _ hω ↦ congr_arg Subtype.val (hh_apply hω)
    rw [integral_congr_ae hae, setIntegral_const]; dsimp [c_cell]; split_ifs with h0
    · have hr : μ.real ((Q k).sets i) = 0 := by simp [Measure.real, h0]
      simp [hr, norm_le_zero_iff.mp ((hdom _ ((Q k).measurable i)).trans_eq hr)]
    · have hpos : 0 < μ.real ((Q k).sets i) := ENNReal.toReal_pos h0 (measure_ne_top μ _)
      simp [← mul_smul, mul_inv_cancel₀ hpos.ne']
  have hscalar_conv (j : ℕ) : ∃ fj : Ω → ℝ, StronglyMeasurable[⨆ k, (Q k).sigma] fj ∧
      Integrable fj μ ∧ Tendsto (fun k ↦ ∫ ω, |φ j (h k ω) - fj ω| ∂μ) atTop (𝓝 0) := by
    obtain ⟨ψj, hψj_ext, _⟩ := exists_extension_norm_eq E0 (φ j)
    let νj : MeasureTheory.SignedMeasure Ω := ν.mapRange ψj.toAddMonoidHom ψj.continuous
    have hacj : νj ≪ᵥ μ.toENNRealVectorMeasure :=
      MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
        have hν0 : ν A = 0 :=
          norm_le_zero_iff.mp ((hdom A hA).trans_eq (by simp [Measure.real, hμA]))
        change ψj (ν A) = 0; rw [hν0, map_zero]
    let d0 : Ω → ℝ := νj.rnDeriv μ
    have hd0_int : Integrable d0 μ := MeasureTheory.SignedMeasure.integrable_rnDeriv νj μ
    let fj : Ω → ℝ := μ[d0 | ⨆ k, (Q k).sigma]
    refine ⟨fj, stronglyMeasurable_condExp, integrable_condExp, ?_⟩
    have hce_eq (k : ℕ) : (fun ω ↦ φ j (h k ω)) =ᵐ[μ] μ[fj | (Q k).sigma] := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (Q k).sigma_le
        (fun B _ _ ↦ ((φ j).integrable_comp (hh_int_m0 k)).integrableOn)
        (fun B _ _ ↦ integrable_condExp.integrableOn) (fun B hB _ ↦ ?_)
        ((φ j).continuous.comp_stronglyMeasurable (hh_meas k)).aestronglyMeasurable
        (stronglyMeasurable_condExp (μ := μ) (m := (Q k).sigma) (f := fj)).aestronglyMeasurable
      rw [setIntegral_condExp (Q k).sigma_le integrable_condExp hB,
        setIntegral_condExp hmSup_le hd0_int (le_iSup (fun m ↦ (Q m).sigma) k B hB),
        ← MeasureTheory.withDensityᵥ_apply hd0_int ((Q k).sigma_le B hB),
        MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq νj μ hacj,
        (φ j).integral_comp_comm (hh_int_m0 k).integrableOn,
        ← hψj_ext (∫ ω in B, h k ω ∂μ), hh_setInt k hB]; rfl
    have htend := MeasureTheory.tendsto_eLpNorm_condExp_bochner hQ_mono (fun k ↦ (Q k).sigma_le)
      (memLp_one_iff_integrable.mpr (integrable_condExp (μ := μ) (m := ⨆ r, (Q r).sigma) (f := d0)))
      ENNReal.one_ne_top
    have htend_enn :
        Tendsto (fun k ↦ ENNReal.ofReal (∫ ω, |φ j (h k ω) - fj ω| ∂μ)) atTop (𝓝 0) := by
      refine htend.congr fun k ↦ ?_
      have haesm : AEStronglyMeasurable (μ[fj | (Q k).sigma] - μ[fj | ⨆ r, (Q r).sigma]) μ :=
        ((stronglyMeasurable_condExp.mono (Q k).sigma_le).sub
          (stronglyMeasurable_condExp.mono hmSup_le)).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm haesm,
        condExp_of_stronglyMeasurable hmSup_le stronglyMeasurable_condExp integrable_condExp,
        ← ofReal_integral_norm_eq_lintegral_eNorm
          ((integrable_condExp (m := (Q k).sigma)).sub integrable_condExp)]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hce_eq k] with ω hω
      simp only [Pi.sub_apply, Real.norm_eq_abs]; rw [← hω]
    refine Filter.Tendsto.congr
      (fun k ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _))
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn)
  choose f_lim hf_lim_meas hf_lim_int hf_lim_tend using hscalar_conv
  have hex_subseq (N : ℕ) : ∃ m : ℕ, N ≤ m ∧
      ∀ j ≤ N, ∫ ω, |φ j (h m ω) - f_lim j ω| ∂μ < (1 / 2 : ℝ) ^ (N + 1) := by
    choose M hM using fun j : Fin (N + 1) ↦
      Metric.tendsto_atTop.mp (hf_lim_tend j) ((1 / 2 : ℝ) ^ (N + 1)) (by positivity)
    refine ⟨max N ((Finset.univ : Finset (Fin (N + 1))).sup M), le_max_left _ _, fun j hj ↦ ?_⟩
    have hd := hM ⟨j, Nat.lt_succ_of_le hj⟩ (max N ((Finset.univ : Finset (Fin (N + 1))).sup M))
      ((Finset.le_sup (Finset.mem_univ _)).trans (le_max_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
  choose m_step hm_ge hm_int_lt using hex_subseq
  let sub : ℕ → ℕ := Nat.rec (m_step 0) fun N prev ↦ m_step (max (prev + 1) (N + 1))
  have hsub_strict : StrictMono sub := strictMono_nat_of_lt_succ fun N ↦
    Nat.lt_of_succ_le ((le_max_left _ _).trans (hm_ge _))
  have hae_conv : ∀ᵐ ω ∂μ, ∀ j : ℕ,
      Tendsto (fun N ↦ φ j (h (sub N) ω)) atTop (𝓝 (f_lim j ω)) := by
    rw [ae_all_iff]; intro j
    have hshift := tendsto_ae_of_sum_integral_abs_le μ
      (fun K ω ↦ φ j (h (sub (K + j + 1)) ω)) (f_lim j)
      (fun K ↦ (φ j).integrable_comp (hh_int_m0 (sub (K + j + 1)))) (hf_lim_int j)
      ((1 / 2 : ℝ) ^ (j + 2)) (by positivity) fun K ↦ by
        have hj_le : j ≤ max (sub (K + j) + 1) (K + j + 1) :=
          (Nat.le_add_left j K).trans ((Nat.le_succ _).trans (le_max_right _ _))
        calc ∫ ω, |φ j (h (sub (K + j + 1)) ω) - f_lim j ω| ∂μ
            ≤ (1 / 2 : ℝ) ^ (max (sub (K + j) + 1) (K + j + 1) + 1) := (hm_int_lt _ j hj_le).le
          _ ≤ (1 / 2 : ℝ) ^ (K + j + 2) := pow_le_pow_of_le_one (by positivity) (by norm_num)
              (Nat.add_le_add_right (le_max_right _ _) 1)
          _ = (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ K := by rw [← pow_add]; congr 1; omega
    filter_upwards [hshift] with ω hω
    have hidx (K : ℕ) : K + j + 1 = K + (j + 1) := by omega
    exact (tendsto_add_atTop_iff_nat (j + 1)).mp
      (Filter.Tendsto.congr (fun K ↦ by simp only [hidx]) hω)
  have hex_pt (ω : Ω) : ∃ y : E0, ‖y‖ ≤ 1 ∧
      ((∀ j : ℕ, Tendsto (fun N ↦ φ j (h (sub N) ω)) atTop (𝓝 (f_lim j ω))) →
        ∀ j : ℕ, φ j y = f_lim j ω) := by
    by_cases hω : ∀ j : ℕ, Tendsto (fun N ↦ φ j (h (sub N) ω)) atTop (𝓝 (f_lim j ω))
    · obtain ⟨_, ⟨y, hy_ball, rfl⟩, σ, hσ_mono, hσ_tend⟩ :=
        (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hball_compact) fun N ↦
          mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hh_norm (sub N) ω))
      refine ⟨y, mem_closedBall_zero_iff.mp hy_ball, fun _ j ↦ tendsto_nhds_unique
        (((LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ E0).flip)
          (φ j)).tendsto (toWeakSpace ℝ E0 y)).comp hσ_tend)
        ((hω j).comp hσ_mono.tendsto_atTop)⟩
    · exact ⟨0, by simp, fun h' ↦ absurd h' hω⟩
  choose g0 hg0_norm hg0_eq using hex_pt
  have hg0_meas : AEStronglyMeasurable[⨆ k, (Q k).sigma] g0 μ := by
    have hle_meas (m : MeasurableSpace Ω) {ψ : Ω → ℝ} (hψ : StronglyMeasurable[m] ψ) (c : ℝ) :
        MeasurableSet[m] {ω | ψ ω ≤ c} := hψ.measurable measurableSet_Iic
    let good : ℕ → ℕ → Set Ω := fun k j ↦ ⋂ n : ℕ, {ω | |f_lim n ω - φ n (d j)| ≤ 1 / ((k : ℝ) + 1)}
    have hgood_meas (k j : ℕ) : MeasurableSet[⨆ r, (Q r).sigma] (good k j) :=
      @MeasurableSet.iInter _ _ (⨆ r, (Q r).sigma) _ _ fun n ↦
        hle_meas (⨆ r, (Q r).sigma) ((hf_lim_meas n).sub stronglyMeasurable_const).norm _
    let approxStep : ℕ → ℕ → (Ω → E0) → Ω → E0 := fun k M prev ω ↦
      Nat.rec prev (fun j ih ω' ↦ if ω' ∈ good k j then d j else ih ω') M ω
    have happroxStep_meas (k M : ℕ) {prev : Ω → E0}
        (hprev : StronglyMeasurable[⨆ r, (Q r).sigma] prev) :
        StronglyMeasurable[⨆ r, (Q r).sigma] (approxStep k M prev) := by
      induction M with
      | zero => exact hprev
      | succ M ih => exact StronglyMeasurable.ite (hgood_meas k M) stronglyMeasurable_const ih
    let approx : ℕ → Ω → E0 := fun M ↦
      Nat.rec (fun _ ↦ 0) (fun k prev ↦ approxStep k M prev) (M + 1)
    have happrox_meas (M : ℕ) : StronglyMeasurable[⨆ r, (Q r).sigma] (approx M) := by
      dsimp [approx]
      have hrec : ∀ K : ℕ, StronglyMeasurable[⨆ r, (Q r).sigma]
          (Nat.rec (fun _ ↦ (0 : E0)) (fun k prev ↦ approxStep k M prev) K) := by
        intro K; induction K with
        | zero => exact stronglyMeasurable_const
        | succ K ih => exact happroxStep_meas K M ih
      exact hrec (M + 1)
    have happroxStep_mem {k M : ℕ} {prev : Ω → E0} {ω : Ω}
        (hhit : ∃ j < M, ω ∈ good k j) :
        ∃ j : ℕ, ω ∈ good k j ∧ approxStep k M prev ω = d j := by
      induction M with
      | zero => rcases hhit with ⟨j, hj, _⟩; exact absurd hj (Nat.not_lt_zero j)
      | succ M ih =>
        rcases hhit with ⟨j, hj, hgj⟩
        by_cases hM : ω ∈ good k M
        · exact ⟨M, hM, ite_eq_left hM⟩
        · have hj' : j < M := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun heq ↦ hM (heq ▸ hgj)
          obtain ⟨j', hj', heq'⟩ := ih ⟨j, hj', hgj⟩
          exact ⟨j', hj', (ite_eq_right hM).trans heq'⟩
    have happroxStep_eq_prev {k M : ℕ} {prev : Ω → E0} {ω : Ω}
        (hmiss : ∀ j < M, ω ∉ good k j) : approxStep k M prev ω = prev ω := by
      induction M with
      | zero => rfl
      | succ M ih =>
        have hM : ω ∉ good k M := hmiss M (Nat.lt_succ_self M)
        exact (ite_eq_right hM).trans (ih fun j hj ↦ hmiss j (Nat.lt_succ_of_lt hj))
    have happrox_spec {M k₀ j₀ : ℕ} {ω : Ω} (hk₀ : k₀ ≤ M) (hj₀ : j₀ < M)
        (hgood : ω ∈ good k₀ j₀) :
        ∃ k ≥ k₀, ∃ j : ℕ, ω ∈ good k j ∧ approx M ω = d j := by
      have hgen : ∀ K : ℕ, k₀ < K →
          ∃ k ≥ k₀, ∃ j : ℕ, ω ∈ good k j ∧
            Nat.rec (fun _ ↦ (0 : E0)) (fun k prev ↦ approxStep k M prev) K ω = d j := by
        intro K; induction K with
        | zero => intro hlt; exact absurd hlt (Nat.not_lt_zero k₀)
        | succ K ih =>
          intro hK_gt
          by_cases hhit : ∃ j < M, ω ∈ good K j
          · obtain ⟨j, hj, heq⟩ := happroxStep_mem (k := K) (M := M) (prev := _) hhit
            exact ⟨K, Nat.le_of_lt_succ hK_gt, j, hj, heq⟩
          · push Not at hhit
            have hk_lt : k₀ < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp hK_gt) fun heq ↦
              hhit j₀ hj₀ (heq ▸ hgood)
            obtain ⟨k', hk', j', hj', heq'⟩ := ih hk_lt
            exact ⟨k', hk', j', hj',
              (happroxStep_eq_prev hhit).trans heq'⟩
      exact hgen (M + 1) (Nat.lt_succ_of_le hk₀)
    have hae_trim : ∀ᵐ ω ∂(μ.trim hmSup_le),
        ∀ j : ℕ, Tendsto (fun N ↦ φ j (h (sub N) ω)) atTop (𝓝 (f_lim j ω)) := by
      rw [ae_all_iff]; intro j
      have hSj_eq : {ω | Tendsto (fun N ↦ φ j (h (sub N) ω)) atTop (𝓝 (f_lim j ω))} =
          ⋂ m : ℕ, ⋃ N₀ : ℕ, ⋂ N ≥ N₀,
            {ω | |φ j (h (sub N) ω) - f_lim j ω| ≤ 1 / ((m : ℝ) + 1)} := by
        ext ω; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, Real.dist_eq]
        refine ⟨fun h m ↦ ?_, fun h ε hε ↦ ?_⟩
        · obtain ⟨N₀, hN₀⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
          exact ⟨N₀, fun N hN ↦ (hN₀ N hN).le⟩
        · obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
          obtain ⟨N₀, hN₀⟩ := h m
          have h1m : 1 / ((m : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).mp hm; nlinarith
          exact ⟨N₀, fun N hN ↦ (hN₀ N hN).trans_lt h1m⟩
      have hSj : MeasurableSet[⨆ r, (Q r).sigma]
          {ω | Tendsto (fun N ↦ φ j (h (sub N) ω)) atTop (𝓝 (f_lim j ω))} := by
        rw [hSj_eq]
        refine @MeasurableSet.iInter _ _ (⨆ r, (Q r).sigma) _ _ fun m ↦
          @MeasurableSet.iUnion _ _ (⨆ r, (Q r).sigma) _ _ fun N₀ ↦
            @MeasurableSet.biInter _ _ (⨆ r, (Q r).sigma) _ _ (Set.to_countable {N | N ≥ N₀})
              fun N _ ↦ hle_meas (⨆ r, (Q r).sigma)
                (((φ j).continuous.comp_stronglyMeasurable
                  ((hh_meas (sub N)).mono (le_iSup (fun r ↦ (Q r).sigma) (sub N)))).sub
                  (hf_lim_meas j)).norm _
      change (μ.trim hmSup_le) {ω | Tendsto (fun N ↦ φ j (h (sub N) ω)) atTop (𝓝 (f_lim j ω))}ᶜ = 0
      rw [trim_measurableSet_eq hmSup_le hSj.compl]; exact ae_iff.mp ((ae_all_iff.mp hae_conv) j)
    have h_trim : AEStronglyMeasurable[⨆ r, (Q r).sigma] g0 (μ.trim hmSup_le) := by
      refine aestronglyMeasurable_of_tendsto_ae (m₀ := ⨆ r, (Q r).sigma) atTop
        (fun k ↦ (happrox_meas k).aestronglyMeasurable) ?_
      filter_upwards [hae_trim] with ω hω
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
      obtain ⟨j₀, hj₀⟩ :=
        Metric.mem_closure_range_iff.mp (hd_dense (g0 ω)) (1 / ((k₀ : ℝ) + 1)) (by positivity)
      rw [dist_eq_norm] at hj₀
      have hj₀_good : ω ∈ good k₀ j₀ := mem_iInter.mpr fun n ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [← hg0_eq ω hω n, ← map_sub]; exact (hφ_le n _).trans hj₀.le
      refine ⟨max k₀ (j₀ + 1), fun M hM ↦ ?_⟩
      obtain ⟨k, hk_ge, j, hgj, hj_eq⟩ := happrox_spec
        ((le_max_left _ _).trans hM) (Nat.lt_of_succ_le ((le_max_right _ _).trans hM)) hj₀_good
      have hk_le_k₀ : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
      have h1k_lt : 1 / ((k : ℝ) + 1) < ε := by
        have h1 : 1 < (k₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hk₀
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      rw [dist_eq_norm, hj_eq, hnorm_E0 (d j - g0 ω)]
      refine (ciSup_le fun n ↦ ?_).trans_lt h1k_lt
      rw [map_sub, abs_sub_comm, hg0_eq ω hω n]; exact mem_iInter.mp hgj n
    exact ⟨h_trim.choose, h_trim.choose_spec.1, ae_eq_of_ae_eq_trim h_trim.choose_spec.2⟩
  let g : Ω → E := fun ω ↦ (g0 ω : E)
  have hg_int_m0 : Integrable g μ :=
    Integrable.of_bound ((E0.subtypeL.continuous.comp_aestronglyMeasurable hg0_meas).mono hmSup_le)
      1 (Eventually.of_forall fun ω ↦ hg0_norm ω)
  have h_union (k : ℕ) {B : Set Ω} (hB : MeasurableSet[(Q k).sigma] B) :
      ν B = ∫ ω in B, g ω ∂μ := by
    have hB_m0 : MeasurableSet[m0] B := (Q k).sigma_le B hB
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ℓ ↦ ?_
    let ℓ0 : StrongDual ℝ E0 := ℓ.comp E0.subtypeL
    have htend_ℓ :
        Tendsto (fun N ↦ ∫ ω in B, ℓ0 (h (sub N) ω) ∂μ) atTop (𝓝 (∫ ω in B, ℓ0 (g0 ω) ∂μ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ℓ0‖)
        (fun N ↦ ((ℓ0.continuous.comp_stronglyMeasurable
          ((hh_meas (sub N)).mono ((Q (sub N)).sigma_le))).aestronglyMeasurable).restrict)
        (integrable_const ‖ℓ0‖) (fun N ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (ℓ0.le_opNorm _).trans
            ((mul_le_mul_of_nonneg_left (hh_norm (sub N) ω) (norm_nonneg ℓ0)).trans_eq
              (mul_one _))) ?_
      rw [ae_restrict_iff' hB_m0]; filter_upwards [hae_conv] with ω hω _
      refine ((LinearMap.IsWeak.continuous_eval
        (WeakBilin.pairing (topDualPairing ℝ E0).flip) ℓ0).tendsto
        (toWeakSpace ℝ E0 (g0 ω))).comp
        (hball_compact.le_nhds_of_unique_clusterPt
          (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N ↦
            mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hh_norm (sub N) ω)))) ?_)
      rintro _ ⟨y, _, rfl⟩ hcl
      have hy_eq : y = g0 ω := Subtype.ext <| sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
        have h0 : (‖y - g0 ω‖ : ℝ) = 0 := by
          rw [hnorm_E0 (y - g0 ω)]
          refine le_antisymm (ciSup_le fun j ↦ ?_)
            (le_ciSup_of_le ⟨‖y - g0 ω‖, forall_mem_range.mpr fun j ↦ hφ_le j _⟩ 0 (abs_nonneg _))
          obtain ⟨σ, hσ_mono, hσ_tend⟩ := subseq_tendsto_of_neBot
            (hcl.map (LinearMap.IsWeak.continuous_eval
              (WeakBilin.pairing (topDualPairing ℝ E0).flip) (φ j)).continuousAt
              tendsto_map)
          have hpt : (φ j) y = f_lim j ω :=
            tendsto_nhds_unique hσ_tend ((hω j).comp hσ_mono.tendsto_atTop)
          rw [map_sub, hpt, hg0_eq ω hω j, sub_self, abs_zero]
        exact le_of_eq (by exact_mod_cast h0)
      rw [hy_eq]
    have hconst : ∀ᶠ N in atTop, ∫ ω in B, ℓ0 (h (sub N) ω) ∂μ = ℓ (ν B) :=
      (eventually_ge_atTop k).mono fun N hNk ↦ by
        rw [ℓ0.integral_comp_comm (hh_int_m0 (sub N)).integrableOn]
        change ℓ ((∫ ω in B, h (sub N) ω ∂μ : E0) : E) = ℓ (ν B)
        rw [hh_setInt (sub N) (hQ_mono (hNk.trans (hsub_strict.id_le N)) B hB)]
    rw [← tendsto_nhds_unique htend_ℓ (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)),
      ← ContinuousLinearMap.integral_comp_comm ℓ hg_int_m0.integrableOn]; rfl
  refine ⟨g, hmSup_eq ▸ E0.subtypeL.continuous.comp_aestronglyMeasurable hg0_meas,
    fun ω ↦ hg0_norm ω, fun B hB ↦ ?_⟩
  rw [← hmSup_eq] at hB
  have hpi : IsPiSystem {B : Set Ω | ∃ k : ℕ, MeasurableSet[(Q k).sigma] B} := by
    rw [Set.ofPred_exists]
    exact isPiSystem_iUnion_of_monotone _ (fun k ↦ (Q k).sigma.isPiSystem_measurableSet)
      fun _ _ h s hs ↦ hQ_mono h s hs
  induction B, hB using
      MeasurableSpace.induction_on_inter (MeasurableSpace.measurableSpace_iSup_eq _) hpi with
  | empty => simp
  | basic B hB' => obtain ⟨k, hk⟩ := hB'; exact h_union k hk
  | compl B hB' ih =>
    have hB_m0 : MeasurableSet[m0] B := hmSup_le B hB'
    have hν_compl := ν.of_union disjoint_compl_right hB_m0 hB_m0.compl
    have hint_compl := setIntegral_union disjoint_compl_right hB_m0.compl
      hg_int_m0.integrableOn hg_int_m0.integrableOn
    rw [union_compl_self] at hν_compl hint_compl
    rw [← h_union 0 MeasurableSet.univ, hν_compl, ih] at hint_compl
    exact add_left_cancel hint_compl
  | iUnion f hdisj hf_meas ih =>
    have hf_m0 : ∀ k, MeasurableSet[m0] (f k) := fun k ↦ hmSup_le (f k) (hf_meas k)
    have hs1 := ν.m_iUnion hf_m0 hdisj
    have hs2 := hasSum_integral_iUnion hf_m0 hdisj hg_int_m0.integrableOn
    simp_rw [ih] at hs1; exact hs1.unique hs2

private lemma phillips_of_norm_le_measureReal
    {Ω E : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (ν : MeasureTheory.VectorMeasure Ω E)
    (hdom : ∀ A : Set Ω, MeasurableSet[m0] A → ‖ν A‖ ≤ μ.real A) :
    ∃ g : Ω → E, Integrable g μ ∧
      ∀ A : Set Ω, MeasurableSet[m0] A → ν A = ∫ ω in A, g ω ∂μ := by
  classical
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  let State := Σ (P : ℕ → FinMeasPartition m0),
    {g : Ω → E // AEStronglyMeasurable[⨆ k : ℕ, (P k).sigma] g μ ∧ (∀ ω, ‖g ω‖ ≤ 1) ∧
      ∀ B : Set Ω, MeasurableSet[⨆ k : ℕ, (P k).sigma] B → ν B = ∫ ω in B, g ω ∂μ}
  let discr (st : State) : ℝ :=
    sSup {r | ∃ A : Set Ω, MeasurableSet[m0] A ∧ r = ‖ν A - ∫ ω in A, st.2.val ω ∂μ‖}
  have hdiscr_nonneg (st : State) : 0 ≤ discr st :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hdiscr_bdd (st : State) :
      BddAbove {r | ∃ A : Set Ω, MeasurableSet[m0] A ∧ r = ‖ν A - ∫ ω in A, st.2.val ω ∂μ‖} := by
    refine ⟨2 * μ.real Set.univ, ?_⟩; rintro _ ⟨A, hA, rfl⟩
    have hg_int : Integrable st.2.val μ :=
      Integrable.of_bound (st.2.property.1.mono (iSup_le fun k ↦ (st.1 k).sigma_le)) 1
        (Eventually.of_forall st.2.property.2.1)
    have h1 : ‖ν A‖ ≤ μ.real Set.univ := (hdom A hA).trans (measureReal_mono (subset_univ A))
    have h2 : ‖∫ ω in A, st.2.val ω ∂μ‖ ≤ μ.real Set.univ :=
      (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on hg_int.norm.integrableOn (integrable_const 1).integrableOn hA
          fun ω _ ↦ st.2.property.2.1 ω).trans (by simpa using measureReal_mono (subset_univ A))
    exact (norm_sub_le _ _).trans (by linarith)
  have hex_next (st : State) : ∃ st' : State,
      (∀ k, ∃ m, (st.1 k).sigma ≤ (st'.1 m).sigma) ∧
      ∃ A₀ : Set Ω, MeasurableSet[⨆ k : ℕ, (st'.1 k).sigma] A₀ ∧
        discr st / 2 ≤ ‖ν A₀ - ∫ ω in A₀, st.2.val ω ∂μ‖ := by
    by_cases hd0 : discr st = 0
    · obtain ⟨g', hg'_meas, hg'_norm, hg'_eq⟩ := phillips_countably_generated μ hE ν hdom st.1
      exact ⟨⟨st.1, ⟨g', hg'_meas, hg'_norm, hg'_eq⟩⟩, fun k ↦ ⟨k, le_rfl⟩, ∅,
        @MeasurableSet.empty _ (⨆ k, (st.1 k).sigma), by simp [hd0]⟩
    · have hd_pos : 0 < discr st := lt_of_le_of_ne (hdiscr_nonneg st) (Ne.symm hd0)
      obtain ⟨_, ⟨A₀, hA₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup
        (s := {r | ∃ A : Set Ω, MeasurableSet[m0] A ∧ r = ‖ν A - ∫ ω in A, st.2.val ω ∂μ‖})
        ⟨0, ∅, MeasurableSet.empty, by simp⟩ (half_lt_self hd_pos)
      let P' : ℕ → FinMeasPartition m0 := fun k ↦
        match k with | 0 => FinMeasPartition.twoSet hA₀ | k' + 1 => st.1 k'
      obtain ⟨g', hg'_meas, hg'_norm, hg'_eq⟩ := phillips_countably_generated μ hE ν hdom P'
      refine ⟨⟨P', ⟨g', hg'_meas, hg'_norm, hg'_eq⟩⟩, fun k ↦ ⟨k + 1, le_rfl⟩, A₀,
        (le_iSup (fun j ↦ (P' j).sigma) 0) A₀
          (MeasurableSpace.measurableSet_generateFrom
            (s := Set.range (P' 0).sets) ⟨(0 : Fin 2), rfl⟩), hgt.le⟩
  choose next hnext_le A_witness hA_witness_meas hA_witness_ge using hex_next
  let st0_P : ℕ → FinMeasPartition m0 := fun _ ↦ FinMeasPartition.twoSet MeasurableSet.univ
  have hex_st0 := phillips_countably_generated μ hE ν hdom st0_P
  let st0 : State := ⟨st0_P, ⟨hex_st0.choose, hex_st0.choose_spec.1,
    hex_st0.choose_spec.2.1, hex_st0.choose_spec.2.2⟩⟩
  let seq : ℕ → State := Nat.rec st0 fun _ s ↦ next s
  let G : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ k, ((seq n).1 k).sigma
  have hG_mono : Monotone G := monotone_nat_of_le_succ fun n ↦ iSup_le fun k ↦ by
    obtain ⟨m, hm⟩ := hnext_le (seq n) k
    exact hm.trans (le_iSup (fun j ↦ ((seq (n + 1)).1 j).sigma) m)
  have hG_le (n : ℕ) : G n ≤ m0 := iSup_le fun k ↦ ((seq n).1 k).sigma_le
  let f_seq (n : ℕ) : Ω → E := (seq n).2.val
  have hf_int (n : ℕ) : Integrable (f_seq n) μ :=
    Integrable.of_bound ((seq n).2.property.1.mono (hG_le n)) 1
      (Eventually.of_forall (seq n).2.property.2.1)
  let P_all : ℕ → FinMeasPartition m0 := fun m ↦ (seq (Nat.unpair m).1).1 (Nat.unpair m).2
  obtain ⟨g_inf, hg_inf_meas, hg_inf_norm, hg_inf_eq⟩ :=
    phillips_countably_generated μ hE ν hdom P_all
  let mAll : MeasurableSpace Ω := ⨆ m, (P_all m).sigma
  have hmAll_eq : mAll = ⨆ n, G n :=
    le_antisymm (iSup_le fun m ↦
      (le_iSup (fun j ↦ ((seq (Nat.unpair m).1).1 j).sigma) (Nat.unpair m).2).trans
        (le_iSup G (Nat.unpair m).1))
      (iSup_le fun n ↦ iSup_le fun k ↦ by
        have hp : P_all (Nat.pair n k) = (seq n).1 k := by simp [P_all, Nat.unpair_pair]
        rw [← hp]; exact le_iSup (fun m ↦ (P_all m).sigma) (Nat.pair n k))
  have hg_inf_m0 : Integrable g_inf μ :=
    Integrable.of_bound (hg_inf_meas.mono (iSup_le fun m ↦ (P_all m).sigma_le)) 1
      (Eventually.of_forall hg_inf_norm)
  have hce_seq (n : ℕ) : f_seq n =ᵐ[μ] μ[g_inf | G n] := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (hG_le n)
      (fun B _ _ ↦ (hf_int n).integrableOn) (fun B _ _ ↦ integrable_condExp.integrableOn)
      (fun B hB _ ↦ ?_) (seq n).2.property.1
      (stronglyMeasurable_condExp (μ := μ) (m := G n) (f := g_inf)).aestronglyMeasurable
    have hB_all : MeasurableSet[mAll] B := by rw [hmAll_eq]; exact le_iSup G n B hB
    rw [setIntegral_condExp (hG_le n) hg_inf_m0 hB,
      ← (seq n).2.property.2.2 B hB, ← hg_inf_eq B hB_all]
  have htend_seq := MeasureTheory.tendsto_eLpNorm_condExp_bochner hG_mono hG_le
    (memLp_one_iff_integrable.mpr hg_inf_m0) ENNReal.one_ne_top
  have htend_L1 : Tendsto (fun n ↦ ∫ ω, ‖f_seq n ω - g_inf ω‖ ∂μ) atTop (𝓝 0) := by
    have h_id : μ[g_inf | ⨆ n, G n] =ᵐ[μ] g_inf :=
      condExp_of_aestronglyMeasurable' (iSup_le hG_le) (hmAll_eq ▸ hg_inf_meas) hg_inf_m0
    have htend_enn :
        Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, ‖f_seq n ω - g_inf ω‖ ∂μ)) atTop (𝓝 0) := by
      refine htend_seq.congr fun n ↦ ?_
      have haesm : @AEStronglyMeasurable Ω E _ m0 _ (μ[g_inf | G n] - μ[g_inf | ⨆ k, G k]) μ :=
        ((stronglyMeasurable_condExp.mono (hG_le n)).sub
          (stronglyMeasurable_condExp.mono (iSup_le hG_le))).aestronglyMeasurable
      have hlint : ∫⁻ ω, ‖(μ[g_inf | G n] - μ[g_inf | ⨆ k, G k]) ω‖ₑ ∂μ =
          ∫⁻ ω, ‖(f_seq n - g_inf) ω‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hce_seq n, h_id] with ω h1 h2; simp only [Pi.sub_apply]; rw [← h1, h2]
      rw [eLpNorm_one_eq_lintegral_eNorm (m0 := m0) haesm, hlint,
        ← ofReal_integral_norm_eq_lintegral_eNorm ((hf_int n).sub hg_inf_m0)]
      simp only [Pi.sub_apply]
    refine Filter.Tendsto.congr
      (fun n ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _))
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn)
  have hdiff_set (n : ℕ) (B : Set Ω) :
      ‖∫ ω in B, f_seq n ω ∂μ - ∫ ω in B, g_inf ω ∂μ‖ ≤ ∫ ω, ‖f_seq n ω - g_inf ω‖ ∂μ := by
    rw [← integral_sub (hf_int n).integrableOn hg_inf_m0.integrableOn]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
      ((hf_int n).sub hg_inf_m0).norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
  refine ⟨g_inf, hg_inf_m0, fun A hA ↦ ?_⟩
  have hdiscr_tend : Tendsto (fun n ↦ discr (seq n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hdiscr_nonneg (seq n)) (fun n ↦ ?_)
      (by simpa using ((htend_L1.comp (tendsto_add_atTop_nat 1)).add htend_L1).const_mul 2)
    have h1 := hdiff_set (n + 1) (A_witness (seq n))
    have h2 := hdiff_set n (A_witness (seq n))
    rw [← (seq (n + 1)).2.property.2.2 _ (hA_witness_meas (seq n))] at h1
    have h3 : ‖ν (A_witness (seq n)) - ∫ ω in A_witness (seq n), f_seq n ω ∂μ‖ ≤
        ‖ν (A_witness (seq n)) - ∫ ω in A_witness (seq n), g_inf ω ∂μ‖ +
        ‖∫ ω in A_witness (seq n), g_inf ω ∂μ - ∫ ω in A_witness (seq n), f_seq n ω ∂μ‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (ν (A_witness (seq n)) - ∫ ω in A_witness (seq n), g_inf ω ∂μ)
        (∫ ω in A_witness (seq n), g_inf ω ∂μ - ∫ ω in A_witness (seq n), f_seq n ω ∂μ)
    rw [norm_sub_rev] at h2; linarith [hA_witness_ge (seq n)]
  have hnorm_zero : ‖ν A - ∫ ω in A, g_inf ω ∂μ‖ = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using hdiscr_tend.add htend_L1) fun n ↦ ?_)
      (norm_nonneg _)
    have htri : ‖ν A - ∫ ω in A, g_inf ω ∂μ‖ ≤
        ‖ν A - ∫ ω in A, f_seq n ω ∂μ‖ + ‖∫ ω in A, f_seq n ω ∂μ - ∫ ω in A, g_inf ω ∂μ‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (ν A - ∫ ω in A, f_seq n ω ∂μ) (∫ ω in A, f_seq n ω ∂μ - ∫ ω in A, g_inf ω ∂μ)
    exact htri.trans (add_le_add (le_csSup (hdiscr_bdd (seq n)) ⟨A, hA, rfl⟩) (hdiff_set n A))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

namespace MeasureTheory

/-- **Phillips's Reflexive RNP Theorem**: every reflexive real normed space (where
`NormedSpace.inclusionInDoubleDual ℝ E` is surjective) has the Radon–Nikodým Property. -/
theorem HasRadonNikodymProperty.of_surjective_inclusionInDoubleDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    HasRadonNikodymProperty ℝ E := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  intro Ω _ μ _ ν hvar hac
  let lam : Measure Ω := ν.variation
  have hlam_fin : IsFiniteMeasure lam := ⟨by
    simpa [lam, MeasureTheory.VectorMeasure.ennrealVariation,
      Measure.toENNRealVectorMeasure_apply] using hvar⟩
  have hlam_ac : lam ≪ μ := Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
    classical
    simp only [lam, MeasureTheory.VectorMeasure.variation_apply, preVariation_apply,
      MeasureTheory.VectorMeasure.ennrealToMeasure_apply hA, ennrealPreVariation_apply,
      preVariationFun_apply _ hA]
    refine le_antisymm (iSup_le fun P ↦ ?_) zero_le
    have hzero : ∀ p ∈ P.parts, ‖ν p.val‖ₑ = 0 := fun p hp ↦ by
      rw [hac p.val p.property (measure_mono_null (P.le hp) hμA), eNorm_zero]
    simp [Finset.sum_eq_zero hzero]
  have hdom : ∀ A : Set Ω, MeasurableSet A → ‖ν A‖ ≤ lam.real A := fun A _ ↦ by
    have he : ‖ν A‖ₑ ≤ lam A := MeasureTheory.VectorMeasure.eNorm_measure_le_variation ν A
    rw [← ofReal_norm] at he
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top lam A)).mp he
  obtain ⟨g, hg_int, hg_eq⟩ := phillips_of_norm_le_measureReal lam hE ν hdom
  let f : Ω → E := fun ω ↦ (lam.rnDeriv μ ω).toReal • g ω
  have hf_wd : μ.withDensityᵥ f = lam.withDensityᵥ g :=
    MeasureTheory.withDensityᵥ_rnDeriv_smul hlam_ac hg_int
  have hf_int : Integrable f μ := (integrable_rnDeriv_smul_iff hlam_ac).mpr hg_int
  refine ⟨f, hf_int, fun A hA ↦ ?_⟩
  rw [← MeasureTheory.withDensityᵥ_apply hf_int hA, hf_wd,
    MeasureTheory.withDensityᵥ_apply hg_int hA, hg_eq A hA]

/-- Every finite-dimensional real normed space has the Radon–Nikodým Property. -/
theorem HasRadonNikodymProperty.of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasRadonNikodymProperty ℝ E :=
  HasRadonNikodymProperty.of_surjective_inclusionInDoubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- Every `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) has the Radon–Nikodým Property over itself. -/
theorem hasRadonNikodymProperty_self (𝕜 : Type*) [RCLike 𝕜] : HasRadonNikodymProperty 𝕜 𝕜 := by
  intro Ω _ μ _ ν _ hac
  let νRe : MeasureTheory.SignedMeasure Ω := ν.mapRange (RCLike.re : 𝕜 →+ ℝ) RCLike.continuous_re
  let νIm : MeasureTheory.SignedMeasure Ω := ν.mapRange (RCLike.im : 𝕜 →+ ℝ) RCLike.continuous_im
  have hacRe : νRe ≪ᵥ μ.toENNRealVectorMeasure :=
    MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
      change RCLike.re (ν A) = 0; rw [hac A hA hμA, map_zero]
  have hacIm : νIm ≪ᵥ μ.toENNRealVectorMeasure :=
    MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hμA
      change RCLike.im (ν A) = 0; rw [hac A hA hμA, map_zero]
  let fRe : Ω → ℝ := νRe.rnDeriv μ
  let fIm : Ω → ℝ := νIm.rnDeriv μ
  have hfRe_int : Integrable fRe μ := MeasureTheory.SignedMeasure.integrable_rnDeriv νRe μ
  have hfIm_int : Integrable fIm μ := MeasureTheory.SignedMeasure.integrable_rnDeriv νIm μ
  let ofRealM : ℝ →L[ℝ] 𝕜 :=
    LinearMap.mkContinuous
      { toFun := fun r ↦ (r : 𝕜)
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by simp }
      1 fun r ↦ by simp
  have h1_int : Integrable (fun ω ↦ ofRealM (fRe ω)) μ := ofRealM.integrable_comp hfRe_int
  have h2_int : Integrable (fun ω ↦ ofRealM (fIm ω) * RCLike.I) μ :=
    (ofRealM.integrable_comp hfIm_int).mul_const RCLike.I
  let f : Ω → 𝕜 := fun ω ↦ (fRe ω : 𝕜) + (fIm ω : 𝕜) * RCLike.I
  refine ⟨f, h1_int.add h2_int, fun A hA ↦ ?_⟩
  have hRe_eq : ∫ ω in A, fRe ω ∂μ = RCLike.re (ν A) := by
    rw [← MeasureTheory.withDensityᵥ_apply hfRe_int hA,
      MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq νRe μ hacRe]; rfl
  have hIm_eq : ∫ ω in A, fIm ω ∂μ = RCLike.im (ν A) := by
    rw [← MeasureTheory.withDensityᵥ_apply hfIm_int hA,
      MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq νIm μ hacIm]; rfl
  exact calc ν A
      = (RCLike.re (ν A) : 𝕜) + (RCLike.im (ν A) : 𝕜) * RCLike.I := (RCLike.re_add_im _).symm
    _ = ofRealM (∫ ω in A, fRe ω ∂μ) + ofRealM (∫ ω in A, fIm ω ∂μ) * RCLike.I := by
        rw [hRe_eq, hIm_eq]; rfl
    _ = (∫ ω in A, ofRealM (fRe ω) ∂μ) + (∫ ω in A, ofRealM (fIm ω) ∂μ) * RCLike.I := by
        rw [ofRealM.integral_comp_comm hfRe_int.integrableOn,
          ofRealM.integral_comp_comm hfIm_int.integrableOn]
    _ = (∫ ω in A, ofRealM (fRe ω) ∂μ) + (∫ ω in A, ofRealM (fIm ω) * RCLike.I ∂μ) := by
        congr 1
        exact (MeasureTheory.integral_mul_const (μ := μ.restrict A) (RCLike.I : 𝕜)
          (fun ω ↦ ofRealM (fIm ω))).symm
    _ = ∫ ω in A, f ω ∂μ := by
        rw [← integral_add h1_int.integrableOn h2_int.integrableOn]
        simp [f, ofRealM]

end MeasureTheory

/-! ### Countably Additive Vector Measures from Dominated Finitely Additive Cells -/

private lemma exists_unit_lt_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {η : ℝ} (hη : 0 < η) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ ‖T‖ - η < ‖T x‖ := by
  by_contra hall; push Not at hall
  have hη_le : 0 ≤ ‖T‖ - η := by have := hall 0 (by simp); simp at this; linarith
  have hle : ‖T‖ ≤ ‖T‖ - η := ContinuousLinearMap.opNorm_le_bound T hη_le fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ hx_pos.ne']
      have h1 := hall (‖x‖⁻¹ • x) hu1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_le_iff₀ hx_pos] at h1
      linarith
  linarith

private lemma exists_unit_lt_apply_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : StrongDual ℝ E) {η : ℝ} (hη : 0 < η) : ∃ x : E, ‖x‖ ≤ 1 ∧ ‖T‖ - η < T x := by
  obtain ⟨x, hx, hTx⟩ := exists_unit_lt_apply T hη
  rw [Real.norm_eq_abs] at hTx
  rcases le_or_gt 0 (T x) with h0 | h0
  · exact ⟨x, hx, by rwa [abs_of_nonneg h0] at hTx⟩
  · exact ⟨-x, by rwa [norm_neg], by rw [map_neg]; rwa [abs_of_neg h0] at hTx⟩

private structure AdditiveCellData {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] where
  cell : ∀ A : Set Ω, MeasurableSet A → E
  hempty : cell ∅ MeasurableSet.empty = 0
  hunion : ∀ {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B),
    Disjoint A B → cell (A ∪ B) (hA.union hB) = cell A hA + cell B hB
  α : ∀ A : Set Ω, MeasurableSet A → ℝ
  hα_nonneg : ∀ {A : Set Ω} (hA : MeasurableSet A), 0 ≤ α A hA
  hα_empty : α ∅ MeasurableSet.empty = 0
  hα_union : ∀ {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B),
    Disjoint A B → α (A ∪ B) (hA.union hB) = α A hA + α B hB
  M : ℝ
  hM : 0 ≤ M
  hα_le : ∀ {A : Set Ω} (hA : MeasurableSet A), α A hA ≤ M
  hα_cont : ∀ ε > 0, ∃ δ > 0, ∀ {A : Set Ω} (hA : MeasurableSet A), μ.real A < δ → α A hA < ε
  hbound : ∀ {A : Set Ω} (hA : MeasurableSet A), ‖cell A hA‖ ≤ α A hA

private lemma AdditiveCellData.sum_α_biUnion {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (D : AdditiveCellData μ (E := E)) {ι : Type*} (S : Finset ι)
    {f : ι → Set Ω} (hf : ∀ i ∈ S, MeasurableSet (f i))
    (hdisj : (S : Set ι).PairwiseDisjoint f) :
    ∑ i ∈ S.attach, D.α (f i.val) (hf i.val i.property) =
      D.α (⋃ i ∈ S, f i) (Finset.measurableSet_biUnion S hf) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [D.hα_empty]
  | insert a S ha ih =>
    have hdisj_a : Disjoint (f a) (⋃ i ∈ S, f i) := Set.disjoint_iUnion₂_right.mpr fun b hb ↦
      hdisj (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hb)
        (ne_of_mem_of_not_mem hb ha).symm
    have hmeas_S : MeasurableSet (⋃ i ∈ S, f i) :=
      Finset.measurableSet_biUnion S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have himg : ∑ x ∈ S.attach.image (fun x : {i // i ∈ S} ↦
        (⟨x.val, Finset.mem_insert_of_mem x.property⟩ : {i // i ∈ insert a S})),
        D.α (f x.val) (hf x.val x.property) =
        ∑ x ∈ S.attach, D.α (f x.val) (hf x.val (Finset.mem_insert_of_mem x.property)) :=
      Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), himg,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a S))),
      ← D.hα_union (hf a (Finset.mem_insert_self a S)) hmeas_S hdisj_a]
    congr 1; ext ω; simp

private noncomputable def AdditiveCellData.toVectorMeasure {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [CompleteSpace E]
    (D : AdditiveCellData μ (E := E)) : MeasureTheory.VectorMeasure Ω E where
  measureOf' A := by classical exact if hA : MeasurableSet A then D.cell A hA else 0
  empty' := by classical simp only [MeasurableSet.empty, ↓reduceDIte, D.hempty]
  not_measurable' _ hA := by classical exact dite_eq_right hA
  m_iUnion' f hf hdisj := by
    classical
    have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
    simp only [hf, hU, ↓reduceDIte]
    have hsum_norm : Summable fun i ↦ ‖D.cell (f i) (hf i)‖ :=
      summable_of_sum_le (c := D.M) (fun _ ↦ norm_nonneg _) fun F ↦
        (Finset.sum_le_sum fun i _ ↦ D.hbound (hf i)).trans <| by
          rw [← Finset.sum_attach F,
            D.sum_α_biUnion F (fun i _ ↦ hf i) (fun i _ j _ hij ↦ hdisj hij)]
          exact D.hα_le _
    let UN : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, f i
    have hUN_meas (N : ℕ) : MeasurableSet (UN N) := Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hfin_sum (N : ℕ) :
        ∑ i ∈ Finset.range N, D.cell (f i) (hf i) = D.cell (UN N) (hUN_meas N) := by
      induction N with
      | zero => simpa [UN] using D.hempty.symm
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisjN : Disjoint (UN N) (f N) :=
          Set.disjoint_iUnion₂_left.mpr fun i hi ↦ hdisj (Finset.mem_range.mp hi).ne
        have hset : UN (N + 1) = UN N ∪ f N := by
          ext ω; simp only [UN, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, mem_union]
          exact ⟨fun ⟨i, hi, hω⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hω⟩) (fun h ↦ Or.inr (h ▸ hω)),
            fun h ↦ h.elim (fun ⟨i, hi, hω⟩ ↦ ⟨i, Or.inl hi, hω⟩) (fun hω ↦ ⟨N, Or.inr rfl, hω⟩)⟩
        rw [← D.hunion (hUN_meas N) (hf N) hdisjN]; congr 1; exact hset.symm
    let RN : ℕ → Set Ω := fun N ↦ (⋃ i, f i) \ UN N
    have hRN_meas (N : ℕ) : MeasurableSet (RN N) := hU.diff (hUN_meas N)
    have hRN_iInter : (⋂ N, RN N) = ∅ := by
      ext ω; simp only [RN, UN, mem_iInter, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false,
        iff_false]
      intro hall; obtain ⟨(i : ℕ), hi⟩ := (hall 0).1
      exact (hall (i + 1)).2 ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩
    have hμ_RN : Tendsto (fun N ↦ μ.real (RN N)) atTop (𝓝 0) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun N ↦ (hRN_meas N).nullMeasurableSet)
        (fun _ _ hmn ↦ sdiff_subset_sdiff_right
          (Set.biUnion_subset_biUnion_left (Finset.range_mono hmn))) ⟨0, measure_ne_top μ _⟩
      rw [hRN_iInter, measure_empty] at ht
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    have htend : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, D.cell (f i) (hf i))
        atTop (𝓝 (D.cell (⋃ i, f i) hU)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_small⟩ := D.hα_cont ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hμ_RN δ hδ
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hset : UN N ∪ RN N = ⋃ i, f i :=
        union_sdiff_cancel (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)
      have h2 :
          D.cell (⋃ i, f i) hU = D.cell (UN N) (hUN_meas N) + D.cell (RN N) (hRN_meas N) := by
        rw [← D.hunion (hUN_meas N) (hRN_meas N) disjoint_sdiff_right]; congr 1; exact hset.symm
      have hd := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
      rw [Real.dist_eq, sub_zero, abs_norm, hfin_sum N, norm_sub_rev, h2, add_sub_cancel_left]
      exact (D.hbound (hRN_meas N)).trans_lt (hδ_small (hRN_meas N) hd)
    exact (tendsto_nhds_unique (Summable.of_norm hsum_norm).hasSum.tendsto_sum_nat htend) ▸
      (Summable.of_norm hsum_norm).hasSum

private lemma AdditiveCellData.apply {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [CompleteSpace E]
    (D : AdditiveCellData μ (E := E)) {A : Set Ω} (hA : MeasurableSet A) :
    D.toVectorMeasure A = D.cell A hA := by
  classical exact dite_eq_left hA

private lemma AdditiveCellData.ennrealVariation_lt_top {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [CompleteSpace E]
    (D : AdditiveCellData μ (E := E)) : D.toVectorMeasure.ennrealVariation Set.univ < ⊤ := by
  classical
  simp only [MeasureTheory.VectorMeasure.ennrealVariation_apply _ MeasurableSet.univ,
    MeasureTheory.VectorMeasure.variation_apply, preVariation_apply,
    MeasureTheory.VectorMeasure.ennrealToMeasure_apply MeasurableSet.univ,
    ennrealPreVariation_apply, preVariationFun_apply _ MeasurableSet.univ]
  refine (iSup_le fun P ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := D.M))
  calc ∑ p ∈ P.parts, ‖D.toVectorMeasure p.val‖ₑ
      ≤ ∑ p ∈ P.parts, ENNReal.ofReal (D.α p.val p.property) :=
        Finset.sum_le_sum fun p _ ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((D.apply p.property).symm ▸ D.hbound p.property)
    _ = ENNReal.ofReal (∑ p ∈ P.parts.attach, D.α p.val.val p.val.property) := by
        rw [Finset.sum_attach P.parts fun p ↦ D.α p.val p.property,
          ENNReal.ofReal_sum_of_nonneg fun p _ ↦ D.hα_nonneg p.property]
    _ = ENNReal.ofReal (D.α (⋃ p ∈ P.parts, p.val)
          (Finset.measurableSet_biUnion P.parts fun p _ ↦ p.property)) := by
        rw [D.sum_α_biUnion P.parts (fun p _ ↦ p.property) fun p hp q hq hpq ↦
          Set.disjoint_left.mpr fun ω hωp hωq ↦ (P.disjoint hp hq hpq).le_bot ⟨hωp, hωq⟩]
    _ ≤ ENNReal.ofReal D.M := ENNReal.ofReal_le_ofReal (D.hα_le _)

private lemma AdditiveCellData.eq_zero_of_measure_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [CompleteSpace E]
    (D : AdditiveCellData μ (E := E)) {A : Set Ω} (hA : MeasurableSet A) (hμA : μ A = 0) :
    D.toVectorMeasure A = 0 := by
  refine norm_le_zero_iff.mp ((D.apply hA).symm ▸ D.hbound hA |>.trans
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_))
  obtain ⟨δ, hδ, hδ_small⟩ := D.hα_cont ε hε
  linarith [hδ_small hA (by simpa [Measure.real, hμA] using hδ)]

private def AdditiveCellData.ofMeasureReal {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup E] (cell : ∀ A : Set Ω, MeasurableSet A → E)
    (hempty : cell ∅ MeasurableSet.empty = 0)
    (hunion : ∀ {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B),
      Disjoint A B → cell (A ∪ B) (hA.union hB) = cell A hA + cell B hB)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ {A : Set Ω} (hA : MeasurableSet A), ‖cell A hA‖ ≤ C * μ.real A) :
    AdditiveCellData μ (E := E) where
  cell := cell; hempty := hempty; hunion := hunion; α A _ := C * μ.real A
  hα_nonneg _ := mul_nonneg hC measureReal_nonneg; hα_empty := by simp
  hα_union _ hB hAB := by rw [measureReal_union hAB hB, mul_add]
  M := C * μ.real Set.univ; hM := mul_nonneg hC measureReal_nonneg
  hα_le _ := mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hC
  hα_cont ε hε := ⟨ε / (C + 1), by positivity, fun {A} _ hμA ↦ by
    have := (lt_div_iff₀' (by positivity)).mp hμA
    linarith [measureReal_nonneg (μ := μ) (s := A)]⟩
  hbound := hbound

/-! ### Bochner $L^1$–$L^\infty$ Duality -/

private lemma ae_norm_le_lpTop {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Lp (StrongDual ℝ E) ⊤ μ) :
    ∀ᵐ ω ∂μ, ‖g ω‖ ≤ ‖g‖ := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup (g : Ω → StrongDual ℝ E) μ] with ω hω
  have htop : eLpNormEssSup (g : Ω → StrongDual ℝ E) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]; exact Lp.eLpNorm_ne_top g
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (by simpa [ofReal_norm] using hω)

private lemma integrable_clm_apply_of_memLp_top {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Lp (StrongDual ℝ E) ⊤ μ) (f : Lp E 1 μ) :
    Integrable (fun ω ↦ g ω (f ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ g ω (f ω)) μ :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable g).prodMk (Lp.aestronglyMeasurable f))
  refine ((L1.integrable_coeFn f).norm.const_mul ‖g‖).mono' hmeas ?_
  filter_upwards [ae_norm_le_lpTop g] with ω hgω
  rw [Real.norm_eq_abs]
  exact ((g ω).le_opNorm (f ω)).trans (mul_le_mul_of_nonneg_right hgω (norm_nonneg (f ω)))

private lemma norm_indicatorConstLp_one {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup E]
    {A : Set Ω} (hA : MeasurableSet A) (x : E) :
    ‖indicatorConstLp 1 hA (measure_ne_top μ A) x‖ = ‖x‖ * μ.real A := by
  rw [L1.norm_eq_integral_norm]
  calc ∫ ω, ‖indicatorConstLp 1 hA (measure_ne_top μ A) x ω‖ ∂μ
      = ∫ ω, A.indicator (fun _ ↦ ‖x‖) ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := hA)
            (hμs := measure_ne_top μ A) (c := x)] with ω hω
          rw [hω]; by_cases hωA : ω ∈ A <;> simp [hωA]
    _ = ‖x‖ * μ.real A := by rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_apply_indicatorConstLp {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Lp (StrongDual ℝ E) ⊤ μ) {A : Set Ω} (hA : MeasurableSet A) (x : E) :
    ∫ ω, g ω (indicatorConstLp 1 hA (measure_ne_top μ A) x ω) ∂μ = ∫ ω in A, g ω x ∂μ := by
  rw [← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (hs := hA)
    (hμs := measure_ne_top μ A) (c := x)] with ω hω
  rw [hω]; by_cases hωA : ω ∈ A <;> simp [hωA]

private lemma norm_top_le_of_forall_setIntegral_apply_le {Ω E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ : Ω → StrongDual ℝ E} (hg₀ : AEStronglyMeasurable g₀ μ) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ (B : Set Ω) (_ : MeasurableSet B) (x : E), ‖x‖ ≤ 1 →
      ‖∫ ω in B, g₀ ω x ∂μ‖ ≤ C * μ.real B) :
    ∀ᵐ ω ∂μ, ‖g₀ ω‖ ≤ C := by
  classical
  by_contra hnot
  have hpos_meas : 0 < μ {ω | ¬ ‖g₀ ω‖ ≤ C} := by
    rw [ae_iff] at hnot; exact pos_iff_ne_zero.mpr hnot
  have hunion : {ω | C < ‖g₀ ω‖} ⊆ ⋃ n : ℕ, {ω | C + 1 / ((n : ℝ) + 1) < ‖g₀ ω‖} := by
    intro ω hω; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (‖g₀ ω‖ - C))
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hd : 0 < ‖g₀ ω‖ - C := sub_pos.mpr hω
    have h2 : 1 < (‖g₀ ω‖ - C) * (n : ℝ) := by linarith [(div_lt_iff₀ hd).mp hn]
    have h1 : 1 / ((n : ℝ) + 1) < ‖g₀ ω‖ - C := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [show (n : ℝ) ≤ (n : ℝ) + 1 by linarith]
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hex_n : ∃ n : ℕ, 0 < μ {ω | C + 1 / ((n : ℝ) + 1) < ‖g₀ ω‖} := by
    by_contra hall; push Not at hall
    have hsub0 : μ {ω | C < ‖g₀ ω‖} = 0 :=
      measure_mono_null hunion (measure_iUnion_null fun n ↦ le_antisymm (hall n) bot_le)
    simp only [not_le] at hpos_meas; exact hpos_meas.ne' hsub0
  obtain ⟨n, hn_pos⟩ := hex_n
  set δ : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let s : ℕ → SimpleFunc Ω (StrongDual ℝ E) := hg₀.stronglyMeasurable_mk.approx
  have hex_m : ∃ m : ℕ, 0 < μ ({ω | C + 4 * δ < ‖hg₀.mk g₀ ω‖} ∩
      {ω | ‖hg₀.mk g₀ ω - s m ω‖ < δ}) := by
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ ‖hg₀.mk g₀ ω - s m ω‖) atTop (𝓝 0) :=
      Eventually.of_forall fun ω ↦ by
        have ht := hg₀.stronglyMeasurable_mk.tendsto_approx ω
        rw [tendsto_iff_norm_sub_tendsto_zero] at ht; simpa [norm_sub_rev] using ht
    have hcov : {ω | C + 4 * δ < ‖hg₀.mk g₀ ω‖} ∩
        {ω | Tendsto (fun m ↦ ‖hg₀.mk g₀ ω - s m ω‖) atTop (𝓝 0)} ⊆
        ⋃ m : ℕ, ({ω | C + 4 * δ < ‖hg₀.mk g₀ ω‖} ∩ {ω | ‖hg₀.mk g₀ ω - s m ω‖ < δ}) := by
      rintro ω ⟨h1, h2⟩; obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp h2 δ hδ_pos
      exact mem_iUnion.mpr ⟨m, h1, by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hm m le_rfl⟩
    have hae_eq : ({ω | C + 1 / ((n : ℝ) + 1) < ‖g₀ ω‖} : Set Ω) =ᵐ[μ]
        ({ω | C + 4 * δ < ‖hg₀.mk g₀ ω‖} ∩
          {ω | Tendsto (fun m ↦ ‖hg₀.mk g₀ ω - s m ω‖) atTop (𝓝 0)} : Set Ω) := by
      filter_upwards [hg₀.ae_eq_mk, hlim] with ω h1 h2
      have h4δ : 4 * δ = 1 / ((n : ℝ) + 1) := by dsimp [δ]; field_simp
      simp [h1, h2, h4δ]
    by_contra hall; push Not at hall; rw [measure_congr hae_eq] at hn_pos
    exact (hn_pos.trans_le ((measure_mono hcov).trans_eq
      (measure_iUnion_null fun m ↦ le_antisymm (hall m) bot_le))).ne' rfl
  obtain ⟨m, hm_pos⟩ := hex_m
  let A_big : Set Ω := {ω | C + 4 * δ < ‖hg₀.mk g₀ ω‖} ∩ {ω | ‖hg₀.mk g₀ ω - s m ω‖ < δ}
  have hex_T : ∃ T ∈ (s m).range, 0 < μ (A_big ∩ (s m) ⁻¹' {T}) := by
    by_contra hall; push Not at hall
    have hcov : A_big ⊆ ⋃ T ∈ (s m).range, A_big ∩ (s m) ⁻¹' {T} := fun ω hω ↦
      mem_iUnion.mpr ⟨s m ω, mem_iUnion.mpr ⟨(s m).mem_range_self ω, hω, rfl⟩⟩
    exact (hm_pos.trans_le ((measure_mono hcov).trans_eq
      ((measure_biUnion_null_iff (s m).range.countable_toSet).mpr
        fun T hT ↦ le_antisymm (hall T hT) bot_le))).ne' rfl
  obtain ⟨T, _, hBT_pos⟩ := hex_T
  let B : Set Ω := A_big ∩ (s m) ⁻¹' {T}
  have hB_meas : MeasurableSet B :=
    ((measurableSet_lt measurable_const hg₀.stronglyMeasurable_mk.norm.measurable).inter
      (measurableSet_lt (hg₀.stronglyMeasurable_mk.sub (s m).stronglyMeasurable).norm.measurable
        measurable_const)).inter ((s m).measurableSet_preimage {T})
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hBT_pos.ne' (measure_ne_top μ B)
  have hT_norm : C + 3 * δ < ‖T‖ := by
    obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hBT_pos.ne'
    have h1 : C + 4 * δ < ‖hg₀.mk g₀ ω₀‖ := hω₀.1.1
    have h2 : ‖hg₀.mk g₀ ω₀ - T‖ < δ := hω₀.2 ▸ hω₀.1.2
    have := norm_add_le (hg₀.mk g₀ ω₀ - T) T; rw [sub_add_cancel] at this; linarith
  obtain ⟨x, hx_norm, hx_gt⟩ := exists_unit_lt_apply_real T hδ_pos
  have hae_diff : ∀ᵐ ω ∂(μ.restrict B), |g₀ ω x - T x| ≤ δ := by
    rw [ae_restrict_iff' hB_meas]; filter_upwards [hg₀.ae_eq_mk] with ω hω_mk hωB
    have h2 : ‖g₀ ω - T‖ < δ := by rw [hω_mk, ← hωB.2]; exact hωB.1.2
    exact ((g₀ ω - T).le_opNorm x).trans
      ((mul_le_mul h2.le hx_norm (norm_nonneg x) hδ_pos.le).trans_eq (mul_one δ))
  have hint_g₀x : IntegrableOn (fun ω ↦ g₀ ω x) B μ :=
    Integrable.of_bound
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_aestronglyMeasurable hg₀).restrict
      (‖T‖ + δ) <| by
        filter_upwards [hae_diff] with ω hω; rw [Real.norm_eq_abs]
        have hTx : |T x| ≤ ‖T‖ := (T.le_opNorm x).trans
          ((mul_le_mul_of_nonneg_left hx_norm (norm_nonneg T)).trans_eq (mul_one _))
        linarith [abs_sub_abs_le_abs_sub (g₀ ω x) (T x)]
  have h_est : (C + δ) * μ.real B ≤ ∫ ω in B, g₀ ω x ∂μ := by
    calc (C + δ) * μ.real B = ∫ _ω in B, (C + δ) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B, g₀ ω x ∂μ :=
          setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μ B))
            hint_g₀x (hae_diff.mono fun ω hω ↦ by
              have h1 : C + 2 * δ < T x := by linarith [hT_norm, hx_gt]
              have h2 : -δ ≤ g₀ ω x - T x := (abs_le.mp hω).1
              linarith)
  have hub : ∫ ω in B, g₀ ω x ∂μ ≤ C * μ.real B :=
    (le_abs_self _).trans (hbound B hB_meas x hx_norm)
  nlinarith

private lemma bochnerToDualFun_bound {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Lp (StrongDual ℝ E) ⊤ μ) (f : Lp E 1 μ) :
    ‖∫ ω, g ω (f ω) ∂μ‖ ≤ ‖g‖ * ‖f‖ := by
  calc ‖∫ ω, g ω (f ω) ∂μ‖ ≤ ∫ ω, ‖g ω (f ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖g‖ * ‖f ω‖ ∂μ :=
        integral_mono_ae (integrable_clm_apply_of_memLp_top g f).norm
          ((L1.integrable_coeFn f).norm.const_mul ‖g‖)
          (by filter_upwards [ae_norm_le_lpTop g] with ω hgω
              exact ((g ω).le_opNorm (f ω)).trans
                (mul_le_mul_of_nonneg_right hgω (norm_nonneg (f ω))))
    _ = ‖g‖ * ‖f‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

private noncomputable def bochnerToDualFun {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Lp (StrongDual ℝ E) ⊤ μ) : StrongDual ℝ (Lp E 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω, g ω (f ω) ∂μ
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (integrable_clm_apply_of_memLp_top g f₁)
          (integrable_clm_apply_of_memLp_top g f₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with ω hω; rw [hω, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with ω hω
        rw [hω, Pi.smul_apply, map_smul, smul_eq_mul] }
    ‖g‖ (bochnerToDualFun_bound μ g)

private noncomputable def bochnerToDual {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp (StrongDual ℝ E) ⊤ μ →ₗᵢ[ℝ] StrongDual ℝ (Lp E 1 μ) where
  toFun := bochnerToDualFun μ
  map_add' g₁ g₂ := by
    ext f; change ∫ ω, (g₁ + g₂) ω (f ω) ∂μ = ∫ ω, g₁ ω (f ω) ∂μ + ∫ ω, g₂ ω (f ω) ∂μ
    rw [← integral_add (integrable_clm_apply_of_memLp_top g₁ f)
      (integrable_clm_apply_of_memLp_top g₂ f)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with ω hω; rw [hω, Pi.add_apply, add_apply]
  map_smul' c g := by
    ext f; change ∫ ω, (c • g) ω (f ω) ∂μ = c * ∫ ω, g ω (f ω) ∂μ
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with ω hω; rw [hω, Pi.smul_apply, smul_apply, smul_eq_mul]
  norm_map' g := by
    refine le_antisymm
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg g) (bochnerToDualFun_bound μ g)) ?_
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg (bochnerToDualFun μ g))
      (eLpNormEssSup_le_of_ae_bound ?_)
    refine norm_top_le_of_forall_setIntegral_apply_le μ (Lp.aestronglyMeasurable g)
      (norm_nonneg (bochnerToDualFun μ g)) fun B hB x hx ↦ ?_
    let fB : Lp E 1 μ := indicatorConstLp 1 hB (measure_ne_top μ B) x
    have hfB_norm : ‖fB‖ ≤ μ.real B :=
      (norm_indicatorConstLp_one μ hB x).trans_le
        ((mul_le_mul_of_nonneg_right hx measureReal_nonneg).trans_eq (one_mul _))
    rw [← integral_apply_indicatorConstLp μ g hB x]
    exact ((bochnerToDualFun μ g).le_opNorm fB).trans
      (mul_le_mul_of_nonneg_left hfB_norm (norm_nonneg (bochnerToDualFun μ g)))

namespace MeasureTheory

/-- **Bochner $L^1$–$L^\infty$ Duality**: on a finite measure space `(Ω, Σ, μ)`, whenever
`StrongDual ℝ E` has the Radon–Nikodým Property, the integral pairing
`g ↦ (f ↦ ∫ ω, g ω (f ω) ∂μ)` is a linear isometry equivalence
`Lp (StrongDual ℝ E) ⊤ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp E 1 μ)`. -/
noncomputable def bochnerDualLinearIsometryEquiv {Ω E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRNP : MeasureTheory.HasRadonNikodymProperty ℝ (StrongDual ℝ E)) :
    Lp (StrongDual ℝ E) ⊤ μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp E 1 μ) := by
  classical
  refine LinearIsometryEquiv.ofSurjective (bochnerToDual μ) fun Λ ↦ ?_
  let indLp (A : Set Ω) (hA : MeasurableSet A) (x : E) : Lp E 1 μ :=
    indicatorConstLp 1 hA (measure_ne_top μ A) x
  let cell (A : Set Ω) (hA : MeasurableSet A) : StrongDual ℝ E :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ Λ (indLp A hA x)
        map_add' := fun x y ↦ by dsimp only [indLp]; rw [← indicatorConstLp_add, map_add]
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, indLp,
            TauCeti.indicatorConstLp_smul hA (measure_ne_top μ A), map_smul, smul_eq_mul] }
      (‖Λ‖ * μ.real A) fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        calc |Λ (indLp A hA x)| ≤ ‖Λ‖ * ‖indLp A hA x‖ := Λ.le_opNorm _
          _ = ‖Λ‖ * (‖x‖ * μ.real A) := by rw [norm_indicatorConstLp_one]
          _ = ‖Λ‖ * μ.real A * ‖x‖ := by ring
  let D := AdditiveCellData.ofMeasureReal μ cell
    (by ext x; simp [cell, indLp, indicatorConstLp_empty])
    (fun {A B} hA hB hAB ↦ by
      ext x; simp [cell, indLp, indicatorConstLp_disjoint_union (p := (1 : ℝ≥0∞)) hA hB
        (measure_ne_top μ A) (measure_ne_top μ B) hAB x])
    ‖Λ‖ (norm_nonneg Λ) fun {A} hA ↦ LinearMap.mkContinuous_norm_le _ (by positivity) _
  obtain ⟨g₀, hg₀_int, hg₀_eq⟩ := hRNP (Ω := Ω) μ D.toVectorMeasure
    D.ennrealVariation_lt_top fun A hA hμA ↦ D.eq_zero_of_measure_eq_zero hA hμA
  have hg₀_bound : ∀ᵐ ω ∂μ, ‖g₀ ω‖ ≤ ‖Λ‖ := by
    refine norm_top_le_of_forall_setIntegral_apply_le μ hg₀_int.aestronglyMeasurable (norm_nonneg Λ)
      fun B hB x hx ↦ ?_
    have hcomm : (∫ ω in B, g₀ ω ∂μ) x = ∫ ω in B, g₀ ω x ∂μ :=
      ((ContinuousLinearMap.apply ℝ ℝ x).integral_comp_comm hg₀_int.integrableOn).symm
    rw [← hcomm, ← hg₀_eq B hB, D.apply hB]
    calc |Λ (indLp B hB x)| ≤ ‖Λ‖ * ‖indLp B hB x‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * (‖x‖ * μ.real B) := by rw [norm_indicatorConstLp_one]
      _ ≤ ‖Λ‖ * (1 * μ.real B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hx measureReal_nonneg) (norm_nonneg Λ)
      _ = ‖Λ‖ * μ.real B := by rw [one_mul]
  let gMem : MemLp g₀ ⊤ μ := memLp_top_of_bound hg₀_int.aestronglyMeasurable ‖Λ‖ hg₀_bound
  refine ⟨gMem.toLp g₀, ContinuousLinearMap.ext fun f ↦ ?_⟩
  induction f using Lp.induction ENNReal.one_ne_top with
  | @indicatorConst c A hA hμA =>
    change ∫ ω, gMem.toLp g₀ ω (indicatorConstLp 1 hA hμA.ne c ω) ∂μ =
      Λ (indicatorConstLp 1 hA hμA.ne c)
    have hint1 : ∫ ω, gMem.toLp g₀ ω (indicatorConstLp 1 hA hμA.ne c ω) ∂μ =
        ∫ ω in A, g₀ ω c ∂μ := by
      rw [integral_apply_indicatorConstLp μ (gMem.toLp g₀) hA c]
      refine setIntegral_congr_ae hA ?_; filter_upwards [gMem.coeFn_toLp] with ω hgω _; rw [hgω]
    have hcomm : (∫ ω in A, g₀ ω ∂μ) c = ∫ ω in A, g₀ ω c ∂μ :=
      ((ContinuousLinearMap.apply ℝ ℝ c).integral_comp_comm hg₀_int.integrableOn).symm
    rw [hint1, ← hcomm, ← hg₀_eq A hA, D.apply hA]; rfl
  | add _ _ _ hf hg => rw [map_add, map_add, hf, hg]
  | isClosed => exact isClosed_eq (ContinuousLinearMap.continuous (bochnerToDual μ _)) Λ.continuous

/-- Evaluation formula for `MeasureTheory.bochnerDualLinearIsometryEquiv`. -/
@[simp]
theorem bochnerDualLinearIsometryEquiv_apply {Ω E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRNP : MeasureTheory.HasRadonNikodymProperty ℝ (StrongDual ℝ E))
    (g : Lp (StrongDual ℝ E) ⊤ μ) (f : Lp E 1 μ) :
    bochnerDualLinearIsometryEquiv μ hRNP g f = ∫ ω, g ω (f ω) ∂μ := by
  unfold bochnerDualLinearIsometryEquiv; simp [bochnerToDual, bochnerToDualFun]

end MeasureTheory

