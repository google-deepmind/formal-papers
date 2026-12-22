module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Crystalline Measures, Fourier Quasicrystals, and Variation Measures

Foundational theory of locally finite point-supported tempered distributions, crystalline
measures, variation measures, and Fourier quasicrystals on finite-dimensional real inner product
spaces:

1. **Locally finite sets (`Set.BallFinite`)**: characterization via bounded sets and, in proper
   metric spaces, equivalence with closedness and discrete subspace topology.
2. **Order-zero distributions, discrete measures, and crystalline measures**: distributional
   support `Distribution.dsupport`, local `C⁰` seminorm bounds
   `TemperedDistribution.IsOrderZero`, discrete measures `TemperedDistribution.IsDiscreteMeasure`,
   and crystalline measures `TemperedDistribution.IsCrystallineMeasure` with Fourier invariance.
3. **Outer-regular Borel variation measure (`TemperedDistribution.variationMeasure`)**:
   Carathéodory construction from open-set variation, outer regularity, local finiteness,
   total-variation domination, and exact atomic evaluation on finite Dirac sums.
4. **Fourier quasicrystals and polynomial ball bounds**:
   `TemperedDistribution.IsFourierQuasicrystal`, Fourier invariance, and polynomial ball growth
   (`MeasureTheory.Measure.HasTemperateGrowth.exists_ball_bound`).
5. **Schwartz convolution and Favorov's boundedness criterion**:
   `TemperedDistribution.schwartzConv`, Fourier duality, and uniform boundedness of `𝓕 u * φ`.
6. **One-dimensional benchmarks and separation witnesses**: the integer Dirac comb
   `TemperedDistribution.diracCombTemperedDistribution` as a Fourier quasicrystal via Poisson
   summation, Lebesgue measure `volume.toTemperedDistribution` separating order-zero from discrete
   measures, and `TemperedDistribution.derivCLM ℂ (TemperedDistribution.delta 0)` separating
   ball-finite support from discrete measures.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Serhii Favorov, *The crystalline measure that is not a Fourier Quasicrystal*, arXiv:2401.01121
  (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform Manifold RealInnerProductSpace SchwartzMap Topology

/-! ### Section 1: Locally finite sets in metric spaces -/

namespace Set
section BallFinite
variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `S` of a pseudometric space is *ball-finite* (locally finite) if its intersection
with every open metric ball is finite. -/
def BallFinite (S : Set X) : Prop := ∀ x : X, ∀ r : ℝ, (S ∩ Metric.ball x r).Finite

/-- Definitional unfolding of `Set.BallFinite`. -/
theorem ballFinite_def (S : Set X) :
    S.BallFinite ↔ ∀ x : X, ∀ r : ℝ, (S ∩ Metric.ball x r).Finite := Iff.rfl

/-- Characterization of `Set.BallFinite`. -/
@[simp, grind =] theorem ballFinite_iff {S : Set X} :
    S.BallFinite ↔ ∀ x : X, ∀ r : ℝ, (S ∩ Metric.ball x r).Finite := Iff.rfl

/-- A subset of a ball-finite set is ball-finite. -/
theorem BallFinite.subset {S T : Set X} (hT : T.BallFinite) (hST : S ⊆ T) : S.BallFinite :=
  fun x r ↦ (hT x r).subset (inter_subset_inter_left (Metric.ball x r) hST)

/-- The empty set is ball-finite. -/
theorem BallFinite.empty : (∅ : Set X).BallFinite := fun _ _ ↦ by simp

/-- Every finite set is ball-finite. -/
theorem BallFinite.of_finite {S : Set X} (hS : S.Finite) : S.BallFinite :=
  fun _ _ ↦ hS.inter_of_left _

/-- Every singleton is ball-finite. -/
theorem BallFinite.singleton (x : X) : ({x} : Set X).BallFinite :=
  BallFinite.of_finite (finite_singleton x)

/-- The union of two ball-finite sets is ball-finite. -/
theorem BallFinite.union {S T : Set X} (hS : S.BallFinite) (hT : T.BallFinite) :
    (S ∪ T).BallFinite :=
  fun x r ↦ by rw [union_inter_distrib_right]; exact (hS x r).union (hT x r)

/-- A set is ball-finite if and only if its intersection with every bounded set is finite. -/
theorem ballFinite_iff_forall_isBounded_finite {S : Set X} :
    S.BallFinite ↔ ∀ B : Set X, Bornology.IsBounded B → (S ∩ B).Finite := by
  refine ⟨fun hS B hB ↦ ?_, fun hB x r ↦ hB (Metric.ball x r) Metric.isBounded_ball⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
  obtain ⟨r, hr⟩ := hB.subset_ball x₀; exact (hS x₀ r).subset (inter_subset_inter_right S hr)

end BallFinite

/-- In a proper metric space, a subset is ball-finite if and only if it is closed and has the
discrete subspace topology. -/
theorem ballFinite_iff_isClosed_and_discreteTopology {X : Type*} [MetricSpace X] [ProperSpace X]
    {S : Set X} : S.BallFinite ↔ IsClosed S ∧ DiscreteTopology S := by
  constructor
  · intro hS
    let U : X → Set X := fun x ↦ ((S ∩ Metric.ball x 1) \ {x})ᶜ ∩ Metric.ball x 1
    have hUo : ∀ x, IsOpen (U x) := fun x ↦
      ((hS x 1).sdiff.isClosed.isOpen_compl).inter Metric.isOpen_ball
    have hxU : ∀ x, x ∈ U x := fun x ↦ ⟨fun h ↦ h.2 rfl, Metric.mem_ball_self zero_lt_one⟩
    have hUS : ∀ x, U x ∩ S ⊆ {x} :=
      fun x _ ⟨⟨h₁, h₂⟩, hS⟩ ↦ by_contra fun hn ↦ h₁ ⟨⟨hS, h₂⟩, hn⟩
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx ↦ mem_nhds_iff.mpr
        ⟨U x, fun y hyU hyS ↦ hx ((hUS x ⟨hyU, hyS⟩) ▸ hyS), hUo x, hxU x⟩),
      discreteTopology_iff_isOpen_singleton.mpr fun ⟨x, _⟩ ↦ ?_⟩
    rw [isOpen_induced_iff]; refine ⟨U x, hUo x, ?_⟩
    ext ⟨y, hy⟩; simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨fun hyU ↦ hUS x ⟨hyU, hy⟩, fun hyx ↦ hyx ▸ hxU x⟩
  · rintro ⟨hSc, _⟩ x r
    have hKc : IsCompact (S ∩ Metric.closedBall x r) := (isCompact_closedBall x r).inter_left hSc
    have hopen : ∀ y : S, ∃ V : Set X, IsOpen V ∧ V ∩ S = {y.val} := fun y ↦ by
      obtain ⟨V, hVo, hVS⟩ := isOpen_induced_iff.mp (isOpen_discrete ({y} : Set S))
      refine ⟨V, hVo, ext fun z ↦ ⟨fun ⟨hzV, hzS⟩ ↦ ?_, fun hzy ↦ ?_⟩⟩
      · have hm : (⟨z, hzS⟩ : S) ∈ Subtype.val ⁻¹' V := hzV
        rwa [hVS, mem_singleton_iff, Subtype.mk.injEq] at hm
      · subst hzy; have hm : y ∈ ({y} : Set S) := rfl; rw [← hVS] at hm; exact ⟨hm, y.property⟩
    classical
    let V : X → Set X := fun y ↦ if hy : y ∈ S then (hopen ⟨y, hy⟩).choose else ∅
    have hVS : ∀ y (hy : y ∈ S), V y ∩ S = {y} := fun y hy ↦ by
      simp only [V, hy, ↓reduceDIte]; exact (hopen ⟨y, hy⟩).choose_spec.2
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hKc.elim_finite_subcover_image (c := V)
      (fun y hy ↦ by simp only [V, hy.1, ↓reduceDIte]; exact (hopen ⟨y, hy.1⟩).choose_spec.1)
      (fun y hy ↦ mem_iUnion₂.mpr ⟨y, hy, (by rw [hVS y hy.1]; exact rfl : y ∈ V y ∩ S).1⟩)
    refine (ht_fin.subset fun z hz ↦ ?_).subset
      (inter_subset_inter_right S Metric.ball_subset_closedBall)
    obtain ⟨y, hyt, hzV⟩ := mem_iUnion₂.mp (ht_cov hz)
    have hyz : z ∈ V y ∩ S := ⟨hzV, hz.1⟩
    rw [hVS y (ht_sub hyt).1, mem_singleton_iff] at hyz; exact hyz ▸ hyt

/-- The image of `ℤ` in `ℝ` is ball-finite. -/
theorem ballFinite_range_intCast : (Set.range (Int.cast : ℤ → ℝ)).BallFinite := fun x r ↦ by
  refine (((Finset.Icc ⌊x - r⌋ ⌈x + r⌉).finite_toSet).image (Int.cast : ℤ → ℝ)).subset ?_
  rintro y ⟨⟨k, rfl⟩, hy⟩; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
    ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩), rfl⟩

end Set

/-! ### Section 2: Support, order zero, discrete measures, and crystalline measures -/

namespace TemperedDistribution
section Definitions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A tempered distribution `u : 𝓢'(E, ℂ)` has *order zero* if on every compact set `K ⊆ E` it
is bounded by a constant times the `C⁰` sup-norm on Schwartz functions supported in `K`. -/
def IsOrderZero (u : 𝓢'(E, ℂ)) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : 𝓢(E, ℂ), ∀ M : ℝ, 0 ≤ M → tsupport (φ : E → ℂ) ⊆ K → (∀ x, ‖φ x‖ ≤ M) → ‖u φ‖ ≤ C * M

/-- Definitional unfolding of `TemperedDistribution.IsOrderZero`. -/
theorem isOrderZero_def (u : 𝓢'(E, ℂ)) :
    u.IsOrderZero ↔ ∀ K : Set E, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : 𝓢(E, ℂ), ∀ M : ℝ, 0 ≤ M → tsupport (φ : E → ℂ) ⊆ K → (∀ x, ‖φ x‖ ≤ M) →
        ‖u φ‖ ≤ C * M := Iff.rfl

/-- Characterization of `TemperedDistribution.IsOrderZero`. -/
@[simp, grind =] theorem isOrderZero_iff {u : 𝓢'(E, ℂ)} :
    u.IsOrderZero ↔ ∀ K : Set E, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : 𝓢(E, ℂ), ∀ M : ℝ, 0 ≤ M → tsupport (φ : E → ℂ) ⊆ K → (∀ x, ‖φ x‖ ≤ M) →
        ‖u φ‖ ≤ C * M := Iff.rfl

/-- The zero tempered distribution has order zero. -/
theorem isOrderZero_zero : (0 : 𝓢'(E, ℂ)).IsOrderZero :=
  fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩

/-- The sum of two order-zero tempered distributions has order zero. -/
theorem IsOrderZero.add {u v : 𝓢'(E, ℂ)} (hu : u.IsOrderZero) (hv : v.IsOrderZero) :
    (u + v).IsOrderZero := fun K hK ↦ by
  obtain ⟨C₁, hC₁, h₁⟩ := hu K hK; obtain ⟨C₂, hC₂, h₂⟩ := hv K hK
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun φ M hM hsupp hbd ↦ ?_⟩
  calc ‖(u + v) φ‖ ≤ ‖u φ‖ + ‖v φ‖ := norm_add_le _ _
    _ ≤ C₁ * M + C₂ * M := add_le_add (h₁ φ M hM hsupp hbd) (h₂ φ M hM hsupp hbd)
    _ = (C₁ + C₂) * M := by ring

/-- Scalar multiples of an order-zero tempered distribution have order zero. -/
theorem IsOrderZero.smul (c : ℂ) {u : 𝓢'(E, ℂ)} (hu : u.IsOrderZero) : (c • u).IsOrderZero := by
  intro K hK; obtain ⟨C, hC, h⟩ := hu K hK
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun φ M hM hsupp hbd ↦ ?_⟩
  calc ‖(c • u) φ‖ = ‖c‖ * ‖u φ‖ := norm_smul c (u φ)
    _ ≤ ‖c‖ * (C * M) := mul_le_mul_of_nonneg_left (h φ M hM hsupp hbd) (norm_nonneg c)
    _ = (‖c‖ * C) * M := by ring

/-- Every Dirac delta distribution `delta x` has order zero. -/
theorem isOrderZero_delta (x : E) : (delta x).IsOrderZero :=
  fun _ _ ↦ ⟨1, zero_le_one, fun φ _ _ _ hbd ↦ by rw [delta_apply, one_mul]; exact hbd x⟩

/-- Every finite linear combination of Dirac delta distributions has order zero. -/
theorem isOrderZero_finset_sum_delta {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → E) :
    (∑ i ∈ s, c i • delta (x i)).IsOrderZero := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isOrderZero_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact ((isOrderZero_delta (x a)).smul (c a)).add ih

/-- Every locally finite measure of temperate growth induces an order-zero tempered distribution. -/
theorem isOrderZero_toTemperedDistribution [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [μ.HasTemperateGrowth]
    [IsFiniteMeasureOnCompacts μ] : (μ.toTemperedDistribution : 𝓢'(E, ℂ)).IsOrderZero := by
  intro K hK; refine ⟨μ.real K, measureReal_nonneg, fun φ M _ hsupp hbd ↦ ?_⟩
  rw [MeasureTheory.Measure.toTemperedDistribution_apply μ φ]
  have hpt : ∀ x : E, ‖φ x‖ ≤ K.indicator (fun _ ↦ M) x := fun x ↦ by
    by_cases hx : x ∈ K; · simp [hx, hbd x]
    · simp [hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)]
  calc ‖∫ x, φ x ∂μ‖ ≤ ∫ x, ‖φ x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K.indicator (fun _ ↦ M) x ∂μ := integral_mono φ.integrable.norm
        ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
          hK.isClosed.measurableSet) hpt
    _ = μ.real K * M := by
      rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul]

/-- A tempered distribution `u : 𝓢'(E, ℂ)` is a *discrete measure* if it has order zero and its
distributional support is ball-finite. -/
def IsDiscreteMeasure (u : 𝓢'(E, ℂ)) : Prop := u.IsOrderZero ∧ (Distribution.dsupport u).BallFinite

/-- Definitional unfolding of `TemperedDistribution.IsDiscreteMeasure`. -/
theorem isDiscreteMeasure_def (u : 𝓢'(E, ℂ)) :
    u.IsDiscreteMeasure ↔ u.IsOrderZero ∧ (Distribution.dsupport u).BallFinite := Iff.rfl

/-- Characterization of `TemperedDistribution.IsDiscreteMeasure`. -/
@[simp, grind =] theorem isDiscreteMeasure_iff {u : 𝓢'(E, ℂ)} :
    u.IsDiscreteMeasure ↔ u.IsOrderZero ∧ (Distribution.dsupport u).BallFinite := Iff.rfl

private def reflectCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E))

private lemma reflectCLM_apply (φ : 𝓢(E, ℂ)) (x : E) : reflectCLM φ x = φ (-x) := rfl

private lemma reflectCLM_reflectCLM (φ : 𝓢(E, ℂ)) : reflectCLM (reflectCLM φ) = φ := by
  ext x; simp [reflectCLM_apply]

end Definitions

section Crystalline
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A tempered distribution `u : 𝓢'(E, ℂ)` is a *crystalline measure* if both `u` and its
distributional Fourier transform `𝓕 u` are discrete measures. -/
def IsCrystallineMeasure (u : 𝓢'(E, ℂ)) : Prop :=
  u.IsDiscreteMeasure ∧ (𝓕 u).IsDiscreteMeasure

/-- Definitional unfolding of `TemperedDistribution.IsCrystallineMeasure`. -/
theorem isCrystallineMeasure_def (u : 𝓢'(E, ℂ)) :
    u.IsCrystallineMeasure ↔ u.IsDiscreteMeasure ∧ (𝓕 u).IsDiscreteMeasure := Iff.rfl

/-- Characterization of `TemperedDistribution.IsCrystallineMeasure`. -/
@[simp, grind =] theorem isCrystallineMeasure_iff {u : 𝓢'(E, ℂ)} :
    u.IsCrystallineMeasure ↔ u.IsDiscreteMeasure ∧ (𝓕 u).IsDiscreteMeasure := Iff.rfl

private lemma fourier_fourier_schwartz (φ : 𝓢(E, ℂ)) : 𝓕 (𝓕 φ) = reflectCLM φ := by
  have h1 : 𝓕⁻ (𝓕 φ) = φ := FourierPair.fourierInv_fourier_eq φ
  rw [SchwartzMap.fourierInv_apply_eq] at h1
  calc 𝓕 (𝓕 φ) = reflectCLM (reflectCLM (𝓕 (𝓕 φ))) := (reflectCLM_reflectCLM _).symm
    _ = reflectCLM φ := congrArg reflectCLM h1

private lemma fourier_fourier_apply (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    𝓕 (𝓕 u) φ = u (reflectCLM φ) := by rw [fourier_apply, fourier_apply, fourier_fourier_schwartz]

private lemma isDiscreteMeasure_fourier_fourier {u : 𝓢'(E, ℂ)} (hu : u.IsDiscreteMeasure) :
    (𝓕 (𝓕 u)).IsDiscreteMeasure := by
  refine ⟨fun K hK ↦ ?_, ?_⟩
  · obtain ⟨C, hC, hb⟩ := hu.1 (Neg.neg '' K) (hK.image continuous_neg)
    refine ⟨C, hC, fun φ M hM hsupp hbd ↦ ?_⟩; rw [fourier_fourier_apply]
    exact hb (reflectCLM φ) M hM (closure_minimal (fun x hx ↦
      ⟨-x, hsupp (subset_tsupport _ hx), neg_neg x⟩)
      ((Homeomorph.neg E).isClosed_image.mpr hK.isClosed)) fun x ↦ hbd (-x)
  · have hsupp :
        Distribution.dsupport (𝓕 (𝓕 u) : 𝓢'(E, ℂ)) ⊆ Neg.neg '' Distribution.dsupport u := by
      intro x hx; rw [Distribution.mem_dsupport_iff_forall_exists_ne] at hx; by_contra hnx
      obtain ⟨φ, hφs, hφne⟩ := hx _ hnx
        ((Homeomorph.neg E).isClosed_image.mpr Distribution.isClosed_dsupport).isOpen_compl
      apply hφne; rw [fourier_fourier_apply]
      refine apply_eq_zero_of_disjoint_dsupport (disjoint_left.mpr fun y hy hu ↦
        hφs (closure_minimal (t := Neg.neg ⁻¹' tsupport (φ : E → ℂ))
          (fun z hz ↦ subset_tsupport (φ : E → ℂ) hz)
          ((isClosed_tsupport (φ : E → ℂ)).preimage continuous_neg) hy) ⟨y, hu, rfl⟩)
    refine Set.BallFinite.subset (fun x r ↦ ?_) hsupp
    have heq : (Neg.neg '' Distribution.dsupport u) ∩ Metric.ball x r =
        Neg.neg '' (Distribution.dsupport u ∩ Metric.ball (-x) r) := by
      ext y; simp only [mem_inter_iff, mem_image, Metric.mem_ball]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨z, hz, rfl⟩, hd⟩
        exact ⟨z, ⟨hz, by rwa [← dist_neg_neg (-z) x, neg_neg] at hd⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, by rwa [← dist_neg_neg (-z) x, neg_neg]⟩
    rw [heq]; exact (hu.2 (-x) r).image Neg.neg

/-- The distributional Fourier transform of a crystalline measure is a crystalline measure. -/
theorem IsCrystallineMeasure.fourier {u : 𝓢'(E, ℂ)} (hu : u.IsCrystallineMeasure) :
    (𝓕 u).IsCrystallineMeasure := ⟨hu.2, isDiscreteMeasure_fourier_fourier hu.1⟩

end Crystalline

/-! ### Section 3: Outer-regular Borel variation measure -/

section VariationMeasure

private def unitPhase (z : ℂ) : ℂ :=
  let _ := Classical.propDecidable (z = 0)
  if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)

private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  classical
  dsimp only [unitPhase]; split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

private lemma unitPhase_mul (z : ℂ) : unitPhase z * z = (‖z‖ : ℂ) := by
  classical
  dsimp only [unitPhase]; split_ifs with h
  · simp [h]
  · rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

section OpenVar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev VarTest (U : Set E) :=
  {φ : 𝓢(E, ℂ) // tsupport (φ : E → ℂ) ⊆ U ∧ ∀ x, ‖φ x‖ ≤ 1}

private instance (U : Set E) : Nonempty (VarTest U) := ⟨⟨0, by simp, by simp⟩⟩

private def openVar (u : 𝓢'(E, ℂ)) (U : Set E) : ℝ≥0∞ := ⨆ φ : VarTest U, ENNReal.ofReal ‖u φ.val‖

private lemma openVar_empty (u : 𝓢'(E, ℂ)) : openVar u ∅ = 0 := iSup_eq_bot.mpr fun φ ↦ by
  have hφ0 : φ.val = 0 := by
    ext x; have hs := φ.property.1; rw [subset_empty_iff] at hs
    exact image_eq_zero_of_notMem_tsupport (by simp [hs])
  simp [hφ0]

private lemma openVar_mono (u : 𝓢'(E, ℂ)) {U V : Set E} (hUV : U ⊆ V) :
    openVar u U ≤ openVar u V :=
  iSup_le fun φ ↦ le_iSup_of_le ⟨φ.val, φ.property.1.trans hUV, φ.property.2⟩ le_rfl

private lemma le_openVar {u : 𝓢'(E, ℂ)} {U : Set E} {φ : 𝓢(E, ℂ)}
    (hsupp : tsupport (φ : E → ℂ) ⊆ U) (hbd : ∀ x, ‖φ x‖ ≤ 1) :
    ENNReal.ofReal ‖u φ‖ ≤ openVar u U := le_iSup_of_le ⟨φ, hsupp, hbd⟩ le_rfl

end OpenVar

section VariationCore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma bumpTrunc_props (φ : 𝓢(E, ℂ)) (N : ℕ) :
    let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φN : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ
    (∀ x, φN x = (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ) * φ x) ∧ HasCompactSupport (φN : E → ℂ) := by
  intro χ φN
  have hχt : (fun x : E ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((χ.hasCompactSupport.hasTemperateGrowth χ.contDiff).comp
        (((2 : ℝ) ^ N)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
  have hφa : ∀ x, φN x = (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ) * φ x := fun x ↦ by
    simpa [φN, smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply hχt φ x
  refine ⟨hφa, ?_⟩
  have h1 : HasCompactSupport (fun x : E ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) :=
    (χ.hasCompactSupport.comp_smul (inv_ne_zero (pow_ne_zero N two_ne_zero))).comp_left
      Complex.ofReal_zero
  rw [show (φN : E → ℂ) = fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ) • φ x from
    funext fun x ↦ by simpa [smul_eq_mul] using hφa x]; exact h1.smul_right

private lemma openVar_iUnion_le (u : 𝓢'(E, ℂ)) {U : ℕ → Set E} (hU : ∀ i, IsOpen (U i)) :
    openVar u (⋃ i, U i) ≤ ∑' i, openVar u (U i) := by
  refine iSup_le fun ⟨φ, hsupp, hbd⟩ ↦ ?_
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φN : ℕ → 𝓢(E, ℂ) :=
    fun N ↦ SchwartzMap.smulLeftCLM ℂ (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) φ
  refine le_of_tendsto'
    ((ENNReal.continuous_ofReal.comp (continuous_norm.comp u.continuous)).continuousAt.tendsto.comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) χ φ)) fun N ↦ ?_
  obtain ⟨hφNa, hφNc⟩ := bumpTrunc_props φ N
  have hφNs : tsupport (φN N : E → ℂ) ⊆ ⋃ i, U i := (closure_minimal (fun x hx ↦ by
    rw [Function.mem_support, hφNa, mul_ne_zero_iff] at hx; exact subset_tsupport _ hx.2)
    (isClosed_tsupport (φ : E → ℂ))).trans hsupp
  have hφNb : ∀ x, ‖φN N x‖ ≤ 1 := fun x ↦ by
    rw [hφNa, norm_mul, Complex.norm_real, Real.norm_of_nonneg (χ.nonneg' _)]
    exact (mul_le_mul χ.le_one (hbd x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨s, hs⟩ := hφNc.isCompact.elim_finite_subcover U hU hφNs
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_tsupport (φN N : E → ℂ)) (fun i : s ↦ U i.val) (fun i ↦ hU i.val) fun x hx ↦ by
      obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hs hx); exact mem_iUnion.mpr ⟨⟨i, his⟩, hxi⟩
  let ψ : s → 𝓢(E, ℂ) := fun i ↦
    ((hφNc.smul_left (f := fun x ↦ (ρ i x : ℂ))).toSchwartzMap
      (((Complex.ofRealCLM.contDiff.comp ((ρ i).contMDiff.contDiff.of_le (by simp))).smul
        ((φN N).smooth (⊤ : ℕ∞)))))
  have hψa : ∀ (i : s) x, ψ i x = (ρ i x : ℂ) * φN N x := fun _ _ ↦ rfl
  have hdec : φN N = ∑ i : s, ψ i := by
    ext x; rw [sum_apply]; simp_rw [hψa, ← Finset.sum_mul]
    by_cases hx : x ∈ tsupport (φN N : E → ℂ)
    · have hsum : ∑ i : s, ρ i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hψb : ∀ i : s, ENNReal.ofReal ‖u (ψ i)‖ ≤ openVar u (U i.val) := fun i ↦ by
    refine le_openVar ((tsupport_smul_subset_left _ _).trans
      ((tsupport_comp_subset Complex.ofReal_zero (ρ i : E → ℝ)).trans (hρ i))) fun x ↦ ?_
    rw [hψa, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg i x)]
    exact (mul_le_mul (ρ.le_one i x) (hφNb x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  calc ENNReal.ofReal ‖u (φN N)‖ = ENNReal.ofReal ‖∑ i : s, u (ψ i)‖ := by rw [hdec, map_sum]
    _ ≤ ENNReal.ofReal (∑ i : s, ‖u (ψ i)‖) := ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = ∑ i : s, ENNReal.ofReal ‖u (ψ i)‖ :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ i : s, openVar u (U i.val) := Finset.sum_le_sum fun i _ ↦ hψb i
    _ = ∑ i ∈ s, openVar u (U i) := Finset.sum_coe_sort s (fun i ↦ openVar u (U i))
    _ ≤ ∑' i, openVar u (U i) := sum_le_tsum s

private def variationOuterMeasure (u : 𝓢'(E, ℂ)) : OuterMeasure E :=
  let _ := Classical.propDecidable
  OuterMeasure.ofFunction
    (fun S : Set E ↦ if IsOpen S then openVar u S else ⊤) (by simp [openVar_empty])

omit [FiniteDimensional ℝ E] in
private lemma variationOuterMeasure_apply (u : 𝓢'(E, ℂ)) (A : Set E) :
    variationOuterMeasure u A =
      ⨅ (t : ℕ → Set E) (_ : ∀ i, IsOpen (t i)) (_ : A ⊆ ⋃ i, t i), ∑' i, openVar u (t i) := by
  classical
  rw [variationOuterMeasure,
    OuterMeasure.ofFunction_eq_iInf_mem (fun S : Set E ↦ if IsOpen S then openVar u S else ⊤)
      (by simp [openVar_empty]) (fun S hS ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hS)]
  exact iInf_congr fun t ↦ iInf_congr fun ht ↦ iInf_congr fun _ ↦
    tsum_congr fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd (ht i) h

private lemma variationOuterMeasure_eq_openVar (u : 𝓢'(E, ℂ)) {U : Set E} (hU : IsOpen U) :
    variationOuterMeasure u U = openVar u U := by
  apply le_antisymm
  · rw [variationOuterMeasure_apply]
    refine iInf_le_of_le (fun n ↦ if n = 0 then U else ∅) (iInf_le_of_le
      (fun n ↦ by by_cases hn : n = 0 <;> simp [hn, hU]) (iInf_le_of_le
        (fun x hx ↦ mem_iUnion.mpr ⟨0, by simp [hx]⟩) ?_))
    rw [tsum_eq_single 0]; · simp
    · intro n hn; simp [hn, openVar_empty]
  · rw [variationOuterMeasure_apply]
    exact le_iInf fun t ↦ le_iInf fun hto ↦ le_iInf fun hsub ↦
      (openVar_mono u hsub).trans (openVar_iUnion_le u hto)

omit [FiniteDimensional ℝ E] in
private lemma variationOuterMeasure_isMetric (u : 𝓢'(E, ℂ)) :
    (variationOuterMeasure u).IsMetric := by
  intro s t hsep; apply le_antisymm (measure_union_le s t)
  obtain ⟨r, hr0, hr⟩ := hsep
  rcases eq_top_or_lt_top r with rfl | hr_top
  · rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩; · simp
    rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩; · simp
    exact absurd (hr x hx y hy) (not_le_of_gt (edist_lt_top x y))
  have hrp : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top.ne
  let δ : ℝ := r.toReal / 3; have hδ : 0 < δ := by positivity
  let Us : Set E := Metric.thickening δ s; let Ut : Set E := Metric.thickening δ t
  have hdisj : Disjoint Us Ut := disjoint_left.mpr fun z hzs hzt ↦ by
    obtain ⟨x, hx, hxz⟩ := Metric.mem_thickening_iff.mp hzs
    obtain ⟨y, hy, hyz⟩ := Metric.mem_thickening_iff.mp hzt
    have hxy : dist x y < 2 * δ := by
      calc dist x y ≤ dist z x + dist z y := by rw [dist_comm z x]; exact dist_triangle x z y
        _ < δ + δ := add_lt_add hxz hyz
        _ = 2 * δ := by ring
    have hed : edist x y < r := by
      rw [edist_dist, ← ENNReal.ofReal_toReal hr_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
        (by dsimp [δ] at hxy; linarith)
    exact not_le_of_gt hed (hr x hx y hy)
  conv_rhs => rw [variationOuterMeasure_apply]
  refine le_iInf fun W ↦ le_iInf fun hWo ↦ le_iInf fun hstW ↦ ?_
  have hst : ∀ (A : Set E) (hA : ∀ x ∈ A, x ∈ s ∪ t) (U : Set E) (hU : IsOpen U)
      (hAU : ∀ x ∈ A, x ∈ U), variationOuterMeasure u A ≤ ∑' i, openVar u (W i ∩ U) := by
    intro A hA U hU hAU; rw [variationOuterMeasure_apply]
    refine iInf_le_of_le (fun i ↦ W i ∩ U)
      (iInf_le_of_le (fun i ↦ (hWo i).inter hU) (iInf_le_of_le (fun x hx ↦ ?_) le_rfl))
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hstW (hA x hx)); exact mem_iUnion.mpr ⟨i, hxi, hAU x hx⟩
  have hsl := hst s (fun _ h ↦ Or.inl h) Us Metric.isOpen_thickening
    fun x hx ↦ Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using hδ⟩
  have htl := hst t (fun _ h ↦ Or.inr h) Ut Metric.isOpen_thickening
    fun x hx ↦ Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using hδ⟩
  have hterm (i : ℕ) : openVar u (W i ∩ Us) + openVar u (W i ∩ Ut) ≤ openVar u (W i) := by
    dsimp only [openVar]; rw [ENNReal.iSup_add]; refine iSup_le fun ⟨φ₁, hs₁, hb₁⟩ ↦ ?_
    rw [ENNReal.add_iSup]; refine iSup_le fun ⟨φ₂, hs₂, hb₂⟩ ↦ ?_
    let ψ : 𝓢(E, ℂ) := unitPhase (u φ₁) • φ₁ + unitPhase (u φ₂) • φ₂
    have hψs : tsupport (ψ : E → ℂ) ⊆ W i := (closure_minimal (fun x hx ↦ by
      by_contra h; rw [mem_union, not_or] at h
      simp [ψ, image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2] at hx)
      ((isClosed_tsupport (φ₁ : E → ℂ)).union (isClosed_tsupport (φ₂ : E → ℂ)))).trans
      (Set.union_subset (fun x hx ↦ (hs₁ hx).1) (fun x hx ↦ (hs₂ hx).1))
    have hψb : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ by
      by_cases hxU : x ∈ Us
      · have h2 : φ₂ x = 0 := image_eq_zero_of_notMem_tsupport
          fun h ↦ Set.disjoint_left.mp hdisj hxU (hs₂ h).2
        simp [ψ, h2, norm_unitPhase, hb₁ x]
      · have h1 : φ₁ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxU (hs₁ h).2
        simp [ψ, h1, norm_unitPhase, hb₂ x]
    have huψ : ‖u ψ‖ = ‖u φ₁‖ + ‖u φ₂‖ := by
      have heq : u ψ = ((‖u φ₁‖ + ‖u φ₂‖ : ℝ) : ℂ) := by
        simp [ψ, map_add, map_smul, smul_eq_mul, unitPhase_mul]
      rw [heq, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc ENNReal.ofReal ‖u φ₁‖ + ENNReal.ofReal ‖u φ₂‖
        = ENNReal.ofReal ‖u ψ‖ := by rw [huψ, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      _ ≤ ⨆ φ : VarTest (W i), ENNReal.ofReal ‖u φ.val‖ := le_iSup_of_le ⟨ψ, hψs, hψb⟩ le_rfl
  calc variationOuterMeasure u s + variationOuterMeasure u t
      ≤ (∑' i, openVar u (W i ∩ Us)) + ∑' i, openVar u (W i ∩ Ut) := add_le_add hsl htl
    _ = ∑' i, (openVar u (W i ∩ Us) + openVar u (W i ∩ Ut)) := tsum_add.symm
    _ ≤ ∑' i, openVar u (W i) := tsum_le_tsum hterm

variable [MeasurableSpace E] [BorelSpace E]

/-- Outer-regular Borel variation measure of a tempered distribution `u : 𝓢'(E, ℂ)`. -/
def variationMeasure (u : 𝓢'(E, ℂ)) : Measure E :=
  (variationOuterMeasure u).toMeasure (variationOuterMeasure_isMetric u).le_caratheodory

private lemma variationMeasure_apply_of_isOpen (u : 𝓢'(E, ℂ)) {U : Set E} (hU : IsOpen U) :
    u.variationMeasure U = openVar u U := by
  change ((variationOuterMeasure u).toMeasure
    (variationOuterMeasure_isMetric u).le_caratheodory) U = openVar u U
  rw [MeasureTheory.toMeasure_apply _ _ hU.measurableSet, variationOuterMeasure_eq_openVar u hU]

/-- Upper bound on the variation measure of an open set from a uniform bound over Schwartz test
functions supported in `U` and bounded pointwise by `1`. -/
theorem variationMeasure_le_of_isOpen (u : 𝓢'(E, ℂ)) {U : Set E} (hU : IsOpen U) {M : ℝ≥0∞}
    (hM : ∀ φ : 𝓢(E, ℂ), tsupport (φ : E → ℂ) ⊆ U → (∀ x, ‖φ x‖ ≤ 1) →
      ENNReal.ofReal ‖u φ‖ ≤ M) :
    u.variationMeasure U ≤ M := by
  rw [variationMeasure_apply_of_isOpen u hU]
  exact iSup_le fun ⟨φ, hsupp, hbd⟩ ↦ hM φ hsupp hbd

/-- The variation measure `u.variationMeasure` of every tempered distribution is outer regular. -/
theorem isOuterRegular_variationMeasure (u : 𝓢'(E, ℂ)) : u.variationMeasure.OuterRegular := by
  refine ⟨fun A hA r hr ↦ ?_⟩
  have hr' : ((variationOuterMeasure u).toMeasure
      (variationOuterMeasure_isMetric u).le_caratheodory) A < r := hr
  rw [MeasureTheory.toMeasure_apply _ _ hA, variationOuterMeasure_apply] at hr'
  obtain ⟨t, ht1⟩ := iInf_lt_iff.mp hr'; obtain ⟨hto, ht2⟩ := iInf_lt_iff.mp ht1
  obtain ⟨hAt, htlt⟩ := iInf_lt_iff.mp ht2
  refine ⟨⋃ i, t i, hAt, isOpen_iUnion hto, ?_⟩
  rw [variationMeasure_apply_of_isOpen u (isOpen_iUnion hto)]
  exact (openVar_iUnion_le u hto).trans_lt htlt

/-- The variation measure of an order-zero tempered distribution is locally finite. -/
theorem isLocallyFiniteMeasure_variationMeasure {u : 𝓢'(E, ℂ)} (hu : u.IsOrderZero) :
    IsLocallyFiniteMeasure u.variationMeasure := ⟨fun x ↦ by
  obtain ⟨C, _, hC⟩ := hu (Metric.closedBall x 1) (isCompact_closedBall x 1)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  rw [variationMeasure_apply_of_isOpen u Metric.isOpen_ball]
  have hle : openVar u (Metric.ball x 1) ≤ ENNReal.ofReal C := iSup_le fun ⟨φ, hsupp, hbd⟩ ↦
    ENNReal.ofReal_le_ofReal
      ((hC φ 1 zero_le_one (hsupp.trans Metric.ball_subset_closedBall) hbd).trans_eq (mul_one C))
  exact hle.trans_lt ENNReal.ofReal_lt_top⟩

private lemma ennreal_norm_apply_le_lintegral_of_hasCompactSupport {u : 𝓢'(E, ℂ)}
    (hu : u.IsOrderZero) {φ : 𝓢(E, ℂ)} (hφ_comp : HasCompactSupport (φ : E → ℂ)) :
    ENNReal.ofReal ‖u φ‖ ≤ ∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure := by
  let K : Set E := tsupport (φ : E → ℂ); have hK : IsCompact K := hφ_comp.isCompact
  have : IsLocallyFiniteMeasure u.variationMeasure := isLocallyFiniteMeasure_variationMeasure hu
  have hμK : u.variationMeasure K < ⊤ := hK.measure_lt_top
  obtain ⟨C, _, hC⟩ := hu K hK; let M : ℝ := ‖φ.toBoundedContinuousFunction‖
  have hφM : ∀ x, ‖φ x‖ ≤ M := fun x ↦
    BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
  rcases eq_or_lt_of_le (norm_nonneg φ.toBoundedContinuousFunction) with hMeq | hMpos
  · have hφ0 : φ = 0 := by ext x; simpa using norm_le_zero_iff.mp (hMeq ▸ hφM x)
    simp [hφ0]
  · have hstep : ∀ N : ℕ, 1 ≤ N → ENNReal.ofReal ‖u φ‖ ≤
        (∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure) + ENNReal.ofReal (C * (M / (N : ℝ))) +
          ENNReal.ofReal (M / (N : ℝ)) * u.variationMeasure K := by
      intro N hN1
      {
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let h : ℝ := M / (N : ℝ); have hhp : 0 < h := div_pos hMpos hNp
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) * h
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * h
    let g : ℕ → E → ℝ := fun k x ↦
      Real.smoothTransition ((‖φ x‖ ^ 2 - (a k) ^ 2) / ((b k) ^ 2 - (a k) ^ 2))
    have hnsq_c : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (φ x).re ^ 2 + (φ x).im ^ 2) :=
      ((Complex.reCLM.contDiff.comp (φ.smooth (⊤ : ℕ∞))).pow 2).add
        ((Complex.imCLM.contDiff.comp (φ.smooth (⊤ : ℕ∞))).pow 2)
    have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ ‖φ x‖ ^ 2) := by
      rw [show (fun x : E ↦ ‖φ x‖ ^ 2) = fun x ↦ (φ x).re ^ 2 + (φ x).im ^ 2 from
        funext fun x ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]]; exact hnsq_c
    have hgs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k) :=
      fun k ↦ Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)
    have habl : ∀ k : ℕ, 0 ≤ a k ∧ a k < b k :=
      fun k ↦ ⟨by dsimp [a]; positivity, by dsimp [a, b]; nlinarith⟩
    have hg0 : ∀ k x, ‖φ x‖ ≤ a k → g k x = 0 := fun k x hx ↦ by
      have := habl k; exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (φ x)]) (by nlinarith))
    have hg1 : ∀ k x, b k ≤ ‖φ x‖ → g k x = 1 := fun k x hx ↦ by
      have := habl k; exact Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ (by nlinarith)).mpr (by nlinarith))
    have hgr : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1 :=
      fun _ _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    let U : ℕ → Set E := fun k ↦ {x : E | (k : ℝ) * h < ‖φ x‖}
    have hUo : ∀ k, IsOpen (U k) :=
      fun _ ↦ isOpen_lt continuous_const (continuous_norm.comp φ.continuous)
    let ψF : ℕ → E → ℂ := fun k x ↦
      if φ x = 0 then 0 else ((g k x * h / ‖φ x‖ : ℝ) : ℂ) * φ x
    have hψF0 : ∀ k x, ‖φ x‖ ≤ a k → ψF k x = 0 := fun k x hx ↦ by
      dsimp only [ψF]; split_ifs with h0; · rfl
      · simp [hg0 k x hx]
    have hψFs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψF k) := fun k ↦ by
      rw [contDiff_iff_contDiffAt]; intro x; have hap : 0 < a k := by dsimp [a]; positivity
      by_cases hx : ‖φ x‖ < a k
      · exact contDiffAt_const.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt (continuous_norm.comp φ.continuous)
            continuous_const).mem_nhds hx] with y hy; exact hψF0 k y hy.le)
      · push Not at hx
        have hnp : 0 < (φ x).re ^ 2 + (φ x).im ^ 2 := by
          have hsq : 0 < ‖φ x‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hap hx)
          rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
        have hna : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E ↦ ‖φ y‖) x := by
          rw [show (fun y : E ↦ ‖φ y‖) = fun y ↦ Real.sqrt ((φ y).re ^ 2 + (φ y).im ^ 2) from
            funext fun y ↦ by rw [Complex.norm_def, Complex.normSq_apply, sq, sq]]
          exact (Real.contDiffAt_sqrt hnp.ne').comp x hnsq_c.contDiffAt
        refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
            (((hgs k).contDiffAt.mul (contDiffAt_const (c := h))).div hna (by linarith))).mul
          (φ.smooth (⊤ : ℕ∞)).contDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp φ.continuous)).mem_nhds
          (by linarith : a k / 2 < ‖φ x‖)] with y hy
        simp [ψF, show φ y ≠ 0 from fun heq ↦ by simp [heq] at hy; linarith]
    let ψ : ℕ → 𝓢(E, ℂ) := fun k ↦
      (hφ_comp.mono fun x hx hx0 ↦ hx (by simp [ψF, hx0])).toSchwartzMap (hψFs k)
    have hψa : ∀ k x, ψ k x = ψF k x := fun _ _ ↦ rfl
    have hψs : ∀ k, tsupport (ψ k : E → ℂ) ⊆ U k := fun k ↦ (closure_minimal (fun x hx ↦ by
      by_contra hlt; exact hx (hψF0 k x (le_of_not_ge hlt)))
      (isClosed_le continuous_const (continuous_norm.comp φ.continuous))).trans
      (fun x (hx : a k ≤ ‖φ x‖) ↦ by change (k : ℝ) * h < ‖φ x‖; dsimp [a] at hx; linarith)
    have hψb : ∀ k x, ‖ψ k x‖ ≤ h := fun k x ↦ by
      rw [hψa]; dsimp only [ψF]; split_ifs with h0; · simp [hhp.le]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (mul_nonneg (hgr k x).1 hhp.le) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
        exact mul_le_of_le_one_left hhp.le (hgr k x).2
    let rem : 𝓢(E, ℂ) := φ - ∑ k ∈ Finset.range N, ψ k
    have hrs : tsupport (rem : E → ℂ) ⊆ K := closure_minimal (fun x hx ↦ by_contra fun hxK ↦ by
      have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      have hs0 : (∑ k ∈ Finset.range N, ψ k) x = 0 := by
        rw [sum_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [hψa, ψF, hx0]
      simp [rem, hx0, hs0] at hx) (isClosed_tsupport (φ : E → ℂ))
    have hrb : ∀ x, ‖rem x‖ ≤ h := fun x ↦ by
      by_cases hx0 : φ x = 0
      · have hs0 : (∑ k ∈ Finset.range N, ψ k) x = 0 := by
          rw [sum_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [hψa, ψF, hx0]
        simp [rem, hx0, hs0, hhp.le]
      · have hnp : 0 < ‖φ x‖ := norm_pos_iff.mpr hx0
        have hreq : rem x = ((1 - (∑ k ∈ Finset.range N, g k x) * h / ‖φ x‖ : ℝ) : ℂ) * φ x := by
          simp only [rem, sub_apply, sum_apply, hψa, ψF, hx0, ↓reduceIte]
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div]
          push_cast; ring
        rw [hreq, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← le_div_iff₀ hnp, abs_le]
        let m : ℕ := Nat.floor (‖φ x‖ / h)
        have hmN : m ≤ N := Nat.floor_le_of_le
          ((div_le_iff₀ hhp).mpr ((hφM x).trans_eq (by dsimp [h]; field_simp)))
        have hml : (m : ℝ) * h ≤ ‖φ x‖ :=
          (le_div_iff₀ hhp).mp (Nat.floor_le (div_nonneg hnp.le hhp.le))
        have hltm : ‖φ x‖ < ((m : ℝ) + 1) * h := (div_lt_iff₀ hhp).mp (Nat.lt_floor_add_one _)
        have hlower : (m : ℝ) ≤ ∑ k ∈ Finset.range N, g k x := by
          calc (m : ℝ) = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
            _ = ∑ k ∈ Finset.range m, g k x := Finset.sum_congr rfl fun k hk ↦ (hg1 k x (by
                have hklt : (k : ℝ) + 1 ≤ m := by
                  exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
                dsimp [b]; nlinarith)).symm
            _ ≤ ∑ k ∈ Finset.range N, g k x := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono hmN) fun k _ _ ↦ (hgr k x).1
        have hupper : ∑ k ∈ Finset.range N, g k x ≤ (m : ℝ) + 1 := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· ≤ m)]
          have hp2 : ∑ k ∈ Finset.range N with ¬ k ≤ m, g k x = 0 := Finset.sum_eq_zero fun k hk ↦
            hg0 k x (by
              have hkm : (m : ℝ) + 1 ≤ k := by
                exact_mod_cast Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
              dsimp [a]; nlinarith)
          have hp1 : ∑ k ∈ Finset.range N with k ≤ m, g k x ≤ (m : ℝ) + 1 := by
            calc ∑ k ∈ Finset.range N with k ≤ m, g k x
                ≤ ∑ _k ∈ Finset.range N with _k ≤ m, (1 : ℝ) :=
                  Finset.sum_le_sum fun k _ ↦ (hgr k x).2
              _ = ((Finset.range N).filter (· ≤ m)).card := by simp
              _ ≤ (m : ℝ) + 1 := by exact_mod_cast ((Finset.card_le_card fun k hk ↦
                  Finset.mem_Iic.mpr (Finset.mem_filter.mp hk).2).trans_eq (Nat.card_Iic m))
          linarith
        have h1 : (∑ k ∈ Finset.range N, g k x) * h / ‖φ x‖ ≤ 1 + h / ‖φ x‖ := by
          rw [div_le_iff₀ hnp, add_mul, one_mul, div_mul_cancel₀ _ hnp.ne']; nlinarith
        have h2 : 1 ≤ (∑ k ∈ Finset.range N, g k x) * h / ‖φ x‖ + h / ‖φ x‖ := by
          rw [← add_div, le_div_iff₀ hnp, one_mul]; nlinarith
        exact ⟨by linarith, by linarith⟩
    have hpb : ∀ k ∈ Finset.range N,
        ENNReal.ofReal ‖u (ψ k)‖ ≤ ENNReal.ofReal h * u.variationMeasure (U k) := fun k _ ↦ by
      let ψu : 𝓢(E, ℂ) := (h⁻¹ : ℂ) • ψ k
      have hus : tsupport (ψu : E → ℂ) ⊆ U k := (closure_minimal (fun x hx ↦ by
        simp only [ψu, smul_apply, smul_eq_mul, Function.mem_support, mul_ne_zero_iff] at hx
        exact subset_tsupport _ hx.2) (isClosed_tsupport (ψ k : E → ℂ))).trans (hψs k)
      have hub : ∀ x, ‖ψu x‖ ≤ 1 := fun x ↦ by
        simp only [ψu, smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hhp.le]
        exact (mul_le_mul_of_nonneg_left (hψb k x) (inv_nonneg.mpr hhp.le)).trans_eq
          (inv_mul_cancel₀ hhp.ne')
      have hueq : ‖u (ψ k)‖ = h * ‖u ψu‖ := by
        have hsm : u ψu = (h⁻¹ : ℂ) • u (ψ k) := map_smul u _ _
        rw [hsm, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hhp.le]; field_simp
      rw [hueq, ENNReal.ofReal_mul hhp.le]; refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [variationMeasure_apply_of_isOpen u (hUo k)]; exact le_openVar hus hub
    have hsp : ∑ k ∈ Finset.range N, ENNReal.ofReal h * u.variationMeasure (U k) ≤
        (∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure) + ENNReal.ofReal h * u.variationMeasure K := by
      have hind : ∀ x : E,
          ∑ k ∈ Finset.range N, ENNReal.ofReal h * (U k).indicator (1 : E → ℝ≥0∞) x ≤
            ‖φ x‖ₑ + ENNReal.ofReal h * K.indicator (1 : E → ℝ≥0∞) x := fun x ↦ by
        by_cases hx0 : φ x = 0
        · have hnot : ∀ k, x ∉ U k := fun k (hk : (k : ℝ) * h < ‖φ x‖) ↦ by
            simp [hx0] at hk; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hhp.le]
          simp [hx0, hnot]
        · have hxK : x ∈ K := subset_tsupport _ (Function.mem_support.mpr hx0)
          simp only [indicator_of_mem hxK, Pi.one_apply, mul_one]
          have hdr : Finset.range N = insert 0 (Finset.Ico 1 N) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hdr, Finset.sum_insert (by simp), add_comm]
          refine add_le_add ?_ ((mul_le_mul_of_nonneg_left
            (indicator_le_self' (f := (1 : E → ℝ≥0∞)) (fun _ _ ↦ by positivity) x)
            zero_le).trans_eq (mul_one _))
          let S : Finset ℕ := (Finset.Ico 1 N).filter (fun k ↦ x ∈ U k)
          have hcs :
              ∑ k ∈ Finset.Ico 1 N, (U k).indicator (1 : E → ℝ≥0∞) x = (S.card : ℝ≥0∞) := by
            dsimp only [S]; induction Finset.Ico 1 N using Finset.induction_on with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.filter_insert]
              by_cases hax : x ∈ U a <;> simp [hax, ha, ih, add_comm]
          rw [← Finset.mul_sum, hcs, mul_comm]
          have hcard : S.card ≤ Nat.floor (‖φ x‖ / h) := by
            calc S.card ≤ (Finset.Ioc 0 (Nat.floor (‖φ x‖ / h))).card := Finset.card_le_card
                  fun k hk ↦ by
                    obtain ⟨hk1, hkU⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_Ico] at hk1
                    exact Finset.mem_Ioc.mpr ⟨hk1.1, Nat.le_floor ((le_div_iff₀ hhp).mpr hkU.le)⟩
              _ = Nat.floor (‖φ x‖ / h) := Nat.card_Ioc 0 _
          have hrle : (S.card : ℝ) * h ≤ ‖φ x‖ := by
            calc (S.card : ℝ) * h ≤ (Nat.floor (‖φ x‖ / h) : ℝ) * h := by gcongr
              _ ≤ (‖φ x‖ / h) * h := by
                gcongr; exact Nat.floor_le (div_nonneg (norm_nonneg _) hhp.le)
              _ = ‖φ x‖ := div_mul_cancel₀ _ hhp.ne'
          calc (S.card : ℝ≥0∞) * ENNReal.ofReal h = ENNReal.ofReal ((S.card : ℝ) * h) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal ‖φ x‖ := ENNReal.ofReal_le_ofReal hrle
            _ = ‖φ x‖ₑ := ofReal_norm _
      have hsind : ∀ (S : Set E), MeasurableSet S → ENNReal.ofReal h * u.variationMeasure S =
          ∫⁻ x, ENNReal.ofReal h * S.indicator (1 : E → ℝ≥0∞) x ∂u.variationMeasure :=
        fun S hS ↦ by
          change _ = ∫⁻ x, ENNReal.ofReal h *
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂u.variationMeasure
          rw [lintegral_const_mul _ (measurable_const.indicator hS),
            lintegral_indicator hS, setLIntegral_one]
      calc ∑ k ∈ Finset.range N, ENNReal.ofReal h * u.variationMeasure (U k)
          = ∑ k ∈ Finset.range N,
              ∫⁻ x, ENNReal.ofReal h * (U k).indicator (1 : E → ℝ≥0∞) x ∂u.variationMeasure :=
            Finset.sum_congr rfl fun k _ ↦ hsind (U k) (hUo k).measurableSet
        _ = ∫⁻ x, ∑ k ∈ Finset.range N,
              ENNReal.ofReal h * (U k).indicator (1 : E → ℝ≥0∞) x ∂u.variationMeasure :=
            (lintegral_finsetSum _ fun k _ ↦
              (measurable_const.indicator (hUo k).measurableSet).const_mul _).symm
        _ ≤ ∫⁻ x, (‖φ x‖ₑ + ENNReal.ofReal h * K.indicator (1 : E → ℝ≥0∞) x)
              ∂u.variationMeasure := lintegral_mono hind
        _ = (∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure) + ENNReal.ofReal h * u.variationMeasure K := by
            rw [lintegral_add_left φ.continuous.measurable.eNorm,
              ← hsind K hK.isClosed.measurableSet]
    have hφeq : u φ = u rem + ∑ k ∈ Finset.range N, u (ψ k) := by
      have hdec : φ = rem + ∑ k ∈ Finset.range N, ψ k := by simp [rem]
      rw [hdec, map_add, map_sum]
    calc ENNReal.ofReal ‖u φ‖ ≤ ENNReal.ofReal (‖u rem‖ + ∑ k ∈ Finset.range N, ‖u (ψ k)‖) := by
          rw [hφeq]; exact ENNReal.ofReal_le_ofReal
            ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
      _ = ENNReal.ofReal ‖u rem‖ + ∑ k ∈ Finset.range N, ENNReal.ofReal ‖u (ψ k)‖ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      _ ≤ ENNReal.ofReal (C * h) + ∑ k ∈ Finset.range N,
            ENNReal.ofReal h * u.variationMeasure (U k) :=
          add_le_add (ENNReal.ofReal_le_ofReal (hC rem h hhp.le hrs hrb)) (Finset.sum_le_sum hpb)
      _ ≤ ENNReal.ofReal (C * h) +
            ((∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure) + ENNReal.ofReal h * u.variationMeasure K) :=
          add_le_add le_rfl hsp
      _ = (∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure) + ENNReal.ofReal (C * (M / (N : ℝ))) +
            ENNReal.ofReal (M / (N : ℝ)) * u.variationMeasure K := by dsimp only [h]; abel
      }
    have htr : Tendsto (fun N : ℕ ↦ (∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure) +
        ENNReal.ofReal (C * (M / ((N : ℝ) + 1))) +
          ENNReal.ofReal (M / ((N : ℝ) + 1)) * u.variationMeasure K)
        atTop (𝓝 (∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure)) := by
      have h0 : Tendsto (fun N : ℕ ↦ M / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (C * (M / ((N : ℝ) + 1)))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using h0.const_mul C)
      have h2 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (M / ((N : ℝ) + 1)) * u.variationMeasure K)
          atTop (𝓝 0) := by
        have h1' : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (M / ((N : ℝ) + 1))) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp h0
        simpa using ENNReal.Tendsto.mul_const h1' (Or.inr hμK.ne)
      simpa using (tendsto_const_nhds.add h1).add h2
    refine ge_of_tendsto' htr fun N ↦ ?_
    simpa [Nat.cast_add, Nat.cast_one] using hstep (N + 1) (by omega)

/-- Total-variation bound in `ℝ≥0∞` for every order-zero tempered distribution and every
Schwartz test function. -/
theorem ennreal_norm_apply_le_lintegral_variationMeasure {u : 𝓢'(E, ℂ)} (hu : u.IsOrderZero)
    (φ : 𝓢(E, ℂ)) : ENNReal.ofReal ‖u φ‖ ≤ ∫⁻ x, ‖φ x‖ₑ ∂u.variationMeasure := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine le_of_tendsto'
    ((ENNReal.continuous_ofReal.comp
      (continuous_norm.comp u.continuous)).continuousAt.tendsto.comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) χ φ)) fun N ↦ ?_
  obtain ⟨hφa, hφc⟩ := bumpTrunc_props φ N
  refine (ennreal_norm_apply_le_lintegral_of_hasCompactSupport hu hφc).trans
    (lintegral_mono fun x ↦ ?_)
  rw [hφa, eNorm_mul]
  have hχ : ‖(χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (χ.nonneg' _)]
    exact ENNReal.ofReal_le_one.mpr χ.le_one
  exact mul_le_of_le_one_left' hχ

/-- Total-variation bound `‖u φ‖ ≤ ∫ x, ‖φ x‖ ∂u.variationMeasure` for an order-zero tempered
distribution whose variation measure has temperate growth. -/
theorem norm_apply_le_lintegral_variationMeasure {u : 𝓢'(E, ℂ)} (hu : u.IsOrderZero)
    [u.variationMeasure.HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    ‖u φ‖ ≤ ∫ x, ‖φ x‖ ∂u.variationMeasure := by
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal φ.integrable.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simp only [ofReal_norm]; rw [← ofReal_norm]
  exact ennreal_norm_apply_le_lintegral_variationMeasure hu φ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma finset_sum_dirac_apply_isOpen {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (x : ι → E) {U : Set E} (hU : IsOpen U) :
    (∑ i ∈ s, ENNReal.ofReal ‖c i‖ • Measure.dirac (x i)) U =
      ∑ i ∈ s, U.indicator (fun _ ↦ ENNReal.ofReal ‖c i‖) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hU.measurableSet, ih]
    by_cases haU : x a ∈ U <;> simp [haU]

/-- Exact evaluation of the variation measure of a finite linear combination of Dirac masses at
distinct points. -/
theorem variationMeasure_finset_sum_delta {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (x : ι → E) (hx : Set.InjOn x s) :
    variationMeasure (∑ i ∈ s, c i • delta (x i)) =
      ∑ i ∈ s, ENNReal.ofReal ‖c i‖ • Measure.dirac (x i) := by
  classical
  have hsi : ∀ U : Set E, ∑ i ∈ s, U.indicator (fun _ ↦ ENNReal.ofReal ‖c i‖) (x i) =
      ∑ i ∈ s.filter (fun i ↦ x i ∈ U), ENNReal.ofReal ‖c i‖ := fun U ↦ by
    clear hx; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha, Finset.filter_insert]; split_ifs with haU
      · simp only [Set.indicator_of_mem haU,
          Finset.sum_insert (fun h ↦ ha (Finset.mem_filter.mp h).1), ih]
      · simp only [Set.indicator_of_notMem haU, zero_add, ih]
  let u : 𝓢'(E, ℂ) := ∑ i ∈ s, c i • delta (x i)
  let μ : Measure E := ∑ i ∈ s, ENNReal.ofReal ‖c i‖ • Measure.dirac (x i)
  have : u.variationMeasure.OuterRegular := isOuterRegular_variationMeasure u
  have : ∀ i : ι, IsFiniteMeasure (ENNReal.ofReal ‖c i‖ • Measure.dirac (x i)) :=
    fun i ↦ ⟨by simp⟩
  have : IsLocallyFiniteMeasure μ := inferInstance
  have : μ.OuterRegular := inferInstance
  refine Measure.OuterRegular.ext_isOpen fun U hU ↦ ?_
  rw [variationMeasure_apply_of_isOpen u hU, finset_sum_dirac_apply_isOpen s c x hU, hsi U]
  let sU : Finset ι := s.filter (fun i ↦ x i ∈ U)
  apply le_antisymm
  · refine iSup_le fun ⟨φ, hsupp, hbd⟩ ↦ ?_
    have huφ : u φ = ∑ i ∈ sU, c i * φ (x i) := by
      simp only [u, sU, sum_apply, smul_apply, delta_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ x i ∈ U)]
      have hz : ∑ i ∈ s with ¬ x i ∈ U, c i * φ (x i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ (Finset.mem_filter.mp hi).2 (hsupp hm)]
      rw [hz, add_zero]
    calc ENNReal.ofReal ‖u φ‖ ≤ ENNReal.ofReal (∑ i ∈ sU, ‖c i‖) := by
          rw [huφ]; refine ENNReal.ofReal_le_ofReal
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hbd (x i))
      _ = ∑ i ∈ sU, ENNReal.ofReal ‖c i‖ :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  · have hrad : ∀ i ∈ sU, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x i) r ⊆ U ∧
        ∀ j ∈ sU, j ≠ i → x j ∉ Metric.closedBall (x i) r := fun i hi ↦ by
      obtain ⟨hi_s, hi_U⟩ := Finset.mem_filter.mp hi
      have hi_V : x i ∈ U \ (x '' ((sU \ {i} : Finset ι) : Set ι)) := ⟨hi_U, by
        rintro ⟨j, hj, hjx⟩
        exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2
          (hx (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1 hi_s hjx)⟩
      obtain ⟨r, hr0, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        ((hU.sdiff ((sU \ {i}).finite_toSet.image x).isClosed).mem_nhds hi_V)
      exact ⟨r, hr0, hrV.trans Set.sdiff_subset, fun j hj hji hjb ↦
        (hrV hjb).2 ⟨j, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨hj, Finset.notMem_singleton.mpr hji⟩), rfl⟩⟩
    let r : ι → ℝ := fun i ↦ if hi : i ∈ sU then (hrad i hi).choose else 1
    have hr : ∀ i ∈ sU, 0 < r i ∧ Metric.closedBall (x i) (r i) ⊆ U ∧
        ∀ j ∈ sU, j ≠ i → x j ∉ Metric.closedBall (x i) (r i) := fun i hi ↦ by
      simp only [r, hi, ↓reduceDIte]; exact (hrad i hi).choose_spec
    let δ : ℝ := if hne : sU.Nonempty then (sU.image r).min' (hne.image r) / 2 else 1
    have hδp : 0 < δ := by
      dsimp only [δ]; split_ifs with hne
      · have hmin : 0 < (sU.image r).min' (hne.image r) := (Finset.lt_min'_iff _ _).mpr
          fun y hy ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact (hr i hi).1
        positivity
      · exact zero_lt_one
    have hδl : ∀ i ∈ sU, δ ≤ r i / 2 := fun i hi ↦ by
      have hne : sU.Nonempty := ⟨i, hi⟩; simp only [δ, hne, ↓reduceDIte]
      linarith [Finset.min'_le (sU.image r) (r i) (Finset.mem_image_of_mem r hi)]
    have hdisj : ∀ i ∈ sU, ∀ j ∈ sU, i ≠ j →
        Disjoint (Metric.closedBall (x i) δ) (Metric.closedBall (x j) δ) := fun i hi j hj hij ↦ by
      rw [disjoint_left]; intro z hzi hzj
      have hdist : dist (x i) (x j) ≤ 2 * δ := by
        calc dist (x i) (x j) ≤ dist (x i) z + dist z (x j) := dist_triangle _ _ _
          _ = dist z (x i) + dist z (x j) := by rw [dist_comm (x i) z]
          _ ≤ δ + δ := add_le_add (Metric.mem_closedBall.mp hzi) (Metric.mem_closedBall.mp hzj)
          _ = 2 * δ := by ring
      exact (hr i hi).2.2 j hj hij.symm
        (Metric.mem_closedBall.mpr (by rw [dist_comm]; linarith [hδl i hi]))
    have hbump : ∀ i ∈ sU, ∃ ψi : 𝓢(E, ℂ), tsupport (ψi : E → ℂ) ⊆ Metric.closedBall (x i) δ ∧
        (∀ y, ‖ψi y‖ ≤ 1) ∧ ψi (x i) = 1 := fun i _ ↦ by
      obtain ⟨f, hfs, hfc, hfsm, hfr, hfx⟩ := exists_contDiff_tsupport_subset
        (n := (⊤ : ℕ∞)) (Metric.closedBall_mem_nhds (x i) hδp)
      have hfx1 : (f (x i) : ℂ) = 1 := by simp [hfx]
      refine ⟨(hfc.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hfsm),
        (tsupport_comp_subset Complex.ofReal_zero f).trans hfs, fun y ↦ ?_, hfx1⟩
      change ‖(f y : ℂ)‖ ≤ 1; rw [Complex.norm_real, Real.norm_of_nonneg (hfr ⟨y, rfl⟩).1]
      exact (hfr ⟨y, rfl⟩).2
    let ψ : ι → 𝓢(E, ℂ) := fun i ↦ if hi : i ∈ sU then (hbump i hi).choose else 0
    have hψs : ∀ i ∈ sU, tsupport (ψ i : E → ℂ) ⊆ Metric.closedBall (x i) δ ∧
        (∀ y, ‖ψ i y‖ ≤ 1) ∧ ψ i (x i) = 1 := fun i hi ↦ by
      simp only [ψ, hi, ↓reduceDIte]; exact (hbump i hi).choose_spec
    let φ : 𝓢(E, ℂ) := ∑ i ∈ sU, unitPhase (c i) • ψ i
    have hφs : tsupport (φ : E → ℂ) ⊆ U := by
      refine (closure_minimal (fun y hy ↦ ?_)
        (isClosed_biUnion_finset fun i _ ↦ Metric.isClosed_closedBall)).trans
        (iUnion₂_subset fun i hi ↦ (Metric.closedBall_subset_closedBall
          (by linarith [hδl i hi, (hr i hi).1])).trans (hr i hi).2.1)
      by_contra hyB; change y ∉ ⋃ i ∈ sU, Metric.closedBall (x i) (r i) at hyB
      exact hy (by
        simp only [φ, sum_apply, smul_apply, smul_eq_mul]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hsub_ri : Metric.closedBall (x i) δ ⊆ Metric.closedBall (x i) (r i) :=
          Metric.closedBall_subset_closedBall (by linarith [hδl i hi, (hr i hi).1])
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦
          hyB (mem_biUnion hi (hsub_ri ((hψs i hi).1 hm)))])
    have hφb : ∀ y, ‖φ y‖ ≤ 1 := fun y ↦ by
      simp only [φ, sum_apply, smul_apply, smul_eq_mul]
      by_cases hex : ∃ i ∈ sU, y ∈ Metric.closedBall (x i) δ
      · obtain ⟨i₀, hi₀, hyb⟩ := hex
        have hsingle : ∑ i ∈ sU, unitPhase (c i) * ψ i y = unitPhase (c i₀) * ψ i₀ y :=
          Finset.sum_eq_single i₀ (fun i hi hne ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun hm ↦
              Set.disjoint_left.mp (hdisj i₀ hi₀ i hi hne.symm) hyb ((hψs i hi).1 hm)])
            (fun hnot ↦ absurd hi₀ hnot)
        rw [hsingle, norm_mul, norm_unitPhase, one_mul]; exact (hψs i₀ hi₀).2.1 y
      · push Not at hex
        have hz : ∑ i ∈ sU, unitPhase (c i) * ψ i y = 0 := Finset.sum_eq_zero fun i hi ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hex i hi ((hψs i hi).1 hm)]
        rw [hz, norm_zero]; exact zero_le_one
    have huφ : u φ = ((∑ i ∈ sU, ‖c i‖ : ℝ) : ℂ) := by
      simp only [u, φ, sum_apply, smul_apply, delta_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ x j ∈ U)]
      have hz : ∑ j ∈ s with ¬ x j ∈ U, c j * ∑ i ∈ sU, unitPhase (c i) * ψ i (x j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hin : ∑ i ∈ sU, unitPhase (c i) * ψ i (x j) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hsubU : Metric.closedBall (x i) δ ⊆ U := (Metric.closedBall_subset_closedBall
                (by linarith [hδl i hi, (hr i hi).1])).trans (hr i hi).2.1
              simp [image_eq_zero_of_notMem_tsupport fun hm ↦
                (Finset.mem_filter.mp hj).2 (hsubU ((hψs i hi).1 hm))]
          simp [hin]
      rw [hz, add_zero]
      have hdiag : ∀ j ∈ sU, c j * ∑ i ∈ sU, unitPhase (c i) * ψ i (x j) = (‖c j‖ : ℂ) :=
        fun j hj ↦ by
        have hsingle : ∑ i ∈ sU, unitPhase (c i) * ψ i (x j) = unitPhase (c j) * ψ j (x j) :=
          Finset.sum_eq_single j (fun i hi hne ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun hm ↦ Set.disjoint_left.mp
              (hdisj j hj i hi hne.symm) (Metric.mem_closedBall_self hδp.le) ((hψs i hi).1 hm)])
            (fun hnot ↦ absurd hj hnot)
        rw [hsingle, (hψs j hj).2.2, mul_one, mul_comm, unitPhase_mul]
      rw [Finset.sum_congr rfl hdiag, Complex.ofReal_sum]
    calc ∑ i ∈ sU, ENNReal.ofReal ‖c i‖ = ENNReal.ofReal (∑ i ∈ sU, ‖c i‖) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _).symm
      _ = ENNReal.ofReal ‖u φ‖ := by rw [huφ, Complex.norm_real,
            Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      _ ≤ openVar u U := le_openVar hφs hφb

end VariationCore

end VariationMeasure

/-! ### Section 4: Fourier quasicrystals and polynomial ball growth -/

section FourierQuasicrystal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A tempered distribution `u : 𝓢'(E, ℂ)` is a *Fourier quasicrystal* if it is a crystalline
measure whose variation measure and Fourier variation measure both have temperate growth. -/
def IsFourierQuasicrystal (u : 𝓢'(E, ℂ)) : Prop :=
  u.IsCrystallineMeasure ∧ u.variationMeasure.HasTemperateGrowth ∧
    (𝓕 u).variationMeasure.HasTemperateGrowth

/-- Definitional unfolding of `TemperedDistribution.IsFourierQuasicrystal`. -/
theorem isFourierQuasicrystal_def (u : 𝓢'(E, ℂ)) :
    u.IsFourierQuasicrystal ↔
      u.IsCrystallineMeasure ∧ u.variationMeasure.HasTemperateGrowth ∧
        (𝓕 u).variationMeasure.HasTemperateGrowth := Iff.rfl

/-- Characterization of `TemperedDistribution.IsFourierQuasicrystal`. -/
@[simp, grind =]
theorem isFourierQuasicrystal_iff {u : 𝓢'(E, ℂ)} :
    u.IsFourierQuasicrystal ↔
      u.IsCrystallineMeasure ∧ u.variationMeasure.HasTemperateGrowth ∧
        (𝓕 u).variationMeasure.HasTemperateGrowth := Iff.rfl

private lemma variationMeasure_fourier_fourier (u : 𝓢'(E, ℂ)) :
    (𝓕 (𝓕 u)).variationMeasure = u.variationMeasure.map Neg.neg := by
  have : (𝓕 (𝓕 u)).variationMeasure.OuterRegular := isOuterRegular_variationMeasure (𝓕 (𝓕 u))
  have : (u.variationMeasure.map Neg.neg).OuterRegular := ⟨fun A hA r hr ↦ by
    rw [Measure.map_apply continuous_neg.measurable hA] at hr
    obtain ⟨V, hAV, hV, hμV⟩ := (isOuterRegular_variationMeasure u).outerRegular
      (hA.preimage continuous_neg.measurable) r hr
    have hVo : IsOpen (Neg.neg '' V) := (Homeomorph.neg E).isOpen_image.mpr hV
    refine ⟨Neg.neg '' V, fun x hx ↦ ⟨-x, hAV (by simpa using hx), neg_neg x⟩, hVo, ?_⟩
    rw [Measure.map_apply continuous_neg.measurable hVo.measurableSet]
    rwa [show Neg.neg ⁻¹' (Neg.neg '' V) = V by ext x; simp]⟩
  refine Measure.OuterRegular.ext_isOpen fun U hU ↦ ?_
  rw [variationMeasure_apply_of_isOpen (𝓕 (𝓕 u)) hU,
    Measure.map_apply continuous_neg.measurable hU.measurableSet,
    variationMeasure_apply_of_isOpen u (hU.preimage continuous_neg)]
  refine le_antisymm (iSup_le fun ⟨φ, hsupp, hbd⟩ ↦ ?_) (iSup_le fun ⟨φ, hsupp, hbd⟩ ↦ ?_)
  · rw [fourier_fourier_apply]
    refine le_openVar ((closure_minimal (t := Neg.neg ⁻¹' tsupport (φ : E → ℂ))
      (fun x hx ↦ subset_tsupport (φ : E → ℂ) hx)
      ((isClosed_tsupport (φ : E → ℂ)).preimage continuous_neg)).trans
      (Set.preimage_mono hsupp)) (fun x ↦ hbd (-x))
  · rw [show u φ = 𝓕 (𝓕 u) (reflectCLM φ) by rw [fourier_fourier_apply, reflectCLM_reflectCLM]]
    refine le_openVar ((closure_minimal (t := Neg.neg ⁻¹' tsupport (φ : E → ℂ))
      (fun x hx ↦ subset_tsupport (φ : E → ℂ) hx)
      ((isClosed_tsupport (φ : E → ℂ)).preimage continuous_neg)).trans fun x hx ↦ ?_)
      (fun x ↦ hbd (-x))
    have hm : -x ∈ Neg.neg ⁻¹' U := hsupp hx; simpa using hm

/-- The distributional Fourier transform of a Fourier quasicrystal is a Fourier quasicrystal. -/
theorem IsFourierQuasicrystal.fourier {u : 𝓢'(E, ℂ)} (hu : u.IsFourierQuasicrystal) :
    (𝓕 u).IsFourierQuasicrystal := by
  refine ⟨hu.1.fourier, hu.2.2, ?_⟩; rw [variationMeasure_fourier_fourier]
  obtain ⟨n, hn⟩ := hu.2.1.exists_integrable; refine ⟨⟨n, ?_⟩⟩
  have hcont : Continuous (fun x : E ↦ (1 + ‖x‖) ^ (-(n : ℝ))) :=
    (continuous_const.add continuous_norm).rpow_const fun x ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖).ne'
  rw [integrable_map_measure hcont.aestronglyMeasurable continuous_neg.aemeasurable]
  simpa [Function.comp_def, norm_neg] using hn

end FourierQuasicrystal

end TemperedDistribution

namespace MeasureTheory.Measure.HasTemperateGrowth

/-- A positive Borel measure of temperate growth assigns at most polynomial mass `O(r ^ T)` to
balls `Metric.ball 0 r` as `r → ∞` (`r ≥ 1`). -/
theorem exists_ball_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} (hν : ν.HasTemperateGrowth) :
    ∃ (T : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → (ν (Metric.ball 0 r)).toReal ≤ C * r ^ T := by
  obtain ⟨T, hT⟩ := hν.exists_integrable
  let I : ℝ := ∫ x : E, (1 + ‖x‖) ^ (-(T : ℝ)) ∂ν
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨T, I * (2 : ℝ) ^ T, mul_nonneg hI0 (pow_nonneg zero_le_two T), fun r hr1 ↦ ?_⟩
  have h2r : 0 < 2 * r := by positivity
  have hpt : ∀ x : E,
      (Metric.ball (0 : E) r).indicator (fun _ ↦ (2 * r) ^ (-(T : ℝ))) x ≤
        (1 + ‖x‖) ^ (-(T : ℝ)) := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : E) r
    · simp only [Set.indicator_of_mem hx]; rw [Metric.mem_ball, dist_zero_right] at hx
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)
    · simp only [Set.indicator_of_notMem hx]; exact Real.rpow_nonneg (by positivity) _
  have hind : Integrable ((Metric.ball (0 : E) r).indicator (fun _ ↦ (2 * r) ^ (-(T : ℝ)))) ν :=
    hT.mono' (measurable_const.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg h2r.le _) x)]
        exact hpt x)
  have hle : ν.real (Metric.ball 0 r) * (2 * r) ^ (-(T : ℝ)) ≤ I := by
    calc ν.real (Metric.ball 0 r) * (2 * r) ^ (-(T : ℝ))
        = ∫ x, (Metric.ball (0 : E) r).indicator (fun _ ↦ (2 * r) ^ (-(T : ℝ))) x ∂ν := by
          rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
      _ ≤ I := integral_mono hind hT hpt
  have hpow : (2 * r) ^ (-(T : ℝ)) * (2 * r) ^ (T : ℝ) = 1 := by
    rw [← Real.rpow_add h2r, neg_add_cancel, Real.rpow_zero]
  calc (ν (Metric.ball 0 r)).toReal
      = (ν.real (Metric.ball 0 r) * (2 * r) ^ (-(T : ℝ))) * (2 * r) ^ (T : ℝ) := by
        rw [mul_assoc, hpow, mul_one]; rfl
    _ ≤ I * (2 * r) ^ (T : ℝ) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h2r.le _)
    _ = (I * (2 : ℝ) ^ T) * r ^ T := by rw [Real.rpow_natCast, mul_pow]; ring

end MeasureTheory.Measure.HasTemperateGrowth

namespace TemperedDistribution

/-! ### Section 5: Schwartz convolution and Favorov's boundedness criterion -/

section SchwartzConvolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Convolution `(u * φ)(t) := u(y ↦ φ(t - y))` of a tempered distribution `u` with a Schwartz
test function `φ`. -/
def schwartzConv (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) (t : E) : ℂ :=
  u (SchwartzMap.reflectTranslateCLM ℂ t φ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `TemperedDistribution.schwartzConv`. -/
theorem schwartzConv_def (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) (t : E) :
    schwartzConv u φ t = u (SchwartzMap.reflectTranslateCLM ℂ t φ) := by unfold schwartzConv; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exp_neg_two_pi_inner_hasTemperateGrowth (t : E) :
    (fun x : E ↦ Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ t x : ℂ))).HasTemperateGrowth :=
  by
  simpa [Function.comp_def, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using
    Complex.hasTemperateGrowth_exp_mul_I.comp ((-2 * Real.pi) • (innerSL ℝ t)).hasTemperateGrowth

omit [MeasurableSpace E] [BorelSpace E] in
/-- Frequency-modulation operator `ψ ↦ (x ↦ e^{-2πi ⟨t, x⟩} ψ(x))` on Schwartz space. -/
def modulateNegCLM (t : E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : E ↦ Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ t x : ℂ)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluation of `TemperedDistribution.modulateNegCLM`. -/
@[simp, grind =]
theorem modulateNegCLM_apply (t : E) (ψ : 𝓢(E, ℂ)) (x : E) :
    modulateNegCLM t ψ x = Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ t x : ℂ)) * ψ x := by
  simpa [modulateNegCLM, smul_eq_mul] using
    SchwartzMap.smulLeftCLM_apply_apply (exp_neg_two_pi_inner_hasTemperateGrowth t) ψ x

/-- Fourier duality for Schwartz convolution: `(𝓕 u * φ)(t) = u(e^{-2πi ⟨t, ·⟩} 𝓕⁻ φ)`. -/
theorem schwartzConv_fourier_eq (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) (t : E) :
    schwartzConv (𝓕 u) φ t = u (modulateNegCLM t (𝓕⁻ φ)) := by
  rw [schwartzConv_def, fourier_apply]; congr 1; ext x
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', modulateNegCLM_apply, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq']
  have hsub :
      (∫ y : E, Complex.exp ((↑(-2 * Real.pi * inner ℝ y x) : ℂ) * Complex.I) •
        SchwartzMap.reflectTranslateCLM ℂ t φ y) =
      ∫ v : E, Complex.exp ((↑(-2 * Real.pi * inner ℝ (t - v) x) : ℂ) * Complex.I) • φ v := by
    rw [show (fun y : E ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ y x) : ℂ) * Complex.I) •
          SchwartzMap.reflectTranslateCLM ℂ t φ y) = fun y : E ↦
        Complex.exp ((↑(-2 * Real.pi * inner ℝ (t - (t - y)) x) : ℂ) * Complex.I) • φ (t - y) from
      funext fun y ↦ by simp [SchwartzMap.reflectTranslateCLM_apply]]
    exact MeasureTheory.integral_sub_left_eq_self
      (fun v : E ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ (t - v) x) : ℂ) * Complex.I) • φ v)
      volume t
  rw [hsub, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [smul_eq_mul, inner_sub_left, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Favorov's pointwise convolution bound: when `u` has order zero and `u.variationMeasure` has
temperate growth, `‖(𝓕 u * φ)(t)‖ ≤ ∫ x, ‖(𝓕⁻ φ) x‖ ∂u.variationMeasure` uniformly in `t`. -/
theorem IsOrderZero.norm_schwartzConv_fourier_le {u : 𝓢'(E, ℂ)} (hu : u.IsOrderZero)
    [u.variationMeasure.HasTemperateGrowth] (φ : 𝓢(E, ℂ)) (t : E) :
    ‖schwartzConv (𝓕 u) φ t‖ ≤ ∫ x, ‖(𝓕⁻ φ) x‖ ∂u.variationMeasure := by
  rw [schwartzConv_fourier_eq]
  refine (norm_apply_le_lintegral_variationMeasure hu (modulateNegCLM t (𝓕⁻ φ))).trans_eq
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  dsimp only; rw [modulateNegCLM_apply, norm_mul]
  have hunit : ‖Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ t x : ℂ))‖ = 1 := by
    rw [show -2 * Real.pi * Complex.I * (inner ℝ t x : ℂ) =
        ((-2 * Real.pi * inner ℝ t x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]

/-- Favorov's boundedness criterion: for every order-zero tempered distribution `u` whose
variation measure has temperate growth and every Schwartz function `φ`, the function
`t ↦ ‖(𝓕 u * φ)(t)‖` is bounded above on `E`. -/
theorem IsOrderZero.bddAbove_norm_schwartzConv_fourier {u : 𝓢'(E, ℂ)} (hu : u.IsOrderZero)
    [u.variationMeasure.HasTemperateGrowth] (φ : 𝓢(E, ℂ)) :
    BddAbove (Set.range fun t : E ↦ ‖schwartzConv (𝓕 u) φ t‖) :=
  ⟨∫ x, ‖(𝓕⁻ φ) x‖ ∂u.variationMeasure, fun _ ⟨t, ht⟩ ↦
    ht ▸ hu.norm_schwartzConv_fourier_le φ t⟩

end SchwartzConvolution

/-! ### Section 6: One-dimensional benchmarks and separation witnesses -/

section Benchmarks

private lemma summable_one_add_abs_int_sq_inv :
    Summable (fun k : ℤ ↦ ((1 + |(k : ℝ)|) ^ 2)⁻¹) := by
  have h0 : Summable (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0) :=
    (hasSum_single (0 : ℤ) fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk).summable
  have h1 : Summable (fun k : ℤ ↦ 1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
  refine (h0.add h1).of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
  by_cases hk : k = 0; · subst hk; simp
  · simp only [hk, ↓reduceIte, zero_add, one_div]; refine inv_anti₀ (by positivity) ?_
    have hle : |(k : ℝ)| ≤ 1 + |(k : ℝ)| := by linarith
    calc (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 + |(k : ℝ)|) ^ 2 := by gcongr

private lemma schwartz_norm_int_le (φ : 𝓢(ℝ, ℂ)) (k : ℤ) :
    ‖φ (k : ℝ)‖ ≤ (4 * ((Finset.Iic (2, 0)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) φ) *
      ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
  have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2, 0))
    (le_rfl : 2 ≤ 2) (le_rfl : 0 ≤ 0) φ (k : ℝ)
  rw [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at hb
  rw [← div_eq_mul_inv]; exact (le_div_iff₀ (by positivity)).mpr (by norm_num at hb; linarith)

/-- The one-dimensional integer Dirac comb `∑' k : ℤ, δ_k` as a tempered distribution on `ℝ`. -/
def diracCombTemperedDistribution : 𝓢'(ℝ, ℂ) :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ : 𝓢(ℝ, ℂ) ↦ ∑' k : ℤ, φ (k : ℝ))
    (fun φ ψ ↦ (Summable.of_norm_bounded (summable_one_add_abs_int_sq_inv.mul_left _)
        (schwartz_norm_int_le φ)).tsum_add
      (Summable.of_norm_bounded (summable_one_add_abs_int_sq_inv.mul_left _)
        (schwartz_norm_int_le ψ)))
    (fun c φ ↦ by simp [tsum_mul_left])
    ⟨Finset.Iic (2, 0), 4 * ∑' k : ℤ, ((1 + |(k : ℝ)|) ^ 2)⁻¹, by positivity, fun φ ↦ by
      have hs : Summable (fun k : ℤ ↦ ‖φ (k : ℝ)‖) := (summable_one_add_abs_int_sq_inv.mul_left
        _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (schwartz_norm_int_le φ)
      calc ‖∑' k : ℤ, φ (k : ℝ)‖ ≤ ∑' k : ℤ, ‖φ (k : ℝ)‖ := norm_tsum_le_tsum_norm hs
        _ ≤ ∑' k : ℤ, (4 * ((Finset.Iic (2, 0)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) φ) *
              ((1 + |(k : ℝ)|) ^ 2)⁻¹ :=
            hs.tsum_le_tsum (schwartz_norm_int_le φ) (summable_one_add_abs_int_sq_inv.mul_left _)
        _ = (4 * ∑' k : ℤ, ((1 + |(k : ℝ)|) ^ 2)⁻¹) *
              ((Finset.Iic (2, 0)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) φ := by
            rw [tsum_mul_left]; ring⟩

/-- Evaluation of `TemperedDistribution.diracCombTemperedDistribution` on a Schwartz function. -/
@[simp, grind =]
theorem diracCombTemperedDistribution_apply (φ : 𝓢(ℝ, ℂ)) :
    diracCombTemperedDistribution φ = ∑' k : ℤ, φ (k : ℝ) := by
  unfold diracCombTemperedDistribution; rfl

/-- Poisson summation: the integer Dirac comb is invariant under the distributional Fourier
transform (`𝓕 (∑' k : ℤ, δ_k) = ∑' k : ℤ, δ_k`). -/
theorem fourier_diracCombTemperedDistribution :
    𝓕 diracCombTemperedDistribution = diracCombTemperedDistribution := by
  ext φ
  rw [fourier_apply, diracCombTemperedDistribution_apply, diracCombTemperedDistribution_apply]
  simpa using (SchwartzMap.tsum_eq_tsum_fourier φ 0).symm

/-- The integer Dirac comb `∑' k : ℤ, δ_k` is a Fourier quasicrystal on `ℝ`. -/
theorem isFourierQuasicrystal_diracCombTemperedDistribution :
    diracCombTemperedDistribution.IsFourierQuasicrystal := by
  have hord : diracCombTemperedDistribution.IsOrderZero := fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℝ)
    let S : Finset ℤ := Finset.Icc ⌊-R⌋ ⌈R⌉
    refine ⟨(S.card : ℝ), Nat.cast_nonneg _, fun φ M hM hsupp hbd ↦ ?_⟩
    rw [diracCombTemperedDistribution_apply, tsum_eq_sum (s := S) fun k hk ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hk (by
        have hkR := hR (hsupp hm); rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hkR
        exact Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith),
          Int.le_ceil_iff.mpr (by linarith)⟩)]
    calc ‖∑ k ∈ S, φ (k : ℝ)‖ ≤ ∑ k ∈ S, ‖φ (k : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ S, M := Finset.sum_le_sum fun k _ ↦ hbd (k : ℝ)
      _ = (S.card : ℝ) * M := by simp
  have hsupp : Distribution.dsupport diracCombTemperedDistribution ⊆
      Set.range (Int.cast : ℤ → ℝ) := by
    intro x hx; rw [Distribution.mem_dsupport_iff_forall_exists_ne] at hx; by_contra hnx
    have hcl : IsClosed (Set.range (Int.cast : ℤ → ℝ)) :=
      (Set.ballFinite_iff_isClosed_and_discreteTopology.mp Set.ballFinite_range_intCast).1
    obtain ⟨φ, hφs, hφne⟩ := hx _ hnx hcl.isOpen_compl
    apply hφne; rw [diracCombTemperedDistribution_apply,
      show (fun k : ℤ ↦ φ (k : ℝ)) = 0 from funext fun k ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hφs hm ⟨k, rfl⟩]
    exact tsum_zero
  have hdisc : diracCombTemperedDistribution.IsDiscreteMeasure :=
    ⟨hord, Set.ballFinite_range_intCast.subset hsupp⟩
  have hcryst : diracCombTemperedDistribution.IsCrystallineMeasure := by
    rw [isCrystallineMeasure_iff, fourier_diracCombTemperedDistribution]; exact ⟨hdisc, hdisc⟩
  have hvar_le : diracCombTemperedDistribution.variationMeasure ≤
      Measure.sum (fun k : ℤ ↦ Measure.dirac (k : ℝ)) := Measure.le_iff.mpr fun A hA ↦ by
    let T : Set ℝ := (Int.cast : ℤ → ℝ) '' {k : ℤ | (k : ℝ) ∉ A}
    have hTc : IsClosed T := (Set.ballFinite_iff_isClosed_and_discreteTopology.mp
      (Set.ballFinite_range_intCast.subset (Set.image_subset_range _ _))).1
    calc diracCombTemperedDistribution.variationMeasure A
        ≤ diracCombTemperedDistribution.variationMeasure Tᶜ :=
          measure_mono (fun x hxA ⟨k, hkA, hkx⟩ ↦ hkA (hkx ▸ hxA))
      _ = openVar diracCombTemperedDistribution Tᶜ :=
          variationMeasure_apply_of_isOpen diracCombTemperedDistribution hTc.isOpen_compl
      _ ≤ (Measure.sum (fun k : ℤ ↦ Measure.dirac (k : ℝ))) A := by
          refine iSup_le fun ⟨φ, hsuppU, hbd⟩ ↦ ?_
          rw [diracCombTemperedDistribution_apply, Measure.sum_apply _ hA]
          have hs : Summable (fun k : ℤ ↦ ‖φ (k : ℝ)‖) := Summable.of_norm_bounded
            (summable_one_add_abs_int_sq_inv.mul_left _) fun k ↦ by
              rw [norm_norm]; exact schwartz_norm_int_le φ k
          calc ENNReal.ofReal ‖∑' k : ℤ, φ (k : ℝ)‖
              ≤ ENNReal.ofReal (∑' k : ℤ, ‖φ (k : ℝ)‖) :=
                ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)
            _ = ∑' k : ℤ, ENNReal.ofReal ‖φ (k : ℝ)‖ :=
                ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs
            _ ≤ ∑' k : ℤ, Measure.dirac (k : ℝ) A := tsum_le_tsum fun k ↦ by
                by_cases hkA : (k : ℝ) ∈ A
                · simp only [Measure.dirac_apply' _ hA, Set.indicator_of_mem hkA]
                  exact ENNReal.ofReal_le_one.mpr (hbd (k : ℝ))
                · have hφk : φ (k : ℝ) = 0 := image_eq_zero_of_notMem_tsupport
                    fun hm ↦ hsuppU hm ⟨k, hkA, rfl⟩
                  simp [Measure.dirac_apply' _ hA, hkA, hφk]
  have htemp : diracCombTemperedDistribution.variationMeasure.HasTemperateGrowth := ⟨⟨2, by
    have hsum : Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-(2 : ℝ)))
        (Measure.sum (fun k : ℤ ↦ Measure.dirac (k : ℝ))) := by
      refine integrable_sum_measure (fun _ ↦ integrable_dirac (by simp)) ?_
      simp only [integral_dirac, Real.norm_eq_abs]
      refine summable_one_add_abs_int_sq_inv.congr fun k ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.rpow_neg (by positivity : (0 : ℝ) < 1 + |(k : ℝ)|).le, Real.rpow_two]
    exact hsum.mono_measure hvar_le⟩⟩
  refine ⟨hcryst, htemp, ?_⟩; rw [fourier_diracCombTemperedDistribution]; exact htemp

/-- One-dimensional Lebesgue measure `volume.toTemperedDistribution` has order zero. -/
theorem isOrderZero_volume_toTemperedDistribution :
    ((volume : Measure ℝ).toTemperedDistribution : 𝓢'(ℝ, ℂ)).IsOrderZero :=
  isOrderZero_toTemperedDistribution volume

/-- The distributional support of `volume.toTemperedDistribution` on `ℝ` is not ball-finite
(in fact it is all of `ℝ`), separating order-zero distributions from discrete measures. -/
theorem not_ballFinite_dsupport_volume_toTemperedDistribution :
    ¬ (Distribution.dsupport
      ((volume : Measure ℝ).toTemperedDistribution : 𝓢'(ℝ, ℂ))).BallFinite := by
  have huniv :
      Distribution.dsupport
        ((volume : Measure ℝ).toTemperedDistribution : 𝓢'(ℝ, ℂ)) = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    rw [Distribution.mem_dsupport_iff_forall_exists_ne]; intro U hxU hU
    obtain ⟨f, hfs, hfc, hfsm, hfr, hfx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds hxU)
    let φ : 𝓢(ℝ, ℂ) :=
      (hfc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hfsm)
    refine ⟨φ, (tsupport_comp_subset Complex.ofReal_zero f).trans hfs, fun h0 ↦ ?_⟩
    rw [MeasureTheory.Measure.toTemperedDistribution_apply volume φ] at h0
    have hre : (∫ y : ℝ, (f y : ℂ)).re = ∫ y : ℝ, f y := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hz : ∫ y : ℝ, f y = 0 := by
      have hre0 : (∫ y : ℝ, (f y : ℂ)).re = 0 :=
        congrArg Complex.re (h0 : (∫ y : ℝ, (f y : ℂ)) = 0)
      linarith
    obtain ⟨δ, hδ0, hδ⟩ := Metric.nhds_basis_ball.mem_iff.mp
      ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hfsm.continuous).mem_nhds
        (by linarith [hfx] : (1 / 2 : ℝ) < f x))
    have hfi : Integrable f volume := (integrableOn_iff_integrable_of_support_subset
      (subset_tsupport f)).mp (hfsm.continuous.continuousOn.integrableOn_compact hfc.isCompact)
    have hpos : 0 < ∫ y : ℝ, f y := by
      have hle1 : ∫ y in Metric.ball x δ, (1 / 2 : ℝ) ≤ ∫ y in Metric.ball x δ, f y :=
        setIntegral_mono_on (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
          hfi.integrableOn Metric.isOpen_ball.measurableSet (fun y hy ↦ (hδ hy).le)
      have hle2 : ∫ y in Metric.ball x δ, f y ≤ ∫ y : ℝ, f y :=
        setIntegral_le_integral hfi (Filter.Eventually.of_forall fun y ↦ (hfr ⟨y, rfl⟩).1)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_ball] at hle1
      · have hvp : 0 < (2 * δ) * (1 / 2 : ℝ) := by linarith
        linarith
      · exact hδ0.le
    linarith
  intro hbf; rw [huniv] at hbf
  have hfin : (Metric.ball (0 : ℝ) 1).Finite := by simpa [Set.univ_inter] using hbf 0 1
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hfin
  exact Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1) hfin

/-- The distributional derivative `δ₀'` on `ℝ` has ball-finite support (`⊆ {0}`). -/
theorem ballFinite_dsupport_deriv_delta_zero :
    (Distribution.dsupport (TemperedDistribution.derivCLM ℂ (delta (0 : ℝ)))).BallFinite := by
  refine (Set.BallFinite.singleton (0 : ℝ)).subset fun x hx ↦ ?_
  rw [Distribution.mem_dsupport_iff_forall_exists_ne] at hx; by_contra hx0
  obtain ⟨φ, hφs, hφne⟩ := hx ({0}ᶜ) hx0 isClosed_singleton.isOpen_compl
  apply hφne; rw [TemperedDistribution.derivCLM_apply_apply, delta_apply, neg_apply,
    SchwartzMap.derivCLM_apply, neg_eq_zero]
  have hz : ∀ᶠ y in 𝓝 (0 : ℝ), φ y = 0 := by
    filter_upwards [(isClosed_tsupport (φ : ℝ → ℂ)).isOpen_compl.mem_nhds
      fun h0 ↦ hφs h0 rfl] with y hy; exact image_eq_zero_of_notMem_tsupport hy
  exact (Filter.EventuallyEq.deriv_eq hz).trans (by simp)

/-- The distributional derivative `δ₀'` on `ℝ` does not have order zero, separating distributions
with ball-finite support from discrete measures. -/
theorem not_isOrderZero_deriv_delta_zero :
    ¬ (TemperedDistribution.derivCLM ℂ (delta (0 : ℝ))).IsOrderZero := by
  intro hord
  obtain ⟨C, _, hC⟩ := hord (Metric.closedBall (0 : ℝ) 1) (isCompact_closedBall 0 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 2)
  have hNp : (0 : ℝ) < N := by linarith [le_max_right C 2]
  obtain ⟨f, hfs, hfc, hfsm, _, hf0⟩ := exists_contDiff_tsupport_subset
    (n := (⊤ : ℕ∞)) (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
  let χ : ℝ → ℝ := fun y ↦ Real.smoothTransition (2 * f y)
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hfsm)
  have hχr : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun _ ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχsu : tsupport χ ⊆ Metric.closedBall (0 : ℝ) 1 := (closure_minimal (t := tsupport f)
    (fun y (hy : y ∈ Function.support χ) ↦ subset_tsupport f fun hfy ↦ hy (by simp [χ, hfy]))
    (isClosed_tsupport f)).trans hfs
  have hχn : ∀ᶠ y in 𝓝 (0 : ℝ), χ y = 1 := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) hfsm.continuous).mem_nhds
      (by norm_num [hf0])] with y hy; exact Real.smoothTransition.one_of_one_le (by linarith)
  let g : ℝ → ℝ := fun x ↦ x * χ ((N : ℝ) * x)
  let φ : 𝓢(ℝ, ℂ) := (((hfc.mono fun y hy hfy ↦ hy (by simp [χ, hfy])).comp_smul
    hNp.ne').mul_left.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp
      (contDiff_id.mul (hχs.comp (contDiff_const.mul contDiff_id))))
  have hφs : tsupport (φ : ℝ → ℂ) ⊆ Metric.closedBall (0 : ℝ) 1 := by
    refine (tsupport_comp_subset Complex.ofReal_zero g).trans
      (closure_minimal (fun x hx ↦ ?_) (Metric.isClosed_closedBall))
    rw [Function.mem_support, mul_ne_zero_iff] at hx
    have hb : (N : ℝ) * x ∈ Metric.closedBall (0 : ℝ) 1 := hχsu (subset_tsupport χ hx.2)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hNp] at hb
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have hN1 : (1 : ℝ) ≤ N := by linarith [le_max_right C 2]
    nlinarith [abs_nonneg x]
  have hφb : ∀ x : ℝ, ‖φ x‖ ≤ (N : ℝ)⁻¹ := fun x ↦ by
    change ‖(g x : ℂ)‖ ≤ (N : ℝ)⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχr _).1]
    by_cases hb : (N : ℝ) * x ∈ Metric.closedBall (0 : ℝ) 1
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hNp] at hb
      have hxN : |x| ≤ (N : ℝ)⁻¹ := by rw [← mul_one (N : ℝ)⁻¹, le_inv_mul_iff₀ hNp]; linarith
      exact (mul_le_mul hxN (hχr _).2 (hχr _).1 (by positivity)).trans_eq (mul_one _)
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hb (hχsu hm), inv_nonneg.mpr hNp.le]
  have hderiv : (TemperedDistribution.derivCLM ℂ (delta (0 : ℝ))) φ = -1 := by
    rw [TemperedDistribution.derivCLM_apply_apply, delta_apply, neg_apply,
      SchwartzMap.derivCLM_apply]
    have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), (φ : ℝ → ℂ) x = (x : ℂ) := by
      have h0eq : (N : ℝ) * (0 : ℝ) = 0 := mul_zero _
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.tendsto.eventually
        (h0eq ▸ hχn)] with x hx
      change ((x * χ ((N : ℝ) * x) : ℝ) : ℂ) = (x : ℂ); rw [show χ ((N : ℝ) * x) = 1 from hx]
      simp
    have hd0 : deriv (φ : ℝ → ℂ) 0 = 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt.congr_of_eventuallyEq hnear).deriv
    rw [hd0, neg_inj]
  have hbd := hC φ (N : ℝ)⁻¹ (by positivity) hφs hφb
  rw [hderiv, norm_neg, norm_one] at hbd
  have hNC : C < N := lt_of_le_of_lt (le_max_left C 2) hN
  have hle : 1 * (N : ℝ) ≤ C := (le_mul_inv_iff₀ hNp).mp (hbd : (1 : ℝ) ≤ C * (N : ℝ)⁻¹)
  linarith

end Benchmarks

end TemperedDistribution
