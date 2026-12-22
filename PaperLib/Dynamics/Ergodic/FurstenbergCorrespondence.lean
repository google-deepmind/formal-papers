module

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Dynamics.Ergodic.GroupSystem
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Compact

/-!
# Ergodic Furstenberg Correspondence with Generic-Point Splicing

This module establishes the ergodic Furstenberg correspondence principle with generic-point Følner
splicing for countable abelian groups, together with its reusable topological and ergodic-theoretic
components on compact metrizable spaces:

1. **Compact metric symbolic shift space** (`Dynamics.BooleanShiftSpace`): universe-polymorphic
   binary configuration space $\{0, 1\}^\Gamma$ in `Type u` equipped with the shift action
   $(\gamma +_v x)(\delta) = x(\delta + \gamma)$, a canonical Cantor-embedded compact metric and
   Borel structure whenever $\Gamma$ is countable, the clopen origin cylinder
   `Dynamics.BooleanShiftSpace.originCylinder`, and the indicator configuration
   `Dynamics.BooleanShiftSpace.ofSet` satisfying
   $A = \{\gamma \in \Gamma \mid \gamma +_v \mathbf{1}_A \in E\}$.
2. **Krylov--Bogolyubov cluster points and ergodic observable maximizers**
   (`MeasureTheory.ErgodicVAdd.map`,
   `MeasureTheory.exists_vaddInvariantMeasure_integral_eq_of_tendsto_folnerSumAvg`,
   `MeasureTheory.exists_ergodicVAdd_integral_ge`): equivariant factor pushforward of
   `ErgodicVAdd`, weak$^*$ extraction of $\Gamma$-invariant Borel probability measures from
   convergent Følner empirical averages, and Cantor nested-face construction of ergodic
   $\Gamma$-invariant probability measures maximizing the integral of a prescribed continuous
   observable.
3. **Generic-point Følner splicing**
   (`MeasureTheory.exists_isFolnerSeq_isFolnerGeneric_of_mem_closure_orbit`): given a point $x_0$
   generic for $\mu$ along $\Phi'$ in the orbit closure $\overline{\Gamma +_v a}$, construction of
   a translated subsequence $\Psi_k = \Phi'_{N_k} + \tau_k$ along which $a$ itself is generic for
   $\mu$.
4. **Ergodic Furstenberg correspondence and return-time applications**
   (`MeasureTheory.exists_ergodicVAdd_isFolnerGeneric_of_isClopen`,
   `MeasureTheory.exists_ergodic_clopen_generic_correspondence`,
   `MeasureTheory.exists_ergodic_clopen_generic_correspondence_of_upperBanachDensity_pos`,
   `MeasureTheory.IsFolnerGeneric.tendsto_folnerRelDensity_isClopen`,
   `MeasureTheory.exists_nontrivial_ergodic_clopen_generic_correspondence_int`): topological and
   combinatorial ergodic correspondence with clopen target sets and generic points, clopen
   return-set density convergence, and a nontrivial witness on $2\mathbb{Z} \subseteq \mathbb{Z}$.

## Main declarations

- `Dynamics.BooleanShiftSpace`, `Dynamics.BooleanShiftSpace.toCantor`,
  `Dynamics.BooleanShiftSpace.originCylinder`, `Dynamics.BooleanShiftSpace.isClopen_originCylinder`,
  `Dynamics.BooleanShiftSpace.ofSet`,
  `Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder`.
- `MeasureTheory.ErgodicVAdd.map`,
  `MeasureTheory.exists_vaddInvariantMeasure_integral_eq_of_tendsto_folnerSumAvg`,
  `MeasureTheory.exists_ergodicVAdd_integral_ge`,
  `MeasureTheory.exists_isFolnerSeq_isFolnerGeneric_of_mem_closure_orbit`.
- `MeasureTheory.exists_ergodicVAdd_isFolnerGeneric_of_isClopen`,
  `MeasureTheory.exists_ergodic_clopen_generic_correspondence`,
  `MeasureTheory.exists_ergodic_clopen_generic_correspondence_of_upperBanachDensity_pos`,
  `MeasureTheory.IsFolnerGeneric.tendsto_folnerRelDensity_isClopen`,
  `MeasureTheory.exists_nontrivial_ergodic_clopen_generic_correspondence_int`.

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

public section

universe u

open Filter Function Set
open scoped ENNReal NNReal Topology

/-! ### 1. Compact metric symbolic shift space -/

namespace Dynamics

/-- The binary symbolic shift space $\{0, 1\}^\Gamma$ of `Bool`-valued configurations on $\Gamma$,
packaged in the same universe as $\Gamma$ to carry a diamond-free compact metric Borel structure
whenever $\Gamma$ is countable. -/
structure BooleanShiftSpace (Γ : Type u) : Type u where
  /-- Underlying `Bool`-valued configuration on $\Gamma$. -/
  toFun : Γ → Bool

namespace BooleanShiftSpace

section Basic

variable {Γ : Type u}

/-- Function-like coercion evaluating a configuration at a group element. -/
instance instFunLike : FunLike (BooleanShiftSpace Γ) Γ Bool where
  coe := toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Pointwise extensionality for configurations in `BooleanShiftSpace Γ`. -/
@[ext]
theorem ext {x y : BooleanShiftSpace Γ} (h : ∀ γ : Γ, x γ = y γ) : x = y :=
  DFunLike.ext x y h

/-- Equivalence between `x.toFun` and function coercion `⇑x`. -/
@[simp]
theorem toFun_eq_coe (x : BooleanShiftSpace Γ) : x.toFun = ⇑x := rfl

/-- Evaluation of a constructed configuration at $\gamma \in \Gamma$. -/
@[simp]
theorem coe_mk (f : Γ → Bool) : ⇑(mk f) = f := rfl

/-- The all-`false` configuration witnesses nonemptiness of `BooleanShiftSpace Γ`. -/
instance instNonempty : Nonempty (BooleanShiftSpace Γ) := ⟨⟨fun _ ↦ false⟩⟩

/-- When $\Gamma$ is nonempty, the constant `false` and `true` configurations are distinct. -/
instance instNontrivial [hΓ : Nonempty Γ] : Nontrivial (BooleanShiftSpace Γ) := by
  obtain ⟨γ₀⟩ := hΓ
  refine ⟨⟨⟨fun _ ↦ false⟩, ⟨fun _ ↦ true⟩, fun h ↦ ?_⟩⟩
  have hval := DFunLike.congr_fun h γ₀
  simp at hval

/-- Additive shift action $(\gamma +_v x)(\delta) = x(\delta + \gamma)$ on `BooleanShiftSpace Γ`. -/
instance instAddAction [AddMonoid Γ] : AddAction Γ (BooleanShiftSpace Γ) where
  vadd γ x := ⟨fun δ ↦ x (δ + γ)⟩
  zero_vadd x := ext fun δ ↦ congrArg (⇑x) (add_zero δ)
  add_vadd γ₁ γ₂ x := ext fun δ ↦ congrArg (⇑x) (add_assoc δ γ₁ γ₂).symm

/-- Coordinate evaluation of a shifted configuration $\gamma +_v x$. -/
@[simp]
theorem vadd_apply [AddMonoid Γ] (γ : Γ) (x : BooleanShiftSpace Γ) (δ : Γ) :
    (γ +ᵥ x) δ = x (δ + γ) := rfl

/-- The origin cylinder $\{x \in \{0, 1\}^\Gamma \mid x(0) = \mathrm{true}\}$. -/
def originCylinder (Γ : Type u) [Zero Γ] : Set (BooleanShiftSpace Γ) :=
  {x : BooleanShiftSpace Γ | x 0 = true}

/-- Membership characterization for `Dynamics.BooleanShiftSpace.originCylinder`. -/
@[simp, grind =]
theorem mem_originCylinder_iff [Zero Γ] {x : BooleanShiftSpace Γ} :
    x ∈ originCylinder Γ ↔ x 0 = true := Iff.rfl

/-- Indicator configuration $\mathbf{1}_A \in \{0, 1\}^\Gamma$ of a subset $A \subseteq \Gamma$. -/
noncomputable def ofSet (A : Set Γ) : BooleanShiftSpace Γ :=
  ⟨fun γ ↦ by classical exact decide (γ ∈ A)⟩

/-- Coordinate characterization of `Dynamics.BooleanShiftSpace.ofSet`. -/
@[simp, grind =]
theorem ofSet_apply_eq_true_iff (A : Set Γ) (γ : Γ) :
    ofSet A γ = true ↔ γ ∈ A := by
  classical simp [ofSet]

/-- Exact return-time identity $A = \{\gamma \in \Gamma \mid \gamma +_v \mathbf{1}_A \in E_0\}$. -/
theorem setOf_vadd_ofSet_mem_originCylinder [AddMonoid Γ] (A : Set Γ) :
    {γ : Γ | γ +ᵥ ofSet A ∈ originCylinder Γ} = A := by
  ext γ; simp [originCylinder]

end Basic

section CountableMetric

variable {Γ : Type u} [Countable Γ]

variable (Γ) in
private noncomputable def cantorEnc : Γ → ℕ := (exists_injective_nat Γ).choose

private lemma cantorEnc_injective : Function.Injective (cantorEnc Γ) :=
  (exists_injective_nat Γ).choose_spec

/-- Canonical zero-extended Cantor embedding $\Sigma_\Gamma \hookrightarrow \{0, 1\}^{\mathbb{N}}$
for countable $\Gamma$. -/
noncomputable def toCantor (x : BooleanShiftSpace Γ) : ℕ → Bool := fun n ↦ by
  classical exact if h : ∃ γ : Γ, cantorEnc Γ γ = n then x h.choose else false

private lemma toCantor_cantorEnc (x : BooleanShiftSpace Γ) (γ : Γ) :
    toCantor x (cantorEnc Γ γ) = x γ := by
  classical
  have hex : ∃ δ : Γ, cantorEnc Γ δ = cantorEnc Γ γ := ⟨γ, rfl⟩
  simp only [toCantor, hex, ↓reduceDIte]
  exact congrArg (⇑x) (cantorEnc_injective hex.choose_spec)

/-- Injectivity of `Dynamics.BooleanShiftSpace.toCantor`. -/
theorem toCantor_injective : Function.Injective (toCantor (Γ := Γ)) := fun x y hxy ↦
  ext fun γ ↦ by rw [← toCantor_cantorEnc x γ, ← toCantor_cantorEnc y γ, hxy]

private lemma range_toCantor :
    Set.range (toCantor (Γ := Γ)) =
      {y : ℕ → Bool | ∀ n : ℕ, (¬ ∃ γ : Γ, cantorEnc Γ γ = n) → y n = false} := by
  classical
  ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨x, rfl⟩ n hn; simp [toCantor, hn], fun hy ↦ ⟨⟨fun γ ↦ y (cantorEnc Γ γ)⟩,
    funext fun n ↦ ?_⟩⟩
  by_cases hn : ∃ γ : Γ, cantorEnc Γ γ = n
  · simp only [toCantor, hn, ↓reduceDIte, coe_mk]; rw [hn.choose_spec]
  · simp [toCantor, hn, hy n hn]

/-- Compact Cantor-induced metric structure on `BooleanShiftSpace Γ` for countable $\Gamma$. -/
noncomputable instance instMetricSpace : MetricSpace (BooleanShiftSpace Γ) :=
  @MetricSpace.induced (BooleanShiftSpace Γ) (ℕ → Bool) toCantor toCantor_injective
    PiNat.metricSpace

private lemma isClosedEmbedding_toCantor : Topology.IsClosedEmbedding (toCantor (Γ := Γ)) := by
  have hiso : @Isometry (BooleanShiftSpace Γ) (ℕ → Bool)
      instMetricSpace.toPseudoEMetricSpace PiNat.metricSpace.toPseudoEMetricSpace toCantor :=
    @Isometry.of_dist_eq (BooleanShiftSpace Γ) (ℕ → Bool)
      instMetricSpace.toPseudoMetricSpace PiNat.metricSpace.toPseudoMetricSpace toCantor
      fun _ _ ↦ by rfl
  refine ⟨@Isometry.isEmbedding (BooleanShiftSpace Γ) (ℕ → Bool) instMetricSpace.toEMetricSpace
      PiNat.metricSpace.toPseudoEMetricSpace toCantor hiso, ?_⟩
  rw [range_toCantor]
  have hset : {y : ℕ → Bool | ∀ n : ℕ, (¬ ∃ γ : Γ, cantorEnc Γ γ = n) → y n = false} =
      ⋂ (n : ℕ) (_ : ¬ ∃ γ : Γ, cantorEnc Γ γ = n), {y : ℕ → Bool | y n = false} := by
    ext y; simp
  rw [hset]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply n) continuous_const

/-- Compactness of `BooleanShiftSpace Γ` via closed embedding into $\{0, 1\}^{\mathbb{N}}$. -/
instance instCompactSpace : CompactSpace (BooleanShiftSpace Γ) :=
  isClosedEmbedding_toCantor.compactSpace

/-- Coordinate evaluation $x \mapsto x(\gamma)$ is continuous on `BooleanShiftSpace Γ`. -/
theorem continuous_apply (γ : Γ) : Continuous (fun x : BooleanShiftSpace Γ ↦ x γ) := by
  have heq : (fun x : BooleanShiftSpace Γ ↦ x γ) =
      (fun y : ℕ → Bool ↦ y (cantorEnc Γ γ)) ∘ toCantor :=
    funext fun x ↦ (toCantor_cantorEnc x γ).symm
  exact heq ▸ (_root_.continuous_apply (cantorEnc Γ γ)).comp isClosedEmbedding_toCantor.continuous

/-- Universal continuity criterion for maps into `BooleanShiftSpace Γ`. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → BooleanShiftSpace Γ} :
    Continuous f ↔ ∀ γ : Γ, Continuous (fun z ↦ f z γ) := by
  refine ⟨fun hf γ ↦ (continuous_apply γ).comp hf, fun hcoord ↦ ?_⟩
  rw [isClosedEmbedding_toCantor.isInducing.continuous_iff, continuous_pi_iff]
  intro n; classical
  by_cases hn : ∃ γ : Γ, cantorEnc Γ γ = n
  · have heq : (fun z ↦ (toCantor ∘ f) z n) = fun z ↦ f z hn.choose :=
      funext fun z ↦ by simp [Function.comp_apply, toCantor, hn]
    exact heq ▸ hcoord hn.choose
  · have heq : (fun z ↦ (toCantor ∘ f) z n) = fun _ ↦ false :=
      funext fun z ↦ by simp [Function.comp_apply, toCantor, hn]
    exact heq ▸ continuous_const

/-- Each shift $x \mapsto \gamma +_v x$ is continuous on `BooleanShiftSpace Γ`. -/
instance instContinuousConstVAdd [AddMonoid Γ] : ContinuousConstVAdd Γ (BooleanShiftSpace Γ) :=
  ⟨fun γ ↦ continuous_iff.mpr fun δ ↦ by simpa only [vadd_apply] using continuous_apply (δ + γ)⟩

/-- Canonical Borel measurable-space structure on `BooleanShiftSpace Γ`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (BooleanShiftSpace Γ) :=
  borel (BooleanShiftSpace Γ)

/-- `BooleanShiftSpace Γ` is a `BorelSpace` for its metric topology. -/
instance instBorelSpace : BorelSpace (BooleanShiftSpace Γ) := ⟨rfl⟩

/-- The origin cylinder $\{x \mid x(0) = \mathrm{true}\}$ is clopen in `BooleanShiftSpace Γ`. -/
theorem isClopen_originCylinder [Zero Γ] : IsClopen (originCylinder Γ) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 0)

end CountableMetric

end BooleanShiftSpace

end Dynamics

/-! ### 2. Krylov--Bogolyubov cluster points and ergodic observable maximizers -/

namespace MeasureTheory

section FactorErgodicity

/-- Pushforward of `ErgodicVAdd` along a measurable strictly equivariant factor map. -/
theorem ErgodicVAdd.map {Γ Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [VAdd Γ Y] [VAdd Γ X] [MeasurableConstVAdd Γ Y] [MeasurableConstVAdd Γ X]
    {ν : Measure Y} [ErgodicVAdd Γ Y ν] {π : Y → X} (hπ : Measurable π)
    (heqv : ∀ (γ : Γ) (y : Y), π (γ +ᵥ y) = γ +ᵥ π y) :
    ErgodicVAdd Γ X (ν.map π) := by
  have hY : IsFamilyErgodic (fun (γ : Γ) (y : Y) ↦ γ +ᵥ y) ν :=
    isFamilyErgodic_vadd_iff.mpr inferInstance
  have hmp_X : IsFamilyMeasurePreserving (fun (γ : Γ) (x : X) ↦ γ +ᵥ x) (ν.map π) := fun γ ↦ by
    refine ⟨measurable_const_vadd γ, ?_⟩
    rw [Measure.map_map (measurable_const_vadd γ) hπ]
    have hcomp : ((γ +ᵥ ·) ∘ π) = (π ∘ (γ +ᵥ ·)) := funext fun y ↦ (heqv γ y).symm
    rw [hcomp, ← Measure.map_map hπ (measurable_const_vadd γ),
      (measurePreserving_vadd γ ν).map_eq]
  exact isFamilyErgodic_vadd_iff.mp (hY.factor_strict hmp_X ⟨hπ, rfl⟩ heqv)

end FactorErgodicity

section CompactProbabilityHelpers

private lemma isCompact_univ_probabilityMeasure (Y : Type*) [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    IsCompact (Set.univ : Set (ProbabilityMeasure Y)) := by
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure Y) : Measure Y) | μ ∈ (Set.univ : Set (ProbabilityMeasure Y))} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    exact fun ε _ ↦ ⟨Set.univ, isCompact_univ, fun _ _ ↦ by simp⟩
  simpa using isCompact_closure_of_isTightMeasureSet htight

private lemma measure_eq_of_forall_integral_continuousMap_eq {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(Y, ℝ), ∫ y, f y ∂μ = ∫ y, f y ∂ν) : μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ h f.toContinuousMap

private lemma integrable_continuousMap {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : C(Y, ℝ)) (μ : Measure Y)
    [IsFiniteMeasure μ] : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma abs_integral_sub_le_norm {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (F G : C(Y, ℝ)) (ρ : Measure Y)
    [IsProbabilityMeasure ρ] : |∫ y, F y ∂ρ - ∫ y, G y ∂ρ| ≤ ‖F - G‖ := by
  rw [← integral_sub (integrable_continuousMap F ρ) (integrable_continuousMap G ρ)]
  calc
    |∫ y, (F y - G y) ∂ρ| ≤ ∫ y, |F y - G y| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ _, ‖F - G‖ ∂ρ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const _) (Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (F - G) y)
    _ = ‖F - G‖ := by simp

private lemma eq_of_mapClusterPt_and_tendsto {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {u : α → β} {x y : β} (hcl : MapClusterPt x l u) (ht : Tendsto u l (𝓝 y)) :
    x = y := by
  have : (𝓝 x ⊓ Filter.map u l).NeBot := hcl
  exact tendsto_nhds_unique inf_le_left (inf_le_right.trans ht)

private lemma continuous_indicator_one_of_isClopen {Y : Type*} [TopologicalSpace Y] {E : Set Y}
    (hE : IsClopen E) : Continuous (E.indicator fun _ : Y ↦ (1 : ℝ)) := by
  rw [continuous_iff_continuousAt]; intro y
  by_cases hy : y ∈ E
  · refine ContinuousAt.congr (f := fun _ : Y ↦ (1 : ℝ)) continuousAt_const ?_
    filter_upwards [hE.isOpen.mem_nhds hy] with z hz; simp [hz]
  · refine ContinuousAt.congr (f := fun _ : Y ↦ (0 : ℝ)) continuousAt_const ?_
    filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hy] with z hz
    have hz' : z ∉ E := hz; simp [hz']

private noncomputable def empiricalProbMeasure {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    {F : Finset Γ} (hF : F.Nonempty) (y₀ : Y) : ProbabilityMeasure Y :=
  ⟨((F.card : ℝ≥0∞))⁻¹ • ∑ γ ∈ F, Measure.dirac (γ +ᵥ y₀), ⟨by
    have hne0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_ne_zero
    have hnetop : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top F.card
    simp [ENNReal.inv_mul_cancel hne0 hnetop]⟩⟩

private lemma integral_empiricalProbMeasure {Γ Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [VAdd Γ Y]
    {F : Finset Γ} (hF : F.Nonempty) (y₀ : Y) (f : C(Y, ℝ)) :
    ∫ y, f y ∂(empiricalProbMeasure hF y₀ : Measure Y) =
      folnerSumAvg F (fun γ ↦ f (γ +ᵥ y₀)) := by
  classical
  have hsum : ∀ s : Finset Γ,
      ∫ y, f y ∂(∑ γ ∈ s, Measure.dirac (γ +ᵥ y₀) : Measure Y) = ∑ γ ∈ s, f (γ +ᵥ y₀) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      have hfin : IsFiniteMeasure (∑ γ ∈ t, Measure.dirac (γ +ᵥ y₀) : Measure Y) :=
        ⟨by simp [ENNReal.natCast_lt_top]⟩
      rw [Finset.sum_insert hat, Finset.sum_insert hat,
        integral_add_measure (integrable_continuousMap f _) (integrable_continuousMap f _),
        integral_dirac, ih]
  change ∫ y, f y ∂(((F.card : ℝ≥0∞))⁻¹ • ∑ γ ∈ F, Measure.dirac (γ +ᵥ y₀)) = _
  rw [integral_smul_measure, hsum F, folnerSumAvg_def, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

private lemma abs_folnerSumAvg_shift_sub_le {Γ : Type*} [AddCommGroup Γ] (F : Finset Γ)
    (hF : F.Nonempty) (γ₀ : Γ) {g : Γ → ℝ} {C : ℝ} (hg : ∀ γ, |g γ| ≤ C) :
    |folnerSumAvg F (fun γ ↦ g (γ₀ + γ)) - folnerSumAvg F g| ≤
      2 * (1 - (((F : Set Γ) ∩ ((γ₀ + ·) '' (F : Set Γ))).ncard : ℝ) / (F.card : ℝ)) * C := by
  classical
  rw [AddCommGroup.ncard_inter_image_add_eq_card]
  set F' := F.image (γ₀ + ·)
  have hcard : F'.card = F.card := Finset.card_image_of_injective F (add_right_injective γ₀)
  have hsum_shift : ∑ γ ∈ F, g (γ₀ + γ) = ∑ x ∈ F', g x :=
    (Finset.sum_image fun _ _ _ _ h ↦ add_right_injective γ₀ h).symm
  have hdiff : ∑ γ ∈ F, g (γ₀ + γ) - ∑ γ ∈ F, g γ =
      ∑ x ∈ F' \ F, g x - ∑ x ∈ F \ F', g x := by
    have h1 : ∑ x ∈ F', g x = ∑ x ∈ F' \ F, g x + ∑ x ∈ F' ∩ F, g x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F' F), Finset.sdiff_union_inter]
    have h2 : ∑ x ∈ F, g x = ∑ x ∈ F \ F', g x + ∑ x ∈ F' ∩ F, g x := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter F F'),
        Finset.sdiff_union_inter]
    rw [hsum_shift, h1, h2]; ring
  have habs_sum : |∑ γ ∈ F, g (γ₀ + γ) - ∑ γ ∈ F, g γ| ≤
      ((F' \ F).card + (F \ F').card : ℝ) * C := by
    rw [hdiff]
    have ha : |∑ x ∈ F' \ F, g x| ≤ (F' \ F).card * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ hg x).trans (by simp))
    have hb : |∑ x ∈ F \ F', g x| ≤ (F \ F').card * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ hg x).trans (by simp))
    linarith [abs_sub (∑ x ∈ F' \ F, g x) (∑ x ∈ F \ F', g x)]
  have hs1 := Finset.card_sdiff_add_card_inter F' F
  have hs2 := Finset.card_sdiff_add_card_inter F F'
  rw [hcard, Finset.inter_comm] at hs1
  have hcards : ((F' \ F).card + (F \ F').card : ℝ) = 2 * ((F.card : ℝ) - (F ∩ F').card) := by
    have hnat : (F' \ F).card + (F \ F').card + 2 * (F ∩ F').card = 2 * F.card := by omega
    have hreal : ((F' \ F).card + (F \ F').card + 2 * (F ∩ F').card : ℝ) = 2 * (F.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  rw [← folnerSumAvg_sub, folnerSumAvg_def, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
    Finset.sum_sub_distrib]
  calc
    ((F.card : ℝ))⁻¹ * |∑ γ ∈ F, g (γ₀ + γ) - ∑ γ ∈ F, g γ|
      ≤ ((F.card : ℝ))⁻¹ * (((F' \ F).card + (F \ F').card : ℝ) * C) :=
        mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hpos.le)
    _ = 2 * (1 - ((F ∩ F').card : ℝ) / (F.card : ℝ)) * C := by rw [hcards]; field_simp

end CompactProbabilityHelpers

section KrylovBogolyubovAndMaximizer

/-- **Krylov--Bogolyubov theorem along abelian Følner sequences**: on a compact metrizable Borel
$\Gamma$-space $Y$, if the empirical averages of a continuous observable $f_0 \in C(Y, \mathbb{R})$
along $\Phi_N +_v y_0$ converge to $c$, there exists a $\Gamma$-invariant Borel probability measure
$\nu$ on $Y$ with $\int_Y f_0\, d\nu = c$. -/
theorem exists_vaddInvariantMeasure_integral_eq_of_tendsto_folnerSumAvg {Γ Y : Type*}
    [AddCommGroup Γ] [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    (y₀ : Y) (f₀ : C(Y, ℝ)) (c : ℝ) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (hlim : Filter.Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ y₀)))
      Filter.atTop (nhds c)) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ VAddInvariantMeasure Γ Y ν ∧ ∫ y, f₀ y ∂ν = c := by
  let νSeq : ℕ → ProbabilityMeasure Y := fun N ↦ empiricalProbMeasure (hΦ.nonempty N) y₀
  obtain ⟨νStar, -, hcl⟩ :=
    (isCompact_univ_probabilityMeasure Y).exists_mapClusterPt (f := atTop) (u := νSeq)
      (Filter.tendsto_principal.mpr (Eventually.of_forall fun _ ↦ Set.mem_univ _))
  have hint_shift : ∀ (γ₀ : Γ) (f : C(Y, ℝ)),
      ∫ y, f (γ₀ +ᵥ y) ∂(νStar : Measure Y) = ∫ y, f y ∂(νStar : Measure Y) := fun γ₀ f ↦ by
    let fShift : C(Y, ℝ) := ⟨fun y ↦ f (γ₀ +ᵥ y), f.continuous.comp (continuous_const_vadd γ₀)⟩
    let evalDiff : ProbabilityMeasure Y → ℝ :=
      fun σ ↦ ∫ y, fShift y ∂(σ : Measure Y) - ∫ y, f y ∂(σ : Measure Y)
    have hcont : Continuous evalDiff :=
      (ProbabilityMeasure.continuous_integral_of_compactSpace fShift).sub
        (ProbabilityMeasure.continuous_integral_of_compactSpace f)
    have hcl_diff : MapClusterPt (evalDiff νStar) atTop (evalDiff ∘ νSeq) :=
      hcl.continuousAt_comp hcont.continuousAt
    have hlim_zero : Tendsto (evalDiff ∘ νSeq) atTop (𝓝 0) := by
      have hrhs : Tendsto
          (fun N ↦ 2 * (1 - (((Φ N : Set Γ) ∩ ((γ₀ + ·) '' (Φ N : Set Γ))).ncard : ℝ) /
            ((Φ N).card : ℝ)) * ‖f‖) atTop (𝓝 0) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
          (hΦ.tendsto_inter_div γ₀)).const_mul 2).mul_const ‖f‖
      refine squeeze_zero_norm (fun N ↦ ?_) hrhs
      rw [Real.norm_eq_abs]
      change |∫ y, fShift y ∂(νSeq N : Measure Y) - ∫ y, f y ∂(νSeq N : Measure Y)| ≤ _
      rw [integral_empiricalProbMeasure, integral_empiricalProbMeasure]
      have hrewrite : (fun γ ↦ fShift (γ +ᵥ y₀)) = fun γ ↦ f ((γ₀ + γ) +ᵥ y₀) :=
        funext fun γ ↦ by simp [fShift, add_vadd]
      rw [hrewrite]
      exact abs_folnerSumAvg_shift_sub_le (Φ N) (hΦ.nonempty N) γ₀ fun γ ↦ by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (γ +ᵥ y₀)
    exact sub_eq_zero.mp (eq_of_mapClusterPt_and_tendsto hcl_diff hlim_zero)
  have hinv : VAddInvariantMeasure Γ Y (νStar : Measure Y) := ⟨fun γ₀ s hs ↦ by
    have hmap : (νStar : Measure Y).map (γ₀ +ᵥ ·) = (νStar : Measure Y) := by
      have : IsFiniteMeasure ((νStar : Measure Y).map (γ₀ +ᵥ ·)) :=
        Measure.isFiniteMeasure_map (νStar : Measure Y) (γ₀ +ᵥ ·)
      refine measure_eq_of_forall_integral_continuousMap_eq fun f ↦ ?_
      rw [integral_map (continuous_const_vadd γ₀).aemeasurable f.continuous.aestronglyMeasurable]
      exact hint_shift γ₀ f
    rw [← Measure.map_apply (continuous_const_vadd γ₀).measurable hs, hmap]⟩
  let evalF₀ : ProbabilityMeasure Y → ℝ := fun σ ↦ ∫ y, f₀ y ∂(σ : Measure Y)
  have hcl_f₀ : MapClusterPt (evalF₀ νStar) atTop (evalF₀ ∘ νSeq) :=
    hcl.continuousAt_comp (ProbabilityMeasure.continuous_integral_of_compactSpace f₀).continuousAt
  have hlim_f₀ : Tendsto (evalF₀ ∘ νSeq) atTop (𝓝 c) :=
    hlim.congr fun N ↦ (integral_empiricalProbMeasure (hΦ.nonempty N) y₀ f₀).symm
  exact ⟨(νStar : Measure Y), νStar.prop, hinv, eq_of_mapClusterPt_and_tendsto hcl_f₀ hlim_f₀⟩

private noncomputable def nextMaxFace {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : C(Y, ℝ)) (C : {S : Set (ProbabilityMeasure Y) // IsCompact S ∧ S.Nonempty}) :
    {S : Set (ProbabilityMeasure Y) // IsCompact S ∧ S.Nonempty} :=
  let φ : ProbabilityMeasure Y → ℝ := fun σ ↦ ∫ y, g y ∂(σ : Measure Y)
  have hφ_cont : Continuous φ := ProbabilityMeasure.continuous_integral_of_compactSpace g
  let σMax := (C.property.1.exists_isMaxOn C.property.2 hφ_cont.continuousOn).choose
  have hσMax := (C.property.1.exists_isMaxOn C.property.2 hφ_cont.continuousOn).choose_spec
  have hcl : IsClosed {σ ∈ C.val | φ σ = φ σMax} :=
    C.property.1.isClosed.inter (isClosed_eq hφ_cont continuous_const)
  ⟨{σ ∈ C.val | φ σ = φ σMax}, C.property.1.of_isClosed_subset hcl fun _ h ↦ h.1,
    ⟨σMax, hσMax.1, rfl⟩⟩

private lemma nextMaxFace_subset {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : C(Y, ℝ)) (C : {S : Set (ProbabilityMeasure Y) // IsCompact S ∧ S.Nonempty}) :
    (nextMaxFace g C).val ⊆ C.val := fun _ h ↦ h.1

private lemma nextMaxFace_le_of_mem {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : C(Y, ℝ)) (C : {S : Set (ProbabilityMeasure Y) // IsCompact S ∧ S.Nonempty})
    {σ τ : ProbabilityMeasure Y} (hσ : σ ∈ (nextMaxFace g C).val) (hτ : τ ∈ C.val) :
    ∫ y, g y ∂(τ : Measure Y) ≤ ∫ y, g y ∂(σ : Measure Y) := by
  let φ : ProbabilityMeasure Y → ℝ := fun ρ ↦ ∫ y, g y ∂(ρ : Measure Y)
  have hφ_cont : Continuous φ := ProbabilityMeasure.continuous_integral_of_compactSpace g
  exact ((C.property.1.exists_isMaxOn C.property.2 hφ_cont.continuousOn).choose_spec.2
    hτ).trans_eq hσ.2.symm

private lemma nextMaxFace_extreme {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : C(Y, ℝ)) (C : {S : Set (ProbabilityMeasure Y) // IsCompact S ∧ S.Nonempty})
    {σ τ₁ τ₂ : ProbabilityMeasure Y} {t : ℝ≥0∞} (hσ : σ ∈ (nextMaxFace g C).val)
    (hτ₁ : τ₁ ∈ C.val) (hτ₂ : τ₂ ∈ C.val) (ht : t ∈ Set.Ioo (0 : ℝ≥0∞) 1)
    (hcomb : (σ : Measure Y) = t • (τ₁ : Measure Y) + (1 - t) • (τ₂ : Measure Y)) :
    τ₁ ∈ (nextMaxFace g C).val ∧ τ₂ ∈ (nextMaxFace g C).val := by
  have ht_top : t ≠ ⊤ := ht.2.ne_top
  have h1t_lt : 1 - t < ⊤ := tsub_le_self.trans_lt ENNReal.one_lt_top
  have hr_pos : 0 < t.toReal := ENNReal.toReal_pos ht.1.ne' ht_top
  have h1r_pos : 0 < (1 - t).toReal := ENNReal.toReal_pos (tsub_pos_of_lt ht.2).ne' h1t_lt.ne
  have hr_sum : t.toReal + (1 - t).toReal = 1 := by
    rw [← ENNReal.toReal_add ht_top h1t_lt.ne, add_tsub_cancel_of_le ht.2.le, ENNReal.toReal_one]
  have hfin₁ : IsFiniteMeasure (t • (τ₁ : Measure Y)) := ⟨by simp [ht_top.lt_top]⟩
  have hfin₂ : IsFiniteMeasure ((1 - t) • (τ₂ : Measure Y)) := ⟨by simp [h1t_lt]⟩
  have hlin : ∫ y, g y ∂(σ : Measure Y) =
      t.toReal * (∫ y, g y ∂(τ₁ : Measure Y)) + (1 - t).toReal * (∫ y, g y ∂(τ₂ : Measure Y)) := by
    rw [hcomb, integral_add_measure (integrable_continuousMap g _) (integrable_continuousMap g _),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  have hle₁ := nextMaxFace_le_of_mem g C hσ hτ₁
  have hle₂ := nextMaxFace_le_of_mem g C hσ hτ₂
  have hsum_σ : t.toReal * (∫ y, g y ∂(σ : Measure Y)) +
      (1 - t).toReal * (∫ y, g y ∂(σ : Measure Y)) = ∫ y, g y ∂(σ : Measure Y) := by
    rw [← add_mul, hr_sum, one_mul]
  have heq₁ : ∫ y, g y ∂(τ₁ : Measure Y) = ∫ y, g y ∂(σ : Measure Y) := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₁ hne) hr_pos,
      mul_le_mul_of_nonneg_left hle₂ h1r_pos.le]
  have heq₂ : ∫ y, g y ∂(τ₂ : Measure Y) = ∫ y, g y ∂(σ : Measure Y) := by
    by_contra hne
    linarith [mul_le_mul_of_nonneg_left hle₁ hr_pos.le,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne hle₂ hne) h1r_pos]
  exact ⟨⟨hτ₁, heq₁.trans hσ.2⟩, ⟨hτ₂, heq₂.trans hσ.2⟩⟩

/-- **Ergodic observable-maximizing probability measure**: on a compact metrizable Borel space $Y$
with a continuous action of $\Gamma$, if $\nu_0$ is a $\Gamma$-invariant Borel probability measure
and $f_0 \in C(Y, \mathbb{R})$, there exists an ergodic $\Gamma$-invariant Borel probability
measure $\mu$ on $Y$ satisfying $\int_Y f_0\, d\nu_0 \le \int_Y f_0\, d\mu$. -/
theorem exists_ergodicVAdd_integral_ge {Γ Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [VAdd Γ Y] [ContinuousConstVAdd Γ Y] (ν₀ : Measure Y) [IsProbabilityMeasure ν₀]
    [VAddInvariantMeasure Γ Y ν₀] (f₀ : C(Y, ℝ)) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ ErgodicVAdd Γ Y μ ∧
      ∫ y, f₀ y ∂ν₀ ≤ ∫ y, f₀ y ∂μ := by
  let Fshift (γ : Γ) (F : C(Y, ℝ)) : C(Y, ℝ) :=
    ⟨fun z ↦ F (γ +ᵥ z), F.continuous.comp (continuous_const_vadd γ)⟩
  let InvProb : Set (ProbabilityMeasure Y) :=
    {σ | ∀ (γ : Γ) (F : C(Y, ℝ)), ∫ y, F (γ +ᵥ y) ∂(σ : Measure Y) = ∫ y, F y ∂(σ : Measure Y)}
  have hInv_closed : IsClosed InvProb := by
    have hset : InvProb = ⋂ (γ : Γ) (F : C(Y, ℝ)),
        {σ : ProbabilityMeasure Y |
          ∫ y, Fshift γ F y ∂(σ : Measure Y) = ∫ y, F y ∂(σ : Measure Y)} := by
      ext σ; simp [InvProb, Fshift]
    rw [hset]
    exact isClosed_iInter fun γ ↦ isClosed_iInter fun F ↦ isClosed_eq
      (ProbabilityMeasure.continuous_integral_of_compactSpace (Fshift γ F))
      (ProbabilityMeasure.continuous_integral_of_compactSpace F)
  have hInv_comp : IsCompact InvProb :=
    (isCompact_univ_probabilityMeasure Y).of_isClosed_subset hInv_closed fun _ _ ↦ Set.mem_univ _
  let σ₀ : ProbabilityMeasure Y := ⟨ν₀, inferInstance⟩
  have hσ₀ : σ₀ ∈ InvProb := fun γ F ↦ by
    change ∫ y, F (γ +ᵥ y) ∂ν₀ = ∫ y, F y ∂ν₀
    rw [← integral_map (continuous_const_vadd γ).aemeasurable F.continuous.aestronglyMeasurable,
      (measurePreserving_vadd γ ν₀).map_eq]
  let D : ℕ → C(Y, ℝ) := TopologicalSpace.denseSeq C(Y, ℝ)
  have hD_dense : DenseRange D := TopologicalSpace.denseRange_denseSeq C(Y, ℝ)
  let G : ℕ → C(Y, ℝ) := fun m ↦ Nat.casesOn m f₀ D
  let K₀ : {S : Set (ProbabilityMeasure Y) // IsCompact S ∧ S.Nonempty} :=
    ⟨InvProb, hInv_comp, ⟨σ₀, hσ₀⟩⟩
  let K : ℕ → {S : Set (ProbabilityMeasure Y) // IsCompact S ∧ S.Nonempty} :=
    fun m ↦ Nat.rec K₀ (fun n prev ↦ nextMaxFace (G n) prev) m
  obtain ⟨μStar, hμStar⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m ↦ (K m).val) (fun m ↦ nextMaxFace_subset (G m) (K m)) (fun m ↦ (K m).property.2)
    (K 0).property.1 (fun m ↦ (K m).property.1.isClosed)
  have hmem : ∀ m : ℕ, μStar ∈ (K m).val := Set.mem_iInter.mp hμStar
  have hge : ∫ y, f₀ y ∂ν₀ ≤ ∫ y, f₀ y ∂(μStar : Measure Y) :=
    nextMaxFace_le_of_mem f₀ K₀ (hmem 1) hσ₀
  have hmp_of_mem : ∀ {σ : ProbabilityMeasure Y}, σ ∈ InvProb →
      IsFamilyMeasurePreserving (fun (γ : Γ) (y : Y) ↦ γ +ᵥ y) (σ : Measure Y) :=
    fun {σ} hσ γ ↦ ⟨(continuous_const_vadd γ).measurable, by
      have : IsFiniteMeasure ((σ : Measure Y).map (γ +ᵥ ·)) :=
        Measure.isFiniteMeasure_map (σ : Measure Y) (γ +ᵥ ·)
      refine measure_eq_of_forall_integral_continuousMap_eq fun F ↦ ?_
      rw [integral_map (continuous_const_vadd γ).aemeasurable F.continuous.aestronglyMeasurable]
      exact hσ γ F⟩
  have herg_fam : IsFamilyErgodic (fun (γ : Γ) (y : Y) ↦ γ +ᵥ y) (μStar : Measure Y) := by
    rw [isFamilyErgodic_iff_extreme_convex (hmp_of_mem (hmem 0))]
    intro m₁ m₂ t hm₁ hm₂ hmp₁ hmp₂ ht hcomb
    let τ₁ : ProbabilityMeasure Y := ⟨m₁, hm₁⟩
    let τ₂ : ProbabilityMeasure Y := ⟨m₂, hm₂⟩
    have hτ₁_0 : τ₁ ∈ (K 0).val := fun γ F ↦ by
      change ∫ y, F (γ +ᵥ y) ∂m₁ = ∫ y, F y ∂m₁
      have hmap : m₁.map (γ +ᵥ ·) = m₁ := (hmp₁ γ).map_eq
      rw [← integral_map (continuous_const_vadd γ).aemeasurable F.continuous.aestronglyMeasurable,
        hmap]
    have hτ₂_0 : τ₂ ∈ (K 0).val := fun γ F ↦ by
      change ∫ y, F (γ +ᵥ y) ∂m₂ = ∫ y, F y ∂m₂
      have hmap : m₂.map (γ +ᵥ ·) = m₂ := (hmp₂ γ).map_eq
      rw [← integral_map (continuous_const_vadd γ).aemeasurable F.continuous.aestronglyMeasurable,
        hmap]
    have hboth : ∀ m : ℕ, τ₁ ∈ (K m).val ∧ τ₂ ∈ (K m).val := fun m ↦ by
      induction m with
      | zero => exact ⟨hτ₁_0, hτ₂_0⟩
      | succ m ih => exact nextMaxFace_extreme (G m) (K m) (hmem (m + 1)) ih.1 ih.2 ht hcomb
    have heq_D : ∀ k : ℕ, ∫ y, D k y ∂m₁ = ∫ y, D k y ∂(μStar : Measure Y) := fun k ↦
      ((hboth (k + 2)).1).2.trans (hmem (k + 2)).2.symm
    refine measure_eq_of_forall_integral_continuousMap_eq fun F ↦
      eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hD_dense F (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hk
    have h1 := abs_le.mp ((abs_integral_sub_le_norm F (D k) m₁).trans hk.le)
    have h2 := abs_le.mp ((abs_integral_sub_le_norm F (D k) (μStar : Measure Y)).trans hk.le)
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [heq_D k], by linarith [heq_D k]⟩
  exact ⟨(μStar : Measure Y), μStar.prop, isFamilyErgodic_vadd_iff.mp herg_fam, hge⟩

end KrylovBogolyubovAndMaximizer

/-! ### 3. Generic-point Følner splicing along orbit closures -/

section FolnerSplicing

private lemma folnerSumAvg_map_addRight {Γ E : Type*} [AddCommGroup Γ] [AddCommMonoid E]
    [Module ℝ E] (F : Finset Γ) (τ : Γ) (f : Γ → E) :
    folnerSumAvg (F.map (Equiv.addRight τ).toEmbedding) f =
      folnerSumAvg F (fun γ ↦ f (γ + τ)) := by
  rw [folnerSumAvg_def, folnerSumAvg_def, Finset.card_map, Finset.sum_map]; rfl

/-- **Generic-point Følner splicing**: on a compact metrizable Borel $\Gamma$-space $X$, if $x_0$
is generic for a probability measure $\mu$ along a Følner sequence $\Phi'$ and $x_0$ lies in the
orbit closure $\overline{\Gamma +_v a}$, then there exists a Følner sequence $\Psi$ in $\Gamma$
(obtained by right-translating a subsequence of $\Phi'$) along which $a$ is generic for $\mu$. -/
theorem exists_isFolnerSeq_isFolnerGeneric_of_mem_closure_orbit {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Φ' : ℕ → Finset Γ}
    (hΦ' : AddCommGroup.IsFolnerSeq Φ') {x₀ a : X} (hx₀ : IsFolnerGeneric μ Φ' x₀)
    (hcl : x₀ ∈ closure (Set.range fun γ : Γ ↦ γ +ᵥ a)) :
    ∃ Ψ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ a := by
  let Hseq : ℕ → C(X, ℝ) := TopologicalSpace.denseSeq C(X, ℝ)
  have hH_dense : DenseRange Hseq := TopologicalSpace.denseRange_denseSeq C(X, ℝ)
  have hex_N : ∀ (k M : ℕ), ∃ n ≥ M, ∀ j ≤ k,
      |folnerSumAvg (Φ' n) (fun γ ↦ Hseq j (γ +ᵥ x₀)) - ∫ x, Hseq j x ∂μ| <
        1 / (2 * ((k : ℝ) + 1)) := fun k M ↦ by
    have hpos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have hev : ∀ j ∈ Finset.Iic k, ∀ᶠ n in atTop,
        |folnerSumAvg (Φ' n) (fun γ ↦ Hseq j (γ +ᵥ x₀)) - ∫ x, Hseq j x ∂μ| <
          1 / (2 * ((k : ℝ) + 1)) := fun j _ ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hx₀ (Hseq j)) _ hpos
    obtain ⟨n, hnM, hnj⟩ :=
      ((eventually_ge_atTop M).and ((Filter.eventually_all_finset (Finset.Iic k)).mpr hev)).exists
    exact ⟨n, hnM, fun j hj ↦ hnj j (Finset.mem_Iic.mpr hj)⟩
  let N : ℕ → ℕ := fun k ↦
    Nat.rec (hex_N 0 0).choose (fun m prev ↦ (hex_N (m + 1) (prev + 1)).choose) k
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
    (hex_N (m + 1) (N m + 1)).choose_spec.1
  have hN_approx : ∀ (k j : ℕ), j ≤ k →
      |folnerSumAvg (Φ' (N k)) (fun γ ↦ Hseq j (γ +ᵥ x₀)) - ∫ x, Hseq j x ∂μ| <
        1 / (2 * ((k : ℝ) + 1)) := fun k ↦ by
    cases k with
    | zero => exact (hex_N 0 0).choose_spec.2
    | succ m => exact (hex_N (m + 1) (N m + 1)).choose_spec.2
  have hex_τ : ∀ k : ℕ, ∃ τ : Γ, ∀ γ ∈ Φ' (N k), ∀ j ≤ k,
      |Hseq j (γ +ᵥ (τ +ᵥ a)) - Hseq j (γ +ᵥ x₀)| < 1 / (2 * ((k : ℝ) + 1)) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    let U : Set X := ⋂ γ ∈ Φ' (N k), ⋂ j ∈ Finset.Iic k,
      {x : X | |Hseq j (γ +ᵥ x) - Hseq j (γ +ᵥ x₀)| < 1 / (2 * ((k : ℝ) + 1))}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun γ _ ↦ isOpen_biInter_finset fun j _ ↦
        isOpen_lt (continuous_abs.comp
          (((Hseq j).continuous.comp (continuous_const_vadd γ)).sub continuous_const))
          continuous_const
    have hx₀_U : x₀ ∈ U := by
      simp only [U, Set.mem_iInter, Finset.mem_Iic, Set.mem_ofPred_eq, sub_self, abs_zero]
      exact fun _ _ _ _ ↦ hpos
    obtain ⟨_, hxU, τ, rfl⟩ := mem_closure_iff.mp hcl U hU_open hx₀_U
    exact ⟨τ, fun γ hγ j hj ↦
      Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hxU γ hγ) j (Finset.mem_Iic.mpr hj)⟩
  choose τ hτ using hex_τ
  let Ψ : ℕ → Finset Γ := fun k ↦ (Φ' (N k)).map (Equiv.addRight (τ k)).toEmbedding
  refine ⟨Ψ, (hΦ'.comp hN_mono).map_addRight τ, fun H ↦ ?_⟩
  have hHseq_lim : ∀ j : ℕ,
      Tendsto (fun k ↦ folnerSumAvg (Ψ k) (fun δ ↦ Hseq j (δ +ᵥ a)))
        atTop (𝓝 (∫ x, Hseq j x ∂μ)) := fun j ↦ by
    have hrhs : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [Real.norm_eq_abs]
    have hshift : folnerSumAvg (Ψ k) (fun δ ↦ Hseq j (δ +ᵥ a)) =
        folnerSumAvg (Φ' (N k)) (fun γ ↦ Hseq j (γ +ᵥ (τ k +ᵥ a))) := by
      rw [folnerSumAvg_map_addRight]
      exact folnerSumAvg_congr fun γ _ ↦ by rw [add_vadd]
    rw [hshift]
    have hdiff1 : |folnerSumAvg (Φ' (N k)) (fun γ ↦ Hseq j (γ +ᵥ (τ k +ᵥ a))) -
        folnerSumAvg (Φ' (N k)) (fun γ ↦ Hseq j (γ +ᵥ x₀))| ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      rw [← folnerSumAvg_sub, ← Real.norm_eq_abs]
      refine norm_folnerSumAvg_le_of_le (by positivity) fun γ hγ ↦ ?_
      rw [Real.norm_eq_abs]; exact (hτ k γ hγ j hk).le
    have hdiff2 := (hN_approx k j hk).le
    have htri := abs_sub_le (folnerSumAvg (Φ' (N k)) (fun γ ↦ Hseq j (γ +ᵥ (τ k +ᵥ a))))
      (folnerSumAvg (Φ' (N k)) (fun γ ↦ Hseq j (γ +ᵥ x₀))) (∫ x, Hseq j x ∂μ)
    have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hhalf : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    linarith
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hH_dense H (ε / 3) (by positivity)
  rw [dist_eq_norm] at hj
  have hint_diff : |∫ x, H x ∂μ - ∫ x, Hseq j x ∂μ| ≤ ε / 3 :=
    (abs_integral_sub_le_norm H (Hseq j) μ).trans hj.le
  filter_upwards [Metric.tendsto_nhds.mp (hHseq_lim j) (ε / 3) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have havg_diff : |folnerSumAvg (Ψ k) (fun δ ↦ H (δ +ᵥ a)) -
      folnerSumAvg (Ψ k) (fun δ ↦ Hseq j (δ +ᵥ a))| ≤ ε / 3 := by
    rw [← folnerSumAvg_sub, ← Real.norm_eq_abs]
    refine norm_folnerSumAvg_le_of_le (by positivity) fun δ _ ↦ ?_
    simpa [Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm (H - Hseq j) (δ +ᵥ a)).trans hj.le
  have htri1 := abs_sub_le (folnerSumAvg (Ψ k) (fun δ ↦ H (δ +ᵥ a)))
    (folnerSumAvg (Ψ k) (fun δ ↦ Hseq j (δ +ᵥ a))) (∫ x, H x ∂μ)
  have htri2 := abs_sub_le (folnerSumAvg (Ψ k) (fun δ ↦ Hseq j (δ +ᵥ a)))
    (∫ x, Hseq j x ∂μ) (∫ x, H x ∂μ)
  rw [abs_sub_comm (∫ x, H x ∂μ) (∫ x, Hseq j x ∂μ)] at hint_diff
  linarith

end FolnerSplicing

/-! ### 4. Ergodic Furstenberg correspondence and return-time applications -/

section Correspondence

/-- **Topological ergodic Furstenberg correspondence with generic-point splicing**: on any compact
metrizable Borel $\Gamma$-space $X$, if $E \subseteq X$ is clopen, $a \in X$, and the relative
densities of $\{\gamma \in \Gamma \mid \gamma +_v a \in E\}$ along a Følner sequence $\Phi$
converge to $c$, there exist an ergodic $\Gamma$-invariant Borel probability measure $\mu$ on $X$
and a Følner sequence $\Psi$ such that $\mu(E) \ge c$ and $a$ is generic for $\mu$ along $\Psi$. -/
theorem exists_ergodicVAdd_isFolnerGeneric_of_isClopen {Γ X : Type*} [AddCommGroup Γ]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction Γ X] [ContinuousConstVAdd Γ X]
    {E : Set X} (hE : IsClopen E) (a : X) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    {c : ℝ}
    (hlim : Filter.Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Φ N) {γ : Γ | γ +ᵥ a ∈ E})
      Filter.atTop (nhds c)) :
    ∃ (μ : Measure X) (Ψ : ℕ → Finset Γ),
      IsProbabilityMeasure μ ∧ ErgodicVAdd Γ X μ ∧ ENNReal.ofReal c ≤ μ E ∧
        AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ a := by
  let Yset : Set X := closure (Set.range fun γ : Γ ↦ γ +ᵥ a)
  have hY_comp : CompactSpace Yset := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hY_maps : ∀ γ : Γ, MapsTo (γ +ᵥ ·) Yset Yset := fun γ ↦ by
    refine MapsTo.closure ?_ (continuous_const_vadd γ)
    rintro _ ⟨δ, rfl⟩; exact ⟨γ + δ, add_vadd γ δ a⟩
  let actY : AddAction Γ Yset :=
    { vadd := fun γ y ↦ ⟨γ +ᵥ y.val, hY_maps γ y.property⟩
      zero_vadd := fun y ↦ Subtype.ext (zero_vadd Γ y.val)
      add_vadd := fun γ₁ γ₂ y ↦ Subtype.ext (add_vadd γ₁ γ₂ y.val) }
  have hcontY : ContinuousConstVAdd Γ Yset :=
    ⟨fun γ ↦ ((continuous_const_vadd γ).comp continuous_subtypeVal).subtype_mk fun y ↦
      hY_maps γ y.property⟩
  let y₀ : Yset := ⟨a, subset_closure ⟨0, zero_vadd Γ a⟩⟩
  let EY : Set Yset := Subtype.val ⁻¹' E
  have hEY : IsClopen EY := hE.preimage continuous_subtypeVal
  let indE : C(Yset, ℝ) := ⟨EY.indicator fun _ ↦ (1 : ℝ), continuous_indicator_one_of_isClopen hEY⟩
  have hlim_Y : Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ indE (γ +ᵥ y₀))) atTop (𝓝 c) := by
    refine hlim.congr fun N ↦ ?_
    rw [← folnerSumAvg_indicator_one]
    refine folnerSumAvg_congr fun γ _ ↦ ?_
    change ({γ : Γ | γ +ᵥ a ∈ E}).indicator (fun _ ↦ (1 : ℝ)) γ =
      EY.indicator (fun _ ↦ (1 : ℝ)) ⟨γ +ᵥ a, _⟩
    by_cases hγ : γ +ᵥ a ∈ E <;> simp [EY, hγ]
  obtain ⟨νStar, hν_prob, hν_inv, hν_int⟩ :=
    exists_vaddInvariantMeasure_integral_eq_of_tendsto_folnerSumAvg y₀ indE c hΦ hlim_Y
  obtain ⟨μY, hμY_prob, hμY_erg, hμY_ge⟩ :=
    exists_ergodicVAdd_integral_ge (Γ := Γ) νStar indE
  have hint_indE : ∫ y, indE y ∂μY = (μY EY).toReal := by
    change ∫ y, EY.indicator (fun _ ↦ (1 : ℝ)) y ∂μY = _
    rw [integral_indicator_const (1 : ℝ) hEY.isOpen.measurableSet, Measure.real, smul_eq_mul,
      mul_one]
  have hμY_EY : ENNReal.ofReal c ≤ μY EY :=
    (ENNReal.ofReal_le_ofReal ((hν_int ▸ hμY_ge).trans_eq hint_indE)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top μY EY))
  obtain ⟨φ, hφ_mono, hae_gen⟩ := exists_subseq_ae_isFolnerGeneric μY hΦ
  obtain ⟨yStar, hyStar_gen⟩ := hae_gen.exists
  let π : C(Yset, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let μ : Measure X := μY.map π
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff π.continuous.aemeasurable).mpr hμY_prob
  have hμ_erg : ErgodicVAdd Γ X μ := ErgodicVAdd.map π.continuous.measurable fun _ _ ↦ rfl
  have hμ_E : ENNReal.ofReal c ≤ μ E :=
    (Measure.map_apply π.continuous.measurable hE.isOpen.measurableSet : μ E = μY EY) ▸ hμY_EY
  obtain ⟨Ψ, hΨ_fol, ha_gen⟩ := exists_isFolnerSeq_isFolnerGeneric_of_mem_closure_orbit
    (hΦ.comp hφ_mono) (hyStar_gen.map π fun _ ↦ rfl) yStar.property
  exact ⟨μ, Ψ, hμ_prob, hμ_erg, hμ_E, hΨ_fol, ha_gen⟩

/-- **Ergodic Furstenberg correspondence principle with generic-point splicing**: for any countable
abelian group $\Gamma$ in `Type u`, any subset $A \subseteq \Gamma$, and any discrete Følner
sequence $\Phi$ along which the relative densities $d_{\Phi_N}(A)$ converge to $c$, there exist a
compact metric Borel $\Gamma$-space $X : \mathrm{Type}\, u$, an ergodic $\Gamma$-invariant Borel
probability measure $\mu$ on $X$, a clopen set $E \subseteq X$ with $\mu(E) \ge c$, a Følner
sequence $\Psi$ in $\Gamma$, and a point $a \in X$ generic for $\mu$ along $\Psi$ such that
$A = \{\gamma \in \Gamma \mid \gamma +_v a \in E\}$. -/
theorem exists_ergodic_clopen_generic_correspondence (Γ : Type u) [AddCommGroup Γ] [Countable Γ]
    (A : Set Γ) (Φ : ℕ → Finset Γ) (c : ℝ) (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (hlim : Filter.Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Φ N) A) Filter.atTop (nhds c)) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction Γ X) (_ : ContinuousConstVAdd Γ X)
      (μ : Measure X) (E : Set X) (Ψ : ℕ → Finset Γ) (a : X),
      IsProbabilityMeasure μ ∧ ErgodicVAdd Γ X μ ∧ IsClopen E ∧ ENNReal.ofReal c ≤ μ E ∧
        AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ a ∧ A = {γ : Γ | γ +ᵥ a ∈ E} := by
  let X := Dynamics.BooleanShiftSpace Γ
  let E : Set X := Dynamics.BooleanShiftSpace.originCylinder Γ
  let a : X := Dynamics.BooleanShiftSpace.ofSet A
  have hE : IsClopen E := Dynamics.BooleanShiftSpace.isClopen_originCylinder
  have hA : {γ : Γ | γ +ᵥ a ∈ E} = A :=
    Dynamics.BooleanShiftSpace.setOf_vadd_ofSet_mem_originCylinder A
  obtain ⟨μ, Ψ, hprob, herg, hμE, hΨ, hgen⟩ :=
    exists_ergodicVAdd_isFolnerGeneric_of_isClopen hE a hΦ (hA.symm ▸ hlim)
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, μ, E, Ψ, a, hprob, herg, hE, hμE, hΨ, hgen, hA.symm⟩

/-- **Upper-Banach-density ergodic Furstenberg correspondence**: if $A \subseteq \Gamma$ has
strictly positive upper Banach density $d^*(A) > 0$ in a countable abelian group $\Gamma$, there
exist an ergodic compact metric Borel $\Gamma$-system $(X, \mu)$, a clopen set $E \subseteq X$ with
$\mu(E) > 0$, a Følner sequence $\Psi$, and a point $a \in X$ generic for $\mu$ along $\Psi$ such
that $A = \{\gamma \in \Gamma \mid \gamma +_v a \in E\}$. -/
theorem exists_ergodic_clopen_generic_correspondence_of_upperBanachDensity_pos (Γ : Type u)
    [AddCommGroup Γ] [Countable Γ] {A : Set Γ} (hA : 0 < AddCommGroup.upperBanachDensity A) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : AddAction Γ X) (_ : ContinuousConstVAdd Γ X)
      (μ : Measure X) (E : Set X) (Ψ : ℕ → Finset Γ) (a : X),
      IsProbabilityMeasure μ ∧ ErgodicVAdd Γ X μ ∧ IsClopen E ∧ 0 < μ E ∧
        AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ a ∧ A = {γ : Γ | γ +ᵥ a ∈ E} := by
  obtain ⟨Φ, c, hΦ, hc_pos, hlim⟩ := AddCommGroup.exists_isFolnerSeq_tendsto_folnerRelDensity hA
  obtain ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, hμE, hΨ, hgen, hA_eq⟩ :=
    exists_ergodic_clopen_generic_correspondence Γ A Φ c hΦ hlim
  exact ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE,
    (ENNReal.ofReal_pos.mpr hc_pos).trans_le hμE, hΨ, hgen, hA_eq⟩

/-- Along any sequence $\Psi$ for which $a \in X$ is generic for $\mu$, the relative density of the
return-time set $\{\gamma \in \Gamma \mid \gamma +_v a \in K\}$ of every clopen set $K \subseteq X$
converges to $\mu.\mathrm{real}(K)$. -/
theorem IsFolnerGeneric.tendsto_folnerRelDensity_isClopen {Γ X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [VAdd Γ X] {μ : Measure X} {Ψ : ℕ → Finset Γ}
    {a : X} (ha : IsFolnerGeneric μ Ψ a) {K : Set X} (hK : IsClopen K) :
    Filter.Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Ψ N) {γ : Γ | γ +ᵥ a ∈ K})
      Filter.atTop (nhds (μ.real K)) := by
  let indK : C(X, ℝ) := ⟨K.indicator fun _ ↦ (1 : ℝ), continuous_indicator_one_of_isClopen hK⟩
  have hint : ∫ x, indK x ∂μ = μ.real K := by
    change ∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real K
    rw [integral_indicator_const (1 : ℝ) hK.isOpen.measurableSet, smul_eq_mul, mul_one]
  refine (hint ▸ ha indK).congr fun N ↦ ?_
  rw [← folnerSumAvg_indicator_one]
  refine folnerSumAvg_congr fun γ _ ↦ ?_
  by_cases hγ : γ +ᵥ a ∈ K <;> simp [indK, hγ]

/-- **Nontrivial correspondence witness on $\mathbb{Z}$**: applying the ergodic correspondence
principle to the even subgroup $2\mathbb{Z} \subseteq \mathbb{Z}$ produces a genuinely
`[Nontrivial]` compact metric Borel $\mathbb{Z}$-system $(X, \mu)$ with clopen $E \subseteq X$
satisfying $\mu.\mathrm{real}(E) = 1 / 2$ and a generic point $a \in X$ encoding
$2\mathbb{Z} = \{n \in \mathbb{Z} \mid n +_v a \in E\}$. -/
theorem exists_nontrivial_ergodic_clopen_generic_correspondence_int :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : AddAction ℤ X) (_ : ContinuousConstVAdd ℤ X)
      (μ : Measure X) (E : Set X) (Ψ : ℕ → Finset ℤ) (a : X),
      IsProbabilityMeasure μ ∧ ErgodicVAdd ℤ X μ ∧ IsClopen E ∧ μ.real E = 1 / 2 ∧
        AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric μ Ψ a ∧
        (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) = {n : ℤ | n +ᵥ a ∈ E} := by
  let H : AddSubgroup ℤ := AddSubgroup.zmultiples 2
  have hH_idx : H.index = 2 := Int.index_zmultiples 2
  have hH_fin : H.FiniteIndex := ⟨by omega⟩
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq ℤ
  have hcoset : ((0 : ℤ) + ·) '' (H : Set ℤ) = (H : Set ℤ) := by ext n; simp
  have hlim : Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Φ N) (H : Set ℤ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have ht := hΦ.tendsto_folnerRelDensity_coset H 0
    rwa [hcoset, hH_idx, Nat.cast_ofNat] at ht
  obtain ⟨X, mX, cX, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, -, hΨ, hgen, hA_eq⟩ :=
    exists_ergodic_clopen_generic_correspondence ℤ (H : Set ℤ) Φ (1 / 2) hΦ hlim
  have h0_mem : (0 : ℤ) +ᵥ a ∈ E := by
    have h0H : (0 : ℤ) ∈ (H : Set ℤ) := H.zero_mem
    rwa [hA_eq] at h0H
  have h1_notMem : (1 : ℤ) +ᵥ a ∉ E := by
    intro h1E
    have h1H : (1 : ℤ) ∈ (H : Set ℤ) := by rwa [hA_eq]
    obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.mp (SetLike.mem_coe.mp h1H)
    omega
  have hnt : Nontrivial X := ⟨⟨(0 : ℤ) +ᵥ a, (1 : ℤ) +ᵥ a, fun heq ↦ h1_notMem (heq ▸ h0_mem)⟩⟩
  have hlim_Ψ_1 : Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Ψ N) {n : ℤ | n +ᵥ a ∈ E})
      atTop (𝓝 (μ.real E)) := hgen.tendsto_folnerRelDensity_isClopen hE
  have hlim_Ψ_2 : Tendsto (fun N ↦ AddCommGroup.folnerRelDensity (Ψ N) {n : ℤ | n +ᵥ a ∈ E})
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have ht := hΨ.tendsto_folnerRelDensity_coset H 0
    rwa [hcoset, hH_idx, Nat.cast_ofNat, hA_eq] at ht
  have hμ_half : μ.real E = 1 / 2 := tendsto_nhds_unique hlim_Ψ_1 hlim_Ψ_2
  exact ⟨X, mX, cX, hnt, msX, bX, aX, cvX, μ, E, Ψ, a, hprob, herg, hE, hμ_half, hΨ, hgen, hA_eq⟩

end Correspondence

end MeasureTheory
