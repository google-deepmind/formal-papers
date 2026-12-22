module

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import PaperLib.MeasureTheory.Geometric.CurveFragment
public import PaperLib.Topology.Hyperspace.Polish
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.MetricSpace.Closeds
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Alberti Representations, Cones, Full-Measure Selection, and Pushforward Stability

This module develops Alberti representations of measures on metric Borel spaces
(`MeasureTheory.AlbertiRepresentation`), directional cones $C(e, \sigma)$, linearly independent
and $\xi$-separated cone families, $\psi$-speed and $\psi$-independent Alberti representations,
Suslin full-measure curve selection (`MeasureTheory.exists_ae_measurable_curveFragment_selection`),
pushforward stability of Alberti representations along Lipschitz maps via Rohlin disintegration
(`MeasureTheory.AlbertiRepresentation.pushforwardMap`), and `[Nontrivial]` witnesses on
$\mathbb{R}$.

## Main declarations

- `MeasureTheory.AlbertiRepresentation`, `MeasureTheory.HasAlbertiRepresentation`,
  `MeasureTheory.CurveFragment.hausdorffMeasure_image_lt_top`,
  `MeasureTheory.AlbertiRepresentation.slice_compl_image_eq_zero`,
  `MeasureTheory.CurveFragment.hausdorffMeasure_inter_image_eq_zero`,
  `MeasureTheory.AlbertiRepresentation.slice_eq_zero_of_preimageParam_null`,
  `MeasureTheory.AlbertiRepresentation.measure_eq_lintegral_of_subset`,
  `MeasureTheory.AlbertiRepresentation.measure_eq_zero_of_ae_slice_eq_zero`,
  `MeasureTheory.AlbertiRepresentation.ae_slice_eq_zero_of_measure_inter_eq_zero`,
  `MeasureTheory.AlbertiRepresentation.restrict`, `MeasureTheory.HasAlbertiRepresentation.inter`,
  `MeasureTheory.HasAlbertiRepresentation.mono`: Alberti representations
  $\mathcal{A} = (\mathbb{P}, \nu)$ of $\mu \llcorner A$ with
  $\nu_\gamma \ll \mathcal{H}^1 \llcorner \mathrm{im}(\gamma)$, Hausdorff nullity and mass
  reconstruction formulas, and Borel restrictions.
- `MeasureTheory.albertiCone`, `MeasureTheory.albertiCone_eq_directionalCone`,
  `MeasureTheory.isClosed_albertiCone`, `MeasureTheory.convex_albertiCone`,
  `MeasureTheory.IsConeCurve`, `MeasureTheory.CurveFragment.InConeDirection`,
  `MeasureTheory.AlbertiRepresentation.InConeDirection`, `MeasureTheory.AreIndependentCones`,
  `MeasureTheory.AreXiSeparatedVectors`, `MeasureTheory.AreXiSeparatedCones`,
  `MeasureTheory.AreXiSeparatedCones.areIndependentCones`,
  `MeasureTheory.AreIndependentAlbertiReps`, `MeasureTheory.CurveFragment.HasSpeed`,
  `MeasureTheory.AlbertiRepresentation.HasSpeed`: directional cones $C(e, \sigma)$, cone-directed
  curves and representations, linear independence and $\xi$-separated cones, and curve speed.
- `MeasureTheory.exists_ae_measurable_curveFragment_selection_of_isClosed`,
  `MeasureTheory.exists_ae_measurable_curveFragment_selection`: Suslin full-measure curve selection
  for Alberti representations via Sainte-Beuve–Aumann uniformization.
- `MeasureTheory.AlbertiRepresentation.pushforwardMap`,
  `MeasureTheory.AlbertiRepresentation.pushforwardMap_prob`,
  `MeasureTheory.AlbertiRepresentation.inConeDirection_pushforwardMap`: pushforward of an
  Alberti representation along a measurable fragment pushforward via Rohlin disintegration.
- `MeasureTheory.unitIntervalCurveFragment`,
  `MeasureTheory.volumeIccZeroOneAlbertiRepresentation`,
  `MeasureTheory.hasAlbertiRepresentation_volume_Icc_zero_one`,
  `MeasureTheory.not_hasAlbertiRepresentation_dirac`: `[Nontrivial]` positive and negative
  witnesses on $\mathbb{R}$.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory

/-! ### Part 3: Alberti Representations, Directional Cones, Independence, and Speed -/

section AlbertiAndCones

/-- An *Alberti representation* $\mathcal{A} = (\mathbb{P}, \nu)$ of $\mu \llcorner A$ on a metric
Borel space $X$ consists of a Borel probability measure $\mathbb{P}$ on `CurveFragment X` and a
Borel-measurable family $\gamma \mapsto \nu_\gamma$ of measures on $X$ with
$\nu_\gamma \ll \mathcal{H}^1 \llcorner \mathrm{im}(\gamma)$ and
$\mu(A \cap B) = \int^- \nu_\gamma(B) \, d\mathbb{P}(\gamma)$ for all measurable $B \subseteq X$. -/
structure AlbertiRepresentation {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) where
  /-- The probability distribution $\mathbb{P}$ on `CurveFragment X`. -/
  prob : Measure (CurveFragment X)
  /-- `prob` is a probability measure on `CurveFragment X`. -/
  isProbabilityMeasure_prob : IsProbabilityMeasure prob
  /-- The fiber measure $\nu_\gamma$ associated to each curve fragment $\gamma \in \Gamma(X)$. -/
  slice : CurveFragment X → Measure X
  /-- Each fiber measure is absolutely continuous with respect to `(μH[1]).restrict γ.image`. -/
  absolutelyContinuous_slice : ∀ γ : CurveFragment X, slice γ ≪ (μH[1]).restrict γ.image
  /-- Borel measurability of $\gamma \mapsto \nu_\gamma(B)$ for every measurable set $B$. -/
  measurable_slice_apply : ∀ B : Set X, MeasurableSet B → Measurable (fun γ ↦ slice γ B)
  /-- Reconstruction of $\mu \llcorner A$ by integrating $\nu_\gamma$ against $\mathbb{P}$. -/
  lintegral_slice_eq :
    ∀ B : Set X, MeasurableSet B → ∫⁻ γ, slice γ B ∂prob = μ (A ∩ B)

attribute [instance] AlbertiRepresentation.isProbabilityMeasure_prob

/-- Predicate asserting that $\mu \llcorner A$ admits an Alberti representation on $X$. -/
def HasAlbertiRepresentation {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) : Prop :=
  Nonempty (AlbertiRepresentation μ A)

lemma hasAlbertiRepresentation_def {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) :
    HasAlbertiRepresentation μ A = Nonempty (AlbertiRepresentation μ A) := rfl

@[simp, grind =]
lemma hasAlbertiRepresentation_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {A : Set X} :
    HasAlbertiRepresentation μ A ↔ Nonempty (AlbertiRepresentation μ A) := Iff.rfl

namespace AlbertiRepresentation

section BasicAPI

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {A : Set X}

/-- Outside $\mathrm{im}(\gamma)$, the fiber measure $\nu_\gamma$ assigns zero mass. -/
theorem slice_compl_image_eq_zero (𝒜 : AlbertiRepresentation μ A) (γ : CurveFragment X) :
    𝒜.slice γ (γ.image)ᶜ = 0 := by
  refine 𝒜.absolutelyContinuous_slice γ ?_
  rw [Measure.restrict_apply γ.isCompact_image.isClosed.measurableSet.compl,
    Set.compl_inter_self, measure_empty]

/-- Under an Alberti representation $\mathcal{A}$, if $\mathcal{L}^1(\gamma^{-1}(E)) = 0$ for a set
$E \subseteq X$, then $\nu_\gamma(E) = 0$. -/
theorem slice_eq_zero_of_preimageParam_null
    (𝒜 : AlbertiRepresentation μ A) (γ : CurveFragment X)
    {E : Set X} (hnull : volume (γ.preimageParam E) = 0) :
    𝒜.slice γ E = 0 := by
  refine 𝒜.absolutelyContinuous_slice γ ?_
  rw [Measure.restrict_apply' γ.isCompact_image.isClosed.measurableSet]
  exact γ.hausdorffMeasure_inter_image_eq_zero hnull

/-- For measurable $B \subseteq A$, $\mu(B) = \int^- \nu_\gamma(B) \, d\mathbb{P}(\gamma)$. -/
theorem measure_eq_lintegral_of_subset (𝒜 : AlbertiRepresentation μ A) {B : Set X}
    (hB : MeasurableSet B) (hBA : B ⊆ A) :
    μ B = ∫⁻ γ, 𝒜.slice γ B ∂𝒜.prob := by
  rw [𝒜.lintegral_slice_eq B hB, Set.inter_eq_self_of_subset_right hBA]

/-- If $E \subseteq A$ is measurable and $\nu_\gamma(E) = 0$ for $\mathbb{P}$-a.e. $\gamma$, then
$\mu(E) = 0$. -/
theorem measure_eq_zero_of_ae_slice_eq_zero (𝒜 : AlbertiRepresentation μ A) {E : Set X}
    (hE : MeasurableSet E) (hEA : E ⊆ A) (hae : ∀ᵐ γ ∂𝒜.prob, 𝒜.slice γ E = 0) :
    μ E = 0 := by
  rw [𝒜.measure_eq_lintegral_of_subset hE hEA]
  exact (lintegral_eq_zero_iff (𝒜.measurable_slice_apply E hE)).mpr hae

/-- Conversely, if $E \subseteq X$ is measurable and $\mu(A \cap E) = 0$, then $\nu_\gamma(E) = 0$
for $\mathbb{P}$-a.e. $\gamma$. -/
theorem ae_slice_eq_zero_of_measure_inter_eq_zero (𝒜 : AlbertiRepresentation μ A) {E : Set X}
    (hE : MeasurableSet E) (hnull : μ (A ∩ E) = 0) :
    ∀ᵐ γ ∂𝒜.prob, 𝒜.slice γ E = 0 :=
  (lintegral_eq_zero_iff (𝒜.measurable_slice_apply E hE)).mp
    (by rw [𝒜.lintegral_slice_eq E hE, hnull])

/-- **Restriction of an Alberti representation** to a measurable subset $E \subseteq X$. -/
noncomputable def restrict (𝒜 : AlbertiRepresentation μ A) {E : Set X} (hE : MeasurableSet E) :
    AlbertiRepresentation μ (A ∩ E) where
  prob := 𝒜.prob
  isProbabilityMeasure_prob := 𝒜.isProbabilityMeasure_prob
  slice γ := (𝒜.slice γ).restrict E
  absolutelyContinuous_slice γ :=
    (Measure.restrict_le_self (μ := 𝒜.slice γ)).absolutelyContinuous.trans
      (𝒜.absolutelyContinuous_slice γ)
  measurable_slice_apply B hB := by
    simp_rw [Measure.restrict_apply hB]; exact 𝒜.measurable_slice_apply (B ∩ E) (hB.inter hE)
  lintegral_slice_eq B hB := by
    simp_rw [Measure.restrict_apply hB, 𝒜.lintegral_slice_eq (B ∩ E) (hB.inter hE)]
    congr 1; ext; simp [and_assoc, and_comm]

@[simp]
lemma restrict_prob (𝒜 : AlbertiRepresentation μ A) {E : Set X} (hE : MeasurableSet E) :
    (𝒜.restrict hE).prob = 𝒜.prob := rfl

@[simp]
lemma restrict_slice (𝒜 : AlbertiRepresentation μ A) {E : Set X} (hE : MeasurableSet E)
    (γ : CurveFragment X) :
    (𝒜.restrict hE).slice γ = (𝒜.slice γ).restrict E := rfl

/-- Restricting `HasAlbertiRepresentation μ A` to measurable $E \subseteq X$. -/
theorem _root_.MeasureTheory.HasAlbertiRepresentation.inter (h : HasAlbertiRepresentation μ A)
    {E : Set X} (hE : MeasurableSet E) : HasAlbertiRepresentation μ (A ∩ E) :=
  let ⟨𝒜⟩ := h; ⟨𝒜.restrict hE⟩

/-- Restricting `HasAlbertiRepresentation μ A` to measurable $B \subseteq A$. -/
theorem _root_.MeasureTheory.HasAlbertiRepresentation.mono (h : HasAlbertiRepresentation μ A)
    {B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A) : HasAlbertiRepresentation μ B := by
  simpa [Set.inter_eq_self_of_subset_right hBA] using h.inter hB

end BasicAPI

end AlbertiRepresentation


/-- An Alberti representation $\mathcal{A}$ is in the $\psi$-direction of $C \subseteq V$ if
$\mathbb{P}$-almost every $\gamma \in \Gamma(X)$ goes in the $\psi$-direction of $C$. -/
def AlbertiRepresentation.InConeDirection {X V : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddGroup V] {μ : Measure X} {A : Set X}
    (𝒜 : AlbertiRepresentation μ A) (ψ : X → V) (C : Set V) : Prop :=
  ∀ᵐ γ ∂𝒜.prob, γ.InConeDirection ψ C

@[simp, grind =]
lemma AlbertiRepresentation.inConeDirection_iff {X V : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [AddGroup V] {μ : Measure X} {A : Set X}
    {𝒜 : AlbertiRepresentation μ A} {ψ : X → V} {C : Set V} :
    𝒜.InConeDirection ψ C ↔ ∀ᵐ γ ∂𝒜.prob, γ.InConeDirection ψ C := Iff.rfl

/-- A family of Alberti representations $(\mathcal{A}_i)_{i \in \iota}$ is $\psi$-independent if
there exist unit axes $e_i$ and openings $\sigma_i \in (0, 1)$ with linearly independent cones
$C(e_i, \sigma_i)$ such that each $\mathcal{A}_i$ is in $\psi$-direction $C(e_i, \sigma_i)$. -/
def AreIndependentAlbertiReps {ι X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure X} {A : Set X}
    (ψ : X → V) (𝒜 : ι → AlbertiRepresentation μ A) : Prop :=
  ∃ (e : ι → V) (σ : ι → ℝ),
    (∀ i, ‖e i‖ = 1) ∧ (∀ i, σ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      AreIndependentCones (fun i ↦ albertiCone (e i) (σ i)) ∧
      ∀ i, (𝒜 i).InConeDirection ψ (albertiCone (e i) (σ i))

@[simp, grind =]
lemma areIndependentAlbertiReps_iff {ι X V : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure X} {A : Set X}
    {ψ : X → V} {𝒜 : ι → AlbertiRepresentation μ A} :
    AreIndependentAlbertiReps ψ 𝒜 ↔
      ∃ (e : ι → V) (σ : ι → ℝ),
        (∀ i, ‖e i‖ = 1) ∧ (∀ i, σ i ∈ Set.Ioo (0 : ℝ) 1) ∧
          AreIndependentCones (fun i ↦ albertiCone (e i) (σ i)) ∧
          ∀ i, (𝒜 i).InConeDirection ψ (albertiCone (e i) (σ i)) := Iff.rfl

/-- Curve fragment $\gamma$ has $\psi$-speed $\delta$ if at Lebesgue-a.e. parameter
$t \in \mathrm{dom}(\gamma)$, $\delta \cdot \mathrm{lip}(\psi, \gamma(t)) \cdot
\mathrm{lip}(\gamma, t) \le \mathrm{lip}(\psi \circ \gamma, t)$. -/
def CurveFragment.HasSpeed {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]
    (γ : CurveFragment X) (ψ : X → Y) (δ : ℝ≥0) : Prop :=
  ∀ᵐ t ∂(volume.restrict γ.dom), ∀ ht : t ∈ γ.dom,
    (δ : ℝ≥0∞) * TauCeti.localLipschitzConstant ψ (γ.toFun ⟨t, ht⟩) *
      TauCeti.localLipschitzConstant γ.toFun ⟨t, ht⟩ ≤
        TauCeti.localLipschitzConstant (ψ ∘ γ.toFun) ⟨t, ht⟩

@[simp, grind =]
lemma CurveFragment.hasSpeed_iff {X Y : Type*} [MetricSpace X] [PseudoEMetricSpace Y]
    {γ : CurveFragment X} {ψ : X → Y} {δ : ℝ≥0} :
    γ.HasSpeed ψ δ ↔
      ∀ᵐ t ∂(volume.restrict γ.dom), ∀ ht : t ∈ γ.dom,
        (δ : ℝ≥0∞) * TauCeti.localLipschitzConstant ψ (γ.toFun ⟨t, ht⟩) *
          TauCeti.localLipschitzConstant γ.toFun ⟨t, ht⟩ ≤
            TauCeti.localLipschitzConstant (ψ ∘ γ.toFun) ⟨t, ht⟩ := Iff.rfl

/-- An Alberti representation $\mathcal{A}$ has $\psi$-speed $\delta$ if $\mathbb{P}$-a.e. fragment
has $\psi$-speed $\delta$. -/
def AlbertiRepresentation.HasSpeed {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoEMetricSpace Y] {μ : Measure X} {A : Set X}
    (𝒜 : AlbertiRepresentation μ A) (ψ : X → Y) (δ : ℝ≥0) : Prop :=
  ∀ᵐ γ ∂𝒜.prob, γ.HasSpeed ψ δ

@[simp, grind =]
lemma AlbertiRepresentation.hasSpeed_iff {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [PseudoEMetricSpace Y] {μ : Measure X} {A : Set X}
    {𝒜 : AlbertiRepresentation μ A} {ψ : X → Y} {δ : ℝ≥0} :
    𝒜.HasSpeed ψ δ ↔ ∀ᵐ γ ∂𝒜.prob, γ.HasSpeed ψ δ := Iff.rfl

end AlbertiAndCones

/-! ### Part 5: Suslin Full-Measure Curve Selection -/

section CurveFullMeasureSelection

/-- **Suslin full-measure curve selection on closed sets**: let $X$ be a Polish metric Borel space,
$\mu$ an $s$-finite measure on $X$, $K \subseteq X$ closed with an Alberti representation
$\mathcal{A}$ of $\mu \llcorner K$, $B \subseteq Y$ measurable, and
$G : X \times \Gamma(X) \to Y$ Borel measurable such that for $\mathbb{P}$-almost every $\gamma$ and
$\mathcal{L}^1 \llcorner \gamma^{-1}(K)$-almost every $t$, $G(\gamma(t), \gamma) \in B$. Then there
exists a Borel-measurable map $\chi : X \to \Gamma(X)$ such that for $\mu \llcorner K$-almost every
$x$, $(x, \chi(x)) \in \mathfrak{D}(K)$ and $G(x, \chi(x)) \in B$. -/
theorem exists_ae_measurable_curveFragment_selection_of_isClosed {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {K : Set X} (hK : IsClosed K) (𝒜 : AlbertiRepresentation μ K)
    {B : Set Y} (hB : MeasurableSet B) {G : X × CurveFragment X → Y} (hG : Measurable G)
    (hae : ∀ᵐ γ ∂𝒜.prob, ∀ᵐ t ∂(volume.restrict (γ.preimageParam K)),
      ∀ ht : t ∈ γ.dom, G (γ.toFun ⟨t, ht⟩, γ) ∈ B) :
    ∃ χ : X → CurveFragment X, Measurable χ ∧
      ∀ᵐ x ∂(μ.restrict K), (x, χ x) ∈ fragmentDensitySet K ∧ G (x, χ x) ∈ B := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · refine ⟨fun x ↦ isEmptyElim x, measurable_of_empty_codomain _, ?_⟩
    exact Eventually.of_forall fun x ↦ isEmptyElim x
  have : Nonempty (CurveFragment X) :=
    ⟨⟨{0}, Set.singleton_nonempty 0, isCompact_singleton, fun _ ↦ x₀,
      fun s t ↦ by simp [Subsingleton.elim s t], fun s t ↦ by simp [Subsingleton.elim s t]⟩⟩
  let Φ : X → Set (CurveFragment X) := fun x ↦
    {γ : CurveFragment X | x ∈ K ∧ (x, γ) ∈ fragmentDensitySet K ∧ G (x, γ) ∈ B}
  have hgraph : MeasurableSet (SetValuedMap.graph Φ) :=
    (hK.measurableSet.preimage measurable_fst).inter
      ((measurableSet_fragmentDensitySet hK).inter (hG hB))
  have hdom_nm : NullMeasurableSet (SetValuedMap.dom Φ) μ := by
    rw [SetValuedMap.dom_eq_fst_image_graph]
    exact hgraph.nullMeasurableSet_fst_image μ
  obtain ⟨E, hE_sub, hE_meas, hE_ae⟩ := hdom_nm.exists_measurable_subset_ae_eq
  have hKE_null : μ (K \ E) = 0 := by
    have hslice_zero : ∀ᵐ γ ∂𝒜.prob, 𝒜.slice γ (K \ SetValuedMap.dom Φ) = 0 := by
      filter_upwards [hae] with γ hγ
      refine 𝒜.slice_eq_zero_of_preimageParam_null γ ?_
      have hdens := ae_mem_fragmentDensitySet γ hK.measurableSet
      have hnot : ∀ᵐ t ∂(volume.restrict (γ.preimageParam K)),
          t ∉ γ.preimageParam (K \ SetValuedMap.dom Φ) := by
        filter_upwards [hγ, hdens] with t htB ⟨htdom, htdens⟩ htC
        rcases htC with ⟨htdom', hxK, hxnot⟩
        have hsub : (⟨t, htdom'⟩ : γ.dom) = ⟨t, htdom⟩ := Subtype.ext rfl
        exact hxnot ⟨γ, hxK, hsub ▸ htdens, htB htdom'⟩
      have hsub_param : γ.preimageParam (K \ SetValuedMap.dom Φ) ⊆ γ.preimageParam K :=
        fun t ⟨ht, hx⟩ ↦ ⟨ht, hx.1⟩
      rw [ae_iff, Measure.restrict_apply' (γ.measurableSet_preimageParam hK.measurableSet)] at hnot
      simp only [not_not, Set.ofPred_mem_eq] at hnot
      rw [Set.inter_eq_self_of_subset_left hsub_param] at hnot
      exact hnot
    let N : Set X := toMeasurable μ (SetValuedMap.dom Φ \ E)
    have hN_null : μ N = 0 := by
      rw [measure_toMeasurable]
      exact (ae_eq_set.mp hE_ae).2
    have hcov : K \ E ⊆ (K \ (E ∪ N)) ∪ N := fun x ⟨hxK, hxE⟩ ↦
      by_cases (fun hxN : x ∈ N ↦ Or.inr hxN)
        (fun hxN ↦ Or.inl ⟨hxK, fun h ↦ h.elim hxE hxN⟩)
    have hsub_dom : K \ (E ∪ N) ⊆ K \ SetValuedMap.dom Φ := fun x ⟨hxK, hnot⟩ ↦
      ⟨hxK, fun hxdom ↦
        hnot (by_cases Or.inl fun hxE ↦ Or.inr (subset_toMeasurable μ _ ⟨hxdom, hxE⟩))⟩
    have hmeas_part : MeasurableSet (K \ (E ∪ N)) :=
      hK.measurableSet.diff (hE_meas.union (measurableSet_toMeasurable μ _))
    have hpart_null : μ (K \ (E ∪ N)) = 0 := by
      refine 𝒜.measure_eq_zero_of_ae_slice_eq_zero hmeas_part Set.sdiff_subset ?_
      filter_upwards [hslice_zero] with γ hγ0
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub_dom).trans_eq hγ0)
    exact nonpos_iff_eq_zero.mp ((measure_mono hcov).trans
      ((measure_union_le _ _).trans_eq (by simp [hpart_null, hN_null])))
  obtain ⟨χ, hχ_meas, hχ_ae⟩ := exists_measurable_ae_mem_dom_of_measurableSet_graph μ hgraph
  refine ⟨χ, hχ_meas, ?_⟩
  have h_ae_K : ∀ᵐ x ∂(μ.restrict K), x ∈ SetValuedMap.dom Φ := by
    rw [ae_restrict_iff' hK.measurableSet]
    have hnot : μ {x | ¬(x ∈ K → x ∈ E)} = 0 := by
      have heq : {x | ¬(x ∈ K → x ∈ E)} = K \ E := by ext x; simp [not_imp]
      rwa [heq]
    filter_upwards [ae_iff.mpr hnot] with x hx hxK
    exact hE_sub (hx hxK)
  have hχ_res : ∀ᵐ x ∂(μ.restrict K), x ∈ SetValuedMap.dom Φ → χ x ∈ Φ x :=
    ae_restrict_of_ae hχ_ae
  filter_upwards [h_ae_K, hχ_res] with x hxdom himp
  exact ⟨(himp hxdom).2.1, (himp hxdom).2.2⟩

/-- **Suslin full-measure curve selection**: let $X$ be a Polish metric Borel space, $\mu$ a
$\sigma$-finite measure on $X$, $M \subseteq X$ Borel measurable with an Alberti representation
$\mathcal{A}$ of $\mu \llcorner M$, $B \subseteq Y$ measurable, and $G : X \times \Gamma(X) \to Y$
Borel measurable such that for $\mathbb{P}$-almost every $\gamma$ and
$\mathcal{L}^1 \llcorner \gamma^{-1}(M)$-almost every $t$, $G(\gamma(t), \gamma) \in B$. Then there
exists a Borel-measurable selector $\chi : X \to \Gamma(X)$ such that for $\mu \llcorner M$-almost
every $x$, $(x, \chi(x)) \in \mathfrak{D}(M)$ and $G(x, \chi(x)) \in B$. -/
theorem exists_ae_measurable_curveFragment_selection {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] {M : Set X} (hM : MeasurableSet M)
    (𝒜 : AlbertiRepresentation μ M) {B : Set Y} (hB : MeasurableSet B)
    {G : X × CurveFragment X → Y} (hG : Measurable G)
    (hae : ∀ᵐ γ ∂𝒜.prob, ∀ᵐ t ∂(volume.restrict (γ.preimageParam M)),
      ∀ ht : t ∈ γ.dom, G (γ.toFun ⟨t, ht⟩, γ) ∈ B) :
    ∃ χ : X → CurveFragment X, Measurable χ ∧
      ∀ᵐ x ∂(μ.restrict M), (x, χ x) ∈ fragmentDensitySet M ∧ G (x, χ x) ∈ B := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · refine ⟨fun x ↦ isEmptyElim x, measurable_of_empty_codomain _, ?_⟩
    exact Eventually.of_forall fun x ↦ isEmptyElim x
  let S : ℕ → Set X := fun n ↦ M ∩ spanningSets μ n
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦ hM.inter (measurableSet_spanningSets μ n)
  have hS_fin : ∀ n, μ (S n) ≠ ⊤ := fun n ↦
    ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
  have hK_ex : ∀ p : ℕ × ℕ, ∃ K : Set X, K ⊆ S p.1 ∧ IsCompact K ∧ IsClosed K ∧
      μ (S p.1 \ K) < ((p.2 : ℝ≥0∞) + 1)⁻¹ := fun p ↦
    (hS_meas p.1).exists_isCompact_isClosed_sdiff_lt (hS_fin p.1) (by simp)
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  choose K hK_sub hK_comp hK_closed hK_diff using fun k : ℕ ↦ hK_ex (e k)
  have hK_M : ∀ k, K k ⊆ M := fun k ↦ (hK_sub k).trans Set.inter_subset_left
  have hM_cov : μ (M \ ⋃ k, K k) = 0 := by
    have hcov : M \ ⋃ k, K k ⊆ ⋃ n, (S n \ ⋃ k, K k) := fun x ⟨hxM, hxU⟩ ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (iUnion_spanningSets μ ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨n, ⟨hxM, hn⟩, hxU⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hcov).trans ?_)
    rw [nonpos_iff_eq_zero, measure_iUnion_null_iff]
    intro n
    refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    let k : ℕ := e.symm (n, m)
    have hk_eq : e k = (n, m) := e.apply_symm_apply (n, m)
    have hsub : S n \ ⋃ j, K j ⊆ S (e k).1 \ K k := by
      intro x ⟨hxS, hxnot⟩
      exact ⟨hk_eq.symm ▸ hxS, fun hxK ↦ hxnot (Set.mem_iUnion.mpr ⟨k, hxK⟩)⟩
    refine (measure_mono hsub).trans ((hK_diff k).le.trans ?_)
    rw [hk_eq]
    exact (ENNReal.inv_le_inv.mpr (by norm_cast; omega)).trans hm.le
  have hsel : ∀ k : ℕ, ∃ χ : X → CurveFragment X, Measurable χ ∧
      ∀ᵐ x ∂(μ.restrict (K k)),
        (x, χ x) ∈ fragmentDensitySet M ∧ G (x, χ x) ∈ B := fun k ↦ by
    let h𝒜k₀ := 𝒜.restrict (hK_closed k).measurableSet
    have hKM_eq : M ∩ K k = K k := Set.inter_eq_self_of_subset_right (hK_M k)
    let h𝒜k : AlbertiRepresentation μ (K k) :=
      { prob := 𝒜.prob
        isProbabilityMeasure_prob := 𝒜.isProbabilityMeasure_prob
        slice := h𝒜k₀.slice
        absolutelyContinuous_slice := h𝒜k₀.absolutelyContinuous_slice
        measurable_slice_apply := h𝒜k₀.measurable_slice_apply
        lintegral_slice_eq := fun B hB ↦ by
          have hprob_eq : h𝒜k₀.prob = 𝒜.prob := rfl
          simpa [hKM_eq, hprob_eq] using h𝒜k₀.lintegral_slice_eq B hB }
    have hae_k : ∀ᵐ γ ∂h𝒜k.prob, ∀ᵐ t ∂(volume.restrict (γ.preimageParam (K k))),
        ∀ ht : t ∈ γ.dom, G (γ.toFun ⟨t, ht⟩, γ) ∈ B := by
      refine hae.mono fun γ hγ ↦ ?_
      have hsub : γ.preimageParam (K k) ⊆ γ.preimageParam M :=
        fun _ ht ↦ ⟨ht.1, hK_M k ht.2⟩
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hγ
    obtain ⟨χk, hχk_meas, hχk_ae⟩ :=
      exists_ae_measurable_curveFragment_selection_of_isClosed μ (hK_closed k) h𝒜k hB hG hae_k
    refine ⟨χk, hχk_meas, ?_⟩
    filter_upwards [hχk_ae] with x ⟨hdens, hGB⟩
    exact ⟨fragmentDensitySet_mono (hK_M k) hdens, hGB⟩
  choose χ hχ_meas hχ_ae using hsel
  let γ₀ : CurveFragment X :=
    ⟨{0}, Set.singleton_nonempty 0, isCompact_singleton, fun _ ↦ x₀,
      fun s t ↦ by simp [Subsingleton.elim s t], fun s t ↦ by simp [Subsingleton.elim s t]⟩
  classical
  let χ_glued : X → CurveFragment X := fun x ↦
    if h : ∃ k : ℕ, x ∈ disjointed K k then χ (Nat.find h) x else γ₀
  have hD_meas : ∀ k, MeasurableSet (disjointed K k) :=
    MeasurableSet.disjointed fun k ↦ (hK_closed k).measurableSet
  have huniq : ∀ {x : X} {i j : ℕ},
      x ∈ disjointed K i → x ∈ disjointed K j → i = j := by
    intro x i j hxi hxj
    by_contra hne
    exact ((disjoint_disjointed K hne).le_bot ⟨hxi, hxj⟩).elim
  refine ⟨χ_glued, fun U hU ↦ ?_, ?_⟩
  · have hpre : χ_glued ⁻¹' U =
        (⋃ k, disjointed K k ∩ χ k ⁻¹' U) ∪
          ((⋃ k, disjointed K k)ᶜ ∩ (fun _ ↦ γ₀) ⁻¹' U) := by
      ext x; simp only [χ_glued, Set.mem_preimage, Set.mem_union, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hex : ∃ k, x ∈ disjointed K k
      · rw [dite_eq_left hex]
        refine ⟨fun hxU ↦ Or.inl ⟨Nat.find hex, Nat.find_spec hex, hxU⟩, ?_⟩
        rintro (⟨k, hxk, hxU⟩ | ⟨hxnot, _⟩)
        · rwa [huniq (Nat.find_spec hex) hxk]
        · exact absurd ⟨Nat.find hex, Nat.find_spec hex⟩ hxnot
      · rw [dite_eq_right hex]
        refine ⟨fun hxU ↦ Or.inr ⟨fun ⟨k, hxk⟩ ↦ hex ⟨k, hxk⟩, hxU⟩, ?_⟩
        rintro (⟨k, hxk, _⟩ | ⟨_, hxU⟩)
        · exact absurd ⟨k, hxk⟩ hex
        · exact hxU
    rw [hpre]
    exact (MeasurableSet.iUnion fun k ↦ (hD_meas k).inter (hχ_meas k hU)).union
      ((MeasurableSet.iUnion hD_meas).compl.inter (measurable_const hU))
  · have hae_each : ∀ k, ∀ᵐ x ∂(μ.restrict M),
        x ∈ disjointed K k →
          (x, χ_glued x) ∈ fragmentDensitySet M ∧ G (x, χ_glued x) ∈ B := by
      intro k
      have hk : ∀ᵐ x ∂μ,
          x ∈ K k → (x, χ k x) ∈ fragmentDensitySet M ∧ G (x, χ k x) ∈ B := by
        simpa [ae_restrict_iff' (hK_closed k).measurableSet] using hχ_ae k
      filter_upwards [ae_restrict_of_ae hk] with x hx hxk
      have hex : ∃ j, x ∈ disjointed K j := ⟨k, hxk⟩
      have hfk : χ_glued x = χ k x := by
        dsimp only [χ_glued]; rw [dite_eq_left hex]
        rw [huniq (Nat.find_spec hex) hxk]
      rw [hfk]; exact hx (disjointed_subset K k hxk)
    have hae_union : ∀ᵐ x ∂(μ.restrict M), x ∈ ⋃ k, disjointed K k := by
      rw [iUnion_disjointed, ae_restrict_iff' hM]
      have hnot : μ {x | ¬(x ∈ M → x ∈ ⋃ k, K k)} = 0 := by
        have heq : {x | ¬(x ∈ M → x ∈ ⋃ k, K k)} = M \ ⋃ k, K k := by
          ext x; simp [not_imp]
        rwa [heq]
      exact ae_iff.mpr hnot
    filter_upwards [ae_all_iff.mpr hae_each, hae_union] with x hall hxU
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    exact hall k hxk

end CurveFullMeasureSelection

/-! ### Part 6: Pushforward Stability of Alberti Representations via Disintegration -/

section PushforwardStability

/-- **Pushforward of an Alberti representation** along a Borel map $\varphi : X \to Y$ and a
measurable fragment lift $\Phi : \Gamma(X) \to \Gamma(Y)$ between Polish metric Borel spaces: if
for $\mathbb{P}$-almost every $\gamma \in \Gamma(X)$, $\varphi_\# \nu_\gamma \ll \mathcal{H}^1
\llcorner \mathrm{im}(\Phi(\gamma))$, then $\varphi_\#(\mu \llcorner A)$ admits an Alberti
representation on $Y$ with fragment law $\Phi_\# \mathbb{P}$. -/
noncomputable def AlbertiRepresentation.pushforwardMap {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {A : Set X} (𝒜 : AlbertiRepresentation μ A)
    {φ : X → Y} (hφ : Measurable φ)
    {Φ : CurveFragment X → CurveFragment Y} (hΦ : Measurable Φ)
    (hac : ∀ᵐ γ ∂𝒜.prob, (𝒜.slice γ).map φ ≪ (μH[1]).restrict (Φ γ).image) :
    AlbertiRepresentation ((μ.restrict A).map φ) Set.univ := by
  classical
  have : Nonempty (CurveFragment X) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : 𝒜.prob Set.univ = 1 := 𝒜.isProbabilityMeasure_prob.measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set (CurveFragment X)), measure_empty] at h1
    exact zero_ne_one h1
  let N : Set (CurveFragment X) := toMeasurable 𝒜.prob
    {γ : CurveFragment X | ¬((𝒜.slice γ).map φ ≪ (μH[1]).restrict (Φ γ).image)}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_null : 𝒜.prob N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hac
  let hΦid : Measurable (fun γ : CurveFragment X ↦ (Φ γ, γ)) := hΦ.prodMk measurable_id
  let ρ : Measure (CurveFragment Y × CurveFragment X) := 𝒜.prob.map (fun γ ↦ (Φ γ, γ))
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hΦid.aemeasurable).mpr 𝒜.isProbabilityMeasure_prob
  have hρ_fst : ρ.fst = 𝒜.prob.map Φ := by
    change (𝒜.prob.map (fun γ ↦ (Φ γ, γ))).map Prod.fst = 𝒜.prob.map Φ
    rw [Measure.map_map measurable_fst hΦid]; rfl
  let ν : CurveFragment X → Measure Y :=
    fun γ ↦ if γ ∈ N then 0 else (𝒜.slice γ).map φ
  have hν_coe :
      ∀ E : Set Y, MeasurableSet E → Measurable (fun γ ↦ ν γ E) := fun E hE ↦ by
    have heq : (fun γ ↦ ν γ E) =
        fun γ ↦ if γ ∈ N then 0 else ((𝒜.slice γ).map φ) E := by
      ext γ; dsimp only [ν]; split_ifs <;> rfl
    rw [heq]
    refine Measurable.ite hN_meas measurable_const ?_
    simp_rw [Measure.map_apply hφ hE]; exact 𝒜.measurable_slice_apply (φ ⁻¹' E) (hφ hE)
  have hν_meas : Measurable ν := Measure.measurable_of_measurable_coe ν hν_coe
  have hneq_meas : MeasurableSet {q : CurveFragment Y × CurveFragment X | Φ q.2 ≠ q.1} :=
    (measurableSet_eq_fun (hΦ.comp measurable_snd) measurable_fst).compl
  have hgood_meas :
      MeasurableSet {η : CurveFragment Y | ρ.condKernel η {γ | Φ γ ≠ η} = 0} :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := ρ.condKernel) hneq_meas
      (measurableSet_singleton 0)
  refine
    { prob := 𝒜.prob.map Φ
      isProbabilityMeasure_prob :=
        (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr 𝒜.isProbabilityMeasure_prob
      slice := fun η ↦
        if ρ.condKernel η {γ | Φ γ ≠ η} = 0 then (ρ.condKernel η).bind ν else 0
      absolutelyContinuous_slice := fun η E hE0 ↦ ?_
      measurable_slice_apply := fun B hB ↦ ?_
      lintegral_slice_eq := fun B hB ↦ ?_ }
  · by_cases hη0 : ρ.condKernel η {γ | Φ γ ≠ η} = 0
    · rw [ite_eq_left hη0]
      let E₁ : Set Y := toMeasurable ((μH[1]).restrict η.image) E
      have hE₁_meas : MeasurableSet E₁ := measurableSet_toMeasurable _ _
      have hE₁_null : (μH[1]).restrict η.image E₁ = 0 := by rwa [measure_toMeasurable]
      refine nonpos_iff_eq_zero.mp ((measure_mono (μ := (ρ.condKernel η).bind ν)
        (subset_toMeasurable ((μH[1]).restrict η.image) E)).trans ?_)
      rw [Measure.bind_apply hE₁_meas hν_meas.aemeasurable,
        nonpos_iff_eq_zero, lintegral_eq_zero_iff (hν_coe E₁ hE₁_meas)]
      filter_upwards [ae_iff (p := fun γ ↦ Φ γ = η).mpr hη0] with γ hγ_eq
      dsimp only [ν]
      by_cases hγN : γ ∈ N
      · rw [ite_eq_left hγN, zero_apply, Pi.zero_apply]
      · rw [ite_eq_right hγN]
        have hac_γ : (𝒜.slice γ).map φ ≪ (μH[1]).restrict (Φ γ).image :=
          not_not.mp fun hc ↦ hγN (subset_toMeasurable _ _ hc)
        rw [hγ_eq] at hac_γ; exact hac_γ hE₁_null
    · rw [ite_eq_right hη0, zero_apply]
  · have heq : (fun η ↦
        (if ρ.condKernel η {γ | Φ γ ≠ η} = 0 then (ρ.condKernel η).bind ν else 0) B) =
        fun η ↦
          if ρ.condKernel η {γ | Φ γ ≠ η} = 0 then (ρ.condKernel η).bind ν B else 0 := by
      ext η
      by_cases h : ρ.condKernel η {γ | Φ γ ≠ η} = 0
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, zero_apply]
    rw [heq]
    refine Measurable.ite hgood_meas ?_ measurable_const
    have hbind : (fun η ↦ (ρ.condKernel η).bind ν B) =
        fun η ↦ ∫⁻ γ, ν γ B ∂(ρ.condKernel η) :=
      funext fun _ ↦ Measure.bind_apply hB hν_meas.aemeasurable
    rw [hbind]
    exact Measurable.lintegral_kernel_prod_right' ((hν_coe B hB).comp measurable_snd)
  · have hdiag_null : ρ {q : CurveFragment Y × CurveFragment X | Φ q.2 ≠ q.1} = 0 := by
      change (𝒜.prob.map (fun γ ↦ (Φ γ, γ))) {q | Φ q.2 ≠ q.1} = 0
      rw [Measure.map_apply hΦid hneq_meas]
      have hpre : (fun γ ↦ (Φ γ, γ)) ⁻¹' {q | Φ q.2 ≠ q.1} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h rfl
      rw [hpre, measure_empty]
    have hae_good : ∀ᵐ η ∂ρ.fst, ρ.condKernel η {γ | Φ γ ≠ η} = 0 := by
      have hdis : (ρ.fst.compProd ρ.condKernel) {q | Φ q.2 ≠ q.1} = 0 := by
        rw [Measure.disintegrate ρ ρ.condKernel]; exact hdiag_null
      have hdis_ae : ∀ᵐ q ∂(ρ.fst.compProd ρ.condKernel), Φ q.2 = q.1 :=
        ae_iff.mpr hdis
      have hae2 := Measure.ae_ae_of_ae_compProd hdis_ae
      exact hae2.mono fun η hη ↦ ae_iff.mp hη
    rw [← hρ_fst]
    have hcongr : ∫⁻ η,
        (if ρ.condKernel η {γ | Φ γ ≠ η} = 0 then (ρ.condKernel η).bind ν else 0) B ∂ρ.fst =
        ∫⁻ η, ∫⁻ γ, ν γ B ∂(ρ.condKernel η) ∂ρ.fst := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_good] with η hη
      rw [ite_eq_left hη, Measure.bind_apply hB hν_meas.aemeasurable]
    rw [hcongr, ← Measure.lintegral_compProd (f := fun q : CurveFragment Y × CurveFragment X ↦
      ν q.2 B) ((hν_coe B hB).comp measurable_snd), Measure.disintegrate ρ ρ.condKernel]
    change ∫⁻ x, ((fun γ ↦ ν γ B) ∘ Prod.snd) x
        ∂(𝒜.prob.map (fun γ ↦ (Φ γ, γ))) = _
    rw [lintegral_map ((hν_coe B hB).comp measurable_snd) hΦid]
    have hν_ae : ∀ᵐ γ ∂𝒜.prob, ν γ B = 𝒜.slice γ (φ ⁻¹' B) := by
      filter_upwards [ae_iff (p := fun γ ↦ γ ∉ N).mpr (by
        rw [show {γ | ¬γ ∉ N} = N from by ext; exact not_not]; exact hN_null)] with γ hγN
      dsimp only [ν]; rw [ite_eq_right hγN, Measure.map_apply hφ hB]
    change ∫⁻ γ, ν γ B ∂𝒜.prob = _
    rw [lintegral_congr_ae hν_ae, 𝒜.lintegral_slice_eq (φ ⁻¹' B) (hφ hB),
      Set.univ_inter, Measure.map_apply hφ hB, Measure.restrict_apply (hφ hB), Set.inter_comm]

@[simp]
lemma AlbertiRepresentation.pushforwardMap_prob {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {A : Set X} (𝒜 : AlbertiRepresentation μ A)
    {φ : X → Y} (hφ : Measurable φ)
    {Φ : CurveFragment X → CurveFragment Y} (hΦ : Measurable Φ)
    (hac : ∀ᵐ γ ∂𝒜.prob, (𝒜.slice γ).map φ ≪ (μH[1]).restrict (Φ γ).image) :
    (𝒜.pushforwardMap hφ hΦ hac).prob = 𝒜.prob.map Φ := by simp [pushforwardMap]

/-- `AlbertiRepresentation.pushforwardMap` preserves cone directions whenever
$\mathbb{P}$-almost every $\gamma \in \Gamma(X)$ is mapped by $\Phi$ to a fragment in direction
$C$. -/
theorem AlbertiRepresentation.inConeDirection_pushforwardMap {X Y V : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure X} {A : Set X} (𝒜 : AlbertiRepresentation μ A)
    {φ : X → Y} (hφ : Measurable φ)
    {Φ : CurveFragment X → CurveFragment Y} (hΦ : Measurable Φ)
    (hac : ∀ᵐ γ ∂𝒜.prob, (𝒜.slice γ).map φ ≪ (μH[1]).restrict (Φ γ).image)
    {ψ : Y → V} (hψ : Continuous ψ) {e : V} {σ : ℝ}
    (hcone : ∀ᵐ γ ∂𝒜.prob, (Φ γ).InConeDirection ψ (albertiCone e σ)) :
    (𝒜.pushforwardMap hφ hΦ hac).InConeDirection ψ (albertiCone e σ) := by
  rw [AlbertiRepresentation.inConeDirection_iff, pushforwardMap_prob]
  have hco : IsCoanalyticSet {η : CurveFragment Y | η.InConeDirection ψ (albertiCone e σ)} := by
    rw [isCoanalyticSet_iff]
    let Z := CurveFragment Y × CurveGraphPoint Y × CurveGraphPoint Y
    have : PolishSpace (CurveGraphPoint Y) :=
      (WithLp.homeomorphProd 2 ℝ Y).isClosedEmbedding.polishSpace
    let E : Set Z := {z : Z |
      z.2.1 ∈ (z.1.graph : Set (CurveGraphPoint Y)) ∧
      z.2.2 ∈ (z.1.graph : Set (CurveGraphPoint Y)) ∧
      z.2.1.fst < z.2.2.fst ∧
      ψ z.2.2.snd - ψ z.2.1.snd ∉ albertiCone e σ \ {0}}
    have hE_meas : MeasurableSet E := by
      have hmem1 : IsClosed {z : Z | z.2.1 ∈ (z.1.graph : Set (CurveGraphPoint Y))} :=
        NonemptyCompacts.isClosed_incidenceSet.preimage
          ((CurveFragment.isClosedEmbedding_graph.continuous.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd))
      have hmem2 : IsClosed {z : Z | z.2.2 ∈ (z.1.graph : Set (CurveGraphPoint Y))} :=
        NonemptyCompacts.isClosed_incidenceSet.preimage
          ((CurveFragment.isClosedEmbedding_graph.continuous.comp continuous_fst).prodMk
            (continuous_snd.comp continuous_snd))
      have hlt : IsOpen {z : Z | z.2.1.fst < z.2.2.fst} :=
        isOpen_lt ((WithLp.continuous_fst 2 ℝ Y).comp (continuous_fst.comp continuous_snd))
          ((WithLp.continuous_fst 2 ℝ Y).comp (continuous_snd.comp continuous_snd))
      have hdiff_cont : Continuous (fun z : Z ↦ ψ z.2.2.snd - ψ z.2.1.snd) :=
        (hψ.comp ((WithLp.continuous_snd 2 ℝ Y).comp (continuous_snd.comp continuous_snd))).sub
          (hψ.comp ((WithLp.continuous_snd 2 ℝ Y).comp (continuous_fst.comp continuous_snd)))
      have hcone_pre : MeasurableSet ((fun z : Z ↦ ψ z.2.2.snd - ψ z.2.1.snd) ⁻¹'
          (albertiCone e σ \ {0})ᶜ) := by
        have h1 :
            IsClosed ((fun z : Z ↦ ψ z.2.2.snd - ψ z.2.1.snd) ⁻¹' albertiCone e σ) :=
          (isClosed_albertiCone e σ).preimage hdiff_cont
        have h2 : IsClosed ((fun z : Z ↦ ψ z.2.2.snd - ψ z.2.1.snd) ⁻¹' ({0} : Set V)) :=
          isClosed_singleton.preimage hdiff_cont
        exact (h1.measurableSet.diff h2.measurableSet).compl
      exact hmem1.measurableSet.inter
        (hmem2.measurableSet.inter (hlt.measurableSet.inter hcone_pre))
    have hproj :
        {η : CurveFragment Y | η.InConeDirection ψ (albertiCone e σ)}ᶜ = Prod.fst '' E := by
      ext η; simp only [Set.mem_compl_iff, CurveFragment.inConeDirection_iff, Set.mem_image, E]
      refine ⟨fun hnot ↦ ?_, ?_⟩
      · have hnot' : ∃ t s : η.dom, (t : ℝ) < (s : ℝ) ∧
            ψ (η.toFun s) - ψ (η.toFun t) ∉ albertiCone e σ \ {0} := by
          by_contra hall; push Not at hall; exact hnot hall
        obtain ⟨t, s, hts, hn⟩ := hnot'
        exact ⟨(η, η.graphMap t, η.graphMap s),
          ⟨⟨t, rfl⟩, ⟨s, rfl⟩, hts, hn⟩, rfl⟩
      · rintro ⟨⟨η', p, q⟩, ⟨⟨t, ht⟩, ⟨s, hs⟩, hts, hn⟩, rfl⟩ hall
        dsimp only at ht hs hts hn
        rw [← ht, ← hs] at hts hn
        exact hn (hall t s hts)
    rw [hproj]
    exact hE_meas.analyticSet.image_of_continuous continuous_fst
  obtain ⟨S, hS_meas, hS_ae⟩ := hco.nullMeasurableSet (𝒜.prob.map Φ)
  have hS_ae' : ∀ᵐ η ∂(𝒜.prob.map Φ),
      η ∈ S ↔ η.InConeDirection ψ (albertiCone e σ) :=
    hS_ae.symm.mono fun _ hη ↦ hη
  have hmem : ∀ᵐ η ∂(𝒜.prob.map Φ), η ∈ S := by
    have hpre_eq :
        ∀ᵐ γ ∂𝒜.prob, Φ γ ∈ S ↔ (Φ γ).InConeDirection ψ (albertiCone e σ) :=
      ae_of_ae_map hΦ.aemeasurable hS_ae'
    have hΦ_S : ∀ᵐ γ ∂𝒜.prob, Φ γ ∈ S :=
      hcone.congr (hpre_eq.mono fun _ h ↦ h.symm)
    exact (ae_map_iff hΦ.aemeasurable hS_meas).mpr hΦ_S
  exact hmem.congr hS_ae'

end PushforwardStability

/-! ### Part 7: `[Nontrivial]` Positive and Negative Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Canonical unit-interval curve fragment $\gamma_0 : [0, 1] \to \mathbb{R}$, $t \mapsto t$. -/
def unitIntervalCurveFragment : CurveFragment ℝ where
  dom := Set.Icc 0 1
  dom_nonempty := Set.nonempty_Icc.mpr zero_le_one
  dom_isCompact := isCompact_Icc
  toFun := Subtype.val
  dist_ge_half s t := by rw [Real.dist_eq]; linarith [abs_nonneg ((s : ℝ) - (t : ℝ))]
  dist_le_two s t := by rw [Real.dist_eq]; linarith [abs_nonneg ((s : ℝ) - (t : ℝ))]

@[simp]
lemma unitIntervalCurveFragment_image :
    unitIntervalCurveFragment.image = Set.Icc (0 : ℝ) 1 := by
  ext x; simp [CurveFragment.image_def, unitIntervalCurveFragment]

/-- Canonical single-curve Alberti representation of Lebesgue measure on
$[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def volumeIccZeroOneAlbertiRepresentation :
    AlbertiRepresentation (volume : Measure ℝ) (Set.Icc 0 1) := by
  classical
  refine
    { prob := Measure.dirac unitIntervalCurveFragment
      isProbabilityMeasure_prob := Measure.dirac.isProbabilityMeasure
      slice := fun γ ↦
        if γ = unitIntervalCurveFragment then volume.restrict (Set.Icc 0 1) else 0
      absolutelyContinuous_slice := fun γ ↦ ?_
      measurable_slice_apply := fun B _ ↦ ?_
      lintegral_slice_eq := fun B hB ↦ ?_ }
  · by_cases h : γ = unitIntervalCurveFragment
    · subst h
      rw [ite_eq_left rfl, unitIntervalCurveFragment_image, hausdorffMeasure_real]
    · rw [ite_eq_right h]; exact Measure.AbsolutelyContinuous.zero _
  · have heq : (fun γ : CurveFragment ℝ ↦
        (if γ = unitIntervalCurveFragment then volume.restrict (Set.Icc 0 1) else 0) B) =
        fun γ ↦
          if γ = unitIntervalCurveFragment then volume.restrict (Set.Icc 0 1) B else 0 := by
      ext γ
      by_cases h : γ = unitIntervalCurveFragment
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, zero_apply]
    rw [heq]
    exact Measurable.ite isClosed_singleton.measurableSet measurable_const measurable_const
  · have heq : (fun γ : CurveFragment ℝ ↦
        (if γ = unitIntervalCurveFragment then volume.restrict (Set.Icc 0 1) else 0) B) =
        fun γ ↦
          if γ = unitIntervalCurveFragment then volume.restrict (Set.Icc 0 1) B else 0 := by
      ext γ
      by_cases h : γ = unitIntervalCurveFragment
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, zero_apply]
    rw [heq]
    have hmeas : Measurable (fun γ : CurveFragment ℝ ↦
        if γ = unitIntervalCurveFragment then volume.restrict (Set.Icc 0 1) B else 0) :=
      Measurable.ite isClosed_singleton.measurableSet measurable_const measurable_const
    rw [lintegral_dirac' _ hmeas, ite_eq_left rfl, Measure.restrict_apply hB, Set.inter_comm]

/-- `[Nontrivial]` positive witness: Lebesgue measure on $[0, 1] \subseteq \mathbb{R}$ admits an
Alberti representation. -/
theorem hasAlbertiRepresentation_volume_Icc_zero_one :
    Nontrivial ℝ ∧ HasAlbertiRepresentation (volume : Measure ℝ) (Set.Icc 0 1) :=
  ⟨inferInstance, ⟨volumeIccZeroOneAlbertiRepresentation⟩⟩

/-- `[Nontrivial]` negative witness: no Dirac point mass $\delta_{x_0}$ on a metric Borel space $X$
admits an Alberti representation on any subset $A$ containing $x_0$, because
$\mathcal{H}^1(\{x_0\}) = 0$. -/
theorem not_hasAlbertiRepresentation_dirac {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {x₀ : X} {A : Set X} (hx₀ : x₀ ∈ A) :
    ¬HasAlbertiRepresentation (Measure.dirac x₀) A := by
  rintro ⟨𝒜⟩
  have hh1 : ∀ γ : CurveFragment X, (μH[1]).restrict γ.image {x₀} = 0 := fun γ ↦ by
    refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {x₀}).trans_eq ?_)
    have := Measure.nullSingletonClass_hausdorff X zero_lt_one
    exact measure_singleton x₀
  have hslice0 : ∀ γ : CurveFragment X, 𝒜.slice γ {x₀} = 0 := fun γ ↦
    𝒜.absolutelyContinuous_slice γ (hh1 γ)
  have h1 := 𝒜.lintegral_slice_eq {x₀} isClosed_singleton.measurableSet
  have hdirac : Measure.dirac x₀ (A ∩ {x₀}) = 1 := by
    rw [Measure.dirac_apply_of_mem (⟨hx₀, rfl⟩ : x₀ ∈ A ∩ {x₀})]
  simp [hslice0, hdirac] at h1

end Witnesses

end MeasureTheory

