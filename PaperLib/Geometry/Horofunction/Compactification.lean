module

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Topology.Compactification.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Horofunction Compactification, Horoboundary, and Rieffel Almost-Geodesics

General metric geometry of the horofunction compactification and Rieffel's almost-geodesic theory:
injective compactification morphisms, the horofunction map and Arzelà–Ascoli compactness,
topological embedding on proper length spaces (in particular proper geodesic spaces), basepoint
independence, Rieffel's convergence theorem and Busemann points, `[Nontrivial]` witnesses on
$\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`, and the proper discrete star metric witnessing
sharpness of `[TauCeti.IsLengthSpace]` for the embedding theorem.

## Main declarations

- `IsHausdorffCompactification.injective_iff_injective_remainderRestrict`,
  `IsHausdorffCompactification.isHomeomorph_iff_injective_of_continuous_comp_eq`,
  `IsHausdorffCompactification.isHomeomorph_iff_injective_remainderRestrict`,
  `HausdorffCompactification.Hom.toEquivOfInjective`,
  `HausdorffCompactification.Hom.toEquivOfInjectiveRemainder`,
  `HausdorffCompactification.Hom.nonempty_equiv_iff_injective`,
  `HausdorffCompactification.Hom.nonempty_equiv_iff_injective_remainderMap` (in `TopologicalSpace`).
- `Metric.horofunctionMap`, `Metric.lipschitzWith_one_horofunctionMap`,
  `Metric.uniformContinuous_horofunctionMap`, `Metric.continuous_horofunctionMap`,
  `Metric.injective_horofunctionMap`, `Metric.isEmbedding_horofunctionMap`,
  `Metric.isCompact_closure_range_horofunctionMap`, `Metric.HorofunctionCompactification`,
  `Metric.horofunctionEmb`, `Metric.isHausdorffCompactification_horofunctionEmb`,
  `Metric.horofunctionCompactification`, `Metric.Horoboundary`, `Metric.isClosed_horoboundary`,
  `Metric.tendsto_dist_atTop_of_tendsto_horoboundary`, `Metric.horofunctionChangeBase`,
  `Metric.horofunctionCompactificationEquiv`.
- `Metric.IsAlmostGeodesic`, `Metric.IsIsometricRay.isAlmostGeodesic`,
  `Metric.IsAlmostGeodesic.exists_tendsto_horofunctionEmb`, `Metric.busemannPoint`,
  `Metric.busemannRayPoint`, `Metric.IsBusemannPoint`, `Metric.instNontrivialHoroboundaryReal`,
  `Metric.busemannRayPoint_smul_apply`, `Metric.instNontrivialHoroboundaryEuclideanTwo`,
  `Metric.not_isEmbedding_horofunctionMap_starMetric`.

## References

* Aitor Azemar, *A qualitative description of the horoboundary of the Teichm\"uller metric*,
  arXiv:2108.11698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped RealInnerProductSpace

/-! ### Injective morphisms of Hausdorff compactifications -/

namespace TopologicalSpace
universe u v w

namespace IsHausdorffCompactification
section InjectiveMorphism
variable {X : Type u} {Y₁ : Type v} {Y₂ : Type w}
  [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂] {ι₁ : X → Y₁} {ι₂ : X → Y₂}

/-- A continuous map $q : Y_1 \to Y_2$ between Hausdorff compactifications commuting with the
embeddings is injective iff its restriction to the remainder is injective. -/
theorem injective_iff_injective_remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) :
    Function.Injective q ↔ Function.Injective (hι₁.remainderRestrict hι₂ hq hcomm) := by
  refine ⟨fun hinj y₁ y₂ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)), fun hinj y₁ y₂ hqeq ↦ ?_⟩
  by_cases hmem : q y₁ ∈ Set.range ι₂
  · rcases hmem with ⟨x, hx⟩
    exact (hι₁.eq_apply_of_map_eq hι₂ hq hcomm hx.symm).trans
      (hι₁.eq_apply_of_map_eq hι₂ hq hcomm (hqeq.symm.trans hx.symm)).symm
  · have hy₁ : y₁ ∈ compactificationRemainder ι₁ := by
      rw [← hι₁.preimage_compactificationRemainder_eq hι₂ hq hcomm]; exact hmem
    have hy₂ : y₂ ∈ compactificationRemainder ι₁ := by
      rw [← hι₁.preimage_compactificationRemainder_eq hι₂ hq hcomm]
      change q y₂ ∉ Set.range ι₂; rwa [← hqeq]
    exact congrArg Subtype.val (hinj (Subtype.ext hqeq :
      hι₁.remainderRestrict hι₂ hq hcomm ⟨y₁, hy₁⟩ =
        hι₁.remainderRestrict hι₂ hq hcomm ⟨y₂, hy₂⟩))

/-- Promote an injective continuous map $q : Y_1 \to Y_2$ between Hausdorff compactifications
commuting with the embeddings to a homeomorphism $Y_1 \simeq_{\mathrm{t}} Y_2$. -/
noncomputable def homeomorphOfInjective (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂)
    (hinj : Function.Injective q) : Y₁ ≃ₜ Y₂ :=
  have := hι₁.compactSpace; have := hι₂.t2Space
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective q ⟨hinj, hι₁.surjective_of_continuous_comp_eq hι₂ hq hcomm⟩) hq

@[simp, grind =] theorem homeomorphOfInjective_apply (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂)
    (hinj : Function.Injective q) (y : Y₁) :
    hι₁.homeomorphOfInjective hι₂ hq hcomm hinj y = q y := rfl

/-- A continuous map $q : Y_1 \to Y_2$ between Hausdorff compactifications commuting with the
embeddings is a homeomorphism iff it is injective. -/
theorem isHomeomorph_iff_injective_of_continuous_comp_eq (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) :
    IsHomeomorph q ↔ Function.Injective q := by
  have := hι₁.compactSpace; have := hι₂.t2Space
  rw [isHomeomorph_iff_continuous_bijective]
  exact ⟨fun h ↦ h.2.1, fun hinj ↦ ⟨hq, hinj, hι₁.surjective_of_continuous_comp_eq hι₂ hq hcomm⟩⟩

/-- A continuous map $q : Y_1 \to Y_2$ between Hausdorff compactifications commuting with the
embeddings is a homeomorphism iff its remainder restriction is injective. -/
theorem isHomeomorph_iff_injective_remainderRestrict (hι₁ : IsHausdorffCompactification ι₁)
    (hι₂ : IsHausdorffCompactification ι₂) {q : Y₁ → Y₂} (hq : Continuous q) (hcomm : q ∘ ι₁ = ι₂) :
    IsHomeomorph q ↔ Function.Injective (hι₁.remainderRestrict hι₂ hq hcomm) :=
  (hι₁.isHomeomorph_iff_injective_of_continuous_comp_eq hι₂ hq hcomm).trans
    (hι₁.injective_iff_injective_remainderRestrict hι₂ hq hcomm)
end InjectiveMorphism
end IsHausdorffCompactification

namespace HausdorffCompactification
namespace Hom
variable {X : Type u} [TopologicalSpace X] {C₁ C₂ : HausdorffCompactification X}

/-- A compactification morphism `f : Hom C₁ C₂` is injective iff `f.remainderMap` is injective. -/
theorem injective_iff_injective_remainderMap (f : Hom C₁ C₂) :
    Function.Injective f ↔ Function.Injective f.remainderMap :=
  C₁.isHausdorffCompactification_emb.injective_iff_injective_remainderRestrict
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

/-- Promote an injective compactification morphism `f : Hom C₁ C₂` to `Equiv C₁ C₂`. -/
noncomputable def toEquivOfInjective (f : Hom C₁ C₂) (hf : Function.Injective f) : Equiv C₁ C₂ :=
  ⟨C₁.isHausdorffCompactification_emb.homeomorphOfInjective
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb hf, f.map_emb⟩

@[simp, grind =] theorem toEquivOfInjective_apply (f : Hom C₁ C₂) (hf : Function.Injective f)
    (y : C₁) : f.toEquivOfInjective hf y = f y := rfl

@[simp] theorem toHom_toEquivOfInjective (f : Hom C₁ C₂) (hf : Function.Injective f) :
    (f.toEquivOfInjective hf).toHom = f := Subsingleton.elim _ _

/-- Promote a morphism `f : Hom C₁ C₂` with injective remainder map to `Equiv C₁ C₂`. -/
noncomputable def toEquivOfInjectiveRemainder (f : Hom C₁ C₂)
    (hf : Function.Injective f.remainderMap) : Equiv C₁ C₂ :=
  f.toEquivOfInjective (f.injective_iff_injective_remainderMap.mpr hf)

@[simp, grind =] theorem toEquivOfInjectiveRemainder_apply (f : Hom C₁ C₂)
    (hf : Function.Injective f.remainderMap) (y : C₁) :
    f.toEquivOfInjectiveRemainder hf y = f y := rfl

/-- A compactification morphism `f : Hom C₁ C₂` is a homeomorphism iff it is injective. -/
theorem isHomeomorph_iff_injective (f : Hom C₁ C₂) : IsHomeomorph f ↔ Function.Injective f :=
  C₁.isHausdorffCompactification_emb.isHomeomorph_iff_injective_of_continuous_comp_eq
    C₂.isHausdorffCompactification_emb f.continuous f.comp_emb

/-- A compactification morphism `f : Hom C₁ C₂` is a homeomorphism iff `f.remainderMap` is
injective. -/
theorem isHomeomorph_iff_injective_remainderMap (f : Hom C₁ C₂) :
    IsHomeomorph f ↔ Function.Injective f.remainderMap :=
  f.isHomeomorph_iff_injective.trans f.injective_iff_injective_remainderMap

/-- Given `f : Hom C₁ C₂`, `Nonempty (Equiv C₁ C₂)` holds iff `f` is injective. -/
theorem nonempty_equiv_iff_injective (f : Hom C₁ C₂) :
    Nonempty (Equiv C₁ C₂) ↔ Function.Injective f := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hf ↦ ⟨f.toEquivOfInjective hf⟩⟩
  have h : e.toHom = f := Subsingleton.elim _ _; rw [← h]; exact e.toHomeomorph.injective

/-- Given `f : Hom C₁ C₂`, `Nonempty (Equiv C₁ C₂)` holds iff `f.remainderMap` is injective. -/
theorem nonempty_equiv_iff_injective_remainderMap (f : Hom C₁ C₂) :
    Nonempty (Equiv C₁ C₂) ↔ Function.Injective f.remainderMap :=
  f.nonempty_equiv_iff_injective.trans f.injective_iff_injective_remainderMap
end Hom
end HausdorffCompactification
end TopologicalSpace

/-! ### Horofunction map, compactness, and embedding -/

namespace Metric

section HorofunctionMap
variable {X : Type*} [PseudoMetricSpace X]

/-- The *horofunction map* `horofunctionMap b y : C(X, ℝ)` based at $b \in X$, sending $x \in X$
to $d(x, y) - d(b, y)$. -/
def horofunctionMap (b y : X) : C(X, ℝ) :=
  ⟨fun x ↦ dist x y - dist b y, (continuous_id.dist continuous_const).sub continuous_const⟩

theorem horofunctionMap_def (b y : X) : horofunctionMap b y =
    ⟨fun x ↦ dist x y - dist b y, (continuous_id.dist continuous_const).sub continuous_const⟩ := rfl

@[simp, grind =] theorem horofunctionMap_apply (b y x : X) :
    horofunctionMap b y x = dist x y - dist b y := rfl

theorem horofunctionMap_apply_base (b y : X) : horofunctionMap b y b = 0 := sub_self _

/-- Every horofunction `horofunctionMap b y` is $1$-Lipschitz. -/
theorem lipschitzWith_one_horofunctionMap (b y : X) : LipschitzWith 1 (horofunctionMap b y) :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simpa only [Real.dist_eq, horofunctionMap_apply, sub_sub_sub_cancel_right,
      NNReal.coe_one, one_mul] using abs_dist_sub_le x₁ x₂ y

/-- Pointwise bound $|h_b(y)(x)| \le d(x, b)$. -/
theorem abs_horofunctionMap_le (b y x : X) : |horofunctionMap b y x| ≤ dist x b :=
  abs_dist_sub_le x b y

/-- `horofunctionMap b : X → C(X, ℝ)` is uniformly continuous into compact convergence. -/
theorem uniformContinuous_horofunctionMap (b : X) : UniformContinuous (horofunctionMap b) := by
  rw [Metric.uniformity_basis_dist.uniformContinuous_iff
    Metric.uniformity_basis_dist.compactConvergenceUniformity]
  rintro ⟨_, ε⟩ ⟨_, hε⟩; refine ⟨ε / 2, half_pos hε, fun y₁ y₂ (hy : dist y₁ y₂ < ε / 2) x _ ↦ ?_⟩
  change dist (horofunctionMap b y₁ x) (horofunctionMap b y₂ x) < ε
  rw [Real.dist_eq, horofunctionMap_apply, horofunctionMap_apply]
  have h1 : |dist x y₁ - dist x y₂| ≤ dist y₁ y₂ := by
    rw [dist_comm x y₁, dist_comm x y₂]; exact abs_dist_sub_le y₁ y₂ x
  have h2 : |dist b y₁ - dist b y₂| ≤ dist y₁ y₂ := by
    rw [dist_comm b y₁, dist_comm b y₂]; exact abs_dist_sub_le y₁ y₂ b
  rw [show dist x y₁ - dist b y₁ - (dist x y₂ - dist b y₂) =
    (dist x y₁ - dist x y₂) - (dist b y₁ - dist b y₂) by ring]
  linarith [abs_sub (dist x y₁ - dist x y₂) (dist b y₁ - dist b y₂)]

/-- The horofunction map `horofunctionMap b : X → C(X, ℝ)` is continuous. -/
@[continuity, fun_prop] theorem continuous_horofunctionMap (b : X) :
    Continuous (horofunctionMap b) := (uniformContinuous_horofunctionMap b).continuous

/-- **Relative compactness of the horofunction image**: in any pseudometric space $X$, the
closure of `Set.range (horofunctionMap b)` is compact in $C(X, \mathbb{R})$. -/
theorem isCompact_closure_range_horofunctionMap (b : X) :
    IsCompact (closure (Set.range (horofunctionMap b))) := by
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (fun x₀ ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x hx y ↦ ?_⟩)
    fun x ↦ ⟨Icc (-dist x b) (dist x b), isCompact_Icc,
      fun y ↦ abs_le.mp (abs_horofunctionMap_le b y x)⟩
  rw [dist_comm] at hx
  exact ((lipschitzWith_one_horofunctionMap b y).dist_le_mul x₀ x).trans_lt (by simpa using hx)
end HorofunctionMap

section HorofunctionInjective
variable {X : Type*} [MetricSpace X]

/-- In a metric space $X$, `horofunctionMap b : X → C(X, ℝ)` is injective. -/
theorem injective_horofunctionMap (b : X) : Function.Injective (horofunctionMap b) := by
  intro y₁ y₂ h
  have h1 := DFunLike.congr_fun h y₁; have h2 := DFunLike.congr_fun h y₂
  simp only [horofunctionMap_apply, dist_self, zero_sub, dist_comm y₂ y₁] at h1 h2
  exact dist_le_zero.mp (by linarith)
end HorofunctionInjective

section HorofunctionEmbedding
variable {X : Type*} [MetricSpace X] [ProperSpace X] [TauCeti.IsLengthSpace X]

/-- In a proper length metric space $X$ (in particular, any proper geodesic space),
`horofunctionMap b : X → C(X, ℝ)` is a topological embedding. -/
theorem isEmbedding_horofunctionMap (b : X) : Topology.IsEmbedding (horofunctionMap b) := by
  refine Topology.IsEmbedding.mk ⟨TopologicalSpace.ext_nhds fun y ↦ ?_⟩
    (injective_horofunctionMap b)
  rw [nhds_induced]
  refine le_antisymm ((continuous_horofunctionMap b).continuousAt.tendsto.le_comap) fun s hs ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let K : Set X := closedBall y ε
  let E : Set (C(X, ℝ) × C(X, ℝ)) := {fg | ∀ x ∈ K, dist (fg.1 x) (fg.2 x) < ε / 2}
  have hE : E ∈ uniformity C(X, ℝ) :=
    Metric.uniformity_basis_dist.compactConvergenceUniformity.mem_iff.mpr
      ⟨(K, ε / 2), ⟨isCompact_closedBall y ε, half_pos hε⟩, Subset.rfl⟩
  refine Filter.mem_comap.mpr ⟨SetRel.ball E (horofunctionMap b y),
    SetRel.ball_mem_nhds (horofunctionMap b y) hE, fun z hz ↦ hball ?_⟩
  rw [mem_ball]; by_contra hge; push Not at hge
  obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
    (show dist y z < dist y z + ε / 2 by linarith)
  have hmemIcc : ε ∈ Icc (dist y (γ 0)) (dist y (γ 1)) := by
    rw [hγ.source, hγ.target, dist_self, dist_comm]; exact ⟨hε.le, hge⟩
  obtain ⟨t, ht, hdist_t⟩ := intermediate_value_Icc zero_le_one
    ((continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn) hmemIcc
  let p : X := γ t; have hdp : dist y p = ε := hdist_t
  have hadd : edist y p + edist p z < ENNReal.ofReal (dist y z + ε / 2) := by
    have h1' : edist y p ≤ eVariationOn γ (Icc 0 t) := by
      simpa only [hγ.source] using
        eVariationOn.edist_le γ (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    have h2' : edist p z ≤ eVariationOn γ (Icc t 1) := by
      simpa only [hγ.target] using
        eVariationOn.edist_le γ (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
    have hsum := eVariationOn.add_le_union γ (s := Icc 0 t) (t := Icc t 1)
      fun _ ha _ hb ↦ ha.2.trans hb.1
    rw [Icc_union_Icc_eq_Icc ht.1 ht.2] at hsum
    exact ((add_le_add h1' h2').trans hsum).trans_lt hlen
  have hdist_sum : dist y p + dist p z < dist y z + ε / 2 := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hadd
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hadd
  have hp_close : |horofunctionMap b z p - horofunctionMap b y p| < ε / 2 := by
    simpa only [Real.dist_eq] using hz p (by rw [mem_closedBall, dist_comm]; exact hdp.le)
  have hy_close : |horofunctionMap b z y - horofunctionMap b y y| < ε / 2 := by
    simpa only [Real.dist_eq] using hz y (mem_closedBall_self hε.le)
  simp only [horofunctionMap_apply, dist_self, zero_sub] at hp_close hy_close
  rw [abs_lt] at hp_close hy_close; rw [dist_comm p y] at hp_close; linarith
end HorofunctionEmbedding

/-! ### Horofunction compactification and horoboundary -/

section Compactification
variable {X : Type*} [PseudoMetricSpace X]

/-- The *horofunction compactification* of a pseudometric space $X$ based at $b \in X$: the
closure of `Set.range (horofunctionMap b)` in $C(X, \mathbb{R})$. -/
abbrev HorofunctionCompactification (b : X) : Type _ :=
  closure (Set.range (horofunctionMap b))

/-- `HorofunctionCompactification b` is compact in any pseudometric space $X$. -/
instance instCompactSpaceHorofunctionCompactification (b : X) :
    CompactSpace (HorofunctionCompactification b) :=
  isCompact_iff_compactSpace.mp (isCompact_closure_range_horofunctionMap b)

/-- `HorofunctionCompactification b` is second countable when $X$ is proper. -/
theorem secondCountableTopology_horofunctionCompactification [ProperSpace X] (b : X) :
    SecondCountableTopology (HorofunctionCompactification b) := inferInstance

/-- `HorofunctionCompactification b` is first countable when $X$ is proper. -/
theorem firstCountableTopology_horofunctionCompactification [ProperSpace X] (b : X) :
    FirstCountableTopology (HorofunctionCompactification b) := inferInstance

namespace HorofunctionCompactification
/-- Every element of `HorofunctionCompactification b` is $1$-Lipschitz. -/
theorem lipschitzWith_one_val {b : X} (ξ : HorofunctionCompactification b) :
    LipschitzWith 1 (ξ.val : X → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hcl : IsClosed {f : C(X, ℝ) | dist (f x₁) (f x₂) ≤ dist x₁ x₂} :=
    isClosed_le ((continuous_eval_const x₁).dist (continuous_eval_const x₂)) continuous_const
  have hsub : Set.range (horofunctionMap b) ⊆
      {f : C(X, ℝ) | dist (f x₁) (f x₂) ≤ dist x₁ x₂} := by
    rintro _ ⟨y, rfl⟩; change dist (horofunctionMap b y x₁) (horofunctionMap b y x₂) ≤ dist x₁ x₂
    simpa only [NNReal.coe_one, one_mul] using
      (lipschitzWith_one_horofunctionMap b y).dist_le_mul x₁ x₂
  have hmem : dist (ξ.val x₁) (ξ.val x₂) ≤ dist x₁ x₂ := closure_minimal hsub hcl ξ.property
  simpa only [NNReal.coe_one, one_mul] using hmem

/-- Every element of `HorofunctionCompactification b` vanishes at the basepoint $b$. -/
@[simp] theorem val_apply_base {b : X} (ξ : HorofunctionCompactification b) : ξ.val b = 0 := by
  have hcl : IsClosed {f : C(X, ℝ) | f b = 0} :=
    isClosed_eq (continuous_eval_const b) continuous_const
  exact closure_minimal (by rintro _ ⟨y, rfl⟩; exact horofunctionMap_apply_base b y) hcl ξ.property

/-- Pointwise bound $|\xi(x)| \le d(x, b)$ for every $\xi \in \overline{X}^h_b$. -/
theorem abs_val_le {b : X} (ξ : HorofunctionCompactification b) (x : X) : |ξ.val x| ≤ dist x b := by
  simpa only [Real.dist_eq, val_apply_base, sub_zero, NNReal.coe_one, one_mul] using
    ξ.lipschitzWith_one_val.dist_le_mul x b
end HorofunctionCompactification

/-- Canonical inclusion of $X$ into its horofunction compactification. -/
def horofunctionEmb (b : X) (y : X) : HorofunctionCompactification b :=
  ⟨horofunctionMap b y, subset_closure ⟨y, rfl⟩⟩

theorem horofunctionEmb_def (b y : X) :
    horofunctionEmb b y = ⟨horofunctionMap b y, subset_closure ⟨y, rfl⟩⟩ := rfl

@[simp, grind =] theorem coe_horofunctionEmb (b y : X) :
    (horofunctionEmb b y).val = horofunctionMap b y := rfl

@[simp, grind =] theorem horofunctionEmb_apply (b y x : X) :
    (horofunctionEmb b y).val x = dist x y - dist b y := rfl

@[continuity, fun_prop] theorem continuous_horofunctionEmb (b : X) :
    Continuous (horofunctionEmb b) := (continuous_horofunctionMap b).subtype_mk _

/-- The image of `horofunctionEmb b` is dense in `HorofunctionCompactification b`. -/
theorem denseRange_horofunctionEmb (b : X) : DenseRange (horofunctionEmb b) := by
  intro ξ; rw [_root_.mem_closure_iff]; intro U hU hξU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  rcases _root_.mem_closure_iff.mp ξ.property V hV hξU with ⟨_, hVmem, y, rfl⟩
  exact ⟨horofunctionEmb b y, hVmem, y, rfl⟩

/-- The *horoboundary* $\partial_h X_b$ is the compactification remainder of `horofunctionEmb b`. -/
def Horoboundary (b : X) : Set (HorofunctionCompactification b) :=
  TopologicalSpace.compactificationRemainder (horofunctionEmb b)

theorem horoboundary_def (b : X) :
    Horoboundary b = TopologicalSpace.compactificationRemainder (horofunctionEmb b) := rfl

@[simp, grind =] theorem mem_horoboundary_iff {b : X} {ξ : HorofunctionCompactification b} :
    ξ ∈ Horoboundary b ↔ ξ ∉ Set.range (horofunctionEmb b) := Iff.rfl

theorem horofunctionEmb_notMem_horoboundary (b y : X) : horofunctionEmb b y ∉ Horoboundary b :=
  TopologicalSpace.apply_notMem_compactificationRemainder (horofunctionEmb b) y

/-- In a proper pseudometric space, any filter converging via `horofunctionEmb b` to a
horoboundary point diverges to infinity in distance from $b$. -/
theorem tendsto_dist_atTop_of_tendsto_horoboundary [ProperSpace X] {α : Type*} {l : Filter α}
    {b : X} {f : α → X} {ξ : HorofunctionCompactification b}
    (hlim : Tendsto (horofunctionEmb b ∘ f) l (𝓝 ξ)) (hξ : ξ ∈ Horoboundary b) :
    Tendsto (fun a ↦ dist b (f a)) l atTop := by
  rw [Filter.tendsto_atTop]; intro R; by_contra hnot
  have hfreq : ∃ᶠ a in l, dist b (f a) ≤ R := by
    rw [Filter.Frequently]; intro hev; exact hnot (hev.mono fun a ha ↦ le_of_lt (not_le.mp ha))
  let l' : Filter α := l ⊓ Filter.principal (f ⁻¹' closedBall b R)
  have hl'_neBot : l'.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    obtain ⟨a, ha_le, ha_s⟩ := (hfreq.and_eventually hs).exists
    exact ⟨a, ha_s, by rwa [mem_preimage, mem_closedBall, dist_comm]⟩
  have hmap_le : Filter.map f l' ≤ Filter.principal (closedBall b R) := by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal]; exact inf_le_right
  obtain ⟨y, -, hy_cl⟩ := (isCompact_closedBall b R).exists_clusterPt hmap_le
  have hcl_emb : ClusterPt (horofunctionEmb b y) (Filter.map (horofunctionEmb b ∘ f) l') := by
    simpa only [Filter.map_map] using
      hy_cl.map (continuous_horofunctionEmb b).continuousAt tendsto_map
  exact hξ ⟨y, eq_of_nhds_neBot (hcl_emb.mono (hlim.mono_left inf_le_left))⟩
end Compactification

section BundledCompactification
variable {X : Type*} [MetricSpace X]

/-- In a metric space $X$, `horofunctionEmb b` is injective. -/
theorem injective_horofunctionEmb (b : X) : Function.Injective (horofunctionEmb b) :=
  fun _ _ h ↦ injective_horofunctionMap b (congrArg Subtype.val h)

variable [ProperSpace X] [TauCeti.IsLengthSpace X]
/-- In a proper length metric space $X$, `horofunctionEmb b` is a topological embedding. -/
theorem isEmbedding_horofunctionEmb (b : X) : Topology.IsEmbedding (horofunctionEmb b) :=
  (isEmbedding_horofunctionMap b).codRestrict _ _

/-- In a proper length metric space $X$, `horofunctionEmb b` is a dense topological embedding. -/
theorem isDenseEmbedding_horofunctionEmb (b : X) : IsDenseEmbedding (horofunctionEmb b) where
  toIsInducing := (isEmbedding_horofunctionEmb b).isInducing
  dense := denseRange_horofunctionEmb b
  injective := injective_horofunctionEmb b

/-- In a proper length metric space $X$, `horofunctionEmb b` is a Hausdorff compactification. -/
theorem isHausdorffCompactification_horofunctionEmb (b : X) :
    TopologicalSpace.IsHausdorffCompactification (horofunctionEmb b) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_horofunctionEmb b⟩

/-- The horofunction compactification of a proper length metric space $X$ bundled as a
`TopologicalSpace.HausdorffCompactification X`. -/
def horofunctionCompactification (b : X) : TopologicalSpace.HausdorffCompactification X :=
  TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_horofunctionEmb b)

@[simp] theorem emb_horofunctionCompactification (b : X) :
    (horofunctionCompactification b).emb = horofunctionEmb b := rfl

/-- In a proper length metric space $X$, `Horoboundary b` is closed. -/
theorem isClosed_horoboundary (b : X) : IsClosed (Horoboundary b) :=
  (isHausdorffCompactification_horofunctionEmb b).locallyCompactSpace_iff_isClosed_remainder.mp
    inferInstance
end BundledCompactification

/-! ### Basepoint independence -/

section BasepointIndependence
variable {X : Type*} [PseudoMetricSpace X]

/-- Basepoint-shift map $f \mapsto (x \mapsto f(x) - f(b))$ on $C(X, \mathbb{R})$. -/
def horofunctionShift (b : X) (f : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x ↦ f x - f b, f.continuous.sub continuous_const⟩

@[simp, grind =] theorem horofunctionShift_apply (b : X) (f : C(X, ℝ)) (x : X) :
    horofunctionShift b f x = f x - f b := rfl

/-- Continuity of `horofunctionShift b` in the compact-open topology. -/
@[continuity, fun_prop] theorem continuous_horofunctionShift (b : X) :
    Continuous (horofunctionShift b) := by
  rw [continuous_iff_continuousAt]; intro f
  rw [ContinuousAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  refine (Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (tendsto_id (x := 𝓝 f))
      (insert b K) (hK.insert b)) (ε / 2) (half_pos hε)).mono fun g hg x hx ↦ ?_
  have hx' : |f x - g x| < ε / 2 := by
    simpa only [Real.dist_eq, id_eq] using hg x (Set.mem_insert_of_mem b hx)
  have hb' : |f b - g b| < ε / 2 := by
    simpa only [Real.dist_eq, id_eq] using hg b (Set.mem_insert b K)
  change dist (f x - f b) (g x - g b) < ε
  rw [Real.dist_eq, show f x - f b - (g x - g b) = (f x - g x) - (f b - g b) by ring]
  linarith [abs_sub (f x - g x) (f b - g b)]

/-- `horofunctionShift b₂` maps `HorofunctionCompactification b₁` into
`HorofunctionCompactification b₂`. -/
theorem horofunctionShift_mem_closure (b₁ b₂ : X) (ξ : HorofunctionCompactification b₁) :
    horofunctionShift b₂ ξ.val ∈ closure (Set.range (horofunctionMap b₂)) := by
  have himg : horofunctionShift b₂ '' Set.range (horofunctionMap b₁) ⊆
      Set.range (horofunctionMap b₂) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, ContinuousMap.ext fun x ↦ by
      simp only [horofunctionMap_apply, horofunctionShift_apply]; ring⟩
  exact (closure_mono himg)
    (image_closure_subset_closure_image (continuous_horofunctionShift b₂) ⟨ξ.val, ξ.property, rfl⟩)

/-- Canonical basepoint-change homeomorphism
`HorofunctionCompactification b₁ ≃ₜ HorofunctionCompactification b₂`. -/
def horofunctionChangeBase (b₁ b₂ : X) :
    HorofunctionCompactification b₁ ≃ₜ HorofunctionCompactification b₂ where
  toFun ξ := ⟨horofunctionShift b₂ ξ.val, horofunctionShift_mem_closure b₁ b₂ ξ⟩
  invFun η := ⟨horofunctionShift b₁ η.val, horofunctionShift_mem_closure b₂ b₁ η⟩
  left_inv ξ := Subtype.ext <| ContinuousMap.ext fun x ↦ by
    simp only [horofunctionShift_apply, HorofunctionCompactification.val_apply_base]; ring
  right_inv η := Subtype.ext <| ContinuousMap.ext fun x ↦ by
    simp only [horofunctionShift_apply, HorofunctionCompactification.val_apply_base]; ring
  continuous_toFun := ((continuous_horofunctionShift b₂).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_horofunctionShift b₁).comp continuous_subtypeVal).subtype_mk _

@[simp, grind =] theorem horofunctionChangeBase_apply (b₁ b₂ : X)
    (ξ : HorofunctionCompactification b₁) (x : X) :
    (horofunctionChangeBase b₁ b₂ ξ).val x = ξ.val x - ξ.val b₂ := rfl

@[simp] theorem horofunctionChangeBase_symm (b₁ b₂ : X) :
    (horofunctionChangeBase b₁ b₂).symm = horofunctionChangeBase b₂ b₁ := rfl

@[simp] theorem horofunctionChangeBase_refl (b : X) :
    horofunctionChangeBase b b = Homeomorph.refl (HorofunctionCompactification b) := by
  ext ξ x; simp

@[simp] theorem horofunctionChangeBase_trans (b₁ b₂ b₃ : X) :
    (horofunctionChangeBase b₁ b₂).trans (horofunctionChangeBase b₂ b₃) =
      horofunctionChangeBase b₁ b₃ := by
  ext ξ x; simp only [Homeomorph.trans_apply, horofunctionChangeBase_apply]; ring

@[simp] theorem horofunctionChangeBase_horofunctionEmb (b₁ b₂ y : X) :
    horofunctionChangeBase b₁ b₂ (horofunctionEmb b₁ y) = horofunctionEmb b₂ y := by
  apply Subtype.ext; ext x; simp only [horofunctionChangeBase_apply, horofunctionEmb_apply]; ring

theorem horofunctionChangeBase_mem_horoboundary_iff (b₁ b₂ : X)
    (ξ : HorofunctionCompactification b₁) :
    horofunctionChangeBase b₁ b₂ ξ ∈ Horoboundary b₂ ↔ ξ ∈ Horoboundary b₁ := by
  simp only [mem_horoboundary_iff, Set.mem_range]
  refine not_congr ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  · have h := congrArg (horofunctionChangeBase b₂ b₁) hy
    rw [horofunctionChangeBase_horofunctionEmb, ← horofunctionChangeBase_symm,
      Homeomorph.symm_apply_apply] at h; exact h
  · rw [← hy, horofunctionChangeBase_horofunctionEmb]

/-- Basepoint independence of the bundled horofunction compactification of a proper length metric
space. -/
def horofunctionCompactificationEquiv {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [TauCeti.IsLengthSpace Y] (b₁ b₂ : Y) :
    (horofunctionCompactification b₁).Equiv (horofunctionCompactification b₂) :=
  ⟨horofunctionChangeBase b₁ b₂, horofunctionChangeBase_horofunctionEmb b₁ b₂⟩

@[simp, grind =] theorem horofunctionCompactificationEquiv_apply {Y : Type*} [MetricSpace Y]
    [ProperSpace Y] [TauCeti.IsLengthSpace Y] (b₁ b₂ : Y) (ξ : horofunctionCompactification b₁) :
    horofunctionCompactificationEquiv b₁ b₂ ξ = horofunctionChangeBase b₁ b₂ ξ := rfl
end BasepointIndependence

/-! ### Rieffel almost-geodesics and Busemann points -/

section AlmostGeodesics
variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise convergence of $1$-Lipschitz maps implies compact-open convergence in
$C(X, \mathbb{R})$. -/
theorem tendsto_compactOpen_of_pointwise_lipschitzWith_one {α : Type*} {l : Filter α}
    {F : α → C(X, ℝ)} {f : C(X, ℝ)} (hF : ∀ a, LipschitzWith 1 (F a)) (hf : LipschitzWith 1 f)
    (hpt : ∀ x : X, Tendsto (fun a ↦ F a x) l (𝓝 (f x))) : Tendsto F l (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨S, hS_fin, hK_cov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 3) (by positivity)
  have hfin_ev : ∀ᶠ a in l, ∀ x ∈ S, dist (f x) (F a x) < ε / 3 :=
    (Filter.eventually_all_finite hS_fin).mpr fun x _ ↦
      (Metric.tendsto_nhds.mp (hpt x) (ε / 3) (by positivity)).mono fun a ha ↦ by rwa [dist_comm]
  refine hfin_ev.mono fun a ha x hx ↦ ?_
  rcases Set.mem_iUnion₂.mp (hK_cov hx) with ⟨y, hyS, hxy⟩; rw [Metric.mem_ball] at hxy
  have h1 : dist (f x) (f y) ≤ dist x y := by
    simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul x y
  have h2 : dist (f y) (F a y) < ε / 3 := ha y hyS
  have h3 : dist (F a y) (F a x) ≤ dist x y := by
    simpa only [NNReal.coe_one, one_mul, dist_comm y x] using (hF a).dist_le_mul y x
  linarith [dist_triangle4 (f x) (f y) (F a y) (F a x)]

/-- A curve $\gamma : \mathbb{R} \to X$ is a *Rieffel almost-geodesic* if for every
$\varepsilon > 0$ there exists $N \in \mathbb{R}$ such that
$|d(\gamma(0), \gamma(s)) + d(\gamma(s), \gamma(t)) - t| < \varepsilon$ whenever
$N \le s \le t$. -/
def IsAlmostGeodesic (γ : ℝ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℝ, ∀ s t : ℝ, N ≤ s → s ≤ t →
    |dist (γ 0) (γ s) + dist (γ s) (γ t) - t| < ε

theorem isAlmostGeodesic_def (γ : ℝ → X) : IsAlmostGeodesic γ =
    (∀ ε > 0, ∃ N : ℝ, ∀ s t : ℝ, N ≤ s → s ≤ t →
      |dist (γ 0) (γ s) + dist (γ s) (γ t) - t| < ε) := rfl

@[grind =] theorem isAlmostGeodesic_iff {γ : ℝ → X} : IsAlmostGeodesic γ ↔
    ∀ ε > 0, ∃ N : ℝ, ∀ s t : ℝ, N ≤ s → s ≤ t →
      |dist (γ 0) (γ s) + dist (γ s) (γ t) - t| < ε := Iff.rfl

/-- Every isometric ray is a Rieffel almost-geodesic. -/
theorem IsIsometricRay.isAlmostGeodesic {γ : ℝ → X} (hγ : IsIsometricRay γ) :
    IsAlmostGeodesic γ := fun ε hε ↦ ⟨0, fun s t hs hst ↦ by
  have hγ' := isIsometricRay_iff.mp hγ
  rw [hγ' le_rfl hs, hγ' hs (hs.trans hst), zero_sub, abs_neg, abs_of_nonneg hs,
    abs_of_nonpos (sub_nonpos.mpr hst)]
  simpa using hε⟩

/-- Along an almost-geodesic $\gamma$, $d(\gamma(0), \gamma(t)) - t \to 0$ as $t \to \infty$. -/
theorem IsAlmostGeodesic.tendsto_dist_origin_sub {γ : ℝ → X} (hγ : IsAlmostGeodesic γ) :
    Tendsto (fun t : ℝ ↦ dist (γ 0) (γ t) - t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hγ ε hε
  exact ⟨N, fun t ht ↦ by
    simpa only [Real.dist_eq, sub_zero, dist_self, add_zero] using hN t t ht le_rfl⟩

private theorem exists_tendsto_of_almost_antitone {g : ℝ → ℝ} {N₀ M : ℝ}
    (hbdd : ∀ t ≥ N₀, M ≤ g t)
    (hanti : ∀ ε > 0, ∃ N : ℝ, ∀ s t : ℝ, N ≤ s → s ≤ t → g t ≤ g s + ε) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  let u : ℝ → ℝ := fun N ↦ sInf (g '' Ici N)
  have hne (N : ℝ) : (g '' Ici N).Nonempty := ⟨g N, N, le_rfl, rfl⟩
  have hbelow {N : ℝ} (hN : N₀ ≤ N) : BddBelow (g '' Ici N) :=
    ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t (hN.trans ht)⟩
  have hu_mono : MonotoneOn u (Ici N₀) := fun a ha b _ hab ↦
    csInf_le_csInf (hbelow ha) (hne b) (image_mono (Ici_subset_Ici.mpr hab))
  obtain ⟨N₁, hN₁⟩ := hanti 1 zero_lt_one; let R : ℝ := max N₀ N₁
  have hu_bddAbove : BddAbove (u '' Ici N₀) := ⟨g R + 1, by
    rintro _ ⟨N, hN, rfl⟩; have hMR : N₀ ≤ max N R := hN.trans (le_max_left _ _)
    linarith [hu_mono hN hMR (le_max_left _ _),
      csInf_le (hbelow hMR) ⟨max N R, le_rfl, rfl⟩,
      hN₁ R (max N R) (le_max_right N₀ N₁) (le_max_right N R)]⟩
  let L : ℝ := sSup (u '' Ici N₀)
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := hanti (ε / 2) (half_pos hε)
  have hu_ne : (u '' Ici N₀).Nonempty := ⟨u N₀, N₀, le_rfl, rfl⟩
  obtain ⟨_, ⟨N₃, hN₃, rfl⟩, hN₃_gt⟩ := exists_lt_of_lt_csSup hu_ne (show L - ε / 2 < L by linarith)
  let N₄ : ℝ := max (max N₀ N₂) N₃
  have hN₄₀ : N₀ ≤ N₄ := (le_max_left N₀ N₂).trans (le_max_left _ N₃)
  have huN₄_lt : u N₄ < L + ε / 2 := (le_csSup hu_bddAbove ⟨N₄, hN₄₀, rfl⟩).trans_lt (by linarith)
  obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ := exists_lt_of_csInf_lt (hne N₄) huN₄_lt
  refine ⟨s, fun t hst ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  have hle := csInf_le (hbelow hN₃) ⟨t, ((le_max_right _ N₃).trans hs).trans hst, rfl⟩
  have h1 := hN₂ s t (((le_max_right N₀ N₂).trans (le_max_left _ N₃)).trans hs) hst
  exact ⟨by linarith, by linarith⟩

private theorem IsAlmostGeodesic.exists_tendsto_dist_sub {γ : ℝ → X} (hγ : IsAlmostGeodesic γ)
    (x : X) : ∃ L : ℝ, Tendsto (fun t : ℝ ↦ dist x (γ t) - t) atTop (𝓝 L) := by
  obtain ⟨N₀, hN₀⟩ := hγ 1 zero_lt_one
  refine exists_tendsto_of_almost_antitone (N₀ := N₀) (M := -1 - dist (γ 0) x) (fun t ht ↦ ?_)
    fun ε hε ↦ ?_
  · have h0t := hN₀ t t ht le_rfl
    simp only [dist_self, add_zero, abs_lt] at h0t; linarith [dist_triangle (γ 0) x (γ t)]
  · obtain ⟨N, hN⟩ := hγ (ε / 2) (half_pos hε); refine ⟨N, fun s t hs hst ↦ ?_⟩
    have hst' := (abs_lt.mp (hN s t hs hst)).2
    have hss := (abs_lt.mp (by simpa only [dist_self, add_zero] using hN s s hs le_rfl)).1
    linarith [dist_triangle x (γ s) (γ t)]

/-- **Rieffel's convergence theorem**: every almost-geodesic $\gamma$ in a pseudometric space $X$
converges in `HorofunctionCompactification b`. -/
theorem IsAlmostGeodesic.exists_tendsto_horofunctionEmb {γ : ℝ → X} (hγ : IsAlmostGeodesic γ)
    (b : X) :
    ∃ ξ : HorofunctionCompactification b, Tendsto (horofunctionEmb b ∘ γ) atTop (𝓝 ξ) := by
  have hpt : ∀ x : X, ∃ L : ℝ, Tendsto (fun t : ℝ ↦ horofunctionMap b (γ t) x) atTop (𝓝 L) :=
    fun x ↦ by
      obtain ⟨Lx, hLx⟩ := hγ.exists_tendsto_dist_sub x
      obtain ⟨Lb, hLb⟩ := hγ.exists_tendsto_dist_sub b
      exact ⟨Lx - Lb, (hLx.sub hLb).congr fun t ↦ by simp only [horofunctionMap_apply]; ring⟩
  choose L hL using hpt
  have hLip : LipschitzWith 1 L := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    simp only [NNReal.coe_one, one_mul]
    exact le_of_tendsto ((hL x₁).dist (hL x₂)) (Eventually.of_forall fun t ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        (lipschitzWith_one_horofunctionMap b (γ t)).dist_le_mul x₁ x₂)
  let f : C(X, ℝ) := ⟨L, hLip.continuous⟩
  have hlimC : Tendsto (horofunctionMap b ∘ γ) atTop (𝓝 f) :=
    tendsto_compactOpen_of_pointwise_lipschitzWith_one
      (fun t ↦ lipschitzWith_one_horofunctionMap b (γ t)) hLip hL
  exact ⟨⟨f, mem_closure_of_tendsto hlimC (Eventually.of_forall fun t ↦ ⟨γ t, rfl⟩)⟩,
    tendsto_subtype_rng.mpr hlimC⟩

/-- The *Busemann point* `busemannPoint b γ hγ` associated to a Rieffel almost-geodesic $\gamma$. -/
noncomputable def busemannPoint (b : X) (γ : ℝ → X) (hγ : IsAlmostGeodesic γ) :
    HorofunctionCompactification b := Classical.choose (hγ.exists_tendsto_horofunctionEmb b)

/-- Convergence of `horofunctionEmb b ∘ γ` to `busemannPoint b γ hγ`. -/
theorem tendsto_horofunctionEmb_busemannPoint (b : X) (γ : ℝ → X) (hγ : IsAlmostGeodesic γ) :
    Tendsto (horofunctionEmb b ∘ γ) atTop (𝓝 (busemannPoint b γ hγ)) :=
  Classical.choose_spec (hγ.exists_tendsto_horofunctionEmb b)

/-- Pointwise limit characterization of `busemannPoint b γ hγ`. -/
theorem tendsto_horofunctionMap_busemannPoint (b : X) (γ : ℝ → X) (hγ : IsAlmostGeodesic γ)
    (x : X) :
    Tendsto (fun t : ℝ ↦ horofunctionMap b (γ t) x) atTop (𝓝 ((busemannPoint b γ hγ).val x)) :=
  ((continuous_eval_const x).comp continuous_subtypeVal).continuousAt.tendsto.comp
    (tendsto_horofunctionEmb_busemannPoint b γ hγ)

/-- Evaluation formula for `busemannPoint b γ hγ` as a limit along `atTop`. -/
theorem busemannPoint_apply_eq_limUnder (b : X) (γ : ℝ → X) (hγ : IsAlmostGeodesic γ) (x : X) :
    (busemannPoint b γ hγ).val x = limUnder atTop (fun t : ℝ ↦ dist x (γ t) - dist b (γ t)) :=
  (tendsto_horofunctionMap_busemannPoint b γ hγ x).limUnder_eq.symm

/-- Every Busemann point `busemannPoint b γ hγ` belongs to `Horoboundary b`. -/
theorem busemannPoint_mem_horoboundary (b : X) (γ : ℝ → X) (hγ : IsAlmostGeodesic γ) :
    busemannPoint b γ hγ ∈ Horoboundary b := by
  rintro ⟨y, hy⟩; obtain ⟨N, hN⟩ := hγ 1 zero_lt_one
  let s : ℝ := max N (dist b (γ 0) + dist b y + 4); have hsN : N ≤ s := le_max_left _ _
  have hss := (abs_lt.mp (by simpa only [dist_self, add_zero] using hN s s hsN le_rfl)).1
  have hle : (busemannPoint b γ hγ).val (γ s) ≤ dist b (γ 0) + 3 - s := by
    refine le_of_tendsto (tendsto_horofunctionMap_busemannPoint b γ hγ (γ s)) ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    have hst1 := (abs_lt.mp (hN s t hsN hst)).2
    have htt1 :=
      (abs_lt.mp (by simpa only [dist_self, add_zero] using hN t t (hsN.trans hst) le_rfl)).1
    have htri := dist_triangle (γ 0) b (γ t); rw [dist_comm (γ 0) b] at htri
    rw [horofunctionMap_apply]; linarith
  have hge : -dist b y ≤ (busemannPoint b γ hγ).val (γ s) := by
    rw [← hy, horofunctionEmb_apply]; linarith [dist_nonneg (x := γ s) (y := y)]
  linarith [le_max_right N (dist b (γ 0) + dist b y + 4)]

@[simp] theorem horofunctionChangeBase_busemannPoint (b₁ b₂ : X) (γ : ℝ → X)
    (hγ : IsAlmostGeodesic γ) :
    horofunctionChangeBase b₁ b₂ (busemannPoint b₁ γ hγ) = busemannPoint b₂ γ hγ :=
  tendsto_nhds_unique ((((horofunctionChangeBase b₁ b₂).continuous.tendsto _).comp
    (tendsto_horofunctionEmb_busemannPoint b₁ γ hγ)).congr fun t ↦
      horofunctionChangeBase_horofunctionEmb b₁ b₂ (γ t))
    (tendsto_horofunctionEmb_busemannPoint b₂ γ hγ)

/-- Compact-open convergence of `horofunctionMap b ∘ γ` to `busemannRay γ` for an isometric ray
starting at $b$. -/
theorem tendsto_horofunctionMap_busemannRay {b : X} {γ : ℝ → X} (hγ : IsIsometricRay γ)
    (h0 : γ 0 = b) :
    Tendsto (horofunctionMap b ∘ γ) atTop (𝓝 ⟨busemannRay γ, continuous_busemannRay hγ⟩) := by
  refine tendsto_compactOpen_of_pointwise_lipschitzWith_one
    (fun t ↦ lipschitzWith_one_horofunctionMap b (γ t))
    (lipschitzWith_one_busemannRay hγ) fun x ↦ (tendsto_dist_sub_busemannRay hγ x).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, horofunctionMap_apply]
  rw [← h0, isIsometricRay_iff.mp hγ le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht]

/-- The horofunction point `busemannRayPoint b γ hγ h0` associated to an isometric ray $\gamma$
starting at $\gamma(0) = b$, whose underlying function is `Metric.busemannRay γ`. -/
noncomputable def busemannRayPoint (b : X) (γ : ℝ → X) (hγ : IsIsometricRay γ) (h0 : γ 0 = b) :
    HorofunctionCompactification b :=
  ⟨⟨busemannRay γ, continuous_busemannRay hγ⟩,
    mem_closure_of_tendsto (tendsto_horofunctionMap_busemannRay hγ h0)
      (Eventually.of_forall fun t ↦ ⟨γ t, rfl⟩)⟩

@[simp, grind =] theorem busemannRayPoint_apply (b : X) (γ : ℝ → X) (hγ : IsIsometricRay γ)
    (h0 : γ 0 = b) (x : X) : (busemannRayPoint b γ hγ h0).val x = busemannRay γ x := rfl

/-- Convergence of `horofunctionEmb b ∘ γ` to `busemannRayPoint b γ hγ h0`. -/
theorem tendsto_horofunctionEmb_busemannRayPoint (b : X) (γ : ℝ → X) (hγ : IsIsometricRay γ)
    (h0 : γ 0 = b) : Tendsto (horofunctionEmb b ∘ γ) atTop (𝓝 (busemannRayPoint b γ hγ h0)) :=
  tendsto_subtype_rng.mpr (tendsto_horofunctionMap_busemannRay hγ h0)

/-- `busemannRayPoint` agrees with the general `busemannPoint` of the almost-geodesic $\gamma$. -/
theorem busemannRayPoint_eq_busemannPoint (b : X) (γ : ℝ → X) (hγ : IsIsometricRay γ)
    (h0 : γ 0 = b) : busemannRayPoint b γ hγ h0 = busemannPoint b γ hγ.isAlmostGeodesic :=
  tendsto_nhds_unique (tendsto_horofunctionEmb_busemannRayPoint b γ hγ h0)
    (tendsto_horofunctionEmb_busemannPoint b γ hγ.isAlmostGeodesic)

/-- Every `busemannRayPoint` belongs to `Horoboundary b`. -/
theorem busemannRayPoint_mem_horoboundary (b : X) (γ : ℝ → X) (hγ : IsIsometricRay γ)
    (h0 : γ 0 = b) : busemannRayPoint b γ hγ h0 ∈ Horoboundary b :=
  busemannRayPoint_eq_busemannPoint b γ hγ h0 ▸
    busemannPoint_mem_horoboundary b γ hγ.isAlmostGeodesic

/-- A point $\xi \in \overline{X}^h_b$ is a *Busemann point* if it is the limit of some Rieffel
almost-geodesic. -/
def IsBusemannPoint (b : X) (ξ : HorofunctionCompactification b) : Prop :=
  ∃ γ : ℝ → X, IsAlmostGeodesic γ ∧ Tendsto (horofunctionEmb b ∘ γ) atTop (𝓝 ξ)

theorem isBusemannPoint_def (b : X) (ξ : HorofunctionCompactification b) :
    IsBusemannPoint b ξ =
      (∃ γ : ℝ → X, IsAlmostGeodesic γ ∧ Tendsto (horofunctionEmb b ∘ γ) atTop (𝓝 ξ)) := rfl

@[grind =] theorem isBusemannPoint_iff {b : X} {ξ : HorofunctionCompactification b} :
    IsBusemannPoint b ξ ↔
      ∃ γ : ℝ → X, IsAlmostGeodesic γ ∧ Tendsto (horofunctionEmb b ∘ γ) atTop (𝓝 ξ) := Iff.rfl

/-- Every `busemannPoint b γ hγ` is a Busemann point. -/
theorem isBusemannPoint_busemannPoint (b : X) (γ : ℝ → X) (hγ : IsAlmostGeodesic γ) :
    IsBusemannPoint b (busemannPoint b γ hγ) :=
  ⟨γ, hγ, tendsto_horofunctionEmb_busemannPoint b γ hγ⟩

/-- Every `busemannRayPoint b γ hγ h0` is a Busemann point. -/
theorem isBusemannPoint_busemannRayPoint (b : X) (γ : ℝ → X) (hγ : IsIsometricRay γ)
    (h0 : γ 0 = b) : IsBusemannPoint b (busemannRayPoint b γ hγ h0) :=
  ⟨γ, hγ.isAlmostGeodesic, tendsto_horofunctionEmb_busemannRayPoint b γ hγ h0⟩

/-- Every Busemann point belongs to `Horoboundary b`. -/
theorem IsBusemannPoint.mem_horoboundary {b : X} {ξ : HorofunctionCompactification b}
    (hξ : IsBusemannPoint b ξ) : ξ ∈ Horoboundary b := by
  rcases hξ with ⟨γ, hγ, hlim⟩
  exact (tendsto_nhds_unique hlim (tendsto_horofunctionEmb_busemannPoint b γ hγ)) ▸
    busemannPoint_mem_horoboundary b γ hγ

/-- No embedded interior point `horofunctionEmb b y` is a Busemann point. -/
theorem not_isBusemannPoint_horofunctionEmb (b y : X) :
    ¬ IsBusemannPoint b (horofunctionEmb b y) :=
  fun h ↦ horofunctionEmb_notMem_horoboundary b y h.mem_horoboundary

/-- Basepoint-change invariance of `Metric.IsBusemannPoint`. -/
@[simp] theorem isBusemannPoint_horofunctionChangeBase_iff (b₁ b₂ : X)
    (ξ : HorofunctionCompactification b₁) :
    IsBusemannPoint b₂ (horofunctionChangeBase b₁ b₂ ξ) ↔ IsBusemannPoint b₁ ξ := by
  constructor
  · rintro ⟨γ, hγ, hlim⟩; refine ⟨γ, hγ, ?_⟩
    have h := (((horofunctionChangeBase b₂ b₁).continuous.tendsto _).comp hlim).congr fun t ↦
      horofunctionChangeBase_horofunctionEmb b₂ b₁ (γ t)
    rwa [← horofunctionChangeBase_symm, Homeomorph.symm_apply_apply] at h
  · rintro ⟨γ, hγ, hlim⟩
    exact ⟨γ, hγ, (((horofunctionChangeBase b₁ b₂).continuous.tendsto _).comp hlim).congr fun t ↦
      horofunctionChangeBase_horofunctionEmb b₁ b₂ (γ t)⟩
end AlmostGeodesics

/-! ### Concrete `[Nontrivial]` witnesses and hypothesis sharpness -/

section Witnesses

/-- Constant curves in $\mathbb{R}$ are not Rieffel almost-geodesics. -/
theorem not_isAlmostGeodesic_const : ¬ IsAlmostGeodesic (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h; obtain ⟨N, hN⟩ := h 1 zero_lt_one
  have h1 := hN (max N 2) (max N 2) (le_max_left _ _) le_rfl
  simp only [dist_self, add_zero, zero_sub, abs_neg] at h1
  linarith [le_abs_self (max N 2), le_max_right N (2 : ℝ)]

theorem busemannRayPoint_id_apply (x : ℝ) :
    (busemannRayPoint (0 : ℝ) id isIsometricLine_id.isIsometricRay rfl).val x = -x := by
  rw [busemannRayPoint_apply, ← busemannPos_def]
  exact busemannPos_apply_line isIsometricLine_id x

theorem busemannRayPoint_neg_apply (x : ℝ) :
    (busemannRayPoint (0 : ℝ) (fun t : ℝ ↦ -t) isIsometricLine_id.isIsometricRay_neg
      neg_zero).val x = x := by
  rw [busemannRayPoint_apply]; change busemannRay (fun t ↦ id (-t)) x = x
  rw [← busemannNeg_def]; exact busemannNeg_apply_line isIsometricLine_id x

/-- The horoboundary of $\mathbb{R}$ has two distinct Busemann points ($+\infty$ and $-\infty$). -/
theorem horoboundary_real_nontrivial : (Horoboundary (0 : ℝ)).Nontrivial := by
  refine ⟨busemannRayPoint (0 : ℝ) id isIsometricLine_id.isIsometricRay rfl,
    busemannRayPoint_mem_horoboundary _ _ _ _,
    busemannRayPoint (0 : ℝ) (fun t : ℝ ↦ -t) isIsometricLine_id.isIsometricRay_neg neg_zero,
    busemannRayPoint_mem_horoboundary _ _ _ _, fun h ↦ ?_⟩
  have h1 := congrArg (fun ξ : HorofunctionCompactification (0 : ℝ) ↦ ξ.val 1) h
  simp only [busemannRayPoint_id_apply, busemannRayPoint_neg_apply] at h1; norm_num at h1

/-- `Horoboundary (0 : ℝ)` is `[Nontrivial]`. -/
instance instNontrivialHoroboundaryReal : Nontrivial (Horoboundary (0 : ℝ)) :=
  horoboundary_real_nontrivial.coe_sort

/-- In a real inner-product space, every unit vector $v$ generates an isometric ray
$t \mapsto t \cdot v$. -/
theorem isIsometricRay_smul_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) : IsIsometricRay (fun t : ℝ ↦ t • v) :=
  isIsometricRay_iff.mpr fun _ _ _ _ ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]

/-- In a real inner-product space, the Busemann function of $t \mapsto t \cdot v$ ($\|v\| = 1$)
is $x \mapsto -\langle x, v \rangle$. -/
theorem busemannRay_smul_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) (x : E) :
    busemannRay (fun t : ℝ ↦ t • v) x = -⟪x, v⟫ := by
  refine tendsto_nhds_unique
    (tendsto_dist_sub_busemannRay (isIsometricRay_smul_of_norm_eq_one hv) x) ?_
  have hnum : Tendsto (fun t : ℝ ↦ ‖x‖ ^ 2 * t⁻¹ - 2 * ⟪x, v⟫) atTop (𝓝 (-2 * ⟪x, v⟫)) := by
    simpa only [mul_zero, zero_sub, neg_mul] using
      ((tendsto_const_nhds (x := ‖x‖ ^ 2)).mul tendsto_inv_atTop_zero).sub tendsto_const_nhds
  have hden : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • x - v‖ + 1) atTop (𝓝 2) := by
    have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ • x - v) atTop (𝓝 (-v)) := by
      simpa only [zero_smul, zero_sub] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x).sub (tendsto_const_nhds (x := v))
    simpa only [norm_neg, hv, one_add_one_eq_two] using
      h0.norm.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv : Tendsto (fun t : ℝ ↦ (‖x‖ ^ 2 * t⁻¹ - 2 * ⟪x, v⟫) / (‖t⁻¹ • x - v‖ + 1)) atTop
      (𝓝 (-⟪x, v⟫)) := by
    have h := hnum.div hden two_ne_zero
    rwa [show (-2 * ⟪x, v⟫) / (2 : ℝ) = -⟪x, v⟫ by ring] at h
  refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsq : ‖x - t • v‖ ^ 2 - t ^ 2 = ‖x‖ ^ 2 - 2 * t * ⟪x, v⟫ := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one,
      real_inner_smul_right]; ring
  have hnd : ‖t⁻¹ • x - v‖ = ‖x - t • v‖ * t⁻¹ := by
    rw [show t⁻¹ • x - v = t⁻¹ • (x - t • v) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_comm]
  have hde : (‖t⁻¹ • x - v‖ + 1) * t = ‖x - t • v‖ + t := by
    rw [hnd, add_mul, inv_mul_cancel_right₀ ht.ne', one_mul]
  have hne : (‖x‖ ^ 2 * t⁻¹ - 2 * ⟪x, v⟫) * t = ‖x - t • v‖ ^ 2 - t ^ 2 := by
    rw [hsq, sub_mul, inv_mul_cancel_right₀ ht.ne']; ring
  rw [dist_eq_norm, div_eq_iff (by positivity : ‖t⁻¹ • x - v‖ + 1 ≠ 0)]
  exact mul_right_cancel₀ ht.ne' (by
    have hmul : (‖x - t • v‖ - t) * ((‖t⁻¹ • x - v‖ + 1) * t) =
        (‖x‖ ^ 2 * t⁻¹ - 2 * ⟪x, v⟫) * t := by rw [hde, hne]; ring
    linarith)

/-- Explicit inner-product formula for the Busemann horofunction of $t \mapsto t \cdot v$
($\|v\| = 1$) in a real inner-product space: $B_v(x) = -\langle x, v \rangle$. -/
theorem busemannRayPoint_smul_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) (x : E) :
    (busemannRayPoint (0 : E) (fun t : ℝ ↦ t • v) (isIsometricRay_smul_of_norm_eq_one hv)
      (zero_smul ℝ v)).val x = -⟪x, v⟫ := busemannRay_smul_of_norm_eq_one hv x

/-- On `EuclideanSpace ℝ (Fin 2)` at $0$, every unit vector $v$ yields the explicit Busemann
horofunction $x \mapsto -\langle x, v \rangle$. -/
theorem busemannRayPoint_euclideanTwo_apply {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (busemannRayPoint (0 : EuclideanSpace ℝ (Fin 2)) (fun t : ℝ ↦ t • v)
      (isIsometricRay_smul_of_norm_eq_one hv) (zero_smul ℝ v)).val x = -⟪x, v⟫ :=
  busemannRayPoint_smul_apply hv x

/-- `Horoboundary (0 : EuclideanSpace ℝ (Fin 2))` is `[Nontrivial]`. -/
instance instNontrivialHoroboundaryEuclideanTwo :
    Nontrivial (Horoboundary (0 : EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  refine ⟨⟨busemannRayPoint 0 (fun t : ℝ ↦ t • e₀) (isIsometricRay_smul_of_norm_eq_one he₀)
      (zero_smul ℝ e₀), busemannRayPoint_mem_horoboundary _ _ _ _⟩,
    ⟨busemannRayPoint 0 (fun t : ℝ ↦ t • e₁) (isIsometricRay_smul_of_norm_eq_one he₁)
      (zero_smul ℝ e₁), busemannRayPoint_mem_horoboundary _ _ _ _⟩, fun h ↦ ?_⟩
  have hval := congrArg (fun ξ : Horoboundary (0 : EuclideanSpace ℝ (Fin 2)) ↦ ξ.val.val e₀) h
  dsimp only at hval
  rw [busemannRayPoint_smul_apply he₀, busemannRayPoint_smul_apply he₁] at hval
  simp only [e₀, e₁, EuclideanSpace.inner_single_left] at hval; simp at hval

/-- Discrete star metric on $\mathbb{N}$ ($d(0, n) = n$, $d(m, n) = m + n$ for $m \ne n$),
witnessing sharpness of `[TauCeti.IsLengthSpace]` in `Metric.isEmbedding_horofunctionMap`. -/
structure StarMetric where
  /-- Underlying natural number coordinate. -/
  val : ℕ
  deriving DecidableEq

namespace StarMetric
/-- Explicit distance function on `StarMetric`. -/
def distFn (m n : StarMetric) : ℝ := if m = n then 0 else (m.val : ℝ) + (n.val : ℝ)

instance instMetricSpace : MetricSpace StarMetric where
  dist := distFn
  dist_self m := by simp [distFn]
  dist_comm m n := by
    simp only [distFn]; by_cases h : m = n; · subst h; simp
    · simp [h, Ne.symm h, add_comm]
  dist_triangle a b c := by
    simp only [distFn]
    by_cases hab : a = b; · subst hab; simp
    by_cases hbc : b = c; · subst hbc; simp
    by_cases hac : a = c; · subst hac; simp only [ite_true]; positivity
    simp only [hab, hbc, hac, ite_false]; linarith [Nat.cast_nonneg (α := ℝ) b.val]
  eq_of_dist_eq_zero {m n} h := by
    by_contra hne; simp only [distFn, hne, ite_false] at h
    have hmn : m.val ≠ n.val := fun hv ↦ hne (by cases m; cases n; congr)
    have h1 : (1 : ℝ) ≤ (m.val : ℝ) + n.val := by exact_mod_cast (by omega : 1 ≤ m.val + n.val)
    linarith

/-- Every closed ball in `StarMetric` is finite. -/
theorem finite_closedBall (x : StarMetric) (r : ℝ) : (closedBall x r).Finite := by
  let F : Finset StarMetric := (Finset.range (Nat.floor (max 0 r) + 1)).image StarMetric.mk
  refine ((F.finite_toSet).union (Set.finite_singleton x)).subset fun y hy ↦ ?_
  by_cases hyx : y = x; · exact Or.inr hyx
  refine Or.inl ?_; simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  refine ⟨y.val, Nat.lt_succ_of_le (Nat.le_floor ?_), by cases y; rfl⟩
  have hd : (y.val : ℝ) + (x.val : ℝ) ≤ r := by
    simpa only [mem_closedBall, dist, distFn, hyx, ite_false] using hy
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) x.val]) (le_max_right 0 r)

instance instProperSpace : ProperSpace StarMetric := ⟨fun x r ↦ (finite_closedBall x r).isCompact⟩
end StarMetric

/-- **Sharpness of `TauCeti.IsLengthSpace`**: `StarMetric` is a proper metric space, yet
`horofunctionMap ⟨0⟩` is not a topological embedding. -/
theorem not_isEmbedding_horofunctionMap_starMetric :
    ¬ Topology.IsEmbedding (horofunctionMap (StarMetric.mk 0)) := by
  intro hemb
  have hconv : Tendsto (fun n : ℕ ↦ horofunctionMap (StarMetric.mk 0) (StarMetric.mk n)) atTop
      (𝓝 (horofunctionMap (StarMetric.mk 0) (StarMetric.mk 0))) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]; intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (StarMetric.mk 0)
    have hKfin : K.Finite := (StarMetric.finite_closedBall (StarMetric.mk 0) r).subset hr
    let N : ℕ := hKfin.toFinset.sup StarMetric.val + 1
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have hxn : x ≠ StarMetric.mk n := fun heq ↦ by
      have hle := Finset.le_sup (f := StarMetric.val) (hKfin.mem_toFinset.mpr hx)
      have hval : x.val = n := congrArg StarMetric.val heq; omega
    have h0n : StarMetric.mk 0 ≠ StarMetric.mk n := fun heq ↦ by
      have hval : 0 = n := congrArg StarMetric.val heq; omega
    have heq_apply : horofunctionMap (StarMetric.mk 0) (StarMetric.mk 0) x =
        horofunctionMap (StarMetric.mk 0) (StarMetric.mk n) x := by
      simp only [horofunctionMap_apply, dist, StarMetric.distFn, hxn, h0n, ite_false, ite_true,
        Nat.cast_zero, zero_add, sub_zero]
      by_cases hx0 : x = StarMetric.mk 0; · subst hx0; simp
      · simp [hx0]
    simpa only [heq_apply, dist_self] using hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hemb.tendsto_nhds_iff.mpr hconv) 1 zero_lt_one
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : StarMetric.mk (N + 1) ≠ StarMetric.mk 0 := fun h ↦
    Nat.succ_ne_zero N (congrArg StarMetric.val h)
  simp only [dist, StarMetric.distFn, hne, ite_false, Nat.cast_zero, add_zero] at h1
  have hge : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  linarith
end Witnesses
end Metric
