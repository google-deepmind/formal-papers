module

public import PaperLib.Topology.FixedPoint.EquivariantRetract.Defs
public import PaperLib.Topology.FixedPoint.EquivariantRetract.RightShift

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric

/-!
# Equivariant Extensor Equivalence, Homotopy Extension, and $G$-ANR Witnesses

This module establishes the Antonian–Mardešić characterization of $G$-ANR and $G$-AR spaces for
compact topological groups, the equivariant homotopy extension theorem on closed invariant subsets,
and concrete positive and negative witnesses under the $\mathbb{Z}/2\mathbb{Z}$ sign action:

1. **Right-shift spaces are $G$-AE and $G$-AR**
   (`PaperLib.TopologicalSpace.exists_extension_rightShiftSpace`,
   `PaperLib.TopologicalSpace.isEquivariantAE_rightShiftSpace`,
   `PaperLib.TopologicalSpace.isEquivariantAR_rightShiftSpace`,
   `PaperLib.TopologicalSpace.isEquivariantANE_rightShiftSpace_open`,
   `PaperLib.TopologicalSpace.isEquivariantANR_rightShiftSpace_open`):
   cross-universe equivariant extension into `PaperLib.MulAction.RightShiftSpace G E` via
   Dugundji's extension theorem and right translation, together with $G$-ANE/$G$-ANR stability on
   open $G$-invariant subsets.
2. **Antonian–Mardešić equivalence ($G$-ANR $\iff$ $G$-ANE and $G$-AR $\iff$ $G$-AE)**
   (`PaperLib.TopologicalSpace.IsEquivariantANR.exists_extension`,
   `PaperLib.TopologicalSpace.IsEquivariantAR.exists_extension`,
   `PaperLib.TopologicalSpace.isEquivariantANR_iff_isEquivariantANE`,
   `PaperLib.TopologicalSpace.isEquivariantAR_iff_isEquivariantAE`):
   cross-universe extension, retract/homeomorphism stability, and open-invariant-subset
   permanence (`PaperLib.TopologicalSpace.IsOpen.isEquivariantANR_subMulAction`).
3. **Equivariant homotopy extension theorem**
   (`PaperLib.TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict`):
   neighborhood extension of equivariant homotopies from closed $G$-invariant subsets into
   $G$-ANR spaces.
4. **Domain-authentic witnesses**
   (`PaperLib.TopologicalSpace.ZMod2Witness.isEquivariantAR_real`,
   `PaperLib.TopologicalSpace.ZMod2Witness.isEquivariantANR_bool`,
   `PaperLib.TopologicalSpace.ZMod2Witness.not_isEquivariantAR_bool`,
   `PaperLib.TopologicalSpace.exists_nontrivial_isEquivariantAR`,
   `PaperLib.TopologicalSpace.exists_nontrivial_isEquivariantANR_not_ar`):
   real sign action as a nontrivial $G$-AR and antipodal swap on `Bool` separating $G$-ANR from
   $G$-AR.

## Main declarations

* `PaperLib.EquivariantMap.subtypeVal`: canonical closed equivariant inclusion of an invariant
  subset `s : SubMulAction G X`.
* `PaperLib.TopologicalSpace.exists_extension_rightShiftSpace`,
  `PaperLib.TopologicalSpace.isEquivariantAE_rightShiftSpace`,
  `PaperLib.TopologicalSpace.isEquivariantANR_rightShiftSpace_open`: universal $G$-AE property
  of `PaperLib.MulAction.RightShiftSpace G E` and $G$-ANR property of its open invariant subsets.
* `PaperLib.TopologicalSpace.IsEquivariantANR.exists_extension`,
  `PaperLib.TopologicalSpace.IsEquivariantAR.exists_extension`,
  `PaperLib.TopologicalSpace.isEquivariantANR_iff_isEquivariantANE`,
  `PaperLib.TopologicalSpace.isEquivariantAR_iff_isEquivariantAE`: Antonian–Mardešić
  characterization.
* `PaperLib.TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict`: equivariant
  homotopy extension on closed $G$-invariant subsets.
* `PaperLib.TopologicalSpace.exists_nontrivial_isEquivariantAR`,
  `PaperLib.TopologicalSpace.exists_nontrivial_isEquivariantANR_not_ar`: nontrivial witnesses.

## References

* S. A. Antonian and S. Mardešić, *Equivariant shape*, Fund. Math. 127 (1987), 213–224,
  DOI `10.4064/fm-127-3-213-224`.
* M. Murayama, *On $G$-ANR's and their $G$-homotopy types*, Osaka J. Math. 20 (1983), 479–512.
* S. A. Antonyan, *Compact group actions on equivariant absolute neighborhood retracts and their
  orbit spaces*, Topology Appl. 157 (2010), 2737–2745, DOI `10.1016/j.topol.2010.08.012`.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics, Walter de Gruyter,
  Berlin, 1987, DOI `10.1515/9783110858372`.
* Pavel S. Gevorgyan, *Yu. M. Smirnov's General Equivariant Shape Theory*, arXiv:2307.06012
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric OptimalTransport Set Topology
open PaperLib

universe u v w

namespace PaperLib.EquivariantMap

/-- Canonical closed equivariant inclusion of an invariant subset `s : SubMulAction G X`. -/
@[expose]
def subtypeVal (G : Type*) {X : Type*} [Monoid G] [_root_.TopologicalSpace X] [MulAction G X]
    (s : SubMulAction G X) : _root_.EquivariantMap G s X where
  toContinuousMap := ⟨Subtype.val, continuous_subtypeVal⟩
  map_smul' _ _ := rfl

@[simp, grind =]
theorem subtypeVal_apply {G X : Type*} [Monoid G] [_root_.TopologicalSpace X] [MulAction G X]
    (s : SubMulAction G X) (x : s) : subtypeVal G s x = x.val := rfl

end PaperLib.EquivariantMap

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace (MetrizableSpace)

/-! ### 1. Right-Shift Mapping Spaces as Universal $G$-AE Spaces -/

section RightShiftExtensor

variable {G : Type v} {E : Type u} [Group G] [_root_.TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cross-universe equivariant extension into `PaperLib.MulAction.RightShiftSpace G E`**: for
any compact topological group `G`, any real normed space `E`, and any metrizable $G$-space `Z` in
any universe, every continuous equivariant map from a closed $G$-invariant subset `A ⊆ Z` extends
globally and equivariantly to `Z`. -/
theorem exists_extension_rightShiftSpace {Z : Type w} [_root_.TopologicalSpace Z]
    [MetrizableSpace Z] [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z}
    (hA : IsClosed (A : Set Z)) (f : _root_.EquivariantMap G A (MulAction.RightShiftSpace G E)) :
    ∃ F : _root_.EquivariantMap G Z (MulAction.RightShiftSpace G E), ∀ a : A, F a.val = f a := by
  let f₁ : C((A : Set Z), E) :=
    ⟨fun a ↦ f a 1, MulAction.RightShiftSpace.evalOne.continuous.comp f.continuous⟩
  obtain ⟨F₁, hF₁, -⟩ := _root_.TopologicalSpace.dugundji_extension_space hA f₁
  let F_fun : Z → MulAction.RightShiftSpace G E := fun z ↦
    ⟨⟨fun g ↦ F₁ (g • z), F₁.continuous.comp (continuous_id.smul continuous_const)⟩⟩
  have hF_cont : Continuous F_fun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let W : Set (G × Z) := {p | dist (F₁ (p.1 • p.2)) (F₁ (p.1 • z₀)) < ε / 2}
    have hW_open : IsOpen W :=
      isOpen_lt ((F₁.continuous.comp continuous_smul).dist
        (F₁.continuous.comp (continuous_fst.smul continuous_const))) continuous_const
    have hsub : (Set.univ : Set G) ×ˢ ({z₀} : Set Z) ⊆ W := by
      rintro ⟨g, _⟩ ⟨-, rfl⟩
      simpa [W] using half_pos hε
    obtain ⟨_, V, -, hV_open, hU_univ, hz₀_V, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hsub
    filter_upwards [hV_open.mem_nhds (hz₀_V rfl)] with z hz
    have hle : dist (F_fun z) (F_fun z₀) ≤ ε / 2 :=
      (MulAction.RightShiftSpace.dist_le_iff (half_pos hε).le).mpr fun g ↦
        (@hUV (g, z) ⟨hU_univ (Set.mem_univ g), hz⟩).le
    exact hle.trans_lt (half_lt_self hε)
  refine ⟨⟨⟨F_fun, hF_cont⟩, fun h z ↦ ?_⟩, fun a ↦ ?_⟩
  · ext g
    change F₁ (g • (h • z)) = F₁ ((g * h) • z)
    rw [mul_smul]
  · ext g
    change F₁ (g • a.val) = f a g
    have h_act : F₁ ((g • a).val) = f (g • a) 1 := congrArg (fun φ : C(A, E) ↦ φ (g • a)) hF₁
    have h_eq : F₁ (g • a.val) = f (g • a) 1 := h_act
    rw [h_eq, f.map_smul, MulAction.RightShiftSpace.smul_apply, one_mul]

/-- Every compact-group right-shift normed space `PaperLib.MulAction.RightShiftSpace G E` is a
$G$-AE space. -/
theorem isEquivariantAE_rightShiftSpace :
    IsEquivariantAE G (MulAction.RightShiftSpace G E) :=
  ⟨inferInstance, fun _ _ _ _ _ _ hA f ↦ exists_extension_rightShiftSpace hA f⟩

/-- Every compact-group right-shift normed space `PaperLib.MulAction.RightShiftSpace G E` is a
$G$-AR space. -/
theorem isEquivariantAR_rightShiftSpace :
    IsEquivariantAR G (MulAction.RightShiftSpace G E) :=
  isEquivariantAR_of_metrizableSpace_of_ae isEquivariantAE_rightShiftSpace

/-- Every open $G$-invariant subset `U` of `PaperLib.MulAction.RightShiftSpace G E` admits
cross-universe equivariant neighborhood extensions from closed invariant subsets of metrizable
$G$-spaces. -/
theorem exists_extension_rightShiftSpace_open
    {U : SubMulAction G (MulAction.RightShiftSpace G E)}
    (hU : IsOpen (U : Set (MulAction.RightShiftSpace G E)))
    {Z : Type w} [_root_.TopologicalSpace Z] [MetrizableSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] {A : SubMulAction G Z} (hA : IsClosed (A : Set Z))
    (f : _root_.EquivariantMap G A U) :
    ∃ (V : SubMulAction G Z) (_ : IsOpen (V : Set Z)) (hAV : (A : Set Z) ⊆ (V : Set Z))
      (F : _root_.EquivariantMap G V U), ∀ a : A, F ⟨a.val, hAV a.property⟩ = f a := by
  obtain ⟨F, hF⟩ :=
    exists_extension_rightShiftSpace hA ((PaperLib.EquivariantMap.subtypeVal G U).comp f)
  let V : SubMulAction G Z :=
    { carrier := F ⁻¹' (U : Set (MulAction.RightShiftSpace G E))
      smul_mem' := fun g z hz ↦ by
        change F (g • z) ∈ (U : Set (MulAction.RightShiftSpace G E))
        rw [F.map_smul]
        exact U.smul_mem g hz }
  have hAV : (A : Set Z) ⊆ (V : Set Z) := fun z hz ↦ by
    change F z ∈ (U : Set (MulAction.RightShiftSpace G E))
    rw [hF ⟨z, hz⟩]
    exact (f ⟨z, hz⟩).property
  refine ⟨V, hU.preimage F.continuous, hAV,
    ⟨⟨fun v ↦ ⟨F v.val, v.property⟩, (F.continuous.comp continuous_subtypeVal).subtype_mk _⟩,
      fun g v ↦ Subtype.ext (F.map_smul g v.val)⟩,
    fun a ↦ Subtype.ext (hF a)⟩

/-- Every open $G$-invariant subset of `PaperLib.MulAction.RightShiftSpace G E` is a $G$-ANE
space. -/
theorem isEquivariantANE_rightShiftSpace_open
    {U : SubMulAction G (MulAction.RightShiftSpace G E)}
    (hU : IsOpen (U : Set (MulAction.RightShiftSpace G E))) :
    IsEquivariantANE G U :=
  ⟨inferInstance, fun _ _ _ _ _ _ hA f ↦ exists_extension_rightShiftSpace_open hU hA f⟩

/-- Every open $G$-invariant subset of `PaperLib.MulAction.RightShiftSpace G E` is a $G$-ANR
space. -/
theorem isEquivariantANR_rightShiftSpace_open
    {U : SubMulAction G (MulAction.RightShiftSpace G E)}
    (hU : IsOpen (U : Set (MulAction.RightShiftSpace G E))) :
    IsEquivariantANR G U :=
  isEquivariantANR_of_metrizableSpace_of_ane (isEquivariantANE_rightShiftSpace_open hU)

end RightShiftExtensor

/-! ### 2. Antonian–Mardešić Equivalence ($G$-ANR $\iff$ $G$-ANE) -/

section AntonianMardesic

variable {G : Type v} [Group G] [_root_.TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

private lemma exists_closedEmbedding_rightShiftSpace {Y : Type u} [_root_.TopologicalSpace Y]
    [MetrizableSpace Y] [MulAction G Y] [ContinuousSMul G Y] (y₀ : Y) :
    ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : MulAction G E) (_ : ContinuousSMul G E)
      (_ : ∀ ⦃Z : Type w⦄ [_root_.TopologicalSpace Z] [MetrizableSpace Z] [MulAction G Z]
        [ContinuousSMul G Z] ⦃A : SubMulAction G Z⦄, IsClosed (A : Set Z) →
        ∀ f : _root_.EquivariantMap G A E,
          ∃ F : _root_.EquivariantMap G Z E, ∀ a : A, F a.val = f a)
      (e : _root_.EquivariantMap G Y E), IsClosedEmbedding e := by
  let mY₀ : MetricSpace Y := _root_.TopologicalSpace.metrizableSpaceMetric Y
  let mY : MetricSpace Y := @PaperLib.MulAction.supDistMetricSpace G Y _ _ _ mY₀ _ ‹_›
  have hIsoY : @IsIsometricSMul G Y mY.toPseudoEMetricSpace _ :=
    @PaperLib.MulAction.isIsometricSMul_supDist G Y _ _ _ mY₀.toPseudoMetricSpace _ ‹_›
  let mFB : MetricSpace (FixedBasepoint Y) :=
    @FixedBasepoint.orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
  have hContFB : @ContinuousSMul G (FixedBasepoint Y) _ _
      mFB.toUniformSpace.toTopologicalSpace :=
    @FixedBasepoint.continuousSMul_orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
  have hIsoFB : @IsIsometricSMul G (FixedBasepoint Y) mFB.toPseudoEMetricSpace _ :=
    @FixedBasepoint.isIsometricSMul_orbitMetricSpace Y mY G _ _ hIsoY _ _ ‹_› y₀
  have hOfIso : @Isometry Y (FixedBasepoint Y) mY.toPseudoEMetricSpace
      mFB.toPseudoEMetricSpace FixedBasepoint.of :=
    @FixedBasepoint.isometry_of_orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
  have hOfCl : @IsClosed (FixedBasepoint Y) mFB.toUniformSpace.toTopologicalSpace
      (Set.range (FixedBasepoint.of : Y → FixedBasepoint Y)) :=
    @FixedBasepoint.isClosed_range_of_orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
  let ngZM : NormedAddCommGroup (ZeroMassSignedMeasure (FixedBasepoint Y)) :=
    @ZeroMassSignedMeasure.instNormedAddCommGroup (FixedBasepoint Y) mFB
  let nsZM : NormedSpace ℝ (ZeroMassSignedMeasure (FixedBasepoint Y)) :=
    @ZeroMassSignedMeasure.instNormedSpace (FixedBasepoint Y) mFB
  let ngE : NormedAddCommGroup
      (@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM) :=
    @MulAction.RightShiftSpace.instNormedAddCommGroup G _ _ _ ngZM
  let nsE : NormedSpace ℝ
      (@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM) :=
    @MulAction.RightShiftSpace.instNormedSpace G _ _ _ ngZM nsZM
  let actE : MulAction G
      (@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM) :=
    @MulAction.RightShiftSpace.instMulAction G _ _ _ _ ngZM
  let contE : @ContinuousSMul G
      (@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM)
      actE.toSMul _ ngE.toUniformSpace.toTopologicalSpace :=
    @MulAction.RightShiftSpace.instContinuousSMul G _ _ _ _ _ ngZM
  have hOfCont : @Continuous Y (FixedBasepoint Y)
      mY.toUniformSpace.toTopologicalSpace mFB.toUniformSpace.toTopologicalSpace
      FixedBasepoint.of := @Isometry.continuous _ _ mY.toPseudoEMetricSpace
        mFB.toPseudoEMetricSpace _ hOfIso
  let emb : Y →
      @MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM :=
    @MulAction.RightShiftSpace.embed G Y _ _ mY _ ‹_› mFB hOfCont
  have hemb_smul : ∀ (h : G) (y : Y), emb (h • y) = @SMul.smul _ _ actE.toSMul h (emb y) :=
    @MulAction.RightShiftSpace.embed_smul G Y _ _ _ mY _ ‹_› mFB hOfCont
  have hemb_cl : @IsClosedEmbedding Y
      (@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM)
      ‹_root_.TopologicalSpace Y› ngE.toUniformSpace.toTopologicalSpace emb :=
    @MulAction.RightShiftSpace.isClosedEmbedding_embed G Y _ _ _ mY _ ‹_› hIsoY mFB hOfIso hOfCl
  let eMap : @_root_.EquivariantMap G Y
      (@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM)
      ‹_root_.TopologicalSpace Y› ngE.toUniformSpace.toTopologicalSpace _ actE.toSMul :=
    @_root_.EquivariantMap.mk G Y
      (@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM)
      ‹_root_.TopologicalSpace Y› ngE.toUniformSpace.toTopologicalSpace _ actE.toSMul
      ⟨emb, hemb_cl.continuous⟩ hemb_smul
  refine ⟨@MulAction.RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y)) _ ngZM,
    ngE, nsE, actE, contE,
    fun Z _ _ _ _ A hA f ↦
      @exists_extension_rightShiftSpace G _ _ _ _ _ ngZM nsZM Z _ _ _ _ A hA f,
    eMap, hemb_cl⟩

/-- **Antonian–Mardešić cross-universe neighborhood extension**: every $G$-ANR space `Y` for a
compact topological group `G` enjoys the $G$-ANE neighborhood extension property for metrizable
$G$-spaces in every universe `w`. -/
theorem IsEquivariantANR.exists_extension {Y : Type u} [_root_.TopologicalSpace Y] [MulAction G Y]
    (hY : IsEquivariantANR G Y) {Z : Type w} [_root_.TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z} (hA : IsClosed (A : Set Z))
    (f : _root_.EquivariantMap G A Y) :
    ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hAU : (A : Set Z) ⊆ (U : Set Z))
      (F : _root_.EquivariantMap G U Y), ∀ a : A, F ⟨a.val, hAU a.property⟩ = f a := by
  have : ContinuousSMul G Y := hY.continuousSMul
  have : MetrizableSpace Y := hY.metrizableSpace
  rcases isEmpty_or_nonempty Y with hY_empty | hY_ne
  · have : IsEmpty ↥(⊥ : SubMulAction G Z) := ⟨fun x ↦ x.property⟩
    refine ⟨⊥, isOpen_empty, fun z hz ↦ isEmptyElim (f ⟨z, hz⟩),
      _root_.EquivariantMap.ofIsEmpty G (⊥ : SubMulAction G Z) Y, fun a ↦ isEmptyElim (f a)⟩
  · obtain ⟨y₀⟩ := hY_ne
    obtain ⟨E, _, _, _, _, hext, e, he_cl⟩ := exists_closedEmbedding_rightShiftSpace (G := G) y₀
    obtain ⟨N, hN_open, hrange, r, hr⟩ := hY.2.2 (Z := E) he_cl
    obtain ⟨F_tilde, hF_tilde⟩ := hext hA (e.comp f)
    let U : SubMulAction G Z :=
      { carrier := F_tilde ⁻¹' (N : Set E)
        smul_mem' := fun g z hz ↦ by
          change F_tilde (g • z) ∈ (N : Set E)
          rw [F_tilde.map_smul]
          exact N.smul_mem g hz }
    have hAU : (A : Set Z) ⊆ (U : Set Z) := fun z hz ↦ by
      change F_tilde z ∈ (N : Set E)
      rw [hF_tilde ⟨z, hz⟩]
      exact hrange ⟨f ⟨z, hz⟩, rfl⟩
    let F_U : _root_.EquivariantMap G U N :=
      ⟨⟨fun u ↦ ⟨F_tilde u.val, u.property⟩,
          (F_tilde.continuous.comp continuous_subtypeVal).subtype_mk _⟩,
        fun g u ↦ Subtype.ext (F_tilde.map_smul g u.val)⟩
    refine ⟨U, hN_open.preimage F_tilde.continuous, hAU, r.comp F_U, fun a ↦ ?_⟩
    change r ⟨F_tilde a.val, hAU a.property⟩ = f a
    have h_sub : (⟨F_tilde a.val, hAU a.property⟩ : N) = ⟨e (f a), hrange ⟨f a, rfl⟩⟩ :=
      Subtype.ext (hF_tilde a)
    rw [h_sub]
    exact hr (f a)

/-- **Antonian–Mardešić cross-universe global extension**: every $G$-AR space `Y` for a compact
topological group `G` enjoys the global $G$-AE extension property for metrizable $G$-spaces in
every universe `w`. -/
theorem IsEquivariantAR.exists_extension {Y : Type u} [_root_.TopologicalSpace Y] [MulAction G Y]
    (hY : IsEquivariantAR G Y) {Z : Type w} [_root_.TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z} (hA : IsClosed (A : Set Z))
    (f : _root_.EquivariantMap G A Y) :
    ∃ F : _root_.EquivariantMap G Z Y, ∀ a : A, F a.val = f a := by
  have : ContinuousSMul G Y := hY.continuousSMul
  have : MetrizableSpace Y := hY.metrizableSpace
  rcases isEmpty_or_nonempty Y with hY_empty | hY_ne
  · exact False.elim (not_isEquivariantAR_of_isEmpty hY)
  · obtain ⟨y₀⟩ := hY_ne
    obtain ⟨E, _, _, _, _, hext, e, he_cl⟩ := exists_closedEmbedding_rightShiftSpace (G := G) y₀
    obtain ⟨r, hr⟩ := hY.2.2 (Z := E) he_cl
    obtain ⟨F_tilde, hF_tilde⟩ := hext hA (e.comp f)
    refine ⟨r.comp F_tilde, fun a ↦ ?_⟩
    change r (F_tilde a.val) = f a
    rw [hF_tilde a]
    exact hr (f a)

/-- **Antonian–Mardešić characterization of $G$-ANR spaces**: for a compact topological group `G`,
a topological $G$-space is a $G$-ANR if and only if it is metrizable and a $G$-ANE. -/
theorem isEquivariantANR_iff_isEquivariantANE (Y : Type u) [_root_.TopologicalSpace Y]
    [MulAction G Y] :
    IsEquivariantANR G Y ↔ MetrizableSpace Y ∧ IsEquivariantANE G Y :=
  ⟨fun hY ↦ ⟨hY.metrizableSpace, hY.continuousSMul, fun _ _ _ _ _ _ hA f ↦
      hY.exists_extension hA f⟩,
    fun ⟨_, hANE⟩ ↦ isEquivariantANR_of_metrizableSpace_of_ane hANE⟩

/-- **Antonian–Mardešić characterization of $G$-AR spaces**: for a compact topological group `G`,
a topological $G$-space is a $G$-AR if and only if it is metrizable and a $G$-AE. -/
theorem isEquivariantAR_iff_isEquivariantAE (Y : Type u) [_root_.TopologicalSpace Y]
    [MulAction G Y] :
    IsEquivariantAR G Y ↔ MetrizableSpace Y ∧ IsEquivariantAE G Y :=
  ⟨fun hY ↦ ⟨hY.metrizableSpace, hY.continuousSMul, fun _ _ _ _ _ _ hA f ↦
      hY.exists_extension hA f⟩,
    fun ⟨_, hAE⟩ ↦ isEquivariantAR_of_metrizableSpace_of_ae hAE⟩

theorem IsEquivariantANR.isEquivariantANE {Y : Type u} [_root_.TopologicalSpace Y] [MulAction G Y]
    (hY : IsEquivariantANR G Y) : IsEquivariantANE G Y :=
  ((isEquivariantANR_iff_isEquivariantANE Y).mp hY).2

theorem IsEquivariantAR.isEquivariantAE {Y : Type u} [_root_.TopologicalSpace Y] [MulAction G Y]
    (hY : IsEquivariantAR G Y) : IsEquivariantAE G Y :=
  ((isEquivariantAR_iff_isEquivariantAE Y).mp hY).2

/-- Cross-universe equivariant retract stability for $G$-ANR spaces. -/
theorem IsEquivariantANR.of_equivariantRetract {X : Type w} {Y : Type u}
    [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hY : IsEquivariantANR G Y) (hXY : IsEquivariantRetract G X Y) :
    IsEquivariantANR G X := by
  have : ContinuousSMul G Y := hY.continuousSMul
  have : MetrizableSpace Y := hY.metrizableSpace
  have : ContinuousSMul G X := hXY.continuousSMul
  have : MetrizableSpace X := hXY.metrizableSpace
  obtain ⟨i, r, hri⟩ := hXY
  refine isEquivariantANR_of_metrizableSpace_of_ane ⟨inferInstance, fun Z _ _ _ _ A hA f ↦ ?_⟩
  obtain ⟨U, hU, hAU, F, hF⟩ := hY.exists_extension hA (i.comp f)
  refine ⟨U, hU, hAU, r.comp F, fun a ↦ ?_⟩
  change r (F ⟨a.val, hAU a.property⟩) = f a
  rw [hF a]
  exact congrArg (fun φ : _root_.EquivariantMap G X X ↦ φ (f a)) hri

/-- Cross-universe equivariant retract stability for $G$-AR spaces. -/
theorem IsEquivariantAR.of_equivariantRetract {X : Type w} {Y : Type u}
    [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hY : IsEquivariantAR G Y) (hXY : IsEquivariantRetract G X Y) :
    IsEquivariantAR G X := by
  have : ContinuousSMul G Y := hY.continuousSMul
  have : MetrizableSpace Y := hY.metrizableSpace
  have : ContinuousSMul G X := hXY.continuousSMul
  have : MetrizableSpace X := hXY.metrizableSpace
  obtain ⟨i, r, hri⟩ := hXY
  refine isEquivariantAR_of_metrizableSpace_of_ae ⟨inferInstance, fun Z _ _ _ _ A hA f ↦ ?_⟩
  obtain ⟨F, hF⟩ := hY.exists_extension hA (i.comp f)
  refine ⟨r.comp F, fun a ↦ ?_⟩
  change r (F a.val) = f a
  rw [hF a]
  exact congrArg (fun φ : _root_.EquivariantMap G X X ↦ φ (f a)) hri

/-- Cross-universe equivariant homeomorphism invariance of $G$-ANR. -/
theorem IsEquivariantANR.of_equivariantHomeomorph {X : Type u} {Y : Type w}
    [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hX : IsEquivariantANR G X) (e : EquivariantHomeomorph G X Y) :
    IsEquivariantANR G Y :=
  hX.of_equivariantRetract (IsEquivariantRetract.of_equivariantHomeomorph e.symm)

/-- Cross-universe equivariant homeomorphism invariance of $G$-AR. -/
theorem IsEquivariantAR.of_equivariantHomeomorph {X : Type u} {Y : Type w}
    [_root_.TopologicalSpace X] [_root_.TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hX : IsEquivariantAR G X) (e : EquivariantHomeomorph G X Y) :
    IsEquivariantAR G Y :=
  hX.of_equivariantRetract (IsEquivariantRetract.of_equivariantHomeomorph e.symm)

/-- Every open $G$-invariant subset of a $G$-ANR space is a $G$-ANR space. -/
theorem IsOpen.isEquivariantANR_subMulAction {Y : Type u} [_root_.TopologicalSpace Y]
    [MulAction G Y] (hY : IsEquivariantANR G Y) {U : SubMulAction G Y}
    (hU : IsOpen (U : Set Y)) :
    IsEquivariantANR G U := by
  have : ContinuousSMul G Y := hY.continuousSMul
  have : MetrizableSpace Y := hY.metrizableSpace
  have : MetrizableSpace U := IsEmbedding.subtypeVal.metrizableSpace
  refine isEquivariantANR_of_metrizableSpace_of_ane ⟨inferInstance, fun Z _ _ _ _ A hA f ↦ ?_⟩
  obtain ⟨V, hV_open, hAV, F, hF⟩ :=
    hY.exists_extension hA ((PaperLib.EquivariantMap.subtypeVal G U).comp f)
  let W_set : Set Z := Subtype.val '' (F ⁻¹' (U : Set Y))
  have hW_open : IsOpen W_set := hV_open.isOpenMap_subtypeVal _ (hU.preimage F.continuous)
  have hAW : (A : Set Z) ⊆ W_set := fun z hz ↦
    ⟨⟨z, hAV hz⟩, by
      change F ⟨z, hAV hz⟩ ∈ (U : Set Y)
      rw [hF ⟨z, hz⟩]
      exact (f ⟨z, hz⟩).property, rfl⟩
  have hW_inv : ∀ (g : G) (z : Z), z ∈ W_set → g • z ∈ W_set := by
    rintro g z ⟨v, hv, rfl⟩
    refine ⟨g • v, ?_, rfl⟩
    change F (g • v) ∈ (U : Set Y)
    rw [F.map_smul]
    exact U.smul_mem g hv
  let W : SubMulAction G Z := ⟨W_set, hW_inv⟩
  have hWV : ∀ w : W, w.val ∈ (V : Set Z) := fun w ↦ by
    obtain ⟨v, -, hv⟩ := w.property
    exact hv ▸ v.property
  have hFW : ∀ w : W, F ⟨w.val, hWV w⟩ ∈ (U : Set Y) := fun w ↦ by
    obtain ⟨v, hv, hvw⟩ := w.property
    have hveq : (⟨w.val, hWV w⟩ : V) = v := Subtype.ext hvw.symm
    exact hveq ▸ hv
  refine ⟨W, hW_open, hAW,
    ⟨⟨fun w ↦ ⟨F ⟨w.val, hWV w⟩, hFW w⟩,
        (F.continuous.comp (continuous_subtypeVal.subtype_mk hWV)).subtype_mk _⟩,
      fun g w ↦ Subtype.ext (F.map_smul g ⟨w.val, hWV w⟩)⟩,
    fun a ↦ Subtype.ext (hF a)⟩

end AntonianMardesic

/-! ### 3. Equivariant Homotopy Extension Theorem -/

section HomotopyExtension

private structure TrivialI where
  val : unitInterval

@[instance_reducible]
private def trivialITop : _root_.TopologicalSpace TrivialI :=
  _root_.TopologicalSpace.induced TrivialI.val inferInstance

attribute [local instance] trivialITop

private def trivialIEquiv : TrivialI ≃ₜ unitInterval where
  toFun := TrivialI.val
  invFun := TrivialI.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private lemma trivialI_compact : CompactSpace TrivialI :=
  trivialIEquiv.symm.compactSpace

private lemma trivialI_metrizable : MetrizableSpace TrivialI :=
  trivialIEquiv.isEmbedding.metrizableSpace

@[instance_reducible]
private def trivialIMulAction (G : Type v) [Monoid G] : MulAction G TrivialI where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma trivialI_continuousSMul (G : Type v) [Monoid G] [_root_.TopologicalSpace G] :
    @ContinuousSMul G TrivialI (trivialIMulAction G).toSMul _ trivialITop :=
  @ContinuousSMul.mk G TrivialI (trivialIMulAction G).toSMul _ trivialITop continuous_snd

/-- **Equivariant homotopy extension theorem**: if `X` is a metrizable $G$-space, `A ⊆ X` is a
closed $G$-invariant subset, `Y` is a $G$-ANR space (for a compact topological group `G`), and
`f, g : X → Y` are equivariant maps whose restrictions to `A` are joined by an equivariant homotopy
`H : A × I → Y`, then there exist an open $G$-invariant neighborhood `V ⊇ A` and an equivariant
homotopy `Htilde : V × I → Y` between `f|_V` and `g|_V` extending `H`. -/
theorem IsEquivariantANR.exists_equivariantHomotopy_restrict {G : Type v} {X : Type u} {Y : Type w}
    [Group G] [_root_.TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [_root_.TopologicalSpace X] [MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
    [_root_.TopologicalSpace Y] [MulAction G Y] (hY : IsEquivariantANR G Y)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (f g : _root_.EquivariantMap G X Y)
    (H : EquivariantHomotopy (f.comp (PaperLib.EquivariantMap.subtypeVal G A))
      (g.comp (PaperLib.EquivariantMap.subtypeVal G A))) :
    ∃ (V : SubMulAction G X) (_ : IsOpen (V : Set X)) (hAV : (A : Set X) ⊆ (V : Set X))
      (Htilde : EquivariantHomotopy (f.comp (PaperLib.EquivariantMap.subtypeVal G V))
        (g.comp (PaperLib.EquivariantMap.subtypeVal G V))),
      ∀ (t : unitInterval) (a : A), Htilde (t, ⟨a.val, hAV a.property⟩) = H (t, a) := by
  classical
  have : ContinuousSMul G Y := hY.continuousSMul
  let : CompactSpace TrivialI := trivialI_compact
  let : MetrizableSpace TrivialI := trivialI_metrizable
  let : MulAction G TrivialI := trivialIMulAction G
  have : ContinuousSMul G TrivialI := trivialI_continuousSMul G
  let C₀ : Set (TrivialI × X) := {p | p.1.val = 0}
  let C₁ : Set (TrivialI × X) := {p | p.1.val = 1}
  let C_A : Set (TrivialI × X) := {p | p.2 ∈ (A : Set X)}
  have hC₀ : IsClosed C₀ :=
    isClosed_singleton.preimage (trivialIEquiv.continuous.comp continuous_fst)
  have hC₁ : IsClosed C₁ :=
    isClosed_singleton.preimage (trivialIEquiv.continuous.comp continuous_fst)
  have hC_A : IsClosed C_A := hA.preimage continuous_snd
  let C : SubMulAction G (TrivialI × X) :=
    { carrier := C₀ ∪ C_A ∪ C₁
      smul_mem' := fun h p hp ↦ by
        rcases hp with (hp | hp) | hp
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr (A.smul_mem h hp))
        · exact Or.inr hp }
  have hC_closed : IsClosed (C : Set (TrivialI × X)) := (hC₀.union hC_A).union hC₁
  let h_fun : TrivialI × X → Y := fun p ↦
    if p.1.val = 0 then f p.2
    else if p.1.val = 1 then g p.2
    else if hp : p.2 ∈ (A : Set X) then H (p.1.val, ⟨p.2, hp⟩)
    else f p.2
  have hh_0 : ∀ p ∈ C₀, h_fun p = f p.2 := fun p hp ↦ by simp [h_fun, C₀] at hp ⊢; simp [hp]
  have hh_1 : ∀ p ∈ C₁, h_fun p = g p.2 := fun p hp ↦ by
    have hp1 : p.1.val = 1 := hp
    simp [h_fun, hp1]
  have hh_A : ∀ p (hp : p ∈ C_A), h_fun p = H (p.1.val, ⟨p.2, hp⟩) := fun p hp ↦ by
    have hpA : p.2 ∈ (A : Set X) := hp
    dsimp [h_fun]
    split_ifs with h0 h1
    · have h0' := H.apply_zero ⟨p.2, hpA⟩
      rw [h0]
      exact h0'.symm
    · have h1' := H.apply_one ⟨p.2, hpA⟩
      rw [h1]
      exact h1'.symm
    · rfl
  have hc₀ : ContinuousOn h_fun C₀ :=
    (f.continuous.comp continuous_snd).continuousOn.congr hh_0
  have hc₁ : ContinuousOn h_fun C₁ :=
    (g.continuous.comp continuous_snd).continuousOn.congr hh_1
  have hcA : ContinuousOn h_fun C_A := by
    let ψ : C_A → Y := fun p ↦ H (p.val.1.val, ⟨p.val.2, p.property⟩)
    have hψ : Continuous ψ := H.continuous.comp
      ((trivialIEquiv.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk fun p ↦ p.property))
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hψ.congr fun p ↦ (hh_A p.val p.property).symm)
  have hC_cont : Continuous (fun p : C ↦ h_fun p.val) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((hc₀.union_of_isClosed hcA hC₀ hC_A).union_of_isClosed hc₁ (hC₀.union hC_A) hC₁)
  have hC_smul : ∀ (k : G) (p : C), h_fun (k • p.val) = k • h_fun p.val := fun k p ↦ by
    rcases p.property with (hp | hp) | hp
    · rw [hh_0 (k • p.val) hp, hh_0 p.val hp]
      exact f.map_smul k p.val.2
    · have hkp : k • p.val ∈ C_A := A.smul_mem k hp
      rw [hh_A (k • p.val) hkp, hh_A p.val hp]
      exact H.map_smul p.val.1.val k ⟨p.val.2, hp⟩
    · rw [hh_1 (k • p.val) hp, hh_1 p.val hp]
      exact g.map_smul k p.val.2
  let hMap : _root_.EquivariantMap G C Y := ⟨⟨fun p ↦ h_fun p.val, hC_cont⟩, hC_smul⟩
  obtain ⟨U, hU_open, hCU, htilde, htilde_eq⟩ := hY.exists_extension hC_closed hMap
  have htube : ∀ a : A, ∃ W_a : Set X, IsOpen W_a ∧ a.val ∈ W_a ∧
      (Set.univ : Set TrivialI) ×ˢ W_a ⊆ (U : Set (TrivialI × X)) := fun a ↦ by
    have hsub : (Set.univ : Set TrivialI) ×ˢ ({a.val} : Set X) ⊆ (U : Set (TrivialI × X)) := by
      rintro ⟨t, _⟩ ⟨-, rfl⟩
      exact hCU (Or.inl (Or.inr a.property))
    obtain ⟨U_t, W_a, -, hW_open, hUt_univ, haW, hUW⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hU_open hsub
    exact ⟨W_a, hW_open, haW rfl, fun p hp ↦ @hUW p ⟨hUt_univ (Set.mem_univ p.1), hp.2⟩⟩
  choose W_a hW_open haW hUW using htube
  let W : Set X := ⋃ a : A, W_a a
  have hW_open : IsOpen W := isOpen_iUnion hW_open
  have hAW : (A : Set X) ⊆ W := fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, haW ⟨x, hx⟩⟩
  have hWU : (Set.univ : Set TrivialI) ×ˢ W ⊆ (U : Set (TrivialI × X)) := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact @hUW a (t, x) ⟨Set.mem_univ t, ha⟩
  obtain ⟨V, hV_open, hAV, hVW⟩ := exists_open_subMulAction_subset A hW_open hAW
  have hVU : ∀ (t : unitInterval) (v : V), (⟨t⟩, v.val) ∈ (U : Set (TrivialI × X)) := fun t v ↦
    @hWU (⟨t⟩, v.val) ⟨Set.mem_univ _, hVW v.property⟩
  let Htilde : EquivariantHomotopy (f.comp (PaperLib.EquivariantMap.subtypeVal G V))
      (g.comp (PaperLib.EquivariantMap.subtypeVal G V)) :=
    { toFun := fun p ↦ htilde ⟨(⟨p.1⟩, p.2.val), hVU p.1 p.2⟩
      continuous_toFun := htilde.continuous.comp
        (((trivialIEquiv.symm.continuous.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)).subtype_mk fun p ↦ hVU p.1 p.2)
      map_zero_left := fun v ↦ by
        have hmem : (⟨0⟩, v.val) ∈ (C : Set (TrivialI × X)) := Or.inl (Or.inl rfl)
        change htilde ⟨(⟨0⟩, v.val), hCU hmem⟩ = f v.val
        rw [htilde_eq ⟨(⟨0⟩, v.val), hmem⟩]
        exact hh_0 (⟨0⟩, v.val) rfl
      map_one_left := fun v ↦ by
        have hmem : (⟨1⟩, v.val) ∈ (C : Set (TrivialI × X)) := Or.inr rfl
        change htilde ⟨(⟨1⟩, v.val), hCU hmem⟩ = g v.val
        rw [htilde_eq ⟨(⟨1⟩, v.val), hmem⟩]
        exact hh_1 (⟨1⟩, v.val) rfl
      prop' := fun t k v ↦ htilde.map_smul k ⟨(⟨t⟩, v.val), hVU t v⟩ }
  refine ⟨V, hV_open, hAV, Htilde, fun t a ↦ ?_⟩
  have hmem : (⟨t⟩, a.val) ∈ (C : Set (TrivialI × X)) := Or.inl (Or.inr a.property)
  change htilde ⟨(⟨t⟩, a.val), hCU hmem⟩ = H (t, a)
  rw [htilde_eq ⟨(⟨t⟩, a.val), hmem⟩]
  exact hh_A (⟨t⟩, a.val) a.property

end HomotopyExtension

/-! ### 4. Concrete Nontrivial $G$-AR and $G$-ANR Witnesses -/

section Witnesses

namespace ZMod2Witness

/-- Scoped $\mathbb{Z}/2\mathbb{Z}$ sign action on `ℝ` (`g • x = zmod2Sign g * x`). -/
scoped instance instMulActionZMod2Real : MulAction (Multiplicative (ZMod 2)) ℝ where
  smul g x := zmod2Sign g * x
  one_smul x := by
    change zmod2Sign 1 * x = x
    rw [zmod2Sign_one, one_mul]
  mul_smul g₁ g₂ x := by
    change zmod2Sign (g₁ * g₂) * x = zmod2Sign g₁ * (zmod2Sign g₂ * x)
    rw [zmod2Sign_mul, mul_assoc]

@[grind =]
theorem zmod2_smul_real_def (g : Multiplicative (ZMod 2)) (x : ℝ) :
    g • x = zmod2Sign g * x := rfl

/-- Continuity of the $\mathbb{Z}/2\mathbb{Z}$ sign action on `ℝ`. -/
scoped instance instContinuousSMulZMod2Real : ContinuousSMul (Multiplicative (ZMod 2)) ℝ where
  continuous_smul := continuous_prod_of_discrete_left.mpr fun g ↦ by
    change Continuous fun x : ℝ ↦ zmod2Sign g * x
    exact continuous_const.mul continuous_id

/-- Scoped $\mathbb{Z}/2\mathbb{Z}$ swap action on `Bool`. -/
scoped instance instMulActionZMod2Bool : MulAction (Multiplicative (ZMod 2)) Bool where
  smul g b := if g = 1 then b else !b
  one_smul _ := rfl
  mul_smul g₁ g₂ b := by
    revert g₁ g₂ b
    decide

@[grind =]
theorem zmod2_smul_bool_def (g : Multiplicative (ZMod 2)) (b : Bool) :
    g • b = (if g = 1 then b else !b) := rfl

/-- Continuity of the $\mathbb{Z}/2\mathbb{Z}$ swap action on `Bool`. -/
scoped instance instContinuousSMulZMod2Bool : ContinuousSMul (Multiplicative (ZMod 2)) Bool :=
  ⟨continuous_of_discreteTopology⟩

/-- `ℝ` with the sign action of `Multiplicative (ZMod 2)` is a $G$-AE space. -/
theorem isEquivariantAE_real : IsEquivariantAE (Multiplicative (ZMod 2)) ℝ := by
  refine ⟨inferInstance, fun Z _ _ _ _ A hA f ↦ ?_⟩
  obtain ⟨F₀, hF₀, -⟩ := _root_.TopologicalSpace.dugundji_extension_space hA f.toContinuousMap
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ_sq : σ * σ = 1 := by decide
  let F_fun : Z → ℝ := fun z ↦ (F₀ z - F₀ (σ • z)) / 2
  have hF_cont : Continuous F_fun :=
    ((F₀.continuous.sub (F₀.continuous.comp (continuous_const_smul σ))).div_const 2)
  have hF_smul : ∀ (g : Multiplicative (ZMod 2)) (z : Z), F_fun (g • z) = g • F_fun z := by
    intro g z
    rcases eq_or_ne g 1 with rfl | hg
    · simp
    · obtain rfl : g = σ := eq_ofAdd_one_of_ne_one hg
      rw [zmod2_smul_real_def, zmod2Sign_gen]
      dsimp only [F_fun]
      rw [← mul_smul, hσ_sq, one_smul]
      ring
  refine ⟨⟨⟨F_fun, hF_cont⟩, hF_smul⟩, fun a ↦ ?_⟩
  change (F₀ a.val - F₀ (σ • a.val)) / 2 = f a
  have h1 : F₀ a.val = f a := congrArg (fun φ : C(A, ℝ) ↦ φ a) hF₀
  have h2 : F₀ (σ • a.val) = f (σ • a) := congrArg (fun φ : C(A, ℝ) ↦ φ (σ • a)) hF₀
  have h3 : f (σ • a) = -(f a) := by
    rw [f.map_smul, zmod2_smul_real_def, zmod2Sign_gen, neg_one_mul]
  rw [h1, h2, h3]
  ring

/-- `ℝ` with the sign action of `Multiplicative (ZMod 2)` is a $G$-AR space. -/
theorem isEquivariantAR_real : IsEquivariantAR (Multiplicative (ZMod 2)) ℝ :=
  isEquivariantAR_of_metrizableSpace_of_ae isEquivariantAE_real

/-- `Bool` with the swap action of `Multiplicative (ZMod 2)` is a $G$-ANR space. -/
theorem isEquivariantANR_bool : IsEquivariantANR (Multiplicative (ZMod 2)) Bool := by
  classical
  refine isEquivariantANR_of_metrizableSpace_of_ane ⟨inferInstance, fun Z _ _ _ _ A hA f ↦ ?_⟩
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ_ne : σ ≠ 1 := by decide
  have hσ_sq : σ * σ = 1 := by decide
  have hσ_flip : ∀ a : A, f (σ • a) = !(f a) := fun a ↦ by
    rw [f.map_smul, zmod2_smul_bool_def, ite_eq_right_iff.mpr fun h ↦ absurd h hσ_ne]
  let : MetricSpace Z := _root_.TopologicalSpace.metrizableSpaceMetric Z
  let A_t : Set Z := Subtype.val '' (f ⁻¹' {true})
  let A_f : Set Z := Subtype.val '' (f ⁻¹' {false})
  rcases A_t.eq_empty_or_nonempty with hAt | hAt_ne
  · have : IsEmpty ↥(⊥ : SubMulAction (Multiplicative (ZMod 2)) Z) := ⟨fun x ↦ x.property⟩
    refine ⟨⊥, isOpen_empty, fun z hz ↦ ?_,
        _root_.EquivariantMap.ofIsEmpty (Multiplicative (ZMod 2)) (⊥ : SubMulAction _ Z) Bool,
        fun a ↦ False.elim ?_⟩
    · cases hfa : f ⟨z, hz⟩
      · have hσz : (σ • (⟨z, hz⟩ : A)).val ∈ A_t :=
          ⟨σ • ⟨z, hz⟩, by
            change f (σ • ⟨z, hz⟩) = true
            rw [hσ_flip, hfa]; rfl, rfl⟩
        rw [hAt] at hσz
        exact hσz
      · have hz_t : z ∈ A_t := ⟨⟨z, hz⟩, hfa, rfl⟩
        rw [hAt] at hz_t
        exact hz_t
    · cases hfa : f a
      · have hσa : (σ • a).val ∈ A_t := ⟨σ • a, by
          change f (σ • a) = true
          rw [hσ_flip, hfa]; rfl, rfl⟩
        rw [hAt] at hσa
        exact hσa
      · have ha_t : a.val ∈ A_t := ⟨a, hfa, rfl⟩
        rw [hAt] at ha_t
        exact ha_t
  · have hAt_cl : IsClosed A_t :=
      hA.isClosedMap_subtypeVal _ ((isClosed_discrete {true}).preimage f.continuous)
    have hAf_cl : IsClosed A_f :=
      hA.isClosedMap_subtypeVal _ ((isClosed_discrete {false}).preimage f.continuous)
    have hAf_ne : A_f.Nonempty := by
      obtain ⟨_, ⟨a, ha, rfl⟩⟩ := hAt_ne
      have hfa : f a = true := ha
      exact ⟨(σ • a).val, σ • a, by
        change f (σ • a) = false
        rw [hσ_flip, hfa]; rfl, rfl⟩
    let W_t : Set Z := {z | infDist z A_t < infDist z A_f}
    let W_f : Set Z := {z | infDist z A_f < infDist z A_t}
    have hWt_Wf_disj : ∀ {z : Z}, z ∈ W_t → z ∈ W_f → False := fun {z} h1 h2 ↦ by
      have hlt1 : infDist z A_t < infDist z A_f := h1
      have hlt2 : infDist z A_f < infDist z A_t := h2
      linarith
    have hWt_open : IsOpen W_t :=
      isOpen_lt (continuous_infDist_pt (s := A_t)) (continuous_infDist_pt (s := A_f))
    have hWf_open : IsOpen W_f :=
      isOpen_lt (continuous_infDist_pt (s := A_f)) (continuous_infDist_pt (s := A_t))
    let U_set : Set Z := (W_t ∩ (σ • ·) ⁻¹' W_f) ∪ (W_f ∩ (σ • ·) ⁻¹' W_t)
    have hU_open : IsOpen U_set :=
      (hWt_open.inter (hWf_open.preimage (continuous_const_smul σ))).union
        (hWf_open.inter (hWt_open.preimage (continuous_const_smul σ)))
    have hU_inv : ∀ (g : Multiplicative (ZMod 2)) (z : Z), z ∈ U_set → g • z ∈ U_set := by
      intro g z hz
      rcases eq_or_ne g 1 with rfl | hg
      · simpa using hz
      · obtain rfl : g = σ := eq_ofAdd_one_of_ne_one hg
        have hss : σ • (σ • z) = z := by rw [← mul_smul, hσ_sq, one_smul]
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, by simpa [hss] using h1⟩
        · exact Or.inl ⟨h2, by simpa [hss] using h1⟩
    let U : SubMulAction (Multiplicative (ZMod 2)) Z := ⟨U_set, hU_inv⟩
    have hdisj_At_Af : Disjoint A_t A_f := by
      rw [Set.disjoint_left]
      rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, heq⟩
      have h12 : a₁ = a₂ := Subtype.ext heq.symm
      rw [h12] at ha₁
      have htf : (true : Bool) = false := (Set.mem_singleton_iff.mp ha₁).symm.trans
        (Set.mem_singleton_iff.mp ha₂)
      exact Bool.noConfusion htf
    have hAt_Wt : A_t ⊆ W_t := fun z hz ↦ by
      have hd0 : infDist z A_t = 0 := infDist_zero_of_mem hz
      have hnot : z ∉ A_f := fun h ↦ Set.disjoint_left.mp hdisj_At_Af hz h
      have hdpos : 0 < infDist z A_f := (hAf_cl.notMem_iff_infDist_pos hAf_ne).mp hnot
      change infDist z A_t < infDist z A_f
      linarith
    have hAf_Wf : A_f ⊆ W_f := fun z hz ↦ by
      have hd0 : infDist z A_f = 0 := infDist_zero_of_mem hz
      have hnot : z ∉ A_t := fun h ↦ Set.disjoint_left.mp hdisj_At_Af h hz
      have hdpos : 0 < infDist z A_t := (hAt_cl.notMem_iff_infDist_pos hAt_ne).mp hnot
      change infDist z A_f < infDist z A_t
      linarith
    have hAU : (A : Set Z) ⊆ (U : Set Z) := fun z hz ↦ by
      cases hfa : f ⟨z, hz⟩
      · exact Or.inr ⟨hAf_Wf ⟨⟨z, hz⟩, hfa, rfl⟩,
          hAt_Wt ⟨σ • ⟨z, hz⟩, by
            change f (σ • ⟨z, hz⟩) = true
            rw [hσ_flip, hfa]; rfl, rfl⟩⟩
      · exact Or.inl ⟨hAt_Wt ⟨⟨z, hz⟩, hfa, rfl⟩,
          hAf_Wf ⟨σ • ⟨z, hz⟩, by
            change f (σ • ⟨z, hz⟩) = false
            rw [hσ_flip, hfa]; rfl, rfl⟩⟩
    let F_fun : U → Bool := fun u ↦ if u.val ∈ W_t then true else false
    have hWt_U_open : IsOpen {u : U | u.val ∈ W_t} := hWt_open.preimage continuous_subtypeVal
    have hWf_U_open : IsOpen {u : U | u.val ∉ W_t} := by
      have heq : {u : U | u.val ∉ W_t} = {u : U | u.val ∈ W_f} := by
        ext u
        rcases u.property with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp [h1, show u.val ∉ W_f from fun h ↦ hWt_Wf_disj h1 h]
        · simp [show u.val ∉ W_t from fun h ↦ hWt_Wf_disj h h1, h1]
      rw [heq]
      exact hWf_open.preimage continuous_subtypeVal
    have hF_cont : Continuous F_fun := by
      rw [continuous_def]
      intro s _
      have hs : F_fun ⁻¹' s =
          ({u : U | u.val ∈ W_t} ∩ (if true ∈ s then Set.univ else ∅)) ∪
          ({u : U | u.val ∉ W_t} ∩ (if false ∈ s then Set.univ else ∅)) := by
        ext u
        by_cases hu : u.val ∈ W_t
        · simp [F_fun, hu]
        · simp [F_fun, hu]
      rw [hs]
      exact (hWt_U_open.inter (by split_ifs <;> simp)).union
        (hWf_U_open.inter (by split_ifs <;> simp))
    have hF_smul : ∀ (g : Multiplicative (ZMod 2)) (u : U), F_fun (g • u) = g • F_fun u := by
      intro g u
      rcases eq_or_ne g 1 with rfl | hg
      · simp
      · obtain rfl : g = σ := eq_ofAdd_one_of_ne_one hg
        rw [zmod2_smul_bool_def, ite_eq_right_iff.mpr fun h ↦ absurd h hσ_ne]
        dsimp [F_fun]
        rcases u.property with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hnot : σ • u.val ∉ W_t := fun h ↦ hWt_Wf_disj h h2
          simp [h1, hnot]
        · have hnot : u.val ∉ W_t := fun h ↦ hWt_Wf_disj h h1
          have h2' : σ • u.val ∈ W_t := h2
          simp [h2', hnot]
    refine ⟨U, hU_open, hAU, ⟨⟨F_fun, hF_cont⟩, hF_smul⟩, fun a ↦ ?_⟩
    dsimp [F_fun]
    cases hfa : f a
    · have hnot : a.val ∉ W_t := fun h ↦ hWt_Wf_disj h (hAf_Wf ⟨a, hfa, rfl⟩)
      simp [hnot]
    · simp [hAt_Wt ⟨a, hfa, rfl⟩]

/-- `Bool` with the swap action of `Multiplicative (ZMod 2)` is not a $G$-AR space. -/
theorem not_isEquivariantAR_bool : ¬ IsEquivariantAR (Multiplicative (ZMod 2)) Bool := by
  intro hAR
  let e_fun : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hinj : Function.Injective e_fun := by
    rintro (_ | _) (_ | _) h <;> simp [e_fun] at h ⊢ <;> norm_num at h
  have he_smul : ∀ (g : Multiplicative (ZMod 2)) (b : Bool),
      e_fun (g • b) = g • e_fun b := by
    intro g b
    rcases eq_or_ne g 1 with rfl | hg
    · simp
    · obtain rfl := eq_ofAdd_one_of_ne_one hg
      have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      cases b <;> simp [e_fun, zmod2_smul_bool_def, hne, zmod2_smul_real_def, zmod2Sign_gen]
  let e : _root_.EquivariantMap (Multiplicative (ZMod 2)) Bool ℝ :=
    ⟨⟨e_fun, continuous_of_discreteTopology⟩, he_smul⟩
  have he_cl : IsClosedEmbedding e :=
    (continuous_of_discreteTopology.isClosedEmbedding hinj)
  obtain ⟨r, _⟩ := hAR.2.2 he_cl
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ_ne : σ ≠ 1 := by decide
  have hσ_fix : σ • (0 : ℝ) = 0 := by
    rw [zmod2_smul_real_def, mul_zero]
  have hfix : σ • r 0 = r 0 := by
    rw [← r.map_smul, hσ_fix]
  rw [zmod2_smul_bool_def, ite_eq_right_iff.mpr fun h ↦ absurd h hσ_ne] at hfix
  cases r 0 <;> simp at hfix

end ZMod2Witness

/-- Nontrivial positive witness for `PaperLib.TopologicalSpace.IsEquivariantAR`. -/
theorem exists_nontrivial_isEquivariantAR :
    ∃ (G X : Type) (_ : Group G) (_ : _root_.TopologicalSpace G) (_ : CompactSpace G)
      (_ : _root_.TopologicalSpace X) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ IsEquivariantAR G X :=
  ⟨Multiplicative (ZMod 2), ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    ZMod2Witness.instMulActionZMod2Real, nontrivial_zmod2, inferInstance,
    ZMod2Witness.isEquivariantAR_real⟩

/-- Nontrivial witness separating `IsEquivariantANR` from `IsEquivariantAR`. -/
theorem exists_nontrivial_isEquivariantANR_not_ar :
    ∃ (G X : Type) (_ : Group G) (_ : _root_.TopologicalSpace G) (_ : CompactSpace G)
      (_ : _root_.TopologicalSpace X) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ IsEquivariantANR G X ∧ ¬ IsEquivariantAR G X :=
  ⟨Multiplicative (ZMod 2), Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    ZMod2Witness.instMulActionZMod2Bool, nontrivial_zmod2, inferInstance,
    ZMod2Witness.isEquivariantANR_bool, ZMod2Witness.not_isEquivariantAR_bool⟩

end Witnesses

end PaperLib.TopologicalSpace
