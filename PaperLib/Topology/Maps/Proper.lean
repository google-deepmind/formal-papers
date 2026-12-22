module

public import TauCeti.Topology.Maps.Proper.Metric
public import TauCeti.Topology.Maps.Proper.SecondCountable

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Maps.IsEmpty
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper Maps: Products, Fiber Products, Separation Transfer, and Coercivity

This module bridges and extends `TauCeti.Topology.Maps.Proper.*` and `TauCeti.Topology.Maps.IsEmpty`
across four core themes in the general and metric theory of Bourbaki-proper maps (`IsProperMap`):

1. **Indexed products and unconditional product characterizations**: projection of properness from
   `Pi.map f` to individual factors with nonempty complementary factors (`IsProperMap.of_pi_map`),
   the nonempty indexed-product equivalence (`isProperMap_pi_map_iff`), properness out of empty
   spaces (`IsProperMap.of_isEmpty`), and unconditional empty-or-proper equivalences for binary and
   indexed products (`isProperMap_prodMap_iff_isEmpty_or`, `isProperMap_pi_map_iff_isEmpty_or`).
2. **Separation-free topological fiber products**: base change of proper maps in topological
   pullbacks `{q : X × Y // f q.1 = g q.2}` without any Hausdorff or diagonal-closedness
   assumptions (`IsProperMap.fiberProd_fst`, `IsProperMap.fiberProd_base`, complementing
   `TauCeti`'s `IsProperMap.pullback_snd`).
3. **Local compactness reflection, separation preservation, and metrizability**: reflection of
   `WeaklyLocallyCompactSpace` and `LocallyCompactSpace` to the domain of an arbitrary proper map
   (`IsProperMap.weaklyLocallyCompactSpace_of_codomain`,
   `IsProperMap.locallyCompactSpace_of_codomain`), preservation of `T1Space`, `T2Space`,
   `RegularSpace`, `T3Space`, `NormalSpace`, `T4Space`, `WeaklyLocallyCompactSpace`, and
   `LocallyCompactSpace` along proper surjections via kernel images (`IsProperMap.t1Space`,
   `IsProperMap.t2Space`, `IsProperMap.regularSpace`, `IsProperMap.t3Space`,
   `IsProperMap.normalSpace`, `IsProperMap.t4Space`, `IsProperMap.weaklyLocallyCompactSpace`,
   `IsProperMap.locallyCompactSpace`), and metrizability transfer from second-countable `T₃` and
   separable metrizable domains (`IsProperMap.metrizableSpace`,
   `IsProperMap.metrizableSpace_of_separableSpace`).
4. **Metric coboundedness, bounded preimages, and norm coercivity**: characterizations of proper
   maps between proper metric and normed spaces via `Bornology.cobounded`, bounded preimages, and
   norm coercivity (`isProperMap_iff_tendsto_cobounded`, `isProperMap_iff_isBounded_preimage`,
   `AntilipschitzWith.isProperMap`, `IsClosed.image_of_isBounded_inter_preimage`,
   `isProperMap_iff_tendsto_norm_cocompact_atTop`, `isProperMap_iff_tendsto_norm_cobounded_atTop`,
   `IsProperMap.of_norm_sub_le`), together with concrete nontrivial witnesses on `ℝ`
   (`isProperMap_sq_real`, `not_isProperMap_const_zero_real`, `exists_isProperMap_nontrivial`,
   `exists_not_isProperMap_nontrivial`).

## Main declarations

- `IsProperMap.of_isEmpty`, `IsProperMap.of_pi_map`, `isProperMap_pi_map_iff`,
  `isProperMap_prodMap_iff_isEmpty_or`, `isProperMap_pi_map_iff_isEmpty_or`: empty-domain properness
  and indexed/unconditional product characterizations.
- `IsProperMap.fiberProd_fst`, `IsProperMap.fiberProd_base`:
  separation-free proper base change in topological fiber products.
- `IsProperMap.weaklyLocallyCompactSpace_of_codomain`,
  `IsProperMap.locallyCompactSpace_of_codomain`: reflection of weak local compactness and local
  compactness along arbitrary proper maps.
- `IsProperMap.t1Space`, `IsProperMap.t2Space`, `IsProperMap.regularSpace`, `IsProperMap.t3Space`,
  `IsProperMap.normalSpace`, `IsProperMap.t4Space`, `IsProperMap.weaklyLocallyCompactSpace`,
  `IsProperMap.locallyCompactSpace`, `IsProperMap.metrizableSpace`,
  `IsProperMap.metrizableSpace_of_separableSpace`: preservation of separation axioms, local
  compactness, and metrizability along proper surjections.
- `isProperMap_iff_tendsto_cobounded`, `isProperMap_iff_isBounded_preimage`,
  `AntilipschitzWith.isProperMap`, `IsClosed.image_of_isBounded_inter_preimage`,
  `isProperMap_iff_tendsto_norm_cocompact_atTop`, `isProperMap_iff_tendsto_norm_cobounded_atTop`,
  `IsProperMap.of_norm_sub_le`: metric coboundedness, bounded-preimage, antilipschitz, and
  norm-coercivity criteria together with bounded norm perturbations.
- `isProperMap_sq_real`, `not_isProperMap_const_zero_real`, `exists_isProperMap_nontrivial`,
  `exists_not_isProperMap_nontrivial`: concrete positive and negative properness witnesses on `ℝ`.
-/

public section

open Filter Function Set Topology TopologicalSpace

/-! ### Indexed products and unconditional product characterizations -/

section Products

/-- Every map out of an empty topological space is proper. -/
theorem IsProperMap.of_isEmpty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty X] (f : X → Y) : IsProperMap f :=
  (Topology.IsClosedEmbedding.of_isEmpty f).isProperMap

/-- If an indexed product map `Pi.map f` is proper and every factor other than `i` has a nonempty
domain, then the `i`-th factor `f i` is proper. No separation axiom is required. -/
theorem IsProperMap.of_pi_map {ι : Type*} {X Y : ι → Type*} [∀ j, TopologicalSpace (X j)]
    [∀ j, TopologicalSpace (Y j)] {f : ∀ j, X j → Y j} {i : ι}
    (h : IsProperMap (Pi.map f)) (hne : ∀ j, j ≠ i → Nonempty (X j)) : IsProperMap (f i) := by
  classical
  by_cases hXi : IsEmpty (X i)
  · exact IsProperMap.of_isEmpty (f i)
  · have hall : ∀ j, Nonempty (X j) := fun j ↦
      if hji : j = i then hji ▸ not_isEmpty_iff.mp hXi else hne j hji
    let x₀ : ∀ j, X j := fun j ↦ (hall j).some
    let s : X i → ∀ j, X j := Function.update x₀ i
    have hs : Continuous s := continuous_pi fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simpa only [s, Function.update_self] using continuous_id'
      · simpa only [s, Function.update_of_ne hj] using continuous_const
    have hcomp : (fun x ↦ Pi.map f (s x) i) = f i := by
      ext x
      simp [s]
    rw [isProperMap_iff_ultrafilter] at h ⊢
    refine ⟨hcomp ▸ (continuous_apply i).comp (h.1.comp hs), fun 𝒰 yi hyi ↦ ?_⟩
    have hmap : Tendsto (Pi.map f) (𝒰.map s) (𝓝 (Function.update (Pi.map f x₀) i yi)) := by
      rw [Ultrafilter.coe_map, tendsto_map'_iff, tendsto_pi_nhds]
      intro j
      by_cases hj : j = i
      · subst hj
        simpa only [Function.comp_def, s, Pi.map_apply, Function.update_self] using hyi
      · simpa only [Function.comp_def, s, Pi.map_apply, Function.update_of_ne hj] using
          tendsto_const_nhds
    obtain ⟨x', hx'y, hle⟩ := h.2 hmap
    refine ⟨x' i, ?_, ?_⟩
    · simpa only [Pi.map_apply, Function.update_self] using congrFun hx'y i
    · have heval := ((continuous_apply i).tendsto x').mono_left hle
      rw [Ultrafilter.coe_map, tendsto_map'_iff] at heval
      simpa only [Function.comp_def, s, Function.update_self, Tendsto, Filter.map_id'] using heval

/-- For nonempty factor domains, an indexed product map `Pi.map f` is proper if and only if every
factor `f i` is proper. -/
@[simp]
theorem isProperMap_pi_map_iff {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (X i)] {f : ∀ i, X i → Y i} :
    IsProperMap (Pi.map f) ↔ ∀ i, IsProperMap (f i) :=
  ⟨fun h _ ↦ h.of_pi_map fun _ _ ↦ inferInstance, IsProperMap.pi_map⟩

/-- Unconditional binary product characterization: `Prod.map f g` is proper if and only if either
source factor is empty or both `f` and `g` are proper. -/
theorem isProperMap_prodMap_iff_isEmpty_or {X Y Z W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W] {f : X → Y} {g : Z → W} :
    IsProperMap (Prod.map f g) ↔ IsEmpty X ∨ IsEmpty Z ∨ (IsProperMap f ∧ IsProperMap g) := by
  by_cases hX : IsEmpty X
  · exact iff_of_true (IsProperMap.of_isEmpty (Prod.map f g)) (.inl hX)
  · have : Nonempty X := not_isEmpty_iff.mp hX
    by_cases hZ : IsEmpty Z
    · exact iff_of_true (IsProperMap.of_isEmpty (Prod.map f g)) (.inr (.inl hZ))
    · have : Nonempty Z := not_isEmpty_iff.mp hZ
      simp only [hX, hZ, false_or, isProperMap_prodMap_iff]

/-- Unconditional indexed product characterization: `Pi.map f` is proper if and only if some factor
domain is empty or every factor `f i` is proper. -/
theorem isProperMap_pi_map_iff_isEmpty_or {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] {f : ∀ i, X i → Y i} :
    IsProperMap (Pi.map f) ↔ (∃ i, IsEmpty (X i)) ∨ ∀ i, IsProperMap (f i) := by
  by_cases hE : ∃ i, IsEmpty (X i)
  · rcases hE with ⟨i, hi⟩
    have : IsEmpty (∀ j, X j) := ⟨fun x ↦ hi.false (x i)⟩
    exact iff_of_true (IsProperMap.of_isEmpty (Pi.map f)) (.inl ⟨i, hi⟩)
  · have : ∀ i, Nonempty (X i) := fun i ↦ not_isEmpty_iff.mp fun hi ↦ hE ⟨i, hi⟩
    simp only [hE, false_or, isProperMap_pi_map_iff]

end Products

/-! ### Separation-free base change in topological fiber products -/

section FiberProduct

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Base change of a proper map along an arbitrary continuous map: if `f : X → Z` is continuous
and `g : Y → Z` is proper, then the first projection from the topological fiber product
`{q : X × Y // f q.1 = g q.2}` to `X` is proper, with no separation assumptions on `X`, `Y`, or
`Z`. -/
theorem IsProperMap.fiberProd_fst {f : X → Z} {g : Y → Z} (hf : Continuous f)
    (hg : IsProperMap g) : IsProperMap (fun q : {q : X × Y // f q.1 = g q.2} ↦ q.val.1) := by
  have hj : IsEmbedding (fun x : X ↦ (x, f x)) :=
    .of_comp (continuous_id.prodMk hf) continuous_fst .id
  refine (isProperMap_id.prodMap hg).of_isEmbedding_of_range_eq
    IsEmbedding.subtypeVal.isInducing hj ?_ ?_
  · ext q <;> simp [q.property]
  · ext ⟨x, y⟩
    simp [eq_comm]

/-- If both `f : X → Z` and `g : Y → Z` are proper, then the composite map
`q ↦ f q.1.1` from the topological fiber product `{q : X × Y // f q.1 = g q.2}` to the base `Z` is
proper, with no separation assumptions on `X`, `Y`, or `Z`. -/
theorem IsProperMap.fiberProd_base {f : X → Z} {g : Y → Z} (hf : IsProperMap f)
    (hg : IsProperMap g) : IsProperMap (fun q : {q : X × Y // f q.1 = g q.2} ↦ f q.val.1) :=
  hf.comp (hg.fiberProd_fst hf.continuous)

end FiberProduct

/-! ### Local compactness reflection, separation preservation, and metrizability -/

section SeparationAndLocalCompactness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Along a surjective closed map, separated neighborhoods of preimages descend to separated
neighborhoods in the target via `Set.kernImage`. -/
private lemma separatedNhds_of_preimage (hclosed : IsClosedMap f) (hsurj : Surjective f)
    {s t : Set Y} (hsep : SeparatedNhds (f ⁻¹' s) (f ⁻¹' t)) : SeparatedNhds s t := by
  rcases hsep with ⟨U, V, hUo, hVo, hsU, htV, hUV⟩
  refine ⟨kernImage f U, kernImage f V, isClosedMap_iff_kernImage.mp hclosed hUo,
    isClosedMap_iff_kernImage.mp hclosed hVo, subset_kernImage_iff.mpr hsU,
    subset_kernImage_iff.mpr htV, disjoint_left.mpr fun y hyU hyV ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact disjoint_left.mp hUV (hyU rfl) (hyV rfl)

/-- Weak local compactness reflects to the domain of any proper map, without surjectivity or
separation assumptions. -/
theorem IsProperMap.weaklyLocallyCompactSpace_of_codomain [WeaklyLocallyCompactSpace Y]
    (hf : IsProperMap f) : WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x :=
    let ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds (f x)
    ⟨f ⁻¹' K, hf.isCompact_preimage hKc, hf.continuous.continuousAt hKx⟩

/-- If the codomain of a proper map is weakly locally compact and the domain is `R₁`, then the
domain is locally compact. -/
theorem IsProperMap.locallyCompactSpace_of_codomain [WeaklyLocallyCompactSpace Y] [R1Space X]
    (hf : IsProperMap f) : LocallyCompactSpace X := by
  have := hf.weaklyLocallyCompactSpace_of_codomain
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- A proper surjective map from a `T₁` space has a `T₁` codomain. -/
theorem IsProperMap.t1Space [T1Space X] (hf : IsProperMap f) (hsurj : Surjective f) :
    T1Space Y where
  t1 y := by
    obtain ⟨x, rfl⟩ := hsurj y
    simpa only [image_singleton] using hf.isClosedMap {x} isClosed_singleton

/-- Henriksen–Isbell theorem for Hausdorffness: a proper surjective map from a `T₂` space has a
`T₂` codomain. -/
theorem IsProperMap.t2Space [T2Space X] (hf : IsProperMap f) (hsurj : Surjective f) :
    T2Space Y where
  t2 {y₁ y₂} hne := by
    have hsep : SeparatedNhds {y₁} {y₂} :=
      separatedNhds_of_preimage hf.isClosedMap hsurj
        (SeparatedNhds.of_isCompact_isCompact (hf.isCompact_preimage isCompact_singleton)
          (hf.isCompact_preimage isCompact_singleton)
          ((disjoint_singleton.mpr hne).preimage f))
    rcases hsep with ⟨U, V, hUo, hVo, hy₁, hy₂, hUV⟩
    exact ⟨U, V, hUo, hVo, singleton_subset_iff.mp hy₁, singleton_subset_iff.mp hy₂, hUV⟩

/-- A proper surjective map from a regular space has a regular codomain. -/
theorem IsProperMap.regularSpace [RegularSpace X] (hf : IsProperMap f) (hsurj : Surjective f) :
    RegularSpace Y where
  regular {s y} hs hy := by
    have hsep : SeparatedNhds s {y} :=
      (separatedNhds_of_preimage hf.isClosedMap hsurj
        (SeparatedNhds.of_isCompact_isClosed (hf.isCompact_preimage isCompact_singleton)
          (hs.preimage hf.continuous) ((disjoint_singleton_left.mpr hy).preimage f))).symm
    simpa only [nhdsSet_singleton] using hsep.disjoint_nhdsSet

/-- A proper surjective map from a `T₃` space has a `T₃` codomain. -/
theorem IsProperMap.t3Space [T3Space X] (hf : IsProperMap f) (hsurj : Surjective f) :
    T3Space Y := by
  have := hf.t1Space hsurj
  have := hf.regularSpace hsurj
  infer_instance

/-- A proper surjective map from a normal space has a normal codomain. -/
theorem IsProperMap.normalSpace [NormalSpace X] (hf : IsProperMap f) (hsurj : Surjective f) :
    NormalSpace Y where
  normal _ _ hs ht hst :=
    separatedNhds_of_preimage hf.isClosedMap hsurj
      (normal_separation (hs.preimage hf.continuous) (ht.preimage hf.continuous)
        (hst.preimage f))

/-- A proper surjective map from a `T₄` space has a `T₄` codomain. -/
theorem IsProperMap.t4Space [T4Space X] (hf : IsProperMap f) (hsurj : Surjective f) :
    T4Space Y := by
  have := hf.t1Space hsurj
  have := hf.normalSpace hsurj
  infer_instance

/-- A proper surjective map preserves weak local compactness, without any separation axioms on
either space. -/
theorem IsProperMap.weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace X] (hf : IsProperMap f)
    (hsurj : Surjective f) : WeaklyLocallyCompactSpace Y where
  exists_compact_mem_nhds y := by
    obtain ⟨K, hKc, hKint⟩ := exists_compact_superset (hf.isCompact_preimage isCompact_singleton)
    refine ⟨f '' K, hKc.image hf.continuous, ?_⟩
    refine mem_of_superset
      ((isClosedMap_iff_kernImage.mp hf.isClosedMap isOpen_interior).mem_nhds
        (subset_kernImage_iff.mpr hKint (mem_singleton y)))
      fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj z
    exact mem_image_of_mem f (interior_subset (hz rfl))

/-- A proper surjective map from a weakly locally compact Hausdorff space has a locally compact
codomain. -/
theorem IsProperMap.locallyCompactSpace [WeaklyLocallyCompactSpace X] [T2Space X]
    (hf : IsProperMap f) (hsurj : Surjective f) : LocallyCompactSpace Y := by
  have := hf.weaklyLocallyCompactSpace hsurj
  have := hf.t2Space hsurj
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Smirnov–Urysohn metrizability transfer for proper surjections: a proper surjective image of a
second-countable `T₃` space is metrizable. -/
theorem IsProperMap.metrizableSpace [SecondCountableTopology X] [T3Space X] (hf : IsProperMap f)
    (hsurj : Surjective f) : MetrizableSpace Y := by
  have := hf.secondCountableTopology hsurj
  have := hf.t3Space hsurj
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable Y

/-- A proper surjective image of a separable metrizable space is metrizable. -/
theorem IsProperMap.metrizableSpace_of_separableSpace [SeparableSpace X] [MetrizableSpace X]
    (hf : IsProperMap f) (hsurj : Surjective f) : MetrizableSpace Y := by
  let : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have : (uniformity X).IsCountablyGenerated :=
    pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact hf.metrizableSpace hsurj

end SeparationAndLocalCompactness

/-! ### Metric coboundedness, bounded preimages, and norm coercivity -/

section MetricCobounded

variable {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
  {f : X → Y}

/-- Between a proper pseudometric space `X` and a proper metric space `Y`, a map `f : X → Y` is
proper if and only if it is continuous and tends to `Bornology.cobounded Y` along
`Bornology.cobounded X`. -/
theorem isProperMap_iff_tendsto_cobounded :
    IsProperMap f ↔ Continuous f ∧ Tendsto f (Bornology.cobounded X) (Bornology.cobounded Y) := by
  rw [Metric.cobounded_eq_cocompact, Metric.cobounded_eq_cocompact,
    isProperMap_iff_tendsto_cocompact]

/-- Between a proper pseudometric space `X` and a proper metric space `Y`, a map `f : X → Y` is
proper if and only if it is continuous and the preimage of every bounded set is bounded. -/
theorem isProperMap_iff_isBounded_preimage :
    IsProperMap f ↔
      Continuous f ∧ ∀ s : Set Y, Bornology.IsBounded s → Bornology.IsBounded (f ⁻¹' s) := by
  rw [isProperMap_iff_tendsto_cobounded]
  refine and_congr_right' ?_
  rw [tendsto_def, compl_surjective.forall]
  simp_rw [preimage_compl, ← Bornology.isBounded_def]

end MetricCobounded

section MetricProperDomain

variable {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X] [MetricSpace Y] {f : X → Y}

/-- Every continuous `AntilipschitzWith` map from a proper pseudometric space into a metric space
is proper. -/
theorem AntilipschitzWith.isProperMap {K : NNReal} (hf : AntilipschitzWith K f)
    (hcont : Continuous f) : IsProperMap f :=
  isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun _ hC ↦
    Metric.isCompact_of_isClosed_isBounded (hC.isClosed.preimage hcont)
      (hf.isBounded_preimage hC.isBounded)⟩

/-- If `S` is a closed subset of a proper pseudometric space `X`, `f : X → Y` is continuous on `S`
into a metric space `Y`, and `S ∩ f ⁻¹' B` is bounded whenever `B ⊆ Y` is bounded, then `f '' S`
is closed in `Y`. -/
theorem IsClosed.image_of_isBounded_inter_preimage {S : Set X} (hS : IsClosed S)
    (hcont : ContinuousOn f S)
    (hbdd : ∀ B : Set Y, Bornology.IsBounded B → Bornology.IsBounded (S ∩ f ⁻¹' B)) :
    IsClosed (f '' S) :=
  hS.image_of_isCompact_inter_preimage hcont Subset.rfl fun K hK ↦
    Metric.isCompact_of_isClosed_isBounded
      (hcont.preimage_isClosed_of_isClosed hS hK.isClosed) (hbdd K hK.isBounded)

end MetricProperDomain

section NormCoercive

/-- A map `f : X → F` from a topological space `X` into a proper normed additive group `F` is
proper if and only if it is continuous and `x ↦ ‖f x‖` tends to `Filter.atTop` along
`Filter.cocompact X`. -/
theorem isProperMap_iff_tendsto_norm_cocompact_atTop {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [ProperSpace F] {f : X → F} :
    IsProperMap f ↔ Continuous f ∧ Tendsto (fun x ↦ ‖f x‖) (cocompact X) atTop := by
  rw [isProperMap_iff_tendsto_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]

/-- A map `f : E → F` between proper normed additive groups is proper if and only if it is
continuous and norm-coercive (`‖f x‖ → ∞` along `Bornology.cobounded E`). -/
theorem isProperMap_iff_tendsto_norm_cobounded_atTop {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup F] [ProperSpace F] {f : E → F} :
    IsProperMap f ↔ Continuous f ∧ Tendsto (fun x ↦ ‖f x‖) (Bornology.cobounded E) atTop := by
  rw [Metric.cobounded_eq_cocompact, isProperMap_iff_tendsto_norm_cocompact_atTop]

/-- A continuous map `g : X → F` into a proper normed additive group at uniformly bounded norm
difference `‖f x - g x‖ ≤ C` from a proper map `f` is proper. -/
theorem IsProperMap.of_norm_sub_le {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [ProperSpace F] {f g : X → F} {C : ℝ} (hf : IsProperMap f) (hg : Continuous g)
    (hfg : ∀ x, ‖f x - g x‖ ≤ C) : IsProperMap g :=
  hf.of_dist_le hg fun x ↦ by simpa only [dist_eq_norm] using hfg x

end NormCoercive

/-! ### Concrete witnesses on `ℝ` -/

section RealWitnesses

/-- The squaring map `x ↦ x ^ 2` on `ℝ` is a proper map. -/
theorem isProperMap_sq_real : IsProperMap (fun x : ℝ ↦ x ^ 2) := by
  simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using TauCeti.isProperMap_norm_sq_sub (0 : ℝ)

/-- The constant zero map `ℝ → ℝ` is not proper because `ℝ` is noncompact. -/
theorem not_isProperMap_const_zero_real : ¬ IsProperMap (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨C, hC⟩ :=
    (h.isCompact_preimage (isCompact_singleton (x := (0 : ℝ)))).isBounded.exists_norm_le
  have hle : ‖(|C| + 1 : ℝ)‖ ≤ C := hC (|C| + 1) (mem_singleton 0)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [le_abs_self C]

/-- Non-vacuity witness: there exist nontrivial topological spaces `X`, `Y` and a non-injective
proper map `f : X → Y`. -/
theorem exists_isProperMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y),
      ¬ Injective f ∧ IsProperMap f := by
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun x ↦ x ^ 2, ?_,
    isProperMap_sq_real⟩
  intro hinj
  have h1 : (-1 : ℝ) = 1 := hinj (by norm_num)
  linarith

/-- Non-tautology witness: there exist nontrivial topological spaces `X`, `Y` and a continuous map
`f : X → Y` that is not proper. -/
theorem exists_not_isProperMap_nontrivial :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y),
      Continuous f ∧ ¬ IsProperMap f :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ 0,
    continuous_const, not_isProperMap_const_zero_real⟩

end RealWitnesses
