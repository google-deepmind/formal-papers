module

public import PaperLib.Topology.Connected.Continuum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import TauCeti.Topology.Circle.Metric
import TauCeti.Topology.Frontier

/-!
# Unicoherent Spaces and Weakly Monotone Circle Parametrizations

This module develops unicoherent topological spaces (`TopologicalSpace.IsUnicoherentSpace`) and
weakly monotone circle parametrizations (`TopologicalSpace.IsWeaklyMonotoneCircleParam`) of compact
subsets and Jordan curves:

1. **Unicoherent spaces**: invariance under homeomorphisms, preservation under closed monotone
   surjections (and monotone surjections from compact spaces onto Hausdorff spaces), unicoherence
   of connected conditionally complete densely linearly ordered spaces (`ℝ` and `unitInterval`),
   and failure of unicoherence on `Circle` and `UnitAddCircle`.
2. **Weakly monotone circle parametrizations**: uniform limits of homeomorphisms `Circle ≃ₜ Γ`,
   compactness and range-equality in uniform and metric spaces, post-homeomorphism invariance,
   failure for constant maps, and preconnectedness of point fibers (`HasPreconnectedFibers` and
   corestricted `IsMonotoneSurjection`).

## Main declarations

- `TopologicalSpace.IsUnicoherentSpace`, `TopologicalSpace.isUnicoherentSpace_iff`,
  `TopologicalSpace.IsUnicoherentSpace.connectedSpace`,
  `TopologicalSpace.IsUnicoherentSpace.isConnected_inter`: unicoherent spaces and intersection
  connectedness for closed connected binary covers.
- `Homeomorph.isUnicoherentSpace_iff`,
  `TopologicalSpace.IsUnicoherentSpace.of_isClosedMonotoneSurjection`,
  `TopologicalSpace.IsUnicoherentSpace.of_isMonotoneSurjection_compact_t2`: homeomorphism
  invariance and preservation along closed monotone surjections.
- `TopologicalSpace.isUnicoherentSpace_of_conditionallyCompleteLinearOrder`,
  `TopologicalSpace.isUnicoherentSpace_real`, `TopologicalSpace.isUnicoherentSpace_unitInterval`,
  `TopologicalSpace.not_isUnicoherentSpace_circle`,
  `TopologicalSpace.not_isUnicoherentSpace_unitAddCircle`,
  `TopologicalSpace.exists_nontrivial_isUnicoherentSpace`,
  `TopologicalSpace.exists_nontrivial_not_isUnicoherentSpace`: order-topological examples, circle
  counterexamples, and `Nontrivial` witnesses.
- `TopologicalSpace.IsWeaklyMonotoneCircleParam`,
  `TopologicalSpace.isWeaklyMonotoneCircleParam_iff`, `Homeomorph.isWeaklyMonotoneCircleParam`,
  `TopologicalSpace.isWeaklyMonotoneCircleParam_id`,
  `TopologicalSpace.IsWeaklyMonotoneCircleParam.isCompact`,
  `TopologicalSpace.IsWeaklyMonotoneCircleParam.apply_mem`,
  `TopologicalSpace.IsWeaklyMonotoneCircleParam.range_eq`,
  `TopologicalSpace.IsWeaklyMonotoneCircleParam.comp_homeomorph`,
  `TopologicalSpace.not_isWeaklyMonotoneCircleParam_const`,
  `TopologicalSpace.IsWeaklyMonotoneCircleParam.hasPreconnectedFibers`,
  `TopologicalSpace.IsWeaklyMonotoneCircleParam.isMonotoneSurjection_codRestrict`: weakly monotone
  circle parametrizations and their fiber connectedness properties.
-/

@[expose] public section

namespace TopologicalSpace

section UnicoherentSpaces

open Set

/-- A topological space `X` is *unicoherent* (`IsUnicoherentSpace X`) if `X` is connected and for
every pair of closed connected subsets `A, B ⊆ X` with `A ∪ B = Set.univ`, their intersection
`A ∩ B` is connected. -/
def IsUnicoherentSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ConnectedSpace X ∧
    ∀ A B : Set X, IsClosed A → IsClosed B → IsConnected A → IsConnected B →
      A ∪ B = univ → IsConnected (A ∩ B)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
lemma isUnicoherentSpace_def :
    IsUnicoherentSpace X =
      (ConnectedSpace X ∧
        ∀ A B : Set X, IsClosed A → IsClosed B → IsConnected A → IsConnected B →
          A ∪ B = univ → IsConnected (A ∩ B)) := rfl

@[simp, grind =]
lemma isUnicoherentSpace_iff :
    IsUnicoherentSpace X ↔
      ConnectedSpace X ∧
        ∀ A B : Set X, IsClosed A → IsClosed B → IsConnected A → IsConnected B →
          A ∪ B = univ → IsConnected (A ∩ B) := Iff.rfl

/-- Every unicoherent space is connected. -/
theorem IsUnicoherentSpace.connectedSpace (h : IsUnicoherentSpace X) : ConnectedSpace X :=
  h.1

/-- In a unicoherent space `X`, any two closed connected subsets `A, B ⊆ X` covering `X` have
connected intersection `A ∩ B`. -/
theorem IsUnicoherentSpace.isConnected_inter (h : IsUnicoherentSpace X) {A B : Set X}
    (hA_cl : IsClosed A) (hB_cl : IsClosed B) (hA_conn : IsConnected A)
    (hB_conn : IsConnected B) (hcov : A ∪ B = univ) : IsConnected (A ∩ B) :=
  h.2 A B hA_cl hB_cl hA_conn hB_conn hcov

/-- Preservation of unicoherence under closed monotone surjections: if `X` is unicoherent and
`f : X → Y` is a closed monotone surjection, then `Y` is unicoherent. -/
theorem IsUnicoherentSpace.of_isClosedMonotoneSurjection {f : X → Y}
    (hX : IsUnicoherentSpace X) (hf : IsClosedMonotoneSurjection f) : IsUnicoherentSpace Y := by
  have : ConnectedSpace X := hX.connectedSpace
  have hms : IsMonotoneSurjection f := hf.isMonotoneSurjection
  have hcl : IsClosedMap f := hf.isClosedMap
  refine ⟨hms.surjective.connectedSpace hms.continuous,
    fun A B hA_cl hB_cl hA_conn hB_conn hcov ↦ ?_⟩
  have hpreA_conn : IsConnected (f ⁻¹' A) :=
    isConnected_preimage_of_isMonotoneSurjection hms hcl hA_conn
  have hpreB_conn : IsConnected (f ⁻¹' B) :=
    isConnected_preimage_of_isMonotoneSurjection hms hcl hB_conn
  have hpre_cov : f ⁻¹' A ∪ f ⁻¹' B = univ := by
    rw [← preimage_union, hcov, preimage_univ]
  have hinter_conn : IsConnected (f ⁻¹' A ∩ f ⁻¹' B) :=
    hX.isConnected_inter (hA_cl.preimage hms.continuous) (hB_cl.preimage hms.continuous)
      hpreA_conn hpreB_conn hpre_cov
  have himg_eq : f '' (f ⁻¹' A ∩ f ⁻¹' B) = A ∩ B := by
    rw [← preimage_inter]
    exact hms.surjective.image_preimage (A ∩ B)
  rw [← himg_eq]
  exact hinter_conn.image f hms.continuous.continuousOn

/-- Preservation of unicoherence under monotone surjections from a compact space onto a Hausdorff
space. -/
theorem IsUnicoherentSpace.of_isMonotoneSurjection_compact_t2 [CompactSpace X] [T2Space Y]
    {f : X → Y} (hX : IsUnicoherentSpace X) (hf : IsMonotoneSurjection f) :
    IsUnicoherentSpace Y :=
  hX.of_isClosedMonotoneSurjection hf.isClosedMonotoneSurjection_of_compact_t2

private lemma isClosedMonotoneSurjection_homeomorph (e : X ≃ₜ Y) :
    IsClosedMonotoneSurjection e := by
  refine isClosedMonotoneSurjection_iff.mpr
    ⟨isMonotoneSurjection_iff.mpr ⟨e.continuous, e.surjective, fun y ↦ ?_⟩, e.isClosedMap⟩
  have hfib : e ⁻¹' {y} = {e.symm y} := by
    ext x; simp [e.eq_symm_apply]
  exact hfib ▸ isConnected_singleton

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsUnicoherentSpace`. -/
theorem _root_.Homeomorph.isUnicoherentSpace_iff (e : X ≃ₜ Y) :
    IsUnicoherentSpace X ↔ IsUnicoherentSpace Y :=
  ⟨fun hX ↦ hX.of_isClosedMonotoneSurjection (isClosedMonotoneSurjection_homeomorph e),
   fun hY ↦ hY.of_isClosedMonotoneSurjection (isClosedMonotoneSurjection_homeomorph e.symm)⟩

/-- Every connected, conditionally complete, densely linearly ordered space with the order
topology is unicoherent. -/
theorem isUnicoherentSpace_of_conditionallyCompleteLinearOrder {L : Type*}
    [TopologicalSpace L] [ConditionallyCompleteLinearOrder L] [OrderTopology L]
    [DenselyOrdered L] [ConnectedSpace L] : IsUnicoherentSpace L := by
  refine ⟨inferInstance, fun A B hA_cl hB_cl hA_conn hB_conn hcov ↦ ?_⟩
  have hAB_ne : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj : univ ∩ (A ∩ B) = ∅ := by rw [univ_inter, hemp]
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ A B hA_cl hB_cl
      (hcov.symm ▸ Subset.rfl) hdisj with hsubA | hsubB
    · obtain ⟨b, hb⟩ := hB_conn.nonempty
      exact eq_empty_iff_forall_notMem.mp hemp b ⟨hsubA (mem_univ b), hb⟩
    · obtain ⟨a, ha⟩ := hA_conn.nonempty
      exact eq_empty_iff_forall_notMem.mp hemp a ⟨ha, hsubB (mem_univ a)⟩
  refine ⟨hAB_ne, fun u v hu hv huv ⟨x, ⟨hxA, hxB⟩, hxu⟩ ⟨y, ⟨hyA, hyB⟩, hyv⟩ ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · have hsub : Icc x y ⊆ A ∩ B :=
      subset_inter (hA_conn.isPreconnected.Icc_subset hxA hyA)
        (hB_conn.isPreconnected.Icc_subset hxB hyB)
    obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_Icc u v hu hv (hsub.trans huv)
      ⟨x, left_mem_Icc.mpr hxy, hxu⟩ ⟨y, right_mem_Icc.mpr hxy, hyv⟩
    exact ⟨z, hsub hz, hzu, hzv⟩
  · have hsub : Icc y x ⊆ A ∩ B :=
      subset_inter (hA_conn.isPreconnected.Icc_subset hyA hxA)
        (hB_conn.isPreconnected.Icc_subset hyB hxB)
    obtain ⟨z, hz, hzv, hzu⟩ := isPreconnected_Icc v u hv hu
      (hsub.trans (huv.trans (union_comm u v).subset))
      ⟨y, left_mem_Icc.mpr hyx, hyv⟩ ⟨x, right_mem_Icc.mpr hyx, hxu⟩
    exact ⟨z, hsub hz, hzu, hzv⟩

/-- The real line `ℝ` is unicoherent. -/
theorem isUnicoherentSpace_real : IsUnicoherentSpace ℝ :=
  isUnicoherentSpace_of_conditionallyCompleteLinearOrder

/-- The closed unit interval `unitInterval` (`[0, 1] ⊆ ℝ`) is unicoherent. -/
theorem isUnicoherentSpace_unitInterval : IsUnicoherentSpace unitInterval :=
  isUnicoherentSpace_of_conditionallyCompleteLinearOrder

/-- Positive `Nontrivial` witness for `IsUnicoherentSpace` on a compact metrizable carrier
(`unitInterval`). -/
theorem exists_nontrivial_isUnicoherentSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : CompactSpace X)
      (_ : MetrizableSpace X), IsUnicoherentSpace X :=
  ⟨unitInterval, inferInstance, inferInstance, inferInstance, inferInstance,
    isUnicoherentSpace_unitInterval⟩

/-- The complex unit circle `Circle` is not unicoherent, witnessed by the two closed semicircular
arcs between `1` and `-1`. -/
theorem not_isUnicoherentSpace_circle : ¬ IsUnicoherentSpace Circle := by
  intro huni
  have hne : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  let A : Set Circle := range (Circle.path 1 (-1))
  let B : Set Circle := range (Circle.path (-1) 1)
  have hinter : IsConnected (A ∩ B) :=
    huni.isConnected_inter
      (isCompact_range (Circle.path 1 (-1)).continuous).isClosed
      (isCompact_range (Circle.path (-1) 1).continuous).isClosed
      (isConnected_range (Circle.path 1 (-1)).continuous)
      (isConnected_range (Circle.path (-1) 1).continuous)
      (Circle.range_path_union_range_path hne)
  rw [Circle.range_path_inter_range_path hne] at hinter
  have hcov : ({1, -1} : Set Circle) ⊆ {1}ᶜ ∪ {-1}ᶜ := fun z hz ↦ by
    rcases hz with rfl | h
    · exact Or.inr hne
    · rw [mem_singleton_iff.mp h]
      exact Or.inl hne.symm
  have hdisj : ({1, -1} : Set Circle) ∩ ({1}ᶜ ∩ {-1}ᶜ) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff,
      mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) h1 hm1
    · exact h1 rfl
    · exact hm1 rfl
  rcases isPreconnected_iff_subset_of_disjoint.mp hinter.isPreconnected
    {1}ᶜ {-1}ᶜ isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl hcov hdisj with
    hsub1 | hsub2
  · exact hsub1 (mem_insert 1 {-1}) rfl
  · exact hsub2 (mem_insert_of_mem 1 (mem_singleton (-1))) rfl

/-- The unit additive circle `UnitAddCircle` (`ℝ ⧸ ℤ`) is not unicoherent. -/
theorem not_isUnicoherentSpace_unitAddCircle : ¬ IsUnicoherentSpace UnitAddCircle := by
  rw [(AddCircle.homeomorphCircle one_ne_zero).isUnicoherentSpace_iff]
  exact not_isUnicoherentSpace_circle

/-- Negative `Nontrivial` witness for `IsUnicoherentSpace` on a compact metrizable connected space
(`Circle`). -/
theorem exists_nontrivial_not_isUnicoherentSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : CompactSpace X)
      (_ : ConnectedSpace X) (_ : MetrizableSpace X), ¬ IsUnicoherentSpace X :=
  ⟨Circle, inferInstance, ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩, inferInstance, inferInstance,
    inferInstance, not_isUnicoherentSpace_circle⟩

end UnicoherentSpaces

section WeaklyMonotoneCircleParamUniform

open Filter Set

variable {X : Type*} [UniformSpace X]

/-- A map `c : Circle → X` into a uniform space `X` is a *weakly monotone circle parametrization*
(`IsWeaklyMonotoneCircleParam Γ c`) of `Γ ⊆ X` if `c` is continuous and there exists a sequence of
homeomorphisms `φ n : Circle ≃ₜ Γ` converging uniformly to `c` on `Circle`. -/
def IsWeaklyMonotoneCircleParam (Γ : Set X) (c : Circle → X) : Prop :=
  Continuous c ∧
    ∃ φ : ℕ → Circle ≃ₜ Γ, TendstoUniformly (fun n z ↦ (φ n z : X)) c atTop

lemma isWeaklyMonotoneCircleParam_def (Γ : Set X) (c : Circle → X) :
    IsWeaklyMonotoneCircleParam Γ c =
      (Continuous c ∧
        ∃ φ : ℕ → Circle ≃ₜ Γ, TendstoUniformly (fun n z ↦ (φ n z : X)) c atTop) := rfl

@[simp, grind =]
lemma isWeaklyMonotoneCircleParam_iff {Γ : Set X} {c : Circle → X} :
    IsWeaklyMonotoneCircleParam Γ c ↔
      Continuous c ∧
        ∃ φ : ℕ → Circle ≃ₜ Γ, TendstoUniformly (fun n z ↦ (φ n z : X)) c atTop := Iff.rfl

/-- Every weakly monotone circle parametrization is continuous. -/
lemma IsWeaklyMonotoneCircleParam.continuous {Γ : Set X} {c : Circle → X}
    (hc : IsWeaklyMonotoneCircleParam Γ c) : Continuous c :=
  hc.1

/-- Every homeomorphism `e : Circle ≃ₜ Γ` into a uniform space `X` induces a weakly monotone circle
parametrization of `Γ` via the constant sequence `fun _ ↦ e`. -/
theorem _root_.Homeomorph.isWeaklyMonotoneCircleParam {Γ : Set X} (e : Circle ≃ₜ Γ) :
    IsWeaklyMonotoneCircleParam Γ (fun z ↦ (e z : X)) :=
  ⟨continuous_subtypeVal.comp e.continuous, fun _ ↦ e,
    fun _ hu ↦ Eventually.of_forall fun _ _ ↦ refl_mem_uniformity hu⟩

/-- If `c` is a weakly monotone circle parametrization of `Γ ⊆ X` in a uniform space, then `Γ` is
compact. -/
theorem IsWeaklyMonotoneCircleParam.isCompact {Γ : Set X} {c : Circle → X}
    (hc : IsWeaklyMonotoneCircleParam Γ c) : IsCompact Γ := by
  obtain ⟨_, φ, _⟩ := hc
  exact isCompact_iff_compactSpace.mpr (φ 0).compactSpace

/-- If `c` is a weakly monotone circle parametrization of `Γ ⊆ X` in a Hausdorff uniform space,
then `c z ∈ Γ` for every `z : Circle`. -/
theorem IsWeaklyMonotoneCircleParam.apply_mem [T2Space X] {Γ : Set X} {c : Circle → X}
    (hc : IsWeaklyMonotoneCircleParam Γ c) (z : Circle) : c z ∈ Γ := by
  have hcomp : IsCompact Γ := hc.isCompact
  obtain ⟨_, φ, hlim⟩ := hc
  exact hcomp.isClosed.mem_of_tendsto (hlim.tendsto_at z)
    (Eventually.of_forall fun n ↦ (φ n z).property)

end WeaklyMonotoneCircleParamUniform

section WeaklyMonotoneCircleParamMetric

open Filter Set

/-- The identity map on `Circle` is a weakly monotone circle parametrization of `Set.univ`. -/
theorem isWeaklyMonotoneCircleParam_id :
    IsWeaklyMonotoneCircleParam (univ : Set Circle) id :=
  (Homeomorph.Set.univ Circle).symm.isWeaklyMonotoneCircleParam

/-- Positive `Nontrivial` witness for `IsWeaklyMonotoneCircleParam` on `Circle`. -/
theorem exists_nontrivial_isWeaklyMonotoneCircleParam :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (Γ : Set X) (c : Circle → X),
      IsWeaklyMonotoneCircleParam Γ c :=
  ⟨Circle, inferInstance, ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩, univ, id,
    isWeaklyMonotoneCircleParam_id⟩

/-- If `c` is a weakly monotone circle parametrization of `Γ ⊆ X` in a metric space, then
`Set.range c = Γ`. -/
theorem IsWeaklyMonotoneCircleParam.range_eq {X : Type*} [MetricSpace X]
    {Γ : Set X} {c : Circle → X} (hc : IsWeaklyMonotoneCircleParam Γ c) : range c = Γ := by
  refine Subset.antisymm (by rintro _ ⟨z, rfl⟩; exact hc.apply_mem z) fun y hy ↦ ?_
  obtain ⟨hcont, φ, hlim⟩ := hc
  refine (Metric.mem_of_closed' (isCompact_range hcont).isClosed).mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hlim ε hε).exists
  let z : Circle := (φ N).symm ⟨y, hy⟩
  have hφz : (φ N z : X) = y := congrArg Subtype.val ((φ N).apply_symm_apply ⟨y, hy⟩)
  exact ⟨c z, mem_range_self z, dist_comm y (c z) ▸ hφz ▸ hN z⟩

/-- Postcomposition with a homeomorphism `e : X ≃ₜ Y` between metric spaces preserves weakly
monotone circle parametrizations. -/
theorem IsWeaklyMonotoneCircleParam.comp_homeomorph {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {Γ : Set X} {c : Circle → X} (hc : IsWeaklyMonotoneCircleParam Γ c) (e : X ≃ₜ Y) :
    IsWeaklyMonotoneCircleParam (e '' Γ) (e ∘ c) := by
  have hcomp : IsCompact Γ := hc.isCompact
  have hmem : ∀ z, c z ∈ Γ := hc.apply_mem
  obtain ⟨hcont, φ, hlim⟩ := hc
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hcomp
  have hinv_mem : ∀ y : e '' Γ, e.symm y.val ∈ Γ := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := y.property
    rwa [← hxy, e.symm_apply_apply]
  let eΓ : Γ ≃ₜ e '' Γ :=
    { toFun := fun x ↦ ⟨e x.val, mem_image_of_mem e x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, hinv_mem y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun :=
        (e.continuous.comp continuous_subtypeVal).subtype_mk fun x ↦ mem_image_of_mem e x.property
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtypeVal).subtype_mk hinv_mem }
  refine ⟨e.continuous.comp hcont, fun n ↦ (φ n).trans eΓ, ?_⟩
  have huc : UniformContinuous (fun x : Γ ↦ (eΓ x : Y)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp eΓ.continuous)
  have hlim₀ : TendstoUniformly (fun n z ↦ φ n z) (fun z ↦ (⟨c z, hmem z⟩ : Γ)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hlim ⊢; exact hlim
  exact huc.comp_tendstoUniformly hlim₀

/-- No constant map `Circle → Circle` is a weakly monotone circle parametrization of `Set.univ`.
-/
theorem not_isWeaklyMonotoneCircleParam_const (z₀ : Circle) :
    ¬ IsWeaklyMonotoneCircleParam (univ : Set Circle) (fun _ ↦ z₀) := by
  intro h
  have hmem : -z₀ ∈ range (fun _ : Circle ↦ z₀) := h.range_eq.symm ▸ mem_univ (-z₀)
  obtain ⟨_, hz⟩ := hmem
  exact Circle.neg_ne_self z₀ hz.symm

/-- Negative `Nontrivial` witness for `IsWeaklyMonotoneCircleParam` on `Circle`. -/
theorem exists_nontrivial_not_isWeaklyMonotoneCircleParam :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (Γ : Set X) (c : Circle → X),
      ¬ IsWeaklyMonotoneCircleParam Γ c :=
  ⟨Circle, inferInstance, ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩, univ, fun _ ↦ 1,
    not_isWeaklyMonotoneCircleParam_const 1⟩

private lemma dist_mul_right_circle (a b c : Circle) : dist (a * c) (b * c) = dist a b := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  obtain ⟨β, rfl⟩ := Circle.exp_surjective b
  obtain ⟨γ, rfl⟩ := Circle.exp_surjective c
  rw [← Circle.exp_add, ← Circle.exp_add, TauCeti.dist_circleExp_eq_two_mul_abs_sin,
    TauCeti.dist_circleExp_eq_two_mul_abs_sin, add_sub_add_right_eq_sub]

private lemma dist_circleExp_mul_le {θ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hθ : |θ| ≤ Real.pi) :
    dist (Circle.exp (t * θ)) 1 ≤ dist (Circle.exp θ) 1 := by
  rw [← Circle.exp_zero, TauCeti.dist_circleExp_eq_two_mul_abs_sin,
    TauCeti.dist_circleExp_eq_two_mul_abs_sin, sub_zero, sub_zero]
  have htle : t * |θ| ≤ |θ| := mul_le_of_le_one_left (abs_nonneg θ) ht1
  have h1 : |t * θ / 2| = t * |θ| / 2 := by rw [abs_div, abs_two, abs_mul, abs_of_nonneg ht0]
  have h2 : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_two]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h1]; linarith [Real.pi_pos]),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h2]; linarith [Real.pi_pos]), h1, h2]
  exact mul_le_mul_of_nonneg_left
    (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, mul_nonneg ht0 (abs_nonneg θ)])
      (by linarith) (by linarith)) zero_le_two

private lemma isConnected_ball_circle {w : Circle} {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (Metric.ball w δ) := by
  let rot : Circle ≃ₜ Circle := Homeomorph.mulRight w
  have hball_eq : Metric.ball w δ = rot '' Metric.ball 1 δ := by
    ext z
    simp only [Metric.mem_ball, mem_image, rot, Homeomorph.coe_mulRight]
    refine ⟨fun hz ↦ ⟨z * w⁻¹, ?_, by simp [mul_assoc]⟩, fun ⟨u, hu, h⟩ ↦ ?_⟩
    · simpa [mul_assoc] using (dist_mul_right_circle z w w⁻¹).trans_lt hz
    · rw [← h]; simpa using (dist_mul_right_circle u 1 w).trans_lt hu
  rw [hball_eq]
  refine IsConnected.image ⟨⟨1, Metric.mem_ball_self hδ⟩, ?_⟩ rot rot.continuous.continuousOn
  have hpath_to_one : ∀ a ∈ Metric.ball (1 : Circle) δ,
      ∃ C : Set Circle, IsPreconnected C ∧ C ⊆ Metric.ball 1 δ ∧ (1 : Circle) ∈ C ∧ a ∈ C := by
    intro a ha
    let θ : ℝ := Complex.arg (a : ℂ)
    have hθ_abs : |θ| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg (a : ℂ)).le, Complex.arg_le_pi (a : ℂ)⟩
    let γ : ℝ → Circle := fun t ↦ Circle.exp (t * θ)
    have hγ_cont : Continuous γ := Circle.exp.continuous.comp (continuous_id.mul continuous_const)
    refine ⟨γ '' Icc 0 1, isPreconnected_Icc.image γ hγ_cont.continuousOn, ?_,
      ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ]⟩,
      ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ, θ, Circle.exp_arg]⟩⟩
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [Metric.mem_ball] at ha ⊢
    exact (dist_circleExp_mul_le ht0 ht1 hθ_abs).trans_lt (by simpa [θ, Circle.exp_arg] using ha)
  intro U V hU hV hcov ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  obtain ⟨Ca, hCa_pre, hCa_sub, h1Ca, haCa⟩ := hpath_to_one a ha
  obtain ⟨Cb, hCb_pre, hCb_sub, h1Cb, hbCb⟩ := hpath_to_one b hb
  have hCup : IsPreconnected (Ca ∪ Cb) := hCa_pre.union' ⟨1, h1Ca, h1Cb⟩ hCb_pre
  obtain ⟨z, hz, hzU, hzV⟩ := hCup U V hU hV ((union_subset hCa_sub hCb_sub).trans hcov)
    ⟨a, Or.inl haCa, haU⟩ ⟨b, Or.inr hbCb, hbV⟩
  exact ⟨z, union_subset hCa_sub hCb_sub hz, hzU, hzV⟩

private lemma isPreconnected_preimage_of_tendstoUniformly_circle {ψ : ℕ → Circle ≃ₜ Circle}
    {f : Circle → Circle} (hf : Continuous f)
    (hlim : TendstoUniformly (fun n z ↦ ψ n z) f atTop) (w : Circle) :
    IsPreconnected (f ⁻¹' {w}) := by
  by_contra hnot
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnot
  push Not at hnot
  rcases hnot with ⟨A, B, hA, hB, hcov, hAB_disj, hnotA, hnotB⟩
  obtain ⟨z₁, hz₁F, hz₁notA⟩ := not_subset.mp hnotA
  obtain ⟨z₂, hz₂F, hz₂notB⟩ := not_subset.mp hnotB
  have hz₁B : z₁ ∈ B := (hcov hz₁F).resolve_left hz₁notA
  have hz₂A : z₂ ∈ A := (hcov hz₂F).resolve_right hz₂notB
  let K₁ : Set Circle := f ⁻¹' {w} ∩ A
  let K₂ : Set Circle := f ⁻¹' {w} ∩ B
  have hF_closed : IsClosed (f ⁻¹' {w}) := isClosed_singleton.preimage hf
  have hK_disj : Disjoint K₁ K₂ := Set.disjoint_iff_inter_eq_empty.mpr
    (Subset.antisymm (fun x ⟨⟨hxF, hxA⟩, ⟨_, hxB⟩⟩ ↦
      (eq_empty_iff_forall_notMem.mp hAB_disj x ⟨hxF, hxA, hxB⟩).elim) (empty_subset _))
  obtain ⟨U, V, hU, hV, hK₁U, hK₂V, hUV⟩ :=
    normal_separation (hF_closed.inter hA) (hF_closed.inter hB) hK_disj
  have hz₂U : z₂ ∈ U := hK₁U ⟨hz₂F, hz₂A⟩
  have hz₁V : z₁ ∈ V := hK₂V ⟨hz₁F, hz₁B⟩
  have hbd_notMem : ∀ x ∈ frontier U, f x ≠ w := fun x hxf hfxw ↦ by
    have hxnotU : x ∉ U := fun hxU ↦ hxf.2 (hU.interior_eq.symm ▸ hxU)
    exact (hcov hfxw).elim (fun hxA ↦ hxnotU (hK₁U ⟨hfxw, hxA⟩)) fun hxB ↦
      disjoint_left.mp (hUV.closure_left hV) hxf.1 (hK₂V ⟨hfxw, hxB⟩)
  have hδ_ex : ∃ δ > 0, ∀ x ∈ frontier U, δ ≤ dist (f x) w := by
    rcases (frontier U).eq_empty_or_nonempty with hemp | hne_f
    · exact ⟨1, zero_lt_one, fun _ hx ↦ (hemp ▸ hx).elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := isClosed_frontier.isCompact.exists_isMinOn hne_f
        (Continuous.dist hf continuous_const).continuousOn
      exact ⟨dist (f x₀) w, dist_pos.mpr (hbd_notMem x₀ hx₀),
        fun x hx ↦ isMinOn_iff.mp hmin x hx⟩
  obtain ⟨δ, hδ, hδ_bd⟩ := hδ_ex
  let W : Set Circle := Metric.ball w (δ / 2)
  have hW_conn : IsConnected W := isConnected_ball_circle (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hlim (δ / 2) (by positivity)).exists
  have hψz₂ : ψ N z₂ ∈ W := by
    rw [Metric.mem_ball, dist_comm, ← (hz₂F : f z₂ = w)]; exact hN z₂
  have hψz₁ : ψ N z₁ ∈ W := by
    rw [Metric.mem_ball, dist_comm, ← (hz₁F : f z₁ = w)]; exact hN z₁
  let C : Set Circle := (ψ N).symm '' W
  have hC_conn : IsConnected C := hW_conn.image _ (ψ N).symm.continuous.continuousOn
  obtain ⟨x, hxC, hxf⟩ := hC_conn.isPreconnected.inter_frontier_nonempty
    ⟨z₂, ⟨ψ N z₂, hψz₂, (ψ N).symm_apply_apply z₂⟩, hz₂U⟩
    ⟨z₁, ⟨ψ N z₁, hψz₁, (ψ N).symm_apply_apply z₁⟩, fun h ↦ disjoint_left.mp hUV h hz₁V⟩
  obtain ⟨y, hyW, rfl⟩ := hxC
  have hy_ball : dist y w < δ / 2 := hyW
  have hfx_near : dist (f ((ψ N).symm y)) y < δ / 2 := by
    simpa [(ψ N).apply_symm_apply] using hN ((ψ N).symm y)
  exact not_lt_of_ge (hδ_bd _ hxf) <|
    calc dist (f ((ψ N).symm y)) w
        ≤ dist (f ((ψ N).symm y)) y + dist y w := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hfx_near hy_ball
      _ = δ := add_halves δ

/-- Every weakly monotone circle parametrization `c : Circle → X` of `Γ ⊆ X` in a metric space has
preconnected point fibers (`HasPreconnectedFibers c`). -/
theorem IsWeaklyMonotoneCircleParam.hasPreconnectedFibers {X : Type*} [MetricSpace X]
    {Γ : Set X} {c : Circle → X} (hc : IsWeaklyMonotoneCircleParam Γ c) :
    HasPreconnectedFibers c := by
  have hrange : range c = Γ := hc.range_eq
  have hcomp : IsCompact Γ := hc.isCompact
  have hmem : ∀ z, c z ∈ Γ := hc.apply_mem
  rw [hasPreconnectedFibers_iff_range, hrange]
  refine ⟨hc.continuous, fun x hx ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ : x ∈ range c := hrange.symm ▸ hx
  refine ⟨⟨z₀, hz₀⟩, ?_⟩
  obtain ⟨hcont, φ, hlim⟩ := hc
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hcomp
  let e₀ : Circle ≃ₜ Γ := φ 0
  let cΓ : Circle → Γ := fun z ↦ ⟨c z, hmem z⟩
  have hcΓ_cont : Continuous cΓ := hcont.subtype_mk hmem
  have hlimΓ : TendstoUniformly (fun n z ↦ φ n z) cΓ atTop := by
    rw [Metric.tendstoUniformly_iff] at hlim ⊢; exact hlim
  have huc : UniformContinuous e₀.symm :=
    CompactSpace.uniformContinuous_of_continuous e₀.symm.continuous
  let ψ : ℕ → Circle ≃ₜ Circle := fun n ↦ (φ n).trans e₀.symm
  have hlimψ : TendstoUniformly (fun n z ↦ ψ n z) (e₀.symm ∘ cΓ) atTop :=
    huc.comp_tendstoUniformly hlimΓ
  have hpre_eq : c ⁻¹' {x} = (e₀.symm ∘ cΓ) ⁻¹' {e₀.symm ⟨x, hx⟩} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, e₀.symm.injective.eq_iff,
      Subtype.ext_iff]
    rfl
  rw [hpre_eq]
  exact isPreconnected_preimage_of_tendstoUniformly_circle
    (e₀.symm.continuous.comp hcΓ_cont) hlimψ (e₀.symm ⟨x, hx⟩)

/-- For every weakly monotone circle parametrization `c : Circle → X` of `Γ ⊆ X` in a metric
space, its corestriction `z ↦ ⟨c z, hc.apply_mem z⟩ : Circle → Γ` is a monotone surjection. -/
theorem IsWeaklyMonotoneCircleParam.isMonotoneSurjection_codRestrict {X : Type*} [MetricSpace X]
    {Γ : Set X} {c : Circle → X} (hc : IsWeaklyMonotoneCircleParam Γ c) :
    IsMonotoneSurjection (fun z ↦ (⟨c z, hc.apply_mem z⟩ : Γ)) := by
  rw [isMonotoneSurjection_iff_surjective_and_hasPreconnectedFibers, hasPreconnectedFibers_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, hc.continuous.subtype_mk hc.apply_mem, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hc.range_eq.symm ▸ hy
    exact ⟨z, rfl⟩
  · have hpre : (fun z ↦ (⟨c z, hc.apply_mem z⟩ : Γ)) ⁻¹' {⟨y, hy⟩} = c ⁻¹' {y} := by
      ext z; simp [Subtype.ext_iff]
    rw [hpre]
    exact (hasPreconnectedFibers_iff.mp hc.hasPreconnectedFibers).2 y

end WeaklyMonotoneCircleParamMetric

end TopologicalSpace
