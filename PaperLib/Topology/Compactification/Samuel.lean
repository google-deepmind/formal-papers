module

public import PaperLib.Topology.Compactification.Basic
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.UniformSpace.OfCompactT2
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UrysohnsLemma

/-!
# Precompact Replicas and the Samuel Compactification of Uniform Spaces

This module develops Samuel's 1948 theory of precompact replicas and universal uniform
compactifications (`UniformSpace.SamuelCompactification`) on canonical `Mathlib` and `PaperLib`
carriers under standard Lean axioms:

1. **Entourage continuity and dense relational neighborhoods**: characterizations of pointwise
   continuity via entourages and entourage balls (`UniformSpace.continuousAt_iff_entourage`,
   `UniformSpace.continuousAt_iff_ball`), and relational covering of closures and subsets by any
   entourage applied to a dense subset (`UniformSpace.subset_image_of_dense_subset`).
2. **The precompact (Samuel) replica**: for any uniform structure `u` on `X`,
   `UniformSpace.precompactReplica u` is the finest totally bounded uniformity on `X` coarser than
   `u`. We prove total boundedness via ultrafilter Cauchy convergence, universal minimality,
   idempotence, functoriality (`UniformContinuous.precompactReplica`), projective generation by
   `u`-uniformly continuous maps into `unitInterval`
   (`UniformSpace.precompactReplica_eq_sInf_unitInterval`), and topological compatibility
   `(precompactReplica u).toTopologicalSpace = u.toTopologicalSpace`
   (`UniformSpace.precompactReplica_toTopologicalSpace_eq`) via dyadic entourage chains and
   `PseudoMetricSpace.ofPreNNDist`.
3. **The Samuel compactification**: `UniformSpace.SamuelCompactification u` is the separated
   Cauchy completion of `(X, precompactReplica u)`, equipped with canonical `UniformSpace`,
   `CompleteSpace`, `T0Space`, and `CompactSpace` instances and the canonical map
   `UniformSpace.samuelUnit u : X → SamuelCompactification u`. On separated uniform spaces
   `[T0Space X]`, `samuelUnit u` is a `(precompactReplica u)`-uniform embedding and a topological
   dense embedding into a compact Hausdorff space (`isHausdorffCompactification_samuelUnit`),
   assembling into the bundled `SamuelCompactification.hausdorffCompactification`.
4. **Universal extension, dominance, functoriality, and completion comparison**: every
   `u`-uniformly continuous map into a compact Hausdorff space `K` extends uniquely to a continuous
   map on `SamuelCompactification u` (`SamuelCompactification.extend`), characterizing dominance in
   `TopologicalSpace.HausdorffCompactification X`; uniformly continuous maps induce morphisms
   `SamuelCompactification.map` and comparison surjections `SamuelCompactification.homOfLE` for
   `u₁ ≤ u₂`; and when `(X, u)` is already totally bounded, `SamuelCompactification.equivCompletion`
   identifies `SamuelCompactification u ≃ᵤ UniformSpace.Completion X`.
5. **Nontrivial witnesses on `unitInterval` and `ℝ`**: `precompactReplica` fixes the compact metric
   uniformity on `unitInterval` (`SamuelCompactification ≃ᵤ unitInterval`) while strictly
   coarsening the Euclidean metric uniformity on `ℝ` (`precompactReplica ≠ id` on `UniformSpace ℝ`),
   yielding a nonempty closed Samuel remainder on `ℝ`.

## Main declarations

- `UniformSpace.continuousAt_iff_entourage`, `UniformSpace.continuousAt_iff_ball`,
  `UniformSpace.subset_image_of_dense_subset`, `UniformSpace.subset_preimage_of_dense_subset`
- `UniformSpace.precompactReplica`, `UniformSpace.le_precompactReplica`,
  `UniformSpace.totallyBounded_precompactReplica`, `UniformSpace.precompactReplica_le`,
  `UniformSpace.precompactReplica_mono`,
  `UniformSpace.precompactReplica_eq_self_iff_totallyBounded`,
  `UniformSpace.uniformContinuous_id_precompactReplica`, `UniformContinuous.precompactReplica`,
  `UniformSpace.precompactReplica_eq_sInf_unitInterval`,
  `UniformSpace.precompactReplica_toTopologicalSpace_eq`
- `UniformSpace.SamuelCompactification`, `UniformSpace.samuelUnit`,
  `UniformSpace.continuous_samuelUnit`, `UniformSpace.denseRange_samuelUnit`,
  `UniformSpace.isUniformEmbedding_samuelUnit`, `UniformSpace.isDenseEmbedding_samuelUnit`,
  `UniformSpace.isHausdorffCompactification_samuelUnit`,
  `UniformSpace.SamuelCompactification.hausdorffCompactification`
- `UniformSpace.SamuelCompactification.extend`, `UniformSpace.SamuelCompactification.ext`,
  `UniformSpace.SamuelCompactification.extend_samuelUnit`,
  `UniformSpace.SamuelCompactification.map`, `UniformSpace.SamuelCompactification.homOfLE`,
  `UniformSpace.SamuelCompactification.equivCompletion`,
  `UniformSpace.SamuelCompactification.equivSelf`
- `UniformSpace.precompactReplica_unitInterval`,
  `UniformSpace.samuelCompactificationEquivUnitInterval`,
  `UniformSpace.precompactReplica_real_ne_self`, `UniformSpace.precompactReplica_ne_id_real`,
  `UniformSpace.nonempty_compactificationRemainder_samuelUnit_real`

## References

* K. L. Kozlov, A. G. Leiderman, *On two methods of constructing compactifications of
  topological groups*, arXiv:2507.10353 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped NNReal SetRel Uniformity

universe u v w

/-! ### 1. Entourage continuity and dense relational neighborhoods -/

namespace UniformSpace

section Helpers

variable {X : Type*} {Y : Type*} [UniformSpace X] [UniformSpace Y]

/-- Pointwise continuity between uniform spaces characterized directly by entourages:
`f` is continuous at `x` if and only if for every entourage `V ∈ 𝓤 Y` there exists an entourage
`U ∈ 𝓤 X` sending all `(x, x') ∈ U` to `(f x, f x') ∈ V`. -/
theorem continuousAt_iff_entourage {f : X → Y} {x : X} :
    ContinuousAt f x ↔ ∀ V ∈ 𝓤 Y, ∃ U ∈ 𝓤 X, ∀ x', (x, x') ∈ U → (f x, f x') ∈ V := by
  simpa [ContinuousAt, SetRel.ball, SetRel.inv, Subset] using
    (nhds_basis_uniformity' (𝓤 X).basis_sets).tendsto_iff
      (nhds_basis_uniformity' (𝓤 Y).basis_sets)

/-- Pointwise continuity between uniform spaces in terms of entourage balls `SetRel.ball`. -/
theorem continuousAt_iff_ball {f : X → Y} {x : X} :
    ContinuousAt f x ↔ ∀ V ∈ 𝓤 Y, ∃ U ∈ 𝓤 X, SetRel.ball U x ⊆ f ⁻¹' SetRel.ball V (f x) := by
  simpa [ContinuousAt, Set.subset_def] using
    (nhds_basis_uniformity (𝓤 X).basis_sets).tendsto_iff
      (nhds_basis_uniformity (𝓤 Y).basis_sets)

/-- If `D` is dense in `s` (`s ⊆ closure D`), then for every entourage `V ∈ 𝓤 X` the relational
image `V.image D` covers `s`. -/
theorem subset_image_of_dense_subset {D s : Set X} (hs : s ⊆ closure D) {V : SetRel X X}
    (hV : V ∈ 𝓤 X) : s ⊆ V.image D :=
  hs.trans (closure_subset_image hV D)

/-- If `D` is dense in `s` (`s ⊆ closure D`), then for every entourage `V ∈ 𝓤 X` the relational
preimage `V.preimage D = {x | ∃ d ∈ D, (x, d) ∈ V}` covers `s`. -/
theorem subset_preimage_of_dense_subset {D s : Set X} (hs : s ⊆ closure D) {V : SetRel X X}
    (hV : V ∈ 𝓤 X) : s ⊆ V.preimage D := by
  change s ⊆ V.inv.image D
  exact subset_image_of_dense_subset hs (symm_le_uniformity hV)

end Helpers

/-! ### 2. The precompact (Samuel) replica of a uniform structure -/

section PrecompactReplica

/-- The *precompact replica* (or *Samuel uniformity*) associated to a uniform structure `u` on `X`,
defined as the finest totally bounded uniform structure on `X` coarser than `u` (note that in
`Mathlib`'s lattice order on `UniformSpace X`, `u ≤ v` means `u` is finer than `v`). -/
@[instance_reducible]
def precompactReplica {X : Type*} (u : UniformSpace X) : UniformSpace X :=
  sInf { v : UniformSpace X | u ≤ v ∧ @TotallyBounded X v Set.univ }

/-- Defining formula for `UniformSpace.precompactReplica`. -/
theorem precompactReplica_def {X : Type*} (u : UniformSpace X) :
    precompactReplica u = sInf { v : UniformSpace X | u ≤ v ∧ @TotallyBounded X v Set.univ } :=
  (rfl)

/-- The original uniformity `u` is finer than (`≤`) its precompact replica `precompactReplica u`. -/
theorem le_precompactReplica {X : Type*} (u : UniformSpace X) : u ≤ precompactReplica u :=
  le_sInf fun _ hv ↦ hv.1

/-- Every uniform space `X` is totally bounded with respect to `precompactReplica u`. -/
theorem totallyBounded_precompactReplica {X : Type*} (u : UniformSpace X) :
    @TotallyBounded X (precompactReplica u) Set.univ := by
  rw [@totallyBounded_iff_ultrafilter X (precompactReplica u) Set.univ]
  intro f _
  rw [precompactReplica_def, sInf_eq_iInf', cauchy_iInf_uniformSpace']
  rintro ⟨v, _, hv⟩
  exact @totallyBounded_iff_ultrafilter X v Set.univ |>.mp hv f (le_principal_iff.mpr univ_mem)

/-- Universal minimality: `precompactReplica u` is finer than (`≤`) any totally bounded uniformity
`v` coarser than `u`. -/
theorem precompactReplica_le {X : Type*} {u v : UniformSpace X} (huv : u ≤ v)
    (hv : @TotallyBounded X v Set.univ) : precompactReplica u ≤ v :=
  sInf_le ⟨huv, hv⟩

/-- For any totally bounded uniformity `v` on `X`, `precompactReplica u ≤ v` holds if and only if
`u ≤ v`. -/
theorem precompactReplica_le_iff {X : Type*} {u v : UniformSpace X}
    (hv : @TotallyBounded X v Set.univ) : precompactReplica u ≤ v ↔ u ≤ v :=
  ⟨(le_precompactReplica u).trans, fun huv ↦ precompactReplica_le huv hv⟩

/-- Monotonicity of `precompactReplica` with respect to the refinement order on `UniformSpace X`. -/
theorem precompactReplica_mono {X : Type*} : Monotone (@precompactReplica X) :=
  fun _ _ h ↦ precompactReplica_le (h.trans (le_precompactReplica _))
    (totallyBounded_precompactReplica _)

/-- Idempotence of the precompact replica operator. -/
@[simp]
theorem precompactReplica_idem {X : Type*} (u : UniformSpace X) :
    precompactReplica (precompactReplica u) = precompactReplica u :=
  le_antisymm (precompactReplica_le le_rfl (totallyBounded_precompactReplica u))
    (le_precompactReplica _)

/-- A uniformity `u` equals its precompact replica if and only if `(X, u)` is totally bounded. -/
@[simp]
theorem precompactReplica_eq_self_iff_totallyBounded {X : Type*} (u : UniformSpace X) :
    precompactReplica u = u ↔ @TotallyBounded X u Set.univ :=
  ⟨fun h ↦ h ▸ totallyBounded_precompactReplica u,
    fun hu ↦ le_antisymm (precompactReplica_le le_rfl hu) (le_precompactReplica u)⟩

@[simp]
theorem precompactReplica_top {X : Type*} : precompactReplica (⊤ : UniformSpace X) = ⊤ :=
  top_unique (le_precompactReplica ⊤)

/-- On a finite type, every uniform structure is already totally bounded and hence fixed by
`precompactReplica`. -/
theorem precompactReplica_eq_self_of_finite {X : Type*} [Finite X] (u : UniformSpace X) :
    precompactReplica u = u := by
  let _ : UniformSpace X := u
  exact (precompactReplica_eq_self_iff_totallyBounded u).mpr finite_univ.totallyBounded

/-- The identity map `X → X` is uniformly continuous from `u` to `precompactReplica u`. -/
theorem uniformContinuous_id_precompactReplica {X : Type*} (u : UniformSpace X) :
    UniformContinuous[u, precompactReplica u] (id : X → X) :=
  le_iff_uniformContinuous_id.mp (le_precompactReplica u)

private lemma totallyBounded_univ_comap {X : Type*} {Y : Type*} {v : UniformSpace Y} (f : X → Y)
    (hv : @TotallyBounded Y v Set.univ) : @TotallyBounded X (v.comap f) Set.univ := by
  let _ : UniformSpace Y := v
  let _ : UniformSpace X := v.comap f
  have hind : IsUniformInducing f := ⟨rfl⟩
  simpa using totallyBounded_preimage hind hv

end PrecompactReplica

end UniformSpace

namespace UniformContinuous

/-- Functoriality of `UniformSpace.precompactReplica`: any uniformly continuous map `f : X → Y`
remains uniformly continuous between the precompact replicas. -/
theorem precompactReplica {X : Type*} {Y : Type*} {uX : UniformSpace X} {uY : UniformSpace Y}
    {f : X → Y} (hf : UniformContinuous[uX, uY] f) :
    UniformContinuous[UniformSpace.precompactReplica uX, UniformSpace.precompactReplica uY] f := by
  rw [uniformContinuous_iff_le_comap] at hf ⊢
  exact UniformSpace.precompactReplica_le
    (hf.trans (UniformSpace.comap_monotone (UniformSpace.le_precompactReplica uY)))
    (UniformSpace.totallyBounded_univ_comap f (UniformSpace.totallyBounded_precompactReplica uY))

end UniformContinuous

namespace UniformSpace

section UnitIntervalAndTopology

/-- A map `f : X → Y` into a totally bounded uniform space `(Y, uY)` is uniformly continuous with
respect to `precompactReplica uX` if and only if it is uniformly continuous with respect to `uX`. -/
theorem uniformContinuous_precompactReplica_iff {X : Type*} {Y : Type*} {uX : UniformSpace X}
    {uY : UniformSpace Y} (hY : @TotallyBounded Y uY Set.univ) {f : X → Y} :
    UniformContinuous[precompactReplica uX, uY] f ↔ UniformContinuous[uX, uY] f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [uniformContinuous_iff_le_comap] at hf ⊢
    exact (le_precompactReplica uX).trans hf
  · have hEq : precompactReplica uY = uY :=
      (precompactReplica_eq_self_iff_totallyBounded uY).mpr hY
    have hrep := hf.precompactReplica
    rwa [hEq] at hrep

private lemma compactSpace_completion_of_totallyBounded {X : Type*} (v : UniformSpace X)
    (hv : @TotallyBounded X v Set.univ) :
    @CompactSpace (@Completion X v)
      (@UniformSpace.toTopologicalSpace (@Completion X v) (@Completion.uniformSpace X v)) := by
  let _ : UniformSpace X := v
  rw [← isCompact_univ_iff]
  have htb_range : TotallyBounded (Set.range ((↑) : X → Completion X)) := by
    rw [← Set.image_univ]
    exact hv.image (Completion.uniformContinuous_coe X)
  have htb_univ : TotallyBounded (Set.univ : Set (Completion X)) := by
    rw [← Completion.denseRange_coe.closure_range]
    exact htb_range.closure
  exact htb_univ.isCompact_of_isComplete isComplete_univ

private lemma compact_uniformity_eq_iInf_unitInterval (K : Type*) [uK : UniformSpace K]
    [CompactSpace K] [T2Space K] :
    uK = ⨅ g : C(K, unitInterval),
      UniformSpace.comap g (inferInstance : UniformSpace unitInterval) := by
  apply unique_uniformity_of_compact rfl
  rw [toTopologicalSpace_iInf]
  apply le_antisymm
  · refine TopologicalSpace.le_def.mpr fun U hU ↦
      (@isOpen_iff_mem_nhds K
        (⨅ g : C(K, unitInterval),
          (UniformSpace.comap g (inferInstance : UniformSpace unitInterval)).toTopologicalSpace)
        U).mpr fun x hx ↦ ?_
    have hdisj : Disjoint ({x} : Set K) Uᶜ :=
      disjoint_singleton_left.mpr (notMem_compl_iff.mpr hx)
    obtain ⟨g₀, hg₀_x, hg₀_compl, hg₀_mem⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton hU.isClosed_compl hdisj
    let g : C(K, unitInterval) := ⟨fun y ↦ ⟨g₀ y, hg₀_mem y⟩, g₀.continuous.subtype_mk _⟩
    let W : Set unitInterval := {t : unitInterval | (t : ℝ) < 1 / 2}
    have hW_open : IsOpen W := isOpen_lt continuous_subtypeVal continuous_const
    have hgW_open :
        @IsOpen K
          (⨅ f : C(K, unitInterval),
            (UniformSpace.comap f (inferInstance : UniformSpace unitInterval)).toTopologicalSpace)
          (g ⁻¹' W) := by
      have hle :
          (⨅ f : C(K, unitInterval),
            (UniformSpace.comap f
              (inferInstance : UniformSpace unitInterval)).toTopologicalSpace) ≤
            (UniformSpace.comap g
              (inferInstance : UniformSpace unitInterval)).toTopologicalSpace := iInf_le _ g
      exact TopologicalSpace.le_def.mp hle _ ⟨W, hW_open, rfl⟩
    have hxW : x ∈ g ⁻¹' W := by
      change g₀ x < 1 / 2
      rw [hg₀_x (mem_singleton x), Pi.zero_apply]
      norm_num
    have hWU : g ⁻¹' W ⊆ U := by
      intro y hy
      by_contra hyU
      have h1 : g₀ y = 1 := hg₀_compl hyU
      have hlt : g₀ y < 1 / 2 := hy
      linarith
    exact @Filter.mem_of_superset K
      (@nhds K
        (⨅ f : C(K, unitInterval),
          (UniformSpace.comap f (inferInstance : UniformSpace unitInterval)).toTopologicalSpace)
        x)
      (g ⁻¹' W) U
      (@IsOpen.mem_nhds K
        (⨅ f : C(K, unitInterval),
          (UniformSpace.comap f (inferInstance : UniformSpace unitInterval)).toTopologicalSpace)
        x (g ⁻¹' W) hgW_open hxW) hWU
  · refine le_iInf fun g ↦ ?_
    rw [toTopologicalSpace_comap]
    exact continuous_iff_le_induced.mp g.continuous

/-- **Projective characterization of the precompact replica**: `precompactReplica u` equals the
infimum of the pullback uniformities along all `u`-uniformly continuous maps `X → unitInterval`. -/
theorem precompactReplica_eq_sInf_unitInterval {X : Type*} (u : UniformSpace X) :
    precompactReplica u =
      sInf { UniformSpace.comap f (inferInstance : UniformSpace unitInterval) |
        (f : X → unitInterval)
          (_ : UniformContinuous[u, (inferInstance : UniformSpace unitInterval)] f) } := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨f, hf, rfl⟩
    exact precompactReplica_le (uniformContinuous_iff_le_comap.mp hf)
      (totallyBounded_univ_comap f isCompact_univ.totallyBounded)
  · let v : UniformSpace X := precompactReplica u
    have hv_tb : @TotallyBounded X v Set.univ := totallyBounded_precompactReplica u
    let K := @Completion X v
    let _ : UniformSpace X := v
    have _ : CompactSpace K := compactSpace_completion_of_totallyBounded v hv_tb
    have hK_unif : (inferInstance : UniformSpace K) =
        ⨅ g : C(K, unitInterval),
          UniformSpace.comap g (inferInstance : UniformSpace unitInterval) :=
      compact_uniformity_eq_iInf_unitInterval K
    have hv_pull : v = (inferInstance : UniformSpace K).comap ((↑) : X → K) :=
      (@UniformSpace.ext X ((inferInstance : UniformSpace K).comap ((↑) : X → K)) v
        (@Completion.comap_coe_eq_uniformity X v)).symm
    rw [show precompactReplica u = v from rfl, hv_pull, hK_unif, UniformSpace.comap_iInf]
    refine le_iInf fun g ↦ sInf_le ⟨g ∘ ((↑) : X → K), ?_, UniformSpace.comap_comap⟩
    have hg_uc :
        UniformContinuous[inferInstance, (inferInstance : UniformSpace unitInterval)] g :=
      CompactSpace.uniformContinuous_of_continuous g.continuous
    have hcoe_uc : UniformContinuous[v, inferInstance] ((↑) : X → K) :=
      @Completion.uniformContinuous_coe X v
    rw [uniformContinuous_iff_le_comap, UniformSpace.comap_comap]
    exact (le_precompactReplica u).trans
      ((uniformContinuous_iff_le_comap.mp hcoe_uc).trans
        (UniformSpace.comap_monotone (uniformContinuous_iff_le_comap.mp hg_uc)))

private lemma exists_symm_triple_comp_subset {X : Type*} [UniformSpace X] {W : SetRel X X}
    (hW : W ∈ 𝓤 X) :
    ∃ T : SetRel X X, T ∈ 𝓤 X ∧ SetRel.IsSymm T ∧ T ⊆ W ∧ T ○ (T ○ T) ⊆ W := by
  have hev := eventually_uniformity_iterate_comp_subset
    (Filter.inter_mem hW (symm_le_uniformity hW)) 2
  rw [Filter.eventually_smallSets] at hev
  obtain ⟨S, hS_mem, hS_sub⟩ := hev
  refine ⟨SetRel.symmetrize S, symmetrize_mem_uniformity hS_mem, inferInstance, ?_, ?_⟩
  · have h1 : SetRel.symmetrize S ○ (SetRel.symmetrize S ○ SetRel.symmetrize S) ⊆ W ∩ W.inv :=
      hS_sub _ SetRel.symmetrize_subset_self
    have : SetRel.IsRefl (SetRel.symmetrize S) :=
      isRefl_of_mem_uniformity (symmetrize_mem_uniformity hS_mem)
    exact SetRel.left_subset_comp.trans
      ((SetRel.comp_subset_comp Subset.rfl SetRel.left_subset_comp).trans
        (h1.trans inter_subset_left))
  · exact (hS_sub _ SetRel.symmetrize_subset_self).trans inter_subset_left

private lemma exists_dyadic_entourage_chain {X : Type*} [UniformSpace X] {V₀ : SetRel X X}
    (hV₀ : V₀ ∈ 𝓤 X) (hV₀_symm : SetRel.IsSymm V₀) :
    ∃ V : ℕ → SetRel X X, V 0 = V₀ ∧ (∀ n, V n ∈ 𝓤 X) ∧ (∀ n, SetRel.IsSymm (V n)) ∧
      Antitone V ∧ (∀ ⦃m n⦄, m < n → V n ○ (V n ○ V n) ⊆ V m) := by
  classical
  let step : { W : SetRel X X // W ∈ 𝓤 X ∧ SetRel.IsSymm W } →
      { W : SetRel X X // W ∈ 𝓤 X ∧ SetRel.IsSymm W } := fun W ↦
    let h := exists_symm_triple_comp_subset W.property.1
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  let seq : ℕ → { W : SetRel X X // W ∈ 𝓤 X ∧ SetRel.IsSymm W } :=
    Nat.rec ⟨V₀, hV₀, hV₀_symm⟩ fun _ W ↦ step W
  have hstep_sub : ∀ n, (seq (n + 1)).val ⊆ (seq n).val := fun n ↦
    (Classical.choose_spec (exists_symm_triple_comp_subset (seq n).property.1)).2.2.1
  have hstep_comp : ∀ n, (seq (n + 1)).val ○ ((seq (n + 1)).val ○ (seq (n +
      1)).val) ⊆ (seq n).val :=
    fun n ↦ (Classical.choose_spec (exists_symm_triple_comp_subset (seq n).property.1)).2.2.2
  have hanti : Antitone (fun n ↦ (seq n).val) := antitone_nat_of_succ_le hstep_sub
  refine ⟨fun n ↦ (seq n).val, rfl, fun n ↦ (seq n).property.1, fun n ↦
      (seq n).property.2, hanti, ?_⟩
  intro m n hmn
  have hle : (seq n).val ⊆ (seq (m + 1)).val := hanti (Nat.succ_le_of_lt hmn)
  exact (SetRel.comp_subset_comp hle (SetRel.comp_subset_comp hle hle)).trans (hstep_comp m)

private lemma exists_uniformContinuous_unitInterval_sep {X : Type*} [u : UniformSpace X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∃ f : X → unitInterval, UniformContinuous f ∧ f x₀ = 0 ∧ ∀ y, y ∉ U → f y = 1 := by
  classical
  obtain ⟨V₀, hV₀_mem, hV₀_symm, hV₀_ball⟩ :=
    UniformSpace.mem_nhds_iff_symm.mp (hU.mem_nhds hx₀)
  obtain ⟨V, hV0, hV_mem, hV_symm, hV_anti, hV_comp⟩ :=
    exists_dyadic_entourage_chain hV₀_mem hV₀_symm
  let d : X → X → ℝ≥0 := fun x y ↦ if h : ∃ n, (x, y) ∉ V n then (1 / 2) ^ Nat.find h else 0
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by
    have hnot : ¬ ∃ n, (x, x) ∉ V n := by
      push Not
      exact fun n ↦ refl_mem_uniformity (hV_mem n)
    simp [d, hnot]
  have hd_symm : ∀ x y, d x y = d y x := fun x y ↦ by
    have := hV_symm
    simp only [d, SetRel.comm]
  have hr : (1 / 2 : ℝ≥0) ∈ Set.Ioo (0 : ℝ≥0) 1 :=
    ⟨half_pos one_pos, NNReal.half_lt_self one_ne_zero⟩
  have hle_d : ∀ {x y : X} {n : ℕ}, (1 / 2 : ℝ≥0) ^ n ≤ d x y ↔ (x, y) ∉ V n := by
    intro x y n
    dsimp only [d]
    split_ifs with h
    · rw [(pow_right_strictAnti₀ hr.1 hr.2).le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨m, hmn, hm⟩ hn ↦ hm (hV_anti hmn hn), fun hn ↦ ⟨n, le_rfl, hn⟩⟩
    · push Not at h
      simp only [h, not_true, (pow_pos hr.1 _).not_ge]
  let PM : PseudoMetricSpace X := PseudoMetricSpace.ofPreNNDist d hd_self hd_symm
  let δ : X → X → ℝ := @dist X PM.toDist
  have hδ_le : ∀ x y, δ x y ≤ d x y := PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_symm
  have hd_le : ∀ x y, (d x y : ℝ) ≤ 2 * δ x y := by
    refine PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_symm fun x₁ x₂ x₃ x₄ ↦ ?_
    by_cases H : ∃ n, (x₁, x₄) ∉ V n
    · have hdH : d x₁ x₄ = (1 / 2) ^ Nat.find H := by simp only [d, H, ↓reduceDIte]
      rw [hdH, ← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ]
      simp only [le_max_iff, hle_d, ← not_and_or]
      rintro ⟨h₁₂, h₂₃, h₃₄⟩
      exact Nat.find_spec H (hV_comp (lt_add_one (Nat.find H)) ⟨x₂, h₁₂, x₃, h₂₃, h₃₄⟩)
    · simp [d, H]
  have hu_le_PM : u ≤ PM.toUniformSpace := by
    change 𝓤[u] ≤ 𝓤[PM.toUniformSpace]
    have hbasis := @Metric.uniformity_basis_dist_pow X PM (1 / 2) (by norm_num) (by norm_num)
    rw [hbasis.ge_iff]
    intro n _
    refine Filter.mem_of_superset (hV_mem n) ?_
    rintro ⟨x, y⟩ hxy
    change δ x y < (1 / 2 : ℝ) ^ n
    refine (hδ_le x y).trans_lt ?_
    have hnot : ¬ ((1 / 2 : ℝ≥0) ^ n ≤ d x y) := by rwa [hle_d, not_not]
    exact NNReal.coe_lt_coe.mpr (lt_of_not_ge hnot)
  let g : X → ℝ := fun y ↦ 2 * δ x₀ y
  have hg_uc_PM : UniformContinuous[PM.toUniformSpace, inferInstance] g := by
    rw [@Metric.uniformContinuous_iff X ℝ PM inferInstance]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun y₁ y₂ hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hsub : |δ x₀ y₁ - δ x₀ y₂| ≤ δ y₁ y₂ := by
      have hc₁ : δ x₀ y₁ = δ y₁ x₀ := @PseudoMetricSpace.dist_comm X PM x₀ y₁
      have hc₂ : δ x₀ y₂ = δ y₂ x₀ := @PseudoMetricSpace.dist_comm X PM x₀ y₂
      rw [hc₁, hc₂]
      exact @abs_dist_sub_le X PM y₁ y₂ x₀
    have heq : |2 * δ x₀ y₁ - 2 * δ x₀ y₂| = 2 * |δ x₀ y₁ - δ x₀ y₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
    have hy' : δ y₁ y₂ < ε / 2 := hy
    linarith
  have hproj_uc : UniformContinuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun a b hab ↦ ?_⟩
    exact (Set.abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).trans_lt hab
  let f : X → unitInterval := fun y ↦ Set.projIcc 0 1 zero_le_one (g y)
  have hf_uc : UniformContinuous f := by
    change UniformContinuous (Set.projIcc 0 1 zero_le_one ∘ g)
    rw [uniformContinuous_iff_le_comap, UniformSpace.comap_comap]
    exact hu_le_PM.trans ((uniformContinuous_iff_le_comap.mp hg_uc_PM).trans
      (UniformSpace.comap_monotone (uniformContinuous_iff_le_comap.mp hproj_uc)))
  refine ⟨f, hf_uc, ?_, ?_⟩
  · have hδ0 : δ x₀ x₀ = 0 := @PseudoMetricSpace.dist_self X PM x₀
    simp [f, g, hδ0]
  · intro y hyU
    have hy_not_ball : y ∉ SetRel.ball V₀ x₀ := fun hy ↦ hyU (hV₀_ball hy)
    have hxy_not_V0 : (x₀, y) ∉ V 0 := by
      rw [hV0]
      have := hV₀_symm
      simpa [SetRel.mem_ball, SetRel.comm] using hy_not_ball
    have hd1 : (1 : ℝ≥0) ≤ d x₀ y := by
      simpa using hle_d.mpr hxy_not_V0
    have hg1 : (1 : ℝ) ≤ g y := by
      have h1 : (1 : ℝ) ≤ (d x₀ y : ℝ) := by exact_mod_cast hd1
      exact h1.trans (hd_le x₀ y)
    exact Set.projIcc_of_right_le zero_le_one hg1

/-- **Samuel's topological compatibility theorem**: the precompact replica `precompactReplica u`
induces the exact same topology on `X` as `u`. -/
@[simp]
theorem precompactReplica_toTopologicalSpace_eq {X : Type*} (u : UniformSpace X) :
    (precompactReplica u).toTopologicalSpace = u.toTopologicalSpace := by
  apply le_antisymm
  · refine TopologicalSpace.le_def.mpr fun U hU ↦
      (@isOpen_iff_mem_nhds X (precompactReplica u).toTopologicalSpace U).mpr fun x₀ hx₀ ↦ ?_
    obtain ⟨f, hf_uc, hfx₀, hf_compl⟩ :=
      @exists_uniformContinuous_unitInterval_sep X u U hU x₀ hx₀
    have hf_uc_rep : UniformContinuous[precompactReplica u, inferInstance] f :=
      (uniformContinuous_precompactReplica_iff isCompact_univ.totallyBounded).mpr hf_uc
    have hf_cont_rep :
        @Continuous X unitInterval (precompactReplica u).toTopologicalSpace inferInstance f :=
      @UniformContinuous.continuous X unitInterval (precompactReplica u) inferInstance f hf_uc_rep
    let W : Set unitInterval := {t : unitInterval | (t : ℝ) < 1 / 2}
    have hW_open : IsOpen W := isOpen_lt continuous_subtypeVal continuous_const
    have hpre_open : @IsOpen X (precompactReplica u).toTopologicalSpace (f ⁻¹' W) :=
      (@continuous_def X unitInterval (precompactReplica u).toTopologicalSpace inferInstance f).mp
        hf_cont_rep W hW_open
    have hx₀W : x₀ ∈ f ⁻¹' W := by
      change (f x₀ : ℝ) < 1 / 2
      rw [hfx₀]
      norm_num
    have hsub : f ⁻¹' W ⊆ U := by
      intro y hy
      by_contra hyU
      have h1 : f y = 1 := hf_compl y hyU
      have hlt : (f y : ℝ) < 1 / 2 := hy
      rw [h1] at hlt
      norm_num at hlt
    exact @Filter.mem_of_superset X (@nhds X (precompactReplica u).toTopologicalSpace x₀)
      (f ⁻¹' W) U
      (@IsOpen.mem_nhds X (precompactReplica u).toTopologicalSpace x₀ (f ⁻¹' W) hpre_open hx₀W)
      hsub
  · exact toTopologicalSpace_mono (le_precompactReplica u)

/-- Separation (`T0Space`) for `precompactReplica u` coincides with separation for `u`. -/
theorem t0Space_precompactReplica_iff {X : Type*} (u : UniformSpace X) :
    @T0Space X (precompactReplica u).toTopologicalSpace ↔ @T0Space X u.toTopologicalSpace := by
  rw [precompactReplica_toTopologicalSpace_eq]

end UnitIntervalAndTopology

/-! ### 3. The Samuel compactification of a uniform space -/

/-- The **Samuel compactification** of a uniform space `(X, u)`, constructed as the separated
Cauchy completion of `X` with respect to its precompact replica `precompactReplica u`. -/
@[expose]
def SamuelCompactification {X : Type u} (u : UniformSpace X) : Type u :=
  @Completion X (precompactReplica u)

namespace SamuelCompactification

section Instances

variable {X : Type u} (u : UniformSpace X)

/-- Canonical uniform structure on `SamuelCompactification u`. -/
instance instUniformSpace : UniformSpace (SamuelCompactification u) :=
  @Completion.uniformSpace X (precompactReplica u)

/-- `SamuelCompactification u` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (SamuelCompactification u) :=
  @Completion.completeSpace X (precompactReplica u)

/-- `SamuelCompactification u` is separated (`T0Space`, and hence `T2Space` and `T4Space`). -/
instance instT0Space : T0Space (SamuelCompactification u) :=
  @Completion.t0Space X (precompactReplica u)

/-- `SamuelCompactification u` is compact (complete and totally bounded). -/
instance instCompactSpace : CompactSpace (SamuelCompactification u) :=
  compactSpace_completion_of_totallyBounded (precompactReplica u)
    (totallyBounded_precompactReplica u)

/-- `SamuelCompactification u` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (SamuelCompactification u) :=
  @Completion.inhabited X (precompactReplica u) ‹_›

/-- `SamuelCompactification u` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (SamuelCompactification u) :=
  (@Completion.nonempty_completion_iff X (precompactReplica u)).mpr ‹_›

/-- `SamuelCompactification u` is a subsingleton whenever `X` is a subsingleton. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (SamuelCompactification u) := by
  let _ : UniformSpace X := precompactReplica u
  change Subsingleton (Completion X)
  refine ⟨fun a b ↦ ?_⟩
  refine Completion.induction_on₂ a b (isClosed_eq continuous_fst continuous_snd) fun x y ↦ ?_
  rw [Subsingleton.elim x y]

@[simp]
theorem nonempty_iff : Nonempty (SamuelCompactification u) ↔ Nonempty X :=
  @Completion.nonempty_completion_iff X (precompactReplica u)

end Instances

end SamuelCompactification

/-- Canonical unit map `X → SamuelCompactification u` sending each point of `X` to its image in
the completion of `(X, precompactReplica u)`. -/
def samuelUnit {X : Type u} (u : UniformSpace X) : X → SamuelCompactification u :=
  @Completion.coe' X (precompactReplica u)

/-- Defining formula for `UniformSpace.samuelUnit`. -/
theorem samuelUnit_def {X : Type u} (u : UniformSpace X) :
    samuelUnit u = @Completion.coe' X (precompactReplica u) :=
  (rfl)

section SamuelUnitProperties

/-- `samuelUnit u` is uniformly continuous with respect to `precompactReplica u`. -/
theorem uniformContinuous_samuelUnit_precompactReplica {X : Type u} (u : UniformSpace X) :
    UniformContinuous[precompactReplica u, inferInstance] (samuelUnit u) :=
  @Completion.uniformContinuous_coe X (precompactReplica u)

/-- `samuelUnit u` is uniformly continuous with respect to `u` itself. -/
theorem uniformContinuous_samuelUnit {X : Type u} (u : UniformSpace X) :
    UniformContinuous[u, inferInstance] (samuelUnit u) := by
  rw [uniformContinuous_iff_le_comap]
  exact (le_precompactReplica u).trans
    (uniformContinuous_iff_le_comap.mp (uniformContinuous_samuelUnit_precompactReplica u))

/-- `samuelUnit u` is uniform-inducing with respect to `precompactReplica u`. -/
theorem isUniformInducing_samuelUnit {X : Type u} (u : UniformSpace X) :
    @IsUniformInducing X (SamuelCompactification u) (precompactReplica u) inferInstance
      (samuelUnit u) :=
  @Completion.isUniformInducing_coe X (precompactReplica u)

/-- `samuelUnit u` is continuous on `(X, u)`. -/
@[continuity, fun_prop]
theorem continuous_samuelUnit {X : Type u} [u : UniformSpace X] :
    Continuous (samuelUnit u) :=
  (uniformContinuous_samuelUnit u).continuous

/-- `samuelUnit u` has dense range in `SamuelCompactification u`. -/
theorem denseRange_samuelUnit {X : Type u} (u : UniformSpace X) :
    DenseRange (samuelUnit u) :=
  @Completion.denseRange_coe X (precompactReplica u)

/-- `samuelUnit u` is topologically dense-inducing on `(X, u)` (even without `T0Space X`). -/
theorem isDenseInducing_samuelUnit {X : Type u} [u : UniformSpace X] :
    IsDenseInducing (samuelUnit u) := by
  have hd : @IsDenseInducing X (SamuelCompactification u)
      (precompactReplica u).toTopologicalSpace inferInstance (samuelUnit u) :=
    @Completion.isDenseInducing_coe X (precompactReplica u)
  rwa [precompactReplica_toTopologicalSpace_eq u] at hd

/-- On a separated uniform space `[T0Space X]`, `samuelUnit u` is injective. -/
theorem samuelUnit_injective {X : Type u} [u : UniformSpace X] [T0Space X] :
    Function.Injective (samuelUnit u) := by
  have hT0 : @T0Space X (precompactReplica u).toTopologicalSpace :=
    (t0Space_precompactReplica_iff u).mpr ‹_›
  exact @Completion.coe_injective X (precompactReplica u) hT0

@[simp, grind =]
theorem samuelUnit_inj {X : Type u} [u : UniformSpace X] [T0Space X] {x y : X} :
    samuelUnit u x = samuelUnit u y ↔ x = y :=
  (samuelUnit_injective (u := u)).eq_iff

/-- On a separated uniform space `[T0Space X]`, `samuelUnit u` is a uniform embedding with respect
to `precompactReplica u`. -/
theorem isUniformEmbedding_samuelUnit {X : Type u} [u : UniformSpace X] [T0Space X] :
    @IsUniformEmbedding X (SamuelCompactification u) (precompactReplica u) inferInstance
      (samuelUnit u) := by
  have hT0 : @T0Space X (precompactReplica u).toTopologicalSpace :=
    (t0Space_precompactReplica_iff u).mpr ‹_›
  exact @Completion.isUniformEmbedding_coe X (precompactReplica u) hT0

/-- On a separated uniform space `[T0Space X]`, `samuelUnit u` is a `u`-uniform embedding if and
only if `(X, u)` is totally bounded. -/
theorem isUniformEmbedding_samuelUnit_iff_totallyBounded {X : Type u} [u : UniformSpace X]
    [T0Space X] : IsUniformEmbedding (samuelUnit u) ↔ TotallyBounded (Set.univ : Set X) := by
  constructor
  · intro hemb
    simpa using totallyBounded_preimage hemb.isUniformInducing isCompact_univ.totallyBounded
  · intro htb
    have hEq : precompactReplica u = u :=
      (precompactReplica_eq_self_iff_totallyBounded u).mpr htb
    have h := isUniformEmbedding_samuelUnit (u := u)
    rwa [hEq] at h

/-- On a separated uniform space `[T0Space X]`, `samuelUnit u` is a dense topological embedding
with respect to `u`'s topology. -/
theorem isDenseEmbedding_samuelUnit {X : Type u} [u : UniformSpace X] [T0Space X] :
    IsDenseEmbedding (samuelUnit u) := by
  have hd : @IsDenseEmbedding X (SamuelCompactification u)
      (precompactReplica u).toTopologicalSpace inferInstance (samuelUnit u) := by
    have hT0 : @T0Space X (precompactReplica u).toTopologicalSpace :=
      (t0Space_precompactReplica_iff u).mpr ‹_›
    exact @Completion.isDenseEmbedding_coe X (precompactReplica u) hT0
  rwa [precompactReplica_toTopologicalSpace_eq u] at hd

/-- On a separated uniform space `[T0Space X]`, `samuelUnit u : X → SamuelCompactification u` is a
Hausdorff compactification of `X`. -/
theorem isHausdorffCompactification_samuelUnit {X : Type u} [u : UniformSpace X] [T0Space X] :
    TopologicalSpace.IsHausdorffCompactification (samuelUnit u) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_samuelUnit⟩

end SamuelUnitProperties

namespace SamuelCompactification

/-- `SamuelCompactification u` is nontrivial whenever `(X, u)` is separated and nontrivial. -/
instance instNontrivial {X : Type u} [u : UniformSpace X] [T0Space X] [Nontrivial X] :
    Nontrivial (SamuelCompactification u) :=
  (samuelUnit_injective (u := u)).nontrivial

/-- Bundled `TopologicalSpace.HausdorffCompactification X` associated to a separated uniform space
`(X, u)`. -/
@[expose]
def hausdorffCompactification {X : Type u} [u : UniformSpace X] [T0Space X] :
    TopologicalSpace.HausdorffCompactification X :=
  TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_samuelUnit (u := u))

@[simp]
theorem carrier_hausdorffCompactification {X : Type u} [u : UniformSpace X] [T0Space X] :
    (hausdorffCompactification (u := u)).carrier = SamuelCompactification u :=
  (rfl)

@[simp]
theorem emb_hausdorffCompactification {X : Type u} [u : UniformSpace X] [T0Space X] :
    (hausdorffCompactification (u := u)).emb = samuelUnit u :=
  (rfl)

/-! ### 4. Universal extension, functoriality, and completion comparison -/

section UniversalAndFunctorial

/-- Closed-predicate density induction principle for `SamuelCompactification u`. -/
theorem induction_on {X : Type u} {u : UniformSpace X} {p : SamuelCompactification u → Prop}
    (z : SamuelCompactification u) (hp : IsClosed {z | p z})
    (ih : ∀ x : X, p (samuelUnit u x)) : p z :=
  @Completion.induction_on X (precompactReplica u) p z hp ih

/-- Two continuous maps out of `SamuelCompactification u` into a Hausdorff space `Y` that agree
along `samuelUnit u` are equal. -/
theorem ext {X : Type u} {Y : Type v} {u : UniformSpace X} [TopologicalSpace Y] [T2Space Y]
    {g₁ g₂ : SamuelCompactification u → Y} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ x : X, g₁ (samuelUnit u x) = g₂ (samuelUnit u x)) : g₁ = g₂ :=
  @Completion.ext X (precompactReplica u) Y _ _ g₁ g₂ hg₁ hg₂ h

/-- Universal extension of a map `f : X → K` into a compact Hausdorff space `K` to
`SamuelCompactification u → K`, constructed via `uniformSpaceOfCompactR1`. When `f` is
`u`-uniformly continuous, `extend u f` continuously extends `f` along `samuelUnit u`. -/
noncomputable def extend {X : Type u} {K : Type v} (u : UniformSpace X)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : X → K) :
    SamuelCompactification u → K :=
  @Completion.extension X (precompactReplica u) K uniformSpaceOfCompactR1 f

/-- Defining formula for `SamuelCompactification.extend`. -/
theorem extend_def {X : Type u} {K : Type v} (u : UniformSpace X)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : X → K) :
    extend u f = @Completion.extension X (precompactReplica u) K uniformSpaceOfCompactR1 f :=
  (rfl)

/-- `SamuelCompactification.extend u f` is continuous into `K`. -/
@[continuity, fun_prop]
theorem continuous_extend {X : Type u} {K : Type v} (u : UniformSpace X)
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : X → K) :
    Continuous (extend u f) := by
  let _ : UniformSpace K := uniformSpaceOfCompactR1
  exact @Completion.continuous_extension X (precompactReplica u) K uniformSpaceOfCompactR1 f
    complete_of_compact

/-- When `K` carries a compatible `UniformSpace`, `SamuelCompactification.extend u f` is uniformly
continuous. -/
theorem uniformContinuous_extend {X : Type u} {K : Type v} (u : UniformSpace X)
    [uK : UniformSpace K] [CompactSpace K] [T2Space K] (f : X → K) :
    UniformContinuous (extend u f) :=
  CompactSpace.uniformContinuous_of_continuous (continuous_extend u f)

/-- Universal evaluation for a compact Hausdorff topological space `K` equipped with its unique
compatible uniformity `uniformSpaceOfCompactR1`. -/
theorem extend_samuelUnit_of_uniformSpaceOfCompactR1 {X : Type u} {K : Type v}
    {u : UniformSpace X} [TopologicalSpace K] [CompactSpace K] [T2Space K] {f : X → K}
    (hf : UniformContinuous[u, uniformSpaceOfCompactR1] f) (x : X) :
    extend u f (samuelUnit u x) = f x := by
  have htb : @TotallyBounded K uniformSpaceOfCompactR1 Set.univ :=
    @IsCompact.totallyBounded K uniformSpaceOfCompactR1 Set.univ isCompact_univ
  have hf_rep : UniformContinuous[precompactReplica u, uniformSpaceOfCompactR1] f :=
    (uniformContinuous_precompactReplica_iff htb).mpr hf
  exact @Completion.extension_coe X (precompactReplica u) K uniformSpaceOfCompactR1 f
    (inferInstanceAs (T0Space K)) hf_rep x

/-- **Universal extension property of the Samuel compactification**: every `u`-uniformly continuous
map `f : X → K` into a compact Hausdorff uniform space `K` satisfies
`extend u f (samuelUnit u x) = f x`. -/
theorem extend_samuelUnit {X : Type u} {K : Type v} {u : UniformSpace X}
    [uK : UniformSpace K] [CompactSpace K] [T2Space K] {f : X → K}
    (hf : UniformContinuous[u, uK] f) (x : X) :
    extend u f (samuelUnit u x) = f x := by
  have huK : uK = uniformSpaceOfCompactR1 := unique_uniformity_of_compact rfl rfl
  exact extend_samuelUnit_of_uniformSpaceOfCompactR1 (huK ▸ hf) x

/-- Uniqueness of the continuous extension along `samuelUnit u` into a compact Hausdorff uniform
space `K`. -/
theorem extend_unique {X : Type u} {K : Type v} {u : UniformSpace X}
    [uK : UniformSpace K] [CompactSpace K] [T2Space K] {f : X → K}
    (hf : UniformContinuous[u, uK] f) {g : SamuelCompactification u → K}
    (hg : Continuous g) (h : ∀ x : X, g (samuelUnit u x) = f x) :
    extend u f = g :=
  ext (continuous_extend u f) hg fun x ↦ (extend_samuelUnit hf x).trans (h x).symm

/-- Extending `g ∘ samuelUnit u` for any continuous `g : SamuelCompactification u → K` recovers
`g`. -/
@[simp]
theorem extend_comp_samuelUnit {X : Type u} {K : Type v} {u : UniformSpace X}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {g : SamuelCompactification u → K} (hg : Continuous g) :
    extend u (g ∘ samuelUnit u) = g := by
  have hg_uc : UniformContinuous[inferInstance, uniformSpaceOfCompactR1] g :=
    @CompactSpace.uniformContinuous_of_continuous (SamuelCompactification u) K
      inferInstance uniformSpaceOfCompactR1 inferInstance g hg
  have hcomp_uc : UniformContinuous[u, uniformSpaceOfCompactR1] (g ∘ samuelUnit u) := by
    rw [uniformContinuous_iff_le_comap, UniformSpace.comap_comap]
    exact (uniformContinuous_iff_le_comap.mp (uniformContinuous_samuelUnit u)).trans
      (UniformSpace.comap_monotone (uniformContinuous_iff_le_comap.mp hg_uc))
  exact ext (continuous_extend u _) hg fun x ↦
    extend_samuelUnit_of_uniformSpaceOfCompactR1 hcomp_uc x

/-- **Order characterization in `HausdorffCompactification X`**: on a separated uniform space
`(X, u)`, a Hausdorff compactification `C` is dominated by the Samuel compactification
(`C ≤ hausdorffCompactification`) if and only if `C.emb` is `u`-uniformly continuous into `C` with
its unique compact Hausdorff uniformity. -/
theorem le_hausdorffCompactification_iff_uniformContinuous_emb {X : Type u}
    [u : UniformSpace X] [T0Space X] (C : TopologicalSpace.HausdorffCompactification X) :
    C ≤ hausdorffCompactification (u := u) ↔
      UniformContinuous[u, uniformSpaceOfCompactR1] C.emb := by
  rw [TopologicalSpace.HausdorffCompactification.le_iff_nonempty_hom]
  constructor
  · rintro ⟨q⟩
    let qf : SamuelCompactification u → C := q
    have hq_cont : Continuous qf := q.continuous
    have hq_uc : UniformContinuous[inferInstance, uniformSpaceOfCompactR1] qf :=
      @CompactSpace.uniformContinuous_of_continuous (SamuelCompactification u) C
        inferInstance uniformSpaceOfCompactR1 inferInstance qf hq_cont
    have heq : C.emb = qf ∘ samuelUnit u :=
      funext fun x ↦ (q.map_emb x).symm
    rw [heq, uniformContinuous_iff_le_comap, UniformSpace.comap_comap]
    exact (uniformContinuous_iff_le_comap.mp (uniformContinuous_samuelUnit u)).trans
      (UniformSpace.comap_monotone (uniformContinuous_iff_le_comap.mp hq_uc))
  · intro hf
    exact ⟨⟨⟨extend u C.emb, continuous_extend u C.emb⟩,
      extend_samuelUnit_of_uniformSpaceOfCompactR1 hf⟩⟩

/-- Functorial action of `SamuelCompactification` on maps `f : X → Y`. -/
noncomputable def map {X : Type u} {Y : Type v} (uX : UniformSpace X) (uY : UniformSpace Y)
    (f : X → Y) : SamuelCompactification uX → SamuelCompactification uY :=
  @Completion.map X (precompactReplica uX) Y (precompactReplica uY) f

/-- Defining formula for `SamuelCompactification.map`. -/
theorem map_def {X : Type u} {Y : Type v} (uX : UniformSpace X) (uY : UniformSpace Y)
    (f : X → Y) :
    map uX uY f = @Completion.map X (precompactReplica uX) Y (precompactReplica uY) f :=
  (rfl)

/-- `SamuelCompactification.map uX uY f` is uniformly continuous. -/
theorem uniformContinuous_map {X : Type u} {Y : Type v} (uX : UniformSpace X)
    (uY : UniformSpace Y) (f : X → Y) : UniformContinuous (map uX uY f) :=
  @Completion.uniformContinuous_map X (precompactReplica uX) Y (precompactReplica uY) f

/-- `SamuelCompactification.map uX uY f` is continuous. -/
@[continuity, fun_prop]
theorem continuous_map {X : Type u} {Y : Type v} (uX : UniformSpace X)
    (uY : UniformSpace Y) (f : X → Y) : Continuous (map uX uY f) :=
  @Completion.continuous_map X (precompactReplica uX) Y (precompactReplica uY) f

/-- Naturality of `SamuelCompactification.map` with respect to `samuelUnit` for `u`-uniformly
continuous maps. -/
theorem map_samuelUnit {X : Type u} {Y : Type v} {uX : UniformSpace X} {uY : UniformSpace Y}
    {f : X → Y} (hf : UniformContinuous[uX, uY] f) (x : X) :
    map uX uY f (samuelUnit uX x) = samuelUnit uY (f x) :=
  @Completion.map_coe X (precompactReplica uX) Y (precompactReplica uY) f hf.precompactReplica x

/-- Uniqueness of `SamuelCompactification.map`: any continuous map commuting with `samuelUnit`
equals `map uX uY f`. -/
theorem map_unique {X : Type u} {Y : Type v} {uX : UniformSpace X} {uY : UniformSpace Y}
    {f : X → Y} (hf : UniformContinuous[uX, uY] f)
    {g : SamuelCompactification uX → SamuelCompactification uY} (hg : Continuous g)
    (h : ∀ x : X, g (samuelUnit uX x) = samuelUnit uY (f x)) :
    map uX uY f = g :=
  ext (continuous_map uX uY f) hg fun x ↦ (map_samuelUnit hf x).trans (h x).symm

@[simp]
theorem map_id {X : Type u} (u : UniformSpace X) :
    map u u (id : X → X) = id :=
  @Completion.map_id X (precompactReplica u)

/-- Functorial composition for `SamuelCompactification.map`. -/
theorem map_comp {X : Type u} {Y : Type v} {Z : Type w} {uX : UniformSpace X}
    {uY : UniformSpace Y} {uZ : UniformSpace Z} {g : Y → Z} {f : X → Y}
    (hg : UniformContinuous[uY, uZ] g) (hf : UniformContinuous[uX, uY] f) :
    map uY uZ g ∘ map uX uY f = map uX uZ (g ∘ f) :=
  @Completion.map_comp X (precompactReplica uX) Y (precompactReplica uY)
    Z (precompactReplica uZ) g f hg.precompactReplica hf.precompactReplica

/-- Pointwise functorial composition for `SamuelCompactification.map`. -/
theorem map_apply {X : Type u} {Y : Type v} {Z : Type w} {uX : UniformSpace X}
    {uY : UniformSpace Y} {uZ : UniformSpace Z} {g : Y → Z} {f : X → Y}
    (hg : UniformContinuous[uY, uZ] g) (hf : UniformContinuous[uX, uY] f)
    (z : SamuelCompactification uX) :
    map uY uZ g (map uX uY f z) = map uX uZ (g ∘ f) z :=
  congrFun (map_comp hg hf) z

private def precompactReplicaUniformEquiv {X : Type u} {Y : Type v}
    [uX : UniformSpace X] [uY : UniformSpace Y] (e : X ≃ᵤ Y) :
    @UniformEquiv X Y (precompactReplica uX) (precompactReplica uY) :=
  @UniformEquiv.mk X Y (precompactReplica uX) (precompactReplica uY) e.toEquiv
    e.uniformContinuous_toFun.precompactReplica
    e.uniformContinuous_invFun.precompactReplica

/-- Uniform isomorphism between Samuel compactifications induced by a uniform isomorphism
`e : X ≃ᵤ Y`. -/
noncomputable def mapEquiv {X : Type u} {Y : Type v} [uX : UniformSpace X] [uY : UniformSpace Y]
    (e : X ≃ᵤ Y) : SamuelCompactification uX ≃ᵤ SamuelCompactification uY :=
  @Completion.mapEquiv X (precompactReplica uX) Y (precompactReplica uY)
    (precompactReplicaUniformEquiv e)

@[simp]
theorem mapEquiv_samuelUnit {X : Type u} {Y : Type v} [uX : UniformSpace X] [uY : UniformSpace Y]
    (e : X ≃ᵤ Y) (x : X) :
    mapEquiv e (samuelUnit uX x) = samuelUnit uY (e x) :=
  @Completion.mapEquiv_coe X (precompactReplica uX) Y (precompactReplica uY)
    (precompactReplicaUniformEquiv e) x

@[simp]
theorem mapEquiv_symm {X : Type u} {Y : Type v} [uX : UniformSpace X] [uY : UniformSpace Y]
    (e : X ≃ᵤ Y) : (mapEquiv e).symm = mapEquiv e.symm :=
  @Completion.mapEquiv_symm X (precompactReplica uX) Y (precompactReplica uY)
    (precompactReplicaUniformEquiv e)

/-- Canonical comparison map `SamuelCompactification u₁ → SamuelCompactification u₂` induced by a
refinement `h : u₁ ≤ u₂` (`u₁` finer than `u₂`). -/
noncomputable def homOfLE {X : Type u} {u₁ u₂ : UniformSpace X} (_h : u₁ ≤ u₂) :
    SamuelCompactification u₁ → SamuelCompactification u₂ :=
  map u₁ u₂ id

/-- Defining formula for `SamuelCompactification.homOfLE`. -/
theorem homOfLE_def {X : Type u} {u₁ u₂ : UniformSpace X} (h : u₁ ≤ u₂) :
    homOfLE h = map u₁ u₂ id :=
  (rfl)

/-- `SamuelCompactification.homOfLE h` is uniformly continuous. -/
theorem uniformContinuous_homOfLE {X : Type u} {u₁ u₂ : UniformSpace X} (h : u₁ ≤ u₂) :
    UniformContinuous (homOfLE h) :=
  uniformContinuous_map u₁ u₂ id

/-- `SamuelCompactification.homOfLE h` is continuous. -/
@[continuity, fun_prop]
theorem continuous_homOfLE {X : Type u} {u₁ u₂ : UniformSpace X} (h : u₁ ≤ u₂) :
    Continuous (homOfLE h) :=
  continuous_map u₁ u₂ id

@[simp, grind =]
theorem homOfLE_samuelUnit {X : Type u} {u₁ u₂ : UniformSpace X} (h : u₁ ≤ u₂) (x : X) :
    homOfLE h (samuelUnit u₁ x) = samuelUnit u₂ x :=
  map_samuelUnit (le_iff_uniformContinuous_id.mp h) x

@[simp]
theorem homOfLE_rfl {X : Type u} (u : UniformSpace X) :
    homOfLE (le_refl u) = id :=
  map_id u

theorem homOfLE_comp {X : Type u} {u₁ u₂ u₃ : UniformSpace X} (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) :
    homOfLE h₂₃ ∘ homOfLE h₁₂ = homOfLE (h₁₂.trans h₂₃) :=
  map_comp (le_iff_uniformContinuous_id.mp h₂₃) (le_iff_uniformContinuous_id.mp h₁₂)

@[simp]
theorem homOfLE_apply {X : Type u} {u₁ u₂ u₃ : UniformSpace X} (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃)
    (z : SamuelCompactification u₁) :
    homOfLE h₂₃ (homOfLE h₁₂ z) = homOfLE (h₁₂.trans h₂₃) z :=
  congrFun (homOfLE_comp h₁₂ h₂₃) z

/-- Every refinement comparison map
`homOfLE h : SamuelCompactification u₁ → SamuelCompactification u₂` is surjective. -/
theorem surjective_homOfLE {X : Type u} {u₁ u₂ : UniformSpace X} (h : u₁ ≤ u₂) :
    Function.Surjective (homOfLE h) := by
  rw [← Set.range_eq_univ]
  have hcl : IsClosed (Set.range (homOfLE h)) := (isCompact_range (continuous_homOfLE h)).isClosed
  have hsub : Set.range (samuelUnit u₂) ⊆ Set.range (homOfLE h) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨samuelUnit u₁ x, homOfLE_samuelUnit h x⟩
  exact Set.univ_subset_iff.mp
    ((denseRange_samuelUnit u₂).closure_range ▸ hcl.closure_subset_iff.mpr hsub)

private def idReplicaUniformEquiv {X : Type u} [u : UniformSpace X]
    (hu : TotallyBounded (Set.univ : Set X)) :
    @UniformEquiv X X (precompactReplica u) u :=
  @UniformEquiv.mk X X (precompactReplica u) u (Equiv.refl X)
    (le_iff_uniformContinuous_id.mp (precompactReplica_le le_rfl hu))
    (uniformContinuous_id_precompactReplica u)

/-- When `(X, u)` is already totally bounded, `SamuelCompactification u` is canonically uniformly
isomorphic to the standard Cauchy completion `UniformSpace.Completion X`. -/
noncomputable def equivCompletion {X : Type u} [u : UniformSpace X]
    (hu : TotallyBounded (Set.univ : Set X)) :
    SamuelCompactification u ≃ᵤ Completion X :=
  @Completion.mapEquiv X (precompactReplica u) X u (idReplicaUniformEquiv hu)

@[simp]
theorem equivCompletion_samuelUnit {X : Type u} [u : UniformSpace X]
    (hu : TotallyBounded (Set.univ : Set X)) (x : X) :
    equivCompletion hu (samuelUnit u x) = (x : Completion X) :=
  @Completion.mapEquiv_coe X (precompactReplica u) X u (idReplicaUniformEquiv hu) x

@[simp]
theorem equivCompletion_symm_coe {X : Type u} [u : UniformSpace X]
    (hu : TotallyBounded (Set.univ : Set X)) (x : X) :
    (equivCompletion hu).symm (x : Completion X) = samuelUnit u x := by
  apply (equivCompletion hu).injective
  simp [equivCompletion_samuelUnit]

/-- Rigidity on already compact separated uniform spaces: `SamuelCompactification u ≃ᵤ X`. -/
noncomputable def equivSelf {X : Type u} [u : UniformSpace X] [CompactSpace X] [T0Space X] :
    SamuelCompactification u ≃ᵤ X :=
  (equivCompletion isCompact_univ.totallyBounded).trans
    Completion.UniformCompletion.completeEquivSelf

@[simp]
theorem equivSelf_samuelUnit {X : Type u} [u : UniformSpace X] [CompactSpace X] [T0Space X]
    (x : X) : equivSelf (samuelUnit u x) = x := by
  simp only [equivSelf, UniformEquiv.trans_apply, equivCompletion_samuelUnit]
  exact Completion.extension_coe uniformContinuous_id x

@[simp]
theorem equivSelf_symm_apply {X : Type u} [u : UniformSpace X] [CompactSpace X] [T0Space X]
    (x : X) : equivSelf.symm x = samuelUnit u x :=
  equivSelf.symm_apply_eq.mpr (equivSelf_samuelUnit x).symm

end UniversalAndFunctorial

end SamuelCompactification

/-! ### 5. Nontrivial witnesses on `unitInterval` and `ℝ` -/

section Witnesses

/-- The compact metric space `unitInterval = [0, 1]` is fixed by `precompactReplica`. -/
theorem precompactReplica_unitInterval :
    precompactReplica (inferInstance : UniformSpace unitInterval) =
      (inferInstance : UniformSpace unitInterval) :=
  (precompactReplica_eq_self_iff_totallyBounded _).mpr isCompact_univ.totallyBounded

/-- Canonical uniform isomorphism identifying the Samuel compactification of `unitInterval` with
`unitInterval` itself (`[Nontrivial unitInterval]`). -/
noncomputable def samuelCompactificationEquivUnitInterval :
    SamuelCompactification (inferInstance : UniformSpace unitInterval) ≃ᵤ unitInterval :=
  SamuelCompactification.equivSelf (X := unitInterval)

@[simp]
theorem samuelCompactificationEquivUnitInterval_samuelUnit (t : unitInterval) :
    samuelCompactificationEquivUnitInterval
      (samuelUnit (inferInstance : UniformSpace unitInterval) t) = t :=
  SamuelCompactification.equivSelf_samuelUnit (X := unitInterval) t

/-- The Euclidean real line `ℝ` is not totally bounded. -/
private theorem not_totallyBounded_univ_real : ¬ TotallyBounded (Set.univ : Set ℝ) := by
  intro htb
  have hcomp : IsCompact (Set.univ : Set ℝ) := htb.isCompact_of_isComplete isComplete_univ
  exact not_bddAbove_univ hcomp.bddAbove

/-- On `ℝ`, the precompact replica strictly coarsens (`≠`) the Euclidean metric uniformity. -/
theorem precompactReplica_real_ne_self :
    precompactReplica (inferInstance : UniformSpace ℝ) ≠ (inferInstance : UniformSpace ℝ) :=
  mt (precompactReplica_eq_self_iff_totallyBounded _).mp not_totallyBounded_univ_real

/-- Strict refinement `u_ℝ < precompactReplica u_ℝ` on `UniformSpace ℝ`. -/
theorem lt_precompactReplica_real :
    (inferInstance : UniformSpace ℝ) < precompactReplica (inferInstance : UniformSpace ℝ) :=
  lt_of_le_of_ne (le_precompactReplica _) precompactReplica_real_ne_self.symm

/-- `precompactReplica` is not the identity operator on `UniformSpace ℝ`. -/
theorem precompactReplica_ne_id_real :
    (precompactReplica : UniformSpace ℝ → UniformSpace ℝ) ≠ id := fun h ↦
  precompactReplica_real_ne_self (congrFun h inferInstance)

/-- The Samuel compactification remainder of Euclidean `ℝ` is nonempty. -/
theorem nonempty_compactificationRemainder_samuelUnit_real :
    (TopologicalSpace.compactificationRemainder
      (samuelUnit (inferInstance : UniformSpace ℝ))).Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, TopologicalSpace.compactificationRemainder_def, Ne,
    Set.compl_empty_iff]
  intro hsurj
  have hemb : IsEmbedding (samuelUnit (inferInstance : UniformSpace ℝ)) :=
    (isDenseEmbedding_samuelUnit (u := (inferInstance : UniformSpace ℝ))).isEmbedding
  have hcomp_univ : IsCompact (Set.univ : Set ℝ) :=
    hemb.isCompact_iff.mpr (by simpa [hsurj] using isCompact_univ)
  exact not_bddAbove_univ hcomp_univ.bddAbove

/-- The Samuel compactification remainder of Euclidean `ℝ` is closed. -/
theorem isClosed_compactificationRemainder_samuelUnit_real :
    IsClosed (TopologicalSpace.compactificationRemainder
      (samuelUnit (inferInstance : UniformSpace ℝ))) :=
  (isHausdorffCompactification_samuelUnit
    (u := (inferInstance : UniformSpace ℝ))).locallyCompactSpace_iff_isClosed_remainder.mp
    inferInstance

end Witnesses

end UniformSpace
