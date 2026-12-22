module

public import PaperLib.Geometry.Manifold.WhitneyTopology.JetSpace
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.Exhaustion

/-!
# Strong Whitney $C^\infty$-Topology on Spaces of Smooth Maps

Development of the strong (fine) Whitney $C^\infty$-topology on the space
$C^\infty(M, N)$ of smooth maps between finite-dimensional boundaryless real manifolds, defined
via basic open sets $M(O) := \{ f \in C^\infty(M, N) \mid j^k f(M) \subseteq O \}$ for open
subsets $O \subseteq J^k(M, N)$ of the higher-order jet spaces from
`PaperLib.Geometry.Manifold.WhitneyTopology.JetSpace`.

The strong Whitney $C^\infty$-topology is not registered as a global `TopologicalSpace` instance
on `C^∞⟮IM, M; IN, N⟯`; use `open scoped Manifold.WhitneyCInf` to activate
`Manifold.whitneyCInfTopology` (at priority `1100`) and `Manifold.t2Space_whitneyCInf`.

## Main declarations

- `Manifold.jetBasicOpen`, `Manifold.jetBasicOpen_def`, `Manifold.mem_jetBasicOpen_iff`,
  `Manifold.jetBasicOpen_univ`, `Manifold.jetBasicOpen_inter`, `Manifold.jetBasicOpen_mono`,
  `Manifold.jetBasicOpen_eq_jetTrunc`.
- `Manifold.whitneyCInfTopology`, `Manifold.whitneyCInfTopology_def`,
  `Manifold.isOpen_jetBasicOpen`, `Manifold.isTopologicalBasis_whitneyCInf`,
  `Manifold.mem_nhds_whitneyCInf_iff`, `Manifold.isOpen_whitneyCInf_iff`.
- `Manifold.continuous_eval_whitneyCInf`, `Manifold.t2Space_whitneyCInf`,
  `Manifold.whitneyCInfTopology_le_manifoldWeakWhitneyTopology`,
  `Manifold.discreteTopology_whitneyCInf_of_discreteTopology_target`,
  `Manifold.discreteTopology_whitneyCInf_of_finrank_target_eq_zero`.
- `Manifold.ProperSmoothMap`, `Manifold.ProperSmoothMap.coe`, `Manifold.ProperSmoothMap.coe_def`,
  `Manifold.ProperSmoothMap.coe_mk`, `Manifold.ProperSmoothMap.coe_injective`,
  `Manifold.ProperSmoothMap.isProperMap`, `Manifold.isProperMap_of_compactSpace`,
  `Manifold.properSmoothMapHomeomorphOfCompact`,
  `Manifold.properSmoothMapHomeomorphOfCompact_apply`,
  `Manifold.properSmoothMapHomeomorphOfCompact_symm_apply`, `Manifold.isOpen_setOf_isProperMap`.
- `Manifold.continuous_jetExt_of_contMDiff_prod`,
  `Manifold.exists_nhds_forall_mem_jetBasicOpen_of_eqOn_compl_compact`,
  `Manifold.exists_pos_forall_mem_jetBasicOpen_of_eqOn_compl_compact`,
  `Manifold.continuousAt_whitneyCInf_of_eqOn_compl_compact`,
  `Manifold.continuous_whitneyCInf_of_contMDiff_prod`.
- Concrete witnesses on `ℝ → ℝ`: `Manifold.isProperMap_contMDiffMap_id_real`,
  `Manifold.not_isProperMap_contMDiffMap_const_real`,
  `Manifold.exists_jetBasicOpen_sep_id_zero_real`.

## References

* Shunsuke Ichiki, *Non-density of $C^0$-stable mappings on non-compact manifolds*,
  arXiv:2301.01553 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Basic jet open sets -/

section BasicOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The basic jet open set
$M(O) := \{ f \in C^\infty(M, N) \mid \forall x \in M,\; j^k f(x) \in O \}$ determined by a subset
$O \subseteq J^k(M, N)$. -/
@[expose]
def jetBasicOpen (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F G)
    (k : ℕ) (O : Set (JetSpace IM IN M N k)) : Set C^∞⟮IM, M; IN, N⟯ :=
  { f | ∀ x : M, jetExt IM IN k f x ∈ O }

/-- Defining formula for `Manifold.jetBasicOpen`. -/
theorem jetBasicOpen_def (IM : ModelWithCorners ℝ E H) (IN : ModelWithCorners ℝ F G)
    (k : ℕ) (O : Set (JetSpace IM IN M N k)) :
    jetBasicOpen IM IN k O = { f : C^∞⟮IM, M; IN, N⟯ | ∀ x : M, jetExt IM IN k f x ∈ O } := rfl

@[simp]
theorem mem_jetBasicOpen_iff {k : ℕ} {O : Set (JetSpace IM IN M N k)}
    {f : C^∞⟮IM, M; IN, N⟯} :
    f ∈ jetBasicOpen IM IN k O ↔ ∀ x : M, jetExt IM IN k f x ∈ O := Iff.rfl

@[simp]
theorem jetBasicOpen_univ (k : ℕ) :
    jetBasicOpen IM IN k (Set.univ : Set (JetSpace IM IN M N k)) = Set.univ := by
  ext f
  simp

/-- `Manifold.jetBasicOpen` commutes with binary intersection at a fixed jet order. -/
theorem jetBasicOpen_inter {k : ℕ} (O₁ O₂ : Set (JetSpace IM IN M N k)) :
    jetBasicOpen IM IN k (O₁ ∩ O₂) =
      jetBasicOpen IM IN k O₁ ∩ jetBasicOpen IM IN k O₂ := by
  ext f
  simp [forall_and]

/-- `Manifold.jetBasicOpen` is monotone in the target subset of `JetSpace`. -/
theorem jetBasicOpen_mono {k : ℕ} {O₁ O₂ : Set (JetSpace IM IN M N k)} (h : O₁ ⊆ O₂) :
    jetBasicOpen IM IN k O₁ ⊆ jetBasicOpen IM IN k O₂ :=
  fun _ hf x ↦ h (hf x)

/-- Pulling back a subset of $J^s(M, N)$ along the jet truncation map $\pi_s^r : J^r(M, N) \to
J^s(M, N)$ leaves the associated basic jet set in $C^\infty(M, N)$ unchanged. -/
theorem jetBasicOpen_eq_jetTrunc {r s : ℕ} (hrs : s ≤ r)
    (O : Set (JetSpace IM IN M N s)) :
    jetBasicOpen IM IN s O = jetBasicOpen IM IN r (jetTrunc hrs ⁻¹' O) := by
  ext f
  simp

end BasicOpen

/-! ### Strong Whitney $C^\infty$-topology, basis, evaluation, and weak comparison -/

section WhitneyCInfTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

/-- The strong (fine) Whitney $C^\infty$-topology on `C^∞⟮IM, M; IN, N⟯`, generated by the basic
jet open sets `jetBasicOpen IM IN k O` as `k` ranges over `ℕ` and `O` ranges over open subsets of
`JetSpace IM IN M N k`. Activate via `open scoped Manifold.WhitneyCInf`. -/
@[instance_reducible]
def whitneyCInfTopology : TopologicalSpace C^∞⟮IM, M; IN, N⟯ :=
  TopologicalSpace.generateFrom
    { s | ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)), IsOpen O ∧ s = jetBasicOpen IM IN k O }

/-- Defining formula for `Manifold.whitneyCInfTopology`. -/
theorem whitneyCInfTopology_def :
    whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N) =
      TopologicalSpace.generateFrom
        { s | ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)),
            IsOpen O ∧ s = jetBasicOpen IM IN k O } := by
  rfl

scoped[Manifold.WhitneyCInf] attribute [instance 1100] Manifold.whitneyCInfTopology

attribute [local instance] whitneyCInfTopology

/-- For every jet order `k` and every open set `O ⊆ JetSpace IM IN M N k`, the basic jet set
`jetBasicOpen IM IN k O` is open in the strong Whitney $C^\infty$-topology. -/
theorem isOpen_jetBasicOpen {k : ℕ} {O : Set (JetSpace IM IN M N k)} (hO : IsOpen O) :
    IsOpen (jetBasicOpen IM IN k O) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨k, O, hO, rfl⟩

section SmoothSource

variable [IsManifold IM ∞ M]

/-- The family of all basic jet open sets `jetBasicOpen IM IN k O` (`k : ℕ`, `IsOpen O`) forms a
topological basis for `whitneyCInfTopology`. -/
theorem isTopologicalBasis_whitneyCInf :
    TopologicalSpace.IsTopologicalBasis
      { s : Set C^∞⟮IM, M; IN, N⟯ |
        ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)), IsOpen O ∧ s = jetBasicOpen IM IN k O } where
  exists_subset_inter := by
    rintro s₁ ⟨k₁, O₁, hO₁, rfl⟩ s₂ ⟨k₂, O₂, hO₂, rfl⟩ f hf
    let r : ℕ := max k₁ k₂
    have h₁ : k₁ ≤ r := le_max_left k₁ k₂
    have h₂ : k₂ ≤ r := le_max_right k₁ k₂
    let O₃ : Set (JetSpace IM IN M N r) := jetTrunc h₁ ⁻¹' O₁ ∩ jetTrunc h₂ ⁻¹' O₂
    have hO₃ : IsOpen O₃ :=
      (hO₁.preimage (continuous_jetTrunc h₁)).inter (hO₂.preimage (continuous_jetTrunc h₂))
    have hEq : jetBasicOpen IM IN r O₃ =
        jetBasicOpen IM IN k₁ O₁ ∩ jetBasicOpen IM IN k₂ O₂ := by
      rw [jetBasicOpen_inter, ← jetBasicOpen_eq_jetTrunc h₁ O₁, ← jetBasicOpen_eq_jetTrunc h₂ O₂]
    refine ⟨jetBasicOpen IM IN r O₃, ⟨r, O₃, hO₃, rfl⟩, hEq.symm ▸ hf, hEq.subset⟩
  sUnion_eq := by
    refine Set.eq_univ_of_forall fun f ↦ ?_
    exact Set.mem_sUnion.mpr ⟨Set.univ, ⟨0, Set.univ, isOpen_univ, (jetBasicOpen_univ 0).symm⟩,
      Set.mem_univ f⟩
  eq_generateFrom := rfl

/-- Neighborhood characterization in the strong Whitney $C^\infty$-topology: `U ∈ 𝓝 f` if and only
if some basic jet open set `jetBasicOpen IM IN k O` (`IsOpen O`) satisfies
`f ∈ jetBasicOpen IM IN k O ⊆ U`. -/
theorem mem_nhds_whitneyCInf_iff {f : C^∞⟮IM, M; IN, N⟯} {U : Set C^∞⟮IM, M; IN, N⟯} :
    U ∈ 𝓝 f ↔
      ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)),
        IsOpen O ∧ f ∈ jetBasicOpen IM IN k O ∧ jetBasicOpen IM IN k O ⊆ U := by
  rw [isTopologicalBasis_whitneyCInf.mem_nhds_iff]
  constructor
  · rintro ⟨s, ⟨k, O, hO, rfl⟩, hfs, hsU⟩
    exact ⟨k, O, hO, hfs, hsU⟩
  · rintro ⟨k, O, hO, hfO, hOU⟩
    exact ⟨jetBasicOpen IM IN k O, ⟨k, O, hO, rfl⟩, hfO, hOU⟩

/-- Open-set characterization in the strong Whitney $C^\infty$-topology: `U` is open if and only if
every `f ∈ U` admits a basic jet open neighborhood `jetBasicOpen IM IN k O ⊆ U` with `IsOpen O`. -/
theorem isOpen_whitneyCInf_iff {U : Set C^∞⟮IM, M; IN, N⟯} :
    IsOpen U ↔
      ∀ f ∈ U, ∃ (k : ℕ) (O : Set (JetSpace IM IN M N k)),
        IsOpen O ∧ f ∈ jetBasicOpen IM IN k O ∧ jetBasicOpen IM IN k O ⊆ U := by
  simp only [isOpen_iff_mem_nhds, mem_nhds_whitneyCInf_iff]

/-- Pointwise evaluation `f ↦ f x` is continuous in the strong Whitney $C^\infty$-topology whenever
the source manifold `M` is `T1Space` (in particular whenever `M` is Hausdorff). -/
theorem continuous_eval_whitneyCInf [T1Space M] (x : M) :
    Continuous (fun f : C^∞⟮IM, M; IN, N⟯ ↦ f x) := by
  refine continuous_def.mpr fun U hU ↦ ?_
  let O : Set (JetSpace IM IN M N 0) :=
    jetSource ⁻¹' ({x}ᶜ : Set M) ∪ jetTarget ⁻¹' U
  have hO : IsOpen O :=
    (isClosed_singleton.isOpen_compl.preimage continuous_jetSource).union
      (hU.preimage continuous_jetTarget)
  have heq : (fun f : C^∞⟮IM, M; IN, N⟯ ↦ f x) ⁻¹' U = jetBasicOpen IM IN 0 O := by
    ext f
    simp only [Set.mem_preimage, mem_jetBasicOpen_iff, O, Set.mem_union, Set.mem_compl_iff,
      Set.mem_singleton_iff, jetSource_jetExt, jetTarget_jetExt]
    constructor
    · intro hfx y
      by_cases hy : y = x
      · exact Or.inr (hy ▸ hfx)
      · exact Or.inl hy
    · intro h
      rcases h x with hne | hfx
      · exact False.elim (hne rfl)
      · exact hfx
  rw [heq]
  exact isOpen_jetBasicOpen hO

/-- The strong Whitney $C^\infty$-topology on `C^∞⟮IM, M; IN, N⟯` is Hausdorff whenever `M` is
`T1Space` (in particular whenever `M` is Hausdorff). -/
theorem t2Space_whitneyCInf [T1Space M] :
    T2Space C^∞⟮IM, M; IN, N⟯ :=
  T2Space.of_injective_continuous DFunLike.coe_injective
    (continuous_pi fun x ↦ continuous_eval_whitneyCInf x)

scoped[Manifold.WhitneyCInf] attribute [instance] Manifold.t2Space_whitneyCInf

/-- The strong Whitney $C^\infty$-topology is finer than the manifold weak Whitney topology
`ContMDiffMap.manifoldWeakWhitneyTopology` whenever `M` is Hausdorff. -/
theorem whitneyCInfTopology_le_manifoldWeakWhitneyTopology [T2Space M] :
    whitneyCInfTopology (IM := IM) (IN := IN) (M := M) (N := N) ≤
      ContMDiffMap.manifoldWeakWhitneyTopology := by
  rw [← continuous_id_iff_le]
  refine ContMDiffMap.continuous_manifoldWeakWhitney_iff.mpr fun x y m _ K hK V hV ↦ ?_
  let e : OpenPartialHomeomorph M H := chartAt H x
  let e' : OpenPartialHomeomorph N G := chartAt G y
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas _
  have he' : e' ∈ IsManifold.maximalAtlas IN ∞ N := IsManifold.chart_mem_maximalAtlas _
  let K_M : Set M := (extChartAt IM x).symm '' ((↑) '' K)
  have hK_M_compact : IsCompact K_M :=
    (hK.image continuous_subtypeVal).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono (by
        rintro _ ⟨z, _, rfl⟩
        exact z.property))
  have hK_M_compl_open : IsOpen K_Mᶜ := hK_M_compact.isClosed.isOpen_compl
  let W : Set (JetCoordSpace E F m) :=
    (fun p : JetCoordSpace E F m ↦ p.2 ⟨m, Nat.lt_succ_self m⟩) ⁻¹' V
  have hW : IsOpen W :=
    hV.preimage ((continuous_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).comp continuous_snd)
  let O : Set (JetSpace IM IN M N m) :=
    jetSource ⁻¹' K_Mᶜ ∪ jetChartOpen (IM := IM) (IN := IN) he he' W
  have hO : IsOpen O :=
    (hK_M_compl_open.preimage continuous_jetSource).union (isOpen_jetChartOpen he he' hW)
  have heq : (id ⁻¹' ContMDiffMap.chartJetSet (I := IM) (J := IN) (n := ∞) x y m K V) =
      jetBasicOpen IM IN m O := by
    ext f
    simp only [Set.preimage_id_eq, id_eq, ContMDiffMap.mem_chartJetSet, mem_jetBasicOpen_iff]
    constructor
    · intro hf w
      by_cases hw : w ∈ K_M
      · obtain ⟨_, ⟨z, hzK, rfl⟩, rfl⟩ := hw
        refine Or.inr ((jetExt_mem_jetChartOpen_iff he he').mpr ⟨⟨?_, ?_⟩, ?_⟩)
        · exact (extChartAt_source IM x) ▸ (extChartAt IM x).map_target z.property
        · exact (extChartAt_source IN y) ▸ (hf z hzK).1
        · have hrinv : e.extend IM ((extChartAt IM x).symm z.val) = z.val :=
            (extChartAt IM x).right_inv z.property
          have hiter : iteratedFDeriv ℝ m
              (e'.extend IN ∘ f ∘ (e.extend IM).symm) (e.extend IM ((extChartAt IM x).symm z.val)) =
              iteratedFDerivWithin ℝ m
                (extChartAt IN y ∘ f ∘ (extChartAt IM x).symm) (extChartAt IM x).target z.val := by
            rw [hrinv]
            exact (iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x) z.property).symm
          simpa only [W, Set.mem_preimage, hiter] using (hf z hzK).2
      · exact Or.inl hw
    · intro hf z hzK
      have hz_mem : (extChartAt IM x).symm z.val ∈ K_M :=
        ⟨z.val, ⟨z, hzK, rfl⟩, rfl⟩
      rcases hf ((extChartAt IM x).symm z.val) with hnot | hchart
      · exact False.elim (hnot hz_mem)
      · obtain ⟨⟨_, hfy⟩, hWmem⟩ := (jetExt_mem_jetChartOpen_iff he he').mp hchart
        refine ⟨(extChartAt_source IN y).symm ▸ hfy, ?_⟩
        have hrinv : e.extend IM ((extChartAt IM x).symm z.val) = z.val :=
          (extChartAt IM x).right_inv z.property
        have hiter : iteratedFDerivWithin ℝ m
            (extChartAt IN y ∘ f ∘ (extChartAt IM x).symm) (extChartAt IM x).target z.val =
            iteratedFDeriv ℝ m (e'.extend IN ∘ f ∘ (e.extend IM).symm)
              (e.extend IM ((extChartAt IM x).symm z.val)) := by
          rw [hrinv]
          exact iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x) z.property
        simpa only [W, Set.mem_preimage, hiter] using hWmem
  rw [heq]
  exact isOpen_jetBasicOpen hO

end SmoothSource

end WhitneyCInfTopology

/-! ### Discreteness of the Whitney $C^\infty$-topology for discrete or $0$-dimensional targets -/

section DiscreteTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N]

/-- When the target manifold `N` has the discrete topology, the strong Whitney $C^\infty$-topology
on `C^∞⟮IM, M; IN, N⟯` is discrete. -/
theorem discreteTopology_whitneyCInf_of_discreteTopology_target [DiscreteTopology N] :
    @DiscreteTopology C^∞⟮IM, M; IN, N⟯ whitneyCInfTopology := by
  let _ : TopologicalSpace C^∞⟮IM, M; IN, N⟯ := whitneyCInfTopology
  refine discreteTopology_iff_isOpen_singleton.mpr fun f ↦ ?_
  let O : Set (JetSpace IM IN M N 0) :=
    (fun j : JetSpace IM IN M N 0 ↦ (jetTarget j, f (jetSource j))) ⁻¹' Set.diagonal N
  have hO : IsOpen O :=
    (isOpen_discrete (Set.diagonal N)).preimage
      (continuous_jetTarget.prodMk (f.contMDiff.continuous.comp continuous_jetSource))
  have heq : jetBasicOpen IM IN 0 O = {f} := by
    ext g
    simp only [mem_jetBasicOpen_iff, O, Set.mem_preimage, Set.mem_diagonal_iff,
      jetTarget_jetExt, jetSource_jetExt, Set.mem_singleton_iff, DFunLike.ext_iff]
  rw [← heq]
  exact isOpen_jetBasicOpen hO

/-- When the target manifold `N` is modeled on a `0`-dimensional vector space `F`, the strong
Whitney $C^\infty$-topology on `C^∞⟮IM, M; IN, N⟯` is discrete. -/
theorem discreteTopology_whitneyCInf_of_finrank_target_eq_zero [T2Space N]
    (hdim : Module.finrank ℝ F = 0) :
    @DiscreteTopology C^∞⟮IM, M; IN, N⟯ whitneyCInfTopology := by
  have : Subsingleton F := Module.finrank_zero_iff.mp hdim
  have : Subsingleton G := IN.injective.subsingleton
  have : DiscreteTopology N := ChartedSpace.discreteTopology G N
  exact discreteTopology_whitneyCInf_of_discreteTopology_target

end DiscreteTarget

/-! ### Proper smooth maps and openness of properness -/

section ProperSmoothMaps

section ProperDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (IM : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] (IN : ModelWithCorners ℝ F G)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N]

/-- The subtype of proper smooth maps from `M` to `N`. Under `open scoped Manifold.WhitneyCInf`,
this type inherits the subspace topology from `whitneyCInfTopology`. -/
abbrev ProperSmoothMap : Type _ :=
  { f : C^∞⟮IM, M; IN, N⟯ // IsProperMap f }

end ProperDefs

section ProperAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- Underlying smooth map of a proper smooth map. -/
@[expose]
def ProperSmoothMap.coe (f : ProperSmoothMap IM IN M N) : C^∞⟮IM, M; IN, N⟯ :=
  f.val

/-- Defining formula for `Manifold.ProperSmoothMap.coe`. -/
theorem ProperSmoothMap.coe_def (f : ProperSmoothMap IM IN M N) : f.coe = f.val := rfl

@[simp]
theorem ProperSmoothMap.coe_mk (f : C^∞⟮IM, M; IN, N⟯) (hf : IsProperMap f) :
    ProperSmoothMap.coe (⟨f, hf⟩ : ProperSmoothMap IM IN M N) = f := rfl

/-- The forgetful map `ProperSmoothMap.coe` is injective. -/
theorem ProperSmoothMap.coe_injective :
    Function.Injective (ProperSmoothMap.coe (IM := IM) (IN := IN) (M := M) (N := N)) :=
  Subtype.val_injective

/-- Every proper smooth map is proper as a function `M → N`. -/
theorem ProperSmoothMap.isProperMap (f : ProperSmoothMap IM IN M N) :
    IsProperMap (f.val : M → N) :=
  f.property

/-- Every smooth map from a compact manifold `M` into a Hausdorff manifold `N` is proper. -/
theorem isProperMap_of_compactSpace [CompactSpace M] [T2Space N] (f : C^∞⟮IM, M; IN, N⟯) :
    IsProperMap f :=
  f.contMDiff.continuous.isProperMap

end ProperAPI

section ProperTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IN : ModelWithCorners ℝ F G} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold IN ∞ N] [T2Space N]

attribute [local instance] whitneyCInfTopology

/-- When the source manifold `M` is compact, the space of proper smooth maps
`ProperSmoothMap IM IN M N` is canonically homeomorphic to `C^∞⟮IM, M; IN, N⟯` in the strong
Whitney $C^\infty$-topology. -/
def properSmoothMapHomeomorphOfCompact [CompactSpace M] :
    ProperSmoothMap IM IN M N ≃ₜ C^∞⟮IM, M; IN, N⟯ where
  toFun f := f.val
  invFun f := ⟨f, isProperMap_of_compactSpace f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

@[simp]
theorem properSmoothMapHomeomorphOfCompact_apply [CompactSpace M]
    (f : ProperSmoothMap IM IN M N) :
    properSmoothMapHomeomorphOfCompact f = f.val := by
  rfl

@[simp]
theorem properSmoothMapHomeomorphOfCompact_symm_apply [CompactSpace M]
    (f : C^∞⟮IM, M; IN, N⟯) :
    properSmoothMapHomeomorphOfCompact.symm f = ⟨f, isProperMap_of_compactSpace f⟩ := by
  rfl

/-- The set of proper smooth maps is open in `C^∞⟮IM, M; IN, N⟯` equipped with the strong Whitney
$C^\infty$-topology whenever `N` is $\sigma$-compact (in particular whenever `N` is second
countable). -/
theorem isOpen_setOf_isProperMap [IsManifold IM ∞ M] [SigmaCompactSpace N] :
    IsOpen { f : C^∞⟮IM, M; IN, N⟯ | IsProperMap f } := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IN
  rw [isOpen_whitneyCInf_iff]
  intro f hf
  obtain ⟨σ, hσ_prop, hσ_nonneg⟩ := TauCeti.exists_contMDiffMap_isProperMap_nonneg (M := N) IN
  let O : Set (JetSpace IM IN M N 0) :=
    (fun j : JetSpace IM IN M N 0 ↦ |σ (jetTarget j) - σ (f (jetSource j))|) ⁻¹' Set.Iio 1
  have hO : IsOpen O := by
    have h1 : Continuous (fun j : JetSpace IM IN M N 0 ↦ σ (jetTarget j)) :=
      σ.contMDiff.continuous.comp continuous_jetTarget
    have h2 : Continuous (fun j : JetSpace IM IN M N 0 ↦ σ (f (jetSource j))) :=
      σ.contMDiff.continuous.comp (f.contMDiff.continuous.comp continuous_jetSource)
    exact isOpen_Iio.preimage ((h1.sub h2).abs)
  refine ⟨0, O, hO, ?_, ?_⟩
  · intro x
    simp only [O, Set.mem_preimage, Set.mem_Iio, jetTarget_jetExt, jetSource_jetExt, sub_self,
      abs_zero, zero_lt_one]
  · intro g hg
    refine isProperMap_iff_isCompact_preimage.mpr ⟨g.contMDiff.continuous, fun K hK ↦ ?_⟩
    obtain ⟨C, hC⟩ := (hK.image σ.contMDiff.continuous).bddAbove
    have hcomp : IsCompact ((σ ∘ f) ⁻¹' Set.Icc (0 : ℝ) (C + 1)) :=
      (hσ_prop.comp hf).isCompact_preimage isCompact_Icc
    refine hcomp.of_isClosed_subset (hK.isClosed.preimage g.contMDiff.continuous) fun x hx ↦ ?_
    have hgx : σ (g x) ≤ C := hC ⟨g x, hx, rfl⟩
    have hdiff : |σ (g x) - σ (f x)| < 1 := by
      simpa only [O, Set.mem_preimage, Set.mem_Iio, jetTarget_jetExt, jetSource_jetExt] using hg x
    have hsub : σ (f x) - σ (g x) < 1 := by
      have h1 := (abs_lt.mp hdiff).1
      linarith
    exact ⟨hσ_nonneg (f x), by change σ (f x) ≤ C + 1; linarith⟩

end ProperTopology

end ProperSmoothMaps

/-! ### Smooth parameter families and compact-support containment -/

section SmoothFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G_N : Type*} [TopologicalSpace G_N] {IN : ModelWithCorners ℝ F G_N} [IN.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G_N N] [IsManifold IN ∞ N] [T2Space N]

attribute [local instance] whitneyCInfTopology

/-- If `G : A → C^∞⟮IM, M; IN, N⟯` is a jointly smooth family of smooth maps parametrized by a
smooth manifold `A`, then the `k`-jet extension `(a, x) ↦ jetExt IM IN k (G a) x` is jointly
continuous on `A × M`. -/
theorem continuous_jetExt_of_contMDiff_prod
    {E_A : Type*} [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    {H_A : Type*} [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A}
    {A : Type*} [TopologicalSpace A] [ChartedSpace H_A A] [IsManifold I_A ∞ A]
    {G : A → C^∞⟮IM, M; IN, N⟯}
    (hG : ContMDiff (I_A.prod IM) IN ∞ (fun p : A × M ↦ G p.1 p.2)) (k : ℕ) :
    Continuous (fun p : A × M ↦ jetExt IM IN k (G p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, x₀⟩
  let e : OpenPartialHomeomorph M H := chartAt H x₀
  let e' : OpenPartialHomeomorph N G_N := chartAt G_N (G a₀ x₀)
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas _
  have he' : e' ∈ IsManifold.maximalAtlas IN ∞ N := IsManifold.chart_mem_maximalAtlas _
  let U_dom : Set (A × M) := { p | p.2 ∈ e.source ∧ G p.1 p.2 ∈ e'.source }
  have hU_dom_open : IsOpen U_dom :=
    (e.open_source.preimage continuous_snd).inter (e'.open_source.preimage hG.continuous)
  have hp₀_mem : (a₀, x₀) ∈ U_dom := ⟨mem_chart_source H x₀, mem_chart_source G_N (G a₀ x₀)⟩
  let Φ : U_dom → A × (extChartAt IM x₀).target := fun p ↦
    (p.val.1, ⟨extChartAt IM x₀ p.val.2,
      (extChartAt IM x₀).map_source ((extChartAt_source IM x₀).symm ▸ p.property.1)⟩)
  have hΦ_cont : Continuous Φ := by
    refine (continuous_fst.comp continuous_subtypeVal).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    have hcont : ContinuousOn (extChartAt IM x₀) e.source :=
      (continuousOn_extChartAt x₀).mono (by rw [extChartAt_source])
    exact hcont.comp_continuous (continuous_snd.comp continuous_subtypeVal) fun p ↦ p.property.1
  let S : Set (A × (extChartAt IM x₀).target) :=
    { z | G z.1 ((extChartAt IM x₀).symm z.2.val) ∈ (extChartAt IN (G a₀ x₀)).source }
  have hΦ_maps : ∀ p : U_dom, Φ p ∈ S := fun p ↦ by
    have hx : p.val.2 ∈ (extChartAt IM x₀).source := (extChartAt_source IM x₀).symm ▸ p.property.1
    change G p.val.1 ((extChartAt IM x₀).symm (extChartAt IM x₀ p.val.2)) ∈
      (extChartAt IN (G a₀ x₀)).source
    rw [(extChartAt IM x₀).left_inv hx, extChartAt_source]
    exact p.property.2
  let liftJet : U_dom → jetChartDomain (IM := IM) (IN := IN) (r := k) e e' := fun p ↦
    ⟨jetExt IM IN k (G p.val.1) p.val.2, (jetExt_mem_jetChartDomain_iff).mpr p.property⟩
  have hcoord_cont : Continuous (jetChartCoord he he' ∘ liftJet) := by
    have hcoord_eq : (jetChartCoord he he' ∘ liftJet) = fun p : U_dom ↦
        ((Φ p).2.val, fun m : Fin (k + 1) ↦
          iteratedFDerivWithin ℝ m
            (fun b ↦ extChartAt IN (G a₀ x₀) (G (Φ p).1 ((extChartAt IM x₀).symm b)))
            (extChartAt IM x₀).target (Φ p).2.val) := by
      funext p
      rw [Function.comp_apply]
      dsimp only [liftJet]
      rw [jetChartCoord_jetExt he he']
      refine Prod.ext rfl ?_
      funext m
      exact (iteratedFDerivWithin_of_isOpen (m : ℕ) (isOpen_extChartAt_target x₀)
          (Φ p).2.property).symm
    rw [hcoord_eq]
    refine (continuous_subtypeVal.comp (continuous_snd.comp hΦ_cont)).prodMk ?_
    refine continuous_pi fun m ↦ ?_
    have hm_cont := hG.continuousOn_iteratedFDerivWithin_extChartAt x₀ (G a₀ x₀) (m : ℕ) (by simp)
    exact hm_cont.comp_continuous hΦ_cont hΦ_maps
  have hlift_cont : Continuous liftJet :=
    (isEmbedding_jetChartCoord he he').continuous_iff.mpr hcoord_cont
  have hU_contOn : ContinuousOn (fun p : A × M ↦ jetExt IM IN k (G p.1) p.2) U_dom :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hlift_cont)
  exact hU_contOn.continuousAt (hU_dom_open.mem_nhds hp₀_mem)

/-- Compact-support jet containment: if a jointly smooth parameter family
`G : A → C^∞⟮IM, M; IN, N⟯` agrees with `G a₀` outside a compact set `K ⊆ M` (with `M` Hausdorff)
and `G a₀ ∈ jetBasicOpen IM IN k O` for an open set `O ⊆ J^k(M, N)`, then
`G a ∈ jetBasicOpen IM IN k O` for all `a` in a neighborhood of `a₀`. -/
theorem exists_nhds_forall_mem_jetBasicOpen_of_eqOn_compl_compact [T2Space M]
    {E_A : Type*} [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    {H_A : Type*} [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A}
    {A : Type*} [TopologicalSpace A] [ChartedSpace H_A A] [IsManifold I_A ∞ A]
    {G : A → C^∞⟮IM, M; IN, N⟯}
    (hG : ContMDiff (I_A.prod IM) IN ∞ (fun p : A × M ↦ G p.1 p.2))
    {a₀ : A} {K : Set M} (hK : IsCompact K)
    (heq : ∀ a : A, Set.EqOn (G a) (G a₀) Kᶜ)
    {k : ℕ} {O : Set (JetSpace IM IN M N k)} (hO : IsOpen O)
    (ha₀ : G a₀ ∈ jetBasicOpen IM IN k O) :
    ∀ᶠ a in 𝓝 a₀, G a ∈ jetBasicOpen IM IN k O := by
  have hjet_cont : Continuous (fun p : A × M ↦ jetExt IM IN k (G p.1) p.2) :=
    continuous_jetExt_of_contMDiff_prod hG k
  have hpre_open : IsOpen ((fun p : A × M ↦ jetExt IM IN k (G p.1) p.2) ⁻¹' O) :=
    hO.preimage hjet_cont
  have hsub : ({a₀} : Set A) ×ˢ K ⊆ (fun p : A × M ↦ jetExt IM IN k (G p.1) p.2) ⁻¹' O := by
    rintro ⟨a, x⟩ ⟨ha, _⟩
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact ha₀ x
  obtain ⟨u, v, huo, _, ha₀u, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hpre_open hsub
  filter_upwards [huo.mem_nhds (ha₀u rfl)] with a ha
  intro x
  by_cases hx : x ∈ K
  · exact huv (Set.mk_mem_prod ha (hKv hx))
  · have hKc_nhds : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
    have hev : (G a : M → N) =ᶠ[𝓝 x] G a₀ := Filter.eventuallyEq_of_mem hKc_nhds (heq a)
    rw [jetExt_eq_of_eventuallyEq hev]
    exact ha₀ x

/-- Normed-space ball version of `exists_nhds_forall_mem_jetBasicOpen_of_eqOn_compl_compact`:
for a jointly smooth family `G : E_A → C^∞⟮IM, M; IN, N⟯` agreeing with `G a₀` outside a compact
set `K ⊆ M`, there exists `r > 0` such that `G a ∈ jetBasicOpen IM IN k O` for all
`a ∈ Metric.ball a₀ r`. -/
theorem exists_pos_forall_mem_jetBasicOpen_of_eqOn_compl_compact [T2Space M]
    {E_A : Type*} [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    {G : E_A → C^∞⟮IM, M; IN, N⟯}
    (hG : ContMDiff (𝓘(ℝ, E_A).prod IM) IN ∞ (fun p : E_A × M ↦ G p.1 p.2))
    {a₀ : E_A} {K : Set M} (hK : IsCompact K)
    (heq : ∀ a : E_A, Set.EqOn (G a) (G a₀) Kᶜ)
    {k : ℕ} {O : Set (JetSpace IM IN M N k)} (hO : IsOpen O)
    (ha₀ : G a₀ ∈ jetBasicOpen IM IN k O) :
    ∃ r > 0, ∀ a ∈ Metric.ball a₀ r, G a ∈ jetBasicOpen IM IN k O :=
  Metric.eventually_nhds_iff_ball.mp
    (exists_nhds_forall_mem_jetBasicOpen_of_eqOn_compl_compact hG hK heq hO ha₀)

/-- A jointly smooth parameter family `G : A → C^∞⟮IM, M; IN, N⟯` that agrees with `G a₀` outside
a compact set `K ⊆ M` is continuous at `a₀` in the strong Whitney $C^\infty$-topology. -/
theorem continuousAt_whitneyCInf_of_eqOn_compl_compact [T2Space M]
    {E_A : Type*} [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    {H_A : Type*} [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A}
    {A : Type*} [TopologicalSpace A] [ChartedSpace H_A A] [IsManifold I_A ∞ A]
    {G : A → C^∞⟮IM, M; IN, N⟯}
    (hG : ContMDiff (I_A.prod IM) IN ∞ (fun p : A × M ↦ G p.1 p.2))
    {a₀ : A} {K : Set M} (hK : IsCompact K)
    (heq : ∀ a : A, Set.EqOn (G a) (G a₀) Kᶜ) :
    ContinuousAt G a₀ := by
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  obtain ⟨k, O, hO, ha₀O, hOU⟩ := mem_nhds_whitneyCInf_iff.mp hU
  filter_upwards [exists_nhds_forall_mem_jetBasicOpen_of_eqOn_compl_compact hG hK heq hO ha₀O]
    with a ha
  exact hOU ha

/-- When the source manifold `M` is compact and Hausdorff, every jointly smooth family
`G : A → C^∞⟮IM, M; IN, N⟯` is continuous into the strong Whitney $C^\infty$-topology. -/
theorem continuous_whitneyCInf_of_contMDiff_prod [T2Space M] [CompactSpace M]
    {E_A : Type*} [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
    {H_A : Type*} [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A}
    {A : Type*} [TopologicalSpace A] [ChartedSpace H_A A] [IsManifold I_A ∞ A]
    {G : A → C^∞⟮IM, M; IN, N⟯}
    (hG : ContMDiff (I_A.prod IM) IN ∞ (fun p : A × M ↦ G p.1 p.2)) :
    Continuous G :=
  continuous_iff_continuousAt.mpr fun a₀ ↦
    continuousAt_whitneyCInf_of_eqOn_compl_compact hG isCompact_univ fun _ ↦ by
      simp [Set.compl_univ]

end SmoothFamilies

/-! ### Concrete `[Nontrivial]` witnesses on `ℝ → ℝ` -/

section Witnesses

/-- Positive properness witness: the identity smooth map `ℝ → ℝ` is proper. -/
theorem isProperMap_contMDiffMap_id_real :
    IsProperMap (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) :=
  isProperMap_id

/-- Negative properness witness: no constant smooth map `ℝ → ℝ` is proper. -/
theorem not_isProperMap_contMDiffMap_const_real (c : ℝ) :
    ¬ IsProperMap (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  intro h
  have hcomp : CompactSpace ℝ := (isProperMap_const_iff c).mp h
  exact not_compactSpace_iff.mpr (by infer_instance : NoncompactSpace ℝ) hcomp

/-- Non-triviality witness: there is an open `0`-jet set `O ⊆ J^0(ℝ, ℝ)` whose basic Whitney
open set `jetBasicOpen 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 O` contains `ContMDiffMap.id` and omits `0`. -/
theorem exists_jetBasicOpen_sep_id_zero_real :
    ∃ O : Set (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 0),
      IsOpen O ∧
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) ∈
          jetBasicOpen 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 O ∧
        (0 : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) ∉
          jetBasicOpen 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 O := by
  let O : Set (JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 0) :=
    (fun j : JetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ 0 ↦ |jetTarget j - jetSource j|) ⁻¹' Set.Iio 1
  have hO : IsOpen O := isOpen_Iio.preimage ((continuous_jetTarget.sub continuous_jetSource).abs)
  refine ⟨O, hO, ?_, ?_⟩
  · intro x
    simp only [O, Set.mem_preimage, Set.mem_Iio, jetTarget_jetExt, jetSource_jetExt]
    change |x - x| < 1
    simp
  · intro h0
    have h1 := h0 (1 : ℝ)
    simp only [O, Set.mem_preimage, Set.mem_Iio, jetTarget_jetExt, jetSource_jetExt] at h1
    change |(0 : ℝ) - 1| < 1 at h1
    norm_num at h1

end Witnesses

end Manifold
