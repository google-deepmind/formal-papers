module

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen
public import PaperLib.Topology.Sets.IdealTopology.ThetaOpen
public import PaperLib.Topology.Separation.MysiorPlane
public import PaperLib.Topology.Sets.CechClosure

import PaperLib.Topology.GeneralizedOpen.DeltaPreopen

/-!
# Stone's Semiregularization Topology $\tau_\delta$

This module develops Stone's semiregularization topology $\tau_\delta$
(`TopologicalSpace.deltaTopology`) on an arbitrary topological space $(X, \tau)$, together with
Veličko neighborhood characterizations, comparisons with Veličko's $\theta$-open topology
$\tau_\theta$, preservation of regular open and regular closed subsets, idempotence, and strict
separation witnesses:

1. **Hierarchy and Veličko characterizations**: $\theta$-open $\implies \delta$-open $\implies$
   open (and dually for closed sets), continuous open preimage invariance of $\delta$-open sets
   (`TopologicalSpace.IsDeltaOpen.preimage`), Veličko's open-neighborhood characterization of
   $\delta\text{-}\mathrm{int}(A)$ (`TopologicalSpace.mem_deltaInterior_iff_exists_isOpen`), and
   coincidence $\delta\text{-}\mathrm{cl}(U) = \overline{U}$ for open $U$ and
   $\delta\text{-}\mathrm{int}(F) = \mathrm{int}(F)$ for closed $F$.
2. **Stone's semiregularization topology (`deltaTopology`)**: `TopologicalSpace.deltaTopology`
   induced via `TopologicalSpace.cechClosureTopology` by `TopologicalSpace.deltaClosure`, the
   refinement chain $t \le \tau_\delta \le \tau_\theta$, the regular-open basis theorem
   (`TopologicalSpace.isTopologicalBasis_isRegularOpen_deltaTopology`), invariance of regular open
   and regular closed subsets (`TopologicalSpace.isRegularOpen_deltaTopology_iff`,
   `TopologicalSpace.isRegularClosed_deltaTopology_iff`), semiregularity of `(X, deltaTopology)`
   (`TopologicalSpace.isSemiregularSpace_deltaTopology`), and the fixed-point characterization
   `IsSemiregularSpace X ↔ deltaTopology = t` (`TopologicalSpace.deltaTopology_idem`).
3. **Separation witnesses**: Smirnov's $K$-topology witness
   (`realKTopology < @deltaTopology ℝ realKTopology` with both `deltaTopology` and `thetaTopology`
   equal to the Euclidean topology on $\mathbb{R}$), the countable semiregular three-ray witness
   (`deltaTopology = threeRayTopology < thetaTopology`), and their product witnessing simultaneous
   strictness $t < \tau_\delta < \tau_\theta$
   (`TopologicalSpace.exists_strict_chain_deltaTopology_thetaTopology`).

## Main declarations

- `TopologicalSpace.IsThetaOpen.isDeltaOpen`, `TopologicalSpace.IsThetaClosed.isDeltaClosed`,
  `TopologicalSpace.IsDeltaOpen.preimage`: $\theta$-hierarchy and continuous open preimages.
- `TopologicalSpace.deltaClosure_eq_closure_of_isOpen`,
  `TopologicalSpace.deltaClosure_subset_thetaClosure`,
  `TopologicalSpace.mem_deltaInterior_iff_exists_isOpen`,
  `TopologicalSpace.deltaInterior_eq_interior_of_isClosed`,
  `TopologicalSpace.deltaInterior_closure`,
  `TopologicalSpace.thetaInterior_subset_deltaInterior`: Veličko characterizations and comparisons.
- `TopologicalSpace.isKuratowskiClosureOp_deltaClosure`, `TopologicalSpace.deltaTopology`,
  `TopologicalSpace.deltaTopology_def`, `TopologicalSpace.isOpen_deltaTopology_iff`,
  `TopologicalSpace.isClosed_deltaTopology_iff`, `TopologicalSpace.closure_deltaTopology_eq`,
  `TopologicalSpace.interior_deltaTopology_eq`, `TopologicalSpace.le_deltaTopology`,
  `TopologicalSpace.deltaTopology_le_thetaTopology`,
  `TopologicalSpace.isTopologicalBasis_isRegularOpen_deltaTopology`,
  `TopologicalSpace.closure_deltaTopology_eq_closure_of_isOpen`,
  `TopologicalSpace.interior_deltaTopology_eq_interior_of_isClosed`,
  `TopologicalSpace.isRegularOpen_deltaTopology_iff`,
  `TopologicalSpace.isRegularClosed_deltaTopology_iff`,
  `TopologicalSpace.isSemiregularSpace_deltaTopology`,
  `TopologicalSpace.isSemiregularSpace_iff_deltaTopology_eq_self`,
  `TopologicalSpace.deltaTopology_eq_self`, `TopologicalSpace.deltaTopology_idem`,
  `TopologicalSpace.deltaTopology_eq_self_of_regularSpace`: Stone's semiregularization topology.
- `TopologicalSpace.realKTopology_lt_deltaTopology`,
  `TopologicalSpace.deltaTopology_realKTopology_eq`,
  `TopologicalSpace.thetaTopology_realKTopology_eq`,
  `TopologicalSpace.deltaTopology_threeRayTopology_eq`,
  `TopologicalSpace.deltaTopology_lt_thetaTopology_threeRay`,
  `TopologicalSpace.exists_strict_chain_deltaTopology_thetaTopology`: separation witnesses.

## References

* Murad Özkoç, Büşra Köstel, *On the Topology $\tau_R^{\diamond}$ of Primal Topological Spaces*,
  arXiv:2402.08572 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set PaperLib.TopologicalSpace

section HierarchyAndVelicko

variable {X : Type*} [TopologicalSpace X]

/-- Every $\theta$-open subset of a topological space is $\delta$-open. -/
theorem IsThetaOpen.isDeltaOpen {U : Set X} (hU : IsThetaOpen U) : IsDeltaOpen U := by
  intro x hx
  obtain ⟨V, hVo, hxV, hVcl⟩ := isThetaOpen_iff.mp hU x hx
  exact ⟨interior (closure V), isRegularOpen_interior_closure V,
    hVo.subset_interior_closure hxV, interior_subset.trans hVcl⟩

/-- Every $\theta$-closed subset of a topological space is $\delta$-closed. -/
theorem IsThetaClosed.isDeltaClosed {F : Set X} (hF : IsThetaClosed F) : IsDeltaClosed F :=
  isDeltaClosed_iff.mpr (IsThetaOpen.isDeltaOpen (isThetaClosed_iff.mp hF))

/-- For every open subset $U \subseteq X$, $\delta\text{-}\mathrm{cl}(U) = \overline{U}$. -/
theorem deltaClosure_eq_closure_of_isOpen {U : Set X} (hU : IsOpen U) :
    deltaClosure U = closure U :=
  Subset.antisymm (sInter_subset_of_mem ⟨isRegularClosed_closure_of_isOpen hU, subset_closure⟩)
    closure_subset_deltaClosure

/-- For every subset $A \subseteq X$, $\delta\text{-}\mathrm{cl}(A) \subseteq
\mathrm{Cl}_\theta(A)$. -/
theorem deltaClosure_subset_thetaClosure {A : Set X} :
    deltaClosure A ⊆ thetaClosure A := by
  intro x hx
  rw [mem_thetaClosure_iff]
  intro U hU hxU
  have hne := mem_deltaClosure_iff_forall_isOpen.mp hx U hU hxU
  rw [inter_comm] at hne
  exact hne.mono (inter_subset_inter_left A interior_subset)

/-- Veličko's open-neighborhood characterization of $\delta\text{-}\mathrm{int}(A)$: a point
$x \in X$ lies in $\delta\text{-}\mathrm{int}(A)$ if and only if there exists an open neighborhood
$U$ of $x$ with $\mathrm{int}(\overline{U}) \subseteq A$. -/
theorem mem_deltaInterior_iff_exists_isOpen {x : X} {A : Set X} :
    x ∈ deltaInterior A ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ interior (closure U) ⊆ A := by
  rw [mem_deltaInterior_iff_exists_isRegularOpen]
  refine ⟨fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, hU.isOpen, hxU, hU.interior_closure.symm ▸ hUA⟩, ?_⟩
  rintro ⟨U, hUo, hxU, hUA⟩
  exact ⟨interior (closure U), isRegularOpen_interior_closure U,
    hUo.subset_interior_closure hxU, hUA⟩

/-- For every closed subset $F \subseteq X$, $\delta\text{-}\mathrm{int}(F) = \mathrm{int}(F)$. -/
theorem deltaInterior_eq_interior_of_isClosed {F : Set X} (hF : IsClosed F) :
    deltaInterior F = interior F := by
  rw [← compl_inj_iff, compl_deltaInterior, deltaClosure_eq_closure_of_isOpen hF.isOpen_compl,
    closure_compl]

/-- For every subset $A \subseteq X$,
$\delta\text{-}\mathrm{int}(\overline{A}) = \mathrm{int}(\overline{A})$. -/
theorem deltaInterior_closure (A : Set X) :
    deltaInterior (closure A) = interior (closure A) :=
  deltaInterior_eq_interior_of_isClosed isClosed_closure

/-- For every subset $A \subseteq X$,
$\mathrm{Int}_\theta(A) \subseteq \delta\text{-}\mathrm{int}(A)$. -/
theorem thetaInterior_subset_deltaInterior {A : Set X} :
    thetaInterior A ⊆ deltaInterior A := by
  intro x hx
  rcases mem_velickoThetaInterior_iff.mp (thetaInterior_subset_velickoThetaInterior A hx) with
    ⟨V, hV, hxV, hVA⟩
  exact mem_deltaInterior_iff_exists_isOpen.mpr ⟨V, hV, hxV, interior_subset.trans hVA⟩

end HierarchyAndVelicko

section Preimage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Preimages of $\delta$-open subsets under continuous open maps are $\delta$-open. -/
theorem IsDeltaOpen.preimage {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    {U : Set Y} (hU : IsDeltaOpen U) : IsDeltaOpen (f ⁻¹' U) := by
  intro x hxU
  obtain ⟨V, hV, hfxV, hVU⟩ := hU (f x) hxU
  exact ⟨f ⁻¹' V, hV.preimage hf_open hf_cont, hfxV, preimage_mono hVU⟩

end Preimage

section Semiregularization

variable {X : Type*} [t : TopologicalSpace X]

/-- In any topological space, `deltaClosure` satisfies Kuratowski's closure axioms. -/
theorem isKuratowskiClosureOp_deltaClosure :
    IsKuratowskiClosureOp (deltaClosure : Set X → Set X) :=
  isKuratowskiClosureOp_iff.mpr
    ⟨isCechClosureOp_iff.mpr
      ⟨deltaClosure_empty, fun _ ↦ subset_deltaClosure, fun _ _ ↦ deltaClosure_union⟩,
      fun _ ↦ deltaClosure_idem⟩

/-- The **semiregularization topology** (or **$\delta$-open topology**) $\tau_\delta$ on $X$,
induced via `TopologicalSpace.cechClosureTopology` by the Kuratowski closure operator
`deltaClosure`. -/
@[instance_reducible]
def deltaTopology : TopologicalSpace X :=
  cechClosureTopology deltaClosure isKuratowskiClosureOp_deltaClosure.isCechClosureOp

/-- Definitional equality unfolding `TopologicalSpace.deltaTopology`. -/
lemma deltaTopology_def :
    deltaTopology =
      cechClosureTopology (X := X) deltaClosure
        isKuratowskiClosureOp_deltaClosure.isCechClosureOp :=
  rfl

/-- A subset $U \subseteq X$ is open in `deltaTopology` if and only if $U$ is $\delta$-open. -/
@[grind =]
theorem isOpen_deltaTopology_iff {U : Set X} :
    @IsOpen X deltaTopology U ↔ IsDeltaOpen U := by
  rw [deltaTopology_def, isOpen_cechClosureTopology_iff, deltaClosure_eq_self_iff,
    isDeltaClosed_compl_iff]

/-- A subset $F \subseteq X$ is closed in `deltaTopology` if and only if $F$ is $\delta$-closed. -/
@[grind =]
theorem isClosed_deltaTopology_iff {F : Set X} :
    @IsClosed X deltaTopology F ↔ IsDeltaClosed F := by
  rw [deltaTopology_def, isClosed_cechClosureTopology_iff, deltaClosure_eq_self_iff]

/-- Topological closure in `deltaTopology` equals `deltaClosure`. -/
theorem closure_deltaTopology_eq (A : Set X) :
    @closure X deltaTopology A = deltaClosure A :=
  closure_cechClosureTopology_eq isKuratowskiClosureOp_deltaClosure A

/-- Topological interior in `deltaTopology` equals `deltaInterior`. -/
theorem interior_deltaTopology_eq (A : Set X) :
    @interior X deltaTopology A = deltaInterior A := by
  rw [← compl_inj_iff, ← @closure_compl X deltaTopology A, closure_deltaTopology_eq,
    compl_deltaInterior]

/-- The semiregularization $\tau_\delta$ is coarser than $\tau$ (`t ≤ deltaTopology`, i.e., every
$\delta$-open set is $\tau$-open). -/
theorem le_deltaTopology : t ≤ deltaTopology :=
  fun _ hU ↦ (isOpen_deltaTopology_iff.mp hU).isOpen

/-- The $\theta$-open topology is coarser than the semiregularization (`deltaTopology ≤
thetaTopology X`, i.e., $\tau_\theta \subseteq \tau_\delta$). -/
theorem deltaTopology_le_thetaTopology : deltaTopology ≤ thetaTopology X :=
  fun _ hU ↦ isOpen_deltaTopology_iff.mpr (IsThetaOpen.isDeltaOpen (isOpen_thetaTopology_iff.mp hU))

/-- The regular open subsets of $(X, \tau)$ form a topological basis for `deltaTopology`. -/
theorem isTopologicalBasis_isRegularOpen_deltaTopology :
    @IsTopologicalBasis X deltaTopology {U : Set X | IsRegularOpen U} :=
  @isTopologicalBasis_of_isOpen_of_nhds X deltaTopology {U : Set X | IsRegularOpen U}
    (fun _ hU ↦ isOpen_deltaTopology_iff.mpr hU.isDeltaOpen)
    (fun x _ hxU hU ↦ (isOpen_deltaTopology_iff.mp hU) x hxU)

/-- For every $\tau$-open subset $U \subseteq X$, closure in `deltaTopology` coincides with closure
in $\tau$. -/
theorem closure_deltaTopology_eq_closure_of_isOpen {U : Set X} (hU : IsOpen U) :
    @closure X deltaTopology U = closure U :=
  (closure_deltaTopology_eq U).trans (deltaClosure_eq_closure_of_isOpen hU)

/-- For every $\tau$-closed subset $F \subseteq X$, interior in `deltaTopology` coincides with
interior in $\tau$. -/
theorem interior_deltaTopology_eq_interior_of_isClosed {F : Set X} (hF : IsClosed F) :
    @interior X deltaTopology F = interior F :=
  (interior_deltaTopology_eq F).trans (deltaInterior_eq_interior_of_isClosed hF)

/-- A subset $U \subseteq X$ is regular open in `deltaTopology` if and only if $U$ is regular open
in $\tau$. -/
theorem isRegularOpen_deltaTopology_iff {U : Set X} :
    @IsRegularOpen X deltaTopology U ↔ IsRegularOpen U := by
  constructor
  · intro hU
    have hUo : IsOpen U :=
      (isOpen_deltaTopology_iff.mp (@IsRegularOpen.isOpen X deltaTopology U hU)).isOpen
    have heq := (@isRegularOpen_iff X deltaTopology U).mp hU
    rw [closure_deltaTopology_eq_closure_of_isOpen hUo, interior_deltaTopology_eq,
      deltaInterior_closure] at heq
    exact isRegularOpen_iff.mpr heq
  · intro hU
    rw [@isRegularOpen_iff X deltaTopology U, closure_deltaTopology_eq_closure_of_isOpen hU.isOpen,
      interior_deltaTopology_eq, deltaInterior_closure]
    exact hU.interior_closure

/-- A subset $F \subseteq X$ is regular closed in `deltaTopology` if and only if $F$ is regular
closed in $\tau$. -/
theorem isRegularClosed_deltaTopology_iff {F : Set X} :
    @IsRegularClosed X deltaTopology F ↔ IsRegularClosed F := by
  rw [← @isRegularOpen_compl_iff_isRegularClosed X deltaTopology F,
    isRegularOpen_deltaTopology_iff, isRegularOpen_compl_iff_isRegularClosed]

/-- For every topological space $(X, \tau)$, its semiregularization `(X, deltaTopology)` is a
semiregular space. -/
theorem isSemiregularSpace_deltaTopology : @IsSemiregularSpace X deltaTopology := by
  rw [@isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen X deltaTopology]
  have hset : {U : Set X | @IsRegularOpen X deltaTopology U} = {U : Set X | IsRegularOpen U} :=
    Set.ext fun _ ↦ isRegularOpen_deltaTopology_iff
  rw [hset]
  exact isTopologicalBasis_isRegularOpen_deltaTopology

/-- A topological space $(X, \tau)$ is semiregular if and only if its semiregularization
`deltaTopology` equals $\tau$. -/
theorem isSemiregularSpace_iff_deltaTopology_eq_self :
    IsSemiregularSpace X ↔ deltaTopology = t := by
  refine ⟨fun _ ↦ le_antisymm ?_ le_deltaTopology,
    fun heq ↦ heq ▸ isSemiregularSpace_deltaTopology⟩
  intro O hO
  exact isOpen_deltaTopology_iff.mpr (IsSemiregularSpace.isDeltaOpen_iff_isOpen.mpr hO)

/-- In a semiregular topological space, `deltaTopology` coincides with the original topology. -/
theorem deltaTopology_eq_self [IsSemiregularSpace X] : deltaTopology = t :=
  isSemiregularSpace_iff_deltaTopology_eq_self.mp ‹_›

/-- Semiregularization is idempotent: `(@deltaTopology X deltaTopology) = deltaTopology`. -/
@[simp]
theorem deltaTopology_idem : @deltaTopology X deltaTopology = deltaTopology :=
  @deltaTopology_eq_self X deltaTopology isSemiregularSpace_deltaTopology

/-- In a regular topological space, `deltaTopology` coincides with the original topology. -/
theorem deltaTopology_eq_self_of_regularSpace [RegularSpace X] : deltaTopology = t :=
  deltaTopology_eq_self

end Semiregularization

section Witnesses

open Filter Topology

private def homeomorphWithTopology {X : Type*} (t : TopologicalSpace X) :
    @Homeomorph X (WithTopology X t) t inferInstance :=
  @Homeomorph.mk X (WithTopology X t) t inferInstance
    { toFun := WithTopology.toTopology t
      invFun := WithTopology.ofTopology
      left_inv := WithTopology.ofTopology_toTopology t
      right_inv := WithTopology.toTopology_ofTopology t }
    (WithTopology.continuous_toTopology t)
    (WithTopology.continuous_ofTopology t)

/-- On Smirnov's $K$-topology `realKTopology`, the semiregularization `@deltaTopology ℝ
realKTopology` is strictly coarser than `realKTopology`. -/
theorem realKTopology_lt_deltaTopology :
    realKTopology < @deltaTopology ℝ realKTopology := by
  refine lt_of_le_of_ne (@le_deltaTopology ℝ realKTopology) fun heq ↦ ?_
  have hsr : @IsSemiregularSpace ℝ realKTopology :=
    (@isSemiregularSpace_iff_deltaTopology_eq_self ℝ realKTopology).mpr heq.symm
  exact not_isSemiregularSpace_realK
    ((@Homeomorph.isSemiregularSpace_iff ℝ (WithTopology ℝ realKTopology) realKTopology
      inferInstance (homeomorphWithTopology realKTopology)).mp hsr)

private lemma realKTopology_le_euclidean :
    realKTopology ≤ (inferInstance : TopologicalSpace ℝ) :=
  fun U hU ↦ isOpen_realKTopology_iff.mpr ⟨U, ∅, hU, isOpen_empty, by simp⟩

private lemma thetaTopology_realKTopology_le_euclidean :
    @thetaTopology ℝ realKTopology ≤ (inferInstance : TopologicalSpace ℝ) := by
  intro U hU
  rw [@isOpen_thetaTopology_iff ℝ realKTopology U, @isThetaOpen_iff ℝ realKTopology U]
  have hU_theta : IsThetaOpen U := by
    rw [← isOpen_thetaTopology_iff, thetaTopology_eq_self ℝ]
    exact hU
  intro x hxU
  rcases isThetaOpen_iff.mp hU_theta x hxU with ⟨V, hV_open, hxV, hV_cl⟩
  exact ⟨V, realKTopology_le_euclidean V hV_open, hxV,
    (@closure.mono ℝ realKTopology inferInstance V realKTopology_le_euclidean).trans hV_cl⟩

private lemma exists_ball_notMem_realKSeq (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Metric.ball (((m : ℝ) + 1)⁻¹) ε, z ∉ realKSeq := by
  cases m with
  | zero =>
    refine ⟨(1 : ℝ) + ε / 2, ?_, ?_⟩
    · rw [Metric.mem_ball, Nat.cast_zero, zero_add, inv_one, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hε)]
      linarith
    · intro hz
      rcases mem_realKSeq.mp hz with ⟨j, hj⟩
      have hj_le : ((j : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
  | succ k =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hgap : 0 < ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ hk1 (by linarith))
    let δ : ℝ := min (ε / 2) ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hgap)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ_lt_gap : δ < ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ :=
      (min_le_right _ _).trans_lt (half_lt_self hgap)
    have heq_base : (((k.succ : ℕ) : ℝ) + 1)⁻¹ = ((k : ℝ) + 2)⁻¹ := by
      push_cast
      ring_nf
    refine ⟨((k : ℝ) + 2)⁻¹ + δ, ?_, ?_⟩
    · rw [heq_base, Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt_ε
    · intro hz
      rcases mem_realKSeq.mp hz with ⟨j, hj⟩
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hlt_low : ((k : ℝ) + 2)⁻¹ < ((j : ℝ) + 1)⁻¹ := by linarith
      have hlt_high : ((j : ℝ) + 1)⁻¹ < ((k : ℝ) + 1)⁻¹ := by linarith
      have hj1 : j + 1 < k + 2 := by exact_mod_cast (inv_lt_inv₀ hk2 hj_pos).mp hlt_low
      have hj2 : k + 1 < j + 1 := by exact_mod_cast (inv_lt_inv₀ hj_pos hk1).mp hlt_high
      omega

private lemma isOpen_euclidean_of_isRegularOpen_realKTopology {W : Set ℝ}
    (hW : @IsRegularOpen ℝ realKTopology W) : IsOpen W := by
  rcases isOpen_realKTopology_iff.mp (@IsRegularOpen.isOpen ℝ realKTopology W hW) with
    ⟨U₀, V₀, hU₀, hV₀, rfl⟩
  suffices hEq : U₀ ∪ (V₀ \ realKSeq) = U₀ ∪ V₀ by
    rw [hEq]
    exact hU₀.union hV₀
  refine Subset.antisymm (Set.union_subset_union_right U₀ Set.sdiff_subset) ?_
  have hcl : U₀ ∪ V₀ ⊆ @closure ℝ realKTopology (U₀ ∪ (V₀ \ realKSeq)) := by
    intro y hy
    by_cases hyK : y ∈ realKSeq
    · rw [@mem_closure_iff ℝ realKTopology]
      intro M hM hyM
      rcases isOpen_realKTopology_iff.mp hM with ⟨U₁, V₁, hU₁, _, rfl⟩
      have hyU₁ : y ∈ U₁ := hyM.resolve_right fun hnot ↦ hnot.2 hyK
      rcases Metric.mem_nhds_iff.mp ((hU₁.inter (hU₀.union hV₀)).mem_nhds ⟨hyU₁, hy⟩) with
        ⟨ε, hε, hball⟩
      rcases mem_realKSeq.mp hyK with ⟨m, rfl⟩
      rcases exists_ball_notMem_realKSeq m hε with ⟨z, hz_ball, hz_notK⟩
      rcases hball hz_ball with ⟨hzU₁, hzUV⟩
      exact ⟨z, Or.inl hzU₁, hzUV.imp_right fun hzV₀ ↦ ⟨hzV₀, hz_notK⟩⟩
    · exact @subset_closure ℝ realKTopology (U₀ ∪ (V₀ \ realKSeq)) y
        (hy.imp_right fun hyV₀ ↦ ⟨hyV₀, hyK⟩)
  have hint : U₀ ∪ V₀ ⊆ @interior ℝ realKTopology
      (@closure ℝ realKTopology (U₀ ∪ (V₀ \ realKSeq))) :=
    @interior_maximal ℝ realKTopology _ _ hcl (realKTopology_le_euclidean _ (hU₀.union hV₀))
  rwa [(@isRegularOpen_iff ℝ realKTopology _).mp hW] at hint

/-- The semiregularization of Smirnov's $K$-topology `realKTopology` on $\mathbb{R}$ is the
standard Euclidean topology on $\mathbb{R}$. -/
theorem deltaTopology_realKTopology_eq :
    @deltaTopology ℝ realKTopology = (inferInstance : TopologicalSpace ℝ) := by
  refine le_antisymm
    ((@deltaTopology_le_thetaTopology ℝ realKTopology).trans
      thetaTopology_realKTopology_le_euclidean)
    ?_
  intro W hW
  rw [@isOpen_deltaTopology_iff ℝ realKTopology W, @isDeltaOpen_iff ℝ realKTopology W] at hW
  rw [isOpen_iff_forall_mem_open]
  intro x hxW
  rcases hW x hxW with ⟨V, hV_reg, hxV, hVW⟩
  exact ⟨V, hVW, isOpen_euclidean_of_isRegularOpen_realKTopology hV_reg, hxV⟩

/-- On Smirnov's $K$-topology `realKTopology`, the $\theta$-open topology `@thetaTopology ℝ
realKTopology` also coincides with the standard Euclidean topology on $\mathbb{R}$. -/
theorem thetaTopology_realKTopology_eq :
    @thetaTopology ℝ realKTopology = (inferInstance : TopologicalSpace ℝ) :=
  le_antisymm thetaTopology_realKTopology_le_euclidean
    (deltaTopology_realKTopology_eq ▸ @deltaTopology_le_thetaTopology ℝ realKTopology)

/-- On the countable semiregular three-ray space `threeRayTopology`, the semiregularization
coincides with `threeRayTopology`. -/
theorem deltaTopology_threeRayTopology_eq :
    @deltaTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology = threeRayTopology := by
  have hsr : @IsSemiregularSpace ((ℕ × Fin 3) ⊕ Bool) threeRayTopology :=
    (@Homeomorph.isSemiregularSpace_iff ((ℕ × Fin 3) ⊕ Bool)
      (WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) threeRayTopology inferInstance
      (homeomorphWithTopology threeRayTopology)).mpr isSemiregularSpace_threeRay
  exact @deltaTopology_eq_self ((ℕ × Fin 3) ⊕ Bool) threeRayTopology hsr

private lemma isOpen_compl_inr_true_threeRay :
    @IsOpen ((ℕ × Fin 3) ⊕ Bool) threeRayTopology ({Sum.inr true}ᶜ) := by
  rw [isOpen_threeRayTopology_iff]
  refine ⟨fun _ ↦ ⟨0, fun n _ ↦ ⟨by simp, by simp⟩⟩, fun h ↦ False.elim (h rfl)⟩

private lemma not_isThetaOpen_compl_inr_true_threeRay :
    ¬ @IsThetaOpen ((ℕ × Fin 3) ⊕ Bool) threeRayTopology ({Sum.inr true}ᶜ) := by
  rw [@isThetaOpen_iff ((ℕ × Fin 3) ⊕ Bool) threeRayTopology]
  intro h
  rcases h (Sum.inr false) (by decide) with ⟨V, hV_open, hxV, hV_cl⟩
  rcases (isOpen_threeRayTopology_iff.mp hV_open).1 hxV with ⟨N₁, hN₁⟩
  have hcl_open : @IsOpen ((ℕ × Fin 3) ⊕ Bool) threeRayTopology
      (@closure ((ℕ × Fin 3) ⊕ Bool) threeRayTopology V)ᶜ :=
    (@isClosed_closure ((ℕ × Fin 3) ⊕ Bool) threeRayTopology V).isOpen_compl
  have htrue_mem : Sum.inr true ∈ (@closure ((ℕ × Fin 3) ⊕ Bool) threeRayTopology V)ᶜ :=
    fun hmem ↦ hV_cl hmem rfl
  rcases (isOpen_threeRayTopology_iff.mp hcl_open).2 htrue_mem with ⟨N₂, hN₂⟩
  have hinV : Sum.inl (max N₁ N₂, 1) ∈ V := (hN₁ (max N₁ N₂) (le_max_left _ _)).2
  have hnotCl : Sum.inl (max N₁ N₂, 1) ∈ (@closure ((ℕ × Fin 3) ⊕ Bool) threeRayTopology V)ᶜ :=
    (hN₂ (max N₁ N₂) (le_max_right _ _)).1
  exact hnotCl (@subset_closure ((ℕ × Fin 3) ⊕ Bool) threeRayTopology V _ hinV)

/-- On the countable three-ray space `threeRayTopology`, the $\theta$-open topology is strictly
coarser than the semiregularization (`deltaTopology < thetaTopology`). -/
theorem deltaTopology_lt_thetaTopology_threeRay :
    @deltaTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology <
      @thetaTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology := by
  refine lt_of_le_of_ne
    (@deltaTopology_le_thetaTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) fun heq ↦ ?_
  have hopen : @IsOpen ((ℕ × Fin 3) ⊕ Bool)
      (@thetaTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology) ({Sum.inr true}ᶜ) := by
    rw [← heq, deltaTopology_threeRayTopology_eq]
    exact isOpen_compl_inr_true_threeRay
  exact not_isThetaOpen_compl_inr_true_threeRay
    ((@isOpen_thetaTopology_iff ((ℕ × Fin 3) ⊕ Bool) threeRayTopology _).mp hopen)

private lemma isThetaOpen_preimage_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {W : Set Y} (hW : IsThetaOpen W) :
    IsThetaOpen (f ⁻¹' W) := by
  rw [isThetaOpen_iff] at hW ⊢
  intro x hxW
  rcases hW (f x) hxW with ⟨V, hV_open, hfxV, hV_cl⟩
  exact ⟨f ⁻¹' V, hV_open.preimage hf, hfxV,
    (hf.closure_preimage_subset V).trans (Set.preimage_mono hV_cl)⟩

/-- Strict separation witness: there exists a nontrivial topological space $(X, t)$ on which both
refinements in $t \le \tau_\delta \le \tau_\theta$ are strict ($t < \tau_\delta < \tau_\theta$). -/
theorem exists_strict_chain_deltaTopology_thetaTopology :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ t < @deltaTopology X t ∧ @deltaTopology X t < @thetaTopology X t := by
  let X₁ : Type := WithTopology ℝ realKTopology
  let X₂ : Type := WithTopology ((ℕ × Fin 3) ⊕ Bool) threeRayTopology
  refine ⟨X₁ × X₂, inferInstance, inferInstance, ?_, ?_⟩
  · refine lt_of_le_of_ne le_deltaTopology fun heq ↦ ?_
    have hnot_le : ¬ @deltaTopology ℝ realKTopology ≤ realKTopology :=
      not_le_of_gt realKTopology_lt_deltaTopology
    have hex : ∃ O₀ : Set ℝ, @IsOpen ℝ realKTopology O₀ ∧
        ¬ @IsOpen ℝ (@deltaTopology ℝ realKTopology) O₀ := by
      by_contra hall
      push Not at hall
      exact hnot_le hall
    rcases hex with ⟨O₀, hO₀_open, hO₀_not_delta⟩
    let O₁ : Set X₁ := WithTopology.ofTopology ⁻¹' O₀
    have hO₁_open : IsOpen O₁ := (WithTopology.isOpen_iff realKTopology).mpr hO₀_open
    let p₀ : X₂ := WithTopology.toTopology threeRayTopology (Sum.inl (0, 0))
    have hp₀_open : IsOpen ({p₀} : Set X₂) := by
      rw [WithTopology.isOpen_iff, isOpen_threeRayTopology_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        simp [p₀] at h
    let j : X₁ → X₁ × X₂ := fun x ↦ (x, p₀)
    have hj_cont : Continuous j := continuous_id.prodMk continuous_const
    have hj_open : IsOpenMap j := by
      intro U hU
      have himg : j '' U = U ×ˢ ({p₀} : Set X₂) := by
        ext ⟨x, y⟩
        simp [j, eq_comm]
      rw [himg]
      exact hU.prod hp₀_open
    have hprod_delta : IsDeltaOpen (O₁ ×ˢ (Set.univ : Set X₂)) := by
      rw [← isOpen_deltaTopology_iff, ← heq]
      exact hO₁_open.prod isOpen_univ
    have hO₁_delta : IsDeltaOpen O₁ := by
      have hpre : j ⁻¹' (O₁ ×ˢ (Set.univ : Set X₂)) = O₁ := by ext; simp [j]
      exact hpre ▸ hprod_delta.preimage hj_open hj_cont
    have hO₀_delta : @IsDeltaOpen ℝ realKTopology O₀ :=
      @IsDeltaOpen.preimage ℝ X₁ realKTopology inferInstance _
        (@Homeomorph.isOpenMap ℝ X₁ realKTopology inferInstance
          (homeomorphWithTopology realKTopology))
        (WithTopology.continuous_toTopology realKTopology) O₁ hO₁_delta
    exact hO₀_not_delta ((@isOpen_deltaTopology_iff ℝ realKTopology O₀).mpr hO₀_delta)
  · refine lt_of_le_of_ne deltaTopology_le_thetaTopology fun heq ↦ ?_
    let U₂ : Set X₂ := WithTopology.ofTopology ⁻¹' ({Sum.inr true}ᶜ)
    have hU₂_open : IsOpen U₂ :=
      (WithTopology.isOpen_iff threeRayTopology).mpr isOpen_compl_inr_true_threeRay
    have hW_delta : IsDeltaOpen ((Set.univ : Set X₁) ×ˢ U₂) := by
      rw [isDeltaOpen_iff]
      rintro ⟨x, y⟩ ⟨_, hyU₂⟩
      rcases (isSemiregularSpace_iff_exists_isRegularOpen.mp isSemiregularSpace_threeRay) y U₂
        (hU₂_open.mem_nhds hyU₂) with ⟨V, hV_reg, hyV, hVU₂⟩
      exact ⟨Set.univ ×ˢ V, isRegularOpen_univ.prod hV_reg, ⟨trivial, hyV⟩,
        Set.prod_mono Subset.rfl hVU₂⟩
    have hW_theta_open : @IsOpen (X₁ × X₂) (thetaTopology (X₁ × X₂))
        ((Set.univ : Set X₁) ×ˢ U₂) := by
      rw [← heq, isOpen_deltaTopology_iff]
      exact hW_delta
    let g : X₂ → X₁ × X₂ := fun y ↦ (WithTopology.toTopology realKTopology 0, y)
    have hg_cont : Continuous g := continuous_const.prodMk continuous_id
    have hU₂_theta : IsThetaOpen U₂ := by
      have hpre : g ⁻¹' ((Set.univ : Set X₁) ×ˢ U₂) = U₂ := by ext; simp [g]
      exact hpre ▸ isThetaOpen_preimage_of_continuous hg_cont
        (isOpen_thetaTopology_iff.mp hW_theta_open)
    have h_orig : @IsThetaOpen ((ℕ × Fin 3) ⊕ Bool) threeRayTopology ({Sum.inr true}ᶜ) :=
      @isThetaOpen_preimage_of_continuous ((ℕ × Fin 3) ⊕ Bool) X₂ threeRayTopology inferInstance
        (WithTopology.toTopology threeRayTopology) (WithTopology.continuous_toTopology _) U₂
        hU₂_theta
    exact not_isThetaOpen_compl_inr_true_threeRay h_orig

end Witnesses

end TopologicalSpace
