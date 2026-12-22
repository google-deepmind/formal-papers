module

public import PaperLib.Topology.Compactification.Basic

/-!
# Banaschewski Zero-Dimensional Compactification

This module constructs the Banaschewski compactification $\beta_0 X$
(`TopologicalSpace.Banaschewski`) of an arbitrary topological space $X$ as the closure of the
image of $X$ under the evaluation map into the Cantor cube $\{0, 1\}^{\mathcal{B}(X)}$ indexed by
the clopen subsets $\mathcal{B}(X)$ of $X$.

When $X$ is a zero-dimensional $T_0$ space, the canonical unit map
`TopologicalSpace.banaschewskiUnit` is a dense topological embedding making $\beta_0 X$ a
zero-dimensional Hausdorff compactification of $X$ with the universal $C$-extension property:
every continuous map $f : X \to Y$ into a compact Hausdorff zero-dimensional space $Y$ extends
uniquely to a continuous map `TopologicalSpace.banaschewskiExtend` from $\beta_0 X$ to $Y$. In
particular, for any discrete space $D$ (such as $\mathbb{Z}$), every continuous map $f : X \to D$
extends uniquely to a continuous map `TopologicalSpace.banaschewskiOnePointExtend` from
$\beta_0 X$ into the one-point compactification `OnePoint D`.

## Main declarations

- `TopologicalSpace.clopenEval`: evaluation of a point of $X$ on all clopen subsets of $X$.
- `TopologicalSpace.Banaschewski`: the Banaschewski compactification $\beta_0 X$.
- `TopologicalSpace.banaschewskiUnit`, `TopologicalSpace.banaschewskiUnit_def`,
  `TopologicalSpace.continuous_banaschewskiUnit`, `TopologicalSpace.denseRange_banaschewskiUnit`,
  `TopologicalSpace.isInducing_banaschewskiUnit`, `TopologicalSpace.injective_banaschewskiUnit`,
  `TopologicalSpace.isDenseEmbedding_banaschewskiUnit`,
  `TopologicalSpace.isHausdorffCompactification_banaschewskiUnit`: canonical embedding and
  compactification properties.
- `TopologicalSpace.banaschewskiExtend`, `TopologicalSpace.continuous_banaschewskiExtend`,
  `TopologicalSpace.banaschewskiExtend_banaschewskiUnit`, `TopologicalSpace.banaschewski_hom_ext`,
  `TopologicalSpace.banaschewskiExtendMap`: universal continuous extension into compact Hausdorff
  zero-dimensional spaces.
- `TopologicalSpace.closure_banaschewskiUnit_eq_preimage_true`,
  `TopologicalSpace.isClopen_closure_banaschewskiUnit_of_isClopen`,
  `TopologicalSpace.compl_closure_banaschewskiUnit_of_isClopen`,
  `TopologicalSpace.disjoint_closure_banaschewskiUnit_of_isClopen`,
  `TopologicalSpace.closure_banaschewskiUnit_inter_of_isClopen`: clopen closure algebra in
  $\beta_0 X$.
- `TopologicalSpace.zeroDimensionalSpace_onePoint_of_discrete`,
  `TopologicalSpace.banaschewskiOnePointExtend`,
  `TopologicalSpace.banaschewskiOnePointExtend_banaschewskiUnit`,
  `TopologicalSpace.banaschewskiOnePointExtend_unique`: one-point compactification extension for
  discrete codomains.
- `TopologicalSpace.isEmpty_banaschewski_empty`, `TopologicalSpace.nonempty_banaschewski_nat`,
  `TopologicalSpace.banaschewskiBoolHomeomorph`: non-degenerate domain witnesses.

## References

* Sudip Kumar Acharyya, Rakesh Bharati, Atasi Deb Ray, *Intrinsic characterizations of
  $C$-realcompact spaces*, arXiv:2007.05210 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

open Filter Set Topology

universe u v

private lemma zeroDimensionalSpace_pi_of_discrete {ι : Type*} {β : ι → Type*}
    [∀ i, TopologicalSpace (β i)] [∀ i, DiscreteTopology (β i)] :
    ZeroDimensionalSpace (∀ i, β i) := by
  classical
  refine ZeroDimensionalSpace.of_hasBasis fun f ↦ ?_
  refine ⟨Finset ι, fun _ ↦ True, fun s ↦ {g : ∀ i, β i | ∀ i ∈ s, g i = f i}, ?_, ?_⟩
  · intro s _
    have heq : ({g : ∀ i, β i | ∀ i ∈ s, g i = f i} : Set (∀ i, β i)) =
        ⋂ i ∈ s, (fun g : ∀ i, β i ↦ g i) ⁻¹' {f i} := by
      ext g; simp
    dsimp only
    rw [heq]
    exact isClopen_biInter_finset fun i _ ↦
      (isClopen_discrete {f i}).preimage (continuous_apply i)
  · constructor
    intro U
    rw [nhds_pi, Filter.mem_pi]
    refine ⟨fun ⟨I, hIfin, t, ht, hsub⟩ ↦ ?_, fun ⟨s, _, hsub⟩ ↦ ?_⟩
    · refine ⟨hIfin.toFinset, trivial, fun g hg ↦ hsub fun i hi ↦ ?_⟩
      have hgi : g i = f i := hg i (hIfin.mem_toFinset.mpr hi)
      rw [hgi]
      exact mem_of_mem_nhds (ht i)
    · refine ⟨s, s.finite_toSet, fun i ↦ if i ∈ s then {f i} else univ, fun i ↦ ?_, ?_⟩
      · by_cases hi : i ∈ s <;> simp [hi, nhds_discrete]
      · intro g hg
        apply hsub
        intro i hi
        have hgi := hg i (Finset.mem_coe.mpr hi)
        simpa [hi] using hgi

/-- Evaluation map $X \to \{0, 1\}^{\mathcal{B}(X)}$ sending $x \in X$ to the indicator family
of clopen sets containing $x$. -/
noncomputable def clopenEval (X : Type u) [TopologicalSpace X] (x : X) :
    {U : Set X // IsClopen U} → Bool := by
  classical
  exact fun U ↦ decide (x ∈ U.val)

@[simp]
theorem clopenEval_apply {X : Type u} [TopologicalSpace X] (x : X)
    (U : {U : Set X // IsClopen U}) :
    clopenEval X x U = true ↔ x ∈ U.val := by
  classical
  simp [clopenEval]

private lemma continuous_clopenEval (X : Type u) [TopologicalSpace X] :
    Continuous (clopenEval X) := by
  refine continuous_pi fun U ↦ ?_
  have heq : (fun x : X ↦ clopenEval X x U) = U.val.boolIndicator := by
    ext x
    by_cases hx : x ∈ U.val
    · have : clopenEval X x U = true := (clopenEval_apply x U).mpr hx
      simp [this, Set.boolIndicator, hx]
    · have : clopenEval X x U = false := by
        cases h : clopenEval X x U
        · rfl
        · exact absurd ((clopenEval_apply x U).mp h) hx
      simp [this, Set.boolIndicator, hx]
  rw [heq]
  exact (continuous_boolIndicator_iff_isClopen U.val).mpr U.property

/-- The Banaschewski zero-dimensional compactification $\beta_0 X$ of a topological space $X$,
constructed as the closure of the image of $X$ under `clopenEval X` in
$\{0, 1\}^{\mathcal{B}(X)}$. -/
@[ext]
structure Banaschewski (X : Type u) [TopologicalSpace X] : Type u where
  /-- Coordinate values on clopen subsets of $X$. -/
  toFun : {U : Set X // IsClopen U} → Bool
  /-- Membership in the closure of `Set.range (clopenEval X)`. -/
  mem_closure' : toFun ∈ closure (Set.range (clopenEval X))

section BanaschewskiBasic

variable {X : Type u} [TopologicalSpace X]

instance instTopologicalSpaceBanaschewski : TopologicalSpace (Banaschewski X) :=
  TopologicalSpace.induced Banaschewski.toFun inferInstance

private lemma isClosedEmbedding_toFun :
    IsClosedEmbedding
      (Banaschewski.toFun : Banaschewski X → ({U : Set X // IsClopen U} → Bool)) := by
  refine ⟨⟨⟨rfl⟩, fun p q h ↦ Banaschewski.ext h⟩, ?_⟩
  have hrange : Set.range (Banaschewski.toFun : Banaschewski X → _) =
      closure (Set.range (clopenEval X)) := by
    ext f
    exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.mem_closure', fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [hrange]
  exact isClosed_closure

instance instCompactSpaceBanaschewski : CompactSpace (Banaschewski X) :=
  isClosedEmbedding_toFun.compactSpace

instance instT2SpaceBanaschewski : T2Space (Banaschewski X) :=
  isClosedEmbedding_toFun.isEmbedding.t2Space

instance instTotallyDisconnectedSpaceBanaschewski : TotallyDisconnectedSpace (Banaschewski X) :=
  ⟨isTotallyDisconnected_of_image isClosedEmbedding_toFun.continuous.continuousOn
    isClosedEmbedding_toFun.injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

instance instZeroDimensionalSpaceBanaschewski : ZeroDimensionalSpace (Banaschewski X) := by
  have : ZeroDimensionalSpace ({U : Set X // IsClopen U} → Bool) :=
    zeroDimensionalSpace_pi_of_discrete
  refine ZeroDimensionalSpace.of_hasBasis fun p ↦ ?_
  refine ⟨Set ({U : Set X // IsClopen U} → Bool), fun U ↦ IsClopen U ∧ p.toFun ∈ U,
    fun U ↦ Banaschewski.toFun ⁻¹' U, ?_, ?_⟩
  · intro U hU
    exact hU.1.preimage isClosedEmbedding_toFun.continuous
  · rw [isClosedEmbedding_toFun.isInducing.nhds_eq_comap p]
    exact (nhds_basis_isClopen p.toFun).comap Banaschewski.toFun

variable (X) in
/-- The canonical map $\eta_0 : X \to \beta_0 X$ into the Banaschewski compactification. -/
@[expose]
noncomputable def banaschewskiUnit (x : X) : Banaschewski X :=
  ⟨clopenEval X x, subset_closure ⟨x, rfl⟩⟩

lemma banaschewskiUnit_def (x : X) :
    banaschewskiUnit X x = ⟨clopenEval X x, subset_closure ⟨x, rfl⟩⟩ :=
  rfl

@[simp]
theorem toFun_banaschewskiUnit (x : X) :
    (banaschewskiUnit X x).toFun = clopenEval X x :=
  rfl

/-- The canonical map `banaschewskiUnit X : X → Banaschewski X` is continuous. -/
theorem continuous_banaschewskiUnit : Continuous (banaschewskiUnit X) :=
  continuous_induced_rng.mpr (continuous_clopenEval X)

/-- The image of $X$ under `banaschewskiUnit X` is dense in $\beta_0 X$. -/
theorem denseRange_banaschewskiUnit : DenseRange (banaschewskiUnit X) := by
  intro p
  rw [mem_closure_iff_nhds]
  intro W hW
  rw [isClosedEmbedding_toFun.isInducing.nhds_eq_comap p, Filter.mem_comap] at hW
  obtain ⟨V, hV, hVW⟩ := hW
  obtain ⟨_, hmemV, ⟨x, rfl⟩⟩ := mem_closure_iff_nhds.mp p.mem_closure' V hV
  exact ⟨banaschewskiUnit X x, hVW hmemV, ⟨x, rfl⟩⟩

/-- If $X$ is zero-dimensional, then `banaschewskiUnit X` is a topological inducing map. -/
theorem isInducing_banaschewskiUnit [ZeroDimensionalSpace X] :
    IsInducing (banaschewskiUnit X) := by
  refine isInducing_iff_nhds.mpr fun x ↦ ?_
  refine le_antisymm (continuous_banaschewskiUnit.tendsto x).le_comap ?_
  intro W hW
  obtain ⟨U, ⟨hUcl, hxU⟩, hUW⟩ := (nhds_basis_isClopen x).mem_iff.mp hW
  let V : Set (Banaschewski X) := {p | p.toFun ⟨U, hUcl⟩ = true}
  have hVo : IsOpen V :=
    ((isOpen_discrete {true}).preimage (continuous_apply ⟨U, hUcl⟩)).preimage
      isClosedEmbedding_toFun.continuous
  rw [Filter.mem_comap]
  refine ⟨V, hVo.mem_nhds ((clopenEval_apply x ⟨U, hUcl⟩).mpr hxU), fun y hy ↦ ?_⟩
  exact hUW ((clopenEval_apply y ⟨U, hUcl⟩).mp hy)

/-- If $X$ is a zero-dimensional $T_0$ space, then `banaschewskiUnit X` is injective. -/
theorem injective_banaschewskiUnit [T0Space X] [ZeroDimensionalSpace X] :
    Function.Injective (banaschewskiUnit X) := by
  intro x y hxy
  refine Inseparable.eq (inseparable_iff_forall_isOpen.mpr fun W hWo ↦ ?_)
  constructor
  · intro hxW
    obtain ⟨U, hUcl, hxU, hUW⟩ := exists_isClopen_mem_of_isOpen hWo hxW
    have h1 := congrArg (fun p : Banaschewski X ↦ p.toFun ⟨U, hUcl⟩) hxy
    have hiff : x ∈ U ↔ y ∈ U := by
      rw [← clopenEval_apply x ⟨U, hUcl⟩, ← clopenEval_apply y ⟨U, hUcl⟩]
      exact iff_of_eq (congrArg (· = true) h1)
    exact hUW (hiff.mp hxU)
  · intro hyW
    obtain ⟨U, hUcl, hyU, hUW⟩ := exists_isClopen_mem_of_isOpen hWo hyW
    have h1 := congrArg (fun p : Banaschewski X ↦ p.toFun ⟨U, hUcl⟩) hxy
    have hiff : x ∈ U ↔ y ∈ U := by
      rw [← clopenEval_apply x ⟨U, hUcl⟩, ← clopenEval_apply y ⟨U, hUcl⟩]
      exact iff_of_eq (congrArg (· = true) h1)
    exact hUW (hiff.mpr hyU)

/-- If $X$ is a zero-dimensional $T_0$ space, then `banaschewskiUnit X` is a dense embedding. -/
theorem isDenseEmbedding_banaschewskiUnit [T0Space X] [ZeroDimensionalSpace X] :
    IsDenseEmbedding (banaschewskiUnit X) :=
  { isInducing_banaschewskiUnit with
    injective := injective_banaschewskiUnit
    dense := denseRange_banaschewskiUnit }

/-- If $X$ is a zero-dimensional $T_0$ space, then `banaschewskiUnit X` is a Hausdorff
compactification of $X$. -/
theorem isHausdorffCompactification_banaschewskiUnit [T0Space X] [ZeroDimensionalSpace X] :
    IsHausdorffCompactification (banaschewskiUnit X) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_banaschewskiUnit⟩

end BanaschewskiBasic

section Extension

private lemma isClosedEmbedding_clopenEval_target {Y : Type v} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y] :
    IsClosedEmbedding (clopenEval Y) := by
  refine IsClosedEmbedding.mk ⟨?_, ?_⟩ (continuous_clopenEval Y).isClosedMap.isClosed_range
  · refine isInducing_iff_nhds.mpr fun y ↦ ?_
    refine le_antisymm ((continuous_clopenEval Y).tendsto y).le_comap ?_
    intro W hW
    obtain ⟨U, ⟨hUcl, hyU⟩, hUW⟩ := (nhds_basis_isClopen y).mem_iff.mp hW
    let V : Set ({V : Set Y // IsClopen V} → Bool) :=
      (fun q : {V : Set Y // IsClopen V} → Bool ↦ q ⟨U, hUcl⟩) ⁻¹' {true}
    have hVo : IsOpen V := (isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply (⟨U, hUcl⟩ : {V : Set Y // IsClopen V}))
    rw [Filter.mem_comap]
    refine ⟨V, hVo.mem_nhds ((clopenEval_apply y ⟨U, hUcl⟩).mpr hyU), fun z hz ↦ ?_⟩
    exact hUW ((clopenEval_apply z ⟨U, hUcl⟩).mp hz)
  · intro y₁ y₂ hy
    refine Inseparable.eq (inseparable_iff_forall_isOpen.mpr fun W hWo ↦ ?_)
    constructor
    · intro hy₁W
      obtain ⟨U, hUcl, hy₁U, hUW⟩ := exists_isClopen_mem_of_isOpen hWo hy₁W
      have h1 := congrArg (fun q ↦ q ⟨U, hUcl⟩) hy
      have hiff : y₁ ∈ U ↔ y₂ ∈ U := by
        rw [← clopenEval_apply y₁ ⟨U, hUcl⟩, ← clopenEval_apply y₂ ⟨U, hUcl⟩]
        exact iff_of_eq (congrArg (· = true) h1)
      exact hUW (hiff.mp hy₁U)
    · intro hy₂W
      obtain ⟨U, hUcl, hy₂U, hUW⟩ := exists_isClopen_mem_of_isOpen hWo hy₂W
      have h1 := congrArg (fun q ↦ q ⟨U, hUcl⟩) hy
      have hiff : y₁ ∈ U ↔ y₂ ∈ U := by
        rw [← clopenEval_apply y₁ ⟨U, hUcl⟩, ← clopenEval_apply y₂ ⟨U, hUcl⟩]
        exact iff_of_eq (congrArg (· = true) h1)
      exact hUW (hiff.mpr hy₂U)

private def pullClopenMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) :
    ({U : Set X // IsClopen U} → Bool) → ({V : Set Y // IsClopen V} → Bool) :=
  fun p V ↦ p ⟨f ⁻¹' V.val, V.property.preimage hf⟩

private lemma continuous_pullClopenMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    Continuous (pullClopenMap hf) :=
  continuous_pi fun V ↦
    continuous_apply (⟨f ⁻¹' V.val, V.property.preimage hf⟩ : {U : Set X // IsClopen U})

private lemma pullClopenMap_comp_clopenEval {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (x : X) :
    pullClopenMap hf (clopenEval X x) = clopenEval Y (f x) := by
  ext V
  apply Bool.eq_iff_iff.mpr
  simp only [pullClopenMap, clopenEval_apply, mem_preimage]

private lemma pullClopenMap_mem_range {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    {f : X → Y} (hf : Continuous f) (p : Banaschewski X) :
    pullClopenMap hf p.toFun ∈ Set.range (clopenEval Y) := by
  have hsub : pullClopenMap hf '' Set.range (clopenEval X) ⊆ Set.range (clopenEval Y) := by
    rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨f x, pullClopenMap_comp_clopenEval hf x⟩
  have hcl : pullClopenMap hf '' closure (Set.range (clopenEval X)) ⊆
      closure (Set.range (clopenEval Y)) :=
    (image_closure_subset_closure_image (continuous_pullClopenMap hf)).trans (closure_mono hsub)
  rw [(isClosedEmbedding_clopenEval_target (Y := Y)).isClosed_range.closure_eq] at hcl
  exact hcl ⟨p.toFun, p.mem_closure', rfl⟩

/-- Universal $C$-extension property of the Banaschewski compactification: any continuous map
$f : X \to Y$ into a compact Hausdorff zero-dimensional space $Y$ extends to a continuous map
$\bar{f} : \beta_0 X \to Y$. -/
noncomputable def banaschewskiExtend {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    {f : X → Y} (hf : Continuous f) (p : Banaschewski X) : Y :=
  ((isClosedEmbedding_clopenEval_target (Y := Y)).isEmbedding.toHomeomorph).symm
    ⟨pullClopenMap hf p.toFun, pullClopenMap_mem_range hf p⟩

/-- The Banaschewski extension `banaschewskiExtend hf` is continuous. -/
theorem continuous_banaschewskiExtend {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Continuous (banaschewskiExtend hf) := by
  have h1 : Continuous (fun p : Banaschewski X ↦
      (⟨pullClopenMap hf p.toFun, pullClopenMap_mem_range hf p⟩ : Set.range (clopenEval Y))) :=
    ((continuous_pullClopenMap hf).comp isClosedEmbedding_toFun.continuous).subtype_mk _
  exact ((isClosedEmbedding_clopenEval_target (Y := Y)).isEmbedding.toHomeomorph).symm
    |>.continuous.comp h1

/-- The Banaschewski extension restricts to $f$ along `banaschewskiUnit X`. -/
@[simp]
theorem banaschewskiExtend_banaschewskiUnit {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    {f : X → Y} (hf : Continuous f) (x : X) :
    banaschewskiExtend hf (banaschewskiUnit X x) = f x := by
  apply (isClosedEmbedding_clopenEval_target (Y := Y)).injective
  let e := (isClosedEmbedding_clopenEval_target (Y := Y)).isEmbedding.toHomeomorph
  have h := e.apply_symm_apply
    ⟨pullClopenMap hf (banaschewskiUnit X x).toFun, pullClopenMap_mem_range hf _⟩
  exact (congrArg Subtype.val h).trans (pullClopenMap_comp_clopenEval hf x)

/-- Two continuous maps from $\beta_0 X$ into a Hausdorff space $Z$ that agree on
`banaschewskiUnit X` are equal. -/
theorem banaschewski_hom_ext {X : Type u} {Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] {g₁ g₂ : Banaschewski X → Z} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : g₁ ∘ banaschewskiUnit X = g₂ ∘ banaschewskiUnit X) : g₁ = g₂ :=
  denseRange_banaschewskiUnit.equalizer hg₁ hg₂ h

/-- Bundled continuous map `banaschewskiExtendMap f : C(Banaschewski X, Y)` extending
`f : C(X, Y)`. -/
@[expose]
noncomputable def banaschewskiExtendMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    (f : C(X, Y)) : C(Banaschewski X, Y) :=
  ⟨banaschewskiExtend f.continuous, continuous_banaschewskiExtend f.continuous⟩

@[simp]
theorem banaschewskiExtendMap_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    (f : C(X, Y)) (p : Banaschewski X) :
    banaschewskiExtendMap f p = banaschewskiExtend f.continuous p :=
  rfl

theorem banaschewskiExtendMap_banaschewskiUnit {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ZeroDimensionalSpace Y]
    (f : C(X, Y)) (x : X) :
    banaschewskiExtendMap f (banaschewskiUnit X x) = f x :=
  banaschewskiExtend_banaschewskiUnit f.continuous x

end Extension

section ClopenClosures

variable {X : Type u} [TopologicalSpace X]

/-- For a clopen subset $U \subseteq X$, the closure of $\eta_0(U)$ in $\beta_0 X$ consists
precisely of the points $p \in \beta_0 X$ whose $U$-coordinate equals `true`. -/
theorem closure_banaschewskiUnit_eq_preimage_true {U : Set X} (hU : IsClopen U) :
    closure (banaschewskiUnit X '' U) = {p : Banaschewski X | p.toFun ⟨U, hU⟩ = true} := by
  let W : Set (Banaschewski X) := {p : Banaschewski X | p.toFun ⟨U, hU⟩ = true}
  have hWcl : IsClopen W :=
    ((isClopen_discrete ({true} : Set Bool)).preimage
      (continuous_apply (⟨U, hU⟩ : {U : Set X // IsClopen U}))).preimage
      isClosedEmbedding_toFun.continuous
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ hWcl.isClosed
    rintro _ ⟨x, hxU, rfl⟩
    exact (clopenEval_apply x ⟨U, hU⟩).mpr hxU
  · intro p hpW
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨_, ⟨x, rfl⟩, hqVW⟩ := denseRange_banaschewskiUnit.inter_nhds_nonempty
      (Filter.inter_mem hV (hWcl.isOpen.mem_nhds hpW))
    refine ⟨banaschewskiUnit X x, hqVW.1, ⟨x, ?_, rfl⟩⟩
    exact (clopenEval_apply x ⟨U, hU⟩).mp hqVW.2

/-- The closure in $\beta_0 X$ of the image of any clopen subset $U \subseteq X$ is clopen. -/
theorem isClopen_closure_banaschewskiUnit_of_isClopen {U : Set X} (hU : IsClopen U) :
    IsClopen (closure (banaschewskiUnit X '' U)) := by
  rw [closure_banaschewskiUnit_eq_preimage_true hU]
  exact ((isClopen_discrete ({true} : Set Bool)).preimage
    (continuous_apply (⟨U, hU⟩ : {U : Set X // IsClopen U}))).preimage
    isClosedEmbedding_toFun.continuous

/-- For a clopen subset $U \subseteq X$, $(\overline{\eta_0(U)})^c = \overline{\eta_0(U^c)}$ in
$\beta_0 X$. -/
theorem compl_closure_banaschewskiUnit_of_isClopen {U : Set X} (hU : IsClopen U) :
    (closure (banaschewskiUnit X '' U))ᶜ = closure (banaschewskiUnit X '' Uᶜ) := by
  have hunion : closure (banaschewskiUnit X '' U) ∪ closure (banaschewskiUnit X '' Uᶜ) = univ := by
    rw [← closure_union, ← image_union, union_compl_self, image_univ,
      denseRange_banaschewskiUnit.closure_range]
  have hdisj : Disjoint (closure (banaschewskiUnit X '' U))
      (closure (banaschewskiUnit X '' Uᶜ)) := by
    have hopen : IsOpen (closure (banaschewskiUnit X '' U) ∩
        closure (banaschewskiUnit X '' Uᶜ)) :=
      (isClopen_closure_banaschewskiUnit_of_isClopen hU).isOpen.inter
        (isClopen_closure_banaschewskiUnit_of_isClopen hU.compl).isOpen
    rw [disjoint_left]
    intro p hpU hpUc
    obtain ⟨_, ⟨x, rfl⟩, hq⟩ := denseRange_banaschewskiUnit.inter_nhds_nonempty
      (hopen.mem_nhds ⟨hpU, hpUc⟩)
    have hq1 : (banaschewskiUnit X x).toFun ⟨U, hU⟩ = true := by
      have := hq.1
      rwa [closure_banaschewskiUnit_eq_preimage_true hU] at this
    have hq2 : (banaschewskiUnit X x).toFun ⟨Uᶜ, hU.compl⟩ = true := by
      have := hq.2
      rwa [closure_banaschewskiUnit_eq_preimage_true hU.compl] at this
    exact (clopenEval_apply x ⟨Uᶜ, hU.compl⟩).mp hq2 ((clopenEval_apply x ⟨U, hU⟩).mp hq1)
  exact IsCompl.compl_eq ⟨hdisj, codisjoint_iff.mpr hunion⟩

/-- Disjoint clopen subsets of $X$ have disjoint closures in $\beta_0 X$. -/
theorem disjoint_closure_banaschewskiUnit_of_isClopen {U V : Set X}
    (hU : IsClopen U) (_hV : IsClopen V) (hUV : Disjoint U V) :
    Disjoint (closure (banaschewskiUnit X '' U)) (closure (banaschewskiUnit X '' V)) := by
  have hsub : closure (banaschewskiUnit X '' V) ⊆ closure (banaschewskiUnit X '' Uᶜ) :=
    closure_mono (image_mono hUV.subset_compl_left)
  rw [← compl_closure_banaschewskiUnit_of_isClopen hU] at hsub
  exact disjoint_compl_right.mono_right hsub

/-- Closure commutes with binary intersection of clopen subsets in $\beta_0 X$. -/
theorem closure_banaschewskiUnit_inter_of_isClopen {U V : Set X}
    (hU : IsClopen U) (hV : IsClopen V) :
    closure (banaschewskiUnit X '' (U ∩ V)) =
      closure (banaschewskiUnit X '' U) ∩ closure (banaschewskiUnit X '' V) := by
  refine Subset.antisymm
    (subset_inter (closure_mono (image_mono inter_subset_left))
      (closure_mono (image_mono inter_subset_right))) ?_
  intro p ⟨hpU, hpV⟩
  have huniv : closure (banaschewskiUnit X '' (U ∩ V)) ∪
      closure (banaschewskiUnit X '' (U ∩ V)ᶜ) = univ := by
    rw [← closure_union, ← image_union, union_compl_self, image_univ,
      denseRange_banaschewskiUnit.closure_range]
  by_contra hpnot
  have hpc : p ∈ closure (banaschewskiUnit X '' (U ∩ V)ᶜ) := by
    have : p ∈ closure (banaschewskiUnit X '' (U ∩ V)) ∪
        closure (banaschewskiUnit X '' (U ∩ V)ᶜ) := by rw [huniv]; trivial
    exact this.resolve_left hpnot
  have hdecomp : (U ∩ V)ᶜ = Uᶜ ∪ (U ∩ Vᶜ) := by ext x; simp; tauto
  rw [hdecomp, image_union, closure_union] at hpc
  rcases hpc with hpUc | hpUVc
  · exact disjoint_left.mp
      (disjoint_closure_banaschewskiUnit_of_isClopen hU hU.compl disjoint_compl_right) hpU hpUc
  · exact disjoint_left.mp
      (disjoint_closure_banaschewskiUnit_of_isClopen hV (hU.inter hV.compl)
        (disjoint_compl_right.mono_right inter_subset_right)) hpV hpUVc

end ClopenClosures

section OnePointDiscrete

private lemma locallyCompactSpace_of_discrete (D : Type*) [TopologicalSpace D]
    [DiscreteTopology D] : LocallyCompactSpace D := by
  have : WeaklyLocallyCompactSpace D := ⟨fun d ↦ ⟨{d}, isCompact_singleton, by
    rw [nhds_discrete]
    exact Filter.mem_pure.mpr rfl⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The one-point compactification `OnePoint D` of any discrete space $D$ is zero-dimensional. -/
theorem zeroDimensionalSpace_onePoint_of_discrete (D : Type*) [TopologicalSpace D]
    [DiscreteTopology D] : ZeroDimensionalSpace (OnePoint D) := by
  refine ZeroDimensionalSpace.of_hasBasis fun z ↦ ?_
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨Set D, fun s ↦ IsClosed s ∧ IsCompact s, fun s ↦ ((↑) '' s)ᶜ, ?_, ?_⟩
    · intro s hs
      have hcl : IsClosed (((↑) : D → OnePoint D) '' s) :=
        OnePoint.isClosed_image_coe.mpr hs
      have hop : IsOpen (((↑) : D → OnePoint D) '' s) :=
        OnePoint.isOpen_image_coe.mpr (isOpen_discrete s)
      exact ⟨hop.isClosed_compl, hcl.isOpen_compl⟩
    · convert OnePoint.hasBasis_nhds_infty using 2 with s
      exact OnePoint.compl_image_coe s
  | coe d =>
    refine ⟨PUnit, fun _ ↦ True, fun _ ↦ {(d : OnePoint D)}, ?_, ?_⟩
    · intro _ _
      have heq : ({(d : OnePoint D)} : Set (OnePoint D)) = ((↑) : D → OnePoint D) '' {d} := by
        simp
      rw [heq]
      exact ⟨OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete _, isCompact_singleton⟩,
        OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)⟩
    · rw [OnePoint.nhds_coe_eq, nhds_discrete]
      refine Filter.hasBasis_iff.mpr fun U ↦ ?_
      rw [Filter.mem_map, Filter.mem_pure]
      exact ⟨fun hU ↦ ⟨⟨⟩, trivial, Set.singleton_subset_iff.mpr hU⟩,
        fun ⟨_, _, hsub⟩ ↦ hsub rfl⟩

/-- Canonical continuous extension of a continuous map $f : X \to D$ into a discrete space $D$
to a continuous map $f^* : \beta_0 X \to \mathrm{OnePoint}(D)$. -/
noncomputable def banaschewskiOnePointExtend {X : Type u} {D : Type v}
    [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] (f : C(X, D)) :
    C(Banaschewski X, OnePoint D) :=
  have : ZeroDimensionalSpace (OnePoint D) := zeroDimensionalSpace_onePoint_of_discrete D
  have : LocallyCompactSpace D := locallyCompactSpace_of_discrete D
  have : T2Space (OnePoint D) := inferInstance
  banaschewskiExtendMap ⟨fun x ↦ (f x : OnePoint D), OnePoint.continuous_coe.comp f.continuous⟩

@[simp]
theorem banaschewskiOnePointExtend_banaschewskiUnit {X : Type u} {D : Type v}
    [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] (f : C(X, D)) (x : X) :
    banaschewskiOnePointExtend f (banaschewskiUnit X x) = (f x : OnePoint D) := by
  have : ZeroDimensionalSpace (OnePoint D) := zeroDimensionalSpace_onePoint_of_discrete D
  have : LocallyCompactSpace D := locallyCompactSpace_of_discrete D
  have : T2Space (OnePoint D) := inferInstance
  exact banaschewskiExtend_banaschewskiUnit
    (OnePoint.continuous_coe.comp f.continuous) x

/-- Uniqueness of the continuous extension $f^* : \beta_0 X \to \mathrm{OnePoint}(D)$. -/
theorem banaschewskiOnePointExtend_unique {X : Type u} {D : Type v}
    [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] (f : C(X, D))
    {g : C(Banaschewski X, OnePoint D)}
    (hg : ∀ x : X, g (banaschewskiUnit X x) = (f x : OnePoint D)) :
    g = banaschewskiOnePointExtend f := by
  have : LocallyCompactSpace D := locallyCompactSpace_of_discrete D
  have : T2Space (OnePoint D) := inferInstance
  ext p
  exact congrFun (banaschewski_hom_ext g.continuous (banaschewskiOnePointExtend f).continuous
    (funext fun x ↦ (hg x).trans (banaschewskiOnePointExtend_banaschewskiUnit f x).symm)) p

end OnePointDiscrete

section Witnesses

/-- The Banaschewski compactification of `Empty` is empty. -/
theorem isEmpty_banaschewski_empty : IsEmpty (Banaschewski Empty) := by
  refine ⟨fun p ↦ ?_⟩
  have h := p.mem_closure'
  rw [Set.range_eq_empty, closure_empty] at h
  exact h

/-- The Banaschewski compactification of `ℕ` is nonempty. -/
theorem nonempty_banaschewski_nat : Nonempty (Banaschewski ℕ) :=
  ⟨banaschewskiUnit ℕ 0⟩

/-- For the compact zero-dimensional Hausdorff space `Bool`, `banaschewskiUnit Bool` is a
homeomorphism $\beta_0(\mathrm{Bool}) \simeq_t \mathrm{Bool}$. -/
noncomputable def banaschewskiBoolHomeomorph : Banaschewski Bool ≃ₜ Bool :=
  (isHausdorffCompactification_banaschewskiUnit (X := Bool)).homeomorphOfCompactSpace.symm

end Witnesses

end TopologicalSpace
