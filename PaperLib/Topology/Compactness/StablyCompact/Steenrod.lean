module

public import PaperLib.Topology.Category.DirectedInverseLimit
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Sober

import Mathlib.Topology.NhdsKer

/-!
# Steenrod's Theorem on Projective Limits of Compact Sober Spaces

This module establishes the categorical completeness of sober spaces in `TopCat`, the directed
open-union decomposition and topological basis for directed inverse limits, the theory of minimal
closed bonding-invariant projective families via Zorn's lemma, open-neighborhood descent for
saturations of projection images, and Steenrod's theorem that every directed projective limit of
compact sober spaces is compact and sober.

## Main definitions

* `PaperLib.TopologicalSpace.soberProperty`: the object property on `TopCat` cutting out sober
  ($T_0$ and quasi-sober) spaces.
* `PaperLib.Topology.DirectedInverseLimit.maxOpenBelow`: the largest stagewise open subset of a
  stage space whose projection preimage is contained in a given subset of the inverse limit.
* `PaperLib.Topology.IsClosedProjectiveFamily`: predicate for a closed nonempty bonding-invariant
  family of subsets in a projective system.
* `PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit`: canonical homeomorphism between the
  vertex of any limit cone over `F : Γᵒᵖ ⥤ TopCat` and the concrete directed inverse limit.

## Main results

* `PaperLib.TopologicalSpace.instIsClosedUnderIsomorphismsSoberProperty`,
  `PaperLib.TopologicalSpace.instIsClosedUnderLimitsOfShapeSoberProperty`,
  `PaperLib.TopCat.t0Space_of_isLimit`, `PaperLib.TopCat.quasiSober_of_isLimit`,
  `PaperLib.Topology.DirectedInverseLimit.instT0Space`, and
  `PaperLib.Topology.quasiSober_directedInverseLimit`: closure of sober spaces under arbitrary
  limits in `TopCat` and sobriety of concrete inverse limits over preorders.
* `PaperLib.Topology.DirectedInverseLimit.isOpen_maxOpenBelow`,
  `PaperLib.Topology.DirectedInverseLimit.preimage_maxOpenBelow_subset`,
  `PaperLib.Topology.DirectedInverseLimit.subset_maxOpenBelow_of_isOpen`,
  `PaperLib.Topology.DirectedInverseLimit.subset_maxOpenBelow_iff_of_isOpen`,
  `PaperLib.Topology.DirectedInverseLimit.preimage_maxOpenBelow_mono`,
  `PaperLib.Topology.DirectedInverseLimit.directed_preimage_maxOpenBelow`,
  `PaperLib.Topology.DirectedInverseLimit.isTopologicalBasis_preimage_opens`, and
  `PaperLib.Topology.DirectedInverseLimit.iUnion_preimage_maxOpenBelow_eq`: properties of
  `maxOpenBelow`, topological basis of stagewise open pullbacks, and exhaustion of open subsets.
* `PaperLib.Topology.exists_minimal_isClosedProjectiveFamily_le`,
  `PaperLib.Topology.closure_image_eq_of_minimal_isClosedProjectiveFamily`,
  `PaperLib.Topology.isIrreducible_of_minimal_isClosedProjectiveFamily`,
  `PaperLib.Topology.exists_mem_directedInverseLimit_of_isClosed_nonempty`, and
  `PaperLib.Topology.nonempty_directedInverseLimit_of_compact_sober`: Zorn existence of minimal
  closed bonding-invariant families, dense transition images, stagewise irreducibility, and
  existence of coherent threads in compact sober systems.
* `PaperLib.Topology.DirectedInverseLimit.exists_nhdsKer_image_subset_of_compact_sober` and
  `PaperLib.Topology.DirectedInverseLimit.exists_nhdsKer_image_univ_subset_of_compact_sober`:
  open-neighborhood descent for saturations (`nhdsKer`) of projection images in compact sober
  projective systems.
* `PaperLib.Topology.compactSpace_directedInverseLimit_of_sober`,
  `PaperLib.TopCat.compactSpace_of_isLimit_of_compact_sober`, and
  `PaperLib.TopCat.compactSpace_limit_of_compact_sober`: Steenrod's theorem on compactness of
  concrete and categorical directed projective limits of compact sober spaces (without stagewise
  nonemptiness), together with non-Hausdorff Sierpiński and non-sober cofinite sharpness witnesses
  (`PaperLib.Topology.exists_compact_sober_not_t1_directedInverseLimit`,
  `PaperLib.Topology.exists_isEmpty_directedInverseLimit_of_compact_t1`).

## References

* N. E. Steenrod, *Universal Homology Groups*, American Journal of Mathematics **58** (1936),
  661–701, DOI: 10.2307/2371239.
* J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*, Cambridge University Press,
  2013, DOI: 10.1017/cbo9781139524438.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN: 3-88538-006-4.
* Jean Goubault-Larrecq, *A Few Projective Classes of (Non-Hausdorff) Topological Spaces*,
  arXiv:2404.18614 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits Filter Function Set TopologicalSpace Topology

universe u v w

/-! ### 1. Sobriety of Categorical Limits and Concrete Inverse Limits -/

private lemma isGenericPoint_of_eq_iInf_induced
    {X : Type*} [tX : TopologicalSpace X] {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] (p : ∀ i, X → Y i)
    (ht : tX = ⨅ i, (inferInstance : TopologicalSpace (Y i)).induced (p i))
    {C : Set X} (hC : IsIrreducible C) (hC_cl : IsClosed C) {x : X}
    (hx : ∀ i, IsGenericPoint (p i x) (closure (p i '' C))) : IsGenericPoint x C := by
  have hp_cont : ∀ i, Continuous (p i) := fun i ↦ continuous_iff_le_induced.mpr (ht ▸ iInf_le _ i)
  have hnhds : ∀ z : X, 𝓝 z = ⨅ i, Filter.comap (p i) (𝓝 (p i z)) := fun z ↦ by
    have h1 : @nhds X tX z =
        ⨅ i, @nhds X ((inferInstance : TopologicalSpace (Y i)).induced (p i)) z := by
      rw [ht, nhds_iInf]
    simpa only [nhds_induced] using h1
  rw [isGenericPoint_def]
  refine Subset.antisymm ?_ ?_
  · rw [hC_cl.closure_subset_iff, singleton_subset_iff, ← hC_cl.closure_eq, mem_closure_iff_nhds]
    intro U hU; rw [hnhds x] at hU
    obtain ⟨I, hI_fin, V, hV, rfl⟩ := Filter.mem_iInf.mp hU
    have hW_ex : ∀ i : I, ∃ W : Set (Y i.val), IsOpen W ∧ p i.val x ∈ W ∧ p i.val ⁻¹' W ⊆ V i :=
        fun i ↦
      let ⟨T, hT_nhds, hTV⟩ := Filter.mem_comap.mp (hV i)
      let ⟨W, hWT, hW_open, hxW⟩ := mem_nhds_iff.mp hT_nhds
      ⟨W, hW_open, hxW, fun _ ha ↦ hTV (hWT ha)⟩
    choose W hW_open hxW hWV using hW_ex
    have : Fintype I := hI_fin.fintype
    have h_inter : (C ∩ ⋂ i : I, p i.val ⁻¹' W i).Nonempty := by
      classical
      suffices ∀ S : Finset I, (C ∩ ⋂ i ∈ S, p i.val ⁻¹' W i).Nonempty by
        obtain ⟨a, haC, haW⟩ := this Finset.univ
        exact ⟨a, haC, mem_iInter.mpr fun i ↦ (mem_iInter₂.mp haW) i (Finset.mem_univ i)⟩
      intro S; induction S using Finset.induction_on with
      | empty => simpa using hC.nonempty
      | insert j S _ ih =>
        have hOpen_j : IsOpen (p j.val ⁻¹' W j) := (hW_open j).preimage (hp_cont j.val)
        have hOpen_S : IsOpen (⋂ i ∈ S, p i.val ⁻¹' W i) :=
          isOpen_biInter_finset fun i _ ↦ (hW_open i).preimage (hp_cont i.val)
        have hne_j : (C ∩ (p j.val ⁻¹' W j)).Nonempty := by
          obtain ⟨_, ⟨a, haC, rfl⟩, haW⟩ := (closure_inter_open_nonempty_iff (hW_open j)).mp
            (((hx j.val).mem_open_set_iff (hW_open j)).mp (hxW j))
          exact ⟨a, haC, haW⟩
        obtain ⟨a, haC, haJ, haS⟩ := hC.isPreirreducible _ _ hOpen_j hOpen_S hne_j ih
        exact ⟨a, haC, mem_iInter₂.mpr fun k hk ↦
          (Finset.mem_insert.mp hk).elim (· ▸ haJ) ((mem_iInter₂.mp haS) k)⟩
    obtain ⟨a, haC, haW⟩ := h_inter
    exact ⟨a, mem_iInter.mpr fun i ↦ hWV i (mem_iInter.mp haW i), haC⟩
  · intro y hy; rw [← specializes_iff_mem_closure]; change 𝓝 x ≤ 𝓝 y; rw [hnhds x, hnhds y]
    exact iInf_mono fun i ↦ Filter.comap_mono
      ((hx i).specializes (subset_closure (mem_image_of_mem (p i) hy)))

namespace PaperLib.TopCat

private lemma eq_of_isLimit_π_eq {J : Type v} [Category.{w} J] {F : J ⥤ _root_.TopCat.{u}}
    {c : Cone F} (hc : IsLimit c) {x y : c.pt} (h : ∀ j, c.π.app j x = c.π.app j y) :
    x = y := by
  let fx : _root_.TopCat.of (ULift.{u} Unit) ⟶ c.pt := _root_.TopCat.ofHom (ContinuousMap.const _ x)
  let fy : _root_.TopCat.of (ULift.{u} Unit) ⟶ c.pt := _root_.TopCat.ofHom (ContinuousMap.const _ y)
  exact congrArg (fun g : _root_.TopCat.of (ULift.{u} Unit) ⟶ c.pt ↦ g ⟨()⟩)
    (hc.hom_ext (f := fx) (f' := fy) fun j ↦ by ext _; exact h j)

/-- The vertex of any limit cone in `TopCat` over a diagram of $T_0$ spaces is $T_0$. -/
theorem t0Space_of_isLimit {J : Type v} [Category.{w} J] {F : J ⥤ _root_.TopCat.{u}}
    [∀ j, T0Space (F.obj j)] {c : Cone F} (hc : IsLimit c) : T0Space c.pt :=
  ⟨fun _ _ hxy ↦ eq_of_isLimit_π_eq hc fun j ↦ (hxy.map (c.π.app j).hom.continuous).eq⟩

/-- The vertex of any limit cone in `TopCat` over a diagram of sober ($T_0$ and quasi-sober)
spaces is quasi-sober. -/
theorem quasiSober_of_isLimit {J : Type v} [Category.{w} J] {F : J ⥤ _root_.TopCat.{u}}
    [∀ j, QuasiSober (F.obj j)] [∀ j, T0Space (F.obj j)] {c : Cone F} (hc : IsLimit c) :
    QuasiSober c.pt where
  sober {C} hC hC_cl := by
    have h_ex : ∀ j : J, ∃ y : F.obj j, IsGenericPoint y (closure (c.π.app j '' C)) := fun j ↦
      QuasiSober.sober (hC.image (c.π.app j) (c.π.app j).hom.continuous.continuousOn).closure
        isClosed_closure
    choose y hy using h_ex
    have hy_nat : ∀ {i j : J} (φ : i ⟶ j), F.map φ (y i) = y j := fun {i j} φ ↦ by
      have himg := (hy i).image (F.map φ).hom.continuous
      rw [closure_image_closure (F.map φ).hom.continuous, ← image_comp] at himg
      have hcomp : (F.map φ ∘ c.π.app i) = c.π.app j := by
        ext a
        exact ConcreteCategory.congr_hom (c.w φ) a
      exact (hcomp ▸ himg).eq (hy j)
    let cy : Cone F :=
      { pt := _root_.TopCat.of (ULift.{u} Unit)
        π :=
          { app := fun j ↦ _root_.TopCat.ofHom (ContinuousMap.const _ (y j))
            naturality := fun _ _ φ ↦ by ext _; exact (hy_nat φ).symm } }
    let x₀ : c.pt := hc.lift cy ⟨()⟩
    have hx₀ : ∀ j : J, c.π.app j x₀ = y j := fun j ↦
      ConcreteCategory.congr_hom (hc.fac cy j) ⟨()⟩
    exact ⟨x₀, isGenericPoint_of_eq_iInf_induced (fun j (a : c.pt) ↦ c.π.app j a)
      (_root_.TopCat.induced_of_isLimit c hc) hC hC_cl fun j ↦ hx₀ j ▸ hy j⟩

end PaperLib.TopCat

namespace PaperLib.TopologicalSpace

/-- The object property on `TopCat.{u}` cutting out the sober ($T_0$ and quasi-sober)
topological spaces. -/
@[expose] def soberProperty : ObjectProperty _root_.TopCat.{u} :=
  fun X ↦ QuasiSober X ∧ T0Space X

/-- Definitional unfolding of `PaperLib.TopologicalSpace.soberProperty`. -/
lemma soberProperty_def (X : _root_.TopCat.{u}) :
    soberProperty X ↔ QuasiSober X ∧ T0Space X := Iff.rfl

@[simp, grind =]
lemma soberProperty_apply (X : _root_.TopCat.{u}) :
    soberProperty X ↔ QuasiSober X ∧ T0Space X := Iff.rfl

/-- Sobriety is invariant under homeomorphisms, so `PaperLib.TopologicalSpace.soberProperty` is
closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsSoberProperty :
    (soberProperty.{u}).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨hQS, hT0⟩
    have : QuasiSober _ := hQS
    have : T0Space _ := hT0
    let h := _root_.TopCat.homeoOfIso e
    exact ⟨h.symm.isOpenEmbedding.quasiSober, h.symm.isEmbedding.t0Space⟩

/-- The full subcategory of sober spaces in `TopCat.{u}` is closed under limits of any shape. -/
instance instIsClosedUnderLimitsOfShapeSoberProperty (J : Type v) [Category.{w} J] :
    (soberProperty.{u}).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have : ∀ j, QuasiSober (p.diag.obj j) := fun j ↦ (p.prop_diag_obj j).1
    have : ∀ j, T0Space (p.diag.obj j) := fun j ↦ (p.prop_diag_obj j).2
    exact ⟨PaperLib.TopCat.quasiSober_of_isLimit p.isLimit,
      PaperLib.TopCat.t0Space_of_isLimit p.isLimit⟩

end PaperLib.TopologicalSpace

namespace PaperLib.Topology

section SoberDirectedInverseLimit

variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
  {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}

namespace DirectedInverseLimit

/-- The inverse limit of a family of $T_0$ spaces over a preorder is $T_0$. -/
instance instT0Space [∀ γ, TopologicalSpace (P γ)] [∀ γ, T0Space (P γ)] :
    T0Space (_root_.Topology.DirectedInverseLimit P f) :=
  _root_.Topology.DirectedInverseLimit.isEmbedding_val.t0Space

private lemma eq_iInf_induced_proj [∀ γ, TopologicalSpace (P γ)] :
    (inferInstance : TopologicalSpace (_root_.Topology.DirectedInverseLimit P f)) =
      ⨅ γ : Γ, (inferInstance : TopologicalSpace (P γ)).induced
        (_root_.Topology.DirectedInverseLimit.proj γ) := by
  refine _root_.Topology.DirectedInverseLimit.isInducing_val.eq_induced.trans ?_
  change (⨅ γ : Γ,
      (inferInstance : TopologicalSpace (P γ)).induced (fun x : ∀ δ, P δ ↦ x γ)).induced
      Subtype.val = _
  rw [induced_iInf]
  refine iInf_congr fun γ ↦ ?_
  rw [induced_compose]
  rfl

end DirectedInverseLimit

/-- The inverse limit of a continuous inverse system of sober ($T_0$ and quasi-sober) spaces over
a preorder is quasi-sober (and hence sober together with
`PaperLib.Topology.DirectedInverseLimit.instT0Space`). -/
theorem quasiSober_directedInverseLimit [∀ γ, TopologicalSpace (P γ)]
    [∀ γ, QuasiSober (P γ)] [∀ γ, T0Space (P γ)]
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    QuasiSober (_root_.Topology.DirectedInverseLimit P f) where
  sober {C} hC hC_cl := by
    have h_ex : ∀ γ : Γ,
        ∃ y : P γ, IsGenericPoint y
          (closure (_root_.Topology.DirectedInverseLimit.proj γ '' C)) := fun γ ↦
      QuasiSober.sober
        (hC.image _ (_root_.Topology.DirectedInverseLimit.continuous_proj γ).continuousOn).closure
        isClosed_closure
    choose y hy using h_ex
    have hy_mem : y ∈ _root_.Topology.DirectedInverseLimitSet P f := by
      rw [_root_.Topology.mem_directedInverseLimitSet_iff]
      intro γ₁ γ₂ h
      have himg := (hy γ₂).image (hf_cont h)
      rw [closure_image_closure (hf_cont h), ← image_comp] at himg
      have hcomp :
          (f h ∘ _root_.Topology.DirectedInverseLimit.proj (P := P) (f := f) γ₂) '' C =
            _root_.Topology.DirectedInverseLimit.proj (P := P) (f := f) γ₁ '' C := by
        refine image_congr fun z _ ↦ ?_
        simp only [Function.comp_apply, _root_.Topology.DirectedInverseLimit.proj_apply]
        exact z.bond h
      exact (hcomp ▸ himg).eq (hy γ₁)
    let x₀ : _root_.Topology.DirectedInverseLimit P f := ⟨y, hy_mem⟩
    have hx₀ : ∀ γ : Γ, _root_.Topology.DirectedInverseLimit.proj γ x₀ = y γ := fun _ ↦ rfl
    exact ⟨x₀, isGenericPoint_of_eq_iInf_induced
      (fun γ ↦ _root_.Topology.DirectedInverseLimit.proj (P := P) (f := f) γ)
      DirectedInverseLimit.eq_iInf_induced_proj hC hC_cl fun γ ↦ hx₀ γ ▸ hy γ⟩

end SoberDirectedInverseLimit

/-! ### 2. Directed Open-Union Decomposition on `Topology.DirectedInverseLimit` -/

namespace DirectedInverseLimit

section MaxOpenBelow

variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
  {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
  [∀ γ, TopologicalSpace (P γ)]

/-- For a subset $U \subseteq \varprojlim_{\gamma \in \Gamma} P_\gamma$ and an index
$\gamma \in \Gamma$, `maxOpenBelow U γ` is the largest open subset $V \subseteq P_\gamma$ whose
projection preimage $\pi_\gamma^{-1}(V)$ is contained in $U$. -/
@[expose] def maxOpenBelow (U : Set (_root_.Topology.DirectedInverseLimit P f)) (γ : Γ) :
    Set (P γ) :=
  ⋃₀ {V : Set (P γ) | IsOpen V ∧ _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' V ⊆ U}

/-- Definitional unfolding of `PaperLib.Topology.DirectedInverseLimit.maxOpenBelow`. -/
lemma maxOpenBelow_def (U : Set (_root_.Topology.DirectedInverseLimit P f)) (γ : Γ) :
    maxOpenBelow U γ =
      ⋃₀ {V : Set (P γ) | IsOpen V ∧ _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' V ⊆ U} :=
  rfl

@[grind =]
lemma mem_maxOpenBelow_iff {U : Set (_root_.Topology.DirectedInverseLimit P f)} {γ : Γ} {y : P γ} :
    y ∈ maxOpenBelow U γ ↔
      ∃ V : Set (P γ),
        (IsOpen V ∧ _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' V ⊆ U) ∧ y ∈ V :=
  mem_sUnion

/-- Every `maxOpenBelow U γ` is open in $P_\gamma$. -/
theorem isOpen_maxOpenBelow (U : Set (_root_.Topology.DirectedInverseLimit P f)) (γ : Γ) :
    IsOpen (maxOpenBelow U γ) :=
  isOpen_sUnion fun _ hV ↦ hV.1

/-- The projection preimage of `maxOpenBelow U γ` is contained in $U$. -/
theorem preimage_maxOpenBelow_subset (U : Set (_root_.Topology.DirectedInverseLimit P f)) (γ : Γ) :
    _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' maxOpenBelow U γ ⊆ U := by
  rw [maxOpenBelow_def, preimage_sUnion]
  exact iUnion₂_subset fun _ hV ↦ hV.2

/-- Every open subset $V \subseteq P_\gamma$ satisfying $\pi_\gamma^{-1}(V) \subseteq U$ is
contained in `maxOpenBelow U γ`. -/
theorem subset_maxOpenBelow_of_isOpen {U : Set (_root_.Topology.DirectedInverseLimit P f)} {γ : Γ}
    {V : Set (P γ)} (hV : IsOpen V)
    (hVU : _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' V ⊆ U) :
    V ⊆ maxOpenBelow U γ :=
  subset_sUnion_of_mem ⟨hV, hVU⟩

/-- Universal property of `maxOpenBelow U γ` among open subsets of $P_\gamma$: for open
$V \subseteq P_\gamma$, $V \subseteq \mathrm{maxOpenBelow}(U, \gamma)$ if and only if
$\pi_\gamma^{-1}(V) \subseteq U$. -/
theorem subset_maxOpenBelow_iff_of_isOpen {U : Set (_root_.Topology.DirectedInverseLimit P f)}
    {γ : Γ} {V : Set (P γ)} (hV : IsOpen V) :
    V ⊆ maxOpenBelow U γ ↔ _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' V ⊆ U :=
  ⟨fun h ↦ (preimage_mono h).trans (preimage_maxOpenBelow_subset U γ),
    subset_maxOpenBelow_of_isOpen hV⟩

/-- In a continuous inverse system over a preorder, the pullbacks
$\pi_\gamma^{-1}(\mathrm{maxOpenBelow}(U, \gamma))$ are monotone in $\gamma$. -/
theorem preimage_maxOpenBelow_mono
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (U : Set (_root_.Topology.DirectedInverseLimit P f)) :
    Monotone (fun γ : Γ ↦
      _root_.Topology.DirectedInverseLimit.proj (P := P) (f := f) γ ⁻¹' maxOpenBelow U γ) := by
  intro γ₁ γ₂ h
  have hsub : f h ⁻¹' maxOpenBelow U γ₁ ⊆ maxOpenBelow U γ₂ := by
    refine subset_maxOpenBelow_of_isOpen
      ((isOpen_maxOpenBelow U γ₁).preimage (hf_cont h)) fun x hx ↦ ?_
    apply preimage_maxOpenBelow_subset U γ₁
    rw [mem_preimage, _root_.Topology.DirectedInverseLimit.proj_apply, ← x.bond h]
    exact hx
  intro x hx
  have hx' : x ∈ _root_.Topology.DirectedInverseLimit.proj (P := P) (f := f) γ₂ ⁻¹'
      (f h ⁻¹' maxOpenBelow U γ₁) := by
    change f h (x.val γ₂) ∈ maxOpenBelow U γ₁
    rwa [x.bond h]
  exact preimage_mono hsub hx'

/-- In a continuous inverse system over a directed preorder, the family of pullbacks
$(\pi_\gamma^{-1}(\mathrm{maxOpenBelow}(U, \gamma)))_{\gamma \in \Gamma}$ is upward-directed under
inclusion. -/
theorem directed_preimage_maxOpenBelow [IsDirectedOrder Γ]
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (U : Set (_root_.Topology.DirectedInverseLimit P f)) :
    Directed (· ⊆ ·) (fun γ : Γ ↦
      _root_.Topology.DirectedInverseLimit.proj (P := P) (f := f) γ ⁻¹' maxOpenBelow U γ) :=
  (preimage_maxOpenBelow_mono hf_cont U).directed_le

/-- In a continuous inverse system over a nonempty directed preorder, the projection preimages
$\pi_\gamma^{-1}(V)$ of stagewise open subsets $V \subseteq P_\gamma$ form a topological basis of
`Topology.DirectedInverseLimit P f`. -/
theorem isTopologicalBasis_preimage_opens [Nonempty Γ] [IsDirectedOrder Γ]
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    IsTopologicalBasis
      {W : Set (_root_.Topology.DirectedInverseLimit P f) |
        ∃ (γ : Γ) (V : Set (P γ)),
          IsOpen V ∧ W = _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' V} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨γ, V, hV, rfl⟩
    exact hV.preimage (_root_.Topology.DirectedInverseLimit.continuous_proj γ)
  · intro x U hxU hU
    obtain ⟨W, hW_open, rfl⟩ := _root_.Topology.DirectedInverseLimit.isInducing_val.isOpen_iff.mp hU
    obtain ⟨I, V, hV, hIVW⟩ := isOpen_pi_iff.mp hW_open x.val hxU
    obtain ⟨k, hk⟩ := I.exists_le
    let Vk : Set (P k) := ⋂ γ : I, f (hk γ.val γ.property) ⁻¹' V γ.val
    have hVk_open : IsOpen Vk :=
      isOpen_iInter_of_finite fun γ : I ↦ (hV γ.val γ.property).1.preimage (hf_cont
          (hk γ.val γ.property))
    refine ⟨_root_.Topology.DirectedInverseLimit.proj k ⁻¹' Vk, ⟨k, Vk, hVk_open, rfl⟩, ?_, ?_⟩
    · refine mem_iInter.mpr fun γ ↦ ?_
      change f (hk γ.val γ.property) (x.val k) ∈ V γ.val
      rw [x.bond (hk γ.val γ.property)]
      exact (hV γ.val γ.property).2
    · intro z hz
      apply hIVW
      intro γ hγ
      have hzγ : f (hk γ hγ) (z.val k) ∈ V γ := mem_iInter.mp hz ⟨γ, hγ⟩
      rwa [z.bond (hk γ hγ)] at hzγ

/-- Every open subset $U$ of a continuous directed inverse limit over a nonempty directed preorder
decomposes as the directed union $\bigcup_{\gamma \in \Gamma}
\pi_\gamma^{-1}(\mathrm{maxOpenBelow}(U, \gamma))$. -/
theorem iUnion_preimage_maxOpenBelow_eq [Nonempty Γ] [IsDirectedOrder Γ]
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    {U : Set (_root_.Topology.DirectedInverseLimit P f)} (hU : IsOpen U) :
    (⋃ γ : Γ, _root_.Topology.DirectedInverseLimit.proj γ ⁻¹' maxOpenBelow U γ) = U := by
  refine Subset.antisymm (iUnion_subset (preimage_maxOpenBelow_subset U)) fun x hxU ↦ ?_
  obtain ⟨_, ⟨γ, V, hV, rfl⟩, hxV, hVU⟩ :=
    (isTopologicalBasis_preimage_opens hf_cont).isOpen_iff.mp hU x hxU
  exact mem_iUnion.mpr ⟨γ, subset_maxOpenBelow_of_isOpen hV hVU hxV⟩

end MaxOpenBelow

end DirectedInverseLimit

/-! ### 3. Minimal Closed Projective Families, Open-Neighborhood Descent, and Steenrod's Theorem -/

section MinimalClosedProjectiveFamilies

variable {Γ : Type*} [Preorder Γ] {Q : Γ → Type*} [∀ γ, TopologicalSpace (Q γ)]

/-- A family $K = (K_\gamma)_{\gamma \in \Gamma}$ of subsets $K_\gamma \subseteq Q_\gamma$ is a
closed nonempty bonding-invariant projective family for $f$ if every $K_\gamma$ is closed and
nonempty and $f_{\gamma_1 \le \gamma_2}(K_{\gamma_2}) \subseteq K_{\gamma_1}$ whenever
$\gamma_1 \le \gamma_2$. -/
@[expose] def IsClosedProjectiveFamily (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁)
    (K : ∀ γ, Set (Q γ)) : Prop :=
  (∀ γ, IsClosed (K γ)) ∧ (∀ γ, (K γ).Nonempty) ∧
    ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h '' K γ₂ ⊆ K γ₁

/-- Definitional unfolding of `PaperLib.Topology.IsClosedProjectiveFamily`. -/
lemma isClosedProjectiveFamily_def (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁)
    (K : ∀ γ, Set (Q γ)) :
    IsClosedProjectiveFamily f K ↔
      (∀ γ, IsClosed (K γ)) ∧ (∀ γ, (K γ).Nonempty) ∧
        ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h '' K γ₂ ⊆ K γ₁ := Iff.rfl

@[grind =]
lemma isClosedProjectiveFamily_iff {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
    {K : ∀ γ, Set (Q γ)} :
    IsClosedProjectiveFamily f K ↔
      (∀ γ, IsClosed (K γ)) ∧ (∀ γ, (K γ).Nonempty) ∧
        ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h '' K γ₂ ⊆ K γ₁ := Iff.rfl

/-- In a projective system of compact spaces, every closed nonempty bonding-invariant family $K_0$
contains a componentwise inclusion-minimal closed nonempty bonding-invariant family $M \le K_0$. -/
theorem exists_minimal_isClosedProjectiveFamily_le [∀ γ, CompactSpace (Q γ)]
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁} {K₀ : ∀ γ, Set (Q γ)}
    (hK₀ : IsClosedProjectiveFamily f K₀) :
    ∃ M : ∀ γ, Set (Q γ), M ≤ K₀ ∧ Minimal (IsClosedProjectiveFamily f) M := by
  refine zorn_ge_nonempty₀ {K | IsClosedProjectiveFamily f K} ?_ K₀ hK₀
  intro c hcs hc K₁ hK₁c
  have : Nonempty c := ⟨⟨K₁, hK₁c⟩⟩
  let L : ∀ γ, Set (Q γ) := fun γ ↦ ⋂ k : c, k.val γ
  have hL_closed : ∀ γ, IsClosed (L γ) := fun γ ↦
    isClosed_iInter fun k ↦ (hcs k.property).1 γ
  have hL_ne : ∀ γ, (L γ).Nonempty := fun γ ↦ by
    have hdir : Directed (· ⊇ ·) (fun k : c ↦ k.val γ) := by
      intro k₁ k₂
      by_cases hkeq : k₁ = k₂
      · subst hkeq
        exact ⟨k₁, Subset.rfl, Subset.rfl⟩
      · rcases hc k₁.property k₂.property (Subtype.coe_ne_coe.mpr hkeq) with hle | hle
        · exact ⟨k₂, hle γ, Subset.rfl⟩
        · exact ⟨k₁, Subset.rfl, hle γ⟩
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun k : c ↦ k.val γ) hdir (fun k ↦ (hcs k.property).2.1 γ)
      (fun k ↦ ((hcs k.property).1 γ).isCompact) (fun k ↦ (hcs k.property).1 γ)
  have hL_maps : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h '' L γ₂ ⊆ L γ₁ := by
    rintro γ₁ γ₂ h _ ⟨z, hz, rfl⟩
    exact mem_iInter.mpr fun k ↦ (hcs k.property).2.2 h (mem_image_of_mem (f h)
        (mem_iInter.mp hz k))
  exact ⟨L, ⟨hL_closed, hL_ne, hL_maps⟩, fun K hKc γ ↦ iInter_subset (fun k : c ↦ k.val γ) ⟨K, hKc⟩⟩

section MinimalProperties

variable [IsDirectedOrder Γ] [∀ γ, CompactSpace (Q γ)]
  {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}

/-- Every minimal closed nonempty bonding-invariant family $M$ in a continuous functorial
projective system of compact spaces over a directed preorder satisfies
$\overline{f_{i \le j}(M_j)} = M_i$ for all $i \le j$. -/
theorem closure_image_eq_of_minimal_isClosedProjectiveFamily
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    {M : ∀ γ, Set (Q γ)} (hM : Minimal (IsClosedProjectiveFamily f) M)
    {i j : Γ} (hij : i ≤ j) :
    closure (f hij '' M j) = M i := by
  let M' : ∀ γ, Set (Q γ) := fun γ ↦ ⋂ k : {k : Γ // γ ≤ k}, closure (f k.property '' M k.val)
  have hM'_closed : ∀ γ, IsClosed (M' γ) := fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure
  have hM'_ne : ∀ γ, (M' γ).Nonempty := fun γ ↦ by
    have : Nonempty {k : Γ // γ ≤ k} := ⟨⟨γ, le_rfl⟩⟩
    have hdir : Directed (· ⊇ ·) (fun k : {k : Γ // γ ≤
        k} ↦ closure (f k.property '' M k.val)) := by
      intro k₁ k₂
      obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge k₁.val k₂.val
      let km : {k : Γ // γ ≤ k} := ⟨m, k₁.property.trans hm₁⟩
      refine ⟨km, closure_mono ?_, closure_mono ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [hf_comp k₁.property hm₁ z]
        exact mem_image_of_mem (f k₁.property) (hM.1.2.2 hm₁ (mem_image_of_mem (f hm₁) hz))
      · rintro _ ⟨z, hz, rfl⟩
        have h_eq : f km.property z = f (k₂.property.trans hm₂) z := rfl
        rw [h_eq, hf_comp k₂.property hm₂ z]
        exact mem_image_of_mem (f k₂.property) (hM.1.2.2 hm₂ (mem_image_of_mem (f hm₂) hz))
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun k : {k : Γ // γ ≤ k} ↦ closure (f k.property '' M k.val)) hdir
      (fun k ↦ ((hM.1.2.1 k.val).image (f k.property)).closure)
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  have hM'_maps : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h '' M' γ₂ ⊆ M' γ₁ := by
    rintro γ₁ γ₂ h _ ⟨y, hy, rfl⟩
    refine mem_iInter.mpr fun k ↦ ?_
    obtain ⟨m, hm₂, hmk⟩ := exists_ge_ge γ₂ k.val
    have hym : y ∈ closure (f hm₂ '' M m) := mem_iInter.mp hy ⟨m, hm₂⟩
    have himg : f h y ∈ closure (f h '' (f hm₂ '' M m)) :=
      image_closure_subset_closure_image (hf_cont h) (mem_image_of_mem (f h) hym)
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← hf_comp h hm₂ z]
    have h_eq : f (h.trans hm₂) z = f (k.property.trans hmk) z := rfl
    rw [h_eq, hf_comp k.property hmk z]
    exact mem_image_of_mem (f k.property) (hM.1.2.2 hmk (mem_image_of_mem (f hmk) hz))
  have hM'_le : M' ≤ M := fun γ ↦
    (iInter_subset (fun k : {k : Γ // γ ≤ k} ↦ closure (f k.property '' M k.val)) ⟨γ, le_rfl⟩).trans
      ((hM.1.1 γ).closure_subset_iff.mpr (hM.1.2.2 le_rfl))
  have hM'_eq : M' = M := hM.eq_of_le ⟨hM'_closed, hM'_ne, hM'_maps⟩ hM'_le
  refine Subset.antisymm ((hM.1.1 i).closure_subset_iff.mpr (hM.1.2.2 hij)) ?_
  calc
    M i = M' i := (congrFun hM'_eq i).symm
    _ ⊆ closure (f hij '' M j) :=
      iInter_subset (fun k : {k : Γ // i ≤ k} ↦ closure (f k.property '' M k.val)) ⟨j, hij⟩

private lemma subset_of_forall_preimage_inter_nonempty
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    {M : ∀ γ, Set (Q γ)} (hM : Minimal (IsClosedProjectiveFamily f) M)
    {i₀ : Γ} {A : Set (Q i₀)} (hA : IsClosed A)
    (hA_ne : ∀ (k : Γ) (hk : i₀ ≤ k), (f hk ⁻¹' A ∩ M k).Nonempty) :
    M i₀ ⊆ A := by
  let Idx (γ : Γ) := {k : Γ // i₀ ≤ k ∧ γ ≤ k}
  let S : ∀ {γ : Γ} (k : Idx γ), Set (Q k.val) := fun k ↦ f k.property.1 ⁻¹' A ∩ M k.val
  let N : ∀ γ, Set (Q γ) := fun γ ↦ ⋂ k : Idx γ, closure (f k.property.2 '' S k)
  have hIdx_ne : ∀ γ : Γ, Nonempty (Idx γ) := fun γ ↦
    let ⟨k, hk₀, hkγ⟩ := exists_ge_ge i₀ γ
    ⟨⟨k, hk₀, hkγ⟩⟩
  have hN_closed : ∀ γ, IsClosed (N γ) := fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure
  have hN_ne : ∀ γ, (N γ).Nonempty := fun γ ↦ by
    have hdir : Directed (· ⊇ ·) (fun k : Idx γ ↦ closure (f k.property.2 '' S k)) := by
      intro k₁ k₂
      obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge k₁.val k₂.val
      let km : Idx γ := ⟨m, k₁.property.1.trans hm₁, k₁.property.2.trans hm₁⟩
      refine ⟨km, closure_mono ?_, closure_mono ?_⟩
      · rintro _ ⟨z, ⟨hzA, hzM⟩, rfl⟩
        rw [hf_comp k₁.property.2 hm₁ z]
        refine mem_image_of_mem (f k₁.property.2) ⟨?_, hM.1.2.2 hm₁ (mem_image_of_mem (f hm₁) hzM)⟩
        change f k₁.property.1 (f hm₁ z) ∈ A
        rwa [← hf_comp k₁.property.1 hm₁ z]
      · rintro _ ⟨z, ⟨hzA, hzM⟩, rfl⟩
        have h_eq : f km.property.2 z = f (k₂.property.2.trans hm₂) z := rfl
        rw [h_eq, hf_comp k₂.property.2 hm₂ z]
        refine mem_image_of_mem (f k₂.property.2) ⟨?_, hM.1.2.2 hm₂ (mem_image_of_mem (f hm₂) hzM)⟩
        change f k₂.property.1 (f hm₂ z) ∈ A
        have h_eq₀ : f (k₂.property.1.trans hm₂) z = f km.property.1 z := rfl
        rw [← hf_comp k₂.property.1 hm₂ z, h_eq₀]
        exact hzA
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun k : Idx γ ↦ closure (f k.property.2 '' S k)) hdir
      (fun k ↦ ((hA_ne k.val k.property.1).image (f k.property.2)).closure)
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  have hN_maps : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h '' N γ₂ ⊆ N γ₁ := by
    rintro γ₁ γ₂ h _ ⟨y, hy, rfl⟩
    refine mem_iInter.mpr fun k ↦ ?_
    obtain ⟨m, hm₂, hmk⟩ := exists_ge_ge γ₂ k.val
    let km : Idx γ₂ := ⟨m, k.property.1.trans hmk, hm₂⟩
    have hym : y ∈ closure (f km.property.2 '' S km) := mem_iInter.mp hy km
    have himg : f h y ∈ closure (f h '' (f km.property.2 '' S km)) :=
      image_closure_subset_closure_image (hf_cont h) (mem_image_of_mem (f h) hym)
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨z, ⟨hzA, hzM⟩, rfl⟩, rfl⟩
    rw [← hf_comp h km.property.2 z]
    have h_eq : f (h.trans km.property.2) z = f (k.property.2.trans hmk) z := rfl
    rw [h_eq, hf_comp k.property.2 hmk z]
    refine mem_image_of_mem (f k.property.2) ⟨?_, hM.1.2.2 hmk (mem_image_of_mem (f hmk) hzM)⟩
    change f k.property.1 (f hmk z) ∈ A
    rwa [← hf_comp k.property.1 hmk z]
  have hN_le : N ≤ M := fun γ ↦ by
    obtain ⟨k⟩ := hIdx_ne γ
    refine (iInter_subset (fun k' : Idx γ ↦ closure (f k'.property.2 '' S k')) k).trans ?_
    refine (closure_mono (image_mono inter_subset_right)).trans ?_
    exact (hM.1.1 γ).closure_subset_iff.mpr (hM.1.2.2 k.property.2)
  have hN_eq : N = M := hM.eq_of_le ⟨hN_closed, hN_ne, hN_maps⟩ hN_le
  have hsub₀ : M i₀ ⊆ closure (f le_rfl '' (f le_rfl ⁻¹' A ∩ M i₀)) := by
    calc
      M i₀ = N i₀ := (congrFun hN_eq i₀).symm
      _ ⊆ closure (f le_rfl '' (f le_rfl ⁻¹' A ∩ M i₀)) :=
        iInter_subset (fun k : Idx i₀ ↦ closure (f k.property.2 '' S k)) ⟨i₀, le_rfl, le_rfl⟩
  have himg_eq : f le_rfl '' (f le_rfl ⁻¹' A ∩ M i₀) = A ∩ M i₀ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hzA, hzM⟩, rfl⟩
      exact ⟨hzA, (hf_id i₀ z).symm ▸ hzM⟩
    · rintro z ⟨hzA, hzM⟩
      refine ⟨z, ⟨?_, hzM⟩, hf_id i₀ z⟩
      change f le_rfl z ∈ A
      rwa [hf_id i₀ z]
  rw [himg_eq, (hA.inter (hM.1.1 i₀)).closure_eq] at hsub₀
  exact hsub₀.trans inter_subset_left

/-- Every stage $M_{i_0}$ of a minimal closed nonempty bonding-invariant family $M$ in a continuous
functorial projective system of compact spaces over a directed preorder is irreducible. -/
theorem isIrreducible_of_minimal_isClosedProjectiveFamily
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    {M : ∀ γ, Set (Q γ)} (hM : Minimal (IsClosedProjectiveFamily f) M) (i₀ : Γ) :
    IsIrreducible (M i₀) := by
  refine ⟨hM.1.2.1 i₀, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro A B hA hB hAB
  by_cases hA_all : ∀ (k : Γ) (hk : i₀ ≤ k), (f hk ⁻¹' A ∩ M k).Nonempty
  · exact Or.inl (subset_of_forall_preimage_inter_nonempty hf_id hf_comp hf_cont hM hA hA_all)
  · refine Or.inr (subset_of_forall_preimage_inter_nonempty hf_id hf_comp hf_cont hM hB ?_)
    push Not at hA_all
    obtain ⟨k₁, hk₁, hA_emp⟩ := hA_all
    intro k₂ hk₂
    by_contra hB_emp
    rw [not_nonempty_iff_eq_empty] at hB_emp
    obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge k₁ k₂
    obtain ⟨z, hzM⟩ := hM.1.2.1 m
    have hz₀ : f (hk₁.trans hm₁) z ∈ A ∪ B :=
      hAB (hM.1.2.2 (hk₁.trans hm₁) (mem_image_of_mem _ hzM))
    rcases hz₀ with hzA | hzB
    · have hmA : f hm₁ z ∈ f hk₁ ⁻¹' A ∩ M k₁ := by
        refine ⟨?_, hM.1.2.2 hm₁ (mem_image_of_mem _ hzM)⟩
        change f hk₁ (f hm₁ z) ∈ A
        rwa [← hf_comp hk₁ hm₁ z]
      exact (hA_emp ▸ hmA : f hm₁ z ∈ (∅ : Set (Q k₁)))
    · have hmB : f hm₂ z ∈ f hk₂ ⁻¹' B ∩ M k₂ := by
        refine ⟨?_, hM.1.2.2 hm₂ (mem_image_of_mem _ hzM)⟩
        change f hk₂ (f hm₂ z) ∈ B
        have h_eq : f (hk₂.trans hm₂) z = f (hk₁.trans hm₁) z := rfl
        rw [← hf_comp hk₂ hm₂ z, h_eq]
        exact hzB
      exact (hB_emp ▸ hmB : f hm₂ z ∈ (∅ : Set (Q k₂)))

end MinimalProperties

end MinimalClosedProjectiveFamilies

section SteenrodConcrete

variable {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ]
  {Q : Γ → Type*} {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁}
  [∀ γ, TopologicalSpace (Q γ)] [∀ γ, CompactSpace (Q γ)]
  [∀ γ, QuasiSober (Q γ)] [∀ γ, T0Space (Q γ)]

/-- In a continuous functorial projective system of compact sober spaces over a directed preorder,
every family $K_0 = (K_{0,\gamma})_{\gamma \in \Gamma}$ of nonempty closed subsets satisfying
$f_{\gamma_1 \le \gamma_2}(K_{0,\gamma_2}) \subseteq K_{0,\gamma_1}$ admits a coherent thread
$x \in \varprojlim_{\gamma \in \Gamma} Q_\gamma$ with $x_\gamma \in K_{0,\gamma}$ for all
$\gamma \in \Gamma$. -/
theorem exists_mem_directedInverseLimit_of_isClosed_nonempty
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    {K₀ : ∀ γ, Set (Q γ)}
    (hK_closed : ∀ γ, IsClosed (K₀ γ))
    (hK_nonempty : ∀ γ, (K₀ γ).Nonempty)
    (hK_maps : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h '' K₀ γ₂ ⊆ K₀ γ₁) :
    ∃ x : _root_.Topology.DirectedInverseLimit Q f, ∀ γ, x.val γ ∈ K₀ γ := by
  obtain ⟨M, hMK₀, hM⟩ :=
    exists_minimal_isClosedProjectiveFamily_le ⟨hK_closed, hK_nonempty, hK_maps⟩
  have h_gen : ∀ γ : Γ, ∃ x : Q γ, IsGenericPoint x (M γ) := fun γ ↦
    QuasiSober.sober
      (isIrreducible_of_minimal_isClosedProjectiveFamily hf_id hf_comp hf_cont hM γ)
      (hM.1.1 γ)
  choose x hx using h_gen
  have hx_mem : x ∈ _root_.Topology.DirectedInverseLimitSet Q f := by
    rw [_root_.Topology.mem_directedInverseLimitSet_iff]
    intro γ₁ γ₂ h
    have himg := (hx γ₂).image (hf_cont h)
    rw [closure_image_eq_of_minimal_isClosedProjectiveFamily hf_comp hf_cont hM h] at himg
    exact himg.eq (hx γ₁)
  exact ⟨⟨x, hx_mem⟩, fun γ ↦ hMK₀ γ (hx γ).mem⟩

/-- The directed inverse limit of a continuous functorial projective system of nonempty compact
sober spaces over a directed preorder is nonempty. -/
theorem nonempty_directedInverseLimit_of_compact_sober [∀ γ, Nonempty (Q γ)]
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    Nonempty (_root_.Topology.DirectedInverseLimit Q f) := by
  obtain ⟨x, _⟩ := exists_mem_directedInverseLimit_of_isClosed_nonempty hf_id hf_comp hf_cont
    (K₀ := fun _ ↦ univ) (fun _ ↦ isClosed_univ) (fun _ ↦ univ_nonempty)
    (fun _ _ _ ↦ subset_univ _)
  exact ⟨x⟩

namespace DirectedInverseLimit

/-- Open-neighborhood descent on a compact sober projective limit: for every index $i \in \Gamma$
and every open subset $U \subseteq Q_i$ containing the saturation
$\mathrm{nhdsKer}(\mathrm{range}(\pi_i))$ of the projection image, there exists $j \in \Gamma$ with
$i \le j$ such that $\mathrm{nhdsKer}(\mathrm{range}(f_{i \le j})) \subseteq U$. -/
theorem exists_nhdsKer_image_subset_of_compact_sober
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (i : Γ) {U : Set (Q i)} (hU : IsOpen U)
    (hU_proj :
      nhdsKer (range (_root_.Topology.DirectedInverseLimit.proj (P := Q) (f := f) i)) ⊆ U) :
    ∃ j : Γ, ∃ hij : i ≤ j, nhdsKer (range (f hij)) ⊆ U := by
  by_contra! h_contra
  let Γ' : Set Γ := {j : Γ | i ≤ j}
  have : IsDirectedOrder Γ' :=
    ⟨fun j₁ j₂ ↦
      let ⟨k, hk₁, hk₂⟩ := exists_ge_ge j₁.val j₂.val
      ⟨⟨k, j₁.property.trans hk₁⟩, hk₁, hk₂⟩⟩
  have h_cof : ∀ γ : Γ, ∃ γ' ∈ Γ', γ ≤ γ' := fun γ ↦
    let ⟨k, hik, hγk⟩ := exists_ge_ge i γ
    ⟨k, hik, hγk⟩
  let C : ∀ j : Γ', Set (Q j.val) := fun j ↦ f j.property ⁻¹' Uᶜ
  have hC_closed : ∀ j : Γ', IsClosed (C j) := fun j ↦
    hU.isClosed_compl.preimage (hf_cont j.property)
  have : ∀ j : Γ', CompactSpace (C j) := fun j ↦
    isCompact_iff_compactSpace.mp (hC_closed j).isCompact
  have : ∀ j : Γ', QuasiSober (C j) := fun j ↦
    (hC_closed j).isClosedEmbedding_subtypeVal.quasiSober
  have : ∀ j : Γ', Nonempty (C j) := fun j ↦ by
    have hnot : ¬ range (f j.property) ⊆ U := fun hsub ↦
      h_contra j.val j.property (hU.nhdsKer_subset.mpr hsub)
    obtain ⟨_, ⟨z, rfl⟩, hzU⟩ := not_subset.mp hnot
    exact ⟨⟨z, hzU⟩⟩
  let g : ∀ ⦃j₁ j₂ : Γ'⦄, j₁ ≤ j₂ → C j₂ → C j₁ := fun ⦃j₁ j₂⦄ h y ↦
    ⟨f h y.val, by
      change f j₁.property (f h y.val) ∈ Uᶜ
      rw [← hf_comp j₁.property h y.val]
      exact y.property⟩
  have hg_id : ∀ (j : Γ') (y : C j), g le_rfl y = y := fun j y ↦
    Subtype.ext (hf_id j.val y.val)
  have hg_comp : ∀ ⦃j₁ j₂ j₃ : Γ'⦄ (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (y : C j₃),
      g (h₁₂.trans h₂₃) y = g h₁₂ (g h₂₃ y) := fun _ _ _ h₁₂ h₂₃ y ↦
    Subtype.ext (hf_comp h₁₂ h₂₃ y.val)
  have hg_cont : ∀ ⦃j₁ j₂ : Γ'⦄ (h : j₁ ≤ j₂), Continuous (g h) := fun _ _ h ↦
    ((hf_cont h).comp continuous_subtypeVal).subtype_mk _
  obtain ⟨yC⟩ := nonempty_directedInverseLimit_of_compact_sober (Q := fun j : Γ' ↦ C j)
    (f := g) hg_id hg_comp hg_cont
  let y : _root_.Topology.DirectedInverseLimit (fun j : Γ' ↦ Q j.val) (fun _ _ h ↦ f h) :=
    ⟨fun j ↦ (yC.val j).val, fun _ _ h ↦ congrArg Subtype.val (yC.bond h)⟩
  let x : _root_.Topology.DirectedInverseLimit Q f :=
    _root_.Topology.DirectedInverseLimit.cofinalExtend h_cof hf_comp y
  let i' : Γ' := ⟨i, le_rfl⟩
  have hxi : x.val i = (yC.val i').val :=
    _root_.Topology.DirectedInverseLimit.cofinalExtend_apply_coe h_cof hf_comp y i'
  have hx_not : x.val i ∈ Uᶜ := by
    have hmem : f le_rfl (yC.val i').val ∈ Uᶜ := (yC.val i').property
    rwa [hf_id i (yC.val i').val, ← hxi] at hmem
  have hx_in : x.val i ∈ U :=
    (hU.nhdsKer_subset.mp hU_proj) ⟨x, rfl⟩
  exact hx_not hx_in

/-- Image-of-`univ` formulation of
`PaperLib.Topology.DirectedInverseLimit.exists_nhdsKer_image_subset_of_compact_sober`: for every
$i \in \Gamma$ and open $U \subseteq Q_i$ containing $\mathrm{nhdsKer}(\pi_i(\mathrm{univ}))$,
there exists $j \in \Gamma$ with $i \le j$ such that
$\mathrm{nhdsKer}(f_{i \le j}(\mathrm{univ})) \subseteq U$. -/
theorem exists_nhdsKer_image_univ_subset_of_compact_sober
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    (i : Γ) {U : Set (Q i)} (hU : IsOpen U)
    (hU_proj :
      nhdsKer (_root_.Topology.DirectedInverseLimit.proj (P := Q) (f := f) i '' univ) ⊆ U) :
    ∃ j : Γ, ∃ hij : i ≤ j, nhdsKer (f hij '' univ) ⊆ U := by
  rw [image_univ] at hU_proj
  obtain ⟨j, hij, hj⟩ :=
    exists_nhdsKer_image_subset_of_compact_sober hf_id hf_comp hf_cont i hU hU_proj
  exact ⟨j, hij, by rwa [image_univ]⟩

end DirectedInverseLimit

private lemma nonempty_iInter_preimage_closed_of_fip
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))
    {B : Type*} (idx : B → Γ) (D : ∀ b : B, Set (Q (idx b)))
    (hD : ∀ b : B, IsClosed (D b))
    (hfip : ∀ s : Finset B,
      (⋂ b ∈ s,
        _root_.Topology.DirectedInverseLimit.proj (P := Q) (f := f) (idx b) ⁻¹' D b).Nonempty) :
    (⋂ b : B,
      _root_.Topology.DirectedInverseLimit.proj (P := Q) (f := f) (idx b) ⁻¹' D b).Nonempty := by
  classical
  let ValidPair (i : Γ) := {p : Finset B × Γ // i ≤ p.2 ∧ ∀ b ∈ p.1, idx b ≤ p.2}
  let S : ∀ {i : Γ} (p : ValidPair i), Set (Q p.val.2) :=
    fun p ↦ ⋂ (b : B) (hb : b ∈ p.val.1), f (p.property.2 b hb) ⁻¹' D b
  let K₀ : ∀ i : Γ, Set (Q i) := fun i ↦ ⋂ p : ValidPair i, closure (f p.property.1 '' S p)
  have hK_closed : ∀ i, IsClosed (K₀ i) := fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure
  have hK_ne : ∀ i, (K₀ i).Nonempty := fun i ↦ by
    have : Nonempty (ValidPair i) := ⟨⟨(∅, i), le_rfl, fun _ hb ↦ (Finset.notMem_empty _ hb).elim⟩⟩
    have hdir : Directed (· ⊇ ·) (fun p : ValidPair i ↦ closure (f p.property.1 '' S p)) := by
      intro p₁ p₂
      obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge p₁.val.2 p₂.val.2
      let p₃ : ValidPair i :=
        ⟨(p₁.val.1 ∪ p₂.val.1, k), p₁.property.1.trans hk₁, fun b hb ↦
          (Finset.mem_union.mp hb).elim (fun h ↦ (p₁.property.2 b h).trans hk₁)
            (fun h ↦ (p₂.property.2 b h).trans hk₂)⟩
      refine ⟨p₃, closure_mono ?_, closure_mono ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [hf_comp p₁.property.1 hk₁ z]
        refine mem_image_of_mem (f p₁.property.1) (mem_iInter₂.mpr fun b hb ↦ ?_)
        change f (p₁.property.2 b hb) (f hk₁ z) ∈ D b
        rw [← hf_comp (p₁.property.2 b hb) hk₁ z]
        exact (mem_iInter₂.mp hz) b (Finset.mem_union_left _ hb)
      · rintro _ ⟨z, hz, rfl⟩
        have h_eq : f p₃.property.1 z = f (p₂.property.1.trans hk₂) z := rfl
        rw [h_eq, hf_comp p₂.property.1 hk₂ z]
        refine mem_image_of_mem (f p₂.property.1) (mem_iInter₂.mpr fun b hb ↦ ?_)
        change f (p₂.property.2 b hb) (f hk₂ z) ∈ D b
        have h_eqb :
            f ((p₂.property.2 b hb).trans hk₂) z =
                f (p₃.property.2 b (Finset.mem_union_right _ hb)) z := rfl
        rw [← hf_comp (p₂.property.2 b hb) hk₂ z, h_eqb]
        exact (mem_iInter₂.mp hz) b (Finset.mem_union_right _ hb)
    have hp_ne : ∀ p : ValidPair i, (closure (f p.property.1 '' S p)).Nonempty := fun p ↦ by
      obtain ⟨z, hz⟩ := hfip p.val.1
      have hzk : z.val p.val.2 ∈ S p := by
        refine mem_iInter₂.mpr fun b hb ↦ ?_
        change f (p.property.2 b hb) (z.val p.val.2) ∈ D b
        rw [z.bond (p.property.2 b hb)]
        exact (mem_iInter₂.mp hz) b hb
      exact ⟨f p.property.1 (z.val p.val.2), subset_closure (mem_image_of_mem (f p.property.1) hzk)⟩
    exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun p : ValidPair i ↦ closure (f p.property.1 '' S p)) hdir hp_ne
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  have hK_maps : ∀ ⦃i₁ i₂ : Γ⦄ (h : i₁ ≤ i₂), f h '' K₀ i₂ ⊆ K₀ i₁ := by
    rintro i₁ i₂ h _ ⟨y, hy, rfl⟩
    refine mem_iInter.mpr fun p ↦ ?_
    obtain ⟨m, hm₂, hmk⟩ := exists_ge_ge i₂ p.val.2
    let pm : ValidPair i₂ := ⟨(p.val.1, m), hm₂, fun b hb ↦ (p.property.2 b hb).trans hmk⟩
    have hym : y ∈ closure (f pm.property.1 '' S pm) := mem_iInter.mp hy pm
    have himg : f h y ∈ closure (f h '' (f pm.property.1 '' S pm)) :=
      image_closure_subset_closure_image (hf_cont h) (mem_image_of_mem (f h) hym)
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← hf_comp h pm.property.1 z]
    have h_eq : f (h.trans pm.property.1) z = f (p.property.1.trans hmk) z := rfl
    rw [h_eq, hf_comp p.property.1 hmk z]
    refine mem_image_of_mem (f p.property.1) (mem_iInter₂.mpr fun b hb ↦ ?_)
    change f (p.property.2 b hb) (f hmk z) ∈ D b
    rw [← hf_comp (p.property.2 b hb) hmk z]
    exact (mem_iInter₂.mp hz) b hb
  obtain ⟨x, hx⟩ := exists_mem_directedInverseLimit_of_isClosed_nonempty
    hf_id hf_comp hf_cont hK_closed hK_ne hK_maps
  refine ⟨x, mem_iInter.mpr fun b ↦ ?_⟩
  let pb : ValidPair (idx b) :=
    ⟨({b}, idx b), le_rfl, fun b' hb' ↦ (Finset.mem_singleton.mp hb') ▸ le_rfl⟩
  have hxb : x.val (idx b) ∈ closure (f pb.property.1 '' S pb) := mem_iInter.mp (hx (idx b)) pb
  refine ((hD b).closure_subset_iff.mpr ?_) hxb
  rintro _ ⟨w, hw, rfl⟩
  have hwb : f (pb.property.2 b (Finset.mem_singleton_self b)) w ∈ D b :=
    (mem_iInter₂.mp hw) b (Finset.mem_singleton_self b)
  exact hwb

/-- Steenrod's theorem on concrete projective limits: the directed inverse limit of a continuous
functorial projective system of compact sober spaces over a nonempty directed preorder is compact
(without assuming stagewise nonemptiness) and sober. -/
theorem compactSpace_directedInverseLimit_of_sober [Nonempty Γ]
    (hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    CompactSpace (_root_.Topology.DirectedInverseLimit Q f) := by
  classical
  refine isCompact_univ_iff.mp (isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov ↦ ?_)
  let B := ι × Γ
  let D : ∀ b : B, Set (Q b.2) := fun b ↦ (DirectedInverseLimit.maxOpenBelow (U b.1) b.2)ᶜ
  have hD : ∀ b : B, IsClosed (D b) := fun b ↦
    (DirectedInverseLimit.isOpen_maxOpenBelow (U b.1) b.2).isClosed_compl
  have hemp :
      (⋂ b : B, _root_.Topology.DirectedInverseLimit.proj (P := Q) (f := f) b.2 ⁻¹' D b) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcov (mem_univ x))
    rw [← DirectedInverseLimit.iUnion_preimage_maxOpenBelow_eq hf_cont (hU a)] at ha
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp ha
    exact (mem_iInter.mp hx (a, γ)) hγ
  by_contra! hno_sub
  have hfip : ∀ s : Finset B,
      (⋂ b ∈ s,
        _root_.Topology.DirectedInverseLimit.proj (P := Q) (f := f) b.2 ⁻¹' D b).Nonempty := by
    intro s
    by_contra hs_emp
    rw [not_nonempty_iff_eq_empty] at hs_emp
    apply hno_sub (s.image Prod.fst)
    intro x _
    have hx_not : x ∉ ⋂ b ∈ s,
        _root_.Topology.DirectedInverseLimit.proj (P := Q) (f := f) b.2 ⁻¹' D b := by
      rw [hs_emp]
      exact notMem_empty x
    simp only [mem_iInter, mem_preimage, D, mem_compl_iff, not_forall, Classical.not_not] at hx_not
    obtain ⟨b, hbs, hxb⟩ := hx_not
    exact mem_iUnion₂.mpr ⟨b.1, Finset.mem_image_of_mem Prod.fst hbs,
      DirectedInverseLimit.preimage_maxOpenBelow_subset (U b.1) b.2 hxb⟩
  obtain ⟨x, hx⟩ := nonempty_iInter_preimage_closed_of_fip
    hf_id hf_comp hf_cont Prod.snd D hD hfip
  exact (hemp ▸ hx : x ∈ (∅ : Set (_root_.Topology.DirectedInverseLimit Q f)))

end SteenrodConcrete

end PaperLib.Topology

/-! ### 4. Categorical Steenrod Theorem in `TopCat` -/

namespace PaperLib.TopCat

section CategoricalSteenrod

variable {Γ : Type v} [Preorder Γ]

/-- Canonical homeomorphism between the vertex `c.pt` of any limit cone `c` in `TopCat.{u}` over
a contravariant diagram `F : Γᵒᵖ ⥤ TopCat.{u}` and the concrete directed inverse limit
`Topology.DirectedInverseLimit (fun γ ↦ F.obj (Opposite.op γ))`
`(fun _ _ h ↦ F.map (homOfLE h).op)`. -/
@[expose] noncomputable def homeomorphDirectedInverseLimitOfIsLimit {F : Γᵒᵖ ⥤ _root_.TopCat.{u}}
    {c : Cone F} (hc : IsLimit c) :
    c.pt ≃ₜ _root_.Topology.DirectedInverseLimit
      (fun γ : Γ ↦ F.obj (Opposite.op γ))
      (fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op) where
  toFun z :=
    ⟨fun γ ↦ c.π.app (Opposite.op γ) z,
      fun ⦃_ _⦄ h ↦ ConcreteCategory.congr_hom (c.w (homOfLE h).op) z⟩
  invFun x :=
    (Types.isLimitEquivSections (isLimitOfPreserves (forget _root_.TopCat) hc)).symm
      ⟨fun j ↦ x.val j.unop, fun φ ↦ x.bond (leOfHom φ.unop)⟩
  left_inv z :=
    (Types.isLimitEquivSections (isLimitOfPreserves (forget _root_.TopCat) hc)).symm_apply_apply z
  right_inv x := _root_.Topology.DirectedInverseLimit.ext fun γ ↦
    Types.isLimitEquivSections_symm_apply (isLimitOfPreserves (forget _root_.TopCat) hc)
      ⟨fun j ↦ x.val j.unop, fun φ ↦ x.bond (leOfHom φ.unop)⟩ (Opposite.op γ)
  continuous_toFun :=
    (continuous_pi fun γ ↦ (c.π.app (Opposite.op γ)).hom.continuous).subtype_mk _
  continuous_invFun := by
    let hc_type : IsLimit ((forget _root_.TopCat).mapCone c) :=
      isLimitOfPreserves (forget _root_.TopCat) hc
    rw [continuous_iff_le_induced, _root_.TopCat.induced_of_isLimit c hc, induced_iInf]
    refine le_iInf fun j ↦ ?_
    rw [induced_compose]
    refine continuous_iff_le_induced.mp ?_
    have hcomp :
        (⇑(c.π.app j).hom ∘ fun x : _root_.Topology.DirectedInverseLimit
            (fun γ : Γ ↦ F.obj (Opposite.op γ))
            (fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op) ↦
          (Types.isLimitEquivSections hc_type).symm
            ⟨fun k ↦ x.val k.unop, fun φ ↦ x.bond (leOfHom φ.unop)⟩) =
        _root_.Topology.DirectedInverseLimit.proj j.unop := by
      ext x
      exact Types.isLimitEquivSections_symm_apply hc_type
        ⟨fun k ↦ x.val k.unop, fun φ ↦ x.bond (leOfHom φ.unop)⟩ j
    rw [hcomp]
    exact _root_.Topology.DirectedInverseLimit.continuous_proj j.unop

/-- Definitional coordinate formula for
`PaperLib.TopCat.homeomorphDirectedInverseLimitOfIsLimit`. -/
lemma homeomorphDirectedInverseLimitOfIsLimit_def {F : Γᵒᵖ ⥤ _root_.TopCat.{u}}
    {c : Cone F} (hc : IsLimit c) (z : c.pt) (γ : Γ) :
    (homeomorphDirectedInverseLimitOfIsLimit hc z).val γ = c.π.app (Opposite.op γ) z := rfl

@[simp, grind =]
lemma homeomorphDirectedInverseLimitOfIsLimit_apply {F : Γᵒᵖ ⥤ _root_.TopCat.{u}}
    {c : Cone F} (hc : IsLimit c) (z : c.pt) (γ : Γ) :
    (homeomorphDirectedInverseLimitOfIsLimit hc z).val γ = c.π.app (Opposite.op γ) z := rfl

@[grind =]
lemma homeomorphDirectedInverseLimitOfIsLimit_symm_apply {F : Γᵒᵖ ⥤ _root_.TopCat.{u}}
    {c : Cone F} (hc : IsLimit c)
    (x : _root_.Topology.DirectedInverseLimit
      (fun γ : Γ ↦ F.obj (Opposite.op γ))
      (fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op))
    (j : Γᵒᵖ) :
    c.π.app j ((homeomorphDirectedInverseLimitOfIsLimit hc).symm x) = x.val j.unop := by
  exact Types.isLimitEquivSections_symm_apply (isLimitOfPreserves (forget _root_.TopCat) hc)
    ⟨fun k ↦ x.val k.unop, fun φ ↦ x.bond (leOfHom φ.unop)⟩ j

/-- Categorical Steenrod theorem in `TopCat`: for any nonempty directed preorder $\Gamma$, any
diagram $F \colon \Gamma^{\mathrm{op}} \to \mathbf{Top}$ of compact sober spaces (including both
`F : Γᵒᵖ ⥤ TopCat.{max v u}` and `u`-small diagrams `F : Γᵒᵖ ⥤ TopCat.{u}`), and any limit cone
$c$ of $F$, the limit space `c.pt` is compact (and sober by `PaperLib.TopCat.quasiSober_of_isLimit`
and `PaperLib.TopCat.t0Space_of_isLimit`). -/
theorem compactSpace_of_isLimit_of_compact_sober [Nonempty Γ] [IsDirectedOrder Γ]
    {F : Γᵒᵖ ⥤ _root_.TopCat.{u}}
    [∀ γ : Γᵒᵖ, CompactSpace (F.obj γ)]
    [∀ γ : Γᵒᵖ, QuasiSober (F.obj γ)]
    [∀ γ : Γᵒᵖ, T0Space (F.obj γ)]
    {c : Cone F} (hc : IsLimit c) :
    CompactSpace c.pt := by
  let Q : Γ → Type u := fun γ ↦ F.obj (Opposite.op γ)
  let f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → Q γ₂ → Q γ₁ := fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op
  have hf_id : ∀ (γ : Γ) (x : Q γ), f le_rfl x = x := fun γ x ↦ by
    change F.map (𝟙 (Opposite.op γ)) x = x
    rw [F.map_id]
    rfl
  have hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : Q γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x) := fun γ₁ γ₂ γ₃ h₁₂ h₂₃ x ↦ by
    change F.map ((homOfLE h₂₃).op ≫ (homOfLE h₁₂).op) x =
      F.map (homOfLE h₁₂).op (F.map (homOfLE h₂₃).op x)
    rw [F.map_comp]
    rfl
  have hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h) := fun _ _ h ↦
    (F.map (homOfLE h).op).hom.continuous
  have : CompactSpace (_root_.Topology.DirectedInverseLimit Q f) :=
    PaperLib.Topology.compactSpace_directedInverseLimit_of_sober hf_id hf_comp hf_cont
  exact (homeomorphDirectedInverseLimitOfIsLimit hc).symm.compactSpace

/-- Specialization of `PaperLib.TopCat.compactSpace_of_isLimit_of_compact_sober` to the chosen
categorical limit `limit F` in `TopCat.{u}` (automatically available when `Γ : Type u`). -/
theorem compactSpace_limit_of_compact_sober [Nonempty Γ] [IsDirectedOrder Γ]
    (F : Γᵒᵖ ⥤ _root_.TopCat.{u}) [HasLimit F]
    [∀ γ : Γᵒᵖ, CompactSpace (F.obj γ)]
    [∀ γ : Γᵒᵖ, QuasiSober (F.obj γ)]
    [∀ γ : Γᵒᵖ, T0Space (F.obj γ)] :
    CompactSpace ↥(limit F) :=
  compactSpace_of_isLimit_of_compact_sober (limit.isLimit F)

end CategoricalSteenrod

end PaperLib.TopCat

/-! ### 5. Non-Hausdorff Sanity Check and Hypothesis-Sharpness Witnesses -/

namespace PaperLib.Topology

section Witnesses

private lemma isOpen_sierpinski_iff (U : Set Prop) :
    IsOpen U ↔ U = ∅ ∨ U = {True} ∨ U = univ := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · induction hU with
    | basic V hV => exact Or.inr (Or.inl (mem_singleton_iff.mp hV))
    | univ => exact Or.inr (Or.inr rfl)
    | inter V W _ _ ihV ihW =>
      rcases ihV with rfl | rfl | rfl <;> rcases ihW with rfl | rfl | rfl <;> simp
    | sUnion S _ ihS =>
      by_cases hF : False ∈ ⋃₀ S
      · obtain ⟨V, hVS, hFV⟩ := mem_sUnion.mp hF
        rcases ihS V hVS with rfl | rfl | rfl
        · exact False.elim hFV
        · exact False.elim (of_eq_true (mem_singleton_iff.mp hFV))
        · exact Or.inr (Or.inr (univ_subset_iff.mp (subset_sUnion_of_mem hVS)))
      · by_cases hT : True ∈ ⋃₀ S
        · refine Or.inr (Or.inl (Subset.antisymm (fun p hp ↦ ?_) (singleton_subset_iff.mpr hT)))
          by_cases hp_val : p
          · exact mem_singleton_iff.mpr (eq_true hp_val)
          · exact False.elim (hF ((eq_false hp_val) ▸ hp))
        · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
          by_cases hp_val : p
          · exact hT ((eq_true hp_val) ▸ hp)
          · exact hF ((eq_false hp_val) ▸ hp)
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · exact _root_.TopologicalSpace.isOpen_generateFrom_of_mem (mem_singleton {True})
    · exact isOpen_univ

private lemma t0Space_sierpinski : T0Space Prop := by
  have hopen : IsOpen ({True} : Set Prop) :=
    (isOpen_sierpinski_iff {True}).mpr (Or.inr (Or.inl rfl))
  refine ⟨fun p₁ p₂ h ↦ propext ⟨fun hp₁ ↦ ?_, fun hp₂ ↦ ?_⟩⟩
  · exact of_eq_true (mem_singleton_iff.mp
      ((h.symm.specializes.mem_open hopen) (mem_singleton_iff.mpr (eq_true hp₁))))
  · exact of_eq_true (mem_singleton_iff.mp
      ((h.specializes.mem_open hopen) (mem_singleton_iff.mpr (eq_true hp₂))))

private lemma quasiSober_sierpinski : QuasiSober Prop where
  sober {S} hS hS_cl := by
    rcases (isOpen_sierpinski_iff Sᶜ).mp hS_cl.isOpen_compl with hemp | htrue | huniv
    · refine ⟨True, ?_⟩
      rw [isGenericPoint_def, compl_empty_iff.mp hemp]
      refine univ_subset_iff.mp fun p _ ↦ mem_closure_iff.mpr fun U hU hpU ↦ ?_
      rcases (isOpen_sierpinski_iff U).mp hU with rfl | rfl | rfl
      · exact False.elim hpU
      · exact ⟨True, mem_singleton True, mem_singleton True⟩
      · exact ⟨True, mem_univ True, mem_singleton True⟩
    · have hSfalse : S = {False} := by
        ext p; rw [mem_singleton_iff]
        refine ⟨fun hpS ↦ ?_, ?_⟩
        · by_cases hp_val : p
          · have hmem : p ∈ Sᶜ := by rw [htrue]; exact mem_singleton_iff.mpr (eq_true hp_val)
            exact False.elim (hmem hpS)
          · exact eq_false hp_val
        · rintro rfl; by_contra hmem
          have hmem' : False ∈ Sᶜ := hmem; rw [htrue, mem_singleton_iff] at hmem'
          exact of_eq_true hmem'
      refine ⟨False, ?_⟩; rw [isGenericPoint_def, hSfalse]
      have hcl_false : IsClosed ({False} : Set Prop) := hSfalse ▸ hS_cl
      exact Subset.antisymm (hcl_false.closure_subset_iff.mpr Subset.rfl) subset_closure
    · exact False.elim (hS.nonempty.ne_empty (compl_univ_iff.mp huniv))

private lemma not_t1Space_sierpinski : ¬ T1Space Prop := fun _ ↦ by
  have hcl : IsClosed ({True} : Set Prop) := isClosed_singleton
  rcases (isOpen_sierpinski_iff ({True} : Set Prop)ᶜ).mp hcl.isOpen_compl with h | h | h
  · have hf : False ∈ ({True} : Set Prop)ᶜ := fun hf ↦ by simp at hf
    rw [h] at hf; exact hf
  · exact (by rw [h]; exact mem_singleton True : True ∈ ({True} : Set Prop)ᶜ) (mem_singleton True)
  · exact (by rw [h]; exact mem_univ True : True ∈ ({True} : Set Prop)ᶜ) (mem_singleton True)

/-- Non-vacuity and non-Hausdorff benchmark for Steenrod's theorem: the constant `ℕ`-indexed
inverse system on the Sierpiński space `Prop` satisfies all hypotheses of
`PaperLib.Topology.compactSpace_directedInverseLimit_of_sober`,
`PaperLib.Topology.quasiSober_directedInverseLimit`, and
`PaperLib.Topology.nonempty_directedInverseLimit_of_compact_sober`, yielding a nontrivial compact
sober inverse limit that is not $T_1$ (and hence not Hausdorff). -/
theorem exists_compact_sober_not_t1_directedInverseLimit :
    T0Space Prop ∧ QuasiSober Prop ∧
      CompactSpace (_root_.Topology.DirectedInverseLimit (fun _ : ℕ ↦ Prop) (fun _ _ _ ↦ id)) ∧
      QuasiSober (_root_.Topology.DirectedInverseLimit (fun _ : ℕ ↦ Prop) (fun _ _ _ ↦ id)) ∧
      T0Space (_root_.Topology.DirectedInverseLimit (fun _ : ℕ ↦ Prop) (fun _ _ _ ↦ id)) ∧
      Nontrivial (_root_.Topology.DirectedInverseLimit (fun _ : ℕ ↦ Prop) (fun _ _ _ ↦ id)) ∧
      ¬ T1Space (_root_.Topology.DirectedInverseLimit (fun _ : ℕ ↦ Prop) (fun _ _ _ ↦ id)) := by
  have hT0 : T0Space Prop := t0Space_sierpinski
  have hQS : QuasiSober Prop := quasiSober_sierpinski
  refine ⟨hT0, hQS,
    compactSpace_directedInverseLimit_of_sober
      (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ ↦ continuous_id),
    quasiSober_directedInverseLimit (fun _ _ _ ↦ continuous_id),
    inferInstance, inferInstance, fun _ ↦ not_t1Space_sierpinski ?_⟩
  exact (_root_.Topology.DirectedInverseLimit.homeomorphConst ℕ Prop).symm.isEmbedding.t1Space

/-- Sharpness witness for `PaperLib.Topology.nonempty_directedInverseLimit_of_compact_sober`:
sobriety (`QuasiSober`) cannot be weakened even to $T_1$ separation. Equipping each tail
$Q_n = \{k \in \mathbb{N} \mid n \le k\}$ with the cofinite topology yields a continuous functorial
`ℕ`-indexed projective system of nonempty compact $T_1$ (hence $T_0$) spaces whose inverse limit
is empty. -/
theorem exists_isEmpty_directedInverseLimit_of_compact_t1 :
    ∃ (Q : ℕ → Type) (τ : ∀ n, TopologicalSpace (Q n)) (f : ∀ ⦃m n : ℕ⦄, m ≤ n → Q n → Q m),
      (∀ n, Nonempty (Q n)) ∧ (∀ n, @CompactSpace (Q n) (τ n)) ∧ (∀ n, @T1Space (Q n) (τ n)) ∧
      (∀ (n : ℕ) (x : Q n), f (le_refl n) x = x) ∧
      (∀ ⦃k m n : ℕ⦄ (h₁ : k ≤ m) (h₂ : m ≤ n) (x : Q n), f (h₁.trans h₂) x = f h₁ (f h₂ x)) ∧
      (∀ ⦃m n : ℕ⦄ (h : m ≤ n), @Continuous (Q n) (Q m) (τ n) (τ m) (f h)) ∧
      IsEmpty (_root_.Topology.DirectedInverseLimit Q f) := by
  let Q : ℕ → Type := fun n ↦ {k : ℕ // n ≤ k}
  let τ : ∀ n, TopologicalSpace (Q n) := fun n ↦
    { IsOpen := fun U ↦ U = ∅ ∨ Uᶜ.Finite
      isOpen_univ := Or.inr (by simp)
      isOpen_inter := by
        rintro U V (rfl | hU) (rfl | hV)
        · exact Or.inl (empty_inter _)
        · exact Or.inl (empty_inter _)
        · exact Or.inl (inter_empty _)
        · exact Or.inr (by rw [compl_inter]; exact hU.union hV)
      isOpen_sUnion := fun S hS ↦ by
        by_cases hemp : ⋃₀ S = ∅
        · exact Or.inl hemp
        · obtain ⟨_, ⟨V, hVS, hxV⟩⟩ := ne_empty_iff_nonempty.mp hemp
          rcases hS V hVS with rfl | hVfin
          · exact False.elim hxV
          · exact Or.inr (hVfin.subset (compl_subset_compl.mpr (subset_sUnion_of_mem hVS))) }
  let f : ∀ ⦃m n : ℕ⦄, m ≤ n → Q n → Q m := fun ⦃m n⦄ h x ↦ ⟨x.val, h.trans x.property⟩
  have hcomp : ∀ n, @CompactSpace (Q n) (τ n) := fun n ↦ by
    let _ : TopologicalSpace (Q n) := τ n
    refine isCompact_univ_iff.mp (isCompact_iff_finite_subcover.mpr fun {ι} U hU hcov ↦ ?_)
    classical
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (mem_univ ⟨n, le_rfl⟩))
    rcases hU i₀ with hemp | hfin
    · rw [hemp] at hi₀; exact False.elim hi₀
    · let K : Set (Q n) := (U i₀)ᶜ
      have hK_fin : K.Finite := hfin
      have : Fintype K := hK_fin.fintype
      choose idx hidx using fun y : K ↦ mem_iUnion.mp (hcov (mem_univ y.val))
      refine ⟨insert i₀ (Finset.univ.image idx), fun z _ ↦ ?_⟩
      by_cases hz : z ∈ U i₀
      · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hz⟩
      · exact mem_iUnion₂.mpr ⟨idx ⟨z, hz⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ _)), hidx ⟨z, hz⟩⟩
  have ht1 : ∀ n, @T1Space (Q n) (τ n) := fun n ↦ by
    let _ : TopologicalSpace (Q n) := τ n
    refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
    change ({x} : Set (Q n))ᶜ = ∅ ∨ (({x} : Set (Q n))ᶜ)ᶜ.Finite
    rw [compl_compl]; exact Or.inr (finite_singleton x)
  have hf_cont : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), @Continuous (Q n) (Q m) (τ n) (τ m) (f h) := by
    rintro m n h
    let _ : TopologicalSpace (Q n) := τ n; let _ : TopologicalSpace (Q m) := τ m
    refine continuous_def.mpr fun U hU ↦ ?_
    rcases hU with rfl | hfin
    · exact Or.inl rfl
    · have hinj : Function.Injective (f h) := fun a b hab ↦
        Subtype.ext (congrArg (fun v : {k : ℕ // m ≤ k} ↦ v.val) hab)
      exact Or.inr (hfin.preimage hinj.injOn)
  have hempty : IsEmpty (_root_.Topology.DirectedInverseLimit Q f) := ⟨fun x ↦ by
    let N : ℕ := (x.val 0).val + 1
    have hval : (x.val N).val = (x.val 0).val :=
      congrArg (fun v : {k : ℕ // 0 ≤ k} ↦ v.val) (x.bond (Nat.zero_le N))
    have hle : N ≤ (x.val 0).val := hval ▸ (x.val N).property
    exact Nat.not_succ_le_self (x.val 0).val hle⟩
  exact ⟨Q, τ, f, fun n ↦ ⟨⟨n, le_rfl⟩⟩, hcomp, ht1, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl,
    hf_cont, hempty⟩

end Witnesses

end PaperLib.Topology
