module

public import PaperLib.Topology.SoftTopology.Basic
public import PaperLib.Topology.SoftTopology.PointSeparation
public import Mathlib.Topology.Separation.Regular

/-!
# Soft Separation Axioms

This module develops the Shabir–Naz separation axioms for soft topological spaces
(`SoftTopologicalSpace`), their hierarchy and monotonicity under refinement of soft topologies,
Min's constant-slice theorem for soft regular spaces and its consequences for induced crisp
topologies, positive and negative separation witnesses on the discrete and indiscrete soft
topologies, and bridges to the point-wise soft separation axioms (`SoftTopology.IsT0`,
`SoftTopology.IsT1`, `SoftTopology.IsT2`) from `PaperLib.Topology.SoftTopology.PointSeparation`.

## Main declarations

- `SoftT0Space`, `softT0Space_iff`, `SoftT1Space`, `softT1Space_iff`, `SoftT2Space`,
  `softT2Space_iff`, `SoftRegularSpace`, `softRegularSpace_iff`, `SoftNormalSpace`,
  `softNormalSpace_iff`, `SoftT3Space`, `instSoftT3Space`, `softT3Space_iff`, `SoftT4Space`,
  `instSoftT4Space`, `softT4Space_iff`: the Shabir–Naz soft separation axioms $T_0, T_1, T_2$,
  soft regularity, soft normality, $T_3$, and $T_4$.
- `SoftT1Space.toSoftT0Space`, `SoftT2Space.toSoftT1Space`, `SoftT3Space.toSoftT2Space`:
  hierarchy implications among soft separation axioms (with `SoftT2Space.toSoftT1Space` requiring
  `[Nonempty E]`, while `SoftT3Space.toSoftT2Space` holds unconditionally).
- `SoftT0Space.mono`, `SoftT1Space.mono`, `SoftT2Space.mono`: preservation of soft $T_0, T_1, T_2$
  separation under passage to a finer soft topology (`τ₁ ⊆ τ₂`).
- `SoftTopologicalSpace.isSoftOpen_const_of_softRegular`,
  `SoftTopologicalSpace.crispTopology_eq_of_softRegular`,
  `SoftTopologicalSpace.regularSpace_crispTopology`,
  `SoftTopologicalSpace.t2Space_crispTopology`, `SoftTopologicalSpace.t3Space_crispTopology`:
  Min's constant-slice theorem showing that every soft open set in a soft regular space evaluates to
  the same crisp subset at every parameter `e : E`, equality of the induced crisp topologies
  `τ.crispTopology e`, and inheritance of crisp separation properties.
- `discrete_softT2Space`, `discrete_softNormalSpace`, `discrete_softT4Space`,
  `discrete_softRegularSpace_of_subsingleton`, `discrete_softT3Space_of_subsingleton`,
  `discrete_not_softRegularSpace_bool`, `discrete_not_softT3Space_bool`,
  `indiscrete_softRegularSpace`, `indiscrete_softNormalSpace`, `indiscrete_not_softT0Space_bool`:
  positive and negative separation witnesses on the discrete and indiscrete soft topologies.
- `SoftTopology.isT0_iff_softT0Space`, `SoftTopology.isT1_iff_softT1Space`,
  `SoftTopology.isT2_iff_softT2Space`, `SoftTopology.softT0Space_ofConst_iff`,
  `SoftTopology.softT1Space_ofConst_iff`, `SoftTopology.softT2Space_ofConst_iff`,
  `SoftTopology.softT2Space_ofConst_bool`, `SoftTopology.not_isT0_ofConst_bool`:
  bridges and separation witnesses relating point-wise and Shabir–Naz separation axioms.

## References

* Zanyar A. Ameen, Baravan A. Asaad, Ramadhan A Mohammed, *Methods of generating soft topologies
  and soft separation axioms*, arXiv:2302.05691 (2023) (source licensed under CC BY 4.0).
-/

public section

section SoftSeparationClasses

/-- A soft topological space `(X, τ, E)` is *soft $T_0$* if for any two distinct points
`x ≠ y` in `X`, there exists a `τ`-soft open set containing one point and not the other. -/
class SoftT0Space (X E : Type*) [τ : SoftTopologicalSpace X E] : Prop where
  /-- Any two distinct points `x ≠ y` are separated by a soft open set containing one and not the
  other. -/
  softT0 : ∀ ⦃x y : X⦄, x ≠ y →
    (∃ U, τ.IsSoftOpen U ∧ x ∈ U ∧ y ∉ U) ∨ (∃ V, τ.IsSoftOpen V ∧ x ∉ V ∧ y ∈ V)

/-- Unfolding characterization of `SoftT0Space`. -/
@[simp, grind =]
lemma softT0Space_iff {X E : Type*} [τ : SoftTopologicalSpace X E] :
    SoftT0Space X E ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        (∃ U, τ.IsSoftOpen U ∧ x ∈ U ∧ y ∉ U) ∨ (∃ V, τ.IsSoftOpen V ∧ x ∉ V ∧ y ∈ V) :=
  ⟨fun h ↦ h.softT0, fun h ↦ ⟨h⟩⟩

/-- A soft topological space `(X, τ, E)` is *soft $T_1$* if for any two distinct points
`x ≠ y` in `X`, there exist `τ`-soft open sets `U` and `V` such that `x ∈ U`, `y ∉ U`, `x ∉ V`,
and `y ∈ V`. -/
class SoftT1Space (X E : Type*) [τ : SoftTopologicalSpace X E] : Prop where
  /-- Any two distinct points `x ≠ y` admit soft open sets separating each from the other. -/
  softT1 : ∀ ⦃x y : X⦄, x ≠ y →
    (∃ U, τ.IsSoftOpen U ∧ x ∈ U ∧ y ∉ U) ∧ (∃ V, τ.IsSoftOpen V ∧ x ∉ V ∧ y ∈ V)

/-- Unfolding characterization of `SoftT1Space`. -/
@[simp, grind =]
lemma softT1Space_iff {X E : Type*} [τ : SoftTopologicalSpace X E] :
    SoftT1Space X E ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        (∃ U, τ.IsSoftOpen U ∧ x ∈ U ∧ y ∉ U) ∧ (∃ V, τ.IsSoftOpen V ∧ x ∉ V ∧ y ∈ V) :=
  ⟨fun h ↦ h.softT1, fun h ↦ ⟨h⟩⟩

/-- A soft topological space `(X, τ, E)` is *soft $T_2$* (or *soft Hausdorff*) if any two distinct
points `x ≠ y` in `X` belong to disjoint `τ`-soft open sets `U` and `V`. -/
class SoftT2Space (X E : Type*) [τ : SoftTopologicalSpace X E] : Prop where
  /-- Any two distinct points `x ≠ y` admit disjoint soft open neighborhoods `U` and `V`. -/
  softT2 : ∀ ⦃x y : X⦄, x ≠ y →
    ∃ U V, τ.IsSoftOpen U ∧ τ.IsSoftOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅

/-- Unfolding characterization of `SoftT2Space`. -/
@[simp, grind =]
lemma softT2Space_iff {X E : Type*} [τ : SoftTopologicalSpace X E] :
    SoftT2Space X E ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ U V, τ.IsSoftOpen U ∧ τ.IsSoftOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅ :=
  ⟨fun h ↦ h.softT2, fun h ↦ ⟨h⟩⟩

/-- A soft topological space `(X, τ, E)` is *soft regular* if for every `τ`-soft closed set `F`
and every point `x ∉ F`, there exist disjoint `τ`-soft open sets `U` and `V` with `x ∈ U` and
`F ⊆ V`. -/
class SoftRegularSpace (X E : Type*) [τ : SoftTopologicalSpace X E] : Prop where
  /-- A point `x` and a soft closed set `F` with `x ∉ F` admit disjoint soft open sets `U ∋ x`
  and `V ⊇ F`. -/
  softRegular : ∀ ⦃F : SoftSet X E⦄ ⦃x : X⦄,
    @SoftTopologicalSpace.IsSoftClosed X E τ F → x ∉ F →
      ∃ U V, τ.IsSoftOpen U ∧ τ.IsSoftOpen V ∧ x ∈ U ∧ F ⊆ V ∧ U ∩ V = ∅

/-- Unfolding characterization of `SoftRegularSpace`. -/
@[simp, grind =]
lemma softRegularSpace_iff {X E : Type*} [τ : SoftTopologicalSpace X E] :
    SoftRegularSpace X E ↔
      ∀ ⦃F : SoftSet X E⦄ ⦃x : X⦄,
        @SoftTopologicalSpace.IsSoftClosed X E τ F → x ∉ F →
          ∃ U V, τ.IsSoftOpen U ∧ τ.IsSoftOpen V ∧ x ∈ U ∧ F ⊆ V ∧ U ∩ V = ∅ :=
  ⟨fun h ↦ h.softRegular, fun h ↦ ⟨h⟩⟩

/-- A soft topological space `(X, τ, E)` is *soft normal* if any two disjoint `τ`-soft closed sets
`F` and `D` are contained in disjoint `τ`-soft open sets `U` and `V`. -/
class SoftNormalSpace (X E : Type*) [τ : SoftTopologicalSpace X E] : Prop where
  /-- Any two disjoint soft closed sets `F` and `D` admit disjoint soft open neighborhoods `U ⊇ F`
  and `V ⊇ D`. -/
  softNormal : ∀ ⦃F D : SoftSet X E⦄,
    @SoftTopologicalSpace.IsSoftClosed X E τ F → @SoftTopologicalSpace.IsSoftClosed X E τ D →
      F ∩ D = ∅ → ∃ U V, τ.IsSoftOpen U ∧ τ.IsSoftOpen V ∧ F ⊆ U ∧ D ⊆ V ∧ U ∩ V = ∅

/-- Unfolding characterization of `SoftNormalSpace`. -/
@[simp, grind =]
lemma softNormalSpace_iff {X E : Type*} [τ : SoftTopologicalSpace X E] :
    SoftNormalSpace X E ↔
      ∀ ⦃F D : SoftSet X E⦄,
        @SoftTopologicalSpace.IsSoftClosed X E τ F → @SoftTopologicalSpace.IsSoftClosed X E τ D →
          F ∩ D = ∅ → ∃ U V, τ.IsSoftOpen U ∧ τ.IsSoftOpen V ∧ F ⊆ U ∧ D ⊆ V ∧ U ∩ V = ∅ :=
  ⟨fun h ↦ h.softNormal, fun h ↦ ⟨h⟩⟩

/-- A soft topological space `(X, τ, E)` is *soft $T_3$* if it is both soft $T_1$ and soft
regular. -/
class SoftT3Space (X E : Type*) [τ : SoftTopologicalSpace X E] : Prop extends
    SoftT1Space X E, SoftRegularSpace X E

/-- Every soft $T_1$ and soft regular space is a soft $T_3$ space. -/
instance (priority := 90) instSoftT3Space {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftT1Space X E] [SoftRegularSpace X E] : SoftT3Space X E := ⟨⟩

/-- A soft topological space is soft $T_3$ if and only if it is soft $T_1$ and soft regular. -/
lemma softT3Space_iff {X E : Type*} [τ : SoftTopologicalSpace X E] :
    SoftT3Space X E ↔ SoftT1Space X E ∧ SoftRegularSpace X E :=
  ⟨fun h ↦ ⟨h.toSoftT1Space, h.toSoftRegularSpace⟩,
    fun ⟨h₁, h₂⟩ ↦ { toSoftT1Space := h₁, toSoftRegularSpace := h₂ }⟩

/-- A soft topological space `(X, τ, E)` is *soft $T_4$* if it is both soft $T_1$ and soft
normal. -/
class SoftT4Space (X E : Type*) [τ : SoftTopologicalSpace X E] : Prop extends
    SoftT1Space X E, SoftNormalSpace X E

/-- Every soft $T_1$ and soft normal space is a soft $T_4$ space. -/
instance (priority := 90) instSoftT4Space {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftT1Space X E] [SoftNormalSpace X E] : SoftT4Space X E := ⟨⟩

/-- A soft topological space is soft $T_4$ if and only if it is soft $T_1$ and soft normal. -/
lemma softT4Space_iff {X E : Type*} [τ : SoftTopologicalSpace X E] :
    SoftT4Space X E ↔ SoftT1Space X E ∧ SoftNormalSpace X E :=
  ⟨fun h ↦ ⟨h.toSoftT1Space, h.toSoftNormalSpace⟩,
    fun ⟨h₁, h₂⟩ ↦ { toSoftT1Space := h₁, toSoftNormalSpace := h₂ }⟩

end SoftSeparationClasses

section ImplicationsAndMonotonicity

/-- Every soft $T_1$ space is soft $T_0$. -/
instance (priority := 100) SoftT1Space.toSoftT0Space {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftT1Space X E] : SoftT0Space X E where
  softT0 _ _ hxy := Or.inl (SoftT1Space.softT1 (E := E) hxy).1

/-- Every soft $T_2$ space with a nonempty parameter set is soft $T_1$. -/
instance (priority := 100) SoftT2Space.toSoftT1Space {X E : Type*} [τ : SoftTopologicalSpace X E]
    [Nonempty E] [SoftT2Space X E] : SoftT1Space X E where
  softT1 _ _ hxy := by
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := SoftT2Space.softT2 (E := E) hxy
    obtain ⟨e⟩ := ‹Nonempty E›
    refine ⟨⟨U, hU, hxU, fun hyU ↦ ?_⟩, ⟨V, hV, fun hxV ↦ ?_, hyV⟩⟩
    · have hmem : _ ∈ (U ∩ V) e := ⟨SoftSet.mem_iff.mp hyU e, SoftSet.mem_iff.mp hyV e⟩
      rw [hUV, SoftSet.empty_apply] at hmem
      exact hmem
    · have hmem : _ ∈ (U ∩ V) e := ⟨SoftSet.mem_iff.mp hxU e, SoftSet.mem_iff.mp hxV e⟩
      rw [hUV, SoftSet.empty_apply] at hmem
      exact hmem

/-- Soft $T_0$ separation is preserved under passage to a finer soft topology. -/
lemma SoftT0Space.mono {X E : Type*} {τ₁ τ₂ : SoftTopologicalSpace X E} (h : τ₁ ⊆ τ₂)
    [h₁ : @SoftT0Space X E τ₁] : @SoftT0Space X E τ₂ where
  softT0 _ _ hxy := by
    have hsub := (SoftTopologicalSpace.subset_def τ₁ τ₂).mp h
    rcases @SoftT0Space.softT0 X E τ₁ h₁ _ _ hxy with
        ⟨U, hU, hxU, hyU⟩ | ⟨V, hV, hxV, hyV⟩
    · exact Or.inl ⟨U, hsub U hU, hxU, hyU⟩
    · exact Or.inr ⟨V, hsub V hV, hxV, hyV⟩

/-- Soft $T_1$ separation is preserved under passage to a finer soft topology. -/
lemma SoftT1Space.mono {X E : Type*} {τ₁ τ₂ : SoftTopologicalSpace X E} (h : τ₁ ⊆ τ₂)
    [h₁ : @SoftT1Space X E τ₁] : @SoftT1Space X E τ₂ where
  softT1 _ _ hxy := by
    have hsub := (SoftTopologicalSpace.subset_def τ₁ τ₂).mp h
    obtain ⟨⟨U, hU, hxU, hyU⟩, ⟨V, hV, hxV, hyV⟩⟩ := @SoftT1Space.softT1 X E τ₁ h₁ _ _ hxy
    exact ⟨⟨U, hsub U hU, hxU, hyU⟩, ⟨V, hsub V hV, hxV, hyV⟩⟩

/-- Soft $T_2$ separation is preserved under passage to a finer soft topology. -/
lemma SoftT2Space.mono {X E : Type*} {τ₁ τ₂ : SoftTopologicalSpace X E} (h : τ₁ ⊆ τ₂)
    [h₁ : @SoftT2Space X E τ₁] : @SoftT2Space X E τ₂ where
  softT2 _ _ hxy := by
    have hsub := (SoftTopologicalSpace.subset_def τ₁ τ₂).mp h
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := @SoftT2Space.softT2 X E τ₁ h₁ _ _ hxy
    exact ⟨U, V, hsub U hU, hsub V hV, hxU, hyV, hUV⟩

end ImplicationsAndMonotonicity

namespace SoftTopologicalSpace

section RegularAndCrisp

private lemma slice_subset_of_softRegular {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftRegularSpace X E] {G : SoftSet X E} (hG : τ.IsSoftOpen G) (e e' : E) :
    G e ⊆ G e' := by
  intro x hx
  have hGc : @IsSoftClosed X E τ Gᶜ := isSoftClosed_compl_iff.mpr hG
  have hxGc : x ∉ Gᶜ := fun hmem ↦ (SoftSet.mem_iff.mp hmem e) hx
  obtain ⟨U, V, _, _, hxU, hGcV, hUV⟩ := SoftRegularSpace.softRegular hGc hxGc
  by_contra hxe'
  have hxV : x ∈ V e' := hGcV e' hxe'
  have hxU' : x ∈ U e' := SoftSet.mem_iff.mp hxU e'
  have hmem : x ∈ (U ∩ V) e' := ⟨hxU', hxV⟩
  rw [hUV, SoftSet.empty_apply] at hmem
  exact hmem

/-- In a soft regular space, every soft open set evaluates to the same subset of `X` at all
parameters `e, e' : E`. -/
theorem isSoftOpen_const_of_softRegular {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftRegularSpace X E] {G : SoftSet X E} (hG : τ.IsSoftOpen G) (e e' : E) :
    G e = G e' :=
  Set.Subset.antisymm (slice_subset_of_softRegular hG e e')
    (slice_subset_of_softRegular hG e' e)

/-- In a soft regular space, all parameterized crisp topologies `τ.crispTopology e` coincide. -/
theorem crispTopology_eq_of_softRegular {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftRegularSpace X E] (e e' : E) : τ.crispTopology e = τ.crispTopology e' := by
  ext U
  simp only [isOpen_crispTopology_iff]
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G, hG, (isSoftOpen_const_of_softRegular hG e e').symm⟩
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G, hG, (isSoftOpen_const_of_softRegular hG e' e).symm⟩

/-- In a soft regular space, every induced crisp topology `τ.crispTopology e` is a regular
topological space. -/
theorem regularSpace_crispTopology {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftRegularSpace X E] (e : E) : @RegularSpace X (τ.crispTopology e) := by
  let _ := τ.crispTopology e
  refine ⟨fun {s a} hs ha ↦ ?_⟩
  obtain ⟨F, hF, rfl⟩ := (isClosed_crispTopology_iff τ e s).mp hs
  have haF : a ∉ F := fun hmem ↦ ha (SoftSet.mem_iff.mp hmem e)
  obtain ⟨U, V, hU, hV, haU, hFV, hUV⟩ := SoftRegularSpace.softRegular hF haF
  have hVo : IsOpen (V e) := (isOpen_crispTopology_iff τ e (V e)).mpr ⟨V, hV, rfl⟩
  have hUo : IsOpen (U e) := (isOpen_crispTopology_iff τ e (U e)).mpr ⟨U, hU, rfl⟩
  refine Filter.disjoint_iff.mpr ⟨V e, hVo.mem_nhdsSet.mpr (hFV e),
    U e, hUo.mem_nhds (SoftSet.mem_iff.mp haU e), ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm, ← SoftSet.inter_apply, hUV,
    SoftSet.empty_apply]

/-- In a soft $T_2$ space, every induced crisp topology `τ.crispTopology e` is Hausdorff. -/
theorem t2Space_crispTopology {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftT2Space X E] (e : E) : @T2Space X (τ.crispTopology e) := by
  let _ := τ.crispTopology e
  refine (t2Space_iff X).mpr fun x y hxy ↦ ?_
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := SoftT2Space.softT2 (E := E) hxy
  refine ⟨U e, V e, (isOpen_crispTopology_iff τ e (U e)).mpr ⟨U, hU, rfl⟩,
    (isOpen_crispTopology_iff τ e (V e)).mpr ⟨V, hV, rfl⟩,
    SoftSet.mem_iff.mp hxU e, SoftSet.mem_iff.mp hyV e, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← SoftSet.inter_apply, hUV, SoftSet.empty_apply]

end RegularAndCrisp

end SoftTopologicalSpace

section T3ToT2

/-- Every soft $T_3$ space is soft $T_2$. -/
instance (priority := 100) SoftT3Space.toSoftT2Space {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftT3Space X E] : SoftT2Space X E where
  softT2 _ _ hxy := by
    obtain ⟨W, hW, hxW, hyW⟩ := (SoftT1Space.softT1 (E := E) hxy).1
    obtain ⟨e, hye⟩ := SoftSet.notMem_iff.mp hyW
    have hWc : @SoftTopologicalSpace.IsSoftClosed X E τ Wᶜ :=
      SoftTopologicalSpace.isSoftClosed_compl_iff.mpr hW
    have hxWc : _ ∉ Wᶜ := fun hmem ↦ (SoftSet.mem_iff.mp hmem e) (SoftSet.mem_iff.mp hxW e)
    obtain ⟨U, V, hU, hV, hxU, hsub, hUV⟩ := SoftRegularSpace.softRegular hWc hxWc
    refine ⟨U, V, hU, hV, hxU, SoftSet.mem_iff.mpr fun e' ↦ ?_, hUV⟩
    have hconst : W e' = W e := SoftTopologicalSpace.isSoftOpen_const_of_softRegular hW e' e
    have hye' : _ ∉ W e' := hconst.symm ▸ hye
    exact hsub e' ((SoftSet.compl_apply W e').symm ▸ hye')

/-- In a soft $T_3$ space, every induced crisp topology `τ.crispTopology e` is $T_3$. -/
theorem SoftTopologicalSpace.t3Space_crispTopology {X E : Type*} [τ : SoftTopologicalSpace X E]
    [SoftT3Space X E] (e : E) : @T3Space X (τ.crispTopology e) := by
  let _ := τ.crispTopology e
  have hT2 : T2Space X := SoftTopologicalSpace.t2Space_crispTopology e
  have hReg : RegularSpace X := SoftTopologicalSpace.regularSpace_crispTopology e
  infer_instance

end T3ToT2

section Witnesses

/-- The discrete soft topology on `X` over `E` is soft $T_2$. -/
theorem discrete_softT2Space (X E : Type*) :
    @SoftT2Space X E (SoftTopologicalSpace.discrete X E) := by
  let _ := SoftTopologicalSpace.discrete X E
  refine softT2Space_iff.mpr fun x y hxy ↦ ?_
  refine ⟨SoftSet.const {x}, SoftSet.const {y},
    SoftTopologicalSpace.isSoftOpen_discrete _, SoftTopologicalSpace.isSoftOpen_discrete _,
    fun _ ↦ Set.mem_singleton x, fun _ ↦ Set.mem_singleton y, ?_⟩
  ext e z
  simp [hxy]

/-- The discrete soft topology on `X` over `E` is soft normal. -/
theorem discrete_softNormalSpace (X E : Type*) :
    @SoftNormalSpace X E (SoftTopologicalSpace.discrete X E) := by
  let _ := SoftTopologicalSpace.discrete X E
  refine softNormalSpace_iff.mpr fun F D hF hD hFD ↦ ?_
  exact ⟨F, D, SoftTopologicalSpace.isSoftOpen_discrete F,
    SoftTopologicalSpace.isSoftOpen_discrete D,
    SoftSet.subset_refl F, SoftSet.subset_refl D, hFD⟩

/-- The discrete soft topology on `X` over a nonempty parameter set `E` is soft $T_4$. -/
theorem discrete_softT4Space (X E : Type*) [Nonempty E] :
    @SoftT4Space X E (SoftTopologicalSpace.discrete X E) := by
  let _ := SoftTopologicalSpace.discrete X E
  have hT2 : SoftT2Space X E := discrete_softT2Space X E
  have hNorm : SoftNormalSpace X E := discrete_softNormalSpace X E
  infer_instance

/-- The discrete soft topology on `X` over a subsingleton parameter set `E` is soft regular. -/
theorem discrete_softRegularSpace_of_subsingleton (X E : Type*) [Subsingleton E] :
    @SoftRegularSpace X E (SoftTopologicalSpace.discrete X E) := by
  let _ := SoftTopologicalSpace.discrete X E
  refine softRegularSpace_iff.mpr fun F x hF hxF ↦ ?_
  obtain ⟨e₀, hxe₀⟩ := SoftSet.notMem_iff.mp hxF
  refine ⟨SoftSet.const {x}, F, SoftTopologicalSpace.isSoftOpen_discrete _,
    SoftTopologicalSpace.isSoftOpen_discrete _, fun _ ↦ Set.mem_singleton x,
    SoftSet.subset_refl F, ?_⟩
  ext e y
  simp only [SoftSet.inter_apply, SoftSet.const_apply, SoftSet.empty_apply, Set.mem_inter_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  rwa [Subsingleton.elim e e₀]

/-- The discrete soft topology on `X` over a singleton (nonempty subsingleton) parameter set `E`
is soft $T_3$. -/
theorem discrete_softT3Space_of_subsingleton (X E : Type*) [Nonempty E] [Subsingleton E] :
    @SoftT3Space X E (SoftTopologicalSpace.discrete X E) := by
  let _ := SoftTopologicalSpace.discrete X E
  have hT2 : SoftT2Space X E := discrete_softT2Space X E
  have hReg : SoftRegularSpace X E := discrete_softRegularSpace_of_subsingleton X E
  infer_instance

/-- The discrete soft topology on `Bool` over `Bool` is not soft regular, showing that the
`[Subsingleton E]` hypothesis in `discrete_softRegularSpace_of_subsingleton` is sharp (and that
soft $T_4$ does not imply soft regular in general). -/
theorem discrete_not_softRegularSpace_bool :
    ¬ @SoftRegularSpace Bool Bool (SoftTopologicalSpace.discrete Bool Bool) := by
  intro hReg
  have hconst := @SoftTopologicalSpace.isSoftOpen_const_of_softRegular Bool Bool
    (SoftTopologicalSpace.discrete Bool Bool) hReg (SoftSet.singleAt true Set.univ)
    (SoftTopologicalSpace.isSoftOpen_discrete _) true false
  rw [SoftSet.singleAt_self, SoftSet.singleAt_ne (by decide)] at hconst
  have hmem : true ∈ (∅ : Set Bool) := hconst ▸ Set.mem_univ true
  exact hmem

/-- The discrete soft topology on `Bool` over `Bool` is not soft $T_3$, witnessing together with
`discrete_softT4Space` that soft $T_4$ does not imply soft $T_3$ in general. -/
theorem discrete_not_softT3Space_bool :
    ¬ @SoftT3Space Bool Bool (SoftTopologicalSpace.discrete Bool Bool) :=
  fun h ↦ discrete_not_softRegularSpace_bool h.toSoftRegularSpace

/-- The indiscrete soft topology on `X` over `E` is soft regular. -/
theorem indiscrete_softRegularSpace (X E : Type*) :
    @SoftRegularSpace X E (SoftTopologicalSpace.indiscrete X E) := by
  let _ := SoftTopologicalSpace.indiscrete X E
  refine softRegularSpace_iff.mpr fun F x hF hxF ↦ ?_
  rw [SoftTopologicalSpace.isSoftClosed_def, SoftTopologicalSpace.isSoftOpen_indiscrete_iff] at hF
  rcases hF with hFc | hFc
  · have hFu : F = SoftSet.univ := by
      rw [← SoftSet.compl_compl F, hFc, SoftSet.compl_empty]
    exact False.elim (hxF (hFu ▸ SoftSet.mem_univ x))
  · have hFe : F = ∅ := by
      rw [← SoftSet.compl_compl F, hFc, SoftSet.compl_univ]
    subst hFe
    refine ⟨SoftSet.univ, ∅, (SoftTopologicalSpace.indiscrete X E).isSoftOpen_univ,
      (SoftTopologicalSpace.indiscrete X E).isSoftOpen_empty,
      SoftSet.mem_univ x, SoftSet.subset_refl ∅, SoftSet.inter_empty _⟩

/-- The indiscrete soft topology on `X` over `E` is soft normal. -/
theorem indiscrete_softNormalSpace (X E : Type*) :
    @SoftNormalSpace X E (SoftTopologicalSpace.indiscrete X E) := by
  let _ := SoftTopologicalSpace.indiscrete X E
  refine softNormalSpace_iff.mpr fun F D hF hD hFD ↦ ?_
  rw [SoftTopologicalSpace.isSoftClosed_def,
    SoftTopologicalSpace.isSoftOpen_indiscrete_iff] at hF hD
  rcases hF with hFc | hFc
  · have hFu : F = SoftSet.univ := by
      rw [← SoftSet.compl_compl F, hFc, SoftSet.compl_empty]
    rcases hD with hDc | hDc
    · have hDu : D = SoftSet.univ := by
        rw [← SoftSet.compl_compl D, hDc, SoftSet.compl_empty]
      subst hFu hDu
      refine ⟨SoftSet.univ, SoftSet.univ, (SoftTopologicalSpace.indiscrete X E).isSoftOpen_univ,
        (SoftTopologicalSpace.indiscrete X E).isSoftOpen_univ,
        SoftSet.subset_refl _, SoftSet.subset_refl _, ?_⟩
      simpa using hFD
    · have hDe : D = ∅ := by
        rw [← SoftSet.compl_compl D, hDc, SoftSet.compl_univ]
      subst hDe
      refine ⟨SoftSet.univ, ∅, (SoftTopologicalSpace.indiscrete X E).isSoftOpen_univ,
        (SoftTopologicalSpace.indiscrete X E).isSoftOpen_empty,
        fun _ _ _ ↦ Set.mem_univ _, SoftSet.subset_refl ∅, SoftSet.inter_empty _⟩
  · have hFe : F = ∅ := by
      rw [← SoftSet.compl_compl F, hFc, SoftSet.compl_univ]
    subst hFe
    refine ⟨∅, SoftSet.univ, (SoftTopologicalSpace.indiscrete X E).isSoftOpen_empty,
      (SoftTopologicalSpace.indiscrete X E).isSoftOpen_univ,
      SoftSet.subset_refl ∅, fun _ _ _ ↦ Set.mem_univ _, SoftSet.empty_inter _⟩

/-- The indiscrete soft topology on `Bool` over `Bool` is not soft $T_0$, witnessing that soft
regularity and soft normality do not imply soft $T_0$. -/
theorem indiscrete_not_softT0Space_bool :
    ¬ @SoftT0Space Bool Bool (SoftTopologicalSpace.indiscrete Bool Bool) := by
  intro hT0
  rcases @SoftT0Space.softT0 Bool Bool (SoftTopologicalSpace.indiscrete Bool Bool) hT0
      true false (by decide) with ⟨U, hU, htrue, hfalse⟩ | ⟨V, hV, htrue, hfalse⟩
  · rcases SoftTopologicalSpace.isSoftOpen_indiscrete_iff.mp hU with rfl | rfl
    · exact SoftSet.notMem_empty true htrue
    · exact hfalse (SoftSet.mem_univ false)
  · rcases SoftTopologicalSpace.isSoftOpen_indiscrete_iff.mp hV with rfl | rfl
    · exact SoftSet.notMem_empty false hfalse
    · exact htrue (SoftSet.mem_univ true)

end Witnesses

/-! ### Bridges between point-wise and Shabir–Naz soft separation axioms -/

namespace SoftTopology

section ShabirNazBridge

attribute [local instance 1050] SoftSet.instMembershipSoftPoint

variable {Z : Type*} {E : Type*}

/-- When the parameter set `E` is a singleton (`[Subsingleton E] [Nonempty E]`), point-wise soft
$T_0$ separation (`SoftTopology.IsT0`) coincides with Shabir–Naz soft $T_0$ separation
(`SoftT0Space`). -/
theorem isT0_iff_softT0Space [Subsingleton E] [Nonempty E] (τ : SoftTopology Z E) :
    τ.IsT0 ↔ @SoftT0Space Z E τ := by
  let _ := τ
  obtain ⟨e₀⟩ := ‹Nonempty E›
  rw [isT0_iff, softT0Space_iff]
  constructor
  · intro h x y hxy
    have hpq : (⟨x, e₀⟩ : SoftPoint Z E) ≠ ⟨y, e₀⟩ := fun h' ↦ hxy (SoftPoint.ext_iff.mp h').1
    rcases h hpq with ⟨U, hU, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · refine Or.inl ⟨U, hU, SoftSet.mem_iff.mpr fun e ↦ ?_,
        fun hy' ↦ hy (SoftSet.mem_iff.mp hy' e₀)⟩
      simpa [Subsingleton.elim e e₀] using SoftSet.mem_softPoint_iff.mp hx
    · refine Or.inr ⟨U, hU, fun hx' ↦ hx (SoftSet.mem_iff.mp hx' e₀),
        SoftSet.mem_iff.mpr fun e ↦ ?_⟩
      simpa [Subsingleton.elim e e₀] using SoftSet.mem_softPoint_iff.mp hy
  · intro h p q hpq
    have hxy : p.point ≠ q.point := fun h' ↦
      hpq (SoftPoint.ext h' (Subsingleton.elim p.param q.param))
    rcases h hxy with ⟨U, hU, hx, hy⟩ | ⟨V, hV, hx, hy⟩
    · refine ⟨U, hU, Or.inl ⟨SoftSet.mem_iff.mp hx p.param, fun hq ↦ hy ?_⟩⟩
      exact SoftSet.mem_iff.mpr fun e ↦ by
        simpa [Subsingleton.elim e q.param] using SoftSet.mem_softPoint_iff.mp hq
    · refine ⟨V, hV, Or.inr ⟨SoftSet.mem_iff.mp hy q.param, fun hp ↦ hx ?_⟩⟩
      exact SoftSet.mem_iff.mpr fun e ↦ by
        simpa [Subsingleton.elim e p.param] using SoftSet.mem_softPoint_iff.mp hp

/-- When the parameter set `E` is a singleton (`[Subsingleton E] [Nonempty E]`), point-wise soft
$T_1$ separation (`SoftTopology.IsT1`) coincides with Shabir–Naz soft $T_1$ separation
(`SoftT1Space`). -/
theorem isT1_iff_softT1Space [Subsingleton E] [Nonempty E] (τ : SoftTopology Z E) :
    τ.IsT1 ↔ @SoftT1Space Z E τ := by
  let _ := τ
  obtain ⟨e₀⟩ := ‹Nonempty E›
  rw [isT1_iff, softT1Space_iff]
  constructor
  · intro h x y hxy
    have hpq₁ : (⟨x, e₀⟩ : SoftPoint Z E) ≠ ⟨y, e₀⟩ := fun h' ↦ hxy (SoftPoint.ext_iff.mp h').1
    have hpq₂ : (⟨y, e₀⟩ : SoftPoint Z E) ≠ ⟨x, e₀⟩ := hpq₁.symm
    rcases h hpq₁ with ⟨U, hU, hxU, hyU⟩
    rcases h hpq₂ with ⟨V, hV, hyV, hxV⟩
    refine ⟨⟨U, hU, SoftSet.mem_iff.mpr fun e ↦ ?_,
        fun hy' ↦ hyU (SoftSet.mem_iff.mp hy' e₀)⟩,
      ⟨V, hV, fun hx' ↦ hxV (SoftSet.mem_iff.mp hx' e₀),
        SoftSet.mem_iff.mpr fun e ↦ ?_⟩⟩
    · simpa [Subsingleton.elim e e₀] using SoftSet.mem_softPoint_iff.mp hxU
    · simpa [Subsingleton.elim e e₀] using SoftSet.mem_softPoint_iff.mp hyV
  · intro h p q hpq
    have hxy : p.point ≠ q.point := fun h' ↦
      hpq (SoftPoint.ext h' (Subsingleton.elim p.param q.param))
    obtain ⟨⟨U, hU, hp, hq⟩, _⟩ := h hxy
    refine ⟨U, hU, SoftSet.mem_iff.mp hp p.param, fun hq' ↦ hq ?_⟩
    exact SoftSet.mem_iff.mpr fun e ↦ by
      simpa [Subsingleton.elim e q.param] using SoftSet.mem_softPoint_iff.mp hq'

/-- When the parameter set `E` is a singleton (`[Subsingleton E] [Nonempty E]`), point-wise soft
$T_2$ separation (`SoftTopology.IsT2`) coincides with Shabir–Naz soft $T_2$ separation
(`SoftT2Space`). -/
theorem isT2_iff_softT2Space [Subsingleton E] [Nonempty E] (τ : SoftTopology Z E) :
    τ.IsT2 ↔ @SoftT2Space Z E τ := by
  let _ := τ
  obtain ⟨e₀⟩ := ‹Nonempty E›
  rw [isT2_iff, softT2Space_iff]
  constructor
  · intro h x y hxy
    have hpq : (⟨x, e₀⟩ : SoftPoint Z E) ≠ ⟨y, e₀⟩ := fun h' ↦ hxy (SoftPoint.ext_iff.mp h').1
    rcases h hpq with ⟨U, V, hU, hV, hx, hy, hUV⟩
    refine ⟨U, V, hU, hV, SoftSet.mem_iff.mpr fun e ↦ ?_, SoftSet.mem_iff.mpr fun e ↦ ?_,
      SoftSet.disjoint_iff_inf_eq_bot.mp hUV⟩
    · simpa [Subsingleton.elim e e₀] using SoftSet.mem_softPoint_iff.mp hx
    · simpa [Subsingleton.elim e e₀] using SoftSet.mem_softPoint_iff.mp hy
  · intro h p q hpq
    have hxy : p.point ≠ q.point := fun h' ↦
      hpq (SoftPoint.ext h' (Subsingleton.elim p.param q.param))
    rcases h hxy with ⟨U, V, hU, hV, hp, hq, hUV⟩
    exact ⟨U, V, hU, hV, SoftSet.mem_iff.mp hp p.param, SoftSet.mem_iff.mp hq q.param,
      SoftSet.disjoint_iff_inf_eq_bot.mpr hUV⟩

/-- When `E` is nonempty, `SoftTopology.ofConst t` is Shabir–Naz soft $T_0$ if and only if `t` is
$T_0$ (`T0Space`). -/
theorem softT0Space_ofConst_iff [Nonempty E] (t : TopologicalSpace Z) :
    @SoftT0Space Z E (ofConst t) ↔ @T0Space Z t := by
  let _ := ofConst (E := E) t
  let _ := t
  rw [softT0Space_iff, t0Space_iff_exists_isOpen_xor_mem]
  constructor
  · intro h x y hxy
    rcases h hxy with ⟨U, hU, hx, hy⟩ | ⟨V, hV, hx, hy⟩
    · rcases (isOpen_ofConst_iff (E := E) t).mp hU with ⟨S, hS, rfl⟩
      exact ⟨S, hS, Or.inl ⟨SoftSet.mem_const_iff.mp hx,
        fun hy' ↦ hy (SoftSet.mem_const_iff.mpr hy')⟩⟩
    · rcases (isOpen_ofConst_iff (E := E) t).mp hV with ⟨S, hS, rfl⟩
      exact ⟨S, hS, Or.inr ⟨SoftSet.mem_const_iff.mp hy,
        fun hx' ↦ hx (SoftSet.mem_const_iff.mpr hx')⟩⟩
  · intro h x y hxy
    rcases h hxy with ⟨S, hS, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact Or.inl ⟨SoftSet.const S, (isOpen_ofConst_iff t).mpr ⟨S, hS, rfl⟩,
        SoftSet.mem_const_iff.mpr hx, fun hy' ↦ hy (SoftSet.mem_const_iff.mp hy')⟩
    · exact Or.inr ⟨SoftSet.const S, (isOpen_ofConst_iff t).mpr ⟨S, hS, rfl⟩,
        fun hx' ↦ hx (SoftSet.mem_const_iff.mp hx'), SoftSet.mem_const_iff.mpr hy⟩

/-- When `E` is nonempty, `SoftTopology.ofConst t` is Shabir–Naz soft $T_1$ if and only if `t` is
$T_1$ (`T1Space`). -/
theorem softT1Space_ofConst_iff [Nonempty E] (t : TopologicalSpace Z) :
    @SoftT1Space Z E (ofConst t) ↔ @T1Space Z t := by
  let _ := ofConst (E := E) t
  let _ := t
  rw [softT1Space_iff, t1Space_iff_exists_open]
  constructor
  · intro h x y hxy
    rcases (h hxy).1 with ⟨U, hU, hx, hy⟩
    rcases (isOpen_ofConst_iff (E := E) t).mp hU with ⟨S, hS, rfl⟩
    exact ⟨S, hS, SoftSet.mem_const_iff.mp hx, fun hy' ↦ hy (SoftSet.mem_const_iff.mpr hy')⟩
  · intro h x y hxy
    rcases h hxy with ⟨U, hU, hxU, hyU⟩
    rcases h hxy.symm with ⟨V, hV, hyV, hxV⟩
    exact ⟨⟨SoftSet.const U, (isOpen_ofConst_iff t).mpr ⟨U, hU, rfl⟩,
        SoftSet.mem_const_iff.mpr hxU, fun hy' ↦ hyU (SoftSet.mem_const_iff.mp hy')⟩,
      ⟨SoftSet.const V, (isOpen_ofConst_iff t).mpr ⟨V, hV, rfl⟩,
        fun hx' ↦ hxV (SoftSet.mem_const_iff.mp hx'), SoftSet.mem_const_iff.mpr hyV⟩⟩

/-- When `E` is nonempty, `SoftTopology.ofConst t` is Shabir–Naz soft $T_2$ if and only if `t` is
Hausdorff (`T2Space`). -/
theorem softT2Space_ofConst_iff [Nonempty E] (t : TopologicalSpace Z) :
    @SoftT2Space Z E (ofConst t) ↔ @T2Space Z t := by
  let _ := ofConst (E := E) t
  let _ := t
  rw [softT2Space_iff, t2Space_iff]
  constructor
  · intro h x y hxy
    rcases h hxy with ⟨U, V, hU, hV, hx, hy, hUV⟩
    rcases (isOpen_ofConst_iff (E := E) t).mp hU with ⟨S, hS, rfl⟩
    rcases (isOpen_ofConst_iff (E := E) t).mp hV with ⟨T, hT, rfl⟩
    obtain ⟨e₀⟩ := ‹Nonempty E›
    refine ⟨S, T, hS, hT, SoftSet.mem_const_iff.mp hx, SoftSet.mem_const_iff.mp hy, ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty]
    have he₀ := congrArg (fun F : SoftSet Z E ↦ F e₀) hUV
    simpa [SoftSet.inter_apply, SoftSet.const_apply, SoftSet.empty_apply] using he₀
  · intro h x y hxy
    rcases h hxy with ⟨S, T, hS, hT, hx, hy, hST⟩
    refine ⟨SoftSet.const S, SoftSet.const T, (isOpen_ofConst_iff t).mpr ⟨S, hS, rfl⟩,
      (isOpen_ofConst_iff t).mpr ⟨T, hT, rfl⟩, SoftSet.mem_const_iff.mpr hx,
      SoftSet.mem_const_iff.mpr hy, ?_⟩
    exact SoftSet.ext fun _ ↦ hST.inter_eq

/-- On `(Bool, Bool)`, the constant lift of the discrete topology is Shabir–Naz soft Hausdorff
(`SoftT2Space`). -/
theorem softT2Space_ofConst_bool :
    @SoftT2Space Bool Bool (ofConst (⊥ : TopologicalSpace Bool)) := by
  rw [softT2Space_ofConst_iff]
  let _ : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  infer_instance

/-- On `(Bool, Bool)`, the constant lift of the discrete topology fails point-wise soft $T_0$
separation (`SoftTopology.IsT0`), demonstrating together with `softT2Space_ofConst_bool` that the
Shabir–Naz and point-wise separation axioms diverge when `E` has at least two parameters. -/
theorem not_isT0_ofConst_bool :
    ¬ (ofConst (⊥ : TopologicalSpace Bool) : SoftTopology Bool Bool).IsT0 := by
  intro hT0
  have hpq : (⟨true, true⟩ : SoftPoint Bool Bool) ≠ ⟨true, false⟩ :=
    fun h' ↦ Bool.noConfusion (SoftPoint.ext_iff.mp h').2
  rcases hT0 hpq with ⟨U, hU, ⟨ht, hf⟩ | ⟨hf, ht⟩⟩
  · rcases (isOpen_ofConst_iff (E := Bool) (⊥ : TopologicalSpace Bool)).mp hU with ⟨S, _, rfl⟩
    exact hf (SoftSet.softPoint_mem_const_iff.mpr (SoftSet.softPoint_mem_const_iff.mp ht))
  · rcases (isOpen_ofConst_iff (E := Bool) (⊥ : TopologicalSpace Bool)).mp hU with ⟨S, _, rfl⟩
    exact ht (SoftSet.softPoint_mem_const_iff.mpr (SoftSet.softPoint_mem_const_iff.mp hf))

end ShabirNazBridge

end SoftTopology

end
