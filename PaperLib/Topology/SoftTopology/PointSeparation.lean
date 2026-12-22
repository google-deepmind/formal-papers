module

public import PaperLib.Topology.SoftTopology.Maps
public import PaperLib.Topology.SoftTopology.Subspace

/-!
# Soft Separation Axioms, Stability, Submaximality, and Maximal Soft Topologies

Soft point separation axioms (`IsT0`, `IsT1`, `IsT2`), stable soft topologies (`IsStable`) and
constant soft topology lifting (`ofConst`), soft submaximality (`SoftTopology.IsSubmaximal` and
`SoftSubtopology.IsSubmaximal`), and general `Γ`-maximality (`SoftTopology.IsMaximalWith` and
`SoftSubtopology.IsMaximalWith`).

Under the canonical point-set correspondence `SoftTopology.toTopologicalSpace` from
`PaperLib.Topology.SoftTopology.Defs` and `SoftSubtopology.toTopologicalSpace` from
`PaperLib.Topology.SoftTopology.Subspace`, soft $T_0$, $T_1$, $T_2$, and submaximality coincide
precisely with the crisp topological properties `T0Space`, `T1Space`, `T2Space`, and
`PaperLib.TopologicalSpace.IsSubmaximalSpace` on `SoftPoint Z E` (or
`{p : SoftPoint Z E // p ∈ Y}` for subtopologies), and are therefore preserved by soft
homeomorphisms. Over a nonempty base type `Z`, any stable soft $T_2$ topology forces the
parameter type `E` to be `Subsingleton`. General `Γ`-maximality is characterized both on the
associated crisp topological space and under pushforward (`SoftTopology.coinduced`) along
bijective soft maps.

## Main declarations

- `SoftTopology.IsT0`, `SoftTopology.isT0_def`, `SoftTopology.isT0_iff`,
  `SoftTopology.isT0_iff_t0Space`, `SoftTopology.isT0_discrete`,
  `SoftMap.IsHomeomorph.isT0_iff`: soft $T_0$ separation axiom and homeomorphism invariance.
- `SoftTopology.IsT1`, `SoftTopology.isT1_def`, `SoftTopology.isT1_iff`,
  `SoftTopology.isT1_iff_t1Space`, `SoftTopology.IsT1.isT0`,
  `SoftTopology.isT1_iff_isClosed_point`, `SoftTopology.isT1_of_isClosed_point`,
  `SoftTopology.IsT1.isClosed_point`, `SoftTopology.isT1_discrete`,
  `SoftMap.IsHomeomorph.isT1_iff`: soft $T_1$ separation axiom, closedness of soft points, and
  homeomorphism invariance.
- `SoftTopology.IsT2`, `SoftTopology.isT2_def`, `SoftTopology.isT2_iff`,
  `SoftTopology.isT2_iff_t2Space`, `SoftTopology.IsT2.isT1`, `SoftTopology.IsT2.isT0`,
  `SoftTopology.isT2_discrete`, `SoftMap.IsHomeomorph.isT2_iff`: soft $T_2$ (Hausdorff)
  separation axiom and homeomorphism invariance.
- `SoftTopology.IsStable`, `SoftTopology.isStable_def`, `SoftTopology.isStable_iff`,
  `SoftTopology.IsStable.isClosed`, `SoftTopology.isStable_of_subsingleton`,
  `SoftTopology.IsStable.subsingleton_of_isT2`: stable soft topologies and collapse of parameters
  for stable soft $T_2$ topologies over nonempty base types.
- `SoftTopology.ofConst`, `SoftTopology.ofConst_def`, `SoftTopology.isOpen_ofConst_iff`,
  `SoftTopology.isClosed_ofConst_iff`, `SoftTopology.isStable_ofConst`,
  `SoftTopology.sliceTopology_ofConst`, `SoftTopology.isT2_ofConst`,
  `SoftTopology.isT2_ofConst_iff`: lifting a crisp topology to a constant stable soft topology.
- `SoftTopology.IsSubmaximal`, `SoftTopology.isSubmaximal_def`, `SoftTopology.isSubmaximal_iff`,
  `SoftTopology.isSubmaximal_iff_isSubmaximalSpace`, `SoftTopology.IsSubmaximal.isOpen_of_isDense`,
  `SoftTopology.isSubmaximal_discrete`, `SoftMap.IsHomeomorph.isSubmaximal_iff`: soft submaximal
  ambient spaces.
- `SoftSubtopology.IsSubmaximal`, `SoftSubtopology.isSubmaximal_def`,
  `SoftSubtopology.isSubmaximal_iff`, `SoftSubtopology.isSubmaximal_iff_isSubmaximalSpace`,
  `SoftSubtopology.IsSubmaximal.isOpen_of_isDense`, `SoftSubtopology.isSubmaximal_top`: soft
  submaximal subspaces.
- `SoftTopology.IsMaximalWith`, `SoftTopology.isMaximalWith_def`,
  `SoftTopology.isMaximalWith_iff`, `SoftTopology.IsMaximalWith.prop`,
  `SoftTopology.IsMaximalWith.not_prop_of_lt`, `SoftTopology.IsMaximalWith.eq_of_le`,
  `SoftTopology.IsMaximalWith.congr`, `SoftTopology.isMaximalWith_iff_toTopologicalSpace`,
  `SoftTopology.isMaximalWith_iff_toTopologicalSpace_of`,
  `SoftTopology.isMaximalWith_coinduced_iff`, `SoftTopology.isMaximalWith_coinduced_iff_of`,
  `SoftMap.IsHomeomorph.coinduced_eq`, `SoftMap.IsHomeomorph.isMaximalWith_iff`,
  `SoftTopology.isMaximalWith_isT2_discrete`: general `Γ`-maximality for soft topologies.
- `SoftSubtopology.IsMaximalWith`, `SoftSubtopology.isMaximalWith_def`,
  `SoftSubtopology.isMaximalWith_iff`, `SoftSubtopology.IsMaximalWith.prop`,
  `SoftSubtopology.IsMaximalWith.not_prop_of_lt`, `SoftSubtopology.IsMaximalWith.eq_of_le`,
  `SoftSubtopology.IsMaximalWith.congr`, `SoftSubtopology.isMaximalWith_iff_toTopologicalSpace`,
  `SoftSubtopology.isMaximalWith_iff_toTopologicalSpace_of`: general `Γ`-maximality for soft
  subtopologies.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Topology

universe u v u₁ u₂ v₁ v₂

namespace SoftTopology

/-! ### Soft separation axioms -/

section Separation

variable {Z : Type u} {E : Type v}

private lemma disjoint_ofPointSet_iff {S T : Set (SoftPoint Z E)} :
    Disjoint (SoftSet.ofPointSet S) (SoftSet.ofPointSet T) ↔ Disjoint S T := by
  rw [SoftSet.disjoint_iff_inf_eq_bot, ← SoftSet.ofPointSet_inter,
    ← SoftSet.toPointSet_injective.eq_iff, SoftSet.toPointSet_ofPointSet, SoftSet.toPointSet_bot,
    Set.disjoint_iff_inter_eq_empty]

private lemma disjoint_toPointSet_iff {U V : SoftSet Z E} :
    Disjoint U.toPointSet V.toPointSet ↔ Disjoint U V := by
  rw [Set.disjoint_iff_inter_eq_empty, ← SoftSet.toPointSet_inf, ← SoftSet.toPointSet_bot,
    SoftSet.toPointSet_injective.eq_iff, SoftSet.disjoint_iff_inf_eq_bot]

/-- A soft topology `τ` is **soft $T_0$** if any two distinct soft points `p ≠ q` are separated by
some `τ`-open soft set containing one and not the other. -/
@[expose]
def IsT0 (τ : SoftTopology Z E) : Prop :=
  ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q → ∃ U, τ.IsOpen U ∧ ((p ∈ U ∧ q ∉ U) ∨ (q ∈ U ∧ p ∉ U))

/-- Definitional unfolding of `SoftTopology.IsT0`. -/
theorem isT0_def (τ : SoftTopology Z E) :
    τ.IsT0 =
      ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q → ∃ U, τ.IsOpen U ∧ ((p ∈ U ∧ q ∉ U) ∨ (q ∈ U ∧ p ∉ U)) :=
  rfl

/-- Characterization of `SoftTopology.IsT0`. -/
@[grind =]
theorem isT0_iff {τ : SoftTopology Z E} :
    τ.IsT0 ↔
      ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q → ∃ U, τ.IsOpen U ∧ ((p ∈ U ∧ q ∉ U) ∨ (q ∈ U ∧ p ∉ U)) :=
  Iff.rfl

/-- `τ` is soft $T_0$ if and only if the crisp topology `τ.toTopologicalSpace` on `SoftPoint Z E`
is $T_0$. -/
@[simp]
theorem isT0_iff_t0Space (τ : SoftTopology Z E) :
    τ.IsT0 ↔ @T0Space (SoftPoint Z E) τ.toTopologicalSpace := by
  let := τ.toTopologicalSpace
  rw [isT0_iff, t0Space_iff_exists_isOpen_xor_mem]
  refine ⟨fun h p q hpq ↦ ?_, fun h p q hpq ↦ ?_⟩
  · rcases h hpq with ⟨U, hU, hmem⟩
    exact ⟨U.toPointSet, (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU, by
      simpa only [Xor, SoftSet.mem_toPointSet_iff] using hmem⟩
  · rcases h hpq with ⟨S, hS, hmem⟩
    exact ⟨SoftSet.ofPointSet S, (isOpen_toTopologicalSpace_iff τ).mp hS, by
      simpa only [Xor, SoftSet.mem_ofPointSet_iff] using hmem⟩

/-- A soft topology `τ` is **soft $T_1$** if for any two distinct soft points `p ≠ q`, there is a
`τ`-open soft set containing `p` and not `q`. -/
@[expose]
def IsT1 (τ : SoftTopology Z E) : Prop :=
  ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q → ∃ U, τ.IsOpen U ∧ p ∈ U ∧ q ∉ U

/-- Definitional unfolding of `SoftTopology.IsT1`. -/
theorem isT1_def (τ : SoftTopology Z E) :
    τ.IsT1 = ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q → ∃ U, τ.IsOpen U ∧ p ∈ U ∧ q ∉ U :=
  rfl

/-- Characterization of `SoftTopology.IsT1`. -/
@[grind =]
theorem isT1_iff {τ : SoftTopology Z E} :
    τ.IsT1 ↔ ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q → ∃ U, τ.IsOpen U ∧ p ∈ U ∧ q ∉ U :=
  Iff.rfl

/-- `τ` is soft $T_1$ if and only if the crisp topology `τ.toTopologicalSpace` on `SoftPoint Z E`
is $T_1$. -/
@[simp]
theorem isT1_iff_t1Space (τ : SoftTopology Z E) :
    τ.IsT1 ↔ @T1Space (SoftPoint Z E) τ.toTopologicalSpace := by
  let := τ.toTopologicalSpace
  rw [isT1_iff, t1Space_iff_exists_open]
  refine ⟨fun h p q hpq ↦ ?_, fun h p q hpq ↦ ?_⟩
  · rcases h hpq with ⟨U, hU, hp, hq⟩
    exact ⟨U.toPointSet, (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU,
      SoftSet.mem_toPointSet_iff.mpr hp, fun hq' ↦ hq (SoftSet.mem_toPointSet_iff.mp hq')⟩
  · rcases h hpq with ⟨S, hS, hp, hq⟩
    exact ⟨SoftSet.ofPointSet S, (isOpen_toTopologicalSpace_iff τ).mp hS,
      SoftSet.mem_ofPointSet_iff.mpr hp, fun hq' ↦ hq (SoftSet.mem_ofPointSet_iff.mp hq')⟩

/-- Every soft $T_1$ topology is soft $T_0$. -/
theorem IsT1.isT0 {τ : SoftTopology Z E} (h : τ.IsT1) : τ.IsT0 := fun _ _ hpq ↦ by
  rcases h hpq with ⟨U, hU, hp, hq⟩
  exact ⟨U, hU, Or.inl ⟨hp, hq⟩⟩

/-- A soft topology `τ` is soft $T_1$ if and only if every singleton soft point
`SoftSet.singlePoint z e` is `τ`-closed. -/
theorem isT1_iff_isClosed_point (τ : SoftTopology Z E) :
    τ.IsT1 ↔ ∀ z e, τ.IsClosed (SoftSet.singlePoint z e) := by
  let := τ.toTopologicalSpace
  rw [isT1_iff_t1Space]
  refine ⟨fun h z e ↦ ?_, fun h ↦ ⟨fun ⟨z, e⟩ ↦ ?_⟩⟩
  · have hc : _root_.IsClosed ({(⟨z, e⟩ : SoftPoint Z E)} : Set (SoftPoint Z E)) :=
      _root_.isClosed_singleton
    rwa [isClosed_toTopologicalSpace_iff, ← SoftSet.toPointSet_singlePoint,
      SoftSet.ofPointSet_toPointSet] at hc
  · rw [isClosed_toTopologicalSpace_iff, ← SoftSet.toPointSet_singlePoint,
      SoftSet.ofPointSet_toPointSet]
    exact h z e

/-- If every singleton soft point is `τ`-closed, then `τ` is soft $T_1$. -/
theorem isT1_of_isClosed_point {τ : SoftTopology Z E}
    (h : ∀ z e, τ.IsClosed (SoftSet.singlePoint z e)) : τ.IsT1 :=
  (isT1_iff_isClosed_point τ).mpr h

/-- In a soft $T_1$ topology, every singleton soft point `SoftSet.singlePoint z e` is soft
closed. -/
theorem IsT1.isClosed_point {τ : SoftTopology Z E} (h : τ.IsT1) (z : Z) (e : E) :
    τ.IsClosed (SoftSet.singlePoint z e) :=
  (isT1_iff_isClosed_point τ).mp h z e

/-- A soft topology `τ` is **soft $T_2$** (soft Hausdorff) if any two distinct soft points `p ≠ q`
admit disjoint `τ`-open soft neighborhoods `U` and `V`. -/
@[expose]
def IsT2 (τ : SoftTopology Z E) : Prop :=
  ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q →
    ∃ U V, τ.IsOpen U ∧ τ.IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V

/-- Definitional unfolding of `SoftTopology.IsT2`. -/
theorem isT2_def (τ : SoftTopology Z E) :
    τ.IsT2 =
      ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q →
        ∃ U V, τ.IsOpen U ∧ τ.IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V :=
  rfl

/-- Characterization of `SoftTopology.IsT2`. -/
@[grind =]
theorem isT2_iff {τ : SoftTopology Z E} :
    τ.IsT2 ↔
      ∀ ⦃p q : SoftPoint Z E⦄, p ≠ q →
        ∃ U V, τ.IsOpen U ∧ τ.IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V :=
  Iff.rfl

/-- `τ` is soft $T_2$ if and only if the crisp topology `τ.toTopologicalSpace` on `SoftPoint Z E`
is Hausdorff (`T2Space`). -/
@[simp]
theorem isT2_iff_t2Space (τ : SoftTopology Z E) :
    τ.IsT2 ↔ @T2Space (SoftPoint Z E) τ.toTopologicalSpace := by
  let := τ.toTopologicalSpace
  rw [isT2_iff, t2Space_iff]
  refine ⟨fun h p q hpq ↦ ?_, fun h p q hpq ↦ ?_⟩
  · rcases h hpq with ⟨U, V, hU, hV, hp, hq, hUV⟩
    exact ⟨U.toPointSet, V.toPointSet,
      (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hU,
      (isOpen_toTopologicalSpace_toPointSet_iff τ).mpr hV,
      SoftSet.mem_toPointSet_iff.mpr hp, SoftSet.mem_toPointSet_iff.mpr hq,
      disjoint_toPointSet_iff.mpr hUV⟩
  · rcases h hpq with ⟨S, T, hS, hT, hp, hq, hST⟩
    exact ⟨SoftSet.ofPointSet S, SoftSet.ofPointSet T,
      (isOpen_toTopologicalSpace_iff τ).mp hS, (isOpen_toTopologicalSpace_iff τ).mp hT,
      SoftSet.mem_ofPointSet_iff.mpr hp, SoftSet.mem_ofPointSet_iff.mpr hq,
      disjoint_ofPointSet_iff.mpr hST⟩

/-- Every soft $T_2$ topology is soft $T_1$. -/
theorem IsT2.isT1 {τ : SoftTopology Z E} (h : τ.IsT2) : τ.IsT1 := fun _ q hpq ↦ by
  rcases h hpq with ⟨U, V, hU, _, hp, hqV, hUV⟩
  refine ⟨U, hU, hp, fun hqU ↦ ?_⟩
  have hbot : q ∈ (⊥ : SoftSet Z E) := by
    rw [← SoftSet.disjoint_iff_inf_eq_bot.mp hUV]
    exact ⟨hqU, hqV⟩
  exact hbot

/-- Every soft $T_2$ topology is soft $T_0$. -/
theorem IsT2.isT0 {τ : SoftTopology Z E} (h : τ.IsT2) : τ.IsT0 :=
  h.isT1.isT0

/-- The discrete soft topology `⊤` is soft $T_2$. -/
theorem isT2_discrete : (⊤ : SoftTopology Z E).IsT2 := by
  intro p q hpq
  refine ⟨SoftSet.singlePoint p.point p.param, SoftSet.singlePoint q.point q.param,
    top_isOpen _, top_isOpen _, SoftSet.mem_singlePoint_iff.mpr rfl,
    SoftSet.mem_singlePoint_iff.mpr rfl, ?_⟩
  rw [SoftSet.disjoint_iff_inf_eq_bot, SoftSet.ext_iff_mem]
  intro r
  simp only [SoftSet.mem_inf, SoftSet.mem_singlePoint_iff, SoftSet.mem_bot, iff_false, not_and]
  rintro hrp hrq
  exact hpq (hrp.symm.trans hrq)

/-- The discrete soft topology `⊤` is soft $T_1$. -/
theorem isT1_discrete : (⊤ : SoftTopology Z E).IsT1 :=
  isT2_discrete.isT1

/-- The discrete soft topology `⊤` is soft $T_0$. -/
theorem isT0_discrete : (⊤ : SoftTopology Z E).IsT0 :=
  isT1_discrete.isT0

/-- Soft $T_0$ separation is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isT0_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsT0 ↔ σ.IsT0 := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  let e := hf.toPointMap.homeomorph
  rw [isT0_iff_t0Space, isT0_iff_t0Space]
  exact ⟨fun _ ↦ e.t0Space, fun _ ↦ e.symm.t0Space⟩

/-- Soft $T_1$ separation is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isT1_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsT1 ↔ σ.IsT1 := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  let e := hf.toPointMap.homeomorph
  rw [isT1_iff_t1Space, isT1_iff_t1Space]
  exact ⟨fun _ ↦ e.t1Space, fun _ ↦ e.symm.t1Space⟩

/-- Soft $T_2$ separation is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isT2_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsT2 ↔ σ.IsT2 := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  let e := hf.toPointMap.homeomorph
  rw [isT2_iff_t2Space, isT2_iff_t2Space]
  exact ⟨fun _ ↦ e.t2Space, fun _ ↦ e.symm.t2Space⟩

end Separation

/-! ### Stable soft topologies and constant soft topology lifting -/

section StableAndConst

variable {Z : Type u} {E : Type v}

/-- A soft topology `τ` is **stable** if every `τ`-open soft set is stable (`SoftSet.IsStable`),
meaning all of its parameter fibers coincide. -/
@[expose]
def IsStable (τ : SoftTopology Z E) : Prop :=
  ∀ ⦃U : SoftSet Z E⦄, τ.IsOpen U → SoftSet.IsStable U

/-- Definitional unfolding of `SoftTopology.IsStable`. -/
theorem isStable_def (τ : SoftTopology Z E) :
    τ.IsStable = ∀ ⦃U : SoftSet Z E⦄, τ.IsOpen U → SoftSet.IsStable U :=
  rfl

/-- Characterization of `SoftTopology.IsStable`. -/
@[grind =]
theorem isStable_iff {τ : SoftTopology Z E} :
    τ.IsStable ↔ ∀ ⦃U : SoftSet Z E⦄, τ.IsOpen U → SoftSet.IsStable U :=
  Iff.rfl

/-- Every soft closed set in a stable soft topology is stable. -/
theorem IsStable.isClosed {τ : SoftTopology Z E} (h : τ.IsStable) {F : SoftSet Z E}
    (hF : τ.IsClosed F) : SoftSet.IsStable F := by
  rcases SoftSet.isStable_iff.mp (h ((τ.isOpen_compl_iff).mpr hF)) with ⟨Y, hY⟩
  refine SoftSet.isStable_iff.mpr ⟨Yᶜ, fun e ↦ ?_⟩
  have he : (F e)ᶜ = Y := by
    rw [← SoftSet.compl_apply]
    exact hY e
  rw [← compl_compl (F e), he]

/-- Any soft topology over a `Subsingleton` parameter type is stable. -/
theorem isStable_of_subsingleton [Subsingleton E] (τ : SoftTopology Z E) : τ.IsStable := by
  intro U _
  by_cases hE : Nonempty E
  · obtain ⟨e₀⟩ := hE
    exact SoftSet.isStable_iff.mpr ⟨U e₀, fun e ↦ congrArg U (Subsingleton.elim e e₀)⟩
  · exact SoftSet.isStable_iff.mpr ⟨∅, fun e ↦ False.elim (hE ⟨e⟩)⟩

/-- Any stable soft $T_2$ topology over a nonempty base type forces the parameter type `E` to be
`Subsingleton`. -/
theorem IsStable.subsingleton_of_isT2 [Nonempty Z] {τ : SoftTopology Z E}
    (hs : τ.IsStable) (ht2 : τ.IsT2) : Subsingleton E := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  by_contra hne
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hpq : (⟨z₀, e₁⟩ : SoftPoint Z E) ≠ ⟨z₀, e₂⟩ := fun h ↦
    hne (SoftPoint.ext_iff.mp h).2
  rcases ht2 hpq with ⟨U, V, hU, _, hp, hq, hUV⟩
  rcases SoftSet.isStable_iff.mp (hs hU) with ⟨Y, hY⟩
  have hzU₁ : z₀ ∈ U e₁ := hp
  have hzU₂ : z₀ ∈ U e₂ := by
    rw [hY e₂, ← hY e₁]
    exact hzU₁
  exact (SoftSet.disjoint_iff.mp hUV e₂).notMem_of_mem_left hzU₂ hq

/-- Lift a crisp `TopologicalSpace Z` to a soft topology `ofConst t` on `(Z, E)` whose open soft
sets are the constant soft sets `SoftSet.const S` for `t`-open sets `S`. -/
@[expose]
def ofConst (t : TopologicalSpace Z) : SoftTopology Z E where
  IsOpen U := ∃ S, IsOpen[t] S ∧ U = SoftSet.const S
  isOpen_bot := ⟨∅, @isOpen_empty _ t, SoftSet.ext_iff_apply.mpr fun _ ↦ rfl⟩
  isOpen_top := ⟨Set.univ, @isOpen_univ _ t, SoftSet.ext_iff_apply.mpr fun _ ↦ rfl⟩
  isOpen_inter := by
    rintro _ _ ⟨S₁, hS₁, rfl⟩ ⟨S₂, hS₂, rfl⟩
    exact ⟨S₁ ∩ S₂, @IsOpen.inter _ t _ _ hS₁ hS₂, SoftSet.ext_iff_apply.mpr fun _ ↦ rfl⟩
  isOpen_sSup := by
    intro 𝒮 h𝒮
    classical
    choose A hA using fun U : 𝒮 ↦ h𝒮 U.val U.property
    refine ⟨⋃ U : 𝒮, A U, @isOpen_iUnion _ 𝒮 t _ fun U ↦ (hA U).1, ?_⟩
    refine SoftSet.ext_iff_apply.mpr fun e ↦ ?_
    rw [SoftSet.sSup_apply, SoftSet.const_apply]
    ext z
    simp only [Set.mem_iUnion, exists_prop, Subtype.exists]
    refine ⟨fun ⟨U, hU, hz⟩ ↦ ⟨U, hU, ?_⟩, fun ⟨U, hU, hz⟩ ↦ ⟨U, hU, ?_⟩⟩
    · have hUe : U e = A ⟨U, hU⟩ :=
        (congrArg (fun X : SoftSet Z E ↦ X e) (hA ⟨U, hU⟩).2).trans (SoftSet.const_apply _ e)
      change z ∈ U e at hz
      rwa [hUe] at hz
    · have hUe : U e = A ⟨U, hU⟩ :=
        (congrArg (fun X : SoftSet Z E ↦ X e) (hA ⟨U, hU⟩).2).trans (SoftSet.const_apply _ e)
      change z ∈ U e
      rwa [hUe]

/-- Definitional unfolding of `SoftTopology.ofConst`. -/
theorem ofConst_def (t : TopologicalSpace Z) :
    (ofConst t : SoftTopology Z E).IsOpen = fun U ↦ ∃ S, IsOpen[t] S ∧ U = SoftSet.const S :=
  rfl

/-- Characterization of open soft sets in `SoftTopology.ofConst t`. -/
@[simp]
theorem isOpen_ofConst_iff (t : TopologicalSpace Z) {U : SoftSet Z E} :
    (ofConst t : SoftTopology Z E).IsOpen U ↔ ∃ S, IsOpen[t] S ∧ U = SoftSet.const S :=
  Iff.rfl

private lemma compl_const (S : Set Z) :
    (SoftSet.const S : SoftSet Z E)ᶜ = SoftSet.const Sᶜ :=
  SoftSet.ext_iff_apply.mpr fun _ ↦ rfl

/-- Characterization of closed soft sets in `SoftTopology.ofConst t`. -/
@[simp]
theorem isClosed_ofConst_iff (t : TopologicalSpace Z) {F : SoftSet Z E} :
    (ofConst t : SoftTopology Z E).IsClosed F ↔ ∃ K, IsClosed[t] K ∧ F = SoftSet.const K := by
  rw [← isOpen_compl_iff, isOpen_ofConst_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, hF⟩
    refine ⟨Sᶜ, @IsOpen.isClosed_compl _ t _ hS, ?_⟩
    rw [← compl_compl F, hF, compl_const]
  · rintro ⟨K, hK, rfl⟩
    exact ⟨Kᶜ, @IsClosed.isOpen_compl _ t _ hK, (compl_const K).symm⟩

/-- Every lifted constant soft topology `SoftTopology.ofConst t` is stable. -/
@[simp]
theorem isStable_ofConst (t : TopologicalSpace Z) : (ofConst t : SoftTopology Z E).IsStable := by
  rintro U hU
  rcases (isOpen_ofConst_iff t).mp hU with ⟨S, _, rfl⟩
  exact SoftSet.isStable_const S

/-- Every parameter slice of `SoftTopology.ofConst t` recovers the crisp topology `t`. -/
theorem sliceTopology_ofConst (t : TopologicalSpace Z) (e : E) :
    (ofConst t : SoftTopology Z E).sliceTopology e = t := by
  ext S
  rw [isOpen_sliceTopology_iff]
  refine ⟨?_, fun hS ↦ ⟨SoftSet.const S, (isOpen_ofConst_iff t).mpr ⟨S, hS, rfl⟩,
    SoftSet.const_apply S e⟩⟩
  rintro ⟨U, hU, rfl⟩
  rcases (isOpen_ofConst_iff t).mp hU with ⟨T, hT, rfl⟩
  rwa [SoftSet.const_apply]

/-- If `E` is `Subsingleton` and `t` is Hausdorff, then `SoftTopology.ofConst t` is soft $T_2$. -/
theorem isT2_ofConst [Subsingleton E] {t : TopologicalSpace Z} (ht : @T2Space Z t) :
    (ofConst t : SoftTopology Z E).IsT2 := by
  intro p q hpq
  have hne : p.point ≠ q.point := fun h ↦
    hpq (SoftPoint.ext h (Subsingleton.elim p.param q.param))
  rcases @t2_separation Z t ht _ _ hne with ⟨U, V, hU, hV, hp, hq, hUV⟩
  refine ⟨SoftSet.const U, SoftSet.const V, (isOpen_ofConst_iff t).mpr ⟨U, hU, rfl⟩,
    (isOpen_ofConst_iff t).mpr ⟨V, hV, rfl⟩, SoftSet.softPoint_mem_const_iff.mpr hp,
    SoftSet.softPoint_mem_const_iff.mpr hq, SoftSet.disjoint_iff.mpr fun _ ↦ hUV⟩

/-- When `E` is a singleton (both `Subsingleton E` and `Nonempty E`), `SoftTopology.ofConst t` is
soft $T_2$ if and only if `t` is Hausdorff (`T2Space`). -/
theorem isT2_ofConst_iff [Subsingleton E] [Nonempty E] (t : TopologicalSpace Z) :
    (ofConst t : SoftTopology Z E).IsT2 ↔ @T2Space Z t := by
  refine ⟨fun h ↦ ?_, isT2_ofConst⟩
  let := t
  rw [t2Space_iff]
  obtain ⟨e₀⟩ := ‹Nonempty E›
  intro z₁ z₂ hz
  have hpq : (⟨z₁, e₀⟩ : SoftPoint Z E) ≠ ⟨z₂, e₀⟩ := fun h' ↦ hz (SoftPoint.ext_iff.mp h').1
  rcases h hpq with ⟨U, V, hU, hV, hz₁, hz₂, hUV⟩
  rcases (isOpen_ofConst_iff t).mp hU with ⟨S₁, hS₁, rfl⟩
  rcases (isOpen_ofConst_iff t).mp hV with ⟨S₂, hS₂, rfl⟩
  exact ⟨S₁, S₂, hS₁, hS₂, SoftSet.softPoint_mem_const_iff.mp hz₁,
    SoftSet.softPoint_mem_const_iff.mp hz₂, SoftSet.disjoint_iff.mp hUV e₀⟩

end StableAndConst

/-! ### Soft submaximality -/

section Submaximal

variable {Z : Type u} {E : Type v}

/-- A soft topology `τ` is **soft submaximal** if every `τ`-dense soft set is `τ`-open. -/
@[expose]
def IsSubmaximal (τ : SoftTopology Z E) : Prop :=
  ∀ ⦃D : SoftSet Z E⦄, τ.IsDense D → τ.IsOpen D

/-- Definitional unfolding of `SoftTopology.IsSubmaximal`. -/
theorem isSubmaximal_def (τ : SoftTopology Z E) :
    τ.IsSubmaximal = ∀ ⦃D : SoftSet Z E⦄, τ.IsDense D → τ.IsOpen D :=
  rfl

/-- Characterization of `SoftTopology.IsSubmaximal`. -/
@[grind =]
theorem isSubmaximal_iff {τ : SoftTopology Z E} :
    τ.IsSubmaximal ↔ ∀ ⦃D : SoftSet Z E⦄, τ.IsDense D → τ.IsOpen D :=
  Iff.rfl

/-- `τ` is soft submaximal if and only if `τ.toTopologicalSpace` is a submaximal crisp space. -/
@[simp]
theorem isSubmaximal_iff_isSubmaximalSpace (τ : SoftTopology Z E) :
    τ.IsSubmaximal ↔
      @PaperLib.TopologicalSpace.IsSubmaximalSpace (SoftPoint Z E) τ.toTopologicalSpace := by
  let := τ.toTopologicalSpace
  rw [isSubmaximal_iff, PaperLib.TopologicalSpace.isSubmaximalSpace_iff]
  refine ⟨fun h S hS ↦ ?_, fun h D hD ↦ ?_⟩
  · have hD : τ.IsDense (SoftSet.ofPointSet S) :=
      (isDense_iff_dense_toPointSet τ).mpr (by rwa [SoftSet.toPointSet_ofPointSet])
    exact (isOpen_toTopologicalSpace_iff τ).mpr (h hD)
  · have hS : Dense D.toPointSet := (isDense_iff_dense_toPointSet τ).mp hD
    exact (isOpen_toTopologicalSpace_toPointSet_iff τ).mp (h D.toPointSet hS)

/-- In a soft submaximal topology, every soft dense set is soft open. -/
theorem IsSubmaximal.isOpen_of_isDense {τ : SoftTopology Z E} (h : τ.IsSubmaximal)
    {D : SoftSet Z E} (hD : τ.IsDense D) : τ.IsOpen D :=
  h hD

/-- The discrete soft topology `⊤` is soft submaximal. -/
theorem isSubmaximal_discrete : (⊤ : SoftTopology Z E).IsSubmaximal := fun D _ ↦ top_isOpen D

/-- Soft submaximality is preserved by soft homeomorphisms. -/
theorem _root_.SoftMap.IsHomeomorph.isSubmaximal_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ : SoftTopology Z E} {σ : SoftTopology Y E'} {f : SoftMap Z E Y E'}
    (hf : f.IsHomeomorph τ σ) : τ.IsSubmaximal ↔ σ.IsSubmaximal := by
  let := τ.toTopologicalSpace
  let := σ.toTopologicalSpace
  rw [isSubmaximal_iff_isSubmaximalSpace, isSubmaximal_iff_isSubmaximalSpace]
  exact PaperLib.TopologicalSpace.Homeomorph.isSubmaximalSpace_iff (hf.toPointMap.homeomorph)

end Submaximal

/-! ### General `Γ`-maximality for soft topologies -/

section MaximalWith

variable {Z : Type u} {E : Type v}

/-- A soft topology `τ` is **`Γ`-maximal** (`τ.IsMaximalWith Γ`) if `Γ τ` holds and no strictly
finer soft topology `τ < τ'` satisfies `Γ τ'`. -/
@[expose]
def IsMaximalWith (Γ : SoftTopology Z E → Prop) (τ : SoftTopology Z E) : Prop :=
  Γ τ ∧ ∀ τ', τ < τ' → ¬ Γ τ'

/-- Definitional unfolding of `SoftTopology.IsMaximalWith`. -/
theorem isMaximalWith_def (Γ : SoftTopology Z E → Prop) (τ : SoftTopology Z E) :
    τ.IsMaximalWith Γ = (Γ τ ∧ ∀ τ', τ < τ' → ¬ Γ τ') :=
  rfl

/-- Characterization of `SoftTopology.IsMaximalWith`. -/
@[simp, grind =]
theorem isMaximalWith_iff {Γ : SoftTopology Z E → Prop} {τ : SoftTopology Z E} :
    τ.IsMaximalWith Γ ↔ Γ τ ∧ ∀ τ', τ < τ' → ¬ Γ τ' :=
  Iff.rfl

/-- A `Γ`-maximal soft topology satisfies `Γ`. -/
theorem IsMaximalWith.prop {Γ : SoftTopology Z E → Prop} {τ : SoftTopology Z E}
    (h : τ.IsMaximalWith Γ) : Γ τ :=
  h.1

/-- Any soft topology strictly finer than a `Γ`-maximal soft topology fails to satisfy `Γ`. -/
theorem IsMaximalWith.not_prop_of_lt {Γ : SoftTopology Z E → Prop} {τ τ' : SoftTopology Z E}
    (h : τ.IsMaximalWith Γ) (hlt : τ < τ') : ¬ Γ τ' :=
  h.2 τ' hlt

/-- Any `Γ`-satisfying soft topology `τ'` finer than a `Γ`-maximal soft topology `τ` equals
`τ`. -/
theorem IsMaximalWith.eq_of_le {Γ : SoftTopology Z E → Prop} {τ τ' : SoftTopology Z E}
    (h : τ.IsMaximalWith Γ) (hle : τ ≤ τ') (hΓ : Γ τ') : τ = τ' :=
  hle.eq_of_not_lt fun hlt ↦ h.2 τ' hlt hΓ

/-- Congruence of `SoftTopology.IsMaximalWith` along pointwise-equivalent properties. -/
theorem IsMaximalWith.congr {Γ₁ Γ₂ : SoftTopology Z E → Prop} {τ : SoftTopology Z E}
    (hΓ : ∀ σ, Γ₁ σ ↔ Γ₂ σ) : τ.IsMaximalWith Γ₁ ↔ τ.IsMaximalWith Γ₂ := by
  simp only [isMaximalWith_iff, hΓ]

/-- `τ` is `Γ`-maximal as a soft topology if and only if `τ.toTopologicalSpace` is maximal with
respect to `fun t ↦ Γ (ofTopologicalSpace t)`. -/
theorem isMaximalWith_iff_toTopologicalSpace (Γ : SoftTopology Z E → Prop)
    (τ : SoftTopology Z E) :
    τ.IsMaximalWith Γ ↔
      PaperLib.TopologicalSpace.IsMaximalWith (fun t ↦ Γ (ofTopologicalSpace t))
        τ.toTopologicalSpace := by
  rw [isMaximalWith_iff, PaperLib.TopologicalSpace.isMaximalWith_iff,
    ofTopologicalSpace_toTopologicalSpace]
  refine and_congr_right fun _ ↦ ⟨fun h t' ht' hΓ ↦ ?_, fun h τ' hτ' hΓ ↦ ?_⟩
  · refine h (ofTopologicalSpace t') ?_ hΓ
    rw [← (orderIsoTopologicalSpaceDual (Z := Z) (E := E)).lt_iff_lt,
      orderIsoTopologicalSpaceDual_apply, orderIsoTopologicalSpaceDual_apply,
      OrderDual.toDual_lt_toDual, toTopologicalSpace_ofTopologicalSpace]
    exact ht'
  · refine h τ'.toTopologicalSpace ?_ (by rwa [ofTopologicalSpace_toTopologicalSpace])
    rw [← (orderIsoTopologicalSpaceDual (Z := Z) (E := E)).lt_iff_lt,
      orderIsoTopologicalSpaceDual_apply, orderIsoTopologicalSpaceDual_apply,
      OrderDual.toDual_lt_toDual] at hτ'
    exact hτ'

/-- Transport `SoftTopology.IsMaximalWith` to `PaperLib.TopologicalSpace.IsMaximalWith` along any
equivalence `∀ σ, Γ σ ↔ Γ' σ.toTopologicalSpace`. -/
theorem isMaximalWith_iff_toTopologicalSpace_of {Γ : SoftTopology Z E → Prop}
    {Γ' : TopologicalSpace (SoftPoint Z E) → Prop}
    (hΓ : ∀ σ, Γ σ ↔ Γ' σ.toTopologicalSpace) (τ : SoftTopology Z E) :
    τ.IsMaximalWith Γ ↔ PaperLib.TopologicalSpace.IsMaximalWith Γ' τ.toTopologicalSpace := by
  rw [isMaximalWith_iff_toTopologicalSpace]
  simp_rw [hΓ, toTopologicalSpace_ofTopologicalSpace]

private noncomputable def coinducedOrderIso {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} (f : SoftMap Y E' Z E) (hf : f.Bijective) :
    SoftTopology Y E' ≃o SoftTopology Z E where
  toFun := coinduced f
  invFun := coinduced (f.symm hf)
  left_inv τ' := by rw [← coinduced_comp, SoftMap.symm_comp, coinduced_id]
  right_inv τ := by rw [← coinduced_comp, SoftMap.comp_symm, coinduced_id]
  map_rel_iff' {τ₁' τ₂'} := by
    change coinduced f τ₁' ≤ coinduced f τ₂' ↔ τ₁' ≤ τ₂'
    refine ⟨fun h ↦ ?_, coinduced_mono f⟩
    have h' := coinduced_mono (f.symm hf) h
    rwa [← coinduced_comp, SoftMap.symm_comp, coinduced_id, ← coinduced_comp, SoftMap.symm_comp,
      coinduced_id] at h'

/-- Transport `SoftTopology.IsMaximalWith` along pushforward `SoftTopology.coinduced` by a
bijective soft function `f`. -/
theorem isMaximalWith_coinduced_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
    {f : SoftMap Y E' Z E} (hf : f.Bijective) (Γ : SoftTopology Z E → Prop)
    (τ' : SoftTopology Y E') :
    (coinduced f τ').IsMaximalWith Γ ↔ τ'.IsMaximalWith (fun σ ↦ Γ (coinduced f σ)) := by
  let e := coinducedOrderIso f hf
  have he : ∀ σ, e σ = coinduced f σ := fun _ ↦ rfl
  rw [isMaximalWith_iff, isMaximalWith_iff]
  refine and_congr_right fun _ ↦ ⟨fun h σ' hσ' hΓ ↦ ?_, fun h σ hσ hΓ ↦ ?_⟩
  · exact h (e σ') (e.lt_iff_lt.mpr hσ') hΓ
  · have hlt : τ' < e.symm σ := e.lt_iff_lt.mp (by rw [he, e.apply_symm_apply]; exact hσ)
    exact h (e.symm σ) hlt (by rw [← he, e.apply_symm_apply]; exact hΓ)

/-- Transport `SoftTopology.IsMaximalWith` along a bijective soft function `f` and an equivalence
`∀ σ, Γ' σ ↔ Γ (coinduced f σ)`. -/
theorem isMaximalWith_coinduced_iff_of {Z : Type u₁} {E : Type v₁} {Y : Type u₂} {E' : Type v₂}
    {f : SoftMap Y E' Z E} (hf : f.Bijective)
    {Γ' : SoftTopology Y E' → Prop} {Γ : SoftTopology Z E → Prop}
    (hΓ : ∀ σ, Γ' σ ↔ Γ (coinduced f σ)) (τ' : SoftTopology Y E') :
    τ'.IsMaximalWith Γ' ↔ (coinduced f τ').IsMaximalWith Γ := by
  rw [isMaximalWith_coinduced_iff hf]
  exact IsMaximalWith.congr hΓ

/-- For a soft homeomorphism `f : SoftMap Y E' Z E` from `τ'` to `τ`, the pushforward soft
topology `coinduced f τ'` coincides with `τ`. -/
theorem _root_.SoftMap.IsHomeomorph.coinduced_eq {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ' : SoftTopology Y E'} {τ : SoftTopology Z E} {f : SoftMap Y E' Z E}
    (hf : f.IsHomeomorph τ' τ) : coinduced f τ' = τ := by
  refine ext_iff_isOpen.mpr fun U ↦ ?_
  rw [coinduced.isOpen_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ hf.isContinuous U h⟩
  have himg := hf.isOpenMap (f.preimage U) h
  rwa [SoftMap.image_preimage_of_bijective hf.bijective] at himg

/-- Transport `SoftTopology.IsMaximalWith` along a soft homeomorphism `f` and an equivalence
`∀ σ, Γ' σ ↔ Γ (coinduced f σ)`. -/
theorem _root_.SoftMap.IsHomeomorph.isMaximalWith_iff {Z : Type u₁} {E : Type v₁} {Y : Type u₂}
    {E' : Type v₂} {τ' : SoftTopology Y E'} {τ : SoftTopology Z E} {f : SoftMap Y E' Z E}
    (hf : f.IsHomeomorph τ' τ) {Γ' : SoftTopology Y E' → Prop} {Γ : SoftTopology Z E → Prop}
    (hΓ : ∀ σ, Γ' σ ↔ Γ (coinduced f σ)) :
    τ'.IsMaximalWith Γ' ↔ τ.IsMaximalWith Γ := by
  rw [← hf.coinduced_eq]
  exact isMaximalWith_coinduced_iff_of hf.bijective hΓ τ'

/-- The discrete soft topology `⊤` is maximal among soft $T_2$ topologies. -/
theorem isMaximalWith_isT2_discrete : (⊤ : SoftTopology Z E).IsMaximalWith IsT2 :=
  ⟨isT2_discrete, fun _ hlt _ ↦ not_top_lt hlt⟩

end MaximalWith

end SoftTopology

/-! ### Soft subtopology submaximality and `Γ`-maximality -/

namespace SoftSubtopology

section Submaximal

variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

/-- A soft subtopology `σ` on `Y` is **soft submaximal** if every relatively `σ`-dense soft set is
`σ`-open. -/
@[expose]
def IsSubmaximal (σ : SoftSubtopology Y) : Prop :=
  ∀ ⦃D : SoftSet Z E⦄, σ.IsDense D → σ.IsOpen D

/-- Definitional unfolding of `SoftSubtopology.IsSubmaximal`. -/
theorem isSubmaximal_def (σ : SoftSubtopology Y) :
    σ.IsSubmaximal = ∀ ⦃D : SoftSet Z E⦄, σ.IsDense D → σ.IsOpen D :=
  rfl

/-- Characterization of `SoftSubtopology.IsSubmaximal`. -/
@[grind =]
theorem isSubmaximal_iff {σ : SoftSubtopology Y} :
    σ.IsSubmaximal ↔ ∀ ⦃D : SoftSet Z E⦄, σ.IsDense D → σ.IsOpen D :=
  Iff.rfl

/-- `σ` is soft submaximal if and only if `σ.toTopologicalSpace` is a submaximal crisp space on
`{p : SoftPoint Z E // p ∈ Y}`. -/
@[simp]
theorem isSubmaximal_iff_isSubmaximalSpace (σ : SoftSubtopology Y) :
    σ.IsSubmaximal ↔
      @PaperLib.TopologicalSpace.IsSubmaximalSpace {p : SoftPoint Z E // p ∈ Y}
        σ.toTopologicalSpace := by
  let := σ.toTopologicalSpace
  rw [isSubmaximal_iff, PaperLib.TopologicalSpace.isSubmaximalSpace_iff]
  refine ⟨fun h S hS ↦ ?_, fun h D hD ↦ ?_⟩
  · have hDY : SoftSet.ofPointSet (Subtype.val '' S) ≤ Y :=
      SoftSet.le_iff_mem.mpr fun _ hp ↦ by
        rcases SoftSet.mem_ofPointSet_iff.mp hp with ⟨q, -, rfl⟩
        exact q.property
    have hDense : σ.IsDense (SoftSet.ofPointSet (Subtype.val '' S)) :=
      (isDense_iff_dense_toPointSet σ).mpr ⟨hDY, by
        rwa [SoftSet.toPointSet_ofPointSet, Subtype.coe_injective.preimage_image]⟩
    exact (isOpen_toTopologicalSpace_iff σ).mpr (h hDense)
  · rcases (isDense_iff_dense_toPointSet σ).mp hD with ⟨hDY, hDense⟩
    have hopen := (isOpen_toTopologicalSpace_preimage_iff σ).mp
      (h (Subtype.val ⁻¹' D.toPointSet) hDense)
    rwa [inf_eq_left.mpr hDY] at hopen

/-- In a soft submaximal subtopology, every relatively soft dense set is relatively soft open. -/
theorem IsSubmaximal.isOpen_of_isDense {σ : SoftSubtopology Y} (h : σ.IsSubmaximal)
    {D : SoftSet Z E} (hD : σ.IsDense D) : σ.IsOpen D :=
  h hD

/-- The discrete soft subtopology `⊤` on `Y` is soft submaximal. -/
theorem isSubmaximal_top : (⊤ : SoftSubtopology Y).IsSubmaximal :=
  fun _ hD ↦ top_isOpen_iff.mpr ((isDense_iff (⊤ : SoftSubtopology Y)).mp hD).1

end Submaximal

section MaximalWith

variable {Z : Type u} {E : Type v} {Y : SoftSet Z E}

/-- A soft subtopology `σ` on `Y` is **`Γ`-maximal** (`σ.IsMaximalWith Γ`) if `Γ σ` holds and no
strictly finer soft subtopology `σ < σ'` satisfies `Γ σ'`. -/
@[expose]
def IsMaximalWith (Γ : SoftSubtopology Y → Prop) (σ : SoftSubtopology Y) : Prop :=
  Γ σ ∧ ∀ σ', σ < σ' → ¬ Γ σ'

/-- Definitional unfolding of `SoftSubtopology.IsMaximalWith`. -/
theorem isMaximalWith_def (Γ : SoftSubtopology Y → Prop) (σ : SoftSubtopology Y) :
    σ.IsMaximalWith Γ = (Γ σ ∧ ∀ σ', σ < σ' → ¬ Γ σ') :=
  rfl

/-- Characterization of `SoftSubtopology.IsMaximalWith`. -/
@[simp, grind =]
theorem isMaximalWith_iff {Γ : SoftSubtopology Y → Prop} {σ : SoftSubtopology Y} :
    σ.IsMaximalWith Γ ↔ Γ σ ∧ ∀ σ', σ < σ' → ¬ Γ σ' :=
  Iff.rfl

/-- A `Γ`-maximal soft subtopology satisfies `Γ`. -/
theorem IsMaximalWith.prop {Γ : SoftSubtopology Y → Prop} {σ : SoftSubtopology Y}
    (h : σ.IsMaximalWith Γ) : Γ σ :=
  h.1

/-- Any soft subtopology strictly finer than a `Γ`-maximal soft subtopology fails to satisfy
`Γ`. -/
theorem IsMaximalWith.not_prop_of_lt {Γ : SoftSubtopology Y → Prop} {σ σ' : SoftSubtopology Y}
    (h : σ.IsMaximalWith Γ) (hlt : σ < σ') : ¬ Γ σ' :=
  h.2 σ' hlt

/-- Any `Γ`-satisfying soft subtopology `σ'` finer than a `Γ`-maximal soft subtopology `σ` equals
`σ`. -/
theorem IsMaximalWith.eq_of_le {Γ : SoftSubtopology Y → Prop} {σ σ' : SoftSubtopology Y}
    (h : σ.IsMaximalWith Γ) (hle : σ ≤ σ') (hΓ : Γ σ') : σ = σ' :=
  hle.eq_of_not_lt fun hlt ↦ h.2 σ' hlt hΓ

/-- Congruence of `SoftSubtopology.IsMaximalWith` along pointwise-equivalent properties. -/
theorem IsMaximalWith.congr {Γ₁ Γ₂ : SoftSubtopology Y → Prop} {σ : SoftSubtopology Y}
    (hΓ : ∀ σ', Γ₁ σ' ↔ Γ₂ σ') : σ.IsMaximalWith Γ₁ ↔ σ.IsMaximalWith Γ₂ := by
  simp only [isMaximalWith_iff, hΓ]

/-- `σ` is `Γ`-maximal as a soft subtopology on `Y` if and only if `σ.toTopologicalSpace` is
maximal with respect to `fun t ↦ Γ (ofTopologicalSpace t)`. -/
theorem isMaximalWith_iff_toTopologicalSpace (Γ : SoftSubtopology Y → Prop)
    (σ : SoftSubtopology Y) :
    σ.IsMaximalWith Γ ↔
      PaperLib.TopologicalSpace.IsMaximalWith (fun t ↦ Γ (ofTopologicalSpace t))
        σ.toTopologicalSpace := by
  rw [isMaximalWith_iff, PaperLib.TopologicalSpace.isMaximalWith_iff,
    ofTopologicalSpace_toTopologicalSpace]
  refine and_congr_right fun _ ↦ ⟨fun h t' ht' hΓ ↦ ?_, fun h σ' hσ' hΓ ↦ ?_⟩
  · refine h (ofTopologicalSpace t') ?_ hΓ
    rw [← (orderIsoTopologicalSpaceDual (Y := Y)).lt_iff_lt,
      orderIsoTopologicalSpaceDual_apply, orderIsoTopologicalSpaceDual_apply,
      OrderDual.toDual_lt_toDual, toTopologicalSpace_ofTopologicalSpace]
    exact ht'
  · refine h σ'.toTopologicalSpace ?_ (by rwa [ofTopologicalSpace_toTopologicalSpace])
    rw [← (orderIsoTopologicalSpaceDual (Y := Y)).lt_iff_lt,
      orderIsoTopologicalSpaceDual_apply, orderIsoTopologicalSpaceDual_apply,
      OrderDual.toDual_lt_toDual] at hσ'
    exact hσ'

/-- Transport `SoftSubtopology.IsMaximalWith` to `PaperLib.TopologicalSpace.IsMaximalWith` along
any equivalence `∀ σ', Γ σ' ↔ Γ' σ'.toTopologicalSpace`. -/
theorem isMaximalWith_iff_toTopologicalSpace_of {Γ : SoftSubtopology Y → Prop}
    {Γ' : TopologicalSpace {p : SoftPoint Z E // p ∈ Y} → Prop}
    (hΓ : ∀ σ', Γ σ' ↔ Γ' σ'.toTopologicalSpace) (σ : SoftSubtopology Y) :
    σ.IsMaximalWith Γ ↔ PaperLib.TopologicalSpace.IsMaximalWith Γ' σ.toTopologicalSpace := by
  rw [isMaximalWith_iff_toTopologicalSpace]
  simp_rw [hΓ, toTopologicalSpace_ofTopologicalSpace]

end MaximalWith

end SoftSubtopology
