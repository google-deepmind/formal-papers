module

public import PaperLib.Topology.Metrizable.PiBase
public import PaperLib.Topology.Order.ScottLawson
public import PaperLib.Topology.Sets.SpecializationClosure.Defs

/-!
# Topological Rudin Lemma, Directed Sets, KF-Sets, $d$-Spaces, and Well-Filtered Spaces

This module develops the foundational domain-topology infrastructure for non-Hausdorff spaces:
compact saturated subsets (`TopologicalSpace.IsCompactSaturated`), downward-directed families of
subsets (`TopologicalSpace.IsFilteredFamily`), minimal closed hitting sets
(`TopologicalSpace.hitCloseds` and `TopologicalSpace.minimalHitCloseds`), the topological Rudin
lemma (`TopologicalSpace.exists_minimalHitCloseds_subset` and
`TopologicalSpace.isIrreducible_of_mem_minimalHitCloseds`), directed sets
(`TopologicalSpace.IsDirectedSet`), $d$-spaces (`TopologicalSpace.IsDSpace`) and their
order-theoretic characterization
(`TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott`), KF-sets
(`TopologicalSpace.IsKFSet`), well-filtered spaces (`TopologicalSpace.IsWellFilteredSpace`),
the domain-topology hierarchy, and `[Nontrivial]` separating witnesses.

## Main declarations

- `TopologicalSpace.IsCompactSaturated`: compact subsets stable under generalization
  (`IsCompact K ∧ StableUnderGeneralization K`), with closure under `∅`, `∪`, `nhdsKer`,
  continuous saturated images `nhdsKer (f '' K)`, and collapse to `IsCompact` in $T_1$ spaces.
- `TopologicalSpace.IsFilteredFamily`: nonempty downward-directed families of subsets
  (`ℱ.Nonempty ∧ DirectedOn (· ⊇ ·) ℱ`), with monotone-map and continuous-saturation image
  preservation.
- `TopologicalSpace.hitCloseds`, `TopologicalSpace.minimalHitCloseds`: the family
  $\mathcal{M}(\mathcal{F})$ of closed sets meeting every member of $\mathcal{F}$ and its
  inclusion-minimal subfamily $m(\mathcal{F})$.
- `TopologicalSpace.exists_minimalHitCloseds_subset`,
  `TopologicalSpace.isIrreducible_of_mem_minimalHitCloseds`: the two halves of the topological
  Rudin lemma.
- `TopologicalSpace.IsDirectedSet`, `TopologicalSpace.IsDSpace`,
  `TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott`: directed subsets with
  respect to the specialization order, $d$-spaces, and their characterization via directed
  completeness of `Specialization X` and Scott-openness of all open subsets.
- `TopologicalSpace.IsKFSet`, `TopologicalSpace.IsWellFilteredSpace`,
  `TopologicalSpace.isWellFilteredSpace_iff_forall_isKFSet`: KF-sets (including continuous-image
  preservation), well-filtered spaces, and the KF-set generic-point characterization.
- `TopologicalSpace.IsDirectedSet.isKFSet`, `TopologicalSpace.IsKFSet.isIrreducible`,
  `TopologicalSpace.IsWellFilteredSpace.of_quasiSober`,
  `TopologicalSpace.IsDSpace.of_isWellFilteredSpace`,
  `TopologicalSpace.IsWellFilteredSpace.of_t2Space`, `TopologicalSpace.IsDSpace.of_t1Space`,
  `TopologicalSpace.quasiSober_of_finite`, `TopologicalSpace.quasiSober_prop`:
  hierarchy inclusions between directed sets, KF-sets, irreducible sets, sober spaces,
  well-filtered spaces, $d$-spaces, Hausdorff spaces, $T_1$ spaces, finite spaces, and `Prop`.
- `TopologicalSpace.isWellFilteredSpace_real`, `TopologicalSpace.isDSpace_real`,
  `TopologicalSpace.isDSpace_cofinite_nat`, `TopologicalSpace.not_isWellFilteredSpace_cofinite_nat`,
  `TopologicalSpace.not_isDSpace_withScott_nat`,
  `TopologicalSpace.isWellFilteredSpace_cocountableSetNat`,
  `TopologicalSpace.not_quasiSober_cocountableSetNat`: `[Nontrivial]` positive and negative
  separation witnesses.

## References

* Wei Luan, Qingguo Li, *Function spaces, web spaces, and Lawson-compactness in Domain Theory*,
  arXiv:2609.11671 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology

namespace TopologicalSpace

/-! ### Compact saturated subsets and specialization saturation -/

section CompactSaturated

variable {X : Type*} [TopologicalSpace X]

/-- A subset $K \subseteq X$ is *compact saturated* if it is compact and stable under
generalization (equivalently, equal to the intersection of its open neighborhoods). -/
def IsCompactSaturated (K : Set X) : Prop :=
  IsCompact K ∧ StableUnderGeneralization K

/-- Explicit conjunction formula for `TopologicalSpace.IsCompactSaturated`. -/
theorem isCompactSaturated_def (K : Set X) :
    IsCompactSaturated K = (IsCompact K ∧ StableUnderGeneralization K) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsCompactSaturated`. -/
@[simp, grind =]
theorem isCompactSaturated_iff {K : Set X} :
    IsCompactSaturated K ↔ IsCompact K ∧ StableUnderGeneralization K :=
  Iff.rfl

/-- Every compact saturated set is compact. -/
theorem IsCompactSaturated.isCompact {K : Set X} (hK : IsCompactSaturated K) : IsCompact K :=
  hK.1

/-- Every compact saturated set is stable under generalization. -/
theorem IsCompactSaturated.stableUnderGeneralization {K : Set X} (hK : IsCompactSaturated K) :
    StableUnderGeneralization K :=
  hK.2

/-- The empty set is compact saturated in any topological space. -/
theorem isCompactSaturated_empty : IsCompactSaturated (∅ : Set X) :=
  ⟨isCompact_empty, stableUnderGeneralization_empty⟩

/-- The union of two compact saturated sets is compact saturated. -/
theorem IsCompactSaturated.union {K₁ K₂ : Set X}
    (h₁ : IsCompactSaturated K₁) (h₂ : IsCompactSaturated K₂) :
    IsCompactSaturated (K₁ ∪ K₂) :=
  ⟨h₁.isCompact.union h₂.isCompact,
    PaperLib.TopologicalSpace.StableUnderGeneralization.union
      h₁.stableUnderGeneralization h₂.stableUnderGeneralization⟩

/-- The neighborhoods kernel `nhdsKer K` (the upward saturation $\uparrow K$) of any compact
subset $K \subseteq X$ is compact saturated. -/
theorem _root_.IsCompact.isCompactSaturated_nhdsKer {K : Set X} (hK : IsCompact K) :
    IsCompactSaturated (nhdsKer K) :=
  ⟨hK.nhdsKer, PaperLib.TopologicalSpace.stableUnderGeneralization_nhdsKer K⟩

/-- The upward saturation `nhdsKer {x}` ($\uparrow x$) of any point $x \in X$ is compact
saturated. -/
theorem isCompactSaturated_nhdsKer_singleton (x : X) :
    IsCompactSaturated (nhdsKer ({x} : Set X)) :=
  isCompact_singleton.isCompactSaturated_nhdsKer

/-- The saturated image `nhdsKer (f '' K)` ($\uparrow f(K)$) of a compact saturated set under a
continuous map is compact saturated. -/
theorem IsCompactSaturated.nhdsKer_image {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {K : Set X} (hK : IsCompactSaturated K) :
    IsCompactSaturated (nhdsKer (f '' K)) :=
  (hK.isCompact.image hf).isCompactSaturated_nhdsKer

/-- In a $T_1$ space, every subset is saturated, so `TopologicalSpace.IsCompactSaturated` coincides
with `IsCompact`. -/
theorem isCompactSaturated_iff_isCompact [T1Space X] {K : Set X} :
    IsCompactSaturated K ↔ IsCompact K :=
  ⟨IsCompactSaturated.isCompact, fun hK ↦ ⟨hK, fun _ _ hxy hx ↦ hxy.eq ▸ hx⟩⟩

end CompactSaturated

/-! ### Filtered families, hitting closed sets, and minimal hitting closed sets -/

section FilteredAndHitCloseds

/-- A family $\mathcal{F}$ of subsets of $X$ is *filtered* if it is nonempty and downward-directed
with respect to inclusion (`DirectedOn (· ⊇ ·) ℱ`). -/
def IsFilteredFamily {X : Type*} (ℱ : Set (Set X)) : Prop :=
  ℱ.Nonempty ∧ DirectedOn (· ⊇ ·) ℱ

/-- Explicit conjunction formula for `TopologicalSpace.IsFilteredFamily`. -/
theorem isFilteredFamily_def {X : Type*} (ℱ : Set (Set X)) :
    IsFilteredFamily ℱ = (ℱ.Nonempty ∧ DirectedOn (· ⊇ ·) ℱ) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsFilteredFamily`. -/
@[simp, grind =]
theorem isFilteredFamily_iff {X : Type*} {ℱ : Set (Set X)} :
    IsFilteredFamily ℱ ↔ ℱ.Nonempty ∧ DirectedOn (· ⊇ ·) ℱ :=
  Iff.rfl

/-- A filtered family of sets is nonempty. -/
theorem IsFilteredFamily.nonempty {X : Type*} {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ) :
    ℱ.Nonempty :=
  hℱ.1

/-- A filtered family of sets is downward-directed with respect to inclusion. -/
theorem IsFilteredFamily.directedOn {X : Type*} {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ) :
    DirectedOn (· ⊇ ·) ℱ :=
  hℱ.2

/-- The image of a filtered family under a monotone map between power sets is filtered. -/
theorem IsFilteredFamily.image_of_monotone {X Y : Type*} {φ : Set X → Set Y} (hφ : Monotone φ)
    {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ) :
    IsFilteredFamily (φ '' ℱ) := by
  refine ⟨hℱ.nonempty.image φ, ?_⟩
  rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
  obtain ⟨K₃, hK₃, h₃₁, h₃₂⟩ := hℱ.directedOn K₁ hK₁ K₂ hK₂
  exact ⟨φ K₃, ⟨K₃, hK₃, rfl⟩, hφ h₃₁, hφ h₃₂⟩

/-- The image of a filtered family under direct image `(f '' ·)` is filtered. -/
theorem IsFilteredFamily.image {X Y : Type*} (f : X → Y) {ℱ : Set (Set X)}
    (hℱ : IsFilteredFamily ℱ) :
    IsFilteredFamily ((fun K ↦ f '' K) '' ℱ) :=
  hℱ.image_of_monotone fun _ _ h ↦ image_mono h

/-- The image of a filtered family under saturated direct image `fun K ↦ nhdsKer (f '' K)` is
filtered. -/
theorem IsFilteredFamily.nhdsKer_image {X Y : Type*} [TopologicalSpace Y] (f : X → Y)
    {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ) :
    IsFilteredFamily ((fun K ↦ nhdsKer (f '' K)) '' ℱ) :=
  hℱ.image_of_monotone fun _ _ h ↦ nhdsKer_mono (image_mono h)

variable {X : Type*} [TopologicalSpace X]

/-- The family $\mathcal{M}(\mathcal{F})$ of all closed subsets of $X$ that intersect every
member of $\mathcal{F}$. -/
def hitCloseds (ℱ : Set (Set X)) : Set (Set X) :=
  {C : Set X | IsClosed C ∧ ∀ K ∈ ℱ, (C ∩ K).Nonempty}

/-- Explicit set-builder formula for `TopologicalSpace.hitCloseds`. -/
theorem hitCloseds_def (ℱ : Set (Set X)) :
    hitCloseds ℱ = {C : Set X | IsClosed C ∧ ∀ K ∈ ℱ, (C ∩ K).Nonempty} :=
  rfl

/-- Membership characterization for `TopologicalSpace.hitCloseds`. -/
@[simp, grind =]
theorem mem_hitCloseds_iff {ℱ : Set (Set X)} {C : Set X} :
    C ∈ hitCloseds ℱ ↔ IsClosed C ∧ ∀ K ∈ ℱ, (C ∩ K).Nonempty :=
  Iff.rfl

/-- `TopologicalSpace.hitCloseds` is antitone in the family $\mathcal{F}$. -/
theorem hitCloseds_anti : Antitone (hitCloseds : Set (Set X) → Set (Set X)) :=
  fun _ _ hsub _ hC ↦ ⟨hC.1, fun K hK ↦ hC.2 K (hsub hK)⟩

/-- The family $m(\mathcal{F})$ of all inclusion-minimal elements of
`TopologicalSpace.hitCloseds ℱ`. -/
def minimalHitCloseds (ℱ : Set (Set X)) : Set (Set X) :=
  {C : Set X | Minimal (· ∈ hitCloseds ℱ) C}

/-- Explicit set-builder formula for `TopologicalSpace.minimalHitCloseds`. -/
theorem minimalHitCloseds_def (ℱ : Set (Set X)) :
    minimalHitCloseds ℱ = {C : Set X | Minimal (· ∈ hitCloseds ℱ) C} :=
  rfl

/-- Membership characterization for `TopologicalSpace.minimalHitCloseds`. -/
theorem mem_minimalHitCloseds_iff {ℱ : Set (Set X)} {C : Set X} :
    C ∈ minimalHitCloseds ℱ ↔
      C ∈ hitCloseds ℱ ∧ ∀ ⦃D : Set X⦄, D ∈ hitCloseds ℱ → D ⊆ C → C ⊆ D :=
  Iff.rfl

/-- Every member of `TopologicalSpace.minimalHitCloseds ℱ` belongs to
`TopologicalSpace.hitCloseds ℱ`. -/
theorem mem_hitCloseds_of_mem_minimalHitCloseds {ℱ : Set (Set X)} {C : Set X}
    (hC : C ∈ minimalHitCloseds ℱ) : C ∈ hitCloseds ℱ :=
  hC.prop

/-- Every member of `TopologicalSpace.minimalHitCloseds ℱ` is closed. -/
theorem isClosed_of_mem_minimalHitCloseds {ℱ : Set (Set X)} {C : Set X}
    (hC : C ∈ minimalHitCloseds ℱ) : IsClosed C :=
  hC.prop.1

end FilteredAndHitCloseds

/-! ### Topological Rudin Lemma -/

section TopologicalRudin

variable {X : Type*} [TopologicalSpace X]

/-- **Topological Rudin Lemma (existence of minimal hitting closed subsets)**: in any topological
space $X$, if $\mathcal{F}$ is a family of compact subsets and $C \in \mathcal{M}(\mathcal{F})$
is a closed set meeting every member of $\mathcal{F}$, then $C$ contains a minimal member
$A \in m(\mathcal{F})$. (Neither $T_0$ separation, filteredness of $\mathcal{F}$, nor saturation
of the compact sets is required for existence.) -/
theorem exists_minimalHitCloseds_subset {ℱ : Set (Set X)} (hK : ∀ K ∈ ℱ, IsCompact K)
    {C : Set X} (hC : C ∈ hitCloseds ℱ) :
    ∃ A ∈ minimalHitCloseds ℱ, A ⊆ C := by
  let 𝒮 : Set (Set X) := {D : Set X | D ∈ hitCloseds ℱ ∧ D ⊆ C}
  have hCmem : C ∈ 𝒮 := ⟨hC, Subset.rfl⟩
  have hzorn : ∃ A, A ⊆ C ∧ Minimal (· ∈ 𝒮) A := by
    refine zorn_superset_nonempty 𝒮 (fun 𝒞 h𝒞𝒮 h𝒞chain h𝒞ne ↦ ?_) C hCmem
    refine ⟨⋂₀ 𝒞, ⟨⟨isClosed_sInter fun D hD ↦ (h𝒞𝒮 hD).1.1, fun K hKmem ↦ ?_⟩, ?_⟩,
      fun D hD ↦ sInter_subset_of_mem hD⟩
    · have : Nonempty 𝒞 := h𝒞ne.to_subtype
      rw [sInter_eq_iInter]
      by_contra hdisj
      rw [not_nonempty_iff_eq_empty, Set.inter_comm, ← disjoint_iff_inter_eq_empty] at hdisj
      have hdir𝒞 : Directed (· ⊇ ·) (fun D : 𝒞 ↦ (D : Set X)) := fun D₁ D₂ ↦ by
        rcases h𝒞chain.total D₁.property D₂.property with h | h
        · exact ⟨D₁, Subset.rfl, h⟩
        · exact ⟨D₂, h, Subset.rfl⟩
      obtain ⟨D, hDdisj⟩ := (hK K hKmem).elim_directed_family_closed (fun D : 𝒞 ↦ (D : Set X))
        (fun D ↦ (h𝒞𝒮 D.property).1.1) hdisj hdir𝒞
      exact not_disjoint_iff_nonempty_inter.mpr ((h𝒞𝒮 D.property).1.2 K hKmem) hDdisj.symm
    · obtain ⟨D₀, hD₀⟩ := h𝒞ne
      exact (sInter_subset_of_mem hD₀).trans (h𝒞𝒮 hD₀).2
  obtain ⟨A, hAC, hAmin⟩ := hzorn
  exact ⟨A, ⟨hAmin.prop.1, fun D hD hDA ↦ hAmin.eq_of_subset ⟨hD, hDA.trans hAC⟩ hDA ▸
    Subset.rfl⟩, hAC⟩

/-- **Topological Rudin Lemma (irreducibility of minimal hitting closed subsets)**: in any
topological space $X$, if $\mathcal{F}$ is a filtered family of subsets, then every minimal closed
hitting set $A \in m(\mathcal{F})$ is irreducible. -/
theorem isIrreducible_of_mem_minimalHitCloseds {ℱ : Set (Set X)} (hℱ : IsFilteredFamily ℱ)
    {A : Set X} (hA : A ∈ minimalHitCloseds ℱ) :
    IsIrreducible A := by
  obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
  have hAne : A.Nonempty := (hA.prop.2 K₀ hK₀).mono inter_subset_left
  refine ⟨hAne, isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hAsub ↦ ?_⟩
  by_contra! hneither
  rcases hneither with ⟨hnot₁, hnot₂⟩
  have hn₁ : A ∩ F₁ ∉ hitCloseds ℱ := fun h₁ ↦ hnot₁ (by
    have heq : A ∩ F₁ = A := hA.eq_of_subset h₁ inter_subset_left
    exact heq ▸ inter_subset_right)
  have hn₂ : A ∩ F₂ ∉ hitCloseds ℱ := fun h₂ ↦ hnot₂ (by
    have heq : A ∩ F₂ = A := hA.eq_of_subset h₂ inter_subset_left
    exact heq ▸ inter_subset_right)
  have hAcl : IsClosed A := isClosed_of_mem_minimalHitCloseds hA
  have hex₁ : ∃ K₁ ∈ ℱ, ¬ ((A ∩ F₁) ∩ K₁).Nonempty := by
    by_contra! hall₁
    exact hn₁ ⟨hAcl.inter hF₁, hall₁⟩
  have hex₂ : ∃ K₂ ∈ ℱ, ¬ ((A ∩ F₂) ∩ K₂).Nonempty := by
    by_contra! hall₂
    exact hn₂ ⟨hAcl.inter hF₂, hall₂⟩
  obtain ⟨K₁, hK₁, hK₁empty⟩ := hex₁
  obtain ⟨K₂, hK₂, hK₂empty⟩ := hex₂
  obtain ⟨K₃, hK₃, h₃₁, h₃₂⟩ := hℱ.directedOn K₁ hK₁ K₂ hK₂
  obtain ⟨x, hxA, hxK₃⟩ := hA.prop.2 K₃ hK₃
  rcases hAsub hxA with hxF₁ | hxF₂
  · exact hK₁empty ⟨x, ⟨hxA, hxF₁⟩, h₃₁ hxK₃⟩
  · exact hK₂empty ⟨x, ⟨hxA, hxF₂⟩, h₃₂ hxK₃⟩

end TopologicalRudin

/-! ### Directed sets, $d$-spaces, KF-sets, and well-filtered spaces -/

section DirectedSet

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is *directed* (with respect to the specialization preorder) if it is
nonempty and any two points $x, y \in A$ admit a common specialization upper bound $z \in A$ with
$z \leadsto x$ and $z \leadsto y$ (i.e., $x, y \in \overline{\{z\}}$). -/
def IsDirectedSet (A : Set X) : Prop :=
  A.Nonempty ∧ DirectedOn (fun x y : X ↦ y ⤳ x) A

/-- Explicit conjunction formula for `TopologicalSpace.IsDirectedSet`. -/
theorem isDirectedSet_def (A : Set X) :
    IsDirectedSet A = (A.Nonempty ∧ DirectedOn (fun x y : X ↦ y ⤳ x) A) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsDirectedSet`. -/
@[simp, grind =]
theorem isDirectedSet_iff {A : Set X} :
    IsDirectedSet A ↔ A.Nonempty ∧ DirectedOn (fun x y : X ↦ y ⤳ x) A :=
  Iff.rfl

/-- Every directed set is nonempty. -/
theorem IsDirectedSet.nonempty {A : Set X} (hA : IsDirectedSet A) : A.Nonempty :=
  hA.1

/-- Every directed set is upward-directed in the specialization preorder. -/
theorem IsDirectedSet.directedOn {A : Set X} (hA : IsDirectedSet A) :
    DirectedOn (fun x y : X ↦ y ⤳ x) A :=
  hA.2

/-- A subset $A \subseteq X$ is directed if and only if its preimage under `Specialization.ofEquiv`
is nonempty and upward-directed in `Specialization X`. -/
theorem isDirectedSet_iff_specialization {A : Set X} :
    IsDirectedSet A ↔
      (Specialization.ofEquiv ⁻¹' A).Nonempty ∧
        DirectedOn (· ≤ ·) (Specialization.ofEquiv ⁻¹' A) :=
  Iff.rfl

/-- Every singleton subset is directed. -/
theorem isDirectedSet_singleton (x : X) : IsDirectedSet ({x} : Set X) :=
  ⟨singleton_nonempty x, fun _ ha _ hb ↦
    ⟨x, mem_singleton x, (mem_singleton_iff.mp ha) ▸ specializes_rfl,
      (mem_singleton_iff.mp hb) ▸ specializes_rfl⟩⟩

/-- The image of a directed set under a continuous map is directed. -/
theorem IsDirectedSet.image {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {A : Set X} (hA : IsDirectedSet A) :
    IsDirectedSet (f '' A) := by
  refine ⟨hA.nonempty.image f, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzx, hzy⟩ := hA.directedOn x hx y hy
  exact ⟨f z, ⟨z, hz, rfl⟩, hzx.map hf, hzy.map hf⟩

end DirectedSet

section DSpace

/-- A topological space $X$ is a *$d$-space* (or *monotone convergence space*) if the closure of
every directed subset $D \subseteq X$ has a generic point. -/
class IsDSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every directed subset has a generic point for its closure. -/
  exists_isGenericPoint_of_isDirectedSet :
    ∀ ⦃D : Set X⦄, IsDirectedSet D → ∃ x : X, IsGenericPoint x (closure D)

/-- Unfolding equivalence for `TopologicalSpace.IsDSpace`. -/
@[simp, grind =]
theorem isDSpace_iff (X : Type*) [TopologicalSpace X] :
    IsDSpace X ↔ ∀ ⦃D : Set X⦄, IsDirectedSet D → ∃ x : X, IsGenericPoint x (closure D) :=
  ⟨fun h ↦ h.exists_isGenericPoint_of_isDirectedSet, fun h ↦ ⟨h⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- In a $d$-space, the closure of any directed set admits a generic point. -/
theorem IsDirectedSet.exists_isGenericPoint_closure [IsDSpace X] {D : Set X}
    (hD : IsDirectedSet D) :
    ∃ x : X, IsGenericPoint x (closure D) :=
  IsDSpace.exists_isGenericPoint_of_isDirectedSet hD

private lemma isLUB_specialization_of_isGenericPoint {S : Set (Specialization X)} {x : X}
    (hx : IsGenericPoint x (closure (Specialization.ofEquiv '' S))) :
    IsLUB S (Specialization.toEquiv x) := by
  refine ⟨fun s hs ↦ ?_, fun b hb ↦ ?_⟩
  · have hmem : Specialization.ofEquiv s ∈ closure ({x} : Set X) :=
      hx.def ▸ subset_closure ⟨s, hs, rfl⟩
    have hsp : x ⤳ Specialization.ofEquiv s := specializes_iff_mem_closure.mpr hmem
    exact Specialization.ofEquiv_specializes_ofEquiv.mp hsp
  · have hsub : Specialization.ofEquiv '' S ⊆ closure ({Specialization.ofEquiv b} : Set X) := by
      rintro _ ⟨s, hs, rfl⟩
      exact specializes_iff_mem_closure.mp (Specialization.ofEquiv_specializes_ofEquiv.mpr (hb hs))
    have hxcl : x ∈ closure ({Specialization.ofEquiv b} : Set X) :=
      (closure_minimal hsub isClosed_closure) (hx.def ▸ hx.mem)
    exact Specialization.ofEquiv_specializes_ofEquiv.mp (specializes_iff_mem_closure.mpr hxcl)

private lemma isDirectedSet_ofEquiv_image {S : Set (Specialization X)} (hSne : S.Nonempty)
    (hSdir : DirectedOn (· ≤ ·) S) : IsDirectedSet (Specialization.ofEquiv '' S) := by
  refine ⟨hSne.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hSdir x hx y hy
  exact ⟨Specialization.ofEquiv z, ⟨z, hz, rfl⟩,
    Specialization.ofEquiv_specializes_ofEquiv.mpr hxz,
    Specialization.ofEquiv_specializes_ofEquiv.mpr hyz⟩

/-- A topological space $X$ is a $d$-space if and only if its specialization preorder
`Specialization X` is directed-complete and every open subset of $X$ is Scott-open in
`Specialization X`. -/
theorem isDSpace_iff_isDirectedComplete_and_isOpen_scott :
    IsDSpace X ↔
      Order.IsDirectedComplete (Specialization X) ∧
        ∀ U : Set X, IsOpen U →
          @IsOpen (Specialization X) (Topology.scott (Specialization X) Set.univ)
            (Specialization.ofEquiv ⁻¹' U) := by
  let tScott : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) Set.univ
  have hIsScott : @Topology.IsScott (Specialization X) Set.univ _ tScott := ⟨rfl⟩
  constructor
  · intro hD
    have hdc : Order.IsDirectedComplete (Specialization X) := by
      refine ⟨fun S hSne hSdir ↦ ?_⟩
      obtain ⟨x, hx⟩ :=
        hD.exists_isGenericPoint_of_isDirectedSet (isDirectedSet_ofEquiv_image hSne hSdir)
      exact ⟨Specialization.toEquiv x, isLUB_specialization_of_isGenericPoint hx⟩
    refine ⟨hdc, fun U hU ↦ ?_⟩
    change @IsOpen (Specialization X) tScott (Specialization.ofEquiv ⁻¹' U)
    rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (Specialization X) Set.univ _ tScott _ hIsScott]
    refine ⟨PaperLib.TopologicalSpace.Specialization.isUpperSet_ofEquiv_preimage_iff.mpr
      hU.stableUnderGeneralization, ?_⟩
    rw [dirSupInaccOn_univ]
    intro S hSne hSdir u hu huU
    obtain ⟨x, hx⟩ :=
      hD.exists_isGenericPoint_of_isDirectedSet (isDirectedSet_ofEquiv_image hSne hSdir)
    have hxlub := isLUB_specialization_of_isGenericPoint hx
    have hxu : x ⤳ Specialization.ofEquiv u :=
      Specialization.ofEquiv_specializes_ofEquiv.mpr (hu.2 hxlub.1)
    have hxU : x ∈ U := hxu.mem_open hU huU
    have hxcl : x ∈ closure (Specialization.ofEquiv '' S) := hx.def ▸ hx.mem
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.mp hxcl U hU hxU
    obtain ⟨s, hsS, rfl⟩ := hyS
    exact ⟨s, hsS, hyU⟩
  · rintro ⟨hdc, hscott⟩
    refine ⟨fun D hD ↦ ?_⟩
    obtain ⟨hSne, hSdir⟩ := isDirectedSet_iff_specialization.mp hD
    obtain ⟨u, hu⟩ := @Order.IsDirectedComplete.exists_isLUB (Specialization X) _ hdc
      (Specialization.ofEquiv ⁻¹' D) hSne hSdir
    refine ⟨Specialization.ofEquiv u, Subset.antisymm ?_ ?_⟩
    · refine closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure
      by_contra hucl
      have hUopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
      have hUscott : @IsOpen (Specialization X) tScott
          (Specialization.ofEquiv ⁻¹' (closure D)ᶜ) := hscott (closure D)ᶜ hUopen
      rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (Specialization X) Set.univ _ tScott _ hIsScott, dirSupInaccOn_univ] at hUscott
      obtain ⟨d, hdD, hdnot⟩ := hUscott.2 hSne hSdir hu hucl
      exact hdnot (subset_closure hdD)
    · refine closure_minimal (fun d hdD ↦ ?_) isClosed_closure
      exact specializes_iff_mem_closure.mp
        (Specialization.ofEquiv_specializes_ofEquiv.mpr (hu.1 hdD))

end DSpace

section KFSet

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is a *KF-set* if it is nonempty and there exists a filtered family
$\mathcal{F}$ of compact saturated sets such that $\overline{A} \in m(\mathcal{F})$. -/
def IsKFSet (A : Set X) : Prop :=
  A.Nonempty ∧
    ∃ ℱ : Set (Set X),
      IsFilteredFamily ℱ ∧ (∀ K ∈ ℱ, IsCompactSaturated K) ∧ closure A ∈ minimalHitCloseds ℱ

/-- Explicit formula for `TopologicalSpace.IsKFSet`. -/
theorem isKFSet_def (A : Set X) :
    IsKFSet A =
      (A.Nonempty ∧
        ∃ ℱ : Set (Set X),
          IsFilteredFamily ℱ ∧ (∀ K ∈ ℱ, IsCompactSaturated K) ∧
            closure A ∈ minimalHitCloseds ℱ) :=
  rfl

/-- Unfolding equivalence for `TopologicalSpace.IsKFSet`. -/
theorem isKFSet_iff {A : Set X} :
    IsKFSet A ↔
      A.Nonempty ∧
        ∃ ℱ : Set (Set X),
          IsFilteredFamily ℱ ∧ (∀ K ∈ ℱ, IsCompactSaturated K) ∧
            closure A ∈ minimalHitCloseds ℱ :=
  Iff.rfl

/-- Every KF-set is nonempty. -/
theorem IsKFSet.nonempty {A : Set X} (hA : IsKFSet A) : A.Nonempty :=
  hA.1

/-- Every KF-set is irreducible. -/
theorem IsKFSet.isIrreducible {A : Set X} (hA : IsKFSet A) : IsIrreducible A := by
  obtain ⟨_, ℱ, hℱ, _, hAcl⟩ := hA
  exact isIrreducible_iff_closure.mp (isIrreducible_of_mem_minimalHitCloseds hℱ hAcl)

/-- The closure of a KF-set is a KF-set. -/
theorem IsKFSet.closure {A : Set X} (hA : IsKFSet A) : IsKFSet (closure A) := by
  obtain ⟨hAne, ℱ, hℱ, hK, hAcl⟩ := hA
  exact ⟨hAne.closure, ℱ, hℱ, hK, by simpa [closure_closure] using hAcl⟩

/-- A subset $A \subseteq X$ is a KF-set if and only if its closure is a KF-set. -/
theorem isKFSet_closure_iff {A : Set X} : IsKFSet (closure A) ↔ IsKFSet A := by
  refine ⟨fun h ↦ ?_, IsKFSet.closure⟩
  obtain ⟨hAne, ℱ, hℱ, hK, hAcl⟩ := h
  rw [closure_closure] at hAcl
  exact ⟨closure_nonempty_iff.mp hAne, ℱ, hℱ, hK, hAcl⟩

/-- The image of a KF-set under a continuous map is a KF-set. -/
theorem IsKFSet.image {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {A : Set X} (hA : IsKFSet A) :
    IsKFSet (f '' A) := by
  obtain ⟨hAne, ℱ, hℱ, hK, hAcl⟩ := hA
  let φ : Set X → Set Y := fun K ↦ nhdsKer (f '' (K ∩ _root_.closure A))
  have hφmono : Monotone φ := fun K₁ K₂ h ↦
    nhdsKer_mono (image_mono (inter_subset_inter_left (_root_.closure A) h))
  refine ⟨hAne.image f, φ '' ℱ, hℱ.image_of_monotone hφmono, ?_, ?_⟩
  · rintro _ ⟨K, hKmem, rfl⟩
    have hKc : IsCompact (K ∩ _root_.closure A) :=
      (hK K hKmem).isCompact.inter_right isClosed_closure
    exact (hKc.image hf).isCompactSaturated_nhdsKer
  · refine ⟨⟨isClosed_closure, ?_⟩, ?_⟩
    · rintro _ ⟨K, hKmem, rfl⟩
      obtain ⟨x, hxcl, hxK⟩ := hAcl.prop.2 K hKmem
      exact ⟨f x, image_closure_subset_closure_image hf ⟨x, hxcl, rfl⟩,
        subset_nhdsKer ⟨x, ⟨hxK, hxcl⟩, rfl⟩⟩
    · intro B hB _
      have hhit : _root_.closure A ∩ f ⁻¹' B ∈ hitCloseds ℱ := by
        refine ⟨isClosed_closure.inter (hB.1.preimage hf), fun K hKmem ↦ ?_⟩
        obtain ⟨y, hyB, hyker⟩ := hB.2 (φ K) ⟨K, hKmem, rfl⟩
        obtain ⟨_, ⟨x, ⟨hxK, hxcl⟩, rfl⟩, hyfx⟩ := mem_nhdsKer_iff_specializes.mp hyker
        exact ⟨x, ⟨hxcl, hB.1.stableUnderSpecialization hyfx hyB⟩, hxK⟩
      have heq : _root_.closure A ∩ f ⁻¹' B = _root_.closure A :=
        hAcl.eq_of_subset hhit inter_subset_left
      have hfA : f '' A ⊆ B := by
        rintro _ ⟨x, hxA, rfl⟩
        exact (heq.symm.subset (subset_closure hxA)).2
      exact closure_minimal hfA hB.1

end KFSet

section WellFilteredSpace

/-- A topological space $X$ is *well-filtered* if whenever the intersection of a filtered family
$\mathcal{F}$ of compact saturated subsets is contained in an open set $U$, some member
$K \in \mathcal{F}$ is already contained in $U$. -/
class IsWellFilteredSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Well-filteredness for filtered families of compact saturated sets. -/
  exists_subset_of_sInter_subset :
    ∀ ⦃ℱ : Set (Set X)⦄, IsFilteredFamily ℱ → (∀ K ∈ ℱ, IsCompactSaturated K) →
      ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ ℱ ⊆ U → ∃ K ∈ ℱ, K ⊆ U

/-- Unfolding equivalence for `TopologicalSpace.IsWellFilteredSpace`. -/
@[simp, grind =]
theorem isWellFilteredSpace_iff (X : Type*) [TopologicalSpace X] :
    IsWellFilteredSpace X ↔
      ∀ ⦃ℱ : Set (Set X)⦄, IsFilteredFamily ℱ → (∀ K ∈ ℱ, IsCompactSaturated K) →
        ∀ ⦃U : Set X⦄, IsOpen U → ⋂₀ ℱ ⊆ U → ∃ K ∈ ℱ, K ⊆ U :=
  ⟨fun h ↦ h.exists_subset_of_sInter_subset, fun h ↦ ⟨h⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- **KF-set characterization of well-filteredness**: a topological space $X$ is well-filtered if
and only if the closure of every KF-set in $X$ has a generic point. -/
theorem isWellFilteredSpace_iff_forall_isKFSet :
    IsWellFilteredSpace X ↔ ∀ ⦃A : Set X⦄, IsKFSet A → ∃ x : X, IsGenericPoint x (closure A) := by
  constructor
  · intro hWF A ⟨_, ℱ, hℱ, hK, hAcl⟩
    have hnot : ¬ (⋂₀ ℱ ⊆ (closure A)ᶜ) := by
      intro hsub
      obtain ⟨K, hKmem, hKU⟩ := hWF.exists_subset_of_sInter_subset hℱ hK
        isClosed_closure.isOpen_compl hsub
      obtain ⟨x, hxcl, hxK⟩ := hAcl.prop.2 K hKmem
      exact hKU hxK hxcl
    rw [not_subset] at hnot
    obtain ⟨x, hxℱ, hxcl⟩ := hnot
    rw [mem_compl_iff, not_not] at hxcl
    have hxsub : closure ({x} : Set X) ⊆ closure A :=
      closure_minimal (singleton_subset_iff.mpr hxcl) isClosed_closure
    refine ⟨x, Subset.antisymm hxsub ?_⟩
    have hhit : closure ({x} : Set X) ∈ hitCloseds ℱ :=
      ⟨isClosed_closure, fun K hKmem ↦ ⟨x, subset_closure (mem_singleton x), hxℱ K hKmem⟩⟩
    exact (hAcl.eq_of_subset hhit hxsub).symm.subset
  · intro hKF
    refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
    by_contra! hnot
    have hUchit : Uᶜ ∈ hitCloseds ℱ := by
      refine ⟨hU.isClosed_compl, fun K hKmem ↦ ?_⟩
      rw [Set.inter_comm]
      exact inter_compl_nonempty_iff.mpr (hnot K hKmem)
    obtain ⟨A, hAmin, hAUc⟩ :=
      exists_minimalHitCloseds_subset (fun K hKmem ↦ (hK K hKmem).isCompact) hUchit
    obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
    have hAne : A.Nonempty := (hAmin.prop.2 K₀ hK₀).mono inter_subset_left
    have hAcl : IsClosed A := isClosed_of_mem_minimalHitCloseds hAmin
    have hAKF : IsKFSet A := ⟨hAne, ℱ, hℱ, hK, hAcl.closure_eq.symm ▸ hAmin⟩
    obtain ⟨x, hx⟩ := hKF hAKF
    have hxclA : closure {x} = A := hx.def.trans hAcl.closure_eq
    have hxU : x ∉ U := hAUc (hxclA ▸ subset_closure (mem_singleton x))
    have hxℱ : x ∈ ⋂₀ ℱ := by
      intro K hKmem
      obtain ⟨y, hyA, hyK⟩ := hAmin.prop.2 K hKmem
      have hxy : x ⤳ y := specializes_iff_mem_closure.mpr (hxclA ▸ hyA)
      exact (hK K hKmem).stableUnderGeneralization hxy hyK
    exact hxU (hsub hxℱ)

end WellFilteredSpace

/-! ### Hierarchy inclusions and separating `[Nontrivial]` witnesses -/

section HierarchyAndWitnesses

variable {X : Type*} [TopologicalSpace X]

/-- Every directed subset of a topological space is a KF-set. -/
theorem IsDirectedSet.isKFSet {A : Set X} (hA : IsDirectedSet A) : IsKFSet A := by
  let ℱ : Set (Set X) := (fun x : X ↦ nhdsKer ({x} : Set X)) '' A
  refine ⟨hA.nonempty, ℱ, ?_, ?_, ?_⟩
  · refine ⟨hA.nonempty.image _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzx, hzy⟩ := hA.directedOn x hx y hy
    exact ⟨nhdsKer {z}, ⟨z, hz, rfl⟩,
      specializes_iff_nhdsKer_subset.mp hzx, specializes_iff_nhdsKer_subset.mp hzy⟩
  · rintro _ ⟨x, _, rfl⟩
    exact isCompactSaturated_nhdsKer_singleton x
  · refine ⟨⟨isClosed_closure, ?_⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, subset_closure hx, subset_nhdsKer (mem_singleton x)⟩
    · intro D hD _
      refine closure_minimal (fun x hx ↦ ?_) hD.1
      obtain ⟨y, hyD, hyker⟩ := hD.2 (nhdsKer {x}) ⟨x, hx, rfl⟩
      exact hD.1.stableUnderSpecialization (mem_nhdsKer_singleton.mp hyker) hyD

/-- Every quasi-sober space is well-filtered. -/
theorem IsWellFilteredSpace.of_quasiSober [QuasiSober X] : IsWellFilteredSpace X :=
  isWellFilteredSpace_iff_forall_isKFSet.mpr fun _ hA ↦
    QuasiSober.sober hA.isIrreducible.closure isClosed_closure

/-- Every well-filtered space is a $d$-space. -/
theorem IsDSpace.of_isWellFilteredSpace [IsWellFilteredSpace X] : IsDSpace X :=
  ⟨fun _ hD ↦ (isWellFilteredSpace_iff_forall_isKFSet.mp ‹_›) hD.isKFSet⟩

/-- Every Hausdorff ($T_2$) space is well-filtered. -/
theorem IsWellFilteredSpace.of_t2Space [T2Space X] : IsWellFilteredSpace X :=
  IsWellFilteredSpace.of_quasiSober

/-- Every $T_1$ space is a $d$-space (every directed subset of a $T_1$ space is a singleton). -/
theorem IsDSpace.of_t1Space [T1Space X] : IsDSpace X := by
  refine ⟨fun D hD ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hD.nonempty
  refine ⟨x₀, ?_⟩
  have hDeq : D = {x₀} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ (mem_singleton_iff.mp hy) ▸ hx₀⟩
    obtain ⟨z, _, hzx₀, hzy⟩ := hD.directedOn x₀ hx₀ y hy
    rw [← hzy.eq, hzx₀.eq]
    exact mem_singleton x₀
  rw [isGenericPoint_def, hDeq]

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is well-filtered. -/
theorem isWellFilteredSpace_real : IsWellFilteredSpace ℝ :=
  IsWellFilteredSpace.of_t2Space

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is a $d$-space. -/
theorem isDSpace_real : IsDSpace ℝ :=
  @IsDSpace.of_isWellFilteredSpace ℝ _ isWellFilteredSpace_real

/-- Positive `[Nontrivial]` witness: `CofiniteTopology ℕ` is a $d$-space (because it is $T_1$). -/
theorem isDSpace_cofinite_nat : IsDSpace (CofiniteTopology ℕ) :=
  IsDSpace.of_t1Space

/-- Positive `[Nontrivial]` witness: the compact interval `Set.Icc (0 : ℝ) 1` is compact saturated
in `ℝ`. -/
theorem isCompactSaturated_Icc_real : IsCompactSaturated (Set.Icc (0 : ℝ) 1) :=
  isCompactSaturated_iff_isCompact.mpr isCompact_Icc

/-- Negative `[Nontrivial]` witness: `Set.univ : Set ℝ` is not compact saturated in `ℝ`. -/
theorem not_isCompactSaturated_univ_real : ¬ IsCompactSaturated (Set.univ : Set ℝ) :=
  fun h ↦ NoncompactSpace.noncompact_univ h.isCompact

/-- Negative `[Nontrivial]` witness: the empty family of subsets of `ℝ` is not filtered. -/
theorem not_isFilteredFamily_empty_real : ¬ IsFilteredFamily (∅ : Set (Set ℝ)) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- Negative `[Nontrivial]` witness: the two-point set `{0, 1}` is not directed in `ℝ`. -/
theorem not_isDirectedSet_pair_real : ¬ IsDirectedSet ({(0 : ℝ), 1} : Set ℝ) := by
  intro h
  obtain ⟨z, _, hz0, hz1⟩ := h.directedOn 0 (Or.inl rfl) 1 (Or.inr rfl)
  exact zero_ne_one (hz0.eq.symm.trans hz1.eq)

/-- Negative `[Nontrivial]` witness: the two-point set `{0, 1}` is not a KF-set in `ℝ` (as it is
not irreducible). -/
theorem not_isKFSet_pair_real : ¬ IsKFSet ({(0 : ℝ), 1} : Set ℝ) := by
  intro h
  have hirr := h.isIrreducible.isPreirreducible
  have hsub : ({(0 : ℝ), 1} : Set ℝ) ⊆ ({0} : Set ℝ) ∪ {1} := Subset.rfl
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr {0} {1} isClosed_singleton
      isClosed_singleton hsub with h0 | h1
  · exact one_ne_zero (mem_singleton_iff.mp (h0 (Or.inr rfl)))
  · exact zero_ne_one (mem_singleton_iff.mp (h1 (Or.inl rfl)))

private lemma isCompact_cofinite {Y : Type*} (K : Set (CofiniteTopology Y)) : IsCompact K := by
  refine isCompact_of_finite_subcover fun U hUopen hUcov ↦ ?_
  by_cases hne : ∃ i, (U i).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have hfin : (K ∩ (U i₀)ᶜ).Finite :=
      ((CofiniteTopology.isOpen_iff.mp (hUopen i₀)) hi₀).subset inter_subset_right
    obtain ⟨t, ht⟩ := hfin.isCompact.elim_finite_subcover U hUopen (inter_subset_left.trans hUcov)
    classical
    refine ⟨insert i₀ t, fun x hxK ↦ ?_⟩
    by_cases hxi₀ : x ∈ U i₀
    · exact mem_biUnion (Finset.mem_insert_self _ _) hxi₀
    · exact (biUnion_mono (Finset.subset_insert i₀ t) fun _ _ ↦ Subset.rfl) (ht ⟨hxK, hxi₀⟩)
  · push Not at hne
    refine ⟨∅, fun x hxK ↦ ?_⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov hxK)
    exact False.elim (Set.notMem_empty x (hne i ▸ hxi))

/-- Positive `[Nontrivial]` witness: `Set.univ : Set (CofiniteTopology ℕ)` is a KF-set in
`CofiniteTopology ℕ` (witnessed by the filtered family of cofinite subsets), even though it is not
directed. -/
theorem isKFSet_univ_cofinite_nat : IsKFSet (Set.univ : Set (CofiniteTopology ℕ)) := by
  let ℱ : Set (Set (CofiniteTopology ℕ)) := {K : Set (CofiniteTopology ℕ) | Kᶜ.Finite}
  have hℱ : IsFilteredFamily ℱ := by
    refine ⟨⟨Set.univ, by simp [ℱ]⟩, fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    refine ⟨K₁ ∩ K₂, ?_, inter_subset_left, inter_subset_right⟩
    change (K₁ ∩ K₂)ᶜ.Finite
    rw [compl_inter]
    exact hK₁.union hK₂
  have hK : ∀ K ∈ ℱ, IsCompactSaturated K :=
    fun K _ ↦ isCompactSaturated_iff_isCompact.mpr (isCompact_cofinite K)
  refine ⟨⟨CofiniteTopology.of 0, mem_univ _⟩, ℱ, hℱ, hK, ?_⟩
  rw [closure_univ]
  refine ⟨⟨isClosed_univ, fun K hKmem ↦ ?_⟩, fun D hD _ ↦ ?_⟩
  · by_contra hne
    rw [univ_inter, not_nonempty_iff_eq_empty] at hne
    have hfin : (Set.univ : Set (CofiniteTopology ℕ)).Finite := by
      simpa [ℱ, hne] using hKmem
    have hinf : Infinite (CofiniteTopology ℕ) :=
      (Equiv.infinite_iff CofiniteTopology.of.symm).mpr inferInstance
    exact Set.infinite_univ_iff.mpr hinf hfin
  · rcases CofiniteTopology.isClosed_iff.mp hD.1 with rfl | hDfin
    · exact Subset.rfl
    · have hDc : Dᶜ ∈ ℱ := by
        change (Dᶜ)ᶜ.Finite
        rwa [compl_compl]
      obtain ⟨x, hxD, hxDc⟩ := hD.2 Dᶜ hDc
      exact False.elim (hxDc hxD)

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is not well-filtered (even though it is
$T_1$ and a $d$-space), witnessed by the filtered family of cofinite subsets of `ℕ`. -/
theorem not_isWellFilteredSpace_cofinite_nat : ¬ IsWellFilteredSpace (CofiniteTopology ℕ) := by
  intro hWF
  obtain ⟨x, hx⟩ :=
    (isWellFilteredSpace_iff_forall_isKFSet.mp hWF) isKFSet_univ_cofinite_nat
  rw [isGenericPoint_def, closure_univ, isClosed_singleton.closure_eq] at hx
  have hne : CofiniteTopology.of (0 : ℕ) ≠ CofiniteTopology.of 1 := by
    intro heq
    exact zero_ne_one (CofiniteTopology.of.injective heq)
  have h0 : CofiniteTopology.of (0 : ℕ) = x := mem_singleton_iff.mp (hx.symm ▸ mem_univ _)
  have h1 : CofiniteTopology.of (1 : ℕ) = x := mem_singleton_iff.mp (hx.symm ▸ mem_univ _)
  exact hne (h0.trans h1.symm)

/-- Negative `[Nontrivial]` witness: `Topology.WithScott ℕ` is not a $d$-space (even though `ℕ`
is an algebraic continuous poset), because `Set.univ` is directed without a top element. -/
theorem not_isDSpace_withScott_nat : ¬ IsDSpace (Topology.WithScott ℕ) := by
  intro hD
  have hdir : IsDirectedSet (Set.univ : Set (Topology.WithScott ℕ)) := by
    refine ⟨⟨Topology.WithScott.toScott 0, mem_univ _⟩, fun x _ y _ ↦ ?_⟩
    let z : Topology.WithScott ℕ :=
      Topology.WithScott.toScott
        (max (Topology.WithScott.ofScott x) (Topology.WithScott.ofScott y))
    refine ⟨z, mem_univ _, ?_, ?_⟩
    · dsimp only
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact le_max_left (Topology.WithScott.ofScott x) (Topology.WithScott.ofScott y)
    · dsimp only
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact le_max_right (Topology.WithScott.ofScott x) (Topology.WithScott.ofScott y)
  obtain ⟨x, hx⟩ := hD.exists_isGenericPoint_of_isDirectedSet hdir
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton, closure_univ] at hx
  have hmem : Topology.WithScott.toScott (Topology.WithScott.ofScott x + 1) ∈ Iic x :=
    hx.symm ▸ mem_univ _
  exact Nat.not_succ_le_self (Topology.WithScott.ofScott x) hmem

end HierarchyAndWitnesses

section FiniteAndCocountableWitnesses

/-- Every finite topological space is quasi-sober (hence every finite $T_0$ space is sober). -/
theorem quasiSober_of_finite {Y : Type*} [TopologicalSpace Y] [Finite Y] : QuasiSober Y := by
  classical
  refine ⟨fun {S} hS hS_cl ↦ ?_⟩
  have hS_fin : S.Finite := Set.toFinite S
  suffices ∀ (T : Finset Y), S ⊆ ⋃ y ∈ T, closure ({y} : Set Y) →
      ∃ y ∈ T, S ⊆ closure ({y} : Set Y) by
    obtain ⟨y, hyT, hSy⟩ := this hS_fin.toFinset fun y hy ↦
      Set.mem_biUnion (hS_fin.mem_toFinset.mpr hy) (subset_closure (Set.mem_singleton y))
    exact ⟨y, Set.Subset.antisymm
      (closure_minimal (Set.singleton_subset_iff.mpr (hS_fin.mem_toFinset.mp hyT)) hS_cl) hSy⟩
  intro T; induction T using Finset.induction_on with
  | empty => intro hsub; obtain ⟨y, hy⟩ := hS.nonempty; exact False.elim (by simpa using hsub hy)
  | insert a T _ ih =>
    intro hsub
    have hsub' : S ⊆ closure ({a} : Set Y) ∪ ⋃ y ∈ T, closure ({y} : Set Y) := by
      simpa [Finset.set_biUnion_insert] using hsub
    have hsplit : S ⊆ closure ({a} : Set Y) ∨ S ⊆ ⋃ y ∈ T, closure ({y} : Set Y) := by
      by_contra hnot; rw [not_or] at hnot
      obtain ⟨u, huS, huA⟩ := Set.not_subset.mp hnot.1
      obtain ⟨v, hvS, hvT⟩ := Set.not_subset.mp hnot.2
      obtain ⟨w, hwS, hwA, hwT⟩ := hS.isPreirreducible _ _ isClosed_closure.isOpen_compl
        (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl ⟨u, huS, huA⟩
        ⟨v, hvS, hvT⟩
      exact (hsub' hwS).elim hwA hwT
    rcases hsplit with hSa | hST
    · exact ⟨a, Finset.mem_insert_self a T, hSa⟩
    · obtain ⟨y, hyT, hSy⟩ := ih hST; exact ⟨y, Finset.mem_insert_of_mem hyT, hSy⟩

/-- The Sierpiński space `Prop` is $T_0$. -/
theorem t0Space_prop : T0Space Prop :=
  (t0Space_iff_inseparable Prop).mpr fun p q h ↦
    propext (by simpa using h.mem_open_iff isOpen_singleton_true)

/-- The Sierpiński space `Prop` is quasi-sober (and hence sober). -/
theorem quasiSober_prop : QuasiSober Prop :=
  quasiSober_of_finite

/-- The uncountable cocountable space `CocountableSetNat` ($\mathcal{P}(\mathbb{N})$ with the
cocountable topology) is a $T_1$ space. -/
instance t1Space_cocountableSetNat : T1Space CocountableSetNat where
  t1 x := by
    rw [← isOpen_compl_iff, isOpen_cocountableSetNat_iff]
    exact Or.inr (by simp)

/-- In `CocountableSetNat`, a subset is compact if and only if it is finite. -/
theorem isCompact_cocountableSetNat_iff_finite {K : Set CocountableSetNat} :
    IsCompact K ↔ K.Finite := by
  refine ⟨fun hK ↦ ?_, Set.Finite.isCompact⟩
  by_contra hinf
  have hKinf : K.Infinite := hinf
  let f : ℕ ↪ K := hKinf.natEmbedding
  let S : Set CocountableSetNat := Set.range (fun n : ℕ ↦ (f n).val)
  have hS_cnt : S.Countable := countable_range _
  let U : ℕ → Set CocountableSetNat := fun n ↦ Sᶜ ∪ {(f n).val}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ by
    rw [isOpen_cocountableSetNat_iff]
    refine Or.inr (hS_cnt.mono fun x hx ↦ ?_)
    simp only [U, mem_compl_iff, mem_union, not_or] at hx
    exact not_not.mp hx.1
  have hcov : K ⊆ ⋃ n : ℕ, U n := fun x _ ↦ by
    by_cases hxS : x ∈ S
    · obtain ⟨n, rfl⟩ := hxS
      exact mem_iUnion.mpr ⟨n, Or.inr (mem_singleton _)⟩
    · exact mem_iUnion.mpr ⟨0, Or.inl hxS⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hcov
  let m : ℕ := t.sup id + 1
  have hmU : (f m).val ∈ ⋃ n ∈ t, U n := ht (f m).property
  obtain ⟨n, hnt, hmn⟩ := mem_iUnion₂.mp hmU
  rcases hmn with hnotS | heq
  · exact hnotS ⟨m, rfl⟩
  · have hnm : m = n := f.injective (Subtype.ext (mem_singleton_iff.mp heq))
    have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
    omega

/-- Positive `[Nontrivial]` witness: the uncountable cocountable space `CocountableSetNat` is
well-filtered. -/
theorem isWellFilteredSpace_cocountableSetNat : IsWellFilteredSpace CocountableSetNat := by
  classical
  refine ⟨fun ℱ hℱ hK U _ hsub ↦ ?_⟩
  have hfin : ∀ K ∈ ℱ, K.Finite :=
    fun K hKmem ↦ isCompact_cocountableSetNat_iff_finite.mp (hK K hKmem).isCompact
  let p : ℕ → Prop := fun n ↦ ∃ (K : Set CocountableSetNat) (hKmem : K ∈ ℱ),
    (hfin K hKmem).toFinset.card = n
  obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
  have hp_ex : ∃ n, p n := ⟨(hfin K₀ hK₀).toFinset.card, K₀, hK₀, rfl⟩
  obtain ⟨Kstar, hKstar, hcard_min⟩ := Nat.find_spec hp_ex
  refine ⟨Kstar, hKstar, Subset.trans (fun x hx ↦ mem_sInter.mpr fun K hKmem ↦ ?_) hsub⟩
  obtain ⟨K', hK', hK'star, hK'K⟩ := hℱ.directedOn Kstar hKstar K hKmem
  have hsub_fin : (hfin K' hK').toFinset ⊆ (hfin Kstar hKstar).toFinset := by
    intro y hy
    exact (hfin Kstar hKstar).mem_toFinset.mpr (hK'star ((hfin K' hK').mem_toFinset.mp hy))
  have hle : Nat.find hp_ex ≤ (hfin K' hK').toFinset.card :=
    Nat.find_min' hp_ex ⟨K', hK', rfl⟩
  have heq_fin : (hfin K' hK').toFinset = (hfin Kstar hKstar).toFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin (by omega)
  have hx' : x ∈ K' := (hfin K' hK').mem_toFinset.mp
    (heq_fin.symm ▸ (hfin Kstar hKstar).mem_toFinset.mpr hx)
  exact hK'K hx'

/-- Negative `[Nontrivial]` witness: `CocountableSetNat` is not quasi-sober (even though it is
$T_1$ and well-filtered), separating sobriety from well-filteredness on $T_1$ spaces. -/
theorem not_quasiSober_cocountableSetNat : ¬ QuasiSober CocountableSetNat := by
  intro hsob
  have hirr : IsIrreducible (Set.univ : Set CocountableSetNat) := by
    refine ⟨⟨⟨∅⟩, trivial⟩, fun U V hU hV hUne hVne ↦ ?_⟩
    have hU' : U.Nonempty := by simpa [univ_inter] using hUne
    have hV' : V.Nonempty := by simpa [univ_inter] using hVne
    have hUV : (U ∩ V).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp
        (not_disjoint_of_isOpen_nonempty_cocountableSetNat hU hU' hV hV')
    simpa [univ_inter] using hUV
  obtain ⟨x, hx⟩ := hsob.sober hirr isClosed_univ
  rw [isGenericPoint_def, isClosed_singleton.closure_eq] at hx
  have hcnt : (Set.univ : Set CocountableSetNat).Countable := hx ▸ countable_singleton x
  exact not_countable_univ_cocountableSetNat hcnt

end FiniteAndCocountableWitnesses

end TopologicalSpace
