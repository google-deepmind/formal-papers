module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Cone Compactness and Sequential Cone Compactness

Topological cone compactness (Luc, 1989), sequential cone compactness (Durea–Florea, 2024), and
stationary sequential cone compactness for subsets of topological additive groups, seminormed
abelian groups, and real normed vector spaces, proved under standard Lean axioms:

- `PaperLib.ConeCompactness.IsConeCompact`, `PaperLib.ConeCompactness.IsSeqConeCompact`, and
  `PaperLib.ConeCompactness.IsStationaryConeCompact`, together with definitional unfoldings,
  logical equivalences, universe-polymorphic indexed finite-subcover eliminators
  (`IsConeCompact.elim_finite_subcover`, `IsConeCompact.elim_finite_subcover_image`,
  `isConeCompact_of_finite_subcover`, `isConeCompact_iff_finite_subcover`), and the implication
  from stationary to sequential cone compactness (`IsStationaryConeCompact.isSeqConeCompact`).
- Structural calculus for both notions: empty sets, singletons, binary unions, finite sets,
  compact and sequentially compact sets, `{0}`-cone characterizations
  (`isConeCompact_zero_iff_isCompact`, `isSeqConeCompact_zero_iff_isSeqCompact`), translation
  invariance, exact preimage-sum identity `preimage_add_image`, preservation under continuous
  additive group homomorphisms and continuous linear maps, cone monotonicity of sequential and
  stationary cone compactness, and Luc's dual lower-boundedness theorem
  (`IsConeCompact.bddBelow_image`, `IsSeqConeCompact.bddBelow_image`).
- The Durea–Florea comparison and equivalence theorems in seminormed abelian groups: cone
  compactness implies sequential cone compactness when `0 ∈ C`
  (`IsConeCompact.isSeqConeCompact`), sequential cone compactness on a separable subset implies
  cone compactness when `C` is closed under addition
  (`IsSeqConeCompact.isConeCompact_of_isSeparable`), full equivalence under `0 ∈ C`, additive
  closure, and separability (`isConeCompact_iff_isSeqConeCompact_of_isSeparable`), ambient
  `SeparableSpace` specializations, and specializations to `ProperCone ℝ X`.
- Real-line benchmarks and hypothesis-sharpness witnesses separating cone compactness from
  compactness on `[0, ∞)`, refuting cone compactness of `ℝ` with respect to `[0, ∞)`, and
  establishing sharpness of `0 ∈ C` for `{0}` with respect to `[1, ∞)`.

## Main declarations

- `PaperLib.ConeCompactness.IsConeCompact`, `PaperLib.ConeCompactness.isConeCompact_def`,
  `PaperLib.ConeCompactness.isConeCompact_iff`,
  `PaperLib.ConeCompactness.IsConeCompact.elim_finite_subcover`,
  `PaperLib.ConeCompactness.IsConeCompact.elim_finite_subcover_image`,
  `PaperLib.ConeCompactness.isConeCompact_of_finite_subcover`,
  `PaperLib.ConeCompactness.isConeCompact_iff_finite_subcover`.
- `PaperLib.ConeCompactness.IsSeqConeCompact`, `PaperLib.ConeCompactness.isSeqConeCompact_def`,
  `PaperLib.ConeCompactness.isSeqConeCompact_iff`,
  `PaperLib.ConeCompactness.IsStationaryConeCompact`,
  `PaperLib.ConeCompactness.isStationaryConeCompact_def`,
  `PaperLib.ConeCompactness.isStationaryConeCompact_iff`,
  `PaperLib.ConeCompactness.IsStationaryConeCompact.isSeqConeCompact`.
- `PaperLib.ConeCompactness.isConeCompact_empty`,
  `PaperLib.ConeCompactness.isConeCompact_singleton`,
  `PaperLib.ConeCompactness.IsConeCompact.union`,
  `PaperLib.ConeCompactness.isConeCompact_of_finite`,
  `PaperLib.ConeCompactness.isConeCompact_of_isCompact`,
  `PaperLib.ConeCompactness.isConeCompact_zero_iff_isCompact`,
  `PaperLib.ConeCompactness.IsConeCompact.add_left`,
  `PaperLib.ConeCompactness.isConeCompact_add_left_iff`,
  `PaperLib.ConeCompactness.preimage_add_image`,
  `PaperLib.ConeCompactness.IsConeCompact.image_addMonoidHom`,
  `PaperLib.ConeCompactness.IsConeCompact.image_continuousLinearMap`,
  `PaperLib.ConeCompactness.IsConeCompact.bddBelow_image`.
- `PaperLib.ConeCompactness.isSeqConeCompact_empty`,
  `PaperLib.ConeCompactness.isSeqConeCompact_singleton`,
  `PaperLib.ConeCompactness.isSeqConeCompact_of_isSeqCompact`,
  `PaperLib.ConeCompactness.isSeqConeCompact_zero_iff_isSeqCompact`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.mono_cone`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.union`,
  `PaperLib.ConeCompactness.isSeqConeCompact_of_finite`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.add_left`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.image_addMonoidHom`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.image_continuousLinearMap`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.bddBelow_image`.
- `PaperLib.ConeCompactness.IsConeCompact.isSeqConeCompact`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.isConeCompact_of_isSeparable`,
  `PaperLib.ConeCompactness.isConeCompact_iff_isSeqConeCompact_of_isSeparable`,
  `PaperLib.ConeCompactness.IsConeCompact.mono_cone_of_isSeparable`,
  `PaperLib.ConeCompactness.IsSeqConeCompact.isConeCompact`,
  `PaperLib.ConeCompactness.isConeCompact_iff_isSeqConeCompact`,
  `PaperLib.ConeCompactness.isSeqConeCompact_of_isConeCompact_properCone`,
  `PaperLib.ConeCompactness.isConeCompact_of_isSeqConeCompact_properCone`,
  `PaperLib.ConeCompactness.isConeCompact_iff_isSeqConeCompact_properCone`,
  `PaperLib.ConeCompactness.isConeCompact_iff_isSeqConeCompact_properCone_of_separableSpace`.
- `PaperLib.ConeCompactness.isConeCompact_Ici_zero_real`,
  `PaperLib.ConeCompactness.not_isCompact_Ici_zero_real`,
  `PaperLib.ConeCompactness.not_isSeqConeCompact_Ici_zero_univ_real`,
  `PaperLib.ConeCompactness.not_isConeCompact_Ici_zero_univ_real`,
  `PaperLib.ConeCompactness.isConeCompact_singleton_not_isSeqConeCompact_Ici_one`.

## References

* Marius Durea, Elena-Andreea Florea, *Sequential cone-compactness does not imply
  cone-compactness*, arXiv:2501.04728 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Pointwise Topology

universe u v

namespace PaperLib.ConeCompactness

/-! ### Definitions and Indexed Cover Characterizations -/

/-- A subset $A$ of a topological space $X$ equipped with addition is *cone-compact* with respect
to $C \subseteq X$ (Luc, 1989) if every collection $\mathcal{U}$ of open subsets of $X$ satisfying
$A \subseteq \bigcup_{U \in \mathcal{U}} (U + C)$ admits a finite subcollection
$\mathcal{F} \subseteq \mathcal{U}$ with $A \subseteq \bigcup_{U \in \mathcal{F}} (U + C)$. -/
@[expose]
def IsConeCompact {X : Type*} [TopologicalSpace X] [Add X] (C A : Set X) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → (A ⊆ ⋃ U ∈ 𝒰, (U + C)) →
    ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒰 ∧ A ⊆ ⋃ U ∈ ℱ, (U + C)

/-- Definitional equality unfolding `PaperLib.ConeCompactness.IsConeCompact`. -/
theorem isConeCompact_def {X : Type*} [TopologicalSpace X] [Add X] (C A : Set X) :
    IsConeCompact C A =
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → (A ⊆ ⋃ U ∈ 𝒰, (U + C)) →
        ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒰 ∧ A ⊆ ⋃ U ∈ ℱ, (U + C) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.ConeCompactness.IsConeCompact`. -/
theorem isConeCompact_iff {X : Type*} [TopologicalSpace X] [Add X] {C A : Set X} :
    IsConeCompact C A ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → (A ⊆ ⋃ U ∈ 𝒰, (U + C)) →
        ∃ ℱ : Finset (Set X), (↑ℱ : Set (Set X)) ⊆ 𝒰 ∧ A ⊆ ⋃ U ∈ ℱ, (U + C) :=
  Iff.rfl

/-- Universe-polymorphic finite-subcover eliminator for
`PaperLib.ConeCompactness.IsConeCompact`: every indexed open cover
$A \subseteq \bigcup_i (U_i + C)$ admits a finite subcover. -/
theorem IsConeCompact.elim_finite_subcover {X : Type u} [TopologicalSpace X] [Add X]
    {C A : Set X} {ι : Type v} (hA : IsConeCompact C A) (U : ι → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hcov : A ⊆ ⋃ i, (U i + C)) :
    ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, (U i + C) := by
  classical
  have hrange_open : ∀ V ∈ Set.range U, IsOpen V := by
    rintro _ ⟨i, rfl⟩
    exact hUo i
  have hrange_cov : A ⊆ ⋃ V ∈ Set.range U, (V + C) := by
    rwa [Set.biUnion_range]
  obtain ⟨ℱ, hℱsub, hℱcov⟩ := hA (Set.range U) hrange_open hrange_cov
  choose g hg using fun V : ℱ ↦ hℱsub V.property
  refine ⟨Finset.univ.image g, hℱcov.trans ?_⟩
  intro x hx
  rw [Set.mem_iUnion₂] at hx ⊢
  obtain ⟨V, hV, hxV⟩ := hx
  exact ⟨g ⟨V, hV⟩, Finset.mem_image_of_mem g (Finset.mem_univ _), by simpa [hg ⟨V, hV⟩] using hxV⟩

/-- Relativized universe-polymorphic finite-subcover eliminator for
`PaperLib.ConeCompactness.IsConeCompact` over an index subset $s \subseteq \iota$. -/
theorem IsConeCompact.elim_finite_subcover_image {X : Type u} [TopologicalSpace X] [Add X]
    {C A : Set X} {ι : Type v} {s : Set ι} (hA : IsConeCompact C A) {U : ι → Set X}
    (hUo : ∀ i ∈ s, IsOpen (U i)) (hcov : A ⊆ ⋃ i ∈ s, (U i + C)) :
    ∃ t : Finset ι, (↑t : Set ι) ⊆ s ∧ A ⊆ ⋃ i ∈ t, (U i + C) := by
  have hcov' : A ⊆ ⋃ i : s, (U i.val + C) := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨i, hi, hxi⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨t₀, ht₀⟩ :=
    hA.elim_finite_subcover (fun i : s ↦ U i.val) (fun i ↦ hUo i.val i.property) hcov'
  refine ⟨t₀.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · rintro i hi
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hi) with ⟨j, _, rfl⟩
    exact j.property
  · intro x hx
    have hx₀ := ht₀ hx
    rw [Set.mem_iUnion₂] at hx₀ ⊢
    obtain ⟨j, hj, hxj⟩ := hx₀
    exact ⟨j.val, Finset.mem_map.mpr ⟨j, hj, rfl⟩, hxj⟩

/-- If every open family indexed in the ambient universe admits a finite cone-thickened subcover of
$A$, then $A$ is cone-compact with respect to $C$. -/
theorem isConeCompact_of_finite_subcover {X : Type u} [TopologicalSpace X] [Add X] {C A : Set X}
    (h : ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → (A ⊆ ⋃ i, (U i + C)) →
      ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, (U i + C)) :
    IsConeCompact C A := by
  intro 𝒰 hUo hcov
  have hcov' : A ⊆ ⋃ U : 𝒰, ((U : Set X) + C) := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨U, hU, hxU⟩
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨t, ht⟩ := h (fun U : 𝒰 ↦ (U : Set X)) (fun U ↦ hUo U.val U.property) hcov'
  refine ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · rintro V hV
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hV) with ⟨U, _, rfl⟩
    exact U.property
  · intro x hx
    have hx₀ := ht hx
    rw [Set.mem_iUnion₂] at hx₀ ⊢
    obtain ⟨U, hU, hxU⟩ := hx₀
    exact ⟨U.val, Finset.mem_map.mpr ⟨U, hU, rfl⟩, hxU⟩

/-- Characterization of `PaperLib.ConeCompactness.IsConeCompact` by indexed open families in the
ambient universe. -/
theorem isConeCompact_iff_finite_subcover {X : Type u} [TopologicalSpace X] [Add X] {C A : Set X} :
    IsConeCompact C A ↔
      ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → (A ⊆ ⋃ i, (U i + C)) →
        ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, (U i + C) :=
  ⟨fun hA _ U hUo hcov ↦ hA.elim_finite_subcover U hUo hcov, isConeCompact_of_finite_subcover⟩

/-- A subset $A$ of a topological space $X$ equipped with subtraction is *sequentially cone-compact*
with respect to $C \subseteq X$ (Durea–Florea, 2024) if every sequence $(a_n)$ in $A$ admits a
sequence $(c_n)$ in $C$, a limit $x \in A$, and a strictly increasing $\varphi : \mathbb{N} \to
\mathbb{N}$ such that $a_{\varphi(k)} - c_{\varphi(k)} \to x$ as $k \to \infty$. -/
@[expose]
def IsSeqConeCompact {X : Type*} [TopologicalSpace X] [Sub X] (C A : Set X) : Prop :=
  ∀ a : ℕ → X, (∀ n, a n ∈ A) →
    ∃ c : ℕ → X, (∀ n, c n ∈ C) ∧
      ∃ x ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ a (φ k) - c (φ k)) atTop (𝓝 x)

/-- Definitional equality unfolding `PaperLib.ConeCompactness.IsSeqConeCompact`. -/
theorem isSeqConeCompact_def {X : Type*} [TopologicalSpace X] [Sub X] (C A : Set X) :
    IsSeqConeCompact C A =
      ∀ a : ℕ → X, (∀ n, a n ∈ A) →
        ∃ c : ℕ → X, (∀ n, c n ∈ C) ∧
          ∃ x ∈ A, ∃ φ : ℕ → ℕ,
            StrictMono φ ∧ Tendsto (fun k ↦ a (φ k) - c (φ k)) atTop (𝓝 x) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.ConeCompactness.IsSeqConeCompact`. -/
theorem isSeqConeCompact_iff {X : Type*} [TopologicalSpace X] [Sub X] {C A : Set X} :
    IsSeqConeCompact C A ↔
      ∀ a : ℕ → X, (∀ n, a n ∈ A) →
        ∃ c : ℕ → X, (∀ n, c n ∈ C) ∧
          ∃ x ∈ A, ∃ φ : ℕ → ℕ,
            StrictMono φ ∧ Tendsto (fun k ↦ a (φ k) - c (φ k)) atTop (𝓝 x) :=
  Iff.rfl

/-- A subset $A$ of a type $X$ equipped with subtraction is *stationarily cone-compact* with
respect to $C \subseteq X$ if every sequence $(a_n)$ in $A$ admits a sequence $(c_n)$ in $C$ and an
element $x \in A$ such that $a_n - c_n = x$ for all $n \in \mathbb{N}$. -/
@[expose]
def IsStationaryConeCompact {X : Type*} [Sub X] (C A : Set X) : Prop :=
  ∀ a : ℕ → X, (∀ n, a n ∈ A) → ∃ c : ℕ → X, (∀ n, c n ∈ C) ∧ ∃ x ∈ A, ∀ n, a n - c n = x

/-- Definitional equality unfolding `PaperLib.ConeCompactness.IsStationaryConeCompact`. -/
theorem isStationaryConeCompact_def {X : Type*} [Sub X] (C A : Set X) :
    IsStationaryConeCompact C A =
      ∀ a : ℕ → X, (∀ n, a n ∈ A) → ∃ c : ℕ → X, (∀ n, c n ∈ C) ∧ ∃ x ∈ A, ∀ n, a n - c n = x :=
  rfl

/-- Logical equivalence unfolding `PaperLib.ConeCompactness.IsStationaryConeCompact`. -/
theorem isStationaryConeCompact_iff {X : Type*} [Sub X] {C A : Set X} :
    IsStationaryConeCompact C A ↔
      ∀ a : ℕ → X, (∀ n, a n ∈ A) → ∃ c : ℕ → X, (∀ n, c n ∈ C) ∧ ∃ x ∈ A, ∀ n, a n - c n = x :=
  Iff.rfl

/-- Stationary cone compactness implies sequential cone compactness in any topological space. -/
theorem IsStationaryConeCompact.isSeqConeCompact {X : Type*} [TopologicalSpace X] [Sub X]
    {C A : Set X} (hA : IsStationaryConeCompact C A) : IsSeqConeCompact C A := by
  intro a ha
  obtain ⟨c, hc, x, hx, heq⟩ := hA a ha
  refine ⟨c, hc, x, hx, id, strictMono_id, ?_⟩
  simpa only [id, heq] using tendsto_const_nhds

/-! ### Structural Calculus and Dual Lower-Boundedness -/

/-- The empty set is cone-compact with respect to any subset $C$. -/
@[simp]
theorem isConeCompact_empty {X : Type*} [TopologicalSpace X] [Add X] (C : Set X) :
    IsConeCompact C ∅ :=
  fun _ _ _ ↦ ⟨∅, by simp, Set.empty_subset _⟩

/-- Every singleton $\{x\}$ is cone-compact with respect to any subset $C$ (with no assumption on
$C$). -/
@[simp]
theorem isConeCompact_singleton {X : Type*} [TopologicalSpace X] [Add X] (C : Set X) (x : X) :
    IsConeCompact C {x} := by
  intro 𝒰 _ hcov
  have hx := hcov (Set.mem_singleton x)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨U, hU, hxU⟩ := hx
  exact ⟨{U}, by simpa using hU, by simpa using hxU⟩

/-- The union of two $C$-cone-compact sets is $C$-cone-compact. -/
theorem IsConeCompact.union {X : Type*} [TopologicalSpace X] [Add X] {C A₁ A₂ : Set X}
    (h₁ : IsConeCompact C A₁) (h₂ : IsConeCompact C A₂) :
    IsConeCompact C (A₁ ∪ A₂) := by
  classical
  intro 𝒰 hUo hcov
  obtain ⟨ℱ₁, hℱ₁sub, hℱ₁cov⟩ := h₁ 𝒰 hUo (Set.subset_union_left.trans hcov)
  obtain ⟨ℱ₂, hℱ₂sub, hℱ₂cov⟩ := h₂ 𝒰 hUo (Set.subset_union_right.trans hcov)
  refine ⟨ℱ₁ ∪ ℱ₂, ?_, Set.union_subset ?_ ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hℱ₁sub hℱ₂sub
  · exact hℱ₁cov.trans (Set.biUnion_mono Finset.subset_union_left fun _ _ ↦ Subset.rfl)
  · exact hℱ₂cov.trans (Set.biUnion_mono Finset.subset_union_right fun _ _ ↦ Subset.rfl)

/-- Every finite subset is cone-compact with respect to any subset $C$. -/
theorem isConeCompact_of_finite {X : Type*} [TopologicalSpace X] [Add X] (C : Set X) {A : Set X}
    (hA : A.Finite) : IsConeCompact C A := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ IsConeCompact C s) A hA
    (isConeCompact_empty C) fun {x s} _ _ hs ↦ ?_
  rw [← Set.singleton_union]
  exact (isConeCompact_singleton C x).union hs

/-- In a topological group (or any group with continuous right translations), every compact set is
cone-compact with respect to every subset $C$. -/
theorem isConeCompact_of_isCompact {X : Type*} [TopologicalSpace X] [AddGroup X]
    [ContinuousConstVAdd Xᵃᵒᵖ X] (C : Set X) {A : Set X} (hA : IsCompact A) :
    IsConeCompact C A := by
  intro 𝒰 hUo hcov
  have hcov' : A ⊆ ⋃ U : 𝒰, ((U : Set X) + C) := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨U, hU, hxU⟩
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨t, ht⟩ :=
    hA.elim_finite_subcover (fun U : 𝒰 ↦ (U : Set X) +
      C) (fun U ↦ (hUo U.val U.property).add_right) hcov'
  refine ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · rintro V hV
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hV) with ⟨U, _, rfl⟩
    exact U.property
  · intro x hx
    have hx₀ := ht hx
    rw [Set.mem_iUnion₂] at hx₀ ⊢
    obtain ⟨U, hU, hxU⟩ := hx₀
    exact ⟨U.val, Finset.mem_map.mpr ⟨U, hU, rfl⟩, hxU⟩

/-- Cone compactness with respect to $\{(0 : X)\}$ is equivalent to topological compactness. -/
@[simp, grind =]
theorem isConeCompact_zero_iff_isCompact {X : Type*} [TopologicalSpace X] [AddZeroClass X]
    {A : Set X} : IsConeCompact {(0 : X)} A ↔ IsCompact A := by
  have hzero : ∀ U : Set X, U + ({(0 : X)} : Set X) = U := fun U ↦ by
    ext x
    simp
  rw [isConeCompact_iff_finite_subcover, isCompact_iff_finite_subcover]
  simp_rw [hzero]

/-- Left translation preserves cone compactness in a topological group. -/
theorem IsConeCompact.add_left {X : Type*} [TopologicalSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] {C A : Set X} (hA : IsConeCompact C A) (x₀ : X) :
    IsConeCompact C ({x₀} + A) := by
  intro 𝒰 hUo hcov
  have hcov' : A ⊆ ⋃ U : 𝒰, (({-x₀} + (U : Set X)) + C) := by
    intro a ha
    have hx₀a : x₀ + a ∈ {x₀} + A := ⟨x₀, rfl, a, ha, rfl⟩
    have hmem := hcov hx₀a
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨U, hU, hu⟩ := hmem
    rw [Set.mem_iUnion]
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [add_assoc]
    exact ⟨-x₀, rfl, x₀ + a, hu, neg_add_cancel_left x₀ a⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover
    (fun U : 𝒰 ↦ {-x₀} + (U : Set X)) (fun U ↦ (hUo U.val U.property).add_left) hcov'
  refine ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · rintro V hV
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hV) with ⟨U, _, rfl⟩
    exact U.property
  · rw [Set.singleton_add]
    rintro _ ⟨a, ha, rfl⟩
    have ha₀ := ht ha
    rw [Set.mem_iUnion₂] at ha₀ ⊢
    obtain ⟨U, hU, haU⟩ := ha₀
    rw [add_assoc, Set.singleton_add] at haU
    rcases haU with ⟨z, hz, hza⟩
    have hzx : z = x₀ + a := by
      have := congrArg (x₀ + ·) hza
      simpa [add_neg_cancel_left] using this
    refine ⟨U.val, Finset.mem_map.mpr ⟨U, hU, rfl⟩, ?_⟩
    dsimp only
    rwa [← hzx]

/-- Cone compactness is invariant under left translation in a topological group. -/
theorem isConeCompact_add_left_iff {X : Type*} [TopologicalSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] {C A : Set X} (x₀ : X) :
    IsConeCompact C ({x₀} + A) ↔ IsConeCompact C A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_left x₀⟩
  have h' := h.add_left (-x₀)
  have heq : {-x₀} + ({x₀} + A) = A := by
    rw [← add_assoc, Set.singleton_add_singleton, neg_add_cancel, Set.singleton_zero, zero_add]
  rwa [heq] at h'

/-- Image under left addition `(x₀ + ·)` preserves cone compactness in a topological group. -/
theorem IsConeCompact.image_add_left {X : Type*} [TopologicalSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] {C A : Set X} (hA : IsConeCompact C A) (x₀ : X) :
    IsConeCompact C ((x₀ + ·) '' A) := by
  rw [← Set.singleton_add]
  exact hA.add_left x₀

/-- For any additive group homomorphism $f : X \to+ Y$, $f^{-1}(U + f(C)) = f^{-1}(U) + C$. -/
theorem preimage_add_image {X Y : Type*} [AddGroup X] [AddGroup Y] (f : X →+ Y)
    (U : Set Y) (C : Set X) :
    f ⁻¹' (U + f '' C) = f ⁻¹' U + C := by
  ext z
  constructor
  · rintro ⟨u, hu, _, ⟨c, hc, rfl⟩, hfz⟩
    refine ⟨z - c, ?_, c, hc, sub_add_cancel z c⟩
    have hu_eq : f (z - c) = u := by
      rw [map_sub, ← hfz, add_sub_cancel_right]
    simpa [hu_eq] using hu
  · rintro ⟨x, hx, c, hc, rfl⟩
    exact ⟨f x, hx, f c, ⟨c, hc, rfl⟩, (map_add f x c).symm⟩

/-- Continuous additive group homomorphisms map $C$-cone-compact sets to $f(C)$-cone-compact
sets. -/
theorem IsConeCompact.image_addMonoidHom {X Y : Type*} [TopologicalSpace X] [AddGroup X]
    [TopologicalSpace Y] [AddGroup Y] {C A : Set X} (hA : IsConeCompact C A) (f : X →+ Y)
    (hf : Continuous f) :
    IsConeCompact (f '' C) (f '' A) := by
  intro 𝒰 hUo hcov
  have hcov' : A ⊆ ⋃ U : 𝒰, (f ⁻¹' (U : Set Y) + C) := by
    intro a ha
    have hfa : f a ∈ ⋃ U ∈ 𝒰, (U + f '' C) := hcov ⟨a, ha, rfl⟩
    rw [Set.mem_iUnion₂] at hfa
    obtain ⟨U, hU, hfaU⟩ := hfa
    rw [Set.mem_iUnion]
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [← preimage_add_image]
    exact hfaU
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover
    (fun U : 𝒰 ↦ f ⁻¹' (U : Set Y)) (fun U ↦ (hUo U.val U.property).preimage hf) hcov'
  refine ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · rintro V hV
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hV) with ⟨U, _, rfl⟩
    exact U.property
  · rintro _ ⟨a, ha, rfl⟩
    have ha₀ := ht ha
    rw [Set.mem_iUnion₂] at ha₀ ⊢
    obtain ⟨U, hU, haU⟩ := ha₀
    rw [← preimage_add_image] at haU
    exact ⟨U.val, Finset.mem_map.mpr ⟨U, hU, rfl⟩, haU⟩

/-- Continuous linear maps preserve cone compactness: if $A$ is $C$-cone-compact, then $L(A)$ is
$L(C)$-cone-compact. -/
theorem IsConeCompact.image_continuousLinearMap {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {C A : Set X} (hA : IsConeCompact C A) (L : X →L[ℝ] Y) :
    IsConeCompact (L '' C) (L '' A) :=
  hA.image_addMonoidHom L.toLinearMap.toAddMonoidHom L.continuous

/-- Luc's dual lower-boundedness theorem: if $0 \in C$, $A$ is $C$-cone-compact, and
$\varphi : X \to+ \mathbb{R}$ is continuous and nonnegative on $C$, then $\varphi(A)$ is bounded
below. -/
theorem IsConeCompact.bddBelow_image {X : Type*} [TopologicalSpace X] [AddZeroClass X]
    {C A : Set X} (h0 : (0 : X) ∈ C) (hA : IsConeCompact C A) (φ : X →+ ℝ) (hφ : Continuous φ)
    (hC : ∀ c ∈ C, 0 ≤ φ c) :
    BddBelow (φ '' A) := by
  have hcov : A ⊆ ⋃ n : ℕ, (φ ⁻¹' Set.Ioi (-(n : ℝ)) + C) := by
    intro a _
    obtain ⟨n, hn⟩ := exists_nat_gt (-φ a)
    rw [Set.mem_iUnion]
    exact ⟨n, a, neg_lt.mp hn, 0, h0, add_zero a⟩
  obtain ⟨t, ht⟩ :=
    hA.elim_finite_subcover (fun n : ℕ ↦ φ ⁻¹' Set.Ioi (-(n : ℝ)))
      (fun _ ↦ isOpen_Ioi.preimage hφ) hcov
  refine ⟨-((t.sup id : ℕ) : ℝ), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have ha₀ := ht ha
  rw [Set.mem_iUnion₂] at ha₀
  obtain ⟨n, hn, u, hu, c, hc, rfl⟩ := ha₀
  have hn_le : (n : ℝ) ≤ (t.sup id : ℕ) := Nat.cast_le.mpr (Finset.le_sup (f := id) hn)
  have hu_gt : -(n : ℝ) < φ u := hu
  have hc_nonneg : 0 ≤ φ c := hC c hc
  rw [map_add]
  linarith

/-- Specialization of Luc's dual lower-boundedness theorem to continuous linear functionals
$L : X \toL[\mathbb{R}] \mathbb{R}$. -/
theorem IsConeCompact.bddBelow_image_continuousLinearMap {X : Type*} [TopologicalSpace X]
    [AddCommMonoid X] [Module ℝ X] {C A : Set X} (h0 : (0 : X) ∈ C) (hA : IsConeCompact C A)
    (L : X →L[ℝ] ℝ) (hC : ∀ c ∈ C, 0 ≤ L c) :
    BddBelow (L '' A) :=
  hA.bddBelow_image h0 L.toLinearMap.toAddMonoidHom L.continuous hC

/-! ### Calculus of Stationary and Sequential Cone Compactness -/

/-- The empty set is stationarily cone-compact with respect to any subset $C$. -/
@[simp]
theorem isStationaryConeCompact_empty {X : Type*} [Sub X] (C : Set X) :
    IsStationaryConeCompact C ∅ :=
  fun _ ha ↦ False.elim (ha 0)

/-- If $0 \in C$, every singleton $\{x\}$ is stationarily $C$-cone-compact. -/
theorem isStationaryConeCompact_singleton {X : Type*} [SubNegZeroMonoid X] {C : Set X}
    (h0 : (0 : X) ∈ C) (x : X) : IsStationaryConeCompact C {x} := by
  intro a ha
  refine ⟨fun _ ↦ 0, fun _ ↦ h0, x, Set.mem_singleton x, fun n ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp (ha n), sub_zero]

/-- Stationary cone compactness is monotone with respect to enlarging the cone $C$. -/
theorem IsStationaryConeCompact.mono_cone {X : Type*} [Sub X] {C₁ C₂ A : Set X} (hC : C₁ ⊆ C₂)
    (hA : IsStationaryConeCompact C₁ A) : IsStationaryConeCompact C₂ A := by
  intro a ha
  obtain ⟨c, hc, x, hx, heq⟩ := hA a ha
  exact ⟨c, fun n ↦ hC (hc n), x, hx, heq⟩

/-- The empty set is sequentially cone-compact with respect to any subset $C$. -/
@[simp]
theorem isSeqConeCompact_empty {X : Type*} [TopologicalSpace X] [Sub X] (C : Set X) :
    IsSeqConeCompact C ∅ :=
  fun _ ha ↦ False.elim (ha 0)

/-- If $0 \in C$, every singleton $\{x\}$ is sequentially $C$-cone-compact. -/
theorem isSeqConeCompact_singleton {X : Type*} [TopologicalSpace X] [SubNegZeroMonoid X]
    {C : Set X} (h0 : (0 : X) ∈ C) (x : X) : IsSeqConeCompact C {x} :=
  (isStationaryConeCompact_singleton h0 x).isSeqConeCompact

/-- If $0 \in C$, every sequentially compact set is sequentially $C$-cone-compact. -/
theorem isSeqConeCompact_of_isSeqCompact {X : Type*} [TopologicalSpace X] [SubNegZeroMonoid X]
    {C A : Set X} (h0 : (0 : X) ∈ C) (hA : IsSeqCompact A) : IsSeqConeCompact C A := by
  intro a ha
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hA ha
  exact ⟨fun _ ↦ 0, fun _ ↦ h0, x, hx, φ, hφ,
    by simpa only [Function.comp_def, sub_zero] using hlim⟩

/-- Sequential cone compactness with respect to $\{(0 : X)\}$ is equivalent to sequential
compactness. -/
@[simp, grind =]
theorem isSeqConeCompact_zero_iff_isSeqCompact {X : Type*} [TopologicalSpace X]
    [SubNegZeroMonoid X] {A : Set X} :
    IsSeqConeCompact {(0 : X)} A ↔ IsSeqCompact A := by
  refine ⟨fun h a ha ↦ ?_, isSeqConeCompact_of_isSeqCompact (Set.mem_singleton 0)⟩
  obtain ⟨c, hc, x, hx, φ, hφ, hlim⟩ := h a ha
  have hc0 : ∀ k, c (φ k) = 0 := fun k ↦ Set.mem_singleton_iff.mp (hc (φ k))
  exact ⟨x, hx, φ, hφ, by simpa only [Function.comp_def, hc0, sub_zero] using hlim⟩

/-- Sequential cone compactness is monotone with respect to enlarging the cone $C$. -/
theorem IsSeqConeCompact.mono_cone {X : Type*} [TopologicalSpace X] [Sub X] {C₁ C₂ A : Set X}
    (hC : C₁ ⊆ C₂) (hA : IsSeqConeCompact C₁ A) : IsSeqConeCompact C₂ A := by
  intro a ha
  obtain ⟨c, hc, x, hx, φ, hφ, hlim⟩ := hA a ha
  exact ⟨c, fun n ↦ hC (hc n), x, hx, φ, hφ, hlim⟩

/-- Private helper lifting sequential cone compactness along an infinite index subset into $B$. -/
private theorem exists_seqCone_subseq_of_infinite_mem {X : Type*} [TopologicalSpace X]
    [Sub X] {C B A : Set X} (hB : IsSeqConeCompact C B) (hBA : B ⊆ A)
    {a : ℕ → X} (hinf : {n : ℕ | a n ∈ B}.Infinite) :
    ∃ c : ℕ → X, (∀ n, c n ∈ C) ∧
      ∃ x ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ a (φ k) - c (φ k)) atTop (𝓝 x) := by
  classical
  let ψ : ℕ → ℕ := Nat.nth fun n ↦ a n ∈ B
  have hψ_mono : StrictMono ψ := Nat.nth_strictMono hinf
  have hψ_mem : ∀ m, a (ψ m) ∈ B := Nat.nth_mem_of_infinite hinf
  obtain ⟨d, hd, x, hxB, θ, hθ_mono, hlim⟩ := hB (fun m ↦ a (ψ m)) hψ_mem
  let c : ℕ → X := fun n ↦ if h : ∃ m, ψ m = n then d h.choose else d 0
  have hc_mem : ∀ n, c n ∈ C := by
    intro n
    dsimp only [c]
    split_ifs with h
    · exact hd h.choose
    · exact hd 0
  have hc_eq : ∀ k, c (ψ (θ k)) = d (θ k) := by
    intro k
    dsimp only [c]
    split_ifs with h
    · exact congrArg d (hψ_mono.injective h.choose_spec)
    · exact False.elim (h ⟨θ k, rfl⟩)
  refine ⟨c, hc_mem, x, hBA hxB, ψ ∘ θ, hψ_mono.comp hθ_mono, ?_⟩
  simpa only [Function.comp_apply, hc_eq] using hlim

/-- The union of two sequentially $C$-cone-compact sets is sequentially $C$-cone-compact. -/
theorem IsSeqConeCompact.union {X : Type*} [TopologicalSpace X] [Sub X] {C A₁ A₂ : Set X}
    (h₁ : IsSeqConeCompact C A₁) (h₂ : IsSeqConeCompact C A₂) :
    IsSeqConeCompact C (A₁ ∪ A₂) := by
  intro a ha
  have huniv : ({n : ℕ | a n ∈ A₁} ∪ {n : ℕ | a n ∈ A₂}) = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ ha n
  have hinf : ({n : ℕ | a n ∈ A₁} ∪ {n : ℕ | a n ∈ A₂}).Infinite := by
    rw [huniv]
    exact Set.infinite_univ
  rcases Set.infinite_union.mp hinf with hinf₁ | hinf₂
  · exact exists_seqCone_subseq_of_infinite_mem h₁ Set.subset_union_left hinf₁
  · exact exists_seqCone_subseq_of_infinite_mem h₂ Set.subset_union_right hinf₂

/-- If $0 \in C$, every finite subset is sequentially $C$-cone-compact. -/
theorem isSeqConeCompact_of_finite {X : Type*} [TopologicalSpace X] [SubNegZeroMonoid X]
    {C A : Set X} (h0 : (0 : X) ∈ C) (hA : A.Finite) : IsSeqConeCompact C A := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ IsSeqConeCompact C s) A hA
    (isSeqConeCompact_empty C) fun {x s} _ _ hs ↦ ?_
  rw [← Set.singleton_union]
  exact (isSeqConeCompact_singleton h0 x).union hs

/-- Left translation preserves sequential cone compactness in a topological group. -/
theorem IsSeqConeCompact.add_left {X : Type*} [TopologicalSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] {C A : Set X} (hA : IsSeqConeCompact C A) (x₀ : X) :
    IsSeqConeCompact C ({x₀} + A) := by
  intro b hb
  have ha : ∀ n, -x₀ + b n ∈ A := by
    intro n
    have hbn := hb n
    rw [Set.singleton_add] at hbn
    rcases hbn with ⟨a, ha, hba⟩
    rw [← hba, neg_add_cancel_left]
    exact ha
  obtain ⟨c, hc, x, hx, φ, hφ, hlim⟩ := hA (fun n ↦ -x₀ + b n) ha
  refine ⟨c, hc, x₀ + x, ⟨x₀, rfl, x, hx, rfl⟩, φ, hφ, ?_⟩
  have heq : ∀ k, b (φ k) - c (φ k) = x₀ + (-x₀ + b (φ k) - c (φ k)) := fun k ↦ by
    rw [← add_sub_assoc, add_neg_cancel_left]
  simp_rw [heq]
  exact ((continuous_const_add x₀).tendsto x).comp hlim

/-- Sequential cone compactness is invariant under left translation in a topological group. -/
theorem isSeqConeCompact_add_left_iff {X : Type*} [TopologicalSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] {C A : Set X} (x₀ : X) :
    IsSeqConeCompact C ({x₀} + A) ↔ IsSeqConeCompact C A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_left x₀⟩
  have h' := h.add_left (-x₀)
  have heq : {-x₀} + ({x₀} + A) = A := by
    rw [← add_assoc, Set.singleton_add_singleton, neg_add_cancel, Set.singleton_zero, zero_add]
  rwa [heq] at h'

/-- Image under left addition `(x₀ + ·)` preserves sequential cone compactness in a topological
group. -/
theorem IsSeqConeCompact.image_add_left {X : Type*} [TopologicalSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] {C A : Set X} (hA : IsSeqConeCompact C A) (x₀ : X) :
    IsSeqConeCompact C ((x₀ + ·) '' A) := by
  rw [← Set.singleton_add]
  exact hA.add_left x₀

/-- Continuous additive group homomorphisms map sequentially $C$-cone-compact sets to sequentially
$C'$-cone-compact sets whenever $f(C) \subseteq C'$. -/
theorem IsSeqConeCompact.image_addMonoidHom {X Y : Type*} [TopologicalSpace X] [AddGroup X]
    [TopologicalSpace Y] [AddGroup Y] {C A : Set X} {C' : Set Y} (hA : IsSeqConeCompact C A)
    (f : X →+ Y) (hf : Continuous f) (hC : f '' C ⊆ C') :
    IsSeqConeCompact C' (f '' A) := by
  classical
  intro b hb
  choose a ha hfa using hb
  obtain ⟨c, hc, x, hx, φ, hφ, hlim⟩ := hA a ha
  refine ⟨fun n ↦ f (c n), fun n ↦ hC ⟨c n, hc n, rfl⟩, f x, ⟨x, hx, rfl⟩, φ, hφ, ?_⟩
  have heq : ∀ k, b (φ k) - f (c (φ k)) = f (a (φ k) - c (φ k)) := fun k ↦ by
    rw [← hfa (φ k), map_sub]
  simp_rw [heq]
  exact (hf.tendsto x).comp hlim

/-- Continuous linear maps preserve sequential cone compactness under $L(C) \subseteq C'$. -/
theorem IsSeqConeCompact.image_continuousLinearMap {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {C A : Set X} {C' : Set Y} (hA : IsSeqConeCompact C A) (L : X →L[ℝ] Y) (hC : L '' C ⊆ C') :
    IsSeqConeCompact C' (L '' A) :=
  hA.image_addMonoidHom L.toLinearMap.toAddMonoidHom L.continuous hC

/-- Sequential dual lower-boundedness: if $A$ is sequentially $C$-cone-compact in an additive group
with a topology and $\psi : X \to+ \mathbb{R}$ is continuous and nonnegative on $C$, then
$\psi(A)$ is bounded below. -/
theorem IsSeqConeCompact.bddBelow_image {X : Type*} [TopologicalSpace X] [AddGroup X]
    {C A : Set X} (hA : IsSeqConeCompact C A) (ψ : X →+ ℝ) (hψ : Continuous ψ)
    (hC : ∀ c ∈ C, 0 ≤ ψ c) :
    BddBelow (ψ '' A) := by
  classical
  by_contra hnb
  have hex : ∀ n : ℕ, ∃ a ∈ A, ψ a < -(n : ℝ) := by
    intro n
    by_contra hn
    push Not at hn
    exact hnb ⟨-(n : ℝ), by rintro _ ⟨a, ha, rfl⟩; exact hn a ha⟩
  choose a ha hψa using hex
  obtain ⟨c, hc, x, _, φ, hφ, hlim⟩ := hA a ha
  have hlimψ : Tendsto (fun k ↦ ψ (a (φ k) - c (φ k))) atTop (𝓝 (ψ x)) :=
    (hψ.tendsto x).comp hlim
  have hev : ∀ᶠ k in atTop, ψ x - 1 < ψ (a (φ k) - c (φ k)) :=
    hlimψ.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt (-(ψ x - 1))
  let k := max K M
  have hk₁ : ψ x - 1 < ψ (a (φ k) - c (φ k)) := hK k (le_max_left K M)
  have hk₂ : ψ (a (φ k) - c (φ k)) ≤ ψ (a (φ k)) := by
    rw [map_sub]
    linarith [hC (c (φ k)) (hc (φ k))]
  have hk₃ : ψ (a (φ k)) < -(φ k : ℝ) := hψa (φ k)
  have hk₄ : (M : ℝ) ≤ (φ k : ℝ) :=
    Nat.cast_le.mpr (le_trans (le_max_right K M) (hφ.id_le k))
  linarith

/-- Specialization of sequential dual lower-boundedness to continuous linear functionals
$L : X \toL[\mathbb{R}] \mathbb{R}$. -/
theorem IsSeqConeCompact.bddBelow_image_continuousLinearMap {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] {C A : Set X} (hA : IsSeqConeCompact C A) (L : X →L[ℝ] ℝ)
    (hC : ∀ c ∈ C, 0 ≤ L c) :
    BddBelow (L '' A) :=
  hA.bddBelow_image L.toLinearMap.toAddMonoidHom L.continuous hC

/-! ### The Durea–Florea Equivalence Theorems -/

/-- Private group-subtraction rewriting for membership in $U + C$. -/
private theorem mem_add_iff_exists_sub_mem {X : Type*} [AddGroup X] {U C : Set X} {y : X} :
    y ∈ U + C ↔ ∃ c ∈ C, y - c ∈ U := by
  constructor
  · rintro ⟨u, hu, c, hc, rfl⟩
    exact ⟨c, hc, by simpa [add_sub_cancel_right] using hu⟩
  · rintro ⟨c, hc, hu⟩
    exact ⟨y - c, hu, c, hc, sub_add_cancel y c⟩

/-- Durea–Florea theorem (cone compactness implies sequential cone compactness): in a seminormed
abelian group, if $0 \in C$ and $A$ is $C$-cone-compact, then $A$ is sequentially
$C$-cone-compact. -/
theorem IsConeCompact.isSeqConeCompact {X : Type*} [SeminormedAddCommGroup X] {C A : Set X}
    (h0 : (0 : X) ∈ C) (hA : IsConeCompact C A) :
    IsSeqConeCompact C A := by
  classical
  intro a ha
  by_cases hfreq :
      ∃ x ∈ A, ∀ k N : ℕ, ∃ n ≥ N, a n ∈ Metric.ball x (1 / ((k : ℝ) + 1)) + C
  · obtain ⟨x, hxA, hfreq⟩ := hfreq
    let step : ℕ → ℕ → ℕ := fun k N ↦ (hfreq k N).choose
    obtain ⟨φ, hφ_mono, hφ_ball⟩ :
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ k : ℕ, ∃ d ∈ C, a (φ k) - d ∈ Metric.ball x (1 / ((k : ℝ) + 1)) := by
      let φ₀ : ℕ → ℕ := Nat.rec (step 0 0) fun k prev ↦ step (k + 1) (prev + 1)
      refine ⟨φ₀, strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_succ_le (hfreq (k + 1) (φ₀ k + 1)).choose_spec.1, fun k ↦ ?_⟩
      rw [← mem_add_iff_exists_sub_mem]
      cases k with
      | zero => simpa [φ₀, step] using (hfreq 0 0).choose_spec.2
      | succ k => simpa [φ₀, step] using (hfreq (k + 1) (φ₀ k + 1)).choose_spec.2
    choose d hd_mem hd_ball using hφ_ball
    let c : ℕ → X := fun n ↦ if h : ∃ k, φ k = n then d h.choose else 0
    have hc_mem : ∀ n, c n ∈ C := by
      intro n
      dsimp only [c]
      split_ifs with h
      · exact hd_mem h.choose
      · exact h0
    have hc_eq : ∀ k, c (φ k) = d k := by
      intro k
      dsimp only [c]
      split_ifs with h
      · exact congrArg d (hφ_mono.injective h.choose_spec)
      · exact False.elim (h ⟨k, rfl⟩)
    refine ⟨c, hc_mem, x, hxA, φ, hφ_mono, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hlim0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hlim0.eventually (Iio_mem_nhds hε)] with k hk
    have hdist : dist (a (φ k) - c (φ k)) x < 1 / ((k : ℝ) + 1) := by
      simpa [hc_eq k, Metric.mem_ball] using hd_ball k
    exact hdist.trans hk
  · exfalso
    push Not at hfreq
    choose kx Nx hNx using fun x : A ↦ hfreq x.val x.property
    let U : A → Set X := fun x ↦ Metric.ball x.val (1 / ((kx x : ℝ) + 1))
    have hcov : A ⊆ ⋃ x : A, (U x + C) := by
      intro y hy
      rw [Set.mem_iUnion]
      refine ⟨⟨y, hy⟩, y, ?_, 0, h0, add_zero y⟩
      simp only [U, Metric.mem_ball, dist_self]
      positivity
    obtain ⟨t, ht⟩ := hA.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hcov
    let N : ℕ := t.sup Nx
    have haN := ht (ha N)
    rw [Set.mem_iUnion₂] at haN
    obtain ⟨x, hx, haNx⟩ := haN
    exact hNx x N (Finset.le_sup hx) haNx

/-- Durea–Florea theorem (sequential cone compactness implies cone compactness on separable sets):
in a seminormed abelian group, if $C$ is closed under addition, $A$ is sequentially
$C$-cone-compact, and $A$ is separable, then $A$ is $C$-cone-compact. -/
theorem IsSeqConeCompact.isConeCompact_of_isSeparable {X : Type*} [SeminormedAddCommGroup X]
    {C A : Set X} (hadd : ∀ ⦃x y : X⦄, x ∈ C → y ∈ C → x + y ∈ C)
    (hseq : IsSeqConeCompact C A) (hsep : TopologicalSpace.IsSeparable A) :
    IsConeCompact C A := by
  classical
  intro 𝒰 hUo hcov
  rcases 𝒰.eq_empty_or_nonempty with rfl | h𝒰ne
  · exact ⟨∅, by simp, by simpa using hcov⟩
  have : Nonempty ↥𝒰 := h𝒰ne.to_subtype
  have : TopologicalSpace.SeparableSpace ↥A := hsep.separableSpace
  have : SecondCountableTopology ↥A := UniformSpace.secondCountable_of_separable ↥A
  have hLind : IsLindelof A := isLindelof_iff_lindelofSpace.mpr inferInstance
  have hcov' : A ⊆ ⋃ U : 𝒰, ((U : Set X) + C) := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨U, hU, hxU⟩
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨g, hg⟩ := hLind.indexed_countable_subcover
    (fun U : 𝒰 ↦ (U : Set X) + C) (fun U ↦ (hUo U.val U.property).add_right) hcov'
  by_contra hno
  have hex : ∀ n : ℕ, ∃ a ∈ A, ∀ k ≤ n, a ∉ (g k : Set X) + C := by
    intro n
    by_contra hn
    push Not at hn
    refine hno ⟨(Finset.range (n + 1)).image fun k ↦ (g k : Set X), ?_, ?_⟩
    · rintro V hV
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hV) with ⟨k, _, rfl⟩
      exact (g k).property
    · intro a ha
      obtain ⟨k, hkn, hak⟩ := hn a ha
      rw [Set.mem_iUnion₂]
      exact ⟨(g k : Set X),
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)), hak⟩
  choose a ha havoid using hex
  obtain ⟨c, hc, x, hxA, φ, hφ_mono, hlim⟩ := hseq a ha
  have hx_cov := hg hxA
  rw [Set.mem_iUnion] at hx_cov
  obtain ⟨k₀, u₀, hu₀, c₀, hc₀, hx_eq⟩ := hx_cov
  have hu₀_eq : x - c₀ = u₀ := by
    rw [← hx_eq, add_sub_cancel_right]
  have hlim_sub : Tendsto (fun m ↦ a (φ m) - c (φ m) - c₀) atTop (𝓝 u₀) := by
    rw [← hu₀_eq]
    exact hlim.sub_const c₀
  have hev : ∀ᶠ m in atTop, a (φ m) - c (φ m) - c₀ ∈ (g k₀ : Set X) :=
    hlim_sub.eventually ((hUo (g k₀).val (g k₀).property).mem_nhds hu₀)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let m := max M k₀
  have hu' : a (φ m) - c (φ m) - c₀ ∈ (g k₀ : Set X) := hM m (le_max_left M k₀)
  have hc' : c₀ + c (φ m) ∈ C := hadd hc₀ (hc (φ m))
  have hmem : a (φ m) ∈ (g k₀ : Set X) + C :=
    ⟨a (φ m) - c (φ m) - c₀, hu', c₀ + c (φ m), hc', by
      dsimp only
      rw [← add_assoc, sub_add_cancel, sub_add_cancel]⟩
  exact havoid (φ m) k₀ (le_trans (le_max_right M k₀) (hφ_mono.id_le m)) hmem

/-- Durea–Florea equivalence theorem: in a seminormed abelian group, if $0 \in C$, $C$ is closed
under addition, and $A$ is separable, then $A$ is $C$-cone-compact if and only if $A$ is
sequentially $C$-cone-compact. -/
theorem isConeCompact_iff_isSeqConeCompact_of_isSeparable {X : Type*} [SeminormedAddCommGroup X]
    {C A : Set X} (h0 : (0 : X) ∈ C) (hadd : ∀ ⦃x y : X⦄, x ∈ C → y ∈ C → x + y ∈ C)
    (hsep : TopologicalSpace.IsSeparable A) :
    IsConeCompact C A ↔ IsSeqConeCompact C A :=
  ⟨fun h ↦ h.isSeqConeCompact h0, fun h ↦ h.isConeCompact_of_isSeparable hadd hsep⟩

/-- Cone monotonicity for topological cone compactness on separable sets in a seminormed abelian
group when $0 \in C_1$, $C_1 \subseteq C_2$, and $C_2$ is closed under addition. -/
theorem IsConeCompact.mono_cone_of_isSeparable {X : Type*} [SeminormedAddCommGroup X]
    {C₁ C₂ A : Set X} (h0 : (0 : X) ∈ C₁) (hC : C₁ ⊆ C₂)
    (hadd : ∀ ⦃x y : X⦄, x ∈ C₂ → y ∈ C₂ → x + y ∈ C₂)
    (hsep : TopologicalSpace.IsSeparable A) (hA : IsConeCompact C₁ A) :
    IsConeCompact C₂ A :=
  ((hA.isSeqConeCompact h0).mono_cone hC).isConeCompact_of_isSeparable hadd hsep

/-- In a separable seminormed abelian group, sequential cone compactness implies cone compactness
whenever $C$ is closed under addition. -/
theorem IsSeqConeCompact.isConeCompact {X : Type*} [SeminormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] {C A : Set X}
    (hadd : ∀ ⦃x y : X⦄, x ∈ C → y ∈ C → x + y ∈ C) (hseq : IsSeqConeCompact C A) :
    IsConeCompact C A :=
  hseq.isConeCompact_of_isSeparable hadd (.of_separableSpace A)

/-- In a separable seminormed abelian group, cone compactness and sequential cone compactness are
equivalent whenever $0 \in C$ and $C$ is closed under addition. -/
theorem isConeCompact_iff_isSeqConeCompact {X : Type*} [SeminormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] {C A : Set X} (h0 : (0 : X) ∈ C)
    (hadd : ∀ ⦃x y : X⦄, x ∈ C → y ∈ C → x + y ∈ C) :
    IsConeCompact C A ↔ IsSeqConeCompact C A :=
  isConeCompact_iff_isSeqConeCompact_of_isSeparable h0 hadd (.of_separableSpace A)

/-- For any `ProperCone ℝ X` in a real seminormed space, cone compactness implies sequential cone
compactness. -/
theorem isSeqConeCompact_of_isConeCompact_properCone {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (C : ProperCone ℝ X) {A : Set X} (hA : IsConeCompact (C : Set X) A) :
    IsSeqConeCompact (C : Set X) A :=
  hA.isSeqConeCompact (zero_mem C)

/-- For any `ProperCone ℝ X` in a real seminormed space, sequential cone compactness on a
separable subset implies cone compactness. -/
theorem isConeCompact_of_isSeqConeCompact_properCone {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (C : ProperCone ℝ X) {A : Set X} (hA : IsSeqConeCompact (C : Set X) A)
    (hsep : TopologicalSpace.IsSeparable A) :
    IsConeCompact (C : Set X) A :=
  hA.isConeCompact_of_isSeparable (fun _ _ hx hy ↦ add_mem hx hy) hsep

/-- Equivalence of cone compactness and sequential cone compactness for a `ProperCone ℝ X` on any
separable subset of a real seminormed space. -/
theorem isConeCompact_iff_isSeqConeCompact_properCone {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (C : ProperCone ℝ X) {A : Set X} (hsep : TopologicalSpace.IsSeparable A) :
    IsConeCompact (C : Set X) A ↔ IsSeqConeCompact (C : Set X) A :=
  isConeCompact_iff_isSeqConeCompact_of_isSeparable
    (zero_mem C) (fun _ _ hx hy ↦ add_mem hx hy) hsep

/-- In a separable real seminormed space, sequential cone compactness implies cone compactness for
any `ProperCone ℝ X`. -/
theorem isConeCompact_of_isSeqConeCompact_properCone_of_separableSpace {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]
    (C : ProperCone ℝ X) {A : Set X} (hA : IsSeqConeCompact (C : Set X) A) :
    IsConeCompact (C : Set X) A :=
  isConeCompact_of_isSeqConeCompact_properCone C hA (.of_separableSpace A)

/-- In a separable real seminormed space, cone compactness and sequential cone compactness are
equivalent for any `ProperCone ℝ X`. -/
theorem isConeCompact_iff_isSeqConeCompact_properCone_of_separableSpace {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]
    (C : ProperCone ℝ X) {A : Set X} :
    IsConeCompact (C : Set X) A ↔ IsSeqConeCompact (C : Set X) A :=
  isConeCompact_iff_isSeqConeCompact_properCone C (.of_separableSpace A)

/-! ### Real-Line Benchmarks and Hypothesis-Sharpness Witnesses -/

/-- The nonnegative half-line $[0, \infty) \subseteq \mathbb{R}$ is stationarily cone-compact with
respect to $[0, \infty)$. -/
theorem isStationaryConeCompact_Ici_zero_real :
    IsStationaryConeCompact (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  fun a ha ↦ ⟨a, ha, 0, le_rfl, fun n ↦ sub_self (a n)⟩

/-- The nonnegative half-line $[0, \infty) \subseteq \mathbb{R}$ is sequentially cone-compact with
respect to $[0, \infty)$. -/
theorem isSeqConeCompact_Ici_zero_real :
    IsSeqConeCompact (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  isStationaryConeCompact_Ici_zero_real.isSeqConeCompact

/-- The unbounded half-line $[0, \infty) \subseteq \mathbb{R}$ is cone-compact with respect to
$[0, \infty)$. -/
theorem isConeCompact_Ici_zero_real :
    IsConeCompact (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) := by
  intro 𝒰 _ hcov
  have h0 := hcov (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  rw [Set.mem_iUnion₂] at h0
  obtain ⟨U, hU, u, hu, c, hc, huc⟩ := h0
  have hu_nonpos : u ≤ 0 := by
    have hc0 : 0 ≤ c := hc
    linarith
  refine ⟨{U}, by simpa using hU, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := hy
  rw [Set.mem_iUnion₂]
  exact ⟨U, Finset.mem_singleton_self U, u, hu, y - u, by change 0 ≤ y - u; linarith,
    add_sub_cancel u y⟩

/-- The half-line $[0, \infty) \subseteq \mathbb{R}$ is not topologically compact, separating
`IsConeCompact` from `IsCompact` on a closed salient proper cone. -/
theorem not_isCompact_Ici_zero_real : ¬ IsCompact (Set.Ici (0 : ℝ)) := by
  intro hcomp
  have hcc : IsConeCompact {(0 : ℝ)} (Set.Ici (0 : ℝ)) :=
    isConeCompact_zero_iff_isCompact.mpr hcomp
  have hbdd : BddBelow ((-AddMonoidHom.id ℝ) '' Set.Ici (0 : ℝ)) :=
    hcc.bddBelow_image (Set.mem_singleton 0) (-AddMonoidHom.id ℝ) continuous_neg fun c hc ↦ by
      rw [Set.mem_singleton_iff.mp hc]
      simp
  obtain ⟨m, hm⟩ := hbdd
  have hx : max (-m) 0 + 1 ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ max (-m) 0 + 1
    linarith [le_max_right (-m) 0]
  have hle : m ≤ -(max (-m) 0 + 1) := hm ⟨max (-m) 0 + 1, hx, rfl⟩
  linarith [le_max_left (-m) 0]

/-- The ambient real line $\mathbb{R}$ is not sequentially $[0, \infty)$-cone-compact. -/
theorem not_isSeqConeCompact_Ici_zero_univ_real :
    ¬ IsSeqConeCompact (Set.Ici (0 : ℝ)) (Set.univ : Set ℝ) := by
  intro hseq
  obtain ⟨m, hm⟩ :=
    hseq.bddBelow_image (AddMonoidHom.id ℝ) continuous_id fun _ hc ↦ hc
  have hle : m ≤ m - 1 := hm ⟨m - 1, trivial, rfl⟩
  linarith

/-- The ambient real line $\mathbb{R}$ is not $[0, \infty)$-cone-compact. -/
theorem not_isConeCompact_Ici_zero_univ_real :
    ¬ IsConeCompact (Set.Ici (0 : ℝ)) (Set.univ : Set ℝ) :=
  fun h ↦ not_isSeqConeCompact_Ici_zero_univ_real
    (h.isSeqConeCompact (le_rfl : (0 : ℝ) ∈ Set.Ici 0))

/-- Sharpness of the hypothesis $0 \in C$: for $C = [1, \infty) \subseteq \mathbb{R}$ and
$A = \{0\}$, the singleton $\{0\}$ is $C$-cone-compact, yet $\{0\}$ is not sequentially
$C$-cone-compact. -/
theorem isConeCompact_singleton_not_isSeqConeCompact_Ici_one :
    IsConeCompact (Set.Ici (1 : ℝ)) {(0 : ℝ)} ∧
      ¬ IsSeqConeCompact (Set.Ici (1 : ℝ)) {(0 : ℝ)} := by
  refine ⟨isConeCompact_singleton (Set.Ici (1 : ℝ)) 0, fun hseq ↦ ?_⟩
  obtain ⟨c, hc, x, hx, φ, _, hlim⟩ := hseq (fun _ ↦ 0) (fun _ ↦ Set.mem_singleton 0)
  rw [Set.mem_singleton_iff.mp hx] at hlim
  have hev : ∀ᶠ k in atTop, (-1 / 2 : ℝ) < 0 - c (φ k) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  have hc1 : 1 ≤ c (φ k) := hc (φ k)
  linarith

end PaperLib.ConeCompactness
