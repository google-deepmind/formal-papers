module

public import PaperLib.Topology.Coarse.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

import Mathlib.Topology.UrysohnsLemma

/-!
# Controlled Variation at Infinity, Higson Functions, Proper Coarse Spaces, and $C_0^{\mathcal{E}}$

This module develops the functional-analytic foundations of Higson compactifications and coronas
for topological coarse spaces (`CoarseSpace X` equipped with `TopologicalSpace X`):

1. **Controlled variation at infinity, Higson functions, and proper coarse spaces**:
   - `CoarseSpace.HasVanishingVariation` characterizes maps `f : X → M` into a pseudometric space
     whose oscillation on controlled entourages vanishes outside finitely coarsely bounded sets,
     with characterizations via `CoarseSpace.cobounded`, disjunctive complements (`x ∉ B ∨ y ∉ B`),
     and conjunctive complements (`x ∉ B ∧ y ∉ B`, thickening $B$ to $B \cup E[B] \cup E^{-1}[B]$).
   - `CoarseSpace.IsHigsonFunction` specializes controlled variation at infinity to `f : X →ᵇ 𝕜`,
     `CoarseSpace.VanishesAtCoarseInfinity` defines bounded continuous functions tending to `0`
     along `CoarseSpace.cobounded X`, and `CoarseSpace.IsProperCoarseSpace` formalizes proper
     topological coarse spaces in the sense of Roe (`toBornology X = Bornology.inCompact X` plus an
     open controlled neighborhood of `SetRel.id`), with instances for `ProperSpace` metric coarse
     structures (`ℝ`, `ℤ`).

2. **Norm-closed Higson $C^*$-subalgebra $C_h(X, \mathbb{K})$ and ideal $C_0^{\mathcal{E}}$**:
   - Algebraic closure (`zero`, `one`, `const`, `add`, `neg`, `sub`, `smul`, `mul`, `star`) and
     supremum-norm closure (`CoarseSpace.isClosed_setOf_isHigsonFunction`) bundle Higson functions
     into `CoarseSpace.higsonSubalgebra` and `CoarseSpace.higsonStarSubalgebra` (automatically a
     `CommCStarAlgebra`).
   - `CoarseSpace.coarseVanishingIdeal` bundles `CoarseSpace.VanishesAtCoarseInfinity` into a
     norm-closed $*$-invariant ideal of `X →ᵇ 𝕜` contained in `CoarseSpace.higsonSubalgebra X 𝕜`,
     inducing restricted ideals `CoarseSpace.higsonVanishingIdeal` and
     `CoarseSpace.higsonStarVanishingIdeal`.

3. **Compactly supported Urysohn bridges and directional Higson witnesses on $\mathbb{R}$**:
   - On proper coarse spaces, compactly supported continuous functions lift to `X →ᵇ R` elements
     vanishing at coarse infinity (`CoarseSpace.vanishesAtCoarseInfinity_ofCompactSupport`),
     yielding real and complex Urysohn bump functions separating compact sets from open supersets
     on locally compact Hausdorff proper coarse spaces.
   - On `ℝ` (`CoarseSpace.ofPseudoMetricSpace ℝ`), `CoarseSpace.realSignedRatio`
     ($\sigma(x) = x / (1 + |x|)$) and `CoarseSpace.realSignedRatioComplex` are Higson functions
     with limits $\pm 1$ at $\pm\infty$, hence lie outside
     $C_0^{\mathcal{E}}(\mathbb{R}, \mathbb{K}) \oplus \mathbb{K} \cdot 1$, whereas
     `CoarseSpace.boundedSin` fails the Higson condition.

## Main declarations

- `CoarseSpace.HasVanishingVariation`, `CoarseSpace.IsHigsonFunction`,
  `CoarseSpace.VanishesAtCoarseInfinity`, `CoarseSpace.IsProperCoarseSpace`.
- `CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace`, `CoarseSpace.isProperCoarseSpace_real`,
  `CoarseSpace.isProperCoarseSpace_int`.
- `CoarseSpace.higsonSubalgebra`, `CoarseSpace.higsonStarSubalgebra`,
  `CoarseSpace.coarseVanishingIdeal`, `CoarseSpace.higsonVanishingIdeal`,
  `CoarseSpace.higsonStarVanishingIdeal`.
- `CoarseSpace.exists_vanishesAtCoarseInfinity_one_zero_real`,
  `CoarseSpace.exists_vanishesAtCoarseInfinity_one_zero_complex`.
- `CoarseSpace.realSignedRatio`, `CoarseSpace.realSignedRatioComplex`,
  `CoarseSpace.isHigsonFunction_realSignedRatio`,
  `CoarseSpace.not_exists_vanishesAtCoarseInfinity_add_const_realSignedRatio`,
  `CoarseSpace.boundedSin`, `CoarseSpace.not_isHigsonFunction_sin`.
-/

@[expose] public noncomputable section

open Set Filter BoundedContinuousFunction
open scoped SetRel NNReal Topology BoundedContinuousFunction

namespace CoarseSpace

/-! ### Controlled variation at infinity, Higson functions, and proper topological coarse spaces -/

section VariationAndProperness

/-- A map `f : X → M` from a coarse space into a pseudometric space has **vanishing coarse
variation at infinity** (satisfies the **Higson condition**) if for every controlled relation `E`
and every `ε > 0`, there exists a finitely coarsely bounded set `K ⊆ X` outside `K ×ˢ K` of which
`dist (f x) (f y) < ε` whenever `(x, y) ∈ E`. -/
def HasVanishingVariation {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M] (f : X → M) : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → ∀ ε > 0, ∃ K : Set X, IsBounded K ∧
    ∀ ⦃x y : X⦄, (x, y) ∈ E → (x, y) ∉ K ×ˢ K → dist (f x) (f y) < ε

theorem hasVanishingVariation_def {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M] (f : X → M) :
    HasVanishingVariation f ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∀ ε > 0, ∃ K : Set X, IsBounded K ∧
        ∀ ⦃x y : X⦄, (x, y) ∈ E → (x, y) ∉ K ×ˢ K → dist (f x) (f y) < ε := Iff.rfl

/-- Reformulation of `CoarseSpace.HasVanishingVariation` via `CoarseSpace.cobounded X`. -/
theorem hasVanishingVariation_iff_cobounded {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M]
    {f : X → M} :
    HasVanishingVariation f ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∀ ε > 0, ∃ s ∈ cobounded X,
        ∀ ⦃x y : X⦄, (x, y) ∈ E → (x ∈ s ∨ y ∈ s) → dist (f x) (f y) < ε := by
  refine ⟨fun hf E hE ε hε ↦ ?_, fun hf E hE ε hε ↦ ?_⟩
  · obtain ⟨K, hK, h⟩ := hf hE ε hε
    refine ⟨Kᶜ, ?_, fun x y hxy hor ↦
      h hxy fun ⟨hxK, hyK⟩ ↦ hor.elim (fun hx ↦ hx hxK) (fun hy ↦ hy hyK)⟩
    rw [mem_cobounded_iff, compl_compl]; exact hK
  · obtain ⟨s, hs, h⟩ := hf hE ε hε
    refine ⟨sᶜ, mem_cobounded_iff.mp hs, fun x y hxy hnot ↦ h hxy ?_⟩
    by_contra! hmem; exact hnot ⟨hmem.1, hmem.2⟩

/-- Disjunctive complement characterization of `CoarseSpace.HasVanishingVariation`:
`(x, y) ∉ B ×ˢ B` is equivalent to `x ∉ B ∨ y ∉ B`. -/
theorem hasVanishingVariation_iff_notMem_or {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M]
    {f : X → M} :
    HasVanishingVariation f ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∀ ε > 0, ∃ B : Set X, IsBounded B ∧
        ∀ ⦃x y : X⦄, (x, y) ∈ E → (x ∉ B ∨ y ∉ B) → dist (f x) (f y) < ε := by
  refine ⟨fun hf E hE ε hε ↦ ?_, fun hf E hE ε hε ↦ ?_⟩
  · obtain ⟨B, hB, h⟩ := hf hE ε hε
    exact ⟨B, hB, fun x y hxy hor ↦
      h hxy fun ⟨hxB, hyB⟩ ↦ hor.elim (fun hx ↦ hx hxB) (fun hy ↦ hy hyB)⟩
  · obtain ⟨B, hB, h⟩ := hf hE ε hε
    refine ⟨B, hB, fun x y hxy hnot ↦ h hxy ?_⟩
    by_contra! hboth; exact hnot ⟨hboth.1, hboth.2⟩

/-- Conjunctive complement characterization of `CoarseSpace.HasVanishingVariation`: requiring
`dist (f x) (f y) < ε` only when both `x ∉ B` and `y ∉ B` is equivalent via thickening `B` to
$K := B \cup E[B] \cup E^{-1}[B]$. -/
theorem hasVanishingVariation_iff_notMem_and {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M]
    {f : X → M} :
    HasVanishingVariation f ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∀ ε > 0, ∃ B : Set X, IsBounded B ∧
        ∀ ⦃x y : X⦄, (x, y) ∈ E → x ∉ B ∧ y ∉ B → dist (f x) (f y) < ε := by
  refine ⟨fun hf E hE ε hε ↦ ?_, fun hf E hE ε hε ↦ ?_⟩
  · obtain ⟨K, hK, h⟩ := hf hE ε hε
    exact ⟨K, hK, fun x y hxy ⟨hx, _⟩ ↦ h hxy fun hprod ↦ hx hprod.1⟩
  · obtain ⟨B, hB, h⟩ := hf hE ε hε
    refine ⟨(B ∪ E.image B) ∪ E.inv.image B,
      (hB.union (hB.image_isControlled hE)).union (hB.image_isControlled hE.inv),
      fun x y hxy hnot ↦ h hxy
        ⟨fun hxB ↦ hnot ⟨Or.inl (Or.inl hxB), Or.inl (Or.inr ⟨x, hxB, hxy⟩)⟩,
          fun hyB ↦ hnot ⟨Or.inr ⟨y, hyB, hxy⟩, Or.inl (Or.inl hyB)⟩⟩⟩

/-- Constant maps have vanishing coarse variation at infinity. -/
@[simp] theorem hasVanishingVariation_const {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M]
    (c : M) : HasVanishingVariation (Function.const X c) :=
  fun _ _ ε hε ↦ ⟨∅, isBounded_empty, fun _ _ _ _ ↦ by simpa using hε⟩

@[simp] theorem hasVanishingVariation_fun_const {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M]
    (c : M) : HasVanishingVariation (fun _ : X ↦ c) :=
  hasVanishingVariation_const c

@[simp] theorem hasVanishingVariation_zero {X E : Type*} [CoarseSpace X]
    [SeminormedAddCommGroup E] : HasVanishingVariation (0 : X → E) :=
  hasVanishingVariation_const 0

@[simp] theorem hasVanishingVariation_one {X R : Type*} [CoarseSpace X]
    [PseudoMetricSpace R] [One R] : HasVanishingVariation (1 : X → R) :=
  hasVanishingVariation_const 1

/-- Postcomposition with a Lipschitz map preserves vanishing coarse variation at infinity. -/
theorem _root_.LipschitzWith.hasVanishingVariation_comp {X M N : Type*} [CoarseSpace X]
    [PseudoMetricSpace M] [PseudoMetricSpace N] {C : ℝ≥0} {g : M → N} (hg : LipschitzWith C g)
    {f : X → M} (hf : HasVanishingVariation f) : HasVanishingVariation (g ∘ f) := by
  intro E hE ε hε
  rcases eq_or_lt_of_le C.coe_nonneg with hC0 | hCpos
  · refine ⟨∅, isBounded_empty, fun x y _ _ ↦ ?_⟩
    calc dist (g (f x)) (g (f y)) ≤ C * dist (f x) (f y) := hg.dist_le_mul (f x) (f y)
      _ = 0 := by rw [← hC0, zero_mul]
      _ < ε := hε
  · obtain ⟨K, hK, h⟩ := hf hE (ε / C) (div_pos hε hCpos)
    refine ⟨K, hK, fun x y hxy hnot ↦ ?_⟩
    calc dist (g (f x)) (g (f y)) ≤ C * dist (f x) (f y) := hg.dist_le_mul (f x) (f y)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (h hxy hnot) hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

/-- On the discrete coarse structure `⊥`, every map has vanishing coarse variation at infinity. -/
theorem hasVanishingVariation_bot {X M : Type*} [PseudoMetricSpace M] (f : X → M) :
    @HasVanishingVariation X M ⊥ _ f := by
  intro E hE ε hε; refine ⟨∅, @isBounded_empty X ⊥, fun x y hxy _ ↦ ?_⟩
  rw [SetRel.mem_id.mp (isControlled_bot_iff.mp hE hxy), dist_self]; exact hε

/-- On a coarse space where `Set.univ` is bounded, every map has vanishing variation at infinity. -/
theorem hasVanishingVariation_of_isBounded_univ {X M : Type*} [CoarseSpace X] [PseudoMetricSpace M]
    (huniv : IsBounded (Set.univ : Set X)) (f : X → M) : HasVanishingVariation f :=
  fun _ _ _ _ ↦ ⟨Set.univ, huniv, fun _ _ _ hnot ↦ False.elim (hnot ⟨mem_univ _, mem_univ _⟩)⟩

/-- A bounded continuous function `f : X →ᵇ 𝕜` is a **Higson function** if its underlying map has
vanishing coarse variation at infinity. -/
def IsHigsonFunction {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X] [PseudoMetricSpace 𝕜]
    (f : X →ᵇ 𝕜) : Prop := HasVanishingVariation (f : X → 𝕜)

theorem isHigsonFunction_def {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [PseudoMetricSpace 𝕜] (f : X →ᵇ 𝕜) :
    IsHigsonFunction f ↔ HasVanishingVariation (f : X → 𝕜) := Iff.rfl

@[simp, grind =] theorem isHigsonFunction_iff {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [PseudoMetricSpace 𝕜] {f : X →ᵇ 𝕜} :
    IsHigsonFunction f ↔ HasVanishingVariation (f : X → 𝕜) := Iff.rfl

/-- A bounded continuous function `f : X →ᵇ 𝕜` **vanishes at coarse infinity** (lies in
$C_0^{\mathcal{E}}(X, \mathbb{K})$) if `f` tends to `0` along `CoarseSpace.cobounded X`. -/
def VanishesAtCoarseInfinity {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup 𝕜] (f : X →ᵇ 𝕜) : Prop := Tendsto (f : X → 𝕜) (cobounded X) (𝓝 0)

theorem vanishesAtCoarseInfinity_def {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup 𝕜] (f : X →ᵇ 𝕜) :
    VanishesAtCoarseInfinity f ↔ Tendsto (f : X → 𝕜) (cobounded X) (𝓝 0) := Iff.rfl

/-- Explicit `ε`-`K` characterization of `CoarseSpace.VanishesAtCoarseInfinity`: for every `ε > 0`,
there exists a finitely coarsely bounded set `K ⊆ X` with `‖f x‖ < ε` for all `x ∉ K`. -/
theorem vanishesAtCoarseInfinity_iff_forall_pos {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup 𝕜] {f : X →ᵇ 𝕜} :
    VanishesAtCoarseInfinity f ↔
      ∀ ε > 0, ∃ K : Set X, IsBounded K ∧ ∀ x ∉ K, ‖f x‖ < ε := by
  rw [VanishesAtCoarseInfinity, Metric.tendsto_nhds]
  simp_rw [dist_zero_right, Filter.Eventually, mem_cobounded_iff]
  refine ⟨fun h ε hε ↦ ⟨{x | ‖f x‖ < ε}ᶜ, h ε hε, fun x hx ↦ not_not.mp hx⟩, fun h ε hε ↦ ?_⟩
  obtain ⟨K, hK, hKε⟩ := h ε hε
  exact hK.mono fun x hx ↦ not_imp_comm.mp (hKε x) hx

/-- A topological coarse space `X` is **proper** (in the sense of Roe) if there exists an open
controlled neighborhood `U₀` of `SetRel.id` in `X × X` and `CoarseSpace.toBornology X` coincides
with `Bornology.inCompact X`. -/
class IsProperCoarseSpace (X : Type*) [TopologicalSpace X] [CoarseSpace X] : Prop where
  /-- Existence of an open controlled neighborhood of `SetRel.id` in `X × X`. -/
  exists_isOpen_id_subset : ∃ U₀ : SetRel X X, IsOpen U₀ ∧ SetRel.id ⊆ U₀ ∧ IsControlled U₀
  /-- The coarse covering bornology equals the compact-inclusion bornology `Bornology.inCompact X`.
-/
  toBornology_eq_inCompact : toBornology X = Bornology.inCompact X

/-- In a proper coarse space, a set is finitely coarsely bounded iff it is contained in a compact
set. -/
theorem IsProperCoarseSpace.isBounded_iff_subset_isCompact {X : Type*} [TopologicalSpace X]
    [CoarseSpace X] [IsProperCoarseSpace X] {B : Set X} :
    IsBounded B ↔ ∃ K : Set X, IsCompact K ∧ B ⊆ K := by
  rw [← isBounded_toBornology_iff, IsProperCoarseSpace.toBornology_eq_inCompact,
    Bornology.inCompact.isBounded_iff]

/-- In a proper coarse space, the coarse cobounded filter equals `Filter.cocompact X`. -/
theorem IsProperCoarseSpace.cobounded_eq_cocompact (X : Type*) [TopologicalSpace X]
    [CoarseSpace X] [IsProperCoarseSpace X] : cobounded X = Filter.cocompact X := by
  rw [cobounded_def, IsProperCoarseSpace.toBornology_eq_inCompact]; rfl

/-- Every compact subset of a proper coarse space is finitely coarsely bounded. -/
theorem _root_.IsCompact.isCoarseBounded {X : Type*} [TopologicalSpace X] [CoarseSpace X]
    [IsProperCoarseSpace X] {K : Set X} (hK : IsCompact K) : IsBounded K :=
  IsProperCoarseSpace.isBounded_iff_subset_isCompact.mpr ⟨K, hK, Subset.rfl⟩

/-- Every proper pseudometric space (`ProperSpace X`) equipped with
`CoarseSpace.ofPseudoMetricSpace X` is a proper topological coarse space. -/
theorem isProperCoarseSpace_ofPseudoMetricSpace (X : Type*) [PseudoMetricSpace X] [ProperSpace X] :
    @IsProperCoarseSpace X _ (ofPseudoMetricSpace X) := by
  refine @IsProperCoarseSpace.mk X _ (ofPseudoMetricSpace X) ?_ ?_
  · refine ⟨{p : X × X | dist p.1 p.2 < 1}, isOpen_lt continuous_dist continuous_const,
      fun p hp ↦ ?_, ⟨1, zero_le_one, fun p hp ↦ le_of_lt hp⟩⟩
    change dist p.1 p.2 < 1; rw [SetRel.mem_id.mp hp, dist_self]; exact zero_lt_one
  · rw [toBornology_ofPseudoMetricSpace_eq]
    exact Bornology.ext_iff.mpr Metric.cobounded_eq_cocompact

/-- `ℝ` with Euclidean topology and `ofPseudoMetricSpace ℝ` is a proper coarse space. -/
theorem isProperCoarseSpace_real : @IsProperCoarseSpace ℝ _ (ofPseudoMetricSpace ℝ) :=
  isProperCoarseSpace_ofPseudoMetricSpace ℝ

/-- `ℤ` with discrete topology and `ofPseudoMetricSpace ℤ` is a proper coarse space. -/
theorem isProperCoarseSpace_int : @IsProperCoarseSpace ℤ _ (ofPseudoMetricSpace ℤ) :=
  isProperCoarseSpace_ofPseudoMetricSpace ℤ

end VariationAndProperness

/-! ### Norm-closed Higson $C^*$-subalgebra $C_h(X, \mathbb{K})$ and ideal $C_0^{\mathcal{E}}$ -/

section HigsonAlgebraAndIdeal

/-- Constant bounded continuous functions are Higson functions. -/
theorem isHigsonFunction_const {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [PseudoMetricSpace 𝕜] (c : 𝕜) : IsHigsonFunction (const X c) :=
  hasVanishingVariation_const c

/-- The zero bounded continuous function is a Higson function. -/
theorem IsHigsonFunction.zero {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] : IsHigsonFunction (0 : X →ᵇ E) :=
  isHigsonFunction_const 0

/-- The unit bounded continuous function `1` is a Higson function. -/
theorem IsHigsonFunction.one {X R : Type*} [TopologicalSpace X] [CoarseSpace X]
    [PseudoMetricSpace R] [One R] : IsHigsonFunction (1 : X →ᵇ R) :=
  isHigsonFunction_const 1

/-- Higson functions are closed under pointwise addition. -/
theorem IsHigsonFunction.add {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] {f g : X →ᵇ E} (hf : IsHigsonFunction f)
    (hg : IsHigsonFunction g) : IsHigsonFunction (f + g) := by
  intro E₀ hE₀ ε hε
  obtain ⟨Kf, hKf, hfK⟩ := hf hE₀ (ε / 2) (half_pos hε)
  obtain ⟨Kg, hKg, hgK⟩ := hg hE₀ (ε / 2) (half_pos hε)
  refine ⟨Kf ∪ Kg, hKf.union hKg, fun x y hxy hnot ↦ ?_⟩
  have hnot_f : (x, y) ∉ Kf ×ˢ Kf :=
    fun ⟨hx, hy⟩ ↦ hnot ⟨subset_union_left hx, subset_union_left hy⟩
  have hnot_g : (x, y) ∉ Kg ×ˢ Kg :=
    fun ⟨hx, hy⟩ ↦ hnot ⟨subset_union_right hx, subset_union_right hy⟩
  rw [add_apply, add_apply]
  calc dist (f x + g x) (f y + g y)
      ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hfK hxy hnot_f) (hgK hxy hnot_g)
    _ = ε := add_halves ε

/-- Higson functions are closed under pointwise negation. -/
theorem IsHigsonFunction.neg {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] {f : X →ᵇ E} (hf : IsHigsonFunction f) : IsHigsonFunction (-f) := by
  intro E₀ hE₀ ε hε; obtain ⟨K, hK, hfK⟩ := hf hE₀ ε hε
  refine ⟨K, hK, fun x y hxy hnot ↦ ?_⟩
  rw [neg_apply, neg_apply, dist_neg_neg]; exact hfK hxy hnot

/-- Higson functions are closed under pointwise subtraction. -/
theorem IsHigsonFunction.sub {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] {f g : X →ᵇ E} (hf : IsHigsonFunction f)
    (hg : IsHigsonFunction g) : IsHigsonFunction (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Higson functions are closed under scalar multiplication. -/
theorem IsHigsonFunction.smul {X 𝕜 E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : X →ᵇ E} (hf : IsHigsonFunction f) : IsHigsonFunction (c • f) := by
  intro E₀ hE₀ ε hε
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
  · refine ⟨∅, isBounded_empty, fun x y _ _ ↦ ?_⟩
    have hc : c = 0 := norm_eq_zero.mp hc0.symm; simp [hc, hε]
  · obtain ⟨K, hK, hfK⟩ := hf hE₀ (ε / ‖c‖) (div_pos hε hcpos)
    refine ⟨K, hK, fun x y hxy hnot ↦ ?_⟩
    rw [smul_apply, smul_apply, dist_smul₀]
    calc ‖c‖ * dist (f x) (f y) < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left (hfK hxy hnot) hcpos
      _ = ε := mul_div_cancel₀ ε hcpos.ne'

/-- Higson functions into a seminormed ring are closed under pointwise multiplication. -/
theorem IsHigsonFunction.mul {X R : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NonUnitalSeminormedRing R] {f g : X →ᵇ R} (hf : IsHigsonFunction f)
    (hg : IsHigsonFunction g) : IsHigsonFunction (f * g) := by
  intro E hE ε hε
  let M : ℝ := ‖f‖ + ‖g‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨Kf, hKf, hfK⟩ := hf hE (ε / (2 * M)) (by positivity)
  obtain ⟨Kg, hKg, hgK⟩ := hg hE (ε / (2 * M)) (by positivity)
  refine ⟨Kf ∪ Kg, hKf.union hKg, fun x y hxy hnot ↦ ?_⟩
  have hnot_f : (x, y) ∉ Kf ×ˢ Kf :=
    fun ⟨hx, hy⟩ ↦ hnot ⟨subset_union_left hx, subset_union_left hy⟩
  have hnot_g : (x, y) ∉ Kg ×ˢ Kg :=
    fun ⟨hx, hy⟩ ↦ hnot ⟨subset_union_right hx, subset_union_right hy⟩
  have hdf : ‖f x - f y‖ < ε / (2 * M) := by simpa only [dist_eq_norm] using hfK hxy hnot_f
  have hdg : ‖g x - g y‖ < ε / (2 * M) := by simpa only [dist_eq_norm] using hgK hxy hnot_g
  have hfx_le : ‖f x‖ ≤ M := (f.norm_coe_le_norm x).trans (by linarith [norm_nonneg g])
  have hgy_le : ‖g y‖ ≤ M := (g.norm_coe_le_norm y).trans (by linarith [norm_nonneg f])
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]
  rw [mul_apply, mul_apply, dist_eq_norm, hsplit]
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖
      ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ M * ‖g x - g y‖ + ‖f x - f y‖ * M :=
        add_le_add (mul_le_mul_of_nonneg_right hfx_le (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hgy_le (norm_nonneg _))
    _ < M * (ε / (2 * M)) + (ε / (2 * M)) * M :=
        add_lt_add (mul_lt_mul_of_pos_left hdg hMpos) (mul_lt_mul_of_pos_right hdf hMpos)
    _ = ε := by have hMne : M ≠ 0 := hMpos.ne'; field_simp; ring

/-- Higson functions into a normed $*$-group are closed under pointwise `star`. -/
theorem IsHigsonFunction.star {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E] {f : X →ᵇ E}
    (hf : IsHigsonFunction f) : IsHigsonFunction (star f) := by
  intro E₀ hE₀ ε hε; obtain ⟨K, hK, hfK⟩ := hf hE₀ ε hε
  refine ⟨K, hK, fun x y hxy hnot ↦ ?_⟩
  rw [star_apply, star_apply, dist_eq_norm, ← star_sub, norm_star, ← dist_eq_norm]
  exact hfK hxy hnot

/-- Postcomposition of a Higson function with a Lipschitz map via `BoundedContinuousFunction.comp`
remains a Higson function. -/
theorem IsHigsonFunction.comp {X M N : Type*} [TopologicalSpace X] [CoarseSpace X]
    [PseudoMetricSpace M] [PseudoMetricSpace N] {C : ℝ≥0} {g : M → N} (hg : LipschitzWith C g)
    {f : X →ᵇ M} (hf : IsHigsonFunction f) : IsHigsonFunction (f.comp g hg) :=
  hg.hasVanishingVariation_comp hf

/-- The set of Higson functions `{f : X →ᵇ 𝕜 | IsHigsonFunction f}` is closed in the supremum norm
topology on `X →ᵇ 𝕜`. -/
theorem isClosed_setOf_isHigsonFunction {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [PseudoMetricSpace 𝕜] : IsClosed {f : X →ᵇ 𝕜 | IsHigsonFunction f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf E hE ε hε
  obtain ⟨g, hgH, hgdist⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  obtain ⟨K, hK, hgK⟩ := hgH hE (ε / 3) (by positivity)
  refine ⟨K, hK, fun x y hxy hnot ↦ ?_⟩
  have hfx : dist (f x) (g x) < ε / 3 := (dist_coe_le_dist x).trans_lt hgdist
  have hgy : dist (g y) (f y) < ε / 3 := by
    rw [dist_comm]; exact (dist_coe_le_dist y).trans_lt hgdist
  calc dist (f x) (f y)
      ≤ dist (f x) (g x) + dist (g x) (g y) + dist (g y) (f y) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hfx (hgK hxy hnot)) hgy
    _ = ε := by ring

/-- The **Higson subalgebra** $C_h(X, \mathbb{K})$ of bounded continuous functions on `X` with
vanishing coarse variation at infinity. -/
def higsonSubalgebra (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X] [NormedField 𝕜] :
    Subalgebra 𝕜 (X →ᵇ 𝕜) where
  carrier := {f | IsHigsonFunction f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := IsHigsonFunction.one
  add_mem' hf hg := hf.add hg
  zero_mem' := IsHigsonFunction.zero
  algebraMap_mem' c := isHigsonFunction_const ((algebraMap 𝕜 𝕜) c)

theorem higsonSubalgebra_def (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X] [NormedField 𝕜] :
    (higsonSubalgebra X 𝕜 : Set (X →ᵇ 𝕜)) = {f | IsHigsonFunction f} := rfl

@[simp, grind =] theorem mem_higsonSubalgebra_iff {X 𝕜 : Type*} [TopologicalSpace X]
    [CoarseSpace X] [NormedField 𝕜] {f : X →ᵇ 𝕜} :
    f ∈ higsonSubalgebra X 𝕜 ↔ IsHigsonFunction f := Iff.rfl

/-- `CoarseSpace.higsonSubalgebra X 𝕜` is norm-closed in `X →ᵇ 𝕜`. -/
instance isClosed_higsonSubalgebra (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] : IsClosed (higsonSubalgebra X 𝕜 : Set (X →ᵇ 𝕜)) :=
  isClosed_setOf_isHigsonFunction

/-- The **Higson $*$-subalgebra** $C_h(X, \mathbb{C})$ of complex-valued Higson functions on `X`.
Because `isClosed_higsonStarSubalgebra` is registered as an instance, `higsonStarSubalgebra X`
automatically inherits a `CommCStarAlgebra` instance via `StarSubalgebra.commCStarAlgebra`. -/
def higsonStarSubalgebra (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    StarSubalgebra ℂ (X →ᵇ ℂ) where
  __ := higsonSubalgebra X ℂ
  star_mem' hf := hf.star

theorem higsonStarSubalgebra_def (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    (higsonStarSubalgebra X : Set (X →ᵇ ℂ)) = {f | IsHigsonFunction f} := rfl

@[simp, grind =] theorem mem_higsonStarSubalgebra_iff {X : Type*} [TopologicalSpace X]
    [CoarseSpace X] {f : X →ᵇ ℂ} :
    f ∈ higsonStarSubalgebra X ↔ IsHigsonFunction f := Iff.rfl

@[simp] theorem higsonStarSubalgebra_toSubalgebra (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    (higsonStarSubalgebra X).toSubalgebra = higsonSubalgebra X ℂ := rfl

/-- `CoarseSpace.higsonStarSubalgebra X` is norm-closed in `X →ᵇ ℂ`, making
`higsonStarSubalgebra X` a commutative unital $C^*$-algebra (`CommCStarAlgebra`). -/
instance isClosed_higsonStarSubalgebra (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    IsClosed (higsonStarSubalgebra X : Set (X →ᵇ ℂ)) :=
  isClosed_setOf_isHigsonFunction

/-- Every bounded continuous function vanishing at coarse infinity is a Higson function
($C_0^{\mathcal{E}}(X, \mathbb{K}) \subseteq C_h(X, \mathbb{K})$). -/
theorem VanishesAtCoarseInfinity.isHigsonFunction {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] {f : X →ᵇ E} (hf : VanishesAtCoarseInfinity f) :
    IsHigsonFunction f := by
  intro E₀ hE₀ ε hε
  obtain ⟨B, hB, hBε⟩ := vanishesAtCoarseInfinity_iff_forall_pos.mp hf (ε / 2) (half_pos hε)
  refine ⟨(B ∪ E₀.image B) ∪ E₀.inv.image B,
    (hB.union (hB.image_isControlled hE₀)).union (hB.image_isControlled hE₀.inv),
    fun x y hxy hnot ↦ ?_⟩
  have hxB : x ∉ B := fun hx ↦ hnot ⟨Or.inl (Or.inl hx), Or.inl (Or.inr ⟨x, hx, hxy⟩)⟩
  have hyB : y ∉ B := fun hy ↦ hnot ⟨Or.inr ⟨y, hy, hxy⟩, Or.inl (Or.inl hy)⟩
  calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm (f x) (f y)
    _ < ε / 2 + ε / 2 := add_lt_add (hBε x hxB) (hBε y hyB)
    _ = ε := add_halves ε

/-- The zero bounded continuous function vanishes at coarse infinity. -/
@[simp] theorem vanishesAtCoarseInfinity_zero {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] : VanishesAtCoarseInfinity (0 : X →ᵇ E) :=
  tendsto_const_nhds

/-- Functions vanishing at coarse infinity are closed under pointwise addition. -/
theorem VanishesAtCoarseInfinity.add {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] {f g : X →ᵇ E} (hf : VanishesAtCoarseInfinity f)
    (hg : VanishesAtCoarseInfinity g) : VanishesAtCoarseInfinity (f + g) := by
  change Tendsto (fun x ↦ f x + g x) (cobounded X) (𝓝 0)
  simpa only [add_zero] using Tendsto.add hf hg

/-- Functions vanishing at coarse infinity are closed under pointwise negation. -/
theorem VanishesAtCoarseInfinity.neg {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] {f : X →ᵇ E} (hf : VanishesAtCoarseInfinity f) :
    VanishesAtCoarseInfinity (-f) := by
  change Tendsto (fun x ↦ -f x) (cobounded X) (𝓝 0)
  simpa only [neg_zero] using Tendsto.neg hf

/-- Functions vanishing at coarse infinity are closed under pointwise subtraction. -/
theorem VanishesAtCoarseInfinity.sub {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] {f g : X →ᵇ E} (hf : VanishesAtCoarseInfinity f)
    (hg : VanishesAtCoarseInfinity g) : VanishesAtCoarseInfinity (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Functions vanishing at coarse infinity are closed under scalar multiplication. -/
theorem VanishesAtCoarseInfinity.smul {X 𝕜 E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : 𝕜) {f : X →ᵇ E} (hf : VanishesAtCoarseInfinity f) : VanishesAtCoarseInfinity (c • f) := by
  change Tendsto (fun x ↦ c • f x) (cobounded X) (𝓝 0)
  simpa only [smul_zero] using hf.const_smul c

/-- Left ideal absorption: multiplying any `f : X →ᵇ R` by `g` vanishing at coarse infinity yields
a function vanishing at coarse infinity. -/
theorem VanishesAtCoarseInfinity.mul_left {X R : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NonUnitalSeminormedRing R] (f : X →ᵇ R) {g : X →ᵇ R} (hg : VanishesAtCoarseInfinity g) :
    VanishesAtCoarseInfinity (f * g) := by
  rw [vanishesAtCoarseInfinity_iff_forall_pos] at hg ⊢
  intro ε hε
  let M : ℝ := ‖f‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨K, hK, hgK⟩ := hg (ε / M) (div_pos hε hMpos)
  refine ⟨K, hK, fun x hxK ↦ ?_⟩
  have hfx : ‖f x‖ ≤ M := (f.norm_coe_le_norm x).trans (by linarith)
  rw [mul_apply]
  calc ‖f x * g x‖ ≤ ‖f x‖ * ‖g x‖ := norm_mul_le _ _
    _ ≤ M * ‖g x‖ := mul_le_mul_of_nonneg_right hfx (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hgK x hxK) hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- Right ideal absorption: multiplying `f` vanishing at coarse infinity by any `g : X →ᵇ R` yields
a function vanishing at coarse infinity. -/
theorem VanishesAtCoarseInfinity.mul_right {X R : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NonUnitalSeminormedRing R] {f : X →ᵇ R} (hf : VanishesAtCoarseInfinity f) (g : X →ᵇ R) :
    VanishesAtCoarseInfinity (f * g) := by
  rw [vanishesAtCoarseInfinity_iff_forall_pos] at hf ⊢
  intro ε hε
  let M : ℝ := ‖g‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨K, hK, hfK⟩ := hf (ε / M) (div_pos hε hMpos)
  refine ⟨K, hK, fun x hxK ↦ ?_⟩
  have hgx : ‖g x‖ ≤ M := (g.norm_coe_le_norm x).trans (by linarith)
  rw [mul_apply]
  calc ‖f x * g x‖ ≤ ‖f x‖ * ‖g x‖ := norm_mul_le _ _
    _ ≤ ‖f x‖ * M := mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right (hfK x hxK) hMpos
    _ = ε := div_mul_cancel₀ ε hMpos.ne'

/-- Functions vanishing at coarse infinity are closed under pointwise `star`. -/
theorem VanishesAtCoarseInfinity.star {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] [StarAddMonoid E] [NormedStarGroup E] {f : X →ᵇ E}
    (hf : VanishesAtCoarseInfinity f) : VanishesAtCoarseInfinity (star f) := by
  rw [vanishesAtCoarseInfinity_iff_forall_pos] at hf ⊢
  intro ε hε; obtain ⟨K, hK, hfK⟩ := hf ε hε
  exact ⟨K, hK, fun x hxK ↦ by rw [star_apply, norm_star]; exact hfK x hxK⟩

/-- The set `{f : X →ᵇ E | VanishesAtCoarseInfinity f}` is norm-closed in `X →ᵇ E`. -/
theorem isClosed_setOf_vanishesAtCoarseInfinity {X E : Type*} [TopologicalSpace X] [CoarseSpace X]
    [SeminormedAddCommGroup E] : IsClosed {f : X →ᵇ E | VanishesAtCoarseInfinity f} := by
  rw [← closure_subset_iff_isClosed]; intro f hf
  refine vanishesAtCoarseInfinity_iff_forall_pos.mpr fun ε hε ↦ ?_
  obtain ⟨g, hgV, hgdist⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨K, hK, hgK⟩ := vanishesAtCoarseInfinity_iff_forall_pos.mp hgV (ε / 2) (half_pos hε)
  refine ⟨K, hK, fun x hxK ↦ ?_⟩
  have hfg : ‖f x - g x‖ < ε / 2 := (abs_sub_coe_le_dist f g).trans_lt hgdist
  calc ‖f x‖ = ‖(f x - g x) + g x‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - g x‖ + ‖g x‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfg (hgK x hxK)
    _ = ε := add_halves ε

/-- The norm-closed ideal $C_0^{\mathcal{E}}(X, \mathbb{K})$ of bounded continuous functions on `X`
vanishing along `CoarseSpace.cobounded X`. -/
def coarseVanishingIdeal (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X] [NormedField 𝕜] :
    Ideal (X →ᵇ 𝕜) where
  carrier := {f | VanishesAtCoarseInfinity f}
  add_mem' hf hg := hf.add hg
  zero_mem' := vanishesAtCoarseInfinity_zero
  smul_mem' f _ hg := VanishesAtCoarseInfinity.mul_left f hg

theorem coarseVanishingIdeal_def (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] :
    (coarseVanishingIdeal X 𝕜 : Set (X →ᵇ 𝕜)) = {f | VanishesAtCoarseInfinity f} := rfl

@[simp, grind =] theorem mem_coarseVanishingIdeal_iff {X 𝕜 : Type*} [TopologicalSpace X]
    [CoarseSpace X] [NormedField 𝕜] {f : X →ᵇ 𝕜} :
    f ∈ coarseVanishingIdeal X 𝕜 ↔ VanishesAtCoarseInfinity f := Iff.rfl

/-- `CoarseSpace.coarseVanishingIdeal X 𝕜` is norm-closed in `X →ᵇ 𝕜`. -/
instance isClosed_coarseVanishingIdeal (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] : IsClosed (coarseVanishingIdeal X 𝕜 : Set (X →ᵇ 𝕜)) :=
  isClosed_setOf_vanishesAtCoarseInfinity

/-- `CoarseSpace.coarseVanishingIdeal X 𝕜` is invariant under `star`. -/
theorem star_mem_coarseVanishingIdeal {X 𝕜 : Type*} [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜] {f : X →ᵇ 𝕜}
    (hf : f ∈ coarseVanishingIdeal X 𝕜) : star f ∈ coarseVanishingIdeal X 𝕜 :=
  VanishesAtCoarseInfinity.star hf

/-- Every element of `CoarseSpace.coarseVanishingIdeal X 𝕜` belongs to
`CoarseSpace.higsonSubalgebra X 𝕜` ($C_0^{\mathcal{E}}(X, \mathbb{K}) \subseteq
C_h(X, \mathbb{K})$). -/
theorem coarseVanishingIdeal_subset_higsonSubalgebra (X 𝕜 : Type*) [TopologicalSpace X]
    [CoarseSpace X] [NormedField 𝕜] :
    (coarseVanishingIdeal X 𝕜 : Set (X →ᵇ 𝕜)) ⊆ (higsonSubalgebra X 𝕜 : Set (X →ᵇ 𝕜)) :=
  fun _ hf ↦ hf.isHigsonFunction

/-- The norm-closed ideal $C_0^{\mathcal{E}}(X, \mathbb{K})$ viewed inside
`CoarseSpace.higsonSubalgebra X 𝕜`, ready for forming the corona quotient algebra
$C_h(X, \mathbb{K}) / C_0^{\mathcal{E}}(X, \mathbb{K})$. -/
def higsonVanishingIdeal (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X] [NormedField 𝕜] :
    Ideal (higsonSubalgebra X 𝕜) :=
  (coarseVanishingIdeal X 𝕜).comap (higsonSubalgebra X 𝕜).val

theorem higsonVanishingIdeal_def (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] :
    higsonVanishingIdeal X 𝕜 = (coarseVanishingIdeal X 𝕜).comap (higsonSubalgebra X 𝕜).val := rfl

@[simp, grind =] theorem mem_higsonVanishingIdeal_iff {X 𝕜 : Type*} [TopologicalSpace X]
    [CoarseSpace X] [NormedField 𝕜] {f : higsonSubalgebra X 𝕜} :
    f ∈ higsonVanishingIdeal X 𝕜 ↔ VanishesAtCoarseInfinity (f : X →ᵇ 𝕜) := Iff.rfl

/-- `CoarseSpace.higsonVanishingIdeal X 𝕜` is norm-closed in `higsonSubalgebra X 𝕜`. -/
instance isClosed_higsonVanishingIdeal (X 𝕜 : Type*) [TopologicalSpace X] [CoarseSpace X]
    [NormedField 𝕜] : IsClosed (higsonVanishingIdeal X 𝕜 : Set (higsonSubalgebra X 𝕜)) :=
  (isClosed_coarseVanishingIdeal X 𝕜).preimage continuous_subtypeVal

/-- The norm-closed $*$-invariant ideal $C_0^{\mathcal{E}}(X, \mathbb{C})$ viewed inside the
commutative unital $C^*$-algebra `CoarseSpace.higsonStarSubalgebra X`. -/
def higsonStarVanishingIdeal (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    Ideal (higsonStarSubalgebra X) :=
  (coarseVanishingIdeal X ℂ).comap (higsonStarSubalgebra X).subtype

theorem higsonStarVanishingIdeal_def (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    higsonStarVanishingIdeal X =
      (coarseVanishingIdeal X ℂ).comap (higsonStarSubalgebra X).subtype := rfl

@[simp, grind =] theorem mem_higsonStarVanishingIdeal_iff {X : Type*} [TopologicalSpace X]
    [CoarseSpace X] {f : higsonStarSubalgebra X} :
    f ∈ higsonStarVanishingIdeal X ↔ VanishesAtCoarseInfinity (f : X →ᵇ ℂ) := Iff.rfl

/-- `CoarseSpace.higsonStarVanishingIdeal X` is norm-closed in `higsonStarSubalgebra X`. -/
instance isClosed_higsonStarVanishingIdeal (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    IsClosed (higsonStarVanishingIdeal X : Set (higsonStarSubalgebra X)) :=
  (isClosed_coarseVanishingIdeal X ℂ).preimage continuous_subtypeVal

/-- `CoarseSpace.higsonStarVanishingIdeal X` is closed under `star` inside
`higsonStarSubalgebra X`. -/
theorem star_mem_higsonStarVanishingIdeal {X : Type*} [TopologicalSpace X] [CoarseSpace X]
    {f : higsonStarSubalgebra X} (hf : f ∈ higsonStarVanishingIdeal X) :
    star f ∈ higsonStarVanishingIdeal X :=
  VanishesAtCoarseInfinity.star hf

end HigsonAlgebraAndIdeal

/-! ### Compactly supported Urysohn bridges and directional Higson witnesses on $\mathbb{R}$ -/

section UrysohnAndRealWitnesses

/-- In a proper coarse space, vanishing at coarse infinity is equivalent to tending to `0` along
`Filter.cocompact X`. -/
theorem IsProperCoarseSpace.vanishesAtCoarseInfinity_iff_tendsto_cocompact {X E : Type*}
    [TopologicalSpace X] [CoarseSpace X] [IsProperCoarseSpace X] [SeminormedAddCommGroup E]
    {f : X →ᵇ E} : VanishesAtCoarseInfinity f ↔ Tendsto (f : X → E) (Filter.cocompact X) (𝓝 0) := by
  rw [VanishesAtCoarseInfinity, IsProperCoarseSpace.cobounded_eq_cocompact]

/-- On a proper coarse space, any bounded continuous function with compact topological support
vanishes at coarse infinity. -/
theorem _root_.HasCompactSupport.vanishesAtCoarseInfinity {X E : Type*} [TopologicalSpace X]
    [CoarseSpace X] [IsProperCoarseSpace X] [SeminormedAddCommGroup E] {f : X →ᵇ E}
    (hf : HasCompactSupport (f : X → E)) : VanishesAtCoarseInfinity f :=
  IsProperCoarseSpace.vanishesAtCoarseInfinity_iff_tendsto_cocompact.mpr hf.is_zero_at_infty

/-- On a proper coarse space, any bounded continuous function with compact topological support is
a Higson function. -/
theorem _root_.HasCompactSupport.isHigsonFunction {X E : Type*} [TopologicalSpace X]
    [CoarseSpace X] [IsProperCoarseSpace X] [SeminormedAddCommGroup E] {f : X →ᵇ E}
    (hf : HasCompactSupport (f : X → E)) : IsHigsonFunction f :=
  hf.vanishesAtCoarseInfinity.isHigsonFunction

/-- On a proper coarse space, a continuous compactly supported function `g : X → R` into a
non-unital normed ring lifts via `ofCompactSupport` to a bounded continuous function vanishing at
coarse infinity (and hence a Higson function). -/
theorem vanishesAtCoarseInfinity_ofCompactSupport {X R : Type*} [TopologicalSpace X]
    [CoarseSpace X] [IsProperCoarseSpace X] [NonUnitalNormedRing R] {g : X → R}
    (hg₁ : Continuous g) (hg₂ : HasCompactSupport g) :
    VanishesAtCoarseInfinity (ofCompactSupport g hg₁ hg₂) :=
  HasCompactSupport.vanishesAtCoarseInfinity hg₂

/-- **Real Urysohn bump lemma for proper coarse spaces**: on a locally compact Hausdorff proper
coarse space `X`, given a compact set `K` inside an open set `U`, there exists a compactly supported
`θ : X →ᵇ ℝ` vanishing at coarse infinity (hence in `higsonSubalgebra X ℝ`) taking values in
`[0, 1]`, equal to `1` on `K`, and equal to `0` outside `U`. -/
theorem exists_vanishesAtCoarseInfinity_one_zero_real {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [IsProperCoarseSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : X →ᵇ ℝ, VanishesAtCoarseInfinity θ ∧ HasCompactSupport (θ : X → ℝ) ∧
      (∀ x ∈ K, θ x = 1) ∧ (∀ x ∉ U, θ x = 0) ∧ ∀ x, θ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, hfK, hftsupp, hfU, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  refine ⟨ofCompactSupport f f.continuous hftsupp,
    HasCompactSupport.vanishesAtCoarseInfinity hftsupp,
    hftsupp, fun x hx ↦ hfK hx,
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hfU hxt), fun x ↦ hf01 x⟩

/-- **Complex Urysohn bump lemma for proper coarse spaces**: on a locally compact Hausdorff proper
coarse space `X`, given a compact set `K` inside an open set `U`, there exists a compactly supported
`θ : X →ᵇ ℂ` vanishing at coarse infinity (hence in `higsonStarSubalgebra X`) with `θ = 1` on `K`,
`θ = 0` outside `U`, `‖θ x‖ ≤ 1`, and real values in `[0, 1]`. -/
theorem exists_vanishesAtCoarseInfinity_one_zero_complex {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [IsProperCoarseSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : X →ᵇ ℂ, VanishesAtCoarseInfinity θ ∧ HasCompactSupport (θ : X → ℂ) ∧
      (∀ x ∈ K, θ x = 1) ∧ (∀ x ∉ U, θ x = 0) ∧
      (∀ x, (θ x).im = 0 ∧ (θ x).re ∈ Icc (0 : ℝ) 1) ∧ ∀ x, ‖θ x‖ ≤ 1 := by
  obtain ⟨θ₀, _, hcs, hK1, hU0, h01⟩ := exists_vanishesAtCoarseInfinity_one_zero_real hK hU hKU
  let θ : X →ᵇ ℂ := Complex.ofRealCLM.compLeftContinuousBounded X θ₀
  have hθ_apply : ∀ x, θ x = (θ₀ x : ℂ) := fun _ ↦ rfl
  have hcsC : HasCompactSupport (θ : X → ℂ) := hcs.comp_left Complex.ofReal_zero
  refine ⟨θ, HasCompactSupport.vanishesAtCoarseInfinity hcsC, hcsC,
    fun x hx ↦ by rw [hθ_apply, hK1 x hx, Complex.ofReal_one],
    fun x hx ↦ by rw [hθ_apply, hU0 x hx, Complex.ofReal_zero],
    fun x ↦ by rw [hθ_apply]; exact ⟨Complex.ofReal_im _, Complex.ofReal_re (θ₀ x) ▸ h01 x⟩,
    fun x ↦ by
      rw [hθ_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
      exact (h01 x).2⟩

/-- The directional bounded continuous function $\sigma : \mathbb{R} \to \mathbb{R}$ given by
$\sigma(x) = x / (1 + |x|)$. -/
def realSignedRatio : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x : ℝ ↦ x / (1 + |x|))
    (continuous_id.div (continuous_const.add continuous_abs) fun x ↦ by
      have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
      exact hpos.ne')
    1 fun x ↦ by
      have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_one hpos]; linarith

theorem realSignedRatio_def : (realSignedRatio : ℝ → ℝ) = fun x : ℝ ↦ x / (1 + |x|) := rfl

@[simp, grind =] theorem realSignedRatio_apply (x : ℝ) : realSignedRatio x = x / (1 + |x|) := rfl

/-- `CoarseSpace.realSignedRatio` is an odd function:
`realSignedRatio (-x) = -realSignedRatio x`. -/
theorem realSignedRatio_neg (x : ℝ) : realSignedRatio (-x) = -realSignedRatio x := by
  simp only [realSignedRatio_apply, abs_neg, neg_div]

/-- `CoarseSpace.realSignedRatio` tends to `1` at `+∞`. -/
theorem tendsto_realSignedRatio_atTop : Tendsto (realSignedRatio : ℝ → ℝ) atTop (𝓝 1) := by
  have h_eq : (fun x : ℝ ↦ realSignedRatio x) =ᶠ[atTop] fun x : ℝ ↦ 1 - (1 + x)⁻¹ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hpos : (1 + x : ℝ) ≠ 0 := by linarith
    rw [realSignedRatio_apply, abs_of_nonneg hx, inv_eq_one_div, one_sub_div hpos]; ring_nf
  refine Tendsto.congr' h_eq.symm ?_
  have hlin : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlin)

/-- `CoarseSpace.realSignedRatio` tends to `-1` at `-∞`. -/
theorem tendsto_realSignedRatio_atBot : Tendsto (realSignedRatio : ℝ → ℝ) atBot (𝓝 (-1)) := by
  have h_eq : (fun x : ℝ ↦ realSignedRatio x) =ᶠ[atBot] fun x : ℝ ↦ -1 + (1 - x)⁻¹ := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    have hpos : (1 - x : ℝ) ≠ 0 := by linarith
    rw [realSignedRatio_apply, abs_of_nonpos hx, ← sub_eq_add_neg, inv_eq_one_div, div_eq_iff hpos]
    have hmul : (-1 + 1 / (1 - x)) * (1 - x) = x := by
      rw [add_mul, div_mul_cancel₀ _ hpos]; ring
    exact hmul.symm
  refine Tendsto.congr' h_eq.symm ?_
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) atBot atTop := by
    simpa only [sub_eq_add_neg] using tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop
  simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hsub)

private lemma dist_realSignedRatio_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (realSignedRatio x) (realSignedRatio y) ≤ dist x y / ((1 + x) * (1 + y)) := by
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hdiff : realSignedRatio x - realSignedRatio y = (x - y) / ((1 + x) * (1 + y)) := by
    rw [realSignedRatio_apply, realSignedRatio_apply, abs_of_nonneg hx, abs_of_nonneg hy,
      div_sub_div _ _ hx1.ne' hy1.ne']; ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hx1 hy1)]

/-- $\sigma(x) = x / (1 + |x|)$ is a Higson function on `ℝ` equipped with
`CoarseSpace.ofPseudoMetricSpace ℝ`. -/
theorem isHigsonFunction_realSignedRatio :
    @IsHigsonFunction ℝ ℝ _ (ofPseudoMetricSpace ℝ) _ realSignedRatio := by
  intro E hE ε hε
  rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR0, hER⟩
  let M : ℝ := max 0 (R / ε)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMR : R / ε ≤ M := le_max_right _ _
  refine ⟨Icc (-(M + R)) (M + R), isBounded_ofPseudoMetricSpace_iff.mpr (Metric.isBounded_Icc _ _),
    fun x y hxy hnot ↦ ?_⟩
  have hdist : |x - y| ≤ R := by simpa [Real.dist_eq] using hER (x, y) hxy
  have hor : M + R < |x| ∨ M + R < |y| := by
    by_contra! hboth; exact hnot ⟨abs_le.mp hboth.1, abs_le.mp hboth.2⟩
  have hbound : ∀ u v : ℝ, |u - v| ≤ R → M + R < u →
      dist (realSignedRatio u) (realSignedRatio v) < ε := by
    intro u v huv hu
    have hv : M < v := by linarith [(abs_sub_le_iff.mp huv).1]
    have hu0 : 0 ≤ u := by linarith
    have hv0 : 0 ≤ v := by linarith
    have hden : 1 + M ≤ (1 + u) * (1 + v) := by nlinarith
    have hden_pos : 0 < 1 + M := by linarith
    calc dist (realSignedRatio u) (realSignedRatio v)
        ≤ dist u v / ((1 + u) * (1 + v)) := dist_realSignedRatio_le_of_nonneg hu0 hv0
      _ ≤ R / ((1 + u) * (1 + v)) := by
          rw [Real.dist_eq]; exact div_le_div_of_nonneg_right huv (by positivity)
      _ ≤ R / (1 + M) := div_le_div_of_nonneg_left hR0 hden_pos hden
      _ < ε := by
          rw [div_lt_iff₀ hden_pos]; linarith [(div_le_iff₀ hε).mp hMR]
  rcases hor with hx | hy
  · rcases lt_abs.mp hx with hx_pos | hx_neg
    · exact hbound x y hdist hx_pos
    · rw [← dist_neg_neg, ← realSignedRatio_neg, ← realSignedRatio_neg]
      exact hbound (-x) (-y) (by rwa [show -x - -y = -(x - y) by ring, abs_neg]) hx_neg
  · rw [dist_comm]
    have hdist' : |y - x| ≤ R := by rwa [abs_sub_comm]
    rcases lt_abs.mp hy with hy_pos | hy_neg
    · exact hbound y x hdist' hy_pos
    · rw [← dist_neg_neg, ← realSignedRatio_neg, ← realSignedRatio_neg]
      exact hbound (-y) (-x) (by rwa [show -y - -x = -(y - x) by ring, abs_neg]) hy_neg

/-- Complexification of `CoarseSpace.realSignedRatio` in `ℝ →ᵇ ℂ`, given by
$x \mapsto (x / (1 + |x|) : \mathbb{C})$. -/
def realSignedRatioComplex : ℝ →ᵇ ℂ :=
  Complex.ofRealCLM.compLeftContinuousBounded ℝ realSignedRatio

theorem realSignedRatioComplex_def :
    realSignedRatioComplex = Complex.ofRealCLM.compLeftContinuousBounded ℝ realSignedRatio := rfl

@[simp, grind =] theorem realSignedRatioComplex_apply (x : ℝ) :
    realSignedRatioComplex x = (realSignedRatio x : ℂ) := rfl

/-- `CoarseSpace.realSignedRatioComplex` is a complex Higson function on `ℝ` under
`CoarseSpace.ofPseudoMetricSpace ℝ`. -/
theorem isHigsonFunction_realSignedRatioComplex :
    @IsHigsonFunction ℝ ℂ _ (ofPseudoMetricSpace ℝ) _ realSignedRatioComplex :=
  @LipschitzWith.hasVanishingVariation_comp ℝ ℝ ℂ (ofPseudoMetricSpace ℝ) _ _ _ _
    Complex.isometry_ofReal.lipschitzWith _ isHigsonFunction_realSignedRatio

/-- `CoarseSpace.realSignedRatioComplex` belongs to the Higson $*$-subalgebra of `ℝ` equipped with
`CoarseSpace.ofPseudoMetricSpace ℝ`. -/
theorem realSignedRatioComplex_mem_higsonStarSubalgebra :
    realSignedRatioComplex ∈ @higsonStarSubalgebra ℝ _ (ofPseudoMetricSpace ℝ) :=
  isHigsonFunction_realSignedRatioComplex

/-- `CoarseSpace.realSignedRatioComplex` tends to `(1 : ℂ)` at `+∞`. -/
theorem tendsto_realSignedRatioComplex_atTop :
    Tendsto (realSignedRatioComplex : ℝ → ℂ) atTop (𝓝 1) := by
  change Tendsto (Complex.ofReal ∘ realSignedRatio) atTop (𝓝 1)
  rw [← Complex.ofReal_one]
  exact (Complex.continuous_ofReal.tendsto 1).comp tendsto_realSignedRatio_atTop

/-- `CoarseSpace.realSignedRatioComplex` tends to `(-1 : ℂ)` at `-∞`. -/
theorem tendsto_realSignedRatioComplex_atBot :
    Tendsto (realSignedRatioComplex : ℝ → ℂ) atBot (𝓝 (-1)) := by
  change Tendsto (Complex.ofReal ∘ realSignedRatio) atBot (𝓝 (-1))
  have h1 : ((-1 : ℝ) : ℂ) = -1 := by simp
  rw [← h1]
  exact (Complex.continuous_ofReal.tendsto (-1)).comp tendsto_realSignedRatio_atBot

/-- Any function on `ℝ` vanishing at coarse infinity (for `ofPseudoMetricSpace ℝ`) tends to `0`
at `+∞`. -/
theorem tendsto_atTop_zero_of_vanishesAtCoarseInfinity_real {E : Type*}
    [SeminormedAddCommGroup E] {g : ℝ →ᵇ E}
    (hg : @VanishesAtCoarseInfinity ℝ E _ (ofPseudoMetricSpace ℝ) _ g) :
    Tendsto (g : ℝ → E) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK, hKε⟩ :=
    (@vanishesAtCoarseInfinity_iff_forall_pos ℝ E _ (ofPseudoMetricSpace ℝ) _ g).mp hg ε hε
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_ofPseudoMetricSpace_iff.mp hK) with ⟨R, hKR⟩
  filter_upwards [eventually_gt_atTop (max 0 R)] with x hx
  have hxR : R < x := lt_of_le_of_lt (le_max_right 0 R) hx
  have hx0 : 0 ≤ x := le_of_lt (lt_of_le_of_lt (le_max_left 0 R) hx)
  have hxK : x ∉ K := fun hx_mem ↦ by
    have hb : dist x 0 ≤ R := Metric.mem_closedBall.mp (hKR hx_mem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hb; linarith
  simpa [dist_zero_right] using hKε x hxK

/-- Any function on `ℝ` vanishing at coarse infinity (for `ofPseudoMetricSpace ℝ`) tends to `0`
at `-∞`. -/
theorem tendsto_atBot_zero_of_vanishesAtCoarseInfinity_real {E : Type*}
    [SeminormedAddCommGroup E] {g : ℝ →ᵇ E}
    (hg : @VanishesAtCoarseInfinity ℝ E _ (ofPseudoMetricSpace ℝ) _ g) :
    Tendsto (g : ℝ → E) atBot (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK, hKε⟩ :=
    (@vanishesAtCoarseInfinity_iff_forall_pos ℝ E _ (ofPseudoMetricSpace ℝ) _ g).mp hg ε hε
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_ofPseudoMetricSpace_iff.mp hK) with ⟨R, hKR⟩
  filter_upwards [eventually_lt_atBot (-max 0 R)] with x hx
  have hxR : x < -R := lt_of_lt_of_le hx (neg_le_neg (le_max_right 0 R))
  have hx0 : x ≤ 0 := le_of_lt (lt_of_lt_of_le hx (by linarith [le_max_left 0 R]))
  have hxK : x ∉ K := fun hx_mem ↦ by
    have hb : dist x 0 ≤ R := Metric.mem_closedBall.mp (hKR hx_mem)
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hx0] at hb; linarith
  simpa [dist_zero_right] using hKε x hxK

/-- $\sigma(x) = x / (1 + |x|)$ does not decompose as $g + c$ for any
$g \in C_0^{\mathcal{E}}(\mathbb{R}, \mathbb{R})$ and constant $c \in \mathbb{R}$, witnessing that
$C_0^{\mathcal{E}}(\mathbb{R}, \mathbb{R}) \oplus \mathbb{R} \cdot 1 \subsetneq
C_h(\mathbb{R}, \mathbb{R})$. -/
theorem not_exists_vanishesAtCoarseInfinity_add_const_realSignedRatio :
    ¬ ∃ (g : ℝ →ᵇ ℝ) (c : ℝ),
      @VanishesAtCoarseInfinity ℝ ℝ _ (ofPseudoMetricSpace ℝ) _ g ∧
        realSignedRatio = g + BoundedContinuousFunction.const ℝ c := by
  rintro ⟨g, c, hg, hEq⟩
  have hfun : (realSignedRatio : ℝ → ℝ) = fun x ↦ g x + c := by
    ext x; simpa using congrArg (fun f : ℝ →ᵇ ℝ ↦ f x) hEq
  have htop : Tendsto (realSignedRatio : ℝ → ℝ) atTop (𝓝 c) := by
    rw [hfun]
    simpa only [zero_add] using
      (tendsto_atTop_zero_of_vanishesAtCoarseInfinity_real hg).add tendsto_const_nhds
  have hbot : Tendsto (realSignedRatio : ℝ → ℝ) atBot (𝓝 c) := by
    rw [hfun]
    simpa only [zero_add] using
      (tendsto_atBot_zero_of_vanishesAtCoarseInfinity_real hg).add tendsto_const_nhds
  have hc1 : (1 : ℝ) = c := tendsto_nhds_unique tendsto_realSignedRatio_atTop htop
  have hcm1 : (-1 : ℝ) = c := tendsto_nhds_unique tendsto_realSignedRatio_atBot hbot
  linarith

/-- Complex counterpart of `not_exists_vanishesAtCoarseInfinity_add_const_realSignedRatio`:
`realSignedRatioComplex` does not lie in
$C_0^{\mathcal{E}}(\mathbb{R}, \mathbb{C}) \oplus \mathbb{C} \cdot 1$. -/
theorem not_exists_vanishesAtCoarseInfinity_add_const_realSignedRatioComplex :
    ¬ ∃ (g : ℝ →ᵇ ℂ) (c : ℂ),
      @VanishesAtCoarseInfinity ℝ ℂ _ (ofPseudoMetricSpace ℝ) _ g ∧
        realSignedRatioComplex = g + BoundedContinuousFunction.const ℝ c := by
  rintro ⟨g, c, hg, hEq⟩
  have hfun : (realSignedRatioComplex : ℝ → ℂ) = fun x ↦ g x + c := by
    ext x; simpa using congrArg (fun f : ℝ →ᵇ ℂ ↦ f x) hEq
  have htop : Tendsto (realSignedRatioComplex : ℝ → ℂ) atTop (𝓝 c) := by
    rw [hfun]
    simpa only [zero_add] using
      (tendsto_atTop_zero_of_vanishesAtCoarseInfinity_real hg).add tendsto_const_nhds
  have hbot : Tendsto (realSignedRatioComplex : ℝ → ℂ) atBot (𝓝 c) := by
    rw [hfun]
    simpa only [zero_add] using
      (tendsto_atBot_zero_of_vanishesAtCoarseInfinity_real hg).add tendsto_const_nhds
  have hc1 : (1 : ℂ) = c := tendsto_nhds_unique tendsto_realSignedRatioComplex_atTop htop
  have hcm1 : (-1 : ℂ) = c := tendsto_nhds_unique tendsto_realSignedRatioComplex_atBot hbot
  have h1m1 : (1 : ℝ) = -1 := congrArg Complex.re (hc1.trans hcm1.symm)
  linarith

/-- `Real.sin` bundled as an element of `ℝ →ᵇ ℝ`. -/
def boundedSin : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup Real.sin Real.continuous_sin 1 fun x ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one x

theorem boundedSin_def : (boundedSin : ℝ → ℝ) = Real.sin := rfl

@[simp, grind =] theorem boundedSin_apply (x : ℝ) : boundedSin x = Real.sin x := rfl

/-- Negative witness: $\sin \in C_b(\mathbb{R}, \mathbb{R})$ is not a Higson function on `ℝ`
equipped with `CoarseSpace.ofPseudoMetricSpace ℝ`, since
$\sin(2 \pi n + \pi / 2) - \sin(2 \pi n) = 1$ at controlled distance $\pi / 2$ for arbitrarily
large $n \in \mathbb{N}$. -/
theorem not_isHigsonFunction_sin :
    ¬ @IsHigsonFunction ℝ ℝ _ (ofPseudoMetricSpace ℝ) _ boundedSin := by
  intro h
  let E : SetRel ℝ ℝ := {p : ℝ × ℝ | dist p.1 p.2 ≤ Real.pi / 2}
  have hE : @IsControlled ℝ (ofPseudoMetricSpace ℝ) E :=
    ⟨Real.pi / 2, Real.pi_div_two_pos.le, fun _ hp ↦ hp⟩
  obtain ⟨K, hK, hKε⟩ := h hE 1 zero_lt_one
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_ofPseudoMetricSpace_iff.mp hK) with ⟨R, hKR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 R / (2 * Real.pi))
  have hx_gt : R < 2 * Real.pi * n := by
    linarith [(div_lt_iff₀ Real.two_pi_pos).mp hn, le_max_right 0 R]
  let x : ℝ := 2 * Real.pi * n
  let y : ℝ := 2 * Real.pi * n + Real.pi / 2
  have hxK : x ∉ K := fun hx ↦ by
    have hball : dist x 0 ≤ R := Metric.mem_closedBall.mp (hKR hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ x)] at hball; linarith
  have hxyE : (x, y) ∈ E := by
    change dist x y ≤ Real.pi / 2
    rw [Real.dist_eq, show x - y = -(Real.pi / 2) by simp [x, y], abs_neg,
      abs_of_pos Real.pi_div_two_pos]
  have hlt : dist (boundedSin x) (boundedSin y) < 1 := hKε hxyE fun hprod ↦ hxK hprod.1
  have hsinx : boundedSin x = 0 := by
    rw [boundedSin_apply]; simpa [x, mul_comm, mul_left_comm] using Real.sin_periodic.nat_mul n 0
  have hsiny : boundedSin y = 1 := by
    rw [boundedSin_apply]
    simpa [y, mul_comm, mul_left_comm, add_comm] using Real.sin_periodic.nat_mul n (Real.pi / 2)
  rw [hsinx, hsiny, Real.dist_eq] at hlt; norm_num at hlt

/-- Negative witness for `IsProperCoarseSpace`: on `ℝ` with Euclidean topology, the indiscrete
coarse structure `⊤` is not proper since `Set.univ` is `⊤`-bounded (`IsSmall.univ`) while `ℝ` is
not compact. -/
theorem not_isProperCoarseSpace_top_real : ¬ @IsProperCoarseSpace ℝ _ ⊤ := by
  intro h
  have huniv : @IsBounded ℝ ⊤ Set.univ := @IsSmall.isBounded ℝ ⊤ _ (isControlled_top _)
  obtain ⟨K, hK, hsub⟩ := (@IsProperCoarseSpace.isBounded_iff_subset_isCompact ℝ _ ⊤ h).mp huniv
  exact Bornology.not_boundedSpace_real
    (Bornology.isBounded_univ.mp (univ_subset_iff.mp hsub ▸ hK.isBounded))

end UrysohnAndRealWitnesses

end CoarseSpace
