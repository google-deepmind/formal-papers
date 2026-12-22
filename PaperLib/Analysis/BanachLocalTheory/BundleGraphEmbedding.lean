module

public import PaperLib.Analysis.BanachLocalTheory.AsymptoticConvexity
public import PaperLib.Combinatorics.SimpleGraph.BundleGraph
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.Normed.AmucBundleObstruction
import PaperLib.Analysis.Normed.BundleTreeCoding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Nth

/-!
# Good $\ell_p$-Trees and Bi-Lipschitz Embeddings of Countably Branching Bundle Graphs

This module develops countably branching trees with compatible linear orderings, good $\ell_p$-trees
in Banach spaces, equi-bi-Lipschitz embeddability of metric families, and the bi-Lipschitz
embeddability theory of countably branching bundle graphs unconditionally under standard Lean
axioms, proving the obstruction and embedding theorems of Baudier et al. (2017) and Swift (2018):

1. **Countably branching trees and good $\ell_p$-trees** (`namespace NormedSpace`): finite
   sequences `CountableTreeSeq n` of length at most `n` in `ℕ`, `rootTreeSeq`, `truncTreeSeq`,
   `childTreeSeq`, `IsTreeStrictAncestor`, `IsCompatibleTreeOrder` (with unconditional existence
   for `1 ≤ n`), `IsBasicSequenceWith`, `AreEquivTuples`, `IsGoodLpTree`,
   `HasAlmostIsometricGoodLpTrees` (verified on $c_0(\mathbb{N}, \mathbb{R})$ for $p = \infty$),
   and `EquiBiLipschitzEmbeds`.
2. **Unconditional base cases and sharpness witnesses** (`namespace SimpleGraph.BundleGraph`):
   explicit distortion-$2$ embedding of `diamondGraph` into $c_0(\mathbb{N}, \mathbb{R})$
   (`exists_biLipschitz_diamondGraph_c0`), non-embeddability of non-trivial bundle graphs and their
   iterates into finite-dimensional spaces (`not_exists_biLipschitz_of_finiteDimensional`,
   `not_equiBiLipschitz_of_finiteDimensional`), and isometric equi-bi-Lipschitz embeddability of
   `((parallel edge).iterated n)` into $\ell_2(\mathbb{N}, \mathbb{R})$
   (`exists_isometry_parallel_edge_lp_two`, `equiBiLipschitz_parallel_edge_lp_two`).
3. **Asymptotic midpoint obstruction and $\ell_\infty$-tree embeddings**
   (`namespace SimpleGraph.BundleGraph`): `not_equiBiLipschitz_iterated_of_isAMUC` (Baudier et al.,
   2017) proved via `AmucBundleObstruction` and
   `exists_biLipschitz_lt_six_add_of_hasAlmostIsometricGoodLpTrees_top` (Swift, 2018) proved via
   `BundleTreeCoding`.

## Main declarations

- `NormedSpace.CountableTreeSeq`, `NormedSpace.rootTreeSeq`, `NormedSpace.truncTreeSeq`,
  `NormedSpace.childTreeSeq`, `NormedSpace.IsTreeStrictAncestor`,
  `NormedSpace.IsCompatibleTreeOrder`, `NormedSpace.exists_isCompatibleTreeOrder`
- `NormedSpace.IsBasicSequenceWith`, `NormedSpace.AreEquivTuples`, `NormedSpace.IsGoodLpTree`,
  `NormedSpace.HasAlmostIsometricGoodLpTrees`,
  `NormedSpace.hasAlmostIsometricGoodLpTrees_top_c0`, `NormedSpace.EquiBiLipschitzEmbeds`
- `SimpleGraph.BundleGraph.exists_biLipschitz_diamondGraph_c0`,
  `SimpleGraph.BundleGraph.not_exists_biLipschitz_of_finiteDimensional`,
  `SimpleGraph.BundleGraph.not_equiBiLipschitz_of_finiteDimensional`,
  `SimpleGraph.BundleGraph.exists_isometry_parallel_edge_lp_two`,
  `SimpleGraph.BundleGraph.equiBiLipschitz_parallel_edge_lp_two`
- `SimpleGraph.BundleGraph.not_equiBiLipschitz_iterated_of_isAMUC`,
  `SimpleGraph.BundleGraph.exists_biLipschitz_lt_six_add_of_hasAlmostIsometricGoodLpTrees_top`

## Formalization notes

None.

## References

* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal ZeroAtInfty

universe u

namespace NormedSpace

/-! ### 1. Countably Branching Trees and Compatible Linear Orderings -/

/-- The countably branching tree $T_n = \bigcup_{k=0}^n \mathbb{N}^k$ of finite sequences of
natural numbers of length at most `n`. -/
abbrev CountableTreeSeq (n : ℕ) : Type := {s : List ℕ // s.length ≤ n}

/-- The empty root sequence `∅` in `CountableTreeSeq n`. -/
def rootTreeSeq (n : ℕ) : CountableTreeSeq n := ⟨[], Nat.zero_le n⟩

theorem rootTreeSeq_def (n : ℕ) : rootTreeSeq n = ⟨[], Nat.zero_le n⟩ := by rfl

@[simp, grind =] theorem val_rootTreeSeq (n : ℕ) : (rootTreeSeq n).val = [] := by rfl

/-- Prefix truncation `s|_k` of `s : CountableTreeSeq n` to at most `k` entries. -/
def truncTreeSeq {n : ℕ} (s : CountableTreeSeq n) (k : ℕ) : CountableTreeSeq n :=
  ⟨s.val.take k, by have := s.property; simp only [List.length_take]; omega⟩

theorem truncTreeSeq_def {n : ℕ} (s : CountableTreeSeq n) (k : ℕ) :
    truncTreeSeq s k =
      ⟨s.val.take k, by have := s.property; simp only [List.length_take]; omega⟩ := by rfl

@[simp, grind =] theorem val_truncTreeSeq {n : ℕ} (s : CountableTreeSeq n) (k : ℕ) :
    (truncTreeSeq s k).val = s.val.take k := by rfl

@[simp, grind =] theorem truncTreeSeq_zero {n : ℕ} (s : CountableTreeSeq n) :
    truncTreeSeq s 0 = rootTreeSeq n := by ext; simp

@[simp, grind =] theorem truncTreeSeq_of_length_le {n : ℕ} (s : CountableTreeSeq n) {k : ℕ}
    (hk : s.val.length ≤ k) : truncTreeSeq s k = s := by ext; simp [List.take_of_length_le hk]

/-- One-step child extension `s ⌢ k` in `CountableTreeSeq n` when `s.val.length + 1 ≤ n`. -/
def childTreeSeq {n : ℕ} (s : CountableTreeSeq n) (k : ℕ) (h : s.val.length + 1 ≤ n) :
    CountableTreeSeq n := ⟨s.val ++ [k], by simpa using h⟩

theorem childTreeSeq_def {n : ℕ} (s : CountableTreeSeq n) (k : ℕ) (h : s.val.length + 1 ≤ n) :
    childTreeSeq s k h = ⟨s.val ++ [k], by simpa using h⟩ := by rfl

@[simp, grind =]
theorem val_childTreeSeq {n : ℕ} (s : CountableTreeSeq n) (k : ℕ) (h : s.val.length + 1 ≤ n) :
    (childTreeSeq s k h).val = s.val ++ [k] := by rfl

/-- Strict prefix ancestor relation on `CountableTreeSeq n`: `s` is a proper prefix of `t`. -/
def IsTreeStrictAncestor {n : ℕ} (s t : CountableTreeSeq n) : Prop := s.val <+: t.val ∧ s ≠ t

theorem isTreeStrictAncestor_def {n : ℕ} (s t : CountableTreeSeq n) :
    IsTreeStrictAncestor s t = (s.val <+: t.val ∧ s ≠ t) := by rfl

@[simp, grind =] theorem isTreeStrictAncestor_iff {n : ℕ} {s t : CountableTreeSeq n} :
    IsTreeStrictAncestor s t ↔ s.val <+: t.val ∧ s ≠ t := by rfl

/-- Strict tree ancestry holds if and only if `s` is a prefix of `t` of strictly smaller length. -/
theorem isTreeStrictAncestor_iff_prefix_and_length_lt {n : ℕ} {s t : CountableTreeSeq n} :
    IsTreeStrictAncestor s t ↔ s.val <+: t.val ∧ s.val.length < t.val.length := by
  rw [isTreeStrictAncestor_iff]
  refine ⟨fun ⟨hp, hne⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hlt⟩ ↦ ⟨hp, ?_⟩⟩
  · refine lt_of_le_of_ne hp.length_le fun heq ↦ hne (Subtype.ext ?_)
    rcases hp with ⟨u, hu⟩
    have hu0 : u = [] := by
      have hlen : (s.val ++ u).length = s.val.length := hu ▸ heq.symm
      rw [List.length_append] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    simpa [hu0] using hu
  · exact fun heq ↦ (ne_of_lt hlt) (congrArg (fun u : CountableTreeSeq n ↦ u.val.length) heq)

/-- A bijection `σ : ℕ ≃ CountableTreeSeq n` is a compatible linear ordering of $T_n$ if every
strict ancestor of `σ i` appears at an index strictly smaller than `i`. -/
def IsCompatibleTreeOrder {n : ℕ} (σ : ℕ ≃ CountableTreeSeq n) : Prop :=
  ∀ ⦃i : ℕ⦄ ⦃s : CountableTreeSeq n⦄, IsTreeStrictAncestor s (σ i) → ∃ j < i, σ j = s

theorem isCompatibleTreeOrder_def {n : ℕ} (σ : ℕ ≃ CountableTreeSeq n) :
    IsCompatibleTreeOrder σ =
      (∀ ⦃i : ℕ⦄ ⦃s : CountableTreeSeq n⦄,
        IsTreeStrictAncestor s (σ i) → ∃ j < i, σ j = s) := by rfl

@[simp, grind =] theorem isCompatibleTreeOrder_iff {n : ℕ} {σ : ℕ ≃ CountableTreeSeq n} :
    IsCompatibleTreeOrder σ ↔
      ∀ ⦃i : ℕ⦄ ⦃s : CountableTreeSeq n⦄,
        IsTreeStrictAncestor s (σ i) → ∃ j < i, σ j = s := by rfl

/-- A bijection `σ : ℕ ≃ CountableTreeSeq n` is a compatible linear ordering if and only if
`σ.symm` is strictly monotone with respect to `IsTreeStrictAncestor`. -/
theorem isCompatibleTreeOrder_iff_symm_lt {n : ℕ} {σ : ℕ ≃ CountableTreeSeq n} :
    IsCompatibleTreeOrder σ ↔
      ∀ ⦃s t : CountableTreeSeq n⦄, IsTreeStrictAncestor s t → σ.symm s < σ.symm t := by
  constructor
  · intro h s t hst
    rcases h (i := σ.symm t) (by simpa using hst) with ⟨j, hj, rfl⟩
    simpa using hj
  · intro h i s hs
    exact ⟨σ.symm s, by simpa using h hs, σ.apply_symm_apply s⟩

/-! ### 2. Basic Sequences, Equivalent Tuples, Good $\ell_p$-Trees, and Equi-Bi-Lipschitz Maps -/

/-- A sequence `x : ℕ → E` in a real seminormed module satisfies the `D`-basic partial-sum bound
if `‖∑_{i < m} a_i • x_i‖ ≤ D * ‖∑_{i < k} a_i • x_i‖` for all `m ≤ k` and `a : ℕ → ℝ`. -/
def IsBasicSequenceWith {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (D : ℝ) (x : ℕ → E) : Prop :=
  ∀ ⦃m k : ℕ⦄, m ≤ k → ∀ a : ℕ → ℝ,
    ‖∑ i ∈ Finset.range m, a i • x i‖ ≤ D * ‖∑ i ∈ Finset.range k, a i • x i‖

theorem isBasicSequenceWith_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (D : ℝ) (x : ℕ → E) :
    IsBasicSequenceWith D x =
      (∀ ⦃m k : ℕ⦄, m ≤ k → ∀ a : ℕ → ℝ,
        ‖∑ i ∈ Finset.range m, a i • x i‖ ≤ D * ‖∑ i ∈ Finset.range k, a i • x i‖) := by rfl

@[simp, grind =] theorem isBasicSequenceWith_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {D : ℝ} {x : ℕ → E} :
    IsBasicSequenceWith D x ↔
      ∀ ⦃m k : ℕ⦄, m ≤ k → ∀ a : ℕ → ℝ,
        ‖∑ i ∈ Finset.range m, a i • x i‖ ≤ D * ‖∑ i ∈ Finset.range k, a i • x i‖ := by rfl

/-- Two `m`-tuples `x : Fin m → E` and `e : Fin m → F` are `C`-equivalent if there exist `A, B > 0`
with `A * B ≤ C` such that `A⁻¹ * ‖∑ i, a_i • e_i‖ ≤ ‖∑ i, a_i • x_i‖ ≤ B * ‖∑ i, a_i • e_i‖`
for every scalar tuple `a : Fin m → ℝ`. -/
def AreEquivTuples {m : ℕ} {E F : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [Module ℝ F] (C : ℝ) (x : Fin m → E) (e : Fin m → F) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A * B ≤ C ∧
    ∀ a : Fin m → ℝ,
      A⁻¹ * ‖∑ i, a i • e i‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ B * ‖∑ i, a i • e i‖

theorem areEquivTuples_def {m : ℕ} {E F : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [Module ℝ F] (C : ℝ) (x : Fin m → E) (e : Fin m → F) :
    AreEquivTuples C x e =
      (∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A * B ≤ C ∧ ∀ a : Fin m → ℝ,
        A⁻¹ * ‖∑ i, a i • e i‖ ≤ ‖∑ i, a i • x i‖ ∧
          ‖∑ i, a i • x i‖ ≤ B * ‖∑ i, a i • e i‖) := by rfl

@[simp, grind =] theorem areEquivTuples_iff {m : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup F] [Module ℝ F]
    {C : ℝ} {x : Fin m → E} {e : Fin m → F} :
    AreEquivTuples C x e ↔
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A * B ≤ C ∧ ∀ a : Fin m → ℝ,
        A⁻¹ * ‖∑ i, a i • e i‖ ≤ ‖∑ i, a i • x i‖ ∧
          ‖∑ i, a i • x i‖ ≤ B * ‖∑ i, a i • e i‖ := by rfl

/-- A normalized tree `x : CountableTreeSeq n → X` equipped with a compatible linear ordering
`σ : ℕ ≃ CountableTreeSeq n` is a `(C, D)`-good $\ell_p$-tree of height `n` (`C, D ≥ 1`,
`1 ≤ p ≤ ∞`) if `(x (σ i))_{i ∈ ℕ}` is `D`-basic and every full branch
`(x (s|_0), x (s|_1), …, x (s|_n))` is `C²`-equivalent to the canonical unit vector basis of
$\ell_p^{n+1}$. -/
def IsGoodLpTree (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (C D : ℝ)
    (σ : ℕ ≃ CountableTreeSeq n) (x : CountableTreeSeq n → X) : Prop :=
  1 ≤ C ∧ 1 ≤ D ∧ IsCompatibleTreeOrder σ ∧ (∀ s, ‖x s‖ = 1) ∧
    IsBasicSequenceWith D (fun i ↦ x (σ i)) ∧
    ∀ (s : CountableTreeSeq n), s.val.length = n →
      AreEquivTuples (C ^ 2) (fun i : Fin (n + 1) ↦ x (truncTreeSeq s i.val))
        (fun i : Fin (n + 1) ↦ WithLp.toLp p (Pi.single i (1 : ℝ)))

theorem isGoodLpTree_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (C D : ℝ)
    (σ : ℕ ≃ CountableTreeSeq n) (x : CountableTreeSeq n → X) :
    IsGoodLpTree p C D σ x =
      (1 ≤ C ∧ 1 ≤ D ∧ IsCompatibleTreeOrder σ ∧ (∀ s, ‖x s‖ = 1) ∧
        IsBasicSequenceWith D (fun i ↦ x (σ i)) ∧
        ∀ (s : CountableTreeSeq n), s.val.length = n →
          AreEquivTuples (C ^ 2) (fun i : Fin (n + 1) ↦ x (truncTreeSeq s i.val))
            (fun i : Fin (n + 1) ↦ WithLp.toLp p (Pi.single i (1 : ℝ)))) := by rfl

@[simp, grind =] theorem isGoodLpTree_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {C D : ℝ}
    {σ : ℕ ≃ CountableTreeSeq n} {x : CountableTreeSeq n → X} :
    IsGoodLpTree p C D σ x ↔
      1 ≤ C ∧ 1 ≤ D ∧ IsCompatibleTreeOrder σ ∧ (∀ s, ‖x s‖ = 1) ∧
        IsBasicSequenceWith D (fun i ↦ x (σ i)) ∧
        ∀ (s : CountableTreeSeq n), s.val.length = n →
          AreEquivTuples (C ^ 2) (fun i : Fin (n + 1) ↦ x (truncTreeSeq s i.val))
            (fun i : Fin (n + 1) ↦ WithLp.toLp p (Pi.single i (1 : ℝ))) := by rfl

/-- A real seminormed space `X` contains good $\ell_p$-trees of arbitrary height almost
isometrically if for every height `n ≥ 1` and every `ε > 0` there exists a `(1 + ε, 1 + ε)`-good
$\ell_p$-tree of height `n` in `X`. -/
def HasAlmostIsometricGoodLpTrees (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ (σ : ℕ ≃ CountableTreeSeq n) (x : CountableTreeSeq n → X),
      IsGoodLpTree p (1 + ε) (1 + ε) σ x

theorem hasAlmostIsometricGoodLpTrees_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasAlmostIsometricGoodLpTrees p X =
      (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
        ∃ (σ : ℕ ≃ CountableTreeSeq n) (x : CountableTreeSeq n → X),
          IsGoodLpTree p (1 + ε) (1 + ε) σ x) := by rfl

@[simp, grind =] theorem hasAlmostIsometricGoodLpTrees_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasAlmostIsometricGoodLpTrees p X ↔
      ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
        ∃ (σ : ℕ ≃ CountableTreeSeq n) (x : CountableTreeSeq n → X),
          IsGoodLpTree p (1 + ε) (1 + ε) σ x := by rfl

/-- A family of pseudometric spaces `(M i)_{i : ι}` equi-bi-Lipschitz embeds into `Y` if there
exists a uniform distortion bound `D : ℝ` such that every `M i` admits a bi-Lipschitz map into `Y`
with distortion at most `D`. -/
def EquiBiLipschitzEmbeds {ι : Type*} (M : ι → Type*) [∀ i, PseudoMetricSpace (M i)]
    (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∃ D : ℝ, ∀ i : ι, ∃ f : M i → Y, Metric.IsBiLipschitzDistortion D f

theorem equiBiLipschitzEmbeds_def {ι : Type*} (M : ι → Type*) [∀ i, PseudoMetricSpace (M i)]
    (Y : Type*) [PseudoMetricSpace Y] :
    EquiBiLipschitzEmbeds M Y =
      (∃ D : ℝ, ∀ i : ι, ∃ f : M i → Y, Metric.IsBiLipschitzDistortion D f) := by rfl

@[simp, grind =] theorem equiBiLipschitzEmbeds_iff {ι : Type*} {M : ι → Type*}
    [∀ i, PseudoMetricSpace (M i)] {Y : Type*} [PseudoMetricSpace Y] :
    EquiBiLipschitzEmbeds M Y ↔
      ∃ D : ℝ, ∀ i : ι, ∃ f : M i → Y, Metric.IsBiLipschitzDistortion D f := by rfl

/-! ### 3. Existence of Compatible Tree Orderings and Good $\ell_\infty$-Trees in $c_0$ -/

private lemma infinite_countableTreeSeq {n : ℕ} (hn : 1 ≤ n) : Infinite (CountableTreeSeq n) :=
  Infinite.of_injective (fun k : ℕ ↦ (⟨[k], by simpa using hn⟩ : CountableTreeSeq n))
    fun a b h ↦ by simpa using congrArg Subtype.val h

/-- Every countably branching tree `CountableTreeSeq n` of positive height `1 ≤ n` admits a
compatible linear ordering `σ : ℕ ≃ CountableTreeSeq n`. -/
theorem exists_isCompatibleTreeOrder {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : ℕ ≃ CountableTreeSeq n, IsCompatibleTreeOrder σ := by
  have hinf : Infinite (CountableTreeSeq n) := infinite_countableTreeSeq hn
  obtain ⟨e₀⟩ := nonempty_equiv_of_countable (α := CountableTreeSeq n) (β := ℕ)
  let term : CountableTreeSeq n → ℕ → ℕ := fun s k ↦ e₀ (truncTreeSeq s k) + 1
  let rank : CountableTreeSeq n → ℕ := fun s ↦ ∑ k ∈ Finset.range (s.val.length + 1), term s k
  have he_lt_rank : ∀ s : CountableTreeSeq n, e₀ s < rank s := fun s ↦ by
    have hmem : s.val.length ∈ Finset.range (s.val.length + 1) := Finset.mem_range.mpr (by omega)
    have hle : term s s.val.length ≤ rank s :=
      Finset.single_le_sum (f := term s) (fun _ _ ↦ Nat.zero_le _) hmem
    have hself : term s s.val.length = e₀ s + 1 := by simp [term]
    omega
  let code : CountableTreeSeq n → ℕ := fun s ↦ rank s ^ 2 + e₀ s
  have hcode_lt : ∀ {a b : CountableTreeSeq n}, rank a < rank b → code a < code b :=
      fun {a _} hab ↦ by
    have hea := he_lt_rank a; have hsq := Nat.pow_le_pow_left hab 2
    dsimp only [code]; nlinarith
  have hcode_inj : Function.Injective code := fun a b hab ↦ by
    rcases lt_trichotomy (rank a) (rank b) with hlt | heq | hgt
    · exact absurd hab (ne_of_lt (hcode_lt hlt))
    · dsimp only [code] at hab; rw [heq] at hab; exact e₀.injective (Nat.add_left_cancel hab)
    · exact absurd hab (ne_of_gt (hcode_lt hgt))
  have hanc_rank : ∀ {s t : CountableTreeSeq n}, IsTreeStrictAncestor s t → rank s < rank t := by
    intro s t hst
    rcases isTreeStrictAncestor_iff_prefix_and_length_lt.mp hst with ⟨⟨u, hu⟩, hlt⟩
    have hsub : Finset.range (s.val.length + 1) ⊆ Finset.range (t.val.length + 1) :=
      Finset.range_mono (by omega)
    have htrunc_eq : ∀ k ∈ Finset.range (s.val.length + 1), term t k = term s k := fun k hk ↦ by
      dsimp only [term]; congr 2; ext
      rw [val_truncTreeSeq, val_truncTreeSeq, ← hu, List.take_append_of_le_length]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hdecomp : rank t =
        (∑ k ∈ Finset.range (t.val.length + 1) \ Finset.range (s.val.length + 1), term t k) +
          rank s := by
      dsimp only [rank]; rw [← Finset.sum_sdiff (f := term t) hsub, Finset.sum_congr rfl htrunc_eq]
    have hmem : t.val.length ∈
        Finset.range (t.val.length + 1) \ Finset.range (s.val.length + 1) := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]; omega
    have hpos : 0 < ∑ k ∈ Finset.range (t.val.length + 1) \ Finset.range (s.val.length + 1),
        term t k :=
      lt_of_lt_of_le (Nat.succ_pos _)
        (Finset.single_le_sum (f := term t) (fun _ _ ↦ Nat.zero_le _) hmem)
    omega
  have : Infinite (Set.range code) := (Set.infinite_range_of_injective hcode_inj).to_subtype
  let isoNat : ℕ ≃o Set.range code := Nat.Subtype.orderIsoOfNat (Set.range code)
  let eqvRange : CountableTreeSeq n ≃ Set.range code := Equiv.ofInjective code hcode_inj
  refine ⟨isoNat.toEquiv.trans eqvRange.symm,
    isCompatibleTreeOrder_iff_symm_lt.mpr fun s t hst ↦ ?_⟩
  exact isoNat.symm.strictMono (show (eqvRange s : ℕ) < (eqvRange t : ℕ) from hcode_lt
    (hanc_rank hst))

/-- The Banach space $c_0(\mathbb{N}, \mathbb{R}) = C_0(\mathbb{N}, \mathbb{R})$ contains good
$\ell_\infty$-trees of arbitrary height almost isometrically. -/
theorem hasAlmostIsometricGoodLpTrees_top_c0 :
    HasAlmostIsometricGoodLpTrees ⊤ C₀(ℕ, ℝ) := by
  intro n hn ε hε
  obtain ⟨σ, hσ⟩ := exists_isCompatibleTreeOrder hn
  let x : CountableTreeSeq n → C₀(ℕ, ℝ) :=
    fun s ↦ ZeroAtInftyContinuousMap.single (σ.symm s) (1 : ℝ)
  refine ⟨σ, x, by linarith, by linarith, hσ, ?_, ?_, ?_⟩
  · intro s; simp [x, ZeroAtInftyContinuousMap.norm_single]
  · intro m k hmk a
    have hle1 : ‖∑ i ∈ Finset.range m, a i • x (σ i)‖ ≤
        ‖∑ i ∈ Finset.range k, a i • x (σ i)‖ := by
      rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]; intro j
      have hsum_apply : ∀ r : ℕ, (∑ i ∈ Finset.range r, a i • x (σ i)) j =
          if j ∈ Finset.range r then a j else 0 := fun r ↦ by
        have hcongr : ∑ i ∈ Finset.range r, a i • x (σ i) =
            ∑ i ∈ Finset.range r, ZeroAtInftyContinuousMap.single i (a i) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [x, ZeroAtInftyContinuousMap.smul_single_one]
        rw [hcongr, ZeroAtInftyContinuousMap.sum_single_apply]
      rw [hsum_apply m]
      by_cases hjm : j ∈ Finset.range m
      · have hjk : j ∈ Finset.range k := Finset.range_mono hmk hjm
        have hval := ZeroAtInftyContinuousMap.norm_coe_le_norm
          (∑ i ∈ Finset.range k, a i • x (σ i)) j
        simpa [hjm, hjk, hsum_apply k] using hval
      · simp [hjm]
    have hnonneg : 0 ≤ ‖∑ i ∈ Finset.range k, a i • x (σ i)‖ := norm_nonneg _
    nlinarith
  · intro s hs
    refine ⟨1, 1, zero_lt_one, zero_lt_one, by nlinarith, fun a ↦ ?_⟩
    let idx : Fin (n + 1) → ℕ := fun i ↦ σ.symm (truncTreeSeq s i.val)
    have hidx_inj : Function.Injective idx := fun i j hij ↦ by
      have hlen := congrArg (fun u : CountableTreeSeq n ↦ u.val.length) (σ.symm.injective hij)
      simp only [val_truncTreeSeq, List.length_take, hs] at hlen; ext; omega
    have hsum_idx : ∀ i₀ : Fin (n + 1),
        (∑ i : Fin (n + 1), if idx i₀ = idx i then a i else 0) = a i₀ := fun i₀ ↦ by
      rw [Finset.sum_eq_single i₀]
      · simp
      · exact fun i _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hidx_inj heq).symm hne
      · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀
    have hnorm_eq : ‖∑ i : Fin (n + 1), a i • x (truncTreeSeq s i.val)‖ =
        ‖∑ i : Fin (n + 1), a i • WithLp.toLp ⊤ (Pi.single i (1 : ℝ))‖ := by
      have hlhs_apply : ∀ j : ℕ, (∑ i : Fin (n + 1), a i • x (truncTreeSeq s i.val)) j =
          ∑ i : Fin (n + 1), if j = idx i then a i else 0 := fun j ↦ by
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [x, idx, ZeroAtInftyContinuousMap.smul_single_one,
          ZeroAtInftyContinuousMap.single_apply]
      have hrhs_eq : ∑ i : Fin (n + 1), a i • WithLp.toLp ⊤ (Pi.single i (1 : ℝ)) =
          WithLp.toLp ⊤ a := by ext i; simp [Pi.single_apply]
      rw [hrhs_eq]; apply le_antisymm
      · rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]; intro j; rw [hlhs_apply j]
        by_cases hj : ∃ i : Fin (n + 1), j = idx i
        · rcases hj with ⟨i₀, rfl⟩; rw [hsum_idx i₀]
          exact PiLp.norm_apply_le (WithLp.toLp ⊤ a) i₀
        · push Not at hj
          have hsum_zero : (∑ i : Fin (n + 1), if j = idx i then a i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (hj i)
          rw [hsum_zero, norm_zero]; exact norm_nonneg _
      · rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun i₀ ↦ ?_
        have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm
          (∑ i : Fin (n + 1), a i • x (truncTreeSeq s i.val)) (idx i₀)
        rwa [hlhs_apply (idx i₀), hsum_idx i₀] at hle
    simp [hnorm_eq]

end NormedSpace

namespace SimpleGraph.BundleGraph

/-! ### 4. Unconditional Base Cases and Sharpness Witnesses -/

private lemma vert_eq_bot_or_top_of_height_eq_one {G : BundleGraph} (hG : G.height = 1)
    (u : G.Vert) : u = G.bot ∨ u = G.top := by
  have hle : G.level u ≤ 1 := hG ▸ G.level_le_height u
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left
    have hd : Dist.dist G.bot u = 0 := by rw [G.dist_bot_right u, h0, Nat.cast_zero]
    exact (_root_.dist_eq_zero.mp hd).symm
  · right
    have hsum := G.dist_bot_add_dist_top u
    rw [G.dist_bot_right, h1, hG] at hsum
    norm_num at hsum
    exact hsum

private lemma dist_poles_and_internal_of_height_two {G : BundleGraph} (hG : G.height = 2)
    {u : G.Vert} (hb : u ≠ G.bot) (ht : u ≠ G.top) :
    Dist.dist G.bot u = 1 ∧ Dist.dist u G.top = 1 := by
  have hle : G.level u ≤ 2 := hG ▸ G.level_le_height u
  have hne0 : G.level u ≠ 0 := fun h0 ↦ by
    have hd : Dist.dist G.bot u = 0 := by rw [G.dist_bot_right u, h0, Nat.cast_zero]
    exact hb (_root_.dist_eq_zero.mp hd).symm
  have hne2 : G.level u ≠ 2 := fun h2 ↦ by
    have hsum := G.dist_bot_add_dist_top u
    rw [G.dist_bot_right, h2, hG] at hsum
    norm_num at hsum
    exact ht hsum
  have h1 : G.level u = 1 := by omega
  have hbot : Dist.dist G.bot u = 1 := by rw [G.dist_bot_right u, h1, Nat.cast_one]
  have hsum := G.dist_bot_add_dist_top u
  rw [hbot, hG] at hsum; norm_num at hsum
  exact ⟨hbot, by linarith⟩

private lemma norm_single_add_single_pm_eq_one {i j : ℕ} (hij : i ≠ j) {s : ℝ} (hs : |s| = 1) :
    ‖ZeroAtInftyContinuousMap.single i (1 : ℝ) + ZeroAtInftyContinuousMap.single j s‖ = 1 := by
  classical
  have hpair : ZeroAtInftyContinuousMap.single i (1 : ℝ) + ZeroAtInftyContinuousMap.single j s =
      ∑ k ∈ ({i, j} : Finset ℕ),
        ZeroAtInftyContinuousMap.single k (if k = i then (1 : ℝ) else s) := by
    rw [Finset.sum_pair hij]; simp [hij.symm]
  apply le_antisymm
  · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]; intro k
    rw [hpair, ZeroAtInftyContinuousMap.sum_single_apply]
    split_ifs with hk hki
    · norm_num
    · simpa [Real.norm_eq_abs] using hs.le
    · norm_num
  · have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm
      (ZeroAtInftyContinuousMap.single i (1 : ℝ) + ZeroAtInftyContinuousMap.single j s) i
    have heval : (ZeroAtInftyContinuousMap.single i (1 : ℝ) +
        ZeroAtInftyContinuousMap.single j s) i = 1 := by
      rw [hpair, ZeroAtInftyContinuousMap.sum_single_apply]; simp
    simpa [heval] using hle

private lemma norm_single_sub_single_eq_one {i j : ℕ} (hij : i ≠ j) :
    ‖ZeroAtInftyContinuousMap.single i (1 : ℝ) -
      ZeroAtInftyContinuousMap.single j (1 : ℝ)‖ = 1 := by
  rw [sub_eq_add_neg, ← ZeroAtInftyContinuousMap.single_neg]
  exact norm_single_add_single_pm_eq_one hij (by norm_num)

private lemma norm_single_add_single_eq_one {i j : ℕ} (hij : i ≠ j) :
    ‖ZeroAtInftyContinuousMap.single i (1 : ℝ) +
      ZeroAtInftyContinuousMap.single j (1 : ℝ)‖ = 1 :=
  norm_single_add_single_pm_eq_one hij (by norm_num)

/-- The countably branching diamond graph bi-Lipschitz embeds into $c_0(\mathbb{N}, \mathbb{R}) =
C_0(\mathbb{N}, \mathbb{R})$ with distortion `2`. -/
theorem exists_biLipschitz_diamondGraph_c0 :
    ∃ f : diamondGraph.Vert → C₀(ℕ, ℝ), Metric.IsBiLipschitzDistortion 2 f := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat diamondGraph.Vert
  let e : ℕ → C₀(ℕ, ℝ) := fun k ↦ ZeroAtInftyContinuousMap.single k (1 : ℝ)
  let f : diamondGraph.Vert → C₀(ℕ, ℝ) := fun u ↦
    if u = diamondGraph.bot then 0
    else if u = diamondGraph.top then (2 : ℝ) • e 0 else e 0 + e (enc u + 1)
  refine ⟨f, Metric.IsBiLipschitzDistortion.of_dist_bounds (a := 1 / 2) (b := 1)
    (by norm_num) (by norm_num) fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp
  have hbt : diamondGraph.bot ≠ diamondGraph.top := diamondGraph.bot_ne_top
  have hdist_bt : Dist.dist diamondGraph.bot diamondGraph.top = 2 := by
    rw [diamondGraph.dist_bot_top, height_diamondGraph]; norm_num
  have hbot : ∀ y : diamondGraph.Vert, y ≠ diamondGraph.bot →
      (1 / 2 : ℝ) * Dist.dist diamondGraph.bot y ≤ ‖f diamondGraph.bot - f y‖ ∧
        ‖f diamondGraph.bot - f y‖ ≤ 1 * Dist.dist diamondGraph.bot y := fun y hyb ↦ by
    by_cases hyt : y = diamondGraph.top
    · subst hyt
      have hf : ‖f diamondGraph.bot - f diamondGraph.top‖ = 2 := by
        simp [f, e, ZeroAtInftyContinuousMap.smul_single_one, ZeroAtInftyContinuousMap.norm_single]
      rw [hf, hdist_bt]; constructor <;> norm_num
    · have hd := (dist_poles_and_internal_of_height_two height_diamondGraph hyb hyt).1
      have hsub : f diamondGraph.bot - f y = -(e 0 + e (enc y + 1)) := by simp [f, hyb, hyt]
      have hf : ‖f diamondGraph.bot - f y‖ = 1 := by
        rw [hsub, norm_neg]; exact norm_single_add_single_eq_one (Nat.succ_ne_zero _).symm
      rw [hf, hd]; constructor <;> norm_num
  have htop : ∀ y : diamondGraph.Vert, y ≠ diamondGraph.bot → y ≠ diamondGraph.top →
      (1 / 2 : ℝ) * Dist.dist diamondGraph.top y ≤ ‖f diamondGraph.top - f y‖ ∧
        ‖f diamondGraph.top - f y‖ ≤ 1 * Dist.dist diamondGraph.top y := fun y hyb hyt ↦ by
    have hd := (dist_poles_and_internal_of_height_two height_diamondGraph hyb hyt).2
    have hsub : f diamondGraph.top - f y = e 0 - e (enc y + 1) := by
      simp only [f, hbt.symm, ↓reduceIte, hyb, hyt]; module
    have hf : ‖f diamondGraph.top - f y‖ = 1 := by
      rw [hsub]; exact norm_single_sub_single_eq_one (Nat.succ_ne_zero _).symm
    rw [hf, _root_.dist_comm, hd]; constructor <;> norm_num
  have hbound : (1 / 2 : ℝ) * Dist.dist u v ≤ ‖f u - f v‖ ∧ ‖f u - f v‖ ≤ 1 * Dist.dist u v := by
    by_cases hub : u = diamondGraph.bot
    · subst hub; exact hbot v (Ne.symm huv)
    · by_cases hvb : v = diamondGraph.bot
      · rw [hvb, _root_.dist_comm, norm_sub_rev]; exact hbot u hub
      · by_cases hut : u = diamondGraph.top
        · subst hut; exact htop v hvb (Ne.symm huv)
        · by_cases hvt : v = diamondGraph.top
          · rw [hvt, _root_.dist_comm, norm_sub_rev]; exact htop u hub hut
          · have hd1 : 1 ≤ Dist.dist u v := diamondGraph.dist_ge_one_of_ne huv
            have hd2 : Dist.dist u v ≤ 2 := by
              simpa [height_diamondGraph] using diamondGraph.dist_le_height u v
            have hsub : f u - f v = e (enc u + 1) - e (enc v + 1) := by
              simp only [f, hub, hut, hvb, hvt, ↓reduceIte]; abel
            have hf : ‖f u - f v‖ = 1 := by
              rw [hsub]; exact norm_single_sub_single_eq_one fun h ↦ huv (henc (Nat.succ.inj h))
            rw [hf]; constructor <;> linarith
  simpa [_root_.dist_eq_norm] using hbound

/-- No non-trivial countably branching bundle graph admits a bi-Lipschitz embedding into a
finite-dimensional real normed space. -/
theorem not_exists_biLipschitz_of_finiteDimensional
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] :
    ¬ ∃ (D : ℝ) (f : G.Vert → Y), Metric.IsBiLipschitzDistortion D f := by
  rintro ⟨D, f, hf⟩
  have hD : 1 ≤ D := hf.one_le
  have hinf : Infinite G.Vert := G.isNonTrivial_iff_infinite.mp hG
  rcases Metric.isBiLipschitzDistortion_iff.mp hf with ⟨c, hc, hdist⟩
  let R : ℝ := D * c * (G.height : ℝ)
  have hsub : Set.range f ⊆ Metric.closedBall (f G.bot) R := by
    rintro _ ⟨u, rfl⟩; rw [Metric.mem_closedBall, _root_.dist_comm]
    exact le_trans (hdist G.bot u).2
      (mul_le_mul_of_nonneg_left (G.dist_le_height G.bot u) (by positivity))
  have htb : TotallyBounded (Set.range f) :=
    (isCompact_closedBall (f G.bot) R).totallyBounded.subset hsub
  rcases Metric.totallyBounded_iff.mp htb (c / 2) (half_pos hc) with ⟨t, ht_fin, ht_cov⟩
  have hchoose : ∀ u : G.Vert, ∃ z : t, f u ∈ Metric.ball (z : Y) (c / 2) := fun u ↦ by
    rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_range_self u)) with ⟨z, hz, hball⟩
    exact ⟨⟨z, hz⟩, hball⟩
  choose g hg using hchoose
  have hg_inj : Function.Injective g := fun u v huv ↦ by
    by_contra hne
    have hsep : c ≤ Dist.dist (f u) (f v) := by
      have h1 := mul_le_mul_of_nonneg_left (G.dist_ge_one_of_ne hne) hc.le
      linarith [(hdist u v).1]
    have hgu : Dist.dist (f u) (g v : Y) < c / 2 := huv ▸ Metric.mem_ball.mp (hg u)
    have hgv : Dist.dist (f v) (g v : Y) < c / 2 := Metric.mem_ball.mp (hg v)
    have htri := _root_.dist_triangle (f u) (g v : Y) (f v)
    rw [_root_.dist_comm (g v : Y) (f v)] at htri
    linarith
  have : Finite t := ht_fin
  have : Finite G.Vert := Finite.of_injective g hg_inj
  exact not_finite G.Vert

/-- For any non-trivial countably branching bundle graph `G`, the family of iterated bundle graphs
`(G.iterated n)_{n ∈ ℕ}` does not equi-bi-Lipschitz embed into any finite-dimensional real normed
space `Y`. -/
theorem not_equiBiLipschitz_of_finiteDimensional
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] :
    ¬ NormedSpace.EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) Y := by
  rintro ⟨D, hD⟩
  rcases hD 0 with ⟨f, hf⟩
  exact not_exists_biLipschitz_of_finiteDimensional (G.iterated 0) (hG.iterated 0) Y ⟨D, f, hf⟩

/-- For every `n : ℕ`, the iterate `((parallel edge).iterated n).Vert` embeds isometrically
(hence with bi-Lipschitz distortion `1`) into $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isometry_parallel_edge_lp_two (n : ℕ) :
    ∃ f : ((SimpleGraph.BundleGraph.parallel .edge).iterated n).Vert → lp (fun _ : ℕ ↦ ℝ) 2,
      Isometry f := by
  let H := (SimpleGraph.BundleGraph.parallel .edge).iterated n
  have hH : H.height = 1 := by simp [H]
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let f : H.Vert → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ if u = H.bot then 0 else e₀
  refine ⟨f, Isometry.of_dist_eq fun u v ↦ ?_⟩
  have hbt : H.bot ≠ H.top := H.bot_ne_top
  have hd_bt : Dist.dist H.bot H.top = 1 := by rw [H.dist_bot_top, hH]; norm_num
  have hnorm_single : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  rcases vert_eq_bot_or_top_of_height_eq_one hH u with rfl | rfl <;>
    rcases vert_eq_bot_or_top_of_height_eq_one hH v with rfl | rfl
  · simp [f]
  · simp [f, hbt.symm, _root_.dist_eq_norm, hnorm_single, hd_bt]
  · simp [f, hbt.symm, _root_.dist_eq_norm, hnorm_single, _root_.dist_comm, hd_bt]
  · simp [f]

/-- The degenerate parallel single-edge bundle graph iterates
`((parallel edge).iterated n)_{n ∈ ℕ}` equi-bi-Lipschitz (in fact isometrically) embed into the
Hilbert space $\ell_2(\mathbb{N}, \mathbb{R})$, witnessing sharpness of `IsNonTrivial` in
Baudier et al.'s non-embeddability theorem. -/
theorem equiBiLipschitz_parallel_edge_lp_two :
    NormedSpace.EquiBiLipschitzEmbeds
      (fun n : ℕ ↦ ((SimpleGraph.BundleGraph.parallel .edge).iterated n).Vert)
      (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨1, fun n ↦
    let ⟨f, hf⟩ := exists_isometry_parallel_edge_lp_two n
    ⟨f, hf.isBiLipschitzDistortion⟩⟩

/-! ### 5. Asymptotic Midpoint Obstructions and Good $\ell_\infty$-Tree Embeddings -/

/-- **Baudier–Causey–Dilworth–Kutzarova–Randrianarivony–Schlumprecht–Zhang Non-Embeddability
Theorem** (F. Baudier, R. Causey, S. Dilworth, D. Kutzarova, N. L. Randrianarivony,
T. Schlumprecht, and S. Zhang, "On the geometry of the countably branching diamond graphs",
*J. Funct. Anal.* 273 (2017), no. 10, 3150–3199, Theorem 4.1): for every non-trivial countably
branching bundle graph `G`, the iterated family `(G.iterated n)_{n ∈ ℕ}` does not
equi-bi-Lipschitz embed into any asymptotically midpoint uniformly convex real normed space `X`. -/
theorem not_equiBiLipschitz_iterated_of_isAMUC
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : AsymptoticConvexity.IsAMUC ℝ X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial) :
    ¬ NormedSpace.EquiBiLipschitzEmbeds (fun n : ℕ ↦ (G.iterated n).Vert) X :=
  fun ⟨D, hD⟩ ↦ not_forall_biLipschitzDistortion_iterated_of_isAMUC hX G hG D hD

private lemma one_le_treeDepth_of_hasInternalBranching :
    {G : BundleGraph} → G.HasInternalBranching → 1 ≤ G.treeDepth
  | .edge, h => absurd h not_hasInternalBranching_edge
  | .series A B, h => by
      rw [treeDepth_series]
      rcases (hasInternalBranching_series A B).mp h with hA | hB
      · exact le_trans (one_le_treeDepth_of_hasInternalBranching hA) (le_max_left _ _)
      · exact le_trans (one_le_treeDepth_of_hasInternalBranching hB) (le_max_right _ _)
  | .parallel _, _ => by rw [treeDepth_parallel]; omega

/-- **Swift's Bundle-Graph Embedding Theorem** (A. Swift, "A coding of bundle graphs and their
embeddings into Banach spaces", *Mathematika* 64 (2018), no. 3, 847–874, Theorem 3.3): if a real
normed space `X` contains good $\ell_\infty$-trees of arbitrary height almost isometrically, then
every non-trivial countably branching bundle graph `G` bi-Lipschitz embeds into `X` with
distortion strictly less than `6 + ε` for every `ε > 0`. -/
theorem exists_biLipschitz_lt_six_add_of_hasAlmostIsometricGoodLpTrees_top
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : NormedSpace.HasAlmostIsometricGoodLpTrees ⊤ X)
    (G : SimpleGraph.BundleGraph) (hG : G.IsNonTrivial)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : ℝ) (f : G.Vert → X), D < 6 + ε ∧ Metric.IsBiLipschitzDistortion D f := by
  let N : ℕ := G.treeDepth
  have hN : 1 ≤ N :=
    one_le_treeDepth_of_hasInternalBranching (isNonTrivial_iff_hasInternalBranching.mp hG)
  have hGN : G.treeDepth ≤ N := le_rfl
  let δ : ℝ := min (1 / 2 : ℝ) (ε / 200)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 200 := min_le_right _ _
  obtain ⟨σ, x, hgood⟩ := NormedSpace.hasAlmostIsometricGoodLpTrees_iff.mp hX N hN δ hδ_pos
  rcases NormedSpace.isGoodLpTree_iff.mp hgood with
    ⟨hC₀, hD₀, hcompat_ord, hnorm, hbasic_seq, hbranch_eq⟩
  have hcompat : ∀ ⦃s t : {s : List ℕ // s.length ≤ N}⦄,
      s.val <+: t.val → s ≠ t → σ.symm s < σ.symm t :=
    fun s t hpref hne ↦ NormedSpace.isCompatibleTreeOrder_iff_symm_lt.mp hcompat_ord
      (NormedSpace.isTreeStrictAncestor_iff.mpr ⟨hpref, hne⟩)
  have hbasic : ∀ ⦃m k : ℕ⦄, m ≤ k → ∀ a : ℕ → ℝ,
      ‖∑ i ∈ Finset.range m, a i • x (σ i)‖ ≤
        (1 + δ) * ‖∑ i ∈ Finset.range k, a i • x (σ i)‖ :=
    NormedSpace.isBasicSequenceWith_iff.mp hbasic_seq
  have hbranch : ∀ (s : {s : List ℕ // s.length ≤ N}), s.val.length = N →
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A * B ≤ (1 + δ) ^ 2 ∧ ∀ a : Fin (N + 1) → ℝ,
        A⁻¹ * ‖∑ i, a i • WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ))‖ ≤
          ‖∑ i, a i • x ⟨s.val.take i.val, by have := s.property; simp; omega⟩‖ ∧
        ‖∑ i, a i • x ⟨s.val.take i.val, by have := s.property; simp; omega⟩‖ ≤
          B * ‖∑ i, a i • WithLp.toLp (⊤ : ℝ≥0∞) (Pi.single i (1 : ℝ))‖ := by
    intro s hs
    rcases NormedSpace.areEquivTuples_iff.mp (hbranch_eq s hs) with
      ⟨A, B, hA, hB, hAB, hbounds⟩
    exact ⟨A, B, hA, hB, hAB, hbounds⟩
  obtain ⟨f, hf⟩ :=
    exists_biLipschitz_of_goodLinftyTree hC₀ hD₀ σ x hcompat hnorm hbasic hbranch G hGN
  have hpow : (1 + δ) ^ 5 ≤ 1 + 16 * δ := by
    have hδ0 : 0 ≤ δ := hδ_pos.le
    have h2 : δ ^ 2 ≤ (1 / 2 : ℝ) * δ := by nlinarith
    have h3 : δ ^ 3 ≤ (1 / 4 : ℝ) * δ := by nlinarith
    have h4 : δ ^ 4 ≤ (1 / 8 : ℝ) * δ := by nlinarith
    have h5 : δ ^ 5 ≤ (1 / 16 : ℝ) * δ := by nlinarith
    linarith [show (1 + δ) ^ 5 = 1 + 5 * δ + 10 * δ ^ 2 + 10 * δ ^ 3 + 5 * δ ^ 4 + δ ^ 5 by ring]
  have hD_lt : 6 * (1 + δ) ^ 4 * (1 + δ) < 6 + ε := by
    have h6 : 6 * (1 + δ) ^ 4 * (1 + δ) = 6 * (1 + δ) ^ 5 := by ring
    linarith
  exact ⟨6 * (1 + δ) ^ 4 * (1 + δ), f, hD_lt, hf⟩

end SimpleGraph.BundleGraph

end
