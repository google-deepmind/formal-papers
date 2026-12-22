module

public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Transfinite Baire Zero-Set Hierarchy and Kuratowski–Srivastava Separation

This module develops the transfinite Baire zero-set, cozero-set, and ambiguous set hierarchies
($Z_\alpha(X)$, $CZ_\alpha(X)$, $\mathcal{A}_\alpha(X)$) indexed by `Ordinal.{0}` on arbitrary
topological spaces, establishes level-zero lattice closure, ordinal monotonicity, general lattice
and Boolean algebra closure, successor characterizations, and continuous preimage invariance, and
proves countable reduction and the Kuratowski–Srivastava separation theorem at every positive
ordinal level `1 ≤ α`.

## Main declarations

- `TopologicalSpace.BaireZeroSet`, `TopologicalSpace.BaireCozeroSet`,
  `TopologicalSpace.BaireAmbiguousSet`: transfinite Baire zero-set, cozero-set, and ambiguous
  pointclasses on any `[TopologicalSpace X]`, with characterizations at `0` and `0 < α`.
- `TopologicalSpace.BaireZeroSet.empty`, `TopologicalSpace.BaireZeroSet.univ`,
  `TopologicalSpace.BaireZeroSet.isClosed`, `TopologicalSpace.BaireZeroSet.isGδ`,
  `TopologicalSpace.BaireCozeroSet.isOpen`, `TopologicalSpace.BaireZeroSet.union`,
  `TopologicalSpace.BaireZeroSet.inter`, `TopologicalSpace.BaireZeroSet.iInter_nat`,
  `TopologicalSpace.BaireCozeroSet.iUnion_nat`: level-zero and general lattice/countable closures.
- `TopologicalSpace.BaireZeroSet.of_lt`, `TopologicalSpace.BaireCozeroSet.of_lt`,
  `TopologicalSpace.BaireZeroSet.of_le`, `TopologicalSpace.BaireCozeroSet.of_le`,
  `TopologicalSpace.BaireAmbiguousSet.of_le`: cumulative ordinal monotonicity.
- `TopologicalSpace.baireZeroSet_succ_iff`, `TopologicalSpace.baireCozeroSet_succ_iff`,
  `TopologicalSpace.BaireZeroSet.preimage`, `TopologicalSpace.BaireCozeroSet.preimage`,
  `TopologicalSpace.BaireAmbiguousSet.preimage`: successor characterizations and continuous
  preimage closure.
- `TopologicalSpace.exists_pairwise_disjoint_baireCozeroSet`,
  `TopologicalSpace.exists_baireAmbiguousSet_separating`: countable reduction in $CZ_\alpha(X)$ and
  Kuratowski–Srivastava separation of disjoint $Z_\alpha(X)$ sets by an ambiguous set in
  $\mathcal{A}_\alpha(X)$ for every `1 ≤ α`.

## References

* Waldemar Sieg, *An approximation form of the Kuratowski Extension Theorem for Baire-alpha
  functions final version*, arXiv:2307.05783 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace TopologicalSpace

/-! ### Transfinite Baire zero-set, cozero-set, and ambiguous hierarchies -/

section Defs

universe u

/-- The transfinite Baire zero-set class $Z_\alpha(X)$ (`BaireZeroSet α s`) on a topological space
`X`, indexed by `α : Ordinal.{0}`:
- At level `0`, `BaireZeroSet 0 s` holds iff `s = f ⁻¹' {0}` for some `f : C(X, ℝ)`.
- For `0 < α`, `BaireZeroSet α s` holds iff `s = ⋂ m : ℕ, ⋃ j : ℕ, W m j` where each `(W m j)ᶜ`
  lies in `BaireZeroSet (ξ m j)` for some `ξ m j < α`. -/
inductive BaireZeroSet {X : Type u} [TopologicalSpace X] : Ordinal.{0} → Set X → Prop where
  | zero {f : C(X, ℝ)} {s : Set X} (hs : s = f ⁻¹' {0}) : BaireZeroSet 0 s
  | pos {α : Ordinal.{0}} (hα : 0 < α) (ξ : ℕ → ℕ → Ordinal.{0}) (W : ℕ → ℕ → Set X)
      (hξ : ∀ m j, ξ m j < α) (hW : ∀ m j, BaireZeroSet (ξ m j) (W m j)ᶜ)
      {s : Set X} (hs : s = ⋂ m, ⋃ j, W m j) :
      BaireZeroSet α s

variable {X : Type u} [TopologicalSpace X]

/-- The transfinite Baire cozero-set class $CZ_\alpha(X)$ (`BaireCozeroSet α s`), defined as
`BaireZeroSet α sᶜ`. -/
def BaireCozeroSet (α : Ordinal.{0}) (s : Set X) : Prop :=
  BaireZeroSet α sᶜ

/-- Definitional unfolding of `BaireCozeroSet`. -/
theorem baireCozeroSet_def (α : Ordinal.{0}) (s : Set X) :
    BaireCozeroSet α s = BaireZeroSet α sᶜ :=
  rfl

@[grind =]
theorem baireCozeroSet_iff {α : Ordinal.{0}} {s : Set X} :
    BaireCozeroSet α s ↔ BaireZeroSet α sᶜ :=
  Iff.rfl

/-- The ambiguous Baire class $\mathcal{A}_\alpha(X) = Z_\alpha(X) \cap CZ_\alpha(X)$. -/
def BaireAmbiguousSet (α : Ordinal.{0}) (s : Set X) : Prop :=
  BaireZeroSet α s ∧ BaireCozeroSet α s

/-- Definitional unfolding of `BaireAmbiguousSet`. -/
theorem baireAmbiguousSet_def (α : Ordinal.{0}) (s : Set X) :
    BaireAmbiguousSet α s = (BaireZeroSet α s ∧ BaireCozeroSet α s) :=
  rfl

@[grind =]
theorem baireAmbiguousSet_iff {α : Ordinal.{0}} {s : Set X} :
    BaireAmbiguousSet α s ↔ BaireZeroSet α s ∧ BaireCozeroSet α s :=
  Iff.rfl

/-- First projection from `BaireAmbiguousSet` to `BaireZeroSet`. -/
theorem BaireAmbiguousSet.baireZeroSet {α : Ordinal.{0}} {s : Set X}
    (hs : BaireAmbiguousSet α s) : BaireZeroSet α s :=
  hs.1

/-- Second projection from `BaireAmbiguousSet` to `BaireCozeroSet`. -/
theorem BaireAmbiguousSet.baireCozeroSet {α : Ordinal.{0}} {s : Set X}
    (hs : BaireAmbiguousSet α s) : BaireCozeroSet α s :=
  hs.2

@[simp, grind =]
theorem baireCozeroSet_compl_iff {α : Ordinal.{0}} {s : Set X} :
    BaireCozeroSet α sᶜ ↔ BaireZeroSet α s := by
  rw [baireCozeroSet_iff, compl_compl]

@[simp, grind =]
theorem baireZeroSet_compl_iff {α : Ordinal.{0}} {s : Set X} :
    BaireZeroSet α sᶜ ↔ BaireCozeroSet α s :=
  Iff.rfl

@[simp, grind =]
theorem baireAmbiguousSet_compl_iff {α : Ordinal.{0}} {s : Set X} :
    BaireAmbiguousSet α sᶜ ↔ BaireAmbiguousSet α s := by
  rw [baireAmbiguousSet_iff, baireAmbiguousSet_iff, baireZeroSet_compl_iff,
    baireCozeroSet_compl_iff, and_comm]

/-- If `s` belongs to `BaireAmbiguousSet α`, then so does `sᶜ`. -/
theorem BaireAmbiguousSet.compl {α : Ordinal.{0}} {s : Set X} (hs : BaireAmbiguousSet α s) :
    BaireAmbiguousSet α sᶜ :=
  baireAmbiguousSet_compl_iff.mpr hs

/-- Characterization of `BaireZeroSet 0 s` as zero sets of continuous real-valued functions. -/
theorem baireZeroSet_zero_iff {s : Set X} :
    BaireZeroSet 0 s ↔ ∃ f : C(X, ℝ), s = f ⁻¹' {0} := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ↦ BaireZeroSet.zero hf⟩
  cases h with
  | zero hs => exact ⟨_, hs⟩
  | pos hα => exact (lt_irrefl 0 hα).elim

/-- Characterization of `BaireCozeroSet 0 s` as cozero sets `{x | f x ≠ 0}` of continuous maps. -/
theorem baireCozeroSet_zero_iff {s : Set X} :
    BaireCozeroSet 0 s ↔ ∃ f : C(X, ℝ), s = {x : X | f x ≠ 0} := by
  rw [baireCozeroSet_iff, baireZeroSet_zero_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩⟩
  · rw [← compl_compl s, hf]; ext x; simp
  · rw [hf]; ext x; simp

/-- Characterization of `BaireZeroSet α s` for `0 < α`. -/
theorem baireZeroSet_iff_of_pos {α : Ordinal.{0}} (hα : 0 < α) {s : Set X} :
    BaireZeroSet α s ↔
      ∃ (ξ : ℕ → ℕ → Ordinal.{0}) (W : ℕ → ℕ → Set X),
        (∀ m j, ξ m j < α) ∧ (∀ m j, BaireCozeroSet (ξ m j) (W m j)) ∧
          s = ⋂ m, ⋃ j, W m j := by
  refine ⟨fun h ↦ ?_, fun ⟨ξ, W, hξ, hW, hs⟩ ↦ BaireZeroSet.pos hα ξ W hξ hW hs⟩
  cases h with
  | zero => exact (ne_of_gt hα rfl).elim
  | pos _ ξ W hξ hW hs => exact ⟨ξ, W, hξ, hW, hs⟩

/-- Characterization of `BaireCozeroSet α s` for `0 < α`. -/
theorem baireCozeroSet_iff_of_pos {α : Ordinal.{0}} (hα : 0 < α) {s : Set X} :
    BaireCozeroSet α s ↔
      ∃ (ξ : ℕ → ℕ → Ordinal.{0}) (F : ℕ → ℕ → Set X),
        (∀ m j, ξ m j < α) ∧ (∀ m j, BaireZeroSet (ξ m j) (F m j)) ∧
          s = ⋃ m, ⋂ j, F m j := by
  rw [baireCozeroSet_iff, baireZeroSet_iff_of_pos hα]
  refine ⟨fun ⟨ξ, W, hξ, hW, hsc⟩ ↦ ⟨ξ, fun m j ↦ (W m j)ᶜ, hξ, ?_, ?_⟩,
    fun ⟨ξ, F, hξ, hF, hs⟩ ↦ ⟨ξ, fun m j ↦ (F m j)ᶜ, hξ, ?_, ?_⟩⟩
  · intro m j; exact baireZeroSet_compl_iff.mpr (hW m j)
  · rw [← compl_compl s, hsc, compl_iInter]; simp_rw [compl_iUnion]
  · intro m j; rw [baireCozeroSet_iff, compl_compl]; exact hF m j
  · rw [hs, compl_iUnion]; simp_rw [compl_iInter]

end Defs

/-! ### Level-zero lattice and $G_\delta$/$F_\sigma$ properties -/

section LevelZero

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Every level-zero zero set is closed. -/
theorem BaireZeroSet.isClosed {s : Set X} (hs : BaireZeroSet 0 s) : IsClosed s := by
  obtain ⟨f, rfl⟩ := baireZeroSet_zero_iff.mp hs
  exact isClosed_singleton.preimage f.continuous

/-- Every level-zero zero set is a $G_\delta$ set. -/
theorem BaireZeroSet.isGδ {s : Set X} (hs : BaireZeroSet 0 s) : IsGδ s := by
  obtain ⟨f, rfl⟩ := baireZeroSet_zero_iff.mp hs
  have heq : f ⁻¹' ({0} : Set ℝ) =
      ⋂ k : ℕ, f ⁻¹' Metric.ball (0 : ℝ) (((k : ℝ) + 1)⁻¹) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, Metric.mem_ball, Real.dist_eq, sub_zero]
    refine ⟨fun hx k ↦ by rw [hx, abs_zero]; positivity, fun hx ↦ abs_eq_zero.mp ?_⟩
    refine le_antisymm ?_ (abs_nonneg _)
    have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    exact ge_of_tendsto' hlim fun k ↦ (hx k).le
  rw [heq]
  exact .iInter_of_isOpen fun k ↦ Metric.isOpen_ball.preimage f.continuous

/-- Every level-zero cozero set is open. -/
theorem BaireCozeroSet.isOpen {s : Set X} (hs : BaireCozeroSet 0 s) : IsOpen s :=
  isClosed_compl_iff.mp (BaireZeroSet.isClosed (baireCozeroSet_iff.mp hs))

/-- The empty set belongs to `BaireZeroSet 0`. -/
theorem baireZeroSet_zero_empty : BaireZeroSet 0 (∅ : Set X) :=
  BaireZeroSet.zero (f := ContinuousMap.const X (1 : ℝ)) (by ext x; simp)

/-- The whole space belongs to `BaireZeroSet 0`. -/
theorem baireZeroSet_zero_univ : BaireZeroSet 0 (univ : Set X) :=
  BaireZeroSet.zero (f := ContinuousMap.const X (0 : ℝ)) (by ext x; simp)

/-- Level-zero zero sets are closed under binary union. -/
theorem BaireZeroSet.union_zero {s t : Set X} (hs : BaireZeroSet 0 s) (ht : BaireZeroSet 0 t) :
    BaireZeroSet 0 (s ∪ t) := by
  obtain ⟨f, rfl⟩ := baireZeroSet_zero_iff.mp hs
  obtain ⟨g, rfl⟩ := baireZeroSet_zero_iff.mp ht
  refine BaireZeroSet.zero (f := f * g) ?_
  ext x
  simp

/-- Level-zero zero sets are closed under `ℕ`-indexed intersections. -/
theorem BaireZeroSet.iInter_nat_zero {F : ℕ → Set X} (hF : ∀ n, BaireZeroSet 0 (F n)) :
    BaireZeroSet 0 (⋂ n, F n) := by
  choose f hf using fun n ↦ baireZeroSet_zero_iff.mp (hF n)
  let term : ℕ → X → ℝ := fun n x ↦ min |f n x| 1 * (1 / 2 / 2 ^ n)
  have hterm_norm (n : ℕ) (x : X) : ‖term n x‖ ≤ 1 / 2 / 2 ^ n := by
    have hnn : 0 ≤ min |f n x| 1 := le_min (abs_nonneg _) zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (min_le_right _ _)
  let g : C(X, ℝ) :=
    { toFun := fun x ↦ ∑' n, term n x
      continuous_toFun := continuous_tsum
        (fun n ↦ ((continuous_abs.comp (f n).continuous).min continuous_const).mul
          continuous_const)
        (summable_geometric_two' 1) hterm_norm }
  refine BaireZeroSet.zero (f := g) ?_
  ext x
  have hsum : Summable (fun n ↦ term n x) :=
    (summable_geometric_two' 1).of_norm_bounded (fun n ↦ hterm_norm n x)
  have hnonneg (n : ℕ) : 0 ≤ term n x :=
    mul_nonneg (le_min (abs_nonneg _) zero_le_one) (by positivity)
  simp only [hf, mem_iInter, mem_preimage, mem_singleton_iff, g, ContinuousMap.coe_mk]
  refine ⟨fun h ↦ by simp [term, h], fun h n ↦ ?_⟩
  have hle : term n x ≤ 0 := h ▸ hsum.le_tsum n fun j _ ↦ hnonneg j
  have hn : term n x = 0 := le_antisymm hle (hnonneg n)
  have hmin : min |f n x| 1 = 0 := (mul_eq_zero.mp hn).resolve_right (by positivity)
  rcases min_eq_iff.mp hmin with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact abs_eq_zero.mp h1
  · norm_num at h2

end LevelZero

/-! ### Cumulative monotonicity, general lattice closure, successor form, and preimages -/

section MonotonicityAndClosure

universe u
variable {X : Type u} [TopologicalSpace X]

private lemma baireZeroSet_zero_lt_pos {α : Ordinal.{0}} (hα : 0 < α) {s : Set X}
    (hs : BaireZeroSet 0 s) : BaireZeroSet α s := by
  obtain ⟨f, rfl⟩ := baireZeroSet_zero_iff.mp hs
  let W : ℕ → ℕ → Set X := fun m _ ↦ {x : X | |f x| < ((m : ℝ) + 1)⁻¹}
  have hW (m j : ℕ) : BaireCozeroSet 0 (W m j) := by
    rw [baireCozeroSet_zero_iff]
    refine ⟨⟨fun x ↦ max (((m : ℝ) + 1)⁻¹ - |f x|) 0, by fun_prop⟩, ?_⟩
    ext x
    simp [W]
  refine BaireZeroSet.pos hα (fun _ _ ↦ 0) W (fun _ _ ↦ hα) hW ?_
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_iUnion, W, exists_const,
    mem_ofPred_eq]
  refine ⟨fun hx m ↦ by rw [hx, abs_zero]; positivity, fun hx ↦ abs_eq_zero.mp ?_⟩
  refine le_antisymm ?_ (abs_nonneg _)
  have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact ge_of_tendsto' hlim fun m ↦ (hx m).le

/-- Strict ordinal monotonicity: for `ξ < α`, every set in `BaireZeroSet ξ` belongs to
`BaireZeroSet α`. -/
theorem BaireZeroSet.of_lt {ξ α : Ordinal.{0}} (hξα : ξ < α) {s : Set X}
    (hs : BaireZeroSet ξ s) : BaireZeroSet α s := by
  have hα : 0 < α := lt_of_le_of_lt (zero_le : 0 ≤ ξ) hξα
  cases hs with
  | zero h0 => exact baireZeroSet_zero_lt_pos hα (BaireZeroSet.zero h0)
  | pos _ η W hη hW hs =>
    exact BaireZeroSet.pos hα η W (fun m j ↦ lt_trans (hη m j) hξα) hW hs

/-- Strict ordinal monotonicity for cozero sets: for `ξ < α`, `BaireCozeroSet ξ s` implies
`BaireCozeroSet α s`. -/
theorem BaireCozeroSet.of_lt {ξ α : Ordinal.{0}} (hξα : ξ < α) {s : Set X}
    (hs : BaireCozeroSet ξ s) : BaireCozeroSet α s :=
  BaireZeroSet.of_lt hξα hs

/-- Cross-class inclusion: for `ξ < α`, both `BaireZeroSet ξ s` and `BaireCozeroSet ξ s` lie in
`BaireAmbiguousSet α s`. -/
theorem BaireZeroSet.baireAmbiguousSet_of_lt {ξ α : Ordinal.{0}} (hξα : ξ < α) {s : Set X}
    (hs : BaireZeroSet ξ s) : BaireAmbiguousSet α s := by
  have hα : 0 < α := lt_of_le_of_lt (zero_le : 0 ≤ ξ) hξα
  refine ⟨hs.of_lt hξα, ?_⟩
  rw [baireCozeroSet_iff]
  refine BaireZeroSet.pos hα (fun _ _ ↦ ξ) (fun _ _ ↦ sᶜ) (fun _ _ ↦ hξα)
    (fun _ _ ↦ by simpa using hs) ?_
  simp [iUnion_const, iInter_const]

/-- Cross-class inclusion from `BaireCozeroSet ξ` to `BaireAmbiguousSet α` for `ξ < α`. -/
theorem BaireCozeroSet.baireAmbiguousSet_of_lt {ξ α : Ordinal.{0}} (hξα : ξ < α) {s : Set X}
    (hs : BaireCozeroSet ξ s) : BaireAmbiguousSet α s :=
  baireAmbiguousSet_compl_iff.mp (BaireZeroSet.baireAmbiguousSet_of_lt hξα hs)

/-- Non-strict ordinal monotonicity for `BaireZeroSet`. -/
theorem BaireZeroSet.of_le {ξ α : Ordinal.{0}} (hξα : ξ ≤ α) {s : Set X}
    (hs : BaireZeroSet ξ s) : BaireZeroSet α s := by
  rcases eq_or_lt_of_le hξα with rfl | hlt
  · exact hs
  · exact hs.of_lt hlt

/-- Non-strict ordinal monotonicity for `BaireCozeroSet`. -/
theorem BaireCozeroSet.of_le {ξ α : Ordinal.{0}} (hξα : ξ ≤ α) {s : Set X}
    (hs : BaireCozeroSet ξ s) : BaireCozeroSet α s :=
  BaireZeroSet.of_le hξα hs

/-- Non-strict ordinal monotonicity for `BaireAmbiguousSet`. -/
theorem BaireAmbiguousSet.of_le {ξ α : Ordinal.{0}} (hξα : ξ ≤ α) {s : Set X}
    (hs : BaireAmbiguousSet ξ s) : BaireAmbiguousSet α s :=
  ⟨hs.1.of_le hξα, hs.2.of_le hξα⟩

/-- The empty set belongs to `BaireZeroSet α` for every `α`. -/
@[simp, grind .]
theorem BaireZeroSet.empty (α : Ordinal.{0}) : BaireZeroSet α (∅ : Set X) :=
  baireZeroSet_zero_empty.of_le (zero_le : 0 ≤ α)

/-- The whole space belongs to `BaireZeroSet α` for every `α`. -/
@[simp, grind .]
theorem BaireZeroSet.univ (α : Ordinal.{0}) : BaireZeroSet α (Set.univ : Set X) :=
  baireZeroSet_zero_univ.of_le (zero_le : 0 ≤ α)

/-- The empty set belongs to `BaireCozeroSet α` for every `α`. -/
@[simp, grind .]
theorem BaireCozeroSet.empty (α : Ordinal.{0}) : BaireCozeroSet α (∅ : Set X) := by
  rw [baireCozeroSet_iff, compl_empty]; exact BaireZeroSet.univ α

/-- The whole space belongs to `BaireCozeroSet α` for every `α`. -/
@[simp, grind .]
theorem BaireCozeroSet.univ (α : Ordinal.{0}) : BaireCozeroSet α (Set.univ : Set X) := by
  rw [baireCozeroSet_iff, compl_univ]; exact BaireZeroSet.empty α

/-- The empty set belongs to `BaireAmbiguousSet α` for every `α`. -/
@[simp, grind .]
theorem BaireAmbiguousSet.empty (α : Ordinal.{0}) : BaireAmbiguousSet α (∅ : Set X) :=
  ⟨BaireZeroSet.empty α, BaireCozeroSet.empty α⟩

/-- The whole space belongs to `BaireAmbiguousSet α` for every `α`. -/
@[simp, grind .]
theorem BaireAmbiguousSet.univ (α : Ordinal.{0}) : BaireAmbiguousSet α (Set.univ : Set X) :=
  ⟨BaireZeroSet.univ α, BaireCozeroSet.univ α⟩

/-- `BaireZeroSet α` is closed under binary unions for every ordinal `α`. -/
theorem BaireZeroSet.union {α : Ordinal.{0}} {s t : Set X}
    (hs : BaireZeroSet α s) (ht : BaireZeroSet α t) : BaireZeroSet α (s ∪ t) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact hs.union_zero ht
  · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
    obtain ⟨ξ₁, U, hξ₁, hU, rfl⟩ := (baireZeroSet_iff_of_pos hα).mp hs
    obtain ⟨ξ₂, V, hξ₂, hV, rfl⟩ := (baireZeroSet_iff_of_pos hα).mp ht
    let ξ : ℕ → ℕ → Ordinal.{0} := fun r l ↦
      if Even l then ξ₁ (Nat.unpair r).1 (l / 2) else ξ₂ (Nat.unpair r).2 (l / 2)
    let W : ℕ → ℕ → Set X := fun r l ↦
      if Even l then U (Nat.unpair r).1 (l / 2) else V (Nat.unpair r).2 (l / 2)
    refine BaireZeroSet.pos hα ξ W (fun r l ↦ ?_) (fun r l ↦ ?_) ?_
    · dsimp only [ξ]; split_ifs
      · exact hξ₁ _ _
      · exact hξ₂ _ _
    · dsimp only [ξ, W]; split_ifs
      · exact hU _ _
      · exact hV _ _
    · ext x
      simp only [mem_union, mem_iInter, mem_iUnion]
      refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h1 | h2
        · obtain ⟨j, hj⟩ := h1 (Nat.unpair r).1
          refine ⟨2 * j, ?_⟩
          simp [W, hj]
        · obtain ⟨j, hj⟩ := h2 (Nat.unpair r).2
          refine ⟨2 * j + 1, ?_⟩
          have hodd : ¬ Even (2 * j + 1) := by simp
          have hdiv : (2 * j + 1) / 2 = j := by omega
          simpa [W, hodd, hdiv] using hj
      · by_cases h1 : ∀ m, ∃ j, x ∈ U m j
        · exact Or.inl h1
        · push Not at h1
          obtain ⟨m₀, hm₀⟩ := h1
          refine Or.inr fun n ↦ ?_
          obtain ⟨l, hl⟩ := h (Nat.pair m₀ n)
          dsimp only [W] at hl
          rw [Nat.unpair_pair] at hl
          split_ifs at hl with hev
          · exact (hm₀ (l / 2) hl).elim
          · exact ⟨l / 2, hl⟩

/-- `BaireZeroSet α` is closed under `ℕ`-indexed intersections for every ordinal `α`. -/
theorem BaireZeroSet.iInter_nat {α : Ordinal.{0}} {F : ℕ → Set X}
    (hF : ∀ k, BaireZeroSet α (F k)) : BaireZeroSet α (⋂ k, F k) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact BaireZeroSet.iInter_nat_zero hF
  · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
    choose ξ W hξ hW hFeq using fun k ↦ (baireZeroSet_iff_of_pos hα).mp (hF k)
    refine BaireZeroSet.pos hα
      (fun n j ↦ ξ (Nat.unpair n).1 (Nat.unpair n).2 j)
      (fun n j ↦ W (Nat.unpair n).1 (Nat.unpair n).2 j)
      (fun n j ↦ hξ _ _ _) (fun n j ↦ hW _ _ _) ?_
    ext x
    simp only [mem_iInter, mem_iUnion]
    refine ⟨fun h n ↦ ?_, fun h k ↦ ?_⟩
    · have hk := h (Nat.unpair n).1
      rw [hFeq] at hk
      exact mem_iUnion.mp (mem_iInter.mp hk (Nat.unpair n).2)
    · rw [hFeq k, mem_iInter]
      intro m'
      obtain ⟨j, hj⟩ := h (Nat.pair k m')
      rw [Nat.unpair_pair] at hj
      exact mem_iUnion.mpr ⟨j, hj⟩

/-- `BaireCozeroSet α` is closed under binary intersections for every ordinal `α`. -/
theorem BaireCozeroSet.inter {α : Ordinal.{0}} {s t : Set X}
    (hs : BaireCozeroSet α s) (ht : BaireCozeroSet α t) : BaireCozeroSet α (s ∩ t) := by
  rw [baireCozeroSet_iff, compl_inter]
  exact BaireZeroSet.union hs ht

/-- `BaireCozeroSet α` is closed under `ℕ`-indexed unions for every ordinal `α`. -/
theorem BaireCozeroSet.iUnion_nat {α : Ordinal.{0}} {U : ℕ → Set X}
    (hU : ∀ k, BaireCozeroSet α (U k)) : BaireCozeroSet α (⋃ k, U k) := by
  rw [baireCozeroSet_iff, compl_iUnion]
  exact BaireZeroSet.iInter_nat hU

/-- `BaireZeroSet α` is closed under binary intersections for every ordinal `α`. -/
theorem BaireZeroSet.inter {α : Ordinal.{0}} {s t : Set X}
    (hs : BaireZeroSet α s) (ht : BaireZeroSet α t) : BaireZeroSet α (s ∩ t) := by
  have heq : s ∩ t = ⋂ n : ℕ, if n = 0 then s else t := by
    ext x
    simp only [mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨h1, h2⟩ n ↦ by split_ifs <;> assumption,
      fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
  rw [heq]
  exact BaireZeroSet.iInter_nat fun n ↦ by split_ifs <;> assumption

/-- `BaireCozeroSet α` is closed under binary unions for every ordinal `α`. -/
theorem BaireCozeroSet.union {α : Ordinal.{0}} {s t : Set X}
    (hs : BaireCozeroSet α s) (ht : BaireCozeroSet α t) : BaireCozeroSet α (s ∪ t) := by
  rw [baireCozeroSet_iff, compl_union]
  exact BaireZeroSet.inter hs ht

/-- `BaireAmbiguousSet α` is closed under binary unions. -/
theorem BaireAmbiguousSet.union {α : Ordinal.{0}} {s t : Set X}
    (hs : BaireAmbiguousSet α s) (ht : BaireAmbiguousSet α t) : BaireAmbiguousSet α (s ∪ t) :=
  ⟨hs.1.union ht.1, hs.2.union ht.2⟩

/-- `BaireAmbiguousSet α` is closed under binary intersections. -/
theorem BaireAmbiguousSet.inter {α : Ordinal.{0}} {s t : Set X}
    (hs : BaireAmbiguousSet α s) (ht : BaireAmbiguousSet α t) : BaireAmbiguousSet α (s ∩ t) :=
  ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩

/-- `BaireAmbiguousSet α` is closed under set differences. -/
theorem BaireAmbiguousSet.sdiff {α : Ordinal.{0}} {s t : Set X}
    (hs : BaireAmbiguousSet α s) (ht : BaireAmbiguousSet α t) : BaireAmbiguousSet α (s \ t) := by
  rw [Set.sdiff_eq]
  exact hs.inter ht.compl

/-- `BaireZeroSet α` is closed under arbitrary countable intersections. -/
theorem BaireZeroSet.iInter {ι : Sort*} [Countable ι] {α : Ordinal.{0}} {F : ι → Set X}
    (hF : ∀ i, BaireZeroSet α (F i)) : BaireZeroSet α (⋂ i, F i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hemp : (⋂ i, F i) = Set.univ :=
      eq_univ_of_forall fun x ↦ mem_iInter.mpr fun i ↦ hι.elim i
    rw [hemp]; exact BaireZeroSet.univ α
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have heq : (⋂ i, F i) = ⋂ n : ℕ, F (g n) := by
      ext x; simp only [mem_iInter]
      exact ⟨fun h n ↦ h (g n), fun h i ↦ let ⟨n, hn⟩ := hg i; hn ▸ h n⟩
    rw [heq]; exact BaireZeroSet.iInter_nat fun n ↦ hF (g n)

/-- `BaireCozeroSet α` is closed under arbitrary countable unions. -/
theorem BaireCozeroSet.iUnion {ι : Sort*} [Countable ι] {α : Ordinal.{0}} {U : ι → Set X}
    (hU : ∀ i, BaireCozeroSet α (U i)) : BaireCozeroSet α (⋃ i, U i) := by
  rw [baireCozeroSet_iff, compl_iUnion]
  exact BaireZeroSet.iInter hU

/-- Successor characterization of `BaireZeroSet (β + 1)`. -/
theorem baireZeroSet_succ_iff {β : Ordinal.{0}} {s : Set X} :
    BaireZeroSet (β + 1) s ↔
      ∃ E : ℕ → Set X, (∀ m, BaireCozeroSet β (E m)) ∧ s = ⋂ m, E m := by
  have hpos : 0 < β + 1 := lt_of_le_of_lt (zero_le : 0 ≤ β) (Order.lt_succ β)
  rw [baireZeroSet_iff_of_pos hpos]
  refine ⟨fun ⟨ξ, W, hξ, hW, hs⟩ ↦ ⟨fun m ↦ ⋃ j, W m j, fun m ↦ ?_, hs⟩,
    fun ⟨E, hE, hs⟩ ↦ ⟨fun _ _ ↦ β, fun m _ ↦ E m, fun _ _ ↦ Order.lt_succ β,
      fun m _ ↦ hE m, by simp [hs, iUnion_const]⟩⟩
  exact BaireCozeroSet.iUnion_nat fun j ↦
    (hW m j).of_le (Order.lt_succ_iff.mp (hξ m j))

/-- Successor characterization of `BaireCozeroSet (β + 1)`. -/
theorem baireCozeroSet_succ_iff {β : Ordinal.{0}} {s : Set X} :
    BaireCozeroSet (β + 1) s ↔
      ∃ F : ℕ → Set X, (∀ m, BaireZeroSet β (F m)) ∧ s = ⋃ m, F m := by
  rw [baireCozeroSet_iff, baireZeroSet_succ_iff]
  refine ⟨fun ⟨E, hE, hsc⟩ ↦ ⟨fun m ↦ (E m)ᶜ, fun m ↦ baireZeroSet_compl_iff.mpr (hE m), ?_⟩,
    fun ⟨F, hF, hs⟩ ↦ ⟨fun m ↦ (F m)ᶜ, fun m ↦ by simpa using hF m, ?_⟩⟩
  · rw [← compl_compl s, hsc, compl_iInter]
  · rw [hs, compl_iUnion]

/-- Continuous preimages preserve `BaireZeroSet α` at every ordinal `α`. -/
theorem BaireZeroSet.preimage {Y : Type*} [TopologicalSpace Y] {α : Ordinal.{0}}
    {s : Set Y} (hs : BaireZeroSet α s) {φ : X → Y} (hφ : Continuous φ) :
    BaireZeroSet α (φ ⁻¹' s) := by
  induction hs with
  | zero h0 =>
    rename_i f _
    refine BaireZeroSet.zero (f := f.comp ⟨φ, hφ⟩) ?_
    rw [h0]; rfl
  | pos hα ξ W hξ _ hs ih =>
    refine BaireZeroSet.pos hα ξ (fun m j ↦ φ ⁻¹' W m j) hξ (fun m j ↦ ?_) ?_
    · rw [← preimage_compl]; exact ih m j
    · rw [hs, preimage_iInter]; simp_rw [preimage_iUnion]

/-- Continuous preimages preserve `BaireCozeroSet α` at every ordinal `α`. -/
theorem BaireCozeroSet.preimage {Y : Type*} [TopologicalSpace Y] {α : Ordinal.{0}}
    {s : Set Y} (hs : BaireCozeroSet α s) {φ : X → Y} (hφ : Continuous φ) :
    BaireCozeroSet α (φ ⁻¹' s) := by
  rw [baireCozeroSet_iff, ← preimage_compl]
  exact BaireZeroSet.preimage hs hφ

/-- Continuous preimages preserve `BaireAmbiguousSet α` at every ordinal `α`. -/
theorem BaireAmbiguousSet.preimage {Y : Type*} [TopologicalSpace Y] {α : Ordinal.{0}}
    {s : Set Y} (hs : BaireAmbiguousSet α s) {φ : X → Y} (hφ : Continuous φ) :
    BaireAmbiguousSet α (φ ⁻¹' s) :=
  ⟨hs.1.preimage hφ, hs.2.preimage hφ⟩

end MonotonicityAndClosure

/-! ### Countable reduction and Kuratowski–Srivastava separation -/

section Separation

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Every set in `BaireCozeroSet α` (`1 ≤ α`) is a countable union of sets in
`BaireAmbiguousSet α`. -/
theorem BaireCozeroSet.exists_iUnion_baireAmbiguousSet {α : Ordinal.{0}} (hα : 1 ≤ α)
    {U : Set X} (hU : BaireCozeroSet α U) :
    ∃ A : ℕ → Set X, (∀ m, BaireAmbiguousSet α (A m)) ∧ U = ⋃ m, A m := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  obtain ⟨ξ, F, hξ, hF, hUeq⟩ := (baireCozeroSet_iff_of_pos hα0).mp hU
  let A : ℕ → Set X := fun m ↦ ⋂ j, F m j
  refine ⟨A, fun m ↦ ?_, hUeq⟩
  have hzero : BaireZeroSet α (A m) :=
    BaireZeroSet.iInter_nat fun j ↦ (hF m j).of_lt (hξ m j)
  have hcozero : BaireCozeroSet α (A m) := by
    rw [baireCozeroSet_iff_of_pos hα0]
    refine ⟨fun _ j ↦ ξ m j, fun _ j ↦ F m j, fun _ j ↦ hξ m j, fun _ j ↦ hF m j, ?_⟩
    simp [A, iUnion_const]
  exact ⟨hzero, hcozero⟩

private lemma baireAmbiguousSet_biUnion_range {α : Ordinal.{0}}
    {C : ℕ → Set X} (hC : ∀ i, BaireAmbiguousSet α (C i)) (k : ℕ) :
    BaireAmbiguousSet α (⋃ i ∈ Finset.range k, C i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    exact ih.union (hC k)

/-- **Countable Reduction Theorem for $CZ_\alpha(X)$**: for `1 ≤ α`, every sequence `(U n)` in
`BaireCozeroSet α` admits a pairwise disjoint shrinking `(U' n)` in `BaireCozeroSet α` with
`U' n ⊆ U n` and `⋃ n, U' n = ⋃ n, U n`. -/
theorem exists_pairwise_disjoint_baireCozeroSet {α : Ordinal.{0}} (hα : 1 ≤ α)
    {U : ℕ → Set X} (hU : ∀ n, BaireCozeroSet α (U n)) :
    ∃ U' : ℕ → Set X,
      (∀ n, BaireCozeroSet α (U' n)) ∧
      Pairwise (Disjoint on U') ∧
      (∀ n, U' n ⊆ U n) ∧
      ⋃ n, U' n = ⋃ n, U n := by
  classical
  choose A hA hUeq using fun n ↦ (hU n).exists_iUnion_baireAmbiguousSet hα
  let C : ℕ → Set X := fun k ↦ A (Nat.unpair k).1 (Nat.unpair k).2
  have hC (k : ℕ) : BaireAmbiguousSet α (C k) := hA _ _
  let D : ℕ → Set X := fun k ↦ C k \ ⋃ i ∈ Finset.range k, C i
  have hD (k : ℕ) : BaireAmbiguousSet α (D k) :=
    (hC k).sdiff (baireAmbiguousSet_biUnion_range hC k)
  let U' : ℕ → Set X := fun n ↦ ⋃ k ∈ {k : ℕ | (Nat.unpair k).1 = n}, D k
  refine ⟨U', fun n ↦ ?_, fun n₁ n₂ hne ↦ ?_, fun n x hx ↦ ?_, ?_⟩
  · dsimp only [U']
    rw [biUnion_eq_iUnion]
    exact BaireCozeroSet.iUnion fun k ↦ (hD k.val).2
  · change Disjoint (U' n₁) (U' n₂)
    rw [disjoint_left]
    rintro x hx₁ hx₂
    obtain ⟨k₁, hk₁n, hxD₁⟩ := mem_iUnion₂.mp hx₁
    obtain ⟨k₂, hk₂n, hxD₂⟩ := mem_iUnion₂.mp hx₂
    have hk12 : k₁ ≠ k₂ := fun h ↦
      hne (hk₁n.symm.trans ((congrArg (fun k ↦ (Nat.unpair k).1) h).trans hk₂n))
    rcases lt_or_gt_of_ne hk12 with hlt | hgt
    · exact hxD₂.2 (mem_iUnion₂.mpr ⟨k₁, Finset.mem_range.mpr hlt, hxD₁.1⟩)
    · exact hxD₁.2 (mem_iUnion₂.mpr ⟨k₂, Finset.mem_range.mpr hgt, hxD₂.1⟩)
  · obtain ⟨k, hkn, hxD⟩ := mem_iUnion₂.mp hx
    rw [hUeq n, mem_iUnion]
    refine ⟨(Nat.unpair k).2, ?_⟩
    have hkn' : (Nat.unpair k).1 = n := hkn
    have hCk : C k = A n (Nat.unpair k).2 := by simp [C, hkn']
    exact hCk ▸ hxD.1
  · refine Subset.antisymm (iUnion_subset fun n x hx ↦ ?_) (iUnion_subset fun n x hx ↦ ?_)
    · obtain ⟨k, hkn, hxD⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion.mpr ⟨n, ?_⟩
      rw [hUeq n, mem_iUnion]
      refine ⟨(Nat.unpair k).2, ?_⟩
      have hkn' : (Nat.unpair k).1 = n := hkn
      have hCk : C k = A n (Nat.unpair k).2 := by simp [C, hkn']
      exact hCk ▸ hxD.1
    · rw [hUeq n, mem_iUnion] at hx
      obtain ⟨j, hxj⟩ := hx
      have hex : ∃ k, x ∈ C k := ⟨Nat.pair n j, by simpa [C, Nat.unpair_pair] using hxj⟩
      let k₀ := Nat.find hex
      have hxk₀ : x ∈ C k₀ := Nat.find_spec hex
      have hxD₀ : x ∈ D k₀ := ⟨hxk₀, fun hlt ↦ by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hlt
        exact Nat.find_min hex (Finset.mem_range.mp hi) hxi⟩
      exact mem_iUnion.mpr ⟨(Nat.unpair k₀).1, mem_iUnion₂.mpr ⟨k₀, rfl, hxD₀⟩⟩

/-- **Kuratowski–Srivastava Separation Theorem**: for every ordinal `1 ≤ α` and any disjoint sets
`M, N` in `BaireZeroSet α`, there exists an ambiguous set `H` in `BaireAmbiguousSet α` such that
`M ⊆ H` and `Disjoint N H`. -/
theorem exists_baireAmbiguousSet_separating {α : Ordinal.{0}} (hα : 1 ≤ α)
    {M N : Set X} (hM : BaireZeroSet α M) (hN : BaireZeroSet α N) (hMN : Disjoint M N) :
    ∃ H : Set X, BaireAmbiguousSet α H ∧ M ⊆ H ∧ Disjoint N H := by
  have hMc : BaireCozeroSet α Mᶜ := baireCozeroSet_compl_iff.mpr hM
  have hNc : BaireCozeroSet α Nᶜ := baireCozeroSet_compl_iff.mpr hN
  let U : ℕ → Set X := fun n ↦ if n = 0 then Mᶜ else if n = 1 then Nᶜ else ∅
  obtain ⟨U', hU'c, hU'disj, hU'sub, hU'union⟩ := exists_pairwise_disjoint_baireCozeroSet hα
    (U := U) (fun n ↦ by dsimp only [U]; split_ifs; exacts [hMc, hNc, BaireCozeroSet.empty α])
  have hU'0_sub : U' 0 ⊆ Mᶜ := by simpa [U] using hU'sub 0
  have hU'1_sub : U' 1 ⊆ Nᶜ := by simpa [U] using hU'sub 1
  have hcov : U' 0 ∪ U' 1 = Set.univ := by
    have huniv : Mᶜ ∪ Nᶜ = Set.univ := by rw [← compl_inter, hMN.inter_eq, compl_empty]
    refine eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ ⋃ n, U' n := by
      rw [hU'union]
      rcases (mem_union x Mᶜ Nᶜ).mp (huniv.ge (mem_univ x)) with hxM | hxN
      · exact mem_iUnion.mpr ⟨0, by simpa [U] using hxM⟩
      · exact mem_iUnion.mpr ⟨1, by simpa [U] using hxN⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl hxn
    · rcases eq_or_ne n 1 with rfl | hn1
      · exact Or.inr hxn
      · exfalso
        have hemp := hU'sub n hxn
        simp [U, hn0, hn1] at hemp
  have hdisj01 : Disjoint (U' 0) (U' 1) := hU'disj (by decide : (0 : ℕ) ≠ 1)
  have hcompl : (U' 1)ᶜ = U' 0 := by
    ext x
    simp only [mem_compl_iff]
    refine ⟨fun hx1 ↦ ?_, fun hx0 hx1 ↦ disjoint_left.mp hdisj01 hx0 hx1⟩
    rcases (mem_union x (U' 0) (U' 1)).mp (hcov.ge (mem_univ x)) with hx0 | hx1'
    · exact hx0
    · exact (hx1 hx1').elim
  refine ⟨U' 1, ⟨?_, hU'c 1⟩, ?_, disjoint_left.mpr fun x hxN hx1 ↦ hU'1_sub hx1 hxN⟩
  · rw [← baireCozeroSet_compl_iff, hcompl]
    exact hU'c 0
  · intro x hxM
    by_contra hx1
    have hx0 : x ∈ U' 0 := by rw [← hcompl]; exact hx1
    exact hU'0_sub hx0 hxM

end Separation

end TopologicalSpace
