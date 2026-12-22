/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample
public import TauCeti.Analysis.Normed.Module.WeakDual.Basic
public import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Limited Sets, Bi-Limited Sets, and the Bourgain–Diestel Property

Limited sets, bi-limited sets, the Bourgain–Diestel property, and Bourgain–Diestel operators on
real and complex normed spaces, together with the separable and reflexive Gelfand–Phillips theorems.

## Main declarations

- `PaperLib.NormedSpace.IsLimited`, `PaperLib.NormedSpace.isLimited_def`,
  `PaperLib.NormedSpace.isLimited_iff`, `PaperLib.NormedSpace.isLimited_iff_forall_tendsto`,
  `PaperLib.NormedSpace.isLimited_empty`, `PaperLib.NormedSpace.isLimited_singleton`,
  `PaperLib.NormedSpace.IsLimited.subset`, `PaperLib.NormedSpace.IsLimited.isBounded`,
  `PaperLib.NormedSpace.IsLimited.image`, `PaperLib.NormedSpace.IsLimited.isBiLimited`,
  `PaperLib.NormedSpace.isLimited_of_totallyBounded`,
  `PaperLib.NormedSpace.isLimited_of_isCompact_closure`,
  `PaperLib.NormedSpace.isLimited_of_isCompact`, `PaperLib.NormedSpace.IsLimited.closure`,
  `PaperLib.NormedSpace.IsLimited.union`, `PaperLib.NormedSpace.IsLimited.add`,
  `PaperLib.NormedSpace.IsLimited.smul`, `PaperLib.NormedSpace.IsLimited.neg`.
- `PaperLib.NormedSpace.IsBiLimited`, `PaperLib.NormedSpace.isBiLimited_def`,
  `PaperLib.NormedSpace.isBiLimited_iff`, `PaperLib.NormedSpace.isBiLimited_iff_forall_tendsto`,
  `PaperLib.NormedSpace.isBiLimited_iff_isLimited_inclusionInDoubleDual`,
  `PaperLib.NormedSpace.isBiLimited_empty`, `PaperLib.NormedSpace.isBiLimited_singleton`,
  `PaperLib.NormedSpace.IsBiLimited.subset`, `PaperLib.NormedSpace.IsBiLimited.isBounded`,
  `PaperLib.NormedSpace.IsBiLimited.image`,
  `PaperLib.NormedSpace.isBiLimited_of_totallyBounded`,
  `PaperLib.NormedSpace.isBiLimited_of_isCompact_closure`,
  `PaperLib.NormedSpace.isBiLimited_of_isCompact`, `PaperLib.NormedSpace.IsBiLimited.closure`,
  `PaperLib.NormedSpace.IsBiLimited.union`, `PaperLib.NormedSpace.IsBiLimited.add`,
  `PaperLib.NormedSpace.IsBiLimited.smul`, `PaperLib.NormedSpace.IsBiLimited.neg`,
  `PaperLib.NormedSpace.IsBiLimited.isLimited_of_surjective_inclusionInDoubleDual`.
- `PaperLib.NormedSpace.HasBourgainDiestelProperty`,
  `PaperLib.NormedSpace.hasBourgainDiestelProperty_def`,
  `PaperLib.NormedSpace.hasBourgainDiestelProperty_iff`,
  `PaperLib.ContinuousLinearMap.IsBourgainDiestelOp`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_def`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_iff`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_comp_left`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_comp_right`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_add`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_smul`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_neg`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_zero`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_of_hasBourgainDiestelProperty_dom`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_of_hasBourgainDiestelProperty_codom`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_id_iff_hasBourgainDiestelProperty`.
- **Separable Gelfand–Phillips theorem**:
  `PaperLib.NormedSpace.IsLimited.isCompact_closure_of_separableSpace`,
  `PaperLib.NormedSpace.hasBourgainDiestelProperty_of_separableSpace`.
- **Reflexive Gelfand–Phillips theorem**:
  `PaperLib.NormedSpace.IsBiLimited.isCompact_closure_of_reflexive`,
  `PaperLib.NormedSpace.IsLimited.isCompact_closure_of_reflexive`,
  `PaperLib.NormedSpace.hasBourgainDiestelProperty_of_surjective_inclusionInDoubleDual`.
- Concrete non-vacuity and sharpness witnesses over `ℝ`:
  `PaperLib.NormedSpace.hasBourgainDiestelProperty_real`,
  `PaperLib.NormedSpace.isLimited_closedBall_real`,
  `PaperLib.NormedSpace.isBiLimited_closedBall_real`,
  `PaperLib.ContinuousLinearMap.isBourgainDiestelOp_id_real`,
  `PaperLib.NormedSpace.hasBourgainDiestelProperty_lp_two`,
  `PaperLib.NormedSpace.isLimited_nullSeq_range_lp_two`,
  `PaperLib.NormedSpace.not_isLimited_closedBall_lp_two`,
  `PaperLib.NormedSpace.not_isBiLimited_closedBall_lp_two`,
  `PaperLib.NormedSpace.exists_isCompact_not_isLimited_finiteSupportL2`.

## References

* Safak Alpay, Svetlana Gorokhova, Eduard Emelyanov, *Limitedly L-weakly compact operators*,
  arXiv:2306.16338 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology _root_.NormedSpace
open scoped BoundedContinuousFunction ENNReal Pointwise

namespace PaperLib

private lemma tendsto_toWeakDual_zero_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {f : ℕ → StrongDual 𝕜 X} :
    Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 0) ↔
      ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  rw [WeakDual.tendsto_iff_forall_eval_tendsto]
  rfl

private lemma exists_seq_dist_ge_of_not_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : ¬ TotallyBounded A) :
    ∃ ε > 0, ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ ∀ m n, m ≠ n → ε ≤ dist (u m) (u n) := by
  classical
  rw [Metric.totallyBounded_iff] at hA
  push Not at hA
  obtain ⟨ε, hε, hcov⟩ := hA
  have hAne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨x, hx, _⟩ := Set.not_subset.mp (hcov ∅ finite_empty)
    exact (hne ▸ hx).elim
  obtain ⟨a₀, ha₀⟩ := hAne
  have hstep : ∀ s : Finset X, ∃ x ∈ A, ∀ y ∈ s, ε ≤ dist x y := by
    intro s
    obtain ⟨x, hxA, hxnot⟩ := Set.not_subset.mp (hcov (s : Set X) s.finite_toSet)
    refine ⟨x, hxA, fun y hy ↦ ?_⟩
    by_contra hlt
    exact hxnot (mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr (not_le.mp hlt)⟩)
  let next : Finset X → X := fun s ↦ Classical.choose (hstep s)
  have hnext_mem (s : Finset X) : next s ∈ A := (Classical.choose_spec (hstep s)).1
  have hnext_dist (s : Finset X) : ∀ y ∈ s, ε ≤ dist (next s) y :=
    (Classical.choose_spec (hstep s)).2
  let S : ℕ → Finset X := Nat.rec ∅ (fun _ s ↦ insert (next s) s)
  let u : ℕ → X := fun n ↦ next (S n)
  have hmemS : ∀ {m n : ℕ}, m < n → u m ∈ S n := by
    intro m n hmn
    induction n with
    | zero => exact (Nat.not_lt_zero m hmn).elim
    | succ n ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
        · exact Finset.mem_insert_of_mem (ih hlt)
        · exact Finset.mem_insert_self (u m) (S m)
  refine ⟨ε, hε, u, fun n ↦ hnext_mem (S n), fun m n hmn ↦ ?_⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [dist_comm]
    exact hnext_dist (S n) (u m) (hmemS hlt)
  · exact hnext_dist (S m) (u n) (hmemS hgt)

namespace NormedSpace

/-! ### 1. Limited sets -/

section Limited

variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A subset `A` of a seminormed `𝕜`-space `X` is *limited* if it is norm-bounded and every
weak-$*$ null sequence in `StrongDual 𝕜 X` converges uniformly to `0` on `A`. -/
@[expose] def IsLimited (A : Set X) : Prop :=
  Bornology.IsBounded A ∧
    ∀ f : ℕ → StrongDual 𝕜 X,
      Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 0) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖f n x‖ < ε

variable {𝕜}

/-- Definitional unfolding for `PaperLib.NormedSpace.IsLimited`. -/
theorem isLimited_def (A : Set X) :
    IsLimited 𝕜 A =
      (Bornology.IsBounded A ∧
        ∀ f : ℕ → StrongDual 𝕜 X,
          Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 0) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖f n x‖ < ε) :=
  rfl

/-- Characterization of `PaperLib.NormedSpace.IsLimited`. -/
@[grind =]
theorem isLimited_iff {A : Set X} :
    IsLimited 𝕜 A ↔
      Bornology.IsBounded A ∧
        ∀ f : ℕ → StrongDual 𝕜 X,
          Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 0) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖f n x‖ < ε :=
  Iff.rfl

/-- Equivalent characterization of `PaperLib.NormedSpace.IsLimited` using pointwise null sequences
in `StrongDual 𝕜 X`. -/
theorem isLimited_iff_forall_tendsto {A : Set X} :
    IsLimited 𝕜 A ↔
      Bornology.IsBounded A ∧
        ∀ f : ℕ → StrongDual 𝕜 X, (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) →
          ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖f n x‖ < ε := by
  simp only [isLimited_iff, tendsto_toWeakDual_zero_iff]

variable (𝕜) in
/-- The empty set is limited. -/
theorem isLimited_empty : IsLimited 𝕜 (∅ : Set X) :=
  ⟨Bornology.isBounded_empty, fun _ _ _ _ ↦ ⟨0, fun _ _ _ hx ↦ hx.elim⟩⟩

variable (𝕜) in
/-- Every singleton set is limited. -/
theorem isLimited_singleton (x : X) : IsLimited 𝕜 ({x} : Set X) := by
  refine ⟨Bornology.isBounded_singleton, fun f hf ε hε ↦ ?_⟩
  rw [tendsto_toWeakDual_zero_iff] at hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hf x).norm (gt_mem_nhds (by simpa using hε)))
  exact ⟨N, fun n hn y hy ↦ hy ▸ hN n hn⟩

/-- Every subset of a limited set is limited. -/
theorem IsLimited.subset {A B : Set X} (hA : IsLimited 𝕜 A) (hBA : B ⊆ A) : IsLimited 𝕜 B :=
  ⟨hA.1.subset hBA, fun f hf ε hε ↦
    let ⟨N, hN⟩ := hA.2 f hf ε hε
    ⟨N, fun n hn x hx ↦ hN n hn x (hBA hx)⟩⟩

/-- Every limited set is norm-bounded. -/
theorem IsLimited.isBounded {A : Set X} (hA : IsLimited 𝕜 A) : Bornology.IsBounded A :=
  hA.1

/-- The image of a limited set under a continuous linear map is limited. -/
theorem IsLimited.image {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {A : Set X} (hA : IsLimited 𝕜 A) (T : X →L[𝕜] Y) : IsLimited 𝕜 (T '' A) := by
  refine ⟨T.lipschitzWith.isBounded_image hA.1, fun g hg ε hε ↦ ?_⟩
  have hcomp : Tendsto (fun n ↦ StrongDual.toWeakDual ((g n).comp T)) atTop (𝓝 0) := by
    rw [tendsto_toWeakDual_zero_iff] at hg ⊢
    exact fun x ↦ hg (T x)
  obtain ⟨N, hN⟩ := hA.2 (fun n ↦ (g n).comp T) hcomp ε hε
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  exact hN n hn x hx

/-- The norm closure of a limited set is limited. -/
theorem IsLimited.closure {A : Set X} (hA : IsLimited 𝕜 A) : IsLimited 𝕜 (closure A) := by
  refine ⟨hA.1.closure, fun f hf ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 f hf (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  have hclosed : IsClosed {y : X | ‖f n y‖ ≤ ε / 2} :=
    isClosed_Iic.preimage (f n).continuous.norm
  have hsub : A ⊆ {y : X | ‖f n y‖ ≤ ε / 2} := fun y hy ↦ (hN n hn y hy).le
  exact lt_of_le_of_lt (hclosed.closure_subset_iff.mpr hsub hx) (half_lt_self hε)

/-- The union of two limited sets is limited. -/
theorem IsLimited.union {A B : Set X} (hA : IsLimited 𝕜 A) (hB : IsLimited 𝕜 B) :
    IsLimited 𝕜 (A ∪ B) := by
  refine ⟨hA.1.union hB.1, fun f hf ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hA.2 f hf ε hε
  obtain ⟨N₂, hN₂⟩ := hB.2 f hf ε hε
  refine ⟨max N₁ N₂, fun n hn x hx ↦ ?_⟩
  rcases hx with hx | hx
  · exact hN₁ n (le_of_max_le_left hn) x hx
  · exact hN₂ n (le_of_max_le_right hn) x hx

/-- The Minkowski sum of two limited sets is limited. -/
theorem IsLimited.add {A B : Set X} (hA : IsLimited 𝕜 A) (hB : IsLimited 𝕜 B) :
    IsLimited 𝕜 (A + B) := by
  refine ⟨hA.1.add hB.1, fun f hf ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hA.2 f hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hB.2 f hf (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn z hz ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz
  calc ‖f n (x + y)‖ = ‖f n x + f n y‖ := by rw [map_add]
    _ ≤ ‖f n x‖ + ‖f n y‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN₁ n (le_of_max_le_left hn) x hx)
        (hN₂ n (le_of_max_le_right hn) y hy)
    _ = ε := add_halves ε

/-- A scalar multiple of a limited set is limited. -/
theorem IsLimited.smul {A : Set X} (hA : IsLimited 𝕜 A) (c : 𝕜) : IsLimited 𝕜 (c • A) := by
  have himg : c • A = (c • ContinuousLinearMap.id 𝕜 X) '' A := by ext x; simp [Set.mem_smul_set]
  exact himg ▸ hA.image (c • ContinuousLinearMap.id 𝕜 X)

/-- The negation of a limited set is limited. -/
theorem IsLimited.neg {A : Set X} (hA : IsLimited 𝕜 A) : IsLimited 𝕜 (-A) := by
  have himg : -A = (-ContinuousLinearMap.id 𝕜 X) '' A := by ext x; simp [Set.mem_neg]
  exact himg ▸ hA.image (-ContinuousLinearMap.id 𝕜 X)

variable (𝕜) in
/-- Every totally bounded subset of a Banach space is limited. -/
theorem isLimited_of_totallyBounded [CompleteSpace X] {A : Set X} (hA : TotallyBounded A) :
    IsLimited 𝕜 A := by
  refine ⟨hA.isBounded, fun f hf ε hε ↦ ?_⟩
  rw [tendsto_toWeakDual_zero_iff] at hf
  obtain ⟨M, hM⟩ := banach_steinhaus (g := f) fun x ↦ by
    obtain ⟨C, hC⟩ := (hf x).norm.bddAbove_range
    exact ⟨C, fun i ↦ hC ⟨i, rfl⟩⟩
  let M' : ℝ := max M 0 + 1
  have hM'pos : 0 < M' := by positivity
  have hleM' (n : ℕ) : ‖f n‖ ≤ M' :=
    (hM n).trans ((le_max_left M 0).trans (lt_add_one _).le)
  let δ : ℝ := ε / (2 * M')
  have hδ : 0 < δ := by positivity
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp hA δ hδ
  have hev : ∀ᶠ n in atTop, ∀ y ∈ htfin.toFinset, ‖f n y‖ < ε / 2 := by
    rw [Finset.eventually_all]
    intro y _
    exact (hf y).norm (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn x hxA ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hxA)
  rw [mem_ball, dist_eq_norm] at hxy
  have hfy : ‖f n y‖ < ε / 2 := hN n hn y (htfin.mem_toFinset.mpr hy)
  calc ‖f n x‖ = ‖f n (x - y) + f n y‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖f n (x - y)‖ + ‖f n y‖ := norm_add_le _ _
    _ ≤ ‖f n‖ * ‖x - y‖ + ‖f n y‖ := add_le_add ((f n).le_opNorm _) le_rfl
    _ < M' * δ + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ hfy
        exact (mul_le_mul_of_nonneg_right (hleM' n) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hxy.le hM'pos.le)
    _ = ε := by simp only [δ]; field_simp; ring

variable (𝕜) in
/-- Every relatively norm-compact subset of a Banach space is limited. -/
theorem isLimited_of_isCompact_closure [CompleteSpace X] {A : Set X}
    (hA : IsCompact (closure A)) : IsLimited 𝕜 A :=
  isLimited_of_totallyBounded 𝕜 (hA.totallyBounded.subset subset_closure)

variable (𝕜) in
/-- Every norm-compact subset of a Banach space is limited. -/
theorem isLimited_of_isCompact [CompleteSpace X] {A : Set X} (hA : IsCompact A) :
    IsLimited 𝕜 A :=
  isLimited_of_totallyBounded 𝕜 hA.totallyBounded

end Limited

/-! ### 2. Bi-limited sets -/

section BiLimited

variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A subset `A` of a seminormed `𝕜`-space `X` is *bi-limited* if it is norm-bounded and every
weak-$*$ null sequence in `StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))` converges uniformly to
`0` on `_root_.NormedSpace.inclusionInDoubleDual 𝕜 X '' A`. -/
@[expose] def IsBiLimited (A : Set X) : Prop :=
  Bornology.IsBounded A ∧
    ∀ Φ : ℕ → StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)),
      Tendsto (fun n ↦ StrongDual.toWeakDual (Φ n)) atTop (𝓝 0) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖Φ n (inclusionInDoubleDual 𝕜 X x)‖ < ε

variable {𝕜}

/-- Definitional unfolding for `PaperLib.NormedSpace.IsBiLimited`. -/
theorem isBiLimited_def (A : Set X) :
    IsBiLimited 𝕜 A =
      (Bornology.IsBounded A ∧
        ∀ Φ : ℕ → StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)),
          Tendsto (fun n ↦ StrongDual.toWeakDual (Φ n)) atTop (𝓝 0) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖Φ n (inclusionInDoubleDual 𝕜 X x)‖ < ε) :=
  rfl

/-- Characterization of `PaperLib.NormedSpace.IsBiLimited`. -/
@[grind =]
theorem isBiLimited_iff {A : Set X} :
    IsBiLimited 𝕜 A ↔
      Bornology.IsBounded A ∧
        ∀ Φ : ℕ → StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)),
          Tendsto (fun n ↦ StrongDual.toWeakDual (Φ n)) atTop (𝓝 0) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖Φ n (inclusionInDoubleDual 𝕜 X x)‖ < ε :=
  Iff.rfl

/-- Equivalent characterization of `PaperLib.NormedSpace.IsBiLimited` using pointwise null
sequences in the third dual. -/
theorem isBiLimited_iff_forall_tendsto {A : Set X} :
    IsBiLimited 𝕜 A ↔
      Bornology.IsBounded A ∧
        ∀ Φ : ℕ → StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)),
          (∀ Ψ : StrongDual 𝕜 (StrongDual 𝕜 X), Tendsto (fun n ↦ Φ n Ψ) atTop (𝓝 0)) →
            ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, ‖Φ n (inclusionInDoubleDual 𝕜 X x)‖ < ε := by
  simp only [isBiLimited_iff, tendsto_toWeakDual_zero_iff]

/-- A subset of `X` is bi-limited if and only if its canonical image in the bidual is limited. -/
theorem isBiLimited_iff_isLimited_inclusionInDoubleDual {A : Set X} :
    IsBiLimited 𝕜 A ↔ IsLimited 𝕜 (inclusionInDoubleDual 𝕜 X '' A) := by
  rw [isBiLimited_iff, isLimited_iff]
  have hbdd : Bornology.IsBounded (inclusionInDoubleDual 𝕜 X '' A) ↔ Bornology.IsBounded A := by
    refine ⟨fun h ↦ ?_, (inclusionInDoubleDual 𝕜 X).lipschitzWith.isBounded_image⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h
    refine isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx ↦ ?_⟩
    rw [← (inclusionInDoubleDualLi (E := X) 𝕜).norm_map x]
    exact hC _ (mem_image_of_mem _ hx)
  rw [hbdd]
  constructor
  · rintro ⟨hA, hΦ⟩
    refine ⟨hA, fun Φ h0 ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hΦ Φ h0 ε hε
    exact ⟨N, fun n hn y hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact hN n hn x hx⟩
  · rintro ⟨hA, hΦ⟩
    refine ⟨hA, fun Φ h0 ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hΦ Φ h0 ε hε
    exact ⟨N, fun n hn x hx ↦ hN n hn _ (mem_image_of_mem _ hx)⟩

/-- Every limited set is bi-limited. -/
theorem IsLimited.isBiLimited {A : Set X} (hA : IsLimited 𝕜 A) : IsBiLimited 𝕜 A := by
  rw [isBiLimited_iff_isLimited_inclusionInDoubleDual]
  exact hA.image (inclusionInDoubleDual 𝕜 X)

variable (𝕜) in
/-- The empty set is bi-limited. -/
theorem isBiLimited_empty : IsBiLimited 𝕜 (∅ : Set X) :=
  (isLimited_empty 𝕜).isBiLimited

variable (𝕜) in
/-- Every singleton set is bi-limited. -/
theorem isBiLimited_singleton (x : X) : IsBiLimited 𝕜 ({x} : Set X) :=
  (isLimited_singleton 𝕜 x).isBiLimited

/-- Every subset of a bi-limited set is bi-limited. -/
theorem IsBiLimited.subset {A B : Set X} (hA : IsBiLimited 𝕜 A) (hBA : B ⊆ A) :
    IsBiLimited 𝕜 B := by
  rw [isBiLimited_iff_isLimited_inclusionInDoubleDual] at hA ⊢
  exact hA.subset (image_mono hBA)

/-- Every bi-limited set is norm-bounded. -/
theorem IsBiLimited.isBounded {A : Set X} (hA : IsBiLimited 𝕜 A) : Bornology.IsBounded A :=
  hA.1

/-- The image of a bi-limited set under a continuous linear map is bi-limited. -/
theorem IsBiLimited.image {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {A : Set X} (hA : IsBiLimited 𝕜 A) (T : X →L[𝕜] Y) : IsBiLimited 𝕜 (T '' A) := by
  rw [isBiLimited_iff_isLimited_inclusionInDoubleDual] at hA ⊢
  let Tstar : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X := ContinuousLinearMap.precomp 𝕜 T
  let Tstarstar : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
    ContinuousLinearMap.precomp 𝕜 Tstar
  have himg : inclusionInDoubleDual 𝕜 Y '' (T '' A) =
      Tstarstar '' (inclusionInDoubleDual 𝕜 X '' A) := by
    ext Ψ
    simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [himg]
  exact hA.image Tstarstar

/-- The norm closure of a bi-limited set is bi-limited. -/
theorem IsBiLimited.closure {A : Set X} (hA : IsBiLimited 𝕜 A) : IsBiLimited 𝕜 (closure A) := by
  rw [isBiLimited_iff_isLimited_inclusionInDoubleDual] at hA ⊢
  exact hA.closure.subset (inclusionInDoubleDual 𝕜 X).continuous.continuousOn.image_closure

/-- The union of two bi-limited sets is bi-limited. -/
theorem IsBiLimited.union {A B : Set X} (hA : IsBiLimited 𝕜 A) (hB : IsBiLimited 𝕜 B) :
    IsBiLimited 𝕜 (A ∪ B) := by
  rw [isBiLimited_iff_isLimited_inclusionInDoubleDual] at hA hB ⊢
  rw [image_union]
  exact hA.union hB

/-- The Minkowski sum of two bi-limited sets is bi-limited. -/
theorem IsBiLimited.add {A B : Set X} (hA : IsBiLimited 𝕜 A) (hB : IsBiLimited 𝕜 B) :
    IsBiLimited 𝕜 (A + B) := by
  rw [isBiLimited_iff_isLimited_inclusionInDoubleDual] at hA hB ⊢
  have himg : inclusionInDoubleDual 𝕜 X '' (A + B) =
      inclusionInDoubleDual 𝕜 X '' A + inclusionInDoubleDual 𝕜 X '' B := by
    ext Ψ
    simp only [mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (map_add _ _ _).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, map_add _ _ _⟩
  rw [himg]
  exact hA.add hB

/-- A scalar multiple of a bi-limited set is bi-limited. -/
theorem IsBiLimited.smul {A : Set X} (hA : IsBiLimited 𝕜 A) (c : 𝕜) : IsBiLimited 𝕜 (c • A) := by
  have himg : c • A = (c • ContinuousLinearMap.id 𝕜 X) '' A := by ext x; simp [Set.mem_smul_set]
  exact himg ▸ hA.image (c • ContinuousLinearMap.id 𝕜 X)

/-- The negation of a bi-limited set is bi-limited. -/
theorem IsBiLimited.neg {A : Set X} (hA : IsBiLimited 𝕜 A) : IsBiLimited 𝕜 (-A) := by
  have himg : -A = (-ContinuousLinearMap.id 𝕜 X) '' A := by ext x; simp [Set.mem_neg]
  exact himg ▸ hA.image (-ContinuousLinearMap.id 𝕜 X)

variable (𝕜) in
/-- Every totally bounded subset of a seminormed space is bi-limited (without assuming completeness
of `X`, since the bidual `StrongDual 𝕜 (StrongDual 𝕜 X)` is complete). -/
theorem isBiLimited_of_totallyBounded {A : Set X} (hA : TotallyBounded A) : IsBiLimited 𝕜 A := by
  rw [isBiLimited_iff_isLimited_inclusionInDoubleDual]
  exact isLimited_of_totallyBounded 𝕜 (hA.image (inclusionInDoubleDual 𝕜 X).uniformContinuous)

variable (𝕜) in
/-- Every relatively norm-compact subset of a seminormed space is bi-limited. -/
theorem isBiLimited_of_isCompact_closure {A : Set X} (hA : IsCompact (closure A)) :
    IsBiLimited 𝕜 A :=
  isBiLimited_of_totallyBounded 𝕜 (hA.totallyBounded.subset subset_closure)

variable (𝕜) in
/-- Every norm-compact subset of a seminormed space is bi-limited. -/
theorem isBiLimited_of_isCompact {A : Set X} (hA : IsCompact A) : IsBiLimited 𝕜 A :=
  isBiLimited_of_totallyBounded 𝕜 hA.totallyBounded

/-- In a reflexive seminormed space, every bi-limited set is limited. -/
theorem IsBiLimited.isLimited_of_surjective_inclusionInDoubleDual {A : Set X}
    (hA : IsBiLimited 𝕜 A) (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) :
    IsLimited 𝕜 A := by
  refine ⟨hA.1, fun f hf ε hε ↦ ?_⟩
  rw [tendsto_toWeakDual_zero_iff] at hf
  let Φ : ℕ → StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    fun n ↦ inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X) (f n)
  have hΦ : Tendsto (fun n ↦ StrongDual.toWeakDual (Φ n)) atTop (𝓝 0) := by
    rw [tendsto_toWeakDual_zero_iff]
    intro Ψ
    obtain ⟨x, rfl⟩ := hX Ψ
    simpa [Φ] using hf x
  obtain ⟨N, hN⟩ := hA.2 Φ hΦ ε hε
  exact ⟨N, fun n hn x hx ↦ by simpa [Φ] using hN n hn x hx⟩

end BiLimited

/-! ### 3. Bourgain–Diestel property and Bourgain–Diestel operators -/

section BourgainDiestel

variable (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A seminormed `𝕜`-space `X` has the **Bourgain–Diestel property** if every limited subset of
`X` is relatively weakly compact. -/
class HasBourgainDiestelProperty : Prop where
  /-- Every limited subset of `X` has compact closure in `WeakSpace 𝕜 X`. -/
  isCompact_closure_toWeakSpace_of_isLimited :
    ∀ ⦃A : Set X⦄, IsLimited 𝕜 A → IsCompact (closure (toWeakSpace 𝕜 X '' A))

/-- Propositional equality unfolding `PaperLib.NormedSpace.HasBourgainDiestelProperty`. -/
theorem hasBourgainDiestelProperty_def :
    HasBourgainDiestelProperty 𝕜 X =
      (∀ ⦃A : Set X⦄, IsLimited 𝕜 A → IsCompact (closure (toWeakSpace 𝕜 X '' A))) :=
  propext ⟨fun h ↦ h.isCompact_closure_toWeakSpace_of_isLimited, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.NormedSpace.HasBourgainDiestelProperty`. -/
@[grind =]
theorem hasBourgainDiestelProperty_iff :
    HasBourgainDiestelProperty 𝕜 X ↔
      ∀ ⦃A : Set X⦄, IsLimited 𝕜 A → IsCompact (closure (toWeakSpace 𝕜 X '' A)) :=
  ⟨fun h ↦ h.isCompact_closure_toWeakSpace_of_isLimited, fun h ↦ ⟨h⟩⟩

end BourgainDiestel

end NormedSpace

namespace ContinuousLinearMap

section BourgainDiestelOp

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- A continuous linear operator `T : X →L[𝕜] Y` is a **Bourgain–Diestel operator** if it maps
every limited subset of `X` to a relatively weakly compact subset of `Y`. -/
@[expose] def IsBourgainDiestelOp (T : X →L[𝕜] Y) : Prop :=
  ∀ ⦃A : Set X⦄, NormedSpace.IsLimited 𝕜 A → IsCompact (closure (toWeakSpace 𝕜 Y '' (T '' A)))

/-- Definitional unfolding for `PaperLib.ContinuousLinearMap.IsBourgainDiestelOp`. -/
theorem isBourgainDiestelOp_def (T : X →L[𝕜] Y) :
    IsBourgainDiestelOp T =
      (∀ ⦃A : Set X⦄, NormedSpace.IsLimited 𝕜 A →
        IsCompact (closure (toWeakSpace 𝕜 Y '' (T '' A)))) :=
  rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsBourgainDiestelOp`. -/
@[grind =]
theorem isBourgainDiestelOp_iff (T : X →L[𝕜] Y) :
    IsBourgainDiestelOp T ↔
      ∀ ⦃A : Set X⦄, NormedSpace.IsLimited 𝕜 A →
        IsCompact (closure (toWeakSpace 𝕜 Y '' (T '' A))) :=
  Iff.rfl

/-- Left composition with a continuous linear map preserves Bourgain–Diestel operators. -/
theorem isBourgainDiestelOp_comp_left (S : Y →L[𝕜] Z) {T : X →L[𝕜] Y}
    (hT : IsBourgainDiestelOp T) : IsBourgainDiestelOp (S.comp T) := by
  intro A hA
  refine ((hT hA).image (WeakSpace.map S).continuous).closure_of_subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨toWeakSpace 𝕜 Y (T x), subset_closure ⟨T x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

/-- Right composition with a continuous linear map preserves Bourgain–Diestel operators. -/
theorem isBourgainDiestelOp_comp_right {T : Y →L[𝕜] Z} (hT : IsBourgainDiestelOp T)
    (S : X →L[𝕜] Y) : IsBourgainDiestelOp (T.comp S) := by
  intro A hA
  have himg : (T.comp S) '' A = T '' (S '' A) := by
    ext z
    simp
  rw [himg]
  exact hT (hA.image S)

/-- The sum of two Bourgain–Diestel operators is a Bourgain–Diestel operator. -/
theorem isBourgainDiestelOp_add {S T : X →L[𝕜] Y} (hS : IsBourgainDiestelOp S)
    (hT : IsBourgainDiestelOp T) : IsBourgainDiestelOp (S + T) := by
  intro A hA
  refine ((hS hA).add (hT hA)).closure_of_subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨toWeakSpace 𝕜 Y (S x), subset_closure ⟨S x, ⟨x, hx, rfl⟩, rfl⟩,
    toWeakSpace 𝕜 Y (T x), subset_closure ⟨T x, ⟨x, hx, rfl⟩, rfl⟩,
    (map_add (toWeakSpace 𝕜 Y) (S x) (T x)).symm⟩

/-- A scalar multiple of a Bourgain–Diestel operator is a Bourgain–Diestel operator. -/
theorem isBourgainDiestelOp_smul (c : 𝕜) {T : X →L[𝕜] Y} (hT : IsBourgainDiestelOp T) :
    IsBourgainDiestelOp (c • T) := by
  have heq : c • T = (c • _root_.ContinuousLinearMap.id 𝕜 Y).comp T := by
    ext x
    simp
  rw [heq]
  exact isBourgainDiestelOp_comp_left (c • _root_.ContinuousLinearMap.id 𝕜 Y) hT

/-- The negation of a Bourgain–Diestel operator is a Bourgain–Diestel operator. -/
theorem isBourgainDiestelOp_neg {T : X →L[𝕜] Y} (hT : IsBourgainDiestelOp T) :
    IsBourgainDiestelOp (-T) := by
  simpa using isBourgainDiestelOp_smul (-1 : 𝕜) hT

/-- The zero operator is a Bourgain–Diestel operator. -/
theorem isBourgainDiestelOp_zero : IsBourgainDiestelOp (0 : X →L[𝕜] Y) := by
  intro A _
  refine (isCompact_singleton (x := (0 : WeakSpace 𝕜 Y))).closure_of_subset ?_
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
  simp

/-- Every continuous linear operator out of a space with the Bourgain–Diestel property is a
Bourgain–Diestel operator. -/
theorem isBourgainDiestelOp_of_hasBourgainDiestelProperty_dom
    (hX : NormedSpace.HasBourgainDiestelProperty 𝕜 X) (T : X →L[𝕜] Y) :
    IsBourgainDiestelOp T := by
  intro A hA
  have hcomp := hX.isCompact_closure_toWeakSpace_of_isLimited hA
  refine (hcomp.image (WeakSpace.map T).continuous).closure_of_subset ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨toWeakSpace 𝕜 X x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

/-- Every continuous linear operator into a space with the Bourgain–Diestel property is a
Bourgain–Diestel operator. -/
theorem isBourgainDiestelOp_of_hasBourgainDiestelProperty_codom
    (hY : NormedSpace.HasBourgainDiestelProperty 𝕜 Y) (T : X →L[𝕜] Y) :
    IsBourgainDiestelOp T :=
  fun _ hA ↦ hY.isCompact_closure_toWeakSpace_of_isLimited (hA.image T)

/-- The identity operator on `X` is a Bourgain–Diestel operator if and only if `X` has the
Bourgain–Diestel property. -/
theorem isBourgainDiestelOp_id_iff_hasBourgainDiestelProperty :
    IsBourgainDiestelOp (_root_.ContinuousLinearMap.id 𝕜 X) ↔
      NormedSpace.HasBourgainDiestelProperty 𝕜 X := by
  simp [isBourgainDiestelOp_iff, NormedSpace.hasBourgainDiestelProperty_iff]

end BourgainDiestelOp

end ContinuousLinearMap

/-! ### 4. Separable and reflexive Gelfand–Phillips theorems -/

namespace NormedSpace

section SeparableGelfandPhillips

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [TopologicalSpace.SeparableSpace X]

/-- **Separable Gelfand–Phillips theorem**: in a separable Banach space over `ℝ` or `ℂ`, every
limited set is relatively norm-compact. -/
theorem IsLimited.isCompact_closure_of_separableSpace {A : Set X} (hA : IsLimited 𝕜 A) :
    IsCompact (_root_.closure A) := by
  let B : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1
  let ι : X →ₗᵢ[𝕜] (B →ᵇ 𝕜) :=
    { toFun x := BoundedContinuousFunction.mkOfCompact (WeakDual.evalClosedBall 1 x)
      map_add' x y := by
        ext φ
        simp
      map_smul' c x := by
        ext φ
        simp
      norm_map' x := by
        change ‖BoundedContinuousFunction.mkOfCompact (WeakDual.evalClosedBall 1 x)‖ = ‖x‖
        rw [BoundedContinuousFunction.norm_mkOfCompact]
        refine le_antisymm ?_ ?_
        · exact ((WeakDual.evalClosedBall (𝕜 := 𝕜) (E := X) 1).le_of_opNorm_le
            ((WeakDual.norm_evalClosedBall_le (𝕜 := 𝕜) (E := X) 1).trans_eq
              (max_eq_left zero_le_one)) x).trans_eq (one_mul _)
        · obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 x
          let φ : B := ⟨StrongDual.toWeakDual g, by simpa [B] using hg_norm⟩
          calc ‖x‖ = ‖(‖x‖ : 𝕜)‖ := by simp
            _ = ‖g x‖ := by rw [hgx]
            _ = ‖WeakDual.evalClosedBall 1 x φ‖ := by simp [φ]
            _ ≤ ‖WeakDual.evalClosedBall 1 x‖ := ContinuousMap.norm_coe_le_norm _ _ }
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA.1
  have hS : IsCompact (Metric.closedBall (0 : 𝕜) (max R 0)) := isCompact_closedBall 0 (max R 0)
  have hι_eval (z : X) (ψ : B) : ι z ψ = (WeakDual.toStrongDual ψ.val) z := by
    change BoundedContinuousFunction.mkOfCompact (WeakDual.evalClosedBall 1 z) ψ =
      (WeakDual.toStrongDual ψ.val) z
    rw [BoundedContinuousFunction.mkOfCompact_apply, WeakDual.evalClosedBall_apply_apply]
    exact (WeakDual.toStrongDual_apply ψ.val z).symm
  have hin : ∀ (f : B →ᵇ 𝕜) (φ : B), f ∈ ι '' A → f φ ∈ Metric.closedBall (0 : 𝕜) (max R 0) := by
    rintro _ φ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc ‖ι x φ‖ = ‖WeakDual.toStrongDual φ.val x‖ := by rw [hι_eval]
      _ ≤ ‖WeakDual.toStrongDual φ.val‖ * ‖x‖ := (WeakDual.toStrongDual φ.val).le_opNorm x
      _ ≤ 1 * max R 0 := by
          gcongr
          · exact mem_closedBall_zero_iff.mp φ.property
          · exact (hR x hx).trans (le_max_left R 0)
      _ = max R 0 := one_mul _
  have hequi : Equicontinuous ((↑) : (ι '' A) → B → 𝕜) := by
    have : TopologicalSpace.MetrizableSpace B :=
      WeakDual.metrizable_of_isCompact 𝕜 X B (WeakDual.isCompact_closedBall 0 1)
    intro φ₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    by_contra hfail
    obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 φ₀)
    have hstep (n : ℕ) : ∃ φ ∈ U n, ∃ f ∈ ι '' A, ε ≤ dist (f φ₀) (f φ) := by
      by_contra hnone
      push Not at hnone
      apply hfail
      filter_upwards [hU.mem n] with φ hφ f
      exact hnone φ hφ f.val f.property
    choose φ hφU f hfmem hdist using hstep
    have hx_ex : ∀ n : ℕ, ∃ x ∈ A, ε ≤ ‖(WeakDual.toStrongDual (φ n).val -
        WeakDual.toStrongDual φ₀.val) x‖ := fun n ↦ by
      obtain ⟨x, hxA, hfx⟩ := hfmem n
      refine ⟨x, hxA, ?_⟩
      have hsub : (WeakDual.toStrongDual (φ n).val - WeakDual.toStrongDual φ₀.val) x =
          ι x (φ n) - ι x φ₀ := by
        simp [hι_eval]
      rw [hsub, ← dist_eq_norm, dist_comm, hfx]
      exact hdist n
    choose x hxA hx_ge using hx_ex
    have hφlim : Tendsto φ atTop (𝓝 φ₀) := hU.tendsto hφU
    have hweak : Tendsto (fun n ↦ StrongDual.toWeakDual
        (WeakDual.toStrongDual (φ n).val - WeakDual.toStrongDual φ₀.val)) atTop (𝓝 0) := by
      rw [tendsto_toWeakDual_zero_iff]
      intro z
      have hcont : Continuous fun ψ : B ↦ (ψ.val : WeakDual 𝕜 X) z :=
        WeakDual.continuous_eval continuous_subtypeVal z
      have hlim := (hcont.tendsto φ₀).comp hφlim
      simpa [sub_eq_zero] using hlim.sub_const (φ₀.val z)
    obtain ⟨N, hN⟩ := hA.2 (fun n ↦ WeakDual.toStrongDual (φ n).val - WeakDual.toStrongDual φ₀.val)
      hweak ε hε
    exact (hN N le_rfl (x N) (hxA N)).not_ge (hx_ge N)
  have hcomp_img : IsCompact (_root_.closure (ι '' A)) :=
    BoundedContinuousFunction.arzela_ascoli _ hS (ι '' A) hin hequi
  have hcomplete : IsComplete (ι '' _root_.closure A) :=
    ι.isometry.isUniformInducing.isComplete_iff.mpr isClosed_closure.isComplete
  have hcomp_cl : IsCompact (ι '' _root_.closure A) :=
    hcomp_img.of_isClosed_subset hcomplete.isClosed ι.continuous.continuousOn.image_closure
  exact ι.isometry.isEmbedding.isCompact_iff.mpr hcomp_cl

variable (𝕜 X) in
/-- Every separable Banach space over `ℝ` or `ℂ` has the Bourgain–Diestel property. -/
theorem hasBourgainDiestelProperty_of_separableSpace : HasBourgainDiestelProperty 𝕜 X :=
  ⟨fun _ hA ↦
    (hA.isCompact_closure_of_separableSpace.image (toWeakSpaceCLM 𝕜 X).continuous).closure_of_subset
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, subset_closure hx, rfl⟩)⟩

end SeparableGelfandPhillips

section ReflexiveGelfandPhillips

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Reflexive Gelfand–Phillips theorem**: in a reflexive Banach space over `ℝ` or `ℂ`, every
bi-limited subset is relatively norm-compact. -/
theorem IsBiLimited.isCompact_closure_of_reflexive
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {A : Set X} (hA : IsBiLimited 𝕜 A) :
    IsCompact (_root_.closure A) := by
  have hcompl : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hX
  have hAlim : IsLimited 𝕜 A := hA.isLimited_of_surjective_inclusionInDoubleDual hX
  refine TotallyBounded.closure ?_ |>.isCompact_of_isClosed isClosed_closure
  by_contra hntb
  obtain ⟨ε, hε, u, huA, hsep⟩ := exists_seq_dist_ge_of_not_totallyBounded hntb
  have hwcomp : IsCompact (_root_.closure (toWeakSpace 𝕜 X '' A)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hX hA.1
  obtain ⟨x₀, σ, hσ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hwcomp huA
  have hk₀ : ∃ k₀ : ℕ, ∀ n ≥ k₀, ε / 2 ≤ ‖u (σ n) - x₀‖ := by
    by_cases hnear : ∃ m : ℕ, ‖u (σ m) - x₀‖ < ε / 2
    · obtain ⟨m, hm⟩ := hnear
      refine ⟨m + 1, fun n hn ↦ ?_⟩
      have hne : σ m ≠ σ n := hσ.injective.ne (Nat.ne_of_lt hn)
      have htri : ε ≤ ‖u (σ m) - x₀‖ + ‖u (σ n) - x₀‖ := by
        calc ε ≤ dist (u (σ m)) (u (σ n)) := hsep (σ m) (σ n) hne
          _ = ‖(u (σ m) - x₀) - (u (σ n) - x₀)‖ := by rw [dist_eq_norm, sub_sub_sub_cancel_right]
          _ ≤ ‖u (σ m) - x₀‖ + ‖u (σ n) - x₀‖ := norm_sub_le _ _
      linarith
    · push Not at hnear
      exact ⟨0, fun n _ ↦ hnear n⟩
  obtain ⟨k₀, hk₀⟩ := hk₀
  let τ : ℕ → ℕ := fun n ↦ σ (n + k₀)
  let y : ℕ → X := fun n ↦ u (τ n) - x₀
  have hylim : Tendsto (fun n ↦ toWeakSpace 𝕜 X (y n)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ toWeakSpace 𝕜 X (u (τ n))) atTop (𝓝 (toWeakSpace 𝕜 X x₀)) :=
      hlim.comp (tendsto_add_atTop_nat k₀)
    simpa [y] using hshift.sub_const (toWeakSpace 𝕜 X x₀)
  choose f hf_norm hfy using fun n ↦ exists_dual_vector'' 𝕜 (y n)
  have hXstar : Function.Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hX
  have hfcomp : IsCompact (_root_.closure (toWeakSpace 𝕜 (StrongDual 𝕜 X) ''
      Metric.closedBall (0 : StrongDual 𝕜 X) 1)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hXstar Metric.isBounded_closedBall
  obtain ⟨f₀, ρ, hρ, hf₀lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hfcomp
    (u := f) (fun n ↦ mem_closedBall_zero_iff.mpr (hf_norm n))
  let g : ℕ → StrongDual 𝕜 X := fun j ↦ f (ρ j) - f₀
  have hgweak : Tendsto (fun j ↦ StrongDual.toWeakDual (g j)) atTop (𝓝 0) := by
    rw [tendsto_toWeakDual_zero_iff]
    intro x
    have hcont : Continuous fun w : WeakSpace 𝕜 (StrongDual 𝕜 X) ↦
        inclusionInDoubleDual 𝕜 X x ((toWeakSpace 𝕜 (StrongDual 𝕜 X)).symm w) :=
      LinearMap.IsWeak.continuous_eval
        (WeakBilin.pairing (topDualPairing 𝕜 (StrongDual 𝕜 X)).flip)
        (inclusionInDoubleDual 𝕜 X x)
    have hlim := (hcont.tendsto (toWeakSpace 𝕜 (StrongDual 𝕜 X) f₀)).comp hf₀lim
    simpa [g] using hlim.sub_const (f₀ x)
  have hε8 : (0 : ℝ) < ε / 8 := by positivity
  obtain ⟨N₁, hN₁⟩ := hAlim.2 g hgweak (ε / 8) hε8
  rw [tendsto_toWeakDual_zero_iff] at hgweak
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hgweak x₀) (ε / 8) hε8
  have hf₀y : Tendsto (fun j ↦ f₀ (y (ρ j))) atTop (𝓝 0) := by
    have hcont : Continuous fun w : WeakSpace 𝕜 X ↦ f₀ ((toWeakSpace 𝕜 X).symm w) :=
      LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing 𝕜 X).flip) f₀
    have hlim : Tendsto (fun n ↦ f₀ (y n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, LinearEquiv.symm_apply_apply, map_zero] using
        (hcont.tendsto 0).comp hylim
    exact hlim.comp hρ.tendsto_atTop
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hf₀y (ε / 8) hε8
  let j := max (max N₁ N₂) N₃
  have hj₁ : N₁ ≤ j := (le_max_left N₁ N₂).trans (le_max_left _ N₃)
  have hj₂ : N₂ ≤ j := (le_max_right N₁ N₂).trans (le_max_left _ N₃)
  have hj₃ : N₃ ≤ j := le_max_right _ N₃
  have hupper : ‖g j (y (ρ j))‖ < ε / 4 := by
    calc ‖g j (y (ρ j))‖ = ‖g j (u (τ (ρ j))) - g j x₀‖ := by simp [y, map_sub]
      _ ≤ ‖g j (u (τ (ρ j)))‖ + ‖g j x₀‖ := norm_sub_le _ _
      _ < ε / 8 + ε / 8 := add_lt_add (hN₁ j hj₁ (u (τ (ρ j))) (huA _))
          (by simpa only [dist_zero_right] using hN₂ j hj₂)
      _ = ε / 4 := by ring
  have hlower : 3 * ε / 8 < ‖g j (y (ρ j))‖ := by
    have hyge : ε / 2 ≤ ‖y (ρ j)‖ := hk₀ (ρ j + k₀) (Nat.le_add_left k₀ (ρ j))
    have hfy_eq : f (ρ j) (y (ρ j)) = (‖y (ρ j)‖ : 𝕜) := hfy (ρ j)
    have hf₀_lt : ‖f₀ (y (ρ j))‖ < ε / 8 := by
      simpa only [dist_zero_right] using hN₃ j hj₃
    calc 3 * ε / 8 = ε / 2 - ε / 8 := by ring
      _ < ‖y (ρ j)‖ - ‖f₀ (y (ρ j))‖ := by linarith
      _ = ‖(‖y (ρ j)‖ : 𝕜)‖ - ‖f₀ (y (ρ j))‖ := by simp
      _ = ‖f (ρ j) (y (ρ j))‖ - ‖f₀ (y (ρ j))‖ := by rw [hfy_eq]
      _ ≤ ‖f (ρ j) (y (ρ j)) - f₀ (y (ρ j))‖ := norm_sub_norm_le _ _
      _ = ‖g j (y (ρ j))‖ := rfl
  linarith

/-- In a reflexive Banach space over `ℝ` or `ℂ`, every limited subset is relatively
norm-compact. -/
theorem IsLimited.isCompact_closure_of_reflexive
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {A : Set X} (hA : IsLimited 𝕜 A) :
    IsCompact (_root_.closure A) :=
  hA.isBiLimited.isCompact_closure_of_reflexive hX

variable (𝕜) in
/-- Every reflexive seminormed space over `ℝ` or `ℂ` has the Bourgain–Diestel property. -/
theorem hasBourgainDiestelProperty_of_surjective_inclusionInDoubleDual {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hE : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    HasBourgainDiestelProperty 𝕜 E :=
  ⟨fun _ hA ↦ TauCeti.isCompact_closure_toWeakSpace_of_isBounded hE hA.1⟩

end ReflexiveGelfandPhillips

/-! ### 5. Concrete non-vacuity and sharpness witnesses over `ℝ` -/

section Witnesses

/-- `ℝ` satisfies the Bourgain–Diestel property. -/
theorem hasBourgainDiestelProperty_real : HasBourgainDiestelProperty ℝ ℝ :=
  hasBourgainDiestelProperty_of_separableSpace ℝ ℝ

/-- The closed unit ball in `ℝ` is limited. -/
theorem isLimited_closedBall_real : IsLimited ℝ (Metric.closedBall (0 : ℝ) 1) :=
  isLimited_of_isCompact ℝ (isCompact_closedBall (0 : ℝ) 1)

/-- The closed unit ball in `ℝ` is bi-limited. -/
theorem isBiLimited_closedBall_real : IsBiLimited ℝ (Metric.closedBall (0 : ℝ) 1) :=
  isLimited_closedBall_real.isBiLimited

end Witnesses

end NormedSpace

namespace ContinuousLinearMap

/-- The identity operator on `ℝ` is a Bourgain–Diestel operator. -/
theorem isBourgainDiestelOp_id_real :
    IsBourgainDiestelOp (_root_.ContinuousLinearMap.id ℝ ℝ) :=
  ContinuousLinearMap.isBourgainDiestelOp_id_iff_hasBourgainDiestelProperty.mpr
    NormedSpace.hasBourgainDiestelProperty_real

end ContinuousLinearMap

namespace NormedSpace

section Witnesses

/-- The infinite-dimensional Hilbert sequence space `ℓ²(ℕ, ℝ)` satisfies the Bourgain–Diestel
property. -/
theorem hasBourgainDiestelProperty_lp_two :
    HasBourgainDiestelProperty ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact hasBourgainDiestelProperty_of_separableSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)

/-- In `ℓ²(ℕ, ℝ)`, the norm-null sequence `{0} ∪ {(n + 1)⁻¹ • e_n}` forms a limited set. -/
theorem isLimited_nullSeq_range_lp_two :
    IsLimited ℝ (Set.range (fun n : ℕ ↦
      if n = 0 then (0 : lp (fun _ : ℕ ↦ ℝ) 2)
      else ((n : ℝ)⁻¹) • lp.single 2 n (1 : ℝ))) := by
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦
    if n = 0 then 0 else ((n : ℝ)⁻¹) • lp.single 2 n (1 : ℝ)
  have hlim : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_atTop_nhds_zero_nat
    cases n with
    | zero => simp [u]
    | succ k =>
        simp [u, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
          abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  have hcomp : IsCompact (Set.range u) := by
    have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ Set.range u := ⟨0, rfl⟩
    simpa [Set.insert_eq_of_mem h0] using hlim.isCompact_insert_range
  exact isLimited_of_isCompact ℝ hcomp

/-- In `ℓ²(ℕ, ℝ)`, the closed unit ball is bounded (and weakly compact) yet not limited. -/
theorem not_isLimited_closedBall_lp_two :
    ¬ IsLimited ℝ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  intro hlim
  let f : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦ lp.evalCLM ℝ _ 2 n
  have hf : Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 0) := by
    rw [tendsto_toWeakDual_zero_iff]
    intro x
    have hsum : Summable (fun n ↦ ‖x n‖ ^ (2 : ℝ)) :=
      (lp.memℓp x).summable (by norm_num)
    have hsq : Tendsto (fun n ↦ ‖x n‖ ^ (2 : ℝ)) atTop (𝓝 0) :=
      Nat.cofinite_eq_atTop ▸ hsum.tendsto_cofinite_zero
    have hnorm : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := by
      have hr : Tendsto (fun n ↦ (‖x n‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) atTop
          (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
        hsq.rpow_const (Or.inr (by norm_num))
      simp only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hr
      refine hr.congr fun n ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _)]
      norm_num
    simpa [f, lp.evalCLM_apply] using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  obtain ⟨N, hN⟩ := hlim.2 f hf (1 / 2) (by norm_num)
  have hmem : lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ) ∈
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_closedBall_zero_iff, lp.norm_single (by norm_num)]
    norm_num
  have hval := hN N le_rfl _ hmem
  simp [f, lp.evalCLM_apply, lp.single_apply] at hval
  norm_num at hval

/-- In `ℓ²(ℕ, ℝ)`, the closed unit ball is not bi-limited. -/
theorem not_isBiLimited_closedBall_lp_two :
    ¬ IsBiLimited ℝ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  intro hbi
  have hsurj : Function.Surjective (inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ) (p := 2) (by norm_num) (by norm_num)
  exact not_isLimited_closedBall_lp_two (hbi.isLimited_of_surjective_inclusionInDoubleDual hsurj)

/-- In the incomplete normed space `TauCeti.finiteSupportL2 ℝ`, there exists a norm-compact
subset that is not limited, showing that completeness (or barrelledness) is required in
`PaperLib.NormedSpace.isLimited_of_isCompact`. -/
theorem exists_isCompact_not_isLimited_finiteSupportL2 :
    ∃ A : Set (TauCeti.finiteSupportL2 ℝ), IsCompact A ∧ ¬ IsLimited ℝ A := by
  let X := TauCeti.finiteSupportL2 ℝ
  have hsingle (k : ℕ) : lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) ∈ X := by
    rw [TauCeti.mem_finiteSupportL2_iff]
    exact (Set.finite_singleton k).subset fun i hi ↦ by
      by_contra hne
      simp [lp.single_apply, hne] at hi
  let u : ℕ → X := fun n ↦
    if n = 0 then 0 else ((n : ℝ)⁻¹) • ⟨lp.single 2 n 1, hsingle n⟩
  have hlim : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_atTop_nhds_zero_nat
    cases n with
    | zero => simp [u]
    | succ k =>
        simp [u, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
          abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
  have hcomp : IsCompact (Set.range u) := by
    have h0 : (0 : X) ∈ Set.range u := ⟨0, rfl⟩
    simpa [Set.insert_eq_of_mem h0] using hlim.isCompact_insert_range
  refine ⟨Set.range u, hcomp, fun hlimA ↦ ?_⟩
  let f : ℕ → StrongDual ℝ X := fun n ↦
    ((n + 1 : ℝ) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (n + 1)).comp X.subtypeL
  have hf : Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) atTop (𝓝 0) := by
    rw [tendsto_toWeakDual_zero_iff]
    intro x
    have hfin : (support fun n ↦ x.val n).Finite :=
      (TauCeti.mem_finiteSupportL2_iff ℝ x.val).mp x.property
    obtain ⟨M, hM⟩ := hfin.bddAbove
    refine tendsto_atTop_of_eventually_const (i₀ := M + 1) fun n hn ↦ ?_
    have hzero : x.val (n + 1) = 0 := by
      by_contra hne
      exact (Nat.lt_succ_of_le (hM hne)).not_ge (Nat.le_succ_of_le hn)
    simp [f, lp.evalCLM_apply, hzero]
  obtain ⟨N, hN⟩ := hlimA.2 f hf (1 / 2) (by norm_num)
  have hval := hN N le_rfl (u (N + 1)) (Set.mem_range_self (N + 1))
  have hne : (N + 1 : ℝ) ≠ 0 := by positivity
  simp [f, u, lp.evalCLM_apply, lp.single_apply, hne] at hval
  norm_num at hval

end Witnesses

end NormedSpace

end PaperLib
