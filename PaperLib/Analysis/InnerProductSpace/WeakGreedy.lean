module

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weak Greedy Algorithms in Hilbert Spaces: The Temlyakov–Livshitz Characterization

This module develops weak greedy algorithms with weakness sequence `τ: ℕ → ℝ` with respect to a
dictionary `D` in an inner product space `H` over `𝕜` (`[RCLike 𝕜]`), proving Temlyakov's
sufficiency theorem and the Livshitz–Temlyakov necessity and characterization theorems under
standard Lean axioms.

## Main declarations

* `InnerProductSpace.IsHilbertDictionary`, `InnerProductSpace.IsHilbertDictionary.norm_eq_one`,
  `InnerProductSpace.IsHilbertDictionary.bddAbove_norm_inner`,
  `InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero`,
  `InnerProductSpace.HilbertBasis.isHilbertDictionary`.
* `InnerProductSpace.weakGreedyResidual`, `InnerProductSpace.IsWeakGreedyStep`,
  `InnerProductSpace.IsWeakGreedyRealization`, orthogonal energy identities, and Bessel bounds.
* `InnerProductSpace.IsWeakGreedyRealization.tendsto_zero_of_not_summable` and
  `InnerProductSpace.IsWeakGreedyRealization.tendsto_sum_of_not_summable`: Temlyakov sufficiency.
* `InnerProductSpace.exists_weakGreedy_not_tendsto_zero_of_summable`: Livshitz–Temlyakov
  necessity for monotone or antitone `τ` in `[0, 1]` with `Summable (fun k ↦ τ k / (k + 1))`.
* `InnerProductSpace.weakGreedy_tendsto_zero_iff_not_summable`,
  `InnerProductSpace.weakGreedy_converges_iff_not_summable`,
  `InnerProductSpace.IsWeakGreedyRealization.tendsto_zero_of_const`,
  `InnerProductSpace.IsWeakGreedyRealization.tendsto_sum_of_const`,
  `InnerProductSpace.exists_weakGreedy_not_tendsto_zero_inv_sq`.

##,
following V. N. Temlyakov, *Adv. Comput. Math.* 12 (2000), 213–227; E. D. Livshitz and
V. N. Temlyakov, *Proc. Steklov Inst. Math.* 232 (2001), 229–240; and V. N. Temlyakov,
*Greedy Approximation*, Cambridge University Press, 2011, Section 2.1:
* `IsHilbertDictionary`, `isHilbertDictionary_def`,
  `isHilbertDictionary_iff`.
* `IsHilbertDictionary.norm_eq_one`,
  `IsHilbertDictionary.bddAbove_norm_inner`, `isHilbertDictionary_iff_forall_inner_eq_zero`,
  `HilbertBasis.isHilbertDictionary`.
* `weakGreedyResidual`, `weakGreedyResidual_def`,
  `weakGreedyResidual_apply`, `IsWeakGreedyStep`, `isWeakGreedyStep_def`, `isWeakGreedyStep_iff`,
  `IsWeakGreedyRealization`, `isWeakGreedyRealization_def`, `isWeakGreedyRealization_iff`.
* `inner_weakGreedyResidual_eq_zero`, `norm_weakGreedyResidual_sq`,
  `norm_weakGreedyResidual_le_norm_sub_smul`, `IsWeakGreedyStep.norm_inner_le_div`,
  `IsWeakGreedyRealization.sum_add_residual`,
  `IsWeakGreedyRealization.norm_sq_eq_sum_add_residual_sq`,
  `IsWeakGreedyRealization.antitone_norm`, `IsWeakGreedyRealization.summable_norm_inner_sq`,
  `IsWeakGreedyRealization.tendsto_sum_iff_tendsto_residual_zero`.
*
  `IsWeakGreedyRealization.tendsto_zero_of_not_summable`,
  `IsWeakGreedyRealization.tendsto_sum_of_not_summable`.
*
  `exists_weakGreedy_not_tendsto_zero_of_summable`.
* `weakGreedy_tendsto_zero_iff_not_summable`,
  `weakGreedy_converges_iff_not_summable`.
* `IsWeakGreedyRealization.tendsto_zero_of_const`,
  `IsWeakGreedyRealization.tendsto_sum_of_const`, `exists_weakGreedy_not_tendsto_zero_inv_sq`.

## References

* Jorge Andres Rivero, Pierluigi Vellucci, *A Solution for the Greedy Approximation of a Step
  Function with a Waveform Dictionary*, arXiv:2206.11158 (2022) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace InnerProductSpace

universe u

private lemma ite_true {α : Sort*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_false {α : Sort*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-! ### 1. Hilbert Dictionaries -/

/-- A subset `D` of an inner product space `H` over `𝕜` is a Hilbert dictionary if every element
of `D` has unit norm and the `𝕜`-linear span of `D` is topologically dense in `H`. -/
def IsHilbertDictionary (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (D : Set H) : Prop :=
  (∀ g ∈ D, ‖g‖ = 1) ∧ (Submodule.span 𝕜 D).topologicalClosure = ⊤

theorem isHilbertDictionary_def (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (D : Set H) :
    IsHilbertDictionary 𝕜 D =
      ((∀ g ∈ D, ‖g‖ = 1) ∧ (Submodule.span 𝕜 D).topologicalClosure = ⊤) := by rfl

section Dictionary

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

@[simp, grind =]
theorem isHilbertDictionary_iff {D : Set H} :
    IsHilbertDictionary 𝕜 D ↔
      (∀ g ∈ D, ‖g‖ = 1) ∧ (Submodule.span 𝕜 D).topologicalClosure = ⊤ := Iff.rfl

/-- Every atom of a Hilbert dictionary has unit norm. -/
theorem IsHilbertDictionary.norm_eq_one {D : Set H} (hD : IsHilbertDictionary 𝕜 D) {g : H}
    (hg : g ∈ D) : ‖g‖ = 1 := hD.1 g hg

/-- For any vector `f` and Hilbert dictionary `D`, `{‖⟪g, f⟫_𝕜‖ | g ∈ D}` is bounded above. -/
theorem IsHilbertDictionary.bddAbove_norm_inner {D : Set H} (hD : IsHilbertDictionary 𝕜 D)
    (f : H) : BddAbove ((fun g ↦ ‖⟪g, f⟫_𝕜‖) '' D) :=
  ⟨‖f‖, by rintro _ ⟨g, hg, rfl⟩; simpa [hD.norm_eq_one hg] using norm_inner_le_norm g f⟩

/-- In a complete inner product space, a unit-norm subset `D` is a Hilbert dictionary if and
only if zero is the only vector orthogonal to every element of `D`. -/
theorem isHilbertDictionary_iff_forall_inner_eq_zero [CompleteSpace H] {D : Set H} :
    IsHilbertDictionary 𝕜 D ↔
      (∀ g ∈ D, ‖g‖ = 1) ∧ ∀ f : H, (∀ g ∈ D, ⟪g, f⟫_𝕜 = 0) → f = 0 := by
  rw [isHilbertDictionary_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  refine and_congr_right' ⟨fun h f hf ↦ h f ?_, fun h f hf ↦ h f fun g hg ↦ ?_⟩
  · rw [Submodule.mem_orthogonal]
    exact fun u hu ↦ Submodule.span_induction (fun g hg ↦ hf g hg) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  · exact (Submodule.mem_orthogonal _ _).mp hf g (Submodule.subset_span hg)

/-- The range of any `HilbertBasis` forms a Hilbert dictionary. -/
theorem HilbertBasis.isHilbertDictionary {ι : Type*} (b : HilbertBasis ι 𝕜 H) :
    IsHilbertDictionary 𝕜 (Set.range b) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact b.orthonormal.1 i, b.dense_span⟩

end Dictionary

/-! ### 2. Single-Step Orthogonal Residual and Weak Greedy Realizations -/

/-- Single-step greedy residual `f - ⟪φ, f⟫_𝕜 • φ` subtracting the projection of `f` along `φ`. -/
def weakGreedyResidual (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f φ : H) : H := f - ⟪φ, f⟫_𝕜 • φ

theorem weakGreedyResidual_def (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] :
    weakGreedyResidual 𝕜 (H := H) = fun f φ ↦ f - ⟪φ, f⟫_𝕜 • φ := by rfl

@[simp, grind =]
theorem weakGreedyResidual_apply (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f φ : H) : weakGreedyResidual 𝕜 f φ = f - ⟪φ, f⟫_𝕜 • φ := by rfl

/-- Single-step weak greedy selection rule with weakness parameter `α` for `f` and `D`. -/
def IsWeakGreedyStep (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (D : Set H) (α : ℝ) (f φ : H) : Prop :=
  φ ∈ D ∧ α * sSup ((fun g ↦ ‖⟪g, f⟫_𝕜‖) '' D) ≤ ‖⟪φ, f⟫_𝕜‖

theorem isWeakGreedyStep_def (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (D : Set H) (α : ℝ) (f φ : H) :
    IsWeakGreedyStep 𝕜 D α f φ =
      (φ ∈ D ∧ α * sSup ((fun g ↦ ‖⟪g, f⟫_𝕜‖) '' D) ≤ ‖⟪φ, f⟫_𝕜‖) := by rfl

/-- Iterative weak greedy realization `(r, φ)` for `f`, dictionary `D`, and weakness `τ`. -/
def IsWeakGreedyRealization (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (D : Set H) (τ : ℕ → ℝ) (f : H) (r φ : ℕ → H) : Prop :=
  r 0 = f ∧ ∀ n, IsWeakGreedyStep 𝕜 D (τ n) (r n) (φ n) ∧
    r (n + 1) = weakGreedyResidual 𝕜 (r n) (φ n)

theorem isWeakGreedyRealization_def (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (D : Set H) (τ : ℕ → ℝ) (f : H) (r φ : ℕ → H) :
    IsWeakGreedyRealization 𝕜 D τ f r φ =
      (r 0 = f ∧ ∀ n, IsWeakGreedyStep 𝕜 D (τ n) (r n) (φ n) ∧
        r (n + 1) = weakGreedyResidual 𝕜 (r n) (φ n)) := by rfl

section Realization

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- When `‖φ‖ = 1`, `weakGreedyResidual 𝕜 f φ` is orthogonal to `φ`. -/
theorem inner_weakGreedyResidual_eq_zero {f φ : H} (hφ : ‖φ‖ = 1) :
    ⟪φ, weakGreedyResidual 𝕜 f φ⟫_𝕜 = 0 := by
  have hφ_inner : ⟪φ, φ⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hφ]; simp
  rw [weakGreedyResidual_apply, inner_sub_right, inner_smul_right, hφ_inner, mul_one, sub_self]

/-- Pythagorean energy identity for `weakGreedyResidual` along a unit-norm atom `φ`. -/
theorem norm_weakGreedyResidual_sq {f φ : H} (hφ : ‖φ‖ = 1) :
    ‖weakGreedyResidual 𝕜 f φ‖ ^ 2 = ‖f‖ ^ 2 - ‖⟪φ, f⟫_𝕜‖ ^ 2 := by
  have horth : ⟪weakGreedyResidual 𝕜 f φ, ⟪φ, f⟫_𝕜 • φ⟫_𝕜 = 0 := by
    rw [inner_smul_right, ← inner_conj_symm (weakGreedyResidual 𝕜 f φ) φ,
      inner_weakGreedyResidual_eq_zero hφ, map_zero, mul_zero]
  have hpyth : ‖f‖ ^ 2 = ‖weakGreedyResidual 𝕜 f φ‖ ^ 2 + ‖⟪φ, f⟫_𝕜 • φ‖ ^ 2 := by
    calc ‖f‖ ^ 2 = ‖weakGreedyResidual 𝕜 f φ + ⟪φ, f⟫_𝕜 • φ‖ ^ 2 := by
          rw [weakGreedyResidual_apply, sub_add_cancel]
      _ = ‖weakGreedyResidual 𝕜 f φ‖ ^ 2 + ‖⟪φ, f⟫_𝕜 • φ‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
  rw [norm_smul, hφ, mul_one] at hpyth; linarith

/-- For a unit vector `φ`, `weakGreedyResidual 𝕜 f φ` minimizes `‖f - c • φ‖` over all `c : 𝕜`. -/
theorem norm_weakGreedyResidual_le_norm_sub_smul {f φ : H} (hφ : ‖φ‖ = 1) (c : 𝕜) :
    ‖weakGreedyResidual 𝕜 f φ‖ ≤ ‖f - c • φ‖ := by
  have horth : ⟪weakGreedyResidual 𝕜 f φ, (⟪φ, f⟫_𝕜 - c) • φ⟫_𝕜 = 0 := by
    rw [inner_smul_right, ← inner_conj_symm (weakGreedyResidual 𝕜 f φ) φ,
      inner_weakGreedyResidual_eq_zero hφ, map_zero, mul_zero]
  have hsq : ‖weakGreedyResidual 𝕜 f φ‖ ^ 2 ≤ ‖f - c • φ‖ ^ 2 := by
    rw [show f - c • φ = weakGreedyResidual 𝕜 f φ + (⟪φ, f⟫_𝕜 - c) • φ by
          rw [weakGreedyResidual_apply, sub_smul]; abel,
        norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖(⟪φ, f⟫_𝕜 - c) • φ‖]
  nlinarith [norm_nonneg (weakGreedyResidual 𝕜 f φ), norm_nonneg (f - c • φ)]

@[simp, grind =]
theorem isWeakGreedyStep_iff {D : Set H} {α : ℝ} {f φ : H} :
    IsWeakGreedyStep 𝕜 D α f φ ↔
      φ ∈ D ∧ α * sSup ((fun g ↦ ‖⟪g, f⟫_𝕜‖) '' D) ≤ ‖⟪φ, f⟫_𝕜‖ := Iff.rfl

/-- Under `0 < α`, a weak greedy step bounds every `‖⟪g, f⟫_𝕜‖` (`g ∈ D`) by `‖⟪φ, f⟫_𝕜‖ / α`. -/
theorem IsWeakGreedyStep.norm_inner_le_div {D : Set H} {α : ℝ} {f φ : H}
    (hstep : IsWeakGreedyStep 𝕜 D α f φ) (hD : IsHilbertDictionary 𝕜 D) (hα : 0 < α) {g : H}
    (hg : g ∈ D) : ‖⟪g, f⟫_𝕜‖ ≤ ‖⟪φ, f⟫_𝕜‖ / α := by
  rw [le_div_iff₀' hα]
  exact (mul_le_mul_of_nonneg_left (le_csSup (hD.bddAbove_norm_inner f) ⟨g, hg, rfl⟩)
    hα.le).trans hstep.2

@[simp, grind =]
theorem isWeakGreedyRealization_iff {D : Set H} {τ : ℕ → ℝ} {f : H} {r φ : ℕ → H} :
    IsWeakGreedyRealization 𝕜 D τ f r φ ↔
      r 0 = f ∧ ∀ n, IsWeakGreedyStep 𝕜 D (τ n) (r n) (φ n) ∧
        r (n + 1) = weakGreedyResidual 𝕜 (r n) (φ n) := Iff.rfl

/-- Telescoping decomposition of `f` into the `m`-term greedy partial sum plus `r m`. -/
theorem IsWeakGreedyRealization.sum_add_residual {D : Set H} {τ : ℕ → ℝ} {f : H} {r φ : ℕ → H}
    (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) (m : ℕ) :
    (∑ k ∈ Finset.range m, ⟪φ k, r k⟫_𝕜 • φ k) + r m = f := by
  induction m with
  | zero => simp [hr.1]
  | succ m ih =>
    rw [Finset.sum_range_succ, (hr.2 m).2, weakGreedyResidual_apply]; simpa [add_assoc] using ih

/-- Exact energy identity `‖f‖ ^ 2 = ∑_{k < m} ‖⟪φ k, r k⟫_𝕜‖ ^ 2 + ‖r m‖ ^ 2`. -/
theorem IsWeakGreedyRealization.norm_sq_eq_sum_add_residual_sq {D : Set H}
    (hD : IsHilbertDictionary 𝕜 D) {τ : ℕ → ℝ} {f : H} {r φ : ℕ → H}
    (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) (m : ℕ) :
    ‖f‖ ^ 2 = (∑ k ∈ Finset.range m, ‖⟪φ k, r k⟫_𝕜‖ ^ 2) + ‖r m‖ ^ 2 := by
  induction m with
  | zero => simp [hr.1]
  | succ m ih =>
    rw [Finset.sum_range_succ, (hr.2 m).2,
      norm_weakGreedyResidual_sq (hD.norm_eq_one (hr.2 m).1.1), ih]; ring

/-- Residual norms `m ↦ ‖r m‖` are nonincreasing along any weak greedy realization. -/
theorem IsWeakGreedyRealization.antitone_norm {D : Set H} (hD : IsHilbertDictionary 𝕜 D)
    {τ : ℕ → ℝ} {f : H} {r φ : ℕ → H} (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) :
    Antitone (fun m ↦ ‖r m‖) :=
  antitone_nat_of_succ_le fun m ↦ by
    have hsq : ‖r (m + 1)‖ ^ 2 ≤ ‖r m‖ ^ 2 := by
      rw [(hr.2 m).2, norm_weakGreedyResidual_sq (hD.norm_eq_one (hr.2 m).1.1)]
      linarith [sq_nonneg ‖⟪φ m, r m⟫_𝕜‖]
    nlinarith [norm_nonneg (r (m + 1)), norm_nonneg (r m)]

/-- The squared correlation magnitudes `‖⟪φ k, r k⟫_𝕜‖ ^ 2` are summable over `ℕ`. -/
theorem IsWeakGreedyRealization.summable_norm_inner_sq {D : Set H} (hD : IsHilbertDictionary 𝕜 D)
    {τ : ℕ → ℝ} {f : H} {r φ : ℕ → H} (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) :
    Summable (fun k ↦ ‖⟪φ k, r k⟫_𝕜‖ ^ 2) :=
  summable_of_sum_range_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun m ↦ by
    linarith [hr.norm_sq_eq_sum_add_residual_sq hD m, sq_nonneg ‖r m‖]

/-- Partial-sum convergence to `f` is equivalent to residual convergence `r n → 0`. -/
theorem IsWeakGreedyRealization.tendsto_sum_iff_tendsto_residual_zero {D : Set H} {τ : ℕ → ℝ}
    {f : H} {r φ : ℕ → H} (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ⟪φ k, r k⟫_𝕜 • φ k) atTop (nhds f) ↔
      Tendsto r atTop (nhds 0) := by
  rw [show (fun n ↦ ∑ k ∈ Finset.range n, ⟪φ k, r k⟫_𝕜 • φ k) = fun n ↦ f - r n from
    funext fun n ↦ eq_sub_of_add_eq (hr.sum_add_residual n)]
  exact ⟨fun h ↦ by simpa using (tendsto_const_nhds (x := f)).sub h,
    fun h ↦ by simpa using (tendsto_const_nhds (x := f)).sub h⟩

end Realization

/-! ### 3. Temlyakov's Sufficiency Theorem -/

section Sufficiency

private lemma sum_cesaro_sq_le {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((∑ j ∈ Finset.range (m + 1), b j) / (m + 1 : ℝ)) ^ 2 ≤
      16 * ∑ m ∈ Finset.range N, b m ^ 2 := by
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, b j
  let a : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hS_nn : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun j _ ↦ hb j
  have ha_pos : ∀ m, 0 < a m := fun m ↦ by positivity
  have hstep : ∀ m, (S (m + 1) / (m + 1 : ℝ)) ^ 2 ≤
      4 * (S m ^ 2 * a m - S (m + 1) ^ 2 * a (m + 1)) + 16 * b m ^ 2 := fun m ↦ by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have ha_diff : a m ^ 2 ≤ 2 * (a m - a (m + 1)) := by
      dsimp [a]
      have hsub : 1 / ((m : ℝ) + 1) - 1 / ((m + 1 : ℕ) + 1 : ℝ) =
          1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by push_cast; field_simp; ring
      rw [hsub, div_pow, one_pow, mul_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hm1) (by positivity)]; nlinarith
    have hS_succ : S (m + 1) = S m + b m := Finset.sum_range_succ b m
    set y : ℝ := S (m + 1) * a m
    rw [show S (m + 1) / (m + 1 : ℝ) = y by dsimp [y, a]; ring]
    have h1 : y ^ 2 ≤ 2 * S (m + 1) ^ 2 * (a m - a (m + 1)) := by
      calc y ^ 2 = S (m + 1) ^ 2 * a m ^ 2 := by ring
        _ ≤ 2 * S (m + 1) ^ 2 * (a m - a (m + 1)) := by
          nlinarith [mul_le_mul_of_nonneg_left ha_diff (sq_nonneg (S (m + 1)))]
    have h3 : 2 * (S (m + 1) ^ 2 - S m ^ 2) * a m ≤ 4 * b m * y := by
      have hsq_diff : S (m + 1) ^ 2 - S m ^ 2 ≤ 2 * b m * S (m + 1) := by
        rw [hS_succ]; nlinarith [hS_nn m, hb m]
      calc 2 * (S (m + 1) ^ 2 - S m ^ 2) * a m ≤ 2 * (2 * b m * S (m + 1)) * a m := by
            nlinarith [ha_pos m]
        _ = 4 * b m * y := by dsimp [y]; ring
    have h2 : 2 * S (m + 1) ^ 2 * (a m - a (m + 1)) =
        2 * (S m ^ 2 * a m - S (m + 1) ^ 2 * a (m + 1)) +
          2 * (S (m + 1) ^ 2 - S m ^ 2) * a m := by ring
    linarith [sq_nonneg (y - 4 * b m)]
  calc ∑ m ∈ Finset.range N, (S (m + 1) / (m + 1 : ℝ)) ^ 2
      ≤ ∑ m ∈ Finset.range N,
          (4 * (S m ^ 2 * a m - S (m + 1) ^ 2 * a (m + 1)) + 16 * b m ^ 2) :=
        Finset.sum_le_sum fun m _ ↦ hstep m
    _ = 4 * (S 0 ^ 2 * a 0 - S N ^ 2 * a N) + 16 * ∑ m ∈ Finset.range N, b m ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_range_sub' (fun m ↦ S m ^ 2 * a m) N]
    _ ≤ 16 * ∑ m ∈ Finset.range N, b m ^ 2 := by
        change 4 * (0 ^ 2 * a 0 - S N ^ 2 * a N) + _ ≤ _
        nlinarith [sq_nonneg (S N), (ha_pos N).le]

private lemma summable_one_add_sum_div_sq {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hb2 : Summable (fun k ↦ b k ^ 2)) :
    Summable (fun m : ℕ ↦ ((1 + ∑ j ∈ Finset.range m, b j) / (m + 1 : ℝ)) ^ 2) := by
  have hcesaro : Summable (fun m : ℕ ↦ ((∑ j ∈ Finset.range (m + 1), b j) / (m + 1 : ℝ)) ^ 2) :=
    summable_of_sum_range_le (c := 16 * ∑' k, b k ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦
      (sum_cesaro_sq_le hb N).trans
        (mul_le_mul_of_nonneg_left (hb2.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _)
          (by positivity))
  have hinv2 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    ((hinv2.mul_left 2).add (hcesaro.mul_left 2))
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmono : ∑ j ∈ Finset.range m, b j ≤ ∑ j ∈ Finset.range (m + 1), b j := by
    rw [Finset.sum_range_succ]; linarith [hb m]
  set u : ℝ := 1 / ((m : ℝ) + 1); set v : ℝ := (∑ j ∈ Finset.range (m + 1), b j) / ((m : ℝ) + 1)
  have huv : (1 + ∑ j ∈ Finset.range m, b j) / ((m : ℝ) + 1) ≤ u + v := by
    dsimp [u, v]; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hm1.le
  have hnn : 0 ≤ (1 + ∑ j ∈ Finset.range m, b j) / ((m : ℝ) + 1) :=
    div_nonneg (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ hb j]) hm1.le
  have hsq1 := pow_le_pow_left₀ hnn huv 2
  have hu2 : u ^ 2 = 1 / ((m : ℝ) + 1) ^ 2 := by dsimp [u]; rw [div_pow, one_pow]
  nlinarith [sq_nonneg (u - v)]

private lemma exists_good_greedy_index {b τ : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hb2 : Summable (fun k ↦ b k ^ 2)) (hτ₀ : ∀ k, 0 ≤ τ k)
    (hdiv : ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ m ≥ N₀, 0 < τ m ∧ (b m / τ m) * (1 + ∑ j ∈ Finset.range m, b j) < ε := by
  by_contra! hbad
  let y : ℕ → ℝ := fun m ↦ (1 + ∑ j ∈ Finset.range m, b j) / (m + 1 : ℝ)
  have hy_sum : Summable (fun m ↦ y m ^ 2) := summable_one_add_sum_div_sq hb hb2
  have hprod_sum : Summable (fun m ↦ b m * y m) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hb m) (div_nonneg
        (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ hb j]) (by positivity)))
      (fun m ↦ by nlinarith [sq_nonneg (b m - y m)]) ((hb2.add hy_sum).mul_left (1 / 2 : ℝ))
  have hshift_τ : Summable (fun k ↦ ε * (τ (k + N₀) / ((k + N₀ : ℕ) + 1 : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg hε.le (div_nonneg (hτ₀ _) (by positivity)))
      (fun k ↦ ?_) ((summable_nat_add_iff N₀).mpr hprod_sum)
    set m := k + N₀; have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    by_cases hτm : 0 < τ m
    · calc ε * (τ m / ((m : ℝ) + 1))
          ≤ ((b m / τ m) * (1 + ∑ j ∈ Finset.range m, b j)) * (τ m / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (hbad m (Nat.le_add_left N₀ k) hτm)
              (div_nonneg hτm.le hm1.le)
        _ = b m * y m := by dsimp [y]; field_simp [hτm.ne']
    · rw [le_antisymm (not_lt.mp hτm) (hτ₀ m), zero_div, mul_zero]
      exact mul_nonneg (hb m) (div_nonneg
        (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ hb j]) hm1.le)
  exact hdiv ((summable_nat_add_iff N₀).mp
    ((hshift_τ.mul_left ε⁻¹).congr fun _ ↦ inv_mul_cancel_left₀ hε.ne' _))
variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
private lemma norm_residual_sub_sq_le {D : Set H} (hD : IsHilbertDictionary 𝕜 D) {τ : ℕ → ℝ}
    {f : H} {r φ : ℕ → H} (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) {n m : ℕ} (hnm : n ≤ m)
    (hτm : 0 < τ m) :
    ‖r n - r m‖ ^ 2 ≤ (‖r n‖ ^ 2 - ‖r m‖ ^ 2) +
      2 * ((‖⟪φ m, r m⟫_𝕜‖ / τ m) * (1 + ∑ j ∈ Finset.range m, ‖⟪φ j, r j⟫_𝕜‖)) := by
  have hdiff : r n - r m = ∑ j ∈ Finset.Ico n m, ⟪φ j, r j⟫_𝕜 • φ j := by
    have hm := hr.sum_add_residual m
    rw [← Finset.sum_range_add_sum_Ico _ hnm, add_assoc] at hm
    exact sub_eq_of_eq_add (add_left_cancel (hm.trans (hr.sum_add_residual n).symm).symm)
  have hnorm_add : ‖r n‖ ^ 2 =
      ‖r m‖ ^ 2 + 2 * RCLike.re ⟪r m, r n - r m⟫_𝕜 + ‖r n - r m‖ ^ 2 := by
    simpa [add_sub_cancel] using norm_add_sq (𝕜 := 𝕜) (r m) (r n - r m)
  have hre_bound : -RCLike.re ⟪r m, r n - r m⟫_𝕜 ≤ ‖⟪r m, r n - r m⟫_𝕜‖ :=
    (neg_le_abs _).trans (RCLike.abs_re_le_norm _)
  have hinner_bound : ‖⟪r m, r n - r m⟫_𝕜‖ ≤
      (‖⟪φ m, r m⟫_𝕜‖ / τ m) * (1 + ∑ j ∈ Finset.range m, ‖⟪φ j, r j⟫_𝕜‖) := by
    rw [hdiff, inner_sum]
    calc ‖∑ j ∈ Finset.Ico n m, ⟪r m, ⟪φ j, r j⟫_𝕜 • φ j⟫_𝕜‖
        ≤ ∑ j ∈ Finset.Ico n m, ‖⟪r m, ⟪φ j, r j⟫_𝕜 • φ j⟫_𝕜‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Ico n m, ‖⟪φ j, r j⟫_𝕜‖ * ‖⟪φ j, r m⟫_𝕜‖ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [inner_smul_right, norm_mul, norm_inner_symm (r m) (φ j)]
      _ ≤ ∑ j ∈ Finset.Ico n m, ‖⟪φ j, r j⟫_𝕜‖ * (‖⟪φ m, r m⟫_𝕜‖ / τ m) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hr.2 m).1.norm_inner_le_div hD hτm (hr.2 j).1.1) (norm_nonneg _)
      _ = (‖⟪φ m, r m⟫_𝕜‖ / τ m) * ∑ j ∈ Finset.Ico n m, ‖⟪φ j, r j⟫_𝕜‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (‖⟪φ m, r m⟫_𝕜‖ / τ m) * (1 + ∑ j ∈ Finset.range m, ‖⟪φ j, r j⟫_𝕜‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (norm_nonneg _) hτm.le)
          have hsub : Finset.Ico n m ⊆ Finset.range m := fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
          have hle_s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ norm_nonneg ⟪φ j, r j⟫_𝕜
          linarith
  linarith

/-- Temlyakov's sufficiency theorem: in any complete inner product space, if `D` is a Hilbert
dictionary and `τ : ℕ → ℝ` is a nonnegative weakness sequence satisfying
`¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))`, then the residuals `r n` of every weak greedy
realization `(r, φ)` converge strongly to `0`. -/
theorem IsWeakGreedyRealization.tendsto_zero_of_not_summable [CompleteSpace H] {D : Set H}
    (hD : IsHilbertDictionary 𝕜 D) {τ : ℕ → ℝ} (hτ₀ : ∀ k, 0 ≤ τ k)
    (hdiv : ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))) {f : H} {r φ : ℕ → H}
    (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) : Tendsto r atTop (nhds 0) := by
  let b : ℕ → ℝ := fun k ↦ ‖⟪φ k, r k⟫_𝕜‖
  have hb : ∀ k, 0 ≤ b k := fun _ ↦ norm_nonneg _
  have hb2 : Summable (fun k ↦ b k ^ 2) := hr.summable_norm_inner_sq hD
  have hanti_sq : Antitone (fun m ↦ ‖r m‖ ^ 2) := fun _ _ hmn ↦
    pow_le_pow_left₀ (norm_nonneg _) (hr.antitone_norm hD hmn) 2
  have hbdd_sq : BddBelow (Set.range (fun m ↦ ‖r m‖ ^ 2)) := ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
  let L : ℝ := ⨅ m, ‖r m‖ ^ 2
  have htend_sq : Tendsto (fun m ↦ ‖r m‖ ^ 2) atTop (nhds L) :=
    tendsto_atTop_ciInf hanti_sq hbdd_sq
  have hL_le : ∀ m, L ≤ ‖r m‖ ^ 2 := fun m ↦ ciInf_le hbdd_sq m
  have hcauchy : CauchySeq r := by
    rw [Metric.cauchySeq_iff]; intro η hη
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_sq) (η ^ 2 / 8) (by positivity)
    refine ⟨N₀, fun p hp q hq ↦ ?_⟩
    obtain ⟨m, hm, hτm, hgood⟩ :=
      exists_good_greedy_index hb hb2 hτ₀ hdiv (ε := η ^ 2 / 16) (by positivity) (max p q)
    have hbound : ∀ k, N₀ ≤ k → k ≤ m → ‖r k - r m‖ < η / 2 := fun k hkN hkm ↦ by
      have hdist := hN₀ k hkN
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le k))] at hdist
      have hlt : ‖r k - r m‖ ^ 2 < (η / 2) ^ 2 := by
        linarith [norm_residual_sub_sq_le hD hr hkm hτm, hL_le m]
      nlinarith [norm_nonneg (r k - r m), hη]
    calc dist (r p) (r q) ≤ dist (r p) (r m) + dist (r m) (r q) := dist_triangle _ _ _
      _ = ‖r p - r m‖ + ‖r q - r m‖ := by rw [dist_eq_norm, dist_comm (r m), dist_eq_norm]
      _ < η / 2 + η / 2 := add_lt_add (hbound p hp ((le_max_left p q).trans hm))
          (hbound q hq ((le_max_right p q).trans hm))
      _ = η := add_halves η
  obtain ⟨r_inf, hr_inf⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hr_inf_zero : r_inf = 0 := by
    refine ((isHilbertDictionary_iff_forall_inner_eq_zero.mp hD).2 r_inf) fun g hg ↦ ?_
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ ↦ ?_) (norm_nonneg _); rw [zero_add]
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hr_inf) (δ / 2) (half_pos hδ)
    obtain ⟨m, hm, hτm, hgood⟩ :=
      exists_good_greedy_index hb hb2 hτ₀ hdiv (ε := δ / 2) (half_pos hδ) N₁
    have hbm_lt : b m / τ m < δ / 2 :=
      (le_mul_of_one_le_right (div_nonneg (hb m) hτm.le)
        (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ hb j])).trans_lt hgood
    have hg_rm : ‖⟪g, r m⟫_𝕜‖ < δ / 2 := ((hr.2 m).1.norm_inner_le_div hD hτm hg).trans_lt hbm_lt
    have hg_diff : ‖⟪g, r_inf - r m⟫_𝕜‖ < δ / 2 := by
      have hdist := hN₁ m hm; rw [dist_comm, dist_eq_norm] at hdist
      exact (norm_inner_le_norm g (r_inf - r m)).trans_lt
        (by simpa [hD.norm_eq_one hg] using hdist)
    calc ‖⟪g, r_inf⟫_𝕜‖ = ‖⟪g, r m⟫_𝕜 + ⟪g, r_inf - r m⟫_𝕜‖ := by
          rw [← inner_add_right, add_sub_cancel]
      _ ≤ ‖⟪g, r m⟫_𝕜‖ + ‖⟪g, r_inf - r m⟫_𝕜‖ := norm_add_le _ _
      _ < δ := by linarith
  simpa [hr_inf_zero] using hr_inf

/-- Partial-sum form of Temlyakov's sufficiency theorem. -/
theorem IsWeakGreedyRealization.tendsto_sum_of_not_summable [CompleteSpace H] {D : Set H}
    (hD : IsHilbertDictionary 𝕜 D) {τ : ℕ → ℝ} (hτ₀ : ∀ k, 0 ≤ τ k)
    (hdiv : ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))) {f : H} {r φ : ℕ → H}
    (hr : IsWeakGreedyRealization 𝕜 D τ f r φ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ⟪φ k, r k⟫_𝕜 • φ k) atTop (nhds f) :=
  hr.tendsto_sum_iff_tendsto_residual_zero.mpr (hr.tendsto_zero_of_not_summable hD hτ₀ hdiv)

end Sufficiency

/-! ### 4. Livshitz–Temlyakov Necessity Construction -/

section NecessityHelpers

private def lpReIm {𝕜 : Type*} [RCLike 𝕜] {Idx : Type} (x : lp (fun _ : Idx ↦ 𝕜) 2) :
    Idx → ℝ × ℝ := fun i ↦ (RCLike.re (x i), RCLike.im (x i))

private lemma lpReIm_injective {𝕜 : Type*} [RCLike 𝕜] {Idx : Type} :
    Function.Injective (lpReIm (𝕜 := 𝕜) (Idx := Idx)) := fun _ _ h ↦ by
  apply lp.ext; ext i; have hi := congr_fun h i
  simp only [lpReIm, Prod.mk.injEq] at hi; exact RCLike.ext hi.1 hi.2

private def ShrunkLp (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) : Type u :=
  ULift.{u} (Set.range (lpReIm (𝕜 := 𝕜) (Idx := Idx)))

private def shrunkLpEquiv (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    ShrunkLp.{u} 𝕜 Idx ≃ lp (fun _ : Idx ↦ 𝕜) 2 :=
  Equiv.ulift.trans (Equiv.ofInjective _ lpReIm_injective).symm

private abbrev instAddCommGroupShrunkLp (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    AddCommGroup (ShrunkLp.{u} 𝕜 Idx) := (shrunkLpEquiv.{u} 𝕜 Idx).addCommGroup
attribute [local instance] instAddCommGroupShrunkLp
private abbrev instModuleShrunkLp (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    Module 𝕜 (ShrunkLp.{u} 𝕜 Idx) := AddEquiv.module 𝕜 (shrunkLpEquiv.{u} 𝕜 Idx).addEquiv
attribute [local instance] instModuleShrunkLp
private def shrunkLpLinearEquiv (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    ShrunkLp.{u} 𝕜 Idx ≃ₗ[𝕜] lp (fun _ : Idx ↦ 𝕜) 2 :=
  AddEquiv.linearEquiv 𝕜 (e := (shrunkLpEquiv.{u} 𝕜 Idx).addEquiv)

private instance instNormedAddCommGroupShrunkLp (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    NormedAddCommGroup (ShrunkLp.{u} 𝕜 Idx) :=
  NormedAddCommGroup.induced _ _ (shrunkLpLinearEquiv.{u} 𝕜 Idx)
    (shrunkLpLinearEquiv.{u} 𝕜 Idx).injective

private instance instInnerProductSpaceShrunkLp (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    InnerProductSpace 𝕜 (ShrunkLp.{u} 𝕜 Idx) :=
  InnerProductSpace.induced (shrunkLpLinearEquiv.{u} 𝕜 Idx)

private def shrunkLpLinearIsometryEquiv (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    ShrunkLp.{u} 𝕜 Idx ≃ₗᵢ[𝕜] lp (fun _ : Idx ↦ 𝕜) 2 :=
  { shrunkLpLinearEquiv.{u} 𝕜 Idx with norm_map' := fun _ ↦ rfl }

private instance instCompleteSpaceShrunkLp (𝕜 : Type*) [RCLike 𝕜] (Idx : Type) :
    CompleteSpace (ShrunkLp.{u} 𝕜 Idx) :=
  (shrunkLpLinearIsometryEquiv.{u} 𝕜 Idx).toIsometryEquiv.completeSpace

private lemma lift_lp_counterexample (𝕜 : Type*) [RCLike 𝕜] {Idx : Type} {τ : ℕ → ℝ}
    {D₀ : Set (lp (fun _ : Idx ↦ 𝕜) 2)} {f₀ : lp (fun _ : Idx ↦ 𝕜) 2}
    {r₀ φ₀ : ℕ → lp (fun _ : Idx ↦ 𝕜) 2} (hD₀ : IsHilbertDictionary 𝕜 D₀)
    (hr₀ : IsWeakGreedyRealization 𝕜 D₀ τ f₀ r₀ φ₀) (hnot : ¬ Tendsto r₀ atTop (nhds 0)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
      (D : Set H) (f : H) (r φ : ℕ → H),
      IsHilbertDictionary 𝕜 D ∧ IsWeakGreedyRealization 𝕜 D τ f r φ ∧
        ¬ Tendsto r atTop (nhds 0) := by
  let U : lp (fun _ : Idx ↦ 𝕜) 2 ≃ₗᵢ[𝕜] ShrunkLp.{u} 𝕜 Idx :=
    (shrunkLpLinearIsometryEquiv.{u} 𝕜 Idx).symm
  refine ⟨ShrunkLp.{u} 𝕜 Idx, inferInstance, inferInstance, inferInstance, U '' D₀, U f₀,
    fun n ↦ U (r₀ n), fun n ↦ U (φ₀ n), ?_, ?_, ?_⟩
  · rw [isHilbertDictionary_iff_forall_inner_eq_zero]
    refine ⟨by rintro _ ⟨g, hg, rfl⟩; rw [U.norm_map, hD₀.norm_eq_one hg], fun y hy ↦ ?_⟩
    have hy₀ := ((isHilbertDictionary_iff_forall_inner_eq_zero.mp hD₀).2 (U.symm y)) fun g hg ↦ by
      simpa [← U.inner_map_map] using hy (U g) ⟨g, hg, rfl⟩
    simpa using congrArg U hy₀
  · refine ⟨by dsimp only; rw [hr₀.1], fun n ↦ ⟨⟨⟨φ₀ n, (hr₀.2 n).1.1, rfl⟩, ?_⟩, ?_⟩⟩
    · have himg : ((fun g ↦ ‖⟪g, U (r₀ n)⟫_𝕜‖) '' (U '' D₀)) =
          ((fun g₀ ↦ ‖⟪g₀, r₀ n⟫_𝕜‖) '' D₀) := by ext; simp [U.inner_map_map]
      dsimp only; rw [himg, U.inner_map_map]; exact (hr₀.2 n).1.2
    · dsimp only; rw [(hr₀.2 n).2, weakGreedyResidual_apply, weakGreedyResidual_apply, map_sub,
        map_smul, U.inner_map_map]
  · exact fun htend ↦ hnot (by simpa [Function.comp_def] using
      (U.symm.continuous.tendsto 0).comp htend)

private lemma isHilbertDictionary_range_single (𝕜 : Type*) [RCLike 𝕜] (Idx : Type)
    [DecidableEq Idx] :
    IsHilbertDictionary 𝕜 (Set.range (fun i : Idx ↦ lp.single (E := fun _ : Idx ↦ 𝕜) 2 i 1)) := by
  let b : HilbertBasis Idx 𝕜 (lp (fun _ : Idx ↦ 𝕜) 2) := default
  have hb_eq : Set.range (fun i : Idx ↦ lp.single (E := fun _ : Idx ↦ 𝕜) 2 i 1) =
      Set.range b := by
    ext x; exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i, (b.repr_symm_single i).symm⟩,
      by rintro ⟨i, rfl⟩; exact ⟨i, b.repr_symm_single i⟩⟩
  rw [hb_eq]; exact HilbertBasis.isHilbertDictionary b

private lemma summable_sq_or_antitone_pos {τ : ℕ → ℝ} (hτ₀ : ∀ k, 0 ≤ τ k)
    (hmono : Monotone τ ∨ Antitone τ) (hsum : Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))) :
    Summable (fun k : ℕ ↦ τ k ^ 2) ∨ (Antitone τ ∧ ∀ k, 0 < τ k) := by
  rcases hmono with hinc | hdec
  · left
    have hzero : ∀ k₀, τ k₀ = 0 := fun k₀ ↦ by
      by_contra hne
      have hpos : 0 < τ k₀ := lt_of_le_of_ne (hτ₀ k₀) (Ne.symm hne)
      have hdom : Summable (fun j : ℕ ↦ τ k₀ / ((j + k₀ : ℕ) + 1 : ℝ)) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun j ↦ div_le_div_of_nonneg_right (hinc (Nat.le_add_left k₀ j)) (by positivity))
          ((summable_nat_add_iff k₀).mpr hsum)
      have hharm : Summable (fun j : ℕ ↦ 1 / ((j + (k₀ + 1) : ℕ) : ℝ)) :=
        (hdom.mul_left (τ k₀)⁻¹).congr fun j ↦ by
          have : ((j + (k₀ + 1) : ℕ) : ℝ) = ((j + k₀ : ℕ) + 1 : ℝ) := by push_cast; ring
          rw [this]; field_simp [hpos.ne']
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (k₀ + 1)).mp hharm)
    have hz : (fun k : ℕ ↦ τ k ^ 2) = 0 := funext fun k ↦ by simp [hzero k]
    rw [hz]; exact summable_zero
  · by_cases hall : ∀ k, 0 < τ k
    · exact Or.inr ⟨hdec, hall⟩
    · left; push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
      refine (summable_nat_add_iff k₀).mp ?_
      have hz : (fun j : ℕ ↦ τ (j + k₀) ^ 2) = 0 := funext fun j ↦ by
        simp [le_antisymm ((hdec (Nat.le_add_left k₀ j)).trans hk₀) (hτ₀ _)]
      rw [hz]; exact summable_zero

private lemma exists_counterexample_lp_of_summable_sq (𝕜 : Type*) [RCLike 𝕜] {τ : ℕ → ℝ}
    (hτ₀ : ∀ k, 0 ≤ τ k) (hτ₁ : ∀ k, τ k ≤ 1) (hsq : Summable (fun k : ℕ ↦ τ k ^ 2)) :
    ∃ (D : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) (f : lp (fun _ : ℕ ↦ 𝕜) 2)
      (r φ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2),
      IsHilbertDictionary 𝕜 D ∧ IsWeakGreedyRealization 𝕜 D τ f r φ ∧
        ¬ Tendsto r atTop (nhds 0) := by
  let H₀ := lp (fun _ : ℕ ↦ 𝕜) 2
  let e : ℕ → H₀ := fun m ↦ lp.single 2 m (1 : 𝕜)
  let rFn : ℕ → ℕ → 𝕜 := fun n m ↦
    match m with | 0 => 1 | k + 1 => if n ≤ k then (τ k : 𝕜) else 0
  have hr_mem : ∀ n, Memℓp (rFn n) 2 := fun n ↦ memℓp_gen <|
    (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, Real.rpow_two]; dsimp [rFn]; split_ifs
      · rw [RCLike.norm_ofReal, abs_of_nonneg (hτ₀ k)]
      · simp [sq_nonneg (τ k)]) hsq
  let r : ℕ → H₀ := fun n ↦ ⟨rFn n, hr_mem n⟩
  let φ : ℕ → H₀ := fun n ↦ e (n + 1)
  have hD : IsHilbertDictionary 𝕜 (Set.range e) := isHilbertDictionary_range_single 𝕜 ℕ
  have hinner_e : ∀ (m : ℕ) (x : H₀), ⟪e m, x⟫_𝕜 = (x : ℕ → 𝕜) m := fun m x ↦ by
    dsimp [e]; rw [lp.inner_single_left]; simp [RCLike.inner_apply]
  refine ⟨Set.range e, r 0, r, φ, hD, ⟨rfl, fun n ↦ ⟨⟨⟨n + 1, rfl⟩, ?_⟩, ?_⟩⟩, ?_⟩
  · have hsup_le : sSup ((fun g ↦ ‖⟪g, r n⟫_𝕜‖) '' Set.range e) ≤ 1 := by
      refine csSup_le ⟨‖⟪e 0, r n⟫_𝕜‖, ⟨e 0, ⟨0, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; dsimp only; rw [hinner_e]
      cases m with
      | zero => simp [r, H₀, rFn]
      | succ k =>
        change ‖if n ≤ k then (τ k : 𝕜) else 0‖ ≤ 1; split_ifs
        · rw [RCLike.norm_ofReal, abs_of_nonneg (hτ₀ k)]; exact hτ₁ k
        · simp
    have hφ_norm : ‖⟪φ n, r n⟫_𝕜‖ = τ n := by
      dsimp [φ]; rw [hinner_e]; change ‖if n ≤ n then (τ n : 𝕜) else 0‖ = τ n
      rw [ite_true le_rfl, RCLike.norm_ofReal, abs_of_nonneg (hτ₀ n)]
    rw [hφ_norm]; nlinarith [hτ₀ n]
  · apply lp.ext; ext m
    rw [← hinner_e m, ← hinner_e m, weakGreedyResidual_apply, inner_sub_right, inner_smul_right,
      show ⟪φ n, r n⟫_𝕜 = (τ n : 𝕜) by dsimp [φ]; rw [hinner_e]; exact ite_true le_rfl _ _,
      hinner_e m (r (n + 1)), hinner_e m (r n), hinner_e m (φ n)]
    cases m with
    | zero =>
      have he0 := lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 2 (n + 1) 1 (Nat.zero_ne_add_one n)
      change (1 : 𝕜) = 1 - (τ n : 𝕜) * (φ n : ℕ → 𝕜) 0; rw [he0, mul_zero, sub_zero]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; have he1 := lp.single_apply_self (E := fun _ : ℕ ↦ 𝕜) 2 (k + 1) 1
        change (if k + 1 ≤ k then (τ k : 𝕜) else 0) =
          (if k ≤ k then (τ k : 𝕜) else 0) - (τ k : 𝕜) * (φ k : ℕ → 𝕜) (k + 1)
        rw [he1, mul_one]; split_ifs <;> first | omega | simp
      · have he0 := lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) 2 (n + 1) 1
          (Nat.succ_ne_succ_iff.mpr hkn)
        change (if n + 1 ≤ k then (τ k : 𝕜) else 0) =
          (if n ≤ k then (τ k : 𝕜) else 0) - (τ n : 𝕜) * (φ n : ℕ → 𝕜) (k + 1)
        rw [he0, mul_zero, sub_zero]; split_ifs <;> first | omega | rfl
  · intro htend
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp htend))
      (1 / 2) (by positivity)
    have hlt := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hcs := norm_inner_le_norm (𝕜 := 𝕜) (e 0) (r N₀)
    rw [show ‖⟪e 0, r N₀⟫_𝕜‖ = 1 by rw [hinner_e]; simp [r, H₀, rFn],
      hD.norm_eq_one ⟨0, rfl⟩, one_mul] at hcs
    linarith

private lemma exists_dyadic_tail_small {τ : ℕ → ℝ} (hanti : Antitone τ) (hpos : ∀ k, 0 < τ k)
    (hsum : Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))) :
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ Q : ℕ, ∑ p ∈ Finset.range Q, τ (2 ^ (R₀ + p)) < 1 / 1000 := by
  have hblock : ∀ m, τ (2 ^ (m + 1)) / 2 ≤
      ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), τ k / (k + 1 : ℝ) := fun m ↦ by
    have hle : ∀ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        τ (2 ^ (m + 1)) / (2 ^ (m + 1) : ℝ) ≤ τ k / (k + 1 : ℝ) := fun k hk ↦ by
      have hk_lt : k < 2 ^ (m + 1) := (Finset.mem_Ico.mp hk).2
      exact (div_le_div_of_nonneg_left (hpos _).le (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt hk_lt)).trans
        (div_le_div_of_nonneg_right (hanti hk_lt.le) (by positivity))
    have hsum_le := Finset.card_nsmul_le_sum (Finset.Ico (2 ^ m) (2 ^ (m + 1))) _ _ hle
    rw [Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega,
      nsmul_eq_mul] at hsum_le
    have hhalf : ((2 ^ m : ℕ) : ℝ) * (τ (2 ^ (m + 1)) / (2 ^ (m + 1) : ℝ)) =
        τ (2 ^ (m + 1)) / 2 := by rw [pow_succ]; push_cast; field_simp; ring
    linarith
  have hsum_ico : ∀ J, ∑ m ∈ Finset.range J, (τ (2 ^ (m + 1)) / 2) ≤
      ∑ k ∈ Finset.Ico 1 (2 ^ J), τ k / (k + 1 : ℝ) := fun J ↦ by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ J))]
      exact add_le_add ih (hblock J)
  have hhalf_sum : Summable (fun m : ℕ ↦ τ (2 ^ (m + 1)) / 2) :=
    summable_of_sum_range_le (c := ∑' k, τ k / (k + 1 : ℝ))
      (fun m ↦ by positivity [hpos (2 ^ (m + 1))]) fun J ↦
        (hsum_ico J).trans ((Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          (fun k _ _ ↦ by positivity [hpos k])).trans
          (hsum.sum_le_tsum _ fun k _ ↦ by positivity [hpos k]))
  have hd : Summable (fun m : ℕ ↦ τ (2 ^ m)) :=
    (summable_nat_add_iff 1 (f := fun m ↦ τ (2 ^ m))).mp
      ((hhalf_sum.mul_left 2).congr fun _ ↦ by ring)
  obtain ⟨R₁, hR₁⟩ :=
    (Metric.tendsto_atTop.mp hd.hasSum.tendsto_sum_nat) (1 / 1000) (by positivity)
  refine ⟨max R₁ 1, le_max_right R₁ 1, fun Q ↦ ?_⟩
  have hdist := hR₁ (max R₁ 1) (le_max_left R₁ 1); rw [Real.dist_eq] at hdist
  have hle : ∑ m ∈ Finset.range (max R₁ 1), τ (2 ^ m) +
      ∑ p ∈ Finset.range Q, τ (2 ^ (max R₁ 1 + p)) ≤ ∑' m, τ (2 ^ m) := by
    rw [← Finset.sum_range_add]; exact hd.sum_le_tsum _ fun m _ ↦ (hpos (2 ^ m)).le
  linarith [(abs_sub_lt_iff.mp hdist).2]

private lemma bernoulli_ge {a : ℝ} (ha : -1 ≤ a) (k : ℕ) : 1 + (k : ℝ) * a ≤ (1 + a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc 1 + ((k + 1 : ℕ) : ℝ) * a = (1 + (k : ℝ) * a) * (1 + a) - (k : ℝ) * a ^ 2 := by
          push_cast; ring
      _ ≤ (1 + (k : ℝ) * a) * (1 + a) := by nlinarith [sq_nonneg a]
      _ ≤ (1 + a) ^ (k + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)

private def stageGamma (N : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | q + 1 => stageGamma N q * Real.cos (Real.pi / (2 * (N q : ℝ))) ^ (N q)

private lemma stageGamma_bounds {N : ℕ → ℕ} (hN : ∀ q, 2 ≤ N q)
    (hsumN : ∀ q, ∑ p ∈ Finset.range q, (2 / (N p : ℝ)) ≤ 1 / 2) (q : ℕ) :
    1 - ∑ p ∈ Finset.range q, (2 / (N p : ℝ)) ≤ stageGamma N q ∧ stageGamma N q ≤ 1 := by
  induction q with
  | zero => simp [stageGamma]
  | succ q ih =>
    have hNq2 : (2 : ℝ) ≤ (N q : ℝ) := by exact_mod_cast hN q
    have hNq_pos : (0 : ℝ) < (N q : ℝ) := by linarith
    set θ : ℝ := Real.pi / (2 * (N q : ℝ))
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity [Real.pi_pos]
    have hθ_le : θ ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
    have hγ_half : 1 / 2 ≤ stageGamma N q := by linarith [ih.1, hsumN q]
    have hupper : stageGamma N (q + 1) ≤ 1 := by
      dsimp [stageGamma]; nlinarith [ih.2, pow_le_one₀ hcos_nn (Real.cos_le_one θ) (n := N q)]
    have hθ_sq : θ ^ 2 / 2 ≤ 2 / (N q : ℝ) ^ 2 := by
      dsimp [θ]
      calc (Real.pi / (2 * (N q : ℝ))) ^ 2 / 2 = Real.pi ^ 2 / (8 * (N q : ℝ) ^ 2) := by ring
        _ ≤ 16 / (8 * (N q : ℝ) ^ 2) := div_le_div_of_nonneg_right
            (by nlinarith [Real.pi_pos, Real.pi_le_four]) (by positivity)
        _ = 2 / (N q : ℝ) ^ 2 := by ring
    have h1_sub_nn : 0 ≤ 1 - 2 / (N q : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hNq_pos)]; nlinarith
    have hpow_ge : 1 - 2 / (N q : ℝ) ≤ Real.cos θ ^ N q := by
      have hbern := bernoulli_ge (a := -(2 / (N q : ℝ) ^ 2)) (by linarith) (N q)
      have heq : 1 + (N q : ℝ) * -(2 / (N q : ℝ) ^ 2) = 1 - 2 / (N q : ℝ) := by
        field_simp [hNq_pos.ne']; ring
      exact (by rw [← heq, sub_eq_add_neg]; exact hbern :
        1 - 2 / (N q : ℝ) ≤ (1 - 2 / (N q : ℝ) ^ 2) ^ N q).trans
        (pow_le_pow_left₀ h1_sub_nn (by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]) (N q))
    refine ⟨?_, hupper⟩; dsimp [stageGamma]; rw [Finset.sum_range_succ]
    have h2N_nn : 0 ≤ 2 / (N q : ℝ) := by positivity
    calc 1 - (∑ p ∈ Finset.range q, 2 / (N p : ℝ) + 2 / (N q : ℝ))
        ≤ stageGamma N q * (1 - 2 / (N q : ℝ)) := by nlinarith [ih.1, ih.2]
      _ ≤ stageGamma N q * Real.cos θ ^ N q := mul_le_mul_of_nonneg_left hpow_ge (by linarith)

private def stageStart (K₀ : ℕ) (M N : ℕ → ℕ) (q : ℕ) : ℕ :=
  K₀ + ∑ p ∈ Finset.range q, M p * N p

private def nextGreedyState (K₀ : ℕ) (M N : ℕ → ℕ) : ℕ ⊕ (ℕ × ℕ × ℕ) → ℕ ⊕ (ℕ × ℕ × ℕ)
  | Sum.inl j => if j + 1 < K₀ then Sum.inl (j + 1) else Sum.inr (0, 0, 0)
  | Sum.inr (q, i, s) =>
    if s + 1 < N q then Sum.inr (q, i, s + 1)
    else if i + 1 < M q then Sum.inr (q, i + 1, 0)
    else Sum.inr (q + 1, 0, 0)

private def greedyState (K₀ : ℕ) (M N : ℕ → ℕ) : ℕ → ℕ ⊕ (ℕ × ℕ × ℕ)
  | 0 => Sum.inl 0
  | n + 1 => nextGreedyState K₀ M N (greedyState K₀ M N n)

private lemma greedyState_spec {K₀ : ℕ} {M N : ℕ → ℕ} (hK₀ : 1 ≤ K₀) (hM : ∀ q, 1 ≤ M q)
    (hN : ∀ q, 2 ≤ N q) (n : ℕ) :
    match greedyState K₀ M N n with
    | Sum.inl j => j = n ∧ n < K₀
    | Sum.inr (q, i, s) =>
      i < M q ∧ s < N q ∧ stageStart K₀ M N q + i * N q + s = n := by
  induction n with
  | zero => exact ⟨rfl, hK₀⟩
  | succ n ih =>
    dsimp only [greedyState]
    rcases hst : greedyState K₀ M N n with j | ⟨q, i, s⟩ <;> rw [hst] at ih <;> dsimp only at ih
    · dsimp [nextGreedyState]; split_ifs with hj
      · exact ⟨by omega, by omega⟩
      · exact ⟨hM 0, (by omega : 0 < 2).trans_le (hN 0), by simp [stageStart]; omega⟩
    · rcases ih with ⟨hi, hs, hpos⟩; dsimp [nextGreedyState]; split_ifs with hs1 hi1
      · exact ⟨hi, hs1, by omega⟩
      · have hs_eq : s + 1 = N q := by omega
        refine ⟨hi1, (by omega : 0 < 2).trans_le (hN q), ?_⟩
        calc stageStart K₀ M N q + (i + 1) * N q + 0
            = stageStart K₀ M N q + i * N q + (s + 1) := by rw [hs_eq]; ring
          _ = n + 1 := by omega
      · have hs_eq : s + 1 = N q := by omega
        have hi_eq : i + 1 = M q := by omega
        refine ⟨hM (q + 1), (by omega : 0 < 2).trans_le (hN (q + 1)), ?_⟩
        dsimp [stageStart] at hpos ⊢; rw [Finset.sum_range_succ]
        calc K₀ + (∑ p ∈ Finset.range q, M p * N p + M q * N q) + 0 * N (q + 1) + 0
            = K₀ + ∑ p ∈ Finset.range q, M p * N p + (i + 1) * N q := by rw [hi_eq]; ring
          _ = K₀ + ∑ p ∈ Finset.range q, M p * N p + i * N q + (s + 1) := by rw [hs_eq]; ring
          _ = n + 1 := by omega

private lemma greedyState_stageStart {K₀ : ℕ} {M N : ℕ → ℕ} (hK₀ : 1 ≤ K₀) (hM : ∀ q, 1 ≤ M q)
    (hN : ∀ q, 2 ≤ N q) (q : ℕ) :
    q ≤ stageStart K₀ M N q ∧
      greedyState K₀ M N (stageStart K₀ M N q) = Sum.inr (q, 0, 0) := by
  have hmono : StrictMono (stageStart K₀ M N) := strictMono_nat_of_lt_succ fun r ↦ by
    dsimp [stageStart]; rw [Finset.sum_range_succ]
    have : 1 ≤ M r * N r := Nat.mul_le_mul (hM r) ((by omega : 1 ≤ 2).trans (hN r)); omega
  have hge : ∀ r, K₀ + r ≤ stageStart K₀ M N r := fun r ↦ by
    induction r with
    | zero => simp [stageStart]
    | succ r ih => have := hmono (Nat.lt_add_one r); omega
  refine ⟨by linarith [hge q], ?_⟩
  have hsp := greedyState_spec hK₀ hM hN (stageStart K₀ M N q)
  rcases hst : greedyState K₀ M N (stageStart K₀ M N q) with j | ⟨q', i, s⟩ <;> rw [hst] at hsp
  · linarith [hge q, hsp.2]
  · rcases hsp with ⟨hi, hs, hpos⟩
    have hrem_lt : i * N q' + s < M q' * N q' :=
      calc i * N q' + s < i * N q' + N q' := by omega
        _ = (i + 1) * N q' := by ring
        _ ≤ M q' * N q' := Nat.mul_le_mul_right _ hi
    have hlt_succ : stageStart K₀ M N q < stageStart K₀ M N (q' + 1) := by
      dsimp [stageStart] at hpos ⊢; rw [Finset.sum_range_succ]; omega
    have hle_q : stageStart K₀ M N q' ≤ stageStart K₀ M N q := by omega
    have hqq : q' = q := le_antisymm (not_lt.mp fun h ↦ (hmono h).not_ge hle_q)
      (Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp hlt_succ))
    subst hqq; have hzero : i * N q' + s = 0 := by omega
    have hNq : 2 ≤ N q' := hN q'; have hi0 : i = 0 := by nlinarith
    have hs0 : s = 0 := by omega
    simp [hi0, hs0]

private def cEb (γ θ : ℕ → ℝ) (M : ℕ → ℕ) (q i s k : ℕ) : ℝ :=
  if k < i then 0
  else if k = i then (γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s * Real.cos ((s : ℝ) * θ q)
  else γ q / Real.sqrt (M q)

private def cV (γ θ : ℕ → ℝ) (M : ℕ → ℕ) (q i s k : ℕ) : ℝ :=
  if k < i then γ (q + 1) / Real.sqrt (M q)
  else if k = i then (γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s * Real.sin ((s : ℝ) * θ q)
  else 0

private lemma abs_cEb_cV_le {γ θ : ℕ → ℝ} {M : ℕ → ℕ} {q : ℕ} (hγ0 : 0 ≤ γ q) (hγ1 : γ q ≤ 1)
    (hγn0 : 0 ≤ γ (q + 1)) (hγn1 : γ (q + 1) ≤ 1) (hcos : 0 ≤ Real.cos (θ q))
    (hsqrt : 0 < Real.sqrt (M q)) (i s k : ℕ) :
    |cEb γ θ M q i s k| ≤ 1 / Real.sqrt (M q) ∧ |cV γ θ M q i s k| ≤ 1 / Real.sqrt (M q) := by
  have hA_nn : 0 ≤ (γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s :=
    mul_nonneg (div_nonneg hγ0 hsqrt.le) (pow_nonneg hcos s)
  have hA_le : (γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s ≤ 1 / Real.sqrt (M q) :=
    (mul_le_mul (div_le_div_of_nonneg_right hγ1 hsqrt.le)
      (pow_le_one₀ hcos (Real.cos_le_one _)) (pow_nonneg hcos s) (by positivity)).trans
      (mul_one _).le
  refine ⟨?_, ?_⟩
  · dsimp [cEb]; split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_of_nonneg hA_nn]
      exact (mul_le_mul hA_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans
        (mul_one _).le
    · rw [abs_of_nonneg (div_nonneg hγ0 hsqrt.le)]; exact div_le_div_of_nonneg_right hγ1 hsqrt.le
  · dsimp [cV]; split_ifs
    · rw [abs_of_nonneg (div_nonneg hγn0 hsqrt.le)]
      exact div_le_div_of_nonneg_right hγn1 hsqrt.le
    · rw [abs_mul, abs_of_nonneg hA_nn]
      exact (mul_le_mul hA_le (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans
        (mul_one _).le
    · rw [abs_zero]; positivity

private def ebase2 (𝕜 : Type*) [RCLike 𝕜] (x : ℕ × ℕ) : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 :=
  lp.single 2 x (1 : 𝕜)

private lemma inner_ebase2 {𝕜 : Type*} [RCLike 𝕜] (x y : ℕ × ℕ) :
    ⟪ebase2 𝕜 x, ebase2 𝕜 y⟫_𝕜 = if x = y then 1 else 0 := by
  dsimp [ebase2]; rw [lp.inner_single_left]; simp only [RCLike.inner_apply, map_one, mul_one]
  by_cases h : x = y
  · subst h; rw [ite_true rfl]; exact lp.single_apply_self (E := fun _ : ℕ × ℕ ↦ 𝕜) 2 x 1
  · rw [ite_false h]; exact lp.single_apply_ne (E := fun _ : ℕ × ℕ ↦ 𝕜) 2 y 1 h

private lemma inner_ebase2_pair {𝕜 : Type*} [RCLike 𝕜] (p m q k : ℕ) :
    ⟪ebase2 𝕜 (p, m), ebase2 𝕜 (q, k)⟫_𝕜 = if p = q ∧ m = k then 1 else 0 := by
  rw [inner_ebase2]; simp [Prod.mk.injEq]

private lemma ext_ebase2 {𝕜 : Type*} [RCLike 𝕜] {u w : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2}
    (h : ∀ p m, ⟪ebase2 𝕜 (p, m), u⟫_𝕜 = ⟪ebase2 𝕜 (p, m), w⟫_𝕜) : u = w := by
  apply lp.ext; ext ⟨p, m⟩
  have hev : ∀ z : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2, ⟪ebase2 𝕜 (p, m), z⟫_𝕜 = (z : ℕ × ℕ → 𝕜) (p, m) :=
    fun z ↦ by dsimp [ebase2]; rw [lp.inner_single_left]; simp [RCLike.inner_apply]
  rw [← hev u, ← hev w, h p m]

private def rowVec (𝕜 : Type*) [RCLike 𝕜] (p len : ℕ) (c : ℕ → ℝ) : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 :=
  ∑ k ∈ Finset.range len, ((c k : ℝ) : 𝕜) • ebase2 𝕜 (p, k)

private lemma rowVec_zero (𝕜 : Type*) [RCLike 𝕜] (p len : ℕ) :
    rowVec 𝕜 p len (fun _ ↦ 0) = 0 := by simp [rowVec]

private lemma rowVec_congr (𝕜 : Type*) [RCLike 𝕜] (p len : ℕ) {c₁ c₂ : ℕ → ℝ}
    (h : ∀ k < len, c₁ k = c₂ k) : rowVec 𝕜 p len c₁ = rowVec 𝕜 p len c₂ :=
  Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)]

private lemma inner_ebase2_rowVec {𝕜 : Type*} [RCLike 𝕜] (p' m p len : ℕ) (c : ℕ → ℝ) :
    ⟪ebase2 𝕜 (p', m), rowVec 𝕜 p len c⟫_𝕜 =
      if p' = p ∧ m < len then ((c m : ℝ) : 𝕜) else 0 := by
  dsimp [rowVec]; rw [inner_sum]
  by_cases hp : p' = p
  · subst hp
    have ht : ∀ k ∈ Finset.range len,
        ⟪ebase2 𝕜 (p', m), ((c k : ℝ) : 𝕜) • ebase2 𝕜 (p', k)⟫_𝕜 =
          if k = m then ((c k : ℝ) : 𝕜) else 0 := fun k _ ↦ by
      rw [inner_smul_right, inner_ebase2]
      by_cases hkm : k = m
      · subst hkm; simp
      · rw [ite_false hkm, ite_false (by intro h; injection h; omega), mul_zero]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' _ _ (fun k ↦ ((c k : ℝ) : 𝕜))]
    simp [Finset.mem_range]
  · rw [ite_false (by omega)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_smul_right, inner_ebase2, ite_false (by intro h; injection h; omega), mul_zero]

private lemma norm_rowVec_const_sq {𝕜 : Type*} [RCLike 𝕜] (p len : ℕ) (a : ℝ) :
    ‖rowVec 𝕜 p len (fun _ ↦ a)‖ ^ 2 = (len : ℝ) * a ^ 2 := by
  dsimp [rowVec]; induction len with
  | zero => simp
  | succ m ih =>
    have horth : ⟪∑ k ∈ Finset.range m, ((a : ℝ) : 𝕜) • ebase2 𝕜 (p, k),
        ((a : ℝ) : 𝕜) • ebase2 𝕜 (p, m)⟫_𝕜 = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [inner_smul_left, inner_smul_right, inner_ebase2,
        ite_false (by intro h; injection h with _ hm; exact (Finset.mem_range.mp hk).ne hm)]; simp
    have hn1 : ‖ebase2 𝕜 (p, m)‖ = 1 :=
      (isHilbertDictionary_range_single 𝕜 (ℕ × ℕ)).norm_eq_one ⟨(p, m), rfl⟩
    rw [Finset.sum_range_succ, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero, ih,
      norm_smul, RCLike.norm_ofReal, hn1, mul_one, sq_abs]; push_cast; ring

private def peelVec (𝕜 : Type*) [RCLike 𝕜] (K₀ M₀ j : ℕ) : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 :=
  rowVec 𝕜 0 K₀ (fun k ↦ if j ≤ k then 4 else 0) + rowVec 𝕜 1 M₀ (fun _ ↦ 1 / Real.sqrt M₀)

private lemma inner_ebase2_peelVec {𝕜 : Type*} [RCLike 𝕜] (K₀ M₀ j p m : ℕ) :
    ⟪ebase2 𝕜 (p, m), peelVec 𝕜 K₀ M₀ j⟫_𝕜 =
      (if p = 0 ∧ m < K₀ then ((if j ≤ m then (4 : ℝ) else 0 : ℝ) : 𝕜) else 0) +
        (if p = 1 ∧ m < M₀ then ((1 / Real.sqrt M₀ : ℝ) : 𝕜) else 0) := by
  dsimp [peelVec]; rw [inner_add_right, inner_ebase2_rowVec, inner_ebase2_rowVec]

private lemma peelVec_step {𝕜 : Type*} [RCLike 𝕜] {K₀ M₀ j : ℕ} (hj : j < K₀) :
    peelVec 𝕜 K₀ M₀ j - (4 : 𝕜) • ebase2 𝕜 (0, j) = peelVec 𝕜 K₀ M₀ (j + 1) := by
  apply ext_ebase2; intro p m
  rw [inner_sub_right, inner_smul_right, inner_ebase2_peelVec, inner_ebase2_peelVec,
    inner_ebase2_pair]
  by_cases hp0 : p = 0 ∧ m < K₀
  · rcases hp0 with ⟨rfl, hm⟩
    rw [ite_true (show 0 = 0 ∧ m < K₀ from ⟨rfl, hm⟩),
      ite_true (show 0 = 0 ∧ m < K₀ from ⟨rfl, hm⟩),
      ite_false (show ¬ (0 = 1 ∧ m < M₀) by omega)]
    by_cases hmj : m = j
    · subst hmj
      rw [ite_true (show 0 = 0 ∧ m = m from ⟨rfl, rfl⟩), ite_true le_rfl,
        ite_false (show ¬ m + 1 ≤ m by omega)]; push_cast; ring
    · rw [ite_false (show ¬ (0 = 0 ∧ m = j) by omega)]
      by_cases hjm : j ≤ m
      · rw [ite_true hjm, ite_true (show j + 1 ≤ m by omega)]; push_cast; ring
      · rw [ite_false hjm, ite_false (show ¬ j + 1 ≤ m by omega)]; push_cast; ring
  · rw [ite_false hp0, ite_false hp0, ite_false (show ¬ (p = 0 ∧ m = j) by omega)]; ring

private def stagePair (𝕜 : Type*) [RCLike 𝕜] (q i : ℕ) : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 :=
  ((1 / Real.sqrt 2 : ℝ) : 𝕜) • (ebase2 𝕜 (q + 2, 2 * i) + ebase2 𝕜 (q + 2, 2 * i + 1))

private lemma inner_ebase2_stagePair {𝕜 : Type*} [RCLike 𝕜] (p m q i : ℕ) :
    ⟪ebase2 𝕜 (p, m), stagePair 𝕜 q i⟫_𝕜 =
      if p = q + 2 ∧ m / 2 = i then ((1 / Real.sqrt 2 : ℝ) : 𝕜) else 0 := by
  dsimp [stagePair]; rw [inner_smul_right, inner_add_right, inner_ebase2, inner_ebase2]
  simp only [Prod.mk.injEq]; split_ifs <;> first | omega | simp

private def stageAtom (𝕜 : Type*) [RCLike 𝕜] (θ : ℝ) (q i s : ℕ) : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 :=
  ((Real.sin (((s + 1 : ℕ) : ℝ) * θ) : ℝ) : 𝕜) • ebase2 𝕜 (q + 1, i) -
    ((Real.cos (((s + 1 : ℕ) : ℝ) * θ) : ℝ) : 𝕜) • stagePair 𝕜 q i

private lemma norm_stageAtom {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) (q i s : ℕ) :
    ‖stageAtom 𝕜 θ q i s‖ = 1 := by
  have hn_eb : ∀ x, ‖ebase2 𝕜 x‖ = 1 := fun x ↦
    (isHilbertDictionary_range_single 𝕜 (ℕ × ℕ)).norm_eq_one ⟨x, rfl⟩
  have hnorm_v : ‖stagePair 𝕜 q i‖ = 1 := by
    have ho : ⟪ebase2 𝕜 (q + 2, 2 * i), ebase2 𝕜 (q + 2, 2 * i + 1)⟫_𝕜 = 0 := by
      rw [inner_ebase2, ite_false (by intro h; injection h; omega)]
    have hsq : ‖stagePair 𝕜 q i‖ ^ 2 = 1 := by
      dsimp [stagePair]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), mul_pow,
        norm_add_sq (𝕜 := 𝕜), ho, map_zero, mul_zero, add_zero, hn_eb, hn_eb, div_pow, one_pow,
        Real.sq_sqrt two_pos.le]; ring
    nlinarith [norm_nonneg (stagePair 𝕜 q i)]
  have horth : ⟪ebase2 𝕜 (q + 1, i), stagePair 𝕜 q i⟫_𝕜 = 0 := by
    rw [inner_ebase2_stagePair, ite_false (by omega)]
  have hsq : ‖stageAtom 𝕜 θ q i s‖ ^ 2 = 1 := by
    dsimp [stageAtom]
    rw [sub_eq_add_neg, ← neg_smul, norm_add_sq (𝕜 := 𝕜), inner_smul_left, inner_smul_right,
      horth, mul_zero, mul_zero, map_zero, mul_zero, add_zero, norm_smul, norm_smul, norm_neg,
      RCLike.norm_ofReal, RCLike.norm_ofReal, hn_eb, hnorm_v, mul_one, mul_one, sq_abs, sq_abs,
      Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (stageAtom 𝕜 θ q i s)]

private lemma norm_inner_stageAtom_le {𝕜 : Type*} [RCLike 𝕜] {x : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2}
    {B : ℝ} (θ : ℝ) (p k t : ℕ) (h1 : ∀ m, ‖⟪ebase2 𝕜 (p + 1, m), x⟫_𝕜‖ ≤ B)
    (h2 : ∀ m, ‖⟪ebase2 𝕜 (p + 2, m), x⟫_𝕜‖ ≤ B) :
    ‖⟪stageAtom 𝕜 θ p k t, x⟫_𝕜‖ ≤ 3 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h1 0)
  dsimp [stageAtom, stagePair]
  rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_add_left]
  set β := ((t + 1 : ℕ) : ℝ) * θ
  have hinv2 : |(1 : ℝ) / Real.sqrt 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (Real.sqrt_pos.mpr two_pos),
      Real.le_sqrt zero_le_one two_pos.le]; norm_num
  set x1 : 𝕜 := (starRingEnd 𝕜) ((Real.sin β : ℝ) : 𝕜) * ⟪ebase2 𝕜 (p + 1, k), x⟫_𝕜
  set x2 : 𝕜 := (starRingEnd 𝕜) ((Real.cos β : ℝ) : 𝕜) *
    ((starRingEnd 𝕜) ((1 / Real.sqrt 2 : ℝ) : 𝕜) *
      (⟪ebase2 𝕜 (p + 2, 2 * k), x⟫_𝕜 + ⟪ebase2 𝕜 (p + 2, 2 * k + 1), x⟫_𝕜))
  have ht1 : ‖x1‖ ≤ B := by
    dsimp [x1]; rw [norm_mul, RCLike.norm_conj, RCLike.norm_ofReal]
    exact (mul_le_mul (Real.abs_sin_le_one β) (h1 k) (norm_nonneg _) zero_le_one).trans
      (one_mul B).le
  have ht2 : ‖x2‖ ≤ 2 * B := by
    dsimp [x2]; rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, RCLike.norm_ofReal,
      RCLike.norm_ofReal]
    have hadd := (norm_add_le _ _).trans (add_le_add (h2 (2 * k)) (h2 (2 * k + 1)))
    calc |Real.cos β| * (|1 / Real.sqrt 2| * ‖_ + _‖)
        ≤ 1 * (1 * (B + B)) := mul_le_mul (Real.abs_cos_le_one β)
            (mul_le_mul hinv2 hadd (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
      _ = 2 * B := by ring
  linarith [norm_sub_le x1 x2]

private def stageVec (𝕜 : Type*) [RCLike 𝕜] (γ θ : ℕ → ℝ) (M : ℕ → ℕ) (q i s : ℕ) :
    lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 :=
  rowVec 𝕜 (q + 1) (M q) (cEb γ θ M q i s) +
    rowVec 𝕜 (q + 2) (M (q + 1)) (fun m ↦ cV γ θ M q i s (m / 2) / Real.sqrt 2)

private lemma inner_ebase2_stageVec {𝕜 : Type*} [RCLike 𝕜] (γ θ : ℕ → ℝ) (M : ℕ → ℕ)
    (q i s p m : ℕ) :
    ⟪ebase2 𝕜 (p, m), stageVec 𝕜 γ θ M q i s⟫_𝕜 =
      (if p = q + 1 ∧ m < M q then ((cEb γ θ M q i s m : ℝ) : 𝕜) else 0) +
        (if p = q + 2 ∧ m < M (q + 1) then
          ((cV γ θ M q i s (m / 2) / Real.sqrt 2 : ℝ) : 𝕜) else 0) := by
  dsimp [stageVec]; rw [inner_add_right, inner_ebase2_rowVec, inner_ebase2_rowVec]

private lemma inner_stageAtom_stageVec {𝕜 : Type*} [RCLike 𝕜] {γ θ : ℕ → ℝ} {M : ℕ → ℕ}
    {q i s : ℕ} (hi : i < M q) (hM : M (q + 1) = 2 * M q) :
    ⟪stageAtom 𝕜 (θ q) q i s, stageVec 𝕜 γ θ M q i s⟫_𝕜 =
      (((γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s * Real.sin (θ q) : ℝ) : 𝕜) := by
  have h1 : ⟪ebase2 𝕜 (q + 1, i), stageVec 𝕜 γ θ M q i s⟫_𝕜 = ((cEb γ θ M q i s i : ℝ) : 𝕜) := by
    rw [inner_ebase2_stageVec, ite_true ⟨rfl, hi⟩,
      ite_false (show ¬ (q + 1 = q + 2 ∧ i < M (q + 1)) by omega), add_zero]
  have h2 : ⟪ebase2 𝕜 (q + 2, 2 * i), stageVec 𝕜 γ θ M q i s⟫_𝕜 =
      ((cV γ θ M q i s i / Real.sqrt 2 : ℝ) : 𝕜) := by
    rw [inner_ebase2_stageVec, ite_false (show ¬ (q + 2 = q + 1 ∧ 2 * i < M q) by omega),
      ite_true (show q + 2 = q + 2 ∧ 2 * i < M (q + 1) by omega), zero_add,
      show (2 * i) / 2 = i by omega]
  have h3 : ⟪ebase2 𝕜 (q + 2, 2 * i + 1), stageVec 𝕜 γ θ M q i s⟫_𝕜 =
      ((cV γ θ M q i s i / Real.sqrt 2 : ℝ) : 𝕜) := by
    rw [inner_ebase2_stageVec, ite_false (show ¬ (q + 2 = q + 1 ∧ 2 * i + 1 < M q) by omega),
      ite_true (show q + 2 = q + 2 ∧ 2 * i + 1 < M (q + 1) by omega), zero_add,
      show (2 * i + 1) / 2 = i by omega]
  dsimp [stageAtom, stagePair]
  rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_add_left,
    h1, h2, h3, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_ofReal]
  dsimp [cEb, cV]; simp only [Nat.lt_irrefl, ↓reduceIte]; norm_cast
  have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hcomb : (1 / Real.sqrt 2) *
      (γ q / Real.sqrt (M q) * Real.cos (θ q) ^ s * Real.sin ((s : ℝ) * θ q) / Real.sqrt 2 +
        γ q / Real.sqrt (M q) * Real.cos (θ q) ^ s * Real.sin ((s : ℝ) * θ q) / Real.sqrt 2) =
      γ q / Real.sqrt (M q) * Real.cos (θ q) ^ s * Real.sin ((s : ℝ) * θ q) := by
    calc (1 / Real.sqrt 2) * (_ / Real.sqrt 2 + _ / Real.sqrt 2)
        = (2 / (Real.sqrt 2 * Real.sqrt 2)) *
            (γ q / Real.sqrt (M q) * Real.cos (θ q) ^ s * Real.sin ((s : ℝ) * θ q)) := by ring
      _ = _ := by rw [h2s]; ring
  have htrig : Real.sin (((s + 1 : ℕ) : ℝ) * θ q) * Real.cos ((s : ℝ) * θ q) -
      Real.cos (((s + 1 : ℕ) : ℝ) * θ q) * Real.sin ((s : ℝ) * θ q) = Real.sin (θ q) := by
    rw [← Real.sin_sub]; congr 1; push_cast; ring
  rw [hcomb]; linear_combination (γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s * htrig

private lemma stageVec_step_eq {𝕜 : Type*} [RCLike 𝕜] {γ θ : ℕ → ℝ} {M : ℕ → ℕ}
    {q i s : ℕ} (hi : i < M q) (hM : M (q + 1) = 2 * M q) :
    stageVec 𝕜 γ θ M q i s -
        (((γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s * Real.sin (θ q) : ℝ) : 𝕜) •
          stageAtom 𝕜 (θ q) q i s =
      stageVec 𝕜 γ θ M q i (s + 1) := by
  apply ext_ebase2; intro p m
  rw [inner_sub_right, inner_smul_right, inner_ebase2_stageVec, inner_ebase2_stageVec]
  dsimp only [stageAtom]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_ebase2_pair,
    inner_ebase2_stagePair]
  by_cases hp1 : p = q + 1 ∧ m = i
  · rcases hp1 with ⟨rfl, rfl⟩
    rw [ite_true (show q + 1 = q + 1 ∧ m < M q from ⟨rfl, hi⟩),
      ite_true (show q + 1 = q + 1 ∧ m < M q from ⟨rfl, hi⟩),
      ite_false (show ¬ (q + 1 = q + 2 ∧ m < M (q + 1)) by omega),
      ite_false (show ¬ (q + 1 = q + 2 ∧ m < M (q + 1)) by omega),
      ite_true (show q + 1 = q + 1 ∧ m = m from ⟨rfl, rfl⟩),
      ite_false (show ¬ (q + 1 = q + 2 ∧ m / 2 = m) by omega)]
    dsimp [cEb]; simp only [Nat.lt_irrefl, ↓reduceIte, add_zero, mul_one, mul_zero, sub_zero]
    norm_cast; have hang : (s : ℝ) * θ q = ((s + 1 : ℕ) : ℝ) * θ q - θ q := by push_cast; ring
    rw [hang, Real.cos_sub, pow_succ]; ring
  · by_cases hp2 : p = q + 2 ∧ m / 2 = i
    · rcases hp2 with ⟨rfl, hdiv⟩; have hm_lt : m < M (q + 1) := by omega
      rw [ite_false (show ¬ (q + 2 = q + 1 ∧ m < M q) by omega),
        ite_false (show ¬ (q + 2 = q + 1 ∧ m < M q) by omega),
        ite_true (show q + 2 = q + 2 ∧ m < M (q + 1) from ⟨rfl, hm_lt⟩),
        ite_true (show q + 2 = q + 2 ∧ m < M (q + 1) from ⟨rfl, hm_lt⟩),
        ite_false (show ¬ (q + 2 = q + 1 ∧ m = i) by omega),
        ite_true (show q + 2 = q + 2 ∧ m / 2 = i from ⟨rfl, hdiv⟩), hdiv]
      dsimp [cV]; simp only [Nat.lt_irrefl, ↓reduceIte, zero_add, mul_zero, zero_sub]
      norm_cast; have hang : (s : ℝ) * θ q = ((s + 1 : ℕ) : ℝ) * θ q - θ q := by push_cast; ring
      rw [hang, Real.sin_sub, pow_succ]; ring
    · rw [ite_false hp1, ite_false hp2]; simp only [mul_zero, sub_zero]; congr 1
      · split_ifs with hr1
        · dsimp [cEb]; split_ifs <;> first | omega | rfl
        · rfl
      · split_ifs with hr2
        · dsimp [cV]; split_ifs <;> first | omega | rfl
        · rfl

private lemma stageVec_zero_zero (𝕜 : Type*) [RCLike 𝕜] (γ θ : ℕ → ℝ) (M : ℕ → ℕ) (q : ℕ) :
    stageVec 𝕜 γ θ M q 0 0 = rowVec 𝕜 (q + 1) (M q) (fun _ ↦ γ q / Real.sqrt (M q)) := by
  dsimp [stageVec]
  have hcE : cEb γ θ M q 0 0 = fun _ ↦ γ q / Real.sqrt (M q) := funext fun k ↦ by
    dsimp [cEb]; split_ifs <;> first | omega | simp
  have hcV : (fun m ↦ cV γ θ M q 0 0 (m / 2) / Real.sqrt 2) = fun _ ↦ 0 := funext fun m ↦ by
    have : cV γ θ M q 0 0 (m / 2) = 0 := by dsimp [cV]; split_ifs <;> first | omega | simp
    simp [this]
  rw [hcE, hcV, rowVec_zero, add_zero]

private lemma stageVec_rollover {𝕜 : Type*} [RCLike 𝕜] {γ θ : ℕ → ℝ} {M N : ℕ → ℕ} {q : ℕ}
    (hNq : 1 ≤ N q) (hθ : θ q = Real.pi / (2 * (N q : ℝ)))
    (hγ : γ (q + 1) = γ q * Real.cos (θ q) ^ N q) (hM : M (q + 1) = 2 * M q)
    (hsqrt : Real.sqrt (M (q + 1)) = Real.sqrt 2 * Real.sqrt (M q)) :
    (∀ i, stageVec 𝕜 γ θ M q i (N q) = stageVec 𝕜 γ θ M q (i + 1) 0) ∧
      stageVec 𝕜 γ θ M q (M q) 0 = stageVec 𝕜 γ θ M (q + 1) 0 0 := by
  have hNθ : (N q : ℝ) * θ q = Real.pi / 2 := by
    rw [hθ]; field_simp [(by exact_mod_cast (by omega : N q ≠ 0) : (N q : ℝ) ≠ 0)]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hcE : cEb γ θ M q i (N q) = cEb γ θ M q (i + 1) 0 := funext fun k ↦ by
      dsimp [cEb]; by_cases hk1 : k < i
      · rw [ite_true hk1, ite_true (show k < i + 1 by omega)]
      · rw [ite_false hk1]; by_cases hk2 : k = i
        · subst hk2; rw [ite_true rfl, ite_true (show k < k + 1 by omega), hNθ,
            Real.cos_pi_div_two, mul_zero]
        · rw [ite_false hk2, ite_false (show ¬ k < i + 1 by omega)]; split_ifs <;> simp
    have hcV : cV γ θ M q i (N q) = cV γ θ M q (i + 1) 0 := funext fun k ↦ by
      dsimp [cV]; by_cases hk1 : k < i
      · rw [ite_true hk1, ite_true (show k < i + 1 by omega)]
      · rw [ite_false hk1]; by_cases hk2 : k = i
        · subst hk2; rw [ite_true rfl, ite_true (show k < k + 1 by omega), hNθ,
            Real.sin_pi_div_two, hγ]; ring
        · rw [ite_false hk2, ite_false (show ¬ k < i + 1 by omega)]; split_ifs <;> simp
    dsimp [stageVec]; rw [hcE, hcV]
  · rw [stageVec_zero_zero]; dsimp [stageVec]
    have hr1 : rowVec 𝕜 (q + 1) (M q) (cEb γ θ M q (M q) 0) =
        rowVec 𝕜 (q + 1) (M q) (fun _ ↦ 0) :=
      rowVec_congr 𝕜 (q + 1) (M q) fun k hk ↦ by dsimp [cEb]; exact ite_true hk _ _
    have hr2 : rowVec 𝕜 (q + 2) (M (q + 1)) (fun m ↦ cV γ θ M q (M q) 0 (m / 2) / Real.sqrt 2) =
        rowVec 𝕜 (q + 2) (M (q + 1)) (fun _ ↦ γ (q + 1) / Real.sqrt (M (q + 1))) :=
      rowVec_congr 𝕜 (q + 2) (M (q + 1)) fun m hm ↦ by
        have hdiv : m / 2 < M q := by omega
        dsimp [cV]; rw [ite_true hdiv, hsqrt]; ring
    rw [hr1, rowVec_zero, zero_add, hr2]

private lemma exists_counterexample_lp_of_antitone_pos (𝕜 : Type*) [RCLike 𝕜] {τ : ℕ → ℝ}
    (hτ₀ : ∀ k, 0 ≤ τ k) (hτ₁ : ∀ k, τ k ≤ 1) (hanti : Antitone τ) (hpos : ∀ k, 0 < τ k)
    (hsum : Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))) :
    ∃ (D : Set (lp (fun _ : ℕ × ℕ ↦ 𝕜) 2)) (f : lp (fun _ : ℕ × ℕ ↦ 𝕜) 2)
      (r φ : ℕ → lp (fun _ : ℕ × ℕ ↦ 𝕜) 2),
      IsHilbertDictionary 𝕜 D ∧ IsWeakGreedyRealization 𝕜 D τ f r φ ∧
        ¬ Tendsto r atTop (nhds 0) := by
  obtain ⟨R₀, _, htail⟩ := exists_dyadic_tail_small hanti hpos hsum
  let K₀ : ℕ := 2 ^ R₀; let M : ℕ → ℕ := fun q ↦ 2 ^ (R₀ + q)
  let N : ℕ → ℕ := fun q ↦ ⌊1 / (8 * τ (M q))⌋₊
  have hK₀_pos : 1 ≤ K₀ := Nat.one_le_two_pow
  have hM_pos : ∀ q, 1 ≤ M q := fun _ ↦ Nat.one_le_two_pow
  have hM_succ : ∀ q, M (q + 1) = 2 * M q := fun q ↦ by
    dsimp [M]; rw [← Nat.add_assoc, pow_add, pow_one, mul_comm]
  have hsqrt_succ : ∀ q, Real.sqrt (M (q + 1)) = Real.sqrt 2 * Real.sqrt (M q) := fun q ↦ by
    rw [hM_succ q, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul two_pos.le]
  have hτ_small : ∀ q, τ (M q) < 1 / 1000 := fun q ↦ by
    dsimp [M]
    refine (?_ : τ (2 ^ (R₀ + q)) ≤
      ∑ p ∈ Finset.range (q + 1), τ (2 ^ (R₀ + p))).trans_lt (htail (q + 1))
    rw [Finset.sum_range_succ]
    linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.range q) ↦ (hpos (2 ^ (R₀ + p))).le]
  have hN_ge2 : ∀ q, 2 ≤ N q := fun q ↦ by
    refine (by omega : 2 ≤ 125).trans (Nat.le_floor ?_)
    rw [le_div_iff₀ (by positivity [hpos (M q)] : 0 < 8 * τ (M q))]
    norm_num; linarith [hτ_small q]
  have hN_le : ∀ q, (N q : ℝ) ≤ 1 / (8 * τ (M q)) := fun q ↦
    Nat.floor_le (by positivity [hpos (M q)])
  have hsumN : ∀ q, ∑ p ∈ Finset.range q, (2 / (N p : ℝ)) ≤ 1 / 2 := fun q ↦ by
    have hterm : ∀ p, 2 / (N p : ℝ) ≤ 32 * τ (2 ^ (R₀ + p)) := fun p ↦ by
      have hNp1 : (1 : ℝ) ≤ (N p : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2).trans (hN_ge2 p)
      have hlt : 1 / (8 * τ (M p)) < 2 * (N p : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by linarith)
      rw [div_lt_iff₀ (by positivity [hpos (M p)])] at hlt
      rw [div_le_iff₀ (by linarith)]; dsimp [M] at hlt; linarith
    calc ∑ p ∈ Finset.range q, (2 / (N p : ℝ))
        ≤ ∑ p ∈ Finset.range q, (32 * τ (2 ^ (R₀ + p))) := Finset.sum_le_sum fun p _ ↦ hterm p
      _ = 32 * ∑ p ∈ Finset.range q, τ (2 ^ (R₀ + p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 1 / 2 := by linarith [htail q]
  let θ : ℕ → ℝ := fun q ↦ Real.pi / (2 * (N q : ℝ)); let γ : ℕ → ℝ := stageGamma N
  have hγ_bounds : ∀ q, 1 / 2 ≤ γ q ∧ γ q ≤ 1 := fun q ↦
    ⟨by linarith [(stageGamma_bounds hN_ge2 hsumN q).1, hsumN q],
      (stageGamma_bounds hN_ge2 hsumN q).2⟩
  have hS_ge_M : ∀ q, M q ≤ stageStart K₀ M N q := fun q ↦ by
    induction q with
    | zero => simp [stageStart, M, K₀]
    | succ q ih =>
      dsimp [stageStart] at ih ⊢; rw [Finset.sum_range_succ, hM_succ q]
      have : M q ≤ M q * N q := Nat.le_mul_of_pos_right _ ((by omega : 0 < 2).trans_le (hN_ge2 q))
      omega
  let φ : ℕ → lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 := fun n ↦
    match greedyState K₀ M N n with
    | Sum.inl j => ebase2 𝕜 (0, j) | Sum.inr (q, i, s) => stageAtom 𝕜 (θ q) q i s
  let r : ℕ → lp (fun _ : ℕ × ℕ ↦ 𝕜) 2 := fun n ↦
    match greedyState K₀ M N n with
    | Sum.inl j => peelVec 𝕜 K₀ (M 0) j | Sum.inr (q, i, s) => stageVec 𝕜 γ θ M q i s
  let D : Set (lp (fun _ : ℕ × ℕ ↦ 𝕜) 2) := Set.range (ebase2 𝕜) ∪ Set.range φ
  have hbase_dict : IsHilbertDictionary 𝕜 (Set.range (ebase2 𝕜)) :=
    isHilbertDictionary_range_single 𝕜 (ℕ × ℕ)
  have hD : IsHilbertDictionary 𝕜 D := ⟨by
      rintro g (hg | ⟨n, rfl⟩)
      · exact hbase_dict.norm_eq_one hg
      · dsimp [φ]; rcases greedyState K₀ M N n with j | ⟨q, i, s⟩
        · exact hbase_dict.norm_eq_one ⟨_, rfl⟩
        · exact norm_stageAtom _ _ _ _,
    top_unique <| hbase_dict.2 ▸
      Submodule.topologicalClosure_mono (Submodule.span_mono Set.subset_union_left)⟩
  refine ⟨D, r 0, r, φ, hD, ⟨rfl, fun n ↦ ⟨⟨Or.inr ⟨n, rfl⟩, ?_⟩, ?_⟩⟩, ?_⟩
  · have hsp := greedyState_spec hK₀_pos hM_pos hN_ge2 n
    rcases hst : greedyState K₀ M N n with j | ⟨q, i, s⟩ <;> rw [hst] at hsp
    · have hj : j < K₀ := hsp.1.symm ▸ hsp.2
      have hr_eq : r n = peelVec 𝕜 K₀ (M 0) j := by dsimp only [r]; rw [hst]
      have hφ_in : ‖⟪φ n, r n⟫_𝕜‖ = 4 := by
        rw [show φ n = ebase2 𝕜 (0, j) by dsimp only [φ]; rw [hst], hr_eq, inner_ebase2_peelVec,
          ite_true ⟨rfl, hj⟩, ite_true le_rfl,
          ite_false (show ¬ (0 = 1 ∧ j < M 0) by omega)]; norm_num
      have hp_pos : ∀ p m, 1 ≤ p → ‖⟪ebase2 𝕜 (p, m), peelVec 𝕜 K₀ (M 0) j⟫_𝕜‖ ≤ 1 :=
        fun p m hp ↦ by
          rw [inner_ebase2_peelVec, ite_false (show ¬ (p = 0 ∧ m < K₀) by omega), zero_add]
          split_ifs
          · rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
            exact div_le_one_of_le₀
              (by rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast hM_pos 0)
              (by positivity)
          · simp
      have hp_zero : ∀ m, ‖⟪ebase2 𝕜 (0, m), peelVec 𝕜 K₀ (M 0) j⟫_𝕜‖ ≤ 4 := fun m ↦ by
        rw [inner_ebase2_peelVec, ite_false (show ¬ (0 = 1 ∧ m < M 0) by omega), add_zero]
        split_ifs <;> norm_num
      have hsup_le : sSup ((fun g ↦ ‖⟪g, r n⟫_𝕜‖) '' D) ≤ 4 := by
        refine csSup_le ⟨‖⟪φ 0, r n⟫_𝕜‖, ⟨φ 0, Or.inr ⟨0, rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨g, (⟨⟨p, m⟩, rfl⟩ | ⟨m, rfl⟩), rfl⟩ <;> dsimp only <;> rw [hr_eq]
        · rcases p with _ | p
          · exact hp_zero m
          · exact (hp_pos (p + 1) m (by omega)).trans (by norm_num)
        · dsimp only [φ]; rcases greedyState K₀ M N m with k | ⟨p, k, t⟩
          · exact hp_zero k
          · exact (norm_inner_stageAtom_le _ _ _ _
              (fun l ↦ hp_pos _ l (by omega)) (fun l ↦ hp_pos _ l (by omega))).trans (by norm_num)
      have hsup_nn : 0 ≤ sSup ((fun g ↦ ‖⟪g, r n⟫_𝕜‖) '' D) :=
        (norm_nonneg _).trans
          (le_csSup (hD.bddAbove_norm_inner (r n)) ⟨φ 0, Or.inr ⟨0, rfl⟩, rfl⟩)
      rw [hφ_in]; nlinarith [hτ₀ n, hτ₁ n]
    · rcases hsp with ⟨hi_lt, hs_lt, hpos_eq⟩
      have hNq_pos : 0 < N q := (by omega : 0 < 2).trans_le (hN_ge2 q)
      have hsqrtM_pos : 0 < Real.sqrt (M q) := Real.sqrt_pos.mpr (by exact_mod_cast hM_pos q)
      have hθ_pos : 0 < θ q := by dsimp [θ]; positivity [Real.pi_pos]
      have hθ_le : θ q ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos
        (by exact_mod_cast (by linarith [hN_ge2 q] : 2 ≤ 2 * N q))
      have hcos_nn : 0 ≤ Real.cos (θ q) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
      have hsin_ge : 1 / (N q : ℝ) ≤ Real.sin (θ q) := by
        have hj := Real.mul_le_sin hθ_pos.le hθ_le
        have heq : 2 / Real.pi * θ q = 1 / (N q : ℝ) := by
          dsimp [θ]; field_simp [Real.pi_pos.ne', (by exact_mod_cast hNq_pos.ne' : (N q : ℝ) ≠ 0)]
        linarith
      have hγ_cos_ge : 1 / 2 ≤ γ q * Real.cos (θ q) ^ s :=
        ((hγ_bounds (q + 1)).1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hcos_nn (Real.cos_le_one _) hs_lt.le)
          (by linarith [(hγ_bounds q).1]))
      have hr_eq : r n = stageVec 𝕜 γ θ M q i s := by dsimp only [r]; rw [hst]
      have hφ_eq : φ n = stageAtom 𝕜 (θ q) q i s := by dsimp only [φ]; rw [hst]
      have hφ_ge : 4 * τ (M q) / Real.sqrt (M q) ≤ ‖⟪φ n, r n⟫_𝕜‖ := by
        have hsin_nn : 0 ≤ Real.sin (θ q) := (by positivity : (0 : ℝ) ≤ 1 / N q).trans hsin_ge
        have hval_nn : 0 ≤ (γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s * Real.sin (θ q) :=
          mul_nonneg (mul_nonneg (div_nonneg (by linarith [(hγ_bounds q).1]) hsqrtM_pos.le)
            (pow_nonneg hcos_nn s)) hsin_nn
        rw [hφ_eq, hr_eq, inner_stageAtom_stageVec hi_lt (hM_succ q),
          RCLike.norm_ofReal, abs_of_nonneg hval_nn]
        have hfl := (le_div_iff₀ (by positivity [hpos (M q)] : 0 < 8 * τ (M q))).mp (hN_le q)
        have hprod : 4 * τ (M q) ≤ γ q * Real.cos (θ q) ^ s * Real.sin (θ q) :=
          (by rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N q)]; linarith :
            4 * τ (M q) ≤ 1 / (2 * (N q : ℝ))).trans
            (by calc 1 / (2 * (N q : ℝ)) = (1 / 2) * (1 / (N q : ℝ)) := by ring
              _ ≤ _ := mul_le_mul hγ_cos_ge hsin_ge (by positivity) (by linarith))
        calc 4 * τ (M q) / Real.sqrt (M q)
            ≤ (γ q * Real.cos (θ q) ^ s * Real.sin (θ q)) / Real.sqrt (M q) :=
              div_le_div_of_nonneg_right hprod hsqrtM_pos.le
          _ = (γ q / Real.sqrt (M q)) * Real.cos (θ q) ^ s * Real.sin (θ q) := by ring
      have hbase_le : ∀ x, ‖⟪ebase2 𝕜 x, r n⟫_𝕜‖ ≤ 1 / Real.sqrt (M q) := fun ⟨p, m⟩ ↦ by
        rw [hr_eq, inner_ebase2_stageVec]
        have hc_le := fun k ↦ abs_cEb_cV_le (q := q) (by linarith [(hγ_bounds q).1])
          (hγ_bounds q).2 (by linarith [(hγ_bounds (q + 1)).1]) (hγ_bounds (q + 1)).2
          hcos_nn hsqrtM_pos i s k
        by_cases hp1 : p = q + 1 ∧ m < M q
        · rw [ite_true hp1, ite_false (show ¬ (p = q + 2 ∧ m < M (q + 1)) by omega), add_zero,
            RCLike.norm_ofReal]; exact (hc_le m).1
        · rw [ite_false hp1, zero_add]; split_ifs
          · rw [RCLike.norm_ofReal, abs_div,
              abs_of_nonneg (show (0 : ℝ) ≤ Real.sqrt 2 by positivity)]
            have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := by
              rw [Real.le_sqrt zero_le_one two_pos.le]; norm_num
            exact (div_le_self (abs_nonneg _) h1_le).trans (hc_le (m / 2)).2
          · rw [norm_zero]; positivity
      have hsup_le : sSup ((fun g ↦ ‖⟪g, r n⟫_𝕜‖) '' D) ≤ 4 / Real.sqrt (M q) := by
        refine csSup_le ⟨‖⟪φ 0, r n⟫_𝕜‖, ⟨φ 0, Or.inr ⟨0, rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨g, (⟨x, rfl⟩ | ⟨m, rfl⟩), rfl⟩ <;> dsimp only
        · exact (hbase_le x).trans (div_le_div_of_nonneg_right (by norm_num) hsqrtM_pos.le)
        · dsimp only [φ]; rcases greedyState K₀ M N m with k | ⟨p, k, t⟩
          · exact (hbase_le (0, k)).trans (div_le_div_of_nonneg_right (by norm_num) hsqrtM_pos.le)
          · exact (norm_inner_stageAtom_le _ _ _ _
              (fun l ↦ hbase_le _) (fun l ↦ hbase_le _)).trans
              (by rw [show 3 * (1 / Real.sqrt (M q)) = 3 / Real.sqrt (M q) by ring]
                  exact div_le_div_of_nonneg_right (by norm_num) hsqrtM_pos.le)
      have hτ_le : τ n ≤ τ (M q) := hanti (by have := hS_ge_M q; omega)
      calc τ n * sSup ((fun g ↦ ‖⟪g, r n⟫_𝕜‖) '' D)
          ≤ τ n * (4 / Real.sqrt (M q)) := mul_le_mul_of_nonneg_left hsup_le (hτ₀ n)
        _ ≤ τ (M q) * (4 / Real.sqrt (M q)) := mul_le_mul_of_nonneg_right hτ_le (by positivity)
        _ = 4 * τ (M q) / Real.sqrt (M q) := by ring
        _ ≤ ‖⟪φ n, r n⟫_𝕜‖ := hφ_ge
  · rw [weakGreedyResidual_apply]; have hsp := greedyState_spec hK₀_pos hM_pos hN_ge2 n
    dsimp only [r, φ, greedyState]
    rcases hst : greedyState K₀ M N n with j | ⟨q, i, s⟩ <;> rw [hst] at hsp <;> dsimp only at hsp
    · have hj : j < K₀ := hsp.1.symm ▸ hsp.2
      have hin : ⟪ebase2 𝕜 (0, j), peelVec 𝕜 K₀ (M 0) j⟫_𝕜 = 4 := by
        rw [inner_ebase2_peelVec, ite_true ⟨rfl, hj⟩, ite_true le_rfl,
          ite_false (show ¬ (0 = 1 ∧ j < M 0) by omega)]; simp; norm_cast
      rw [hin, peelVec_step hj]; dsimp only [nextGreedyState]; split_ifs with hj1
      · rfl
      · have hjK : j + 1 = K₀ := by omega
        dsimp only; rw [hjK, stageVec_zero_zero]; dsimp [peelVec, γ, stageGamma]
        have hz : rowVec 𝕜 0 K₀ (fun k ↦ if K₀ ≤ k then 4 else 0) = rowVec 𝕜 0 K₀ (fun _ ↦ 0) :=
          rowVec_congr 𝕜 0 K₀ fun k hk ↦ ite_false (by omega) _ _
        rw [hz, rowVec_zero, zero_add]
    · rcases hsp with ⟨hi, _, _⟩
      rw [inner_stageAtom_stageVec hi (hM_succ q), stageVec_step_eq hi (hM_succ q)]
      have hroll := stageVec_rollover (𝕜 := 𝕜) (γ := γ) (θ := θ) (M := M) (N := N) (q := q)
        ((by omega : 1 ≤ 2).trans (hN_ge2 q)) rfl rfl (hM_succ q) (hsqrt_succ q)
      dsimp only [nextGreedyState]; split_ifs with hs1 hi1
      · rfl
      · have hs_eq : s + 1 = N q := by omega
        dsimp only; rw [hs_eq, hroll.1 i]
      · have hs_eq : s + 1 = N q := by omega
        have hi_eq : i + 1 = M q := by omega
        dsimp only; rw [hs_eq, hroll.1 i, hi_eq, hroll.2]
  · intro htend
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp htend))
      (1 / 4) (by positivity)
    have ⟨hge, hstN⟩ := greedyState_stageStart hK₀_pos hM_pos hN_ge2 N₀
    have hlt := hN₀ (stageStart K₀ M N N₀) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hr_SN : r (stageStart K₀ M N N₀) =
        rowVec 𝕜 (N₀ + 1) (M N₀) (fun _ ↦ γ N₀ / Real.sqrt (M N₀)) := by
      dsimp only [r]; rw [hstN]; dsimp only; rw [stageVec_zero_zero]
    have hM_posR : (0 : ℝ) < (M N₀ : ℝ) := by exact_mod_cast hM_pos N₀
    have hsq_eq : ‖r (stageStart K₀ M N N₀)‖ ^ 2 = γ N₀ ^ 2 := by
      rw [hr_SN, norm_rowVec_const_sq, div_pow, Real.sq_sqrt hM_posR.le]; field_simp [hM_posR.ne']
    nlinarith [(hγ_bounds N₀).1, norm_nonneg (r (stageStart K₀ M N N₀))]

end NecessityHelpers

/-- The Livshitz–Temlyakov necessity theorem: for any scalar field `𝕜` (`[RCLike 𝕜]`) and any
monotone or antitone weakness sequence `τ : ℕ → ℝ` with `0 ≤ τ k ≤ 1` and
`Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))`, there exist a complete `𝕜`-inner product space
`H : Type u`, a Hilbert dictionary `D : Set H`, a target `f : H`, and a weak greedy realization
`(r, φ)` whose residuals `r n` do not converge to `0`. -/
theorem exists_weakGreedy_not_tendsto_zero_of_summable (𝕜 : Type*) [RCLike 𝕜] {τ : ℕ → ℝ}
    (hτ₀ : ∀ k, 0 ≤ τ k) (hτ₁ : ∀ k, τ k ≤ 1) (hmono : Monotone τ ∨ Antitone τ)
    (hsum : Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ))) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
      (D : Set H) (f : H) (r φ : ℕ → H),
      IsHilbertDictionary 𝕜 D ∧ IsWeakGreedyRealization 𝕜 D τ f r φ ∧
        ¬ Tendsto r atTop (nhds 0) := by
  rcases summable_sq_or_antitone_pos hτ₀ hmono hsum with hsq | ⟨hanti, hpos⟩
  · obtain ⟨D₀, f₀, r₀, φ₀, hD₀, hr₀, hnot⟩ :=
      exists_counterexample_lp_of_summable_sq 𝕜 hτ₀ hτ₁ hsq
    exact lift_lp_counterexample.{u} 𝕜 hD₀ hr₀ hnot
  · obtain ⟨D₀, f₀, r₀, φ₀, hD₀, hr₀, hnot⟩ :=
      exists_counterexample_lp_of_antitone_pos 𝕜 hτ₀ hτ₁ hanti hpos hsum
    exact lift_lp_counterexample.{u} 𝕜 hD₀ hr₀ hnot

/-! ### 5. The Temlyakov–Livshitz Characterization Theorem -/

/-- Residual-convergence form of the Temlyakov–Livshitz characterization theorem. -/
theorem weakGreedy_tendsto_zero_iff_not_summable (𝕜 : Type*) [RCLike 𝕜] {τ : ℕ → ℝ}
    (hτ₀ : ∀ k, 0 ≤ τ k) (hτ₁ : ∀ k, τ k ≤ 1) (hmono : Monotone τ ∨ Antitone τ) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      (D : Set H), IsHilbertDictionary 𝕜 D → ∀ (f : H) (r φ : ℕ → H),
        IsWeakGreedyRealization 𝕜 D τ f r φ → Tendsto r atTop (nhds 0)) ↔
      ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ)) := by
  refine ⟨fun hall hsum ↦ ?_, fun hdiv H _ _ _ D hD f r φ hr ↦
    hr.tendsto_zero_of_not_summable hD hτ₀ hdiv⟩
  obtain ⟨H, instN, instI, instC, D, f, r, φ, hD, hr, hnot⟩ :=
    exists_weakGreedy_not_tendsto_zero_of_summable.{u} 𝕜 hτ₀ hτ₁ hmono hsum
  exact hnot (@hall H instN instI instC D hD f r φ hr)

/-- Partial-sum form of the Temlyakov–Livshitz characterization theorem. -/
theorem weakGreedy_converges_iff_not_summable (𝕜 : Type*) [RCLike 𝕜] {τ : ℕ → ℝ}
    (hτ₀ : ∀ k, 0 ≤ τ k) (hτ₁ : ∀ k, τ k ≤ 1) (hmono : Monotone τ ∨ Antitone τ) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      (D : Set H), IsHilbertDictionary 𝕜 D → ∀ (f : H) (r φ : ℕ → H),
        IsWeakGreedyRealization 𝕜 D τ f r φ →
          Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ⟪φ j, r j⟫_𝕜 • φ j) atTop (nhds f)) ↔
      ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ)) := by
  rw [← weakGreedy_tendsto_zero_iff_not_summable.{u} 𝕜 hτ₀ hτ₁ hmono]
  refine forall_congr' fun H ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun D ↦ imp_congr_right fun _ ↦
      forall_congr' fun f ↦ forall_congr' fun r ↦ forall_congr' fun φ ↦
        imp_congr_right fun hr ↦ hr.tendsto_sum_iff_tendsto_residual_zero

/-! ### 6. Concrete Benchmark Specializations -/

section Benchmarks

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every weak greedy realization with positive constant weakness `c > 0` converges strongly
to `0` in any complete inner product space. -/
theorem IsWeakGreedyRealization.tendsto_zero_of_const [CompleteSpace H] {D : Set H}
    (hD : IsHilbertDictionary 𝕜 D) {c : ℝ} (hc : 0 < c) {f : H} {r φ : ℕ → H}
    (hr : IsWeakGreedyRealization 𝕜 D (fun _ ↦ c) f r φ) :
    Tendsto r atTop (nhds 0) := by
  refine hr.tendsto_zero_of_not_summable hD (fun _ ↦ hc.le) fun hsum ↦ ?_
  have hshift : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) :=
    (hsum.mul_left c⁻¹).congr fun k ↦ by push_cast; field_simp [hc.ne']
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hshift)

/-- Partial-sum convergence for constant positive weakness `c > 0`. -/
theorem IsWeakGreedyRealization.tendsto_sum_of_const [CompleteSpace H] {D : Set H}
    (hD : IsHilbertDictionary 𝕜 D) {c : ℝ} (hc : 0 < c) {f : H} {r φ : ℕ → H}
    (hr : IsWeakGreedyRealization 𝕜 D (fun _ ↦ c) f r φ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ⟪φ k, r k⟫_𝕜 • φ k) atTop (nhds f) :=
  hr.tendsto_sum_iff_tendsto_residual_zero.mpr (hr.tendsto_zero_of_const hD hc)

end Benchmarks

/-- Concrete divergence witness for the rapidly decaying weakness sequence
`τ k = 1 / ((k : ℝ) + 1) ^ 2`. -/
theorem exists_weakGreedy_not_tendsto_zero_inv_sq (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
      (D : Set H) (f : H) (r φ : ℕ → H),
      IsHilbertDictionary 𝕜 D ∧
        IsWeakGreedyRealization 𝕜 D (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) f r φ ∧
        ¬ Tendsto r atTop (nhds 0) := by
  refine exists_weakGreedy_not_tendsto_zero_of_summable.{u} 𝕜 (fun _ ↦ by positivity)
    (fun k ↦ ?_) (Or.inr fun m n hmn ↦ ?_) ?_
  · rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  · refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) 2
  · have hshift : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
    exact hshift.congr fun k ↦ by rw [div_div, ← pow_succ]

end InnerProductSpace
