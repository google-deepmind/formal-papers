module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# $R$-Continuity, Sequentially Closed Graphs, and Local Compactness Criterion

This module develops $R$-continuity (`PaperLib.MonotoneOperator.IsRContinuousAt`,
`PaperLib.MonotoneOperator.IsGloballyRContinuousAt`), local sequential graph closedness
(`PaperLib.MonotoneOperator.IsSeqClosedGraphAt`), and sequential weak-to-strong graph closedness
(`PaperLib.MonotoneOperator.IsSeqWeakToStrongClosed`) for set-valued operators on normed and
real inner product spaces:

1. **Definitions and basic characterizations**: `_def` and `@[grind =]` `_iff` lemmas,
   equivalence between closed-ball and open-ball neighborhoods in `IsRContinuousAt`
   (`PaperLib.MonotoneOperator.isRContinuousAt_iff_ball`), bridge from weakly sequentially closed
   graphs (`MonotoneOperator.HasWeaklySeqClosedGraph`) to `IsSeqWeakToStrongClosed`, and
   vanishing of `Metric.infDist` along sequences converging to `x₀`
   (`PaperLib.MonotoneOperator.IsRContinuousAt.tendsto_infDist_zero`).
2. **Local compactness criterion**: any set-valued operator with sequentially closed graph at `0`
   that maps a punctured closed ball around `0` into a compact set is $R$-continuous at `0`
   (`PaperLib.MonotoneOperator.isRContinuousAt_zero_of_isSeqClosedGraphAt_of_locallyCompact`).
3. **Nontrivial witnesses**: positive and negative witnesses separating $R$-continuous closed-graph
   operators from non-$R$-continuous set-valued maps on `ℝ`.

## Main declarations

- `PaperLib.MonotoneOperator.IsRContinuousAt`, `PaperLib.MonotoneOperator.isRContinuousAt_def`,
  `PaperLib.MonotoneOperator.isRContinuousAt_iff`,
  `PaperLib.MonotoneOperator.isRContinuousAt_iff_ball`
- `PaperLib.MonotoneOperator.IsGloballyRContinuousAt`,
  `PaperLib.MonotoneOperator.isGloballyRContinuousAt_def`,
  `PaperLib.MonotoneOperator.isGloballyRContinuousAt_iff`,
  `PaperLib.MonotoneOperator.IsGloballyRContinuousAt.isRContinuousAt`
- `PaperLib.MonotoneOperator.IsSeqClosedGraphAt`,
  `PaperLib.MonotoneOperator.isSeqClosedGraphAt_def`,
  `PaperLib.MonotoneOperator.isSeqClosedGraphAt_iff`,
  `PaperLib.MonotoneOperator.IsSeqClosedGraphAt.isClosed_apply`
- `PaperLib.MonotoneOperator.IsSeqWeakToStrongClosed`,
  `PaperLib.MonotoneOperator.isSeqWeakToStrongClosed_def`,
  `PaperLib.MonotoneOperator.isSeqWeakToStrongClosed_iff`,
  `PaperLib.MonotoneOperator.HasWeaklySeqClosedGraph.isSeqWeakToStrongClosed`,
  `PaperLib.MonotoneOperator.IsSeqWeakToStrongClosed.isSeqClosedGraphAt`
- `PaperLib.MonotoneOperator.IsRContinuousAt.tendsto_infDist_zero`
- `PaperLib.MonotoneOperator.isRContinuousAt_zero_of_isSeqClosedGraphAt_of_locallyCompact`
- `PaperLib.MonotoneOperator.exists_isRContinuousAt_and_not_isRContinuousAt`

## References

* Ba Khiet Le, Zakaria Mazgouri, Michel Théra, *Splitting Algorithms Using Pairs Monotonicity to
  Solve the Sum of Two Non-monotone Operators Problem*, arXiv:2609.27974 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology
open _root_.MonotoneOperator
open scoped InnerProductSpace

namespace PaperLib.MonotoneOperator

section Defs

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A set-valued operator `A : E → Set F` is *$R$-continuous at `x₀`* if `x₀ ∈ effectiveDomain A`
and there exist `σ > 0` and a nondecreasing modulus `ρ : ℝ → ℝ` on `[0, ∞)` with `ρ 0 = 0` and
`lim_{r → 0⁺} ρ r = 0` such that `∀ x ∈ closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀,
‖y - y₀‖ ≤ ρ ‖x - x₀‖`. -/
@[expose] def IsRContinuousAt (A : E → Set F) (x₀ : E) : Prop :=
  x₀ ∈ effectiveDomain A ∧
    ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
      MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsRContinuousAt`. -/
theorem isRContinuousAt_def (A : E → Set F) (x₀ : E) :
    IsRContinuousAt A x₀ =
      (x₀ ∈ effectiveDomain A ∧
        ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
          MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
          ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsRContinuousAt`. -/
@[grind =]
theorem isRContinuousAt_iff {A : E → Set F} {x₀ : E} :
    IsRContinuousAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
          MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
          ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖ :=
  Iff.rfl

/-- A set-valued operator `A : E → Set F` is *globally $R$-continuous at `x₀`* if `x₀ ∈
effectiveDomain A` and there exists a nondecreasing modulus `ρ : ℝ → ℝ` on `[0, ∞)` with `ρ 0 = 0`
and `lim_{r → 0⁺} ρ r = 0` such that the estimate holds for all `x : E`. -/
@[expose] def IsGloballyRContinuousAt (A : E → Set F) (x₀ : E) : Prop :=
  x₀ ∈ effectiveDomain A ∧
    ∃ ρ : ℝ → ℝ,
      MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
      ∀ x : E, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsGloballyRContinuousAt`. -/
theorem isGloballyRContinuousAt_def (A : E → Set F) (x₀ : E) :
    IsGloballyRContinuousAt A x₀ =
      (x₀ ∈ effectiveDomain A ∧
        ∃ ρ : ℝ → ℝ,
          MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
          ∀ x : E, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsGloballyRContinuousAt`. -/
@[grind =]
theorem isGloballyRContinuousAt_iff {A : E → Set F} {x₀ : E} :
    IsGloballyRContinuousAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∃ ρ : ℝ → ℝ,
          MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
          ∀ x : E, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖ :=
  Iff.rfl

/-- Every globally $R$-continuous operator at `x₀` is $R$-continuous at `x₀`. -/
theorem IsGloballyRContinuousAt.isRContinuousAt {A : E → Set F} {x₀ : E}
    (h : IsGloballyRContinuousAt A x₀) : IsRContinuousAt A x₀ := by
  rcases h with ⟨hdom, ρ, hmono, h0, hlim, hbound⟩
  exact ⟨hdom, 1, zero_lt_one, ρ, hmono, h0, hlim, fun x _ y hy ↦ hbound x y hy⟩

/-- Open-ball neighborhood characterization of `PaperLib.MonotoneOperator.IsRContinuousAt`. -/
theorem isRContinuousAt_iff_ball {A : E → Set F} {x₀ : E} :
    IsRContinuousAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
          MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
          ∀ x ∈ Metric.ball x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ ρ ‖x - x₀‖ := by
  constructor
  · rintro ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
    exact ⟨hdom, σ, hσ, ρ, hmono, h0, hlim,
      fun x hx y hy ↦ hbound x (Metric.ball_subset_closedBall hx) y hy⟩
  · rintro ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
    refine ⟨hdom, σ / 2, half_pos hσ, ρ, hmono, h0, hlim, fun x hx y hy ↦ ?_⟩
    exact hbound x (Metric.closedBall_subset_ball (half_lt_self hσ) hx) y hy

/-- Sequential graph closedness of `A : E → Set F` at `x₀ ∈ effectiveDomain A`. -/
@[expose] def IsSeqClosedGraphAt (A : E → Set F) (x₀ : E) : Prop :=
  x₀ ∈ effectiveDomain A ∧
    ∀ (x : ℕ → E) (y : ℕ → F) (y₀ : F),
      (∀ k, y k ∈ A (x k)) → Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A x₀

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsSeqClosedGraphAt`. -/
theorem isSeqClosedGraphAt_def (A : E → Set F) (x₀ : E) :
    IsSeqClosedGraphAt A x₀ =
      (x₀ ∈ effectiveDomain A ∧
        ∀ (x : ℕ → E) (y : ℕ → F) (y₀ : F),
          (∀ k, y k ∈ A (x k)) → Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A x₀) :=
  rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsSeqClosedGraphAt`. -/
@[grind =]
theorem isSeqClosedGraphAt_iff {A : E → Set F} {x₀ : E} :
    IsSeqClosedGraphAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∀ (x : ℕ → E) (y : ℕ → F) (y₀ : F),
          (∀ k, y k ∈ A (x k)) → Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A x₀ :=
  Iff.rfl

end Defs

section GraphProperties

variable {E F : Type*}

/-- Sequential weak-to-strong graph closedness of `A : E → Set F`: if `u_k ∈ A(x_k)`,
`x_k ⇀ x₀` weakly, and `u_k → u₀` in the topology of `F`, then `u₀ ∈ A(x₀)`. -/
@[expose] def IsSeqWeakToStrongClosed [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [TopologicalSpace F] (A : E → Set F) : Prop :=
  ∀ (x : ℕ → E) (u : ℕ → F) (x₀ : E) (u₀ : F),
    (∀ k, u k ∈ A (x k)) →
      Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
      Tendsto u atTop (𝓝 u₀) → u₀ ∈ A x₀

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsSeqWeakToStrongClosed`. -/
theorem isSeqWeakToStrongClosed_def [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [TopologicalSpace F] (A : E → Set F) :
    IsSeqWeakToStrongClosed A =
      (∀ (x : ℕ → E) (u : ℕ → F) (x₀ : E) (u₀ : F),
        (∀ k, u k ∈ A (x k)) →
          Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
          Tendsto u atTop (𝓝 u₀) → u₀ ∈ A x₀) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsSeqWeakToStrongClosed`. -/
@[grind =]
theorem isSeqWeakToStrongClosed_iff [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [TopologicalSpace F] {A : E → Set F} :
    IsSeqWeakToStrongClosed A ↔
      ∀ (x : ℕ → E) (u : ℕ → F) (x₀ : E) (u₀ : F),
        (∀ k, u k ∈ A (x k)) →
          Tendsto (fun k ↦ toWeakSpace ℝ E (x k)) atTop (𝓝 (toWeakSpace ℝ E x₀)) →
          Tendsto u atTop (𝓝 u₀) → u₀ ∈ A x₀ :=
  Iff.rfl

/-- Every operator with a weakly sequentially closed graph is sequentially weak-to-strong closed. -/
theorem HasWeaklySeqClosedGraph.isSeqWeakToStrongClosed
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {A : E → Set F} (hA : HasWeaklySeqClosedGraph A) :
    IsSeqWeakToStrongClosed A := by
  intro x u x₀ u₀ hmem hx hu
  exact hA x u x₀ u₀ hmem hx ((toWeakSpaceCLM ℝ F).continuous.tendsto u₀ |>.comp hu)

/-- Sequential weak-to-strong closedness implies sequential graph closedness at every point of
`effectiveDomain A`. -/
theorem IsSeqWeakToStrongClosed.isSeqClosedGraphAt
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F]
    {A : E → Set F} (hA : IsSeqWeakToStrongClosed A) {x₀ : E} (hx₀ : x₀ ∈ effectiveDomain A) :
    IsSeqClosedGraphAt A x₀ := by
  refine ⟨hx₀, fun x y y₀ hy hx hy_lim ↦ ?_⟩
  exact hA x y x₀ y₀ hy ((toWeakSpaceCLM ℝ E).continuous.tendsto x₀ |>.comp hx) hy_lim

/-- If `A : E → Set F` has sequentially closed graph at `x₀`, then `A x₀` is closed in `F`. -/
theorem IsSeqClosedGraphAt.isClosed_apply
    [SeminormedAddCommGroup E] [NormedAddCommGroup F]
    {A : E → Set F} {x₀ : E} (hA : IsSeqClosedGraphAt A x₀) :
    IsClosed (A x₀) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy hy_lim
  exact hA.2 (fun _ ↦ x₀) y y₀ hy tendsto_const_nhds hy_lim

end GraphProperties

section RContinuityTheorems

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- If `A : E → Set F` is $R$-continuous at `x₀`, `x k → x₀`, and `y k ∈ A (x k)`, then
`Metric.infDist (y k) (A x₀) → 0`. -/
theorem IsRContinuousAt.tendsto_infDist_zero {A : E → Set F} {x₀ : E}
    (hA : IsRContinuousAt A x₀) {x : ℕ → E} {y : ℕ → F}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : ∀ k, y k ∈ A (x k)) :
    Tendsto (fun k ↦ Metric.infDist (y k) (A x₀)) atTop (𝓝 0) := by
  rcases hA with ⟨_, σ, hσ, ρ, _, h0, hlim, hbound⟩
  have hnorm_lim : Tendsto (fun k ↦ ‖x k - x₀‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hx
  have hev_ball : ∀ᶠ k in atTop, x k ∈ Metric.closedBall x₀ σ := by
    filter_upwards [(tendsto_order.mp hnorm_lim).2 σ hσ] with k hk
    simpa [Metric.mem_closedBall, dist_eq_norm] using hk.le
  have hrho_lim : Tendsto (fun k ↦ ρ ‖x k - x₀‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) δ hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg (x k - x₀)) with hzero | hpos
    · rw [← hzero, h0, dist_self]
      exact hε
    · have hk_dist : dist ‖x k - x₀‖ 0 < δ := by simpa using hN k hk
      exact hδ_lt (mem_Ioi.mpr hpos) hk_dist
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_ hrho_lim
  filter_upwards [hev_ball] with k hk
  obtain ⟨y₀, hy₀, hle⟩ := hbound (x k) hk (y k) (hy k)
  exact (Metric.infDist_le_dist_of_mem hy₀).trans (by simpa [dist_eq_norm] using hle)

/-- **Local compactness criterion for $R$-continuity**: if `A : E → Set F` has sequentially
closed graph at `0` and maps some punctured closed ball `closedBall 0 σ \ {0}` (`σ > 0`) into a
compact set `K ⊆ F`, then `A` is $R$-continuous at `0`. -/
theorem isRContinuousAt_zero_of_isSeqClosedGraphAt_of_locallyCompact
    {A : E → Set F} (hclosed : IsSeqClosedGraphAt A 0)
    (hcomp : ∃ σ > (0 : ℝ), ∃ K : Set F,
      IsCompact K ∧ ∀ x ∈ Metric.closedBall (0 : E) σ \ {0}, A x ⊆ K) :
    IsRContinuousAt A 0 := by
  classical
  have hdom : (0 : E) ∈ effectiveDomain A := hclosed.1
  have hA0_closed : IsClosed (A 0) := hclosed.isClosed_apply
  obtain ⟨y₀, hy₀⟩ := hclosed.1
  rcases hcomp with ⟨σ, hσ, K, hK, hsub⟩
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall y₀
  let D : ℝ → Set ℝ := fun r ↦
    {d : ℝ | ∃ x ∈ Metric.closedBall (0 : E) (min r σ), ∃ y ∈ A x,
      d = Metric.infDist y (A 0)}
  have hD_bdd : ∀ r : ℝ, BddAbove (insert 0 (D r)) := by
    intro r
    refine ⟨max 0 C, ?_⟩
    rintro d (rfl | ⟨x, hx, y, hy, rfl⟩)
    · exact le_max_left 0 C
    · by_cases hx0 : x = 0
      · subst hx0
        rw [Metric.infDist_zero_of_mem hy]
        exact le_max_left 0 C
      · have hx_ball : x ∈ Metric.closedBall (0 : E) σ \ {0} := by
          refine ⟨?_, hx0⟩
          exact (Metric.closedBall_subset_closedBall (min_le_right r σ)) hx
        have hyK : y ∈ K := hsub x hx_ball hy
        have hdist_le : dist y y₀ ≤ C := by simpa [Metric.mem_closedBall] using hC hyK
        exact (Metric.infDist_le_dist_of_mem hy₀).trans (hdist_le.trans (le_max_right 0 C))
  let ρ₀ : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else sSup (insert 0 (D r))
  have hρ₀_nonneg : ∀ r : ℝ, 0 ≤ ρ₀ r := fun r ↦ by
    dsimp only [ρ₀]
    split_ifs with hr
    · exact le_rfl
    · exact le_csSup (hD_bdd r) (mem_insert 0 (D r))
  have hρ₀_zero : ρ₀ 0 = 0 := by simp [ρ₀]
  have hρ₀_mono : MonotoneOn ρ₀ (Ici 0) := by
    intro r₁ hr₁ r₂ _ hle
    rcases eq_or_lt_of_le (mem_Ici.mp hr₁) with rfl | hr₁_pos
    · rw [hρ₀_zero]
      exact hρ₀_nonneg r₂
    · have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁_pos hle
      dsimp only [ρ₀]
      rw [ite_eq_right (not_le.mpr hr₁_pos), ite_eq_right (not_le.mpr hr₂_pos)]
      refine csSup_le_csSup (hD_bdd r₂) (insert_nonempty 0 (D r₁)) ?_
      rintro d (rfl | ⟨x, hx, y, hy, rfl⟩)
      · exact mem_insert 0 (D r₂)
      · exact mem_insert_of_mem 0
          ⟨x, (Metric.closedBall_subset_closedBall (min_le_min hle le_rfl)) hx, y, hy, rfl⟩
  have hρ₀_lim : Tendsto ρ₀ (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hcontra⟩ := hnot
    have hseq : ∀ k : ℕ, ∃ x : E, ∃ y ∈ A x,
        x ∈ Metric.closedBall (0 : E) (min (1 / ((k : ℝ) + 1)) σ) ∧
          ε / 2 < Metric.infDist y (A 0) := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨r, hr_pos, hr_lt, hge⟩ := hcontra (1 / ((k : ℝ) + 1)) hk_pos
      have hr_dist : r < 1 / ((k : ℝ) + 1) := by
        simpa [Real.dist_eq, abs_of_pos (mem_Ioi.mp hr_pos)] using hr_lt
      have hρr_ge : ε ≤ ρ₀ r := by
        simpa [Real.dist_eq, abs_of_nonneg (hρ₀_nonneg r)] using hge
      have hρk_ge : ε ≤ ρ₀ (1 / ((k : ℝ) + 1)) :=
        hρr_ge.trans (hρ₀_mono (mem_Ioi.mp hr_pos).le hk_pos.le hr_dist.le)
      have hhalf_lt : ε / 2 < sSup (insert 0 (D (1 / ((k : ℝ) + 1)))) := by
        have hdef : ρ₀ (1 / ((k : ℝ) + 1)) = sSup (insert 0 (D (1 / ((k : ℝ) + 1)))) := by
          dsimp only [ρ₀]
          rw [ite_eq_right (not_le.mpr hk_pos)]
        linarith
      obtain ⟨d, hd_mem, hd_gt⟩ :=
        (lt_csSup_iff (hD_bdd (1 / ((k : ℝ) + 1))) (insert_nonempty 0 _)).mp hhalf_lt
      rcases hd_mem with rfl | ⟨x, hx, y, hy, rfl⟩
      · linarith
      · exact ⟨x, y, hy, hx, hd_gt⟩
    choose x y hy hx hdist_gt using hseq
    have hyK : ∀ k : ℕ, y k ∈ K := fun k ↦ by
      have hx0 : x k ≠ 0 := by
        intro heq
        have h0 : Metric.infDist (y k) (A 0) = 0 := Metric.infDist_zero_of_mem (heq ▸ hy k)
        linarith [hdist_gt k]
      have hx_ball : x k ∈ Metric.closedBall (0 : E) σ \ {0} :=
        ⟨(Metric.closedBall_subset_closedBall (min_le_right _ σ)) (hx k), hx0⟩
      exact hsub (x k) hx_ball (hy k)
    obtain ⟨y_bar, _, φ, hφ, hy_lim⟩ := hK.isSeqCompact hyK
    have hx_lim : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
      have hmem := (Metric.closedBall_subset_closedBall (min_le_left _ σ)) (hx (φ n))
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hy_bar_mem : y_bar ∈ A 0 :=
      hclosed.2 (fun n ↦ x (φ n)) (fun n ↦ y (φ n)) y_bar (fun n ↦ hy (φ n)) hx_lim hy_lim
    have hinf_lim : Tendsto (fun n ↦ Metric.infDist (y (φ n)) (A 0)) atTop (𝓝 0) := by
      have hcont := (Metric.continuous_infDist_pt (A 0)).tendsto y_bar |>.comp hy_lim
      rwa [Metric.infDist_zero_of_mem hy_bar_mem] at hcont
    have hge_eps : ε / 2 ≤ 0 :=
      ge_of_tendsto hinf_lim (Eventually.of_forall fun n ↦ (hdist_gt (φ n)).le)
    linarith
  refine ⟨hdom, σ, hσ, fun r ↦ 2 * ρ₀ r, ?_, ?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hle
    exact mul_le_mul_of_nonneg_left (hρ₀_mono hr₁ hr₂ hle) (by norm_num)
  · simp [hρ₀_zero]
  · simpa using hρ₀_lim.const_mul 2
  · intro x hx y hy
    by_cases hy0 : y ∈ A 0
    · refine ⟨y, hy0, ?_⟩
      simpa [sub_self, norm_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hρ₀_nonneg ‖x - 0‖)
    · have hpos_dist : 0 < Metric.infDist y (A 0) := by
        rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := y) (s := A 0)) with h0 | hpos
        · exfalso
          exact hy0 ((hA0_closed.mem_iff_infDist_zero ⟨y₀, hy₀⟩).mpr h0.symm)
        · exact hpos
      have hx0 : x ≠ 0 := fun heq ↦ hy0 (heq ▸ hy)
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_min : x ∈ Metric.closedBall (0 : E) (min ‖x‖ σ) := by
        rw [Metric.mem_closedBall, dist_zero_right, le_min_iff]
        refine ⟨le_rfl, ?_⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hdist_le_rho : Metric.infDist y (A 0) ≤ ρ₀ ‖x‖ := by
        dsimp only [ρ₀]
        rw [ite_eq_right (not_le.mpr hnorm_pos)]
        exact le_csSup (hD_bdd ‖x‖) (mem_insert_of_mem 0 ⟨x, hx_min, y, hy, rfl⟩)
      have hdist_lt : Metric.infDist y (A 0) < 2 * ρ₀ ‖x‖ := by linarith
      obtain ⟨y₁, hy₁, hlt⟩ := (Metric.infDist_lt_iff ⟨y₀, hy₀⟩).mp hdist_lt
      exact ⟨y₁, hy₁, by simpa [sub_zero, dist_eq_norm] using hlt.le⟩

end RContinuityTheorems

section Witnesses

/-- On `ℝ`, there exist closed-graph operators witnessing both $R$-continuity (via local
compactness) and failure of $R$-continuity (via unbounded values near `0`). -/
theorem exists_isRContinuousAt_and_not_isRContinuousAt :
    (∃ A : ℝ → Set ℝ, IsRContinuousAt A 0) ∧
      (∃ B : ℝ → Set ℝ, IsSeqClosedGraphAt B 0 ∧ ¬ IsRContinuousAt B 0) := by
  refine ⟨⟨fun _ ↦ {0}, ?_⟩, ?_⟩
  · refine isRContinuousAt_zero_of_isSeqClosedGraphAt_of_locallyCompact ?_ ?_
    · refine ⟨⟨0, rfl⟩, fun _ _ _ hy _ hy_lim ↦ ?_⟩
      simpa using tendsto_nhds_unique hy_lim (tendsto_const_nhds.congr fun k ↦ (hy k).symm)
    · exact ⟨1, zero_lt_one, {0}, isCompact_singleton, fun _ _ _ h ↦ h⟩
  · let B : ℝ → Set ℝ := fun x ↦ if x = 0 then {0} else {x⁻¹}
    refine ⟨B, ⟨⟨0, by simp [B]⟩, fun x y y₀ hy hx hy_lim ↦ ?_⟩, ?_⟩
    · have hsub : ∃ᶠ k in atTop, x k = 0 := by
        by_contra hnot
        rw [not_frequently, eventually_atTop] at hnot
        obtain ⟨N, hN⟩ := hnot
        have hyn : ∀ k ≥ N, y k = (x k)⁻¹ := fun k hk ↦ by
          have hk_mem := hy k
          simpa [B, hN k hk] using hk_mem
        have hx_inv : Tendsto (fun k ↦ x k * y k) atTop (𝓝 (0 * y₀)) := hx.mul hy_lim
        have h1 : ∀ᶠ k in atTop, x k * y k = 1 := by
          rw [eventually_atTop]
          exact ⟨N, fun k hk ↦ by rw [hyn k hk, mul_inv_cancel₀ (hN k hk)]⟩
        have heq : (0 * y₀ : ℝ) = 1 :=
          tendsto_nhds_unique hx_inv (tendsto_const_nhds.congr' (h1.mono fun _ h ↦ h.symm))
        norm_num at heq
      have hy0_eq : y₀ = 0 := by
        by_contra hne
        have hne_ev : ∀ᶠ k in atTop, y k ≠ 0 := by
          have hball : ∀ᶠ k in atTop, y k ∈ Metric.ball y₀ (‖y₀‖ / 2) :=
            hy_lim.eventually (Metric.ball_mem_nhds y₀ (half_pos (norm_pos_iff.mpr hne)))
          filter_upwards [hball] with k hk hzk
          rw [hzk, Metric.mem_ball, dist_zero_left] at hk
          linarith [norm_pos_iff.mpr hne]
        have hnot : ¬ ∃ᶠ k in atTop, x k = 0 := by
          rw [not_frequently]
          filter_upwards [hne_ev] with k hk hxk
          have hmem : y k ∈ B 0 := hxk ▸ hy k
          exact hk (by simpa [B] using hmem)
        exact hnot hsub
      simp [B, hy0_eq]
    · rintro ⟨_, σ, hσ, ρ, -, -, hlim, hbound⟩
      have hhalf : ∀ᶠ r in 𝓝[>] (0 : ℝ), ρ r < 1 :=
        (tendsto_order.mp hlim).2 1 zero_lt_one
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hhalf
      obtain ⟨δ, hδ, hδ_lt⟩ := hhalf
      let x : ℝ := min (min σ (δ / 2)) (1 / 2)
      have hx_pos : 0 < x := lt_min (lt_min hσ (half_pos hδ)) (by norm_num)
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hx_ball : x ∈ Metric.closedBall (0 : ℝ) σ := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hx_pos.le]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have hx_lt_delta : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
      have hrho_lt : ρ ‖x - 0‖ < 1 := by
        simpa [sub_zero, Real.norm_of_nonneg hx_pos.le] using hδ_lt hx_lt_delta (mem_Ioi.mpr hx_pos)
      obtain ⟨y₀, hy₀, hle⟩ := hbound x hx_ball x⁻¹ (by simp [B, hx_ne])
      have hy₀_eq : y₀ = 0 := by simpa [B] using hy₀
      have hx_le_half : x ≤ 1 / 2 := min_le_right _ _
      have hinv_ge : (2 : ℝ) ≤ x⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hx_pos]
        linarith
      have hnorm_ge : (2 : ℝ) ≤ ‖x⁻¹ - y₀‖ := by
        rw [hy₀_eq, sub_zero, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        exact hinv_ge
      linarith

end Witnesses

end PaperLib.MonotoneOperator
