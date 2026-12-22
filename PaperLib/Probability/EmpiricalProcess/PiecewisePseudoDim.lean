module

public import PaperLib.Probability.EmpiricalProcess.ConvexPartition
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Piecewise-Constant Function Classes, Boundary Families, and Sample Complexity

Combinatorial and empirical-process machinery for bounding the Pollard pseudo-dimension and
uniform empirical deviation of piecewise-constant function classes parameterized over Euclidean
boxes and general boundary families:

- Piecewise-constant pseudo-dimension bounds (`IsBoxPiecewiseConstant`,
  `HasPseudoDimLe.of_boxPiecewiseConstant`, `pseudoDim_le_of_boxPiecewiseConstant`,
  `IsPerCoordBoxPiecewiseConstant`, `HasPseudoDimLe.of_perCoordBoxPiecewiseConstant`,
  `dualBoundaryFamily`, `IsBoundaryPiecewiseConstant`, `hasVCDimLe_dualBoundaryFamily`,
  `HasPseudoDimLe.of_dualBoundaryPiecewiseConstant`,
  `HasPseudoDimLe.of_boundaryPiecewiseConstant`):
  non-asymptotic pseudo-dimension bounds $O(p \log(p T))$ for classes admitting $T$-piece
  coordinate-box partitions in $\mathbb{R}^p$ (including per-coordinate grid refinements) and
  Balcan–DeBlasio–Dick–Vitercik boundary-class decompositions via dual VC dimension.
- Pointwise-separable uniform deviation and sample complexity corollaries
  (`hasCountablePointwiseDense_of_countable_domain`,
  `HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_ge_le_of_pointwiseDense`,
  `HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_loss_ge_le_of_pointwiseDense`,
  `HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_abs_le_ge_le_of_pointwiseDense`,
  `HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_rate_le`,
  `HasPseudoDimLe.exists_sampleComplexity_empiricalSupDiscrepancy_le`), together with canonical
  `[Nontrivial]` separation and active witnesses on $\mathbb{R}$
  (`exists_nontrivial_piecewisePseudoDim_witness`).

## Main declarations

- `ProbabilityTheory.IsBoxPiecewiseConstant`, `ProbabilityTheory.IsPerCoordBoxPiecewiseConstant`,
  `ProbabilityTheory.IsTwoStageBoxPiecewiseConstant`, `ProbabilityTheory.dualBoundaryFamily`,
  `ProbabilityTheory.IsBoundaryPiecewiseConstant`,
  `ProbabilityTheory.two_pow_le_of_perCoordBoxPiecewiseConstant`,
  `ProbabilityTheory.HasPseudoDimLe.of_perCoordBoxPiecewiseConstant`,
  `ProbabilityTheory.HasPseudoDimLe.of_boxPiecewiseConstant`,
  `ProbabilityTheory.pseudoDim_le_of_boxPiecewiseConstant`,
  `ProbabilityTheory.two_pow_le_of_twoStageBoxPiecewiseConstant`,
  `ProbabilityTheory.HasPseudoDimLe.of_twoStageBoxPiecewiseConstant`,
  `ProbabilityTheory.hasVCDimLe_dualBoundaryFamily`,
  `ProbabilityTheory.HasPseudoDimLe.of_dualBoundaryPiecewiseConstant`,
  `ProbabilityTheory.HasPseudoDimLe.of_boundaryPiecewiseConstant`: pseudo-dimension bounds for
  piecewise-constant function classes.
- `ProbabilityTheory.hasCountablePointwiseDense_of_countable_domain`,
  `HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_ge_le_of_pointwiseDense`,
  `HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_loss_ge_le_of_pointwiseDense`,
  `HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_abs_le_ge_le_of_pointwiseDense`,
  `ProbabilityTheory.HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_rate_le`,
  `ProbabilityTheory.HasPseudoDimLe.exists_sampleComplexity_empiricalSupDiscrepancy_le`,
  `ProbabilityTheory.exists_nontrivial_piecewisePseudoDim_witness`: uniform deviation, sample
  complexity, and `[Nontrivial]` witnesses.

## References

* Maria-Florina Balcan, Siddharth Prasad, Tuomas Sandholm, Ellen Vitercik, *Improved Sample
  Complexity Bounds for Branch-and-Cut*, arXiv:2111.11207 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Piecewise-Constant Pseudo-Dimension Bounds -/

section PiecewisePseudoDim

/-- A function class `ℱ : Set (α → ℝ)` admits a `T`-piece `p`-dimensional coordinate-box
decomposition over `S : Set (Fin p → ℝ)` if `ℱ` is the image of `S` under `Φ : (Fin p → ℝ) → α → ℝ`
and for every `x : α`, `S` is covered by `T` coordinate boxes on each of which `θ ↦ Φ θ x` is
constant. -/
def IsBoxPiecewiseConstant {α : Type*} {p : ℕ} (ℱ : Set (α → ℝ))
    (S : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → α → ℝ) (T : ℕ) : Prop :=
  ℱ = Φ '' S ∧
    ∀ x : α, ∃ (R : Fin T → Fin p → Set ℝ) (c : Fin T → ℝ),
      (∀ t r, Convex ℝ (R t r)) ∧
      S ⊆ (⋃ t, Set.pi Set.univ (R t)) ∧
      (∀ t, ∀ θ ∈ S ∩ Set.pi Set.univ (R t), Φ θ x = c t)

lemma isBoxPiecewiseConstant_def {α : Type*} {p : ℕ} (ℱ : Set (α → ℝ))
    (S : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → α → ℝ) (T : ℕ) :
    IsBoxPiecewiseConstant ℱ S Φ T =
      (ℱ = Φ '' S ∧
        ∀ x : α, ∃ (R : Fin T → Fin p → Set ℝ) (c : Fin T → ℝ),
          (∀ t r, Convex ℝ (R t r)) ∧
          S ⊆ (⋃ t, Set.pi Set.univ (R t)) ∧
          (∀ t, ∀ θ ∈ S ∩ Set.pi Set.univ (R t), Φ θ x = c t)) := rfl

/-- A function class `ℱ : Set (α → ℝ)` admits a per-coordinate `K`-interval box decomposition over
`S : Set (Fin p → ℝ)` if for every `x : α` and coordinate `r : Fin p`, `ℝ` is covered by `K r`
convex sets such that on every product box, `θ ↦ Φ θ x` is constant on `S`. -/
def IsPerCoordBoxPiecewiseConstant {α : Type*} {p : ℕ} (ℱ : Set (α → ℝ))
    (S : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → α → ℝ) (K : Fin p → ℕ) : Prop :=
  ℱ = Φ '' S ∧
    ∀ x : α, ∃ (I : ∀ r : Fin p, Fin (K r) → Set ℝ) (c : (∀ r : Fin p, Fin (K r)) → ℝ),
      (∀ r j, Convex ℝ (I r j)) ∧
      (∀ r (z : ℝ), ∃ j, z ∈ I r j) ∧
      (∀ (idx : ∀ r : Fin p, Fin (K r)) (θ : Fin p → ℝ),
        θ ∈ S → (∀ r, θ r ∈ I r (idx r)) → Φ θ x = c idx)

lemma isPerCoordBoxPiecewiseConstant_def {α : Type*} {p : ℕ} (ℱ : Set (α → ℝ))
    (S : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → α → ℝ) (K : Fin p → ℕ) :
    IsPerCoordBoxPiecewiseConstant ℱ S Φ K =
      (ℱ = Φ '' S ∧
        ∀ x : α, ∃ (I : ∀ r : Fin p, Fin (K r) → Set ℝ) (c : (∀ r : Fin p, Fin (K r)) → ℝ),
          (∀ r j, Convex ℝ (I r j)) ∧
          (∀ r (z : ℝ), ∃ j, z ∈ I r j) ∧
          (∀ (idx : ∀ r : Fin p, Fin (K r)) (θ : Fin p → ℝ),
            θ ∈ S → (∀ r, θ r ∈ I r (idx r)) → Φ θ x = c idx)) := rfl

/-- Dual set family of `ℋ : Set (Set Θ)` evaluated at points of `S : Set Θ`: each `θ ∈ S` defines
the membership set `{H : ℋ | θ ∈ H.1}`. -/
def dualBoundaryFamily {Θ : Type*} (ℋ : Set (Set Θ)) (S : Set Θ) : Set (Set ℋ) :=
  (fun θ : Θ ↦ {H : ℋ | θ ∈ H.val}) '' S

lemma dualBoundaryFamily_def {Θ : Type*} (ℋ : Set (Set Θ)) (S : Set Θ) :
    dualBoundaryFamily ℋ S = (fun θ : Θ ↦ {H : ℋ | θ ∈ H.val}) '' S := rfl

@[simp, grind =] theorem mem_dualBoundaryFamily_iff {Θ : Type*} {ℋ : Set (Set Θ)} {S : Set Θ}
    {A : Set ℋ} :
    A ∈ dualBoundaryFamily ℋ S ↔ ∃ θ ∈ S, {H : ℋ | θ ∈ H.val} = A := Iff.rfl

/-- General boundary-class piecewise-constant decomposition (Balcan–DeBlasio–Dick–Vitercik):
`ℱ = Φ '' S` where each `x : α` induces at most `M` boundary sets in `ℋ ⊆ 𝒫(Θ)` whose
agreement equivalence classes determine `Φ θ x`. -/
def IsBoundaryPiecewiseConstant {Θ α : Type*} (ℱ : Set (α → ℝ))
    (S : Set Θ) (Φ : Θ → α → ℝ) (ℋ : Set (Set Θ)) (M : ℕ) : Prop :=
  ℱ = Φ '' S ∧
    ∀ x : α, ∃ (H : Fin M → Set Θ), (∀ j, H j ∈ ℋ) ∧
      ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, (∀ j, θ₁ ∈ H j ↔ θ₂ ∈ H j) → Φ θ₁ x = Φ θ₂ x

lemma isBoundaryPiecewiseConstant_def {Θ α : Type*} (ℱ : Set (α → ℝ))
    (S : Set Θ) (Φ : Θ → α → ℝ) (ℋ : Set (Set Θ)) (M : ℕ) :
    IsBoundaryPiecewiseConstant ℱ S Φ ℋ M =
      (ℱ = Φ '' S ∧
        ∀ x : α, ∃ (H : Fin M → Set Θ), (∀ j, H j ∈ ℋ) ∧
          ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, (∀ j, θ₁ ∈ H j ↔ θ₂ ∈ H j) → Φ θ₁ x = Φ θ₂ x) := rfl

/-- A function class `ℱ : Set (α → ℝ)` admits a two-stage coordinate-box decomposition with
bounds `(M₁, M₂)` over `S : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))` if `ℱ` is the image of `S`
under `Φ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → α → ℝ`, and for every `x : α`, `ℝ^{d₁}` admits a
per-coordinate convex cover of sizes `≤ M₁` such that on each outer grid cell, `ℝ^{d₂}` admits a
per-coordinate convex cover of sizes `≤ M₂` on whose product cells `Φ θ₁ θ₂ x` is constant
across `(θ₁, θ₂) ∈ S`. -/
def IsTwoStageBoxPiecewiseConstant {α : Type*} {d₁ d₂ : ℕ} (ℱ : Set (α → ℝ))
    (S : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)))
    (Φ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → α → ℝ) (M₁ M₂ : ℕ) : Prop :=
  ℱ = (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Φ p.1 p.2) '' S ∧
    ∀ x : α, ∃ (K₁ : Fin d₁ → ℕ) (I₁ : ∀ r : Fin d₁, Fin (K₁ r) → Set ℝ),
      (∀ r, K₁ r ≤ M₁) ∧
      (∀ r j, Convex ℝ (I₁ r j)) ∧
      (∀ r (z : ℝ), ∃ j, z ∈ I₁ r j) ∧
      ∀ (idx₁ : ∀ r : Fin d₁, Fin (K₁ r)),
        ∃ (K₂ : Fin d₂ → ℕ) (I₂ : ∀ s : Fin d₂, Fin (K₂ s) → Set ℝ)
          (c : (∀ s : Fin d₂, Fin (K₂ s)) → ℝ),
          (∀ s, K₂ s ≤ M₂) ∧
          (∀ s j, Convex ℝ (I₂ s j)) ∧
          (∀ s (z : ℝ), ∃ j, z ∈ I₂ s j) ∧
          ∀ (idx₂ : ∀ s : Fin d₂, Fin (K₂ s)) (θ₁ : Fin d₁ → ℝ) (θ₂ : Fin d₂ → ℝ),
            (θ₁, θ₂) ∈ S → (∀ r, θ₁ r ∈ I₁ r (idx₁ r)) →
            (∀ s, θ₂ s ∈ I₂ s (idx₂ s)) → Φ θ₁ θ₂ x = c idx₂

lemma isTwoStageBoxPiecewiseConstant_def {α : Type*} {d₁ d₂ : ℕ} (ℱ : Set (α → ℝ))
    (S : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)))
    (Φ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → α → ℝ) (M₁ M₂ : ℕ) :
    IsTwoStageBoxPiecewiseConstant ℱ S Φ M₁ M₂ =
      (ℱ = (fun p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ Φ p.1 p.2) '' S ∧
        ∀ x : α, ∃ (K₁ : Fin d₁ → ℕ) (I₁ : ∀ r : Fin d₁, Fin (K₁ r) → Set ℝ),
          (∀ r, K₁ r ≤ M₁) ∧
          (∀ r j, Convex ℝ (I₁ r j)) ∧
          (∀ r (z : ℝ), ∃ j, z ∈ I₁ r j) ∧
          ∀ (idx₁ : ∀ r : Fin d₁, Fin (K₁ r)),
            ∃ (K₂ : Fin d₂ → ℕ) (I₂ : ∀ s : Fin d₂, Fin (K₂ s) → Set ℝ)
              (c : (∀ s : Fin d₂, Fin (K₂ s)) → ℝ),
              (∀ s, K₂ s ≤ M₂) ∧
              (∀ s j, Convex ℝ (I₂ s j)) ∧
              (∀ s (z : ℝ), ∃ j, z ∈ I₂ s j) ∧
              ∀ (idx₂ : ∀ s : Fin d₂, Fin (K₂ s)) (θ₁ : Fin d₁ → ℝ) (θ₂ : Fin d₂ → ℝ),
                (θ₁, θ₂) ∈ S → (∀ r, θ₁ r ∈ I₁ r (idx₁ r)) →
                (∀ s, θ₂ s ∈ I₂ s (idx₂ s)) → Φ θ₁ θ₂ x = c idx₂) := rfl

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp4 : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
  have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma nat_le_four_mul_log_of_two_pow_le {N p M : ℕ} (hp : 1 ≤ p) (hM : 1 ≤ M)
    (hpow : 2 ^ N ≤ (2 * N * M + 1) ^ p) :
    (N : ℝ) ≤ 4 * (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have h12 : (1 : ℝ) < 12 * (p : ℝ) * (M : ℝ) := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith
    have hlog_pos : 0 < Real.log (12 * (p : ℝ) * (M : ℝ)) := Real.log_pos h12
    have h4p : (0 : ℝ) ≤ 4 * (p : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg p)
    rw [Nat.cast_zero]
    exact mul_nonneg h4p hlog_pos.le
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hbase_le : (2 * N * M + 1 : ℝ) ≤ 3 * N * M := by nlinarith
    have hpow_real : (2 : ℝ) ^ N ≤ (3 * (N : ℝ) * (M : ℝ)) ^ p :=
      (by exact_mod_cast hpow : (2 : ℝ) ^ N ≤ (2 * (N : ℝ) * (M : ℝ) + 1) ^ p).trans
        (pow_le_pow_left₀ (by positivity) hbase_le p)
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N) hpow_real
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    have hlog_split : Real.log (3 * (N : ℝ) * (M : ℝ)) =
        Real.log (3 * (M : ℝ)) + Real.log (N : ℝ) := by
      rw [show 3 * (N : ℝ) * (M : ℝ) = (3 * (M : ℝ)) * (N : ℝ) by ring,
        Real.log_mul (by positivity) (by positivity)]
    have hlog2_pos : 0 < Real.log 2 := by linarith [one_half_lt_log_two]
    let a : ℝ := 2 * (p : ℝ) / Real.log 2
    have ha_pos : 0 < a := by positivity
    have hlog_Na : Real.log ((N : ℝ) / a) ≤ (N : ℝ) / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by positivity) ha_pos)
    have hlog_N : Real.log (N : ℝ) ≤ (N : ℝ) / a - 1 + Real.log a := by
      calc Real.log (N : ℝ)
          = Real.log (((N : ℝ) / a) * a) := by
              congr 1
              field_simp [ha_pos.ne']
        _ = Real.log ((N : ℝ) / a) + Real.log a :=
              Real.log_mul (div_pos (by positivity) ha_pos).ne' ha_pos.ne'
        _ ≤ (N : ℝ) / a - 1 + Real.log a := by linarith
    have hp_pos : (0 : ℝ) < p := by positivity
    have hp_logN : (p : ℝ) * Real.log (N : ℝ) ≤
        (N : ℝ) * Real.log 2 / 2 - (p : ℝ) + (p : ℝ) * Real.log a := by
      have ha_eq : (p : ℝ) * ((N : ℝ) / a - 1 + Real.log a) =
          (N : ℝ) * Real.log 2 / 2 - (p : ℝ) + (p : ℝ) * Real.log a := by
        dsimp only [a]
        field_simp [hp_pos.ne', hlog2_pos.ne']
      exact (mul_le_mul_of_nonneg_left hlog_N hp_pos.le).trans_eq ha_eq
    have hhalf_log2 : (N : ℝ) * Real.log 2 / 2 ≤
        (p : ℝ) * (Real.log (3 * (M : ℝ)) + Real.log a) := by
      have h1 : (N : ℝ) * Real.log 2 ≤
          (p : ℝ) * Real.log (3 * (M : ℝ)) + ((N : ℝ) * Real.log 2 / 2 - (p : ℝ) +
            (p : ℝ) * Real.log a) := by
        calc (N : ℝ) * Real.log 2
            ≤ (p : ℝ) * (Real.log (3 * (M : ℝ)) + Real.log (N : ℝ)) := by
              rwa [hlog_split] at hlog_pow
          _ = (p : ℝ) * Real.log (3 * (M : ℝ)) + (p : ℝ) * Real.log (N : ℝ) := by ring
          _ ≤ (p : ℝ) * Real.log (3 * (M : ℝ)) +
                ((N : ℝ) * Real.log 2 / 2 - (p : ℝ) + (p : ℝ) * Real.log a) := by linarith
      linarith
    have hlog_prod : Real.log (3 * (M : ℝ)) + Real.log a = Real.log (3 * (M : ℝ) * a) :=
      (Real.log_mul (by positivity) ha_pos.ne').symm
    have ha_le : 3 * (M : ℝ) * a ≤ 12 * (p : ℝ) * (M : ℝ) := by
      have hdiv : (1 : ℝ) / Real.log 2 < 2 := by
        rw [div_lt_iff₀ hlog2_pos]
        linarith [one_half_lt_log_two]
      calc 3 * (M : ℝ) * a = 6 * (p : ℝ) * (M : ℝ) * (1 / Real.log 2) := by
            dsimp only [a]; ring
        _ ≤ 6 * (p : ℝ) * (M : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hdiv.le (by positivity)
        _ = 12 * (p : ℝ) * (M : ℝ) := by ring
    have hlog_bound : Real.log (3 * (M : ℝ) * a) ≤ Real.log (12 * (p : ℝ) * (M : ℝ)) :=
      Real.log_le_log (by positivity) ha_le
    have hN_mul : (N : ℝ) * (Real.log 2 / 2) ≤
        (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ)) := by
      calc (N : ℝ) * (Real.log 2 / 2) = (N : ℝ) * Real.log 2 / 2 := by ring
        _ ≤ (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ)) := by
            rw [hlog_prod] at hhalf_log2
            exact hhalf_log2.trans (mul_le_mul_of_nonneg_left hlog_bound (by positivity))
    have hquarter_lt : (1 / 4 : ℝ) < Real.log 2 / 2 := by linarith [one_half_lt_log_two]
    have hN_quarter : (N : ℝ) * (1 / 4 : ℝ) ≤
        (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ)) :=
      (mul_le_mul_of_nonneg_left hquarter_lt.le (by positivity)).trans hN_mul
    linarith

/-- **Per-coordinate box piecewise-constant shattering bound**: if `ℱ = Φ '' S` on `S ⊆ ℝ^p`
admits per-coordinate convex partitions of sizes `K r`, then any pseudo-shattered `N`-tuple
satisfies `2 ^ N ≤ ∏ r : Fin p, (2 * N * K r + 1)`. -/
theorem two_pow_le_of_perCoordBoxPiecewiseConstant {α : Type*} {p : ℕ} {ℱ : Set (α → ℝ)}
    {S : Set (Fin p → ℝ)} {Φ : (Fin p → ℝ) → α → ℝ} {K : Fin p → ℕ}
    (hpiece : IsPerCoordBoxPiecewiseConstant ℱ S Φ K)
    {N : ℕ} {x : Fin N → α} {y : Fin N → ℝ} (hshat : PseudoShatters ℱ x y) :
    2 ^ N ≤ ∏ r : Fin p, (2 * N * K r + 1) := by
  classical
  rcases hpiece with ⟨rfl, hbox⟩
  choose I c hI_conv hI_cov hI_const using hbox
  have hcoord_part : ∀ r : Fin p, ∃ (m : ℕ) (E : Fin m → Set ℝ),
      m ≤ 2 * (N * K r) + 1 ∧
      (∀ u, (E u).Nonempty) ∧
      (∀ z : ℝ, ∃ u, z ∈ E u) ∧
      (∀ u (i : Fin N), ∃ j : Fin (K r), E u ⊆ I (x i) r j) := by
    intro r
    let e : Fin (N * K r) ≃ Fin N × Fin (K r) := finProdFinEquiv.symm
    let C : Fin (N * K r) → Set ℝ := fun t ↦ I (x (e t).1) r (e t).2
    obtain ⟨m, E, hm_le, _hE_conv, hE_ne, _hE_disj, hE_cov, hE_ref⟩ :=
      exists_convex_partition_refine C fun t ↦ hI_conv (x (e t).1) r (e t).2
    refine ⟨m, E, hm_le, hE_ne, hE_cov, fun u i ↦ ?_⟩
    obtain ⟨z, hz⟩ := hE_ne u
    obtain ⟨j, hj⟩ := hI_cov (x i) r z
    rcases hE_ref u (e.symm (i, j)) with hsub | hdisj
    · exact ⟨j, by simpa [C] using hsub⟩
    · exact False.elim (Set.disjoint_left.mp hdisj hz (by simpa [C] using hj))
  choose m E hm_le hE_ne hE_cov hE_ref using hcoord_part
  let Cell := ∀ r : Fin p, Fin (m r)
  have hcell_card : Fintype.card Cell ≤ ∏ r : Fin p, (2 * N * K r + 1) := by
    rw [Fintype.card_pi]
    exact Finset.prod_le_prod fun r _ ↦ by simpa [Nat.mul_assoc] using hm_le r
  let cellVal : Cell → Fin N → ℝ := fun u i ↦
    c (x i) (fun r ↦ Classical.choose (hE_ref r (u r) i))
  have hcellVal_eq : ∀ (u : Cell) (θ : Fin p → ℝ), θ ∈ S → (∀ r, θ r ∈ E r (u r)) →
      ∀ i : Fin N, Φ θ (x i) = cellVal u i := by
    intro u θ hθS hθ i
    exact hI_const (x i) (fun r ↦ Classical.choose (hE_ref r (u r) i)) θ hθS
      fun r ↦ Classical.choose_spec (hE_ref r (u r) i) (hθ r)
  let patOf : Cell → Fin N → Bool := fun u i ↦ decide (y i < cellVal u i)
  have hsurj : ∀ γ : Fin N → Bool, ∃ u : Cell, patOf u = γ := by
    intro γ
    obtain ⟨_, ⟨θ, hθS, rfl⟩, hiff⟩ := hshat γ
    let u : Cell := fun r ↦ Classical.choose (hE_cov r (θ r))
    have hu : ∀ r, θ r ∈ E r (u r) := fun r ↦ Classical.choose_spec (hE_cov r (θ r))
    refine ⟨u, funext fun i ↦ ?_⟩
    dsimp only [patOf]
    by_cases hlt : y i < Φ θ (x i)
    · rw [← hcellVal_eq u θ hθS hu i, decide_eq_true hlt, (hiff i).mp hlt]
    · have hfalse : γ i = false := by
        cases hγ : γ i
        · rfl
        · exact False.elim (hlt ((hiff i).mpr hγ))
      rw [← hcellVal_eq u θ hθS hu i, decide_eq_false hlt, hfalse]
  have hcard_bool : Fintype.card (Fin N → Bool) ≤ Fintype.card Cell := by
    let chooseU : (Fin N → Bool) → Cell := fun γ ↦ Classical.choose (hsurj γ)
    have hinj : Function.Injective chooseU := by
      intro γ₁ γ₂ heq
      have h1 : patOf (chooseU γ₁) = γ₁ := Classical.choose_spec (hsurj γ₁)
      have h2 : patOf (chooseU γ₂) = γ₂ := Classical.choose_spec (hsurj γ₂)
      rw [heq] at h1
      exact h1.symm.trans h2
    exact Fintype.card_le_of_injective chooseU hinj
  simpa using hcard_bool.trans hcell_card

/-- **Pseudo-dimension bound for per-coordinate box piecewise-constant classes**: if `ℱ = Φ '' S`
admits per-coordinate convex partitions of sizes `K r ≤ M` (`1 ≤ p`, `1 ≤ M`), then `ℱ` has
pseudo-dimension at most `⌊4 * p * Real.log (12 * p * M)⌋₊`. -/
theorem HasPseudoDimLe.of_perCoordBoxPiecewiseConstant {α : Type*} {p M : ℕ}
    (hp : 1 ≤ p) (hM : 1 ≤ M) {ℱ : Set (α → ℝ)} {S : Set (Fin p → ℝ)}
    {Φ : (Fin p → ℝ) → α → ℝ} {K : Fin p → ℕ}
    (hpiece : IsPerCoordBoxPiecewiseConstant ℱ S Φ K) (hKM : ∀ r, K r ≤ M) :
    HasPseudoDimLe ℱ (Nat.floor (4 * (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ)))) := by
  rw [hasPseudoDimLe_iff]
  intro x y hshat
  let B : ℕ := Nat.floor (4 * (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ)))
  have hpow1 := two_pow_le_of_perCoordBoxPiecewiseConstant hpiece hshat
  have hpow2 : (∏ r : Fin p, (2 * (B + 1) * K r + 1)) ≤ (2 * (B + 1) * M + 1) ^ p := by
    calc (∏ r : Fin p, (2 * (B + 1) * K r + 1))
        ≤ ∏ _r : Fin p, (2 * (B + 1) * M + 1) :=
          Finset.prod_le_prod fun r _ ↦ Nat.succ_le_succ (Nat.mul_le_mul_left _ (hKM r))
      _ = (2 * (B + 1) * M + 1) ^ p := by simp
  have hN_le := nat_le_four_mul_log_of_two_pow_le hp hM (hpow1.trans hpow2)
  have hlt := Nat.lt_floor_add_one (4 * (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ)))
  have hB_cast : ((B + 1 : ℕ) : ℝ) =
      (Nat.floor (4 * (p : ℝ) * Real.log (12 * (p : ℝ) * (M : ℝ))) : ℝ) + 1 := by
    push_cast [B]
    rfl
  linarith

/-- **Pseudo-dimension bound for coordinate-box piecewise-constant classes**: if `ℱ = Φ '' S` on
`S ⊆ ℝ^p` admits `T`-piece coordinate-box decompositions (`1 ≤ p`, `1 ≤ T`), then `ℱ` has
pseudo-dimension at most `⌊4 * p * Real.log (36 * p * T)⌋₊`. -/
theorem HasPseudoDimLe.of_boxPiecewiseConstant {α : Type*} {p T : ℕ}
    (hp : 1 ≤ p) (hT : 1 ≤ T) {ℱ : Set (α → ℝ)} {S : Set (Fin p → ℝ)}
    {Φ : (Fin p → ℝ) → α → ℝ} (hpiece : IsBoxPiecewiseConstant ℱ S Φ T) :
    HasPseudoDimLe ℱ (Nat.floor (4 * (p : ℝ) * Real.log (36 * (p : ℝ) * (T : ℝ)))) := by
  classical
  rcases hpiece with ⟨rfl, hbox⟩
  have hper : IsPerCoordBoxPiecewiseConstant (Φ '' S) S Φ (fun _ ↦ 2 * T + 1) := by
    refine ⟨rfl, fun x ↦ ?_⟩
    obtain ⟨R, c, hR_conv, hR_cov, hR_const⟩ := hbox x
    have hcoord : ∀ r : Fin p, ∃ (m : ℕ) (E : Fin m → Set ℝ),
        m ≤ 2 * T + 1 ∧ (∀ u, Convex ℝ (E u)) ∧ (∀ z : ℝ, ∃ u, z ∈ E u) ∧
        (∀ u t, E u ⊆ R t r ∨ Disjoint (E u) (R t r)) := fun r ↦ by
      obtain ⟨m, E, hm, hconv, _hne, _hdisj, hcov, href⟩ :=
        exists_convex_partition_refine (fun t ↦ R t r) (fun t ↦ hR_conv t r)
      exact ⟨m, E, hm, hconv, hcov, href⟩
    choose m E hm_le hE_conv hE_cov hE_ref using hcoord
    let padI : ∀ r : Fin p, Fin (2 * T + 1) → Set ℝ := fun r j ↦
      if hj : j.val < m r then E r ⟨j.val, hj⟩ else ∅
    have hpadI_conv : ∀ r j, Convex ℝ (padI r j) := fun r j ↦ by
      dsimp only [padI]
      split_ifs
      · exact hE_conv r _
      · exact convex_empty
    have hpadI_cov : ∀ r (z : ℝ), ∃ j : Fin (2 * T + 1), z ∈ padI r j := fun r z ↦ by
      obtain ⟨u, hu⟩ := hE_cov r z
      have hu_lt : u.val < 2 * T + 1 := lt_of_lt_of_le u.isLt (hm_le r)
      refine ⟨⟨u.val, hu_lt⟩, ?_⟩
      simpa [padI, u.isLt] using hu
    let cIdx : (∀ r : Fin p, Fin (2 * T + 1)) → ℝ := fun idx ↦
      if hex : ∃ θ ∈ S, ∀ r, θ r ∈ padI r (idx r) then
        let θ₀ := Classical.choose hex
        have hθ₀S : θ₀ ∈ S := (Classical.choose_spec hex).1
        let t₀ := Classical.choose (Set.mem_iUnion.mp (hR_cov hθ₀S))
        c t₀
      else 0
    refine ⟨padI, cIdx, hpadI_conv, hpadI_cov, fun idx θ hθS hθ ↦ ?_⟩
    have hex : ∃ θ' ∈ S, ∀ r, θ' r ∈ padI r (idx r) := ⟨θ, hθS, hθ⟩
    have hθ'S : (Classical.choose hex) ∈ S := (Classical.choose_spec hex).1
    have hθ'I : ∀ r, (Classical.choose hex) r ∈ padI r (idx r) := (Classical.choose_spec hex).2
    let t₀ := Classical.choose (Set.mem_iUnion.mp (hR_cov hθ'S))
    have ht₀ : Classical.choose hex ∈ Set.pi Set.univ (R t₀) :=
      Classical.choose_spec (Set.mem_iUnion.mp (hR_cov hθ'S))
    have hsub_R : ∀ r, padI r (idx r) ⊆ R t₀ r := fun r ↦ by
      have hmem_pad := hθ'I r
      dsimp only [padI] at hmem_pad ⊢
      split_ifs at hmem_pad ⊢ with hlt
      · rcases hE_ref r ⟨(idx r).val, hlt⟩ t₀ with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hmem_pad (ht₀ r (Set.mem_univ r)))
      · exact False.elim hmem_pad
    have hθ_pi : θ ∈ Set.pi Set.univ (R t₀) := fun r _ ↦ hsub_R r (hθ r)
    rw [hR_const t₀ θ ⟨hθS, hθ_pi⟩]
    simp [cIdx, hex, t₀]
  have hKM : ∀ _r : Fin p, 2 * T + 1 ≤ 3 * T := fun _ ↦ by omega
  have hpd := HasPseudoDimLe.of_perCoordBoxPiecewiseConstant hp (by omega : 1 ≤ 3 * T) hper hKM
  convert hpd using 2
  push_cast
  ring_nf

/-- Extended-real pseudo-dimension bound for coordinate-box piecewise-constant classes. -/
theorem pseudoDim_le_of_boxPiecewiseConstant {α : Type*} {p T : ℕ}
    (hp : 1 ≤ p) (hT : 1 ≤ T) {ℱ : Set (α → ℝ)} {S : Set (Fin p → ℝ)}
    {Φ : (Fin p → ℝ) → α → ℝ} (hpiece : IsBoxPiecewiseConstant ℱ S Φ T) :
    pseudoDim ℱ ≤ (Nat.floor (4 * (p : ℝ) * Real.log (36 * (p : ℝ) * (T : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr (HasPseudoDimLe.of_boxPiecewiseConstant hp hT hpiece)

private lemma refinePerCoordPadded {N d M : ℕ}
    (K : Fin N → Fin d → ℕ) (hK : ∀ i r, K i r ≤ M)
    (I : ∀ i r, Fin (K i r) → Set ℝ) (hI_conv : ∀ i r j, Convex ℝ (I i r j))
    (hI_cov : ∀ i r (z : ℝ), ∃ j, z ∈ I i r j) :
    ∃ (m : Fin d → ℕ) (E : ∀ r, Fin (m r) → Set ℝ),
      (∀ r, m r ≤ 2 * N * M + 1) ∧
      (∀ r u, (E r u).Nonempty) ∧
      (∀ r (z : ℝ), ∃ u, z ∈ E r u) ∧
      ∀ (u : ∀ r, Fin (m r)) (i : Fin N),
        ∃ idx : (∀ r, Fin (K i r)), ∀ r, E r (u r) ⊆ I i r (idx r) := by
  classical
  have hcoord : ∀ r : Fin d, ∃ (m : ℕ) (E : Fin m → Set ℝ),
      m ≤ 2 * (N * M) + 1 ∧ (∀ u, (E u).Nonempty) ∧ (∀ z : ℝ, ∃ u, z ∈ E u) ∧
      ∀ u (i : Fin N), ∃ j : Fin (K i r), E u ⊆ I i r j := by
    intro r
    let padI : Fin N → Fin M → Set ℝ := fun i j ↦
      if hj : j.val < K i r then I i r ⟨j.val, hj⟩ else ∅
    have hpad_conv : ∀ i j, Convex ℝ (padI i j) := fun i j ↦ by
      dsimp only [padI]; split_ifs <;> [exact hI_conv i r _; exact convex_empty]
    let e : Fin (N * M) ≃ Fin N × Fin M := finProdFinEquiv.symm
    let C : Fin (N * M) → Set ℝ := fun t ↦ padI (e t).1 (e t).2
    obtain ⟨m, E, hm, _, hE_ne, _, hE_cov, hE_ref⟩ :=
      exists_convex_partition_refine C fun t ↦ hpad_conv (e t).1 (e t).2
    refine ⟨m, E, hm, hE_ne, hE_cov, fun u i ↦ ?_⟩
    obtain ⟨z, hz⟩ := hE_ne u
    obtain ⟨j, hj⟩ := hI_cov i r z
    let jM : Fin M := ⟨j.val, lt_of_lt_of_le j.isLt (hK i r)⟩
    have hjM_eq : C (e.symm (i, jM)) = I i r j := by
      dsimp only [C]
      rw [e.apply_symm_apply]
      simp only [padI, jM]
      split_ifs <;> [rfl; omega]
    rcases hE_ref u (e.symm (i, jM)) with hsub | hdisj
    · exact ⟨j, hjM_eq ▸ hsub⟩
    · exact False.elim (Set.disjoint_left.mp hdisj hz (hjM_eq ▸ hj))
  choose m E hm hE_ne hE_cov hE_ref using hcoord
  refine ⟨m, E, fun r ↦ by simpa [Nat.mul_assoc] using hm r, hE_ne, hE_cov, fun u i ↦ ?_⟩
  choose idx hidx using fun r ↦ hE_ref r (u r) i
  exact ⟨idx, hidx⟩

/-- **Two-stage box piecewise-constant shattering bound**: if `ℱ` admits a two-stage
coordinate-box decomposition with bounds `(M₁, M₂)`, then any pseudo-shattered
`N`-tuple satisfies `2 ^ N ≤ (2 * N * M₁ + 1) ^ d₁ * (2 * N * M₂ + 1) ^ d₂`. -/
theorem two_pow_le_of_twoStageBoxPiecewiseConstant {α : Type*} {d₁ d₂ M₁ M₂ : ℕ}
    {ℱ : Set (α → ℝ)} {S : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))}
    {Φ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → α → ℝ}
    (hpiece : IsTwoStageBoxPiecewiseConstant ℱ S Φ M₁ M₂)
    {N : ℕ} {x : Fin N → α} {y : Fin N → ℝ} (hshat : PseudoShatters ℱ x y) :
    2 ^ N ≤ (2 * N * M₁ + 1) ^ d₁ * (2 * N * M₂ + 1) ^ d₂ := by
  classical
  rcases hpiece with ⟨rfl, hbox⟩
  choose K₁ I₁ hK₁_le hI₁_conv hI₁_cov hstage2 using hbox
  obtain ⟨m₁, E₁, hm₁_le, _, hE₁_cov, hE₁_ref⟩ :=
    refinePerCoordPadded (fun i ↦ K₁ (x i)) (fun i ↦ hK₁_le (x i))
      (fun i ↦ I₁ (x i)) (fun i ↦ hI₁_conv (x i)) (fun i ↦ hI₁_cov (x i))
  let Cell₁ := ∀ r : Fin d₁, Fin (m₁ r)
  have hcell₁_card : Fintype.card Cell₁ ≤ (2 * N * M₁ + 1) ^ d₁ := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ r : Fin d₁, m₁ r
        ≤ ∏ _r : Fin d₁, (2 * N * M₁ + 1) := Finset.prod_le_prod fun r _ ↦ hm₁_le r
      _ = (2 * N * M₁ + 1) ^ d₁ := by simp
  choose idx₁Of hidx₁Of using hE₁_ref
  have hstage2' : ∀ (u₁ : Cell₁) (i : Fin N),
      ∃ (K₂ : Fin d₂ → ℕ) (I₂ : ∀ s : Fin d₂, Fin (K₂ s) → Set ℝ)
        (c : (∀ s : Fin d₂, Fin (K₂ s)) → ℝ),
        (∀ s, K₂ s ≤ M₂) ∧
        (∀ s j, Convex ℝ (I₂ s j)) ∧
        (∀ s (z : ℝ), ∃ j, z ∈ I₂ s j) ∧
        ∀ (idx₂ : ∀ s : Fin d₂, Fin (K₂ s)) (θ₁ : Fin d₁ → ℝ) (θ₂ : Fin d₂ → ℝ),
          (θ₁, θ₂) ∈ S → (∀ r, θ₁ r ∈ I₁ (x i) r (idx₁Of u₁ i r)) →
          (∀ s, θ₂ s ∈ I₂ s (idx₂ s)) → Φ θ₁ θ₂ (x i) = c idx₂ :=
    fun u₁ i ↦ hstage2 (x i) (idx₁Of u₁ i)
  choose K₂ I₂ c hK₂_le hI₂_conv hI₂_cov hc_spec using hstage2'
  have hinner : ∀ u₁ : Cell₁, ∃ (m₂ : Fin d₂ → ℕ) (E₂ : ∀ s, Fin (m₂ s) → Set ℝ),
      (∀ s, m₂ s ≤ 2 * N * M₂ + 1) ∧
      (∀ s u, (E₂ s u).Nonempty) ∧
      (∀ s (z : ℝ), ∃ v, z ∈ E₂ s v) ∧
      ∀ (u₂ : ∀ s, Fin (m₂ s)) (i : Fin N),
        ∃ idx₂ : (∀ s, Fin (K₂ u₁ i s)),
          ∀ s, E₂ s (u₂ s) ⊆ I₂ u₁ i s (idx₂ s) :=
    fun u₁ ↦ refinePerCoordPadded (K₂ u₁) (hK₂_le u₁) (I₂ u₁) (hI₂_conv u₁) (hI₂_cov u₁)
  choose m₂ E₂ hm₂_le _ hE₂_cov hE₂_ref using hinner
  let Cell := Σ u₁ : Cell₁, ∀ s : Fin d₂, Fin (m₂ u₁ s)
  have hcell_card : Fintype.card Cell ≤ (2 * N * M₁ + 1) ^ d₁ * (2 * N * M₂ + 1) ^ d₂ := by
    rw [Fintype.card_sigma]
    calc ∑ u₁ : Cell₁, Fintype.card (∀ s : Fin d₂, Fin (m₂ u₁ s))
        = ∑ u₁ : Cell₁, ∏ s : Fin d₂, m₂ u₁ s := by
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          simp only [Fintype.card_pi, Fintype.card_fin]
      _ ≤ ∑ _u₁ : Cell₁, (2 * N * M₂ + 1) ^ d₂ := by
          refine Finset.sum_le_sum fun u₁ _ ↦ ?_
          calc ∏ s : Fin d₂, m₂ u₁ s
              ≤ ∏ _s : Fin d₂, (2 * N * M₂ + 1) := Finset.prod_le_prod fun s _ ↦ hm₂_le u₁ s
            _ = (2 * N * M₂ + 1) ^ d₂ := by simp
      _ = Fintype.card Cell₁ * (2 * N * M₂ + 1) ^ d₂ := by simp
      _ ≤ (2 * N * M₁ + 1) ^ d₁ * (2 * N * M₂ + 1) ^ d₂ := Nat.mul_le_mul_right _ hcell₁_card
  let cellVal : Cell → Fin N → ℝ := fun w i ↦
    c w.1 i (Classical.choose (hE₂_ref w.1 w.2 i))
  have hcellVal_eq : ∀ (w : Cell) (θ₁ : Fin d₁ → ℝ) (θ₂ : Fin d₂ → ℝ),
      (θ₁, θ₂) ∈ S → (∀ r, θ₁ r ∈ E₁ r (w.1 r)) →
      (∀ s, θ₂ s ∈ E₂ w.1 s (w.2 s)) → ∀ i : Fin N, Φ θ₁ θ₂ (x i) = cellVal w i := by
    intro w θ₁ θ₂ hθS hθ₁ hθ₂ i
    exact hc_spec w.1 i (Classical.choose (hE₂_ref w.1 w.2 i)) θ₁ θ₂ hθS
      (fun r ↦ hidx₁Of w.1 i r (hθ₁ r))
      (fun s ↦ Classical.choose_spec (hE₂_ref w.1 w.2 i) s (hθ₂ s))
  let patOf : Cell → Fin N → Bool := fun w i ↦ decide (y i < cellVal w i)
  have hsurj : ∀ γ : Fin N → Bool, ∃ w : Cell, patOf w = γ := by
    intro γ
    obtain ⟨_, ⟨⟨θ₁, θ₂⟩, hθS, rfl⟩, hiff⟩ := hshat γ
    let u₁ : Cell₁ := fun r ↦ Classical.choose (hE₁_cov r (θ₁ r))
    have hu₁ : ∀ r, θ₁ r ∈ E₁ r (u₁ r) := fun r ↦ Classical.choose_spec (hE₁_cov r (θ₁ r))
    let u₂ : ∀ s : Fin d₂, Fin (m₂ u₁ s) := fun s ↦ Classical.choose (hE₂_cov u₁ s (θ₂ s))
    have hu₂ : ∀ s, θ₂ s ∈ E₂ u₁ s (u₂ s) := fun s ↦ Classical.choose_spec (hE₂_cov u₁ s (θ₂ s))
    refine ⟨⟨u₁, u₂⟩, funext fun i ↦ ?_⟩
    dsimp only [patOf]
    by_cases hlt : y i < Φ θ₁ θ₂ (x i)
    · rw [← hcellVal_eq ⟨u₁, u₂⟩ θ₁ θ₂ hθS hu₁ hu₂ i, decide_eq_true hlt, (hiff i).mp hlt]
    · have hfalse : γ i = false := by
        cases hγ : γ i
        · rfl
        · exact False.elim (hlt ((hiff i).mpr hγ))
      rw [← hcellVal_eq ⟨u₁, u₂⟩ θ₁ θ₂ hθS hu₁ hu₂ i, decide_eq_false hlt, hfalse]
  have hcard_bool : Fintype.card (Fin N → Bool) ≤ Fintype.card Cell := by
    let chooseW : (Fin N → Bool) → Cell := fun γ ↦ Classical.choose (hsurj γ)
    have hinj : Function.Injective chooseW := by
      intro γ₁ γ₂ heq
      have h1 : patOf (chooseW γ₁) = γ₁ := Classical.choose_spec (hsurj γ₁)
      have h2 : patOf (chooseW γ₂) = γ₂ := Classical.choose_spec (hsurj γ₂)
      rw [heq] at h1
      exact h1.symm.trans h2
    exact Fintype.card_le_of_injective chooseW hinj
  simpa using hcard_bool.trans hcell_card

private lemma nat_le_twoStage_log_of_two_pow_le {N d₁ d₂ M₁ M₂ : ℕ}
    (hp : 1 ≤ d₁ + d₂) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hpow : 2 ^ N ≤ (2 * N * M₁ + 1) ^ d₁ * (2 * N * M₂ + 1) ^ d₂) :
    (N : ℝ) ≤ 4 * ((d₁ + d₂ : ℕ) : ℝ) * Real.log (12 * ((d₁ + d₂ : ℕ) : ℝ)) +
      4 * (d₁ : ℝ) * Real.log (M₁ : ℝ) + 4 * (d₂ : ℝ) * Real.log (M₂ : ℝ) := by
  let p : ℕ := d₁ + d₂
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hM₁1 : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have hM₂1 : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂
  have hlogM₁ : 0 ≤ Real.log (M₁ : ℝ) := Real.log_nonneg hM₁1
  have hlogM₂ : 0 ≤ Real.log (M₂ : ℝ) := Real.log_nonneg hM₂1
  have hlog12p : 0 < Real.log (12 * (p : ℝ)) := Real.log_pos (by nlinarith)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [Nat.cast_zero]
    positivity
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
    have hb₁ : (2 * N * M₁ + 1 : ℝ) ≤ 3 * N * M₁ := by nlinarith
    have hb₂ : (2 * N * M₂ + 1 : ℝ) ≤ 3 * N * M₂ := by nlinarith
    have hpow_real : (2 : ℝ) ^ N ≤
        (3 * (N : ℝ) * (M₁ : ℝ)) ^ d₁ * (3 * (N : ℝ) * (M₂ : ℝ)) ^ d₂ := by
      calc (2 : ℝ) ^ N
          ≤ (2 * (N : ℝ) * (M₁ : ℝ) + 1) ^ d₁ * (2 * (N : ℝ) * (M₂ : ℝ) + 1) ^ d₂ := by
            exact_mod_cast hpow
        _ ≤ (3 * (N : ℝ) * (M₁ : ℝ)) ^ d₁ * (3 * (N : ℝ) * (M₂ : ℝ)) ^ d₂ :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hb₁ d₁)
              (pow_le_pow_left₀ (by positivity) hb₂ d₂) (by positivity) (by positivity)
    have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N) hpow_real
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog_pow
    have hN_pos_real : (0 : ℝ) < N := by positivity
    have hM₁_pos_real : (0 : ℝ) < M₁ := by positivity
    have hM₂_pos_real : (0 : ℝ) < M₂ := by positivity
    have hsplit₁ : Real.log (3 * (N : ℝ) * (M₁ : ℝ)) =
        Real.log 3 + Real.log (M₁ : ℝ) + Real.log (N : ℝ) := by
      rw [show 3 * (N : ℝ) * (M₁ : ℝ) = (3 * (M₁ : ℝ)) * (N : ℝ) by ring,
        Real.log_mul (by positivity) hN_pos_real.ne',
        Real.log_mul (by positivity) hM₁_pos_real.ne']
    have hsplit₂ : Real.log (3 * (N : ℝ) * (M₂ : ℝ)) =
        Real.log 3 + Real.log (M₂ : ℝ) + Real.log (N : ℝ) := by
      rw [show 3 * (N : ℝ) * (M₂ : ℝ) = (3 * (M₂ : ℝ)) * (N : ℝ) by ring,
        Real.log_mul (by positivity) hN_pos_real.ne',
        Real.log_mul (by positivity) hM₂_pos_real.ne']
    rw [hsplit₁, hsplit₂] at hlog_pow
    have hlog2_pos : 0 < Real.log 2 := by linarith [one_half_lt_log_two]
    let a : ℝ := 2 * (p : ℝ) / Real.log 2
    have ha_pos : 0 < a := by positivity
    have hlog_N : Real.log (N : ℝ) ≤ (N : ℝ) / a - 1 + Real.log a := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hN_pos_real ha_pos)
      calc Real.log (N : ℝ) = Real.log (((N : ℝ) / a) * a) := by
            congr 1; field_simp [ha_pos.ne']
        _ = Real.log ((N : ℝ) / a) + Real.log a :=
            Real.log_mul (div_pos hN_pos_real ha_pos).ne' ha_pos.ne'
        _ ≤ (N : ℝ) / a - 1 + Real.log a := by linarith
    have hp_logN : (p : ℝ) * Real.log (N : ℝ) ≤
        (N : ℝ) * Real.log 2 / 2 - (p : ℝ) + (p : ℝ) * Real.log a := by
      have ha_eq : (p : ℝ) * ((N : ℝ) / a - 1 + Real.log a) =
          (N : ℝ) * Real.log 2 / 2 - (p : ℝ) + (p : ℝ) * Real.log a := by
        dsimp only [a]; field_simp [hp_pos.ne', hlog2_pos.ne']
      exact (mul_le_mul_of_nonneg_left hlog_N hp_pos.le).trans_eq ha_eq
    have hp_cast : ((d₁ : ℝ) + (d₂ : ℝ)) = (p : ℝ) := by simp [p]
    have hlog_comb : (N : ℝ) * Real.log 2 ≤
        (p : ℝ) * (Real.log 3 + Real.log a) + (d₁ : ℝ) * Real.log (M₁ : ℝ) +
          (d₂ : ℝ) * Real.log (M₂ : ℝ) + (N : ℝ) * Real.log 2 / 2 - (p : ℝ) := by
      have h1 : (d₁ : ℝ) * (Real.log 3 + Real.log (M₁ : ℝ) + Real.log (N : ℝ)) +
          (d₂ : ℝ) * (Real.log 3 + Real.log (M₂ : ℝ) + Real.log (N : ℝ)) =
          (p : ℝ) * Real.log 3 + (p : ℝ) * Real.log (N : ℝ) +
            (d₁ : ℝ) * Real.log (M₁ : ℝ) + (d₂ : ℝ) * Real.log (M₂ : ℝ) := by
        rw [← hp_cast]; ring
      linarith
    have ha_le : 3 * a ≤ 12 * (p : ℝ) := by
      have hdiv : (1 : ℝ) / Real.log 2 < 2 := by
        rw [div_lt_iff₀ hlog2_pos]; linarith [one_half_lt_log_two]
      calc 3 * a = 6 * (p : ℝ) * (1 / Real.log 2) := by dsimp only [a]; ring
        _ ≤ 6 * (p : ℝ) * 2 := mul_le_mul_of_nonneg_left hdiv.le (by positivity)
        _ = 12 * (p : ℝ) := by ring
    have hlog3a : Real.log 3 + Real.log a ≤ Real.log (12 * (p : ℝ)) := by
      rw [← Real.log_mul (by positivity) ha_pos.ne']
      exact Real.log_le_log (by positivity) ha_le
    have hN_mul : (N : ℝ) * (Real.log 2 / 2) ≤
        (p : ℝ) * Real.log (12 * (p : ℝ)) + (d₁ : ℝ) * Real.log (M₁ : ℝ) +
          (d₂ : ℝ) * Real.log (M₂ : ℝ) := by
      have h1 : (p : ℝ) * (Real.log 3 + Real.log a) ≤ (p : ℝ) * Real.log (12 * (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog3a hp_pos.le
      linarith
    have hquarter_lt : (1 / 4 : ℝ) < Real.log 2 / 2 := by linarith [one_half_lt_log_two]
    have hN_quarter : (N : ℝ) * (1 / 4 : ℝ) ≤ (N : ℝ) * (Real.log 2 / 2) :=
      mul_le_mul_of_nonneg_left hquarter_lt.le (by positivity)
    dsimp only [p] at hN_mul hN_quarter
    linarith

/-- **Pseudo-dimension bound for two-stage box piecewise-constant classes**: if `ℱ` admits a
two-stage coordinate-box decomposition with bounds `(M₁, M₂)` (`1 ≤ d₁ + d₂`, `1 ≤ M₁`, `1 ≤ M₂`),
then `ℱ` has pseudo-dimension at most
`⌊4 * (d₁ + d₂) * Real.log (12 * (d₁ + d₂)) + 4 * d₁ * Real.log M₁ + 4 * d₂ * Real.log M₂⌋₊`. -/
theorem HasPseudoDimLe.of_twoStageBoxPiecewiseConstant {α : Type*} {d₁ d₂ M₁ M₂ : ℕ}
    (hp : 1 ≤ d₁ + d₂) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {ℱ : Set (α → ℝ)} {S : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))}
    {Φ : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → α → ℝ}
    (hpiece : IsTwoStageBoxPiecewiseConstant ℱ S Φ M₁ M₂) :
    HasPseudoDimLe ℱ (Nat.floor (4 * ((d₁ + d₂ : ℕ) : ℝ) *
      Real.log (12 * ((d₁ + d₂ : ℕ) : ℝ)) +
      4 * (d₁ : ℝ) * Real.log (M₁ : ℝ) + 4 * (d₂ : ℝ) * Real.log (M₂ : ℝ))) := by
  rw [hasPseudoDimLe_iff]
  intro x y hshat
  let bound : ℝ := 4 * ((d₁ + d₂ : ℕ) : ℝ) * Real.log (12 * ((d₁ + d₂ : ℕ) : ℝ)) +
    4 * (d₁ : ℝ) * Real.log (M₁ : ℝ) + 4 * (d₂ : ℝ) * Real.log (M₂ : ℝ)
  have hpow := two_pow_le_of_twoStageBoxPiecewiseConstant hpiece hshat
  have hN_le := nat_le_twoStage_log_of_two_pow_le hp hM₁ hM₂ hpow
  have hlt := Nat.lt_floor_add_one bound
  have hB_cast : ((Nat.floor bound + 1 : ℕ) : ℝ) = (Nat.floor bound : ℝ) + 1 := by
    push_cast; rfl
  linarith

/-- Assouad dual VC-dimension bound: if `ℋ : Set (Set Θ)` has VC dimension at most `d`, then
`dualBoundaryFamily ℋ S` has VC dimension at most `2 ^ (d + 1) - 1`. -/
theorem hasVCDimLe_dualBoundaryFamily {Θ : Type*} {ℋ : Set (Set Θ)} {d : ℕ}
    (hvc : HasVCDimLe ℋ d) (S : Set Θ) :
    HasVCDimLe (dualBoundaryFamily ℋ S) (2 ^ (d + 1) - 1) := by
  classical
  rw [hasVCDimLe_iff]
  intro U hU_card hshat
  have hpow_pos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by decide)
  have hU_eq : U.card = 2 ^ (d + 1) := by omega
  let e1 : Fin (2 ^ (d + 1)) ≃ U := (Fintype.equivFinOfCardEq (by simpa using hU_eq)).symm
  let e2 : (Fin (d + 1) → Bool) ≃ Fin (2 ^ (d + 1)) :=
    Fintype.equivFinOfCardEq
      (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] :
        Fintype.card (Fin (d + 1) → Bool) = 2 ^ (d + 1))
  let e : (Fin (d + 1) → Bool) ≃ U := e2.trans e1
  have hθ_ex : ∀ i : Fin (d + 1), ∃ θ ∈ S, ∀ γ : Fin (d + 1) → Bool,
      (θ ∈ (e γ).val.val) ↔ γ i = true := by
    intro i
    let T : Set ℋ := {H : ℋ | ∃ (hH : H ∈ U), (e.symm ⟨H, hH⟩) i = true}
    have hT_sub : T ⊆ (U : Set ℋ) := fun _ hH ↦ hH.1
    obtain ⟨A, hA_mem, hA_inter⟩ := hshat hT_sub
    obtain ⟨θ, hθS, rfl⟩ := mem_dualBoundaryFamily_iff.mp hA_mem
    refine ⟨θ, hθS, fun γ ↦ ?_⟩
    have hmem : (e γ).val ∈ (U : Set ℋ) ∩ {H : ℋ | θ ∈ H.val} ↔ (e γ).val ∈ T := by
      rw [hA_inter]
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, T] at hmem
    have h1 : θ ∈ (e γ).val.val ↔ ∃ hH : (e γ).val ∈ U, (e.symm ⟨(e γ).val, hH⟩) i = true :=
      ⟨fun h ↦ ⟨(e γ).property, (hmem.mp ⟨(e γ).property, h⟩).2⟩, fun ⟨hH, h⟩ ↦
          (hmem.mpr ⟨hH, h⟩).2⟩
    simpa using h1
  choose θ hθS hθ_spec using hθ_ex
  have hθ_inj : Function.Injective θ := by
    intro i₁ i₂ heq
    by_contra hne
    let γ : Fin (d + 1) → Bool := fun i ↦ decide (i = i₁)
    have h1 := (hθ_spec i₁ γ).mpr (by simp [γ])
    have h2 := (hθ_spec i₂ γ).mp (heq ▸ h1)
    simp [γ, Ne.symm hne] at h2
  let P : Finset Θ := Finset.univ.image θ
  have hP_card : P.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_fin]
  refine hvc P hP_card fun V hVP ↦ ?_
  let γ : Fin (d + 1) → Bool := fun i ↦ decide (θ i ∈ V)
  refine ⟨(e γ).val.val, (e γ).val.property, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxP, hxH⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxP)
    exact of_decide_eq_true ((hθ_spec i γ).mp hxH)
  · intro x hxV
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hVP hxV))
    exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      (hθ_spec i γ).mpr (decide_eq_true hxV)⟩

/-- **Dual-VC boundary-class piecewise-constant pseudo-dimension bound**
(Balcan–DeBlasio–Dick–Vitercik): if `ℱ = Φ '' S` admits an `M`-boundary decomposition over `ℋ`
whose dual family `dualBoundaryFamily ℋ S` has VC dimension at most `d_dual`
(`1 ≤ d_dual`, `1 ≤ M`), then `ℱ` has pseudo-dimension at most
`⌊4 * d_dual * Real.log (12 * d_dual * M)⌋₊`. -/
theorem HasPseudoDimLe.of_dualBoundaryPiecewiseConstant {Θ α : Type*} {d_dual M : ℕ}
    (hd : 1 ≤ d_dual) (hM : 1 ≤ M) {ℱ : Set (α → ℝ)} {S : Set Θ} {Φ : Θ → α → ℝ}
    {ℋ : Set (Set Θ)} (hvc : HasVCDimLe (dualBoundaryFamily ℋ S) d_dual)
    (hpiece : IsBoundaryPiecewiseConstant ℱ S Φ ℋ M) :
    HasPseudoDimLe ℱ (Nat.floor (4 * (d_dual : ℝ) * Real.log (12 * (d_dual : ℝ) * (M : ℝ)))) := by
  classical
  rcases hpiece with ⟨rfl, hbound⟩
  rw [hasPseudoDimLe_iff]
  intro x y hshat
  let B : ℕ := Nat.floor (4 * (d_dual : ℝ) * Real.log (12 * (d_dual : ℝ) * (M : ℝ)))
  let N : ℕ := B + 1
  choose H hH_mem hH_eq using hbound
  let grid : Fin N × Fin M → ℋ := fun p ↦ ⟨H (x p.1) p.2, hH_mem (x p.1) p.2⟩
  have htrace : (tupleTrace (dualBoundaryFamily ℋ S) grid).card ≤ (N * M + 1) ^ d_dual := by
    simpa [Fintype.card_prod] using hvc.card_tupleTrace_le_add_one_pow grid
  let θ_of_pat : (Fin N → Bool) → Θ := fun γ ↦ Classical.choose (Classical.choose_spec (hshat γ)).1
  have hθ_S : ∀ γ, θ_of_pat γ ∈ S := fun γ ↦
    (Classical.choose_spec (Classical.choose_spec (hshat γ)).1).1
  have hθ_eq : ∀ γ, Φ (θ_of_pat γ) = Classical.choose (hshat γ) := fun γ ↦
    (Classical.choose_spec (Classical.choose_spec (hshat γ)).1).2
  have hθ_iff : ∀ γ (i : Fin N), (y i < Φ (θ_of_pat γ) (x i)) ↔ γ i = true := fun γ i ↦ by
    rw [hθ_eq γ]
    exact (Classical.choose_spec (hshat γ)).2 i
  let patTrace : (Fin N → Bool) → Finset (Fin N × Fin M) := fun γ ↦
    Finset.univ.filter fun p : Fin N × Fin M ↦ θ_of_pat γ ∈ (grid p).val
  have hpat_mem : ∀ γ, patTrace γ ∈ tupleTrace (dualBoundaryFamily ℋ S) grid := fun γ ↦ by
    rw [mem_tupleTrace_iff]
    refine ⟨{B : ℋ | θ_of_pat γ ∈ B.val}, ⟨θ_of_pat γ, hθ_S γ, rfl⟩, fun p ↦ ?_⟩
    simp [patTrace]
  have hpat_inj : Function.Injective patTrace := by
    intro γ₁ γ₂ hEq
    funext i
    have hag : ∀ j : Fin M, θ_of_pat γ₁ ∈ H (x i) j ↔ θ_of_pat γ₂ ∈ H (x i) j := fun j ↦ by
      have hmem1 : (i, j) ∈ patTrace γ₁ ↔ (i, j) ∈ patTrace γ₂ := by rw [hEq]
      simpa [patTrace, grid] using hmem1
    have hΦ_eq : Φ (θ_of_pat γ₁) (x i) = Φ (θ_of_pat γ₂) (x i) :=
      hH_eq (x i) (θ_of_pat γ₁) (hθ_S γ₁) (θ_of_pat γ₂) (hθ_S γ₂) hag
    by_cases hlt : y i < Φ (θ_of_pat γ₁) (x i)
    · exact ((hθ_iff γ₁ i).mp hlt).trans ((hθ_iff γ₂ i).mp (hΦ_eq ▸ hlt)).symm
    · have h1 : γ₁ i = false := by
        cases h : γ₁ i
        · rfl
        · exact False.elim (hlt ((hθ_iff γ₁ i).mpr h))
      have h2 : γ₂ i = false := by
        cases h : γ₂ i
        · rfl
        · exact False.elim (hlt (hΦ_eq ▸ (hθ_iff γ₂ i).mpr h))
      exact h1.trans h2.symm
  have hpow_le : 2 ^ N ≤ (tupleTrace (dualBoundaryFamily ℋ S) grid).card := by
    calc 2 ^ N = (Finset.univ : Finset (Fin N → Bool)).card := by simp
      _ = ((Finset.univ : Finset (Fin N → Bool)).image patTrace).card :=
          (Finset.card_image_of_injective _ hpat_inj).symm
      _ ≤ (tupleTrace (dualBoundaryFamily ℋ S) grid).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun γ _ ↦ hpat_mem γ)
  have hpow_2N : 2 ^ N ≤ (2 * N * M + 1) ^ d_dual := by
    have hmul : N * M + 1 ≤ 2 * N * M + 1 := by
      have h1 : N * M ≤ 2 * (N * M) := Nat.le_mul_of_pos_left _ (by decide)
      rw [Nat.mul_assoc]
      omega
    exact hpow_le.trans (htrace.trans (Nat.pow_le_pow_left hmul d_dual))
  have hN_le := nat_le_four_mul_log_of_two_pow_le hd hM hpow_2N
  have hlt := Nat.lt_floor_add_one (4 * (d_dual : ℝ) * Real.log (12 * (d_dual : ℝ) * (M : ℝ)))
  have hN_cast : (N : ℝ) =
      (Nat.floor (4 * (d_dual : ℝ) * Real.log (12 * (d_dual : ℝ) * (M : ℝ))) : ℝ) + 1 := by
    push_cast [N, B]
    rfl
  linarith

/-- **Primal-VC boundary-class piecewise-constant pseudo-dimension bound**: if `ℱ = Φ '' S`
admits an `M`-boundary decomposition over `ℋ : Set (Set Θ)` with `HasVCDimLe ℋ d_H` (`1 ≤ M`),
then `ℱ` has pseudo-dimension at most
`⌊4 * (2 ^ (d_H + 1) - 1) * Real.log (12 * (2 ^ (d_H + 1) - 1) * M)⌋₊`. -/
theorem HasPseudoDimLe.of_boundaryPiecewiseConstant {Θ α : Type*} {d_H M : ℕ}
    (hM : 1 ≤ M) {ℱ : Set (α → ℝ)} {S : Set Θ} {Φ : Θ → α → ℝ}
    {ℋ : Set (Set Θ)} (hvc : HasVCDimLe ℋ d_H)
    (hpiece : IsBoundaryPiecewiseConstant ℱ S Φ ℋ M) :
    HasPseudoDimLe ℱ (Nat.floor (4 * ((2 ^ (d_H + 1) - 1 : ℕ) : ℝ) *
      Real.log (12 * ((2 ^ (d_H + 1) - 1 : ℕ) : ℝ) * (M : ℝ)))) :=
  HasPseudoDimLe.of_dualBoundaryPiecewiseConstant
    (Nat.le_sub_of_add_le (Nat.le_self_pow (Nat.succ_ne_zero d_H) 2)) hM
    (hasVCDimLe_dualBoundaryFamily hvc S) hpiece

end PiecewisePseudoDim

/-! ### 2. Pointwise-Separable Uniform Deviation, Sample Complexity, and `[Nontrivial]` Witnesses -/

section UniformDeviationAndSampleComplexity

/-- Any function class on a countable domain `α` admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_of_countable_domain {α : Type*} [Countable α]
    (ℱ : Set (α → ℝ)) : HasCountablePointwiseDense ℱ := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℱ
  refine ⟨Subtype.val '' D, Subtype.coe_image_subset ℱ D, hD_cnt.image _, fun f hf ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨f, hf⟩)
  exact ⟨fun k ↦ (u k).val, fun k ↦ Set.mem_image_of_mem _ (hu_mem k), fun x ↦
    (continuous_apply x).continuousAt.tendsto.comp
      (continuous_subtypeVal.continuousAt.tendsto.comp hu_tend)⟩

private lemma empiricalSupDiscrepancy_lossClass_eq_of_pointwiseDense
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β))
    [IsProbabilityMeasure P] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hlim : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (f x)))
    {L M : ℝ} {loss : ℝ → β → ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2) (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |loss y₁ b - loss y₂ b| ≤ L * |y₁ - y₂|)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M)
    {n : ℕ} (z : Fin n → α × β) :
    empiricalSupDiscrepancy P (lossClass loss ℱ) z =
      empiricalSupDiscrepancy P (lossClass loss ℱ₀) z := by
  refine empiricalSupDiscrepancy_eq_of_pointwiseDense P (lossClass_mono loss hsub)
    (fun g hg ↦ by obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg; exact hmeas f hf)
    (fun g hg p ↦ by
      obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg
      obtain ⟨h0, hM_le⟩ := hloss_rng f hf p
      exact abs_le.mpr ⟨by linarith, hM_le⟩)
    (fun g hg ↦ by
      obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg
      obtain ⟨u, hu_mem, hu_lim⟩ := hlim f hf
      refine ⟨fun k p ↦ loss (u k p.1) p.2, fun k ↦ ⟨u k, hu_mem k, rfl⟩, fun p ↦ ?_⟩
      have hcont : Continuous fun y : ℝ ↦ loss y p.2 :=
        Metric.continuous_iff.mpr fun y₀ η hη ↦ by
          rcases eq_or_lt_of_le hL with rfl | hL_pos
          · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
            rw [Real.dist_eq]
            exact (hlip p.2 y y₀).trans_lt (by simpa using hη)
          · refine ⟨η / L, div_pos hη hL_pos, fun y hy ↦ ?_⟩
            exact (hlip p.2 y y₀).trans_lt (by
              simpa [Real.dist_eq] using (lt_div_iff₀' hL_pos).mp hy)
      exact hcont.continuousAt.tendsto.comp (hu_lim p.1)) z

/-- Pointwise-separable extension of `measureReal_empiricalSupDiscrepancy_lossClass_ge_le`:
replaces `ℱ.Countable` with `HasCountablePointwiseDense ℱ`. -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_loss_ge_le_of_pointwiseDense
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure (α × β))
    [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {d n : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) (hsep : HasCountablePointwiseDense ℱ) {B L M δ : ℝ}
    (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {loss : ℝ → β → ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable fun p : α × β ↦ loss (f p.1) p.2) (hL : 0 ≤ L)
    (hlip : ∀ b y₁ y₂, |loss y₁ b - loss y₂ b| ≤ L * |y₁ - y₂|) (hM : 0 < M)
    (hloss_rng : ∀ f ∈ ℱ, ∀ p : α × β, 0 ≤ loss (f p.1) p.2 ∧ loss (f p.1) p.2 ≤ M)
    (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεB : (ε : ℝ) ≤ 2 * B)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real { z : Fin n → α × β |
      2 * (L * (ε : ℝ) + M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * B /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + M * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
          empiricalSupDiscrepancy P (lossClass loss ℱ) z } ≤ δ := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hpdim₀ : HasPseudoDimLe ℱ₀ d := hpdim.mono_left hsub
  have hdev := hpdim₀.measureReal_empiricalSupDiscrepancy_lossClass_ge_le P hcnt
    (fun f hf ↦ hbdd f (hsub hf)) (fun f hf ↦ hmeas f (hsub hf)) hL hlip hM
    (fun f hf ↦ hloss_rng f (hsub hf)) hd hdn hε hεB hδ0 hδ1
  have heq : ∀ z : Fin n → α × β,
      empiricalSupDiscrepancy P (lossClass loss ℱ) z =
        empiricalSupDiscrepancy P (lossClass loss ℱ₀) z :=
    empiricalSupDiscrepancy_lossClass_eq_of_pointwiseDense P hsub hlim hmeas hL hlip hloss_rng
  simpa only [heq] using hdev

/-- Pointwise-separable high-probability uniform deviation bound directly on a nonnegatively
bounded class `ℱ : Set (α → ℝ)` (`0 ≤ f a ≤ M`) via identity loss on `α × Unit`. -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_ge_le_of_pointwiseDense
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d)
    (hsep : HasCountablePointwiseDense ℱ) {M δ : ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hM : 0 < M)
    (hℱ_rng : ∀ f ∈ ℱ, ∀ a : α, 0 ≤ f a ∧ f a ≤ M)
    (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεM : (ε : ℝ) ≤ 2 * M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      2 * ((ε : ℝ) + M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * M /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + M * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
          empiricalSupDiscrepancy P ℱ x } ≤ δ := by
  let e : α → α × Unit := fun a ↦ (a, ())
  have he_meas : Measurable e := measurable_id.prodMk measurable_const
  let P' : Measure (α × Unit) := P.map e
  have hP'_prob : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  let loss : ℝ → Unit → ℝ := fun y _ ↦ y
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hdev := hpdim.measureReal_empiricalSupDiscrepancy_loss_ge_le_of_pointwiseDense P'
    ⟨ℱ₀, hsub, hcnt, hlim⟩ (B := M)
    (fun f hf a ↦ abs_le.mpr ⟨by linarith [(hℱ_rng f hf a).1], (hℱ_rng f hf a).2⟩)
    (loss := loss) (fun f hf ↦ (hmeas f hf).comp measurable_fst) zero_le_one
    (fun _ y₁ y₂ ↦ by simp [loss]) hM (fun f hf p ↦ hℱ_rng f hf p.1) hd hdn hε hεM hδ0 hδ1
  let mapProd : (Fin n → α) → (Fin n → α × Unit) := fun x i ↦ e (x i)
  have hmap_meas : Measurable mapProd :=
    Measurable.of_eval fun i ↦ he_meas.comp (measurable_pi_apply i)
  have hpi_map : (Measure.pi fun _ : Fin n ↦ P).map mapProd = Measure.pi fun _ : Fin n ↦ P' :=
    Measure.pi_map_pi fun _ : Fin n ↦ he_meas.aemeasurable
  have hdisc_eq : ∀ x : Fin n → α,
      empiricalSupDiscrepancy P' (lossClass loss ℱ) (mapProd x) =
        empiricalSupDiscrepancy P ℱ x := by
    intro x
    have hmap_f : ∀ f ∈ ℱ,
        empiricalExpectation (mapProd x) (fun p : α × Unit ↦ f p.1) - ∫ p : α × Unit, f p.1 ∂P' =
          empiricalExpectation x f - ∫ a, f a ∂P := fun f hf ↦ by
      have hemp : empiricalExpectation (mapProd x) (fun p : α × Unit ↦ f p.1) =
          empiricalExpectation x f := by
        rw [empiricalExpectation_def, empiricalExpectation_def]
      have hint : ∫ p : α × Unit, f p.1 ∂P' = ∫ a, f a ∂P := by
        change ∫ p : α × Unit, (f ∘ Prod.fst) p ∂P.map e = ∫ a, f a ∂P
        rw [integral_map he_meas.aemeasurable
          ((hmeas f hf).comp measurable_fst).aestronglyMeasurable]
        rfl
      rw [hemp, hint]
    rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
    congr 1
    ext r
    simp only [Set.mem_image, mem_lossClass_iff]
    exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hr⟩ ↦ ⟨f, hf, hmap_f f hf ▸ hr⟩,
      fun ⟨f, hf, hr⟩ ↦ ⟨fun p : α × Unit ↦ f p.1, ⟨f, hf, rfl⟩, (hmap_f f hf).symm ▸ hr⟩⟩
  have hdisc_fun_eq : empiricalSupDiscrepancy P' (lossClass loss ℱ) =
      empiricalSupDiscrepancy P' (lossClass loss ℱ₀) :=
    funext (empiricalSupDiscrepancy_lossClass_eq_of_pointwiseDense (n := n) P' hsub hlim
      (fun f hf ↦ (hmeas f hf).comp measurable_fst) zero_le_one
      (fun _ y₁ y₂ ↦ by simp [loss]) (fun f hf p ↦ hℱ_rng f hf p.1))
  have hmeas_disc : Measurable (empiricalSupDiscrepancy P' (lossClass loss ℱ) :
      (Fin n → α × Unit) → ℝ) := by
    rw [hdisc_fun_eq]
    exact measurable_empiricalSupDiscrepancy P' hcnt.lossClass
      fun g hg ↦ by
        obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg
        exact (hmeas f (hsub hf)).comp measurable_fst
  let s : Set (Fin n → α × Unit) := { z : Fin n → α × Unit |
    2 * (1 * (ε : ℝ) + M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * M /
      ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + M * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
        empiricalSupDiscrepancy P' (lossClass loss ℱ) z }
  have hs_meas : MeasurableSet s := measurableSet_le measurable_const hmeas_disc
  have hmeas_pre : {x : Fin n → α |
      2 * ((ε : ℝ) + M * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * M /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + M * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
          empiricalSupDiscrepancy P ℱ x} = mapProd ⁻¹' s := by
    ext x
    simp [s, hdisc_eq x]
  rw [hmeas_pre]
  simp only [measureReal_def] at hdev ⊢
  rw [← hpi_map, Measure.map_apply hmap_meas hs_meas] at hdev
  exact hdev

/-- Pointwise-separable high-probability uniform deviation bound for symmetrically bounded classes
`∀ f ∈ ℱ, ∀ a, |f a| ≤ H`. -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_abs_le_ge_le_of_pointwiseDense
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d)
    (hsep : HasCountablePointwiseDense ℱ) {H δ : ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ H)
    (hd : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (hεH : (ε : ℝ) ≤ 4 * H)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      2 * ((ε : ℝ) + (2 * H) * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * (2 * H) /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + (2 * H) * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
          empiricalSupDiscrepancy P ℱ x } ≤ δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hd.trans hdn⟩⟩
  let 𝒢 : Set (α → ℝ) := (fun f a ↦ f a + H) '' ℱ
  have hpdim𝒢 : HasPseudoDimLe 𝒢 d := by
    rw [hasPseudoDimLe_iff]
    intro x y hshat
    refine hasPseudoDimLe_iff.mp hpdim x (fun i ↦ y i - H) fun γ ↦ ?_
    obtain ⟨_, ⟨f, hf, rfl⟩, hiff⟩ := hshat γ
    exact ⟨f, hf, fun i ↦ by simpa [sub_lt_iff_lt_add] using hiff i⟩
  have hsep𝒢 : HasCountablePointwiseDense 𝒢 := by
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    refine ⟨(fun f a ↦ f a + H) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := hlim f hf
    exact ⟨fun k a ↦ u k a + H, fun k ↦ mem_image_of_mem _ (hu_mem k),
      fun a ↦ (hu_lim a).add tendsto_const_nhds⟩
  have hmeas𝒢 : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hmeas f hf).add measurable_const
  have hrng𝒢 : ∀ g ∈ 𝒢, ∀ a : α, 0 ≤ g a ∧ g a ≤ 2 * H := by
    rintro _ ⟨f, hf, rfl⟩ a
    obtain ⟨h1, h2⟩ := abs_le.mp (hbdd f hf a)
    exact ⟨by linarith, by linarith⟩
  have hdev := hpdim𝒢.measureReal_empiricalSupDiscrepancy_ge_le_of_pointwiseDense P hsep𝒢
    hmeas𝒢 (by positivity : 0 < 2 * H) hrng𝒢 hd hdn hε (by linarith) hδ0 hδ1
  have hint : ∀ g ∈ 𝒢, Integrable g P := fun g hg ↦
    Integrable.of_bound (hmeas𝒢 g hg).aestronglyMeasurable (2 * H)
      (ae_of_all P fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hrng𝒢 g hg a).1]
        exact (hrng𝒢 g hg a).2)
  have hdisc : ∀ x : Fin n → α, empiricalSupDiscrepancy P 𝒢 x = empiricalSupDiscrepancy P ℱ x := by
    intro x
    have hℱ_eq : ℱ = (fun g a ↦ g a - H) '' 𝒢 := by
      ext f
      simp only [𝒢, mem_image]
      constructor
      · intro hf
        exact ⟨fun a ↦ f a + H, ⟨f, hf, rfl⟩, funext fun a ↦ add_sub_cancel_right _ _⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        convert hf using 1
        ext a
        ring
    conv_rhs => rw [hℱ_eq]
    exact (empiricalSupDiscrepancy_sub_const P hint H x).symm
  simpa only [hdisc] using hdev

private lemma sqrt_add_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a + √b ≤ √(2 * (a + b)) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (√a - √b), Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

private lemma log_two_mul_le_self {u : ℝ} (hu : 0 < u) : Real.log u ≤ u := by
  have hlog : Real.log (√u) ≤ √u - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  have h1 : Real.log u = 2 * Real.log (√u) := by
    rw [← Real.sq_sqrt hu.le, Real.log_pow]
    norm_num
  nlinarith [sq_nonneg (√u - 1), Real.mul_self_sqrt hu.le]

/-- Explicit finite-sample uniform deviation rate for bounded pointwise-separable classes of
pseudo-dimension `≤ d` (`1 ≤ d`, `d ≤ n`): with probability at least `1 - δ`,
`empiricalSupDiscrepancy P ℱ x ≤ 12 * H * √((d * log (2 * e * n / d) + log (1 / δ)) / n)`. -/
theorem HasPseudoDimLe.measureReal_empiricalSupDiscrepancy_rate_le
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} {d n : ℕ} (hpdim : HasPseudoDimLe ℱ d)
    (hsep : HasCountablePointwiseDense ℱ) {H δ : ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ H)
    (hd : 1 ≤ d) (hdn : d ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real { x : Fin n → α |
      12 * H * √(((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) +
        Real.log (1 / δ)) / (n : ℝ)) ≤ empiricalSupDiscrepancy P ℱ x } ≤ δ := by
  have hn : 1 ≤ n := hd.trans hdn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_real : (d : ℝ) ≤ n := by exact_mod_cast hdn
  let ε : ℝ≥0 := ⟨H * √((d : ℝ) / (n : ℝ)), by positivity⟩
  have hε_pos : 0 < (ε : ℝ) := mul_pos hH (Real.sqrt_pos.mpr (div_pos hd_pos hn_pos))
  have hsqrt_dn_le : √((d : ℝ) / (n : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hn_pos).mpr hdn_real
  have hεH : (ε : ℝ) ≤ 4 * H := by
    calc (ε : ℝ) = H * √((d : ℝ) / (n : ℝ)) := rfl
      _ ≤ H * 1 := mul_le_mul_of_nonneg_left hsqrt_dn_le hH.le
      _ ≤ 4 * H := by linarith
  have hdev := hpdim.measureReal_empiricalSupDiscrepancy_abs_le_ge_le_of_pointwiseDense P hsep
    hmeas hH hbdd hd hdn hε_pos hεH hδ0 hδ1
  let R : ℝ := 2 * Real.exp 1 * (n : ℝ) / (d : ℝ)
  have hR_ge_e : Real.exp 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hdn_real
    calc Real.exp 1 ≤ 2 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) := by nlinarith [Real.exp_pos 1]
      _ = R := by simp only [R]; ring
  have hlogR_ge_one : 1 ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR_ge_e
  have hratio_eq : 2 * Real.exp 1 * (n : ℝ) * (2 * H) / ((ε : ℝ) * (d : ℝ)) =
      4 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) * √((n : ℝ) / (d : ℝ)) := by
    have hε_coe : (ε : ℝ) = H * √((d : ℝ) / (n : ℝ)) := rfl
    have hsqrt_inv : √((d : ℝ) / (n : ℝ)) = 1 / √((n : ℝ) / (d : ℝ)) := by
      rw [Real.sqrt_div hd_pos.le, Real.sqrt_div hn_pos.le, one_div_div]
    have hsqrt_pos : 0 < √((n : ℝ) / (d : ℝ)) := Real.sqrt_pos.mpr (div_pos hn_pos hd_pos)
    rw [hε_coe, hsqrt_inv]
    field_simp [hH.ne', hd_pos.ne', hn_pos.ne', hsqrt_pos.ne']
    ring
  have hratio_le : 4 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) * √((n : ℝ) / (d : ℝ)) ≤ R ^ 2 := by
    have he_ge_one : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hnd_ge_one : 1 ≤ (n : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hdn_real
    have hsqrt_nd_le : √((n : ℝ) / (d : ℝ)) ≤ (n : ℝ) / (d : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc 4 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) * √((n : ℝ) / (d : ℝ))
        ≤ 4 * (Real.exp 1) ^ 2 * ((n : ℝ) / (d : ℝ)) * ((n : ℝ) / (d : ℝ)) := by
          gcongr
          nlinarith
      _ = R ^ 2 := by simp only [R]; ring
  have hlog_ratio_le :
      Real.log (2 * Real.exp 1 * (n : ℝ) * (2 * H) / ((ε : ℝ) * (d : ℝ))) ≤ 2 * Real.log R := by
    rw [hratio_eq]
    have hpos : 0 < 4 * Real.exp 1 * ((n : ℝ) / (d : ℝ)) * √((n : ℝ) / (d : ℝ)) := by
      have := Real.exp_pos 1
      positivity
    exact (Real.log_le_log hpos hratio_le).trans_eq (Real.log_pow R 2)
  set A : ℝ := (d : ℝ) * Real.log R / (n : ℝ)
  set B : ℝ := Real.log (1 / δ) / (n : ℝ)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := div_nonneg (Real.log_nonneg ((one_le_div hδ0).mpr hδ1)) hn_pos.le
  have hε_le_A : (ε : ℝ) ≤ H * √A := by
    have hdn_le_A : (d : ℝ) / (n : ℝ) ≤ A := by
      simpa [A, mul_div_assoc] using
        div_le_div_of_nonneg_right (le_mul_of_one_le_right hd_pos.le hlogR_ge_one) hn_pos.le
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdn_le_A) hH.le
  have hmid_le_A : √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * (2 * H) /
      ((ε : ℝ) * (d : ℝ))) / (n : ℝ)) ≤ 2 * √A := by
    have h1 : (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * (2 * H) /
        ((ε : ℝ) * (d : ℝ))) / (n : ℝ) ≤ 4 * A := by
      calc (d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * (2 * H) /
            ((ε : ℝ) * (d : ℝ))) / (n : ℝ)
          ≤ (d : ℝ) * (2 * Real.log R) / (n : ℝ) := by gcongr
        _ = 2 * A := by simp only [A]; ring
        _ ≤ 4 * A := by linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
  have htail_le_B : (2 * H) * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤ 2 * H * √B := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    exact div_le_div_of_nonneg_left hlog_nn hn_pos (by linarith)
  have hrhs_le : 2 * ((ε : ℝ) + (2 * H) * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * (2 * H) /
      ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + (2 * H) * √(Real.log (1 / δ) / (2 * (n : ℝ))) ≤
      12 * H * √(A + B) := by
    have hsum_sq : √A + √B ≤ √(2 * (A + B)) := sqrt_add_sqrt_le hA_nn hB_nn
    have h2AB : √(2 * (A + B)) ≤ 2 * √(A + B) := by
      have h1 : 2 * (A + B) ≤ 4 * (A + B) := by linarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
    have hA_le_AB : √A ≤ √(A + B) := Real.sqrt_le_sqrt (by linarith)
    calc 2 * ((ε : ℝ) + (2 * H) * √((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) * (2 * H) /
          ((ε : ℝ) * (d : ℝ))) / (n : ℝ))) + (2 * H) * √(Real.log (1 / δ) / (2 * (n : ℝ)))
        ≤ 2 * (H * √A + (2 * H) * (2 * √A)) + 2 * H * √B := by gcongr
      _ = 8 * H * √A + 2 * H * (√A + √B) := by ring
      _ ≤ 8 * H * √(A + B) + 2 * H * (2 * √(A + B)) := by
          gcongr
          exact hsum_sq.trans h2AB
      _ = 12 * H * √(A + B) := by ring
  have hAB_eq : A + B = ((d : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d : ℝ)) +
      Real.log (1 / δ)) / (n : ℝ) := by
    simp only [A, B, R]
    ring
  refine (measureReal_mono fun x hx ↦ ?_).trans hdev
  simp only [Set.mem_ofPred_eq] at hx ⊢
  linarith [hAB_eq ▸ hrhs_le]

/-- **Sample complexity bound for finite pseudo-dimension classes**: for any pointwise-separable
measurable class `ℱ` bounded by `H > 0` with `HasPseudoDimLe ℱ d`, target accuracy `η > 0`, and
confidence `δ ∈ (0, 1]`, there exists `N₀ ≥ 1` such that for all sample sizes `n ≥ N₀`,
`(Measure.pi fun _ : Fin n ↦ P).real { x | η ≤ empiricalSupDiscrepancy P ℱ x } ≤ δ`. -/
theorem HasPseudoDimLe.exists_sampleComplexity_empiricalSupDiscrepancy_le
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d)
    (hsep : HasCountablePointwiseDense ℱ) {H η δ : ℝ}
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ a : α, |f a| ≤ H)
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (Measure.pi fun _ : Fin n ↦ P).real
        { x : Fin n → α | η ≤ empiricalSupDiscrepancy P ℱ x } ≤ δ := by
  let d' : ℕ := max d 1
  have hd'1 : 1 ≤ d' := le_max_right d 1
  have hpdim' : HasPseudoDimLe ℱ d' := hpdim.mono_dim (le_max_left d 1)
  have hd'_pos : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'1
  let A : ℝ := (12 * H) ^ 2 * (d' : ℝ) / η ^ 2
  have hA_pos : 0 < A := by positivity
  let C : ℝ := 2 * Real.exp 1 / (d' : ℝ)
  have hC_pos : 0 < C := div_pos (mul_pos zero_lt_two (Real.exp_pos 1)) hd'_pos
  let K : ℝ := (12 * H) ^ 2 * ((d' : ℝ) * max 0 (Real.log C) + Real.log (1 / δ)) / η ^ 2
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hK_nn : 0 ≤ K := by positivity
  let M : ℝ := max (4 * A) (max (4 * A * max 1 (Real.log (4 * A))) (2 * K))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 4 * A) (le_max_left _ _)
  let N₀ : ℕ := max d' (Nat.ceil M + 1)
  refine ⟨N₀, hd'1.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hdn' : d' ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hd'1.trans hdn')
  have hn_gt_M : M < n :=
    lt_of_le_of_lt (Nat.le_ceil M)
      (by exact_mod_cast (by omega : Nat.ceil M < n))
  have hn_4A : 4 * A < n := lt_of_le_of_lt (le_max_left _ _) hn_gt_M
  have hn_log : 4 * A * max 1 (Real.log (4 * A)) < n :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn_gt_M
  have hn_2K : 2 * K < n :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn_gt_M
  have hlog_n : Real.log (n : ℝ) ≤ Real.log (4 * A) + (n : ℝ) / (4 * A) := by
    have h4A_pos : 0 < 4 * A := by positivity
    have hsplit : Real.log (n : ℝ) = Real.log (4 * A) + Real.log ((n : ℝ) / (4 * A)) := by
      rw [← Real.log_mul h4A_pos.ne' (div_pos hn_pos h4A_pos).ne']
      congr 1
      field_simp [hA_pos.ne']
    rw [hsplit]
    gcongr
    exact log_two_mul_le_self (div_pos hn_pos h4A_pos)
  have hA_logn : A * Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : A * Real.log (4 * A) ≤ (n : ℝ) / 4 := by
      have hle : A * Real.log (4 * A) ≤ A * max 1 (Real.log (4 * A)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hA_pos.le
      linarith
    have h2 : A * ((n : ℝ) / (4 * A)) = (n : ℝ) / 4 := by
      field_simp [hA_pos.ne']
    calc A * Real.log (n : ℝ)
        ≤ A * (Real.log (4 * A) + (n : ℝ) / (4 * A)) :=
          mul_le_mul_of_nonneg_left hlog_n hA_pos.le
      _ = A * Real.log (4 * A) + A * ((n : ℝ) / (4 * A)) := by ring
      _ ≤ (n : ℝ) / 4 + (n : ℝ) / 4 := by linarith
      _ = (n : ℝ) / 2 := by ring
  have hlog_Cn : Real.log (2 * Real.exp 1 * (n : ℝ) / (d' : ℝ)) ≤
      max 0 (Real.log C) + Real.log (n : ℝ) := by
    rw [show 2 * Real.exp 1 * (n : ℝ) / (d' : ℝ) = C * (n : ℝ) by simp only [C]; ring,
      Real.log_mul hC_pos.ne' hn_pos.ne']
    linarith [le_max_right (0 : ℝ) (Real.log C)]
  have hnum_le : (12 * H) ^ 2 * ((d' : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d' : ℝ)) +
      Real.log (1 / δ)) ≤ η ^ 2 * (n : ℝ) := by
    have hK_eq : η ^ 2 * K =
        (12 * H) ^ 2 * ((d' : ℝ) * max 0 (Real.log C) + Real.log (1 / δ)) := by
      simp only [K]; field_simp [hη.ne']
    have hA_eq : ((12 * H) ^ 2 * (d' : ℝ)) * Real.log (n : ℝ) =
        η ^ 2 * (A * Real.log (n : ℝ)) := by
      simp only [A]; field_simp [hη.ne']
    have h1 : (12 * H) ^ 2 * ((d' : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d' : ℝ)) +
        Real.log (1 / δ)) ≤
        η ^ 2 * K + η ^ 2 * (A * Real.log (n : ℝ)) := by
      calc (12 * H) ^ 2 * ((d' : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d' : ℝ)) +
            Real.log (1 / δ))
          ≤ (12 * H) ^ 2 * ((d' : ℝ) * (max 0 (Real.log C) + Real.log (n : ℝ)) +
              Real.log (1 / δ)) := by gcongr
        _ = (12 * H) ^ 2 * ((d' : ℝ) * max 0 (Real.log C) + Real.log (1 / δ)) +
              ((12 * H) ^ 2 * (d' : ℝ)) * Real.log (n : ℝ) := by ring
        _ = η ^ 2 * K + η ^ 2 * (A * Real.log (n : ℝ)) := by
              rw [hK_eq, hA_eq]
    have hK_le : K ≤ (n : ℝ) / 2 := by linarith
    nlinarith [sq_pos_of_pos hη]
  have hrate_le_eta : 12 * H * √(((d' : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d' : ℝ)) +
      Real.log (1 / δ)) / (n : ℝ)) ≤ η := by
    refine (sq_le_sq₀ (by positivity) hη.le).mp ?_
    have harg_nn : 0 ≤ ((d' : ℝ) * Real.log (2 * Real.exp 1 * (n : ℝ) / (d' : ℝ)) +
        Real.log (1 / δ)) / (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) / (d' : ℝ) := (one_le_div hd'_pos).mpr (by exact_mod_cast hdn')
      have h2 : Real.exp 1 ≤ 2 * Real.exp 1 * (n : ℝ) / (d' : ℝ) := by
        have := Real.exp_pos 1
        calc Real.exp 1 ≤ 2 * Real.exp 1 * ((n : ℝ) / (d' : ℝ)) := by nlinarith
          _ = 2 * Real.exp 1 * (n : ℝ) / (d' : ℝ) := by ring
      have hlog1 : 1 ≤ Real.log (2 * Real.exp 1 * (n : ℝ) / (d' : ℝ)) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h2
      positivity
    rw [mul_pow, Real.sq_sqrt harg_nn, ← mul_div_assoc, div_le_iff₀ hn_pos]
    exact hnum_le
  have hdev := hpdim'.measureReal_empiricalSupDiscrepancy_rate_le P hsep hmeas hH hbdd
    hd'1 hdn' hδ0 hδ1
  refine (measureReal_mono fun x hx ↦ ?_).trans hdev
  simp only [Set.mem_ofPred_eq] at hx ⊢
  exact hrate_le_eta.trans hx

/-- Canonical `[Nontrivial]` separation and active witnesses on `ℝ`:
a threshold class on `[0, 1]` admitting a `2`-piece coordinate-box decomposition that
pseudo-shatters `1` point while having bounded pseudo-dimension via
`HasPseudoDimLe.of_boxPiecewiseConstant`. -/
theorem exists_nontrivial_piecewisePseudoDim_witness :
    Nontrivial ℝ ∧
    (let S : Set (Fin 1 → ℝ) := {θ | θ 0 ∈ Set.Icc (0 : ℝ) 1}
     let Φ : (Fin 1 → ℝ) → ℝ → ℝ := fun θ x ↦ if x < θ 0 then 0 else 1
     IsBoxPiecewiseConstant (Φ '' S) S Φ 2 ∧
     PseudoShatters (Φ '' S) ![1 / 2] ![1 / 2] ∧
     HasPseudoDimLe (Φ '' S) (Nat.floor (4 * (1 : ℝ) * Real.log (36 * (1 : ℝ) * (2 : ℝ))))) := by
  refine ⟨inferInstance, ?_⟩
  dsimp only
  let S : Set (Fin 1 → ℝ) := {θ | θ 0 ∈ Set.Icc (0 : ℝ) 1}
  let Φ : (Fin 1 → ℝ) → ℝ → ℝ := fun θ x ↦ if x < θ 0 then 0 else 1
  have hbox : IsBoxPiecewiseConstant (Φ '' S) S Φ 2 := by
    refine ⟨rfl, fun x ↦ ⟨fun t _ ↦ if t = 0 then Set.Ioi x else Set.Iic x,
      fun t ↦ if t = 0 then 0 else 1, fun t _ ↦ by
        fin_cases t
        · exact convex_Ioi x
        · exact convex_Iic x,
      fun θ _ ↦ ?_, fun t θ ⟨_, hθ⟩ ↦ ?_⟩⟩
    · rcases lt_or_ge x (θ 0) with hlt | hle
      · exact Set.mem_iUnion.mpr ⟨0, fun r _ ↦ by fin_cases r; exact hlt⟩
      · exact Set.mem_iUnion.mpr ⟨1, fun r _ ↦ by fin_cases r; exact hle⟩
    · fin_cases t
      · have hlt : x < θ 0 := hθ 0 (Set.mem_univ 0)
        simp [Φ, hlt]
      · have hle : θ 0 ≤ x := hθ 0 (Set.mem_univ 0)
        simp [Φ, not_lt.mpr hle]
  have hshat : PseudoShatters (Φ '' S) ![1 / 2] ![1 / 2] := by
    intro γ
    cases hγ : γ 0
    · refine ⟨Φ (fun _ ↦ 1), ⟨fun _ ↦ 1, by norm_num [S], rfl⟩, fun i ↦ ?_⟩
      fin_cases i
      norm_num [Φ, hγ]
    · refine ⟨Φ (fun _ ↦ 0), ⟨fun _ ↦ 0, by norm_num [S], rfl⟩, fun i ↦ ?_⟩
      fin_cases i
      norm_num [Φ, hγ]
  refine ⟨hbox, hshat, ?_⟩
  have hpd := HasPseudoDimLe.of_boxPiecewiseConstant (by decide) (by decide) hbox
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hpd

end UniformDeviationAndSampleComplexity

end ProbabilityTheory

end
