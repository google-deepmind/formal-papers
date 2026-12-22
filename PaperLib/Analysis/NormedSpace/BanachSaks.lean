module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convex.Uniform.Modulus
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# The Banach--Saks Property in Normed Spaces

This module defines the Banach--Saks property, the weak Banach--Saks property, and their uniform
counterparts for real seminormed spaces, establishes their structural implications and reflexive
equivalence, and proves the classical Banach--Saks theorems for Hilbert spaces, Banach spaces
with uniformly convex duals (Okada's theorem), uniformly convex Banach spaces (Kakutani's
theorem), and Lebesgue spaces `Lᵖ(μ)` for `1 < p < ∞`.

A real seminormed space `E` has the *Banach--Saks property* (`NormedSpace.HasBanachSaksProperty E`)
if every norm-bounded sequence in `E` admits a subsequence whose Cesàro means converge in norm.
It has the *weak Banach--Saks property* (`NormedSpace.HasWeakBanachSaksProperty E`) if every
weakly convergent sequence admits a subsequence whose Cesàro means converge in norm to the weak
limit. Requiring the Cesàro convergence to hold uniformly over all further subsequences yields the
*uniform Banach--Saks* (`NormedSpace.HasUniformBanachSaksProperty E`) and *uniform weak
Banach--Saks* (`NormedSpace.HasUniformWeakBanachSaksProperty E`) properties.

## Main declarations

* `NormedSpace.HasBanachSaksProperty`, `NormedSpace.HasWeakBanachSaksProperty`,
  `NormedSpace.HasUniformBanachSaksProperty`, `NormedSpace.HasUniformWeakBanachSaksProperty`:
  the four Banach--Saks properties on real seminormed spaces.
* `NormedSpace.hasUniformBanachSaksProperty_iff_forall_strictMono`,
  `NormedSpace.hasUniformWeakBanachSaksProperty_iff_forall_strictMono`: uniform `ε`--`N`
  characterizations over all strictly monotone reindexings.
* `NormedSpace.HasBanachSaksProperty.hasWeakBanachSaksProperty`,
  `NormedSpace.HasUniformBanachSaksProperty.hasBanachSaksProperty`,
  `NormedSpace.HasUniformBanachSaksProperty.hasUniformWeakBanachSaksProperty`,
  `NormedSpace.HasUniformWeakBanachSaksProperty.hasWeakBanachSaksProperty`,
  `NormedSpace.hasBanachSaksProperty_iff_hasWeakBanachSaksProperty`: implications among the
  Banach--Saks properties and equivalence in reflexive Banach spaces via Eberlein--Šmulian.
* `InnerProductSpace.hasUniformBanachSaksProperty`: every real Hilbert space has the uniform
  Banach--Saks property.
* `NormedSpace.dualityMap_uniformContinuousOn_closedBall`,
  `NormedSpace.hasBanachSaksProperty_of_uniformConvexSpace_strongDual`: uniform continuity of the
  normalized duality map on bounded balls when `StrongDual ℝ E` is uniformly convex, and Okada's
  Banach--Saks theorem.
* `NormedSpace.hasBanachSaksProperty_of_uniformConvexSpace`: Kakutani's theorem that every
  uniformly convex Banach space has the Banach--Saks property.
* `MeasureTheory.Lp.hasBanachSaksProperty`: `MeasureTheory.Lp ℝ p μ` has the Banach--Saks
  property for `1 < p < ∞`.

## References

* Guy Foghem, *Banach-Saks Theorem for $L^1$ revisited*, arXiv:2311.07319 (2023) (source
  licensed under CC BY 4.0).
-/

public section

universe u

open Filter Set Topology
open scoped BigOperators InnerProductSpace

private theorem tendsto_toWeakSpace_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {y : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (nhds (toWeakSpace ℝ E y)))
    (f : StrongDual ℝ E) :
    Tendsto (fun n ↦ f (x n)) atTop (nhds (f y)) :=
  ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) f).tendsto _).comp hx

namespace NormedSpace

/-! ### Definitions of the Banach--Saks properties -/

section Defs

/-- A real seminormed space `E` has the *Banach--Saks property* if every norm-bounded sequence in
`E` has a subsequence whose Cesàro averages converge in norm. -/
@[expose] def HasBanachSaksProperty (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] : Prop :=
  ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
    ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
      Filter.Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k))
        Filter.atTop (nhds y)

/-- Unfolding lemma for `NormedSpace.HasBanachSaksProperty`. -/
theorem hasBanachSaksProperty_def (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] :
    HasBanachSaksProperty E =
      ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
        ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
          Filter.Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k))
            Filter.atTop (nhds y) :=
  rfl

/-- Characterization of `NormedSpace.HasBanachSaksProperty`. -/
@[simp] theorem hasBanachSaksProperty_iff (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] :
    HasBanachSaksProperty E ↔
      ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
        ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
          Filter.Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k))
            Filter.atTop (nhds y) :=
  Iff.rfl

/-- A real normed space `E` has the *weak Banach--Saks property* if every weakly convergent
sequence in `E` has a subsequence whose Cesàro averages converge in norm to the weak limit. -/
@[expose] def HasWeakBanachSaksProperty
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (x : ℕ → E) (y : E),
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop (nhds (toWeakSpace ℝ E y)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k))
        Filter.atTop (nhds y)

/-- Unfolding lemma for `NormedSpace.HasWeakBanachSaksProperty`. -/
theorem hasWeakBanachSaksProperty_def (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasWeakBanachSaksProperty E =
      ∀ (x : ℕ → E) (y : E),
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop
          (nhds (toWeakSpace ℝ E y)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k))
            Filter.atTop (nhds y) :=
  rfl

/-- Characterization of `NormedSpace.HasWeakBanachSaksProperty`. -/
@[simp] theorem hasWeakBanachSaksProperty_iff
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasWeakBanachSaksProperty E ↔
      ∀ (x : ℕ → E) (y : E),
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop
          (nhds (toWeakSpace ℝ E y)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k))
            Filter.atTop (nhds y) :=
  Iff.rfl

/-- A real seminormed space `E` has the *uniform Banach--Saks property* if every norm-bounded
sequence has a subsequence whose Cesàro averages converge in norm uniformly over all further
subsequences. -/
@[expose] def HasUniformBanachSaksProperty
    (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] : Prop :=
  ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
    ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
      Filter.Tendsto
        (fun (n : ℕ) ↦ sSup { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ |
          (θ : ℕ → ℕ) (_ : StrictMono θ) })
        Filter.atTop (nhds 0)

/-- Unfolding lemma for `NormedSpace.HasUniformBanachSaksProperty`. -/
theorem hasUniformBanachSaksProperty_def
    (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] :
    HasUniformBanachSaksProperty E =
      ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
        ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
          Filter.Tendsto
            (fun (n : ℕ) ↦ sSup { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ |
              (θ : ℕ → ℕ) (_ : StrictMono θ) })
            Filter.atTop (nhds 0) :=
  rfl

/-- Characterization of `NormedSpace.HasUniformBanachSaksProperty`. -/
@[simp] theorem hasUniformBanachSaksProperty_iff
    (E : Type u) [SeminormedAddCommGroup E] [Module ℝ E] :
    HasUniformBanachSaksProperty E ↔
      ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
        ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
          Filter.Tendsto
            (fun (n : ℕ) ↦ sSup { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ |
              (θ : ℕ → ℕ) (_ : StrictMono θ) })
            Filter.atTop (nhds 0) :=
  Iff.rfl

/-- A real normed space `E` has the *uniform weak Banach--Saks property* if every weakly
convergent sequence has a subsequence whose Cesàro averages converge in norm to the weak limit
uniformly over all further subsequences. -/
@[expose] def HasUniformWeakBanachSaksProperty
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (x : ℕ → E) (y : E),
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop (nhds (toWeakSpace ℝ E y)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto
        (fun (n : ℕ) ↦ sSup { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ |
          (θ : ℕ → ℕ) (_ : StrictMono θ) })
        Filter.atTop (nhds 0)

/-- Unfolding lemma for `NormedSpace.HasUniformWeakBanachSaksProperty`. -/
theorem hasUniformWeakBanachSaksProperty_def
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasUniformWeakBanachSaksProperty E =
      ∀ (x : ℕ → E) (y : E),
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop
          (nhds (toWeakSpace ℝ E y)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto
            (fun (n : ℕ) ↦ sSup { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ |
              (θ : ℕ → ℕ) (_ : StrictMono θ) })
            Filter.atTop (nhds 0) :=
  rfl

/-- Characterization of `NormedSpace.HasUniformWeakBanachSaksProperty`. -/
@[simp] theorem hasUniformWeakBanachSaksProperty_iff
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasUniformWeakBanachSaksProperty E ↔
      ∀ (x : ℕ → E) (y : E),
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop
          (nhds (toWeakSpace ℝ E y)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto
            (fun (n : ℕ) ↦ sSup { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ |
              (θ : ℕ → ℕ) (_ : StrictMono θ) })
            Filter.atTop (nhds 0) :=
  Iff.rfl

end Defs

/-! ### Implications and equivalences among the Banach--Saks properties -/

section Implications

private theorem tendsto_cesaro_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ha (ε / 2) (half_pos hε)
  set C : ℝ := ∑ k ∈ Finset.range N₀, |a k|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨Nat.max N₀ (Nat.max N₁ 1), fun (n : ℕ) hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hn₁ : N₁ ≤ n := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, Nat.abs_cast]
  have hsub : ((n - N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n N₀
  have hsum : |∑ k ∈ Finset.range n, a k| ≤ C + (n : ℝ) * (ε / 2) := by
    calc |∑ k ∈ Finset.range n, a k|
        ≤ ∑ k ∈ Finset.range n, |a k| := Finset.abs_sum_le_sum_abs _ _
      _ = C + ∑ k ∈ Finset.Ico N₀ n, |a k| := by rw [← Finset.sum_range_add_sum_Ico _ hn₀]
      _ ≤ C + ∑ _k ∈ Finset.Ico N₀ n, (ε / 2) := by
          gcongr with k hk
          have hk' := hN₀ k (Finset.mem_Ico.mp hk).1
          rw [Real.dist_eq, sub_zero] at hk'; exact hk'.le
      _ = C + ((n - N₀ : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ ≤ C + (n : ℝ) * (ε / 2) := by gcongr
  have hCN : C / (n : ℝ) < ε / 2 := by
    have h1 : 2 * C / ε < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hn₁)
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_iff₀ hn_pos]; linarith
  calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, a k|
      ≤ (n : ℝ)⁻¹ * (C + (n : ℝ) * (ε / 2)) := by gcongr
    _ = C / (n : ℝ) + ε / 2 := by field_simp [hn_pos.ne']
    _ < ε := by linarith

private theorem eq_of_tendsto_toWeakSpace_of_tendsto_cesaro
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {y y₀ : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (nhds (toWeakSpace ℝ E y)))
    (hy₀ : Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k)) atTop (nhds y₀)) :
    y₀ = y := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro f
  have h1 : Tendsto (fun (n : ℕ) ↦ f ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k)))
      atTop (nhds (f y₀)) :=
    (f.continuous.tendsto _).comp hy₀
  have h2 : Tendsto (fun k ↦ f (x (φ k)) - f y) atTop (nhds 0) := by
    simpa [sub_self] using
      ((tendsto_toWeakSpace_apply hx f).comp hφ.tendsto_atTop).sub_const (f y)
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (f (x (φ k)) - f y) + f y)
      atTop (nhds (f y)) := by
    simpa using (tendsto_cesaro_zero h2).add_const (f y)
  have h_eq : (fun (n : ℕ) ↦ f ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k))) =ᶠ[atTop]
      (fun (n : ℕ) ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (f (x (φ k)) - f y) + f y) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [map_smul, map_sum, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp [hn_ne]; ring
  exact tendsto_nhds_unique h1 (h3.congr' h_eq.symm)

private theorem tendsto_toWeakSpace_sub_zero
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {y : E}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (nhds (toWeakSpace ℝ E y))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n - y)) atTop (nhds (toWeakSpace ℝ E 0)) := by
  have hsub : Tendsto (fun n ↦ toWeakSpace ℝ E (x n) - toWeakSpace ℝ E y) atTop
      (nhds (toWeakSpace ℝ E y - toWeakSpace ℝ E y)) := hx.sub tendsto_const_nhds
  simpa [map_sub, sub_self] using hsub

private theorem tendsto_sSup_strictMono_iff
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} (hz : Bornology.IsBounded (Set.range z)) (y : E) :
    Tendsto
      (fun (n : ℕ) ↦ sSup { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, z (θ k)) - y‖ |
        (θ : ℕ → ℕ) (_ : StrictMono θ) })
      atTop (nhds 0) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : ℕ → ℕ, StrictMono θ →
      ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, z (θ k)) - y‖ < ε := by
  obtain ⟨R, hR⟩ := hz.exists_norm_le
  have hR0 : 0 ≤ R := le_trans (norm_nonneg (z 0)) (hR (z 0) ⟨0, rfl⟩)
  let S (n : ℕ) : Set ℝ :=
    { ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, z (θ k)) - y‖ | (θ : ℕ → ℕ) (_ : StrictMono θ) }
  have hSne (n : ℕ) : (S n).Nonempty := ⟨_, ⟨id, strictMono_id, rfl⟩⟩
  have hSbdd (n : ℕ) : BddAbove (S n) := by
    refine ⟨R + ‖y‖, ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    calc ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, z (θ k)) - y‖
        ≤ ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, z (θ k))‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖z (θ k)‖ + ‖y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
          gcongr
          exact norm_sum_le _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, R + ‖y‖ := by
          gcongr with k _
          exact hR (z (θ k)) ⟨θ k, rfl⟩
      _ ≤ R + ‖y‖ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          by_cases hn : n = 0
          · subst hn; simp [hR0]
          · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
            have : (n : ℝ)⁻¹ * ((n : ℝ) * R) = R := by field_simp [hn_ne]
            linarith
  have hSnonneg (n : ℕ) : 0 ≤ sSup (S n) :=
    Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact norm_nonneg _)
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨(N : ℕ), fun (n : ℕ) hn θ hθ ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hSnonneg n)] at h1
    exact lt_of_le_of_lt (le_csSup (hSbdd n) ⟨θ, hθ, rfl⟩) h1
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨(N : ℕ), fun (n : ℕ) hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hSnonneg n)]
    have hle : sSup (S n) ≤ ε / 2 := by
      apply csSup_le (hSne n)
      rintro _ ⟨θ, hθ, rfl⟩
      exact (hN n hn θ hθ).le
    linarith

/-- Uniform `ε`--`N` characterization of `NormedSpace.HasUniformBanachSaksProperty`. -/
theorem hasUniformBanachSaksProperty_iff_forall_strictMono
    (E : Type u) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasUniformBanachSaksProperty E ↔
      ∀ x : ℕ → E, Bornology.IsBounded (Set.range x) →
        ∃ (φ : ℕ → ℕ) (y : E), StrictMono φ ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : ℕ → ℕ, StrictMono θ →
            ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ < ε := by
  constructor
  · intro hE x hx
    obtain ⟨φ, y, hφ, hlim⟩ := hE x hx
    have hbdd : Bornology.IsBounded (Set.range (x ∘ φ)) :=
      hx.subset (Set.range_comp_subset_range φ x)
    exact ⟨φ, y, hφ, (tendsto_sSup_strictMono_iff hbdd y).mp hlim⟩
  · intro hE x hx
    obtain ⟨φ, y, hφ, hlim⟩ := hE x hx
    have hbdd : Bornology.IsBounded (Set.range (x ∘ φ)) :=
      hx.subset (Set.range_comp_subset_range φ x)
    exact ⟨φ, y, hφ, (tendsto_sSup_strictMono_iff hbdd y).mpr hlim⟩

/-- Uniform `ε`--`N` characterization of `NormedSpace.HasUniformWeakBanachSaksProperty`. -/
theorem hasUniformWeakBanachSaksProperty_iff_forall_strictMono
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasUniformWeakBanachSaksProperty E ↔
      ∀ (x : ℕ → E) (y : E),
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) Filter.atTop
          (nhds (toWeakSpace ℝ E y)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : ℕ → ℕ, StrictMono θ →
            ‖(n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ (θ k))) - y‖ < ε := by
  constructor
  · intro hE x y hx
    obtain ⟨φ, hφ, hlim⟩ := hE x y hx
    have hbdd : Bornology.IsBounded (Set.range (x ∘ φ)) :=
      hx.isBounded_range_of_toWeakSpace.subset (Set.range_comp_subset_range φ x)
    exact ⟨φ, hφ, (tendsto_sSup_strictMono_iff hbdd y).mp hlim⟩
  · intro hE x y hx
    obtain ⟨φ, hφ, hlim⟩ := hE x y hx
    have hbdd : Bornology.IsBounded (Set.range (x ∘ φ)) :=
      hx.isBounded_range_of_toWeakSpace.subset (Set.range_comp_subset_range φ x)
    exact ⟨φ, hφ, (tendsto_sSup_strictMono_iff hbdd y).mpr hlim⟩

/-- The Banach--Saks property implies the weak Banach--Saks property. -/
theorem HasBanachSaksProperty.hasWeakBanachSaksProperty
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasBanachSaksProperty E) :
    HasWeakBanachSaksProperty E := by
  intro x y hx
  obtain ⟨φ, y₀, hφ, hy₀⟩ := hE x hx.isBounded_range_of_toWeakSpace
  obtain rfl := eq_of_tendsto_toWeakSpace_of_tendsto_cesaro hφ hx hy₀
  exact ⟨φ, hφ, hy₀⟩

/-- The uniform Banach--Saks property implies the Banach--Saks property. -/
theorem HasUniformBanachSaksProperty.hasBanachSaksProperty
    {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasUniformBanachSaksProperty E) :
    HasBanachSaksProperty E := by
  intro x hx
  obtain ⟨φ, y, hφ, hlim⟩ := (hasUniformBanachSaksProperty_iff_forall_strictMono E).mp hE x hx
  refine ⟨φ, y, hφ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  exact ⟨(N : ℕ), fun (n : ℕ) hn ↦ by simpa [dist_eq_norm] using hN n hn id strictMono_id⟩

/-- The uniform Banach--Saks property implies the uniform weak Banach--Saks property. -/
theorem HasUniformBanachSaksProperty.hasUniformWeakBanachSaksProperty
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasUniformBanachSaksProperty E) :
    HasUniformWeakBanachSaksProperty E := by
  rw [hasUniformWeakBanachSaksProperty_iff_forall_strictMono]
  intro x y hx
  obtain ⟨φ, y₀, hφ, hlim⟩ :=
    (hasUniformBanachSaksProperty_iff_forall_strictMono E).mp hE x hx.isBounded_range_of_toWeakSpace
  have hy₀ : Tendsto (fun (n : ℕ) ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x (φ k)) atTop (nhds y₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨(N : ℕ), fun (n : ℕ) hn ↦ by simpa [dist_eq_norm] using hN n hn id strictMono_id⟩
  obtain rfl := eq_of_tendsto_toWeakSpace_of_tendsto_cesaro hφ hx hy₀
  exact ⟨φ, hφ, hlim⟩

/-- The uniform weak Banach--Saks property implies the weak Banach--Saks property. -/
theorem HasUniformWeakBanachSaksProperty.hasWeakBanachSaksProperty
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : HasUniformWeakBanachSaksProperty E) :
    HasWeakBanachSaksProperty E := by
  intro x y hx
  obtain ⟨φ, hφ, hlim⟩ := (hasUniformWeakBanachSaksProperty_iff_forall_strictMono E).mp hE x y hx
  refine ⟨φ, hφ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  exact ⟨(N : ℕ), fun (n : ℕ) hn ↦ by simpa [dist_eq_norm] using hN n hn id strictMono_id⟩

/-- In a reflexive Banach space, the Banach--Saks property and the weak Banach--Saks property
are equivalent. -/
theorem hasBanachSaksProperty_iff_hasWeakBanachSaksProperty
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Surjective (inclusionInDoubleDual ℝ E)) :
    HasBanachSaksProperty E ↔ HasWeakBanachSaksProperty E := by
  refine ⟨HasBanachSaksProperty.hasWeakBanachSaksProperty, fun hw x hx ↦ ?_⟩
  have hcomp : IsCompact (closure (toWeakSpace ℝ E '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hx
  obtain ⟨y, σ, hσ, hweak⟩ :=
    (TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp) x (fun n ↦ ⟨n, rfl⟩)
  obtain ⟨ψ, hψ, hlim⟩ := hw (x ∘ σ) y hweak
  exact ⟨σ ∘ ψ, y, hσ.comp hψ, hlim⟩

end Implications

end NormedSpace

/-! ### Uniform Banach--Saks property in Hilbert spaces -/

namespace InnerProductSpace

private theorem exists_strictMono_abs_real_inner_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : ℕ → H}
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (nhds (toWeakSpace ℝ H 0))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j : ℕ, i < j → |⟪z (φ i), z (φ j)⟫_ℝ| ≤ ((j : ℝ) + 1)⁻¹ := by
  have hstep (m : ℕ) (f : ℕ → ℕ) :
      ∃ k : ℕ, f m < k ∧ ∀ i ≤ m, |⟪z (f i), z k⟫_ℝ| ≤ ((m + 2 : ℕ) : ℝ)⁻¹ := by
    have hlim : Tendsto (fun k ↦ ∑ i ∈ Finset.range (m + 1), |⟪z (f i), z k⟫_ℝ|)
        atTop (nhds 0) := by
      induction m with
      | zero =>
        simpa [innerSL_apply_apply] using (tendsto_toWeakSpace_apply hz (innerSL ℝ (z (f 0)))).abs
      | succ r ih =>
        have hf0 : Tendsto (fun k ↦ ⟪z (f (r + 1)), z k⟫_ℝ) atTop (nhds 0) := by
          simpa [innerSL_apply_apply] using tendsto_toWeakSpace_apply hz (innerSL ℝ (z (f (r + 1))))
        simpa [Finset.sum_range_succ] using ih.add hf0.abs
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((m + 2 : ℕ) : ℝ)⁻¹ (by positivity)
    let k := Nat.max N (f m + 1)
    refine ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _), fun i hi ↦ ?_⟩
    have hk := hN k (Nat.le_max_left _ _)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hk
    calc |⟪z (f i), z k⟫_ℝ|
        ≤ ∑ j ∈ Finset.range (m + 1), |⟪z (f j), z k⟫_ℝ| :=
          Finset.single_le_sum (f := fun j ↦ |⟪z (f j), z k⟫_ℝ|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      _ ≤ ((m + 2 : ℕ) : ℝ)⁻¹ := hk.le
  choose next hnext_gt hnext_le using hstep
  let P (m : ℕ) := { f : ℕ → ℕ //
    (∀ i j, i < j → j ≤ m → f i < f j) ∧
    (∀ i j, i < j → j ≤ m → |⟪z (f i), z (f j)⟫_ℝ| ≤ ((j : ℝ) + 1)⁻¹) }
  let build : (m : ℕ) → P m := Nat.rec
    ⟨fun _ ↦ 0,
      fun _ _ hij hj ↦ absurd (lt_of_lt_of_le hij hj) (Nat.not_lt_zero _),
      fun _ _ hij hj ↦ absurd (lt_of_lt_of_le hij hj) (Nat.not_lt_zero _)⟩
    fun m prev ↦
      ⟨fun j ↦ if j ≤ m then prev.val j else next m prev.val,
        by
          intro i j hij hj
          dsimp only
          have hi : i ≤ m := by omega
          rw [ite_eq_left hi]
          by_cases hjm : j ≤ m
          · rw [ite_eq_left hjm]; exact prev.property.1 i j hij hjm
          · rw [ite_eq_right hjm]
            have hle : prev.val i ≤ prev.val m := by
              rcases eq_or_lt_of_le hi with rfl | hilt
              · exact le_rfl
              · exact (prev.property.1 i m hilt le_rfl).le
            exact lt_of_le_of_lt hle (hnext_gt m prev.val),
        by
          intro i j hij hj
          dsimp only
          have hi : i ≤ m := by omega
          rw [ite_eq_left hi]
          by_cases hjm : j ≤ m
          · rw [ite_eq_left hjm]; exact prev.property.2 i j hij hjm
          · rw [ite_eq_right hjm]
            have hjm_eq : j = m + 1 := by omega
            subst hjm_eq
            convert hnext_le m prev.val i hi using 2
            push_cast; ring⟩
  have hcoh (m j : ℕ) (hj : j ≤ m) : (build (m + 1)).val j = (build m).val j := by
    change (if j ≤ m then (build m).val j else next m (build m).val) = (build m).val j
    rw [ite_eq_left hj]
  have hcoh_le {m n j : ℕ} (hmn : m ≤ n) (hj : j ≤ m) : (build n).val j = (build m).val j := by
    induction hmn with
    | refl => rfl
    | step h ih => exact (hcoh _ j (le_trans hj h)).trans ih
  refine ⟨fun n ↦ (build n).val n, ?_, ?_⟩
  · intro i j hij
    dsimp only
    rw [← hcoh_le hij.le le_rfl]
    exact (build j).property.1 i j hij le_rfl
  · intro i j hij
    dsimp only
    rw [← hcoh_le hij.le le_rfl]
    exact (build j).property.2 i j hij le_rfl

private theorem norm_sum_sq_le_of_abs_real_inner_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : ℕ → H} {M : ℝ} (hM : ∀ k, ‖w k‖ ≤ M)
    (hinner : ∀ i j : ℕ, i < j → |⟪w i, w j⟫_ℝ| ≤ ((j : ℝ) + 1)⁻¹) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, w k‖ ^ 2 ≤ (n : ℝ) * (M ^ 2 + 2) := by
  have hexp : ‖∑ k ∈ Finset.range n, w k‖ ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ⟪w i, w j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  rw [hexp]
  have hrow (i : ℕ) (hi : i ∈ Finset.range n) :
      ∑ j ∈ Finset.range n, ⟪w i, w j⟫_ℝ ≤
        M ^ 2 + ∑ j ∈ Finset.Ico (i + 1) n, ((j : ℝ) + 1)⁻¹ +
          ∑ j ∈ Finset.range i, ((i : ℝ) + 1)⁻¹ := by
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hsplit : ∑ j ∈ Finset.range n, ⟪w i, w j⟫_ℝ =
        (∑ j ∈ Finset.range i, ⟪w i, w j⟫_ℝ) + ⟪w i, w i⟫_ℝ +
          ∑ j ∈ Finset.Ico (i + 1) n, ⟪w i, w j⟫_ℝ := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi_lt), Finset.sum_range_succ]
    rw [hsplit]
    have hdiag : ⟪w i, w i⟫_ℝ ≤ M ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM i) 2
    have hlow : ∑ j ∈ Finset.range i, ⟪w i, w j⟫_ℝ ≤
        ∑ _j ∈ Finset.range i, ((i : ℝ) + 1)⁻¹ := by
      gcongr with j hj
      rw [real_inner_comm]
      exact le_trans (le_abs_self _) (hinner j i (Finset.mem_range.mp hj))
    have hhigh : ∑ j ∈ Finset.Ico (i + 1) n, ⟪w i, w j⟫_ℝ ≤
        ∑ j ∈ Finset.Ico (i + 1) n, ((j : ℝ) + 1)⁻¹ := by
      gcongr with j hj
      exact le_trans (le_abs_self _) (hinner i j (Nat.lt_of_succ_le (Finset.mem_Ico.mp hj).1))
    linarith
  calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ⟪w i, w j⟫_ℝ
      ≤ ∑ i ∈ Finset.range n, (M ^ 2 + ∑ j ∈ Finset.Ico (i + 1) n, ((j : ℝ) + 1)⁻¹ +
          ∑ _j ∈ Finset.range i, ((i : ℝ) + 1)⁻¹) :=
        Finset.sum_le_sum hrow
    _ = (∑ _i ∈ Finset.range n, M ^ 2) +
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, ((j : ℝ) + 1)⁻¹) +
          ∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range i, ((i : ℝ) + 1)⁻¹ := by
        simp [Finset.sum_add_distrib, add_assoc]
    _ ≤ (n : ℝ) * M ^ 2 + (n : ℝ) + (n : ℝ) := by
        have h1 : ∑ _i ∈ Finset.range n, M ^ 2 = (n : ℝ) * M ^ 2 := by simp
        have h2 : ∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range i, ((i : ℝ) + 1)⁻¹ ≤ (n : ℝ) := by
          calc ∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range i, ((i : ℝ) + 1)⁻¹
              = ∑ i ∈ Finset.range n, (i : ℝ) * ((i : ℝ) + 1)⁻¹ := by simp
            _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
                gcongr with i _
                rw [mul_inv_le_iff₀ (by positivity)]
                linarith
            _ = (n : ℝ) := by simp
        have h3 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, ((j : ℝ) + 1)⁻¹ ≤
            (n : ℝ) := by
          have hswap :
              ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, ((j : ℝ) + 1)⁻¹ =
                ∑ j ∈ Finset.range n, ∑ _i ∈ Finset.range j, ((j : ℝ) + 1)⁻¹ := by
            have hico (i : ℕ) :
                ∑ j ∈ Finset.Ico (i + 1) n, ((j : ℝ) + 1)⁻¹ =
                  ∑ j ∈ Finset.range n, if i < j then ((j : ℝ) + 1)⁻¹ else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext j; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
            simp_rw [hico]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j < n := Finset.mem_range.mp hj
            rw [← Finset.sum_filter]
            have hfilt : Finset.filter (fun i ↦ i < j) (Finset.range n) = Finset.range j := by
              ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hswap]
          exact h2
        linarith
    _ = (n : ℝ) * (M ^ 2 + 2) := by ring

/-- **Hilbert-space Uniform Banach--Saks theorem**: every real Hilbert space has the uniform
Banach--Saks property. -/
theorem hasUniformBanachSaksProperty
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    NormedSpace.HasUniformBanachSaksProperty H := by
  rw [NormedSpace.hasUniformBanachSaksProperty_iff_forall_strictMono]
  intro x hx
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hx
  obtain ⟨y, σ, hσ, hweak⟩ :=
    (TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp) x (fun n ↦ ⟨n, rfl⟩)
  let z : ℕ → H := fun n ↦ x (σ n) - y
  have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (nhds (toWeakSpace ℝ H 0)) := by
    have hsub : Tendsto (fun n ↦ toWeakSpace ℝ H (x (σ n)) - toWeakSpace ℝ H y) atTop
        (nhds (toWeakSpace ℝ H y - toWeakSpace ℝ H y)) := hweak.sub tendsto_const_nhds
    simpa [z, map_sub, sub_self] using hsub
  obtain ⟨M₀, hM₀⟩ := hx.exists_norm_le
  set M : ℝ := max (M₀ + ‖y‖) 1
  have hz_norm (n : ℕ) : ‖z n‖ ≤ M := by
    calc ‖x (σ n) - y‖ ≤ ‖x (σ n)‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ M₀ + ‖y‖ := add_le_add_left (hM₀ _ ⟨σ n, rfl⟩) _
      _ ≤ M := le_max_left _ _
  obtain ⟨ψ, hψ, hinner⟩ := exists_strictMono_abs_real_inner_le hz_weak
  refine ⟨σ ∘ ψ, y, hσ.comp hψ, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M ^ 2 + 2) / ε ^ 2)
  refine ⟨Nat.max N₀ 1, fun n hn θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (Nat.le_max_right _ _) hn
    exact_mod_cast this
  have havg : (n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x ((σ ∘ ψ) (θ k))) - y =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, z (ψ (θ k)) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    simp only [z, Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, smul_sub]
    have : (n : ℝ)⁻¹ • (n • y) = y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    rw [this]
  rw [havg, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hinner_θ (i j : ℕ) (hij : i < j) :
      |⟪z (ψ (θ i)), z (ψ (θ j))⟫_ℝ| ≤ ((j : ℝ) + 1)⁻¹ := by
    refine le_trans (hinner (θ i) (θ j) (hθ hij)) ?_
    have hj : (j : ℝ) ≤ θ j := by exact_mod_cast hθ.id_le j
    exact inv_anti₀ (by positivity) (by linarith)
  have hsq := norm_sum_sq_le_of_abs_real_inner_le (fun k ↦ hz_norm _) hinner_θ n
  have hlt : ((n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, z (ψ (θ k))‖) ^ 2 < ε ^ 2 := by
    calc ((n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, z (ψ (θ k))‖) ^ 2
        = ((n : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ Finset.range n, z (ψ (θ k))‖ ^ 2 := by ring
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (M ^ 2 + 2)) := by gcongr
      _ = (M ^ 2 + 2) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ < ε ^ 2 := by
          have h1 : (M ^ 2 + 2) / ε ^ 2 < (n : ℝ) :=
            lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (Nat.le_max_left _ _) hn)
          rw [div_lt_iff₀ (sq_pos_of_pos hε)] at h1; rw [div_lt_iff₀ hn_pos]; nlinarith
  nlinarith [norm_nonneg ((n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, z (ψ (θ k))‖)]

end InnerProductSpace

/-! ### Uniform continuity of the duality map and Okada's theorem -/

namespace NormedSpace

private theorem dualityMap_norm_add_ge_of_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2 - ‖x - y‖ ≤ ‖dualityMap ℝ x + dualityMap ℝ y‖ := by
  have hJ_norm : ‖dualityMap ℝ y‖ = 1 := by rw [norm_dualityMap, hy]
  have h1 : (dualityMap ℝ x + dualityMap ℝ y) x ≤ ‖dualityMap ℝ x + dualityMap ℝ y‖ :=
    le_trans (Real.le_norm_self _)
      (by simpa [hx] using ContinuousLinearMap.le_opNorm (dualityMap ℝ x + dualityMap ℝ y) x)
  have h2 : (dualityMap ℝ x + dualityMap ℝ y) x = 2 + dualityMap ℝ y (x - y) := by
    calc (dualityMap ℝ x + dualityMap ℝ y) x
        = 1 + dualityMap ℝ y (y + (x - y)) := by simp [dualityMap_apply_self, hx]
      _ = 2 + dualityMap ℝ y (x - y) := by
          rw [map_add, dualityMap_apply_self, hy]; simp; ring
  have h3 : -‖x - y‖ ≤ dualityMap ℝ y (x - y) := by
    have h4 : |dualityMap ℝ y (x - y)| ≤ ‖x - y‖ := by
      rw [← Real.norm_eq_abs]
      simpa [hJ_norm] using ContinuousLinearMap.le_opNorm (dualityMap ℝ y) (x - y)
    exact (abs_le.mp h4).1
  linarith

private theorem dualityMap_uniformContinuousOn_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
    [UniformConvexSpace (StrongDual ℝ E)] :
    UniformContinuousOn (dualityMap ℝ : E → StrongDual ℝ E) (Metric.sphere 0 1) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_forall_sphere_dist_add_le_two_sub (E := StrongDual ℝ E) hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm] at hx hy; rw [dist_eq_norm] at hxy ⊢
  have hlow : 2 - δ < ‖dualityMap ℝ x + dualityMap ℝ y‖ := by
    linarith [dualityMap_norm_add_ge_of_sphere hx hy]
  by_contra hge; push Not at hge
  have hJx : ‖dualityMap ℝ x‖ = 1 := by rw [norm_dualityMap, hx]
  have hJy : ‖dualityMap ℝ y‖ = 1 := by rw [norm_dualityMap, hy]
  linarith [huc hJx hJy hge]

attribute [local instance] isSmoothNorm_of_strictConvexSpace_strongDual in
/-- When `StrongDual ℝ E` is uniformly convex, the normalized duality map
`NormedSpace.dualityMap ℝ : E → StrongDual ℝ E` is uniformly continuous on every closed ball
`Metric.closedBall 0 r`. -/
theorem dualityMap_uniformContinuousOn_closedBall
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace (StrongDual ℝ E)]
    {r : ℝ} (hr : 0 ≤ r) :
    UniformContinuousOn (dualityMap ℝ : E → StrongDual ℝ E) (Metric.closedBall 0 r) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  set ρ : ℝ := ε / 4
  have hρ_eq : ρ = ε / 4 := rfl
  have hρ : 0 < ρ := by positivity
  obtain ⟨δ₁, hδ₁, hsphere⟩ := Metric.uniformContinuousOn_iff.mp
    (dualityMap_uniformContinuousOn_sphere (E := E)) (ε / (2 * (r + 1))) (by positivity)
  refine ⟨min ρ (ρ * δ₁ / 2), lt_min hρ (by positivity), fun x hx y hy hxy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm] at hxy ⊢
  by_cases hsmall : ‖x‖ < ρ ∨ ‖y‖ < ρ
  · have hlt : ‖x - y‖ < ρ := lt_of_lt_of_le hxy (min_le_left _ _)
    have hsum : ‖x‖ + ‖y‖ < ε := by
      rcases hsmall with hxρ | hyρ
      · have hy' : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          simpa [sub_sub_cancel] using norm_sub_le x (x - y)
        linarith
      · have hx' : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
          simpa [sub_add_cancel, add_comm] using norm_add_le (x - y) y
        linarith
    calc ‖dualityMap ℝ x - dualityMap ℝ y‖
        ≤ ‖dualityMap ℝ x‖ + ‖dualityMap ℝ y‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖y‖ := by rw [norm_dualityMap, norm_dualityMap]
      _ < ε := hsum
  · push Not at hsmall
    obtain ⟨hxρ, hyρ⟩ := hsmall
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hρ hxρ
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hρ hyρ
    let x' : E := ‖x‖⁻¹ • x
    let y' : E := ‖y‖⁻¹ • y
    have hx'_norm : ‖x'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    have hy'_norm : ‖y'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    have hx'y'_dist : ‖x' - y'‖ < δ₁ := by
      have hdecomp : x' - y' = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
        simp only [x', y', smul_sub, sub_smul]; abel
      have hdiff : |‖x‖⁻¹ - ‖y‖⁻¹| ≤ ‖x - y‖ / (ρ * ‖y‖) := by
        have hsub : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
          field_simp [hx_pos.ne', hy_pos.ne']
        rw [hsub, abs_div, abs_of_pos (mul_pos hx_pos hy_pos)]
        calc |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖)
            ≤ ‖y - x‖ / (‖x‖ * ‖y‖) := by gcongr; exact abs_norm_sub_norm_le y x
          _ = ‖x - y‖ / (‖x‖ * ‖y‖) := by rw [norm_sub_rev]
          _ ≤ ‖x - y‖ / (ρ * ‖y‖) := by gcongr
      calc ‖x' - y'‖
          ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := by rw [hdecomp]; exact norm_add_le _ _
        _ = ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos]
        _ ≤ ρ⁻¹ * ‖x - y‖ + (‖x - y‖ / (ρ * ‖y‖)) * ‖y‖ := by gcongr
        _ = 2 * ‖x - y‖ / ρ := by field_simp [hρ.ne', hy_pos.ne']; ring
        _ < δ₁ := by
            have hlt : ‖x - y‖ < ρ * δ₁ / 2 := lt_of_lt_of_le hxy (min_le_right _ _)
            rw [div_lt_iff₀ hρ]; linarith
    have hJ_sphere : ‖dualityMap ℝ x' - dualityMap ℝ y'‖ < ε / (2 * (r + 1)) := by
      simpa [dist_eq_norm] using hsphere x' (mem_sphere_zero_iff_norm.mpr hx'_norm)
        y' (mem_sphere_zero_iff_norm.mpr hy'_norm) (by rwa [dist_eq_norm])
    have hJx : dualityMap ℝ x = ‖x‖ • dualityMap ℝ x' := by
      conv_lhs => rw [← smul_inv_smul₀ hx_pos.ne' x]; rw [dualityMap_smul, star_trivial]
    have hJy : dualityMap ℝ y = ‖y‖ • dualityMap ℝ y' := by
      conv_lhs => rw [← smul_inv_smul₀ hy_pos.ne' y]; rw [dualityMap_smul, star_trivial]
    have hJ_decomp : dualityMap ℝ x - dualityMap ℝ y =
        ‖x‖ • (dualityMap ℝ x' - dualityMap ℝ y') + (‖x‖ - ‖y‖) • dualityMap ℝ y' := by
      rw [hJx, hJy, smul_sub, sub_smul]; abel
    have h1 : r * (ε / (2 * (r + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    have h2 : ‖x - y‖ < ε / 4 := lt_of_lt_of_le hxy (min_le_left _ _)
    calc ‖dualityMap ℝ x - dualityMap ℝ y‖
        ≤ ‖‖x‖ • (dualityMap ℝ x' - dualityMap ℝ y')‖ +
            ‖(‖x‖ - ‖y‖) • dualityMap ℝ y'‖ := by rw [hJ_decomp]; exact norm_add_le _ _
      _ = ‖x‖ * ‖dualityMap ℝ x' - dualityMap ℝ y'‖ +
            |‖x‖ - ‖y‖| * ‖dualityMap ℝ y'‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos]
      _ ≤ r * (ε / (2 * (r + 1))) + ‖x - y‖ * 1 := by
          rw [norm_dualityMap, hy'_norm]; gcongr; exact abs_norm_sub_norm_le x y
      _ < ε := by linarith

private theorem norm_add_sq_le_dualityMap
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E] (u w : E) :
    ‖u + w‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * dualityMap ℝ u w +
      2 * ‖dualityMap ℝ (u + w) - dualityMap ℝ u‖ * ‖w‖ := by
  have h1 : ‖u + w‖ ^ 2 = dualityMap ℝ (u + w) (u + w) := by
    rw [dualityMap_apply_self]; simp
  have h2 : dualityMap ℝ (u + w) u ≤ ‖u + w‖ * ‖u‖ :=
    le_trans (Real.le_norm_self _)
      (by simpa [norm_dualityMap] using ContinuousLinearMap.le_opNorm (dualityMap ℝ (u + w)) u)
  have h3 : 2 * dualityMap ℝ (u + w) u ≤ ‖u + w‖ ^ 2 + ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u + w‖ - ‖u‖)]
  have h4 : ‖u + w‖ ^ 2 - ‖u‖ ^ 2 ≤ 2 * dualityMap ℝ (u + w) w := by
    have hadd : dualityMap ℝ (u + w) (u + w) =
        dualityMap ℝ (u + w) u + dualityMap ℝ (u + w) w := map_add _ _ _
    linarith
  have h5 : dualityMap ℝ (u + w) w - dualityMap ℝ u w ≤
      ‖dualityMap ℝ (u + w) - dualityMap ℝ u‖ * ‖w‖ :=
    le_trans (Real.le_norm_self _)
      (ContinuousLinearMap.le_opNorm (dualityMap ℝ (u + w) - dualityMap ℝ u) w)
  linarith

private theorem tendsto_weighted_cesaro_zero {η : ℕ → ℝ} (hη0 : ∀ m, 0 ≤ η m)
    (hη : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range n, (m : ℝ) * η m)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hη ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hη (ε / 2) (half_pos hε)
  set C : ℝ := ∑ m ∈ Finset.range N₀, (m : ℝ) * η m
  have hC : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (hη0 m)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.sqrt (2 * C / ε))
  refine ⟨Nat.max N₀ (Nat.max N₁ 1), fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hn₁ : N₁ ≤ n := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hn)
  have hnonneg : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range n, (m : ℝ) * η m :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (hη0 m))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsum : ∑ m ∈ Finset.range n, (m : ℝ) * η m ≤ C + (n : ℝ) ^ 2 * (ε / 2) := by
    calc ∑ m ∈ Finset.range n, (m : ℝ) * η m
        = C + ∑ m ∈ Finset.Ico N₀ n, (m : ℝ) * η m := by rw [← Finset.sum_range_add_sum_Ico _ hn₀]
      _ ≤ C + ∑ _m ∈ Finset.Ico N₀ n, (n : ℝ) * (ε / 2) := by
          gcongr with m hm
          · exact hη0 m
          · exact_mod_cast (Finset.mem_Ico.mp hm).2.le
          · have hm' := hN₀ m (Finset.mem_Ico.mp hm).1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη0 m)] at hm'; exact hm'.le
      _ = C + ((n - N₀ : ℕ) : ℝ) * ((n : ℝ) * (ε / 2)) := by simp [Nat.card_Ico]
      _ ≤ C + (n : ℝ) ^ 2 * (ε / 2) := by
          have hsub : ((n - N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n N₀
          have hmul : ((n - N₀ : ℕ) : ℝ) * ((n : ℝ) * (ε / 2)) ≤ (n : ℝ) * ((n : ℝ) * (ε / 2)) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
          linarith [show (n : ℝ) * ((n : ℝ) * (ε / 2)) = (n : ℝ) ^ 2 * (ε / 2) by ring]
  have hCn : C / (n : ℝ) ^ 2 < ε / 2 := by
    have hlt : Real.sqrt (2 * C / ε) < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hn₁)
    have hsq : 2 * C / ε < (n : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    rw [div_lt_iff₀ hε] at hsq; rw [div_lt_iff₀ (sq_pos_of_pos hn_pos)] at *; linarith
  calc ((n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range n, (m : ℝ) * η m
      ≤ ((n : ℝ) ^ 2)⁻¹ * (C + (n : ℝ) ^ 2 * (ε / 2)) := by gcongr
    _ = C / (n : ℝ) ^ 2 + ε / 2 := by field_simp [hn_pos.ne']
    _ < ε := by linarith

attribute [local instance] isSmoothNorm_of_strictConvexSpace_strongDual in
/-- **Okada's theorem**: every real Banach space whose continuous dual is uniformly convex has
the Banach--Saks property. -/
theorem hasBanachSaksProperty_of_uniformConvexSpace_strongDual
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace (StrongDual ℝ E)] :
    HasBanachSaksProperty E := by
  have hrefl : Function.Surjective (inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_strongDual
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ))
  rw [hasBanachSaksProperty_iff_hasWeakBanachSaksProperty E hrefl]
  intro x y hx
  let z : ℕ → E := fun n ↦ x n - y
  have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)) :=
    tendsto_toWeakSpace_sub_zero hx
  obtain ⟨M₀, hM₀⟩ := hx.isBounded_range_of_toWeakSpace.exists_norm_le
  set M : ℝ := max (M₀ + ‖y‖) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz_norm (n : ℕ) : ‖z n‖ ≤ M := by
    calc ‖x n - y‖ ≤ ‖x n‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ M₀ + ‖y‖ := add_le_add_left (hM₀ _ ⟨n, rfl⟩) _
      _ ≤ M := le_max_left _ _
  have hstep (k_prev : ℕ) (S_prev : E) :
      ∃ k : ℕ, k_prev < k ∧ |dualityMap ℝ S_prev (z k)| ≤ 1 := by
    have hlim : Tendsto (fun k ↦ dualityMap ℝ S_prev (z k)) atTop (nhds 0) := by
      simpa using tendsto_toWeakSpace_apply hz_weak (dualityMap ℝ S_prev)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine ⟨Nat.max N (k_prev + 1),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _), ?_⟩
    have hk := hN (Nat.max N (k_prev + 1)) (Nat.le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hk
    exact hk.le
  choose next hnext_gt hnext_le using hstep
  let state : ℕ → ℕ × E := Nat.rec (0, z 0) fun _ st ↦ (next st.1 st.2, st.2 + z (next st.1 st.2))
  let φ : ℕ → ℕ := fun m ↦ (state m).1
  have hφ : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ hnext_gt (state m).1 (state m).2
  let S : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, z (φ k)
  have hstate_snd (m : ℕ) : (state m).2 = S (m + 1) := by
    induction m with
    | zero => simp [state, S, φ]
    | succ m ih =>
      dsimp only [S] at ih ⊢
      rw [Finset.sum_range_succ, ← ih]
  have hJ_inner (m : ℕ) (hm : 1 ≤ m) : |dualityMap ℝ (S m) (z (φ m))| ≤ 1 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [← hstate_snd r]
    exact hnext_le (state r).1 (state r).2
  have hS_norm (n : ℕ) : ‖S n‖ ≤ (n : ℝ) * M := by
    calc ‖S n‖ ≤ ∑ k ∈ Finset.range n, ‖z (φ k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, M := Finset.sum_le_sum fun k _ ↦ hz_norm _
      _ = (n : ℝ) * M := by simp
  let η : ℕ → ℝ := fun m ↦
    if m = 0 then 0
    else ‖dualityMap ℝ ((m : ℝ)⁻¹ • S m + (m : ℝ)⁻¹ • z (φ m)) -
      dualityMap ℝ ((m : ℝ)⁻¹ • S m)‖
  have hη_nonneg (m : ℕ) : 0 ≤ η m := by dsimp only [η]; split_ifs <;> positivity
  have hunif_ball := Metric.uniformContinuousOn_iff.mp
    (dualityMap_uniformContinuousOn_closedBall (E := E) (r := 2 * M) (by positivity))
  have hη_tendsto : Tendsto η atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hunif_ball ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M / δ)
    refine ⟨Nat.max N₁ 1, fun (m : ℕ) hm ↦ ?_⟩
    have hm1 : 1 ≤ m := le_trans (Nat.le_max_right _ _) hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm_ne : m ≠ 0 := by omega
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nonneg m)]
    dsimp only [η]
    rw [ite_eq_right hm_ne]
    have hu_le : ‖(m : ℝ)⁻¹ • S m‖ ≤ M := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      calc (m : ℝ)⁻¹ * ‖S m‖ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * M) := by gcongr; exact hS_norm m
        _ = M := by field_simp [hm_pos.ne']
    have hu_mem : (m : ℝ)⁻¹ • S m ∈ Metric.closedBall (0 : E) (2 * M) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hv_mem : (m : ℝ)⁻¹ • S m + (m : ℝ)⁻¹ • z (φ m) ∈ Metric.closedBall (0 : E) (2 * M) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h2 : ‖(m : ℝ)⁻¹ • z (φ m)‖ ≤ M := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
        calc (m : ℝ)⁻¹ * ‖z (φ m)‖ ≤ 1 * M := by
              gcongr
              · exact inv_le_one_of_one_le₀ (by exact_mod_cast hm1)
              · exact hz_norm _
          _ = M := one_mul M
      linarith [norm_add_le ((m : ℝ)⁻¹ • S m) ((m : ℝ)⁻¹ • z (φ m))]
    have hdist : dist ((m : ℝ)⁻¹ • S m + (m : ℝ)⁻¹ • z (φ m)) ((m : ℝ)⁻¹ • S m) < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      have h1 : M / δ < (m : ℝ) :=
        lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (Nat.le_max_left _ _) hm)
      rw [div_lt_iff₀ hδ] at h1
      calc (m : ℝ)⁻¹ * ‖z (φ m)‖ ≤ (m : ℝ)⁻¹ * M := by gcongr; exact hz_norm _
        _ < δ := by rw [inv_mul_eq_div, div_lt_iff₀ hm_pos]; linarith
    simpa [dist_eq_norm] using hball _ hv_mem _ hu_mem hdist
  have hrec (m : ℕ) (hm : 1 ≤ m) :
      ‖S (m + 1)‖ ^ 2 - ‖S m‖ ^ 2 ≤ 2 + 2 * M * ((m : ℝ) * η m) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm_ne : m ≠ 0 := by omega
    dsimp only [S]
    rw [Finset.sum_range_succ]
    have hJ_scale : ‖dualityMap ℝ (S m + z (φ m)) - dualityMap ℝ (S m)‖ = (m : ℝ) * η m := by
      have h1 : dualityMap ℝ (S m + z (φ m)) =
          (m : ℝ) • dualityMap ℝ ((m : ℝ)⁻¹ • S m + (m : ℝ)⁻¹ • z (φ m)) := by
        conv_lhs =>
          rw [← smul_inv_smul₀ hm_pos.ne' (S m), ← smul_inv_smul₀ hm_pos.ne' (z (φ m)),
            ← smul_add]
        rw [dualityMap_smul, star_trivial]
      have h2 : dualityMap ℝ (S m) = (m : ℝ) • dualityMap ℝ ((m : ℝ)⁻¹ • S m) := by
        conv_lhs => rw [← smul_inv_smul₀ hm_pos.ne' (S m)]; rw [dualityMap_smul, star_trivial]
      rw [h1, h2, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
      dsimp only [η]; rw [ite_eq_right hm_ne]
    have hstep_sq := norm_add_sq_le_dualityMap (S m) (z (φ m))
    have hJ1 : dualityMap ℝ (S m) (z (φ m)) ≤ 1 := le_trans (le_abs_self _) (hJ_inner m hm)
    have hJ2 : ‖dualityMap ℝ (S m + z (φ m)) - dualityMap ℝ (S m)‖ * ‖z (φ m)‖ ≤
        M * ((m : ℝ) * η m) := by
      rw [hJ_scale]
      calc (m : ℝ) * η m * ‖z (φ m)‖ ≤ (m : ℝ) * η m * M := by gcongr; exact hz_norm _
        _ = M * ((m : ℝ) * η m) := by ring
    linarith
  have hS_sq (n : ℕ) (hn : 1 ≤ n) :
      ‖S n‖ ^ 2 ≤ M ^ 2 + 2 * (n : ℝ) + 2 * M * ∑ m ∈ Finset.range n, (m : ℝ) * η m := by
    induction n, hn using Nat.le_induction with
    | base =>
      have hS1 : S 1 = z (φ 0) := by simp [S]
      have h1 : ‖z (φ 0)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz_norm _) 2
      have h2 : 0 ≤ 2 * M * ∑ m ∈ Finset.range 1, (m : ℝ) * η m :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (hη_nonneg m))
      rw [hS1]; simp only [Nat.cast_one]; linarith
    | succ k hk ih =>
      have hstep := hrec k hk
      rw [Finset.sum_range_succ, Nat.cast_add_one]; linarith
  refine ⟨φ, hφ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_weighted_cesaro_zero hη_nonneg hη_tendsto)
    (ε ^ 2 / (4 * M)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((M ^ 2 + 2) / (ε ^ 2 / 2))
  refine ⟨Nat.max (Nat.max N₁ N₂) 1, fun (n : ℕ) hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have havg : (n : ℝ)⁻¹ • (∑ k ∈ Finset.range n, x (φ k)) - y = (n : ℝ)⁻¹ • S n := by
    simp only [S, z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [dist_eq_norm, havg, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have hw1 := hN₁ n (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_left _ _) hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (hη_nonneg m)))] at hw1
  have h1_bound : (M ^ 2 + 2 * (n : ℝ)) / (n : ℝ) ^ 2 ≤ (M ^ 2 + 2) / (n : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hM_term : M ^ 2 * (n : ℝ) ≤ M ^ 2 * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg M,
        mul_nonneg (sq_nonneg M) (mul_nonneg hn_pos.le (sub_nonneg.mpr hn_ge1))]
    nlinarith
  have h2_bound : (M ^ 2 + 2) / (n : ℝ) < ε ^ 2 / 2 := by
    have hlt : (M ^ 2 + 2) / (ε ^ 2 / 2) < (n : ℝ) := lt_of_lt_of_le hN₂
      (by exact_mod_cast le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_left _ _) hn))
    rw [div_lt_iff₀ (by positivity)] at hlt; rw [div_lt_iff₀ hn_pos]; linarith
  have hsq_lt : ((n : ℝ)⁻¹ * ‖S n‖) ^ 2 < ε ^ 2 := by
    calc ((n : ℝ)⁻¹ * ‖S n‖) ^ 2
        = ((n : ℝ) ^ 2)⁻¹ * ‖S n‖ ^ 2 := by ring
      _ ≤ ((n : ℝ) ^ 2)⁻¹ * (M ^ 2 + 2 * (n : ℝ) +
            2 * M * ∑ m ∈ Finset.range n, (m : ℝ) * η m) := by gcongr; exact hS_sq n hn1
      _ = (M ^ 2 + 2 * (n : ℝ)) / (n : ℝ) ^ 2 +
            2 * M * (((n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range n, (m : ℝ) * η m) := by ring
      _ ≤ (M ^ 2 + 2) / (n : ℝ) +
            2 * M * (((n : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range n, (m : ℝ) * η m) := by linarith
      _ < ε ^ 2 / 2 + 2 * M * (ε ^ 2 / (4 * M)) := by gcongr
      _ = ε ^ 2 := by field_simp [hM_pos.ne']; ring
  nlinarith [norm_nonneg ((n : ℝ)⁻¹ * ‖S n‖)]

end NormedSpace

/-! ### Kakutani's theorem for uniformly convex Banach spaces -/

namespace NormedSpace

private noncomputable def ucShrinkFactor
    (E : Type*) [SeminormedAddCommGroup E] : ℝ :=
  max (3 / 4 : ℝ) (1 - TauCeti.modulusOfConvexity E (1 / 4))

private theorem ucShrinkFactor_pos (E : Type*) [SeminormedAddCommGroup E] :
    0 < ucShrinkFactor E :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem ucShrinkFactor_lt_one
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] :
    ucShrinkFactor E < 1 := by
  dsimp only [ucShrinkFactor]
  rw [max_lt_iff]
  exact ⟨by norm_num,
    by linarith [TauCeti.modulusOfConvexity_pos (E := E) (by norm_num : (0 : ℝ) < 1 / 4)]⟩

private theorem exists_dual_contraction_of_uniformConvexSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {u : E} (hu : ‖u‖ ≤ r) :
    ∃ f : StrongDual ℝ E, ∀ v : E, ‖v‖ ≤ r → |f v| ≤ r / 4 →
      ‖(2 : ℝ)⁻¹ • (u + v)‖ ≤ ucShrinkFactor E * r := by
  by_cases hu_small : ‖u‖ ≤ r / 2
  · refine ⟨0, fun v hv _ ↦ ?_⟩
    have h1 : ‖(2 : ℝ)⁻¹ • (u + v)‖ ≤ (3 / 4 : ℝ) * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (2 : ℝ)⁻¹ * ‖u + v‖ ≤ (2 : ℝ)⁻¹ * (‖u‖ + ‖v‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ * (r / 2 + r) := by linarith
        _ = (3 / 4 : ℝ) * r := by ring
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  · push Not at hu_small
    have hu_norm_ne : ‖u‖ ≠ 0 := by linarith
    obtain ⟨f, hf_norm, hf_u⟩ := exists_dual_vector ℝ u hu_norm_ne
    refine ⟨f, fun v hv hfv ↦ ?_⟩
    have huv_sep : r / 4 ≤ ‖u - v‖ := by
      have h1 : f (u - v) ≤ ‖u - v‖ :=
        le_trans (Real.le_norm_self _)
          (by simpa [hf_norm] using ContinuousLinearMap.le_opNorm f (u - v))
      have h2 : f (u - v) = ‖u‖ - f v := by rw [map_sub, hf_u]; simp
      have h3 : f v ≤ r / 4 := (abs_le.mp hfv).2
      linarith
    have hx_norm : ‖r⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hu)
    have hy_norm : ‖r⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hv)
    have hxy_sep : (1 / 4 : ℝ) ≤ ‖r⁻¹ • u - r⁻¹ • v‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      calc (1 / 4 : ℝ) = r⁻¹ * (r / 4) := by field_simp [hr.ne']
        _ ≤ r⁻¹ * ‖u - v‖ := by gcongr
    have hmod := TauCeti.modulusOfConvexity_le (E := E) hx_norm hy_norm hxy_sep
    have hmid_eq : ‖r⁻¹ • u + r⁻¹ • v‖ / 2 = r⁻¹ * ‖(2 : ℝ)⁻¹ • (u + v)‖ := by
      rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      ring
    rw [hmid_eq] at hmod
    have hmid : ‖(2 : ℝ)⁻¹ • (u + v)‖ ≤ (1 - TauCeti.modulusOfConvexity E (1 / 4)) * r := by
      have h1 : r⁻¹ * ‖(2 : ℝ)⁻¹ • (u + v)‖ ≤ 1 - TauCeti.modulusOfConvexity E (1 / 4) := by
        linarith
      calc ‖(2 : ℝ)⁻¹ • (u + v)‖ = r * (r⁻¹ * ‖(2 : ℝ)⁻¹ • (u + v)‖) := by field_simp [hr.ne']
        _ ≤ r * (1 - TauCeti.modulusOfConvexity E (1 / 4)) := by gcongr
        _ = (1 - TauCeti.modulusOfConvexity E (1 / 4)) * r := by ring
    exact le_trans hmid (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)

private structure DyadicBlocks (E : Type*) [SeminormedAddCommGroup E] [Module ℝ E]
    (z : ℕ → E) (M θ : ℝ) (k : ℕ) where
  idx : ℕ → ℕ → ℕ
  mono_within : ∀ m i j, i < j → j < 2 ^ k → idx m i < idx m j
  mono_between : ∀ m, idx m (2 ^ k - 1) < idx (m + 1) 0
  avg_norm_le : ∀ m,
    ‖((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (2 ^ k), z (idx m j)‖ ≤ θ ^ k * M

private theorem DyadicBlocks.mono_within_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {z : ℕ → E} {M θ : ℝ} {k : ℕ} (B : DyadicBlocks E z M θ k) (m i j : ℕ)
    (hij : i ≤ j) (hj : j < 2 ^ k) : B.idx m i ≤ B.idx m j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (B.mono_within m i j hlt hj).le

private theorem DyadicBlocks.mono_block_zero {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {z : ℕ → E} {M θ : ℝ} {k : ℕ} (B : DyadicBlocks E z M θ k) {a b : ℕ} (hab : a ≤ b) :
    B.idx a 0 ≤ B.idx b 0 := by
  induction hab with
  | refl => exact le_rfl
  | @step n _ ih =>
    have h1 : B.idx n 0 ≤ B.idx n (2 ^ k - 1) :=
      B.mono_within_le n 0 (2 ^ k - 1) (Nat.zero_le _) (Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one)
    exact le_trans ih (le_trans h1 (B.mono_between n).le)

private theorem DyadicBlocks.le_idx {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {z : ℕ → E} {M θ : ℝ} {k : ℕ} (B : DyadicBlocks E z M θ k) (m j : ℕ) (hj : j < 2 ^ k) :
    m ≤ B.idx m j := by
  have h0 : ∀ m, m ≤ B.idx m 0 := fun m ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have h1 : B.idx m 0 ≤ B.idx m (2 ^ k - 1) :=
        B.mono_within_le m 0 (2 ^ k - 1) (Nat.zero_le _)
          (Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (le_trans ih h1) (B.mono_between m))
  exact le_trans (h0 m) (B.mono_within_le m 0 j (Nat.zero_le j) hj)

private theorem DyadicBlocks.tendsto_avg_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {z : ℕ → E} {M θ : ℝ} {k : ℕ} (B : DyadicBlocks E z M θ k)
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)))
    (f : StrongDual ℝ E) :
    Tendsto (fun m ↦ f (((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (2 ^ k), z (B.idx m j)))
      atTop (nhds 0) := by
  have hf : Tendsto (fun n ↦ f (z n)) atTop (nhds 0) := by
    simpa using tendsto_toWeakSpace_apply hz f
  have hfin (s : Finset ℕ) (hs : ∀ j ∈ s, j < 2 ^ k) :
      Tendsto (fun m ↦ ∑ j ∈ s, f (z (B.idx m j))) atTop (nhds 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha' := hf.comp (tendsto_atTop_mono (fun m ↦ B.le_idx m a (hs a (by simp))) tendsto_id)
      simpa using ha'.add (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
  have hsum := (hfin _ fun _ hj ↦ Finset.mem_range.mp hj).const_mul (((2 ^ k : ℕ) : ℝ)⁻¹)
  simpa [map_smul, map_sum, smul_eq_mul] using hsum

private noncomputable def stepDyadicBlocks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {M : ℝ} (hM : 0 < M)
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)))
    {k : ℕ} (B : DyadicBlocks E z M (ucShrinkFactor E) k) :
    DyadicBlocks E z M (ucShrinkFactor E) (k + 1) := by
  let θ := ucShrinkFactor E
  have hθ_pos : 0 < θ := ucShrinkFactor_pos E
  let avg : ℕ → E := fun m ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (2 ^ k), z (B.idx m j)
  have hpair_step (p : ℕ) : ∃ q : ℕ, p < q ∧
      ‖(2 : ℝ)⁻¹ • (avg p + avg q)‖ ≤ θ ^ (k + 1) * M := by
    have hr : 0 < θ ^ k * M := mul_pos (pow_pos hθ_pos k) hM
    obtain ⟨f, hf⟩ := exists_dual_contraction_of_uniformConvexSpace hr (B.avg_norm_le p)
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.mp (B.tendsto_avg_apply hz f) ((θ ^ k * M) / 4) (by positivity)
    let q := Nat.max N (p + 1)
    refine ⟨q, Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_max_right _ _), ?_⟩
    have hq := hN q (Nat.le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hq
    calc ‖(2 : ℝ)⁻¹ • (avg p + avg q)‖ ≤ θ * (θ ^ k * M) := hf (avg q) (B.avg_norm_le q) hq.le
      _ = θ ^ (k + 1) * M := by rw [pow_succ']; ring
  choose next_q hnext_q_gt hnext_q_le using hpair_step
  let pair : ℕ → ℕ × ℕ := Nat.rec (0, next_q 0) fun _ prev ↦ (prev.2 + 1, next_q (prev.2 + 1))
  have hpair_snd (m : ℕ) : (pair m).2 = next_q (pair m).1 := by
    induction m <;> rfl
  have hpair_lt (m : ℕ) : (pair m).1 < (pair m).2 := by
    rw [hpair_snd]; exact hnext_q_gt _
  let idx : ℕ → ℕ → ℕ := fun m j ↦
    if j < 2 ^ k then B.idx (pair m).1 j else B.idx (pair m).2 (j - 2 ^ k)
  refine
    { idx := idx
      mono_within := fun m i j hij hj ↦ ?_
      mono_between := fun m ↦ ?_
      avg_norm_le := fun m ↦ ?_ }
  · dsimp only [idx]
    by_cases hi : i < 2 ^ k
    · rw [ite_eq_left hi]
      by_cases hj' : j < 2 ^ k
      · rw [ite_eq_left hj']; exact B.mono_within _ i j hij hj'
      · rw [ite_eq_right hj']
        have hj_sub : j - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hj; omega
        have h1 : B.idx (pair m).1 i ≤ B.idx (pair m).1 (2 ^ k - 1) :=
          B.mono_within_le _ i (2 ^ k - 1) (Nat.le_sub_one_of_lt hi)
            (Nat.sub_lt (Nat.two_pow_pos k) zero_lt_one)
        have h2 : B.idx (pair m).1 (2 ^ k - 1) < B.idx ((pair m).1 + 1) 0 := B.mono_between _
        have h3 : B.idx ((pair m).1 + 1) 0 ≤ B.idx (pair m).2 (j - 2 ^ k) :=
          le_trans (B.mono_block_zero (Nat.succ_le_of_lt (hpair_lt m)))
            (B.mono_within_le _ 0 (j - 2 ^ k) (Nat.zero_le _) hj_sub)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    · have hj' : ¬ j < 2 ^ k := by omega
      rw [ite_eq_right hi, ite_eq_right hj']
      have hj_sub : j - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hj; omega
      exact B.mono_within _ (i - 2 ^ k) (j - 2 ^ k) (by omega) hj_sub
  · dsimp only [idx]
    have hnot : ¬ (2 ^ (k + 1) - 1 < 2 ^ k) := by rw [pow_succ']; omega
    rw [ite_eq_right hnot, ite_eq_left (Nat.two_pow_pos k)]
    have hsub : 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 := by rw [pow_succ']; omega
    rw [hsub]
    exact B.mono_between (pair m).2
  · have hsum_split :
        (∑ j ∈ Finset.range (2 ^ (k + 1)), z (idx m j)) =
          (∑ j ∈ Finset.range (2 ^ k), z (B.idx (pair m).1 j)) +
            ∑ j ∈ Finset.range (2 ^ k), z (B.idx (pair m).2 j) := by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
      rw [hpow, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [idx]; rw [ite_eq_left (Finset.mem_range.mp hj)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [idx]
        rw [ite_eq_right (by omega : ¬ 2 ^ k + j < 2 ^ k)]; simp
    rw [hsum_split]
    have havg_eq :
        ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ •
          ((∑ j ∈ Finset.range (2 ^ k), z (B.idx (pair m).1 j)) +
            ∑ j ∈ Finset.range (2 ^ k), z (B.idx (pair m).2 j)) =
          (2 : ℝ)⁻¹ • (avg (pair m).1 + avg (pair m).2) := by
      dsimp only [avg]
      rw [smul_add, smul_add, smul_smul, smul_smul]
      have hcast : (((2 ^ (k + 1) : ℕ) : ℝ))⁻¹ = (2 : ℝ)⁻¹ * (((2 ^ k : ℕ) : ℝ))⁻¹ := by
        push_cast [pow_succ']; ring
      rw [hcast]
    rw [havg_eq, hpair_snd]
    simpa [θ] using hnext_q_le (pair m).1

private theorem stepDyadicBlocks_zero_prefix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {M : ℝ} (hM : 0 < M)
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)))
    {k : ℕ} (B : DyadicBlocks E z M (ucShrinkFactor E) k) {j : ℕ} (hj : j < 2 ^ k) :
    (stepDyadicBlocks hM hz B).idx 0 j = B.idx 0 j := by
  dsimp only [stepDyadicBlocks]; rw [ite_eq_left hj]; rfl

private theorem stepDyadicBlocks_exists_idx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {M : ℝ} (hM : 0 < M)
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)))
    {k : ℕ} (B : DyadicBlocks E z M (ucShrinkFactor E) k) (m₀ : ℕ) :
    ∃ m₁ m₂ : ℕ, ∀ j : ℕ,
      (stepDyadicBlocks hM hz B).idx m₀ j =
        if j < 2 ^ k then B.idx m₁ j else B.idx m₂ (j - 2 ^ k) :=
  ⟨_, _, fun _ ↦ rfl⟩

private noncomputable def dyadicTower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {M : ℝ} (hM : 0 < M) (hz_norm : ∀ n, ‖z n‖ ≤ M)
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0))) :
    (k : ℕ) → DyadicBlocks E z M (ucShrinkFactor E) k
  | 0 =>
    { idx := fun m _ ↦ m
      mono_within := fun _ i j hij hj ↦ by simp at hj; omega
      mono_between := fun m ↦ Nat.lt_succ_self m
      avg_norm_le := fun m ↦ by simpa using hz_norm m }
  | k + 1 => stepDyadicBlocks hM hz (dyadicTower hM hz_norm hz k)

private theorem dyadicTower_zero_prefix
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {M : ℝ} (hM : 0 < M) (hz_norm : ∀ n, ‖z n‖ ≤ M)
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)))
    {k K j : ℕ} (hkK : k ≤ K) (hj : j < 2 ^ k) :
    (dyadicTower hM hz_norm hz K).idx 0 j = (dyadicTower hM hz_norm hz k).idx 0 j := by
  induction hkK with
  | refl => rfl
  | step h ih =>
    have hj' : j < 2 ^ _ := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) h)
    change (stepDyadicBlocks hM hz (dyadicTower hM hz_norm hz _)).idx 0 j =
      (dyadicTower hM hz_norm hz k).idx 0 j
    exact (stepDyadicBlocks_zero_prefix hM hz _ hj').trans ih

private theorem dyadicTower_subblock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {M : ℝ} (hM : 0 < M) (hz_norm : ∀ n, ‖z n‖ ≤ M)
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)))
    (d k m₀ m : ℕ) (hm : m < 2 ^ d) :
    ∃ m' : ℕ, ∀ j < 2 ^ k,
      (dyadicTower hM hz_norm hz (k + d)).idx m₀ (m * 2 ^ k + j) =
        (dyadicTower hM hz_norm hz k).idx m' j := by
  induction d generalizing m₀ m with
  | zero =>
    have hm0 : m = 0 := Nat.lt_one_iff.mp hm
    subst hm0; exact ⟨m₀, fun j _ ↦ by simp⟩
  | succ d ih =>
    have hpow : 2 ^ (k + d) = 2 ^ d * 2 ^ k := by rw [← pow_add, Nat.add_comm]
    obtain ⟨m₁, m₂, hidx⟩ :=
      stepDyadicBlocks_exists_idx hM hz (dyadicTower hM hz_norm hz (k + d)) m₀
    by_cases hm_half : m < 2 ^ d
    · have hlt_half (j : ℕ) (hj : j < 2 ^ k) : m * 2 ^ k + j < 2 ^ (k + d) := by
        rw [hpow]
        calc m * 2 ^ k + j < (m + 1) * 2 ^ k := by linarith
          _ ≤ 2 ^ d * 2 ^ k := Nat.mul_le_mul_right _ hm_half
      obtain ⟨m', hm'⟩ := ih m₁ m hm_half
      refine ⟨m', fun j hj ↦ ?_⟩
      rw [← Nat.add_assoc]; change (stepDyadicBlocks hM hz _).idx m₀ _ = _
      rw [hidx, ite_eq_left (hlt_half j hj), hm' j hj]
    · have hm_ge : 2 ^ d ≤ m := Nat.le_of_not_lt hm_half
      have hr : m - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hm; omega
      have hmul_ge : 2 ^ (k + d) ≤ m * 2 ^ k := by rw [hpow]; exact Nat.mul_le_mul_right _ hm_ge
      have hge_half (j : ℕ) : ¬ (m * 2 ^ k + j < 2 ^ (k + d)) := by omega
      have hsub_eq (j : ℕ) : m * 2 ^ k + j - 2 ^ (k + d) = (m - 2 ^ d) * 2 ^ k + j := by
        rw [hpow, Nat.sub_mul]; omega
      obtain ⟨m', hm'⟩ := ih m₂ (m - 2 ^ d) hr
      refine ⟨m', fun j hj ↦ ?_⟩
      rw [← Nat.add_assoc]; change (stepDyadicBlocks hM hz _).idx m₀ _ = _
      rw [hidx, ite_eq_right (hge_half j), hsub_eq j, hm' j hj]

/-- **Kakutani's theorem**: every uniformly convex real Banach space has the Banach--Saks
property. -/
theorem hasBanachSaksProperty_of_uniformConvexSpace
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E] :
    HasBanachSaksProperty E := by
  have hrefl : Function.Surjective (inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  rw [hasBanachSaksProperty_iff_hasWeakBanachSaksProperty E hrefl]
  intro x y hx
  let z : ℕ → E := fun n ↦ x n - y
  have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (nhds (toWeakSpace ℝ E 0)) :=
    tendsto_toWeakSpace_sub_zero hx
  obtain ⟨M₀, hM₀⟩ := hx.isBounded_range_of_toWeakSpace.exists_norm_le
  set M : ℝ := max (M₀ + ‖y‖) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz_norm (n : ℕ) : ‖z n‖ ≤ M := by
    calc ‖x n - y‖ ≤ ‖x n‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ M₀ + ‖y‖ := add_le_add_left (hM₀ _ ⟨n, rfl⟩) _
      _ ≤ M := le_max_left _ _
  let B := dyadicTower hM hz_norm hz_weak
  let θ := ucShrinkFactor E
  have hθ_pos : 0 < θ := ucShrinkFactor_pos E
  have hθ_lt : θ < 1 := ucShrinkFactor_lt_one E
  let φ : ℕ → ℕ := fun i ↦ (B (i + 1)).idx 0 i
  have hφ_eq (K i : ℕ) (hi : i < 2 ^ K) : φ i = (B K).idx 0 i := by
    dsimp only [φ]
    rcases le_or_gt (i + 1) K with h1 | h2
    · exact (dyadicTower_zero_prefix hM hz_norm hz_weak h1
        (lt_trans i.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i)))).symm
    · exact dyadicTower_zero_prefix hM hz_norm hz_weak (Nat.le_of_lt h2) hi
  have hφ : StrictMono φ := by
    intro i j hij
    have hj : j < 2 ^ (j + 1) := Nat.lt_of_lt_of_le j.lt_two_pow_self
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))
    rw [hφ_eq (j + 1) i (lt_trans hij hj), hφ_eq (j + 1) j hj]
    exact (B (j + 1)).mono_within 0 i j hij hj
  have hblock_bound (k m : ℕ) :
      ‖((2 ^ k : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (2 ^ k), z (φ (m * 2 ^ k + j))‖ ≤
        θ ^ k * M := by
    have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
    obtain ⟨m', hm'⟩ := dyadicTower_subblock hM hz_norm hz_weak m k 0 m hm_lt
    have hsum_eq :
        (∑ j ∈ Finset.range (2 ^ k), z (φ (m * 2 ^ k + j))) =
          ∑ j ∈ Finset.range (2 ^ k), z ((B k).idx m' j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
      have hidx_lt : m * 2 ^ k + j < 2 ^ (k + m) := by
        calc m * 2 ^ k + j < (m + 1) * 2 ^ k := by linarith
          _ ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ hm_lt
          _ = 2 ^ (k + m) := by rw [← pow_add, Nat.add_comm]
      rw [hφ_eq (k + m) (m * 2 ^ k + j) hidx_lt, hm' j hj_lt]
    rw [hsum_eq]; exact (B k).avg_norm_le m'
  refine ⟨φ, hφ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hpow_lim : Tendsto (fun k : ℕ ↦ θ ^ k * M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const M
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 2) (half_pos hε)
  have hk_bound : θ ^ k * M < ε / 2 := by
    have h1 := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθ_pos.le k) hM.le)] at h1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 ^ k : ℝ) * M / (ε / 2))
  refine ⟨Nat.max N₀ (2 ^ k), fun (n : ℕ) hn ↦ ?_⟩
  have hn_2k : 2 ^ k ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    exact_mod_cast lt_of_lt_of_le this hn_2k
  have havg : (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, x (φ i)) - y =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, z (φ i) := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [dist_eq_norm, havg, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  let q := n / 2 ^ k
  let s := n % 2 ^ k
  have hdiv_mod : q * 2 ^ k + s = n := Nat.div_add_mod' n (2 ^ k)
  have hs_lt : s < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
  have hsplit_sum :
      (∑ i ∈ Finset.range n, z (φ i)) =
        (∑ m ∈ Finset.range q, ∑ j ∈ Finset.range (2 ^ k), z (φ (m * 2 ^ k + j))) +
          ∑ j ∈ Finset.range s, z (φ (q * 2 ^ k + j)) := by
    rw [← hdiv_mod, Finset.sum_range_add]; congr 1
    induction q with
    | zero => simp
    | succ q' ih =>
      have hmul : (q' + 1) * 2 ^ k = q' * 2 ^ k + 2 ^ k := by ring
      rw [hmul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hq_le : ((q * 2 ^ k : ℕ) : ℝ) ≤ n := by
    exact_mod_cast le_trans (Nat.le_add_right _ s) (le_of_eq hdiv_mod)
  have hs_le : (s : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hs_lt.le
  have hnorm_sum :
      ‖∑ i ∈ Finset.range n, z (φ i)‖ ≤ (n : ℝ) * (θ ^ k * M) + (2 ^ k : ℝ) * M := by
    rw [hsplit_sum]
    calc ‖(∑ m ∈ Finset.range q, ∑ j ∈ Finset.range (2 ^ k), z (φ (m * 2 ^ k + j))) +
            ∑ j ∈ Finset.range s, z (φ (q * 2 ^ k + j))‖
        ≤ (∑ m ∈ Finset.range q, ‖∑ j ∈ Finset.range (2 ^ k), z (φ (m * 2 ^ k + j))‖) +
            ∑ j ∈ Finset.range s, ‖z (φ (q * 2 ^ k + j))‖ :=
          le_trans (norm_add_le _ _) (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ ≤ (∑ _m ∈ Finset.range q, ((2 ^ k : ℕ) : ℝ) * (θ ^ k * M)) +
            ∑ _j ∈ Finset.range s, M := by
          refine add_le_add (Finset.sum_le_sum fun m _ ↦ ?_)
            (Finset.sum_le_sum fun j _ ↦ hz_norm _)
          have hb := hblock_bound k m
          rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast] at hb
          calc ‖∑ j ∈ Finset.range (2 ^ k), z (φ (m * 2 ^ k + j))‖
              = ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ)⁻¹ *
                  ‖∑ j ∈ Finset.range (2 ^ k), z (φ (m * 2 ^ k + j))‖) := by
                field_simp [h2k_pos.ne']
            _ ≤ ((2 ^ k : ℕ) : ℝ) * (θ ^ k * M) := by gcongr
      _ = ((q * 2 ^ k : ℕ) : ℝ) * (θ ^ k * M) + (s : ℝ) * M := by simp [Nat.cast_mul]; ring
      _ ≤ (n : ℝ) * (θ ^ k * M) + (2 ^ k : ℝ) * M := by gcongr
  have hrem : ((2 ^ k : ℝ) * M) / (n : ℝ) < ε / 2 := by
    have h1 : (2 ^ k : ℝ) * M / (ε / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (Nat.le_max_left _ _) hn)
    rw [div_lt_iff₀ (half_pos hε)] at h1; rw [div_lt_iff₀ hn_pos]; linarith
  calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, z (φ i)‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (θ ^ k * M) + (2 ^ k : ℝ) * M) := by gcongr
    _ = θ ^ k * M + ((2 ^ k : ℝ) * M) / (n : ℝ) := by field_simp [hn_pos.ne']
    _ < ε := by linarith

end NormedSpace

/-! ### Banach--Saks property in Lebesgue spaces `Lᵖ(μ)` -/

namespace MeasureTheory.Lp

/-- **Banach--Saks theorem for `Lᵖ(μ)`**: for `1 < p < ∞`, the Lebesgue space
`MeasureTheory.Lp ℝ p μ` has the Banach--Saks property. -/
theorem hasBanachSaksProperty
    {α : Type u} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    NormedSpace.HasBanachSaksProperty (MeasureTheory.Lp ℝ p μ) := by
  have : UniformConvexSpace (MeasureTheory.Lp ℝ p μ) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  exact NormedSpace.hasBanachSaksProperty_of_uniformConvexSpace

end MeasureTheory.Lp

end
