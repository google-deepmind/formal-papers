module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Generic Chaining Functionals and Admissible Sequences

This module introduces admissible sequences of finite approximating subsets and Talagrand's
generic chaining functionals `γ_p(T, d)` on arbitrary index sets equipped with extended or
real-valued distance functions, together with their fundamental structural properties and
volumetric / finite-set upper bounds for `γ_1`.

## Main declarations

- `ProbabilityTheory.IsAdmissibleSeq`, `ProbabilityTheory.isAdmissibleSeq_def`,
  `ProbabilityTheory.isAdmissibleSeq_const_singleton`,
  `ProbabilityTheory.exists_isAdmissibleSeq_iff`, `ProbabilityTheory.IsAdmissibleSeq.image`:
  nested sequences `S₀ ⊆ S₁ ⊆ ⋯ ⊆ T` of finite subsets with `|S₀| = 1` and `|Sₙ| ≤ 2^(2^n)`.
- `ProbabilityTheory.ennrealGamma`, `ProbabilityTheory.ennrealGamma_def`,
  `ProbabilityTheory.gammaFunctional`, `ProbabilityTheory.gammaFunctional_def`:
  extended-real and real-valued generic chaining functionals `γ_p(T, d)`.
- `ProbabilityTheory.ennrealGamma_empty`, `ProbabilityTheory.gammaFunctional_empty`,
  `ProbabilityTheory.ennrealGamma_singleton`, `ProbabilityTheory.gammaFunctional_singleton`,
  `ProbabilityTheory.gammaFunctional_nonneg`, `ProbabilityTheory.ennrealGamma_mono_dist`,
  `ProbabilityTheory.gammaFunctional_mono_dist`, `ProbabilityTheory.ennrealGamma_const_mul`,
  `ProbabilityTheory.gammaFunctional_const_mul`,
  `ProbabilityTheory.ennrealGamma_mono_subset_of_exists_closest`,
  `ProbabilityTheory.ennrealGamma_mono_finset_subset`,
  `ProbabilityTheory.ennrealGamma_mono_subset`,
  `ProbabilityTheory.ennrealGamma_image_le`, `ProbabilityTheory.ennrealGamma_image_of_dist_eq`:
  basic API, scaling, subset monotonicity, and Lipschitz / isometric pushforwards.
- `ProbabilityTheory.ennrealGamma_finset_ne_top`,
  `ProbabilityTheory.exists_isAdmissibleSeq_tsum_le`,
  `ProbabilityTheory.ennrealGamma_one_finset_of_card_le_one`,
  `ProbabilityTheory.ennrealGamma_one_finset_le`,
  `ProbabilityTheory.gammaFunctional_one_finset_le`:
  finiteness, near-optimal admissible sequence extraction, and logarithmic finite-set `γ_1` bound.
- `ProbabilityTheory.ennrealGamma_one_le_of_subset_closedBall`,
  `ProbabilityTheory.ennrealGamma_one_ne_top_of_subset_closedBall`,
  `ProbabilityTheory.gammaFunctional_one_le_of_subset_closedBall`,
  `ProbabilityTheory.exists_ennrealGamma_one_le_of_subset_closedBall`:
  volumetric upper bound `γ_1(T, ‖· - ·‖) ≤ C · r · dim E` on subsets of closed balls in
  finite-dimensional real normed spaces via `TauCeti.exists_finset_isCover_of_subset_closedBall`.
- `ProbabilityTheory.ennrealGamma_pair_real_dist`,
  `ProbabilityTheory.gammaFunctional_pair_real_dist`:
  exact evaluation `γ_p({0, 1}, dist) = 1` on `ℝ` as a nontrivial non-vacuity witness.

## References

* Sara Fridovich-Keil, Fabrizio Valdivia, Gordon Wetzstein, Benjamin Recht, Mahdi
  Soltanolkotabi, *Gradient Descent Provably Solves Nonlinear Tomographic Reconstruction*,
  arXiv:2310.03956 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

section AdmissibleSeq

variable {α β : Type*} {T T₁ T₂ : Set α} {S : ℕ → Finset α}

/-- A sequence `S : ℕ → Finset α` of finite subsets of `T` is *admissible* if it is nested
(`S n ⊆ S (n + 1)`), begins with a singleton (`(S 0).card = 1`), and satisfies the
double-exponential cardinality bound `(S n).card ≤ 2 ^ (2 ^ n)` for all `n : ℕ`. -/
def IsAdmissibleSeq (T : Set α) (S : ℕ → Finset α) : Prop :=
  (∀ n, (S n : Set α) ⊆ T) ∧
  (∀ n, S n ⊆ S (n + 1)) ∧
  (S 0).card = 1 ∧
  (∀ n, (S n).card ≤ 2 ^ (2 ^ n))

theorem isAdmissibleSeq_def :
    IsAdmissibleSeq T S ↔
      (∀ n, (S n : Set α) ⊆ T) ∧
      (∀ n, S n ⊆ S (n + 1)) ∧
      (S 0).card = 1 ∧
      (∀ n, (S n).card ≤ 2 ^ (2 ^ n)) := by
  rfl

theorem IsAdmissibleSeq.subset (hS : IsAdmissibleSeq T S) (n : ℕ) : (S n : Set α) ⊆ T :=
  hS.1 n

theorem IsAdmissibleSeq.mono_step (hS : IsAdmissibleSeq T S) (n : ℕ) : S n ⊆ S (n + 1) :=
  hS.2.1 n

theorem IsAdmissibleSeq.monotone (hS : IsAdmissibleSeq T S) : Monotone S :=
  monotone_nat_of_le_succ hS.2.1

theorem IsAdmissibleSeq.card_zero (hS : IsAdmissibleSeq T S) : (S 0).card = 1 :=
  hS.2.2.1

theorem IsAdmissibleSeq.card_le (hS : IsAdmissibleSeq T S) (n : ℕ) :
    (S n).card ≤ 2 ^ (2 ^ n) :=
  hS.2.2.2 n

theorem IsAdmissibleSeq.nonempty (hS : IsAdmissibleSeq T S) (n : ℕ) : (S n).Nonempty := by
  have h0 : (S 0).Nonempty := Finset.card_pos.mp (by rw [hS.card_zero]; exact zero_lt_one)
  exact h0.mono (hS.monotone (Nat.zero_le n))

theorem IsAdmissibleSeq.set_nonempty (hS : IsAdmissibleSeq T S) : T.Nonempty := by
  obtain ⟨x, hx⟩ := hS.nonempty 0
  exact ⟨x, hS.subset 0 hx⟩

@[simp]
theorem not_isAdmissibleSeq_empty : ¬ IsAdmissibleSeq (∅ : Set α) S :=
  fun hS ↦ by simpa using hS.set_nonempty

/-- The constant singleton sequence `fun _ ↦ {x}` is admissible for any set `T` containing `x`. -/
theorem isAdmissibleSeq_const_singleton {x : α} (hx : x ∈ T) :
    IsAdmissibleSeq T (fun _ ↦ {x}) := by
  refine ⟨fun _ y hy ↦ ?_, fun _ ↦ Subset.rfl, Finset.card_singleton x, fun n ↦ ?_⟩
  · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
    rwa [hy]
  · rw [Finset.card_singleton]
    exact Nat.one_le_pow _ _ (by decide)

theorem exists_isAdmissibleSeq_iff : (∃ S, IsAdmissibleSeq T S) ↔ T.Nonempty :=
  ⟨fun ⟨_, hS⟩ ↦ hS.set_nonempty, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ {x}, isAdmissibleSeq_const_singleton hx⟩⟩

theorem IsAdmissibleSeq.mono_set (hS : IsAdmissibleSeq T₁ S) (hsub : T₁ ⊆ T₂) :
    IsAdmissibleSeq T₂ S :=
  ⟨fun n ↦ (hS.subset n).trans hsub, hS.mono_step, hS.card_zero, hS.card_le⟩

/-- Pushing an admissible sequence on `T` forward along `f : α → β` via `Finset.image` yields an
admissible sequence on `f '' T`. -/
theorem IsAdmissibleSeq.image [DecidableEq β] (hS : IsAdmissibleSeq T S) (f : α → β) :
    IsAdmissibleSeq (f '' T) (fun n ↦ (S n).image f) := by
  refine ⟨fun n ↦ ?_, fun n ↦ Finset.image_subset_image (hS.mono_step n), ?_, fun n ↦ ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_mono (hS.subset n)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS.card_zero
    simp [hx]
  · exact Finset.card_image_le.trans (hS.card_le n)

end AdmissibleSeq

section GammaFunctional

variable {α β : Type*}

/-- The extended-real generic chaining functional `γ_p(T, d)` of order `p : ℝ` on a set `T`
equipped with an extended distance function `d : α → α → ℝ≥0∞`. By convention `γ_p(∅, d) = 0`. -/
noncomputable def ennrealGamma (p : ℝ) (T : Set α) (d : α → α → ℝ≥0∞) : ℝ≥0∞ :=
  if T = ∅ then 0
  else ⨅ (S : ℕ → Finset α) (_ : IsAdmissibleSeq T S),
    ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s)

/-- The real-valued generic chaining functional `γ_p(T, d)` obtained by applying `ENNReal.toReal`
to `ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y))`. -/
noncomputable def gammaFunctional (p : ℝ) (T : Set α) (d : α → α → ℝ) : ℝ :=
  (ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y))).toReal

theorem ennrealGamma_def (p : ℝ) (T : Set α) (d : α → α → ℝ≥0∞) :
    ennrealGamma p T d =
      if T = ∅ then 0
      else ⨅ (S : ℕ → Finset α) (_ : IsAdmissibleSeq T S),
        ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s) := by
  rfl

theorem gammaFunctional_def (p : ℝ) (T : Set α) (d : α → α → ℝ) :
    gammaFunctional p T d = (ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y))).toReal := by
  rfl

@[simp]
theorem ennrealGamma_empty (p : ℝ) (d : α → α → ℝ≥0∞) :
    ennrealGamma p (∅ : Set α) d = 0 := by
  simp [ennrealGamma_def]

@[simp]
theorem gammaFunctional_empty (p : ℝ) (d : α → α → ℝ) :
    gammaFunctional p (∅ : Set α) d = 0 := by
  simp [gammaFunctional_def]

theorem ennrealGamma_of_nonempty {p : ℝ} {T : Set α} (hT : T.Nonempty) (d : α → α → ℝ≥0∞) :
    ennrealGamma p T d =
      ⨅ (S : ℕ → Finset α) (_ : IsAdmissibleSeq T S),
        ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s) := by
  rw [ennrealGamma_def, ite_eq_right (fun h ↦ absurd h hT.ne_empty)]

theorem gammaFunctional_nonneg (p : ℝ) (T : Set α) (d : α → α → ℝ) :
    0 ≤ gammaFunctional p T d :=
  ENNReal.toReal_nonneg

theorem ennrealGamma_le_of_isAdmissibleSeq {p : ℝ} {T : Set α} {d : α → α → ℝ≥0∞}
    {S : ℕ → Finset α} (hS : IsAdmissibleSeq T S) :
    ennrealGamma p T d ≤
      ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s) := by
  rw [ennrealGamma_of_nonempty hS.set_nonempty]
  exact iInf₂_le S hS

theorem ennrealGamma_le_of_isAdmissibleSeq_le {p : ℝ} {T : Set α} {d : α → α → ℝ≥0∞}
    {S : ℕ → Finset α} (hS : IsAdmissibleSeq T S) {B : ℝ≥0∞}
    (hB : ∀ t ∈ T, ∑' n : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s) ≤ B) :
    ennrealGamma p T d ≤ B :=
  (ennrealGamma_le_of_isAdmissibleSeq hS).trans (iSup₂_le hB)

theorem gammaFunctional_le_of_isAdmissibleSeq {p : ℝ} {T : Set α} {d : α → α → ℝ}
    {S : ℕ → Finset α} (hS : IsAdmissibleSeq T S) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ T, ∑' n : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, ENNReal.ofReal (d t s)) ≤
        ENNReal.ofReal B) :
    gammaFunctional p T d ≤ B := by
  rw [gammaFunctional_def]
  exact ENNReal.toReal_le_of_le_ofReal hB0 (ennrealGamma_le_of_isAdmissibleSeq_le hS hB)

@[simp]
theorem ennrealGamma_singleton {p : ℝ} {x : α} {d : α → α → ℝ≥0∞} (hd : d x x = 0) :
    ennrealGamma p ({x} : Set α) d = 0 := by
  apply le_antisymm _ zero_le
  refine ennrealGamma_le_of_isAdmissibleSeq_le
    (isAdmissibleSeq_const_singleton (Set.mem_singleton x)) fun t ht ↦ ?_
  rw [Set.mem_singleton_iff] at ht
  subst ht
  simp [hd]

@[simp]
theorem gammaFunctional_singleton {p : ℝ} {x : α} {d : α → α → ℝ} (hd : d x x ≤ 0) :
    gammaFunctional p ({x} : Set α) d = 0 := by
  rw [gammaFunctional_def, ennrealGamma_singleton (ENNReal.ofReal_eq_zero.mpr hd)]
  simp

theorem ennrealGamma_mono_dist {p : ℝ} {T : Set α} {d₁ d₂ : α → α → ℝ≥0∞}
    (h : ∀ x ∈ T, ∀ y ∈ T, d₁ x y ≤ d₂ x y) :
    ennrealGamma p T d₁ ≤ ennrealGamma p T d₂ := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rw [ennrealGamma_of_nonempty hT, ennrealGamma_of_nonempty hT]
  refine iInf₂_mono fun S hS ↦ iSup₂_mono fun t ht ↦ tsum_le_tsum fun n ↦ ?_
  gcongr with s hs
  exact h t ht s (hS.subset n hs)

theorem gammaFunctional_mono_dist {p : ℝ} {T : Set α} {d₁ d₂ : α → α → ℝ}
    (h : ∀ x ∈ T, ∀ y ∈ T, d₁ x y ≤ d₂ x y)
    (hfin : ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤) :
    gammaFunctional p T d₁ ≤ gammaFunctional p T d₂ := by
  rw [gammaFunctional_def, gammaFunctional_def]
  exact ENNReal.toReal_mono hfin <|
    ennrealGamma_mono_dist fun x hx y hy ↦ ENNReal.ofReal_le_ofReal (h x hx y hy)

private lemma mul_biInf_finset {S : Finset α} {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hne : Nonempty α) :
    (⨅ s ∈ S, c * f s) = c * (⨅ s ∈ S, f s) := by
  rw [ENNReal.mul_iInf (fun h ↦ absurd h hctop)]
  refine iInf_congr fun s ↦ ?_
  by_cases hs : s ∈ S
  · simp [hs]
  · simp [hs, ENNReal.mul_top hc0]

theorem ennrealGamma_const_mul {p : ℝ} {T : Set α} {d : α → α → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ennrealGamma p T (fun x y ↦ c * d x y) = c * ennrealGamma p T d := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨x₀, hx₀⟩ := hT
  have hne : Nonempty α := ⟨x₀⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul]
    apply le_antisymm _ zero_le
    refine ennrealGamma_le_of_isAdmissibleSeq_le (isAdmissibleSeq_const_singleton hx₀) fun t _ ↦ ?_
    simp
  rw [ennrealGamma_of_nonempty ⟨x₀, hx₀⟩, ennrealGamma_of_nonempty ⟨x₀, hx₀⟩]
  calc ⨅ (S : ℕ → Finset α) (_ : IsAdmissibleSeq T S),
        ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, c * d t s)
      = ⨅ (S : ℕ → Finset α) (_ : IsAdmissibleSeq T S),
          c * ⨆ t ∈ T, ∑' n : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s) := by
        refine iInf_congr fun S ↦ iInf_congr fun hS ↦ ?_
        rw [ENNReal.mul_iSup]
        refine iSup_congr fun t ↦ ?_
        rw [ENNReal.mul_iSup]
        refine iSup_congr fun _ ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [mul_biInf_finset hc0 hc hne, mul_left_comm]
    _ = c * ⨅ (S : ℕ → Finset α) (_ : IsAdmissibleSeq T S),
          ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s) := by
        rw [ENNReal.mul_iInf (fun h ↦ absurd h hc)]
        refine iInf_congr fun S ↦ ?_
        by_cases hS : IsAdmissibleSeq T S
        · simp [hS]
        · simp [hS, ENNReal.mul_top hc0]

theorem gammaFunctional_const_mul {p : ℝ} {T : Set α} {d : α → α → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    gammaFunctional p T (fun x y ↦ c * d x y) = c * gammaFunctional p T d := by
  rw [gammaFunctional_def, gammaFunctional_def]
  have hfun : (fun x y ↦ ENNReal.ofReal (c * d x y)) =
      (fun x y ↦ ENNReal.ofReal c * ENNReal.ofReal (d x y)) := by
    ext x y
    exact ENNReal.ofReal_mul hc
  rw [hfun, ennrealGamma_const_mul ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc]

theorem gammaFunctional_smul {p : ℝ} {T : Set α} {d : α → α → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    gammaFunctional p T (c • d) = c * gammaFunctional p T d :=
  gammaFunctional_const_mul hc

/-- **2-factor subset monotonicity (closest-point form)**: if `T₁ ⊆ T₂`, `d` satisfies symmetry and
the triangle inequality on `T₂`, and every `s ∈ T₂` admits a `d`-closest point in `T₁`, then
`γ_p(T₁, d) ≤ 2 · γ_p(T₂, d)`. -/
theorem ennrealGamma_mono_subset_of_exists_closest {p : ℝ} {T₁ T₂ : Set α} {d : α → α → ℝ≥0∞}
    (hsub : T₁ ⊆ T₂)
    (hsymm : ∀ x ∈ T₂, ∀ y ∈ T₂, d x y = d y x)
    (htri : ∀ x ∈ T₂, ∀ y ∈ T₂, ∀ z ∈ T₂, d x z ≤ d x y + d y z)
    (hclosest : ∀ s ∈ T₂, ∃ y ∈ T₁, ∀ t ∈ T₁, d s y ≤ d s t) :
    ennrealGamma p T₁ d ≤ 2 * ennrealGamma p T₂ d := by
  classical
  rcases T₁.eq_empty_or_nonempty with rfl | hT₁
  · simp
  have hT₂ : T₂.Nonempty := hT₁.mono hsub
  obtain ⟨y₀, hy₀⟩ := hT₁
  let π : α → α := fun s ↦ if hs : s ∈ T₂ then (hclosest s hs).choose else y₀
  have hπ_mem : ∀ s ∈ T₂, π s ∈ T₁ := fun s hs ↦ by
    simp only [π, hs, ↓reduceDIte]
    exact (hclosest s hs).choose_spec.1
  have hπ_le : ∀ s ∈ T₂, ∀ t ∈ T₁, d s (π s) ≤ d s t := fun s hs t ht ↦ by
    simp only [π, hs, ↓reduceDIte]
    exact (hclosest s hs).choose_spec.2 t ht
  rw [← ennrealGamma_const_mul (c := (2 : ℝ≥0∞)) (by simp), ennrealGamma_of_nonempty hT₂]
  refine le_iInf₂ fun S hS ↦ ?_
  have hS' : IsAdmissibleSeq T₁ (fun n ↦ (S n).image π) := by
    refine (hS.image π).mono_set ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hπ_mem s hs
  refine (ennrealGamma_le_of_isAdmissibleSeq hS').trans ?_
  refine iSup₂_le fun t ht ↦ ?_
  refine le_trans ?_ (le_iSup₂_of_le t (hsub ht) le_rfl)
  refine tsum_le_tsum fun n ↦ mul_le_mul_right ?_ _
  refine le_iInf₂ fun s hs ↦ ?_
  have hsT₂ : s ∈ T₂ := hS.subset n hs
  have hmem : π s ∈ (S n).image π := Finset.mem_image_of_mem π hs
  calc ⨅ s' ∈ (S n).image π, d t s'
      ≤ d t (π s) := iInf₂_le (π s) hmem
    _ ≤ d t s + d s (π s) := htri t (hsub ht) s hsT₂ (π s) (hsub (hπ_mem s hsT₂))
    _ ≤ d t s + d s t := by gcongr; exact hπ_le s hsT₂ t ht
    _ = d t s + d t s := by rw [hsymm s hsT₂ t (hsub ht)]
    _ = 2 * d t s := (two_mul (d t s)).symm

/-- **2-factor subset monotonicity for finite subsets**: if `T₁ : Finset α` satisfies
`(T₁ : Set α) ⊆ T₂` and `d` is a symmetric triangle-inequality distance on `T₂`, then
`γ_p(T₁, d) ≤ 2 · γ_p(T₂, d)`. -/
theorem ennrealGamma_mono_finset_subset {p : ℝ} {T₁ : Finset α} {T₂ : Set α} {d : α → α → ℝ≥0∞}
    (hsub : (T₁ : Set α) ⊆ T₂)
    (hsymm : ∀ x ∈ T₂, ∀ y ∈ T₂, d x y = d y x)
    (htri : ∀ x ∈ T₂, ∀ y ∈ T₂, ∀ z ∈ T₂, d x z ≤ d x y + d y z) :
    ennrealGamma p (T₁ : Set α) d ≤ 2 * ennrealGamma p T₂ d := by
  rcases T₁.eq_empty_or_nonempty with rfl | hT₁
  · simp
  refine ennrealGamma_mono_subset_of_exists_closest hsub hsymm htri fun s _ ↦ ?_
  obtain ⟨y, hy, hymin⟩ := T₁.exists_min_image (fun y ↦ d s y) hT₁
  exact ⟨y, hy, fun t ht ↦ hymin t ht⟩

theorem gammaFunctional_mono_finset_subset {p : ℝ} {T₁ : Finset α} {T₂ : Set α}
    {d : α → α → ℝ} (hsub : (T₁ : Set α) ⊆ T₂)
    (hnonneg : ∀ x ∈ T₂, ∀ y ∈ T₂, 0 ≤ d x y)
    (hsymm : ∀ x ∈ T₂, ∀ y ∈ T₂, d x y = d y x)
    (htri : ∀ x ∈ T₂, ∀ y ∈ T₂, ∀ z ∈ T₂, d x z ≤ d x y + d y z)
    (hfin : ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤) :
    gammaFunctional p (T₁ : Set α) d ≤ 2 * gammaFunctional p T₂ d := by
  rw [gammaFunctional_def, gammaFunctional_def]
  have hle : ennrealGamma p (T₁ : Set α) (fun x y ↦ ENNReal.ofReal (d x y)) ≤
      2 * ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y)) := by
    refine ennrealGamma_mono_finset_subset hsub (fun x hx y hy ↦ by rw [hsymm x hx y hy])
      (fun x hx y hy z hz ↦ ?_)
    calc ENNReal.ofReal (d x z)
        ≤ ENNReal.ofReal (d x y + d y z) := ENNReal.ofReal_le_ofReal (htri x hx y hy z hz)
      _ = ENNReal.ofReal (d x y) + ENNReal.ofReal (d y z) :=
          ENNReal.ofReal_add (hnonneg x hx y hy) (hnonneg y hy z hz)
  have h2top : (2 : ℝ≥0∞) * ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hfin
  calc (ennrealGamma p (T₁ : Set α) (fun x y ↦ ENNReal.ofReal (d x y))).toReal
      ≤ (2 * ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y))).toReal :=
        ENNReal.toReal_mono h2top hle
    _ = 2 * (ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y))).toReal := by
        rw [ENNReal.toReal_mul]; norm_num

private lemma two_mul_pow_two_le (n : ℕ) : 2 ^ (2 ^ n) + 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ (n + 1)) := by
  rw [← two_mul, ← pow_succ']
  refine Nat.pow_le_pow_right (by decide) ?_
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [pow_succ, mul_two]
  omega

private def nestedUnionSeq [DecidableEq α] (x₀ : α) (A : ℕ → Finset α) : ℕ → Finset α
  | 0 => {x₀}
  | n + 1 => nestedUnionSeq x₀ A n ∪ A (n + 1)

private lemma nestedUnionSeq_isAdmissibleSeq [DecidableEq α] {T : Set α} {x₀ : α}
    {A : ℕ → Finset α} (hx₀ : x₀ ∈ T) (hAsub : ∀ n, (A (n + 1) : Set α) ⊆ T)
    (hAcard : ∀ n, (A (n + 1)).card ≤ 2 ^ (2 ^ n)) :
    IsAdmissibleSeq T (nestedUnionSeq x₀ A) := by
  refine ⟨?_, fun n ↦ Finset.subset_union_left, Finset.card_singleton x₀, ?_⟩
  · intro n
    induction n with
    | zero =>
      intro x hx
      simp only [nestedUnionSeq, Finset.coe_singleton, Set.mem_singleton_iff] at hx
      rwa [hx]
    | succ n ih =>
      simp only [nestedUnionSeq, Finset.coe_union]
      exact Set.union_subset ih (hAsub n)
  · intro n
    induction n with
    | zero => simp [nestedUnionSeq]
    | succ n ih =>
      calc (nestedUnionSeq x₀ A (n + 1)).card
          ≤ (nestedUnionSeq x₀ A n).card + (A (n + 1)).card := Finset.card_union_le _ _
        _ ≤ 2 ^ (2 ^ n) + 2 ^ (2 ^ n) := add_le_add ih (hAcard n)
        _ ≤ 2 ^ (2 ^ (n + 1)) := two_mul_pow_two_le n

private lemma biInf_finset_two_mul_add {S : Finset α} (hS : S.Nonempty) (f : α → ℝ≥0∞)
    (δ : ℝ≥0∞) :
    2 * (⨅ s ∈ S, f s) + δ = ⨅ s ∈ S, (2 * f s + δ) := by
  obtain ⟨s₀, hs₀⟩ := hS
  have hne : Nonempty α := ⟨s₀⟩
  rw [← mul_biInf_finset (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp) hne]
  apply le_antisymm
  · refine le_iInf₂ fun s hs ↦ ?_
    gcongr
    exact iInf₂_le s hs
  · obtain ⟨s, hs, hsmin⟩ := S.exists_min_image (fun s ↦ 2 * f s) ⟨s₀, hs₀⟩
    refine (iInf₂_le s hs).trans ?_
    gcongr
    exact le_iInf₂ fun s' hs' ↦ hsmin s' hs'

private lemma tsum_ofReal_mul_half_pow {a : ℝ} (ha : 0 ≤ a) :
    (∑' n : ℕ, ENNReal.ofReal a * (ENNReal.ofReal (1 / 2)) ^ n) = ENNReal.ofReal (2 * a) := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub2 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [hsub2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.ofReal_mul ha]
  congr 1; ring

private lemma ennrealGamma_mono_subset_tsum_le [DecidableEq α] {p : ℝ} {T₁ T₂ : Set α}
    {d : α → α → ℝ≥0∞}
    (hsub : T₁ ⊆ T₂)
    (hsymm : ∀ x ∈ T₂, ∀ y ∈ T₂, d x y = d y x)
    (htri : ∀ x ∈ T₂, ∀ y ∈ T₂, ∀ z ∈ T₂, d x z ≤ d x y + d y z)
    {S : ℕ → Finset α} (hS : IsAdmissibleSeq T₂ S) {s₀ : α} (hs₀ : S 0 = {s₀})
    {η : ℝ≥0} (hη : 0 < η) {π : ℕ → α → α} (hπ_mem : ∀ n s, π n s ∈ T₁)
    (hπ_le : ∀ n s, d s (π n s) ≤ (⨅ z ∈ T₁, d s z) +
      ENNReal.ofReal (((η : ℝ) / 2) * (1 / 2) ^ n / (2 : ℝ) ^ ((n : ℝ) / p)))
    {t : α} (ht : t ∈ T₁) :
    (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
        (⨅ s' ∈ nestedUnionSeq (π 0 s₀) (fun k ↦ (S (k - 1)).image (π k)) n, d t s')) ≤
      ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p))) *
        (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s)) +
      (η : ℝ≥0∞) := by
  set w : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ ((n : ℝ) / p)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ Real.rpow_pos_of_pos (by norm_num) _
  have hηpos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  set δ : ℕ → ℝ := fun n ↦ ((η : ℝ) / 2) * (1 / 2) ^ n / w n
  set S' : ℕ → Finset α := nestedUnionSeq (π 0 s₀) (fun k ↦ (S (k - 1)).image (π k))
  have hs₀T₂ : s₀ ∈ T₂ := hS.subset 0 (by simp [hs₀])
  have hproj_dist : ∀ (k : ℕ) (s : α), s ∈ T₂ →
      d t (π k s) ≤ 2 * d t s + ENNReal.ofReal (δ k) := fun k s hsT₂ ↦ by
    calc d t (π k s)
        ≤ d t s + d s (π k s) := htri t (hsub ht) s hsT₂ (π k s) (hsub (hπ_mem k s))
      _ ≤ d t s + ((⨅ z ∈ T₁, d s z) + ENNReal.ofReal (δ k)) := by gcongr; exact hπ_le k s
      _ ≤ d t s + (d s t + ENNReal.ofReal (δ k)) := by gcongr; exact iInf₂_le t ht
      _ = d t s + (d t s + ENNReal.ofReal (δ k)) := by rw [hsymm s hsT₂ t (hsub ht)]
      _ = 2 * d t s + ENNReal.ofReal (δ k) := by rw [← add_assoc, two_mul]
  have hterm0 : ENNReal.ofReal (w 0) * (⨅ s' ∈ S' 0, d t s') ≤
      2 * (ENNReal.ofReal (w 0) * (⨅ s ∈ S 0, d t s)) +
        ENNReal.ofReal (w 0) * ENNReal.ofReal (δ 0) := by
    have hinf0 : (⨅ s' ∈ S' 0, d t s') = d t (π 0 s₀) := by simp [S', nestedUnionSeq]
    have hS0 : (⨅ s ∈ S 0, d t s) = d t s₀ := by simp [hs₀]
    rw [hinf0, hS0]
    calc ENNReal.ofReal (w 0) * d t (π 0 s₀)
        ≤ ENNReal.ofReal (w 0) * (2 * d t s₀ + ENNReal.ofReal (δ 0)) :=
          mul_le_mul_right (hproj_dist 0 s₀ hs₀T₂) _
      _ = 2 * (ENNReal.ofReal (w 0) * d t s₀) + ENNReal.ofReal (w 0) * ENNReal.ofReal (δ 0) := by
          rw [mul_add, mul_left_comm]
  have hterm_succ : ∀ n : ℕ, ENNReal.ofReal (w (n + 1)) * (⨅ s' ∈ S' (n + 1), d t s') ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / p)) *
        (ENNReal.ofReal (w n) * (⨅ s ∈ S n, d t s)) +
      ENNReal.ofReal (w (n + 1)) * ENNReal.ofReal (δ (n + 1)) := by
    intro n
    have hw_succ : w (n + 1) = (2 : ℝ) ^ (1 / p) * w n := by
      dsimp only [w]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hdist : (⨅ s' ∈ S' (n + 1), d t s') ≤
        2 * (⨅ s ∈ S n, d t s) + ENNReal.ofReal (δ (n + 1)) := by
      rw [biInf_finset_two_mul_add (hS.nonempty n)]
      refine le_iInf₂ fun s hs ↦ ?_
      have hmem : π (n + 1) s ∈ S' (n + 1) :=
        Finset.mem_union_right _ (by simpa using Finset.mem_image_of_mem (π (n + 1)) hs)
      exact (iInf₂_le _ hmem).trans (hproj_dist (n + 1) s (hS.subset n hs))
    calc ENNReal.ofReal (w (n + 1)) * (⨅ s' ∈ S' (n + 1), d t s')
        ≤ ENNReal.ofReal (w (n + 1)) * (2 * (⨅ s ∈ S n, d t s) + ENNReal.ofReal (δ (n + 1))) :=
          mul_le_mul_right hdist _
      _ = ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / p)) *
            (ENNReal.ofReal (w n) * (⨅ s ∈ S n, d t s)) +
            ENNReal.ofReal (w (n + 1)) * ENNReal.ofReal (δ (n + 1)) := by
          rw [mul_add]; congr 1
          rw [hw_succ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul h2p_pos.le, ENNReal.ofReal_ofNat]
          ring
  have hδ_sum : (∑' n : ℕ, ENNReal.ofReal (w n) * ENNReal.ofReal (δ n)) = (η : ℝ≥0∞) := by
    have hterm : ∀ n, ENNReal.ofReal (w n) * ENNReal.ofReal (δ n) =
        ENNReal.ofReal ((η : ℝ) / 2) * (ENNReal.ofReal (1 / 2)) ^ n := fun n ↦ by
      rw [← ENNReal.ofReal_mul (hw_pos n).le]
      have hmul : w n * δ n = ((η : ℝ) / 2) * (1 / 2 : ℝ) ^ n := by
        dsimp only [δ]; field_simp [(hw_pos n).ne']
      rw [hmul, ENNReal.ofReal_mul (half_pos hηpos).le, ENNReal.ofReal_pow (by norm_num)]
    simp_rw [hterm]
    rw [tsum_ofReal_mul_half_pow (half_pos hηpos).le,
      show 2 * ((η : ℝ) / 2) = (η : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
  set A : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (w n) * (⨅ s ∈ S n, d t s)
  have hA0 : ENNReal.ofReal (w 0) * (⨅ s ∈ S 0, d t s) ≤ A :=
    le_tsum (fun n ↦ ENNReal.ofReal (w n) * (⨅ s ∈ S n, d t s)) 0
  have hC_split : (2 : ℝ≥0∞) + ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / p)) =
      ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p))) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    congr 1; ring
  calc (∑' n : ℕ, ENNReal.ofReal (w n) * (⨅ s' ∈ S' n, d t s'))
      = ENNReal.ofReal (w 0) * (⨅ s' ∈ S' 0, d t s') +
        ∑' n : ℕ, ENNReal.ofReal (w (n + 1)) * (⨅ s' ∈ S' (n + 1), d t s') :=
        tsum_eq_zero_add' CompleteLattice.summable
    _ ≤ (2 * (ENNReal.ofReal (w 0) * (⨅ s ∈ S 0, d t s)) +
          ENNReal.ofReal (w 0) * ENNReal.ofReal (δ 0)) +
        ∑' n : ℕ, (ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / p)) *
          (ENNReal.ofReal (w n) * (⨅ s ∈ S n, d t s)) +
          ENNReal.ofReal (w (n + 1)) * ENNReal.ofReal (δ (n + 1))) :=
        add_le_add hterm0 (tsum_le_tsum hterm_succ)
    _ = 2 * (ENNReal.ofReal (w 0) * (⨅ s ∈ S 0, d t s)) +
        ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / p)) * A +
        (ENNReal.ofReal (w 0) * ENNReal.ofReal (δ 0) +
          ∑' n : ℕ, ENNReal.ofReal (w (n + 1)) * ENNReal.ofReal (δ (n + 1))) := by
        rw [tsum_add, ENNReal.tsum_mul_left]; ring
    _ = 2 * (ENNReal.ofReal (w 0) * (⨅ s ∈ S 0, d t s)) +
        ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / p)) * A + (η : ℝ≥0∞) := by
        rw [← tsum_eq_zero_add' (f := fun n ↦ ENNReal.ofReal (w n) * ENNReal.ofReal (δ n))
          CompleteLattice.summable, hδ_sum]
    _ ≤ 2 * A + ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / p)) * A + (η : ℝ≥0∞) := by gcongr
    _ = ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p))) * A + (η : ℝ≥0∞) := by
        rw [← add_mul, hC_split]

/-- **Subset monotonicity for arbitrary subsets**: if `T₁ ⊆ T₂` and `d` is a symmetric
triangle-inequality distance on `T₂`, then `γ_p(T₁, d) ≤ 2 (1 + 2^(1/p)) · γ_p(T₂, d)` for every
`p : ℝ`. -/
theorem ennrealGamma_mono_subset {p : ℝ} {T₁ T₂ : Set α} {d : α → α → ℝ≥0∞}
    (hsub : T₁ ⊆ T₂)
    (hsymm : ∀ x ∈ T₂, ∀ y ∈ T₂, d x y = d y x)
    (htri : ∀ x ∈ T₂, ∀ y ∈ T₂, ∀ z ∈ T₂, d x z ≤ d x y + d y z) :
    ennrealGamma p T₁ d ≤
      ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p))) * ennrealGamma p T₂ d := by
  classical
  rcases T₁.eq_empty_or_nonempty with rfl | hT₁
  · simp
  have hT₂ : T₂.Nonempty := hT₁.mono hsub
  obtain ⟨y₀, hy₀⟩ := hT₁
  have hne : Nonempty α := ⟨y₀⟩
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p)))
  have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [← ennrealGamma_const_mul hCtop, ennrealGamma_of_nonempty hT₂]
  refine le_iInf₂ fun S hS ↦ ?_
  set M : ℝ≥0∞ :=
    ⨆ t ∈ T₂, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, C * d t s)
  have hM_eq : M = C * ⨆ t ∈ T₂, ∑' n : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, d t s) := by
    dsimp only [M]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun t ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [mul_biInf_finset hC0 hCtop hne, mul_left_comm]
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hηpos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  let δ : ℕ → ℝ := fun n ↦ ((η : ℝ) / 2) * (1 / 2) ^ n / (2 : ℝ) ^ ((n : ℝ) / p)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦
    div_pos (mul_pos (half_pos hηpos) (pow_pos (by norm_num) n))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hex : ∀ (n : ℕ) (s : α), ∃ y ∈ T₁, d s y ≤ (⨅ z ∈ T₁, d s z) + ENNReal.ofReal (δ n) := by
    intro n s
    by_cases htop : (⨅ z ∈ T₁, d s z) = ⊤
    · exact ⟨y₀, hy₀, by simp [htop]⟩
    · have hlt : (⨅ z ∈ T₁, d s z) < (⨅ z ∈ T₁, d s z) + ENNReal.ofReal (δ n) :=
        ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr (hδ_pos n)).ne'
      obtain ⟨y, hy⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hyT₁, hdy⟩ := iInf_lt_iff.mp hy
      exact ⟨y, hyT₁, hdy.le⟩
  let π : ℕ → α → α := fun n s ↦ (hex n s).choose
  have hπ_mem : ∀ n s, π n s ∈ T₁ := fun n s ↦ (hex n s).choose_spec.1
  have hπ_le : ∀ n s, d s (π n s) ≤ (⨅ z ∈ T₁, d s z) + ENNReal.ofReal (δ n) :=
    fun n s ↦ (hex n s).choose_spec.2
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS.card_zero
  let S' : ℕ → Finset α := nestedUnionSeq (π 0 s₀) (fun k ↦ (S (k - 1)).image (π k))
  have hS'_admissible : IsAdmissibleSeq T₁ S' := by
    refine nestedUnionSeq_isAdmissibleSeq (hπ_mem 0 s₀) (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [Finset.coe_image]
      rintro _ ⟨s, _, rfl⟩
      exact hπ_mem (n + 1) s
    · simpa using Finset.card_image_le.trans (hS.card_le n)
  refine (ennrealGamma_le_of_isAdmissibleSeq hS'_admissible).trans (iSup₂_le fun t ht ↦ ?_)
  refine (ennrealGamma_mono_subset_tsum_le hsub hsymm htri hS hs₀ hη hπ_mem hπ_le ht).trans ?_
  rw [hM_eq]
  gcongr
  exact le_iSup₂_of_le t (hsub ht) le_rfl

theorem gammaFunctional_mono_subset {p : ℝ} {T₁ T₂ : Set α} {d : α → α → ℝ}
    (hsub : T₁ ⊆ T₂)
    (hnonneg : ∀ x ∈ T₂, ∀ y ∈ T₂, 0 ≤ d x y)
    (hsymm : ∀ x ∈ T₂, ∀ y ∈ T₂, d x y = d y x)
    (htri : ∀ x ∈ T₂, ∀ y ∈ T₂, ∀ z ∈ T₂, d x z ≤ d x y + d y z)
    (hfin : ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤) :
    gammaFunctional p T₁ d ≤ (2 * (1 + (2 : ℝ) ^ (1 / p))) * gammaFunctional p T₂ d := by
  rw [gammaFunctional_def, gammaFunctional_def]
  have hCnonneg : 0 ≤ 2 * (1 + (2 : ℝ) ^ (1 / p)) := by positivity
  have hle : ennrealGamma p T₁ (fun x y ↦ ENNReal.ofReal (d x y)) ≤
      ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p))) *
        ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y)) := by
    refine ennrealGamma_mono_subset hsub (fun x hx y hy ↦ by rw [hsymm x hx y hy])
      (fun x hx y hy z hz ↦ ?_)
    calc ENNReal.ofReal (d x z)
        ≤ ENNReal.ofReal (d x y + d y z) := ENNReal.ofReal_le_ofReal (htri x hx y hy z hz)
      _ = ENNReal.ofReal (d x y) + ENNReal.ofReal (d y z) :=
          ENNReal.ofReal_add (hnonneg x hx y hy) (hnonneg y hy z hz)
  have htop : ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p))) *
      ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  calc (ennrealGamma p T₁ (fun x y ↦ ENNReal.ofReal (d x y))).toReal
      ≤ (ENNReal.ofReal (2 * (1 + (2 : ℝ) ^ (1 / p))) *
          ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y))).toReal :=
        ENNReal.toReal_mono htop hle
    _ = 2 * (1 + (2 : ℝ) ^ (1 / p)) *
          (ennrealGamma p T₂ (fun x y ↦ ENNReal.ofReal (d x y))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnonneg]

/-- Lipschitz pushforward bound for `ennrealGamma`: if `f : α → β` satisfies
`d₂ (f x) (f y) ≤ L * d₁ x y` on `T` with `L ≠ ⊤`, then `γ_p(f '' T, d₂) ≤ L · γ_p(T, d₁)`. -/
theorem ennrealGamma_image_le {p : ℝ} {T : Set α} {d₁ : α → α → ℝ≥0∞} {d₂ : β → β → ℝ≥0∞}
    {f : α → β} {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hf : ∀ x ∈ T, ∀ y ∈ T, d₂ (f x) (f y) ≤ L * d₁ x y) :
    ennrealGamma p (f '' T) d₂ ≤ L * ennrealGamma p T d₁ := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rw [← ennrealGamma_const_mul hL, ennrealGamma_of_nonempty hT]
  refine le_iInf₂ fun S hS ↦ ?_
  refine (ennrealGamma_le_of_isAdmissibleSeq (hS.image f)).trans ?_
  refine iSup₂_le ?_
  rintro _ ⟨t, ht, rfl⟩
  refine le_trans ?_ (le_iSup₂_of_le t ht le_rfl)
  refine tsum_le_tsum fun n ↦ mul_le_mul_right ?_ _
  refine le_iInf₂ fun s hs ↦ ?_
  exact (iInf₂_le (f s) (Finset.mem_image_of_mem f hs)).trans (hf t ht s (hS.subset n hs))

theorem gammaFunctional_image_le {p : ℝ} {T : Set α} {d₁ : α → α → ℝ} {d₂ : β → β → ℝ}
    {f : α → β} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ T, ∀ y ∈ T, d₂ (f x) (f y) ≤ L * d₁ x y)
    (hfin : ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d₁ x y)) ≠ ⊤) :
    gammaFunctional p (f '' T) d₂ ≤ L * gammaFunctional p T d₁ := by
  rw [gammaFunctional_def, gammaFunctional_def]
  have hle : ennrealGamma p (f '' T) (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≤
      ENNReal.ofReal L * ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d₁ x y)) := by
    refine ennrealGamma_image_le ENNReal.ofReal_ne_top fun x hx y hy ↦ ?_
    rw [← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (hf x hx y hy)
  calc (ennrealGamma p (f '' T) (fun x y ↦ ENNReal.ofReal (d₂ x y))).toReal
      ≤ (ENNReal.ofReal L * ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d₁ x y))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
    _ = L * (ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d₁ x y))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL]

/-- Isometric invariance of `ennrealGamma`: if `d₂ (f x) (f y) = d₁ x y` for all `x, y ∈ T`, then
`γ_p(f '' T, d₂) = γ_p(T, d₁)`. -/
theorem ennrealGamma_image_of_dist_eq {p : ℝ} {T : Set α} {d₁ : α → α → ℝ≥0∞}
    {d₂ : β → β → ℝ≥0∞} {f : α → β}
    (hf : ∀ x ∈ T, ∀ y ∈ T, d₂ (f x) (f y) = d₁ x y) :
    ennrealGamma p (f '' T) d₂ = ennrealGamma p T d₁ := by
  classical
  apply le_antisymm
  · simpa using ennrealGamma_image_le (L := 1) (by simp) fun x hx y hy ↦ by
      rw [one_mul, hf x hx y hy]
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    obtain ⟨t₀, ht₀⟩ := hT
    let g : β → α := fun y ↦ if hy : y ∈ f '' T then hy.choose else t₀
    have hg_mem : ∀ y ∈ f '' T, g y ∈ T := fun y hy ↦ by
      simp only [g, hy, ↓reduceDIte]
      exact hy.choose_spec.1
    have hfg : ∀ y ∈ f '' T, f (g y) = y := fun y hy ↦ by
      simp only [g, hy, ↓reduceDIte]
      exact hy.choose_spec.2
    have hTimg : (f '' T).Nonempty := ⟨f t₀, Set.mem_image_of_mem f ht₀⟩
    rw [ennrealGamma_of_nonempty hTimg]
    refine le_iInf₂ fun S' hS' ↦ ?_
    have hS : IsAdmissibleSeq T (fun n ↦ (S' n).image g) := by
      refine (hS'.image g).mono_set ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hg_mem y hy
    refine (ennrealGamma_le_of_isAdmissibleSeq hS).trans ?_
    refine iSup₂_le fun t ht ↦ ?_
    refine le_trans ?_ (le_iSup₂_of_le (f t) (Set.mem_image_of_mem f ht) le_rfl)
    refine tsum_le_tsum fun n ↦ mul_le_mul_right ?_ _
    refine le_iInf₂ fun y hy ↦ ?_
    have hyT : y ∈ f '' T := hS'.subset n hy
    refine (iInf₂_le (g y) (Finset.mem_image_of_mem g hy)).trans ?_
    rw [← hf t ht (g y) (hg_mem y hyT), hfg y hyT]

theorem gammaFunctional_image_of_dist_eq {p : ℝ} {T : Set α} {d₁ : α → α → ℝ}
    {d₂ : β → β → ℝ} {f : α → β}
    (hf : ∀ x ∈ T, ∀ y ∈ T, d₂ (f x) (f y) = d₁ x y) :
    gammaFunctional p (f '' T) d₂ = gammaFunctional p T d₁ := by
  rw [gammaFunctional_def, gammaFunctional_def,
    ennrealGamma_image_of_dist_eq fun x hx y hy ↦ by rw [hf x hx y hy]]

end GammaFunctional

section FiniteSetBounds

variable {α : Type*}

private lemma pow_two_pow_ge (m : ℕ) : m ≤ 2 ^ (2 ^ m) :=
  (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le)

/-- For any finite set `T` and distance `d` vanishing on the diagonal of `T`, `ennrealGamma p T d`
is finite for every `p : ℝ`. -/
theorem ennrealGamma_finset_ne_top (p : ℝ) (T : Finset α) {d : α → α → ℝ}
    (hdiag : ∀ x ∈ T, d x x = 0) :
    ennrealGamma p (T : Set α) (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤ := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨t₀, ht₀⟩ := hT
  let K : ℕ := T.card + 1
  have hK_card : T.card ≤ 2 ^ (2 ^ K) :=
    (Nat.le_succ T.card).trans (pow_two_pow_ge K)
  let S : ℕ → Finset α := fun n ↦ if n < K then {t₀} else T
  have hS : IsAdmissibleSeq (T : Set α) S := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
    · dsimp only [S]
      split_ifs
      · simp [ht₀]
      · exact Subset.rfl
    · dsimp only [S]
      split_ifs with h1 h2 h2
      · exact Subset.rfl
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        rwa [hx]
      · omega
      · exact Subset.rfl
    · simp [S, K]
    · dsimp only [S]
      split_ifs with hn
      · rw [Finset.card_singleton]
        exact Nat.one_le_pow _ _ (by decide)
      · exact hK_card.trans (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))
  let D : ℝ := T.sup' ⟨t₀, ht₀⟩ (fun t ↦ max (d t t₀) 0)
  let B : ℝ≥0∞ := ∑ n ∈ Finset.range K,
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * ENNReal.ofReal D
  have hB_ne_top : B ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hB_ne_top
    (ennrealGamma_le_of_isAdmissibleSeq_le hS fun t ht ↦ ?_)
  have ht' : t ∈ T := ht
  have hvanish : ∀ n ∉ Finset.range K,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ s ∈ S n, ENNReal.ofReal (d t s)) = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hSn : S n = T := by simp [S, hn]
    rw [hSn]
    have hinf : (⨅ s ∈ T, ENNReal.ofReal (d t s)) = 0 :=
      le_antisymm ((iInf₂_le t ht').trans (by simp [hdiag t ht'])) zero_le
    rw [hinf, mul_zero]
  rw [tsum_eq_sum hvanish]
  refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_right ?_ _
  rw [Finset.mem_range] at hn
  have hSn : S n = {t₀} := by simp [S, hn]
  rw [hSn]
  refine (iInf₂_le t₀ (Finset.mem_singleton_self t₀)).trans ?_
  have hleD : d t t₀ ≤ D :=
    (le_max_left _ _).trans (Finset.le_sup' (f := fun x ↦ max (d x t₀) 0) ht')
  exact ENNReal.ofReal_le_ofReal hleD

/-- Near-optimal admissible sequence extraction: whenever `T` is nonempty and `ennrealGamma p T d`
is finite, for every `ε > 0` there exists an admissible sequence `S` for `T` whose chaining sum at
every `t ∈ T` is at most `gammaFunctional p T d + ε`. -/
theorem exists_isAdmissibleSeq_tsum_le {p : ℝ} {T : Set α} (hT : T.Nonempty) {d : α → α → ℝ}
    (hfin : ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ → Finset α, IsAdmissibleSeq T S ∧
      ∀ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
          (⨅ s ∈ S n, ENNReal.ofReal (d t s)) ≤
        ENNReal.ofReal (gammaFunctional p T d + ε) := by
  have hlt : ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y)) <
      ENNReal.ofReal (gammaFunctional p T d + ε) := by
    rw [ENNReal.ofReal_add (gammaFunctional_nonneg p T d) hε.le, gammaFunctional_def,
      ENNReal.ofReal_toReal hfin]
    exact ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hε).ne'
  rw [ennrealGamma_of_nonempty hT] at hlt
  obtain ⟨S, hS_lt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hS, hsup_lt⟩ := iInf_lt_iff.mp hS_lt
  exact ⟨S, hS, fun t ht ↦ (le_iSup₂_of_le t ht le_rfl).trans hsup_lt.le⟩

/-- Diameter lower bound: for any symmetric triangle-inequality distance `d` on `T` and any
`s, t ∈ T`, `d s t ≤ 2 · ennrealGamma p T d`. -/
theorem dist_le_two_mul_ennrealGamma {p : ℝ} {T : Set α} {d : α → α → ℝ≥0∞}
    (hsymm : ∀ x ∈ T, ∀ y ∈ T, d x y = d y x)
    (htri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d x z ≤ d x y + d y z)
    {s t : α} (hs : s ∈ T) (ht : t ∈ T) :
    d s t ≤ 2 * ennrealGamma p T d := by
  have hT : T.Nonempty := ⟨s, hs⟩
  rw [← ennrealGamma_const_mul (c := (2 : ℝ≥0∞)) (by simp), ennrealGamma_of_nonempty hT]
  refine le_iInf₂ fun S hS ↦ ?_
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS.card_zero
  have hs₀T : s₀ ∈ T := hS.subset 0 (by simp [hs₀])
  have hle : ∀ x ∈ T, 2 * d x s₀ ≤
      ⨆ u ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ y ∈ S n, 2 * d u y) := by
    intro x hx
    refine le_trans ?_ (le_iSup₂_of_le x hx le_rfl)
    refine le_trans ?_ (le_tsum _ 0)
    simp [hs₀]
  have h1 : d s s₀ + d t s₀ ≤
      ⨆ u ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) * (⨅ y ∈ S n, 2 * d u y) := by
    have hmax := max_le (hle s hs) (hle t ht)
    have hadd : d s s₀ + d t s₀ ≤ max (2 * d s s₀) (2 * d t s₀) := by
      rcases le_total (d s s₀) (d t s₀) with hst | hts
      · exact (add_le_add_left hst _).trans (by rw [← two_mul]; exact le_max_right _ _)
      · exact (add_le_add_right hts _).trans (by rw [← two_mul]; exact le_max_left _ _)
    exact hadd.trans hmax
  calc d s t ≤ d s s₀ + d s₀ t := htri s hs s₀ hs₀T t ht
    _ = d s s₀ + d t s₀ := by rw [hsymm s₀ hs₀T t ht]
    _ ≤ _ := h1

/-- Diameter lower bound for `gammaFunctional`: for any symmetric triangle-inequality distance `d`
on `T` with finite `ennrealGamma`, `d s t ≤ 2 · gammaFunctional p T d` for all `s, t ∈ T`. -/
theorem dist_le_two_mul_gammaFunctional {p : ℝ} {T : Set α} {d : α → α → ℝ}
    (hnonneg : ∀ x ∈ T, ∀ y ∈ T, 0 ≤ d x y)
    (hsymm : ∀ x ∈ T, ∀ y ∈ T, d x y = d y x)
    (htri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d x z ≤ d x y + d y z)
    (hfin : ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤)
    {s t : α} (hs : s ∈ T) (ht : t ∈ T) :
    d s t ≤ 2 * gammaFunctional p T d := by
  have hle : ENNReal.ofReal (d s t) ≤
      2 * ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y)) := by
    refine dist_le_two_mul_ennrealGamma (d := fun x y ↦ ENNReal.ofReal (d x y))
      (fun x hx y hy ↦ by rw [hsymm x hx y hy])
      (fun x hx y hy z hz ↦ ?_) hs ht
    calc ENNReal.ofReal (d x z)
        ≤ ENNReal.ofReal (d x y + d y z) := ENNReal.ofReal_le_ofReal (htri x hx y hy z hz)
      _ = ENNReal.ofReal (d x y) + ENNReal.ofReal (d y z) :=
          ENNReal.ofReal_add (hnonneg x hx y hy) (hnonneg y hy z hz)
  have h2top : (2 : ℝ≥0∞) * ennrealGamma p T (fun x y ↦ ENNReal.ofReal (d x y)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hfin
  have hreal := ENNReal.toReal_mono h2top hle
  rw [ENNReal.toReal_ofReal (hnonneg s hs t ht), ENNReal.toReal_mul] at hreal
  simpa [gammaFunctional_def] using hreal

/-- On any finite set `T` of cardinality at most `1` with `d x x = 0` on `T`, `γ_1(T, d) = 0`. -/
theorem ennrealGamma_one_finset_of_card_le_one (T : Finset α) {d : α → α → ℝ}
    (hcard : T.card ≤ 1) (hdiag : ∀ x ∈ T, d x x = 0) :
    ennrealGamma 1 (T : Set α) (fun x y ↦ ENNReal.ofReal (d x y)) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, ennrealGamma_empty]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, ennrealGamma_singleton]
    simp [hdiag x (Finset.mem_singleton_self x)]

theorem gammaFunctional_one_finset_of_card_le_one (T : Finset α) {d : α → α → ℝ}
    (hcard : T.card ≤ 1) (hdiag : ∀ x ∈ T, d x x = 0) :
    gammaFunctional 1 (T : Set α) d = 0 := by
  rw [gammaFunctional_def, ennrealGamma_one_finset_of_card_le_one T hcard hdiag]
  simp

/-- **Finite-set `γ_1` bound**: for a finite set `T` with `2 ≤ T.card` and a distance `d` bounded
by `D ≥ 0` on `T` and vanishing on the diagonal, `γ_1(T, d) ≤ 4 · D · log |T|`. -/
theorem ennrealGamma_one_finset_le (T : Finset α) {D : ℝ} (hD : 0 ≤ D) {d : α → α → ℝ}
    (hcard : 2 ≤ T.card) (hdiag : ∀ x ∈ T, d x x = 0)
    (hbound : ∀ x ∈ T, ∀ y ∈ T, d x y ≤ D) :
    ennrealGamma 1 (T : Set α) (fun x y ↦ ENNReal.ofReal (d x y)) ≤
      ENNReal.ofReal (4 * D * Real.log (T.card : ℝ)) := by
  classical
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t₀, ht₀⟩ := hT
  have hexK : ∃ k : ℕ, 1 ≤ k ∧ T.card ≤ 2 ^ (2 ^ k) :=
    ⟨T.card, by omega, pow_two_pow_ge T.card⟩
  let K : ℕ := Nat.find hexK
  have hK_spec : 1 ≤ K ∧ T.card ≤ 2 ^ (2 ^ K) := Nat.find_spec hexK
  let S : ℕ → Finset α := fun n ↦ if n < K then {t₀} else T
  have hS : IsAdmissibleSeq (T : Set α) S := by
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
    · dsimp only [S]
      split_ifs
      · simp [ht₀]
      · exact Subset.rfl
    · dsimp only [S]
      split_ifs with h1 h2 h2
      · exact Subset.rfl
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        rwa [hx]
      · omega
      · exact Subset.rfl
    · have h0K : 0 < K := Nat.lt_of_lt_of_le zero_lt_one hK_spec.1
      simp [S, h0K]
    · dsimp only [S]
      split_ifs with hn
      · rw [Finset.card_singleton]
        exact Nat.one_le_pow _ _ (by decide)
      · exact hK_spec.2.trans (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))
  have hlog2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hK_log : ((2 ^ K - 1 : ℕ) : ℝ) ≤ 4 * Real.log (T.card : ℝ) := by
    by_cases hK1 : K = 1
    · rw [hK1]
      norm_num
      have hle : Real.log 2 ≤ Real.log (T.card : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hcard)
      linarith
    · have hK2 : 2 ≤ K := by omega
      have hpred_lt : 2 ^ (2 ^ (K - 1)) < T.card := by
        by_contra hle
        push Not at hle
        have hmin := Nat.find_min hexK (Nat.sub_lt (by omega) zero_lt_one)
        exact hmin ⟨by omega, hle⟩
      have hpred_real : ((2 : ℝ) ^ (2 ^ (K - 1))) < (T.card : ℝ) := by exact_mod_cast hpred_lt
      have hlog_lt : (2 ^ (K - 1) : ℝ) * Real.log 2 < Real.log (T.card : ℝ) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (K - 1)) := by positivity
        have h := Real.log_lt_log hpos hpred_real
        rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at h
      have hpowK : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_spec.1, pow_succ']
      have h1 : ((2 ^ K - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by
        have hle : 2 ^ K - 1 ≤ 2 ^ K := Nat.sub_le _ _
        exact_mod_cast hle
      have h2 : (2 : ℝ) ^ K < 4 * ((2 : ℝ) ^ (K - 1) * Real.log 2) := by
        rw [hpowK]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (K - 1) := by positivity
        nlinarith
      linarith
  refine ennrealGamma_le_of_isAdmissibleSeq_le hS fun t ht ↦ ?_
  have ht' : t ∈ T := ht
  have hvanish : ∀ n ∉ Finset.range K,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) * (⨅ s ∈ S n, ENNReal.ofReal (d t s)) = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hSn : S n = T := by simp [S, hn]
    rw [hSn]
    have hinf : (⨅ s ∈ T, ENNReal.ofReal (d t s)) = 0 :=
      le_antisymm ((iInf₂_le t ht').trans (by simp [hdiag t ht'])) zero_le
    rw [hinf, mul_zero]
  rw [tsum_eq_sum hvanish]
  calc ∑ n ∈ Finset.range K,
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) * (⨅ s ∈ S n, ENNReal.ofReal (d t s))
      ≤ ∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ n * D) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Finset.mem_range] at hn
        have hSn : S n = {t₀} := by simp [S, hn]
        rw [hSn, div_one, Real.rpow_natCast, ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_right ?_ _
        exact (iInf₂_le t₀ (Finset.mem_singleton_self t₀)).trans
          (ENNReal.ofReal_le_ofReal (hbound t ht' t₀ ht₀))
    _ = ENNReal.ofReal (∑ n ∈ Finset.range K, (2 : ℝ) ^ n * D) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity).symm
    _ = ENNReal.ofReal (((2 ^ K - 1 : ℕ) : ℝ) * D) := by
        rw [← Finset.sum_mul]
        congr 2
        have hgeom : ∑ n ∈ Finset.range K, (2 : ℕ) ^ n = 2 ^ K - 1 := by
          have := Nat.geomSum_eq (by decide : 2 ≤ 2) K
          simpa using this
        have hcast : (∑ n ∈ Finset.range K, (2 : ℝ) ^ n) =
            ((∑ n ∈ Finset.range K, 2 ^ n : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast, hgeom]
    _ ≤ ENNReal.ofReal (4 * D * Real.log (T.card : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith

theorem gammaFunctional_one_finset_le (T : Finset α) {D : ℝ} (hD : 0 ≤ D) {d : α → α → ℝ}
    (hcard : 2 ≤ T.card) (hdiag : ∀ x ∈ T, d x x = 0)
    (hbound : ∀ x ∈ T, ∀ y ∈ T, d x y ≤ D) :
    gammaFunctional 1 (T : Set α) d ≤ 4 * D * Real.log (T.card : ℝ) := by
  rw [gammaFunctional_def]
  have hlog : 0 ≤ Real.log (T.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hcard))
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (ennrealGamma_one_finset_le T hD hcard hdiag hbound)

end FiniteSetBounds

section VolumetricBound

private lemma two_mul_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases j with _ | j
    · decide
    · rw [pow_succ, mul_two]
      have h2 : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega

private lemma nestedUnionSeq_mem_zero {α : Type*} [DecidableEq α] (x₀ : α) (A : ℕ → Finset α)
    (n : ℕ) : x₀ ∈ nestedUnionSeq x₀ A n := by
  induction n with
  | zero => simp [nestedUnionSeq]
  | succ n ih => exact Finset.mem_union_left _ ih

private lemma nestedUnionSeq_subset_succ {α : Type*} [DecidableEq α] (x₀ : α) (A : ℕ → Finset α)
    (n : ℕ) : A (n + 1) ⊆ nestedUnionSeq x₀ A (n + 1) :=
  Finset.subset_union_right

private lemma ratio_two_pow_le (j : ℕ) : (2 : ℝ) ^ j / (2 : ℝ) ^ (2 ^ j) ≤ (1 / 2 : ℝ) ^ j := by
  rw [one_div, inv_pow, div_le_iff₀ (by positivity)]
  have hle : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 ^ j) :=
    pow_le_pow_right₀ (by norm_num) (two_mul_le_two_pow j)
  have hinv : (2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ (2 * j) := by
    rw [two_mul, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  calc (2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ (2 * j) := hinv
    _ ≤ ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ (2 ^ j) := by gcongr

private lemma volumetric_head_bound {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 ≤ r) {d K : ℕ} (hK_lt : 2 ^ K < 4 * d)
    {T : Set E} (hT : T ⊆ Metric.closedBall (0 : E) r) {t₀ t : E} (ht₀ : t₀ ∈ T) (ht : t ∈ T)
    {S : ℕ → Finset E} (hSt₀ : ∀ n, t₀ ∈ S n) :
    (∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) *
        (⨅ s ∈ S n, ENNReal.ofReal ‖t - s‖)) ≤
      ENNReal.ofReal (8 * r * (d : ℝ)) := by
  have hnorm : ‖t - t₀‖ ≤ 2 * r := by
    have ht1 : ‖t‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hT ht
    have ht2 : ‖t₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hT ht₀
    calc ‖t - t₀‖ ≤ ‖t‖ + ‖t₀‖ := norm_sub_le t t₀
      _ ≤ r + r := add_le_add ht1 ht2
      _ = 2 * r := by ring
  calc ∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) *
          (⨅ s ∈ S n, ENNReal.ofReal ‖t - s‖)
      ≤ ∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ n * (2 * r)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [div_one, Real.rpow_natCast, ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_right ?_ _
        exact (iInf₂_le t₀ (hSt₀ n)).trans (ENNReal.ofReal_le_ofReal hnorm)
    _ = ENNReal.ofReal (∑ n ∈ Finset.range K, (2 : ℝ) ^ n * (2 * r)) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal (8 * r * (d : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul]
        have hgeom : (∑ n ∈ Finset.range K, (2 : ℝ) ^ n) = ((2 ^ K - 1 : ℕ) : ℝ) := by
          have h := Nat.geomSum_eq (by decide : 2 ≤ 2) K
          have hcast : (∑ n ∈ Finset.range K, (2 : ℝ) ^ n) =
              ((∑ n ∈ Finset.range K, 2 ^ n : ℕ) : ℝ) := by push_cast; rfl
          rw [hcast]
          simpa using congrArg (Nat.cast (R := ℝ)) h
        rw [hgeom]
        have hle : ((2 ^ K - 1 : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by
          have : 2 ^ K - 1 ≤ 4 * d := by omega
          exact_mod_cast this
        nlinarith

private lemma volumetric_exists_cover_nets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr_pos : 0 < r) {K : ℕ} (hd_pos : 0 < Module.finrank ℝ E)
    (hK_pred_ge : Module.finrank ℝ E ≤ 2 ^ (K - 1))
    {T : Set E} (hT : T ⊆ Metric.closedBall (0 : E) r) :
    ∃ N : ℕ → Finset E, (∀ n, (N n : Set E) ⊆ T) ∧
      (∀ n, (N (n + 1)).card ≤ 2 ^ (2 ^ n)) ∧
      (∀ n, K ≤ n → ∀ t ∈ T,
        ∃ s ∈ N n, ‖t - s‖ ≤ 2 * r / ((2 : ℝ) ^ (2 ^ (n - 1) / Module.finrank ℝ E) - 1)) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  let m : ℕ → ℕ := fun n ↦ 2 ^ (n - 1) / d
  have hm_ge_one : ∀ n, K ≤ n → 1 ≤ m n := fun n hn ↦
    Nat.div_pos (hK_pred_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))) hd_pos
  have hm_mul_le : ∀ n, m n * d ≤ 2 ^ (n - 1) := fun n ↦ Nat.div_mul_le_self _ _
  let ε : ℕ → ℝ := fun n ↦ 2 * r / ((2 : ℝ) ^ (m n) - 1)
  have hε_pos : ∀ n, K ≤ n → 0 < ε n := fun n hn ↦ by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m n) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (m n) := pow_le_pow_right₀ (by norm_num) (hm_ge_one n hn)
    exact div_pos (by positivity) (by linarith)
  have hcov : ∀ n (hn : K ≤ n), ∃ N : Finset E, (N : Set E) ⊆ T ∧
      Metric.IsCover (⟨ε n, (hε_pos n hn).le⟩ : ℝ≥0) T (N : Set E) ∧
      N.card ≤ 2 ^ (2 ^ (n - 1)) := by
    intro n hn
    let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
    let ε_nn : ℝ≥0 := ⟨ε n, (hε_pos n hn).le⟩
    have hε_ne : ε_nn ≠ 0 := by
      intro h0
      have : ε n = 0 := congrArg NNReal.toReal h0
      linarith [hε_pos n hn]
    have hT' : T ⊆ Metric.closedBall (0 : E) (r_nn : ℝ) := hT
    obtain ⟨N, hNT, hNcov, hNcard⟩ :=
      TauCeti.exists_finset_isCover_of_subset_closedBall hε_ne hT'
    refine ⟨N, hNT, hNcov, ?_⟩
    have h1 : (1 + 2 * (r_nn : ℝ) / (ε_nn : ℝ)) = (2 : ℝ) ^ (m n) := by
      change 1 + 2 * r / (2 * r / ((2 : ℝ) ^ (m n) - 1)) = (2 : ℝ) ^ (m n)
      have hden : (2 : ℝ) ^ (m n) - 1 ≠ 0 := by
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m n) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ (m n) := pow_le_pow_right₀ (by norm_num) (hm_ge_one n hn)
        linarith
      field_simp [hr_pos.ne', hden]; ring
    have hcard_real : (N.card : ℝ) ≤ ((2 ^ (2 ^ (n - 1)) : ℕ) : ℝ) := by
      calc (N.card : ℝ)
          ≤ (1 + 2 * (r_nn : ℝ) / (ε_nn : ℝ)) ^ d := hNcard
        _ = ((2 : ℝ) ^ (m n)) ^ d := by rw [h1]
        _ = (2 : ℝ) ^ (m n * d) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (2 ^ (n - 1)) := pow_le_pow_right₀ (by norm_num) (hm_mul_le n)
        _ = ((2 ^ (2 ^ (n - 1)) : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hcard_real
  refine ⟨fun n ↦ if hn : K ≤ n then (hcov n hn).choose else ∅, ?_, ?_, ?_⟩
  · intro n; dsimp only; split_ifs with hn
    · exact (hcov n hn).choose_spec.1
    · simp
  · intro n; dsimp only; split_ifs with hn
    · simpa using (hcov (n + 1) hn).choose_spec.2.2
    · simp
  · intro n hn t ht
    let ε_nn : ℝ≥0 := ⟨ε n, (hε_pos n hn).le⟩
    have hc : Metric.IsCover ε_nn T ((if h : K ≤ n then (hcov n h).choose else ∅ : Finset E) :
        Set E) := by
      simp only [hn, ↓reduceDIte]
      exact (hcov n hn).choose_spec.2.1
    obtain ⟨s, hs, hdist⟩ := hc ht
    refine ⟨s, hs, ?_⟩
    have hed : edist t s ≤ (ε_nn : ℝ≥0∞) := hdist
    rw [edist_dist, dist_eq_norm] at hed
    have hle := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hed
    rwa [ENNReal.coe_toReal] at hle

private lemma volumetric_tail_bound {E : Type*} [NormedAddCommGroup E] [DecidableEq E]
    {r : ℝ} (hr_pos : 0 < r) {d K : ℕ} (hd_pos : 0 < d) (hK_pos : 1 ≤ K)
    (hK_pred_ge : d ≤ 2 ^ (K - 1)) (hK_lt_4d : 2 ^ K < 4 * d)
    {T : Set E} (t₀ : E) {t : E} (ht : t ∈ T) {N : ℕ → Finset E}
    (hN_cov : ∀ n, K ≤ n → ∀ x ∈ T,
      ∃ s ∈ N n, ‖x - s‖ ≤ 2 * r / ((2 : ℝ) ^ (2 ^ (n - 1) / d) - 1)) :
    (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 1)) *
        (⨅ s ∈ nestedUnionSeq t₀ N (K + j), ENNReal.ofReal ‖t - s‖)) ≤
      ENNReal.ofReal (32 * r * (d : ℝ)) := by
  let m : ℕ → ℕ := fun n ↦ 2 ^ (n - 1) / d
  let ε : ℕ → ℝ := fun n ↦ 2 * r / ((2 : ℝ) ^ (m n) - 1)
  have hm_ge_one : ∀ n, K ≤ n → 1 ≤ m n := fun n hn ↦
    Nat.div_pos (hK_pred_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))) hd_pos
  have hε_pos : ∀ n, K ≤ n → 0 < ε n := fun n hn ↦ by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (m n) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (m n) := pow_le_pow_right₀ (by norm_num) (hm_ge_one n hn)
    exact div_pos (by positivity) (by linarith)
  have hterm : ∀ j : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 1)) *
          (⨅ s ∈ nestedUnionSeq t₀ N (K + j), ENNReal.ofReal ‖t - s‖) ≤
        ENNReal.ofReal (16 * r * (d : ℝ)) * (ENNReal.ofReal (1 / 2)) ^ j := by
    intro j
    have hKj : K ≤ K + j := Nat.le_add_right K j
    obtain ⟨s, hsN, hts⟩ := hN_cov (K + j) hKj t ht
    have hsS : s ∈ nestedUnionSeq t₀ N (K + j) := by
      have hpos : 1 ≤ K + j := le_trans hK_pos hKj
      rw [← Nat.sub_add_cancel hpos] at hsN ⊢
      exact nestedUnionSeq_subset_succ t₀ N _ hsN
    have hm_ge : 2 ^ j ≤ m (K + j) := by
      refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
      have h1 : K + j - 1 = (K - 1) + j := by omega
      rw [h1, pow_add, mul_comm]
      exact Nat.mul_le_mul_right (2 ^ j) hK_pred_ge
    have hε_le : ε (K + j) ≤ 4 * r / (2 : ℝ) ^ (2 ^ j) := by
      dsimp only [ε]
      have hpow_ge : (2 : ℝ) ^ (2 ^ j) ≤ (2 : ℝ) ^ (m (K + j)) :=
        pow_le_pow_right₀ (by norm_num) hm_ge
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m (K + j)) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (m (K + j)) := pow_le_pow_right₀ (by norm_num) (hm_ge_one (K + j) hKj)
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have h2K_le : ((2 : ℝ) ^ (K + j)) ≤ 4 * (d : ℝ) * (2 : ℝ) ^ j := by
      rw [pow_add]
      have hK_real : (2 : ℝ) ^ K ≤ 4 * (d : ℝ) := by exact_mod_cast hK_lt_4d.le
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
    have hprod : (2 : ℝ) ^ (K + j) * ‖t - s‖ ≤ 16 * r * (d : ℝ) * (1 / 2 : ℝ) ^ j := by
      calc (2 : ℝ) ^ (K + j) * ‖t - s‖
          ≤ (2 : ℝ) ^ (K + j) * ε (K + j) := mul_le_mul_of_nonneg_left hts (by positivity)
        _ ≤ (4 * (d : ℝ) * (2 : ℝ) ^ j) * (4 * r / (2 : ℝ) ^ (2 ^ j)) :=
            mul_le_mul h2K_le hε_le (hε_pos (K + j) hKj).le (by positivity)
        _ = 16 * r * (d : ℝ) * ((2 : ℝ) ^ j / (2 : ℝ) ^ (2 ^ j)) := by ring
        _ ≤ 16 * r * (d : ℝ) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (ratio_two_pow_le j) (by positivity)
    rw [div_one, Real.rpow_natCast, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal ((2 : ℝ) ^ (K + j)) *
            (⨅ s' ∈ nestedUnionSeq t₀ N (K + j), ENNReal.ofReal ‖t - s'‖)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (K + j)) * ENNReal.ofReal ‖t - s‖ :=
          mul_le_mul_right (iInf₂_le s hsS) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (K + j) * ‖t - s‖) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (16 * r * (d : ℝ) * (1 / 2 : ℝ) ^ j) :=
          ENNReal.ofReal_le_ofReal hprod
  calc (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 1)) *
          (⨅ s ∈ nestedUnionSeq t₀ N (K + j), ENNReal.ofReal ‖t - s‖))
      ≤ ∑' j : ℕ, ENNReal.ofReal (16 * r * (d : ℝ)) * (ENNReal.ofReal (1 / 2)) ^ j :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (2 * (16 * r * (d : ℝ))) := tsum_ofReal_mul_half_pow (by positivity)
    _ = ENNReal.ofReal (32 * r * (d : ℝ)) := by congr 1; ring

/-- **Volumetric `γ_1` bound on closed balls**: in any finite-dimensional real normed space `E`,
every subset `T ⊆ Metric.closedBall 0 r` (`0 ≤ r`) satisfies
`γ_1(T, ‖· - ·‖) ≤ 40 · r · finrank ℝ E`. -/
theorem ennrealGamma_one_le_of_subset_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {T : Set E} (hT : T ⊆ Metric.closedBall (0 : E) r) :
    ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal ‖x - y‖) ≤
      ENNReal.ofReal (40 * r * (Module.finrank ℝ E : ℝ)) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  obtain ⟨t₀, ht₀⟩ := hTne
  set d : ℕ := Module.finrank ℝ E
  by_cases hd0 : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    refine ennrealGamma_le_of_isAdmissibleSeq_le (isAdmissibleSeq_const_singleton ht₀) fun t _ ↦ ?_
    have hEq : t = t₀ := Subsingleton.elim t t₀
    subst hEq
    simp
  by_cases hr0 : r = 0
  · refine ennrealGamma_le_of_isAdmissibleSeq_le (isAdmissibleSeq_const_singleton ht₀) fun t ht ↦ ?_
    have ht0 : t = 0 := by
      have h := hT ht
      rw [Metric.mem_closedBall, dist_zero_right, hr0] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg t))
    have ht₀0 : t₀ = 0 := by
      have h := hT ht₀
      rw [Metric.mem_closedBall, dist_zero_right, hr0] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg t₀))
    simp [ht0, ht₀0]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hexK : ∃ k : ℕ, 2 * d ≤ 2 ^ k := ⟨2 * d, Nat.lt_two_pow_self.le⟩
  let K : ℕ := Nat.find hexK
  have hK_ge : 2 * d ≤ 2 ^ K := Nat.find_spec hexK
  have hK_pos : 1 ≤ K := by
    by_contra h
    have hK0 : K = 0 := by omega
    rw [hK0] at hK_ge; omega
  have hK_pred_lt : 2 ^ (K - 1) < 2 * d :=
    lt_of_not_ge (Nat.find_min hexK (Nat.sub_lt hK_pos zero_lt_one))
  have hK2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
  have hK_pred_ge : d ≤ 2 ^ (K - 1) := by omega
  have hK_lt_4d : 2 ^ K < 4 * d := by omega
  obtain ⟨N, hN_sub, hN_card, hN_cov⟩ :=
    volumetric_exists_cover_nets hr_pos hd_pos hK_pred_ge hT
  let S : ℕ → Finset E := nestedUnionSeq t₀ N
  have hS_admissible : IsAdmissibleSeq T S :=
    nestedUnionSeq_isAdmissibleSeq ht₀ (fun n ↦ hN_sub (n + 1)) hN_card
  refine ennrealGamma_le_of_isAdmissibleSeq_le hS_admissible fun t ht ↦ ?_
  have hsum_split :
      (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) *
          (⨅ s ∈ S n, ENNReal.ofReal ‖t - s‖)) =
        (∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) *
          (⨅ s ∈ S n, ENNReal.ofReal ‖t - s‖)) +
        ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 1)) *
          (⨅ s ∈ S (K + j), ENNReal.ofReal ‖t - s‖) := by
    have h := Summable.sum_add_tsum_nat_add' (k := K)
      (f := fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 1)) *
        (⨅ s ∈ S n, ENNReal.ofReal ‖t - s‖)) CompleteLattice.summable
    rw [← h]; congr 1
    exact tsum_congr fun j ↦ by simp [Nat.add_comm]
  have hhead := volumetric_head_bound hr hK_lt_4d hT ht₀ ht (nestedUnionSeq_mem_zero t₀ N)
  have htail := volumetric_tail_bound hr_pos hd_pos hK_pos hK_pred_ge hK_lt_4d t₀ ht hN_cov
  rw [hsum_split]
  calc _ ≤ ENNReal.ofReal (8 * r * (d : ℝ)) + ENNReal.ofReal (32 * r * (d : ℝ)) :=
        add_le_add hhead htail
    _ = ENNReal.ofReal (40 * r * (d : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

theorem ennrealGamma_one_ne_top_of_subset_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {T : Set E} (hT : T ⊆ Metric.closedBall (0 : E) r) :
    ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal ‖x - y‖) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ennrealGamma_one_le_of_subset_closedBall hr hT)

theorem gammaFunctional_one_le_of_subset_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 ≤ r) {T : Set E} (hT : T ⊆ Metric.closedBall (0 : E) r) :
    gammaFunctional 1 T (fun x y ↦ ‖x - y‖) ≤ 40 * r * (Module.finrank ℝ E : ℝ) := by
  rw [gammaFunctional_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (ennrealGamma_one_le_of_subset_closedBall hr hT)

/-- Universal-constant existential form of the volumetric `γ_1` bound on subsets of closed balls
in finite-dimensional real normed spaces. -/
theorem exists_ennrealGamma_one_le_of_subset_closedBall :
    ∃ C > (0 : ℝ), ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (r : ℝ), 0 ≤ r → ∀ T : Set E, T ⊆ Metric.closedBall 0 r →
        ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal ‖x - y‖) ≤
          ENNReal.ofReal (C * r * (Module.finrank ℝ E : ℝ)) :=
  ⟨40, by norm_num, fun _ _ _ _ _ hr _ hT ↦ ennrealGamma_one_le_of_subset_closedBall hr hT⟩

theorem exists_gammaFunctional_one_le_of_subset_closedBall :
    ∃ C > (0 : ℝ), ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (r : ℝ), 0 ≤ r → ∀ T : Set E, T ⊆ Metric.closedBall 0 r →
        gammaFunctional 1 T (fun x y ↦ ‖x - y‖) ≤ C * r * (Module.finrank ℝ E : ℝ) :=
  ⟨40, by norm_num, fun _ _ _ _ _ hr _ hT ↦ gammaFunctional_one_le_of_subset_closedBall hr hT⟩

end VolumetricBound

section NonVacuity

/-- Non-vacuity witness: `{0, 1} ⊆ ℝ` admits an admissible sequence. -/
theorem exists_isAdmissibleSeq_pair_real :
    ∃ S : ℕ → Finset ℝ, IsAdmissibleSeq ({(0 : ℝ), 1} : Set ℝ) S :=
  ⟨fun _ ↦ {0}, isAdmissibleSeq_const_singleton (by simp)⟩

/-- Non-tautology witness: the constant empty sequence is not admissible on `{0, 1} ⊆ ℝ`. -/
theorem exists_not_isAdmissibleSeq_pair_real :
    ∃ S : ℕ → Finset ℝ, ¬ IsAdmissibleSeq ({(0 : ℝ), 1} : Set ℝ) S :=
  ⟨fun _ ↦ ∅, fun hS ↦ by simpa using hS.card_zero⟩

/-- Exact evaluation on `{0, 1} ⊆ ℝ`: `γ_p({0, 1}, dist) = 1` for every `p : ℝ`. -/
theorem ennrealGamma_pair_real_dist (p : ℝ) :
    ennrealGamma p ({(0 : ℝ), 1} : Set ℝ) (fun x y ↦ ENNReal.ofReal (dist x y)) = 1 := by
  classical
  have hTne : ({(0 : ℝ), 1} : Set ℝ).Nonempty := ⟨0, by simp⟩
  apply le_antisymm
  · let S : ℕ → Finset ℝ := fun n ↦ if n = 0 then {0} else {0, 1}
    have hS : IsAdmissibleSeq ({(0 : ℝ), 1} : Set ℝ) S := by
      refine ⟨fun n ↦ ?_, fun n ↦ ?_, by simp [S], fun n ↦ ?_⟩
      · cases n <;> simp [S]
      · cases n <;> simp [S]
      · cases n with
        | zero => simp [S]
        | succ n =>
          have hcard : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by norm_num
          simp only [S, Nat.succ_ne_zero, ↓reduceIte, hcard]
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 ^ (n + 1)) := Nat.pow_le_pow_right (by decide)
                (Nat.one_le_pow _ _ (by decide))
    refine ennrealGamma_le_of_isAdmissibleSeq_le hS fun t ht ↦ ?_
    have hvanish : ∀ n ∉ ({0} : Finset ℕ),
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / p)) *
          (⨅ s ∈ S n, ENNReal.ofReal (dist t s)) = 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      have hSn : S n = {0, 1} := by simp [S, hn0]
      have htmem : t ∈ ({0, 1} : Finset ℝ) := by simpa using ht
      rw [hSn]
      have hinf : (⨅ s ∈ ({0, 1} : Finset ℝ), ENNReal.ofReal (dist t s)) = 0 :=
        le_antisymm ((iInf₂_le t htmem).trans (by simp)) zero_le
      rw [hinf, mul_zero]
    rw [tsum_eq_sum hvanish]
    simp only [Finset.sum_singleton, Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, S, ↓reduceIte]
    rcases ht with rfl | rfl <;> simp
  · rw [ennrealGamma_of_nonempty hTne]
    refine le_iInf₂ fun S hS ↦ ?_
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS.card_zero
    have hs₀_mem : s₀ ∈ ({(0 : ℝ), 1} : Set ℝ) := hS.subset 0 (by simp [hs₀])
    rcases hs₀_mem with rfl | rfl
    · refine le_trans ?_ (le_iSup₂_of_le (1 : ℝ) (by simp) le_rfl)
      refine le_trans ?_ (le_tsum _ 0)
      simp [hs₀]
    · refine le_trans ?_ (le_iSup₂_of_le (0 : ℝ) (by simp) le_rfl)
      refine le_trans ?_ (le_tsum _ 0)
      simp [hs₀]

/-- Exact real-valued evaluation on `{0, 1} ⊆ ℝ`: `gammaFunctional p {0, 1} dist = 1`. -/
theorem gammaFunctional_pair_real_dist (p : ℝ) :
    gammaFunctional p ({(0 : ℝ), 1} : Set ℝ) dist = 1 := by
  rw [gammaFunctional_def, ennrealGamma_pair_real_dist]
  simp

end NonVacuity

end ProbabilityTheory
