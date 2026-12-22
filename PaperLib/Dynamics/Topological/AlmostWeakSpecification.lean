module

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Topology.MetricSpace.ProductBoxDimension

import Mathlib.Algebra.BigOperators.Fin

/-!
# Specification and Almost Weak Specification Properties

This module develops tempered gap functions, the specification property, and the almost weak
specification property (also called tempered specification) for discrete-time dynamical systems on
pseudometric spaces. It proves equivalence between zero-based and positive-integer-start block
formulations, convenience shadowing lemmas for arbitrary block-length sequences, invariance under
uniform equivalences and compact-space topological conjugacies, closure under Cartesian products
for both the product `max` metric and the `ℓ¹` sum metric, realization on the two-sided full shift
`(ℤ → K, Dynamics.twoSidedShift K)` equipped with the dyadically weighted metric
`∑' n : ℤ, dist (x n) (y n) / 2 ^ n.natAbs`, and nontrivial positive and negative witnesses.

## Main declarations

- `Dynamics.IsTemperedGap`: monotonicity and sublinear growth `L n / n → 0` for a gap function
  `L : ℕ → ℕ`, with constant, additive, maximum, domination, and negative (`id`) APIs.
- `Dynamics.HasGapShadowing`: `ε`-shadowing of finitely many orbit segments separated by a given
  gap function `L : ℕ → ℕ`, together with `HasGapShadowing.of_pos_blocks`,
  `HasGapShadowing.shadow_starts`, and `HasGapShadowing.shadow_blocks`.
- `Dynamics.HasSpecification`, `Dynamics.HasAlmostWeakSpecification`,
  `Dynamics.HasPeriodicSpecification`: metric specification, almost weak specification, and
  Bowen's periodic specification properties, with `HasSpecification.hasAlmostWeakSpecification`,
  `hasSpecification_iff_exists_gap`, `hasAlmostWeakSpecification_iff_pos_blocks`,
  `HasAlmostWeakSpecification.shadow_blocks`, `hasPeriodicSpecification_iff_halfOpen_le`,
  `hasPeriodicSpecification_iff_Icc`, `HasPeriodicSpecification.toHasSpecification`, and
  `HasPeriodicSpecification.dense_periodicPts`.
- `Dynamics.hasSpecification_iff_of_uniformEquiv`,
  `Dynamics.hasAlmostWeakSpecification_iff_of_uniformEquiv`,
  `Dynamics.hasPeriodicSpecification_iff_of_uniformEquiv`,
  `Dynamics.hasSpecification_iff_of_homeomorph_compactSpace`,
  `Dynamics.hasAlmostWeakSpecification_iff_of_homeomorph_compactSpace`,
  `Dynamics.hasPeriodicSpecification_iff_of_homeomorph_compactSpace`: conjugacy invariance under
  uniform equivalences and compact-space homeomorphisms.
- `Dynamics.HasSpecification.prod`, `Dynamics.HasAlmostWeakSpecification.prod`,
  `Dynamics.HasPeriodicSpecification.prod`, `Dynamics.hasSpecification_prod_sum`,
  `Dynamics.hasAlmostWeakSpecification_prod_sum`, `Dynamics.hasPeriodicSpecification_prod_sum`:
  closure under products for both the `max` and `ℓ¹` sum (`Metric.sumProdPseudoMetricSpace`)
  metrics.
- `Dynamics.shiftWeightedDist`, `Dynamics.shiftWeightedPseudoMetricSpace`,
  `Dynamics.shiftWeightedMetricSpace`, `Dynamics.hasSpecification_twoSidedShift_weighted`,
  `Dynamics.hasAlmostWeakSpecification_twoSidedShift_weighted`,
  `Dynamics.hasPeriodicSpecification_twoSidedShift_of_window`: dyadically weighted metric on
  `ℤ → K` inducing the product topology and satisfying specification whenever `K` is bounded,
  together with window-based periodic specification on `ℤ → A`.
- `Dynamics.boolDiscreteMetricSpace`, `Dynamics.hasSpecification_twoSidedShift_bool_weighted`,
  `Dynamics.hasAlmostWeakSpecification_twoSidedShift_bool_weighted`,
  `Dynamics.not_hasAlmostWeakSpecification_id`, `Dynamics.not_hasSpecification_id`: nontrivial
  positive and negative witnesses.
-/

public section

namespace Dynamics

open Filter
open scoped Topology

/-! ### Tempered gap functions -/

section TemperedGap

/-- A gap function `L : ℕ → ℕ` is tempered if it is nondecreasing and satisfies
`L n / n → 0` as `n → ∞`. -/
@[expose]
def IsTemperedGap (L : ℕ → ℕ) : Prop :=
  Monotone L ∧ Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0)

lemma isTemperedGap_def (L : ℕ → ℕ) :
    IsTemperedGap L = (Monotone L ∧ Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isTemperedGap_iff {L : ℕ → ℕ} :
    IsTemperedGap L ↔ Monotone L ∧ Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

lemma IsTemperedGap.monotone {L : ℕ → ℕ} (h : IsTemperedGap L) : Monotone L := h.1

lemma IsTemperedGap.tendsto_div {L : ℕ → ℕ} (h : IsTemperedGap L) :
    Tendsto (fun n : ℕ ↦ (L n : ℝ) / (n : ℝ)) atTop (𝓝 0) := h.2

/-- Every constant gap function `fun _ ↦ c` is tempered. -/
theorem isTemperedGap_const (c : ℕ) : IsTemperedGap (fun _ : ℕ ↦ c) :=
  ⟨monotone_const, tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop⟩

/-- The pointwise sum of two tempered gap functions is tempered. -/
theorem IsTemperedGap.add {L₁ L₂ : ℕ → ℕ} (h₁ : IsTemperedGap L₁) (h₂ : IsTemperedGap L₂) :
    IsTemperedGap (fun n ↦ L₁ n + L₂ n) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  have hsum : Tendsto (fun n : ℕ ↦ (L₁ n : ℝ) / (n : ℝ) + (L₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using h₁.2.add h₂.2
  refine hsum.congr fun n ↦ ?_
  rw [Nat.cast_add, add_div]

/-- The pointwise maximum of two tempered gap functions is tempered. -/
theorem IsTemperedGap.max {L₁ L₂ : ℕ → ℕ} (h₁ : IsTemperedGap L₁) (h₂ : IsTemperedGap L₂) :
    IsTemperedGap (fun n ↦ Max.max (L₁ n) (L₂ n)) := by
  refine ⟨fun _ _ hab ↦ max_le_max (h₁.1 hab) (h₂.1 hab), ?_⟩
  have hmax :
      Tendsto (fun n : ℕ ↦ Max.max ((L₁ n : ℝ) / (n : ℝ)) ((L₂ n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa only [max_self] using h₁.2.max h₂.2
  refine hmax.congr fun n ↦ ?_
  rw [Nat.cast_max]
  rcases le_total (L₁ n) (L₂ n) with h | h
  · have h' : (L₁ n : ℝ) ≤ (L₂ n : ℝ) := Nat.cast_le.mpr h
    rw [max_eq_right h', max_eq_right (div_le_div_of_nonneg_right h' (Nat.cast_nonneg n))]
  · have h' : (L₂ n : ℝ) ≤ (L₁ n : ℝ) := Nat.cast_le.mpr h
    rw [max_eq_left h', max_eq_left (div_le_div_of_nonneg_right h' (Nat.cast_nonneg n))]

/-- Any nondecreasing function bounded above by a tempered gap function is tempered. -/
theorem IsTemperedGap.of_le {L₁ L₂ : ℕ → ℕ} (hmono : Monotone L₁) (hle : ∀ n, L₁ n ≤ L₂ n)
    (h₂ : IsTemperedGap L₂) : IsTemperedGap L₁ :=
  ⟨hmono, squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle n)) (Nat.cast_nonneg _)) h₂.2⟩

/-- **Negative witness**: the identity function `id : ℕ → ℕ` is not a tempered gap function. -/
theorem not_isTemperedGap_id : ¬ IsTemperedGap id := by
  intro h
  have h1 : Tendsto (fun n : ℕ ↦ ((id n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [id_eq, div_self (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h.2 h1
  norm_num at h01

end TemperedGap

/-! ### Gap shadowing, specification, and almost weak specification -/

section SpecificationDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Orbit-segment `ε`-shadowing for `f : X → X` with gap function `L : ℕ → ℕ`: every finite
collection of orbit segments `(x j)` on disjoint integer intervals `[a j, b j]` whose consecutive
gaps satisfy `b j < a (j + 1)` and `b j + L (b (j + 1) - a (j + 1)) ≤ a (j + 1)` is `ε`-shadowed
by a single point `y : X`. -/
@[expose]
def HasGapShadowing (f : X → X) (ε : ℝ) (L : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ), (∀ j : Fin k, a j ≤ b j) →
    (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
    ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j → dist (f^[i] y) (f^[i - a j] (x j)) < ε

lemma hasGapShadowing_def (f : X → X) (ε : ℝ) (L : ℕ → ℕ) :
    HasGapShadowing f ε L =
      (∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ), (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε) := rfl

@[simp, grind =]
lemma hasGapShadowing_iff {f : X → X} {ε : ℝ} {L : ℕ → ℕ} :
    HasGapShadowing f ε L ↔
      ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ), (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε := Iff.rfl

/-- Increasing the tolerance `ε` preserves `HasGapShadowing`. -/
lemma HasGapShadowing.mono_eps {f : X → X} {ε₁ ε₂ : ℝ} {L : ℕ → ℕ}
    (h : HasGapShadowing f ε₁ L) (hε : ε₁ ≤ ε₂) : HasGapShadowing f ε₂ L :=
  fun k hk x a b hab hgap ↦ let ⟨y, hy⟩ := h k hk x a b hab hgap
    ⟨y, fun j i hi1 hi2 ↦ lt_of_lt_of_le (hy j i hi1 hi2) hε⟩

/-- Enlarging the gap function `L` preserves `HasGapShadowing`. -/
lemma HasGapShadowing.mono_gap {f : X → X} {ε : ℝ} {L₁ L₂ : ℕ → ℕ}
    (h : HasGapShadowing f ε L₁) (hL : ∀ n, L₁ n ≤ L₂ n) : HasGapShadowing f ε L₂ :=
  fun k hk x a b hab hgap ↦ h k hk x a b hab fun j hj ↦
    ⟨(hgap j hj).1, le_trans (Nat.add_le_add_left (hL _) _) (hgap j hj).2⟩

/-- Positive-integer-start gap shadowing (`1 ≤ a ⟨0, hk⟩`) implies zero-based `HasGapShadowing`
without any extra assumption on `f`: shifting all endpoints up by `1` and replacing the shadowing
point `y₀` by `f y₀` absorbs the shift. -/
theorem HasGapShadowing.of_pos_blocks {f : X → X} {ε : ℝ} {L : ℕ → ℕ}
    (hpos : ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ), 1 ≤ a ⟨0, hk⟩ →
      (∀ j : Fin k, a j ≤ b j) →
      (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
        b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
      ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
        dist (f^[i] y) (f^[i - a j] (x j)) < ε) : HasGapShadowing f ε L := by
  intro k hk x a b hab hgap
  let a' : Fin k → ℕ := fun j ↦ a j + 1
  let b' : Fin k → ℕ := fun j ↦ b j + 1
  obtain ⟨y₀, hy₀⟩ := hpos k hk x a' b' (Nat.le_add_left 1 _)
    (fun j ↦ Nat.add_le_add_right (hab j) 1) (fun j hj ↦ by
      have h1 := (hgap j hj).1; have h2 := (hgap j hj).2
      have hsub : b' ⟨j + 1, hj⟩ - a' ⟨j + 1, hj⟩ = b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩ := by
        dsimp only [a', b']; omega
      refine ⟨by dsimp only [a', b']; omega, ?_⟩
      rw [hsub]; dsimp only [a', b']; omega)
  refine ⟨f y₀, fun j i hi1 hi2 ↦ ?_⟩
  have hstep := hy₀ j (i + 1) (Nat.add_le_add_right hi1 1) (Nat.add_le_add_right hi2 1)
  have hsub : i + 1 - a' j = i - a j := by dsimp only [a']; omega
  rw [hsub, Function.iterate_succ_apply] at hstep
  exact hstep

/-- Convenience shadowing theorem for arbitrary start times `s : Fin k → ℕ` and positive block
lengths `n : Fin k → ℕ` whose consecutive gaps satisfy `s j + n j + L (n (j + 1)) ≤ s (j + 1)`. -/
theorem HasGapShadowing.shadow_starts {f : X → X} {ε : ℝ} {L : ℕ → ℕ}
    (h : HasGapShadowing f ε L) (hL : Monotone L) {k : ℕ} (hk : 0 < k)
    (x : Fin k → X) (s n : Fin k → ℕ) (hn : ∀ j : Fin k, 0 < n j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      s ⟨j, Nat.lt_of_succ_lt hj⟩ + n ⟨j, Nat.lt_of_succ_lt hj⟩ + L (n ⟨j + 1, hj⟩) ≤
        s ⟨j + 1, hj⟩) :
    ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j → dist (f^[r] (f^[s j] y)) (f^[r] (x j)) < ε := by
  let a : Fin k → ℕ := s
  let b : Fin k → ℕ := fun j ↦ s j + n j - 1
  obtain ⟨y, hy⟩ := h k hk x a b (fun j ↦ by have := hn j; dsimp only [a, b]; omega) (fun j hj ↦ by
    have hnj := hn ⟨j, Nat.lt_of_succ_lt hj⟩; have hnj1 := hn ⟨j + 1, hj⟩; have hg := hgap j hj
    have hmono : L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ L (n ⟨j + 1, hj⟩) :=
      hL (by dsimp only [a, b]; omega)
    dsimp only [a, b] at hmono ⊢; exact ⟨by omega, by omega⟩)
  refine ⟨y, fun j r hr ↦ ?_⟩
  have hnj := hn j
  have hstep := hy j (s j + r) (Nat.le_add_right _ _) (by dsimp only [b]; omega)
  have hsub : s j + r - a j = r := by dsimp only [a]; omega
  rw [hsub, add_comm, Function.iterate_add_apply] at hstep; exact hstep

/-- Convenience shadowing theorem for positive block lengths `n : Fin k → ℕ` and explicit gap
lengths `g : Fin (k - 1) → ℕ` satisfying `L (n (j + 1)) ≤ g j`: produces `y : X` shadowing each
orbit segment `x j` on `n j` steps starting at the cumulative offset `∑ i < j, (n i + g i)`. -/
theorem HasGapShadowing.shadow_blocks {f : X → X} {ε : ℝ} {L : ℕ → ℕ}
    (h : HasGapShadowing f ε L) (hL : Monotone L) {k : ℕ} (hk : 0 < k)
    (x : Fin k → X) (n : Fin k → ℕ) (g : Fin (k - 1) → ℕ) (hn : ∀ j : Fin k, 0 < n j)
    (hg : ∀ j : Fin (k - 1), L (n ⟨j.val + 1, by omega⟩) ≤ g j) :
    ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j →
      dist (f^[r] (f^[∑ i : Fin j.val, (n ⟨i.val, by omega⟩ + g ⟨i.val, by omega⟩)] y))
        (f^[r] (x j)) < ε := by
  let s : Fin k → ℕ := fun j ↦ ∑ i : Fin j.val, (n ⟨i.val, by omega⟩ + g ⟨i.val, by omega⟩)
  refine h.shadow_starts hL hk x s n hn fun j hj ↦ ?_
  have hs_succ : s ⟨j + 1, hj⟩ =
      s ⟨j, Nat.lt_of_succ_lt hj⟩ + (n ⟨j, Nat.lt_of_succ_lt hj⟩ + g ⟨j, by omega⟩) := by
    dsimp only [s]; rw [Fin.sum_univ_castSucc]; rfl
  have hgj : L (n ⟨j + 1, hj⟩) ≤ g ⟨j, by omega⟩ := hg ⟨j, by omega⟩
  omega

/-- The specification property for `f : X → X` on a pseudometric space: for every `ε > 0`, there
exists a constant gap length `M : ℕ` achieving `HasGapShadowing f ε (fun _ ↦ M)`. -/
@[expose]
def HasSpecification (f : X → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, HasGapShadowing f ε (fun _ ↦ M)

lemma hasSpecification_def (f : X → X) :
    HasSpecification f = (∀ ε > 0, ∃ M : ℕ, HasGapShadowing f ε (fun _ ↦ M)) := rfl

@[simp, grind =]
lemma hasSpecification_iff {f : X → X} :
    HasSpecification f ↔ ∀ ε > 0, ∃ M : ℕ, HasGapShadowing f ε (fun _ ↦ M) := Iff.rfl

/-- Equivalence of `HasSpecification` with the formulation requiring only `b j + M ≤ a (j + 1)`
(without the separate strict inequality `b j < a (j + 1)`). -/
theorem hasSpecification_iff_exists_gap {f : X → X} :
    HasSpecification f ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := h ε hε
    refine ⟨max M 1, fun k hk x a b hab hgap ↦ hM k hk x a b hab fun j hj ↦ ?_⟩
    have hg := hgap j hj; dsimp only; exact ⟨by omega, by omega⟩
  · obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M, fun k hk x a b hab hgap ↦ hM k hk x a b hab fun j hj ↦ (hgap j hj).2⟩

/-- Positive-integer-start specification implies `HasSpecification`. -/
theorem HasSpecification.of_pos_blocks {f : X → X}
    (hpos : ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ),
      1 ≤ a ⟨0, hk⟩ → (∀ j : Fin k, a j ≤ b j) →
      (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
        b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
      ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
        dist (f^[i] y) (f^[i - a j] (x j)) < ε) : HasSpecification f := fun ε hε ↦
  let ⟨M, hM⟩ := hpos ε hε; ⟨M, HasGapShadowing.of_pos_blocks hM⟩

/-- The almost weak specification property (tempered specification) for `f : X → X` on a
pseudometric space: for every `ε > 0`, there exists a tempered gap function `L : ℕ → ℕ` achieving
`HasGapShadowing f ε L`. -/
@[expose]
def HasAlmostWeakSpecification (f : X → X) : Prop :=
  ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧ HasGapShadowing f ε L

lemma hasAlmostWeakSpecification_def (f : X → X) :
    HasAlmostWeakSpecification f =
      (∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧ HasGapShadowing f ε L) := rfl

@[simp, grind =]
lemma hasAlmostWeakSpecification_iff {f : X → X} :
    HasAlmostWeakSpecification f ↔
      ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧ HasGapShadowing f ε L := Iff.rfl

/-- Every map with the specification property satisfies the almost weak specification property. -/
theorem HasSpecification.hasAlmostWeakSpecification {f : X → X} (h : HasSpecification f) :
    HasAlmostWeakSpecification f := fun ε hε ↦
  let ⟨M, hM⟩ := h ε hε; ⟨fun _ ↦ M, isTemperedGap_const M, hM⟩

/-- Positive-integer-start almost weak specification implies zero-based
`HasAlmostWeakSpecification`. -/
theorem HasAlmostWeakSpecification.of_pos_blocks {f : X → X}
    (hpos : ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧
      ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ), 1 ≤ a ⟨0, hk⟩ →
        (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε) : HasAlmostWeakSpecification f := fun ε hε ↦
  let ⟨L, hL, hshad⟩ := hpos ε hε; ⟨L, hL, HasGapShadowing.of_pos_blocks hshad⟩

/-- Equivalence between zero-based `HasAlmostWeakSpecification` and the positive-integer-start
formulation (`1 ≤ a ⟨0, hk⟩`). -/
theorem hasAlmostWeakSpecification_iff_pos_blocks {f : X → X} :
    HasAlmostWeakSpecification f ↔
      ∀ ε > 0, ∃ L : ℕ → ℕ, IsTemperedGap L ∧
        ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ), 1 ≤ a ⟨0, hk⟩ →
          (∀ j : Fin k, a j ≤ b j) →
          (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ < a ⟨j + 1, hj⟩ ∧
            b ⟨j, Nat.lt_of_succ_lt hj⟩ + L (b ⟨j + 1, hj⟩ - a ⟨j + 1, hj⟩) ≤ a ⟨j + 1, hj⟩) →
          ∃ y : X, ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
            dist (f^[i] y) (f^[i - a j] (x j)) < ε :=
  ⟨fun h ε hε ↦ let ⟨L, hL, hshad⟩ := h ε hε
      ⟨L, hL, fun k hk x a b _ hab hgap ↦ hshad k hk x a b hab hgap⟩,
    HasAlmostWeakSpecification.of_pos_blocks⟩

/-- Convenience start-time shadowing extraction from `HasAlmostWeakSpecification`. -/
theorem HasAlmostWeakSpecification.shadow_starts {f : X → X} (h : HasAlmostWeakSpecification f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ → ℕ, IsTemperedGap L ∧
      ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (s n : Fin k → ℕ),
        (∀ j : Fin k, 0 < n j) →
        (∀ (j : ℕ) (hj : j + 1 < k),
          s ⟨j, Nat.lt_of_succ_lt hj⟩ + n ⟨j, Nat.lt_of_succ_lt hj⟩ + L (n ⟨j + 1, hj⟩) ≤
            s ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j →
          dist (f^[r] (f^[s j] y)) (f^[r] (x j)) < ε :=
  let ⟨L, hL, hshad⟩ := h ε hε
  ⟨L, hL, fun _ hk x s n hn hgap ↦ hshad.shadow_starts hL.1 hk x s n hn hgap⟩

/-- Convenience block-length shadowing extraction from `HasAlmostWeakSpecification`: given `ε > 0`,
produces a tempered gap function `L` shadowing arbitrary positive block lengths `n : Fin k → ℕ`
and gaps `g : Fin (k - 1) → ℕ` with `L (n (j + 1)) ≤ g j`. -/
theorem HasAlmostWeakSpecification.shadow_blocks {f : X → X} (h : HasAlmostWeakSpecification f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ → ℕ, IsTemperedGap L ∧
      ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (n : Fin k → ℕ) (g : Fin (k - 1) → ℕ),
        (∀ j : Fin k, 0 < n j) →
        (∀ j : Fin (k - 1), L (n ⟨j.val + 1, by omega⟩) ≤ g j) →
        ∃ y : X, ∀ (j : Fin k) (r : ℕ), r < n j →
          dist (f^[r] (f^[∑ i : Fin j.val, (n ⟨i.val, by omega⟩ + g ⟨i.val, by omega⟩)] y))
            (f^[r] (x j)) < ε :=
  let ⟨L, hL, hshad⟩ := h ε hε
  ⟨L, hL, fun _ hk x n g hn hg ↦ hshad.shadow_blocks hL.1 hk x n g hn hg⟩

/-- Bowen's periodic specification property for `f : X → X` on a pseudometric space: for every
`ε > 0`, there exists a positive transition time `M > 0` such that any finite family of orbit
segments `(x j)` on `[a j, b j]` separated by gaps `b j + M ≤ a (j + 1)`, together with any period
`T` satisfying `b (k - 1) + M ≤ a 0 + T`, is `ε`-shadowed on each `[a j, b j]` by a `T`-periodic
point `y : X`. -/
@[expose]
def HasPeriodicSpecification (f : X → X) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, 0 < M ∧
    ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ) (T : ℕ),
      (∀ j : Fin k, a j ≤ b j) →
      (∀ (j : ℕ) (hj : j + 1 < k),
        b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
      b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ + M ≤ a ⟨0, hk⟩ + T →
      ∃ y : X, Function.IsPeriodicPt f T y ∧
        ∀ (j : Fin k) (i : ℕ), a j ≤ i → i ≤ b j →
          dist (f^[i] y) (f^[i - a j] (x j)) < ε

private lemma start_le_of_gap_spec {k M : ℕ} (hk : 0 < k) {a b : Fin k → ℕ}
    (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) :
    ∀ j : Fin k, a ⟨0, hk⟩ ≤ a j := fun j ↦ by
  have hmono : ∀ m hm, a ⟨0, hk⟩ ≤ a ⟨m, hm⟩ := fun m ↦ by
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm; have := ih (Nat.lt_of_succ_lt hm); have := hab ⟨m, Nat.lt_of_succ_lt hm⟩
      have := hgap m hm; omega
  exact hmono j.val j.isLt

/-- Equivalence between canonical `HasPeriodicSpecification` and the zero-start half-open
non-strict formulation (`a 0 = 0`, `[a j, b j)`, fixed period `b (n - 1) + k`, `≤ ε`,
`T^[i] (x j)`). -/
theorem hasPeriodicSpecification_iff_halfOpen_le {T : X → X} :
    HasPeriodicSpecification T ↔
      ∀ ε > 0, ∃ k : ℕ, ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → X) (a b : Fin n → ℕ),
        a ⟨0, hn⟩ = 0 → (∀ j : Fin n, a j < b j) →
        (∀ (j : ℕ) (hj : j + 1 < n),
          b ⟨j, Nat.lt_of_succ_lt hj⟩ + k ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, T^[b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + k] y = y ∧
          ∀ (j : Fin n) (i : ℕ),
            a j ≤ i → i < b j → dist (T^[i] y) (T^[i] (x j)) ≤ ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, _, hM⟩ := h ε hε
    refine ⟨M, fun n hn x a b ha0 hab hgap ↦ ?_⟩
    let x' : Fin n → X := fun j ↦ T^[a j] (x j)
    let b' : Fin n → ℕ := fun j ↦ b j - 1
    have ha'b' : ∀ j : Fin n, a j ≤ b' j := fun j ↦ by have := hab j; dsimp [b']; omega
    have hgap' : ∀ (j : ℕ) (hj : j + 1 < n),
        b' ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩ := fun j hj ↦ by
      have := hab ⟨j, Nat.lt_of_succ_lt hj⟩; have := hgap j hj; dsimp [b']; omega
    let P : ℕ := b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + M
    have hwrap : b' ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ + M ≤ a ⟨0, hn⟩ + P := by
      have := hab ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩; dsimp [b', P]; omega
    obtain ⟨y, hy_per, hy_shad⟩ := hM n hn x' a b' P ha'b' hgap' hwrap
    refine ⟨y, hy_per.eq, fun j i hi1 hi2 ↦ ?_⟩
    have hstep := hy_shad j i hi1 (by have := hab j; dsimp [b']; omega)
    have hsub : T^[i - a j] (x' j) = T^[i] (x j) := by
      dsimp [x']; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi1]
    rw [hsub] at hstep; exact hstep.le
  · obtain ⟨k₀, hk₀⟩ := h (ε / 3) (by positivity)
    refine ⟨2 * k₀ + 2, by omega, fun k hk x a b P hab hgap hwrap ↦ ?_⟩
    let a₀ : ℕ := a ⟨0, hk⟩
    have ha₀_le : ∀ j : Fin k, a₀ ≤ a j := start_le_of_gap_spec hk hab hgap
    let a' : Fin k → ℕ := fun j ↦ a j - a₀
    let b' : Fin k → ℕ := fun j ↦ b j + 1 - a₀
    have ha'b' : ∀ j : Fin k, a' j < b' j := fun j ↦ by
      have := ha₀_le j; have := hab j; dsimp [a', b']; omega
    have hlast_le : b' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ + (2 * k₀ + 1) ≤ P := by
      have := ha₀_le ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      have := hab ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      dsimp [a₀, b'] at *; omega
    have hP_pos : 0 < P := by
      have := ha'b' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩; omega
    have hshift : ∀ j : Fin k, ∃ z : X, ∀ r : ℕ, r ≤ b j - a j →
        dist (T^[a' j + r] z) (T^[r] (x j)) ≤ ε / 3 := fun j ↦ by
      let len : ℕ := b j - a j + 1
      obtain ⟨p, hp_per, hp_shad⟩ := hk₀ 1 zero_lt_one (fun _ ↦ x j) (fun _ ↦ 0) (fun _ ↦ len)
        rfl (fun _ ↦ by dsimp [len]; omega) (fun _ hj ↦ absurd hj (by omega))
      let Q : ℕ := len + k₀
      have hQ_pos : 0 < Q := by dsimp [Q, len]; omega
      have hmul_le : a' j ≤ (a' j + 1) * Q :=
        (Nat.le_add_right (a' j) 1).trans (Nat.le_mul_of_pos_right _ hQ_pos)
      refine ⟨T^[(a' j + 1) * Q - a' j] p, fun r hr ↦ ?_⟩
      have hiter : T^[a' j + r] (T^[(a' j + 1) * Q - a' j] p) = T^[r] p := by
        rw [add_comm (a' j) r, Function.iterate_add_apply,
          ← Function.iterate_add_apply T (a' j) ((a' j + 1) * Q - a' j),
          Nat.add_sub_of_le hmul_le, mul_comm (a' j + 1) Q,
          (Function.IsPeriodicPt.mul_const hp_per (a' j + 1)).eq]
      rw [hiter]
      exact hp_shad 0 r (Nat.zero_le r) (by dsimp [len]; omega)
    choose z hz using hshift
    let x'' : Fin (k + 1) → X := fun j ↦ if hj : j.val < k then z ⟨j.val, hj⟩ else x ⟨0, hk⟩
    let a'' : Fin (k + 1) → ℕ := fun j ↦ if hj : j.val < k then a' ⟨j.val, hj⟩ else P - k₀ - 1
    let b'' : Fin (k + 1) → ℕ := fun j ↦ if hj : j.val < k then b' ⟨j.val, hj⟩ else P - k₀
    have ha''0 : a'' ⟨0, Nat.succ_pos k⟩ = 0 := by
      simp only [a'', dite_eq_left hk, a', a₀, Nat.sub_self]
    have ha''b'' : ∀ j : Fin (k + 1), a'' j < b'' j := fun j ↦ by
      dsimp only [a'', b'']; split_ifs with hj
      · exact ha'b' ⟨j.val, hj⟩
      · have := hlast_le; have := ha'b' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩; omega
    have hgap'' : ∀ (j : ℕ) (hj : j + 1 < k + 1),
        b'' ⟨j, Nat.lt_of_succ_lt hj⟩ + k₀ ≤ a'' ⟨j + 1, hj⟩ := fun j hj ↦ by
      have hj0 : j < k := by omega
      dsimp only [a'', b'']; rw [dite_eq_left hj0]
      by_cases hj1 : j + 1 < k
      · rw [dite_eq_left hj1]
        have := ha₀_le ⟨j, hj0⟩; have := hab ⟨j, hj0⟩; have := hgap j hj1
        dsimp [a', b'] at *; omega
      · rw [dite_eq_right hj1]
        have hlast_fin : (⟨j, hj0⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hlast_fin]; have := hlast_le; omega
    obtain ⟨y', hy'_per, hy'_shad⟩ := hk₀ (k + 1) (Nat.succ_pos k) x'' a'' b'' ha''0 ha''b'' hgap''
    have hper_eq : b'' ⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) zero_lt_one⟩ + k₀ = P := by
      dsimp only [b'']; rw [dite_eq_right (by omega)]
      have := hlast_le; have := ha'b' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩; omega
    rw [hper_eq] at hy'_per
    have hmul_a0 : a₀ ≤ (a₀ + 1) * P :=
      (Nat.le_add_right a₀ 1).trans (Nat.le_mul_of_pos_right _ hP_pos)
    refine ⟨T^[(a₀ + 1) * P - a₀] y', ?_, fun j i hi1 hi2 ↦ ?_⟩
    · change T^[P] (T^[(a₀ + 1) * P - a₀] y') = T^[(a₀ + 1) * P - a₀] y'
      rw [← Function.iterate_add_apply, add_comm P _, Function.iterate_add_apply, hy'_per]
    · have ha₀j := ha₀_le j
      have hiter : T^[i] (T^[(a₀ + 1) * P - a₀] y') = T^[i - a₀] y' := by
        conv_lhs => rw [show i = (i - a₀) + a₀ by omega]
        rw [Function.iterate_add_apply,
          ← Function.iterate_add_apply T a₀ ((a₀ + 1) * P - a₀),
          Nat.add_sub_of_le hmul_a0, mul_comm (a₀ + 1) P,
          (Function.IsPeriodicPt.mul_const hy'_per (a₀ + 1)).eq]
      have h1 : dist (T^[i - a₀] y') (T^[i - a₀] (z j)) ≤ ε / 3 := by
        have hstep := hy'_shad ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (i - a₀)
          (by simp only [a'', dite_eq_left j.isLt, a', Fin.eta]; omega)
          (by simp only [b'', dite_eq_left j.isLt, b', Fin.eta]; omega)
        simp only [x'', dite_eq_left j.isLt, Fin.eta] at hstep; exact hstep
      have h2 : dist (T^[i - a₀] (z j)) (T^[i - a j] (x j)) ≤ ε / 3 := by
        have hr_eq : a' j + (i - a j) = i - a₀ := by dsimp [a']; omega
        simpa only [hr_eq] using hz j (i - a j) (by omega)
      rw [hiter]
      linarith [dist_triangle (T^[i - a₀] y') (T^[i - a₀] (z j)) (T^[i - a j] (x j))]

/-- Equivalence between canonical `HasPeriodicSpecification` and the closed-interval `Finset.Icc`
unshifted formulation (`M : ℕ`, `i ∈ Finset.Icc (a j) (b j)`, `dist (f^[i] p) (f^[i] (x j)) < ε`).
-/
theorem hasPeriodicSpecification_iff_Icc {f : X → X} :
    HasPeriodicSpecification f ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ) (hk : 0 < k) (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
        ∀ q : ℕ, b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ + M ≤ a ⟨0, hk⟩ + q →
        ∃ p : X, Function.IsPeriodicPt f q p ∧
          ∀ j : Fin k, ∀ i ∈ Finset.Icc (a j) (b j), dist (f^[i] p) (f^[i] (x j)) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, _, hM⟩ := h ε hε
    refine ⟨M, fun k hk x a b hab hgap q hq ↦ ?_⟩
    obtain ⟨p, hp_per, hp_shad⟩ := hM k hk (fun j ↦ f^[a j] (x j)) a b q hab hgap hq
    refine ⟨p, hp_per, fun j i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    have hstep := hp_shad j i hi.1 hi.2
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hi.1] at hstep
  · obtain ⟨M₀, hM₀⟩ := h (ε / 2) (half_pos hε)
    refine ⟨max M₀ 1, Nat.lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun k hk x a b T hab hgap hwrap ↦ ?_⟩
    have hshift : ∀ j : Fin k, ∃ u : X, ∀ r : ℕ, r ≤ b j - a j →
        dist (f^[a j + r] u) (f^[r] (x j)) < ε / 2 := fun j ↦ by
      let len : ℕ := b j - a j
      let q₀ : ℕ := len + M₀ + 1
      obtain ⟨p, hp_per, hp_shad⟩ := hM₀ 1 zero_lt_one (fun _ ↦ x j) (fun _ ↦ 0)
        (fun _ ↦ len) (fun _ ↦ Nat.zero_le len) (fun _ hj ↦ absurd hj (by omega))
        q₀ (by dsimp [q₀]; omega)
      have hmul_le : a j ≤ (a j + 1) * q₀ :=
        (Nat.le_add_right (a j) 1).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < q₀))
      refine ⟨f^[(a j + 1) * q₀ - a j] p, fun r hr ↦ ?_⟩
      have hiter : f^[a j + r] (f^[(a j + 1) * q₀ - a j] p) = f^[r] p := by
        rw [add_comm (a j) r, Function.iterate_add_apply,
          ← Function.iterate_add_apply f (a j) ((a j + 1) * q₀ - a j),
          Nat.add_sub_of_le hmul_le, mul_comm (a j + 1) q₀,
          (hp_per.mul_const (a j + 1)).eq]
      rw [hiter]; exact hp_shad 0 r (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr⟩)
    choose x' hx' using hshift
    obtain ⟨p, hp_per, hp_shad⟩ := hM₀ k hk x' a b hab
      (fun j hj ↦ le_trans (Nat.add_le_add_left (le_max_left _ _) _) (hgap j hj))
      T (le_trans (Nat.add_le_add_left (le_max_left _ _) _) hwrap)
    refine ⟨p, hp_per, fun j i hi1 hi2 ↦ ?_⟩
    have h1 := hp_shad j i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
    have h2 : dist (f^[i] (x' j)) (f^[i - a j] (x j)) < ε / 2 := by
      simpa only [Nat.add_sub_of_le hi1] using hx' j (i - a j) (by omega)
    linarith [dist_triangle (f^[i] p) (f^[i] (x' j)) (f^[i - a j] (x j))]

/-- Periodic specification implies the specification property on any pseudometric space (without
requiring surjectivity or continuity). -/
theorem HasPeriodicSpecification.toHasSpecification {f : X → X}
    (h : HasPeriodicSpecification f) : HasSpecification f := by
  rw [hasSpecification_iff_exists_gap]
  intro ε hε
  obtain ⟨M, _, hM⟩ := h ε hε
  refine ⟨M, fun k hk x a b hab hgap ↦ ?_⟩
  obtain ⟨y, _, hy⟩ := hM k hk x a b (b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ + M)
    hab hgap (Nat.le_add_left _ _)
  exact ⟨y, hy⟩

/-- Every map with periodic specification has a dense set of periodic points. -/
theorem HasPeriodicSpecification.dense_periodicPts {f : X → X}
    (h : HasPeriodicSpecification f) : Dense (Function.periodicPts f) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨M, hM_pos, hM⟩ := h ε hε
  obtain ⟨y, hy_per, hy_shad⟩ := hM 1 zero_lt_one (fun _ ↦ x) (fun _ ↦ 0) (fun _ ↦ 0) M
    (fun _ ↦ le_rfl) (fun _ hj ↦ absurd hj (by omega)) (by simp)
  have hy_dist : dist y x < ε := by
    simpa only [Nat.sub_zero, Function.iterate_zero_apply] using hy_shad 0 0 le_rfl le_rfl
  exact ⟨y, by simpa only [Metric.mem_ball] using hy_dist, ⟨M, hM_pos, hy_per⟩⟩

end SpecificationDefs

/-! ### Uniform conjugacy invariance and product closure -/

section ConjugacyAndProducts

private lemma semiconj_symm_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    Function.Semiconj e.symm g f := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma hasGapShadowing_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) {ε δ : ℝ} {L : ℕ → ℕ}
    (huc : ∀ u v : X, dist u v < δ → dist (e u) (e v) < ε)
    (hf : HasGapShadowing f δ L) : HasGapShadowing g ε L := by
  intro k hk yPts a b hab hgap
  obtain ⟨x₀, hx₀⟩ := hf k hk (fun j ↦ e.symm (yPts j)) a b hab hgap
  refine ⟨e x₀, fun j i hi1 hi2 ↦ ?_⟩
  have h1 : e (f^[i] x₀) = g^[i] (e x₀) := hconj.iterate_right i x₀
  have h2 : e (f^[i - a j] (e.symm (yPts j))) = g^[i - a j] (yPts j) := by
    rw [hconj.iterate_right (i - a j) (e.symm (yPts j)), e.apply_symm_apply]
  rw [← h1, ← h2]
  exact huc _ _ (hx₀ j i hi1 hi2)

private lemma hasSpecification_of_uniformEquiv_left {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) (hf : HasSpecification f) : HasSpecification g := fun ε hε ↦
  let ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
  let ⟨M, hM⟩ := hf δ hδ
  ⟨M, hasGapShadowing_of_uniformEquiv hconj (fun _ _ h ↦ huc h) hM⟩

/-- The specification property is invariant under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`.
-/
theorem hasSpecification_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    HasSpecification f ↔ HasSpecification g :=
  ⟨hasSpecification_of_uniformEquiv_left hconj,
    hasSpecification_of_uniformEquiv_left (e := e.symm) (semiconj_symm_of_uniformEquiv hconj)⟩

private lemma hasAlmostWeakSpecification_of_uniformEquiv_left {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) (hf : HasAlmostWeakSpecification f) :
    HasAlmostWeakSpecification g := fun ε hε ↦
  let ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
  let ⟨L, hL, hshad⟩ := hf δ hδ
  ⟨L, hL, hasGapShadowing_of_uniformEquiv hconj (fun _ _ h ↦ huc h) hshad⟩

/-- The almost weak specification property is invariant under conjugacy by a uniform equivalence
`e : X ≃ᵤ Y`. -/
theorem hasAlmostWeakSpecification_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    HasAlmostWeakSpecification f ↔ HasAlmostWeakSpecification g :=
  ⟨hasAlmostWeakSpecification_of_uniformEquiv_left hconj,
    hasAlmostWeakSpecification_of_uniformEquiv_left (e := e.symm)
      (semiconj_symm_of_uniformEquiv hconj)⟩

private def homeomorphUniformEquivOfCompact {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] (h : X ≃ₜ Y) : X ≃ᵤ Y where
  toEquiv := h.toEquiv
  uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
  uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous h.symm.continuous

/-- On compact pseudometric spaces, the specification property is invariant under conjugacy by a
homeomorphism `h : X ≃ₜ Y`. -/
theorem hasSpecification_iff_of_homeomorph_compactSpace {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) : HasSpecification f ↔ HasSpecification g :=
  hasSpecification_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

/-- On compact pseudometric spaces, the almost weak specification property is invariant under
conjugacy by a homeomorphism `h : X ≃ₜ Y`. -/
theorem hasAlmostWeakSpecification_iff_of_homeomorph_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y}
    {f : X → X} {g : Y → Y} (hconj : Function.Semiconj h f g) :
    HasAlmostWeakSpecification f ↔ HasAlmostWeakSpecification g :=
  hasAlmostWeakSpecification_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

private lemma hasPeriodicSpecification_of_uniformEquiv_left {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) (hf : HasPeriodicSpecification f) :
    HasPeriodicSpecification g := by
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
  obtain ⟨M, hM_pos, hM⟩ := hf δ hδ
  refine ⟨M, hM_pos, fun k hk yPts a b T hab hgap hwrap ↦ ?_⟩
  obtain ⟨p, hp_per, hp_shad⟩ := hM k hk (fun j ↦ e.symm (yPts j)) a b T hab hgap hwrap
  refine ⟨e p, by change g^[T] (e p) = e p; rw [← hconj.iterate_right T p, hp_per.eq],
    fun j i hi1 hi2 ↦ ?_⟩
  have h1 : e (f^[i] p) = g^[i] (e p) := hconj.iterate_right i p
  have h2 : e (f^[i - a j] (e.symm (yPts j))) = g^[i - a j] (yPts j) := by
    rw [hconj.iterate_right (i - a j) (e.symm (yPts j)), e.apply_symm_apply]
  rw [← h1, ← h2]
  exact huc (hp_shad j i hi1 hi2)

/-- The periodic specification property is invariant under conjugacy by a uniform equivalence
`e : X ≃ᵤ Y`. -/
theorem hasPeriodicSpecification_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    HasPeriodicSpecification f ↔ HasPeriodicSpecification g :=
  ⟨hasPeriodicSpecification_of_uniformEquiv_left hconj,
    hasPeriodicSpecification_of_uniformEquiv_left (e := e.symm)
      (semiconj_symm_of_uniformEquiv hconj)⟩

/-- On compact pseudometric spaces, the periodic specification property is invariant under
conjugacy by a homeomorphism `h : X ≃ₜ Y`. -/
theorem hasPeriodicSpecification_iff_of_homeomorph_compactSpace {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) :
    HasPeriodicSpecification f ↔ HasPeriodicSpecification g :=
  hasPeriodicSpecification_iff_of_uniformEquiv (e := homeomorphUniformEquivOfCompact h) hconj

private lemma prod_map_iterate_apply {X Y : Type*} (f : X → X) (g : Y → Y) (n : ℕ) (p : X × Y) :
    (Prod.map f g)^[n] p = (f^[n] p.1, g^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ih]; rfl

/-- Gap shadowing on `X` and `Y` implies gap shadowing for `Prod.map f g` on `X × Y` (with the
product `max` metric) with gap function `fun n ↦ max (L₁ n) (L₂ n)`. -/
theorem HasGapShadowing.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} {ε : ℝ} {L₁ L₂ : ℕ → ℕ}
    (hf : HasGapShadowing f ε L₁) (hg : HasGapShadowing g ε L₂) :
    HasGapShadowing (Prod.map f g) ε (fun n ↦ max (L₁ n) (L₂ n)) := by
  intro k hk p a b hab hgap
  obtain ⟨y₁, hy₁⟩ := hf k hk (fun j ↦ (p j).1) a b hab fun j hj ↦
    ⟨(hgap j hj).1, le_trans (Nat.add_le_add_left (le_max_left _ _) _) (hgap j hj).2⟩
  obtain ⟨y₂, hy₂⟩ := hg k hk (fun j ↦ (p j).2) a b hab fun j hj ↦
    ⟨(hgap j hj).1, le_trans (Nat.add_le_add_left (le_max_right _ _) _) (hgap j hj).2⟩
  refine ⟨(y₁, y₂), fun j i hi1 hi2 ↦ ?_⟩
  rw [prod_map_iterate_apply, prod_map_iterate_apply, Prod.dist_eq]
  exact max_lt (hy₁ j i hi1 hi2) (hy₂ j i hi1 hi2)

/-- Product closure of `HasSpecification` on `X × Y` equipped with the product `max` metric. -/
theorem HasSpecification.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasSpecification f) (hg : HasSpecification g) :
    HasSpecification (Prod.map f g) := fun ε hε ↦
  let ⟨M₁, hM₁⟩ := hf ε hε
  let ⟨M₂, hM₂⟩ := hg ε hε
  ⟨max M₁ M₂, hM₁.prod hM₂⟩

/-- Product closure of `HasAlmostWeakSpecification` on `X × Y` equipped with the product `max`
metric. -/
theorem HasAlmostWeakSpecification.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasAlmostWeakSpecification f)
    (hg : HasAlmostWeakSpecification g) :
    HasAlmostWeakSpecification (Prod.map f g) := fun ε hε ↦
  let ⟨L₁, hL₁, hshad₁⟩ := hf ε hε
  let ⟨L₂, hL₂, hshad₂⟩ := hg ε hε
  ⟨fun n ↦ max (L₁ n) (L₂ n), hL₁.max hL₂, hshad₁.prod hshad₂⟩

/-- Product closure of `HasSpecification` on `X × Y` equipped with the `ℓ¹` sum pseudometric
`Metric.sumProdPseudoMetricSpace X Y`. -/
theorem hasSpecification_prod_sum {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasSpecification f) (hg : HasSpecification g) :
    @HasSpecification (X × Y) (Metric.sumProdPseudoMetricSpace X Y) (Prod.map f g) :=
  (@hasSpecification_iff_of_uniformEquiv _ _ Prod.pseudoMetricSpaceMax
    (Metric.sumProdPseudoMetricSpace X Y) (UniformEquiv.refl (X × Y))
    (Prod.map f g) (Prod.map f g) (fun _ ↦ rfl)).mp (hf.prod hg)

/-- Product closure of `HasAlmostWeakSpecification` on `X × Y` equipped with the `ℓ¹` sum
pseudometric `Metric.sumProdPseudoMetricSpace X Y`. -/
theorem hasAlmostWeakSpecification_prod_sum {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → X} {g : Y → Y} (hf : HasAlmostWeakSpecification f)
    (hg : HasAlmostWeakSpecification g) :
    @HasAlmostWeakSpecification (X × Y) (Metric.sumProdPseudoMetricSpace X Y) (Prod.map f g) :=
  (@hasAlmostWeakSpecification_iff_of_uniformEquiv _ _ Prod.pseudoMetricSpaceMax
    (Metric.sumProdPseudoMetricSpace X Y) (UniformEquiv.refl (X × Y))
    (Prod.map f g) (Prod.map f g) (fun _ ↦ rfl)).mp (hf.prod hg)

/-- Product closure of `HasPeriodicSpecification` on `X × Y` equipped with the product `max`
metric. -/
theorem HasPeriodicSpecification.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasPeriodicSpecification f) (hg : HasPeriodicSpecification g) :
    HasPeriodicSpecification (Prod.map f g) := by
  intro ε hε
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hf ε hε
  obtain ⟨M₂, _, hM₂⟩ := hg ε hε
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁_pos (le_max_left _ _), fun k hk z a b T hab hgap hwrap ↦ ?_⟩
  obtain ⟨p₁, hp₁_per, hp₁_shad⟩ := hM₁ k hk (fun j ↦ (z j).1) a b T hab
    (fun j hj ↦ le_trans (Nat.add_le_add_left (le_max_left _ _) _) (hgap j hj))
    (le_trans (Nat.add_le_add_left (le_max_left _ _) _) hwrap)
  obtain ⟨p₂, hp₂_per, hp₂_shad⟩ := hM₂ k hk (fun j ↦ (z j).2) a b T hab
    (fun j hj ↦ le_trans (Nat.add_le_add_left (le_max_right _ _) _) (hgap j hj))
    (le_trans (Nat.add_le_add_left (le_max_right _ _) _) hwrap)
  refine ⟨(p₁, p₂), ?_, fun j i hi1 hi2 ↦ ?_⟩
  · change (Prod.map f g)^[T] (p₁, p₂) = (p₁, p₂)
    rw [prod_map_iterate_apply, hp₁_per.eq, hp₂_per.eq]
  · rw [prod_map_iterate_apply, prod_map_iterate_apply, Prod.dist_eq]
    exact max_lt (hp₁_shad j i hi1 hi2) (hp₂_shad j i hi1 hi2)

/-- Product closure of `HasPeriodicSpecification` on `X × Y` equipped with the `ℓ¹` sum
pseudometric `Metric.sumProdPseudoMetricSpace X Y`. -/
theorem hasPeriodicSpecification_prod_sum {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} (hf : HasPeriodicSpecification f) (hg : HasPeriodicSpecification g) :
    @HasPeriodicSpecification (X × Y) (Metric.sumProdPseudoMetricSpace X Y) (Prod.map f g) :=
  (@hasPeriodicSpecification_iff_of_uniformEquiv _ _ Prod.pseudoMetricSpaceMax
    (Metric.sumProdPseudoMetricSpace X Y) (UniformEquiv.refl (X × Y))
    (Prod.map f g) (Prod.map f g) (fun _ ↦ rfl)).mp (hf.prod hg)

end ConjugacyAndProducts

/-! ### Dyadically weighted metric on the two-sided full shift `ℤ → K` -/

section WeightedShift

/-- Dyadically weighted distance on `ℤ → K`:
`∑' n : ℤ, dist (x n) (y n) / 2 ^ n.natAbs`. -/
@[expose]
noncomputable def shiftWeightedDist {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) : ℝ :=
  ∑' n : ℤ, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs

lemma shiftWeightedDist_def {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) :
    shiftWeightedDist x y = ∑' n : ℤ, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs := rfl

lemma shiftWeightedDist_nonneg {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) :
    0 ≤ shiftWeightedDist x y :=
  tsum_nonneg fun _ ↦ div_nonneg dist_nonneg (by positivity)

@[simp, grind =]
lemma shiftWeightedDist_self {K : Type*} [PseudoMetricSpace K] (x : ℤ → K) :
    shiftWeightedDist x x = 0 := by
  simp only [shiftWeightedDist, dist_self, zero_div, tsum_zero]

lemma shiftWeightedDist_comm {K : Type*} [PseudoMetricSpace K] (x y : ℤ → K) :
    shiftWeightedDist x y = shiftWeightedDist y x := by
  simp only [shiftWeightedDist, dist_comm]

private lemma hasSum_inv_two_pow_nat : HasSum (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) 2 := by
  simpa only [one_div, inv_pow] using hasSum_geometric_two

private lemma natAbs_neg_natCast_add_one (n : ℕ) : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega

private lemma summable_inv_two_pow_int :
    Summable (fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable

private lemma summable_ite_of_nonneg {ι : Type*} {p : ι → Prop} [DecidablePred p] {f : ι → ℝ}
    (hf : Summable f) (hnn : ∀ i, 0 ≤ f i) : Summable (fun i ↦ if p i then f i else 0) :=
  hf.of_nonneg_of_le (fun i ↦ by split_ifs <;> first | exact hnn i | exact le_rfl)
    (fun i ↦ by split_ifs <;> first | exact le_rfl | exact hnn i)

private lemma tsum_inv_two_pow_int : (∑' n : ℤ, (1 : ℝ) / (2 : ℝ) ^ n.natAbs) = 3 := by
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.summable
  have hneg : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) := by
    simp only [natAbs_neg_natCast_add_one]
    exact (summable_nat_add_iff 1).mpr hasSum_inv_two_pow_nat.summable
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs) hnat hneg]
  have h1 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) = 2 := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat.tsum_eq
  have h2 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) = 1 := by
    have hshift : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
      funext n; rw [natAbs_neg_natCast_add_one, pow_succ']; ring
    rw [hshift, tsum_mul_left, hasSum_inv_two_pow_nat.tsum_eq]; norm_num
  rw [h1, h2]; norm_num

private lemma tsum_inv_two_pow_tail_nat (N : ℕ) :
    (∑' n : ℕ, if N < n then (1 : ℝ) / (2 : ℝ) ^ n else 0) = 1 / (2 : ℝ) ^ N := by
  have hsum : Summable (fun n : ℕ ↦ if N < n then (1 : ℝ) / (2 : ℝ) ^ n else 0) :=
    summable_ite_of_nonneg hasSum_inv_two_pow_nat.summable fun _ ↦ by positivity
  have hadd := hsum.sum_add_tsum_nat_add (N + 1)
  have hzero : (∑ i ∈ Finset.range (N + 1), if N < i then (1 : ℝ) / (2 : ℝ) ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by rw [Finset.mem_range] at hi; omega)
  rw [hzero, zero_add] at hadd; rw [← hadd]
  have hcongr : (fun i : ℕ ↦ if N < i + (N + 1) then (1 : ℝ) / (2 : ℝ) ^ (i + (N + 1)) else 0) =
      fun i : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) * ((1 : ℝ) / (2 : ℝ) ^ i) := by
    funext i; rw [ite_eq_left (by omega), pow_add]; ring
  rw [hcongr, tsum_mul_left, hasSum_inv_two_pow_nat.tsum_eq, pow_succ]; ring

private lemma tsum_inv_two_pow_tail (N : ℕ) :
    (∑' n : ℤ, if N < n.natAbs then (1 : ℝ) / (2 : ℝ) ^ n.natAbs else 0) = 2 / (2 : ℝ) ^ N := by
  let g : ℤ → ℝ := fun n ↦ if N < n.natAbs then (1 : ℝ) / (2 : ℝ) ^ n.natAbs else 0
  have hsub : Summable g := summable_ite_of_nonneg summable_inv_two_pow_int fun _ ↦ by positivity
  have hnat : Summable (fun n : ℕ ↦ g n) := (summable_int_iff_summable_nat_and_neg.mp hsub).1
  have hnat' : Summable (fun n : ℕ ↦ if N < n then (1 : ℝ) / (2 : ℝ) ^ n else 0) := by
    simpa only [g, Int.natAbs_natCast] using hnat
  have hshift : (fun n : ℕ ↦ g (-((n : ℤ) + 1))) =
      fun n : ℕ ↦ if N < n + 1 then (1 : ℝ) / (2 : ℝ) ^ (n + 1) else 0 := by
    funext n; simp only [g, natAbs_neg_natCast_add_one]
  have hneg : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) := by
    rw [hshift]; exact (summable_nat_add_iff 1).mpr hnat'
  change (∑' n : ℤ, g n) = 2 / (2 : ℝ) ^ N
  rw [tsum_of_nat_of_neg_add_one (f := g) hnat hneg]
  have h1 : (∑' n : ℕ, g n) = 1 / (2 : ℝ) ^ N := by
    simpa only [g, Int.natAbs_natCast] using tsum_inv_two_pow_tail_nat N
  have h2 : (∑' n : ℕ, g (-((n : ℤ) + 1))) = 1 / (2 : ℝ) ^ N := by
    rw [hshift]
    have hsplit := hnat'.sum_add_tsum_nat_add 1
    have h0 : (∑ i ∈ Finset.range 1, if N < i then (1 : ℝ) / (2 : ℝ) ^ i else 0) = 0 := by
      simp only [Finset.range_one, Finset.sum_singleton, not_lt_zero, ↓reduceIte]
    rw [h0, zero_add] at hsplit; exact hsplit.trans (tsum_inv_two_pow_tail_nat N)
  rw [h1, h2]; ring

private lemma exists_nat_diam_tail_lt (K : Type*) [PseudoMetricSpace K] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) < ε := by
  have hgeom : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmul : Tendsto (fun N : ℕ ↦ (Metric.diam (Set.univ : Set K) * 2) * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hgeom.const_mul (Metric.diam (Set.univ : Set K) * 2)
  have htend : Tendsto (fun N : ℕ ↦ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N))
      atTop (𝓝 0) := hmul.congr fun N ↦ by rw [one_div, inv_pow]; ring
  exact ((tendsto_order.mp htend).2 ε hε).exists

section WeightedShiftProps

variable {K : Type*} [PseudoMetricSpace K] [BoundedSpace K]

private lemma dist_div_two_pow_le_diam_mul (x y : ℤ → K) (n : ℤ) :
    dist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤
      Metric.diam (Set.univ : Set K) * ((1 : ℝ) / (2 : ℝ) ^ n.natAbs) := by
  have hd : dist (x n) (y n) ≤ Metric.diam (Set.univ : Set K) :=
    Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
      (Set.mem_univ _) (Set.mem_univ _)
  calc dist (x n) (y n) / (2 : ℝ) ^ n.natAbs
      ≤ Metric.diam (Set.univ : Set K) / (2 : ℝ) ^ n.natAbs :=
        div_le_div_of_nonneg_right hd (by positivity)
    _ = Metric.diam (Set.univ : Set K) * (1 / (2 : ℝ) ^ n.natAbs) := by ring

/-- On a bounded pseudometric space `K`, the weighted series defining `Dynamics.shiftWeightedDist`
is summable for every `x, y : ℤ → K`. -/
theorem shiftWeightedDist_summable (x y : ℤ → K) :
    Summable (fun n : ℤ ↦ dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) :=
  (summable_inv_two_pow_int.mul_left (Metric.diam (Set.univ : Set K))).of_nonneg_of_le
    (fun _ ↦ div_nonneg dist_nonneg (by positivity)) (dist_div_two_pow_le_diam_mul x y)

/-- `Dynamics.shiftWeightedDist` satisfies the triangle inequality on bounded pseudometric spaces.
-/
theorem shiftWeightedDist_triangle (x y z : ℤ → K) :
    shiftWeightedDist x z ≤ shiftWeightedDist x y + shiftWeightedDist y z := by
  rw [shiftWeightedDist_def, shiftWeightedDist_def, shiftWeightedDist_def,
    ← (shiftWeightedDist_summable x y).tsum_add (shiftWeightedDist_summable y z)]
  refine (shiftWeightedDist_summable x z).tsum_le_tsum (fun n ↦ ?_)
    ((shiftWeightedDist_summable x y).add (shiftWeightedDist_summable y z))
  rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle (x n) (y n) (z n)) (by positivity)

/-- Each weighted coordinate term is bounded above by `Dynamics.shiftWeightedDist`. -/
theorem div_two_pow_le_shiftWeightedDist (x y : ℤ → K) (n : ℤ) :
    dist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤ shiftWeightedDist x y :=
  (shiftWeightedDist_summable x y).le_tsum n (fun _ _ ↦ div_nonneg dist_nonneg (by positivity))

/-- Global upper bound `shiftWeightedDist x y ≤ 3 * Metric.diam Set.univ`. -/
theorem shiftWeightedDist_le_diam (x y : ℤ → K) :
    shiftWeightedDist x y ≤ 3 * Metric.diam (Set.univ : Set K) := by
  calc shiftWeightedDist x y
      ≤ ∑' n : ℤ, Metric.diam (Set.univ : Set K) * ((1 : ℝ) / (2 : ℝ) ^ n.natAbs) :=
        (shiftWeightedDist_summable x y).tsum_le_tsum (dist_div_two_pow_le_diam_mul x y)
          (summable_inv_two_pow_int.mul_left _)
    _ = Metric.diam (Set.univ : Set K) * ∑' n : ℤ, (1 : ℝ) / (2 : ℝ) ^ n.natAbs := tsum_mul_left
    _ = 3 * Metric.diam (Set.univ : Set K) := by rw [tsum_inv_two_pow_int]; ring

/-- Splitting bound on `Dynamics.shiftWeightedDist` into the central window `[-N, N]` plus the
geometric tail `Metric.diam Set.univ * (2 / 2 ^ N)`. -/
theorem shiftWeightedDist_le_sum_Icc_add_tail (x y : ℤ → K) (N : ℕ) :
    shiftWeightedDist x y ≤
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) +
        Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) := by
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsplit := (shiftWeightedDist_summable x y).sum_add_tsum_compl (s := S)
  rw [shiftWeightedDist_def, ← hsplit]; refine add_le_add le_rfl ?_
  have htail_sum :
      Summable (fun n : ℤ ↦ if N < n.natAbs then (1 : ℝ) / (2 : ℝ) ^ n.natAbs else 0) :=
    summable_ite_of_nonneg summable_inv_two_pow_int fun _ ↦ by positivity
  have hcompl_eq :
      (∑' n : ↑((S : Set ℤ)ᶜ), dist (x n) (y n) / (2 : ℝ) ^ n.val.natAbs) =
        ∑' n : ℤ, if N < n.natAbs then dist (x n) (y n) / (2 : ℝ) ^ n.natAbs else 0 := by
    rw [tsum_subtype ((S : Set ℤ)ᶜ) (fun n : ℤ ↦ dist (x n) (y n) / (2 : ℝ) ^ n.natAbs)]
    refine tsum_congr fun n ↦ ?_
    have hmem : n ∈ ((S : Set ℤ)ᶜ) ↔ N < n.natAbs := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_Icc]; omega
    by_cases hn : N < n.natAbs
    · rw [ite_eq_left hn, Set.indicator_of_mem (hmem.mpr hn)]
    · rw [ite_eq_right hn, Set.indicator_of_notMem (mt hmem.mp hn)]
  rw [hcompl_eq, ← tsum_inv_two_pow_tail N, ← tsum_mul_left]
  refine (summable_ite_of_nonneg (shiftWeightedDist_summable x y)
      fun _ ↦ div_nonneg dist_nonneg (by positivity)).tsum_le_tsum
    (fun n ↦ by split_ifs <;> first | exact dist_div_two_pow_le_diam_mul x y n | simp)
    (htail_sum.mul_left _)

/-- If `x` and `y` agree on all coordinates `n : ℤ` with `n.natAbs ≤ N`, then
`shiftWeightedDist x y ≤ Metric.diam Set.univ * (2 / 2 ^ N)`. -/
theorem shiftWeightedDist_le_of_eq_on_Icc {x y : ℤ → K} {N : ℕ}
    (heq : ∀ n : ℤ, n.natAbs ≤ N → x n = y n) :
    shiftWeightedDist x y ≤ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) := by
  have hsum0 :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; rw [heq n (by omega), dist_self, zero_div]
  simpa only [hsum0, zero_add] using shiftWeightedDist_le_sum_Icc_add_tail x y N

/-- Characterization of open sets in the product topology on `ℤ → K` via
`Dynamics.shiftWeightedDist`. -/
theorem isOpen_pi_iff_shiftWeightedDist (s : Set (ℤ → K)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, shiftWeightedDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩
  · rw [isOpen_pi_iff] at hs; obtain ⟨I, u, hu, hsub⟩ := hs x hx
    choose r hr using fun i (hi : i ∈ I) ↦ Metric.isOpen_iff.mp (hu i hi).1 (x i) (hu i hi).2
    classical
    let δ : ℤ → ℝ := fun i ↦ if hi : i ∈ I then r i hi / (2 : ℝ) ^ i.natAbs else 1
    by_cases hI : I.Nonempty
    · refine ⟨I.inf' hI δ, (Finset.lt_inf'_iff hI).mpr fun i hi ↦ ?_, fun y hy ↦ hsub fun i hi ↦ ?_⟩
      · simp only [δ, dite_eq_left hi]; exact div_pos (hr i hi).1 (by positivity)
      · have hle : I.inf' hI δ ≤ r i hi / (2 : ℝ) ^ i.natAbs := by
          have h := Finset.inf'_le δ hi
          have hδ : δ i = r i hi / (2 : ℝ) ^ i.natAbs := dite_eq_left hi
          rwa [hδ] at h
        have hterm : dist (x i) (y i) / (2 : ℝ) ^ i.natAbs < r i hi / (2 : ℝ) ^ i.natAbs :=
          lt_of_le_of_lt (div_two_pow_le_shiftWeightedDist x y i) (lt_of_lt_of_le hy hle)
        exact (hr i hi).2 (by
          rwa [Metric.mem_ball, dist_comm,
            ← div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ i.natAbs)])
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      exact ⟨1, zero_lt_one, fun y _ ↦ hsub fun i hi ↦ by simp [hI] at hi⟩
  · rw [isOpen_pi_iff]; intro x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx; obtain ⟨N, hN⟩ := exists_nat_diam_tail_lt K (half_pos hε)
    let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hIreal : (0 : ℝ) < (I.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    let r : ℝ := ε / (4 * (I.card : ℝ)); have hr : 0 < r := by positivity
    refine ⟨I, fun i ↦ Metric.ball (x i) r,
      fun i _ ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self hr⟩, fun y hy ↦ hball y ?_⟩
    have hsum_le : (∑ n ∈ I, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) ≤ (I.card : ℝ) * r := by
      calc ∑ n ∈ I, dist (x n) (y n) / (2 : ℝ) ^ n.natAbs
          ≤ ∑ _n ∈ I, r := Finset.sum_le_sum fun n hn ↦ by
            have hyn : dist (x n) (y n) < r := by
              have hmem := hy n hn; rwa [Metric.mem_ball, dist_comm] at hmem
            exact (div_le_self dist_nonneg (one_le_pow₀ (by norm_num))).trans hyn.le
        _ = (I.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (I.card : ℝ) * r = ε / 4 := by dsimp only [r]; field_simp [hIreal.ne']
    linarith [shiftWeightedDist_le_sum_Icc_add_tail x y N]

end WeightedShiftProps

/-- Dyadically weighted pseudometric space structure on `ℤ → K` for a bounded pseudometric space
`K`, with distance `Dynamics.shiftWeightedDist` and induced topology definitionally equal to
`Pi.topologicalSpace`. -/
@[expose, instance_reducible]
noncomputable def shiftWeightedPseudoMetricSpace (K : Type*) [PseudoMetricSpace K]
    [BoundedSpace K] : PseudoMetricSpace (ℤ → K) :=
  PseudoMetricSpace.ofDistTopology shiftWeightedDist
    shiftWeightedDist_self shiftWeightedDist_comm shiftWeightedDist_triangle
    isOpen_pi_iff_shiftWeightedDist

/-- The topology induced by `Dynamics.shiftWeightedPseudoMetricSpace K` is definitionally
`Pi.topologicalSpace`. -/
theorem shiftWeightedPseudoMetricSpace_toTopologicalSpace (K : Type*) [PseudoMetricSpace K]
    [BoundedSpace K] :
    (shiftWeightedPseudoMetricSpace K).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
  rfl

/-- Dyadically weighted metric space structure on `ℤ → K` for a bounded metric space `K`, with
distance `Dynamics.shiftWeightedDist` and induced topology definitionally equal to
`Pi.topologicalSpace`. -/
@[expose, instance_reducible]
noncomputable def shiftWeightedMetricSpace (K : Type*) [MetricSpace K] [BoundedSpace K] :
    MetricSpace (ℤ → K) :=
  { shiftWeightedPseudoMetricSpace K with
    eq_of_dist_eq_zero := fun {x y} h ↦ funext fun n ↦ by
      change shiftWeightedDist x y = 0 at h
      have hle : dist (x n) (y n) / (2 : ℝ) ^ n.natAbs ≤ 0 := by
        simpa only [h] using div_two_pow_le_shiftWeightedDist x y n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n.natAbs := by positivity
      have h0 : dist (x n) (y n) ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_right hle hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne', zero_mul] at hmul
      exact eq_of_dist_eq_zero (le_antisymm h0 dist_nonneg) }

section WeightedShiftSpecification

variable (K : Type*) [PseudoMetricSpace K] [BoundedSpace K]

attribute [local instance] shiftWeightedPseudoMetricSpace

private lemma int_intervals_disjoint_of_gap {k N : ℕ} {a b : Fin k → ℕ}
    (hab : ∀ j : Fin k, a j ≤ b j)
    (hgap : ∀ (j : ℕ) (hj : j + 1 < k),
      b ⟨j, Nat.lt_of_succ_lt hj⟩ + (2 * N + 1) ≤ a ⟨j + 1, hj⟩)
    {j₁ j₂ : Fin k} (hlt : j₁ < j₂) :
    (b j₁ : ℤ) + (N : ℤ) < (a j₂ : ℤ) - (N : ℤ) := by
  have hstep : ∀ d : ℕ, ∀ (h : j₁.val + d + 1 < k), b j₁ + (2 * N + 1) ≤ a ⟨j₁.val + d + 1, h⟩ := by
    intro d; induction d with
    | zero => exact hgap j₁.val
    | succ d ih =>
      intro h; have hprev : j₁.val + d + 1 < k := by omega
      have h1 := ih hprev; have h2 := hab ⟨j₁.val + d + 1, hprev⟩
      have h3 := hgap (j₁.val + d + 1) (by omega)
      have hfin : (⟨j₁.val + (d + 1) + 1, h⟩ : Fin k) = ⟨j₁.val + d + 1 + 1, by omega⟩ :=
        Fin.ext (show j₁.val + (d + 1) + 1 = j₁.val + d + 1 + 1 by omega)
      rw [hfin]; omega
  have hbound : b j₁ + (2 * N + 1) ≤ a j₂ := by
    have hlt' : j₁.val < j₂.val := hlt
    have h := hstep (j₂.val - j₁.val - 1) (by omega)
    have hfin : (⟨j₁.val + (j₂.val - j₁.val - 1) + 1, by omega⟩ : Fin k) = j₂ :=
      Fin.ext (show j₁.val + (j₂.val - j₁.val - 1) + 1 = j₂.val by omega)
    rwa [hfin] at h
  omega

/-- Over any bounded pseudometric space `K`, the two-sided full shift `Dynamics.twoSidedShift K`
equipped with `Dynamics.shiftWeightedPseudoMetricSpace K` satisfies the specification property. -/
theorem hasSpecification_twoSidedShift_weighted : HasSpecification ⇑(twoSidedShift K) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_diam_tail_lt K hε
  refine ⟨2 * N + 1, fun k hk x a b hab hgap ↦ ?_⟩
  classical
  let y : ℤ → K := fun m ↦
    if h : ∃ j : Fin k, (a j : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j : ℤ) + (N : ℤ) then
      x h.choose (m - (a h.choose : ℤ))
    else x ⟨0, hk⟩ 0
  have hy_eq : ∀ (j : Fin k) (m : ℤ), (a j : ℤ) - (N : ℤ) ≤ m → m ≤ (b j : ℤ) + (N : ℤ) →
      y m = x j (m - (a j : ℤ)) := fun j m hm1 hm2 ↦ by
    have hex : ∃ j' : Fin k, (a j' : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j' : ℤ) + (N : ℤ) := ⟨j, hm1, hm2⟩
    simp only [y, dite_eq_left hex]
    have hchoose : hex.choose = j := by
      rcases lt_trichotomy hex.choose j with hlt | heq | hgt
      · linarith [int_intervals_disjoint_of_gap hab (fun l hl ↦ (hgap l hl).2) hlt,
          hex.choose_spec.2]
      · exact heq
      · linarith [int_intervals_disjoint_of_gap hab (fun l hl ↦ (hgap l hl).2) hgt,
          hex.choose_spec.1]
    rw [hchoose]
  refine ⟨y, fun j i hi1 hi2 ↦ lt_of_le_of_lt (shiftWeightedDist_le_of_eq_on_Icc (N := N)
      fun n hn ↦ ?_) hN⟩
  rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
  have hn_bounds : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by omega
  rw [hy_eq j (n + (i : ℤ)) (by omega) (by omega)]
  exact congrArg (x j) (by omega)

/-- Over any bounded pseudometric space `K`, the two-sided full shift `Dynamics.twoSidedShift K`
equipped with `Dynamics.shiftWeightedPseudoMetricSpace K` satisfies the almost weak specification
property. -/
theorem hasAlmostWeakSpecification_twoSidedShift_weighted :
    HasAlmostWeakSpecification ⇑(twoSidedShift K) :=
  (hasSpecification_twoSidedShift_weighted K).hasAlmostWeakSpecification

end WeightedShiftSpecification

/-- Over any topological space `A`, if `instM` is a pseudometric structure on `ℤ → A` whose
balls are controlled by symmetric finite coordinate windows `r.natAbs ≤ N`, then
`Dynamics.twoSidedShift A` satisfies `Dynamics.HasPeriodicSpecification`. -/
theorem hasPeriodicSpecification_twoSidedShift_of_window (A : Type*) [TopologicalSpace A]
    (instM : PseudoMetricSpace (ℤ → A))
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u v : ℤ → A,
      (∀ r : ℤ, r.natAbs ≤ N → u r = v r) → @dist (ℤ → A) instM.toDist u v < ε) :
    @HasPeriodicSpecification (ℤ → A) instM ⇑(twoSidedShift A) := by
  let _ := instM
  intro ε hε
  obtain ⟨N, hN⟩ := hwindow ε hε
  refine ⟨2 * N + 1, by omega, fun k hk x a b T hab hgap hwrap ↦ ?_⟩
  classical
  let a₀ : ℤ := (a ⟨0, hk⟩ : ℤ) - (N : ℤ)
  let rem : ℤ → ℤ := fun m ↦ (m - a₀) % (T : ℤ) + a₀
  have ha₀_le : ∀ j : Fin k, a ⟨0, hk⟩ ≤ a j := start_le_of_gap_spec hk hab hgap
  have hT_pos : (0 : ℤ) < T := by
    have := ha₀_le ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    have := hab ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    omega
  let y₀ : ℤ → A := fun m ↦
    if h : ∃ j : Fin k, (a j : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j : ℤ) + (N : ℤ) then
      x h.choose (m - (a h.choose : ℤ))
    else x ⟨0, hk⟩ 0
  let p : ℤ → A := fun m ↦ y₀ (rem m)
  have hp_per : Function.IsPeriodicPt (⇑(twoSidedShift A)) T p := funext fun m ↦ by
    rw [twoSidedShift_iterate_apply]
    simp only [p, show rem (m + (T : ℤ)) = rem m by
      dsimp [rem]; rw [show m + (T : ℤ) - a₀ = (m - a₀) + (T : ℤ) by ring, Int.add_emod_right]]
  have hy₀_eq : ∀ (j : Fin k) (m : ℤ),
      (a j : ℤ) - (N : ℤ) ≤ m → m ≤ (b j : ℤ) + (N : ℤ) → y₀ m = x j (m - (a j : ℤ)) :=
      fun j m hm1 hm2 ↦ by
    have hex : ∃ j' : Fin k, (a j' : ℤ) - (N : ℤ) ≤ m ∧ m ≤ (b j' : ℤ) + (N : ℤ) := ⟨j, hm1, hm2⟩
    simp only [y₀, dite_eq_left hex]
    have hchoose : hex.choose = j := by
      rcases lt_trichotomy hex.choose j with hlt | heq | hgt
      · linarith [int_intervals_disjoint_of_gap hab hgap hlt, hex.choose_spec.2]
      · exact heq
      · linarith [int_intervals_disjoint_of_gap hab hgap hgt, hex.choose_spec.1]
    rw [hchoose]
  have hle_last : ∀ j : Fin k, b j ≤ b ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := fun j ↦ by
    have hhi : ∀ d (h : j.val + d < k), b j ≤ b ⟨j.val + d, h⟩ := fun d ↦ by
      induction d with
      | zero => exact fun _ ↦ le_rfl
      | succ d ih =>
        intro h
        have h1 := ih (by omega); have h2 := hgap (j.val + d) h; have h3 := hab ⟨j.val + d + 1, h⟩
        rw [show (⟨j.val + (d + 1), h⟩ : Fin k) = ⟨j.val + d + 1, h⟩ from rfl]; omega
    exact (hhi (k - 1 - j.val) (by omega)).trans_eq (congrArg b (Fin.ext (by dsimp; omega)))
  refine ⟨p, hp_per, fun j i hi1 hi2 ↦ hN _ _ fun r hr ↦ ?_⟩
  rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
  have hlast := hle_last j
  have ha₀j := ha₀_le j
  have hmod : 0 ≤ r + (i : ℤ) - a₀ ∧ r + (i : ℤ) - a₀ < (T : ℤ) := by dsimp [a₀]; omega
  have hrem_id : rem (r + (i : ℤ)) = r + (i : ℤ) := by
    dsimp [rem]; rw [Int.emod_eq_of_lt hmod.1 hmod.2]; ring
  rw [show p (r + (i : ℤ)) = y₀ (rem (r + (i : ℤ))) from rfl, hrem_id,
    hy₀_eq j (r + (i : ℤ)) (by omega) (by omega)]
  exact congrArg (x j) (by omega)

end WeightedShift

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Discrete `0-1` metric on `Bool`, whose induced topology is definitionally
`instTopologicalSpaceBool`. -/
@[expose, instance_reducible]
def boolDiscreteMetricSpace : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by by_contra hne; rw [ite_eq_right hne] at hy; linarith
      rwa [← hxy])
    (fun a b h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with the dyadically weighted
metric `Dynamics.shiftWeightedMetricSpace Bool` satisfies the specification property. -/
theorem hasSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace; hasSpecification_twoSidedShift_weighted Bool

/-- **Positive witness**: the two-sided full shift on `Bool` equipped with the dyadically weighted
metric `Dynamics.shiftWeightedMetricSpace Bool` satisfies the almost weak specification property.
-/
theorem hasAlmostWeakSpecification_twoSidedShift_bool_weighted :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    HasAlmostWeakSpecification ⇑(twoSidedShift Bool) :=
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  hasAlmostWeakSpecification_twoSidedShift_weighted Bool

/-- **Negative witness**: on any nontrivial metric space `X`, the identity map `id : X → X` does
not satisfy the almost weak specification property. -/
theorem not_hasAlmostWeakSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasAlmostWeakSpecification (id : X → X) := by
  intro h; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  obtain ⟨L, _, hshad⟩ := h (dist x₀ x₁ / 2) (half_pos (dist_pos.mpr hne))
  let x : Fin 2 → X := ![x₀, x₁]; let a : Fin 2 → ℕ := ![0, L 0 + 1]
  obtain ⟨y, hy⟩ := hshad 2 (by omega) x a a (fun _ ↦ le_rfl) fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0; simp [a]
  have h0 := hy 0 0 (by simp [a]) (by simp [a])
  have h1 := hy 1 (L 0 + 1) (by simp [a]) (by simp [a])
  simp only [Function.iterate_id, id_eq, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  linarith [dist_triangle_left x₀ x₁ y]

/-- **Negative witness**: on any nontrivial metric space `X`, `id : X → X` lacks specification. -/
theorem not_hasSpecification_id {X : Type*} [MetricSpace X] [Nontrivial X] :
    ¬ HasSpecification (id : X → X) :=
  fun h ↦ not_hasAlmostWeakSpecification_id h.hasAlmostWeakSpecification

end Witnesses

end Dynamics
