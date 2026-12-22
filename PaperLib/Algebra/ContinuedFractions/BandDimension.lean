module

public import PaperLib.Algebra.ContinuedFractions.BorelBernstein
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Algebra.ContinuedFractions.Luczak
import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Band-Constrained and Super-Exponential Continued-Fraction Sets and Hausdorff Dimension

Hausdorff dimension theory for band-constrained continued-fraction sets on `[0, 1)`, together
with the shared API for super-exponential partial-quotient sets (completed in
`PaperLib.Algebra.ContinuedFractions.LuczakDimension`), built on
`GenContFract.cfDigit`, fundamental cylinders, Łuczak's bounded-product counting bounds, and
Cantor-tree gap dimension lower bounds:

1. **Definitions and basic API**:
   `GenContFract.cfBandSet`, `GenContFract.superExpSingleSet`, and
   `GenContFract.allSuperExpSingleSet`, together with definitional unfolding, `@[simp, grind =]`
   membership characterizations, unit-interval inclusion, monotonicity, and irrationality.
2. **Fan–Liao–Wang–Wu band Hausdorff dimension theorem**:
   for `s : ℕ → ℕ` with `∀ n, 1 ≤ n → 3 ≤ s n`, `s → ∞`, and `N ≥ 2`, the Hausdorff dimension of
   `cfBandSet s N` equals `ENNReal.ofReal (liminf (cfBandRatio s) atTop)` and
   `liminf (fun n ↦ ENNReal.ofReal (cfBandRatio s n)) atTop`, where
   `cfBandRatio s n = log (∏ k ∈ Icc 1 n, s k) / (2 * log (∏ k ∈ Icc 1 n, s k) + log (s (n + 1)))`.

## Main declarations

- `GenContFract.cfBandSet`, `GenContFract.cfBandSet_def`, `GenContFract.mem_cfBandSet_iff`,
  `GenContFract.cfBandSet_subset_Ico`, `GenContFract.irrational_of_mem_cfBandSet`,
  `GenContFract.cfBandSet_mono_right`.
- `GenContFract.superExpSingleSet`, `GenContFract.superExpSingleSet_def`,
  `GenContFract.mem_superExpSingleSet_iff`, `GenContFract.superExpSingleSet_subset_Ico`,
  `GenContFract.allSuperExpSingleSet`, `GenContFract.allSuperExpSingleSet_def`,
  `GenContFract.mem_allSuperExpSingleSet_iff`, `GenContFract.allSuperExpSingleSet_subset_Ico`,
  `GenContFract.allSuperExpSingleSet_subset_superExpSingleSet`,
  `GenContFract.irrational_of_mem_superExpSingleSet`,
  `GenContFract.irrational_of_mem_allSuperExpSingleSet`.
- `GenContFract.cfBandRatio`, `GenContFract.cfBandRatio_def`, `GenContFract.cfBandRatio_nonneg`,
  `GenContFract.cfBandRatio_le_half`, `GenContFract.bddBelow_cfBandRatio`,
  `GenContFract.bddAbove_cfBandRatio`, `GenContFract.dimH_cfBandSet_eq_ofReal_liminf`,
  `GenContFract.dimH_cfBandSet`.

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *A Hausdorff dimension analysis of sets with the
  product of consecutive vs single partial quotients in continued fractions*, arXiv:2208.09091
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GenContFract

/-! ### Definitions and Basic API -/

section BasicDefs

/-- The continued-fraction band set of numbers `x ∈ [0, 1)` whose partial quotients satisfy
`(s n : ℝ) ≤ (cfDigit x n : ℝ) < N * (s n : ℝ)` for every `n ≥ 1`. -/
def cfBandSet (s : ℕ → ℕ) (N : ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 |
    ∀ n, 1 ≤ n → (s n : ℝ) ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < N * (s n : ℝ)}

/-- Definitional unfolding of `GenContFract.cfBandSet`. -/
theorem cfBandSet_def (s : ℕ → ℕ) (N : ℝ) :
    cfBandSet s N =
      {x ∈ Ico (0 : ℝ) 1 |
        ∀ n, 1 ≤ n → (s n : ℝ) ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < N * (s n : ℝ)} :=
  rfl

/-- Membership characterization for `GenContFract.cfBandSet`. -/
@[simp, grind =]
theorem mem_cfBandSet_iff {s : ℕ → ℕ} {N : ℝ} {x : ℝ} :
    x ∈ cfBandSet s N ↔
      x ∈ Ico (0 : ℝ) 1 ∧
        ∀ n, 1 ≤ n → (s n : ℝ) ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) < N * (s n : ℝ) :=
  Iff.rfl

/-- Inclusion `cfBandSet s N ⊆ [0, 1)`. -/
theorem cfBandSet_subset_Ico (s : ℕ → ℕ) (N : ℝ) : cfBandSet s N ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Every element of `cfBandSet s N` is irrational when `∀ n, 1 ≤ n → 1 ≤ s n`. -/
theorem irrational_of_mem_cfBandSet {s : ℕ → ℕ} {N : ℝ} {x : ℝ}
    (hs : ∀ n, 1 ≤ n → 1 ≤ s n) (hx : x ∈ cfBandSet s N) : Irrational x :=
  irrational_of_one_le_cfDigit hx.1 fun n hn ↦
    Nat.cast_le.mp (((Nat.cast_le (α := ℝ)).mpr (hs n hn)).trans (hx.2 n hn).1)

/-- Monotonicity of `cfBandSet s N` in the upper band multiplier `N`. -/
theorem cfBandSet_mono_right (s : ℕ → ℕ) {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂) :
    cfBandSet s N₁ ⊆ cfBandSet s N₂ := by
  intro x hx
  refine ⟨hx.1, fun n hn ↦ ⟨(hx.2 n hn).1, lt_of_lt_of_le (hx.2 n hn).2 ?_⟩⟩
  exact mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)

/-- The super-exponential partial-quotient limsup set
`{x ∈ [0, 1) | ∃ᶠ n in atTop, c ^ (b ^ n) ≤ (cfDigit x n : ℝ)}`. -/
def superExpSingleSet (b c : ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, c ^ (b ^ n) ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `GenContFract.superExpSingleSet`. -/
theorem superExpSingleSet_def (b c : ℝ) :
    superExpSingleSet b c =
      {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, c ^ (b ^ n) ≤ (cfDigit x n : ℝ)} :=
  rfl

/-- Membership characterization for `GenContFract.superExpSingleSet`. -/
@[simp, grind =]
theorem mem_superExpSingleSet_iff {b c x : ℝ} :
    x ∈ superExpSingleSet b c ↔
      x ∈ Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, c ^ (b ^ n) ≤ (cfDigit x n : ℝ) :=
  Iff.rfl

/-- Inclusion `superExpSingleSet b c ⊆ [0, 1)`. -/
theorem superExpSingleSet_subset_Ico (b c : ℝ) : superExpSingleSet b c ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- The everywhere super-exponential partial-quotient set
`{x ∈ [0, 1) | ∀ n, 1 ≤ n → c ^ (b ^ n) ≤ (cfDigit x n : ℝ)}`. -/
def allSuperExpSingleSet (b c : ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | ∀ n, 1 ≤ n → c ^ (b ^ n) ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `GenContFract.allSuperExpSingleSet`. -/
theorem allSuperExpSingleSet_def (b c : ℝ) :
    allSuperExpSingleSet b c =
      {x ∈ Ico (0 : ℝ) 1 | ∀ n, 1 ≤ n → c ^ (b ^ n) ≤ (cfDigit x n : ℝ)} :=
  rfl

/-- Membership characterization for `GenContFract.allSuperExpSingleSet`. -/
@[simp, grind =]
theorem mem_allSuperExpSingleSet_iff {b c x : ℝ} :
    x ∈ allSuperExpSingleSet b c ↔
      x ∈ Ico (0 : ℝ) 1 ∧ ∀ n, 1 ≤ n → c ^ (b ^ n) ≤ (cfDigit x n : ℝ) :=
  Iff.rfl

/-- Inclusion `allSuperExpSingleSet b c ⊆ [0, 1)`. -/
theorem allSuperExpSingleSet_subset_Ico (b c : ℝ) : allSuperExpSingleSet b c ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Inclusion `allSuperExpSingleSet b c ⊆ superExpSingleSet b c`. -/
theorem allSuperExpSingleSet_subset_superExpSingleSet (b c : ℝ) :
    allSuperExpSingleSet b c ⊆ superExpSingleSet b c :=
  fun _ ⟨hx, hall⟩ ↦ ⟨hx, (Filter.eventually_atTop.mpr ⟨1, hall⟩).frequently⟩

/-- Every element of `superExpSingleSet b c` is irrational when `0 < c`. -/
theorem irrational_of_mem_superExpSingleSet {b c x : ℝ} (hc : 0 < c)
    (hx : x ∈ superExpSingleSet b c) : Irrational x := by
  rw [irrational_iff_frequently_one_le_cfDigit hx.1]
  exact hx.2.mono fun n hn ↦ Nat.succ_le_of_lt (Nat.cast_pos.mp
    (lt_of_lt_of_le (Real.rpow_pos_of_pos hc (b ^ n)) hn))

/-- Every element of `allSuperExpSingleSet b c` is irrational when `0 < c`. -/
theorem irrational_of_mem_allSuperExpSingleSet {b c x : ℝ} (hc : 0 < c)
    (hx : x ∈ allSuperExpSingleSet b c) : Irrational x :=
  irrational_of_mem_superExpSingleSet hc (allSuperExpSingleSet_subset_superExpSingleSet b c hx)

end BasicDefs

/-! ### Fan–Liao–Wang–Wu Band Hausdorff Dimension Theorem -/

section BandDimension

/-- Dimension ratio sequence for the Fan–Liao–Wang–Wu band theorem:
`cfBandRatio s n = log (∏ k ∈ Icc 1 n, s k) / (2 * log (∏ k ∈ Icc 1 n, s k) + log (s (n + 1)))`. -/
noncomputable def cfBandRatio (s : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) /
    (2 * Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) + Real.log (s (n + 1) : ℝ))

/-- Definitional unfolding of `GenContFract.cfBandRatio`. -/
theorem cfBandRatio_def (s : ℕ → ℕ) (n : ℕ) :
    cfBandRatio s n =
      Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) /
        (2 * Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) + Real.log (s (n + 1) : ℝ)) :=
  rfl

private lemma one_le_prod_Icc_cast {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ n → 1 ≤ s n) (n : ℕ) :
    (1 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 n, (s k : ℝ) := by
  have hnat : 1 ≤ ∏ k ∈ Finset.Icc 1 n, s k :=
    Finset.one_le_prod fun k hk ↦ hs k (Finset.mem_Icc.mp hk).1
  simpa only [Nat.cast_prod, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hnat

private lemma log_prod_Icc_nonneg {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ n → 1 ≤ s n) (n : ℕ) :
    0 ≤ Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) :=
  Real.log_nonneg (one_le_prod_Icc_cast hs n)

/-- Nonnegativity of `cfBandRatio s n` when `∀ n, 1 ≤ n → 1 ≤ s n`. -/
theorem cfBandRatio_nonneg {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ n → 1 ≤ s n) (n : ℕ) :
    0 ≤ cfBandRatio s n := by
  rw [cfBandRatio_def]
  have h1 := log_prod_Icc_nonneg hs n
  have h2 : 0 ≤ Real.log (s (n + 1) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hs (n + 1) (Nat.succ_pos n))
  exact div_nonneg h1 (by linarith)

/-- Upper bound `cfBandRatio s n ≤ 1 / 2` when `∀ n, 1 ≤ n → 1 ≤ s n`. -/
theorem cfBandRatio_le_half {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ n → 1 ≤ s n) (n : ℕ) :
    cfBandRatio s n ≤ 1 / 2 := by
  rw [cfBandRatio_def]
  have h1 := log_prod_Icc_nonneg hs n
  have h2 : 0 ≤ Real.log (s (n + 1) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hs (n + 1) (Nat.succ_pos n))
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg zero_le_two h1) h2) with hden0 | hden_pos
  · have hl0 : Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) = 0 := by linarith
    rw [hl0, zero_div]; norm_num
  · rw [div_le_div_iff₀ hden_pos zero_lt_two]; linarith

/-- Lower boundedness of `cfBandRatio s` along `atTop`. -/
theorem bddBelow_cfBandRatio {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ n → 1 ≤ s n) :
    IsBoundedUnder (· ≥ ·) atTop (cfBandRatio s) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (cfBandRatio_nonneg hs))⟩

/-- Upper boundedness of `cfBandRatio s` along `atTop`. -/
theorem bddAbove_cfBandRatio {s : ℕ → ℕ} (hs : ∀ n, 1 ≤ n → 1 ≤ s n) :
    IsBoundedUnder (· ≤ ·) atTop (cfBandRatio s) :=
  ⟨1 / 2, eventually_map.mpr (Eventually.of_forall (cfBandRatio_le_half hs))⟩

private lemma ofReal_liminf_eq_liminf_ofReal {u : ℕ → ℝ}
    (hlo : ∀ n, 0 ≤ u n) (hhi : ∀ n, u n ≤ 1) :
    ENNReal.ofReal (Filter.liminf u atTop) =
      Filter.liminf (fun n ↦ ENNReal.ofReal (u n)) atTop := by
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, eventually_map.mpr (Eventually.of_forall hlo)⟩
  have hb_le : IsBoundedUnder (· ≤ ·) atTop u := ⟨1, eventually_map.mpr (Eventually.of_forall hhi)⟩
  have hcob_ge : IsCoboundedUnder (· ≥ ·) atTop u := hb_le.isCoboundedUnder_ge
  have hmon : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  exact hmon.map_liminf_of_continuousAt u ENNReal.continuous_ofReal.continuousAt hcob_ge hb_ge

section LowerBoundHelpers

private noncomputable def bandBranchCount (s : ℕ → ℕ) (N : ℝ) (k : ℕ) : ℕ :=
  ⌈N * (s (k + 1) : ℝ)⌉₊ - s (k + 1)

private lemma bandBranchCount_bounds {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N) (k : ℕ) :
    3 ≤ bandBranchCount s N k ∧
      (N - 1) * (s (k + 1) : ℝ) ≤ (bandBranchCount s N k : ℝ) ∧
      (bandBranchCount s N k : ℝ) ≤ N * (s (k + 1) : ℝ) ∧
      (s (k + 1) : ℝ) ≤ (bandBranchCount s N k : ℝ) := by
  have hs_ge : 3 ≤ s (k + 1) := hs3 (k + 1) (Nat.succ_pos k)
  have hs_real : (3 : ℝ) ≤ (s (k + 1) : ℝ) := by exact_mod_cast hs_ge
  have hNs_nonneg : 0 ≤ N * (s (k + 1) : ℝ) := by positivity
  have hceil_ge_2s : 2 * s (k + 1) ≤ ⌈N * (s (k + 1) : ℝ)⌉₊ := by
    by_contra hlt
    push Not at hlt
    have h1 : (⌈N * (s (k + 1) : ℝ)⌉₊ : ℝ) + 1 ≤ ((2 * s (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have h2 := Nat.le_ceil (N * (s (k + 1) : ℝ))
    have h3 : ((2 * s (k + 1) : ℕ) : ℝ) ≤ N * (s (k + 1) : ℝ) := by push_cast; nlinarith
    linarith
  have hle_ceil : s (k + 1) ≤ ⌈N * (s (k + 1) : ℝ)⌉₊ := by omega
  have hcast_sub :
      (bandBranchCount s N k : ℝ) = (⌈N * (s (k + 1) : ℝ)⌉₊ : ℝ) - (s (k + 1) : ℝ) := by
    rw [bandBranchCount, Nat.cast_sub hle_ceil]
  have hceil_bounds : N * (s (k + 1) : ℝ) ≤ (⌈N * (s (k + 1) : ℝ)⌉₊ : ℝ) ∧
      (⌈N * (s (k + 1) : ℝ)⌉₊ : ℝ) < N * (s (k + 1) : ℝ) + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hNs_nonneg⟩
  have hceil_ge_s3 : s (k + 1) + 3 ≤ ⌈N * (s (k + 1) : ℝ)⌉₊ := by omega
  refine ⟨by dsimp only [bandBranchCount]; omega, ?_, ?_, ?_⟩
  · rw [hcast_sub]; linarith
  · rw [hcast_sub]; linarith
  · have : (1 : ℝ) ≤ N - 1 := by linarith
    rw [hcast_sub]; nlinarith

private def bandSeq {s : ℕ → ℕ} {N : ℝ} (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) : ℕ → ℕ
  | 0 => 0
  | j + 1 => s (j + 1) + (ω j).val

private lemma bandSeq_mem_bounds {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) {j : ℕ} (hj : 1 ≤ j) :
    s j ≤ bandSeq ω j ∧ (bandSeq ω j : ℝ) < N * (s j : ℝ) ∧ 3 ≤ bandSeq ω j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [bandSeq]
  have hlt := (ω k).isLt
  dsimp only [bandBranchCount] at hlt
  have hs_ge : 3 ≤ s (k + 1) := hs3 (k + 1) (Nat.succ_pos k)
  have hceil_lt : s (k + 1) + (ω k).val < ⌈N * (s (k + 1) : ℝ)⌉₊ := by omega
  have hltR : (s (k + 1) + (ω k).val : ℝ) < N * (s (k + 1) : ℝ) := by
    have := Nat.lt_ceil.mp hceil_lt
    exact_mod_cast this
  refine ⟨Nat.le_add_right _ _, by push_cast; exact hltR, by omega⟩

private lemma bandSeq_congr {s : ℕ → ℕ} {N : ℝ}
    {ω ω' : ∀ j : ℕ, Fin (bandBranchCount s N j)} {k : ℕ}
    (h : ∀ j < k, ω j = ω' j) : ∀ j, 1 ≤ j → j ≤ k → bandSeq ω j = bandSeq ω' j := by
  intro j hj1 hjk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  simp only [bandSeq, h i (by omega)]

private lemma cfDenSeq_bandSeq_le {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) (k : ℕ) :
    (cfDenSeq (bandSeq ω) k : ℝ) ≤ (N + 1) ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) := by
  have hpos : ∀ j < k, (0 : ℝ) ≤ (bandSeq ω (j + 1) : ℝ) := fun _ _ ↦ Nat.cast_nonneg _
  have hcast : (cfDenSeq (bandSeq ω) k : ℝ) =
      cfDen (fun j ↦ (bandSeq ω (j + 1) : ℝ)) k := by
    rw [cfDenSeq_def]
    simpa using map_cfDen (Nat.castRingHom ℝ) (fun j ↦ bandSeq ω (j + 1)) k
  rw [hcast]
  refine (cfDen_le_prod_add_one hpos).trans ?_
  have hprod_eq : (N + 1) ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) =
      ∏ i ∈ Finset.range k, ((N + 1) * (s (i + 1) : ℝ)) := by
    have hIcc : ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) = ∏ i ∈ Finset.range k, (s (i + 1) : ℝ) := by
      rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from rfl, Finset.prod_Ico_eq_prod_range,
        Nat.add_sub_cancel]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [add_comm 1 i]
    rw [hIcc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod_eq]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  · have hb := (bandSeq_mem_bounds hs3 ω (Nat.succ_pos i)).2.1
    have hs1 : (1 : ℝ) ≤ s (i + 1) := by
      exact_mod_cast le_trans (by omega) (hs3 (i + 1) (Nat.succ_pos i))
    linarith

private noncomputable def bandLeft {s : ℕ → ℕ} {N : ℝ} (k : ℕ)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) : ℝ :=
  match k with
  | 0 => 0
  | k + 1 =>
    if Even (k + 1) then
      cylinderParamEval (bandSeq ω) (k + 1) (1 / (⌈N * (s (k + 2) : ℝ)⌉₊ : ℝ))
    else
      cylinderParamEval (bandSeq ω) (k + 1) (1 / (s (k + 2) : ℝ))

private noncomputable def bandRight {s : ℕ → ℕ} {N : ℝ} (k : ℕ)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) : ℝ :=
  match k with
  | 0 => 1
  | k + 1 =>
    if Even (k + 1) then
      cylinderParamEval (bandSeq ω) (k + 1) (1 / (s (k + 2) : ℝ))
    else
      cylinderParamEval (bandSeq ω) (k + 1) (1 / (⌈N * (s (k + 2) : ℝ)⌉₊ : ℝ))

private lemma band_endpoints_in_Ico {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N) (n : ℕ) :
    0 < 1 / (⌈N * (s (n + 1) : ℝ)⌉₊ : ℝ) ∧
      1 / (⌈N * (s (n + 1) : ℝ)⌉₊ : ℝ) < 1 / (s (n + 1) : ℝ) ∧
      1 / (s (n + 1) : ℝ) ≤ 1 / 3 := by
  have hs_ge : (3 : ℝ) ≤ s (n + 1) := by exact_mod_cast hs3 (n + 1) (Nat.succ_pos n)
  have hceil_gt : (s (n + 1) : ℝ) < ⌈N * (s (n + 1) : ℝ)⌉₊ := by
    have h1 : (s (n + 1) : ℝ) < N * (s (n + 1) : ℝ) := by nlinarith
    exact h1.trans_le (Nat.le_ceil _)
  refine ⟨by positivity, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt (by positivity) hceil_gt
  · exact one_div_le_one_div_of_le (by norm_num) hs_ge

private lemma band_child_t_bounds {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) (n : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / (⌈N * (s (n + 1) : ℝ)⌉₊ : ℝ) ≤ gaussBranch (bandSeq ω (n + 1) : ℝ) t ∧
      gaussBranch (bandSeq ω (n + 1) : ℝ) t ≤ 1 / (s (n + 1) : ℝ) := by
  have hb := bandSeq_mem_bounds hs3 ω (Nat.succ_pos n)
  have hs_ge : (3 : ℝ) ≤ s (n + 1) := by exact_mod_cast hs3 (n + 1) (Nat.succ_pos n)
  have ha_ge : (s (n + 1) : ℝ) ≤ bandSeq ω (n + 1) := by exact_mod_cast hb.1
  have hceil_ge : (bandSeq ω (n + 1) : ℝ) + 1 ≤ ⌈N * (s (n + 1) : ℝ)⌉₊ := by
    have h1 : bandSeq ω (n + 1) + 1 ≤ ⌈N * (s (n + 1) : ℝ)⌉₊ := by
      have := (ω n).isLt
      dsimp only [bandBranchCount] at this
      have h3 : 3 ≤ s (n + 1) := hs3 (n + 1) (Nat.succ_pos n)
      have hceil_ge_2s : 2 * s (n + 1) ≤ ⌈N * (s (n + 1) : ℝ)⌉₊ := by
        by_contra hlt
        push Not at hlt
        have h1 : (⌈N * (s (n + 1) : ℝ)⌉₊ : ℝ) + 1 ≤ ((2 * s (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast hlt
        have h2 := Nat.le_ceil (N * (s (n + 1) : ℝ))
        have h3 : ((2 * s (n + 1) : ℕ) : ℝ) ≤ N * (s (n + 1) : ℝ) := by push_cast; nlinarith
        linarith
      simp only [bandSeq]
      omega
    exact_mod_cast h1
  have hpos : 0 < (bandSeq ω (n + 1) : ℝ) + t := by linarith
  rw [gaussBranch_eq_inv, one_div, one_div]
  exact ⟨inv_anti₀ hpos (by linarith), inv_anti₀ (by linarith) (by linarith)⟩

private lemma band_interval_le_and_mem_closedCylinder {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) :
    bandLeft k ω ≤ bandRight k ω ∧
      Icc (bandLeft k ω) (bandRight k ω) ⊆ closedCylinder (bandSeq ω) k := by
  cases k with
  | zero => simp [bandLeft, bandRight]
  | succ m =>
    have ha : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ bandSeq ω j := fun j hj _ ↦
      by have := (bandSeq_mem_bounds hs3 ω hj).2.2; omega
    obtain ⟨h0, hlt, h3⟩ := band_endpoints_in_Ico hs3 hN (m + 1)
    have h1 : 1 / (s (m + 2) : ℝ) ≤ 1 := h3.trans (by norm_num)
    have hinv_pos : 0 ≤ 1 / (s (m + 2) : ℝ) := h0.le.trans hlt.le
    simp only [bandLeft, bandRight]
    rcases Nat.even_or_odd (m + 1) with he | ho
    · simp only [he, ↓reduceIte]
      have hm := (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
      refine ⟨hm h0.le hinv_pos hlt.le, ?_⟩
      rw [closedCylinder_eq_image ha]
      intro x ⟨hx1, hx2⟩
      have hL : cylinderParamEval (bandSeq ω) (m + 1) 0 ≤
          cylinderParamEval (bandSeq ω) (m + 1) (1 / (⌈N * (s (m + 2) : ℝ)⌉₊ : ℝ)) :=
        hm le_rfl h0.le h0.le
      have hR : cylinderParamEval (bandSeq ω) (m + 1) (1 / (s (m + 2) : ℝ)) ≤
          cylinderParamEval (bandSeq ω) (m + 1) 1 :=
        hm hinv_pos zero_le_one h1
      have hsub : x ∈ closedCylinder (bandSeq ω) (m + 1) := by
        rw [closedCylinder_def, cylinderLeft_def, cylinderRight_def]
        simp only [he, ↓reduceIte, mem_Icc]
        exact ⟨hL.trans hx1, hx2.trans hR⟩
      rwa [closedCylinder_eq_image ha] at hsub
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
      have hm := (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
      refine ⟨hm h0.le hinv_pos hlt.le, ?_⟩
      rw [closedCylinder_eq_image ha]
      intro x ⟨hx1, hx2⟩
      have hL : cylinderParamEval (bandSeq ω) (m + 1) 1 ≤
          cylinderParamEval (bandSeq ω) (m + 1) (1 / (s (m + 2) : ℝ)) :=
        hm hinv_pos zero_le_one h1
      have hR : cylinderParamEval (bandSeq ω) (m + 1) (1 / (⌈N * (s (m + 2) : ℝ)⌉₊ : ℝ)) ≤
          cylinderParamEval (bandSeq ω) (m + 1) 0 :=
        hm le_rfl h0.le h0.le
      have hsub : x ∈ closedCylinder (bandSeq ω) (m + 1) := by
        rw [closedCylinder_def, cylinderLeft_def, cylinderRight_def]
        simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, mem_Icc]
        exact ⟨hL.trans hx1, hx2.trans hR⟩
      rwa [closedCylinder_eq_image ha] at hsub

private lemma band_interval_eq_image {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N) (m : ℕ)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) :
    Icc (bandLeft (m + 1) ω) (bandRight (m + 1) ω) =
      cylinderParamEval (bandSeq ω) (m + 1) ''
        Icc (1 / (⌈N * (s (m + 2) : ℝ)⌉₊ : ℝ)) (1 / (s (m + 2) : ℝ)) := by
  have ha : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ bandSeq ω j := fun j hj _ ↦
    by have := (bandSeq_mem_bounds hs3 ω hj).2.2; omega
  obtain ⟨h0, hlt, h3⟩ := band_endpoints_in_Ico hs3 hN (m + 1)
  have h1 : 1 / (s (m + 2) : ℝ) ≤ 1 := h3.trans (by norm_num)
  have hcont : ContinuousOn (cylinderParamEval (bandSeq ω) (m + 1))
      (Icc (1 / (⌈N * (s (m + 2) : ℝ)⌉₊ : ℝ)) (1 / (s (m + 2) : ℝ))) :=
    (continuousOn_cylinderParamEval ha).mono fun _ hx ↦ h0.le.trans hx.1
  ext x; constructor
  · intro hx
    simp only [bandLeft, bandRight] at hx
    rcases Nat.even_or_odd (m + 1) with he | ho
    · simp only [he, ↓reduceIte, mem_Icc] at hx
      exact intermediate_value_Icc hlt.le hcont hx
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, mem_Icc] at hx
      exact intermediate_value_Icc' hlt.le hcont hx
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht0 : 0 ≤ t := h0.le.trans ht1
    have hinv_pos : 0 ≤ 1 / (s (m + 2) : ℝ) := h0.le.trans hlt.le
    simp only [bandLeft, bandRight]
    rcases Nat.even_or_odd (m + 1) with he | ho
    · simp only [he, ↓reduceIte, mem_Icc]
      have hm := (strictMonoOn_cylinderParamEval_of_even ha he).monotoneOn
      exact ⟨hm h0.le ht0 ht1, hm ht0 hinv_pos ht2⟩
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte, mem_Icc]
      have hm := (strictAntiOn_cylinderParamEval_of_odd ha ho).antitoneOn
      exact ⟨hm ht0 hinv_pos ht2, hm h0.le ht0 ht1⟩

private lemma band_interval_succ_subset {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N) (k : ℕ)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) :
    Icc (bandLeft (k + 1) ω) (bandRight (k + 1) ω) ⊆ Icc (bandLeft k ω) (bandRight k ω) := by
  cases k with
  | zero =>
    have ha : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ bandSeq ω j := fun j hj _ ↦
      by have := (bandSeq_mem_bounds hs3 ω hj).2.2; omega
    simp only [bandLeft, bandRight]
    exact (band_interval_le_and_mem_closedCylinder hs3 hN 1 ω).2.trans
      (by simpa only [closedCylinder_zero] using closedCylinder_subset_Icc_zero_one ha)
  | succ m =>
    rw [band_interval_eq_image hs3 hN (m + 1) ω, band_interval_eq_image hs3 hN m ω]
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht0 : 0 ≤ t := (band_endpoints_in_Ico hs3 hN (m + 2)).1.le.trans ht1
    have ht1' : t ≤ 1 := ht2.trans ((band_endpoints_in_Ico hs3 hN (m + 2)).2.2.trans (by norm_num))
    have ha1 : (1 : ℝ) ≤ bandSeq ω (m + 2) := by
      exact_mod_cast le_trans (by omega) (bandSeq_mem_bounds hs3 ω (by omega)).2.2
    have hpos : 0 < (bandSeq ω (m + 2) : ℝ) + t := by linarith
    refine ⟨gaussBranch (bandSeq ω (m + 2) : ℝ) t,
      band_child_t_bounds hs3 hN ω (m + 1) t ht0 ht1',
      (cylinderParamEval_succ (bandSeq ω) (m + 1) hpos).symm⟩

private lemma band_interval_dep {s : ℕ → ℕ} {N : ℝ} (k : ℕ)
    (ω ω' : ∀ j : ℕ, Fin (bandBranchCount s N j)) (h : ∀ j < k, ω j = ω' j) :
    bandLeft k ω = bandLeft k ω' ∧ bandRight k ω = bandRight k ω' := by
  cases k with
  | zero => exact ⟨rfl, rfl⟩
  | succ m =>
    have hcongr := cylinderParamEval_congr (bandSeq_congr h)
    simp only [bandLeft, bandRight]
    split_ifs <;> exact ⟨hcongr _, hcongr _⟩

private noncomputable def bandGap (s : ℕ → ℕ) (N : ℝ) (k : ℕ) : ℝ :=
  1 / (6 * ((N + 1) ^ (k + 1) * ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ)) ^ 2)

private lemma bandGap_pos {s : ℕ → ℕ} {N : ℝ} (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N)
    (k : ℕ) : 0 < bandGap s N k := by
  have hprod : 0 < ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) :=
    Finset.prod_pos fun i hi ↦ by
      exact_mod_cast lt_of_lt_of_le (by omega) (hs3 i (Finset.mem_Icc.mp hi).1)
  rw [bandGap]; positivity

private lemma bandGap_anti {s : ℕ → ℕ} {N : ℝ} (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N)
    (k : ℕ) : bandGap s N (k + 1) ≤ bandGap s N k := by
  rw [bandGap, bandGap]
  refine one_div_le_one_div_of_le (by
    have h1 := bandGap_pos hs3 hN k
    rw [bandGap] at h1
    exact (one_div_pos.mp h1)) ?_
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hprod_le : ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) ≤
      ∏ i ∈ Finset.Icc 1 (k + 2), (s i : ℝ) := by
    have hstep : ∏ i ∈ Finset.Icc 1 (k + 2), (s i : ℝ) =
        (∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ)) * (s (k + 2) : ℝ) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Finset.prod_Icc_succ_top (by omega)]
    rw [hstep]
    refine le_mul_of_one_le_right hprod_nn ?_
    have := hs3 (k + 2) (by omega)
    exact_mod_cast le_trans (by omega) this
  have hpow_le : (N + 1) ^ (k + 1) ≤ (N + 1) ^ (k + 2) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have hmul_nn : 0 ≤ (N + 1) ^ (k + 1) * ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) := by positivity
  have hmul_le : (N + 1) ^ (k + 1) * ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) ≤
      (N + 1) ^ (k + 2) * ∏ i ∈ Finset.Icc 1 (k + 2), (s i : ℝ) :=
    mul_le_mul hpow_le hprod_le hprod_nn (by positivity)
  have hsq : ((N + 1) ^ (k + 1) * ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ)) ^ 2 ≤
      ((N + 1) ^ (k + 2) * ∏ i ∈ Finset.Icc 1 (k + 2), (s i : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hmul_nn hmul_le 2
  linarith

private lemma band_gap_sep {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N)
    (k : ℕ) (ω ω' : ∀ j : ℕ, Fin (bandBranchCount s N j))
    (hpre : ∀ j < k, ω j = ω' j) (hne : ω k ≠ ω' k)
    (x : ℝ) (hx : x ∈ Icc (bandLeft (k + 1) ω) (bandRight (k + 1) ω))
    (y : ℝ) (hy : y ∈ Icc (bandLeft (k + 1) ω') (bandRight (k + 1) ω')) :
    bandGap s N k ≤ |x - y| := by
  have hsym : ∀ (u v : ∀ j : ℕ, Fin (bandBranchCount s N j)),
      (∀ j < k, u j = v j) → (u k).val < (v k).val →
      ∀ a ∈ Icc (bandLeft (k + 1) u) (bandRight (k + 1) u),
      ∀ b ∈ Icc (bandLeft (k + 1) v) (bandRight (k + 1) v),
      bandGap s N k ≤ |a - b| := by
    intro u v huv hlt a ha b hb
    have hsu : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ bandSeq u j := fun j hj _ ↦
      by have := (bandSeq_mem_bounds hs3 u hj).2.2; omega
    have hsv : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ bandSeq v j := fun j hj _ ↦
      by have := (bandSeq_mem_bounds hs3 v hj).2.2; omega
    have hsk : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ bandSeq u j := fun j hj1 hjk ↦ hsu j hj1 (by omega)
    rw [band_interval_eq_image hs3 hN k u] at ha
    rw [band_interval_eq_image hs3 hN k v] at hb
    obtain ⟨ta, ⟨hta1, hta2⟩, rfl⟩ := ha
    obtain ⟨tb, ⟨htb1, htb2⟩, rfl⟩ := hb
    have hcongr_v : cylinderParamEval (bandSeq v) (k + 1) tb =
        cylinderParamEval (Function.update (bandSeq u) (k + 1) (bandSeq v (k + 1))) (k + 1) tb :=
      cylinderParamEval_congr (fun j hj1 hjk ↦ by
        rcases eq_or_lt_of_le hjk with rfl | hjk'
        · simp
        · rw [Function.update_of_ne hjk'.ne]; exact (bandSeq_congr huv j hj1 (by omega)).symm) tb
    rw [hcongr_v]
    have hta_pos : 0 < (bandSeq u (k + 1) : ℝ) + ta := by
      have := (band_endpoints_in_Ico hs3 hN (k + 1)).1
      have : (1 : ℝ) ≤ bandSeq u (k + 1) := by exact_mod_cast hsu (k + 1) (by omega) le_rfl
      linarith
    have htb_pos : 0 < (bandSeq v (k + 1) : ℝ) + tb := by
      have := (band_endpoints_in_Ico hs3 hN (k + 1)).1
      have : (1 : ℝ) ≤ bandSeq v (k + 1) := by exact_mod_cast hsv (k + 1) (by omega) le_rfl
      linarith
    have hstep_u : cylinderParamEval (bandSeq u) (k + 1) ta =
        cylinderParamEval (bandSeq u) k (gaussBranch (bandSeq u (k + 1) : ℝ) ta) :=
      cylinderParamEval_succ (bandSeq u) k hta_pos
    have hstep_v : cylinderParamEval (Function.update (bandSeq u) (k + 1) (bandSeq v (k + 1)))
        (k + 1) tb =
        cylinderParamEval (bandSeq u) k (gaussBranch (bandSeq v (k + 1) : ℝ) tb) := by
      rw [cylinderParamEval_succ _ k (by simpa using htb_pos)]
      simp only [Function.update_self]
      exact cylinderParamEval_congr (fun j _ hjk ↦ by simp [show j ≠ k + 1 by omega]) _
    rw [hstep_u, hstep_v]
    have hga_nn : 0 ≤ gaussBranch (bandSeq u (k + 1) : ℝ) ta := by
      rw [gaussBranch_eq_inv]; positivity
    have hgb_nn : 0 ≤ gaussBranch (bandSeq v (k + 1) : ℝ) tb := by
      rw [gaussBranch_eq_inv]; positivity
    have hta_le_third : ta ≤ 1 / 3 := hta2.trans (band_endpoints_in_Ico hs3 hN (k + 1)).2.2
    have hga_gt : 1 / ((bandSeq u (k + 1) : ℝ) + 1 / 3) ≤
        gaussBranch (bandSeq u (k + 1) : ℝ) ta := by
      rw [gaussBranch_eq_inv, one_div]; exact inv_anti₀ hta_pos (by linarith)
    have hgb_le : gaussBranch (bandSeq v (k + 1) : ℝ) tb ≤
        1 / ((bandSeq u (k + 1) : ℝ) + 1) := by
      rw [gaussBranch_eq_inv, one_div]
      have htb0 : 0 ≤ tb := (band_endpoints_in_Ico hs3 hN (k + 1)).1.le.trans htb1
      have hlt_seq : (bandSeq u (k + 1) : ℝ) + 1 ≤ bandSeq v (k + 1) := by
        have : bandSeq u (k + 1) < bandSeq v (k + 1) := by simp only [bandSeq]; omega
        exact_mod_cast Nat.succ_le_of_lt this
      exact inv_anti₀ (by
        have : (1 : ℝ) ≤ bandSeq u (k + 1) := by exact_mod_cast hsu (k + 1) (by omega) le_rfl
        linarith) (by linarith)
    have hga_le_one : gaussBranch (bandSeq u (k + 1) : ℝ) ta ≤ 1 := by
      rw [gaussBranch_eq_inv]
      have : (1 : ℝ) ≤ bandSeq u (k + 1) := by exact_mod_cast hsu (k + 1) (by omega) le_rfl
      have hta0 : 0 ≤ ta := (band_endpoints_in_Ico hs3 hN (k + 1)).1.le.trans hta1
      exact inv_le_one_of_one_le₀ (by linarith)
    have hgb_le_one : gaussBranch (bandSeq v (k + 1) : ℝ) tb ≤ 1 := by
      rw [gaussBranch_eq_inv]
      have : (1 : ℝ) ≤ bandSeq v (k + 1) := by exact_mod_cast hsv (k + 1) (by omega) le_rfl
      have htb0 : 0 ≤ tb := (band_endpoints_in_Ico hs3 hN (k + 1)).1.le.trans htb1
      exact inv_le_one_of_one_le₀ (by linarith)
    have hdiff := cylinderParamEval_sub hsk hgb_nn hga_nn
    have hden_le : ((cfDenSeq (bandSeq u) k : ℝ) +
        gaussBranch (bandSeq u (k + 1) : ℝ) ta * (cfDenPrev (bandSeq u) k : ℝ)) *
        ((cfDenSeq (bandSeq u) k : ℝ) +
        gaussBranch (bandSeq v (k + 1) : ℝ) tb * (cfDenPrev (bandSeq u) k : ℝ)) ≤
        4 * (cfDenSeq (bandSeq u) k : ℝ) ^ 2 := by
      have hprev : (cfDenPrev (bandSeq u) k : ℝ) ≤ cfDenSeq (bandSeq u) k := by
        exact_mod_cast cfDenPrev_le_cfDenSeq hsk
      have hq_nn : 0 ≤ (cfDenSeq (bandSeq u) k : ℝ) := Nat.cast_nonneg _
      have hqp_nn : 0 ≤ (cfDenPrev (bandSeq u) k : ℝ) := Nat.cast_nonneg _
      have h1 : (cfDenSeq (bandSeq u) k : ℝ) +
          gaussBranch (bandSeq u (k + 1) : ℝ) ta * (cfDenPrev (bandSeq u) k : ℝ) ≤
          2 * cfDenSeq (bandSeq u) k := by nlinarith
      have h2 : (cfDenSeq (bandSeq u) k : ℝ) +
          gaussBranch (bandSeq v (k + 1) : ℝ) tb * (cfDenPrev (bandSeq u) k : ℝ) ≤
          2 * cfDenSeq (bandSeq u) k := by nlinarith
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hden_pos : 0 < ((cfDenSeq (bandSeq u) k : ℝ) +
        gaussBranch (bandSeq u (k + 1) : ℝ) ta * (cfDenPrev (bandSeq u) k : ℝ)) *
        ((cfDenSeq (bandSeq u) k : ℝ) +
        gaussBranch (bandSeq v (k + 1) : ℝ) tb * (cfDenPrev (bandSeq u) k : ℝ)) :=
      mul_pos (cylinderParamEval_den_pos hsk hga_nn) (cylinderParamEval_den_pos hsk hgb_nn)
    have hdt : (2 / 3 : ℝ) / ((bandSeq u (k + 1) : ℝ) + 1) ^ 2 ≤
        gaussBranch (bandSeq u (k + 1) : ℝ) ta - gaussBranch (bandSeq v (k + 1) : ℝ) tb := by
      have hm1 : (1 : ℝ) ≤ bandSeq u (k + 1) := by exact_mod_cast hsu (k + 1) (by omega) le_rfl
      have hsub_t : 1 / ((bandSeq u (k + 1) : ℝ) + 1 / 3) - 1 / ((bandSeq u (k + 1) : ℝ) + 1) =
          (2 / 3 : ℝ) / (((bandSeq u (k + 1) : ℝ) + 1 / 3) * ((bandSeq u (k + 1) : ℝ) + 1)) := by
        field_simp [(by linarith : (bandSeq u (k + 1) : ℝ) + 1 / 3 ≠ 0),
          (by linarith : (bandSeq u (k + 1) : ℝ) + 1 ≠ 0)]
        ring
      have hge_t : (2 / 3 : ℝ) / ((bandSeq u (k + 1) : ℝ) + 1) ^ 2 ≤
          1 / ((bandSeq u (k + 1) : ℝ) + 1 / 3) - 1 / ((bandSeq u (k + 1) : ℝ) + 1) := by
        rw [hsub_t]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hdt_nn : 0 ≤ gaussBranch (bandSeq u (k + 1) : ℝ) ta -
        gaussBranch (bandSeq v (k + 1) : ℝ) tb := (by positivity : (0 : ℝ) ≤ _).trans hdt
    have habs : |cylinderParamEval (bandSeq u) k (gaussBranch (bandSeq u (k + 1) : ℝ) ta) -
        cylinderParamEval (bandSeq u) k (gaussBranch (bandSeq v (k + 1) : ℝ) tb)| =
        (gaussBranch (bandSeq u (k + 1) : ℝ) ta - gaussBranch (bandSeq v (k + 1) : ℝ) tb) /
        (((cfDenSeq (bandSeq u) k : ℝ) +
          gaussBranch (bandSeq u (k + 1) : ℝ) ta * (cfDenPrev (bandSeq u) k : ℝ)) *
         ((cfDenSeq (bandSeq u) k : ℝ) +
          gaussBranch (bandSeq v (k + 1) : ℝ) tb * (cfDenPrev (bandSeq u) k : ℝ))) := by
      rw [hdiff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hdt_nn, abs_of_pos hden_pos]
    rw [habs]
    have hq_pos : 0 < (cfDenSeq (bandSeq u) k : ℝ) := Nat.cast_pos.mpr (cfDenSeq_pos hsk)
    have hstep1 :
        (2 / 3 : ℝ) / (4 * ((cfDenSeq (bandSeq u) k : ℝ) * ((bandSeq u (k + 1) : ℝ) + 1)) ^ 2) ≤
        (gaussBranch (bandSeq u (k + 1) : ℝ) ta - gaussBranch (bandSeq v (k + 1) : ℝ) tb) /
        (((cfDenSeq (bandSeq u) k : ℝ) +
          gaussBranch (bandSeq u (k + 1) : ℝ) ta * (cfDenPrev (bandSeq u) k : ℝ)) *
         ((cfDenSeq (bandSeq u) k : ℝ) +
          gaussBranch (bandSeq v (k + 1) : ℝ) tb * (cfDenPrev (bandSeq u) k : ℝ))) := by
      have hne_u1 : (bandSeq u (k + 1) : ℝ) + 1 ≠ 0 := by positivity
      calc (2 / 3 : ℝ) /
            (4 * ((cfDenSeq (bandSeq u) k : ℝ) * ((bandSeq u (k + 1) : ℝ) + 1)) ^ 2)
          = ((2 / 3 : ℝ) / ((bandSeq u (k + 1) : ℝ) + 1) ^ 2) /
              (4 * (cfDenSeq (bandSeq u) k : ℝ) ^ 2) := by
            field_simp [hq_pos.ne', hne_u1]
        _ ≤ (gaussBranch (bandSeq u (k + 1) : ℝ) ta - gaussBranch (bandSeq v (k + 1) : ℝ) tb) /
            (4 * (cfDenSeq (bandSeq u) k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hdt (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hdt_nn hden_pos hden_le
    refine le_trans ?_ hstep1
    have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) :=
      Finset.prod_pos fun i hi ↦ by
        exact_mod_cast lt_of_lt_of_le (by omega) (hs3 i (Finset.mem_Icc.mp hi).1)
    have hden_bound : (cfDenSeq (bandSeq u) k : ℝ) * ((bandSeq u (k + 1) : ℝ) + 1) ≤
        (N + 1) ^ (k + 1) * ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) := by
      have hqk := cfDenSeq_bandSeq_le hs3 u k
      have hk1 : (bandSeq u (k + 1) : ℝ) + 1 ≤ (N + 1) * (s (k + 1) : ℝ) := by
        have hb' := (bandSeq_mem_bounds hs3 u (Nat.succ_pos k)).2.1
        have hs1 : (1 : ℝ) ≤ s (k + 1) := by
          exact_mod_cast le_trans (by omega) (hs3 (k + 1) (Nat.succ_pos k))
        linarith
      calc (cfDenSeq (bandSeq u) k : ℝ) * ((bandSeq u (k + 1) : ℝ) + 1)
          ≤ ((N + 1) ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) * ((N + 1) * (s (k + 1) : ℝ)) :=
            mul_le_mul hqk hk1 (by positivity) (by positivity)
        _ = (N + 1) ^ (k + 1) * ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) := by
            have hstep : ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) =
                (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) * (s (k + 1) : ℝ) := by
              rw [show (1 : ℕ) = Nat.succ 0 from rfl, Finset.prod_Icc_succ_top (Nat.succ_pos k)]
            rw [hstep, pow_succ]
            ring
    have hsq_bound : ((cfDenSeq (bandSeq u) k : ℝ) * ((bandSeq u (k + 1) : ℝ) + 1)) ^ 2 ≤
        ((N + 1) ^ (k + 1) * ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_bound 2
    rw [bandGap]
    have hne_u1 : (bandSeq u (k + 1) : ℝ) + 1 ≠ 0 := by positivity
    have h6eq : (2 / 3 : ℝ) /
        (4 * ((cfDenSeq (bandSeq u) k : ℝ) * ((bandSeq u (k + 1) : ℝ) + 1)) ^ 2) =
        1 / (6 * ((cfDenSeq (bandSeq u) k : ℝ) * ((bandSeq u (k + 1) : ℝ) + 1)) ^ 2) := by
      field_simp [hq_pos.ne', hne_u1]
      norm_num
    rw [h6eq]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hsym ω ω' hpre hlt x hx y hy
  · rw [abs_sub_comm]
    exact hsym ω' ω (fun j hj ↦ (hpre j hj).symm) hgt y hy x hx

private lemma prod_Icc_one_eq_prod_range {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ j ∈ Finset.range n, f (j + 1) := by
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.prod_Ico_eq_prod_range,
    Nat.add_sub_cancel]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm 1 j]

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ j ∈ Finset.range n, f (j + 1) := by
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]

private lemma cesaro_inv_log_tendsto_zero {s : ℕ → ℕ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hs_top : Tendsto s atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ))) atTop (𝓝 0) := by
  have hs_real_top : Tendsto (fun k : ℕ ↦ (s k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs_top
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (s (k + 1) : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hs_real_top).comp (tendsto_add_atTop_nat 1)
  have havg_top : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hlog_top (max 0 (2 * M))
    have hlog_nn : ∀ k : ℕ, 0 ≤ Real.log (s (k + 1) : ℝ) := fun k ↦
      Real.log_nonneg (by exact_mod_cast le_trans (by omega) (hs3 (k + 1) (Nat.succ_pos k)))
    refine ⟨max (2 * K) 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
    have hKn : K ≤ n := le_trans (by omega) hn
    have hsum_ge : ∑ k ∈ Finset.Ico K n, Real.log (s (k + 1) : ℝ) ≤
        ∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ hlog_nn k)
      rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2
    have hterm_ge : ((n - K : ℕ) : ℝ) * max 0 (2 * M) ≤
        ∑ k ∈ Finset.Ico K n, Real.log (s (k + 1) : ℝ) := by
      calc ((n - K : ℕ) : ℝ) * max 0 (2 * M)
          = ∑ _k ∈ Finset.Ico K n, max 0 (2 * M) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico K n, Real.log (s (k + 1) : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ hK k (Finset.mem_Ico.mp hk).1
    have hn_half : (n : ℝ) / 2 ≤ ((n - K : ℕ) : ℝ) := by
      have h2K : 2 * K ≤ n := le_trans (le_max_left _ _) hn
      have h2Kr : 2 * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2K
      rw [Nat.cast_sub hKn]; linarith
    calc M ≤ ((n : ℝ) / 2) * max 0 (2 * M) * (n : ℝ)⁻¹ := by
          have hdiv2 : (n : ℝ) / 2 * max 0 (2 * M) * (n : ℝ)⁻¹ = max 0 (2 * M) / 2 := by
            field_simp [hn_pos.ne']
          rw [hdiv2]; linarith [le_max_right (0 : ℝ) (2 * M)]
      _ ≤ ((n - K : ℕ) : ℝ) * max 0 (2 * M) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_half (le_max_left 0 (2 * M)))
            (by positivity)
      _ ≤ (∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ)) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hterm_ge.trans hsum_ge) (by positivity)
      _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ) := mul_comm _ _
  have hinv_zero : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ))⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp havg_top
  refine hinv_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_eq : Real.log (∏ k ∈ Finset.Icc 1 n, (s k : ℝ)) =
      ∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ) := by
    rw [Real.log_prod fun k hk ↦ by
        exact_mod_cast (lt_of_lt_of_le (by omega) (hs3 k (Finset.mem_Icc.mp hk).1)).ne']
    exact sum_Icc_one_eq_sum_range (fun k ↦ Real.log (s k : ℝ)) n
  have hsum_pos : ∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ) ≠ 0 := by
    have hlog1 : 0 < Real.log (s 1 : ℝ) := by
      have : (3 : ℝ) ≤ s 1 := by exact_mod_cast hs3 1 le_rfl
      exact Real.log_pos (by linarith)
    have hsum_ge1 : Real.log (s (0 + 1) : ℝ) ≤ ∑ k ∈ Finset.range n, Real.log (s (k + 1) : ℝ) :=
      Finset.single_le_sum (f := fun k ↦ Real.log (s (k + 1) : ℝ))
        (fun k _ ↦ Real.log_nonneg (by
          have := hs3 (k + 1) (Nat.succ_pos k)
          exact_mod_cast le_trans (by omega) this))
        (Finset.mem_range.mpr hn)
    linarith
  rw [hprod_eq]
  field_simp [hn_ne, hsum_pos]

private lemma band_tree_mem_cfBandSet {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N)
    (ω : ∀ j : ℕ, Fin (bandBranchCount s N j)) {x : ℝ}
    (hx : ∀ k, x ∈ Icc (bandLeft k ω) (bandRight k ω)) :
    x ∈ cfBandSet s N := by
  have hmem_cyl : ∀ k : ℕ, x ∈ closedCylinder (bandSeq ω) k := fun k ↦
    (band_interval_le_and_mem_closedCylinder hs3 hN k ω).2 (hx k)
  have ha : ∀ i, 1 ≤ i → 1 ≤ bandSeq ω i := fun i hi ↦
    by have := (bandSeq_mem_bounds hs3 ω hi).2.2; omega
  have hx_eq : x = infEvalInt 0 (bandSeq ω) := by
    have hmem_inter : x ∈ ⋂ k : ℕ, closedCylinder (bandSeq ω) k := mem_iInter.mpr hmem_cyl
    rw [iInter_closedCylinder_eq_singleton ha] at hmem_inter
    exact mem_singleton_iff.mp hmem_inter
  rw [hx_eq, mem_cfBandSet_iff]
  refine ⟨⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩, fun n hn ↦ ?_⟩
  rw [cfDigit_infEvalInt_zero ha hn]
  have hb := bandSeq_mem_bounds hs3 ω hn
  exact ⟨by exact_mod_cast hb.1, hb.2.1⟩

private lemma liminf_sub_tendsto_zero {u e : ℕ → ℝ} (hbu : IsBoundedUnder (· ≥ ·) atTop u)
    (hbo : IsBoundedUnder (· ≤ ·) atTop u) (he : Tendsto e atTop (𝓝 0)) :
    Filter.liminf u atTop = Filter.liminf (fun k ↦ u k - e k) atTop := by
  have hsub_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ u k - e k) := by
    obtain ⟨M, hM⟩ := he.isBoundedUnder_le
    obtain ⟨m, hm⟩ := hbu
    exact ⟨m - M, eventually_map.mpr (by
      filter_upwards [eventually_map.mp hm, eventually_map.mp hM] with k h1 h2
      linarith)⟩
  have hsub_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ u k - e k) := by
    obtain ⟨m, hm⟩ := he.isBoundedUnder_ge
    obtain ⟨M, hM⟩ := hbo
    exact ⟨M - m, eventually_map.mpr (by
      filter_upwards [eventually_map.mp hM, eventually_map.mp hm] with k h1 h2
      linarith)⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    let ε := (Filter.liminf u atTop - c) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hc)
    have hε_eq : c = Filter.liminf u atTop - 2 * ε := by dsimp only [ε]; ring
    have hev1 := eventually_lt_of_lt_liminf (b := Filter.liminf u atTop - ε) (by linarith) hbu
    refine le_liminf_of_le hsub_le.isCoboundedUnder_ge ?_
    filter_upwards [hev1, he.eventually (gt_mem_nhds hε)] with k hk1 hk2
    linarith
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    let ε := (Filter.liminf (fun k ↦ u k - e k) atTop - c) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hc)
    have hε_eq : c = Filter.liminf (fun k ↦ u k - e k) atTop - 2 * ε := by dsimp only [ε]; ring
    have hev1 := eventually_lt_of_lt_liminf
      (b := Filter.liminf (fun k ↦ u k - e k) atTop - ε) (by linarith) hsub_ge
    refine le_liminf_of_le hbo.isCoboundedUnder_ge ?_
    filter_upwards [hev1, he.eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with k hk1 hk2
    linarith

private lemma band_ratio_ptwise_le {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hN : 2 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    let L := Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ))
    let err := ((k : ℝ) * Real.log (N - 1) + 2 * ((k + 1 : ℕ) : ℝ) * Real.log (N + 1) +
        Real.log 6) / L
    cfBandRatio s k - err ≤
      Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) /
        (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k)) ∧
    Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) /
        (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k)) ≤ 1 := by
  dsimp only
  have hs1 : ∀ n, 1 ≤ n → 1 ≤ s n := fun n hn ↦ le_trans (by omega) (hs3 n hn)
  have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) :=
    Finset.prod_pos fun i hi ↦ by
      exact_mod_cast lt_of_lt_of_le (by omega) (hs3 i (Finset.mem_Icc.mp hi).1)
  have hP_ge_3 : (3 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) := by
    have hnat : 3 ≤ ∏ i ∈ Finset.Icc 1 k, s i := by
      calc 3 ≤ s 1 := hs3 1 le_rfl
        _ ≤ ∏ i ∈ Finset.Icc 1 k, s i :=
          Finset.single_le_prod (fun i hi ↦ hs1 i (Finset.mem_Icc.mp hi).1)
            (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
    simpa only [Nat.cast_prod, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hL_pos : 0 < Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) := Real.log_pos (by linarith)
  have hsk1_ge_3 : (3 : ℝ) ≤ s (k + 1) := by exact_mod_cast hs3 (k + 1) (Nat.succ_pos k)
  have hlog_sk1_pos : 0 < Real.log (s (k + 1) : ℝ) := Real.log_pos (by linarith)
  have hprod_split : ∏ i ∈ Finset.Icc 1 (k + 1), (s i : ℝ) =
      (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) * (s (k + 1) : ℝ) := by
    rw [show (1 : ℕ) = Nat.succ 0 from rfl, Finset.prod_Icc_succ_top (Nat.succ_pos k)]
  have hsk_ne : (s (k + 1) : ℝ) ≠ 0 := by positivity
  have hP_ne : ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) ≠ 0 := hP_pos.ne'
  have hN1_ne : (N + 1) ^ (k + 1) ≠ 0 := (pow_pos (by linarith) (k + 1)).ne'
  have hpow2 : ((N + 1) ^ (k + 1)) ^ 2 = (N + 1) ^ (2 * (k + 1)) := by
    rw [← pow_mul]; ring_nf
  have hm_pos : 0 < ∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ) :=
    Finset.prod_pos fun j _ ↦ by
      exact_mod_cast lt_of_lt_of_le (by omega) (bandBranchCount_bounds hs3 hN j).1
  have hm_lo_prod : (N - 1) ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) ≤
      ∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ) := by
    have heq : (N - 1) ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) =
        ∏ j ∈ Finset.range k, ((N - 1) * (s (j + 1) : ℝ)) := by
      rw [prod_Icc_one_eq_prod_range, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [heq]
    exact Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (by linarith) (Nat.cast_nonneg _))
      fun j _ ↦ (bandBranchCount_bounds hs3 hN j).2.1
  have hm_hi_prod : ∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ) ≤
      N ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) := by
    have heq : N ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) =
        ∏ j ∈ Finset.range k, (N * (s (j + 1) : ℝ)) := by
      rw [prod_Icc_one_eq_prod_range, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [heq]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      fun j _ ↦ (bandBranchCount_bounds hs3 hN j).2.2.1
  have hnum_lo : (k : ℝ) * Real.log (N - 1) + Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ≤
      Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) := by
    have hpow_pos : 0 < (N - 1) ^ k := pow_pos (by linarith) k
    calc (k : ℝ) * Real.log (N - 1) + Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ))
        = Real.log ((N - 1) ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) := by
          rw [Real.log_mul hpow_pos.ne' hP_ne, Real.log_pow]
      _ ≤ Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) :=
          Real.log_le_log (mul_pos hpow_pos hP_pos) hm_lo_prod
  have hnum_hi : Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) ≤
      (k : ℝ) * Real.log N + Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) := by
    have hpow_pos : 0 < N ^ k := pow_pos (by linarith) k
    calc Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ))
        ≤ Real.log (N ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) :=
          Real.log_le_log hm_pos hm_hi_prod
      _ = (k : ℝ) * Real.log N + Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) := by
          rw [Real.log_mul hpow_pos.ne' hP_ne, Real.log_pow]
  have h_m_gap_lo :
      (N - 1) / (6 * (N + 1) ^ (2 * (k + 1)) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 *
        (s (k + 1) : ℝ)) ≤ (bandBranchCount s N k : ℝ) * bandGap s N k := by
    rw [bandGap, hprod_split]
    calc (N - 1) / (6 * (N + 1) ^ (2 * (k + 1)) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 *
            (s (k + 1) : ℝ))
        = ((N - 1) * (s (k + 1) : ℝ)) *
            (1 / (6 * ((N + 1) ^ (k + 1) *
              ((∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) * (s (k + 1) : ℝ))) ^ 2)) := by
          field_simp [hsk_ne, hP_ne, hN1_ne]; rw [hpow2]
      _ ≤ (bandBranchCount s N k : ℝ) *
            (1 / (6 * ((N + 1) ^ (k + 1) *
              ((∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) * (s (k + 1) : ℝ))) ^ 2)) :=
          mul_le_mul_of_nonneg_right (bandBranchCount_bounds hs3 hN k).2.1 (by positivity)
  have h_m_gap_hi : (bandBranchCount s N k : ℝ) * bandGap s N k ≤
      N / (6 * (N + 1) ^ (2 * (k + 1)) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 *
        (s (k + 1) : ℝ)) := by
    rw [bandGap, hprod_split]
    calc (bandBranchCount s N k : ℝ) *
          (1 / (6 * ((N + 1) ^ (k + 1) *
            ((∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) * (s (k + 1) : ℝ))) ^ 2))
        ≤ (N * (s (k + 1) : ℝ)) *
            (1 / (6 * ((N + 1) ^ (k + 1) *
              ((∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) * (s (k + 1) : ℝ))) ^ 2)) :=
          mul_le_mul_of_nonneg_right (bandBranchCount_bounds hs3 hN k).2.2.1 (by positivity)
      _ = N / (6 * (N + 1) ^ (2 * (k + 1)) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 *
            (s (k + 1) : ℝ)) := by
          field_simp [hsk_ne, hP_ne, hN1_ne]; rw [hpow2]
  have hmg_pos : 0 < (bandBranchCount s N k : ℝ) * bandGap s N k :=
    mul_pos (by exact_mod_cast lt_of_lt_of_le (by omega) (bandBranchCount_bounds hs3 hN k).1)
      (bandGap_pos hs3 hN k)
  have hden_hi : -Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k) ≤
      2 * Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) + Real.log (s (k + 1) : ℝ) +
        (2 * ((k + 1 : ℕ) : ℝ) * Real.log (N + 1) + Real.log 6) := by
    have hNm1_pos : 0 < N - 1 := by linarith
    have hden_pos' : 0 < 6 * (N + 1) ^ (2 * (k + 1)) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 *
        (s (k + 1) : ℝ) := by positivity
    have hlog_le := Real.log_le_log (div_pos hNm1_pos hden_pos') h_m_gap_lo
    rw [Real.log_div hNm1_pos.ne' hden_pos'.ne'] at hlog_le
    have hlog_prod : Real.log (6 * (N + 1) ^ (2 * (k + 1)) *
        (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 * (s (k + 1) : ℝ)) =
        Real.log 6 + 2 * ((k + 1 : ℕ) : ℝ) * Real.log (N + 1) +
          2 * Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) + Real.log (s (k + 1) : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog_prod] at hlog_le
    have hlogNm1_nn : 0 ≤ Real.log (N - 1) := Real.log_nonneg (by linarith)
    linarith
  have hm_lt : (bandBranchCount s N k : ℝ) * bandGap s N k <
      1 / (N ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) := by
    refine lt_of_le_of_lt h_m_gap_hi ?_
    have hden_pos1 : 0 < 6 * (N + 1) ^ (2 * (k + 1)) *
        (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 * (s (k + 1) : ℝ) := by positivity
    have hden_pos2 : 0 < N ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) :=
      mul_pos (pow_pos (by linarith) k) hP_pos
    rw [div_lt_div_iff₀ hden_pos1 hden_pos2, one_mul]
    have h1 : N ^ (k + 1) ≤ (N + 1) ^ (2 * (k + 1)) := by
      have hN_le : N ≤ (N + 1) ^ 2 := by nlinarith
      calc N ^ (k + 1) ≤ ((N + 1) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (by linarith) hN_le (k + 1)
        _ = (N + 1) ^ (2 * (k + 1)) := by rw [← pow_mul]
    have h2 : ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) ≤ (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 := by
      nlinarith
    have hprod_le : N ^ (k + 1) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ≤
        (N + 1) ^ (2 * (k + 1)) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 :=
      mul_le_mul h1 h2 hP_pos.le (by positivity)
    have hpow_split : N * (N ^ k * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) =
        N ^ (k + 1) * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) := by rw [pow_succ']; ring
    rw [hpow_split]
    have h3 : N ^ (k + 1) * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) <
        6 * (N + 1) ^ (2 * (k + 1)) * (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) ^ 2 *
          (s (k + 1) : ℝ) := by
      have hlhs_pos : 0 < N ^ (k + 1) * ∏ i ∈ Finset.Icc 1 k, (s i : ℝ) :=
        mul_pos (pow_pos (by linarith) (k + 1)) hP_pos
      nlinarith
    exact h3
  have hden_lo : (k : ℝ) * Real.log N + Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ)) <
      -Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k) := by
    have hlog_lt := Real.log_lt_log hmg_pos hm_lt
    rw [one_div, Real.log_inv, Real.log_mul (pow_pos (by linarith) k).ne' hP_ne,
      Real.log_pow] at hlog_lt
    linarith
  have hden_pos : 0 < -Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k) :=
    lt_of_le_of_lt (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
      (log_prod_Icc_nonneg hs1 k)) hden_lo
  refine ⟨?_, (div_le_one hden_pos).mpr (hnum_hi.trans hden_lo.le)⟩
  set L : ℝ := Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ))
  set D : ℝ := 2 * L + Real.log (s (k + 1) : ℝ)
  set E₁ : ℝ := (k : ℝ) * Real.log (N - 1)
  set E₂ : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * Real.log (N + 1) + Real.log 6
  have h_div_step : (L + E₁) / (D + E₂) ≤
      Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) /
        (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k)) := by
    have hnum_nn : 0 ≤ L + E₁ :=
      add_nonneg hL_pos.le (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)))
    calc (L + E₁) / (D + E₂)
        ≤ (L + E₁) / (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k)) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden_hi
      _ ≤ Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) /
            (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k)) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
  refine le_trans ?_ h_div_step
  have hE₁_nn : 0 ≤ E₁ := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  have hE₂_nn : 0 ≤ E₂ := add_nonneg (mul_nonneg (by positivity) (Real.log_pos (by linarith)).le)
    (Real.log_nonneg (by norm_num))
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hDE2_pos : 0 < D + E₂ := by linarith
  have hcf_eq : cfBandRatio s k = L / D := by rw [cfBandRatio_def]
  have herr_eq : ((k : ℝ) * Real.log (N - 1) + 2 * ((k + 1 : ℕ) : ℝ) * Real.log (N + 1) +
      Real.log 6) / L = (E₁ + E₂) / L := by dsimp only [E₁, E₂]; ring_nf
  rw [hcf_eq, herr_eq, sub_le_iff_le_add, div_add_div _ _ hDE2_pos.ne' hL_pos.ne',
    div_le_div_iff₀ hD_pos (mul_pos hDE2_pos hL_pos)]
  have hL_le_D : L ≤ D := by dsimp only [D]; linarith
  have h1 : 0 ≤ E₁ * L * D := by positivity
  have h2 : 0 ≤ E₂ * L * (D - L) := mul_nonneg (mul_nonneg hE₂_nn hL_pos.le) (by linarith)
  have h3 : 0 ≤ (E₁ + E₂) * E₂ * D := by positivity
  have h4 : 0 ≤ E₁ * D ^ 2 := by positivity
  nlinarith

private lemma band_ratio_liminf_le {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hs_top : Tendsto s atTop atTop) (hN : 2 ≤ N) :
    Filter.liminf (cfBandRatio s) atTop ≤
      Filter.liminf (fun k : ℕ ↦
        Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) /
          (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k))) atTop := by
  have hs1 : ∀ n, 1 ≤ n → 1 ≤ s n := fun n hn ↦ le_trans (by omega) (hs3 n hn)
  have hces := cesaro_inv_log_tendsto_zero hs3 hs_top
  let err : ℕ → ℝ := fun k ↦
    ((k : ℝ) * Real.log (N - 1) + 2 * ((k + 1 : ℕ) : ℝ) * Real.log (N + 1) + Real.log 6) /
      Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ))
  have h_err_tend : Tendsto err atTop (𝓝 0) := by
    have h_eq : ∀ᶠ k : ℕ in atTop, err k =
        (Real.log (N - 1) + 2 * Real.log (N + 1)) *
          ((k : ℝ) / Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ))) +
        (2 * Real.log (N + 1) + Real.log 6) *
          (((k : ℝ) / Real.log (∏ i ∈ Finset.Icc 1 k, (s i : ℝ))) * (k : ℝ)⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [err]; push_cast; field_simp [hk_ne]; ring
    refine Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
    have h1 := hces.const_mul (Real.log (N - 1) + 2 * Real.log (N + 1))
    have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := (hces.mul hinv).const_mul (2 * Real.log (N + 1) + Real.log 6)
    simpa only [mul_zero, add_zero] using h1.add h2
  have hlim_sub := liminf_sub_tendsto_zero (bddBelow_cfBandRatio hs1) (bddAbove_cfBandRatio hs1)
    h_err_tend
  have hsub_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ cfBandRatio s k - err k) := by
    obtain ⟨M, hM⟩ := h_err_tend.isBoundedUnder_le
    exact ⟨0 - M, eventually_map.mpr (by
      filter_upwards [eventually_map.mp hM] with k hk
      linarith [cfBandRatio_nonneg hs1 k])⟩
  have hRHS_le : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) /
        (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k))) :=
    ⟨1, eventually_map.mpr (eventually_ge_atTop 1 |>.mono fun _ hk ↦
      (band_ratio_ptwise_le hs3 hN hk).2)⟩
  rw [hlim_sub]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hev : ∀ᶠ k in atTop,
      c ≤ Real.log (∏ j ∈ Finset.range k, (bandBranchCount s N j : ℝ)) /
        (-Real.log ((bandBranchCount s N k : ℝ) * bandGap s N k)) := by
    filter_upwards [eventually_lt_of_lt_liminf hc hsub_ge, eventually_ge_atTop 1] with k hk1 hk2
    exact hk1.le.trans (band_ratio_ptwise_le hs3 hN hk2).1
  exact le_liminf_of_le hRHS_le.isCoboundedUnder_ge hev

private lemma dimH_cfBandSet_ge {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hs_top : Tendsto s atTop atTop) (hN : 2 ≤ N) :
    ENNReal.ofReal (Filter.liminf (cfBandRatio s) atTop) ≤ dimH (cfBandSet s N) := by
  have h3 : ∀ k : ℕ, 3 ≤ bandBranchCount s N k := fun k ↦ (bandBranchCount_bounds hs3 hN k).1
  have h2 : ∀ k : ℕ, 2 ≤ bandBranchCount s N k := fun k ↦ le_trans (by omega) (h3 k)
  have hcantor := MeasureTheory.liminf_le_dimH_of_cantor_tree_gaps
    (m := bandBranchCount s N) (a := bandLeft (s := s) (N := N))
    (b := bandRight (s := s) (N := N)) (ε := bandGap s N) (S := cfBandSet s N)
    h2
    (fun k ω ↦ (band_interval_le_and_mem_closedCylinder hs3 hN k ω).1)
    (fun k ω ↦ (band_interval_succ_subset hs3 hN k ω (left_mem_Icc.mpr
      (band_interval_le_and_mem_closedCylinder hs3 hN (k + 1) ω).1)).1)
    (fun k ω ↦ (band_interval_succ_subset hs3 hN k ω (right_mem_Icc.mpr
      (band_interval_le_and_mem_closedCylinder hs3 hN (k + 1) ω).1)).2)
    (fun k ω ω' h ↦ (band_interval_dep k ω ω' h).1)
    (fun k ω ω' h ↦ (band_interval_dep k ω ω' h).2)
    (bandGap_pos hs3 hN)
    (bandGap_anti hs3 hN)
    (band_gap_sep hs3 hN)
    (fun ω _ hx ↦ band_tree_mem_cfBandSet hs3 hN ω hx)
  exact (ENNReal.ofReal_le_ofReal (band_ratio_liminf_le hs3 hs_top hN)).trans hcantor

end LowerBoundHelpers

section UpperBoundHelpers

private def bandPrefixSeq {s : ℕ → ℕ} {N : ℝ} {n : ℕ}
    (w : ∀ i : Fin n, Fin (bandBranchCount s N i.val)) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ n then s j + (w ⟨j - 1, by omega⟩).val else 1

private lemma bandPrefixSeq_pos {s : ℕ → ℕ} {N : ℝ} {n : ℕ}
    (hs3 : ∀ m, 1 ≤ m → 3 ≤ s m) (w : ∀ i : Fin n, Fin (bandBranchCount s N i.val)) (j : ℕ) :
    1 ≤ bandPrefixSeq w j := by
  dsimp only [bandPrefixSeq]
  split_ifs with h
  · have := hs3 j h.1; omega
  · exact le_rfl

private lemma bandPrefixSeq_lt {s : ℕ → ℕ} {N : ℝ} {n : ℕ}
    (hs3 : ∀ m, 1 ≤ m → 3 ≤ s m) (w : ∀ i : Fin n, Fin (bandBranchCount s N i.val))
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (bandPrefixSeq w j : ℝ) < N * (s j : ℝ) := by
  dsimp only [bandPrefixSeq]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hj1, hjn⟩)]
  have hlt := (w ⟨j - 1, by omega⟩).isLt
  have hj_eq : j - 1 + 1 = j := by omega
  have hlt' : (w ⟨j - 1, by omega⟩).val < ⌈N * (s j : ℝ)⌉₊ - s j := by
    have hcnt : bandBranchCount s N (j - 1) = ⌈N * (s j : ℝ)⌉₊ - s j := by
      dsimp only [bandBranchCount]
      rw [hj_eq]
    rwa [← hcnt]
  have hceil : s j + (w ⟨j - 1, by omega⟩).val < ⌈N * (s j : ℝ)⌉₊ := by
    have := hs3 j hj1; omega
  exact_mod_cast Nat.lt_ceil.mp hceil

private lemma bandPrefixSeq_ge {s : ℕ → ℕ} {N : ℝ} {n : ℕ}
    (w : ∀ i : Fin n, Fin (bandBranchCount s N i.val))
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    s j ≤ bandPrefixSeq w j := by
  dsimp only [bandPrefixSeq]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hj1, hjn⟩)]
  exact Nat.le_add_right _ _

private lemma cfBandSet_subset_iUnion_tailUnion {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ m, 1 ≤ m → 3 ≤ s m) (n : ℕ) :
    cfBandSet s N ⊆
      ⋃ w : ∀ i : Fin n, Fin (bandBranchCount s N i.val),
        cylinderTailUnion (bandPrefixSeq w) n (s (n + 1)) := by
  intro x hx
  have hirr : Irrational x := irrational_of_mem_cfBandSet
    (fun m hm ↦ le_trans (by omega) (hs3 m hm)) hx
  have hbd : ∀ i : Fin n, cfDigit x (i.val + 1) - s (i.val + 1) < bandBranchCount s N i.val := by
    intro i
    have hdig := hx.2 (i.val + 1) (Nat.succ_pos i.val)
    have hceil : cfDigit x (i.val + 1) < ⌈N * (s (i.val + 1) : ℝ)⌉₊ :=
      Nat.lt_ceil.mpr (by exact_mod_cast hdig.2)
    have hle : s (i.val + 1) ≤ cfDigit x (i.val + 1) := by exact_mod_cast hdig.1
    dsimp only [bandBranchCount]
    omega
  let w : ∀ i : Fin n, Fin (bandBranchCount s N i.val) :=
    fun i ↦ ⟨cfDigit x (i.val + 1) - s (i.val + 1), hbd i⟩
  refine mem_iUnion.mpr ⟨w, ?_⟩
  rw [cylinderTailUnion_def, mem_iUnion₂]
  refine ⟨cfDigit x (n + 1), by exact_mod_cast (hx.2 (n + 1) (Nat.succ_pos n)).1, ?_⟩
  have hupdate_pos : ∀ j, 1 ≤ j → j ≤ n + 1 →
      1 ≤ Function.update (bandPrefixSeq w) (n + 1) (cfDigit x (n + 1)) j := by
    intro j hj1 hjn1
    rcases eq_or_lt_of_le hjn1 with rfl | hjn
    · simp only [Function.update_self]
      have hge := (hx.2 (n + 1) (Nat.succ_pos n)).1
      exact Nat.cast_le.mp ((by
        exact_mod_cast le_trans (by omega) (hs3 (n + 1) (Nat.succ_pos n)) :
        ((1 : ℕ) : ℝ) ≤ (s (n + 1) : ℝ)).trans hge)
    · rw [Function.update_of_ne hjn.ne]
      exact bandPrefixSeq_pos hs3 w j
  rw [mem_cylinder_iff_of_irrational hx.1 hirr hupdate_pos]
  intro k hk1 hkn1
  rcases eq_or_lt_of_le hkn1 with rfl | hkn
  · simp
  · rw [Function.update_of_ne hkn.ne]
    dsimp only [bandPrefixSeq]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hk1, Nat.lt_succ_iff.mp hkn⟩)]
    have hle : s k ≤ cfDigit x k := by exact_mod_cast (hx.2 k hk1).1
    have hidx : k - 1 + 1 = k := by omega
    simp only [w, hidx]
    omega

private lemma ediam_band_tailUnion_le {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ m, 1 ≤ m → 3 ≤ s m) {n : ℕ}
    (w : ∀ i : Fin n, Fin (bandBranchCount s N i.val)) :
    Metric.ediam (cylinderTailUnion (bandPrefixSeq w) n (s (n + 1))) ≤
      ENNReal.ofReal
        (1 / ((∏ i ∈ Finset.Icc 1 n, (s i : ℝ)) ^ 2 * (s (n + 1) : ℝ))) := by
  have ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ bandPrefixSeq w j :=
    fun j _ _ ↦ bandPrefixSeq_pos hs3 w j
  have hs_pos : 1 ≤ s (n + 1) := le_trans (by omega) (hs3 (n + 1) (Nat.succ_pos n))
  have hq_ge : ∏ i ∈ Finset.Icc 1 n, (s i : ℝ) ≤ cfDenSeq (bandPrefixSeq w) n := by
    have hprod_eq : ∏ i ∈ Finset.Icc 1 n, (s i : ℝ) = ∏ j ∈ Finset.range n, (s (j + 1) : ℝ) :=
      prod_Icc_one_eq_prod_range (fun i ↦ (s i : ℝ)) n
    have hcf_ge : ∏ j ∈ Finset.range n, (bandPrefixSeq w (j + 1) : ℝ) ≤
        cfDenSeq (bandPrefixSeq w) n := by
      have hcast : (cfDenSeq (bandPrefixSeq w) n : ℝ) =
          cfDen (fun j ↦ (bandPrefixSeq w (j + 1) : ℝ)) n := by
        rw [cfDenSeq_def]
        simpa using map_cfDen (Nat.castRingHom ℝ) (fun j ↦ bandPrefixSeq w (j + 1)) n
      rw [hcast]
      exact prod_le_cfDen fun _ _ ↦ Nat.cast_nonneg _
    refine le_trans ?_ hcf_ge
    rw [hprod_eq]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j hj ↦ by
      exact_mod_cast bandPrefixSeq_ge w (Nat.succ_pos j) (Finset.mem_range.mp hj)
  have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 n, (s i : ℝ) :=
    Finset.prod_pos fun i hi ↦ by
      exact_mod_cast lt_of_lt_of_le (by omega) (hs3 i (Finset.mem_Icc.mp hi).1)
  have hq_pos : (0 : ℝ) < cfDenSeq (bandPrefixSeq w) n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp_nn : (0 : ℝ) ≤ cfDenPrev (bandPrefixSeq w) n := Nat.cast_nonneg _
  have hs1_pos : (0 : ℝ) < s (n + 1) := by exact_mod_cast hs_pos
  have hed : Metric.ediam (cylinderTailUnion (bandPrefixSeq w) n (s (n + 1))) ≤
      ENNReal.ofReal
        (1 / ((cfDenSeq (bandPrefixSeq w) n : ℝ) *
          ((s (n + 1) : ℝ) * (cfDenSeq (bandPrefixSeq w) n : ℝ) +
            (cfDenPrev (bandPrefixSeq w) n : ℝ)))) := by
    rw [← volume_cylinderTailUnion ha hs_pos]
    rcases Nat.even_or_odd n with he | ho
    · rw [cylinderTailUnion_of_even ha he hs_pos, Real.ediam_Ioc, Real.volume_Ioc]
    · rw [cylinderTailUnion_of_odd ha ho hs_pos, Real.ediam_Ico, Real.volume_Ico]
  refine hed.trans (ENNReal.ofReal_le_ofReal ?_)
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hsq : (∏ i ∈ Finset.Icc 1 n, (s i : ℝ)) ^ 2 ≤ (cfDenSeq (bandPrefixSeq w) n : ℝ) ^ 2 :=
    pow_le_pow_left₀ hP_pos.le hq_ge 2
  calc (∏ i ∈ Finset.Icc 1 n, (s i : ℝ)) ^ 2 * (s (n + 1) : ℝ)
      ≤ (cfDenSeq (bandPrefixSeq w) n : ℝ) ^ 2 * (s (n + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hsq hs1_pos.le
    _ = (cfDenSeq (bandPrefixSeq w) n : ℝ) *
          ((s (n + 1) : ℝ) * (cfDenSeq (bandPrefixSeq w) n : ℝ)) := by ring
    _ ≤ (cfDenSeq (bandPrefixSeq w) n : ℝ) *
          ((s (n + 1) : ℝ) * (cfDenSeq (bandPrefixSeq w) n : ℝ) +
            (cfDenPrev (bandPrefixSeq w) n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hqp_nn) hq_pos.le

private lemma dimH_cfBandSet_le {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hs_top : Tendsto s atTop atTop) (hN : 2 ≤ N) :
    dimH (cfBandSet s N) ≤ ENNReal.ofReal (Filter.liminf (cfBandRatio s) atTop) := by
  have hs1 : ∀ n, 1 ≤ n → 1 ≤ s n := fun n hn ↦ le_trans (by omega) (hs3 n hn)
  let L : ℝ := Filter.liminf (cfBandRatio s) atTop
  have hL_nn : 0 ≤ L := by
    refine le_liminf_of_le (bddAbove_cfBandRatio hs1).isCoboundedUnder_ge ?_
    exact Eventually.of_forall (cfBandRatio_nonneg hs1)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let d : ℝ := L + (ε : ℝ)
  have hLd : L < d := lt_add_of_pos_right L (NNReal.coe_pos.mpr hε)
  have hd_pos : 0 < d := lt_of_le_of_lt hL_nn hLd
  let d' : ℝ := L + (ε : ℝ) / 2
  have hLd' : L < d' := lt_add_of_pos_right L (half_pos (NNReal.coe_pos.mpr hε))
  have hd'd : d' < d := by dsimp only [d, d']; linarith [NNReal.coe_pos.mpr hε]
  have hd'_pos : 0 < d' := lt_of_le_of_lt hL_nn hLd'
  have hfreq_lt : ∃ᶠ n in atTop, cfBandRatio s n < d' :=
    frequently_lt_of_liminf_lt (bddAbove_cfBandRatio hs1).isCoboundedUnder_ge hLd'
  have hlog_inv := cesaro_inv_log_tendsto_zero hs3 hs_top
  have hdiff_pos : 0 < d - d' := sub_pos.mpr hd'd
  have hev_err : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * Real.log N) / Real.log (∏ i ∈ Finset.Icc 1 n, (s i : ℝ)) < d - d' ∧
        1 ≤ n := by
    have hmul : Tendsto (fun n : ℕ ↦
        Real.log N * ((n : ℝ) / Real.log (∏ i ∈ Finset.Icc 1 n, (s i : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog_inv.const_mul (Real.log N)
    refine (hmul.eventually (gt_mem_nhds hdiff_pos)).and (eventually_ge_atTop 1) |>.mono
      fun n ⟨h1, h2⟩ ↦ ?_
    refine ⟨?_, h2⟩
    have heq : ((n : ℝ) * Real.log N) / Real.log (∏ i ∈ Finset.Icc 1 n, (s i : ℝ)) =
        Real.log N * ((n : ℝ) / Real.log (∏ i ∈ Finset.Icc 1 n, (s i : ℝ))) := by ring
    rwa [heq]
  have hfreq_both : ∃ᶠ n in atTop,
      cfBandRatio s n < d' ∧
        ((n : ℝ) * Real.log N) / Real.log (∏ i ∈ Finset.Icc 1 n, (s i : ℝ)) < d - d' ∧
        1 ≤ n :=
    hfreq_lt.and_eventually hev_err
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq_both
  let r : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (1 / ((∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) ^ 2 * (s (φ k + 1) : ℝ)))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hr_real : Tendsto (fun k : ℕ ↦
        1 / ((∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) ^ 2 * (s (φ k + 1) : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k : ℕ ↦ 1 / (s (φ k + 1) : ℝ))
        (fun k ↦ by positivity) (fun k ↦ ?_) ?_
      · have h1 : (1 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ) := one_le_prod_Icc_cast hs1 (φ k)
        have h3 : (3 : ℝ) ≤ s (φ k + 1) := by
          exact_mod_cast hs3 (φ k + 1) (Nat.succ_pos (φ k))
        have hsq : (1 : ℝ) ≤ (∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) ^ 2 := by nlinarith
        have hden : (s (φ k + 1) : ℝ) ≤
            (∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) ^ 2 * (s (φ k + 1) : ℝ) :=
          le_mul_of_one_le_left (by positivity) hsq
        exact one_div_le_one_div_of_le (by positivity) hden
      · have hs_real_top : Tendsto (fun k : ℕ ↦ (s (φ k + 1) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hs_top).comp
            ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hs_real_top
    simpa [r, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr_real
  let ι : ℕ → Type := fun k ↦ ∀ i : Fin (φ k), Fin (bandBranchCount s N i.val)
  have hι_cnt : ∀ k, Countable (ι k) := fun k ↦ inferInstance
  let t : ∀ k, ι k → Set ℝ := fun k w ↦ cylinderTailUnion (bandPrefixSeq w) (φ k) (s (φ k + 1))
  have hdim_le : dimH (cfBandSet s N) ≤ ENNReal.ofReal d := by
    refine Dynamics.dimH_le_of_forall_ediam_le_tsum hd_pos.le hr_tend t ENNReal.one_ne_top
      (fun k w ↦ ediam_band_tailUnion_le hs3 w)
      (fun k ↦ cfBandSet_subset_iUnion_tailUnion hs3 (φ k)) fun k ↦ ?_
    have hcard_le : (Fintype.card (ι k) : ℝ) ≤
        N ^ (φ k) * ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ) := by
      have hcard_eq : Fintype.card (ι k) = ∏ i : Fin (φ k), bandBranchCount s N i.val := by
        dsimp only [ι]; rw [Fintype.card_pi]; simp only [Fintype.card_fin]
      rw [hcard_eq, Nat.cast_prod,
        Fin.prod_univ_eq_prod_range (fun j ↦ (bandBranchCount s N j : ℝ))]
      have hprod_eq : N ^ (φ k) * ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ) =
          ∏ j ∈ Finset.range (φ k), (N * (s (j + 1) : ℝ)) := by
        rw [prod_Icc_one_eq_prod_range, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
      rw [hprod_eq]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        fun j _ ↦ (bandBranchCount_bounds hs3 hN j).2.2.1
    have hterm_le : ∀ w : ι k, Metric.ediam (t k w) ^ d ≤ (r k) ^ d := fun w ↦
      ENNReal.rpow_le_rpow (ediam_band_tailUnion_le hs3 w) hd_pos.le
    calc ∑' w : ι k, Metric.ediam (t k w) ^ d
        ≤ ∑' _w : ι k, (r k) ^ d := tsum_le_tsum hterm_le
      _ = (Fintype.card (ι k) : ℝ≥0∞) * (r k) ^ d := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (N ^ (φ k) * ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) * (r k) ^ d := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hcard_le
      _ = ENNReal.ofReal
            ((N ^ (φ k) * ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) *
              (1 / ((∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) ^ 2 * (s (φ k + 1) : ℝ))) ^ d) := by
          have hr_nn :
              0 ≤ 1 / ((∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) ^ 2 * (s (φ k + 1) : ℝ)) := by
            positivity
          dsimp only [r]
          rw [ENNReal.ofReal_rpow_of_nonneg hr_nn hd_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal 1 := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ) :=
            Finset.prod_pos fun i hi ↦ by
              exact_mod_cast lt_of_lt_of_le (by omega) (hs3 i (Finset.mem_Icc.mp hi).1)
          have hsk1_pos : (0 : ℝ) < s (φ k + 1) := by
            exact_mod_cast lt_of_lt_of_le (by omega) (hs3 (φ k + 1) (Nat.succ_pos (φ k)))
          have hprod_pos : 0 < (N ^ (φ k) * ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) *
              (1 / ((∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ)) ^ 2 * (s (φ k + 1) : ℝ))) ^ d := by
            positivity
          rw [← Real.log_le_log_iff hprod_pos zero_lt_one, Real.log_one]
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) hP_pos.ne', Real.log_pow,
            Real.log_rpow (by positivity), one_div, Real.log_inv,
            Real.log_mul (by positivity) hsk1_pos.ne', Real.log_pow]
          have ⟨h_rat, h_err, h_ge1⟩ := hφ_prop k
          set Lφ : ℝ := Real.log (∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ))
          have hP_ge3 : (3 : ℝ) ≤ ∏ i ∈ Finset.Icc 1 (φ k), (s i : ℝ) := by
            have hnat : 3 ≤ ∏ i ∈ Finset.Icc 1 (φ k), s i := by
              calc 3 ≤ s 1 := hs3 1 le_rfl
                _ ≤ ∏ i ∈ Finset.Icc 1 (φ k), s i :=
                  Finset.single_le_prod (fun i hi ↦ hs1 i (Finset.mem_Icc.mp hi).1)
                    (Finset.mem_Icc.mpr ⟨le_rfl, h_ge1⟩)
            have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
            simpa only [Nat.cast_prod, Nat.cast_ofNat] using hcast
          have hLφ_pos : 0 < Lφ := Real.log_pos (by linarith)
          have hsk1_ge3 : (3 : ℝ) ≤ s (φ k + 1) := by
            exact_mod_cast hs3 (φ k + 1) (Nat.succ_pos (φ k))
          have hDφ_pos : 0 < 2 * Lφ + Real.log (s (φ k + 1) : ℝ) := by
            have : 0 < Real.log (s (φ k + 1) : ℝ) := Real.log_pos (by linarith)
            linarith
          have h_err_mul : (φ k : ℝ) * Real.log N < (d - d') * Lφ :=
            (div_lt_iff₀ hLφ_pos).mp h_err
          have h_rat_mul : Lφ < d' * (2 * Lφ + Real.log (s (φ k + 1) : ℝ)) := by
            rw [cfBandRatio_def] at h_rat
            exact (div_lt_iff₀ hDφ_pos).mp h_rat
          have hD_pos_neg : d * (2 * Lφ + Real.log (s (φ k + 1) : ℝ)) ≥
              d' * (2 * Lφ + Real.log (s (φ k + 1) : ℝ)) + (d - d') * Lφ := by
            have : 0 ≤ (d - d') * (Lφ + Real.log (s (φ k + 1) : ℝ)) := by
              have : 0 < Real.log (s (φ k + 1) : ℝ) := Real.log_pos (by linarith)
              nlinarith
            linarith
          push_cast
          linarith
      _ = 1 := ENNReal.ofReal_one
  exact hdim_le.trans_eq (ENNReal.ofReal_add hL_nn ε.coe_nonneg |>.trans (by
    rw [ENNReal.ofReal_coe_nnreal]))

end UpperBoundHelpers

/-- **Fan–Liao–Wang–Wu band Hausdorff dimension theorem** (`ENNReal.ofReal (liminf ...)` form):
for every `s : ℕ → ℕ` satisfying `∀ n, 1 ≤ n → 3 ≤ s n` and `s → ∞` and every `N ≥ 2`,
`dimH (cfBandSet s N) = ENNReal.ofReal (liminf (cfBandRatio s) atTop)`. -/
theorem dimH_cfBandSet_eq_ofReal_liminf {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hs_top : Tendsto s atTop atTop) (hN : 2 ≤ N) :
    dimH (cfBandSet s N) = ENNReal.ofReal (Filter.liminf (cfBandRatio s) atTop) :=
  le_antisymm (dimH_cfBandSet_le hs3 hs_top hN) (dimH_cfBandSet_ge hs3 hs_top hN)

/-- **Fan–Liao–Wang–Wu band Hausdorff dimension theorem** (`liminf (ENNReal.ofReal ...)` form):
for every `s : ℕ → ℕ` satisfying `∀ n, 1 ≤ n → 3 ≤ s n` and `s → ∞` and every `N ≥ 2`,
`dimH (cfBandSet s N) = liminf (fun n ↦ ENNReal.ofReal (cfBandRatio s n)) atTop`. -/
theorem dimH_cfBandSet {s : ℕ → ℕ} {N : ℝ}
    (hs3 : ∀ n, 1 ≤ n → 3 ≤ s n) (hs_top : Tendsto s atTop atTop) (hN : 2 ≤ N) :
    dimH (cfBandSet s N) = Filter.liminf (fun n ↦ ENNReal.ofReal (cfBandRatio s n)) atTop := by
  have hs1 : ∀ n, 1 ≤ n → 1 ≤ s n := fun n hn ↦ le_trans (by omega) (hs3 n hn)
  rw [dimH_cfBandSet_eq_ofReal_liminf hs3 hs_top hN]
  exact ofReal_liminf_eq_liminf_ofReal (cfBandRatio_nonneg hs1)
    (fun n ↦ (cfBandRatio_le_half hs1 n).trans (by norm_num))

end BandDimension

end GenContFract
