module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import PaperLib.Combinatorics.Additive.SquareComplement
public import Mathlib.Data.ZMod.Basic

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Zify
import Mathlib.Topology.Order.Basic

/-!
# Exact Additive Complements, Prefix Maxima, and Ruzsa's Modular Covering Construction

This module develops Ruzsa's theory of exact additive complements on `Set ℕ`, prefix-maximum
functions, modular covering numbers, lacunary modular covering asymptotics, and block-union exact
complement constructions under standard Lean axioms.

## Main declarations

- `Set.IsExactAdditiveComplement`, `Set.isExactAdditiveComplement_def`,
  `Set.isExactAdditiveComplement_iff`, `Set.IsExactAdditiveComplement.symm`,
  `Set.isExactAdditiveComplement_comm`, `Set.isExactAdditiveComplement_iff_nat`,
  `Set.IsAdditiveComplement.exists_natCount_mul_ge`,
  `Set.IsAdditiveComplement.liminf_natCount_mul_div_ge_one`,
  `Set.IsExactAdditiveComplement.infinite_right_of_zero_density`,
  `Set.tendsto_natCount_div_zero_of_tendsto_realCount_two_mul`,
  `Set.IsExactAdditiveComplement.infinite_right_of_tendsto_realCount_two_mul`,
  `Set.isExactAdditiveComplement_singleton_zero_univ`: exact additive complements and density.
- `Set.natMaxLe`, `Set.natMaxLe_def`, `Set.maxLe`, `Set.maxLe_def`, `Set.maxLe_of_neg`,
  `Set.maxLe_eq_natMaxLe_floor`, `Set.maxLe_natCast`, `Set.natMaxLe_le`, `Set.natMaxLe_mem`,
  `Set.le_natMaxLe`, `Set.natMaxLe_mono`, `Set.natCount_eq_of_natMaxLe_le`,
  `Set.natCount_natMaxLe`, `Set.realCount_maxLe`, `Set.natMaxLe_eq_nth`,
  `Set.tendsto_natMaxLe_atTop_of_infinite`, `Set.tendsto_maxLe_atTop_of_infinite`: prefix maxima.
- `Set.IsModCover`, `Set.isModCover_def`, `Set.modCoverNum`, `Set.modCoverNum_def`,
  `Set.modCoverNum_le_of_isModCover`, `Set.exists_isModCover_card_eq`,
  `Set.exists_finset_Icc_modCover`, `Set.le_natCount_mul_modCoverNum`,
  `Set.modCoverNum_le_self`, `Set.modCoverNum_eq_div_of_completeResidue`: modular covering number.
- `Set.tendsto_natCount_mul_modCoverNum_div_of_superLacunary`: lacunary modular covering theorem.
- `Set.ruzsaBlockUnion`, `Set.ruzsaBlockUnion_def`, `Set.pos_of_mem_ruzsaBlockUnion`,
  `Set.mem_add_ruzsaBlockUnion`, `Set.isAdditiveComplement_ruzsaBlockUnion`,
  `Set.ruzsaBlockUnion_realCount_le`, `Set.isExactAdditiveComplement_ruzsaBlockUnion`,
  `Set.exists_isExactAdditiveComplement_of_superLacunary`: block-union exact complement theorem.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Set

local macro "cast_linarith" : tactic => `(tactic| (try push_cast at *; linarith))
local macro "cast_linarith" "only"? "[" xs:term,* "]" : tactic => do
  let mut rr : Array (Lean.TSyntax `tactic) := #[]
  let mut zr : Array (Lean.TSyntax `tactic) := #[]
  for x in xs.getElems do
    rr := rr.push (← `(tactic| (
      have h_r := $x
      try have h_r2 := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt h_r)
      try have h_r3 := (Nat.cast_le (α := ℝ)).mpr h_r
      try have h_r4 := congrArg (Nat.cast (R := ℝ)) h_r
      try rify at h_r
      try push_cast at *)))
    zr := zr.push (← `(tactic| (have h_z := $x; try zify at h_z; try push_cast at h_z)))
  `(tactic| first
    | (try (first | apply (Nat.cast_le (α := ℝ)).mp | apply (Nat.cast_lt (α := ℝ)).mp | skip)
       try push_cast; $rr;*; linarith)
    | (try push_cast; $zr;*; linarith))
local macro "cast_nlinarith" : tactic => `(tactic| (try push_cast at *; nlinarith))
local macro "cast_nlinarith" "only"? "[" xs:term,* "]" : tactic => do
  let mut rr : Array (Lean.TSyntax `tactic) := #[]
  let mut zr : Array (Lean.TSyntax `tactic) := #[]
  for x in xs.getElems do
    rr := rr.push (← `(tactic| (
      have h_r := $x
      try have h_r2 := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt h_r)
      try have h_r3 := (Nat.cast_le (α := ℝ)).mpr h_r
      try have h_r4 := congrArg (Nat.cast (R := ℝ)) h_r
      try rify at h_r
      try push_cast at *)))
    zr := zr.push (← `(tactic| (have h_z := $x; try zify at h_z; try push_cast at h_z)))
  `(tactic| first
    | (try (first | apply (Nat.cast_le (α := ℝ)).mp | apply (Nat.cast_lt (α := ℝ)).mp | skip)
       try push_cast; $rr;*; nlinarith)
    | (try push_cast; $zr;*; nlinarith))

/-! ### 1. Exact additive complements and zero-density infinitude -/

section ExactAdditiveComplement

/-- `A.IsExactAdditiveComplement B` asserts that `(A, B)` is an asymptotic additive complement on
`ℕ` whose real counting functions satisfy `(A.realCount x * B.realCount x : ℝ) / x → 1`. -/
def IsExactAdditiveComplement (A B : Set ℕ) : Prop :=
  A.IsAdditiveComplement B ∧
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) Filter.atTop (nhds 1)

/-- Definitional unfolding of `Set.IsExactAdditiveComplement`. -/
theorem isExactAdditiveComplement_def (A B : Set ℕ) :
    A.IsExactAdditiveComplement B = (A.IsAdditiveComplement B ∧
      Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x)
        Filter.atTop (nhds 1)) := rfl

@[simp, grind =]
theorem isExactAdditiveComplement_iff {A B : Set ℕ} :
    A.IsExactAdditiveComplement B ↔ A.IsAdditiveComplement B ∧
      Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x)
        Filter.atTop (nhds 1) := Iff.rfl

/-- Symmetry of `Set.IsExactAdditiveComplement`. -/
theorem IsExactAdditiveComplement.symm {A B : Set ℕ} (h : A.IsExactAdditiveComplement B) :
    B.IsExactAdditiveComplement A :=
  ⟨h.1.symm, by simpa only [mul_comm] using h.2⟩

/-- Commutativity equivalence for `Set.IsExactAdditiveComplement`. -/
theorem isExactAdditiveComplement_comm (A B : Set ℕ) :
    A.IsExactAdditiveComplement B ↔ B.IsExactAdditiveComplement A :=
  ⟨IsExactAdditiveComplement.symm, IsExactAdditiveComplement.symm⟩

private lemma tendsto_floor_div_self :
    Filter.Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Filter.eventually_atTop.mpr ?_, fun c hc ↦ Filter.eventually_atTop.mpr
    ⟨1, fun x hx ↦ ((div_le_one (by linarith)).mpr (Nat.floor_le (by linarith))).trans_lt hc⟩⟩
  by_cases hc0 : c ≤ 0
  · refine ⟨2, fun x hx ↦ hc0.trans_lt (div_pos ?_ (by linarith))⟩
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    cast_linarith only [h1]
  · refine ⟨max 2 (1 / (1 - c) + 1), fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have := (div_lt_iff₀ (by linarith : 0 < 1 - c)).mp
      (by linarith [(le_max_right _ _).trans hx] : 1 / (1 - c) < x)
    exact (lt_div_iff₀ (by linarith)).mpr (lt_trans (by linarith) (Nat.sub_one_lt_floor x))

/-- Discrete-threshold characterization of `Set.IsExactAdditiveComplement`. -/
theorem isExactAdditiveComplement_iff_nat {A B : Set ℕ} :
    A.IsExactAdditiveComplement B ↔ A.IsAdditiveComplement B ∧
      Filter.Tendsto (fun n : ℕ ↦ (A.natCount n * B.natCount n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
  rw [isExactAdditiveComplement_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by
    simpa only [Function.comp_def, realCount_natCast] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ)), fun h ↦ ?_⟩
  have hfl : Filter.Tendsto (fun x : ℝ ↦ ⌊x⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  have hprod := (h.comp hfl).mul tendsto_floor_div_self; rw [mul_one] at hprod
  refine hprod.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ici (1 : ℝ), Filter.Ici_mem_atTop 1, fun x hx ↦ ?_⟩)
  simp only [Set.mem_Ici] at hx
  have hfl_ne : (⌊x⌋₊ : ℝ) ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
    positivity
  dsimp only [Function.comp_def]
  rw [A.realCount_eq_natCount_floor (by linarith), B.realCount_eq_natCount_floor (by linarith)]
  field_simp

/-- Every asymptotic additive complement `(A, B)` satisfies
`n + 1 - N₀ ≤ A.natCount n * B.natCount n` beyond its covering threshold `N₀`. -/
theorem IsAdditiveComplement.exists_natCount_mul_ge {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, n + 1 - N₀ ≤ A.natCount n * B.natCount n := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (isAdditiveComplement_iff_eventually_sumRepCount_pos.mp hAB)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  calc n + 1 - N₀ = ∑ _k ∈ Finset.Ico N₀ (n + 1), 1 := by simp [Nat.card_Ico]
    _ ≤ ∑ k ∈ Finset.Ico N₀ (n + 1), sumRepCount A B k :=
        Finset.sum_le_sum fun k hk ↦ hN₀ k (Finset.mem_Ico.mp hk).1
    _ ≤ ∑ k ∈ Finset.range (n + 1), sumRepCount A B k :=
        Finset.sum_le_sum_of_subset fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    _ ≤ A.natCount n * B.natCount n := by
        rw [natCount_mul_natCount_eq_sum_add_upperTailCount]; omega

/-- For any asymptotic additive complement `(A, B)`, the normalized counting product
`(A.natCount n * B.natCount n : ℝ) / n` has `EReal` limit inferior at least `1`. -/
theorem IsAdditiveComplement.liminf_natCount_mul_div_ge_one {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) :
    (1 : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦ (((A.natCount n * B.natCount n : ℝ) / (n : ℝ) : ℝ) : EReal)) Filter.atTop :=
  hAB.one_le_liminf_sum_sumRepCount_div.trans <| Filter.liminf_le_liminf <|
    Filter.Eventually.of_forall fun n ↦ by
      rw [EReal.coe_le_coe_iff]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have hrect := natCount_mul_natCount_eq_sum_add_upperTailCount A B n
      rw [show Finset.Iic n = Finset.range (n + 1) by ext k; simp]
      cast_linarith only [hrect]

private lemma eventually_lt_realCount_mul_div_of_isAdditiveComplement {A B : Set ℕ}
    (hAB : A.IsAdditiveComplement B) {c : ℝ} (hc : c < 1) :
    ∀ᶠ x : ℝ in Filter.atTop, c < (A.realCount x * B.realCount x : ℝ) / x := by
  obtain ⟨N₀, hN₀⟩ := hAB.exists_natCount_mul_ge; set δ : ℝ := 1 - c
  refine Filter.eventually_atTop.mpr ⟨max ((N₀ : ℝ) + 2) (((N₀ : ℝ) + 1) / δ + 1), fun x hx ↦ ?_⟩
  have hxN : (N₀ : ℝ) + 2 ≤ x := (le_max_left _ _).trans hx
  have hxδ : ((N₀ : ℝ) + 1) / δ + 1 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by cast_linarith only [hxN]
  have hfl_ge : N₀ + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hmul_nat : ⌊x⌋₊ + 1 ≤ A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ + N₀ := by
    have := hN₀ ⌊x⌋₊ (by omega); omega
  rw [A.realCount_eq_natCount_floor hx_pos.le, B.realCount_eq_natCount_floor hx_pos.le]
  have hδ := (div_lt_iff₀ (sub_pos.mpr hc)).mp (by linarith : ((N₀ : ℝ) + 1) / δ < x)
  exact (lt_div_iff₀ hx_pos).mpr (by cast_linarith only [hmul_nat, hδ, Nat.sub_one_lt_floor x])

/-- If `A` has zero natural density `(A.natCount n : ℝ) / n → 0` and `(A, B)` is an exact additive
complement, then `B` is infinite. -/
theorem IsExactAdditiveComplement.infinite_right_of_zero_density {A B : Set ℕ}
    (hdens : Filter.Tendsto (fun n : ℕ ↦ (A.natCount n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
    (hAB : A.IsExactAdditiveComplement B) : B.Infinite := by
  intro hBfin; set K := B.ncard
  have hmul : Filter.Tendsto (fun n : ℕ ↦ ((A.natCount n : ℝ) / (n : ℝ)) * (K : ℝ))
      Filter.atTop (nhds 0) := by simpa using hdens.mul_const (K : ℝ)
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ (A.natCount n * B.natCount n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_order] at hmul ⊢
    refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun _ ↦ hc.trans_le (by positivity),
      fun c hc ↦ ?_⟩
    filter_upwards [hmul.2 c hc] with n hn
    have hBn : (B.natCount n : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (by rw [B.natCount_def]; exact Set.ncard_le_ncard Set.inter_subset_left hBfin)
    exact ((mul_div_right_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_left hBn (by positivity))).trans_lt hn
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (isExactAdditiveComplement_iff_nat.mp hAB).2 hlim0
  norm_num at h10

private lemma three_quarters_pow_le_inv (k : ℕ) : (3 / 4 : ℝ) ^ k ≤ 3 / ((k : ℝ) + 3) := by
  have hbern : 1 + (k : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih => push_cast; rw [pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [show (3 / 4 : ℝ) ^ k = 1 / (4 / 3 : ℝ) ^ k by rw [one_div, ← inv_pow]; norm_num]
  exact (one_div_le_one_div_of_le (by positivity) hbern).trans_eq (by field_simp; ring)

/-- Doubling regularity `A.realCount (2 * x) / A.realCount x → 1` forces `A` to have zero natural
density `(A.natCount n : ℝ) / n → 0`. -/
theorem tendsto_natCount_div_zero_of_tendsto_realCount_two_mul {A : Set ℕ}
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ ↦ (A.natCount n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  classical
  rw [tendsto_order] at hdoub
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((hdoub.1 (1 / 2) (by norm_num)).and (hdoub.2 (3 / 2) (by norm_num)))
  set X₁ : ℝ := max X₀ 1; have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one (le_max_right X₀ 1)
  have hpow : ∀ k : ℕ,
      (A.realCount ((2 : ℝ) ^ k * X₁) : ℝ) ≤ (3 / 2 : ℝ) ^ k * (A.realCount X₁ : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_ge : X₁ ≤ (2 : ℝ) ^ k * X₁ := by
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
      obtain ⟨hgt, hlt⟩ := hX₀ _ ((le_max_left X₀ 1).trans hk_ge)
      have hne : (A.realCount ((2 : ℝ) ^ k * X₁) : ℝ) ≠ 0 := fun hz ↦ by
        rw [hz, div_zero] at hgt; linarith
      have hstep := ((div_lt_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm)).mp hlt).le
      rw [show (2 : ℝ) ^ (k + 1) * X₁ = 2 * ((2 : ℝ) ^ k * X₁) by rw [pow_succ]; ring, pow_succ]
      nlinarith only [ih, hstep]
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun _ ↦ hc.trans_le (by positivity),
    fun ε hε ↦ Filter.eventually_atTop.mpr ?_⟩
  set C : ℝ := ((3 / 2 : ℝ) * (A.realCount X₁ : ℝ)) / X₁ + 1; set K : ℕ := ⌈3 * C / ε⌉₊ + 1
  refine ⟨⌈(2 : ℝ) ^ K * X₁⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_ge : (2 : ℝ) ^ K * X₁ ≤ (n : ℝ) := by
    cast_linarith only [hn, Nat.le_ceil ((2 : ℝ) ^ K * X₁)]
  have hex : ∃ m : ℕ, (n : ℝ) < (2 : ℝ) ^ m * X₁ := ⟨n + 1, by
    have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
      cast_linarith only [Nat.lt_two_pow_self (n := n + 1)]
    nlinarith only [h2, le_max_right X₀ 1]⟩
  set m := Nat.find hex; have hm_spec : (n : ℝ) < (2 : ℝ) ^ m * X₁ := Nat.find_spec hex
  have hm_gt : K < m := by
    by_contra hle
    nlinarith only [hn_ge, hm_spec, hX₁_pos,
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.not_lt.mp hle)]
  set k := m - 1
  have hk_low : (2 : ℝ) ^ k * X₁ ≤ (n : ℝ) := by
    by_contra hlt; exact Nat.find_min hex (by omega : k < m) (lt_of_not_ge hlt)
  have hcnt_le : (A.natCount n : ℝ) ≤ (3 / 2 : ℝ) ^ (k + 1) * (A.realCount X₁ : ℝ) := by
    rw [← A.realCount_natCast]
    have hle_pow : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X₁ := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hm_spec.le
    exact (Nat.cast_le.mpr (A.realCount_mono hle_pow)).trans (hpow (k + 1))
  have hdiv_le : (A.natCount n : ℝ) / (n : ℝ) ≤ C * (3 / 4 : ℝ) ^ k :=
    (div_le_div₀ (by positivity) hcnt_le (by positivity) hk_low).trans <| by
      rw [show ((3 / 2 : ℝ) ^ (k + 1) * (A.realCount X₁ : ℝ)) / ((2 : ℝ) ^ k * X₁) =
          (((3 / 2 : ℝ) * (A.realCount X₁ : ℝ)) / X₁) * (3 / 4 : ℝ) ^ k by
        rw [pow_succ, ← show (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k = (3 / 4 : ℝ) ^ k by
          rw [← div_pow]; norm_num]; ring]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  have hk_eps : 3 * C / ((k : ℝ) + 3) < ε := by
    have hKk : ⌈3 * C / ε⌉₊ + 1 ≤ k := by omega
    have h2 := (div_lt_iff₀ hε).mp (by
      cast_linarith only [hKk, Nat.le_ceil (3 * C / ε)] : 3 * C / ε < (k : ℝ) + 3)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  calc (A.natCount n : ℝ) / (n : ℝ) ≤ C * (3 / 4 : ℝ) ^ k := hdiv_le
    _ ≤ C * (3 / ((k : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left (three_quarters_pow_le_inv k) (by positivity)
    _ = 3 * C / ((k : ℝ) + 3) := by ring
    _ < ε := hk_eps

/-- If `A.realCount (2 * x) / A.realCount x → 1` and `A.IsExactAdditiveComplement B`, then `B` is
infinite. -/
theorem IsExactAdditiveComplement.infinite_right_of_tendsto_realCount_two_mul {A B : Set ℕ}
    (hdoub : Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1))
    (hAB : A.IsExactAdditiveComplement B) : B.Infinite :=
  hAB.infinite_right_of_zero_density (tendsto_natCount_div_zero_of_tendsto_realCount_two_mul hdoub)

/-- Concrete exact additive-complement witness `({0}, Set.univ)`, showing that a positive-density
set admits a finite exact complement. -/
theorem isExactAdditiveComplement_singleton_zero_univ :
    ({0} : Set ℕ).IsExactAdditiveComplement Set.univ := by
  rw [isExactAdditiveComplement_iff_nat]
  have h0 : ∀ n : ℕ, ({0} : Set ℕ).natCount n = 1 := fun n ↦ by
    rw [natCount_def, show ({0} : Set ℕ) ∩ Set.Iic n = {0} by ext k; simp]; simp
  refine ⟨isAdditiveComplement_singleton_zero_univ,
    tendsto_order.mpr ⟨fun c hc ↦ Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hc.trans_le ?_⟩,
      fun c hc ↦ Filter.eventually_atTop.mpr ⟨⌈1 / (c - 1)⌉₊ + 1, fun n hn ↦ ?_⟩⟩⟩
  · rw [h0 n, natCount_univ, le_div_iff₀ (by cast_linarith only [hn])]; cast_linarith only [hc]
  · rw [h0 n, natCount_univ, div_lt_iff₀ (by cast_linarith only [hn])]
    have hmul := (div_lt_iff₀ (sub_pos.mpr hc)).mp
      (by cast_linarith only [hn, Nat.le_ceil (1 / (c - 1))] : 1 / (c - 1) < (n : ℝ))
    cast_linarith only [hmul]

end ExactAdditiveComplement

/-! ### 2. Prefix maxima (`Set.natMaxLe`, `Set.maxLe`) and counting invariance -/

section PrefixMax

/-- Largest element `sSup (A ∩ Set.Iic n)` of `A ⊆ ℕ` at most `n` (`0` if empty). -/
noncomputable def natMaxLe (A : Set ℕ) (n : ℕ) : ℕ := sSup (A ∩ Set.Iic n)

/-- Definitional unfolding of `Set.natMaxLe`. -/
theorem natMaxLe_def (A : Set ℕ) (n : ℕ) : A.natMaxLe n = sSup (A ∩ Set.Iic n) := rfl

/-- Largest element `sSup {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}` of `A ⊆ ℕ` at most `x : ℝ` (`0` if
empty). -/
noncomputable def maxLe (A : Set ℕ) (x : ℝ) : ℕ := sSup {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}

/-- Definitional unfolding of `Set.maxLe`. -/
theorem maxLe_def (A : Set ℕ) (x : ℝ) :
    A.maxLe x = sSup {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x} := rfl

private lemma bddAbove_inter_Iic (A : Set ℕ) (n : ℕ) : BddAbove (A ∩ Set.Iic n) :=
  ⟨n, fun _ ha ↦ ha.2⟩

/-- `A.maxLe x = 0` for negative `x`. -/
theorem maxLe_of_neg (A : Set ℕ) {x : ℝ} (hx : x < 0) : A.maxLe x = 0 := by
  rw [maxLe_def, show ({a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x} : Set ℕ) = ∅ by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hax; linarith [Nat.cast_nonneg (α := ℝ) a]]; simp

/-- Floor bridge `A.maxLe x = A.natMaxLe ⌊x⌋₊` for `0 ≤ x`. -/
theorem maxLe_eq_natMaxLe_floor (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    A.maxLe x = A.natMaxLe ⌊x⌋₊ := by
  rw [maxLe_def, natMaxLe_def]; congr 1; ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic, Nat.le_floor_iff hx]

@[simp, grind =]
theorem maxLe_natCast (A : Set ℕ) (n : ℕ) : A.maxLe (n : ℝ) = A.natMaxLe n := by
  rw [A.maxLe_eq_natMaxLe_floor (Nat.cast_nonneg n), Nat.floor_natCast]

/-- Universal upper bound `A.natMaxLe n ≤ n`. -/
theorem natMaxLe_le (A : Set ℕ) (n : ℕ) : A.natMaxLe n ≤ n := by
  rw [natMaxLe_def]
  rcases (A ∩ Set.Iic n).eq_empty_or_nonempty with h | hne
  · simp [h]
  · exact csSup_le hne fun _ ha ↦ ha.2

/-- Whenever `A ∩ Set.Iic n` is nonempty, `A.natMaxLe n ∈ A`. -/
theorem natMaxLe_mem {A : Set ℕ} {n : ℕ} (h : (A ∩ Set.Iic n).Nonempty) : A.natMaxLe n ∈ A :=
  (Nat.sSup_mem h (bddAbove_inter_Iic A n)).1

/-- Every `a ∈ A` with `a ≤ n` satisfies `a ≤ A.natMaxLe n`. -/
theorem le_natMaxLe {A : Set ℕ} {a n : ℕ} (ha : a ∈ A) (han : a ≤ n) : a ≤ A.natMaxLe n :=
  le_csSup (bddAbove_inter_Iic A n) ⟨ha, han⟩

/-- Monotonicity of `Set.natMaxLe` in the threshold `n`. -/
theorem natMaxLe_mono (A : Set ℕ) {m n : ℕ} (hmn : m ≤ n) : A.natMaxLe m ≤ A.natMaxLe n := by
  rw [natMaxLe_def, natMaxLe_def]
  rcases (A ∩ Set.Iic m).eq_empty_or_nonempty with h | hne
  · simp [h]
  · exact csSup_le_csSup (bddAbove_inter_Iic A n) hne
      (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr hmn))

/-- Counting invariance across `[A.natMaxLe n, n]`: if `A.natMaxLe n ≤ m ≤ n`, then
`A.natCount m = A.natCount n`. -/
theorem natCount_eq_of_natMaxLe_le {A : Set ℕ} {m n : ℕ} (hm : A.natMaxLe n ≤ m) (hmn : m ≤ n) :
    A.natCount m = A.natCount n := by
  symm; refine natCount_eq_of_disjoint_Ioc hmn (Set.disjoint_left.mpr fun a ha ⟨ham, han⟩ ↦ ?_)
  have := le_natMaxLe ha han; omega

/-- Evaluating `Set.natCount` at `A.natMaxLe n` preserves `A.natCount n`. -/
theorem natCount_natMaxLe (A : Set ℕ) (n : ℕ) : A.natCount (A.natMaxLe n) = A.natCount n :=
  natCount_eq_of_natMaxLe_le le_rfl (A.natMaxLe_le n)

/-- Real-threshold counting invariance `A.realCount (A.maxLe x : ℝ) = A.realCount x` for
`0 ≤ x`. -/
theorem realCount_maxLe {A : Set ℕ} {x : ℝ} (hx : 0 ≤ x) :
    A.realCount (A.maxLe x : ℝ) = A.realCount x := by
  rw [A.maxLe_eq_natMaxLe_floor hx, A.realCount_natCast, A.realCount_eq_natCount_floor hx,
    A.natCount_natMaxLe]

/-- Order-enumeration formula `A.natMaxLe n = Nat.nth (· ∈ A) (A.natCount n - 1)` when `A` is
infinite and `1 ≤ A.natCount n`. -/
theorem natMaxLe_eq_nth {A : Set ℕ} (hA : A.Infinite) {n : ℕ} (hc : 1 ≤ A.natCount n) :
    A.natMaxLe n = Nat.nth (· ∈ A) (A.natCount n - 1) := by
  classical
  set ℓ := A.natCount n
  have hnth_le : Nat.nth (· ∈ A) (ℓ - 1) ≤ n := by
    exact_mod_cast nth_sub_one_le_of_realCount_eq hA hc (A.realCount_natCast n)
  have hmem : A.natMaxLe n ∈ A :=
    natMaxLe_mem ⟨Nat.nth (· ∈ A) (ℓ - 1), Nat.nth_mem_of_infinite hA (ℓ - 1), hnth_le⟩
  have hm_eq := Nat.nth_count hmem; set j := Nat.count (· ∈ A) (A.natMaxLe n)
  have hj_lt : j < ℓ := by
    have h1 : A.natCount (A.natMaxLe n) = j + 1 := by rw [← hm_eq, natCount_nth_of_infinite hA j]
    have h2 : A.natCount (A.natMaxLe n) = ℓ := A.natCount_natMaxLe n
    omega
  exact le_antisymm (by rw [← hm_eq]; exact (Nat.nth_strictMono hA).monotone (by omega))
    (le_natMaxLe (Nat.nth_mem_of_infinite hA (ℓ - 1)) hnth_le)

/-- Divergence of `A.natMaxLe` to `+∞` for any infinite set `A ⊆ ℕ`. -/
theorem tendsto_natMaxLe_atTop_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    Filter.Tendsto A.natMaxLe Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    let ⟨a, ha, hba⟩ := hA.exists_gt b; ⟨a, fun _ hn ↦ hba.le.trans (le_natMaxLe ha hn)⟩

/-- Divergence of `A.maxLe` to `+∞` for any infinite set `A ⊆ ℕ`. -/
theorem tendsto_maxLe_atTop_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    Filter.Tendsto A.maxLe Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_natMaxLe_atTop_of_infinite hA) b
    ⟨(N : ℝ), fun x hx ↦ by
      rw [A.maxLe_eq_natMaxLe_floor ((Nat.cast_nonneg N).trans hx)]
      exact hN ⌊x⌋₊ (Nat.le_floor hx)⟩

end PrefixMax

/-! ### 3. Ruzsa's modular covering number (`Set.IsModCover`, `Set.modCoverNum`) -/

section ModCover

/-- `A.IsModCover m U` asserts that every residue class in `ZMod m` is represented as `a + b` with
`a ∈ A ∩ Set.Iic m` and `b ∈ U`. -/
def IsModCover (A : Set ℕ) (m : ℕ) (U : Finset ℤ) : Prop :=
  ∀ r : ZMod m, ∃ a ∈ A ∩ Set.Iic m, ∃ b ∈ U, ((a : ℤ) + b : ZMod m) = r

/-- Definitional unfolding of `Set.IsModCover`. -/
theorem isModCover_def (A : Set ℕ) (m : ℕ) (U : Finset ℤ) :
    A.IsModCover m U =
      ∀ r : ZMod m, ∃ a ∈ A ∩ Set.Iic m, ∃ b ∈ U, ((a : ℤ) + b : ZMod m) = r := rfl

/-- Ruzsa's modular covering number `L_A(m)`: minimum cardinality of a finite subset `U ⊆ ℤ`
satisfying `A.IsModCover m U` (`0` if none exists). -/
noncomputable def modCoverNum (A : Set ℕ) (m : ℕ) : ℕ :=
  sInf {l : ℕ | ∃ U : Finset ℤ, #U = l ∧ A.IsModCover m U}

/-- Definitional unfolding of `Set.modCoverNum`. -/
theorem modCoverNum_def (A : Set ℕ) (m : ℕ) :
    A.modCoverNum m = sInf {l : ℕ | ∃ U : Finset ℤ, #U = l ∧ A.IsModCover m U} := rfl

/-- Upper bound `A.modCoverNum m ≤ #U` for any modular cover `U`. -/
theorem modCoverNum_le_of_isModCover {A : Set ℕ} {m : ℕ} {U : Finset ℤ}
    (h : A.IsModCover m U) : A.modCoverNum m ≤ #U :=
  Nat.sInf_le ⟨U, rfl, h⟩

private lemma isModCover_range_image {A : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA : (A ∩ Set.Iic m).Nonempty) :
    A.IsModCover m ((Finset.range m).image (Nat.cast : ℕ → ℤ)) := by
  have : NeZero m := ⟨by omega⟩; obtain ⟨a₀, ha₀⟩ := hA; intro r; let x : ZMod m := r - a₀
  exact ⟨a₀, ha₀, (x.val : ℤ), Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr x.val_lt, rfl⟩,
    by simp only [Int.cast_natCast, ZMod.natCast_zmod_val, x]; ring⟩

/-- Whenever `1 ≤ m` and `A ∩ Set.Iic m` is nonempty, `A.modCoverNum m` is attained by a modular
cover `U : Finset ℤ`. -/
theorem exists_isModCover_card_eq {A : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA : (A ∩ Set.Iic m).Nonempty) :
    ∃ U : Finset ℤ, #U = A.modCoverNum m ∧ A.IsModCover m U :=
  Nat.sInf_mem (s := {l : ℕ | ∃ U : Finset ℤ, #U = l ∧ A.IsModCover m U})
    ⟨_, _, rfl, isModCover_range_image hm hA⟩

/-- Whenever `1 ≤ m` and `A ∩ Set.Iic m` is nonempty, `A.modCoverNum m` is attained by a subset
`U ⊆ Finset.Icc 1 m` in `ℕ`. -/
theorem exists_finset_Icc_modCover {A : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA : (A ∩ Set.Iic m).Nonempty) :
    ∃ U : Finset ℕ, U ⊆ Finset.Icc 1 m ∧ #U = A.modCoverNum m ∧
      ∀ r : ZMod m, ∃ a ∈ A ∩ Set.Iic m, ∃ u ∈ U, ((a + u : ℕ) : ZMod m) = r := by
  classical
  obtain ⟨U₀, hcard₀, hcov₀⟩ := exists_isModCover_card_eq hm hA
  let φ : ℤ → ℕ := fun b ↦ ((b - 1) % (m : ℤ)).toNat + 1
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hφ_mem : ∀ b : ℤ, φ b ∈ Finset.Icc 1 m := fun b ↦ by
    have := Int.emod_nonneg (b - 1) hm_pos.ne'
    have := Int.emod_lt_of_pos (b - 1) hm_pos; simp only [φ, Finset.mem_Icc]; omega
  have hφ_cast : ∀ b : ℤ, ((φ b : ℕ) : ZMod m) = (b : ZMod m) := fun b ↦ by
    have hdvd : (m : ℤ) ∣ b - (((φ b : ℕ) : ℤ)) := by
      dsimp only [φ]; push_cast; rw [Int.toNat_of_nonneg (Int.emod_nonneg (b - 1) hm_pos.ne')]
      exact ⟨(b - 1) / (m : ℤ), by linarith [Int.mul_ediv_add_emod (b - 1) (m : ℤ)]⟩
    simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr hdvd
  let U : Finset ℕ := U₀.image φ
  have hU_cov : ∀ r : ZMod m, ∃ a ∈ A ∩ Set.Iic m, ∃ u ∈ U, ((a + u : ℕ) : ZMod m) = r := fun r ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := hcov₀ r
    exact ⟨a, ha, φ b, Finset.mem_image_of_mem φ hb,
      by rw [Nat.cast_add, hφ_cast b, ← Int.cast_natCast a]; exact hab⟩
  have hU_ge : A.modCoverNum m ≤ #U := (modCoverNum_le_of_isModCover fun r ↦ by
    obtain ⟨a, ha, u, hu, hau⟩ := hU_cov r
    exact ⟨a, ha, (u : ℤ), Finset.mem_image_of_mem _ hu,
      by simpa only [Int.cast_natCast, Nat.cast_add] using hau⟩).trans Finset.card_image_le
  exact ⟨U, fun u hu ↦ by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hu; exact hφ_mem b,
    le_antisymm (Finset.card_image_le.trans_eq hcard₀) hU_ge, hU_cov⟩

/-- Universal counting lower bound `m ≤ A.natCount m * A.modCoverNum m` for `1 ≤ m` when
`A ∩ Set.Iic m` is nonempty. -/
theorem le_natCount_mul_modCoverNum {A : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA : (A ∩ Set.Iic m).Nonempty) : m ≤ A.natCount m * A.modCoverNum m := by
  classical
  have : NeZero m := ⟨by omega⟩; obtain ⟨U, hcard, hcov⟩ := exists_isModCover_card_eq hm hA
  let FA : Finset ℕ := (Finset.Iic m).filter (· ∈ A)
  have hsurj : (Finset.univ : Finset (ZMod m)) ⊆
      (FA ×ˢ U).image (fun p : ℕ × ℤ ↦ ((p.1 : ℤ) + p.2 : ZMod m)) := fun r _ ↦ by
    obtain ⟨a, ⟨haA, ham⟩, b, hbU, hab⟩ := hcov r
    exact Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ham, haA⟩, hbU⟩, hab⟩
  calc m = #(Finset.univ : Finset (ZMod m)) := by simp [ZMod.card]
    _ ≤ #((FA ×ˢ U).image _) := Finset.card_le_card hsurj
    _ ≤ #(FA ×ˢ U) := Finset.card_image_le
    _ = A.natCount m * A.modCoverNum m := by
        rw [Finset.card_product, A.natCount_eq_card_filter, hcard]

/-- Universal upper bound `A.modCoverNum m ≤ m` for `1 ≤ m` when `A ∩ Set.Iic m` is nonempty. -/
theorem modCoverNum_le_self {A : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hA : (A ∩ Set.Iic m).Nonempty) : A.modCoverNum m ≤ m :=
  (modCoverNum_le_of_isModCover (isModCover_range_image hm hA)).trans
    (Finset.card_image_le.trans (by simp))

/-- Exact evaluation `A.modCoverNum m = m / n` when `A ∩ Set.Iic m` has size `n ∣ m` and forms a
complete residue system modulo `n`. -/
theorem modCoverNum_eq_div_of_completeResidue {A : Set ℕ} {m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hdvd : n ∣ m) (hcnt : A.natCount m = n)
    (hcrs : ∀ r : ZMod n, ∃ a ∈ A ∩ Set.Iic m, (a : ZMod n) = r) :
    A.modCoverNum m = m / n := by
  classical
  obtain ⟨a₀, ha₀, _⟩ := hcrs 0
  set q := m / n; have hnq : n * q = m := Nat.mul_div_cancel' hdvd
  have hlow : q ≤ A.modCoverNum m := Nat.le_of_mul_le_mul_left
    (by rw [hnq, ← hcnt]; exact le_natCount_mul_modCoverNum hm ⟨a₀, ha₀⟩) hn
  have hq_pos : 1 ≤ q := by
    by_contra hq0; have hqz : q = 0 := Nat.eq_zero_of_not_pos hq0; rw [hqz, mul_zero] at hnq; omega
  let U : Finset ℤ := (Finset.range q).image (fun j : ℕ ↦ ((j * n : ℕ) : ℤ))
  have hcov : A.IsModCover m U := by
    have : NeZero m := ⟨by omega⟩
    intro r; set z : ℕ := r.val; obtain ⟨a, ha, haz⟩ := hcrs (z : ZMod n)
    have haz_int : ((a : ℤ) : ZMod n) = ((z : ℤ) : ZMod n) := by
      simpa only [Int.cast_natCast] using haz
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) (z : ℤ) n).mp haz_int
    have hq_int_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
    set j : ℕ := (t % (q : ℤ)).toNat
    have hj_nonneg := Int.emod_nonneg t hq_int_pos.ne'
    have hj_lt_int := Int.emod_lt_of_pos t hq_int_pos
    refine ⟨a, ha, ((j * n : ℕ) : ℤ),
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), ?_⟩
    have hdvd_m : (m : ℤ) ∣ (z : ℤ) - ((a : ℤ) + ((j * n : ℕ) : ℤ)) := by
      refine ⟨t / (q : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod t (q : ℤ)
      have hmnq : (m : ℤ) = (n : ℤ) * (q : ℤ) := by exact_mod_cast hnq.symm
      push_cast; rw [Int.toNat_of_nonneg hj_nonneg, hmnq]; nlinarith only [ht, hdiv]
    simpa only [z, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr hdvd_m
  exact le_antisymm ((modCoverNum_le_of_isModCover hcov).trans
    (Finset.card_image_le.trans (by simp))) hlow

end ModCover

/-! ### 4. Ruzsa's lacunary modular covering theorem -/

section LacunaryModCover

private noncomputable def lacunaryInterval (t : ℕ) (r : ℕ → ℕ) (ε : ℝ) : ℕ → ℕ × ℝ × ℝ
  | 0 => (0, 0, ε / ((t : ℝ) * (r 0 : ℝ)))
  | i + 1 =>
    let M := ⌈(lacunaryInterval t r ε i).2.1 * (r (i + 1) : ℝ)⌉₊
    (M, ((M : ℝ) + ((i + 1 : ℝ) / (t : ℝ))) / (r (i + 1) : ℝ),
      ((M : ℝ) + (((i + 1 : ℝ) + ε) / (t : ℝ))) / (r (i + 1) : ℝ))

private lemma lacunaryInterval_props {t : ℕ} {r : ℕ → ℕ} {ε : ℝ} (ht : 2 ≤ t)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hr_pos : ∀ i, 1 ≤ r i)
    (hr_gap : ∀ i, (4 / ε) * (t : ℝ) * (r i : ℝ) ≤ (r (i + 1) : ℝ)) :
    (∀ i, 0 ≤ (lacunaryInterval t r ε i).2.1 ∧
      (lacunaryInterval t r ε i).2.2 - (lacunaryInterval t r ε i).2.1 =
        ε / ((t : ℝ) * (r i : ℝ))) ∧
    (∀ i θ, (lacunaryInterval t r ε i).2.1 ≤ θ → θ ≤ (lacunaryInterval t r ε i).2.2 →
      ((lacunaryInterval t r ε i).1 : ℝ) + (i : ℝ) / (t : ℝ) ≤ θ * (r i : ℝ) ∧
        θ * (r i : ℝ) ≤ ((lacunaryInterval t r ε i).1 : ℝ) + ((i : ℝ) + ε) / (t : ℝ)) ∧
    (∀ i < t, (lacunaryInterval t r ε i).2.1 ≤ (lacunaryInterval t r ε (t - 1)).2.1 ∧
      (lacunaryInterval t r ε (t - 1)).2.2 ≤ (lacunaryInterval t r ε i).2.2) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hr_rpos : ∀ i, (0 : ℝ) < (r i : ℝ) := fun i ↦ by cast_linarith only [hr_pos i]
  have hlen : ∀ i, 0 ≤ (lacunaryInterval t r ε i).2.1 ∧
      (lacunaryInterval t r ε i).2.2 - (lacunaryInterval t r ε i).2.1 =
        ε / ((t : ℝ) * (r i : ℝ)) := fun i ↦ by
    cases i with
    | zero => exact ⟨le_rfl, by simp [lacunaryInterval]⟩
    | succ i =>
      simp only [lacunaryInterval]; have := hr_rpos (i + 1)
      exact ⟨by positivity, by field_simp; ring⟩
  have hphase : ∀ i θ, (lacunaryInterval t r ε i).2.1 ≤ θ →
      θ ≤ (lacunaryInterval t r ε i).2.2 →
      ((lacunaryInterval t r ε i).1 : ℝ) + (i : ℝ) / (t : ℝ) ≤ θ * (r i : ℝ) ∧
        θ * (r i : ℝ) ≤ ((lacunaryInterval t r ε i).1 : ℝ) + ((i : ℝ) + ε) / (t : ℝ) := by
    intro i θ h1 h2; cases i with
    | zero =>
      simp only [lacunaryInterval, Nat.cast_zero, zero_div, zero_add] at h1 h2 ⊢
      have hr0 := hr_rpos 0
      exact ⟨mul_nonneg h1 hr0.le, by
        linarith [(le_div_iff₀ hr0).mp (by simpa only [div_mul_eq_div_div] using h2)]⟩
    | succ i =>
      simp only [lacunaryInterval, Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      exact ⟨(div_le_iff₀ (hr_rpos (i + 1))).mp h1, (le_div_iff₀ (hr_rpos (i + 1))).mp h2⟩
  have hstep : ∀ i, i + 1 < t →
      (lacunaryInterval t r ε i).2.1 ≤ (lacunaryInterval t r ε (i + 1)).2.1 ∧
        (lacunaryInterval t r ε (i + 1)).2.2 ≤ (lacunaryInterval t r ε i).2.2 := fun i hi ↦ by
    obtain ⟨hu_nonneg, hdiff⟩ := hlen i; have hri := hr_rpos i; have hri1 := hr_rpos (i + 1)
    set ui := (lacunaryInterval t r ε i).2.1; set vi := (lacunaryInterval t r ε i).2.2
    have hMi1_ge := Nat.le_ceil (ui * (r (i + 1) : ℝ))
    have hMi1_lt := Nat.ceil_lt_add_one (mul_nonneg hu_nonneg hri1.le)
    have hgap4 : 4 ≤ (vi - ui) * (r (i + 1) : ℝ) := by
      rw [hdiff, div_mul_eq_mul_div, le_div_iff₀ (mul_pos ht_pos hri)]
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have h1 : 4 * ((t : ℝ) * (r i : ℝ)) = ε * ((4 / ε) * (t : ℝ) * (r i : ℝ)) := by field_simp
      linarith [mul_le_mul_of_nonneg_left (hr_gap i) hε_pos.le]
    have hfrac_lt : ((i + 1 : ℝ) + ε) / (t : ℝ) < 1 := by
      rw [div_lt_one ht_pos]
      cast_linarith only [hi, hε_lt]
    simp only [lacunaryInterval]
    exact ⟨(le_div_iff₀ hri1).mpr (by linarith [(by positivity : 0 ≤ (i + 1 : ℝ) / (t : ℝ))]),
      (div_le_iff₀ hri1).mpr (by linarith)⟩
  refine ⟨hlen, hphase, fun i hi ↦ ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ t - 1)
  have hrec : ∀ s : ℕ, i + s < t →
      (lacunaryInterval t r ε i).2.1 ≤ (lacunaryInterval t r ε (i + s)).2.1 ∧
        (lacunaryInterval t r ε (i + s)).2.2 ≤ (lacunaryInterval t r ε i).2.2 := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨h1, h2⟩ := ih (by omega); obtain ⟨hs1, hs2⟩ := hstep (i + s) (by omega)
      rw [show i + (s + 1) = i + s + 1 by omega]; exact ⟨h1.trans hs1, hs2.trans h2⟩
  rw [hd]; exact hrec d (by omega)

private lemma lacunary_mod_rem_bounds {t : ℕ} {r : ℕ → ℕ} {ε : ℝ} (ht : 2 ≤ t)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8) (hr_pos : ∀ i, 1 ≤ r i)
    (hr_gap : ∀ i, (4 / ε) * (t : ℝ) * (r i : ℝ) ≤ (r (i + 1) : ℝ)) :
    let K := 4 * r (t - 1) * ⌈1 / ε⌉₊; let Q := t * K; let E := ⌈ε * (K : ℝ)⌉₊
    let p := ⌈(Q : ℝ) * (lacunaryInterval t r ε (t - 1)).2.1⌉₊
    1 ≤ K ∧ E < K ∧ (E : ℝ) ≤ 2 * ε * (K : ℝ) ∧
      ∀ i < t, i * K ≤ (p * r i) % Q ∧ (p * r i) % Q ≤ i * K + E := by
  dsimp only
  obtain ⟨hlen, hphase, hnest⟩ := lacunaryInterval_props ht hε_pos (by linarith) hr_pos hr_gap
  set K := 4 * r (t - 1) * ⌈1 / ε⌉₊; set Q := t * K; set E := ⌈ε * (K : ℝ)⌉₊
  set ut := (lacunaryInterval t r ε (t - 1)).2.1; set vt := (lacunaryInterval t r ε (t - 1)).2.2
  set p := ⌈(Q : ℝ) * ut⌉₊
  have hceil8 : (8 : ℝ) ≤ ⌈1 / ε⌉₊ :=
    ((le_div_iff₀ hε_pos).mpr (by linarith)).trans (Nat.le_ceil _)
  have hr_last := hr_pos (t - 1)
  have hK_cast : (K : ℝ) = 4 * (r (t - 1) : ℝ) * (⌈1 / ε⌉₊ : ℝ) := by push_cast [K]; ring
  have hK_ge32 : 32 ≤ K := by cast_nlinarith only [hK_cast, hr_last, hceil8]
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by
    have : 0 < Q := by positivity
    cast_linarith only [this]
  have hε_ceil : (1 : ℝ) ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / ε)) hε_pos.le
    rwa [mul_one_div_cancel hε_pos.ne'] at this
  have hεK_ge4 : 4 ≤ ε * (K : ℝ) := by rw [hK_cast]; cast_nlinarith only [hr_last, hε_ceil]
  have hE_lt_real := Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * (K : ℝ))
  have hE_lt_K : E < K := by cast_nlinarith only [hE_lt_real, hK_ge32, hε_le]
  have hQ_eq : (Q : ℝ) = (t : ℝ) * (K : ℝ) := by push_cast [Q]; ring
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  have hθ_in : ut ≤ (p : ℝ) / (Q : ℝ) ∧ (p : ℝ) / (Q : ℝ) ≤ vt := by
    have hQdiff : 4 ≤ (Q : ℝ) * (vt - ut) := by
      rw [(hlen (t - 1)).right, hQ_eq, hK_cast]
      have hr_ne : (r (t - 1) : ℝ) ≠ 0 := by positivity
      rw [show (t : ℝ) * (4 * (r (t - 1) : ℝ) * (⌈1 / ε⌉₊ : ℝ)) *
          (ε / ((t : ℝ) * (r (t - 1) : ℝ))) = 4 * (ε * (⌈1 / ε⌉₊ : ℝ)) by field_simp]; linarith
    have hp_ge := Nat.le_ceil ((Q : ℝ) * ut)
    have hp_lt := Nat.ceil_lt_add_one (mul_nonneg hQ_rpos.le (hlen (t - 1)).left)
    exact ⟨(le_div_iff₀ hQ_rpos).mpr (by linarith), (div_le_iff₀ hQ_rpos).mpr (by linarith)⟩
  refine ⟨by omega, hE_lt_K, by linarith, fun i hi ↦ ?_⟩
  obtain ⟨hni1, hni2⟩ := hnest i hi
  obtain ⟨hp1, hp2⟩ := hphase i ((p : ℝ) / (Q : ℝ)) (hni1.trans hθ_in.left) (hθ_in.right.trans hni2)
  set Mi := (lacunaryInterval t r ε i).fst
  have hnat1 : Mi * Q + i * K ≤ p * r i := by
    have h := mul_le_mul_of_nonneg_left hp1 hQ_rpos.le
    rw [show (Q : ℝ) * ((Mi : ℝ) + (i : ℝ) / (t : ℝ)) =
        (Mi : ℝ) * (Q : ℝ) + (i : ℝ) * (K : ℝ) by rw [hQ_eq]; field_simp,
      show (Q : ℝ) * ((p : ℝ) / (Q : ℝ) * (r i : ℝ)) = (p : ℝ) * (r i : ℝ) by field_simp] at h
    cast_linarith only [h]
  have hnat2 : p * r i ≤ Mi * Q + i * K + E := by
    have h := mul_le_mul_of_nonneg_left hp2 hQ_rpos.le
    rw [show (Q : ℝ) * ((p : ℝ) / (Q : ℝ) * (r i : ℝ)) = (p : ℝ) * (r i : ℝ) by field_simp,
      show (Q : ℝ) * ((Mi : ℝ) + ((i : ℝ) + ε) / (t : ℝ)) =
        (Mi : ℝ) * (Q : ℝ) + (i : ℝ) * (K : ℝ) + ε * (K : ℝ) by
        rw [hQ_eq]; field_simp; ring] at h
    cast_linarith only [h, Nat.le_ceil (ε * (K : ℝ))]
  set rem := p * r i - Mi * Q
  have hrem_lt_Q : rem < Q := by
    have h1 : (i + 1) * K ≤ t * K := Nat.mul_le_mul_right K hi
    have h2 : i * K + K = (i + 1) * K := by ring
    omega
  have hcomm : Q * Mi = Mi * Q := mul_comm Q Mi
  rw [show p * r i = Q * Mi + rem by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_Q]; omega

private lemma mod_eq_of_add_mod_eq {Q w a b : ℕ} (ha : a < Q) (hb : b < Q)
    (heq : (w + a) % Q = (w + b) % Q) : a = b := by
  have : NeZero Q := ⟨by omega⟩
  have hz : ((w + a : ℕ) : ZMod Q) = ((w + b : ℕ) : ZMod Q) := by
    rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
  push_cast at hz
  have hval := congrArg ZMod.val (add_left_cancel hz)
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

private lemma lacunary_isModCover {A : Set ℕ} {m t K E p c : ℕ} {r : ℕ → ℕ}
    (hm : 1 ≤ m) (ht : 2 ≤ t) (hK : 1 ≤ K) (hE : E < K)
    (hr_mem : ∀ i < t, r i ∈ A ∩ Set.Iic m) (hr_le : ∀ i < t, r i ≤ r (t - 1))
    (hrem : ∀ i < t, i * K ≤ (p * r i) % (t * K) ∧ (p * r i) % (t * K) ≤ i * K + E) :
    A.IsModCover m (((Finset.range (m + r (t - 1))).filter
      (fun u ↦ (p * u + c) % (t * K) < K + E)).image (Nat.cast : ℕ → ℤ)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  set Q := t * K; have hQ_ge2K : 2 * K ≤ Q := Nat.mul_le_mul_right K ht
  intro res
  set d : ℕ := (res - (r (t - 1) : ZMod m)).val; have hd_lt : d < m := ZMod.val_lt _
  set n : ℕ := r (t - 1) + d
  have hn_cast : (n : ZMod m) = res := by
    simp only [n, Nat.cast_add, d, ZMod.natCast_zmod_val]; ring
  set z : ℕ := (p * n + c + Q - E) % Q; have hz_lt : z < Q := Nat.mod_lt _ (by omega)
  set i : ℕ := z / K
  have hi_lt : i < t := Nat.div_lt_of_lt_mul (by simpa only [mul_comm] using hz_lt)
  have hri_le := hr_le i hi_lt; set u : ℕ := n - r i; have hu_add : r i + u = n := by omega
  set w : ℕ := (p * r i) % Q; obtain ⟨hw_lo, hw_hi⟩ := hrem i hi_lt
  have hz_lo : i * K ≤ z := by simpa only [mul_comm] using Nat.mul_div_le z K
  have hz_hi : z < i * K + K := by
    have h1 : z < K * (i + 1) := Nat.lt_mul_div_succ z (by omega : 0 < K)
    have h2 : K * (i + 1) = i * K + K := by ring
    omega
  set d' : ℕ := z + E - w
  have hmod_left : (w + (p * u + c) % Q) % Q = (p * n + c) % Q := by
    calc (w + (p * u + c) % Q) % Q
        = (p * r i + (p * u + c)) % Q := by simp only [w, Nat.mod_add_mod, Nat.add_mod_mod]
      _ = (p * (r i + u) + c) % Q := by congr 1; ring
      _ = (p * n + c) % Q := by rw [hu_add]
  have hmod_right : (w + d') % Q = (p * n + c) % Q := by
    rw [show w + d' = z + E by omega, show (z + E) % Q = (p * n + c + Q - E + E) % Q by
      simp only [z, Nat.mod_add_mod], show p * n + c + Q - E + E = p * n + c + Q by omega,
      Nat.add_mod_right]
  have hu_mod : (p * u + c) % Q = d' :=
    mod_eq_of_add_mod_eq (Nat.mod_lt _ (by omega)) (by omega) (hmod_left.trans hmod_right.symm)
  refine ⟨r i, hr_mem i hi_lt, (u : ℤ), Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu_mod ▸ (by omega : d' < K + E)⟩),
    ?_⟩
  have hcast : ((r i : ℤ) + (u : ℤ) : ZMod m) = (n : ZMod m) := by
    rw [← hu_add, Nat.cast_add]; push_cast; rfl
  exact hcast.trans hn_cast

private lemma exists_shift_card_le (M Q L p : ℕ) (hQ : 1 ≤ Q) (hL : L ≤ Q) :
    ∃ c₀ ∈ Finset.range Q,
      #((Finset.range M).filter (fun u ↦ (p * u + c₀) % Q < L)) * Q ≤ M * L := by
  have hsum : ∑ c ∈ Finset.range Q, #((Finset.range M).filter (fun u ↦ (p * u + c) % Q < L)) =
      M * L := by
    calc ∑ c ∈ Finset.range Q, #((Finset.range M).filter (fun u ↦ (p * u + c) % Q < L))
        = ∑ u ∈ Finset.range M, ∑ c ∈ Finset.range Q, if (p * u + c) % Q < L then 1 else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.card_filter _ _
      _ = ∑ _u ∈ Finset.range M, L := Finset.sum_congr rfl fun u _ ↦ by
          have hbij : ∑ c ∈ Finset.range Q, (if (p * u + c) % Q < L then 1 else 0) =
              ∑ y ∈ Finset.range Q, (if y < L then 1 else 0) := by
            refine Finset.sum_bij (fun c _ ↦ (p * u + c) % Q)
              (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
              (fun _ h1 _ h2 heq ↦ mod_eq_of_add_mod_eq (Finset.mem_range.mp h1)
                (Finset.mem_range.mp h2) heq) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
            have hyQ := Finset.mem_range.mp hy; have hpu := Nat.mod_lt (p * u) (by omega : 0 < Q)
            refine ⟨(y + Q - (p * u) % Q) % Q, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
            rw [show (p * u + (y + Q - (p * u) % Q) % Q) % Q =
                ((p * u) % Q + (y + Q - (p * u) % Q)) % Q by
                simp only [Nat.add_mod_mod, Nat.mod_add_mod],
              show (p * u) % Q + (y + Q - (p * u) % Q) = y + Q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hyQ]
          rw [hbij, ← Finset.card_filter,
            show (Finset.range Q).filter (· < L) = Finset.range L by ext y; simp; omega,
            Finset.card_range]
      _ = M * L := by simp
  by_contra hall; push Not at hall
  have hgt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul, hsum, mul_comm Q] at hgt
  exact lt_irrefl _ hgt

private lemma lacunary_ratio_algebra {m k t K E L rlast : ℕ} {ε : ℝ}
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hε_pos : 0 < ε) (hε_le8 : ε ≤ 1 / 8)
    (ht_ge : (1 - 2 * ε) * (k : ℝ) ≤ (t : ℝ))
    (hr_le : (rlast : ℝ) ≤ ε * (m : ℝ)) (hE_le : (E : ℝ) ≤ 2 * ε * (K : ℝ))
    (hLQ : L * (t * K) ≤ (m + rlast) * (K + E)) :
    ((k : ℝ) * (L : ℝ)) / (m : ℝ) < 1 + 16 * ε := by
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by cast_linarith only [hm]
  have hK_rpos : (0 : ℝ) < (K : ℝ) := by cast_linarith only [hK]
  have hprod := mul_le_mul (by linarith : (m : ℝ) + rlast ≤ (1 + ε) * m)
    (by linarith : (K : ℝ) + E ≤ (1 + 2 * ε) * K) (by positivity) (by positivity)
  have hLt : (L : ℝ) * (t : ℝ) ≤ (1 + ε) * (1 + 2 * ε) * (m : ℝ) :=
    le_of_mul_le_mul_right (by cast_linarith only [hLQ, hprod]) hK_rpos
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hkL : (k : ℝ) * (L : ℝ) * (1 - 2 * ε) ≤ (1 + ε) * (1 + 2 * ε) * (m : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left ht_ge (Nat.cast_nonneg L)]
  have halg : (1 + ε) * (1 + 2 * ε) < (1 + 16 * ε) * (1 - 2 * ε) := by
    nlinarith only [hε_pos, hε_le8]
  exact (div_lt_iff₀ hm_rpos).mpr (lt_of_mul_lt_mul_right (by nlinarith only [hkL, halg, hm_rpos])
    h12ε.le)

/-- **Ruzsa's lacunary modular covering theorem.**
If `A ⊆ ℕ` is an infinite set of positive integers whose strictly increasing enumeration
`a n = Nat.nth (· ∈ A) n` satisfies `a (n + 1) / ((n + 1) * a n) → +∞`, then
`(A.natCount m * A.modCoverNum m : ℝ) / m → 1` as `m → ∞`. -/
theorem tendsto_natCount_mul_modCoverNum_div_of_superLacunary {A : Set ℕ}
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hA : A.Infinite)
    (hlac : Filter.Tendsto
      (fun n : ℕ ↦ (Nat.nth (· ∈ A) (n + 1) : ℝ) / ((n + 1 : ℝ) * Nat.nth (· ∈ A) n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m : ℕ ↦ (A.natCount m * A.modCoverNum m : ℝ) / (m : ℝ))
      Filter.atTop (nhds 1) := by
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  have ha_mem : ∀ n, a n ∈ A := fun n ↦ Nat.nth_mem_of_infinite hA n
  have ha_pos : ∀ n, 1 ≤ a n := fun n ↦ hA_pos (a n) (ha_mem n)
  have ha_mono : StrictMono a := Nat.nth_strictMono hA
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Filter.eventually_atTop.mpr ⟨max (a 0) 1, fun m hm ↦ ?_⟩, fun c hc ↦ ?_⟩
  · have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
    have hmul := le_natCount_mul_modCoverNum hm1 ⟨a 0, ha_mem 0, (le_max_left _ _).trans hm⟩
    exact hc.trans_le ((le_div_iff₀ (by cast_linarith only [hm1])).mpr
      (by cast_linarith only [hmul]))
  · set δ : ℝ := c - 1; have hδ_pos : 0 < δ := sub_pos.mpr hc
    set ε : ℝ := min (1 / 8 : ℝ) (δ / 16)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_le8 : ε ≤ 1 / 8 := min_le_left _ _
    have hε_leδ : 16 * ε ≤ δ := by linarith [min_le_right (1 / 8 : ℝ) (δ / 16)]
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlac (Filter.Ici_mem_atTop (4 / ε ^ 2)))
    have hgap_all : ∀ j ≥ N₁, (4 / ε ^ 2) * ((j + 1 : ℝ) * (a j : ℝ)) ≤ (a (j + 1) : ℝ) :=
      fun j hj ↦ (le_div_iff₀ (mul_pos (by positivity)
        (by cast_linarith only [ha_pos j]))).mp (hN₁ j hj)
    set K₀ : ℕ := max (N₁ + 3) (⌈((N₁ : ℝ) + 3) / ε⌉₊ + 20)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_natCount_atTop_iff_infinite.mpr hA) (Filter.Ici_mem_atTop K₀))
    refine Filter.eventually_atTop.mpr ⟨max M₀ 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
    set k : ℕ := A.natCount m; have hk_ge : K₀ ≤ k := hM₀ m ((le_max_left _ _).trans hm)
    have hk_ge20 : 20 ≤ k := le_trans (le_trans (Nat.le_add_left 20 _) (le_max_right _ _)) hk_ge
    set j₀ : ℕ := ⌊ε * (k : ℝ)⌋₊
    have hj₀_ge : N₁ + 2 ≤ j₀ := Nat.le_floor <| by
      have hk_ceil : ⌈((N₁ : ℝ) + 3) / ε⌉₊ + 20 ≤ k := le_trans (le_max_right _ _) hk_ge
      have h2 := (div_le_iff₀ hε_pos).mp (Nat.le_ceil (((N₁ : ℝ) + 3) / ε))
      cast_nlinarith only [hk_ceil, h2, hε_pos]
    have hj₀_le : (j₀ : ℝ) ≤ ε * (k : ℝ) := Nat.floor_le (by positivity)
    have hj₀_gt : ε * (k : ℝ) - 1 < (j₀ : ℝ) := Nat.sub_one_lt_floor _
    set t : ℕ := k - 1 - j₀
    have hj₀_lt_k : j₀ + 1 < k := by cast_nlinarith only [hj₀_le, hk_ge20, hε_le8]
    have ht_add : t + j₀ + 1 = k := by omega
    have ht_real_ge : (1 - 2 * ε) * (k : ℝ) ≤ (t : ℝ) := by
      cast_nlinarith only [ht_add, hj₀_le, hk_ge20, hj₀_ge]
    have ht2 : 2 ≤ t := by cast_nlinarith only [ht_real_ge, hk_ge20, hε_le8]
    let r : ℕ → ℕ := fun i ↦ a (j₀ + i)
    have hak1_le_m : a (k - 1) ≤ m := by
      exact_mod_cast nth_sub_one_le_of_realCount_eq hA (by omega : 1 ≤ k) (A.realCount_natCast m)
    have hr_mem : ∀ i < t, r i ∈ A ∩ Set.Iic m := fun i hi ↦
      ⟨ha_mem (j₀ + i), (ha_mono.monotone (by omega : j₀ + i ≤ k - 1)).trans hak1_le_m⟩
    have hr_last_le : (r (t - 1) : ℝ) ≤ ε * (m : ℝ) := by
      have hgap := hgap_all (k - 2) (by omega); rw [show k - 2 + 1 = k - 1 by omega] at hgap
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hstep1 : (4 / ε ^ 2) * (a (k - 2) : ℝ) ≤ (m : ℝ) := by
        cast_nlinarith only [hgap, hak1_le_m]
      have h := mul_le_mul_of_nonneg_left hstep1 (sq_nonneg ε)
      rw [show ε ^ 2 * (4 / ε ^ 2 * (a (k - 2) : ℝ)) = 4 * (a (k - 2) : ℝ) by field_simp] at h
      rw [show r (t - 1) = a (k - 2) by simp only [r, show j₀ + (t - 1) = k - 2 by omega]]
      nlinarith only [h, hε_pos, hε_le8, Nat.cast_nonneg (α := ℝ) m]
    have hr_gap : ∀ i, (4 / ε) * (t : ℝ) * (r i : ℝ) ≤ (r (i + 1) : ℝ) := fun i ↦ by
      have hgap := hgap_all (j₀ + i) (by omega)
      have ht_le_k : t ≤ k := by omega
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have h := mul_le_mul_of_nonneg_left
        (by cast_nlinarith only [ht_le_k, hj₀_gt, hε_pos] : ε * (t : ℝ) ≤ ((j₀ + i : ℕ) : ℝ) + 1)
        (by positivity : 0 ≤ 4 / ε ^ 2)
      rw [show 4 / ε ^ 2 * (ε * (t : ℝ)) = 4 / ε * (t : ℝ) by field_simp] at h
      have hmul := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (a (j₀ + i)))
      dsimp only [r]; rw [show j₀ + (i + 1) = j₀ + i + 1 by omega]; linarith
    obtain ⟨hK1, hE_lt_K, hE_le2, hrem⟩ :=
      lacunary_mod_rem_bounds ht2 hε_pos hε_le8 (fun i ↦ ha_pos (j₀ + i)) hr_gap
    set K := 4 * r (t - 1) * ⌈1 / ε⌉₊; set Q := t * K; set E := ⌈ε * (K : ℝ)⌉₊
    set p := ⌈(Q : ℝ) * (lacunaryInterval t r ε (t - 1)).2.1⌉₊
    have h2K : 2 * K ≤ Q := Nat.mul_le_mul_right K ht2
    obtain ⟨c₀, _, hc₀⟩ := exists_shift_card_le (m + r (t - 1)) Q (K + E) p (by omega) (by omega)
    have hcov := lacunary_isModCover hm1 ht2 hK1 hE_lt_K hr_mem
      (fun i hi ↦ ha_mono.monotone (by omega)) hrem (c := c₀)
    have hLQ := (Nat.mul_le_mul_right Q
      ((modCoverNum_le_of_isModCover hcov).trans Finset.card_image_le)).trans hc₀
    exact (lacunary_ratio_algebra hm1 hK1 hε_pos hε_le8 ht_real_ge hr_last_le hE_le2 hLQ).trans_le
      (by linarith)

end LacunaryModCover

/-! ### 5. Ruzsa's block-union exact complement construction -/

section RuzsaBlockUnion

/-- Ruzsa's block-union complement set
`⋃ k, {u + t * m k | u ∈ U k, q k - 1 ≤ t ≤ (q (k + 1) * m (k + 1)) / m k}`. -/
def ruzsaBlockUnion (m q : ℕ → ℕ) (U : ℕ → Finset ℕ) : Set ℕ :=
  ⋃ k : ℕ, {b : ℕ | ∃ u ∈ U k,
    ∃ t ∈ Set.Icc (q k - 1) ((q (k + 1) * m (k + 1)) / m k), b = u + t * m k}

/-- Definitional unfolding of `Set.ruzsaBlockUnion`. -/
theorem ruzsaBlockUnion_def (m q : ℕ → ℕ) (U : ℕ → Finset ℕ) :
    ruzsaBlockUnion m q U =
      ⋃ k : ℕ, {b : ℕ | ∃ u ∈ U k,
        ∃ t ∈ Set.Icc (q k - 1) ((q (k + 1) * m (k + 1)) / m k), b = u + t * m k} := rfl

/-- Every element of `Set.ruzsaBlockUnion m q U` is positive when `U k ⊆ Finset.Icc 1 (m k)` for
all `k`. -/
theorem pos_of_mem_ruzsaBlockUnion {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hU : ∀ k, U k ⊆ Finset.Icc 1 (m k)) {b : ℕ} (hb : b ∈ ruzsaBlockUnion m q U) : 1 ≤ b := by
  rw [ruzsaBlockUnion_def, Set.mem_iUnion] at hb
  obtain ⟨k, u, hu, _, _, rfl⟩ := hb; have := (Finset.mem_Icc.mp (hU k hu)).1; omega

/-- Every integer `n > q 0 * m 0` lies in `A + ruzsaBlockUnion m q U` whenever `m k ≥ 1`,
`q k ≥ 1`, `q k * m k` is unbounded, `U k ⊆ Finset.Icc 1 (m k)`, and each `U k` covers
`ZMod (m k)` with `A ∩ Set.Iic (m k)`. -/
theorem mem_add_ruzsaBlockUnion {A : Set ℕ} {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hm : ∀ k, 1 ≤ m k) (hq : ∀ k, 1 ≤ q k) (hunb : ∀ N : ℕ, ∃ k, N < q k * m k)
    (hU : ∀ k, U k ⊆ Finset.Icc 1 (m k))
    (hcov : ∀ k (r : ZMod (m k)), ∃ a ∈ A ∩ Set.Iic (m k), ∃ u ∈ U k,
      ((a + u : ℕ) : ZMod (m k)) = r)
    {n : ℕ} (hn : q 0 * m 0 < n) : n ∈ A + ruzsaBlockUnion m q U := by
  classical
  have hex : ∃ k : ℕ, n ≤ q k * m k := by obtain ⟨k, hk⟩ := hunb n; exact ⟨k, hk.le⟩
  set k₁ := Nat.find hex; have hk₁_ge : n ≤ q k₁ * m k₁ := Nat.find_spec hex
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    have hkz : k₁ = 0 := by omega
    rw [hkz] at hk₁_ge; omega
  set k := k₁ - 1; have hk_succ : k + 1 = k₁ := Nat.sub_add_cancel hk₁_pos
  have hk_lt : q k * m k < n := by
    by_contra hle; exact Nat.find_min hex (by omega : k < k₁) (Nat.not_lt.mp hle)
  have hk_le : n ≤ q (k + 1) * m (k + 1) := hk_succ ▸ hk₁_ge
  obtain ⟨a, ⟨haA, ham⟩, u, huU, hau⟩ := hcov k (n : ZMod (m k))
  have ham_le : a ≤ m k := Set.mem_Iic.mp ham
  have hu_le : u ≤ m k := (Finset.mem_Icc.mp (hU k huU)).2
  have hau_int : (((a + u : ℕ) : ℤ) : ZMod (m k)) = ((n : ℤ) : ZMod (m k)) := by
    simpa only [Int.cast_natCast] using hau
  obtain ⟨z, hz⟩ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((a + u : ℕ) : ℤ) (n : ℤ) (m k)).mp hau_int
  have hmk_pos : (0 : ℤ) < (m k : ℤ) := by have := hm k; omega
  have hmk_le_qm : m k ≤ q k * m k := Nat.le_mul_of_pos_left (m k) (hq k)
  have hz_nonneg : 0 ≤ z := by
    by_contra hneg
    have : (m k : ℤ) * z ≤ -(m k : ℤ) := by nlinarith only [hneg, hmk_pos]
    omega
  set t : ℕ := z.toNat
  have ht_eq : n = a + u + t * m k := by
    zify; push_cast at hz; rw [Int.toNat_of_nonneg hz_nonneg]; linarith only [hz]
  have ht_ge : q k - 1 ≤ t := by
    by_contra hlt; have := hq k; have := hm k
    have hmul : (t + 2) * m k ≤ q k * m k := Nat.mul_le_mul_right (m k) (by omega)
    nlinarith only [hmul, hk_lt, ht_eq, ham_le, hu_le]
  have ht_le : t ≤ (q (k + 1) * m (k + 1)) / m k :=
    (Nat.le_div_iff_mul_le (hm k)).mpr (by omega : t * m k ≤ q (k + 1) * m (k + 1))
  refine Set.mem_add.mpr ⟨a, haA, u + t * m k, ?_, by omega⟩
  rw [ruzsaBlockUnion_def, Set.mem_iUnion]; exact ⟨k, u, huU, t, ⟨ht_ge, ht_le⟩, rfl⟩

/-- `A.IsAdditiveComplement (ruzsaBlockUnion m q U)` under the covering and unboundedness
hypotheses. -/
theorem isAdditiveComplement_ruzsaBlockUnion {A : Set ℕ} {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hm : ∀ k, 1 ≤ m k) (hq : ∀ k, 1 ≤ q k) (hunb : ∀ N : ℕ, ∃ k, N < q k * m k)
    (hU : ∀ k, U k ⊆ Finset.Icc 1 (m k))
    (hcov : ∀ k (r : ZMod (m k)), ∃ a ∈ A ∩ Set.Iic (m k), ∃ u ∈ U k,
      ((a + u : ℕ) : ZMod (m k)) = r) :
    A.IsAdditiveComplement (ruzsaBlockUnion m q U) :=
  isAdditiveComplement_iff.mpr ⟨q 0 * m 0 + 1, fun _ hn ↦
    Set.mem_add.mp (mem_add_ruzsaBlockUnion hm hq hunb hU hcov (by omega))⟩

private lemma block_subset_image (m : ℕ) (U : Finset ℕ) (a b : ℕ) :
    {x : ℕ | ∃ u ∈ U, ∃ t ∈ Set.Icc a b, x = u + t * m} ⊆
      (((U ×ˢ Finset.Icc a b).image fun p ↦ p.fst + p.snd * m : Finset ℕ) : Set ℕ) := by
  rintro _ ⟨u, hu, t, ⟨h1, h2⟩, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(u, t), Finset.mem_product.mpr ⟨hu, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, rfl⟩)

private lemma block_card_le (m : ℕ) (U : Finset ℕ) (a b : ℕ) (hab : a ≤ b) :
    ({x : ℕ | ∃ u ∈ U, ∃ t ∈ Set.Icc a b, x = u + t * m} : Set ℕ).ncard ≤ (b - a + 1) * #U := by
  classical
  let S := (U ×ˢ Finset.Icc a b).image fun p ↦ p.fst + p.snd * m
  calc _ ≤ (S : Set ℕ).ncard := Set.ncard_le_ncard (block_subset_image m U a b) S.finite_toSet
    _ = #S := Set.ncard_coe_finset S
    _ ≤ #(U ×ˢ Finset.Icc a b) := Finset.card_image_le
    _ = (b - a + 1) * #U := by rw [Finset.card_product, Nat.card_Icc, mul_comm]; congr 1; omega

private lemma m_strictMono_of_growth {m q : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) (hq : ∀ j, 2 ≤ q j)
    (hgrow : ∀ j, q j * m j ≤ m (j + 1)) : StrictMono m :=
  strictMono_nat_of_lt_succ fun j ↦ by nlinarith only [hm j, hq j, hgrow j]

private lemma sum_m_le_two_mul {m q : ℕ → ℕ} (hq : ∀ j, 2 ≤ q j)
    (hgrow : ∀ j, q j * m j ≤ m (j + 1)) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), m i ≤ 2 * m n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [Finset.sum_range_succ]; have := (Nat.mul_le_mul_right (m n) (hq n)).trans (hgrow n); omega

private lemma ruzsaBlockUnion_realCount_le_aux {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hm : ∀ j, 1 ≤ m j) (hq : ∀ j, 2 ≤ q j) (hgrow : ∀ j, q j * m j ≤ m (j + 1))
    (hU : ∀ j, U j ⊆ Finset.Icc 1 (m j)) {k : ℕ} {x : ℝ}
    (hx_lo : ((q k * m k : ℕ) : ℝ) ≤ x) (hx_hi : x ≤ ((q (k + 1) * m (k + 1) : ℕ) : ℝ)) :
    (ruzsaBlockUnion m q U).realCount x ≤
      (⌊x / (m k : ℝ)⌋₊ - q k + 2) * #(U k) +
        (∑ j ∈ Finset.range k, ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j)) +
        if x ≤ (((q (k + 1) - 1 : ℕ) * m (k + 1) : ℕ) : ℝ) then 0 else #(U (k + 1)) := by
  classical
  have hm_mono := m_strictMono_of_growth hm hq hgrow
  set Bk : Set ℕ := {b | ∃ u ∈ U k, ∃ t ∈ Set.Icc (q k - 1) ⌊x / (m k : ℝ)⌋₊, b = u + t * m k}
  let Bj : ℕ → Set ℕ := fun j ↦
    {b | ∃ u ∈ U j, ∃ t ∈ Set.Icc (q j - 1) ((q (j + 1) * m (j + 1)) / m j), b = u + t * m j}
  set Bnext : Set ℕ := if x ≤ (((q (k + 1) - 1 : ℕ) * m (k + 1) : ℕ) : ℝ) then ∅ else
    {b | ∃ u ∈ U (k + 1), ∃ t ∈ Set.Icc (q (k + 1) - 1) (q (k + 1) - 1), b = u + t * m (k + 1)}
  have hcover : {b : ℕ | b ∈ ruzsaBlockUnion m q U ∧ (b : ℝ) ≤ x} ⊆
      Bk ∪ (⋃ j ∈ (Finset.range k : Set ℕ), Bj j) ∪ Bnext := by
    rintro b ⟨hb, hbx⟩; rw [ruzsaBlockUnion_def, Set.mem_iUnion] at hb
    obtain ⟨j, u, huU, t, ⟨ht_lo, ht_hi⟩, rfl⟩ := hb
    have hu1 := (Finset.mem_Icc.mp (hU j huU)).1
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hjk)
        ⟨u, huU, t, ⟨ht_lo, ht_hi⟩, rfl⟩))
    · refine Or.inl (Or.inl ⟨u, huU, t, ⟨ht_lo, Nat.le_floor ?_⟩, rfl⟩)
      rw [le_div_iff₀ (by cast_linarith only [hm j])]
      cast_linarith only [hbx]
    · by_cases hjk1 : j = k + 1
      · subst hjk1
        have ht_eq : t = q (k + 1) - 1 := by
          by_contra hne
          have hbig : q (k + 1) * m (k + 1) < u + t * m (k + 1) := by
            have := Nat.mul_le_mul_right (m (k + 1)) (by omega : q (k + 1) ≤ t); omega
          cast_linarith only [hx_hi, hbx, hbig]
        have hnot : ¬ x ≤ (((q (k + 1) - 1 : ℕ) * m (k + 1) : ℕ) : ℝ) := fun hle ↦ by
          have hbig : (q (k + 1) - 1) * m (k + 1) < u + t * m (k + 1) := by rw [ht_eq]; omega
          cast_linarith only [hle, hbx, hbig]
        right; simp only [Bnext, hnot, ↓reduceIte]; exact ⟨u, huU, t, ⟨ht_eq.ge, ht_eq.le⟩, rfl⟩
      · exfalso
        have hm_ge := (hgrow (k + 1)).trans (hm_mono.monotone (by omega : k + 2 ≤ j))
        have ht1 : 1 ≤ t := by have := hq j; omega
        have hbig : q (k + 1) * m (k + 1) < u + t * m j := by nlinarith only [hm_ge, ht1, hu1]
        cast_linarith only [hx_hi, hbx, hbig]
  have hfin_block : ∀ (m₀ : ℕ) (U₀ : Finset ℕ) (a b : ℕ),
      ({y : ℕ | ∃ u ∈ U₀, ∃ t ∈ Set.Icc a b, y = u + t * m₀} : Set ℕ).Finite := fun m₀ U₀ a b ↦
    ((U₀ ×ˢ Finset.Icc a b).image fun p ↦ p.fst + p.snd * m₀).finite_toSet.subset
      (block_subset_image m₀ U₀ a b)
  have hfin_Bnext : Bnext.Finite := by
    dsimp only [Bnext]; split_ifs
    · exact Set.finite_empty
    · exact hfin_block _ _ _ _
  have hncard_union : (ruzsaBlockUnion m q U).realCount x ≤
      Bk.ncard + (⋃ j ∈ (Finset.range k : Set ℕ), Bj j).ncard + Bnext.ncard := by
    rw [realCount_def]
    have hfin_U : (⋃ j ∈ (Finset.range k : Set ℕ), Bj j).Finite :=
      (Finset.range k).finite_toSet.biUnion fun _ _ ↦ hfin_block _ _ _ _
    exact (Set.ncard_le_ncard hcover (((hfin_block _ _ _ _).union hfin_U).union hfin_Bnext)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have hBk_le : Bk.ncard ≤ (⌊x / (m k : ℝ)⌋₊ - q k + 2) * #(U k) := by
    have hfl_ge : q k ≤ ⌊x / (m k : ℝ)⌋₊ := Nat.le_floor <|
      (le_div_iff₀ (by cast_linarith only [hm k])).mpr (by cast_linarith only [hx_lo])
    have hcard := block_card_le (m k) (U k) (q k - 1) ⌊x / (m k : ℝ)⌋₊ (by omega)
    have := hq k
    rwa [show ⌊x / (m k : ℝ)⌋₊ - (q k - 1) + 1 = ⌊x / (m k : ℝ)⌋₊ - q k + 2 by omega] at hcard
  have hBj_sum : (⋃ j ∈ (Finset.range k : Set ℕ), Bj j).ncard ≤
      ∑ j ∈ Finset.range k, ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j) := by
    have hsub_ind : ∀ n : ℕ, (⋃ j ∈ (Finset.range n : Set ℕ), Bj j).ncard ≤
        ∑ j ∈ Finset.range n, (Bj j).ncard := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.range_add_one, Finset.coe_insert, Set.biUnion_insert,
          Set.union_comm]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right ih _)
    refine (hsub_ind k).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hdiv_ge : q j ≤ (q (j + 1) * m (j + 1)) / m j :=
      (Nat.le_div_iff_mul_le (hm j)).mpr (by nlinarith only [hgrow j, hq (j + 1)])
    have hcard := block_card_le (m j) (U j) (q j - 1) ((q (j + 1) * m (j + 1)) / m j) (by omega)
    have := hq j; rwa [show (q (j + 1) * m (j + 1)) / m j - (q j - 1) + 1 =
      (q (j + 1) * m (j + 1)) / m j - q j + 2 by omega] at hcard
  have hBnext_le : Bnext.ncard ≤
      if x ≤ (((q (k + 1) - 1 : ℕ) * m (k + 1) : ℕ) : ℝ) then 0 else #(U (k + 1)) := by
    dsimp only [Bnext]; split_ifs
    · simp
    · simpa using block_card_le (m (k + 1)) (U (k + 1)) (q (k + 1) - 1) (q (k + 1) - 1) le_rfl
  omega

/-- Prefix counting upper bound for `Set.ruzsaBlockUnion` on
`[q k * m k, (q (k + 1) - 1) * m (k + 1)]`. -/
theorem ruzsaBlockUnion_realCount_le {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hm : ∀ j, 1 ≤ m j) (hq : ∀ j, 2 ≤ q j) (hgrow : ∀ j, q j * m j ≤ m (j + 1))
    (hU : ∀ j, U j ⊆ Finset.Icc 1 (m j)) {k : ℕ} {x : ℝ}
    (hx_lo : ((q k * m k : ℕ) : ℝ) ≤ x)
    (hx_hi : x ≤ (((q (k + 1) - 1 : ℕ) * m (k + 1) : ℕ) : ℝ)) :
    (ruzsaBlockUnion m q U).realCount x ≤
      (⌊x / (m k : ℝ)⌋₊ - q k + 2) * #(U k) +
        ∑ j ∈ Finset.range k, ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j) := by
  have hx_hi' : x ≤ ((q (k + 1) * m (k + 1) : ℕ) : ℝ) := by
    cast_linarith only [hx_hi, Nat.mul_le_mul_right (m (k + 1)) (Nat.sub_le (q (k + 1)) 1)]
  simpa only [hx_hi, ↓reduceIte, add_zero] using
    ruzsaBlockUnion_realCount_le_aux hm hq hgrow hU hx_lo hx_hi'

private lemma ruzsaBlockUnion_tail_sum_le {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hm : ∀ j, 1 ≤ m j) (hq : ∀ j, 2 ≤ q j) (hgrow : ∀ j, q j * m j ≤ m (j + 1))
    (hU : ∀ j, U j ⊆ Finset.Icc 1 (m j)) (k : ℕ) :
    ∑ j ∈ Finset.range (k - 1), ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j) ≤ 6 * m k := by
  have hm_mono := m_strictMono_of_growth hm hq hgrow
  have hterm : ∀ j ∈ Finset.range (k - 1),
      ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j) ≤ 3 * m (j + 2) := fun j _ ↦ by
    have hU_le : #(U j) ≤ m j := (Finset.card_le_card (hU j)).trans (by rw [Nat.card_Icc]; omega)
    have hdiv_mul : ((q (j + 1) * m (j + 1)) / m j) * m j ≤ m (j + 2) :=
      (Nat.div_mul_le_self _ _).trans (hgrow (j + 1))
    have hmj_le : m j ≤ m (j + 2) := hm_mono.monotone (by omega)
    calc ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j)
        ≤ ((q (j + 1) * m (j + 1)) / m j + 2) * m j :=
          Nat.mul_le_mul (Nat.add_le_add_right (Nat.sub_le _ _) 2) hU_le
      _ = ((q (j + 1) * m (j + 1)) / m j) * m j + 2 * m j := by ring
      _ ≤ 3 * m (j + 2) := by omega
  calc ∑ j ∈ Finset.range (k - 1), ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j)
      ≤ ∑ j ∈ Finset.range (k - 1), 3 * m (j + 2) := Finset.sum_le_sum hterm
    _ = 3 * ∑ j ∈ Finset.range (k - 1), m (j + 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * ∑ i ∈ Finset.range (k + 1), m i := Nat.mul_le_mul_left 3 <| by
        have hinj : Set.InjOn (fun x : ℕ ↦ x + 2) (Finset.range (k - 1) : Set ℕ) :=
          fun _ _ _ _ h ↦ by dsimp only at h; omega
        rw [← Finset.sum_image (f := m) hinj]
        exact Finset.sum_le_sum_of_subset fun i hi ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi; rw [Finset.mem_range] at hj ⊢; omega
    _ ≤ 6 * m k := by linarith [sum_m_le_two_mul hq hgrow k]

private lemma ruzsaBlockUnion_realCount_real_bound {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hm : ∀ j, 1 ≤ m j) (hq : ∀ j, 2 ≤ q j) (hgrow : ∀ j, q j * m j ≤ m (j + 1))
    (hU : ∀ j, U j ⊆ Finset.Icc 1 (m j)) {k : ℕ} (hk1 : 1 ≤ k) {x : ℝ}
    (hx_lo : ((q k * m k : ℕ) : ℝ) ≤ x) (hx_hi : x ≤ ((q (k + 1) * m (k + 1) : ℕ) : ℝ)) :
    ((ruzsaBlockUnion m q U).realCount x : ℝ) ≤
      (x / (m k : ℝ)) * (#(U k) : ℝ) + 2 * (#(U k) : ℝ) +
      (q k : ℝ) * (m k : ℝ) *
        ((#(U (k - 1)) : ℝ) / (m (k - 1) : ℝ) - (#(U k) : ℝ) / (m k : ℝ)) +
      6 * (m k : ℝ) +
      (if x ≤ (((q (k + 1) - 1 : ℕ) * m (k + 1) : ℕ) : ℝ) then 0 else (#(U (k + 1)) : ℝ)) := by
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := by cast_linarith only [hm k]
  have hmkm1_pos : (0 : ℝ) < (m (k - 1) : ℝ) := by cast_linarith only [hm (k - 1)]
  have hBx := ruzsaBlockUnion_realCount_le_aux hm hq hgrow hU hx_lo hx_hi
  have hsum_split : ∑ j ∈ Finset.range k, ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j) =
      (∑ j ∈ Finset.range (k - 1), ((q (j + 1) * m (j + 1)) / m j - q j + 2) * #(U j)) +
        ((q k * m k) / m (k - 1) - q (k - 1) + 2) * #(U (k - 1)) := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]; rw [Finset.sum_range_succ, Nat.sub_add_cancel hk1]
  have htail := ruzsaBlockUnion_tail_sum_le hm hq hgrow hU k
  have hkm1_r : ((((q k * m k) / m (k - 1) - q (k - 1) + 2) * #(U (k - 1)) : ℕ) : ℝ) ≤
      ((q k : ℝ) * (m k : ℝ) / (m (k - 1) : ℝ)) * (#(U (k - 1)) : ℝ) := by
    have hdiv_ge : q (k - 1) ≤ (q k * m k) / m (k - 1) :=
      (Nat.le_div_iff_mul_le (hm (k - 1))).mpr (by
        have h1 : q (k - 1) * m (k - 1) ≤ m k := by
          have := hgrow (k - 1); rwa [Nat.sub_add_cancel hk1] at this
        nlinarith only [h1, hq k])
    have hqkm1 := hq (k - 1)
    have hle_sub : (q k * m k) / m (k - 1) - q (k - 1) + 2 ≤ (q k * m k) / m (k - 1) := by omega
    have hdiv_le : (((q k * m k) / m (k - 1) : ℕ) : ℝ) ≤
        (q k : ℝ) * (m k : ℝ) / (m (k - 1) : ℝ) :=
      (le_div_iff₀ hmkm1_pos).mpr
        (by cast_linarith only [Nat.div_mul_le_self (q k * m k) (m (k - 1))])
    cast_nlinarith only [hle_sub, hdiv_le]
  have hblk_k_r : (((⌊x / (m k : ℝ)⌋₊ - q k + 2) * #(U k) : ℕ) : ℝ) ≤
      (x / (m k : ℝ) - (q k : ℝ) + 2) * (#(U k) : ℝ) := by
    have hfl_ge : q k ≤ ⌊x / (m k : ℝ)⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hmk_pos).mpr (by cast_linarith only [hx_lo]))
    have hsub : (⌊x / (m k : ℝ)⌋₊ - q k) + q k = ⌊x / (m k : ℝ)⌋₊ := Nat.sub_add_cancel hfl_ge
    have hfl_le : (⌊x / (m k : ℝ)⌋₊ : ℝ) ≤ x / (m k : ℝ) :=
      Nat.floor_le (div_nonneg ((Nat.cast_nonneg _).trans hx_lo) hmk_pos.le)
    cast_nlinarith only [hsub, hfl_le]
  rw [hsum_split] at hBx
  have halg : (x / (m k : ℝ) - (q k : ℝ) + 2) * (#(U k) : ℝ) +
      ((q k : ℝ) * (m k : ℝ) / (m (k - 1) : ℝ)) * (#(U (k - 1)) : ℝ) =
      (x / (m k : ℝ)) * (#(U k) : ℝ) + 2 * (#(U k) : ℝ) +
      (q k : ℝ) * (m k : ℝ) *
        ((#(U (k - 1)) : ℝ) / (m (k - 1) : ℝ) - (#(U k) : ℝ) / (m k : ℝ)) := by field_simp; ring
  cast_linarith only [hBx, htail, hkm1_r, hblk_k_r, halg]

private lemma ruzsaBlockUnion_pointwise_bound {A : Set ℕ} {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hm : ∀ j, 1 ≤ m j) (hq : ∀ j, 2 ≤ q j) (hgrow : ∀ j, q j * m j ≤ m (j + 1))
    (hU : ∀ j, U j ⊆ Finset.Icc 1 (m j)) {k : ℕ} (hk1 : 1 ≤ k)
    (hAk : 1 ≤ A.natCount (m k)) (hAkm1 : 1 ≤ A.natCount (m (k - 1)))
    (hAkp1 : 1 ≤ A.natCount (m (k + 1))) {x : ℝ}
    (hx_lo : ((q k * m k : ℕ) : ℝ) ≤ x) (hx_hi : x ≤ ((q (k + 1) * m (k + 1) : ℕ) : ℝ)) :
    let α : ℕ → ℝ := fun j ↦ (A.natCount (m j) * #(U j) : ℝ) / (m j : ℝ)
    (A.realCount x * (ruzsaBlockUnion m q U).realCount x : ℝ) / x ≤
      ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k +
      2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k * ((1 : ℝ) / (q k : ℝ)) +
      max 0 (((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k - 1)) : ℝ)) * α (k - 1) -
        ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k) +
      6 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) *
        ((A.natCount (m k) : ℝ) / (q k : ℝ)) +
      2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k + 1)) : ℝ)) * α (k + 1) *
        ((1 : ℝ) / (q (k + 1) : ℝ)) := by
  dsimp only; let α : ℕ → ℝ := fun j ↦ (A.natCount (m j) * #(U j) : ℝ) / (m j : ℝ)
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := by cast_linarith only [hm k]
  have hmkm1_pos : (0 : ℝ) < (m (k - 1) : ℝ) := by cast_linarith only [hm (k - 1)]
  have hmkp1_pos : (0 : ℝ) < (m (k + 1) : ℝ) := by cast_linarith only [hm (k + 1)]
  have hqk_pos : (0 : ℝ) < (q k : ℝ) := by cast_linarith only [hq k]
  have hqkp1_pos : (0 : ℝ) < (q (k + 1) : ℝ) := by cast_linarith only [hq (k + 1)]
  have hAk_pos : (0 : ℝ) < (A.natCount (m k) : ℝ) := by cast_linarith only [hAk]
  have hAkm1_pos : (0 : ℝ) < (A.natCount (m (k - 1)) : ℝ) := by cast_linarith only [hAkm1]
  have hAkp1_pos : (0 : ℝ) < (A.natCount (m (k + 1)) : ℝ) := by cast_linarith only [hAkp1]
  have hx_pos : 0 < x := lt_of_lt_of_le (by push_cast; positivity) hx_lo
  have hAx_le : (A.realCount x : ℝ) ≤ (A.natCount (m (k + 2)) : ℝ) := by
    rw [← A.realCount_natCast]
    exact Nat.cast_le.mpr (A.realCount_mono (by cast_linarith only [hx_hi, hgrow (k + 1)]))
  have hAx_div : ∀ y : ℝ, 0 ≤ y → (A.realCount x : ℝ) / x * y ≤
      (A.natCount (m (k + 2)) : ℝ) * y / ((q k : ℝ) * (m k : ℝ)) := fun y hy ↦ by
    rw [show (A.realCount x : ℝ) / x * y = (A.realCount x : ℝ) * y / x by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hAx_le hy)
      (by positivity) (by cast_linarith only [hx_lo])
  have hBx := ruzsaBlockUnion_realCount_real_bound hm hq hgrow hU hk1 hx_lo hx_hi
  have hT1 : (A.realCount x : ℝ) / x * ((x / (m k : ℝ)) * (#(U k) : ℝ)) ≤
      ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k := by
    rw [show (A.realCount x : ℝ) / x * ((x / (m k : ℝ)) * (#(U k) : ℝ)) =
        (A.realCount x : ℝ) * (#(U k) : ℝ) / (m k : ℝ) by field_simp,
      show ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k =
        (A.natCount (m (k + 2)) : ℝ) * (#(U k) : ℝ) / (m k : ℝ) by dsimp only [α]; field_simp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAx_le (Nat.cast_nonneg _)) hmk_pos.le
  have hT2 : (A.realCount x : ℝ) / x * (2 * (#(U k) : ℝ)) ≤
      2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k * ((1 : ℝ) / (q k : ℝ)) :=
    (hAx_div _ (by positivity)).trans_eq (by dsimp only [α]; field_simp)
  have hT3 : (A.realCount x : ℝ) / x * ((q k : ℝ) * (m k : ℝ) *
      ((#(U (k - 1)) : ℝ) / (m (k - 1) : ℝ) - (#(U k) : ℝ) / (m k : ℝ))) ≤
      max 0 (((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k - 1)) : ℝ)) * α (k - 1) -
        ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k) := by
    set diff := (#(U (k - 1)) : ℝ) / (m (k - 1) : ℝ) - (#(U k) : ℝ) / (m k : ℝ)
    by_cases hdiff : diff ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiff)).trans (le_max_left _ _)
    · push Not at hdiff
      refine (hAx_div _ (by positivity)).trans <| (le_of_eq ?_).trans (le_max_right _ _)
      dsimp only [diff, α]; field_simp
  have hT4 : (A.realCount x : ℝ) / x * (6 * (m k : ℝ)) ≤
      6 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) *
        ((A.natCount (m k) : ℝ) / (q k : ℝ)) :=
    (hAx_div _ (by positivity)).trans_eq (by field_simp)
  have hT5 : (A.realCount x : ℝ) / x *
      (if x ≤ (((q (k + 1) - 1 : ℕ) * m (k + 1) : ℕ) : ℝ) then 0 else (#(U (k + 1)) : ℝ)) ≤
      2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k + 1)) : ℝ)) * α (k + 1) *
        ((1 : ℝ) / (q (k + 1) : ℝ)) := by
    split_ifs with h
    · rw [mul_zero]; dsimp only [α]; positivity
    · push Not at h
      have hx_half : ((q (k + 1) : ℝ) * (m (k + 1) : ℝ)) / 2 ≤ x := by
        have hq2 := hq (k + 1)
        have hsub : (q (k + 1) - 1) + 1 = q (k + 1) := by omega
        cast_nlinarith only [h, hq2, hsub]
      rw [show (A.realCount x : ℝ) / x * (#(U (k + 1)) : ℝ) =
          (A.realCount x : ℝ) * (#(U (k + 1)) : ℝ) / x by ring,
        show 2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k + 1)) : ℝ)) * α (k + 1) *
          ((1 : ℝ) / (q (k + 1) : ℝ)) = (A.natCount (m (k + 2)) : ℝ) * (#(U (k + 1)) : ℝ) /
            (((q (k + 1) : ℝ) * (m (k + 1) : ℝ)) / 2) by dsimp only [α]; field_simp]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hAx_le (Nat.cast_nonneg _))
        (by positivity) hx_half
  have hmul := mul_le_mul_of_nonneg_left hBx (by positivity : 0 ≤ (A.realCount x : ℝ) / x)
  rw [show (A.realCount x * (ruzsaBlockUnion m q U).realCount x : ℝ) / x =
      (A.realCount x : ℝ) / x * ((ruzsaBlockUnion m q U).realCount x : ℝ) by ring]
  rw [mul_add, mul_add, mul_add, mul_add] at hmul; linarith

/-- **Ruzsa's block-union exact complement theorem.**
Under modular covering, exponential block growth `q j * m j ≤ m (j + 1)`, `q k → ∞`,
`A.natCount (m k) / q k → 0`, `A.natCount (m (k + 1)) / A.natCount (m k) → 1`, and
`A.natCount (m k) * #(U k) / m k → 1`, the block-union set `ruzsaBlockUnion m q U` is an exact
additive complement of `A`. -/
theorem isExactAdditiveComplement_ruzsaBlockUnion {A : Set ℕ} {m q : ℕ → ℕ} {U : ℕ → Finset ℕ}
    (hA : A.Infinite) (hm : ∀ j, 1 ≤ m j) (hq : ∀ j, 2 ≤ q j)
    (hgrow : ∀ j, q j * m j ≤ m (j + 1)) (hU : ∀ j, U j ⊆ Finset.Icc 1 (m j))
    (hcov : ∀ k (r : ZMod (m k)), ∃ a ∈ A ∩ Set.Iic (m k), ∃ u ∈ U k,
      ((a + u : ℕ) : ZMod (m k)) = r)
    (hq_top : Filter.Tendsto q Filter.atTop Filter.atTop)
    (hAq : Filter.Tendsto (fun k ↦ (A.natCount (m k) : ℝ) / (q k : ℝ)) Filter.atTop (nhds 0))
    (hA_ratio : Filter.Tendsto
      (fun k ↦ (A.natCount (m (k + 1)) : ℝ) / (A.natCount (m k) : ℝ)) Filter.atTop (nhds 1))
    (hU_asymp : Filter.Tendsto
      (fun k ↦ (A.natCount (m k) * #(U k) : ℝ) / (m k : ℝ)) Filter.atTop (nhds 1)) :
    A.IsExactAdditiveComplement (ruzsaBlockUnion m q U) := by
  classical
  have hm_mono := m_strictMono_of_growth hm hq hgrow
  have hm_top := hm_mono.tendsto_atTop
  have hqm_unb : ∀ N : ℕ, ∃ k, N < q k * m k := fun N ↦ by
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hm_top (Filter.Ici_mem_atTop (N + 1)))
    have hmk : N + 1 ≤ m k := hk k le_rfl; exact ⟨k, by nlinarith only [hmk, hq k]⟩
  have hAB := isAdditiveComplement_ruzsaBlockUnion hm
    (fun k ↦ by have := hq k; omega) hqm_unb hU hcov
  refine ⟨hAB, tendsto_order.mpr ⟨fun c hc ↦
    eventually_lt_realCount_mul_div_of_isAdditiveComplement hAB hc, fun c hc ↦ ?_⟩⟩
  let α : ℕ → ℝ := fun k ↦ (A.natCount (m k) * #(U k) : ℝ) / (m k : ℝ)
  have hcnt_top := (tendsto_natCount_atTop_iff_infinite.mpr hA).comp hm_top
  have hstep : ∀ d : ℕ,
      Filter.Tendsto (fun k ↦ (A.natCount (m (k + d)) : ℝ) / (A.natCount (m k) : ℝ))
        Filter.atTop (nhds 1) →
      Filter.Tendsto (fun k ↦ (A.natCount (m (k + (d + 1))) : ℝ) / (A.natCount (m k) : ℝ))
        Filter.atTop (nhds 1) := fun d hd ↦ by
    have hprod := (hd.comp (Filter.tendsto_add_atTop_nat 1)).mul hA_ratio
    rw [mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [hcnt_top (Filter.Ici_mem_atTop 1)] with k hk
    have h1 : 1 ≤ A.natCount (m (k + 1)) :=
      le_trans hk (A.natCount_mono (hm_mono.monotone (Nat.le_succ k)))
    have hne : (A.natCount (m (k + 1)) : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_def]; rw [show k + 1 + d = k + (d + 1) by omega]; field_simp
  have hρ2 := hstep 1 hA_ratio; have hρ3 := hstep 2 hρ2
  have hinv_q : Filter.Tendsto (fun k ↦ (1 : ℝ) / (q k : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hq_top)
  let F : ℕ → ℝ := fun k ↦
    ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k +
    2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k * ((1 : ℝ) / (q k : ℝ)) +
    max 0 (((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k - 1)) : ℝ)) * α (k - 1) -
      ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k) +
    6 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) *
      ((A.natCount (m k) : ℝ) / (q k : ℝ)) +
    2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k + 1)) : ℝ)) * α (k + 1) *
      ((1 : ℝ) / (q (k + 1) : ℝ))
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k ↦ ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k)
        Filter.atTop (nhds 1) := by simpa using hρ2.mul hU_asymp
    have h3l : Filter.Tendsto
        (fun k ↦ ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m (k - 1)) : ℝ)) * α (k - 1))
        Filter.atTop (nhds 1) := by
      have hshift := (hρ3.mul hU_asymp).comp (Filter.tendsto_sub_atTop_nat 1)
      rw [mul_one] at hshift; refine hshift.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      dsimp only [Function.comp_def]; rw [show k - 1 + 3 = k + 2 by omega]
    have h2 : Filter.Tendsto (fun k ↦ 2 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) *
        α k * ((1 : ℝ) / (q k : ℝ))) Filter.atTop (nhds 0) := by
      simpa [mul_assoc] using (h1.const_mul 2).mul hinv_q
    have h3 : Filter.Tendsto (fun k ↦ max (0 : ℝ) (((A.natCount (m (k + 2)) : ℝ) /
        (A.natCount (m (k - 1)) : ℝ)) * α (k - 1) -
        ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) * α k))
        Filter.atTop (nhds 0) := by simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (h3l.sub h1)
    have h4 : Filter.Tendsto (fun k ↦ 6 * ((A.natCount (m (k + 2)) : ℝ) / (A.natCount (m k) : ℝ)) *
        ((A.natCount (m k) : ℝ) / (q k : ℝ))) Filter.atTop (nhds 0) := by
      simpa [mul_assoc] using (hρ2.const_mul 6).mul hAq
    have h5 : Filter.Tendsto (fun k ↦ 2 * ((A.natCount (m (k + 2)) : ℝ) /
        (A.natCount (m (k + 1)) : ℝ)) * α (k + 1) * ((1 : ℝ) / (q (k + 1) : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, α, mul_assoc] using
        (((hA_ratio.const_mul 2).mul hU_asymp).mul hinv_q).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [F] using (((h1.add h2).add h3).add h4).add h5
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hF_lim).2 c hc)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hcnt_top (Filter.Ici_mem_atTop 1))
  set K₀ := max (max K₁ (K₂ + 1)) 1
  refine Filter.eventually_atTop.mpr ⟨((q K₀ * m K₀ : ℕ) : ℝ), fun x hx ↦ ?_⟩
  have hex : ∃ j : ℕ, x < ((q j * m j : ℕ) : ℝ) := by
    obtain ⟨j, hj⟩ := hqm_unb ⌊x⌋₊
    exact ⟨j, by cast_linarith only [Nat.lt_floor_add_one x, hj]⟩
  set k₁ := Nat.find hex; have hk₁_gt : x < ((q k₁ * m k₁ : ℕ) : ℝ) := Nat.find_spec hex
  have hqm_mono : StrictMono (fun j ↦ q j * m j) :=
    strictMono_nat_of_lt_succ fun j ↦ by nlinarith only [hm (j + 1), hq (j + 1), hgrow j]
  have hk₁_ge : K₀ < k₁ := by
    by_contra hle
    have hle_qm := hqm_mono.monotone (Nat.not_lt.mp hle)
    cast_linarith only [hx, hk₁_gt, hle_qm]
  set k := k₁ - 1; have hk_succ : k + 1 = k₁ := Nat.sub_add_cancel (by omega)
  have hx_lo : ((q k * m k : ℕ) : ℝ) ≤ x := by
    by_contra hlt; exact Nat.find_min hex (by omega : k < k₁) (lt_of_not_ge hlt)
  exact (ruzsaBlockUnion_pointwise_bound hm hq hgrow hU (by omega : 1 ≤ k) (hK₂ k (by omega))
    (hK₂ (k - 1) (by omega)) (hK₂ (k + 1) (by omega)) hx_lo (hk_succ ▸ hk₁_gt).le).trans_lt
    (hK₁ k (by omega))

/-- **Ruzsa's existence theorem for super-lacunary sets.**
Every infinite set `A ⊆ ℕ` of positive integers whose strictly increasing enumeration
`a n = Nat.nth (· ∈ A) n` satisfies `a (n + 1) / ((n + 1) * a n) → +∞` admits an exact additive
complement `B ⊆ ℕ` consisting solely of positive integers. -/
theorem exists_isExactAdditiveComplement_of_superLacunary {A : Set ℕ}
    (hA_pos : ∀ a ∈ A, 1 ≤ a) (hA : A.Infinite)
    (hlac : Filter.Tendsto
      (fun n : ℕ ↦ (Nat.nth (· ∈ A) (n + 1) : ℝ) / ((n + 1 : ℝ) * Nat.nth (· ∈ A) n))
      Filter.atTop Filter.atTop) :
    ∃ B : Set ℕ, (∀ b ∈ B, 1 ≤ b) ∧ A.IsExactAdditiveComplement B := by
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  have ha_mem : ∀ n, a n ∈ A := fun n ↦ Nat.nth_mem_of_infinite hA n
  have ha_pos : ∀ n, 1 ≤ a n := fun n ↦ hA_pos (a n) (ha_mem n)
  have ha_mono : StrictMono a := Nat.nth_strictMono hA
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hlac (Filter.Ici_mem_atTop 6))
  let m : ℕ → ℕ := fun k ↦ a (k₀ + k); let q : ℕ → ℕ := fun k ↦ m (k + 1) / (2 * m k)
  have hm_pos : ∀ k, 1 ≤ m k := fun k ↦ ha_pos (k₀ + k)
  have hgap6 : ∀ k, 6 * (k₀ + k + 1) * m k ≤ m (k + 1) := fun k ↦ by
    have h := (le_div_iff₀ (mul_pos (by positivity) (by cast_linarith only [hm_pos k]))).mp
      (hk₀ (k₀ + k) (Nat.le_add_right k₀ k))
    dsimp only [m] at h ⊢; rw [show k₀ + (k + 1) = k₀ + k + 1 by omega]; cast_linarith only [h]
  have hq_ge : ∀ k, 3 * (k₀ + k + 1) ≤ q k := fun k ↦
    (Nat.le_div_iff_mul_le (by have := hm_pos k; omega)).mpr (by linarith [hgap6 k])
  have hq2 : ∀ k, 2 ≤ q k := fun k ↦ by have := hq_ge k; omega
  have hgrow : ∀ k, q k * m k ≤ m (k + 1) := fun k ↦ by
    have hdiv : q k * (2 * m k) ≤ m (k + 1) := Nat.div_mul_le_self (m (k + 1)) (2 * m k)
    nlinarith only [hdiv]
  choose U hU_sub hU_card hU_cov using fun k ↦
    exists_finset_Icc_modCover (hm_pos k) ⟨m k, ha_mem (k₀ + k), Set.mem_Iic.mpr le_rfl⟩
  refine ⟨ruzsaBlockUnion m q U, fun b hb ↦ pos_of_mem_ruzsaBlockUnion hU_sub hb, ?_⟩
  have hAm : ∀ k, A.natCount (m k) = k₀ + k + 1 := fun k ↦ natCount_nth_of_infinite hA (k₀ + k)
  have hq_top : Filter.Tendsto q Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by have := hq_ge k; omega⟩
  have hAq : Filter.Tendsto (fun k ↦ (A.natCount (m k) : ℝ) / (q k : ℝ)) Filter.atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun _ ↦ hc.trans_le (by positivity),
      fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlac (Filter.Ici_mem_atTop (4 / ε)))
    refine Filter.eventually_atTop.mpr ⟨N₁, fun k hk ↦ ?_⟩
    have hgap : (4 / ε) * ((((k₀ + k : ℕ) : ℝ) + 1) * (m k : ℝ)) ≤ (m (k + 1) : ℝ) := by
      have h := (le_div_iff₀ (by have := hm_pos k; positivity)).mp (hN₁ (k₀ + k) (by omega))
      dsimp only [m]; rw [show k₀ + (k + 1) = k₀ + k + 1 by omega]; exact h
    have hq_low : (m (k + 1) : ℝ) / (2 * (m k : ℝ)) - 1 < (q k : ℝ) := by
      have hnat := Nat.lt_mul_div_succ (m (k + 1)) (by have := hm_pos k; omega : 0 < 2 * m k)
      have hlt := (div_lt_iff₀ (by have := hm_pos k; positivity : 0 < 2 * (m k : ℝ))).mpr
        (by cast_linarith only [hnat] : (m (k + 1) : ℝ) < ((q k : ℝ) + 1) * (2 * (m k : ℝ)))
      linarith only [hlt]
    have hq_ge_eps : (2 / ε) * (((k₀ + k : ℕ) : ℝ) + 1) - 1 < (q k : ℝ) := by
      have hdiv : (2 / ε) * (((k₀ + k : ℕ) : ℝ) + 1) ≤ (m (k + 1) : ℝ) / (2 * (m k : ℝ)) :=
        (le_div_iff₀ (by have := hm_pos k; positivity)).mpr (by
          linarith only [hgap, show (2 / ε) * (((k₀ + k : ℕ) : ℝ) + 1) * (2 * (m k : ℝ)) =
            (4 / ε) * ((((k₀ + k : ℕ) : ℝ) + 1) * (m k : ℝ)) by ring])
      linarith only [hdiv, hq_low]
    rw [hAm k, div_lt_iff₀ (by cast_linarith only [hq2 k])]
    by_cases hε1 : 1 ≤ ε
    · cast_nlinarith only [hq_ge k, hε1]
    · have h := mul_lt_mul_of_pos_left hq_ge_eps hε
      rw [show ε * (2 / ε * (((k₀ + k : ℕ) : ℝ) + 1) - 1) =
        2 * ((k₀ : ℝ) + (k : ℝ) + 1) - ε by push_cast; field_simp] at h
      cast_linarith only [h, hε1]
  have hA_ratio : Filter.Tendsto
      (fun k ↦ (A.natCount (m (k + 1)) : ℝ) / (A.natCount (m k) : ℝ)) Filter.atTop (nhds 1) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun k ↦ hc.trans_le
      (by rw [hAm (k + 1), hAm k, le_div_iff₀ (by positivity)]; cast_linarith only [hc]),
      fun c hc ↦ Filter.eventually_atTop.mpr ⟨⌈1 / (c - 1)⌉₊ + 1, fun k hk ↦ ?_⟩⟩
    rw [hAm (k + 1), hAm k, div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (sub_pos.mpr hc)).mp
      (by cast_linarith only [hk, Nat.le_ceil (1 / (c - 1))] :
        1 / (c - 1) < ((k₀ + k + 1 : ℕ) : ℝ))
    cast_linarith only [hmul]
  have hU_asymp : Filter.Tendsto
      (fun k ↦ (A.natCount (m k) * #(U k) : ℝ) / (m k : ℝ)) Filter.atTop (nhds 1) := by
    refine ((tendsto_natCount_mul_modCoverNum_div_of_superLacunary hA_pos hA hlac).comp
      (ha_mono.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat k₀))).congr fun k ↦ ?_
    simp only [Function.comp_def, m, hU_card k, add_comm k₀ k]
  exact isExactAdditiveComplement_ruzsaBlockUnion hA hm_pos hq2 hgrow hU_sub hU_cov
    hq_top hAq hA_ratio hU_asymp

end RuzsaBlockUnion

end Set
