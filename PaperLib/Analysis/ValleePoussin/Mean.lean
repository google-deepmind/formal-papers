module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Positivity

/-!
# Generalized de la Vallée-Poussin Means and Strong Summability Spaces

Generalized de la Vallée-Poussin weights (`IsValleePoussinWeight`, 0-based with `lam 0 = 1`),
index blocks (`vpBlock`), `cesaroWeight`, vector/absolute means (`vpMean`, `vpAbsMean`), and
Leindler/Maddox spaces `[V, λ]₀`, `[V, λ]`, `[V, λ]_∞`, `w₀`, `w`, `w_∞`.

## Main declarations
* `IsValleePoussinWeight`, `vpBlock`, `cesaroWeight`, `isValleePoussinWeight_cesaroWeight`.
* `vpMean`, `vpAbsMean`, `norm_vpMean_le_vpAbsMean`, `tendsto_vpAbsMean_of_pointwise`.
* `MemVpZero`, `MemVpConv`, `MemVpBounded`, `MemCesaroZero`, `MemCesaroConv`, `MemCesaroBounded`,
  `tendsto_vpAbsMean_const`, `unique_limit_of_memVpConv`.
* `vpZeroSubmodule`, `vpConvSubmodule`, `vpBoundedSubmodule`, `cesaroSubmodule_witnesses`.
-/

public section
open Filter Finset
open scoped Topology

/-! ### Generalized de la Vallée-Poussin weights and index blocks -/

/-- A generalized de la Vallée-Poussin weight (`lam 0 = 1`, monotone, unit step, → `∞`). -/
structure IsValleePoussinWeight (lam : ℕ → ℝ) : Prop where
  /-- The weight sequence is nondecreasing. -/
  monotone : Monotone lam
  /-- Initial normalization `lam 0 = 1`. -/
  zero_eq_one : lam 0 = 1
  /-- Unit-step growth bound `lam (k + 1) ≤ lam k + 1`. -/
  succ_le : ∀ k : ℕ, lam (k + 1) ≤ lam k + 1
  /-- Divergence to `∞`. -/
  tendsto_atTop : Tendsto lam atTop atTop

/-- Equivalence characterizing `IsValleePoussinWeight` via its four defining laws. -/
theorem isValleePoussinWeight_iff {lam : ℕ → ℝ} :
    IsValleePoussinWeight lam ↔ Monotone lam ∧ lam 0 = 1 ∧
      (∀ k : ℕ, lam (k + 1) ≤ lam k + 1) ∧ Tendsto lam atTop atTop :=
  ⟨fun h ↦ ⟨h.monotone, h.zero_eq_one, h.succ_le, h.tendsto_atTop⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2,
    h3, h4⟩⟩

section VpBlock
variable {lam : ℕ → ℝ} {k j : ℕ}
/-- The `k`-th de la Vallée-Poussin index block `{j ≤ k | k - lam k + 1 ≤ j}`. -/
noncomputable def vpBlock (lam : ℕ → ℝ) (k : ℕ) : Finset ℕ :=
  by classical exact (Finset.range (k + 1)).filter fun j ↦ (k : ℝ) - lam k + 1 ≤ (j : ℝ)

/-- Definitional formula for `vpBlock`. -/
theorem vpBlock_def (lam : ℕ → ℝ) (k : ℕ) : vpBlock lam k = by
    classical exact (Finset.range (k + 1)).filter fun j ↦
      (k : ℝ) - lam k + 1 ≤ (j : ℝ) := by rfl

/-- Membership characterization for `vpBlock`. -/
@[simp, grind =] theorem mem_vpBlock_iff :
    j ∈ vpBlock lam k ↔ j ≤ k ∧ (k : ℝ) - lam k + 1 ≤ (j : ℝ) := by
  classical simp [vpBlock]

/-- Every index in `vpBlock lam k` is at most `k`. -/
theorem le_of_mem_vpBlock (hj : j ∈ vpBlock lam k) : j ≤ k := (mem_vpBlock_iff.1 hj).1

/-- Every index in `vpBlock lam k` satisfies `(k : ℝ) - lam k + 1 ≤ (j : ℝ)`. -/
theorem sub_add_one_le_of_mem_vpBlock (hj : j ∈ vpBlock lam k) :
    (k : ℝ) - lam k + 1 ≤ (j : ℝ) := (mem_vpBlock_iff.1 hj).2

/-- The upper endpoint `k` belongs to `vpBlock lam k` whenever `1 ≤ lam k`. -/
theorem self_mem_vpBlock (h : 1 ≤ lam k) : k ∈ vpBlock lam k :=
  mem_vpBlock_iff.2 ⟨le_rfl, by linarith⟩

/-- The block `vpBlock lam k` is nonempty whenever `1 ≤ lam k`. -/
theorem vpBlock_nonempty (h : 1 ≤ lam k) : (vpBlock lam k).Nonempty := ⟨k, self_mem_vpBlock h⟩

/-- The cardinality of `vpBlock lam k` is at most `lam k` whenever `0 ≤ lam k`. -/
theorem card_vpBlock_le_of_nonneg (h : 0 ≤ lam k) : ((vpBlock lam k).card : ℝ) ≤ lam k := by
  by_cases hne : (vpBlock lam k).Nonempty
  · let m := (vpBlock lam k).min' hne
    have hm_low := sub_add_one_le_of_mem_vpBlock (min'_mem _ hne)
    have hcard : (vpBlock lam k).card ≤ k + 1 - m := by
      simpa [Nat.card_Icc] using card_le_card fun i hi ↦
        mem_Icc.2 ⟨min'_le _ i hi, le_of_mem_vpBlock hi⟩
    have hpos : 0 < (vpBlock lam k).card := card_pos.2 hne
    have haddR : ((vpBlock lam k).card : ℝ) + (m : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast show (vpBlock lam k).card + m ≤ k + 1 by omega
    linarith
  · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]; exact h

/-- When `0 ≤ lam k ≤ k + 1`, `vpBlock lam k` has exact cardinality `Nat.floor (lam k)`. -/
theorem card_vpBlock_eq_floor (h0 : 0 ≤ lam k) (h1 : lam k ≤ (k : ℝ) + 1) :
    (vpBlock lam k).card = Nat.floor (lam k) := by
  have hfl : Nat.floor (lam k) ≤ k + 1 := Nat.floor_le_of_le (by exact_mod_cast h1)
  have heq : vpBlock lam k = Finset.Ico (k + 1 - Nat.floor (lam k)) (k + 1) := by
    ext i; rw [mem_vpBlock_iff, mem_Ico, Nat.lt_succ_iff, and_comm (b := i ≤ k)]
    refine and_congr_right fun hik ↦ ?_
    have hsub : k + 1 - Nat.floor (lam k) ≤ i ↔ k + 1 - i ≤ Nat.floor (lam k) := by omega
    rw [hsub, Nat.le_floor_iff h0, Nat.cast_sub (Nat.le_succ_of_le hik), Nat.cast_succ]
    constructor <;> intro h <;> linarith
  rw [heq, Nat.card_Ico]; omega
end VpBlock

namespace IsValleePoussinWeight
variable {lam : ℕ → ℝ}
/-- Every generalized de la Vallée-Poussin weight satisfies `1 ≤ lam k`. -/
theorem one_le (h : IsValleePoussinWeight lam) (k : ℕ) : 1 ≤ lam k :=
  h.zero_eq_one ▸ h.monotone (Nat.zero_le k)

/-- Every generalized de la Vallée-Poussin weight is strictly positive. -/
theorem pos (h : IsValleePoussinWeight lam) (k : ℕ) : 0 < lam k :=
  lt_of_lt_of_le zero_lt_one (h.one_le k)

/-- Every generalized de la Vallée-Poussin weight is nonnegative. -/
theorem nonneg (h : IsValleePoussinWeight lam) (k : ℕ) : 0 ≤ lam k := (h.pos k).le

/-- Every generalized de la Vallée-Poussin weight is nonzero. -/
theorem ne_zero (h : IsValleePoussinWeight lam) (k : ℕ) : lam k ≠ 0 := (h.pos k).ne'

/-- Upper linear growth bound `lam k ≤ (k : ℝ) + 1`. -/
theorem le_add_one (h : IsValleePoussinWeight lam) (k : ℕ) : lam k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simpa using h.zero_eq_one.le
  | succ k ih => have hs := h.succ_le k; push_cast; linarith

/-- The lower-endpoint sequence `k ↦ (k : ℝ) - lam k` is nondecreasing. -/
theorem monotone_sub_lam (h : IsValleePoussinWeight lam) :
    Monotone fun k : ℕ ↦ (k : ℝ) - lam k :=
  monotone_nat_of_le_succ fun k ↦ by have hs := h.succ_le k; push_cast; linarith

/-- For a de la Vallée-Poussin weight, `((vpBlock lam k).card : ℝ) ≤ lam k`. -/
theorem card_vpBlock_le (h : IsValleePoussinWeight lam) (k : ℕ) :
    ((vpBlock lam k).card : ℝ) ≤ lam k := card_vpBlock_le_of_nonneg (h.nonneg k)

/-- For a de la Vallée-Poussin weight, `Nat.floor (lam k) ≤ (vpBlock lam k).card`. -/
theorem card_vpBlock_ge_floor (h : IsValleePoussinWeight lam) (k : ℕ) :
    Nat.floor (lam k) ≤ (vpBlock lam k).card :=
  (card_vpBlock_eq_floor (h.nonneg k) (h.le_add_one k)).ge

/-- The index `k` always lies in `vpBlock lam k` for a de la Vallée-Poussin weight. -/
theorem self_mem_vpBlock (h : IsValleePoussinWeight lam) (k : ℕ) : k ∈ vpBlock lam k :=
  _root_.self_mem_vpBlock (h.one_le k)

/-- The index block `vpBlock lam k` is nonempty for every `k`. -/
theorem vpBlock_nonempty (h : IsValleePoussinWeight lam) (k : ℕ) : (vpBlock lam k).Nonempty :=
  _root_.vpBlock_nonempty (h.one_le k)
end IsValleePoussinWeight

/-- The Cesàro weight sequence `k ↦ (k : ℝ) + 1` (0-based counterpart of `λ_k = k`). -/
def cesaroWeight (k : ℕ) : ℝ := (k : ℝ) + 1

/-- Evaluation lemma for `cesaroWeight`. -/
@[simp, grind =] theorem cesaroWeight_apply (k : ℕ) : cesaroWeight k = (k : ℝ) + 1 := by rfl

/-- The Cesàro weight sequence is a generalized de la Vallée-Poussin weight. -/
theorem isValleePoussinWeight_cesaroWeight : IsValleePoussinWeight cesaroWeight where
  monotone a b hab := by simp only [cesaroWeight_apply]; gcongr
  zero_eq_one := by simp [cesaroWeight]
  succ_le k := by simp [cesaroWeight]
  tendsto_atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Fact instance recording that `cesaroWeight` is a de la Vallée-Poussin weight. -/
instance instFactIsValleePoussinWeightCesaroWeight :
    Fact (IsValleePoussinWeight cesaroWeight) := ⟨isValleePoussinWeight_cesaroWeight⟩

/-- For `cesaroWeight`, `vpBlock cesaroWeight k` is `Finset.range (k + 1)`. -/
@[simp, grind =] theorem vpBlock_cesaroWeight (k : ℕ) :
    vpBlock cesaroWeight k = Finset.range (k + 1) := by
  ext j; rw [mem_vpBlock_iff, Finset.mem_range, Nat.lt_succ_iff, cesaroWeight_apply]
  exact and_iff_left_of_imp fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]

/-- A constant sequence is never a generalized de la Vallée-Poussin weight. -/
theorem not_isValleePoussinWeight_const (c : ℝ) : ¬ IsValleePoussinWeight (fun _ ↦ c) := by
  intro h; obtain ⟨N, hN⟩ := eventually_atTop.1 (h.tendsto_atTop.eventually_ge_atTop (c + 1))
  linarith [hN N le_rfl]

/-! ### Vector and absolute de la Vallée-Poussin means -/

section VpMean
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {lam : ℕ → ℝ}
/-- The `k`-th de la Vallée-Poussin vector mean `(lam k)⁻¹ • ∑ j ∈ vpBlock lam k, x j`. -/
noncomputable def vpMean (lam : ℕ → ℝ) (x : ℕ → E) (k : ℕ) : E :=
  (lam k)⁻¹ • ∑ j ∈ vpBlock lam k, x j

/-- Definitional expansion of `vpMean`. -/
theorem vpMean_def (lam : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    vpMean lam x k = (lam k)⁻¹ • ∑ j ∈ vpBlock lam k, x j := by rfl

/-- The de la Vallée-Poussin vector mean of the zero sequence vanishes. -/
@[simp, grind =] theorem vpMean_zero (lam : ℕ → ℝ) (k : ℕ) :
    vpMean lam (0 : ℕ → E) k = 0 := by simp [vpMean]

/-- Additivity of `vpMean` in the sequence argument. -/
theorem vpMean_add (x y : ℕ → E) (k : ℕ) :
    vpMean lam (x + y) k = vpMean lam x k + vpMean lam y k := by
  simp [vpMean, sum_add_distrib, smul_add]

/-- Real scalar homogeneity of `vpMean` in the sequence argument. -/
theorem vpMean_smul (c : ℝ) (x : ℕ → E) (k : ℕ) :
    vpMean lam (c • x) k = c • vpMean lam x k := by
  rw [vpMean_def, vpMean_def, smul_comm]; congr 1; simp [smul_sum]

/-- Congruence of `vpMean` for sequences agreeing on `vpBlock lam k`. -/
theorem vpMean_congr {x y : ℕ → E} {k : ℕ} (h : ∀ j ∈ vpBlock lam k, x j = y j) :
    vpMean lam x k = vpMean lam y k := by simp only [vpMean]; rw [sum_congr rfl h]
end VpMean

section VpMeanGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {lam : ℕ → ℝ}
/-- Negation compatibility of `vpMean`. -/
theorem vpMean_neg (x : ℕ → E) (k : ℕ) : vpMean lam (-x) k = -vpMean lam x k := by
  simp [vpMean, sum_neg_distrib, smul_neg]

/-- Subtraction compatibility of `vpMean`. -/
theorem vpMean_sub (x y : ℕ → E) (k : ℕ) :
    vpMean lam (x - y) k = vpMean lam x k - vpMean lam y k := by
  simp [vpMean, sum_sub_distrib, smul_sub]
end VpMeanGroup

section VpAbsMean
variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {k : ℕ}
/-- The `k`-th absolute mean `(lam k)⁻¹ * ∑ j ∈ vpBlock lam k, ‖x j‖`. -/
noncomputable def vpAbsMean (lam : ℕ → ℝ) (x : ℕ → E) (k : ℕ) : ℝ :=
  (lam k)⁻¹ * ∑ j ∈ vpBlock lam k, ‖x j‖

/-- Definitional expansion of `vpAbsMean`. -/
theorem vpAbsMean_def (lam : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    vpAbsMean lam x k = (lam k)⁻¹ * ∑ j ∈ vpBlock lam k, ‖x j‖ := by rfl

/-- On real sequences, `vpAbsMean` equals `vpMean` of pointwise absolute values. -/
theorem vpAbsMean_real_eq_vpMean_abs (x : ℕ → ℝ) :
    vpAbsMean lam x k = vpMean lam (fun j ↦ |x j|) k := by
  simp only [vpAbsMean, vpMean, Real.norm_eq_abs, smul_eq_mul]

/-- The absolute de la Vallée-Poussin mean of the zero sequence vanishes. -/
@[simp, grind =] theorem vpAbsMean_zero (lam : ℕ → ℝ) (k : ℕ) :
    vpAbsMean lam (0 : ℕ → E) k = 0 := by simp [vpAbsMean]

/-- Nonnegativity of `vpAbsMean` when `0 ≤ lam k`. -/
theorem vpAbsMean_nonneg (hlam : 0 ≤ lam k) (x : ℕ → E) : 0 ≤ vpAbsMean lam x k :=
  mul_nonneg (inv_nonneg.2 hlam) (sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Negating a sequence preserves its absolute de la Vallée-Poussin mean. -/
@[simp, grind =] theorem vpAbsMean_neg (lam : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    vpAbsMean lam (-x) k = vpAbsMean lam x k := by simp [vpAbsMean]

/-- Norm-homogeneity of `vpAbsMean` under scalar multiplication over any normed field `𝕜`. -/
theorem vpAbsMean_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (lam : ℕ → ℝ) (c : 𝕜) (x : ℕ → E) (k : ℕ) :
    vpAbsMean lam (c • x) k = ‖c‖ * vpAbsMean lam x k := by
  simp only [vpAbsMean, Pi.smul_apply, norm_smul, ← mul_sum]; ring

/-- Subadditivity of `vpAbsMean` when `0 ≤ lam k`. -/
theorem vpAbsMean_add_le (hlam : 0 ≤ lam k) (x y : ℕ → E) :
    vpAbsMean lam (x + y) k ≤ vpAbsMean lam x k + vpAbsMean lam y k := by
  simp only [vpAbsMean, Pi.add_apply, ← mul_add, ← sum_add_distrib]
  gcongr with j _; exact norm_add_le (x j) (y j)

/-- Triangle inequality for differences in `vpAbsMean` when `0 ≤ lam k`. -/
theorem vpAbsMean_sub_le (hlam : 0 ≤ lam k) (x y : ℕ → E) :
    vpAbsMean lam (x - y) k ≤ vpAbsMean lam x k + vpAbsMean lam y k := by
  simpa [sub_eq_add_neg] using vpAbsMean_add_le hlam x (-y)

/-- Reverse triangle inequality for `vpAbsMean` when `0 ≤ lam k`. -/
theorem abs_vpAbsMean_sub_le (hlam : 0 ≤ lam k) (x y : ℕ → E) :
    |vpAbsMean lam x k - vpAbsMean lam y k| ≤ vpAbsMean lam (x - y) k := by
  rw [vpAbsMean_def, vpAbsMean_def, vpAbsMean_def, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.2 hlam)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hlam)
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ ↦ abs_norm_sub_norm_le (x j) (y j)

/-- Monotonicity of `vpAbsMean` with respect to blockwise norm domination when `0 ≤ lam k`. -/
theorem vpAbsMean_mono {F : Type*} [SeminormedAddCommGroup F] (hlam : 0 ≤ lam k) {x : ℕ → E}
    {y : ℕ → F} (hxy : ∀ j ∈ vpBlock lam k, ‖x j‖ ≤ ‖y j‖) :
    vpAbsMean lam x k ≤ vpAbsMean lam y k := by
  simp only [vpAbsMean]; gcongr with j hj; exact hxy j hj

/-- Each block entry satisfies `‖x j‖ ≤ lam k * vpAbsMean lam x k` when `0 < lam k`. -/
theorem norm_apply_le_mul_vpAbsMean {j : ℕ} (hlam : 0 < lam k) (hj : j ∈ vpBlock lam k)
    (x : ℕ → E) : ‖x j‖ ≤ lam k * vpAbsMean lam x k := by
  rw [vpAbsMean_def, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  exact single_le_sum (fun i _ ↦ norm_nonneg (x i)) hj

/-- Congruence of `vpAbsMean` for sequences agreeing on `vpBlock lam k`. -/
theorem vpAbsMean_congr {x y : ℕ → E} (h : ∀ j ∈ vpBlock lam k, x j = y j) :
    vpAbsMean lam x k = vpAbsMean lam y k := by
  simp only [vpAbsMean]; rw [sum_congr rfl fun j hj ↦ congrArg norm (h j hj)]

/-- Congruence of `vpAbsMean` for sequences agreeing on all indices `j ≤ k`. -/
theorem vpAbsMean_congr_of_le {x y : ℕ → E} (h : ∀ j ≤ k, x j = y j) :
    vpAbsMean lam x k = vpAbsMean lam y k := vpAbsMean_congr fun j hj ↦ h j (le_of_mem_vpBlock hj)

/-- Pointwise convergence on `vpBlock lam k` implies convergence of the `k`-th absolute mean. -/
theorem tendsto_vpAbsMean_of_pointwise {ι : Type*} {F : Filter ι} (lam : ℕ → ℝ) (k : ℕ)
    {x : ι → ℕ → E} {y : ℕ → E}
    (h : ∀ j ∈ vpBlock lam k, Tendsto (fun n ↦ x n j) F (𝓝 (y j))) :
    Tendsto (fun n ↦ vpAbsMean lam (x n) k) F (𝓝 (vpAbsMean lam y k)) := by
  simp only [vpAbsMean]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j hj ↦ (h j hj).norm)

/-- The norm of `vpMean lam x k` is bounded by `vpAbsMean lam x k` when `0 ≤ lam k`. -/
theorem norm_vpMean_le_vpAbsMean [NormedSpace ℝ E] (hlam : 0 ≤ lam k) (x : ℕ → E) :
    ‖vpMean lam x k‖ ≤ vpAbsMean lam x k := by
  rw [vpMean_def, vpAbsMean_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hlam)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hlam)
end VpAbsMean
/-- If `0 < lam k` and `vpAbsMean lam x k = 0` in a normed group, `x j = 0` on `vpBlock lam k`. -/
theorem eq_zero_of_vpAbsMean_eq_zero {E : Type*} [NormedAddCommGroup E] {lam : ℕ → ℝ}
    {k j : ℕ} (hlam : 0 < lam k) (hj : j ∈ vpBlock lam k) {x : ℕ → E}
    (hx : vpAbsMean lam x k = 0) : x j = 0 :=
  norm_eq_zero.1 <| le_antisymm
    (by simpa [hx] using norm_apply_le_mul_vpAbsMean hlam hj x) (norm_nonneg _)

/-! ### Leindler and Maddox strong summability spaces -/

section StrongSummability
variable {E : Type*} [SeminormedAddCommGroup E] {lam : ℕ → ℝ} {x y : ℕ → E}
/-- Strong `(V, λ)`-summability to zero (`[V, λ]₀`): `vpAbsMean lam x k → 0`. -/
def MemVpZero (lam : ℕ → ℝ) (x : ℕ → E) : Prop := Tendsto (vpAbsMean lam x) atTop (𝓝 0)

theorem memVpZero_iff (lam : ℕ → ℝ) (x : ℕ → E) :
    MemVpZero lam x ↔ Tendsto (vpAbsMean lam x) atTop (𝓝 0) := by rfl

/-- Strong `(V, λ)`-summability (`[V, λ]`): `∃ l : E, x - const l ∈ [V, λ]₀`. -/
def MemVpConv (lam : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∃ l : E, MemVpZero lam fun j ↦ x j - l

theorem memVpConv_def (lam : ℕ → ℝ) (x : ℕ → E) :
    MemVpConv lam x ↔ ∃ l : E, MemVpZero lam fun j ↦ x j - l := by rfl

theorem memVpConv_iff (lam : ℕ → ℝ) (x : ℕ → E) : MemVpConv lam x ↔
    ∃ l : E, Tendsto (vpAbsMean lam fun j ↦ x j - l) atTop (𝓝 0) := by rfl

/-- Strong `(V, λ)`-boundedness (`[V, λ]_∞`): `BddAbove (Set.range (vpAbsMean lam x))`. -/
def MemVpBounded (lam : ℕ → ℝ) (x : ℕ → E) : Prop :=
  BddAbove (Set.range (vpAbsMean lam x))

theorem memVpBounded_iff (lam : ℕ → ℝ) (x : ℕ → E) :
    MemVpBounded lam x ↔ BddAbove (Set.range (vpAbsMean lam x)) := by rfl

/-- Maddox's strong Cesàro null space `w₀ = [V, cesaroWeight]₀`. -/
def MemCesaroZero (x : ℕ → E) : Prop := MemVpZero cesaroWeight x

theorem memCesaroZero_def (x : ℕ → E) : MemCesaroZero x ↔ MemVpZero cesaroWeight x := by rfl

theorem memCesaroZero_iff (x : ℕ → E) :
    MemCesaroZero x ↔ Tendsto (vpAbsMean cesaroWeight x) atTop (𝓝 0) := by rfl

/-- Maddox's strong Cesàro summable space `w = [V, cesaroWeight]`. -/
def MemCesaroConv (x : ℕ → E) : Prop := MemVpConv cesaroWeight x

theorem memCesaroConv_def (x : ℕ → E) : MemCesaroConv x ↔ MemVpConv cesaroWeight x := by rfl

theorem memCesaroConv_iff (x : ℕ → E) : MemCesaroConv x ↔
    ∃ l : E, Tendsto (vpAbsMean cesaroWeight fun j ↦ x j - l) atTop (𝓝 0) := by rfl

/-- Maddox's strong Cesàro bounded space `w_∞ = [V, cesaroWeight]_∞`. -/
def MemCesaroBounded (x : ℕ → E) : Prop := MemVpBounded cesaroWeight x

theorem memCesaroBounded_def (x : ℕ → E) :
    MemCesaroBounded x ↔ MemVpBounded cesaroWeight x := by rfl

theorem memCesaroBounded_iff (x : ℕ → E) :
    MemCesaroBounded x ↔ BddAbove (Set.range (vpAbsMean cesaroWeight x)) := by rfl

/-- The zero sequence belongs to `[V, λ]₀`. -/
theorem MemVpZero.zero (lam : ℕ → ℝ) : MemVpZero lam (0 : ℕ → E) := by
  rw [memVpZero_iff, funext (vpAbsMean_zero lam)]; exact tendsto_const_nhds

/-- `[V, λ]₀` is closed under negation. -/
theorem MemVpZero.neg (hx : MemVpZero lam x) : MemVpZero lam (-x) := by
  rw [memVpZero_iff] at hx ⊢; rwa [funext (vpAbsMean_neg lam x)]

/-- `[V, λ]₀` is closed under addition for nonnegative weights. -/
theorem MemVpZero.add (hlam : ∀ k, 0 ≤ lam k) (hx : MemVpZero lam x) (hy : MemVpZero lam y) :
    MemVpZero lam (x + y) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Filter.Tendsto.add hx hy)
    (fun k ↦ vpAbsMean_nonneg (hlam k) _) (fun k ↦ vpAbsMean_add_le (hlam k) x y)

/-- `[V, λ]₀` is closed under subtraction for nonnegative weights. -/
theorem MemVpZero.sub (hlam : ∀ k, 0 ≤ lam k) (hx : MemVpZero lam x) (hy : MemVpZero lam y) :
    MemVpZero lam (x - y) := by rw [sub_eq_add_neg]; exact hx.add hlam hy.neg

/-- `[V, λ]₀` is closed under scalar multiplication over any normed field. -/
theorem MemVpZero.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (hx : MemVpZero lam x) : MemVpZero lam (c • x) := by
  rw [memVpZero_iff] at hx ⊢
  rw [funext (vpAbsMean_smul lam c x)]; simpa using tendsto_const_nhds.mul hx

/-- Domination by a sequence in `[V, λ]₀` preserves membership in `[V, λ]₀`. -/
theorem MemVpZero.of_norm_le {F : Type*} [SeminormedAddCommGroup F] {y : ℕ → F}
    (hlam : ∀ k, 0 ≤ lam k) (hxy : ∀ j, ‖x j‖ ≤ ‖y j‖) (hy : MemVpZero lam y) :
    MemVpZero lam x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy
    (fun k ↦ vpAbsMean_nonneg (hlam k) _) (fun k ↦ vpAbsMean_mono (hlam k) fun j _ ↦ hxy j)

/-- Every sequence in `[V, λ]₀` belongs to `[V, λ]`. -/
theorem MemVpZero.memVpConv (hx : MemVpZero lam x) : MemVpConv lam x := ⟨0, by simpa using hx⟩

/-- Every sequence in `[V, λ]₀` belongs to `[V, λ]_∞`. -/
theorem MemVpZero.memVpBounded (hx : MemVpZero lam x) : MemVpBounded lam x :=
  hx.isBoundedUnder_le.bddAbove_range

/-- The zero sequence belongs to `[V, λ]`. -/
theorem MemVpConv.zero (lam : ℕ → ℝ) : MemVpConv lam (0 : ℕ → E) :=
  (MemVpZero.zero lam).memVpConv

/-- `[V, λ]` is closed under negation. -/
theorem MemVpConv.neg (hx : MemVpConv lam x) : MemVpConv lam (-x) := by
  obtain ⟨l, hl⟩ := hx; refine ⟨-l, ?_⟩
  rw [show (fun j ↦ (-x) j - -l) = -(fun j ↦ x j - l) by ext j; simp only [Pi.neg_apply]; abel]
  exact hl.neg

/-- `[V, λ]` is closed under addition for nonnegative weights. -/
theorem MemVpConv.add (hlam : ∀ k, 0 ≤ lam k) (hx : MemVpConv lam x) (hy : MemVpConv lam y) :
    MemVpConv lam (x + y) := by
  obtain ⟨lx, hlx⟩ := hx; obtain ⟨ly, hly⟩ := hy; refine ⟨lx + ly, ?_⟩
  rw [show (fun j ↦ (x + y) j - (lx + ly)) = (fun j ↦ x j - lx) + (fun j ↦ y j - ly) by
    ext j; simp only [Pi.add_apply]; abel]
  exact hlx.add hlam hly

/-- `[V, λ]` is closed under subtraction for nonnegative weights. -/
theorem MemVpConv.sub (hlam : ∀ k, 0 ≤ lam k) (hx : MemVpConv lam x) (hy : MemVpConv lam y) :
    MemVpConv lam (x - y) := by rw [sub_eq_add_neg]; exact hx.add hlam hy.neg

/-- `[V, λ]` is closed under scalar multiplication over any normed field. -/
theorem MemVpConv.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (hx : MemVpConv lam x) : MemVpConv lam (c • x) := by
  obtain ⟨l, hl⟩ := hx; refine ⟨c • l, ?_⟩
  rw [show (fun j ↦ (c • x) j - c • l) = c • (fun j ↦ x j - l) by ext j; simp [smul_sub]]
  exact hl.smul c

/-- The zero sequence belongs to `[V, λ]_∞`. -/
theorem MemVpBounded.zero (lam : ℕ → ℝ) : MemVpBounded lam (0 : ℕ → E) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩

/-- `[V, λ]_∞` is closed under negation. -/
theorem MemVpBounded.neg (hx : MemVpBounded lam x) : MemVpBounded lam (-x) := by
  rw [memVpBounded_iff] at hx ⊢; rwa [funext (vpAbsMean_neg lam x)]

/-- `[V, λ]_∞` is closed under addition for nonnegative weights. -/
theorem MemVpBounded.add (hlam : ∀ k, 0 ≤ lam k) (hx : MemVpBounded lam x)
    (hy : MemVpBounded lam y) : MemVpBounded lam (x + y) := by
  obtain ⟨Mx, hMx⟩ := hx; obtain ⟨My, hMy⟩ := hy; refine ⟨Mx + My, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (vpAbsMean_add_le (hlam k) x y).trans (add_le_add (hMx ⟨k, rfl⟩) (hMy ⟨k, rfl⟩))

/-- `[V, λ]_∞` is closed under subtraction for nonnegative weights. -/
theorem MemVpBounded.sub (hlam : ∀ k, 0 ≤ lam k) (hx : MemVpBounded lam x)
    (hy : MemVpBounded lam y) : MemVpBounded lam (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hlam hy.neg

/-- `[V, λ]_∞` is closed under scalar multiplication over any normed field. -/
theorem MemVpBounded.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (hx : MemVpBounded lam x) : MemVpBounded lam (c • x) := by
  obtain ⟨M, hM⟩ := hx; refine ⟨‖c‖ * M, ?_⟩; rintro _ ⟨k, rfl⟩; rw [vpAbsMean_smul]
  exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg c)

/-- Domination by a sequence in `[V, λ]_∞` preserves membership in `[V, λ]_∞`. -/
theorem MemVpBounded.of_norm_le {F : Type*} [SeminormedAddCommGroup F] {y : ℕ → F}
    (hlam : ∀ k, 0 ≤ lam k) (hxy : ∀ j, ‖x j‖ ≤ ‖y j‖) (hy : MemVpBounded lam y) :
    MemVpBounded lam x := by
  obtain ⟨M, hM⟩ := hy; refine ⟨M, ?_⟩; rintro _ ⟨k, rfl⟩
  exact (vpAbsMean_mono (hlam k) fun j _ ↦ hxy j).trans (hM ⟨k, rfl⟩)

/-- On a constant sequence, `vpAbsMean lam (fun _ ↦ c) k ≤ ‖c‖` whenever `0 ≤ lam k`. -/
theorem vpAbsMean_const_le {k : ℕ} (hlam : 0 ≤ lam k) (c : E) :
    vpAbsMean lam (fun _ ↦ c) k ≤ ‖c‖ := by
  rw [vpAbsMean_def, sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg c)
    (inv_mul_le_one_of_le₀ (card_vpBlock_le_of_nonneg hlam) hlam)

/-- For a de la Vallée-Poussin weight, the absolute means of `fun _ ↦ c` tend to `‖c‖`. -/
theorem tendsto_vpAbsMean_const (hlam : IsValleePoussinWeight lam) (c : E) :
    Tendsto (vpAbsMean lam fun _ ↦ c) atTop (𝓝 ‖c‖) := by
  have hlower (k : ℕ) : (1 - (lam k)⁻¹) * ‖c‖ ≤ vpAbsMean lam (fun _ ↦ c) k := by
    have hge : (Nat.floor (lam k) : ℝ) ≤ ((vpBlock lam k).card : ℝ) := by
      exact_mod_cast hlam.card_vpBlock_ge_floor k
    have hmul := mul_le_mul_of_nonneg_left (by linarith [Nat.lt_floor_add_one (lam k)] :
      lam k - 1 ≤ _) (inv_nonneg.2 (hlam.nonneg k))
    have hfrac : (lam k)⁻¹ * (lam k - 1) = 1 - (lam k)⁻¹ := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ (hlam.ne_zero k)]
    rw [vpAbsMean_def, sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfrac ▸ hmul) (norm_nonneg c)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp hlam.tendsto_atTop)).mul_const ‖c‖)
    tendsto_const_nhds hlower fun k ↦ vpAbsMean_const_le (hlam.nonneg k) c

/-- Every constant sequence belongs to `[V, λ]_∞` for nonnegative weights. -/
theorem memVpBounded_const (hlam : ∀ k, 0 ≤ lam k) (c : E) : MemVpBounded lam fun _ ↦ c :=
  ⟨‖c‖, by rintro _ ⟨k, rfl⟩; exact vpAbsMean_const_le (hlam k) c⟩

/-- Every constant sequence belongs to `[V, λ]`. -/
theorem memVpConv_const (lam : ℕ → ℝ) (c : E) : MemVpConv lam fun _ ↦ c :=
  ⟨c, by rw [show (fun _ : ℕ ↦ c - c) = 0 by ext; simp]; exact .zero lam⟩

/-- Every sequence in `[V, λ]` belongs to `[V, λ]_∞` when weights are nonnegative. -/
theorem MemVpConv.memVpBounded (hlam : ∀ k, 0 ≤ lam k) (hx : MemVpConv lam x) :
    MemVpBounded lam x := by
  obtain ⟨l, hl⟩ := hx
  rw [show x = (fun j ↦ x j - l) + (fun _ ↦ l) by ext j; simp only [Pi.add_apply]; abel]
  exact hl.memVpBounded.add hlam (memVpBounded_const hlam l)
end StrongSummability
/-- Uniqueness of the Leindler `(V, λ)` strong limit in any normed abelian group. -/
theorem unique_limit_of_memVpConv {E : Type*} [NormedAddCommGroup E] {lam : ℕ → ℝ}
    (hlam : IsValleePoussinWeight lam) {x : ℕ → E} {l₁ l₂ : E}
    (h1 : MemVpZero lam fun j ↦ x j - l₁) (h2 : MemVpZero lam fun j ↦ x j - l₂) :
    l₁ = l₂ := by
  have hdiff : MemVpZero lam fun _ ↦ l₂ - l₁ := by
    rw [show (fun _ : ℕ ↦ l₂ - l₁) = (fun j ↦ x j - l₁) - (fun j ↦ x j - l₂) by
      ext j; simp only [Pi.sub_apply]; abel]
    exact h1.sub hlam.nonneg h2
  exact (norm_sub_eq_zero_iff.1
    (tendsto_nhds_unique (tendsto_vpAbsMean_const hlam (l₂ - l₁)) hdiff)).symm
section Submodules
variable (𝕜 E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- The `𝕜`-submodule `[V, λ]₀` of strongly `(V, λ)`-null sequences in `ℕ → E`. -/
def vpZeroSubmodule (lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k) : Submodule 𝕜 (ℕ → E) :=
  ⟨⟨⟨{x | MemVpZero lam x}, MemVpZero.add hlam⟩, MemVpZero.zero lam⟩,
    fun c _ hx ↦ hx.smul c⟩

/-- The `𝕜`-submodule `[V, λ]` of strongly `(V, λ)`-summable sequences in `ℕ → E`. -/
def vpConvSubmodule (lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k) : Submodule 𝕜 (ℕ → E) :=
  ⟨⟨⟨{x | MemVpConv lam x}, MemVpConv.add hlam⟩, MemVpConv.zero lam⟩,
    fun c _ hx ↦ hx.smul c⟩

/-- The `𝕜`-submodule `[V, λ]_∞` of strongly `(V, λ)`-bounded sequences in `ℕ → E`. -/
def vpBoundedSubmodule (lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    Submodule 𝕜 (ℕ → E) :=
  ⟨⟨⟨{x | MemVpBounded lam x}, MemVpBounded.add hlam⟩, MemVpBounded.zero lam⟩,
    fun c _ hx ↦ hx.smul c⟩
variable {𝕜 E}
theorem mem_vpZeroSubmodule_iff {lam : ℕ → ℝ} {hlam : ∀ k, 0 ≤ lam k} {x : ℕ → E} :
    x ∈ vpZeroSubmodule 𝕜 E lam hlam ↔ MemVpZero lam x := by rfl

theorem mem_vpConvSubmodule_iff {lam : ℕ → ℝ} {hlam : ∀ k, 0 ≤ lam k} {x : ℕ → E} :
    x ∈ vpConvSubmodule 𝕜 E lam hlam ↔ MemVpConv lam x := by rfl

theorem mem_vpBoundedSubmodule_iff {lam : ℕ → ℝ} {hlam : ∀ k, 0 ≤ lam k} {x : ℕ → E} :
    x ∈ vpBoundedSubmodule 𝕜 E lam hlam ↔ MemVpBounded lam x := by rfl

/-- Inclusion `[V, λ]₀ ≤ [V, λ]` in the submodule lattice of `ℕ → E`. -/
theorem vpZeroSubmodule_le_vpConvSubmodule (lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vpZeroSubmodule 𝕜 E lam hlam ≤ vpConvSubmodule 𝕜 E lam hlam := fun _ hx ↦ hx.memVpConv

/-- Inclusion `[V, λ] ≤ [V, λ]_∞` in the submodule lattice of `ℕ → E`. -/
theorem vpConvSubmodule_le_vpBoundedSubmodule (lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vpConvSubmodule 𝕜 E lam hlam ≤ vpBoundedSubmodule 𝕜 E lam hlam :=
  fun _ hx ↦ hx.memVpBounded hlam
end Submodules

/-! ### Non-vacuity and separation witnesses -/

section Witnesses
variable {E : Type*} [SeminormedAddCommGroup E]
/-- Any single-point sequence `Pi.single 0 v` lies in `[V, λ]₀` for every de la Vallée-Poussin
weight `lam`. -/
theorem memVpZero_single_zero {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) (v : E) :
    MemVpZero lam (Pi.single (0 : ℕ) v : ℕ → E) := by
  have hle (k : ℕ) :
      vpAbsMean lam (Pi.single (0 : ℕ) v : ℕ → E) k ≤ (lam k)⁻¹ * ‖v‖ := by
    rw [vpAbsMean_def]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam.nonneg k))
    calc ∑ j ∈ vpBlock lam k, ‖(Pi.single (0 : ℕ) v : ℕ → E) j‖
        ≤ ∑ j ∈ vpBlock lam k, (if j = 0 then ‖v‖ else 0) := sum_le_sum fun j _ ↦ by
          rcases eq_or_ne j 0 with rfl | hj <;> simp [Pi.single_eq_of_ne, *]
      _ ≤ ‖v‖ := by by_cases h0 : (0 : ℕ) ∈ vpBlock lam k <;> simp [h0, norm_nonneg]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp hlam.tendsto_atTop).mul_const ‖v‖)
    (fun k ↦ vpAbsMean_nonneg (hlam.nonneg k) _) hle

/-- A nonzero constant sequence is not strongly Cesàro summable to zero (`w₀ ⊊ w`). -/
theorem not_memVpZero_cesaroWeight_const {c : E} (hc : ‖c‖ ≠ 0) :
    ¬ MemVpZero cesaroWeight (fun _ ↦ c) := fun hx ↦
  hc (tendsto_nhds_unique (tendsto_vpAbsMean_const isValleePoussinWeight_cesaroWeight c) hx)

private lemma sum_range_natCast_eq (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), f j =
      ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp [add_assoc]

/-- For a nonzero `c` in a real normed space, `j ↦ j • c` is unbounded in Cesàro mean. -/
theorem not_memVpBounded_cesaroWeight_nat_smul [NormedSpace ℝ E] {c : E} (hc : ‖c‖ ≠ 0) :
    ¬ MemVpBounded cesaroWeight (fun j : ℕ ↦ j • c) := by
  intro ⟨M, hM⟩; have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) hc.symm
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M / ‖c‖)
  have hval : vpAbsMean cesaroWeight (fun j : ℕ ↦ j • c) k = ((k : ℝ) / 2) * ‖c‖ := by
    have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
    have hsum : ∑ j ∈ Finset.range (k + 1), ‖j • c‖ =
        (∑ j ∈ Finset.range (k + 1), (j : ℝ)) * ‖c‖ := by
      rw [sum_mul]; refine sum_congr rfl fun j _ ↦ ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ j c, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg j)]
    rw [vpAbsMean_def, vpBlock_cesaroWeight, cesaroWeight_apply, hsum, sum_range_natCast_eq]
    field_simp [hkpos]
  have hle : ((k : ℝ) / 2) * ‖c‖ ≤ M := hval ▸ hM ⟨k, rfl⟩
  linarith [(div_lt_iff₀ hcpos).1 hk]

/-- The alternating sequence `j ↦ (-1) ^ j • c` lies in `w_∞` (`MemCesaroBounded`). -/
theorem memCesaroBounded_neg_one_pow_smul [NormedSpace ℝ E] (c : E) :
    MemCesaroBounded (fun j : ℕ ↦ (-1 : ℝ) ^ j • c) :=
  MemVpBounded.of_norm_le (y := fun _ ↦ c) isValleePoussinWeight_cesaroWeight.nonneg
    (fun j ↦ by rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul])
    (memVpBounded_const isValleePoussinWeight_cesaroWeight.nonneg c)

/-- For `‖c‖ ≠ 0` in a real normed space, `j ↦ (-1) ^ j • c` is not in `w`. -/
theorem not_memCesaroConv_neg_one_pow_smul [NormedSpace ℝ E] {c : E} (hc : ‖c‖ ≠ 0) :
    ¬ MemCesaroConv (fun j : ℕ ↦ (-1 : ℝ) ^ j • c) := by
  rintro ⟨l, hl⟩; have hpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) hc.symm
  have hlow (m : ℕ) :
      ‖c‖ ≤ vpAbsMean cesaroWeight (fun j ↦ (-1 : ℝ) ^ j • c - l) (2 * m + 1) := by
    have hpair (i : ℕ) : 2 * ‖c‖ ≤
        ‖(-1 : ℝ) ^ (2 * i) • c - l‖ + ‖(-1 : ℝ) ^ (2 * i + 1) • c - l‖ := by
      rw [show (-1 : ℝ) ^ (2 * i) = 1 by simp [pow_mul],
        show (-1 : ℝ) ^ (2 * i + 1) = -1 by simp [pow_succ, pow_mul], one_smul, neg_one_smul]
      have h2 : (c - l) - (-c - l) = (2 : ℝ) • c := by
        rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ c]
      have htri := norm_sub_le (c - l) (-c - l)
      rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
      linarith [norm_nonneg (c - l), norm_nonneg (-c - l)]
    have hsum : (2 * (m + 1) : ℝ) * ‖c‖ ≤
        ∑ j ∈ Finset.range (2 * (m + 1)), ‖(-1 : ℝ) ^ j • c - l‖ := by
      rw [sum_range_two_mul]
      calc (2 * (m + 1) : ℝ) * ‖c‖ = ∑ _i ∈ Finset.range (m + 1), (2 * ‖c‖) := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ _ := sum_le_sum fun i _ ↦ hpair i
    have hden : 0 < (2 * (m + 1) : ℝ) := by positivity
    rw [vpAbsMean_def, vpBlock_cesaroWeight, cesaroWeight_apply,
      show ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * (m + 1 : ℝ) by push_cast; ring,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    calc ‖c‖ = (2 * (m + 1 : ℝ))⁻¹ * ((2 * (m + 1 : ℝ)) * ‖c‖) := by
            field_simp [hden.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsub : Tendsto
      (fun m ↦ vpAbsMean cesaroWeight (fun j ↦ (-1 : ℝ) ^ j • c - l) (2 * m + 1))
      atTop (𝓝 0) := hl.comp (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
  linarith [ge_of_tendsto hsub (Eventually.of_forall hlow)]

/-- Non-vacuity and strict-inclusion witness (`w₀ < w < w_∞`, `∉ w_∞`) over any real normed
field `𝕜` (e.g. `ℝ`, `ℂ`). -/
theorem cesaroSubmodule_witnesses (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    let h0 := isValleePoussinWeight_cesaroWeight.nonneg
    (Pi.single 0 (1 : 𝕜) : ℕ → 𝕜) ∈ vpZeroSubmodule 𝕜 𝕜 cesaroWeight h0 ∧
      ((fun _ ↦ (1 : 𝕜)) ∈ vpConvSubmodule 𝕜 𝕜 cesaroWeight h0 ∧
        (fun _ ↦ (1 : 𝕜)) ∉ vpZeroSubmodule 𝕜 𝕜 cesaroWeight h0) ∧
      ((fun j ↦ (-1 : 𝕜) ^ j) ∈ vpBoundedSubmodule 𝕜 𝕜 cesaroWeight h0 ∧
        (fun j ↦ (-1 : 𝕜) ^ j) ∉ vpConvSubmodule 𝕜 𝕜 cesaroWeight h0) ∧
      (fun j : ℕ ↦ (j : 𝕜)) ∉ vpBoundedSubmodule 𝕜 𝕜 cesaroWeight h0 := by
  refine ⟨memVpZero_single_zero isValleePoussinWeight_cesaroWeight 1,
    ⟨memVpConv_const cesaroWeight 1,
      not_memVpZero_cesaroWeight_const (c := (1 : 𝕜)) (by simp)⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa [mem_vpBoundedSubmodule_iff, memCesaroBounded_def, Algebra.smul_def] using
      memCesaroBounded_neg_one_pow_smul (1 : 𝕜)
  · simpa [mem_vpConvSubmodule_iff, memCesaroConv_def, Algebra.smul_def] using
      not_memCesaroConv_neg_one_pow_smul (c := (1 : 𝕜)) (by simp)
  · simpa [mem_vpBoundedSubmodule_iff] using
      not_memVpBounded_cesaroWeight_nat_smul (c := (1 : 𝕜)) (by simp)

/-- Strict submodule chain `w₀ < w < w_∞ < ⊤` over any real normed field `𝕜`. -/
theorem cesaroSubmodule_strict_chain (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] :
    let h0 := isValleePoussinWeight_cesaroWeight.nonneg
    vpZeroSubmodule 𝕜 𝕜 cesaroWeight h0 < vpConvSubmodule 𝕜 𝕜 cesaroWeight h0 ∧
      vpConvSubmodule 𝕜 𝕜 cesaroWeight h0 < vpBoundedSubmodule 𝕜 𝕜 cesaroWeight h0 ∧
      vpBoundedSubmodule 𝕜 𝕜 cesaroWeight h0 < ⊤ := by
  obtain ⟨_, ⟨h1c, h1z⟩, ⟨h2b, h2c⟩, h3b⟩ := cesaroSubmodule_witnesses 𝕜
  exact ⟨lt_of_le_of_ne (vpZeroSubmodule_le_vpConvSubmodule _ _) fun h ↦ h1z (h ▸ h1c),
    lt_of_le_of_ne (vpConvSubmodule_le_vpBoundedSubmodule _ _) fun h ↦ h2c (h ▸ h2b),
    lt_top_iff_ne_top.2 fun h ↦ h3b (h ▸ trivial)⟩

/-- Strict submodule chain `w₀ < w < w_∞ < ⊤` on both `ℝ` and `ℂ`. -/
theorem real_complex_cesaroSubmodule_strict_chain :
    let h0 := isValleePoussinWeight_cesaroWeight.nonneg
    (vpZeroSubmodule ℝ ℝ cesaroWeight h0 < vpConvSubmodule ℝ ℝ cesaroWeight h0 ∧
      vpConvSubmodule ℝ ℝ cesaroWeight h0 < vpBoundedSubmodule ℝ ℝ cesaroWeight h0 ∧
      vpBoundedSubmodule ℝ ℝ cesaroWeight h0 < ⊤) ∧
    (vpZeroSubmodule ℂ ℂ cesaroWeight h0 < vpConvSubmodule ℂ ℂ cesaroWeight h0 ∧
      vpConvSubmodule ℂ ℂ cesaroWeight h0 < vpBoundedSubmodule ℂ ℂ cesaroWeight h0 ∧
      vpBoundedSubmodule ℂ ℂ cesaroWeight h0 < ⊤) :=
  ⟨cesaroSubmodule_strict_chain ℝ, cesaroSubmodule_strict_chain ℂ⟩
end Witnesses
