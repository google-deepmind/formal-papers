module

public import PaperLib.Analysis.LocallyConvex.PseudoNorm
public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.ContinuousOn

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intuitionistic Fuzzy Pseudo-Normed Linear Spaces

This module formalizes intuitionistic fuzzy pseudo-normed linear spaces (IFPNLSs) over an
arbitrary normed field `𝕜` (in the sense of Dinda, Ghosh, and Samanta, *New Math. Nat. Comput.*
**15**(1), 2019, 113–127) and develops their core structural theory:

1. **Core structure and Atanassov AIFS bridge** (`IntuitionisticFuzzyPseudoNorm`,
   `IntuitionisticFuzzyPseudoNorm.toAIFS`): membership `mem : X → ℝ → ℝ` and non-membership
   `nonMem : X → ℝ → ℝ` satisfying the 15 axioms `(IFP.1)`–`(IFP.15)`, monotonicity of `mem x`,
   antitonicity of `nonMem x`, and negation symmetry.
2. **Convergence in IFPNLSs** (`IFPNTendsto`): sequence convergence characterized by
   `mem (u n - a) t → 1` and `nonMem (u n - a) t → 0` for all `t > 0`, together with uniqueness
   of limits.
3. **Ascending and descending `α`-pseudo-norms and level-set recovery**:
   - `IntuitionisticFuzzyPseudoNorm.alphaPseudoNorm` (`‖x‖_α`) and
     `IntuitionisticFuzzyPseudoNorm.coAlphaPseudoNorm` (`‖x‖_α^*`) for `α ∈ (0, 1)`, proved to be
     ascending and descending families of `PseudoNorm 𝕜 X`.
   - Strict level-set equivalences (`alphaPseudoNorm_lt_iff`, `coAlphaPseudoNorm_lt_iff`) and
     exact reconstruction (`mem_eq_sSup_alphaPseudoNorm`, `nonMem_eq_sInf_coAlphaPseudoNorm`).
4. **Canonical constructions from pseudo-norms**:
   - `IntuitionisticFuzzyPseudoNorm.ofPseudoNormPair` for any pair `p₂ ≤ p₁` of pseudo-norms,
   - `IntuitionisticFuzzyPseudoNorm.ofPseudoNorm` for a single pseudo-norm `p`.

## Main declarations

- `IntuitionisticFuzzyPseudoNorm`, `IntuitionisticFuzzyPseudoNorm.ext`,
  `IntuitionisticFuzzyPseudoNorm.toAIFS`.
- `IntuitionisticFuzzyPseudoNorm.mem_nonneg`, `IntuitionisticFuzzyPseudoNorm.mem_le_one`,
  `IntuitionisticFuzzyPseudoNorm.nonMem_nonneg`, `IntuitionisticFuzzyPseudoNorm.nonMem_le_one`,
  `IntuitionisticFuzzyPseudoNorm.mem_monotone`, `IntuitionisticFuzzyPseudoNorm.nonMem_antitone`,
  `IntuitionisticFuzzyPseudoNorm.mem_neg`, `IntuitionisticFuzzyPseudoNorm.nonMem_neg`.
- `IFPNTendsto`, `ifpnTendsto_iff`, `ifpnTendsto_const`, `ifpnTendsto_unique`,
  `ifpnTendsto_sub_zero_iff`, `ifpnTendsto_add_const`.
- `IntuitionisticFuzzyPseudoNorm.alphaPseudoNorm`,
  `IntuitionisticFuzzyPseudoNorm.alphaPseudoNorm_apply`,
  `IntuitionisticFuzzyPseudoNorm.alphaPseudoNorm_monotone`,
  `IntuitionisticFuzzyPseudoNorm.alphaPseudoNorm_lt_of_lt`,
  `IntuitionisticFuzzyPseudoNorm.le_mem_of_alphaPseudoNorm_lt`,
  `IntuitionisticFuzzyPseudoNorm.coAlphaPseudoNorm`,
  `IntuitionisticFuzzyPseudoNorm.coAlphaPseudoNorm_apply`,
  `IntuitionisticFuzzyPseudoNorm.coAlphaPseudoNorm_antitone`,
  `IntuitionisticFuzzyPseudoNorm.coAlphaPseudoNorm_lt_of_gt`,
  `IntuitionisticFuzzyPseudoNorm.nonMem_le_of_coAlphaPseudoNorm_lt`,
  `IntuitionisticFuzzyPseudoNorm.mem_eq_sSup_alphaPseudoNorm`,
  `IntuitionisticFuzzyPseudoNorm.nonMem_eq_sInf_coAlphaPseudoNorm`.
- `IntuitionisticFuzzyPseudoNorm.ofPseudoNormPair`, `IntuitionisticFuzzyPseudoNorm.ofPseudoNorm`.

## References

* Bivas Dinda, Santanu Kumar Ghosh, T. K. Samanta, *Relations on continuities and boundedness in
  intuitionistic fuzzy pseudo normed linear spaces*, arXiv:2102.06519 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

/-- An intuitionistic fuzzy pseudo-norm `(μ, ν)` on a vector space `X` over a normed field `𝕜`,
satisfying the fifteen axioms `(IFP.1)`–`(IFP.15)` of Dinda, Ghosh, and Samanta (2019). -/
@[ext]
structure IntuitionisticFuzzyPseudoNorm (𝕜 : Type*) (X : Type*)
    [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The membership grade function `μ : X → ℝ → ℝ`. -/
  mem : X → ℝ → ℝ
  /-- The non-membership grade function `ν : X → ℝ → ℝ`. -/
  nonMem : X → ℝ → ℝ
  /-- Nonnegativity of membership grades. -/
  mem_nonneg' : ∀ x t, 0 ≤ mem x t
  /-- Nonnegativity of non-membership grades. -/
  nonMem_nonneg' : ∀ x t, 0 ≤ nonMem x t
  /-- `(IFP.1)`: `μ(x, t) + ν(x, t) ≤ 1` for all `x : X` and `t : ℝ`. -/
  mem_add_nonMem_le_one' : ∀ x t, mem x t + nonMem x t ≤ 1
  /-- `(IFP.2)`: `μ(x, t) = 0` whenever `t ≤ 0`. -/
  mem_nonpos' : ∀ x t, t ≤ 0 → mem x t = 0
  /-- `(IFP.3)`: for `t > 0`, `μ(x, t) = 1 ↔ x = 0`. -/
  mem_eq_one_iff' : ∀ x t, 0 < t → (mem x t = 1 ↔ x = 0)
  /-- `(IFP.4)`: for `t > 0` and `‖c‖ ≤ 1`, `μ(x, t) ≤ μ(c • x, t)`. -/
  mem_smul_ge' : ∀ (c : 𝕜) (x : X) (t : ℝ), 0 < t → ‖c‖ ≤ 1 → mem x t ≤ mem (c • x) t
  /-- `(IFP.5)`: for `s, t > 0`, `min (μ(x, s)) (μ(y, t)) ≤ μ(x + y, s + t)`. -/
  mem_add_ge' : ∀ x y s t, 0 < s → 0 < t → min (mem x s) (mem y t) ≤ mem (x + y) (s + t)
  /-- `(IFP.6)`: `μ(x, t) → 1` as `t → ∞`. -/
  tendsto_mem_atTop' : ∀ x, Tendsto (fun t ↦ mem x t) atTop (nhds 1)
  /-- `(IFP.7)`: if `∃ α ∈ (0, 1)` with `α < μ(x, t)` for all `t > 0`, then `x = 0`. -/
  eq_zero_of_forall_mem_gt' :
    ∀ x, (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t → α < mem x t) → x = 0
  /-- `(IFP.8)`: `t ↦ μ(x, t)` is left-continuous on `ℝ`. -/
  continuous_mem' : ∀ x t, ContinuousWithinAt (fun s ↦ mem x s) (Set.Iic t) t
  /-- `(IFP.9)`: `ν(x, t) = 1` whenever `t ≤ 0`. -/
  nonMem_nonpos' : ∀ x t, t ≤ 0 → nonMem x t = 1
  /-- `(IFP.10)`: for `t > 0`, `ν(x, t) = 0 ↔ x = 0`. -/
  nonMem_eq_zero_iff' : ∀ x t, 0 < t → (nonMem x t = 0 ↔ x = 0)
  /-- `(IFP.11)`: for `t > 0` and `‖c‖ ≤ 1`, `ν(c • x, t) ≤ ν(x, t)`. -/
  nonMem_smul_le' : ∀ (c : 𝕜) (x : X) (t : ℝ), 0 < t → ‖c‖ ≤ 1 → nonMem (c • x) t ≤ nonMem x t
  /-- `(IFP.12)`: for `s, t > 0`, `ν(x + y, s + t) ≤ max (ν(x, s)) (ν(y, t))`. -/
  nonMem_add_le' : ∀ x y s t, 0 < s → 0 < t → nonMem (x + y) (s + t) ≤ max (nonMem x s) (nonMem y t)
  /-- `(IFP.13)`: `ν(x, t) → 0` as `t → ∞`. -/
  tendsto_nonMem_atTop' : ∀ x, Tendsto (fun t ↦ nonMem x t) atTop (nhds 0)
  /-- `(IFP.14)`: if `∃ α ∈ (0, 1)` with `ν(x, t) < α` for all `t > 0`, then `x = 0`. -/
  eq_zero_of_forall_nonMem_lt' :
    ∀ x, (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t → nonMem x t < α) → x = 0
  /-- `(IFP.15)`: `t ↦ ν(x, t)` is left-continuous on `ℝ`. -/
  continuous_nonMem' : ∀ x t, ContinuousWithinAt (fun s ↦ nonMem x s) (Set.Iic t) t

namespace IntuitionisticFuzzyPseudoNorm

section Basic

variable {𝕜 : Type*} {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Nonnegativity of `N.mem x t`. -/
lemma mem_nonneg (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) : 0 ≤ N.mem x t :=
  N.mem_nonneg' x t

/-- Nonnegativity of `N.nonMem x t`. -/
lemma nonMem_nonneg (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) : 0 ≤ N.nonMem x t :=
  N.nonMem_nonneg' x t

/-- `(IFP.1)`: `N.mem x t + N.nonMem x t ≤ 1`. -/
lemma mem_add_nonMem_le_one (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) :
    N.mem x t + N.nonMem x t ≤ 1 :=
  N.mem_add_nonMem_le_one' x t

/-- Upper bound `N.mem x t ≤ 1`. -/
lemma mem_le_one (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) : N.mem x t ≤ 1 := by
  linarith [N.nonMem_nonneg x t, N.mem_add_nonMem_le_one x t]

/-- Upper bound `N.nonMem x t ≤ 1`. -/
lemma nonMem_le_one (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) : N.nonMem x t ≤ 1 := by
  linarith [N.mem_nonneg x t, N.mem_add_nonMem_le_one x t]

/-- View an intuitionistic fuzzy pseudo-norm as an Atanassov intuitionistic fuzzy set on `X × ℝ`. -/
def toAIFS (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) : IntuitionisticFuzzy.AIFS (X × ℝ) where
  mem p := N.mem p.1 p.2
  nonMem p := N.nonMem p.1 p.2
  mem_nonneg p := N.mem_nonneg p.1 p.2
  nonMem_nonneg p := N.nonMem_nonneg p.1 p.2
  mem_add_nonMem_le_one p := N.mem_add_nonMem_le_one p.1 p.2

@[simp]
lemma mem_toAIFS (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (p : X × ℝ) :
    N.toAIFS.mem p = N.mem p.1 p.2 := by rfl

@[simp]
lemma nonMem_toAIFS (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (p : X × ℝ) :
    N.toAIFS.nonMem p = N.nonMem p.1 p.2 := by rfl

/-- `(IFP.2)`: `N.mem x t = 0` for `t ≤ 0`. -/
lemma mem_nonpos (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) {t : ℝ} (ht : t ≤ 0) :
    N.mem x t = 0 :=
  N.mem_nonpos' x t ht

/-- `(IFP.9)`: `N.nonMem x t = 1` for `t ≤ 0`. -/
lemma nonMem_nonpos (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) {t : ℝ} (ht : t ≤ 0) :
    N.nonMem x t = 1 :=
  N.nonMem_nonpos' x t ht

/-- `(IFP.3)`: for `t > 0`, `N.mem x t = 1 ↔ x = 0`. -/
lemma mem_eq_one_iff (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) {t : ℝ} (ht : 0 < t) :
    N.mem x t = 1 ↔ x = 0 :=
  N.mem_eq_one_iff' x t ht

/-- `(IFP.10)`: for `t > 0`, `N.nonMem x t = 0 ↔ x = 0`. -/
lemma nonMem_eq_zero_iff (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) {t : ℝ} (ht : 0 < t) :
    N.nonMem x t = 0 ↔ x = 0 :=
  N.nonMem_eq_zero_iff' x t ht

/-- `N.mem 0 t = 1` for `t > 0`. -/
@[simp]
lemma mem_zero (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) {t : ℝ} (ht : 0 < t) :
    N.mem 0 t = 1 :=
  (N.mem_eq_one_iff 0 ht).mpr rfl

/-- `N.nonMem 0 t = 0` for `t > 0`. -/
@[simp]
lemma nonMem_zero (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) {t : ℝ} (ht : 0 < t) :
    N.nonMem 0 t = 0 :=
  (N.nonMem_eq_zero_iff 0 ht).mpr rfl

/-- `(IFP.4)`: balanced monotonicity of `N.mem`. -/
lemma mem_smul_ge (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) {c : 𝕜} (hc : ‖c‖ ≤ 1) (x : X)
    {t : ℝ} (ht : 0 < t) :
    N.mem x t ≤ N.mem (c • x) t :=
  N.mem_smul_ge' c x t ht hc

/-- `(IFP.11)`: balanced antitonicity of `N.nonMem`. -/
lemma nonMem_smul_le (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) {c : 𝕜} (hc : ‖c‖ ≤ 1) (x : X)
    {t : ℝ} (ht : 0 < t) :
    N.nonMem (c • x) t ≤ N.nonMem x t :=
  N.nonMem_smul_le' c x t ht hc

/-- Negation symmetry of `N.mem` for all `t : ℝ`. -/
@[simp]
lemma mem_neg (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) :
    N.mem (-x) t = N.mem x t := by
  by_cases ht : 0 < t
  · have h1 : N.mem x t ≤ N.mem (-x) t := by
      simpa [neg_one_smul] using N.mem_smul_ge (c := (-1 : 𝕜)) (by simp) x ht
    have h2 : N.mem (-x) t ≤ N.mem x t := by
      simpa [neg_one_smul] using N.mem_smul_ge (c := (-1 : 𝕜)) (by simp) (-x) ht
    exact le_antisymm h2 h1
  · push Not at ht
    rw [N.mem_nonpos (-x) ht, N.mem_nonpos x ht]

/-- Negation symmetry of `N.nonMem` for all `t : ℝ`. -/
@[simp]
lemma nonMem_neg (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) :
    N.nonMem (-x) t = N.nonMem x t := by
  by_cases ht : 0 < t
  · have h1 : N.nonMem (-x) t ≤ N.nonMem x t := by
      simpa [neg_one_smul] using N.nonMem_smul_le (c := (-1 : 𝕜)) (by simp) x ht
    have h2 : N.nonMem x t ≤ N.nonMem (-x) t := by
      simpa [neg_one_smul] using N.nonMem_smul_le (c := (-1 : 𝕜)) (by simp) (-x) ht
    exact le_antisymm h1 h2
  · push Not at ht
    rw [N.nonMem_nonpos (-x) ht, N.nonMem_nonpos x ht]

/-- `(IFP.5)`: triangle inequality for `N.mem`. -/
lemma mem_add_ge (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x y : X) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    min (N.mem x s) (N.mem y t) ≤ N.mem (x + y) (s + t) :=
  N.mem_add_ge' x y s t hs ht

/-- `(IFP.12)`: triangle inequality for `N.nonMem`. -/
lemma nonMem_add_le (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x y : X) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    N.nonMem (x + y) (s + t) ≤ max (N.nonMem x s) (N.nonMem y t) :=
  N.nonMem_add_le' x y s t hs ht

/-- `t ↦ N.mem x t` is monotone nondecreasing on `ℝ`. -/
lemma mem_monotone (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) : Monotone (N.mem x) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · by_cases hs : s ≤ 0
    · rw [N.mem_nonpos x hs]
      exact N.mem_nonneg x t
    · push Not at hs
      have hd : 0 < t - s := sub_pos.mpr hlt
      have h := N.mem_add_ge x 0 hs hd
      rw [add_zero, add_sub_cancel, N.mem_zero hd, min_eq_left (N.mem_le_one x s)] at h
      exact h

/-- `t ↦ N.nonMem x t` is antitone (monotone nonincreasing) on `ℝ`. -/
lemma nonMem_antitone (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) : Antitone (N.nonMem x) := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · by_cases hs : s ≤ 0
    · rw [N.nonMem_nonpos x hs]
      exact N.nonMem_le_one x t
    · push Not at hs
      have hd : 0 < t - s := sub_pos.mpr hlt
      have h := N.nonMem_add_le x 0 hs hd
      rw [add_zero, add_sub_cancel, N.nonMem_zero hd, max_eq_left (N.nonMem_nonneg x s)] at h
      exact h

/-- `(IFP.6)`: `N.mem x t → 1` as `t → ∞`. -/
lemma tendsto_mem_atTop (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) :
    Tendsto (fun t ↦ N.mem x t) atTop (nhds 1) :=
  N.tendsto_mem_atTop' x

/-- `(IFP.13)`: `N.nonMem x t → 0` as `t → ∞`. -/
lemma tendsto_nonMem_atTop (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) :
    Tendsto (fun t ↦ N.nonMem x t) atTop (nhds 0) :=
  N.tendsto_nonMem_atTop' x

/-- `(IFP.7)`: if `∃ α ∈ (0, 1)` such that `α < N.mem x t` for all `t > 0`, then `x = 0`. -/
lemma eq_zero_of_forall_mem_gt (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X)
    (h : ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t → α < N.mem x t) : x = 0 :=
  N.eq_zero_of_forall_mem_gt' x h

/-- `(IFP.14)`: if `∃ α ∈ (0, 1)` such that `N.nonMem x t < α` for all `t > 0`, then `x = 0`. -/
lemma eq_zero_of_forall_nonMem_lt (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X)
    (h : ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t → N.nonMem x t < α) : x = 0 :=
  N.eq_zero_of_forall_nonMem_lt' x h

/-- `(IFP.8)`: left-continuity of `t ↦ N.mem x t` at every `t : ℝ`. -/
lemma continuousWithinAt_mem_Iic (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ N.mem x s) (Set.Iic t) t :=
  N.continuous_mem' x t

/-- `(IFP.15)`: left-continuity of `t ↦ N.nonMem x t` at every `t : ℝ`. -/
lemma continuousWithinAt_nonMem_Iic (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ N.nonMem x s) (Set.Iic t) t :=
  N.continuous_nonMem' x t

end Basic

section Convergence

variable {𝕜 : Type*} {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Sequence convergence `u n → a` in an intuitionistic fuzzy pseudo-normed linear space:
for every `t > 0`, `N.mem (u n - a) t → 1` and `N.nonMem (u n - a) t → 0` as `n → ∞`. -/
def IFPNTendsto (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (u : ℕ → X) (a : X) : Prop :=
  ∀ t : ℝ, 0 < t →
    Tendsto (fun n ↦ N.mem (u n - a) t) atTop (nhds 1) ∧
    Tendsto (fun n ↦ N.nonMem (u n - a) t) atTop (nhds 0)

/-- Unfolding characterization of `IFPNTendsto`. -/
lemma ifpnTendsto_iff (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (u : ℕ → X) (a : X) :
    IFPNTendsto N u a ↔ ∀ t : ℝ, 0 < t →
      Tendsto (fun n ↦ N.mem (u n - a) t) atTop (nhds 1) ∧
      Tendsto (fun n ↦ N.nonMem (u n - a) t) atTop (nhds 0) :=
  Iff.rfl

/-- A constant sequence `n ↦ a` converges to `a`. -/
lemma ifpnTendsto_const (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (a : X) :
    IFPNTendsto N (fun _ ↦ a) a := by
  intro t ht
  simp only [sub_self, N.mem_zero ht, N.nonMem_zero ht]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Sequence convergence `u n → a` is equivalent to `u n - a → 0`. -/
lemma ifpnTendsto_sub_zero_iff (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (u : ℕ → X) (a : X) :
    IFPNTendsto N u a ↔ IFPNTendsto N (fun n ↦ u n - a) 0 := by
  simp only [ifpnTendsto_iff, sub_zero]

/-- Translation invariance of `IFPNTendsto`. -/
lemma ifpnTendsto_add_const (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (u : ℕ → X) (a c : X) :
    IFPNTendsto N (fun n ↦ u n + c) (a + c) ↔ IFPNTendsto N u a := by
  simp only [ifpnTendsto_iff, add_sub_add_right_eq_sub]

/-- Limits in an intuitionistic fuzzy pseudo-normed linear space are unique. -/
theorem ifpnTendsto_unique (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) {u : ℕ → X} {a b : X}
    (ha : IFPNTendsto N u a) (hb : IFPNTendsto N u b) : a = b := by
  suffices h0 : a - b = 0 from sub_eq_zero.mp h0
  apply N.eq_zero_of_forall_mem_gt
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun t ht ↦ ?_⟩
  have ht2 : 0 < t / 2 := half_pos ht
  have h1 := (ha (t / 2) ht2).1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have h2 := (hb (t / 2) ht2).1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hsub : a - b = (u n - b) + -(u n - a) := by abel
  have htri := N.mem_add_ge (u n - b) (-(u n - a)) ht2 ht2
  rw [← hsub, add_halves, N.mem_neg] at htri
  exact (lt_min hn2 hn1).trans_le htri

end Convergence

section AlphaPseudoNorms

variable {𝕜 : Type*} {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

private lemma mem_cut_nonempty (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {t : ℝ | 0 < t ∧ α ≤ N.mem x t}.Nonempty := by
  have hev := (N.tendsto_mem_atTop x).eventually (Ioi_mem_nhds hα.2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  refine ⟨max T 1, by positivity, le_of_lt (hT _ (le_max_left T 1))⟩

private lemma mem_cut_bddBelow (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (α : ℝ) :
    BddBelow {t : ℝ | 0 < t ∧ α ≤ N.mem x t} :=
  ⟨0, fun _ ht ↦ le_of_lt ht.1⟩

private lemma nonMem_cut_nonempty (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {t : ℝ | 0 < t ∧ N.nonMem x t ≤ α}.Nonempty := by
  have hev := (N.tendsto_nonMem_atTop x).eventually (Iio_mem_nhds hα.1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  refine ⟨max T 1, by positivity, le_of_lt (hT _ (le_max_left T 1))⟩

private lemma nonMem_cut_bddBelow (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X) (α : ℝ) :
    BddBelow {t : ℝ | 0 < t ∧ N.nonMem x t ≤ α} :=
  ⟨0, fun _ ht ↦ le_of_lt ht.1⟩

/-- The `α`-level pseudo-norm `‖x‖_α = inf {t > 0 : α ≤ N.mem x t}` for `α ∈ (0, 1)`. -/
noncomputable def alphaPseudoNorm (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : PseudoNorm 𝕜 X where
  toFun x := sInf {t : ℝ | 0 < t ∧ α ≤ N.mem x t}
  nonneg' x := le_csInf (mem_cut_nonempty N x hα) (fun _ ht ↦ le_of_lt ht.1)
  eq_zero_iff' x := by
    constructor
    · intro h0
      apply N.eq_zero_of_forall_mem_gt
      refine ⟨α / 2, ⟨half_pos hα.1, by linarith [hα.2]⟩, fun t ht ↦ ?_⟩
      have hlt : sInf {s : ℝ | 0 < s ∧ α ≤ N.mem x s} < t := by simpa [h0] using ht
      obtain ⟨s, ⟨hs0, hsα⟩, hst⟩ :=
        (csInf_lt_iff (mem_cut_bddBelow N x α) (mem_cut_nonempty N x hα)).mp hlt
      have hmon : α ≤ N.mem x t := hsα.trans (N.mem_monotone x (le_of_lt hst))
      linarith [hα.1]
    · rintro rfl
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        refine csInf_le (mem_cut_bddBelow N 0 α) ⟨hε, ?_⟩
        rw [N.mem_zero hε]
        exact le_of_lt hα.2
      · exact le_csInf (mem_cut_nonempty N 0 hα) (fun _ ht ↦ le_of_lt ht.1)
  smul_le' c x hc := by
    refine csInf_le_csInf (mem_cut_bddBelow N (c • x) α) (mem_cut_nonempty N x hα) ?_
    rintro t ⟨ht, hαt⟩
    exact ⟨ht, hαt.trans (N.mem_smul_ge hc x ht)⟩
  add_le' x y := by
    have hne_x := mem_cut_nonempty N x hα
    have hne_y := mem_cut_nonempty N y hα
    have hbdd_x := mem_cut_bddBelow N x α
    have hbdd_y := mem_cut_bddBelow N y α
    have hbdd_xy := mem_cut_bddBelow N (x + y) α
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨s, ⟨hs0, hsα⟩, hs_lt⟩ :=
      (csInf_lt_iff hbdd_x hne_x).mp (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨t, ⟨ht0, htα⟩, ht_lt⟩ :=
      (csInf_lt_iff hbdd_y hne_y).mp (lt_add_of_pos_right _ (half_pos hε))
    have hst : sInf {r : ℝ | 0 < r ∧ α ≤ N.mem (x + y) r} ≤ s + t := by
      refine csInf_le hbdd_xy ⟨add_pos hs0 ht0, ?_⟩
      exact (le_min hsα htα).trans (N.mem_add_ge x y hs0 ht0)
    linarith

lemma alphaPseudoNorm_apply (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    N.alphaPseudoNorm hα x = sInf {t : ℝ | 0 < t ∧ α ≤ N.mem x t} := by rfl

/-- The family `α ↦ N.alphaPseudoNorm hα x` is ascending in `α ∈ (0, 1)`. -/
theorem alphaPseudoNorm_monotone (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) (x : X) :
    N.alphaPseudoNorm hα₁ x ≤ N.alphaPseudoNorm hα₂ x := by
  rw [alphaPseudoNorm_apply, alphaPseudoNorm_apply]
  refine csInf_le_csInf (mem_cut_bddBelow N x α₁) (mem_cut_nonempty N x hα₂) ?_
  rintro t ⟨ht, hαt⟩
  exact ⟨ht, hle.trans hαt⟩

/-- The `α`-level non-membership pseudo-norm `‖x‖_α^* = inf {t > 0 : N.nonMem x t ≤ α}`. -/
noncomputable def coAlphaPseudoNorm (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : PseudoNorm 𝕜 X where
  toFun x := sInf {t : ℝ | 0 < t ∧ N.nonMem x t ≤ α}
  nonneg' x := le_csInf (nonMem_cut_nonempty N x hα) (fun _ ht ↦ le_of_lt ht.1)
  eq_zero_iff' x := by
    constructor
    · intro h0
      apply N.eq_zero_of_forall_nonMem_lt
      refine ⟨(α + 1) / 2, ⟨by linarith [hα.1], by linarith [hα.2]⟩, fun t ht ↦ ?_⟩
      have hlt : sInf {s : ℝ | 0 < s ∧ N.nonMem x s ≤ α} < t := by simpa [h0] using ht
      obtain ⟨s, ⟨hs0, hsα⟩, hst⟩ :=
        (csInf_lt_iff (nonMem_cut_bddBelow N x α) (nonMem_cut_nonempty N x hα)).mp hlt
      have hant : N.nonMem x t ≤ α := (N.nonMem_antitone x (le_of_lt hst)).trans hsα
      linarith [hα.2]
    · rintro rfl
      apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        refine csInf_le (nonMem_cut_bddBelow N 0 α) ⟨hε, ?_⟩
        rw [N.nonMem_zero hε]
        exact le_of_lt hα.1
      · exact le_csInf (nonMem_cut_nonempty N 0 hα) (fun _ ht ↦ le_of_lt ht.1)
  smul_le' c x hc := by
    refine csInf_le_csInf (nonMem_cut_bddBelow N (c • x) α) (nonMem_cut_nonempty N x hα) ?_
    rintro t ⟨ht, hαt⟩
    exact ⟨ht, (N.nonMem_smul_le hc x ht).trans hαt⟩
  add_le' x y := by
    have hne_x := nonMem_cut_nonempty N x hα
    have hne_y := nonMem_cut_nonempty N y hα
    have hbdd_x := nonMem_cut_bddBelow N x α
    have hbdd_y := nonMem_cut_bddBelow N y α
    have hbdd_xy := nonMem_cut_bddBelow N (x + y) α
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨s, ⟨hs0, hsα⟩, hs_lt⟩ :=
      (csInf_lt_iff hbdd_x hne_x).mp (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨t, ⟨ht0, htα⟩, ht_lt⟩ :=
      (csInf_lt_iff hbdd_y hne_y).mp (lt_add_of_pos_right _ (half_pos hε))
    have hst : sInf {r : ℝ | 0 < r ∧ N.nonMem (x + y) r ≤ α} ≤ s + t := by
      refine csInf_le hbdd_xy ⟨add_pos hs0 ht0, ?_⟩
      exact (N.nonMem_add_le x y hs0 ht0).trans (max_le hsα htα)
    linarith

lemma coAlphaPseudoNorm_apply (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    N.coAlphaPseudoNorm hα x = sInf {t : ℝ | 0 < t ∧ N.nonMem x t ≤ α} := by rfl

/-- The family `α ↦ N.coAlphaPseudoNorm hα x` is antitone (descending) in `α ∈ (0, 1)`. -/
theorem coAlphaPseudoNorm_antitone (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) (x : X) :
    N.coAlphaPseudoNorm hα₂ x ≤ N.coAlphaPseudoNorm hα₁ x := by
  rw [coAlphaPseudoNorm_apply, coAlphaPseudoNorm_apply]
  refine csInf_le_csInf (nonMem_cut_bddBelow N x α₂) (nonMem_cut_nonempty N x hα₁) ?_
  rintro t ⟨ht, hαt⟩
  exact ⟨ht, hαt.trans hle⟩

/-- Left-continuity `(IFP.8)` implies `N.alphaPseudoNorm hα x < t` when `α < N.mem x t`
(`t > 0`). -/
theorem alphaPseudoNorm_lt_of_lt (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) {t : ℝ} (ht : 0 < t)
    (hgt : α < N.mem x t) :
    N.alphaPseudoNorm hα x < t := by
  rw [alphaPseudoNorm_apply]
  have hev := (N.continuousWithinAt_mem_Iic x t).tendsto.eventually (Ioi_mem_nhds hgt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set s := max (t / 2) (t - δ / 2)
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ht) (le_max_left _ _)
  have hst : s < t := max_lt (half_lt_self ht) (by linarith)
  have hdist : dist s t < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
    have : t - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hsα : α < N.mem x s := hball hdist (le_of_lt hst)
  exact lt_of_le_of_lt (csInf_le (mem_cut_bddBelow N x α) ⟨hs0, le_of_lt hsα⟩) hst

/-- If `N.alphaPseudoNorm hα x < t`, then `α ≤ N.mem x t`. -/
theorem le_mem_of_alphaPseudoNorm_lt (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) {t : ℝ}
    (hlt : N.alphaPseudoNorm hα x < t) :
    α ≤ N.mem x t := by
  rw [alphaPseudoNorm_apply] at hlt
  obtain ⟨s, ⟨_, hsα⟩, hst⟩ :=
    (csInf_lt_iff (mem_cut_bddBelow N x α) (mem_cut_nonempty N x hα)).mp hlt
  exact hsα.trans (N.mem_monotone x (le_of_lt hst))

/-- Left-continuity `(IFP.15)` implies `N.coAlphaPseudoNorm hα x < t` whenever `N.nonMem x t < α`
(`t > 0`). -/
theorem coAlphaPseudoNorm_lt_of_gt (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) {t : ℝ} (ht : 0 < t)
    (hlt : N.nonMem x t < α) :
    N.coAlphaPseudoNorm hα x < t := by
  rw [coAlphaPseudoNorm_apply]
  have hev := (N.continuousWithinAt_nonMem_Iic x t).tendsto.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set s := max (t / 2) (t - δ / 2)
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ht) (le_max_left _ _)
  have hst : s < t := max_lt (half_lt_self ht) (by linarith)
  have hdist : dist s t < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
    have : t - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hsα : N.nonMem x s < α := hball hdist (le_of_lt hst)
  exact lt_of_le_of_lt (csInf_le (nonMem_cut_bddBelow N x α) ⟨hs0, le_of_lt hsα⟩) hst

/-- If `N.coAlphaPseudoNorm hα x < t`, then `N.nonMem x t ≤ α`. -/
theorem nonMem_le_of_coAlphaPseudoNorm_lt (N : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) {t : ℝ}
    (hlt : N.coAlphaPseudoNorm hα x < t) :
    N.nonMem x t ≤ α := by
  rw [coAlphaPseudoNorm_apply] at hlt
  obtain ⟨s, ⟨_, hsα⟩, hst⟩ :=
    (csInf_lt_iff (nonMem_cut_bddBelow N x α) (nonMem_cut_nonempty N x hα)).mp hlt
  exact (N.nonMem_antitone x (le_of_lt hst)).trans hsα

/-- Exact level-set reconstruction of `N.mem x t` for `t > 0` from the ascending family
`N.alphaPseudoNorm`. -/
theorem mem_eq_sSup_alphaPseudoNorm (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X)
    {t : ℝ} (ht : 0 < t) :
    sSup (insert (0 : ℝ) {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1,
      N.alphaPseudoNorm hα x < t}) = N.mem x t := by
  set S := insert (0 : ℝ) {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1, N.alphaPseudoNorm hα x < t}
  have hne : S.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro α (rfl | ⟨hα, _⟩)
    · exact zero_le_one
    · exact le_of_lt hα.2
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro α (rfl | ⟨hα, hlt⟩)
    · exact N.mem_nonneg x t
    · exact N.le_mem_of_alphaPseudoNorm_lt hα x hlt
  · rcases eq_or_lt_of_le (N.mem_nonneg x t) with h0 | hpos
    · rw [← h0]
      exact le_csSup hbdd (Set.mem_insert _ _)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set α := max (N.mem x t / 2) (N.mem x t - ε)
      have hα0 : 0 < α := lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
      have hα_lt : α < N.mem x t := max_lt (half_lt_self hpos) (by linarith)
      have hα1 : α < 1 := hα_lt.trans_le (N.mem_le_one x t)
      have hαS : α ∈ S :=
        Set.mem_insert_of_mem _ ⟨⟨hα0, hα1⟩, N.alphaPseudoNorm_lt_of_lt ⟨hα0, hα1⟩ x ht hα_lt⟩
      have hle_sup : α ≤ sSup S := le_csSup hbdd hαS
      have hsub : N.mem x t - ε ≤ α := le_max_right _ _
      linarith

/-- Exact level-set reconstruction of `N.nonMem x t` for `t > 0` from the descending family
`N.coAlphaPseudoNorm`. -/
theorem nonMem_eq_sInf_coAlphaPseudoNorm (N : IntuitionisticFuzzyPseudoNorm 𝕜 X) (x : X)
    {t : ℝ} (ht : 0 < t) :
    sInf (insert (1 : ℝ) {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1,
      N.coAlphaPseudoNorm hα x < t}) = N.nonMem x t := by
  set S := insert (1 : ℝ) {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1, N.coAlphaPseudoNorm hα x < t}
  have hne : S.Nonempty := ⟨1, Set.mem_insert _ _⟩
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro α (rfl | ⟨hα, _⟩)
    · exact zero_le_one
    · exact le_of_lt hα.1
  apply le_antisymm
  · rcases eq_or_lt_of_le (N.nonMem_le_one x t) with h1 | hlt1
    · rw [h1]
      exact csInf_le hbdd (Set.mem_insert _ _)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set α := min ((N.nonMem x t + 1) / 2) (N.nonMem x t + ε)
      have hα_gt : N.nonMem x t < α := lt_min (by linarith) (by linarith)
      have hα0 : 0 < α := (N.nonMem_nonneg x t).trans_lt hα_gt
      have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hαS : α ∈ S :=
        Set.mem_insert_of_mem _ ⟨⟨hα0, hα1⟩, N.coAlphaPseudoNorm_lt_of_gt ⟨hα0, hα1⟩ x ht hα_gt⟩
      have hinf_le : sInf S ≤ α := csInf_le hbdd hαS
      have hadd : α ≤ N.nonMem x t + ε := min_le_right _ _
      linarith
  · refine le_csInf hne ?_
    rintro α (rfl | ⟨hα, hlt⟩)
    · exact N.nonMem_le_one x t
    · exact N.nonMem_le_of_coAlphaPseudoNorm_lt hα x hlt

end AlphaPseudoNorms

section Constructions

variable {𝕜 : Type*} {X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]

private lemma div_add_pseudoNorm_le_one {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hba : b ≤ a) :
    t / (t + a) + b / (t + b) ≤ 1 := by
  have hta : 0 < t + a := by linarith
  have htb : 0 < t + b := by linarith
  have h1 : b / (t + b) ≤ a / (t + a) := by
    rw [div_le_div_iff₀ htb hta]
    nlinarith
  have h2 : t / (t + a) + a / (t + a) = 1 := by
    rw [← add_div, div_self (ne_of_gt hta)]
  linarith

private lemma div_self_add_mem_triangle {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < s) (ht : 0 < t) (hcab : c ≤ a + b) :
    min (s / (s + a)) (t / (t + b)) ≤ (s + t) / (s + t + c) := by
  have h1 : (s + t) / (s + t + (a + b)) ≤ (s + t) / (s + t + c) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : min (s / (s + a)) (t / (t + b)) ≤ (s + t) / (s + t + (a + b)) := by
    rw [min_le_iff]
    by_cases hcross : s * b ≤ t * a
    · left
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · right
      push Not at hcross
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  exact h2.trans h1

private lemma div_self_add_nonMem_triangle {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < s) (ht : 0 < t) (hcab : c ≤ a + b) :
    c / (s + t + c) ≤ max (a / (s + a)) (b / (t + b)) := by
  have h1 : c / (s + t + c) ≤ (a + b) / (s + t + (a + b)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : (a + b) / (s + t + (a + b)) ≤ max (a / (s + a)) (b / (t + b)) := by
    rw [le_max_iff]
    by_cases hcross : a * t ≤ b * s
    · right
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · left
      push Not at hcross
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  exact h1.trans h2

/-- Standard rational intuitionistic fuzzy pseudo-norm induced by a pair of pseudo-norms
`p₂ ≤ p₁`: `μ(x, t) = t / (t + p₁ x)` and `ν(x, t) = p₂ x / (t + p₂ x)` for `t > 0`. -/
noncomputable def ofPseudoNormPair (p₁ p₂ : PseudoNorm 𝕜 X) (hle : ∀ x, p₂ x ≤ p₁ x) :
    IntuitionisticFuzzyPseudoNorm 𝕜 X where
  mem x t := if 0 < t then t / (t + p₁ x) else 0
  nonMem x t := if 0 < t then p₂ x / (t + p₂ x) else 1
  mem_nonneg' x t := by
    split_ifs with ht
    · exact div_nonneg (le_of_lt ht) (by linarith [p₁.nonneg x])
    · exact le_rfl
  nonMem_nonneg' x t := by
    split_ifs with ht
    · exact div_nonneg (p₂.nonneg x) (by linarith [p₂.nonneg x])
    · exact zero_le_one
  mem_add_nonMem_le_one' x t := by
    split_ifs with ht
    · exact div_add_pseudoNorm_le_one (p₁.nonneg x) (p₂.nonneg x) ht (hle x)
    · norm_num
  mem_nonpos' x t ht := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)
  mem_eq_one_iff' x t ht := by
    simp only [ht, ↓reduceIte]
    have hden : 0 < t + p₁ x := by linarith [p₁.nonneg x]
    rw [div_eq_one_iff_eq (ne_of_gt hden)]
    constructor
    · intro h
      have h0 : p₁ x = 0 := by linarith
      exact (p₁.eq_zero_iff x).mp h0
    · rintro rfl
      simp
  mem_smul_ge' c x t ht hc := by
    simp only [ht, ↓reduceIte]
    have hsm := p₁.smul_le hc x
    rw [div_le_div_iff₀ (by linarith [p₁.nonneg x]) (by linarith [p₁.nonneg (c • x)])]
    nlinarith [p₁.nonneg (c • x)]
  mem_add_ge' x y s t hs ht := by
    simp only [hs, ht, add_pos hs ht, ↓reduceIte]
    exact div_self_add_mem_triangle (p₁.nonneg x) (p₁.nonneg y) (p₁.nonneg (x + y)) hs ht
      (p₁.add_le x y)
  tendsto_mem_atTop' x := by
    have hlim : Tendsto (fun t : ℝ ↦ 1 - p₁ x / (t + p₁ x)) atTop (nhds 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ p₁ x / (t + p₁ x)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [ht, ↓reduceIte]
    have hden : t + p₁ x ≠ 0 := by linarith [p₁.nonneg x]
    field_simp
    ring
  eq_zero_of_forall_mem_gt' x := by
    rintro ⟨α, ⟨hα0, _⟩, hall⟩
    by_contra hx
    have hp : 0 < p₁ x := p₁.pos_of_ne_zero hx
    have hpos : 0 < α * p₁ x := mul_pos hα0 hp
    have hlt := hall (α * p₁ x / 2) (by positivity)
    simp only [show 0 < α * p₁ x / 2 by positivity, ↓reduceIte] at hlt
    rw [lt_div_iff₀ (by linarith)] at hlt
    nlinarith
  continuous_mem' x t := by
    by_cases ht : 0 < t
    · have hcont : ContinuousAt (fun s : ℝ ↦ s / (s + p₁ x)) t :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith [p₁.nonneg x])
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [ht])
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht)] with s hs
      simp [hs]
    · push Not at ht
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun s hs ↦ by simp [not_lt.mpr (hs.trans ht)]) ?_
      simp [not_lt.mpr ht]
  nonMem_nonpos' x t ht := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)
  nonMem_eq_zero_iff' x t ht := by
    simp only [ht, ↓reduceIte]
    have hden : 0 < t + p₂ x := by linarith [p₂.nonneg x]
    rw [div_eq_zero_iff, p₂.eq_zero_iff]
    exact or_iff_left (ne_of_gt hden)
  nonMem_smul_le' c x t ht hc := by
    simp only [ht, ↓reduceIte]
    have hsm := p₂.smul_le hc x
    rw [div_le_div_iff₀ (by linarith [p₂.nonneg (c • x)]) (by linarith [p₂.nonneg x])]
    nlinarith
  nonMem_add_le' x y s t hs ht := by
    simp only [hs, ht, add_pos hs ht, ↓reduceIte]
    exact div_self_add_nonMem_triangle (p₂.nonneg x) (p₂.nonneg y) (p₂.nonneg (x + y)) hs ht
      (p₂.add_le x y)
  tendsto_nonMem_atTop' x := by
    have h0 : Tendsto (fun t : ℝ ↦ p₂ x / (t + p₂ x)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [ht]
  eq_zero_of_forall_nonMem_lt' x := by
    rintro ⟨α, ⟨_, hα1⟩, hall⟩
    by_contra hx
    have hp : 0 < p₂ x := p₂.pos_of_ne_zero hx
    have h1a : 0 < 1 - α := sub_pos.mpr hα1
    have hpos : 0 < (1 - α) * p₂ x := mul_pos h1a hp
    have hlt := hall ((1 - α) * p₂ x / 2) (by positivity)
    simp only [show 0 < (1 - α) * p₂ x / 2 by positivity, ↓reduceIte] at hlt
    rw [div_lt_iff₀ (by linarith)] at hlt
    nlinarith
  continuous_nonMem' x t := by
    by_cases ht : 0 < t
    · have hcont : ContinuousAt (fun s : ℝ ↦ p₂ x / (s + p₂ x)) t :=
        continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith [p₂.nonneg x])
      refine (hcont.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [ht])
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht)] with s hs
      simp [hs]
    · push Not at ht
      refine (continuousWithinAt_const (b := (1 : ℝ))).congr
        (fun s hs ↦ by simp [not_lt.mpr (hs.trans ht)]) ?_
      simp [not_lt.mpr ht]

@[simp]
lemma mem_ofPseudoNormPair_of_pos (p₁ p₂ : PseudoNorm 𝕜 X) (hle : ∀ x, p₂ x ≤ p₁ x)
    (x : X) {t : ℝ} (ht : 0 < t) :
    (ofPseudoNormPair p₁ p₂ hle).mem x t = t / (t + p₁ x) := by
  change (if 0 < t then t / (t + p₁ x) else 0) = _
  simp [ht]

@[simp]
lemma nonMem_ofPseudoNormPair_of_pos (p₁ p₂ : PseudoNorm 𝕜 X) (hle : ∀ x, p₂ x ≤ p₁ x)
    (x : X) {t : ℝ} (ht : 0 < t) :
    (ofPseudoNormPair p₁ p₂ hle).nonMem x t = p₂ x / (t + p₂ x) := by
  change (if 0 < t then p₂ x / (t + p₂ x) else 1) = _
  simp [ht]

/-- Standard rational intuitionistic fuzzy pseudo-norm induced by a single pseudo-norm `p`:
`μ(x, t) = t / (t + p x)` and `ν(x, t) = p x / (t + p x)` for `t > 0`. -/
noncomputable def ofPseudoNorm (p : PseudoNorm 𝕜 X) : IntuitionisticFuzzyPseudoNorm 𝕜 X :=
  ofPseudoNormPair p p (fun _ ↦ le_rfl)

@[simp]
lemma mem_ofPseudoNorm_of_pos (p : PseudoNorm 𝕜 X) (x : X) {t : ℝ} (ht : 0 < t) :
    (ofPseudoNorm p).mem x t = t / (t + p x) :=
  mem_ofPseudoNormPair_of_pos p p (fun _ ↦ le_rfl) x ht

@[simp]
lemma nonMem_ofPseudoNorm_of_pos (p : PseudoNorm 𝕜 X) (x : X) {t : ℝ} (ht : 0 < t) :
    (ofPseudoNorm p).nonMem x t = p x / (t + p x) :=
  nonMem_ofPseudoNormPair_of_pos p p (fun _ ↦ le_rfl) x ht

end Constructions

end IntuitionisticFuzzyPseudoNorm
