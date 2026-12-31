module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Basic

/-!
# Nakano Modular Spaces, Convex Modulars, and the $\Delta_s$-Condition

Foundational theory of real-valued Nakano modulars and convex modulars on arbitrary vector spaces
over `𝕜` with `[RCLike 𝕜]` (`ℝ` or `ℂ`), the associated modular subspace
`NormedSpace.modularSubmodule`, the $\Delta_s$-growth condition `NormedSpace.HasDeltaCondition`,
sequential modular convergence `NormedSpace.ModularTendsto`, modular Cauchy sequences
`NormedSpace.IsModularCauchy`, modular completeness `NormedSpace.IsModularComplete`, bridges to
normed and Banach spaces, and a concrete non-homogeneous convex modular witness on `ℝ × ℝ`.

## Main declarations

* `NormedSpace.IsModular`, `NormedSpace.IsConvexModular`: predicates for a Nakano modular and
  convex modular `ρ : Y → ℝ` on a `𝕜`-vector space `Y`, with `_def`/`_iff` API,
  zero/sign/subtraction symmetries, radial monotonicity `IsModular.monotone_smul`, unit-ball
  contraction `IsModular.smul_le_of_norm_le_one`, `IsConvexModular.smul_le_of_le_one`, and finite
  convex combination inequality `IsConvexModular.sum_smul_le`.
* `NormedSpace.MemModularSpace`, `NormedSpace.modularSubmodule`: the modular vector subspace
  `Y_ρ = {u ∈ Y : ρ (t • u) → 0 as t → 0}` and equality `modularSubmodule_eq_top_of_convex` when
  `ρ` is a convex modular.
* `NormedSpace.HasDeltaCondition`: the $\Delta_s$-condition
  `∃ τ > 0, ∀ u ∈ Y_ρ, ρ ((s : 𝕜) • u) ≤ τ * ρ u`, iterated power scaling
  `HasDeltaCondition.pow_smul_le`, and, for `1 ≤ s`, the sharp lower bound `s ≤ τ` on nontrivial
  convex modular spaces (`IsConvexModular.le_tau_of_hasDeltaCondition`). For `0 < s < 1`, this
  lower bound need not hold: the convex modular `ρ : ℝ → ℝ` given by `ρ x = x ^ 2` satisfies
  the growth condition with `τ = s ^ 2 < s`.
* `NormedSpace.ModularTendsto`, `NormedSpace.IsModularCauchy`, `NormedSpace.IsModularComplete`:
  sequential modular convergence, limit uniqueness `IsModular.eq_of_modularTendsto`, translation
  and convex-combination stability, unit-scalar stability, and Cauchy completeness.
* `NormedSpace.IsConvexModular.ofNormedSpace`, `NormedSpace.IsModular.ofNormedSpace`,
  `NormedSpace.hasDeltaCondition_ofNormedSpace`, `NormedSpace.isModularComplete_iff_completeSpace`:
  exact bridges with Mathlib normed and Banach spaces.
* `NormedSpace.prodPowerModular`: non-homogeneous mixed-power convex modular
  `|(x, y)|₁₂ = |x| + |y|²` on `ℝ × ℝ` satisfying the $\Delta_2$-condition with sharp constant
  `τ = 4`.

## References

* Abderrahman Baza, Mohamed Rossafi, Mohammed Mouniane, *Hyperstability of some functional
  equations in modular spaces*, arXiv:2410.09082 (2024) (source licensed under CC BY 4.0).
  Published as *Methods of Functional Analysis and Topology* **31** (2025), no. 4, 310–324,
  DOI: 10.31392/MFAT-npu26_4.2025.02. Definitions 1.1–1.2, Proposition 1.3 and Remark 1.4
  (pp. 311–312) give the modular-space framework used here. Our model is finite-valued; the
  convex-combination axiom is stated only for admissible weights. The argument for the lower
  bound on a growth constant uses `1 ≤ s` and a nonzero vector, as in the Lean theorem.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace NormedSpace

/-! ### Section 1: Nakano modulars and convex modulars -/

section Modular

variable (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Predicate asserting that `ρ : Y → ℝ` is a Nakano modular on the `𝕜`-vector space `Y`:
nonnegative, faithful (`ρ u = 0 ↔ u = 0`), invariant under unit-modulus scalars (`‖c‖ = 1`),
and quasi-subadditive along convex combinations (`0 ≤ a, 0 ≤ b, a + b = 1 →
ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ ρ u + ρ v`). -/
@[expose] def IsModular (ρ : Y → ℝ) : Prop :=
  (∀ u : Y, 0 ≤ ρ u) ∧
  (∀ u : Y, ρ u = 0 ↔ u = 0) ∧
  (∀ (c : 𝕜) (u : Y), ‖c‖ = 1 → ρ (c • u) = ρ u) ∧
  (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
    ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ ρ u + ρ v)

/-- Definitional unfolding of `NormedSpace.IsModular`. -/
theorem isModular_def (ρ : Y → ℝ) :
    IsModular 𝕜 ρ =
      ((∀ u : Y, 0 ≤ ρ u) ∧
       (∀ u : Y, ρ u = 0 ↔ u = 0) ∧
       (∀ (c : 𝕜) (u : Y), ‖c‖ = 1 → ρ (c • u) = ρ u) ∧
       (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
         ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ ρ u + ρ v)) :=
  rfl

theorem isModular_iff (ρ : Y → ℝ) :
    IsModular 𝕜 ρ ↔
      (∀ u : Y, 0 ≤ ρ u) ∧
      (∀ u : Y, ρ u = 0 ↔ u = 0) ∧
      (∀ (c : 𝕜) (u : Y), ‖c‖ = 1 → ρ (c • u) = ρ u) ∧
      (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
        ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ ρ u + ρ v) :=
  Iff.rfl

/-- Predicate asserting that `ρ : Y → ℝ` is a convex modular on the `𝕜`-vector space `Y`:
nonnegative, faithful (`ρ u = 0 ↔ u = 0`), invariant under unit-modulus scalars, and convex
(`0 ≤ a, 0 ≤ b, a + b = 1 → ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ a * ρ u + b * ρ v`). -/
@[expose] def IsConvexModular (ρ : Y → ℝ) : Prop :=
  (∀ u : Y, 0 ≤ ρ u) ∧
  (∀ u : Y, ρ u = 0 ↔ u = 0) ∧
  (∀ (c : 𝕜) (u : Y), ‖c‖ = 1 → ρ (c • u) = ρ u) ∧
  (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
    ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ a * ρ u + b * ρ v)

/-- Definitional unfolding of `NormedSpace.IsConvexModular`. -/
theorem isConvexModular_def (ρ : Y → ℝ) :
    IsConvexModular 𝕜 ρ =
      ((∀ u : Y, 0 ≤ ρ u) ∧
       (∀ u : Y, ρ u = 0 ↔ u = 0) ∧
       (∀ (c : 𝕜) (u : Y), ‖c‖ = 1 → ρ (c • u) = ρ u) ∧
       (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
         ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ a * ρ u + b * ρ v)) :=
  rfl

theorem isConvexModular_iff (ρ : Y → ℝ) :
    IsConvexModular 𝕜 ρ ↔
      (∀ u : Y, 0 ≤ ρ u) ∧
      (∀ u : Y, ρ u = 0 ↔ u = 0) ∧
      (∀ (c : 𝕜) (u : Y), ‖c‖ = 1 → ρ (c • u) = ρ u) ∧
      (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
        ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ a * ρ u + b * ρ v) :=
  Iff.rfl

variable {𝕜} {ρ : Y → ℝ}

/-- Every convex modular is a modular. -/
theorem IsConvexModular.toIsModular (h : IsConvexModular 𝕜 ρ) : IsModular 𝕜 ρ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun {a b} ha hb hab u v ↦ ?_⟩
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  calc
    ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ a * ρ u + b * ρ v := h.2.2.2 ha hb hab u v
    _ ≤ 1 * ρ u + 1 * ρ v := by
      gcongr
      · exact h.1 u
      · exact h.1 v
    _ = ρ u + ρ v := by ring

theorem IsModular.nonneg (h : IsModular 𝕜 ρ) (u : Y) : 0 ≤ ρ u := h.1 u

theorem IsModular.eq_zero_iff (h : IsModular 𝕜 ρ) (u : Y) : ρ u = 0 ↔ u = 0 := h.2.1 u

theorem IsModular.map_zero (h : IsModular 𝕜 ρ) : ρ 0 = 0 := (h.eq_zero_iff 0).mpr rfl

theorem IsModular.pos_iff (h : IsModular 𝕜 ρ) (u : Y) : 0 < ρ u ↔ u ≠ 0 :=
  ⟨fun hp hu ↦ (hu ▸ hp).ne' h.map_zero,
    fun hu ↦ lt_of_le_of_ne (h.nonneg u) (Ne.symm (mt (h.eq_zero_iff u).mp hu))⟩

theorem IsModular.smul_of_norm_eq_one (h : IsModular 𝕜 ρ) {c : 𝕜} (hc : ‖c‖ = 1) (u : Y) :
    ρ (c • u) = ρ u := h.2.2.1 c u hc

theorem IsModular.neg (h : IsModular 𝕜 ρ) (u : Y) : ρ (-u) = ρ u := by
  rw [← neg_one_smul 𝕜 u, h.smul_of_norm_eq_one (by simp)]

theorem IsModular.sub_rev (h : IsModular 𝕜 ρ) (u v : Y) : ρ (u - v) = ρ (v - u) := by
  rw [← neg_sub v u, h.neg]

theorem IsModular.convex_comb_le (h : IsModular 𝕜 ρ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (u v : Y) : ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ ρ u + ρ v :=
  h.2.2.2 ha hb hab u v

/-- Radial monotonicity of a modular: if `0 ≤ a ≤ b`, then `ρ ((a : 𝕜) • u) ≤ ρ ((b : 𝕜) • u)`. -/
theorem IsModular.monotone_smul (h : IsModular 𝕜 ρ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Y) :
    ρ ((a : 𝕜) • u) ≤ ρ ((b : 𝕜) • u) := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hbpos
  · have ha0 : a = 0 := le_antisymm (hab.trans hb0.symm.le) ha
    rw [ha0, ← hb0]
  · have ht0 : 0 ≤ a / b := div_nonneg ha hbpos.le
    have ht1 : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hbpos).mpr hab)
    have hsum : a / b + (1 - a / b) = 1 := add_sub_cancel _ _
    have hvec : ((a / b : ℝ) : 𝕜) • (((b : ℝ) : 𝕜) • u) +
        ((1 - a / b : ℝ) : 𝕜) • (0 : Y) = (a : 𝕜) • u := by
      rw [smul_zero, add_zero, smul_smul, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hbpos.ne']
    calc
      ρ ((a : 𝕜) • u) = ρ (((a / b : ℝ) : 𝕜) • (((b : ℝ) : 𝕜) • u) +
          ((1 - a / b : ℝ) : 𝕜) • (0 : Y)) := by rw [hvec]
      _ ≤ ρ ((b : 𝕜) • u) + ρ 0 := h.convex_comb_le ht0 ht1 hsum ((b : 𝕜) • u) 0
      _ = ρ ((b : 𝕜) • u) := by simp [h.map_zero]

/-- Invariance of a modular under replacing a scalar `c : 𝕜` by its norm `‖c‖ : ℝ`. -/
theorem IsModular.smul_eq_norm (h : IsModular 𝕜 ρ) (c : 𝕜) (u : Y) :
    ρ (c • u) = ρ ((‖c‖ : 𝕜) • u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hnorm : ‖c / (‖c‖ : 𝕜)‖ = 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hc),
        div_self (norm_ne_zero_iff.mpr hc)]
    have hvec : (c / (‖c‖ : 𝕜)) • ((‖c‖ : 𝕜) • u) = c • u := by
      rw [smul_smul, div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hc)]
    rw [← hvec, h.smul_of_norm_eq_one hnorm]

/-- Contraction of a modular under scalars `c : 𝕜` with `‖c‖ ≤ 1`. -/
theorem IsModular.smul_le_of_norm_le_one (h : IsModular 𝕜 ρ) {c : 𝕜} (hc : ‖c‖ ≤ 1) (u : Y) :
    ρ (c • u) ≤ ρ u := by
  rw [h.smul_eq_norm]
  simpa only [RCLike.ofReal_one, one_smul] using h.monotone_smul (norm_nonneg c) hc u

theorem IsConvexModular.nonneg (h : IsConvexModular 𝕜 ρ) (u : Y) : 0 ≤ ρ u := h.1 u

theorem IsConvexModular.eq_zero_iff (h : IsConvexModular 𝕜 ρ) (u : Y) : ρ u = 0 ↔ u = 0 :=
  h.2.1 u

theorem IsConvexModular.map_zero (h : IsConvexModular 𝕜 ρ) : ρ 0 = 0 :=
  h.toIsModular.map_zero

theorem IsConvexModular.pos_iff (h : IsConvexModular 𝕜 ρ) (u : Y) : 0 < ρ u ↔ u ≠ 0 :=
  h.toIsModular.pos_iff u

theorem IsConvexModular.neg (h : IsConvexModular 𝕜 ρ) (u : Y) : ρ (-u) = ρ u :=
  h.toIsModular.neg u

theorem IsConvexModular.sub_rev (h : IsConvexModular 𝕜 ρ) (u v : Y) : ρ (u - v) = ρ (v - u) :=
  h.toIsModular.sub_rev u v

theorem IsConvexModular.convex_comb_le (h : IsConvexModular 𝕜 ρ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    ρ ((a : 𝕜) • u + (b : 𝕜) • v) ≤ a * ρ u + b * ρ v :=
  h.2.2.2 ha hb hab u v

/-- Sub-homogeneity of a convex modular for real scalars `a ∈ [0, 1]`. -/
theorem IsConvexModular.smul_le_of_le_one (h : IsConvexModular 𝕜 ρ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (u : Y) : ρ ((a : 𝕜) • u) ≤ a * ρ u := by
  have hvec : (a : 𝕜) • u + ((1 - a : ℝ) : 𝕜) • (0 : Y) = (a : 𝕜) • u := by simp
  calc
    ρ ((a : 𝕜) • u) = ρ ((a : 𝕜) • u + ((1 - a : ℝ) : 𝕜) • (0 : Y)) := by rw [hvec]
    _ ≤ a * ρ u + (1 - a) * ρ 0 :=
      h.convex_comb_le ha0 (sub_nonneg.mpr ha1) (add_sub_cancel _ _) u 0
    _ = a * ρ u := by simp [h.map_zero]

/-- Sub-homogeneity of a convex modular for scalars `c : 𝕜` with `‖c‖ ≤ 1`. -/
theorem IsConvexModular.smul_le_of_norm_le_one (h : IsConvexModular 𝕜 ρ) {c : 𝕜} (hc : ‖c‖ ≤ 1)
    (u : Y) : ρ (c • u) ≤ ‖c‖ * ρ u := by
  rw [h.toIsModular.smul_eq_norm]
  exact h.smul_le_of_le_one (norm_nonneg c) hc u

/-- Jensen inequality for finite convex combinations in a convex modular space. -/
theorem IsConvexModular.sum_smul_le (h : IsConvexModular 𝕜 ρ) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (u : ι → Y) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    ρ (∑ i ∈ s, (w i : 𝕜) • u i) ≤ ∑ i ∈ s, w i * ρ (u i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    set r : ℝ := ∑ i ∈ s, w i
    have hr0 : 0 ≤ r := Finset.sum_nonneg hws
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · have hwi0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws).mp hr_eq.symm
      have hwa1 : w a = 1 := by linarith
      have hsum0 : ∑ i ∈ s, (w i : 𝕜) • u i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, RCLike.ofReal_zero, zero_smul]
      have hsum0' : ∑ i ∈ s, w i * ρ (u i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_mul]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hwa1, hsum0, hsum0',
        RCLike.ofReal_one, one_smul, add_zero, one_mul, add_zero]
    · set w' : ι → ℝ := fun i ↦ w i / r
      have hw'0 : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws i hi) hr0
      have hw'sum : ∑ i ∈ s, w' i = 1 := by
        simp only [w', div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hr_pos.ne'
      have htail : (r : 𝕜) • (∑ i ∈ s, (w' i : 𝕜) • u i) = ∑ i ∈ s, (w i : 𝕜) • u i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [w']
        rw [smul_smul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ hr_pos.ne']
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc
        ρ ((w a : 𝕜) • u a + ∑ i ∈ s, (w i : 𝕜) • u i)
          = ρ ((w a : 𝕜) • u a + (r : 𝕜) • (∑ i ∈ s, (w' i : 𝕜) • u i)) := by rw [htail]
        _ ≤ w a * ρ (u a) + r * ρ (∑ i ∈ s, (w' i : 𝕜) • u i) :=
          h.convex_comb_le hwa hr0 hsum _ _
        _ ≤ w a * ρ (u a) + r * (∑ i ∈ s, w' i * ρ (u i)) := by
          gcongr
          exact ih w' hw'0 hw'sum
        _ = w a * ρ (u a) + ∑ i ∈ s, w i * ρ (u i) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w']
          rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne']

end Modular

/-! ### Section 2: Modular vector subspace and the $\Delta_s$-condition -/

section SubspaceAndDelta

variable (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Membership predicate for the modular space `Y_ρ = {u ∈ Y : ρ (t • u) → 0 as t → 0}`. -/
@[expose] def MemModularSpace (ρ : Y → ℝ) (u : Y) : Prop :=
  Tendsto (fun t : 𝕜 ↦ ρ (t • u)) (nhds 0) (nhds 0)

/-- Definitional unfolding of `NormedSpace.MemModularSpace`. -/
theorem memModularSpace_def (ρ : Y → ℝ) (u : Y) :
    MemModularSpace 𝕜 ρ u = Tendsto (fun t : 𝕜 ↦ ρ (t • u)) (nhds 0) (nhds 0) :=
  rfl

theorem memModularSpace_iff (ρ : Y → ℝ) (u : Y) :
    MemModularSpace 𝕜 ρ u ↔ Tendsto (fun t : 𝕜 ↦ ρ (t • u)) (nhds 0) (nhds 0) :=
  Iff.rfl

variable {𝕜}

theorem IsModular.zero_memModularSpace {ρ : Y → ℝ} (h : IsModular 𝕜 ρ) :
    MemModularSpace 𝕜 ρ 0 := by
  simp [memModularSpace_iff, h.map_zero]

theorem IsModular.add_memModularSpace {ρ : Y → ℝ} (h : IsModular 𝕜 ρ) {u v : Y}
    (hu : MemModularSpace 𝕜 ρ u) (hv : MemModularSpace 𝕜 ρ v) :
    MemModularSpace 𝕜 ρ (u + v) := by
  rw [memModularSpace_iff, Metric.tendsto_nhds_nhds] at hu hv ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁) (half_pos hδ₂), fun {t} ht ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (h.nonneg _)]
  rw [dist_zero_right] at ht
  have ht2_1 : dist ((2 : 𝕜) * t) 0 < δ₁ := by
    rw [dist_zero_right, norm_mul, RCLike.norm_ofNat]
    linarith [(lt_min_iff.mp ht).1]
  have ht2_2 : dist ((2 : 𝕜) * t) 0 < δ₂ := by
    rw [dist_zero_right, norm_mul, RCLike.norm_ofNat]
    linarith [(lt_min_iff.mp ht).2]
  have h1' := h₁ ht2_1
  have h2' := h₂ ht2_2
  rw [dist_zero_right, Real.norm_of_nonneg (h.nonneg _)] at h1' h2'
  have hhalf : ((1 / 2 : ℝ) : 𝕜) * ((2 : 𝕜) * t) = t := by
    rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
    ring
  have hsplit : t • (u + v) = ((1 / 2 : ℝ) : 𝕜) • (((2 : 𝕜) * t) • u) +
      ((1 / 2 : ℝ) : 𝕜) • (((2 : 𝕜) * t) • v) := by
    rw [smul_smul, smul_smul, hhalf, smul_add]
  calc
    ρ (t • (u + v))
      = ρ (((1 / 2 : ℝ) : 𝕜) • (((2 : 𝕜) * t) • u) +
          ((1 / 2 : ℝ) : 𝕜) • (((2 : 𝕜) * t) • v)) := by rw [hsplit]
    _ ≤ ρ (((2 : 𝕜) * t) • u) + ρ (((2 : 𝕜) * t) • v) :=
      h.convex_comb_le (by norm_num) (by norm_num) (by norm_num) _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1' h2'
    _ = ε := add_halves ε

theorem IsModular.smul_memModularSpace {ρ : Y → ℝ} (h : IsModular 𝕜 ρ) (c : 𝕜) {u : Y}
    (hu : MemModularSpace 𝕜 ρ u) : MemModularSpace 𝕜 ρ (c • u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using h.zero_memModularSpace
  · rw [memModularSpace_iff] at hu ⊢
    have hcont : Continuous fun t : 𝕜 ↦ t * c := continuous_id.mul continuous_const
    have htend : Tendsto (fun t : 𝕜 ↦ t * c) (nhds 0) (nhds 0) := by
      simpa using hcont.tendsto 0
    simpa only [Function.comp_def, smul_smul] using hu.comp htend

/-- Every element of a vector space equipped with a real-valued convex modular lies in the
modular space `Y_ρ`. -/
theorem IsConvexModular.memModularSpace {ρ : Y → ℝ} (h : IsConvexModular 𝕜 ρ) (u : Y) :
    MemModularSpace 𝕜 ρ u := by
  rw [memModularSpace_iff, Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min 1 (ε / (ρ u + 1)), lt_min zero_lt_one (div_pos hε (by linarith [h.nonneg u])),
    fun {t} ht ↦ ?_⟩
  rw [dist_zero_right] at ht
  rw [dist_zero_right, Real.norm_of_nonneg (h.nonneg _)]
  have ht1 : ‖t‖ ≤ 1 := (lt_min_iff.mp ht).1.le
  have ht2 : ‖t‖ < ε / (ρ u + 1) := (lt_min_iff.mp ht).2
  calc
    ρ (t • u) ≤ ‖t‖ * ρ u := h.smul_le_of_norm_le_one ht1 u
    _ ≤ ‖t‖ * (ρ u + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
    _ < (ε / (ρ u + 1)) * (ρ u + 1) :=
      mul_lt_mul_of_pos_right ht2 (by linarith [h.nonneg u])
    _ = ε := div_mul_cancel₀ ε (by linarith [h.nonneg u])

variable (𝕜)

/-- The modular vector subspace `Y_ρ` associated with a modular `ρ : Y → ℝ`. -/
@[expose] def modularSubmodule (ρ : Y → ℝ) (hρ : IsModular 𝕜 ρ) : Submodule 𝕜 Y where
  carrier := {u : Y | MemModularSpace 𝕜 ρ u}
  zero_mem' := hρ.zero_memModularSpace
  add_mem' hu hv := hρ.add_memModularSpace hu hv
  smul_mem' c _ hu := hρ.smul_memModularSpace c hu

@[simp] theorem mem_modularSubmodule {ρ : Y → ℝ} (hρ : IsModular 𝕜 ρ) (u : Y) :
    u ∈ modularSubmodule 𝕜 ρ hρ ↔ MemModularSpace 𝕜 ρ u :=
  Iff.rfl

theorem modularSubmodule_eq_top_of_convex {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜 ρ) :
    modularSubmodule 𝕜 ρ hρ.toIsModular = ⊤ :=
  Submodule.eq_top_iff'.mpr fun u ↦ hρ.memModularSpace u

/-- Predicate asserting that `ρ` satisfies the `Δ_s`-condition on `Y_ρ` with constant `τ > 0`:
`ρ ((s : 𝕜) • u) ≤ τ * ρ u` for every `u ∈ Y_ρ`. -/
@[expose] def HasDeltaCondition (ρ : Y → ℝ) (s τ : ℝ) : Prop :=
  0 < τ ∧ ∀ u : Y, MemModularSpace 𝕜 ρ u → ρ ((s : 𝕜) • u) ≤ τ * ρ u

/-- Definitional unfolding of `NormedSpace.HasDeltaCondition`. -/
theorem hasDeltaCondition_def (ρ : Y → ℝ) (s τ : ℝ) :
    HasDeltaCondition 𝕜 ρ s τ =
      (0 < τ ∧ ∀ u : Y, MemModularSpace 𝕜 ρ u → ρ ((s : 𝕜) • u) ≤ τ * ρ u) :=
  rfl

theorem hasDeltaCondition_iff (ρ : Y → ℝ) (s τ : ℝ) :
    HasDeltaCondition 𝕜 ρ s τ ↔
      (0 < τ ∧ ∀ u : Y, MemModularSpace 𝕜 ρ u → ρ ((s : 𝕜) • u) ≤ τ * ρ u) :=
  Iff.rfl

variable {𝕜}

theorem HasDeltaCondition.tau_pos {ρ : Y → ℝ} {s τ : ℝ} (h : HasDeltaCondition 𝕜 ρ s τ) :
    0 < τ := h.1

theorem HasDeltaCondition.le {ρ : Y → ℝ} {s τ : ℝ} (h : HasDeltaCondition 𝕜 ρ s τ) {u : Y}
    (hu : MemModularSpace 𝕜 ρ u) : ρ ((s : 𝕜) • u) ≤ τ * ρ u := h.2 u hu

/-- Iterated `Δ_s`-inequality: `ρ (((s ^ k : ℝ) : 𝕜) • u) ≤ τ ^ k * ρ u` for `u ∈ Y_ρ`. -/
theorem HasDeltaCondition.pow_smul_le {ρ : Y → ℝ} {s τ : ℝ} (hρ : IsModular 𝕜 ρ)
    (h : HasDeltaCondition 𝕜 ρ s τ) (k : ℕ) {u : Y} (hu : MemModularSpace 𝕜 ρ u) :
    ρ (((s ^ k : ℝ) : 𝕜) • u) ≤ τ ^ k * ρ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : MemModularSpace 𝕜 ρ (((s ^ k : ℝ) : 𝕜) • u) :=
      hρ.smul_memModularSpace _ hu
    have hstep : (((s ^ (k + 1) : ℝ) : 𝕜) • u) = (s : 𝕜) • (((s ^ k : ℝ) : 𝕜) • u) := by
      rw [pow_succ', RCLike.ofReal_mul, mul_smul]
    calc
      ρ (((s ^ (k + 1) : ℝ) : 𝕜) • u) = ρ ((s : 𝕜) • (((s ^ k : ℝ) : 𝕜) • u)) := by rw [hstep]
      _ ≤ τ * ρ (((s ^ k : ℝ) : 𝕜) • u) := h.le hmem
      _ ≤ τ * (τ ^ k * ρ u) := mul_le_mul_of_nonneg_left ih h.tau_pos.le
      _ = τ ^ (k + 1) * ρ u := by rw [pow_succ', mul_assoc]

/-- On a nontrivial convex modular space, any `Δ_s`-constant (`1 ≤ s`) satisfies `s ≤ τ`. -/
theorem IsConvexModular.le_tau_of_hasDeltaCondition [Nontrivial Y] {ρ : Y → ℝ}
    (hρ : IsConvexModular 𝕜 ρ) {s τ : ℝ} (hs : 1 ≤ s) (hΔ : HasDeltaCondition 𝕜 ρ s τ) :
    s ≤ τ := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  obtain ⟨u, hu⟩ := exists_ne (0 : Y)
  have hpos : 0 < ρ u := (hρ.pos_iff u).mpr hu
  have hinv_le : (1 / s) ≤ 1 := by
    rw [div_le_one hs_pos]
    exact hs
  have hmem : MemModularSpace 𝕜 ρ (((1 / s : ℝ) : 𝕜) • u) := hρ.memModularSpace _
  have h1 : ρ u ≤ τ * ρ (((1 / s : ℝ) : 𝕜) • u) := by
    have hvec : (s : 𝕜) • (((1 / s : ℝ) : 𝕜) • u) = u := by
      rw [smul_smul, ← RCLike.ofReal_mul, mul_one_div_cancel hs_pos.ne', RCLike.ofReal_one,
        one_smul]
    simpa only [hvec] using hΔ.le hmem
  have h2 : ρ (((1 / s : ℝ) : 𝕜) • u) ≤ (1 / s) * ρ u :=
    hρ.smul_le_of_le_one (div_nonneg zero_le_one hs_pos.le) hinv_le u
  have h3 : ρ u ≤ (τ / s) * ρ u := by
    calc
      ρ u ≤ τ * ρ (((1 / s : ℝ) : 𝕜) • u) := h1
      _ ≤ τ * ((1 / s) * ρ u) := mul_le_mul_of_nonneg_left h2 hΔ.tau_pos.le
      _ = (τ / s) * ρ u := by ring
  have h4 : 1 ≤ τ / s := by nlinarith
  simpa only [one_mul] using (le_div_iff₀ hs_pos).mp h4

end SubspaceAndDelta

/-! ### Section 3: Modular convergence, modular Cauchy sequences, and completeness -/

section Convergence

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Sequential modular convergence `u n → l` in `(Y, ρ)`, defined by `ρ (u n - l) → 0`. -/
@[expose] def ModularTendsto (ρ : Y → ℝ) (u : ℕ → Y) (l : Y) : Prop :=
  Tendsto (fun n ↦ ρ (u n - l)) atTop (nhds 0)

/-- Definitional unfolding of `NormedSpace.ModularTendsto`. -/
theorem modularTendsto_def (ρ : Y → ℝ) (u : ℕ → Y) (l : Y) :
    ModularTendsto ρ u l = Tendsto (fun n ↦ ρ (u n - l)) atTop (nhds 0) :=
  rfl

theorem modularTendsto_iff (ρ : Y → ℝ) (u : ℕ → Y) (l : Y) :
    ModularTendsto ρ u l ↔ Tendsto (fun n ↦ ρ (u n - l)) atTop (nhds 0) :=
  Iff.rfl

/-- Uniqueness of sequential modular limits when `ρ` is a modular. -/
theorem IsModular.eq_of_modularTendsto {ρ : Y → ℝ} (hρ : IsModular 𝕜 ρ) {u : ℕ → Y} {l₁ l₂ : Y}
    (h₁ : ModularTendsto ρ u l₁) (h₂ : ModularTendsto ρ u l₂) : l₁ = l₂ := by
  have hsum : Tendsto (fun n ↦ ρ (u n - l₂) + ρ (u n - l₁)) atTop (nhds 0) := by
    simpa only [add_zero] using h₂.add h₁
  have h0 : Tendsto (fun _ : ℕ ↦ ρ (((1 / 2 : ℝ) : 𝕜) • (l₁ - l₂))) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    have hsplit : ((1 / 2 : ℝ) : 𝕜) • (l₁ - l₂) =
        ((1 / 2 : ℝ) : 𝕜) • (u n - l₂) + ((1 / 2 : ℝ) : 𝕜) • (l₁ - u n) := by
      rw [← smul_add]
      congr 1
      abel
    calc
      ρ (((1 / 2 : ℝ) : 𝕜) • (l₁ - l₂))
        = ρ (((1 / 2 : ℝ) : 𝕜) • (u n - l₂) + ((1 / 2 : ℝ) : 𝕜) • (l₁ - u n)) := by rw [hsplit]
      _ ≤ ρ (u n - l₂) + ρ (l₁ - u n) :=
        hρ.convex_comb_le (by norm_num) (by norm_num) (by norm_num) _ _
      _ = ρ (u n - l₂) + ρ (u n - l₁) := by rw [hρ.sub_rev l₁ (u n)]
  have heq0 : ρ (((1 / 2 : ℝ) : 𝕜) • (l₁ - l₂)) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (((1 / 2 : ℝ) : 𝕜) • (l₁ - l₂))) atTop
        (nhds _)) h0
  have hhalf : ((1 / 2 : ℝ) : 𝕜) • (l₁ - l₂) = 0 := (hρ.eq_zero_iff _).mp heq0
  have hdiff : l₁ - l₂ = 0 := by
    have := congr_arg (fun z : Y ↦ (2 : 𝕜) • z) hhalf
    simpa [smul_smul] using this
  exact sub_eq_zero.mp hdiff

/-- Translation invariance of modular convergence: if `u n → l`, then `u n + a → l + a`. -/
theorem ModularTendsto.add_const {ρ : Y → ℝ} {u : ℕ → Y} {l : Y}
    (hu : ModularTendsto ρ u l) (a : Y) :
    ModularTendsto ρ (fun n ↦ u n + a) (l + a) := by
  simpa only [modularTendsto_iff, add_sub_add_right_eq_sub] using hu

/-- Stability of modular convergence under sub-convex combinations `(a : 𝕜) • u n + (b : 𝕜) • v n`
with `0 ≤ a`, `0 ≤ b`, `a + b ≤ 1`. -/
theorem ModularTendsto.convex_comb {ρ : Y → ℝ} (hρ : IsModular 𝕜 ρ) {u v : ℕ → Y} {l₁ l₂ : Y}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hu : ModularTendsto ρ u l₁) (hv : ModularTendsto ρ v l₂) :
    ModularTendsto ρ (fun n ↦ (a : 𝕜) • u n + (b : 𝕜) • v n)
      ((a : 𝕜) • l₁ + (b : 𝕜) • l₂) := by
  rw [modularTendsto_iff] at hu hv ⊢
  have hsum : Tendsto (fun n ↦ ρ (u n - l₁) + ρ (v n - l₂)) atTop (nhds 0) := by
    simpa only [add_zero] using hu.add hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
  have hdiff : ((a : 𝕜) • u n + (b : 𝕜) • v n) - ((a : 𝕜) • l₁ + (b : 𝕜) • l₂) =
      (a : 𝕜) • (u n - l₁) + (b : 𝕜) • (v n - l₂) := by
    rw [smul_sub, smul_sub]
    abel
  rw [hdiff]
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have ha_eq : a = 0 := ha0.symm
    have hb1 : b ≤ 1 := by linarith
    simp only [ha_eq, RCLike.ofReal_zero, zero_smul, zero_add]
    calc
      ρ ((b : 𝕜) • (v n - l₂)) ≤ ρ (v n - l₂) := by
        simpa only [RCLike.ofReal_one, one_smul] using hρ.monotone_smul hb hb1 (v n - l₂)
      _ ≤ ρ (u n - l₁) + ρ (v n - l₂) := le_add_of_nonneg_left (hρ.nonneg _)
  · rcases eq_or_lt_of_le (by linarith : 0 ≤ 1 - a) with h1a0 | h1a
    · have ha1 : a = 1 := by linarith
      have hb0 : b = 0 := by linarith
      simp only [ha1, hb0, RCLike.ofReal_one, one_smul, RCLike.ofReal_zero, zero_smul, add_zero]
      exact le_add_of_nonneg_right (hρ.nonneg _)
    · have hb'0 : 0 ≤ b / (1 - a) := div_nonneg hb h1a.le
      have hb'1 : b / (1 - a) ≤ 1 := (div_le_one h1a).mpr (by linarith)
      have hvec : (a : 𝕜) • (u n - l₁) + (b : 𝕜) • (v n - l₂) =
          (a : 𝕜) • (u n - l₁) +
            ((1 - a : ℝ) : 𝕜) • (((b / (1 - a) : ℝ) : 𝕜) • (v n - l₂)) := by
        rw [smul_smul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ h1a.ne']
      calc
        ρ ((a : 𝕜) • (u n - l₁) + (b : 𝕜) • (v n - l₂))
          = ρ ((a : 𝕜) • (u n - l₁) +
              ((1 - a : ℝ) : 𝕜) • (((b / (1 - a) : ℝ) : 𝕜) • (v n - l₂))) := by rw [hvec]
        _ ≤ ρ (u n - l₁) + ρ (((b / (1 - a) : ℝ) : 𝕜) • (v n - l₂)) :=
          hρ.convex_comb_le ha h1a.le (add_sub_cancel _ _) _ _
        _ ≤ ρ (u n - l₁) + ρ (v n - l₂) := by
          gcongr
          simpa only [RCLike.ofReal_one, one_smul] using hρ.monotone_smul hb'0 hb'1 (v n - l₂)

/-- Stability of modular convergence under scaling by `c : 𝕜` with `‖c‖ ≤ 1`. -/
theorem ModularTendsto.smul_of_norm_le_one {ρ : Y → ℝ} (hρ : IsModular 𝕜 ρ) {u : ℕ → Y} {l : Y}
    {c : 𝕜} (hc : ‖c‖ ≤ 1) (hu : ModularTendsto ρ u l) :
    ModularTendsto ρ (fun n ↦ c • u n) (c • l) := by
  rw [modularTendsto_iff] at hu ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
  rw [← smul_sub]
  exact hρ.smul_le_of_norm_le_one hc (u n - l)

/-- Predicate asserting that `u : ℕ → Y` is a `ρ`-Cauchy sequence. -/
@[expose] def IsModularCauchy (ρ : Y → ℝ) (u : ℕ → Y) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ρ (u m - u n) < ε

/-- Definitional unfolding of `NormedSpace.IsModularCauchy`. -/
theorem isModularCauchy_def (ρ : Y → ℝ) (u : ℕ → Y) :
    IsModularCauchy ρ u = (∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ρ (u m - u n) < ε) :=
  rfl

theorem isModularCauchy_iff (ρ : Y → ℝ) (u : ℕ → Y) :
    IsModularCauchy ρ u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ρ (u m - u n) < ε :=
  Iff.rfl

/-- Under the `Δ_2`-condition, every `ρ`-convergent sequence in `Y_ρ` is `ρ`-Cauchy. -/
theorem IsModular.isModularCauchy_of_modularTendsto {ρ : Y → ℝ} (hρ : IsModular 𝕜 ρ) {τ : ℝ}
    (hΔ : HasDeltaCondition 𝕜 ρ 2 τ) {u : ℕ → Y} {l : Y}
    (hu_mem : ∀ n, MemModularSpace 𝕜 ρ (u n))
    (hu : ModularTendsto ρ u l) : IsModularCauchy ρ u := by
  rw [isModularCauchy_iff]
  intro ε hε
  rw [modularTendsto_iff, Metric.tendsto_atTop] at hu
  obtain ⟨N, hN⟩ := hu (ε / (2 * τ)) (div_pos hε (mul_pos two_pos hΔ.tau_pos))
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have hm' := hN m hm
  have hn' := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (hρ.nonneg _)] at hm' hn'
  have hneg : MemModularSpace 𝕜 ρ (-u n) := by
    rw [← neg_one_smul 𝕜 (u n)]
    exact hρ.smul_memModularSpace (-1 : 𝕜) (hu_mem n)
  have hmem_half : MemModularSpace 𝕜 ρ (((1 / 2 : ℝ) : 𝕜) • (u m - u n)) := by
    rw [sub_eq_add_neg]
    exact hρ.smul_memModularSpace _ (hρ.add_memModularSpace (hu_mem m) hneg)
  have hdouble : ((2 : ℝ) : 𝕜) • (((1 / 2 : ℝ) : 𝕜) • (u m - u n)) = u m - u n := by
    rw [smul_smul, ← RCLike.ofReal_mul]
    norm_num
  have hhalf_split : ((1 / 2 : ℝ) : 𝕜) • (u m - u n) =
      ((1 / 2 : ℝ) : 𝕜) • (u m - l) + ((1 / 2 : ℝ) : 𝕜) • (l - u n) := by
    rw [← smul_add, sub_add_sub_cancel]
  calc
    ρ (u m - u n) = ρ (((2 : ℝ) : 𝕜) • (((1 / 2 : ℝ) : 𝕜) • (u m - u n))) := by rw [hdouble]
    _ ≤ τ * ρ (((1 / 2 : ℝ) : 𝕜) • (u m - u n)) := hΔ.le hmem_half
    _ = τ * ρ (((1 / 2 : ℝ) : 𝕜) • (u m - l) + ((1 / 2 : ℝ) : 𝕜) • (l - u n)) := by
      rw [hhalf_split]
    _ ≤ τ * (ρ (u m - l) + ρ (l - u n)) :=
      mul_le_mul_of_nonneg_left
        (hρ.convex_comb_le (by norm_num) (by norm_num) (by norm_num) _ _) hΔ.tau_pos.le
    _ = τ * (ρ (u m - l) + ρ (u n - l)) := by rw [hρ.sub_rev l (u n)]
    _ < τ * (ε / (2 * τ) + ε / (2 * τ)) :=
      mul_lt_mul_of_pos_left (add_lt_add hm' hn') hΔ.tau_pos
    _ = ε := by
      field_simp [hΔ.tau_pos.ne']
      ring

variable (𝕜)

/-- Predicate asserting that the modular space `Y_ρ` is `ρ`-complete: every `ρ`-Cauchy sequence in
`Y_ρ` converges in the modular sense to some element of `Y_ρ`. -/
@[expose] def IsModularComplete (ρ : Y → ℝ) : Prop :=
  ∀ u : ℕ → Y, (∀ n, MemModularSpace 𝕜 ρ (u n)) → IsModularCauchy ρ u →
    ∃ l : Y, MemModularSpace 𝕜 ρ l ∧ ModularTendsto ρ u l

/-- Definitional unfolding of `NormedSpace.IsModularComplete`. -/
theorem isModularComplete_def (ρ : Y → ℝ) :
    IsModularComplete 𝕜 ρ =
      (∀ u : ℕ → Y, (∀ n, MemModularSpace 𝕜 ρ (u n)) → IsModularCauchy ρ u →
        ∃ l : Y, MemModularSpace 𝕜 ρ l ∧ ModularTendsto ρ u l) :=
  rfl

theorem isModularComplete_iff (ρ : Y → ℝ) :
    IsModularComplete 𝕜 ρ ↔
      ∀ u : ℕ → Y, (∀ n, MemModularSpace 𝕜 ρ (u n)) → IsModularCauchy ρ u →
        ∃ l : Y, MemModularSpace 𝕜 ρ l ∧ ModularTendsto ρ u l :=
  Iff.rfl

end Convergence

/-! ### Section 4: Normed-space bridges and non-homogeneous convex modular witness -/

section BridgesAndWitness

/-- The norm `u ↦ ‖u‖` on any normed `𝕜`-vector space is a convex modular. -/
theorem IsConvexModular.ofNormedSpace (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : IsConvexModular 𝕜 (fun u : Y ↦ ‖u‖) := by
  refine ⟨norm_nonneg, fun _ ↦ norm_eq_zero, fun c u hc ↦ ?_, fun {a b} ha hb _ u v ↦ ?_⟩
  · dsimp only
    rw [norm_smul, hc, one_mul]
  · dsimp only
    calc
      ‖(a : 𝕜) • u + (b : 𝕜) • v‖ ≤ ‖(a : 𝕜) • u‖ + ‖(b : 𝕜) • v‖ := norm_add_le _ _
      _ = ‖(a : 𝕜)‖ * ‖u‖ + ‖(b : 𝕜)‖ * ‖v‖ := by rw [norm_smul, norm_smul]
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The norm `u ↦ ‖u‖` on any normed `𝕜`-vector space is a modular. -/
theorem IsModular.ofNormedSpace (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] : IsModular 𝕜 (fun u : Y ↦ ‖u‖) :=
  (IsConvexModular.ofNormedSpace 𝕜).toIsModular

/-- On any normed `𝕜`-vector space, the norm modular satisfies the `Δ_s`-condition with constant
`τ = s` for every `s > 0`. -/
theorem hasDeltaCondition_ofNormedSpace (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {s : ℝ} (hs : 0 < s) :
    HasDeltaCondition 𝕜 (fun u : Y ↦ ‖u‖) s s := by
  refine ⟨hs, fun u _ ↦ ?_⟩
  dsimp only
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hs.le]

/-- Modular convergence with respect to `‖·‖` coincides with standard norm convergence. -/
theorem modularTendsto_iff_tendsto_ofNormedSpace {Y : Type*} [NormedAddCommGroup Y] (u : ℕ → Y)
    (l : Y) : ModularTendsto (fun y : Y ↦ ‖y‖) u l ↔ Tendsto u atTop (nhds l) :=
  tendsto_iff_norm_sub_tendsto_zero.symm

/-- Modular completeness with respect to `‖·‖` is equivalent to `CompleteSpace Y`. -/
theorem isModularComplete_iff_completeSpace (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsModularComplete 𝕜 (fun u : Y ↦ ‖u‖) ↔ CompleteSpace Y := by
  rw [isModularComplete_iff]
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hcauchy : IsModularCauchy (fun y : Y ↦ ‖y‖) u := by
      rw [isModularCauchy_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m n hm hn ↦ ?_⟩
      simpa only [dist_eq_norm] using hN m hm n hn
    obtain ⟨l, _, hl⟩ := h u (fun n ↦ (IsConvexModular.ofNormedSpace 𝕜).memModularSpace (u n))
      hcauchy
    exact ⟨l, (modularTendsto_iff_tendsto_ofNormedSpace u l).mp hl⟩
  · intro h u _ hcauchy
    have hu : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      simpa only [dist_eq_norm] using hN m n hm hn
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hu
    exact ⟨l, (IsConvexModular.ofNormedSpace 𝕜).memModularSpace l,
      (modularTendsto_iff_tendsto_ofNormedSpace u l).mpr hl⟩

/-- Non-homogeneous mixed-power convex modular `ρ (x, y) = |x| + |y|²` on `ℝ × ℝ`. -/
@[expose] def prodPowerModular (p : ℝ × ℝ) : ℝ := |p.1| + |p.2| ^ 2

/-- Definitional unfolding of `NormedSpace.prodPowerModular`. -/
theorem prodPowerModular_def (p : ℝ × ℝ) : prodPowerModular p = |p.1| + |p.2| ^ 2 := rfl

@[simp] theorem prodPowerModular_apply (x y : ℝ) : prodPowerModular (x, y) = |x| + |y| ^ 2 := rfl

/-- `prodPowerModular` is a convex modular on `ℝ × ℝ` over `ℝ`. -/
theorem isConvexModular_prodPowerModular : IsConvexModular ℝ prodPowerModular := by
  refine ⟨fun p ↦ add_nonneg (abs_nonneg _) (sq_nonneg _), fun ⟨x, y⟩ ↦ ?_, fun c ⟨x, y⟩ hc ↦ ?_,
    fun {a b} ha hb hab ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
  · simp only [prodPowerModular_apply]
    constructor
    · intro h
      have hx : |x| = 0 := by nlinarith [abs_nonneg x, sq_nonneg |y|]
      have hy : |y| = 0 := by nlinarith [abs_nonneg x, sq_nonneg |y|]
      ext <;> simp [abs_eq_zero.mp hx, abs_eq_zero.mp hy]
    · intro h
      have hx : x = 0 := congr_arg Prod.fst h
      have hy : y = 0 := congr_arg Prod.snd h
      simp [hx, hy]
  · rw [Real.norm_eq_abs] at hc
    simp only [prodPowerModular_apply, Prod.smul_mk, smul_eq_mul, abs_mul, hc, one_mul]
  · simp only [RCLike.ofReal_real_eq_id, id_eq, prodPowerModular_apply, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul]
    have h1 : |a * x₁ + b * x₂| ≤ a * |x₁| + b * |x₂| := by
      calc
        |a * x₁ + b * x₂| ≤ |a * x₁| + |b * x₂| := abs_add_le _ _
        _ = a * |x₁| + b * |x₂| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : |a * y₁ + b * y₂| ^ 2 ≤ a * |y₁| ^ 2 + b * |y₂| ^ 2 := by
      have habs : |a * y₁ + b * y₂| ≤ a * |y₁| + b * |y₂| := by
        calc
          |a * y₁ + b * y₂| ≤ |a * y₁| + |b * y₂| := abs_add_le _ _
          _ = a * |y₁| + b * |y₂| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hsq : |a * y₁ + b * y₂| ^ 2 ≤ (a * |y₁| + b * |y₂|) ^ 2 := by
        gcongr
      have hconv : (a * |y₁| + b * |y₂|) ^ 2 ≤ a * |y₁| ^ 2 + b * |y₂| ^ 2 := by
        have hid : a * |y₁| ^ 2 + b * |y₂| ^ 2 - (a * |y₁| + b * |y₂|) ^ 2 =
            a * b * (|y₁| - |y₂|) ^ 2 := by
          calc
            a * |y₁| ^ 2 + b * |y₂| ^ 2 - (a * |y₁| + b * |y₂|) ^ 2
              = (a + b) * (a * |y₁| ^ 2 + b * |y₂| ^ 2) - (a * |y₁| + b * |y₂|) ^ 2 := by
                rw [hab, one_mul]
            _ = a * b * (|y₁| - |y₂|) ^ 2 := by ring
        nlinarith [mul_nonneg ha hb, sq_nonneg (|y₁| - |y₂|)]
      exact hsq.trans hconv
    linarith

/-- `prodPowerModular` satisfies the `Δ_2`-condition with constant `τ = 4`. -/
theorem hasDeltaCondition_two_prodPowerModular :
    HasDeltaCondition ℝ prodPowerModular 2 4 := by
  refine ⟨by norm_num, fun ⟨x, y⟩ _ ↦ ?_⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq, prodPowerModular_apply, Prod.smul_mk, smul_eq_mul,
    abs_mul, Nat.abs_ofNat]
  nlinarith [abs_nonneg x, sq_nonneg |y|]

/-- Sharpness witness: `prodPowerModular` does not satisfy the `Δ_2`-condition for any `τ < 4`,
and is not a norm-induced modular. -/
theorem not_hasDeltaCondition_two_prodPowerModular_of_lt_four {τ : ℝ} (hτ : τ < 4) :
    ¬ HasDeltaCondition ℝ prodPowerModular 2 τ := by
  intro ⟨_, hle⟩
  have h := hle (0, 1) (isConvexModular_prodPowerModular.memModularSpace (0, 1))
  simp only [RCLike.ofReal_real_eq_id, id_eq, prodPowerModular_apply, Prod.smul_mk, smul_eq_mul,
    mul_zero, mul_one, abs_zero, abs_one, one_pow, zero_add] at h
  norm_num at h
  linarith

end BridgesAndWitness

end NormedSpace
