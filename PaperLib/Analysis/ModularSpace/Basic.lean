module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Nakano–Musielak Modulars and Modular Vector Spaces

This module develops the foundational theory of Nakano–Musielak function modulars
`ρ : Y → ℝ≥0∞` on vector spaces `Y` over `RCLike` scalar fields `𝕜` (`ℝ` or `ℂ`), together with
convex modulars, finite real-valued constructors, the generated modular vector space `Y_ρ`,
modular convergence, modular Cauchy sequences and completeness, the Fatou property, and the
`Δ_k` / `Δ_2` growth conditions.

## Main declarations

* `FunctionModular`: extended-nonnegative-real functional `ρ : Y → ℝ≥0∞` satisfying modular
  definiteness, balanced unit-sphere invariance, and pseudoconvexity on convex combinations.
* `FunctionModular.IsConvex`: mixin `Prop` class for convex modulars satisfying
  `ρ (a • u + b • v) ≤ a * ρ u + b * ρ v` when `a, b ≥ 0` and `a + b = 1`.
* `FunctionModular.ofRealFun`, `FunctionModular.isConvex_ofRealFun`: constructor lifting a finite
  nonnegative real-valued modular `ρ₀ : Y → ℝ` via `ENNReal.ofReal`.
* `FunctionModular.mono_smul`, `FunctionModular.smul_add_le_of_add_le_one`,
  `FunctionModular.smul_add_le_convex_of_add_le_one`,
  `FunctionModular.map_smul_le_of_norm_le_one`, `FunctionModular.map_sum_smul_le`: radial
  monotonicity, subconvex bounds, balanced scalar contraction, and finite Jensen inequality.
* `FunctionModular.space`, `FunctionModular.restrictSpace`, `FunctionModular.mem_space_iff_real`:
  the modular vector space `Y_ρ = {u : Y | ρ (c • u) → 0 as c → 0}` as a `𝕜`-submodule of `Y`
  and the restricted modular on `Y_ρ`.
* `FunctionModular.Tendsto`, `FunctionModular.tendsto_add_const_iff`,
  `FunctionModular.IsCauchySeq`, `FunctionModular.IsComplete`,
  `FunctionModular.IsCompleteSpace`: modular convergence, Cauchy sequences, and completeness.
* `FunctionModular.HasFatouProperty`, `FunctionModular.HasGlobalFatou`: sequential lower
  semicontinuity under modular convergence on `Y_ρ` and on `Y`.
* `FunctionModular.HasDeltaK`, `FunctionModular.HasDelta2`,
  `FunctionModular.hasDelta2_pow_two_smul_le`, `FunctionModular.hasDeltaK_le`,
  `FunctionModular.hasDeltaK_le_of_nontrivial`, `FunctionModular.hasDelta2_two_le`,
  `FunctionModular.hasDelta2_two_le_of_nontrivial`, `FunctionModular.eq_zero_of_hasDeltaK_lt`:
  the `Δ_k` and `Δ_2` conditions, iterated dyadic growth bounds, and the convex sharpness bound
  `k ≤ τ`.
* `FunctionModular.normModular`: canonical convex modular `u ↦ ENNReal.ofReal ‖u‖` on any normed
  `𝕜`-space.

## References

* Abderrahman Baza, Mohamed Rossafi, *On the stability of radical functional equation in modular
  space*, arXiv:2408.10225 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

/-- A Nakano–Musielak function modular on a `𝕜`-module `Y` over an `RCLike` scalar field `𝕜`,
taking values in the extended nonnegative reals `ℝ≥0∞`. -/
@[ext]
structure FunctionModular (𝕜 Y : Type*) [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y] where
  /-- Underlying extended-nonnegative-real functional `Y → ℝ≥0∞`. -/
  toFun : Y → ℝ≥0∞
  /-- Modular definiteness: `ρ u = 0 ↔ u = 0`. -/
  map_eq_zero_iff' (u : Y) : toFun u = 0 ↔ u = 0
  /-- Balanced unit-sphere invariance: `‖α‖ = 1 → ρ (α • u) = ρ u`. -/
  map_smul_of_norm_eq_one' {α : 𝕜} (hα : ‖α‖ = 1) (u : Y) : toFun (α • u) = toFun u
  /-- Modular pseudoconvexity: `a, b ≥ 0` and `a + b = 1` imply `ρ (a • u + b • v) ≤ ρ u + ρ v`. -/
  map_smul_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    toFun ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ toFun u + toFun v

namespace FunctionModular

section Basic

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Coercion of a `FunctionModular` to a function `Y → ℝ≥0∞`. -/
instance instFunLike : FunLike (FunctionModular 𝕜 Y) Y ℝ≥0∞ where
  coe ρ := ρ.toFun
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr

@[simp] theorem coe_mk (f : Y → ℝ≥0∞) (h₀ : ∀ u, f u = 0 ↔ u = 0)
    (h₁ : ∀ {α : 𝕜}, ‖α‖ = 1 → ∀ u, f (α • u) = f u)
    (h₂ : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
      f ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ f u + f v) (u : Y) :
    (⟨f, h₀, h₁, h₂⟩ : FunctionModular 𝕜 Y) u = f u := rfl

/-- Modular definiteness: `ρ u = 0` if and only if `u = 0`. -/
@[simp, grind =] theorem map_eq_zero_iff (ρ : FunctionModular 𝕜 Y) (u : Y) : ρ u = 0 ↔ u = 0 :=
  ρ.map_eq_zero_iff' u

/-- A function modular vanishes at `0`. -/
@[simp, grind =] theorem map_zero (ρ : FunctionModular 𝕜 Y) : ρ 0 = 0 := (ρ.map_eq_zero_iff 0).2 rfl

/-- `ρ u ≠ 0` if and only if `u ≠ 0`. -/
theorem map_ne_zero_iff (ρ : FunctionModular 𝕜 Y) (u : Y) : ρ u ≠ 0 ↔ u ≠ 0 :=
  (ρ.map_eq_zero_iff u).not

/-- Strict positivity characterization: `0 < ρ u` if and only if `u ≠ 0`. -/
theorem pos_iff_ne_zero (ρ : FunctionModular 𝕜 Y) (u : Y) : 0 < ρ u ↔ u ≠ 0 :=
  _root_.pos_iff_ne_zero.trans (ρ.map_ne_zero_iff u)

/-- Balanced unit-sphere invariance: `ρ (α • u) = ρ u` whenever `‖α‖ = 1`. -/
theorem map_smul_of_norm_eq_one (ρ : FunctionModular 𝕜 Y) {α : 𝕜} (hα : ‖α‖ = 1) (u : Y) :
    ρ (α • u) = ρ u := ρ.map_smul_of_norm_eq_one' hα u

/-- Symmetry under negation: `ρ (-u) = ρ u`. -/
@[simp, grind =] theorem map_neg (ρ : FunctionModular 𝕜 Y) (u : Y) : ρ (-u) = ρ u := by
  rw [← neg_one_smul 𝕜 u]; exact ρ.map_smul_of_norm_eq_one (by simp) u

/-- Symmetry of modular differences: `ρ (u - v) = ρ (v - u)`. -/
theorem map_sub_rev (ρ : FunctionModular 𝕜 Y) (u v : Y) : ρ (u - v) = ρ (v - u) := by
  rw [← ρ.map_neg (v - u), neg_sub]

/-- Every scalar multiple has the same modular value as its nonnegative norm multiple:
`ρ (c • u) = ρ ((RCLike.ofReal ‖c‖ : 𝕜) • u)`. -/
theorem map_smul_eq_ofReal_norm (ρ : FunctionModular 𝕜 Y) (c : 𝕜) (u : Y) :
    ρ (c • u) = ρ ((RCLike.ofReal ‖c‖ : 𝕜) • u) := by
  by_cases hc : c = 0
  · simp [hc]
  · have hnorm_ne : (RCLike.ofReal ‖c‖ : 𝕜) ≠ 0 := by simp [hc]
    have hunit : ‖c / (RCLike.ofReal ‖c‖ : 𝕜)‖ = 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.2 hc)]
    have hmul : (c / (RCLike.ofReal ‖c‖ : 𝕜)) • ((RCLike.ofReal ‖c‖ : 𝕜) • u) = c • u := by
      rw [smul_smul, div_mul_cancel₀ c hnorm_ne]
    rw [← hmul, ρ.map_smul_of_norm_eq_one hunit]

/-- Modular pseudoconvexity on convex combinations: `0 ≤ a`, `0 ≤ b`, and `a + b = 1` imply
`ρ (a • u + b • v) ≤ ρ u + ρ v`. -/
theorem map_smul_add_le (ρ : FunctionModular 𝕜 Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ u + ρ v :=
  ρ.map_smul_add_le' ha hb hab u v

/-- A function modular `ρ` is convex if `ρ (a • u + b • v) ≤ a * ρ u + b * ρ v` for all
nonnegative real scalars `a, b` with `a + b = 1`. -/
class IsConvex (ρ : FunctionModular 𝕜 Y) : Prop where
  /-- Modular convexity inequality on convex combinations. -/
  map_smul_add_le_convex :
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
      ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤
        ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v

/-- Characterization of `FunctionModular.IsConvex`. -/
theorem isConvex_iff (ρ : FunctionModular 𝕜 Y) :
    ρ.IsConvex ↔ ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v : Y,
      ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤
        ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v :=
  ⟨fun h _ _ ha hb hab u v ↦ h.map_smul_add_le_convex ha hb hab u v, fun h ↦ ⟨h⟩⟩

/-- Convex combination inequality for a convex function modular `ρ`. -/
theorem map_smul_add_le_convex (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤
      ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v :=
  IsConvex.map_smul_add_le_convex ha hb hab u v

end Basic

section RealScalarBasic

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Real-scalar modular pseudoconvexity: `0 ≤ a`, `0 ≤ b`, and `a + b = 1` imply
`ρ (a • u + b • v) ≤ ρ u + ρ v`. -/
theorem map_real_smul_add_le (ρ : FunctionModular ℝ Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    ρ (a • u + b • v) ≤ ρ u + ρ v := ρ.map_smul_add_le ha hb hab u v

/-- Real-scalar convex combination inequality for a convex modular `ρ` over `ℝ`. -/
theorem map_real_smul_add_le_convex (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : Y) :
    ρ (a • u + b • v) ≤ ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v :=
  ρ.map_smul_add_le_convex ha hb hab u v

end RealScalarBasic

/-! ### Finite Real-Valued Modular Constructor -/

section OfRealFun

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Construct a `FunctionModular 𝕜 Y` from a finite nonnegative real-valued functional
`ρ₀ : Y → ℝ` via `u ↦ ENNReal.ofReal (ρ₀ u)`. -/
noncomputable def ofRealFun (ρ₀ : Y → ℝ) (h_nonneg : ∀ u, 0 ≤ ρ₀ u)
    (h_zero : ∀ u, ρ₀ u = 0 ↔ u = 0)
    (h_unit : ∀ {α : 𝕜}, ‖α‖ = 1 → ∀ u, ρ₀ (α • u) = ρ₀ u)
    (h_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
      ρ₀ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ₀ u + ρ₀ v) :
    FunctionModular 𝕜 Y where
  toFun u := ENNReal.ofReal (ρ₀ u)
  map_eq_zero_iff' u := by
    rw [ENNReal.ofReal_eq_zero]
    exact ⟨fun h ↦ (h_zero u).1 (le_antisymm h (h_nonneg u)), fun h ↦ ((h_zero u).2 h).le⟩
  map_smul_of_norm_eq_one' hα u := by rw [h_unit hα u]
  map_smul_add_le' ha hb hab u v :=
    (ENNReal.ofReal_le_ofReal (h_add ha hb hab u v)).trans_eq
      (ENNReal.ofReal_add (h_nonneg u) (h_nonneg v))

section OfRealFunAPI

variable (ρ₀ : Y → ℝ) (h_nonneg : ∀ u, 0 ≤ ρ₀ u) (h_zero : ∀ u, ρ₀ u = 0 ↔ u = 0)
  (h_unit : ∀ {α : 𝕜}, ‖α‖ = 1 → ∀ u, ρ₀ (α • u) = ρ₀ u)
  (h_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
    ρ₀ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ₀ u + ρ₀ v)

/-- Definitional unfolding of `FunctionModular.ofRealFun` on elements of `Y`. -/
theorem ofRealFun_def (u : Y) :
    ofRealFun ρ₀ h_nonneg h_zero h_unit h_add u = ENNReal.ofReal (ρ₀ u) := rfl

@[simp, grind =] theorem ofRealFun_apply (u : Y) :
    ofRealFun ρ₀ h_nonneg h_zero h_unit h_add u = ENNReal.ofReal (ρ₀ u) := rfl

/-- Every modular constructed by `ofRealFun` takes finite values (`≠ ⊤`). -/
theorem ofRealFun_ne_top (u : Y) : ofRealFun ρ₀ h_nonneg h_zero h_unit h_add u ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Recovering the underlying real functional `ρ₀` from `ofRealFun` via `ENNReal.toReal`. -/
theorem toReal_ofRealFun (u : Y) : (ofRealFun ρ₀ h_nonneg h_zero h_unit h_add u).toReal = ρ₀ u :=
  ENNReal.toReal_ofReal (h_nonneg u)

/-- Order comparison of `ofRealFun` against `ENNReal.ofReal r` for `0 ≤ r`. -/
theorem ofRealFun_le_ofReal_iff {u : Y} {r : ℝ} (hr : 0 ≤ r) :
    ofRealFun ρ₀ h_nonneg h_zero h_unit h_add u ≤ ENNReal.ofReal r ↔ ρ₀ u ≤ r :=
  ENNReal.ofReal_le_ofReal_iff hr

/-- Real convexity of `ρ₀` implies `IsConvex` for `ofRealFun ρ₀`. -/
theorem isConvex_ofRealFun
    (h_conv : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
      ρ₀ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ a * ρ₀ u + b * ρ₀ v) :
    (ofRealFun ρ₀ h_nonneg h_zero h_unit h_add).IsConvex where
  map_smul_add_le_convex ha hb hab u v := by
    simp only [ofRealFun_apply]
    refine (ENNReal.ofReal_le_ofReal (h_conv ha hb hab u v)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg ha (h_nonneg u)) (mul_nonneg hb (h_nonneg v)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

end OfRealFunAPI
end OfRealFun

/-! ### Basic Modular Calculus -/

section Calculus

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Radial monotonicity along rays: for any function modular `ρ` (without assuming convexity),
`0 ≤ a ≤ b` implies `ρ (a • u) ≤ ρ (b • u)`. -/
theorem mono_smul (ρ : FunctionModular 𝕜 Y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Y) :
    ρ ((RCLike.ofReal a : 𝕜) • u) ≤ ρ ((RCLike.ofReal b : 𝕜) • u) := by
  rcases eq_or_lt_of_le (ha.trans hab) with rfl | hbpos
  · rw [le_antisymm hab ha]
  · have ht0 : 0 ≤ a / b := div_nonneg ha hbpos.le
    have hs0 : 0 ≤ 1 - a / b := sub_nonneg.2 ((div_le_one hbpos).2 hab)
    have hcomb : (RCLike.ofReal (a / b) : 𝕜) • ((RCLike.ofReal b : 𝕜) • u) +
        (RCLike.ofReal (1 - a / b) : 𝕜) • (0 : Y) = (RCLike.ofReal a : 𝕜) • u := by
      rw [smul_zero, add_zero, smul_smul, ← map_mul, div_mul_cancel₀ a hbpos.ne']
    rw [← hcomb]
    simpa using ρ.map_smul_add_le ht0 hs0 (add_sub_cancel (a / b) 1)
      ((RCLike.ofReal b : 𝕜) • u) 0

/-- Norm-monotone scalar scaling: `‖c₁‖ ≤ ‖c₂‖` implies `ρ (c₁ • u) ≤ ρ (c₂ • u)` for any
function modular `ρ`. -/
theorem mono_smul_of_norm_le (ρ : FunctionModular 𝕜 Y) {c₁ c₂ : 𝕜} (h : ‖c₁‖ ≤ ‖c₂‖) (u : Y) :
    ρ (c₁ • u) ≤ ρ (c₂ • u) := by
  rw [ρ.map_smul_eq_ofReal_norm c₁ u, ρ.map_smul_eq_ofReal_norm c₂ u]
  exact ρ.mono_smul (norm_nonneg c₁) h u

/-- Subconvex combination inequality for an arbitrary function modular: if `0 ≤ a`, `0 ≤ b`, and
`a + b ≤ 1`, then `ρ (a • u + b • v) ≤ ρ u + ρ v`. -/
theorem smul_add_le_of_add_le_one (ρ : FunctionModular 𝕜 Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (u v : Y) :
    ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤ ρ u + ρ v := by
  set s : ℝ := a + b
  rcases eq_or_lt_of_le (add_nonneg ha hb : 0 ≤ s) with hs0 | hspos
  · simp [le_antisymm (by linarith) ha, le_antisymm (by linarith) hb]
  · let w : Y := (RCLike.ofReal (a / s) : 𝕜) • u + (RCLike.ofReal (b / s) : 𝕜) • v
    have hw_eq : (RCLike.ofReal s : 𝕜) • w =
        (RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v := by
      dsimp only [w]
      rw [smul_add, smul_smul, smul_smul, ← map_mul, ← map_mul,
        mul_div_cancel₀ a hspos.ne', mul_div_cancel₀ b hspos.ne']
    rw [← hw_eq]
    exact (ρ.mono_smul hspos.le hab w).trans ((by simp : ρ ((RCLike.ofReal 1 : 𝕜) • w) = ρ w) ▸
      ρ.map_smul_add_le (div_nonneg ha hspos.le) (div_nonneg hb hspos.le)
        (by rw [← add_div, div_self hspos.ne']) u v)

private lemma polar_unit_decomp (c : 𝕜) :
    ∃ ω : 𝕜, ‖ω‖ = 1 ∧ c = (RCLike.ofReal ‖c‖ : 𝕜) * ω := by
  by_cases hc : c = 0
  · exact ⟨1, norm_one, by simp [hc]⟩
  · refine ⟨c / (RCLike.ofReal ‖c‖ : 𝕜), ?_, ?_⟩
    · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.2 hc)]
    · rw [mul_div_cancel₀ c (by simp [hc])]

/-- Balanced subconvex combination inequality over `𝕜`: if `‖c₁‖ + ‖c₂‖ ≤ 1`, then
`ρ (c₁ • u + c₂ • v) ≤ ρ u + ρ v`. -/
theorem map_smul_add_smul_le (ρ : FunctionModular 𝕜 Y) {c₁ c₂ : 𝕜}
    (h : ‖c₁‖ + ‖c₂‖ ≤ 1) (u v : Y) : ρ (c₁ • u + c₂ • v) ≤ ρ u + ρ v := by
  obtain ⟨ω₁, hω₁, hc₁⟩ := polar_unit_decomp c₁
  obtain ⟨ω₂, hω₂, hc₂⟩ := polar_unit_decomp c₂
  conv_lhs => rw [hc₁, hc₂, mul_smul, mul_smul]
  exact (ρ.smul_add_le_of_add_le_one (norm_nonneg c₁) (norm_nonneg c₂) h (ω₁ • u) (ω₂ • v)).trans_eq
    (by rw [ρ.map_smul_of_norm_eq_one hω₁, ρ.map_smul_of_norm_eq_one hω₂])

/-- Subconvex combination inequality for a convex modular: if `0 ≤ a`, `0 ≤ b`, and `a + b ≤ 1`,
then `ρ (a • u + b • v) ≤ ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v`. -/
theorem smul_add_le_convex_of_add_le_one (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (u v : Y) :
    ρ ((RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v) ≤
      ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v := by
  set s : ℝ := a + b
  rcases eq_or_lt_of_le (add_nonneg ha hb : 0 ≤ s) with hs0 | hspos
  · simp [le_antisymm (by linarith) ha, le_antisymm (by linarith) hb]
  · let w : Y := (RCLike.ofReal (a / s) : 𝕜) • u + (RCLike.ofReal (b / s) : 𝕜) • v
    have hw_eq : (RCLike.ofReal s : 𝕜) • w + (RCLike.ofReal (1 - s) : 𝕜) • (0 : Y) =
        (RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v := by
      dsimp only [w]
      rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul, ← map_mul, ← map_mul,
        mul_div_cancel₀ a hspos.ne', mul_div_cancel₀ b hspos.ne']
    rw [← hw_eq]
    calc
      ρ ((RCLike.ofReal s : 𝕜) • w + (RCLike.ofReal (1 - s) : 𝕜) • (0 : Y)) ≤
          ENNReal.ofReal s * ρ w + ENNReal.ofReal (1 - s) * ρ 0 :=
        ρ.map_smul_add_le_convex hspos.le (sub_nonneg.2 hab) (add_sub_cancel s 1) w 0
      _ = ENNReal.ofReal s * ρ w := by simp
      _ ≤ ENNReal.ofReal s * (ENNReal.ofReal (a / s) * ρ u + ENNReal.ofReal (b / s) * ρ v) :=
        mul_le_mul_right (ρ.map_smul_add_le_convex (div_nonneg ha hspos.le)
          (div_nonneg hb hspos.le) (by rw [← add_div, div_self hspos.ne']) u v) _
      _ = ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hspos.le,
          ← ENNReal.ofReal_mul hspos.le, mul_div_cancel₀ a hspos.ne',
          mul_div_cancel₀ b hspos.ne']

/-- Balanced scalar contraction for a convex modular: `‖c‖ ≤ 1` implies
`ρ (c • u) ≤ ENNReal.ofReal ‖c‖ * ρ u`. -/
theorem map_smul_le_of_norm_le_one (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {c : 𝕜}
    (hc : ‖c‖ ≤ 1) (u : Y) : ρ (c • u) ≤ ENNReal.ofReal ‖c‖ * ρ u := by
  rw [ρ.map_smul_eq_ofReal_norm c u]
  simpa using ρ.smul_add_le_convex_of_add_le_one (norm_nonneg c) le_rfl (by simpa using hc) u 0

/-- Balanced subconvex combination inequality for a convex modular over `𝕜`: if
`‖c₁‖ + ‖c₂‖ ≤ 1`, then
`ρ (c₁ • u + c₂ • v) ≤ ENNReal.ofReal ‖c₁‖ * ρ u + ENNReal.ofReal ‖c₂‖ * ρ v`. -/
theorem map_smul_add_smul_le_convex (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {c₁ c₂ : 𝕜}
    (h : ‖c₁‖ + ‖c₂‖ ≤ 1) (u v : Y) :
    ρ (c₁ • u + c₂ • v) ≤ ENNReal.ofReal ‖c₁‖ * ρ u + ENNReal.ofReal ‖c₂‖ * ρ v := by
  obtain ⟨ω₁, hω₁, hc₁⟩ := polar_unit_decomp c₁
  obtain ⟨ω₂, hω₂, hc₂⟩ := polar_unit_decomp c₂
  conv_lhs => rw [hc₁, hc₂, mul_smul, mul_smul]
  exact (ρ.smul_add_le_convex_of_add_le_one (norm_nonneg c₁) (norm_nonneg c₂) h
    (ω₁ • u) (ω₂ • v)).trans_eq
    (by rw [ρ.map_smul_of_norm_eq_one hω₁, ρ.map_smul_of_norm_eq_one hω₂])

/-- Finite subconvex Jensen inequality for a convex modular: if `0 ≤ w i` for all `i ∈ s` and
`∑ i ∈ s, w i ≤ 1`, then
`ρ (∑ i ∈ s, w i • u i) ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * ρ (u i)`. -/
theorem map_sum_smul_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) (u : ι → Y) :
    ρ (∑ i ∈ s, (RCLike.ofReal (w i) : 𝕜) • u i) ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * ρ (u i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    set S : ℝ := ∑ i ∈ s, w i
    have haS : w a + S ≤ 1 := by simpa [Finset.sum_insert ha, S] using hsum
    rcases eq_or_lt_of_le (Finset.sum_nonneg hws : 0 ≤ S) with hSeq | hSpos
    · have hw_zero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws).1 hSeq.symm
      rw [Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi], add_zero]
      have hle : ρ ((RCLike.ofReal (w a) : 𝕜) • u a) ≤ ENNReal.ofReal (w a) * ρ (u a) := by
        simpa [abs_of_nonneg hwa] using ρ.map_smul_le_of_norm_le_one
          (c := (RCLike.ofReal (w a) : 𝕜)) (by rw [RCLike.norm_ofReal, abs_of_nonneg hwa]; linarith)
          (u a)
      exact hle.trans le_self_add
    · let vSum : Y := ∑ i ∈ s, (RCLike.ofReal (w i / S) : 𝕜) • u i
      have hv_eq : (RCLike.ofReal S : 𝕜) • vSum = ∑ i ∈ s, (RCLike.ofReal (w i) : 𝕜) • u i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← map_mul, mul_div_cancel₀ (w i) hSpos.ne']
      have hsum_div : ∑ i ∈ s, w i / S ≤ 1 := by
        have hdiv : ∑ i ∈ s, w i / S = S * S⁻¹ := by
          simpa [S, div_eq_mul_inv] using (Finset.sum_mul s w S⁻¹).symm
        rw [hdiv, mul_inv_cancel₀ hSpos.ne']
      rw [← hv_eq]
      calc
        ρ ((RCLike.ofReal (w a) : 𝕜) • u a + (RCLike.ofReal S : 𝕜) • vSum) ≤
            ENNReal.ofReal (w a) * ρ (u a) + ENNReal.ofReal S * ρ vSum :=
          ρ.smul_add_le_convex_of_add_le_one hwa hSpos.le haS (u a) vSum
        _ ≤ ENNReal.ofReal (w a) * ρ (u a) +
              ENNReal.ofReal S * ∑ i ∈ s, ENNReal.ofReal (w i / S) * ρ (u i) := by
          gcongr
          exact ih (fun i hi ↦ div_nonneg (hws i hi) hSpos.le) hsum_div
        _ = ENNReal.ofReal (w a) * ρ (u a) + ∑ i ∈ s, ENNReal.ofReal (w i) * ρ (u i) := by
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hSpos.le, mul_div_cancel₀ (w i) hSpos.ne']

/-- Balanced finite Jensen inequality for `𝕜`-valued weights satisfying `∑ i ∈ s, ‖c i‖ ≤ 1`. -/
theorem map_sum_norm_smul_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {ι : Type*} (s : Finset ι)
    {c : ι → 𝕜} (hsum : ∑ i ∈ s, ‖c i‖ ≤ 1) (u : ι → Y) :
    ρ (∑ i ∈ s, c i • u i) ≤ ∑ i ∈ s, ENNReal.ofReal ‖c i‖ * ρ (u i) := by
  choose ω hω hc using fun i ↦ polar_unit_decomp (c i)
  have hsum_eq : (∑ i ∈ s, c i • u i) = ∑ i ∈ s, (RCLike.ofReal ‖c i‖ : 𝕜) • (ω i • u i) :=
    Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hc i, mul_smul]
  rw [hsum_eq]
  refine (ρ.map_sum_smul_le s (fun i _ ↦ norm_nonneg (c i)) hsum (fun i ↦ ω i • u i)).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ρ.map_smul_of_norm_eq_one (hω i)]

end Calculus

section RealScalarCalculus

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Real-scalar radial monotonicity: `0 ≤ a ≤ b` implies `ρ (a • u) ≤ ρ (b • u)`. -/
theorem mono_real_smul (ρ : FunctionModular ℝ Y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Y) :
    ρ (a • u) ≤ ρ (b • u) := ρ.mono_smul ha hab u

/-- Real-scalar subconvex combination bound without convexity: `0 ≤ a`, `0 ≤ b`, `a + b ≤ 1`
imply `ρ (a • u + b • v) ≤ ρ u + ρ v`. -/
theorem real_smul_add_le_of_add_le_one (ρ : FunctionModular ℝ Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (u v : Y) :
    ρ (a • u + b • v) ≤ ρ u + ρ v := ρ.smul_add_le_of_add_le_one ha hb hab u v

/-- Real-scalar convex subconvex combination bound: `0 ≤ a`, `0 ≤ b`, `a + b ≤ 1` imply
`ρ (a • u + b • v) ≤ ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v`. -/
theorem real_smul_add_le_convex_of_add_le_one (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (u v : Y) :
    ρ (a • u + b • v) ≤ ENNReal.ofReal a * ρ u + ENNReal.ofReal b * ρ v :=
  ρ.smul_add_le_convex_of_add_le_one ha hb hab u v

/-- Real-scalar finite Jensen inequality for a convex modular over `ℝ`. -/
theorem map_sum_real_smul_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) (u : ι → Y) :
    ρ (∑ i ∈ s, w i • u i) ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * ρ (u i) :=
  ρ.map_sum_smul_le s hw hsum u

end RealScalarCalculus

/-! ### Modular Vector Space and Restricted Modular -/

section ModularSpace

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- The Nakano–Musielak modular vector space `Y_ρ = {u : Y | ρ (c • u) → 0 as c → 0}` as a
`𝕜`-submodule of `Y`. -/
def space (ρ : FunctionModular 𝕜 Y) : Submodule 𝕜 Y where
  carrier := {u : Y | Filter.Tendsto (fun c : 𝕜 ↦ ρ (c • u)) (𝓝 0) (𝓝 0)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    have hmul : Filter.Tendsto (fun c : 𝕜 ↦ (2 : 𝕜) * c) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : 𝕜))).mul (tendsto_id (x := 𝓝 (0 : 𝕜)))
    have hle : ∀ c : 𝕜, ρ (c • (u + v)) ≤ ρ (((2 : 𝕜) * c) • u) + ρ (((2 : 𝕜) * c) • v) := by
      intro c
      have hhalf : (RCLike.ofReal (1 / 2) : 𝕜) * ((2 : 𝕜) * c) = c := by
        have hcast : (RCLike.ofReal (1 / 2) : 𝕜) = (2 : 𝕜)⁻¹ := by simp [map_ofNat]
        rw [hcast, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
      have hsplit : c • (u + v) = (RCLike.ofReal (1 / 2) : 𝕜) • (((2 : 𝕜) * c) • u) +
          (RCLike.ofReal (1 / 2) : 𝕜) • (((2 : 𝕜) * c) • v) := by
        rw [smul_add, smul_smul, smul_smul, hhalf]
      rw [hsplit]
      exact ρ.map_smul_add_le (by norm_num) (by norm_num) (by norm_num) _ _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hu.comp hmul).add (hv.comp hmul)) (fun _ ↦ bot_le) hle
  smul_mem' a {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    have hmul : Filter.Tendsto (fun c : 𝕜 ↦ c * a) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : 𝕜))).mul (tendsto_const_nhds (x := a))
    simpa only [Function.comp_def, smul_smul] using hu.comp hmul

/-- Membership characterization for `FunctionModular.space`. -/
theorem mem_space_iff (ρ : FunctionModular 𝕜 Y) {u : Y} :
    u ∈ ρ.space ↔ Filter.Tendsto (fun c : 𝕜 ↦ ρ (c • u)) (𝓝 0) (𝓝 0) := Iff.rfl

/-- Real-scalar characterization of membership in the modular vector space `ρ.space`:
`u ∈ ρ.space` if and only if `ρ ((RCLike.ofReal t : 𝕜) • u) → 0` as `t → 0` in `ℝ`. -/
theorem mem_space_iff_real (ρ : FunctionModular 𝕜 Y) {u : Y} :
    u ∈ ρ.space ↔ Filter.Tendsto (fun t : ℝ ↦ ρ ((RCLike.ofReal t : 𝕜) • u)) (𝓝 0) (𝓝 0) := by
  rw [ρ.mem_space_iff]
  refine ⟨fun hu ↦ hu.comp ?_, fun ht ↦ ?_⟩
  · simpa using (RCLike.continuous_ofReal : Continuous (RCLike.ofReal : ℝ → 𝕜)).tendsto (0 : ℝ)
  · have hnorm : Filter.Tendsto (fun c : 𝕜 ↦ ‖c‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := 𝕜)).tendsto (0 : 𝕜)
    simpa only [Function.comp_def, ← ρ.map_smul_eq_ofReal_norm] using ht.comp hnorm

/-- For a convex modular `ρ`, `u ∈ ρ.space` if and only if `ρ ((RCLike.ofReal r : 𝕜) • u) ≠ ⊤`
for some `r > 0`. -/
theorem mem_space_iff_exists_smul_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y} :
    u ∈ ρ.space ↔ ∃ r : ℝ, 0 < r ∧ ρ ((RCLike.ofReal r : 𝕜) • u) ≠ ⊤ := by
  rw [ρ.mem_space_iff_real]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, htop⟩ ↦ ?_⟩
  · rcases Metric.mem_nhds_iff.1 ((ENNReal.tendsto_nhds_zero.1 h) 1 one_pos) with ⟨δ, hδ, hball⟩
    refine ⟨δ / 2, half_pos hδ, ne_top_of_le_ne_top ENNReal.one_ne_top (hball ?_)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  · set v : Y := (RCLike.ofReal r : 𝕜) • u
    have hdiv : Continuous fun t : ℝ ↦ ENNReal.ofReal |t / r| :=
      ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_id'.div_const r))
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ENNReal.ofReal |t / r| * ρ v) (𝓝 0) (𝓝 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ ENNReal.ofReal |t / r|) (𝓝 0) (𝓝 0) := by
        simpa [div_zero] using hdiv.tendsto (0 : ℝ)
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr htop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have htr : |t / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact (by simpa [Metric.mem_ball, dist_zero_right] using ht : |t| < r).le
    have hmul : (RCLike.ofReal (t / r) : 𝕜) • v = (RCLike.ofReal t : 𝕜) • u := by
      dsimp only [v]; rw [smul_smul, ← map_mul, div_mul_cancel₀ t hr.ne']
    rw [← hmul]
    have hle := ρ.map_smul_le_of_norm_le_one (c := (RCLike.ofReal (t / r) : 𝕜))
      (by rwa [RCLike.norm_ofReal]) v
    rwa [RCLike.norm_ofReal] at hle

/-- Any element with finite modular value under a convex modular belongs to `ρ.space`. -/
theorem mem_space_of_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {u : Y} (hu : ρ u ≠ ⊤) :
    u ∈ ρ.space := ρ.mem_space_iff_exists_smul_ne_top.2 ⟨1, one_pos, by simpa using hu⟩

/-- An everywhere-finite convex modular has modular vector space `ρ.space = ⊤`. -/
theorem space_eq_top_of_ne_top (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] (hfin : ∀ u, ρ u ≠ ⊤) :
    ρ.space = ⊤ := eq_top_iff.2 fun u _ ↦ ρ.mem_space_of_ne_top (hfin u)

/-- Restriction of a function modular `ρ : FunctionModular 𝕜 Y` to its modular vector space
`ρ.space`. -/
def restrictSpace (ρ : FunctionModular 𝕜 Y) : FunctionModular 𝕜 ρ.space where
  toFun u := ρ u.val
  map_eq_zero_iff' u := (ρ.map_eq_zero_iff u.val).trans Submodule.coe_eq_zero
  map_smul_of_norm_eq_one' hα u := ρ.map_smul_of_norm_eq_one hα u.val
  map_smul_add_le' ha hb hab u v := ρ.map_smul_add_le ha hb hab u.val v.val

/-- Definitional unfolding of `FunctionModular.restrictSpace`. -/
theorem restrictSpace_def (ρ : FunctionModular 𝕜 Y) (u : ρ.space) : ρ.restrictSpace u = ρ u.val :=
    rfl

@[simp, grind =] theorem restrictSpace_apply (ρ : FunctionModular 𝕜 Y) (u : ρ.space) :
    ρ.restrictSpace u = ρ u.val := rfl

/-- Convexity of `ρ` is inherited by `ρ.restrictSpace`. -/
instance instIsConvexRestrictSpace (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] :
    ρ.restrictSpace.IsConvex where
  map_smul_add_le_convex ha hb hab u v := ρ.map_smul_add_le_convex ha hb hab u.val v.val

/-- The modular vector space of `ρ.restrictSpace` is the whole space `⊤`. -/
@[simp] theorem space_restrictSpace (ρ : FunctionModular 𝕜 Y) : ρ.restrictSpace.space = ⊤ :=
  eq_top_iff.2 fun u _ ↦ ρ.restrictSpace.mem_space_iff.2 u.property

end ModularSpace

/-! ### Modular Convergence, Cauchy Sequences, Completeness, Fatou, and `Δ_k` -/

section ConvergenceAndGrowth

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]

/-- Modular convergence along a filter `l`: `u` `ρ`-converges to `x` if `ρ (u i - x) → 0`. -/
def Tendsto (ρ : FunctionModular 𝕜 Y) {ι : Type*} (u : ι → Y) (l : Filter ι) (x : Y) : Prop :=
  Filter.Tendsto (fun i ↦ ρ (u i - x)) l (𝓝 0)

/-- Definitional unfolding of `FunctionModular.Tendsto`. -/
theorem tendsto_def (ρ : FunctionModular 𝕜 Y) {ι : Type*} (u : ι → Y) (l : Filter ι) (x : Y) :
    ρ.Tendsto u l x = Filter.Tendsto (fun i ↦ ρ (u i - x)) l (𝓝 0) := rfl

/-- Logical equivalence unfolding `FunctionModular.Tendsto`. -/
theorem tendsto_iff (ρ : FunctionModular 𝕜 Y) {ι : Type*} {u : ι → Y} {l : Filter ι} {x : Y} :
    ρ.Tendsto u l x ↔ Filter.Tendsto (fun i ↦ ρ (u i - x)) l (𝓝 0) := Iff.rfl

/-- Constant families `ρ`-converge to their constant value along every filter. -/
@[simp] theorem tendsto_const (ρ : FunctionModular 𝕜 Y) {ι : Type*} (l : Filter ι) (x : Y) :
    ρ.Tendsto (fun _ ↦ x) l x := by simpa [tendsto_iff] using tendsto_const_nhds

/-- Uniqueness of modular limits along any nontrivial filter `[l.NeBot]`. -/
theorem tendsto_unique (ρ : FunctionModular 𝕜 Y) {ι : Type*} {u : ι → Y} {l : Filter ι} [l.NeBot]
    {x y : Y} (hx : ρ.Tendsto u l x) (hy : ρ.Tendsto u l y) : x = y := by
  have hle : ∀ i, ρ ((RCLike.ofReal (1 / 2) : 𝕜) • (x - y)) ≤ ρ (u i - y) + ρ (u i - x) := by
    intro i
    have hsplit : (RCLike.ofReal (1 / 2) : 𝕜) • (x - y) =
        (RCLike.ofReal (1 / 2) : 𝕜) • (u i - y) + (RCLike.ofReal (1 / 2) : 𝕜) • (x - u i) := by
      rw [← smul_add, sub_add_sub_cancel']
    rw [hsplit, ← ρ.map_sub_rev x (u i)]
    exact ρ.map_smul_add_le (by norm_num) (by norm_num) (by norm_num) (u i - y) (x - u i)
  have hzero : ρ ((RCLike.ofReal (1 / 2) : 𝕜) • (x - y)) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto' (by simpa using hy.add hx) hle)
  have hhalf_ne : (RCLike.ofReal (1 / 2) : 𝕜) ≠ 0 := by simp [map_ofNat]
  exact sub_eq_zero.1 ((smul_eq_zero.1 ((ρ.map_eq_zero_iff _).1 hzero)).resolve_left hhalf_ne)

/-- Translation invariance of modular convergence: `u i → x` implies `u i + a → x + a`. -/
theorem tendsto_add_const (ρ : FunctionModular 𝕜 Y) {ι : Type*} {u : ι → Y} {l : Filter ι}
    {x : Y} (h : ρ.Tendsto u l x) (a : Y) : ρ.Tendsto (fun i ↦ u i + a) l (x + a) := by
  simpa only [tendsto_iff, add_sub_add_right_eq_sub] using h

/-- Translation equivalence of modular convergence: `u i + a → x + a` if and only if `u i → x`. -/
@[simp] theorem tendsto_add_const_iff (ρ : FunctionModular 𝕜 Y) {ι : Type*} {u : ι → Y}
    {l : Filter ι} {x a : Y} : ρ.Tendsto (fun i ↦ u i + a) l (x + a) ↔ ρ.Tendsto u l x := by
  simp [tendsto_iff]

/-- Subconvex linear combinations preserve modular convergence: for `0 ≤ a`, `0 ≤ b`, and
`a + b ≤ 1`, `u i → x` and `v i → y` imply `a • u i + b • v i → a • x + b • y`. -/
theorem tendsto_smul_add_smul (ρ : FunctionModular 𝕜 Y) {ι : Type*} {u v : ι → Y} {l : Filter ι}
    {x y : Y} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hu : ρ.Tendsto u l x) (hv : ρ.Tendsto v l y) :
    ρ.Tendsto (fun i ↦ (RCLike.ofReal a : 𝕜) • u i + (RCLike.ofReal b : 𝕜) • v i) l
      ((RCLike.ofReal a : 𝕜) • x + (RCLike.ofReal b : 𝕜) • y) := by
  rw [tendsto_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hu.add hv) (fun _ ↦ bot_le) fun i ↦ ?_
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact ρ.smul_add_le_of_add_le_one ha hb hab (u i - x) (v i - y)

/-- Scalar multiplication by any `c : 𝕜` with `‖c‖ ≤ 1` preserves modular convergence. -/
theorem tendsto_smul_of_norm_le_one (ρ : FunctionModular 𝕜 Y) {ι : Type*} {u : ι → Y}
    {l : Filter ι} {x : Y} {c : 𝕜} (hc : ‖c‖ ≤ 1) (hu : ρ.Tendsto u l x) :
    ρ.Tendsto (fun i ↦ c • u i) l (c • x) := by
  rw [tendsto_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ ↦ bot_le) fun i ↦ ?_
  rw [← smul_sub]
  simpa using ρ.mono_smul_of_norm_le (c₁ := c) (c₂ := 1) (by simpa using hc) (u i - x)

@[simp, grind =] theorem tendsto_restrictSpace_iff (ρ : FunctionModular 𝕜 Y) {ι : Type*}
    {u : ι → ρ.space} {l : Filter ι} {x : ρ.space} :
    ρ.restrictSpace.Tendsto u l x ↔ ρ.Tendsto (fun i ↦ (u i : Y)) l (x : Y) := Iff.rfl

/-- A sequence `u : ℕ → Y` is `ρ`-Cauchy if `ρ (u n - u m) → 0` as `(n, m) → ∞`. -/
def IsCauchySeq (ρ : FunctionModular 𝕜 Y) (u : ℕ → Y) : Prop :=
  Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ (u p.1 - u p.2)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `FunctionModular.IsCauchySeq`. -/
theorem isCauchySeq_def (ρ : FunctionModular 𝕜 Y) (u : ℕ → Y) :
    ρ.IsCauchySeq u = Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ (u p.1 - u p.2)) Filter.atTop (𝓝 0) := rfl

/-- Epsilon-`N` characterization of modular Cauchy sequences: `ρ.IsCauchySeq u` holds if and only
if for every `ε > 0` there exists `N` such that `ρ (u n - u m) < ε` whenever `m ≥ N` and
`n ≥ N`. -/
theorem isCauchySeq_iff (ρ : FunctionModular 𝕜 Y) {u : ℕ → Y} :
    ρ.IsCauchySeq u ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ρ (u n - u m) < ε := by
  rw [isCauchySeq_def]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  · rcases Filter.mem_atTop_sets.1 (h.eventually (Iio_mem_nhds hε)) with ⟨p₀, hp₀⟩
    exact ⟨max p₀.1 p₀.2, fun m hm n hn ↦
      hp₀ (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact Filter.mem_atTop_sets.2 ⟨(N, N), fun p hp ↦ (hN p.2 hp.2 p.1 hp.1).le⟩

/-- Strict-order Cauchy criterion: to prove `ρ.IsCauchySeq u` it suffices to bound
`ρ (u n - u m) < ε` for `n > m ≥ N`. -/
theorem isCauchySeq_iff_gt (ρ : FunctionModular 𝕜 Y) {u : ℕ → Y} :
    ρ.IsCauchySeq u ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n > m, ρ (u n - u m) < ε := by
  rw [ρ.isCauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hmn ↦ hN m hm n (hm.trans hmn.le)⟩
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hN m hm n hlt
    · simpa using hε
    · rw [ρ.map_sub_rev]; exact hN n hn m hgt

@[simp, grind =] theorem isCauchySeq_restrictSpace_iff (ρ : FunctionModular 𝕜 Y)
    {u : ℕ → ρ.space} :
    ρ.restrictSpace.IsCauchySeq u ↔ ρ.IsCauchySeq (fun n ↦ (u n : Y)) := Iff.rfl

/-- Modular sequential completeness of a subset `C ⊆ Y`: every `ρ`-Cauchy sequence in `C`
`ρ`-converges to an element of `C`. -/
def IsComplete (ρ : FunctionModular 𝕜 Y) (C : Set Y) : Prop :=
  ∀ u : ℕ → Y, (∀ n, u n ∈ C) → ρ.IsCauchySeq u → ∃ x ∈ C, ρ.Tendsto u Filter.atTop x

/-- Definitional unfolding of `FunctionModular.IsComplete`. -/
theorem isComplete_def (ρ : FunctionModular 𝕜 Y) (C : Set Y) :
    ρ.IsComplete C =
      ∀ u : ℕ → Y, (∀ n, u n ∈ C) → ρ.IsCauchySeq u → ∃ x ∈ C, ρ.Tendsto u Filter.atTop x := rfl

/-- Logical equivalence unfolding `FunctionModular.IsComplete`. -/
theorem isComplete_iff (ρ : FunctionModular 𝕜 Y) {C : Set Y} :
    ρ.IsComplete C ↔
      ∀ u : ℕ → Y, (∀ n, u n ∈ C) → ρ.IsCauchySeq u → ∃ x ∈ C, ρ.Tendsto u Filter.atTop x :=
  Iff.rfl

/-- A modular space `Y_ρ` is `ρ`-complete if `(ρ.space : Set Y)` is `ρ`-complete. -/
def IsCompleteSpace (ρ : FunctionModular 𝕜 Y) : Prop := ρ.IsComplete (ρ.space : Set Y)

/-- Definitional unfolding of `FunctionModular.IsCompleteSpace`. -/
theorem isCompleteSpace_def (ρ : FunctionModular 𝕜 Y) :
    ρ.IsCompleteSpace = ρ.IsComplete (ρ.space : Set Y) := rfl

/-- Subtype equivalence for `IsCompleteSpace` in terms of `ρ.restrictSpace` on `ρ.space`. -/
theorem isCompleteSpace_iff_subtype (ρ : FunctionModular 𝕜 Y) :
    ρ.IsCompleteSpace ↔ ∀ u : ℕ → ρ.space, ρ.restrictSpace.IsCauchySeq u →
      ∃ x : ρ.space, ρ.restrictSpace.Tendsto u Filter.atTop x := by
  rw [isCompleteSpace_def, isComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu hc ↦ ?_⟩
  · rcases h (fun n ↦ (u n : Y)) (fun n ↦ (u n).property) hu with ⟨x, hx, hlim⟩
    exact ⟨⟨x, hx⟩, hlim⟩
  · rcases h (fun n ↦ ⟨u n, hu n⟩) hc with ⟨x, hlim⟩
    exact ⟨x.val, x.property, hlim⟩

/-- `ρ.restrictSpace` is a complete modular space if and only if `ρ` is `IsCompleteSpace`. -/
theorem isCompleteSpace_restrictSpace_iff (ρ : FunctionModular 𝕜 Y) :
    ρ.restrictSpace.IsCompleteSpace ↔ ρ.IsCompleteSpace := by
  rw [isCompleteSpace_def, ρ.space_restrictSpace, Submodule.top_coe, isComplete_iff,
    ρ.isCompleteSpace_iff_subtype]
  exact ⟨fun h u hc ↦ by obtain ⟨x, -, hx⟩ := h u (fun _ ↦ trivial) hc; exact ⟨x, hx⟩,
    fun h u _ hc ↦ by obtain ⟨x, hx⟩ := h u hc; exact ⟨x, trivial, hx⟩⟩

/-- The Fatou property on the modular vector space `Y_ρ`: `ρ x ≤ liminf_{n → ∞} ρ (u n)` whenever
`u n, x ∈ ρ.space` and `u n` `ρ`-converges to `x`. -/
def HasFatouProperty (ρ : FunctionModular 𝕜 Y) : Prop :=
  ∀ (u : ℕ → Y) (x : Y), (∀ n, u n ∈ ρ.space) → x ∈ ρ.space →
    ρ.Tendsto u Filter.atTop x → ρ x ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop

/-- Definitional unfolding of `FunctionModular.HasFatouProperty`. -/
theorem hasFatouProperty_def (ρ : FunctionModular 𝕜 Y) :
    ρ.HasFatouProperty = ∀ (u : ℕ → Y) (x : Y), (∀ n, u n ∈ ρ.space) → x ∈ ρ.space →
      ρ.Tendsto u Filter.atTop x → ρ x ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop := rfl

/-- Logical equivalence unfolding `FunctionModular.HasFatouProperty`. -/
theorem hasFatouProperty_iff (ρ : FunctionModular 𝕜 Y) :
    ρ.HasFatouProperty ↔ ∀ (u : ℕ → Y) (x : Y), (∀ n, u n ∈ ρ.space) → x ∈ ρ.space →
      ρ.Tendsto u Filter.atTop x → ρ x ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop := Iff.rfl

/-- Global Fatou property on the ambient space `Y`: `ρ x ≤ liminf_{n → ∞} ρ (u n)` whenever
`u n` `ρ`-converges to `x`. -/
def HasGlobalFatou (ρ : FunctionModular 𝕜 Y) : Prop :=
  ∀ (u : ℕ → Y) (x : Y),
    ρ.Tendsto u Filter.atTop x → ρ x ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop

/-- Definitional unfolding of `FunctionModular.HasGlobalFatou`. -/
theorem hasGlobalFatou_def (ρ : FunctionModular 𝕜 Y) :
    ρ.HasGlobalFatou = ∀ (u : ℕ → Y) (x : Y),
      ρ.Tendsto u Filter.atTop x → ρ x ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop := rfl

/-- Logical equivalence unfolding `FunctionModular.HasGlobalFatou`. -/
theorem hasGlobalFatou_iff (ρ : FunctionModular 𝕜 Y) :
    ρ.HasGlobalFatou ↔ ∀ (u : ℕ → Y) (x : Y),
      ρ.Tendsto u Filter.atTop x → ρ x ≤ Filter.liminf (fun n ↦ ρ (u n)) Filter.atTop := Iff.rfl

/-- The global Fatou property on `Y` implies the Fatou property on `ρ.space`. -/
theorem HasGlobalFatou.hasFatouProperty {ρ : FunctionModular 𝕜 Y} (h : ρ.HasGlobalFatou) :
    ρ.HasFatouProperty := fun u x _ _ ht ↦ h u x ht

/-- `ρ.restrictSpace` satisfies `HasGlobalFatou` if and only if `ρ` satisfies `HasFatouProperty`. -/
theorem hasGlobalFatou_restrictSpace_iff (ρ : FunctionModular 𝕜 Y) :
    ρ.restrictSpace.HasGlobalFatou ↔ ρ.HasFatouProperty :=
  ⟨fun h u x hu hx ht ↦ h (fun n ↦ ⟨u n, hu n⟩) ⟨x, hx⟩ ht,
    fun h u x ht ↦ h (fun n ↦ (u n : Y)) (x : Y) (fun n ↦ (u n).property) x.property ht⟩

/-- `ρ.restrictSpace` satisfies `HasFatouProperty` if and only if `ρ` satisfies
`HasFatouProperty`. -/
theorem hasFatouProperty_restrictSpace_iff (ρ : FunctionModular 𝕜 Y) :
    ρ.restrictSpace.HasFatouProperty ↔ ρ.HasFatouProperty :=
  ⟨fun h ↦ ρ.hasGlobalFatou_restrictSpace_iff.1 fun u x ht ↦
      h u x (fun _ ↦ by simp) (by simp) ht,
    fun h ↦ (ρ.hasGlobalFatou_restrictSpace_iff.2 h).hasFatouProperty⟩

/-- Closedness of modular sublevel bounds under `HasFatouProperty`: if `u n → x` in `ρ.space` and
`ρ (u n) ≤ M` eventually, then `ρ x ≤ M`. -/
theorem HasFatouProperty.le_of_eventually_le {ρ : FunctionModular 𝕜 Y} (hF : ρ.HasFatouProperty)
    {u : ℕ → Y} {x : Y} {M : ℝ≥0∞} (hu : ∀ n, u n ∈ ρ.space) (hx : x ∈ ρ.space)
    (ht : ρ.Tendsto u Filter.atTop x) (hM : ∀ᶠ n in Filter.atTop, ρ (u n) ≤ M) : ρ x ≤ M :=
  (hF u x hu hx ht).trans (Filter.liminf_le_of_frequently_le' hM.frequently)

/-- Closedness of modular sublevel bounds under `HasGlobalFatou`. -/
theorem HasGlobalFatou.le_of_eventually_le {ρ : FunctionModular 𝕜 Y} (hF : ρ.HasGlobalFatou)
    {u : ℕ → Y} {x : Y} {M : ℝ≥0∞} (ht : ρ.Tendsto u Filter.atTop x)
    (hM : ∀ᶠ n in Filter.atTop, ρ (u n) ≤ M) : ρ x ≤ M :=
  (hF u x ht).trans (Filter.liminf_le_of_frequently_le' hM.frequently)

/-- The `Δ_k`-condition on `ρ.space` with constant `τ`: `0 < τ` and
`ρ (k • u) ≤ ENNReal.ofReal τ * ρ u` for all `u ∈ ρ.space`. -/
def HasDeltaK (ρ : FunctionModular 𝕜 Y) (k τ : ℝ) : Prop :=
  0 < τ ∧ ∀ u ∈ ρ.space, ρ ((RCLike.ofReal k : 𝕜) • u) ≤ ENNReal.ofReal τ * ρ u

/-- Definitional unfolding of `FunctionModular.HasDeltaK`. -/
theorem hasDeltaK_def (ρ : FunctionModular 𝕜 Y) (k τ : ℝ) :
    ρ.HasDeltaK k τ =
      (0 < τ ∧ ∀ u ∈ ρ.space, ρ ((RCLike.ofReal k : 𝕜) • u) ≤ ENNReal.ofReal τ * ρ u) := rfl

/-- Logical equivalence unfolding `FunctionModular.HasDeltaK`. -/
theorem hasDeltaK_iff (ρ : FunctionModular 𝕜 Y) {k τ : ℝ} :
    ρ.HasDeltaK k τ ↔
      0 < τ ∧ ∀ u ∈ ρ.space, ρ ((RCLike.ofReal k : 𝕜) • u) ≤ ENNReal.ofReal τ * ρ u := Iff.rfl

/-- Strict positivity of the `Δ_k` constant `τ`. -/
theorem HasDeltaK.pos {ρ : FunctionModular 𝕜 Y} {k τ : ℝ} (h : ρ.HasDeltaK k τ) : 0 < τ := h.1

/-- Modular scaling bound from `HasDeltaK`. -/
theorem HasDeltaK.smul_le {ρ : FunctionModular 𝕜 Y} {k τ : ℝ} (h : ρ.HasDeltaK k τ)
    {u : Y} (hu : u ∈ ρ.space) : ρ ((RCLike.ofReal k : 𝕜) • u) ≤ ENNReal.ofReal τ * ρ u :=
  h.2 u hu

/-- Equivalence of `HasDeltaK` between `ρ.restrictSpace` and `ρ`. -/
theorem hasDeltaK_restrictSpace_iff (ρ : FunctionModular 𝕜 Y) {k τ : ℝ} :
    ρ.restrictSpace.HasDeltaK k τ ↔ ρ.HasDeltaK k τ := by
  rw [hasDeltaK_iff, hasDeltaK_iff, ρ.space_restrictSpace]
  exact and_congr_right' ⟨fun h u hu ↦ h ⟨u, hu⟩ trivial, fun h u _ ↦ h u.val u.property⟩

/-- Iterated `k^n` modular growth bound under `HasDeltaK k τ`. -/
theorem hasDeltaK_pow_smul_le {ρ : FunctionModular 𝕜 Y} {k τ : ℝ} (h : ρ.HasDeltaK k τ)
    (n : ℕ) {u : Y} (hu : u ∈ ρ.space) :
    ρ (((RCLike.ofReal k : 𝕜) ^ n) • u) ≤ (ENNReal.ofReal τ) ^ n * ρ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, pow_succ', mul_assoc]
    exact (h.smul_le (ρ.space.smul_mem _ hu)).trans (mul_le_mul_right ih _)

/-- The `Δ_2`-condition on `ρ.space` with constant `τ`: `ρ.HasDeltaK 2 τ`. -/
def HasDelta2 (ρ : FunctionModular 𝕜 Y) (τ : ℝ) : Prop := ρ.HasDeltaK 2 τ

/-- Definitional unfolding of `FunctionModular.HasDelta2`. -/
theorem hasDelta2_def (ρ : FunctionModular 𝕜 Y) (τ : ℝ) : ρ.HasDelta2 τ = ρ.HasDeltaK 2 τ := rfl

/-- Logical equivalence unfolding `FunctionModular.HasDelta2`. -/
theorem hasDelta2_iff (ρ : FunctionModular 𝕜 Y) {τ : ℝ} :
    ρ.HasDelta2 τ ↔ 0 < τ ∧ ∀ u ∈ ρ.space, ρ ((2 : 𝕜) • u) ≤ ENNReal.ofReal τ * ρ u := by
  simp [hasDelta2_def, hasDeltaK_iff, map_ofNat]

/-- Strict positivity of the `Δ_2` constant `τ`. -/
theorem HasDelta2.pos {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (h : ρ.HasDelta2 τ) : 0 < τ := h.1

/-- Doubling modular bound `ρ ((2 : 𝕜) • u) ≤ ENNReal.ofReal τ * ρ u` for `u ∈ ρ.space`. -/
theorem HasDelta2.two_smul_le {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (h : ρ.HasDelta2 τ)
    {u : Y} (hu : u ∈ ρ.space) : ρ ((2 : 𝕜) • u) ≤ ENNReal.ofReal τ * ρ u := by
  simpa [map_ofNat] using h.2 u hu

/-- Equivalence of `HasDelta2` between `ρ.restrictSpace` and `ρ`. -/
theorem hasDelta2_restrictSpace_iff (ρ : FunctionModular 𝕜 Y) {τ : ℝ} :
    ρ.restrictSpace.HasDelta2 τ ↔ ρ.HasDelta2 τ := ρ.hasDeltaK_restrictSpace_iff

/-- Iterated dyadic growth bound under `HasDelta2 τ`: for all `n : ℕ` and `u ∈ ρ.space`,
`ρ (((2 : 𝕜) ^ n) • u) ≤ (ENNReal.ofReal τ) ^ n * ρ u`. -/
theorem hasDelta2_pow_two_smul_le {ρ : FunctionModular 𝕜 Y} {τ : ℝ} (h : ρ.HasDelta2 τ)
    (n : ℕ) {u : Y} (hu : u ∈ ρ.space) :
    ρ (((2 : 𝕜) ^ n) • u) ≤ (ENNReal.ofReal τ) ^ n * ρ u := by
  simpa [map_ofNat] using hasDeltaK_pow_smul_le h n hu

/-- Sharpness lower bound for convex modulars satisfying `HasDeltaK k τ`: if `1 < k` and `ρ.space`
contains a nonzero element, then `k ≤ τ`. -/
theorem hasDeltaK_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {k τ : ℝ} (hk : 1 < k)
    (hΔ : ρ.HasDeltaK k τ) (hu : ∃ u ∈ ρ.space, u ≠ 0) : k ≤ τ := by
  rcases hu with ⟨u₀, hu₀_mem, hu₀⟩
  obtain ⟨r, hr, hutop⟩ := ρ.mem_space_iff_exists_smul_ne_top.1 hu₀_mem
  let u : Y := (RCLike.ofReal r : 𝕜) • u₀
  have hu_mem : u ∈ ρ.space := ρ.space.smul_mem _ hu₀_mem
  have hr_ne : (RCLike.ofReal r : 𝕜) ≠ 0 := by simp [hr.ne']
  have hu0 : u ≠ 0 := smul_ne_zero hr_ne hu₀
  have hk0 : 0 < k := zero_lt_one.trans hk
  let v : Y := (RCLike.ofReal k⁻¹ : 𝕜) • u
  have hv_mem : v ∈ ρ.space := ρ.space.smul_mem _ hu_mem
  have hkv : (RCLike.ofReal k : 𝕜) • v = u := by
    dsimp only [v]; rw [smul_smul, ← map_mul, mul_inv_cancel₀ hk0.ne', map_one, one_smul]
  have hnorm_inv : ‖(RCLike.ofReal k⁻¹ : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hk0)]; exact inv_le_one_of_one_le₀ hk.le
  have hv_le : ρ v ≤ ENNReal.ofReal k⁻¹ * ρ u := by
    have hle := ρ.map_smul_le_of_norm_le_one hnorm_inv u
    rwa [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hk0)] at hle
  have hu_le : ρ u ≤ ENNReal.ofReal (τ / k) * ρ u := by
    calc
      ρ u = ρ ((RCLike.ofReal k : 𝕜) • v) := congrArg ρ hkv.symm
      _ ≤ ENNReal.ofReal τ * ρ v := hΔ.smul_le hv_mem
      _ ≤ ENNReal.ofReal τ * (ENNReal.ofReal k⁻¹ * ρ u) := mul_le_mul_right hv_le _
      _ = ENNReal.ofReal (τ / k) * ρ u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hΔ.pos.le, ← div_eq_mul_inv]
  have hpos : 0 < (ρ u).toReal := ENNReal.toReal_pos ((ρ.map_ne_zero_iff u).2 hu0) hutop
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hutop) hu_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hΔ.pos.le hk0.le)] at hreal
  exact (one_le_div hk0).1 (le_of_mul_le_mul_right (by simpa using hreal) hpos)

/-- Sharpness lower bound `k ≤ τ` for convex modulars satisfying `HasDeltaK k τ` (`1 < k`) on a
nontrivial modular space `[Nontrivial ρ.space]`. -/
theorem hasDeltaK_le_of_nontrivial (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] [Nontrivial ρ.space]
    {k τ : ℝ} (hk : 1 < k) (hΔ : ρ.HasDeltaK k τ) : k ≤ τ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : ρ.space)
  exact ρ.hasDeltaK_le hk hΔ ⟨u.val, u.property, Submodule.coe_eq_zero.not.2 hu⟩

/-- Sharpness lower bound `2 ≤ τ` for convex modulars satisfying `HasDelta2 τ` when `ρ.space`
contains a nonzero element. -/
theorem hasDelta2_two_le (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {τ : ℝ} (hΔ : ρ.HasDelta2 τ)
    (hu : ∃ u ∈ ρ.space, u ≠ 0) : 2 ≤ τ :=
  ρ.hasDeltaK_le one_lt_two hΔ hu

/-- Sharpness lower bound `2 ≤ τ` for convex modulars satisfying `HasDelta2 τ` on a nontrivial
modular space `[Nontrivial ρ.space]`. -/
theorem hasDelta2_two_le_of_nontrivial (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] [Nontrivial ρ.space]
    {τ : ℝ} (hΔ : ρ.HasDelta2 τ) : 2 ≤ τ :=
  ρ.hasDeltaK_le_of_nontrivial one_lt_two hΔ

/-- Degeneracy of convex modulars with subcritical `Δ_k` constant: if `1 < k` and `ρ.HasDeltaK k τ`
with `τ < k`, then every element of `ρ.space` is `0`. -/
theorem eq_zero_of_hasDeltaK_lt (ρ : FunctionModular 𝕜 Y) [ρ.IsConvex] {k τ : ℝ}
    (hk : 1 < k) (hΔ : ρ.HasDeltaK k τ) (hτk : τ < k) {u : Y} (hu : u ∈ ρ.space) : u = 0 := by
  by_contra hu0
  exact not_le_of_gt hτk (ρ.hasDeltaK_le hk hΔ ⟨u, hu, hu0⟩)

end ConvergenceAndGrowth

section RealScalarConvergenceAndGrowth

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Real-scalar subconvex linear combinations preserve modular convergence over `ℝ`. -/
theorem tendsto_real_smul_add_smul (ρ : FunctionModular ℝ Y) {ι : Type*} {u v : ι → Y}
    {l : Filter ι} {x y : Y} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hu : ρ.Tendsto u l x) (hv : ρ.Tendsto v l y) :
    ρ.Tendsto (fun i ↦ a • u i + b • v i) l (a • x + b • y) :=
  ρ.tendsto_smul_add_smul ha hb hab hu hv

/-- Real-scalar characterization of `HasDeltaK` over `ℝ`. -/
theorem hasDeltaK_real_iff (ρ : FunctionModular ℝ Y) {k τ : ℝ} :
    ρ.HasDeltaK k τ ↔ 0 < τ ∧ ∀ u ∈ ρ.space, ρ (k • u) ≤ ENNReal.ofReal τ * ρ u := Iff.rfl

/-- Real-scalar doubling bound from `HasDelta2` over `ℝ`. -/
theorem HasDelta2.two_real_smul_le {ρ : FunctionModular ℝ Y} {τ : ℝ} (h : ρ.HasDelta2 τ)
    {u : Y} (hu : u ∈ ρ.space) : ρ ((2 : ℝ) • u) ≤ ENNReal.ofReal τ * ρ u :=
  h.two_smul_le hu

/-- Real-scalar iterated dyadic growth bound under `HasDelta2 τ` over `ℝ`. -/
theorem hasDelta2_pow_two_real_smul_le {ρ : FunctionModular ℝ Y} {τ : ℝ} (h : ρ.HasDelta2 τ)
    (n : ℕ) {u : Y} (hu : u ∈ ρ.space) : ρ ((2 ^ n : ℝ) • u) ≤ (ENNReal.ofReal τ) ^ n * ρ u :=
  hasDelta2_pow_two_smul_le h n hu

end RealScalarConvergenceAndGrowth

/-! ### Canonical Normed-Space Modular -/

section NormModular

variable (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The canonical convex function modular `u ↦ ENNReal.ofReal ‖u‖` on any normed `𝕜`-space `Y`. -/
noncomputable def normModular : FunctionModular 𝕜 Y :=
  ofRealFun (fun u : Y ↦ ‖u‖) norm_nonneg (fun _ ↦ norm_eq_zero)
    (fun {α} hα u ↦ by rw [norm_smul, hα, one_mul])
    (fun {a b} ha hb hab u v ↦ by
      have ha1 : a ≤ 1 := by linarith
      have hb1 : b ≤ 1 := by linarith
      calc
        ‖(RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v‖ ≤
            ‖(RCLike.ofReal a : 𝕜) • u‖ + ‖(RCLike.ofReal b : 𝕜) • v‖ := norm_add_le _ _
        _ = a * ‖u‖ + b * ‖v‖ := by
          rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ 1 * ‖u‖ + 1 * ‖v‖ := by gcongr
        _ = ‖u‖ + ‖v‖ := by ring)

@[simp, grind =] theorem normModular_apply (u : Y) : normModular 𝕜 Y u = ENNReal.ofReal ‖u‖ := rfl

/-- `normModular 𝕜 Y` is a convex modular. -/
instance instIsConvexNormModular : (normModular 𝕜 Y).IsConvex :=
  isConvex_ofRealFun _ _ _ _ _ fun {a b} ha hb _ u v ↦ by
    calc
      ‖(RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v‖ ≤
          ‖(RCLike.ofReal a : 𝕜) • u‖ + ‖(RCLike.ofReal b : 𝕜) • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
          abs_of_nonneg ha, abs_of_nonneg hb]

/-- The modular vector space of `normModular 𝕜 Y` is the whole space `⊤`. -/
@[simp] theorem space_normModular : (normModular 𝕜 Y).space = ⊤ :=
  (normModular 𝕜 Y).space_eq_top_of_ne_top fun _ ↦ ENNReal.ofReal_ne_top

/-- Modular convergence for `normModular 𝕜 Y` coincides with norm convergence in `Y`. -/
theorem tendsto_normModular_iff {ι : Type*} {u : ι → Y} {l : Filter ι} {x : Y} :
    (normModular 𝕜 Y).Tendsto u l x ↔ Filter.Tendsto u l (𝓝 x) := by
  rw [tendsto_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def, norm_nonneg] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  · simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h

/-- Modular Cauchy sequences for `normModular 𝕜 Y` coincide with metric `CauchySeq` in `Y`. -/
theorem isCauchySeq_normModular_iff {u : ℕ → Y} :
    (normModular 𝕜 Y).IsCauchySeq u ↔ CauchySeq u := by
  rw [(normModular 𝕜 Y).isCauchySeq_iff, Metric.cauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (hN n hn m hm)
  · rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨0, fun _ _ _ _ ↦ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      rcases h ε.toReal hpos with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [normModular_apply, ← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by simpa [dist_eq_norm] using hN n hn m hm)

/-- Every Banach space `Y` over `𝕜` is a complete modular space under `normModular 𝕜 Y`. -/
theorem isCompleteSpace_normModular [CompleteSpace Y] : (normModular 𝕜 Y).IsCompleteSpace := by
  intro u _ hc
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((isCauchySeq_normModular_iff 𝕜 Y).1 hc)
  exact ⟨x, by simp, (tendsto_normModular_iff 𝕜 Y).2 hx⟩

/-- `normModular 𝕜 Y` satisfies the global Fatou property. -/
theorem hasGlobalFatou_normModular : (normModular 𝕜 Y).HasGlobalFatou := by
  intro u x ht
  have hcont : Continuous fun y : Y ↦ ENNReal.ofReal ‖y‖ :=
    ENNReal.continuous_ofReal.comp continuous_norm
  exact ((hcont.tendsto x).comp ((tendsto_normModular_iff 𝕜 Y).1 ht)).liminf_eq.symm.le

/-- `normModular 𝕜 Y` satisfies `HasDelta2 2`. -/
theorem hasDelta2_normModular : (normModular 𝕜 Y).HasDelta2 2 :=
  ⟨two_pos, fun _ _ ↦ by simp [normModular_apply, map_ofNat, norm_smul, RCLike.norm_ofNat,
    ENNReal.ofReal_mul zero_le_two]⟩

end NormModular

end FunctionModular
