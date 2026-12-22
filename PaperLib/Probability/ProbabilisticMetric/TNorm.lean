module

public import PaperLib.Order.Lattice.TriangularNormDuality
public import Mathlib.Order.CompleteLatticeIntervals

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Triangular Pre-Operations, Left-Continuity Classes, and Triangular Conorms

This module develops class `𝒯` pre-operations on `unitInterval`, bridges to the canonical
triangular norms `IsTNorm` and `TNorm` from `PaperLib.Order.Lattice.TriangularNormDuality`,
left-continuity and weak left-continuity classes on `unitInterval` (including separation witnesses
such as `tnormClosedNilpotentMin`), class `ℒ` operations and triangular conorms on `ℝ≥0∞`,
automatic joint continuity from the zero-identity law, and the strictness conditions `(LS)` and
`(LCS)`.

## Main declarations

* `ProbabilityTheory.IsTNormPreOp`: monotone binary operations on `unitInterval` with `1` as
  two-sided identity (class `𝒯`), with universal bounds `IsTNormPreOp.drastic_le` and
  `IsTNormPreOp.le_min`.
* `IsTNorm.toIsTNormPreOp`, `IsTNorm.of_isTNormPreOp`: equivalence between `_root_.IsTNorm` and
  commutative, associative class `𝒯` operations.
* `ProbabilityTheory.IsLeftContinuousOp`, `ProbabilityTheory.IsWeaklyLeftContinuousOp`:
  left-continuity and weak left-continuity on `(0, 1]^2`, with supremum-preservation theorems and
  separation witnesses `ProbabilityTheory.isLeftContinuousOp_nilpotentMin`,
  `ProbabilityTheory.isWeaklyLeftContinuousOp_drastic`,
  `ProbabilityTheory.not_isLeftContinuousOp_drastic`, and
  `ProbabilityTheory.tnormClosedNilpotentMin`.
* `ProbabilityTheory.IsTConormPreOp`, `ProbabilityTheory.IsTConorm`,
  `ProbabilityTheory.continuous_of_isTConormPreOp_zero_id`: class `ℒ` operations, triangular
  conorms on `ℝ≥0∞`, and automatic joint continuity at `(0, ⊤)` and `(⊤, 0)` from the zero
  identity.
* `ProbabilityTheory.SatisfiesLS`, `ProbabilityTheory.SatisfiesLCS`,
  `ProbabilityTheory.SatisfiesLS.satisfiesLCS`: strict and conditionally strict monotonicity
  conditions `(LS)` and `(LCS)`.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped unitInterval ENNReal

/-! ### 1. Bridges for `_root_.IsTNorm` -/

namespace IsTNorm

variable {T : I → I → I}

/-- Associativity extracted from `_root_.IsTNorm`. -/
theorem assoc (hT : IsTNorm T) (x y z : I) : T (T x y) z = T x (T y z) := hT.1 x y z

/-- Commutativity extracted from `_root_.IsTNorm`. -/
theorem comm (hT : IsTNorm T) (x y : I) : T x y = T y x := hT.2.1 x y

/-- Joint monotonicity extracted from `_root_.IsTNorm`. -/
theorem mono (hT : IsTNorm T) {a a' b b' : I} (ha : a ≤ a') (hb : b ≤ b') :
    T a b ≤ T a' b' := hT.2.2.1 ha hb

/-- Left identity `T 1 x = x` extracted from `_root_.IsTNorm`. -/
theorem one_left (hT : IsTNorm T) (x : I) : T 1 x = x := hT.2.2.2 x

/-- Right identity `T x 1 = x` derived from `_root_.IsTNorm`. -/
theorem one_right (hT : IsTNorm T) (x : I) : T x 1 = x := (hT.comm x 1).trans (hT.one_left x)

end IsTNorm

namespace ProbabilityTheory

/-! ### 2. Class `𝒯` Pre-Operations and Left-Continuity Classes on `unitInterval` -/

/-- A binary operation `T : I → I → I` belongs to class `𝒯` (`IsTNormPreOp`) if it is
monotone in both arguments and has `1` as a two-sided identity. -/
def IsTNormPreOp (T : I → I → I) : Prop :=
  (∀ ⦃a a' b b' : I⦄, a ≤ a' → b ≤ b' → T a b ≤ T a' b') ∧
    (∀ x : I, T x 1 = x) ∧ (∀ x : I, T 1 x = x)

@[simp, grind =]
theorem isTNormPreOp_iff {T : I → I → I} :
    IsTNormPreOp T ↔
      (∀ ⦃a a' b b' : I⦄, a ≤ a' → b ≤ b' → T a b ≤ T a' b') ∧
        (∀ x : I, T x 1 = x) ∧ (∀ x : I, T 1 x = x) := Iff.rfl

namespace IsTNormPreOp

variable {T : I → I → I}

/-- Joint monotonicity of a class `𝒯` operation. -/
theorem mono (hT : IsTNormPreOp T) {a a' b b' : I} (ha : a ≤ a') (hb : b ≤ b') :
    T a b ≤ T a' b' := hT.1 ha hb

/-- Left monotonicity of a class `𝒯` operation. -/
theorem mono_left (hT : IsTNormPreOp T) {a a' : I} (ha : a ≤ a') (b : I) :
    T a b ≤ T a' b := hT.1 ha le_rfl

/-- Right monotonicity of a class `𝒯` operation. -/
theorem mono_right (hT : IsTNormPreOp T) (a : I) {b b' : I} (hb : b ≤ b') :
    T a b ≤ T a b' := hT.1 le_rfl hb

/-- Right identity `T x 1 = x` for a class `𝒯` operation. -/
theorem mul_one (hT : IsTNormPreOp T) (x : I) : T x 1 = x := hT.2.1 x

/-- Left identity `T 1 x = x` for a class `𝒯` operation. -/
theorem one_mul (hT : IsTNormPreOp T) (x : I) : T 1 x = x := hT.2.2 x

/-- Upper bound `T x y ≤ x` for a class `𝒯` operation. -/
theorem le_left (hT : IsTNormPreOp T) (x y : I) : T x y ≤ x :=
  (hT.mono_right x unitInterval.le_one').trans_eq (hT.mul_one x)

/-- Upper bound `T x y ≤ y` for a class `𝒯` operation. -/
theorem le_right (hT : IsTNormPreOp T) (x y : I) : T x y ≤ y :=
  (hT.mono_left unitInterval.le_one' y).trans_eq (hT.one_mul y)

/-- Right absorption `T x 0 = 0` for a class `𝒯` operation. -/
theorem mul_zero (hT : IsTNormPreOp T) (x : I) : T x 0 = 0 :=
  le_antisymm (hT.le_right x 0) unitInterval.nonneg'

/-- Left absorption `T 0 x = 0` for a class `𝒯` operation. -/
theorem zero_mul (hT : IsTNormPreOp T) (x : I) : T 0 x = 0 :=
  le_antisymm (hT.le_left 0 x) unitInterval.nonneg'

/-- Upper bound `T x y ≤ min x y` for a class `𝒯` operation. -/
theorem le_min (hT : IsTNormPreOp T) (x y : I) : T x y ≤ min x y :=
  _root_.le_min (hT.le_left x y) (hT.le_right x y)

/-- Universal lower bound: every class `𝒯` operation dominates `TNorm.drastic`. -/
theorem drastic_le (hT : IsTNormPreOp T) (x y : I) : TNorm.drastic x y ≤ T x y := by
  classical
  rw [TNorm.drastic_apply]
  split_ifs with hmax
  · rcases unitInterval.max_eq_one_iff.mp hmax with rfl | rfl
    · rw [min_eq_right unitInterval.le_one', hT.one_mul]
    · rw [min_eq_left unitInterval.le_one', hT.mul_one]
  · exact unitInterval.nonneg'

end IsTNormPreOp

end ProbabilityTheory

namespace IsTNorm

/-- Every triangular norm `IsTNorm T` belongs to class `𝒯` (`ProbabilityTheory.IsTNormPreOp`). -/
theorem toIsTNormPreOp {T : I → I → I} (hT : IsTNorm T) :
    ProbabilityTheory.IsTNormPreOp T :=
  ⟨fun _ _ _ _ ha hb ↦ hT.mono ha hb, hT.one_right, hT.one_left⟩

/-- A commutative, associative class `𝒯` operation is a triangular norm (`IsTNorm`). -/
theorem of_isTNormPreOp {T : I → I → I} (hT : ProbabilityTheory.IsTNormPreOp T)
    (hcomm : ∀ x y : I, T x y = T y x) (hassoc : ∀ x y z : I, T (T x y) z = T x (T y z)) :
    IsTNorm T :=
  ⟨hassoc, hcomm, fun _ _ _ _ ha hb ↦ hT.mono ha hb, hT.one_mul⟩

end IsTNorm

namespace ProbabilityTheory

/-- A binary operation `T : I → I → I` is **left-continuous** if for every `x, y > 0`,
`T x y = sup_{u < x, v < y} T u v`. -/
def IsLeftContinuousOp (T : I → I → I) : Prop :=
  ∀ x y : I, 0 < x → 0 < y → T x y = ⨆ (u : I) (_ : u < x) (v : I) (_ : v < y), T u v

@[simp, grind =]
theorem isLeftContinuousOp_iff {T : I → I → I} :
    IsLeftContinuousOp T ↔
      ∀ x y : I, 0 < x → 0 < y → T x y = ⨆ (u : I) (_ : u < x) (v : I) (_ : v < y), T u v :=
  Iff.rfl

/-- A binary operation `T : I → I → I` is **weakly left-continuous** if for every `x, y > 0`,
`T x y = sup_{(u ≤ x ∧ v < y) ∨ (u < x ∧ v ≤ y)} T u v`. -/
def IsWeaklyLeftContinuousOp (T : I → I → I) : Prop :=
  ∀ x y : I, 0 < x → 0 < y →
    T x y = ⨆ (p : I × I) (_ : (p.1 ≤ x ∧ p.2 < y) ∨ (p.1 < x ∧ p.2 ≤ y)), T p.1 p.2

@[simp, grind =]
theorem isWeaklyLeftContinuousOp_iff {T : I → I → I} :
    IsWeaklyLeftContinuousOp T ↔
      ∀ x y : I, 0 < x → 0 < y →
        T x y = ⨆ (p : I × I) (_ : (p.1 ≤ x ∧ p.2 < y) ∨ (p.1 < x ∧ p.2 ≤ y)), T p.1 p.2 :=
  Iff.rfl

private def mkScaleSeq (x : I) (n : ℕ) : I :=
  ⟨(x : ℝ) * (1 - 1 / ((n : ℝ) + 2)), by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn).mpr (by linarith)
    exact ⟨mul_nonneg x.property.1 (by linarith),
      (mul_le_of_le_one_right x.property.1 (by linarith [div_pos one_pos hn])).trans x.property.2⟩⟩

private lemma tendsto_one_div_add_const (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + ((k : ℝ) + 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + ((k : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil B, fun n hn ↦ by
      have hB : B ≤ (n : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hn)
      linarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]⟩
  simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1

private lemma tendsto_mkScaleSeq (x : I) : Tendsto (mkScaleSeq x) atTop (𝓝 x) := by
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using tendsto_one_div_add_const 1
  have hlim : Tendsto (fun n : ℕ ↦ (x : ℝ) * (1 - 1 / ((n : ℝ) + 2))) atTop
      (𝓝 ((x : ℝ) * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
  have hlim' : Tendsto (fun n : ℕ ↦ (x : ℝ) * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (x : ℝ)) := by
    simpa only [sub_zero, mul_one] using hlim
  exact hlim'

private lemma mkScaleSeq_lt {x : I} (hx : 0 < x) (n : ℕ) : mkScaleSeq x n < x := by
  rw [← Subtype.coe_lt_coe]
  change (x : ℝ) * (1 - 1 / ((n : ℝ) + 2)) < (x : ℝ)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hx' : (0 : ℝ) < (x : ℝ) := hx
  nlinarith

/-- For a class `𝒯` operation, left-continuity reduces to the upper inequality
`T x y ≤ ⨆_{u < x, v < y} T u v`. -/
theorem IsTNormPreOp.isLeftContinuousOp_iff_le {T : I → I → I} (hT : IsTNormPreOp T) :
    IsLeftContinuousOp T ↔
      ∀ x y : I, 0 < x → 0 < y → T x y ≤ ⨆ (u : I) (_ : u < x) (v : I) (_ : v < y), T u v := by
  refine ⟨fun hlc x y hx hy ↦ (hlc x y hx hy).le, fun hle x y hx hy ↦ ?_⟩
  exact le_antisymm (hle x y hx hy) (iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ hT.mono hu.le hv.le)

/-- For a class `𝒯` operation, weak left-continuity reduces to the upper inequality
`T x y ≤ ⨆_{(p.1 ≤ x ∧ p.2 < y) ∨ (p.1 < x ∧ p.2 ≤ y)} T p.1 p.2`. -/
theorem IsTNormPreOp.isWeaklyLeftContinuousOp_iff_le {T : I → I → I} (hT : IsTNormPreOp T) :
    IsWeaklyLeftContinuousOp T ↔
      ∀ x y : I, 0 < x → 0 < y →
        T x y ≤ ⨆ (p : I × I) (_ : (p.1 ≤ x ∧ p.2 < y) ∨ (p.1 < x ∧ p.2 ≤ y)), T p.1 p.2 := by
  refine ⟨fun hlc x y hx hy ↦ (hlc x y hx hy).le, fun hle x y hx hy ↦ ?_⟩
  refine le_antisymm (hle x y hx hy) (iSup₂_le fun p hp ↦ ?_)
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hT.mono h1 h2.le
  · exact hT.mono h1.le h2

/-- Every jointly continuous class `𝒯` operation is left-continuous. -/
theorem IsTNormPreOp.isLeftContinuousOp_of_continuous {T : I → I → I}
    (hT : IsTNormPreOp T) (hc : Continuous (Function.uncurry T)) : IsLeftContinuousOp T := by
  rw [hT.isLeftContinuousOp_iff_le]
  intro x y hx hy
  set S : I := ⨆ (u : I) (_ : u < x) (v : I) (_ : v < y), T u v
  have hT_tend : Tendsto (fun n ↦ T (mkScaleSeq x n) (mkScaleSeq y n)) atTop (𝓝 (T x y)) :=
    (hc.tendsto (x, y)).comp ((tendsto_mkScaleSeq x).prodMk_nhds (tendsto_mkScaleSeq y))
  have hT_le : ∀ n, (T (mkScaleSeq x n) (mkScaleSeq y n) : ℝ) ≤ (S : ℝ) := fun n ↦
    Subtype.coe_le_coe.mpr
      (le_iSup₂_of_le (mkScaleSeq x n) (mkScaleSeq_lt hx n)
        (le_iSup₂_of_le (mkScaleSeq y n) (mkScaleSeq_lt hy n) le_rfl))
  exact Subtype.coe_le_coe.mp
    (le_of_tendsto ((continuous_subtypeVal.tendsto _).comp hT_tend) (Eventually.of_forall hT_le))

/-- Every left-continuous class `𝒯` operation is weakly left-continuous. -/
theorem IsTNormPreOp.isWeaklyLeftContinuousOp_of_isLeftContinuousOp {T : I → I → I}
    (hT : IsTNormPreOp T) (hlc : IsLeftContinuousOp T) : IsWeaklyLeftContinuousOp T := by
  rw [hT.isWeaklyLeftContinuousOp_iff_le]
  intro x y hx hy
  rw [hlc x y hx hy]
  exact iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ le_iSup₂_of_le (u, v) (Or.inl ⟨hu.le, hv⟩) le_rfl

/-- A left-continuous class `𝒯` operation preserves arbitrary suprema in its first argument. -/
theorem IsTNormPreOp.iSup_left_of_isLeftContinuousOp {T : I → I → I} {ι : Sort*}
    (hT : IsTNormPreOp T) (hlc : IsLeftContinuousOp T) (a : ι → I) (b : I) :
    T (⨆ i, a i) b = ⨆ i, T (a i) b := by
  refine le_antisymm ?_ (iSup_le fun i ↦ hT.mono_left (le_iSup a i) b)
  by_cases ha : ⨆ i, a i = 0
  · rw [ha, hT.zero_mul]; exact bot_le
  by_cases hb : b = 0
  · rw [hb, hT.mul_zero]; exact bot_le
  rw [hlc (⨆ i, a i) b (unitInterval.pos_iff_ne_zero.mpr ha) (unitInterval.pos_iff_ne_zero.mpr hb)]
  refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ ?_
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hu
  exact (hT.mono hi.le hv.le).trans (le_iSup (fun j ↦ T (a j) b) i)

/-- A left-continuous class `𝒯` operation preserves arbitrary suprema in its second argument. -/
theorem IsTNormPreOp.iSup_right_of_isLeftContinuousOp {T : I → I → I} {ι : Sort*}
    (hT : IsTNormPreOp T) (hlc : IsLeftContinuousOp T) (a : I) (b : ι → I) :
    T a (⨆ i, b i) = ⨆ i, T a (b i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ hT.mono_right a (le_iSup b i))
  by_cases ha : a = 0
  · rw [ha, hT.zero_mul]; exact bot_le
  by_cases hb : ⨆ i, b i = 0
  · rw [hb, hT.mul_zero]; exact bot_le
  rw [hlc a (⨆ i, b i) (unitInterval.pos_iff_ne_zero.mpr ha) (unitInterval.pos_iff_ne_zero.mpr hb)]
  refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ ?_
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hv
  exact (hT.mono hu.le hi.le).trans (le_iSup (fun j ↦ T a (b j)) i)

/-! ### 3. Separation Witnesses on Canonical Triangular Norms -/

/-- Fodor's nilpotent minimum `⇑TNorm.nilpotentMin` is left-continuous. -/
theorem isLeftContinuousOp_nilpotentMin : IsLeftContinuousOp ⇑TNorm.nilpotentMin := by
  classical
  rw [TNorm.nilpotentMin.isTNorm.toIsTNormPreOp.isLeftContinuousOp_iff_le]
  intro x y hx hy
  by_cases hxy : (1 : ℝ) < (x : ℝ) + (y : ℝ)
  · rw [TNorm.nilpotentMin_apply, ite_eq_right (not_le.mpr hxy)]
    by_contra hlt
    push Not at hlt
    set S : I := ⨆ (u : I) (_ : u < x) (v : I) (_ : v < y), TNorm.nilpotentMin u v
    have hS : (S : ℝ) < min (x : ℝ) (y : ℝ) := Subtype.coe_lt_coe.mpr hlt
    set δ : ℝ := min (((x : ℝ) + (y : ℝ) - 1) / 3) ((min (x : ℝ) (y : ℝ) - (S : ℝ)) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ2 : δ ≤ (min (x : ℝ) (y : ℝ) - (S : ℝ)) / 2 := min_le_right _ _
    have hδ_lt_min : δ < min (x : ℝ) (y : ℝ) := by linarith [S.property.1]
    have hδ_x : δ < (x : ℝ) := hδ_lt_min.trans_le (min_le_left _ _)
    have hδ_y : δ < (y : ℝ) := hδ_lt_min.trans_le (min_le_right _ _)
    let u : I := ⟨(x : ℝ) - δ, by linarith, by linarith [x.property.2]⟩
    let v : I := ⟨(y : ℝ) - δ, by linarith, by linarith [y.property.2]⟩
    have hu : u < x := Subtype.coe_lt_coe.mp (by change (x : ℝ) - δ < (x : ℝ); linarith)
    have hv : v < y := Subtype.coe_lt_coe.mp (by change (y : ℝ) - δ < (y : ℝ); linarith)
    have huv : (1 : ℝ) < (u : ℝ) + (v : ℝ) := by
      have : δ ≤ ((x : ℝ) + (y : ℝ) - 1) / 3 := min_le_left _ _
      change (1 : ℝ) < ((x : ℝ) - δ) + ((y : ℝ) - δ); linarith
    have hle : TNorm.nilpotentMin u v ≤ S := le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl)
    rw [TNorm.nilpotentMin_apply, ite_eq_right (not_le.mpr huv)] at hle
    have hle' : min ((x : ℝ) - δ) ((y : ℝ) - δ) ≤ (S : ℝ) := Subtype.coe_le_coe.mpr hle
    rw [min_sub_sub_right (x : ℝ) (y : ℝ) δ] at hle'
    linarith
  · rw [TNorm.nilpotentMin_apply, ite_eq_left (not_lt.mp hxy)]; exact bot_le

/-- The drastic t-norm `⇑TNorm.drastic` is weakly left-continuous. -/
theorem isWeaklyLeftContinuousOp_drastic : IsWeaklyLeftContinuousOp ⇑TNorm.drastic := by
  classical
  rw [TNorm.drastic.isTNorm.toIsTNormPreOp.isWeaklyLeftContinuousOp_iff_le]
  intro x y hx hy
  by_cases h : max x y = 1
  · rcases unitInterval.max_eq_one_iff.mp h with rfl | rfl
    · rw [TNorm.drastic.one_left]; by_contra hlt; push Not at hlt
      obtain ⟨v, hSv, hvy⟩ := exists_between hlt
      have hle : TNorm.drastic 1 v ≤
          ⨆ (p : I × I) (_ : (p.1 ≤ 1 ∧ p.2 < y) ∨ (p.1 < 1 ∧ p.2 ≤ y)), TNorm.drastic p.1 p.2 :=
        le_iSup₂_of_le ((1 : I), v) (Or.inl ⟨le_rfl, hvy⟩) le_rfl
      rw [TNorm.drastic.one_left] at hle; exact not_lt_of_ge hle hSv
    · rw [TNorm.drastic.one_right]; by_contra hlt; push Not at hlt
      obtain ⟨u, hSu, hux⟩ := exists_between hlt
      have hle : TNorm.drastic u 1 ≤
          ⨆ (p : I × I) (_ : (p.1 ≤ x ∧ p.2 < 1) ∨ (p.1 < x ∧ p.2 ≤ 1)), TNorm.drastic p.1 p.2 :=
        le_iSup₂_of_le (u, (1 : I)) (Or.inr ⟨hux, le_rfl⟩) le_rfl
      rw [TNorm.drastic.one_right] at hle; exact not_lt_of_ge hle hSu
  · rw [TNorm.drastic_eq_zero_of_max_ne_one h]; exact bot_le

/-- The drastic t-norm `⇑TNorm.drastic` is not left-continuous (it fails at `(1, 1)`). -/
theorem not_isLeftContinuousOp_drastic : ¬ IsLeftContinuousOp ⇑TNorm.drastic := by
  intro hlc
  have h1 := hlc 1 1 zero_lt_one zero_lt_one
  have hsup : (⨆ (u : I) (_ : u < 1) (v : I) (_ : v < 1), TNorm.drastic u v) = 0 :=
    le_antisymm (iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦
      (TNorm.drastic_eq_zero_of_max_ne_one (max_lt hu hv).ne).le) bot_le
  rw [TNorm.drastic.one_right, hsup] at h1
  exact one_ne_zero h1

/-- The closed-region variant of the nilpotent minimum t-norm,
`T_cnM(x, y) = min x y` if `x + y ≥ 1` and `0` otherwise. -/
def tnormClosedNilpotentMin (x y : I) : I :=
  if (1 : ℝ) ≤ (x : ℝ) + (y : ℝ) then min x y else 0

/-- Definitional unfolding of `tnormClosedNilpotentMin`. -/
theorem tnormClosedNilpotentMin_def (x y : I) :
    tnormClosedNilpotentMin x y = if (1 : ℝ) ≤ (x : ℝ) + (y : ℝ) then min x y else 0 := by
  rw [tnormClosedNilpotentMin]

@[simp]
theorem tnormClosedNilpotentMin_of_one_le {x y : I} (h : (1 : ℝ) ≤ (x : ℝ) + (y : ℝ)) :
    tnormClosedNilpotentMin x y = min x y := by rw [tnormClosedNilpotentMin_def, ite_eq_left h]

@[simp]
theorem tnormClosedNilpotentMin_of_lt_one {x y : I} (h : (x : ℝ) + (y : ℝ) < 1) :
    tnormClosedNilpotentMin x y = 0 := by
  rw [tnormClosedNilpotentMin_def, ite_eq_right (not_le.mpr h)]

@[simp]
theorem tnormClosedNilpotentMin_one_right (x : I) : tnormClosedNilpotentMin x 1 = x := by
  rw [tnormClosedNilpotentMin_of_one_le (by simp [x.property.1]), min_eq_left unitInterval.le_one']

@[simp]
theorem tnormClosedNilpotentMin_one_left (x : I) : tnormClosedNilpotentMin 1 x = x := by
  rw [tnormClosedNilpotentMin_of_one_le (by simp [x.property.1]), min_eq_right unitInterval.le_one']

/-- `tnormClosedNilpotentMin` is a t-norm on `unitInterval`. -/
theorem isTNorm_tnormClosedNilpotentMin : IsTNorm tnormClosedNilpotentMin := by
  refine ⟨?_, ?_, ?_, tnormClosedNilpotentMin_one_left⟩
  · intro x y z
    by_cases hx1 : x = 1
    · subst hx1; simp
    by_cases hz1 : z = 1
    · subst hz1; simp
    have hx_lt : (x : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr hx1
    have hz_lt : (z : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr hz1
    by_cases hxy : (1 : ℝ) ≤ (x : ℝ) + (y : ℝ) <;>
      by_cases hyz : (1 : ℝ) ≤ (y : ℝ) + (z : ℝ)
    · by_cases hxz : (1 : ℝ) ≤ (x : ℝ) + (z : ℝ)
      · have hL : (1 : ℝ) ≤ (min x y : ℝ) + (z : ℝ) := by rw [min_def]; split_ifs <;> linarith
        have hR : (1 : ℝ) ≤ (x : ℝ) + (min y z : ℝ) := by rw [min_def]; split_ifs <;> linarith
        rw [tnormClosedNilpotentMin_of_one_le hxy, tnormClosedNilpotentMin_of_one_le hL,
          tnormClosedNilpotentMin_of_one_le hyz, tnormClosedNilpotentMin_of_one_le hR, min_assoc]
      · have hL : (min x y : ℝ) + (z : ℝ) < 1 := by
          have : (min x y : ℝ) ≤ (x : ℝ) := min_le_left _ _; linarith
        have hR : (x : ℝ) + (min y z : ℝ) < 1 := by
          have : (min y z : ℝ) ≤ (z : ℝ) := min_le_right _ _; linarith
        rw [tnormClosedNilpotentMin_of_one_le hxy, tnormClosedNilpotentMin_of_lt_one hL,
          tnormClosedNilpotentMin_of_one_le hyz, tnormClosedNilpotentMin_of_lt_one hR]
    · have hL : (min x y : ℝ) + (z : ℝ) < 1 := by
        have : (min x y : ℝ) ≤ (y : ℝ) := min_le_right _ _; linarith
      rw [tnormClosedNilpotentMin_of_one_le hxy, tnormClosedNilpotentMin_of_lt_one hL,
        tnormClosedNilpotentMin_of_lt_one (not_le.mp hyz),
        tnormClosedNilpotentMin_of_lt_one (by simpa using hx_lt)]
    · have hR : (x : ℝ) + (min y z : ℝ) < 1 := by
        have : (min y z : ℝ) ≤ (y : ℝ) := min_le_left _ _; linarith
      rw [tnormClosedNilpotentMin_of_lt_one (not_le.mp hxy),
        tnormClosedNilpotentMin_of_lt_one (by simpa using hz_lt),
        tnormClosedNilpotentMin_of_one_le hyz, tnormClosedNilpotentMin_of_lt_one hR]
    · rw [tnormClosedNilpotentMin_of_lt_one (not_le.mp hxy),
        tnormClosedNilpotentMin_of_lt_one (by simpa using hz_lt),
        tnormClosedNilpotentMin_of_lt_one (not_le.mp hyz),
        tnormClosedNilpotentMin_of_lt_one (by simpa using hx_lt)]
  · intro x y; simp only [tnormClosedNilpotentMin_def, add_comm, min_comm]
  · intro a a' b b' ha hb
    by_cases hab : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ)
    · have hab' : (1 : ℝ) ≤ (a' : ℝ) + (b' : ℝ) := by
        have ha' : (a : ℝ) ≤ (a' : ℝ) := ha; have hb' : (b : ℝ) ≤ (b' : ℝ) := hb; linarith
      rw [tnormClosedNilpotentMin_of_one_le hab, tnormClosedNilpotentMin_of_one_le hab']
      exact min_le_min ha hb
    · rw [tnormClosedNilpotentMin_of_lt_one (not_le.mp hab)]; exact unitInterval.nonneg'

/-- Explicit failure of weak left-continuity of `tnormClosedNilpotentMin` at `(1/2, 1/2)`. -/
theorem tnormClosedNilpotentMin_half_ne_iSup :
    let h : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    tnormClosedNilpotentMin h h ≠
      ⨆ (p : I × I) (_ : (p.1 ≤ h ∧ p.2 < h) ∨ (p.1 < h ∧ p.2 ≤ h)),
        tnormClosedNilpotentMin p.1 p.2 := by
  intro h
  have hval : tnormClosedNilpotentMin h h = h := by
    rw [tnormClosedNilpotentMin_of_one_le (by change (1 : ℝ) ≤ 1 / 2 + 1 / 2; norm_num), min_self]
  have hsup :
      (⨆ (p : I × I) (_ : (p.1 ≤ h ∧ p.2 < h) ∨ (p.1 < h ∧ p.2 ≤ h)),
        tnormClosedNilpotentMin p.1 p.2) = 0 := by
    refine le_antisymm (iSup₂_le fun p hp ↦ ?_) bot_le
    have hlt : (p.1 : ℝ) + (p.2 : ℝ) < 1 := by
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (p.1 : ℝ) ≤ (1 : ℝ) / 2 := h1; have h2' : (p.2 : ℝ) < (1 : ℝ) / 2 := h2; linarith
      · have h1' : (p.1 : ℝ) < (1 : ℝ) / 2 := h1; have h2' : (p.2 : ℝ) ≤ (1 : ℝ) / 2 := h2; linarith
    rw [tnormClosedNilpotentMin_of_lt_one hlt]
  rw [hval, hsup]
  intro heq
  have := congrArg Subtype.val heq
  change (1 : ℝ) / 2 = 0 at this
  norm_num at this

/-- `tnormClosedNilpotentMin` is not weakly left-continuous. -/
theorem not_isWeaklyLeftContinuousOp_tnormClosedNilpotentMin :
    ¬ IsWeaklyLeftContinuousOp tnormClosedNilpotentMin := by
  intro hlc
  let h : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hh_pos : 0 < h := Subtype.coe_lt_coe.mp (by change (0 : ℝ) < 1 / 2; norm_num)
  exact tnormClosedNilpotentMin_half_ne_iSup (hlc h h hh_pos hh_pos)

/-! ### 4. Class `ℒ`, T-Conorms on `ℝ≥0∞`, and Strictness `(LS)` / `(LCS)` -/

/-- A binary operation `L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞` belongs to class `ℒ` (`IsTConormPreOp`) if it is
surjective, jointly monotone, and jointly continuous away from `(0, ⊤)` and `(⊤, 0)`. -/
def IsTConormPreOp (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  Function.Surjective (Function.uncurry L) ∧
    (∀ ⦃u u' v v' : ℝ≥0∞⦄, u ≤ u' → v ≤ v' → L u v ≤ L u' v') ∧
    (∀ p : ℝ≥0∞ × ℝ≥0∞, p ≠ (0, ⊤) → p ≠ (⊤, 0) → ContinuousAt (Function.uncurry L) p)

@[simp, grind =]
theorem isTConormPreOp_iff {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    IsTConormPreOp L ↔
      Function.Surjective (Function.uncurry L) ∧
        (∀ ⦃u u' v v' : ℝ≥0∞⦄, u ≤ u' → v ≤ v' → L u v ≤ L u' v') ∧
        (∀ p : ℝ≥0∞ × ℝ≥0∞, p ≠ (0, ⊤) → p ≠ (⊤, 0) → ContinuousAt (Function.uncurry L) p) :=
  Iff.rfl

namespace IsTConormPreOp

variable {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}

/-- Surjectivity of a class `ℒ` operation. -/
theorem surjective (hL : IsTConormPreOp L) : Function.Surjective (Function.uncurry L) := hL.1

/-- Joint monotonicity of a class `ℒ` operation. -/
theorem mono (hL : IsTConormPreOp L) {u u' v v' : ℝ≥0∞} (hu : u ≤ u') (hv : v ≤ v') :
    L u v ≤ L u' v' := hL.2.1 hu hv

/-- Left monotonicity of a class `ℒ` operation. -/
theorem mono_left (hL : IsTConormPreOp L) {u u' : ℝ≥0∞} (hu : u ≤ u') (v : ℝ≥0∞) :
    L u v ≤ L u' v := hL.2.1 hu le_rfl

/-- Right monotonicity of a class `ℒ` operation. -/
theorem mono_right (hL : IsTConormPreOp L) (u : ℝ≥0∞) {v v' : ℝ≥0∞} (hv : v ≤ v') :
    L u v ≤ L u v' := hL.2.1 le_rfl hv

/-- Joint continuity away from `(0, ⊤)` and `(⊤, 0)` for a class `ℒ` operation. -/
theorem continuousAt (hL : IsTConormPreOp L) {p : ℝ≥0∞ × ℝ≥0∞}
    (hp1 : p ≠ (0, ⊤)) (hp2 : p ≠ (⊤, 0)) : ContinuousAt (Function.uncurry L) p :=
  hL.2.2 p hp1 hp2

/-- Any class `ℒ` operation satisfies `L ⊤ ⊤ = ⊤`. -/
theorem top_top (hL : IsTConormPreOp L) : L ⊤ ⊤ = ⊤ := by
  obtain ⟨⟨u, v⟩, huv⟩ := hL.surjective ⊤
  exact top_unique (huv.symm.le.trans (hL.mono le_top le_top))

end IsTConormPreOp

/-- A **triangular conorm** (t-conorm) on `ℝ≥0∞` is an associative, commutative, jointly monotone
operation with `0` as identity. -/
def IsTConorm (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  (∀ u v w : ℝ≥0∞, L (L u v) w = L u (L v w)) ∧
    (∀ u v : ℝ≥0∞, L u v = L v u) ∧
    (∀ ⦃u u' v v' : ℝ≥0∞⦄, u ≤ u' → v ≤ v' → L u v ≤ L u' v') ∧
    (∀ u : ℝ≥0∞, L 0 u = u)

@[simp, grind =]
theorem isTConorm_iff {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    IsTConorm L ↔
      (∀ u v w : ℝ≥0∞, L (L u v) w = L u (L v w)) ∧
        (∀ u v : ℝ≥0∞, L u v = L v u) ∧
        (∀ ⦃u u' v v' : ℝ≥0∞⦄, u ≤ u' → v ≤ v' → L u v ≤ L u' v') ∧
        (∀ u : ℝ≥0∞, L 0 u = u) := Iff.rfl

namespace IsTConorm

variable {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}

/-- Associativity of a t-conorm. -/
theorem assoc (hL : IsTConorm L) (u v w : ℝ≥0∞) : L (L u v) w = L u (L v w) := hL.1 u v w

/-- Commutativity of a t-conorm. -/
theorem comm (hL : IsTConorm L) (u v : ℝ≥0∞) : L u v = L v u := hL.2.1 u v

/-- Joint monotonicity of a t-conorm. -/
theorem mono (hL : IsTConorm L) {u u' v v' : ℝ≥0∞} (hu : u ≤ u') (hv : v ≤ v') :
    L u v ≤ L u' v' := hL.2.2.1 hu hv

/-- Left monotonicity of a t-conorm. -/
theorem mono_left (hL : IsTConorm L) {u u' : ℝ≥0∞} (hu : u ≤ u') (v : ℝ≥0∞) :
    L u v ≤ L u' v := hL.2.2.1 hu le_rfl

/-- Right monotonicity of a t-conorm. -/
theorem mono_right (hL : IsTConorm L) (u : ℝ≥0∞) {v v' : ℝ≥0∞} (hv : v ≤ v') :
    L u v ≤ L u v' := hL.2.2.1 le_rfl hv

/-- Left identity `L 0 u = u` of a t-conorm. -/
theorem zero_left (hL : IsTConorm L) (u : ℝ≥0∞) : L 0 u = u := hL.2.2.2 u

/-- Right identity `L u 0 = u` of a t-conorm. -/
theorem zero_right (hL : IsTConorm L) (u : ℝ≥0∞) : L u 0 = u :=
  (hL.comm u 0).trans (hL.zero_left u)

/-- Lower bound `u ≤ L u v` for a t-conorm. -/
theorem le_left (hL : IsTConorm L) (u v : ℝ≥0∞) : u ≤ L u v :=
  (hL.zero_right u).symm.le.trans (hL.mono_right u (bot_le : (0 : ℝ≥0∞) ≤ v))

/-- Lower bound `v ≤ L u v` for a t-conorm. -/
theorem le_right (hL : IsTConorm L) (u v : ℝ≥0∞) : v ≤ L u v :=
  (hL.zero_left v).symm.le.trans (hL.mono_left (bot_le : (0 : ℝ≥0∞) ≤ u) v)

/-- Left absorption `L ⊤ u = ⊤` for a t-conorm. -/
theorem top_left (hL : IsTConorm L) (u : ℝ≥0∞) : L ⊤ u = ⊤ := top_unique (hL.le_left ⊤ u)

/-- Right absorption `L u ⊤ = ⊤` for a t-conorm. -/
theorem top_right (hL : IsTConorm L) (u : ℝ≥0∞) : L u ⊤ = ⊤ := top_unique (hL.le_right u ⊤)

/-- Lower bound `max u v ≤ L u v` for a t-conorm. -/
theorem max_le (hL : IsTConorm L) (u v : ℝ≥0∞) : max u v ≤ L u v :=
  _root_.max_le (hL.le_left u v) (hL.le_right u v)

/-- Zero characterization `L u v = 0 ↔ u = 0 ∧ v = 0` for a t-conorm. -/
theorem eq_zero_iff (hL : IsTConorm L) {u v : ℝ≥0∞} : L u v = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun h ↦ ⟨le_antisymm ((hL.le_left u v).trans_eq h) bot_le,
    le_antisymm ((hL.le_right u v).trans_eq h) bot_le⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact hL.zero_left 0

/-- Every jointly continuous t-conorm belongs to class `ℒ`. -/
theorem isTConormPreOp_of_continuous (hL : IsTConorm L)
    (hc : Continuous (Function.uncurry L)) : IsTConormPreOp L :=
  ⟨fun y ↦ ⟨(0, y), hL.zero_left y⟩, fun _ _ _ _ hu hv ↦ hL.mono hu hv,
    fun _ _ _ ↦ hc.continuousAt⟩

end IsTConorm

/-- A class `ℒ` operation for which `0` is a two-sided identity is automatically jointly
continuous on all of `ℝ≥0∞ × ℝ≥0∞`, including at `(0, ⊤)` and `(⊤, 0)`. -/
theorem continuous_of_isTConormPreOp_zero_id {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞}
    (hL : IsTConormPreOp L) (h0l : ∀ x, L 0 x = x) (h0r : ∀ x, L x 0 = x) :
    Continuous (Function.uncurry L) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp1 : p = (0, ⊤)
  · subst hp1
    rw [ContinuousAt, Function.uncurry, h0l ⊤, tendsto_order]
    refine ⟨fun M hM ↦ ?_, fun M hM ↦ False.elim (not_top_lt hM)⟩
    have hprod : Set.univ ×ˢ Set.Ioi M ∈ 𝓝 ((0 : ℝ≥0∞), (⊤ : ℝ≥0∞)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem (Ioi_mem_nhds hM)
    filter_upwards [hprod] with q hq
    exact lt_of_lt_of_le hq.2 ((h0l q.2).symm.le.trans (hL.mono_left bot_le q.2))
  by_cases hp2 : p = (⊤, 0)
  · subst hp2
    rw [ContinuousAt, Function.uncurry, h0r ⊤, tendsto_order]
    refine ⟨fun M hM ↦ ?_, fun M hM ↦ False.elim (not_top_lt hM)⟩
    have hprod : Set.Ioi M ×ˢ Set.univ ∈ 𝓝 ((⊤ : ℝ≥0∞), (0 : ℝ≥0∞)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Ioi_mem_nhds hM) Filter.univ_mem
    filter_upwards [hprod] with q hq
    exact lt_of_lt_of_le hq.1 ((h0r q.1).symm.le.trans (hL.mono_right q.1 bot_le))
  exact hL.continuousAt hp1 hp2

/-- Condition `(LS)`: `L` is strictly increasing whenever both arguments strictly increase. -/
def SatisfiesLS (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ ⦃u u' v v' : ℝ≥0∞⦄, u < u' → v < v' → L u v < L u' v'

@[simp, grind =]
theorem satisfiesLS_iff {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    SatisfiesLS L ↔ ∀ ⦃u u' v v' : ℝ≥0∞⦄, u < u' → v < v' → L u v < L u' v' := Iff.rfl

/-- Condition `(LCS)`: `L` is strictly increasing whenever both arguments strictly increase and
the upper value is finite (`L u' v' < ⊤`). -/
def SatisfiesLCS (L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ ⦃u u' v v' : ℝ≥0∞⦄, u < u' → v < v' → L u' v' < ⊤ → L u v < L u' v'

@[simp, grind =]
theorem satisfiesLCS_iff {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} :
    SatisfiesLCS L ↔ ∀ ⦃u u' v v' : ℝ≥0∞⦄, u < u' → v < v' → L u' v' < ⊤ → L u v < L u' v' :=
  Iff.rfl

/-- Condition `(LS)` implies condition `(LCS)`. -/
theorem SatisfiesLS.satisfiesLCS {L : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞} (h : SatisfiesLS L) :
    SatisfiesLCS L := fun _ _ _ _ hu hv _ ↦ h hu hv

end ProbabilityTheory
