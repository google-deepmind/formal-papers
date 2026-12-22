/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Weighted Sequence Spaces $\ell^p_w(\iota, X)$

This module defines positively weighted Banach sequence spaces `SequenceSpace.WeightedLp p w hw X`
for arbitrary exponent $p \in [0, \infty]$, index type $\iota$, strictly positive weight
$w : \iota \to (0, \infty)$, and normed additive commutative group $X$, without requiring any real
scalar multiplication on $X$.

The construction wraps Mathlib's dependent `lp (fun i ↦ ScaledNorm (w i) (hw i) X) p` over the
positively rescaled norm wrapper `SequenceSpace.ScaledNorm r hr X` (`‖x‖ = r * ‖x.val‖`), while
providing a user-facing `FunLike`, constructor, norm, summability, continuous operator, and closed
coordinate subspace API that stays completely abstract from `toLp` and `ScaledNorm`.

## Main declarations

* **Scaled norm wrapper**: `SequenceSpace.ScaledNorm`, diamond-free `NormedAddCommGroup`,
  `NormedSpace 𝕜`, `CompleteSpace`, `@[simp]` coordinate lemmas (`val_zero`, `val_add`, `val_neg`,
  `val_sub`, `val_nsmul`, `val_zsmul`, `val_smul`), and `norm_def`.
* **Weighted $\ell^p$ space and Banach structure**: `SequenceSpace.WeightedLp`, `FunLike`,
  `WeightedLp.ext`, diamond-free `NormedAddCommGroup`, `NormedSpace 𝕜`, `WeightedLp.toLpEquiv`,
  `CompleteSpace`, and `@[simp, grind =]` coordinate lemmas (`coe_zero`, `coe_add`, `coe_neg`,
  `coe_sub`, `coe_nsmul`, `coe_zsmul`, `coe_smul`, `coe_sum`).
* **Element constructors and norm/summability API**: `WeightedLp.ofMemℓp`,
  `WeightedLp.ofBddAbove`, `WeightedLp.ofForallMulLe`, `WeightedLp.ofSummableOne`,
  `WeightedLp.ofSummableRpow`, `WeightedLp.norm_mul_apply_le_norm`, `WeightedLp.norm_apply_le_div`,
  `WeightedLp.bddAbove_range_mul_norm`, `WeightedLp.norm_eq_ciSup_mul`,
  `WeightedLp.norm_le_of_forall_mul_le`, `WeightedLp.hasSum_mul_norm_one`,
  `WeightedLp.summable_mul_norm_one`, `WeightedLp.norm_eq_tsum_mul_norm_one`,
  `WeightedLp.hasSum_mul_norm_rpow`, and `WeightedLp.norm_eq_tsum_rpow_mul`.
* **Operators and closed coordinate subspaces**: `WeightedLp.evalCLM`, `WeightedLp.norm_evalCLM_le`,
  `WeightedLp.single`, `WeightedLp.norm_single`, `WeightedLp.singleCLM`,
  `WeightedLp.norm_singleCLM_le`, `WeightedLp.changeWeight`, `WeightedLp.norm_changeWeight_le`,
  `WeightedLp.coordSubmodule`, `WeightedLp.isClosed_coordSubmodule`,
  `WeightedLp.completeSpace_coordSubmodule`, `WeightedLp.supportSubmodule`,
  `WeightedLp.isClosed_supportSubmodule`, and `WeightedLp.completeSpace_supportSubmodule`.
* **Infinite-dimensional Hilbert-valued witnesses**: `SequenceSpace.linWeight`,
  `SequenceSpace.sqWeight`, `SequenceSpace.constOneWeight`,
  `SequenceSpace.norm_single_linWeight_hilbert`, `SequenceSpace.sqToLinInclusion`, and
  `SequenceSpace.not_exists_sqWeight_infty_reciprocalShiftSeq`.

## References

* Lucas Backes, Davor Dragicevic, *A characterization of $(μ,ν)$-dichotomies via admissibility*,
  arXiv:2406.04126 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal BigOperators

namespace SequenceSpace

/-! ### Section 1: Positively rescaled norm wrapper -/

/-- Wrapper equipping `X` with the norm `‖x‖ = r * ‖x.val‖` for a strictly positive scalar
`r > 0`, without requiring any `ℝ`-scalar action on `X`. -/
@[ext]
structure ScaledNorm (r : ℝ) (hr : 0 < r) (X : Type*) : Type _ where
  /-- The underlying vector in `X`. -/
  val : X

namespace ScaledNorm

variable {r : ℝ} {hr : 0 < r} {X : Type*}

/-- Diamond-free `NormedAddCommGroup` on `ScaledNorm r hr X` with norm `‖x‖ = r * ‖x.val‖`. -/
instance instNormedAddCommGroup [NormedAddCommGroup X] :
    NormedAddCommGroup (ScaledNorm r hr X) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  norm x := r * ‖x.val‖
  dist x y := r * dist x.val y.val
  edist x y := ENNReal.ofReal (r * dist x.val y.val)
  add_assoc x y z := ScaledNorm.ext (add_assoc x.val y.val z.val)
  zero_add x := ScaledNorm.ext (zero_add x.val)
  add_zero x := ScaledNorm.ext (add_zero x.val)
  nsmul_zero x := ScaledNorm.ext (zero_nsmul x.val)
  nsmul_succ n x := ScaledNorm.ext (succ_nsmul x.val n)
  zsmul_zero' x := ScaledNorm.ext (zero_zsmul x.val)
  zsmul_succ' n x := ScaledNorm.ext (by
    change (((n + 1 : ℕ) : ℤ) • x.val) = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ScaledNorm.ext (by
    change (Int.negSucc n • x.val) = -((n.succ : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := ScaledNorm.ext (neg_add_cancel x.val)
  add_comm x y := ScaledNorm.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ScaledNorm.ext (sub_eq_add_neg x.val y.val)
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    calc r * dist x.val z.val ≤ r * (dist x.val y.val + dist y.val z.val) :=
          mul_le_mul_of_nonneg_left (dist_triangle x.val y.val z.val) hr.le
      _ = r * dist x.val y.val + r * dist y.val z.val := mul_add _ _ _
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    have h0 : dist x.val y.val = 0 := (mul_eq_zero.mp h).resolve_left hr.ne'
    exact ScaledNorm.ext (eq_of_dist_eq_zero h0)
  dist_eq x y := by
    change r * dist x.val y.val = r * ‖-x.val + y.val‖
    rw [dist_eq_norm_neg_add]

/-- Diamond-free `NormedSpace 𝕜` on `ScaledNorm r hr X` over any normed field `𝕜`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    NormedSpace 𝕜 (ScaledNorm r hr X) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ScaledNorm.ext (one_smul 𝕜 x.val)
  mul_smul a b x := ScaledNorm.ext (mul_smul a b x.val)
  smul_zero a := ScaledNorm.ext (smul_zero a)
  smul_add a x y := ScaledNorm.ext (smul_add a x.val y.val)
  add_smul a b x := ScaledNorm.ext (add_smul a b x.val)
  zero_smul x := ScaledNorm.ext (zero_smul 𝕜 x.val)
  norm_smul_le a x := by
    change r * ‖a • x.val‖ ≤ ‖a‖ * (r * ‖x.val‖)
    calc r * ‖a • x.val‖ ≤ r * (‖a‖ * ‖x.val‖) :=
          mul_le_mul_of_nonneg_left (norm_smul_le a x.val) hr.le
      _ = ‖a‖ * (r * ‖x.val‖) := by ring

/-- Completeness of `ScaledNorm r hr X` inherited from `[CompleteSpace X]`. -/
instance instCompleteSpace [NormedAddCommGroup X] [CompleteSpace X] :
    CompleteSpace (ScaledNorm r hr X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hval : CauchySeq fun n ↦ (u n).val := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (r * ε) (mul_pos hr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    change r * dist (u m).val (u n).val < r * ε at hlt
    exact (mul_lt_mul_iff_right₀ hr).mp hlt
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hval
  refine ⟨⟨x⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / r) (div_pos hε hr)
  refine ⟨N, fun n hn ↦ ?_⟩
  change r * dist (u n).val x < ε
  calc r * dist (u n).val x < r * (ε / r) := mul_lt_mul_of_pos_left (hN n hn) hr
    _ = ε := mul_div_cancel₀ ε hr.ne'

/-- The underlying value of `0 : ScaledNorm r hr X` is `0`. -/
@[simp]
theorem val_zero [NormedAddCommGroup X] : (0 : ScaledNorm r hr X).val = 0 := rfl

/-- The underlying value of `x + y` in `ScaledNorm r hr X` is `x.val + y.val`. -/
@[simp]
theorem val_add [NormedAddCommGroup X] (x y : ScaledNorm r hr X) :
    (x + y).val = x.val + y.val := rfl

/-- The underlying value of `-x` in `ScaledNorm r hr X` is `-x.val`. -/
@[simp]
theorem val_neg [NormedAddCommGroup X] (x : ScaledNorm r hr X) : (-x).val = -x.val := rfl

/-- The underlying value of `x - y` in `ScaledNorm r hr X` is `x.val - y.val`. -/
@[simp]
theorem val_sub [NormedAddCommGroup X] (x y : ScaledNorm r hr X) :
    (x - y).val = x.val - y.val := rfl

/-- The underlying value of `n • x` (`n : ℕ`) in `ScaledNorm r hr X` is `n • x.val`. -/
@[simp]
theorem val_nsmul [NormedAddCommGroup X] (n : ℕ) (x : ScaledNorm r hr X) :
    (n • x).val = n • x.val := rfl

/-- The underlying value of `n • x` (`n : ℤ`) in `ScaledNorm r hr X` is `n • x.val`. -/
@[simp]
theorem val_zsmul [NormedAddCommGroup X] (n : ℤ) (x : ScaledNorm r hr X) :
    (n • x).val = n • x.val := rfl

/-- The underlying value of `c • x` (`c : 𝕜`) in `ScaledNorm r hr X` is `c • x.val`. -/
@[simp]
theorem val_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (c : 𝕜) (x : ScaledNorm r hr X) : (c • x).val = c • x.val := rfl

/-- Definitional norm formula `‖x‖ = r * ‖x.val‖` on `ScaledNorm r hr X`. -/
theorem norm_def [NormedAddCommGroup X] (x : ScaledNorm r hr X) : ‖x‖ = r * ‖x.val‖ := rfl

end ScaledNorm

/-! ### Section 2: Weighted `ℓᵖ` sequence space and Banach structure -/

/-- The positively weighted sequence space $\ell^p_w(\iota, X)$ for exponent `p : ℝ≥0∞`,
strictly positive weight `w : ι → ℝ` (`hw : ∀ i, 0 < w i`), and normed additive commutative group
`X`, consisting of `f : ι → X` such that `(w i * ‖f i‖)_{i : ι}` lies in `ℓ^p`. -/
structure WeightedLp (p : ℝ≥0∞) {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (X : Type*) [NormedAddCommGroup X] : Type _ where
  /-- Underlying element of the dependent `ℓᵖ` space with coordinatewise scaled norms. -/
  toLp : lp (fun i ↦ ScaledNorm (w i) (hw i) X) p

namespace WeightedLp

section Instances

variable {p : ℝ≥0∞} {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {X : Type*} [NormedAddCommGroup X]

/-- Function-like coercion viewing `f : WeightedLp p w hw X` as a sequence `ι → X`. -/
instance instFunLike : FunLike (WeightedLp p w hw X) ι X where
  coe f i := (f.toLp i).val
  coe_injective f g h := by
    cases f with | mk fl =>
    cases g with | mk gl =>
    congr 1
    ext i
    exact congrFun h i

/-- Coordinatewise extensionality for `WeightedLp p w hw X`. -/
@[ext]
theorem ext {f g : WeightedLp p w hw X} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext f g h

/-- Additive commutative group structure on `WeightedLp p w hw X` for every `p : ℝ≥0∞`. -/
instance instAddCommGroup : AddCommGroup (WeightedLp p w hw X) where
  zero := ⟨0⟩
  add f g := ⟨f.toLp + g.toLp⟩
  neg f := ⟨-f.toLp⟩
  sub f g := ⟨f.toLp - g.toLp⟩
  nsmul n f := ⟨n • f.toLp⟩
  zsmul n f := ⟨n • f.toLp⟩
  add_assoc f g h := congrArg WeightedLp.mk (add_assoc f.toLp g.toLp h.toLp)
  zero_add f := congrArg WeightedLp.mk (zero_add f.toLp)
  add_zero f := congrArg WeightedLp.mk (add_zero f.toLp)
  nsmul_zero f := congrArg WeightedLp.mk (zero_nsmul f.toLp)
  nsmul_succ n f := congrArg WeightedLp.mk (succ_nsmul f.toLp n)
  zsmul_zero' f := congrArg WeightedLp.mk (zero_zsmul f.toLp)
  zsmul_succ' n f := congrArg WeightedLp.mk (by
    change (((n + 1 : ℕ) : ℤ) • f.toLp) = (n : ℤ) • f.toLp + f.toLp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n f := congrArg WeightedLp.mk (by
    change (Int.negSucc n • f.toLp) = -((n.succ : ℤ) • f.toLp)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel f := congrArg WeightedLp.mk (neg_add_cancel f.toLp)
  add_comm f g := congrArg WeightedLp.mk (add_comm f.toLp g.toLp)
  sub_eq_add_neg f g := congrArg WeightedLp.mk (sub_eq_add_neg f.toLp g.toLp)

/-- Norm on `WeightedLp p w hw X` for every `p : ℝ≥0∞`. -/
instance instNorm : Norm (WeightedLp p w hw X) where
  norm f := ‖f.toLp‖

/-- Diamond-free `NormedAddCommGroup` on `WeightedLp p w hw X` for `1 ≤ p`. -/
instance instNormedAddCommGroup [Fact (1 ≤ p)] :
    NormedAddCommGroup (WeightedLp p w hw X) where
  dist f g := dist f.toLp g.toLp
  edist f g := edist f.toLp g.toLp
  dist_self f := dist_self f.toLp
  dist_comm f g := dist_comm f.toLp g.toLp
  dist_triangle f g h := dist_triangle f.toLp g.toLp h.toLp
  edist_dist f g := edist_dist f.toLp g.toLp
  eq_of_dist_eq_zero h := congrArg WeightedLp.mk (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toLp g.toLp = ‖-f.toLp + g.toLp‖
    exact dist_eq_norm_neg_add f.toLp g.toLp

/-- `𝕜`-module structure on `WeightedLp p w hw X` for every `p : ℝ≥0∞`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] :
    Module 𝕜 (WeightedLp p w hw X) where
  smul c f := ⟨c • f.toLp⟩
  one_smul f := congrArg WeightedLp.mk (one_smul 𝕜 f.toLp)
  mul_smul a b f := congrArg WeightedLp.mk (mul_smul a b f.toLp)
  smul_zero a := congrArg WeightedLp.mk (smul_zero a)
  smul_add a f g := congrArg WeightedLp.mk (smul_add a f.toLp g.toLp)
  add_smul a b f := congrArg WeightedLp.mk (add_smul a b f.toLp)
  zero_smul f := congrArg WeightedLp.mk (zero_smul 𝕜 f.toLp)

/-- Diamond-free `NormedSpace 𝕜` on `WeightedLp p w hw X` for `1 ≤ p`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)] :
    NormedSpace 𝕜 (WeightedLp p w hw X) where
  norm_smul_le a f := norm_smul_le a f.toLp

/-- Canonical linear isometric equivalence between `WeightedLp p w hw X` and the dependent `ℓᵖ`
space `lp (fun i ↦ ScaledNorm (w i) (hw i) X) p`. -/
@[expose] def toLpEquiv (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)] :
    WeightedLp p w hw X ≃ₗᵢ[𝕜] lp (fun i ↦ ScaledNorm (w i) (hw i) X) p where
  toFun := WeightedLp.toLp
  invFun := WeightedLp.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `toLpEquiv 𝕜` maps `f` to `f.toLp`. -/
@[simp]
theorem toLpEquiv_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)]
    (f : WeightedLp p w hw X) : toLpEquiv 𝕜 f = f.toLp := rfl

/-- `(toLpEquiv 𝕜).symm` wraps `g : lp _ p` as `WeightedLp.mk g`. -/
@[simp]
theorem toLpEquiv_symm_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)]
    (g : lp (fun i ↦ ScaledNorm (w i) (hw i) X) p) :
    (toLpEquiv 𝕜 (p := p) (w := w) (hw := hw) (X := X)).symm g = ⟨g⟩ := rfl

/-- Completeness of `WeightedLp p w hw X` whenever `1 ≤ p` and `X` is complete. -/
instance instCompleteSpace [Fact (1 ≤ p)] [CompleteSpace X] :
    CompleteSpace (WeightedLp p w hw X) :=
  let e : WeightedLp p w hw X ≃ᵢ lp (fun i ↦ ScaledNorm (w i) (hw i) X) p :=
    { toFun := WeightedLp.toLp
      invFun := WeightedLp.mk
      left_inv _ := rfl
      right_inv _ := rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  e.completeSpace_iff.mpr inferInstance

/-- The zero element of `WeightedLp p w hw X` coerces to the zero function. -/
@[simp, grind =]
theorem coe_zero : ⇑(0 : WeightedLp p w hw X) = 0 := rfl

/-- Addition in `WeightedLp p w hw X` coerces to pointwise addition. -/
@[simp, grind =]
theorem coe_add (f g : WeightedLp p w hw X) : ⇑(f + g) = ⇑f + ⇑g := rfl

/-- Negation in `WeightedLp p w hw X` coerces to pointwise negation. -/
@[simp, grind =]
theorem coe_neg (f : WeightedLp p w hw X) : ⇑(-f) = -⇑f := rfl

/-- Subtraction in `WeightedLp p w hw X` coerces to pointwise subtraction. -/
@[simp, grind =]
theorem coe_sub (f g : WeightedLp p w hw X) : ⇑(f - g) = ⇑f - ⇑g := rfl

/-- Natural-number scalar multiplication in `WeightedLp p w hw X` coerces pointwise. -/
@[simp, grind =]
theorem coe_nsmul (n : ℕ) (f : WeightedLp p w hw X) : ⇑(n • f) = n • ⇑f := rfl

/-- Integer scalar multiplication in `WeightedLp p w hw X` coerces pointwise. -/
@[simp, grind =]
theorem coe_zsmul (n : ℤ) (f : WeightedLp p w hw X) : ⇑(n • f) = n • ⇑f := rfl

/-- Scalar multiplication in `WeightedLp p w hw X` coerces to pointwise scalar multiplication. -/
@[simp, grind =]
theorem coe_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (c : 𝕜) (f : WeightedLp p w hw X) : ⇑(c • f) = c • ⇑f := rfl

/-- Finite sums in `WeightedLp p w hw X` coerce to pointwise finite sums. -/
@[simp, grind =]
theorem coe_sum {κ : Type*} (s : Finset κ) (F : κ → WeightedLp p w hw X) :
    ⇑(∑ k ∈ s, F k) = ∑ k ∈ s, ⇑(F k) :=
  map_sum ({ toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } :
    WeightedLp p w hw X →+ (ι → X)) F s

/-- Pointwise evaluation of `0 : WeightedLp p w hw X`. -/
@[grind =]
theorem zero_apply (i : ι) : (0 : WeightedLp p w hw X) i = 0 := rfl

/-- Pointwise evaluation of `f + g` in `WeightedLp p w hw X`. -/
@[grind =]
theorem add_apply (f g : WeightedLp p w hw X) (i : ι) : (f + g) i = f i + g i := rfl

/-- Pointwise evaluation of `-f` in `WeightedLp p w hw X`. -/
@[grind =]
theorem neg_apply (f : WeightedLp p w hw X) (i : ι) : (-f) i = -f i := rfl

/-- Pointwise evaluation of `f - g` in `WeightedLp p w hw X`. -/
@[grind =]
theorem sub_apply (f g : WeightedLp p w hw X) (i : ι) : (f - g) i = f i - g i := rfl

/-- Pointwise evaluation of `c • f` in `WeightedLp p w hw X`. -/
@[grind =]
theorem smul_apply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (c : 𝕜) (f : WeightedLp p w hw X) (i : ι) : (c • f) i = c • f i := rfl

/-- Pointwise evaluation of a finite sum in `WeightedLp p w hw X`. -/
@[grind =]
theorem sum_apply {κ : Type*} (s : Finset κ) (F : κ → WeightedLp p w hw X) (i : ι) :
    (∑ k ∈ s, F k) i = ∑ k ∈ s, F k i := by
  simp [coe_sum]

end Instances

/-! ### Section 3: Element constructors -/

section Constructors

variable {p : ℝ≥0∞} {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {X : Type*} [NormedAddCommGroup X]

/-- Construct an element of `WeightedLp p w hw X` from a sequence `f : ι → X` whose weighted
norms `(w i * ‖f i‖)_{i : ι}` belong to `ℓᵖ`. -/
@[expose] def ofMemℓp (f : ι → X) (hf : Memℓp (fun i ↦ w i * ‖f i‖) p) : WeightedLp p w hw X :=
  ⟨⟨fun i ↦ ⟨f i⟩, show Memℓp (fun i ↦ (⟨f i⟩ : ScaledNorm (w i) (hw i) X)) p from by
    have hnorm : ∀ i, ‖(⟨f i⟩ : ScaledNorm (w i) (hw i) X)‖ = ‖w i * ‖f i‖‖ := fun i ↦ by
      rw [ScaledNorm.norm_def, Real.norm_of_nonneg (mul_nonneg (hw i).le (norm_nonneg _))]
    rcases p.trichotomy with rfl | rfl | hp
    · have hzero : ∀ i, (⟨f i⟩ : ScaledNorm (w i) (hw i) X) ≠ 0 ↔ w i * ‖f i‖ ≠ 0 :=
          fun i ↦ by
        simp only [ne_eq, ScaledNorm.ext_iff, ScaledNorm.val_zero, mul_eq_zero, (hw i).ne',
          norm_eq_zero, false_or]
      simpa only [memℓp_zero_iff, hzero] using hf
    · simpa only [memℓp_infty_iff, hnorm] using hf
    · simpa only [memℓp_gen_iff hp, hnorm] using hf⟩⟩

/-- Coordinate evaluation of `WeightedLp.ofMemℓp f hf`. -/
@[simp, grind =]
theorem ofMemℓp_apply (f : ι → X) (hf : Memℓp (fun i ↦ w i * ‖f i‖) p) (i : ι) :
    ofMemℓp (hw := hw) f hf i = f i := rfl

/-- Construct an element of `WeightedLp ∞ w hw X` from a sequence `f : ι → X` with bounded
weighted norms `w i * ‖f i‖`. -/
@[expose] def ofBddAbove (f : ι → X) (hf : BddAbove (Set.range fun i ↦ w i * ‖f i‖)) :
    WeightedLp ∞ w hw X :=
  ofMemℓp f (memℓp_infty <| by
    simpa [Real.norm_of_nonneg (mul_nonneg (hw _).le (norm_nonneg _))] using hf)

/-- Coordinate evaluation of `WeightedLp.ofBddAbove f hf`. -/
@[simp, grind =]
theorem ofBddAbove_apply (f : ι → X) (hf : BddAbove (Set.range fun i ↦ w i * ‖f i‖)) (i : ι) :
    ofBddAbove (hw := hw) f hf i = f i := rfl

/-- Construct an element of `WeightedLp ∞ w hw X` from a uniform pointwise bound
`∀ i, w i * ‖f i‖ ≤ C`. -/
@[expose] def ofForallMulLe (f : ι → X) {C : ℝ} (hC : ∀ i, w i * ‖f i‖ ≤ C) :
    WeightedLp ∞ w hw X :=
  ofBddAbove f ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩

/-- Coordinate evaluation of `WeightedLp.ofForallMulLe f hC`. -/
@[simp, grind =]
theorem ofForallMulLe_apply (f : ι → X) {C : ℝ} (hC : ∀ i, w i * ‖f i‖ ≤ C) (i : ι) :
    ofForallMulLe (hw := hw) f hC i = f i := rfl

/-- Construct an element of `WeightedLp 1 w hw X` from a sequence `f : ι → X` with summable
weighted norms `w i * ‖f i‖`. -/
@[expose] def ofSummableOne (f : ι → X) (hf : Summable fun i ↦ w i * ‖f i‖) :
    WeightedLp 1 w hw X :=
  ofMemℓp f (memℓp_gen <| by
    simpa [Real.norm_of_nonneg (mul_nonneg (hw _).le (norm_nonneg _))] using hf)

/-- Coordinate evaluation of `WeightedLp.ofSummableOne f hf`. -/
@[simp, grind =]
theorem ofSummableOne_apply (f : ι → X) (hf : Summable fun i ↦ w i * ‖f i‖) (i : ι) :
    ofSummableOne (hw := hw) f hf i = f i := rfl

/-- Construct an element of `WeightedLp p w hw X` (for `0 < p.toReal`) from summability of the
`p.toReal`-th powers `(w i * ‖f i‖) ^ p.toReal`. -/
@[expose] def ofSummableRpow (f : ι → X) (hp : 0 < p.toReal)
    (hf : Summable fun i ↦ (w i * ‖f i‖) ^ p.toReal) : WeightedLp p w hw X :=
  ofMemℓp f ((memℓp_gen_iff hp).mpr <| by
    simpa [Real.norm_of_nonneg (mul_nonneg (hw _).le (norm_nonneg _))] using hf)

/-- Coordinate evaluation of `WeightedLp.ofSummableRpow f hp hf`. -/
@[simp, grind =]
theorem ofSummableRpow_apply (f : ι → X) (hp : 0 < p.toReal)
    (hf : Summable fun i ↦ (w i * ‖f i‖) ^ p.toReal) (i : ι) :
    ofSummableRpow (hw := hw) f hp hf i = f i := rfl

end Constructors

/-! ### Section 4: Norm and summability API -/

section NormAPI

variable {p : ℝ≥0∞} {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {X : Type*} [NormedAddCommGroup X]

/-- Nonnegativity of the `WeightedLp p w hw X` norm for every `p : ℝ≥0∞`. -/
theorem norm_nonneg' (f : WeightedLp p w hw X) : 0 ≤ ‖f‖ :=
  lp.norm_nonneg' f.toLp

/-- For `p ≠ 0`, each weighted coordinate norm `w i * ‖f i‖` is bounded by `‖f‖`. -/
theorem norm_mul_apply_le_norm (hp : p ≠ 0) (f : WeightedLp p w hw X) (i : ι) :
    w i * ‖f i‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm hp f.toLp i

/-- For `p ≠ 0`, each coordinate norm satisfies `‖f i‖ ≤ ‖f‖ / w i`. -/
theorem norm_apply_le_div (hp : p ≠ 0) (f : WeightedLp p w hw X) (i : ι) :
    ‖f i‖ ≤ ‖f‖ / w i :=
  (le_div_iff₀ (hw i)).mpr (by simpa only [mul_comm] using norm_mul_apply_le_norm hp f i)

/-- The range of weighted norms `w i * ‖f i‖` of `f : WeightedLp ∞ w hw X` is bounded above. -/
theorem bddAbove_range_mul_norm (f : WeightedLp ∞ w hw X) :
    BddAbove (Set.range fun i ↦ w i * ‖f i‖) :=
  ⟨‖f‖, by rintro _ ⟨i, rfl⟩; exact norm_mul_apply_le_norm ENNReal.top_ne_zero f i⟩

/-- For `p = ∞`, the norm of `f : WeightedLp ∞ w hw X` equals `⨆ i, w i * ‖f i‖`. -/
theorem norm_eq_ciSup_mul (f : WeightedLp ∞ w hw X) :
    ‖f‖ = ⨆ i, w i * ‖f i‖ :=
  lp.norm_eq_ciSup f.toLp

/-- For `p = ∞` and `0 ≤ C`, `‖f‖ ≤ C` whenever `∀ i, w i * ‖f i‖ ≤ C`. -/
theorem norm_le_of_forall_mul_le (f : WeightedLp ∞ w hw X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, w i * ‖f i‖ ≤ C) : ‖f‖ ≤ C :=
  lp.norm_le_of_forall_le hC fun i ↦ h i

/-- For `0 < p.toReal`, the family `(w i * ‖f i‖) ^ p.toReal` sums to `‖f‖ ^ p.toReal`. -/
theorem hasSum_mul_norm_rpow (hp : 0 < p.toReal) (f : WeightedLp p w hw X) :
    HasSum (fun i ↦ (w i * ‖f i‖) ^ p.toReal) (‖f‖ ^ p.toReal) :=
  lp.hasSum_norm hp f.toLp

/-- For `0 < p.toReal`, the family `(w i * ‖f i‖) ^ p.toReal` is summable. -/
theorem summable_mul_norm_rpow (hp : 0 < p.toReal) (f : WeightedLp p w hw X) :
    Summable fun i ↦ (w i * ‖f i‖) ^ p.toReal :=
  (hasSum_mul_norm_rpow hp f).summable

/-- For `0 < p.toReal`, `‖f‖ = (∑' i, (w i * ‖f i‖) ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem norm_eq_tsum_rpow_mul (hp : 0 < p.toReal) (f : WeightedLp p w hw X) :
    ‖f‖ = (∑' i, (w i * ‖f i‖) ^ p.toReal) ^ (1 / p.toReal) :=
  lp.norm_eq_tsum_rpow hp f.toLp

/-- For `p = 1`, the weighted norms `w i * ‖f i‖` sum to `‖f‖`. -/
theorem hasSum_mul_norm_one (f : WeightedLp 1 w hw X) :
    HasSum (fun i ↦ w i * ‖f i‖) ‖f‖ := by
  simpa using hasSum_mul_norm_rpow (p := (1 : ℝ≥0∞)) (by norm_num) f

/-- For `p = 1`, the weighted norms `w i * ‖f i‖` are summable. -/
theorem summable_mul_norm_one (f : WeightedLp 1 w hw X) :
    Summable fun i ↦ w i * ‖f i‖ :=
  (hasSum_mul_norm_one f).summable

/-- For `p = 1`, `‖f‖ = ∑' i, w i * ‖f i‖`. -/
theorem norm_eq_tsum_mul_norm_one (f : WeightedLp 1 w hw X) :
    ‖f‖ = ∑' i, w i * ‖f i‖ :=
  (hasSum_mul_norm_one f).tsum_eq.symm

end NormAPI

/-! ### Section 5: Operators and closed coordinate subspaces -/

section Operators

variable {p : ℝ≥0∞} {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {X : Type*} [NormedAddCommGroup X]

/-- Continuous coordinate evaluation `f ↦ f i` as a bounded `𝕜`-linear map
`WeightedLp p w hw X →L[𝕜] X`. -/
@[expose] def evalCLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)] (i : ι) :
    WeightedLp p w hw X →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun f := f i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (w i)⁻¹ fun f ↦ by
      have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      change ‖f i‖ ≤ (w i)⁻¹ * ‖f‖
      simpa only [inv_mul_eq_div] using norm_apply_le_div hp f i

/-- Evaluation formula for `WeightedLp.evalCLM 𝕜 i`. -/
@[simp, grind =]
theorem evalCLM_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)]
    (i : ι) (f : WeightedLp p w hw X) : evalCLM 𝕜 i f = f i := rfl

/-- Operator norm bound `‖evalCLM 𝕜 i‖ ≤ (w i)⁻¹`. -/
theorem norm_evalCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)]
    (i : ι) : ‖(evalCLM 𝕜 i : WeightedLp p w hw X →L[𝕜] X)‖ ≤ (w i)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (hw i).le) _

/-- The `WeightedLp p w hw X` element supported at `i : ι` with value `x : X`. -/
@[expose] def single (p : ℝ≥0∞) [DecidableEq ι] (i : ι) (x : X) : WeightedLp p w hw X :=
  ⟨lp.single p i ⟨x⟩⟩

/-- Coordinate formula for `WeightedLp.single p i x`. -/
@[simp, grind =]
theorem single_apply [DecidableEq ι] (i : ι) (x : X) (j : ι) :
    (single p i x : WeightedLp p w hw X) j = (Pi.single i x : ι → X) j := by
  by_cases h : j = i
  · subst h
    change (lp.single (E := fun i ↦ ScaledNorm (w i) (hw i) X) p j ⟨x⟩ j).val =
      Pi.single (M := fun _ ↦ X) j x j
    rw [lp.single_apply, Pi.single_eq_same, Pi.single_eq_same]
  · change (lp.single (E := fun i ↦ ScaledNorm (w i) (hw i) X) p i ⟨x⟩ j).val =
      Pi.single (M := fun _ ↦ X) i x j
    rw [lp.single_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, ScaledNorm.val_zero]

/-- Evaluation of `WeightedLp.single p i x` at the supported index `i`. -/
theorem single_apply_self [DecidableEq ι] (i : ι) (x : X) :
    (single p i x : WeightedLp p w hw X) i = x := by
  rw [single_apply, Pi.single_eq_same]

/-- Evaluation of `WeightedLp.single p i x` away from the supported index `i`. -/
theorem single_apply_ne [DecidableEq ι] (i : ι) (x : X) {j : ι} (hji : j ≠ i) :
    (single p i x : WeightedLp p w hw X) j = 0 := by
  rw [single_apply, Pi.single_eq_of_ne hji]

/-- Exact norm of `WeightedLp.single p i x` for `0 < p`: `‖single p i x‖ = w i * ‖x‖`. -/
theorem norm_single [DecidableEq ι] (hp : 0 < p) (i : ι) (x : X) :
    ‖(single p i x : WeightedLp p w hw X)‖ = w i * ‖x‖ := by
  change ‖lp.single (E := fun i ↦ ScaledNorm (w i) (hw i) X) p i ⟨x⟩‖ = w i * ‖x‖
  rw [lp.norm_single hp, ScaledNorm.norm_def]

/-- Continuous coordinate insertion `x ↦ single p i x` as a bounded `𝕜`-linear map
`X →L[𝕜] WeightedLp p w hw X`. -/
@[expose] def singleCLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] [Fact (1 ≤ p)] (i : ι) : X →L[𝕜] WeightedLp p w hw X :=
  LinearMap.mkContinuous
    { toFun x := single p i x
      map_add' x y := by
        ext j
        change (single p i (x + y) : WeightedLp p w hw X) j =
          (single p i x : WeightedLp p w hw X) j + (single p i y : WeightedLp p w hw X) j
        simp only [single_apply, Pi.single_add, Pi.add_apply]
      map_smul' c x := by
        ext j
        change (single p i (c • x) : WeightedLp p w hw X) j =
          c • (single p i x : WeightedLp p w hw X) j
        simp only [single_apply, Pi.single_smul, Pi.smul_apply] }
    (w i) fun x ↦ by
      have hp : 0 < p := zero_lt_one.trans_le Fact.out
      exact (norm_single hp i x).le

/-- Evaluation formula for `WeightedLp.singleCLM 𝕜 i`. -/
@[simp, grind =]
theorem singleCLM_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] [Fact (1 ≤ p)] (i : ι) (x : X) :
    (singleCLM 𝕜 i : X →L[𝕜] WeightedLp p w hw X) x = single p i x := rfl

/-- Operator norm bound `‖singleCLM 𝕜 i‖ ≤ w i`. -/
theorem norm_singleCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] [Fact (1 ≤ p)] (i : ι) :
    ‖(singleCLM 𝕜 i : X →L[𝕜] WeightedLp p w hw X)‖ ≤ w i :=
  LinearMap.mkContinuous_norm_le _ (hw i).le _

/-- Exact operator norm `‖singleCLM 𝕜 i‖ = w i` when `X` is nontrivial. -/
theorem norm_singleCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [DecidableEq ι] [Fact (1 ≤ p)] [Nontrivial X] (i : ι) :
    ‖(singleCLM 𝕜 i : X →L[𝕜] WeightedLp p w hw X)‖ = w i := by
  refine le_antisymm (norm_singleCLM_le 𝕜 i) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle := (singleCLM 𝕜 i : X →L[𝕜] WeightedLp p w hw X).le_opNorm x
  rw [singleCLM_apply, norm_single (zero_lt_one.trans_le Fact.out)] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- Exact operator norm `‖evalCLM 𝕜 i‖ = (w i)⁻¹` when `X` is nontrivial. -/
theorem norm_evalCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] [Nontrivial X] (i : ι) :
    ‖(evalCLM 𝕜 i : WeightedLp p w hw X →L[𝕜] X)‖ = (w i)⁻¹ := by
  classical
  refine le_antisymm (norm_evalCLM_le 𝕜 i) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hpos : 0 < w i * ‖x‖ := mul_pos (hw i) (norm_pos_iff.mpr hx)
  have hle := (evalCLM 𝕜 i : WeightedLp p w hw X →L[𝕜] X).le_opNorm (single p i x)
  rw [evalCLM_apply, single_apply_self, norm_single (zero_lt_one.trans_le Fact.out)] at hle
  have hle' : (w i)⁻¹ * (w i * ‖x‖) ≤
      ‖(evalCLM 𝕜 i : WeightedLp p w hw X →L[𝕜] X)‖ * (w i * ‖x‖) := by
    simpa [inv_mul_cancel_left₀ (hw i).ne'] using hle
  exact le_of_mul_le_mul_right hle' hpos

/-- Domination `∀ i, w₁ i ≤ C * w₂ i` (`0 ≤ C`) preserves weighted `ℓᵖ` membership. -/
theorem memℓp_of_weight_le [Fact (1 ≤ p)] {w₁ w₂ : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ i, w₁ i ≤ C * w₂ i) (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    (f : WeightedLp p w₂ hw₂ X) :
    Memℓp (fun i ↦ w₁ i * ‖f i‖) p := by
  have hpt : ∀ i, w₁ i * ‖f i‖ ≤ C * (w₂ i * ‖f i‖) := fun i ↦ by
    calc w₁ i * ‖f i‖ ≤ (C * w₂ i) * ‖f i‖ :=
          mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _)
      _ = C * (w₂ i * ‖f i‖) := mul_assoc _ _ _
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨C * ‖f‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (hw₁ i).le (norm_nonneg _))]
    exact (hpt i).trans (mul_le_mul_of_nonneg_left
      (norm_mul_apply_le_norm ENNReal.top_ne_zero f i) hC)
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    refine (memℓp_gen_iff hp0).mpr ?_
    have hsum := (summable_mul_norm_rpow hp0 f).mul_left (C ^ p.toReal)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hsum
    rw [Real.norm_of_nonneg (mul_nonneg (hw₁ i).le (norm_nonneg _)),
      ← Real.mul_rpow hC (mul_nonneg (hw₂ i).le (norm_nonneg _))]
    exact Real.rpow_le_rpow (mul_nonneg (hw₁ i).le (norm_nonneg _)) (hpt i) hp0.le

/-- Continuous linear inclusion `WeightedLp p w₂ hw₂ X →L[𝕜] WeightedLp p w₁ hw₁ X`
induced by a uniform weight domination `∀ i, w₁ i ≤ C * w₂ i` (`0 ≤ C`). -/
@[expose] def changeWeight (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)]
    {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ i, w₁ i ≤ C * w₂ i) :
    WeightedLp p w₂ hw₂ X →L[𝕜] WeightedLp p w₁ hw₁ X :=
  LinearMap.mkContinuous
    { toFun f := ofMemℓp (⇑f) (memℓp_of_weight_le hC hle hw₁ hw₂ f)
      map_add' _ _ := by ext i; simp
      map_smul' _ _ := by ext i; simp }
    C fun f ↦ by
      have hpt : ∀ i, w₁ i * ‖f i‖ ≤ C * (w₂ i * ‖f i‖) := fun i ↦ by
        calc w₁ i * ‖f i‖ ≤ (C * w₂ i) * ‖f i‖ :=
              mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _)
          _ = C * (w₂ i * ‖f i‖) := mul_assoc _ _ _
      rcases eq_or_ne p ∞ with rfl | hp
      · refine norm_le_of_forall_mul_le _ (mul_nonneg hC (norm_nonneg f)) fun i ↦ ?_
        change w₁ i * ‖ofMemℓp (hw := hw₁) (⇑f) (memℓp_of_weight_le hC hle hw₁ hw₂ f) i‖ ≤
          C * ‖f‖
        rw [ofMemℓp_apply]
        exact (hpt i).trans (mul_le_mul_of_nonneg_left
          (norm_mul_apply_le_norm ENNReal.top_ne_zero f i) hC)
      · have hp0 : 0 < p.toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
        let g : WeightedLp p w₁ hw₁ X := ofMemℓp (⇑f) (memℓp_of_weight_le hC hle hw₁ hw₂ f)
        have htsum : ∑' i, (w₁ i * ‖g i‖) ^ p.toReal ≤ (C * ‖f‖) ^ p.toReal := by
          have hle_sum : ∑' i, (w₁ i * ‖g i‖) ^ p.toReal ≤
              ∑' i, C ^ p.toReal * (w₂ i * ‖f i‖) ^ p.toReal :=
            (summable_mul_norm_rpow hp0 g).tsum_le_tsum (fun i ↦ by
              rw [show g i = f i from rfl,
                ← Real.mul_rpow hC (mul_nonneg (hw₂ i).le (norm_nonneg _))]
              exact Real.rpow_le_rpow (mul_nonneg (hw₁ i).le (norm_nonneg _)) (hpt i) hp0.le)
              ((summable_mul_norm_rpow hp0 f).mul_left _)
          calc ∑' i, (w₁ i * ‖g i‖) ^ p.toReal
              ≤ ∑' i, C ^ p.toReal * (w₂ i * ‖f i‖) ^ p.toReal := hle_sum
            _ = C ^ p.toReal * ∑' i, (w₂ i * ‖f i‖) ^ p.toReal := tsum_mul_left
            _ = C ^ p.toReal * ‖f‖ ^ p.toReal := by
                rw [(hasSum_mul_norm_rpow hp0 f).tsum_eq]
            _ = (C * ‖f‖) ^ p.toReal := (Real.mul_rpow hC (norm_nonneg f)).symm
        change ‖g‖ ≤ C * ‖f‖
        rw [norm_eq_tsum_rpow_mul hp0]
        calc (∑' i, (w₁ i * ‖g i‖) ^ p.toReal) ^ (1 / p.toReal)
            ≤ ((C * ‖f‖) ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow
                (tsum_nonneg fun i ↦ Real.rpow_nonneg (mul_nonneg (hw₁ i).le (norm_nonneg _)) _)
                htsum (one_div_nonneg.mpr hp0.le)
          _ = C * ‖f‖ := by
              rw [← Real.rpow_mul (mul_nonneg hC (norm_nonneg f)),
                mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Coordinate evaluation of `WeightedLp.changeWeight`. -/
@[simp, grind =]
theorem changeWeight_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] [Fact (1 ≤ p)]
    {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ i, w₁ i ≤ C * w₂ i)
    (f : WeightedLp p w₂ hw₂ X) (i : ι) :
    changeWeight 𝕜 hw₁ hw₂ hC hle f i = f i := rfl

/-- Operator norm bound `‖changeWeight 𝕜 hw₁ hw₂ hC hle‖ ≤ C`. -/
theorem norm_changeWeight_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ i, w₁ i ≤ C * w₂ i) :
    ‖(changeWeight 𝕜 (p := p) (X := X) hw₁ hw₂ hC hle :
      WeightedLp p w₂ hw₂ X →L[𝕜] WeightedLp p w₁ hw₁ X)‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Coordinatewise `𝕜`-submodule `{f : WeightedLp p w hw X | ∀ i, f i ∈ V i}` determined by a
family of subspaces `V : ι → Submodule 𝕜 X`. -/
@[expose] def coordSubmodule (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X]
    (V : ι → Submodule 𝕜 X) : Submodule 𝕜 (WeightedLp p w hw X) where
  carrier := {f | ∀ i, f i ∈ V i}
  zero_mem' i := (V i).zero_mem
  add_mem' hx hy i := (V i).add_mem (hx i) (hy i)
  smul_mem' c _ hx i := (V i).smul_mem c (hx i)

/-- Membership characterization for `WeightedLp.coordSubmodule`. -/
@[grind =]
theorem mem_coordSubmodule_iff {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (V : ι → Submodule 𝕜 X) (f : WeightedLp p w hw X) :
    f ∈ coordSubmodule 𝕜 V ↔ ∀ i, f i ∈ V i := Iff.rfl

/-- `coordSubmodule 𝕜 V` is closed in `WeightedLp p w hw X` whenever each `V i` is closed in `X`.
-/
theorem isClosed_coordSubmodule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] {V : ι → Submodule 𝕜 X} (hV : ∀ i, IsClosed (V i : Set X)) :
    IsClosed (coordSubmodule (p := p) (w := w) (hw := hw) 𝕜 V : Set (WeightedLp p w hw X)) := by
  have hset : (coordSubmodule (p := p) (w := w) (hw := hw) 𝕜 V :
      Set (WeightedLp p w hw X)) =
      ⋂ i : ι, (evalCLM (p := p) (w := w) (hw := hw) 𝕜 i) ⁻¹' (V i : Set X) := by
    ext f
    simp [mem_coordSubmodule_iff, evalCLM_apply]
  rw [hset]
  exact isClosed_iInter fun i ↦ (hV i).preimage (evalCLM 𝕜 i).continuous

/-- `coordSubmodule 𝕜 V` is closed in `WeightedLp p w hw X` if and only if every `V i` is closed
in `X`. -/
theorem isClosed_coordSubmodule_iff {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] (V : ι → Submodule 𝕜 X) :
    IsClosed (coordSubmodule (p := p) (w := w) (hw := hw) 𝕜 V : Set (WeightedLp p w hw X)) ↔
      ∀ i, IsClosed (V i : Set X) := by
  classical
  refine ⟨fun h i ↦ ?_, isClosed_coordSubmodule⟩
  have hpre : (V i : Set X) =
      (singleCLM (p := p) (w := w) (hw := hw) 𝕜 i : X →L[𝕜] WeightedLp p w hw X) ⁻¹'
        (coordSubmodule (p := p) (w := w) (hw := hw) 𝕜 V : Set (WeightedLp p w hw X)) := by
    ext x
    simp only [mem_preimage, SetLike.mem_coe, mem_coordSubmodule_iff, singleCLM_apply]
    refine ⟨fun hx j ↦ ?_, fun hx ↦ by simpa [single_apply_self] using hx i⟩
    rcases eq_or_ne j i with rfl | hji
    · simpa [single_apply_self] using hx
    · simp [single_apply_ne i x hji, (V j).zero_mem]
  rw [hpre]
  exact h.preimage (singleCLM 𝕜 i).continuous

/-- Completeness of `coordSubmodule 𝕜 V` when `[CompleteSpace X]` and each `V i` is closed. -/
theorem completeSpace_coordSubmodule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] [CompleteSpace X] {V : ι → Submodule 𝕜 X}
    (hV : ∀ i, IsClosed (V i : Set X)) :
    CompleteSpace (coordSubmodule (p := p) (w := w) (hw := hw) 𝕜 V) :=
  (isClosed_coordSubmodule (p := p) (w := w) (hw := hw) hV).completeSpace_coe

/-- Coordinate subspace `{f : WeightedLp p w hw X | ∀ i, i ∉ S → f i = 0}` supported on
`S : Set ι`. -/
@[expose] def supportSubmodule (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 X] (S : Set ι) :
    Submodule 𝕜 (WeightedLp p w hw X) where
  carrier := {f | ∀ i, i ∉ S → f i = 0}
  zero_mem' i _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c _ hx i hi := by simp [hx i hi]

/-- Membership characterization for `WeightedLp.supportSubmodule`. -/
@[grind =]
theorem mem_supportSubmodule_iff {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    (S : Set ι) (f : WeightedLp p w hw X) :
    f ∈ supportSubmodule 𝕜 S ↔ ∀ i, i ∉ S → f i = 0 := Iff.rfl

/-- Every `supportSubmodule 𝕜 S` is closed in `WeightedLp p w hw X`. -/
theorem isClosed_supportSubmodule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] (S : Set ι) :
    IsClosed (supportSubmodule (p := p) (w := w) (hw := hw) (X := X) 𝕜 S :
      Set (WeightedLp p w hw X)) := by
  classical
  have hEq : supportSubmodule (p := p) (w := w) (hw := hw) (X := X) 𝕜 S =
      coordSubmodule 𝕜 (fun i ↦ if i ∈ S then ⊤ else ⊥) := by
    ext f
    simp only [mem_supportSubmodule_iff, mem_coordSubmodule_iff]
    constructor
    · intro hf i
      by_cases hi : i ∈ S <;> simp [hi, hf]
    · intro hf i hi
      simpa [hi] using hf i
  rw [hEq]
  refine isClosed_coordSubmodule fun i ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi, isClosed_univ]

/-- Completeness of `supportSubmodule 𝕜 S` whenever `[CompleteSpace X]`. -/
theorem completeSpace_supportSubmodule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X]
    [Fact (1 ≤ p)] [CompleteSpace X] (S : Set ι) :
    CompleteSpace (supportSubmodule (p := p) (w := w) (hw := hw) (X := X) 𝕜 S) :=
  (isClosed_supportSubmodule (p := p) (w := w) (hw := hw) (X := X) S).completeSpace_coe

end Operators

end WeightedLp

/-! ### Section 6: Infinite-dimensional Hilbert-valued witnesses and sharpness -/

section Witnesses

/-- Constant unit weight `n ↦ 1` on `ℕ`. -/
@[expose] def constOneWeight (_ : ℕ) : ℝ := 1

/-- Positivity of `constOneWeight`. -/
theorem constOneWeight_pos (n : ℕ) : 0 < constOneWeight n := zero_lt_one

/-- Unbounded linear weight `n ↦ n + 1` on `ℕ`. -/
@[expose] def linWeight (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Positivity of `linWeight`. -/
theorem linWeight_pos (n : ℕ) : 0 < linWeight n := by rw [linWeight]; positivity

/-- Unbounded quadratic weight `n ↦ (n + 1) ^ 2` on `ℕ`. -/
@[expose] def sqWeight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2

/-- Positivity of `sqWeight`. -/
theorem sqWeight_pos (n : ℕ) : 0 < sqWeight n := by rw [sqWeight]; positivity

private lemma norm_lp_single_two_one (n : ℕ) :
    ‖(lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

/-- Sequence `n ↦ (n + 1)⁻¹ • eₙ` in the infinite-dimensional Hilbert space `ℓ²(ℕ, ℝ)`. -/
@[expose] def reciprocalShiftSeq (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ((n : ℝ) + 1)⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)

/-- Norm of `reciprocalShiftSeq n` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem norm_reciprocalShiftSeq (n : ℕ) : ‖reciprocalShiftSeq n‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [reciprocalShiftSeq, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one,
    mul_one, Real.norm_of_nonneg (by positivity)]

private def linWeightInftyWitness : WeightedLp ∞ linWeight linWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2) :=
  WeightedLp.ofForallMulLe reciprocalShiftSeq (C := 1) fun n ↦ by
    rw [linWeight, norm_reciprocalShiftSeq, mul_inv_cancel₀ (by positivity)]

private theorem norm_linWeightInftyWitness : ‖linWeightInftyWitness‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine WeightedLp.norm_le_of_forall_mul_le _ zero_le_one fun n ↦ ?_
    rw [linWeightInftyWitness, WeightedLp.ofForallMulLe_apply, linWeight, norm_reciprocalShiftSeq,
      mul_inv_cancel₀ (by positivity)]
  · simpa [linWeightInftyWitness, linWeight, norm_reciprocalShiftSeq] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero linWeightInftyWitness 0

private def linWeightOneWitness : WeightedLp 1 linWeight linWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2) :=
  WeightedLp.ofSummableOne
    (fun n ↦ ((1 / 2 : ℝ) ^ n / ((n : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
    (by
      have hterm : (fun n : ℕ ↦ linWeight n * ‖((1 / 2 : ℝ) ^ n / ((n : ℝ) + 1)) •
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖) = fun n ↦ (1 / 2 : ℝ) ^ n := by
        ext n
        rw [linWeight, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
          Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ (by positivity)]
      rw [hterm]
      exact summable_geometric_two)

private theorem norm_linWeightOneWitness : ‖linWeightOneWitness‖ = 2 := by
  rw [WeightedLp.norm_eq_tsum_mul_norm_one]
  have hterm : (fun n : ℕ ↦ linWeight n * ‖linWeightOneWitness n‖) = fun n ↦ (1 / 2 : ℝ) ^ n := by
    ext n
    rw [linWeightOneWitness, WeightedLp.ofSummableOne_apply, linWeight, norm_smul,
      norm_lp_single_two_one, mul_one, Real.norm_of_nonneg (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  rw [hterm, tsum_geometric_two]

/-- Exact `WeightedLp.single` norm evaluation on `lp (fun _ : ℕ ↦ ℝ) 2` with unbounded weight
`linWeight n = n + 1`. -/
theorem norm_single_linWeight_hilbert (p : ℝ≥0∞) (hp : 0 < p) (n : ℕ) :
    ‖(WeightedLp.single p n (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) :
      WeightedLp p linWeight linWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2))‖ = (n : ℝ) + 1 := by
  rw [WeightedLp.norm_single hp, norm_lp_single_two_one, mul_one, linWeight]

/-- Continuous `changeWeight` inclusion from `sqWeight` into `linWeight` on `ℓ²(ℕ, ℝ)`. -/
@[expose] def sqToLinInclusion (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WeightedLp p sqWeight sqWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ]
      WeightedLp p linWeight linWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2) :=
  WeightedLp.changeWeight ℝ linWeight_pos sqWeight_pos zero_le_one fun n ↦ by
    rw [linWeight, sqWeight, one_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- `sqToLinInclusion p` has exact operator norm `1`. -/
theorem norm_sqToLinInclusion (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖sqToLinInclusion p‖ = 1 := by
  refine le_antisymm (WeightedLp.norm_changeWeight_le ℝ _ _ _ _) ?_
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  let x : WeightedLp p sqWeight sqWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2) :=
    WeightedLp.single p 0 (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ))
  have hx : ‖x‖ = 1 := by simp [x, WeightedLp.norm_single hp, sqWeight]
  have hy : ‖sqToLinInclusion p x‖ = 1 := by
    have hEq : sqToLinInclusion p x =
        WeightedLp.single p 0 (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) := by
      ext n; simp [sqToLinInclusion, x]
    rw [hEq, WeightedLp.norm_single hp, linWeight, norm_lp_single_two_one]
    norm_num
  have hle := (sqToLinInclusion p).le_opNorm x
  rwa [hx, hy, mul_one] at hle

private def constOneInftyReciprocalWitness :
    WeightedLp ∞ constOneWeight constOneWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2) :=
  WeightedLp.ofForallMulLe reciprocalShiftSeq (C := 1) fun n ↦ by
    rw [constOneWeight, one_mul, norm_reciprocalShiftSeq]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem norm_constOneInftyReciprocalWitness : ‖constOneInftyReciprocalWitness‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine WeightedLp.norm_le_of_forall_mul_le _ zero_le_one fun n ↦ ?_
    rw [constOneInftyReciprocalWitness, WeightedLp.ofForallMulLe_apply, constOneWeight, one_mul,
      norm_reciprocalShiftSeq]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · simpa [constOneInftyReciprocalWitness, constOneWeight, norm_reciprocalShiftSeq] using
      WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero constOneInftyReciprocalWitness 0

/-- Sharpness counterexample: although `reciprocalShiftSeq` belongs to unweighted `ℓ^∞`, no
element of `WeightedLp ∞ sqWeight sqWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2)` has coordinates
`reciprocalShiftSeq`. -/
theorem not_exists_sqWeight_infty_reciprocalShiftSeq :
    ¬ ∃ f : WeightedLp ∞ sqWeight sqWeight_pos (lp (fun _ : ℕ ↦ ℝ) 2),
      ∀ n, f n = reciprocalShiftSeq n := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖f‖
  have hle := WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f n
  rw [hf n, sqWeight, norm_reciprocalShiftSeq, sq, mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one] at hle
  linarith

/-- Equivalently, `(sqWeight n * ‖reciprocalShiftSeq n‖)_{n : ℕ}` fails `Memℓp · ∞`. -/
theorem not_memℓp_sqWeight_infty_reciprocalShiftSeq :
    ¬ Memℓp (fun n ↦ sqWeight n * ‖reciprocalShiftSeq n‖) ∞ := by
  intro hmem
  exact not_exists_sqWeight_infty_reciprocalShiftSeq
    ⟨WeightedLp.ofMemℓp reciprocalShiftSeq hmem, fun _ ↦ rfl⟩

end Witnesses

end SequenceSpace
